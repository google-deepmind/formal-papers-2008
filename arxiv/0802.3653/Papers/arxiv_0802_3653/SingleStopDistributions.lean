module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anthony B. Morton, "A Note on Walking
   Versus Waiting", arXiv:0802.3653 (v1), https://arxiv.org/abs/0802.3653. Original paper
   copyright (c) 2008 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_0802_3653.Basic
public import Papers.arxiv_0802_3653.ProbabilityAndHazard
public import Papers.arxiv_0802_3653.HazardMonotonicity
public import Mathlib.Probability.Distributions.Exponential
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Single-Stop Walking Versus Waiting: Uniform and Exponential Arrival Models

Complete regime analysis for uniform bus arrivals on $(0, T)$ and memoryless exponential
(Poisson) arrivals in the single-stop walking-versus-waiting model, together with measure bridges
to `TauCeti.Probability.uniformMeasure` and `ProbabilityTheory.expMeasure`.

## Main declarations

- `uniformDensity`, `arrivalMeasure_uniformDensity`, `isArrivalDensity_uniformDensity`,
  `survivalProb_uniformDensity`, `appearanceRate_uniformDensity`,
  `appearanceRate_uniformDensity_eq_deriv_neg_log_one_sub_cdf`,
  `strictMonoOn_appearanceRate_uniformDensity`,
  `expectedTravelTimeA_uniformDensity`, `expectedTravelTime_uniformDensity`,
  `expectedTravelTime_uniformDensity_self`, `expectedTravelTime_uniformDensity_of_ge`:
  uniform arrival density on $(0, T)$, identification of `arrivalMeasure (uniformDensity T)` with
  `TauCeti.Probability.uniformMeasure 0 T`, appearance rate $\lambda(t) = 1/(T - t)$, and
  closed-form expected travel times.
- `uniform_case_lt`, `uniform_case_eq`, `uniform_case_between`, `uniform_case_gt`,
  `uniform_case_eq_two_mul`: complete regime classification comparing $T$ against $T_\delta$ and
  $2T_\delta$, including monotonicity on $[0, T - T_\delta]$ and $[T - T_\delta, T]$ and the
  marginal case $T = 2T_\delta$.
- `exponentialDensity`, `exponentialDensity_eq_exponentialPDFReal`,
  `arrivalMeasure_exponentialDensity`, `isArrivalDensity_exponentialDensity`,
  `survivalProb_exponentialDensity`, `appearanceRate_exponentialDensity`,
  `appearanceRate_exponentialDensity_eq_deriv_neg_log_one_sub_cdf`,
  `expectedTravelTimeA_exponentialDensity`, `expectedTravelTime_exponentialDensity`,
  `expectedTravelTime_exponentialDensity_strictMonoOn_of_td_lt_inv`,
  `expectedTravelTime_exponentialDensity_strictAntiOn_of_inv_lt_td`,
  `expectedTravelTime_exponentialDensity_eq_of_inv_eq`:
  exponential / Poisson arrival density bridged to `ProbabilityTheory.expMeasure`, constant hazard
  $\lambda$, and decision regimes comparing $1/\lambda$ with $T_\delta$.

## Source correspondence

Formalizes lines 161–183 and 189–194 of `main.tex`
(`arXiv:0802.3653v1`):
- `\label{eq:auniform}` and lines 161–167: `uniformDensity`, `arrivalMeasure_uniformDensity`,
  `isArrivalDensity_uniformDensity`, `survivalProb_uniformDensity`,
  `appearanceRate_uniformDensity`, `appearanceRate_uniformDensity_eq_deriv_neg_log_one_sub_cdf`,
  `strictMonoOn_appearanceRate_uniformDensity`, `expectedTravelTimeA_uniformDensity`,
  `expectedTravelTime_uniformDensity`, `expectedTravelTime_uniformDensity_self`,
  `expectedTravelTime_uniformDensity_of_ge`.
- Lines 168–183 (uniform regimes and marginal case $T = 2T_\delta$): `uniform_case_lt`,
  `uniform_case_eq`, `uniform_case_between`, `uniform_case_gt`, `uniform_case_eq_two_mul`.
- Lines 189–193 (exponential / Poisson arrivals and $1/\lambda$ vs. $T_\delta$):
  `exponentialDensity`, `exponentialDensity_eq_exponentialPDFReal`,
  `arrivalMeasure_exponentialDensity`, `isArrivalDensity_exponentialDensity`,
  `survivalProb_exponentialDensity`, `appearanceRate_exponentialDensity`,
  `appearanceRate_exponentialDensity_eq_deriv_neg_log_one_sub_cdf`,
  `expectedTravelTimeA_exponentialDensity`, `expectedTravelTime_exponentialDensity`,
  `expectedTravelTime_exponentialDensity_strictMonoOn_of_td_lt_inv`,
  `expectedTravelTime_exponentialDensity_strictAntiOn_of_inv_lt_td`,
  `expectedTravelTime_exponentialDensity_eq_of_inv_eq`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_0802_3653

/-! ### Uniform arrival distribution -/

/-- Uniform bus arrival probability density $p(t) = \frac{1}{T} \mathbf{1}_{(0, T)}(t)$ for
bus service period $T > 0$. -/
noncomputable def uniformDensity (T : ℝ) : ℝ → ℝ :=
  Set.indicator (Set.Ioo 0 T) (fun _ ↦ 1 / T)

/-- Definitional expansion of `uniformDensity`. -/
theorem uniformDensity_def (T : ℝ) :
    uniformDensity T = Set.indicator (Set.Ioo 0 T) (fun _ ↦ 1 / T) := rfl

/-- Evaluation of `uniformDensity T` inside $(0, T)$. -/
theorem uniformDensity_apply_of_mem {T t : ℝ} (ht : t ∈ Set.Ioo 0 T) :
    uniformDensity T t = 1 / T :=
  Set.indicator_of_mem ht _

/-- Evaluation of `uniformDensity T` outside $(0, T)$. -/
theorem uniformDensity_apply_of_notMem {T t : ℝ} (ht : t ∉ Set.Ioo 0 T) :
    uniformDensity T t = 0 :=
  Set.indicator_of_notMem ht _

/-- Inside $(0, T)$, `uniformDensity T` coincides with `TauCeti.Probability.uniformPDFReal 0 T`. -/
theorem uniformDensity_eq_uniformPDFReal_of_mem {T t : ℝ} (ht : t ∈ Set.Ioo 0 T) :
    uniformDensity T t = TauCeti.Probability.uniformPDFReal 0 T t := by
  rw [uniformDensity_apply_of_mem ht,
    TauCeti.Probability.uniformPDFReal_of_mem (Set.Ioo_subset_Ioc_self ht), sub_zero, one_div]

/-- For $T > 0$, `uniformDensity T` is a valid arrival probability density on $[0, \infty)$. -/
theorem isArrivalDensity_uniformDensity {T : ℝ} (hT : 0 < T) :
    IsArrivalDensity (uniformDensity T) := by
  refine ⟨fun t _ ↦ ?_, ?_, ?_⟩
  · rw [uniformDensity_def, Set.indicator_apply]
    split_ifs
    · exact div_nonneg zero_le_one hT.le
    · exact le_rfl
  · rw [uniformDensity_def, integrableOn_indicator_iff measurableSet_Ioo.nullMeasurableSet]
    exact integrableOn_const (hs := by
      rw [Set.inter_eq_left.mpr Set.Ioo_subset_Ioi_self, Real.volume_Ioo]
      exact ENNReal.ofReal_ne_top)
  · rw [uniformDensity_def, setIntegral_indicator measurableSet_Ioo,
      Set.inter_eq_right.mpr Set.Ioo_subset_Ioi_self, setIntegral_const,
      Measure.real, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal hT.le, smul_eq_mul]
    exact mul_one_div_cancel hT.ne'

/-- `arrivalMeasure (uniformDensity T)` coincides with the canonical uniform probability measure
`TauCeti.Probability.uniformMeasure 0 T`. -/
theorem arrivalMeasure_uniformDensity (T : ℝ) :
    arrivalMeasure (uniformDensity T) = TauCeti.Probability.uniformMeasure 0 T := by
  rw [arrivalMeasure_def, TauCeti.Probability.uniformMeasure_eq_withDensity]
  refine withDensity_congr_ae ?_
  have hne : ∀ᵐ x : ℝ ∂volume, x ≠ T := ae_iff.mpr (by simp)
  filter_upwards [hne] with x hxT
  rw [TauCeti.Probability.uniformPDF_eq_ofReal_uniformPDFReal]
  congr 1
  by_cases hx_mem : x ∈ Set.Ioo 0 T
  · rw [ite_eq_left hx_mem.1.le, uniformDensity_eq_uniformPDFReal_of_mem hx_mem]
  · have hx_not_Ioc : x ∉ Set.Ioc 0 T := fun h ↦
      hx_mem ⟨h.1, lt_of_le_of_ne h.2 hxT⟩
    rw [TauCeti.Probability.uniformPDFReal_of_notMem hx_not_Ioc]
    split_ifs
    · exact uniformDensity_apply_of_notMem hx_mem
    · rfl

/-- Survival probability $R(t) = 1 - t/T$ for the uniform arrival density on $(0, T)$ at
$t \in [0, T]$. -/
theorem survivalProb_uniformDensity {T t : ℝ} (hT : 0 < T) (ht : t ∈ Set.Icc 0 T) :
    survivalProb (uniformDensity T) t = 1 - t / T := by
  rw [survivalProb_def, intervalIntegral.integral_of_le ht.1,
    integral_Ioc_eq_integral_Ioo (μ := volume)]
  have heq : ∫ τ in Set.Ioo 0 t, uniformDensity T τ = ∫ _ in Set.Ioo 0 t, (1 / T) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ ?_
    exact uniformDensity_apply_of_mem ⟨hτ.1, hτ.2.trans_le ht.2⟩
  rw [heq, setIntegral_const, Measure.real, Real.volume_Ioo, sub_zero,
    ENNReal.toReal_ofReal ht.1, smul_eq_mul]
  have hT_ne : T ≠ 0 := hT.ne'
  field_simp

/-- Appearance rate $\lambda(t) = \frac{1}{T - t}$ for the uniform arrival density on
$t \in (0, T)$. -/
theorem appearanceRate_uniformDensity {T t : ℝ} (hT : 0 < T) (ht : t ∈ Set.Ioo 0 T) :
    appearanceRate (uniformDensity T) t = 1 / (T - t) := by
  rw [appearanceRate_def, uniformDensity_apply_of_mem ht,
    survivalProb_uniformDensity hT (Set.Ioo_subset_Icc_self ht)]
  have hT_ne : T ≠ 0 := hT.ne'
  have hsub_ne : T - t ≠ 0 := (sub_pos.mpr ht.2).ne'
  field_simp

/-- On $(0, T)$, `appearanceRate (uniformDensity T) t` coincides with the cumulative-hazard
derivative $\frac{\mathrm{d}}{\mathrm{d}t}(-\log(1 - \mathrm{cdf}(\mu, t)))$ of
`TauCeti.Probability.uniformMeasure 0 T`. -/
theorem appearanceRate_uniformDensity_eq_deriv_neg_log_one_sub_cdf {T t : ℝ} (hT : 0 < T)
    (ht : t ∈ Set.Ioo 0 T) :
    appearanceRate (uniformDensity T) t =
      deriv (fun s ↦ -Real.log (1 - cdf (TauCeti.Probability.uniformMeasure 0 T) s)) t := by
  have hcont : ContinuousAt (uniformDensity T) t := by
    have hev : uniformDensity T =ᶠ[𝓝 t] fun _ ↦ 1 / T :=
      Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht) fun x hx ↦
        uniformDensity_apply_of_mem hx
    exact continuousAt_const.congr hev.symm
  have hR : 0 < survivalProb (uniformDensity T) t := by
    rw [survivalProb_uniformDensity hT (Set.Ioo_subset_Icc_self ht)]
    have hlt : t / T < 1 := (div_lt_one hT).mpr ht.2
    linarith
  rw [appearanceRate_eq_deriv_neg_log_one_sub_cdf (isArrivalDensity_uniformDensity hT) ht.1
    hcont hR, arrivalMeasure_uniformDensity]

/-- The appearance rate of the uniform arrival density on $(0, T)$ is strictly increasing on
$(0, T)$. -/
theorem strictMonoOn_appearanceRate_uniformDensity {T : ℝ} (hT : 0 < T) :
    StrictMonoOn (appearanceRate (uniformDensity T)) (Set.Ioo 0 T) := by
  intro s hs t ht hst
  rw [appearanceRate_uniformDensity hT hs, appearanceRate_uniformDensity hT ht]
  exact one_div_lt_one_div_of_lt (sub_pos.mpr ht.2) (sub_lt_sub_left hst T)

/-- Strategy A expected travel time $E_A[T_t] = d/v_b + T/2$ for the uniform arrival density on
$(0, T)$. -/
theorem expectedTravelTimeA_uniformDensity {T : ℝ} (hT : 0 < T) (d vb : ℝ) :
    expectedTravelTimeA (uniformDensity T) d vb = d / vb + T / 2 := by
  rw [expectedTravelTimeA_def]
  have hfun : (fun τ ↦ τ * uniformDensity T τ) =
      Set.indicator (Set.Ioo 0 T) (fun τ ↦ τ * (1 / T)) := by
    ext τ
    rw [uniformDensity_def, Set.indicator_apply, Set.indicator_apply]
    split_ifs <;> ring
  rw [hfun, setIntegral_indicator measurableSet_Ioo,
    Set.inter_eq_right.mpr Set.Ioo_subset_Ioi_self,
    ← integral_Ioc_eq_integral_Ioo (μ := volume),
    ← intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_mul_const, integral_id]
  have hT_ne : T ≠ 0 := hT.ne'
  field_simp
  ring

/-- Strategy C expected travel time $E[T_t] = d/v_w + T_W (T - T_\delta)/T - T_W^2/(2T)$ for the
uniform arrival density on $(0, T)$ when $T_W \in [0, T]$. -/
theorem expectedTravelTime_uniformDensity {T : ℝ} (hT : 0 < T) (d vw vb : ℝ) {tw : ℝ}
    (htw : tw ∈ Set.Icc 0 T) :
    expectedTravelTime (uniformDensity T) d vw vb tw =
      d / vw + tw * (T - travelTimeDiff d vw vb) / T - tw ^ 2 / (2 * T) := by
  rw [expectedTravelTime_def]
  have hsurv := survivalProb_uniformDensity hT htw
  rw [survivalProb_def] at hsurv
  have hint_p : ∫ τ in (0 : ℝ)..tw, uniformDensity T τ = tw / T := by linarith
  have hfun : ∫ τ in (0 : ℝ)..tw, (d / vb + τ) * uniformDensity T τ =
      (d / vb) * (tw / T) + tw ^ 2 / (2 * T) := by
    rw [intervalIntegral.integral_of_le htw.1, integral_Ioc_eq_integral_Ioo (μ := volume)]
    have heq : ∫ τ in Set.Ioo 0 tw, (d / vb + τ) * uniformDensity T τ =
        ∫ τ in Set.Ioo 0 tw, (d / vb + τ) * (1 / T) := by
      refine setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ ?_
      rw [uniformDensity_apply_of_mem ⟨hτ.1, hτ.2.trans_le htw.2⟩]
    have hid : IntervalIntegrable (fun τ : ℝ ↦ τ) volume 0 tw :=
      continuous_id.intervalIntegrable 0 tw
    rw [heq, ← integral_Ioc_eq_integral_Ioo (μ := volume),
      ← intervalIntegral.integral_of_le htw.1, intervalIntegral.integral_mul_const,
      intervalIntegral.integral_add intervalIntegrable_const hid,
      intervalIntegral.integral_const, integral_id, smul_eq_mul, sub_zero]
    have hT_ne : T ≠ 0 := hT.ne'
    field_simp
    ring
  rw [hint_p, hfun, travelTimeDiff_def]
  have hT_ne : T ≠ 0 := hT.ne'
  field_simp
  ring

/-- At $T_W = T$, the uniform-arrival expected travel time equals Strategy A's expected travel
time $d/v_b + T/2$. -/
theorem expectedTravelTime_uniformDensity_self {T : ℝ} (hT : 0 < T) (d vw vb : ℝ) :
    expectedTravelTime (uniformDensity T) d vw vb T =
      expectedTravelTimeA (uniformDensity T) d vb := by
  rw [expectedTravelTime_uniformDensity hT d vw vb ⟨hT.le, le_rfl⟩,
    expectedTravelTimeA_uniformDensity hT d vb, travelTimeDiff_def]
  have hT_ne : T ≠ 0 := hT.ne'
  field_simp
  ring

/-- For every waiting threshold $T_W \ge T$, the uniform-arrival expected travel time equals
Strategy A's expected travel time $d/v_b + T/2$. -/
theorem expectedTravelTime_uniformDensity_of_ge {T : ℝ} (hT : 0 < T) (d vw vb : ℝ) {tw : ℝ}
    (htw : T ≤ tw) :
    expectedTravelTime (uniformDensity T) d vw vb tw =
      expectedTravelTimeA (uniformDensity T) d vb := by
  have hdens := isArrivalDensity_uniformDensity hT
  have hp_supp : ∀ t, T ≤ t → uniformDensity T t = 0 := fun t ht ↦
    uniformDensity_apply_of_notMem fun h ↦ h.2.not_ge ht
  have htail_p : ∫ τ in Set.Ioi tw, uniformDensity T τ = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun τ hτ ↦ hp_supp τ (htw.trans hτ.le)
  have hint_p : ∫ τ in (0 : ℝ)..tw, uniformDensity T τ = 1 := by
    have hsplit := MeasureTheory.setIntegral_union
      (Set.Ioc_disjoint_Ioi_same (a := (0 : ℝ)) (b := tw)) measurableSet_Ioi
      (hdens.integrableOn.mono_set Set.Ioc_subset_Ioi_self)
      (hdens.integrableOn.mono_set (Set.Ioi_subset_Ioi (hT.le.trans htw)))
    rw [Set.Ioc_union_Ioi_eq_Ioi (hT.le.trans htw), hdens.integral_Ioi_eq_one, htail_p, add_zero,
      ← intervalIntegral.integral_of_le (hT.le.trans htw)] at hsplit
    exact hsplit.symm
  have hIoc_tp : IntegrableOn (fun τ ↦ τ * uniformDensity T τ) (Set.Ioc 0 tw) := by
    have hcc := (integrableOn_Icc_iff_integrableOn_Ioc).mpr
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le (hT.le.trans htw)).mp
        (hdens.intervalIntegrable le_rfl (hT.le.trans htw)))
    exact (hcc.continuousOn_mul continuousOn_id isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
  have htail_tp_int : IntegrableOn (fun τ ↦ τ * uniformDensity T τ) (Set.Ioi tw) :=
    (integrableOn_zero (μ := volume) (s := Set.Ioi tw)).congr_fun
      (fun τ hτ ↦ by simp [hp_supp τ (htw.trans hτ.le)]) measurableSet_Ioi
  have htail_tp_zero : ∫ τ in Set.Ioi tw, τ * uniformDensity T τ = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun τ hτ ↦ by simp [hp_supp τ (htw.trans hτ.le)]
  have hint_tp_Ioi : IntegrableOn (fun τ ↦ τ * uniformDensity T τ) (Set.Ioi 0) := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi (hT.le.trans htw)]
    exact hIoc_tp.union htail_tp_int
  have hint_tp : ∫ τ in (0 : ℝ)..tw, τ * uniformDensity T τ =
      ∫ τ in Set.Ioi (0 : ℝ), τ * uniformDensity T τ := by
    have hsplit := MeasureTheory.setIntegral_union
      (Set.Ioc_disjoint_Ioi_same (a := (0 : ℝ)) (b := tw)) measurableSet_Ioi
      hIoc_tp htail_tp_int
    rw [Set.Ioc_union_Ioi_eq_Ioi (hT.le.trans htw), htail_tp_zero, add_zero,
      ← intervalIntegral.integral_of_le (hT.le.trans htw)] at hsplit
    exact hsplit.symm
  have hi1 : IntervalIntegrable (fun τ ↦ (d / vb) * uniformDensity T τ) volume 0 tw :=
    (hdens.intervalIntegrable le_rfl (hT.le.trans htw)).const_mul (d / vb)
  have hi2 : IntervalIntegrable (fun τ ↦ τ * uniformDensity T τ) volume 0 tw :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (hT.le.trans htw)).mpr hIoc_tp
  have hfun : (fun τ ↦ (d / vb + τ) * uniformDensity T τ) =
      fun τ ↦ (d / vb) * uniformDensity T τ + τ * uniformDensity T τ := by
    ext τ; ring
  rw [expectedTravelTime_def, hfun, intervalIntegral.integral_add hi1 hi2,
    intervalIntegral.integral_const_mul, hint_p, hint_tp, expectedTravelTimeA_def]
  ring

/-- Uniform arrival regime $T < T_\delta$: there are no stationary points in $(0, T)$, the
expected travel time is strictly decreasing on $[0, T]$, and Strategy A strictly beats Strategy C
for every $T_W \in [0, T)$. -/
theorem uniform_case_lt {T d vw vb : ℝ} (hT : 0 < T) (hlt : T < travelTimeDiff d vw vb) :
    (∀ tw ∈ Set.Ioo 0 T,
      appearanceRate (uniformDensity T) tw ≠ (travelTimeDiff d vw vb)⁻¹) ∧
    StrictAntiOn (expectedTravelTime (uniformDensity T) d vw vb) (Set.Icc 0 T) ∧
    (∀ tw ∈ Set.Ico 0 T,
      expectedTravelTimeA (uniformDensity T) d vb <
        expectedTravelTime (uniformDensity T) d vw vb tw) := by
  have hnostat : ∀ tw ∈ Set.Ioo 0 T,
      appearanceRate (uniformDensity T) tw ≠ (travelTimeDiff d vw vb)⁻¹ := by
    intro tw htw heq
    rw [appearanceRate_uniformDensity hT htw, one_div] at heq
    have hinv := inv_injective heq
    linarith [htw.1]
  have hanti : StrictAntiOn (expectedTravelTime (uniformDensity T) d vw vb) (Set.Icc 0 T) := by
    intro s hs t ht hst
    rw [expectedTravelTime_uniformDensity hT d vw vb hs,
      expectedTravelTime_uniformDensity hT d vw vb ht]
    have hdiff :
        (d / vw + s * (T - travelTimeDiff d vw vb) / T - s ^ 2 / (2 * T)) -
          (d / vw + t * (T - travelTimeDiff d vw vb) / T - t ^ 2 / (2 * T)) =
        (t - s) * (2 * (travelTimeDiff d vw vb - T) + s + t) / (2 * T) := by
      have hT_ne : T ≠ 0 := hT.ne'
      field_simp
      ring
    rw [← sub_pos, hdiff]
    refine div_pos (mul_pos (sub_pos.mpr hst) ?_) (by linarith)
    linarith [hs.1, ht.1]
  refine ⟨hnostat, hanti, fun tw htw ↦ ?_⟩
  rw [← expectedTravelTime_uniformDensity_self hT d vw vb]
  exact hanti ⟨htw.1, htw.2.le⟩ ⟨hT.le, le_rfl⟩ htw.2

/-- Boundary uniform arrival regime $T = T_\delta$: there are no stationary points in $(0, T)$,
the expected travel time is strictly decreasing on $[0, T]$, and Strategy A strictly beats
Strategy C for every $T_W \in [0, T)$. -/
theorem uniform_case_eq {T d vw vb : ℝ} (hT : 0 < T) (heq : T = travelTimeDiff d vw vb) :
    (∀ tw ∈ Set.Ioo 0 T,
      appearanceRate (uniformDensity T) tw ≠ (travelTimeDiff d vw vb)⁻¹) ∧
    StrictAntiOn (expectedTravelTime (uniformDensity T) d vw vb) (Set.Icc 0 T) ∧
    (∀ tw ∈ Set.Ico 0 T,
      expectedTravelTimeA (uniformDensity T) d vb <
        expectedTravelTime (uniformDensity T) d vw vb tw) := by
  have hnostat : ∀ tw ∈ Set.Ioo 0 T,
      appearanceRate (uniformDensity T) tw ≠ (travelTimeDiff d vw vb)⁻¹ := by
    intro tw htw hstat
    rw [appearanceRate_uniformDensity hT htw, one_div] at hstat
    have hinv := inv_injective hstat
    linarith [htw.1]
  have hanti : StrictAntiOn (expectedTravelTime (uniformDensity T) d vw vb) (Set.Icc 0 T) := by
    intro s hs t ht hst
    rw [expectedTravelTime_uniformDensity hT d vw vb hs,
      expectedTravelTime_uniformDensity hT d vw vb ht, ← heq, sub_self]
    simp only [mul_zero, zero_div, add_zero]
    have hdiff : (d / vw - s ^ 2 / (2 * T)) - (d / vw - t ^ 2 / (2 * T)) =
        (t - s) * (s + t) / (2 * T) := by
      have hT_ne : T ≠ 0 := hT.ne'
      field_simp
      ring
    rw [← sub_pos, hdiff]
    exact div_pos (mul_pos (sub_pos.mpr hst) (by linarith [hs.1, ht.1, hst])) (by linarith)
  refine ⟨hnostat, hanti, fun tw htw ↦ ?_⟩
  rw [← expectedTravelTime_uniformDensity_self hT d vw vb]
  exact hanti ⟨htw.1, htw.2.le⟩ ⟨hT.le, le_rfl⟩ htw.2

private theorem uniform_strictMonoOn_left {T d vw vb : ℝ} (htd : 0 < travelTimeDiff d vw vb)
    (hT_gt : travelTimeDiff d vw vb < T) :
    StrictMonoOn (expectedTravelTime (uniformDensity T) d vw vb)
      (Set.Icc 0 (T - travelTimeDiff d vw vb)) := by
  have hT : 0 < T := htd.trans hT_gt
  intro s hs t ht hst
  rw [expectedTravelTime_uniformDensity hT d vw vb ⟨hs.1, hs.2.trans (sub_le_self T htd.le)⟩,
    expectedTravelTime_uniformDensity hT d vw vb ⟨ht.1, ht.2.trans (sub_le_self T htd.le)⟩]
  have hdiff :
      (d / vw + t * (T - travelTimeDiff d vw vb) / T - t ^ 2 / (2 * T)) -
        (d / vw + s * (T - travelTimeDiff d vw vb) / T - s ^ 2 / (2 * T)) =
      (t - s) * (2 * (T - travelTimeDiff d vw vb) - s - t) / (2 * T) := by
    have hT_ne : T ≠ 0 := hT.ne'
    field_simp
    ring
  rw [← sub_pos, hdiff]
  exact div_pos (mul_pos (sub_pos.mpr hst) (by linarith [hs.2, ht.2, hst])) (by linarith)

private theorem uniform_strictAntiOn_right {T d vw vb : ℝ} (htd : 0 < travelTimeDiff d vw vb)
    (hT_gt : travelTimeDiff d vw vb < T) :
    StrictAntiOn (expectedTravelTime (uniformDensity T) d vw vb)
      (Set.Icc (T - travelTimeDiff d vw vb) T) := by
  have hT : 0 < T := htd.trans hT_gt
  intro s hs t ht hst
  rw [expectedTravelTime_uniformDensity hT d vw vb ⟨(sub_nonneg.mpr hT_gt.le).trans hs.1, hs.2⟩,
    expectedTravelTime_uniformDensity hT d vw vb ⟨(sub_nonneg.mpr hT_gt.le).trans ht.1, ht.2⟩]
  have hdiff :
      (d / vw + s * (T - travelTimeDiff d vw vb) / T - s ^ 2 / (2 * T)) -
        (d / vw + t * (T - travelTimeDiff d vw vb) / T - t ^ 2 / (2 * T)) =
      (t - s) * (s + t - 2 * (T - travelTimeDiff d vw vb)) / (2 * T) := by
    have hT_ne : T ≠ 0 := hT.ne'
    field_simp
    ring
  rw [← sub_pos, hdiff]
  exact div_pos (mul_pos (sub_pos.mpr hst) (by linarith [hs.1, ht.1, hst])) (by linarith)

/-- Uniform arrival regime $T_\delta < T < 2T_\delta$: $T_W^* = T - T_\delta \in (0, T)$ is the
unique stationary point and strict global maximum on $[0, T]$ (with $E[T_t]$ strictly increasing on
$[0, T_W^*]$ and strictly decreasing on $[T_W^*, T]$), and Strategy A strictly beats Strategy B. -/
theorem uniform_case_between {T d vw vb : ℝ} (htd : 0 < travelTimeDiff d vw vb)
    (hlt1 : travelTimeDiff d vw vb < T) (hlt2 : T < 2 * travelTimeDiff d vw vb) :
    T - travelTimeDiff d vw vb ∈ Set.Ioo 0 T ∧
    (∀ tw ∈ Set.Ioo 0 T,
      appearanceRate (uniformDensity T) tw = (travelTimeDiff d vw vb)⁻¹ ↔
        tw = T - travelTimeDiff d vw vb) ∧
    StrictMonoOn (expectedTravelTime (uniformDensity T) d vw vb)
      (Set.Icc 0 (T - travelTimeDiff d vw vb)) ∧
    StrictAntiOn (expectedTravelTime (uniformDensity T) d vw vb)
      (Set.Icc (T - travelTimeDiff d vw vb) T) ∧
    (∀ tw ∈ Set.Icc 0 T, tw ≠ T - travelTimeDiff d vw vb →
      expectedTravelTime (uniformDensity T) d vw vb tw <
        expectedTravelTime (uniformDensity T) d vw vb (T - travelTimeDiff d vw vb)) ∧
    expectedTravelTimeA (uniformDensity T) d vb < expectedTravelTimeB d vw := by
  have hT : 0 < T := htd.trans hlt1
  have hstar : T - travelTimeDiff d vw vb ∈ Set.Ioo 0 T := ⟨sub_pos.mpr hlt1, by linarith⟩
  refine ⟨hstar, fun tw htw ↦ ?_, uniform_strictMonoOn_left htd hlt1,
    uniform_strictAntiOn_right htd hlt1, fun tw htw hne ↦ ?_, ?_⟩
  · rw [appearanceRate_uniformDensity hT htw, one_div, inv_inj]
    constructor <;> intro h <;> linarith
  · rw [expectedTravelTime_uniformDensity hT d vw vb htw,
      expectedTravelTime_uniformDensity hT d vw vb (Set.Ioo_subset_Icc_self hstar)]
    have hdiff :
        (d / vw + (T - travelTimeDiff d vw vb) * (T - travelTimeDiff d vw vb) / T -
          (T - travelTimeDiff d vw vb) ^ 2 / (2 * T)) -
        (d / vw + tw * (T - travelTimeDiff d vw vb) / T - tw ^ 2 / (2 * T)) =
        (tw - (T - travelTimeDiff d vw vb)) ^ 2 / (2 * T) := by
      have hT_ne : T ≠ 0 := hT.ne'
      field_simp
      ring
    rw [← sub_pos, hdiff]
    exact div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)) (by linarith)
  · rw [expectedTravelTimeA_uniformDensity hT d vb, expectedTravelTimeB_def]
    rw [travelTimeDiff_def] at hlt2
    linarith

/-- Uniform arrival regime $T > 2T_\delta$: $T_W^* = T - T_\delta \in (0, T)$ is the unique
stationary point and strict global maximum on $[0, T]$ (with $E[T_t]$ strictly increasing on
$[0, T_W^*]$ and strictly decreasing on $[T_W^*, T]$), and Strategy B strictly beats Strategy A. -/
theorem uniform_case_gt {T d vw vb : ℝ} (htd : 0 < travelTimeDiff d vw vb)
    (hgt : 2 * travelTimeDiff d vw vb < T) :
    T - travelTimeDiff d vw vb ∈ Set.Ioo 0 T ∧
    (∀ tw ∈ Set.Ioo 0 T,
      appearanceRate (uniformDensity T) tw = (travelTimeDiff d vw vb)⁻¹ ↔
        tw = T - travelTimeDiff d vw vb) ∧
    StrictMonoOn (expectedTravelTime (uniformDensity T) d vw vb)
      (Set.Icc 0 (T - travelTimeDiff d vw vb)) ∧
    StrictAntiOn (expectedTravelTime (uniformDensity T) d vw vb)
      (Set.Icc (T - travelTimeDiff d vw vb) T) ∧
    (∀ tw ∈ Set.Icc 0 T, tw ≠ T - travelTimeDiff d vw vb →
      expectedTravelTime (uniformDensity T) d vw vb tw <
        expectedTravelTime (uniformDensity T) d vw vb (T - travelTimeDiff d vw vb)) ∧
    expectedTravelTimeB d vw < expectedTravelTimeA (uniformDensity T) d vb := by
  have hT : 0 < T := by linarith
  have hlt1 : travelTimeDiff d vw vb < T := by linarith
  have hstar : T - travelTimeDiff d vw vb ∈ Set.Ioo 0 T :=
    ⟨by linarith, sub_lt_self T htd⟩
  refine ⟨hstar, fun tw htw ↦ ?_, uniform_strictMonoOn_left htd hlt1,
    uniform_strictAntiOn_right htd hlt1, fun tw htw hne ↦ ?_, ?_⟩
  · rw [appearanceRate_uniformDensity hT htw, one_div, inv_inj]
    constructor <;> intro h <;> linarith
  · rw [expectedTravelTime_uniformDensity hT d vw vb htw,
      expectedTravelTime_uniformDensity hT d vw vb (Set.Ioo_subset_Icc_self hstar)]
    have hdiff :
        (d / vw + (T - travelTimeDiff d vw vb) * (T - travelTimeDiff d vw vb) / T -
          (T - travelTimeDiff d vw vb) ^ 2 / (2 * T)) -
        (d / vw + tw * (T - travelTimeDiff d vw vb) / T - tw ^ 2 / (2 * T)) =
        (tw - (T - travelTimeDiff d vw vb)) ^ 2 / (2 * T) := by
      have hT_ne : T ≠ 0 := hT.ne'
      field_simp
      ring
    rw [← sub_pos, hdiff]
    exact div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)) (by linarith)
  · rw [expectedTravelTimeA_uniformDensity hT d vb, expectedTravelTimeB_def]
    rw [travelTimeDiff_def] at hgt
    linarith

/-- Marginal uniform arrival case $T = 2T_\delta$: Strategies A and B yield identical expected
travel times, whereas any intermediate waiting threshold $T_W \in (0, T)$ yields a strictly
worse expected travel time. -/
theorem uniform_case_eq_two_mul {T d vw vb : ℝ} (htd : 0 < travelTimeDiff d vw vb)
    (heq : T = 2 * travelTimeDiff d vw vb) :
    expectedTravelTimeA (uniformDensity T) d vb = expectedTravelTimeB d vw ∧
    (∀ tw ∈ Set.Ioo 0 T,
      expectedTravelTimeB d vw < expectedTravelTime (uniformDensity T) d vw vb tw) := by
  have hT : 0 < T := by linarith
  refine ⟨?_, fun tw htw ↦ ?_⟩
  · rw [expectedTravelTimeA_uniformDensity hT d vb, expectedTravelTimeB_def, heq,
      travelTimeDiff_def]
    ring
  · rw [expectedTravelTime_uniformDensity hT d vw vb (Set.Ioo_subset_Icc_self htw),
      expectedTravelTimeB_def]
    have hdiff :
        (d / vw + tw * (T - travelTimeDiff d vw vb) / T - tw ^ 2 / (2 * T)) - d / vw =
        tw * (T - tw) / (2 * T) := by
      have hT_ne : T ≠ 0 := hT.ne'
      rw [heq]
      field_simp
      ring
    rw [← sub_pos, hdiff]
    exact div_pos (mul_pos htw.1 (sub_pos.mpr htw.2)) (by linarith)

/-! ### Exponential / Poisson arrival distribution -/

/-- Exponential (Poisson) bus arrival probability density
$p(t) = \lambda e^{-\lambda t} \mathbf{1}_{[0, \infty)}(t)$ with arrival rate $\lambda > 0$. -/
noncomputable def exponentialDensity (lam : ℝ) : ℝ → ℝ :=
  Set.indicator (Set.Ici 0) (fun t ↦ lam * Real.exp (-lam * t))

/-- Definitional expansion of `exponentialDensity`. -/
theorem exponentialDensity_def (lam : ℝ) :
    exponentialDensity lam = Set.indicator (Set.Ici 0) (fun t ↦ lam * Real.exp (-lam * t)) := rfl

/-- Evaluation of `exponentialDensity lam` for $t \ge 0$. -/
theorem exponentialDensity_apply_of_nonneg {lam t : ℝ} (ht : 0 ≤ t) :
    exponentialDensity lam t = lam * Real.exp (-lam * t) :=
  Set.indicator_of_mem ht _

/-- Evaluation of `exponentialDensity lam` for $t < 0$. -/
theorem exponentialDensity_apply_of_neg {lam t : ℝ} (ht : t < 0) :
    exponentialDensity lam t = 0 :=
  Set.indicator_of_notMem (not_le.mpr ht) _

/-- For $\lambda > 0$, `exponentialDensity lam` equals Mathlib's
`ProbabilityTheory.exponentialPDFReal lam` everywhere on $\mathbb{R}$. -/
theorem exponentialDensity_eq_exponentialPDFReal {lam : ℝ} (hlam : 0 < lam) (t : ℝ) :
    exponentialDensity lam t = ProbabilityTheory.exponentialPDFReal lam t := by
  have hpdf := congr_arg ENNReal.toReal (ProbabilityTheory.exponentialPDF_eq lam t)
  change (ENNReal.ofReal (ProbabilityTheory.exponentialPDFReal lam t)).toReal = _ at hpdf
  rw [ENNReal.toReal_ofReal (ProbabilityTheory.exponentialPDFReal_nonneg hlam t),
    ENNReal.toReal_ofReal (by split_ifs <;> positivity)] at hpdf
  rw [hpdf]
  by_cases ht : 0 ≤ t
  · rw [exponentialDensity_apply_of_nonneg ht, ite_eq_left ht, neg_mul]
  · rw [exponentialDensity_apply_of_neg (lt_of_not_ge ht), ite_eq_right ht]

/-- For $\lambda > 0$, `exponentialDensity lam` is a valid arrival probability density on
$[0, \infty)$. -/
theorem isArrivalDensity_exponentialDensity {lam : ℝ} (hlam : 0 < lam) :
    IsArrivalDensity (exponentialDensity lam) := by
  have hint_exp : IntegrableOn (fun t ↦ lam * Real.exp (-lam * t)) (Set.Ioi 0) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hlam) 0).const_mul lam
  refine ⟨fun t ht ↦ ?_, ?_, ?_⟩
  · rw [exponentialDensity_apply_of_nonneg ht]
    exact mul_nonneg hlam.le (Real.exp_nonneg _)
  · refine hint_exp.congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
    exact (exponentialDensity_apply_of_nonneg (le_of_lt ht)).symm
  · have heq : ∫ t in Set.Ioi 0, exponentialDensity lam t =
        ∫ t in Set.Ioi 0, lam * Real.exp (-lam * t) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
      exact exponentialDensity_apply_of_nonneg (le_of_lt ht)
    rw [heq, MeasureTheory.integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr hlam) 0,
      mul_zero, Real.exp_zero]
    have hlam_ne : lam ≠ 0 := hlam.ne'
    field_simp

/-- For $\lambda > 0$, `arrivalMeasure (exponentialDensity lam)` coincides with Mathlib's canonical
exponential measure `ProbabilityTheory.expMeasure lam`. -/
theorem arrivalMeasure_exponentialDensity {lam : ℝ} :
    arrivalMeasure (exponentialDensity lam) = ProbabilityTheory.expMeasure lam := by
  rw [arrivalMeasure_def, TauCeti.Probability.expMeasure_eq_withDensity]
  refine withDensity_congr_ae ?_
  filter_upwards with t
  rw [ProbabilityTheory.exponentialPDF_eq]
  congr 1
  by_cases ht : 0 ≤ t
  · rw [ite_eq_left ht, ite_eq_left ht, exponentialDensity_apply_of_nonneg ht, neg_mul]
  · rw [ite_eq_right ht, ite_eq_right ht]

/-- Survival probability $R(t) = e^{-\lambda t}$ for the exponential arrival density at
$t \ge 0$. -/
theorem survivalProb_exponentialDensity {lam t : ℝ} (hlam : 0 < lam) (ht : 0 ≤ t) :
    survivalProb (exponentialDensity lam) t = Real.exp (-lam * t) := by
  have hdens := isArrivalDensity_exponentialDensity hlam
  have hsplit := MeasureTheory.setIntegral_union
    (Set.Ioc_disjoint_Ioi_same (a := (0 : ℝ)) (b := t)) measurableSet_Ioi
    (hdens.integrableOn.mono_set Set.Ioc_subset_Ioi_self)
    (hdens.integrableOn.mono_set (Set.Ioi_subset_Ioi ht))
  rw [Set.Ioc_union_Ioi_eq_Ioi ht, hdens.integral_Ioi_eq_one,
    ← intervalIntegral.integral_of_le ht] at hsplit
  have htail : ∫ τ in Set.Ioi t, exponentialDensity lam τ = Real.exp (-lam * t) := by
    have heq : ∫ τ in Set.Ioi t, exponentialDensity lam τ =
        ∫ τ in Set.Ioi t, lam * Real.exp (-lam * τ) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun τ hτ ↦ ?_
      exact exponentialDensity_apply_of_nonneg (ht.trans (le_of_lt hτ))
    rw [heq, MeasureTheory.integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr hlam) t]
    have hlam_ne : lam ≠ 0 := hlam.ne'
    field_simp
  rw [survivalProb_def]
  linarith

/-- Constant appearance rate $\lambda(t) = \lambda$ for the exponential arrival density at
$t \ge 0$. -/
theorem appearanceRate_exponentialDensity {lam t : ℝ} (hlam : 0 < lam) (ht : 0 ≤ t) :
    appearanceRate (exponentialDensity lam) t = lam := by
  rw [appearanceRate_def, exponentialDensity_apply_of_nonneg ht,
    survivalProb_exponentialDensity hlam ht]
  exact mul_div_cancel_right₀ _ (Real.exp_ne_zero _)

/-- On $(0, \infty)$, `appearanceRate (exponentialDensity lam) t` coincides with the
cumulative-hazard derivative $\frac{\mathrm{d}}{\mathrm{d}t}(-\log(1 - \mathrm{cdf}(\mu, t)))$ of
`ProbabilityTheory.expMeasure lam`. -/
theorem appearanceRate_exponentialDensity_eq_deriv_neg_log_one_sub_cdf {lam t : ℝ} (hlam : 0 < lam)
    (ht : 0 < t) :
    appearanceRate (exponentialDensity lam) t =
      deriv (fun s ↦ -Real.log (1 - cdf (ProbabilityTheory.expMeasure lam) s)) t := by
  have hcont : ContinuousAt (exponentialDensity lam) t := by
    have hev : exponentialDensity lam =ᶠ[𝓝 t] fun s ↦ lam * Real.exp (-lam * s) :=
      Filter.eventuallyEq_of_mem (Ioi_mem_nhds ht) fun s hs ↦
        exponentialDensity_apply_of_nonneg (le_of_lt hs)
    have hc : Continuous fun s : ℝ ↦ lam * Real.exp (-lam * s) :=
      continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
    exact hc.continuousAt.congr hev.symm
  have hR : 0 < survivalProb (exponentialDensity lam) t := by
    rw [survivalProb_exponentialDensity hlam ht.le]
    exact Real.exp_pos _
  rw [appearanceRate_eq_deriv_neg_log_one_sub_cdf (isArrivalDensity_exponentialDensity hlam) ht
    hcont hR, arrivalMeasure_exponentialDensity]

private theorem hasDerivAt_exp_primitive {lam : ℝ} (hlam : 0 < lam) (x : ℝ) :
    HasDerivAt (fun τ ↦ -(τ + 1 / lam) * Real.exp (-lam * τ))
      (x * (lam * Real.exp (-lam * x))) x := by
  have hd1 : HasDerivAt (fun τ ↦ -(τ + 1 / lam)) (-1) x :=
    ((hasDerivAt_id x).add_const (1 / lam)).neg
  have hd_lin : HasDerivAt (fun τ ↦ -lam * τ) (-lam) x := by
    simpa using (hasDerivAt_id x).const_mul (-lam)
  have hd2 : HasDerivAt (fun τ ↦ Real.exp (-lam * τ)) (Real.exp (-lam * x) * -lam) x :=
    (Real.hasDerivAt_exp (-lam * x)).comp x hd_lin
  convert hd1.mul hd2 using 1
  have hlam_ne : lam ≠ 0 := hlam.ne'
  field_simp
  ring

private theorem tendsto_exp_primitive_atTop {lam : ℝ} (hlam : 0 < lam) :
    Filter.Tendsto (fun τ ↦ -(τ + 1 / lam) * Real.exp (-lam * τ)) Filter.atTop (nhds 0) := by
  have hmul : Filter.Tendsto (fun τ ↦ lam * τ) Filter.atTop Filter.atTop :=
    Filter.tendsto_id.const_mul_atTop hlam
  have h1 : Filter.Tendsto (fun τ ↦ (lam * τ) * Real.exp (-lam * τ)) Filter.atTop (nhds 0) := by
    have hcomp : Filter.Tendsto (fun τ ↦ (lam * τ) ^ 1 * Real.exp (-(lam * τ)))
        Filter.atTop (nhds 0) :=
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hmul
    simpa [pow_one, neg_mul] using hcomp
  have h2 : Filter.Tendsto (fun τ ↦ Real.exp (-lam * τ)) Filter.atTop (nhds 0) := by
    have hcomp : Filter.Tendsto (fun τ ↦ Real.exp (-(lam * τ))) Filter.atTop (nhds 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp hmul
    simpa [neg_mul] using hcomp
  have heq : (fun τ ↦ -(τ + 1 / lam) * Real.exp (-lam * τ)) =
      fun τ ↦ -(1 / lam) * ((lam * τ) * Real.exp (-lam * τ)) -
        (1 / lam) * Real.exp (-lam * τ) := by
    ext τ
    have hlam_ne : lam ≠ 0 := hlam.ne'
    field_simp
    ring
  rw [heq]
  simpa using ((tendsto_const_nhds (x := -(1 / lam))).mul h1).sub
    ((tendsto_const_nhds (x := 1 / lam)).mul h2)

/-- Strategy A expected travel time $E_A[T_t] = d/v_b + 1/\lambda$ for the exponential arrival
density with rate $\lambda > 0$. -/
theorem expectedTravelTimeA_exponentialDensity {lam : ℝ} (hlam : 0 < lam) (d vb : ℝ) :
    expectedTravelTimeA (exponentialDensity lam) d vb = d / vb + 1 / lam := by
  rw [expectedTravelTimeA_def]
  have heq : ∫ τ in Set.Ioi (0 : ℝ), τ * exponentialDensity lam τ =
      ∫ τ in Set.Ioi (0 : ℝ), τ * (lam * Real.exp (-lam * τ)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun τ hτ ↦ ?_
    rw [exponentialDensity_apply_of_nonneg (le_of_lt hτ)]
  have hint : IntegrableOn (fun τ ↦ τ * (lam * Real.exp (-lam * τ))) (Set.Ioi 0) :=
    integrableOn_Ioi_deriv_of_nonneg' (fun x _ ↦ hasDerivAt_exp_primitive hlam x)
      (fun τ hτ ↦ mul_nonneg (le_of_lt hτ) (mul_nonneg hlam.le (Real.exp_nonneg _)))
      (tendsto_exp_primitive_atTop hlam)
  have hlim : Filter.Tendsto (fun b ↦ ∫ τ in (0 : ℝ)..b, τ * (lam * Real.exp (-lam * τ)))
      Filter.atTop (nhds (1 / lam)) := by
    have hsub : (fun b ↦ ∫ τ in (0 : ℝ)..b, τ * (lam * Real.exp (-lam * τ))) =
        fun b ↦ -(b + 1 / lam) * Real.exp (-lam * b) + 1 / lam := by
      ext b
      have hcont : Continuous (fun τ ↦ τ * (lam * Real.exp (-lam * τ))) :=
        continuous_id.mul (continuous_const.mul (Real.continuous_exp.comp
          (continuous_const.mul continuous_id)))
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x _ ↦ hasDerivAt_exp_primitive hlam x) (hcont.intervalIntegrable 0 b)]
      simp
    rw [hsub]
    simpa using (tendsto_exp_primitive_atTop hlam).add (tendsto_const_nhds (x := 1 / lam))
  rw [heq,
    tendsto_nhds_unique (intervalIntegral_tendsto_integral_Ioi 0 hint Filter.tendsto_id) hlim]

/-- Strategy C expected travel time
$E[T_t] = d/v_b + 1/\lambda + (T_\delta - 1/\lambda) e^{-\lambda T_W}$ for the exponential
arrival density with rate $\lambda > 0$ and $T_W \ge 0$. -/
theorem expectedTravelTime_exponentialDensity {lam : ℝ} (hlam : 0 < lam) (d vw vb : ℝ)
    {tw : ℝ} (htw : 0 ≤ tw) :
    expectedTravelTime (exponentialDensity lam) d vw vb tw =
      d / vb + 1 / lam + (travelTimeDiff d vw vb - 1 / lam) * Real.exp (-lam * tw) := by
  rw [expectedTravelTime_def]
  have hsurv := survivalProb_exponentialDensity hlam htw
  rw [survivalProb_def] at hsurv
  have hint_p : ∫ τ in (0 : ℝ)..tw, exponentialDensity lam τ = 1 - Real.exp (-lam * tw) := by
    linarith
  have hint_tp : ∫ τ in (0 : ℝ)..tw, τ * exponentialDensity lam τ =
      1 / lam - (tw + 1 / lam) * Real.exp (-lam * tw) := by
    have heq : ∫ τ in (0 : ℝ)..tw, τ * exponentialDensity lam τ =
        ∫ τ in (0 : ℝ)..tw, τ * (lam * Real.exp (-lam * τ)) := by
      refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
      rw [Set.uIcc_of_le htw] at hτ
      rw [exponentialDensity_apply_of_nonneg hτ.1]
    have hcont : Continuous (fun τ ↦ τ * (lam * Real.exp (-lam * τ))) :=
      continuous_id.mul (continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_id)))
    rw [heq, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ ↦ hasDerivAt_exp_primitive hlam x) (hcont.intervalIntegrable 0 tw)]
    simp
    ring
  have hfirst : ∫ τ in (0 : ℝ)..tw, (d / vb + τ) * exponentialDensity lam τ =
      (d / vb) * (1 - Real.exp (-lam * tw)) +
        (1 / lam - (tw + 1 / lam) * Real.exp (-lam * tw)) := by
    have hp_int : IntervalIntegrable (exponentialDensity lam) volume 0 tw :=
      (isArrivalDensity_exponentialDensity hlam).intervalIntegrable le_rfl htw
    have htp_int : IntervalIntegrable (fun τ ↦ τ * exponentialDensity lam τ) volume 0 tw :=
      hp_int.continuousOn_mul continuous_id.continuousOn
    have hfun : (fun τ ↦ (d / vb + τ) * exponentialDensity lam τ) =
        fun τ ↦ (d / vb) * exponentialDensity lam τ + τ * exponentialDensity lam τ := by
      ext τ; ring
    rw [hfun, intervalIntegral.integral_add (hp_int.const_mul (d / vb)) htp_int,
      intervalIntegral.integral_const_mul, hint_p, hint_tp]
  rw [hfirst, hint_p, travelTimeDiff_def]
  ring

/-- When $T_\delta < 1/\lambda$ for exponential arrivals ($\lambda > 0$), $E[T_t]$ is strictly
increasing on $[0, \infty)$ and Strategy B strictly outperforms Strategy A and every $T_W > 0$. -/
theorem expectedTravelTime_exponentialDensity_strictMonoOn_of_td_lt_inv {lam d vw vb : ℝ}
    (hlam : 0 < lam) (hlt : travelTimeDiff d vw vb < 1 / lam) :
    StrictMonoOn (expectedTravelTime (exponentialDensity lam) d vw vb) (Set.Ici 0) ∧
      expectedTravelTimeB d vw < expectedTravelTimeA (exponentialDensity lam) d vb := by
  refine ⟨fun s hs t ht hst ↦ ?_, ?_⟩
  · rw [expectedTravelTime_exponentialDensity hlam d vw vb hs,
      expectedTravelTime_exponentialDensity hlam d vw vb ht]
    have hexp : Real.exp (-lam * t) < Real.exp (-lam * s) :=
      Real.exp_lt_exp.mpr (by nlinarith)
    have hneg : travelTimeDiff d vw vb - 1 / lam < 0 := sub_neg.mpr hlt
    nlinarith
  · rw [expectedTravelTimeB_def, expectedTravelTimeA_exponentialDensity hlam d vb]
    rw [travelTimeDiff_def] at hlt
    linarith

/-- When $1/\lambda < T_\delta$ for exponential arrivals ($\lambda > 0$), $E[T_t]$ is strictly
decreasing on $[0, \infty)$ and Strategy A strictly outperforms Strategy B and every $T_W \ge 0$. -/
theorem expectedTravelTime_exponentialDensity_strictAntiOn_of_inv_lt_td {lam d vw vb : ℝ}
    (hlam : 0 < lam) (hlt : 1 / lam < travelTimeDiff d vw vb) :
    StrictAntiOn (expectedTravelTime (exponentialDensity lam) d vw vb) (Set.Ici 0) ∧
      (∀ tw, 0 ≤ tw →
        expectedTravelTimeA (exponentialDensity lam) d vb <
          expectedTravelTime (exponentialDensity lam) d vw vb tw) ∧
      expectedTravelTimeA (exponentialDensity lam) d vb < expectedTravelTimeB d vw := by
  have hanti : StrictAntiOn (expectedTravelTime (exponentialDensity lam) d vw vb) (Set.Ici 0) := by
    intro s hs t ht hst
    rw [expectedTravelTime_exponentialDensity hlam d vw vb hs,
      expectedTravelTime_exponentialDensity hlam d vw vb ht]
    have hexp : Real.exp (-lam * t) < Real.exp (-lam * s) :=
      Real.exp_lt_exp.mpr (by nlinarith)
    have hpos : 0 < travelTimeDiff d vw vb - 1 / lam := sub_pos.mpr hlt
    nlinarith
  refine ⟨hanti, fun tw htw ↦ ?_, ?_⟩
  · rw [expectedTravelTimeA_exponentialDensity hlam d vb,
      expectedTravelTime_exponentialDensity hlam d vw vb htw]
    have hpos : 0 < (travelTimeDiff d vw vb - 1 / lam) * Real.exp (-lam * tw) :=
      mul_pos (sub_pos.mpr hlt) (Real.exp_pos _)
    linarith
  · rw [expectedTravelTimeB_def, expectedTravelTimeA_exponentialDensity hlam d vb]
    rw [travelTimeDiff_def] at hlt
    linarith

/-- When the mean exponential inter-arrival time $1/\lambda$ equals $T_\delta$, the expected
travel time equals Strategy B's walking time $d/v_w$ regardless of the waiting threshold
$T_W \ge 0$. -/
theorem expectedTravelTime_exponentialDensity_eq_of_inv_eq {lam d vw vb tw : ℝ} (hlam : 0 < lam)
    (hinv : 1 / lam = travelTimeDiff d vw vb) (htw : 0 ≤ tw) :
    expectedTravelTime (exponentialDensity lam) d vw vb tw = expectedTravelTimeB d vw := by
  rw [expectedTravelTime_exponentialDensity hlam d vw vb htw, hinv, sub_self, zero_mul, add_zero,
    expectedTravelTimeB_def, travelTimeDiff_def]
  ring

end Papers.arxiv_0802_3653
