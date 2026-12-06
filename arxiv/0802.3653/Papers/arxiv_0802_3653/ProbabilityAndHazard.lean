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
public import TauCeti.Probability.Hazard

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.Probability.Density

/-!
# Arrival Probability Measures, Expectations, and Hazard Reconstruction

Canonical probability-measure bridges for the single-stop walking-versus-waiting model together
with general hazard-rate reconstruction and sharpness counterexamples.

## Main declarations

- `arrivalMeasure`, `isProbabilityMeasure_arrivalMeasure`, `survivalProb_eq_one_sub_cdf`,
  `hasDerivAt_neg_log_one_sub_cdf_arrivalMeasure`, `appearanceRate_eq_deriv_neg_log_one_sub_cdf`:
  canonical probability measure on $[0, \infty)$ induced by an arrival density $p$, identifying
  `survivalProb` with $1 - \mathrm{cdf}(\mu, t)$ and `appearanceRate` with the cumulative-hazard
  derivative $\frac{\mathrm{d}}{\mathrm{d}t}(-\log(1 - \mathrm{cdf}(\mu, t)))$.
- `strategyCTravelTime`, `expectedTravelTime_eq_integral_arrivalMeasure`,
  `expectedTravelTimeA_eq_integral_arrivalMeasure`,
  `expectedTravelTimeB_eq_integral_arrivalMeasure`, `integral_id_arrivalMeasure`: Lebesgue
  expectation identities showing that Eq. `(1)` and Eq. `(19)` equal the true expectations under
  `arrivalMeasure p`.
- `hazardSurvival`, `hazardDensity`, `truncatedHazardDensity`, `survivalProb_hazardDensity`,
  `appearanceRate_hazardDensity`, `integral_hazardDensity_Ioc_eq_one`,
  `isArrivalDensity_hazardDensity_of_tendsto_atTop`, `isArrivalDensity_truncatedHazardDensity`:
  general hazard-rate reconstruction for any nonnegative locally interval-integrable hazard
  rate $\lambda$ with diverging cumulative hazard on $(0, \infty)$ or $(0, T)$.
- `survivalProb_eq_hazardSurvival_appearanceRate`, `no_isArrivalDensity_of_appearanceRate_exp_neg`,
  `no_isArrivalDensity_of_appearanceRate_const_one_Ioo`: counterexamples showing why local
  integrability and diverging cumulative hazard $\int_0^T \lambda = \infty$ are necessary for the
  reconstruction claim in line 139 of `main.tex`.

## Source correspondence

Formalizes the probabilistic interpretation and hazard-rate reconstruction of
`main.tex` (`arXiv:0802.3653v1`):
- Lines 95, `\label{eq:exptt}`, `\label{eq:exptta}`: `arrivalMeasure`, `strategyCTravelTime`,
  `expectedTravelTime_eq_integral_arrivalMeasure`, `expectedTravelTimeA_eq_integral_arrivalMeasure`,
  `expectedTravelTimeB_eq_integral_arrivalMeasure`, `integral_id_arrivalMeasure`.
- `\label{eq:rdef}`, `\label{eq:expttopt}`: `survivalProb_eq_one_sub_cdf`,
  `hasDerivAt_neg_log_one_sub_cdf_arrivalMeasure`, `appearanceRate_eq_deriv_neg_log_one_sub_cdf`.
- Line 139 (hazard-rate reconstruction): `hazardSurvival`, `hazardDensity`,
  `truncatedHazardDensity`, `survivalProb_hazardDensity`, `appearanceRate_hazardDensity`,
  `integral_hazardDensity_Ioc_eq_one`, `isArrivalDensity_hazardDensity_of_tendsto_atTop`,
  `isArrivalDensity_truncatedHazardDensity`.

## Formalization notes

Documents and provides counterexamples (`no_isArrivalDensity_of_appearanceRate_exp_neg`,
`no_isArrivalDensity_of_appearanceRate_const_one_Ioo`) for line 139 of
`main.tex`: a nonnegative measurable function $\lambda$ on $(0, T)$
reconstructs a genuine arrival probability density with $p(t) = R(t) = 0$ on $[T, \infty)$ when
$\lambda$ is locally integrable on $[0, T)$ and has diverging cumulative hazard
$\int_0^T \lambda(\tau)\,\mathrm{d}\tau = \infty$.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_0802_3653

/-! ### Canonical arrival probability measure and expectation identities -/

/-- Canonical Borel measure on $\mathbb{R}$ with density $p(t)\,\mathbf{1}_{[0, \infty)}(t)$. -/
noncomputable def arrivalMeasure (p : ℝ → ℝ) : Measure ℝ :=
  MeasureTheory.volume.withDensity fun τ ↦ ENNReal.ofReal (if 0 ≤ τ then p τ else 0)

/-- Definitional expansion of `arrivalMeasure`. -/
theorem arrivalMeasure_def (p : ℝ → ℝ) :
    arrivalMeasure p =
      MeasureTheory.volume.withDensity fun τ ↦ ENNReal.ofReal (if 0 ≤ τ then p τ else 0) :=
  rfl

private theorem arrivalMeasure_density_aemeasurable {p : ℝ → ℝ} (hp : IsArrivalDensity p) :
    AEMeasurable (fun τ ↦ if 0 ≤ τ then p τ else 0) volume := by
  have hind : (fun τ ↦ if 0 ≤ τ then p τ else 0) = (Set.Ici 0).indicator p := by
    ext τ
    simp [Set.indicator_apply]
  rw [hind, aemeasurable_indicator_iff measurableSet_Ici,
    Measure.restrict_congr_set Ioi_ae_eq_Ici.symm]
  exact hp.integrableOn.aemeasurable

private theorem arrivalMeasure_density_nonneg {p : ℝ → ℝ} (hp : IsArrivalDensity p) (τ : ℝ) :
    0 ≤ if 0 ≤ τ then p τ else 0 := by
  split_ifs with h
  · exact hp.nonneg h
  · exact le_rfl

private theorem nullSingletonClass_arrivalMeasure (p : ℝ → ℝ) :
    NullSingletonClass (arrivalMeasure p) :=
  ⟨fun x ↦ withDensity_absolutelyContinuous _ _ (measure_singleton x)⟩

/-- `arrivalMeasure p` assigns zero mass to $(-\infty, 0)$. -/
theorem arrivalMeasure_Iio_zero (p : ℝ → ℝ) : arrivalMeasure p (Set.Iio 0) = 0 := by
  rw [arrivalMeasure_def, withDensity_apply _ measurableSet_Iio]
  refine setLIntegral_eq_zero measurableSet_Iio fun τ hτ ↦ ?_
  simp [not_le.mpr hτ]

/-- For an arrival probability density $p$, `arrivalMeasure p` is a probability measure. -/
theorem isProbabilityMeasure_arrivalMeasure {p : ℝ → ℝ} (hp : IsArrivalDensity p) :
    IsProbabilityMeasure (arrivalMeasure p) := by
  let q : ℝ → ℝ := fun τ ↦ if 0 ≤ τ then p τ else 0
  have hqnn : ∀ τ, 0 ≤ q τ := arrivalMeasure_density_nonneg hp
  have hq_ae_Ioi : q =ᵐ[volume.restrict (Set.Ioi 0)] p := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
    exact ite_eq_left (le_of_lt hτ)
  have hq_int_Ioi : IntegrableOn q (Set.Ioi 0) := hp.integrableOn.congr_fun_ae hq_ae_Ioi.symm
  have hIio : arrivalMeasure p (Set.Iio 0) = 0 := arrivalMeasure_Iio_zero p
  have hIic : arrivalMeasure p (Set.Iic 0) = 0 := by
    have : NullSingletonClass (arrivalMeasure p) := nullSingletonClass_arrivalMeasure p
    have hsplit : Set.Iic (0 : ℝ) = Set.Iio 0 ∪ {0} := by
      ext x
      simp [le_iff_lt_or_eq]
    rw [hsplit, measure_union_null hIio (measure_singleton 0)]
  refine ⟨?_⟩
  rw [← Set.Iic_union_Ioi (a := (0 : ℝ)),
    measure_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi, hIic, zero_add,
    arrivalMeasure_def, withDensity_apply _ measurableSet_Ioi,
    ← ofReal_integral_eq_lintegral_ofReal hq_int_Ioi (ae_of_all _ hqnn),
    setIntegral_congr_fun measurableSet_Ioi fun τ hτ ↦ ite_eq_left (le_of_lt hτ),
    hp.integral_Ioi_eq_one, ENNReal.ofReal_one]

/-- For an arrival density $p$ and $t \ge 0$, `survivalProb p t` agrees with the complementary
cumulative distribution function $1 - \mathrm{cdf}(\mu, t)$ of `arrivalMeasure p`. -/
theorem survivalProb_eq_one_sub_cdf {p : ℝ → ℝ} (hp : IsArrivalDensity p) {t : ℝ} (ht : 0 ≤ t) :
    survivalProb p t = 1 - cdf (arrivalMeasure p) t := by
  have : IsProbabilityMeasure (arrivalMeasure p) := isProbabilityMeasure_arrivalMeasure hp
  have : NullSingletonClass (arrivalMeasure p) := nullSingletonClass_arrivalMeasure p
  have hcdf0 : cdf (arrivalMeasure p) 0 = 0 :=
    Measure.cdf_eq_zero_of_measure_Iio_eq_zero (arrivalMeasure p) (arrivalMeasure_Iio_zero p)
  have hcdf_t : cdf (arrivalMeasure p) t = ∫ τ in (0 : ℝ)..t, p τ := by
    have hsub := TauCeti.Probability.cdf_sub_cdf_eq_integral_of_eq_withDensity
      (arrivalMeasure_def p) (arrivalMeasure_density_aemeasurable hp)
      (ae_of_all _ (arrivalMeasure_density_nonneg hp)) 0 t
    rw [hcdf0, sub_zero, intervalIntegral.integral_of_le ht] at hsub
    rw [hsub, intervalIntegral.integral_of_le ht]
    refine setIntegral_congr_fun measurableSet_Ioc fun τ hτ ↦ ?_
    exact ite_eq_left (le_of_lt hτ.1)
  rw [survivalProb_def, hcdf_t]

/-- At any $t > 0$ where an arrival density $p$ is continuous with $R(t) > 0$, the cumulative
hazard $-\log(1 - \mathrm{cdf}(\mu, \cdot))$ of `arrivalMeasure p` has derivative
`appearanceRate p t` at $t$. -/
theorem hasDerivAt_neg_log_one_sub_cdf_arrivalMeasure {p : ℝ → ℝ} (hp : IsArrivalDensity p)
    {t : ℝ} (ht : 0 < t) (hcont : ContinuousAt p t) (hR : 0 < survivalProb p t) :
    HasDerivAt (fun s ↦ -Real.log (1 - cdf (arrivalMeasure p) s)) (appearanceRate p t) t := by
  have : IsProbabilityMeasure (arrivalMeasure p) := isProbabilityMeasure_arrivalMeasure hp
  let q : ℝ → ℝ := fun τ ↦ if 0 ≤ τ then p τ else 0
  have hq_eq : q =ᶠ[𝓝 t] p := by
    filter_upwards [Ioi_mem_nhds ht] with τ hτ
    exact ite_eq_left (le_of_lt hτ)
  have hq_cont : ContinuousAt q t := hcont.congr hq_eq.symm
  have hcdf_deriv : HasDerivAt (cdf (arrivalMeasure p)) (p t) t := by
    have hd := TauCeti.Probability.hasDerivAt_cdf_of_eq_withDensity
      (arrivalMeasure_def p) (arrivalMeasure_density_aemeasurable hp)
      (ae_of_all _ (arrivalMeasure_density_nonneg hp)) hq_cont
    simpa [q, ht.le] using hd
  have hcdf_lt : cdf (arrivalMeasure p) t < 1 := by
    have hsurv := survivalProb_eq_one_sub_cdf hp ht.le
    linarith
  have hhaz := TauCeti.Probability.hasDerivAt_neg_log_one_sub_cdf hcdf_deriv hcdf_lt
  rwa [← survivalProb_eq_one_sub_cdf hp ht.le, ← appearanceRate_def] at hhaz

/-- At any $t > 0$ where an arrival density $p$ is continuous with $R(t) > 0$, `appearanceRate p t`
equals the cumulative-hazard derivative
$\frac{\mathrm{d}}{\mathrm{d}t}(-\log(1 - \mathrm{cdf}(\mu, t)))$ of `arrivalMeasure p`. -/
theorem appearanceRate_eq_deriv_neg_log_one_sub_cdf {p : ℝ → ℝ} (hp : IsArrivalDensity p)
    {t : ℝ} (ht : 0 < t) (hcont : ContinuousAt p t) (hR : 0 < survivalProb p t) :
    appearanceRate p t = deriv (fun s ↦ -Real.log (1 - cdf (arrivalMeasure p) s)) t :=
  (hasDerivAt_neg_log_one_sub_cdf_arrivalMeasure hp ht hcont hR).deriv.symm

/-- Random travel time under Strategy C as a function of bus arrival time $\tau$:
$d/v_b + \tau$ if the bus arrives by $T_W$, and $d/v_w + T_W$ otherwise. -/
noncomputable def strategyCTravelTime (d vw vb tw τ : ℝ) : ℝ :=
  if τ ≤ tw then d / vb + τ else d / vw + tw

/-- Definitional expansion of `strategyCTravelTime`. -/
theorem strategyCTravelTime_def (d vw vb tw τ : ℝ) :
    strategyCTravelTime d vw vb tw τ = if τ ≤ tw then d / vb + τ else d / vw + tw := rfl

/-- For an arrival density $p$ and waiting threshold $T_W \ge 0$, `expectedTravelTime p d vw vb tw`
equals the expectation $\int T_t(\tau)\,\mathrm{d}\mu(\tau)$ of `strategyCTravelTime` under
`arrivalMeasure p`. -/
theorem expectedTravelTime_eq_integral_arrivalMeasure {p : ℝ → ℝ} (hp : IsArrivalDensity p)
    {tw : ℝ} (htw : 0 ≤ tw) (d vw vb : ℝ) :
    ∫ τ, strategyCTravelTime d vw vb tw τ ∂(arrivalMeasure p) =
      expectedTravelTime p d vw vb tw := by
  let q : ℝ → ℝ := fun τ ↦ if 0 ≤ τ then p τ else 0
  let f : ℝ → ℝ := fun τ ↦ q τ * strategyCTravelTime d vw vb tw τ
  have hIio : IntegrableOn f (Set.Iio 0) := by
    refine (integrableOn_zero (μ := volume) (s := Set.Iio 0)).congr_fun ?_ measurableSet_Iio
    intro τ hτ
    simp [f, q, not_le.mpr hτ]
  have hIic : IntegrableOn f (Set.Iic 0) := by
    rw [IntegrableOn, Measure.restrict_congr_set Iio_ae_eq_Iic.symm]
    exact hIio
  have hIoc : IntegrableOn f (Set.Ioc 0 tw) := by
    have hp_oc : IntegrableOn p (Set.Ioc 0 tw) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le htw).mp (hp.intervalIntegrable le_rfl htw)
    have hp_cc : IntegrableOn p (Set.Icc 0 tw) :=
      (integrableOn_Icc_iff_integrableOn_Ioc).mpr hp_oc
    have hmul : IntegrableOn (fun τ ↦ (d / vb + τ) * p τ) (Set.Icc 0 tw) :=
      hp_cc.continuousOn_mul (continuousOn_const.add continuousOn_id) isCompact_Icc
    refine (hmul.mono_set Set.Ioc_subset_Icc_self).congr_fun (fun τ hτ ↦ ?_) measurableSet_Ioc
    simp only [f, q, strategyCTravelTime_def, ite_eq_left hτ.1.le, ite_eq_left hτ.2]
    ring
  have hIoi_tw : IntegrableOn f (Set.Ioi tw) := by
    have hp_tail : IntegrableOn p (Set.Ioi tw) := hp.integrableOn.mono_set (Set.Ioi_subset_Ioi htw)
    have hmul_tail : IntegrableOn (fun τ ↦ p τ * (d / vw + tw)) (Set.Ioi tw) :=
      hp_tail.mul_const (d / vw + tw)
    refine hmul_tail.congr_fun (fun τ hτ ↦ ?_) measurableSet_Ioi
    simp only [f, q, strategyCTravelTime_def, ite_eq_left (htw.trans hτ.le),
      ite_eq_right (not_le.mpr hτ)]
  have hIoi0 : IntegrableOn f (Set.Ioi 0) := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi htw]
    exact hIoc.union hIoi_tw
  rw [arrivalMeasure_def, TauCeti.Probability.integral_withDensity_ofReal
    (arrivalMeasure_density_aemeasurable hp) (ae_of_all _ (arrivalMeasure_density_nonneg hp))]
  simp only [smul_eq_mul]
  change ∫ τ, f τ = expectedTravelTime p d vw vb tw
  rw [← setIntegral_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ)),
    setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hIic hIoi0]
  have hzero : ∫ τ in Set.Iic (0 : ℝ), f τ = 0 := by
    rw [setIntegral_congr_set Iio_ae_eq_Iic.symm]
    exact setIntegral_eq_zero_of_forall_eq_zero fun τ hτ ↦ by simp [f, q, not_le.mpr hτ]
  rw [hzero, zero_add, ← Set.Ioc_union_Ioi_eq_Ioi htw,
    setIntegral_union (Set.Ioc_disjoint_Ioi_same (a := (0 : ℝ)) (b := tw)) measurableSet_Ioi
      hIoc hIoi_tw]
  have hfirst : ∫ τ in Set.Ioc 0 tw, f τ = ∫ τ in (0 : ℝ)..tw, (d / vb + τ) * p τ := by
    rw [intervalIntegral.integral_of_le htw]
    refine setIntegral_congr_fun measurableSet_Ioc fun τ hτ ↦ ?_
    simp only [f, q, strategyCTravelTime_def, ite_eq_left hτ.1.le, ite_eq_left hτ.2]
    ring
  have htail_p : ∫ τ in Set.Ioi tw, p τ = 1 - ∫ τ in (0 : ℝ)..tw, p τ := by
    have hsplit := MeasureTheory.setIntegral_union
      (Set.Ioc_disjoint_Ioi_same (a := (0 : ℝ)) (b := tw)) measurableSet_Ioi
      (hp.integrableOn.mono_set Set.Ioc_subset_Ioi_self)
      (hp.integrableOn.mono_set (Set.Ioi_subset_Ioi htw))
    rw [Set.Ioc_union_Ioi_eq_Ioi htw, hp.integral_Ioi_eq_one,
      ← intervalIntegral.integral_of_le htw] at hsplit
    linarith
  have hsecond : ∫ τ in Set.Ioi tw, f τ = (1 - ∫ τ in (0 : ℝ)..tw, p τ) * (d / vw + tw) := by
    have heq : ∫ τ in Set.Ioi tw, f τ = ∫ τ in Set.Ioi tw, p τ * (d / vw + tw) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun τ hτ ↦ ?_
      simp only [f, q, strategyCTravelTime_def, ite_eq_left (htw.trans hτ.le),
        ite_eq_right (not_le.mpr hτ)]
    rw [heq, MeasureTheory.integral_mul_const, htail_p]
  rw [hfirst, hsecond, expectedTravelTime_def]

/-- For an arrival density $p$, `expectedTravelTimeB d vw` equals the expectation of the constant
walking time $d / v_w$ under `arrivalMeasure p`. -/
theorem expectedTravelTimeB_eq_integral_arrivalMeasure {p : ℝ → ℝ} (hp : IsArrivalDensity p)
    (d vw : ℝ) :
    ∫ _, d / vw ∂(arrivalMeasure p) = expectedTravelTimeB d vw := by
  have : IsProbabilityMeasure (arrivalMeasure p) := isProbabilityMeasure_arrivalMeasure hp
  rw [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul,
    expectedTravelTimeB_def]

/-- For an arrival density $p$ with finite mean, the expected bus arrival time
$\int \tau\,\mathrm{d}\mu(\tau)$ under `arrivalMeasure p` equals
$\int_0^\infty \tau p(\tau)\,\mathrm{d}\tau$. -/
theorem integral_id_arrivalMeasure {p : ℝ → ℝ} (hp : IsArrivalDensity p) :
    ∫ τ : ℝ, τ ∂(arrivalMeasure p) = ∫ τ in Set.Ioi (0 : ℝ), τ * p τ := by
  let q : ℝ → ℝ := fun τ ↦ if 0 ≤ τ then p τ else 0
  rw [arrivalMeasure_def, TauCeti.Probability.integral_withDensity_ofReal
    (arrivalMeasure_density_aemeasurable hp) (ae_of_all _ (arrivalMeasure_density_nonneg hp))]
  simp only [smul_eq_mul]
  have heq_univ : ∫ τ : ℝ, q τ * τ = ∫ τ in Set.Iic (0 : ℝ) ∪ Set.Ioi (0 : ℝ), q τ * τ := by
    rw [Set.Iic_union_Ioi, setIntegral_univ]
  have hIic : ∫ τ in Set.Iic (0 : ℝ), q τ * τ = 0 := by
    rw [setIntegral_congr_set Iio_ae_eq_Iic.symm]
    exact setIntegral_eq_zero_of_forall_eq_zero fun τ hτ ↦ by simp [q, not_le.mpr hτ]
  have hIoi : ∫ τ in Set.Ioi (0 : ℝ), q τ * τ = ∫ τ in Set.Ioi (0 : ℝ), τ * p τ := by
    refine setIntegral_congr_fun measurableSet_Ioi fun τ hτ ↦ ?_
    simp only [q, ite_eq_left hτ.le]
    ring
  by_cases hint : IntegrableOn (fun τ ↦ τ * p τ) (Set.Ioi (0 : ℝ))
  · have hq_Iic : IntegrableOn (fun τ ↦ q τ * τ) (Set.Iic 0) := by
      rw [IntegrableOn, Measure.restrict_congr_set Iio_ae_eq_Iic.symm]
      exact (integrableOn_zero (μ := volume) (s := Set.Iio 0)).congr_fun
        (fun τ hτ ↦ by simp [q, not_le.mpr hτ]) measurableSet_Iio
    have hq_Ioi : IntegrableOn (fun τ ↦ q τ * τ) (Set.Ioi 0) := by
      refine hint.congr_fun (fun τ hτ ↦ ?_) measurableSet_Ioi
      simp only [q, ite_eq_left hτ.le]
      ring
    rw [heq_univ, setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hq_Iic hq_Ioi,
      hIic, zero_add, hIoi]
  · have hnot : ¬ Integrable (fun τ ↦ q τ * τ) volume := by
      intro h
      apply hint
      refine (h.integrableOn (s := Set.Ioi 0)).congr_fun (fun τ hτ ↦ ?_) measurableSet_Ioi
      simp only [q, ite_eq_left hτ.le]
      ring
    rw [integral_undef hnot, integral_undef hint]

/-- For an arrival density $p$ with finite mean, `expectedTravelTimeA p d vb` equals the
expectation $\int (d/v_b + \tau)\,\mathrm{d}\mu(\tau)$ under `arrivalMeasure p`. -/
theorem expectedTravelTimeA_eq_integral_arrivalMeasure {p : ℝ → ℝ} (hp : IsArrivalDensity p)
    (hint : MeasureTheory.IntegrableOn (fun τ ↦ τ * p τ) (Set.Ioi 0)) (d vb : ℝ) :
    ∫ τ : ℝ, (d / vb + τ) ∂(arrivalMeasure p) = expectedTravelTimeA p d vb := by
  have : IsProbabilityMeasure (arrivalMeasure p) := isProbabilityMeasure_arrivalMeasure hp
  have hint_id : Integrable (fun τ : ℝ ↦ τ) (arrivalMeasure p) := by
    rw [arrivalMeasure_def, TauCeti.Probability.integrable_withDensity_ofReal_iff
      (arrivalMeasure_density_aemeasurable hp) (ae_of_all _ (arrivalMeasure_density_nonneg hp))]
    simp only [smul_eq_mul]
    rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
    refine IntegrableOn.union ?_ ?_
    · rw [IntegrableOn, Measure.restrict_congr_set Iio_ae_eq_Iic.symm]
      exact (integrableOn_zero (μ := volume) (s := Set.Iio 0)).congr_fun
        (fun τ hτ ↦ by simp [not_le.mpr hτ]) measurableSet_Iio
    · refine hint.congr_fun (fun τ hτ ↦ ?_) measurableSet_Ioi
      simp only [ite_eq_left hτ.le]
      ring
  rw [integral_add (integrable_const _) hint_id, integral_const, measureReal_def, measure_univ,
    ENNReal.toReal_one, one_smul, integral_id_arrivalMeasure hp, expectedTravelTimeA_def]

/-! ### General hazard-rate reconstruction -/

/-- Survival function $R(t) = \exp\!\left(-\int_0^t \lambda(\tau)\,\mathrm{d}\tau\right)$
reconstructed from a hazard rate $\lambda$. -/
noncomputable def hazardSurvival (lam : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.exp (-∫ τ in (0 : ℝ)..t, lam τ)

/-- Definitional expansion of `hazardSurvival`. -/
theorem hazardSurvival_def (lam : ℝ → ℝ) (t : ℝ) :
    hazardSurvival lam t = Real.exp (-∫ τ in (0 : ℝ)..t, lam τ) := rfl

/-- Reconstructed survival at $t = 0$ equals $1$. -/
@[simp]
theorem hazardSurvival_zero (lam : ℝ → ℝ) : hazardSurvival lam 0 = 1 := by
  simp [hazardSurvival_def]

/-- Reconstructed survival is strictly positive everywhere. -/
theorem hazardSurvival_pos (lam : ℝ → ℝ) (t : ℝ) : 0 < hazardSurvival lam t :=
  Real.exp_pos _

/-- Arrival density $p(t) = \lambda(t) \exp\!\left(-\int_0^t \lambda(\tau)\,\mathrm{d}\tau\right)$
reconstructed from a hazard rate $\lambda$. -/
noncomputable def hazardDensity (lam : ℝ → ℝ) (t : ℝ) : ℝ :=
  lam t * hazardSurvival lam t

/-- Definitional expansion of `hazardDensity`. -/
theorem hazardDensity_def (lam : ℝ → ℝ) (t : ℝ) :
    hazardDensity lam t = lam t * hazardSurvival lam t := rfl

/-- Truncated arrival density supported on $[0, T)$ reconstructed from a hazard rate $\lambda$ on
$(0, T)$, vanishing for $t \ge T$. -/
noncomputable def truncatedHazardDensity (T : ℝ) (lam : ℝ → ℝ) : ℝ → ℝ :=
  Set.indicator (Set.Ico 0 T) (hazardDensity lam)

/-- Definitional expansion of `truncatedHazardDensity`. -/
theorem truncatedHazardDensity_def (T : ℝ) (lam : ℝ → ℝ) :
    truncatedHazardDensity T lam = Set.indicator (Set.Ico 0 T) (hazardDensity lam) := rfl

/-- Evaluation of `truncatedHazardDensity T lam` inside $[0, T)$. -/
theorem truncatedHazardDensity_apply_of_mem {T : ℝ} (lam : ℝ → ℝ) {t : ℝ} (ht : t ∈ Set.Ico 0 T) :
    truncatedHazardDensity T lam t = hazardDensity lam t :=
  Set.indicator_of_mem ht _

/-- Evaluation of `truncatedHazardDensity T lam` outside $[0, T)$. -/
theorem truncatedHazardDensity_apply_of_notMem {T : ℝ} (lam : ℝ → ℝ) {t : ℝ}
    (ht : t ∉ Set.Ico 0 T) :
    truncatedHazardDensity T lam t = 0 :=
  Set.indicator_of_notMem ht _

/-- For any hazard rate $\lambda$ interval-integrable on $[0, t]$ ($t \ge 0$), the survival
function of `hazardDensity lam` equals `hazardSurvival lam` without requiring continuity. -/
theorem survivalProb_hazardDensity {lam : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hint : IntervalIntegrable lam volume 0 t) :
    survivalProb (hazardDensity lam) t = hazardSurvival lam t := by
  let F : ℝ → ℝ := fun u ↦ ∫ τ in (0 : ℝ)..u, lam τ
  have hF_ac : AbsolutelyContinuousOnInterval F 0 t :=
    hint.absolutelyContinuousOnInterval_intervalIntegral' (by simp [ht])
  have hF_deriv : ∀ᵐ s, s ∈ Set.uIoc 0 t → HasDerivAt F (lam s) s := by
    filter_upwards [hint.ae_hasDerivAt_integral] with s hs hs_mem
    exact hs (Set.uIoc_subset_uIcc hs_mem) 0 (by simp [ht])
  let φ : ℝ → ℝ := fun x ↦ -Real.exp (-x)
  have hφ : ContDiff ℝ 1 φ := (Real.contDiff_exp.comp contDiff_id.neg).neg
  have hftc := hF_ac.integral_fderiv_apply_eq_sub hF_deriv hφ
  have hderiv_eq : ∀ s : ℝ, fderiv ℝ φ (F s) (lam s) = hazardDensity lam s := fun s ↦ by
    have hd : HasDerivAt φ (Real.exp (-F s)) (F s) := by
      have h1 : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (Real.exp (-F s) * -1) (F s) :=
        (Real.hasDerivAt_exp (-F s)).comp (F s) (hasDerivAt_id (F s)).neg
      convert h1.neg using 1
      ring
    rw [hd.hasFDerivAt.fderiv, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul,
      hazardDensity_def, hazardSurvival_def]
  have hsub_eq : φ (F t) - φ (F 0) = 1 - hazardSurvival lam t := by
    simp [φ, F, hazardSurvival_def]
    ring
  simp_rw [hderiv_eq] at hftc
  rw [survivalProb_def, hftc, hsub_eq]
  ring

/-- For any hazard rate $\lambda$ interval-integrable on $[0, t]$ ($t \ge 0$), the appearance rate
of `hazardDensity lam` recovers $\lambda(t)$. -/
theorem appearanceRate_hazardDensity {lam : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hint : IntervalIntegrable lam volume 0 t) :
    appearanceRate (hazardDensity lam) t = lam t := by
  rw [appearanceRate_def, survivalProb_hazardDensity ht hint, hazardDensity_def]
  exact mul_div_cancel_right₀ _ (hazardSurvival_pos lam t).ne'

/-- If a locally interval-integrable hazard rate $\lambda$ on $[0, T)$ ($T > 0$) has diverging
cumulative hazard as $t \to T^-$, then $\int_0^t \mathrm{hazardDensity}(\lambda) \to 1$ as
$t \to T^-$. -/
theorem integral_hazardDensity_Ioc_eq_one {lam : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hint : ∀ t ∈ Set.Ico 0 T, IntervalIntegrable lam volume 0 t)
    (hlim : Filter.Tendsto (fun t ↦ ∫ τ in (0 : ℝ)..t, lam τ)
      (nhdsWithin T (Set.Iio T)) Filter.atTop) :
    Filter.Tendsto (fun t ↦ ∫ τ in (0 : ℝ)..t, hazardDensity lam τ)
      (nhdsWithin T (Set.Iio T)) (nhds 1) := by
  have hev : (fun t ↦ ∫ τ in (0 : ℝ)..t, hazardDensity lam τ) =ᶠ[nhdsWithin T (Set.Iio T)]
      fun t ↦ 1 - Real.exp (-∫ τ in (0 : ℝ)..t, lam τ) := by
    filter_upwards [Ioo_mem_nhdsLT hT] with t ht
    have hsurv := survivalProb_hazardDensity ht.1.le (hint t ⟨ht.1.le, ht.2⟩)
    rw [survivalProb_def, hazardSurvival_def] at hsurv
    linarith
  refine Filter.Tendsto.congr' hev.symm ?_
  have hexp : Filter.Tendsto (fun t ↦ Real.exp (-∫ τ in (0 : ℝ)..t, lam τ))
      (nhdsWithin T (Set.Iio T)) (nhds 0) :=
    Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp hlim)
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hexp

private theorem integrableOn_hazardDensity_Ioc {lam : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hint : IntervalIntegrable lam volume 0 t) :
    IntegrableOn (hazardDensity lam) (Set.Ioc 0 t) := by
  have hint_u : IntegrableOn lam (Set.uIcc 0 t) volume := by
    rw [Set.uIcc_of_le ht]
    exact (integrableOn_Icc_iff_integrableOn_Ioc).mpr
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp hint)
  have hcont_int : ContinuousOn (fun s ↦ ∫ τ in (0 : ℝ)..s, lam τ) (Set.Icc 0 t) := by
    rw [← Set.uIcc_of_le ht]
    exact intervalIntegral.continuousOn_primitive_interval hint_u
  have hcont_surv : ContinuousOn (hazardSurvival lam) (Set.Icc 0 t) :=
    Real.continuous_exp.comp_continuousOn hcont_int.neg
  have hint_cc : IntegrableOn lam (Set.Icc 0 t) := by
    rwa [Set.uIcc_of_le ht] at hint_u
  have hmul : IntegrableOn (fun τ ↦ lam τ * hazardSurvival lam τ) (Set.Icc 0 t) :=
    hint_cc.mul_continuousOn hcont_surv isCompact_Icc
  exact hmul.mono_set Set.Ioc_subset_Icc_self

/-- Full-line ($T = \infty$) hazard reconstruction: any nonnegative locally interval-integrable
function $\lambda$ on $[0, \infty)$ with $\int_0^t \lambda(\tau)\,\mathrm{d}\tau \to \infty$ as
$t \to \infty$ yields a genuine arrival probability density `hazardDensity lam` whose appearance
rate equals $\lambda$ on $[0, \infty)$. -/
theorem isArrivalDensity_hazardDensity_of_tendsto_atTop {lam : ℝ → ℝ}
    (hnn : ∀ t, 0 ≤ t → 0 ≤ lam t)
    (hint : ∀ t, 0 ≤ t → IntervalIntegrable lam volume 0 t)
    (hlim : Filter.Tendsto (fun t ↦ ∫ τ in (0 : ℝ)..t, lam τ) Filter.atTop Filter.atTop) :
    IsArrivalDensity (hazardDensity lam) := by
  have hp_nn : ∀ t, 0 ≤ t → 0 ≤ hazardDensity lam t := fun t ht ↦
    mul_nonneg (hnn t ht) (hazardSurvival_pos lam t).le
  have hint_Ioc : ∀ n : ℕ, IntegrableOn (hazardDensity lam) (Set.Ioc 0 (n : ℝ)) := fun n ↦
    integrableOn_hazardDensity_Ioc n.cast_nonneg (hint n n.cast_nonneg)
  have hbound : ∀ᶠ n : ℕ in Filter.atTop,
      (∫ τ in (0 : ℝ)..(n : ℝ), ‖hazardDensity lam τ‖) ≤ 1 := by
    refine Filter.Eventually.of_forall fun n ↦ ?_
    have heq : ∫ τ in (0 : ℝ)..(n : ℝ), ‖hazardDensity lam τ‖ =
        ∫ τ in (0 : ℝ)..(n : ℝ), hazardDensity lam τ := by
      refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
      rw [Set.uIcc_of_le (Nat.cast_nonneg n)] at hτ
      exact Real.norm_of_nonneg (hp_nn τ hτ.1)
    have hsurv := survivalProb_hazardDensity (Nat.cast_nonneg n) (hint n n.cast_nonneg)
    rw [survivalProb_def] at hsurv
    rw [heq]
    have hpos : 0 < hazardSurvival lam n := hazardSurvival_pos lam n
    linarith
  have hint_Ioi : IntegrableOn (hazardDensity lam) (Set.Ioi 0) :=
    integrableOn_Ioi_of_intervalIntegral_norm_bounded 1 0 hint_Ioc tendsto_natCast_atTop_atTop
      hbound
  have hlim_dens : Filter.Tendsto (fun t ↦ ∫ τ in (0 : ℝ)..t, hazardDensity lam τ)
      Filter.atTop (nhds 1) := by
    have hev : (fun t ↦ ∫ τ in (0 : ℝ)..t, hazardDensity lam τ) =ᶠ[Filter.atTop]
        fun t ↦ 1 - Real.exp (-∫ τ in (0 : ℝ)..t, lam τ) := by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      have hsurv := survivalProb_hazardDensity ht (hint t ht)
      rw [survivalProb_def, hazardSurvival_def] at hsurv
      linarith
    refine Filter.Tendsto.congr' hev.symm ?_
    have hexp : Filter.Tendsto (fun t ↦ Real.exp (-∫ τ in (0 : ℝ)..t, lam τ))
        Filter.atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp hlim)
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hexp
  have hint_eq_one : ∫ τ in Set.Ioi (0 : ℝ), hazardDensity lam τ = 1 :=
    tendsto_nhds_unique (intervalIntegral_tendsto_integral_Ioi 0 hint_Ioi Filter.tendsto_id)
      hlim_dens
  exact ⟨hp_nn, hint_Ioi, hint_eq_one⟩

/-- Finite-horizon ($T < \infty$) hazard reconstruction: any nonnegative locally interval-integrable
function $\lambda$ on $[0, T)$ with $\int_0^t \lambda(\tau)\,\mathrm{d}\tau \to \infty$ as
$t \to T^-$ yields a genuine arrival probability density `truncatedHazardDensity T lam` satisfying
$p(t) = R(t) = 0$ for $t \ge T$ and $\lambda_{\mathrm{app}}(t) = \lambda(t)$ for $t \in [0, T)$. -/
theorem isArrivalDensity_truncatedHazardDensity {lam : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hnn : ∀ t ∈ Set.Ico 0 T, 0 ≤ lam t)
    (hint : ∀ t ∈ Set.Ico 0 T, IntervalIntegrable lam volume 0 t)
    (hlim : Filter.Tendsto (fun t ↦ ∫ τ in (0 : ℝ)..t, lam τ)
      (nhdsWithin T (Set.Iio T)) Filter.atTop) :
    IsArrivalDensity (truncatedHazardDensity T lam) ∧
      (∀ t ∈ Set.Ico 0 T,
        survivalProb (truncatedHazardDensity T lam) t = hazardSurvival lam t ∧
        appearanceRate (truncatedHazardDensity T lam) t = lam t) ∧
      (∀ t, T ≤ t →
        truncatedHazardDensity T lam t = 0 ∧
        survivalProb (truncatedHazardDensity T lam) t = 0) := by
  have hp_nn : ∀ t, 0 ≤ t → 0 ≤ truncatedHazardDensity T lam t := fun t _ ↦ by
    rw [truncatedHazardDensity_def, Set.indicator_apply]
    split_ifs with h
    · exact mul_nonneg (hnn t h) (hazardSurvival_pos lam t).le
    · exact le_rfl
  let b : ℕ → ℝ := fun n ↦ T - T / ((n : ℝ) + 2)
  have hb_mem : ∀ n : ℕ, b n ∈ Set.Ioo 0 T := fun n ↦ by
    have hn : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hdiv_pos : 0 < T / ((n : ℝ) + 2) := div_pos hT (by positivity)
    have hdiv_lt : T / ((n : ℝ) + 2) < T := div_lt_self hT hn
    exact ⟨sub_pos.mpr hdiv_lt, sub_lt_self T hdiv_pos⟩
  have hb_lim : Filter.Tendsto b Filter.atTop (nhdsWithin T (Set.Iio T)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
      (Eventually.of_forall fun n ↦ (hb_mem n).2)
    have hdiv : Filter.Tendsto (fun n : ℕ ↦ T / ((n : ℝ) + 2)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa using (tendsto_const_nhds (x := T)).sub hdiv
  have hb_nhds : Filter.Tendsto b Filter.atTop (nhds T) :=
    tendsto_nhds_of_tendsto_nhdsWithin hb_lim
  have hint_bn : ∀ n : ℕ, IntegrableOn (truncatedHazardDensity T lam) (Set.Ioc 0 (b n)) :=
      fun n ↦ by
    have hbase :=
      integrableOn_hazardDensity_Ioc (hb_mem n).1.le (hint (b n) ⟨(hb_mem n).1.le, (hb_mem n).2⟩)
    refine hbase.congr_fun (fun τ hτ ↦ ?_) measurableSet_Ioc
    exact (truncatedHazardDensity_apply_of_mem lam ⟨hτ.1.le, hτ.2.trans_lt (hb_mem n).2⟩).symm
  have hbound : ∀ᶠ n : ℕ in Filter.atTop,
      (∫ τ in Set.Ioc 0 (b n), ‖truncatedHazardDensity T lam τ‖) ≤ 1 := by
    refine Filter.Eventually.of_forall fun n ↦ ?_
    have hcongr : ∫ τ in Set.Ioc 0 (b n), ‖truncatedHazardDensity T lam τ‖ =
        ∫ τ in (0 : ℝ)..(b n), hazardDensity lam τ := by
      rw [intervalIntegral.integral_of_le (hb_mem n).1.le]
      refine setIntegral_congr_fun measurableSet_Ioc fun τ hτ ↦ ?_
      have hmem : τ ∈ Set.Ico 0 T := ⟨hτ.1.le, hτ.2.trans_lt (hb_mem n).2⟩
      rw [truncatedHazardDensity_apply_of_mem lam hmem, hazardDensity_def,
        Real.norm_of_nonneg (mul_nonneg (hnn τ hmem) (hazardSurvival_pos lam τ).le)]
    have hsurv := survivalProb_hazardDensity (hb_mem n).1.le
      (hint (b n) ⟨(hb_mem n).1.le, (hb_mem n).2⟩)
    rw [survivalProb_def] at hsurv
    rw [hcongr]
    have hpos : 0 < hazardSurvival lam (b n) := hazardSurvival_pos lam (b n)
    linarith
  have hint_IocT : IntegrableOn (truncatedHazardDensity T lam) (Set.Ioc 0 T) :=
    integrableOn_Ioc_of_intervalIntegral_norm_bounded_right hint_bn hb_nhds hbound
  have hint_IoiT : IntegrableOn (truncatedHazardDensity T lam) (Set.Ioi T) := by
    refine (integrableOn_zero (μ := volume) (s := Set.Ioi T)).congr_fun (fun τ hτ ↦ ?_)
      measurableSet_Ioi
    exact (truncatedHazardDensity_apply_of_notMem lam fun hmem ↦ (not_lt.mpr hτ.le) hmem.2).symm
  have hint_Ioi : IntegrableOn (truncatedHazardDensity T lam) (Set.Ioi 0) := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi hT.le]
    exact hint_IocT.union hint_IoiT
  have hint_IocT_eq_one : ∫ τ in Set.Ioc 0 T, truncatedHazardDensity T lam τ = 1 := by
    have hae_cover :
        AECover (volume.restrict (Set.Ioc 0 T)) Filter.atTop (fun n : ℕ ↦ Set.Ioc 0 (b n)) := by
      refine aecover_restrict_of_ae_imp measurableSet_Ioc ?_ (fun _ ↦ measurableSet_Ioc)
      have hne_T : ∀ᵐ τ : ℝ ∂volume, τ ≠ T := ae_iff.mpr (by simp)
      filter_upwards [hne_T] with τ hne hτ
      have hgt : ∀ᶠ n : ℕ in Filter.atTop, τ < b n :=
        hb_nhds.eventually (lt_mem_nhds (lt_of_le_of_ne hτ.2 hne))
      filter_upwards [hgt] with n hn
      exact ⟨hτ.1, hn.le⟩
    have hlim_trunc : Filter.Tendsto
        (fun n : ℕ ↦ ∫ τ in Set.Ioc 0 (b n), truncatedHazardDensity T lam τ)
        Filter.atTop (nhds (∫ τ in Set.Ioc 0 T, truncatedHazardDensity T lam τ)) := by
      have hcov_int := hae_cover.integral_tendsto_of_countably_generated hint_IocT
      refine hcov_int.congr fun n ↦ ?_
      rw [Measure.restrict_restrict measurableSet_Ioc,
        Set.inter_eq_left.mpr (Set.Ioc_subset_Ioc_right (hb_mem n).2.le)]
    have hlim_bn : Filter.Tendsto
        (fun n : ℕ ↦ ∫ τ in Set.Ioc 0 (b n), truncatedHazardDensity T lam τ)
        Filter.atTop (nhds 1) := by
      have heq : (fun n : ℕ ↦ ∫ τ in Set.Ioc 0 (b n), truncatedHazardDensity T lam τ) =
          fun n ↦ ∫ τ in (0 : ℝ)..(b n), hazardDensity lam τ := by
        ext n
        rw [intervalIntegral.integral_of_le (hb_mem n).1.le]
        refine setIntegral_congr_fun measurableSet_Ioc fun τ hτ ↦ ?_
        exact truncatedHazardDensity_apply_of_mem lam ⟨hτ.1.le, hτ.2.trans_lt (hb_mem n).2⟩
      rw [heq]
      exact (integral_hazardDensity_Ioc_eq_one hT hint hlim).comp hb_lim
    exact tendsto_nhds_unique hlim_trunc hlim_bn
  have hint_Ioi_eq_one : ∫ τ in Set.Ioi 0, truncatedHazardDensity T lam τ = 1 := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi hT.le,
      setIntegral_union (Set.Ioc_disjoint_Ioi_same (a := (0 : ℝ)) (b := T)) measurableSet_Ioi
        hint_IocT hint_IoiT,
      hint_IocT_eq_one]
    have hzero : ∫ τ in Set.Ioi T, truncatedHazardDensity T lam τ = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun τ hτ ↦
        truncatedHazardDensity_apply_of_notMem lam fun hmem ↦ (not_lt.mpr hτ.le) hmem.2
    rw [hzero, add_zero]
  have hdens : IsArrivalDensity (truncatedHazardDensity T lam) := ⟨hp_nn, hint_Ioi, hint_Ioi_eq_one⟩
  refine ⟨hdens, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have hsurv_eq : survivalProb (truncatedHazardDensity T lam) t = hazardSurvival lam t := by
      rw [survivalProb_def]
      have hint_eq : ∫ τ in (0 : ℝ)..t, truncatedHazardDensity T lam τ =
          ∫ τ in (0 : ℝ)..t, hazardDensity lam τ := by
        rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1]
        refine setIntegral_congr_fun measurableSet_Ioc fun τ hτ ↦ ?_
        exact truncatedHazardDensity_apply_of_mem lam ⟨hτ.1.le, hτ.2.trans_lt ht.2⟩
      have hsurv := survivalProb_hazardDensity ht.1 (hint t ht)
      rw [survivalProb_def] at hsurv
      rw [hint_eq]
      exact hsurv
    refine ⟨hsurv_eq, ?_⟩
    rw [appearanceRate_def, hsurv_eq, truncatedHazardDensity_apply_of_mem lam ht, hazardDensity_def]
    exact mul_div_cancel_right₀ _ (hazardSurvival_pos lam t).ne'
  · refine ⟨truncatedHazardDensity_apply_of_notMem lam fun hmem ↦ (not_lt.mpr ht) hmem.2, ?_⟩
    have hdisj : Disjoint (Set.Ioc 0 T) (Set.Ioc T t) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.2.not_gt h2.1
    rw [survivalProb_def, intervalIntegral.integral_of_le (hT.le.trans ht),
      ← Set.Ioc_union_Ioc_eq_Ioc hT.le ht,
      setIntegral_union hdisj measurableSet_Ioc hint_IocT
        (hint_IoiT.mono_set Set.Ioc_subset_Ioi_self),
      hint_IocT_eq_one]
    have hzero : ∫ τ in Set.Ioc T t, truncatedHazardDensity T lam τ = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun τ hτ ↦
        truncatedHazardDensity_apply_of_notMem lam fun hmem ↦ (not_lt.mpr hτ.1.le) hmem.2
    rw [hzero, add_zero, sub_self]

/-! ### Counterexamples for unguarded hazard reconstruction (Line 139) -/

/-- Any arrival probability density $p$ with strictly positive survival on $[0, b]$ satisfies
$R(b) = \exp\!\left(-\int_0^b \lambda(\tau)\,\mathrm{d}\tau\right)$. -/
theorem survivalProb_eq_hazardSurvival_appearanceRate {p : ℝ → ℝ} (hp : IsArrivalDensity p)
    {b : ℝ} (hb : 0 ≤ b) (hR : ∀ t ∈ Set.Icc 0 b, 0 < survivalProb p t) :
    survivalProb p b = Real.exp (-∫ τ in (0 : ℝ)..b, appearanceRate p τ) := by
  have hint_p : IntervalIntegrable p volume 0 b := hp.intervalIntegrable le_rfl hb
  have hS_ac : AbsolutelyContinuousOnInterval (survivalProb p) 0 b := by
    have hF_ac : AbsolutelyContinuousOnInterval (fun t ↦ ∫ τ in (0 : ℝ)..t, p τ) 0 b :=
      hint_p.absolutelyContinuousOnInterval_intervalIntegral' (by simp [hb])
    have h1_ac : AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ (1 : ℝ)) 0 b :=
      (LipschitzWith.const (1 : ℝ)).lipschitzOnWith.absolutelyContinuousOnInterval
    convert h1_ac.sub hF_ac using 1
    ext x
    rfl
  have hderiv : ∀ᵐ t, t ∈ Set.uIoc 0 b → HasDerivAt (survivalProb p) (-p t) t := by
    filter_upwards [hint_p.ae_hasDerivAt_integral] with t ht ht_mem
    have hd := ht (Set.uIoc_subset_uIcc ht_mem) 0 (by simp [hb])
    convert hd.const_sub 1 using 1
    ext x
    rfl
  have hpos : ∀ t ∈ Set.uIcc 0 b, 0 < survivalProb p t := by
    rw [Set.uIcc_of_le hb]
    exact hR
  have hrec := (TauCeti.Probability.survival_eq_exp_integral_hazard hS_ac hpos hderiv).2
  rw [survivalProb_zero, one_mul] at hrec
  simpa [appearanceRate_def] using hrec

/-- Counterexample for $T = \infty$ to the unguarded hazard reconstruction statement in line 139:
the smooth nonnegative bounded function $\lambda(t) = e^{-t}$ on $(0, \infty)$ cannot be the
appearance rate of any arrival probability density $p$ with $R(t) > 0$ on $[0, \infty)$. -/
theorem no_isArrivalDensity_of_appearanceRate_exp_neg :
    ¬ ∃ p : ℝ → ℝ, IsArrivalDensity p ∧ (∀ t, 0 ≤ t → 0 < survivalProb p t) ∧
      (∀ t, 0 < t → appearanceRate p t = Real.exp (-t)) := by
  rintro ⟨p, hp, hR, hlam⟩
  have hbound : ∀ b : ℝ, 0 ≤ b → Real.exp (-1) ≤ survivalProb p b := by
    intro b hb
    have hrec := survivalProb_eq_hazardSurvival_appearanceRate hp hb fun t ht ↦ hR t ht.1
    have hint_eq : ∫ τ in (0 : ℝ)..b, appearanceRate p τ = ∫ τ in (0 : ℝ)..b, Real.exp (-τ) := by
      refine intervalIntegral.integral_congr_ae ?_
      have hae : ∀ᵐ τ : ℝ ∂volume, τ ≠ 0 := ae_iff.mpr (by simp)
      filter_upwards [hae] with τ hne hτ
      rw [Set.uIoc_of_le hb] at hτ
      exact hlam τ hτ.1
    have hexp_int : ∫ τ in (0 : ℝ)..b, Real.exp (-τ) = 1 - Real.exp (-b) := by
      have hd : ∀ x : ℝ, HasDerivAt (fun τ ↦ -Real.exp (-τ)) (Real.exp (-x)) x := fun x ↦ by
        have h1 : HasDerivAt (fun τ : ℝ ↦ Real.exp (-τ)) (Real.exp (-x) * -1) x :=
          (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_id x).neg
        convert h1.neg using 1
        ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hd x)
        ((Real.continuous_exp.comp continuous_neg).intervalIntegrable 0 b)]
      simp
      ring
    have hle1 : 1 - Real.exp (-b) ≤ 1 := sub_le_self 1 (Real.exp_pos (-b)).le
    rw [hrec, hint_eq, hexp_int]
    exact Real.exp_le_exp.mpr (neg_le_neg hle1)
  have hlim : Filter.Tendsto (survivalProb p) Filter.atTop (nhds 0) :=
    tendsto_survivalProb_atTop hp
  have hle0 : Real.exp (-1) ≤ 0 :=
    ge_of_tendsto hlim (eventually_ge_atTop (0 : ℝ) |>.mono fun b hb ↦ hbound b hb)
  exact (Real.exp_pos (-1)).not_ge hle0

/-- Counterexample for finite $T = 1$ to the unguarded hazard reconstruction statement in line 139:
the constant hazard $\lambda(t) = 1$ on $(0, 1)$ cannot be the appearance rate of any arrival
probability density $p$ with $R(t) > 0$ on $[0, 1)$ and $p(t) = 0$ for $t \ge 1$. -/
theorem no_isArrivalDensity_of_appearanceRate_const_one_Ioo :
    ¬ ∃ p : ℝ → ℝ, IsArrivalDensity p ∧ (∀ t ∈ Set.Ico (0 : ℝ) 1, 0 < survivalProb p t) ∧
      (∀ t ∈ Set.Ioo (0 : ℝ) 1, appearanceRate p t = 1) ∧ (∀ t, 1 ≤ t → p t = 0) := by
  rintro ⟨p, hp, hR, hlam, hp0⟩
  have hR_val : ∀ b ∈ Set.Ioo (0 : ℝ) 1, survivalProb p b = Real.exp (-b) := by
    intro b hb
    have hrec := survivalProb_eq_hazardSurvival_appearanceRate hp hb.1.le
      fun t ht ↦ hR t ⟨ht.1, ht.2.trans_lt hb.2⟩
    have hint_eq : ∫ τ in (0 : ℝ)..b, appearanceRate p τ = ∫ τ in (0 : ℝ)..b, (1 : ℝ) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards with τ hτ
      rw [Set.uIoc_of_le hb.1.le] at hτ
      exact hlam τ ⟨hτ.1, hτ.2.trans_lt hb.2⟩
    rw [hrec, hint_eq, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
  have hcont : ContinuousOn (survivalProb p) (Set.Icc 0 1) := by
    have hint_u : IntegrableOn p (Set.uIcc 0 1) volume := by
      rw [Set.uIcc_of_le zero_le_one]
      exact (integrableOn_Icc_iff_integrableOn_Ioc).mpr
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
          (hp.intervalIntegrable le_rfl zero_le_one))
    have hprim := intervalIntegral.continuousOn_primitive_interval hint_u
    rw [Set.uIcc_of_le zero_le_one] at hprim
    exact continuousOn_const.sub hprim
  have hlim_R : Filter.Tendsto (survivalProb p) (𝓝[<] 1) (nhds (survivalProb p 1)) := by
    have hc := (hcont.continuousWithinAt ⟨zero_le_one, le_rfl⟩).mono
      (Set.Ioo_subset_Icc_self (a := (0 : ℝ)) (b := 1))
    exact hc.mono_left (nhdsWithin_le_iff.mpr (Ioo_mem_nhdsLT zero_lt_one))
  have hlim_exp : Filter.Tendsto (fun b : ℝ ↦ Real.exp (-b)) (𝓝[<] 1) (nhds (Real.exp (-1))) :=
    (Real.continuous_exp.comp continuous_neg).continuousAt.continuousWithinAt
  have hev : survivalProb p =ᶠ[𝓝[<] 1] fun b ↦ Real.exp (-b) := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with b hb
    exact hR_val b hb
  have hR1 : survivalProb p 1 = Real.exp (-1) :=
    tendsto_nhds_unique (hlim_R.congr' hev) hlim_exp
  have hR1_zero : survivalProb p 1 = 0 := by
    have hsplit := MeasureTheory.setIntegral_union
      (Set.Ioc_disjoint_Ioi_same (a := (0 : ℝ)) (b := 1)) measurableSet_Ioi
      (hp.integrableOn.mono_set Set.Ioc_subset_Ioi_self)
      (hp.integrableOn.mono_set (Set.Ioi_subset_Ioi zero_le_one))
    rw [Set.Ioc_union_Ioi_eq_Ioi zero_le_one, hp.integral_Ioi_eq_one] at hsplit
    have hzero : ∫ τ in Set.Ioi (1 : ℝ), p τ = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun τ hτ ↦ hp0 τ hτ.le
    rw [hzero, add_zero, ← intervalIntegral.integral_of_le zero_le_one] at hsplit
    rw [survivalProb_def, ← hsplit, sub_self]
  linarith [Real.exp_pos (-1)]

end Papers.arxiv_0802_3653
