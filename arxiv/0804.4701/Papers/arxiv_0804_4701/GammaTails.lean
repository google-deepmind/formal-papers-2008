module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chao Wang, Yijia Fan, Ioannis Krikidis,
   John S. Thompson, H. Vincent Poor, "Superposition-Coded Concurrent Decode-and-Forward
   Relaying", arXiv:0804.4701 (v1), https://arxiv.org/abs/0804.4701v1. Original paper copyright
   (c) 2008 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.HasLaw
public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.Cdf
import TauCeti.Probability.Distributions.Gamma.Pi
import TauCeti.Probability.Distributions.Gamma.Sum

/-!
# Gamma Tail Bounds and Asymptotic DMT Calculus Helpers

This module provides probability tail bounds for Gamma distributions and asymptotic
diversity-multiplexing tradeoff (DMT) calculus lemmas used in the outage analysis of
superposition-coded concurrent decode-and-forward relaying.

## Main declarations

* `lowerIncompleteGamma_ge_exp_neg_mul_rpow_div`, `regularizedGamma_ge_exp_neg_mul_rpow_div` —
  small-argument polynomial lower bounds on the lower incomplete and regularized Gamma functions.
* `measureReal_lt_of_hasLaw_gammaMeasure`, `measureReal_sum_gammaMeasure_lt_ge` — CDF formula
  for strict inequality and lower bound on the lower tail of a finite sum of independent
  `Gamma(N, 1)` random variables.
* `lintegral_ofReal_rpow_neg_gammaMeasure`, `measureReal_le_of_prod_rpow_neg_ge` — negative
  moments of `Gamma(N, 1)` and product-moment Markov upper bound on rare events.
* `tendsto_neg_log_div_log_of_bounds`, `eventually_rpow_le_min_outageThreshold`,
  `eventually_exp_le_rpow` — high-SNR asymptotic log-ratio and outage-threshold bounds.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal Topology

namespace Papers.arxiv_0804_4701

/-! ### Small-argument polynomial lower bounds for Gamma tails -/

/-- Small-argument lower bound on the lower incomplete gamma function: for `0 < s` and `0 ≤ x`,
`exp (-x) * (x ^ s / s) ≤ γ(s, x)`. -/
theorem lowerIncompleteGamma_ge_exp_neg_mul_rpow_div {s x : ℝ} (hs : 0 < s) (hx : 0 ≤ x) :
    Real.exp (-x) * (x ^ s / s) ≤ TauCeti.lowerIncompleteGamma s x := by
  rw [TauCeti.lowerIncompleteGamma_eq_integral hx]
  have hint_lhs : IntervalIntegrable (fun t : ℝ ↦ t ^ (s - 1) * Real.exp (-x)) volume 0 x :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith : (-1 : ℝ) < s - 1)).mul_const _
  have hint_rhs : IntervalIntegrable (fun t : ℝ ↦ t ^ (s - 1) * Real.exp (-t)) volume 0 x :=
    TauCeti.intervalIntegrable_rpow_mul_exp_neg (by linarith : (-1 : ℝ) < s - 1) 0 x
  have hmono :
      ∫ t in (0 : ℝ)..x, t ^ (s - 1) * Real.exp (-x) ≤
        ∫ t in (0 : ℝ)..x, t ^ (s - 1) * Real.exp (-t) := by
    refine intervalIntegral.integral_mono_on hx hint_lhs hint_rhs fun t ht ↦ ?_
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg ht.2))
      (Real.rpow_nonneg ht.1 _)
  have heval : ∫ t in (0 : ℝ)..x, t ^ (s - 1) * Real.exp (-x) = Real.exp (-x) * (x ^ s / s) := by
    rw [intervalIntegral.integral_mul_const,
      integral_rpow (Or.inl (by linarith : (-1 : ℝ) < s - 1))]
    have hs1 : s - 1 + 1 = s := by ring
    rw [hs1, Real.zero_rpow hs.ne', sub_zero, mul_comm]
  linarith [hmono, heval]

/-- Small-argument lower bound on the regularized lower incomplete gamma function: for `0 < s` and
`0 ≤ x`, `exp (-x) / (s * Γ(s)) * x ^ s ≤ P(s, x)`. -/
theorem regularizedGamma_ge_exp_neg_mul_rpow_div {s x : ℝ} (hs : 0 < s) (hx : 0 ≤ x) :
    Real.exp (-x) / (s * Real.Gamma s) * x ^ s ≤ TauCeti.regularizedGamma s x := by
  rw [TauCeti.regularizedGamma_eq_div]
  have hG : 0 < Real.Gamma s := Real.Gamma_pos_of_pos hs
  have hle := div_le_div_of_nonneg_right (lowerIncompleteGamma_ge_exp_neg_mul_rpow_div hs hx) hG.le
  calc
    Real.exp (-x) / (s * Real.Gamma s) * x ^ s =
        Real.exp (-x) * (x ^ s / s) / Real.Gamma s := by ring
    _ ≤ TauCeti.lowerIncompleteGamma s x / Real.Gamma s := hle

/-- The strict lower-tail probability of a Gamma-distributed random variable equals the
regularized lower incomplete gamma function. -/
theorem measureReal_lt_of_hasLaw_gammaMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : Ω → ℝ} {a r : ℝ} (ha : 0 < a) (hr : 0 < r)
    (hW : HasLaw W (gammaMeasure a r) P) (x : ℝ) :
    P.real {ω | W ω < x} = TauCeti.regularizedGamma a (r * x) := by
  rw [hW.measureReal_eq (p := fun y : ℝ ↦ y < x) measurableSet_Iio]
  change (gammaMeasure a r).real (Iio x) = TauCeti.regularizedGamma a (r * x)
  rw [measureReal_congr Iio_ae_eq_Iic, TauCeti.Probability.measureReal_Iic_gammaMeasure ha hr x]

/-- Lower bound on the lower-tail probability of a nonempty finite sum of independent
`Gamma(N, 1)` random variables. -/
theorem measureReal_sum_gammaMeasure_lt_ge {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [Fintype ι] [Nonempty ι] {X : ι → Ω → ℝ} {N : ℕ}
    (hind : iIndepFun X P) (hN : 0 < N)
    (hlaw : ∀ i, HasLaw (X i) (gammaMeasure (N : ℝ) 1) P)
    {u : ℝ} (hu : 0 ≤ u) :
    (Real.exp (-min u 1) /
      (((Fintype.card ι : ℝ) * N) * Real.Gamma ((Fintype.card ι : ℝ) * N))) *
      (min u 1) ^ ((Fintype.card ι : ℝ) * N) ≤
      P.real {ω | (∑ i : ι, X i ω) < u} := by
  have hkN : (0 : ℝ) < (Fintype.card ι : ℝ) * N :=
    mul_pos (Nat.cast_pos.mpr Fintype.card_pos) (Nat.cast_pos.mpr hN)
  have hsum :
      HasLaw (fun ω ↦ ∑ i : ι, X i ω) (gammaMeasure ((Fintype.card ι : ℝ) * N) 1) P := by
    have h := hind.hasLaw_sum_gammaMeasure (s := Finset.univ) (a := fun _ ↦ (N : ℝ)) one_pos
      Finset.univ_nonempty (fun _ _ ↦ Nat.cast_pos.mpr hN) (fun i _ ↦ hlaw i)
    simpa [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using h
  rw [measureReal_lt_of_hasLaw_gammaMeasure hkN one_pos hsum u, one_mul]
  exact (regularizedGamma_ge_exp_neg_mul_rpow_div hkN (le_min hu zero_le_one)).trans
    (TauCeti.regularizedGamma_monotone _ (min_le_left u 1))

/-! ### Product negative-moment Markov inequality -/

/-- Exact extended Lebesgue integral of a negative real power `x ^ (-q)` (`q < N`, `0 < N`) under
`Gamma(N, 1)`. -/
theorem lintegral_ofReal_rpow_neg_gammaMeasure {N : ℕ} (hN : 0 < N) {q : ℝ} (hqN : q < N) :
    ∫⁻ x : ℝ, ENNReal.ofReal (x ^ (-q)) ∂gammaMeasure (N : ℝ) 1 =
      ENNReal.ofReal (Real.Gamma ((N : ℝ) - q) / Real.Gamma (N : ℝ)) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hint : Integrable (fun x : ℝ ↦ x ^ (-q)) (gammaMeasure (N : ℝ) 1) :=
    (TauCeti.Probability.integrable_rpow_gammaMeasure_iff hNpos one_pos (-q)).2 (by linarith)
  have hnn : (0 : ℝ → ℝ) ≤ᵐ[gammaMeasure (N : ℝ) 1] fun x : ℝ ↦ x ^ (-q) := by
    filter_upwards [TauCeti.Probability.ae_pos_gammaMeasure (N : ℝ) 1] with x hx
    exact Real.rpow_nonneg hx.le _
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn,
    TauCeti.Probability.integral_rpow_gammaMeasure hNpos one_pos (by linarith),
    Real.one_rpow, one_mul, sub_eq_add_neg]

/-- Markov upper bound via a product of negative moments for independent `Gamma(N, 1)` random
variables. -/
theorem measureReal_le_of_prod_rpow_neg_ge {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ι : Type*} [Fintype ι]
    {X : ι → Ω → ℝ} {N : ℕ} (hind : iIndepFun X P) (hN : 0 < N)
    (hlaw : ∀ i, HasLaw (X i) (gammaMeasure (N : ℝ) 1) P)
    (hmeas : ∀ i, Measurable (X i))
    (q : ι → ℝ) (hq : ∀ i, 0 ≤ q i ∧ q i < N)
    (E : Set Ω) (t : ℝ) (ht : 0 < t)
    (hbound : ∀ᵐ ω ∂P, ω ∈ E → (∀ i, 0 < X i ω) → t ≤ ∏ i : ι, (X i ω) ^ (-q i)) :
    P.real E ≤ (∏ i : ι, Real.Gamma ((N : ℝ) - q i) / Real.Gamma (N : ℝ)) / t := by
  let Y : ι → Ω → ℝ≥0∞ := fun i ω ↦ ENNReal.ofReal ((X i ω) ^ (-q i))
  have hY_meas : ∀ i, Measurable (Y i) := fun i ↦
    ENNReal.measurable_ofReal.comp ((hmeas i).pow_const (-q i))
  have hY_ind : iIndepFun Y P :=
    hind.comp (fun i x ↦ ENNReal.ofReal (x ^ (-q i)))
      (fun i ↦ ENNReal.measurable_ofReal.comp (measurable_id.pow_const (-q i)))
  have hprod_lintegral :
      ∫⁻ ω, (∏ i : ι, Y i ω) ∂P =
        ENNReal.ofReal (∏ i : ι, Real.Gamma ((N : ℝ) - q i) / Real.Gamma (N : ℝ)) := by
    rw [lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ Y hY_ind hY_meas]
    have hfactor :
        ∀ i : ι, ∫⁻ ω, Y i ω ∂P =
          ENNReal.ofReal (Real.Gamma ((N : ℝ) - q i) / Real.Gamma (N : ℝ)) := by
      intro i
      have hmap :
          ∫⁻ ω, Y i ω ∂P =
            ∫⁻ x : ℝ, ENNReal.ofReal (x ^ (-q i)) ∂gammaMeasure (N : ℝ) 1 := by
        rw [← (hlaw i).map_eq]
        exact (lintegral_map (ENNReal.measurable_ofReal.comp (measurable_id.pow_const (-q i)))
          (hmeas i)).symm
      rw [hmap, lintegral_ofReal_rpow_neg_gammaMeasure hN (hq i).2]
    simp_rw [hfactor]
    rw [ENNReal.ofReal_prod_of_nonneg]
    intro i _
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hsub : 0 < (N : ℝ) - q i := sub_pos.mpr (hq i).2
    exact div_nonneg (Real.Gamma_pos_of_pos hsub).le (Real.Gamma_pos_of_pos hNpos).le
  have hae_pos : ∀ᵐ ω ∂P, ∀ i, 0 < X i ω := by
    rw [ae_all_iff]
    intro i
    exact ae_of_ae_map (hlaw i).aemeasurable (by
      rw [(hlaw i).map_eq]
      exact TauCeti.Probability.ae_pos_gammaMeasure (N : ℝ) 1)
  have hE_le : P E ≤ P {ω | ENNReal.ofReal t ≤ ∏ i : ι, Y i ω} := by
    refine measure_mono_ae ?_
    filter_upwards [hbound, hae_pos] with ω hω hpos hE
    have hle := hω hE hpos
    have hofReal : ENNReal.ofReal t ≤ ENNReal.ofReal (∏ i : ι, (X i ω) ^ (-q i)) :=
      ENNReal.ofReal_le_ofReal hle
    rwa [ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ Real.rpow_nonneg (hpos i).le _)] at hofReal
  have hmarkov :
      ENNReal.ofReal t * P E ≤
        ENNReal.ofReal (∏ i : ι, Real.Gamma ((N : ℝ) - q i) / Real.Gamma (N : ℝ)) := by
    calc
      ENNReal.ofReal t * P E ≤
          ENNReal.ofReal t * P {ω | ENNReal.ofReal t ≤ ∏ i : ι, Y i ω} := by gcongr
      _ ≤ ∫⁻ ω, (∏ i : ι, Y i ω) ∂P :=
        mul_meas_ge_le_lintegral₀ (Finset.univ.measurable_prod (fun i _ ↦ hY_meas i)).aemeasurable
          (ENNReal.ofReal t)
      _ = ENNReal.ofReal (∏ i : ι, Real.Gamma ((N : ℝ) - q i) / Real.Gamma (N : ℝ)) :=
        hprod_lintegral
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmarkov
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hprod_nn :
      0 ≤ ∏ i : ι, Real.Gamma ((N : ℝ) - q i) / Real.Gamma (N : ℝ) :=
    Finset.prod_nonneg fun i _ ↦
      div_nonneg (Real.Gamma_pos_of_pos (sub_pos.mpr (hq i).2)).le
        (Real.Gamma_pos_of_pos hNpos).le
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal ht.le, ← measureReal_def,
    ENNReal.toReal_ofReal hprod_nn] at hreal
  exact (le_div_iff₀' ht).2 hreal

/-! ### Asymptotic DMT calculus helpers -/

/-- Extracting the diversity order `-log (f ρ) / log ρ → d` from matching polynomial upper and
lower bounds up to arbitrarily small exponents. -/
theorem tendsto_neg_log_div_log_of_bounds {f : ℝ → ℝ} {d : ℝ}
    (h_upper : ∀ ε > 0, ∃ C > 0, ∀ᶠ ρ in atTop, f ρ ≤ C * ρ ^ (-(d - ε)))
    (h_lower : ∀ ε > 0, ∃ c > 0, ∀ᶠ ρ in atTop, c * ρ ^ (-(d + ε)) ≤ f ρ) :
    Tendsto (fun ρ ↦ -Real.log (f ρ) / Real.log ρ) atTop (𝓝 d) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨C, hC_pos, hC_ev⟩ := h_upper (ε / 2) (half_pos hε)
  obtain ⟨c, hc_pos, hc_ev⟩ := h_lower (ε / 2) (half_pos hε)
  have hlogC : ∀ᶠ ρ in atTop, Real.log C / Real.log ρ < ε / 2 :=
    (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop).eventually
      (eventually_lt_nhds (half_pos hε))
  have hlogc : ∀ᶠ ρ in atTop, -Real.log c / Real.log ρ < ε / 2 :=
    (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop).eventually
      (eventually_lt_nhds (half_pos hε))
  have hgt1 : ∀ᶠ ρ in atTop, (1 : ℝ) < ρ := eventually_gt_atTop 1
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hC_ev.and (hc_ev.and (hlogC.and (hlogc.and hgt1))))
  refine ⟨N, fun ρ hρ ↦ ?_⟩
  obtain ⟨hf_le, hf_ge, hC_lt, hc_lt, h1⟩ := hN ρ hρ
  have hpos : 0 < ρ := zero_lt_one.trans h1
  have hlog : 0 < Real.log ρ := Real.log_pos h1
  have hf_pos : 0 < f ρ := lt_of_lt_of_le (mul_pos hc_pos (Real.rpow_pos_of_pos hpos _)) hf_ge
  have hup : Real.log (f ρ) ≤ Real.log C + (-(d - ε / 2)) * Real.log ρ := by
    calc
      Real.log (f ρ) ≤ Real.log (C * ρ ^ (-(d - ε / 2))) :=
        Real.log_le_log hf_pos hf_le
      _ = Real.log C + Real.log (ρ ^ (-(d - ε / 2))) :=
        Real.log_mul hC_pos.ne' (Real.rpow_pos_of_pos hpos _).ne'
      _ = Real.log C + (-(d - ε / 2)) * Real.log ρ := by
        rw [Real.log_rpow hpos]
  have hlo : Real.log c + (-(d + ε / 2)) * Real.log ρ ≤ Real.log (f ρ) := by
    calc
      Real.log c + (-(d + ε / 2)) * Real.log ρ =
          Real.log c + Real.log (ρ ^ (-(d + ε / 2))) := by
        rw [Real.log_rpow hpos]
      _ = Real.log (c * ρ ^ (-(d + ε / 2))) :=
        (Real.log_mul hc_pos.ne' (Real.rpow_pos_of_pos hpos _).ne').symm
      _ ≤ Real.log (f ρ) :=
        Real.log_le_log (mul_pos hc_pos (Real.rpow_pos_of_pos hpos _)) hf_ge
  have h1' : d - ε < -Real.log (f ρ) / Real.log ρ := by
    have hdiv : -(Real.log C + (-(d - ε / 2)) * Real.log ρ) / Real.log ρ ≤
        -Real.log (f ρ) / Real.log ρ :=
      div_le_div_of_nonneg_right (neg_le_neg hup) hlog.le
    have hid : -(Real.log C + (-(d - ε / 2)) * Real.log ρ) / Real.log ρ =
        d - ε / 2 - Real.log C / Real.log ρ := by
      field_simp [hlog.ne']
      ring
    linarith
  have h2' : -Real.log (f ρ) / Real.log ρ < d + ε := by
    have hdiv : -Real.log (f ρ) / Real.log ρ ≤
        -(Real.log c + (-(d + ε / 2)) * Real.log ρ) / Real.log ρ :=
      div_le_div_of_nonneg_right (neg_le_neg hlo) hlog.le
    have hid : -(Real.log c + (-(d + ε / 2)) * Real.log ρ) / Real.log ρ =
        d + ε / 2 + (-Real.log c / Real.log ρ) := by
      field_simp [hlog.ne']
      ring
    linarith
  rw [Real.dist_eq, abs_sub_lt_iff]
  exact ⟨by linarith, by linarith⟩

/-- High-SNR upper bound on `exp (scale * R ρ)` for a rate function `R ρ` with
`R ρ / log ρ → r`. -/
theorem eventually_exp_le_rpow {R : ℝ → ℝ} {scale r : ℝ} (hscale : 0 < scale)
    (hR_lim : Tendsto (fun ρ ↦ R ρ / Real.log ρ) atTop (𝓝 r)) :
    ∀ δ > 0, ∀ᶠ ρ in atTop, Real.exp (scale * R ρ) ≤ ρ ^ (scale * r + δ) := by
  intro δ hδ
  have hlim : Tendsto (fun ρ ↦ scale * (R ρ / Real.log ρ)) atTop (𝓝 (scale * r)) :=
    hR_lim.const_mul scale
  have hle : ∀ᶠ ρ in atTop, scale * (R ρ / Real.log ρ) ≤ scale * r + δ :=
    (hlim.eventually (eventually_lt_nhds (lt_add_of_pos_right _ hδ))).mono fun _ h ↦ h.le
  filter_upwards [hle, eventually_gt_atTop 1] with ρ hρ h1
  have hpos : 0 < ρ := zero_lt_one.trans h1
  have hlog : 0 < Real.log ρ := Real.log_pos h1
  rw [Real.rpow_def_of_pos hpos]
  apply Real.exp_le_exp.mpr
  calc
    scale * R ρ = scale * (R ρ / Real.log ρ) * Real.log ρ := by field_simp [hlog.ne']
    _ ≤ (scale * r + δ) * Real.log ρ := mul_le_mul_of_nonneg_right hρ hlog.le
    _ = Real.log ρ * (scale * r + δ) := mul_comm _ _

/-- High-SNR polynomial lower bound on the truncated outage threshold
`min ((exp (scale * R ρ) - 1) / ρ) 1` when `R ρ ≥ c > 0` eventually and
`R ρ / log ρ → r` with `0 ≤ scale * r ≤ 1`. -/
theorem eventually_rpow_le_min_outageThreshold {R : ℝ → ℝ} {scale r : ℝ}
    (hscale : 0 < scale) (hsr0 : 0 ≤ scale * r) (hsr1 : scale * r ≤ 1)
    (hR_pos : ∃ c > 0, ∀ᶠ ρ in atTop, c ≤ R ρ)
    (hR_lim : Tendsto (fun ρ ↦ R ρ / Real.log ρ) atTop (𝓝 r)) :
    ∀ ε > 0, ∀ᶠ ρ in atTop,
      ρ ^ (scale * r - 1 - ε) ≤ min ((Real.exp (scale * R ρ) - 1) / ρ) 1 := by
  intro ε hε
  have h_le_one : ∀ᶠ ρ : ℝ in atTop, ρ ^ (scale * r - 1 - ε) ≤ 1 := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with ρ h1
    exact Real.rpow_le_one_of_one_le_of_nonpos h1 (by linarith)
  have h_num : ∀ᶠ ρ : ℝ in atTop, ρ ^ (scale * r - ε) ≤ Real.exp (scale * R ρ) - 1 := by
    rcases le_or_gt (scale * r - ε) 0 with hle | hgt
    · rcases hsr0.eq_or_lt with hzero | hpos_sr
      · obtain ⟨c, hc_pos, hc_ev⟩ := hR_pos
        have hconst_pos : 0 < Real.exp (scale * c) - 1 :=
          sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hscale hc_pos))
        have hsmall : ∀ᶠ ρ : ℝ in atTop, ρ ^ (-ε) ≤ Real.exp (scale * c) - 1 :=
          ((tendsto_rpow_neg_atTop hε).eventually (eventually_lt_nhds hconst_pos)).mono
            fun _ h ↦ h.le
        filter_upwards [hsmall, hc_ev] with ρ hρ hc
        have hrew : scale * r - ε = -ε := by linarith
        rw [hrew]
        exact hρ.trans (sub_le_sub_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hc
          hscale.le)) 1)
      · have hr_pos : 0 < r := (mul_pos_iff_of_pos_left hscale).1 hpos_sr
        have hR_atTop : Tendsto R atTop atTop := by
          have hmul : Tendsto (fun ρ ↦ (R ρ / Real.log ρ) * Real.log ρ) atTop atTop :=
            Filter.Tendsto.pos_mul_atTop hr_pos hR_lim Real.tendsto_log_atTop
          refine hmul.congr' ?_
          filter_upwards [eventually_gt_atTop 1] with ρ h1
          exact div_mul_cancel₀ _ (Real.log_pos h1).ne'
        have hexp_ge : ∀ᶠ ρ : ℝ in atTop, (1 : ℝ) ≤ Real.exp (scale * R ρ) - 1 := by
          have h2 : ∀ᶠ ρ : ℝ in atTop, Real.log 2 ≤ scale * R ρ :=
            (hR_atTop.const_mul_atTop hscale).eventually_ge_atTop (Real.log 2)
          filter_upwards [h2] with ρ hρ
          have hexp2 : (2 : ℝ) ≤ Real.exp (scale * R ρ) := by
            calc
              (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log two_pos).symm
              _ ≤ Real.exp (scale * R ρ) := Real.exp_le_exp.mpr hρ
          linarith
        filter_upwards [eventually_ge_atTop (1 : ℝ), hexp_ge] with ρ h1 hexp
        exact (Real.rpow_le_one_of_one_le_of_nonpos h1 hle).trans hexp
    · have hlim : Tendsto (fun ρ ↦ scale * (R ρ / Real.log ρ)) atTop (𝓝 (scale * r)) :=
        hR_lim.const_mul scale
      have hrate : ∀ᶠ ρ : ℝ in atTop, scale * r - ε / 2 ≤ scale * (R ρ / Real.log ρ) :=
        (hlim.eventually (eventually_gt_nhds (by linarith : scale * r - ε / 2 < scale * r))).mono
          fun _ h ↦ h.le
      have hgrow : ∀ᶠ ρ : ℝ in atTop, (2 : ℝ) ≤ ρ ^ (ε / 2) :=
        (tendsto_rpow_atTop (half_pos hε)).eventually_ge_atTop 2
      filter_upwards [hrate, hgrow, eventually_gt_atTop 1] with ρ hρ h2 h1
      have hpos : 0 < ρ := zero_lt_one.trans h1
      have hlog : 0 < Real.log ρ := Real.log_pos h1
      have hexp_lo : ρ ^ (scale * r - ε / 2) ≤ Real.exp (scale * R ρ) := by
        rw [Real.rpow_def_of_pos hpos]
        apply Real.exp_le_exp.mpr
        calc
          Real.log ρ * (scale * r - ε / 2) = (scale * r - ε / 2) * Real.log ρ := mul_comm _ _
          _ ≤ scale * (R ρ / Real.log ρ) * Real.log ρ :=
            mul_le_mul_of_nonneg_right hρ hlog.le
          _ = scale * R ρ := by field_simp [hlog.ne']
      have hdiff : (1 : ℝ) ≤ ρ ^ (scale * r - ε / 2) - ρ ^ (scale * r - ε) := by
        have h1_le : (1 : ℝ) ≤ ρ ^ (scale * r - ε) :=
          Real.one_le_rpow h1.le hgt.le
        have hsplit : ρ ^ (scale * r - ε / 2) = ρ ^ (scale * r - ε) * ρ ^ (ε / 2) := by
          rw [← Real.rpow_add hpos]
          congr 1
          ring
        rw [hsplit]
        nlinarith
      linarith
  filter_upwards [h_le_one, h_num, eventually_gt_atTop 0] with ρ h1 hnum hpos
  refine le_min ?_ h1
  have hdiv := div_le_div_of_nonneg_right hnum hpos.le
  have hsub : scale * r - 1 - ε = (scale * r - ε) - 1 := by ring
  have hpow : ρ ^ (scale * r - 1 - ε) = ρ ^ (scale * r - ε) / ρ := by
    rw [hsub, Real.rpow_sub hpos, Real.rpow_one]
  rwa [hpow]

/-! ### Non-vacuity checks -/

/-- Concrete instantiation of `regularizedGamma_ge_exp_neg_mul_rpow_div` at `s = 3, x = 1`. -/
theorem regularizedGamma_three_one_ge_exp_neg_one_div_six :
    Real.exp (-1) / 6 ≤ TauCeti.regularizedGamma 3 1 := by
  have h := regularizedGamma_ge_exp_neg_mul_rpow_div (s := 3) (x := 1) (by norm_num) zero_le_one
  have h3 : (3 : ℝ) = ((2 : ℕ) : ℝ) + 1 := by norm_num
  have hG : Real.Gamma 3 = 2 := by
    rw [h3, Real.Gamma_nat_eq_factorial 2]
    norm_num
  rw [hG, Real.one_rpow, mul_one] at h
  norm_num at h
  exact h

/-- Concrete instantiation of `measureReal_sum_gammaMeasure_lt_ge` on three independent standard
exponential (`Gamma(1, 1)`) variables at `u = 1`. -/
theorem measureReal_sum_three_gammaOne_lt_one_ge :
    Real.exp (-1) / 6 ≤
      (Measure.pi fun _ : Fin 3 ↦ gammaMeasure (1 : ℝ) 1).real {ω | (∑ i : Fin 3, ω i) < 1} := by
  have : IsProbabilityMeasure (gammaMeasure (1 : ℝ) 1) :=
    isProbabilityMeasure_gammaMeasure one_pos one_pos
  have hind : iIndepFun (fun (i : Fin 3) (ω : Fin 3 → ℝ) ↦ ω i)
      (Measure.pi fun _ : Fin 3 ↦ gammaMeasure (1 : ℝ) 1) :=
    iIndepFun_pi (X := fun _ ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id
  have hlaw : ∀ i : Fin 3,
      HasLaw (fun ω : Fin 3 → ℝ ↦ ω i) (gammaMeasure ((1 : ℕ) : ℝ) 1)
        (Measure.pi fun _ : Fin 3 ↦ gammaMeasure (1 : ℝ) 1) := fun i ↦ by
    rw [Nat.cast_one]
    exact ⟨(measurable_pi_apply i).aemeasurable, (measurePreserving_eval _ i).map_eq⟩
  have h := measureReal_sum_gammaMeasure_lt_ge hind one_pos hlaw zero_le_one
  have hcard : (Fintype.card (Fin 3) : ℝ) * (1 : ℕ) = 3 := by norm_num
  have h3 : (3 : ℝ) = ((2 : ℕ) : ℝ) + 1 := by norm_num
  have hG : Real.Gamma 3 = 2 := by
    rw [h3, Real.Gamma_nat_eq_factorial 2]
    norm_num
  rw [hcard, hG, min_self, Real.one_rpow, mul_one] at h
  norm_num at h
  exact h

end Papers.arxiv_0804_4701

end
