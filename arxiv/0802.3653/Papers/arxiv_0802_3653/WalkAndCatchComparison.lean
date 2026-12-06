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
public import Papers.arxiv_0802_3653.IntermediateStops
public import Papers.arxiv_0802_3653.SingleStopDistributions

/-!
# Walk-and-Catch Strategy Comparison and Uniform Headway Thresholds

Comparison between Strategy A (waiting indefinitely at the starting stop) and the optimal
walk-and-catch strategy (walking the full journey distance $d$ with terminal wait $T_W = 0$ and
catching a passing bus with probability $P_C$), together with exact threshold formulas for
uniform bus arrival densities `uniformDensity T`.

## Main declarations

- `optimalWalkCatchExpectedTime`, `optimalWalkCatchExpectedTime_def`,
  `optimalWalkCatchExpectedTime_zero_pc`: optimal walk-and-catch expected travel time
  $E_*[T_t] = d/v_w - P_C \int_0^{T_\delta} (T_\delta - \tau) p(\tau)\,\mathrm{d}\tau$,
  reducing to Strategy B when $P_C = 0$.
- `optimalWalkCatchExpectedTime_le_expectedTravelTimeB`: walking while attempting to catch a
  passing bus never takes longer in expectation than Strategy B ($E_*[T_t] \le d/v_w$).
- `expectedTravelTimeA_sub_optimalWalkCatch`,
  `expectedTravelTimeA_sub_optimalWalkCatch_terms_nonneg`: decomposition of
  $E_A[T_t] - E_*[T_t]$ into nonnegative integral and survival terms minus $T_\delta$.
- `optimalWalkCatchExpectedTime_uniform_gt`,
  `optimalWalkCatch_lt_expectedTravelTimeA_uniform_gt_iff`,
  `optimalWalkCatch_uniform_threshold_endpoints`,
  `optimalWalkCatch_lt_expectedTravelTimeA_uniform_of_two_mul_lt`:
  uniform-headway formulas when $T > T_\delta$, the quadratic threshold
  $P_C > 2(T/T_\delta) - (T/T_\delta)^2$ decreasing from $1$ to $0$ as $T/T_\delta$ increases
  from $1$ to $2$, and unconditional improvement when $T > 2T_\delta$.
- `exists_uniform_intermediate_stop_beats_wait_and_walk`: explicit witness for any valid
  $(d, v_w, v_b)$ showing a uniform headway $T$ and catching probability $P_C \in (0, 1)$ where
  walk-and-catch strictly beats Strategy A, which in turn strictly beats Strategy B.
- `optimalWalkCatchExpectedTime_uniform_lt`,
  `optimalWalkCatch_lt_expectedTravelTimeA_uniform_lt_iff`,
  `expectedTravelTimeA_le_optimalWalkCatch_uniform_lt`,
  `expectedTravelTimeA_lt_optimalWalkCatch_uniform_lt`: uniform-headway formula when $T < T_\delta$,
  showing improvement reduces to $P_C > 1$ so Strategy A remains optimal for all $P_C \le 1$.

## Source correspondence

Formalizes the final comparison and uniform-distribution analysis of the *Intermediate Stops*
section in `main.tex` (`arXiv:0802.3653v1`, lines 285–326):
- `\label{eq:expttintopt}`: `optimalWalkCatchExpectedTime`, `optimalWalkCatchExpectedTime_def`,
  `optimalWalkCatchExpectedTime_zero_pc`, `optimalWalkCatchExpectedTime_le_expectedTravelTimeB`,
  `intermediateExpectedTravelTimeExpanded_full_walk_zero_tw`,
  `intermediateExpectedTravelTime_full_walk_zero_tw`.
- `\label{eq:expttdiff}` and line 303: `expectedTravelTimeA_sub_optimalWalkCatch`,
  `expectedTravelTimeA_sub_optimalWalkCatch_terms_nonneg`.
- `\label{eq:uexptt1}`: `optimalWalkCatchExpectedTime_uniform_gt`.
- `\label{eq:upc1}` and line 317: `optimalWalkCatch_lt_expectedTravelTimeA_uniform_gt_iff`,
  `optimalWalkCatch_uniform_threshold_endpoints`,
  `optimalWalkCatch_lt_expectedTravelTimeA_uniform_of_two_mul_lt`,
  `exists_uniform_intermediate_stop_beats_wait_and_walk`.
- `\label{eq:uexptt2}` and lines 324–326: `optimalWalkCatchExpectedTime_uniform_lt`,
  `optimalWalkCatch_lt_expectedTravelTimeA_uniform_lt_iff`,
  `expectedTravelTimeA_le_optimalWalkCatch_uniform_lt`,
  `expectedTravelTimeA_lt_optimalWalkCatch_uniform_lt`.
-/

@[expose] public section

open MeasureTheory Set

namespace Papers.arxiv_0802_3653

/-! ### Optimal walk-and-catch expected travel time and general comparison with Strategy A -/

/-- Optimal walk-and-catch expected overall travel time
$E_*[T_t] = d/v_w - P_C \int_0^{T_\delta} (T_\delta - \tau) p(\tau)\,\mathrm{d}\tau$, attained
by walking the full distance ($d_1 = d$) with zero terminal wait ($T_W = 0$) and catching a
passing bus with probability $P_C$. -/
noncomputable def optimalWalkCatchExpectedTime (p : ℝ → ℝ) (d vw vb pc : ℝ) : ℝ :=
  d / vw - pc * ∫ τ in (0 : ℝ)..travelTimeDiff d vw vb, (travelTimeDiff d vw vb - τ) * p τ

/-- Definitional expansion of `optimalWalkCatchExpectedTime`. -/
theorem optimalWalkCatchExpectedTime_def (p : ℝ → ℝ) (d vw vb pc : ℝ) :
    optimalWalkCatchExpectedTime p d vw vb pc =
      d / vw - pc * ∫ τ in (0 : ℝ)..travelTimeDiff d vw vb, (travelTimeDiff d vw vb - τ) * p τ :=
  rfl

/-- At $P_C = 0$ (zero probability of catching a passing bus en route), the optimal walk-and-catch
expected time reduces to Strategy B ($d / v_w$). -/
@[simp]
theorem optimalWalkCatchExpectedTime_zero_pc (p : ℝ → ℝ) (d vw vb : ℝ) :
    optimalWalkCatchExpectedTime p d vw vb 0 = expectedTravelTimeB d vw := by
  simp [optimalWalkCatchExpectedTime_def, expectedTravelTimeB_def]

/-- Walking while attempting to catch a passing bus with probability $P_C \ge 0$ never yields a
larger expected travel time than Strategy B ($d/v_w$) whenever $T_\delta \ge 0$ and $p \ge 0$ on
$[0, T_\delta]$. -/
theorem optimalWalkCatchExpectedTime_le_expectedTravelTimeB {p : ℝ → ℝ} {d vw vb pc : ℝ}
    (htd : 0 ≤ travelTimeDiff d vw vb) (hpc : 0 ≤ pc)
    (hp : ∀ τ ∈ Set.Icc 0 (travelTimeDiff d vw vb), 0 ≤ p τ) :
    optimalWalkCatchExpectedTime p d vw vb pc ≤ expectedTravelTimeB d vw := by
  rw [optimalWalkCatchExpectedTime_def, expectedTravelTimeB_def, sub_le_self_iff]
  refine mul_nonneg hpc ?_
  refine intervalIntegral.integral_nonneg htd fun τ hτ ↦ ?_
  exact mul_nonneg (sub_nonneg.mpr hτ.2) (hp τ hτ)

/-- Difference in expected travel time between Strategy A and the optimal walk-and-catch
strategy:
$$E_A[T_t] - E_*[T_t] = P_C T_\delta (1 - R(T_\delta)) +
(1 - P_C)\int_0^{T_\delta} \tau p(\tau)\,\mathrm{d}\tau +
\int_{T_\delta}^\infty \tau p(\tau)\,\mathrm{d}\tau - T_\delta.$$ -/
theorem expectedTravelTimeA_sub_optimalWalkCatch {p : ℝ → ℝ} (hp : IsArrivalDensity p)
    (hint : MeasureTheory.IntegrableOn (fun τ ↦ τ * p τ) (Set.Ioi 0))
    {d vw vb : ℝ} (htd : 0 ≤ travelTimeDiff d vw vb) (pc : ℝ) :
    expectedTravelTimeA p d vb - optimalWalkCatchExpectedTime p d vw vb pc =
      pc * travelTimeDiff d vw vb * (1 - survivalProb p (travelTimeDiff d vw vb)) +
        (1 - pc) * (∫ τ in Set.Ioc 0 (travelTimeDiff d vw vb), τ * p τ) +
        (∫ τ in Set.Ioi (travelTimeDiff d vw vb), τ * p τ) - travelTimeDiff d vw vb := by
  set a := travelTimeDiff d vw vb
  have hsplit := MeasureTheory.setIntegral_union
    (Set.Ioc_disjoint_Ioi_same (a := (0 : ℝ)) (b := a)) measurableSet_Ioi
    (hint.mono_set Set.Ioc_subset_Ioi_self)
    (hint.mono_set (Set.Ioi_subset_Ioi htd))
  rw [Set.Ioc_union_Ioi_eq_Ioi htd] at hsplit
  have htp_int : IntervalIntegrable (fun τ ↦ τ * p τ) volume 0 a := by
    rw [intervalIntegrable_iff, Set.uIoc_of_le htd]
    exact hint.mono_set Set.Ioc_subset_Ioi_self
  have hp_int : IntervalIntegrable p volume 0 a := hp.intervalIntegrable le_rfl htd
  have hsub_int : ∫ τ in (0 : ℝ)..a, (a - τ) * p τ =
      a * (∫ τ in (0 : ℝ)..a, p τ) - ∫ τ in (0 : ℝ)..a, τ * p τ := by
    have hfun : (fun τ ↦ (a - τ) * p τ) = fun τ ↦ a * p τ - τ * p τ := by
      ext τ; ring
    rw [hfun, intervalIntegral.integral_sub (hp_int.const_mul a) htp_int,
      intervalIntegral.integral_const_mul]
  rw [expectedTravelTimeA_def, optimalWalkCatchExpectedTime_def, survivalProb_def]
  change (d / vb + ∫ τ in Set.Ioi (0 : ℝ), τ * p τ) -
      (d / vw - pc * ∫ τ in (0 : ℝ)..a, (a - τ) * p τ) =
    pc * a * (1 - (1 - ∫ τ in (0 : ℝ)..a, p τ)) +
      (1 - pc) * (∫ τ in Set.Ioc 0 a, τ * p τ) +
      (∫ τ in Set.Ioi a, τ * p τ) - a
  rw [hsplit, ← intervalIntegral.integral_of_le htd, hsub_int]
  have ha_def : a = d / vw - d / vb := travelTimeDiff_def d vw vb
  rw [ha_def]
  ring

/-- Every summand in `expectedTravelTimeA_sub_optimalWalkCatch` preceding $-T_\delta$ is
nonnegative whenever $p$ is an arrival density, $T_\delta \ge 0$, and $P_C \in [0, 1]$. -/
theorem expectedTravelTimeA_sub_optimalWalkCatch_terms_nonneg {p : ℝ → ℝ} (hp : IsArrivalDensity p)
    {d vw vb : ℝ} (htd : 0 ≤ travelTimeDiff d vw vb) {pc : ℝ} (hpc0 : 0 ≤ pc) (hpc1 : pc ≤ 1) :
    0 ≤ pc * travelTimeDiff d vw vb * (1 - survivalProb p (travelTimeDiff d vw vb)) ∧
      0 ≤ (1 - pc) * (∫ τ in Set.Ioc 0 (travelTimeDiff d vw vb), τ * p τ) ∧
      0 ≤ ∫ τ in Set.Ioi (travelTimeDiff d vw vb), τ * p τ := by
  have h1 : 0 ≤ 1 - survivalProb p (travelTimeDiff d vw vb) :=
    sub_nonneg.mpr (survivalProb_le_one (fun t ht ↦ hp.nonneg ht) htd)
  have h2 : 0 ≤ ∫ τ in Set.Ioc 0 (travelTimeDiff d vw vb), τ * p τ :=
    setIntegral_nonneg measurableSet_Ioc fun τ hτ ↦ mul_nonneg hτ.1.le (hp.nonneg hτ.1.le)
  have h3 : 0 ≤ ∫ τ in Set.Ioi (travelTimeDiff d vw vb), τ * p τ :=
    setIntegral_nonneg measurableSet_Ioi fun τ hτ ↦
      mul_nonneg (htd.trans hτ.le) (hp.nonneg (htd.trans hτ.le))
  exact ⟨mul_nonneg (mul_nonneg hpc0 htd) h1, mul_nonneg (sub_nonneg.mpr hpc1) h2, h3⟩

/-! ### Uniform arrival density helper integrals -/

private lemma integral_mul_uniform_of_le {g : ℝ → ℝ} {b T : ℝ} (hb : 0 ≤ b) (hbT : b ≤ T) :
    ∫ τ in (0 : ℝ)..b, g τ * uniformDensity T τ =
      (∫ τ in (0 : ℝ)..b, g τ) * (1 / T) := by
  rw [intervalIntegral.integral_of_le hb, setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
  have hcongr : Set.EqOn
      (fun τ ↦ g τ * uniformDensity T τ)
      (fun τ ↦ g τ * (1 / T)) (Set.Ioo 0 b) := by
    intro τ hτ
    dsimp only
    rw [uniformDensity_apply_of_mem (Set.Ioo_subset_Ioo_right hbT hτ)]
  rw [setIntegral_congr_fun measurableSet_Ioo hcongr, setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le hb, intervalIntegral.integral_mul_const]

private lemma integral_const_sub_id (c b : ℝ) :
    ∫ τ in (0 : ℝ)..b, (c - τ) = c * b - b ^ 2 / 2 := by
  rw [intervalIntegral.integral_sub intervalIntegrable_const intervalIntegral.intervalIntegrable_id,
    intervalIntegral.integral_const, integral_id]
  simp only [sub_zero, smul_eq_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
  ring

/-! ### Uniform arrival distribution threshold analysis -/

/-- For the uniform arrival density `uniformDensity T` with headway $T > T_\delta \ge 0$, the
optimal walk-and-catch expected travel time is $E_*[T_t] = d/v_w - P_C \frac{T_\delta^2}{2T}$. -/
theorem optimalWalkCatchExpectedTime_uniform_gt {d vw vb pc T : ℝ}
    (htd : 0 ≤ travelTimeDiff d vw vb) (hTa : travelTimeDiff d vw vb < T) :
    optimalWalkCatchExpectedTime (uniformDensity T) d vw vb pc =
      d / vw - pc * ((travelTimeDiff d vw vb) ^ 2 / (2 * T)) := by
  rw [optimalWalkCatchExpectedTime_def, integral_mul_uniform_of_le htd hTa.le,
    integral_const_sub_id]
  ring

/-- For uniform arrivals `uniformDensity T` with headway $T > T_\delta > 0$, walking while
attempting to catch a passing bus strictly improves on Strategy A ($E_*[T_t] < E_A[T_t]$) if and
only if $P_C > 2(T/T_\delta) - (T/T_\delta)^2$. -/
theorem optimalWalkCatch_lt_expectedTravelTimeA_uniform_gt_iff {d vw vb pc T : ℝ}
    (htd : 0 < travelTimeDiff d vw vb) (hTa : travelTimeDiff d vw vb < T) :
    optimalWalkCatchExpectedTime (uniformDensity T) d vw vb pc <
        expectedTravelTimeA (uniformDensity T) d vb ↔
      2 * (T / travelTimeDiff d vw vb) - (T / travelTimeDiff d vw vb) ^ 2 < pc := by
  have hT : 0 < T := htd.trans hTa
  rw [optimalWalkCatchExpectedTime_uniform_gt htd.le hTa, expectedTravelTimeA_uniformDensity hT]
  have h1 : d / vw - pc * (travelTimeDiff d vw vb ^ 2 / (2 * T)) < d / vb + T / 2 ↔
      travelTimeDiff d vw vb - T / 2 < pc * (travelTimeDiff d vw vb ^ 2 / (2 * T)) := by
    rw [travelTimeDiff_def]
    constructor <;> intro h <;> linarith
  rw [h1]
  have hpos : 0 < travelTimeDiff d vw vb ^ 2 / (2 * T) :=
    div_pos (sq_pos_of_pos htd) (by positivity)
  rw [← div_lt_iff₀ hpos]
  have ha : travelTimeDiff d vw vb ≠ 0 := htd.ne'
  have hTne : T ≠ 0 := hT.ne'
  have halg : (travelTimeDiff d vw vb - T / 2) / (travelTimeDiff d vw vb ^ 2 / (2 * T)) =
      2 * (T / travelTimeDiff d vw vb) - (T / travelTimeDiff d vw vb) ^ 2 := by
    field_simp
  rw [halg]

/-- Endpoint values and strict antitonicity of the uniform catch-probability threshold
$r \mapsto 2r - r^2$ on $[1, 2]$: it equals $1$ at $r = 1$, equals $0$ at $r = 2$, and is
strictly decreasing on $[1, 2]$. -/
theorem optimalWalkCatch_uniform_threshold_endpoints :
    2 * (1 : ℝ) - (1 : ℝ) ^ 2 = 1 ∧
      2 * (2 : ℝ) - (2 : ℝ) ^ 2 = 0 ∧
      StrictAntiOn (fun r : ℝ ↦ 2 * r - r ^ 2) (Set.Icc 1 2) := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro r₁ hr₁ r₂ hr₂ hr
  dsimp only
  nlinarith [hr₁.1, hr₂.1]

/-- For uniform arrivals `uniformDensity T` with $T > 2T_\delta > 0$ and any $P_C \ge 0$, the
optimal walk-and-catch strategy strictly improves on Strategy A ($E_*[T_t] < E_A[T_t]$). -/
theorem optimalWalkCatch_lt_expectedTravelTimeA_uniform_of_two_mul_lt {d vw vb pc T : ℝ}
    (htd : 0 < travelTimeDiff d vw vb) (hT_gt : 2 * travelTimeDiff d vw vb < T) (hpc : 0 ≤ pc) :
    optimalWalkCatchExpectedTime (uniformDensity T) d vw vb pc <
      expectedTravelTimeA (uniformDensity T) d vb := by
  have hlt1 : optimalWalkCatchExpectedTime (uniformDensity T) d vw vb pc ≤
      expectedTravelTimeB d vw :=
    optimalWalkCatchExpectedTime_le_expectedTravelTimeB htd.le hpc fun τ _ ↦ by
      rw [uniformDensity_def, Set.indicator_apply]
      split_ifs
      · exact div_nonneg zero_le_one (by linarith)
      · exact le_rfl
  exact hlt1.trans_lt (uniform_case_gt htd hT_gt).2.2.2.2.2

/-- For any positive journey distance $d > 0$ and speeds $0 < v_w < v_b$, there exist a uniform
headway $T > 0$ (namely $T = \frac{3}{2} T_\delta$) and an en-route catching probability
$P_C \in (0, 1)$ (namely $P_C = \frac{7}{8}$) such that Strategy A strictly beats Strategy B while
the walk-and-catch strategy strictly beats Strategy A. -/
theorem exists_uniform_intermediate_stop_beats_wait_and_walk {d vw vb : ℝ}
    (hd : 0 < d) (hvw : 0 < vw) (hvb : vw < vb) :
    ∃ T > 0, ∃ pc ∈ Set.Ioo (0 : ℝ) 1,
      expectedTravelTimeA (uniformDensity T) d vb < expectedTravelTimeB d vw ∧
      optimalWalkCatchExpectedTime (uniformDensity T) d vw vb pc <
        expectedTravelTimeA (uniformDensity T) d vb := by
  have htd : 0 < travelTimeDiff d vw vb := travelTimeDiff_pos hd hvw hvb
  refine ⟨(3 / 2) * travelTimeDiff d vw vb, by positivity, 7 / 8, by norm_num, ?_, ?_⟩
  · have hT : 0 < (3 / 2) * travelTimeDiff d vw vb := by positivity
    rw [expectedTravelTimeA_uniformDensity hT, expectedTravelTimeB_def]
    have ha : travelTimeDiff d vw vb = d / vw - d / vb := travelTimeDiff_def d vw vb
    linarith
  · have hTa : travelTimeDiff d vw vb < (3 / 2) * travelTimeDiff d vw vb := by linarith
    rw [optimalWalkCatch_lt_expectedTravelTimeA_uniform_gt_iff htd hTa]
    have hdiv : ((3 / 2) * travelTimeDiff d vw vb) / travelTimeDiff d vw vb = 3 / 2 :=
      mul_div_cancel_right₀ _ htd.ne'
    rw [hdiv]
    norm_num

/-- For the uniform arrival density `uniformDensity T` with headway $0 < T < T_\delta$, the
optimal walk-and-catch expected travel time is $E_*[T_t] = d/v_w - P_C (T_\delta - T/2)$. -/
theorem optimalWalkCatchExpectedTime_uniform_lt {d vw vb pc T : ℝ}
    (hT : 0 < T) (hTa : T < travelTimeDiff d vw vb) :
    optimalWalkCatchExpectedTime (uniformDensity T) d vw vb pc =
      d / vw - pc * (travelTimeDiff d vw vb - T / 2) := by
  set a := travelTimeDiff d vw vb
  have ha_pos : 0 < a := hT.trans hTa
  have hfun : (fun τ ↦ (a - τ) * uniformDensity T τ) =
      (Set.Ioo 0 T).indicator (fun τ ↦ (a - τ) * (1 / T)) := by
    ext τ
    rw [uniformDensity_def, Set.indicator_apply, Set.indicator_apply]
    split_ifs <;> ring
  have hint_eq : ∫ τ in (0 : ℝ)..a, (a - τ) * uniformDensity T τ = a - T / 2 := by
    rw [intervalIntegral.integral_of_le ha_pos.le, hfun,
      MeasureTheory.integral_indicator measurableSet_Ioo,
      MeasureTheory.Measure.restrict_restrict measurableSet_Ioo,
      Set.inter_eq_left.mpr (Set.Ioo_subset_Ioc_self.trans (Set.Ioc_subset_Ioc_right hTa.le)),
      setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hT.le,
      intervalIntegral.integral_mul_const, integral_const_sub_id]
    have hTne : T ≠ 0 := hT.ne'
    field_simp
  rw [optimalWalkCatchExpectedTime_def]
  change d / vw - pc * ∫ τ in (0 : ℝ)..a, (a - τ) * uniformDensity T τ = d / vw - pc * (a - T / 2)
  rw [hint_eq]

/-- For uniform arrivals `uniformDensity T` with headway $0 < T < T_\delta$, walk-and-catch
strictly beats Strategy A ($E_*[T_t] < E_A[T_t]$) if and only if $1 < P_C$. -/
theorem optimalWalkCatch_lt_expectedTravelTimeA_uniform_lt_iff {d vw vb pc T : ℝ}
    (hT : 0 < T) (hTa : T < travelTimeDiff d vw vb) :
    optimalWalkCatchExpectedTime (uniformDensity T) d vw vb pc <
        expectedTravelTimeA (uniformDensity T) d vb ↔
      1 < pc := by
  rw [optimalWalkCatchExpectedTime_uniform_lt hT hTa, expectedTravelTimeA_uniformDensity hT]
  have hdiff_pos : 0 < travelTimeDiff d vw vb - T / 2 := by linarith
  have ha : travelTimeDiff d vw vb = d / vw - d / vb := travelTimeDiff_def d vw vb
  have hrew : d / vw - pc * (travelTimeDiff d vw vb - T / 2) < d / vb + T / 2 ↔
      1 * (travelTimeDiff d vw vb - T / 2) < pc * (travelTimeDiff d vw vb - T / 2) := by
    constructor <;> intro h <;> linarith
  rw [hrew, mul_lt_mul_iff_left₀ hdiff_pos]

/-- For uniform arrivals `uniformDensity T` with headway $0 < T < T_\delta$ and any catching
probability $P_C \le 1$, Strategy A has expected travel time no larger than the walk-and-catch
strategy ($E_A[T_t] \le E_*[T_t]$). -/
theorem expectedTravelTimeA_le_optimalWalkCatch_uniform_lt {d vw vb pc T : ℝ}
    (hT : 0 < T) (hTa : T < travelTimeDiff d vw vb) (hpc : pc ≤ 1) :
    expectedTravelTimeA (uniformDensity T) d vb ≤
      optimalWalkCatchExpectedTime (uniformDensity T) d vw vb pc := by
  rw [← not_lt]
  intro hlt
  have hgt := (optimalWalkCatch_lt_expectedTravelTimeA_uniform_lt_iff hT hTa).mp hlt
  linarith

/-- For uniform arrivals `uniformDensity T` with headway $0 < T < T_\delta$ and any realistic
catching probability $P_C < 1$, Strategy A strictly outperforms the walk-and-catch strategy
($E_A[T_t] < E_*[T_t]$). -/
theorem expectedTravelTimeA_lt_optimalWalkCatch_uniform_lt {d vw vb pc T : ℝ}
    (hT : 0 < T) (hTa : T < travelTimeDiff d vw vb) (hpc : pc < 1) :
    expectedTravelTimeA (uniformDensity T) d vb <
      optimalWalkCatchExpectedTime (uniformDensity T) d vw vb pc := by
  rw [expectedTravelTimeA_uniformDensity hT, optimalWalkCatchExpectedTime_uniform_lt hT hTa]
  have hdiff_pos : 0 < travelTimeDiff d vw vb - T / 2 := by linarith
  have hmul : pc * (travelTimeDiff d vw vb - T / 2) < 1 * (travelTimeDiff d vw vb - T / 2) :=
    mul_lt_mul_of_pos_right hpc hdiff_pos
  have ha : travelTimeDiff d vw vb = d / vw - d / vb := travelTimeDiff_def d vw vb
  linarith

/-- Setting $d_1 = d$ and $T_W = 0$ in the expanded intermediate-stop expected travel time yields
$E_*[T_t] = d/v_w - P_C \int_0^{T_\delta} (T_\delta - \tau) p(\tau)\,\mathrm{d}\tau$. -/
theorem intermediateExpectedTravelTimeExpanded_full_walk_zero_tw {p : ℝ → ℝ} {d vw vb pc : ℝ}
    (hint : IntervalIntegrable p volume 0 (travelTimeDiff d vw vb)) :
    intermediateExpectedTravelTimeExpanded p d d vw vb pc 0 =
      optimalWalkCatchExpectedTime p d vw vb pc := by
  have ht1 : walkTimeGain d vw vb = travelTimeDiff d vw vb := rfl
  rw [intermediateExpectedTravelTimeExpanded_def, optimalWalkCatchExpectedTime_def,
    notMissBusProb_def, missBusProb_def, ht1]
  simp only [intervalIntegral.integral_same, sub_zero, add_zero]
  set a := travelTimeDiff d vw vb
  have htp_int : IntervalIntegrable (fun τ ↦ τ * p τ) volume 0 a :=
    hint.continuousOn_mul continuous_id.continuousOn
  have hfun1 : (fun τ ↦ (τ + d / vb) * p τ) = fun τ ↦ τ * p τ + (d / vb) * p τ := by
    ext τ; ring
  have hfun2 : (fun τ ↦ (a - τ) * p τ) = fun τ ↦ a * p τ - τ * p τ := by
    ext τ; ring
  rw [hfun1, hfun2, intervalIntegral.integral_add htp_int (hint.const_mul (d / vb)),
    intervalIntegral.integral_sub (hint.const_mul a) htp_int,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have ha_def : a = d / vw - d / vb := travelTimeDiff_def d vw vb
  rw [ha_def]
  ring

/-- When $\Pr(M) \ne 0$ and $\Pr(\bar{M}) \ne 0$ at $d_1 = d$, the conditional intermediate-stop
expected travel time at $d_1 = d, T_W = 0$ equals `optimalWalkCatchExpectedTime`. -/
theorem intermediateExpectedTravelTime_full_walk_zero_tw {p : ℝ → ℝ} {d vw vb pc : ℝ}
    (hint : IntervalIntegrable p volume 0 (travelTimeDiff d vw vb))
    (hpm : missBusProb p d vw vb ≠ 0) (hpbar : notMissBusProb p d vw vb ≠ 0) :
    intermediateExpectedTravelTime p d d vw vb pc 0 =
      optimalWalkCatchExpectedTime p d vw vb pc := by
  rw [intermediateExpectedTravelTime_eq_expanded hpm hpbar,
    intermediateExpectedTravelTimeExpanded_full_walk_zero_tw hint]

end Papers.arxiv_0802_3653
