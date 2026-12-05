module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nguyen Van Minh, "Asymptotic Behavior of
   Individual Orbits of Discrete Systems", arXiv:0811.0544 (v1),
   https://arxiv.org/abs/0811.0544. Original paper copyright (c) 2008 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_0811_0544.CyclicShiftSubspace
public import Papers.arxiv_0811_0544.IndividualOrbits
public import Papers.arxiv_0811_0544.IsolatedSingularity
public import Papers.arxiv_0811_0544.QuotientShift

import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas
import TauCeti.Analysis.Complex.Laurent.Expansion
import TauCeti.Analysis.Complex.Laurent.Series

/-!
# Tauberian Stability Theorems for Individual Orbits

Section 2.2 (Theorem 2.8, Remark 2.9, and Theorem 2.10) of Nguyen Van Minh,
*Asymptotic Behavior of Individual Orbits of Discrete Systems* (`arXiv:0811.0544v1`), generalized
over any admissible submodule `M` satisfying `ConditionH M` and specialized to `M = c0Submodule X`.

## Main declarations

* `Papers.arxiv_0811_0544.exists_eigenvector_of_isolated_orbitSpectrumQuot`: first-order pole
  eigenvector property of `\bar S` on `\mathcal{M}_{\bar x}` at an isolated point of `σ_M(x)`.
* `Papers.arxiv_0811_0544.exists_isolated_point_of_isClosed_countable_nonempty`: Cantor–Baire
  isolated-point theorem for nonempty closed countable subsets of `ℂ`.
* `Papers.arxiv_0811_0544.mem_of_countable_orbitSpectrum`,
  `Papers.arxiv_0811_0544.tendsto_atTop_nhds_zero_of_countable_orbitSpectrum`: **Theorem 2.8**,
  the Tauberian theorem for countable orbit spectrum.
* `Papers.arxiv_0811_0544.shift_sub_self_mem_of_spectrum_inter_sphere_subset_one_via_tauberian`:
  **Remark 2.9**, alternative proof of Theorem 2.1 via Lemma 2.5 and Theorem 2.8.
* `Papers.arxiv_0811_0544.mem_of_countable_spectrum_inter_sphere`,
  `Papers.arxiv_0811_0544.tendsto_atTop_nhds_zero_of_countable_spectrum_inter_sphere`:
  **Theorem 2.10**, strong asymptotic stability for countable peripheral spectrum.

## Source correspondence

Corresponds to `main.tex`:
- Section 2.2 (Theorem 2.8, Remark 2.9, and Theorem 2.10; lines 426–489).
-/

public section

noncomputable section

open Filter Metric Set Topology Complex
open scoped ENNReal Topology Real

namespace Papers.arxiv_0811_0544

open scoped Papers.arxiv_0811_0544

section TauberianHelpers

private lemma mul_resolvent_self_taub {A : Type*} [Ring A] [Algebra ℂ A] {a : A} {z : ℂ}
    (hz : z ∈ resolventSet ℂ a) :
    (algebraMap ℂ A z - a) * resolvent a z = 1 := by
  calc
    (algebraMap ℂ A z - a) * resolvent a z = (hz.unit : A) * ↑hz.unit⁻¹ := by
      rw [hz.unit_spec, spectrum.resolvent_eq hz]
    _ = 1 := Units.mul_inv hz.unit

private lemma sub_smul_resolvent_apply_taub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (T : E →L[ℂ] E) {z : ℂ} (hz : z ∈ resolventSet ℂ T) (v : E) :
    z • resolvent T z v - T (resolvent T z v) = v := by
  have h := DFunLike.congr_fun (mul_resolvent_self_taub hz) v
  simpa [sub_apply, Algebra.algebraMap_eq_smul_one] using h

private lemma tendsto_rayMap_nhdsNE_taub {z : ℂ} (hz : z ≠ 0) :
    Tendsto (fun s : ℝ ↦ (s / ‖z‖) • z) (𝓝[>] ‖z‖) (𝓝[≠] z) := by
  rw [tendsto_nhdsWithin_iff]
  have hnorm0 : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  refine ⟨?_, ?_⟩
  · have hcont : Continuous (fun s : ℝ ↦ ((s / ‖z‖ : ℝ) : ℂ) * z) :=
      (Complex.continuous_ofReal.comp (continuous_id.div_const ‖z‖)).mul continuous_const
    have hval : ((‖z‖ / ‖z‖ : ℝ) : ℂ) * z = z := by
      rw [div_self hnorm0, Complex.ofReal_one, one_mul]
    have ht : Tendsto (fun s : ℝ ↦ ((s / ‖z‖ : ℝ) : ℂ) * z) (𝓝[>] ‖z‖)
        (𝓝 (((‖z‖ / ‖z‖ : ℝ) : ℂ) * z)) :=
      hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    rw [hval] at ht
    simpa only [real_smul] using ht
  · filter_upwards [self_mem_nhdsWithin] with s hs heq
    have hnorm := congrArg norm heq
    rw [real_smul, norm_mul, Complex.norm_real, Real.norm_of_nonneg] at hnorm
    · have : s = ‖z‖ := by
        rw [div_mul_cancel₀ _ hnorm0] at hnorm
        exact hnorm
      exact hs.ne' this
    · exact div_nonneg (le_trans (norm_nonneg z) hs.le) (norm_nonneg z)

private lemma inv_abs_one_sub_exp_le_taub {t : ℝ} (ht0 : t ≠ 0) (ht1 : |t| ≤ 1) :
    |1 - Real.exp t|⁻¹ ≤ 2 / |t| := by
  have hpos : 0 < |t| := abs_pos.mpr ht0
  have hne : 1 - Real.exp t ≠ 0 := by
    intro h
    have h1 : Real.exp t = 1 := (sub_eq_zero.mp h).symm
    rw [Real.exp_eq_one_iff] at h1
    exact ht0 h1
  have hlower : |t| ≤ 2 * |1 - Real.exp t| := by
    by_cases hneg : 0 < t
    · have h1 : t ≤ Real.exp t - 1 := by linarith [Real.add_one_le_exp t]
      rw [abs_of_pos hneg, abs_sub_comm, abs_of_nonneg (by linarith)]
      linarith
    · have hle0 : t < 0 := lt_of_le_of_ne (not_lt.mp hneg) ht0
      have hneg_t : 0 < -t := neg_pos.mpr hle0
      have hle1 : -t ≤ 1 := by simpa [abs_of_neg hle0] using ht1
      have hbound : 1 - Real.exp t ≥ (-t) / 2 := by
        have hexp_ge : 1 + (-t) ≤ Real.exp (-t) := by linarith [Real.add_one_le_exp (-t)]
        have hexp_inv : Real.exp t = (Real.exp (-t))⁻¹ := by rw [← Real.exp_neg, neg_neg]
        rw [hexp_inv]
        have h1 : (Real.exp (-t))⁻¹ ≤ (1 + (-t))⁻¹ := inv_anti₀ (by linarith) hexp_ge
        have h2 : 1 - (1 + (-t))⁻¹ = (-t) / (1 + (-t)) := by
          field_simp [show (1 + (-t) : ℝ) ≠ 0 by linarith]; ring
        have h3 : (-t) / 2 ≤ (-t) / (1 + (-t)) :=
          div_le_div_of_nonneg_left hneg_t.le (by linarith) (by linarith)
        linarith
      rw [abs_of_neg hle0, abs_of_nonneg (by linarith)]
      linarith
  rw [← one_div, div_le_div_iff₀ (abs_pos.mpr hne) hpos]
  linarith

private lemma exp_mem_ball_of_norm_lt_taub {ξ₀ : ℂ} (hξnorm : ‖ξ₀‖ = 1) {ρ : ℝ} (hρ : 0 < ρ) :
    let δ₀ : ℝ := min 1 (Real.log (1 + min (ρ / 2) (1 / 2)))
    ∀ z : ℂ, ‖z‖ < δ₀ → ξ₀ * Complex.exp z ∈ Metric.ball ξ₀ ρ := by
  intro δ₀ z hz
  have hsub : ‖Complex.exp z - 1‖ ≤ Real.exp ‖z‖ - 1 := by
    simpa [Finset.sum_range_one] using Complex.norm_exp_sub_sum_le_exp_norm_sub_sum z 1
  have hρhalf : 0 < min (ρ / 2) (1 / 2) := lt_min (half_pos hρ) (by norm_num)
  have hexp_lt : Real.exp ‖z‖ < 1 + min (ρ / 2) (1 / 2) := by
    have hzlog : ‖z‖ < Real.log (1 + min (ρ / 2) (1 / 2)) :=
      lt_of_lt_of_le hz (min_le_right _ _)
    have := Real.exp_lt_exp.mpr hzlog
    rwa [Real.exp_log (by linarith)] at this
  rw [Metric.mem_ball, dist_eq_norm]
  calc
    ‖ξ₀ * Complex.exp z - ξ₀‖ = ‖ξ₀‖ * ‖Complex.exp z - 1‖ := by
      rw [show ξ₀ * Complex.exp z - ξ₀ = ξ₀ * (Complex.exp z - 1) by ring, norm_mul]
    _ = ‖Complex.exp z - 1‖ := by rw [hξnorm, one_mul]
    _ ≤ Real.exp ‖z‖ - 1 := hsub
    _ < min (ρ / 2) (1 / 2) := by linarith
    _ ≤ ρ / 2 := min_le_left _ _
    _ < ρ := half_lt_self hρ

private def outerRaySeqTaub (ξ₀ : ℂ) (n : ℕ) : ℂ :=
  ((1 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ) * ξ₀

private lemma norm_outerRaySeqTaub_gt_one {ξ₀ : ℂ} (hξ1 : ‖ξ₀‖ = 1) (n : ℕ) :
    1 < ‖outerRaySeqTaub ξ₀ n‖ := by
  dsimp [outerRaySeqTaub]
  rw [norm_mul, Complex.norm_real, hξ1, mul_one, Real.norm_of_nonneg (by positivity)]
  have : 0 < 1 / ((n : ℝ) + 1) := by positivity
  linarith

private lemma tendsto_outerRaySeqTaub (ξ₀ : ℂ) :
    Tendsto (outerRaySeqTaub ξ₀) atTop (𝓝 ξ₀) := by
  have ht1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) + 1 / ((n : ℝ) + 1)) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
  rw [add_zero] at ht1
  have ht2 : Tendsto (fun n : ℕ ↦ ((1 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝 ((1 : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp ht1
  rw [Complex.ofReal_one] at ht2
  have hmul := ht2.mul_const ξ₀
  rw [one_mul] at hmul
  exact hmul

private lemma tendsto_outerRaySeqTaub_nhdsNE {ξ₀ : ℂ} (hξ1 : ‖ξ₀‖ = 1) :
    Tendsto (outerRaySeqTaub ξ₀) atTop (𝓝[≠] ξ₀) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨tendsto_outerRaySeqTaub ξ₀, Eventually.of_forall fun n h0 ↦ ?_⟩
  have h1 := congrArg norm h0
  rw [hξ1] at h1
  linarith [norm_outerRaySeqTaub_gt_one hξ1 n]

end TauberianHelpers

section TauberianTheoremAndMain2

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
variable (M : Submodule ℂ (lp (fun _ : ℕ ↦ X) ∞)) [hM : ConditionH M]

private lemma removable_singularity_of_ball_nhds (q : lp (fun _ : ℕ ↦ X) ∞ ⧸ M) {ξ₀ : ℂ}
    (hξ₀ : ξ₀ ∈ Metric.sphere (0 : ℂ) 1) {ρ : ℝ} (hρpos : 0 < ρ)
    (hρsub : (Metric.ball ξ₀ ρ \ {ξ₀}) ⊆ (orbitSpectrumQuot M q)ᶜ)
    (hray : TendstoRay (fun lam ↦ (lam - ξ₀) • resolvent (shiftQuot M) lam q) ξ₀ 0) :
    ξ₀ ∉ orbitSpectrumQuot M q := by
  have hξnorm : ‖ξ₀‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hξ₀
  have hξne : ξ₀ ≠ 0 := norm_ne_zero_iff.mp (by rw [hξnorm]; norm_num)
  let Φ : ℂ → (lp (fun _ : ℕ ↦ X) ∞ ⧸ M) := fun z ↦ resolventExt M q (ξ₀ * Complex.exp z)
  let δ₀ : ℝ := min 1 (Real.log (1 + min (ρ / 2) (1 / 2)))
  have hδ₀_pos : 0 < δ₀ := lt_min zero_lt_one (Real.log_pos (by
    have : 0 < min (ρ / 2) (1 / 2) := lt_min (half_pos hρpos) (by norm_num)
    linarith))
  have hδ₀_le_one : δ₀ ≤ 1 := min_le_left _ _
  have hΦ_diff :
      DifferentiableOn ℂ Φ (Metric.eball 0 (ENNReal.ofReal δ₀) \ Metric.closedBall 0 0) := by
    intro z hz
    have hzd : ‖z‖ < δ₀ := by
      have h := hz.1
      rw [Metric.mem_eball, edist_dist, dist_zero_right,
        ENNReal.ofReal_lt_ofReal_iff hδ₀_pos] at h
      exact h
    have hz0 : z ≠ 0 := fun h0 ↦ hz.2 (h0 ▸ Metric.mem_closedBall_self le_rfl)
    have hexp_ne : ξ₀ * Complex.exp z ≠ ξ₀ := by
      intro heq
      have hexp1 : Complex.exp z = 1 := mul_left_cancel₀ hξne (by simpa using heq)
      obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hexp1
      by_cases hk0 : k = 0
      · rw [hk0, Int.cast_zero, zero_mul] at hk
        exact hz0 hk
      · have hnorm_z : ‖z‖ = |(k : ℝ)| * (2 * π) := by
          rw [hk, norm_mul, norm_mul, norm_mul, Complex.norm_intCast, Complex.norm_ofNat,
            Complex.norm_real, Complex.norm_I, mul_one, Real.norm_of_nonneg Real.pi_pos.le]
        have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
        have h2pi : 2 * π ≤ ‖z‖ := by rw [hnorm_z]; nlinarith [Real.pi_pos]
        linarith [Real.two_le_pi, hzd, hδ₀_le_one]
    have hmem_compl : ξ₀ * Complex.exp z ∈ (orbitSpectrumQuot M q)ᶜ :=
      hρsub ⟨exp_mem_ball_of_norm_lt_taub hξnorm hρpos z hzd, hexp_ne⟩
    exact (((differentiableOn_resolventExt M q).differentiableAt
      ((isOpen_compl_orbitSpectrumQuot M q).mem_nhds hmem_compl)).comp z
      (differentiableAt_id.cexp.const_mul ξ₀)).differentiableWithinAt
  have hΦ_bound : ∀ r : ℝ, 0 < r → r < δ₀ →
      ∀ w ∈ Metric.sphere (0 : ℂ) r, w.re ≠ 0 → ‖Φ w‖ ≤ (2 * ‖q‖) / |w.re| := by
    intro r hrpos hrδ w hw hre0
    have hwnorm : ‖w‖ = r := by simpa [Metric.mem_sphere, dist_zero_right] using hw
    have hw_lt : ‖w‖ < δ₀ := hwnorm.symm ▸ hrδ
    have hre_le : |w.re| ≤ 1 := (Complex.abs_re_le_norm w).trans (hw_lt.le.trans hδ₀_le_one)
    have hlam_norm : ‖ξ₀ * Complex.exp w‖ = Real.exp w.re := by
      rw [norm_mul, hξnorm, one_mul, Complex.norm_exp]
    have hlam_ne : ‖ξ₀ * Complex.exp w‖ ≠ 1 := by
      rw [hlam_norm]
      intro h1
      rw [Real.exp_eq_one_iff] at h1
      exact hre0 h1
    change ‖resolventExt M q (ξ₀ * Complex.exp w)‖ ≤ _
    rw [resolventExt_eq_of_norm_ne_one M q hlam_ne]
    calc
      ‖resolvent (shiftQuot M) (ξ₀ * Complex.exp w) q‖
        ≤ |‖ξ₀ * Complex.exp w‖ - 1|⁻¹ * ‖q‖ := norm_resolvent_shiftQuot_apply_le M hlam_ne q
      _ = |1 - Real.exp w.re|⁻¹ * ‖q‖ := by rw [hlam_norm, abs_sub_comm]
      _ ≤ (2 / |w.re|) * ‖q‖ :=
        mul_le_mul_of_nonneg_right (inv_abs_one_sub_exp_le_taub hre0 hre_le) (norm_nonneg q)
      _ = (2 * ‖q‖) / |w.re| := by ring
  let r₀ : ℝ := δ₀ / 2
  have hr₀_pos : 0 < r₀ := half_pos hδ₀_pos
  have hr₀_lt : r₀ < δ₀ := half_lt_self hδ₀_pos
  have hΦ_laurent :
      TauCeti.HasLaurentSeriesOnAnnulus Φ (TauCeti.circleLaurentCoeff Φ 0 r₀) 0 0
        (ENNReal.ofReal δ₀) :=
    hΦ_diff.hasLaurentSeriesOnAnnulus le_rfl hr₀_pos
      ((ENNReal.ofReal_lt_ofReal_iff hδ₀_pos).mpr hr₀_lt)
  have ha_neg : ∀ k : ℕ, 2 ≤ k → TauCeti.circleLaurentCoeff Φ 0 r₀ (-(k : ℤ)) = 0 :=
    carleman_neg_coeff_eq_zero hδ₀_pos (by positivity) hr₀_pos hr₀_lt hΦ_diff hΦ_bound
  let Ψext : ℂ → (lp (fun _ : ℕ ↦ X) ∞ ⧸ M) :=
    fun z ↦ z • TauCeti.laurentPosPart (TauCeti.circleLaurentCoeff Φ 0 r₀) 0 z +
      TauCeti.circleLaurentCoeff Φ 0 r₀ (-1)
  have hΨ_pos : AnalyticAt ℂ Ψext 0 := by
    have h0mem : (0 : ℂ) ∈ Metric.eball 0 (ENNReal.ofReal δ₀) := by
      simpa [Metric.mem_eball] using ENNReal.ofReal_pos.mpr hδ₀_pos
    exact (analyticAt_id.smul (hΦ_laurent.analyticOnNhd_laurentPosPart 0 h0mem)).add
      analyticAt_const
  have hΨ_eq : ∀ z ∈ Metric.eball (0 : ℂ) (ENNReal.ofReal δ₀) \ Metric.closedBall 0 0,
      z • Φ z = Ψext z := by
    intro z hz
    have hz0 : z ≠ 0 := fun h0 ↦ hz.2 (by simp [h0])
    have hΦ_eq := hΦ_laurent.eq_laurentPosPart_add_laurentNegPart hz
    have hneg_eq :
        TauCeti.laurentNegPart (TauCeti.circleLaurentCoeff Φ 0 r₀) 0 z =
          z⁻¹ • TauCeti.circleLaurentCoeff Φ 0 r₀ (-1) := by
      rw [TauCeti.laurentNegPart_def]
      have hzero : ∀ n : ℕ, n ≠ 0 →
          (z - 0) ^ (-((n : ℤ) + 1)) •
            TauCeti.circleLaurentCoeff Φ 0 r₀ (-((n : ℤ) + 1)) = 0 := by
        intro n hn
        have ha0 : TauCeti.circleLaurentCoeff Φ 0 r₀ (-((n : ℤ) + 1)) = 0 := by
          exact_mod_cast ha_neg (n + 1) (by omega)
        rw [ha0, smul_zero]
      simpa only [Nat.cast_zero, zero_add, sub_zero, zpow_neg_one] using
        (hasSum_single 0 hzero).tsum_eq
    rw [hΦ_eq, hneg_eq, smul_add, smul_smul, mul_inv_cancel₀ hz0, one_smul]
  have hdiv_slit : ξ₀ / ξ₀ ∈ Complex.slitPlane := by
    rw [div_self hξne]; exact Complex.one_mem_slitPlane
  have hlog_an : AnalyticAt ℂ (fun lam : ℂ ↦ Complex.log (lam / ξ₀)) ξ₀ :=
    (analyticAt_id.div analyticAt_const hξne).clog hdiv_slit
  have hlog0 : Complex.log (ξ₀ / ξ₀) = 0 := by rw [div_self hξne, Complex.log_one]
  let H : ℂ → (lp (fun _ : ℕ ↦ X) ∞ ⧸ M) := fun lam ↦ Ψext (Complex.log (lam / ξ₀))
  have hH_an : AnalyticAt ℂ H ξ₀ := by
    have hΨ_at : AnalyticAt ℂ Ψext (Complex.log (ξ₀ / ξ₀)) := by rwa [hlog0]
    exact AnalyticAt.comp (g := Ψext) (f := fun lam : ℂ ↦ Complex.log (lam / ξ₀)) hΨ_at hlog_an
  have hH_eq : ∀ᶠ lam in 𝓝[≠] ξ₀,
      (lam - ξ₀) • resolventExt M q lam =
        ((lam - ξ₀) / Complex.log (lam / ξ₀)) • H lam := by
    have hball_log : ∀ᶠ lam in 𝓝 ξ₀, ‖Complex.log (lam / ξ₀)‖ < δ₀ := by
      have htend : Tendsto (fun lam : ℂ ↦ Complex.log (lam / ξ₀)) (𝓝 ξ₀) (𝓝 0) := by
        simpa [hlog0] using hlog_an.continuousAt.tendsto
      filter_upwards [htend.eventually (Metric.ball_mem_nhds 0 hδ₀_pos)] with lam hlam
      simpa [Metric.mem_ball, dist_zero_right] using hlam
    have hball_ξ : ∀ᶠ lam in 𝓝 ξ₀, ‖lam - ξ₀‖ < ‖ξ₀‖ := by
      have hpos : 0 < ‖ξ₀‖ := by rw [hξnorm]; exact zero_lt_one
      filter_upwards [Metric.ball_mem_nhds ξ₀ hpos] with lam hlam
      simpa [Metric.mem_ball, dist_eq_norm] using hlam
    filter_upwards [nhdsWithin_le_nhds hball_log, nhdsWithin_le_nhds hball_ξ,
      self_mem_nhdsWithin] with lam hlamδ hlamξ hlamne
    have hlam0 : lam ≠ 0 := by
      intro h0; rw [h0, zero_sub, norm_neg] at hlamξ; exact lt_irrefl _ hlamξ
    have hlog_ne0 : Complex.log (lam / ξ₀) ≠ 0 := by
      intro h0
      have hexp := congrArg Complex.exp h0
      rw [Complex.exp_log (div_ne_zero hlam0 hξne), Complex.exp_zero,
        div_eq_one_iff_eq hξne] at hexp
      exact hlamne hexp
    have hΨlam := hΨ_eq (Complex.log (lam / ξ₀)) ⟨by
      rw [Metric.mem_eball, edist_dist, dist_zero_right, ENNReal.ofReal_lt_ofReal_iff hδ₀_pos]
      exact hlamδ, by simpa [Metric.mem_closedBall, dist_zero_right] using hlog_ne0⟩
    have hlam_exp : ξ₀ * Complex.exp (Complex.log (lam / ξ₀)) = lam := by
      rw [Complex.exp_log (div_ne_zero hlam0 hξne), mul_div_cancel₀ _ hξne]
    have hΨval : H lam = Complex.log (lam / ξ₀) • resolventExt M q lam := by
      change Ψext (Complex.log (lam / ξ₀)) = _
      rw [← hΨlam]
      change Complex.log (lam / ξ₀) •
        resolventExt M q (ξ₀ * Complex.exp (Complex.log (lam / ξ₀))) = _
      rw [hlam_exp]
    rw [hΨval, smul_smul, div_mul_cancel₀ _ hlog_ne0]
  have hlog_deriv : HasDerivAt (fun lam : ℂ ↦ Complex.log (lam / ξ₀)) (1 / ξ₀) ξ₀ := by
    simpa [div_self hξne] using ((hasDerivAt_id ξ₀).div_const ξ₀).clog hdiv_slit
  let Q : ℂ → ℂ := dslope (fun lam : ℂ ↦ Complex.log (lam / ξ₀)) ξ₀
  have hQ_an : AnalyticAt ℂ Q ξ₀ := hlog_an.dslope ξ₀
  have hQ_ξ₀ : Q ξ₀ ≠ 0 := by
    change dslope (fun lam : ℂ ↦ Complex.log (lam / ξ₀)) ξ₀ ξ₀ ≠ 0
    rw [dslope_same, hlog_deriv.deriv]
    exact one_div_ne_zero hξne
  let G : ℂ → (lp (fun _ : ℕ ↦ X) ∞ ⧸ M) := fun lam ↦ (Q lam)⁻¹ • H lam
  have hGan : AnalyticAt ℂ G ξ₀ := (hQ_an.inv hQ_ξ₀).smul hH_an
  have hGeq : ∀ᶠ lam in 𝓝[≠] ξ₀, (lam - ξ₀) • resolventExt M q lam = G lam := by
    filter_upwards [hH_eq, self_mem_nhdsWithin] with lam hlam hne
    have hQval : Q lam = Complex.log (lam / ξ₀) / (lam - ξ₀) := by
      change dslope (fun w ↦ Complex.log (w / ξ₀)) ξ₀ lam = _
      rw [dslope_of_ne _ hne, slope_def_field, div_self hξne, Complex.log_one, sub_zero]
    rw [hlam]
    change _ = (Q lam)⁻¹ • H lam
    rw [hQval, inv_div]
  have hG0 : G ξ₀ = 0 := by
    have hlim1 : TendstoRay G ξ₀ (G ξ₀) :=
      tendstoRay_of_tendsto_nhdsNE hξne (hGan.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    rw [tendstoRay_iff] at hlim1 hray
    have hray_ext : Tendsto (fun s : ℝ ↦
        ((s / ‖ξ₀‖) • ξ₀ - ξ₀) • resolventExt M q ((s / ‖ξ₀‖) • ξ₀))
        (𝓝[>] ‖ξ₀‖) (𝓝 0) := by
      refine hray.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      have hs1 : 1 < s := by simpa [hξnorm] using hs
      have hsnorm : ‖(s / ‖ξ₀‖) • ξ₀‖ ≠ 1 := by
        rw [real_smul, norm_mul, Complex.norm_real, hξnorm, div_one, mul_one,
          Real.norm_of_nonneg (zero_le_one.trans hs1.le)]
        exact hs1.ne'
      rw [resolventExt_eq_of_norm_ne_one M q hsnorm]
    exact tendsto_nhds_unique hlim1
      (hray_ext.congr' ((tendsto_rayMap_nhdsNE_taub hξne).eventually hGeq))
  let F : ℂ → (lp (fun _ : ℕ ↦ X) ∞ ⧸ M) := dslope G ξ₀
  obtain ⟨r, hrpos, hrball⟩ := Metric.eventually_nhds_iff_ball.mp
    (Complex.analyticAt_iff_eventually_differentiableAt.mp (hGan.dslope ξ₀))
  obtain ⟨r', hr'pos, hr'eq⟩ :=
    Metric.eventually_nhds_iff_ball.mp (eventually_nhdsWithin_iff.mp hGeq)
  simp only [mem_orbitSpectrumQuot_iff, not_not, isRegularPoint_iff]
  refine ⟨Metric.ball ξ₀ (min r r'), Metric.isOpen_ball,
    Metric.mem_ball_self (lt_min hrpos hr'pos), F, ?_, ?_⟩
  · intro w hw
    exact (hrball w (Metric.ball_subset_ball (min_le_left _ _) hw)).differentiableWithinAt
  · intro w hw
    have hwne : w ≠ ξ₀ := fun h0 ↦ hw.2 (h0.symm ▸ hξ₀)
    have hwnorm : ‖w‖ ≠ 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hw.2
    have hG := hr'eq w (Metric.ball_subset_ball (min_le_right _ _) hw.1) hwne
    have hFval : F w = (w - ξ₀)⁻¹ • G w := by
      change dslope G ξ₀ w = _
      rw [dslope_of_ne _ hwne, slope_def_module, hG0, sub_zero]
    rw [hFval, ← hG, smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hwne), one_smul,
      resolventExt_eq_of_norm_ne_one M q hwnorm]

/-- First-order pole eigenvector property (cf. Taylor 1958, Theorem 5.8-A; Yosida 1977, Theorem 3,
cited in Theorem 2.8 of `arXiv:0811.0544v1`): if `ξ₀ ∈ σ_M(q)` is an isolated point of `σ_M(q)`,
then `ξ₀` is an eigenvalue of `\bar S` with a nonzero eigenvector `w₀ ∈ \mathcal{M}_q`. -/
theorem exists_eigenvector_of_isolated_orbitSpectrumQuot (q : lp (fun _ : ℕ ↦ X) ∞ ⧸ M)
    {ξ₀ : ℂ} (hξ₀ : ξ₀ ∈ orbitSpectrumQuot M q) (hiso : IsIsolatedPointInSpectrum M q ξ₀) :
    ∃ w₀ ∈ cyclicShiftSubspace M q, w₀ ≠ 0 ∧ shiftQuot M w₀ = ξ₀ • w₀ := by
  have hξ_sph : ξ₀ ∈ Metric.sphere (0 : ℂ) 1 := orbitSpectrumQuot_subset_sphere M q hξ₀
  have hξnorm : ‖ξ₀‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hξ_sph
  obtain ⟨G, hGan, hGeq⟩ := isolated_singularity_pole_order_le_one M q hξ_sph hiso
  let lam : ℕ → ℂ := outerRaySeqTaub ξ₀
  have hlam_norm : ∀ n : ℕ, 1 < ‖lam n‖ := norm_outerRaySeqTaub_gt_one hξnorm
  have hlam_tend : Tendsto lam atTop (𝓝 ξ₀) := tendsto_outerRaySeqTaub ξ₀
  have hlam_ne : Tendsto lam atTop (𝓝[≠] ξ₀) := tendsto_outerRaySeqTaub_nhdsNE hξnorm
  refine ⟨G ξ₀, ?_, ?_, ?_⟩
  · have hlim_G :
        Tendsto (fun n : ℕ ↦ (lam n - ξ₀) • resolventExt M q (lam n)) atTop (𝓝 (G ξ₀)) :=
      (hGan.continuousAt.tendsto.comp hlam_tend).congr'
        ((hlam_ne.eventually hGeq).mono fun _ h ↦ h.symm)
    refine (isClosed_cyclicShiftSubspace M q).mem_of_tendsto
      hlim_G (Eventually.of_forall fun n ↦ ?_)
    rw [resolventExt_eq_of_norm_ne_one M q (hlam_norm n).ne']
    exact (cyclicShiftSubspace M q).smul_mem _
      (resolvent_shiftQuot_mem_cyclicShiftSubspace M q (mem_cyclicShiftSubspace_self M q)
        (hlam_norm n).ne')
  · intro hG0
    let F : ℂ → (lp (fun _ : ℕ ↦ X) ∞ ⧸ M) := dslope G ξ₀
    obtain ⟨r, hrpos, hrball⟩ := Metric.eventually_nhds_iff_ball.mp
      (Complex.analyticAt_iff_eventually_differentiableAt.mp (hGan.dslope ξ₀))
    obtain ⟨r', hr'pos, hr'eq⟩ :=
      Metric.eventually_nhds_iff_ball.mp (eventually_nhdsWithin_iff.mp hGeq)
    have hnotMem : ξ₀ ∉ orbitSpectrumQuot M q := by
      simp only [mem_orbitSpectrumQuot_iff, not_not, isRegularPoint_iff]
      refine ⟨Metric.ball ξ₀ (min r r'), Metric.isOpen_ball,
        Metric.mem_ball_self (lt_min hrpos hr'pos), F, ?_, ?_⟩
      · intro w hw
        exact (hrball w (Metric.ball_subset_ball (min_le_left _ _) hw)).differentiableWithinAt
      · intro w hw
        have hwne : w ≠ ξ₀ := fun h0 ↦ hw.2 (h0.symm ▸ hξ_sph)
        have hwnorm : ‖w‖ ≠ 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hw.2
        have hG := hr'eq w (Metric.ball_subset_ball (min_le_right _ _) hw.1) hwne
        have hFval : F w = (w - ξ₀)⁻¹ • G w := by
          change dslope G ξ₀ w = _
          rw [dslope_of_ne _ hwne, slope_def_module, hG0, sub_zero]
        rw [hFval, ← hG, smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hwne), one_smul,
          resolventExt_eq_of_norm_ne_one M q hwnorm]
    exact hnotMem hξ₀
  · have hlim_G : Tendsto (fun n : ℕ ↦ (lam n - ξ₀) • resolvent (shiftQuot M) (lam n) q)
        atTop (𝓝 (G ξ₀)) := by
      refine (hGan.continuousAt.tendsto.comp hlam_tend).congr' ?_
      filter_upwards [hlam_ne.eventually hGeq] with n hn
      rw [Function.comp_apply, ← resolventExt_eq_of_norm_ne_one M q (hlam_norm n).ne', hn]
    have hlim_lhs : Tendsto (fun n : ℕ ↦
        lam n • ((lam n - ξ₀) • resolvent (shiftQuot M) (lam n) q) -
          shiftQuot M ((lam n - ξ₀) • resolvent (shiftQuot M) (lam n) q))
        atTop (𝓝 (ξ₀ • G ξ₀ - shiftQuot M (G ξ₀))) :=
      (hlam_tend.smul hlim_G).sub (((shiftQuot M).continuous.tendsto (G ξ₀)).comp hlim_G)
    have hlim_rhs : Tendsto (fun n : ℕ ↦ (lam n - ξ₀) • q) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ lam n - ξ₀) atTop (𝓝 (ξ₀ - ξ₀)) :=
        hlam_tend.sub tendsto_const_nhds
      rw [sub_self] at h1
      simpa using h1.smul_const q
    have hconst : ∀ n : ℕ,
        lam n • ((lam n - ξ₀) • resolvent (shiftQuot M) (lam n) q) -
          shiftQuot M ((lam n - ξ₀) • resolvent (shiftQuot M) (lam n) q) =
          (lam n - ξ₀) • q := by
      intro n
      have hz_res : lam n ∈ resolventSet ℂ (shiftQuot M) :=
        (mem_resolventSet_shiftQuot_of_one_lt M (hlam_norm n)).1
      rw [map_smul, ← smul_comm, ← smul_sub,
        sub_smul_resolvent_apply_taub (shiftQuot M) hz_res q]
    have heq : ξ₀ • G ξ₀ - shiftQuot M (G ξ₀) = 0 :=
      tendsto_nhds_unique hlim_lhs (hlim_rhs.congr fun n ↦ (hconst n).symm)
    exact (sub_eq_zero.mp heq).symm

omit M hM in
/-- Cantor–Baire isolated-point theorem: every nonempty closed countable subset of `ℂ` possesses
at least one isolated point. -/
theorem exists_isolated_point_of_isClosed_countable_nonempty {K : Set ℂ}
    (hclosed : IsClosed K) (hcount : K.Countable) (hne : K.Nonempty) :
    ∃ ξ₀ ∈ K, ∃ ρ : ℝ, 0 < ρ ∧ Metric.ball ξ₀ ρ ∩ K = {ξ₀} := by
  have : CompleteSpace K := hclosed.completeSpace_coe
  have : Countable K := hcount.to_subtype
  have : Nonempty K := hne.to_subtype
  have huniv : (⋃ x : K, ({x} : Set K)) = Set.univ := by
    ext x
    simp
  obtain ⟨x, hx⟩ := nonempty_interior_of_iUnion_of_closed (fun _ ↦ isClosed_singleton) huniv
  obtain ⟨y, hy⟩ := hx
  have hyx : y = x := interior_subset hy
  subst hyx
  have hnhds : ({y} : Set K) ∈ 𝓝 y := mem_interior_iff_mem_nhds.mp hy
  obtain ⟨ρ, hρpos, hρball⟩ := Metric.nhds_basis_ball.mem_iff.mp hnhds
  refine ⟨y.1, y.2, ρ, hρpos, ?_⟩
  ext z
  simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hzb, hzK⟩
    have hzsub : (⟨z, hzK⟩ : K) ∈ Metric.ball y ρ := by
      rw [Metric.mem_ball, Subtype.dist_eq]
      exact hzb
    exact congrArg Subtype.val (hρball hzsub)
  · rintro rfl
    exact ⟨Metric.mem_ball_self hρpos, y.2⟩

/-- **Theorem 2.8** of `arXiv:0811.0544v1` (generalized to `[ConditionH M]`):
if `σ_M(x)` is countable and `\lim_{λ ↓ ξ₀} (λ - ξ₀) R(λ, \bar S) \bar x = 0` for every
`ξ₀ ∈ σ_M(x)`, then `x ∈ M`. -/
theorem mem_of_countable_orbitSpectrum (x : lp (fun _ : ℕ ↦ X) ∞)
    (hcount : (orbitSpectrum M x).Countable)
    (hray : ∀ ξ₀ ∈ orbitSpectrum M x,
      TendstoRay (fun lam ↦ (lam - ξ₀) • resolvent (shiftQuot M) lam (Submodule.Quotient.mk x))
        ξ₀ 0) :
    x ∈ M := by
  rw [← orbitSpectrum_eq_empty_iff M x]
  by_contra hne_eq
  have hne : (orbitSpectrum M x).Nonempty := Set.nonempty_iff_ne_empty.mpr hne_eq
  obtain ⟨ξ₀, hξ₀, ρ, hρpos, hρiso⟩ := exists_isolated_point_of_isClosed_countable_nonempty
    (isClosed_orbitSpectrum M x) hcount hne
  have hρsub : (Metric.ball ξ₀ ρ \ {ξ₀}) ⊆ (orbitSpectrumQuot M (Submodule.Quotient.mk x))ᶜ := by
    intro z hz hzx
    have hzx' : z ∈ Metric.ball ξ₀ ρ ∩ orbitSpectrum M x :=
      ⟨hz.1, (mem_orbitSpectrum_iff M).mpr hzx⟩
    rw [hρiso, Set.mem_singleton_iff] at hzx'
    exact hz.2 hzx'
  have hnotMem : ξ₀ ∉ orbitSpectrumQuot M (Submodule.Quotient.mk x) :=
    removable_singularity_of_ball_nhds M (Submodule.Quotient.mk x)
      (orbitSpectrum_subset_sphere M x hξ₀) hρpos hρsub (hray ξ₀ hξ₀)
  exact hnotMem ((mem_orbitSpectrum_iff M).mp hξ₀)

/-- **Remark 2.9** of `arXiv:0811.0544v1`: alternative derivation of Theorem 2.1 from
Lemma 2.5, Lemma 2.2, and Theorem 2.8. -/
theorem shift_sub_self_mem_of_spectrum_inter_sphere_subset_one_via_tauberian {B : X →L[ℂ] X}
    (hspec : spectrum ℂ B ∩ Metric.sphere (0 : ℂ) 1 ⊆ {1})
    {x y : lp (fun _ : ℕ ↦ X) ∞} (hsol : IsDifferenceSol B x y) (hy : y ∈ M) :
    shiftOp X x - x ∈ M := by
  let q : lp (fun _ : ℕ ↦ X) ∞ ⧸ M := Submodule.Quotient.mk x
  let d : lp (fun _ : ℕ ↦ X) ∞ ⧸ M := shiftQuot M q - q
  have hd_mk : Submodule.Quotient.mk (p := M) (shiftOp X x - x) = d := by
    rw [Submodule.Quotient.mk_sub, ← shiftQuot_mk]
  have hy_shift : shiftOp X y - y ∈ M :=
    M.sub_mem ((hM.biInvariant_shift y).mp hy) hy
  have hq_spec : orbitSpectrumQuot M q ⊆ {1} := by
    intro z hz
    exact hspec (orbitSpectrum_subset_spectrum_inter_sphere M B hsol hy
      ((mem_orbitSpectrum_iff M).mpr hz))
  have hd_spec : orbitSpectrum M (shiftOp X x - x) ⊆ {1} :=
    (orbitSpectrum_subset_spectrum_inter_sphere M B
      (isDifferenceSol_shift_sub_self B x y hsol) hy_shift).trans hspec
  refine mem_of_countable_orbitSpectrum M (shiftOp X x - x)
    ((Set.countable_singleton 1).mono hd_spec) ?_
  intro ξ₀ hξ₀
  have hξ1 : ξ₀ = 1 := hd_spec hξ₀
  subst hξ1
  rw [hd_mk]
  exact tendstoRay_sub_one_smul_resolvent_shift_sub_self M q hq_spec

/-- **Theorem 2.10** of `arXiv:0811.0544v1` (generalized to `[ConditionH M]`):
if `σ(B) ∩ Γ` is countable, `x` is a bounded solution of `x (n + 1) = B (x n) + y n` with `y ∈ M`,
and `\lim_{λ ↓ ξ₀} (λ - ξ₀) R(λ, \bar S) \bar x = 0` for every `ξ₀ ∈ σ(B) ∩ Γ`, then `x ∈ M`. -/
theorem mem_of_countable_spectrum_inter_sphere {B : X →L[ℂ] X}
    (hcount : (spectrum ℂ B ∩ Metric.sphere (0 : ℂ) 1).Countable)
    {x y : lp (fun _ : ℕ ↦ X) ∞} (hsol : IsDifferenceSol B x y) (hy : y ∈ M)
    (hray : ∀ ξ₀ ∈ spectrum ℂ B ∩ Metric.sphere (0 : ℂ) 1,
      TendstoRay (fun lam ↦ (lam - ξ₀) • resolvent (shiftQuot M) lam (Submodule.Quotient.mk x))
        ξ₀ 0) :
    x ∈ M := by
  have hsub := orbitSpectrum_subset_spectrum_inter_sphere M B hsol hy
  exact mem_of_countable_orbitSpectrum M x (hcount.mono hsub) fun ξ₀ hξ₀ ↦ hray ξ₀ (hsub hξ₀)

end TauberianTheoremAndMain2

section C0SpecializationsSection22

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

/-- **Theorem 2.8** of `arXiv:0811.0544v1` for `M = c₀(X)`: if
`σ_{c₀(X)}(x)` is countable and `\lim_{λ ↓ ξ₀} (λ - ξ₀) R(λ, \bar S) \bar x = 0` for every
`ξ₀ ∈ σ_{c₀(X)}(x)`, then `lim_{n → ∞} x n = 0`. -/
theorem tendsto_atTop_nhds_zero_of_countable_orbitSpectrum (x : lp (fun _ : ℕ ↦ X) ∞)
    (hcount : (orbitSpectrum (c0Submodule X) x).Countable)
    (hray : ∀ ξ₀ ∈ orbitSpectrum (c0Submodule X) x,
      TendstoRay (fun lam ↦ (lam - ξ₀) •
        resolvent (shiftQuot (c0Submodule X)) lam (Submodule.Quotient.mk x)) ξ₀ 0) :
    Tendsto (fun n : ℕ ↦ x n) atTop (𝓝 0) :=
  mem_c0Submodule_iff.mp (mem_of_countable_orbitSpectrum (c0Submodule X) x hcount hray)

/-- **Theorem 2.10** of `arXiv:0811.0544v1` for `M = c₀(X)`: if
`σ(B) ∩ Γ` is countable, `x` is a bounded solution of `x (n + 1) = B (x n) + y n` with
`y ∈ c₀(X)`, and `\lim_{λ ↓ ξ₀} (λ - ξ₀) R(λ, \bar S) \bar x = 0` for every `ξ₀ ∈ σ(B) ∩ Γ`,
then `lim_{n → ∞} x n = 0`. -/
theorem tendsto_atTop_nhds_zero_of_countable_spectrum_inter_sphere {B : X →L[ℂ] X}
    (hcount : (spectrum ℂ B ∩ Metric.sphere (0 : ℂ) 1).Countable)
    {x y : lp (fun _ : ℕ ↦ X) ∞} (hsol : IsDifferenceSol B x y) (hy : y ∈ c0Submodule X)
    (hray : ∀ ξ₀ ∈ spectrum ℂ B ∩ Metric.sphere (0 : ℂ) 1,
      TendstoRay (fun lam ↦ (lam - ξ₀) •
        resolvent (shiftQuot (c0Submodule X)) lam (Submodule.Quotient.mk x)) ξ₀ 0) :
    Tendsto (fun n : ℕ ↦ x n) atTop (𝓝 0) :=
  mem_c0Submodule_iff.mp
    (mem_of_countable_spectrum_inter_sphere (c0Submodule X) hcount hsol hy hray)

end C0SpecializationsSection22

end Papers.arxiv_0811_0544
