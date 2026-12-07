module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nguyen Van Minh, "Asymptotic Behavior of
   Individual Orbits of Discrete Systems", arXiv:0811.0544 (v4),
   https://arxiv.org/abs/0811.0544. Original paper copyright (c) 2008 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_0811_0544.IsolatedSingularity
public import Papers.arxiv_0811_0544.QuotientShift

import Mathlib.Analysis.Complex.Liouville

/-!
# Katznelson–Tzafriri Theorem for Individual Orbits

Section 2.1 (Lemma 2.5 and Theorem 2.1) of Nguyen Van Minh, *Asymptotic Behavior of
Individual Orbits of Discrete Systems* (`arXiv:0811.0544v4`), generalized over any admissible
submodule `M` satisfying `ConditionH M` and specialized to `M = c0Submodule X`.

## Main declarations

* `Papers.arxiv_0811_0544.resolvent_shiftQuot_eq_resolvent_liftQuot`: resolvent identification
  `R(λ, \bar S) \bar x = \bar{R(λ, B)} \bar x` for `|λ| ≠ 1` and `λ ∈ ρ(B)` when
  `x (n + 1) = B (x n) + y n` with `y ∈ M`.
* `Papers.arxiv_0811_0544.orbitSpectrum_subset_spectrum_inter_sphere`,
  `Papers.arxiv_0811_0544.orbitSpectrum_c0_subset_spectrum_inter_sphere`: **Lemma 2.5**, proving
  `σ_M(x) ⊆ σ(B) ∩ Γ`.
* `Papers.arxiv_0811_0544.eq_zero_of_differentiable_eq_sub_one_smul_resolvent`: Liouville entire
  vanishing criterion for `(z - 1) • R(z, \bar S) q`.
* `Papers.arxiv_0811_0544.tendstoRay_sub_one_smul_resolvent_shift_sub_self`: radial vanishing
  `\lim_{λ ↓ 1} (λ - 1) R(λ, \bar S)(\bar S \bar x - \bar x) = 0` when `σ_M(\bar x) ⊆ {1}`.
* `Papers.arxiv_0811_0544.shift_sub_self_mem_of_spectrum_inter_sphere_subset_one`,
  `Papers.arxiv_0811_0544.tendsto_sub_atTop_nhds_zero_of_spectrum_inter_sphere_subset_one`:
  **Theorem 2.1**, the Katznelson–Tzafriri theorem for individual orbits.

## Source correspondence

Corresponds to `main.tex`:
- Section 2.1 (Lemma 2.5 and Theorem 2.1, lines 131–345).
-/

public section

noncomputable section

open Filter Metric Set Topology Complex
open scoped ENNReal Topology Real

namespace Papers.arxiv_0811_0544

open scoped Papers.arxiv_0811_0544

section ResolventHelpers

private lemma mul_resolvent_self {A : Type*} [Ring A] [Algebra ℂ A] {a : A} {z : ℂ}
    (hz : z ∈ resolventSet ℂ a) :
    (algebraMap ℂ A z - a) * resolvent a z = 1 := by
  calc
    (algebraMap ℂ A z - a) * resolvent a z = (hz.unit : A) * ↑hz.unit⁻¹ := by
      rw [hz.unit_spec, spectrum.resolvent_eq hz]
    _ = 1 := Units.mul_inv hz.unit

private lemma resolvent_mul_self {A : Type*} [Ring A] [Algebra ℂ A] {a : A} {z : ℂ}
    (hz : z ∈ resolventSet ℂ a) :
    resolvent a z * (algebraMap ℂ A z - a) = 1 := by
  calc
    resolvent a z * (algebraMap ℂ A z - a) = ↑hz.unit⁻¹ * (hz.unit : A) := by
      rw [hz.unit_spec, spectrum.resolvent_eq hz]
    _ = 1 := Units.inv_mul hz.unit

private lemma sub_smul_resolvent_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (T : E →L[ℂ] E) {z : ℂ} (hz : z ∈ resolventSet ℂ T) (v : E) :
    z • resolvent T z v - T (resolvent T z v) = v := by
  have h := DFunLike.congr_fun (mul_resolvent_self hz) v
  simpa [sub_apply, Algebra.algebraMap_eq_smul_one] using h

private lemma resolvent_sub_smul_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (T : E →L[ℂ] E) {z : ℂ} (hz : z ∈ resolventSet ℂ T) (v : E) :
    resolvent T z (z • v - T v) = v := by
  have h := DFunLike.congr_fun (resolvent_mul_self hz) v
  simpa [sub_apply, Algebra.algebraMap_eq_smul_one] using h

private lemma mem_resolventSet_shiftQuot_of_norm_ne_one {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [CompleteSpace X] (M : Submodule ℂ (lp (fun _ : ℕ ↦ X) ∞))
    [ConditionH M] {z : ℂ} (hz : ‖z‖ ≠ 1) :
    z ∈ resolventSet ℂ (shiftQuot M) := by
  rcases lt_or_gt_of_ne hz with hlt | hgt
  · exact (mem_resolventSet_shiftQuot_of_lt_one M hlt).1
  · exact (mem_resolventSet_shiftQuot_of_one_lt M hgt).1

private lemma tendsto_rayMap_nhdsNE_local {z : ℂ} (hz : z ≠ 0) :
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

end ResolventHelpers

section Lemma1AndTheorem1

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
variable (M : Submodule ℂ (lp (fun _ : ℕ ↦ X) ∞)) [hM : ConditionH M]

omit [CompleteSpace X] in
private lemma shiftQuot_mk_eq_liftQuot_mk {B : X →L[ℂ] X} {x y : lp (fun _ : ℕ ↦ X) ∞}
    (hsol : IsDifferenceSol B x y) (hy : y ∈ M) :
    shiftQuot M (Submodule.Quotient.mk x) = liftQuot M B (Submodule.Quotient.mk x) := by
  rw [shiftQuot_mk, shiftOp_eq_mapSeqCLM_add_of_isDifferenceSol B hsol, Submodule.Quotient.mk_add,
    (Submodule.Quotient.mk_eq_zero M).mpr hy, add_zero, liftQuot_mk]

private lemma resolvent_shiftQuot_comm_liftQuot (B : X →L[ℂ] X) {z : ℂ} (hz : ‖z‖ ≠ 1) :
    resolvent (shiftQuot M) z * liftQuot M B = liftQuot M B * resolvent (shiftQuot M) z := by
  have hz_res : z ∈ resolventSet ℂ (shiftQuot M) := mem_resolventSet_shiftQuot_of_norm_ne_one M hz
  have hcomm : liftQuot M B * (algebraMap ℂ ((lp (fun _ : ℕ ↦ X) ∞ ⧸ M) →L[ℂ]
      (lp (fun _ : ℕ ↦ X) ∞ ⧸ M)) z - shiftQuot M) =
      (algebraMap ℂ ((lp (fun _ : ℕ ↦ X) ∞ ⧸ M) →L[ℂ]
        (lp (fun _ : ℕ ↦ X) ∞ ⧸ M)) z - shiftQuot M) * liftQuot M B := by
    rw [mul_sub, sub_mul, Algebra.commutes]
    change liftQuot M B ∘L algebraMap ℂ _ z - (liftQuot M B ∘L shiftQuot M) =
      liftQuot M B ∘L algebraMap ℂ _ z - (shiftQuot M ∘L liftQuot M B)
    rw [shiftQuot_comp_liftQuot]
  calc
    resolvent (shiftQuot M) z * liftQuot M B
      = resolvent (shiftQuot M) z * (liftQuot M B *
          ((algebraMap ℂ _ z - shiftQuot M) * resolvent (shiftQuot M) z)) := by
          rw [mul_resolvent_self hz_res, mul_one]
    _ = resolvent (shiftQuot M) z * ((liftQuot M B * (algebraMap ℂ _ z - shiftQuot M)) *
          resolvent (shiftQuot M) z) := by rw [mul_assoc]
    _ = (resolvent (shiftQuot M) z * (algebraMap ℂ _ z - shiftQuot M)) *
          (liftQuot M B * resolvent (shiftQuot M) z) := by
          rw [hcomm, mul_assoc, mul_assoc]
    _ = liftQuot M B * resolvent (shiftQuot M) z := by
          rw [resolvent_mul_self hz_res, one_mul]

private lemma sub_smul_liftQuot_resolvent_shiftQuot {B : X →L[ℂ] X}
    {x y : lp (fun _ : ℕ ↦ X) ∞} (hsol : IsDifferenceSol B x y) (hy : y ∈ M)
    {z : ℂ} (hz : ‖z‖ ≠ 1) :
    z • resolvent (shiftQuot M) z (Submodule.Quotient.mk x) -
      liftQuot M B (resolvent (shiftQuot M) z (Submodule.Quotient.mk x)) =
      Submodule.Quotient.mk x := by
  have hz_res : z ∈ resolventSet ℂ (shiftQuot M) := mem_resolventSet_shiftQuot_of_norm_ne_one M hz
  have hshift_comm : shiftQuot M * resolvent (shiftQuot M) z =
      resolvent (shiftQuot M) z * shiftQuot M := by
    have h1 := mul_resolvent_self hz_res
    have h2 := resolvent_mul_self hz_res
    rw [sub_mul, Algebra.commutes] at h1
    rw [mul_sub] at h2
    exact sub_right_inj.mp (h1.trans h2.symm)
  have h1 : liftQuot M B (resolvent (shiftQuot M) z (Submodule.Quotient.mk x)) =
      shiftQuot M (resolvent (shiftQuot M) z (Submodule.Quotient.mk x)) := by
    calc
      liftQuot M B (resolvent (shiftQuot M) z (Submodule.Quotient.mk x))
        = (liftQuot M B * resolvent (shiftQuot M) z) (Submodule.Quotient.mk x) := rfl
      _ = (resolvent (shiftQuot M) z * liftQuot M B) (Submodule.Quotient.mk x) := by
            rw [resolvent_shiftQuot_comm_liftQuot M B hz]
      _ = resolvent (shiftQuot M) z (liftQuot M B (Submodule.Quotient.mk x)) := rfl
      _ = resolvent (shiftQuot M) z (shiftQuot M (Submodule.Quotient.mk x)) := by
            rw [shiftQuot_mk_eq_liftQuot_mk M hsol hy]
      _ = (resolvent (shiftQuot M) z * shiftQuot M) (Submodule.Quotient.mk x) := rfl
      _ = (shiftQuot M * resolvent (shiftQuot M) z) (Submodule.Quotient.mk x) := by
            rw [hshift_comm]
      _ = shiftQuot M (resolvent (shiftQuot M) z (Submodule.Quotient.mk x)) := rfl
  rw [h1]
  exact sub_smul_resolvent_apply (shiftQuot M) hz_res (Submodule.Quotient.mk x)

/-- For a bounded solution `x` of `x (n + 1) = B (x n) + y n` with `y ∈ M`, the quotient shift
resolvent agrees with the lifted operator resolvent: `R(λ, \bar S) \bar x = \bar{R(λ, B)} \bar x`
whenever `|λ| ≠ 1` and `λ ∈ ρ(B)`. -/
theorem resolvent_shiftQuot_eq_resolvent_liftQuot {B : X →L[ℂ] X}
    {x y : lp (fun _ : ℕ ↦ X) ∞} (hsol : IsDifferenceSol B x y) (hy : y ∈ M)
    {z : ℂ} (hz_norm : ‖z‖ ≠ 1) (hzB : z ∈ resolventSet ℂ B) :
    resolvent (shiftQuot M) z (Submodule.Quotient.mk x) =
      liftQuot M (resolvent B z) (Submodule.Quotient.mk x) := by
  have hzB' : z ∈ resolventSet ℂ (liftQuot M B) :=
    resolventSet_subset_resolventSet_liftQuot M B hzB
  have hId := sub_smul_liftQuot_resolvent_shiftQuot M hsol hy hz_norm
  rw [← resolvent_sub_smul_apply (liftQuot M B) hzB'
      (resolvent (shiftQuot M) z (Submodule.Quotient.mk x)), hId,
    resolvent_liftQuot_eq_liftQuot_resolvent M B hzB]

/-- **Lemma 2.5** of `arXiv:0811.0544v4` (generalized to `[ConditionH M]`):
if `x` is a bounded solution of `x (n + 1) = B (x n) + y n` with `y ∈ M`, then
`σ_M(x) ⊆ σ(B) ∩ Γ`. -/
theorem orbitSpectrum_subset_spectrum_inter_sphere (B : X →L[ℂ] X)
    {x y : lp (fun _ : ℕ ↦ X) ∞} (hsol : IsDifferenceSol B x y) (hy : y ∈ M) :
    orbitSpectrum M x ⊆ spectrum ℂ B ∩ Metric.sphere (0 : ℂ) 1 := by
  intro ξ₁ hξ₁
  refine ⟨?_, orbitSpectrum_subset_sphere M x hξ₁⟩
  by_contra hnotB
  have hresB : ξ₁ ∈ resolventSet ℂ B := not_not.mp hnotB
  have hresB' : ξ₁ ∈ resolventSet ℂ (liftQuot M B) :=
    resolventSet_subset_resolventSet_liftQuot M B hresB
  have hUopen : IsOpen (resolventSet ℂ (liftQuot M B)) :=
    spectrum.isOpen_resolventSet (liftQuot M B)
  have hFdiff : DifferentiableOn ℂ
      (fun z : ℂ ↦ resolvent (liftQuot M B) z (Submodule.Quotient.mk (p := M) x))
      (resolventSet ℂ (liftQuot M B)) :=
    (Complex.analyticOnNhd_iff_differentiableOn hUopen).mp
      (analyticOnNhd_resolvent_apply (liftQuot M B) (Submodule.Quotient.mk x))
  rw [mem_orbitSpectrum_iff, mem_orbitSpectrumQuot_iff] at hξ₁
  apply hξ₁
  rw [isRegularPoint_iff]
  refine ⟨resolventSet ℂ (liftQuot M B), hUopen, hresB',
    fun z : ℂ ↦ resolvent (liftQuot M B) z (Submodule.Quotient.mk x), hFdiff, ?_⟩
  intro z hz
  have hznorm : ‖z‖ ≠ 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hz.2
  have hId := sub_smul_liftQuot_resolvent_shiftQuot M hsol hy hznorm
  rw [← resolvent_sub_smul_apply (liftQuot M B) hz.1
      (resolvent (shiftQuot M) z (Submodule.Quotient.mk x)), hId]

/-- Liouville entire vanishing lemma: if `H : ℂ → ℓ^∞(ℕ, X) ⧸ M` is entire with `H 1 = 0` and
agrees with `(z - 1) • R(z, \bar S) q` for `|z| ≠ 1`, then `q = 0`. -/
theorem eq_zero_of_differentiable_eq_sub_one_smul_resolvent
    (q : lp (fun _ : ℕ ↦ X) ∞ ⧸ M) {H : ℂ → lp (fun _ : ℕ ↦ X) ∞ ⧸ M}
    (hH_diff : Differentiable ℂ H) (hH_one : H 1 = 0)
    (hH_eq : ∀ z : ℂ, ‖z‖ ≠ 1 → H z = (z - 1) • resolvent (shiftQuot M) z q) :
    q = 0 := by
  have hfar : ∀ z : ℂ, 2 ≤ ‖z‖ → ‖H z‖ ≤ 3 * ‖q‖ := by
    intro z hz2
    have hzne1 : ‖z‖ ≠ 1 := by linarith
    rw [hH_eq z hzne1, norm_smul]
    have hsub1 : ‖z - 1‖ ≤ ‖z‖ + 1 := by simpa using norm_sub_le z (1 : ℂ)
    have hres := norm_resolvent_shiftQuot_apply_le M hzne1 q
    rw [abs_of_nonneg (by linarith : 0 ≤ ‖z‖ - 1)] at hres
    have hratio : (‖z‖ + 1) * (‖z‖ - 1)⁻¹ ≤ 3 := by
      rw [← div_eq_mul_inv, div_le_iff₀ (by linarith : 0 < ‖z‖ - 1)]
      linarith
    calc
      ‖z - 1‖ * ‖resolvent (shiftQuot M) z q‖
        ≤ (‖z‖ + 1) * ((‖z‖ - 1)⁻¹ * ‖q‖) :=
          mul_le_mul hsub1 hres (norm_nonneg _) (by positivity)
      _ = ((‖z‖ + 1) * (‖z‖ - 1)⁻¹) * ‖q‖ := by ring
      _ ≤ 3 * ‖q‖ := mul_le_mul_of_nonneg_right hratio (norm_nonneg q)
  obtain ⟨C₀, hC₀⟩ := (isCompact_closedBall (0 : ℂ) 2).exists_bound_of_continuousOn
    hH_diff.continuous.continuousOn
  have hbdd : Bornology.IsBounded (Set.range H) := by
    rw [isBounded_iff_forall_norm_le]
    refine ⟨max (3 * ‖q‖) C₀, ?_⟩
    rintro _ ⟨z, rfl⟩
    by_cases hz2 : ‖z‖ ≤ 2
    · exact (hC₀ z (by simpa [Metric.mem_closedBall, dist_zero_right] using hz2)).trans
        (le_max_right _ _)
    · exact (hfar z (le_of_not_ge hz2)).trans (le_max_left _ _)
  have h21 : H 2 = H 1 := hH_diff.apply_eq_apply_of_bounded hbdd 2 1
  rw [hH_one, hH_eq (2 : ℂ) (by norm_num)] at h21
  have hres20 : resolvent (shiftQuot M) (2 : ℂ) q = 0 := by
    simpa [show (2 : ℂ) - 1 = 1 by norm_num] using h21
  have h2_res : (2 : ℂ) ∈ resolventSet ℂ (shiftQuot M) :=
    (mem_resolventSet_shiftQuot_of_one_lt M (by norm_num : (1 : ℝ) < ‖(2 : ℂ)‖)).1
  have hq := sub_smul_resolvent_apply (shiftQuot M) h2_res q
  rw [hres20, smul_zero, map_zero, sub_self] at hq
  exact hq.symm

private lemma sub_one_smul_resolvent_shift_sub_self (q : lp (fun _ : ℕ ↦ X) ∞ ⧸ M)
    {z : ℂ} (hz : ‖z‖ ≠ 1) :
    (z - 1) • resolvent (shiftQuot M) z (shiftQuot M q - q) =
      (z - 1) ^ 2 • resolvent (shiftQuot M) z q - (z - 1) • q := by
  have hz_res : z ∈ resolventSet ℂ (shiftQuot M) := mem_resolventSet_shiftQuot_of_norm_ne_one M hz
  have h1 := resolvent_sub_smul_apply (shiftQuot M) hz_res q
  rw [map_sub, map_smul] at h1
  have h2 : z • resolvent (shiftQuot M) z q = q + resolvent (shiftQuot M) z (shiftQuot M q) :=
    sub_eq_iff_eq_add.mp h1
  have hshift : resolvent (shiftQuot M) z (shiftQuot M q) = z • resolvent (shiftQuot M) z q - q :=
    eq_sub_of_add_eq (by rw [add_comm]; exact h2.symm)
  rw [map_sub, hshift]
  module

/-- Radial vanishing `\lim_{λ ↓ 1} (λ - 1) R(λ, \bar S)(\bar S q - q) = 0` whenever
`σ_M(q) ⊆ {1}` (used in both Theorem 2.1 and Remark 2.9). -/
theorem tendstoRay_sub_one_smul_resolvent_shift_sub_self (q : lp (fun _ : ℕ ↦ X) ∞ ⧸ M)
    (hq_spec : orbitSpectrumQuot M q ⊆ {1}) :
    TendstoRay (fun z ↦ (z - 1) • resolvent (shiftQuot M) z (shiftQuot M q - q)) 1 0 := by
  have h1_sph : (1 : ℂ) ∈ Metric.sphere (0 : ℂ) 1 := by simp
  obtain ⟨G, hGan, hGeq⟩ := isolated_singularity_pole_order_le_one M q h1_sph
    (isIsolatedPointInSpectrum_of_singleton_mem M hq_spec)
  rw [tendstoRay_iff]
  have hofReal : Tendsto (fun s : ℝ ↦ (s : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝 ((1 : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  rw [Complex.ofReal_one] at hofReal
  have hsub1 : Tendsto (fun s : ℝ ↦ (s : ℂ) - 1) (𝓝[>] (1 : ℝ)) (𝓝 ((1 : ℂ) - 1)) :=
    hofReal.sub tendsto_const_nhds
  rw [sub_self] at hsub1
  have hG_lim : Tendsto (fun s : ℝ ↦ G (s : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝 (G 1)) :=
    hGan.continuousAt.tendsto.comp hofReal
  have hlim_G : Tendsto (fun s : ℝ ↦ (((s / ‖(1 : ℂ)‖) • (1 : ℂ)) - 1) •
      G ((s / ‖(1 : ℂ)‖) • (1 : ℂ))) (𝓝[>] ‖(1 : ℂ)‖) (𝓝 0) := by
    simpa [real_smul] using hsub1.smul hG_lim
  have hlim_q : Tendsto (fun s : ℝ ↦ (((s / ‖(1 : ℂ)‖) • (1 : ℂ)) - 1) • q)
      (𝓝[>] ‖(1 : ℂ)‖) (𝓝 0) := by
    simpa [real_smul] using hsub1.smul_const q
  have hsub := hlim_G.sub hlim_q
  rw [sub_zero] at hsub
  refine hsub.congr' ?_
  have hray_G : ∀ᶠ s : ℝ in 𝓝[>] ‖(1 : ℂ)‖,
      (((s / ‖(1 : ℂ)‖) • (1 : ℂ)) - 1) • resolventExt M q ((s / ‖(1 : ℂ)‖) • (1 : ℂ)) =
        G ((s / ‖(1 : ℂ)‖) • (1 : ℂ)) :=
    (tendsto_rayMap_nhdsNE_local (one_ne_zero : (1 : ℂ) ≠ 0)).eventually hGeq
  filter_upwards [self_mem_nhdsWithin, hray_G] with s hs hGs
  have hs1 : 1 < s := by simpa using hs
  have hsnorm : ‖(s / ‖(1 : ℂ)‖) • (1 : ℂ)‖ ≠ 1 := by
    simpa [real_smul, abs_of_pos (zero_lt_one.trans hs1)] using hs1.ne'
  rw [sub_one_smul_resolvent_shift_sub_self M q hsnorm, sq, mul_smul,
    ← resolventExt_eq_of_norm_ne_one M q hsnorm, hGs]

/-- **Theorem 2.1** of `arXiv:0811.0544v4` (generalized to `[ConditionH M]`):
if `σ(B) ∩ Γ ⊆ {1}` and `x` is a bounded solution of `x (n + 1) = B (x n) + y n` with `y ∈ M`,
then `S x - x ∈ M`. -/
theorem shift_sub_self_mem_of_spectrum_inter_sphere_subset_one {B : X →L[ℂ] X}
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
  have hd_spec : orbitSpectrumQuot M d ⊆ {1} := by
    rw [← hd_mk]
    intro z hz
    exact hspec (orbitSpectrum_subset_spectrum_inter_sphere M B
      (isDifferenceSol_shift_sub_self B x y hsol) hy_shift ((mem_orbitSpectrum_iff M).mpr hz))
  have h1_notMem : (1 : ℂ) ∉ orbitSpectrumQuot M d :=
    removable_singularity_of_tendstoRay M d (by simp)
      (isIsolatedPointInSpectrum_of_singleton_mem M hd_spec)
      (tendstoRay_sub_one_smul_resolvent_shift_sub_self M q hq_spec)
  have hd_empty : orbitSpectrumQuot M d = ∅ :=
    Set.subset_empty_iff.mp fun z hz ↦ h1_notMem (hd_spec hz ▸ hz)
  have hd_diff : Differentiable ℂ (resolventExt M d) := by
    rw [← differentiableOn_univ, ← Set.compl_empty, ← hd_empty]
    exact differentiableOn_resolventExt M d
  have hd0 : d = 0 := eq_zero_of_differentiable_eq_sub_one_smul_resolvent M d
    (H := fun z ↦ (z - 1) • resolventExt M d z)
    ((differentiable_id.sub (differentiable_const 1)).smul hd_diff)
    (by simp)
    (fun z hz ↦ by rw [resolventExt_eq_of_norm_ne_one M d hz])
  rw [← Submodule.Quotient.mk_eq_zero M, hd_mk, hd0]

end Lemma1AndTheorem1

section C0SpecializationsSection21

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

/-- **Lemma 2.5** of `arXiv:0811.0544v4` for `M = c₀(X)`: if `x` is a bounded
solution of `x (n + 1) = B (x n) + y n` with `y ∈ c₀(X)`, then `σ_{c₀(X)}(x) ⊆ σ(B) ∩ Γ`. -/
theorem orbitSpectrum_c0_subset_spectrum_inter_sphere (B : X →L[ℂ] X)
    {x y : lp (fun _ : ℕ ↦ X) ∞} (hsol : IsDifferenceSol B x y) (hy : y ∈ c0Submodule X) :
    orbitSpectrum (c0Submodule X) x ⊆ spectrum ℂ B ∩ Metric.sphere (0 : ℂ) 1 :=
  orbitSpectrum_subset_spectrum_inter_sphere (c0Submodule X) B hsol hy

/-- **Theorem 2.1** of `arXiv:0811.0544v4` for `M = c₀(X)`: if
`σ(B) ∩ Γ ⊆ {1}` and `x` is a bounded solution of `x (n + 1) = B (x n) + y n` with
`y ∈ c₀(X)`, then `lim_{n → ∞} (x (n + 1) - x n) = 0`. -/
theorem tendsto_sub_atTop_nhds_zero_of_spectrum_inter_sphere_subset_one {B : X →L[ℂ] X}
    (hspec : spectrum ℂ B ∩ Metric.sphere (0 : ℂ) 1 ⊆ {1})
    {x y : lp (fun _ : ℕ ↦ X) ∞} (hsol : IsDifferenceSol B x y) (hy : y ∈ c0Submodule X) :
    Tendsto (fun n : ℕ ↦ x (n + 1) - x n) atTop (𝓝 0) := by
  have hmem := shift_sub_self_mem_of_spectrum_inter_sphere_subset_one (c0Submodule X) hspec hsol hy
  rw [mem_c0Submodule_iff] at hmem
  simpa [lp.coeFn_sub, shiftOp_apply] using hmem

end C0SpecializationsSection21

end Papers.arxiv_0811_0544
