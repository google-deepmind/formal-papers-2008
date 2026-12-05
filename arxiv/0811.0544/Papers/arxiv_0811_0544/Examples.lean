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

public import Papers.arxiv_0811_0544.AlmostPeriodicSequences
public import Papers.arxiv_0811_0544.Discussion
public import Papers.arxiv_0811_0544.IndividualOrbits
public import Papers.arxiv_0811_0544.QuotientShift

/-!
# Non-Vacuity and Sharpness Witnesses for Individual Orbit Asymptotics

Concrete instantiations and counterexamples on complex Banach spaces (`ℂ` and `ℂ × ℂ`)
demonstrating:
1. Strict inclusion `c₀(ℂ) < AAP(ℕ, ℂ)` between the two primary `ConditionH` submodules;
2. Joint satisfiability of Theorem 2.1
   (`tendsto_sub_atTop_nhds_zero_of_spectrum_inter_sphere_subset_one`) for a non-power-bounded
   Jordan block operator `B (u, v) = (u + v, v)` on `ℂ × ℂ` (`σ(B) = {1}`);
3. Sharpness of the spectral hypothesis `σ(B) ∩ Γ ⊆ {1}` via the reflection operator `B z = -z`
   and alternating orbit `x n = (-1 : ℂ) ^ n`;
4. Genuine `AAP(ℕ, ℂ) \ c₀(ℂ)` behavior in Theorem 3.5 for `x (n + 1) = x n + (-1)^n`.

## Main declarations

* `Papers.arxiv_0811_0544.altSeqNat_one_notMem_c0Submodule`: `((-1)^n)_{n ∈ ℕ} ∉ c₀(ℂ)`.
* `Papers.arxiv_0811_0544.c0Submodule_lt_aapSubmodule_complex`: strict inclusion
  `c0Submodule ℂ < aapSubmodule ℂ`.
* `Papers.arxiv_0811_0544.jordanBlockOp`: non-power-bounded upper-triangular operator
  `(u, v) ↦ (u + v, v)` on `ℂ × ℂ` with `σ(jordanBlockOp) ⊆ {1}`.
* `Papers.arxiv_0811_0544.not_isPowerBounded_jordanBlockOp`: proof that `jordanBlockOp` is not
  power-bounded (`‖jordanBlockOp ^ n‖ ≥ n`).
* `Papers.arxiv_0811_0544.sharpness_negId_not_tendsto_sub`: failure of `x (n + 1) - x n → 0`
  when `σ(B) ∩ Γ = {-1} ⊈ {1}`.
* `Papers.arxiv_0811_0544.aap_forced_orbit_witness`: bounded solution of
  `x (n + 1) = x n + (-1)^n` whose difference sequence lies in `AAP(ℕ, ℂ) \ c₀(ℂ)`.

## Source correspondence

Illustrative non-vacuity and sharpness witnesses for `main.tex`:
- Section 1 (line 80): `B` is not necessarily assumed to be power-bounded.
- Theorem 2.1: sharpness of `\sigma(B) \cap \Gamma \subset \{1\}`.
- Section 3 (Theorem 3.5, lines 604–634): `AAP(\N, \X)` strictly extends `c_0(\X)`.
-/

public section

noncomputable section

open Filter Metric Set Topology Complex
open scoped ENNReal Topology Real

namespace Papers.arxiv_0811_0544

open scoped Papers.arxiv_0811_0544

section NonVacuityAndSharpness

/-- The alternating unit sequence `n ↦ (-1 : ℂ) ^ n` does not belong to `c₀(ℂ)`. -/
theorem altSeqNat_one_notMem_c0Submodule :
    altSeqNat (1 : ℂ) ∉ c0Submodule ℂ := by
  rw [mem_c0Submodule_iff, Metric.tendsto_atTop]
  push Not
  refine ⟨1 / 2, by norm_num, fun N ↦ ⟨N, le_rfl, ?_⟩⟩
  simp [dist_zero_right]
  norm_num

/-- Strict inclusion `c₀(ℂ) < AAP(ℕ, ℂ)` of `ConditionH` submodules. -/
theorem c0Submodule_lt_aapSubmodule_complex :
    c0Submodule ℂ < aapSubmodule ℂ :=
  lt_of_le_of_ne (conditionH_aapSubmodule ℂ).c0_le fun h ↦
    altSeqNat_one_notMem_c0Submodule (h ▸ altSeqNat_mem_aapSubmodule (1 : ℂ))

/-- Non-power-bounded Jordan block operator `B (u, v) = (u + v, v)` on `ℂ × ℂ`. -/
def jordanBlockOp : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun p ↦ (p.1 + p.2, p.2)
      map_add' := fun p q ↦ by ext <;> simp; ring
      map_smul' := fun c p ↦ by ext <;> simp [mul_add] }
    2
    (fun p ↦ by
      rw [Prod.norm_def, Prod.norm_def, max_le_iff]
      refine ⟨?_, ?_⟩
      · calc
          ‖p.1 + p.2‖ ≤ ‖p.1‖ + ‖p.2‖ := norm_add_le _ _
          _ ≤ max ‖p.1‖ ‖p.2‖ + max ‖p.1‖ ‖p.2‖ :=
              add_le_add (le_max_left _ _) (le_max_right _ _)
          _ = 2 * max ‖p.1‖ ‖p.2‖ := by ring
      · exact (le_max_right ‖p.1‖ ‖p.2‖).trans
          (by linarith [norm_nonneg p.1, norm_nonneg p.2,
            (norm_nonneg p.1).trans (le_max_left ‖p.1‖ ‖p.2‖)]))

@[simp]
theorem jordanBlockOp_apply (p : ℂ × ℂ) :
    jordanBlockOp p = (p.1 + p.2, p.2) := by
  rw [jordanBlockOp, LinearMap.mkContinuous_apply]
  rfl

theorem jordanBlockOp_pow_apply (n : ℕ) (p : ℂ × ℂ) :
    (jordanBlockOp ^ n) p = (p.1 + (n : ℂ) * p.2, p.2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, ih,
      jordanBlockOp_apply]
    ext
    · simp only [Nat.cast_succ]
      ring
    · rfl

/-- `jordanBlockOp` is not power-bounded: `‖jordanBlockOp ^ n‖ ≥ n` for every `n : ℕ`. -/
theorem not_isPowerBounded_jordanBlockOp :
    ¬ IsPowerBounded jordanBlockOp := by
  intro hpb
  rw [isPowerBounded_iff] at hpb
  obtain ⟨C, hC⟩ := hpb
  obtain ⟨N, hN⟩ := exists_nat_gt (max C 0)
  have hNpos : 1 ≤ N :=
    Nat.succ_le_of_lt (Nat.cast_pos.mp (lt_of_le_of_lt (le_max_right C 0) hN))
  have h1 : ‖(jordanBlockOp ^ N) (0, 1)‖ ≤ ‖jordanBlockOp ^ N‖ * ‖((0 : ℂ), (1 : ℂ))‖ :=
    (jordanBlockOp ^ N).le_opNorm _
  have hnorm_pt : ‖(jordanBlockOp ^ N) (0, 1)‖ = (N : ℝ) := by
    rw [jordanBlockOp_pow_apply, Prod.norm_def]
    simpa using hNpos
  have hnorm_in : ‖((0 : ℂ), (1 : ℂ))‖ = 1 := by
    rw [Prod.norm_def]
    simp
  rw [hnorm_pt, hnorm_in, mul_one] at h1
  have hCN := hC N
  linarith [le_max_left C 0]

/-- The spectrum of `jordanBlockOp` is contained in `{1}`. -/
theorem spectrum_jordanBlockOp_subset_one :
    spectrum ℂ jordanBlockOp ⊆ {1} := by
  intro z hz
  rw [Set.mem_singleton_iff]
  by_contra hzne1
  apply hz
  have hsub : z - 1 ≠ 0 := sub_ne_zero.mpr hzne1
  let invOp : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) :=
    LinearMap.mkContinuous
      { toFun := fun p ↦ ((z - 1)⁻¹ * p.1 + (z - 1)⁻¹ ^ 2 * p.2, (z - 1)⁻¹ * p.2)
        map_add' := fun p q ↦ by ext <;> simp <;> ring
        map_smul' := fun c p ↦ by ext <;> simp <;> ring }
      (‖(z - 1)⁻¹‖ + ‖(z - 1)⁻¹‖ ^ 2)
      (fun p ↦ by
        rw [Prod.norm_def, Prod.norm_def, max_le_iff]
        have h1 : ‖p.1‖ ≤ max ‖p.1‖ ‖p.2‖ := le_max_left _ _
        have h2 : ‖p.2‖ ≤ max ‖p.1‖ ‖p.2‖ := le_max_right _ _
        refine ⟨?_, ?_⟩
        · calc
            ‖(z - 1)⁻¹ * p.1 + (z - 1)⁻¹ ^ 2 * p.2‖
              ≤ ‖(z - 1)⁻¹‖ * ‖p.1‖ + ‖(z - 1)⁻¹‖ ^ 2 * ‖p.2‖ :=
                  (norm_add_le _ _).trans (by simp [norm_pow])
            _ ≤ ‖(z - 1)⁻¹‖ * max ‖p.1‖ ‖p.2‖ + ‖(z - 1)⁻¹‖ ^ 2 * max ‖p.1‖ ‖p.2‖ := by
                  gcongr
            _ = (‖(z - 1)⁻¹‖ + ‖(z - 1)⁻¹‖ ^ 2) * max ‖p.1‖ ‖p.2‖ := by ring
        · calc
            ‖(z - 1)⁻¹ * p.2‖ = ‖(z - 1)⁻¹‖ * ‖p.2‖ := norm_mul _ _
            _ ≤ ‖(z - 1)⁻¹‖ * max ‖p.1‖ ‖p.2‖ := by gcongr
            _ ≤ (‖(z - 1)⁻¹‖ + ‖(z - 1)⁻¹‖ ^ 2) * max ‖p.1‖ ‖p.2‖ := by
                  nlinarith [sq_nonneg ‖(z - 1)⁻¹‖, norm_nonneg p.1, norm_nonneg p.2])
  have hinv_apply : ∀ p : ℂ × ℂ,
      invOp p = ((z - 1)⁻¹ * p.1 + (z - 1)⁻¹ ^ 2 * p.2, (z - 1)⁻¹ * p.2) := fun _ ↦ rfl
  have h1 : (algebraMap ℂ ((ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) z - jordanBlockOp) * invOp = 1 := by
    refine ContinuousLinearMap.ext fun p ↦ Prod.ext ?_ ?_
    · simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, sub_apply,
        Algebra.algebraMap_eq_smul_one, smul_apply, jordanBlockOp_apply, hinv_apply]
      change z * ((z - 1)⁻¹ * p.1 + (z - 1)⁻¹ ^ 2 * p.2) -
        (((z - 1)⁻¹ * p.1 + (z - 1)⁻¹ ^ 2 * p.2) + (z - 1)⁻¹ * p.2) = p.1
      field_simp [hsub]
      ring
    · simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, sub_apply,
        Algebra.algebraMap_eq_smul_one, smul_apply, jordanBlockOp_apply, hinv_apply]
      change z * ((z - 1)⁻¹ * p.2) - (z - 1)⁻¹ * p.2 = p.2
      field_simp [hsub]
  have h2 : invOp * (algebraMap ℂ ((ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) z - jordanBlockOp) = 1 := by
    refine ContinuousLinearMap.ext fun p ↦ Prod.ext ?_ ?_
    · simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, sub_apply,
        Algebra.algebraMap_eq_smul_one, smul_apply, jordanBlockOp_apply, hinv_apply]
      change (z - 1)⁻¹ * (z * p.1 - (p.1 + p.2)) + (z - 1)⁻¹ ^ 2 * (z * p.2 - p.2) = p.1
      field_simp [hsub]
      ring
    · simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, sub_apply,
        Algebra.algebraMap_eq_smul_one, smul_apply, jordanBlockOp_apply, hinv_apply]
      change (z - 1)⁻¹ * (z * p.2 - p.2) = p.2
      field_simp [hsub]
  exact spectrum.mem_resolventSet_of_left_right_inverse h1 h2

/-- Non-vacuity witness for Theorem 2.1: the bounded orbit `x n = (1, 0)` of the
non-power-bounded operator `jordanBlockOp` satisfies `lim_{n → ∞} (x (n + 1) - x n) = 0`. -/
theorem jordanBlockOp_bounded_orbit_tendsto_sub :
    let x : lp (fun _ : ℕ ↦ ℂ × ℂ) ∞ := constSeqNat ((1 : ℂ), (0 : ℂ))
    IsDifferenceSol jordanBlockOp x 0 ∧
      Tendsto (fun n : ℕ ↦ x (n + 1) - x n) atTop (𝓝 0) := by
  intro x
  have hsol : IsDifferenceSol jordanBlockOp x 0 := by
    rw [isDifferenceSol_iff]
    intro n
    simp [x, jordanBlockOp_apply]
  refine ⟨hsol, ?_⟩
  exact tendsto_sub_atTop_nhds_zero_of_spectrum_inter_sphere_subset_one
    (fun z hz ↦ spectrum_jordanBlockOp_subset_one hz.1) hsol (c0Submodule _).zero_mem

/-- Sharpness witness for Theorem 2.1: for `B = -I` (`σ(B) ∩ Γ = {-1} ⊈ {1}`), the bounded
solution `x n = (-1 : ℂ) ^ n` of `x (n + 1) = B (x n)` has `‖x (n + 1) - x n‖ = 2` for all `n`. -/
theorem sharpness_negId_not_tendsto_sub :
    let B : ℂ →L[ℂ] ℂ := -ContinuousLinearMap.id ℂ ℂ
    let x : lp (fun _ : ℕ ↦ ℂ) ∞ := altSeqNat (1 : ℂ)
    IsDifferenceSol B x 0 ∧ ¬ Tendsto (fun n : ℕ ↦ x (n + 1) - x n) atTop (𝓝 0) := by
  intro B x
  have hsol : IsDifferenceSol B x 0 := by
    rw [isDifferenceSol_iff]
    intro n
    simp [B, x, pow_succ]
  refine ⟨hsol, fun ht ↦ ?_⟩
  rw [Metric.tendsto_atTop] at ht
  obtain ⟨N, hN⟩ := ht 1 zero_lt_one
  have h := hN N le_rfl
  have hdiff : x (N + 1) - x N = (-2 : ℂ) * (-1 : ℂ) ^ N := by
    simp only [x, altSeqNat_apply, smul_eq_mul, mul_one, pow_succ]
    ring
  rw [dist_zero_right, hdiff, norm_mul, norm_pow] at h
  norm_num at h

/-- Non-vacuity witness for Theorem 3.5: for `B = I` and `y n = (-1 : ℂ) ^ n ∈ AAP(ℕ, ℂ)`,
the bounded solution `x n = (1 - (-1 : ℂ) ^ n) / 2` satisfies
`S x - x ∈ AAP(ℕ, ℂ) \ c₀(ℂ)`. -/
theorem aap_forced_orbit_witness :
    let B : ℂ →L[ℂ] ℂ := ContinuousLinearMap.id ℂ ℂ
    let y : lp (fun _ : ℕ ↦ ℂ) ∞ := altSeqNat (1 : ℂ)
    let x : lp (fun _ : ℕ ↦ ℂ) ∞ :=
      ⟨fun n : ℕ ↦ ((1 : ℂ) - (-1 : ℂ) ^ n) / 2, memℓp_infty ⟨1, by
        rintro _ ⟨n, rfl⟩
        calc
          ‖((1 : ℂ) - (-1 : ℂ) ^ n) / 2‖ ≤ (‖(1 : ℂ)‖ + ‖(-1 : ℂ) ^ n‖) / 2 := by
            rw [norm_div, Complex.norm_ofNat]
            gcongr
            exact norm_sub_le _ _
          _ = 1 := by simp [norm_pow]⟩⟩
    IsDifferenceSol B x y ∧
      shiftOp ℂ x - x ∈ aapSubmodule ℂ ∧
      shiftOp ℂ x - x ∉ c0Submodule ℂ := by
  intro B y x
  have hsol : IsDifferenceSol B x y := by
    rw [isDifferenceSol_iff]
    intro n
    dsimp [B, x, y]
    simp only [altSeqNat_apply, smul_eq_mul, mul_one]
    change ((1 : ℂ) - (-1 : ℂ) ^ (n + 1)) / 2 =
      ((1 : ℂ) - (-1 : ℂ) ^ n) / 2 + (-1 : ℂ) ^ n
    rw [pow_succ]
    ring
  have hmem : shiftOp ℂ x - x ∈ aapSubmodule ℂ :=
    shift_sub_self_mem_aapSubmodule_of_spectrum_inter_sphere_subset_one
      (fun z hz ↦ by
        have hsub : spectrum ℂ B ⊆ {1} := by
          intro w hw
          rw [Set.mem_singleton_iff]
          by_contra hw1
          apply hw
          have hwsub : w - 1 ≠ 0 := sub_ne_zero.mpr hw1
          let invW : ℂ →L[ℂ] ℂ := (w - 1)⁻¹ • ContinuousLinearMap.id ℂ ℂ
          have h1 : (algebraMap ℂ (ℂ →L[ℂ] ℂ) w - B) * invW = 1 :=
            ContinuousLinearMap.ext fun v ↦ by
              simp only [B, invW, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
                sub_apply, Algebra.algebraMap_eq_smul_one, smul_apply,
                ContinuousLinearMap.id_apply, smul_eq_mul]
              change w * ((w - 1)⁻¹ * v) - (w - 1)⁻¹ * v = v
              have halg : w * ((w - 1)⁻¹ * v) - (w - 1)⁻¹ * v = ((w - 1) * (w - 1)⁻¹) * v := by ring
              rw [halg, mul_inv_cancel₀ hwsub, one_mul]
          have h2 : invW * (algebraMap ℂ (ℂ →L[ℂ] ℂ) w - B) = 1 :=
            ContinuousLinearMap.ext fun v ↦ by
              simp only [B, invW, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
                sub_apply, Algebra.algebraMap_eq_smul_one, smul_apply,
                ContinuousLinearMap.id_apply, smul_eq_mul]
              change (w - 1)⁻¹ * (w * v - v) = v
              have halg : (w - 1)⁻¹ * (w * v - v) = ((w - 1)⁻¹ * (w - 1)) * v := by ring
              rw [halg, inv_mul_cancel₀ hwsub, one_mul]
          exact spectrum.mem_resolventSet_of_left_right_inverse h1 h2
        exact hsub hz.1)
      hsol
      (altSeqNat_mem_aapSubmodule (1 : ℂ))
  have hnot_c0 : shiftOp ℂ x - x ∉ c0Submodule ℂ := by
    have heq : shiftOp ℂ x - x = altSeqNat (1 : ℂ) := by
      ext n
      rw [lp.coeFn_sub, Pi.sub_apply, shiftOp_apply]
      dsimp [x]
      simp only [altSeqNat_apply, smul_eq_mul, mul_one]
      change ((1 : ℂ) - (-1 : ℂ) ^ (n + 1)) / 2 - ((1 : ℂ) - (-1 : ℂ) ^ n) / 2 =
        (-1 : ℂ) ^ n
      rw [pow_succ]
      ring
    rw [heq]
    exact altSeqNat_one_notMem_c0Submodule
  exact ⟨hsol, hmem, hnot_c0⟩

end NonVacuityAndSharpness

end Papers.arxiv_0811_0544
