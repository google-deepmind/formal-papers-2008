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

public import Papers.arxiv_0811_0544.AlmostPeriodicSequences
public import Papers.arxiv_0811_0544.IndividualOrbits
public import Papers.arxiv_0811_0544.IsolatedSingularity
public import Papers.arxiv_0811_0544.QuotientShift
public import Papers.arxiv_0811_0544.TauberianStability

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Operator.Completeness

/-!
# Applications: Katznelson–Tzafriri, ABLV, and Asymptotically Almost Periodic Orbits

Section 3 (`Discussion`, lines 493–659) of Nguyen Van Minh, *Asymptotic Behavior of Individual
Orbits of Discrete Systems* (`arXiv:0811.0544v4`).

We deduce:
1. **Theorem 3.2**: the individual-orbit Katznelson–Tzafriri theorem for power-bounded operators
   on a complex Banach space `X`;
2. **Theorem 3.1** (Eq. (3.1)): the operator-norm Katznelson–Tzafriri theorem
   `lim_{n → ∞} ‖T^{n+1} - T^n‖ = 0`, obtained by applying Theorem 3.2 to left multiplication on
   `X →L[ℂ] X`;
3. **Corollary 3.3**: strong stability `lim_{n → ∞} B^n x₀ = 0` for power-bounded `B` with
   countable peripheral spectrum under the radial resolvent condition;
4. **Remark 3.4** (Eqs. (3.7)–(3.9)): the resolvent growth bound `‖R(λ, B)‖ ≤ C / |‖λ‖ - 1|`
   (`|λ| > 1`) for power-bounded `B`, verification of the radial condition when `Rσ(B) ∩ Γ = ∅`,
   and the discrete Arendt–Batty–Lyubich–Vũ theorem;
5. **Theorems 3.5, 3.6, and 3.7**: asymptotic almost periodicity of bounded solutions when
   `y ∈ AAP(ℕ, X)`.

## Main declarations

* `Papers.arxiv_0811_0544.IsPowerBounded`: uniform power-boundedness `∃ C, ∀ n, ‖T ^ n‖ ≤ C`.
* `Papers.arxiv_0811_0544.tendsto_pow_sub_apply_atTop_nhds_zero`: **Theorem 3.2**.
* `Papers.arxiv_0811_0544.tendsto_pow_sub_atTop_nhds_zero`: **Theorem 3.1**.
* `Papers.arxiv_0811_0544.mem_resolventSet_and_norm_resolvent_le_of_isPowerBounded`: resolvent
  bound (Eq. (3.7)).
* `Papers.arxiv_0811_0544.tendsto_pow_apply_atTop_nhds_zero_of_countable_spectrum`:
  **Corollary 3.3**.
* `Papers.arxiv_0811_0544.residualSpectrum`,
  `Papers.arxiv_0811_0544.tendstoRay_resolvent_of_denseRange`,
  `Papers.arxiv_0811_0544.tendsto_pow_apply_atTop_nhds_zero_of_disjoint_residualSpectrum`:
  **Remark 3.4** (Eqs. (3.8)–(3.9)) and the discrete Arendt–Batty–Lyubich–Vũ theorem.
* `Papers.arxiv_0811_0544.shift_sub_self_mem_aapSubmodule_of_spectrum_inter_sphere_subset_one`:
  **Theorem 3.5**.
* `Papers.arxiv_0811_0544.mem_aapSubmodule_of_countable_orbitSpectrum`: **Theorem 3.6**.
* `Papers.arxiv_0811_0544.mem_aapSubmodule_of_countable_spectrum_inter_sphere`: **Theorem 3.7**.

## Source correspondence

Corresponds to `main.tex`, Section 3 (lines 493–659).
-/

public section

noncomputable section

open Filter Metric Set Topology Complex
open scoped ENNReal Topology Real

namespace Papers.arxiv_0811_0544

open scoped Papers.arxiv_0811_0544

section PowerBoundedAndKT

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- A bounded linear operator `T : X →L[ℂ] X` is power-bounded if `sup_{n ∈ ℕ} ‖T ^ n‖ < ∞`. -/
def IsPowerBounded (T : X →L[ℂ] X) : Prop :=
  ∃ C : ℝ, ∀ n : ℕ, ‖T ^ n‖ ≤ C

theorem isPowerBounded_iff (T : X →L[ℂ] X) :
    IsPowerBounded T ↔ ∃ C : ℝ, ∀ n : ℕ, ‖T ^ n‖ ≤ C :=
  Iff.rfl

theorem IsPowerBounded.exists_pos {T : X →L[ℂ] X} (hpb : IsPowerBounded T) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ‖T ^ n‖ ≤ C := by
  obtain ⟨C, hC⟩ := hpb
  exact ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right C 1),
    fun n ↦ (hC n).trans (le_max_left C 1)⟩

private def leftMulOp (T : X →L[ℂ] X) : (X →L[ℂ] X) →L[ℂ] (X →L[ℂ] X) :=
  LinearMap.mkContinuous
    { toFun := fun A ↦ T * A
      map_add' := fun A B ↦ mul_add T A B
      map_smul' := fun c A ↦ mul_smul_comm c T A }
    ‖T‖
    (fun A ↦ ContinuousLinearMap.opNorm_comp_le T A)

private lemma leftMulOp_apply (T A : X →L[ℂ] X) :
    leftMulOp T A = T * A := by
  rw [leftMulOp, LinearMap.mkContinuous_apply]
  rfl

private lemma leftMulOp_pow_apply (T A : X →L[ℂ] X) (n : ℕ) :
    ((leftMulOp T ^ n) A) = T ^ n * A := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      leftMulOp_apply, ih, mul_assoc]

private lemma isPowerBounded_leftMulOp {T : X →L[ℂ] X} (hpb : IsPowerBounded T) :
    IsPowerBounded (leftMulOp T) := by
  obtain ⟨C, hCpos, hC⟩ := hpb.exists_pos
  refine ⟨C, fun n ↦ ContinuousLinearMap.opNorm_le_bound _ hCpos.le fun A ↦ ?_⟩
  rw [leftMulOp_pow_apply]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_right (hC n) (norm_nonneg A))

private lemma spectrum_leftMulOp_subset (T : X →L[ℂ] X) :
    spectrum ℂ (leftMulOp T) ⊆ spectrum ℂ T := by
  intro z hz hres
  apply hz
  rw [spectrum.mem_resolventSet_iff] at hres ⊢
  obtain ⟨u, hu⟩ := hres
  have hu' : z • ContinuousLinearMap.id ℂ X - T = (u : X →L[ℂ] X) :=
    hu.symm
  have h1 : (algebraMap ℂ ((X →L[ℂ] X) →L[ℂ] (X →L[ℂ] X)) z - leftMulOp T) *
      leftMulOp (u⁻¹ : (X →L[ℂ] X)ˣ) = 1 := by
    ext A v
    simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, sub_apply,
      Algebra.algebraMap_eq_smul_one, smul_apply, leftMulOp_apply]
    have hmul : (z • ContinuousLinearMap.id ℂ X - T) * ((u⁻¹ : (X →L[ℂ] X)ˣ) * A) = A := by
      rw [hu', ← mul_assoc, Units.mul_inv, one_mul]
    exact DFunLike.congr_fun hmul v
  have h2 : leftMulOp (u⁻¹ : (X →L[ℂ] X)ˣ) *
      (algebraMap ℂ ((X →L[ℂ] X) →L[ℂ] (X →L[ℂ] X)) z - leftMulOp T) = 1 := by
    ext A v
    simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, sub_apply,
      Algebra.algebraMap_eq_smul_one, smul_apply, leftMulOp_apply]
    have hmul : ((u⁻¹ : (X →L[ℂ] X)ˣ) * (z • ContinuousLinearMap.id ℂ X - T)) * A = A := by
      rw [hu', Units.inv_mul, one_mul]
    have hmul' : ((u⁻¹ : (X →L[ℂ] X)ˣ) * (z • ContinuousLinearMap.id ℂ X - T) * A) v = A v :=
      DFunLike.congr_fun hmul v
    simpa [mul_sub] using hmul'
  exact spectrum.mem_resolventSet_of_left_right_inverse h1 h2

/-- **Theorem 3.2** of `arXiv:0811.0544v4`: if `T` is a power-bounded linear operator on a
complex Banach space `X` with `σ(T) ∩ Γ ⊆ {1}`, then
`lim_{n → ∞} (T^{n+1} x₀ - T^n x₀) = 0` for every `x₀ ∈ X`. -/
theorem tendsto_pow_sub_apply_atTop_nhds_zero [CompleteSpace X] {T : X →L[ℂ] X}
    (hpb : IsPowerBounded T) (hspec : spectrum ℂ T ∩ Metric.sphere (0 : ℂ) 1 ⊆ {1})
    (x₀ : X) :
    Tendsto (fun n : ℕ ↦ (T ^ (n + 1)) x₀ - (T ^ n) x₀) atTop (𝓝 0) := by
  obtain ⟨C, _, hC⟩ := hpb.exists_pos
  let x : lp (fun _ : ℕ ↦ X) ∞ :=
    ⟨fun n : ℕ ↦ (T ^ n) x₀, memℓp_infty ⟨C * ‖x₀‖, by
      rintro _ ⟨n, rfl⟩
      exact ((T ^ n).le_opNorm x₀).trans
        (mul_le_mul_of_nonneg_right (hC n) (norm_nonneg x₀))⟩⟩
  have hsol : IsDifferenceSol T x 0 := by
    rw [isDifferenceSol_iff]
    intro n
    change (T ^ (n + 1)) x₀ = T ((T ^ n) x₀) + 0
    rw [add_zero, pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
  exact tendsto_sub_atTop_nhds_zero_of_spectrum_inter_sphere_subset_one hspec hsol
    (c0Submodule X).zero_mem

/-- **Theorem 3.1** of `arXiv:0811.0544v4` (Katznelson–Tzafriri theorem, Eq. (3.1)): if `T` is a
power-bounded linear operator on a complex Banach space `X` with `σ(T) ∩ Γ ⊆ {1}`, then
`lim_{n → ∞} (T^{n+1} - T^n) = 0` in operator norm. -/
theorem tendsto_pow_sub_atTop_nhds_zero [CompleteSpace X] {T : X →L[ℂ] X}
    (hpb : IsPowerBounded T) (hspec : spectrum ℂ T ∩ Metric.sphere (0 : ℂ) 1 ⊆ {1}) :
    Tendsto (fun n : ℕ ↦ T ^ (n + 1) - T ^ n) atTop (𝓝 0) := by
  have hspecL : spectrum ℂ (leftMulOp T) ∩ Metric.sphere (0 : ℂ) 1 ⊆ {1} :=
    fun z hz ↦ hspec ⟨spectrum_leftMulOp_subset T hz.1, hz.2⟩
  have ht := tendsto_pow_sub_apply_atTop_nhds_zero (isPowerBounded_leftMulOp hpb) hspecL
    (ContinuousLinearMap.id ℂ X)
  have heq : (fun n : ℕ ↦
      ((leftMulOp T ^ (n + 1)) (ContinuousLinearMap.id ℂ X)) -
      ((leftMulOp T ^ n) (ContinuousLinearMap.id ℂ X))) =
      fun n : ℕ ↦ T ^ (n + 1) - T ^ n := by
    ext n v
    rw [leftMulOp_pow_apply, leftMulOp_pow_apply]
    simp
  rwa [heq] at ht

end PowerBoundedAndKT

section PowerBoundedResolventAndABLV

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

private lemma summable_neumann_of_isPowerBounded {B : X →L[ℂ] X} (hpb : IsPowerBounded B)
    {z : ℂ} (hz : 1 < ‖z‖) :
    Summable (fun n : ℕ ↦ (z ^ (n + 1))⁻¹ • (B ^ n)) := by
  obtain ⟨C, _, hC⟩ := hpb.exists_pos
  have hzpos : 0 < ‖z‖ := zero_lt_one.trans hz
  have hinv_lt : ‖z‖⁻¹ < 1 := inv_lt_one_of_one_lt₀ hz
  have hdom : Summable (fun n : ℕ ↦ (C * ‖z‖⁻¹) * (‖z‖⁻¹ ^ n)) :=
    (summable_geometric_of_lt_one (inv_nonneg.mpr hzpos.le) hinv_lt).mul_left _
  refine Summable.of_norm_bounded hdom fun n ↦ ?_
  rw [norm_smul, norm_inv, norm_pow, pow_succ']
  calc
    (‖z‖ * ‖z‖ ^ n)⁻¹ * ‖B ^ n‖
      ≤ (‖z‖ * ‖z‖ ^ n)⁻¹ * C := mul_le_mul_of_nonneg_left (hC n) (by positivity)
    _ = (C * ‖z‖⁻¹) * (‖z‖⁻¹ ^ n) := by
        rw [mul_inv, inv_pow]
        ring

/-- For a power-bounded operator `B` (`‖B ^ n‖ ≤ C`) and any `z : ℂ` with `1 < ‖z‖`, `z` lies in
the resolvent set of `B` and `‖R(z, B)‖ ≤ C / |‖z‖ - 1|` (Eq. (3.7) of `arXiv:0811.0544v4`). -/
theorem mem_resolventSet_and_norm_resolvent_le_of_isPowerBounded {B : X →L[ℂ] X}
    {C : ℝ} (hCpos : 0 < C) (hC : ∀ n : ℕ, ‖B ^ n‖ ≤ C) {z : ℂ} (hz : 1 < ‖z‖) :
    z ∈ resolventSet ℂ B ∧ ‖resolvent B z‖ ≤ C / |‖z‖ - 1| := by
  have hzpos : 0 < ‖z‖ := zero_lt_one.trans hz
  have hz0 : z ≠ 0 := norm_pos_iff.mp hzpos
  have hsum : Summable (fun n : ℕ ↦ (z ^ (n + 1))⁻¹ • (B ^ n)) :=
    summable_neumann_of_isPowerBounded ⟨C, hC⟩ hz
  set R : X →L[ℂ] X := ∑' n : ℕ, (z ^ (n + 1))⁻¹ • (B ^ n)
  have hshift : R * B = ∑' n : ℕ, (z ^ (n + 1))⁻¹ • (B ^ (n + 1)) := by
    rw [← hsum.tsum_mul_right B]
    exact congrArg tsum (funext fun n ↦ by rw [smul_mul_assoc, ← pow_succ B n])
  have hzR : z • R = 1 + ∑' n : ℕ, (z ^ (n + 1))⁻¹ • (B ^ (n + 1)) := by
    rw [← hsum.tsum_const_smul z, (hsum.const_smul z).tsum_eq_zero_add]
    simp only [zero_add, pow_one, smul_smul, mul_inv_cancel₀ hz0, one_smul, pow_zero]
    refine congrArg (fun f : ℕ → X →L[ℂ] X ↦ 1 + ∑' n, f n) (funext fun n ↦ ?_)
    rw [pow_succ' z (n + 1), mul_inv, ← mul_assoc z, mul_inv_cancel₀ hz0, one_mul]
  have hleft : (algebraMap ℂ (X →L[ℂ] X) z - B) * R = 1 := by
    have hcomm : B * R = R * B := by
      rw [← hsum.tsum_mul_left B, ← hsum.tsum_mul_right B]
      congr 1 with n
      rw [mul_smul_comm, smul_mul_assoc, ← pow_succ', ← pow_succ]
    rw [Algebra.algebraMap_eq_smul_one, sub_mul, smul_mul_assoc, one_mul, hcomm, hzR, hshift,
      add_sub_cancel_right]
  have hright : R * (algebraMap ℂ (X →L[ℂ] X) z - B) = 1 := by
    rw [Algebra.algebraMap_eq_smul_one, mul_sub, mul_smul_comm, mul_one, hzR, hshift,
      add_sub_cancel_right]
  have hres : z ∈ resolventSet ℂ B :=
    spectrum.mem_resolventSet_of_left_right_inverse hleft hright
  have hres_eq : resolvent B z = R := by
    rw [spectrum.resolvent_eq hres]
    exact Units.inv_eq_of_mul_eq_one_right (by simpa [hres.unit_spec] using hleft)
  have hinv_lt : ‖z‖⁻¹ < 1 := inv_lt_one_of_one_lt₀ hz
  have hdom : Summable (fun n : ℕ ↦ (C * ‖z‖⁻¹) * (‖z‖⁻¹ ^ n)) :=
    (summable_geometric_of_lt_one (inv_nonneg.mpr hzpos.le) hinv_lt).mul_left _
  have hterm_le : ∀ n : ℕ, ‖(z ^ (n + 1))⁻¹ • (B ^ n)‖ ≤ (C * ‖z‖⁻¹) * (‖z‖⁻¹ ^ n) := by
    intro n
    rw [norm_smul, norm_inv, norm_pow, pow_succ']
    calc
      (‖z‖ * ‖z‖ ^ n)⁻¹ * ‖B ^ n‖
        ≤ (‖z‖ * ‖z‖ ^ n)⁻¹ * C := mul_le_mul_of_nonneg_left (hC n) (by positivity)
      _ = (C * ‖z‖⁻¹) * (‖z‖⁻¹ ^ n) := by
          rw [mul_inv, inv_pow]
          ring
  have hnorm_summable : Summable (fun n : ℕ ↦ ‖(z ^ (n + 1))⁻¹ • (B ^ n)‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le hdom
  have hnorm_R : ‖R‖ ≤ C / |‖z‖ - 1| := by
    calc
      ‖R‖ ≤ ∑' n : ℕ, ‖(z ^ (n + 1))⁻¹ • (B ^ n)‖ := norm_tsum_le_tsum_norm hnorm_summable
      _ ≤ ∑' n : ℕ, (C * ‖z‖⁻¹) * (‖z‖⁻¹ ^ n) :=
          Summable.tsum_le_tsum hterm_le hnorm_summable hdom
      _ = (C * ‖z‖⁻¹) * (1 - ‖z‖⁻¹)⁻¹ := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one (inv_nonneg.mpr hzpos.le) hinv_lt]
      _ = C / |‖z‖ - 1| := by
          rw [abs_of_pos (by linarith : 0 < ‖z‖ - 1)]
          have hne1 : ‖z‖ - 1 ≠ 0 := by linarith
          field_simp [hzpos.ne', hne1]
  exact ⟨hres, hres_eq ▸ hnorm_R⟩

omit [CompleteSpace X] in
private lemma resolvent_pow_apply {B : X →L[ℂ] X} {z : ℂ} (hz : z ∈ resolventSet ℂ B)
    (n : ℕ) (x₀ : X) :
    resolvent B z ((B ^ n) x₀) = (B ^ n) (resolvent B z x₀) := by
  have hcomm1 : B * resolvent B z = resolvent B z * B := by
    have h1 : (algebraMap ℂ (X →L[ℂ] X) z - B) * resolvent B z = 1 := by
      calc
        (algebraMap ℂ (X →L[ℂ] X) z - B) * resolvent B z = (hz.unit : X →L[ℂ] X) * ↑hz.unit⁻¹ := by
          rw [hz.unit_spec, spectrum.resolvent_eq hz]
        _ = 1 := Units.mul_inv hz.unit
    have h2 : resolvent B z * (algebraMap ℂ (X →L[ℂ] X) z - B) = 1 := by
      calc
        resolvent B z * (algebraMap ℂ (X →L[ℂ] X) z - B) = ↑hz.unit⁻¹ * (hz.unit : X →L[ℂ] X) := by
          rw [hz.unit_spec, spectrum.resolvent_eq hz]
        _ = 1 := Units.inv_mul hz.unit
    rw [sub_mul, Algebra.commutes] at h1
    rw [mul_sub] at h2
    exact sub_right_inj.mp (h1.trans h2.symm)
  have hcommN : B ^ n * resolvent B z = resolvent B z * B ^ n :=
    Commute.pow_left hcomm1 n
  exact (DFunLike.congr_fun hcommN x₀).symm

/-- **Corollary 3.3** of `arXiv:0811.0544v4`: if `B ∈ L(X)` is power-bounded,
`σ(B) ∩ Γ` is countable, and `\lim_{λ ↓ ξ₀} (λ - ξ₀) R(λ, B) x₀ = 0` for every
`ξ₀ ∈ σ(B) ∩ Γ` and `x₀ ∈ X`, then `lim_{n → ∞} B^n x₀ = 0` for every `x₀ ∈ X`. -/
theorem tendsto_pow_apply_atTop_nhds_zero_of_countable_spectrum {B : X →L[ℂ] X}
    (hpb : IsPowerBounded B)
    (hcount : (spectrum ℂ B ∩ Metric.sphere (0 : ℂ) 1).Countable)
    (hray : ∀ ξ₀ ∈ spectrum ℂ B ∩ Metric.sphere (0 : ℂ) 1, ∀ x₀ : X,
      TendstoRay (fun lam ↦ (lam - ξ₀) • resolvent B lam x₀) ξ₀ 0)
    (x₀ : X) :
    Tendsto (fun n : ℕ ↦ (B ^ n) x₀) atTop (𝓝 0) := by
  obtain ⟨C, hCpos, hC⟩ := hpb.exists_pos
  let x : lp (fun _ : ℕ ↦ X) ∞ :=
    ⟨fun n : ℕ ↦ (B ^ n) x₀, memℓp_infty ⟨C * ‖x₀‖, by
      rintro _ ⟨n, rfl⟩
      exact ((B ^ n).le_opNorm x₀).trans
        (mul_le_mul_of_nonneg_right (hC n) (norm_nonneg x₀))⟩⟩
  have hsol : IsDifferenceSol B x 0 := by
    rw [isDifferenceSol_iff]
    intro n
    change (B ^ (n + 1)) x₀ = B ((B ^ n) x₀) + 0
    rw [add_zero, pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
  refine tendsto_atTop_nhds_zero_of_countable_spectrum_inter_sphere hcount hsol
    (c0Submodule X).zero_mem fun ξ₀ hξ₀ ↦ ?_
  have hξnorm : ‖ξ₀‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hξ₀.2
  rw [tendstoRay_iff, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  have hray' := Metric.tendsto_nhdsWithin_nhds.mp ((tendstoRay_iff _ _ _).mp (hray ξ₀ hξ₀ x₀))
    (ε / C) (div_pos hε hCpos)
  obtain ⟨δ, hδpos, hδ⟩ := hray'
  refine ⟨δ, hδpos, fun {s} hs hdist ↦ ?_⟩
  have hs1 : 1 < s := by simpa [hξnorm] using hs
  set lam : ℂ := (s / ‖ξ₀‖) • ξ₀
  have hlam_norm : ‖lam‖ = s := by
    dsimp [lam]
    rw [norm_mul, Complex.norm_real, hξnorm, div_one, mul_one,
      Real.norm_of_nonneg (zero_le_one.trans hs1.le)]
  have hlam_gt : 1 < ‖lam‖ := hlam_norm.symm ▸ hs1
  have hlam_res : lam ∈ resolventSet ℂ B :=
    (mem_resolventSet_and_norm_resolvent_le_of_isPowerBounded hCpos hC hlam_gt).1
  have hquot_eq := resolvent_shiftQuot_eq_resolvent_liftQuot (c0Submodule X) hsol
    (c0Submodule X).zero_mem hlam_gt.ne' hlam_res
  simp only [dist_zero_right] at hδ ⊢
  have hq_norm : ‖(lam - ξ₀) • resolvent (shiftQuot (c0Submodule X)) lam
      (Submodule.Quotient.mk x)‖ ≤ C * ‖(lam - ξ₀) • resolvent B lam x₀‖ := by
    rw [hquot_eq, ← map_smul, ← Submodule.Quotient.mk_smul, liftQuot_mk]
    refine (Submodule.Quotient.norm_mk_le _ _).trans ?_
    refine lp.norm_le_of_forall_le (mul_nonneg hCpos.le (norm_nonneg _)) fun n ↦ ?_
    simp only [lp.coeFn_smul, Pi.smul_apply, mapSeqCLM_apply, map_smul]
    change ‖(lam - ξ₀) • resolvent B lam ((B ^ n) x₀)‖ ≤ _
    rw [resolvent_pow_apply hlam_res n x₀,
      show (lam - ξ₀) • ((B ^ n) (resolvent B lam x₀)) =
        (B ^ n) ((lam - ξ₀) • resolvent B lam x₀) by simp [map_smul]]
    exact ((B ^ n).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hC n) (norm_nonneg _))
  calc
    ‖(lam - ξ₀) • resolvent (shiftQuot (c0Submodule X)) lam (Submodule.Quotient.mk x)‖
      ≤ C * ‖(lam - ξ₀) • resolvent B lam x₀‖ := hq_norm
    _ < C * (ε / C) := mul_lt_mul_of_pos_left (hδ hs hdist) hCpos
    _ = ε := mul_div_cancel₀ ε hCpos.ne'

omit [CompleteSpace X] in
/-- The residual spectrum `Rσ(B)` of `B : X →L[ℂ] X`: spectral points `z ∈ σ(B)` for which
`z • I - B` does not have dense range in `X` (`main.tex` line 110, lines 549–559). -/
def residualSpectrum (B : X →L[ℂ] X) : Set ℂ :=
  {z ∈ spectrum ℂ B | ¬ DenseRange (z • ContinuousLinearMap.id ℂ X - B)}

omit [CompleteSpace X] in
theorem mem_residualSpectrum_iff (B : X →L[ℂ] X) (z : ℂ) :
    z ∈ residualSpectrum B ↔
      z ∈ spectrum ℂ B ∧ ¬ DenseRange (z • ContinuousLinearMap.id ℂ X - B) :=
  Iff.rfl

/-- **Remark 3.4** of `arXiv:0811.0544v4` (Eqs. (3.8)–(3.9)): if `B` is power-bounded and
`ξ₀ • I - B` has dense range for `ξ₀ ∈ Γ`, then
`\lim_{λ ↓ ξ₀} (λ - ξ₀) R(λ, B) x₀ = 0` for every `x₀ ∈ X`. -/
theorem tendstoRay_resolvent_of_denseRange {B : X →L[ℂ] X} (hpb : IsPowerBounded B)
    {ξ₀ : ℂ} (hξ₀ : ξ₀ ∈ Metric.sphere (0 : ℂ) 1)
    (hdense : DenseRange (ξ₀ • ContinuousLinearMap.id ℂ X - B)) (x₀ : X) :
    TendstoRay (fun lam ↦ (lam - ξ₀) • resolvent B lam x₀) ξ₀ 0 := by
  obtain ⟨C, hCpos, hC⟩ := hpb.exists_pos
  have hξnorm : ‖ξ₀‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hξ₀
  rw [tendstoRay_iff, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨y₀, hy₀⟩ := Metric.mem_closure_range_iff.mp (hdense x₀) (ε / (2 * C)) (by positivity)
  let x₀' : X := (ξ₀ • ContinuousLinearMap.id ℂ X - B) y₀
  have hx₀'_dist : ‖x₀ - x₀'‖ < ε / (2 * C) := by
    simpa [dist_eq_norm, x₀'] using hy₀
  let δ : ℝ := min 1 (ε / (2 * (1 + C) * (‖y₀‖ + 1)))
  refine ⟨δ, lt_min zero_lt_one (by positivity), fun {s} hs hdist ↦ ?_⟩
  have hs1 : 1 < s := by simpa [hξnorm] using hs
  have hs_sub : s - 1 < δ := by
    rw [Real.dist_eq, abs_of_pos (by linarith)] at hdist
    simpa [hξnorm] using hdist
  set lam : ℂ := (s / ‖ξ₀‖) • ξ₀
  have hlam_norm : ‖lam‖ = s := by
    dsimp [lam]
    rw [norm_mul, Complex.norm_real, hξnorm, div_one, mul_one,
      Real.norm_of_nonneg (zero_le_one.trans hs1.le)]
  have hlam_gt : 1 < ‖lam‖ := hlam_norm.symm ▸ hs1
  obtain ⟨hlam_res, hres_bound⟩ :=
    mem_resolventSet_and_norm_resolvent_le_of_isPowerBounded hCpos hC hlam_gt
  have hlam_sub_norm : ‖lam - ξ₀‖ = ‖lam‖ - 1 := by
    have hdiff : lam - ξ₀ = ((s - 1 : ℝ) : ℂ) * ξ₀ := by
      dsimp [lam]
      rw [hξnorm, div_one]
      push_cast
      ring
    rw [hdiff, norm_mul, Complex.norm_real, hξnorm, mul_one,
      Real.norm_of_nonneg (by linarith), hlam_norm]
  have hid_y₀ : (lam - ξ₀) • resolvent B lam x₀' =
      (lam - ξ₀) • y₀ + (lam - ξ₀) • resolvent B lam ((ξ₀ - lam) • y₀) := by
    have hx₀'_eq : x₀' = (lam • ContinuousLinearMap.id ℂ X - B) y₀ + (ξ₀ - lam) • y₀ := by
      dsimp [x₀']
      simp only [sub_apply, smul_apply, ContinuousLinearMap.id_apply]
      module
    have hres_y₀ : resolvent B lam ((lam • ContinuousLinearMap.id ℂ X - B) y₀) = y₀ := by
      have hmul : resolvent B lam * (algebraMap ℂ (X →L[ℂ] X) lam - B) = 1 := by
        calc
          resolvent B lam * (algebraMap ℂ (X →L[ℂ] X) lam - B) =
              ↑hlam_res.unit⁻¹ * (hlam_res.unit : X →L[ℂ] X) := by
            rw [hlam_res.unit_spec, spectrum.resolvent_eq hlam_res]
          _ = 1 := Units.inv_mul hlam_res.unit
      have h := DFunLike.congr_fun hmul y₀
      simpa [sub_apply, Algebra.algebraMap_eq_smul_one] using h
    rw [hx₀'_eq, map_add, hres_y₀, smul_add]
  have hterm1 : ‖(lam - ξ₀) • resolvent B lam x₀'‖ < ε / 2 := by
    calc
      ‖(lam - ξ₀) • resolvent B lam x₀'‖
        ≤ ‖(lam - ξ₀) • y₀‖ + ‖(lam - ξ₀) • resolvent B lam ((ξ₀ - lam) • y₀)‖ := by
            rw [hid_y₀]; exact norm_add_le _ _
      _ ≤ ‖lam - ξ₀‖ * ‖y₀‖ + ‖lam - ξ₀‖ * (‖resolvent B lam‖ * (‖lam - ξ₀‖ * ‖y₀‖)) := by
            rw [norm_smul, norm_smul]
            gcongr
            exact ((resolvent B lam).le_opNorm _).trans_eq (by rw [norm_smul, norm_sub_rev])
      _ ≤ ‖lam - ξ₀‖ * ‖y₀‖ + ‖lam - ξ₀‖ * ((C / |‖lam‖ - 1|) * (‖lam - ξ₀‖ * ‖y₀‖)) := by
            gcongr
      _ = (1 + C) * ‖lam - ξ₀‖ * ‖y₀‖ := by
            rw [abs_of_pos (by linarith), ← hlam_sub_norm]
            have hne : ‖lam - ξ₀‖ ≠ 0 := by rw [hlam_sub_norm]; linarith
            field_simp [hne]
      _ < (1 + C) * (ε / (2 * (1 + C) * (‖y₀‖ + 1))) * (‖y₀‖ + 1) := by
            have hlt : ‖lam - ξ₀‖ < ε / (2 * (1 + C) * (‖y₀‖ + 1)) := by
              rw [hlam_sub_norm, hlam_norm]
              exact lt_of_lt_of_le hs_sub (min_le_right _ _)
            have h1 : (1 + C) * ‖lam - ξ₀‖ * ‖y₀‖ ≤
                (1 + C) * ‖lam - ξ₀‖ * (‖y₀‖ + 1) := by nlinarith [norm_nonneg y₀]
            have h2 : (1 + C) * ‖lam - ξ₀‖ * (‖y₀‖ + 1) <
                (1 + C) * (ε / (2 * (1 + C) * (‖y₀‖ + 1))) * (‖y₀‖ + 1) :=
              mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hlt (by positivity)) (by positivity)
            exact lt_of_le_of_lt h1 h2
      _ = ε / 2 := by
            have h1 : (1 + C : ℝ) ≠ 0 := by positivity
            have h2 : ‖y₀‖ + 1 ≠ 0 := by positivity
            field_simp [h1, h2]
  have hterm2 : ‖(lam - ξ₀) • resolvent B lam (x₀ - x₀')‖ < ε / 2 := by
    calc
      ‖(lam - ξ₀) • resolvent B lam (x₀ - x₀')‖
        = ‖lam - ξ₀‖ * ‖resolvent B lam (x₀ - x₀')‖ := norm_smul _ _
      _ ≤ ‖lam - ξ₀‖ * (‖resolvent B lam‖ * ‖x₀ - x₀'‖) :=
          mul_le_mul_of_nonneg_left ((resolvent B lam).le_opNorm _) (norm_nonneg _)
      _ ≤ ‖lam - ξ₀‖ * ((C / |‖lam‖ - 1|) * ‖x₀ - x₀'‖) := by gcongr
      _ = C * ‖x₀ - x₀'‖ := by
          rw [abs_of_pos (by linarith), ← hlam_sub_norm]
          have hne : ‖lam - ξ₀‖ ≠ 0 := by rw [hlam_sub_norm]; linarith
          field_simp [hne]
      _ < C * (ε / (2 * C)) := mul_lt_mul_of_pos_left hx₀'_dist hCpos
      _ = ε / 2 := by
          field_simp [hCpos.ne']
  rw [dist_zero_right, show x₀ = x₀' + (x₀ - x₀') by abel, map_add, smul_add]
  exact (norm_add_le _ _).trans_lt (by linarith)

/-- **Discrete Arendt–Batty–Lyubich–Vũ Theorem** (Remark 3.4, Eqs. (3.8)–(3.9) of
`arXiv:0811.0544v4`): if `B ∈ L(X)` is power-bounded, `σ(B) ∩ Γ` is countable, and
`Rσ(B) ∩ Γ = ∅`, then `lim_{n → ∞} B^n x₀ = 0` for every `x₀ ∈ X`. -/
theorem tendsto_pow_apply_atTop_nhds_zero_of_disjoint_residualSpectrum {B : X →L[ℂ] X}
    (hpb : IsPowerBounded B)
    (hcount : (spectrum ℂ B ∩ Metric.sphere (0 : ℂ) 1).Countable)
    (hres : Disjoint (residualSpectrum B) (Metric.sphere (0 : ℂ) 1))
    (x₀ : X) :
    Tendsto (fun n : ℕ ↦ (B ^ n) x₀) atTop (𝓝 0) := by
  refine tendsto_pow_apply_atTop_nhds_zero_of_countable_spectrum hpb hcount ?_ x₀
  intro ξ₀ hξ₀ y₀
  have hnot_res : ξ₀ ∉ residualSpectrum B := Set.disjoint_right.mp hres hξ₀.2
  have hdense : DenseRange (ξ₀ • ContinuousLinearMap.id ℂ X - B) := by
    by_contra hnd
    exact hnot_res ⟨hξ₀.1, hnd⟩
  exact tendstoRay_resolvent_of_denseRange hpb hξ₀.2 hdense y₀

end PowerBoundedResolventAndABLV

section AAPAnalogs

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

/-- **Theorem 3.5** of `arXiv:0811.0544v4`: if `σ(B) ∩ Γ ⊆ {1}` and `x` is a bounded solution of
`x (n + 1) = B (x n) + y n` with `y ∈ AAP(ℕ, X)`, then `(x (n + 1) - x n)` belongs to
`AAP(ℕ, X)`. -/
theorem shift_sub_self_mem_aapSubmodule_of_spectrum_inter_sphere_subset_one {B : X →L[ℂ] X}
    (hspec : spectrum ℂ B ∩ Metric.sphere (0 : ℂ) 1 ⊆ {1})
    {x y : lp (fun _ : ℕ ↦ X) ∞} (hsol : IsDifferenceSol B x y) (hy : y ∈ aapSubmodule X) :
    shiftOp X x - x ∈ aapSubmodule X :=
  shift_sub_self_mem_of_spectrum_inter_sphere_subset_one (aapSubmodule X) hspec hsol hy

/-- **Theorem 3.6** of `arXiv:0811.0544v4`: if `σ_{AAP(ℕ, X)}(x)` is countable and
`\lim_{λ ↓ ξ₀} (λ - ξ₀) R(λ, \bar S) \bar x = 0` for every `ξ₀ ∈ σ_{AAP(ℕ, X)}(x)`, then
`x ∈ AAP(ℕ, X)`. -/
theorem mem_aapSubmodule_of_countable_orbitSpectrum (x : lp (fun _ : ℕ ↦ X) ∞)
    (hcount : (orbitSpectrum (aapSubmodule X) x).Countable)
    (hray : ∀ ξ₀ ∈ orbitSpectrum (aapSubmodule X) x,
      TendstoRay (fun lam ↦ (lam - ξ₀) •
        resolvent (shiftQuot (aapSubmodule X)) lam (Submodule.Quotient.mk x)) ξ₀ 0) :
    x ∈ aapSubmodule X :=
  mem_of_countable_orbitSpectrum (aapSubmodule X) x hcount hray

/-- **Theorem 3.7** of `arXiv:0811.0544v4`: if `y ∈ AAP(ℕ, X)`, `σ(B) ∩ Γ` is countable, `x` is a
bounded solution of `x (n + 1) = B (x n) + y n`, and
`\lim_{λ ↓ ξ₀} (λ - ξ₀) R(λ, \bar S) \bar x = 0` for every `ξ₀ ∈ σ(B) ∩ Γ`, then
`x ∈ AAP(ℕ, X)`. -/
theorem mem_aapSubmodule_of_countable_spectrum_inter_sphere {B : X →L[ℂ] X}
    (hcount : (spectrum ℂ B ∩ Metric.sphere (0 : ℂ) 1).Countable)
    {x y : lp (fun _ : ℕ ↦ X) ∞} (hsol : IsDifferenceSol B x y) (hy : y ∈ aapSubmodule X)
    (hray : ∀ ξ₀ ∈ spectrum ℂ B ∩ Metric.sphere (0 : ℂ) 1,
      TendstoRay (fun lam ↦ (lam - ξ₀) •
        resolvent (shiftQuot (aapSubmodule X)) lam (Submodule.Quotient.mk x)) ξ₀ 0) :
    x ∈ aapSubmodule X :=
  mem_of_countable_spectrum_inter_sphere (aapSubmodule X) hcount hsol hy hray

end AAPAnalogs

end Papers.arxiv_0811_0544
