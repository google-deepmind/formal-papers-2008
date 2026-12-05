module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ufuk Topcu, Kenneth Hsu, and Kameshwar Poolla, "On Base Station Localization for State Estimation
over Lossy Networks", arXiv:0809.4089 (v1), https://arxiv.org/abs/0809.4089. Original paper
copyright (c) 2008 the author(s), licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties (see Sections 5-6 of
https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Papers.arxiv_0809_4089.HomogeneousTwoSensor
public import Papers.arxiv_0809_4089.ScalarTwoSensor

import Mathlib.Probability.Distributions.Bernoulli

/-!
# Bernoulli Arrival Realizations, Spatial Monotonicity, and Localization Examples

Measure-theoretic Bernoulli packet-arrival bridge, general `N`-sensor Loewner antitonicity,
metric/Euclidean base-station objective `spatialExpectedErrorCov`, exponential arrival profile
`expArrivalProfile`, Loewner trace monotonicity, the two-state Schur-stable collinear benchmark
with `Fin 2` non-vacuity and errata counterexamples, and the planar equilateral-triangle
three-sensor interior local/global minimum counterexample.

## Main declarations

All declarations below live in `namespace Papers.«arxiv-0809.4089»`:

- `trace_le_of_le`, `trace_lt_of_le_of_ne`, `measureReal_activeSensors_eq_packetSubsetProb`,
  `integral_packetKalmanCovStep_eq_expectedErrorCov`, `exists_bernoulliArrival_realization`,
  `expectedErrorCov_antitone`, `spatialExpectedErrorCov`,
  `spatialExpectedErrorCov_collinear_fin_two`, `expArrivalProfile`,
  `mapsTo_expArrivalProfile_Ici`, `mapsTo_expArrivalProfile_Icc`,
  `strictAntiOn_expArrivalProfile_Ici`, `antitoneOn_expArrivalProfile_Ici`,
  `antitoneOn_expArrivalProfile_Icc`, `convexOn_expArrivalProfile_Ici`,
  `convexOn_expArrivalProfile_Icc`, `differentiableOn_expArrivalProfile_Icc`,
  `differentiableOn_derivWithin_expArrivalProfile_Icc`, `expectedErrorCov_exp_half_sub_zero`,
  `expectedErrorCov_exp_zero_le_half`, `trace_expectedErrorCov_exp_zero_le_half`,
  `trace_expectedErrorCov_exp_zero_lt_half`, `exampleTwoStateA`, `exampleTwoStateC`,
  `norm_lt_one_of_mem_spectrum_exampleTwoStateA`, `exampleTwoState_joint_nonvacuity`,
  `homogExpectedCov_ne_swapped_fin_two_witness`,
  `not_posSemidef_scalarSensorCovBoth_sub_fin_two_witness`, `equilateralSensors`,
  `equilateralCentroid`, `equilateralObs`, `equilateralNoise`, `dist_equilateralSensors_of_ne`,
  `equilateralCentroid_eq_average`, `dist_equilateralCentroid_sensor`,
  `equilateralCentroid_mem_interior_convexHull`,
  `nonempty_interior_convexHull_equilateralSensors`, `packetCovReduction_equilateral`,
  `equilateralCentroid_lt_of_puncturedBall`, `isStrictLocalMin_equilateralCentroid`,
  `isStrictLocalMin_equilateralCentroid_one`, `isLocalMin_equilateralCentroid`,
  `equilateralCentroid_lt_sensor`, `exists_nonSensor_isLeast_equilateral`.

## Source correspondence

- `base_station.tex` (Section 3.1, lines `16–46`; Section 3.2.3,
  lines `318–345`, `examples/ex1.tex`): Bernoulli arrival bridge, general spatial objective and
  monotonicity, trace monotonicity, `expArrivalProfile`, `exampleTwoStateA`, `exampleTwoStateC`,
  `trace_expectedErrorCov_exp_zero_lt_half`, and `exampleTwoState_joint_nonvacuity`.
- `general.tex` (Section 4, lines `28–42`, `examples/ex3.tex`; lines
  `10–26` are simulation commentary without a theorem): equilateral-triangle geometry and
  `isStrictLocalMin_equilateralCentroid` / `exists_nonSensor_isLeast_equilateral`.

## Formalization notes

- Two-dimensional (`n = Fin 2`) positive-definite counterexamples to the swapped `M₁`/`M₂` display
  in `base_station.tex:129–132` (Section 3.2.1) and to the literal sign in `base_station.tex:201`
  (Section 3.2.2, Lemma 1) are proved in `homogExpectedCov_ne_swapped_fin_two_witness` and
  `not_posSemidef_scalarSensorCovBoth_sub_fin_two_witness`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped Matrix MatrixOrder Topology

namespace Papers.arxiv_0809_4089

/-! ### Loewner Monotonicity and Strict Monotonicity of Matrix Trace -/

section TraceOrder
open Matrix
private lemma posSemidef_diag_nonneg {n : Type*} [Finite n] {D : Matrix n n ℝ}
    (hD : D.PosSemidef) (i : n) : 0 ≤ D i i := by
  cases nonempty_fintype n
  classical
  have h := (posSemidef_iff_isSymm_and_forall_dotProduct_mulVec_nonneg.mp hD).2 (Pi.single i 1)
  simpa [Matrix.mulVec_single, dotProduct_single] using h
variable {n : Type*} [Fintype n]
/-- The matrix trace is monotone with respect to the Loewner order on real square matrices:
`M ≤ N → M.trace ≤ N.trace`. -/
theorem trace_le_of_le {M N : Matrix n n ℝ} (h : M ≤ N) : M.trace ≤ N.trace := by
  have hD : (N - M).PosSemidef := Matrix.le_iff.mp h
  have htr : 0 ≤ (N - M).trace := Finset.sum_nonneg fun i _ ↦ posSemidef_diag_nonneg hD i
  rw [Matrix.trace_sub] at htr; linarith
/-- The matrix trace is strictly monotone with respect to the Loewner order on real square matrices:
if `M ≤ N` and `M ≠ N`, then `M.trace < N.trace`. -/
theorem trace_lt_of_le_of_ne {M N : Matrix n n ℝ} (h : M ≤ N) (hne : M ≠ N) :
    M.trace < N.trace := by
  classical
  refine lt_of_le_of_ne (trace_le_of_le h) fun heq ↦ hne ?_
  have hD : (N - M).PosSemidef := Matrix.le_iff.mp h
  obtain ⟨hSymm, hQuad⟩ := posSemidef_iff_isSymm_and_forall_dotProduct_mulVec_nonneg.mp hD
  have hsum_zero : ∑ i : n, (N - M) i i = 0 := by
    have hsub : (N - M).trace = 0 := by rw [Matrix.trace_sub, heq, sub_self]
    simpa [Matrix.trace] using hsub
  have hdiag_zero : ∀ i : n, (N - M) i i = 0 := fun i ↦
    (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ posSemidef_diag_nonneg hD k).mp hsum_zero i
      (Finset.mem_univ i)
  ext i j
  by_cases hij : i = j
  · subst hij; have h0 := hdiag_zero i; simp only [Matrix.sub_apply] at h0; linarith
  · have hplus := hQuad (Pi.single i 1 + Pi.single j 1)
    have hminus := hQuad (Pi.single i 1 - Pi.single j 1)
    simp only [Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_single,
      dotProduct_add, dotProduct_sub, add_dotProduct, sub_dotProduct, single_dotProduct,
      one_mul, MulOpposite.op_one, one_smul, Matrix.col_apply] at hplus hminus
    have hsym_ij : (N - M) j i = (N - M) i j := congr_fun (congr_fun hSymm.eq i) j
    rw [hdiag_zero i, hdiag_zero j, hsym_ij] at hplus hminus
    have hij0 : (N - M) i j = 0 := by linarith
    simp only [Matrix.sub_apply] at hij0; linarith
end TraceOrder

/-! ### Measure-Theoretic Bernoulli Arrival Bridge and Product Realization -/
section BernoulliBridge
section ActiveSensors
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
/-- For mutually independent Boolean packet-arrival indicators `γ : ι → Ω → Bool` on a probability
space `(Ω, μ)` with arrival probabilities `μ.real {s | γ j s = true} = lam j`, the probability that
the active sensor set `{j | γ j s = true}` equals `ω : Finset ι` is `packetSubsetProb lam ω`. -/
theorem measureReal_activeSensors_eq_packetSubsetProb {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {γ : ι → Ω → Bool} {lam : ι → ℝ}
    (hindep : iIndepFun γ μ) (hmeas : ∀ j, Measurable (γ j))
    (hprob : ∀ j, μ.real {s | γ j s = true} = lam j) (ω : Finset ι) :
    μ.real {s | (Finset.univ.filter fun j ↦ γ j s = true) = ω} = packetSubsetProb lam ω := by
  let E : ι → Set Ω := fun j ↦ if j ∈ ω then {s | γ j s = true} else {s | γ j s = false}
  have hset_eq : {s | (Finset.univ.filter fun j ↦ γ j s = true) = ω} = ⋂ j, E j := by
    ext s
    simp only [Set.mem_ofPred_eq, Finset.ext_iff, Finset.mem_filter, Finset.mem_univ, true_and,
      mem_iInter, E]
    refine ⟨fun h j ↦ ?_, fun h j ↦ ?_⟩
    · split_ifs with hj
      · exact (h j).mpr hj
      · simpa using (h j).not.mpr hj
    · have hj := h j
      split_ifs at hj with hmem
      · exact ⟨fun _ ↦ hmem, fun _ ↦ hj⟩
      · exact ⟨fun ht ↦ False.elim (by simp [ht] at hj), fun hm ↦ False.elim (hmem hm)⟩
  have hcomap : ∀ j, MeasurableSet[MeasurableSpace.comap (γ j) inferInstance] (E j) := fun j ↦ by
    dsimp only [E]; split_ifs
    · exact ⟨{true}, trivial, rfl⟩
    · exact ⟨{false}, trivial, rfl⟩
  have hreal_prod : μ.real (⋂ j, E j) = ∏ j, μ.real (E j) := by
    rw [measureReal_def, hindep.meas_iInter hcomap, ENNReal.toReal_prod]; rfl
  have hFactor : ∀ j, μ.real (E j) = if j ∈ ω then lam j else 1 - lam j := fun j ↦ by
    dsimp only [E]; split_ifs with hj
    · exact hprob j
    · have hcompl : {s | γ j s = false} = {s | γ j s = true}ᶜ := by ext s; simp
      have hm_true : MeasurableSet {s | γ j s = true} := hmeas j (MeasurableSet.singleton true)
      rw [hcompl, measureReal_compl hm_true, probReal_univ, hprob j]
  rw [hset_eq, hreal_prod]; simp_rw [hFactor]
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ ω),
    show Finset.univ.filter (· ∈ ω) = ω by ext j; simp,
    show Finset.univ.filter (fun j ↦ j ∉ ω) = Finset.univ \ ω by ext j; simp,
    packetSubsetProb_def]
  congr 1
  · exact Finset.prod_congr rfl fun j hj ↦ by simp [hj]
  · exact Finset.prod_congr rfl fun j hj ↦ by simp [(Finset.mem_sdiff.mp hj).2]
/-- Entrywise Bochner expectation bridge: for mutually independent Boolean packet-arrival indicators
`γ : ι → Ω → Bool` with arrival probabilities `lam`, the entrywise expected one-step conditional
error covariance `Matrix.of fun a b ↦ ∫ s, packetKalmanCovStep A Q C R P {j | γ j s = true} a b ∂μ`
equals `expectedErrorCov A Q C R P lam`. -/
theorem integral_packetKalmanCovStep_eq_expectedErrorCov {Ω n : Type*} {ms : ι → Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] [Fintype n]
    [∀ j, Fintype (ms j)] [∀ j, DecidableEq (ms j)]
    (A Q : Matrix n n ℝ) (C : ∀ j, Matrix (ms j) n ℝ) (R : ∀ j, Matrix (ms j) (ms j) ℝ)
    (P : Matrix n n ℝ) {γ : ι → Ω → Bool} {lam : ι → ℝ}
    (hindep : iIndepFun γ μ) (hmeas : ∀ j, Measurable (γ j))
    (hprob : ∀ j, μ.real {s | γ j s = true} = lam j) : (Matrix.of fun a b ↦
      ∫ s, packetKalmanCovStep A Q C R P (Finset.univ.filter fun j ↦ γ j s = true) a b ∂μ) =
      expectedErrorCov A Q C R P lam := by
  let S : Finset ι → Set Ω := fun ω ↦ {s | (Finset.univ.filter fun j ↦ γ j s = true) = ω}
  have hS_meas : ∀ ω : Finset ι, MeasurableSet (S ω) := fun ω ↦ by
    have heq : S ω = (⋂ j ∈ ω, {s | γ j s = true}) ∩
        (⋂ j ∈ Finset.univ \ ω, {s | γ j s = false}) := by
      ext s; simp only [S, Set.mem_ofPred_eq, Finset.ext_iff, Finset.mem_filter, Finset.mem_univ,
        true_and, mem_inter_iff, mem_iInter, Finset.mem_sdiff]
      exact ⟨fun h ↦ ⟨fun j hj ↦ (h j).mpr hj, fun j hj ↦ by simpa using (h j).not.mpr hj⟩,
        fun ⟨h1, h2⟩ j ↦ by
          by_cases hj : j ∈ ω
          · exact ⟨fun _ ↦ hj, fun _ ↦ h1 j hj⟩
          · exact ⟨fun ht ↦ False.elim (by have hf := h2 j hj; simp [ht] at hf),
              fun hm ↦ False.elim (hj hm)⟩⟩
    rw [heq]
    exact (Finset.measurableSet_biInter _ fun j _ ↦ hmeas j (MeasurableSet.singleton true)).inter
      (Finset.measurableSet_biInter _ fun j _ ↦ hmeas j (MeasurableSet.singleton false))
  ext a b
  have hdecomp : (fun s ↦ packetKalmanCovStep A Q C R P
      (Finset.univ.filter fun j ↦ γ j s = true) a b) = fun s ↦ ∑ ω : Finset ι,
        (S ω).indicator (fun _ ↦ packetKalmanCovStep A Q C R P ω a b) s := by
    ext s; rw [Finset.sum_eq_single (Finset.univ.filter fun j ↦ γ j s = true)]
    · simp [S]
    · intro ω _ hne; have hnot : s ∉ S ω := hne.symm; simp [S, hnot]
    · intro habs; exact False.elim (habs (Finset.mem_univ _))
  rw [Matrix.of_apply, hdecomp,
    integral_finsetSum Finset.univ fun ω _ ↦ (integrable_const _).indicator (hS_meas ω),
    expectedErrorCov_def, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  rw [integral_indicator_const _ (hS_meas ω),
    measureReal_activeSensors_eq_packetSubsetProb hindep hmeas hprob ω, Matrix.smul_apply]
end ActiveSensors
/-- Constructive existence of a probability measure on `ι → Bool` under which the coordinate
arrival indicators `fun j s ↦ s j` are mutually independent Bernoulli random variables with
prescribed arrival probabilities `lam : ι → ℝ` in `[0, 1]`. -/
theorem exists_bernoulliArrival_realization {ι : Type*} [Finite ι] {lam : ι → ℝ}
    (hlam : ∀ j, lam j ∈ Icc 0 1) : ∃ μ : Measure (ι → Bool), IsProbabilityMeasure μ ∧
      iIndepFun (fun j (s : ι → Bool) ↦ s j) μ ∧ (∀ j, Measurable (fun s : ι → Bool ↦ s j)) ∧
      ∀ j, μ.real {s | s j = true} = lam j := by
  cases nonempty_fintype ι
  let ν : ι → Measure Bool := fun j ↦ bernoulliMeasure true false ⟨lam j, hlam j⟩
  refine ⟨Measure.pi ν, inferInstance, ?_, fun j ↦ measurable_pi_apply j, fun j ↦ ?_⟩
  · simpa using iIndepFun_pi (μ := ν) (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id)
  · have hpres : MeasurePreserving (Function.eval j) (Measure.pi ν) (ν j) :=
      measurePreserving_eval ν j
    have heq : {s : ι → Bool | s j = true} = Function.eval j ⁻¹' ({true} : Set Bool) := rfl
    rw [heq, measureReal_def,
      hpres.measure_preimage (MeasurableSet.singleton true).nullMeasurableSet, ← measureReal_def]
    exact bernoulliMeasure_real_apply_of_mem_of_notMem (p := ⟨lam j, hlam j⟩)
      (MeasurableSet.singleton true) (mem_singleton true) (by simp)
end BernoulliBridge

/-! ### General `N`-Sensor Loewner Antitonicity and Spatial Objective -/
section GeneralMonotonicity
variable {ι n : Type*} {ms : ι → Type*} [Fintype ι] [DecidableEq ι] [Fintype n]
  [∀ j, Fintype (ms j)] [∀ j, DecidableEq (ms j)]
private lemma packetSubsetProb_erase_split (lam : ι → ℝ) (i₀ : ι) (p : ℝ)
    {ω : Finset ι} (hω : i₀ ∉ ω) : packetSubsetProb (Function.update lam i₀ p) ω =
      (1 - p) * ((∏ j ∈ ω, lam j) * ∏ j ∈ (Finset.univ.erase i₀) \ ω, (1 - lam j)) ∧
    packetSubsetProb (Function.update lam i₀ p) (insert i₀ ω) =
      p * ((∏ j ∈ ω, lam j) * ∏ j ∈ (Finset.univ.erase i₀) \ ω, (1 - lam j)) := by
  have hprod_in : ∏ j ∈ ω, Function.update lam i₀ p j = ∏ j ∈ ω, lam j :=
    Finset.prod_congr rfl fun j hj ↦ Function.update_of_ne (by rintro rfl; exact hω hj) p lam
  have hsdiff_no : Finset.univ \ ω = insert i₀ ((Finset.univ.erase i₀) \ ω) := by
    ext j
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_erase]
    by_cases hj : j = i₀
    · subst hj; exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ hω⟩
    · exact ⟨fun h ↦ Or.inr ⟨⟨hj, trivial⟩, h⟩, fun h ↦ (h.resolve_left hj).2⟩
  have hsdiff_ins : Finset.univ \ insert i₀ ω = (Finset.univ.erase i₀) \ ω := by
    ext j; simp [and_comm]
  have hprod_out : ∏ j ∈ (Finset.univ.erase i₀) \ ω, (1 - Function.update lam i₀ p j) =
      ∏ j ∈ (Finset.univ.erase i₀) \ ω, (1 - lam j) :=
    Finset.prod_congr rfl fun j hj ↦ by
      rw [Function.update_of_ne (Finset.mem_erase.mp (Finset.mem_sdiff.mp hj).1).1]
  constructor
  · rw [packetSubsetProb_def, hprod_in, hsdiff_no, Finset.prod_insert (by simp),
      Function.update_self, hprod_out]; ring
  · rw [packetSubsetProb_def, Finset.prod_insert hω, Function.update_self, hprod_in, hsdiff_ins,
      hprod_out]; ring
private lemma expectedErrorCov_eq_powerset_erase (A Q : Matrix n n ℝ)
    (C : ∀ j, Matrix (ms j) n ℝ) (R : ∀ j, Matrix (ms j) (ms j) ℝ) (P : Matrix n n ℝ)
    (lam : ι → ℝ) (i₀ : ι) (p : ℝ) : expectedErrorCov A Q C R P (Function.update lam i₀ p) =
      ∑ ω ∈ (Finset.univ.erase i₀).powerset,
        (((∏ j ∈ ω, lam j) * ∏ j ∈ (Finset.univ.erase i₀) \ ω, (1 - lam j)) •
          ((1 - p) • packetKalmanCovStep A Q C R P ω +
            p • packetKalmanCovStep A Q C R P (insert i₀ ω))) := by
  rw [expectedErrorCov_def]
  set F := fun ω : Finset ι ↦
    packetSubsetProb (Function.update lam i₀ p) ω • packetKalmanCovStep A Q C R P ω
  rw [show ∑ ω : Finset ι, F ω =
      ∑ ω ∈ Finset.univ.filter (fun ω : Finset ι ↦ i₀ ∉ ω), F ω +
        ∑ ω ∈ Finset.univ.filter (fun ω : Finset ι ↦ i₀ ∈ ω), F ω by
    rw [add_comm, Finset.sum_filter_add_sum_filter_not]]
  have hfilter_not : Finset.univ.filter (fun ω : Finset ι ↦ i₀ ∉ ω) =
      (Finset.univ.erase i₀).powerset := by ext ω; simp [Finset.subset_erase]
  have hbij : ∑ ω ∈ Finset.univ.filter (fun ω : Finset ι ↦ i₀ ∈ ω), F ω =
      ∑ ω ∈ (Finset.univ.erase i₀).powerset, F (insert i₀ ω) := by
    symm
    refine Finset.sum_bij (fun ω _ ↦ insert i₀ ω) (fun _ _ ↦ by simp)
      (fun ω₁ hω₁ ω₂ hω₂ heq ↦ ?_) (fun ω hω ↦ ?_) (fun _ _ ↦ rfl)
    · have h1 := (Finset.subset_erase.mp (Finset.mem_powerset.mp hω₁)).2
      have h2 := (Finset.subset_erase.mp (Finset.mem_powerset.mp hω₂)).2
      simpa [Finset.erase_insert h1, Finset.erase_insert h2] using
        congrArg (fun s ↦ s.erase i₀) heq
    · exact ⟨ω.erase i₀, Finset.mem_powerset.mpr
        (Finset.erase_subset_erase i₀ (Finset.subset_univ ω)),
        Finset.insert_erase (Finset.mem_filter.mp hω).2⟩
  rw [hfilter_not, hbij, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ω hω ↦ ?_
  obtain ⟨hp0, hp1⟩ := packetSubsetProb_erase_split lam i₀ p
    (Finset.subset_erase.mp (Finset.mem_powerset.mp hω)).2
  dsimp only [F]; rw [hp0, hp1, smul_add, smul_smul, smul_smul, mul_comm ((∏ j ∈ ω, lam j) * _),
    mul_comm ((∏ j ∈ ω, lam j) * _)]
private lemma expectedErrorCov_update_antitone (A Q : Matrix n n ℝ)
    (C : ∀ j, Matrix (ms j) n ℝ) {R : ∀ j, Matrix (ms j) (ms j) ℝ} {P : Matrix n n ℝ}
    (hP : P.PosSemidef) (hR : ∀ j, (R j).PosDef) {lam : ι → ℝ}
    (hlam : ∀ j, lam j ∈ Icc 0 1) (i₀ : ι) {p₁ p₂ : ℝ} (hp : p₁ ≤ p₂) :
    expectedErrorCov A Q C R P (Function.update lam i₀ p₂) ≤
      expectedErrorCov A Q C R P (Function.update lam i₀ p₁) := by
  rw [expectedErrorCov_eq_powerset_erase A Q C R P lam i₀ p₂,
    expectedErrorCov_eq_powerset_erase A Q C R P lam i₀ p₁, Matrix.le_iff, ← Finset.sum_sub_distrib]
  refine Matrix.posSemidef_sum _ fun ω _ ↦ ?_
  have hw_nn : 0 ≤ (∏ j ∈ ω, lam j) * ∏ j ∈ (Finset.univ.erase i₀) \ ω, (1 - lam j) :=
    mul_nonneg (Finset.prod_nonneg fun j _ ↦ (hlam j).1)
      (Finset.prod_nonneg fun j _ ↦ sub_nonneg.mpr (hlam j).2)
  have hmono := packetKalmanCovStep_mono_subset A Q C hP hR (Finset.subset_insert i₀ ω)
  have hdiff : ((1 - p₁) • packetKalmanCovStep A Q C R P ω +
        p₁ • packetKalmanCovStep A Q C R P (insert i₀ ω)) -
      ((1 - p₂) • packetKalmanCovStep A Q C R P ω +
        p₂ • packetKalmanCovStep A Q C R P (insert i₀ ω)) =
      (p₂ - p₁) • (packetKalmanCovStep A Q C R P ω -
        packetKalmanCovStep A Q C R P (insert i₀ ω)) := by
    ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  rw [← smul_sub, hdiff]; exact ((Matrix.le_iff.mp hmono).smul (sub_nonneg.mpr hp)).smul hw_nn
/-- General `N`-sensor Loewner antitonicity of `expectedErrorCov`: for any finite sensor index set
`ι`, increasing packet-arrival probabilities coordinatewise within `[0, 1]` decreases (or preserves)
the conditional expected one-step error covariance in Loewner order when `P` is positive
semidefinite and every sensor noise covariance `R j` is positive definite. -/
theorem expectedErrorCov_antitone (A Q : Matrix n n ℝ) (C : ∀ j, Matrix (ms j) n ℝ)
    {R : ∀ j, Matrix (ms j) (ms j) ℝ} {P : Matrix n n ℝ} (hP : P.PosSemidef)
    (hR : ∀ j, (R j).PosDef) {lam₁ lam₂ : ι → ℝ}
    (hlam₁ : ∀ j, lam₁ j ∈ Icc 0 1) (hlam₂ : ∀ j, lam₂ j ∈ Icc 0 1)
    (hle : ∀ j, lam₁ j ≤ lam₂ j) :
    expectedErrorCov A Q C R P lam₂ ≤ expectedErrorCov A Q C R P lam₁ := by
  suffices h : ∀ (S : Finset ι) (l : ι → ℝ),
      (∀ j, l j ∈ Icc 0 1) → (∀ j, l j ≤ lam₂ j) → (∀ j ∉ S, l j = lam₂ j) →
      expectedErrorCov A Q C R P lam₂ ≤ expectedErrorCov A Q C R P l by
    exact h Finset.univ lam₁ hlam₁ hle fun j hj ↦ False.elim (hj (Finset.mem_univ j))
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro l _ _ hEq; rw [show l = lam₂ from funext fun j ↦ hEq j (Finset.notMem_empty j)]
  | insert i₀ S _ ih =>
    intro l hl_mem hl_le hl_eq
    let l' := Function.update l i₀ (lam₂ i₀)
    have hl'_mem : ∀ j, l' j ∈ Icc 0 1 := fun j ↦ by
      by_cases hj : j = i₀
      · subst hj; simpa [l'] using hlam₂ j
      · simpa [l', hj] using hl_mem j
    have hl'_le : ∀ j, l' j ≤ lam₂ j := fun j ↦ by
      by_cases hj : j = i₀
      · subst hj; simp [l']
      · simpa [l', hj] using hl_le j
    have hl'_eq : ∀ j ∉ S, l' j = lam₂ j := fun j hj ↦ by
      by_cases hji : j = i₀
      · subst hji; simp [l']
      · simp [l', hji, hl_eq j (by simp [hji, hj])]
    have hstep1 := ih l' hl'_mem hl'_le hl'_eq
    have hstep2 : expectedErrorCov A Q C R P l' ≤ expectedErrorCov A Q C R P l := by
      conv_rhs => rw [← Function.update_eq_self i₀ l]
      exact expectedErrorCov_update_antitone A Q C hP hR hl_mem i₀ (hl_le i₀)
    exact hstep1.trans hstep2
/-- Spatial conditional expected error covariance `E[P_{k+1} | P_k]` as a function of base-station
location `x : E` in a pseudometric space, given sensor positions `s : ι → E` and distance-arrival
probability profile `f : ℝ → ℝ` (`λ_j(x) = f(dist x (s j))`). -/
noncomputable def spatialExpectedErrorCov {E : Type*} [PseudoMetricSpace E]
    (A Q : Matrix n n ℝ) (C : ∀ j, Matrix (ms j) n ℝ) (R : ∀ j, Matrix (ms j) (ms j) ℝ)
    (P : Matrix n n ℝ) (s : ι → E) (f : ℝ → ℝ) (x : E) : Matrix n n ℝ :=
  expectedErrorCov A Q C R P (fun j ↦ f (dist x (s j)))
/-- Definitional expansion of `spatialExpectedErrorCov`. -/
lemma spatialExpectedErrorCov_def {E : Type*} [PseudoMetricSpace E]
    (A Q : Matrix n n ℝ) (C : ∀ j, Matrix (ms j) n ℝ) (R : ∀ j, Matrix (ms j) (ms j) ℝ)
    (P : Matrix n n ℝ) (s : ι → E) (f : ℝ → ℝ) (x : E) : spatialExpectedErrorCov A Q C R P s f x =
      expectedErrorCov A Q C R P (fun j ↦ f (dist x (s j))) := rfl
@[simp, grind =] lemma spatialExpectedErrorCov_apply {E : Type*} [PseudoMetricSpace E]
    (A Q : Matrix n n ℝ) (C : ∀ j, Matrix (ms j) n ℝ) (R : ∀ j, Matrix (ms j) (ms j) ℝ)
    (P : Matrix n n ℝ) (s : ι → E) (f : ℝ → ℝ) (x : E) (a b : n) :
    spatialExpectedErrorCov A Q C R P s f x a b =
      expectedErrorCov A Q C R P (fun j ↦ f (dist x (s j))) a b := rfl
/-- One-dimensional collinear two-sensor bridge: for sensors at `![0, 1] : Fin 2 → ℝ`,
`spatialExpectedErrorCov` evaluates `expectedErrorCov` at arrival vector `![f |x|, f |x - 1|]`. -/
theorem spatialExpectedErrorCov_collinear_fin_two {ms : Fin 2 → Type*} [∀ j, Fintype (ms j)]
    [∀ j, DecidableEq (ms j)] (A Q : Matrix n n ℝ) (C : ∀ j, Matrix (ms j) n ℝ)
    (R : ∀ j, Matrix (ms j) (ms j) ℝ) (P : Matrix n n ℝ) (f : ℝ → ℝ) (x : ℝ) :
    spatialExpectedErrorCov A Q C R P (![0, 1] : Fin 2 → ℝ) f x =
      expectedErrorCov A Q C R P ![f |x|, f |x - 1|] := by
  rw [spatialExpectedErrorCov_def]; congr 1; ext j; fin_cases j <;> simp [Real.dist_eq]
end GeneralMonotonicity

/-! ### Exponential Arrival Profile and Regularity -/
section ExpArrivalProfile
/-- Exponential distance-dependent packet-arrival probability profile $f(d) = e^{-d}$. -/
noncomputable def expArrivalProfile (d : ℝ) : ℝ := Real.exp (-d)
/-- Definitional expansion of `expArrivalProfile`. -/
lemma expArrivalProfile_def (d : ℝ) : expArrivalProfile d = Real.exp (-d) := rfl
@[simp, grind =] lemma expArrivalProfile_apply (d : ℝ) : expArrivalProfile d = Real.exp (-d) := rfl
/-- At zero distance, `expArrivalProfile 0 = 1`. -/
lemma expArrivalProfile_zero : expArrivalProfile 0 = 1 := by simp
/-- `expArrivalProfile` maps nonnegative distances `[0, ∞)` into `[0, 1]`. -/
theorem mapsTo_expArrivalProfile_Ici : MapsTo expArrivalProfile (Ici 0) (Icc 0 1) :=
  fun d hd ↦ ⟨(Real.exp_pos (-d)).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr hd)⟩
/-- `expArrivalProfile` maps `[0, 1]` into `[0, 1]`. -/
theorem mapsTo_expArrivalProfile_Icc : MapsTo expArrivalProfile (Icc 0 1) (Icc 0 1) :=
  mapsTo_expArrivalProfile_Ici.mono_left Icc_subset_Ici_self
/-- `expArrivalProfile` is strictly decreasing on `[0, ∞)`. -/
theorem strictAntiOn_expArrivalProfile_Ici : StrictAntiOn expArrivalProfile (Ici 0) :=
  fun _ _ _ _ hxy ↦ Real.exp_lt_exp.mpr (neg_lt_neg hxy)
/-- `expArrivalProfile` is antitone on `[0, ∞)`. -/
theorem antitoneOn_expArrivalProfile_Ici : AntitoneOn expArrivalProfile (Ici 0) :=
  strictAntiOn_expArrivalProfile_Ici.antitoneOn
/-- `expArrivalProfile` is antitone on `[0, 1]`. -/
theorem antitoneOn_expArrivalProfile_Icc : AntitoneOn expArrivalProfile (Icc 0 1) :=
  antitoneOn_expArrivalProfile_Ici.mono Icc_subset_Ici_self
/-- `expArrivalProfile` is convex on `[0, ∞)`. -/
theorem convexOn_expArrivalProfile_Ici : ConvexOn ℝ (Ici 0) expArrivalProfile := by
  refine ⟨convex_Ici 0, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hlin : -(a • x + b • y) = a • (-x) + b • (-y) := by simp only [smul_eq_mul]; ring
  rw [expArrivalProfile_def, expArrivalProfile_def, expArrivalProfile_def, hlin]
  exact convexOn_exp.2 (mem_univ _) (mem_univ _) ha hb hab
/-- `expArrivalProfile` is convex on `[0, 1]`. -/
theorem convexOn_expArrivalProfile_Icc : ConvexOn ℝ (Icc 0 1) expArrivalProfile :=
  convexOn_expArrivalProfile_Ici.subset Icc_subset_Ici_self (convex_Icc 0 1)
private lemma hasDerivAt_exp_neg (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-x)) x :=
  (mul_neg_one (Real.exp (-x))) ▸ (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_id x).neg
private lemma hasDerivWithinAt_expArrivalProfile_Icc {x : ℝ} :
    HasDerivWithinAt expArrivalProfile (-Real.exp (-x)) (Icc 0 1) x :=
  (hasDerivAt_exp_neg x).hasDerivWithinAt
/-- `expArrivalProfile` is differentiable within `[0, 1]`. -/
theorem differentiableOn_expArrivalProfile_Icc : DifferentiableOn ℝ expArrivalProfile (Icc 0 1) :=
  fun _ _ ↦ hasDerivWithinAt_expArrivalProfile_Icc.differentiableWithinAt
/-- The first derivative `derivWithin expArrivalProfile (Icc 0 1)` is differentiable within
`[0, 1]`. -/
theorem differentiableOn_derivWithin_expArrivalProfile_Icc :
    DifferentiableOn ℝ (derivWithin expArrivalProfile (Icc 0 1)) (Icc 0 1) := by
  have hderiv_eq : EqOn (derivWithin expArrivalProfile (Icc 0 1))
      (fun x ↦ -Real.exp (-x)) (Icc 0 1) :=
    fun x hx ↦ hasDerivWithinAt_expArrivalProfile_Icc.derivWithin (uniqueDiffOn_Icc_zero_one x hx)
  refine DifferentiableOn.congr ?_ hderiv_eq
  exact fun x _ ↦ (hasDerivAt_exp_neg x).neg.differentiableAt.differentiableWithinAt
end ExpArrivalProfile

/-! ### Two-State Schur-Stable Benchmark, Midpoint Comparison, and `Fin 2` Witnesses -/
section TwoStateExample
/-- Exact difference identity between midpoint placement ($d = 1 / 2$) and wired sensor placement
($d = 0$) for two homogeneous sensors under `expArrivalProfile`:
$J(1 / 2) - J(0) = (1 - e^{-1/2})^2 M_1$. -/
theorem expectedErrorCov_exp_half_sub_zero {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    (A Q : Matrix n n ℝ) (C : Matrix m n ℝ) {R : Matrix m m ℝ} {P : Matrix n n ℝ}
    (hP : P.PosSemidef) (hR : R.PosDef) : expectedErrorCov A Q (fun _ : Fin 2 ↦ C) (fun _ ↦ R) P
        ![expArrivalProfile (1 / 2), expArrivalProfile (1 - 1 / 2)] -
      expectedErrorCov A Q (fun _ : Fin 2 ↦ C) (fun _ ↦ R) P
        ![expArrivalProfile 0, expArrivalProfile (1 - 0)] =
      ((1 - Real.exp (-(1 / 2 : ℝ))) ^ 2) • homogSensorCovOne A C R P := by
  rw [expectedErrorCov_homog_eq A Q C hP hR expArrivalProfile (1 / 2),
    expectedErrorCov_homog_eq A Q C hP hR expArrivalProfile 0]
  have hsq : Real.exp (-(1 / 2 : ℝ)) * Real.exp (-(1 / 2 : ℝ)) = Real.exp (-1) := by
    rw [← Real.exp_add]; norm_num
  have hhalf : (1 - 1 / 2 : ℝ) = 1 / 2 := by norm_num
  ext i j; simp only [Matrix.sub_apply, homogExpectedCov_apply, expArrivalProfile_def, neg_zero,
    Real.exp_zero, sub_zero, one_mul, hhalf, Matrix.smul_apply, smul_eq_mul]
  linear_combination (homogSensorCovOne A C R P i j - homogSensorCovTwo A C R P i j) * hsq
/-- For any two-state homogeneous sensor system with $P \succeq 0$ and $R \succ 0$ under
`expArrivalProfile`, placing the base station at sensor `0` achieves a Loewner-smaller-or-equal
expected error covariance than placing it at the midpoint `1 / 2`. -/
theorem expectedErrorCov_exp_zero_le_half (A Q : Matrix (Fin 2) (Fin 2) ℝ)
    (C : Matrix (Fin 1) (Fin 2) ℝ) {R : Matrix (Fin 1) (Fin 1) ℝ}
    {P : Matrix (Fin 2) (Fin 2) ℝ} (hP : P.PosSemidef) (hR : R.PosDef) :
    expectedErrorCov A Q (fun _ : Fin 2 ↦ C) (fun _ ↦ R) P
        ![expArrivalProfile 0, expArrivalProfile (1 - 0)] ≤
      expectedErrorCov A Q (fun _ : Fin 2 ↦ C) (fun _ ↦ R) P
        ![expArrivalProfile (1 / 2), expArrivalProfile (1 - 1 / 2)] := by
  rw [Matrix.le_iff, expectedErrorCov_exp_half_sub_zero A Q C hP hR]
  exact (Matrix.nonneg_iff_posSemidef.mp (posSemidef_homogSensorCovOne A C hP hR)).smul
    (sq_nonneg _)
/-- Non-strict trace inequality comparing wired placement `d = 0` and midpoint placement `d = 1 / 2`
for any two-state homogeneous system under `expArrivalProfile`. -/
theorem trace_expectedErrorCov_exp_zero_le_half (A Q : Matrix (Fin 2) (Fin 2) ℝ)
    (C : Matrix (Fin 1) (Fin 2) ℝ) {R : Matrix (Fin 1) (Fin 1) ℝ}
    {P : Matrix (Fin 2) (Fin 2) ℝ} (hP : P.PosSemidef) (hR : R.PosDef) :
    (expectedErrorCov A Q (fun _ : Fin 2 ↦ C) (fun _ ↦ R) P
        ![expArrivalProfile 0, expArrivalProfile (1 - 0)]).trace ≤
      (expectedErrorCov A Q (fun _ : Fin 2 ↦ C) (fun _ ↦ R) P
        ![expArrivalProfile (1 / 2), expArrivalProfile (1 - 1 / 2)]).trace :=
  trace_le_of_le (expectedErrorCov_exp_zero_le_half A Q C hP hR)
/-- When `A * P * Cᵀ ≠ 0`, placing the base station at sensor `0` yields both a strictly unequal
Loewner-smaller expected error covariance and a strictly smaller trace than placing it at the
midpoint `1 / 2` under `expArrivalProfile`. -/
theorem trace_expectedErrorCov_exp_zero_lt_half (A Q : Matrix (Fin 2) (Fin 2) ℝ)
    (C : Matrix (Fin 1) (Fin 2) ℝ) {R : Matrix (Fin 1) (Fin 1) ℝ}
    {P : Matrix (Fin 2) (Fin 2) ℝ} (hP : P.PosSemidef) (hR : R.PosDef)
    (hAPC : A * P * Cᵀ ≠ 0) :
    let J := fun d : ℝ ↦ expectedErrorCov A Q (fun _ : Fin 2 ↦ C) (fun _ ↦ R) P
      ![expArrivalProfile d, expArrivalProfile (1 - d)]
    J 0 ≤ J (1 / 2) ∧ J 0 ≠ J (1 / 2) ∧ (J 0).trace < (J (1 / 2)).trace := by
  intro J
  have hle : J 0 ≤ J (1 / 2) := expectedErrorCov_exp_zero_le_half A Q C hP hR
  have hne : J 0 ≠ J (1 / 2) := by
    intro heq
    have hsub : J (1 / 2) - J 0 = 0 := sub_eq_zero.mpr heq.symm
    rw [expectedErrorCov_exp_half_sub_zero A Q C hP hR] at hsub
    have hexp_lt : Real.exp (-(1 / 2 : ℝ)) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    have hc_ne : (1 - Real.exp (-(1 / 2 : ℝ))) ^ 2 ≠ 0 :=
      pow_ne_zero 2 (sub_ne_zero.mpr hexp_lt.ne')
    have hM1_zero : homogSensorCovOne A C R P = 0 := (smul_eq_zero.mp hsub).resolve_left hc_ne
    have hM1_eq : homogSensorCovOne A C R P = scalarSensorCovOne A C R P := by ext i j; simp
    rw [hM1_eq, scalarSensorCovOne_eq_smul A C hP hR] at hM1_zero
    have hden_pos : 0 < scalarPriorObsCov C P 0 0 + R 0 0 :=
      add_pos_of_nonneg_of_pos (scalarPriorObsCov_zero_zero_nonneg C hP)
        (scalarMatrix_posDef_iff.mp hR)
    have hGram_zero : A * P * Cᵀ * C * P * Aᵀ = 0 :=
      (smul_eq_zero.mp hM1_zero).resolve_left (one_div_ne_zero hden_pos.ne')
    apply hAPC
    ext i j; fin_cases j
    have hdiag := congr_fun (congr_fun hGram_zero i) i
    have hGram_eq : (A * P * Cᵀ * C * P * Aᵀ) i i = ((A * P * Cᵀ) i 0) ^ 2 := by
      have hsym : (C * P * Aᵀ) 0 i = (A * P * Cᵀ) i 0 := by
        have ht : (A * P * Cᵀ)ᵀ = C * P * Aᵀ := by
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose,
            hP.isHermitian.isSymm.eq, Matrix.mul_assoc]
        exact (congr_fun (congr_fun ht 0) i).symm
      rw [show A * P * Cᵀ * C * P * Aᵀ = (A * P * Cᵀ) * (C * P * Aᵀ) by simp [Matrix.mul_assoc],
        Matrix.mul_apply, Fin.sum_univ_one, hsym, sq]
    rw [hGram_eq, Matrix.zero_apply] at hdiag; exact sq_eq_zero_iff.mp hdiag
  exact ⟨hle, hne, trace_lt_of_le_of_ne hle hne⟩
/-- Concrete non-degenerate upper-triangular Schur-stable `2 × 2` state-transition matrix
$\begin{bmatrix} 1/2 & 1/4 \\ 0 & 1/3 \end{bmatrix}$ with eigenvalues $1 / 2$ and $1 / 3$ strictly
inside the unit circle. -/
noncomputable def exampleTwoStateA : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![1 / 2, 1 / 4], ![0, 1 / 3]]
/-- Definitional expansion of `exampleTwoStateA`. -/
lemma exampleTwoStateA_def :
    exampleTwoStateA = Matrix.of ![![1 / 2, 1 / 4], ![0, 1 / 3]] := rfl
@[simp, grind =] lemma exampleTwoStateA_apply (i j : Fin 2) :
    exampleTwoStateA i j = (![![1 / 2, 1 / 4], ![0, 1 / 3]] : Fin 2 → Fin 2 → ℝ) i j := rfl
/-- Concrete row observation matrix $\begin{bmatrix} 1 & 1 \end{bmatrix}$ in
$\mathbb{R}^{1 \times 2}$ coupling both state coordinates. -/
def exampleTwoStateC : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 1]]
/-- Definitional expansion of `exampleTwoStateC`. -/
lemma exampleTwoStateC_def : exampleTwoStateC = Matrix.of ![![1, 1]] := rfl
@[simp, grind =] lemma exampleTwoStateC_apply (i : Fin 1) (j : Fin 2) :
    exampleTwoStateC i j = (![![1, 1]] : Fin 1 → Fin 2 → ℝ) i j := rfl
/-- Every complex eigenvalue in the spectrum of `exampleTwoStateA` (viewed over `ℂ`) lies strictly
inside the unit circle (`‖μ‖ < 1`). -/
theorem norm_lt_one_of_mem_spectrum_exampleTwoStateA {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ (exampleTwoStateA.map (algebraMap ℝ ℂ))) : ‖μ‖ < 1 := by
  let Aℂ := exampleTwoStateA.map (algebraMap ℝ ℂ)
  have htri : Aℂ.IsUpperTriangular := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [Aℂ, exampleTwoStateA_apply]
  have hchar : Aℂ.charpoly = (Polynomial.X - Polynomial.C (1 / 2 : ℂ)) *
      (Polynomial.X - Polynomial.C (1 / 3 : ℂ)) := by
    rw [Matrix.charpoly_of_isUpperTriangular Aℂ htri, Fin.prod_univ_two]
    simp [Aℂ, exampleTwoStateA_apply]
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def, hchar,
    Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, mul_eq_zero, sub_eq_zero,
    sub_eq_zero] at hμ
  rcases hμ with rfl | rfl <;> norm_num
private lemma exampleTwoStateA_mul_one_mul_C_transpose_ne_zero :
    exampleTwoStateA * (1 : Matrix (Fin 2) (Fin 2) ℝ) * exampleTwoStateCᵀ ≠ 0 := by
  intro h
  have h00 := congr_fun (congr_fun h 0) 0
  simp [Matrix.mul_apply, Fin.sum_univ_two, exampleTwoStateA_apply, exampleTwoStateC_apply] at h00
  norm_num at h00
/-- Joint intended-domain non-vacuity on `n = Fin 2` for `exampleTwoStateA` and `exampleTwoStateC`
with `P = 1`, `Q = 1`, `R₁ = [[2]]`, `R₂ = [[1]]`, and `f = expArrivalProfile`: all eigenvalues of
`exampleTwoStateA` satisfy `‖μ‖ < 1`, `R₂ ≤ R₁` with `R₁ ≠ R₂`, homogeneous Loewner concavity and
endpoint optimality hold with strict midpoint trace gap `(J 0).trace < (J (1 / 2)).trace`, and
heterogeneous scalar subadditivity `M₀ - M₁ - M₂ ≤ 0`, Loewner concavity, and second-sensor
optimality `IsLeast ... (J_het 1)` all hold simultaneously. -/
theorem exampleTwoState_joint_nonvacuity :
    let A := exampleTwoStateA; let C := exampleTwoStateC
    let P : Matrix (Fin 2) (Fin 2) ℝ := 1; let Q : Matrix (Fin 2) (Fin 2) ℝ := 1
    let R₁ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![2]]; let R₂ : Matrix (Fin 1) (Fin 1) ℝ := 1
    let f := expArrivalProfile
    let J_hom := fun d : ℝ ↦
      expectedErrorCov A Q (fun _ : Fin 2 ↦ C) (fun _ ↦ R₂) P ![f d, f (1 - d)]
    let J_het := fun d : ℝ ↦
      expectedErrorCov A Q (fun _ : Fin 2 ↦ C) ![R₁, R₂] P ![f d, f (1 - d)]
    (∀ μ ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ)), ‖μ‖ < 1) ∧
      P.PosDef ∧ Q.PosDef ∧ R₁.PosDef ∧ R₂.PosDef ∧ R₂ ≤ R₁ ∧ R₁ ≠ R₂ ∧
      ConcaveOn ℝ (Icc 0 1) J_hom ∧ IsLeast (J_hom '' Icc 0 1) (J_hom 0) ∧
      (J_hom 0).trace < (J_hom (1 / 2)).trace ∧
      scalarSensorCovBoth A C R₁ R₂ P - scalarSensorCovOne A C R₁ P -
        scalarSensorCovTwo A C R₂ P ≤ 0 ∧ ConcaveOn ℝ (Icc 0 1) J_het ∧
      IsLeast (J_het '' Icc 0 1) (J_het 1) := by
  intro A C P Q R₁ R₂ f J_hom J_het
  have hP : P.PosDef := Matrix.PosDef.one; have hQ : Q.PosDef := Matrix.PosDef.one
  have hR₁ : R₁.PosDef := scalarMatrix_posDef_iff.mpr (by norm_num [R₁])
  have hR₂ : R₂.PosDef := Matrix.PosDef.one
  have hR₂₁ : R₂ ≤ R₁ := scalarMatrix_le_iff.mpr (by norm_num [R₁, R₂])
  have hR_ne : R₁ ≠ R₂ := fun h ↦ by have h0 := congr_fun (congr_fun h 0) 0; norm_num [R₁, R₂] at h0
  exact ⟨fun _ hμ ↦ norm_lt_one_of_mem_spectrum_exampleTwoStateA hμ,
    hP, hQ, hR₁, hR₂, hR₂₁, hR_ne,
    concaveOn_expectedErrorCov_homog_of_deriv2 A Q C hP.posSemidef hR₂
      mapsTo_expArrivalProfile_Icc differentiableOn_expArrivalProfile_Icc
      differentiableOn_derivWithin_expArrivalProfile_Icc convexOn_expArrivalProfile_Icc
      antitoneOn_expArrivalProfile_Icc expArrivalProfile_zero,
    (isLeast_expectedErrorCov_homog_zero_and_one_of_deriv2 A Q C hP.posSemidef hR₂
      mapsTo_expArrivalProfile_Icc differentiableOn_expArrivalProfile_Icc
      differentiableOn_derivWithin_expArrivalProfile_Icc convexOn_expArrivalProfile_Icc
      antitoneOn_expArrivalProfile_Icc expArrivalProfile_zero).1,
    (trace_expectedErrorCov_exp_zero_lt_half A Q C hP.posSemidef hR₂
      exampleTwoStateA_mul_one_mul_C_transpose_ne_zero).2.2,
    scalarSensorCovBoth_sub_le_zero A C hP.posSemidef hR₁ hR₂,
    concaveOn_expectedErrorCov_scalar_of_deriv2 A Q C hP.posSemidef hR₁ hR₂
      mapsTo_expArrivalProfile_Icc differentiableOn_expArrivalProfile_Icc
      differentiableOn_derivWithin_expArrivalProfile_Icc convexOn_expArrivalProfile_Icc
      antitoneOn_expArrivalProfile_Icc expArrivalProfile_zero,
    isLeast_expectedErrorCov_scalar_one_of_le_of_deriv2 A Q C hP.posSemidef hR₁ hR₂ hR₂₁
      mapsTo_expArrivalProfile_Icc differentiableOn_expArrivalProfile_Icc
      differentiableOn_derivWithin_expArrivalProfile_Icc convexOn_expArrivalProfile_Icc
      antitoneOn_expArrivalProfile_Icc expArrivalProfile_zero⟩
/-- Two-dimensional (`n = Fin 2`, `m = Fin 2`) positive-definite counterexample showing that under
`expArrivalProfile` at `d = 0`, `expectedErrorCov` is strictly unequal to the formula with `M₁` and
`M₂` interchanged. -/
theorem homogExpectedCov_ne_swapped_fin_two_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := 1; let Q : Matrix (Fin 2) (Fin 2) ℝ := 1
    let P : Matrix (Fin 2) (Fin 2) ℝ := 1; let C : Matrix (Fin 2) (Fin 2) ℝ := 1
    let R : Matrix (Fin 2) (Fin 2) ℝ := 1; let f := expArrivalProfile; let d : ℝ := 0
    d ∈ Icc (0 : ℝ) 1 ∧ P.PosDef ∧ Q.PosDef ∧ R.PosDef ∧ IsUnit A ∧ C ≠ 0 ∧
      MapsTo f (Icc 0 1) (Icc 0 1) ∧ ConvexOn ℝ (Icc 0 1) f ∧ AntitoneOn f (Icc 0 1) ∧ f 0 = 1 ∧
      expectedErrorCov A Q (fun _ : Fin 2 ↦ C) (fun _ ↦ R) P ![f d, f (1 - d)] ≠
        homogPriorStepCov A Q P - (f d * f (1 - d)) • homogSensorCovOne A C R P -
          (f d - 2 * f d * f (1 - d) + f (1 - d)) • homogSensorCovTwo A C R P := by
  intro A Q P C R f d
  have hP : P.PosDef := Matrix.PosDef.one; have hQ : Q.PosDef := Matrix.PosDef.one
  have hR : R.PosDef := Matrix.PosDef.one
  have hC : C ≠ 0 := fun h ↦ by have h0 := congr_fun (congr_fun h 0) 0; norm_num [C] at h0
  refine ⟨left_mem_Icc.mpr zero_le_one, hP, hQ, hR, isUnit_one, hC,
    mapsTo_expArrivalProfile_Icc, convexOn_expArrivalProfile_Icc,
    antitoneOn_expArrivalProfile_Icc, expArrivalProfile_zero, ?_⟩
  rw [expectedErrorCov_homog_eq A Q C hP.posSemidef hR f d]
  intro hEq
  have hEntry := congr_fun (congr_fun hEq 0) 0
  have hInv1 : ((1 : Matrix (Fin 2) (Fin 2) ℝ) + 1)⁻¹ =
      (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    apply Matrix.inv_eq_right_inv
    rw [← two_smul ℝ (1 : Matrix (Fin 2) (Fin 2) ℝ), Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, smul_smul]; norm_num
  have hInv2 : ((1 : Matrix (Fin 2) (Fin 2) ℝ) + (1 / 2 : ℝ) • 1)⁻¹ =
      (2 / 3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    apply Matrix.inv_eq_right_inv
    have h32 : (1 : Matrix (Fin 2) (Fin 2) ℝ) + (1 / 2 : ℝ) • 1 =
        (3 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      nth_rw 1 [← one_smul ℝ (1 : Matrix (Fin 2) (Fin 2) ℝ)]; rw [← add_smul]; norm_num
    rw [h32, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]; norm_num
  have hM1 : homogSensorCovOne A C R P 0 0 = 1 / 2 := by
    have hMat : homogSensorCovOne A C R P = (1 / 2 : ℝ) • 1 := by
      rw [homogSensorCovOne_def]
      simp only [A, C, R, P, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one, hInv1]
    simpa using congr_fun (congr_fun hMat 0) 0
  have hM2 : homogSensorCovTwo A C R P 0 0 = 2 / 3 := by
    have hMat : homogSensorCovTwo A C R P = (2 / 3 : ℝ) • 1 := by
      rw [homogSensorCovTwo_def]
      simp only [A, C, R, P, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one, hInv2]
    simpa using congr_fun (congr_fun hMat 0) 0
  have hS : homogPriorStepCov A Q P 0 0 = 2 := by
    simp only [homogPriorStepCov_apply, A, Q, P, Matrix.transpose_one, Matrix.mul_one,
      Matrix.add_apply, Matrix.one_apply_eq]; norm_num
  simp only [homogExpectedCov_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, d, sub_zero,
    f, expArrivalProfile_zero, hS, hM1, hM2] at hEntry
  have hexp_neg1 : expArrivalProfile 1 = 1 / 2 := by linarith
  have hexp1 : Real.exp 1 = 2 := by
    have hprod : Real.exp 1 * Real.exp (-1) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [expArrivalProfile_def] at hexp_neg1; rw [hexp_neg1] at hprod; linarith
  linarith [show (2 : ℝ) < Real.exp 1 by
    simpa only [one_add_one_eq_two] using Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
/-- Two-dimensional (`n = Fin 2`) Schur-stable heterogeneous counterexample with `exampleTwoStateA`,
`exampleTwoStateC`, `P = 1`, `Q = 1`, `R₁ = [[2]]`, and `R₂ = [[1]]` showing that
`M₀ - M₁ - M₂` is not positive semidefinite. -/
theorem not_posSemidef_scalarSensorCovBoth_sub_fin_two_witness :
    let A := exampleTwoStateA; let C := exampleTwoStateC
    let Q : Matrix (Fin 2) (Fin 2) ℝ := 1; let P : Matrix (Fin 2) (Fin 2) ℝ := 1
    let R₁ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![2]]; let R₂ : Matrix (Fin 1) (Fin 1) ℝ := 1
    (∀ μ ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ)), ‖μ‖ < 1) ∧
      P.PosDef ∧ Q.PosDef ∧ R₁.PosDef ∧ R₂.PosDef ∧ R₁ ≠ R₂ ∧ C ≠ 0 ∧
      ¬ (scalarSensorCovBoth A C R₁ R₂ P - scalarSensorCovOne A C R₁ P -
        scalarSensorCovTwo A C R₂ P).PosSemidef := by
  intro A C Q P R₁ R₂
  have hP : P.PosDef := Matrix.PosDef.one; have hQ : Q.PosDef := Matrix.PosDef.one
  have hR₁ : R₁.PosDef := scalarMatrix_posDef_iff.mpr (by norm_num [R₁])
  have hR₂ : R₂.PosDef := Matrix.PosDef.one
  have hR_ne : R₁ ≠ R₂ := fun h ↦ by have h0 := congr_fun (congr_fun h 0) 0; norm_num [R₁, R₂] at h0
  have hC_ne : C ≠ 0 := fun h ↦ by
    have h0 := congr_fun (congr_fun h 0) 0; norm_num [C, exampleTwoStateC_apply] at h0
  refine ⟨fun _ hμ ↦ norm_lt_one_of_mem_spectrum_exampleTwoStateA hμ,
    hP, hQ, hR₁, hR₂, hR_ne, hC_ne, fun hpsd ↦ ?_⟩
  have h00_nonneg : 0 ≤ (scalarSensorCovBoth A C R₁ R₂ P - scalarSensorCovOne A C R₁ P -
      scalarSensorCovTwo A C R₂ P) 0 0 := by
    have hq := (posSemidef_iff_isSymm_and_forall_dotProduct_mulVec_nonneg.mp hpsd).2
      (Pi.single 0 1)
    simpa [Matrix.mulVec_single, dotProduct_single] using hq
  rw [scalarSensorCovBoth_sub_eq_smul A C hP.posSemidef hR₁ hR₂] at h00_nonneg
  have ht : scalarPriorObsCov C P 0 0 = 2 := by
    simp [scalarPriorObsCov_apply, C, P, Matrix.mul_apply, Fin.sum_univ_two, exampleTwoStateC_apply]
    norm_num
  have hZ00 : (A * P * Cᵀ * C * P * Aᵀ) 0 0 = 9 / 16 := by
    simp [A, C, P, Matrix.mul_apply, Fin.sum_univ_two, exampleTwoStateA_apply,
      exampleTwoStateC_apply]
    norm_num
  simp only [Matrix.smul_apply, smul_eq_mul, ht, hZ00, R₁, R₂, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.one_apply_eq] at h00_nonneg
  norm_num at h00_nonneg
end TwoStateExample

/-! ### Planar Equilateral-Triangle Three-Sensor Counterexample -/
section EquilateralTriangle
/-- Planar coordinates in `EuclideanSpace ℝ (Fin 2)` of three sensors at the vertices of an
equilateral triangle of side length `1 / 2`: `(0, 0)`, `(1 / 2, 0)`, and `(1 / 4, √3 / 4)`. -/
noncomputable def equilateralSensors : Fin 3 → EuclideanSpace ℝ (Fin 2)
  | 0 => WithLp.toLp 2 ![0, 0]
  | 1 => WithLp.toLp 2 ![1 / 2, 0]
  | 2 => WithLp.toLp 2 ![1 / 4, Real.sqrt 3 / 4]
/-- Definitional expansion of `equilateralSensors`. -/
lemma equilateralSensors_def :
    equilateralSensors = fun i : Fin 3 ↦ match i with
      | 0 => WithLp.toLp 2 ![0, 0]
      | 1 => WithLp.toLp 2 ![1 / 2, 0]
      | 2 => WithLp.toLp 2 ![1 / 4, Real.sqrt 3 / 4] := rfl
@[simp, grind =]
lemma equilateralSensors_zero : equilateralSensors 0 = WithLp.toLp 2 ![0, 0] := rfl
@[simp, grind =]
lemma equilateralSensors_one : equilateralSensors 1 = WithLp.toLp 2 ![1 / 2, 0] := rfl
@[simp, grind =] lemma equilateralSensors_two :
    equilateralSensors 2 = WithLp.toLp 2 ![1 / 4, Real.sqrt 3 / 4] := rfl
/-- Centroid `(1 / 4, √3 / 12)` of `equilateralSensors` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def equilateralCentroid : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![1 / 4, Real.sqrt 3 / 12]
/-- Definitional expansion of `equilateralCentroid`. -/
lemma equilateralCentroid_def :
    equilateralCentroid = WithLp.toLp 2 ![1 / 4, Real.sqrt 3 / 12] := rfl
@[simp, grind =] lemma equilateralCentroid_ofLp_apply (k : Fin 2) :
    equilateralCentroid.ofLp k = (![1 / 4, Real.sqrt 3 / 12] : Fin 2 → ℝ) k := rfl
/-- Homogeneous scalar observation matrices `C_i = (3 / 5) • 1` (`0.6`) for the three-sensor
equilateral configuration. -/
noncomputable def equilateralObs : Fin 3 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ (3 / 5 : ℝ) • 1
/-- Definitional expansion of `equilateralObs`. -/
lemma equilateralObs_def : equilateralObs = fun _ : Fin 3 ↦ (3 / 5 : ℝ) • 1 := rfl
@[simp, grind =] lemma equilateralObs_apply (j : Fin 3) : equilateralObs j = (3 / 5 : ℝ) • 1 := rfl
/-- Unit measurement-noise covariances `R_i = 1` for the three-sensor equilateral configuration. -/
def equilateralNoise : Fin 3 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
/-- Definitional expansion of `equilateralNoise`. -/
lemma equilateralNoise_def : equilateralNoise = fun _ : Fin 3 ↦ 1 := rfl
@[simp, grind =] lemma equilateralNoise_apply (j : Fin 3) : equilateralNoise j = 1 := rfl
private lemma euclid_dist_sq_fin_two (x y : EuclideanSpace ℝ (Fin 2)) :
    dist x y ^ 2 = (x.ofLp 0 - y.ofLp 0) ^ 2 + (x.ofLp 1 - y.ofLp 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Fin.sum_univ_two]
  simp [Real.dist_eq]
/-- Every pair of distinct sensors in `equilateralSensors` has Euclidean distance `1 / 2`. -/
theorem dist_equilateralSensors_of_ne {i j : Fin 3} (hij : i ≠ j) :
    dist (equilateralSensors i) (equilateralSensors j) = 1 / 2 := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsq : dist (equilateralSensors i) (equilateralSensors j) ^ 2 = (1 / 2 : ℝ) ^ 2 := by
    fin_cases i <;> fin_cases j <;> try exact False.elim (hij rfl)
    all_goals
      rw [euclid_dist_sq_fin_two]
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, equilateralSensors_zero,
        equilateralSensors_one, equilateralSensors_two, WithLp.ofLp_toLp,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      nlinarith [hsq3]
  nlinarith [dist_nonneg (x := equilateralSensors i) (y := equilateralSensors j)]
/-- `equilateralCentroid` equals the arithmetic average `(1 / 3) • ∑ i, equilateralSensors i` of the
three vertices. -/
theorem equilateralCentroid_eq_average :
    (1 / 3 : ℝ) • ∑ i : Fin 3, equilateralSensors i = equilateralCentroid := by
  ext k; rw [Fin.sum_univ_three]
  fin_cases k <;>
    simp [equilateralSensors_zero, equilateralSensors_one, equilateralSensors_two,
      equilateralCentroid_def] <;> ring
/-- The Euclidean distance from `equilateralCentroid` to each vertex `equilateralSensors i` equals
`1 / (2 * Real.sqrt 3)`. -/
theorem dist_equilateralCentroid_sensor (i : Fin 3) :
    dist equilateralCentroid (equilateralSensors i) = 1 / (2 * Real.sqrt 3) := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hpos : 0 < 1 / (2 * Real.sqrt 3) := by positivity
  have hr_sq : (1 / (2 * Real.sqrt 3)) ^ 2 = 1 / 12 := by rw [div_pow, mul_pow, hsq3]; norm_num
  have hsq : dist equilateralCentroid (equilateralSensors i) ^ 2 =
      (1 / (2 * Real.sqrt 3)) ^ 2 := by
    rw [hr_sq, euclid_dist_sq_fin_two]; fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, equilateralCentroid_def,
        equilateralSensors_zero, equilateralSensors_one, equilateralSensors_two,
        WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
      nlinarith [hsq3]
  nlinarith [dist_nonneg (x := equilateralCentroid) (y := equilateralSensors i)]
/-- `equilateralCentroid` lies in the topological interior of the convex hull of the sensor set
`Set.range equilateralSensors`. -/
theorem equilateralCentroid_mem_interior_convexHull :
    equilateralCentroid ∈ interior (convexHull ℝ (Set.range equilateralSensors)) := by
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
  refine ⟨1 / 20, by norm_num, fun x hx ↦ ?_⟩
  rw [Metric.mem_ball] at hx
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt3_gt : (3 / 2 : ℝ) < Real.sqrt 3 := by nlinarith [hsq3]
  let dx : ℝ := x.ofLp 0 - 1 / 4
  let dy : ℝ := x.ofLp 1 - Real.sqrt 3 / 12
  have hdist_sq : dx ^ 2 + dy ^ 2 < (1 / 20 : ℝ) ^ 2 := by
    have heq : dist x equilateralCentroid ^ 2 = dx ^ 2 + dy ^ 2 := by
      rw [euclid_dist_sq_fin_two]; simp [dx, dy, equilateralCentroid_def]
    linarith [sq_lt_sq' (by linarith [dist_nonneg (x := x) (y := equilateralCentroid)]) hx]
  have hdx : |dx| ≤ 1 / 20 := by rw [abs_le]; constructor <;> nlinarith [sq_nonneg dy]
  have hdy : |dy| ≤ 1 / 20 := by rw [abs_le]; constructor <;> nlinarith [sq_nonneg dx]
  obtain ⟨hdx_lo, hdx_hi⟩ := abs_le.mp hdx
  let w₂ : ℝ := 1 / 3 + 4 / Real.sqrt 3 * dy
  let w₁ : ℝ := 1 / 3 + 2 * dx - 2 / Real.sqrt 3 * dy
  let w₀ : ℝ := 1 - w₁ - w₂
  let w : Fin 3 → ℝ := ![w₀, w₁, w₂]
  have hdy_div : |dy / Real.sqrt 3| ≤ 1 / 30 := by
    rw [abs_div, abs_of_pos hsqrt3_pos]
    calc |dy| / Real.sqrt 3 ≤ (1 / 20) / Real.sqrt 3 :=
          div_le_div_of_nonneg_right hdy hsqrt3_pos.le
      _ ≤ (1 / 20) / (3 / 2) := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsqrt3_gt.le
      _ = 1 / 30 := by norm_num
  obtain ⟨hdy_div_lo, hdy_div_hi⟩ := abs_le.mp hdy_div
  have hw₀_nn : 0 ≤ w₀ := by
    have heq : w₀ = 1 / 3 - 2 * dx - 2 * (dy / Real.sqrt 3) := by dsimp [w₀, w₁, w₂]; ring
    linarith
  have hw₁_nn : 0 ≤ w₁ := by
    have heq : w₁ = 1 / 3 + 2 * dx - 2 * (dy / Real.sqrt 3) := by dsimp [w₁]; ring
    linarith
  have hw₂_nn : 0 ≤ w₂ := by
    have heq : w₂ = 1 / 3 + 4 * (dy / Real.sqrt 3) := by dsimp [w₂]; ring
    linarith
  have hw_nonneg : ∀ i ∈ (Finset.univ : Finset (Fin 3)), 0 ≤ w i := by
    intro i _; fin_cases i; exacts [hw₀_nn, hw₁_nn, hw₂_nn]
  have hw_sum : ∑ i ∈ (Finset.univ : Finset (Fin 3)), w i = 1 := by
    rw [Fin.sum_univ_three]; dsimp [w, w₀]; ring
  have hx_eq : ∑ i ∈ (Finset.univ : Finset (Fin 3)), w i • equilateralSensors i = x := by
    ext k; rw [Fin.sum_univ_three]
    have hsqrt_ne : Real.sqrt 3 ≠ 0 := hsqrt3_pos.ne'
    fin_cases k
    · simp only [Fin.zero_eta, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, equilateralSensors_zero, equilateralSensors_one, equilateralSensors_two]
      dsimp [w, w₀, w₁, w₂, dx]; ring
    · simp only [Fin.mk_one, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, equilateralSensors_zero, equilateralSensors_one, equilateralSensors_two]
      dsimp [w, w₂, dy]; field_simp [hsqrt_ne]; nlinarith [hsq3]
  rw [← hx_eq]; exact (convex_convexHull ℝ (Set.range equilateralSensors)).sum_mem hw_nonneg hw_sum
    fun i _ ↦ subset_convexHull ℝ _ ⟨i, rfl⟩
/-- The convex hull of `Set.range equilateralSensors` has nonempty interior in
`EuclideanSpace ℝ (Fin 2)`. -/
theorem nonempty_interior_convexHull_equilateralSensors :
    (interior (convexHull ℝ (Set.range equilateralSensors))).Nonempty :=
  ⟨equilateralCentroid, equilateralCentroid_mem_interior_convexHull⟩
/-- Closed-form subset covariance reduction for `equilateralObs` (`C_i = 0.6`) and
`equilateralNoise` (`R_i = 1`) at unit prior covariance `P = 1`: for every sensor subset
`ω : Finset (Fin 3)`, `packetCovReduction A equilateralObs equilateralNoise 1 ω` equals
`((A 0 0)^2 * ((9 / 25 * ω.card) / (1 + 9 / 25 * ω.card))) • 1`. -/
theorem packetCovReduction_equilateral (A : Matrix (Fin 1) (Fin 1) ℝ) (ω : Finset (Fin 3)) :
    packetCovReduction A equilateralObs equilateralNoise 1 ω =
      ((A 0 0) ^ 2 * ((9 / 25 * (ω.card : ℝ)) / (1 + 9 / 25 * (ω.card : ℝ)))) •
        (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  rw [packetCovReduction_eq_quadratic]
  set F := subsetSensorObs equilateralObs ω
  set G := subsetSensorNoise equilateralNoise ω
  have hF_entry : ∀ jr : (j : {j : Fin 3 // j ∈ ω}) × Fin 1, F jr 0 = 3 / 5 := fun ⟨_, r⟩ ↦ by
    fin_cases r; simp [F, subsetSensorObs_apply, equilateralObs_apply]
  have hG_one : G = 1 := by
    ext ⟨j₁, r₁⟩ ⟨j₂, r₂⟩; fin_cases r₁; fin_cases r₂
    by_cases hj : j₁ = j₂
    · subst hj; simp [G]
    · have hne : (⟨j₁, 0⟩ : (j : {j : Fin 3 // j ∈ ω}) × Fin 1) ≠ ⟨j₂, 0⟩ :=
        fun h ↦ hj (congrArg Sigma.fst h)
      simp [G, subsetSensorNoise_apply_of_ne _ _ hj, hne]
  have hcard : (Fintype.card ((j : {j : Fin 3 // j ∈ ω}) × Fin 1) : ℝ) = (ω.card : ℝ) := by simp
  set c : ℝ := 1 + 9 / 25 * (ω.card : ℝ)
  have hc_pos : 0 < c := by dsimp [c]; positivity
  let M : Matrix ((j : {j : Fin 3 // j ∈ ω}) × Fin 1)
      ((j : {j : Fin 3 // j ∈ ω}) × Fin 1) ℝ :=
    1 - (1 / c) • (F * Fᵀ)
  have hFF_mul : (F * Fᵀ) * (F * Fᵀ) = (9 / 25 * (ω.card : ℝ)) • (F * Fᵀ) := by
    ext jr₁ jr₂
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_one, Matrix.smul_apply,
      smul_eq_mul, hF_entry, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, hcard]
    ring
  have hF1 : F * (1 : Matrix (Fin 1) (Fin 1) ℝ) = F := Matrix.mul_one F
  have hInv : (F * (1 : Matrix (Fin 1) (Fin 1) ℝ) * Fᵀ + G)⁻¹ = M := by
    rw [hF1, hG_one]
    apply Matrix.inv_eq_right_inv
    dsimp only [M]
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, Matrix.add_mul, Matrix.one_mul, hFF_mul]
    ext jr₁ jr₂
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul]
    have hcoeff : 1 + (-(1 / c) - 1 / c * (9 / 25 * (ω.card : ℝ))) = 0 := by
      have hc_ne : c ≠ 0 := hc_pos.ne'
      field_simp [hc_ne]; dsimp [c]; ring
    by_cases hjr : jr₁ = jr₂
    · subst hjr; simp only [↓reduceIte]; linear_combination (F * Fᵀ) jr₁ jr₁ * hcoeff
    · simp only [hjr, ↓reduceIte]; linear_combination (F * Fᵀ) jr₁ jr₂ * hcoeff
  have hFTF : (Fᵀ * F) 0 0 = 9 / 25 * (ω.card : ℝ) := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, hF_entry, Finset.sum_const,
      nsmul_eq_mul, Finset.card_univ, hcard]; ring
  have hquad : (Fᵀ * M * F) 0 0 = (9 / 25 * (ω.card : ℝ)) / c := by
    dsimp only [M]
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
    have h4 : (Fᵀ * (F * Fᵀ) * F) 0 0 = ((Fᵀ * F) 0 0) ^ 2 := by
      rw [show Fᵀ * (F * Fᵀ) * F = (Fᵀ * F) * (Fᵀ * F) by simp [Matrix.mul_assoc],
        Matrix.mul_apply, Fin.sum_univ_one, sq]
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, h4, hFTF]
    have hc_ne : c ≠ 0 := hc_pos.ne'
    field_simp [hc_ne]; dsimp [c]; ring
  rw [hInv]; ext i j; fin_cases i; fin_cases j
  have hassoc : A * (1 : Matrix (Fin 1) (Fin 1) ℝ) * Fᵀ * M * F *
      (1 : Matrix (Fin 1) (Fin 1) ℝ) * Aᵀ = A * (Fᵀ * M * F) * Aᵀ := by
    simp only [Matrix.mul_one, Matrix.mul_assoc]
  rw [hassoc]
  change (A * (Fᵀ * M * F) * Aᵀ) 0 0 =
    (A 0 0) ^ 2 * ((9 / 25 * (ω.card : ℝ)) / c) * (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0
  rw [Matrix.mul_apply, Fin.sum_univ_one, Matrix.mul_apply, Fin.sum_univ_one,
    Matrix.transpose_apply, Matrix.one_apply_eq, hquad]
  ring
private noncomputable def equilateralGainPoly (l : Fin 3 → ℝ) : ℝ :=
  (9 / 34 : ℝ) * (l 0 + l 1 + l 2) -
    (81 / 731 : ℝ) * (l 0 * l 1 + l 1 * l 2 + l 2 * l 0) + (2187 / 38012 : ℝ) * (l 0 * l 1 * l 2)
private lemma packetGainWeight_fin_three_eval (lam : Fin 3 → ℝ) :
    packetGainWeight lam {0} = lam 0 * ((1 - lam 1) * (1 - lam 2)) ∧
    packetGainWeight lam {1} = lam 1 * ((1 - lam 0) * (1 - lam 2)) ∧
    packetGainWeight lam {2} = lam 2 * ((1 - lam 0) * (1 - lam 1)) ∧
    packetGainWeight lam {0, 1} = (lam 0 * lam 1) * (1 - lam 2) ∧
    packetGainWeight lam {0, 2} = (lam 0 * lam 2) * (1 - lam 1) ∧
    packetGainWeight lam {1, 2} = (lam 1 * lam 2) * (1 - lam 0) ∧
    packetGainWeight lam {0, 1, 2} = lam 0 * (lam 1 * lam 2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [packetGainWeight_of_nonempty _ ⟨0, by decide⟩, packetSubsetProb_def,
      show (Finset.univ \ ({0} : Finset (Fin 3))) = {1, 2} by decide,
      Finset.prod_singleton, Finset.prod_pair (by decide)]
  · rw [packetGainWeight_of_nonempty _ ⟨1, by decide⟩, packetSubsetProb_def,
      show (Finset.univ \ ({1} : Finset (Fin 3))) = {0, 2} by decide,
      Finset.prod_singleton, Finset.prod_pair (by decide)]
  · rw [packetGainWeight_of_nonempty _ ⟨2, by decide⟩, packetSubsetProb_def,
      show (Finset.univ \ ({2} : Finset (Fin 3))) = {0, 1} by decide,
      Finset.prod_singleton, Finset.prod_pair (by decide)]
  · rw [packetGainWeight_of_nonempty _ ⟨0, by decide⟩, packetSubsetProb_def,
      show (Finset.univ \ ({0, 1} : Finset (Fin 3))) = {2} by decide,
      Finset.prod_pair (by decide), Finset.prod_singleton]
  · rw [packetGainWeight_of_nonempty _ ⟨0, by decide⟩, packetSubsetProb_def,
      show (Finset.univ \ ({0, 2} : Finset (Fin 3))) = {1} by decide,
      Finset.prod_pair (by decide), Finset.prod_singleton]
  · rw [packetGainWeight_of_nonempty _ ⟨1, by decide⟩, packetSubsetProb_def,
      show (Finset.univ \ ({1, 2} : Finset (Fin 3))) = {0} by decide,
      Finset.prod_pair (by decide), Finset.prod_singleton]
  · rw [packetGainWeight_of_nonempty _ ⟨0, by decide⟩, packetSubsetProb_def,
      show (Finset.univ \ ({0, 1, 2} : Finset (Fin 3))) = ∅ by decide,
      Finset.prod_empty, mul_one, Finset.prod_insert (by decide), Finset.prod_pair (by decide)]
private lemma expectedErrorCov_equilateral_apply (A Q : Matrix (Fin 1) (Fin 1) ℝ)
    (lam : Fin 3 → ℝ) : expectedErrorCov A Q equilateralObs equilateralNoise 1 lam 0 0 =
      (A 0 0) ^ 2 + Q 0 0 - (A 0 0) ^ 2 * equilateralGainPoly lam := by
  rw [expectedErrorCov_eq_sub_sum_packetGainWeight]
  obtain ⟨hp0, hp1, hp2, hp01, hp02, hp12, hp012⟩ := packetGainWeight_fin_three_eval lam
  have hsum : (∑ ω : Finset (Fin 3),
      packetGainWeight lam ω • packetCovReduction A equilateralObs equilateralNoise 1 ω) 0 0 =
      (A 0 0) ^ 2 * equilateralGainPoly lam := by
    simp_rw [packetCovReduction_equilateral, smul_smul, ← Finset.sum_smul]
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    rw [show (Finset.univ : Finset (Finset (Fin 3))) =
      {∅, {0}, {1}, {2}, {0, 1}, {0, 2}, {1, 2}, {0, 1, 2}} by decide]
    repeat rw [Finset.sum_insert (by decide)]
    rw [Finset.sum_singleton, packetGainWeight_empty, zero_mul, zero_add,
      show ({0} : Finset (Fin 3)).card = 1 by decide,
      show ({1} : Finset (Fin 3)).card = 1 by decide,
      show ({2} : Finset (Fin 3)).card = 1 by decide,
      show ({0, 1} : Finset (Fin 3)).card = 2 by decide,
      show ({0, 2} : Finset (Fin 3)).card = 2 by decide,
      show ({1, 2} : Finset (Fin 3)).card = 2 by decide,
      show ({0, 1, 2} : Finset (Fin 3)).card = 3 by decide,
      hp0, hp1, hp2, hp01, hp02, hp12, hp012, equilateralGainPoly]
    ring
  simp only [Matrix.sub_apply, Matrix.add_apply, hsum, Matrix.mul_one, Matrix.mul_apply,
    Fin.sum_univ_one, Matrix.transpose_apply]
  ring
private lemma equilateralGainPoly_mono {l₁ l₂ : Fin 3 → ℝ}
    (hl₁ : ∀ j, l₁ j ∈ Icc 0 1) (hl₂ : ∀ j, l₂ j ∈ Icc 0 1) (hle : ∀ j, l₁ j ≤ l₂ j) :
    equilateralGainPoly l₁ ≤ equilateralGainPoly l₂ := by
  have hcov := expectedErrorCov_antitone (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 equilateralObs
    (R := equilateralNoise) Matrix.PosDef.one.posSemidef (fun _ ↦ Matrix.PosDef.one) hl₁ hl₂ hle
  rw [scalarMatrix_le_iff, expectedErrorCov_equilateral_apply,
    expectedErrorCov_equilateral_apply] at hcov
  simp only [Matrix.one_apply_eq, Matrix.zero_apply, one_pow, add_zero, one_mul] at hcov; linarith
private lemma nonneg_of_deriv_nonneg_Ici (g g' : ℝ → ℝ) (hg0 : g 0 = 0)
    (hderiv : ∀ t, HasDerivAt g (g' t) t) (hnonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ g' t)
    {y : ℝ} (hy : 0 ≤ y) : 0 ≤ g y := by
  have hmono : MonotoneOn g (Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun t _ ↦ (hderiv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hderiv t).hasDerivWithinAt)
      (fun t ht ↦ hnonneg t (interior_subset ht))
  exact hg0 ▸ hmono (mem_Ici.mpr le_rfl) hy hy
private lemma exp_neg_taylor_bounds {y : ℝ} (hy : 0 ≤ y) :
    1 - y + y ^ 2 / 2 - y ^ 3 / 6 ≤ Real.exp (-y) ∧
      Real.exp (-y) ≤ 1 - y + y ^ 2 / 2 - y ^ 3 / 6 + y ^ 4 / 24 := by
  let g₁ : ℝ → ℝ := fun s ↦ Real.exp (-s) - (1 - s)
  let g₂ : ℝ → ℝ := fun s ↦ (1 - s + s ^ 2 / 2) - Real.exp (-s)
  let g₃ : ℝ → ℝ := fun s ↦ Real.exp (-s) - (1 - s + s ^ 2 / 2 - s ^ 3 / 6)
  let g₄ : ℝ → ℝ := fun s ↦ (1 - s + s ^ 2 / 2 - s ^ 3 / 6 + s ^ 4 / 24) - Real.exp (-s)
  have hp1 : ∀ s, HasDerivAt (fun r : ℝ ↦ 1 - r) (-1) s := fun s ↦ (hasDerivAt_id s).const_sub 1
  have hp2 : ∀ s, HasDerivAt (fun r : ℝ ↦ r ^ 2 / 2) (2 * s ^ (2 - 1) * 1 / 2) s :=
    fun s ↦ ((hasDerivAt_id s).pow 2).div_const 2
  have hp3 : ∀ s, HasDerivAt (fun r : ℝ ↦ r ^ 3 / 6) (3 * s ^ (3 - 1) * 1 / 6) s :=
    fun s ↦ ((hasDerivAt_id s).pow 3).div_const 6
  have hp4 : ∀ s, HasDerivAt (fun r : ℝ ↦ r ^ 4 / 24) (4 * s ^ (4 - 1) * 1 / 24) s :=
    fun s ↦ ((hasDerivAt_id s).pow 4).div_const 24
  have h1 : ∀ t : ℝ, 0 ≤ t → 0 ≤ g₁ t := fun t _ ↦ by
    dsimp [g₁]; linarith [Real.add_one_le_exp (-t)]
  have h2 : ∀ t : ℝ, 0 ≤ t → 0 ≤ g₂ t := fun t ht ↦
    nonneg_of_deriv_nonneg_Ici g₂ g₁ (by simp [g₂]) (fun s ↦
      (show -1 + 2 * s ^ (2 - 1) * 1 / 2 - -Real.exp (-s) = g₁ s by dsimp [g₁]; ring) ▸
        ((hp1 s).add (hp2 s)).sub (hasDerivAt_exp_neg s)) h1 ht
  have h3 : ∀ t : ℝ, 0 ≤ t → 0 ≤ g₃ t := fun t ht ↦
    nonneg_of_deriv_nonneg_Ici g₃ g₂ (by simp [g₃]) (fun s ↦
      (show -Real.exp (-s) - (-1 + 2 * s ^ (2 - 1) * 1 / 2 - 3 * s ^ (3 - 1) * 1 / 6) =
        g₂ s by dsimp [g₂]; ring) ▸ (hasDerivAt_exp_neg s).sub (((hp1 s).add (hp2 s)).sub (hp3 s)))
      h2 ht
  have h4 : 0 ≤ g₄ y :=
    nonneg_of_deriv_nonneg_Ici g₄ g₃ (by simp [g₄]) (fun s ↦
      (show -1 + 2 * s ^ (2 - 1) * 1 / 2 - 3 * s ^ (3 - 1) * 1 / 6 +
          4 * s ^ (4 - 1) * 1 / 24 - -Real.exp (-s) = g₃ s by dsimp [g₃]; ring) ▸
        ((((hp1 s).add (hp2 s)).sub (hp3 s)).add (hp4 s)).sub (hasDerivAt_exp_neg s)) h3 hy
  exact ⟨sub_nonneg.mp (h3 y hy), sub_nonneg.mp h4⟩
private lemma centroid_radius_and_exp_bounds :
    let r := 1 / (2 * Real.sqrt 3)
    (28 / 97 : ℝ) < r ∧ r < 13 / 45 ∧ 187 / 250 < Real.exp (-r) ∧ Real.exp (-r) < 3 / 4 := by
  intro r
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hr_pos : 0 < r := by dsimp [r]; positivity
  have hr_sq : r ^ 2 = 1 / 12 := by dsimp [r]; rw [div_pow, mul_pow, hsq3]; norm_num
  have hr_lo : (28 / 97 : ℝ) < r := by nlinarith [hr_sq]
  have hr_hi : r < 13 / 45 := by nlinarith [hr_sq]
  have hu_lo : 187 / 250 < Real.exp (-r) := by
    have hexp_mono : Real.exp (-(13 / 45 : ℝ)) < Real.exp (-r) :=
      Real.exp_lt_exp.mpr (neg_lt_neg hr_hi)
    linarith [(exp_neg_taylor_bounds (by norm_num : (0 : ℝ) ≤ 13 / 45)).1]
  have hu_hi : Real.exp (-r) < 3 / 4 := by
    have hexp_mono : Real.exp (-r) < Real.exp (-(28 / 97 : ℝ)) :=
      Real.exp_lt_exp.mpr (neg_lt_neg hr_lo)
    linarith [(exp_neg_taylor_bounds (by norm_num : (0 : ℝ) ≤ 28 / 97)).2]
  exact ⟨hr_lo, hr_hi, hu_lo, hu_hi⟩
private lemma exp_neg_le_quad_three_fifths {w : ℝ} (hw : -1 / 3 ≤ w) :
    Real.exp (-w) ≤ 1 - w + 3 / 5 * w ^ 2 := by
  let g : ℝ → ℝ := fun t ↦ (1 - t + 3 / 5 * t ^ 2) * Real.exp t - 1
  let g' : ℝ → ℝ := fun t ↦ (1 / 5 * t * (1 + 3 * t)) * Real.exp t
  have hg_deriv : ∀ t, HasDerivAt g (g' t) t := fun t ↦ by
    have hp1 : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := (hasDerivAt_id t).const_sub 1
    have hp2 : HasDerivAt (fun s : ℝ ↦ 3 / 5 * s ^ 2) (3 / 5 * (2 * t ^ (2 - 1) * 1)) t :=
      ((hasDerivAt_id t).pow 2).const_mul (3 / 5)
    have hprod : HasDerivAt g ((-1 + 3 / 5 * (2 * t ^ (2 - 1) * 1)) * Real.exp t +
        (1 - t + 3 / 5 * t ^ 2) * Real.exp t) t :=
      ((hp1.add hp2).mul (Real.hasDerivAt_exp t)).sub_const 1
    exact (show (-1 + 3 / 5 * (2 * t ^ (2 - 1) * 1)) * Real.exp t +
        (1 - t + 3 / 5 * t ^ 2) * Real.exp t = g' t by dsimp [g']; ring) ▸ hprod
  have hg0 : g 0 = 0 := by simp [g]
  have hg_nn : 0 ≤ g w := by
    rcases le_total w 0 with hw0 | hw0
    · have hanti : AntitoneOn g (Icc (-1 / 3) 0) :=
        antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc (-1 / 3) 0)
          (fun t _ ↦ (hg_deriv t).continuousAt.continuousWithinAt)
          (fun t _ ↦ (hg_deriv t).hasDerivWithinAt)
          (fun t ht ↦ by
            have ht' := interior_subset ht
            exact mul_nonpos_of_nonpos_of_nonneg
              (mul_nonpos_of_nonpos_of_nonneg (by linarith [ht'.2]) (by linarith [ht'.1]))
              (Real.exp_pos t).le)
      exact hg0 ▸ hanti ⟨hw, hw0⟩ ⟨by norm_num, le_rfl⟩ hw0
    · exact nonneg_of_deriv_nonneg_Ici g g' hg0 hg_deriv
        (fun t ht ↦ mul_nonneg (by positivity) (Real.exp_pos t).le) hw0
  have hprod : 1 ≤ (1 - w + 3 / 5 * w ^ 2) * Real.exp w := by dsimp [g] at hg_nn; linarith
  have hmul := mul_le_mul_of_nonneg_right hprod (Real.exp_pos (-w)).le
  rwa [one_mul, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at hmul
private lemma equilateral_shift_algebra (zx zy : ℝ) :
    let q := Real.sqrt 3
    let s := zx ^ 2 + zy ^ 2
    let t : Fin 3 → ℝ := ![q / 2 * zx + 1 / 2 * zy, -(q / 2) * zx + 1 / 2 * zy, -zy]
    let sx : Fin 3 → ℝ := ![0, 1 / 2, 1 / 4]
    let sy : Fin 3 → ℝ := ![0, 0, q / 4]
    t 0 + t 1 + t 2 = 0 ∧ (t 0) ^ 2 + (t 1) ^ 2 + (t 2) ^ 2 = 3 / 2 * s ∧
      (∀ i : Fin 3, (t i) ^ 2 ≤ s) ∧ (∀ i : Fin 3,
        (1 / 4 + zx - sx i) ^ 2 + (q / 12 + zy - sy i) ^ 2 = 1 / 12 + 2 * (q / 6) * t i + s) := by
  intro q s t sx sy
  have hsq3 : q ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have ht0 : t 0 = q / 2 * zx + 1 / 2 * zy := rfl
  have ht1 : t 1 = -(q / 2) * zx + 1 / 2 * zy := rfl
  have ht2 : t 2 = -zy := rfl
  refine ⟨by rw [ht0, ht1, ht2]; ring,
    by dsimp [s]; rw [ht0, ht1, ht2]; linear_combination (1 / 2 * zx ^ 2) * hsq3,
    fun i ↦ ?_, fun i ↦ ?_⟩
  · dsimp [s]; fin_cases i
    · change (t 0) ^ 2 ≤ zx ^ 2 + zy ^ 2; rw [ht0]
      have hp : zx ^ 2 + zy ^ 2 - (q / 2 * zx + 1 / 2 * zy) ^ 2 =
          (-1 / 2 * zx + q / 2 * zy) ^ 2 := by
        linear_combination (-1 / 4 * (zx ^ 2 + zy ^ 2)) * hsq3
      linarith [sq_nonneg (-1 / 2 * zx + q / 2 * zy)]
    · change (t 1) ^ 2 ≤ zx ^ 2 + zy ^ 2; rw [ht1]
      have hp : zx ^ 2 + zy ^ 2 - (-(q / 2) * zx + 1 / 2 * zy) ^ 2 =
          (1 / 2 * zx + q / 2 * zy) ^ 2 := by
        linear_combination (-1 / 4 * (zx ^ 2 + zy ^ 2)) * hsq3
      linarith [sq_nonneg (1 / 2 * zx + q / 2 * zy)]
    · change (t 2) ^ 2 ≤ zx ^ 2 + zy ^ 2; rw [ht2]; nlinarith [sq_nonneg zx]
  · dsimp [s]; fin_cases i
    · change (1 / 4 + zx - 0) ^ 2 + (q / 12 + zy - 0) ^ 2 =
        1 / 12 + 2 * (q / 6) * t 0 + (zx ^ 2 + zy ^ 2)
      rw [ht0]; linear_combination (1 / 144 - 1 / 6 * zx) * hsq3
    · change (1 / 4 + zx - 1 / 2) ^ 2 + (q / 12 + zy - 0) ^ 2 =
        1 / 12 + 2 * (q / 6) * t 1 + (zx ^ 2 + zy ^ 2)
      rw [ht1]; linear_combination (1 / 144 + 1 / 6 * zx) * hsq3
    · change (1 / 4 + zx - 1 / 4) ^ 2 + (q / 12 + zy - q / 4) ^ 2 =
        1 / 12 + 2 * (q / 6) * t 2 + (zx ^ 2 + zy ^ 2)
      rw [ht2]; linear_combination (1 / 36 : ℝ) * hsq3
private lemma equilateralSensors_coords (i : Fin 3) :
    (equilateralSensors i).ofLp 0 = (![0, 1 / 2, 1 / 4] : Fin 3 → ℝ) i ∧
      (equilateralSensors i).ofLp 1 = (![0, 0, Real.sqrt 3 / 4] : Fin 3 → ℝ) i := by
  fin_cases i <;> exact ⟨rfl, rfl⟩
private lemma lower_bound_of_sq_diff {r δ ti di : ℝ} (hδ_nn : 0 ≤ δ) (hδ_le : δ ≤ 1 / 50)
    (hr_hi : r < 13 / 45) (hti_sq : ti ^ 2 ≤ δ ^ 2) (hdi_nn : 0 ≤ di) (hdi_le : di ≤ δ + r)
    (hdi_sq : di ^ 2 = r ^ 2 + 2 * r * ti + δ ^ 2) : r + (ti + 8 / 5 * (δ ^ 2 - ti ^ 2)) ≤ di := by
  have hti_abs : |ti| ≤ δ := by rw [abs_le]; constructor <;> nlinarith
  obtain ⟨hti_lo, hti_hi⟩ := abs_le.mp hti_abs
  have hdi_ge_rt : r + ti ≤ di := by
    have hdiff : di ^ 2 - (r + ti) ^ 2 = δ ^ 2 - ti ^ 2 := by rw [hdi_sq]; ring
    nlinarith
  have hprod : δ ^ 2 - ti ^ 2 = (di - (r + ti)) * (di + (r + ti)) := by linear_combination -hdi_sq
  nlinarith [sub_nonneg.mpr hdi_ge_rt]
private lemma equilateral_shift_projections (x : EuclideanSpace ℝ (Fin 2))
    (hdist : dist x equilateralCentroid ≤ 1 / 50) :
    let r := 1 / (2 * Real.sqrt 3)
    let δ := dist x equilateralCentroid
    let s := δ ^ 2
    ∃ t : Fin 3 → ℝ,
      t 0 + t 1 + t 2 = 0 ∧ (t 0) ^ 2 + (t 1) ^ 2 + (t 2) ^ 2 = 3 / 2 * s ∧
      (∀ i : Fin 3, (t i) ^ 2 ≤ s) ∧ (∀ i : Fin 3, |t i| ≤ δ) ∧
      (∀ i : Fin 3, r + (t i + 8 / 5 * (s - (t i) ^ 2)) ≤ dist x (equilateralSensors i)) := by
  intro r δ s
  obtain ⟨_, hr_hi, _, _⟩ := centroid_radius_and_exp_bounds
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  let zx : ℝ := x.ofLp 0 - 1 / 4
  let zy : ℝ := x.ofLp 1 - Real.sqrt 3 / 12
  let t : Fin 3 → ℝ :=
    ![Real.sqrt 3 / 2 * zx + 1 / 2 * zy, -(Real.sqrt 3 / 2) * zx + 1 / 2 * zy, -zy]
  obtain ⟨ht_sum, ht_sq_sum0, ht_sq_le0, hd_alg⟩ := equilateral_shift_algebra zx zy
  have hs_eq : s = zx ^ 2 + zy ^ 2 := by
    dsimp [s, δ, zx, zy]; rw [euclid_dist_sq_fin_two]; simp [equilateralCentroid_def]
  have hr_sq : r ^ 2 = 1 / 12 := by dsimp [r]; rw [div_pow, mul_pow, hsq3]; norm_num
  have hr_eq : r = Real.sqrt 3 / 6 := by
    have hmul : 1 = Real.sqrt 3 / 6 * (2 * Real.sqrt 3) := by linear_combination -1 / 3 * hsq3
    dsimp [r]; exact (div_eq_iff (mul_ne_zero two_ne_zero hsqrt3_pos.ne')).mpr hmul
  have ht_sq_le : ∀ i, (t i) ^ 2 ≤ s := fun i ↦ hs_eq ▸ ht_sq_le0 i
  have ht_abs : ∀ i, |t i| ≤ δ := fun i ↦ abs_le.mpr (abs_le_of_sq_le_sq' (ht_sq_le i) dist_nonneg)
  refine ⟨t, ht_sum, hs_eq ▸ ht_sq_sum0, ht_sq_le, ht_abs, fun i ↦ ?_⟩
  obtain ⟨hsc0, hsc1⟩ := equilateralSensors_coords i
  refine lower_bound_of_sq_diff dist_nonneg hdist hr_hi (ht_sq_le i) dist_nonneg
    ((dist_triangle x equilateralCentroid (equilateralSensors i)).trans_eq
      (by rw [dist_equilateralCentroid_sensor])) ?_
  rw [euclid_dist_sq_fin_two, hr_sq, hr_eq, show δ ^ 2 = zx ^ 2 + zy ^ 2 from hs_eq, hsc0, hsc1,
    show x.ofLp 0 = 1 / 4 + zx by dsimp [zx]; ring,
    show x.ofLp 1 = Real.sqrt 3 / 12 + zy by dsimp [zy]; ring, hd_alg i]
private lemma equilateralGainPoly_perturbed_lt {u δ : ℝ}
    (hu_lo : 187 / 250 < u) (hu_hi : u < 3 / 4) (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1 / 50)
    {y : Fin 3 → ℝ} (hy_sum : y 0 + y 1 + y 2 = -(137 / 100) * u * δ ^ 2)
    (hy_abs : ∀ i : Fin 3, |y i| ≤ 33 / 40 * δ) :
    equilateralGainPoly (fun i ↦ u + y i) < equilateralGainPoly (fun _ ↦ u) := by
  set s := δ ^ 2
  have hs_pos : 0 < s := sq_pos_of_pos hδ_pos
  have hexpand : equilateralGainPoly (fun i ↦ u + y i) - equilateralGainPoly (fun _ ↦ u) =
      (9 / 34 - 162 / 731 * u + 2187 / 38012 * u ^ 2) * (y 0 + y 1 + y 2) +
        (-81 / 731 + 2187 / 38012 * u) * (y 0 * y 1 + y 1 * y 2 + y 2 * y 0) +
        (2187 / 38012 : ℝ) * (y 0 * y 1 * y 2) := by
    simp only [equilateralGainPoly]; ring
  have hB1_lo : 13 / 100 ≤ 9 / 34 - 162 / 731 * u + 2187 / 38012 * u ^ 2 := by
    have hu2 : (187 / 250) ^ 2 ≤ u ^ 2 := by nlinarith
    linarith
  have hterm1 : (9 / 34 - 162 / 731 * u + 2187 / 38012 * u ^ 2) * (y 0 + y 1 + y 2) ≤
      -(13 / 100) * s := by
    rw [hy_sum]
    have hus : 187 / 250 * s ≤ u * s := mul_le_mul_of_nonneg_right hu_lo.le hs_pos.le
    have hmul := mul_le_mul hB1_lo
      (show 137 / 100 * (187 / 250) * s ≤ 137 / 100 * u * s by linarith)
      (by positivity) (by linarith)
    linarith
  have hy_sq : ∀ i : Fin 3, (y i) ^ 2 ≤ (33 / 40) ^ 2 * s := fun i ↦ by
    obtain ⟨hlo, hhi⟩ := abs_le.mp (hy_abs i); dsimp [s]; nlinarith
  have hsym2_lo : -(3 / 2 * (33 / 40) ^ 2 * s) ≤ y 0 * y 1 + y 1 * y 2 + y 2 * y 0 := by
    have hid : y 0 * y 1 + y 1 * y 2 + y 2 * y 0 =
        1 / 2 * (y 0 + y 1 + y 2) ^ 2 - 1 / 2 * ((y 0) ^ 2 + (y 1) ^ 2 + (y 2) ^ 2) := by ring
    linarith [sq_nonneg (y 0 + y 1 + y 2), hy_sq 0, hy_sq 1, hy_sq 2]
  have hterm2 : (-81 / 731 + 2187 / 38012 * u) * (y 0 * y 1 + y 1 * y 2 + y 2 * y 0) ≤
      (7 / 100) * (3 / 2 * (33 / 40) ^ 2 * s) := by
    have hB2_neg : 0 ≤ 81 / 731 - 2187 / 38012 * u := by linarith
    have hB2_hi : 81 / 731 - 2187 / 38012 * u ≤ 7 / 100 := by linarith
    have h1 := mul_le_mul_of_nonneg_left
      (show -(y 0 * y 1 + y 1 * y 2 + y 2 * y 0) ≤ 3 / 2 * (33 / 40) ^ 2 * s by linarith) hB2_neg
    have h2 := mul_le_mul_of_nonneg_right hB2_hi (by positivity : 0 ≤ 3 / 2 * (33 / 40) ^ 2 * s)
    linarith
  have hy_prod : y 0 * y 1 * y 2 ≤ (33 / 40) ^ 3 * (1 / 50) * s := by
    calc y 0 * y 1 * y 2 ≤ |y 0 * y 1 * y 2| := le_abs_self _
      _ = |y 0| * |y 1| * |y 2| := by rw [abs_mul, abs_mul]
      _ ≤ (33 / 40 * δ) * (33 / 40 * δ) * (33 / 40 * δ) :=
          mul_le_mul (mul_le_mul (hy_abs 0) (hy_abs 1) (abs_nonneg _) (by positivity))
            (hy_abs 2) (abs_nonneg _) (by positivity)
      _ = (33 / 40) ^ 3 * δ * s := by dsimp [s]; ring
      _ ≤ (33 / 40) ^ 3 * (1 / 50) * s :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hδ_le (by positivity)) hs_pos.le
  have hterm3 : (2187 / 38012 : ℝ) * (y 0 * y 1 * y 2) ≤ 1 / 1000 * s := by
    have h1 := mul_le_mul_of_nonneg_left hy_prod (by norm_num : (0 : ℝ) ≤ 2187 / 38012)
    linarith
  linarith
/-- Explicit punctured-ball strict Loewner optimality of `equilateralCentroid`: for any `1 × 1`
matrices `A, Q` with `A ≠ 0` and any planar base-station location `x ≠ equilateralCentroid` within
distance `1 / 50` of `equilateralCentroid`, the spatial expected error covariance at
`equilateralCentroid` is strictly smaller in Loewner order than at `x`. -/
theorem equilateralCentroid_lt_of_puncturedBall {A Q : Matrix (Fin 1) (Fin 1) ℝ} (hA : A ≠ 0)
    {x : EuclideanSpace ℝ (Fin 2)} (hne : x ≠ equilateralCentroid)
    (hdist : dist x equilateralCentroid ≤ 1 / 50) :
    spatialExpectedErrorCov A Q equilateralObs equilateralNoise 1
        equilateralSensors expArrivalProfile equilateralCentroid <
      spatialExpectedErrorCov A Q equilateralObs equilateralNoise 1
        equilateralSensors expArrivalProfile x := by
  have hA00_ne : A 0 0 ≠ 0 := fun h0 ↦ hA (by ext i j; fin_cases i; fin_cases j; exact h0)
  have hA_sq_pos : 0 < (A 0 0) ^ 2 := sq_pos_of_ne_zero hA00_ne
  obtain ⟨_, _, hu_lo, hu_hi⟩ := centroid_radius_and_exp_bounds
  obtain ⟨t, ht_sum, ht_sq_sum, ht_sq_le, ht_abs, hd_ge⟩ := equilateral_shift_projections x hdist
  set r := 1 / (2 * Real.sqrt 3)
  set u := Real.exp (-r)
  set δ := dist x equilateralCentroid
  set s := δ ^ 2
  have hδ_pos : 0 < δ := dist_pos.mpr hne
  have hs_pos : 0 < s := sq_pos_of_pos hδ_pos
  have hs_le : s ≤ 1 / 2500 := by dsimp [s]; nlinarith
  let w : Fin 3 → ℝ := fun i ↦ t i + 8 / 5 * (s - (t i) ^ 2)
  let β : Fin 3 → ℝ := fun i ↦ -t i - 159 / 100 * s + 34 / 15 * (t i) ^ 2
  let l_up : Fin 3 → ℝ := fun i ↦ u + u * β i
  have hβ_bounds : ∀ i : Fin 3, |β i| ≤ 11 / 10 * δ ∧
      expArrivalProfile (dist x (equilateralSensors i)) ≤ l_up i ∧ l_up i ∈ Icc (0 : ℝ) 1 := by
    intro i
    obtain ⟨hti_lo, hti_hi⟩ := abs_le.mp (ht_abs i)
    have hti_sq_δ : (t i) ^ 2 ≤ 1 / 50 * δ :=
      (ht_sq_le i).trans ((sq δ).trans_le (mul_le_mul_of_nonneg_right hdist hδ_pos.le))
    have hs_δ : s ≤ 1 / 50 * δ := (sq δ).trans_le (mul_le_mul_of_nonneg_right hdist hδ_pos.le)
    have hβ_abs : |β i| ≤ 11 / 10 * δ := by
      rw [abs_le]; dsimp [β]; constructor <;> linarith [sq_nonneg (t i), hs_pos]
    have hw_ge : -1 / 3 ≤ w i := by dsimp [w]; linarith [ht_sq_le i]
    have hw_quad_le : -w i + 3 / 5 * (w i) ^ 2 ≤ β i := by
      have hsub_nn : 0 ≤ s - (t i) ^ 2 := sub_nonneg.mpr (ht_sq_le i)
      have hsub_le : s - (t i) ^ 2 ≤ s := sub_le_self s (sq_nonneg _)
      have hsub_sq : (s - (t i) ^ 2) ^ 2 ≤ 1 / 2500 * s := by nlinarith
      have hyoung : (w i) ^ 2 ≤ 10 / 9 * (t i) ^ 2 + 10 * (8 / 5 * (s - (t i) ^ 2)) ^ 2 := by
        have hdiff : 10 / 9 * (t i) ^ 2 + 10 * (8 / 5 * (s - (t i) ^ 2)) ^ 2 - (w i) ^ 2 =
            (1 / 3 * t i - 3 * (8 / 5 * (s - (t i) ^ 2))) ^ 2 := by dsimp [w]; ring
        linarith [sq_nonneg (1 / 3 * t i - 3 * (8 / 5 * (s - (t i) ^ 2)))]
      dsimp [w, β] at hyoung ⊢; linarith
    have hexp_le : expArrivalProfile (dist x (equilateralSensors i)) ≤ l_up i := by
      calc expArrivalProfile (dist x (equilateralSensors i))
          ≤ expArrivalProfile (r + w i) := Real.exp_le_exp.mpr (neg_le_neg (hd_ge i))
        _ = u * Real.exp (-w i) := by rw [expArrivalProfile_def, neg_add, Real.exp_add]
        _ ≤ u * (1 - w i + 3 / 5 * (w i) ^ 2) :=
            mul_le_mul_of_nonneg_left (exp_neg_le_quad_three_fifths hw_ge) (by linarith)
        _ ≤ u * (1 + β i) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        _ = l_up i := by dsimp [l_up]; ring
    obtain ⟨hβ_lo, hβ_hi⟩ := abs_le.mp hβ_abs
    exact ⟨hβ_abs, hexp_le, by dsimp [l_up]; constructor <;> nlinarith⟩
  let lam_x : Fin 3 → ℝ := fun i ↦ expArrivalProfile (dist x (equilateralSensors i))
  have hlam_c_eq :
      (fun i ↦ expArrivalProfile (dist equilateralCentroid (equilateralSensors i))) =
        fun _ ↦ u := by
    ext i; rw [dist_equilateralCentroid_sensor, expArrivalProfile_def]
  have hpoly_mono : equilateralGainPoly lam_x ≤ equilateralGainPoly l_up :=
    equilateralGainPoly_mono (fun _ ↦ mapsTo_expArrivalProfile_Ici dist_nonneg)
      (fun i ↦ (hβ_bounds i).2.2) (fun i ↦ (hβ_bounds i).2.1)
  have hβ_sum : β 0 + β 1 + β 2 = -(137 / 100) * s := by
    dsimp [β]; linear_combination -ht_sum + 34 / 15 * ht_sq_sum
  have hpoly_lt : equilateralGainPoly l_up < equilateralGainPoly (fun _ ↦ u) :=
    equilateralGainPoly_perturbed_lt hu_lo hu_hi hδ_pos hdist
      (y := fun i ↦ u * β i)
      (by dsimp [s] at hβ_sum ⊢; linear_combination u * hβ_sum)
      (fun i ↦ by rw [abs_mul, abs_of_pos (by linarith)]; nlinarith [(hβ_bounds i).1])
  have hentry_lt :
      spatialExpectedErrorCov A Q equilateralObs equilateralNoise 1
          equilateralSensors expArrivalProfile equilateralCentroid 0 0 <
        spatialExpectedErrorCov A Q equilateralObs equilateralNoise 1
          equilateralSensors expArrivalProfile x 0 0 := by
    rw [spatialExpectedErrorCov_apply, spatialExpectedErrorCov_apply, hlam_c_eq,
      expectedErrorCov_equilateral_apply, expectedErrorCov_equilateral_apply]
    nlinarith [hpoly_mono.trans_lt hpoly_lt]
  exact lt_of_le_of_ne (scalarMatrix_le_iff.mpr hentry_lt.le) fun heq ↦
    hentry_lt.ne (congr_fun (congr_fun heq 0) 0)
/-- Punctured-neighborhood strict local Loewner optimality (`∀ᶠ x in 𝓝[≠] c, J c < J x` and
scalar strict inequality `J c 0 0 < J x 0 0`) of `equilateralCentroid` for any `A ≠ 0` and any
`Q`. -/
theorem isStrictLocalMin_equilateralCentroid {A Q : Matrix (Fin 1) (Fin 1) ℝ} (hA : A ≠ 0) :
    let J := spatialExpectedErrorCov A Q equilateralObs equilateralNoise 1
      equilateralSensors expArrivalProfile
    (∀ᶠ x in 𝓝[≠] equilateralCentroid, J equilateralCentroid < J x) ∧
      ∀ᶠ x in 𝓝[≠] equilateralCentroid, J equilateralCentroid 0 0 < J x 0 0 := by
  intro J
  have h1 : ∀ᶠ x in 𝓝[≠] equilateralCentroid, J equilateralCentroid < J x := by
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
    exact ⟨1 / 50, by norm_num, fun x hx hne ↦
      equilateralCentroid_lt_of_puncturedBall hA hne hx.le⟩
  refine ⟨h1, h1.mono fun x hlt ↦ ?_⟩
  exact lt_of_le_of_ne (scalarMatrix_le_iff.mp hlt.le) fun heq ↦
    hlt.ne (by ext i j; fin_cases i; fin_cases j; exact heq)
/-- Specialization of `isStrictLocalMin_equilateralCentroid` to unit state dynamics `A = 1`. -/
theorem isStrictLocalMin_equilateralCentroid_one (Q : Matrix (Fin 1) (Fin 1) ℝ) :
    let J := spatialExpectedErrorCov 1 Q equilateralObs equilateralNoise 1
      equilateralSensors expArrivalProfile
    (∀ᶠ x in 𝓝[≠] equilateralCentroid, J equilateralCentroid < J x) ∧
      ∀ᶠ x in 𝓝[≠] equilateralCentroid, J equilateralCentroid 0 0 < J x 0 0 :=
  isStrictLocalMin_equilateralCentroid (A := (1 : Matrix (Fin 1) (Fin 1) ℝ)) (Q := Q) (by
    intro h; have h0 := congr_fun (congr_fun h 0) 0; norm_num at h0)
/-- The centroid `equilateralCentroid` is a local Loewner minimum (`IsLocalMin` in the `MatrixOrder`
Loewner partial order, together with `IsLocalMin` of the `(0, 0)` entry) of
`spatialExpectedErrorCov` for any `A` and `Q`. -/
theorem isLocalMin_equilateralCentroid (A Q : Matrix (Fin 1) (Fin 1) ℝ) :
    let J := spatialExpectedErrorCov A Q equilateralObs equilateralNoise 1
      equilateralSensors expArrivalProfile
    IsLocalMin J equilateralCentroid ∧ IsLocalMin (fun x ↦ J x 0 0) equilateralCentroid := by
  intro J
  have hmat : IsLocalMin J equilateralCentroid := by
    by_cases hA : A = 0
    · refine Filter.Eventually.of_forall fun x ↦ ?_
      rw [scalarMatrix_le_iff]; dsimp only [J]
      rw [spatialExpectedErrorCov_apply, spatialExpectedErrorCov_apply,
        expectedErrorCov_equilateral_apply, expectedErrorCov_equilateral_apply, hA]; simp
    · rw [IsLocalMin, IsMinFilter, Metric.eventually_nhds_iff]
      refine ⟨1 / 50, by norm_num, fun x hx ↦ ?_⟩
      by_cases hne : x = equilateralCentroid
      · subst hne; exact le_rfl
      · exact (equilateralCentroid_lt_of_puncturedBall hA hne hx.le).le
  exact ⟨hmat, hmat.mono fun x hx ↦ scalarMatrix_le_iff.mp hx⟩
/-- `equilateralCentroid` strictly dominates every sensor vertex `equilateralSensors i` in Loewner
order whenever `A ≠ 0`. -/
theorem equilateralCentroid_lt_sensor {A Q : Matrix (Fin 1) (Fin 1) ℝ} (hA : A ≠ 0) (i : Fin 3) :
    spatialExpectedErrorCov A Q equilateralObs equilateralNoise 1
        equilateralSensors expArrivalProfile equilateralCentroid <
      spatialExpectedErrorCov A Q equilateralObs equilateralNoise 1
        equilateralSensors expArrivalProfile (equilateralSensors i) := by
  have hA00_ne : A 0 0 ≠ 0 := fun h0 ↦ hA (by ext a b; fin_cases a; fin_cases b; exact h0)
  have hA_sq_pos : 0 < (A 0 0) ^ 2 := sq_pos_of_ne_zero hA00_ne
  obtain ⟨_, _, hu_lo, hu_hi⟩ := centroid_radius_and_exp_bounds
  set r := 1 / (2 * Real.sqrt 3)
  set u := Real.exp (-r)
  set v := Real.exp (-(1 / 2 : ℝ))
  have hv_pos : 0 < v := Real.exp_pos _
  have hv_hi : v < 607 / 1000 := by
    have htaylor := (exp_neg_taylor_bounds (by norm_num : (0 : ℝ) ≤ 1 / 2)).2
    dsimp [v]; linarith
  let lam_c : Fin 3 → ℝ := fun _ ↦ u
  have hlam_c_eq :
      (fun j ↦ expArrivalProfile (dist equilateralCentroid (equilateralSensors j))) = lam_c := by
    ext j; rw [dist_equilateralCentroid_sensor, expArrivalProfile_def]
  have hlam_i : ∀ j : Fin 3,
      expArrivalProfile (dist (equilateralSensors i) (equilateralSensors j)) =
        if i = j then 1 else v := fun j ↦ by
    split_ifs with hij
    · subst hij; simp
    · rw [dist_equilateralSensors_of_ne hij, expArrivalProfile_def]
  have hsensor_gain :
      equilateralGainPoly
          (fun j ↦ expArrivalProfile (dist (equilateralSensors i) (equilateralSensors j))) =
        equilateralGainPoly ![1, v, v] := by
    simp_rw [hlam_i]
    have hperm : ∀ a b c : ℝ, equilateralGainPoly ![a, b, c] =
        9 / 34 * (a + b + c) - 81 / 731 * (a * b + b * c + c * a) + 2187 / 38012 * (a * b * c) :=
      fun _ _ _ ↦ rfl
    rw [hperm]; unfold equilateralGainPoly
    fin_cases i <;> simp <;> ring
  have hv_mem : v ∈ Icc (0 : ℝ) 1 := ⟨hv_pos.le, hv_hi.le.trans (by norm_num)⟩
  have hdom_v : equilateralGainPoly ![1, v, v] ≤
      equilateralGainPoly ![1, 607 / 1000, 607 / 1000] := by
    refine equilateralGainPoly_mono ?_ ?_ ?_
    · intro j; fin_cases j; exacts [⟨zero_le_one, le_rfl⟩, hv_mem, hv_mem]
    · intro j; fin_cases j <;> norm_num
    · intro j; fin_cases j; exacts [le_rfl, hv_hi.le, hv_hi.le]
  have hdom_u : equilateralGainPoly (fun _ ↦ (187 / 250 : ℝ)) ≤ equilateralGainPoly lam_c :=
    equilateralGainPoly_mono (fun _ ↦ by norm_num)
      (fun _ ↦ ⟨(Real.exp_pos _).le, hu_hi.le.trans (by norm_num)⟩) (fun _ ↦ hu_lo.le)
  have hrat_lt : equilateralGainPoly ![1, 607 / 1000, 607 / 1000] <
      equilateralGainPoly (fun _ ↦ (187 / 250 : ℝ)) := by
    unfold equilateralGainPoly
    have h0 : (![1, 607 / 1000, 607 / 1000] : Fin 3 → ℝ) 0 = 1 := rfl
    have h1 : (![1, 607 / 1000, 607 / 1000] : Fin 3 → ℝ) 1 = 607 / 1000 := rfl
    have h2 : (![1, 607 / 1000, 607 / 1000] : Fin 3 → ℝ) 2 = 607 / 1000 := rfl
    rw [h0, h1, h2]; norm_num
  have hentry_lt :
      spatialExpectedErrorCov A Q equilateralObs equilateralNoise 1
          equilateralSensors expArrivalProfile equilateralCentroid 0 0 <
        spatialExpectedErrorCov A Q equilateralObs equilateralNoise 1
          equilateralSensors expArrivalProfile (equilateralSensors i) 0 0 := by
    rw [spatialExpectedErrorCov_apply, spatialExpectedErrorCov_apply, hlam_c_eq,
      expectedErrorCov_equilateral_apply, expectedErrorCov_equilateral_apply]
    have hgain_lt : equilateralGainPoly
        (fun j ↦ expArrivalProfile (dist (equilateralSensors i) (equilateralSensors j))) <
        equilateralGainPoly lam_c := by
      rw [hsensor_gain]; exact (hdom_v.trans_lt hrat_lt).trans_le hdom_u
    nlinarith
  exact lt_of_le_of_ne (scalarMatrix_le_iff.mpr hentry_lt.le) fun heq ↦
    hentry_lt.ne (congr_fun (congr_fun heq 0) 0)
private lemma continuous_equilateralObjective (A Q : Matrix (Fin 1) (Fin 1) ℝ) :
    Continuous (fun x ↦ spatialExpectedErrorCov A Q equilateralObs equilateralNoise 1
      equilateralSensors expArrivalProfile x 0 0) := by
  have heq : (fun x ↦ spatialExpectedErrorCov A Q equilateralObs equilateralNoise 1
      equilateralSensors expArrivalProfile x 0 0) = fun x ↦ (A 0 0) ^ 2 + Q 0 0 - (A 0 0) ^ 2 *
        equilateralGainPoly (fun j ↦ Real.exp (-dist x (equilateralSensors j))) := by
    ext x; rw [spatialExpectedErrorCov_apply, expectedErrorCov_equilateral_apply]; rfl
  rw [heq]
  have hcoord : ∀ j : Fin 3,
      Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (-dist x (equilateralSensors j))) :=
    fun j ↦ Real.continuous_exp.comp (continuous_id.dist continuous_const).neg
  unfold equilateralGainPoly
  fun_prop
/-- Existence of a non-sensor global Loewner-least base-station location (`IsLeast`) in the planar
equilateral-triangle configuration, both over `convexHull ℝ (Set.range equilateralSensors)` and
over all of `EuclideanSpace ℝ (Fin 2)`, together with the guarantee that every global minimizer on
either domain lies strictly outside `Set.range equilateralSensors` whenever `A ≠ 0`. -/
theorem exists_nonSensor_isLeast_equilateral {A Q : Matrix (Fin 1) (Fin 1) ℝ} (hA : A ≠ 0) :
    let J := spatialExpectedErrorCov A Q equilateralObs equilateralNoise 1
      equilateralSensors expArrivalProfile
    let H := convexHull ℝ (Set.range equilateralSensors)
    (∃ x_hull ∈ H, x_hull ∉ Set.range equilateralSensors ∧ IsLeast (J '' H) (J x_hull)) ∧
      (∀ x_hull ∈ H, IsLeast (J '' H) (J x_hull) → x_hull ∉ Set.range equilateralSensors) ∧
      (∃ x_all : EuclideanSpace ℝ (Fin 2),
        x_all ∉ Set.range equilateralSensors ∧ IsLeast (Set.range J) (J x_all)) ∧
      (∀ x_all : EuclideanSpace ℝ (Fin 2),
        IsLeast (Set.range J) (J x_all) → x_all ∉ Set.range equilateralSensors) := by
  intro J H
  have hA00_ne : A 0 0 ≠ 0 := fun h0 ↦ hA (by ext a b; fin_cases a; fin_cases b; exact h0)
  have hA_sq_pos : 0 < (A 0 0) ^ 2 := sq_pos_of_ne_zero hA00_ne
  let J0 := fun x ↦ J x 0 0
  have hcont : Continuous J0 := continuous_equilateralObjective A Q
  have hc_mem_H : equilateralCentroid ∈ H :=
    interior_subset equilateralCentroid_mem_interior_convexHull
  have hH_compact : IsCompact H := (Set.finite_range equilateralSensors).isCompact_convexHull ℝ
  obtain ⟨x_hull, hx_hull_mem, hx_hull_min⟩ :=
    hH_compact.exists_isMinOn ⟨equilateralCentroid, hc_mem_H⟩ hcont.continuousOn
  have hx_hull_least : IsLeast (J '' H) (J x_hull) :=
    ⟨⟨x_hull, hx_hull_mem, rfl⟩,
      fun _ ⟨_, hy, hEq⟩ ↦ hEq ▸ scalarMatrix_le_iff.mpr (hx_hull_min hy)⟩
  have hnot_sensor_hull : ∀ x ∈ H, IsLeast (J '' H) (J x) →
      x ∉ Set.range equilateralSensors := by
    rintro x _ hx_least ⟨i, rfl⟩
    exact not_lt_of_ge (hx_least.2 ⟨equilateralCentroid, hc_mem_H, rfl⟩)
      (equilateralCentroid_lt_sensor hA i)
  let B := Metric.closedBall equilateralCentroid 3
  have hc_mem_B : equilateralCentroid ∈ B := Metric.mem_closedBall_self (by norm_num)
  obtain ⟨x_all, _, hx_all_min⟩ :=
    (isCompact_closedBall equilateralCentroid 3).exists_isMinOn
      ⟨equilateralCentroid, hc_mem_B⟩ hcont.continuousOn
  have hout_ge : ∀ y : EuclideanSpace ℝ (Fin 2), y ∉ B → J0 equilateralCentroid ≤ J0 y := by
    intro y hy; rw [Metric.mem_closedBall, not_le] at hy
    obtain ⟨_, hr_hi, hu_lo, _⟩ := centroid_radius_and_exp_bounds
    have hd_ge_two : ∀ j : Fin 3, 2 ≤ dist y (equilateralSensors j) := fun j ↦ by
      have htri : dist y equilateralCentroid ≤
          dist y (equilateralSensors j) + dist equilateralCentroid (equilateralSensors j) := by
        simpa [dist_comm] using dist_triangle y (equilateralSensors j) equilateralCentroid
      rw [dist_equilateralCentroid_sensor] at htri; linarith
    have hlam_le_third : ∀ j : Fin 3,
        expArrivalProfile (dist y (equilateralSensors j)) ≤ 1 / 3 := fun j ↦ by
      have hexp2 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
      have hexp_neg2 : Real.exp (-2 : ℝ) ≤ 1 / 3 := by
        have hprod : Real.exp (-2 : ℝ) * Real.exp 2 = 1 := by
          rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
        nlinarith [Real.exp_pos (-2 : ℝ)]
      exact (Real.exp_le_exp.mpr (neg_le_neg (hd_ge_two j))).trans hexp_neg2
    have hgain_y : equilateralGainPoly
        (fun j ↦ expArrivalProfile (dist y (equilateralSensors j))) ≤
        equilateralGainPoly (fun _ ↦ (1 / 3 : ℝ)) :=
      equilateralGainPoly_mono (fun _ ↦ mapsTo_expArrivalProfile_Ici dist_nonneg)
        (fun _ ↦ by norm_num) hlam_le_third
    have hgain_c : equilateralGainPoly (fun _ ↦ (187 / 250 : ℝ)) ≤
        equilateralGainPoly
          (fun j ↦ expArrivalProfile (dist equilateralCentroid (equilateralSensors j))) :=
      equilateralGainPoly_mono (fun _ ↦ by norm_num)
        (fun _ ↦ mapsTo_expArrivalProfile_Ici dist_nonneg) fun j ↦ by
          rw [dist_equilateralCentroid_sensor, expArrivalProfile_def]; exact hu_lo.le
    have hthird_lt : equilateralGainPoly (fun _ ↦ (1 / 3 : ℝ)) ≤
        equilateralGainPoly (fun _ ↦ (187 / 250 : ℝ)) := by
      simp only [equilateralGainPoly]; norm_num
    have hgain_le := (hgain_y.trans hthird_lt).trans hgain_c
    dsimp only [J0, J]; rw [spatialExpectedErrorCov_apply, spatialExpectedErrorCov_apply,
      expectedErrorCov_equilateral_apply, expectedErrorCov_equilateral_apply]
    nlinarith
  have hx_all_least : IsLeast (Set.range J) (J x_all) := by
    refine ⟨⟨x_all, rfl⟩, fun _ ⟨y, hEq⟩ ↦ hEq ▸ scalarMatrix_le_iff.mpr ?_⟩
    by_cases hy : y ∈ B
    · exact hx_all_min hy
    · exact (hx_all_min hc_mem_B).trans (hout_ge y hy)
  have hnot_sensor_all : ∀ x : EuclideanSpace ℝ (Fin 2),
      IsLeast (Set.range J) (J x) → x ∉ Set.range equilateralSensors := by
    rintro x hx_least ⟨i, rfl⟩
    exact not_lt_of_ge (hx_least.2 ⟨equilateralCentroid, rfl⟩) (equilateralCentroid_lt_sensor hA i)
  exact ⟨⟨x_hull, hx_hull_mem, hnot_sensor_hull x_hull hx_hull_mem hx_hull_least, hx_hull_least⟩,
    hnot_sensor_hull, ⟨x_all, hnot_sensor_all x_all hx_all_least, hx_all_least⟩, hnot_sensor_all⟩
end EquilateralTriangle
end Papers.arxiv_0809_4089
