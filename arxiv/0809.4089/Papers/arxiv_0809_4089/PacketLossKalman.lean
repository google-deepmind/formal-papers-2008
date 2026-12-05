module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ufuk Topcu, Kenneth Hsu, and Kameshwar Poolla, "On Base Station Localization for State Estimation
over Lossy Networks", arXiv:0809.4089 (v1), https://arxiv.org/abs/0809.4089. Original paper
copyright (c) 2008 the author(s), licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties (see Sections 5-6 of
https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import PaperLib.Probability.Filtering.KalmanRecursion
public import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# One-Step-Ahead Kalman Filtering with Packet Losses and Bernoulli Arrival Covariances

One-step-ahead predictor Kalman filtering, Loewner minimum-variance optimality of the predictor
Kalman gain, multi-sensor stacked observation and block-diagonal noise covariance matrices,
subset-indexed Kalman recursions with packet losses, sensor-subset Loewner monotonicity, and
Bernoulli packet-arrival expected conditional error covariances with explicit two-sensor formulas
and colinear clamping monotonicity.

## Main declarations

All declarations below live in `namespace Papers.«arxiv-0809.4089»`:

- `predictorKalmanGain`, `predictorStateStep`, `kalmanCovarianceStep_eq_sub_predictorKalmanGain`,
  `linearPredictorErrorCov`, `vecMean_linearPredictorError`, `vecCov_linearPredictorError`,
  `linearPredictorErrorCov_eq_add_sq_of_isUnit`, `linearPredictorErrorCov_eq_add_sq`,
  `isLeast_range_linearPredictorErrorCov`,
  `linearPredictorErrorCov_eq_kalmanCovarianceStep_iff`: one-step-ahead predictor Kalman gain,
  state prediction recursion, quadratic completion of squares, stochastic error mean and
  covariance, and Loewner optimality.
- `predictorCovSeq`, `predictorStateSeq`, `posSemidef_predictorCovSeq`,
  `measurementSeq_autonomous_eq`, `predictorStateSeq_error_of_isSecondOrderRealization`,
  `predictorStateSeq_error_of_isGaussianRealization`: sequential predictor trajectories and
  propagation of zero-mean error covariances along `stateTrajectory` and `measurementSeq` under
  `IsWellPosedStateSpaceCov`, `IsSecondOrderRealization`, and `IsGaussianRealization`.
- `sensorBlkCol`, `sensorBlkDiag`, `isSymm_sensorBlkDiag`, `posSemidef_sensorBlkDiag`,
  `posDef_sensorBlkDiag`, `stackedMeasurement_eq_sensorBlkCol`, `vecCov_stackedSensorNoise`:
  vertical stacking (`blkcol`) and block-diagonalization (`blkdiag`) for multi-sensor systems.
- `subsetSensorObs`, `subsetSensorNoise`, `packetKalmanGain`, `packetCovReduction`,
  `packetKalmanCovStep`, `packetKalmanStateStep`, `packetKalmanCovStep_mono_subset`,
  `packetCovReduction_mono_subset`: subset-indexed packet-loss Kalman filter, order invariance
  (`Finset.orderEmbOfFin` / arbitrary index equivalences), positivity, and sensor-subset Loewner
  monotonicity.
- `packetSubsetProb`, `packetGainWeight`, `expectedErrorCov`,
  `expectedErrorCov_eq_sub_sum_packetGainWeight`, `expectedErrorCov_fin_two`,
  `packetCovReduction_singleton`, `packetCovReduction_fin_two_pair`,
  `expectedErrorCov_fin_two_antitone`, `expectedErrorCov_fin_two_clamp_le`,
  `expectedErrorCov_fin_two_clamp_Icc_le`: Bernoulli packet-arrival probabilities, expected
  conditional one-step error covariance, two-sensor block reductions, Loewner antitonicity in
  arrival probabilities, and colinear base-station clamping on `[0, 1]`.

## Source correspondence

- `preliminaries.tex`:
  - Section 2 (Preliminaries) and Section 2.1 (Kalman Filtering): `predictorKalmanGain`,
    `predictorStateStep`, `kalmanCovarianceStep_eq_sub_predictorKalmanGain`,
    `linearPredictorErrorCov`, `vecMean_linearPredictorError`, `vecCov_linearPredictorError`,
    `linearPredictorErrorCov_eq_add_sq_of_isUnit`, `linearPredictorErrorCov_eq_add_sq`,
    `isLeast_range_linearPredictorErrorCov`, `linearPredictorErrorCov_eq_kalmanCovarianceStep_iff`,
    `predictorCovSeq`, `predictorStateSeq`, `posSemidef_predictorCovSeq`,
    `measurementSeq_autonomous_eq`, `predictorStateSeq_error_of_isSecondOrderRealization`,
    `predictorStateSeq_error_of_isGaussianRealization`, `sensorBlkCol`, `sensorBlkDiag`,
    `isSymm_sensorBlkDiag`, `posSemidef_sensorBlkDiag`, `posDef_sensorBlkDiag`,
    `stackedMeasurement_eq_sensorBlkCol`, `vecCov_stackedSensorNoise`.
  - Section 2.2 (Kalman Filter with Packet Losses): `subsetSensorObs`, `subsetSensorNoise`,
    `packetKalmanGain`, `packetCovReduction`, `packetKalmanCovStep`, `packetKalmanStateStep`,
    `packetKalmanCovStep_eq_kalmanCovarianceStep`, `packetKalmanCovStep_reindex`,
    `packetKalmanCovStep_orderEmbOfFin`, `packetKalmanCovStep_mono_subset`,
    `packetCovReduction_mono_subset`.
- `base_station.tex`:
  - Section 3 (Base Station Placement) and Section 3.1 (Problem Formulation): `packetSubsetProb`,
    `packetGainWeight`, `expectedErrorCov`, `expectedErrorCov_eq_sub_sum_packetGainWeight`,
    `isSymm_expectedErrorCov`, `posSemidef_expectedErrorCov`.
  - Section 3.2 (The 2 Sensor Case): `expectedErrorCov_fin_two`, `packetCovReduction_singleton`,
    `packetCovReduction_fin_two_pair`, `expectedErrorCov_fin_two_antitone`,
    `expectedErrorCov_fin_two_clamp_le`, `expectedErrorCov_fin_two_clamp_Icc_le`.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open scoped Matrix MatrixOrder

namespace Papers.arxiv_0809_4089

/-! ### One-Step-Ahead Predictor Kalman Filter -/

section OneStepAheadPredictor
variable {n m : Type*} [Fintype n] [Fintype m]
/-- One-step-ahead predictor Kalman gain $K = A P C^\top (C P C^\top + R)^{-1}$. -/
noncomputable def predictorKalmanGain [DecidableEq m] (A : Matrix n n ℝ) (C : Matrix m n ℝ)
    (R : Matrix m m ℝ) (P : Matrix n n ℝ) : Matrix n m ℝ :=
  A * P * Cᵀ * (C * P * Cᵀ + R)⁻¹
/-- Definitional unfolding of `predictorKalmanGain`. -/
lemma predictorKalmanGain_def [DecidableEq m] (A : Matrix n n ℝ) (C : Matrix m n ℝ)
    (R : Matrix m m ℝ) (P : Matrix n n ℝ) :
    predictorKalmanGain A C R P = A * P * Cᵀ * (C * P * Cᵀ + R)⁻¹ := rfl
/-- Entry `(i, j)` of `predictorKalmanGain A C R P`. -/
@[simp, grind =] lemma predictorKalmanGain_apply [DecidableEq m] (A : Matrix n n ℝ)
    (C : Matrix m n ℝ) (R : Matrix m m ℝ) (P : Matrix n n ℝ) (i : n) (j : m) :
    predictorKalmanGain A C R P i j = (A * P * Cᵀ * (C * P * Cᵀ + R)⁻¹) i j := rfl
/-- Relation $K_{\mathrm{pred}}(A, C, R, P) = A K^*(C, R, P)$ with `kalmanFilterGain`. -/
theorem predictorKalmanGain_eq_mul_kalmanFilterGain [DecidableEq m] (A : Matrix n n ℝ)
    (C : Matrix m n ℝ) (R : Matrix m m ℝ) (P : Matrix n n ℝ) :
    predictorKalmanGain A C R P = A * kalmanFilterGain C R P := by
  rw [predictorKalmanGain_def, kalmanFilterGain_def]; simp only [Matrix.mul_assoc]
/-- One-step-ahead predictor state update $\hat{x}^+ = A \hat{x} + K (y - C \hat{x})$. -/
noncomputable def predictorStateStep [DecidableEq m] (A : Matrix n n ℝ) (C : Matrix m n ℝ)
    (R : Matrix m m ℝ) (P : Matrix n n ℝ) (xHat : n → ℝ) (y : m → ℝ) : n → ℝ :=
  A *ᵥ xHat + predictorKalmanGain A C R P *ᵥ (y - C *ᵥ xHat)
/-- Definitional unfolding of `predictorStateStep`. -/
lemma predictorStateStep_def [DecidableEq m] (A : Matrix n n ℝ) (C : Matrix m n ℝ)
    (R : Matrix m m ℝ) (P : Matrix n n ℝ) (xHat : n → ℝ) (y : m → ℝ) :
    predictorStateStep A C R P xHat y =
      A *ᵥ xHat + predictorKalmanGain A C R P *ᵥ (y - C *ᵥ xHat) := rfl
/-- Coordinate `i` of `predictorStateStep A C R P xHat y`. -/
@[simp, grind =] lemma predictorStateStep_apply [DecidableEq m] (A : Matrix n n ℝ)
    (C : Matrix m n ℝ) (R : Matrix m m ℝ) (P : Matrix n n ℝ) (xHat : n → ℝ) (y : m → ℝ) (i : n) :
    predictorStateStep A C R P xHat y i =
      (A *ᵥ xHat + predictorKalmanGain A C R P *ᵥ (y - C *ᵥ xHat)) i := rfl
/-- Riccati identity $P^+ = A P A^\top + Q - K_{\mathrm{pred}} C P A^\top$. -/
theorem kalmanCovarianceStep_eq_sub_predictorKalmanGain [DecidableEq m] (A : Matrix n n ℝ)
    (C : Matrix m n ℝ) (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (P : Matrix n n ℝ) :
    kalmanCovarianceStep A C Q R P =
      A * P * Aᵀ + Q - predictorKalmanGain A C R P * C * P * Aᵀ := by
  rw [kalmanCovarianceStep_def, predictorKalmanGain_def]
/-- Error covariance $(A - L C) P (A - L C)^\top + Q + L R L^\top$ of a linear one-step predictor
$\hat{x}_{k+1} = A \hat{x}_k + L (y_k - C \hat{x}_k)$. -/
def linearPredictorErrorCov (A : Matrix n n ℝ) (Q : Matrix n n ℝ) (C : Matrix m n ℝ)
    (R : Matrix m m ℝ) (P : Matrix n n ℝ) (L : Matrix n m ℝ) : Matrix n n ℝ :=
  (A - L * C) * P * (A - L * C)ᵀ + Q + L * R * Lᵀ
/-- Definitional unfolding of `linearPredictorErrorCov`. -/
lemma linearPredictorErrorCov_def (A : Matrix n n ℝ) (Q : Matrix n n ℝ) (C : Matrix m n ℝ)
    (R : Matrix m m ℝ) (P : Matrix n n ℝ) (L : Matrix n m ℝ) :
    linearPredictorErrorCov A Q C R P L =
      (A - L * C) * P * (A - L * C)ᵀ + Q + L * R * Lᵀ := rfl
/-- Entry `(i, j)` of `linearPredictorErrorCov A Q C R P L`. -/
@[simp, grind =] lemma linearPredictorErrorCov_apply (A : Matrix n n ℝ) (Q : Matrix n n ℝ)
    (C : Matrix m n ℝ) (R : Matrix m m ℝ) (P : Matrix n n ℝ) (L : Matrix n m ℝ) (i j : n) :
    linearPredictorErrorCov A Q C R P L i j =
      ((A - L * C) * P * (A - L * C)ᵀ + Q + L * R * Lᵀ) i j := rfl

/-- The sample error vector $(A - L C) e(\omega) + w(\omega) - L v(\omega)$ for uncorrelated
second-order estimation error $e$, process noise $w$, and measurement noise $v$ has covariance
matrix `linearPredictorErrorCov A Q C R P L`. -/
theorem vecCov_linearPredictorError {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] (A : Matrix n n ℝ) (Q : Matrix n n ℝ) (C : Matrix m n ℝ)
    (R : Matrix m m ℝ) (P : Matrix n n ℝ) (L : Matrix n m ℝ) {e w : Ω → n → ℝ}
    {v : Ω → m → ℝ} (he : ∀ i, MemLp (fun ω ↦ e ω i) 2 μ)
    (hw : ∀ i, MemLp (fun ω ↦ w ω i) 2 μ) (hv : ∀ j, MemLp (fun ω ↦ v ω j) 2 μ)
    (hCovE : vecCov μ e = P) (hCovW : vecCov μ w = Q) (hCovV : vecCov μ v = R)
    (hew : IsVecUncorrelated μ e w) (hev : IsVecUncorrelated μ e v)
    (hwv : IsVecUncorrelated μ w v) :
    vecCov μ (fun ω ↦ (A - L * C) *ᵥ e ω + w ω - L *ᵥ v ω) =
      linearPredictorErrorCov A Q C R P L := by
  have he' := memLp_mulVec (A - L * C) he
  have hv' := memLp_mulVec L hv
  have hneg_v : ∀ i, MemLp (fun ω ↦ -(L *ᵥ v ω) i) 2 μ := fun i ↦ (hv' i).neg
  have hhew : IsVecUncorrelated μ (fun ω ↦ (A - L * C) *ᵥ e ω) w :=
    isVecUncorrelated_mulVec_left he hw hew (A - L * C)
  have hhev_raw : IsVecUncorrelated μ (fun ω ↦ (A - L * C) *ᵥ e ω) (fun ω ↦ L *ᵥ v ω) :=
    isVecUncorrelated_mulVec_right he' hv (isVecUncorrelated_mulVec_left he hv hev (A - L * C)) L
  have hhev : IsVecUncorrelated μ (fun ω ↦ (A - L * C) *ᵥ e ω) (fun ω ↦ -(L *ᵥ v ω)) :=
    isVecUncorrelated_neg_right hhev_raw
  have hhwv : IsVecUncorrelated μ w (fun ω ↦ -(L *ᵥ v ω)) :=
    isVecUncorrelated_neg_right (isVecUncorrelated_mulVec_right hw hv hwv L)
  have hew_v : IsVecUncorrelated μ (fun ω ↦ (A - L * C) *ᵥ e ω + w ω) (fun ω ↦ -(L *ᵥ v ω)) :=
    isVecUncorrelated_add_left he' hw hneg_v hhev hhwv
  have hsub : (fun ω ↦ (A - L * C) *ᵥ e ω + w ω - L *ᵥ v ω) =
      fun ω ↦ ((A - L * C) *ᵥ e ω + w ω) + (-(L *ᵥ v ω)) := by
    ext ω i; simp [sub_eq_add_neg]
  have hcov_neg : vecCov μ (fun ω ↦ -(L *ᵥ v ω)) = vecCov μ (fun ω ↦ L *ᵥ v ω) := by
    ext i j; simp [vecCov_apply]
  rw [hsub, vecCov_add_of_isVecUncorrelated (X := fun ω ↦ (A - L * C) *ᵥ e ω + w ω)
      (Y := fun ω ↦ -(L *ᵥ v ω)) (fun i ↦ (he' i).add (hw i)) hneg_v hew_v,
    vecCov_add_of_isVecUncorrelated (X := fun ω ↦ (A - L * C) *ᵥ e ω) (Y := w) he' hw hhew,
    hcov_neg, vecCov_mulVec (A - L * C) he, vecCov_mulVec L hv, hCovE, hCovW, hCovV,
    linearPredictorErrorCov_def]

/-- Completion of squares for `linearPredictorErrorCov` under symmetry of $P, R$ and
invertibility of the innovation covariance $C P C^\top + R$. -/
theorem linearPredictorErrorCov_eq_add_sq_of_isUnit [DecidableEq m] (A : Matrix n n ℝ)
    (Q : Matrix n n ℝ) (C : Matrix m n ℝ) {R : Matrix m m ℝ} {P : Matrix n n ℝ}
    (hP : P.IsSymm) (hR : R.IsSymm) (hS : IsUnit (C * P * Cᵀ + R)) (L : Matrix n m ℝ) :
    linearPredictorErrorCov A Q C R P L = kalmanCovarianceStep A C Q R P +
      (L - predictorKalmanGain A C R P) * (C * P * Cᵀ + R) *
        (L - predictorKalmanGain A C R P)ᵀ := by
  set S : Matrix m m ℝ := C * P * Cᵀ + R
  set K : Matrix n m ℝ := predictorKalmanGain A C R P
  have hS' : IsUnit (kalmanInnovCov C R P) := by simpa [kalmanInnovCov_def] using hS
  have hKS : K * S = A * P * Cᵀ := by
    have hK_eq : K = A * kalmanFilterGain C R P :=
      predictorKalmanGain_eq_mul_kalmanFilterGain A C R P
    rw [hK_eq, Matrix.mul_assoc, show S = kalmanInnovCov C R P from rfl,
      kalmanFilterGain_mul_kalmanInnovCov C hS', Matrix.mul_assoc]
  have hSKT : S * Kᵀ = C * P * Aᵀ := by
    have hK_eq : K = A * kalmanFilterGain C R P :=
      predictorKalmanGain_eq_mul_kalmanFilterGain A C R P
    rw [hK_eq, Matrix.transpose_mul, ← Matrix.mul_assoc,
      show S = kalmanInnovCov C R P from rfl,
      kalmanInnovCov_mul_transpose_kalmanFilterGain C hP hR hS', Matrix.mul_assoc]
  have hLHS : linearPredictorErrorCov A Q C R P L =
      A * P * Aᵀ + Q - L * (S * Kᵀ) - K * (S * Lᵀ) + L * (S * Lᵀ) := by
    have hLS : L * (S * Lᵀ) = L * (C * (P * (Cᵀ * Lᵀ))) + L * (R * Lᵀ) := by
      dsimp only [S]
      rw [Matrix.add_mul, Matrix.mul_add]
      simp only [Matrix.mul_assoc]
    have hKSL : K * (S * Lᵀ) = A * P * Cᵀ * Lᵀ := by
      rw [← Matrix.mul_assoc K S Lᵀ, hKS]
    rw [linearPredictorErrorCov_def, Matrix.transpose_sub, Matrix.transpose_mul, hSKT, hKSL, hLS]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
    abel
  have hRHS : kalmanCovarianceStep A C Q R P + (L - K) * S * (L - K)ᵀ =
      A * P * Aᵀ + Q - L * (S * Kᵀ) - K * (S * Lᵀ) + L * (S * Lᵀ) := by
    rw [kalmanCovarianceStep_eq_sub_predictorKalmanGain, show K = predictorKalmanGain A C R P
      from rfl, Matrix.mul_assoc K C P, Matrix.mul_assoc K (C * P) Aᵀ, ← hSKT,
      Matrix.transpose_sub]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
    abel
  exact hLHS.trans hRHS.symm

/-- Completion of squares for `linearPredictorErrorCov` when $P \succeq 0$ and $R \succ 0$. -/
theorem linearPredictorErrorCov_eq_add_sq [DecidableEq m] (A : Matrix n n ℝ) (Q : Matrix n n ℝ)
    (C : Matrix m n ℝ) {R : Matrix m m ℝ} {P : Matrix n n ℝ} (hP : P.PosSemidef)
    (hR : R.PosDef) (L : Matrix n m ℝ) :
    linearPredictorErrorCov A Q C R P L = kalmanCovarianceStep A C Q R P +
      (L - predictorKalmanGain A C R P) * (C * P * Cᵀ + R) *
        (L - predictorKalmanGain A C R P)ᵀ :=
  linearPredictorErrorCov_eq_add_sq_of_isUnit A Q C hP.isHermitian.isSymm hR.isHermitian.isSymm
    (by simpa [kalmanInnovCov_def] using isUnit_kalmanInnovCov C hP hR) L

/-- Loewner-minimum error covariance: for $P \succeq 0$ and $R \succ 0$, `kalmanCovarianceStep`
is the unique Loewner least element of `{ linearPredictorErrorCov A Q C R P L | L }`. -/
theorem isLeast_range_linearPredictorErrorCov [DecidableEq m] (A : Matrix n n ℝ)
    (Q : Matrix n n ℝ) (C : Matrix m n ℝ) {R : Matrix m m ℝ} {P : Matrix n n ℝ}
    (hP : P.PosSemidef) (hR : R.PosDef) :
    IsLeast (Set.range (linearPredictorErrorCov A Q C R P)) (kalmanCovarianceStep A C Q R P) := by
  refine ⟨⟨predictorKalmanGain A C R P, ?_⟩, ?_⟩
  · rw [linearPredictorErrorCov_eq_add_sq A Q C hP hR, sub_self, Matrix.zero_mul,
      Matrix.zero_mul, add_zero]
  · rintro _ ⟨L, rfl⟩
    rw [linearPredictorErrorCov_eq_add_sq A Q C hP hR L, Matrix.le_iff, add_sub_cancel_left]
    have hS : (C * P * Cᵀ + R).PosDef := by
      simpa [kalmanInnovCov_def] using posDef_kalmanInnovCov C hP hR
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hS.posSemidef.mul_mul_conjTranspose_same (L - predictorKalmanGain A C R P)

/-- Uniqueness of the Loewner-optimal linear predictor gain: for $P \succeq 0$ and $R \succ 0$,
`linearPredictorErrorCov A Q C R P L = kalmanCovarianceStep A C Q R P` if and only if
`L = predictorKalmanGain A C R P`. -/
theorem linearPredictorErrorCov_eq_kalmanCovarianceStep_iff [DecidableEq m] (A : Matrix n n ℝ)
    (Q : Matrix n n ℝ) (C : Matrix m n ℝ) {R : Matrix m m ℝ} {P : Matrix n n ℝ}
    (hP : P.PosSemidef) (hR : R.PosDef) (L : Matrix n m ℝ) :
    linearPredictorErrorCov A Q C R P L = kalmanCovarianceStep A C Q R P ↔
      L = predictorKalmanGain A C R P := by
  classical
  constructor
  · intro hEq
    rw [linearPredictorErrorCov_eq_add_sq A Q C hP hR L, add_eq_left] at hEq
    have hS : (C * P * Cᵀ + R).PosDef := by
      simpa [kalmanInnovCov_def] using posDef_kalmanInnovCov C hP hR
    have h_diff : ∀ (x : n → ℝ), ((L - predictorKalmanGain A C R P)ᵀ *ᵥ x) = 0 := by
      intro x
      have h0 : x ⬝ᵥ (((L - predictorKalmanGain A C R P) * (C * P * Cᵀ + R) *
          (L - predictorKalmanGain A C R P)ᵀ) *ᵥ x) = 0 := by
        rw [hEq, Matrix.zero_mulVec, dotProduct_zero]
      have hquad : star ((L - predictorKalmanGain A C R P)ᵀ *ᵥ x) ⬝ᵥ
          ((C * P * Cᵀ + R) *ᵥ ((L - predictorKalmanGain A C R P)ᵀ *ᵥ x)) = 0 := by
        rw [star_trivial]
        calc
          ((L - predictorKalmanGain A C R P)ᵀ *ᵥ x) ⬝ᵥ
              ((C * P * Cᵀ + R) *ᵥ ((L - predictorKalmanGain A C R P)ᵀ *ᵥ x))
            = (x ᵥ* (L - predictorKalmanGain A C R P)) ⬝ᵥ
                (((C * P * Cᵀ + R) * (L - predictorKalmanGain A C R P)ᵀ) *ᵥ x) := by
              rw [Matrix.mulVec_mulVec, Matrix.mulVec_transpose]
          _ = x ⬝ᵥ (((L - predictorKalmanGain A C R P) *
                ((C * P * Cᵀ + R) * (L - predictorKalmanGain A C R P)ᵀ)) *ᵥ x) := by
              rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
          _ = 0 := by rw [← Matrix.mul_assoc]; exact h0
      by_contra hx
      exact (hS.dotProduct_mulVec_pos hx).ne' hquad
    have hT : (L - predictorKalmanGain A C R P)ᵀ = 0 := by
      ext j i
      have hi := congr_fun (h_diff (Pi.single i 1)) j
      simpa [Matrix.mulVec_single] using hi
    have hL : L - predictorKalmanGain A C R P = 0 := by
      rw [← Matrix.transpose_transpose (L - predictorKalmanGain A C R P), hT, Matrix.transpose_zero]
    exact sub_eq_zero.mp hL
  · rintro rfl
    rw [linearPredictorErrorCov_eq_add_sq A Q C hP hR, sub_self, Matrix.zero_mul,
      Matrix.zero_mul, add_zero]

/-- Zero-mean preservation for the one-step linear predictor error
$(A - L C) e(\omega) + w(\omega) - L v(\omega)$. -/
theorem vecMean_linearPredictorError {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] (A : Matrix n n ℝ) (C : Matrix m n ℝ) (L : Matrix n m ℝ)
    {e w : Ω → n → ℝ} {v : Ω → m → ℝ}
    (he : ∀ i, MemLp (fun ω ↦ e ω i) 2 μ) (hw : ∀ i, MemLp (fun ω ↦ w ω i) 2 μ)
    (hv : ∀ j, MemLp (fun ω ↦ v ω j) 2 μ)
    (hMeanE : vecMean μ e = 0) (hMeanW : vecMean μ w = 0) (hMeanV : vecMean μ v = 0) :
    vecMean μ (fun ω ↦ (A - L * C) *ᵥ e ω + w ω - L *ᵥ v ω) = 0 := by
  have he_int : ∀ i, Integrable (fun ω ↦ e ω i) μ := fun i ↦ (he i).integrable one_le_two
  have hw_int : ∀ i, Integrable (fun ω ↦ w ω i) μ := fun i ↦ (hw i).integrable one_le_two
  have hv_int : ∀ j, Integrable (fun ω ↦ v ω j) μ := fun j ↦ (hv j).integrable one_le_two
  have he'_int : ∀ i, Integrable (fun ω ↦ ((A - L * C) *ᵥ e ω) i) μ :=
    fun i ↦ (memLp_mulVec (A - L * C) he i).integrable one_le_two
  have hv'_int : ∀ i, Integrable (fun ω ↦ (L *ᵥ v ω) i) μ :=
    fun i ↦ (memLp_mulVec L hv i).integrable one_le_two
  rw [vecMean_sub (X := fun ω ↦ (A - L * C) *ᵥ e ω + w ω) (Y := fun ω ↦ L *ᵥ v ω)
      (fun i ↦ (he'_int i).add (hw_int i)) hv'_int,
    vecMean_add (X := fun ω ↦ (A - L * C) *ᵥ e ω) (Y := w) he'_int hw_int,
    vecMean_mulVec (A - L * C) he_int, vecMean_mulVec L hv_int,
    hMeanE, hMeanW, hMeanV, Matrix.mulVec_zero, Matrix.mulVec_zero, add_zero, sub_self]

/-- Sequential one-step-ahead predictor error covariance recursion
$P_{k+1} = \mathrm{kalmanCovarianceStep}(A_k, C_k, Q_k, R_k, P_k)$ initialized at $P_0$. -/
noncomputable def predictorCovSeq [DecidableEq m] (P₀ : Matrix n n ℝ)
    (A Q : ℕ → Matrix n n ℝ) (C : ℕ → Matrix m n ℝ) (R : ℕ → Matrix m m ℝ) :
    ℕ → Matrix n n ℝ
  | 0 => P₀
  | k + 1 => kalmanCovarianceStep (A k) (C k) (Q k) (R k) (predictorCovSeq P₀ A Q C R k)
/-- Definitional recursor form of `predictorCovSeq`. -/
lemma predictorCovSeq_def [DecidableEq m] (P₀ : Matrix n n ℝ) (A Q : ℕ → Matrix n n ℝ)
    (C : ℕ → Matrix m n ℝ) (R : ℕ → Matrix m m ℝ) :
    predictorCovSeq P₀ A Q C R =
      Nat.rec P₀ fun k Pk ↦ kalmanCovarianceStep (A k) (C k) (Q k) (R k) Pk := by
  funext k; induction k with | zero => rfl | succ k ih => simp [predictorCovSeq, ih]
/-- Initial covariance `predictorCovSeq ... 0 = P₀`. -/
@[simp, grind =] lemma predictorCovSeq_zero [DecidableEq m] (P₀ : Matrix n n ℝ)
    (A Q : ℕ → Matrix n n ℝ) (C : ℕ → Matrix m n ℝ) (R : ℕ → Matrix m m ℝ) :
    predictorCovSeq P₀ A Q C R 0 = P₀ := rfl
/-- One-step covariance update `predictorCovSeq ... (k + 1)`. -/
@[simp, grind =] lemma predictorCovSeq_succ [DecidableEq m] (P₀ : Matrix n n ℝ)
    (A Q : ℕ → Matrix n n ℝ) (C : ℕ → Matrix m n ℝ) (R : ℕ → Matrix m m ℝ) (k : ℕ) :
    predictorCovSeq P₀ A Q C R (k + 1) =
      kalmanCovarianceStep (A k) (C k) (Q k) (R k) (predictorCovSeq P₀ A Q C R k) := rfl
/-- Under `IsWellPosedStateSpaceCov P₀ Q R`, `predictorCovSeq P₀ A Q C R k` is positive
semidefinite for all `k : ℕ`. -/
theorem posSemidef_predictorCovSeq [DecidableEq m] {P₀ : Matrix n n ℝ}
    (A : ℕ → Matrix n n ℝ) {Q : ℕ → Matrix n n ℝ} (C : ℕ → Matrix m n ℝ)
    {R : ℕ → Matrix m m ℝ} (hCov : IsWellPosedStateSpaceCov P₀ Q R) (k : ℕ) :
    (predictorCovSeq P₀ A Q C R k).PosSemidef := by
  rw [isWellPosedStateSpaceCov_iff] at hCov
  induction k with
  | zero => exact hCov.1
  | succ k ih =>
    rw [predictorCovSeq_succ]
    exact posSemidef_kalmanCovarianceStep (A k) (C k) ih (hCov.2.1 k) (hCov.2.2 k)
/-- Sequential one-step-ahead predictor state recursion
$\hat{x}_{k+1} = A_k \hat{x}_k + K_k (y_k - C_k \hat{x}_k)$ initialized at $\hat{x}_0$. -/
noncomputable def predictorStateSeq [DecidableEq m] (xHat₀ : n → ℝ) (P₀ : Matrix n n ℝ)
    (A Q : ℕ → Matrix n n ℝ) (C : ℕ → Matrix m n ℝ) (R : ℕ → Matrix m m ℝ)
    (y : ℕ → m → ℝ) : ℕ → n → ℝ
  | 0 => xHat₀
  | k + 1 =>
      predictorStateStep (A k) (C k) (R k) (predictorCovSeq P₀ A Q C R k)
        (predictorStateSeq xHat₀ P₀ A Q C R y k) (y k)
/-- Definitional recursor form of `predictorStateSeq`. -/
lemma predictorStateSeq_def [DecidableEq m] (xHat₀ : n → ℝ) (P₀ : Matrix n n ℝ)
    (A Q : ℕ → Matrix n n ℝ) (C : ℕ → Matrix m n ℝ) (R : ℕ → Matrix m m ℝ) (y : ℕ → m → ℝ) :
    predictorStateSeq xHat₀ P₀ A Q C R y = Nat.rec xHat₀ fun k xk ↦
      predictorStateStep (A k) (C k) (R k) (predictorCovSeq P₀ A Q C R k) xk (y k) := by
  funext k; induction k with | zero => rfl | succ k ih => simp [predictorStateSeq, ih]
/-- Initial state estimate `predictorStateSeq ... 0 = xHat₀`. -/
@[simp, grind =] lemma predictorStateSeq_zero [DecidableEq m] (xHat₀ : n → ℝ)
    (P₀ : Matrix n n ℝ) (A Q : ℕ → Matrix n n ℝ) (C : ℕ → Matrix m n ℝ)
    (R : ℕ → Matrix m m ℝ) (y : ℕ → m → ℝ) :
    predictorStateSeq xHat₀ P₀ A Q C R y 0 = xHat₀ := rfl
/-- One-step state prediction `predictorStateSeq ... (k + 1)`. -/
@[simp, grind =] lemma predictorStateSeq_succ [DecidableEq m] (xHat₀ : n → ℝ)
    (P₀ : Matrix n n ℝ) (A Q : ℕ → Matrix n n ℝ) (C : ℕ → Matrix m n ℝ)
    (R : ℕ → Matrix m m ℝ) (y : ℕ → m → ℝ) (k : ℕ) :
    predictorStateSeq xHat₀ P₀ A Q C R y (k + 1) =
      predictorStateStep (A k) (C k) (R k) (predictorCovSeq P₀ A Q C R k)
        (predictorStateSeq xHat₀ P₀ A Q C R y k) (y k) := rfl

/-- Under `IsWellPosedStateSpaceCov` and `IsSecondOrderRealization`, the estimation error
$e_k(\omega) = x_k(\omega) - \hat{x}_k(\omega)$ of `predictorStateSeq` along the autonomous
`stateTrajectory` $x_{k+1} = A_k x_k + w_k$ with $y_k = C_k x_k + v_k$ is coordinatewise in
$L^2(\mu)$, has zero mean, has covariance `predictorCovSeq P₀ A Q C R k`, and is uncorrelated
with future noises $(w_r, v_r)$ for all $r \ge k$. -/
theorem predictorStateSeq_error_of_isSecondOrderRealization [DecidableEq n] [DecidableEq m]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {m₀ : n → ℝ} {P₀ : Matrix n n ℝ} (A : ℕ → Matrix n n ℝ) {Q : ℕ → Matrix n n ℝ}
    (C : ℕ → Matrix m n ℝ) {R : ℕ → Matrix m m ℝ}
    (hCov : IsWellPosedStateSpaceCov P₀ Q R) {x₀ : Ω → n → ℝ} {w : ℕ → Ω → n → ℝ}
    {v : ℕ → Ω → m → ℝ} (hSO : IsSecondOrderRealization m₀ P₀ Q R μ x₀ w v) (k : ℕ) :
    let x := stateTrajectory A (fun _ ↦ (0 : Matrix n Unit ℝ)) (fun _ _ ↦ 0)
      (fun _ ↦ (1 : Matrix n n ℝ)) x₀ w
    let e : Ω → n → ℝ := fun ω ↦
      x k ω - predictorStateSeq m₀ P₀ A Q C R (fun j ↦ C j *ᵥ x j ω + v j ω) k
    (∀ i, MemLp (fun ω ↦ e ω i) 2 μ) ∧ vecMean μ e = 0 ∧
      vecCov μ e = predictorCovSeq P₀ A Q C R k ∧
      (∀ r, k ≤ r → IsVecUncorrelated μ e (w r)) ∧
      (∀ r, k ≤ r → IsVecUncorrelated μ e (v r)) := by
  rw [isSecondOrderRealization_iff] at hSO
  rcases hSO with ⟨hx₀, hw, hv, hx₀_mean, hw_mean, hv_mean, hx₀_cov, hw_cov, hv_cov,
    hx₀w, hx₀v, hwv, hww, hvv⟩
  set x := stateTrajectory A (fun _ ↦ (0 : Matrix n Unit ℝ)) (fun _ _ ↦ 0)
    (fun _ ↦ (1 : Matrix n n ℝ)) x₀ w
  induction k with
  | zero =>
    have hx0 : x 0 = x₀ := stateTrajectory_zero _ _ _ _ _ _
    dsimp only
    have hm₀_lp : ∀ i, MemLp (fun _ : Ω ↦ m₀ i) 2 μ := fun i ↦ memLp_const (m₀ i)
    have hx₀_int : ∀ i, Integrable (fun ω ↦ x₀ ω i) μ := fun i ↦ (hx₀ i).integrable one_le_two
    have hm₀_int : ∀ i, Integrable (fun _ : Ω ↦ m₀ i) μ := fun i ↦ integrable_const (m₀ i)
    have he0 : (fun ω ↦ x 0 ω - predictorStateSeq m₀ P₀ A Q C R
        (fun j ↦ C j *ᵥ x j ω + v j ω) 0) = fun ω ↦ x₀ ω - m₀ := by
      ext ω i; simp [hx0]
    refine ⟨fun i ↦ ?_, ?_, ?_, ?_, ?_⟩
    · have h0i : (fun ω ↦ (x 0 ω - predictorStateSeq m₀ P₀ A Q C R
          (fun j ↦ C j *ᵥ x j ω + v j ω) 0) i) = fun ω ↦ x₀ ω i - m₀ i := by
        ext ω; simp [hx0]
      rw [h0i]
      exact (hx₀ i).sub (hm₀_lp i)
    · rw [he0, vecMean_sub (X := x₀) (Y := fun _ ↦ m₀) hx₀_int hm₀_int,
        hx₀_mean, vecMean_const, sub_self]
    · rw [he0, vecCov_sub_const hx₀_int m₀, hx₀_cov, predictorCovSeq_zero]
    · intro r _
      rw [he0]
      exact isVecUncorrelated_sub_left hx₀ hm₀_lp (hw r) (hx₀w r)
        (isVecUncorrelated_const_left m₀ (w r))
    · intro r _
      rw [he0]
      exact isVecUncorrelated_sub_left hx₀ hm₀_lp (hv r) (hx₀v r)
        (isVecUncorrelated_const_left m₀ (v r))
  | succ k ih =>
    rcases ih with ⟨he_lp, he_mean, he_cov, hew, hev⟩
    set ek : Ω → n → ℝ := fun ω ↦
      x k ω - predictorStateSeq m₀ P₀ A Q C R (fun j ↦ C j *ᵥ x j ω + v j ω) k
    set Pk := predictorCovSeq P₀ A Q C R k
    set K := predictorKalmanGain (A k) (C k) (R k) Pk
    have hstep : (fun ω ↦ x (k + 1) ω -
        predictorStateSeq m₀ P₀ A Q C R (fun j ↦ C j *ᵥ x j ω + v j ω) (k + 1)) =
        fun ω ↦ (A k - K * C k) *ᵥ ek ω + w k ω - K *ᵥ v k ω := by
      ext ω i
      simp only [x, ek, K, Pk, stateTrajectory_succ, predictorStateSeq_succ,
        predictorStateStep_apply, Matrix.zero_mulVec, Matrix.one_mulVec, add_zero,
        Pi.sub_apply, Pi.add_apply, Matrix.sub_mulVec, Matrix.mulVec_mulVec,
        Matrix.mulVec_add, Matrix.mulVec_sub]
      ring
    have he'_lp := memLp_mulVec (A k - K * C k) he_lp
    have hv'_lp := memLp_mulVec K (hv k)
    dsimp only
    refine ⟨fun i ↦ ?_, ?_, ?_, ?_, ?_⟩
    · have hstep_i : (fun ω ↦ (x (k + 1) ω -
          predictorStateSeq m₀ P₀ A Q C R (fun j ↦ C j *ᵥ x j ω + v j ω) (k + 1)) i) =
          fun ω ↦ (((A k - K * C k) *ᵥ ek ω) i + w k ω i) - (K *ᵥ v k ω) i := by
        ext ω; exact congr_fun (congr_fun hstep ω) i
      rw [hstep_i]
      exact ((he'_lp i).add (hw k i)).sub (hv'_lp i)
    · rw [hstep]
      exact vecMean_linearPredictorError (A k) (C k) K he_lp (hw k) (hv k)
        he_mean (hw_mean k) (hv_mean k)
    · rw [hstep, vecCov_linearPredictorError (A k) (Q k) (C k) (R k) Pk K he_lp (hw k) (hv k)
          he_cov (hw_cov k) (hv_cov k) (hew k le_rfl) (hev k le_rfl) (hwv k k),
        predictorCovSeq_succ]
      have hPk_psd := posSemidef_predictorCovSeq A C hCov k
      have hRk_pd : (R k).PosDef := (isWellPosedStateSpaceCov_iff P₀ Q R |>.mp hCov).2.2 k
      exact (linearPredictorErrorCov_eq_kalmanCovarianceStep_iff (A k) (Q k) (C k)
        hPk_psd hRk_pd K).mpr rfl
    · intro r hr
      have hkr : k < r := hr
      rw [hstep]
      exact isVecUncorrelated_sub_left (fun i ↦ (he'_lp i).add (hw k i)) hv'_lp (hw r)
        (isVecUncorrelated_add_left he'_lp (hw k) (hw r)
          (isVecUncorrelated_mulVec_left he_lp (hw r) (hew r (Nat.le_of_lt hkr)) (A k - K * C k))
          (hww k r (Nat.ne_of_lt hkr)))
        (isVecUncorrelated_mulVec_left (hv k) (hw r) (hwv r k).symm K)
    · intro r hr
      have hkr : k < r := hr
      rw [hstep]
      exact isVecUncorrelated_sub_left (fun i ↦ (he'_lp i).add (hw k i)) hv'_lp (hv r)
        (isVecUncorrelated_add_left he'_lp (hw k) (hv r)
          (isVecUncorrelated_mulVec_left he_lp (hv r) (hev r (Nat.le_of_lt hkr)) (A k - K * C k))
          (hwv k r))
        (isVecUncorrelated_mulVec_left (hv k) (hv r) (hvv k r (Nat.ne_of_lt hkr)) K)

end OneStepAheadPredictor

/-- Bridge between autonomous measurements
$y_{k+1}(\omega) = C_{k+1} x_{k+1}(\omega) + v_{k+1}(\omega)$ and `measurementSeq` along
`stateTrajectory`. -/
theorem measurementSeq_autonomous_eq {n m Ω : Type*} [Fintype n] [DecidableEq n]
    (A : ℕ → Matrix n n ℝ) (C : ℕ → Matrix m n ℝ) (x₀ : Ω → n → ℝ) (w : ℕ → Ω → n → ℝ)
    (v : ℕ → Ω → m → ℝ) (k : ℕ) (ω : Ω) :
    measurementSeq A (fun _ ↦ (0 : Matrix n Unit ℝ)) (fun _ _ ↦ 0) (fun _ ↦ (1 : Matrix n n ℝ))
        (fun j ↦ C (j + 1)) x₀ w (fun j ↦ v (j + 1)) k ω =
      C (k + 1) *ᵥ
        stateTrajectory A (fun _ ↦ (0 : Matrix n Unit ℝ)) (fun _ _ ↦ 0)
          (fun _ ↦ (1 : Matrix n n ℝ)) x₀ w (k + 1) ω + v (k + 1) ω := rfl

/-- Under `IsWellPosedStateSpaceCov` and `IsGaussianRealization`, the estimation error
$e_k(\omega) = x_k(\omega) - \hat{x}_k(\omega)$ of `predictorStateSeq` along the autonomous
`stateTrajectory` $x_{k+1} = A_k x_k + w_k$ with $y_k = C_k x_k + v_k$ is coordinatewise in
$L^2(\mu)$, has zero mean, has covariance `predictorCovSeq P₀ A Q C R k`, and is uncorrelated
with future noises $(w_r, v_r)$ for all $r \ge k$. -/
theorem predictorStateSeq_error_of_isGaussianRealization.{u} {n m : Type u}
    [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {m₀ : n → ℝ} {P₀ : Matrix n n ℝ} (A : ℕ → Matrix n n ℝ) {Q : ℕ → Matrix n n ℝ}
    (C : ℕ → Matrix m n ℝ) {R : ℕ → Matrix m m ℝ}
    (hCov : IsWellPosedStateSpaceCov P₀ Q R) {x₀ : Ω → n → ℝ} {w : ℕ → Ω → n → ℝ}
    {v : ℕ → Ω → m → ℝ} (hG : IsGaussianRealization m₀ P₀ Q R μ x₀ w v) (k : ℕ) :
    let x := stateTrajectory A (fun _ ↦ (0 : Matrix n Unit ℝ)) (fun _ _ ↦ 0)
      (fun _ ↦ (1 : Matrix n n ℝ)) x₀ w
    let e : Ω → n → ℝ := fun ω ↦
      x k ω - predictorStateSeq m₀ P₀ A Q C R (fun j ↦ C j *ᵥ x j ω + v j ω) k
    (∀ i, MemLp (fun ω ↦ e ω i) 2 μ) ∧ vecMean μ e = 0 ∧
      vecCov μ e = predictorCovSeq P₀ A Q C R k ∧
      (∀ r, k ≤ r → IsVecUncorrelated μ e (w r)) ∧
      (∀ r, k ≤ r → IsVecUncorrelated μ e (v r)) :=
  predictorStateSeq_error_of_isSecondOrderRealization A C hCov
    (hG.isSecondOrderRealization hCov) k

/-! ### Multi-Sensor Stacking (`blkcol` and `blkdiag`) -/

section MultiSensorStacking
variable {ι n : Type*} {ms : ι → Type*}
/-- Vertical block column stacking `blkcol(C_j)` of sensor observation matrices `C j`. -/
def sensorBlkCol (C : ∀ j, Matrix (ms j) n ℝ) : Matrix ((j : ι) × ms j) n ℝ :=
  fun jr k ↦ C jr.1 jr.2 k
/-- Definitional unfolding of `sensorBlkCol`. -/
lemma sensorBlkCol_def (C : ∀ j, Matrix (ms j) n ℝ) :
    sensorBlkCol C = fun jr k ↦ C jr.1 jr.2 k := rfl
/-- Entry `(jr, k)` of `sensorBlkCol C`. -/
@[simp, grind =] lemma sensorBlkCol_apply (C : ∀ j, Matrix (ms j) n ℝ)
    (jr : (j : ι) × ms j) (k : n) :
    sensorBlkCol C jr k = C jr.1 jr.2 k := rfl
/-- Block-diagonal covariance matrix `blkdiag(R_j)` of sensor measurement-noise covariances. -/
def sensorBlkDiag [DecidableEq ι] (R : ∀ j, Matrix (ms j) (ms j) ℝ) :
    Matrix ((j : ι) × ms j) ((j : ι) × ms j) ℝ :=
  Matrix.blockDiagonal' R
/-- Definitional unfolding of `sensorBlkDiag`. -/
lemma sensorBlkDiag_def [DecidableEq ι] (R : ∀ j, Matrix (ms j) (ms j) ℝ) :
    sensorBlkDiag R = Matrix.blockDiagonal' R := rfl
/-- Diagonal-block entry of `sensorBlkDiag R`. -/
@[simp, grind =] lemma sensorBlkDiag_apply_same [DecidableEq ι]
    (R : ∀ j, Matrix (ms j) (ms j) ℝ) (j : ι) (r₁ r₂ : ms j) :
    sensorBlkDiag R ⟨j, r₁⟩ ⟨j, r₂⟩ = R j r₁ r₂ :=
  Matrix.blockDiagonal'_apply_eq R j r₁ r₂
/-- Off-diagonal-block entry of `sensorBlkDiag R`. -/
@[simp] lemma sensorBlkDiag_apply_of_ne [DecidableEq ι] (R : ∀ j, Matrix (ms j) (ms j) ℝ)
    {j₁ j₂ : ι} (h : j₁ ≠ j₂) (r₁ : ms j₁) (r₂ : ms j₂) :
    sensorBlkDiag R ⟨j₁, r₁⟩ ⟨j₂, r₂⟩ = 0 :=
  Matrix.blockDiagonal'_apply_ne R r₁ r₂ h
/-- Symmetry of `sensorBlkDiag R` when each sensor block `R j` is symmetric. -/
theorem isSymm_sensorBlkDiag [DecidableEq ι] {R : ∀ j, Matrix (ms j) (ms j) ℝ}
    (hR : ∀ j, (R j).IsSymm) : (sensorBlkDiag R).IsSymm := by
  rw [sensorBlkDiag_def, Matrix.IsSymm, Matrix.blockDiagonal'_transpose]
  congr 1; funext j; exact (hR j).eq

private lemma sensorBlkDiag_quad_eq [DecidableEq ι] (R : ∀ j, Matrix (ms j) (ms j) ℝ)
    (x : ((j : ι) × ms j) →₀ ℝ) :
    (x.sum fun jr xr ↦ x.sum fun ks xs ↦ star xr * sensorBlkDiag R jr ks * xs) =
      ∑ j ∈ Finsupp.splitSupport x,
        (x.split j).sum fun r xr ↦ (x.split j).sum fun s xs ↦ star xr * R j r s * xs := by
  rw [Finsupp.sigma_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  refine Finsupp.sum_congr fun r _ ↦ ?_
  rw [Finsupp.sigma_sum]
  rw [Finset.sum_eq_single j]
  · refine Finsupp.sum_congr fun s _ ↦ ?_
    simp [sensorBlkDiag_apply_same]
  · intro j' _ hj'
    simp [Finsupp.sum, sensorBlkDiag_apply_of_ne R (Ne.symm hj')]
  · intro hj
    simp only [Finsupp.sum]
    refine Finset.sum_eq_zero fun s hs ↦ ?_
    exfalso
    exact hj ((Finsupp.mem_splitSupport_iff_ne_zero x j).mpr fun h0 ↦ by
      simp [h0] at hs)

/-- Positive semidefiniteness of `sensorBlkDiag R` when each `R j` is positive semidefinite. -/
theorem posSemidef_sensorBlkDiag [DecidableEq ι] {R : ∀ j, Matrix (ms j) (ms j) ℝ}
    (hR : ∀ j, (R j).PosSemidef) : (sensorBlkDiag R).PosSemidef := by
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr (isSymm_sensorBlkDiag fun j ↦ (hR j).1.isSymm),
    fun x ↦ ?_⟩
  rw [sensorBlkDiag_quad_eq]
  exact Finset.sum_nonneg fun j _ ↦ (hR j).2 (x.split j)

/-- Positive definiteness of `sensorBlkDiag R` when each sensor block `R j` is positive definite. -/
theorem posDef_sensorBlkDiag [DecidableEq ι] {R : ∀ j, Matrix (ms j) (ms j) ℝ}
    (hR : ∀ j, (R j).PosDef) : (sensorBlkDiag R).PosDef := by
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr
      (isSymm_sensorBlkDiag fun j ↦ (hR j).1.isSymm), fun x hx ↦ ?_⟩
  rw [sensorBlkDiag_quad_eq]
  have hne : (Finsupp.splitSupport x).Nonempty := by
    obtain ⟨jr, hjr⟩ := Finsupp.ne_iff.mp hx
    refine ⟨jr.1, (Finsupp.mem_splitSupport_iff_ne_zero x jr.1).mpr ?_⟩
    intro h0
    have hval := DFunLike.congr_fun h0 jr.2
    rw [Finsupp.split_apply] at hval
    exact hjr hval
  refine Finset.sum_pos (fun j hj ↦ ?_) hne
  exact (hR j).2 ((Finsupp.mem_splitSupport_iff_ne_zero x j).mp hj)

/-- Stacked multi-sensor measurement vector identity: stacking `y^j = C_j x + v^j` vertically
equals `sensorBlkCol C *ᵥ x + stacked v`. -/
theorem stackedMeasurement_eq_sensorBlkCol [Fintype n] (C : ∀ j, Matrix (ms j) n ℝ)
    (x : n → ℝ) (v : ∀ j, ms j → ℝ) :
    (fun jr : (j : ι) × ms j ↦ (C jr.1 *ᵥ x + v jr.1) jr.2) =
      sensorBlkCol C *ᵥ x + fun jr ↦ v jr.1 jr.2 := by
  ext ⟨j, r⟩
  simp [Matrix.mulVec, dotProduct, sensorBlkCol_apply]

/-- The stacked measurement-noise vector of pairwise uncorrelated sensor noises `v j` with
covariances `R j` has block-diagonal covariance matrix `sensorBlkDiag R`. -/
theorem vecCov_stackedSensorNoise [DecidableEq ι] {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {R : ∀ j, Matrix (ms j) (ms j) ℝ} {v : ∀ j, Ω → ms j → ℝ}
    (hCov : ∀ j, vecCov μ (v j) = R j)
    (hUncorr : ∀ j₁ j₂, j₁ ≠ j₂ → IsVecUncorrelated μ (v j₁) (v j₂)) :
    vecCov μ (fun ω (jr : (j : ι) × ms j) ↦ v jr.1 ω jr.2) = sensorBlkDiag R := by
  ext ⟨j₁, r₁⟩ ⟨j₂, r₂⟩
  by_cases hj : j₁ = j₂
  · subst hj
    rw [vecCov_apply, sensorBlkDiag_apply_same, ← hCov j₁, vecCov_apply]
  · rw [vecCov_apply, sensorBlkDiag_apply_of_ne R hj, (isVecUncorrelated_iff _ _ _).mp
      (hUncorr j₁ j₂ hj) r₁ r₂]

end MultiSensorStacking

/-! ### Kalman Filtering with Packet Losses -/

section PacketLossFilter

section SubsetOperators
variable {ι n : Type*} {ms : ι → Type*}
/-- Observation matrix `F_ω = blkcol(C_j)_{j ∈ ω}` for an active sensor subset `ω`. -/
def subsetSensorObs (C : ∀ j, Matrix (ms j) n ℝ) (ω : Finset ι) :
    Matrix ((j : {j : ι // j ∈ ω}) × ms j.1) n ℝ :=
  sensorBlkCol (fun j : {j : ι // j ∈ ω} ↦ C j.1)
/-- Definitional unfolding of `subsetSensorObs`. -/
lemma subsetSensorObs_def (C : ∀ j, Matrix (ms j) n ℝ) (ω : Finset ι) :
    subsetSensorObs C ω = sensorBlkCol (fun j : {j : ι // j ∈ ω} ↦ C j.1) := rfl
/-- Entry `(jr, k)` of `subsetSensorObs C ω`. -/
@[simp, grind =] lemma subsetSensorObs_apply (C : ∀ j, Matrix (ms j) n ℝ) (ω : Finset ι)
    (jr : (j : {j : ι // j ∈ ω}) × ms j.1) (k : n) :
    subsetSensorObs C ω jr k = C jr.1.1 jr.2 k := rfl
/-- Measurement-noise covariance matrix `G_ω = blkdiag(R_j)_{j ∈ ω}` for an active sensor
subset `ω`. -/
def subsetSensorNoise [DecidableEq ι] (R : ∀ j, Matrix (ms j) (ms j) ℝ) (ω : Finset ι) :
    Matrix ((j : {j : ι // j ∈ ω}) × ms j.1) ((j : {j : ι // j ∈ ω}) × ms j.1) ℝ :=
  sensorBlkDiag (fun j : {j : ι // j ∈ ω} ↦ R j.1)
/-- Definitional unfolding of `subsetSensorNoise`. -/
lemma subsetSensorNoise_def [DecidableEq ι] (R : ∀ j, Matrix (ms j) (ms j) ℝ) (ω : Finset ι) :
    subsetSensorNoise R ω = sensorBlkDiag (fun j : {j : ι // j ∈ ω} ↦ R j.1) := rfl
/-- Diagonal-block entry of `subsetSensorNoise R ω`. -/
@[simp, grind =] lemma subsetSensorNoise_apply_same [DecidableEq ι]
    (R : ∀ j, Matrix (ms j) (ms j) ℝ) (ω : Finset ι) (j : {j : ι // j ∈ ω}) (r₁ r₂ : ms j.1) :
    subsetSensorNoise R ω ⟨j, r₁⟩ ⟨j, r₂⟩ = R j.1 r₁ r₂ :=
  sensorBlkDiag_apply_same (fun j : {j : ι // j ∈ ω} ↦ R j.1) j r₁ r₂
/-- Off-diagonal-block entry of `subsetSensorNoise R ω`. -/
@[simp] lemma subsetSensorNoise_apply_of_ne [DecidableEq ι]
    (R : ∀ j, Matrix (ms j) (ms j) ℝ) (ω : Finset ι) {j₁ j₂ : {j : ι // j ∈ ω}}
    (h : j₁ ≠ j₂) (r₁ : ms j₁.1) (r₂ : ms j₂.1) :
    subsetSensorNoise R ω ⟨j₁, r₁⟩ ⟨j₂, r₂⟩ = 0 :=
  sensorBlkDiag_apply_of_ne (fun j : {j : ι // j ∈ ω} ↦ R j.1) h r₁ r₂
/-- Symmetry of `subsetSensorNoise R ω` when each `R j` is symmetric. -/
theorem isSymm_subsetSensorNoise [DecidableEq ι] {R : ∀ j, Matrix (ms j) (ms j) ℝ}
    (ω : Finset ι) (hR : ∀ j, (R j).IsSymm) : (subsetSensorNoise R ω).IsSymm :=
  isSymm_sensorBlkDiag fun j ↦ hR j.1
/-- Positive semidefiniteness of `subsetSensorNoise R ω` when each `R j` is positive
semidefinite. -/
theorem posSemidef_subsetSensorNoise [DecidableEq ι] {R : ∀ j, Matrix (ms j) (ms j) ℝ}
    (ω : Finset ι) (hR : ∀ j, (R j).PosSemidef) : (subsetSensorNoise R ω).PosSemidef :=
  posSemidef_sensorBlkDiag fun j ↦ hR j.1
/-- Positive definiteness of `subsetSensorNoise R ω` when each `R j` is positive definite. -/
theorem posDef_subsetSensorNoise [DecidableEq ι] {R : ∀ j, Matrix (ms j) (ms j) ℝ}
    (ω : Finset ι) (hR : ∀ j, (R j).PosDef) : (subsetSensorNoise R ω).PosDef :=
  posDef_sensorBlkDiag fun j ↦ hR j.1
end SubsetOperators

section PacketKalmanRecursion
variable {ι n : Type*} {ms : ι → Type*} [DecidableEq ι] [Fintype n] [∀ j, Fintype (ms j)]
  [∀ j, DecidableEq (ms j)]
/-- Predictor Kalman gain $K_\omega = A P F_\omega^\top (F_\omega P F_\omega^\top + G_\omega)^{-1}$
for active sensor subset `ω`. -/
noncomputable def packetKalmanGain (A : Matrix n n ℝ) (C : ∀ j, Matrix (ms j) n ℝ)
    (R : ∀ j, Matrix (ms j) (ms j) ℝ) (P : Matrix n n ℝ) (ω : Finset ι) :
    Matrix n ((j : {j : ι // j ∈ ω}) × ms j.1) ℝ :=
  predictorKalmanGain A (subsetSensorObs C ω) (subsetSensorNoise R ω) P
/-- Definitional unfolding of `packetKalmanGain`. -/
lemma packetKalmanGain_def (A : Matrix n n ℝ) (C : ∀ j, Matrix (ms j) n ℝ)
    (R : ∀ j, Matrix (ms j) (ms j) ℝ) (P : Matrix n n ℝ) (ω : Finset ι) :
    packetKalmanGain A C R P ω =
      predictorKalmanGain A (subsetSensorObs C ω) (subsetSensorNoise R ω) P := rfl
/-- Entry `(i, jr)` of `packetKalmanGain A C R P ω`. -/
@[simp, grind =] lemma packetKalmanGain_apply (A : Matrix n n ℝ) (C : ∀ j, Matrix (ms j) n ℝ)
    (R : ∀ j, Matrix (ms j) (ms j) ℝ) (P : Matrix n n ℝ) (ω : Finset ι) (i : n)
    (jr : (j : {j : ι // j ∈ ω}) × ms j.1) :
    packetKalmanGain A C R P ω i jr =
      predictorKalmanGain A (subsetSensorObs C ω) (subsetSensorNoise R ω) P i jr := rfl
/-- Covariance reduction $K_\omega F_\omega P A^\top$ obtained from receiving sensors in `ω`. -/
noncomputable def packetCovReduction (A : Matrix n n ℝ) (C : ∀ j, Matrix (ms j) n ℝ)
    (R : ∀ j, Matrix (ms j) (ms j) ℝ) (P : Matrix n n ℝ) (ω : Finset ι) : Matrix n n ℝ :=
  packetKalmanGain A C R P ω * subsetSensorObs C ω * P * Aᵀ
/-- Definitional unfolding of `packetCovReduction`. -/
lemma packetCovReduction_def (A : Matrix n n ℝ) (C : ∀ j, Matrix (ms j) n ℝ)
    (R : ∀ j, Matrix (ms j) (ms j) ℝ) (P : Matrix n n ℝ) (ω : Finset ι) :
    packetCovReduction A C R P ω =
      packetKalmanGain A C R P ω * subsetSensorObs C ω * P * Aᵀ := rfl
/-- Entry `(i, j)` of `packetCovReduction A C R P ω`. -/
lemma packetCovReduction_apply (A : Matrix n n ℝ) (C : ∀ j, Matrix (ms j) n ℝ)
    (R : ∀ j, Matrix (ms j) (ms j) ℝ) (P : Matrix n n ℝ) (ω : Finset ι) (i j : n) :
    packetCovReduction A C R P ω i j =
      (packetKalmanGain A C R P ω * subsetSensorObs C ω * P * Aᵀ) i j := rfl
/-- One-step packet-loss Kalman covariance update, piecewise by whether `ω` is nonempty. -/
noncomputable def packetKalmanCovStep (A Q : Matrix n n ℝ) (C : ∀ j, Matrix (ms j) n ℝ)
    (R : ∀ j, Matrix (ms j) (ms j) ℝ) (P : Matrix n n ℝ) (ω : Finset ι) : Matrix n n ℝ :=
  if ω.Nonempty then A * P * Aᵀ + Q - packetCovReduction A C R P ω else A * P * Aᵀ + Q
/-- Definitional unfolding of `packetKalmanCovStep`. -/
lemma packetKalmanCovStep_def (A Q : Matrix n n ℝ) (C : ∀ j, Matrix (ms j) n ℝ)
    (R : ∀ j, Matrix (ms j) (ms j) ℝ) (P : Matrix n n ℝ) (ω : Finset ι) :
    packetKalmanCovStep A Q C R P ω =
      if ω.Nonempty then A * P * Aᵀ + Q - packetCovReduction A C R P ω else A * P * Aᵀ + Q := rfl
/-- Entry `(i, j)` of `packetKalmanCovStep A Q C R P ω`. -/
lemma packetKalmanCovStep_apply (A Q : Matrix n n ℝ)
    (C : ∀ j, Matrix (ms j) n ℝ) (R : ∀ j, Matrix (ms j) (ms j) ℝ) (P : Matrix n n ℝ)
    (ω : Finset ι) (i j : n) :
    packetKalmanCovStep A Q C R P ω i j =
      (if ω.Nonempty then A * P * Aᵀ + Q - packetCovReduction A C R P ω
        else A * P * Aᵀ + Q) i j := rfl
/-- One-step packet-loss Kalman state prediction update, piecewise by whether `ω` is nonempty. -/
noncomputable def packetKalmanStateStep (A : Matrix n n ℝ) (C : ∀ j, Matrix (ms j) n ℝ)
    (R : ∀ j, Matrix (ms j) (ms j) ℝ) (P : Matrix n n ℝ) (ω : Finset ι)
    (xHat : n → ℝ) (y : (j : {j : ι // j ∈ ω}) × ms j.1 → ℝ) : n → ℝ :=
  if ω.Nonempty then predictorStateStep A (subsetSensorObs C ω) (subsetSensorNoise R ω) P xHat y
  else A *ᵥ xHat
/-- Definitional unfolding of `packetKalmanStateStep`. -/
lemma packetKalmanStateStep_def (A : Matrix n n ℝ) (C : ∀ j, Matrix (ms j) n ℝ)
    (R : ∀ j, Matrix (ms j) (ms j) ℝ) (P : Matrix n n ℝ) (ω : Finset ι)
    (xHat : n → ℝ) (y : (j : {j : ι // j ∈ ω}) × ms j.1 → ℝ) :
    packetKalmanStateStep A C R P ω xHat y =
      if ω.Nonempty then
        predictorStateStep A (subsetSensorObs C ω) (subsetSensorNoise R ω) P xHat y
      else A *ᵥ xHat := rfl
/-- Evaluation of `packetKalmanStateStep` when `ω` is nonempty. -/
lemma packetKalmanStateStep_of_nonempty (A : Matrix n n ℝ) (C : ∀ j, Matrix (ms j) n ℝ)
    (R : ∀ j, Matrix (ms j) (ms j) ℝ) (P : Matrix n n ℝ) {ω : Finset ι} (hω : ω.Nonempty)
    (xHat : n → ℝ) (y : (j : {j : ι // j ∈ ω}) × ms j.1 → ℝ) :
    packetKalmanStateStep A C R P ω xHat y =
      predictorStateStep A (subsetSensorObs C ω) (subsetSensorNoise R ω) P xHat y := by
  simp [packetKalmanStateStep_def, hω]
/-- Evaluation of `packetKalmanStateStep` on the empty arrival set `∅`. -/
@[simp, grind =] lemma packetKalmanStateStep_empty (A : Matrix n n ℝ)
    (C : ∀ j, Matrix (ms j) n ℝ) (R : ∀ j, Matrix (ms j) (ms j) ℝ) (P : Matrix n n ℝ)
    (xHat : n → ℝ) (y : (j : {j : ι // j ∈ (∅ : Finset ι)}) × ms j.1 → ℝ) :
    packetKalmanStateStep A C R P ∅ xHat y = A *ᵥ xHat := by simp [packetKalmanStateStep_def]
/-- Vanishing of `packetCovReduction` on the empty subset `∅`. -/
@[simp, grind =] theorem packetCovReduction_empty (A : Matrix n n ℝ)
    (C : ∀ j, Matrix (ms j) n ℝ) (R : ∀ j, Matrix (ms j) (ms j) ℝ) (P : Matrix n n ℝ) :
    packetCovReduction A C R P ∅ = 0 := by
  rw [packetCovReduction_def]; ext i j; simp [Matrix.mul_apply]
/-- Unified subtraction form `A P Aᵀ + Q - packetCovReduction` for `packetKalmanCovStep`. -/
theorem packetKalmanCovStep_eq_sub (A Q : Matrix n n ℝ) (C : ∀ j, Matrix (ms j) n ℝ)
    (R : ∀ j, Matrix (ms j) (ms j) ℝ) (P : Matrix n n ℝ) (ω : Finset ι) :
    packetKalmanCovStep A Q C R P ω = A * P * Aᵀ + Q - packetCovReduction A C R P ω := by
  rw [packetKalmanCovStep_def]
  split_ifs with hω
  · rfl
  · rw [Finset.not_nonempty_iff_eq_empty.mp hω, packetCovReduction_empty, sub_zero]
/-- Equivalence of `packetKalmanCovStep` with `kalmanCovarianceStep` on stacked subset
operators `subsetSensorObs C ω` and `subsetSensorNoise R ω`. -/
theorem packetKalmanCovStep_eq_kalmanCovarianceStep (A Q : Matrix n n ℝ)
    (C : ∀ j, Matrix (ms j) n ℝ) (R : ∀ j, Matrix (ms j) (ms j) ℝ) (P : Matrix n n ℝ)
    (ω : Finset ι) :
    packetKalmanCovStep A Q C R P ω =
      kalmanCovarianceStep A (subsetSensorObs C ω) Q (subsetSensorNoise R ω) P := by
  rw [packetKalmanCovStep_eq_sub, packetCovReduction_def, packetKalmanGain_def,
    kalmanCovarianceStep_eq_sub_predictorKalmanGain]
/-- Evaluation of `packetKalmanCovStep` when `ω` is nonempty. -/
lemma packetKalmanCovStep_of_nonempty (A Q : Matrix n n ℝ) (C : ∀ j, Matrix (ms j) n ℝ)
    (R : ∀ j, Matrix (ms j) (ms j) ℝ) (P : Matrix n n ℝ) {ω : Finset ι} (hω : ω.Nonempty) :
    packetKalmanCovStep A Q C R P ω = A * P * Aᵀ + Q - packetCovReduction A C R P ω := by
  simp [packetKalmanCovStep_def, hω]
/-- Evaluation of `packetKalmanCovStep` on the empty arrival set `∅`. -/
@[simp, grind =] lemma packetKalmanCovStep_empty (A Q : Matrix n n ℝ)
    (C : ∀ j, Matrix (ms j) n ℝ) (R : ∀ j, Matrix (ms j) (ms j) ℝ) (P : Matrix n n ℝ) :
    packetKalmanCovStep A Q C R P ∅ = A * P * Aᵀ + Q := by simp [packetKalmanCovStep_def]
/-- Explicit quadratic form of `packetCovReduction`:
$K_\omega F_\omega P A^\top =
A P F_\omega^\top (F_\omega P F_\omega^\top + G_\omega)^{-1} F_\omega P A^\top$. -/
theorem packetCovReduction_eq_quadratic (A : Matrix n n ℝ) (C : ∀ j, Matrix (ms j) n ℝ)
    (R : ∀ j, Matrix (ms j) (ms j) ℝ) (P : Matrix n n ℝ) (ω : Finset ι) :
    packetCovReduction A C R P ω =
      A * P * (subsetSensorObs C ω)ᵀ *
        (subsetSensorObs C ω * P * (subsetSensorObs C ω)ᵀ + subsetSensorNoise R ω)⁻¹ *
          subsetSensorObs C ω * P * Aᵀ := by
  rw [packetCovReduction_def, packetKalmanGain_def, predictorKalmanGain_def]

/-- Symmetry of `packetCovReduction A C R P ω` for $P \succeq 0$ and $R_j \succ 0$. -/
theorem isSymm_packetCovReduction (A : Matrix n n ℝ) (C : ∀ j, Matrix (ms j) n ℝ)
    {R : ∀ j, Matrix (ms j) (ms j) ℝ} {P : Matrix n n ℝ} (hP : P.PosSemidef)
    (hR : ∀ j, (R j).PosDef) (ω : Finset ι) :
    (packetCovReduction A C R P ω).IsSymm := by
  rw [packetCovReduction_eq_quadratic]
  set F := subsetSensorObs C ω
  set G := subsetSensorNoise R ω
  have hS : (F * P * Fᵀ + G).PosDef :=
    posDef_kalmanInnovCov F hP (posDef_sensorBlkDiag fun j ↦ hR j.1)
  have hSinvSymm : (F * P * Fᵀ + G)⁻¹.IsSymm := hS.inv.isHermitian.isSymm
  have hSinvT : (F * P * Fᵀ + G)⁻¹ᵀ = (F * P * Fᵀ + G)⁻¹ := hSinvSymm.eq
  have hPT : Pᵀ = P := hP.isHermitian.isSymm.eq
  rw [Matrix.IsSymm]
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  rw [hPT, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  simp only [Matrix.mul_assoc]
  have hmid : (F * (P * Fᵀ) + G)⁻¹ᵀ = (F * (P * Fᵀ) + G)⁻¹ := by
    simpa only [Matrix.mul_assoc] using hSinvT
  rw [hmid]

/-- Positive semidefiniteness of `packetCovReduction A C R P ω` for $P \succeq 0$ and
$R_j \succ 0$. -/
theorem posSemidef_packetCovReduction (A : Matrix n n ℝ) (C : ∀ j, Matrix (ms j) n ℝ)
    {R : ∀ j, Matrix (ms j) (ms j) ℝ} {P : Matrix n n ℝ} (hP : P.PosSemidef)
    (hR : ∀ j, (R j).PosDef) (ω : Finset ι) :
    (packetCovReduction A C R P ω).PosSemidef := by
  rw [packetCovReduction_eq_quadratic]
  set F := subsetSensorObs C ω
  set G := subsetSensorNoise R ω
  have hS : (F * P * Fᵀ + G).PosDef :=
    posDef_kalmanInnovCov F hP (posDef_sensorBlkDiag fun j ↦ hR j.1)
  have hquad : A * P * Fᵀ * (F * P * Fᵀ + G)⁻¹ * F * P * Aᵀ =
      (A * P * Fᵀ) * (F * P * Fᵀ + G)⁻¹ * (A * P * Fᵀ)ᵀ := by
    simp only [Matrix.transpose_mul, hP.isHermitian.isSymm.eq, Matrix.mul_assoc]
    rfl
  rw [hquad]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hS.inv.posSemidef.mul_mul_conjTranspose_same (A * P * Fᵀ)

/-- Positive semidefiniteness of `packetKalmanCovStep A Q C R P ω` for $P, Q \succeq 0$ and
$R_j \succ 0$. -/
theorem posSemidef_packetKalmanCovStep (A : Matrix n n ℝ) (C : ∀ j, Matrix (ms j) n ℝ)
    {Q : Matrix n n ℝ} {R : ∀ j, Matrix (ms j) (ms j) ℝ} {P : Matrix n n ℝ}
    (hP : P.PosSemidef) (hQ : Q.PosSemidef) (hR : ∀ j, (R j).PosDef) (ω : Finset ι) :
    (packetKalmanCovStep A Q C R P ω).PosSemidef := by
  rw [packetKalmanCovStep_eq_kalmanCovarianceStep]
  exact posSemidef_kalmanCovarianceStep A (subsetSensorObs C ω) hP hQ
    (posDef_subsetSensorNoise ω hR)

/-- Invariance of `kalmanCovarianceStep` under an equivalence reindexing the observation
rows and noise covariance indices. -/
theorem kalmanCovarianceStep_submatrix_equiv {m₁ m₂ : Type*} [Fintype m₁] [Fintype m₂]
    [DecidableEq m₁] [DecidableEq m₂] (e : m₁ ≃ m₂) (A : Matrix n n ℝ) (F : Matrix m₂ n ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m₂ m₂ ℝ) (P : Matrix n n ℝ) :
    kalmanCovarianceStep A (F.submatrix e id) Q (R.submatrix e e) P =
      kalmanCovarianceStep A F Q R P := by
  rw [kalmanCovarianceStep_def, kalmanCovarianceStep_def]
  have hFP : F.submatrix e id * P = (F * P).submatrix e id := by
    simpa [Matrix.submatrix_id_id] using
      (Matrix.submatrix_mul_equiv F P e (.refl n) id)
  have hFPFT : (F * P).submatrix e id * (F.submatrix e id)ᵀ = (F * P * Fᵀ).submatrix e e := by
    rw [Matrix.transpose_submatrix]
    simpa using (Matrix.submatrix_mul_equiv (F * P) Fᵀ e (.refl n) e)
  have h1 : (F.submatrix e id * P * (F.submatrix e id)ᵀ + R.submatrix e e)⁻¹ =
      (F * P * Fᵀ + R)⁻¹.submatrix e e := by
    rw [hFP, hFPFT]
    change ((F * P * Fᵀ + R).submatrix e e)⁻¹ = (F * P * Fᵀ + R)⁻¹.submatrix e e
    rw [Matrix.inv_submatrix_equiv]
  have hA1 : A * P * (F.submatrix e id)ᵀ = (A * P * Fᵀ).submatrix id e := by
    rw [Matrix.transpose_submatrix]
    simpa [Matrix.submatrix_id_id] using
      (Matrix.submatrix_mul_equiv (A * P) Fᵀ id (.refl n) e)
  have h2 : A * P * (F.submatrix e id)ᵀ *
      (F.submatrix e id * P * (F.submatrix e id)ᵀ + R.submatrix e e)⁻¹ *
        F.submatrix e id * P * Aᵀ =
      A * P * Fᵀ * (F * P * Fᵀ + R)⁻¹ * F * P * Aᵀ := by
    rw [h1, hA1, Matrix.submatrix_mul_equiv (A * P * Fᵀ) (F * P * Fᵀ + R)⁻¹ id e e,
      Matrix.submatrix_mul_equiv (A * P * Fᵀ * (F * P * Fᵀ + R)⁻¹) F id e id,
      Matrix.submatrix_id_id]
  rw [h2]

/-- Order-reindexing invariance for `packetKalmanCovStep` under any equivalence `e` from an
arbitrary index type `κ` to the active observation index type `(j : {j : ι // j ∈ ω}) × ms j.1`. -/
theorem packetKalmanCovStep_reindex {κ : Type*} [Fintype κ] [DecidableEq κ] (ω : Finset ι)
    (e : κ ≃ ((j : {j : ι // j ∈ ω}) × ms j.1)) (A Q : Matrix n n ℝ)
    (C : ∀ j, Matrix (ms j) n ℝ) (R : ∀ j, Matrix (ms j) (ms j) ℝ) (P : Matrix n n ℝ) :
    kalmanCovarianceStep A ((subsetSensorObs C ω).submatrix e id) Q
        ((subsetSensorNoise R ω).submatrix e e) P =
      packetKalmanCovStep A Q C R P ω := by
  rw [packetKalmanCovStep_eq_kalmanCovarianceStep, kalmanCovarianceStep_submatrix_equiv]

/-- Canonical increasing-order reindexing invariance on `Fin N`: for `ω : Finset (Fin N)`,
ordering the active sensors via `ω.orderEmbOfFin rfl` yields the same `kalmanCovarianceStep` as
`packetKalmanCovStep A Q C R P ω`. -/
theorem packetKalmanCovStep_orderEmbOfFin {N : ℕ} {ms : Fin N → Type*}
    [∀ j, Fintype (ms j)] [∀ j, DecidableEq (ms j)] (ω : Finset (Fin N))
    (A Q : Matrix n n ℝ) (C : ∀ j, Matrix (ms j) n ℝ) (R : ∀ j, Matrix (ms j) (ms j) ℝ)
    (P : Matrix n n ℝ) :
    let emb := ω.orderEmbOfFin rfl
    kalmanCovarianceStep A (sensorBlkCol fun k : Fin ω.card ↦ C (emb k)) Q
        (sensorBlkDiag fun k : Fin ω.card ↦ R (emb k)) P =
      packetKalmanCovStep A Q C R P ω := by
  let iso : Fin ω.card ≃o {j : Fin N // j ∈ ω} := ω.orderIsoOfFin rfl
  have hiso : ∀ k, (iso k).1 = ω.orderEmbOfFin rfl k :=
    fun k ↦ Finset.coe_orderIsoOfFin_apply ω rfl k
  let e : ((k : Fin ω.card) × ms (ω.orderEmbOfFin rfl k)) ≃
      ((j : {j : Fin N // j ∈ ω}) × ms j.1) :=
    { toFun := fun ⟨k, r⟩ ↦ ⟨iso k, cast (by rw [hiso k]) r⟩
      invFun := fun ⟨j, r⟩ ↦
        ⟨iso.symm j, cast (by rw [← hiso (iso.symm j), OrderIso.apply_symm_apply]) r⟩
      left_inv := fun ⟨k, r⟩ ↦ by
        have hk : iso.symm (iso k) = k := OrderIso.symm_apply_apply iso k
        refine Sigma.ext hk ?_
        have hp₁ : ms ((ω.orderEmbOfFin rfl) k) = ms (iso k).1 := by rw [hiso k]
        have hp₂ : ms (iso k).1 = ms ((ω.orderEmbOfFin rfl) (iso.symm (iso k))) := by
          rw [← hiso (iso.symm (iso k)), OrderIso.apply_symm_apply]
        change cast _ (cast _ r) ≍ r
        exact (cast_heq _ _).trans (cast_heq _ _)
      right_inv := fun ⟨j, r⟩ ↦ by
        have hj : iso (iso.symm j) = j := OrderIso.apply_symm_apply iso j
        refine Sigma.ext hj ?_
        dsimp only
        exact (cast_heq _ _).trans (cast_heq _ _) }
  have hF : (sensorBlkCol fun k : Fin ω.card ↦ C (ω.orderEmbOfFin rfl k)) =
      (subsetSensorObs C ω).submatrix e id := by
    ext ⟨k, r⟩ col
    dsimp only [sensorBlkCol_apply, Matrix.submatrix_apply, subsetSensorObs_apply, id_eq, e]
    exact eq_of_heq (by congr 1)
  have hG : (sensorBlkDiag fun k : Fin ω.card ↦ R (ω.orderEmbOfFin rfl k)) =
      (subsetSensorNoise R ω).submatrix e e := by
    ext ⟨k₁, r₁⟩ ⟨k₂, r₂⟩
    by_cases hk : k₁ = k₂
    · subst hk
      dsimp only [Matrix.submatrix_apply, e]
      rw [sensorBlkDiag_apply_same]
      change R (ω.orderEmbOfFin rfl k₁) r₁ r₂ =
        subsetSensorNoise R ω ⟨iso k₁, cast _ r₁⟩ ⟨iso k₁, cast _ r₂⟩
      rw [subsetSensorNoise_apply_same]
      exact eq_of_heq (by congr 1)
    · have hne : iso k₁ ≠ iso k₂ := fun h ↦ hk (iso.injective h)
      simp [sensorBlkDiag_apply_of_ne _ hk, subsetSensorNoise_apply_of_ne _ _ hne, e]
  dsimp only
  rw [hF, hG]
  exact packetKalmanCovStep_reindex ω e A Q C R P

private lemma sum_dite_mem_subset {ω₁ ω₂ : Finset ι} (hω : ω₁ ⊆ ω₂)
    (g : {j : ι // j ∈ ω₁} → ℝ) :
    (∑ j : {j : ι // j ∈ ω₂}, if h : j.1 ∈ ω₁ then g ⟨j.1, h⟩ else 0) =
      ∑ j : {j : ι // j ∈ ω₁}, g j := by
  rw [Finset.sum_dite]
  simp only [Finset.sum_const_zero, add_zero]
  symm
  exact Finset.sum_bij
    (fun j _ ↦ ⟨⟨j.1, hω j.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ Subtype.ext (congrArg (fun x ↦ x.1.1) h))
    (fun j _ ↦ ⟨⟨j.1.1, (Finset.mem_filter.mp j.2).2⟩, Finset.mem_univ _,
      Subtype.ext (Subtype.ext rfl)⟩)
    (fun _ _ ↦ rfl)

/-- Sensor-subset Loewner monotonicity of `packetKalmanCovStep`: receiving more sensors (`ω₁ ⊆ ω₂`)
cannot increase the one-step-ahead conditional error covariance in the Loewner order. -/
theorem packetKalmanCovStep_mono_subset (A Q : Matrix n n ℝ) (C : ∀ j, Matrix (ms j) n ℝ)
    {R : ∀ j, Matrix (ms j) (ms j) ℝ} {P : Matrix n n ℝ} (hP : P.PosSemidef)
    (hR : ∀ j, (R j).PosDef) {ω₁ ω₂ : Finset ι} (hω : ω₁ ⊆ ω₂) :
    packetKalmanCovStep A Q C R P ω₂ ≤ packetKalmanCovStep A Q C R P ω₁ := by
  let L₁ := packetKalmanGain A C R P ω₁
  let L₂ : Matrix n ((j : {j : ι // j ∈ ω₂}) × ms j.1) ℝ :=
    Matrix.of fun i jr ↦ if h : jr.1.1 ∈ ω₁ then L₁ i ⟨⟨jr.1.1, h⟩, jr.2⟩ else 0
  have hL₂_pos : ∀ (i : n) (j : {j : ι // j ∈ ω₂}) (hj : j.1 ∈ ω₁) (r : ms j.1),
      L₂ i ⟨j, r⟩ = L₁ i ⟨⟨j.1, hj⟩, r⟩ := fun i j hj r ↦ by simp [L₂, hj]
  have hL₂_neg : ∀ (i : n) (j : {j : ι // j ∈ ω₂}) (hj : j.1 ∉ ω₁) (r : ms j.1),
      L₂ i ⟨j, r⟩ = 0 := fun i j hj r ↦ by simp [L₂, hj]
  have hObs : L₂ * subsetSensorObs C ω₂ = L₁ * subsetSensorObs C ω₁ := by
    ext i k
    simp only [Matrix.mul_apply, Fintype.sum_sigma, subsetSensorObs_apply]
    rw [← sum_dite_mem_subset hω (fun j ↦ ∑ r : ms j.1, L₁ i ⟨j, r⟩ * C j.1 r k)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : j.1 ∈ ω₁
    · rw [dite_eq_left hj]; exact Finset.sum_congr rfl fun r _ ↦ by rw [hL₂_pos i j hj r]
    · rw [dite_eq_right hj]; exact Finset.sum_eq_zero fun r _ ↦ by rw [hL₂_neg i j hj r, zero_mul]
  have hNoise : L₂ * subsetSensorNoise R ω₂ * L₂ᵀ = L₁ * subsetSensorNoise R ω₁ * L₁ᵀ := by
    ext i₁ i₂
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_sigma]
    have hleft : ∀ j₂ : {j : ι // j ∈ ω₂}, ∀ r₂ : ms j₂.1,
        (∑ j₁ : {j : ι // j ∈ ω₂}, ∑ r₁ : ms j₁.1, L₂ i₁ ⟨j₁, r₁⟩ *
            subsetSensorNoise R ω₂ ⟨j₁, r₁⟩ ⟨j₂, r₂⟩) =
          if h : j₂.1 ∈ ω₁ then ∑ r₁ : ms j₂.1, L₁ i₁ ⟨⟨j₂.1, h⟩, r₁⟩ * R j₂.1 r₁ r₂ else 0 := by
      intro j₂ r₂
      rw [Finset.sum_eq_single j₂]
      · by_cases hj₂ : j₂.1 ∈ ω₁
        · rw [dite_eq_left hj₂]
          exact Finset.sum_congr rfl fun r₁ _ ↦ by
            rw [hL₂_pos i₁ j₂ hj₂ r₁, subsetSensorNoise_apply_same]
        · rw [dite_eq_right hj₂]
          exact Finset.sum_eq_zero fun r₁ _ ↦ by rw [hL₂_neg i₁ j₂ hj₂ r₁, zero_mul]
      · exact fun j₁ _ hj₁ ↦ Finset.sum_eq_zero fun _ _ ↦ by
          simp [subsetSensorNoise_apply_of_ne _ _ hj₁]
      · exact fun hj₂ ↦ absurd (Finset.mem_univ j₂) hj₂
    have hright : ∀ j₂ : {j : ι // j ∈ ω₁}, ∀ r₂ : ms j₂.1,
        (∑ j₁ : {j : ι // j ∈ ω₁}, ∑ r₁ : ms j₁.1, L₁ i₁ ⟨j₁, r₁⟩ *
            subsetSensorNoise R ω₁ ⟨j₁, r₁⟩ ⟨j₂, r₂⟩) =
          ∑ r₁ : ms j₂.1, L₁ i₁ ⟨j₂, r₁⟩ * R j₂.1 r₁ r₂ := by
      intro j₂ r₂
      rw [Finset.sum_eq_single j₂]
      · exact Finset.sum_congr rfl fun r₁ _ ↦ by simp [subsetSensorNoise_apply_same]
      · exact fun j₁ _ hj₁ ↦ Finset.sum_eq_zero fun _ _ ↦ by
          simp [subsetSensorNoise_apply_of_ne _ _ hj₁]
      · exact fun hj₂ ↦ absurd (Finset.mem_univ j₂) hj₂
    simp_rw [hleft, hright]
    rw [← sum_dite_mem_subset hω
      (fun j₂ ↦ ∑ r₂ : ms j₂.1, (∑ r₁ : ms j₂.1, L₁ i₁ ⟨j₂, r₁⟩ * R j₂.1 r₁ r₂) * L₁ i₂ ⟨j₂, r₂⟩)]
    refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
    by_cases hj₂ : j₂.1 ∈ ω₁
    · rw [dite_eq_left hj₂]
      exact Finset.sum_congr rfl fun r₂ _ ↦ by rw [dite_eq_left hj₂, hL₂_pos i₂ j₂ hj₂ r₂]
    · rw [dite_eq_right hj₂]
      exact Finset.sum_eq_zero fun r₂ _ ↦ by rw [dite_eq_right hj₂, zero_mul]
  have hLinEq : linearPredictorErrorCov A Q (subsetSensorObs C ω₂) (subsetSensorNoise R ω₂) P L₂ =
      linearPredictorErrorCov A Q (subsetSensorObs C ω₁) (subsetSensorNoise R ω₁) P L₁ := by
    rw [linearPredictorErrorCov_def, linearPredictorErrorCov_def, hObs, hNoise]
  have hLeast₂ := isLeast_range_linearPredictorErrorCov A Q (subsetSensorObs C ω₂) hP
    (posDef_subsetSensorNoise ω₂ hR)
  have hle : kalmanCovarianceStep A (subsetSensorObs C ω₂) Q (subsetSensorNoise R ω₂) P ≤
      linearPredictorErrorCov A Q (subsetSensorObs C ω₂) (subsetSensorNoise R ω₂) P L₂ :=
    hLeast₂.2 ⟨L₂, rfl⟩
  rw [hLinEq] at hle
  have hOpt₁ : linearPredictorErrorCov A Q (subsetSensorObs C ω₁) (subsetSensorNoise R ω₁) P L₁ =
      kalmanCovarianceStep A (subsetSensorObs C ω₁) Q (subsetSensorNoise R ω₁) P :=
    (linearPredictorErrorCov_eq_kalmanCovarianceStep_iff A Q (subsetSensorObs C ω₁) hP
      (posDef_subsetSensorNoise ω₁ hR) L₁).mpr rfl
  rw [hOpt₁] at hle
  simpa only [packetKalmanCovStep_eq_kalmanCovarianceStep] using hle

/-- Sensor-subset Loewner monotonicity of `packetCovReduction`: receiving more sensors
(`ω₁ ⊆ ω₂`) yields a Loewner larger covariance reduction. -/
theorem packetCovReduction_mono_subset (A : Matrix n n ℝ) (C : ∀ j, Matrix (ms j) n ℝ)
    {R : ∀ j, Matrix (ms j) (ms j) ℝ} {P : Matrix n n ℝ} (hP : P.PosSemidef)
    (hR : ∀ j, (R j).PosDef) {ω₁ ω₂ : Finset ι} (hω : ω₁ ⊆ ω₂) :
    packetCovReduction A C R P ω₁ ≤ packetCovReduction A C R P ω₂ := by
  have hcov := packetKalmanCovStep_mono_subset A 0 C hP hR hω
  rw [packetKalmanCovStep_eq_sub, packetKalmanCovStep_eq_sub, Matrix.le_iff] at hcov
  rw [Matrix.le_iff]
  have hdiff : (A * P * Aᵀ + 0 - packetCovReduction A C R P ω₁) -
      (A * P * Aᵀ + 0 - packetCovReduction A C R P ω₂) =
      packetCovReduction A C R P ω₂ - packetCovReduction A C R P ω₁ := by
    abel
  rwa [hdiff] at hcov

end PacketKalmanRecursion

end PacketLossFilter

/-! ### Bernoulli Packet Arrivals and Two-Sensor Reductions -/

section BernoulliPacketArrivals

section ProbabilityWeights
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
/-- Probability $\prod_{j \in \omega} \lambda_j \prod_{j \notin \omega} (1 - \lambda_j)$ that
the active sensor subset equals `ω`. -/
def packetSubsetProb (lam : ι → ℝ) (ω : Finset ι) : ℝ :=
  (∏ j ∈ ω, lam j) * ∏ j ∈ Finset.univ \ ω, (1 - lam j)
/-- Definitional unfolding of `packetSubsetProb`. -/
lemma packetSubsetProb_def (lam : ι → ℝ) (ω : Finset ι) :
    packetSubsetProb lam ω = (∏ j ∈ ω, lam j) * ∏ j ∈ Finset.univ \ ω, (1 - lam j) := rfl
/-- Nonnegativity of `packetSubsetProb lam ω` when `lam j ∈ [0, 1]`. -/
lemma packetSubsetProb_nonneg {lam : ι → ℝ} (hlam : ∀ j, lam j ∈ Set.Icc 0 1) (ω : Finset ι) :
    0 ≤ packetSubsetProb lam ω :=
  mul_nonneg (Finset.prod_nonneg fun j _ ↦ (hlam j).1)
    (Finset.prod_nonneg fun j _ ↦ sub_nonneg.mpr (hlam j).2)
/-- Upper bound `packetSubsetProb lam ω ≤ 1` when `lam j ∈ [0, 1]`. -/
lemma packetSubsetProb_le_one {lam : ι → ℝ} (hlam : ∀ j, lam j ∈ Set.Icc 0 1) (ω : Finset ι) :
    packetSubsetProb lam ω ≤ 1 := by
  have h1 : ∏ j ∈ ω, lam j ≤ 1 := Finset.prod_le_one₀ (fun j _ ↦ (hlam j).1) (fun j _ ↦ (hlam j).2)
  have h2_nn : 0 ≤ ∏ j ∈ Finset.univ \ ω, (1 - lam j) :=
    Finset.prod_nonneg fun j _ ↦ sub_nonneg.mpr (hlam j).2
  have h2 : ∏ j ∈ Finset.univ \ ω, (1 - lam j) ≤ 1 :=
    Finset.prod_le_one₀ (fun j _ ↦ sub_nonneg.mpr (hlam j).2) fun j _ ↦ sub_le_self 1 (hlam j).1
  calc packetSubsetProb lam ω ≤ 1 * 1 := mul_le_mul h1 h2 h2_nn zero_le_one
    _ = 1 := mul_one 1
/-- Partition of unity $\sum_{\omega} \mathrm{packetSubsetProb}(\lambda, \omega) = 1$. -/
theorem sum_packetSubsetProb_eq_one (lam : ι → ℝ) :
    ∑ ω : Finset ι, packetSubsetProb lam ω = 1 := by
  have hprod := Finset.prod_add lam (fun j ↦ 1 - lam j) Finset.univ
  have h1 : ∏ j ∈ (Finset.univ : Finset ι), (lam j + (1 - lam j)) = 1 :=
    Finset.prod_eq_one fun j _ ↦ by ring
  rw [h1, Finset.powerset_univ] at hprod; exact hprod.symm
/-- Nonempty-subset probability weight $\alpha_\omega$ in the conditional expected covariance
expansion, equal to `packetSubsetProb lam ω` when `ω` is nonempty and `0` when `ω = ∅`. -/
def packetGainWeight (lam : ι → ℝ) (ω : Finset ι) : ℝ :=
  if ω.Nonempty then packetSubsetProb lam ω else 0
/-- Definitional unfolding of `packetGainWeight`. -/
lemma packetGainWeight_def (lam : ι → ℝ) (ω : Finset ι) :
    packetGainWeight lam ω = if ω.Nonempty then packetSubsetProb lam ω else 0 := rfl
/-- Vanishing of `packetGainWeight` on `∅`. -/
@[simp, grind =] lemma packetGainWeight_empty (lam : ι → ℝ) :
    packetGainWeight lam ∅ = 0 := by simp [packetGainWeight_def]
/-- Evaluation of `packetGainWeight` on nonempty `ω`. -/
lemma packetGainWeight_of_nonempty (lam : ι → ℝ) {ω : Finset ι} (hω : ω.Nonempty) :
    packetGainWeight lam ω = packetSubsetProb lam ω := by simp [packetGainWeight_def, hω]
end ProbabilityWeights

section ExpectedErrorCov
variable {ι n : Type*} {ms : ι → Type*} [Fintype ι] [DecidableEq ι] [Fintype n]
  [∀ j, Fintype (ms j)] [∀ j, DecidableEq (ms j)]
/-- Expected conditional one-step-ahead error covariance
$\mathbb{E}[P_{k+1} \mid P_k] = \sum_\omega p_\omega P_{k+1}(\omega)$. -/
noncomputable def expectedErrorCov (A Q : Matrix n n ℝ) (C : ∀ j, Matrix (ms j) n ℝ)
    (R : ∀ j, Matrix (ms j) (ms j) ℝ) (P : Matrix n n ℝ) (lam : ι → ℝ) : Matrix n n ℝ :=
  ∑ ω : Finset ι, packetSubsetProb lam ω • packetKalmanCovStep A Q C R P ω
/-- Definitional unfolding of `expectedErrorCov`. -/
lemma expectedErrorCov_def (A Q : Matrix n n ℝ) (C : ∀ j, Matrix (ms j) n ℝ)
    (R : ∀ j, Matrix (ms j) (ms j) ℝ) (P : Matrix n n ℝ) (lam : ι → ℝ) :
    expectedErrorCov A Q C R P lam =
      ∑ ω : Finset ι, packetSubsetProb lam ω • packetKalmanCovStep A Q C R P ω := rfl

/-- Decomposition of `expectedErrorCov` into the open-loop prior covariance step minus the
weighted sum of subset covariance reductions:
$\mathbb{E}[P_{k+1} \mid P_k] = A P A^\top + Q -
\sum_{\omega} \alpha_\omega K_\omega F_\omega P A^\top$. -/
theorem expectedErrorCov_eq_sub_sum_packetGainWeight (A Q : Matrix n n ℝ)
    (C : ∀ j, Matrix (ms j) n ℝ) (R : ∀ j, Matrix (ms j) (ms j) ℝ) (P : Matrix n n ℝ)
    (lam : ι → ℝ) :
    expectedErrorCov A Q C R P lam =
      A * P * Aᵀ + Q - ∑ ω : Finset ι, packetGainWeight lam ω • packetCovReduction A C R P ω := by
  rw [expectedErrorCov_def]
  have hterm : ∀ ω : Finset ι,
      packetSubsetProb lam ω • packetKalmanCovStep A Q C R P ω =
        packetSubsetProb lam ω • (A * P * Aᵀ + Q) -
          packetGainWeight lam ω • packetCovReduction A C R P ω := by
    intro ω
    by_cases hω : ω.Nonempty
    · rw [packetKalmanCovStep_of_nonempty A Q C R P hω, packetGainWeight_of_nonempty lam hω,
        smul_sub]
    · have hempty : ω = ∅ := Finset.not_nonempty_iff_eq_empty.mp hω
      subst hempty
      rw [packetKalmanCovStep_empty, packetGainWeight_empty, zero_smul, sub_zero]
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_smul, sum_packetSubsetProb_eq_one,
    one_smul]

/-- Symmetry of `expectedErrorCov` when $P, Q$ are symmetric and each $R_j \succ 0$. -/
theorem isSymm_expectedErrorCov (A : Matrix n n ℝ) (C : ∀ j, Matrix (ms j) n ℝ)
    {Q : Matrix n n ℝ} {R : ∀ j, Matrix (ms j) (ms j) ℝ} {P : Matrix n n ℝ}
    (hP : P.PosSemidef) (hQ : Q.IsSymm) (hR : ∀ j, (R j).PosDef) (lam : ι → ℝ) :
    (expectedErrorCov A Q C R P lam).IsSymm := by
  rw [expectedErrorCov_eq_sub_sum_packetGainWeight, Matrix.IsSymm, Matrix.transpose_sub,
    Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    hP.isHermitian.isSymm.eq, hQ.eq, Matrix.mul_assoc]
  congr 1
  rw [Matrix.transpose_sum]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  rw [Matrix.transpose_smul, (isSymm_packetCovReduction A C hP hR ω).eq]

/-- Positive semidefiniteness of `expectedErrorCov` when $P, Q \succeq 0$, each $R_j \succ 0$,
and $\lambda_j \in [0, 1]$. -/
theorem posSemidef_expectedErrorCov (A : Matrix n n ℝ) (C : ∀ j, Matrix (ms j) n ℝ)
    {Q : Matrix n n ℝ} {R : ∀ j, Matrix (ms j) (ms j) ℝ} {P : Matrix n n ℝ}
    (hP : P.PosSemidef) (hQ : Q.PosSemidef) (hR : ∀ j, (R j).PosDef)
    {lam : ι → ℝ} (hlam : ∀ j, lam j ∈ Set.Icc 0 1) :
    (expectedErrorCov A Q C R P lam).PosSemidef := by
  rw [expectedErrorCov_def]
  exact Matrix.posSemidef_sum Finset.univ fun ω _ ↦
    (posSemidef_packetKalmanCovStep A C hP hQ hR ω).smul (packetSubsetProb_nonneg hlam ω)

end ExpectedErrorCov

section FinTwoBridge

variable {n : Type*} [Fintype n]

/-- Explicit expansion of `expectedErrorCov` over `Fin 2`. -/
theorem expectedErrorCov_fin_two {ms : Fin 2 → Type*} [∀ j, Fintype (ms j)]
    [∀ j, DecidableEq (ms j)] (A Q : Matrix n n ℝ) (C : ∀ j, Matrix (ms j) n ℝ)
    (R : ∀ j, Matrix (ms j) (ms j) ℝ) (P : Matrix n n ℝ) (lam : Fin 2 → ℝ) :
    expectedErrorCov A Q C R P lam =
      A * P * Aᵀ + Q -
        (lam 0 * lam 1) • packetCovReduction A C R P {0, 1} -
        (lam 0 * (1 - lam 1)) • packetCovReduction A C R P {0} -
        ((1 - lam 0) * lam 1) • packetCovReduction A C R P {1} := by
  rw [expectedErrorCov_eq_sub_sum_packetGainWeight]
  have huniv : (Finset.univ : Finset (Finset (Fin 2))) = {∅, {0}, {1}, {0, 1}} := by decide
  have hsum : ∑ ω : Finset (Fin 2), packetGainWeight lam ω • packetCovReduction A C R P ω =
      (lam 0 * lam 1) • packetCovReduction A C R P {0, 1} +
        (lam 0 * (1 - lam 1)) • packetCovReduction A C R P {0} +
        ((1 - lam 0) * lam 1) • packetCovReduction A C R P {1} := by
    rw [huniv]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    have h01 : packetGainWeight lam ({0, 1} : Finset (Fin 2)) = lam 0 * lam 1 := by
      rw [packetGainWeight_of_nonempty _ ⟨0, by decide⟩, packetSubsetProb_def]
      have hc : (Finset.univ \ ({0, 1} : Finset (Fin 2))) = ∅ := by decide
      rw [hc, Finset.prod_empty, mul_one, Finset.prod_pair (by decide)]
    have h0 : packetGainWeight lam ({0} : Finset (Fin 2)) = lam 0 * (1 - lam 1) := by
      rw [packetGainWeight_of_nonempty _ ⟨0, by decide⟩, packetSubsetProb_def]
      have hc : (Finset.univ \ ({0} : Finset (Fin 2))) = {1} := by decide
      rw [hc, Finset.prod_singleton, Finset.prod_singleton]
    have h1 : packetGainWeight lam ({1} : Finset (Fin 2)) = (1 - lam 0) * lam 1 := by
      rw [packetGainWeight_of_nonempty _ ⟨1, by decide⟩, packetSubsetProb_def]
      have hc : (Finset.univ \ ({1} : Finset (Fin 2))) = {0} := by decide
      rw [hc, Finset.prod_singleton, Finset.prod_singleton, mul_comm]
    rw [packetGainWeight_empty, zero_smul, zero_add, h0, h1, h01]
    abel
  rw [hsum, sub_add_eq_sub_sub, sub_add_eq_sub_sub]

/-- Explicit single-sensor formula for `packetCovReduction A C R P {i}`. -/
theorem packetCovReduction_singleton {ι : Type*} [DecidableEq ι] {ms : ι → Type*}
    [∀ j, Fintype (ms j)] [∀ j, DecidableEq (ms j)] (A : Matrix n n ℝ)
    (C : ∀ j, Matrix (ms j) n ℝ) (R : ∀ j, Matrix (ms j) (ms j) ℝ) (P : Matrix n n ℝ)
    (i : ι) :
    packetCovReduction A C R P {i} =
      A * P * (C i)ᵀ * (C i * P * (C i)ᵀ + R i)⁻¹ * C i * P * Aᵀ := by
  let e : ms i ≃ ((j : {j : ι // j ∈ ({i} : Finset ι)}) × ms j.1) :=
    { toFun := fun r ↦ ⟨⟨i, Finset.mem_singleton_self i⟩, r⟩
      invFun := fun ⟨j, r⟩ ↦ cast (by rw [Finset.mem_singleton.mp j.2]) r
      left_inv := fun r ↦ rfl
      right_inv := fun ⟨⟨j, hj⟩, r⟩ ↦ by
        obtain rfl : j = i := Finset.mem_singleton.mp hj
        rfl }
  have hsub := kalmanCovarianceStep_submatrix_equiv e.symm A (C i) 0 (R i) P
  have hF' : subsetSensorObs C {i} = (C i).submatrix e.symm id := by
    ext ⟨⟨j, hj⟩, r⟩ k
    obtain rfl : j = i := Finset.mem_singleton.mp hj
    simp [e, subsetSensorObs_apply]
  have hG' : subsetSensorNoise R {i} = (R i).submatrix e.symm e.symm := by
    ext ⟨⟨j₁, hj₁⟩, r₁⟩ ⟨⟨j₂, hj₂⟩, r₂⟩
    have hj₁_eq : j₁ = i := Finset.mem_singleton.mp hj₁
    have hj₂_eq : j₂ = i := Finset.mem_singleton.mp hj₂
    subst hj₁_eq hj₂_eq
    dsimp only [Matrix.submatrix_apply, e]
    rw [subsetSensorNoise_apply_same]
    rfl
  rw [← hF', ← hG', ← packetKalmanCovStep_eq_kalmanCovarianceStep, packetKalmanCovStep_eq_sub,
    kalmanCovarianceStep_eq_sub_predictorKalmanGain, predictorKalmanGain_def] at hsub
  simpa using congrArg (fun M ↦ (A * P * Aᵀ + 0) - M) hsub

/-- Explicit `2 × 2` block formula for `packetCovReduction A C R P {0, 1}` on `Fin 2` with
uniform measurement index `μ`. -/
theorem packetCovReduction_fin_two_pair {μ : Type*} [Fintype μ] [DecidableEq μ]
    (A : Matrix n n ℝ) (C : Fin 2 → Matrix μ n ℝ) (R : Fin 2 → Matrix μ μ ℝ)
    (P : Matrix n n ℝ) :
    packetCovReduction A C R P ({0, 1} : Finset (Fin 2)) =
      A * P * (Matrix.fromRows (C 0) (C 1))ᵀ *
        (Matrix.fromBlocks (C 0 * P * (C 0)ᵀ + R 0) (C 0 * P * (C 1)ᵀ)
          (C 1 * P * (C 0)ᵀ) (C 1 * P * (C 1)ᵀ + R 1))⁻¹ *
        Matrix.fromRows (C 0) (C 1) * P * Aᵀ := by
  let e : μ ⊕ μ ≃ ((j : {j : Fin 2 // j ∈ ({0, 1} : Finset (Fin 2))}) × μ) :=
    { toFun := fun
        | Sum.inl r => ⟨⟨0, by decide⟩, r⟩
        | Sum.inr r => ⟨⟨1, by decide⟩, r⟩
      invFun := fun ⟨⟨j, hj⟩, r⟩ ↦
        if j = 0 then Sum.inl r else Sum.inr r
      left_inv := fun
        | Sum.inl _ => rfl
        | Sum.inr _ => rfl
      right_inv := fun ⟨⟨j, hj⟩, r⟩ ↦ by
        fin_cases j <;> rfl }
  have hF : subsetSensorObs C ({0, 1} : Finset (Fin 2)) =
      (Matrix.fromRows (C 0) (C 1)).submatrix e.symm id := by
    ext ⟨⟨j, hj⟩, r⟩ k
    fin_cases j <;> simp [e, subsetSensorObs_apply]
  have hG : subsetSensorNoise R ({0, 1} : Finset (Fin 2)) =
      (Matrix.fromBlocks (R 0) 0 0 (R 1)).submatrix e.symm e.symm := by
    ext ⟨⟨j₁, hj₁⟩, r₁⟩ ⟨⟨j₂, hj₂⟩, r₂⟩
    fin_cases j₁ <;> fin_cases j₂ <;>
      simp [e, subsetSensorNoise_apply_same, subsetSensorNoise_apply_of_ne]
  have hsub := kalmanCovarianceStep_submatrix_equiv e.symm A (Matrix.fromRows (C 0) (C 1)) 0
    (Matrix.fromBlocks (R 0) 0 0 (R 1)) P
  rw [← hF, ← hG] at hsub
  have hsub1 : packetKalmanCovStep A 0 C R P ({0, 1} : Finset (Fin 2)) =
      kalmanCovarianceStep A (Matrix.fromRows (C 0) (C 1)) 0
        (Matrix.fromBlocks (R 0) 0 0 (R 1)) P := by
    rwa [packetKalmanCovStep_eq_kalmanCovarianceStep]
  rw [packetKalmanCovStep_eq_sub, kalmanCovarianceStep_eq_sub_predictorKalmanGain,
    predictorKalmanGain_def] at hsub1
  have hblock : Matrix.fromRows (C 0) (C 1) * P * (Matrix.fromRows (C 0) (C 1))ᵀ +
      Matrix.fromBlocks (R 0) 0 0 (R 1) =
      Matrix.fromBlocks (C 0 * P * (C 0)ᵀ + R 0) (C 0 * P * (C 1)ᵀ)
        (C 1 * P * (C 0)ᵀ) (C 1 * P * (C 1)ᵀ + R 1) := by
    rw [Matrix.transpose_fromRows, Matrix.fromRows_mul, Matrix.fromRows_mul_fromCols,
      Matrix.fromBlocks_add]
    simp [Matrix.mul_assoc]
  rw [hblock] at hsub1
  simpa using congrArg (fun M ↦ (A * P * Aᵀ + 0) - M) hsub1

/-- Loewner antitonicity of `expectedErrorCov` on `Fin 2` in the arrival probabilities `lam`. -/
theorem expectedErrorCov_fin_two_antitone {ms : Fin 2 → Type*} [∀ j, Fintype (ms j)]
    [∀ j, DecidableEq (ms j)] (A Q : Matrix n n ℝ) (C : ∀ j, Matrix (ms j) n ℝ)
    {R : ∀ j, Matrix (ms j) (ms j) ℝ} {P : Matrix n n ℝ} (hP : P.PosSemidef)
    (hR : ∀ j, (R j).PosDef) {lam₁ lam₂ : Fin 2 → ℝ}
    (hlam₁ : ∀ j, lam₁ j ∈ Set.Icc 0 1) (hlam₂ : ∀ j, lam₂ j ∈ Set.Icc 0 1)
    (hle : ∀ j, lam₁ j ≤ lam₂ j) :
    expectedErrorCov A Q C R P lam₂ ≤ expectedErrorCov A Q C R P lam₁ := by
  have hM01_0 : packetCovReduction A C R P {0} ≤ packetCovReduction A C R P {0, 1} :=
    packetCovReduction_mono_subset A C hP hR (by decide)
  have hM01_1 : packetCovReduction A C R P {1} ≤ packetCovReduction A C R P {0, 1} :=
    packetCovReduction_mono_subset A C hP hR (by decide)
  have hM0_nn : 0 ≤ packetCovReduction A C R P {0} :=
    (posSemidef_packetCovReduction A C hP hR {0}).nonneg
  have hM1_nn : 0 ≤ packetCovReduction A C R P {1} :=
    (posSemidef_packetCovReduction A C hP hR {1}).nonneg
  have hDiffStep : ∀ {p₁ p₂ q : ℝ}, q ∈ Set.Icc 0 1 → p₁ ≤ p₂ →
      let l₁ : Fin 2 → ℝ := ![p₁, q]
      let l₂ : Fin 2 → ℝ := ![p₂, q]
      expectedErrorCov A Q C R P l₂ ≤ expectedErrorCov A Q C R P l₁ := by
    intro p₁ p₂ q hq hp
    dsimp only
    rw [expectedErrorCov_fin_two, expectedErrorCov_fin_two, Matrix.le_iff]
    set M01 := packetCovReduction A C R P {0, 1}
    set M0 := packetCovReduction A C R P {0}
    set M1 := packetCovReduction A C R P {1}
    have hsub : (A * P * Aᵀ + Q - (![p₁, q] 0 * ![p₁, q] 1) • M01 -
          (![p₁, q] 0 * (1 - ![p₁, q] 1)) • M0 - ((1 - ![p₁, q] 0) * ![p₁, q] 1) • M1) -
        (A * P * Aᵀ + Q - (![p₂, q] 0 * ![p₂, q] 1) • M01 -
          (![p₂, q] 0 * (1 - ![p₂, q] 1)) • M0 - ((1 - ![p₂, q] 0) * ![p₂, q] 1) • M1) =
        ((p₂ - p₁) * q) • (M01 - M1) + ((p₂ - p₁) * (1 - q)) • M0 := by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, smul_sub]
      module
    rw [hsub]
    have hp_nn : 0 ≤ p₂ - p₁ := sub_nonneg.mpr hp
    have hq0 : 0 ≤ (p₂ - p₁) * q := mul_nonneg hp_nn hq.1
    have hq1 : 0 ≤ (p₂ - p₁) * (1 - q) := mul_nonneg hp_nn (sub_nonneg.mpr hq.2)
    have hT1 : (0 : Matrix n n ℝ) ≤ ((p₂ - p₁) * q) • (M01 - M1) := by
      rw [Matrix.nonneg_iff_posSemidef]
      exact (Matrix.le_iff.mp hM01_1).smul hq0
    have hT2 : (0 : Matrix n n ℝ) ≤ ((p₂ - p₁) * (1 - q)) • M0 := by
      rw [Matrix.nonneg_iff_posSemidef]
      exact hM0_nn.posSemidef.smul hq1
    exact (add_nonneg hT1 hT2).posSemidef
  have hDiffStep2 : ∀ {p q₁ q₂ : ℝ}, p ∈ Set.Icc 0 1 → q₁ ≤ q₂ →
      let l₁ : Fin 2 → ℝ := ![p, q₁]
      let l₂ : Fin 2 → ℝ := ![p, q₂]
      expectedErrorCov A Q C R P l₂ ≤ expectedErrorCov A Q C R P l₁ := by
    intro p q₁ q₂ hp hq
    dsimp only
    rw [expectedErrorCov_fin_two, expectedErrorCov_fin_two, Matrix.le_iff]
    set M01 := packetCovReduction A C R P {0, 1}
    set M0 := packetCovReduction A C R P {0}
    set M1 := packetCovReduction A C R P {1}
    have hsub : (A * P * Aᵀ + Q - (![p, q₁] 0 * ![p, q₁] 1) • M01 -
          (![p, q₁] 0 * (1 - ![p, q₁] 1)) • M0 - ((1 - ![p, q₁] 0) * ![p, q₁] 1) • M1) -
        (A * P * Aᵀ + Q - (![p, q₂] 0 * ![p, q₂] 1) • M01 -
          (![p, q₂] 0 * (1 - ![p, q₂] 1)) • M0 - ((1 - ![p, q₂] 0) * ![p, q₂] 1) • M1) =
        (p * (q₂ - q₁)) • (M01 - M0) + ((1 - p) * (q₂ - q₁)) • M1 := by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, smul_sub]
      module
    rw [hsub]
    have hq_nn : 0 ≤ q₂ - q₁ := sub_nonneg.mpr hq
    have hp0 : 0 ≤ p * (q₂ - q₁) := mul_nonneg hp.1 hq_nn
    have hp1 : 0 ≤ (1 - p) * (q₂ - q₁) := mul_nonneg (sub_nonneg.mpr hp.2) hq_nn
    have hT1 : (0 : Matrix n n ℝ) ≤ (p * (q₂ - q₁)) • (M01 - M0) := by
      rw [Matrix.nonneg_iff_posSemidef]
      exact (Matrix.le_iff.mp hM01_0).smul hp0
    have hT2 : (0 : Matrix n n ℝ) ≤ ((1 - p) * (q₂ - q₁)) • M1 := by
      rw [Matrix.nonneg_iff_posSemidef]
      exact hM1_nn.posSemidef.smul hp1
    exact (add_nonneg hT1 hT2).posSemidef
  have hlam₁_eq : lam₁ = ![lam₁ 0, lam₁ 1] := funext fun i ↦ by fin_cases i <;> rfl
  have hlam₂_eq : lam₂ = ![lam₂ 0, lam₂ 1] := funext fun i ↦ by fin_cases i <;> rfl
  rw [hlam₁_eq, hlam₂_eq]
  exact (hDiffStep2 (hlam₂ 0) (hle 1)).trans (hDiffStep (hlam₁ 1) (hle 0))

/-- Collinear base-station clamping on `ℝ`: for two sensors at `0` and `1` with $P \succeq 0$,
$R_j \succ 0$, and distance-decreasing arrival profile `f : ℝ → ℝ` (`AntitoneOn f (Set.Ici 0)`
mapping `Set.Ici 0` into `Set.Icc 0 1`), clamping `x : ℝ` to `max 0 (min 1 x)` achieves a
Loewner-smaller-or-equal `expectedErrorCov`. -/
theorem expectedErrorCov_fin_two_clamp_le {ms : Fin 2 → Type*} [∀ j, Fintype (ms j)]
    [∀ j, DecidableEq (ms j)] (A Q : Matrix n n ℝ) (C : ∀ j, Matrix (ms j) n ℝ)
    {R : ∀ j, Matrix (ms j) (ms j) ℝ} {P : Matrix n n ℝ} (hP : P.PosSemidef)
    (hR : ∀ j, (R j).PosDef) {f : ℝ → ℝ} (hf_anti : AntitoneOn f (Set.Ici 0))
    (hf_mem : ∀ r, 0 ≤ r → f r ∈ Set.Icc 0 1) (x : ℝ) :
    let clamp := max (0 : ℝ) (min 1 x)
    expectedErrorCov A Q C R P ![f |clamp|, f |clamp - 1|] ≤
      expectedErrorCov A Q C R P ![f |x|, f |x - 1|] := by
  intro clamp
  have hlam₁_mem : ∀ j : Fin 2, (![f |x|, f |x - 1|] : Fin 2 → ℝ) j ∈ Set.Icc 0 1 := by
    intro j; fin_cases j <;> exact hf_mem _ (abs_nonneg _)
  have hlam₂_mem : ∀ j : Fin 2, (![f |clamp|, f |clamp - 1|] : Fin 2 → ℝ) j ∈ Set.Icc 0 1 := by
    intro j; fin_cases j <;> exact hf_mem _ (abs_nonneg _)
  have hle : ∀ j : Fin 2,
      (![f |x|, f |x - 1|] : Fin 2 → ℝ) j ≤ (![f |clamp|, f |clamp - 1|] : Fin 2 → ℝ) j := by
    intro j
    fin_cases j
    · refine hf_anti (abs_nonneg clamp) (abs_nonneg x) ?_
      dsimp only [clamp]
      rcases le_total x 0 with hx0 | hx0
      · rw [min_eq_right (hx0.trans zero_le_one), max_eq_left hx0, abs_zero]
        exact abs_nonneg x
      · rcases le_total x 1 with hx1 | hx1
        · rw [min_eq_right hx1, max_eq_right hx0]
        · rw [min_eq_left hx1, max_eq_right zero_le_one, abs_of_nonneg (zero_le_one' ℝ),
            abs_of_nonneg hx0]
          exact hx1
    · refine hf_anti (abs_nonneg (clamp - 1)) (abs_nonneg (x - 1)) ?_
      dsimp only [clamp]
      rcases le_total x 0 with hx0 | hx0
      · rw [min_eq_right (hx0.trans zero_le_one), max_eq_left hx0, zero_sub, abs_neg, abs_one,
          abs_of_nonpos (sub_nonpos.mpr (hx0.trans zero_le_one))]
        linarith
      · rcases le_total x 1 with hx1 | hx1
        · rw [min_eq_right hx1, max_eq_right hx0]
        · rw [min_eq_left hx1, max_eq_right zero_le_one, sub_self, abs_zero]
          exact abs_nonneg _
  exact expectedErrorCov_fin_two_antitone A Q C hP hR hlam₁_mem hlam₂_mem hle

/-- Collinear `[0, 1]` base-station clamping: when $P \succeq 0$, $R_j \succ 0$, and `f : ℝ → ℝ`
is antitone on `Set.Ici 0` with values in `Set.Icc 0 1`, clamping any `x : ℝ` to
`clamp = max 0 (min 1 x) ∈ Set.Icc 0 1` yields the `[0, 1]` arrival vector
`![f clamp, f (1 - clamp)]` with Loewner-smaller-or-equal `expectedErrorCov` than
`![f |x|, f |x - 1|]`. -/
theorem expectedErrorCov_fin_two_clamp_Icc_le {ms : Fin 2 → Type*} [∀ j, Fintype (ms j)]
    [∀ j, DecidableEq (ms j)] (A Q : Matrix n n ℝ) (C : ∀ j, Matrix (ms j) n ℝ)
    {R : ∀ j, Matrix (ms j) (ms j) ℝ} {P : Matrix n n ℝ} (hP : P.PosSemidef)
    (hR : ∀ j, (R j).PosDef) {f : ℝ → ℝ} (hf_anti : AntitoneOn f (Set.Ici 0))
    (hf_mem : ∀ r, 0 ≤ r → f r ∈ Set.Icc 0 1) (x : ℝ) :
    let clamp := max (0 : ℝ) (min 1 x)
    clamp ∈ Set.Icc (0 : ℝ) 1 ∧
      expectedErrorCov A Q C R P ![f clamp, f (1 - clamp)] ≤
        expectedErrorCov A Q C R P ![f |x|, f |x - 1|] := by
  intro clamp
  have hmem : clamp ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  refine ⟨hmem, ?_⟩
  have habs0 : |clamp| = clamp := abs_of_nonneg hmem.1
  have habs1 : |clamp - 1| = 1 - clamp := by
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hmem.2)]
  have hvec : (![f clamp, f (1 - clamp)] : Fin 2 → ℝ) = ![f |clamp|, f |clamp - 1|] := by
    rw [habs0, habs1]
  rw [hvec]
  exact expectedErrorCov_fin_two_clamp_le A Q C hP hR hf_anti hf_mem x

end FinTwoBridge
end BernoulliPacketArrivals
end Papers.arxiv_0809_4089
