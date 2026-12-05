module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ufuk Topcu, Kenneth Hsu, and Kameshwar Poolla, "On Base Station Localization for State Estimation
over Lossy Networks", arXiv:0809.4089 (v1), https://arxiv.org/abs/0809.4089. Original paper
copyright (c) 2008 the author(s), licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties (see Sections 5-6 of
https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_0809_4089.LoewnerConcavity
public import Papers.arxiv_0809_4089.PacketLossKalman

/-!
# Homogeneous Two-Sensor Base-Station Localization

For two identical vector-valued sensors located at `0` and `1` with common observation matrix
`C : Matrix m n ℝ`, common positive definite measurement-noise covariance `R : Matrix m m ℝ`, and
distance-dependent Bernoulli packet-arrival profile `f : ℝ → ℝ` (`λ₀ = f(d)`, `λ₁ = f(1 - d)`),
this module connects the subset-indexed packet-loss Kalman covariance step `packetKalmanCovStep`
and conditional expected error covariance `expectedErrorCov` to the closed-form matrices `M₁`,
`M₂`, `S`, and `J_{k+1}(d)`, establishes the Loewner comparison chain `0 ≤ M₁ ≤ M₂ ≤ 2 • M₁` and
the four-term entrywise second-derivative formula, and proves Loewner matrix concavity on `[0, 1]`
and endpoint optimality at the sensor locations `{0, 1}` (as well as over all collinear locations
on `ℝ`).

## Main declarations

All declarations below live in `namespace Papers.«arxiv-0809.4089»`:

- `homogSensorCovOne`, `homogSensorCovTwo`, `homogPriorStepCov`, `homogExpectedCov`,
  `homogExpectedCov_eq_twoSensorMatrixCombo`: single-sensor covariance reduction `M₁`, two-sensor
  covariance reduction `M₂` (with halved noise covariance `(1 / 2) • R`), open-loop prior
  covariance step `S = A P Aᵀ + Q`, and homogeneous expected error covariance `J_{k+1}(d)`.
- `packetCovReduction_homog_both`, `packetKalmanCovStep_homog_both`,
  `packetSubsetProb_homog_both`, `packetCovReduction_homog_singleton`,
  `packetKalmanCovStep_homog_singleton`, `packetSubsetProb_homog_singletons_add`,
  `packetKalmanCovStep_homog_empty`, `packetSubsetProb_homog_empty`, `expectedErrorCov_homog_eq`,
  `homogExpectedCov_ne_swapped_witness`: exact evaluation of the four subset events (`{0, 1}`,
  `{0}`, `{1}`, `∅`), identity between `expectedErrorCov` and `homogExpectedCov`, and a
  positive-definite counterexample to the transposed display.
- `posSemidef_homogSensorCovOne`, `homogSensorCovOne_le_two`, `homogSensorCovTwo_le_two_smul`,
  `entryDerivWithin2_homogExpectedCov`, `entryDerivWithin2_homogExpectedCov_nonpos`: Loewner
  comparison chain `0 ≤ M₁ ≤ M₂ ≤ 2 • M₁`, exact four-term second-derivative identity, and Loewner
  nonpositivity `J''(d) ≤ 0`.
- `concaveOn_homogExpectedCov_of_deriv2`, `concaveOn_expectedErrorCov_homog_of_deriv2`,
  `concaveOn_homogExpectedCov`, `concaveOn_expectedErrorCov_homog`: Loewner matrix concavity of
  `J_{k+1}(d)` and `expectedErrorCov` on `[0, 1]`, both under the paper's twice-differentiable
  hypotheses and in differentiability-free form.
- `homogExpectedCov_one_sub`, `homogExpectedCov_zero_eq_one`, `homogExpectedCov_zero_of_eq_one`,
  `isLeast_homogExpectedCov_zero_and_one_of_deriv2`,
  `isLeast_expectedErrorCov_homog_zero_and_one_of_deriv2`,
  `exists_sensor_isLeast_homogExpectedCov_of_deriv2`, `isLeast_homogExpectedCov_zero_and_one`,
  `isLeast_expectedErrorCov_homog_zero_and_one`,
  `isLeast_range_expectedErrorCov_homog_zero_and_one`: reflection symmetry `J(1 - d) = J(d)` and
  Loewner endpoint optimality at sensor locations `0` and `1` over `[0, 1]` and over all collinear
  base-station positions `x ∈ ℝ`.

## Source correspondence

- `base_station.tex`:
  - Section 3.2 (The 2 Sensor Case) and Section 3.2.1 (Vector-valued Measurements, Same
    Covariances): `homogSensorCovOne`, `homogSensorCovTwo`, `homogPriorStepCov`,
    `homogExpectedCov`, `homogExpectedCov_eq_twoSensorMatrixCombo`,
    `packetCovReduction_homog_both`, `packetKalmanCovStep_homog_both`,
    `packetSubsetProb_homog_both`, `packetCovReduction_homog_singleton`,
    `packetKalmanCovStep_homog_singleton`, `packetSubsetProb_homog_singletons_add`,
    `packetKalmanCovStep_homog_empty`, `packetSubsetProb_homog_empty`, `expectedErrorCov_homog_eq`.
  - Section 3.2.1 unnumbered expected-covariance display (`base_station.tex:129–132`):
    `expectedErrorCov_homog_eq`, `homogExpectedCov_ne_swapped_witness`.
  - Proposition 1: `posSemidef_homogSensorCovOne`, `homogSensorCovOne_le_two`,
    `homogSensorCovTwo_le_two_smul`, `entryDerivWithin2_homogExpectedCov`,
    `entryDerivWithin2_homogExpectedCov_nonpos`, `concaveOn_homogExpectedCov_of_deriv2`,
    `concaveOn_expectedErrorCov_homog_of_deriv2`, `concaveOn_homogExpectedCov`,
    `concaveOn_expectedErrorCov_homog`.
  - Corollary 1: `homogExpectedCov_one_sub`, `homogExpectedCov_zero_eq_one`,
    `homogExpectedCov_zero_of_eq_one`, `isLeast_homogExpectedCov_zero_and_one_of_deriv2`,
    `isLeast_expectedErrorCov_homog_zero_and_one_of_deriv2`,
    `exists_sensor_isLeast_homogExpectedCov_of_deriv2`, `isLeast_homogExpectedCov_zero_and_one`,
    `isLeast_expectedErrorCov_homog_zero_and_one`,
    `isLeast_range_expectedErrorCov_homog_zero_and_one`.

## Formalization notes

- In `base_station.tex` lines 129–132 (Section 3.2.1 unnumbered expected-covariance display), the
  coefficients multiplying $M_1$ and $M_2$ are transposed relative to both the probability table in
  lines 108–115 and the expression $J_{k+1}(d)$ in lines 146–149. Specifically, receiving both
  sensors yields covariance $S - M_2$ with probability $f(d) f(1 - d)$, and receiving exactly one
  sensor yields $S - M_1$ with probability $f(d) - 2 f(d) f(1 - d) + f(1 - d)$, as proved in
  `expectedErrorCov_homog_eq`; `homogExpectedCov_ne_swapped_witness` shows on a scalar
  positive-definite instance with $f(x) = e^{-x}$ at $d = 0$ that `expectedErrorCov` differs from
  the transposed formula.
-/

@[expose] public section

open Matrix ProbabilityTheory Set
open scoped Matrix MatrixOrder

namespace Papers.arxiv_0809_4089

/-! ### Homogeneous Two-Sensor Covariance Matrices and Objective `J_{k+1}(d)` -/

section Definitions

variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]

/-- Single-sensor Riccati covariance reduction
$M_1 = A P C^\top (C P C^\top + R)^{-1} C P A^\top$ for homogeneous vector-valued measurements. -/
noncomputable def homogSensorCovOne (A : Matrix n n ℝ) (C : Matrix m n ℝ) (R : Matrix m m ℝ)
    (P : Matrix n n ℝ) : Matrix n n ℝ :=
  A * P * Cᵀ * (C * P * Cᵀ + R)⁻¹ * C * P * Aᵀ

lemma homogSensorCovOne_def (A : Matrix n n ℝ) (C : Matrix m n ℝ) (R : Matrix m m ℝ)
    (P : Matrix n n ℝ) :
    homogSensorCovOne A C R P = A * P * Cᵀ * (C * P * Cᵀ + R)⁻¹ * C * P * Aᵀ := rfl

@[simp, grind =]
lemma homogSensorCovOne_apply (A : Matrix n n ℝ) (C : Matrix m n ℝ) (R : Matrix m m ℝ)
    (P : Matrix n n ℝ) (i j : n) :
    homogSensorCovOne A C R P i j = (A * P * Cᵀ * (C * P * Cᵀ + R)⁻¹ * C * P * Aᵀ) i j := rfl

/-- Two-sensor Riccati covariance reduction
$M_2 = A P C^\top (C P C^\top + \tfrac{1}{2} R)^{-1} C P A^\top$ obtained when measurements from
both identical sensors arrive simultaneously. -/
noncomputable def homogSensorCovTwo (A : Matrix n n ℝ) (C : Matrix m n ℝ) (R : Matrix m m ℝ)
    (P : Matrix n n ℝ) : Matrix n n ℝ :=
  A * P * Cᵀ * (C * P * Cᵀ + (1 / 2 : ℝ) • R)⁻¹ * C * P * Aᵀ

lemma homogSensorCovTwo_def (A : Matrix n n ℝ) (C : Matrix m n ℝ) (R : Matrix m m ℝ)
    (P : Matrix n n ℝ) :
    homogSensorCovTwo A C R P =
      A * P * Cᵀ * (C * P * Cᵀ + (1 / 2 : ℝ) • R)⁻¹ * C * P * Aᵀ := rfl

@[simp, grind =]
lemma homogSensorCovTwo_apply (A : Matrix n n ℝ) (C : Matrix m n ℝ) (R : Matrix m m ℝ)
    (P : Matrix n n ℝ) (i j : n) :
    homogSensorCovTwo A C R P i j =
      (A * P * Cᵀ * (C * P * Cᵀ + (1 / 2 : ℝ) • R)⁻¹ * C * P * Aᵀ) i j := rfl

end Definitions

section PriorStep

variable {n : Type*} [Fintype n]

/-- Open-loop one-step state-prediction error covariance $S = A P A^\top + Q$ when all sensor
packets are lost. -/
def homogPriorStepCov (A Q P : Matrix n n ℝ) : Matrix n n ℝ :=
  A * P * Aᵀ + Q

lemma homogPriorStepCov_def (A Q P : Matrix n n ℝ) :
    homogPriorStepCov A Q P = A * P * Aᵀ + Q := rfl

@[simp, grind =]
lemma homogPriorStepCov_apply (A Q P : Matrix n n ℝ) (i j : n) :
    homogPriorStepCov A Q P i j = (A * P * Aᵀ + Q) i j := rfl

end PriorStep

section ExpectedCovDef

variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]

/-- Homogeneous two-sensor expected conditional one-step error covariance
$J_{k+1}(d) = S - f(d) f(1 - d) M_2 - (f(d) - 2 f(d) f(1 - d) + f(1 - d)) M_1$ at base-station
location $d \in \mathbb{R}$ under packet-arrival profile $f : \mathbb{R} \to \mathbb{R}$. -/
noncomputable def homogExpectedCov (A Q : Matrix n n ℝ) (C : Matrix m n ℝ) (R : Matrix m m ℝ)
    (P : Matrix n n ℝ) (f : ℝ → ℝ) (d : ℝ) : Matrix n n ℝ :=
  homogPriorStepCov A Q P - (f d * f (1 - d)) • homogSensorCovTwo A C R P -
    (f d - 2 * f d * f (1 - d) + f (1 - d)) • homogSensorCovOne A C R P

lemma homogExpectedCov_def (A Q : Matrix n n ℝ) (C : Matrix m n ℝ) (R : Matrix m m ℝ)
    (P : Matrix n n ℝ) (f : ℝ → ℝ) (d : ℝ) :
    homogExpectedCov A Q C R P f d =
      homogPriorStepCov A Q P - (f d * f (1 - d)) • homogSensorCovTwo A C R P -
        (f d - 2 * f d * f (1 - d) + f (1 - d)) • homogSensorCovOne A C R P := rfl

@[simp, grind =]
lemma homogExpectedCov_apply (A Q : Matrix n n ℝ) (C : Matrix m n ℝ) (R : Matrix m m ℝ)
    (P : Matrix n n ℝ) (f : ℝ → ℝ) (d : ℝ) (i j : n) :
    homogExpectedCov A Q C R P f d i j =
      homogPriorStepCov A Q P i j - f d * f (1 - d) * homogSensorCovTwo A C R P i j -
        (f d - 2 * f d * f (1 - d) + f (1 - d)) * homogSensorCovOne A C R P i j := rfl

/-- Representation of `homogExpectedCov` as a specialization of `twoSensorMatrixCombo` with
joint gain `M₂` and equal single-sensor gains `M₁`. -/
theorem homogExpectedCov_eq_twoSensorMatrixCombo (A Q : Matrix n n ℝ) (C : Matrix m n ℝ)
    (R : Matrix m m ℝ) (P : Matrix n n ℝ) (f : ℝ → ℝ) (d : ℝ) :
    homogExpectedCov A Q C R P f d =
      twoSensorMatrixCombo (homogPriorStepCov A Q P) (homogSensorCovTwo A C R P)
        (homogSensorCovOne A C R P) (homogSensorCovOne A C R P) f d := by
  rw [homogExpectedCov_def, ← twoSensorMatrixCombo_same]

end ExpectedCovDef

/-! ### Subset-Event Table Evaluation, Bridge to `expectedErrorCov`, and Erratum Witness -/

private lemma posSemidef_obs_prior {n m : Type*} [Fintype n] [Finite m] (C : Matrix m n ℝ)
    {P : Matrix n n ℝ} (hP : P.PosSemidef) :
    (C * P * Cᵀ).PosSemidef := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hP.mul_mul_conjTranspose_same C

section SubsetTableBridge

variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]

/-- When both identical sensors `{0, 1}` deliver packets and $P \succeq 0$, $R \succ 0$, the
`2 × 2` block covariance reduction `packetCovReduction` collapses to `homogSensorCovTwo` (`M₂`)
with halved measurement noise `(1 / 2) • R`. -/
theorem packetCovReduction_homog_both (A : Matrix n n ℝ) (C : Matrix m n ℝ)
    {R : Matrix m m ℝ} {P : Matrix n n ℝ} (hP : P.PosSemidef) (hR : R.PosDef) :
    packetCovReduction A (fun _ : Fin 2 ↦ C) (fun _ ↦ R) P {0, 1} =
      homogSensorCovTwo A C R P := by
  rw [packetCovReduction_fin_two_pair, homogSensorCovTwo_def]
  have hred := fromRows_transpose_mul_fromBlocks_inv_mul_fromRows
    (posSemidef_obs_prior C hP) hR C
  calc
    A * P * (Matrix.fromRows C C)ᵀ *
        (Matrix.fromBlocks (C * P * Cᵀ + R) (C * P * Cᵀ) (C * P * Cᵀ) (C * P * Cᵀ + R))⁻¹ *
        Matrix.fromRows C C * P * Aᵀ
      = A * P * ((Matrix.fromRows C C)ᵀ *
          (Matrix.fromBlocks (C * P * Cᵀ + R) (C * P * Cᵀ) (C * P * Cᵀ) (C * P * Cᵀ + R))⁻¹ *
          Matrix.fromRows C C) * P * Aᵀ := by
        simp only [Matrix.mul_assoc]
    _ = A * P * (Cᵀ * (C * P * Cᵀ + (1 / 2 : ℝ) • R)⁻¹ * C) * P * Aᵀ := by rw [hred]
    _ = A * P * Cᵀ * (C * P * Cᵀ + (1 / 2 : ℝ) • R)⁻¹ * C * P * Aᵀ := by
        simp only [Matrix.mul_assoc]

/-- Conditional one-step error covariance `S - M₂` when packets from both identical sensors
`{0, 1}` arrive ($P \succeq 0$, $R \succ 0$). -/
theorem packetKalmanCovStep_homog_both (A Q : Matrix n n ℝ) (C : Matrix m n ℝ)
    {R : Matrix m m ℝ} {P : Matrix n n ℝ} (hP : P.PosSemidef) (hR : R.PosDef) :
    packetKalmanCovStep A Q (fun _ : Fin 2 ↦ C) (fun _ ↦ R) P {0, 1} =
      homogPriorStepCov A Q P - homogSensorCovTwo A C R P := by
  rw [packetKalmanCovStep_eq_sub, packetCovReduction_homog_both A C hP hR, homogPriorStepCov_def]

/-- Bernoulli arrival probability $f(d) f(1 - d)$ of receiving packets from both sensors `{0, 1}`
at base-station position `d`. -/
theorem packetSubsetProb_homog_both (f : ℝ → ℝ) (d : ℝ) :
    packetSubsetProb ![f d, f (1 - d)] ({0, 1} : Finset (Fin 2)) = f d * f (1 - d) := by
  rw [packetSubsetProb_def]
  have hc : (Finset.univ \ ({0, 1} : Finset (Fin 2))) = ∅ := by decide
  rw [hc, Finset.prod_empty, mul_one, Finset.prod_pair (by decide)]
  rfl

/-- Single-sensor covariance reduction `packetCovReduction ... {i} = M₁` for either sensor
`i : Fin 2` in a homogeneous two-sensor system. -/
theorem packetCovReduction_homog_singleton (A : Matrix n n ℝ) (C : Matrix m n ℝ)
    (R : Matrix m m ℝ) (P : Matrix n n ℝ) (i : Fin 2) :
    packetCovReduction A (fun _ : Fin 2 ↦ C) (fun _ ↦ R) P {i} =
      homogSensorCovOne A C R P := by
  rw [packetCovReduction_singleton, homogSensorCovOne_def]

/-- Conditional one-step error covariance `S - M₁` when exactly one sensor `i : Fin 2` delivers
its packet. -/
theorem packetKalmanCovStep_homog_singleton (A Q : Matrix n n ℝ) (C : Matrix m n ℝ)
    (R : Matrix m m ℝ) (P : Matrix n n ℝ) (i : Fin 2) :
    packetKalmanCovStep A Q (fun _ : Fin 2 ↦ C) (fun _ ↦ R) P {i} =
      homogPriorStepCov A Q P - homogSensorCovOne A C R P := by
  rw [packetKalmanCovStep_eq_sub, packetCovReduction_homog_singleton, homogPriorStepCov_def]

/-- Combined probability $f(d) - 2 f(d) f(1 - d) + f(1 - d)$ that exactly one of the two sensors
delivers its packet (`{0}` or `{1}`). -/
theorem packetSubsetProb_homog_singletons_add (f : ℝ → ℝ) (d : ℝ) :
    packetSubsetProb ![f d, f (1 - d)] ({0} : Finset (Fin 2)) +
      packetSubsetProb ![f d, f (1 - d)] ({1} : Finset (Fin 2)) =
      f d - 2 * f d * f (1 - d) + f (1 - d) := by
  rw [packetSubsetProb_def, packetSubsetProb_def]
  have hc0 : (Finset.univ \ ({0} : Finset (Fin 2))) = {1} := by decide
  have hc1 : (Finset.univ \ ({1} : Finset (Fin 2))) = {0} := by decide
  rw [hc0, hc1, Finset.prod_singleton, Finset.prod_singleton, Finset.prod_singleton,
    Finset.prod_singleton]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- Conditional one-step error covariance `S = A P Aᵀ + Q` when packets from both sensors are
lost (`ω = ∅`). -/
theorem packetKalmanCovStep_homog_empty (A Q : Matrix n n ℝ) (C : Matrix m n ℝ)
    (R : Matrix m m ℝ) (P : Matrix n n ℝ) :
    packetKalmanCovStep A Q (fun _ : Fin 2 ↦ C) (fun _ ↦ R) P ∅ =
      homogPriorStepCov A Q P := by
  rw [packetKalmanCovStep_empty, homogPriorStepCov_def]

/-- Probability $(1 - f(d)) (1 - f(1 - d))$ that packets from both sensors are lost (`ω = ∅`). -/
theorem packetSubsetProb_homog_empty (f : ℝ → ℝ) (d : ℝ) :
    packetSubsetProb ![f d, f (1 - d)] (∅ : Finset (Fin 2)) =
      (1 - f d) * (1 - f (1 - d)) := by
  rw [packetSubsetProb_def, Finset.prod_empty, one_mul, Finset.sdiff_empty, Fin.prod_univ_two]
  rfl

/-- For two identical sensors with $P \succeq 0$, $R \succ 0$, and arrival probabilities
`![f d, f (1 - d)]`, the subset-summed `expectedErrorCov` equals `homogExpectedCov A Q C R P f d`.
-/
theorem expectedErrorCov_homog_eq (A Q : Matrix n n ℝ) (C : Matrix m n ℝ)
    {R : Matrix m m ℝ} {P : Matrix n n ℝ} (hP : P.PosSemidef) (hR : R.PosDef)
    (f : ℝ → ℝ) (d : ℝ) :
    expectedErrorCov A Q (fun _ : Fin 2 ↦ C) (fun _ ↦ R) P ![f d, f (1 - d)] =
      homogExpectedCov A Q C R P f d := by
  rw [expectedErrorCov_fin_two, packetCovReduction_homog_both A C hP hR,
    packetCovReduction_homog_singleton A C R P 0, packetCovReduction_homog_singleton A C R P 1,
    ← homogPriorStepCov_def]
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    smul_eq_mul, homogExpectedCov_apply]
  ring

/-- Counterexample showing that on a positive-definite scalar system (`A = Q = P = C = R = 1`)
with convex antitone arrival profile $f(x) = e^{-x}$ (`f 0 = 1`) at $d = 0 \in [0, 1]$, the true
conditional expectation `expectedErrorCov` is strictly unequal to the formula obtained by swapping
`M₁` and `M₂`. -/
theorem homogExpectedCov_ne_swapped_witness :
    let A : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Q : Matrix (Fin 1) (Fin 1) ℝ := 1
    let P : Matrix (Fin 1) (Fin 1) ℝ := 1
    let C : Matrix (Fin 1) (Fin 1) ℝ := 1
    let R : Matrix (Fin 1) (Fin 1) ℝ := 1
    let f : ℝ → ℝ := fun x ↦ Real.exp (-x)
    let d : ℝ := 0
    d ∈ Icc (0 : ℝ) 1 ∧ P.PosDef ∧ Q.PosDef ∧ R.PosDef ∧ IsUnit A ∧ C ≠ 0 ∧
      MapsTo f (Icc 0 1) (Icc 0 1) ∧ ConvexOn ℝ (Icc 0 1) f ∧ AntitoneOn f (Icc 0 1) ∧
      f 0 = 1 ∧
      expectedErrorCov A Q (fun _ : Fin 2 ↦ C) (fun _ ↦ R) P ![f d, f (1 - d)] ≠
        homogPriorStepCov A Q P -
          (f d * f (1 - d)) • homogSensorCovOne A C R P -
          (f d - 2 * f d * f (1 - d) + f (1 - d)) • homogSensorCovTwo A C R P := by
  intro A Q P C R f d
  have hP : P.PosDef := Matrix.PosDef.one
  have hQ : Q.PosDef := Matrix.PosDef.one
  have hR : R.PosDef := Matrix.PosDef.one
  have hC : C ≠ 0 :=
    fun h ↦ (one_ne_zero (α := ℝ)) (by simpa [C] using congr_fun (congr_fun h 0) 0)
  have hf_maps : MapsTo f (Icc 0 1) (Icc 0 1) := fun x hx ↦
    ⟨(Real.exp_pos (-x)).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx.1)⟩
  have hf_conv : ConvexOn ℝ (Icc 0 1) f := by
    refine ⟨convex_Icc 0 1, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have hlin : -(a • x + b • y) = a • (-x) + b • (-y) := by
      simp only [smul_eq_mul]; ring
    dsimp only [f]
    rw [hlin]
    exact convexOn_exp.2 (mem_univ _) (mem_univ _) ha hb hab
  have hf_anti : AntitoneOn f (Icc 0 1) := fun x _ y _ hxy ↦
    Real.exp_le_exp.mpr (neg_le_neg hxy)
  have hf₀ : f 0 = 1 := by simp [f]
  refine ⟨left_mem_Icc.mpr zero_le_one, hP, hQ, hR, isUnit_one, hC, hf_maps, hf_conv, hf_anti,
    hf₀, ?_⟩
  rw [expectedErrorCov_homog_eq A Q C hP.posSemidef hR f d]
  intro hEq
  have hEntry := congr_fun (congr_fun hEq 0) 0
  have hInv1 : ((1 : Matrix (Fin 1) (Fin 1) ℝ) + 1)⁻¹ =
      (1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    apply Matrix.inv_eq_right_inv
    rw [← two_smul ℝ (1 : Matrix (Fin 1) (Fin 1) ℝ), Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, smul_smul]
    norm_num
  have hInv2 : ((1 : Matrix (Fin 1) (Fin 1) ℝ) + (1 / 2 : ℝ) • 1)⁻¹ =
      (2 / 3 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    apply Matrix.inv_eq_right_inv
    have h32 : (1 : Matrix (Fin 1) (Fin 1) ℝ) + (1 / 2 : ℝ) • 1 =
        (3 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      nth_rw 1 [← one_smul ℝ (1 : Matrix (Fin 1) (Fin 1) ℝ)]
      rw [← add_smul]
      norm_num
    rw [h32, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
    norm_num
  have hM1 : homogSensorCovOne A C R P 0 0 = 1 / 2 := by
    have hMat : homogSensorCovOne A C R P = (1 / 2 : ℝ) • 1 := by
      rw [homogSensorCovOne_def]
      simp only [A, C, R, P, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one, hInv1]
    simp only [hMat, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
  have hM2 : homogSensorCovTwo A C R P 0 0 = 2 / 3 := by
    have hMat : homogSensorCovTwo A C R P = (2 / 3 : ℝ) • 1 := by
      rw [homogSensorCovTwo_def]
      simp only [A, C, R, P, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one, hInv2]
    simp only [hMat, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
  have hS : homogPriorStepCov A Q P 0 0 = 2 := by
    simp only [homogPriorStepCov_apply, A, Q, P, Matrix.transpose_one, Matrix.mul_one,
      Matrix.add_apply, Matrix.one_apply_eq]
    norm_num
  simp only [homogExpectedCov_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, d, sub_zero,
    hf₀, hS, hM1, hM2] at hEntry
  have hexp_neg1 : f 1 = 1 / 2 := by linarith
  have hexp1 : Real.exp 1 = 2 := by
    have hprod : Real.exp 1 * Real.exp (-1) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    dsimp only [f] at hexp_neg1
    rw [hexp_neg1] at hprod
    linarith
  have hlt : (2 : ℝ) < Real.exp 1 := by
    simpa only [one_add_one_eq_two] using Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)
  linarith

end SubsetTableBridge

/-! ### Loewner Chain, Four-Term Second Derivative, Matrix Concavity, and Endpoint Optimality -/

private lemma concaveOn_const_add {n : Type*} {D : Set ℝ} (Q : Matrix n n ℝ)
    {J : ℝ → Matrix n n ℝ} (hJ : ConcaveOn ℝ D J) : ConcaveOn ℝ D (fun d ↦ Q + J d) := by
  refine ⟨hJ.1, fun d₁ hd₁ d₂ hd₂ a b ha hb hab ↦ ?_⟩
  have hle := hJ.2 hd₁ hd₂ ha hb hab
  rw [Matrix.le_iff] at hle ⊢
  have hdiff : Q + J (a • d₁ + b • d₂) - (a • (Q + J d₁) + b • (Q + J d₂)) =
      J (a • d₁ + b • d₂) - (a • J d₁ + b • J d₂) := by
    rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hab, one_smul, add_sub_add_left_eq_sub]
  rwa [hdiff]

section LoewnerAndConcavity

variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]

private lemma homogSensorCovOne_eq_quad (A : Matrix n n ℝ) (C : Matrix m n ℝ)
    (R : Matrix m m ℝ) {P : Matrix n n ℝ} (hP : P.IsSymm) :
    homogSensorCovOne A C R P =
      (C * P * Aᵀ)ᵀ * (C * P * Cᵀ + R)⁻¹ * (C * P * Aᵀ) := by
  rw [homogSensorCovOne_def]
  have hW : (C * P * Aᵀ)ᵀ = A * P * Cᵀ := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_mul, hP.eq,
      Matrix.mul_assoc]
  rw [hW]
  simp only [Matrix.mul_assoc]

private lemma homogSensorCovTwo_eq_quad (A : Matrix n n ℝ) (C : Matrix m n ℝ)
    (R : Matrix m m ℝ) {P : Matrix n n ℝ} (hP : P.IsSymm) :
    homogSensorCovTwo A C R P =
      (C * P * Aᵀ)ᵀ * (C * P * Cᵀ + (1 / 2 : ℝ) • R)⁻¹ * (C * P * Aᵀ) :=
  homogSensorCovOne_eq_quad A C ((1 / 2 : ℝ) • R) hP

/-- Loewner nonnegativity $0 \le M_1$ of the single-sensor covariance reduction when
$P \succeq 0$ and $R \succ 0$. -/
theorem posSemidef_homogSensorCovOne (A : Matrix n n ℝ) (C : Matrix m n ℝ)
    {R : Matrix m m ℝ} {P : Matrix n n ℝ} (hP : P.PosSemidef) (hR : R.PosDef) :
    0 ≤ homogSensorCovOne A C R P := by
  rw [homogSensorCovOne_eq_quad A C R hP.isHermitian.isSymm]
  exact posSemidef_transpose_mul_add_inv_mul (posSemidef_obs_prior C hP) hR (C * P * Aᵀ)

/-- Receiving both identical sensors yields at least as much covariance reduction in Loewner order
as receiving one sensor ($M_1 \le M_2$) when $P \succeq 0$ and $R \succ 0$. -/
theorem homogSensorCovOne_le_two (A : Matrix n n ℝ) (C : Matrix m n ℝ)
    {R : Matrix m m ℝ} {P : Matrix n n ℝ} (hP : P.PosSemidef) (hR : R.PosDef) :
    homogSensorCovOne A C R P ≤ homogSensorCovTwo A C R P := by
  rw [homogSensorCovOne_eq_quad A C R hP.isHermitian.isSymm,
    homogSensorCovTwo_eq_quad A C R hP.isHermitian.isSymm]
  exact transpose_mul_add_inv_mul_le_half (posSemidef_obs_prior C hP) hR (C * P * Aᵀ)

/-- Subadditivity of the two-sensor homogeneous covariance reduction relative to twice the
single-sensor reduction ($M_2 \le 2 \cdot M_1$) when $P \succeq 0$ and $R \succ 0$. -/
theorem homogSensorCovTwo_le_two_smul (A : Matrix n n ℝ) (C : Matrix m n ℝ)
    {R : Matrix m m ℝ} {P : Matrix n n ℝ} (hP : P.PosSemidef) (hR : R.PosDef) :
    homogSensorCovTwo A C R P ≤ (2 : ℝ) • homogSensorCovOne A C R P := by
  rw [homogSensorCovOne_eq_quad A C R hP.isHermitian.isSymm,
    homogSensorCovTwo_eq_quad A C R hP.isHermitian.isSymm]
  exact transpose_mul_add_half_inv_mul_le_two_smul
    (posSemidef_obs_prior C hP) hR (C * P * Aᵀ)

private lemma sub_nonneg_homogSensorCov (A : Matrix n n ℝ) (C : Matrix m n ℝ)
    {R : Matrix m m ℝ} {P : Matrix n n ℝ} (hP : P.PosSemidef) (hR : R.PosDef) :
    0 ≤ homogSensorCovOne A C R P + homogSensorCovOne A C R P - homogSensorCovTwo A C R P := by
  have hle := homogSensorCovTwo_le_two_smul A C hP hR
  rw [two_smul] at hle
  rwa [Matrix.nonneg_iff_posSemidef, ← Matrix.le_iff]

/-- Exact four-term entrywise second-derivative identity on `[0, 1]` for `homogExpectedCov`:
$J''(d) = f''(d)(f(1 - d) - 1) M_1 + f''(1 - d)(f(d) - 1) M_1 - 2 f'(d) f'(1 - d) (2 M_1 - M_2)
+ (f''(d) f(1 - d) + f(d) f''(1 - d)) (M_1 - M_2)$. -/
theorem entryDerivWithin2_homogExpectedCov (A Q : Matrix n n ℝ) (C : Matrix m n ℝ)
    (R : Matrix m m ℝ) (P : Matrix n n ℝ) {f : ℝ → ℝ}
    (hf' : DifferentiableOn ℝ f (Icc (0 : ℝ) 1))
    (hf'' : DifferentiableOn ℝ (derivWithin f (Icc 0 1)) (Icc 0 1))
    {d : ℝ} (hd : d ∈ Icc (0 : ℝ) 1) :
    let f' := derivWithin f (Icc 0 1)
    let f'' := derivWithin f' (Icc 0 1)
    let M₁ := homogSensorCovOne A C R P
    let M₂ := homogSensorCovTwo A C R P
    entryDerivWithin2 (homogExpectedCov A Q C R P f) (Icc 0 1) d =
      (f'' d * (f (1 - d) - 1)) • M₁ + (f'' (1 - d) * (f d - 1)) • M₁ -
        (2 * f' d * f' (1 - d)) • ((2 : ℝ) • M₁ - M₂) +
        (f'' d * f (1 - d) + f d * f'' (1 - d)) • (M₁ - M₂) := by
  intro f' f'' M₁ M₂
  have hfun : homogExpectedCov A Q C R P f =
      twoSensorMatrixCombo (homogPriorStepCov A Q P) M₂ M₁ M₁ f :=
    funext (homogExpectedCov_eq_twoSensorMatrixCombo A Q C R P f)
  rw [hfun]
  exact entryDerivWithin2_twoSensorMatrixCombo_same
    (homogPriorStepCov A Q P) M₂ M₁ hf' hf'' hd

/-- Loewner nonpositivity $J''(d) \le 0$ of the entrywise second derivative of `homogExpectedCov`
on `[0, 1]` when $P \succeq 0$, $R \succ 0$, and $f : [0, 1] \to [0, 1]$ is twice differentiable
within `[0, 1]`, convex, antitone, and satisfies $f(0) = 1$. -/
theorem entryDerivWithin2_homogExpectedCov_nonpos (A Q : Matrix n n ℝ) (C : Matrix m n ℝ)
    {R : Matrix m m ℝ} {P : Matrix n n ℝ} {f : ℝ → ℝ} (hP : P.PosSemidef) (hR : R.PosDef)
    (hf_maps : MapsTo f (Icc 0 1) (Icc 0 1))
    (hf' : DifferentiableOn ℝ f (Icc (0 : ℝ) 1))
    (hf'' : DifferentiableOn ℝ (derivWithin f (Icc 0 1)) (Icc 0 1))
    (hf_conv : ConvexOn ℝ (Icc (0 : ℝ) 1) f) (hf_anti : AntitoneOn f (Icc (0 : ℝ) 1))
    (hf₀ : f 0 = 1) {d : ℝ} (hd : d ∈ Icc (0 : ℝ) 1) :
    entryDerivWithin2 (homogExpectedCov A Q C R P f) (Icc 0 1) d ≤ 0 := by
  have hfun : homogExpectedCov A Q C R P f =
      twoSensorMatrixCombo (homogPriorStepCov A Q P) (homogSensorCovTwo A C R P)
        (homogSensorCovOne A C R P) (homogSensorCovOne A C R P) f :=
    funext (homogExpectedCov_eq_twoSensorMatrixCombo A Q C R P f)
  rw [hfun]
  exact entryDerivWithin2_twoSensorMatrixCombo_nonpos (homogPriorStepCov A Q P)
    (posSemidef_homogSensorCovOne A C hP hR) (posSemidef_homogSensorCovOne A C hP hR)
    (homogSensorCovOne_le_two A C hP hR) (homogSensorCovOne_le_two A C hP hR)
    (sub_nonneg_homogSensorCov A C hP hR) hf_maps hf' hf'' hf_conv hf_anti hf₀ hd

private lemma homogExpectedCov_eq_add_zero_prior (A Q : Matrix n n ℝ) (C : Matrix m n ℝ)
    (R : Matrix m m ℝ) (P : Matrix n n ℝ) (f : ℝ → ℝ) :
    homogExpectedCov A Q C R P f = fun d ↦ Q + homogExpectedCov A 0 C R P f d := by
  ext d i j
  simp only [homogExpectedCov_apply, homogPriorStepCov_apply, Matrix.add_apply, Matrix.zero_apply]
  ring

private lemma isSymm_homogPriorStepCov_zero (A : Matrix n n ℝ) {P : Matrix n n ℝ}
    (hP : P.PosSemidef) : (homogPriorStepCov A 0 P).IsSymm := by
  rw [homogPriorStepCov_def, add_zero, Matrix.IsSymm, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.transpose_mul, hP.isHermitian.isSymm.eq, Matrix.mul_assoc]

/-- Loewner matrix concavity of `homogExpectedCov A Q C R P f` on `[0, 1]` when $P \succeq 0$,
$R \succ 0$, and $f : [0, 1] \to [0, 1]$ is twice differentiable within `[0, 1]`, convex,
antitone, and satisfies $f(0) = 1$ (without any hypothesis on $Q$). -/
theorem concaveOn_homogExpectedCov_of_deriv2 (A Q : Matrix n n ℝ) (C : Matrix m n ℝ)
    {R : Matrix m m ℝ} {P : Matrix n n ℝ} {f : ℝ → ℝ} (hP : P.PosSemidef) (hR : R.PosDef)
    (hf_maps : MapsTo f (Icc 0 1) (Icc 0 1))
    (hf' : DifferentiableOn ℝ f (Icc 0 1))
    (hf'' : DifferentiableOn ℝ (derivWithin f (Icc 0 1)) (Icc 0 1))
    (hf_conv : ConvexOn ℝ (Icc 0 1) f) (hf_anti : AntitoneOn f (Icc 0 1))
    (hf₀ : f 0 = 1) :
    ConcaveOn ℝ (Icc 0 1) (homogExpectedCov A Q C R P f) := by
  rw [homogExpectedCov_eq_add_zero_prior A Q C R P f]
  refine concaveOn_const_add Q ?_
  have hfun : homogExpectedCov A 0 C R P f =
      twoSensorMatrixCombo (homogPriorStepCov A 0 P) (homogSensorCovTwo A C R P)
        (homogSensorCovOne A C R P) (homogSensorCovOne A C R P) f :=
    funext (homogExpectedCov_eq_twoSensorMatrixCombo A 0 C R P f)
  rw [hfun]
  exact concaveOn_twoSensorMatrixCombo_of_deriv2 (isSymm_homogPriorStepCov_zero A hP)
    (posSemidef_homogSensorCovOne A C hP hR) (posSemidef_homogSensorCovOne A C hP hR)
    (homogSensorCovOne_le_two A C hP hR) (homogSensorCovOne_le_two A C hP hR)
    (sub_nonneg_homogSensorCov A C hP hR) hf_maps hf' hf'' hf_conv hf_anti hf₀

/-- Loewner matrix concavity on `[0, 1]` of the subset-summed `expectedErrorCov` for two identical
sensors with arrival probabilities `![f d, f (1 - d)]` under twice differentiability, convexity,
antitonicity, and $f(0) = 1$. -/
theorem concaveOn_expectedErrorCov_homog_of_deriv2 (A Q : Matrix n n ℝ) (C : Matrix m n ℝ)
    {R : Matrix m m ℝ} {P : Matrix n n ℝ} {f : ℝ → ℝ} (hP : P.PosSemidef) (hR : R.PosDef)
    (hf_maps : MapsTo f (Icc 0 1) (Icc 0 1))
    (hf' : DifferentiableOn ℝ f (Icc 0 1))
    (hf'' : DifferentiableOn ℝ (derivWithin f (Icc 0 1)) (Icc 0 1))
    (hf_conv : ConvexOn ℝ (Icc 0 1) f) (hf_anti : AntitoneOn f (Icc 0 1))
    (hf₀ : f 0 = 1) :
    ConcaveOn ℝ (Icc 0 1)
      (fun d ↦ expectedErrorCov A Q (fun _ : Fin 2 ↦ C) (fun _ ↦ R) P ![f d, f (1 - d)]) := by
  have hfun : (fun d ↦ expectedErrorCov A Q (fun _ : Fin 2 ↦ C) (fun _ ↦ R) P ![f d, f (1 - d)]) =
      homogExpectedCov A Q C R P f :=
    funext (expectedErrorCov_homog_eq A Q C hP hR f)
  rw [hfun]
  exact concaveOn_homogExpectedCov_of_deriv2 A Q C hP hR hf_maps hf' hf'' hf_conv hf_anti hf₀

/-- Differentiability-free Loewner matrix concavity of `homogExpectedCov A Q C R P f` on `[0, 1]`
for any convex antitone profile `f` mapping `[0, 1]` into `[0, 1]` when $P \succeq 0$ and
$R \succ 0$ (without assuming differentiability, $f(0) = 1$, or any condition on $Q$). -/
theorem concaveOn_homogExpectedCov (A Q : Matrix n n ℝ) (C : Matrix m n ℝ)
    {R : Matrix m m ℝ} {P : Matrix n n ℝ} {f : ℝ → ℝ} (hP : P.PosSemidef) (hR : R.PosDef)
    (hf_maps : MapsTo f (Icc 0 1) (Icc 0 1))
    (hf_conv : ConvexOn ℝ (Icc 0 1) f) (hf_anti : AntitoneOn f (Icc 0 1)) :
    ConcaveOn ℝ (Icc 0 1) (homogExpectedCov A Q C R P f) := by
  rw [homogExpectedCov_eq_add_zero_prior A Q C R P f]
  refine concaveOn_const_add Q ?_
  have hfun : homogExpectedCov A 0 C R P f =
      twoSensorMatrixCombo (homogPriorStepCov A 0 P) (homogSensorCovTwo A C R P)
        (homogSensorCovOne A C R P) (homogSensorCovOne A C R P) f :=
    funext (homogExpectedCov_eq_twoSensorMatrixCombo A 0 C R P f)
  rw [hfun]
  exact concaveOn_twoSensorMatrixCombo (isSymm_homogPriorStepCov_zero A hP)
    (posSemidef_homogSensorCovOne A C hP hR) (posSemidef_homogSensorCovOne A C hP hR)
    (homogSensorCovOne_le_two A C hP hR) (homogSensorCovOne_le_two A C hP hR)
    (sub_nonneg_homogSensorCov A C hP hR) hf_maps hf_conv hf_anti

/-- Differentiability-free Loewner matrix concavity on `[0, 1]` of `expectedErrorCov` for two
identical sensors with arrival probabilities `![f d, f (1 - d)]` under $P \succeq 0$, $R \succ 0$,
and any convex antitone `f` mapping `[0, 1]` into `[0, 1]`. -/
theorem concaveOn_expectedErrorCov_homog (A Q : Matrix n n ℝ) (C : Matrix m n ℝ)
    {R : Matrix m m ℝ} {P : Matrix n n ℝ} {f : ℝ → ℝ} (hP : P.PosSemidef) (hR : R.PosDef)
    (hf_maps : MapsTo f (Icc 0 1) (Icc 0 1))
    (hf_conv : ConvexOn ℝ (Icc 0 1) f) (hf_anti : AntitoneOn f (Icc 0 1)) :
    ConcaveOn ℝ (Icc 0 1)
      (fun d ↦ expectedErrorCov A Q (fun _ : Fin 2 ↦ C) (fun _ ↦ R) P ![f d, f (1 - d)]) := by
  have hfun : (fun d ↦ expectedErrorCov A Q (fun _ : Fin 2 ↦ C) (fun _ ↦ R) P ![f d, f (1 - d)]) =
      homogExpectedCov A Q C R P f :=
    funext (expectedErrorCov_homog_eq A Q C hP hR f)
  rw [hfun]
  exact concaveOn_homogExpectedCov A Q C hP hR hf_maps hf_conv hf_anti

/-- Reflection symmetry $J_{k+1}(1 - d) = J_{k+1}(d)$ of `homogExpectedCov` about the midpoint
$d = 1 / 2$. -/
theorem homogExpectedCov_one_sub (A Q : Matrix n n ℝ) (C : Matrix m n ℝ) (R : Matrix m m ℝ)
    (P : Matrix n n ℝ) (f : ℝ → ℝ) (d : ℝ) :
    homogExpectedCov A Q C R P f (1 - d) = homogExpectedCov A Q C R P f d := by
  ext i j
  simp only [homogExpectedCov_apply, sub_sub_cancel]
  ring

/-- Equality $J_{k+1}(0) = J_{k+1}(1)$ of `homogExpectedCov` at the two sensor positions `0` and
`1`. -/
theorem homogExpectedCov_zero_eq_one (A Q : Matrix n n ℝ) (C : Matrix m n ℝ) (R : Matrix m m ℝ)
    (P : Matrix n n ℝ) (f : ℝ → ℝ) :
    homogExpectedCov A Q C R P f 0 = homogExpectedCov A Q C R P f 1 := by
  simpa only [sub_zero] using (homogExpectedCov_one_sub A Q C R P f 0).symm

/-- Explicit closed form $S - f(1) M_2 - (1 - f(1)) M_1$ of `homogExpectedCov` at the wired sensor
location $d = 0$ when $f(0) = 1$. -/
theorem homogExpectedCov_zero_of_eq_one (A Q : Matrix n n ℝ) (C : Matrix m n ℝ) (R : Matrix m m ℝ)
    (P : Matrix n n ℝ) {f : ℝ → ℝ} (hf₀ : f 0 = 1) :
    homogExpectedCov A Q C R P f 0 =
      homogPriorStepCov A Q P - f 1 • homogSensorCovTwo A C R P -
        (1 - f 1) • homogSensorCovOne A C R P := by
  ext i j
  simp only [homogExpectedCov_apply, sub_zero, hf₀, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul]
  ring

/-- Both sensor positions `0` and `1` achieve the Loewner-least value of `homogExpectedCov` over
`[0, 1]` when $P \succeq 0$, $R \succ 0$, and $f : [0, 1] \to [0, 1]$ is twice differentiable
within `[0, 1]`, convex, antitone, and satisfies $f(0) = 1$. -/
theorem isLeast_homogExpectedCov_zero_and_one_of_deriv2 (A Q : Matrix n n ℝ) (C : Matrix m n ℝ)
    {R : Matrix m m ℝ} {P : Matrix n n ℝ} {f : ℝ → ℝ} (hP : P.PosSemidef) (hR : R.PosDef)
    (hf_maps : MapsTo f (Icc 0 1) (Icc 0 1))
    (hf' : DifferentiableOn ℝ f (Icc 0 1))
    (hf'' : DifferentiableOn ℝ (derivWithin f (Icc 0 1)) (Icc 0 1))
    (hf_conv : ConvexOn ℝ (Icc 0 1) f) (hf_anti : AntitoneOn f (Icc 0 1))
    (hf₀ : f 0 = 1) :
    IsLeast (homogExpectedCov A Q C R P f '' Icc 0 1) (homogExpectedCov A Q C R P f 0) ∧
      IsLeast (homogExpectedCov A Q C R P f '' Icc 0 1) (homogExpectedCov A Q C R P f 1) :=
  isLeast_Icc_zero_and_one_of_concaveOn_of_eq
    (concaveOn_homogExpectedCov_of_deriv2 A Q C hP hR hf_maps hf' hf'' hf_conv hf_anti hf₀)
    (homogExpectedCov_zero_eq_one A Q C R P f)

/-- Both sensor positions `0` and `1` achieve the Loewner-least value of `expectedErrorCov` over
`[0, 1]` for two identical sensors under twice differentiability, convexity, antitonicity, and
$f(0) = 1$. -/
theorem isLeast_expectedErrorCov_homog_zero_and_one_of_deriv2 (A Q : Matrix n n ℝ)
    (C : Matrix m n ℝ) {R : Matrix m m ℝ} {P : Matrix n n ℝ} {f : ℝ → ℝ} (hP : P.PosSemidef)
    (hR : R.PosDef) (hf_maps : MapsTo f (Icc 0 1) (Icc 0 1))
    (hf' : DifferentiableOn ℝ f (Icc 0 1))
    (hf'' : DifferentiableOn ℝ (derivWithin f (Icc 0 1)) (Icc 0 1))
    (hf_conv : ConvexOn ℝ (Icc 0 1) f) (hf_anti : AntitoneOn f (Icc 0 1))
    (hf₀ : f 0 = 1) :
    let J := fun d ↦ expectedErrorCov A Q (fun _ : Fin 2 ↦ C) (fun _ ↦ R) P ![f d, f (1 - d)]
    IsLeast (J '' Icc 0 1) (J 0) ∧ IsLeast (J '' Icc 0 1) (J 1) := by
  intro J
  have hfun : J = homogExpectedCov A Q C R P f :=
    funext (expectedErrorCov_homog_eq A Q C hP hR f)
  rw [hfun]
  exact isLeast_homogExpectedCov_zero_and_one_of_deriv2 A Q C hP hR hf_maps hf' hf'' hf_conv
    hf_anti hf₀

/-- Existence of an optimal base-station position in the sensor set `{0, 1}` minimizing
`homogExpectedCov` in Loewner order over `[0, 1]` under the twice-differentiable convex antitone
hypotheses. -/
theorem exists_sensor_isLeast_homogExpectedCov_of_deriv2 (A Q : Matrix n n ℝ) (C : Matrix m n ℝ)
    {R : Matrix m m ℝ} {P : Matrix n n ℝ} {f : ℝ → ℝ} (hP : P.PosSemidef) (hR : R.PosDef)
    (hf_maps : MapsTo f (Icc 0 1) (Icc 0 1))
    (hf' : DifferentiableOn ℝ f (Icc 0 1))
    (hf'' : DifferentiableOn ℝ (derivWithin f (Icc 0 1)) (Icc 0 1))
    (hf_conv : ConvexOn ℝ (Icc 0 1) f) (hf_anti : AntitoneOn f (Icc 0 1))
    (hf₀ : f 0 = 1) :
    ∃ d ∈ ({0, 1} : Set ℝ),
      IsLeast (homogExpectedCov A Q C R P f '' Icc 0 1) (homogExpectedCov A Q C R P f d) :=
  ⟨0, mem_insert 0 {1},
    (isLeast_homogExpectedCov_zero_and_one_of_deriv2 A Q C hP hR hf_maps hf' hf'' hf_conv
      hf_anti hf₀).1⟩

/-- Differentiability-free endpoint optimality: both sensor positions `0` and `1` achieve the
Loewner-least value of `homogExpectedCov` over `[0, 1]` for any convex antitone profile `f`
mapping `[0, 1]` into `[0, 1]` when $P \succeq 0$ and $R \succ 0$. -/
theorem isLeast_homogExpectedCov_zero_and_one (A Q : Matrix n n ℝ) (C : Matrix m n ℝ)
    {R : Matrix m m ℝ} {P : Matrix n n ℝ} {f : ℝ → ℝ} (hP : P.PosSemidef) (hR : R.PosDef)
    (hf_maps : MapsTo f (Icc 0 1) (Icc 0 1))
    (hf_conv : ConvexOn ℝ (Icc 0 1) f) (hf_anti : AntitoneOn f (Icc 0 1)) :
    IsLeast (homogExpectedCov A Q C R P f '' Icc 0 1) (homogExpectedCov A Q C R P f 0) ∧
      IsLeast (homogExpectedCov A Q C R P f '' Icc 0 1) (homogExpectedCov A Q C R P f 1) :=
  isLeast_Icc_zero_and_one_of_concaveOn_of_eq
    (concaveOn_homogExpectedCov A Q C hP hR hf_maps hf_conv hf_anti)
    (homogExpectedCov_zero_eq_one A Q C R P f)

/-- Differentiability-free endpoint optimality for `expectedErrorCov` over `[0, 1]` when
$P \succeq 0$, $R \succ 0$, and $f : [0, 1] \to [0, 1]$ is convex and antitone. -/
theorem isLeast_expectedErrorCov_homog_zero_and_one (A Q : Matrix n n ℝ) (C : Matrix m n ℝ)
    {R : Matrix m m ℝ} {P : Matrix n n ℝ} {f : ℝ → ℝ} (hP : P.PosSemidef) (hR : R.PosDef)
    (hf_maps : MapsTo f (Icc 0 1) (Icc 0 1))
    (hf_conv : ConvexOn ℝ (Icc 0 1) f) (hf_anti : AntitoneOn f (Icc 0 1)) :
    let J := fun d ↦ expectedErrorCov A Q (fun _ : Fin 2 ↦ C) (fun _ ↦ R) P ![f d, f (1 - d)]
    IsLeast (J '' Icc 0 1) (J 0) ∧ IsLeast (J '' Icc 0 1) (J 1) := by
  intro J
  have hfun : J = homogExpectedCov A Q C R P f :=
    funext (expectedErrorCov_homog_eq A Q C hP hR f)
  rw [hfun]
  exact isLeast_homogExpectedCov_zero_and_one A Q C hP hR hf_maps hf_conv hf_anti

/-- Global collinear optimality over the entire real line `ℝ`: for two identical sensors at `0` and
`1` with distance-decreasing profile `f : ℝ → ℝ` (`AntitoneOn f (Ici 0)`, mapping `Ici 0` into
`Icc 0 1`, and convex on `Icc 0 1`), both sensor locations `x = 0` and `x = 1` achieve the
Loewner-least value of `expectedErrorCov ... ![f |x|, f |x - 1|]` across all `x : ℝ`. -/
theorem isLeast_range_expectedErrorCov_homog_zero_and_one (A Q : Matrix n n ℝ) (C : Matrix m n ℝ)
    {R : Matrix m m ℝ} {P : Matrix n n ℝ} {f : ℝ → ℝ} (hP : P.PosSemidef) (hR : R.PosDef)
    (hf_anti : AntitoneOn f (Ici 0)) (hf_mem : ∀ r, 0 ≤ r → f r ∈ Icc 0 1)
    (hf_conv : ConvexOn ℝ (Icc 0 1) f) :
    let Jℝ := fun x : ℝ ↦
      expectedErrorCov A Q (fun _ : Fin 2 ↦ C) (fun _ ↦ R) P ![f |x|, f |x - 1|]
    IsLeast (range Jℝ) (Jℝ 0) ∧ IsLeast (range Jℝ) (Jℝ 1) := by
  intro Jℝ
  let J := fun d : ℝ ↦
    expectedErrorCov A Q (fun _ : Fin 2 ↦ C) (fun _ ↦ R) P ![f d, f (1 - d)]
  have hf_maps : MapsTo f (Icc 0 1) (Icc 0 1) := fun _ hr ↦ hf_mem _ hr.1
  have hf_anti_Icc : AntitoneOn f (Icc 0 1) := hf_anti.mono Icc_subset_Ici_self
  have hIcc := isLeast_expectedErrorCov_homog_zero_and_one A Q C hP hR hf_maps hf_conv hf_anti_Icc
  have hJ0 : Jℝ 0 = J 0 := by
    dsimp only [Jℝ, J]
    rw [abs_zero, zero_sub, abs_neg, abs_one, sub_zero]
  have hJ1 : Jℝ 1 = J 1 := by
    dsimp only [Jℝ, J]
    rw [abs_one, sub_self, abs_zero]
  refine ⟨⟨⟨0, rfl⟩, ?_⟩, ⟨⟨1, rfl⟩, ?_⟩⟩
  · rintro _ ⟨x, rfl⟩
    obtain ⟨hmem, hclamp⟩ := expectedErrorCov_fin_two_clamp_Icc_le A Q
      (fun _ : Fin 2 ↦ C) hP (fun _ ↦ hR) hf_anti hf_mem x
    rw [hJ0]
    exact (hIcc.1.2 ⟨_, hmem, rfl⟩).trans hclamp
  · rintro _ ⟨x, rfl⟩
    obtain ⟨hmem, hclamp⟩ := expectedErrorCov_fin_two_clamp_Icc_le A Q
      (fun _ : Fin 2 ↦ C) hP (fun _ ↦ hR) hf_anti hf_mem x
    rw [hJ1]
    exact (hIcc.2.2 ⟨_, hmem, rfl⟩).trans hclamp

end LoewnerAndConcavity

end Papers.arxiv_0809_4089
