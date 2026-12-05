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
# Scalar Two-Sensor Base-Station Localization with Heterogeneous Noise Covariances

For two colinear sensors at `0` and `1` sharing a scalar observation row $C \in \mathbb{R}^{1
\times n}$ with not necessarily equal scalar measurement-noise covariances
$R_1, R_2 \in \mathbb{R}^{1 \times 1}$, this module develops:

1. Scalar prior observation covariance $T = C P C^\top$, joint and single-sensor covariance
   reductions $M_0, M_1, M_2$, the expected conditional one-step error covariance $J_{k+1}(d)$,
   and their exact identification with `packetCovReduction` and `expectedErrorCov` on `Fin 2`.
2. Explicit rank-one factorizations of $M_1, M_2, M_0$ and $M_0 - M_1 - M_2$ along the symmetric
   positive semidefinite matrix $A P C^\top C P A^\top$, Loewner subadditivity
   $M_0 - M_1 - M_2 \le 0$ ($0 \le M_1 + M_2 - M_0$), single-to-joint monotonicity $0 \le M_i \le
   M_0$, and a one-dimensional counterexample to the opposite inequality.
3. The five-term entrywise second-derivative identity and Loewner nonpositivity $J_{k+1}''(d) \le
   0$, Loewner concavity of $J_{k+1}$ and `expectedErrorCov` on `[0, 1]` (both via the
   second-derivative criterion and without differentiability or $f(0) = 1$), and endpoint
   base-station optimality (`IsLeast`) at `{0, 1}` over `[0, 1]` and over all collinear positions
   on `ℝ`, with noise-dominance selection ($R_2 \le R_1$ selects $1$; $R_1 \le R_2$ selects $0$).

## Main declarations

All declarations below live in `namespace Papers.«arxiv-0809.4089»`:

- `scalarPriorObsCov`, `scalarSensorCovBoth`, `scalarSensorCovOne`, `scalarSensorCovTwo`,
  `scalarSensorCovTwo_eq_one`, `scalarExpectedCov`, `scalarExpectedCov_eq_twoSensorMatrixCombo`,
  `packetCovReduction_scalar_pair`, `packetCovReduction_scalar_zero`,
  `packetCovReduction_scalar_one`, `expectedErrorCov_scalar_eq`: scalar two-sensor covariance
  reductions, expected conditional error covariance $J_{k+1}(d)$, and `Fin 2` bridge identities.
- `scalarMatrix_posSemidef_iff`, `scalarMatrix_posDef_iff`, `scalarMatrix_le_iff`,
  `posSemidef_scalarPriorObsCov`, `scalarPriorObsCov_zero_zero_nonneg`, `scalarBlockDet_pos`,
  `posSemidef_scalarGram`, `scalarSensorCovOne_eq_smul`, `scalarSensorCovTwo_eq_smul`,
  `scalarSensorCovBoth_eq_smul`, `scalarSensorCovBoth_sub_eq_smul`,
  `scalarSensorCovBoth_sub_le_zero`, `posSemidef_scalarSensorCov_sum_sub_both`,
  `posSemidef_scalarSensorCovOne`, `posSemidef_scalarSensorCovTwo`, `scalarSensorCovOne_le_both`,
  `scalarSensorCovTwo_le_both`, `not_posSemidef_scalarSensorCovBoth_sub_witness`: `1 × 1` Loewner
  order characterizations, rank-one scalar factorizations, Loewner subadditivity of $M_0$ relative
  to $M_1 + M_2$, Loewner bounds, and a `1 × 1` counterexample to $0 \le M_0 - M_1 - M_2$.
- `entryDerivWithin2_scalarExpectedCov`, `entryDerivWithin2_scalarExpectedCov_nonpos`,
  `concaveOn_scalarExpectedCov_of_deriv2`, `concaveOn_expectedErrorCov_scalar_of_deriv2`,
  `concaveOn_scalarExpectedCov`, `concaveOn_expectedErrorCov_scalar`: five-term second derivative,
  Loewner nonpositivity, and smooth as well as differentiability-free Loewner matrix concavity on
  `[0, 1]`.
- `scalarExpectedCov_zero_sub_one_eq`, `scalarExpectedCov_zero_sub_one`,
  `scalarSensorCovOne_le_two_of_le`, `scalarSensorCovTwo_le_one_of_le`,
  `isLeast_scalarExpectedCov_zero_or_one_of_deriv2`,
  `exists_sensor_isLeast_scalarExpectedCov_of_deriv2`,
  `isLeast_expectedErrorCov_scalar_zero_or_one_of_deriv2`,
  `exists_sensor_isLeast_expectedErrorCov_scalar_of_deriv2`,
  `isLeast_scalarExpectedCov_zero_or_one`, `exists_sensor_isLeast_scalarExpectedCov`,
  `isLeast_expectedErrorCov_scalar_zero_or_one`, `exists_sensor_isLeast_expectedErrorCov_scalar`,
  `isLeast_scalarExpectedCov_one_of_le_of_deriv2`,
  `isLeast_expectedErrorCov_scalar_one_of_le_of_deriv2`, `isLeast_scalarExpectedCov_one_of_le`,
  `isLeast_expectedErrorCov_scalar_one_of_le`, `isLeast_scalarExpectedCov_zero_of_le_of_deriv2`,
  `isLeast_expectedErrorCov_scalar_zero_of_le_of_deriv2`, `isLeast_scalarExpectedCov_zero_of_le`,
  `isLeast_expectedErrorCov_scalar_zero_of_le`, `isLeast_range_expectedErrorCov_scalar_one_of_le`,
  `isLeast_range_expectedErrorCov_scalar_zero_of_le`,
  `isLeast_range_expectedErrorCov_scalar_zero_or_one`: endpoint difference identities,
  noise-covariance monotonicity, and endpoint base-station Loewner minimization over `[0, 1]` and
  over all collinear positions on `ℝ`.

## Source correspondence

- `base_station.tex`:
  - Section 3.2.2 (Scalar-valued Measurements), Lemma 1: `scalarPriorObsCov`,
    `scalarSensorCovBoth`, `scalarSensorCovOne`, `scalarSensorCovTwo`,
    `scalarSensorCovTwo_eq_one`, `scalarMatrix_posSemidef_iff`, `scalarMatrix_posDef_iff`,
    `scalarMatrix_le_iff`, `posSemidef_scalarPriorObsCov`, `scalarPriorObsCov_zero_zero_nonneg`,
    `scalarBlockDet_pos`, `posSemidef_scalarGram`, `scalarSensorCovOne_eq_smul`,
    `scalarSensorCovTwo_eq_smul`, `scalarSensorCovBoth_eq_smul`,
    `scalarSensorCovBoth_sub_eq_smul`, `scalarSensorCovBoth_sub_le_zero`,
    `posSemidef_scalarSensorCov_sum_sub_both`, `posSemidef_scalarSensorCovOne`,
    `posSemidef_scalarSensorCovTwo`, `scalarSensorCovOne_le_both`, `scalarSensorCovTwo_le_both`,
    `not_posSemidef_scalarSensorCovBoth_sub_witness`.
  - Section 3.2.2, Proposition 2 (`base_station.tex:256–302`): `scalarExpectedCov`,
    `scalarExpectedCov_eq_twoSensorMatrixCombo`, `packetCovReduction_scalar_pair`,
    `packetCovReduction_scalar_zero`, `packetCovReduction_scalar_one`,
    `expectedErrorCov_scalar_eq`, `entryDerivWithin2_scalarExpectedCov`,
    `entryDerivWithin2_scalarExpectedCov_nonpos`, `concaveOn_scalarExpectedCov_of_deriv2`,
    `concaveOn_expectedErrorCov_scalar_of_deriv2`, `concaveOn_scalarExpectedCov`,
    `concaveOn_expectedErrorCov_scalar`.
  - Section 3.2.2, Corollary 2 (`base_station.tex:304–311`): `scalarExpectedCov_zero_sub_one_eq`,
    `scalarExpectedCov_zero_sub_one`, `scalarSensorCovOne_le_two_of_le`,
    `scalarSensorCovTwo_le_one_of_le`, `isLeast_scalarExpectedCov_zero_or_one_of_deriv2`,
    `exists_sensor_isLeast_scalarExpectedCov_of_deriv2`,
    `isLeast_expectedErrorCov_scalar_zero_or_one_of_deriv2`,
    `exists_sensor_isLeast_expectedErrorCov_scalar_of_deriv2`,
    `isLeast_scalarExpectedCov_zero_or_one`, `exists_sensor_isLeast_scalarExpectedCov`,
    `isLeast_expectedErrorCov_scalar_zero_or_one`,
    `exists_sensor_isLeast_expectedErrorCov_scalar`,
    `isLeast_scalarExpectedCov_one_of_le_of_deriv2`,
    `isLeast_expectedErrorCov_scalar_one_of_le_of_deriv2`,
    `isLeast_scalarExpectedCov_one_of_le`, `isLeast_expectedErrorCov_scalar_one_of_le`,
    `isLeast_scalarExpectedCov_zero_of_le_of_deriv2`,
    `isLeast_expectedErrorCov_scalar_zero_of_le_of_deriv2`,
    `isLeast_scalarExpectedCov_zero_of_le`, `isLeast_expectedErrorCov_scalar_zero_of_le`,
    `isLeast_range_expectedErrorCov_scalar_one_of_le`,
    `isLeast_range_expectedErrorCov_scalar_zero_of_le`,
    `isLeast_range_expectedErrorCov_scalar_zero_or_one`.

## Formalization notes

- In Section 3.2.2, Lemma 1 (`base_station.tex:201`), the statement writes
  $M_0 - M_1 - M_2 \succeq 0$ (repeated at `base_station.tex:299` as $M_1 + M_2 - M_0 \preceq 0$),
  whereas its proof (`base_station.tex:245–253`) shows that the scalar factor $H$ multiplying
  $A P_k C^* C P_k A^*$ has a positive denominator and a nonpositive numerator, establishing
  $M_0 - M_1 - M_2 \preceq 0$ (equivalently $M_1 + M_2 - M_0 \succeq 0$). That opposite inequality
  is also the direction needed for $-2 f'(d) f'(1 - d) (M_1 + M_2 - M_0) \preceq 0$ and hence
  $J_{k+1}''(d) \preceq 0$ in `base_station.tex:293–301`. We formalize the proof-supported
  inequality in `scalarSensorCovBoth_sub_le_zero` and `posSemidef_scalarSensorCov_sum_sub_both`,
  and record a one-dimensional counterexample to the literal inequality in
  `not_posSemidef_scalarSensorCovBoth_sub_witness`.
-/

@[expose] public section

open Matrix ProbabilityTheory Set
open scoped Matrix MatrixOrder

namespace Papers.arxiv_0809_4089

/-! ### Scalar Two-Sensor Covariance Reductions and `Fin 2` Bridge -/

section ScalarDefs
variable {n : Type*} [Fintype n]

/-- Scalar prior observation covariance $T = C P C^\top \in \mathbb{R}^{1 \times 1}$ for a row
observation matrix `C : Matrix (Fin 1) n ℝ` and state error covariance `P : Matrix n n ℝ`. -/
def scalarPriorObsCov (C : Matrix (Fin 1) n ℝ) (P : Matrix n n ℝ) : Matrix (Fin 1) (Fin 1) ℝ :=
  C * P * Cᵀ

/-- Definitional unfolding of `scalarPriorObsCov`. -/
lemma scalarPriorObsCov_def (C : Matrix (Fin 1) n ℝ) (P : Matrix n n ℝ) :
    scalarPriorObsCov C P = C * P * Cᵀ := rfl

@[simp, grind =] lemma scalarPriorObsCov_apply (C : Matrix (Fin 1) n ℝ) (P : Matrix n n ℝ)
    (i j : Fin 1) : scalarPriorObsCov C P i j = (C * P * Cᵀ) i j := rfl

/-- Joint two-sensor covariance reduction
$M_0 = A P \begin{bmatrix} C \\ C \end{bmatrix}^\top
\begin{bmatrix} T + R_1 & T \\ T & T + R_2 \end{bmatrix}^{-1}
\begin{bmatrix} C \\ C \end{bmatrix} P A^\top$ for two scalar sensors sharing row observation
matrix `C` with measurement-noise covariances `R₁` and `R₂`. -/
noncomputable def scalarSensorCovBoth (A : Matrix n n ℝ) (C : Matrix (Fin 1) n ℝ)
    (R₁ R₂ : Matrix (Fin 1) (Fin 1) ℝ) (P : Matrix n n ℝ) : Matrix n n ℝ :=
  A * P * (Matrix.fromRows C C)ᵀ *
    (Matrix.fromBlocks (scalarPriorObsCov C P + R₁) (scalarPriorObsCov C P)
      (scalarPriorObsCov C P) (scalarPriorObsCov C P + R₂))⁻¹ *
    Matrix.fromRows C C * P * Aᵀ

/-- Definitional unfolding of `scalarSensorCovBoth`. -/
lemma scalarSensorCovBoth_def (A : Matrix n n ℝ) (C : Matrix (Fin 1) n ℝ)
    (R₁ R₂ : Matrix (Fin 1) (Fin 1) ℝ) (P : Matrix n n ℝ) :
    scalarSensorCovBoth A C R₁ R₂ P =
      A * P * (Matrix.fromRows C C)ᵀ *
        (Matrix.fromBlocks (scalarPriorObsCov C P + R₁) (scalarPriorObsCov C P)
          (scalarPriorObsCov C P) (scalarPriorObsCov C P + R₂))⁻¹ *
        Matrix.fromRows C C * P * Aᵀ := rfl

@[simp, grind =] lemma scalarSensorCovBoth_apply (A : Matrix n n ℝ) (C : Matrix (Fin 1) n ℝ)
    (R₁ R₂ : Matrix (Fin 1) (Fin 1) ℝ) (P : Matrix n n ℝ) (i j : n) :
    scalarSensorCovBoth A C R₁ R₂ P i j =
      (A * P * (Matrix.fromRows C C)ᵀ *
        (Matrix.fromBlocks (scalarPriorObsCov C P + R₁) (scalarPriorObsCov C P)
          (scalarPriorObsCov C P) (scalarPriorObsCov C P + R₂))⁻¹ *
        Matrix.fromRows C C * P * Aᵀ) i j := rfl

/-- First-sensor covariance reduction $M_1 = A P C^\top (T + R_1)^{-1} C P A^\top$. -/
noncomputable def scalarSensorCovOne (A : Matrix n n ℝ) (C : Matrix (Fin 1) n ℝ)
    (R₁ : Matrix (Fin 1) (Fin 1) ℝ) (P : Matrix n n ℝ) : Matrix n n ℝ :=
  A * P * Cᵀ * (scalarPriorObsCov C P + R₁)⁻¹ * C * P * Aᵀ

/-- Definitional unfolding of `scalarSensorCovOne`. -/
lemma scalarSensorCovOne_def (A : Matrix n n ℝ) (C : Matrix (Fin 1) n ℝ)
    (R₁ : Matrix (Fin 1) (Fin 1) ℝ) (P : Matrix n n ℝ) :
    scalarSensorCovOne A C R₁ P = A * P * Cᵀ * (scalarPriorObsCov C P + R₁)⁻¹ * C * P * Aᵀ := rfl

@[simp, grind =] lemma scalarSensorCovOne_apply (A : Matrix n n ℝ) (C : Matrix (Fin 1) n ℝ)
    (R₁ : Matrix (Fin 1) (Fin 1) ℝ) (P : Matrix n n ℝ) (i j : n) :
    scalarSensorCovOne A C R₁ P i j =
      (A * P * Cᵀ * (scalarPriorObsCov C P + R₁)⁻¹ * C * P * Aᵀ) i j := rfl

/-- Second-sensor covariance reduction $M_2 = A P C^\top (T + R_2)^{-1} C P A^\top$. -/
noncomputable def scalarSensorCovTwo (A : Matrix n n ℝ) (C : Matrix (Fin 1) n ℝ)
    (R₂ : Matrix (Fin 1) (Fin 1) ℝ) (P : Matrix n n ℝ) : Matrix n n ℝ :=
  A * P * Cᵀ * (scalarPriorObsCov C P + R₂)⁻¹ * C * P * Aᵀ

/-- Definitional unfolding of `scalarSensorCovTwo`. -/
lemma scalarSensorCovTwo_def (A : Matrix n n ℝ) (C : Matrix (Fin 1) n ℝ)
    (R₂ : Matrix (Fin 1) (Fin 1) ℝ) (P : Matrix n n ℝ) :
    scalarSensorCovTwo A C R₂ P = A * P * Cᵀ * (scalarPriorObsCov C P + R₂)⁻¹ * C * P * Aᵀ := rfl

@[simp, grind =] lemma scalarSensorCovTwo_apply (A : Matrix n n ℝ) (C : Matrix (Fin 1) n ℝ)
    (R₂ : Matrix (Fin 1) (Fin 1) ℝ) (P : Matrix n n ℝ) (i j : n) :
    scalarSensorCovTwo A C R₂ P i j =
      (A * P * Cᵀ * (scalarPriorObsCov C P + R₂)⁻¹ * C * P * Aᵀ) i j := rfl

/-- Structural symmetry identifying `scalarSensorCovTwo` with `scalarSensorCovOne` evaluated at
noise covariance `R₂`. -/
theorem scalarSensorCovTwo_eq_one (A : Matrix n n ℝ) (C : Matrix (Fin 1) n ℝ)
    (R₂ : Matrix (Fin 1) (Fin 1) ℝ) (P : Matrix n n ℝ) :
    scalarSensorCovTwo A C R₂ P = scalarSensorCovOne A C R₂ P := rfl

/-- Expected one-step conditional error covariance
$J_{k+1}(d) = A P A^\top + Q - f(d) f(1 - d) M_0 - f(d)(1 - f(1 - d)) M_1 - f(1 - d)(1 - f(d)) M_2$
for two scalar sensors at `0` and `1` and base station at `d`. -/
noncomputable def scalarExpectedCov (A Q : Matrix n n ℝ) (C : Matrix (Fin 1) n ℝ)
    (R₁ R₂ : Matrix (Fin 1) (Fin 1) ℝ) (P : Matrix n n ℝ) (f : ℝ → ℝ) (d : ℝ) : Matrix n n ℝ :=
  A * P * Aᵀ + Q -
    (f d * f (1 - d)) • scalarSensorCovBoth A C R₁ R₂ P -
    (f d * (1 - f (1 - d))) • scalarSensorCovOne A C R₁ P -
    (f (1 - d) * (1 - f d)) • scalarSensorCovTwo A C R₂ P

/-- Definitional unfolding of `scalarExpectedCov`. -/
lemma scalarExpectedCov_def (A Q : Matrix n n ℝ) (C : Matrix (Fin 1) n ℝ)
    (R₁ R₂ : Matrix (Fin 1) (Fin 1) ℝ) (P : Matrix n n ℝ) (f : ℝ → ℝ) (d : ℝ) :
    scalarExpectedCov A Q C R₁ R₂ P f d =
      A * P * Aᵀ + Q -
        (f d * f (1 - d)) • scalarSensorCovBoth A C R₁ R₂ P -
        (f d * (1 - f (1 - d))) • scalarSensorCovOne A C R₁ P -
        (f (1 - d) * (1 - f d)) • scalarSensorCovTwo A C R₂ P := rfl

@[simp, grind =] lemma scalarExpectedCov_apply (A Q : Matrix n n ℝ) (C : Matrix (Fin 1) n ℝ)
    (R₁ R₂ : Matrix (Fin 1) (Fin 1) ℝ) (P : Matrix n n ℝ) (f : ℝ → ℝ) (d : ℝ) (i j : n) :
    scalarExpectedCov A Q C R₁ R₂ P f d i j =
      (A * P * Aᵀ + Q) i j -
        f d * f (1 - d) * scalarSensorCovBoth A C R₁ R₂ P i j -
        f d * (1 - f (1 - d)) * scalarSensorCovOne A C R₁ P i j -
        f (1 - d) * (1 - f d) * scalarSensorCovTwo A C R₂ P i j := rfl

/-- Representation of `scalarExpectedCov` as `twoSensorMatrixCombo`. -/
theorem scalarExpectedCov_eq_twoSensorMatrixCombo (A Q : Matrix n n ℝ) (C : Matrix (Fin 1) n ℝ)
    (R₁ R₂ : Matrix (Fin 1) (Fin 1) ℝ) (P : Matrix n n ℝ) (f : ℝ → ℝ) (d : ℝ) :
    scalarExpectedCov A Q C R₁ R₂ P f d =
      twoSensorMatrixCombo (A * P * Aᵀ + Q) (scalarSensorCovBoth A C R₁ R₂ P)
        (scalarSensorCovOne A C R₁ P) (scalarSensorCovTwo A C R₂ P) f d := rfl

/-- Identification of the two-sensor subset `{0, 1}` covariance reduction on `Fin 2` with
`scalarSensorCovBoth`. -/
theorem packetCovReduction_scalar_pair (A : Matrix n n ℝ) (C : Matrix (Fin 1) n ℝ)
    (R₁ R₂ : Matrix (Fin 1) (Fin 1) ℝ) (P : Matrix n n ℝ) :
    packetCovReduction A (fun _ : Fin 2 ↦ C) ![R₁, R₂] P ({0, 1} : Finset (Fin 2)) =
      scalarSensorCovBoth A C R₁ R₂ P := by
  rw [packetCovReduction_fin_two_pair, scalarSensorCovBoth_def, scalarPriorObsCov_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]

/-- Identification of the singleton `{0}` covariance reduction on `Fin 2` with
`scalarSensorCovOne`. -/
theorem packetCovReduction_scalar_zero (A : Matrix n n ℝ) (C : Matrix (Fin 1) n ℝ)
    (R₁ R₂ : Matrix (Fin 1) (Fin 1) ℝ) (P : Matrix n n ℝ) :
    packetCovReduction A (fun _ : Fin 2 ↦ C) ![R₁, R₂] P ({0} : Finset (Fin 2)) =
      scalarSensorCovOne A C R₁ P := by
  rw [packetCovReduction_singleton, scalarSensorCovOne_def, scalarPriorObsCov_def]
  simp only [Matrix.cons_val_zero]

/-- Identification of the singleton `{1}` covariance reduction on `Fin 2` with
`scalarSensorCovTwo`. -/
theorem packetCovReduction_scalar_one (A : Matrix n n ℝ) (C : Matrix (Fin 1) n ℝ)
    (R₁ R₂ : Matrix (Fin 1) (Fin 1) ℝ) (P : Matrix n n ℝ) :
    packetCovReduction A (fun _ : Fin 2 ↦ C) ![R₁, R₂] P ({1} : Finset (Fin 2)) =
      scalarSensorCovTwo A C R₂ P := by
  rw [packetCovReduction_singleton, scalarSensorCovTwo_def, scalarPriorObsCov_def]
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero]

/-- Identification of the Bernoulli packet-arrival `expectedErrorCov` on `Fin 2` for two scalar
sensors sharing observation row `C` with `scalarExpectedCov`. -/
theorem expectedErrorCov_scalar_eq (A Q : Matrix n n ℝ) (C : Matrix (Fin 1) n ℝ)
    (R₁ R₂ : Matrix (Fin 1) (Fin 1) ℝ) (P : Matrix n n ℝ) (f : ℝ → ℝ) (d : ℝ) :
    expectedErrorCov A Q (fun _ : Fin 2 ↦ C) ![R₁, R₂] P ![f d, f (1 - d)] =
      scalarExpectedCov A Q C R₁ R₂ P f d := by
  rw [expectedErrorCov_fin_two, packetCovReduction_scalar_pair, packetCovReduction_scalar_zero,
    packetCovReduction_scalar_one, scalarExpectedCov_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [mul_comm (1 - f d) (f (1 - d))]

end ScalarDefs

/-! ### `1 × 1` Matrix Order, Rank-One Factorizations, and Repaired Subadditivity -/

section ScalarOrder

private lemma isSymm_fin_one (M : Matrix (Fin 1) (Fin 1) ℝ) : M.IsSymm := by
  ext i j
  fin_cases i
  fin_cases j
  rfl

/-- A real `1 × 1` matrix `M : Matrix (Fin 1) (Fin 1) ℝ` is positive semidefinite if and only if
`0 ≤ M 0 0`. -/
theorem scalarMatrix_posSemidef_iff {M : Matrix (Fin 1) (Fin 1) ℝ} :
    M.PosSemidef ↔ 0 ≤ M 0 0 := by
  rw [posSemidef_iff_isSymm_and_forall_dotProduct_mulVec_nonneg]
  constructor
  · intro h
    have h1 := h.2 (fun _ ↦ 1)
    simpa [Matrix.mulVec, dotProduct] using h1
  · intro h0
    refine ⟨isSymm_fin_one M, fun x ↦ ?_⟩
    have hx : x ⬝ᵥ (M *ᵥ x) = M 0 0 * (x 0 * x 0) := by
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one]
      ring
    rw [hx]
    exact mul_nonneg h0 (mul_self_nonneg (x 0))

/-- A real `1 × 1` matrix `M : Matrix (Fin 1) (Fin 1) ℝ` is positive definite if and only if
`0 < M 0 0`. -/
theorem scalarMatrix_posDef_iff {M : Matrix (Fin 1) (Fin 1) ℝ} :
    M.PosDef ↔ 0 < M 0 0 := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  constructor
  · intro h
    have hne : (fun _ : Fin 1 ↦ (1 : ℝ)) ≠ 0 := by
      intro h0
      have h10 := congr_fun h0 0
      norm_num at h10
    have h1 := h.2 hne
    simpa [Matrix.mulVec, dotProduct] using h1
  · intro h0
    refine ⟨Matrix.isHermitian_iff_isSymm.mpr (isSymm_fin_one M), fun {x} hx ↦ ?_⟩
    have hx0 : x 0 ≠ 0 := by
      intro hzero
      apply hx
      ext i
      fin_cases i
      exact hzero
    have hquad : star x ⬝ᵥ (M *ᵥ x) = M 0 0 * (x 0 * x 0) := by
      simp only [star_trivial, Matrix.mulVec, dotProduct, Fin.sum_univ_one]
      ring
    rw [hquad]
    exact mul_pos h0 (mul_self_pos.mpr hx0)

/-- For real `1 × 1` matrices `M, N : Matrix (Fin 1) (Fin 1) ℝ`, the Loewner inequality `M ≤ N`
holds if and only if `M 0 0 ≤ N 0 0`. -/
theorem scalarMatrix_le_iff {M N : Matrix (Fin 1) (Fin 1) ℝ} :
    M ≤ N ↔ M 0 0 ≤ N 0 0 := by
  rw [Matrix.le_iff, scalarMatrix_posSemidef_iff, Matrix.sub_apply, sub_nonneg]

private lemma inv_fin_one_eq_smul_one {M : Matrix (Fin 1) (Fin 1) ℝ} (h : M 0 0 ≠ 0) :
    M⁻¹ = (1 / M 0 0) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  apply Matrix.inv_eq_right_inv
  ext i j
  fin_cases i
  fin_cases j
  simp only [Fin.zero_eta, Matrix.mul_apply, Fin.sum_univ_one, Matrix.smul_apply,
    Matrix.one_apply_eq, smul_eq_mul, mul_one]
  exact mul_one_div_cancel h

private lemma mul_fin_one_row_eq_smul {m : Type*} (M : Matrix (Fin 1) (Fin 1) ℝ)
    (C : Matrix (Fin 1) m ℝ) : M * C = (M 0 0) • C := by
  ext i k
  fin_cases i
  simp [Matrix.mul_apply]

end ScalarOrder

section RankOneFactorization

variable {n : Type*} [Fintype n]

/-- When `P` is positive semidefinite, `scalarPriorObsCov C P` is positive semidefinite. -/
theorem posSemidef_scalarPriorObsCov (C : Matrix (Fin 1) n ℝ) {P : Matrix n n ℝ}
    (hP : P.PosSemidef) : (scalarPriorObsCov C P).PosSemidef := by
  rw [scalarPriorObsCov_def, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact hP.mul_mul_conjTranspose_same C

/-- When `P` is positive semidefinite, the scalar prior observation variance
`scalarPriorObsCov C P 0 0` is nonnegative. -/
theorem scalarPriorObsCov_zero_zero_nonneg (C : Matrix (Fin 1) n ℝ) {P : Matrix n n ℝ}
    (hP : P.PosSemidef) : 0 ≤ scalarPriorObsCov C P 0 0 :=
  scalarMatrix_posSemidef_iff.mp (posSemidef_scalarPriorObsCov C hP)

/-- Strict positivity of the `2 × 2` innovation determinant
$t (r_1 + r_2) + r_1 r_2$ when $P \succeq 0$ and $R_1, R_2 \succ 0$. -/
theorem scalarBlockDet_pos (C : Matrix (Fin 1) n ℝ) {R₁ R₂ : Matrix (Fin 1) (Fin 1) ℝ}
    {P : Matrix n n ℝ} (hP : P.PosSemidef) (hR₁ : R₁.PosDef) (hR₂ : R₂.PosDef) :
    0 < scalarPriorObsCov C P 0 0 * (R₁ 0 0 + R₂ 0 0) + R₁ 0 0 * R₂ 0 0 := by
  have ht : 0 ≤ scalarPriorObsCov C P 0 0 := scalarPriorObsCov_zero_zero_nonneg C hP
  have hr₁ : 0 < R₁ 0 0 := scalarMatrix_posDef_iff.mp hR₁
  have hr₂ : 0 < R₂ 0 0 := scalarMatrix_posDef_iff.mp hR₂
  exact add_pos_of_nonneg_of_pos
    (mul_nonneg ht (add_pos hr₁ hr₂).le) (mul_pos hr₁ hr₂)

/-- When `P` is positive semidefinite, the rank-one matrix `A * P * Cᵀ * C * P * Aᵀ` equals
`(A * P * Cᵀ) * (A * P * Cᵀ)ᵀ` and is positive semidefinite. -/
theorem posSemidef_scalarGram (A : Matrix n n ℝ) (C : Matrix (Fin 1) n ℝ) {P : Matrix n n ℝ}
    (hP : P.PosSemidef) : (A * P * Cᵀ * C * P * Aᵀ).PosSemidef := by
  have hEq : A * P * Cᵀ * C * P * Aᵀ = (A * P * Cᵀ) * (1 : Matrix (Fin 1) (Fin 1) ℝ) *
      (A * P * Cᵀ)ᴴ := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_one]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hP.isHermitian.isSymm.eq,
      Matrix.mul_assoc]
  rw [hEq]
  exact Matrix.PosSemidef.one.mul_mul_conjTranspose_same (A * P * Cᵀ)

/-- Explicit rank-one factorization of the first-sensor covariance reduction:
`scalarSensorCovOne A C R₁ P = (1 / (t + r₁)) • (A * P * Cᵀ * C * P * Aᵀ)`. -/
theorem scalarSensorCovOne_eq_smul (A : Matrix n n ℝ) (C : Matrix (Fin 1) n ℝ)
    {R₁ : Matrix (Fin 1) (Fin 1) ℝ} {P : Matrix n n ℝ}
    (hP : P.PosSemidef) (hR₁ : R₁.PosDef) :
    scalarSensorCovOne A C R₁ P =
      (1 / (scalarPriorObsCov C P 0 0 + R₁ 0 0)) • (A * P * Cᵀ * C * P * Aᵀ) := by
  have hpos : 0 < (scalarPriorObsCov C P + R₁) 0 0 :=
    add_pos_of_nonneg_of_pos (scalarPriorObsCov_zero_zero_nonneg C hP)
      (scalarMatrix_posDef_iff.mp hR₁)
  rw [scalarSensorCovOne_def, inv_fin_one_eq_smul_one hpos.ne', Matrix.add_apply]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]

/-- Explicit rank-one factorization of the second-sensor covariance reduction:
`scalarSensorCovTwo A C R₂ P = (1 / (t + r₂)) • (A * P * Cᵀ * C * P * Aᵀ)`. -/
theorem scalarSensorCovTwo_eq_smul (A : Matrix n n ℝ) (C : Matrix (Fin 1) n ℝ)
    {R₂ : Matrix (Fin 1) (Fin 1) ℝ} {P : Matrix n n ℝ}
    (hP : P.PosSemidef) (hR₂ : R₂.PosDef) :
    scalarSensorCovTwo A C R₂ P =
      (1 / (scalarPriorObsCov C P 0 0 + R₂ 0 0)) • (A * P * Cᵀ * C * P * Aᵀ) := by
  rw [scalarSensorCovTwo_eq_one]
  exact scalarSensorCovOne_eq_smul A C hP hR₂

private lemma inv_scalarFromBlocks (C : Matrix (Fin 1) n ℝ)
    {R₁ R₂ : Matrix (Fin 1) (Fin 1) ℝ} {P : Matrix n n ℝ}
    (hP : P.PosSemidef) (hR₁ : R₁.PosDef) (hR₂ : R₂.PosDef) :
    let T := scalarPriorObsCov C P
    let Δ := T 0 0 * (R₁ 0 0 + R₂ 0 0) + R₁ 0 0 * R₂ 0 0
    (Matrix.fromBlocks (T + R₁) T T (T + R₂))⁻¹ =
      (1 / Δ) • Matrix.fromBlocks (T + R₂) (-T) (-T) (T + R₁) := by
  dsimp only
  set T := scalarPriorObsCov C P
  set Δ := T 0 0 * (R₁ 0 0 + R₂ 0 0) + R₁ 0 0 * R₂ 0 0
  have hΔ : Δ ≠ 0 := (scalarBlockDet_pos C hP hR₁ hR₂).ne'
  apply Matrix.inv_eq_right_inv
  rw [Matrix.mul_smul, Matrix.fromBlocks_multiply]
  ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Matrix.smul_apply, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.one_apply, reduceCtorEq, ↓reduceIte, Matrix.add_apply, Matrix.neg_apply,
      Matrix.mul_apply, Fin.sum_univ_one, smul_eq_mul]
  · rw [one_div_mul_eq_div, div_eq_iff hΔ]
    dsimp only [Δ]
    ring
  · ring
  · ring
  · rw [one_div_mul_eq_div, div_eq_iff hΔ]
    dsimp only [Δ]
    ring

/-- Explicit rank-one factorization of the joint two-sensor covariance reduction:
`scalarSensorCovBoth A C R₁ R₂ P = ((r₁ + r₂) / (t * (r₁ + r₂) + r₁ * r₂)) • Z`. -/
theorem scalarSensorCovBoth_eq_smul (A : Matrix n n ℝ) (C : Matrix (Fin 1) n ℝ)
    {R₁ R₂ : Matrix (Fin 1) (Fin 1) ℝ} {P : Matrix n n ℝ}
    (hP : P.PosSemidef) (hR₁ : R₁.PosDef) (hR₂ : R₂.PosDef) :
    let t := scalarPriorObsCov C P 0 0
    let r₁ := R₁ 0 0
    let r₂ := R₂ 0 0
    scalarSensorCovBoth A C R₁ R₂ P =
      ((r₁ + r₂) / (t * (r₁ + r₂) + r₁ * r₂)) • (A * P * Cᵀ * C * P * Aᵀ) := by
  dsimp only
  set T := scalarPriorObsCov C P
  set t := T 0 0
  set r₁ := R₁ 0 0
  set r₂ := R₂ 0 0
  set Δ := t * (r₁ + r₂) + r₁ * r₂
  have hinv : (Matrix.fromBlocks (T + R₁) T T (T + R₂))⁻¹ =
      (1 / Δ) • Matrix.fromBlocks (T + R₂) (-T) (-T) (T + R₁) :=
    inv_scalarFromBlocks C hP hR₁ hR₂
  have hquad : (Matrix.fromRows C C)ᵀ *
      (Matrix.fromBlocks (T + R₁) T T (T + R₂))⁻¹ * Matrix.fromRows C C =
      ((r₁ + r₂) / Δ) • (Cᵀ * C) := by
    rw [hinv, Matrix.transpose_fromRows, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc,
      Matrix.fromBlocks_mul_fromRows]
    have htop : (T + R₂) * C + -T * C = r₂ • C := by
      rw [← Matrix.add_mul, add_comm T R₂, add_neg_cancel_right, mul_fin_one_row_eq_smul]
    have hbot : -T * C + (T + R₁) * C = r₁ • C := by
      rw [← Matrix.add_mul, neg_add_cancel_left, mul_fin_one_row_eq_smul]
    rw [htop, hbot, Matrix.fromCols_mul_fromRows, Matrix.mul_smul, Matrix.mul_smul,
      ← add_smul, add_comm r₂ r₁, smul_smul, one_div_mul_eq_div]
  calc scalarSensorCovBoth A C R₁ R₂ P
      = A * P * ((Matrix.fromRows C C)ᵀ *
          (Matrix.fromBlocks (T + R₁) T T (T + R₂))⁻¹ * Matrix.fromRows C C) * P * Aᵀ := by
        rw [scalarSensorCovBoth_def]
        dsimp only [T]
        simp only [Matrix.mul_assoc]
    _ = ((r₁ + r₂) / Δ) • (A * P * Cᵀ * C * P * Aᵀ) := by
        rw [hquad]
        simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]

/-- Exact rank-one difference formula when $P \succeq 0$ and $R_1, R_2 \succ 0$, expressing
`M₀ - M₁ - M₂` as a rational scalar multiple of `A * P * Cᵀ * C * P * Aᵀ` with numerator
$-t (t (r_1 + r_2) + 2 r_1 r_2)$ and denominator $(t (r_1 + r_2) + r_1 r_2)(t + r_1)(t + r_2)$. -/
theorem scalarSensorCovBoth_sub_eq_smul (A : Matrix n n ℝ) (C : Matrix (Fin 1) n ℝ)
    {R₁ R₂ : Matrix (Fin 1) (Fin 1) ℝ} {P : Matrix n n ℝ}
    (hP : P.PosSemidef) (hR₁ : R₁.PosDef) (hR₂ : R₂.PosDef) :
    let t := scalarPriorObsCov C P 0 0
    let r₁ := R₁ 0 0
    let r₂ := R₂ 0 0
    scalarSensorCovBoth A C R₁ R₂ P - scalarSensorCovOne A C R₁ P -
      scalarSensorCovTwo A C R₂ P =
      (-(t * (t * (r₁ + r₂) + 2 * r₁ * r₂)) /
        ((t * (r₁ + r₂) + r₁ * r₂) * (t + r₁) * (t + r₂))) •
        (A * P * Cᵀ * C * P * Aᵀ) := by
  rw [scalarSensorCovBoth_eq_smul A C hP hR₁ hR₂, scalarSensorCovOne_eq_smul A C hP hR₁,
    scalarSensorCovTwo_eq_smul A C hP hR₂]
  dsimp only
  rw [← sub_smul, ← sub_smul]
  set t := scalarPriorObsCov C P 0 0
  set r₁ := R₁ 0 0
  set r₂ := R₂ 0 0
  have ht : 0 ≤ t := scalarPriorObsCov_zero_zero_nonneg C hP
  have hr₁ : 0 < r₁ := scalarMatrix_posDef_iff.mp hR₁
  have hr₂ : 0 < r₂ := scalarMatrix_posDef_iff.mp hR₂
  have hΔ : t * (r₁ + r₂) + r₁ * r₂ ≠ 0 := (scalarBlockDet_pos C hP hR₁ hR₂).ne'
  have ht₁ : t + r₁ ≠ 0 := (add_pos_of_nonneg_of_pos ht hr₁).ne'
  have ht₂ : t + r₂ ≠ 0 := (add_pos_of_nonneg_of_pos ht hr₂).ne'
  congr 1
  rw [div_sub_div _ _ hΔ ht₁, div_sub_div _ _ (mul_ne_zero hΔ ht₁) ht₂]
  congr 1
  ring

/-- Loewner subadditivity of the joint scalar covariance reduction relative to the sum of
single-sensor reductions (`M₀ - M₁ - M₂ ≤ 0`) when $P \succeq 0$ and $R_1, R_2 \succ 0$. -/
theorem scalarSensorCovBoth_sub_le_zero (A : Matrix n n ℝ) (C : Matrix (Fin 1) n ℝ)
    {R₁ R₂ : Matrix (Fin 1) (Fin 1) ℝ} {P : Matrix n n ℝ}
    (hP : P.PosSemidef) (hR₁ : R₁.PosDef) (hR₂ : R₂.PosDef) :
    scalarSensorCovBoth A C R₁ R₂ P - scalarSensorCovOne A C R₁ P -
      scalarSensorCovTwo A C R₂ P ≤ 0 := by
  rw [scalarSensorCovBoth_sub_eq_smul A C hP hR₁ hR₂, Matrix.le_iff, zero_sub, ← neg_smul]
  have ht : 0 ≤ scalarPriorObsCov C P 0 0 := scalarPriorObsCov_zero_zero_nonneg C hP
  have hr₁ : 0 < R₁ 0 0 := scalarMatrix_posDef_iff.mp hR₁
  have hr₂ : 0 < R₂ 0 0 := scalarMatrix_posDef_iff.mp hR₂
  have hΔ : 0 < scalarPriorObsCov C P 0 0 * (R₁ 0 0 + R₂ 0 0) + R₁ 0 0 * R₂ 0 0 :=
    scalarBlockDet_pos C hP hR₁ hR₂
  have hnum : 0 ≤ scalarPriorObsCov C P 0 0 *
      (scalarPriorObsCov C P 0 0 * (R₁ 0 0 + R₂ 0 0) + 2 * R₁ 0 0 * R₂ 0 0) := by
    positivity
  have hden : 0 < (scalarPriorObsCov C P 0 0 * (R₁ 0 0 + R₂ 0 0) + R₁ 0 0 * R₂ 0 0) *
      (scalarPriorObsCov C P 0 0 + R₁ 0 0) * (scalarPriorObsCov C P 0 0 + R₂ 0 0) :=
    mul_pos (mul_pos hΔ (add_pos_of_nonneg_of_pos ht hr₁)) (add_pos_of_nonneg_of_pos ht hr₂)
  have hc : 0 ≤ -(-(scalarPriorObsCov C P 0 0 *
        (scalarPriorObsCov C P 0 0 * (R₁ 0 0 + R₂ 0 0) + 2 * R₁ 0 0 * R₂ 0 0)) /
      ((scalarPriorObsCov C P 0 0 * (R₁ 0 0 + R₂ 0 0) + R₁ 0 0 * R₂ 0 0) *
        (scalarPriorObsCov C P 0 0 + R₁ 0 0) * (scalarPriorObsCov C P 0 0 + R₂ 0 0))) := by
    rw [neg_div, neg_neg]
    exact div_nonneg hnum hden.le
  exact (posSemidef_scalarGram A C hP).smul hc

/-- Positive semidefiniteness of `M₁ + M₂ - M₀` for $P \succeq 0$ and $R_1, R_2 \succ 0$. -/
theorem posSemidef_scalarSensorCov_sum_sub_both (A : Matrix n n ℝ) (C : Matrix (Fin 1) n ℝ)
    {R₁ R₂ : Matrix (Fin 1) (Fin 1) ℝ} {P : Matrix n n ℝ}
    (hP : P.PosSemidef) (hR₁ : R₁.PosDef) (hR₂ : R₂.PosDef) :
    (scalarSensorCovOne A C R₁ P + scalarSensorCovTwo A C R₂ P -
      scalarSensorCovBoth A C R₁ R₂ P).PosSemidef := by
  have h := Matrix.le_iff.mp (scalarSensorCovBoth_sub_le_zero A C hP hR₁ hR₂)
  have hEq : (0 : Matrix n n ℝ) - (scalarSensorCovBoth A C R₁ R₂ P -
      scalarSensorCovOne A C R₁ P - scalarSensorCovTwo A C R₂ P) =
      scalarSensorCovOne A C R₁ P + scalarSensorCovTwo A C R₂ P -
        scalarSensorCovBoth A C R₁ R₂ P := by
    abel
  rwa [hEq] at h

/-- Positive semidefiniteness of `scalarSensorCovOne A C R₁ P` when $P \succeq 0$ and
$R_1 \succ 0$. -/
theorem posSemidef_scalarSensorCovOne (A : Matrix n n ℝ) (C : Matrix (Fin 1) n ℝ)
    {R₁ : Matrix (Fin 1) (Fin 1) ℝ} {P : Matrix n n ℝ}
    (hP : P.PosSemidef) (hR₁ : R₁.PosDef) :
    (scalarSensorCovOne A C R₁ P).PosSemidef := by
  rw [scalarSensorCovOne_eq_smul A C hP hR₁]
  have hpos : 0 < scalarPriorObsCov C P 0 0 + R₁ 0 0 :=
    add_pos_of_nonneg_of_pos (scalarPriorObsCov_zero_zero_nonneg C hP)
      (scalarMatrix_posDef_iff.mp hR₁)
  exact (posSemidef_scalarGram A C hP).smul (one_div_nonneg.mpr hpos.le)

/-- Positive semidefiniteness of `scalarSensorCovTwo A C R₂ P` when $P \succeq 0$ and
$R_2 \succ 0$. -/
theorem posSemidef_scalarSensorCovTwo (A : Matrix n n ℝ) (C : Matrix (Fin 1) n ℝ)
    {R₂ : Matrix (Fin 1) (Fin 1) ℝ} {P : Matrix n n ℝ}
    (hP : P.PosSemidef) (hR₂ : R₂.PosDef) :
    (scalarSensorCovTwo A C R₂ P).PosSemidef := by
  rw [scalarSensorCovTwo_eq_one]
  exact posSemidef_scalarSensorCovOne A C hP hR₂

/-- Loewner monotonicity `M₁ ≤ M₀`: the joint two-sensor covariance reduction dominates the
first-sensor reduction when $P \succeq 0$ and $R_1, R_2 \succ 0$. -/
theorem scalarSensorCovOne_le_both (A : Matrix n n ℝ) (C : Matrix (Fin 1) n ℝ)
    {R₁ R₂ : Matrix (Fin 1) (Fin 1) ℝ} {P : Matrix n n ℝ}
    (hP : P.PosSemidef) (hR₁ : R₁.PosDef) (hR₂ : R₂.PosDef) :
    scalarSensorCovOne A C R₁ P ≤ scalarSensorCovBoth A C R₁ R₂ P := by
  rw [Matrix.le_iff, scalarSensorCovBoth_eq_smul A C hP hR₁ hR₂,
    scalarSensorCovOne_eq_smul A C hP hR₁, ← sub_smul]
  set t := scalarPriorObsCov C P 0 0
  set r₁ := R₁ 0 0
  set r₂ := R₂ 0 0
  have ht : 0 ≤ t := scalarPriorObsCov_zero_zero_nonneg C hP
  have hr₁ : 0 < r₁ := scalarMatrix_posDef_iff.mp hR₁
  have hΔ : 0 < t * (r₁ + r₂) + r₁ * r₂ := scalarBlockDet_pos C hP hR₁ hR₂
  have ht₁ : 0 < t + r₁ := add_pos_of_nonneg_of_pos ht hr₁
  have hc_eq : (r₁ + r₂) / (t * (r₁ + r₂) + r₁ * r₂) - 1 / (t + r₁) =
      r₁ ^ 2 / ((t * (r₁ + r₂) + r₁ * r₂) * (t + r₁)) := by
    rw [div_sub_div _ _ hΔ.ne' ht₁.ne']
    congr 1
    ring
  rw [hc_eq]
  exact (posSemidef_scalarGram A C hP).smul (div_nonneg (sq_nonneg r₁) (mul_pos hΔ ht₁).le)

/-- Loewner monotonicity `M₂ ≤ M₀`: the joint two-sensor covariance reduction dominates the
second-sensor reduction when $P \succeq 0$ and $R_1, R_2 \succ 0$. -/
theorem scalarSensorCovTwo_le_both (A : Matrix n n ℝ) (C : Matrix (Fin 1) n ℝ)
    {R₁ R₂ : Matrix (Fin 1) (Fin 1) ℝ} {P : Matrix n n ℝ}
    (hP : P.PosSemidef) (hR₁ : R₁.PosDef) (hR₂ : R₂.PosDef) :
    scalarSensorCovTwo A C R₂ P ≤ scalarSensorCovBoth A C R₁ R₂ P := by
  have hcomm : scalarSensorCovBoth A C R₁ R₂ P = scalarSensorCovBoth A C R₂ R₁ P := by
    rw [scalarSensorCovBoth_eq_smul A C hP hR₁ hR₂, scalarSensorCovBoth_eq_smul A C hP hR₂ hR₁]
    congr 1; ring
  rw [scalarSensorCovTwo_eq_one, hcomm]
  exact scalarSensorCovOne_le_both A C hP hR₂ hR₁

end RankOneFactorization

/-- One-dimensional counterexample (`n = Fin 1`, `A = Q = P = C = R₁ = R₂ = 1`) showing that
`M₀ - M₁ - M₂ = -(1 / 3) • 1` is strictly negative definite and hence not positive semidefinite. -/
theorem not_posSemidef_scalarSensorCovBoth_sub_witness :
    let A : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Q : Matrix (Fin 1) (Fin 1) ℝ := 1
    let P : Matrix (Fin 1) (Fin 1) ℝ := 1
    let C : Matrix (Fin 1) (Fin 1) ℝ := 1
    let R₁ : Matrix (Fin 1) (Fin 1) ℝ := 1
    let R₂ : Matrix (Fin 1) (Fin 1) ℝ := 1
    P.PosDef ∧ Q.PosDef ∧ R₁.PosDef ∧ R₂.PosDef ∧ IsUnit A ∧ C ≠ 0 ∧
      scalarSensorCovBoth A C R₁ R₂ P - scalarSensorCovOne A C R₁ P -
        scalarSensorCovTwo A C R₂ P = (-(1 / 3 : ℝ)) • (1 : Matrix (Fin 1) (Fin 1) ℝ) ∧
      ¬ (scalarSensorCovBoth A C R₁ R₂ P - scalarSensorCovOne A C R₁ P -
        scalarSensorCovTwo A C R₂ P).PosSemidef := by
  dsimp only
  have hC_ne : (1 : Matrix (Fin 1) (Fin 1) ℝ) ≠ 0 := by
    intro h0
    have h10 := congr_fun (congr_fun h0 0) 0
    norm_num at h10
  have hEq : scalarSensorCovBoth (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 1 1 1 -
      scalarSensorCovOne 1 1 1 1 - scalarSensorCovTwo 1 1 1 1 =
      (-(1 / 3 : ℝ)) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [scalarSensorCovBoth_sub_eq_smul 1 1 Matrix.PosDef.one.posSemidef
      Matrix.PosDef.one Matrix.PosDef.one]
    have ht : scalarPriorObsCov (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 0 0 = 1 := by simp
    have hZ : (1 : Matrix (Fin 1) (Fin 1) ℝ) * 1 * 1ᵀ * 1 * 1 * 1ᵀ = 1 := by simp
    rw [ht, hZ]
    ext i j
    fin_cases i
    fin_cases j
    norm_num
  refine ⟨Matrix.PosDef.one, Matrix.PosDef.one, Matrix.PosDef.one, Matrix.PosDef.one,
    isUnit_one, hC_ne, hEq, ?_⟩
  rw [hEq, scalarMatrix_posSemidef_iff]
  norm_num

/-! ### Five-Term Second Derivative and Loewner Matrix Concavity on `[0, 1]` -/

private lemma concaveOn_const_add {m : Type*} {D : Set ℝ} (Q : Matrix m m ℝ)
    {J : ℝ → Matrix m m ℝ} (hJ : ConcaveOn ℝ D J) : ConcaveOn ℝ D (fun d ↦ Q + J d) := by
  refine ⟨hJ.1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hle := Matrix.le_iff.mp (hJ.2 hx hy ha hb hab)
  rw [Matrix.le_iff]
  have hQ : a • Q + b • Q = Q := by rw [← add_smul, hab, one_smul]
  have hdiff : Q + J (a • x + b • y) - (a • (Q + J x) + b • (Q + J y)) =
      J (a • x + b • y) - (a • J x + b • J y) := by
    rw [smul_add, smul_add]
    calc
      Q + J (a • x + b • y) - (a • Q + a • J x + (b • Q + b • J y))
        = Q - (a • Q + b • Q) + (J (a • x + b • y) - (a • J x + b • J y)) := by abel
      _ = J (a • x + b • y) - (a • J x + b • J y) := by rw [hQ, sub_self, zero_add]
  rwa [hdiff]

section SecondDerivAndConcavity
variable {n : Type*} [Fintype n]

private lemma scalarSensorCov_loewner_bounds (A : Matrix n n ℝ) (C : Matrix (Fin 1) n ℝ)
    {R₁ R₂ : Matrix (Fin 1) (Fin 1) ℝ} {P : Matrix n n ℝ}
    (hP : P.PosSemidef) (hR₁ : R₁.PosDef) (hR₂ : R₂.PosDef) :
    let M₀ := scalarSensorCovBoth A C R₁ R₂ P
    let M₁ := scalarSensorCovOne A C R₁ P
    let M₂ := scalarSensorCovTwo A C R₂ P
    0 ≤ M₁ ∧ 0 ≤ M₂ ∧ M₁ ≤ M₀ ∧ M₂ ≤ M₀ ∧ 0 ≤ M₁ + M₂ - M₀ :=
  ⟨Matrix.nonneg_iff_posSemidef.mpr (posSemidef_scalarSensorCovOne A C hP hR₁),
    Matrix.nonneg_iff_posSemidef.mpr (posSemidef_scalarSensorCovTwo A C hP hR₂),
    scalarSensorCovOne_le_both A C hP hR₁ hR₂,
    scalarSensorCovTwo_le_both A C hP hR₁ hR₂,
    Matrix.nonneg_iff_posSemidef.mpr (posSemidef_scalarSensorCov_sum_sub_both A C hP hR₁ hR₂)⟩

private lemma expectedErrorCov_scalar_fun_eq (A Q : Matrix n n ℝ) (C : Matrix (Fin 1) n ℝ)
    (R₁ R₂ : Matrix (Fin 1) (Fin 1) ℝ) (P : Matrix n n ℝ) (f : ℝ → ℝ) :
    (fun d ↦ expectedErrorCov A Q (fun _ : Fin 2 ↦ C) ![R₁, R₂] P ![f d, f (1 - d)]) =
      scalarExpectedCov A Q C R₁ R₂ P f :=
  funext (expectedErrorCov_scalar_eq A Q C R₁ R₂ P f)

/-- Exact five-term entrywise second-derivative identity on `[0, 1]` for `scalarExpectedCov` when
`f` is twice differentiable within `[0, 1]`:
$J''(d) = f''(d)(f(1 - d) - 1) M_1 + f''(1 - d)(f(d) - 1) M_2
- 2 f'(d) f'(1 - d) (M_1 + M_2 - M_0) + f''(d) f(1 - d) (M_2 - M_0) +
f(d) f''(1 - d) (M_1 - M_0)$. -/
theorem entryDerivWithin2_scalarExpectedCov (A Q : Matrix n n ℝ) (C : Matrix (Fin 1) n ℝ)
    (R₁ R₂ : Matrix (Fin 1) (Fin 1) ℝ) (P : Matrix n n ℝ) {f : ℝ → ℝ}
    (hf' : DifferentiableOn ℝ f (Icc (0 : ℝ) 1))
    (hf'' : DifferentiableOn ℝ (derivWithin f (Icc 0 1)) (Icc 0 1))
    {d : ℝ} (hd : d ∈ Icc (0 : ℝ) 1) :
    let f' := derivWithin f (Icc 0 1)
    let f'' := derivWithin f' (Icc 0 1)
    let M₀ := scalarSensorCovBoth A C R₁ R₂ P
    let M₁ := scalarSensorCovOne A C R₁ P
    let M₂ := scalarSensorCovTwo A C R₂ P
    entryDerivWithin2 (scalarExpectedCov A Q C R₁ R₂ P f) (Icc 0 1) d =
      (f'' d * (f (1 - d) - 1)) • M₁ + (f'' (1 - d) * (f d - 1)) • M₂ -
        (2 * f' d * f' (1 - d)) • (M₁ + M₂ - M₀) +
        (f'' d * f (1 - d)) • (M₂ - M₀) + (f d * f'' (1 - d)) • (M₁ - M₀) :=
  entryDerivWithin2_twoSensorMatrixCombo (A * P * Aᵀ + Q)
    (scalarSensorCovBoth A C R₁ R₂ P) (scalarSensorCovOne A C R₁ P)
    (scalarSensorCovTwo A C R₂ P) hf' hf'' hd

/-- Loewner nonpositivity `entryDerivWithin2 (scalarExpectedCov ...) (Icc 0 1) d ≤ 0` on `[0, 1]`
when $P \succeq 0$, $R_1, R_2 \succ 0$, and $f : [0, 1] \to [0, 1]$ is twice differentiable within
`[0, 1]`, convex, antitone, and satisfies $f(0) = 1$. -/
theorem entryDerivWithin2_scalarExpectedCov_nonpos (A Q : Matrix n n ℝ)
    (C : Matrix (Fin 1) n ℝ) {R₁ R₂ : Matrix (Fin 1) (Fin 1) ℝ} {P : Matrix n n ℝ}
    {f : ℝ → ℝ} (hP : P.PosSemidef) (hR₁ : R₁.PosDef) (hR₂ : R₂.PosDef)
    (hf_maps : MapsTo f (Icc 0 1) (Icc 0 1))
    (hf' : DifferentiableOn ℝ f (Icc (0 : ℝ) 1))
    (hf'' : DifferentiableOn ℝ (derivWithin f (Icc 0 1)) (Icc 0 1))
    (hf_conv : ConvexOn ℝ (Icc (0 : ℝ) 1) f) (hf_anti : AntitoneOn f (Icc (0 : ℝ) 1))
    (hf₀ : f 0 = 1) {d : ℝ} (hd : d ∈ Icc (0 : ℝ) 1) :
    entryDerivWithin2 (scalarExpectedCov A Q C R₁ R₂ P f) (Icc 0 1) d ≤ 0 := by
  obtain ⟨hM₁, hM₂, hM₁₀, hM₂₀, hSum⟩ := scalarSensorCov_loewner_bounds A C hP hR₁ hR₂
  exact entryDerivWithin2_twoSensorMatrixCombo_nonpos (A * P * Aᵀ + Q)
    hM₁ hM₂ hM₁₀ hM₂₀ hSum hf_maps hf' hf'' hf_conv hf_anti hf₀ hd

private lemma isSymm_conj_zero_add (A : Matrix n n ℝ) {P : Matrix n n ℝ} (hP : P.PosSemidef) :
    (A * P * Aᵀ + 0).IsSymm := by
  rw [add_zero, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, hP.isHermitian.isSymm.eq, Matrix.mul_assoc]

private lemma scalarExpectedCov_eq_add_zero (A Q : Matrix n n ℝ) (C : Matrix (Fin 1) n ℝ)
    (R₁ R₂ : Matrix (Fin 1) (Fin 1) ℝ) (P : Matrix n n ℝ) (f : ℝ → ℝ) :
    scalarExpectedCov A Q C R₁ R₂ P f = fun d ↦ Q + scalarExpectedCov A 0 C R₁ R₂ P f d := by
  funext d; rw [scalarExpectedCov_def, scalarExpectedCov_def]; abel

/-- Loewner matrix concavity of `scalarExpectedCov A Q C R₁ R₂ P f` on `[0, 1]` when
$P \succeq 0$, $R_1, R_2 \succ 0$, and $f : [0, 1] \to [0, 1]$ is twice differentiable within
`[0, 1]`, convex, antitone, and satisfies $f(0) = 1$ (without any hypothesis on $Q$). -/
theorem concaveOn_scalarExpectedCov_of_deriv2 (A Q : Matrix n n ℝ) (C : Matrix (Fin 1) n ℝ)
    {R₁ R₂ : Matrix (Fin 1) (Fin 1) ℝ} {P : Matrix n n ℝ} {f : ℝ → ℝ}
    (hP : P.PosSemidef) (hR₁ : R₁.PosDef) (hR₂ : R₂.PosDef)
    (hf_maps : MapsTo f (Icc 0 1) (Icc 0 1)) (hf' : DifferentiableOn ℝ f (Icc 0 1))
    (hf'' : DifferentiableOn ℝ (derivWithin f (Icc 0 1)) (Icc 0 1))
    (hf_conv : ConvexOn ℝ (Icc 0 1) f) (hf_anti : AntitoneOn f (Icc 0 1)) (hf₀ : f 0 = 1) :
    ConcaveOn ℝ (Icc 0 1) (scalarExpectedCov A Q C R₁ R₂ P f) := by
  obtain ⟨hM₁, hM₂, hM₁₀, hM₂₀, hSum⟩ := scalarSensorCov_loewner_bounds A C hP hR₁ hR₂
  rw [scalarExpectedCov_eq_add_zero A Q C R₁ R₂ P f]
  exact concaveOn_const_add Q <|
    concaveOn_twoSensorMatrixCombo_of_deriv2 (isSymm_conj_zero_add A hP)
      hM₁ hM₂ hM₁₀ hM₂₀ hSum hf_maps hf' hf'' hf_conv hf_anti hf₀

/-- Loewner matrix concavity on `[0, 1]` of `expectedErrorCov` for two scalar sensors sharing
observation row `C` when $P \succeq 0$, $R_1, R_2 \succ 0$, and $f : [0, 1] \to [0, 1]$ is twice
differentiable within `[0, 1]`, convex, antitone, and satisfies $f(0) = 1$. -/
theorem concaveOn_expectedErrorCov_scalar_of_deriv2 (A Q : Matrix n n ℝ)
    (C : Matrix (Fin 1) n ℝ) {R₁ R₂ : Matrix (Fin 1) (Fin 1) ℝ} {P : Matrix n n ℝ}
    {f : ℝ → ℝ} (hP : P.PosSemidef) (hR₁ : R₁.PosDef) (hR₂ : R₂.PosDef)
    (hf_maps : MapsTo f (Icc 0 1) (Icc 0 1)) (hf' : DifferentiableOn ℝ f (Icc 0 1))
    (hf'' : DifferentiableOn ℝ (derivWithin f (Icc 0 1)) (Icc 0 1))
    (hf_conv : ConvexOn ℝ (Icc 0 1) f) (hf_anti : AntitoneOn f (Icc 0 1)) (hf₀ : f 0 = 1) :
    ConcaveOn ℝ (Icc 0 1)
      (fun d ↦ expectedErrorCov A Q (fun _ : Fin 2 ↦ C) ![R₁, R₂] P ![f d, f (1 - d)]) := by
  rw [expectedErrorCov_scalar_fun_eq]
  exact concaveOn_scalarExpectedCov_of_deriv2 A Q C hP hR₁ hR₂ hf_maps hf' hf'' hf_conv
    hf_anti hf₀

/-- Differentiability-free Loewner matrix concavity of `scalarExpectedCov` on `[0, 1]` for any
convex antitone packet-arrival profile `f` mapping `[0, 1]` into `[0, 1]`. -/
theorem concaveOn_scalarExpectedCov (A Q : Matrix n n ℝ) (C : Matrix (Fin 1) n ℝ)
    {R₁ R₂ : Matrix (Fin 1) (Fin 1) ℝ} {P : Matrix n n ℝ} {f : ℝ → ℝ}
    (hP : P.PosSemidef) (hR₁ : R₁.PosDef) (hR₂ : R₂.PosDef)
    (hf_maps : MapsTo f (Icc 0 1) (Icc 0 1)) (hf_conv : ConvexOn ℝ (Icc 0 1) f)
    (hf_anti : AntitoneOn f (Icc 0 1)) :
    ConcaveOn ℝ (Icc 0 1) (scalarExpectedCov A Q C R₁ R₂ P f) := by
  obtain ⟨hM₁, hM₂, hM₁₀, hM₂₀, hSum⟩ := scalarSensorCov_loewner_bounds A C hP hR₁ hR₂
  rw [scalarExpectedCov_eq_add_zero A Q C R₁ R₂ P f]
  exact concaveOn_const_add Q <|
    concaveOn_twoSensorMatrixCombo (isSymm_conj_zero_add A hP)
      hM₁ hM₂ hM₁₀ hM₂₀ hSum hf_maps hf_conv hf_anti

/-- Differentiability-free Loewner matrix concavity on `[0, 1]` of `expectedErrorCov` for two
scalar sensors sharing observation row `C` and any convex antitone `f` mapping `[0, 1]` into
`[0, 1]`. -/
theorem concaveOn_expectedErrorCov_scalar (A Q : Matrix n n ℝ) (C : Matrix (Fin 1) n ℝ)
    {R₁ R₂ : Matrix (Fin 1) (Fin 1) ℝ} {P : Matrix n n ℝ} {f : ℝ → ℝ}
    (hP : P.PosSemidef) (hR₁ : R₁.PosDef) (hR₂ : R₂.PosDef)
    (hf_maps : MapsTo f (Icc 0 1) (Icc 0 1)) (hf_conv : ConvexOn ℝ (Icc 0 1) f)
    (hf_anti : AntitoneOn f (Icc 0 1)) :
    ConcaveOn ℝ (Icc 0 1)
      (fun d ↦ expectedErrorCov A Q (fun _ : Fin 2 ↦ C) ![R₁, R₂] P ![f d, f (1 - d)]) := by
  rw [expectedErrorCov_scalar_fun_eq]
  exact concaveOn_scalarExpectedCov A Q C hP hR₁ hR₂ hf_maps hf_conv hf_anti

end SecondDerivAndConcavity

/-! ### Endpoint Difference, Noise-Covariance Dominance, and Base-Station Optimality -/

section EndpointOptimality
variable {n : Type*} [Fintype n]

/-- General endpoint difference identity `J(0) - J(1) = (f 0 - f 1) • (M₂ - M₁)` for
`scalarExpectedCov` without assuming `f 0 = 1`. -/
theorem scalarExpectedCov_zero_sub_one_eq (A Q : Matrix n n ℝ) (C : Matrix (Fin 1) n ℝ)
    (R₁ R₂ : Matrix (Fin 1) (Fin 1) ℝ) (P : Matrix n n ℝ) (f : ℝ → ℝ) :
    scalarExpectedCov A Q C R₁ R₂ P f 0 - scalarExpectedCov A Q C R₁ R₂ P f 1 =
      (f 0 - f 1) • (scalarSensorCovTwo A C R₂ P - scalarSensorCovOne A C R₁ P) := by
  ext i j
  simp only [scalarExpectedCov_apply, sub_zero, sub_self, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul]
  ring

/-- Endpoint difference identity `J(0) - J(1) = (1 - f 1) • (M₂ - M₁)` when `f 0 = 1`. -/
theorem scalarExpectedCov_zero_sub_one (A Q : Matrix n n ℝ) (C : Matrix (Fin 1) n ℝ)
    (R₁ R₂ : Matrix (Fin 1) (Fin 1) ℝ) (P : Matrix n n ℝ) {f : ℝ → ℝ} (hf₀ : f 0 = 1) :
    scalarExpectedCov A Q C R₁ R₂ P f 0 - scalarExpectedCov A Q C R₁ R₂ P f 1 =
      (1 - f 1) • (scalarSensorCovTwo A C R₂ P - scalarSensorCovOne A C R₁ P) := by
  rw [scalarExpectedCov_zero_sub_one_eq, hf₀]

/-- When $P \succeq 0$, $R_1, R_2 \succ 0$, and $R_2 \le R_1$, the second sensor achieves a
Loewner larger covariance reduction: `scalarSensorCovOne A C R₁ P ≤ scalarSensorCovTwo A C R₂ P`.
-/
theorem scalarSensorCovOne_le_two_of_le (A : Matrix n n ℝ) (C : Matrix (Fin 1) n ℝ)
    {R₁ R₂ : Matrix (Fin 1) (Fin 1) ℝ} {P : Matrix n n ℝ}
    (hP : P.PosSemidef) (hR₁ : R₁.PosDef) (hR₂ : R₂.PosDef) (hR₁₂ : R₂ ≤ R₁) :
    scalarSensorCovOne A C R₁ P ≤ scalarSensorCovTwo A C R₂ P := by
  rw [Matrix.le_iff, scalarSensorCovTwo_eq_smul A C hP hR₂,
    scalarSensorCovOne_eq_smul A C hP hR₁, ← sub_smul]
  have ht : 0 ≤ scalarPriorObsCov C P 0 0 := scalarPriorObsCov_zero_zero_nonneg C hP
  have hr₂ : 0 < R₂ 0 0 := scalarMatrix_posDef_iff.mp hR₂
  have hr₁₂ : R₂ 0 0 ≤ R₁ 0 0 := scalarMatrix_le_iff.mp hR₁₂
  have hinv_le : 1 / (scalarPriorObsCov C P 0 0 + R₁ 0 0) ≤
      1 / (scalarPriorObsCov C P 0 0 + R₂ 0 0) :=
    one_div_le_one_div_of_le (add_pos_of_nonneg_of_pos ht hr₂)
      (add_le_add_right hr₁₂ (scalarPriorObsCov C P 0 0))
  exact (posSemidef_scalarGram A C hP).smul (sub_nonneg.mpr hinv_le)

/-- Dual noise-dominance comparison: when $P \succeq 0$, $R_1, R_2 \succ 0$, and $R_1 \le R_2$,
`scalarSensorCovTwo A C R₂ P ≤ scalarSensorCovOne A C R₁ P`. -/
theorem scalarSensorCovTwo_le_one_of_le (A : Matrix n n ℝ) (C : Matrix (Fin 1) n ℝ)
    {R₁ R₂ : Matrix (Fin 1) (Fin 1) ℝ} {P : Matrix n n ℝ}
    (hP : P.PosSemidef) (hR₁ : R₁.PosDef) (hR₂ : R₂.PosDef) (hR₂₁ : R₁ ≤ R₂) :
    scalarSensorCovTwo A C R₂ P ≤ scalarSensorCovOne A C R₁ P := by
  rw [scalarSensorCovTwo_eq_one, ← scalarSensorCovTwo_eq_one A C R₁ P]
  exact scalarSensorCovOne_le_two_of_le A C hP hR₂ hR₁ hR₂₁

/-- Second-sensor Loewner optimality (`d = 1`) for `scalarExpectedCov` on `[0, 1]` when
$P \succeq 0$, $R_1, R_2 \succ 0$, $R_2 \le R_1$, and $f : [0, 1] \to [0, 1]$ is twice
differentiable within `[0, 1]`, convex, antitone, and satisfies $f(0) = 1$. -/
theorem isLeast_scalarExpectedCov_one_of_le_of_deriv2 (A Q : Matrix n n ℝ)
    (C : Matrix (Fin 1) n ℝ) {R₁ R₂ : Matrix (Fin 1) (Fin 1) ℝ} {P : Matrix n n ℝ}
    {f : ℝ → ℝ} (hP : P.PosSemidef) (hR₁ : R₁.PosDef) (hR₂ : R₂.PosDef) (hR₁₂ : R₂ ≤ R₁)
    (hf_maps : MapsTo f (Icc 0 1) (Icc 0 1)) (hf' : DifferentiableOn ℝ f (Icc 0 1))
    (hf'' : DifferentiableOn ℝ (derivWithin f (Icc 0 1)) (Icc 0 1))
    (hf_conv : ConvexOn ℝ (Icc 0 1) f) (hf_anti : AntitoneOn f (Icc 0 1)) (hf₀ : f 0 = 1) :
    IsLeast (scalarExpectedCov A Q C R₁ R₂ P f '' Icc 0 1)
      (scalarExpectedCov A Q C R₁ R₂ P f 1) := by
  refine isLeast_Icc_one_of_concaveOn_of_le
    (concaveOn_scalarExpectedCov_of_deriv2 A Q C hP hR₁ hR₂ hf_maps hf' hf'' hf_conv hf_anti hf₀)
    ?_
  rw [Matrix.le_iff, scalarExpectedCov_zero_sub_one A Q C R₁ R₂ P hf₀]
  exact (Matrix.le_iff.mp (scalarSensorCovOne_le_two_of_le A C hP hR₁ hR₂ hR₁₂)).smul
    (sub_nonneg.mpr (hf_maps (right_mem_Icc.mpr zero_le_one)).2)

/-- Second-sensor Loewner optimality (`d = 1`) for `expectedErrorCov` on `[0, 1]` when
$P \succeq 0$, $R_1, R_2 \succ 0$, $R_2 \le R_1$, and $f : [0, 1] \to [0, 1]$ is twice
differentiable within `[0, 1]`, convex, antitone, and satisfies $f(0) = 1$. -/
theorem isLeast_expectedErrorCov_scalar_one_of_le_of_deriv2 (A Q : Matrix n n ℝ)
    (C : Matrix (Fin 1) n ℝ) {R₁ R₂ : Matrix (Fin 1) (Fin 1) ℝ} {P : Matrix n n ℝ}
    {f : ℝ → ℝ} (hP : P.PosSemidef) (hR₁ : R₁.PosDef) (hR₂ : R₂.PosDef) (hR₁₂ : R₂ ≤ R₁)
    (hf_maps : MapsTo f (Icc 0 1) (Icc 0 1)) (hf' : DifferentiableOn ℝ f (Icc 0 1))
    (hf'' : DifferentiableOn ℝ (derivWithin f (Icc 0 1)) (Icc 0 1))
    (hf_conv : ConvexOn ℝ (Icc 0 1) f) (hf_anti : AntitoneOn f (Icc 0 1)) (hf₀ : f 0 = 1) :
    IsLeast
      ((fun d ↦ expectedErrorCov A Q (fun _ : Fin 2 ↦ C) ![R₁, R₂] P ![f d, f (1 - d)]) ''
        Icc 0 1)
      (expectedErrorCov A Q (fun _ : Fin 2 ↦ C) ![R₁, R₂] P ![f 1, f (1 - 1)]) := by
  rw [expectedErrorCov_scalar_fun_eq, expectedErrorCov_scalar_eq]
  exact isLeast_scalarExpectedCov_one_of_le_of_deriv2 A Q C hP hR₁ hR₂ hR₁₂ hf_maps hf' hf''
    hf_conv hf_anti hf₀

/-- Differentiability-free second-sensor Loewner optimality (`d = 1`) for `scalarExpectedCov` on
`[0, 1]` when $R_2 \le R_1$. -/
theorem isLeast_scalarExpectedCov_one_of_le (A Q : Matrix n n ℝ) (C : Matrix (Fin 1) n ℝ)
    {R₁ R₂ : Matrix (Fin 1) (Fin 1) ℝ} {P : Matrix n n ℝ} {f : ℝ → ℝ}
    (hP : P.PosSemidef) (hR₁ : R₁.PosDef) (hR₂ : R₂.PosDef) (hR₁₂ : R₂ ≤ R₁)
    (hf_maps : MapsTo f (Icc 0 1) (Icc 0 1)) (hf_conv : ConvexOn ℝ (Icc 0 1) f)
    (hf_anti : AntitoneOn f (Icc 0 1)) :
    IsLeast (scalarExpectedCov A Q C R₁ R₂ P f '' Icc 0 1)
      (scalarExpectedCov A Q C R₁ R₂ P f 1) := by
  refine isLeast_Icc_one_of_concaveOn_of_le
    (concaveOn_scalarExpectedCov A Q C hP hR₁ hR₂ hf_maps hf_conv hf_anti) ?_
  rw [Matrix.le_iff, scalarExpectedCov_zero_sub_one_eq]
  exact (Matrix.le_iff.mp (scalarSensorCovOne_le_two_of_le A C hP hR₁ hR₂ hR₁₂)).smul
    (sub_nonneg.mpr (hf_anti (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
      zero_le_one))

/-- Differentiability-free second-sensor Loewner optimality (`d = 1`) for `expectedErrorCov` on
`[0, 1]` when $R_2 \le R_1$. -/
theorem isLeast_expectedErrorCov_scalar_one_of_le (A Q : Matrix n n ℝ) (C : Matrix (Fin 1) n ℝ)
    {R₁ R₂ : Matrix (Fin 1) (Fin 1) ℝ} {P : Matrix n n ℝ} {f : ℝ → ℝ}
    (hP : P.PosSemidef) (hR₁ : R₁.PosDef) (hR₂ : R₂.PosDef) (hR₁₂ : R₂ ≤ R₁)
    (hf_maps : MapsTo f (Icc 0 1) (Icc 0 1)) (hf_conv : ConvexOn ℝ (Icc 0 1) f)
    (hf_anti : AntitoneOn f (Icc 0 1)) :
    IsLeast
      ((fun d ↦ expectedErrorCov A Q (fun _ : Fin 2 ↦ C) ![R₁, R₂] P ![f d, f (1 - d)]) ''
        Icc 0 1)
      (expectedErrorCov A Q (fun _ : Fin 2 ↦ C) ![R₁, R₂] P ![f 1, f (1 - 1)]) := by
  rw [expectedErrorCov_scalar_fun_eq, expectedErrorCov_scalar_eq]
  exact isLeast_scalarExpectedCov_one_of_le A Q C hP hR₁ hR₂ hR₁₂ hf_maps hf_conv hf_anti

/-- First-sensor Loewner optimality (`d = 0`) for `scalarExpectedCov` on `[0, 1]` when
$P \succeq 0$, $R_1, R_2 \succ 0$, $R_1 \le R_2$, and $f : [0, 1] \to [0, 1]$ is twice
differentiable within `[0, 1]`, convex, antitone, and satisfies $f(0) = 1$. -/
theorem isLeast_scalarExpectedCov_zero_of_le_of_deriv2 (A Q : Matrix n n ℝ)
    (C : Matrix (Fin 1) n ℝ) {R₁ R₂ : Matrix (Fin 1) (Fin 1) ℝ} {P : Matrix n n ℝ}
    {f : ℝ → ℝ} (hP : P.PosSemidef) (hR₁ : R₁.PosDef) (hR₂ : R₂.PosDef) (hR₂₁ : R₁ ≤ R₂)
    (hf_maps : MapsTo f (Icc 0 1) (Icc 0 1)) (hf' : DifferentiableOn ℝ f (Icc 0 1))
    (hf'' : DifferentiableOn ℝ (derivWithin f (Icc 0 1)) (Icc 0 1))
    (hf_conv : ConvexOn ℝ (Icc 0 1) f) (hf_anti : AntitoneOn f (Icc 0 1)) (hf₀ : f 0 = 1) :
    IsLeast (scalarExpectedCov A Q C R₁ R₂ P f '' Icc 0 1)
      (scalarExpectedCov A Q C R₁ R₂ P f 0) := by
  refine isLeast_Icc_zero_of_concaveOn_of_le
    (concaveOn_scalarExpectedCov_of_deriv2 A Q C hP hR₁ hR₂ hf_maps hf' hf'' hf_conv hf_anti hf₀)
    ?_
  rw [Matrix.le_iff, ← neg_sub (scalarExpectedCov A Q C R₁ R₂ P f 0),
    scalarExpectedCov_zero_sub_one A Q C R₁ R₂ P hf₀, ← smul_neg, neg_sub]
  exact (Matrix.le_iff.mp (scalarSensorCovTwo_le_one_of_le A C hP hR₁ hR₂ hR₂₁)).smul
    (sub_nonneg.mpr (hf_maps (right_mem_Icc.mpr zero_le_one)).2)

/-- First-sensor Loewner optimality (`d = 0`) for `expectedErrorCov` on `[0, 1]` when
$P \succeq 0$, $R_1, R_2 \succ 0$, $R_1 \le R_2$, and $f : [0, 1] \to [0, 1]$ is twice
differentiable within `[0, 1]`, convex, antitone, and satisfies $f(0) = 1$. -/
theorem isLeast_expectedErrorCov_scalar_zero_of_le_of_deriv2 (A Q : Matrix n n ℝ)
    (C : Matrix (Fin 1) n ℝ) {R₁ R₂ : Matrix (Fin 1) (Fin 1) ℝ} {P : Matrix n n ℝ}
    {f : ℝ → ℝ} (hP : P.PosSemidef) (hR₁ : R₁.PosDef) (hR₂ : R₂.PosDef) (hR₂₁ : R₁ ≤ R₂)
    (hf_maps : MapsTo f (Icc 0 1) (Icc 0 1)) (hf' : DifferentiableOn ℝ f (Icc 0 1))
    (hf'' : DifferentiableOn ℝ (derivWithin f (Icc 0 1)) (Icc 0 1))
    (hf_conv : ConvexOn ℝ (Icc 0 1) f) (hf_anti : AntitoneOn f (Icc 0 1)) (hf₀ : f 0 = 1) :
    IsLeast
      ((fun d ↦ expectedErrorCov A Q (fun _ : Fin 2 ↦ C) ![R₁, R₂] P ![f d, f (1 - d)]) ''
        Icc 0 1)
      (expectedErrorCov A Q (fun _ : Fin 2 ↦ C) ![R₁, R₂] P ![f 0, f (1 - 0)]) := by
  rw [expectedErrorCov_scalar_fun_eq, expectedErrorCov_scalar_eq]
  exact isLeast_scalarExpectedCov_zero_of_le_of_deriv2 A Q C hP hR₁ hR₂ hR₂₁ hf_maps hf' hf''
    hf_conv hf_anti hf₀

/-- Differentiability-free first-sensor Loewner optimality (`d = 0`) for `scalarExpectedCov` on
`[0, 1]` when $R_1 \le R_2$. -/
theorem isLeast_scalarExpectedCov_zero_of_le (A Q : Matrix n n ℝ) (C : Matrix (Fin 1) n ℝ)
    {R₁ R₂ : Matrix (Fin 1) (Fin 1) ℝ} {P : Matrix n n ℝ} {f : ℝ → ℝ}
    (hP : P.PosSemidef) (hR₁ : R₁.PosDef) (hR₂ : R₂.PosDef) (hR₂₁ : R₁ ≤ R₂)
    (hf_maps : MapsTo f (Icc 0 1) (Icc 0 1)) (hf_conv : ConvexOn ℝ (Icc 0 1) f)
    (hf_anti : AntitoneOn f (Icc 0 1)) :
    IsLeast (scalarExpectedCov A Q C R₁ R₂ P f '' Icc 0 1)
      (scalarExpectedCov A Q C R₁ R₂ P f 0) := by
  refine isLeast_Icc_zero_of_concaveOn_of_le
    (concaveOn_scalarExpectedCov A Q C hP hR₁ hR₂ hf_maps hf_conv hf_anti) ?_
  rw [Matrix.le_iff, ← neg_sub (scalarExpectedCov A Q C R₁ R₂ P f 0),
    scalarExpectedCov_zero_sub_one_eq, ← smul_neg, neg_sub]
  exact (Matrix.le_iff.mp (scalarSensorCovTwo_le_one_of_le A C hP hR₁ hR₂ hR₂₁)).smul
    (sub_nonneg.mpr (hf_anti (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
      zero_le_one))

/-- Differentiability-free first-sensor Loewner optimality (`d = 0`) for `expectedErrorCov` on
`[0, 1]` when $R_1 \le R_2$. -/
theorem isLeast_expectedErrorCov_scalar_zero_of_le (A Q : Matrix n n ℝ) (C : Matrix (Fin 1) n ℝ)
    {R₁ R₂ : Matrix (Fin 1) (Fin 1) ℝ} {P : Matrix n n ℝ} {f : ℝ → ℝ}
    (hP : P.PosSemidef) (hR₁ : R₁.PosDef) (hR₂ : R₂.PosDef) (hR₂₁ : R₁ ≤ R₂)
    (hf_maps : MapsTo f (Icc 0 1) (Icc 0 1)) (hf_conv : ConvexOn ℝ (Icc 0 1) f)
    (hf_anti : AntitoneOn f (Icc 0 1)) :
    IsLeast
      ((fun d ↦ expectedErrorCov A Q (fun _ : Fin 2 ↦ C) ![R₁, R₂] P ![f d, f (1 - d)]) ''
        Icc 0 1)
      (expectedErrorCov A Q (fun _ : Fin 2 ↦ C) ![R₁, R₂] P ![f 0, f (1 - 0)]) := by
  rw [expectedErrorCov_scalar_fun_eq, expectedErrorCov_scalar_eq]
  exact isLeast_scalarExpectedCov_zero_of_le A Q C hP hR₁ hR₂ hR₂₁ hf_maps hf_conv hf_anti

/-- Disjunctive endpoint optimality for `scalarExpectedCov` on `[0, 1]`: when $P \succeq 0$,
$R_1, R_2 \succ 0$, and $f : [0, 1] \to [0, 1]$ is twice differentiable within `[0, 1]`, convex,
antitone, and satisfies $f(0) = 1$, either `d = 0` or `d = 1` achieves the Loewner-least value of
`scalarExpectedCov` over `[0, 1]`. -/
theorem isLeast_scalarExpectedCov_zero_or_one_of_deriv2 (A Q : Matrix n n ℝ)
    (C : Matrix (Fin 1) n ℝ) {R₁ R₂ : Matrix (Fin 1) (Fin 1) ℝ} {P : Matrix n n ℝ}
    {f : ℝ → ℝ} (hP : P.PosSemidef) (hR₁ : R₁.PosDef) (hR₂ : R₂.PosDef)
    (hf_maps : MapsTo f (Icc 0 1) (Icc 0 1)) (hf' : DifferentiableOn ℝ f (Icc 0 1))
    (hf'' : DifferentiableOn ℝ (derivWithin f (Icc 0 1)) (Icc 0 1))
    (hf_conv : ConvexOn ℝ (Icc 0 1) f) (hf_anti : AntitoneOn f (Icc 0 1)) (hf₀ : f 0 = 1) :
    IsLeast (scalarExpectedCov A Q C R₁ R₂ P f '' Icc 0 1)
        (scalarExpectedCov A Q C R₁ R₂ P f 0) ∨
      IsLeast (scalarExpectedCov A Q C R₁ R₂ P f '' Icc 0 1)
        (scalarExpectedCov A Q C R₁ R₂ P f 1) := by
  rcases le_total (R₁ 0 0) (R₂ 0 0) with hle | hle
  · exact Or.inl (isLeast_scalarExpectedCov_zero_of_le_of_deriv2 A Q C hP hR₁ hR₂
      (scalarMatrix_le_iff.mpr hle) hf_maps hf' hf'' hf_conv hf_anti hf₀)
  · exact Or.inr (isLeast_scalarExpectedCov_one_of_le_of_deriv2 A Q C hP hR₁ hR₂
      (scalarMatrix_le_iff.mpr hle) hf_maps hf' hf'' hf_conv hf_anti hf₀)

/-- Existential sensor-endpoint formulation of `isLeast_scalarExpectedCov_zero_or_one_of_deriv2`:
there exists a sensor position `d ∈ {0, 1}` achieving the Loewner-least `scalarExpectedCov` on
`[0, 1]`. -/
theorem exists_sensor_isLeast_scalarExpectedCov_of_deriv2 (A Q : Matrix n n ℝ)
    (C : Matrix (Fin 1) n ℝ) {R₁ R₂ : Matrix (Fin 1) (Fin 1) ℝ} {P : Matrix n n ℝ}
    {f : ℝ → ℝ} (hP : P.PosSemidef) (hR₁ : R₁.PosDef) (hR₂ : R₂.PosDef)
    (hf_maps : MapsTo f (Icc 0 1) (Icc 0 1)) (hf' : DifferentiableOn ℝ f (Icc 0 1))
    (hf'' : DifferentiableOn ℝ (derivWithin f (Icc 0 1)) (Icc 0 1))
    (hf_conv : ConvexOn ℝ (Icc 0 1) f) (hf_anti : AntitoneOn f (Icc 0 1)) (hf₀ : f 0 = 1) :
    ∃ d ∈ ({0, 1} : Set ℝ),
      IsLeast (scalarExpectedCov A Q C R₁ R₂ P f '' Icc 0 1)
        (scalarExpectedCov A Q C R₁ R₂ P f d) := by
  rcases isLeast_scalarExpectedCov_zero_or_one_of_deriv2 A Q C hP hR₁ hR₂ hf_maps hf' hf''
      hf_conv hf_anti hf₀ with h0 | h1
  · exact ⟨0, by simp, h0⟩
  · exact ⟨1, by simp, h1⟩

/-- Disjunctive endpoint optimality for `expectedErrorCov` on `[0, 1]` when $P \succeq 0$,
$R_1, R_2 \succ 0$, and $f : [0, 1] \to [0, 1]$ is twice differentiable within `[0, 1]`, convex,
antitone, and satisfies $f(0) = 1$. -/
theorem isLeast_expectedErrorCov_scalar_zero_or_one_of_deriv2 (A Q : Matrix n n ℝ)
    (C : Matrix (Fin 1) n ℝ) {R₁ R₂ : Matrix (Fin 1) (Fin 1) ℝ} {P : Matrix n n ℝ}
    {f : ℝ → ℝ} (hP : P.PosSemidef) (hR₁ : R₁.PosDef) (hR₂ : R₂.PosDef)
    (hf_maps : MapsTo f (Icc 0 1) (Icc 0 1)) (hf' : DifferentiableOn ℝ f (Icc 0 1))
    (hf'' : DifferentiableOn ℝ (derivWithin f (Icc 0 1)) (Icc 0 1))
    (hf_conv : ConvexOn ℝ (Icc 0 1) f) (hf_anti : AntitoneOn f (Icc 0 1)) (hf₀ : f 0 = 1) :
    IsLeast
        ((fun d ↦ expectedErrorCov A Q (fun _ : Fin 2 ↦ C) ![R₁, R₂] P ![f d, f (1 - d)]) ''
          Icc 0 1)
        (expectedErrorCov A Q (fun _ : Fin 2 ↦ C) ![R₁, R₂] P ![f 0, f (1 - 0)]) ∨
      IsLeast
        ((fun d ↦ expectedErrorCov A Q (fun _ : Fin 2 ↦ C) ![R₁, R₂] P ![f d, f (1 - d)]) ''
          Icc 0 1)
        (expectedErrorCov A Q (fun _ : Fin 2 ↦ C) ![R₁, R₂] P ![f 1, f (1 - 1)]) := by
  rw [expectedErrorCov_scalar_fun_eq, expectedErrorCov_scalar_eq, expectedErrorCov_scalar_eq]
  exact isLeast_scalarExpectedCov_zero_or_one_of_deriv2 A Q C hP hR₁ hR₂ hf_maps hf' hf''
    hf_conv hf_anti hf₀

/-- Existential sensor-endpoint optimality for `expectedErrorCov` on `[0, 1]` when $P \succeq 0$,
$R_1, R_2 \succ 0$, and $f : [0, 1] \to [0, 1]$ is twice differentiable within `[0, 1]`, convex,
antitone, and satisfies $f(0) = 1$. -/
theorem exists_sensor_isLeast_expectedErrorCov_scalar_of_deriv2 (A Q : Matrix n n ℝ)
    (C : Matrix (Fin 1) n ℝ) {R₁ R₂ : Matrix (Fin 1) (Fin 1) ℝ} {P : Matrix n n ℝ}
    {f : ℝ → ℝ} (hP : P.PosSemidef) (hR₁ : R₁.PosDef) (hR₂ : R₂.PosDef)
    (hf_maps : MapsTo f (Icc 0 1) (Icc 0 1)) (hf' : DifferentiableOn ℝ f (Icc 0 1))
    (hf'' : DifferentiableOn ℝ (derivWithin f (Icc 0 1)) (Icc 0 1))
    (hf_conv : ConvexOn ℝ (Icc 0 1) f) (hf_anti : AntitoneOn f (Icc 0 1)) (hf₀ : f 0 = 1) :
    ∃ d ∈ ({0, 1} : Set ℝ),
      IsLeast
        ((fun t ↦ expectedErrorCov A Q (fun _ : Fin 2 ↦ C) ![R₁, R₂] P ![f t, f (1 - t)]) ''
          Icc 0 1)
        (expectedErrorCov A Q (fun _ : Fin 2 ↦ C) ![R₁, R₂] P ![f d, f (1 - d)]) := by
  rcases isLeast_expectedErrorCov_scalar_zero_or_one_of_deriv2 A Q C hP hR₁ hR₂ hf_maps hf' hf''
      hf_conv hf_anti hf₀ with h0 | h1
  · exact ⟨0, by simp, h0⟩
  · exact ⟨1, by simp, h1⟩

/-- Differentiability-free disjunctive endpoint optimality for `scalarExpectedCov` on `[0, 1]`. -/
theorem isLeast_scalarExpectedCov_zero_or_one (A Q : Matrix n n ℝ) (C : Matrix (Fin 1) n ℝ)
    {R₁ R₂ : Matrix (Fin 1) (Fin 1) ℝ} {P : Matrix n n ℝ} {f : ℝ → ℝ}
    (hP : P.PosSemidef) (hR₁ : R₁.PosDef) (hR₂ : R₂.PosDef)
    (hf_maps : MapsTo f (Icc 0 1) (Icc 0 1)) (hf_conv : ConvexOn ℝ (Icc 0 1) f)
    (hf_anti : AntitoneOn f (Icc 0 1)) :
    IsLeast (scalarExpectedCov A Q C R₁ R₂ P f '' Icc 0 1)
        (scalarExpectedCov A Q C R₁ R₂ P f 0) ∨
      IsLeast (scalarExpectedCov A Q C R₁ R₂ P f '' Icc 0 1)
        (scalarExpectedCov A Q C R₁ R₂ P f 1) := by
  rcases le_total (R₁ 0 0) (R₂ 0 0) with hle | hle
  · exact Or.inl (isLeast_scalarExpectedCov_zero_of_le A Q C hP hR₁ hR₂
      (scalarMatrix_le_iff.mpr hle) hf_maps hf_conv hf_anti)
  · exact Or.inr (isLeast_scalarExpectedCov_one_of_le A Q C hP hR₁ hR₂
      (scalarMatrix_le_iff.mpr hle) hf_maps hf_conv hf_anti)

/-- Differentiability-free existential sensor-endpoint optimality for `scalarExpectedCov` on
`[0, 1]`. -/
theorem exists_sensor_isLeast_scalarExpectedCov (A Q : Matrix n n ℝ) (C : Matrix (Fin 1) n ℝ)
    {R₁ R₂ : Matrix (Fin 1) (Fin 1) ℝ} {P : Matrix n n ℝ} {f : ℝ → ℝ}
    (hP : P.PosSemidef) (hR₁ : R₁.PosDef) (hR₂ : R₂.PosDef)
    (hf_maps : MapsTo f (Icc 0 1) (Icc 0 1)) (hf_conv : ConvexOn ℝ (Icc 0 1) f)
    (hf_anti : AntitoneOn f (Icc 0 1)) :
    ∃ d ∈ ({0, 1} : Set ℝ),
      IsLeast (scalarExpectedCov A Q C R₁ R₂ P f '' Icc 0 1)
        (scalarExpectedCov A Q C R₁ R₂ P f d) := by
  rcases isLeast_scalarExpectedCov_zero_or_one A Q C hP hR₁ hR₂ hf_maps hf_conv hf_anti with h0 | h1
  · exact ⟨0, by simp, h0⟩
  · exact ⟨1, by simp, h1⟩

/-- Differentiability-free disjunctive endpoint optimality for `expectedErrorCov` on `[0, 1]`. -/
theorem isLeast_expectedErrorCov_scalar_zero_or_one (A Q : Matrix n n ℝ)
    (C : Matrix (Fin 1) n ℝ) {R₁ R₂ : Matrix (Fin 1) (Fin 1) ℝ} {P : Matrix n n ℝ}
    {f : ℝ → ℝ} (hP : P.PosSemidef) (hR₁ : R₁.PosDef) (hR₂ : R₂.PosDef)
    (hf_maps : MapsTo f (Icc 0 1) (Icc 0 1)) (hf_conv : ConvexOn ℝ (Icc 0 1) f)
    (hf_anti : AntitoneOn f (Icc 0 1)) :
    IsLeast
        ((fun d ↦ expectedErrorCov A Q (fun _ : Fin 2 ↦ C) ![R₁, R₂] P ![f d, f (1 - d)]) ''
          Icc 0 1)
        (expectedErrorCov A Q (fun _ : Fin 2 ↦ C) ![R₁, R₂] P ![f 0, f (1 - 0)]) ∨
      IsLeast
        ((fun d ↦ expectedErrorCov A Q (fun _ : Fin 2 ↦ C) ![R₁, R₂] P ![f d, f (1 - d)]) ''
          Icc 0 1)
        (expectedErrorCov A Q (fun _ : Fin 2 ↦ C) ![R₁, R₂] P ![f 1, f (1 - 1)]) := by
  rw [expectedErrorCov_scalar_fun_eq, expectedErrorCov_scalar_eq, expectedErrorCov_scalar_eq]
  exact isLeast_scalarExpectedCov_zero_or_one A Q C hP hR₁ hR₂ hf_maps hf_conv hf_anti

/-- Differentiability-free existential sensor-endpoint optimality for `expectedErrorCov` on
`[0, 1]`. -/
theorem exists_sensor_isLeast_expectedErrorCov_scalar (A Q : Matrix n n ℝ)
    (C : Matrix (Fin 1) n ℝ) {R₁ R₂ : Matrix (Fin 1) (Fin 1) ℝ} {P : Matrix n n ℝ}
    {f : ℝ → ℝ} (hP : P.PosSemidef) (hR₁ : R₁.PosDef) (hR₂ : R₂.PosDef)
    (hf_maps : MapsTo f (Icc 0 1) (Icc 0 1)) (hf_conv : ConvexOn ℝ (Icc 0 1) f)
    (hf_anti : AntitoneOn f (Icc 0 1)) :
    ∃ d ∈ ({0, 1} : Set ℝ),
      IsLeast
        ((fun t ↦ expectedErrorCov A Q (fun _ : Fin 2 ↦ C) ![R₁, R₂] P ![f t, f (1 - t)]) ''
          Icc 0 1)
        (expectedErrorCov A Q (fun _ : Fin 2 ↦ C) ![R₁, R₂] P ![f d, f (1 - d)]) := by
  rcases isLeast_expectedErrorCov_scalar_zero_or_one A Q C hP hR₁ hR₂ hf_maps hf_conv hf_anti
      with h0 | h1
  · exact ⟨0, by simp, h0⟩
  · exact ⟨1, by simp, h1⟩

private lemma isLeast_range_expectedErrorCov_scalar_of_isLeast_Icc (A Q : Matrix n n ℝ)
    (C : Matrix (Fin 1) n ℝ) {R₁ R₂ : Matrix (Fin 1) (Fin 1) ℝ} {P : Matrix n n ℝ} {f : ℝ → ℝ}
    (hP : P.PosSemidef) (hR₁ : R₁.PosDef) (hR₂ : R₂.PosDef)
    (hf_anti : AntitoneOn f (Ici 0)) (hf_mem : ∀ r, 0 ≤ r → f r ∈ Icc 0 1)
    {d : ℝ} (hd : d ∈ Icc (0 : ℝ) 1)
    (hIcc : IsLeast
      ((fun t ↦ expectedErrorCov A Q (fun _ : Fin 2 ↦ C) ![R₁, R₂] P ![f t, f (1 - t)]) ''
        Icc 0 1)
      (expectedErrorCov A Q (fun _ : Fin 2 ↦ C) ![R₁, R₂] P ![f d, f (1 - d)])) :
    let Jℝ := fun x : ℝ ↦
      expectedErrorCov A Q (fun _ : Fin 2 ↦ C) ![R₁, R₂] P ![f |x|, f |x - 1|]
    IsLeast (range Jℝ) (Jℝ d) := by
  intro Jℝ
  have hR : ∀ j : Fin 2, (![R₁, R₂] j).PosDef := fun j ↦ by
    fin_cases j
    · exact hR₁
    · exact hR₂
  have hJd : Jℝ d = expectedErrorCov A Q (fun _ : Fin 2 ↦ C) ![R₁, R₂] P ![f d, f (1 - d)] := by
    dsimp only [Jℝ]
    rw [abs_of_nonneg hd.1, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hd.2)]
  refine ⟨⟨d, rfl⟩, ?_⟩
  rintro _ ⟨x, rfl⟩
  obtain ⟨hmem, hclamp⟩ := expectedErrorCov_fin_two_clamp_Icc_le A Q
    (fun _ : Fin 2 ↦ C) hP hR hf_anti hf_mem x
  rw [hJd]
  exact (hIcc.2 ⟨_, hmem, rfl⟩).trans hclamp

/-- Global collinear second-sensor optimality over `ℝ`: for two scalar sensors at `0` and `1`
sharing observation row `C` with $P \succeq 0$, $R_1, R_2 \succ 0$, $R_2 \le R_1$, and
distance-decreasing arrival profile `f : ℝ → ℝ` (`AntitoneOn f (Ici 0)`, mapping `Ici 0` into
`Icc 0 1`, and convex on `Icc 0 1`), sensor location `x = 1` achieves the Loewner-least value of
`expectedErrorCov A Q (fun _ : Fin 2 ↦ C) ![R₁, R₂] P ![f |x|, f |x - 1|]` across all `x : ℝ`. -/
theorem isLeast_range_expectedErrorCov_scalar_one_of_le (A Q : Matrix n n ℝ)
    (C : Matrix (Fin 1) n ℝ) {R₁ R₂ : Matrix (Fin 1) (Fin 1) ℝ} {P : Matrix n n ℝ} {f : ℝ → ℝ}
    (hP : P.PosSemidef) (hR₁ : R₁.PosDef) (hR₂ : R₂.PosDef) (hR₁₂ : R₂ ≤ R₁)
    (hf_anti : AntitoneOn f (Ici 0)) (hf_mem : ∀ r, 0 ≤ r → f r ∈ Icc 0 1)
    (hf_conv : ConvexOn ℝ (Icc 0 1) f) :
    let Jℝ := fun x : ℝ ↦
      expectedErrorCov A Q (fun _ : Fin 2 ↦ C) ![R₁, R₂] P ![f |x|, f |x - 1|]
    IsLeast (range Jℝ) (Jℝ 1) :=
  isLeast_range_expectedErrorCov_scalar_of_isLeast_Icc A Q C hP hR₁ hR₂ hf_anti hf_mem
    (right_mem_Icc.mpr zero_le_one)
    (isLeast_expectedErrorCov_scalar_one_of_le A Q C hP hR₁ hR₂ hR₁₂
      (fun _ hr ↦ hf_mem _ hr.1) hf_conv (hf_anti.mono Icc_subset_Ici_self))

/-- Global collinear first-sensor optimality over `ℝ`: for two scalar sensors at `0` and `1`
sharing observation row `C` with $P \succeq 0$, $R_1, R_2 \succ 0$, $R_1 \le R_2$, and
distance-decreasing arrival profile `f : ℝ → ℝ` (`AntitoneOn f (Ici 0)`, mapping `Ici 0` into
`Icc 0 1`, and convex on `Icc 0 1`), sensor location `x = 0` achieves the Loewner-least value of
`expectedErrorCov A Q (fun _ : Fin 2 ↦ C) ![R₁, R₂] P ![f |x|, f |x - 1|]` across all `x : ℝ`. -/
theorem isLeast_range_expectedErrorCov_scalar_zero_of_le (A Q : Matrix n n ℝ)
    (C : Matrix (Fin 1) n ℝ) {R₁ R₂ : Matrix (Fin 1) (Fin 1) ℝ} {P : Matrix n n ℝ} {f : ℝ → ℝ}
    (hP : P.PosSemidef) (hR₁ : R₁.PosDef) (hR₂ : R₂.PosDef) (hR₂₁ : R₁ ≤ R₂)
    (hf_anti : AntitoneOn f (Ici 0)) (hf_mem : ∀ r, 0 ≤ r → f r ∈ Icc 0 1)
    (hf_conv : ConvexOn ℝ (Icc 0 1) f) :
    let Jℝ := fun x : ℝ ↦
      expectedErrorCov A Q (fun _ : Fin 2 ↦ C) ![R₁, R₂] P ![f |x|, f |x - 1|]
    IsLeast (range Jℝ) (Jℝ 0) :=
  isLeast_range_expectedErrorCov_scalar_of_isLeast_Icc A Q C hP hR₁ hR₂ hf_anti hf_mem
    (left_mem_Icc.mpr zero_le_one)
    (isLeast_expectedErrorCov_scalar_zero_of_le A Q C hP hR₁ hR₂ hR₂₁
      (fun _ hr ↦ hf_mem _ hr.1) hf_conv (hf_anti.mono Icc_subset_Ici_self))

/-- Global collinear endpoint optimality over `ℝ`: for two scalar sensors at `0` and `1` sharing
observation row `C` with $P \succeq 0$, $R_1, R_2 \succ 0$, and distance-decreasing arrival profile
`f : ℝ → ℝ` (`AntitoneOn f (Ici 0)`, mapping `Ici 0` into `Icc 0 1`, and convex on `Icc 0 1`),
either `x = 0` or `x = 1` achieves the Loewner-least value of
`expectedErrorCov A Q (fun _ : Fin 2 ↦ C) ![R₁, R₂] P ![f |x|, f |x - 1|]` across all `x : ℝ`. -/
theorem isLeast_range_expectedErrorCov_scalar_zero_or_one (A Q : Matrix n n ℝ)
    (C : Matrix (Fin 1) n ℝ) {R₁ R₂ : Matrix (Fin 1) (Fin 1) ℝ} {P : Matrix n n ℝ} {f : ℝ → ℝ}
    (hP : P.PosSemidef) (hR₁ : R₁.PosDef) (hR₂ : R₂.PosDef)
    (hf_anti : AntitoneOn f (Ici 0)) (hf_mem : ∀ r, 0 ≤ r → f r ∈ Icc 0 1)
    (hf_conv : ConvexOn ℝ (Icc 0 1) f) :
    let Jℝ := fun x : ℝ ↦
      expectedErrorCov A Q (fun _ : Fin 2 ↦ C) ![R₁, R₂] P ![f |x|, f |x - 1|]
    IsLeast (range Jℝ) (Jℝ 0) ∨ IsLeast (range Jℝ) (Jℝ 1) := by
  rcases le_total (R₁ 0 0) (R₂ 0 0) with hle | hle
  · exact Or.inl (isLeast_range_expectedErrorCov_scalar_zero_of_le A Q C hP hR₁ hR₂
      (scalarMatrix_le_iff.mpr hle) hf_anti hf_mem hf_conv)
  · exact Or.inr (isLeast_range_expectedErrorCov_scalar_one_of_le A Q C hP hR₁ hR₂
      (scalarMatrix_le_iff.mpr hle) hf_anti hf_mem hf_conv)

end EndpointOptimality

end Papers.arxiv_0809_4089
