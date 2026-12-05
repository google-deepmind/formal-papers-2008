module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Alvaro Francisco Huertas-Rosero,
"An Algorithm for Singular Value Decomposition of Matrices in Blocks", arXiv:0804.4305 (v2,
DCS Technical Report TR-2008-269, 2008-06-07), https://arxiv.org/abs/0804.4305.
Original paper copyright (c) 2008 Alvaro Francisco Huertas-Rosero, licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties (see Sections 5-6 of
https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Mathlib.Analysis.Matrix.PosDef

/-!
# Scalar `2 × 2` Reflection Diagonalization and Block Congruence

Formalization of the scalar `2 × 2` symmetric reflection diagonalization and `2 × 2` block
congruence expansion from Section 6 (`Blocks and the trace trick`) of Alvaro Francisco
Huertas-Rosero, *An Algorithm for Singular Value Decomposition of Matrices in Blocks*
(`arXiv:0804.4305v2`, lines 246–289, Eqs. 22–26 of `SVD_block_algorithm.tex`).

## Main declarations

* `Papers.«arxiv-0804.4305».scalarSymmReflector`,
  `Papers.«arxiv-0804.4305».scalarSymmTwoByTwo`,
  `Papers.«arxiv-0804.4305».scalarSymmParam`,
  `Papers.«arxiv-0804.4305».isSymm_scalarSymmReflector`,
  `Papers.«arxiv-0804.4305».scalarSymmReflector_mul_self`,
  `Papers.«arxiv-0804.4305».scalarSymmReflector_mem_orthogonalGroup`,
  `Papers.«arxiv-0804.4305».scalarSymmReflector_conj_offDiag_eq_zero_iff`,
  `Papers.«arxiv-0804.4305».scalarSymmReflector_alpha_sub`,
  `Papers.«arxiv-0804.4305».scalarSymmParam_mem_Icc`,
  `Papers.«arxiv-0804.4305».scalarSymmReflector_scalarSymmParam_mem_orthogonalGroup`,
  `Papers.«arxiv-0804.4305».scalarSymmReflector_conj_scalarSymmTwoByTwo`:
  closed-form `2 × 2` symmetric reflection diagonalization (Eqs. 22–25).
* `Papers.«arxiv-0804.4305».symmBlockReflector_conj_fromBlocks`:
  symmetric `2 × 2` block congruence expansion (Eq. 26).
* `Papers.«arxiv-0804.4305».scalarSymmTwoByTwo_eq22_printed_counterexample`,
  `Papers.«arxiv-0804.4305».scalarSymmTwoByTwo_eq23_printed_counterexample`,
  `Papers.«arxiv-0804.4305».scalarSymmTwoByTwo_eq25_negB_counterexample`,
  `Papers.«arxiv-0804.4305».symmBlockReflector_eq26_missing_term_counterexample`:
  counterexamples witnessing printed discrepancies in Eqs. 22, 23, 25, and 26.

## Source correspondence

Corresponds to `SVD_block_algorithm.tex` (`arXiv:0804.4305v2`),
Section 6 (lines 246–289, Eqs. 22–26):
* Eqs. 22–25 (lines 249–274): `Papers.«arxiv-0804.4305».scalarSymmReflector`,
  `Papers.«arxiv-0804.4305».scalarSymmTwoByTwo`, `Papers.«arxiv-0804.4305».scalarSymmParam`,
  `Papers.«arxiv-0804.4305».scalarSymmReflector_alpha_sub`,
  `Papers.«arxiv-0804.4305».scalarSymmReflector_conj_scalarSymmTwoByTwo`.
* Eq. 26 (lines 275–287): `Papers.«arxiv-0804.4305».symmBlockReflector_conj_fromBlocks`.

## Formalization Notes

* Eq. (22) (lines 257–260) interchanges `B` and `C` on the diagonal right-hand side
  (`1/2 (A + B) ± √(1/2 (A - B)² + C²)` instead of `(A + C)/2 ± √(((A - C)/2)² + B²)`); see
  `Papers.«arxiv-0804.4305».scalarSymmTwoByTwo_eq22_printed_counterexample`.
* Eq. (23) (line 265) reverses the signs of the `A` and `C` off-diagonal terms and Eq. (25)
  (line 273) omits `sgn(B)` for `B < 0`; see
  `Papers.«arxiv-0804.4305».scalarSymmTwoByTwo_eq23_printed_counterexample` and
  `Papers.«arxiv-0804.4305».scalarSymmTwoByTwo_eq25_negB_counterexample`.
* Eq. (26) (line 284) omits the term `yᵀ * B * z` in the `(2, 2)` block of `U * M * Uᵀ`; see
  `Papers.«arxiv-0804.4305».symmBlockReflector_eq26_missing_term_counterexample`.
-/

public section

namespace Papers.arxiv_0804_4305

open Matrix

/-! ### 1. Scalar `2 × 2` Symmetric Reflection Diagonalization -/

section ScalarTwoByTwo

/-- Scalar symmetric `2 × 2` reflector `[[√(1 - x²), x], [x, -√(1 - x²)]]`. -/
noncomputable def scalarSymmReflector (x : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![Real.sqrt (1 - x ^ 2), x], ![x, -Real.sqrt (1 - x ^ 2)]]

/-- Definitional expansion of `Papers.«arxiv-0804.4305».scalarSymmReflector`. -/
theorem scalarSymmReflector_def (x : ℝ) : scalarSymmReflector x =
    Matrix.of ![![Real.sqrt (1 - x ^ 2), x], ![x, -Real.sqrt (1 - x ^ 2)]] := by rfl

@[simp, grind =] theorem scalarSymmReflector_apply_zero_zero (x : ℝ) :
    scalarSymmReflector x 0 0 = Real.sqrt (1 - x ^ 2) := by rfl
@[simp, grind =] theorem scalarSymmReflector_apply_zero_one (x : ℝ) :
    scalarSymmReflector x 0 1 = x := by rfl
@[simp, grind =] theorem scalarSymmReflector_apply_one_zero (x : ℝ) :
    scalarSymmReflector x 1 0 = x := by rfl
@[simp, grind =] theorem scalarSymmReflector_apply_one_one (x : ℝ) :
    scalarSymmReflector x 1 1 = -Real.sqrt (1 - x ^ 2) := by rfl

/-- `scalarSymmReflector x` is symmetric for every `x : ℝ`. -/
theorem isSymm_scalarSymmReflector (x : ℝ) : (scalarSymmReflector x).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

@[simp, grind =] theorem scalarSymmReflector_transpose (x : ℝ) :
    (scalarSymmReflector x)ᵀ = scalarSymmReflector x := (isSymm_scalarSymmReflector x).eq

/-- `scalarSymmReflector x` is involutive whenever `x ∈ Set.Icc (-1) 1`. -/
theorem scalarSymmReflector_mul_self {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    scalarSymmReflector x * scalarSymmReflector x = 1 := by
  have h1x : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.mul_apply, Fin.sum_univ_two,
      scalarSymmReflector_apply_zero_zero, scalarSymmReflector_apply_zero_one,
      scalarSymmReflector_apply_one_zero, scalarSymmReflector_apply_one_one,
      Matrix.one_apply, ↓reduceIte, zero_ne_one, one_ne_zero]
  · rw [Real.mul_self_sqrt h1x]; ring
  · ring
  · ring
  · rw [neg_mul_neg, Real.mul_self_sqrt h1x]; ring

/-- `scalarSymmReflector x` belongs to `orthogonalGroup (Fin 2) ℝ` whenever
`x ∈ Set.Icc (-1) 1`. -/
theorem scalarSymmReflector_mem_orthogonalGroup {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    scalarSymmReflector x ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff, scalarSymmReflector_transpose]
  exact scalarSymmReflector_mul_self hx

/-- Symmetric `2 × 2` real matrix `[[A, B], [B, C]]`. -/
def scalarSymmTwoByTwo (A B C : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![A, B], ![B, C]]

/-- Definitional expansion of `Papers.«arxiv-0804.4305».scalarSymmTwoByTwo`. -/
theorem scalarSymmTwoByTwo_def (A B C : ℝ) :
    scalarSymmTwoByTwo A B C = Matrix.of ![![A, B], ![B, C]] := by rfl

@[simp, grind =] theorem scalarSymmTwoByTwo_apply_zero_zero (A B C : ℝ) :
    scalarSymmTwoByTwo A B C 0 0 = A := by rfl
@[simp, grind =] theorem scalarSymmTwoByTwo_apply_zero_one (A B C : ℝ) :
    scalarSymmTwoByTwo A B C 0 1 = B := by rfl
@[simp, grind =] theorem scalarSymmTwoByTwo_apply_one_zero (A B C : ℝ) :
    scalarSymmTwoByTwo A B C 1 0 = B := by rfl
@[simp, grind =] theorem scalarSymmTwoByTwo_apply_one_one (A B C : ℝ) :
    scalarSymmTwoByTwo A B C 1 1 = C := by rfl

/-- `scalarSymmTwoByTwo A B C` is symmetric. -/
theorem isSymm_scalarSymmTwoByTwo (A B C : ℝ) : (scalarSymmTwoByTwo A B C).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

@[simp, grind =] theorem scalarSymmTwoByTwo_transpose (A B C : ℝ) :
    (scalarSymmTwoByTwo A B C)ᵀ = scalarSymmTwoByTwo A B C := (isSymm_scalarSymmTwoByTwo A B C).eq
@[simp, grind =] theorem trace_scalarSymmTwoByTwo (A B C : ℝ) :
    (scalarSymmTwoByTwo A B C).trace = A + C := by simp [Matrix.trace, Fin.sum_univ_two]

/-- Off-diagonal `(0, 1)` entry of `scalarSymmReflector x * scalarSymmTwoByTwo A B C *
(scalarSymmReflector x)ᵀ` for `x ∈ Set.Icc (-1) 1`. -/
theorem scalarSymmReflector_conj_apply_zero_one {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1)
    (A B C : ℝ) :
    (scalarSymmReflector x * scalarSymmTwoByTwo A B C * (scalarSymmReflector x)ᵀ) 0 1 =
      x * Real.sqrt (1 - x ^ 2) * (A - C) - (1 - 2 * x ^ 2) * B := by
  have hsq := Real.mul_self_sqrt (show 0 ≤ 1 - x ^ 2 by nlinarith [hx.1, hx.2])
  simp only [scalarSymmReflector_transpose, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue,
    scalarSymmReflector_apply_zero_zero, scalarSymmReflector_apply_zero_one,
    scalarSymmReflector_apply_one_one, scalarSymmTwoByTwo_apply_zero_zero,
    scalarSymmTwoByTwo_apply_zero_one, scalarSymmTwoByTwo_apply_one_zero,
    scalarSymmTwoByTwo_apply_one_one]
  linear_combination -B * hsq

/-- Off-diagonal `(1, 0)` entry of `scalarSymmReflector x * scalarSymmTwoByTwo A B C *
(scalarSymmReflector x)ᵀ` for `x ∈ Set.Icc (-1) 1`. -/
theorem scalarSymmReflector_conj_apply_one_zero {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1)
    (A B C : ℝ) :
    (scalarSymmReflector x * scalarSymmTwoByTwo A B C * (scalarSymmReflector x)ᵀ) 1 0 =
      x * Real.sqrt (1 - x ^ 2) * (A - C) - (1 - 2 * x ^ 2) * B := by
  have hsymm :
      (scalarSymmReflector x * scalarSymmTwoByTwo A B C * (scalarSymmReflector x)ᵀ).IsSymm := by
    rw [IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      scalarSymmTwoByTwo_transpose, Matrix.mul_assoc]
  rw [← hsymm.apply 1 0, scalarSymmReflector_conj_apply_zero_one hx]

/-- Off-diagonal cancellation criterion for `scalarSymmReflector x` on `scalarSymmTwoByTwo A B C`
when `x ∈ Set.Icc (-1) 1`. -/
theorem scalarSymmReflector_conj_offDiag_eq_zero_iff {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1)
    (A B C : ℝ) :
    (scalarSymmReflector x * scalarSymmTwoByTwo A B C * (scalarSymmReflector x)ᵀ) 0 1 = 0 ↔
      x * Real.sqrt (1 - x ^ 2) * (A - C) = (1 - 2 * x ^ 2) * B := by
  rw [scalarSymmReflector_conj_apply_zero_one hx, sub_eq_zero]

/-- Double-angle substitution `α = 1 - 2 * x ^ 2` for `x ∈ Set.Icc 0 1`:
`√(1 - α ^ 2) = 2 * x * √(1 - x ^ 2)`, reducing the off-diagonal vanishing criterion to
`α * B = (1 / 2) * √(1 - α ^ 2) * (A - C)`. -/
theorem scalarSymmReflector_alpha_sub {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (A B C : ℝ) :
    let α := 1 - 2 * x ^ 2
    Real.sqrt (1 - α ^ 2) = 2 * x * Real.sqrt (1 - x ^ 2) ∧
      ((scalarSymmReflector x * scalarSymmTwoByTwo A B C * (scalarSymmReflector x)ᵀ) 0 1 = 0 ↔
        α * B = (1 / 2) * Real.sqrt (1 - α ^ 2) * (A - C)) := by
  intro α
  have hx_icc : x ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hx.1], hx.2⟩
  have hsqrt : Real.sqrt (1 - α ^ 2) = 2 * x * Real.sqrt (1 - x ^ 2) := by
    rw [show 1 - α ^ 2 = (2 * x) ^ 2 * (1 - x ^ 2) by dsimp [α]; ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith [hx.1])]
  refine ⟨hsqrt, ?_⟩
  rw [scalarSymmReflector_conj_offDiag_eq_zero_iff hx_icc, hsqrt]
  dsimp [α]; constructor <;> intro h <;> linarith

/-- Counterexample on `A = 0, B = 0, C = 1` showing that no orthogonal `2 × 2` matrix `U` can
conjugate `scalarSymmTwoByTwo A B C` to the diagonal matrix interchanging `B` and `C`
(`![1/2 * (A + B) + √(1/2 * (A - B)^2 + C^2), 1/2 * (A + B) - √(1/2 * (A - B)^2 + C^2)]`, which
has trace `A + B = 0` rather than `A + C = 1`). -/
theorem scalarSymmTwoByTwo_eq22_printed_counterexample :
    let A : ℝ := 0; let B : ℝ := 0; let C : ℝ := 1; let M := scalarSymmTwoByTwo A B C
    M.IsSymm ∧ ∀ U ∈ Matrix.orthogonalGroup (Fin 2) ℝ, U * M * Uᵀ ≠ Matrix.diagonal
      ![1 / 2 * (A + B) + Real.sqrt (1 / 2 * (A - B) ^ 2 + C ^ 2),
        1 / 2 * (A + B) - Real.sqrt (1 / 2 * (A - B) ^ 2 + C ^ 2)] := by
  intro A B C M
  refine ⟨isSymm_scalarSymmTwoByTwo A B C, fun U hU heq ↦ ?_⟩
  have htr := congrArg Matrix.trace heq
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, (Matrix.mem_orthogonalGroup_iff' _ ℝ).mp hU,
    Matrix.one_mul] at htr
  simp [M, A, B, C, Matrix.trace_diagonal, Fin.sum_univ_two] at htr

private lemma sqrt5_param_props :
    let x : ℝ := Real.sqrt ((Real.sqrt 5 - 1) / (2 * Real.sqrt 5))
    x ∈ Set.Icc (-1 : ℝ) 1 ∧ 0 < Real.sqrt 5 ∧ x * Real.sqrt (1 - x ^ 2) = 1 / Real.sqrt 5 ∧
      1 - 2 * x ^ 2 = 1 / Real.sqrt 5 := by
  intro x
  have hs5 : 0 < Real.sqrt 5 ∧ Real.sqrt 5 ^ 2 = 5 :=
    ⟨Real.sqrt_pos.mpr (by norm_num), Real.sq_sqrt (by norm_num)⟩
  have hs5_gt1 : 1 < Real.sqrt 5 := by nlinarith [hs5.1, hs5.2]
  have harg_pos : 0 < (Real.sqrt 5 - 1) / (2 * Real.sqrt 5) :=
    div_pos (by linarith) (by linarith [hs5.1])
  have harg_lt1 : (Real.sqrt 5 - 1) / (2 * Real.sqrt 5) < 1 :=
    (div_lt_one (by linarith [hs5.1])).mpr (by linarith)
  have hx_pos : 0 < x := Real.sqrt_pos.mpr harg_pos
  have hx_sq : x ^ 2 = (Real.sqrt 5 - 1) / (2 * Real.sqrt 5) := Real.sq_sqrt harg_pos.le
  have hprod : x * Real.sqrt (1 - x ^ 2) = 1 / Real.sqrt 5 :=
    (sq_eq_sq₀ (mul_nonneg hx_pos.le (Real.sqrt_nonneg _))
      (div_nonneg zero_le_one hs5.1.le)).mp <| by
      have h1x : 0 ≤ 1 - x ^ 2 := by linarith [hx_sq, harg_lt1]
      rw [mul_pow, Real.sq_sqrt h1x, hx_sq]; field_simp [hs5.1.ne']; nlinarith [hs5.2]
  exact ⟨⟨by linarith, by nlinarith⟩, hs5.1, hprod, by rw [hx_sq]; field_simp [hs5.1.ne']; ring⟩

/-- Counterexample on `A = 1, B = 1, C = 0` showing that `x = √((√5 - 1) / (2 * √5))` lies in
`[-1, 1]` and annihilates the off-diagonal of `U * M * Uᵀ`, whereas the sign-reversed relation
`(1 - x ^ 2) * B + x * √(1 - x ^ 2) * A = x * √(1 - x ^ 2) * C + x ^ 2 * B` does not hold. -/
theorem scalarSymmTwoByTwo_eq23_printed_counterexample :
    let A : ℝ := 1; let B : ℝ := 1; let C : ℝ := 0
    let x : ℝ := Real.sqrt ((Real.sqrt 5 - 1) / (2 * Real.sqrt 5))
    x ∈ Set.Icc (-1 : ℝ) 1 ∧
      (scalarSymmReflector x * scalarSymmTwoByTwo A B C * (scalarSymmReflector x)ᵀ) 0 1 = 0 ∧
      (1 - x ^ 2) * B + x * Real.sqrt (1 - x ^ 2) * A ≠
        x * Real.sqrt (1 - x ^ 2) * C + x ^ 2 * B := by
  intro A B C x
  obtain ⟨hx_icc, hs5_pos, hprod, h1_2x⟩ := sqrt5_param_props
  refine ⟨hx_icc, ?_, fun heq ↦ ?_⟩
  · rw [scalarSymmReflector_conj_apply_zero_one hx_icc, hprod, h1_2x]; simp [A, B, C]
  · have hbad : (1 - 2 * x ^ 2) + x * Real.sqrt (1 - x ^ 2) = 0 := by
      dsimp [A, B, C] at heq; linarith
    rw [hprod, h1_2x] at hbad; linarith [div_pos zero_lt_one hs5_pos]

/-- Counterexample on `A = 1, B = -1, C = 0` showing that the unsigned positive square root
`√((√((A - C)^2 + 4 * B^2) - (A - C)) / (2 * √((A - C)^2 + 4 * B^2)))` fails to annihilate the
off-diagonal entry when `B < 0`. -/
theorem scalarSymmTwoByTwo_eq25_negB_counterexample :
    let A : ℝ := 1; let B : ℝ := -1; let C : ℝ := 0
    let x_pos : ℝ := Real.sqrt ((Real.sqrt ((A - C) ^ 2 + 4 * B ^ 2) - (A - C)) /
      (2 * Real.sqrt ((A - C) ^ 2 + 4 * B ^ 2)))
    x_pos ∈ Set.Icc (-1 : ℝ) 1 ∧
      (scalarSymmReflector x_pos * scalarSymmTwoByTwo A B C *
        (scalarSymmReflector x_pos)ᵀ) 0 1 ≠ 0 := by
  intro A B C x_pos
  have hx_eq : x_pos = Real.sqrt ((Real.sqrt 5 - 1) / (2 * Real.sqrt 5)) := by
    dsimp [x_pos, A, B, C]; norm_num
  obtain ⟨hx_icc, hs5_pos, hprod, h1_2x⟩ := sqrt5_param_props
  rw [hx_eq]; refine ⟨hx_icc, ?_⟩
  rw [scalarSymmReflector_conj_apply_zero_one hx_icc, hprod, h1_2x]
  dsimp [A, B, C]; linarith [div_pos zero_lt_one hs5_pos]

/-- Signed reflection parameter diagonalizing `scalarSymmTwoByTwo A B C` for arbitrary real
entries `A, B, C`. -/
noncomputable def scalarSymmParam (A B C : ℝ) : ℝ :=
  let Δ := Real.sqrt ((A - C) ^ 2 + 4 * B ^ 2)
  if Δ = 0 then 0 else (if B < 0 then -1 else 1) * Real.sqrt ((Δ - (A - C)) / (2 * Δ))

/-- Definitional expansion of `Papers.«arxiv-0804.4305».scalarSymmParam`. -/
theorem scalarSymmParam_def (A B C : ℝ) :
    scalarSymmParam A B C =
      let Δ := Real.sqrt ((A - C) ^ 2 + 4 * B ^ 2)
      if Δ = 0 then 0
      else (if B < 0 then -1 else 1) * Real.sqrt ((Δ - (A - C)) / (2 * Δ)) := by rfl

/-- Unsigned radical form of `scalarSymmParam A B C` when `0 ≤ B` and
`(A - C) ^ 2 + 4 * B ^ 2 ≠ 0`. -/
theorem scalarSymmParam_eq_of_nonneg {A B C : ℝ} (hB : 0 ≤ B)
    (hΔ : (A - C) ^ 2 + 4 * B ^ 2 ≠ 0) :
    scalarSymmParam A B C = Real.sqrt ((Real.sqrt ((A - C) ^ 2 + 4 * B ^ 2) - (A - C)) /
      (2 * Real.sqrt ((A - C) ^ 2 + 4 * B ^ 2))) := by
  have hΔ_pos := Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) hΔ.symm)
  simp [scalarSymmParam, hΔ_pos.ne', not_lt.mpr hB]

private lemma scalarSymmParam_identities (A B C : ℝ) :
    let Δ := Real.sqrt ((A - C) ^ 2 + 4 * B ^ 2)
    let x := scalarSymmParam A B C
    x ∈ Set.Icc (-1 : ℝ) 1 ∧ (1 - 2 * x ^ 2) * Δ = A - C ∧
      2 * x * Real.sqrt (1 - x ^ 2) * Δ = 2 * B ∧
      2 * x * Real.sqrt (1 - x ^ 2) * B + (1 - 2 * x ^ 2) * ((A - C) / 2) = Δ / 2 := by
  intro Δ x
  by_cases hΔ0 : Δ = 0
  · have hsum0 : (A - C) ^ 2 + 4 * B ^ 2 = 0 := by
      have hsq := Real.sq_sqrt (show 0 ≤ (A - C) ^ 2 + 4 * B ^ 2 by positivity)
      change Δ ^ 2 = _ at hsq; nlinarith [hΔ0]
    have hAC : A - C = 0 := by nlinarith [sq_nonneg (A - C), sq_nonneg B]
    have hB0 : B = 0 := by nlinarith [sq_nonneg (A - C), sq_nonneg B]
    have hx0 : x = 0 := by simp [x, scalarSymmParam, Δ, hΔ0]
    exact ⟨by rw [hx0]; constructor <;> norm_num, by rw [hΔ0, hAC, mul_zero],
      by rw [hΔ0, hB0, mul_zero, mul_zero], by rw [hx0, hΔ0, hB0, hAC]; norm_num⟩
  · have hsum_pos : 0 < (A - C) ^ 2 + 4 * B ^ 2 := by
      by_contra hle
      exact hΔ0 (by simp [Δ, le_antisymm (not_lt.mp hle) (by positivity)])
    have hΔ_pos : 0 < Δ := Real.sqrt_pos.mpr hsum_pos
    have hΔ_sq : Δ ^ 2 = (A - C) ^ 2 + 4 * B ^ 2 := Real.sq_sqrt hsum_pos.le
    have hAC_bounds : -Δ ≤ A - C ∧ A - C ≤ Δ := abs_le.mp <| by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg B])
    have hfrac_nn : 0 ≤ (Δ - (A - C)) / (2 * Δ) := div_nonneg (by linarith) (by positivity)
    have hfrac_le1 : (Δ - (A - C)) / (2 * Δ) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    let s : ℝ := if B < 0 then -1 else 1
    have hs_sq : s ^ 2 = 1 := by dsimp [s]; split_ifs <;> norm_num
    have hs_B : s * |B| = B := by
      dsimp [s]; split_ifs with hB
      · rw [abs_of_neg hB]; ring
      · rw [abs_of_nonneg (not_lt.mp hB)]; ring
    have hx_def : x = s * Real.sqrt ((Δ - (A - C)) / (2 * Δ)) := by
      simp [x, scalarSymmParam, Δ, hΔ0, s]
    have hx_sq : x ^ 2 = (Δ - (A - C)) / (2 * Δ) := by
      rw [hx_def, mul_pow, hs_sq, one_mul, Real.sq_sqrt hfrac_nn]
    have hx_icc : x ∈ Set.Icc (-1 : ℝ) 1 := by
      rw [Set.mem_Icc, ← abs_le]
      have habs : |x| ^ 2 ≤ 1 ^ 2 := by rw [sq_abs]; linarith
      nlinarith [abs_nonneg x]
    have hid1 : (1 - 2 * x ^ 2) * Δ = A - C := by rw [hx_sq]; field_simp [hΔ_pos.ne']; ring
    have hsqrt_1x : Real.sqrt (1 - x ^ 2) = Real.sqrt ((Δ + (A - C)) / (2 * Δ)) := by
      rw [hx_sq]; congr 1; field_simp [hΔ_pos.ne']; ring
    have hprod_r : Real.sqrt ((Δ - (A - C)) / (2 * Δ)) *
        Real.sqrt ((Δ + (A - C)) / (2 * Δ)) = |B| / Δ := by
      rw [← Real.sqrt_mul hfrac_nn, show (Δ - (A - C)) / (2 * Δ) * ((Δ + (A - C)) / (2 * Δ)) =
        (|B| / Δ) ^ 2 by rw [div_pow, sq_abs]; field_simp [hΔ_pos.ne']; nlinarith [hΔ_sq],
        Real.sqrt_sq (div_nonneg (abs_nonneg B) hΔ_pos.le)]
    have hid2 : 2 * x * Real.sqrt (1 - x ^ 2) * Δ = 2 * B := by
      rw [hsqrt_1x, hx_def]
      calc 2 * (s * Real.sqrt ((Δ - (A - C)) / (2 * Δ))) *
            Real.sqrt ((Δ + (A - C)) / (2 * Δ)) * Δ
          = 2 * s * (Real.sqrt ((Δ - (A - C)) / (2 * Δ)) *
              Real.sqrt ((Δ + (A - C)) / (2 * Δ))) * Δ := by ring
        _ = 2 * (s * |B|) := by rw [hprod_r]; field_simp [hΔ_pos.ne']
        _ = 2 * B := by rw [hs_B]
    have hid3 : 2 * x * Real.sqrt (1 - x ^ 2) * B + (1 - 2 * x ^ 2) * ((A - C) / 2) = Δ / 2 := by
      have hlin : (2 * x * Real.sqrt (1 - x ^ 2) * B + (1 - 2 * x ^ 2) * ((A - C) / 2)) *
          (2 * Δ) = Δ ^ 2 := by
        calc (2 * x * Real.sqrt (1 - x ^ 2) * B + (1 - 2 * x ^ 2) * ((A - C) / 2)) * (2 * Δ)
            = (2 * x * Real.sqrt (1 - x ^ 2) * Δ) * (2 * B) +
                ((1 - 2 * x ^ 2) * Δ) * (A - C) := by ring
          _ = Δ ^ 2 := by rw [hid1, hid2]; linarith [hΔ_sq]
      field_simp [hΔ_pos.ne'] at hlin ⊢; linarith
    exact ⟨hx_icc, hid1, hid2, hid3⟩

/-- `scalarSymmParam A B C` always lies in `Set.Icc (-1) 1`. -/
theorem scalarSymmParam_mem_Icc (A B C : ℝ) :
    scalarSymmParam A B C ∈ Set.Icc (-1 : ℝ) 1 := (scalarSymmParam_identities A B C).1

/-- `scalarSymmReflector (scalarSymmParam A B C)` is always orthogonal. -/
theorem scalarSymmReflector_scalarSymmParam_mem_orthogonalGroup (A B C : ℝ) :
    scalarSymmReflector (scalarSymmParam A B C) ∈ Matrix.orthogonalGroup (Fin 2) ℝ :=
  scalarSymmReflector_mem_orthogonalGroup (scalarSymmParam_mem_Icc A B C)

/-- Closed-form `2 × 2` symmetric reflection diagonalization: for all `A, B, C : ℝ`, conjugating
`scalarSymmTwoByTwo A B C` by `scalarSymmReflector (scalarSymmParam A B C)` yields the ordered
eigenvalue diagonal matrix `diagonal ![(A + C)/2 + √(((A - C)/2)^2 + B^2),
(A + C)/2 - √(((A - C)/2)^2 + B^2)]`. -/
theorem scalarSymmReflector_conj_scalarSymmTwoByTwo (A B C : ℝ) :
    scalarSymmReflector (scalarSymmParam A B C) * scalarSymmTwoByTwo A B C *
        (scalarSymmReflector (scalarSymmParam A B C))ᵀ =
      Matrix.diagonal
        ![(A + C) / 2 + Real.sqrt (((A - C) / 2) ^ 2 + B ^ 2),
          (A + C) / 2 - Real.sqrt (((A - C) / 2) ^ 2 + B ^ 2)] := by
  obtain ⟨hx_icc, hid1, hid2, hid3⟩ := scalarSymmParam_identities A B C
  set x := scalarSymmParam A B C
  set Δ := Real.sqrt ((A - C) ^ 2 + 4 * B ^ 2)
  have hsq := Real.mul_self_sqrt (show 0 ≤ 1 - x ^ 2 by nlinarith [hx_icc.1, hx_icc.2])
  have hrad : Real.sqrt (((A - C) / 2) ^ 2 + B ^ 2) = Δ / 2 := by
    rw [show ((A - C) / 2) ^ 2 + B ^ 2 = ((A - C) ^ 2 + 4 * B ^ 2) / 4 by ring,
      Real.sqrt_div (by positivity) 4, show Real.sqrt 4 = 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have hoff0 : x * Real.sqrt (1 - x ^ 2) * (A - C) - (1 - 2 * x ^ 2) * B = 0 := by
    by_cases hΔ0 : Δ = 0
    · have hsum0 : (A - C) ^ 2 + 4 * B ^ 2 = 0 := by
        have h := Real.sq_sqrt (show 0 ≤ (A - C) ^ 2 + 4 * B ^ 2 by positivity)
        change Δ ^ 2 = _ at h; nlinarith [hΔ0]
      rw [show A - C = 0 by nlinarith [sq_nonneg (A - C), sq_nonneg B],
        show B = 0 by nlinarith [sq_nonneg (A - C), sq_nonneg B]]; ring
    · have hmulΔ : (x * Real.sqrt (1 - x ^ 2) * (A - C) - (1 - 2 * x ^ 2) * B) * (2 * Δ) = 0 := by
        calc (x * Real.sqrt (1 - x ^ 2) * (A - C) - (1 - 2 * x ^ 2) * B) * (2 * Δ)
            = (2 * x * Real.sqrt (1 - x ^ 2) * Δ) * (A - C) -
                ((1 - 2 * x ^ 2) * Δ) * (2 * B) := by ring
          _ = 0 := by rw [hid1, hid2]; ring
      exact (mul_eq_zero.mp hmulΔ).resolve_right (mul_ne_zero two_ne_zero hΔ0)
  ext i j; fin_cases i <;> fin_cases j
  · simp only [Fin.zero_eta, Fin.isValue, Matrix.diagonal_apply_eq, Matrix.cons_val_zero,
      hrad, scalarSymmReflector_transpose, Matrix.mul_apply, Fin.sum_univ_two,
      scalarSymmReflector_apply_zero_zero, scalarSymmReflector_apply_zero_one,
      scalarSymmReflector_apply_one_zero, scalarSymmTwoByTwo_apply_zero_zero,
      scalarSymmTwoByTwo_apply_zero_one, scalarSymmTwoByTwo_apply_one_zero,
      scalarSymmTwoByTwo_apply_one_one]
    linear_combination A * hsq + hid3
  · change (scalarSymmReflector x * scalarSymmTwoByTwo A B C * (scalarSymmReflector x)ᵀ) 0 1 =
      Matrix.diagonal _ 0 1
    rw [scalarSymmReflector_conj_apply_zero_one hx_icc, hoff0]; simp
  · change (scalarSymmReflector x * scalarSymmTwoByTwo A B C * (scalarSymmReflector x)ᵀ) 1 0 =
      Matrix.diagonal _ 1 0
    rw [scalarSymmReflector_conj_apply_one_zero hx_icc, hoff0]; simp
  · simp only [Fin.mk_one, Fin.isValue, Matrix.diagonal_apply_eq, Matrix.cons_val_one,
      Matrix.cons_val_zero, hrad, scalarSymmReflector_transpose, Matrix.mul_apply,
      Fin.sum_univ_two, scalarSymmReflector_apply_zero_one,
      scalarSymmReflector_apply_one_zero, scalarSymmReflector_apply_one_one,
      scalarSymmTwoByTwo_apply_zero_zero, scalarSymmTwoByTwo_apply_zero_one,
      scalarSymmTwoByTwo_apply_one_zero, scalarSymmTwoByTwo_apply_one_one]
    linear_combination C * hsq - hid3

end ScalarTwoByTwo

/-! ### 2. Symmetric `2 × 2` Block Congruence Expansion -/

section BlockCongruence

/-- Exact `2 × 2` block congruence expansion of `U * M * Uᵀ` for a symmetric block matrix
`U = fromBlocks x y yᵀ z` (`x.IsSymm`, `z.IsSymm`) and `M = fromBlocks A B Bᵀ C`. -/
theorem symmBlockReflector_conj_fromBlocks {n₁ n₂ : ℕ}
    {x : Matrix (Fin n₁) (Fin n₁) ℝ} (y : Matrix (Fin n₁) (Fin n₂) ℝ)
    {z : Matrix (Fin n₂) (Fin n₂) ℝ} (hx : x.IsSymm) (hz : z.IsSymm)
    (A : Matrix (Fin n₁) (Fin n₁) ℝ) (B : Matrix (Fin n₁) (Fin n₂) ℝ)
    (C : Matrix (Fin n₂) (Fin n₂) ℝ) :
    Matrix.fromBlocks x y yᵀ z * Matrix.fromBlocks A B Bᵀ C * (Matrix.fromBlocks x y yᵀ z)ᵀ =
      Matrix.fromBlocks
        (x * A * x + y * Bᵀ * x + x * B * yᵀ + y * C * yᵀ)
        (x * A * y + y * Bᵀ * y + x * B * z + y * C * z)
        (yᵀ * A * x + z * Bᵀ * x + yᵀ * B * yᵀ + z * C * yᵀ)
        (yᵀ * A * y + z * Bᵀ * y + yᵀ * B * z + z * C * z) := by
  rw [(IsSymm.fromBlocks hx rfl hz).eq, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  refine Matrix.fromBlocks_inj.mpr ⟨?_, ?_, ?_, ?_⟩ <;>
    (simp only [Matrix.add_mul, Matrix.mul_assoc]; abel)

private lemma invSqrt2_blockReflector_props :
    let c : ℝ := 1 / Real.sqrt 2
    let Q : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
      Matrix.fromBlocks (c • 1) (c • 1) (c • 1) (-(c • 1))
    c * c = 1 / 2 ∧ c ≠ 0 ∧ Q.IsSymm ∧ Q * Q = 1 ∧
      Q ∈ Matrix.orthogonalGroup (Fin 1 ⊕ Fin 1) ℝ := by
  intro c Q
  have hc_sq : c * c = 1 / 2 := by
    dsimp [c]; have hs2 := Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']; linarith
  have hQ_symm : Q.IsSymm := IsSymm.fromBlocks (Matrix.isSymm_one.smul c)
    (Matrix.isSymm_one.smul c).eq ((Matrix.isSymm_one.smul c).neg)
  have hQ_sq : Q * Q = 1 := by
    dsimp [Q]; rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
    refine Matrix.fromBlocks_inj.mpr ⟨?_, ?_, ?_, ?_⟩ <;> (ext i j; fin_cases i; fin_cases j)
    · simpa [hc_sq] using show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num
    · simp
    · simp
    · simpa [hc_sq] using show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num
  exact ⟨hc_sq, by dsimp [c]; positivity, hQ_symm, hQ_sq,
    (Matrix.mem_orthogonalGroup_iff _ ℝ).mpr (by rw [hQ_symm.eq]; exact hQ_sq)⟩

/-- Counterexample on a symmetric involutory orthogonal `2 × 2` block reflector (`n₁ = n₂ = 1`)
and a symmetric positive-definite block matrix `M = fromBlocks (2 • 1) 1 1 (2 • 1)`, showing that
the `(2, 2)` block of `U * M * Uᵀ` differs from `yᵀ * A * y + z * Bᵀ * y + z * C * z` (omitting
`yᵀ * B * z`). -/
theorem symmBlockReflector_eq26_missing_term_counterexample :
    let c : ℝ := 1 / Real.sqrt 2
    let x : Matrix (Fin 1) (Fin 1) ℝ := c • 1; let y : Matrix (Fin 1) (Fin 1) ℝ := c • 1
    let z : Matrix (Fin 1) (Fin 1) ℝ := -(c • 1)
    let U : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ := Matrix.fromBlocks x y yᵀ z
    let A : Matrix (Fin 1) (Fin 1) ℝ := (2 : ℝ) • 1; let B : Matrix (Fin 1) (Fin 1) ℝ := 1
    let C : Matrix (Fin 1) (Fin 1) ℝ := (2 : ℝ) • 1
    let M : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ := Matrix.fromBlocks A B Bᵀ C
    x.IsSymm ∧ z.IsSymm ∧ U.IsSymm ∧ U * U = 1 ∧
      U ∈ Matrix.orthogonalGroup (Fin 1 ⊕ Fin 1) ℝ ∧ M.PosDef ∧
      (U * M * Uᵀ).toBlocks₂₂ ≠ yᵀ * A * y + z * Bᵀ * y + z * C * z := by
  intro c x y z U A B C M
  obtain ⟨hc_sq, -, hQ_symm, hQ_sq, hQ_orth⟩ := invSqrt2_blockReflector_props
  have hx_symm : x.IsSymm := Matrix.isSymm_one.smul c
  have hz_symm : z.IsSymm := (Matrix.isSymm_one.smul c).neg
  have hyt : yᵀ = y := (Matrix.isSymm_one.smul c).eq
  have hUQ : U = Matrix.fromBlocks (c • 1) (c • 1) (c • 1) (-(c • 1)) := by
    change Matrix.fromBlocks x y yᵀ z = _; rw [hyt]
  have hM_symm : M.IsSymm :=
    IsSymm.fromBlocks (Matrix.isSymm_one.smul 2) rfl (Matrix.isSymm_one.smul 2)
  have hM_posDef : M.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨by rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial], fun v hv ↦ ?_⟩
    have hv_ne : v (Sum.inl 0) ≠ 0 ∨ v (Sum.inr 0) ≠ 0 := by
      by_contra hall; push Not at hall; apply hv; ext (i | j)
      · fin_cases i; exact hall.1
      · fin_cases j; exact hall.2
    rw [show star v ⬝ᵥ (M *ᵥ v) =
        v (Sum.inl 0) ^ 2 + v (Sum.inr 0) ^ 2 + (v (Sum.inl 0) + v (Sum.inr 0)) ^ 2 by
      simp only [M, A, B, C, dotProduct, mulVec, Fintype.sum_sum_type, Fin.sum_univ_one,
        Fin.isValue, star_trivial, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.smul_apply,
        Matrix.one_apply_eq, Matrix.transpose_one, smul_eq_mul]; ring]
    rcases hv_ne with h1 | h2
    · have hp := sq_pos_of_ne_zero h1; positivity
    · have hp := sq_pos_of_ne_zero h2; positivity
  refine ⟨hx_symm, hz_symm, hUQ ▸ hQ_symm, hUQ ▸ hQ_sq, hUQ ▸ hQ_orth, hM_posDef, fun heq ↦ ?_⟩
  have h22 : (U * M * Uᵀ).toBlocks₂₂ = yᵀ * A * y + z * Bᵀ * y + yᵀ * B * z + z * C * z := by
    dsimp [U, M]; rw [symmBlockReflector_conj_fromBlocks y hx_symm hz_symm A B C]; rfl
  rw [h22] at heq
  have hyBz0 : yᵀ * B * z = 0 := by
    have hsub := congrArg (fun X ↦ X - (yᵀ * A * y + z * Bᵀ * y + z * C * z)) heq
    have hlhs : yᵀ * A * y + z * Bᵀ * y + yᵀ * B * z + z * C * z -
        (yᵀ * A * y + z * Bᵀ * y + z * C * z) = yᵀ * B * z := by abel
    exact hlhs ▸ (sub_self (yᵀ * A * y + z * Bᵀ * y + z * C * z)) ▸ hsub
  have hentry := congrFun (congrFun hyBz0 0) 0
  rw [show (yᵀ * B * z) 0 0 = -(c * c) by simp [y, z, B, hyt], Matrix.zero_apply] at hentry
  linarith [hc_sq, hentry]

end BlockCongruence

end Papers.arxiv_0804_4305
