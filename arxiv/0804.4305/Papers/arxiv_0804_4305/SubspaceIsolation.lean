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

public import PaperLib.Analysis.Matrix.CompactSVD
public import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Subspace Isolation and Off-Diagonal SVD Block Form

Formalization of the subspace-isolation unitary `S` and `4 × 4` block congruence from Section 6
(`Blocks and the trace trick`) of Alvaro Francisco Huertas-Rosero, *An Algorithm for Singular
Value Decomposition of Matrices in Blocks* (`arXiv:0804.4305v2`, lines 292–322, Eqs. 27–30 of
`SVD_block_algorithm.tex`).

## Main declarations

* `Papers.«arxiv-0804.4305».fromCols_transpose_mul_self_eq_one_iff`,
  `Papers.«arxiv-0804.4305».fromCols_mul_transpose_self`:
  column-orthonormality characterization and completeness identity for `[L | R]`.
* `Papers.«arxiv-0804.4305».subspaceIsolationMatrix`,
  `Papers.«arxiv-0804.4305».subspaceIsolationMatrix_transpose_mul_self`,
  `Papers.«arxiv-0804.4305».subspaceIsolationMatrix_mul_transpose_self`,
  `Papers.«arxiv-0804.4305».subspaceIsolation_conj_blocks`,
  `Papers.«arxiv-0804.4305».subspaceIsolation_trace_first_two_blocks`:
  subspace-isolation unitary `S`, `4 × 4` block congruence expansion, and recovery of `M₁₁.trace`
  as the trace sum of the first two diagonal subblocks (Eqs. 27–28).
* `Papers.«arxiv-0804.4305».subspaceIsolation_conj_of_offDiag_svd`,
  `Papers.«arxiv-0804.4305».exists_subspaceIsolation_offDiag_svd`:
  sparse `4 × 4` block form via off-diagonal SVD and existence of orthonormal isolation slices
  (Eqs. 29–30).
* `Papers.«arxiv-0804.4305».subspaceIsolation_eq28_and_line308_counterexample`:
  counterexample witnessing the Eq. 28 `(1, 2)` subblock slip and the line 308 trace-index slip.

## Source correspondence

Corresponds to `SVD_block_algorithm.tex` (`arXiv:0804.4305v2`),
Section 6 (lines 292–322, Eqs. 27–30):
* Eq. 27 (lines 293–295): `Papers.«arxiv-0804.4305».subspaceIsolationMatrix`,
  `Papers.«arxiv-0804.4305».subspaceIsolationMatrix_transpose_mul_self`,
  `Papers.«arxiv-0804.4305».subspaceIsolationMatrix_mul_transpose_self`.
* Eq. 28 and line 308 (lines 299–308): `Papers.«arxiv-0804.4305».subspaceIsolation_conj_blocks`,
  `Papers.«arxiv-0804.4305».subspaceIsolation_trace_first_two_blocks`.
* Eqs. 29–30 (lines 311–321):
  `Papers.«arxiv-0804.4305».subspaceIsolation_conj_of_offDiag_svd`,
  `Papers.«arxiv-0804.4305».exists_subspaceIsolation_offDiag_svd`.

## Formalization Notes

* Eq. (28) (line 302) writes `U₁ᵀ * M₁₂ * U₁_bar` in the `(1, 2)` subblock instead of
  `U₁ᵀ * M₁₁ * U₁_bar` (with additional copy-pasted block subscript slips across lines 302–305),
  and line 308 sums the first and third diagonal subblock traces instead of the first two; see
  `Papers.«arxiv-0804.4305».subspaceIsolation_eq28_and_line308_counterexample`.
-/

public section

namespace Papers.arxiv_0804_4305

open Matrix

/-! ### Subspace Isolation Unitary `S` and `4 × 4` Block Congruence -/

section SubspaceIsolation

/-- Column-orthonormality characterization for `Matrix.fromCols L R`. -/
theorem fromCols_transpose_mul_self_eq_one_iff {n a b : ℕ}
    (L : Matrix (Fin n) (Fin a) ℝ) (R : Matrix (Fin n) (Fin b) ℝ) :
    (Matrix.fromCols L R)ᵀ * Matrix.fromCols L R = 1 ↔
      Lᵀ * L = 1 ∧ Rᵀ * R = 1 ∧ Lᵀ * R = 0 := by
  rw [Matrix.transpose_fromCols, Matrix.fromRows_mul_fromCols, ← Matrix.fromBlocks_one,
    Matrix.fromBlocks_inj]
  refine ⟨fun ⟨hLL, hLR, _, hRR⟩ ↦ ⟨hLL, hRR, hLR⟩, fun ⟨hLL, hRR, hLR⟩ ↦ ⟨hLL, hLR, ?_, hRR⟩⟩
  simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero] using
    congrArg Matrix.transpose hLR

/-- Completeness identity `L * Lᵀ + R * Rᵀ = 1` when `a + b = n` and `Matrix.fromCols L R` has
orthonormal columns. -/
theorem fromCols_mul_transpose_self {n a b : ℕ}
    {L : Matrix (Fin n) (Fin a) ℝ} {R : Matrix (Fin n) (Fin b) ℝ}
    (hab : a + b = n) (horth : (Matrix.fromCols L R)ᵀ * Matrix.fromCols L R = 1) :
    L * Lᵀ + R * Rᵀ = 1 := by
  let e : Fin n ≃ Fin a ⊕ Fin b := (finSumFinEquiv.trans (finCongr hab)).symm
  rw [Matrix.transpose_fromCols] at horth
  have hcomm := (Matrix.fromCols_mul_fromRows_eq_one_comm e L R Lᵀ Rᵀ).mpr horth
  rwa [Matrix.fromCols_mul_fromRows] at hcomm

/-- Subspace-isolation block matrix `S = [[U₁, U₁_bar, 0, 0], [0, 0, U₂, U₂_bar]]`. -/
def subspaceIsolationMatrix {n₁ n₂ r r₁ r₂ : ℕ}
    (U₁ : Matrix (Fin n₁) (Fin r) ℝ) (U₁_bar : Matrix (Fin n₁) (Fin r₁) ℝ)
    (U₂ : Matrix (Fin n₂) (Fin r) ℝ) (U₂_bar : Matrix (Fin n₂) (Fin r₂) ℝ) :
    Matrix (Fin n₁ ⊕ Fin n₂) ((Fin r ⊕ Fin r₁) ⊕ (Fin r ⊕ Fin r₂)) ℝ :=
  Matrix.fromBlocks (Matrix.fromCols U₁ U₁_bar) 0 0 (Matrix.fromCols U₂ U₂_bar)

/-- Definitional expansion of `Papers.«arxiv-0804.4305».subspaceIsolationMatrix`. -/
theorem subspaceIsolationMatrix_def {n₁ n₂ r r₁ r₂ : ℕ}
    (U₁ : Matrix (Fin n₁) (Fin r) ℝ) (U₁_bar : Matrix (Fin n₁) (Fin r₁) ℝ)
    (U₂ : Matrix (Fin n₂) (Fin r) ℝ) (U₂_bar : Matrix (Fin n₂) (Fin r₂) ℝ) :
    subspaceIsolationMatrix U₁ U₁_bar U₂ U₂_bar =
      Matrix.fromBlocks (Matrix.fromCols U₁ U₁_bar) 0 0 (Matrix.fromCols U₂ U₂_bar) := by rfl

@[simp, grind =] theorem toBlocks₁₁_subspaceIsolationMatrix {n₁ n₂ r r₁ r₂ : ℕ}
    (U₁ : Matrix (Fin n₁) (Fin r) ℝ) (U₁_bar : Matrix (Fin n₁) (Fin r₁) ℝ)
    (U₂ : Matrix (Fin n₂) (Fin r) ℝ) (U₂_bar : Matrix (Fin n₂) (Fin r₂) ℝ) :
    (subspaceIsolationMatrix U₁ U₁_bar U₂ U₂_bar).toBlocks₁₁ =
      Matrix.fromCols U₁ U₁_bar := by rfl
@[simp, grind =] theorem toBlocks₁₂_subspaceIsolationMatrix {n₁ n₂ r r₁ r₂ : ℕ}
    (U₁ : Matrix (Fin n₁) (Fin r) ℝ) (U₁_bar : Matrix (Fin n₁) (Fin r₁) ℝ)
    (U₂ : Matrix (Fin n₂) (Fin r) ℝ) (U₂_bar : Matrix (Fin n₂) (Fin r₂) ℝ) :
    (subspaceIsolationMatrix U₁ U₁_bar U₂ U₂_bar).toBlocks₁₂ = 0 := by rfl
@[simp, grind =] theorem toBlocks₂₁_subspaceIsolationMatrix {n₁ n₂ r r₁ r₂ : ℕ}
    (U₁ : Matrix (Fin n₁) (Fin r) ℝ) (U₁_bar : Matrix (Fin n₁) (Fin r₁) ℝ)
    (U₂ : Matrix (Fin n₂) (Fin r) ℝ) (U₂_bar : Matrix (Fin n₂) (Fin r₂) ℝ) :
    (subspaceIsolationMatrix U₁ U₁_bar U₂ U₂_bar).toBlocks₂₁ = 0 := by rfl
@[simp, grind =] theorem toBlocks₂₂_subspaceIsolationMatrix {n₁ n₂ r r₁ r₂ : ℕ}
    (U₁ : Matrix (Fin n₁) (Fin r) ℝ) (U₁_bar : Matrix (Fin n₁) (Fin r₁) ℝ)
    (U₂ : Matrix (Fin n₂) (Fin r) ℝ) (U₂_bar : Matrix (Fin n₂) (Fin r₂) ℝ) :
    (subspaceIsolationMatrix U₁ U₁_bar U₂ U₂_bar).toBlocks₂₂ =
      Matrix.fromCols U₂ U₂_bar := by rfl

/-- `Sᵀ * S = 1` when `[U₁ | U₁_bar]` and `[U₂ | U₂_bar]` have orthonormal columns. -/
theorem subspaceIsolationMatrix_transpose_mul_self {n₁ n₂ r r₁ r₂ : ℕ}
    {U₁ : Matrix (Fin n₁) (Fin r) ℝ} {U₁_bar : Matrix (Fin n₁) (Fin r₁) ℝ}
    {U₂ : Matrix (Fin n₂) (Fin r) ℝ} {U₂_bar : Matrix (Fin n₂) (Fin r₂) ℝ}
    (h₁ : (Matrix.fromCols U₁ U₁_bar)ᵀ * Matrix.fromCols U₁ U₁_bar = 1)
    (h₂ : (Matrix.fromCols U₂ U₂_bar)ᵀ * Matrix.fromCols U₂ U₂_bar = 1) :
    (subspaceIsolationMatrix U₁ U₁_bar U₂ U₂_bar)ᵀ *
      subspaceIsolationMatrix U₁ U₁_bar U₂ U₂_bar = 1 := by
  rw [subspaceIsolationMatrix_def, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
    ← Matrix.fromBlocks_one]; simp [h₁, h₂]

/-- `S * Sᵀ = 1` when `[U₁ | U₁_bar]` and `[U₂ | U₂_bar]` are square orthonormal-column frames
(`r + r₁ = n₁` and `r + r₂ = n₂`). -/
theorem subspaceIsolationMatrix_mul_transpose_self {n₁ n₂ r r₁ r₂ : ℕ}
    {U₁ : Matrix (Fin n₁) (Fin r) ℝ} {U₁_bar : Matrix (Fin n₁) (Fin r₁) ℝ}
    {U₂ : Matrix (Fin n₂) (Fin r) ℝ} {U₂_bar : Matrix (Fin n₂) (Fin r₂) ℝ}
    (hr₁ : r + r₁ = n₁) (hr₂ : r + r₂ = n₂)
    (h₁ : (Matrix.fromCols U₁ U₁_bar)ᵀ * Matrix.fromCols U₁ U₁_bar = 1)
    (h₂ : (Matrix.fromCols U₂ U₂_bar)ᵀ * Matrix.fromCols U₂ U₂_bar = 1) :
    subspaceIsolationMatrix U₁ U₁_bar U₂ U₂_bar *
      (subspaceIsolationMatrix U₁ U₁_bar U₂ U₂_bar)ᵀ = 1 := by
  rw [subspaceIsolationMatrix_def, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
    ← Matrix.fromBlocks_one]
  simp [Matrix.transpose_fromCols, Matrix.fromCols_mul_fromRows,
    fromCols_mul_transpose_self hr₁ h₁, fromCols_mul_transpose_self hr₂ h₂]

private lemma fromCols_conj_eq {n m a b c d : ℕ}
    (L : Matrix (Fin n) (Fin a) ℝ) (R : Matrix (Fin n) (Fin b) ℝ) (M : Matrix (Fin n) (Fin m) ℝ)
    (L' : Matrix (Fin m) (Fin c) ℝ) (R' : Matrix (Fin m) (Fin d) ℝ) :
    (Matrix.fromCols L R)ᵀ * M * Matrix.fromCols L' R' =
      Matrix.fromBlocks (Lᵀ * M * L') (Lᵀ * M * R') (Rᵀ * M * L') (Rᵀ * M * R') := by
  rw [Matrix.transpose_fromCols, Matrix.fromRows_mul, Matrix.fromRows_mul_fromCols]

/-- Exact `4 × 4` block expansion of `Sᵀ * fromBlocks M₁₁ M₁₂ M₂₁ M₂₂ * S`. -/
theorem subspaceIsolation_conj_blocks {n₁ n₂ r r₁ r₂ : ℕ}
    (U₁ : Matrix (Fin n₁) (Fin r) ℝ) (U₁_bar : Matrix (Fin n₁) (Fin r₁) ℝ)
    (U₂ : Matrix (Fin n₂) (Fin r) ℝ) (U₂_bar : Matrix (Fin n₂) (Fin r₂) ℝ)
    (M₁₁ : Matrix (Fin n₁) (Fin n₁) ℝ) (M₁₂ : Matrix (Fin n₁) (Fin n₂) ℝ)
    (M₂₁ : Matrix (Fin n₂) (Fin n₁) ℝ) (M₂₂ : Matrix (Fin n₂) (Fin n₂) ℝ) :
    let S := subspaceIsolationMatrix U₁ U₁_bar U₂ U₂_bar
    Sᵀ * Matrix.fromBlocks M₁₁ M₁₂ M₂₁ M₂₂ * S =
      Matrix.fromBlocks
        (Matrix.fromBlocks (U₁ᵀ * M₁₁ * U₁) (U₁ᵀ * M₁₁ * U₁_bar)
          (U₁_barᵀ * M₁₁ * U₁) (U₁_barᵀ * M₁₁ * U₁_bar))
        (Matrix.fromBlocks (U₁ᵀ * M₁₂ * U₂) (U₁ᵀ * M₁₂ * U₂_bar)
          (U₁_barᵀ * M₁₂ * U₂) (U₁_barᵀ * M₁₂ * U₂_bar))
        (Matrix.fromBlocks (U₂ᵀ * M₂₁ * U₁) (U₂ᵀ * M₂₁ * U₁_bar)
          (U₂_barᵀ * M₂₁ * U₁) (U₂_barᵀ * M₂₁ * U₁_bar))
        (Matrix.fromBlocks (U₂ᵀ * M₂₂ * U₂) (U₂ᵀ * M₂₂ * U₂_bar)
          (U₂_barᵀ * M₂₂ * U₂) (U₂_barᵀ * M₂₂ * U₂_bar)) := by
  intro S; dsimp [S]
  rw [subspaceIsolationMatrix_def, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_multiply]
  simp only [Matrix.transpose_zero, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add,
    fromCols_conj_eq]

/-- Recovery of `M₁₁.trace` as the sum of the traces of the first two diagonal subblocks
`(U₁ᵀ * M₁₁ * U₁).trace + (U₁_barᵀ * M₁₁ * U₁_bar).trace` when `r + r₁ = n₁` and
`[U₁ | U₁_bar]` has orthonormal columns. -/
theorem subspaceIsolation_trace_first_two_blocks {n₁ r r₁ : ℕ}
    {U₁ : Matrix (Fin n₁) (Fin r) ℝ} {U₁_bar : Matrix (Fin n₁) (Fin r₁) ℝ}
    (hr₁ : r + r₁ = n₁) (hU₁ : U₁ᵀ * U₁ = 1) (hU₁_bar : U₁_barᵀ * U₁_bar = 1)
    (horth : U₁ᵀ * U₁_bar = 0) (M₁₁ : Matrix (Fin n₁) (Fin n₁) ℝ) :
    (U₁ᵀ * M₁₁ * U₁).trace + (U₁_barᵀ * M₁₁ * U₁_bar).trace = M₁₁.trace := by
  have hcomp := fromCols_mul_transpose_self hr₁
    ((fromCols_transpose_mul_self_eq_one_iff U₁ U₁_bar).mpr ⟨hU₁, hU₁_bar, horth⟩)
  rw [Matrix.mul_assoc U₁ᵀ, Matrix.trace_mul_comm U₁ᵀ, Matrix.mul_assoc U₁_barᵀ,
    Matrix.trace_mul_comm U₁_barᵀ, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.trace_add,
    ← Matrix.mul_add, hcomp, Matrix.mul_one]

/-- Counterexample on a `4 × 4` Gram matrix `M = Aᵀ * A` (`n₁ = n₂ = 2`, `r = r₁ = r₂ = 1`)
showing both that the `(1, 2)` subblock of `Sᵀ * M * S` (`U₁ᵀ * M₁₁ * U₁_bar`) differs from
`U₁ᵀ * M₁₂ * U₁_bar`, and that the sum of the first and third diagonal subblock traces
`(U₁ᵀ * M₁₁ * U₁).trace + (U₂ᵀ * M₂₂ * U₂).trace` differs from `M₁₁.trace`. -/
theorem subspaceIsolation_eq28_and_line308_counterexample :
    let U₁ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]
    let U₁_bar : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![0], ![1]]
    let U₂ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]
    let U₂_bar : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![0], ![1]]
    let L₁ : Matrix (Fin 4) (Fin 2) ℝ := Matrix.of ![![1, 0], ![1, 1], ![0, 0], ![0, 0]]
    let L₂ : Matrix (Fin 4) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 0], ![2, 0], ![0, 1]]
    let A : Matrix (Fin 4) (Fin 2 ⊕ Fin 2) ℝ := Matrix.fromCols L₁ L₂; let M := Aᵀ * A
    let S := subspaceIsolationMatrix U₁ U₁_bar U₂ U₂_bar
    (Matrix.fromCols U₁ U₁_bar)ᵀ * Matrix.fromCols U₁ U₁_bar = 1 ∧
      (Matrix.fromCols U₂ U₂_bar)ᵀ * Matrix.fromCols U₂ U₂_bar = 1 ∧
      U₁ᵀ * M.toBlocks₁₂ * U₂ = Matrix.diagonal ![(1 : ℝ)] ∧
      M.toBlocks₁₂ = U₁ * Matrix.diagonal ![(1 : ℝ)] * U₂ᵀ ∧
      (Sᵀ * M * S).toBlocks₁₁.toBlocks₁₂ ≠ U₁ᵀ * M.toBlocks₁₂ * U₁_bar ∧
      (U₁ᵀ * M.toBlocks₁₁ * U₁).trace + (U₂ᵀ * M.toBlocks₂₂ * U₂).trace ≠ M.toBlocks₁₁.trace := by
  intro U₁ U₁_bar U₂ U₂_bar L₁ L₂ A M S
  have hU₁_orth : (Matrix.fromCols U₁ U₁_bar)ᵀ * Matrix.fromCols U₁ U₁_bar = 1 := by
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      simp [U₁, U₁_bar, Matrix.mul_apply, Fin.sum_univ_two]
  have hM_blocks : M = Matrix.fromBlocks (L₁ᵀ * L₁) (L₁ᵀ * L₂) (L₂ᵀ * L₁) (L₂ᵀ * L₂) := by
    dsimp [M, A]; rw [Matrix.transpose_fromCols, Matrix.fromRows_mul_fromCols]
  have hM11 : M.toBlocks₁₁ = Matrix.of ![![2, 1], ![1, 1]] := by
    rw [hM_blocks]; change L₁ᵀ * L₁ = _
    ext i j; fin_cases i <;> fin_cases j <;>
      (rw [Matrix.mul_apply, Fin.sum_univ_four]; simp only [L₁, Fin.zero_eta, Fin.mk_one,
        Fin.isValue, Matrix.transpose_apply, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]; norm_num)
  have hM12 : M.toBlocks₁₂ = Matrix.of ![![1, 0], ![0, 0]] := by
    rw [hM_blocks]
    ext i j; fin_cases i <;> fin_cases j <;> simp [L₁, L₂, Matrix.mul_apply, Fin.sum_univ_four]
  have hM22 : M.toBlocks₂₂ = Matrix.of ![![5, 0], ![0, 1]] := by
    rw [hM_blocks]; change L₂ᵀ * L₂ = _
    ext i j; fin_cases i <;> fin_cases j <;>
      (rw [Matrix.mul_apply, Fin.sum_univ_four]; simp only [L₂, Fin.zero_eta, Fin.mk_one,
        Fin.isValue, Matrix.transpose_apply, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]; norm_num)
  have hsvd1 : U₁ᵀ * M.toBlocks₁₂ * U₂ = Matrix.diagonal ![(1 : ℝ)] := by
    rw [hM12]; ext i j; fin_cases i; fin_cases j
    simp [U₁, U₂, Matrix.mul_apply, Fin.sum_univ_two]
  have hsvd2 : M.toBlocks₁₂ = U₁ * Matrix.diagonal ![(1 : ℝ)] * U₂ᵀ := by
    rw [hM12]; ext i j; fin_cases i <;> fin_cases j <;>
      (rw [Matrix.mul_apply, Fin.sum_univ_one]; simp [U₁, U₂, Matrix.mul_diagonal])
  have hconj : (Sᵀ * M * S).toBlocks₁₁.toBlocks₁₂ = U₁ᵀ * M.toBlocks₁₁ * U₁_bar := by
    conv_lhs => rw [(Matrix.fromBlocks_toBlocks M).symm]
    dsimp [S]; rw [subspaceIsolation_conj_blocks]; rfl
  refine ⟨hU₁_orth, hU₁_orth, hsvd1, hsvd2, fun hbad29 ↦ ?_, fun hbad308 ↦ ?_⟩
  · rw [hconj, hM11, hM12] at hbad29
    have hentry := congrFun (congrFun hbad29 0) 0
    simp [U₁, U₁_bar, Matrix.mul_apply, Fin.sum_univ_two] at hentry
  · rw [hM11, hM22] at hbad308
    simp only [U₁, U₂, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_one, Fin.sum_univ_two, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one] at hbad308; norm_num at hbad308

private lemma offDiag_svd_blocks {n₁ n₂ r r₁ r₂ : ℕ}
    {U₁ : Matrix (Fin n₁) (Fin r) ℝ} {U₁_bar : Matrix (Fin n₁) (Fin r₁) ℝ}
    {U₂ : Matrix (Fin n₂) (Fin r) ℝ} {U₂_bar : Matrix (Fin n₂) (Fin r₂) ℝ}
    (D : Matrix (Fin r) (Fin r) ℝ)
    (h₁ : (Matrix.fromCols U₁ U₁_bar)ᵀ * Matrix.fromCols U₁ U₁_bar = 1)
    (h₂ : (Matrix.fromCols U₂ U₂_bar)ᵀ * Matrix.fromCols U₂ U₂_bar = 1) :
    (Matrix.fromCols U₁ U₁_bar)ᵀ * (U₁ * D * U₂ᵀ) * Matrix.fromCols U₂ U₂_bar =
      Matrix.fromBlocks D 0 0 0 := by
  obtain ⟨hU₁, -, hU₁_orth⟩ := (fromCols_transpose_mul_self_eq_one_iff U₁ U₁_bar).mp h₁
  obtain ⟨hU₂, -, hU₂_orth⟩ := (fromCols_transpose_mul_self_eq_one_iff U₂ U₂_bar).mp h₂
  have hbar : U₁_barᵀ * U₁ = 0 := by
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero] using
      congrArg Matrix.transpose hU₁_orth
  rw [fromCols_conj_eq]
  refine Matrix.fromBlocks_inj.mpr ⟨?_, ?_, ?_, ?_⟩
  · calc U₁ᵀ * (U₁ * D * U₂ᵀ) * U₂ = (U₁ᵀ * U₁) * D * (U₂ᵀ * U₂) := by
          simp only [Matrix.mul_assoc]
      _ = D := by rw [hU₁, hU₂, Matrix.one_mul, Matrix.mul_one]
  · calc U₁ᵀ * (U₁ * D * U₂ᵀ) * U₂_bar = (U₁ᵀ * U₁) * D * (U₂ᵀ * U₂_bar) := by
          simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hU₂_orth, Matrix.mul_zero]
  · calc U₁_barᵀ * (U₁ * D * U₂ᵀ) * U₂ = (U₁_barᵀ * U₁) * D * (U₂ᵀ * U₂) := by
          simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hbar, Matrix.zero_mul, Matrix.zero_mul]
  · calc U₁_barᵀ * (U₁ * D * U₂ᵀ) * U₂_bar = (U₁_barᵀ * U₁) * D * (U₂ᵀ * U₂_bar) := by
          simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hbar, Matrix.zero_mul, Matrix.zero_mul]

/-- Sparse `4 × 4` block form of `Sᵀ * fromBlocks M₁₁ M₁₂ M₁₂ᵀ M₂₂ * S` when
`M₁₂ = U₁ * D_N * U₂ᵀ` with orthonormal `[U₁ | U₁_bar]` and `[U₂ | U₂_bar]`. -/
theorem subspaceIsolation_conj_of_offDiag_svd {n₁ n₂ r r₁ r₂ : ℕ}
    {U₁ : Matrix (Fin n₁) (Fin r) ℝ} {U₁_bar : Matrix (Fin n₁) (Fin r₁) ℝ}
    {U₂ : Matrix (Fin n₂) (Fin r) ℝ} {U₂_bar : Matrix (Fin n₂) (Fin r₂) ℝ}
    {d_N : Fin r → ℝ}
    (h₁ : (Matrix.fromCols U₁ U₁_bar)ᵀ * Matrix.fromCols U₁ U₁_bar = 1)
    (h₂ : (Matrix.fromCols U₂ U₂_bar)ᵀ * Matrix.fromCols U₂ U₂_bar = 1)
    (M₁₁ : Matrix (Fin n₁) (Fin n₁) ℝ) {M₁₂ : Matrix (Fin n₁) (Fin n₂) ℝ}
    (M₂₂ : Matrix (Fin n₂) (Fin n₂) ℝ)
    (hM₁₂ : M₁₂ = U₁ * Matrix.diagonal d_N * U₂ᵀ) :
    let S := subspaceIsolationMatrix U₁ U₁_bar U₂ U₂_bar
    U₁ᵀ * M₁₂ * U₂ = Matrix.diagonal d_N ∧
      Sᵀ * Matrix.fromBlocks M₁₁ M₁₂ M₁₂ᵀ M₂₂ * S =
        Matrix.fromBlocks
          (Matrix.fromBlocks (U₁ᵀ * M₁₁ * U₁) (U₁ᵀ * M₁₁ * U₁_bar)
            (U₁_barᵀ * M₁₁ * U₁) (U₁_barᵀ * M₁₁ * U₁_bar))
          (Matrix.fromBlocks (Matrix.diagonal d_N) 0 0 0)
          (Matrix.fromBlocks (Matrix.diagonal d_N) 0 0 0)
          (Matrix.fromBlocks (U₂ᵀ * M₂₂ * U₂) (U₂ᵀ * M₂₂ * U₂_bar)
            (U₂_barᵀ * M₂₂ * U₂) (U₂_barᵀ * M₂₂ * U₂_bar)) := by
  intro S
  have h12 := offDiag_svd_blocks (Matrix.diagonal d_N) h₁ h₂
  have hM₂₁ : M₁₂ᵀ = U₂ * Matrix.diagonal d_N * U₁ᵀ := by
    rw [hM₁₂, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.diagonal_transpose, Matrix.mul_assoc]
  have h21 := offDiag_svd_blocks (Matrix.diagonal d_N) h₂ h₁
  rw [fromCols_conj_eq] at h12 h21; rw [← hM₁₂] at h12; rw [← hM₂₁] at h21
  obtain ⟨h12_11, h12_12, h12_21, h12_22⟩ := Matrix.fromBlocks_inj.mp h12
  obtain ⟨h21_11, h21_12, h21_21, h21_22⟩ := Matrix.fromBlocks_inj.mp h21
  refine ⟨h12_11, ?_⟩; dsimp [S]
  rw [subspaceIsolation_conj_blocks, h12_11, h12_12, h12_21, h12_22,
    h21_11, h21_12, h21_21, h21_22]

private lemma fromCols_split_orthogonal {n r r' : ℕ} (hr : r + r' = n)
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    let e : Fin r ⊕ Fin r' ≃ Fin n := finSumFinEquiv.trans (finCongr hr)
    (∀ j : Fin r, (e (Sum.inl j) : ℕ) = j) ∧
      (Matrix.fromCols (Q.submatrix id (e ∘ Sum.inl)) (Q.submatrix id (e ∘ Sum.inr)))ᵀ *
        Matrix.fromCols (Q.submatrix id (e ∘ Sum.inl)) (Q.submatrix id (e ∘ Sum.inr)) = 1 := by
  intro e
  have hpair_eq : Matrix.fromCols (Q.submatrix id (e ∘ Sum.inl)) (Q.submatrix id (e ∘ Sum.inr)) =
      Q.submatrix id e := by ext i (j | j) <;> rfl
  have hQtQ : Qᵀ * Q = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hQ
  refine ⟨fun j ↦ by simp [e], ?_⟩
  rw [hpair_eq]; ext a b
  simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
    Matrix.one_apply, e.injective.eq_iff] using congrFun (congrFun hQtQ (e a)) (e b)

/-- Existence of subspace-isolation orthogonal slices and ordered singular values for any
off-diagonal block `M₁₂ : Matrix (Fin n₁) (Fin n₂) ℝ` with `r = min n₁ n₂`, `r₁ = n₁ - r`,
`r₂ = n₂ - r`. -/
theorem exists_subspaceIsolation_offDiag_svd {n₁ n₂ : ℕ} (M₁₂ : Matrix (Fin n₁) (Fin n₂) ℝ) :
    let r := min n₁ n₂; let r₁ := n₁ - r; let r₂ := n₂ - r
    ∃ (U₁ : Matrix (Fin n₁) (Fin r) ℝ) (U₁_bar : Matrix (Fin n₁) (Fin r₁) ℝ)
      (U₂ : Matrix (Fin n₂) (Fin r) ℝ) (U₂_bar : Matrix (Fin n₂) (Fin r₂) ℝ) (d_N : Fin r → ℝ),
      r + r₁ = n₁ ∧ r + r₂ = n₂ ∧
        (Matrix.fromCols U₁ U₁_bar)ᵀ * Matrix.fromCols U₁ U₁_bar = 1 ∧
        (Matrix.fromCols U₂ U₂_bar)ᵀ * Matrix.fromCols U₂ U₂_bar = 1 ∧
        (∀ i, 0 ≤ d_N i) ∧ Antitone d_N ∧ M₁₂ = U₁ * Matrix.diagonal d_N * U₂ᵀ := by
  intro r r₁ r₂
  have hr₁ : r + r₁ = n₁ := Nat.add_sub_of_le (min_le_left n₁ n₂)
  have hr₂ : r + r₂ = n₂ := Nat.add_sub_of_le (min_le_right n₁ n₂)
  obtain ⟨D, hD⟩ := exists_fullSVD M₁₂
  obtain ⟨hDU, hDV, hs_nn, hs_anti, hM_eval⟩ := (FullSVD.isFullSVD_iff D M₁₂).mp hD
  let e₁ : Fin r ⊕ Fin r₁ ≃ Fin n₁ := finSumFinEquiv.trans (finCongr hr₁)
  let e₂ : Fin r ⊕ Fin r₂ ≃ Fin n₂ := finSumFinEquiv.trans (finCongr hr₂)
  obtain ⟨he₁_val, hU₁_orth⟩ := fromCols_split_orthogonal hr₁ hDU
  obtain ⟨he₂_val, hU₂_orth⟩ := fromCols_split_orthogonal hr₂ hDV
  have hU₁_thin : D.U.submatrix id (e₁ ∘ Sum.inl) = D.toThin.U := by
    ext i j; exact congrArg (D.U i) (Fin.ext (he₁_val j))
  have hU₂_thin : D.V.submatrix id (e₂ ∘ Sum.inl) = D.toThin.V := by
    ext i j; exact congrArg (D.V i) (Fin.ext (he₂_val j))
  refine ⟨_, _, _, _, D.s, hr₁, hr₂, hU₁_orth, hU₂_orth, hs_nn, hs_anti, ?_⟩
  rw [hM_eval, ← D.toThin_eval, CompactSVD.eval_def, D.toThin_s, ← hU₁_thin, ← hU₂_thin]

end SubspaceIsolation

end Papers.arxiv_0804_4305
