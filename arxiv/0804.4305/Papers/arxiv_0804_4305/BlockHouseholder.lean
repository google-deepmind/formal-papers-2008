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
public import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Generalized Block Householder Matrices and Subspace Reflection Factorization

Formalization of Section 5 (lines 186–207, Eqs. 16–17, together with
the left block-action equations from lines 208–235, Eqs. 18–20) of Alvaro Francisco
Huertas-Rosero, *An Algorithm for Singular Value Decomposition of Matrices in Blocks*
(`arXiv:0804.4305v2`, `SVD_block_algorithm.tex`): generalized block Householder matrices,
finite-dimensional reindexing `Papers.«arxiv-0804.4305».blockHouseholderFin`, the Eq. (16)
missing-minus counterexample, the subspace reflection factorization Eq. (17), and the left
block-action formulas on `2 × 2` partitioned matrices.

## Main declarations

- **Generalized block Householder matrix**:
  `Papers.«arxiv-0804.4305».blockHouseholder`,
  `Papers.«arxiv-0804.4305».blockHouseholder_def`,
  `Papers.«arxiv-0804.4305».toBlocks₁₁_blockHouseholder`,
  `Papers.«arxiv-0804.4305».toBlocks₁₂_blockHouseholder`,
  `Papers.«arxiv-0804.4305».toBlocks₂₁_blockHouseholder`,
  `Papers.«arxiv-0804.4305».toBlocks₂₂_blockHouseholder`,
  `Papers.«arxiv-0804.4305».isSymm_blockHouseholder`,
  `Papers.«arxiv-0804.4305».blockHouseholder_mul_self`,
  `Papers.«arxiv-0804.4305».blockHouseholder_mem_orthogonalGroup`,
  `Papers.«arxiv-0804.4305».isSymm_blockHouseholder_diagonal`,
  `Papers.«arxiv-0804.4305».blockHouseholder_diagonal_mul_self`,
  `Papers.«arxiv-0804.4305».blockHouseholder_diagonal_mem_orthogonalGroup`,
  `Papers.«arxiv-0804.4305».blockHouseholderFin`,
  `Papers.«arxiv-0804.4305».blockHouseholderFin_def`,
  `Papers.«arxiv-0804.4305».blockHouseholderFin_apply`,
  `Papers.«arxiv-0804.4305».isSymm_blockHouseholderFin`,
  `Papers.«arxiv-0804.4305».blockHouseholderFin_mul_self`,
  `Papers.«arxiv-0804.4305».blockHouseholderFin_mem_orthogonalGroup`,
  `Papers.«arxiv-0804.4305».blockHouseholder_eq16_missing_minus_counterexample`.
- **Subspace reflection factorization**:
  `Papers.«arxiv-0804.4305».blockHouseholderSubspaceCols`,
  `Papers.«arxiv-0804.4305».blockHouseholderSubspaceCols_def`,
  `Papers.«arxiv-0804.4305».blockHouseholderSubspaceCols_apply_inl`,
  `Papers.«arxiv-0804.4305».blockHouseholderSubspaceCols_apply_inr`,
  `Papers.«arxiv-0804.4305».blockHouseholderSubspaceCols_transpose_mul_self`,
  `Papers.«arxiv-0804.4305».blockHouseholder_diagonal_eq_one_sub_two_smul`,
  `Papers.«arxiv-0804.4305».blockHouseholder_mulVec_subspaceCols`,
  `Papers.«arxiv-0804.4305».blockHouseholder_mulVec_orthogonal_subspaceCols`.
- **Left block action on partitioned matrices**:
  `Papers.«arxiv-0804.4305».blockHouseholder_mul_fromBlocks_toBlocks₂₁`,
  `Papers.«arxiv-0804.4305».blockHouseholder_mul_fromBlocks_toBlocks₁₁`.

## Source correspondence

Corresponds to `SVD_block_algorithm.tex` (`arXiv:0804.4305v2`):
- Section 5 (lines 186–207, Eqs. 16–17):
  `Papers.«arxiv-0804.4305».blockHouseholder`,
  `Papers.«arxiv-0804.4305».blockHouseholderFin`,
  `Papers.«arxiv-0804.4305».isSymm_blockHouseholder`,
  `Papers.«arxiv-0804.4305».blockHouseholder_mul_self`,
  `Papers.«arxiv-0804.4305».blockHouseholder_mem_orthogonalGroup`,
  `Papers.«arxiv-0804.4305».blockHouseholder_eq16_missing_minus_counterexample`,
  `Papers.«arxiv-0804.4305».blockHouseholderSubspaceCols`,
  `Papers.«arxiv-0804.4305».blockHouseholderSubspaceCols_transpose_mul_self`,
  `Papers.«arxiv-0804.4305».blockHouseholder_diagonal_eq_one_sub_two_smul`,
  `Papers.«arxiv-0804.4305».blockHouseholder_mulVec_subspaceCols`,
  `Papers.«arxiv-0804.4305».blockHouseholder_mulVec_orthogonal_subspaceCols`.
- Section 5 (lines 208–235, Eqs. 18–20, action lemmas):
  `Papers.«arxiv-0804.4305».blockHouseholder_mul_fromBlocks_toBlocks₂₁`,
  `Papers.«arxiv-0804.4305».blockHouseholder_mul_fromBlocks_toBlocks₁₁`.

## Formalization Notes

1. Printed Eq. (16) (line 191) omits the minus sign in the `(2, 2)`
   block, printing `1_{(N-n)\times(N-n)} V(1_{m\times m} + \alpha)V^t` instead of
   `1_{(N-n)\times(N-n)} - V(1_{m\times m} + \alpha)V^t` (see
   `Papers.«arxiv-0804.4305».blockHouseholder_eq16_missing_minus_counterexample`); Eqs. (17) and
   (19) carry the intended minus sign.
-/

public section

namespace Papers.arxiv_0804_4305

open Matrix
open scoped InnerProductSpace

/-! ### 1. Generalized Block Householder Matrix -/

section BlockHouseholder

/-- Generalized block Householder matrix partitioned over `Fin n₁ ⊕ Fin n₂`:
`fromBlocks (1 - U * (1 - α) * Uᵀ) (U * β * Vᵀ) (V * β * Uᵀ) (1 - V * (1 + α) * Vᵀ)`. -/
def blockHouseholder {n₁ n₂ m : ℕ}
    (U : Matrix (Fin n₁) (Fin m) ℝ) (V : Matrix (Fin n₂) (Fin m) ℝ)
    (α β : Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin n₁ ⊕ Fin n₂) (Fin n₁ ⊕ Fin n₂) ℝ :=
  Matrix.fromBlocks (1 - U * (1 - α) * Uᵀ) (U * β * Vᵀ) (V * β * Uᵀ) (1 - V * (1 + α) * Vᵀ)

/-- Definitional expansion of `Papers.«arxiv-0804.4305».blockHouseholder`. -/
theorem blockHouseholder_def {n₁ n₂ m : ℕ}
    (U : Matrix (Fin n₁) (Fin m) ℝ) (V : Matrix (Fin n₂) (Fin m) ℝ)
    (α β : Matrix (Fin m) (Fin m) ℝ) :
    blockHouseholder U V α β =
      Matrix.fromBlocks (1 - U * (1 - α) * Uᵀ) (U * β * Vᵀ)
        (V * β * Uᵀ) (1 - V * (1 + α) * Vᵀ) := by rfl

@[simp, grind =]
theorem toBlocks₁₁_blockHouseholder {n₁ n₂ m : ℕ}
    (U : Matrix (Fin n₁) (Fin m) ℝ) (V : Matrix (Fin n₂) (Fin m) ℝ)
    (α β : Matrix (Fin m) (Fin m) ℝ) :
    (blockHouseholder U V α β).toBlocks₁₁ = 1 - U * (1 - α) * Uᵀ := by rfl

@[simp, grind =]
theorem toBlocks₁₂_blockHouseholder {n₁ n₂ m : ℕ}
    (U : Matrix (Fin n₁) (Fin m) ℝ) (V : Matrix (Fin n₂) (Fin m) ℝ)
    (α β : Matrix (Fin m) (Fin m) ℝ) :
    (blockHouseholder U V α β).toBlocks₁₂ = U * β * Vᵀ := by rfl

@[simp, grind =]
theorem toBlocks₂₁_blockHouseholder {n₁ n₂ m : ℕ}
    (U : Matrix (Fin n₁) (Fin m) ℝ) (V : Matrix (Fin n₂) (Fin m) ℝ)
    (α β : Matrix (Fin m) (Fin m) ℝ) :
    (blockHouseholder U V α β).toBlocks₂₁ = V * β * Uᵀ := by rfl

@[simp, grind =]
theorem toBlocks₂₂_blockHouseholder {n₁ n₂ m : ℕ}
    (U : Matrix (Fin n₁) (Fin m) ℝ) (V : Matrix (Fin n₂) (Fin m) ℝ)
    (α β : Matrix (Fin m) (Fin m) ℝ) :
    (blockHouseholder U V α β).toBlocks₂₂ = 1 - V * (1 + α) * Vᵀ := by rfl

/-- `blockHouseholder U V α β` is symmetric whenever `α` and `β` are symmetric. -/
theorem isSymm_blockHouseholder {n₁ n₂ m : ℕ}
    {U : Matrix (Fin n₁) (Fin m) ℝ} {V : Matrix (Fin n₂) (Fin m) ℝ}
    {α β : Matrix (Fin m) (Fin m) ℝ} (hα : α.IsSymm) (hβ : β.IsSymm) :
    (blockHouseholder U V α β).IsSymm := by
  rw [blockHouseholder_def]
  refine IsSymm.fromBlocks ?_ ?_ ?_
  · rw [IsSymm, Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul,
      Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_sub,
      Matrix.transpose_one, hα.eq, Matrix.mul_assoc]
  · rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hβ.eq,
      Matrix.mul_assoc]
  · rw [IsSymm, Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul,
      Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_add,
      Matrix.transpose_one, hα.eq, Matrix.mul_assoc]

private lemma block_mul_inner_eq {a b c m : ℕ}
    (U : Matrix (Fin a) (Fin m) ℝ) (A : Matrix (Fin m) (Fin m) ℝ)
    (V : Matrix (Fin b) (Fin m) ℝ) (B : Matrix (Fin m) (Fin m) ℝ)
    (W : Matrix (Fin c) (Fin m) ℝ) (hV : Vᵀ * V = 1) :
    (U * A * Vᵀ) * (V * B * Wᵀ) = U * (A * B) * Wᵀ := by
  calc (U * A * Vᵀ) * (V * B * Wᵀ)
      = U * (A * (Vᵀ * V) * B) * Wᵀ := by simp only [Matrix.mul_assoc]
    _ = U * (A * B) * Wᵀ := by rw [hV, Matrix.mul_one]

/-- `blockHouseholder U V α β` is involutory when `U`, `V` have orthonormal columns and `α`, `β`
commute with `α ^ 2 + β ^ 2 = 1`. -/
theorem blockHouseholder_mul_self {n₁ n₂ m : ℕ}
    {U : Matrix (Fin n₁) (Fin m) ℝ} {V : Matrix (Fin n₂) (Fin m) ℝ}
    {α β : Matrix (Fin m) (Fin m) ℝ}
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (hcomm : Commute α β) (hsq : α ^ 2 + β ^ 2 = 1) :
    blockHouseholder U V α β * blockHouseholder U V α β = 1 := by
  let P := U * (1 - α) * Uᵀ
  let Q := V * (1 + α) * Vᵀ
  let R₁₂ := U * β * Vᵀ
  let R₂₁ := V * β * Uᵀ
  rw [blockHouseholder_def, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
  change Matrix.fromBlocks ((1 - P) * (1 - P) + R₁₂ * R₂₁) ((1 - P) * R₁₂ + R₁₂ * (1 - Q))
      (R₂₁ * (1 - P) + (1 - Q) * R₂₁) (R₂₁ * R₁₂ + (1 - Q) * (1 - Q)) =
    Matrix.fromBlocks 1 0 0 1
  refine Matrix.fromBlocks_inj.mpr ⟨?_, ?_, ?_, ?_⟩
  · have hquad1 : -(1 - α) - (1 - α) + (1 - α) * (1 - α) + β * β = 0 := by
      have h1 : (1 - α) * (1 - α) = 1 - α - α + α ^ 2 := by
        rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
          Matrix.one_mul, ← sq]; abel_nf
      rw [h1]
      calc -(1 - α) - (1 - α) + (1 - α - α + α ^ 2) + β * β
          = (α ^ 2 + β ^ 2) - 1 := by rw [← sq]; abel
        _ = 0 := by rw [hsq, sub_self]
    calc (1 - P) * (1 - P) + R₁₂ * R₂₁
        = 1 - P - P + P * P + R₁₂ * R₂₁ := by
          rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
            Matrix.one_mul]; abel
      _ = 1 + U * (-(1 - α) - (1 - α) + (1 - α) * (1 - α) + β * β) * Uᵀ := by
          dsimp [P, R₁₂, R₂₁]
          rw [block_mul_inner_eq U (1 - α) U (1 - α) U hU, block_mul_inner_eq U β V β U hV]
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
            Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_one, Matrix.one_mul]; abel
      _ = 1 := by rw [hquad1, Matrix.mul_zero, Matrix.zero_mul, add_zero]
  · have hlin12 : β - (1 - α) * β + β - β * (1 + α) = 0 := by
      rw [Matrix.sub_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, hcomm.eq]; abel
    calc (1 - P) * R₁₂ + R₁₂ * (1 - Q)
        = R₁₂ - P * R₁₂ + R₁₂ - R₁₂ * Q := by
          rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]; abel
      _ = U * (β - (1 - α) * β + β - β * (1 + α)) * Vᵀ := by
          dsimp [P, Q, R₁₂]
          rw [block_mul_inner_eq U (1 - α) U β V hU, block_mul_inner_eq U β V (1 + α) V hV]
          simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul,
            Matrix.one_mul, Matrix.mul_one]
      _ = 0 := by rw [hlin12, Matrix.mul_zero, Matrix.zero_mul]
  · have hlin21 : β - β * (1 - α) + β - (1 + α) * β = 0 := by
      rw [Matrix.mul_sub, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul, hcomm.eq]; abel
    calc R₂₁ * (1 - P) + (1 - Q) * R₂₁
        = R₂₁ - R₂₁ * P + R₂₁ - Q * R₂₁ := by
          rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul]; abel
      _ = V * (β - β * (1 - α) + β - (1 + α) * β) * Uᵀ := by
          dsimp [P, Q, R₂₁]
          rw [block_mul_inner_eq V β U (1 - α) U hU, block_mul_inner_eq V (1 + α) V β U hV]
          simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul,
            Matrix.mul_one, Matrix.one_mul]
      _ = 0 := by rw [hlin21, Matrix.mul_zero, Matrix.zero_mul]
  · have hquad2 : β * β - (1 + α) - (1 + α) + (1 + α) * (1 + α) = 0 := by
      have h1 : (1 + α) * (1 + α) = 1 + α + α + α ^ 2 := by
        rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
          Matrix.one_mul, ← sq]; abel_nf
      rw [h1]
      calc β * β - (1 + α) - (1 + α) + (1 + α + α + α ^ 2)
          = (α ^ 2 + β ^ 2) - 1 := by rw [← sq]; abel
        _ = 0 := by rw [hsq, sub_self]
    calc R₂₁ * R₁₂ + (1 - Q) * (1 - Q)
        = 1 + (R₂₁ * R₁₂ - Q - Q + Q * Q) := by
          rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
            Matrix.one_mul]; abel
      _ = 1 + V * (β * β - (1 + α) - (1 + α) + (1 + α) * (1 + α)) * Vᵀ := by
          dsimp [Q, R₁₂, R₂₁]
          rw [block_mul_inner_eq V β U β V hU, block_mul_inner_eq V (1 + α) V (1 + α) V hV]
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul]
      _ = 1 := by rw [hquad2, Matrix.mul_zero, Matrix.zero_mul, add_zero]

/-- `blockHouseholder U V α β` belongs to `orthogonalGroup (Fin n₁ ⊕ Fin n₂) ℝ` when `U`, `V`
have orthonormal columns and `α`, `β` are symmetric, commuting, and satisfy
`α ^ 2 + β ^ 2 = 1`. -/
theorem blockHouseholder_mem_orthogonalGroup {n₁ n₂ m : ℕ}
    {U : Matrix (Fin n₁) (Fin m) ℝ} {V : Matrix (Fin n₂) (Fin m) ℝ}
    {α β : Matrix (Fin m) (Fin m) ℝ}
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (hα : α.IsSymm) (hβ : β.IsSymm)
    (hcomm : Commute α β) (hsq : α ^ 2 + β ^ 2 = 1) :
    blockHouseholder U V α β ∈ Matrix.orthogonalGroup (Fin n₁ ⊕ Fin n₂) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff, (isSymm_blockHouseholder hα hβ).eq]
  exact blockHouseholder_mul_self hU hV hcomm hsq

/-- Symmetry of `blockHouseholder` for diagonal parameter matrices `diagonal a`, `diagonal b`. -/
theorem isSymm_blockHouseholder_diagonal {n₁ n₂ m : ℕ}
    (U : Matrix (Fin n₁) (Fin m) ℝ) (V : Matrix (Fin n₂) (Fin m) ℝ) (a b : Fin m → ℝ) :
    (blockHouseholder U V (Matrix.diagonal a) (Matrix.diagonal b)).IsSymm :=
  isSymm_blockHouseholder (Matrix.isSymm_diagonal a) (Matrix.isSymm_diagonal b)

private lemma bh_commute_diagonal {m : ℕ} (a b : Fin m → ℝ) :
    Commute (Matrix.diagonal a) (Matrix.diagonal b) := by
  rw [Commute, SemiconjBy, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1; funext i; exact mul_comm (a i) (b i)

private lemma bh_diagonal_sq_add_sq_eq_one {m : ℕ} {a b : Fin m → ℝ}
    (hsq : ∀ i, a i ^ 2 + b i ^ 2 = 1) :
    Matrix.diagonal a ^ 2 + Matrix.diagonal b ^ 2 = 1 := by
  rw [sq, sq, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal, Matrix.diagonal_add]
  convert Matrix.diagonal_one (n := Fin m) (α := ℝ) using 2
  funext i
  simpa only [sq] using hsq i

/-- Involution of `blockHouseholder` for diagonal parameter matrices satisfying
`∀ i, a i ^ 2 + b i ^ 2 = 1`. -/
theorem blockHouseholder_diagonal_mul_self {n₁ n₂ m : ℕ}
    {U : Matrix (Fin n₁) (Fin m) ℝ} {V : Matrix (Fin n₂) (Fin m) ℝ} {a b : Fin m → ℝ}
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (hsq : ∀ i, a i ^ 2 + b i ^ 2 = 1) :
    blockHouseholder U V (Matrix.diagonal a) (Matrix.diagonal b) *
      blockHouseholder U V (Matrix.diagonal a) (Matrix.diagonal b) = 1 :=
  blockHouseholder_mul_self hU hV (bh_commute_diagonal a b) (bh_diagonal_sq_add_sq_eq_one hsq)

/-- Orthogonal group membership of `blockHouseholder` for diagonal parameter matrices satisfying
`∀ i, a i ^ 2 + b i ^ 2 = 1`. -/
theorem blockHouseholder_diagonal_mem_orthogonalGroup {n₁ n₂ m : ℕ}
    {U : Matrix (Fin n₁) (Fin m) ℝ} {V : Matrix (Fin n₂) (Fin m) ℝ} {a b : Fin m → ℝ}
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (hsq : ∀ i, a i ^ 2 + b i ^ 2 = 1) :
    blockHouseholder U V (Matrix.diagonal a) (Matrix.diagonal b) ∈
      Matrix.orthogonalGroup (Fin n₁ ⊕ Fin n₂) ℝ :=
  blockHouseholder_mem_orthogonalGroup hU hV (Matrix.isSymm_diagonal a) (Matrix.isSymm_diagonal b)
    (bh_commute_diagonal a b) (bh_diagonal_sq_add_sq_eq_one hsq)

/-- Square `N × N` generalized block Householder matrix obtained by reindexing `blockHouseholder`
on `Fin n ⊕ Fin (N - n)` onto `Fin N` via `hn : n ≤ N`. -/
def blockHouseholderFin {N n m : ℕ} (hn : n ≤ N)
    (U : Matrix (Fin n) (Fin m) ℝ) (V : Matrix (Fin (N - n)) (Fin m) ℝ)
    (α β : Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  (blockHouseholder U V α β).submatrix
    (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hn))).symm
    (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hn))).symm

/-- Definitional expansion of `Papers.«arxiv-0804.4305».blockHouseholderFin`. -/
theorem blockHouseholderFin_def {N n m : ℕ} (hn : n ≤ N)
    (U : Matrix (Fin n) (Fin m) ℝ) (V : Matrix (Fin (N - n)) (Fin m) ℝ)
    (α β : Matrix (Fin m) (Fin m) ℝ) :
    blockHouseholderFin hn U V α β =
      (blockHouseholder U V α β).submatrix
        (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hn))).symm
        (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hn))).symm := by rfl

@[simp, grind =]
theorem blockHouseholderFin_apply {N n m : ℕ} (hn : n ≤ N)
    (U : Matrix (Fin n) (Fin m) ℝ) (V : Matrix (Fin (N - n)) (Fin m) ℝ)
    (α β : Matrix (Fin m) (Fin m) ℝ) (i j : Fin N) :
    blockHouseholderFin hn U V α β i j =
      blockHouseholder U V α β
        ((finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hn))).symm i)
        ((finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hn))).symm j) := by rfl

/-- `blockHouseholderFin hn U V α β` is symmetric whenever `α` and `β` are symmetric. -/
theorem isSymm_blockHouseholderFin {N n m : ℕ} (hn : n ≤ N)
    {U : Matrix (Fin n) (Fin m) ℝ} {V : Matrix (Fin (N - n)) (Fin m) ℝ}
    {α β : Matrix (Fin m) (Fin m) ℝ} (hα : α.IsSymm) (hβ : β.IsSymm) :
    (blockHouseholderFin hn U V α β).IsSymm :=
  (isSymm_blockHouseholder hα hβ).submatrix _

/-- `blockHouseholderFin hn U V α β` is involutory under orthonormal-column `U`, `V` and
commuting `α ^ 2 + β ^ 2 = 1`. -/
theorem blockHouseholderFin_mul_self {N n m : ℕ} (hn : n ≤ N)
    {U : Matrix (Fin n) (Fin m) ℝ} {V : Matrix (Fin (N - n)) (Fin m) ℝ}
    {α β : Matrix (Fin m) (Fin m) ℝ}
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (hcomm : Commute α β) (hsq : α ^ 2 + β ^ 2 = 1) :
    blockHouseholderFin hn U V α β * blockHouseholderFin hn U V α β = 1 := by
  let e : Fin n ⊕ Fin (N - n) ≃ Fin N :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hn))
  rw [blockHouseholderFin_def, Matrix.submatrix_mul_equiv _ _ _ e.symm,
    blockHouseholder_mul_self hU hV hcomm hsq, Matrix.submatrix_one_equiv]

/-- `blockHouseholderFin hn U V α β` lies in `orthogonalGroup (Fin N) ℝ` when `U`, `V` have
orthonormal columns and `α`, `β` are symmetric, commuting, and satisfy `α ^ 2 + β ^ 2 = 1`. -/
theorem blockHouseholderFin_mem_orthogonalGroup {N n m : ℕ} (hn : n ≤ N)
    {U : Matrix (Fin n) (Fin m) ℝ} {V : Matrix (Fin (N - n)) (Fin m) ℝ}
    {α β : Matrix (Fin m) (Fin m) ℝ}
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (hα : α.IsSymm) (hβ : β.IsSymm)
    (hcomm : Commute α β) (hsq : α ^ 2 + β ^ 2 = 1) :
    blockHouseholderFin hn U V α β ∈ Matrix.orthogonalGroup (Fin N) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff, (isSymm_blockHouseholderFin hn hα hβ).eq]
  exact blockHouseholderFin_mul_self hn hU hV hcomm hsq

/-- Counterexample showing that omitting the minus sign in the `(2, 2)` block (replacing
`1 - V * (1 + α) * Vᵀ` by `1 * (V * (1 + α) * Vᵀ)`) violates involutivity and orthogonality. -/
theorem blockHouseholder_eq16_missing_minus_counterexample :
    let U : Matrix (Fin 1) (Fin 1) ℝ := 1
    let V : Matrix (Fin 1) (Fin 1) ℝ := 1
    let α : Matrix (Fin 1) (Fin 1) ℝ := 0
    let β : Matrix (Fin 1) (Fin 1) ℝ := 1
    let H_lit : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
      Matrix.fromBlocks (1 - U * (1 - α) * Uᵀ) (U * β * Vᵀ) (V * β * Uᵀ)
        (1 * (V * (1 + α) * Vᵀ))
    Uᵀ * U = 1 ∧ Vᵀ * V = 1 ∧ α.IsSymm ∧ β.IsSymm ∧ Commute α β ∧ α ^ 2 + β ^ 2 = 1 ∧
      H_lit = Matrix.fromBlocks 0 1 1 1 ∧
      H_lit * H_lit = Matrix.fromBlocks 1 1 1 2 ∧
      H_lit * H_lit ≠ 1 ∧
      H_lit ∉ Matrix.orthogonalGroup (Fin 1 ⊕ Fin 1) ℝ := by
  intro U V α β H_lit
  have hH_lit : H_lit = Matrix.fromBlocks 0 1 1 1 := by
    simp [H_lit, U, V, α, β]
  have hsq_eq : H_lit * H_lit = Matrix.fromBlocks 1 1 1 2 := by
    rw [hH_lit, Matrix.fromBlocks_multiply]
    norm_num
  have hsq_ne : H_lit * H_lit ≠ 1 := by
    rw [hsq_eq, ← Matrix.fromBlocks_one]
    intro h
    have h22 := (Matrix.fromBlocks_inj.mp h).2.2.2
    have h00 := congrFun (congrFun h22 0) 0
    simp only [Matrix.ofNat_apply, Matrix.one_apply_eq] at h00
    norm_num at h00
  have hsymm : H_lit.IsSymm := by
    rw [hH_lit]
    exact IsSymm.fromBlocks Matrix.isSymm_zero Matrix.transpose_one Matrix.isSymm_one
  refine ⟨by simp [U], by simp [V], Matrix.isSymm_zero, Matrix.isSymm_one,
    Commute.zero_left _, by simp [α, β], hH_lit, hsq_eq, hsq_ne, fun hmem ↦ ?_⟩
  rw [Matrix.mem_orthogonalGroup_iff, hsymm.eq] at hmem
  exact hsq_ne hmem

end BlockHouseholder

/-! ### 2. Subspace Reflection Factorization -/

section SubspaceReflection

/-- Column block `W` of size `(n₁ + n₂) × m` whose top block is
`U * diagonal (fun i ↦ √((1 - a i) / 2))` and whose bottom block is
`-V * diagonal (fun i ↦ √((1 + a i) / 2))`. -/
noncomputable def blockHouseholderSubspaceCols {n₁ n₂ m : ℕ}
    (U : Matrix (Fin n₁) (Fin m) ℝ) (V : Matrix (Fin n₂) (Fin m) ℝ) (a : Fin m → ℝ) :
    Matrix (Fin n₁ ⊕ Fin n₂) (Fin m) ℝ :=
  Matrix.fromRows
    (U * Matrix.diagonal fun i ↦ Real.sqrt ((1 - a i) / 2))
    (-V * Matrix.diagonal fun i ↦ Real.sqrt ((1 + a i) / 2))

/-- Definitional expansion of `Papers.«arxiv-0804.4305».blockHouseholderSubspaceCols`. -/
theorem blockHouseholderSubspaceCols_def {n₁ n₂ m : ℕ}
    (U : Matrix (Fin n₁) (Fin m) ℝ) (V : Matrix (Fin n₂) (Fin m) ℝ) (a : Fin m → ℝ) :
    blockHouseholderSubspaceCols U V a =
      Matrix.fromRows
        (U * Matrix.diagonal fun i ↦ Real.sqrt ((1 - a i) / 2))
        (-V * Matrix.diagonal fun i ↦ Real.sqrt ((1 + a i) / 2)) := by rfl

@[simp, grind =]
theorem blockHouseholderSubspaceCols_apply_inl {n₁ n₂ m : ℕ}
    (U : Matrix (Fin n₁) (Fin m) ℝ) (V : Matrix (Fin n₂) (Fin m) ℝ) (a : Fin m → ℝ)
    (i : Fin n₁) (j : Fin m) :
    blockHouseholderSubspaceCols U V a (Sum.inl i) j =
      U i j * Real.sqrt ((1 - a j) / 2) := by
  change (U * Matrix.diagonal fun i ↦ Real.sqrt ((1 - a i) / 2)) i j = _
  rw [Matrix.mul_diagonal]

@[simp, grind =]
theorem blockHouseholderSubspaceCols_apply_inr {n₁ n₂ m : ℕ}
    (U : Matrix (Fin n₁) (Fin m) ℝ) (V : Matrix (Fin n₂) (Fin m) ℝ) (a : Fin m → ℝ)
    (i : Fin n₂) (j : Fin m) :
    blockHouseholderSubspaceCols U V a (Sum.inr i) j =
      -V i j * Real.sqrt ((1 + a j) / 2) := by
  change (-V * Matrix.diagonal fun i ↦ Real.sqrt ((1 + a i) / 2)) i j = _
  rw [Matrix.mul_diagonal, Matrix.neg_apply]

/-- The columns of `blockHouseholderSubspaceCols U V a` are mutually orthonormal whenever
`Uᵀ * U = 1`, `Vᵀ * V = 1`, and `∀ i, a i ∈ Set.Icc (-1) 1`. -/
theorem blockHouseholderSubspaceCols_transpose_mul_self {n₁ n₂ m : ℕ}
    {U : Matrix (Fin n₁) (Fin m) ℝ} {V : Matrix (Fin n₂) (Fin m) ℝ} {a : Fin m → ℝ}
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (ha : ∀ i, a i ∈ Set.Icc (-1 : ℝ) 1) :
    (blockHouseholderSubspaceCols U V a)ᵀ * blockHouseholderSubspaceCols U V a = 1 := by
  ext j k
  rw [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
  have htop : (∑ i : Fin n₁,
      (blockHouseholderSubspaceCols U V a)ᵀ j (Sum.inl i) *
        blockHouseholderSubspaceCols U V a (Sum.inl i) k) =
      Real.sqrt ((1 - a j) / 2) * Real.sqrt ((1 - a k) / 2) * (Uᵀ * U) j k := by
    simp only [Matrix.transpose_apply, blockHouseholderSubspaceCols_apply_inl,
      Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
  have hbot : (∑ i : Fin n₂,
      (blockHouseholderSubspaceCols U V a)ᵀ j (Sum.inr i) *
        blockHouseholderSubspaceCols U V a (Sum.inr i) k) =
      Real.sqrt ((1 + a j) / 2) * Real.sqrt ((1 + a k) / 2) * (Vᵀ * V) j k := by
    simp only [Matrix.transpose_apply, blockHouseholderSubspaceCols_apply_inr,
      Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
  rw [htop, hbot, hU, hV, Matrix.one_apply]
  by_cases hjk : j = k
  · subst hjk
    have h1 : 0 ≤ (1 - a j) / 2 := by linarith [(ha j).2]
    have h2 : 0 ≤ (1 + a j) / 2 := by linarith [(ha j).1]
    simp only [↓reduceIte, mul_one, Real.mul_self_sqrt h1, Real.mul_self_sqrt h2]; ring
  · simp [hjk]

/-- Subspace reflection factorization: when `∀ i, a i ∈ Set.Icc (-1) 1` and
`b i = √(1 - a i ^ 2)`, the diagonal block Householder matrix equals `1 - 2 • (W * Wᵀ)` for
`W = blockHouseholderSubspaceCols U V a`. -/
theorem blockHouseholder_diagonal_eq_one_sub_two_smul {n₁ n₂ m : ℕ}
    (U : Matrix (Fin n₁) (Fin m) ℝ) (V : Matrix (Fin n₂) (Fin m) ℝ)
    {a : Fin m → ℝ} (ha : ∀ i, a i ∈ Set.Icc (-1 : ℝ) 1) :
    let b : Fin m → ℝ := fun i ↦ Real.sqrt (1 - a i ^ 2)
    let W := blockHouseholderSubspaceCols U V a
    blockHouseholder U V (Matrix.diagonal a) (Matrix.diagonal b) = 1 - (2 : ℝ) • (W * Wᵀ) := by
  intro b W
  let C₁ : Matrix (Fin m) (Fin m) ℝ := Matrix.diagonal fun i ↦ Real.sqrt ((1 - a i) / 2)
  let C₂ : Matrix (Fin m) (Fin m) ℝ := Matrix.diagonal fun i ↦ Real.sqrt ((1 + a i) / 2)
  have hW_mul_Wt : W * Wᵀ =
      Matrix.fromBlocks ((U * C₁) * (U * C₁)ᵀ) ((U * C₁) * (-V * C₂)ᵀ)
        ((-V * C₂) * (U * C₁)ᵀ) ((-V * C₂) * (-V * C₂)ᵀ) := by
    ext (i | i) (j | j) <;>
      · simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
          Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂]
        rw [Matrix.mul_apply, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [W, C₁, C₂, Matrix.transpose_apply, Matrix.mul_diagonal, Matrix.neg_apply,
          blockHouseholderSubspaceCols_apply_inl, blockHouseholderSubspaceCols_apply_inr]
  have hC₁_sq : (2 : ℝ) • (C₁ * C₁) = 1 - Matrix.diagonal a := by
    ext i j; by_cases hij : i = j
    · subst hij
      have h1 : 0 ≤ (1 - a i) / 2 := by linarith [(ha i).2]
      simp only [Matrix.smul_apply, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq,
        Matrix.sub_apply, Matrix.one_apply, ↓reduceIte, smul_eq_mul, C₁]
      rw [Real.mul_self_sqrt h1]; ring
    · simp [C₁, hij]
  have hC₂_sq : (2 : ℝ) • (C₂ * C₂) = 1 + Matrix.diagonal a := by
    ext i j; by_cases hij : i = j
    · subst hij
      have h2 : 0 ≤ (1 + a i) / 2 := by linarith [(ha i).1]
      simp only [Matrix.smul_apply, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq,
        Matrix.add_apply, Matrix.one_apply, ↓reduceIte, smul_eq_mul, C₂]
      rw [Real.mul_self_sqrt h2]; ring
    · simp [C₂, hij]
  have hC₁C₂ : (2 : ℝ) • (C₁ * C₂) = Matrix.diagonal b := by
    ext i j; by_cases hij : i = j
    · subst hij
      have h1 : 0 ≤ (1 - a i) / 2 := by linarith [(ha i).2]
      have h2 : 0 ≤ (1 + a i) / 2 := by linarith [(ha i).1]
      have hnonneg : 0 ≤ 1 - a i ^ 2 := by
        have ha1 := (ha i).1; have ha2 := (ha i).2; nlinarith
      have hsqrt4 : Real.sqrt 4 = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      simp only [Matrix.smul_apply, Matrix.mul_diagonal, Matrix.diagonal_apply_eq, smul_eq_mul,
        C₁, C₂, b, ← Real.sqrt_mul h1]
      rw [show (1 - a i) / 2 * ((1 + a i) / 2) = (1 - a i ^ 2) / 4 by ring,
        Real.sqrt_div hnonneg 4, hsqrt4]; ring
    · simp [C₁, C₂, hij]
  rw [blockHouseholder_def, hW_mul_Wt, Matrix.fromBlocks_smul, ← Matrix.fromBlocks_one,
    show Matrix.fromBlocks (1 : Matrix (Fin n₁) (Fin n₁) ℝ) 0 0
          (1 : Matrix (Fin n₂) (Fin n₂) ℝ) -
        Matrix.fromBlocks ((2 : ℝ) • (U * C₁ * (U * C₁)ᵀ)) ((2 : ℝ) • (U * C₁ * (-V * C₂)ᵀ))
          ((2 : ℝ) • (-V * C₂ * (U * C₁)ᵀ)) ((2 : ℝ) • (-V * C₂ * (-V * C₂)ᵀ)) =
      Matrix.fromBlocks (1 - (2 : ℝ) • (U * C₁ * (U * C₁)ᵀ))
        (-((2 : ℝ) • (U * C₁ * (-V * C₂)ᵀ))) (-((2 : ℝ) • (-V * C₂ * (U * C₁)ᵀ)))
        (1 - (2 : ℝ) • (-V * C₂ * (-V * C₂)ᵀ)) by
      ext (i | i) (j | j) <;> simp [Matrix.one_apply]]
  refine Matrix.fromBlocks_inj.mpr ⟨?_, ?_, ?_, ?_⟩
  · rw [← hC₁_sq, Matrix.transpose_mul, show C₁ᵀ = C₁ from Matrix.diagonal_transpose _]
    simp only [Matrix.mul_assoc, Matrix.smul_mul, Matrix.mul_smul]
  · rw [← hC₁C₂, Matrix.transpose_mul, Matrix.transpose_neg,
      show C₂ᵀ = C₂ from Matrix.diagonal_transpose _]
    simp only [Matrix.mul_assoc, Matrix.mul_neg, Matrix.smul_mul, Matrix.mul_smul,
      smul_neg, neg_neg]
  · rw [← hC₁C₂, (bh_commute_diagonal _ _).eq, Matrix.transpose_mul,
      show C₁ᵀ = C₁ from Matrix.diagonal_transpose _]
    simp only [Matrix.mul_assoc, Matrix.neg_mul, Matrix.smul_mul, Matrix.mul_smul,
      smul_neg, neg_neg]
    rfl
  · rw [← hC₂_sq, Matrix.transpose_mul, Matrix.transpose_neg,
      show C₂ᵀ = C₂ from Matrix.diagonal_transpose _]
    simp only [Matrix.mul_assoc, Matrix.neg_mul, Matrix.mul_neg, Matrix.smul_mul,
      Matrix.mul_smul, neg_neg]

/-- Vectors in the column span of `W = blockHouseholderSubspaceCols U V a` have their sign flipped
by the corresponding diagonal block Householder matrix. -/
theorem blockHouseholder_mulVec_subspaceCols {n₁ n₂ m : ℕ}
    {U : Matrix (Fin n₁) (Fin m) ℝ} {V : Matrix (Fin n₂) (Fin m) ℝ}
    {a : Fin m → ℝ} (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    (ha : ∀ i, a i ∈ Set.Icc (-1 : ℝ) 1) (z : Fin m → ℝ) :
    blockHouseholder U V (Matrix.diagonal a)
        (Matrix.diagonal fun i ↦ Real.sqrt (1 - a i ^ 2)) *ᵥ
        (blockHouseholderSubspaceCols U V a *ᵥ z) =
      -(blockHouseholderSubspaceCols U V a *ᵥ z) := by
  let W := blockHouseholderSubspaceCols U V a
  have hWW : W *ᵥ (Wᵀ *ᵥ (W *ᵥ z)) = W *ᵥ z := by
    have h1 : Wᵀ *ᵥ (W *ᵥ z) = (Wᵀ * W) *ᵥ z := Matrix.mulVec_mulVec _ _ _
    rw [h1, blockHouseholderSubspaceCols_transpose_mul_self hU hV ha, Matrix.one_mulVec]
  calc blockHouseholder U V (Matrix.diagonal a)
        (Matrix.diagonal fun i ↦ Real.sqrt (1 - a i ^ 2)) *ᵥ (W *ᵥ z)
      = (1 - (2 : ℝ) • (W * Wᵀ)) *ᵥ (W *ᵥ z) := by
        rw [blockHouseholder_diagonal_eq_one_sub_two_smul U V ha]
    _ = W *ᵥ z - (2 : ℝ) • (W *ᵥ (Wᵀ *ᵥ (W *ᵥ z))) := by
        rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec]
    _ = W *ᵥ z - (2 : ℝ) • (W *ᵥ z) := by rw [hWW]
    _ = -(W *ᵥ z) := by
        ext i; simp only [Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]; ring

/-- Vectors orthogonal to all columns of `W = blockHouseholderSubspaceCols U V a` are fixed by
the corresponding diagonal block Householder matrix. -/
theorem blockHouseholder_mulVec_orthogonal_subspaceCols {n₁ n₂ m : ℕ}
    (U : Matrix (Fin n₁) (Fin m) ℝ) (V : Matrix (Fin n₂) (Fin m) ℝ)
    {a : Fin m → ℝ} (ha : ∀ i, a i ∈ Set.Icc (-1 : ℝ) 1)
    {y : Fin n₁ ⊕ Fin n₂ → ℝ} (hy : (blockHouseholderSubspaceCols U V a)ᵀ *ᵥ y = 0) :
    blockHouseholder U V (Matrix.diagonal a)
        (Matrix.diagonal fun i ↦ Real.sqrt (1 - a i ^ 2)) *ᵥ y = y := by
  rw [blockHouseholder_diagonal_eq_one_sub_two_smul U V ha, Matrix.sub_mulVec,
    Matrix.one_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, hy, Matrix.mulVec_zero,
    smul_zero, sub_zero]

end SubspaceReflection

/-! ### 3. Left Block Action on Partitioned Matrices -/

section BlockAction

/-- When `Uᵀ * U = 1` and `Vᵀ * V = 1`, left multiplication by `blockHouseholder U V α β`
transforms the `(2, 1)` block of `fromBlocks (U * S₁₁) A₁₂ (V * S₂₁) A₂₂` into
`V * (β * S₁₁ - α * S₂₁)`. -/
theorem blockHouseholder_mul_fromBlocks_toBlocks₂₁ {n₁ n₂ m k p : ℕ}
    {U : Matrix (Fin n₁) (Fin m) ℝ} {V : Matrix (Fin n₂) (Fin m) ℝ}
    {α β : Matrix (Fin m) (Fin m) ℝ}
    (S₁₁ S₂₁ : Matrix (Fin m) (Fin k) ℝ)
    (A₁₂ : Matrix (Fin n₁) (Fin p) ℝ) (A₂₂ : Matrix (Fin n₂) (Fin p) ℝ)
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) :
    (blockHouseholder U V α β * Matrix.fromBlocks (U * S₁₁) A₁₂ (V * S₂₁) A₂₂).toBlocks₂₁ =
      V * (β * S₁₁ - α * S₂₁) := by
  rw [blockHouseholder_def, Matrix.fromBlocks_multiply, Matrix.toBlocks_fromBlocks₂₁]
  calc V * β * Uᵀ * (U * S₁₁) + (1 - V * (1 + α) * Vᵀ) * (V * S₂₁)
      = V * (β * (Uᵀ * U) * S₁₁) + (V * S₂₁ - V * ((1 + α) * (Vᵀ * V) * S₂₁)) := by
        simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
    _ = V * (β * S₁₁) + V * (S₂₁ - (1 + α) * S₂₁) := by
        rw [hU, hV, Matrix.mul_one, Matrix.mul_one, Matrix.mul_sub]
    _ = V * (β * S₁₁ - α * S₂₁) := by
        rw [← Matrix.mul_add]
        congr 1
        rw [Matrix.add_mul, Matrix.one_mul]
        abel

/-- When `Uᵀ * U = 1` and `Vᵀ * V = 1`, left multiplication by `blockHouseholder U V α β`
transforms the `(1, 1)` block of `fromBlocks (U * S₁₁) A₁₂ (V * S₂₁) A₂₂` into
`U * (α * S₁₁ + β * S₂₁)`. -/
theorem blockHouseholder_mul_fromBlocks_toBlocks₁₁ {n₁ n₂ m k p : ℕ}
    {U : Matrix (Fin n₁) (Fin m) ℝ} {V : Matrix (Fin n₂) (Fin m) ℝ}
    {α β : Matrix (Fin m) (Fin m) ℝ}
    (S₁₁ S₂₁ : Matrix (Fin m) (Fin k) ℝ)
    (A₁₂ : Matrix (Fin n₁) (Fin p) ℝ) (A₂₂ : Matrix (Fin n₂) (Fin p) ℝ)
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) :
    (blockHouseholder U V α β * Matrix.fromBlocks (U * S₁₁) A₁₂ (V * S₂₁) A₂₂).toBlocks₁₁ =
      U * (α * S₁₁ + β * S₂₁) := by
  rw [blockHouseholder_def, Matrix.fromBlocks_multiply, Matrix.toBlocks_fromBlocks₁₁]
  calc (1 - U * (1 - α) * Uᵀ) * (U * S₁₁) + U * β * Vᵀ * (V * S₂₁)
      = (U * S₁₁ - U * ((1 - α) * (Uᵀ * U) * S₁₁)) + U * (β * (Vᵀ * V) * S₂₁) := by
        simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
    _ = U * (S₁₁ - (1 - α) * S₁₁) + U * (β * S₂₁) := by
        rw [hU, hV, Matrix.mul_one, Matrix.mul_one, Matrix.mul_sub]
    _ = U * (α * S₁₁ + β * S₂₁) := by
        rw [← Matrix.mul_add]
        congr 1
        rw [Matrix.sub_mul, Matrix.one_mul]
        abel

end BlockAction

end Papers.arxiv_0804_4305
