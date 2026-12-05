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

public import PaperLib.Analysis.Matrix.NuclearNorm
public import Papers.arxiv_0804_4305.BlockHouseholder
public import Papers.arxiv_0804_4305.EconomySVD

import Papers.arxiv_0804_4305.CosineSineDamping

/-!
# Tall Matrix Orientation, Frobenius Cutting, Block Partitioning, and Nondiagonality

Formalization of Sections 3–4 (norm-sorted Frobenius block cutting), Section 7 (steps 1 and 4–6
of the block-SVD algorithm), and Section 8 (Tables 1–2 four-block Frobenius norm decomposition,
Gram diagonal trace conservation, initial `(1, 2)` block annihilation, and off-diagonal
nuclear-norm nondiagonality) of Alvaro Francisco Huertas-Rosero, *An Algorithm for Singular Value
Decomposition of Matrices in Blocks* (`arXiv:0804.4305v2`).

## Main declarations

* **Tall matrix orientation**: `Papers.«arxiv-0804.4305».ensureTallRows`,
  `Papers.«arxiv-0804.4305».ensureTallRows_def`, `Papers.«arxiv-0804.4305».ensureTallCols`,
  `Papers.«arxiv-0804.4305».ensureTallCols_def`,
  `Papers.«arxiv-0804.4305».ensureTallCols_le_ensureTallRows`,
  `Papers.«arxiv-0804.4305».ensureTallMatrix`, `Papers.«arxiv-0804.4305».ensureTallMatrix_def`,
  `Papers.«arxiv-0804.4305».ensureTallMatrix_of_le`,
  `Papers.«arxiv-0804.4305».ensureTallMatrix_of_lt`,
  `Papers.«arxiv-0804.4305».ensureTallMatrix_singularValues`,
  `Papers.«arxiv-0804.4305».ensureTallMatrix_rank`,
  `Papers.«arxiv-0804.4305».ensureTallMatrix_trace_transpose_mul_self`.
* **Frobenius fraction column cut & block partitioning**:
  `Papers.«arxiv-0804.4305».colPrefixFrobeniusSq`,
  `Papers.«arxiv-0804.4305».colPrefixFrobeniusSq_def`,
  `Papers.«arxiv-0804.4305».colPrefixFrobeniusSq_zero`,
  `Papers.«arxiv-0804.4305».colPrefixFrobeniusSq_self`,
  `Papers.«arxiv-0804.4305».colPrefixFrobeniusSq_nonneg`,
  `Papers.«arxiv-0804.4305».colPrefixFrobeniusSq_mono`,
  `Papers.«arxiv-0804.4305».normSortMatrix_colPrefixFrobeniusSq_ge_subset`,
  `Papers.«arxiv-0804.4305».exists_colPrefixFrobeniusSq_ge`,
  `Papers.«arxiv-0804.4305».frobColCut`, `Papers.«arxiv-0804.4305».frobColCut_def`,
  `Papers.«arxiv-0804.4305».frobColCut_le_cols`,
  `Papers.«arxiv-0804.4305».frobColCut_le_rows_of_tall`,
  `Papers.«arxiv-0804.4305».frobColCut_captured_ge`,
  `Papers.«arxiv-0804.4305».frobColCut_pos_of_pos`, `Papers.«arxiv-0804.4305».frobColCut_minimal`,
  `Papers.«arxiv-0804.4305».partitionSquareTopLeft`,
  `Papers.«arxiv-0804.4305».partitionSquareTopLeft_def`,
  `Papers.«arxiv-0804.4305».partitionSquareTopLeft_apply_inl_inl`,
  `Papers.«arxiv-0804.4305».partitionSquareTopLeft_apply_inl_inr`,
  `Papers.«arxiv-0804.4305».partitionSquareTopLeft_apply_inr_inl`,
  `Papers.«arxiv-0804.4305».partitionSquareTopLeft_apply_inr_inr`,
  `Papers.«arxiv-0804.4305».partitionSquareTopLeft_singularValues`,
  `Papers.«arxiv-0804.4305».partitionSquareTopLeft_trace_transpose_mul_self`,
  `Papers.«arxiv-0804.4305».partitionSquareTopLeft_firstColBlock_trace`,
  `Papers.«arxiv-0804.4305».gram_toBlocks₁₁_eq`, `Papers.«arxiv-0804.4305».gram_toBlocks₂₂_eq`,
  `Papers.«arxiv-0804.4305».gram_toBlocks₁₂_eq`,
  `Papers.«arxiv-0804.4305».gram_toBlocks₁₁_trace`,
  `Papers.«arxiv-0804.4305».gram_toBlocks₂₂_trace`, `Papers.«arxiv-0804.4305».toBlocks_trace_add`,
  `Papers.«arxiv-0804.4305».fourBlock_trace_transpose_mul_self`.
* **Initial `(1, 2)` block annihilation & nondiagonality**:
  `Papers.«arxiv-0804.4305».exists_step6_block12_annihilator`,
  `Papers.«arxiv-0804.4305».blockNondiagonality`,
  `Papers.«arxiv-0804.4305».blockNondiagonality_def`,
  `Papers.«arxiv-0804.4305».blockNondiagonality_eq_sum_singularValues`,
  `Papers.«arxiv-0804.4305».blockNondiagonality_nonneg`,
  `Papers.«arxiv-0804.4305».blockNondiagonality_eq_zero_iff`,
  `Papers.«arxiv-0804.4305».blockNondiagonality_eq_zero_iff_fromBlocks`,
  `Papers.«arxiv-0804.4305».blockNondiagonality_conj_fromBlocks_orthogonal`,
  `Papers.«arxiv-0804.4305».continuous_blockNondiagonality`,
  `Papers.«arxiv-0804.4305».trace_toBlocks₁₂_le_blockNondiagonality_sq`.

## Source correspondence

Corresponds to `SVD_block_algorithm.tex` (`arXiv:0804.4305v2`):
* Section 7 step 1 (line 380): `Papers.«arxiv-0804.4305».ensureTallRows`,
  `Papers.«arxiv-0804.4305».ensureTallCols`, `Papers.«arxiv-0804.4305».ensureTallMatrix`,
  `Papers.«arxiv-0804.4305».ensureTallMatrix_singularValues`,
  `Papers.«arxiv-0804.4305».ensureTallMatrix_rank`,
  `Papers.«arxiv-0804.4305».ensureTallMatrix_trace_transpose_mul_self`.
* Sections 3–4 (lines 174, 182–185), Section 7 steps 4–5 (lines 383–384), and Section 8 Tables 1–2
  (lines 393–418): `Papers.«arxiv-0804.4305».colPrefixFrobeniusSq`,
  `Papers.«arxiv-0804.4305».frobColCut`, `Papers.«arxiv-0804.4305».partitionSquareTopLeft`,
  `Papers.«arxiv-0804.4305».fourBlock_trace_transpose_mul_self`,
  `Papers.«arxiv-0804.4305».gram_toBlocks₁₁_trace`,
  `Papers.«arxiv-0804.4305».gram_toBlocks₂₂_trace`, `Papers.«arxiv-0804.4305».toBlocks_trace_add`.
* Section 7 step 6 (line 385) and Section 8 (lines 417–420):
  `Papers.«arxiv-0804.4305».exists_step6_block12_annihilator`,
  `Papers.«arxiv-0804.4305».blockNondiagonality`,
  `Papers.«arxiv-0804.4305».blockNondiagonality_eq_sum_singularValues`,
  `Papers.«arxiv-0804.4305».blockNondiagonality_conj_fromBlocks_orthogonal`,
  `Papers.«arxiv-0804.4305».trace_toBlocks₁₂_le_blockNondiagonality_sq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_0804_4305

open Matrix
open scoped InnerProductSpace Matrix

/-! ### Private Reindexing and Gram Helpers -/

section Helpers

private lemma trace_transpose_mul_self_eq_sum_sq {p q : Type*} [Fintype p] [Fintype q]
    (M : Matrix p q ℝ) : (Mᵀ * M).trace = ∑ i : p, ∑ j : q, M i j ^ 2 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, ← sq]
  exact Finset.sum_comm

private lemma trace_transpose_mul_self_nonneg {p q : Type*} [Fintype p] [Fintype q]
    (M : Matrix p q ℝ) : 0 ≤ (Mᵀ * M).trace :=
  trace_transpose_mul_self_eq_sum_sq M ▸
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private lemma trace_transpose_mul_self_submatrix_equiv {p q p' q' : Type*}
    [Fintype p] [Fintype q] [Fintype p'] [Fintype q']
    (M : Matrix p q ℝ) (ep : p' ≃ p) (eq : q' ≃ q) :
    ((M.submatrix ep eq)ᵀ * M.submatrix ep eq).trace = (Mᵀ * M).trace := by
  rw [trace_transpose_mul_self_eq_sum_sq, trace_transpose_mul_self_eq_sum_sq]
  simp only [Matrix.submatrix_apply]
  exact (Finset.sum_congr rfl fun i _ ↦ Equiv.sum_comp eq fun j ↦ M (ep i) j ^ 2).trans
    (Equiv.sum_comp ep fun i ↦ ∑ j : q, M i j ^ 2)

private lemma rank_submatrix_equiv_any {p q p' q' : Type*} [Fintype q] [Fintype q']
    (M : Matrix p q ℝ) (ep : p' ≃ p) (eq : q' ≃ q) : (M.submatrix ep eq).rank = M.rank := by
  have hcomp : (M.submatrix ep eq).mulVecLin =
      (LinearEquiv.funCongrLeft ℝ ℝ ep).toLinearMap ∘ₗ M.mulVecLin ∘ₗ
        (LinearEquiv.funCongrLeft ℝ ℝ eq.symm).toLinearMap := by
    ext x i
    simp only [Matrix.mulVecLin_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.funCongrLeft_apply, Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
    exact Fintype.sum_equiv eq _ (fun j ↦ M (ep i) j * x (eq.symm j)) fun _ ↦ by simp
  change Module.finrank ℝ (LinearMap.range (M.submatrix ep eq).mulVecLin) =
    Module.finrank ℝ (LinearMap.range M.mulVecLin)
  rw [hcomp, LinearMap.range_comp, LinearMap.range_comp, LinearEquiv.range, Submodule.map_top,
    LinearEquiv.finrank_map_eq]

private noncomputable def euclideanCongrEquiv {p p' : Type*} [Fintype p] [Fintype p']
    (e : p' ≃ p) : EuclideanSpace ℝ p' ≃ₗᵢ[ℝ] EuclideanSpace ℝ p where
  toLinearEquiv :=
    { toFun := fun x ↦ WithLp.toLp 2 (fun i ↦ x.ofLp (e.symm i))
      invFun := fun y ↦ WithLp.toLp 2 (fun i' ↦ y.ofLp (e i'))
      left_inv := fun x ↦ by ext i'; simp
      right_inv := fun y ↦ by ext i; simp
      map_add' := fun x y ↦ by ext i; simp
      map_smul' := fun c x ↦ by ext i; simp }
  norm_map' x := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    exact Equiv.sum_comp e.symm fun i' ↦ ‖x.ofLp i'‖ ^ 2

private lemma singularValues_submatrix_equiv {p q p' q' : Type*}
    [Fintype p] [Fintype q] [DecidableEq q] [Fintype p'] [Fintype q'] [DecidableEq q']
    (M : Matrix p q ℝ) (ep : p' ≃ p) (eq : q' ≃ q) :
    (toEuclideanLin (M.submatrix ep eq)).singularValues = (toEuclideanLin M).singularValues := by
  have hcomp : toEuclideanLin (M.submatrix ep eq) =
      (euclideanCongrEquiv ep.symm : EuclideanSpace ℝ p →ₗ[ℝ] EuclideanSpace ℝ p') ∘ₗ
        toEuclideanLin M ∘ₗ
          (euclideanCongrEquiv eq : EuclideanSpace ℝ q' →ₗ[ℝ] EuclideanSpace ℝ q) := by
    ext x i'
    simp only [toEuclideanLin, toLpLin_apply, LinearMap.comp_apply, WithLp.ofLp_toLp,
      Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
    exact Fintype.sum_equiv eq _ (fun j ↦ M (ep i') j * x.ofLp (eq.symm j)) fun _ ↦ by simp
  rw [hcomp, LinearMap.singularValues_linearIsometryEquiv_comp,
    LinearMap.singularValues_comp_linearIsometryEquiv]

private lemma trace_transpose_mul_self_mul_orthogonal {p q : Type*}
    [Fintype p] [Fintype q] [DecidableEq q]
    (M : Matrix p q ℝ) {Q : Matrix q q ℝ} (hQ : Q ∈ Matrix.orthogonalGroup q ℝ) :
    ((M * Q)ᵀ * (M * Q)).trace = (Mᵀ * M).trace := by
  have hQQ : Q * Qᵀ = 1 := (Matrix.mem_orthogonalGroup_iff q ℝ).mp hQ
  calc ((M * Q)ᵀ * (M * Q)).trace = (Qᵀ * ((Mᵀ * M) * Q)).trace := by
        simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = ((Mᵀ * M) * Q * Qᵀ).trace := Matrix.trace_mul_comm _ _
    _ = (Mᵀ * M).trace := by rw [Matrix.mul_assoc, hQQ, Matrix.mul_one]

private lemma eq_zero_of_trace_transpose_mul_self_eq_zero {p q : Type*} [Fintype p] [Fintype q]
    {M : Matrix p q ℝ} (htr : (Mᵀ * M).trace = 0) : M = 0 := by
  rw [trace_transpose_mul_self_eq_sum_sq] at htr; ext i j
  have hi := (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦
    Finset.sum_nonneg fun b _ ↦ sq_nonneg (M a b)).mp htr i (Finset.mem_univ i)
  exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦ sq_nonneg (M i b)).mp
    hi j (Finset.mem_univ j))

private lemma toBlocks₂₁_eq_transpose_toBlocks₁₂_of_isSymm {n₁ n₂ : ℕ}
    {G : Matrix (Fin n₁ ⊕ Fin n₂) (Fin n₁ ⊕ Fin n₂) ℝ} (hG : G.IsSymm) :
    G.toBlocks₂₁ = G.toBlocks₁₂ᵀ := by
  ext i j
  simpa only [Matrix.toBlocks₂₁, Matrix.toBlocks₁₂, Matrix.transpose_apply, Matrix.of_apply] using
    hG.apply (Sum.inl j) (Sum.inr i)

end Helpers

/-! ### 1. Tall Matrix Orientation -/

section TallOrientation

/-- Row count `max m n` after orienting an `m × n` matrix to have at least as many rows as
columns. -/
@[expose] def ensureTallRows (m n : ℕ) : ℕ := max m n

/-- Definitional expansion of `Papers.«arxiv-0804.4305».ensureTallRows`. -/
theorem ensureTallRows_def (m n : ℕ) : ensureTallRows m n = max m n := by rfl

/-- Column count `min m n` after orienting an `m × n` matrix to have at least as many rows as
columns. -/
@[expose] def ensureTallCols (m n : ℕ) : ℕ := min m n

/-- Definitional expansion of `Papers.«arxiv-0804.4305».ensureTallCols`. -/
theorem ensureTallCols_def (m n : ℕ) : ensureTallCols m n = min m n := by rfl

/-- The oriented column count `ensureTallCols m n` never exceeds `ensureTallRows m n`. -/
theorem ensureTallCols_le_ensureTallRows (m n : ℕ) : ensureTallCols m n ≤ ensureTallRows m n :=
  min_le_max

/-- Orient a real `m × n` matrix so that it has `max m n` rows and `min m n` columns: keep `A`
when `n ≤ m` and take `Aᵀ` otherwise, reindexed along `Fin.cast`. -/
def ensureTallMatrix {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin (ensureTallRows m n)) (Fin (ensureTallCols m n)) ℝ :=
  if h : n ≤ m then
    A.submatrix (Fin.cast (ensureTallRows_def m n ▸ max_eq_left h))
      (Fin.cast (ensureTallCols_def m n ▸ min_eq_right h))
  else
    Aᵀ.submatrix (Fin.cast (ensureTallRows_def m n ▸ max_eq_right (le_of_not_ge h)))
      (Fin.cast (ensureTallCols_def m n ▸ min_eq_left (le_of_not_ge h)))

/-- Definitional expansion of `Papers.«arxiv-0804.4305».ensureTallMatrix`. -/
theorem ensureTallMatrix_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    ensureTallMatrix A =
      if h : n ≤ m then
        A.submatrix (Fin.cast (ensureTallRows_def m n ▸ max_eq_left h))
          (Fin.cast (ensureTallCols_def m n ▸ min_eq_right h))
      else
        Aᵀ.submatrix (Fin.cast (ensureTallRows_def m n ▸ max_eq_right (le_of_not_ge h)))
          (Fin.cast (ensureTallCols_def m n ▸ min_eq_left (le_of_not_ge h))) := by rfl

/-- When `n ≤ m`, `ensureTallMatrix A` reindexes `A` without transposing. -/
theorem ensureTallMatrix_of_le {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} (h : n ≤ m) :
    ensureTallMatrix A =
      A.submatrix (Fin.cast (ensureTallRows_def m n ▸ max_eq_left h))
        (Fin.cast (ensureTallCols_def m n ▸ min_eq_right h)) := by
  rw [ensureTallMatrix_def]; exact dite_eq_left h

/-- When `m < n`, `ensureTallMatrix A` reindexes `Aᵀ`. -/
theorem ensureTallMatrix_of_lt {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} (h : m < n) :
    ensureTallMatrix A =
      Aᵀ.submatrix (Fin.cast (ensureTallRows_def m n ▸ max_eq_right h.le))
        (Fin.cast (ensureTallCols_def m n ▸ min_eq_left h.le)) := by
  rw [ensureTallMatrix_def]; exact dite_eq_right (not_le_of_gt h)

/-- Orienting `A` via `ensureTallMatrix` preserves all singular values. -/
theorem ensureTallMatrix_singularValues {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    (toEuclideanLin (ensureTallMatrix A)).singularValues =
      (toEuclideanLin A).singularValues := by
  by_cases h : n ≤ m
  · rw [ensureTallMatrix_of_le h]
    exact singularValues_submatrix_equiv A (finCongr (ensureTallRows_def m n ▸ max_eq_left h))
      (finCongr (ensureTallCols_def m n ▸ min_eq_right h))
  · have hlt : m < n := Nat.lt_of_not_ge h
    rw [ensureTallMatrix_of_lt hlt]
    refine (singularValues_submatrix_equiv Aᵀ
      (finCongr (ensureTallRows_def m n ▸ max_eq_right hlt.le))
      (finCongr (ensureTallCols_def m n ▸ min_eq_left hlt.le))).trans ?_
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
      toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.singularValues_adjoint]

/-- Orienting `A` via `ensureTallMatrix` preserves matrix rank. -/
@[simp]
theorem ensureTallMatrix_rank {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    (ensureTallMatrix A).rank = A.rank := by
  by_cases h : n ≤ m
  · rw [ensureTallMatrix_of_le h]
    exact rank_submatrix_equiv_any A (finCongr (ensureTallRows_def m n ▸ max_eq_left h))
      (finCongr (ensureTallCols_def m n ▸ min_eq_right h))
  · have hlt : m < n := Nat.lt_of_not_ge h
    rw [ensureTallMatrix_of_lt hlt]
    exact (rank_submatrix_equiv_any Aᵀ
      (finCongr (ensureTallRows_def m n ▸ max_eq_right hlt.le))
      (finCongr (ensureTallCols_def m n ▸ min_eq_left hlt.le))).trans (Matrix.rank_transpose A)

/-- Orienting `A` via `ensureTallMatrix` preserves the squared Frobenius norm `(Aᵀ * A).trace`. -/
@[simp]
theorem ensureTallMatrix_trace_transpose_mul_self {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    ((ensureTallMatrix A)ᵀ * ensureTallMatrix A).trace = (Aᵀ * A).trace := by
  by_cases h : n ≤ m
  · rw [ensureTallMatrix_of_le h]
    exact trace_transpose_mul_self_submatrix_equiv A
      (finCongr (ensureTallRows_def m n ▸ max_eq_left h))
      (finCongr (ensureTallCols_def m n ▸ min_eq_right h))
  · have hlt : m < n := Nat.lt_of_not_ge h
    rw [ensureTallMatrix_of_lt hlt]
    refine (trace_transpose_mul_self_submatrix_equiv Aᵀ
      (finCongr (ensureTallRows_def m n ▸ max_eq_right hlt.le))
      (finCongr (ensureTallCols_def m n ▸ min_eq_left hlt.le))).trans ?_
    rw [Matrix.transpose_transpose, Matrix.trace_mul_comm]

end TallOrientation

/-! ### 2. Frobenius Fraction Column Cut and Block Partition Identities -/

section FrobeniusCutAndBlocks

/-- Squared Frobenius norm of the first `k` columns of `A : Matrix (Fin m) (Fin n) ℝ`
(`hk : k ≤ n`). -/
def colPrefixFrobeniusSq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (k : ℕ) (hk : k ≤ n) : ℝ :=
  ∑ j : Fin k, ∑ i : Fin m, A i (Fin.castLE hk j) ^ 2

/-- Definitional expansion of `Papers.«arxiv-0804.4305».colPrefixFrobeniusSq`. -/
theorem colPrefixFrobeniusSq_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (k : ℕ) (hk : k ≤ n) :
    colPrefixFrobeniusSq A k hk = ∑ j : Fin k, ∑ i : Fin m, A i (Fin.castLE hk j) ^ 2 := by rfl

@[simp, grind =]
theorem colPrefixFrobeniusSq_zero {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (hk : 0 ≤ n) :
    colPrefixFrobeniusSq A 0 hk = 0 := by simp [colPrefixFrobeniusSq_def]

@[simp, grind =]
theorem colPrefixFrobeniusSq_self {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    colPrefixFrobeniusSq A n le_rfl = (Aᵀ * A).trace := by
  rw [colPrefixFrobeniusSq_def, trace_transpose_mul_self_eq_sum_sq, Finset.sum_comm]; rfl

/-- `colPrefixFrobeniusSq A k hk` is nonnegative. -/
theorem colPrefixFrobeniusSq_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (k : ℕ) (hk : k ≤ n) : 0 ≤ colPrefixFrobeniusSq A k hk :=
  colPrefixFrobeniusSq_def A k hk ▸
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private lemma colPrefixFrobeniusSq_eq_zero_of_eq_zero {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {k : ℕ} (hk0 : k = 0) (hk : k ≤ n) : colPrefixFrobeniusSq A k hk = 0 := by
  subst hk0; exact colPrefixFrobeniusSq_zero A hk

/-- Monotonicity of `colPrefixFrobeniusSq A` in the column prefix length `k₁ ≤ k₂`. -/
theorem colPrefixFrobeniusSq_mono {m n k₁ k₂ : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (hk₁₂ : k₁ ≤ k₂) (hk₁ : k₁ ≤ n) (hk₂ : k₂ ≤ n) :
    colPrefixFrobeniusSq A k₁ hk₁ ≤ colPrefixFrobeniusSq A k₂ hk₂ := by
  classical
  rw [colPrefixFrobeniusSq_def, colPrefixFrobeniusSq_def]
  have hsub : ∑ j : Fin k₁, ∑ i : Fin m, A i (Fin.castLE hk₁ j) ^ 2 =
      ∑ j ∈ Finset.univ.image (Fin.castLE hk₁₂), ∑ i : Fin m, A i (Fin.castLE hk₂ j) ^ 2 := by
    rw [Finset.sum_image fun _ _ _ _ h ↦ Fin.castLE_injective hk₁₂ h]; rfl
  rw [hsub]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- **Frobenius fraction optimality on `Papers.«arxiv-0804.4305».normSortMatrix A`**: the first
`k` columns of `normSortMatrix A` capture at least as much squared Frobenius norm as any
`k`-column subset `S`. -/
theorem normSortMatrix_colPrefixFrobeniusSq_ge_subset {m n k : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (hk : k ≤ n) {S : Finset (Fin n)} (hS : S.card = k) :
    ∑ j ∈ S, ∑ i : Fin m, A i j ^ 2 ≤ colPrefixFrobeniusSq (normSortMatrix A) k hk := by
  rw [colPrefixFrobeniusSq_def]; exact normSortMatrix_frobenius_subset_le A hk hS

/-- At `k = n`, the column prefix captures at least `θ * (Aᵀ * A).trace` whenever `θ ≤ 1`. -/
theorem exists_colPrefixFrobeniusSq_ge {m n : ℕ} {θ : ℝ} (hθ : θ ≤ 1)
    (A : Matrix (Fin m) (Fin n) ℝ) :
    ∃ k : ℕ, ∃ hk : k ≤ n, θ * (Aᵀ * A).trace ≤ colPrefixFrobeniusSq A k hk := by
  refine ⟨n, le_rfl, ?_⟩
  rw [colPrefixFrobeniusSq_self]
  exact mul_le_of_le_one_left (trace_transpose_mul_self_nonneg A) hθ

/-- Minimal column cut `k ≤ n` whose leading `k` columns capture at least a `θ`-fraction of the
total squared Frobenius norm `(Aᵀ * A).trace` when `θ ≤ 1` (e.g. `θ = 2 / 3`), defaulting to `n`
when `1 < θ`. -/
noncomputable def frobColCut {m n : ℕ} (θ : ℝ) (A : Matrix (Fin m) (Fin n) ℝ) : ℕ :=
  @dite _ (θ ≤ 1) (Classical.propDecidable _)
    (fun hθ ↦
      @Nat.find _ (fun _ ↦ Classical.propDecidable _) (exists_colPrefixFrobeniusSq_ge hθ A))
    (fun _ ↦ n)

/-- Definitional expansion of `Papers.«arxiv-0804.4305».frobColCut`. -/
theorem frobColCut_def {m n : ℕ} (θ : ℝ) (A : Matrix (Fin m) (Fin n) ℝ) :
    frobColCut θ A = @dite _ (θ ≤ 1) (Classical.propDecidable _)
      (fun hθ ↦
        @Nat.find _ (fun _ ↦ Classical.propDecidable _) (exists_colPrefixFrobeniusSq_ge hθ A))
      (fun _ ↦ n) := by rfl

private lemma frobColCut_eq_find_of_le_one {m n : ℕ} {θ : ℝ} (hθ : θ ≤ 1)
    (A : Matrix (Fin m) (Fin n) ℝ) :
    frobColCut θ A =
      @Nat.find _ (fun _ ↦ Classical.propDecidable _) (exists_colPrefixFrobeniusSq_ge hθ A) := by
  rw [frobColCut_def, dite_eq_left hθ]

/-- The Frobenius column cut `frobColCut θ A` never exceeds the column count `n`. -/
theorem frobColCut_le_cols {m n : ℕ} (θ : ℝ) (A : Matrix (Fin m) (Fin n) ℝ) :
    frobColCut θ A ≤ n := by
  by_cases hθ : θ ≤ 1
  · rw [frobColCut_eq_find_of_le_one hθ A]
    exact (@Nat.find_spec _ (fun _ ↦ Classical.propDecidable _)
      (exists_colPrefixFrobeniusSq_ge hθ A)).1
  · rw [frobColCut_def, dite_eq_right hθ]

/-- When `n ≤ m`, the column cut `frobColCut θ A` also satisfies `frobColCut θ A ≤ m`, ensuring a
square `k × k` upper-left block when rows are cut at the same index `k`. -/
theorem frobColCut_le_rows_of_tall {m n : ℕ} (θ : ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (hnm : n ≤ m) : frobColCut θ A ≤ m := (frobColCut_le_cols θ A).trans hnm

/-- When `θ ≤ 1`, the first `frobColCut θ A` columns capture at least `θ * (Aᵀ * A).trace` of the
squared Frobenius norm. -/
theorem frobColCut_captured_ge {m n : ℕ} {θ : ℝ} (hθ : θ ≤ 1) (A : Matrix (Fin m) (Fin n) ℝ) :
    θ * (Aᵀ * A).trace ≤ colPrefixFrobeniusSq A (frobColCut θ A) (frobColCut_le_cols θ A) := by
  have hd := frobColCut_eq_find_of_le_one hθ A
  have hspec :
      ∃ hk : frobColCut θ A ≤ n,
        θ * (Aᵀ * A).trace ≤ colPrefixFrobeniusSq A (frobColCut θ A) hk :=
    by simpa only [← hd] using
      @Nat.find_spec _ (fun _ ↦ Classical.propDecidable _) (exists_colPrefixFrobeniusSq_ge hθ A)
  exact hspec.2

/-- For `0 < θ ≤ 1` and any nonzero matrix `A ≠ 0`, at least one column is selected
(`1 ≤ frobColCut θ A`). -/
theorem frobColCut_pos_of_pos {m n : ℕ} {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ ≤ 1)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : A ≠ 0) : 1 ≤ frobColCut θ A := by
  by_contra hlt
  have hzero : frobColCut θ A = 0 := Nat.lt_one_iff.mp (Nat.lt_of_not_ge hlt)
  have hcap := frobColCut_captured_ge hθ₁ A
  rw [colPrefixFrobeniusSq_eq_zero_of_eq_zero A hzero (frobColCut_le_cols θ A)] at hcap
  have htr_pos : 0 < (Aᵀ * A).trace := lt_of_le_of_ne (trace_transpose_mul_self_nonneg A)
    fun htr ↦ hA (eq_zero_of_trace_transpose_mul_self_eq_zero htr.symm)
  linarith [mul_pos hθ₀ htr_pos]

/-- Minimality of `frobColCut θ A`: for `θ ≤ 1`, every strictly smaller prefix
`k' < frobColCut θ A` captures strictly less than `θ * (Aᵀ * A).trace`. -/
theorem frobColCut_minimal {m n : ℕ} {θ : ℝ} (hθ : θ ≤ 1) (A : Matrix (Fin m) (Fin n) ℝ)
    {k' : ℕ} (hk' : k' < frobColCut θ A) :
    colPrefixFrobeniusSq A k' (hk'.le.trans (frobColCut_le_cols θ A)) < θ * (Aᵀ * A).trace := by
  have hd := frobColCut_eq_find_of_le_one hθ A
  have hmin := @Nat.find_min _ (fun _ ↦ Classical.propDecidable _)
    (exists_colPrefixFrobeniusSq_ge hθ A) k' (hd ▸ hk')
  push Not at hmin
  exact hmin (hk'.le.trans (frobColCut_le_cols θ A))

/-- Reindex an `m × n` matrix at cut `k` (`k ≤ m`, `k ≤ n`) into four blocks over
`Fin k ⊕ Fin (m - k)` and `Fin k ⊕ Fin (n - k)` so that the upper-left `(1, 1)` block is square of
size `k × k`. -/
def partitionSquareTopLeft {m n k : ℕ} (hkm : k ≤ m) (hkn : k ≤ n)
    (A : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin k ⊕ Fin (m - k)) (Fin k ⊕ Fin (n - k)) ℝ :=
  A.submatrix (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hkm)))
    (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hkn)))

/-- Definitional expansion of `Papers.«arxiv-0804.4305».partitionSquareTopLeft`. -/
theorem partitionSquareTopLeft_def {m n k : ℕ} (hkm : k ≤ m) (hkn : k ≤ n)
    (A : Matrix (Fin m) (Fin n) ℝ) :
    partitionSquareTopLeft hkm hkn A =
      A.submatrix (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hkm)))
        (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hkn))) := by rfl

@[simp, grind =]
theorem partitionSquareTopLeft_apply_inl_inl {m n k : ℕ} (hkm : k ≤ m) (hkn : k ≤ n)
    (A : Matrix (Fin m) (Fin n) ℝ) (i j : Fin k) :
    partitionSquareTopLeft hkm hkn A (Sum.inl i) (Sum.inl j) =
      A (Fin.castLE hkm i) (Fin.castLE hkn j) := by rfl

@[simp, grind =]
theorem partitionSquareTopLeft_apply_inl_inr {m n k : ℕ} (hkm : k ≤ m) (hkn : k ≤ n)
    (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin k) (j : Fin (n - k)) :
    partitionSquareTopLeft hkm hkn A (Sum.inl i) (Sum.inr j) =
      A (Fin.castLE hkm i) (Fin.cast (Nat.add_sub_of_le hkn) (Fin.natAdd k j)) := by rfl

@[simp, grind =]
theorem partitionSquareTopLeft_apply_inr_inl {m n k : ℕ} (hkm : k ≤ m) (hkn : k ≤ n)
    (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin (m - k)) (j : Fin k) :
    partitionSquareTopLeft hkm hkn A (Sum.inr i) (Sum.inl j) =
      A (Fin.cast (Nat.add_sub_of_le hkm) (Fin.natAdd k i)) (Fin.castLE hkn j) := by rfl

@[simp, grind =]
theorem partitionSquareTopLeft_apply_inr_inr {m n k : ℕ} (hkm : k ≤ m) (hkn : k ≤ n)
    (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin (m - k)) (j : Fin (n - k)) :
    partitionSquareTopLeft hkm hkn A (Sum.inr i) (Sum.inr j) =
      A (Fin.cast (Nat.add_sub_of_le hkm) (Fin.natAdd k i))
        (Fin.cast (Nat.add_sub_of_le hkn) (Fin.natAdd k j)) := by rfl

/-- Partitioning `A` via `partitionSquareTopLeft` preserves all singular values. -/
theorem partitionSquareTopLeft_singularValues {m n k : ℕ} (hkm : k ≤ m) (hkn : k ≤ n)
    (A : Matrix (Fin m) (Fin n) ℝ) :
    (toEuclideanLin (partitionSquareTopLeft hkm hkn A)).singularValues =
      (toEuclideanLin A).singularValues := by
  rw [partitionSquareTopLeft_def]; exact singularValues_submatrix_equiv A _ _

/-- Partitioning `A` via `partitionSquareTopLeft` preserves the squared Frobenius norm. -/
@[simp]
theorem partitionSquareTopLeft_trace_transpose_mul_self {m n k : ℕ} (hkm : k ≤ m) (hkn : k ≤ n)
    (A : Matrix (Fin m) (Fin n) ℝ) :
    ((partitionSquareTopLeft hkm hkn A)ᵀ * partitionSquareTopLeft hkm hkn A).trace =
      (Aᵀ * A).trace := by
  rw [partitionSquareTopLeft_def]; exact trace_transpose_mul_self_submatrix_equiv A _ _

/-- The combined squared Frobenius norm of the first column blocks `(1, 1)` and `(2, 1)` of
`partitionSquareTopLeft hkm hkn A` equals `colPrefixFrobeniusSq A k hkn`. -/
theorem partitionSquareTopLeft_firstColBlock_trace {m n k : ℕ} (hkm : k ≤ m) (hkn : k ≤ n)
    (A : Matrix (Fin m) (Fin n) ℝ) :
    (((partitionSquareTopLeft hkm hkn A).toBlocks₁₁)ᵀ *
        (partitionSquareTopLeft hkm hkn A).toBlocks₁₁).trace +
      (((partitionSquareTopLeft hkm hkn A).toBlocks₂₁)ᵀ *
        (partitionSquareTopLeft hkm hkn A).toBlocks₂₁).trace = colPrefixFrobeniusSq A k hkn := by
  let em : Fin k ⊕ Fin (m - k) ≃ Fin m := finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hkm))
  rw [trace_transpose_mul_self_eq_sum_sq, trace_transpose_mul_self_eq_sum_sq,
    colPrefixFrobeniusSq_def]
  have hsum :
      ∑ i : Fin k, ∑ j : Fin k, (partitionSquareTopLeft hkm hkn A).toBlocks₁₁ i j ^ 2 +
        ∑ i : Fin (m - k), ∑ j : Fin k, (partitionSquareTopLeft hkm hkn A).toBlocks₂₁ i j ^ 2 =
      ∑ x : Fin k ⊕ Fin (m - k), ∑ j : Fin k,
        partitionSquareTopLeft hkm hkn A x (Sum.inl j) ^ 2 := by rw [Fintype.sum_sum_type]; rfl
  rw [hsum]
  calc ∑ x : Fin k ⊕ Fin (m - k), ∑ j : Fin k, partitionSquareTopLeft hkm hkn A x (Sum.inl j) ^ 2
      = ∑ x : Fin k ⊕ Fin (m - k), ∑ j : Fin k, A (em x) (Fin.castLE hkn j) ^ 2 :=
        Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun _ _ ↦ by cases x <;> rfl
    _ = ∑ i : Fin m, ∑ j : Fin k, A i (Fin.castLE hkn j) ^ 2 :=
        Equiv.sum_comp em fun i ↦ ∑ j : Fin k, A i (Fin.castLE hkn j) ^ 2
    _ = ∑ j : Fin k, ∑ i : Fin m, A i (Fin.castLE hkn j) ^ 2 := Finset.sum_comm

/-- `(1, 1)` Gram block identity: `(Bᵀ * B).toBlocks₁₁ = B₁₁ᵀ * B₁₁ + B₂₁ᵀ * B₂₁`. -/
theorem gram_toBlocks₁₁_eq {m₁ m₂ n₁ n₂ : ℕ} (B : Matrix (Fin m₁ ⊕ Fin m₂) (Fin n₁ ⊕ Fin n₂) ℝ) :
    (Bᵀ * B).toBlocks₁₁ = B.toBlocks₁₁ᵀ * B.toBlocks₁₁ + B.toBlocks₂₁ᵀ * B.toBlocks₂₁ := by
  conv_lhs => rw [← Matrix.fromBlocks_toBlocks B]
  rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.toBlocks_fromBlocks₁₁]

/-- `(2, 2)` Gram block identity: `(Bᵀ * B).toBlocks₂₂ = B₁₂ᵀ * B₁₂ + B₂₂ᵀ * B₂₂`. -/
theorem gram_toBlocks₂₂_eq {m₁ m₂ n₁ n₂ : ℕ} (B : Matrix (Fin m₁ ⊕ Fin m₂) (Fin n₁ ⊕ Fin n₂) ℝ) :
    (Bᵀ * B).toBlocks₂₂ = B.toBlocks₁₂ᵀ * B.toBlocks₁₂ + B.toBlocks₂₂ᵀ * B.toBlocks₂₂ := by
  conv_lhs => rw [← Matrix.fromBlocks_toBlocks B]
  rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.toBlocks_fromBlocks₂₂]

/-- `(1, 2)` off-diagonal Gram block identity: `(Bᵀ * B).toBlocks₁₂ = B₁₁ᵀ * B₁₂ + B₂₁ᵀ * B₂₂`. -/
theorem gram_toBlocks₁₂_eq {m₁ m₂ n₁ n₂ : ℕ} (B : Matrix (Fin m₁ ⊕ Fin m₂) (Fin n₁ ⊕ Fin n₂) ℝ) :
    (Bᵀ * B).toBlocks₁₂ = B.toBlocks₁₁ᵀ * B.toBlocks₁₂ + B.toBlocks₂₁ᵀ * B.toBlocks₂₂ := by
  conv_lhs => rw [← Matrix.fromBlocks_toBlocks B]
  rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.toBlocks_fromBlocks₁₂]

/-- First-column-block Gram trace: `((Bᵀ * B).toBlocks₁₁).trace` equals the sum of squared
Frobenius norms of `B.toBlocks₁₁` and `B.toBlocks₂₁`. -/
theorem gram_toBlocks₁₁_trace {m₁ m₂ n₁ n₂ : ℕ}
    (B : Matrix (Fin m₁ ⊕ Fin m₂) (Fin n₁ ⊕ Fin n₂) ℝ) :
    ((Bᵀ * B).toBlocks₁₁).trace =
      (B.toBlocks₁₁ᵀ * B.toBlocks₁₁).trace + (B.toBlocks₂₁ᵀ * B.toBlocks₂₁).trace := by
  rw [gram_toBlocks₁₁_eq, Matrix.trace_add]

/-- Second-column-block Gram trace: `((Bᵀ * B).toBlocks₂₂).trace` equals the sum of squared
Frobenius norms of `B.toBlocks₁₂` and `B.toBlocks₂₂`. -/
theorem gram_toBlocks₂₂_trace {m₁ m₂ n₁ n₂ : ℕ}
    (B : Matrix (Fin m₁ ⊕ Fin m₂) (Fin n₁ ⊕ Fin n₂) ℝ) :
    ((Bᵀ * B).toBlocks₂₂).trace =
      (B.toBlocks₁₂ᵀ * B.toBlocks₁₂).trace + (B.toBlocks₂₂ᵀ * B.toBlocks₂₂).trace := by
  rw [gram_toBlocks₂₂_eq, Matrix.trace_add]

/-- Diagonal-block trace conservation: the traces of the `(1, 1)` and `(2, 2)` diagonal blocks of
any partitioned square matrix sum to the total trace. -/
theorem toBlocks_trace_add {n₁ n₂ : ℕ} (G : Matrix (Fin n₁ ⊕ Fin n₂) (Fin n₁ ⊕ Fin n₂) ℝ) :
    G.toBlocks₁₁.trace + G.toBlocks₂₂.trace = G.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_sum_type, Matrix.toBlocks₁₁,
    Matrix.toBlocks₂₂, Matrix.of_apply]

/-- Four-block Frobenius norm decomposition: the squared Frobenius norm `(Bᵀ * B).trace` equals
the sum of the squared Frobenius norms of all four blocks `B₁₁`, `B₁₂`, `B₂₁`, and `B₂₂`. -/
theorem fourBlock_trace_transpose_mul_self {m₁ m₂ n₁ n₂ : ℕ}
    (B : Matrix (Fin m₁ ⊕ Fin m₂) (Fin n₁ ⊕ Fin n₂) ℝ) :
    (Bᵀ * B).trace =
      (B.toBlocks₁₁ᵀ * B.toBlocks₁₁).trace + (B.toBlocks₁₂ᵀ * B.toBlocks₁₂).trace +
        (B.toBlocks₂₁ᵀ * B.toBlocks₂₁).trace + (B.toBlocks₂₂ᵀ * B.toBlocks₂₂).trace := by
  rw [← toBlocks_trace_add (Bᵀ * B), gram_toBlocks₁₁_trace, gram_toBlocks₂₂_trace]; ring

end FrobeniusCutAndBlocks

/-! ### 3. Step 6 Initial Block Annihilation and Off-Diagonal Nondiagonality -/

section AnnihilationAndNondiagonality

/-- **Initial `(1, 2)` block annihilation**: for any partitioned matrix
`B : Matrix (Fin n₁ ⊕ Fin m₂) (Fin n₁ ⊕ Fin n₂) ℝ` with square `n₁ × n₁` upper-left block,
there exists a symmetric involutory orthogonal generalized block Householder matrix
`H ∈ Matrix.orthogonalGroup (Fin n₁ ⊕ Fin n₂) ℝ` annihilating `(B * H).toBlocks₁₂ = 0`, preserving
`((B * H)ᵀ * (B * H)).trace = (Bᵀ * B).trace`, and simplifying the off-diagonal Gram block to
`((B * H)ᵀ * (B * H)).toBlocks₁₂ = (B * H).toBlocks₂₁ᵀ * (B * H).toBlocks₂₂`. -/
theorem exists_step6_block12_annihilator {n₁ m₂ n₂ : ℕ}
    (B : Matrix (Fin n₁ ⊕ Fin m₂) (Fin n₁ ⊕ Fin n₂) ℝ) :
    let r := min n₁ n₂
    ∃ H : Matrix (Fin n₁ ⊕ Fin n₂) (Fin n₁ ⊕ Fin n₂) ℝ,
      (∃ (U : Matrix (Fin n₁) (Fin r) ℝ) (V : Matrix (Fin n₂) (Fin r) ℝ) (c s : Fin r → ℝ),
        Uᵀ * U = 1 ∧ Vᵀ * V = 1 ∧ (∀ i, 0 ≤ c i) ∧ (∀ i, 0 ≤ s i) ∧
        (∀ i, c i ^ 2 + s i ^ 2 = 1) ∧
        H = blockHouseholder U V (Matrix.diagonal c) (Matrix.diagonal s)) ∧
      H.IsSymm ∧ H * H = 1 ∧ H ∈ Matrix.orthogonalGroup (Fin n₁ ⊕ Fin n₂) ℝ ∧
      (B * H).toBlocks₁₂ = 0 ∧ ((B * H)ᵀ * (B * H)).trace = (Bᵀ * B).trace ∧
      ((B * H)ᵀ * (B * H)).toBlocks₁₂ = (B * H).toBlocks₂₁ᵀ * (B * H).toBlocks₂₂ := by
  obtain ⟨H, hwitness, hsymm, hsq, horth, hann⟩ :=
    exists_blockHouseholder_rightAnnihilator le_rfl B.toBlocks₁₁ B.toBlocks₁₂
  have hB12 : (B * H).toBlocks₁₂ = 0 := by
    simpa only [Matrix.fromBlocks_toBlocks] using hann B.toBlocks₂₁ B.toBlocks₂₂
  refine ⟨H, hwitness, hsymm, hsq, horth, hB12,
    trace_transpose_mul_self_mul_orthogonal B horth, ?_⟩
  rw [gram_toBlocks₁₂_eq, hB12, Matrix.mul_zero, zero_add]

/-- Off-diagonal **nondiagonality** of a partitioned square matrix
`G : Matrix (Fin n₁ ⊕ Fin n₂) (Fin n₁ ⊕ Fin n₂) ℝ`, defined as the nuclear norm (sum of singular
values) of its `(1, 2)` off-diagonal block `G.toBlocks₁₂`. -/
noncomputable def blockNondiagonality {n₁ n₂ : ℕ}
    (G : Matrix (Fin n₁ ⊕ Fin n₂) (Fin n₁ ⊕ Fin n₂) ℝ) : ℝ := Matrix.nuclearNorm G.toBlocks₁₂

/-- Definitional expansion of `Papers.«arxiv-0804.4305».blockNondiagonality`. -/
theorem blockNondiagonality_def {n₁ n₂ : ℕ} (G : Matrix (Fin n₁ ⊕ Fin n₂) (Fin n₁ ⊕ Fin n₂) ℝ) :
    blockNondiagonality G = Matrix.nuclearNorm G.toBlocks₁₂ := by rfl

/-- `blockNondiagonality G` equals the sum of singular values of `G.toBlocks₁₂`. -/
theorem blockNondiagonality_eq_sum_singularValues {n₁ n₂ : ℕ}
    (G : Matrix (Fin n₁ ⊕ Fin n₂) (Fin n₁ ⊕ Fin n₂) ℝ) :
    blockNondiagonality G = ∑ i : Fin n₂, G.toBlocks₁₂.toEuclideanLin.singularValues i := by
  rw [blockNondiagonality_def, Matrix.nuclearNorm_eq_sum_singularValues]
  exact Finset.sum_equiv (finCongr (Fintype.card_fin n₂)) (fun _ ↦ by simp) (fun _ _ ↦ rfl)

/-- `blockNondiagonality G` is always nonnegative. -/
theorem blockNondiagonality_nonneg {n₁ n₂ : ℕ}
    (G : Matrix (Fin n₁ ⊕ Fin n₂) (Fin n₁ ⊕ Fin n₂) ℝ) : 0 ≤ blockNondiagonality G :=
  blockNondiagonality_def G ▸ Matrix.nuclearNorm_nonneg G.toBlocks₁₂

@[simp, grind =]
theorem blockNondiagonality_eq_zero_iff {n₁ n₂ : ℕ}
    {G : Matrix (Fin n₁ ⊕ Fin n₂) (Fin n₁ ⊕ Fin n₂) ℝ} :
    blockNondiagonality G = 0 ↔ G.toBlocks₁₂ = 0 := by
  rw [blockNondiagonality_def, Matrix.nuclearNorm_eq_zero_iff]

/-- For a symmetric partitioned matrix `G`, `blockNondiagonality G = 0` holds if and only if
`G` is strictly block-diagonal (`G = fromBlocks G.toBlocks₁₁ 0 0 G.toBlocks₂₂`). -/
theorem blockNondiagonality_eq_zero_iff_fromBlocks {n₁ n₂ : ℕ}
    {G : Matrix (Fin n₁ ⊕ Fin n₂) (Fin n₁ ⊕ Fin n₂) ℝ} (hG : G.IsSymm) :
    blockNondiagonality G = 0 ↔ G = Matrix.fromBlocks G.toBlocks₁₁ 0 0 G.toBlocks₂₂ := by
  rw [blockNondiagonality_eq_zero_iff]
  refine ⟨fun h12 ↦ ?_, fun hblk ↦ ?_⟩
  · have h21 : G.toBlocks₂₁ = 0 := by
      rw [toBlocks₂₁_eq_transpose_toBlocks₁₂_of_isSymm hG, h12, Matrix.transpose_zero]
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks G]
    rw [h12, h21]
  · simpa only [Matrix.toBlocks_fromBlocks₁₂] using congrArg Matrix.toBlocks₁₂ hblk

/-- Block-diagonal orthogonal congruence leaves `blockNondiagonality` invariant. -/
theorem blockNondiagonality_conj_fromBlocks_orthogonal {n₁ n₂ : ℕ}
    (G : Matrix (Fin n₁ ⊕ Fin n₂) (Fin n₁ ⊕ Fin n₂) ℝ)
    {Q₁ : Matrix (Fin n₁) (Fin n₁) ℝ} {Q₂ : Matrix (Fin n₂) (Fin n₂) ℝ}
    (hQ₁ : Q₁ ∈ Matrix.orthogonalGroup (Fin n₁) ℝ)
    (hQ₂ : Q₂ ∈ Matrix.orthogonalGroup (Fin n₂) ℝ) :
    blockNondiagonality ((Matrix.fromBlocks Q₁ 0 0 Q₂)ᵀ * G * Matrix.fromBlocks Q₁ 0 0 Q₂) =
      blockNondiagonality G := by
  have hleft : Q₁ᵀᵀ * Q₁ᵀ = 1 := by
    rw [Matrix.transpose_transpose]; exact (Matrix.mem_orthogonalGroup_iff (Fin n₁) ℝ).mp hQ₁
  have hright : Q₂ᵀᵀ * Q₂ᵀ = 1 := by
    rw [Matrix.transpose_transpose]; exact (Matrix.mem_orthogonalGroup_iff (Fin n₂) ℝ).mp hQ₂
  have h12 : ((Matrix.fromBlocks Q₁ 0 0 Q₂)ᵀ * G * Matrix.fromBlocks Q₁ 0 0 Q₂).toBlocks₁₂ =
      Q₁ᵀ * G.toBlocks₁₂ * Q₂ := by
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks G]
    simp [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.mul_assoc]
  rw [blockNondiagonality_def, blockNondiagonality_def, h12,
    show Q₁ᵀ * G.toBlocks₁₂ * Q₂ = Q₁ᵀ * G.toBlocks₁₂ * Q₂ᵀᵀ by rw [Matrix.transpose_transpose],
    Matrix.nuclearNorm_mul_transpose_of_transpose_mul_self hright,
    Matrix.nuclearNorm_mul_left_of_transpose_mul_self hleft]

/-- Continuity of `blockNondiagonality` on partitioned square matrices. -/
theorem continuous_blockNondiagonality {n₁ n₂ : ℕ} :
    Continuous (blockNondiagonality (n₁ := n₁) (n₂ := n₂)) :=
  Matrix.continuous_nuclearNorm.comp <| continuous_matrix fun i j ↦
    show Continuous fun G : Matrix (Fin n₁ ⊕ Fin n₂) (Fin n₁ ⊕ Fin n₂) ℝ ↦
      G (Sum.inl i) (Sum.inr j) from (continuous_apply (Sum.inr j)).comp (continuous_apply _)

/-- Squared Frobenius norm of the `(1, 2)` block is bounded by `blockNondiagonality G ^ 2`. -/
theorem trace_toBlocks₁₂_le_blockNondiagonality_sq {n₁ n₂ : ℕ}
    (G : Matrix (Fin n₁ ⊕ Fin n₂) (Fin n₁ ⊕ Fin n₂) ℝ) :
    (G.toBlocks₁₂ᵀ * G.toBlocks₁₂).trace ≤ blockNondiagonality G ^ 2 := by
  open scoped Matrix.Norms.Frobenius in
  have hsq : ‖G.toBlocks₁₂‖ ^ 2 ≤ Matrix.nuclearNorm G.toBlocks₁₂ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (Matrix.frobenius_norm_le_nuclearNorm G.toBlocks₁₂) 2
  open scoped Matrix.Norms.Frobenius in
  rwa [← Matrix.frobeniusBilin_self_eq_norm_sq, Matrix.frobeniusBilin_eq_trace_transpose_mul,
    ← blockNondiagonality_def] at hsq

end AnnihilationAndNondiagonality

end Papers.arxiv_0804_4305
