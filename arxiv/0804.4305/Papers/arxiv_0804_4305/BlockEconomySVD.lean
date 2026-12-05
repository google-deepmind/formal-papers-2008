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
public import Papers.arxiv_0804_4305.BlockPartition

/-!
# Two-Block Economy SVD Slice Extraction and Residual Bounds

Formalization of Section 7 (steps 8–9 of the block-SVD algorithm) of Alvaro Francisco
Huertas-Rosero, *An Algorithm for Singular Value Decomposition of Matrices in Blocks*
(`arXiv:0804.4305v2`): two-block economy SVD right and left vertical slice extraction from the
orthogonal iteration matrix `Q`, exact column orthonormality at every finite iteration,
projected `CompactSVD` factorization, Frobenius reconstruction residual identity via the
discarded `(2, 2)` Gram block trace, Gram eigenvector residual bound via off-diagonal
nondiagonality, and exact singular-triplet recovery when `blockNondiagonality = 0`.

## Main declarations

* **Two-block right & left slices**: `Papers.«arxiv-0804.4305».blockEconomyRightSlice`,
  `Papers.«arxiv-0804.4305».blockEconomyRightSlice_def`,
  `Papers.«arxiv-0804.4305».blockEconomyRightSlice_apply_inl`,
  `Papers.«arxiv-0804.4305».blockEconomyRightSlice_apply_inr`,
  `Papers.«arxiv-0804.4305».blockEconomyRightSlice_eq_mul`,
  `Papers.«arxiv-0804.4305».blockEconomyRightSlice_transpose_mul_self`,
  `Papers.«arxiv-0804.4305».blockEconomyLeftSlice`,
  `Papers.«arxiv-0804.4305».blockEconomyLeftSlice_def`,
  `Papers.«arxiv-0804.4305».blockEconomyLeftSlice_apply_inl`,
  `Papers.«arxiv-0804.4305».blockEconomyLeftSlice_apply_inr`,
  `Papers.«arxiv-0804.4305».blockEconomyLeftSlice_eq_mul`,
  `Papers.«arxiv-0804.4305».blockEconomyLeftSlice_transpose_mul_self`.
* **Projected economy SVD & residual bounds**:
  `Papers.«arxiv-0804.4305».blockEconomySVD_proj_factorization`,
  `Papers.«arxiv-0804.4305».blockEconomySVD_isCompactSVD_proj`,
  `Papers.«arxiv-0804.4305».blockEconomySVD_frobenius_residual_sq`,
  `Papers.«arxiv-0804.4305».blockEconomySVD_frobenius_residual_sq_eq_toBlocks₂₂_trace`,
  `Papers.«arxiv-0804.4305».blockEconomySVD_gram_residual_le_nondiagonality`,
  `Papers.«arxiv-0804.4305».blockEconomySVD_exact_of_blockNondiagonality_zero`.

## Source correspondence

Corresponds to `SVD_block_algorithm.tex` (`arXiv:0804.4305v2`):
* Section 7 steps 8–9 (lines 387–389):
  `Papers.«arxiv-0804.4305».blockEconomyRightSlice`,
  `Papers.«arxiv-0804.4305».blockEconomyRightSlice_eq_mul`,
  `Papers.«arxiv-0804.4305».blockEconomyRightSlice_transpose_mul_self`,
  `Papers.«arxiv-0804.4305».blockEconomyLeftSlice`,
  `Papers.«arxiv-0804.4305».blockEconomyLeftSlice_eq_mul`,
  `Papers.«arxiv-0804.4305».blockEconomyLeftSlice_transpose_mul_self`,
  `Papers.«arxiv-0804.4305».blockEconomySVD_proj_factorization`,
  `Papers.«arxiv-0804.4305».blockEconomySVD_isCompactSVD_proj`,
  `Papers.«arxiv-0804.4305».blockEconomySVD_frobenius_residual_sq`,
  `Papers.«arxiv-0804.4305».blockEconomySVD_frobenius_residual_sq_eq_toBlocks₂₂_trace`,
  `Papers.«arxiv-0804.4305».blockEconomySVD_gram_residual_le_nondiagonality`,
  `Papers.«arxiv-0804.4305».blockEconomySVD_exact_of_blockNondiagonality_zero`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_0804_4305

open Matrix
open scoped InnerProductSpace Matrix

/-! ### Private Trace and Block-Gram Helpers -/

section Helpers

private lemma trace_transpose_mul_self_eq_sum_sq {p q : Type*} [Fintype p] [Fintype q]
    (M : Matrix p q ℝ) : (Mᵀ * M).trace = ∑ i : p, ∑ j : q, M i j ^ 2 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, ← sq]
  exact Finset.sum_comm

private lemma trace_transpose_mul_self_nonneg {p q : Type*} [Fintype p] [Fintype q]
    (M : Matrix p q ℝ) : 0 ≤ (Mᵀ * M).trace :=
  trace_transpose_mul_self_eq_sum_sq M ▸
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private lemma eq_zero_of_trace_transpose_mul_self_eq_zero {p q : Type*} [Fintype p] [Fintype q]
    {M : Matrix p q ℝ} (htr : (Mᵀ * M).trace = 0) : M = 0 := by
  rw [trace_transpose_mul_self_eq_sum_sq] at htr; ext i j
  have hi := (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦
    Finset.sum_nonneg fun b _ ↦ sq_nonneg (M a b)).mp htr i (Finset.mem_univ i)
  exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦ sq_nonneg (M i b)).mp
    hi j (Finset.mem_univ j))

private lemma reindex_isOrthonormalCols {p p' : Type*} [Fintype p] [Fintype p'] {r : ℕ}
    (ep : p' ≃ p) {W : Matrix p (Fin r) ℝ} (hW : Wᵀ * W = 1) :
    (W.submatrix ep id).IsOrthonormalCols := by
  rw [Matrix.isOrthonormalCols_iff]; ext a b
  have hab := congrFun (congrFun hW a) b
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
    Matrix.one_apply] at hab ⊢
  rwa [Equiv.sum_comp ep fun i ↦ W i a * W i b]

private lemma toBlocks₂₁_eq_transpose_toBlocks₁₂_of_isSymm {n₁ n₂ : ℕ}
    {G : Matrix (Fin n₁ ⊕ Fin n₂) (Fin n₁ ⊕ Fin n₂) ℝ} (hG : G.IsSymm) :
    G.toBlocks₂₁ = G.toBlocks₁₂ᵀ := by
  ext i j
  simpa only [Matrix.toBlocks₂₁, Matrix.toBlocks₁₂, Matrix.transpose_apply, Matrix.of_apply] using
    hG.apply (Sum.inl j) (Sum.inr i)

private lemma trace_proj_compl_mul {p : Type*} [Fintype p] [DecidableEq p] {r : ℕ}
    (S : Matrix p p ℝ) {V : Matrix p (Fin r) ℝ} (hV : Vᵀ * V = 1) :
    ((1 - V * Vᵀ)ᵀ * S * (1 - V * Vᵀ)).trace = S.trace - (Vᵀ * S * V).trace := by
  let P : Matrix p p ℝ := 1 - V * Vᵀ
  have hP_symm : Pᵀ = P := by
    simp only [P, Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul,
      Matrix.transpose_transpose]
  have hP_idem : P * P = P := by
    have hVV : (V * Vᵀ) * (V * Vᵀ) = V * Vᵀ := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc Vᵀ, hV, Matrix.one_mul]
    simp only [P, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hVV]; abel
  calc (Pᵀ * S * P).trace = (P * (S * P)).trace := by rw [hP_symm, Matrix.mul_assoc]
    _ = (S * P * P).trace := Matrix.trace_mul_comm P (S * P)
    _ = (S * (1 - V * Vᵀ)).trace := by rw [Matrix.mul_assoc, hP_idem]
    _ = S.trace - (S * V * Vᵀ).trace := by
          rw [Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub, Matrix.mul_assoc]
    _ = S.trace - (Vᵀ * S * V).trace := by
          rw [Matrix.trace_mul_comm (S * V) Vᵀ, Matrix.mul_assoc]

private lemma mul_padTop_apply {n₁ n₂ r : ℕ}
    (G : Matrix (Fin n₁ ⊕ Fin n₂) (Fin n₁ ⊕ Fin n₂) ℝ) (W₁ : Matrix (Fin n₁) (Fin r) ℝ) :
    let E : Matrix (Fin n₁ ⊕ Fin n₂) (Fin r) ℝ := Matrix.fromRows W₁ 0
    (∀ i : Fin n₁, ∀ k : Fin r, (G * E) (Sum.inl i) k = (G.toBlocks₁₁ * W₁) i k) ∧
    (∀ i : Fin n₂, ∀ k : Fin r, (G * E) (Sum.inr i) k = (G.toBlocks₂₁ * W₁) i k) := by
  intro E; refine ⟨fun i k ↦ ?_, fun i k ↦ ?_⟩ <;> rw [Matrix.mul_apply, Fintype.sum_sum_type]
  · have h0 : ∑ x : Fin n₂, G (Sum.inl i) (Sum.inr x) * E (Sum.inr x) k = 0 :=
      Finset.sum_eq_zero fun _ _ ↦ mul_zero _
    rw [h0, add_zero]; rfl
  · have h0 : ∑ x : Fin n₂, G (Sum.inr i) (Sum.inr x) * E (Sum.inr x) k = 0 :=
      Finset.sum_eq_zero fun _ _ ↦ mul_zero _
    rw [h0, add_zero]; rfl

end Helpers

/-! ### Two-Block Economy SVD Slice Extraction, Orthonormality, and Residual Bounds -/

section TwoBlockEconomySVD

/-- Right singular-vector two-block vertical slice extracted from the first block column of an
orthogonal iteration matrix `Q` and an inner factor `W₁ : Matrix (Fin n₁) (Fin r) ℝ`. -/
def blockEconomyRightSlice {n₁ n₂ r : ℕ}
    (Q : Matrix (Fin n₁ ⊕ Fin n₂) (Fin n₁ ⊕ Fin n₂) ℝ) (W₁ : Matrix (Fin n₁) (Fin r) ℝ) :
    Matrix (Fin n₁ ⊕ Fin n₂) (Fin r) ℝ :=
  Matrix.fromRows (Q.toBlocks₁₁ * W₁) (Q.toBlocks₂₁ * W₁)

/-- Definitional expansion of `Papers.«arxiv-0804.4305».blockEconomyRightSlice`. -/
theorem blockEconomyRightSlice_def {n₁ n₂ r : ℕ}
    (Q : Matrix (Fin n₁ ⊕ Fin n₂) (Fin n₁ ⊕ Fin n₂) ℝ) (W₁ : Matrix (Fin n₁) (Fin r) ℝ) :
    blockEconomyRightSlice Q W₁ =
      Matrix.fromRows (Q.toBlocks₁₁ * W₁) (Q.toBlocks₂₁ * W₁) := by rfl

@[simp, grind =]
theorem blockEconomyRightSlice_apply_inl {n₁ n₂ r : ℕ}
    (Q : Matrix (Fin n₁ ⊕ Fin n₂) (Fin n₁ ⊕ Fin n₂) ℝ) (W₁ : Matrix (Fin n₁) (Fin r) ℝ)
    (i : Fin n₁) (k : Fin r) :
    blockEconomyRightSlice Q W₁ (Sum.inl i) k = (Q.toBlocks₁₁ * W₁) i k := by rfl

@[simp, grind =]
theorem blockEconomyRightSlice_apply_inr {n₁ n₂ r : ℕ}
    (Q : Matrix (Fin n₁ ⊕ Fin n₂) (Fin n₁ ⊕ Fin n₂) ℝ) (W₁ : Matrix (Fin n₁) (Fin r) ℝ)
    (i : Fin n₂) (k : Fin r) :
    blockEconomyRightSlice Q W₁ (Sum.inr i) k = (Q.toBlocks₂₁ * W₁) i k := by rfl

/-- Full-matrix product representation
`blockEconomyRightSlice Q W₁ = Q * Matrix.fromRows W₁ 0`. -/
theorem blockEconomyRightSlice_eq_mul {n₁ n₂ r : ℕ}
    (Q : Matrix (Fin n₁ ⊕ Fin n₂) (Fin n₁ ⊕ Fin n₂) ℝ) (W₁ : Matrix (Fin n₁) (Fin r) ℝ) :
    blockEconomyRightSlice Q W₁ = Q * Matrix.fromRows W₁ 0 := by
  let E : Matrix (Fin n₁ ⊕ Fin n₂) (Fin r) ℝ := Matrix.fromRows W₁ 0
  change blockEconomyRightSlice Q W₁ = Q * E; ext (i | i) k
  · exact ((mul_padTop_apply Q W₁).1 i k).symm
  · exact ((mul_padTop_apply Q W₁).2 i k).symm

/-- **Exact column orthonormality of `blockEconomyRightSlice`**: whenever `Q` is orthogonal and
`W₁ᵀ * W₁ = 1`, the extracted right two-block vertical slice has orthonormal columns. -/
theorem blockEconomyRightSlice_transpose_mul_self {n₁ n₂ r : ℕ}
    {Q : Matrix (Fin n₁ ⊕ Fin n₂) (Fin n₁ ⊕ Fin n₂) ℝ} {W₁ : Matrix (Fin n₁) (Fin r) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin n₁ ⊕ Fin n₂) ℝ) (hW₁ : W₁ᵀ * W₁ = 1) :
    (blockEconomyRightSlice Q W₁)ᵀ * blockEconomyRightSlice Q W₁ = 1 := by
  let E : Matrix (Fin n₁ ⊕ Fin n₂) (Fin r) ℝ := Matrix.fromRows W₁ 0
  have hEE : Eᵀ * E = 1 := by
    ext a b; rw [Matrix.mul_apply, Fintype.sum_sum_type]
    have h0 : ∑ x : Fin n₂, Eᵀ a (Sum.inr x) * E (Sum.inr x) b = 0 :=
      Finset.sum_eq_zero fun _ _ ↦ mul_zero _
    rw [h0, add_zero]; exact congrFun (congrFun hW₁ a) b
  calc (blockEconomyRightSlice Q W₁)ᵀ * blockEconomyRightSlice Q W₁
      = Eᵀ * (Qᵀ * Q) * E := by
        rw [blockEconomyRightSlice_eq_mul, Matrix.transpose_mul]; simp only [E, Matrix.mul_assoc]
    _ = 1 := by rw [(Matrix.mem_orthogonalGroup_iff' _ ℝ).mp hQ, Matrix.mul_one, hEE]

/-- Left singular-vector two-block vertical slice computed purely blockwise from `A`, `Q`,
`W₁`, and positive diagonal weights `d` via `(√(d i))⁻¹`. -/
noncomputable def blockEconomyLeftSlice {m₁ m₂ n₁ n₂ r : ℕ}
    (A : Matrix (Fin m₁ ⊕ Fin m₂) (Fin n₁ ⊕ Fin n₂) ℝ)
    (Q : Matrix (Fin n₁ ⊕ Fin n₂) (Fin n₁ ⊕ Fin n₂) ℝ)
    (W₁ : Matrix (Fin n₁) (Fin r) ℝ) (d : Fin r → ℝ) : Matrix (Fin m₁ ⊕ Fin m₂) (Fin r) ℝ :=
  Matrix.fromRows
    ((A.toBlocks₁₁ * (Q.toBlocks₁₁ * W₁) + A.toBlocks₁₂ * (Q.toBlocks₂₁ * W₁)) *
      Matrix.diagonal (fun i ↦ (Real.sqrt (d i))⁻¹))
    ((A.toBlocks₂₁ * (Q.toBlocks₁₁ * W₁) + A.toBlocks₂₂ * (Q.toBlocks₂₁ * W₁)) *
      Matrix.diagonal (fun i ↦ (Real.sqrt (d i))⁻¹))

/-- Definitional expansion of `Papers.«arxiv-0804.4305».blockEconomyLeftSlice`. -/
theorem blockEconomyLeftSlice_def {m₁ m₂ n₁ n₂ r : ℕ}
    (A : Matrix (Fin m₁ ⊕ Fin m₂) (Fin n₁ ⊕ Fin n₂) ℝ)
    (Q : Matrix (Fin n₁ ⊕ Fin n₂) (Fin n₁ ⊕ Fin n₂) ℝ)
    (W₁ : Matrix (Fin n₁) (Fin r) ℝ) (d : Fin r → ℝ) :
    blockEconomyLeftSlice A Q W₁ d = Matrix.fromRows
      ((A.toBlocks₁₁ * (Q.toBlocks₁₁ * W₁) + A.toBlocks₁₂ * (Q.toBlocks₂₁ * W₁)) *
        Matrix.diagonal (fun i ↦ (Real.sqrt (d i))⁻¹))
      ((A.toBlocks₂₁ * (Q.toBlocks₁₁ * W₁) + A.toBlocks₂₂ * (Q.toBlocks₂₁ * W₁)) *
        Matrix.diagonal (fun i ↦ (Real.sqrt (d i))⁻¹)) := by rfl

@[simp, grind =]
theorem blockEconomyLeftSlice_apply_inl {m₁ m₂ n₁ n₂ r : ℕ}
    (A : Matrix (Fin m₁ ⊕ Fin m₂) (Fin n₁ ⊕ Fin n₂) ℝ)
    (Q : Matrix (Fin n₁ ⊕ Fin n₂) (Fin n₁ ⊕ Fin n₂) ℝ)
    (W₁ : Matrix (Fin n₁) (Fin r) ℝ) (d : Fin r → ℝ) (i : Fin m₁) (k : Fin r) :
    blockEconomyLeftSlice A Q W₁ d (Sum.inl i) k =
      (A.toBlocks₁₁ * (Q.toBlocks₁₁ * W₁) + A.toBlocks₁₂ * (Q.toBlocks₂₁ * W₁)) i k *
        (Real.sqrt (d k))⁻¹ := by
  rw [blockEconomyLeftSlice_def]; exact Matrix.mul_diagonal _ _ i k

@[simp, grind =]
theorem blockEconomyLeftSlice_apply_inr {m₁ m₂ n₁ n₂ r : ℕ}
    (A : Matrix (Fin m₁ ⊕ Fin m₂) (Fin n₁ ⊕ Fin n₂) ℝ)
    (Q : Matrix (Fin n₁ ⊕ Fin n₂) (Fin n₁ ⊕ Fin n₂) ℝ)
    (W₁ : Matrix (Fin n₁) (Fin r) ℝ) (d : Fin r → ℝ) (i : Fin m₂) (k : Fin r) :
    blockEconomyLeftSlice A Q W₁ d (Sum.inr i) k =
      (A.toBlocks₂₁ * (Q.toBlocks₁₁ * W₁) + A.toBlocks₂₂ * (Q.toBlocks₂₁ * W₁)) i k *
        (Real.sqrt (d k))⁻¹ := by
  rw [blockEconomyLeftSlice_def]; exact Matrix.mul_diagonal _ _ i k

/-- Equivalence between the blockwise formula `blockEconomyLeftSlice A Q W₁ d` and the full
matrix product `A * blockEconomyRightSlice Q W₁ * diagonal (fun i ↦ (√(d i))⁻¹)`. -/
theorem blockEconomyLeftSlice_eq_mul {m₁ m₂ n₁ n₂ r : ℕ}
    (A : Matrix (Fin m₁ ⊕ Fin m₂) (Fin n₁ ⊕ Fin n₂) ℝ)
    (Q : Matrix (Fin n₁ ⊕ Fin n₂) (Fin n₁ ⊕ Fin n₂) ℝ)
    (W₁ : Matrix (Fin n₁) (Fin r) ℝ) (d : Fin r → ℝ) :
    blockEconomyLeftSlice A Q W₁ d =
      A * blockEconomyRightSlice Q W₁ * Matrix.diagonal (fun i ↦ (Real.sqrt (d i))⁻¹) := by
  ext (i | i) k <;>
    · simp only [blockEconomyLeftSlice_apply_inl, blockEconomyLeftSlice_apply_inr,
        Matrix.mul_diagonal]
      congr 1
      rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Matrix.mul_apply,
        Fintype.sum_sum_type]; rfl

private lemma rightSlice_gram_eq_toBlocks₁₁ {m₁ m₂ n₁ n₂ r : ℕ}
    (A : Matrix (Fin m₁ ⊕ Fin m₂) (Fin n₁ ⊕ Fin n₂) ℝ)
    (Q : Matrix (Fin n₁ ⊕ Fin n₂) (Fin n₁ ⊕ Fin n₂) ℝ) (W₁ : Matrix (Fin n₁) (Fin r) ℝ) :
    (blockEconomyRightSlice Q W₁)ᵀ * (Aᵀ * A) * blockEconomyRightSlice Q W₁ =
      W₁ᵀ * (Qᵀ * (Aᵀ * A) * Q).toBlocks₁₁ * W₁ := by
  let E : Matrix (Fin n₁ ⊕ Fin n₂) (Fin r) ℝ := Matrix.fromRows W₁ 0
  let G : Matrix (Fin n₁ ⊕ Fin n₂) (Fin n₁ ⊕ Fin n₂) ℝ := Qᵀ * (Aᵀ * A) * Q
  have hGE : Eᵀ * (G * E) = W₁ᵀ * (G.toBlocks₁₁ * W₁) := by
    ext a b; rw [Matrix.mul_apply, Fintype.sum_sum_type]
    have h0 : ∑ x : Fin n₂, Eᵀ a (Sum.inr x) * (G * E) (Sum.inr x) b = 0 :=
      Finset.sum_eq_zero fun _ _ ↦ zero_mul _
    rw [h0, add_zero, Matrix.mul_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : (G * E) (Sum.inl i) b = (G.toBlocks₁₁ * W₁) i b := (mul_padTop_apply G W₁).1 i b
    rw [hi]; rfl
  calc (blockEconomyRightSlice Q W₁)ᵀ * (Aᵀ * A) * blockEconomyRightSlice Q W₁
      = Eᵀ * (G * E) := by
        rw [blockEconomyRightSlice_eq_mul, Matrix.transpose_mul]
        simp only [E, G, Matrix.mul_assoc]
    _ = W₁ᵀ * G.toBlocks₁₁ * W₁ := by rw [hGE, Matrix.mul_assoc]

/-- **Exact column orthonormality of `blockEconomyLeftSlice` at every finite iteration**:
whenever `W₁ᵀ * (Qᵀ * (Aᵀ * A) * Q).toBlocks₁₁ * W₁ = diagonal d` with `∀ i, 0 < d i`, the left
two-block vertical slice satisfies
`(blockEconomyLeftSlice A Q W₁ d)ᵀ * blockEconomyLeftSlice A Q W₁ d = 1` even when
`(Qᵀ * (Aᵀ * A) * Q).toBlocks₁₂ ≠ 0`. -/
theorem blockEconomyLeftSlice_transpose_mul_self {m₁ m₂ n₁ n₂ r : ℕ}
    {A : Matrix (Fin m₁ ⊕ Fin m₂) (Fin n₁ ⊕ Fin n₂) ℝ}
    {Q : Matrix (Fin n₁ ⊕ Fin n₂) (Fin n₁ ⊕ Fin n₂) ℝ}
    {W₁ : Matrix (Fin n₁) (Fin r) ℝ} {d : Fin r → ℝ} (hd : ∀ i, 0 < d i)
    (hG₁₁ : W₁ᵀ * (Qᵀ * (Aᵀ * A) * Q).toBlocks₁₁ * W₁ = Matrix.diagonal d) :
    (blockEconomyLeftSlice A Q W₁ d)ᵀ * blockEconomyLeftSlice A Q W₁ d = 1 := by
  let w : Fin r → ℝ := fun i ↦ (Real.sqrt (d i))⁻¹
  let V := blockEconomyRightSlice Q W₁
  calc (blockEconomyLeftSlice A Q W₁ d)ᵀ * blockEconomyLeftSlice A Q W₁ d
      = Matrix.diagonal w * (Vᵀ * (Aᵀ * A) * V) * Matrix.diagonal w := by
        rw [blockEconomyLeftSlice_eq_mul]
        simp only [V, w, Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc]
    _ = Matrix.diagonal (fun i ↦ w i * d i * w i) := by
        rw [rightSlice_gram_eq_toBlocks₁₁, hG₁₁, Matrix.diagonal_mul_diagonal,
          Matrix.diagonal_mul_diagonal]
    _ = 1 := by
        rw [← Matrix.diagonal_one]; congr 1; funext i
        have hs_ne : Real.sqrt (d i) ≠ 0 := (Real.sqrt_pos.mpr (hd i)).ne'
        dsimp [w]; field_simp [hs_ne]; exact (Real.sq_sqrt (hd i).le).symm

/-- **Projected subspace SVD factorization**: for `∀ i, 0 < d i`, the rank-`r` two-block economy
product `U_slice * diagonal (√d) * V_sliceᵀ` equals the exact orthogonal projection
`A * V_slice * V_sliceᵀ` of `A` onto the column space of `V_slice`. -/
theorem blockEconomySVD_proj_factorization {m₁ m₂ n₁ n₂ r : ℕ}
    (A : Matrix (Fin m₁ ⊕ Fin m₂) (Fin n₁ ⊕ Fin n₂) ℝ)
    (Q : Matrix (Fin n₁ ⊕ Fin n₂) (Fin n₁ ⊕ Fin n₂) ℝ)
    (W₁ : Matrix (Fin n₁) (Fin r) ℝ) {d : Fin r → ℝ} (hd : ∀ i, 0 < d i) :
    blockEconomyLeftSlice A Q W₁ d * Matrix.diagonal (fun i ↦ Real.sqrt (d i)) *
        (blockEconomyRightSlice Q W₁)ᵀ =
      A * blockEconomyRightSlice Q W₁ * (blockEconomyRightSlice Q W₁)ᵀ := by
  have hdiag : Matrix.diagonal (fun i ↦ (Real.sqrt (d i))⁻¹) *
      Matrix.diagonal (fun i ↦ Real.sqrt (d i)) = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; funext i; exact inv_mul_cancel₀ (Real.sqrt_pos.mpr (hd i)).ne'
  rw [blockEconomyLeftSlice_eq_mul, Matrix.mul_assoc (A * blockEconomyRightSlice Q W₁), hdiag,
    Matrix.mul_one]

/-- Reindexed `CompactSVD.IsCompactSVD` bridge onto `Fin (m₁ + m₂) × Fin (n₁ + n₂)`: the
reindexed two-block slices `(U_slice, √d, V_slice)` form an exact compact SVD of the projected
matrix `(A * V_slice * V_sliceᵀ).submatrix finSumFinEquiv.symm finSumFinEquiv.symm`. -/
theorem blockEconomySVD_isCompactSVD_proj {m₁ m₂ n₁ n₂ r : ℕ}
    {A : Matrix (Fin m₁ ⊕ Fin m₂) (Fin n₁ ⊕ Fin n₂) ℝ}
    {Q : Matrix (Fin n₁ ⊕ Fin n₂) (Fin n₁ ⊕ Fin n₂) ℝ}
    {W₁ : Matrix (Fin n₁) (Fin r) ℝ} {d : Fin r → ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin n₁ ⊕ Fin n₂) ℝ)
    (hW₁ : W₁ᵀ * W₁ = 1) (hd : ∀ i, 0 < d i)
    (hG₁₁ : W₁ᵀ * (Qᵀ * (Aᵀ * A) * Q).toBlocks₁₁ * W₁ = Matrix.diagonal d) :
    let U := (blockEconomyLeftSlice A Q W₁ d).submatrix finSumFinEquiv.symm id
    let V := (blockEconomyRightSlice Q W₁).submatrix finSumFinEquiv.symm id
    ({ U := U, s := fun i ↦ Real.sqrt (d i), V := V } :
      CompactSVD (m₁ + m₂) (n₁ + n₂) r).IsCompactSVD
      ((A * blockEconomyRightSlice Q W₁ * (blockEconomyRightSlice Q W₁)ᵀ).submatrix
        finSumFinEquiv.symm finSumFinEquiv.symm) := by
  intro U V; rw [CompactSVD.isCompactSVD_def, CompactSVD.eval_def]
  refine ⟨reindex_isOrthonormalCols _ (blockEconomyLeftSlice_transpose_mul_self hd hG₁₁),
    reindex_isOrthonormalCols _ (blockEconomyRightSlice_transpose_mul_self hQ hW₁),
    fun i ↦ Real.sqrt_nonneg (d i), ?_⟩
  rw [← blockEconomySVD_proj_factorization A Q W₁ hd]; ext i j; simp [U, V, Matrix.mul_apply]

/-- **Exact squared Frobenius reconstruction residual**: at any finite iteration with orthogonal
`Q`, `W₁ᵀ * W₁ = 1`, `∀ i, 0 < d i`, and
`W₁ᵀ * (Qᵀ * (Aᵀ * A) * Q).toBlocks₁₁ * W₁ = diagonal d`, the squared Frobenius error of
`U_slice * diagonal (√d) * V_sliceᵀ` equals `(Aᵀ * A).trace - ∑ i, d i`. -/
theorem blockEconomySVD_frobenius_residual_sq {m₁ m₂ n₁ n₂ r : ℕ}
    {A : Matrix (Fin m₁ ⊕ Fin m₂) (Fin n₁ ⊕ Fin n₂) ℝ}
    {Q : Matrix (Fin n₁ ⊕ Fin n₂) (Fin n₁ ⊕ Fin n₂) ℝ}
    {W₁ : Matrix (Fin n₁) (Fin r) ℝ} {d : Fin r → ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin n₁ ⊕ Fin n₂) ℝ)
    (hW₁ : W₁ᵀ * W₁ = 1) (hd : ∀ i, 0 < d i)
    (hG₁₁ : W₁ᵀ * (Qᵀ * (Aᵀ * A) * Q).toBlocks₁₁ * W₁ = Matrix.diagonal d) :
    let U := blockEconomyLeftSlice A Q W₁ d
    let V := blockEconomyRightSlice Q W₁
    let R := A - U * Matrix.diagonal (fun i ↦ Real.sqrt (d i)) * Vᵀ
    (Rᵀ * R).trace = (Aᵀ * A).trace - ∑ i : Fin r, d i := by
  intro U V R
  have hVV : Vᵀ * V = 1 := blockEconomyRightSlice_transpose_mul_self hQ hW₁
  have hR_eq : R = A * (1 - V * Vᵀ) := by
    dsimp [R, U, V]
    rw [blockEconomySVD_proj_factorization A Q W₁ hd, Matrix.mul_sub, Matrix.mul_one,
      Matrix.mul_assoc]
  calc (Rᵀ * R).trace = ((1 - V * Vᵀ)ᵀ * (Aᵀ * A) * (1 - V * Vᵀ)).trace := by
        rw [hR_eq]; simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = (Aᵀ * A).trace - (Vᵀ * (Aᵀ * A) * V).trace := trace_proj_compl_mul (Aᵀ * A) hVV
    _ = (Aᵀ * A).trace - ∑ i : Fin r, d i := by
        dsimp [V]; rw [rightSlice_gram_eq_toBlocks₁₁, hG₁₁, Matrix.trace_diagonal]

/-- When `(Qᵀ * (Aᵀ * A) * Q).toBlocks₁₁ = W₁ * diagonal d * W₁ᵀ`, the squared Frobenius
reconstruction residual equals the discarded `(2, 2)` Gram block trace
`((Qᵀ * (Aᵀ * A) * Q).toBlocks₂₂).trace` and equivalently
`(Aᵀ * A).trace - ((Qᵀ * (Aᵀ * A) * Q).toBlocks₁₁).trace`. -/
theorem blockEconomySVD_frobenius_residual_sq_eq_toBlocks₂₂_trace {m₁ m₂ n₁ n₂ r : ℕ}
    {A : Matrix (Fin m₁ ⊕ Fin m₂) (Fin n₁ ⊕ Fin n₂) ℝ}
    {Q : Matrix (Fin n₁ ⊕ Fin n₂) (Fin n₁ ⊕ Fin n₂) ℝ}
    {W₁ : Matrix (Fin n₁) (Fin r) ℝ} {d : Fin r → ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin n₁ ⊕ Fin n₂) ℝ)
    (hW₁ : W₁ᵀ * W₁ = 1) (hd : ∀ i, 0 < d i)
    (hG₁₁_full : (Qᵀ * (Aᵀ * A) * Q).toBlocks₁₁ = W₁ * Matrix.diagonal d * W₁ᵀ) :
    let U := blockEconomyLeftSlice A Q W₁ d
    let V := blockEconomyRightSlice Q W₁
    let R := A - U * Matrix.diagonal (fun i ↦ Real.sqrt (d i)) * Vᵀ
    (Rᵀ * R).trace = ((Qᵀ * (Aᵀ * A) * Q).toBlocks₂₂).trace ∧
      (Rᵀ * R).trace = (Aᵀ * A).trace - ((Qᵀ * (Aᵀ * A) * Q).toBlocks₁₁).trace := by
  intro U V R
  have hG₁₁ : W₁ᵀ * (Qᵀ * (Aᵀ * A) * Q).toBlocks₁₁ * W₁ = Matrix.diagonal d := by
    rw [hG₁₁_full]
    calc W₁ᵀ * (W₁ * Matrix.diagonal d * W₁ᵀ) * W₁
        = (W₁ᵀ * W₁) * Matrix.diagonal d * (W₁ᵀ * W₁) := by simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal d := by rw [hW₁, Matrix.one_mul, Matrix.mul_one]
  have htr_G₁₁ : ((Qᵀ * (Aᵀ * A) * Q).toBlocks₁₁).trace = ∑ i : Fin r, d i := by
    rw [hG₁₁_full, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hW₁, Matrix.one_mul,
      Matrix.trace_diagonal]
  have hQ_tr : (Qᵀ * (Aᵀ * A) * Q).trace = (Aᵀ * A).trace := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      (Matrix.mem_orthogonalGroup_iff _ ℝ).mp hQ, Matrix.one_mul]
  have hcons := toBlocks_trace_add (Qᵀ * (Aᵀ * A) * Q)
  have hres := blockEconomySVD_frobenius_residual_sq hQ hW₁ hd hG₁₁
  dsimp [U, V, R] at hres ⊢; rw [hres, ← htr_G₁₁]
  exact ⟨by linarith [hcons, hQ_tr], rfl⟩

private lemma gram_mul_rightSlice_sub_eq {m₁ m₂ n₁ n₂ r : ℕ}
    {A : Matrix (Fin m₁ ⊕ Fin m₂) (Fin n₁ ⊕ Fin n₂) ℝ}
    {Q : Matrix (Fin n₁ ⊕ Fin n₂) (Fin n₁ ⊕ Fin n₂) ℝ}
    {W₁ : Matrix (Fin n₁) (Fin r) ℝ} {d : Fin r → ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin n₁ ⊕ Fin n₂) ℝ) (hW₁ : W₁ᵀ * W₁ = 1)
    (hG₁₁_full : (Qᵀ * (Aᵀ * A) * Q).toBlocks₁₁ = W₁ * Matrix.diagonal d * W₁ᵀ) :
    (Aᵀ * A) * blockEconomyRightSlice Q W₁ -
        blockEconomyRightSlice Q W₁ * Matrix.diagonal d =
      Q * Matrix.fromRows 0 (((Qᵀ * (Aᵀ * A) * Q).toBlocks₁₂)ᵀ * W₁) := by
  let G := Qᵀ * (Aᵀ * A) * Q
  let E : Matrix (Fin n₁ ⊕ Fin n₂) (Fin r) ℝ := Matrix.fromRows W₁ 0
  have hG_symm : G.IsSymm := by
    dsimp [G]; rw [Matrix.IsSymm]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  have hG21 := toBlocks₂₁_eq_transpose_toBlocks₁₂_of_isSymm hG_symm
  have h11_mul : G.toBlocks₁₁ * W₁ = W₁ * Matrix.diagonal d := by
    rw [hG₁₁_full, Matrix.mul_assoc, hW₁, Matrix.mul_one]
  have hGE : G * E - E * Matrix.diagonal d = Matrix.fromRows 0 (G.toBlocks₁₂ᵀ * W₁) := by
    ext (i | i) k
    · change (G * E) (Sum.inl i) k - (E * Matrix.diagonal d) (Sum.inl i) k = 0
      have hEd : (E * Matrix.diagonal d) (Sum.inl i) k = (W₁ * Matrix.diagonal d) i k := by
        rw [Matrix.mul_diagonal, Matrix.mul_diagonal]; rfl
      rw [(mul_padTop_apply G W₁).1 i k, hEd, h11_mul, sub_self]
    · change (G * E) (Sum.inr i) k - (E * Matrix.diagonal d) (Sum.inr i) k =
        (G.toBlocks₁₂ᵀ * W₁) i k
      have hEd : (E * Matrix.diagonal d) (Sum.inr i) k = 0 := by
        rw [Matrix.mul_diagonal]; exact zero_mul _
      rw [(mul_padTop_apply G W₁).2 i k, hEd, sub_zero, hG21]
  have hAQ : (Aᵀ * A) * Q = Q * G := by
    dsimp [G]; rw [← Matrix.mul_assoc Q, ← Matrix.mul_assoc Q,
      (Matrix.mem_orthogonalGroup_iff _ ℝ).mp hQ, Matrix.one_mul]
  calc (Aᵀ * A) * blockEconomyRightSlice Q W₁ -
          blockEconomyRightSlice Q W₁ * Matrix.diagonal d
      = (Aᵀ * A) * (Q * E) - (Q * E) * Matrix.diagonal d := by rw [blockEconomyRightSlice_eq_mul]
    _ = Q * (G * E - E * Matrix.diagonal d) := by
        rw [← Matrix.mul_assoc (Aᵀ * A) Q E, hAQ, Matrix.mul_sub]; simp only [Matrix.mul_assoc]
    _ = Q * Matrix.fromRows 0 (G.toBlocks₁₂ᵀ * W₁) := by rw [hGE]

/-- **Gram eigenvector residual bound via nondiagonality**: when
`(Qᵀ * (Aᵀ * A) * Q).toBlocks₁₁ = W₁ * diagonal d * W₁ᵀ` (`Q` orthogonal, `W₁ᵀ * W₁ = 1`),
the squared Frobenius norm of the Gram eigenvector residual
`(Aᵀ * A) * V_slice - V_slice * diagonal d` is bounded by
`blockNondiagonality (Qᵀ * (Aᵀ * A) * Q) ^ 2`. -/
theorem blockEconomySVD_gram_residual_le_nondiagonality {m₁ m₂ n₁ n₂ r : ℕ}
    {A : Matrix (Fin m₁ ⊕ Fin m₂) (Fin n₁ ⊕ Fin n₂) ℝ}
    {Q : Matrix (Fin n₁ ⊕ Fin n₂) (Fin n₁ ⊕ Fin n₂) ℝ}
    {W₁ : Matrix (Fin n₁) (Fin r) ℝ} {d : Fin r → ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin n₁ ⊕ Fin n₂) ℝ) (hW₁ : W₁ᵀ * W₁ = 1)
    (hG₁₁_full : (Qᵀ * (Aᵀ * A) * Q).toBlocks₁₁ = W₁ * Matrix.diagonal d * W₁ᵀ) :
    let V := blockEconomyRightSlice Q W₁
    let E_gram := (Aᵀ * A) * V - V * Matrix.diagonal d
    (E_gramᵀ * E_gram).trace ≤ blockNondiagonality (Qᵀ * (Aᵀ * A) * Q) ^ 2 := by
  intro V E_gram
  let G := Qᵀ * (Aᵀ * A) * Q
  let M : Matrix (Fin n₁ ⊕ Fin n₂) (Fin r) ℝ := Matrix.fromRows 0 (G.toBlocks₁₂ᵀ * W₁)
  have hE_eq : E_gram = Q * M := gram_mul_rightSlice_sub_eq hQ hW₁ hG₁₁_full
  have htr_eq :
      (E_gramᵀ * E_gram).trace = ((G.toBlocks₁₂ᵀ * W₁)ᵀ * (G.toBlocks₁₂ᵀ * W₁)).trace := by
    have hQM : (E_gramᵀ * E_gram).trace = (Mᵀ * M).trace := by
      rw [hE_eq, Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Qᵀ,
        (Matrix.mem_orthogonalGroup_iff' _ ℝ).mp hQ, Matrix.one_mul]
    rw [hQM, trace_transpose_mul_self_eq_sum_sq, trace_transpose_mul_self_eq_sum_sq,
      Fintype.sum_sum_type]
    have htop : ∑ x : Fin n₁, ∑ j : Fin r, M (Sum.inl x) j ^ 2 = 0 :=
      Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by change (0 : ℝ) ^ 2 = 0; ring
    rw [htop, zero_add]; rfl
  have hle_B : ((G.toBlocks₁₂ᵀ * W₁)ᵀ * (G.toBlocks₁₂ᵀ * W₁)).trace ≤
      (G.toBlocks₁₂ᵀ * G.toBlocks₁₂).trace := by
    have hdiff_nn := trace_transpose_mul_self_nonneg (G.toBlocks₁₂ᵀ * (1 - W₁ * W₁ᵀ))
    have hdiff_eq :
        ((G.toBlocks₁₂ᵀ * (1 - W₁ * W₁ᵀ))ᵀ *
            (G.toBlocks₁₂ᵀ * (1 - W₁ * W₁ᵀ))).trace =
          (G.toBlocks₁₂ᵀ * G.toBlocks₁₂).trace -
            ((G.toBlocks₁₂ᵀ * W₁)ᵀ * (G.toBlocks₁₂ᵀ * W₁)).trace := by
      calc ((G.toBlocks₁₂ᵀ * (1 - W₁ * W₁ᵀ))ᵀ *
              (G.toBlocks₁₂ᵀ * (1 - W₁ * W₁ᵀ))).trace
          = ((1 - W₁ * W₁ᵀ)ᵀ * (G.toBlocks₁₂ * G.toBlocks₁₂ᵀ) * (1 - W₁ * W₁ᵀ)).trace := by
            simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
        _ = (G.toBlocks₁₂ * G.toBlocks₁₂ᵀ).trace -
              (W₁ᵀ * (G.toBlocks₁₂ * G.toBlocks₁₂ᵀ) * W₁).trace :=
            trace_proj_compl_mul (G.toBlocks₁₂ * G.toBlocks₁₂ᵀ) hW₁
        _ = (G.toBlocks₁₂ᵀ * G.toBlocks₁₂).trace -
              ((G.toBlocks₁₂ᵀ * W₁)ᵀ * (G.toBlocks₁₂ᵀ * W₁)).trace := by
            rw [Matrix.trace_mul_comm G.toBlocks₁₂ G.toBlocks₁₂ᵀ]; congr 1
            simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    linarith
  exact (htr_eq.trans_le hle_B).trans (trace_toBlocks₁₂_le_blockNondiagonality_sq G)

/-- **Exact singular triplet and full recovery at zero nondiagonality**: when
`(Qᵀ * (Aᵀ * A) * Q).toBlocks₁₁ = W₁ * diagonal d * W₁ᵀ` and
`blockNondiagonality (Qᵀ * (Aᵀ * A) * Q) = 0`, every column of `(U_slice, V_slice)` is an exact
singular vector pair of `A` with singular value `√(d i)`, and if furthermore
`(Qᵀ * (Aᵀ * A) * Q).toBlocks₂₂ = 0`, then `U_slice * diagonal (√d) * V_sliceᵀ = A`. -/
theorem blockEconomySVD_exact_of_blockNondiagonality_zero {m₁ m₂ n₁ n₂ r : ℕ}
    {A : Matrix (Fin m₁ ⊕ Fin m₂) (Fin n₁ ⊕ Fin n₂) ℝ}
    {Q : Matrix (Fin n₁ ⊕ Fin n₂) (Fin n₁ ⊕ Fin n₂) ℝ}
    {W₁ : Matrix (Fin n₁) (Fin r) ℝ} {d : Fin r → ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin n₁ ⊕ Fin n₂) ℝ)
    (hW₁ : W₁ᵀ * W₁ = 1) (hd : ∀ i, 0 < d i)
    (hG₁₁_full : (Qᵀ * (Aᵀ * A) * Q).toBlocks₁₁ = W₁ * Matrix.diagonal d * W₁ᵀ)
    (hnondiag : blockNondiagonality (Qᵀ * (Aᵀ * A) * Q) = 0) :
    let U := blockEconomyLeftSlice A Q W₁ d
    let V := blockEconomyRightSlice Q W₁
    (Aᵀ * A) * V = V * Matrix.diagonal d ∧
      A * V = U * Matrix.diagonal (fun i ↦ Real.sqrt (d i)) ∧
      Aᵀ * U = V * Matrix.diagonal (fun i ↦ Real.sqrt (d i)) ∧
      ((Qᵀ * (Aᵀ * A) * Q).toBlocks₂₂ = 0 →
        U * Matrix.diagonal (fun i ↦ Real.sqrt (d i)) * Vᵀ = A) := by
  intro U V
  have hgram_le := blockEconomySVD_gram_residual_le_nondiagonality hQ hW₁ hG₁₁_full
  rw [hnondiag, zero_pow two_ne_zero] at hgram_le
  have hgram_eq : (Aᵀ * A) * V = V * Matrix.diagonal d :=
    sub_eq_zero.mp (eq_zero_of_trace_transpose_mul_self_eq_zero
      (le_antisymm hgram_le (trace_transpose_mul_self_nonneg _)))
  have hdiag_mul : Matrix.diagonal (fun i ↦ (Real.sqrt (d i))⁻¹) *
      Matrix.diagonal (fun i ↦ Real.sqrt (d i)) = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; funext i; exact inv_mul_cancel₀ (Real.sqrt_pos.mpr (hd i)).ne'
  have hAV : A * V = U * Matrix.diagonal (fun i ↦ Real.sqrt (d i)) := by
    dsimp [U, V]
    rw [blockEconomyLeftSlice_eq_mul, Matrix.mul_assoc (A * blockEconomyRightSlice Q W₁),
      hdiag_mul, Matrix.mul_one]
  have hAtU : Aᵀ * U = V * Matrix.diagonal (fun i ↦ Real.sqrt (d i)) := by
    have hd_inv : Matrix.diagonal d * Matrix.diagonal (fun i ↦ (Real.sqrt (d i))⁻¹) =
        Matrix.diagonal (fun i ↦ Real.sqrt (d i)) := by
      rw [Matrix.diagonal_mul_diagonal]; congr 1; funext i
      have hs_ne : Real.sqrt (d i) ≠ 0 := (Real.sqrt_pos.mpr (hd i)).ne'
      field_simp [hs_ne]; exact (Real.sq_sqrt (hd i).le).symm
    calc Aᵀ * U = (Aᵀ * A) * V * Matrix.diagonal (fun i ↦ (Real.sqrt (d i))⁻¹) := by
          dsimp [U, V]; rw [blockEconomyLeftSlice_eq_mul]; simp only [Matrix.mul_assoc]
      _ = V * Matrix.diagonal (fun i ↦ Real.sqrt (d i)) := by
          rw [hgram_eq, Matrix.mul_assoc, hd_inv]
  refine ⟨hgram_eq, hAV, hAtU, fun hG₂₂ ↦ ?_⟩
  have hres : ((A - U * Matrix.diagonal (fun i ↦ Real.sqrt (d i)) * Vᵀ)ᵀ *
      (A - U * Matrix.diagonal (fun i ↦ Real.sqrt (d i)) * Vᵀ)).trace =
      ((Qᵀ * (Aᵀ * A) * Q).toBlocks₂₂).trace :=
    (blockEconomySVD_frobenius_residual_sq_eq_toBlocks₂₂_trace hQ hW₁ hd hG₁₁_full).1
  rw [hG₂₂, Matrix.trace_zero] at hres
  exact (sub_eq_zero.mp (eq_zero_of_trace_transpose_mul_self_eq_zero hres)).symm

end TwoBlockEconomySVD

end Papers.arxiv_0804_4305
