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

public import Papers.arxiv_0804_4305.BlockEconomySVD
public import Papers.arxiv_0804_4305.BlockSVDConvergence

/-!
# End-to-End 9-Step Block-SVD Algorithm and Intended-Domain Rectangular Witness

Formalization of Section 7 (`An algorithm for block-SVD`, steps 1–9, lines 377–389) synthesized
with Sections 3–6 and Section 8 of Alvaro Francisco Huertas-Rosero, *An Algorithm for Singular
Value Decomposition of Matrices in Blocks* (`arXiv:0804.4305v2`).

## Main declarations

* **Norm-sorted `2 × 2` block partitioning**: `Papers.«arxiv-0804.4305».blockPartitionMatrix`,
  `Papers.«arxiv-0804.4305».blockPartitionMatrix_def`,
  `Papers.«arxiv-0804.4305».blockPartitionMatrix_apply`,
  `Papers.«arxiv-0804.4305».partitionSquareTopLeft_normSortMatrix_eq`.
* **General & unconditional `2 / 3`-Frobenius 9-step Block-SVD pipeline**:
  `Papers.«arxiv-0804.4305».blockSVDPipeline_spec`,
  `Papers.«arxiv-0804.4305».blockSVDPipeline_frobTwoThirds_uninit`,
  `Papers.«arxiv-0804.4305».blockSVDPipeline_frobTwoThirds`.
* **Gram-eigenvalue & squared singular-value perturbation bounds**:
  `Papers.«arxiv-0804.4305».blockSVDPipeline_spectrum_sq_dist_le`,
  `Papers.«arxiv-0804.4305».blockSVDPipeline_singularValue_sq_dist_le`.
* **Intended-domain `4 × 3` rectangular and `3 × 3` identity witnesses**:
  `Papers.«arxiv-0804.4305».blockSVDPipeline_fin4_fin3_witness`,
  `Papers.«arxiv-0804.4305».blockSVDPipeline_fin3_id_witness`.

## Source correspondence

Corresponds to `SVD_block_algorithm.tex` (`arXiv:0804.4305v2`),
Section 7 steps 1–9 (lines 377–389) and Section 8 (lines 390–456):
* `Papers.«arxiv-0804.4305».blockPartitionMatrix`,
  `Papers.«arxiv-0804.4305».partitionSquareTopLeft_normSortMatrix_eq`,
* `Papers.«arxiv-0804.4305».blockSVDPipeline_spec`,
  `Papers.«arxiv-0804.4305».blockSVDPipeline_frobTwoThirds_uninit`,
  `Papers.«arxiv-0804.4305».blockSVDPipeline_frobTwoThirds`,
* `Papers.«arxiv-0804.4305».blockSVDPipeline_spectrum_sq_dist_le`,
  `Papers.«arxiv-0804.4305».blockSVDPipeline_singularValue_sq_dist_le`,
* `Papers.«arxiv-0804.4305».blockSVDPipeline_fin4_fin3_witness`,
  `Papers.«arxiv-0804.4305».blockSVDPipeline_fin3_id_witness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_0804_4305

open Matrix
open scoped InnerProductSpace Matrix

section BlockSVDPipeline

/-- Norm-sorted `2 × 2` block-partitioned view of `A : Matrix (Fin m) (Fin n) ℝ` along row split
`hm : m₁ + m₂ = m` and column split `hn : n₁ + n₂ = n`. -/
noncomputable def blockPartitionMatrix {m n m₁ m₂ n₁ n₂ : ℕ}
    (hm : m₁ + m₂ = m) (hn : n₁ + n₂ = n) (A : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin m₁ ⊕ Fin m₂) (Fin n₁ ⊕ Fin n₂) ℝ :=
  (normSortMatrix A).submatrix
    (finSumFinEquiv.trans (finCongr hm))
    (finSumFinEquiv.trans (finCongr hn))

/-- Definitional expansion of `Papers.«arxiv-0804.4305».blockPartitionMatrix`. -/
theorem blockPartitionMatrix_def {m n m₁ m₂ n₁ n₂ : ℕ}
    (hm : m₁ + m₂ = m) (hn : n₁ + n₂ = n) (A : Matrix (Fin m) (Fin n) ℝ) :
    blockPartitionMatrix hm hn A =
      (normSortMatrix A).submatrix
        (finSumFinEquiv.trans (finCongr hm))
        (finSumFinEquiv.trans (finCongr hn)) := by rfl

@[simp, grind =]
theorem blockPartitionMatrix_apply {m n m₁ m₂ n₁ n₂ : ℕ}
    (hm : m₁ + m₂ = m) (hn : n₁ + n₂ = n) (A : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin m₁ ⊕ Fin m₂) (j : Fin n₁ ⊕ Fin n₂) :
    blockPartitionMatrix hm hn A i j =
      A (normSortRowPerm A ((finSumFinEquiv.trans (finCongr hm)) i))
        (normSortColPerm A ((finSumFinEquiv.trans (finCongr hn)) j)) := by
  rw [blockPartitionMatrix_def, Matrix.submatrix_apply, normSortMatrix_apply]

/-- Square-top-left partitioning of `normSortMatrix A` at cut `c` (`hcm : c ≤ m`, `hcn : c ≤ n`)
coincides with `blockPartitionMatrix (Nat.add_sub_of_le hcm) (Nat.add_sub_of_le hcn) A`. -/
theorem partitionSquareTopLeft_normSortMatrix_eq {m n c : ℕ} (hcm : c ≤ m) (hcn : c ≤ n)
    (A : Matrix (Fin m) (Fin n) ℝ) :
    partitionSquareTopLeft hcm hcn (normSortMatrix A) =
      blockPartitionMatrix (Nat.add_sub_of_le hcm) (Nat.add_sub_of_le hcn) A := by
  rw [partitionSquareTopLeft_def, blockPartitionMatrix_def]

private lemma submatrix_blockPartitionMatrix_inv {m n m₁ m₂ n₁ n₂ : ℕ}
    (hm : m₁ + m₂ = m) (hn : n₁ + n₂ = n) (A : Matrix (Fin m) (Fin n) ℝ) :
    (blockPartitionMatrix hm hn A).submatrix
      ((normSortRowPerm A).symm.trans (finSumFinEquiv.trans (finCongr hm)).symm)
      ((normSortColPerm A).symm.trans (finSumFinEquiv.trans (finCongr hn)).symm) = A := by
  ext i j; simp

private lemma trace_transpose_mul_self_submatrix_equiv {p q p' q' : Type*}
    [Fintype p] [Fintype q] [Fintype p'] [Fintype q']
    (M : Matrix p q ℝ) (ep : p' ≃ p) (eq : q' ≃ q) :
    ((M.submatrix ep eq)ᵀ * M.submatrix ep eq).trace = (Mᵀ * M).trace := by
  rw [Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv Mᵀ M eq ep eq,
    Matrix.trace, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.submatrix_apply]
  exact Equiv.sum_comp eq fun j ↦ (Mᵀ * M) j j

private lemma exists_pos_gram_decomp_block11 {m₁ m₂ n₁ n₂ : ℕ}
    (B : Matrix (Fin m₁ ⊕ Fin m₂) (Fin n₁ ⊕ Fin n₂) ℝ) :
    ∃ (r : ℕ) (W₁ : Matrix (Fin n₁) (Fin r) ℝ) (d : Fin r → ℝ),
      W₁ᵀ * W₁ = 1 ∧ (∀ i, 0 < d i) ∧
      (Bᵀ * B).toBlocks₁₁ = W₁ * Matrix.diagonal d * W₁ᵀ := by
  let X : Matrix (Fin m₁ ⊕ Fin m₂) (Fin n₁) ℝ := B.submatrix id Sum.inl
  obtain ⟨U_X, W₁, σ, hU_X, hW₁, hσ, hX⟩ := exists_compactSVD_pos X
  refine ⟨X.rank, W₁, fun i ↦ σ i ^ 2, hW₁, fun i ↦ sq_pos_of_pos (hσ i), ?_⟩
  have h11 : (Bᵀ * B).toBlocks₁₁ = Xᵀ * X := by
    ext i j; change (Bᵀ * B) (Sum.inl i) (Sum.inl j) = (Xᵀ * X) i j
    rw [Matrix.mul_apply, Matrix.mul_apply]; rfl
  have hXX : Xᵀ * X = (U_X * Matrix.diagonal σ * W₁ᵀ)ᵀ * (U_X * Matrix.diagonal σ * W₁ᵀ) :=
    congrArg₂ (· * ·) (congrArg Matrix.transpose hX) hX
  rw [h11, hXX, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.diagonal_transpose]
  calc W₁ * (Matrix.diagonal σ * U_Xᵀ) * (U_X * Matrix.diagonal σ * W₁ᵀ)
      = W₁ * Matrix.diagonal σ * (U_Xᵀ * U_X) * Matrix.diagonal σ * W₁ᵀ := by
          simp only [Matrix.mul_assoc]
    _ = W₁ * (Matrix.diagonal σ * Matrix.diagonal σ) * W₁ᵀ := by
          rw [hU_X, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = W₁ * Matrix.diagonal (fun i ↦ σ i ^ 2) * W₁ᵀ := by
          rw [Matrix.diagonal_mul_diagonal]; simp only [sq]

/-- **General Block-SVD Pipeline Theorem**:
given any `m × n` real matrix `A`, block splits `hm : m₁ + m₂ = m` and `hn : n₁ + n₂ = n`, and any
right-orthogonal initial transformation `H₀ ∈ Matrix.orthogonalGroup (Fin n₁ ⊕ Fin n₂) ℝ` (such as
`H₀ = 1` or an upper-right generalized block Householder annihilator), let
`A_part = blockPartitionMatrix hm hn A` and `G₀ = (A_part * H₀)ᵀ * (A_part * H₀)`. Then:
1. `normSortMatrix A` has descending row and column Euclidean norms;
2. the residual trace `k ↦ (traceTrickIter k G₀).toBlocks₂₂.trace` is antitone nonincreasing and
   `blockNondiagonality (traceTrickIter k G₀) → 0` as `k → ∞`;
3. at every iteration `k : ℕ`, extracting the positive-eigenvalue spectral decomposition of
   `(traceTrickIter k G₀).toBlocks₁₁` and pulling back via `blockEconomyLeftSlice` and
   `blockEconomyRightSlice` produces a compact SVD `D` of the projected matrix `A * D.V * D.Vᵀ`
   with strictly positive singular values, exact Frobenius reconstruction error
   `((A - D.eval)ᵀ * (A - D.eval)).trace = G_k.toBlocks₂₂.trace`, and Gram eigenvector residual
   bounded by `blockNondiagonality G_k ^ 2`. -/
theorem blockSVDPipeline_spec {m n m₁ m₂ n₁ n₂ : ℕ}
    (hm : m₁ + m₂ = m) (hn : n₁ + n₂ = n) (A : Matrix (Fin m) (Fin n) ℝ)
    {H₀ : Matrix (Fin n₁ ⊕ Fin n₂) (Fin n₁ ⊕ Fin n₂) ℝ}
    (hH₀ : H₀ ∈ Matrix.orthogonalGroup (Fin n₁ ⊕ Fin n₂) ℝ) :
    let A_part := blockPartitionMatrix hm hn A
    let G₀ := (A_part * H₀)ᵀ * (A_part * H₀)
    Antitone (fun i ↦ rowNormVec (normSortMatrix A) i) ∧
    Antitone (fun j ↦ colNormVec (normSortMatrix A) j) ∧
    Antitone (fun k ↦ (traceTrickIter k G₀).toBlocks₂₂.trace) ∧
    Filter.Tendsto (fun k ↦ blockNondiagonality (traceTrickIter k G₀)) Filter.atTop (nhds 0) ∧
    ∀ k : ℕ,
      let Gk := traceTrickIter k G₀
      ∃ (r : ℕ) (D : CompactSVD m n r),
        (∀ i, 0 < D.s i) ∧ D.IsCompactSVD (A * D.V * D.Vᵀ) ∧
        ((A - D.eval)ᵀ * (A - D.eval)).trace = (Aᵀ * A).trace - ∑ i : Fin r, D.s i ^ 2 ∧
        ((A - D.eval)ᵀ * (A - D.eval)).trace = Gk.toBlocks₂₂.trace ∧
        Gk.toBlocks₂₂.trace = (Aᵀ * A).trace - Gk.toBlocks₁₁.trace ∧
        (((Aᵀ * A) * D.V - D.V * Matrix.diagonal (fun i ↦ D.s i ^ 2))ᵀ *
            ((Aᵀ * A) * D.V - D.V * Matrix.diagonal (fun i ↦ D.s i ^ 2))).trace ≤
          blockNondiagonality Gk ^ 2 := by
  intro A_part G₀
  have hG₀_symm : G₀.IsSymm := by
    dsimp [G₀]; rw [IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hG₀_conj : G₀ = H₀ᵀ * (A_partᵀ * A_part) * H₀ := by
    dsimp [G₀]; rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
  have htr_part : (A_partᵀ * A_part).trace = (Aᵀ * A).trace := by
    conv_rhs => rw [← submatrix_blockPartitionMatrix_inv hm hn A]
    exact (trace_transpose_mul_self_submatrix_equiv A_part _ _).symm
  have htr_A : G₀.trace = (Aᵀ * A).trace := by
    rw [hG₀_conj, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
      (Matrix.mem_orthogonalGroup_iff _ ℝ).mp hH₀, Matrix.one_mul, htr_part]
  have htr22_eq : ∀ k : ℕ, (traceTrickIter k G₀).toBlocks₂₂.trace =
      (Aᵀ * A).trace - (traceTrickIter k G₀).toBlocks₁₁.trace := fun k ↦ by
    linarith [toBlocks_trace_add (traceTrickIter k G₀), trace_traceTrickIter k G₀, htr_A]
  have hanti22 : Antitone (fun k ↦ (traceTrickIter k G₀).toBlocks₂₂.trace) := fun a b hab ↦ by
    change (traceTrickIter b G₀).toBlocks₂₂.trace ≤ (traceTrickIter a G₀).toBlocks₂₂.trace
    rw [htr22_eq a, htr22_eq b]
    linarith [monotone_traceTrickIter_block11_trace hG₀_symm hab]
  refine ⟨normSortMatrix_rowNormVec_antitone A, normSortMatrix_colNormVec_antitone A,
    hanti22, tendsto_traceTrickIter_blockNondiagonality_zero hG₀_symm, fun k ↦ ?_⟩
  let Qk := H₀ * traceTrickIterOrthogonal k G₀
  let Gk := traceTrickIter k G₀
  have hQk : Qk ∈ Matrix.orthogonalGroup (Fin n₁ ⊕ Fin n₂) ℝ :=
    Submonoid.mul_mem _ hH₀ (traceTrickIterOrthogonal_mem_orthogonalGroup k G₀)
  have hGk_conj : Qkᵀ * (A_partᵀ * A_part) * Qk = Gk := by
    dsimp [Qk, Gk]
    rw [traceTrickIter_eq_conj, hG₀_conj, Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]
  have hGk_gram : Gk = (A_part * Qk)ᵀ * (A_part * Qk) := by
    have h1 : (A_part * Qk)ᵀ * (A_part * Qk) = Qkᵀ * (A_partᵀ * A_part) * Qk := by
      rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
    exact (h1.trans hGk_conj).symm
  obtain ⟨r, W₁, d, hW₁, hd_pos, h11_gram⟩ := exists_pos_gram_decomp_block11 (A_part * Qk)
  rw [← hGk_gram] at h11_gram
  have h11_conj : (Qkᵀ * (A_partᵀ * A_part) * Qk).toBlocks₁₁ = W₁ * Matrix.diagonal d * W₁ᵀ :=
    hGk_conj.symm ▸ h11_gram
  have h11_proj : W₁ᵀ * (Qkᵀ * (A_partᵀ * A_part) * Qk).toBlocks₁₁ * W₁ = Matrix.diagonal d := by
    rw [h11_conj]
    calc W₁ᵀ * (W₁ * Matrix.diagonal d * W₁ᵀ) * W₁
        = (W₁ᵀ * W₁) * Matrix.diagonal d * (W₁ᵀ * W₁) := by simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal d := by rw [hW₁, Matrix.one_mul, Matrix.mul_one]
  have hVp_orth := blockEconomyRightSlice_transpose_mul_self hQk hW₁
  have hUp_orth := blockEconomyLeftSlice_transpose_mul_self hd_pos h11_proj
  have hproj_p := blockEconomySVD_proj_factorization A_part Qk W₁ hd_pos
  have herr_d := blockEconomySVD_frobenius_residual_sq hQk hW₁ hd_pos h11_proj
  have herr_22 :=
    (blockEconomySVD_frobenius_residual_sq_eq_toBlocks₂₂_trace hQk hW₁ hd_pos h11_conj).1
  have hgram_res_p := blockEconomySVD_gram_residual_le_nondiagonality hQk hW₁ h11_conj
  let Vp := blockEconomyRightSlice Qk W₁
  let Up := blockEconomyLeftSlice A_part Qk W₁ d
  let φ_row : Fin m ≃ Fin m₁ ⊕ Fin m₂ :=
    (normSortRowPerm A).symm.trans (finSumFinEquiv.trans (finCongr hm)).symm
  let φ_col : Fin n ≃ Fin n₁ ⊕ Fin n₂ :=
    (normSortColPerm A).symm.trans (finSumFinEquiv.trans (finCongr hn)).symm
  have hA_eq : A = A_part.submatrix φ_row φ_col :=
    (submatrix_blockPartitionMatrix_inv hm hn A).symm
  let σ : Fin r → ℝ := fun i ↦ Real.sqrt (d i)
  let D : CompactSVD m n r := ⟨Up.submatrix φ_row id, σ, Vp.submatrix φ_col id⟩
  have hσ_pos : ∀ i, 0 < σ i := fun i ↦ Real.sqrt_pos.mpr (hd_pos i)
  have hσ_sq : (fun i ↦ σ i ^ 2) = d := funext fun i ↦ Real.sq_sqrt (hd_pos i).le
  have hDU : D.Uᵀ * D.U = 1 := by
    change (Up.submatrix φ_row id)ᵀ * Up.submatrix φ_row id = 1
    rw [Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv Upᵀ Up id φ_row id,
      hUp_orth, Matrix.submatrix_id_id]
  have hDV : D.Vᵀ * D.V = 1 := by
    change (Vp.submatrix φ_col id)ᵀ * Vp.submatrix φ_col id = 1
    rw [Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv Vpᵀ Vp id φ_col id,
      hVp_orth, Matrix.submatrix_id_id]
  have hDeval_sub : D.eval = (Up * Matrix.diagonal σ * Vpᵀ).submatrix φ_row φ_col := by
    rw [CompactSVD.eval_def]
    change Up.submatrix φ_row id * Matrix.diagonal σ * (Vp.submatrix φ_col id)ᵀ = _
    have h1 : Up.submatrix φ_row id * Matrix.diagonal σ =
        (Up * Matrix.diagonal σ).submatrix φ_row id := by
      simpa only [Equiv.coe_refl, Matrix.submatrix_id_id] using
        Matrix.submatrix_mul_equiv Up (Matrix.diagonal σ) φ_row (Equiv.refl _) id
    rw [h1, Matrix.transpose_submatrix]
    simpa only [Equiv.coe_refl] using
      Matrix.submatrix_mul_equiv (Up * Matrix.diagonal σ) Vpᵀ φ_row (Equiv.refl _) φ_col
  have hAVVt_sub : A * D.V * D.Vᵀ = (A_part * Vp * Vpᵀ).submatrix φ_row φ_col := by
    change A * Vp.submatrix φ_col id * (Vp.submatrix φ_col id)ᵀ = _
    have h1 : A * Vp.submatrix φ_col id = (A_part * Vp).submatrix φ_row id := by
      conv_lhs => rw [hA_eq]
      exact Matrix.submatrix_mul_equiv A_part Vp φ_row φ_col id
    rw [h1, Matrix.transpose_submatrix]
    simpa only [Equiv.coe_refl] using
      Matrix.submatrix_mul_equiv (A_part * Vp) Vpᵀ φ_row (Equiv.refl _) φ_col
  have hDeval_proj : A * D.V * D.Vᵀ = D.eval := by rw [hAVVt_sub, hDeval_sub, hproj_p]
  have hisSVD : D.IsCompactSVD (A * D.V * D.Vᵀ) :=
    (CompactSVD.isCompactSVD_iff D _).mpr ⟨hDU, hDV, fun i ↦ (hσ_pos i).le, hDeval_proj⟩
  have herr_sub : A - D.eval = (A_part - Up * Matrix.diagonal σ * Vpᵀ).submatrix φ_row φ_col := by
    rw [hA_eq, hDeval_sub]; ext i j; rfl
  have herr_eq_p : ((A - D.eval)ᵀ * (A - D.eval)).trace =
      ((A_part - Up * Matrix.diagonal σ * Vpᵀ)ᵀ *
        (A_part - Up * Matrix.diagonal σ * Vpᵀ)).trace := by
    rw [herr_sub]; exact trace_transpose_mul_self_submatrix_equiv _ φ_row φ_col
  have hgram_sub : (Aᵀ * A) * D.V - D.V * Matrix.diagonal d =
      ((A_partᵀ * A_part) * Vp - Vp * Matrix.diagonal d).submatrix φ_col id := by
    have hAtA : Aᵀ * A = (A_partᵀ * A_part).submatrix φ_col φ_col := by
      conv_lhs => rw [hA_eq]
      rw [Matrix.transpose_submatrix]
      exact Matrix.submatrix_mul_equiv A_partᵀ A_part φ_col φ_row φ_col
    have hmul1 : (Aᵀ * A) * D.V = ((A_partᵀ * A_part) * Vp).submatrix φ_col id := by
      rw [hAtA]; exact Matrix.submatrix_mul_equiv (A_partᵀ * A_part) Vp φ_col φ_col id
    have hmul2 : D.V * Matrix.diagonal d = (Vp * Matrix.diagonal d).submatrix φ_col id := by
      simpa only [Equiv.coe_refl, Matrix.submatrix_id_id] using
        Matrix.submatrix_mul_equiv Vp (Matrix.diagonal d) φ_col (Equiv.refl _) id
    rw [hmul1, hmul2]; ext i j; rfl
  have hgram_tr : (((Aᵀ * A) * D.V - D.V * Matrix.diagonal (fun i ↦ D.s i ^ 2))ᵀ *
        ((Aᵀ * A) * D.V - D.V * Matrix.diagonal (fun i ↦ D.s i ^ 2))).trace =
      (((A_partᵀ * A_part) * Vp - Vp * Matrix.diagonal d)ᵀ *
        ((A_partᵀ * A_part) * Vp - Vp * Matrix.diagonal d)).trace := by
    change (((Aᵀ * A) * D.V - D.V * Matrix.diagonal (fun i ↦ σ i ^ 2))ᵀ *
      ((Aᵀ * A) * D.V - D.V * Matrix.diagonal (fun i ↦ σ i ^ 2))).trace = _
    rw [hσ_sq, hgram_sub]
    exact trace_transpose_mul_self_submatrix_equiv _ φ_col (Equiv.refl _)
  dsimp only [Up, Vp, σ, Qk, Gk] at herr_d herr_22 hgram_res_p ⊢
  rw [hGk_conj] at herr_22 hgram_res_p
  refine ⟨r, D, hσ_pos, hisSVD, ?_, ?_, htr22_eq k, ?_⟩
  · change ((A - D.eval)ᵀ * (A - D.eval)).trace = (Aᵀ * A).trace - ∑ i, σ i ^ 2
    rw [herr_eq_p, hσ_sq, ← htr_part]; exact herr_d
  · rw [herr_eq_p]; exact herr_22
  · rw [hgram_tr]; exact hgram_res_p

/-- **Uninitialized `2 / 3`-Frobenius Block-SVD Pipeline**:
for any `m × n` real matrix `A`, orienting `T = ensureTallMatrix A` (`ensureTallCols m n ≤
ensureTallRows m n`), sorting `S = normSortMatrix T` in descending norm order, and cutting at
`c = frobColCut (2 / 3) S` via `B = partitionSquareTopLeft hcm hcn S` encloses at least `2 / 3` of
the squared Frobenius norm `(Aᵀ * A).trace` in the first column block of `B`, yields a square
`c × c` upper-left block, and guarantees monotone residual reduction and global convergence
`blockNondiagonality (traceTrickIter k (Bᵀ * B)) → 0`. -/
theorem blockSVDPipeline_frobTwoThirds_uninit {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    let T := ensureTallMatrix A
    let S := normSortMatrix T
    let hcm := frobColCut_le_rows_of_tall (2 / 3) S (ensureTallCols_le_ensureTallRows m n)
    let hcn := frobColCut_le_cols (2 / 3) S
    let B := partitionSquareTopLeft hcm hcn S
    let G₀ := Bᵀ * B
    ensureTallCols m n ≤ ensureTallRows m n ∧
    T.rank = A.rank ∧ (Tᵀ * T).trace = (Aᵀ * A).trace ∧
    Antitone (fun i ↦ rowNormVec S i) ∧ Antitone (fun j ↦ colNormVec S j) ∧
    (2 / 3 : ℝ) * (Aᵀ * A).trace ≤ ((Bᵀ * B).toBlocks₁₁).trace ∧
    Antitone (fun k ↦ (traceTrickIter k G₀).toBlocks₂₂.trace) ∧
    Filter.Tendsto (fun k ↦ blockNondiagonality (traceTrickIter k G₀)) Filter.atTop (nhds 0) ∧
    ∀ k : ℕ,
      let Gk := traceTrickIter k G₀
      ∃ (r : ℕ) (D : CompactSVD (ensureTallRows m n) (ensureTallCols m n) r),
        (∀ i, 0 < D.s i) ∧ D.IsCompactSVD (T * D.V * D.Vᵀ) ∧
        ((T - D.eval)ᵀ * (T - D.eval)).trace = Gk.toBlocks₂₂.trace ∧
        (((Tᵀ * T) * D.V - D.V * Matrix.diagonal (fun i ↦ D.s i ^ 2))ᵀ *
            ((Tᵀ * T) * D.V - D.V * Matrix.diagonal (fun i ↦ D.s i ^ 2))).trace ≤
          blockNondiagonality Gk ^ 2 := by
  intro T S hcm hcn B G₀
  let c := frobColCut (2 / 3) S
  have hB_eq : B = blockPartitionMatrix (Nat.add_sub_of_le hcm) (Nat.add_sub_of_le hcn) T :=
    partitionSquareTopLeft_normSortMatrix_eq hcm hcn T
  let I_col : Matrix (Fin c ⊕ Fin (ensureTallCols m n - c))
      (Fin c ⊕ Fin (ensureTallCols m n - c)) ℝ := 1
  have hG₀_eq : G₀ =
      (blockPartitionMatrix (Nat.add_sub_of_le hcm) (Nat.add_sub_of_le hcn) T * I_col)ᵀ *
        (blockPartitionMatrix (Nat.add_sub_of_le hcm) (Nat.add_sub_of_le hcn) T * I_col) := by
    dsimp [G₀, I_col]; rw [Matrix.mul_one, ← hB_eq]
  have htrT : (Tᵀ * T).trace = (Aᵀ * A).trace := ensureTallMatrix_trace_transpose_mul_self A
  have htrS : (Sᵀ * S).trace = (Aᵀ * A).trace :=
    (normSortMatrix_trace_transpose_mul_self T).trans htrT
  have hcap : (2 / 3 : ℝ) * (Aᵀ * A).trace ≤ ((Bᵀ * B).toBlocks₁₁).trace := by
    have hc_ge := frobColCut_captured_ge (by norm_num : (2 / 3 : ℝ) ≤ 1) S
    rw [htrS] at hc_ge
    have hblk := partitionSquareTopLeft_firstColBlock_trace hcm hcn S
    rw [← gram_toBlocks₁₁_trace B] at hblk
    exact hc_ge.trans (le_of_eq hblk.symm)
  obtain ⟨hr, hc, hanti, htend, hiter⟩ :=
    blockSVDPipeline_spec (Nat.add_sub_of_le hcm) (Nat.add_sub_of_le hcn) T
      (Submonoid.one_mem _ : I_col ∈ _)
  rw [← hG₀_eq] at hanti htend hiter
  refine ⟨ensureTallCols_le_ensureTallRows m n, ensureTallMatrix_rank A, htrT, hr, hc, hcap,
    hanti, htend, fun k ↦ ?_⟩
  obtain ⟨r, D, hpos, hisSVD, -, herr22, -, hgram⟩ := hiter k
  exact ⟨r, D, hpos, hisSVD, herr22, hgram⟩

/-- **Complete 9-Step Block-SVD Algorithm Theorem**:
for any `m × n` real matrix `A`, with `c = frobColCut (2 / 3) (normSortMatrix (ensureTallMatrix A))`
and `r_ann = min c (ensureTallCols m n - c)`:
* `T = ensureTallMatrix A`, `S = normSortMatrix T`, and `B = partitionSquareTopLeft hcm hcn S`
  orient `A`, sort row and column Euclidean norms in descending order, enclose at least `2 / 3` of
  `(Aᵀ * A).trace` in the first column block, and form a square `c × c` `(1, 1)` block;
* there exists a symmetric involutory generalized block Householder matrix
  `H₀ ∈ Matrix.orthogonalGroup (Fin c ⊕ Fin (ensureTallCols m n - c)) ℝ` of rank parameter `r_ann`
  annihilating `(B * H₀).toBlocks₁₂ = 0`;
* starting from `G₀ = (B * H₀)ᵀ * (B * H₀)`, the residual trace
  `k ↦ (traceTrickIter k G₀).toBlocks₂₂.trace` is antitone nonincreasing,
  `blockNondiagonality (traceTrickIter k G₀) → 0` as `k → ∞`, and at every iteration `k : ℕ` the
  two-block economy slices produce a `CompactSVD` `D` of `T * D.V * D.Vᵀ` with exact Frobenius
  error `G_k.toBlocks₂₂.trace` and Gram eigenvector residual `≤ blockNondiagonality G_k ^ 2`. -/
theorem blockSVDPipeline_frobTwoThirds {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    let T := ensureTallMatrix A
    let S := normSortMatrix T
    let c := frobColCut (2 / 3) S
    let r_ann := min c (ensureTallCols m n - c)
    let hcm := frobColCut_le_rows_of_tall (2 / 3) S (ensureTallCols_le_ensureTallRows m n)
    let hcn := frobColCut_le_cols (2 / 3) S
    let B := partitionSquareTopLeft hcm hcn S
    ensureTallCols m n ≤ ensureTallRows m n ∧
    T.rank = A.rank ∧ (Tᵀ * T).trace = (Aᵀ * A).trace ∧
    Antitone (fun i ↦ rowNormVec S i) ∧ Antitone (fun j ↦ colNormVec S j) ∧
    (2 / 3 : ℝ) * (Aᵀ * A).trace ≤ ((Bᵀ * B).toBlocks₁₁).trace ∧
    ∃ H₀ : Matrix (Fin c ⊕ Fin (ensureTallCols m n - c))
        (Fin c ⊕ Fin (ensureTallCols m n - c)) ℝ,
      (∃ (U : Matrix (Fin c) (Fin r_ann) ℝ)
        (V : Matrix (Fin (ensureTallCols m n - c)) (Fin r_ann) ℝ)
        (cs sn : Fin r_ann → ℝ),
        Uᵀ * U = 1 ∧ Vᵀ * V = 1 ∧ (∀ i, 0 ≤ cs i) ∧ (∀ i, 0 ≤ sn i) ∧
        (∀ i, cs i ^ 2 + sn i ^ 2 = 1) ∧
        H₀ = blockHouseholder U V (Matrix.diagonal cs) (Matrix.diagonal sn)) ∧
      H₀.IsSymm ∧ H₀ * H₀ = 1 ∧
      H₀ ∈ Matrix.orthogonalGroup (Fin c ⊕ Fin (ensureTallCols m n - c)) ℝ ∧
      (B * H₀).toBlocks₁₂ = 0 ∧
      let G₀ := (B * H₀)ᵀ * (B * H₀)
      Antitone (fun k ↦ (traceTrickIter k G₀).toBlocks₂₂.trace) ∧
      Filter.Tendsto (fun k ↦ blockNondiagonality (traceTrickIter k G₀)) Filter.atTop (nhds 0) ∧
      ∀ k : ℕ,
        let Gk := traceTrickIter k G₀
        ∃ (r : ℕ) (D : CompactSVD (ensureTallRows m n) (ensureTallCols m n) r),
          (∀ i, 0 < D.s i) ∧ D.IsCompactSVD (T * D.V * D.Vᵀ) ∧
          ((T - D.eval)ᵀ * (T - D.eval)).trace = (Aᵀ * A).trace - ∑ i : Fin r, D.s i ^ 2 ∧
          ((T - D.eval)ᵀ * (T - D.eval)).trace = Gk.toBlocks₂₂.trace ∧
          (((Tᵀ * T) * D.V - D.V * Matrix.diagonal (fun i ↦ D.s i ^ 2))ᵀ *
              ((Tᵀ * T) * D.V - D.V * Matrix.diagonal (fun i ↦ D.s i ^ 2))).trace ≤
            blockNondiagonality Gk ^ 2 := by
  intro T S c r_ann hcm hcn B
  obtain ⟨htall, hrk, htrT, hrowS, hcolS, hcap, -, -, -⟩ :=
    blockSVDPipeline_frobTwoThirds_uninit A
  obtain ⟨H₀, hwit, hsymm, hsq, horth, hB12, -, -⟩ := exists_step6_block12_annihilator B
  have hB_eq : B = blockPartitionMatrix (Nat.add_sub_of_le hcm) (Nat.add_sub_of_le hcn) T :=
    partitionSquareTopLeft_normSortMatrix_eq hcm hcn T
  obtain ⟨-, -, hanti, htend, hiter⟩ :=
    blockSVDPipeline_spec (Nat.add_sub_of_le hcm) (Nat.add_sub_of_le hcn) T horth
  rw [← hB_eq] at hanti htend hiter
  refine ⟨htall, hrk, htrT, hrowS, hcolS, hcap, H₀, hwit, hsymm, hsq, horth, hB12,
    hanti, htend, fun k ↦ ?_⟩
  obtain ⟨r, D, hpos, hisSVD, herr_sum, herr22, -, hgram⟩ := hiter k
  rw [htrT] at herr_sum
  exact ⟨r, D, hpos, hisSVD, herr_sum, herr22, hgram⟩

private lemma exists_fullSVD_diag_sq_dist_le {m n r : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (hn : 0 < n)
    {D : CompactSVD m n r} (hDV : D.Vᵀ * D.V = 1) (j : Fin r) :
    ∃ (F : FullSVD m n) (i₀ : Fin n),
      F.IsFullSVD A ∧
      let lam : Fin n → ℝ := fun i ↦
        if hi : i.1 < m then F.s ⟨i.1, Nat.lt_min.2 ⟨hi, i.2⟩⟩ ^ 2 else 0
      |D.s j ^ 2 - lam i₀| ≤
        Real.sqrt
          ((((Aᵀ * A) * D.V - D.V * Matrix.diagonal (fun k ↦ D.s k ^ 2))ᵀ *
            ((Aᵀ * A) * D.V - D.V * Matrix.diagonal (fun k ↦ D.s k ^ 2))).trace) := by
  obtain ⟨F, hF⟩ := exists_fullSVD A
  obtain ⟨hFU, hFV, -, -, hFA⟩ := (FullSVD.isFullSVD_iff F A).mp hF
  have hFU_orth : F.Uᵀ * F.U = 1 := (Matrix.mem_orthogonalGroup_iff' _ ℝ).mp hFU
  have hFV_orth' : F.Vᵀ * F.V = 1 := (Matrix.mem_orthogonalGroup_iff' _ ℝ).mp hFV
  have hFV_orth : F.V * F.Vᵀ = 1 := (Matrix.mem_orthogonalGroup_iff _ ℝ).mp hFV
  let lam : Fin n → ℝ := fun i ↦
    if hi : i.1 < m then F.s ⟨i.1, Nat.lt_min.2 ⟨hi, i.2⟩⟩ ^ 2 else 0
  have hsig_sq : F.sigmaMatrixᵀ * F.sigmaMatrix = Matrix.diagonal lam := by
    ext i k
    rw [Matrix.mul_apply]
    by_cases hik : i = k
    · subst hik
      rw [Matrix.diagonal_apply_eq]
      by_cases hi : i.1 < m
      · rw [Finset.sum_eq_single ⟨i.1, hi⟩]
        · simp [lam, hi, FullSVD.sigmaMatrix_apply, sq]
        · intro x _ hx
          have hne : x.1 ≠ i.1 := fun h ↦ hx (Fin.ext h)
          simp [FullSVD.sigmaMatrix_apply, hne]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · have hzero : ∀ x : Fin m, x.1 ≠ i.1 := fun x h ↦ hi (h ▸ x.2)
        simp [lam, hi, FullSVD.sigmaMatrix_apply, hzero]
    · rw [Matrix.diagonal_apply_ne _ hik]
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      by_cases hxi : x.1 = i.1
      · have hxk : x.1 ≠ k.1 := fun h ↦ hik (Fin.ext (hxi.symm.trans h))
        simp [FullSVD.sigmaMatrix_apply, hxk]
      · simp [FullSVD.sigmaMatrix_apply, hxi]
  have hAtA : Aᵀ * A = F.V * Matrix.diagonal lam * F.Vᵀ := by
    conv_lhs => rw [hFA, FullSVD.eval_def]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
    calc F.V * (F.sigmaMatrixᵀ * F.Uᵀ) * (F.U * F.sigmaMatrix * F.Vᵀ)
        = F.V * (F.sigmaMatrixᵀ * (F.Uᵀ * F.U) * F.sigmaMatrix) * F.Vᵀ := by
            simp only [Matrix.mul_assoc]
      _ = F.V * (F.sigmaMatrixᵀ * F.sigmaMatrix) * F.Vᵀ := by
            rw [hFU_orth, Matrix.mul_one]
      _ = F.V * Matrix.diagonal lam * F.Vᵀ := by rw [hsig_sq]
  have norm_sq_mulVec_of_orth :
      ∀ {Q : Matrix (Fin n) (Fin n) ℝ} (_ : Qᵀ * Q = 1) (w : Fin n → ℝ),
        ∑ x : Fin n, (Q *ᵥ w) x ^ 2 = ∑ i : Fin n, w i ^ 2 := fun {Q} hQ w ↦ by
    have h1 : (Q *ᵥ w) ⬝ᵥ (Q *ᵥ w) = w ⬝ᵥ ((Qᵀ * Q) *ᵥ w) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
        dotProduct_comm _ w]
    simpa only [dotProduct, sq, hQ, Matrix.one_mulVec] using h1
  let v : Fin n → ℝ := fun x ↦ D.V x j
  let α : Fin n → ℝ := F.Vᵀ *ᵥ v
  have hVα : F.V *ᵥ α = v := by
    dsimp [α]; rw [Matrix.mulVec_mulVec, hFV_orth, Matrix.one_mulVec]
  have hv_norm : ∑ x : Fin n, v x ^ 2 = 1 := by
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, ← sq, Matrix.one_apply_eq] using
      congrFun (congrFun hDV j) j
  have hα_norm : ∑ i : Fin n, α i ^ 2 = 1 := by
    have hVt_orth : F.Vᵀᵀ * F.Vᵀ = 1 := by rw [Matrix.transpose_transpose]; exact hFV_orth
    exact (norm_sq_mulVec_of_orth hVt_orth v).trans hv_norm
  let u : Fin n → ℝ := fun i ↦ (lam i - D.s j ^ 2) * α i
  have hVu : F.V *ᵥ u = (Aᵀ * A) *ᵥ v - (D.s j ^ 2) • v := by
    have h1 : (Aᵀ * A) *ᵥ v = F.V *ᵥ (fun i ↦ lam i * α i) := by
      rw [hAtA, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      congr 1
      ext i
      simp [α, Matrix.mulVec_diagonal]
    have h2 : (D.s j ^ 2) • v = F.V *ᵥ (fun i ↦ D.s j ^ 2 * α i) := by
      rw [← hVα, ← Matrix.mulVec_smul]
      rfl
    rw [h1, h2, ← Matrix.mulVec_sub]
    congr 1
    ext i
    simp [u, sub_mul]
  let R := (Aᵀ * A) * D.V - D.V * Matrix.diagonal (fun k ↦ D.s k ^ 2)
  have hRj : ∀ x : Fin n, R x j = (F.V *ᵥ u) x := fun x ↦ by
    rw [hVu]
    simp only [R, v, Matrix.sub_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  have hsum_le_tr : ∑ i : Fin n, (lam i - D.s j ^ 2) ^ 2 * α i ^ 2 ≤ (Rᵀ * R).trace := by
    have h1 : ∑ i : Fin n, (lam i - D.s j ^ 2) ^ 2 * α i ^ 2 =
        ∑ x : Fin n, R x j ^ 2 := by
      simp_rw [hRj]
      rw [norm_sq_mulVec_of_orth hFV_orth' u]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp [u]; ring
    rw [h1]
    have htr : (Rᵀ * R).trace = ∑ k : Fin r, ∑ x : Fin n, R x k ^ 2 := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, ← sq]
    rw [htr]
    exact Finset.single_le_sum (fun k _ ↦ Finset.sum_nonneg fun x _ ↦ sq_nonneg (R x k))
      (Finset.mem_univ j)
  have huniv_ne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  obtain ⟨i₀, -, hi₀_min⟩ :=
    Finset.exists_min_image Finset.univ (fun i ↦ |lam i - D.s j ^ 2|) huniv_ne
  have hsq_le : |D.s j ^ 2 - lam i₀| ^ 2 ≤ (Rᵀ * R).trace := by
    calc |D.s j ^ 2 - lam i₀| ^ 2
        = |lam i₀ - D.s j ^ 2| ^ 2 * (∑ i : Fin n, α i ^ 2) := by
            rw [abs_sub_comm, hα_norm, mul_one]
      _ = ∑ i : Fin n, |lam i₀ - D.s j ^ 2| ^ 2 * α i ^ 2 := Finset.mul_sum _ _ _
      _ ≤ ∑ i : Fin n, (lam i - D.s j ^ 2) ^ 2 * α i ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have hle : |lam i₀ - D.s j ^ 2| ≤ |lam i - D.s j ^ 2| :=
              hi₀_min i (Finset.mem_univ i)
            have hsq : |lam i₀ - D.s j ^ 2| ^ 2 ≤ (lam i - D.s j ^ 2) ^ 2 := by
              rw [← sq_abs (lam i - D.s j ^ 2)]
              exact sq_le_sq.mpr (by rwa [abs_abs, abs_abs])
            exact mul_le_mul_of_nonneg_right hsq (sq_nonneg (α i))
      _ ≤ (Rᵀ * R).trace := hsum_le_tr
  exact ⟨F, i₀, hF, Real.le_sqrt_of_sq_le hsq_le⟩

/-- **Gram-Spectrum Perturbation Bound**: for any `m × n` real matrix `A` with `0 < n`, any
right-orthonormal `CompactSVD m n r` `D` (`D.Vᵀ * D.V = 1`), and any index `j : Fin r`, there exists
an eigenvalue `μ ∈ spectrum ℝ (Aᵀ * A)` within distance at most the Frobenius norm of the Gram
eigenvector residual `(Aᵀ * A) * D.V - D.V * diagonal (D.s · ^ 2)` from `D.s j ^ 2`. -/
theorem blockSVDPipeline_spectrum_sq_dist_le {m n r : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (hn : 0 < n)
    {D : CompactSVD m n r} (hDV : D.Vᵀ * D.V = 1) (j : Fin r) :
    ∃ μ ∈ spectrum ℝ (Aᵀ * A),
      |D.s j ^ 2 - μ| ≤
        Real.sqrt
          ((((Aᵀ * A) * D.V - D.V * Matrix.diagonal (fun k ↦ D.s k ^ 2))ᵀ *
            ((Aᵀ * A) * D.V - D.V * Matrix.diagonal (fun k ↦ D.s k ^ 2))).trace) := by
  obtain ⟨F, i₀, hF, hdist⟩ := exists_fullSVD_diag_sq_dist_le A hn hDV j
  obtain ⟨hFU, hFV, -, -, hFA⟩ := (FullSVD.isFullSVD_iff F A).mp hF
  have hFU_orth : F.Uᵀ * F.U = 1 := (Matrix.mem_orthogonalGroup_iff' _ ℝ).mp hFU
  have hFV_orth' : F.Vᵀ * F.V = 1 := (Matrix.mem_orthogonalGroup_iff' _ ℝ).mp hFV
  let lam : Fin n → ℝ := fun i ↦
    if hi : i.1 < m then F.s ⟨i.1, Nat.lt_min.2 ⟨hi, i.2⟩⟩ ^ 2 else 0
  have hsig_sq : F.sigmaMatrixᵀ * F.sigmaMatrix = Matrix.diagonal lam := by
    ext i k
    rw [Matrix.mul_apply]
    by_cases hik : i = k
    · subst hik
      rw [Matrix.diagonal_apply_eq]
      by_cases hi : i.1 < m
      · rw [Finset.sum_eq_single ⟨i.1, hi⟩]
        · simp [lam, hi, FullSVD.sigmaMatrix_apply, sq]
        · intro x _ hx
          have hne : x.1 ≠ i.1 := fun h ↦ hx (Fin.ext h)
          simp [FullSVD.sigmaMatrix_apply, hne]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · have hzero : ∀ x : Fin m, x.1 ≠ i.1 := fun x h ↦ hi (h ▸ x.2)
        simp [lam, hi, FullSVD.sigmaMatrix_apply, hzero]
    · rw [Matrix.diagonal_apply_ne _ hik]
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      by_cases hxi : x.1 = i.1
      · have hxk : x.1 ≠ k.1 := fun h ↦ hik (Fin.ext (hxi.symm.trans h))
        simp [FullSVD.sigmaMatrix_apply, hxk]
      · simp [FullSVD.sigmaMatrix_apply, hxi]
  have hAtA : Aᵀ * A = F.V * Matrix.diagonal lam * F.Vᵀ := by
    conv_lhs => rw [hFA, FullSVD.eval_def]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
    calc F.V * (F.sigmaMatrixᵀ * F.Uᵀ) * (F.U * F.sigmaMatrix * F.Vᵀ)
        = F.V * (F.sigmaMatrixᵀ * (F.Uᵀ * F.U) * F.sigmaMatrix) * F.Vᵀ := by
            simp only [Matrix.mul_assoc]
      _ = F.V * (F.sigmaMatrixᵀ * F.sigmaMatrix) * F.Vᵀ := by
            rw [hFU_orth, Matrix.mul_one]
      _ = F.V * Matrix.diagonal lam * F.Vᵀ := by rw [hsig_sq]
  refine ⟨lam i₀, ?_, hdist⟩
  rw [spectrum.mem_iff]
  intro hu
  obtain ⟨u, hu_eq⟩ := hu
  let w : Fin n → ℝ := fun x ↦ F.V x i₀
  have hVtw : F.Vᵀ *ᵥ w = Pi.single i₀ 1 := by
    ext k
    have hk := congrFun (congrFun hFV_orth' k) i₀
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at hk
    simp only [w, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.single_apply]
    rw [hk]
  have heig : (Aᵀ * A) *ᵥ w = lam i₀ • w := by
    rw [hAtA, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hVtw]
    have hdiag : Matrix.diagonal lam *ᵥ Pi.single i₀ (1 : ℝ) = Pi.single i₀ (lam i₀) := by
      ext k
      by_cases hk : k = i₀
      · subst hk; simp
      · simp [hk]
    rw [hdiag]
    ext x
    simp [w, Matrix.mulVec, dotProduct, Pi.single_apply, mul_comm]
  have hmul0 : ((algebraMap ℝ (Matrix (Fin n) (Fin n) ℝ)) (lam i₀) - Aᵀ * A) *ᵥ w = 0 := by
    rw [Matrix.sub_mulVec, heig]
    ext x
    simp [Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec]
  rw [← hu_eq] at hmul0
  have hw0 : w = 0 := by
    calc w = (1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ w := (Matrix.one_mulVec w).symm
      _ = ((↑u⁻¹ : Matrix (Fin n) (Fin n) ℝ) * ↑u) *ᵥ w := by simp
      _ = (↑u⁻¹ : Matrix (Fin n) (Fin n) ℝ) *ᵥ ((↑u : Matrix (Fin n) (Fin n) ℝ) *ᵥ w) :=
            (Matrix.mulVec_mulVec w _ _).symm
      _ = 0 := by rw [hmul0, Matrix.mulVec_zero]
  have h1 : (F.Vᵀ * F.V) i₀ i₀ = 1 := by rw [hFV_orth', Matrix.one_apply_eq]
  have h0 : (F.Vᵀ * F.V) i₀ i₀ = 0 := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    exact Finset.sum_eq_zero fun x _ ↦ by
      have hwx : w x = 0 := congrFun hw0 x
      simp [w] at hwx
      simp [hwx]
  linarith

/-- **Squared Singular-Value Perturbation Bound**: for any tall or square `m × n` real matrix `A`
(`hnm : n ≤ m`, such as `T = ensureTallMatrix A`), any right-orthonormal `CompactSVD m n r` `D`
(`D.Vᵀ * D.V = 1`), and any index `j : Fin r`, there exists `i : Fin n` such that
`|D.s j ^ 2 - (toEuclideanLin A).singularValues i ^ 2|` is at most the Frobenius norm of the Gram
eigenvector residual `(Aᵀ * A) * D.V - D.V * diagonal (D.s · ^ 2)`. -/
theorem blockSVDPipeline_singularValue_sq_dist_le {m n r : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (hnm : n ≤ m)
    {D : CompactSVD m n r} (hDV : D.Vᵀ * D.V = 1) (j : Fin r) :
    ∃ i : Fin n,
      |D.s j ^ 2 - (toEuclideanLin A).singularValues i ^ 2| ≤
        Real.sqrt
          ((((Aᵀ * A) * D.V - D.V * Matrix.diagonal (fun k ↦ D.s k ^ 2))ᵀ *
            ((Aᵀ * A) * D.V - D.V * Matrix.diagonal (fun k ↦ D.s k ^ 2))).trace) := by
  have hn : 0 < n := Nat.pos_of_ne_zero fun hn0 ↦ by
    subst hn0
    have hjj := congrFun (congrFun hDV j) j
    simp [Matrix.mul_apply] at hjj
  obtain ⟨F, i₀, hF, hdist⟩ := exists_fullSVD_diag_sq_dist_le A hn hDV j
  have hi₀m : i₀.1 < m := Nat.lt_of_lt_of_le i₀.2 hnm
  let i' : Fin (min m n) := ⟨i₀.1, Nat.lt_min.2 ⟨hi₀m, i₀.2⟩⟩
  have hlam : (if hi : i₀.1 < m then F.s ⟨i₀.1, Nat.lt_min.2 ⟨hi, i₀.2⟩⟩ ^ 2 else 0) =
      (toEuclideanLin A).singularValues i₀ ^ 2 := by
    rw [dite_eq_left_of_eq_true (eq_true hi₀m)]
    have hsv := hF.singularValues_eq i'
    change F.s i' ^ 2 = (toEuclideanLin A).singularValues i₀ ^ 2
    exact congrArg (· ^ 2) hsv
  refine ⟨i₀, ?_⟩
  simpa only [hlam] using hdist

private abbrev pipelineWitnessMatrix : Matrix (Fin 4) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 2 then 1 else if i = 1 ∧ j = 0 then 4 else if i = 1 ∧ j = 1 then 1
    else if i = 2 ∧ j = 1 then 2 else if i = 2 ∧ j = 2 then 1
    else if i = 3 ∧ j = 0 then 1 else if i = 3 ∧ j = 2 then 1 else 0

private lemma pipelineWitnessMatrix_props :
    let A := pipelineWitnessMatrix
    rowNormVec A 0 < rowNormVec A 1 ∧
    normSortRowPerm A 0 = 1 ∧
    (∀ j : Fin 3, normSortColPerm A j = j) ∧
    frobColCut (2 / 3) (normSortMatrix A) = 1 ∧
    (Aᵀ * A).PosDef := by
  let A := pipelineWitnessMatrix
  let S := normSortMatrix A
  let c := frobColCut (2 / 3) S
  have hrow0 : rowNormVec A 0 = 1 := by
    rw [rowNormVec_apply, Fin.sum_univ_three]; simp [A]
  have hrow1 : rowNormVec A 1 = Real.sqrt 17 := by
    rw [rowNormVec_apply, Fin.sum_univ_three]; simp [A]; norm_num
  have hrow2 : rowNormVec A 2 = Real.sqrt 5 := by
    rw [rowNormVec_apply, Fin.sum_univ_three]; simp [A]; norm_num
  have hrow3 : rowNormVec A 3 = Real.sqrt 2 := by
    rw [rowNormVec_apply, Fin.sum_univ_three]; simp [A]; norm_num
  have hcol0 : colNormVec A 0 = Real.sqrt 17 := by
    rw [colNormVec_apply, Fin.sum_univ_four]; simp [A]; norm_num
  have hcol1 : colNormVec A 1 = Real.sqrt 5 := by
    rw [colNormVec_apply, Fin.sum_univ_four]; simp [A]; norm_num
  have hcol2 : colNormVec A 2 = Real.sqrt 3 := by
    rw [colNormVec_apply, Fin.sum_univ_four]; simp [A]; norm_num
  have hstrict_col : StrictAnti (fun j ↦ colNormVec A j) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> try exact absurd hij (by decide)
    · change colNormVec A 1 < colNormVec A 0
      rw [hcol1, hcol0]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    · change colNormVec A 2 < colNormVec A 0
      rw [hcol2, hcol0]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    · change colNormVec A 2 < colNormVec A 1
      rw [hcol2, hcol1]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hanti_col : Antitone ((fun j ↦ colNormVec A j) ∘ normSortColPerm A) := by
    have h := normSortMatrix_colNormVec_antitone A
    have heq : (fun j ↦ colNormVec S j) = (fun j ↦ colNormVec A j) ∘ normSortColPerm A :=
      funext fun j ↦ normSortMatrix_colNormVec A j
    rwa [heq] at h
  have hmono_col : StrictMono (normSortColPerm A) := fun i j hij ↦ by
    by_contra hnot
    rcases eq_or_lt_of_le (le_of_not_gt hnot) with heq | hlt
    · exact hij.ne ((normSortColPerm A).injective heq.symm)
    · exact absurd (hanti_col hij.le) (not_le_of_gt (hstrict_col hlt))
  have hcol_id : ∀ j : Fin 3, normSortColPerm A j = j := by
    have h01 : (normSortColPerm A 0).val < (normSortColPerm A 1).val :=
      Fin.lt_def.mp (hmono_col (by decide))
    have h12 : (normSortColPerm A 1).val < (normSortColPerm A 2).val :=
      Fin.lt_def.mp (hmono_col (by decide))
    have h2_lt := (normSortColPerm A 2).isLt
    intro j; fin_cases j
    · exact Fin.ext (show (normSortColPerm A 0).val = 0 by omega)
    · exact Fin.ext (show (normSortColPerm A 1).val = 1 by omega)
    · exact Fin.ext (show (normSortColPerm A 2).val = 2 by omega)
  have hrow_top : normSortRowPerm A 0 = 1 := by
    by_contra hne
    let k := (normSortRowPerm A).symm 1
    have hk : rowNormVec S k ≤ rowNormVec S 0 :=
      normSortMatrix_rowNormVec_antitone A (Fin.zero_le k)
    rw [normSortMatrix_rowNormVec, normSortMatrix_rowNormVec, Equiv.apply_symm_apply, hrow1] at hk
    have hlt17 : rowNormVec A (normSortRowPerm A 0) < Real.sqrt 17 := by
      generalize hr : normSortRowPerm A 0 = r at hne ⊢
      fin_cases r
      · change rowNormVec A 0 < Real.sqrt 17
        rw [hrow0]; exact Real.lt_sqrt_of_sq_lt (by norm_num)
      · exact absurd rfl hne
      · change rowNormVec A 2 < Real.sqrt 17
        rw [hrow2]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      · change rowNormVec A 3 < Real.sqrt 17
        rw [hrow3]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    exact not_lt_of_ge hk hlt17
  have hcol_sum : ∀ j : Fin 3, ∑ i : Fin 4, S i j ^ 2 = ∑ i : Fin 4, A i j ^ 2 := fun j ↦ by
    change ∑ i : Fin 4, normSortMatrix A i j ^ 2 = ∑ i : Fin 4, A i j ^ 2
    simp only [normSortMatrix_apply, hcol_id]
    exact Equiv.sum_comp (normSortRowPerm A) fun i ↦ A i j ^ 2
  have htrA : (Aᵀ * A).trace = 25 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_three, Fin.sum_univ_four, A, Matrix.of_apply, Fin.isValue]
    norm_num
  have htrS : (Sᵀ * S).trace = 25 := by rw [normSortMatrix_trace_transpose_mul_self, htrA]
  have hc_pos : 1 ≤ c := frobColCut_pos_of_pos (by norm_num) (by norm_num) fun hS0 ↦ by
    have h0 : (Sᵀ * S).trace = 0 := by
      rw [hS0, Matrix.transpose_zero, Matrix.zero_mul, trace_zero]
    linarith
  have hc_le1 : c ≤ 1 := by
    by_contra hgt
    have hlt : 1 < c := Nat.lt_of_not_ge hgt
    have hmin := frobColCut_minimal (by norm_num : (2 / 3 : ℝ) ≤ 1) S hlt
    have hp1 : colPrefixFrobeniusSq S 1 (hlt.le.trans (frobColCut_le_cols (2 / 3) S)) = 17 := by
      rw [colPrefixFrobeniusSq_def, Fin.sum_univ_one]
      change ∑ i : Fin 4, S i 0 ^ 2 = 17
      rw [hcol_sum 0, Fin.sum_univ_four]; simp [A]; norm_num
    rw [hp1, htrS] at hmin; norm_num at hmin
  have hAtA_pd : (Aᵀ * A).PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    have hsym : (Aᵀ * A).IsSymm := by
      rw [IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]
    refine ⟨Matrix.isHermitian_iff_isSymm.mpr hsym, fun x hx ↦ ?_⟩
    have hq : star x ⬝ᵥ ((Aᵀ * A) *ᵥ x) =
        x 2 ^ 2 + (4 * x 0 + x 1) ^ 2 + (2 * x 1 + x 2) ^ 2 + (x 0 + x 2) ^ 2 := by
      have hm1 : star x ⬝ᵥ ((Aᵀ * A) *ᵥ x) = (A *ᵥ x) ⬝ᵥ (A *ᵥ x) := by
        rw [star_trivial, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
          Matrix.vecMul_transpose]
      rw [hm1, dotProduct, Fin.sum_univ_four]
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, A,
        Matrix.of_apply, Fin.isValue]
      norm_num; ring
    rw [hq]; by_contra hle; push Not at hle
    have hx2 : x 2 ^ 2 = 0 := by
      nlinarith [sq_nonneg (4 * x 0 + x 1), sq_nonneg (2 * x 1 + x 2), sq_nonneg (x 0 + x 2)]
    have hx02 : (x 0 + x 2) ^ 2 = 0 := by
      nlinarith [sq_nonneg (x 2), sq_nonneg (4 * x 0 + x 1), sq_nonneg (2 * x 1 + x 2)]
    have hx12 : (2 * x 1 + x 2) ^ 2 = 0 := by
      nlinarith [sq_nonneg (x 2), sq_nonneg (4 * x 0 + x 1), sq_nonneg (x 0 + x 2)]
    have h2 := sq_eq_zero_iff.mp hx2
    have h0 : x 0 = 0 := by linarith [sq_eq_zero_iff.mp hx02]
    have h1 : x 1 = 0 := by linarith [sq_eq_zero_iff.mp hx12]
    exact hx (funext fun j ↦ by fin_cases j <;> simp [h0, h1, h2])
  exact ⟨by rw [hrow0, hrow1]; exact Real.lt_sqrt_of_sq_lt (by norm_num),
    hrow_top, hcol_id, le_antisymm hc_le1 hc_pos, hAtA_pd⟩

private lemma blockSVDPipeline_fin4_fin3_from_frob
    (T : Matrix (Fin 4) (Fin 3) ℝ) (hT : T = pipelineWitnessMatrix)
    (hFrob :
      let S := normSortMatrix T
      let c := frobColCut (2 / 3) S
      let hcm := frobColCut_le_rows_of_tall (2 / 3) S (by decide : 3 ≤ 4)
      let hcn := frobColCut_le_cols (2 / 3) S
      let B := partitionSquareTopLeft hcm hcn S
      ∃ H₀ : Matrix (Fin c ⊕ Fin (3 - c)) (Fin c ⊕ Fin (3 - c)) ℝ,
        H₀.IsSymm ∧ H₀ * H₀ = 1 ∧ H₀ ∈ Matrix.orthogonalGroup (Fin c ⊕ Fin (3 - c)) ℝ ∧
        (B * H₀).toBlocks₁₂ = 0 ∧
        Filter.Tendsto (fun k ↦ blockNondiagonality (traceTrickIter k ((B * H₀)ᵀ * (B * H₀))))
          Filter.atTop (nhds 0) ∧
        ∀ k : ℕ,
          let Gk := traceTrickIter k ((B * H₀)ᵀ * (B * H₀))
          ∃ (r : ℕ) (D : CompactSVD 4 3 r),
            (∀ i, 0 < D.s i) ∧ D.IsCompactSVD (T * D.V * D.Vᵀ) ∧
            ((T - D.eval)ᵀ * (T - D.eval)).trace = Gk.toBlocks₂₂.trace) :
    let A := pipelineWitnessMatrix
    let S := normSortMatrix A
    let c := frobColCut (2 / 3) S
    let hcm := frobColCut_le_rows_of_tall (2 / 3) S (by decide : 3 ≤ 4)
    let hcn := frobColCut_le_cols (2 / 3) S
    let B := partitionSquareTopLeft hcm hcn S
    ∃ H₀ : Matrix (Fin c ⊕ Fin (3 - c)) (Fin c ⊕ Fin (3 - c)) ℝ,
      H₀.IsSymm ∧ H₀ * H₀ = 1 ∧ H₀ ∈ Matrix.orthogonalGroup (Fin c ⊕ Fin (3 - c)) ℝ ∧
      (B * H₀).toBlocks₁₂ = 0 ∧
      let G₀ := (B * H₀)ᵀ * (B * H₀)
      G₀.PosDef ∧ G₀.toBlocks₁₂ ≠ 0 ∧
      (traceTrickIter 1 G₀).toBlocks₂₂.trace < G₀.toBlocks₂₂.trace ∧
      Filter.Tendsto (fun k ↦ blockNondiagonality (traceTrickIter k G₀))
        Filter.atTop (nhds 0) ∧
      ∀ k : ℕ,
        let Gk := traceTrickIter k G₀
        ∃ (r : ℕ) (D : CompactSVD 4 3 r),
          (∀ i, 0 < D.s i) ∧ D.IsCompactSVD (A * D.V * D.Vᵀ) ∧
          ((A - D.eval)ᵀ * (A - D.eval)).trace = Gk.toBlocks₂₂.trace := by
  subst hT
  let A := pipelineWitnessMatrix
  obtain ⟨-, hrow_top, hcol_id, hc_eq, hAtA_pd⟩ := pipelineWitnessMatrix_props
  let S := normSortMatrix A
  let c := frobColCut (2 / 3) S
  let hcm := frobColCut_le_rows_of_tall (2 / 3) S (by decide : 3 ≤ 4)
  let hcn := frobColCut_le_cols (2 / 3) S
  let B := partitionSquareTopLeft hcm hcn S
  have hc_val : c = 1 := hc_eq
  obtain ⟨H₀, hsymm, hsq, horth, hB12, htend, hiter⟩ := hFrob
  let G₀ := (B * H₀)ᵀ * (B * H₀)
  let ec : Fin c ⊕ Fin (3 - c) ≃ Fin 3 :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hcn))
  let er : Fin c ⊕ Fin (4 - c) ≃ Fin 4 :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hcm))
  have hBtB : Bᵀ * B = (Aᵀ * A).submatrix ec ec := by
    ext x y
    rw [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.mul_apply]
    refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
      (Equiv.sum_comp (er.trans (normSortRowPerm A)) fun i ↦ A i (ec x) * A i (ec y))
    dsimp only [B, S]
    rw [Matrix.transpose_apply, partitionSquareTopLeft_normSortMatrix_eq,
      blockPartitionMatrix_apply, blockPartitionMatrix_apply, hcol_id, hcol_id]
    rfl
  have hBtB_pd : (Bᵀ * B).PosDef := hBtB ▸ hAtA_pd.submatrix ec.injective
  have hH₀_inv : Function.Injective H₀.mulVec := fun u v huv ↦ by
    have hHtH : H₀ᵀ * H₀ = 1 := (Matrix.mem_orthogonalGroup_iff' _ ℝ).mp horth
    calc u = (1 : Matrix _ _ ℝ) *ᵥ u := (Matrix.one_mulVec u).symm
      _ = (H₀ᵀ * H₀) *ᵥ u := by rw [hHtH]
      _ = H₀ᵀ *ᵥ (H₀ *ᵥ u) := (Matrix.mulVec_mulVec u H₀ᵀ H₀).symm
      _ = H₀ᵀ *ᵥ (H₀ *ᵥ v) := by rw [huv]
      _ = (H₀ᵀ * H₀) *ᵥ v := Matrix.mulVec_mulVec v H₀ᵀ H₀
      _ = v := by rw [hHtH, Matrix.one_mulVec]
  have hG₀_pd : G₀.PosDef := by
    have h1 : G₀ = H₀ᵀ * (Bᵀ * B) * H₀ := by
      dsimp [G₀]; rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
    rw [h1]
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      hBtB_pd.conjTranspose_mul_mul_same hH₀_inv
  have hoff_ne : G₀.toBlocks₁₂ ≠ 0 := by
    intro hG12_0
    let i₀ : Fin c := ⟨0, by rw [hc_val]; decide⟩
    have hc_lt : c < 2 := by rw [hc_val]; decide
    have hfin_c : ∀ i : Fin c, i = i₀ := fun i ↦
      Fin.ext (by have := lt_trans i.2 hc_lt; omega)
    have hB_row : ∀ x : Fin c ⊕ Fin (3 - c), B (Sum.inl i₀) x =
        (if ec x = 0 then 4 else if ec x = 1 then 1 else 0) := fun x ↦ by
      dsimp only [B, S]
      rw [partitionSquareTopLeft_def, Matrix.submatrix_apply]
      have her0 : er (Sum.inl i₀) = 0 := Fin.ext rfl
      change normSortMatrix A (er (Sum.inl i₀)) (ec x) = _
      rw [her0, normSortMatrix_apply, hrow_top, hcol_id]
      generalize ec x = j; fin_cases j <;> simp [A]
    let d := (B * H₀) (Sum.inl i₀) (Sum.inl i₀)
    have hb_prop : ∀ x : Fin c ⊕ Fin (3 - c),
        B (Sum.inl i₀) x = d * H₀ x (Sum.inl i₀) := fun x ↦ by
      have hBHt : ((B * H₀) * H₀ᵀ) (Sum.inl i₀) x = B (Sum.inl i₀) x := by
        rw [Matrix.mul_assoc, (Matrix.mem_orthogonalGroup_iff _ ℝ).mp horth, Matrix.mul_one]
      rw [← hBHt, Matrix.mul_apply, Fintype.sum_sum_type]
      have hinr :
          ∑ j : Fin (3 - c), (B * H₀) (Sum.inl i₀) (Sum.inr j) * H₀ᵀ (Sum.inr j) x = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by
          have hz : (B * H₀) (Sum.inl i₀) (Sum.inr j) = 0 :=
            congrFun (congrFun hB12 i₀) j
          rw [hz, zero_mul]
      have hinl : ∑ i : Fin c, (B * H₀) (Sum.inl i₀) (Sum.inl i) * H₀ᵀ (Sum.inl i) x =
          d * H₀ x (Sum.inl i₀) := by
        rw [Finset.sum_eq_single i₀ (fun i _ hi ↦ absurd (hfin_c i) hi)
          (fun h ↦ absurd (Finset.mem_univ i₀) h)]
        rfl
      rw [hinr, add_zero, hinl]
    have hG₀_symm : G₀.IsSymm := by
      dsimp [G₀]; rw [IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]
    have hG21_0 : G₀.toBlocks₂₁ = 0 := by
      ext j i
      change G₀ (Sum.inr j) (Sum.inl i) = 0
      rw [hG₀_symm.apply]
      exact congrFun (congrFun hG12_0 i) j
    have hBtBH : (Bᵀ * B) * H₀ = H₀ * G₀ := by
      have hconj : H₀ᵀ * (Bᵀ * B) * H₀ = G₀ := by
        dsimp [G₀]; rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      calc (Bᵀ * B) * H₀ = (H₀ * H₀ᵀ) * (Bᵀ * B) * H₀ := by
            rw [(Matrix.mem_orthogonalGroup_iff _ ℝ).mp horth, Matrix.one_mul]
        _ = H₀ * (H₀ᵀ * (Bᵀ * B) * H₀) := by simp only [Matrix.mul_assoc]
        _ = H₀ * G₀ := by rw [hconj]
    let x₂ : Fin c ⊕ Fin (3 - c) := ec.symm 2
    have hx₂_ec : ec x₂ = 2 := Equiv.apply_symm_apply ec 2
    have hbx₂ : B (Sum.inl i₀) x₂ = 0 := by rw [hB_row x₂, hx₂_ec]; norm_num
    have hrhs : d * ((H₀ * G₀) x₂ (Sum.inl i₀)) = 0 := by
      rw [Matrix.mul_apply, Fintype.sum_sum_type]
      have hinr : ∑ j : Fin (3 - c), H₀ x₂ (Sum.inr j) * G₀ (Sum.inr j) (Sum.inl i₀) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by
          have hz : G₀ (Sum.inr j) (Sum.inl i₀) = 0 := congrFun (congrFun hG21_0 j) i₀
          rw [hz, mul_zero]
      have hinl : ∑ i : Fin c, H₀ x₂ (Sum.inl i) * G₀ (Sum.inl i) (Sum.inl i₀) =
          H₀ x₂ (Sum.inl i₀) * G₀ (Sum.inl i₀) (Sum.inl i₀) :=
        Finset.sum_eq_single i₀ (fun i _ hi ↦ absurd (hfin_c i) hi)
          (fun h ↦ absurd (Finset.mem_univ i₀) h)
      rw [hinr, add_zero, hinl, ← mul_assoc, ← hb_prop x₂, hbx₂, zero_mul]
    have hlhs : d * (((Bᵀ * B) * H₀) x₂ (Sum.inl i₀)) = 6 := by
      rw [Matrix.mul_apply, Finset.mul_sum]
      have hsum : ∑ y : Fin c ⊕ Fin (3 - c), d * ((Bᵀ * B) x₂ y * H₀ y (Sum.inl i₀)) =
          ∑ y : Fin c ⊕ Fin (3 - c), (Aᵀ * A) 2 (ec y) * B (Sum.inl i₀) y :=
        Finset.sum_congr rfl fun y _ ↦ by
          have heval : (Bᵀ * B) x₂ y = (Aᵀ * A) 2 (ec y) := by
            rw [hBtB, Matrix.submatrix_apply, hx₂_ec]
          rw [heval, show d * ((Aᵀ * A) 2 (ec y) * H₀ y (Sum.inl i₀)) =
            (Aᵀ * A) 2 (ec y) * (d * H₀ y (Sum.inl i₀)) by ring, ← hb_prop y]
      rw [hsum]
      have hsum3 : ∑ y : Fin c ⊕ Fin (3 - c), (Aᵀ * A) 2 (ec y) * B (Sum.inl i₀) y =
          ∑ j : Fin 3, (Aᵀ * A) 2 j * (if j = 0 then 4 else if j = 1 then 1 else 0) := by
        simp_rw [hB_row]
        exact Equiv.sum_comp ec fun j ↦ (Aᵀ * A) 2 j *
          (if j = 0 then 4 else if j = 1 then 1 else 0)
      rw [hsum3, Fin.sum_univ_three]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four, A,
        Matrix.of_apply, Fin.isValue]
      norm_num
    rw [hBtBH] at hlhs
    linarith
  have hG₀_symm : G₀.IsSymm := by
    dsimp [G₀]; rw [IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hgt11 := traceTrickStep_block11_trace_gt_of_offDiag_ne_zero hG₀_symm hoff_ne
  have hlt22 : (traceTrickIter 1 G₀).toBlocks₂₂.trace < G₀.toBlocks₂₂.trace := by
    have h1 : traceTrickIter 1 G₀ = traceTrickStep G₀ := by
      rw [traceTrickIter_succ, traceTrickIter_zero]
    have hsum0 := toBlocks_trace_add G₀
    have hsum1 := toBlocks_trace_add (traceTrickStep G₀)
    have htr1 : (traceTrickStep G₀).trace = G₀.trace := by
      rw [← h1]; exact trace_traceTrickIter 1 G₀
    rw [h1]
    linarith
  exact ⟨H₀, hsymm, hsq, horth, hB12, hG₀_pd, hoff_ne, hlt22, htend, hiter⟩

/-- **Concrete intended-domain `4 × 3` rectangular witness**:
there exists a full-column-rank `4 × 3` matrix `A` with unsorted row norms (`rowNormVec A 0 <
rowNormVec A 1`) such that:
1. `ensureTallMatrix A = A` and `(Aᵀ * A).PosDef`;
2. `c = frobColCut (2 / 3) (normSortMatrix A) = 1` satisfies `1 ≤ c` and `c ≤ 3 - c`;
3. `B = partitionSquareTopLeft hcm hcn (normSortMatrix A)` has `B.toBlocks₁₂ ≠ 0` prior to
   upper-right block annihilation;
4. instantiating `blockSVDPipeline_frobTwoThirds A` yields a symmetric involutory orthogonal
   generalized block Householder matrix `H₀` satisfying `(B * H₀).toBlocks₁₂ = 0` such that the
   initialized Gram matrix `G₀ = (B * H₀)ᵀ * (B * H₀)` is positive definite with
   `G₀.toBlocks₁₂ ≠ 0`, one trace-trick step strictly decreases the Frobenius reconstruction error
   `(traceTrickIter 1 G₀).toBlocks₂₂.trace < G₀.toBlocks₂₂.trace`,
   `blockNondiagonality (traceTrickIter k G₀) → 0` as `k → ∞`, and every iteration `k` yields a
   `CompactSVD 4 3 r` of `A * D.V * D.Vᵀ` with exact Frobenius error `G_k.toBlocks₂₂.trace`. -/
theorem blockSVDPipeline_fin4_fin3_witness :
    ∃ A : Matrix (Fin 4) (Fin 3) ℝ,
      let S := normSortMatrix A
      let c := frobColCut (2 / 3) S
      let hcm := frobColCut_le_rows_of_tall (2 / 3) S (by decide : 3 ≤ 4)
      let hcn := frobColCut_le_cols (2 / 3) S
      let B := partitionSquareTopLeft hcm hcn S
      ensureTallMatrix A = A ∧
      rowNormVec A 0 < rowNormVec A 1 ∧
      (Aᵀ * A).PosDef ∧
      c = 1 ∧ c ≤ 3 - c ∧ B.toBlocks₁₂ ≠ 0 ∧
      ∃ H₀ : Matrix (Fin c ⊕ Fin (3 - c)) (Fin c ⊕ Fin (3 - c)) ℝ,
        H₀.IsSymm ∧ H₀ * H₀ = 1 ∧ H₀ ∈ Matrix.orthogonalGroup (Fin c ⊕ Fin (3 - c)) ℝ ∧
        (B * H₀).toBlocks₁₂ = 0 ∧
        let G₀ := (B * H₀)ᵀ * (B * H₀)
        G₀.PosDef ∧ G₀.toBlocks₁₂ ≠ 0 ∧
        (traceTrickIter 1 G₀).toBlocks₂₂.trace < G₀.toBlocks₂₂.trace ∧
        Filter.Tendsto (fun k ↦ blockNondiagonality (traceTrickIter k G₀))
          Filter.atTop (nhds 0) ∧
        ∀ k : ℕ,
          let Gk := traceTrickIter k G₀
          ∃ (r : ℕ) (D : CompactSVD 4 3 r),
            (∀ i, 0 < D.s i) ∧ D.IsCompactSVD (A * D.V * D.Vᵀ) ∧
            ((A - D.eval)ᵀ * (A - D.eval)).trace = Gk.toBlocks₂₂.trace := by
  let A := pipelineWitnessMatrix
  obtain ⟨hrow_lt, hrow_top, hcol_id, hc_eq, hAtA_pd⟩ := pipelineWitnessMatrix_props
  let S := normSortMatrix A
  let c := frobColCut (2 / 3) S
  let hcm := frobColCut_le_rows_of_tall (2 / 3) S (by decide : 3 ≤ 4)
  let hcn := frobColCut_le_cols (2 / 3) S
  let B := partitionSquareTopLeft hcm hcn S
  have hc_val : c = 1 := hc_eq
  have hcol_A : ∀ j : Fin 3, normSortColPerm A j = j := hcol_id
  have hc_bound : c ≤ 3 - c := by rw [hc_val]; decide
  have hTA : ensureTallMatrix A = A := by
    ext i j; rw [ensureTallMatrix_of_le (by decide)]; rfl
  refine ⟨A, hTA, hrow_lt, hAtA_pd, hc_val, hc_bound, ?_, ?_⟩
  · let z1 : Fin c := ⟨0, by rw [hc_val]; decide⟩
    let z2 : Fin (3 - c) := ⟨0, by rw [hc_val]; decide⟩
    have hB01 : B.toBlocks₁₂ z1 z2 = 1 := by
      change partitionSquareTopLeft hcm hcn (normSortMatrix A) (Sum.inl z1) (Sum.inr z2) = 1
      rw [partitionSquareTopLeft_apply_inl_inr, normSortMatrix_apply]
      have hz1 : Fin.castLE hcm z1 = 0 := Fin.ext rfl
      have hz2 : Fin.cast (Nat.add_sub_of_le hcn) (Fin.natAdd c z2) = 1 :=
        Fin.ext (show c + 0 = 1 by rw [hc_val])
      rw [hz1, hz2, hrow_top, hcol_A 1]; simp [A]
    intro h0; have := congrFun (congrFun h0 z1) z2; rw [hB01] at this; norm_num at this
  · obtain ⟨-, -, -, -, -, _, H₀, -, hsymm, hsq, horth, hB12, -, htend, hiter⟩ :=
      blockSVDPipeline_frobTwoThirds A
    exact blockSVDPipeline_fin4_fin3_from_frob (ensureTallMatrix A) hTA
      ⟨H₀, hsymm, hsq, horth, hB12, htend, fun k ↦ by
        obtain ⟨r, D, hpos, hisSVD, -, herr22, -⟩ := hiter k
        exact ⟨r, D, hpos, hisSVD, herr22⟩⟩

private lemma blockSVDPipeline_fin3_id_from_frob
    (T : Matrix (Fin 3) (Fin 3) ℝ) (hT : T = (1 : Matrix (Fin 3) (Fin 3) ℝ))
    (hFrob :
      let S := normSortMatrix T
      let c := frobColCut (2 / 3) S
      let hcm := frobColCut_le_rows_of_tall (2 / 3) S (by decide : 3 ≤ 3)
      let hcn := frobColCut_le_cols (2 / 3) S
      let B := partitionSquareTopLeft hcm hcn S
      ∃ H₀ : Matrix (Fin c ⊕ Fin (3 - c)) (Fin c ⊕ Fin (3 - c)) ℝ,
        H₀.IsSymm ∧ H₀ * H₀ = 1 ∧ H₀ ∈ Matrix.orthogonalGroup (Fin c ⊕ Fin (3 - c)) ℝ ∧
        (B * H₀).toBlocks₁₂ = 0 ∧
        Antitone (fun k ↦ (traceTrickIter k ((B * H₀)ᵀ * (B * H₀))).toBlocks₂₂.trace) ∧
        Filter.Tendsto (fun k ↦ blockNondiagonality (traceTrickIter k ((B * H₀)ᵀ * (B * H₀))))
          Filter.atTop (nhds 0) ∧
        ∀ k : ℕ,
          let Gk := traceTrickIter k ((B * H₀)ᵀ * (B * H₀))
          ∃ (r : ℕ) (D : CompactSVD 3 3 r),
            (∀ i, 0 < D.s i) ∧ D.IsCompactSVD (T * D.V * D.Vᵀ) ∧
            ((T - D.eval)ᵀ * (T - D.eval)).trace = Gk.toBlocks₂₂.trace ∧
            (((Tᵀ * T) * D.V - D.V * Matrix.diagonal (fun i ↦ D.s i ^ 2))ᵀ *
                ((Tᵀ * T) * D.V - D.V * Matrix.diagonal (fun i ↦ D.s i ^ 2))).trace ≤
              blockNondiagonality Gk ^ 2) :
    let I₃ : Matrix (Fin 3) (Fin 3) ℝ := 1
    let S := normSortMatrix I₃
    let c := frobColCut (2 / 3) S
    let hcm := frobColCut_le_rows_of_tall (2 / 3) S (by decide : 3 ≤ 3)
    let hcn := frobColCut_le_cols (2 / 3) S
    let B := partitionSquareTopLeft hcm hcn S
    ∃ H₀ : Matrix (Fin c ⊕ Fin (3 - c)) (Fin c ⊕ Fin (3 - c)) ℝ,
      H₀.IsSymm ∧ H₀ * H₀ = 1 ∧ H₀ ∈ Matrix.orthogonalGroup (Fin c ⊕ Fin (3 - c)) ℝ ∧
      (B * H₀).toBlocks₁₂ = 0 ∧
      Antitone (fun k ↦ (traceTrickIter k ((B * H₀)ᵀ * (B * H₀))).toBlocks₂₂.trace) ∧
      Filter.Tendsto (fun k ↦ blockNondiagonality (traceTrickIter k ((B * H₀)ᵀ * (B * H₀))))
        Filter.atTop (nhds 0) ∧
      ∀ k : ℕ,
        let Gk := traceTrickIter k ((B * H₀)ᵀ * (B * H₀))
        ∃ (r : ℕ) (D : CompactSVD 3 3 r),
          (∀ i, 0 < D.s i) ∧ D.IsCompactSVD (I₃ * D.V * D.Vᵀ) ∧
          ((I₃ - D.eval)ᵀ * (I₃ - D.eval)).trace = Gk.toBlocks₂₂.trace ∧
          (((I₃ᵀ * I₃) * D.V - D.V * Matrix.diagonal (fun i ↦ D.s i ^ 2))ᵀ *
              ((I₃ᵀ * I₃) * D.V - D.V * Matrix.diagonal (fun i ↦ D.s i ^ 2))).trace ≤
            blockNondiagonality Gk ^ 2 := by
  subst hT
  exact hFrob

/-- **Concrete `3 × 3` identity witness with `3 - c < c`**:
for `I₃ = (1 : Matrix (Fin 3) (Fin 3) ℝ)`, the `2 / 3`-Frobenius column cut satisfies
`c = frobColCut (2 / 3) (normSortMatrix I₃) = 2` (so `3 - c = 1 < 2 = c`), and instantiating
`blockSVDPipeline_frobTwoThirds I₃` yields a symmetric involutory orthogonal generalized block
Householder matrix `H₀` with `(B * H₀).toBlocks₁₂ = 0`, monotone residual trace reduction,
global nondiagonality convergence `blockNondiagonality → 0`, and valid per-iteration
`CompactSVD 3 3 r` approximations. -/
theorem blockSVDPipeline_fin3_id_witness :
    let I₃ : Matrix (Fin 3) (Fin 3) ℝ := 1
    let S := normSortMatrix I₃
    let c := frobColCut (2 / 3) S
    let hcm := frobColCut_le_rows_of_tall (2 / 3) S (by decide : 3 ≤ 3)
    let hcn := frobColCut_le_cols (2 / 3) S
    let B := partitionSquareTopLeft hcm hcn S
    ensureTallMatrix I₃ = I₃ ∧
    c = 2 ∧ 3 - c < c ∧
    ∃ H₀ : Matrix (Fin c ⊕ Fin (3 - c)) (Fin c ⊕ Fin (3 - c)) ℝ,
      H₀.IsSymm ∧ H₀ * H₀ = 1 ∧ H₀ ∈ Matrix.orthogonalGroup (Fin c ⊕ Fin (3 - c)) ℝ ∧
      (B * H₀).toBlocks₁₂ = 0 ∧
      let G₀ := (B * H₀)ᵀ * (B * H₀)
      Antitone (fun k ↦ (traceTrickIter k G₀).toBlocks₂₂.trace) ∧
      Filter.Tendsto (fun k ↦ blockNondiagonality (traceTrickIter k G₀)) Filter.atTop (nhds 0) ∧
      ∀ k : ℕ,
        let Gk := traceTrickIter k G₀
        ∃ (r : ℕ) (D : CompactSVD 3 3 r),
          (∀ i, 0 < D.s i) ∧ D.IsCompactSVD (I₃ * D.V * D.Vᵀ) ∧
          ((I₃ - D.eval)ᵀ * (I₃ - D.eval)).trace = Gk.toBlocks₂₂.trace ∧
          (((I₃ᵀ * I₃) * D.V - D.V * Matrix.diagonal (fun i ↦ D.s i ^ 2))ᵀ *
              ((I₃ᵀ * I₃) * D.V - D.V * Matrix.diagonal (fun i ↦ D.s i ^ 2))).trace ≤
            blockNondiagonality Gk ^ 2 := by
  intro I₃ S c hcm hcn B
  have hTI : ensureTallMatrix I₃ = I₃ := by
    ext i j; rw [ensureTallMatrix_of_le (by decide)]; rfl
  have hc_id : c = 2 := by
    change frobColCut (2 / 3) S = 2
    have htrI : (I₃ᵀ * I₃).trace = 3 := by
      simp [I₃, Matrix.trace]
    have htrS : (Sᵀ * S).trace = 3 :=
      (normSortMatrix_trace_transpose_mul_self I₃).trans htrI
    have hcolI : ∀ j : Fin 3, colNormVec I₃ j = 1 := fun j ↦ by
      rw [colNormVec_apply, Fin.sum_univ_three]
      fin_cases j <;> simp [I₃]
    have hcolS_sq : ∀ j : Fin 3, ∑ i : Fin 3, S i j ^ 2 = 1 := fun j ↦ by
      rw [← Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), ← colNormVec_apply S j,
        normSortMatrix_colNormVec I₃ j, hcolI, one_pow]
    have hc_ge2 : 2 ≤ frobColCut (2 / 3) S := by
      by_contra hlt
      have hle1 : frobColCut (2 / 3) S ≤ 1 := by omega
      have hcap := frobColCut_captured_ge (by norm_num : (2 / 3 : ℝ) ≤ 1) S
      have hmono := colPrefixFrobeniusSq_mono S hle1
        (frobColCut_le_cols (2 / 3) S) (by decide : 1 ≤ 3)
      have hp1 : colPrefixFrobeniusSq S 1 (by decide : 1 ≤ 3) = 1 := by
        rw [colPrefixFrobeniusSq_def, Fin.sum_univ_one]
        exact hcolS_sq 0
      rw [htrS] at hcap
      linarith
    have hc_le2 : frobColCut (2 / 3) S ≤ 2 := by
      by_contra hgt
      have hmin := frobColCut_minimal (by norm_num : (2 / 3 : ℝ) ≤ 1) S
        (by omega : 2 < frobColCut (2 / 3) S)
      have hp2 : colPrefixFrobeniusSq S 2 (by omega) = 2 := by
        rw [colPrefixFrobeniusSq_def, Fin.sum_univ_two]
        have h0 := hcolS_sq ⟨0, by decide⟩
        have h1 := hcolS_sq ⟨1, by decide⟩
        change (∑ i : Fin 3, S i ⟨0, by decide⟩ ^ 2) +
          (∑ i : Fin 3, S i ⟨1, by decide⟩ ^ 2) = 2
        rw [h0, h1]
        norm_num
      rw [hp2, htrS] at hmin
      norm_num at hmin
    exact le_antisymm hc_le2 hc_ge2
  have hc_gt : 3 - c < c := by rw [hc_id]; decide
  obtain ⟨-, -, -, -, -, _, H₀, -, hsymm, hsq, horth, hB12, hanti, htend, hiter⟩ :=
    blockSVDPipeline_frobTwoThirds I₃
  refine ⟨hTI, hc_id, hc_gt, blockSVDPipeline_fin3_id_from_frob (ensureTallMatrix I₃) hTI
    ⟨H₀, hsymm, hsq, horth, hB12, hanti, htend, fun k ↦ ?_⟩⟩
  obtain ⟨r, D, hpos, hisSVD, -, herr22, hgram⟩ := hiter k
  exact ⟨r, D, hpos, hisSVD, herr22, hgram⟩

end BlockSVDPipeline

end Papers.arxiv_0804_4305
