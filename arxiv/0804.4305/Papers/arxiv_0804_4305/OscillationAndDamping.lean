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

public import Papers.arxiv_0804_4305.BlockPartition
public import Papers.arxiv_0804_4305.CosineSineDamping
public import Papers.arxiv_0804_4305.TraceTrickIteration

import Papers.arxiv_0804_4305.BlockSVDConvergence

/-!
# Nondiagonality Oscillation and `1 / n` Square-Step Damping

Formalization of the finite-step nondiagonality oscillation phenomenon and the `1 / n` square-step
damped off-diagonal block Householder schedule from Section 8 (lines 417–456) of Alvaro Francisco
Huertas-Rosero, *An Algorithm for Singular Value Decomposition of Matrices in Blocks*
(`arXiv:0804.4305v2`, `SVD_block_algorithm.tex`).

## Main declarations

* **Nondiagonality oscillation witnesses**:
  `Papers.«arxiv-0804.4305».exists_posDef_gram_nondiagonality_increase_one_step`,
  `Papers.«arxiv-0804.4305».exists_posDef_gram_nondiagonality_oscillation`.
* **Square-step `1 / n` damped block Householder factor, schedule & iteration**:
  `Papers.«arxiv-0804.4305».dampedSquareStepHouseholder`,
  `Papers.«arxiv-0804.4305».dampedSquareStepHouseholder_def`,
  `Papers.«arxiv-0804.4305».dampedSquareStepHouseholder_of_sq`,
  `Papers.«arxiv-0804.4305».dampedSquareStepHouseholder_of_not_sq`,
  `Papers.«arxiv-0804.4305».dampedSquareStepHouseholder_mem_orthogonalGroup`,
  `Papers.«arxiv-0804.4305».dampedSquareStepHouseholder_annihilate_damped_of_sq`,
  `Papers.«arxiv-0804.4305».dampedSquareStepHouseholder_undamped_toBlocks₁₂_eq`,
  `Papers.«arxiv-0804.4305».dampedSquareStepHouseholder_nuclearNorm_mul_le`,
  `Papers.«arxiv-0804.4305».dampedSquareStepSchedule`,
  `Papers.«arxiv-0804.4305».dampedSquareStepSchedule_def`,
  `Papers.«arxiv-0804.4305».dampedSquareStepSchedule_of_sq`,
  `Papers.«arxiv-0804.4305».dampedSquareStepSchedule_of_not_sq`,
  `Papers.«arxiv-0804.4305».dampedSquareStepSchedule_mem_orthogonalGroup`,
  `Papers.«arxiv-0804.4305».dampedSquareStepIter`,
  `Papers.«arxiv-0804.4305».dampedSquareStepIter_def`,
  `Papers.«arxiv-0804.4305».dampedSquareStepIter_zero`,
  `Papers.«arxiv-0804.4305».dampedSquareStepIter_succ`,
  `Papers.«arxiv-0804.4305».dampedSquareStepIterOrthogonal`,
  `Papers.«arxiv-0804.4305».dampedSquareStepIterOrthogonal_def`,
  `Papers.«arxiv-0804.4305».dampedSquareStepIterOrthogonal_zero`,
  `Papers.«arxiv-0804.4305».dampedSquareStepIterOrthogonal_succ`,
  `Papers.«arxiv-0804.4305».dampedSquareStepIterOrthogonal_mem_orthogonalGroup`,
  `Papers.«arxiv-0804.4305».dampedSquareStepIter_eq_mul`,
  `Papers.«arxiv-0804.4305».dampedSquareStepIter_non_sq_gram_step`,
  `Papers.«arxiv-0804.4305».tendsto_inv_nat_smul_offDiag_zero`.

## Source correspondence

Corresponds to `SVD_block_algorithm.tex` (`arXiv:0804.4305v2`):
* Section 8 (lines 417–420, 435–437, 452, nondiagonality oscillation):
  `Papers.«arxiv-0804.4305».exists_posDef_gram_nondiagonality_increase_one_step`,
  `Papers.«arxiv-0804.4305».exists_posDef_gram_nondiagonality_oscillation`.
* Section 8 (lines 421–456, `1 / n` square-step damping rule, iteration, and asymptotic damping):
  `Papers.«arxiv-0804.4305».dampedSquareStepHouseholder`,
  `Papers.«arxiv-0804.4305».dampedSquareStepHouseholder_def`,
  `Papers.«arxiv-0804.4305».dampedSquareStepHouseholder_of_sq`,
  `Papers.«arxiv-0804.4305».dampedSquareStepHouseholder_of_not_sq`,
  `Papers.«arxiv-0804.4305».dampedSquareStepHouseholder_mem_orthogonalGroup`,
  `Papers.«arxiv-0804.4305».dampedSquareStepHouseholder_annihilate_damped_of_sq`,
  `Papers.«arxiv-0804.4305».dampedSquareStepHouseholder_undamped_toBlocks₁₂_eq`,
  `Papers.«arxiv-0804.4305».dampedSquareStepHouseholder_nuclearNorm_mul_le`,
  `Papers.«arxiv-0804.4305».dampedSquareStepSchedule`,
  `Papers.«arxiv-0804.4305».dampedSquareStepSchedule_def`,
  `Papers.«arxiv-0804.4305».dampedSquareStepSchedule_of_sq`,
  `Papers.«arxiv-0804.4305».dampedSquareStepSchedule_of_not_sq`,
  `Papers.«arxiv-0804.4305».dampedSquareStepSchedule_mem_orthogonalGroup`,
  `Papers.«arxiv-0804.4305».dampedSquareStepIter`,
  `Papers.«arxiv-0804.4305».dampedSquareStepIter_def`,
  `Papers.«arxiv-0804.4305».dampedSquareStepIter_zero`,
  `Papers.«arxiv-0804.4305».dampedSquareStepIter_succ`,
  `Papers.«arxiv-0804.4305».dampedSquareStepIterOrthogonal`,
  `Papers.«arxiv-0804.4305».dampedSquareStepIterOrthogonal_def`,
  `Papers.«arxiv-0804.4305».dampedSquareStepIterOrthogonal_zero`,
  `Papers.«arxiv-0804.4305».dampedSquareStepIterOrthogonal_succ`,
  `Papers.«arxiv-0804.4305».dampedSquareStepIterOrthogonal_mem_orthogonalGroup`,
  `Papers.«arxiv-0804.4305».dampedSquareStepIter_eq_mul`,
  `Papers.«arxiv-0804.4305».dampedSquareStepIter_non_sq_gram_step`,
  `Papers.«arxiv-0804.4305».tendsto_inv_nat_smul_offDiag_zero`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_0804_4305

open Matrix
open scoped InnerProductSpace Matrix

/-! ### Finite-Step Nondiagonality Oscillation and `1 / n` Square-Step Damping -/

section OscillationAndDamping

private lemma nuclearNorm_fin1_row {n : ℕ} (R : Matrix (Fin 1) (Fin n) ℝ) :
    Matrix.nuclearNorm R = Real.sqrt (∑ j : Fin n, R 0 j ^ 2) := by
  have hvec : R = Matrix.vecMulVec (fun _ : Fin 1 ↦ (1 : ℝ)) (fun j ↦ R 0 j) := by
    ext i j; fin_cases i; simp [Matrix.vecMulVec_apply]
  conv_lhs => rw [hvec]
  rw [Matrix.nuclearNorm_vecMulVec]
  have h1 : ‖WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))‖ = 1 := by
    have hsq : ‖WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))‖ ^ 2 = 1 := by
      simp [EuclideanSpace.norm_sq_eq]
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hsq)
  have h2 : ‖WithLp.toLp 2 (fun j : Fin n ↦ R 0 j)‖ = Real.sqrt (∑ j : Fin n, R 0 j ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [Real.norm_eq_abs, sq_abs]
  rw [h1, one_mul, h2]

private def oscillationWitnessMatrix : Matrix (Fin 3) (Fin 1 ⊕ Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match j with
    | Sum.inl _ => if i = 0 ∨ i = 1 then 1 else 0
    | Sum.inr k =>
      if k = 0 then (if i = 0 ∨ i = 2 then 1 else 0) else (if i = 2 then 4 else 0)

private lemma posDef_oscillationWitnessGram :
    (oscillationWitnessMatrixᵀ * oscillationWitnessMatrix).PosDef := by
  let A := oscillationWitnessMatrix
  let G := Aᵀ * A
  have hG_symm : G.IsSymm := by
    dsimp [G]; rw [IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr hG_symm, fun x hx ↦ ?_⟩
  have hquad : star x ⬝ᵥ (G *ᵥ x) =
      (x (Sum.inl 0) + x (Sum.inr 0)) ^ 2 + x (Sum.inl 0) ^ 2 +
        (x (Sum.inr 0) + 4 * x (Sum.inr 1)) ^ 2 := by
    have hmul : star x ⬝ᵥ (G *ᵥ x) = (A *ᵥ x) ⬝ᵥ (A *ᵥ x) := by
      dsimp [G]
      rw [star_trivial, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    rw [hmul, dotProduct, Fin.sum_univ_three]
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_one,
      Fin.sum_univ_two, A, oscillationWitnessMatrix, Matrix.of_apply, Fin.isValue]
    norm_num; ring
  rw [hquad]; by_contra hle; push Not at hle
  have hs1 : (x (Sum.inl 0) + x (Sum.inr 0)) ^ 2 = 0 := by
    nlinarith [sq_nonneg (x (Sum.inl 0)), sq_nonneg (x (Sum.inr 0) + 4 * x (Sum.inr 1))]
  have hs2 : x (Sum.inl 0) ^ 2 = 0 := by
    nlinarith [sq_nonneg (x (Sum.inl 0) + x (Sum.inr 0)),
      sq_nonneg (x (Sum.inr 0) + 4 * x (Sum.inr 1))]
  have hs3 : (x (Sum.inr 0) + 4 * x (Sum.inr 1)) ^ 2 = 0 := by
    nlinarith [sq_nonneg (x (Sum.inl 0) + x (Sum.inr 0)), sq_nonneg (x (Sum.inl 0))]
  have hx0 := sq_eq_zero_iff.mp hs2
  have hx1 : x (Sum.inr 0) = 0 := by linarith [sq_eq_zero_iff.mp hs1]
  have hx2 : x (Sum.inr 1) = 0 := by linarith [sq_eq_zero_iff.mp hs3]
  refine hx (funext fun j ↦ ?_)
  rcases j with i | k
  · fin_cases i; exact hx0
  · fin_cases k <;> simp [hx1, hx2]

/-- **Finite-step nondiagonality oscillation witness**: although `G.toBlocks₁₁.trace` increases
strictly and `blockNondiagonality (traceTrickIter k G) → 0` globally, there exists a full-rank
`3 × 3` matrix `A : Matrix (Fin 3) (Fin 1 ⊕ Fin 2) ℝ` with strictly positive definite Gram
matrix `G = Aᵀ * A` such that a single trace-trick step strictly increases `blockNondiagonality`
(from `1` to `√8`), even while `G.toBlocks₁₁.trace` strictly increases. -/
theorem exists_posDef_gram_nondiagonality_increase_one_step :
    ∃ A : Matrix (Fin 3) (Fin 1 ⊕ Fin 2) ℝ,
      let G := Aᵀ * A
      G.PosDef ∧ 0 < blockNondiagonality G ∧
      G.toBlocks₁₁.trace < (traceTrickStep G).toBlocks₁₁.trace ∧
      blockNondiagonality G < blockNondiagonality (traceTrickStep G) := by
  let A := oscillationWitnessMatrix
  let G := Aᵀ * A
  have hG_symm : G.IsSymm := by
    dsimp [G]; rw [IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hG_pd : G.PosDef := posDef_oscillationWitnessGram
  have hG11 : G.toBlocks₁₁ 0 0 = 2 := by
    change (Aᵀ * A) (Sum.inl 0) (Sum.inl 0) = 2
    rw [Matrix.mul_apply, Fin.sum_univ_three]; simp [A, oscillationWitnessMatrix]; norm_num
  have hG12_0 : G.toBlocks₁₂ 0 0 = 1 := by
    change (Aᵀ * A) (Sum.inl 0) (Sum.inr 0) = 1
    rw [Matrix.mul_apply, Fin.sum_univ_three]; simp [A, oscillationWitnessMatrix]
  have hG12_1 : G.toBlocks₁₂ 0 1 = 0 := by
    change (Aᵀ * A) (Sum.inl 0) (Sum.inr 1) = 0
    rw [Matrix.mul_apply, Fin.sum_univ_three]; simp [A, oscillationWitnessMatrix]
  have hG22_00 : G.toBlocks₂₂ 0 0 = 2 := by
    change (Aᵀ * A) (Sum.inr 0) (Sum.inr 0) = 2
    rw [Matrix.mul_apply, Fin.sum_univ_three]; simp [A, oscillationWitnessMatrix]; norm_num
  have hG22_01 : G.toBlocks₂₂ 0 1 = 4 := by
    change (Aᵀ * A) (Sum.inr 0) (Sum.inr 1) = 4
    rw [Matrix.mul_apply, Fin.sum_univ_three]; simp [A, oscillationWitnessMatrix]
  have hnond_G : blockNondiagonality G = 1 := by
    rw [blockNondiagonality_def, nuclearNorm_fin1_row, Fin.sum_univ_two, hG12_0, hG12_1]; norm_num
  have hoff_ne : G.toBlocks₁₂ ≠ 0 := fun h0 ↦ by
    have := congrFun (congrFun h0 0) 0; rw [hG12_0] at this; norm_num at this
  obtain ⟨U₁, U₁_bar, U₂, U₂_bar, d_N, α₁, β₁, β₂, α₂, d₁, d₂, hr₁, hr₂,
    h₁, h₂, hd_nn, hsvd, -, hQ_red, hred, -, -, h12_step⟩ :=
    traceTrickStep_blocks_of_isSymm hG_symm
  let z : Fin (min 1 2) := ⟨0, by decide⟩
  let zb : Fin (2 - min 1 2) := ⟨0, by decide⟩
  obtain ⟨hU₁_c, -, -⟩ := (fromCols_transpose_mul_self_eq_one_iff _ _).mp h₁
  obtain ⟨hU₂_c, hU₂_bar_c, hU₂_orth⟩ := (fromCols_transpose_mul_self_eq_one_iff _ _).mp h₂
  have hU₁_sq : U₁ 0 z ^ 2 = 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_one, sq, z] using congrFun (congrFun hU₁_c z) z
  have hU₂_sq : U₂ 0 z ^ 2 + U₂ 1 z ^ 2 = 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two, sq, z] using congrFun (congrFun hU₂_c z) z
  have hU₂_bar_sq : U₂_bar 0 zb ^ 2 + U₂_bar 1 zb ^ 2 = 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two, sq, zb] using congrFun (congrFun hU₂_bar_c zb) zb
  have hU₂_dot : U₂ 0 z * U₂_bar 0 zb + U₂ 1 z * U₂_bar 1 zb = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two, z, zb] using congrFun (congrFun hU₂_orth z) zb
  have hsvd0 : U₁ 0 z * d_N z * U₂ 0 z = 1 := by
    have h := congrFun (congrFun hsvd 0) 0
    rw [hG12_0, Matrix.mul_apply] at h
    rw [show (∑ x : Fin (min 1 2), (U₁ * Matrix.diagonal d_N) 0 x * U₂ᵀ x 0) =
      (U₁ * Matrix.diagonal d_N) 0 z * U₂ᵀ z 0 from Fin.sum_univ_one _] at h
    rw [Matrix.mul_diagonal, Matrix.transpose_apply] at h
    exact h.symm
  have hsvd1 : U₁ 0 z * d_N z * U₂ 1 z = 0 := by
    have h := congrFun (congrFun hsvd 0) 1
    rw [hG12_1, Matrix.mul_apply] at h
    rw [show (∑ x : Fin (min 1 2), (U₁ * Matrix.diagonal d_N) 0 x * U₂ᵀ x 1) =
      (U₁ * Matrix.diagonal d_N) 0 z * U₂ᵀ z 1 from Fin.sum_univ_one _] at h
    rw [Matrix.mul_diagonal, Matrix.transpose_apply] at h
    exact h.symm
  have hUd_ne : U₁ 0 z * d_N z ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hsvd0; norm_num at hsvd0
  have hU₂_10 : U₂ 1 z = 0 := (mul_eq_zero.mp hsvd1).resolve_left hUd_ne
  have hU₂_00_sq : U₂ 0 z ^ 2 = 1 := by rw [hU₂_10] at hU₂_sq; linarith
  have hdN_0 : d_N z = 1 := by
    have hsq : d_N z ^ 2 = 1 := by
      have h1 : d_N z ^ 2 * (U₁ 0 z ^ 2 * U₂ 0 z ^ 2) = 1 := by
        linear_combination (U₁ 0 z * d_N z * U₂ 0 z + 1) * hsvd0
      rw [hU₁_sq, hU₂_00_sq] at h1; linarith
    nlinarith [hd_nn z]
  have hU₂_00_ne : U₂ 0 z ≠ 0 := fun h0 ↦ by rw [h0] at hU₂_00_sq; norm_num at hU₂_00_sq
  have hU₂_bar_00 : U₂_bar 0 zb = 0 := by
    rw [hU₂_10, zero_mul, add_zero] at hU₂_dot
    exact (mul_eq_zero.mp hU₂_dot).resolve_left hU₂_00_ne
  have hU₂_bar_10_sq : U₂_bar 1 zb ^ 2 = 1 := by rw [hU₂_bar_00] at hU₂_bar_sq; linarith
  have hM11_tilde : (U₁ᵀ * G.toBlocks₁₁ * U₁) z z = 2 := by
    simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.transpose_apply, Fin.isValue, hG11]
    exact by nlinarith [hU₁_sq]
  have hM22_tilde : (U₂ᵀ * G.toBlocks₂₂ * U₂) z z = 2 := by
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, Fin.isValue]
    change (U₂ 0 z * G.toBlocks₂₂ 0 0 + U₂ 1 z * G.toBlocks₂₂ 1 0) * U₂ 0 z +
      (U₂ 0 z * G.toBlocks₂₂ 0 1 + U₂ 1 z * G.toBlocks₂₂ 1 1) * U₂ 1 z = 2
    rw [hU₂_10, hG22_00]; nlinarith [hU₂_00_sq]
  let Q_red := Matrix.fromBlocks α₁ β₂ β₁ α₂
  let M_red := traceTrickReducedMatrix (U₁ᵀ * G.toBlocks₁₁ * U₁) (U₂ᵀ * G.toBlocks₂₂ * U₂) d_N
  have hQQt := (Matrix.mem_orthogonalGroup_iff _ ℝ).mp hQ_red
  have hQtQ := (Matrix.mem_orthogonalGroup_iff' _ ℝ).mp hQ_red
  have heig_eq : M_red * Q_red =
      Q_red * Matrix.fromBlocks (Matrix.diagonal d₁) 0 0 (Matrix.diagonal d₂) := by
    calc M_red * Q_red = (Q_red * Q_redᵀ) * M_red * Q_red := by rw [hQQt, Matrix.one_mul]
      _ = Q_red * (Q_redᵀ * M_red * Q_red) := by
        rw [Matrix.mul_assoc Q_red Q_redᵀ M_red, Matrix.mul_assoc Q_red (Q_redᵀ * M_red) Q_red]
      _ = _ := by rw [hred]
  have hcol0_norm : α₁ z z ^ 2 + β₁ z z ^ 2 = 1 := by
    have h := congrFun (congrFun hQtQ (Sum.inl z)) (Sum.inl z)
    rw [Matrix.mul_apply, Fintype.sum_sum_type] at h
    rw [show (∑ x : Fin (min 1 2),
          Q_redᵀ (Sum.inl z) (Sum.inl x) * Q_red (Sum.inl x) (Sum.inl z)) =
        α₁ z z * α₁ z z from Fin.sum_univ_one _,
      show (∑ x : Fin (min 1 2),
          Q_redᵀ (Sum.inl z) (Sum.inr x) * Q_red (Sum.inr x) (Sum.inl z)) =
        β₁ z z * β₁ z z from Fin.sum_univ_one _] at h
    simpa [sq] using h
  have heig_blk :
      (U₁ᵀ * G.toBlocks₁₁ * U₁) * α₁ + Matrix.diagonal d_N * β₁ = α₁ * Matrix.diagonal d₁ ∧
      Matrix.diagonal d_N * α₁ + (U₂ᵀ * G.toBlocks₂₂ * U₂) * β₁ = β₁ * Matrix.diagonal d₁ := by
    have h := heig_eq
    dsimp only [Q_red, M_red] at h
    rw [traceTrickReducedMatrix_def, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply] at h
    have hinj := Matrix.fromBlocks_inj.mp h
    exact ⟨by simpa using hinj.1, by simpa using hinj.2.2.1⟩
  have heq_a : 2 * α₁ z z + β₁ z z = α₁ z z * d₁ z := by
    have h := congrFun (congrFun heig_blk.1 z) z
    rw [Matrix.add_apply, Matrix.mul_apply, Matrix.diagonal_mul, Matrix.mul_diagonal] at h
    rw [show (∑ x : Fin (min 1 2), (U₁ᵀ * G.toBlocks₁₁ * U₁) z x * α₁ x z) =
      (U₁ᵀ * G.toBlocks₁₁ * U₁) z z * α₁ z z from Fin.sum_univ_one _] at h
    rw [hM11_tilde, hdN_0] at h; linarith
  have heq_b : α₁ z z + 2 * β₁ z z = β₁ z z * d₁ z := by
    have h := congrFun (congrFun heig_blk.2 z) z
    rw [Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_apply, Matrix.mul_diagonal] at h
    rw [show (∑ x : Fin (min 1 2), (U₂ᵀ * G.toBlocks₂₂ * U₂) z x * β₁ x z) =
      (U₂ᵀ * G.toBlocks₂₂ * U₂) z z * β₁ z z from Fin.sum_univ_one _] at h
    rw [hM22_tilde, hdN_0] at h; linarith
  have hβ₁_sq : β₁ z z ^ 2 = 1 / 2 := by
    have hab : α₁ z z ^ 2 = β₁ z z ^ 2 := by
      linear_combination α₁ z z * heq_b - β₁ z z * heq_a
    linarith
  have hstep12_0 : (traceTrickStep G).toBlocks₁₂ 0 0 = 0 := by
    rw [h12_step]; simp [finSumFinEquiv]; rfl
  have hstep12_1_sq : (traceTrickStep G).toBlocks₁₂ 0 1 ^ 2 = 8 := by
    have hentry : (traceTrickStep G).toBlocks₁₂ 0 1 =
        (β₁ᵀ * U₂ᵀ * G.toBlocks₂₂ * U₂_bar) z zb := by
      rw [h12_step]; simp [finSumFinEquiv]; rfl
    have hβU : ∀ k : Fin 2, (β₁ᵀ * U₂ᵀ) z k = β₁ z z * U₂ k z := fun k ↦ by
      rw [Matrix.mul_apply]
      exact Fin.sum_univ_one _
    have hX : (β₁ᵀ * U₂ᵀ * G.toBlocks₂₂ * U₂_bar) z zb = 4 * β₁ z z * U₂ 0 z * U₂_bar 1 zb := by
      rw [Matrix.mul_apply, Fin.sum_univ_two, hU₂_bar_00, mul_zero, zero_add,
        Matrix.mul_apply, Fin.sum_univ_two, hβU 0, hβU 1, hU₂_10, hG22_01]
      ring
    rw [hentry, hX]
    have hprod : (4 * β₁ z z * U₂ 0 z * U₂_bar 1 zb) ^ 2 =
        16 * β₁ z z ^ 2 * U₂ 0 z ^ 2 * U₂_bar 1 zb ^ 2 := by ring
    rw [hprod, hβ₁_sq, hU₂_00_sq, hU₂_bar_10_sq]; norm_num
  have hnond_step : blockNondiagonality (traceTrickStep G) = Real.sqrt 8 := by
    rw [blockNondiagonality_def, nuclearNorm_fin1_row, Fin.sum_univ_two, hstep12_0, hstep12_1_sq]
    norm_num
  refine ⟨A, hG_pd, by rw [hnond_G]; norm_num,
    traceTrickStep_block11_trace_gt_of_offDiag_ne_zero hG_symm hoff_ne, ?_⟩
  rw [hnond_G, hnond_step]
  exact Real.lt_sqrt_of_sq_lt (by norm_num)

/-- **Multi-step nondiagonality oscillation witness**: there exists a full-rank `3 × 3` matrix
`A : Matrix (Fin 3) (Fin 1 ⊕ Fin 2) ℝ` with strictly positive definite Gram matrix `G = Aᵀ * A`
such that `blockNondiagonality (traceTrickIter k G)` strictly increases on the first step
(`k = 0 → 1`), eventually drops strictly below its initial value at some `k ≥ 2`, and therefore
strictly decreases on at least one later step `k → k + 1` (`k ≥ 1`). -/
theorem exists_posDef_gram_nondiagonality_oscillation :
    ∃ A : Matrix (Fin 3) (Fin 1 ⊕ Fin 2) ℝ,
      let G := Aᵀ * A
      G.PosDef ∧
      blockNondiagonality (traceTrickIter 0 G) < blockNondiagonality (traceTrickIter 1 G) ∧
      (∃ k ≥ 2, blockNondiagonality (traceTrickIter k G) <
        blockNondiagonality (traceTrickIter 0 G)) ∧
      (∃ k ≥ 1, blockNondiagonality (traceTrickIter (k + 1) G) <
        blockNondiagonality (traceTrickIter k G)) := by
  obtain ⟨A, hG_pd, hG_pos, -, h_inc⟩ := exists_posDef_gram_nondiagonality_increase_one_step
  let G := Aᵀ * A
  have h01 :
      blockNondiagonality (traceTrickIter 0 G) < blockNondiagonality (traceTrickIter 1 G) := by
    simpa only [traceTrickIter_zero, traceTrickIter_succ] using h_inc
  have hG0_pos : 0 < blockNondiagonality (traceTrickIter 0 G) := by
    simpa only [traceTrickIter_zero] using hG_pos
  have hG_symm : G.IsSymm := Matrix.isHermitian_iff_isSymm.mp hG_pd.isHermitian
  have htend := tendsto_traceTrickIter_blockNondiagonality_zero hG_symm
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
    ((tendsto_order.1 htend).2 (blockNondiagonality (traceTrickIter 0 G)) hG0_pos)
  let k₂ := max N 2
  have hk₂_ge : k₂ ≥ 2 := le_max_right N 2
  have hk₂_lt : blockNondiagonality (traceTrickIter k₂ G) <
      blockNondiagonality (traceTrickIter 0 G) := hN k₂ (le_max_left N 2)
  refine ⟨A, hG_pd, h01, ⟨k₂, hk₂_ge, hk₂_lt⟩, ?_⟩
  by_contra hno
  push Not at hno
  have h1_le : ∀ n : ℕ, 1 ≤ n →
      blockNondiagonality (traceTrickIter 1 G) ≤ blockNondiagonality (traceTrickIter n G) := by
    intro n hn
    induction n with
    | zero => omega
    | succ n ih =>
      rcases eq_or_lt_of_le hn with heq | hgt
      · rw [← heq]
      · exact (ih (by omega)).trans (hno n (by omega))
  linarith [h01, hk₂_lt, h1_le k₂ (by omega)]

/-- Auxiliary square-step damping generalized block Householder factor at iteration `n`: equals
`dampedBlockHouseholder (le_refl n₁) n A.toBlocks₁₁ A.toBlocks₁₂` (damped by `1 / n`, where `n` is
the iteration number) whenever `n` is a positive perfect square
(`Nat.sqrt n * Nat.sqrt n = n ∧ 0 < n`), and `1` at non-square iterations. -/
noncomputable def dampedSquareStepHouseholder {m₂ n₁ n₂ : ℕ}
    (n : ℕ) (A : Matrix (Fin n₁ ⊕ Fin m₂) (Fin n₁ ⊕ Fin n₂) ℝ) :
    Matrix (Fin n₁ ⊕ Fin n₂) (Fin n₁ ⊕ Fin n₂) ℝ :=
  if Nat.sqrt n * Nat.sqrt n = n ∧ 0 < n then
    dampedBlockHouseholder (le_refl n₁) n A.toBlocks₁₁ A.toBlocks₁₂
  else
    1

/-- Definitional expansion of `Papers.«arxiv-0804.4305».dampedSquareStepHouseholder`. -/
theorem dampedSquareStepHouseholder_def {m₂ n₁ n₂ : ℕ}
    (n : ℕ) (A : Matrix (Fin n₁ ⊕ Fin m₂) (Fin n₁ ⊕ Fin n₂) ℝ) :
    dampedSquareStepHouseholder n A =
      if Nat.sqrt n * Nat.sqrt n = n ∧ 0 < n then
        dampedBlockHouseholder (le_refl n₁) n A.toBlocks₁₁ A.toBlocks₁₂
      else
        1 := by
  rfl

/-- At every positive square iteration `n = k ^ 2` (`1 ≤ k`), `dampedSquareStepHouseholder`
applies the `1 / (k ^ 2)`-damped (`= 1 / n`-damped) generalized block Householder
transformation. -/
@[simp]
theorem dampedSquareStepHouseholder_of_sq {m₂ n₁ n₂ : ℕ}
    {k : ℕ} (hk : 1 ≤ k) (A : Matrix (Fin n₁ ⊕ Fin m₂) (Fin n₁ ⊕ Fin n₂) ℝ) :
    dampedSquareStepHouseholder (k ^ 2) A =
      dampedBlockHouseholder (le_refl n₁) (k ^ 2) A.toBlocks₁₁ A.toBlocks₁₂ := by
  have hsqrt : Nat.sqrt (k ^ 2) = k := by rw [sq]; exact Nat.sqrt_eq k
  have hpos : 0 < k ^ 2 := by positivity
  rw [dampedSquareStepHouseholder_def,
    ite_eq_left_iff.mpr fun h ↦ absurd ⟨by rw [hsqrt, ← sq], hpos⟩ h]

/-- At any non-square iteration `n` (`Nat.sqrt n * Nat.sqrt n ≠ n`),
`dampedSquareStepHouseholder` is the identity matrix `1`. -/
theorem dampedSquareStepHouseholder_of_not_sq {m₂ n₁ n₂ : ℕ}
    {n : ℕ} (hn : Nat.sqrt n * Nat.sqrt n ≠ n)
    (A : Matrix (Fin n₁ ⊕ Fin m₂) (Fin n₁ ⊕ Fin n₂) ℝ) :
    dampedSquareStepHouseholder n A = 1 := by
  rw [dampedSquareStepHouseholder_def, ite_eq_right_iff.mpr fun h ↦ absurd h.1 hn]

/-- `dampedSquareStepHouseholder` always belongs to `orthogonalGroup (Fin n₁ ⊕ Fin n₂) ℝ`. -/
theorem dampedSquareStepHouseholder_mem_orthogonalGroup {m₂ n₁ n₂ : ℕ}
    (n : ℕ) (A : Matrix (Fin n₁ ⊕ Fin m₂) (Fin n₁ ⊕ Fin n₂) ℝ) :
    dampedSquareStepHouseholder n A ∈ Matrix.orthogonalGroup (Fin n₁ ⊕ Fin n₂) ℝ := by
  rw [dampedSquareStepHouseholder_def]
  split_ifs
  · exact dampedBlockHouseholder_mem_orthogonalGroup (le_refl n₁) _ _ _
  · exact Submonoid.one_mem _

/-- At every positive square iteration `n = k ^ 2` (`1 ≤ k`), `dampedSquareStepHouseholder`
annihilates the `1 / n`-damped `(1, 2)` block (`n = k ^ 2`) and transforms the undamped
`(1, 2)` block into `(1 - n) • (A.toBlocks₁₁ * H.toBlocks₁₂)`. -/
theorem dampedSquareStepHouseholder_annihilate_damped_of_sq {m₂ n₁ n₂ : ℕ}
    {k : ℕ} (hk : 1 ≤ k) (A : Matrix (Fin n₁ ⊕ Fin m₂) (Fin n₁ ⊕ Fin n₂) ℝ) :
    let H := dampedSquareStepHouseholder (k ^ 2) A
    (Matrix.fromBlocks A.toBlocks₁₁ ((1 / ((k ^ 2 : ℕ) : ℝ)) • A.toBlocks₁₂)
        A.toBlocks₂₁ A.toBlocks₂₂ * H).toBlocks₁₂ = 0 ∧
      (A * H).toBlocks₁₂ = (1 - ((k ^ 2 : ℕ) : ℝ)) • (A.toBlocks₁₁ * H.toBlocks₁₂) := by
  intro H
  have hH : H = dampedBlockHouseholder (le_refl n₁) (k ^ 2) A.toBlocks₁₁ A.toBlocks₁₂ :=
    dampedSquareStepHouseholder_of_sq hk A
  have hk2 : 1 ≤ k ^ 2 := by nlinarith
  refine ⟨?_, ?_⟩
  · rw [hH]
    exact dampedBlockHouseholder_annihilate_damped (le_refl n₁) (k ^ 2) _ _ _ _
  · conv_lhs => rw [← Matrix.fromBlocks_toBlocks A]
    rw [hH]
    exact dampedBlockHouseholder_toBlocks₁₂_eq (le_refl n₁) hk2 _ _ _ _

/-- At every positive square iteration `n = k ^ 2` (`1 ≤ k`), `dampedSquareStepHouseholder`
transforms the undamped `(1, 2)` block into
`(1 - 1 / ((k ^ 2 : ℕ) : ℝ)) • (A.toBlocks₁₂ * H.toBlocks₂₂)`. -/
theorem dampedSquareStepHouseholder_undamped_toBlocks₁₂_eq {m₂ n₁ n₂ : ℕ}
    {k : ℕ} (hk : 1 ≤ k) (A : Matrix (Fin n₁ ⊕ Fin m₂) (Fin n₁ ⊕ Fin n₂) ℝ) :
    let H := dampedSquareStepHouseholder (k ^ 2) A
    (A * H).toBlocks₁₂ = (1 - 1 / ((k ^ 2 : ℕ) : ℝ)) • (A.toBlocks₁₂ * H.toBlocks₂₂) := by
  intro H
  have hH : H = dampedBlockHouseholder (le_refl n₁) (k ^ 2) A.toBlocks₁₁ A.toBlocks₁₂ :=
    dampedSquareStepHouseholder_of_sq hk A
  have hk2 : 1 ≤ k ^ 2 := by nlinarith
  conv_lhs => rw [← Matrix.fromBlocks_toBlocks A]
  rw [hH]
  exact dampedBlockHouseholder_undamped_toBlocks₁₂_eq (le_refl n₁) hk2 _ _ _ _

/-- Nuclear-norm damping bound at every positive square iteration `n = k ^ 2` (`1 ≤ k`):
`Matrix.nuclearNorm (A.toBlocks₁₁ * H.toBlocks₁₂) ≤
  (1 / ((k ^ 2 : ℕ) : ℝ)) * Matrix.nuclearNorm A.toBlocks₁₂`. -/
theorem dampedSquareStepHouseholder_nuclearNorm_mul_le {m₂ n₁ n₂ : ℕ}
    {k : ℕ} (hk : 1 ≤ k) (A : Matrix (Fin n₁ ⊕ Fin m₂) (Fin n₁ ⊕ Fin n₂) ℝ) :
    let H := dampedSquareStepHouseholder (k ^ 2) A
    Matrix.nuclearNorm (A.toBlocks₁₁ * H.toBlocks₁₂) ≤
      (1 / ((k ^ 2 : ℕ) : ℝ)) * Matrix.nuclearNorm A.toBlocks₁₂ := by
  intro H
  have hH : H = dampedBlockHouseholder (le_refl n₁) (k ^ 2) A.toBlocks₁₁ A.toBlocks₁₂ :=
    dampedSquareStepHouseholder_of_sq hk A
  have hk2 : 1 ≤ k ^ 2 := by nlinarith
  rw [hH]
  exact dampedBlockHouseholder_nuclearNorm_mul_le (le_refl n₁) hk2 A.toBlocks₁₁ A.toBlocks₁₂

/-- Square-step damping schedule at iteration `n`: includes
`H = dampedSquareStepHouseholder n A` (which is `1` at non-square iterations and the
`1 / n`-damped block-12 Householder transformation at positive square iterations `n = k ^ 2`)
followed by the trace-trick orthogonal step `traceTrickStepOrthogonal ((A * H)ᵀ * (A * H))`. -/
noncomputable def dampedSquareStepSchedule {m₂ n₁ n₂ : ℕ}
    (n : ℕ) (A : Matrix (Fin n₁ ⊕ Fin m₂) (Fin n₁ ⊕ Fin n₂) ℝ) :
    Matrix (Fin n₁ ⊕ Fin n₂) (Fin n₁ ⊕ Fin n₂) ℝ :=
  let H := dampedSquareStepHouseholder n A
  H * traceTrickStepOrthogonal ((A * H)ᵀ * (A * H))

/-- Definitional expansion of `Papers.«arxiv-0804.4305».dampedSquareStepSchedule`. -/
theorem dampedSquareStepSchedule_def {m₂ n₁ n₂ : ℕ}
    (n : ℕ) (A : Matrix (Fin n₁ ⊕ Fin m₂) (Fin n₁ ⊕ Fin n₂) ℝ) :
    dampedSquareStepSchedule n A =
      let H := dampedSquareStepHouseholder n A
      H * traceTrickStepOrthogonal ((A * H)ᵀ * (A * H)) := by
  rfl

/-- At every positive square iteration `n = k ^ 2` (`1 ≤ k`), `dampedSquareStepSchedule`
composes the `1 / (k ^ 2)`-damped generalized block Householder factor with the subsequent
trace-trick orthogonal step. -/
theorem dampedSquareStepSchedule_of_sq {m₂ n₁ n₂ : ℕ}
    {k : ℕ} (hk : 1 ≤ k) (A : Matrix (Fin n₁ ⊕ Fin m₂) (Fin n₁ ⊕ Fin n₂) ℝ) :
    dampedSquareStepSchedule (k ^ 2) A =
      let H := dampedBlockHouseholder (le_refl n₁) (k ^ 2) A.toBlocks₁₁ A.toBlocks₁₂
      H * traceTrickStepOrthogonal ((A * H)ᵀ * (A * H)) := by
  rw [dampedSquareStepSchedule_def, dampedSquareStepHouseholder_of_sq hk A]

/-- At any non-square iteration `n` (`Nat.sqrt n * Nat.sqrt n ≠ n`),
`dampedSquareStepSchedule` reduces directly to `traceTrickStepOrthogonal (Aᵀ * A)`. -/
theorem dampedSquareStepSchedule_of_not_sq {m₂ n₁ n₂ : ℕ}
    {n : ℕ} (hn : Nat.sqrt n * Nat.sqrt n ≠ n)
    (A : Matrix (Fin n₁ ⊕ Fin m₂) (Fin n₁ ⊕ Fin n₂) ℝ) :
    dampedSquareStepSchedule n A = traceTrickStepOrthogonal (Aᵀ * A) := by
  rw [dampedSquareStepSchedule_def, dampedSquareStepHouseholder_of_not_sq hn A]
  dsimp only
  rw [Matrix.mul_one, Matrix.one_mul]

/-- Every step of `dampedSquareStepSchedule` belongs to
`orthogonalGroup (Fin n₁ ⊕ Fin n₂) ℝ`. -/
theorem dampedSquareStepSchedule_mem_orthogonalGroup {m₂ n₁ n₂ : ℕ}
    (n : ℕ) (A : Matrix (Fin n₁ ⊕ Fin m₂) (Fin n₁ ⊕ Fin n₂) ℝ) :
    dampedSquareStepSchedule n A ∈ Matrix.orthogonalGroup (Fin n₁ ⊕ Fin n₂) ℝ := by
  rw [dampedSquareStepSchedule_def]
  exact Submonoid.mul_mem _ (dampedSquareStepHouseholder_mem_orthogonalGroup n A)
    (traceTrickStepOrthogonal_mem_orthogonalGroup _)

/-- `k`-fold iterate of the `1 / n` square-step damped schedule starting at `A`, applying
`dampedSquareStepSchedule (k + 1)` at step `k → k + 1`. -/
noncomputable def dampedSquareStepIter {m₂ n₁ n₂ : ℕ} :
    ℕ → Matrix (Fin n₁ ⊕ Fin m₂) (Fin n₁ ⊕ Fin n₂) ℝ →
      Matrix (Fin n₁ ⊕ Fin m₂) (Fin n₁ ⊕ Fin n₂) ℝ
  | 0, A => A
  | k + 1, A =>
    dampedSquareStepIter k A * dampedSquareStepSchedule (k + 1) (dampedSquareStepIter k A)

/-- Definitional recursion of `Papers.«arxiv-0804.4305».dampedSquareStepIter`. -/
theorem dampedSquareStepIter_def {m₂ n₁ n₂ : ℕ} (k : ℕ)
    (A : Matrix (Fin n₁ ⊕ Fin m₂) (Fin n₁ ⊕ Fin n₂) ℝ) :
    dampedSquareStepIter k A =
      Nat.rec A (fun j M ↦ M * dampedSquareStepSchedule (j + 1) M) k := by
  induction k <;> simp [dampedSquareStepIter, *]

@[simp, grind =]
theorem dampedSquareStepIter_zero {m₂ n₁ n₂ : ℕ}
    (A : Matrix (Fin n₁ ⊕ Fin m₂) (Fin n₁ ⊕ Fin n₂) ℝ) :
    dampedSquareStepIter 0 A = A := by
  rfl

@[simp, grind =]
theorem dampedSquareStepIter_succ {m₂ n₁ n₂ : ℕ} (k : ℕ)
    (A : Matrix (Fin n₁ ⊕ Fin m₂) (Fin n₁ ⊕ Fin n₂) ℝ) :
    dampedSquareStepIter (k + 1) A =
      dampedSquareStepIter k A * dampedSquareStepSchedule (k + 1) (dampedSquareStepIter k A) := by
  rfl

/-- Accumulated orthogonal transformation `Q₁ * Q₂ * ⋯ * Q_k` across `k` steps of
`dampedSquareStepIter`. -/
noncomputable def dampedSquareStepIterOrthogonal {m₂ n₁ n₂ : ℕ} :
    ℕ → Matrix (Fin n₁ ⊕ Fin m₂) (Fin n₁ ⊕ Fin n₂) ℝ →
      Matrix (Fin n₁ ⊕ Fin n₂) (Fin n₁ ⊕ Fin n₂) ℝ
  | 0, _ => 1
  | k + 1, A =>
    dampedSquareStepIterOrthogonal k A *
      dampedSquareStepSchedule (k + 1) (dampedSquareStepIter k A)

/-- Definitional recursion of `Papers.«arxiv-0804.4305».dampedSquareStepIterOrthogonal`. -/
theorem dampedSquareStepIterOrthogonal_def {m₂ n₁ n₂ : ℕ} (k : ℕ)
    (A : Matrix (Fin n₁ ⊕ Fin m₂) (Fin n₁ ⊕ Fin n₂) ℝ) :
    dampedSquareStepIterOrthogonal k A =
      Nat.rec 1 (fun j Q ↦ Q * dampedSquareStepSchedule (j + 1) (dampedSquareStepIter j A)) k := by
  induction k <;> simp [dampedSquareStepIterOrthogonal, *]

@[simp, grind =]
theorem dampedSquareStepIterOrthogonal_zero {m₂ n₁ n₂ : ℕ}
    (A : Matrix (Fin n₁ ⊕ Fin m₂) (Fin n₁ ⊕ Fin n₂) ℝ) :
    dampedSquareStepIterOrthogonal 0 A = 1 := by
  rfl

@[simp, grind =]
theorem dampedSquareStepIterOrthogonal_succ {m₂ n₁ n₂ : ℕ} (k : ℕ)
    (A : Matrix (Fin n₁ ⊕ Fin m₂) (Fin n₁ ⊕ Fin n₂) ℝ) :
    dampedSquareStepIterOrthogonal (k + 1) A =
      dampedSquareStepIterOrthogonal k A *
        dampedSquareStepSchedule (k + 1) (dampedSquareStepIter k A) := by
  rfl

/-- `dampedSquareStepIterOrthogonal k A` belongs to `orthogonalGroup (Fin n₁ ⊕ Fin n₂) ℝ` for
every `k`. -/
theorem dampedSquareStepIterOrthogonal_mem_orthogonalGroup {m₂ n₁ n₂ : ℕ} (k : ℕ)
    (A : Matrix (Fin n₁ ⊕ Fin m₂) (Fin n₁ ⊕ Fin n₂) ℝ) :
    dampedSquareStepIterOrthogonal k A ∈ Matrix.orthogonalGroup (Fin n₁ ⊕ Fin n₂) ℝ := by
  induction k with
  | zero => exact Submonoid.one_mem _
  | succ k ih =>
    rw [dampedSquareStepIterOrthogonal_succ]
    exact Submonoid.mul_mem _ ih (dampedSquareStepSchedule_mem_orthogonalGroup _ _)

/-- Right orthogonal multiplication identity:
`dampedSquareStepIter k A = A * dampedSquareStepIterOrthogonal k A`. -/
theorem dampedSquareStepIter_eq_mul {m₂ n₁ n₂ : ℕ} (k : ℕ)
    (A : Matrix (Fin n₁ ⊕ Fin m₂) (Fin n₁ ⊕ Fin n₂) ℝ) :
    dampedSquareStepIter k A = A * dampedSquareStepIterOrthogonal k A := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [dampedSquareStepIter_succ, dampedSquareStepIterOrthogonal_succ, ih, Matrix.mul_assoc]

/-- At every non-square step `k + 1` (`Nat.sqrt (k + 1) * Nat.sqrt (k + 1) ≠ k + 1`), the Gram
matrix `(dampedSquareStepIter (k + 1) A)ᵀ * dampedSquareStepIter (k + 1) A` evolves by a pure
trace-trick step and never decreases the `(1, 1)`-block trace. -/
theorem dampedSquareStepIter_non_sq_gram_step {m₂ n₁ n₂ : ℕ}
    {k : ℕ} (hk : Nat.sqrt (k + 1) * Nat.sqrt (k + 1) ≠ k + 1)
    (A : Matrix (Fin n₁ ⊕ Fin m₂) (Fin n₁ ⊕ Fin n₂) ℝ) :
    (dampedSquareStepIter (k + 1) A)ᵀ * dampedSquareStepIter (k + 1) A =
      traceTrickStep ((dampedSquareStepIter k A)ᵀ * dampedSquareStepIter k A) ∧
    ((dampedSquareStepIter k A)ᵀ * dampedSquareStepIter k A).toBlocks₁₁.trace ≤
      ((dampedSquareStepIter (k + 1) A)ᵀ * dampedSquareStepIter (k + 1) A).toBlocks₁₁.trace := by
  let Ak := dampedSquareStepIter k A
  have hgram : (dampedSquareStepIter (k + 1) A)ᵀ * dampedSquareStepIter (k + 1) A =
      traceTrickStep (Akᵀ * Ak) := by
    rw [dampedSquareStepIter_succ, dampedSquareStepSchedule_of_not_sq hk Ak]
    change (Ak * traceTrickStepOrthogonal (Akᵀ * Ak))ᵀ *
        (Ak * traceTrickStepOrthogonal (Akᵀ * Ak)) =
      traceTrickStep (Akᵀ * Ak)
    rw [Matrix.transpose_mul, traceTrickStep_def]
    simp only [Matrix.mul_assoc]
  have hsymm : (Akᵀ * Ak).IsSymm := by
    rw [IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]
  refine ⟨hgram, ?_⟩
  rw [hgram]
  exact traceTrickStep_block11_trace_ge hsymm

/-- Asymptotic vanishing of the `1 / n`-damped off-diagonal block as `n → ∞`: both
`(1 / (n : ℝ)) • A₁₂ → 0` and `nuclearNorm ((1 / (n : ℝ)) • A₁₂) → 0`. -/
theorem tendsto_inv_nat_smul_offDiag_zero {m₁ n₂ : ℕ} (A₁₂ : Matrix (Fin m₁) (Fin n₂) ℝ) :
    Filter.Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) • A₁₂) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun n : ℕ ↦ Matrix.nuclearNorm ((1 / (n : ℝ)) • A₁₂))
        Filter.atTop (nhds 0) := by
  have hinv : Filter.Tendsto (fun n : ℕ ↦ (1 / (n : ℝ))) Filter.atTop (nhds 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hmat : Filter.Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) • A₁₂) Filter.atTop (nhds 0) := by
    simpa only [zero_smul] using hinv.smul_const A₁₂
  refine ⟨hmat, ?_⟩
  have hnn : Filter.Tendsto (fun M : Matrix (Fin m₁) (Fin n₂) ℝ ↦ Matrix.nuclearNorm M)
      (nhds 0) (nhds (Matrix.nuclearNorm (0 : Matrix (Fin m₁) (Fin n₂) ℝ))) :=
    Matrix.continuous_nuclearNorm.tendsto 0
  rw [Matrix.nuclearNorm_zero] at hnn
  exact hnn.comp hmat

end OscillationAndDamping

end Papers.arxiv_0804_4305
