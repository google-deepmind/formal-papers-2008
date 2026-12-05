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

public import Papers.arxiv_0804_4305.TraceTrick

import Papers.arxiv_0804_4305.BlockPartition

/-!
# Canonical Reindexed Trace-Trick Step and Iteration

Formalization of the canonical reindexed orthogonal trace-trick step `traceTrickStepOrthogonal`
and its iteration `traceTrickIter` from Section 6 (lines 367–375, Eq. 35) and Section 7 step 7
(line 386) of Alvaro Francisco Huertas-Rosero, *An Algorithm for Singular Value Decomposition of
Matrices in Blocks* (`arXiv:0804.4305v2`).

## Main declarations

* `Papers.«arxiv-0804.4305».traceTrickStepOrthogonal`,
  `Papers.«arxiv-0804.4305».traceTrickStepOrthogonal_def`,
  `Papers.«arxiv-0804.4305».traceTrickStep`, `Papers.«arxiv-0804.4305».traceTrickStep_def`,
  `Papers.«arxiv-0804.4305».traceTrickIter`, `Papers.«arxiv-0804.4305».traceTrickIter_def`,
  `Papers.«arxiv-0804.4305».traceTrickIter_zero`, `Papers.«arxiv-0804.4305».traceTrickIter_succ`,
  `Papers.«arxiv-0804.4305».traceTrickIterOrthogonal`,
  `Papers.«arxiv-0804.4305».traceTrickIterOrthogonal_def`,
  `Papers.«arxiv-0804.4305».traceTrickIterOrthogonal_zero`,
  `Papers.«arxiv-0804.4305».traceTrickIterOrthogonal_succ`:
  canonical reindexed orthogonal step, single congruence step, and `k`-step iteration.
* `Papers.«arxiv-0804.4305».traceTrickStepOrthogonal_mem_orthogonalGroup`,
  `Papers.«arxiv-0804.4305».traceTrickIterOrthogonal_mem_orthogonalGroup`,
  `Papers.«arxiv-0804.4305».traceTrickIter_eq_conj`,
  `Papers.«arxiv-0804.4305».isSymm_traceTrickStep`,
  `Papers.«arxiv-0804.4305».isSymm_traceTrickIter`,
  `Papers.«arxiv-0804.4305».posSemidef_traceTrickStep`,
  `Papers.«arxiv-0804.4305».posSemidef_traceTrickIter`,
  `Papers.«arxiv-0804.4305».trace_traceTrickIter`,
  `Papers.«arxiv-0804.4305».traceTrickIter_block11_trace_le_trace_of_posSemidef`:
  orthogonality, symmetry, positive semidefiniteness, total trace conservation, and block-11
  trace upper bound.
* `Papers.«arxiv-0804.4305».traceTrickStep_blocks_of_isSymm`,
  `Papers.«arxiv-0804.4305».traceTrickStep_block11_trace_ge`,
  `Papers.«arxiv-0804.4305».traceTrickStep_block11_trace_gt_of_offDiag_ne_zero`,
  `Papers.«arxiv-0804.4305».monotone_traceTrickIter_block11_trace`:
  canonical one-step block structure, non-decreasing and strict block-11 trace increase, and
  monotone iteration.

## Source correspondence

Corresponds to `SVD_block_algorithm.tex` (`arXiv:0804.4305v2`):
* Section 6 (lines 367–375, Eq. 35) and Section 7 step 7 (line 386):
  `Papers.«arxiv-0804.4305».traceTrickStepOrthogonal`,
  `Papers.«arxiv-0804.4305».traceTrickStep`, `Papers.«arxiv-0804.4305».traceTrickIter`,
  `Papers.«arxiv-0804.4305».traceTrickIterOrthogonal`,
  `Papers.«arxiv-0804.4305».traceTrickStep_blocks_of_isSymm`,
  `Papers.«arxiv-0804.4305».traceTrickStep_block11_trace_ge`,
  `Papers.«arxiv-0804.4305».traceTrickStep_block11_trace_gt_of_offDiag_ne_zero`,
  `Papers.«arxiv-0804.4305».monotone_traceTrickIter_block11_trace`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_0804_4305

open Matrix
open scoped InnerProductSpace Matrix

/-! ### Canonical Reindexed Trace-Trick Step and Iteration -/

section TraceTrickIteration

private lemma symmPart_isSymm {r : ℕ} (M : Matrix (Fin r) (Fin r) ℝ) :
    ((2⁻¹ : ℝ) • (M + Mᵀ)).IsSymm := by
  rw [IsSymm, Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_transpose, add_comm]

private lemma symmPart_eq_self {r : ℕ} {M : Matrix (Fin r) (Fin r) ℝ} (hM : M.IsSymm) :
    (2⁻¹ : ℝ) • (M + Mᵀ) = M := by
  rw [hM.eq, ← two_smul ℝ M, smul_smul]; norm_num

private lemma isSymm_quad {n r : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsSymm)
    (U : Matrix (Fin n) (Fin r) ℝ) : (Uᵀ * M * U).IsSymm := by
  rw [IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hM.eq,
    Matrix.mul_assoc]

private lemma toBlocks_isSymm {n₁ n₂ : ℕ}
    {G : Matrix (Fin n₁ ⊕ Fin n₂) (Fin n₁ ⊕ Fin n₂) ℝ} (hG : G.IsSymm) :
    G.toBlocks₁₁.IsSymm ∧ G.toBlocks₂₂.IsSymm ∧ G.toBlocks₂₁ = G.toBlocks₁₂ᵀ := by
  refine ⟨IsSymm.ext fun i j ↦ hG.apply (Sum.inl i) (Sum.inl j),
    IsSymm.ext fun i j ↦ hG.apply (Sum.inr i) (Sum.inr j), ?_⟩
  ext i j; exact hG.apply (Sum.inl j) (Sum.inr i)

/-- Canonical square orthogonal trace-trick step matrix `Q_step ∈ orthogonalGroup` on
`Fin n₁ ⊕ Fin n₂`, obtained by reindexing `traceTrickTotalUnitary` along the canonical sum-`Fin`
equivalences `Fin r ⊕ Fin r₁ ≃ Fin n₁` and `Fin r ⊕ Fin r₂ ≃ Fin n₂`. -/
noncomputable def traceTrickStepOrthogonal {n₁ n₂ : ℕ}
    (G : Matrix (Fin n₁ ⊕ Fin n₂) (Fin n₁ ⊕ Fin n₂) ℝ) :
    Matrix (Fin n₁ ⊕ Fin n₂) (Fin n₁ ⊕ Fin n₂) ℝ :=
  let hsvd := exists_subspaceIsolation_offDiag_svd G.toBlocks₁₂
  let U₁ := hsvd.choose; let U₁_bar := hsvd.choose_spec.choose
  let U₂ := hsvd.choose_spec.choose_spec.choose
  let U₂_bar := hsvd.choose_spec.choose_spec.choose_spec.choose
  let d_N := hsvd.choose_spec.choose_spec.choose_spec.choose_spec.choose
  let hspec := hsvd.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
  let heig := exists_traceTrickReduced_eigendecomp
    (M₁₁_tilde := (2⁻¹ : ℝ) • (U₁ᵀ * G.toBlocks₁₁ * U₁ + (U₁ᵀ * G.toBlocks₁₁ * U₁)ᵀ))
    (M₂₂_tilde := (2⁻¹ : ℝ) • (U₂ᵀ * G.toBlocks₂₂ * U₂ + (U₂ᵀ * G.toBlocks₂₂ * U₂)ᵀ))
    (by rw [IsSymm, Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_transpose,
          add_comm])
    (by rw [IsSymm, Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_transpose,
          add_comm]) d_N
  let α₁ := heig.choose; let β₁ := heig.choose_spec.choose
  let β₂ := heig.choose_spec.choose_spec.choose
  let α₂ := heig.choose_spec.choose_spec.choose_spec.choose
  let e := Equiv.sumCongr (finSumFinEquiv.trans (finCongr hspec.1))
    (finSumFinEquiv.trans (finCongr hspec.2.1))
  (traceTrickTotalUnitary U₁ U₁_bar U₂ U₂_bar α₁ β₁ β₂ α₂).submatrix id e.symm

/-- Definitional expansion of `Papers.«arxiv-0804.4305».traceTrickStepOrthogonal`. -/
theorem traceTrickStepOrthogonal_def {n₁ n₂ : ℕ}
    (G : Matrix (Fin n₁ ⊕ Fin n₂) (Fin n₁ ⊕ Fin n₂) ℝ) :
    traceTrickStepOrthogonal G =
      let hsvd := exists_subspaceIsolation_offDiag_svd G.toBlocks₁₂
      let U₁ := hsvd.choose; let U₁_bar := hsvd.choose_spec.choose
      let U₂ := hsvd.choose_spec.choose_spec.choose
      let U₂_bar := hsvd.choose_spec.choose_spec.choose_spec.choose
      let d_N := hsvd.choose_spec.choose_spec.choose_spec.choose_spec.choose
      let hspec := hsvd.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
      let heig := exists_traceTrickReduced_eigendecomp
        (M₁₁_tilde := (2⁻¹ : ℝ) • (U₁ᵀ * G.toBlocks₁₁ * U₁ + (U₁ᵀ * G.toBlocks₁₁ * U₁)ᵀ))
        (M₂₂_tilde := (2⁻¹ : ℝ) • (U₂ᵀ * G.toBlocks₂₂ * U₂ + (U₂ᵀ * G.toBlocks₂₂ * U₂)ᵀ))
        (by rw [IsSymm, Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_transpose,
              add_comm])
        (by rw [IsSymm, Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_transpose,
              add_comm]) d_N
      let α₁ := heig.choose; let β₁ := heig.choose_spec.choose
      let β₂ := heig.choose_spec.choose_spec.choose
      let α₂ := heig.choose_spec.choose_spec.choose_spec.choose
      let e := Equiv.sumCongr (finSumFinEquiv.trans (finCongr hspec.1))
        (finSumFinEquiv.trans (finCongr hspec.2.1))
      (traceTrickTotalUnitary U₁ U₁_bar U₂ U₂_bar α₁ β₁ β₂ α₂).submatrix id e.symm := by
  rfl

/-- Single trace-trick orthogonal similarity step `Qᵀ * G * Q` on `Fin n₁ ⊕ Fin n₂`. -/
noncomputable def traceTrickStep {n₁ n₂ : ℕ}
    (G : Matrix (Fin n₁ ⊕ Fin n₂) (Fin n₁ ⊕ Fin n₂) ℝ) :
    Matrix (Fin n₁ ⊕ Fin n₂) (Fin n₁ ⊕ Fin n₂) ℝ :=
  (traceTrickStepOrthogonal G)ᵀ * G * traceTrickStepOrthogonal G

/-- Definitional expansion of `Papers.«arxiv-0804.4305».traceTrickStep`. -/
theorem traceTrickStep_def {n₁ n₂ : ℕ}
    (G : Matrix (Fin n₁ ⊕ Fin n₂) (Fin n₁ ⊕ Fin n₂) ℝ) :
    traceTrickStep G =
      (traceTrickStepOrthogonal G)ᵀ * G * traceTrickStepOrthogonal G := by
  rfl

/-- `k`-fold iterate of `traceTrickStep` starting at `G`. -/
noncomputable def traceTrickIter {n₁ n₂ : ℕ} :
    ℕ → Matrix (Fin n₁ ⊕ Fin n₂) (Fin n₁ ⊕ Fin n₂) ℝ →
      Matrix (Fin n₁ ⊕ Fin n₂) (Fin n₁ ⊕ Fin n₂) ℝ
  | 0, G => G
  | k + 1, G => traceTrickStep (traceTrickIter k G)

/-- Definitional recursion of `Papers.«arxiv-0804.4305».traceTrickIter`. -/
theorem traceTrickIter_def {n₁ n₂ : ℕ} (k : ℕ)
    (G : Matrix (Fin n₁ ⊕ Fin n₂) (Fin n₁ ⊕ Fin n₂) ℝ) :
    traceTrickIter k G =
      Nat.rec G (fun _ M ↦ traceTrickStep M) k := by
  induction k <;> simp [traceTrickIter, *]

@[simp, grind =]
theorem traceTrickIter_zero {n₁ n₂ : ℕ}
    (G : Matrix (Fin n₁ ⊕ Fin n₂) (Fin n₁ ⊕ Fin n₂) ℝ) :
    traceTrickIter 0 G = G := by
  rfl

@[simp, grind =]
theorem traceTrickIter_succ {n₁ n₂ : ℕ} (k : ℕ)
    (G : Matrix (Fin n₁ ⊕ Fin n₂) (Fin n₁ ⊕ Fin n₂) ℝ) :
    traceTrickIter (k + 1) G = traceTrickStep (traceTrickIter k G) := by
  rfl

/-- Accumulated orthogonal product `Q₀ * Q₁ * ⋯ * Q_{k-1}` across `k` trace-trick steps. -/
noncomputable def traceTrickIterOrthogonal {n₁ n₂ : ℕ} :
    ℕ → Matrix (Fin n₁ ⊕ Fin n₂) (Fin n₁ ⊕ Fin n₂) ℝ →
      Matrix (Fin n₁ ⊕ Fin n₂) (Fin n₁ ⊕ Fin n₂) ℝ
  | 0, _ => 1
  | k + 1, G => traceTrickIterOrthogonal k G * traceTrickStepOrthogonal (traceTrickIter k G)

/-- Definitional recursion of `Papers.«arxiv-0804.4305».traceTrickIterOrthogonal`. -/
theorem traceTrickIterOrthogonal_def {n₁ n₂ : ℕ} (k : ℕ)
    (G : Matrix (Fin n₁ ⊕ Fin n₂) (Fin n₁ ⊕ Fin n₂) ℝ) :
    traceTrickIterOrthogonal k G =
      Nat.rec 1 (fun j Q ↦ Q * traceTrickStepOrthogonal (traceTrickIter j G)) k := by
  induction k <;> simp [traceTrickIterOrthogonal, *]

@[simp, grind =]
theorem traceTrickIterOrthogonal_zero {n₁ n₂ : ℕ}
    (G : Matrix (Fin n₁ ⊕ Fin n₂) (Fin n₁ ⊕ Fin n₂) ℝ) :
    traceTrickIterOrthogonal 0 G = 1 := by
  rfl

@[simp, grind =]
theorem traceTrickIterOrthogonal_succ {n₁ n₂ : ℕ} (k : ℕ)
    (G : Matrix (Fin n₁ ⊕ Fin n₂) (Fin n₁ ⊕ Fin n₂) ℝ) :
    traceTrickIterOrthogonal (k + 1) G =
      traceTrickIterOrthogonal k G * traceTrickStepOrthogonal (traceTrickIter k G) := by
  rfl

private lemma traceTrickStep_witness_spec {n₁ n₂ : ℕ}
    (G : Matrix (Fin n₁ ⊕ Fin n₂) (Fin n₁ ⊕ Fin n₂) ℝ) :
    let r := min n₁ n₂; let r₁ := n₁ - r; let r₂ := n₂ - r
    ∃ (U₁ : Matrix (Fin n₁) (Fin r) ℝ) (U₁_bar : Matrix (Fin n₁) (Fin r₁) ℝ)
      (U₂ : Matrix (Fin n₂) (Fin r) ℝ) (U₂_bar : Matrix (Fin n₂) (Fin r₂) ℝ)
      (d_N : Fin r → ℝ) (α₁ β₁ β₂ α₂ : Matrix (Fin r) (Fin r) ℝ) (d₁ d₂ : Fin r → ℝ)
      (hr₁ : r + r₁ = n₁) (hr₂ : r + r₂ = n₂),
      let e := Equiv.sumCongr (finSumFinEquiv.trans (finCongr hr₁))
        (finSumFinEquiv.trans (finCongr hr₂))
      (Matrix.fromCols U₁ U₁_bar)ᵀ * Matrix.fromCols U₁ U₁_bar = 1 ∧
      (Matrix.fromCols U₂ U₂_bar)ᵀ * Matrix.fromCols U₂ U₂_bar = 1 ∧
      (∀ i, 0 ≤ d_N i) ∧ Antitone d_N ∧
      G.toBlocks₁₂ = U₁ * Matrix.diagonal d_N * U₂ᵀ ∧
      Matrix.fromBlocks α₁ β₂ β₁ α₂ ∈ Matrix.orthogonalGroup (Fin r ⊕ Fin r) ℝ ∧
      (Matrix.fromBlocks α₁ β₂ β₁ α₂)ᵀ *
          traceTrickReducedMatrix ((2⁻¹ : ℝ) • (U₁ᵀ * G.toBlocks₁₁ * U₁ +
            (U₁ᵀ * G.toBlocks₁₁ * U₁)ᵀ))
          ((2⁻¹ : ℝ) • (U₂ᵀ * G.toBlocks₂₂ * U₂ + (U₂ᵀ * G.toBlocks₂₂ * U₂)ᵀ)) d_N *
          Matrix.fromBlocks α₁ β₂ β₁ α₂ =
        Matrix.fromBlocks (Matrix.diagonal d₁) 0 0 (Matrix.diagonal d₂) ∧
      Antitone d₁ ∧ Antitone d₂ ∧ (∀ i j : Fin r, d₂ j ≤ d₁ i) ∧
      traceTrickStepOrthogonal G =
        (traceTrickTotalUnitary U₁ U₁_bar U₂ U₂_bar α₁ β₁ β₂ α₂).submatrix id e.symm := by
  intro r r₁ r₂
  let hsvd := exists_subspaceIsolation_offDiag_svd G.toBlocks₁₂
  let U₁ := hsvd.choose; let U₁_bar := hsvd.choose_spec.choose
  let U₂ := hsvd.choose_spec.choose_spec.choose
  let U₂_bar := hsvd.choose_spec.choose_spec.choose_spec.choose
  let d_N := hsvd.choose_spec.choose_spec.choose_spec.choose_spec.choose
  let hspec := hsvd.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
  let heig := exists_traceTrickReduced_eigendecomp
    (symmPart_isSymm (U₁ᵀ * G.toBlocks₁₁ * U₁))
    (symmPart_isSymm (U₂ᵀ * G.toBlocks₂₂ * U₂)) d_N
  let α₁ := heig.choose; let β₁ := heig.choose_spec.choose
  let β₂ := heig.choose_spec.choose_spec.choose
  let α₂ := heig.choose_spec.choose_spec.choose_spec.choose
  let d₁ := heig.choose_spec.choose_spec.choose_spec.choose_spec.choose
  let d₂ := heig.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose
  let heig_spec := heig.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
  exact ⟨U₁, U₁_bar, U₂, U₂_bar, d_N, α₁, β₁, β₂, α₂, d₁, d₂, hspec.1, hspec.2.1,
    hspec.2.2.1, hspec.2.2.2.1, hspec.2.2.2.2.1, hspec.2.2.2.2.2.1, hspec.2.2.2.2.2.2,
    heig_spec.1, heig_spec.2.1, heig_spec.2.2.1, heig_spec.2.2.2.1, heig_spec.2.2.2.2, rfl⟩

/-- `traceTrickStepOrthogonal G` belongs to `orthogonalGroup (Fin n₁ ⊕ Fin n₂) ℝ`. -/
theorem traceTrickStepOrthogonal_mem_orthogonalGroup {n₁ n₂ : ℕ}
    (G : Matrix (Fin n₁ ⊕ Fin n₂) (Fin n₁ ⊕ Fin n₂) ℝ) :
    traceTrickStepOrthogonal G ∈ Matrix.orthogonalGroup (Fin n₁ ⊕ Fin n₂) ℝ := by
  obtain ⟨U₁, U₁_bar, U₂, U₂_bar, _, α₁, β₁, β₂, α₂, _, _, hr₁, hr₂, h₁, h₂, -, -, -,
    hQ_red, -, -, -, -, hQ_eq⟩ := traceTrickStep_witness_spec G
  let e := Equiv.sumCongr (finSumFinEquiv.trans (finCongr hr₁))
    (finSumFinEquiv.trans (finCongr hr₂))
  let U_tot := traceTrickTotalUnitary U₁ U₁_bar U₂ U₂_bar α₁ β₁ β₂ α₂
  have hUt_orth :=
    traceTrickEmbeddedUnitary_mem_orthogonalGroup (r₁ := n₁ - min n₁ n₂)
      (r₂ := n₂ - min n₁ n₂) hQ_red
  have htot_right : U_tot * U_totᵀ = 1 := by
    dsimp [U_tot]; rw [traceTrickTotalUnitary_def, Matrix.transpose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc _ _ᵀ, (Matrix.mem_orthogonalGroup_iff _ ℝ).mp hUt_orth,
      Matrix.one_mul, subspaceIsolationMatrix_mul_transpose_self hr₁ hr₂ h₁ h₂]
  rw [Matrix.mem_orthogonalGroup_iff, hQ_eq, Matrix.transpose_submatrix]
  change U_tot.submatrix id e.symm * U_totᵀ.submatrix e.symm id = 1
  rw [Matrix.submatrix_mul_equiv U_tot U_totᵀ id e.symm id, htot_right, Matrix.submatrix_id_id]

/-- `traceTrickIterOrthogonal k G` belongs to `orthogonalGroup (Fin n₁ ⊕ Fin n₂) ℝ` for every
`k`. -/
theorem traceTrickIterOrthogonal_mem_orthogonalGroup {n₁ n₂ : ℕ} (k : ℕ)
    (G : Matrix (Fin n₁ ⊕ Fin n₂) (Fin n₁ ⊕ Fin n₂) ℝ) :
    traceTrickIterOrthogonal k G ∈ Matrix.orthogonalGroup (Fin n₁ ⊕ Fin n₂) ℝ := by
  induction k with
  | zero => exact Submonoid.one_mem _
  | succ k ih =>
    rw [traceTrickIterOrthogonal_succ]
    exact Submonoid.mul_mem _ ih (traceTrickStepOrthogonal_mem_orthogonalGroup _)

/-- Orthogonal congruence identity `traceTrickIter k G = Q_kᵀ * G * Q_k`. -/
theorem traceTrickIter_eq_conj {n₁ n₂ : ℕ} (k : ℕ)
    (G : Matrix (Fin n₁ ⊕ Fin n₂) (Fin n₁ ⊕ Fin n₂) ℝ) :
    traceTrickIter k G =
      (traceTrickIterOrthogonal k G)ᵀ * G * traceTrickIterOrthogonal k G := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [traceTrickIter_succ, traceTrickStep_def, traceTrickIterOrthogonal_succ,
      Matrix.transpose_mul, ih]
    simp only [Matrix.mul_assoc]

/-- `traceTrickStep G` preserves symmetry. -/
theorem isSymm_traceTrickStep {n₁ n₂ : ℕ}
    {G : Matrix (Fin n₁ ⊕ Fin n₂) (Fin n₁ ⊕ Fin n₂) ℝ} (hG : G.IsSymm) :
    (traceTrickStep G).IsSymm := by
  rw [IsSymm, traceTrickStep_def, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, hG.eq, Matrix.mul_assoc]

/-- `traceTrickIter k G` preserves symmetry for every `k`. -/
theorem isSymm_traceTrickIter {n₁ n₂ : ℕ} (k : ℕ)
    {G : Matrix (Fin n₁ ⊕ Fin n₂) (Fin n₁ ⊕ Fin n₂) ℝ} (hG : G.IsSymm) :
    (traceTrickIter k G).IsSymm := by
  induction k with
  | zero => exact hG
  | succ k ih => exact isSymm_traceTrickStep ih

/-- `traceTrickStep G` preserves positive semidefiniteness. -/
theorem posSemidef_traceTrickStep {n₁ n₂ : ℕ}
    {G : Matrix (Fin n₁ ⊕ Fin n₂) (Fin n₁ ⊕ Fin n₂) ℝ} (hG : G.PosSemidef) :
    (traceTrickStep G).PosSemidef := by
  rw [traceTrickStep_def]
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    hG.conjTranspose_mul_mul_same (traceTrickStepOrthogonal G)

/-- `traceTrickIter k G` preserves positive semidefiniteness for every `k`. -/
theorem posSemidef_traceTrickIter {n₁ n₂ : ℕ} (k : ℕ)
    {G : Matrix (Fin n₁ ⊕ Fin n₂) (Fin n₁ ⊕ Fin n₂) ℝ} (hG : G.PosSemidef) :
    (traceTrickIter k G).PosSemidef := by
  induction k with
  | zero => exact hG
  | succ k ih => exact posSemidef_traceTrickStep ih

/-- Every iterate `traceTrickIter k G` has the same total trace as `G`. -/
@[simp]
theorem trace_traceTrickIter {n₁ n₂ : ℕ} (k : ℕ)
    (G : Matrix (Fin n₁ ⊕ Fin n₂) (Fin n₁ ⊕ Fin n₂) ℝ) :
    (traceTrickIter k G).trace = G.trace := by
  rw [traceTrickIter_eq_conj, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
    (Matrix.mem_orthogonalGroup_iff _ ℝ).mp (traceTrickIterOrthogonal_mem_orthogonalGroup k G),
    Matrix.one_mul]

/-- When `G` is positive semidefinite, `(traceTrickIter k G).toBlocks₁₁.trace ≤ G.trace` for every
`k : ℕ`. -/
theorem traceTrickIter_block11_trace_le_trace_of_posSemidef {n₁ n₂ : ℕ} (k : ℕ)
    {G : Matrix (Fin n₁ ⊕ Fin n₂) (Fin n₁ ⊕ Fin n₂) ℝ} (hG : G.PosSemidef) :
    (traceTrickIter k G).toBlocks₁₁.trace ≤ G.trace := by
  have hpsd := posSemidef_traceTrickIter k hG
  have h22_nn : 0 ≤ (traceTrickIter k G).toBlocks₂₂.trace := by
    rw [Matrix.trace]
    exact Finset.sum_nonneg fun i _ ↦ hpsd.diag_nonneg (i := Sum.inr i)
  linarith [toBlocks_trace_add (traceTrickIter k G), trace_traceTrickIter k G]

/-- Canonical one-step subspace-isolation, reduced-eigendecomposition, block-11 trace difference,
and reindexed `(1, 2)` off-diagonal block formulas for `traceTrickStep G` when `G` is symmetric.
-/
theorem traceTrickStep_blocks_of_isSymm {n₁ n₂ : ℕ}
    {G : Matrix (Fin n₁ ⊕ Fin n₂) (Fin n₁ ⊕ Fin n₂) ℝ} (hG : G.IsSymm) :
    let r := min n₁ n₂; let r₁ := n₁ - r; let r₂ := n₂ - r
    ∃ (U₁ : Matrix (Fin n₁) (Fin r) ℝ) (U₁_bar : Matrix (Fin n₁) (Fin r₁) ℝ)
      (U₂ : Matrix (Fin n₂) (Fin r) ℝ) (U₂_bar : Matrix (Fin n₂) (Fin r₂) ℝ)
      (d_N : Fin r → ℝ) (α₁ β₁ β₂ α₂ : Matrix (Fin r) (Fin r) ℝ) (d₁ d₂ : Fin r → ℝ)
      (hr₁ : r + r₁ = n₁) (hr₂ : r + r₂ = n₂),
      let e₁ : Fin r ⊕ Fin r₁ ≃ Fin n₁ := finSumFinEquiv.trans (finCongr hr₁)
      let e₂ : Fin r ⊕ Fin r₂ ≃ Fin n₂ := finSumFinEquiv.trans (finCongr hr₂)
      (Matrix.fromCols U₁ U₁_bar)ᵀ * Matrix.fromCols U₁ U₁_bar = 1 ∧
      (Matrix.fromCols U₂ U₂_bar)ᵀ * Matrix.fromCols U₂ U₂_bar = 1 ∧
      (∀ i, 0 ≤ d_N i) ∧
      G.toBlocks₁₂ = U₁ * Matrix.diagonal d_N * U₂ᵀ ∧
      U₁ᵀ * G.toBlocks₁₂ * U₂ = Matrix.diagonal d_N ∧
      Matrix.fromBlocks α₁ β₂ β₁ α₂ ∈ Matrix.orthogonalGroup (Fin r ⊕ Fin r) ℝ ∧
      (Matrix.fromBlocks α₁ β₂ β₁ α₂)ᵀ *
          traceTrickReducedMatrix (U₁ᵀ * G.toBlocks₁₁ * U₁) (U₂ᵀ * G.toBlocks₂₂ * U₂) d_N *
          Matrix.fromBlocks α₁ β₂ β₁ α₂ =
        Matrix.fromBlocks (Matrix.diagonal d₁) 0 0 (Matrix.diagonal d₂) ∧
      (∀ i j : Fin r, d₂ j ≤ d₁ i) ∧
      (traceTrickStep G).toBlocks₁₁.trace - G.toBlocks₁₁.trace =
        (∑ i : Fin r, d₁ i) - (U₁ᵀ * G.toBlocks₁₁ * U₁).trace ∧
      (traceTrickStep G).toBlocks₁₂ =
        (Matrix.fromBlocks (0 : Matrix (Fin r) (Fin r) ℝ)
          (β₁ᵀ * U₂ᵀ * G.toBlocks₂₂ * U₂_bar)
          (β₂ᵀ * U₁ᵀ * G.toBlocks₁₁ * U₁_bar)ᵀ 0).submatrix e₁.symm e₂.symm := by
  intro r r₁ r₂
  obtain ⟨hG₁₁, hG₂₂, hG₂₁⟩ := toBlocks_isSymm hG
  obtain ⟨U₁, U₁_bar, U₂, U₂_bar, d_N, α₁, β₁, β₂, α₂, d₁, d₂, hr₁, hr₂,
    h₁, h₂, hd_N_nn, -, hsvd, hQ_red, hred0, -, -, hsep, hQ_eq⟩ := traceTrickStep_witness_spec G
  rw [symmPart_eq_self (isSymm_quad hG₁₁ U₁),
    symmPart_eq_self (isSymm_quad hG₂₂ U₂)] at hred0
  let e₁ : Fin r ⊕ Fin r₁ ≃ Fin n₁ := finSumFinEquiv.trans (finCongr hr₁)
  let e₂ : Fin r ⊕ Fin r₂ ≃ Fin n₂ := finSumFinEquiv.trans (finCongr hr₂)
  let e := Equiv.sumCongr e₁ e₂
  let U_tot := traceTrickTotalUnitary U₁ U₁_bar U₂ U₂_bar α₁ β₁ β₂ α₂
  have hG_fb : G = Matrix.fromBlocks G.toBlocks₁₁ G.toBlocks₁₂ G.toBlocks₁₂ᵀ G.toBlocks₂₂ := by
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks G]
    rw [hG₂₁]
  have hsvd_proj :=
    (subspaceIsolation_conj_of_offDiag_svd h₁ h₂ G.toBlocks₁₁ G.toBlocks₂₂ hsvd).1
  have hconj_tot : U_totᵀ * G * U_tot =
      (traceTrickEmbeddedUnitary (r₁ := r₁) (r₂ := r₂) α₁ β₁ β₂ α₂)ᵀ *
        ((subspaceIsolationMatrix U₁ U₁_bar U₂ U₂_bar)ᵀ *
          Matrix.fromBlocks G.toBlocks₁₁ G.toBlocks₁₂ G.toBlocks₁₂ᵀ G.toBlocks₂₂ *
          subspaceIsolationMatrix U₁ U₁_bar U₂ U₂_bar) *
        traceTrickEmbeddedUnitary (r₁ := r₁) (r₂ := r₂) α₁ β₁ β₂ α₂ := by
    dsimp [U_tot]; rw [traceTrickTotalUnitary_def, Matrix.transpose_mul, ← hG_fb]
    simp only [Matrix.mul_assoc]
  have hblocks := traceTrick_conj_blocks h₁ h₂ hG₁₁ hG₂₂ hsvd hred0
  dsimp at hblocks
  have hstep_sub : traceTrickStep G = (U_totᵀ * G * U_tot).submatrix e.symm e.symm := by
    rw [traceTrickStep_def, hQ_eq, Matrix.transpose_submatrix]
    have hleft : U_totᵀ.submatrix e.symm id * G = (U_totᵀ * G).submatrix e.symm id := by
      simpa only [Equiv.coe_refl, Matrix.submatrix_id_id] using
        Matrix.submatrix_mul_equiv U_totᵀ G e.symm (Equiv.refl _) id
    have hright : (U_totᵀ * G).submatrix e.symm id * U_tot.submatrix id e.symm =
        (U_totᵀ * G * U_tot).submatrix e.symm e.symm := by
      simpa only [Equiv.coe_refl] using
        Matrix.submatrix_mul_equiv (U_totᵀ * G) U_tot e.symm (Equiv.refl _) e.symm
    exact (congrArg (· * U_tot.submatrix id e.symm) hleft).trans hright
  have h11_eq : (traceTrickStep G).toBlocks₁₁ =
      (Matrix.fromBlocks (Matrix.diagonal d₁) (α₁ᵀ * U₁ᵀ * G.toBlocks₁₁ * U₁_bar)
        (α₁ᵀ * U₁ᵀ * G.toBlocks₁₁ * U₁_bar)ᵀ
        (U₁_barᵀ * G.toBlocks₁₁ * U₁_bar)).submatrix e₁.symm e₁.symm := by
    rw [hstep_sub, hconj_tot]; erw [hblocks]; ext i j; rfl
  have h12_eq : (traceTrickStep G).toBlocks₁₂ =
      (Matrix.fromBlocks (0 : Matrix (Fin r) (Fin r) ℝ)
        (β₁ᵀ * U₂ᵀ * G.toBlocks₂₂ * U₂_bar)
        (β₂ᵀ * U₁ᵀ * G.toBlocks₁₁ * U₁_bar)ᵀ 0).submatrix e₁.symm e₂.symm := by
    rw [hstep_sub, hconj_tot]; erw [hblocks]; ext i j; rfl
  have htr_step : (traceTrickStep G).toBlocks₁₁.trace =
      (∑ i : Fin r, d₁ i) + (U₁_barᵀ * G.toBlocks₁₁ * U₁_bar).trace := by
    rw [h11_eq, Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.submatrix_apply]
    rw [Equiv.sum_comp e₁.symm fun x ↦
      Matrix.fromBlocks (Matrix.diagonal d₁) (α₁ᵀ * U₁ᵀ * G.toBlocks₁₁ * U₁_bar)
        (α₁ᵀ * U₁ᵀ * G.toBlocks₁₁ * U₁_bar)ᵀ (U₁_barᵀ * G.toBlocks₁₁ * U₁_bar) x x,
      Fintype.sum_sum_type]
    simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₂, Matrix.diagonal_apply_eq,
      Matrix.trace, Matrix.diag_apply]
    rfl
  obtain ⟨hU₁_c, hU₁_bar_c, hU₁_orth_c⟩ := (fromCols_transpose_mul_self_eq_one_iff _ _).mp h₁
  have htr_G₁₁ :=
    subspaceIsolation_trace_first_two_blocks hr₁ hU₁_c hU₁_bar_c hU₁_orth_c G.toBlocks₁₁
  exact ⟨U₁, U₁_bar, U₂, U₂_bar, d_N, α₁, β₁, β₂, α₂, d₁, d₂, hr₁, hr₂,
    h₁, h₂, hd_N_nn, hsvd, hsvd_proj, hQ_red, hred0, hsep, by linarith, h12_eq⟩

/-- For any symmetric partitioned matrix `G`, one trace-trick step never decreases
`G.toBlocks₁₁.trace`. -/
theorem traceTrickStep_block11_trace_ge {n₁ n₂ : ℕ}
    {G : Matrix (Fin n₁ ⊕ Fin n₂) (Fin n₁ ⊕ Fin n₂) ℝ} (hG : G.IsSymm) :
    G.toBlocks₁₁.trace ≤ (traceTrickStep G).toBlocks₁₁.trace := by
  obtain ⟨U₁, _, U₂, _, d_N, _, _, _, _, d₁, _, _, _, -, -, -, -, -, hQ_red, hred, hsep,
    htr_diff, -⟩ := traceTrickStep_blocks_of_isSymm hG
  have hge := le_of_max_le_left
    (traceTrick_reduced_trace_ge (U₁ᵀ * G.toBlocks₁₁ * U₁) (U₂ᵀ * G.toBlocks₂₂ * U₂)
      d_N hQ_red hred hsep)
  linarith

/-- **Strict Block-11 Trace Increase**: for any symmetric partitioned matrix `G` with nonzero
off-diagonal block `G.toBlocks₁₂ ≠ 0`, one trace-trick step strictly increases
`G.toBlocks₁₁.trace`. -/
theorem traceTrickStep_block11_trace_gt_of_offDiag_ne_zero {n₁ n₂ : ℕ}
    {G : Matrix (Fin n₁ ⊕ Fin n₂) (Fin n₁ ⊕ Fin n₂) ℝ} (hG : G.IsSymm)
    (hoff : G.toBlocks₁₂ ≠ 0) :
    G.toBlocks₁₁.trace < (traceTrickStep G).toBlocks₁₁.trace := by
  obtain ⟨U₁, _, U₂, _, d_N, _, _, _, _, d₁, _, _, _, -, -, -, hsvd, -, hQ_red, hred, hsep,
    htr_diff, -⟩ := traceTrickStep_blocks_of_isSymm hG
  have hd_ne : Matrix.diagonal d_N ≠ 0 := fun hd0 ↦
    hoff (by rw [hsvd, hd0, Matrix.mul_zero, Matrix.zero_mul])
  have hgt := lt_of_le_of_lt (le_max_left _ _)
    (traceTrick_reduced_trace_gt_of_offDiag_ne_zero
      (U₁ᵀ * G.toBlocks₁₁ * U₁) (U₂ᵀ * G.toBlocks₂₂ * U₂) hd_ne hQ_red hred hsep)
  linarith

/-- For any symmetric partitioned matrix `G`, `k ↦ (traceTrickIter k G).toBlocks₁₁.trace` is
monotone nondecreasing. -/
theorem monotone_traceTrickIter_block11_trace {n₁ n₂ : ℕ}
    {G : Matrix (Fin n₁ ⊕ Fin n₂) (Fin n₁ ⊕ Fin n₂) ℝ} (hG : G.IsSymm) :
    Monotone fun k ↦ (traceTrickIter k G).toBlocks₁₁.trace :=
  monotone_nat_of_le_succ fun k ↦ traceTrickStep_block11_trace_ge (isSymm_traceTrickIter k hG)

end TraceTrickIteration

end Papers.arxiv_0804_4305
