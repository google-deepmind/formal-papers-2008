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
public import Papers.arxiv_0804_4305.SubspaceIsolation

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.Spectrum

/-!
# Reduced `2r × 2r` Diagonalization and the Trace Trick

Formalization of the reduced `2r × 2r` spectral diagonalization, embedded and total orthogonal
block transformations `U_tilde` and `U_total`, and strict `(1, 1)`-block trace increase from
Section 6 (`Blocks and the trace trick`) of Alvaro Francisco Huertas-Rosero, *An Algorithm for
Singular Value Decomposition of Matrices in Blocks* (`arXiv:0804.4305v2`, lines 323–376,
Eqs. 31–35 of `SVD_block_algorithm.tex`).

## Main declarations

* `Papers.«arxiv-0804.4305».traceTrickReducedMatrix`,
  `Papers.«arxiv-0804.4305».isSymm_traceTrickReducedMatrix`,
  `Papers.«arxiv-0804.4305».exists_traceTrickReduced_eigendecomp`,
  `Papers.«arxiv-0804.4305».traceTrick_posSemidef_diagonal`:
  reduced `2r × 2r` symmetric block matrix `[[M₁₁_tilde, D_N], [D_N, M₂₂_tilde]]`, ordered
  spectral diagonalization, and nonnegativity transfer from positive semidefiniteness (Eq. 31).
* `Papers.«arxiv-0804.4305».traceTrickEmbeddedUnitary`,
  `Papers.«arxiv-0804.4305».traceTrickEmbeddedUnitary_mem_orthogonalGroup`,
  `Papers.«arxiv-0804.4305».traceTrickTotalUnitary`,
  `Papers.«arxiv-0804.4305».traceTrickTotalUnitary_eq_fromBlocks`,
  `Papers.«arxiv-0804.4305».traceTrick_conj_blocks`:
  embedded `4 × 4` orthogonal matrix `U_tilde`, total transformation `U_total = S * U_tilde`,
  and exact `4 × 4` block congruence form (Eqs. 32–35).
* `Papers.«arxiv-0804.4305».traceTrick_reduced_trace_ge`,
  `Papers.«arxiv-0804.4305».traceTrick_reduced_trace_gt_of_offDiag_ne_zero`,
  `Papers.«arxiv-0804.4305».traceTrick_block11_trace_gt_of_offDiag_ne_zero`,
  `Papers.«arxiv-0804.4305».traceTrick_block11_trace_gt_gram_witness`:
  weak and strict reduced trace-concentration bounds, strict `(1, 1)`-block trace increase
  whenever `M₁₂ ≠ 0`, and non-vacuous `2 × 2` Gram-matrix witness.
* `Papers.«arxiv-0804.4305».traceTrick_eq33_printed_XZ_counterexample`:
  counterexample witnessing the printed `M₁₁`-for-`M₂₂` substitution in `X` and `Z` (Eqs. 32–33).

## Source correspondence

Corresponds to `SVD_block_algorithm.tex` (`arXiv:0804.4305v2`),
Section 6 (lines 323–376, Eqs. 31–35):
* Eq. 31 (lines 324–342): `Papers.«arxiv-0804.4305».traceTrickReducedMatrix`,
  `Papers.«arxiv-0804.4305».exists_traceTrickReduced_eigendecomp`,
  `Papers.«arxiv-0804.4305».traceTrick_posSemidef_diagonal`.
* Eqs. 32–33 (lines 344–358): `Papers.«arxiv-0804.4305».traceTrick_conj_blocks`.
* Eq. 34 (lines 360–366): `Papers.«arxiv-0804.4305».traceTrickEmbeddedUnitary`,
  `Papers.«arxiv-0804.4305».traceTrickEmbeddedUnitary_mem_orthogonalGroup`.
* Lines 367–369: `Papers.«arxiv-0804.4305».traceTrick_reduced_trace_ge`,
  `Papers.«arxiv-0804.4305».traceTrick_reduced_trace_gt_of_offDiag_ne_zero`,
  `Papers.«arxiv-0804.4305».traceTrick_block11_trace_gt_of_offDiag_ne_zero`,
  `Papers.«arxiv-0804.4305».traceTrick_block11_trace_gt_gram_witness`.
* Eq. 35 (lines 370–375): `Papers.«arxiv-0804.4305».traceTrickTotalUnitary`,
  `Papers.«arxiv-0804.4305».traceTrickTotalUnitary_eq_fromBlocks`.

## Formalization Notes

* Eqs. (32)–(33) (lines 349, 356–357) write `Y` instead of `Yᵀ` in subblock `(2, 3)` and write
  `M₁₁` instead of `M₂₂` in the definitions of `X` and `Z`; see
  `Papers.«arxiv-0804.4305».traceTrick_eq33_printed_XZ_counterexample`.
-/

public section

namespace Papers.arxiv_0804_4305

open Matrix

/-! ### Reduced `2r × 2r` Diagonalization, `U_tilde`, `U_total`, and Strict Trace Increase -/

section ReducedAndTraceIncrease

/-- Reduced `2r × 2r` symmetric block matrix `[[M₁₁_tilde, D_N], [D_N, M₂₂_tilde]]` isolating
the singular subspaces of the off-diagonal block. -/
def traceTrickReducedMatrix {r : ℕ} (M₁₁_tilde M₂₂_tilde : Matrix (Fin r) (Fin r) ℝ)
    (d_N : Fin r → ℝ) : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℝ :=
  Matrix.fromBlocks M₁₁_tilde (Matrix.diagonal d_N) (Matrix.diagonal d_N) M₂₂_tilde

/-- Definitional expansion of `Papers.«arxiv-0804.4305».traceTrickReducedMatrix`. -/
theorem traceTrickReducedMatrix_def {r : ℕ} (M₁₁_tilde M₂₂_tilde : Matrix (Fin r) (Fin r) ℝ)
    (d_N : Fin r → ℝ) :
    traceTrickReducedMatrix M₁₁_tilde M₂₂_tilde d_N =
      Matrix.fromBlocks M₁₁_tilde (Matrix.diagonal d_N) (Matrix.diagonal d_N) M₂₂_tilde := by
  rfl

@[simp, grind =] theorem toBlocks₁₁_traceTrickReducedMatrix {r : ℕ}
    (M₁₁_tilde M₂₂_tilde : Matrix (Fin r) (Fin r) ℝ) (d_N : Fin r → ℝ) :
    (traceTrickReducedMatrix M₁₁_tilde M₂₂_tilde d_N).toBlocks₁₁ = M₁₁_tilde := by rfl
@[simp, grind =] theorem toBlocks₁₂_traceTrickReducedMatrix {r : ℕ}
    (M₁₁_tilde M₂₂_tilde : Matrix (Fin r) (Fin r) ℝ) (d_N : Fin r → ℝ) :
    (traceTrickReducedMatrix M₁₁_tilde M₂₂_tilde d_N).toBlocks₁₂ = Matrix.diagonal d_N := by rfl
@[simp, grind =] theorem toBlocks₂₁_traceTrickReducedMatrix {r : ℕ}
    (M₁₁_tilde M₂₂_tilde : Matrix (Fin r) (Fin r) ℝ) (d_N : Fin r → ℝ) :
    (traceTrickReducedMatrix M₁₁_tilde M₂₂_tilde d_N).toBlocks₂₁ = Matrix.diagonal d_N := by rfl
@[simp, grind =] theorem toBlocks₂₂_traceTrickReducedMatrix {r : ℕ}
    (M₁₁_tilde M₂₂_tilde : Matrix (Fin r) (Fin r) ℝ) (d_N : Fin r → ℝ) :
    (traceTrickReducedMatrix M₁₁_tilde M₂₂_tilde d_N).toBlocks₂₂ = M₂₂_tilde := by rfl

/-- `traceTrickReducedMatrix M₁₁_tilde M₂₂_tilde d_N` is symmetric whenever `M₁₁_tilde` and
`M₂₂_tilde` are symmetric. -/
theorem isSymm_traceTrickReducedMatrix {r : ℕ}
    {M₁₁_tilde M₂₂_tilde : Matrix (Fin r) (Fin r) ℝ}
    (h₁ : M₁₁_tilde.IsSymm) (h₂ : M₂₂_tilde.IsSymm) (d_N : Fin r → ℝ) :
    (traceTrickReducedMatrix M₁₁_tilde M₂₂_tilde d_N).IsSymm :=
  IsSymm.fromBlocks h₁ (Matrix.diagonal_transpose d_N) h₂

/-- Embedded `4 × 4` orthogonal matrix `U_tilde` extending a `2r × 2r` block transformation
`[[α₁, β₂], [β₁, α₂]]` by identities on the complementary blocks `Fin r₁` and `Fin r₂`. -/
def traceTrickEmbeddedUnitary {r r₁ r₂ : ℕ} (α₁ β₁ β₂ α₂ : Matrix (Fin r) (Fin r) ℝ) :
    Matrix ((Fin r ⊕ Fin r₁) ⊕ (Fin r ⊕ Fin r₂)) ((Fin r ⊕ Fin r₁) ⊕ (Fin r ⊕ Fin r₂)) ℝ :=
  Matrix.fromBlocks (Matrix.fromBlocks α₁ 0 0 1) (Matrix.fromBlocks β₂ 0 0 0)
    (Matrix.fromBlocks β₁ 0 0 0) (Matrix.fromBlocks α₂ 0 0 1)

/-- Definitional expansion of `Papers.«arxiv-0804.4305».traceTrickEmbeddedUnitary`. -/
theorem traceTrickEmbeddedUnitary_def {r r₁ r₂ : ℕ} (α₁ β₁ β₂ α₂ : Matrix (Fin r) (Fin r) ℝ) :
    traceTrickEmbeddedUnitary (r₁ := r₁) (r₂ := r₂) α₁ β₁ β₂ α₂ =
      Matrix.fromBlocks (Matrix.fromBlocks α₁ 0 0 1) (Matrix.fromBlocks β₂ 0 0 0)
        (Matrix.fromBlocks β₁ 0 0 0) (Matrix.fromBlocks α₂ 0 0 1) := by rfl

/-- Orthogonality transfer from the `2r × 2r` reduced unitary `fromBlocks α₁ β₂ β₁ α₂` to
`traceTrickEmbeddedUnitary α₁ β₁ β₂ α₂`. -/
theorem traceTrickEmbeddedUnitary_mem_orthogonalGroup {r r₁ r₂ : ℕ}
    {α₁ β₁ β₂ α₂ : Matrix (Fin r) (Fin r) ℝ}
    (hQ : Matrix.fromBlocks α₁ β₂ β₁ α₂ ∈ Matrix.orthogonalGroup (Fin r ⊕ Fin r) ℝ) :
    traceTrickEmbeddedUnitary (r₁ := r₁) (r₂ := r₂) α₁ β₁ β₂ α₂ ∈
      Matrix.orthogonalGroup ((Fin r ⊕ Fin r₁) ⊕ (Fin r ⊕ Fin r₂)) ℝ := by
  have hQQt := (Matrix.mem_orthogonalGroup_iff (Fin r ⊕ Fin r) ℝ).mp hQ
  rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one] at hQQt
  obtain ⟨h11, h12, h21, h22⟩ := Matrix.fromBlocks_inj.mp hQQt
  rw [Matrix.mem_orthogonalGroup_iff, traceTrickEmbeddedUnitary_def,
    Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
  refine Matrix.fromBlocks_inj.mpr ⟨?_, ?_, ?_, ?_⟩ <;>
    · rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
        Matrix.fromBlocks_multiply, Matrix.fromBlocks_add]
      try rw [← Matrix.fromBlocks_one]
      simp [h11, h12, h21, h22]

/-- Total subspace-plus-reduced block transformation `U_total = S * U_tilde`. -/
def traceTrickTotalUnitary {n₁ n₂ r r₁ r₂ : ℕ}
    (U₁ : Matrix (Fin n₁) (Fin r) ℝ) (U₁_bar : Matrix (Fin n₁) (Fin r₁) ℝ)
    (U₂ : Matrix (Fin n₂) (Fin r) ℝ) (U₂_bar : Matrix (Fin n₂) (Fin r₂) ℝ)
    (α₁ β₁ β₂ α₂ : Matrix (Fin r) (Fin r) ℝ) :
    Matrix (Fin n₁ ⊕ Fin n₂) ((Fin r ⊕ Fin r₁) ⊕ (Fin r ⊕ Fin r₂)) ℝ :=
  subspaceIsolationMatrix U₁ U₁_bar U₂ U₂_bar *
    traceTrickEmbeddedUnitary (r₁ := r₁) (r₂ := r₂) α₁ β₁ β₂ α₂

/-- Definitional expansion of `Papers.«arxiv-0804.4305».traceTrickTotalUnitary`. -/
theorem traceTrickTotalUnitary_def {n₁ n₂ r r₁ r₂ : ℕ}
    (U₁ : Matrix (Fin n₁) (Fin r) ℝ) (U₁_bar : Matrix (Fin n₁) (Fin r₁) ℝ)
    (U₂ : Matrix (Fin n₂) (Fin r) ℝ) (U₂_bar : Matrix (Fin n₂) (Fin r₂) ℝ)
    (α₁ β₁ β₂ α₂ : Matrix (Fin r) (Fin r) ℝ) :
    traceTrickTotalUnitary U₁ U₁_bar U₂ U₂_bar α₁ β₁ β₂ α₂ =
      subspaceIsolationMatrix U₁ U₁_bar U₂ U₂_bar *
        traceTrickEmbeddedUnitary (r₁ := r₁) (r₂ := r₂) α₁ β₁ β₂ α₂ := by rfl

/-- Explicit `2 × 4` block formula for `U_total = S * U_tilde`. -/
theorem traceTrickTotalUnitary_eq_fromBlocks {n₁ n₂ r r₁ r₂ : ℕ}
    (U₁ : Matrix (Fin n₁) (Fin r) ℝ) (U₁_bar : Matrix (Fin n₁) (Fin r₁) ℝ)
    (U₂ : Matrix (Fin n₂) (Fin r) ℝ) (U₂_bar : Matrix (Fin n₂) (Fin r₂) ℝ)
    (α₁ β₁ β₂ α₂ : Matrix (Fin r) (Fin r) ℝ) :
    traceTrickTotalUnitary U₁ U₁_bar U₂ U₂_bar α₁ β₁ β₂ α₂ =
      Matrix.fromBlocks (Matrix.fromCols (U₁ * α₁) U₁_bar) (Matrix.fromCols (U₁ * β₂) 0)
        (Matrix.fromCols (U₂ * β₁) 0) (Matrix.fromCols (U₂ * α₂) U₂_bar) := by
  rw [traceTrickTotalUnitary_def, subspaceIsolationMatrix_def, traceTrickEmbeddedUnitary_def,
    Matrix.fromBlocks_multiply]; simp [Matrix.fromCols_mul_fromBlocks]

/-- Exact `4 × 4` block form of `U_tildeᵀ * (Sᵀ * fromBlocks M₁₁ M₁₂ M₁₂ᵀ M₂₂ * S) * U_tilde`
when `M₁₁`, `M₂₂` are symmetric, `M₁₂ = U₁ * D_N * U₂ᵀ`, and `fromBlocks α₁ β₂ β₁ α₂` diagonalizes
the reduced `2r × 2r` matrix to `fromBlocks D₁ 0 0 D₂`. -/
theorem traceTrick_conj_blocks {n₁ n₂ r r₁ r₂ : ℕ}
    {U₁ : Matrix (Fin n₁) (Fin r) ℝ} {U₁_bar : Matrix (Fin n₁) (Fin r₁) ℝ}
    {U₂ : Matrix (Fin n₂) (Fin r) ℝ} {U₂_bar : Matrix (Fin n₂) (Fin r₂) ℝ} {d_N : Fin r → ℝ}
    (h₁ : (Matrix.fromCols U₁ U₁_bar)ᵀ * Matrix.fromCols U₁ U₁_bar = 1)
    (h₂ : (Matrix.fromCols U₂ U₂_bar)ᵀ * Matrix.fromCols U₂ U₂_bar = 1)
    {M₁₁ : Matrix (Fin n₁) (Fin n₁) ℝ} {M₁₂ : Matrix (Fin n₁) (Fin n₂) ℝ}
    {M₂₂ : Matrix (Fin n₂) (Fin n₂) ℝ} (hM₁₁ : M₁₁.IsSymm) (hM₂₂ : M₂₂.IsSymm)
    (hM₁₂ : M₁₂ = U₁ * Matrix.diagonal d_N * U₂ᵀ) {α₁ β₁ β₂ α₂ D₁ D₂ : Matrix (Fin r) (Fin r) ℝ}
    (hred : (Matrix.fromBlocks α₁ β₂ β₁ α₂)ᵀ *
        traceTrickReducedMatrix (U₁ᵀ * M₁₁ * U₁) (U₂ᵀ * M₂₂ * U₂) d_N *
        Matrix.fromBlocks α₁ β₂ β₁ α₂ = Matrix.fromBlocks D₁ 0 0 D₂) :
    let S := subspaceIsolationMatrix U₁ U₁_bar U₂ U₂_bar
    let U_tilde := traceTrickEmbeddedUnitary (r₁ := r₁) (r₂ := r₂) α₁ β₁ β₂ α₂
    let W := α₁ᵀ * U₁ᵀ * M₁₁ * U₁_bar; let X := β₁ᵀ * U₂ᵀ * M₂₂ * U₂_bar
    let Y := β₂ᵀ * U₁ᵀ * M₁₁ * U₁_bar; let Z := α₂ᵀ * U₂ᵀ * M₂₂ * U₂_bar
    U_tildeᵀ * (Sᵀ * Matrix.fromBlocks M₁₁ M₁₂ M₁₂ᵀ M₂₂ * S) * U_tilde =
      Matrix.fromBlocks
        (Matrix.fromBlocks D₁ W Wᵀ (U₁_barᵀ * M₁₁ * U₁_bar)) (Matrix.fromBlocks 0 X Yᵀ 0)
        (Matrix.fromBlocks 0 Y Xᵀ 0) (Matrix.fromBlocks D₂ Z Zᵀ (U₂_barᵀ * M₂₂ * U₂_bar)) := by
  intro S U_tilde W X Y Z
  have hS := (subspaceIsolation_conj_of_offDiag_svd h₁ h₂ M₁₁ M₂₂ hM₁₂).2
  dsimp [S] at hS ⊢; rw [hS]
  rw [traceTrickReducedMatrix_def, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_multiply] at hred
  obtain ⟨hr11, hr12, hr21, hr22⟩ := Matrix.fromBlocks_inj.mp hred
  dsimp [U_tilde, W, X, Y, Z]
  rw [traceTrickEmbeddedUnitary_def, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_multiply]
  refine Matrix.fromBlocks_inj.mpr ⟨?_, ?_, ?_, ?_⟩ <;>
    · simp only [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_add,
        Matrix.transpose_zero, Matrix.transpose_one, Matrix.zero_mul, Matrix.mul_zero,
        Matrix.one_mul, Matrix.mul_one, add_zero, zero_add]
      refine Matrix.fromBlocks_inj.mpr ⟨?_, ?_, ?_, ?_⟩ <;>
        first | exact hr11 | exact hr12 | exact hr21 | exact hr22 |
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hM₁₁.eq, hM₂₂.eq,
            Matrix.mul_assoc]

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

/-- Counterexample on a `4 × 4` Gram matrix `M = Aᵀ * A` (`n₁ = n₂ = 2`, `r = r₁ = r₂ = 1`)
showing that the `(1, 4)` and `(3, 4)` subblocks `X` and `Z` of
`U_tildeᵀ * (Sᵀ * M * S) * U_tilde` differ from `β₁ᵀ * U₂ᵀ * M₁₁ * U₂_bar` and
`α₂ᵀ * U₂ᵀ * M₁₁ * U₂_bar` (involving `M₂₂` rather than `M₁₁`). -/
theorem traceTrick_eq33_printed_XZ_counterexample :
    let U₁ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]
    let U₁_bar : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![0], ![1]]
    let U₂ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]
    let U₂_bar : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![0], ![1]]
    let L₁ : Matrix (Fin 4) (Fin 2) ℝ := Matrix.of ![![1, 1], ![0, 0], ![0, 0], ![0, 0]]
    let L₂ : Matrix (Fin 4) (Fin 2) ℝ := Matrix.of ![![0, 0], ![1, 2], ![0, 0], ![0, 0]]
    let A : Matrix (Fin 4) (Fin 2 ⊕ Fin 2) ℝ := Matrix.fromCols L₁ L₂; let M := Aᵀ * A
    let c : ℝ := 1 / Real.sqrt 2
    let α₁ : Matrix (Fin 1) (Fin 1) ℝ := c • 1; let β₁ : Matrix (Fin 1) (Fin 1) ℝ := c • 1
    let β₂ : Matrix (Fin 1) (Fin 1) ℝ := c • 1; let α₂ : Matrix (Fin 1) (Fin 1) ℝ := -(c • 1)
    let S := subspaceIsolationMatrix U₁ U₁_bar U₂ U₂_bar
    let U_tilde := traceTrickEmbeddedUnitary (r₁ := 1) (r₂ := 1) α₁ β₁ β₂ α₂
    let K := U_tildeᵀ * (Sᵀ * M * S) * U_tilde
    (Matrix.fromCols U₁ U₁_bar)ᵀ * Matrix.fromCols U₁ U₁_bar = 1 ∧
      (Matrix.fromCols U₂ U₂_bar)ᵀ * Matrix.fromCols U₂ U₂_bar = 1 ∧
      M.toBlocks₁₂ = U₁ * Matrix.diagonal ![(0 : ℝ)] * U₂ᵀ ∧
      Matrix.fromBlocks α₁ β₂ β₁ α₂ ∈ Matrix.orthogonalGroup (Fin 1 ⊕ Fin 1) ℝ ∧
      (Matrix.fromBlocks α₁ β₂ β₁ α₂)ᵀ *
          traceTrickReducedMatrix (U₁ᵀ * M.toBlocks₁₁ * U₁) (U₂ᵀ * M.toBlocks₂₂ * U₂) ![0] *
          Matrix.fromBlocks α₁ β₂ β₁ α₂ =
        Matrix.fromBlocks (Matrix.diagonal ![(1 : ℝ)]) 0 0 (Matrix.diagonal ![(1 : ℝ)]) ∧
      K.toBlocks₁₂.toBlocks₁₂ ≠ β₁ᵀ * U₂ᵀ * M.toBlocks₁₁ * U₂_bar ∧
      K.toBlocks₂₂.toBlocks₁₂ ≠ α₂ᵀ * U₂ᵀ * M.toBlocks₁₁ * U₂_bar := by
  intro U₁ U₁_bar U₂ U₂_bar L₁ L₂ A M c α₁ β₁ β₂ α₂ S U_tilde K
  obtain ⟨-, hc_ne, hQ_symm, hQ_sq, hQ_orth⟩ := invSqrt2_blockReflector_props
  have hU₁_orth : (Matrix.fromCols U₁ U₁_bar)ᵀ * Matrix.fromCols U₁ U₁_bar = 1 := by
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      simp [U₁, U₁_bar, Matrix.mul_apply, Fin.sum_univ_two]
  have hM_blocks : M = Matrix.fromBlocks (L₁ᵀ * L₁) (L₁ᵀ * L₂) (L₂ᵀ * L₁) (L₂ᵀ * L₂) := by
    dsimp [M, A]; rw [Matrix.transpose_fromCols, Matrix.fromRows_mul_fromCols]
  have hM11 : M.toBlocks₁₁ = Matrix.of ![![1, 1], ![1, 1]] := by
    rw [hM_blocks]; change L₁ᵀ * L₁ = _
    ext i j; fin_cases i <;> fin_cases j <;> simp [L₁, Matrix.mul_apply, Fin.sum_univ_four]
  have hM12 : M.toBlocks₁₂ = 0 := by
    rw [hM_blocks]; change L₁ᵀ * L₂ = 0
    ext i j; fin_cases i <;> fin_cases j <;> simp [L₁, L₂, Matrix.mul_apply, Fin.sum_univ_four]
  have hM21 : M.toBlocks₂₁ = M.toBlocks₁₂ᵀ := by
    rw [hM_blocks]; change L₂ᵀ * L₁ = (L₁ᵀ * L₂)ᵀ; simp [Matrix.transpose_mul]
  have hM22 : M.toBlocks₂₂ = Matrix.of ![![1, 2], ![2, 4]] := by
    rw [hM_blocks]; change L₂ᵀ * L₂ = _
    ext i j; fin_cases i <;> fin_cases j <;>
      (rw [Matrix.mul_apply, Fin.sum_univ_four]; simp only [L₂, Fin.zero_eta, Fin.mk_one,
        Fin.isValue, Matrix.transpose_apply, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]; norm_num)
  have hsvd : M.toBlocks₁₂ = U₁ * Matrix.diagonal ![(0 : ℝ)] * U₂ᵀ := by
    rw [hM12, show Matrix.diagonal ![(0 : ℝ)] = 0 by ext i j; fin_cases i; fin_cases j; rfl,
      Matrix.mul_zero, Matrix.zero_mul]
  have hred_1 :
      traceTrickReducedMatrix (U₁ᵀ * M.toBlocks₁₁ * U₁) (U₂ᵀ * M.toBlocks₂₂ * U₂) ![0] = 1 := by
    rw [traceTrickReducedMatrix_def, hM11, hM22, ← Matrix.fromBlocks_one]
    refine Matrix.fromBlocks_inj.mpr ⟨?_, ?_, ?_, ?_⟩ <;>
      (ext i j; fin_cases i; fin_cases j; simp [U₁, U₂, Matrix.mul_apply, Fin.sum_univ_two])
  have hred : (Matrix.fromBlocks α₁ β₂ β₁ α₂)ᵀ *
      traceTrickReducedMatrix (U₁ᵀ * M.toBlocks₁₁ * U₁) (U₂ᵀ * M.toBlocks₂₂ * U₂) ![0] *
      Matrix.fromBlocks α₁ β₂ β₁ α₂ =
      Matrix.fromBlocks (Matrix.diagonal ![(1 : ℝ)]) 0 0 (Matrix.diagonal ![(1 : ℝ)]) := by
    rw [hred_1, Matrix.mul_one, hQ_symm.eq, hQ_sq, ← Matrix.fromBlocks_one]
    refine Matrix.fromBlocks_inj.mpr ⟨?_, rfl, rfl, ?_⟩ <;>
      (ext i j; fin_cases i; fin_cases j; rfl)
  have hM11_symm : M.toBlocks₁₁.IsSymm := by
    rw [hM_blocks]; exact IsSymm.ext fun i j ↦ by simp [Matrix.mul_apply, mul_comm]
  have hM22_symm : M.toBlocks₂₂.IsSymm := by
    rw [hM_blocks]; exact IsSymm.ext fun i j ↦ by simp [Matrix.mul_apply, mul_comm]
  have hK_eq : K = U_tildeᵀ *
      (Sᵀ * Matrix.fromBlocks M.toBlocks₁₁ M.toBlocks₁₂ M.toBlocks₁₂ᵀ M.toBlocks₂₂ * S) *
      U_tilde := by
    dsimp [K]; rw [← hM21, Matrix.fromBlocks_toBlocks]
  have hK_blocks :=
    traceTrick_conj_blocks (r₁ := 1) (r₂ := 1) hU₁_orth hU₁_orth hM11_symm hM22_symm hsvd hred
  dsimp at hK_blocks
  change U_tildeᵀ * (Sᵀ * Matrix.fromBlocks M.toBlocks₁₁ M.toBlocks₁₂ M.toBlocks₁₂ᵀ M.toBlocks₂₂ *
    S) * U_tilde = _ at hK_blocks
  rw [← hK_eq] at hK_blocks
  refine ⟨hU₁_orth, hU₁_orth, hsvd, hQ_orth, hred, fun hXbad ↦ ?_, fun hZbad ↦ ?_⟩
  · have hX : K.toBlocks₁₂.toBlocks₁₂ = β₁ᵀ * U₂ᵀ * M.toBlocks₂₂ * U₂_bar := by
      rw [hK_blocks]; rfl
    rw [hX, hM11, hM22] at hXbad; have hentry := congrFun (congrFun hXbad 0) 0
    simp only [β₁, U₂, U₂_bar, Matrix.transpose_smul, Matrix.transpose_one, Matrix.mul_apply,
      Fin.sum_univ_one, Fin.sum_univ_two, Fin.isValue, Matrix.smul_apply, Matrix.one_apply_eq,
      Matrix.transpose_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      smul_eq_mul, mul_one, mul_zero, add_zero, zero_add] at hentry
    exact hc_ne (by linarith)
  · have hZ : K.toBlocks₂₂.toBlocks₁₂ = α₂ᵀ * U₂ᵀ * M.toBlocks₂₂ * U₂_bar := by
      rw [hK_blocks]; rfl
    rw [hZ, hM11, hM22] at hZbad; have hentry := congrFun (congrFun hZbad 0) 0
    simp only [α₂, U₂, U₂_bar, Matrix.transpose_neg, Matrix.transpose_smul, Matrix.transpose_one,
      Matrix.mul_apply, Fin.sum_univ_one, Fin.sum_univ_two, Fin.isValue, Matrix.neg_apply,
      Matrix.smul_apply, Matrix.one_apply_eq, Matrix.transpose_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, mul_one, mul_zero, add_zero,
      zero_add] at hentry
    exact hc_ne (by linarith)

/-- Ordered spectral diagonalization of `traceTrickReducedMatrix M₁₁_tilde M₂₂_tilde d_N` into
`fromBlocks (diagonal d₁) 0 0 (diagonal d₂)` with `Antitone d₁`, `Antitone d₂`, and
`∀ i j, d₂ j ≤ d₁ i`. -/
theorem exists_traceTrickReduced_eigendecomp {r : ℕ}
    {M₁₁_tilde M₂₂_tilde : Matrix (Fin r) (Fin r) ℝ}
    (h₁ : M₁₁_tilde.IsSymm) (h₂ : M₂₂_tilde.IsSymm) (d_N : Fin r → ℝ) :
    ∃ (α₁ β₁ β₂ α₂ : Matrix (Fin r) (Fin r) ℝ) (d₁ d₂ : Fin r → ℝ),
      Matrix.fromBlocks α₁ β₂ β₁ α₂ ∈ Matrix.orthogonalGroup (Fin r ⊕ Fin r) ℝ ∧
        (Matrix.fromBlocks α₁ β₂ β₁ α₂)ᵀ *
            traceTrickReducedMatrix M₁₁_tilde M₂₂_tilde d_N *
            Matrix.fromBlocks α₁ β₂ β₁ α₂ =
          Matrix.fromBlocks (Matrix.diagonal d₁) 0 0 (Matrix.diagonal d₂) ∧
        Antitone d₁ ∧ Antitone d₂ ∧ ∀ i j : Fin r, d₂ j ≤ d₁ i := by
  let M_red := traceTrickReducedMatrix M₁₁_tilde M₂₂_tilde d_N
  have hH : M_red.IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
    exact isSymm_traceTrickReducedMatrix h₁ h₂ d_N
  let σ₀ : Fin (r + r) ≃ Fin (Fintype.card (Fin r ⊕ Fin r)) := finCongr (by simp)
  let τ : Fin r ⊕ Fin r ≃ Fin (Fintype.card (Fin r ⊕ Fin r)) := finSumFinEquiv.trans σ₀
  let π : Fin r ⊕ Fin r ≃ Fin r ⊕ Fin r :=
    τ.trans (Fintype.equivOfCardEq (Fintype.card_fin _))
  let Q₀ : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℝ := hH.eigenvectorUnitary
  let Q : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℝ := Q₀.submatrix id π
  have hQ₀_orth : Q₀ ∈ Matrix.orthogonalGroup (Fin r ⊕ Fin r) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]
    simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.2
  have hQ_orth : Q ∈ Matrix.orthogonalGroup (Fin r ⊕ Fin r) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]
    have hmul : Q * Qᵀ = (Q₀ * Q₀ᵀ).submatrix id id := by
      simpa only [Q, Matrix.transpose_submatrix] using Matrix.submatrix_mul_equiv Q₀ Q₀ᵀ id π id
    rw [hmul, (Matrix.mem_orthogonalGroup_iff (Fin r ⊕ Fin r) ℝ).mp hQ₀_orth]; rfl
  have hdiag₀ : Q₀ᵀ * M_red * Q₀ = Matrix.diagonal hH.eigenvalues := by
    simpa only [Q₀, Unitary.conjStarAlgAut_star_apply, Unitary.coe_star, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, Function.id_comp] using
      hH.conjStarAlgAut_star_eigenvectorUnitary
  have hdiag : Qᵀ * M_red * Q = Matrix.diagonal (hH.eigenvalues₀ ∘ τ) := by
    have h1 : Qᵀ * M_red = (Q₀ᵀ * M_red).submatrix π id := by
      simpa only [Q, Matrix.transpose_submatrix, Equiv.coe_refl, Matrix.submatrix_id_id] using
        Matrix.submatrix_mul_equiv Q₀ᵀ M_red π (Equiv.refl _) id
    have h2 : (Q₀ᵀ * M_red).submatrix π id * Q = (Q₀ᵀ * M_red * Q₀).submatrix π π := by
      simpa only [Q, Equiv.coe_refl] using
        Matrix.submatrix_mul_equiv (Q₀ᵀ * M_red) Q₀ π (Equiv.refl _) π
    rw [(congrArg (· * Q) h1).trans h2, hdiag₀, Matrix.submatrix_diagonal_equiv]
    congr 1; funext x; simp [π, IsHermitian.eigenvalues]
  let d₁ : Fin r → ℝ := fun i ↦ hH.eigenvalues₀ (τ (Sum.inl i))
  let d₂ : Fin r → ℝ := fun j ↦ hH.eigenvalues₀ (τ (Sum.inr j))
  have hd_fb : Matrix.diagonal (hH.eigenvalues₀ ∘ τ) =
      Matrix.fromBlocks (Matrix.diagonal d₁) 0 0 (Matrix.diagonal d₂) := by
    ext (i | i) (j | j) <;> simp [d₁, d₂, Matrix.diagonal_apply]
  have hQ_fb := (Matrix.fromBlocks_toBlocks Q).symm
  refine ⟨Q.toBlocks₁₁, Q.toBlocks₂₁, Q.toBlocks₁₂, Q.toBlocks₂₂, d₁, d₂,
    by rwa [← hQ_fb], by rwa [← hQ_fb, ← hd_fb],
    fun a b hab ↦ hH.eigenvalues₀_antitone (show (a : ℕ) ≤ b from hab),
    fun a b hab ↦ hH.eigenvalues₀_antitone (show r + (a : ℕ) ≤ r + b by omega),
    fun i j ↦ hH.eigenvalues₀_antitone (show (i : ℕ) ≤ r + j by omega)⟩

/-- Positive semidefiniteness of `fromBlocks M₁₁ M₁₂ M₁₂ᵀ M₂₂` transfers to nonnegativity of the
eigenvalues `d₁` and `d₂` of the reduced `2r × 2r` matrix. -/
theorem traceTrick_posSemidef_diagonal {n₁ n₂ r r₁ r₂ : ℕ}
    {U₁ : Matrix (Fin n₁) (Fin r) ℝ} {U₁_bar : Matrix (Fin n₁) (Fin r₁) ℝ}
    {U₂ : Matrix (Fin n₂) (Fin r) ℝ} {U₂_bar : Matrix (Fin n₂) (Fin r₂) ℝ} {d_N : Fin r → ℝ}
    (h₁ : (Matrix.fromCols U₁ U₁_bar)ᵀ * Matrix.fromCols U₁ U₁_bar = 1)
    (h₂ : (Matrix.fromCols U₂ U₂_bar)ᵀ * Matrix.fromCols U₂ U₂_bar = 1)
    {M₁₁ : Matrix (Fin n₁) (Fin n₁) ℝ} {M₁₂ : Matrix (Fin n₁) (Fin n₂) ℝ}
    {M₂₂ : Matrix (Fin n₂) (Fin n₂) ℝ}
    (hpsd : (Matrix.fromBlocks M₁₁ M₁₂ M₁₂ᵀ M₂₂).PosSemidef)
    (hM₁₂ : M₁₂ = U₁ * Matrix.diagonal d_N * U₂ᵀ)
    {α₁ β₁ β₂ α₂ : Matrix (Fin r) (Fin r) ℝ} {d₁ d₂ : Fin r → ℝ}
    (hred : (Matrix.fromBlocks α₁ β₂ β₁ α₂)ᵀ *
        traceTrickReducedMatrix (U₁ᵀ * M₁₁ * U₁) (U₂ᵀ * M₂₂ * U₂) d_N *
        Matrix.fromBlocks α₁ β₂ β₁ α₂ =
      Matrix.fromBlocks (Matrix.diagonal d₁) 0 0 (Matrix.diagonal d₂)) :
    (∀ i, 0 ≤ d₁ i) ∧ ∀ j, 0 ≤ d₂ j := by
  let S := subspaceIsolationMatrix U₁ U₁_bar U₂ U₂_bar
  have hS_psd : (Sᵀ * Matrix.fromBlocks M₁₁ M₁₂ M₁₂ᵀ M₂₂ * S).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hpsd.conjTranspose_mul_mul_same S
  dsimp [S] at hS_psd
  rw [(subspaceIsolation_conj_of_offDiag_svd h₁ h₂ M₁₁ M₂₂ hM₁₂).2] at hS_psd
  have hemb_psd := hS_psd.submatrix (Sum.map Sum.inl Sum.inl : Fin r ⊕ Fin r → _)
  have hemb_eq : (Matrix.fromBlocks
        (Matrix.fromBlocks (U₁ᵀ * M₁₁ * U₁) (U₁ᵀ * M₁₁ * U₁_bar)
          (U₁_barᵀ * M₁₁ * U₁) (U₁_barᵀ * M₁₁ * U₁_bar))
        (Matrix.fromBlocks (Matrix.diagonal d_N) 0 0 0)
        (Matrix.fromBlocks (Matrix.diagonal d_N) 0 0 0)
        (Matrix.fromBlocks (U₂ᵀ * M₂₂ * U₂) (U₂ᵀ * M₂₂ * U₂_bar)
          (U₂_barᵀ * M₂₂ * U₂) (U₂_barᵀ * M₂₂ * U₂_bar))).submatrix
        (Sum.map Sum.inl Sum.inl) (Sum.map Sum.inl Sum.inl) =
      traceTrickReducedMatrix (U₁ᵀ * M₁₁ * U₁) (U₂ᵀ * M₂₂ * U₂) d_N := by
    ext (i | i) (j | j) <;> rfl
  rw [hemb_eq] at hemb_psd
  have hdiag_psd :
      (Matrix.fromBlocks (Matrix.diagonal d₁) 0 0 (Matrix.diagonal d₂)).PosSemidef := by
    rw [← hred]
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      hemb_psd.conjTranspose_mul_mul_same (Matrix.fromBlocks α₁ β₂ β₁ α₂)
  exact ⟨fun i ↦ by simpa using hdiag_psd.diag_nonneg (i := Sum.inl i),
    fun j ↦ by simpa using hdiag_psd.diag_nonneg (i := Sum.inr j)⟩

private lemma trace_mul_diagonal_mul_transpose {r : ℕ}
    (P : Matrix (Fin r) (Fin r) ℝ) (v : Fin r → ℝ) :
    (P * Matrix.diagonal v * Pᵀ).trace = ∑ i : Fin r, v i * ∑ k : Fin r, P k i ^ 2 := by
  have hdiag : ∀ k : Fin r,
      (P * Matrix.diagonal v * Pᵀ) k k = ∑ i : Fin r, P k i ^ 2 * v i := fun k ↦ by
    rw [Matrix.mul_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Matrix.mul_diagonal, Matrix.transpose_apply]; ring
  rw [Matrix.trace]; simp only [Matrix.diag_apply, hdiag]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

private lemma reduced_trace_deficit_eq {r : ℕ}
    {M₁₁_tilde M₂₂_tilde : Matrix (Fin r) (Fin r) ℝ} (d_N : Fin r → ℝ)
    {α₁ β₁ β₂ α₂ : Matrix (Fin r) (Fin r) ℝ} {d₁ d₂ : Fin r → ℝ}
    (hQ : Matrix.fromBlocks α₁ β₂ β₁ α₂ ∈ Matrix.orthogonalGroup (Fin r ⊕ Fin r) ℝ)
    (hred : (Matrix.fromBlocks α₁ β₂ β₁ α₂)ᵀ *
        traceTrickReducedMatrix M₁₁_tilde M₂₂_tilde d_N * Matrix.fromBlocks α₁ β₂ β₁ α₂ =
      Matrix.fromBlocks (Matrix.diagonal d₁) 0 0 (Matrix.diagonal d₂)) (μ : ℝ) :
    traceTrickReducedMatrix M₁₁_tilde M₂₂_tilde d_N = Matrix.fromBlocks α₁ β₂ β₁ α₂ *
          Matrix.fromBlocks (Matrix.diagonal d₁) 0 0 (Matrix.diagonal d₂) *
          (Matrix.fromBlocks α₁ β₂ β₁ α₂)ᵀ ∧
      (∑ i : Fin r, d₁ i) - M₁₁_tilde.trace =
        ∑ i : Fin r, (d₁ i - μ) * ∑ k : Fin r, β₁ k i ^ 2 +
          ∑ j : Fin r, (μ - d₂ j) * ∑ k : Fin r, β₂ k j ^ 2 := by
  let Q := Matrix.fromBlocks α₁ β₂ β₁ α₂
  have hQQt : Q * Qᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin r ⊕ Fin r) ℝ).mp hQ
  have hQtQ : Qᵀ * Q = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin r ⊕ Fin r) ℝ).mp hQ
  have hM_eq : traceTrickReducedMatrix M₁₁_tilde M₂₂_tilde d_N =
      Q * Matrix.fromBlocks (Matrix.diagonal d₁) 0 0 (Matrix.diagonal d₂) * Qᵀ := by
    calc traceTrickReducedMatrix M₁₁_tilde M₂₂_tilde d_N
        = (Q * Qᵀ) * traceTrickReducedMatrix M₁₁_tilde M₂₂_tilde d_N * (Q * Qᵀ) := by
          rw [hQQt, Matrix.one_mul, Matrix.mul_one]
      _ = Q * (Qᵀ * traceTrickReducedMatrix M₁₁_tilde M₂₂_tilde d_N * Q) * Qᵀ := by
          simp only [Matrix.mul_assoc]
      _ = Q * Matrix.fromBlocks (Matrix.diagonal d₁) 0 0 (Matrix.diagonal d₂) * Qᵀ := by rw [hred]
  have hM11_eq : M₁₁_tilde = α₁ * Matrix.diagonal d₁ * α₁ᵀ + β₂ * Matrix.diagonal d₂ * β₂ᵀ := by
    have hblk := congrArg Matrix.toBlocks₁₁ hM_eq
    change M₁₁_tilde = _ at hblk; rw [hblk]; dsimp [Q]
    rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp [Matrix.mul_assoc]
  have hrow_orth : α₁ * α₁ᵀ + β₂ * β₂ᵀ = 1 := by
    have h11 := congrArg Matrix.toBlocks₁₁ hQQt; dsimp [Q] at h11
    rwa [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one] at h11
  have hcol_orth : α₁ᵀ * α₁ + β₁ᵀ * β₁ = 1 := by
    have h11 := congrArg Matrix.toBlocks₁₁ hQtQ; dsimp [Q] at h11
    rwa [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one] at h11
  have hcol_sum : ∀ i : Fin r, ∑ k : Fin r, α₁ k i ^ 2 + ∑ k : Fin r, β₁ k i ^ 2 = 1 := fun i ↦ by
    simpa only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, ← sq,
      Matrix.one_apply_eq] using congrFun (congrFun hcol_orth i) i
  have hsum_weights :
      (∑ i : Fin r, ∑ k : Fin r, α₁ k i ^ 2) + (∑ j : Fin r, ∑ k : Fin r, β₂ k j ^ 2) = r := by
    have htr := congrArg Matrix.trace hrow_orth
    rw [Matrix.trace_add, Matrix.trace_one, Fintype.card_fin] at htr
    have h1 : (α₁ * α₁ᵀ).trace = ∑ i : Fin r, ∑ k : Fin r, α₁ k i ^ 2 := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, ← sq]
      exact Finset.sum_comm
    have h2 : (β₂ * β₂ᵀ).trace = ∑ j : Fin r, ∑ k : Fin r, β₂ k j ^ 2 := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, ← sq]
      exact Finset.sum_comm
    linarith
  have hsplit1 : ∑ i : Fin r, d₁ i * ∑ k : Fin r, α₁ k i ^ 2 =
      ∑ i : Fin r, (d₁ i - μ) - ∑ i : Fin r, (d₁ i - μ) * ∑ k : Fin r, β₁ k i ^ 2 +
        μ * ∑ i : Fin r, ∑ k : Fin r, α₁ k i ^ 2 := by
    have hsub : ∑ i : Fin r, (d₁ i - μ) * ∑ k : Fin r, α₁ k i ^ 2 =
        ∑ i : Fin r, (d₁ i - μ) - ∑ i : Fin r, (d₁ i - μ) * ∑ k : Fin r, β₁ k i ^ 2 := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by linear_combination (d₁ i - μ) * hcol_sum i
    rw [← hsub, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hsplit2 : ∑ j : Fin r, d₂ j * ∑ k : Fin r, β₂ k j ^ 2 =
      μ * ∑ j : Fin r, ∑ k : Fin r, β₂ k j ^ 2 -
        ∑ j : Fin r, (μ - d₂ j) * ∑ k : Fin r, β₂ k j ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hsplit_top : ∑ i : Fin r, (d₁ i - μ) + μ * r = ∑ i : Fin r, d₁ i := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    ring
  refine ⟨hM_eq, ?_⟩
  rw [hM11_eq, Matrix.trace_add, trace_mul_diagonal_mul_transpose,
    trace_mul_diagonal_mul_transpose, hsplit1, hsplit2]
  linarith [hsplit_top, congrArg (μ * ·) hsum_weights]

private lemma sum_top_eigenvalues_ge_trace {r : ℕ}
    {M₁₁_tilde M₂₂_tilde : Matrix (Fin r) (Fin r) ℝ} (d_N : Fin r → ℝ)
    {α₁ β₁ β₂ α₂ : Matrix (Fin r) (Fin r) ℝ} {d₁ d₂ : Fin r → ℝ}
    (hQ : Matrix.fromBlocks α₁ β₂ β₁ α₂ ∈ Matrix.orthogonalGroup (Fin r ⊕ Fin r) ℝ)
    (hred : (Matrix.fromBlocks α₁ β₂ β₁ α₂)ᵀ *
        traceTrickReducedMatrix M₁₁_tilde M₂₂_tilde d_N * Matrix.fromBlocks α₁ β₂ β₁ α₂ =
      Matrix.fromBlocks (Matrix.diagonal d₁) 0 0 (Matrix.diagonal d₂))
    (hsep : ∀ i j : Fin r, d₂ j ≤ d₁ i) : M₁₁_tilde.trace ≤ ∑ i : Fin r, d₁ i := by
  by_cases hr0 : r = 0
  · subst hr0; simp [Matrix.trace]
  · obtain ⟨i₀, _, hi₀⟩ :=
      Finset.exists_min_image Finset.univ d₁ ⟨⟨0, Nat.pos_of_ne_zero hr0⟩, Finset.mem_univ _⟩
    have hdef := (reduced_trace_deficit_eq d_N hQ hred (d₁ i₀)).2
    have hnn1 : 0 ≤ ∑ i : Fin r, (d₁ i - d₁ i₀) * ∑ k : Fin r, β₁ k i ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (sub_nonneg.mpr (hi₀ i (Finset.mem_univ i)))
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hnn2 : 0 ≤ ∑ j : Fin r, (d₁ i₀ - d₂ j) * ∑ k : Fin r, β₂ k j ^ 2 :=
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (sub_nonneg.mpr (hsep i₀ j))
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    linarith

private lemma swap_reduced_eigendecomp {r : ℕ}
    {M₁₁_tilde M₂₂_tilde : Matrix (Fin r) (Fin r) ℝ} {d_N : Fin r → ℝ}
    {α₁ β₁ β₂ α₂ : Matrix (Fin r) (Fin r) ℝ} {d₁ d₂ : Fin r → ℝ}
    (hQ : Matrix.fromBlocks α₁ β₂ β₁ α₂ ∈ Matrix.orthogonalGroup (Fin r ⊕ Fin r) ℝ)
    (hred : (Matrix.fromBlocks α₁ β₂ β₁ α₂)ᵀ *
        traceTrickReducedMatrix M₁₁_tilde M₂₂_tilde d_N * Matrix.fromBlocks α₁ β₂ β₁ α₂ =
      Matrix.fromBlocks (Matrix.diagonal d₁) 0 0 (Matrix.diagonal d₂)) :
    Matrix.fromBlocks β₁ α₂ α₁ β₂ ∈ Matrix.orthogonalGroup (Fin r ⊕ Fin r) ℝ ∧
      (Matrix.fromBlocks β₁ α₂ α₁ β₂)ᵀ *
          traceTrickReducedMatrix M₂₂_tilde M₁₁_tilde d_N * Matrix.fromBlocks β₁ α₂ α₁ β₂ =
        Matrix.fromBlocks (Matrix.diagonal d₁) 0 0 (Matrix.diagonal d₂) := by
  let J : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℝ := Matrix.fromBlocks 0 1 1 0
  have hJ_symm : J.IsSymm :=
    IsSymm.fromBlocks Matrix.isSymm_zero Matrix.transpose_one Matrix.isSymm_zero
  have hJ_orth : J ∈ Matrix.orthogonalGroup (Fin r ⊕ Fin r) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff, hJ_symm.eq]
    dsimp [J]; rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]; simp
  have hmul : J * Matrix.fromBlocks α₁ β₂ β₁ α₂ = Matrix.fromBlocks β₁ α₂ α₁ β₂ := by
    dsimp [J]; rw [Matrix.fromBlocks_multiply]; simp
  have hswap : Jᵀ * traceTrickReducedMatrix M₂₂_tilde M₁₁_tilde d_N * J =
      traceTrickReducedMatrix M₁₁_tilde M₂₂_tilde d_N := by
    rw [hJ_symm.eq]; dsimp [J]
    rw [traceTrickReducedMatrix_def, traceTrickReducedMatrix_def, Matrix.fromBlocks_multiply,
      Matrix.fromBlocks_multiply]; simp
  refine ⟨by rw [← hmul]; exact Submonoid.mul_mem _ hJ_orth hQ, ?_⟩
  rw [← hmul, Matrix.transpose_mul]
  calc (Matrix.fromBlocks α₁ β₂ β₁ α₂)ᵀ * Jᵀ *
        traceTrickReducedMatrix M₂₂_tilde M₁₁_tilde d_N * (J * Matrix.fromBlocks α₁ β₂ β₁ α₂)
      = (Matrix.fromBlocks α₁ β₂ β₁ α₂)ᵀ *
          (Jᵀ * traceTrickReducedMatrix M₂₂_tilde M₁₁_tilde d_N * J) *
          Matrix.fromBlocks α₁ β₂ β₁ α₂ := by simp only [Matrix.mul_assoc]
    _ = Matrix.fromBlocks (Matrix.diagonal d₁) 0 0 (Matrix.diagonal d₂) := by rw [hswap, hred]

/-- Non-strict trace bound on the reduced `2r × 2r` matrix: the sum of the `r` largest eigenvalues
`∑ i, d₁ i` is at least `max M₁₁_tilde.trace M₂₂_tilde.trace`. -/
theorem traceTrick_reduced_trace_ge {r : ℕ}
    (M₁₁_tilde M₂₂_tilde : Matrix (Fin r) (Fin r) ℝ) (d_N : Fin r → ℝ)
    {α₁ β₁ β₂ α₂ : Matrix (Fin r) (Fin r) ℝ} {d₁ d₂ : Fin r → ℝ}
    (hQ : Matrix.fromBlocks α₁ β₂ β₁ α₂ ∈ Matrix.orthogonalGroup (Fin r ⊕ Fin r) ℝ)
    (hred : (Matrix.fromBlocks α₁ β₂ β₁ α₂)ᵀ *
        traceTrickReducedMatrix M₁₁_tilde M₂₂_tilde d_N * Matrix.fromBlocks α₁ β₂ β₁ α₂ =
      Matrix.fromBlocks (Matrix.diagonal d₁) 0 0 (Matrix.diagonal d₂))
    (hsep : ∀ i j : Fin r, d₂ j ≤ d₁ i) :
    max M₁₁_tilde.trace M₂₂_tilde.trace ≤ ∑ i : Fin r, d₁ i := by
  obtain ⟨hJQ, hred2⟩ := swap_reduced_eigendecomp hQ hred
  exact max_le (sum_top_eigenvalues_ge_trace d_N hQ hred hsep)
    (sum_top_eigenvalues_ge_trace d_N hJQ hred2 hsep)

private lemma sum_top_eigenvalues_ne_trace_of_offDiag_ne_zero {r : ℕ}
    {M₁₁_tilde M₂₂_tilde : Matrix (Fin r) (Fin r) ℝ} {d_N : Fin r → ℝ}
    (hd_ne : Matrix.diagonal d_N ≠ 0)
    {α₁ β₁ β₂ α₂ : Matrix (Fin r) (Fin r) ℝ} {d₁ d₂ : Fin r → ℝ}
    (hQ : Matrix.fromBlocks α₁ β₂ β₁ α₂ ∈ Matrix.orthogonalGroup (Fin r ⊕ Fin r) ℝ)
    (hred : (Matrix.fromBlocks α₁ β₂ β₁ α₂)ᵀ *
        traceTrickReducedMatrix M₁₁_tilde M₂₂_tilde d_N * Matrix.fromBlocks α₁ β₂ β₁ α₂ =
      Matrix.fromBlocks (Matrix.diagonal d₁) 0 0 (Matrix.diagonal d₂))
    (hsep : ∀ i j : Fin r, d₂ j ≤ d₁ i) : ∑ i : Fin r, d₁ i ≠ M₁₁_tilde.trace := by
  intro heq
  have hr_ne : r ≠ 0 := by rintro rfl; apply hd_ne; ext i j; exact Fin.elim0 i
  obtain ⟨i₀, _, hi₀⟩ :=
    Finset.exists_min_image Finset.univ d₁ ⟨⟨0, Nat.pos_of_ne_zero hr_ne⟩, Finset.mem_univ _⟩
  let μ := d₁ i₀
  obtain ⟨hM_eq, hdef⟩ := reduced_trace_deficit_eq d_N hQ hred μ
  have hnn1 : ∀ i ∈ (Finset.univ : Finset (Fin r)),
      0 ≤ (d₁ i - μ) * ∑ k : Fin r, β₁ k i ^ 2 :=
    fun i _ ↦ mul_nonneg (sub_nonneg.mpr (hi₀ i (Finset.mem_univ i)))
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hnn2 : ∀ j ∈ (Finset.univ : Finset (Fin r)),
      0 ≤ (μ - d₂ j) * ∑ k : Fin r, β₂ k j ^ 2 :=
    fun j _ ↦ mul_nonneg (sub_nonneg.mpr (hsep i₀ j))
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hsum1_nn := Finset.sum_nonneg hnn1; have hsum2_nn := Finset.sum_nonneg hnn2
  have hterm1_zero : ∀ i : Fin r, (d₁ i - μ) * ∑ k : Fin r, β₁ k i ^ 2 = 0 := fun i ↦
    (Finset.sum_eq_zero_iff_of_nonneg hnn1).mp (by linarith) i (Finset.mem_univ i)
  have hterm2_zero : ∀ j : Fin r, (μ - d₂ j) * ∑ k : Fin r, β₂ k j ^ 2 = 0 := fun j ↦
    (Finset.sum_eq_zero_iff_of_nonneg hnn2).mp (by linarith) j (Finset.mem_univ j)
  have hβ₁_eq : ∀ k i : Fin r, β₁ k i * d₁ i = μ * β₁ k i := fun k i ↦ by
    rcases mul_eq_zero.mp (hterm1_zero i) with hd | hsum0
    · rw [sub_eq_zero.mp hd]; ring
    · rw [sq_eq_zero_iff.mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun m _ ↦ sq_nonneg (β₁ m i)).mp
          hsum0 k (Finset.mem_univ k))]; ring
  have hβ₂_eq : ∀ k j : Fin r, β₂ k j * d₂ j = μ * β₂ k j := fun k j ↦ by
    rcases mul_eq_zero.mp (hterm2_zero j) with hd | hsum0
    · rw [← sub_eq_zero.mp hd]; ring
    · rw [sq_eq_zero_iff.mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun m _ ↦ sq_nonneg (β₂ m j)).mp
          hsum0 k (Finset.mem_univ k))]; ring
  have hQQt := (Matrix.mem_orthogonalGroup_iff (Fin r ⊕ Fin r) ℝ).mp hQ
  have hQQt_12 : α₁ * β₁ᵀ + β₂ * α₂ᵀ = 0 := by
    have h12 := congrArg Matrix.toBlocks₁₂ hQQt
    rwa [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one] at h12
  have hM12_eq :
      Matrix.diagonal d_N = α₁ * Matrix.diagonal d₁ * β₁ᵀ + β₂ * Matrix.diagonal d₂ * α₂ᵀ := by
    have hblk := congrArg Matrix.toBlocks₁₂ hM_eq; change Matrix.diagonal d_N = _ at hblk
    rw [hblk, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp [Matrix.mul_assoc]
  have hd₁_β₁ : Matrix.diagonal d₁ * β₁ᵀ = μ • β₁ᵀ := by
    ext i k; rw [Matrix.diagonal_mul, Matrix.transpose_apply, Matrix.smul_apply,
      Matrix.transpose_apply, smul_eq_mul, mul_comm, hβ₁_eq k i]
  have hβ₂_d₂ : β₂ * Matrix.diagonal d₂ = μ • β₂ := by
    ext k j; rw [Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul, hβ₂_eq k j]
  apply hd_ne
  rw [hM12_eq, Matrix.mul_assoc α₁, hd₁_β₁, hβ₂_d₂, Matrix.mul_smul, Matrix.smul_mul,
    ← smul_add, hQQt_12, smul_zero]

/-- Strict trace increase on the reduced `2r × 2r` matrix whenever `diagonal d_N ≠ 0`:
`max M₁₁_tilde.trace M₂₂_tilde.trace < ∑ i, d₁ i`. -/
theorem traceTrick_reduced_trace_gt_of_offDiag_ne_zero {r : ℕ}
    (M₁₁_tilde M₂₂_tilde : Matrix (Fin r) (Fin r) ℝ) {d_N : Fin r → ℝ}
    (hd_ne : Matrix.diagonal d_N ≠ 0)
    {α₁ β₁ β₂ α₂ : Matrix (Fin r) (Fin r) ℝ} {d₁ d₂ : Fin r → ℝ}
    (hQ : Matrix.fromBlocks α₁ β₂ β₁ α₂ ∈ Matrix.orthogonalGroup (Fin r ⊕ Fin r) ℝ)
    (hred : (Matrix.fromBlocks α₁ β₂ β₁ α₂)ᵀ *
        traceTrickReducedMatrix M₁₁_tilde M₂₂_tilde d_N * Matrix.fromBlocks α₁ β₂ β₁ α₂ =
      Matrix.fromBlocks (Matrix.diagonal d₁) 0 0 (Matrix.diagonal d₂))
    (hsep : ∀ i j : Fin r, d₂ j ≤ d₁ i) :
    max M₁₁_tilde.trace M₂₂_tilde.trace < ∑ i : Fin r, d₁ i := by
  have hge := traceTrick_reduced_trace_ge M₁₁_tilde M₂₂_tilde d_N hQ hred hsep
  obtain ⟨hJQ, hred2⟩ := swap_reduced_eigendecomp hQ hred
  exact max_lt
    (lt_of_le_of_ne (le_of_max_le_left hge)
      (sum_top_eigenvalues_ne_trace_of_offDiag_ne_zero hd_ne hQ hred hsep).symm)
    (lt_of_le_of_ne (le_of_max_le_right hge)
      (sum_top_eigenvalues_ne_trace_of_offDiag_ne_zero hd_ne hJQ hred2 hsep).symm)

/-- **Strict Block-11 Trace Increase Theorem**: for any symmetric `2 × 2` block matrix
`fromBlocks M₁₁ M₁₂ M₁₂ᵀ M₂₂` with `M₁₂ ≠ 0`, applying `U_total = S * U_tilde` strictly increases
the trace of the `(1, 1)` block:
`M₁₁.trace < ((U_totalᵀ * fromBlocks M₁₁ M₁₂ M₁₂ᵀ M₂₂ * U_total).toBlocks₁₁).trace`. -/
theorem traceTrick_block11_trace_gt_of_offDiag_ne_zero {n₁ n₂ : ℕ}
    {M₁₁ : Matrix (Fin n₁) (Fin n₁) ℝ} {M₁₂ : Matrix (Fin n₁) (Fin n₂) ℝ}
    {M₂₂ : Matrix (Fin n₂) (Fin n₂) ℝ}
    (hM₁₁ : M₁₁.IsSymm) (hM₂₂ : M₂₂.IsSymm) (hM₁₂_ne : M₁₂ ≠ 0) :
    let r := min n₁ n₂; let r₁ := n₁ - r; let r₂ := n₂ - r
    ∃ (U₁ : Matrix (Fin n₁) (Fin r) ℝ) (U₁_bar : Matrix (Fin n₁) (Fin r₁) ℝ)
      (U₂ : Matrix (Fin n₂) (Fin r) ℝ) (U₂_bar : Matrix (Fin n₂) (Fin r₂) ℝ)
      (α₁ β₁ β₂ α₂ : Matrix (Fin r) (Fin r) ℝ),
      let U_total := traceTrickTotalUnitary U₁ U₁_bar U₂ U₂_bar α₁ β₁ β₂ α₂
      U_totalᵀ * U_total = 1 ∧ U_total * U_totalᵀ = 1 ∧
        M₁₁.trace <
          ((U_totalᵀ * Matrix.fromBlocks M₁₁ M₁₂ M₁₂ᵀ M₂₂ * U_total).toBlocks₁₁).trace := by
  intro r r₁ r₂
  obtain ⟨U₁, U₁_bar, U₂, U₂_bar, d_N, hr₁, hr₂, h₁, h₂, -, -, hsvd⟩ :=
    exists_subspaceIsolation_offDiag_svd M₁₂
  have hM₁₁_t : (U₁ᵀ * M₁₁ * U₁).IsSymm := by
    rw [IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hM₁₁.eq,
      Matrix.mul_assoc]
  have hM₂₂_t : (U₂ᵀ * M₂₂ * U₂).IsSymm := by
    rw [IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hM₂₂.eq,
      Matrix.mul_assoc]
  obtain ⟨α₁, β₁, β₂, α₂, d₁, d₂, hQ, hred, -, -, hsep⟩ :=
    exists_traceTrickReduced_eigendecomp hM₁₁_t hM₂₂_t d_N
  have hd_ne : Matrix.diagonal d_N ≠ 0 := fun hd0 ↦
    hM₁₂_ne (by rw [hsvd, hd0, Matrix.mul_zero, Matrix.zero_mul])
  have hgt_red := traceTrick_reduced_trace_gt_of_offDiag_ne_zero
    (U₁ᵀ * M₁₁ * U₁) (U₂ᵀ * M₂₂ * U₂) hd_ne hQ hred hsep
  let S := subspaceIsolationMatrix U₁ U₁_bar U₂ U₂_bar
  let U_tilde := traceTrickEmbeddedUnitary (r₁ := r₁) (r₂ := r₂) α₁ β₁ β₂ α₂
  let U_total := traceTrickTotalUnitary U₁ U₁_bar U₂ U₂_bar α₁ β₁ β₂ α₂
  have hUt_orth := traceTrickEmbeddedUnitary_mem_orthogonalGroup (r₁ := r₁) (r₂ := r₂) hQ
  have htot_left : U_totalᵀ * U_total = 1 := by
    dsimp [U_total]; rw [traceTrickTotalUnitary_def, Matrix.transpose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc Sᵀ S, subspaceIsolationMatrix_transpose_mul_self h₁ h₂, Matrix.one_mul,
      (Matrix.mem_orthogonalGroup_iff' _ ℝ).mp hUt_orth]
  have htot_right : U_total * U_totalᵀ = 1 := by
    dsimp [U_total]; rw [traceTrickTotalUnitary_def, Matrix.transpose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc U_tilde U_tildeᵀ, (Matrix.mem_orthogonalGroup_iff _ ℝ).mp hUt_orth,
      Matrix.one_mul, subspaceIsolationMatrix_mul_transpose_self hr₁ hr₂ h₁ h₂]
  refine ⟨U₁, U₁_bar, U₂, U₂_bar, α₁, β₁, β₂, α₂, htot_left, htot_right, ?_⟩
  have hconj_eq : U_totalᵀ * Matrix.fromBlocks M₁₁ M₁₂ M₁₂ᵀ M₂₂ * U_total =
      U_tildeᵀ * (Sᵀ * Matrix.fromBlocks M₁₁ M₁₂ M₁₂ᵀ M₂₂ * S) * U_tilde := by
    dsimp [U_total, S, U_tilde]; rw [traceTrickTotalUnitary_def, Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]
  have hblocks := traceTrick_conj_blocks h₁ h₂ hM₁₁ hM₂₂ hsvd hred; dsimp at hblocks
  change U_tildeᵀ * (Sᵀ * Matrix.fromBlocks M₁₁ M₁₂ M₁₂ᵀ M₂₂ * S) * U_tilde = _ at hblocks
  have h11_tr : ((U_totalᵀ * Matrix.fromBlocks M₁₁ M₁₂ M₁₂ᵀ M₂₂ * U_total).toBlocks₁₁).trace =
      (∑ i : Fin r, d₁ i) + (U₁_barᵀ * M₁₁ * U₁_bar).trace := by
    rw [hconj_eq, hblocks]
    change (Matrix.fromBlocks (Matrix.diagonal d₁) _ _ (U₁_barᵀ * M₁₁ * U₁_bar)).trace = _
    simp only [Matrix.trace, Fintype.sum_sum_type, Matrix.diag_apply, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₂₂, Matrix.diagonal_apply_eq]; rfl
  obtain ⟨hU₁_c, hU₁_bar_c, hU₁_orth_c⟩ := (fromCols_transpose_mul_self_eq_one_iff _ _).mp h₁
  have hM11_tr := subspaceIsolation_trace_first_two_blocks hr₁ hU₁_c hU₁_bar_c hU₁_orth_c M₁₁
  linarith [lt_of_le_of_lt (le_max_left _ _) hgt_red]

/-- Non-vacuous `2 × 2` Gram-matrix witness (`M₁₁ = M₂₂ = 1`, `M₁₂ = 1 ≠ 0`) where orthogonal
block diagonalization strictly increases `M₁₁.trace` from `1` to `2` while annihilating the
off-diagonal blocks. -/
theorem traceTrick_block11_trace_gt_gram_witness :
    let A : Matrix (Fin 1) (Fin 1 ⊕ Fin 1) ℝ := Matrix.fromCols 1 1; let M := Aᵀ * A
    M.PosSemidef ∧ M.toBlocks₁₁.trace = M.toBlocks₂₂.trace ∧ M.toBlocks₁₂ ≠ 0 ∧
      ∃ Q ∈ Matrix.orthogonalGroup (Fin 1 ⊕ Fin 1) ℝ,
        (Qᵀ * M * Q).toBlocks₁₂ = 0 ∧ (Qᵀ * M * Q).toBlocks₂₁ = 0 ∧
        M.toBlocks₁₁.trace < ((Qᵀ * M * Q).toBlocks₁₁).trace := by
  intro A M
  have hpsd : M.PosSemidef := by
    simpa only [M, conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self A
  have hM_blocks : M = Matrix.fromBlocks 1 1 1 1 := by
    dsimp [M, A]; rw [Matrix.transpose_fromCols, Matrix.fromRows_mul_fromCols]; simp
  obtain ⟨hc_sq, -, hQ_symm, -, hQ_orth⟩ := invSqrt2_blockReflector_props
  let c : ℝ := 1 / Real.sqrt 2
  let Q : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
    Matrix.fromBlocks (c • 1) (c • 1) (c • 1) (-(c • 1))
  have hconj : Qᵀ * M * Q = Matrix.fromBlocks ((2 : ℝ) • 1) 0 0 0 := by
    rw [hQ_symm.eq, hM_blocks]; dsimp [Q]
    rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    refine Matrix.fromBlocks_inj.mpr ⟨?_, ?_, ?_, ?_⟩ <;> (ext i j; fin_cases i; fin_cases j)
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_one,
        Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]; dsimp [c]; linarith [hc_sq]
    · simp
    · simp
    · simp
  refine ⟨hpsd, by rw [hM_blocks]; rfl,
    by rw [hM_blocks]; intro h; simpa using congrFun (congrFun h 0) 0,
    Q, hQ_orth, by rw [hconj]; rfl, by rw [hconj]; rfl, ?_⟩
  rw [hconj, hM_blocks]
  change (1 : Matrix (Fin 1) (Fin 1) ℝ).trace <
    ((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).trace
  simp [Matrix.trace]

end ReducedAndTraceIncrease

end Papers.arxiv_0804_4305
