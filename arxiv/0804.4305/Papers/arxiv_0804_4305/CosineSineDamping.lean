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

import PaperLib.Analysis.Matrix.GeneralizedSVD
import PaperLib.NumericalAnalysis.LinearAlgebra.Householder
import Mathlib.Algebra.Order.Star.Real

/-!
# Cosine–Sine Block Annihilation and Damped Block Householder Transformations

Formalization of the generalized singular value (cosine–sine) block Householder annihilation
route from Section 5 (lines 236–242, Eq. 21) and Section 7 step 6 (line 385), together with the
`1 / k` damped off-diagonal block Householder annihilator from Section 8 (line 421) of Alvaro
Francisco Huertas-Rosero, *An Algorithm for Singular Value Decomposition of Matrices in Blocks*
(`arXiv:0804.4305v2`, `SVD_block_algorithm.tex`).

## Main declarations

- **Unconditional cosine–sine / GSVD block annihilation**:
  `Papers.«arxiv-0804.4305».exists_cosineSineBlockFactors`,
  `Papers.«arxiv-0804.4305».cosineSine_blockHouseholder_annihilate_left`,
  `Papers.«arxiv-0804.4305».exists_blockHouseholder_annihilate_lowerLeft`,
  `Papers.«arxiv-0804.4305».exists_blockHouseholder_rightAnnihilator`,
  `Papers.«arxiv-0804.4305».exists_blockHouseholder_annihilate_upperRight`.
- **Damped `1 / k` off-diagonal block Householder transformation**:
  `Papers.«arxiv-0804.4305».dampedBlockHouseholder`,
  `Papers.«arxiv-0804.4305».dampedBlockHouseholder_def`,
  `Papers.«arxiv-0804.4305».dampedBlockHouseholder_isSymm`,
  `Papers.«arxiv-0804.4305».dampedBlockHouseholder_mul_self`,
  `Papers.«arxiv-0804.4305».dampedBlockHouseholder_mem_orthogonalGroup`,
  `Papers.«arxiv-0804.4305».dampedBlockHouseholder_annihilate_damped`,
  `Papers.«arxiv-0804.4305».dampedBlockHouseholder_toBlocks₁₂_eq`,
  `Papers.«arxiv-0804.4305».dampedBlockHouseholder_undamped_toBlocks₁₂_eq`,
  `Papers.«arxiv-0804.4305».dampedBlockHouseholder_nuclearNorm_mul_le`,
  `Papers.«arxiv-0804.4305».dampedBlockHouseholder_annihilate_one`.

## Source correspondence

Corresponds to `SVD_block_algorithm.tex` (`arXiv:0804.4305v2`):
- Section 5 (lines 236–242, Eq. 21, GSVD / cosine–sine block annihilation):
  `Papers.«arxiv-0804.4305».exists_cosineSineBlockFactors`,
  `Papers.«arxiv-0804.4305».cosineSine_blockHouseholder_annihilate_left`,
  `Papers.«arxiv-0804.4305».exists_blockHouseholder_annihilate_lowerLeft`.
- Section 7, step 6 (line 385, right `(1, 2)`-block annihilation):
  `Papers.«arxiv-0804.4305».exists_blockHouseholder_rightAnnihilator`,
  `Papers.«arxiv-0804.4305».exists_blockHouseholder_annihilate_upperRight`.
- Section 8 (line 421, `1 / k` damped block Householder annihilator):
  `Papers.«arxiv-0804.4305».dampedBlockHouseholder`,
  `Papers.«arxiv-0804.4305».dampedBlockHouseholder_def`,
  `Papers.«arxiv-0804.4305».dampedBlockHouseholder_isSymm`,
  `Papers.«arxiv-0804.4305».dampedBlockHouseholder_mul_self`,
  `Papers.«arxiv-0804.4305».dampedBlockHouseholder_mem_orthogonalGroup`,
  `Papers.«arxiv-0804.4305».dampedBlockHouseholder_annihilate_damped`,
  `Papers.«arxiv-0804.4305».dampedBlockHouseholder_toBlocks₁₂_eq`,
  `Papers.«arxiv-0804.4305».dampedBlockHouseholder_undamped_toBlocks₁₂_eq`,
  `Papers.«arxiv-0804.4305».dampedBlockHouseholder_nuclearNorm_mul_le`,
  `Papers.«arxiv-0804.4305».dampedBlockHouseholder_annihilate_one`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_0804_4305

open Matrix
open scoped InnerProductSpace

/-! ### 1. Unconditional Cosine–Sine / GSVD Block Annihilation -/

section CosineSineAnnihilation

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

private lemma orthonormalBasis_slice_transpose_mul_self {n m : ℕ} (hmn : m ≤ n)
    (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) :
    let U : Matrix (Fin n) (Fin m) ℝ := Matrix.of fun r j ↦ (b (Fin.castLE hmn j)).ofLp r
    Uᵀ * U = 1 := by
  intro U
  ext j₁ j₂
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hinner : (∑ r : Fin n, Uᵀ j₁ r * U r j₂) =
      ⟪b (Fin.castLE hmn j₁), b (Fin.castLE hmn j₂)⟫_ℝ := by
    simp only [U, Matrix.transpose_apply, Matrix.of_apply, PiLp.inner_apply,
      RCLike.inner_apply, conj_trivial]
    refine Finset.sum_congr rfl fun r _ ↦ mul_comm _ _
  rw [hinner, orthonormal_iff_ite.mp b.orthonormal]
  simp [(Fin.castLE_injective hmn).eq_iff]

private lemma orthonormalBasis_slice_transpose_mul_apply {n m p : ℕ} (hmn : m ≤ n)
    (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (M : Matrix (Fin n) (Fin p) ℝ) (i : Fin m) (j : Fin p) :
    ((Matrix.of fun r k ↦ (b (Fin.castLE hmn k)).ofLp r)ᵀ * M) i j =
      ⟪b (Fin.castLE hmn i), WithLp.toLp 2 (fun r : Fin n ↦ M r j)⟫_ℝ := by
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply, Matrix.of_apply, PiLp.inner_apply,
    RCLike.inner_apply, conj_trivial]
  refine Finset.sum_congr rfl fun r _ ↦ mul_comm _ _

private lemma thin_qr_split_rows {n₁ n₂ m : ℕ} (hm : m ≤ n₁ + n₂)
    (A₁ : Matrix (Fin n₁) (Fin m) ℝ) (A₂ : Matrix (Fin n₂) (Fin m) ℝ) :
    ∃ (Q₁ : Matrix (Fin n₁) (Fin m) ℝ) (Q₂ : Matrix (Fin n₂) (Fin m) ℝ)
      (R : Matrix (Fin m) (Fin m) ℝ),
      Q₁ᵀ * Q₁ + Q₂ᵀ * Q₂ = 1 ∧ A₁ = Q₁ * R ∧ A₂ = Q₂ * R := by
  obtain ⟨Q, R, hQ_unit, _, _, hB_eq, _⟩ :=
    Matrix.exists_thin_qr_factorization hm (Matrix.stackRows A₁ A₂)
  have hQ_gram : Qᵀ * Q = 1 := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.isUnitaryCols_iff.mp hQ_unit
  let Q₁ : Matrix (Fin n₁) (Fin m) ℝ := Q.submatrix (Fin.castAdd n₂) id
  let Q₂ : Matrix (Fin n₂) (Fin m) ℝ := Q.submatrix (Fin.natAdd n₁) id
  have hstackQ : Matrix.stackRows Q₁ Q₂ = Q := by
    ext i j
    rw [Matrix.stackRows_apply]
    split_ifs with hi
    · exact congrArg (fun r ↦ Q r j) (Fin.ext rfl)
    · exact congrArg (fun r ↦ Q r j) (Fin.ext (by simp; omega))
  have hA_qr : A₁ = Q₁ * R ∧ A₂ = Q₂ * R := by
    rw [← Matrix.stackRows_eq_iff, ← Matrix.stackRows_mul, hstackQ]
    exact hB_eq
  have hQ₁₂_gram : Q₁ᵀ * Q₁ + Q₂ᵀ * Q₂ = 1 := by
    rw [← Matrix.transpose_stackRows_mul_stackRows, hstackQ, hQ_gram]
  exact ⟨Q₁, Q₂, R, hQ₁₂_gram, hA_qr.1, hA_qr.2⟩

private lemma exists_isOrthonormalCols_mul_diagonal {n m : ℕ} (hmn : m ≤ n)
    (M : Matrix (Fin n) (Fin m) ℝ) (d : Fin m → ℝ)
    (hgram : Mᵀ * M = Matrix.diagonal fun i ↦ d i ^ 2) :
    ∃ U : Matrix (Fin n) (Fin m) ℝ, Uᵀ * U = 1 ∧ M = U * Matrix.diagonal d := by
  classical
  let s : Set (Fin n) := {k : Fin n | ∃ h : k.1 < m, d ⟨k.1, h⟩ ≠ 0}
  let v : Fin n → EuclideanSpace ℝ (Fin n) := fun k ↦
    if h : k.1 < m then (d ⟨k.1, h⟩)⁻¹ • WithLp.toLp 2 (fun r ↦ M r ⟨k.1, h⟩) else 0
  have hv_ortho : Orthonormal ℝ (s.domRestrict v) := by
    rw [orthonormal_iff_ite]
    intro ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩
    rcases hk₁ with ⟨hk₁_lt, hd₁⟩
    rcases hk₂ with ⟨hk₂_lt, hd₂⟩
    let j₁ : Fin m := ⟨k₁.1, hk₁_lt⟩
    let j₂ : Fin m := ⟨k₂.1, hk₂_lt⟩
    have hinner :
        ⟪s.domRestrict v ⟨k₁, ⟨hk₁_lt, hd₁⟩⟩, s.domRestrict v ⟨k₂, ⟨hk₂_lt, hd₂⟩⟩⟫_ℝ =
          (d j₁)⁻¹ * (d j₂)⁻¹ * (Mᵀ * M) j₁ j₂ := by
      simp only [Set.domRestrict_apply, v, hk₁_lt, hk₂_lt, ↓reduceDIte, PiLp.inner_apply,
        WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, RCLike.inner_apply,
        conj_trivial, Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      change ((d j₂)⁻¹ * M r j₂) * ((d j₁)⁻¹ * M r j₁) =
        (d j₁)⁻¹ * (d j₂)⁻¹ * (M r j₁ * M r j₂)
      ring
    rw [hinner, hgram, Matrix.diagonal_apply]
    by_cases h12 : k₁ = k₂
    · subst h12
      have hj : j₁ = j₂ := Fin.ext rfl
      have hdj₂ : d j₂ ≠ 0 := hd₂
      simp only [↓reduceIte, hj]
      field_simp [hdj₂]
    · have hj : j₁ ≠ j₂ := fun h ↦ h12 (Fin.ext (congrArg (Fin.val : Fin m → ℕ) h))
      have hsub : (⟨k₁, ⟨hk₁_lt, hd₁⟩⟩ : s) ≠ ⟨k₂, ⟨hk₂_lt, hd₂⟩⟩ :=
        fun h ↦ h12 (congrArg Subtype.val h)
      simp [hj, hsub]
  have hcard : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = Fintype.card (Fin n) := by
    rw [finrank_euclideanSpace, Fintype.card_fin]
  obtain ⟨b, hb⟩ := hv_ortho.exists_orthonormalBasis_extension_of_card_eq hcard
  let U : Matrix (Fin n) (Fin m) ℝ := Matrix.of fun r j ↦ (b (Fin.castLE hmn j)).ofLp r
  have hUtU : Uᵀ * U = 1 := orthonormalBasis_slice_transpose_mul_self hmn b
  have hM : M = U * Matrix.diagonal d := by
    ext r j
    rw [Matrix.mul_diagonal]
    by_cases hdj : d j = 0
    · have hcol_sq : ∑ r' : Fin n, M r' j ^ 2 = 0 := by
        have hjj := congrFun (congrFun hgram j) j
        simpa [Matrix.mul_apply, Matrix.transpose_apply, hdj, sq] using hjj
      have hMrj : M r j = 0 := sq_eq_zero_iff.mp
        ((Finset.sum_eq_zero_iff_of_nonneg (fun r' _ ↦ sq_nonneg (M r' j))).mp
          hcol_sq r (Finset.mem_univ r))
      rw [hMrj, hdj, mul_zero]
    · have hk_mem : Fin.castLE hmn j ∈ s := ⟨j.isLt, hdj⟩
      have hbk := hb (Fin.castLE hmn j) hk_mem
      have hUrj : U r j = (d j)⁻¹ * M r j := by
        have hr := congrArg (fun x : EuclideanSpace ℝ (Fin n) ↦ x.ofLp r) hbk
        simpa [U, v, j.isLt, Fin.eta] using hr
      rw [hUrj]
      field_simp [hdj]
  exact ⟨U, hUtU, hM⟩

/-- Unconditional simultaneous cosine–sine factorization of two matrices `(A₁₁, A₂₁)` with
matching column dimension `m` (`m ≤ n₁`, `m ≤ n₂`): there exist orthonormal-column `U, V`,
nonnegative cosines/sines `c, s : Fin m → ℝ` with `c i ^ 2 + s i ^ 2 = 1`, and a square matrix
`X : Matrix (Fin m) (Fin m) ℝ` such that `A₁₁ = U * diagonal c * Xᵀ` and
`A₂₁ = V * diagonal s * Xᵀ`. -/
theorem exists_cosineSineBlockFactors {n₁ n₂ m : ℕ} (hm₁ : m ≤ n₁) (hm₂ : m ≤ n₂)
    (A₁₁ : Matrix (Fin n₁) (Fin m) ℝ) (A₂₁ : Matrix (Fin n₂) (Fin m) ℝ) :
    ∃ (U : Matrix (Fin n₁) (Fin m) ℝ) (V : Matrix (Fin n₂) (Fin m) ℝ)
      (c s : Fin m → ℝ) (X : Matrix (Fin m) (Fin m) ℝ),
      Uᵀ * U = 1 ∧ Vᵀ * V = 1 ∧
      (∀ i, 0 ≤ c i) ∧ (∀ i, 0 ≤ s i) ∧ (∀ i, c i ^ 2 + s i ^ 2 = 1) ∧
      A₁₁ = U * Matrix.diagonal c * Xᵀ ∧
      A₂₁ = V * Matrix.diagonal s * Xᵀ := by
  obtain ⟨Q₁, Q₂, R, hQ₁₂_gram, hA₁₁_qr, hA₂₁_qr⟩ :=
    thin_qr_split_rows (hm₁.trans (Nat.le_add_right n₁ n₂)) A₁₁ A₂₁
  have hG_herm : (Q₁ᵀ * Q₁).IsHermitian := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.isHermitian_conjTranspose_mul_self Q₁
  have hG_psd : (Q₁ᵀ * Q₁).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self Q₁
  let W : Matrix (Fin m) (Fin m) ℝ := (hG_herm.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ)
  let lam : Fin m → ℝ := hG_herm.eigenvalues
  have hW_mul_t : W * Wᵀ = 1 := by
    simpa only [Unitary.coe_star, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_mul_star_self hG_herm.eigenvectorUnitary
  have hW_t_mul : Wᵀ * W = 1 := by
    simpa only [Unitary.coe_star, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self hG_herm.eigenvectorUnitary
  have hspec : Q₁ᵀ * Q₁ = W * Matrix.diagonal lam * Wᵀ := by
    simpa only [W, lam, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, Function.id_comp]
      using hG_herm.spectral_theorem
  have hQW₁_gram : (Q₁ * W)ᵀ * (Q₁ * W) = Matrix.diagonal lam := by
    calc (Q₁ * W)ᵀ * (Q₁ * W) = Wᵀ * (Q₁ᵀ * Q₁) * W := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = (Wᵀ * W) * Matrix.diagonal lam * (Wᵀ * W) := by
          rw [hspec]; simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal lam := by rw [hW_t_mul, Matrix.one_mul, Matrix.mul_one]
  have hQW₂_gram : (Q₂ * W)ᵀ * (Q₂ * W) = Matrix.diagonal (fun i ↦ 1 - lam i) := by
    have hQ₂_eq : Q₂ᵀ * Q₂ = 1 - Q₁ᵀ * Q₁ := eq_sub_of_add_eq' hQ₁₂_gram
    calc (Q₂ * W)ᵀ * (Q₂ * W) = Wᵀ * (Q₂ᵀ * Q₂) * W := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = Wᵀ * (1 - Q₁ᵀ * Q₁) * W := by rw [hQ₂_eq]
      _ = Wᵀ * W - (Q₁ * W)ᵀ * (Q₁ * W) := by
          simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.transpose_mul,
            Matrix.mul_assoc]
      _ = 1 - Matrix.diagonal lam := by rw [hW_t_mul, hQW₁_gram]
      _ = Matrix.diagonal (fun i ↦ 1 - lam i) := by
          rw [← Matrix.diagonal_one, ← Matrix.diagonal_sub]
  have hlam_nonneg : ∀ i, 0 ≤ lam i := fun i ↦ hG_psd.eigenvalues_nonneg i
  have hlam_le_one : ∀ i, lam i ≤ 1 := fun i ↦ by
    have hii := congrFun (congrFun hQW₂_gram i) i
    rw [Matrix.mul_apply, Matrix.diagonal_apply_eq] at hii
    have hsum_nonneg : 0 ≤ ∑ r : Fin n₂, (Q₂ * W)ᵀ i r * (Q₂ * W) r i :=
      Finset.sum_nonneg fun r _ ↦ by rw [Matrix.transpose_apply]; exact mul_self_nonneg _
    linarith
  let c : Fin m → ℝ := fun i ↦ Real.sqrt (lam i)
  let s : Fin m → ℝ := fun i ↦ Real.sqrt (1 - lam i)
  have hcs_nonneg : (∀ i, 0 ≤ c i) ∧ (∀ i, 0 ≤ s i) :=
    ⟨fun i ↦ Real.sqrt_nonneg _, fun i ↦ Real.sqrt_nonneg _⟩
  have hcs_sq : ∀ i, c i ^ 2 + s i ^ 2 = 1 := fun i ↦ by
    dsimp [c, s]
    rw [Real.sq_sqrt (hlam_nonneg i), Real.sq_sqrt (sub_nonneg.mpr (hlam_le_one i))]
    ring
  have hQW₁_diag : (Q₁ * W)ᵀ * (Q₁ * W) = Matrix.diagonal (fun i ↦ c i ^ 2) := by
    rw [hQW₁_gram]; congr 1; funext i; exact (Real.sq_sqrt (hlam_nonneg i)).symm
  have hQW₂_diag : (Q₂ * W)ᵀ * (Q₂ * W) = Matrix.diagonal (fun i ↦ s i ^ 2) := by
    rw [hQW₂_gram]; congr 1; funext i
    exact (Real.sq_sqrt (sub_nonneg.mpr (hlam_le_one i))).symm
  obtain ⟨U, hU, hQW₁_eq⟩ := exists_isOrthonormalCols_mul_diagonal hm₁ (Q₁ * W) c hQW₁_diag
  obtain ⟨V, hV, hQW₂_eq⟩ := exists_isOrthonormalCols_mul_diagonal hm₂ (Q₂ * W) s hQW₂_diag
  let X : Matrix (Fin m) (Fin m) ℝ := Rᵀ * W
  have hA₁₁_eq : A₁₁ = U * Matrix.diagonal c * Xᵀ := by
    calc A₁₁ = Q₁ * R := hA₁₁_qr
      _ = (Q₁ * (W * Wᵀ)) * R := by rw [hW_mul_t, Matrix.mul_one]
      _ = (Q₁ * W) * (Wᵀ * R) := by simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal c * Xᵀ := by
          simp only [X, Matrix.transpose_mul, Matrix.transpose_transpose, hQW₁_eq]
  have hA₂₁_eq : A₂₁ = V * Matrix.diagonal s * Xᵀ := by
    calc A₂₁ = Q₂ * R := hA₂₁_qr
      _ = (Q₂ * (W * Wᵀ)) * R := by rw [hW_mul_t, Matrix.mul_one]
      _ = (Q₂ * W) * (Wᵀ * R) := by simp only [Matrix.mul_assoc]
      _ = V * Matrix.diagonal s * Xᵀ := by
          simp only [X, Matrix.transpose_mul, Matrix.transpose_transpose, hQW₂_eq]
  exact ⟨U, V, c, s, X, hU, hV, hcs_nonneg.1, hcs_nonneg.2, hcs_sq, hA₁₁_eq, hA₂₁_eq⟩

/-- Cosine–sine block Householder annihilation on the left: under `A₁₁ = U * diagonal c * Xᵀ` and
`A₂₁ = V * diagonal s * Xᵀ` with `Uᵀ * U = 1`, `Vᵀ * V = 1`, and `∀ i, c i ^ 2 + s i ^ 2 = 1`,
the `(2, 1)` block vanishes and the `(1, 1)` block becomes `U * Xᵀ`. -/
theorem cosineSine_blockHouseholder_annihilate_left {n₁ n₂ m p : ℕ}
    {U : Matrix (Fin n₁) (Fin m) ℝ} {V : Matrix (Fin n₂) (Fin m) ℝ}
    {c s : Fin m → ℝ} {X : Matrix (Fin m) (Fin m) ℝ}
    {A₁₁ : Matrix (Fin n₁) (Fin m) ℝ} (A₁₂ : Matrix (Fin n₁) (Fin p) ℝ)
    {A₂₁ : Matrix (Fin n₂) (Fin m) ℝ} (A₂₂ : Matrix (Fin n₂) (Fin p) ℝ)
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (hcs : ∀ i, c i ^ 2 + s i ^ 2 = 1)
    (hA₁₁ : A₁₁ = U * Matrix.diagonal c * Xᵀ) (hA₂₁ : A₂₁ = V * Matrix.diagonal s * Xᵀ) :
    (blockHouseholder U V (Matrix.diagonal c) (Matrix.diagonal s) *
        Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂).toBlocks₂₁ = 0 ∧
      (blockHouseholder U V (Matrix.diagonal c) (Matrix.diagonal s) *
        Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂).toBlocks₁₁ = U * Xᵀ := by
  rw [hA₁₁, hA₂₁, Matrix.mul_assoc U (Matrix.diagonal c) Xᵀ,
    Matrix.mul_assoc V (Matrix.diagonal s) Xᵀ]
  constructor
  · rw [blockHouseholder_mul_fromBlocks_toBlocks₂₁ (Matrix.diagonal c * Xᵀ)
      (Matrix.diagonal s * Xᵀ) A₁₂ A₂₂ hU hV]
    have hzero :
        Matrix.diagonal s * (Matrix.diagonal c * Xᵀ) -
          Matrix.diagonal c * (Matrix.diagonal s * Xᵀ) = 0 := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, (bh_commute_diagonal s c).eq, sub_self]
    rw [hzero, Matrix.mul_zero]
  · rw [blockHouseholder_mul_fromBlocks_toBlocks₁₁ (Matrix.diagonal c * Xᵀ)
      (Matrix.diagonal s * Xᵀ) A₁₂ A₂₂ hU hV]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.add_mul, ← sq, ← sq,
      bh_diagonal_sq_add_sq_eq_one hcs, Matrix.one_mul]

/-- Unconditional left `(2, 1)`-block annihilation via a generalized block Householder matrix
whenever `m ≤ n₁` and `m ≤ n₂`. -/
theorem exists_blockHouseholder_annihilate_lowerLeft {n₁ n₂ m p : ℕ}
    (hm₁ : m ≤ n₁) (hm₂ : m ≤ n₂)
    (A₁₁ : Matrix (Fin n₁) (Fin m) ℝ) (A₁₂ : Matrix (Fin n₁) (Fin p) ℝ)
    (A₂₁ : Matrix (Fin n₂) (Fin m) ℝ) (A₂₂ : Matrix (Fin n₂) (Fin p) ℝ) :
    ∃ (U : Matrix (Fin n₁) (Fin m) ℝ) (V : Matrix (Fin n₂) (Fin m) ℝ)
      (c s : Fin m → ℝ),
      Uᵀ * U = 1 ∧ Vᵀ * V = 1 ∧
      (∀ i, 0 ≤ c i) ∧ (∀ i, 0 ≤ s i) ∧ (∀ i, c i ^ 2 + s i ^ 2 = 1) ∧
      (blockHouseholder U V (Matrix.diagonal c) (Matrix.diagonal s)).IsSymm ∧
      blockHouseholder U V (Matrix.diagonal c) (Matrix.diagonal s) *
        blockHouseholder U V (Matrix.diagonal c) (Matrix.diagonal s) = 1 ∧
      blockHouseholder U V (Matrix.diagonal c) (Matrix.diagonal s) ∈
        Matrix.orthogonalGroup (Fin n₁ ⊕ Fin n₂) ℝ ∧
      (blockHouseholder U V (Matrix.diagonal c) (Matrix.diagonal s) *
        Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂).toBlocks₂₁ = 0 := by
  obtain ⟨U, V, c, s, X, hU, hV, hc_nonneg, hs_nonneg, hcs_sq, hA₁₁, hA₂₁⟩ :=
    exists_cosineSineBlockFactors hm₁ hm₂ A₁₁ A₂₁
  have hann := cosineSine_blockHouseholder_annihilate_left A₁₂ A₂₂ hU hV hcs_sq hA₁₁ hA₂₁
  exact ⟨U, V, c, s, hU, hV, hc_nonneg, hs_nonneg, hcs_sq,
    isSymm_blockHouseholder_diagonal U V c s,
    blockHouseholder_diagonal_mul_self hU hV hcs_sq,
    blockHouseholder_diagonal_mem_orthogonalGroup hU hV hcs_sq, hann.1⟩

private lemma cast_cosineSine_factors {r₀ r₁ c₁ c₂ r : ℕ} (e : Fin r ≃ Fin r₁)
    {U₀ : Matrix (Fin c₁) (Fin r₁) ℝ} {V₀ : Matrix (Fin c₂) (Fin r₁) ℝ}
    {c₀ s₀ : Fin r₁ → ℝ}
    {A₁₁ : Matrix (Fin r₀) (Fin c₁) ℝ} {A₁₂ : Matrix (Fin r₀) (Fin c₂) ℝ}
    (hU₀ : U₀ᵀ * U₀ = 1) (hV₀ : V₀ᵀ * V₀ = 1)
    (hc₀ : ∀ i, 0 ≤ c₀ i) (hs₀ : ∀ i, 0 ≤ s₀ i) (hcs₀ : ∀ i, c₀ i ^ 2 + s₀ i ^ 2 = 1)
    (hann₀ : V₀ * Matrix.diagonal s₀ * U₀ᵀ * A₁₁ᵀ +
      (1 - V₀ * (1 + Matrix.diagonal c₀) * V₀ᵀ) * A₁₂ᵀ = 0) :
    ∃ (U : Matrix (Fin c₁) (Fin r) ℝ) (V : Matrix (Fin c₂) (Fin r) ℝ) (c s : Fin r → ℝ),
      Uᵀ * U = 1 ∧ Vᵀ * V = 1 ∧
      (∀ i, 0 ≤ c i) ∧ (∀ i, 0 ≤ s i) ∧ (∀ i, c i ^ 2 + s i ^ 2 = 1) ∧
      V * Matrix.diagonal s * Uᵀ * A₁₁ᵀ +
        (1 - V * (1 + Matrix.diagonal c) * Vᵀ) * A₁₂ᵀ = 0 := by
  let U : Matrix (Fin c₁) (Fin r) ℝ := U₀.submatrix id e
  let V : Matrix (Fin c₂) (Fin r) ℝ := V₀.submatrix id e
  let c : Fin r → ℝ := c₀ ∘ e
  let s : Fin r → ℝ := s₀ ∘ e
  have hU : Uᵀ * U = 1 := by
    rw [Matrix.transpose_submatrix]
    simpa only [Equiv.coe_refl, hU₀, Matrix.submatrix_one_equiv] using
      Matrix.submatrix_mul_equiv U₀ᵀ U₀ e (Equiv.refl _) e
  have hV : Vᵀ * V = 1 := by
    rw [Matrix.transpose_submatrix]
    simpa only [Equiv.coe_refl, hV₀, Matrix.submatrix_one_equiv] using
      Matrix.submatrix_mul_equiv V₀ᵀ V₀ e (Equiv.refl _) e
  have hmul_diag : ∀ {a b : ℕ} (P : Matrix (Fin a) (Fin r₁) ℝ)
      (Q : Matrix (Fin b) (Fin r₁) ℝ) (d : Fin r₁ → ℝ),
      (P.submatrix id e) * Matrix.diagonal (d ∘ e) * (Q.submatrix id e)ᵀ =
        P * Matrix.diagonal d * Qᵀ := by
    intro a b P Q d
    ext i j
    rw [Matrix.mul_apply, Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
      Function.comp_apply]
    exact Equiv.sum_comp e fun k ↦ P i k * d k * Q j k
  have hVVt : V * Vᵀ = V₀ * V₀ᵀ := by
    simpa only [Function.comp_def, Matrix.diagonal_one, Matrix.mul_one] using
      hmul_diag V₀ V₀ (fun _ ↦ 1)
  have hVsUt : V * Matrix.diagonal s * Uᵀ = V₀ * Matrix.diagonal s₀ * U₀ᵀ :=
    hmul_diag V₀ U₀ s₀
  have hVcVt : V * (1 + Matrix.diagonal c) * Vᵀ = V₀ * (1 + Matrix.diagonal c₀) * V₀ᵀ := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hVVt, hmul_diag V₀ V₀ c₀,
      Matrix.mul_add, Matrix.add_mul, Matrix.mul_one]
  refine ⟨U, V, c, s, hU, hV, fun i ↦ hc₀ (e i), fun i ↦ hs₀ (e i),
    fun i ↦ hcs₀ (e i), ?_⟩
  rw [hVsUt, hVcVt]
  exact hann₀

private lemma exists_cosineSine_rightAnnihilator_of_lt {r₁ c₁ c₂ : ℕ}
    (hr₁ : r₁ ≤ c₁) (hc₂_lt : c₂ < r₁)
    (A₁₁ : Matrix (Fin r₁) (Fin c₁) ℝ) (A₁₂ : Matrix (Fin r₁) (Fin c₂) ℝ) :
    let r := min r₁ c₂
    ∃ (U : Matrix (Fin c₁) (Fin r) ℝ) (V : Matrix (Fin c₂) (Fin r) ℝ) (c s : Fin r → ℝ),
      Uᵀ * U = 1 ∧ Vᵀ * V = 1 ∧
      (∀ i, 0 ≤ c i) ∧ (∀ i, 0 ≤ s i) ∧ (∀ i, c i ^ 2 + s i ^ 2 = 1) ∧
      V * Matrix.diagonal s * Uᵀ * A₁₁ᵀ +
        (1 - V * (1 + Matrix.diagonal c) * Vᵀ) * A₁₂ᵀ = 0 := by
  classical
  have hc₂_le : c₂ ≤ r₁ := hc₂_lt.le
  obtain ⟨Q₁, Q₂, R, hQ₁₂_gram, hA₁₁_qr, hA₁₂_qr⟩ :=
    thin_qr_split_rows (hr₁.trans (Nat.le_add_right c₁ c₂)) A₁₁ᵀ A₁₂ᵀ
  obtain ⟨D, hD⟩ := exists_fullSVD Q₂
  rcases hD with ⟨hV_orth, hW_orth, hs_nonneg_min, _, hQ₂_eval⟩
  let V : Matrix (Fin c₂) (Fin c₂) ℝ := D.U
  let W : Matrix (Fin r₁) (Fin r₁) ℝ := D.V
  have hVtV : Vᵀ * V = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin c₂) ℝ).mp hV_orth
  have hVVt : V * Vᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin c₂) ℝ).mp hV_orth
  have hWtW : Wᵀ * W = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin r₁) ℝ).mp hW_orth
  have hWWt : W * Wᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin r₁) ℝ).mp hW_orth
  let s : Fin c₂ → ℝ := fun i ↦ D.s (Fin.cast (min_eq_left hc₂_le).symm i)
  have hs_nonneg : ∀ i, 0 ≤ s i := fun i ↦ hs_nonneg_min _
  have hQ₂W : Q₂ * W = V * D.sigmaMatrix := by
    rw [hQ₂_eval, FullSVD.eval_def, Matrix.mul_assoc, Matrix.mul_assoc, hWtW, Matrix.mul_one]
  have hsigma_apply : ∀ (i : Fin c₂) (j : Fin r₁),
      D.sigmaMatrix i j = if i.1 = j.1 then s i else 0 := by
    intro i j
    rw [FullSVD.sigmaMatrix_apply]
    by_cases h : i.1 = j.1
    · rw [dite_eq_left h, ite_eq_left_iff.mpr fun hn ↦ absurd h hn]
      congr 1
    · rw [dite_eq_right h, ite_eq_right_iff.mpr fun hp ↦ absurd hp h]
  have hsigma_gram : ∀ j₁ j₂ : Fin r₁,
      (D.sigmaMatrixᵀ * D.sigmaMatrix) j₁ j₂ =
        if j₁ = j₂ then (if h : j₁.1 < c₂ then s ⟨j₁.1, h⟩ ^ 2 else 0) else 0 := by
    intro j₁ j₂
    rw [Matrix.mul_apply]
    by_cases h12 : j₁ = j₂
    · subst h12
      simp only [↓reduceIte]
      by_cases hj : j₁.1 < c₂
      · simp only [hj, ↓reduceDIte]
        rw [Finset.sum_eq_single ⟨j₁.1, hj⟩]
        · rw [Matrix.transpose_apply, hsigma_apply]
          split_ifs with heq
          · rw [sq]
          · exact absurd rfl heq
        · intro i _ hi
          have hne : i.1 ≠ j₁.1 := fun h ↦ hi (Fin.ext h)
          rw [Matrix.transpose_apply, hsigma_apply]
          split_ifs with heq
          · exact absurd heq hne
          · rw [zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp only [hj, ↓reduceDIte]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hne : i.1 ≠ j₁.1 := fun h ↦ hj (h ▸ i.2)
        rw [Matrix.transpose_apply, hsigma_apply]
        split_ifs with heq
        · exact absurd heq hne
        · rw [zero_mul]
    · simp only [h12, ↓reduceIte]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [Matrix.transpose_apply, hsigma_apply, hsigma_apply]
      split_ifs with hi1 hi2
      · exact absurd (Fin.ext (hi1.symm.trans hi2)) h12
      · rw [mul_zero]
      · rw [zero_mul]
      · rw [zero_mul]
  let Y : Matrix (Fin c₁) (Fin r₁) ℝ := Q₁ * W
  have hY_gram : Yᵀ * Y = 1 - D.sigmaMatrixᵀ * D.sigmaMatrix := by
    have hQ₁_eq : Q₁ᵀ * Q₁ = 1 - Q₂ᵀ * Q₂ := eq_sub_of_add_eq hQ₁₂_gram
    calc (Q₁ * W)ᵀ * (Q₁ * W)
        = Wᵀ * (Q₁ᵀ * Q₁) * W := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = Wᵀ * (1 - Q₂ᵀ * Q₂) * W := by rw [hQ₁_eq]
      _ = Wᵀ * W - (Q₂ * W)ᵀ * (Q₂ * W) := by
          simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.transpose_mul,
            Matrix.mul_assoc]
      _ = 1 - (V * D.sigmaMatrix)ᵀ * (V * D.sigmaMatrix) := by rw [hWtW, hQ₂W]
      _ = 1 - D.sigmaMatrixᵀ * (Vᵀ * V) * D.sigmaMatrix := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = 1 - D.sigmaMatrixᵀ * D.sigmaMatrix := by rw [hVtV, Matrix.mul_one]
  have hs_le_one : ∀ i : Fin c₂, 0 ≤ 1 - s i ^ 2 := by
    intro i
    let j : Fin r₁ := Fin.castLE hc₂_le i
    have hjj := congrFun (congrFun hY_gram j) j
    rw [Matrix.sub_apply, Matrix.one_apply_eq, hsigma_gram j j] at hjj
    have hj_lt : j.1 < c₂ := i.2
    simp only [↓reduceIte, hj_lt, ↓reduceDIte] at hjj
    have hsum : 0 ≤ (Yᵀ * Y) j j := by
      rw [Matrix.mul_apply]
      exact Finset.sum_nonneg fun x _ ↦ by
        rw [Matrix.transpose_apply]; exact mul_self_nonneg _
    have hi_eq : (⟨j.1, hj_lt⟩ : Fin c₂) = i := Fin.ext rfl
    rw [hi_eq] at hjj
    linarith
  let c : Fin c₂ → ℝ := fun i ↦ Real.sqrt (1 - s i ^ 2)
  have hc_nonneg : ∀ i, 0 ≤ c i := fun i ↦ Real.sqrt_nonneg _
  have hcs_sq : ∀ i, c i ^ 2 + s i ^ 2 = 1 := fun i ↦ by
    dsimp [c]
    rw [Real.sq_sqrt (hs_le_one i), sub_add_cancel]
  have hY_gram_entry : ∀ j₁ j₂ : Fin r₁,
      (Yᵀ * Y) j₁ j₂ =
        if j₁ = j₂ then (if h : j₁.1 < c₂ then c ⟨j₁.1, h⟩ ^ 2 else 1) else 0 := by
    intro j₁ j₂
    rw [hY_gram, Matrix.sub_apply, Matrix.one_apply, hsigma_gram j₁ j₂]
    by_cases h12 : j₁ = j₂
    · subst h12
      simp only [↓reduceIte]
      by_cases hj : j₁.1 < c₂
      · simp only [hj, ↓reduceDIte, c, Real.sq_sqrt (hs_le_one _)]
      · simp [hj]
    · simp [h12]
  let t : Set (Fin c₁) :=
    {k : Fin c₁ | (∃ h : k.1 < c₂, c ⟨k.1, h⟩ ≠ 0) ∨ (c₂ ≤ k.1 ∧ k.1 < r₁)}
  let v : Fin c₁ → EuclideanSpace ℝ (Fin c₁) := fun k ↦
    if hk : k.1 < r₁ then
      if h : k.1 < c₂ then
        (c ⟨k.1, h⟩)⁻¹ • WithLp.toLp 2 (fun x : Fin c₁ ↦ Y x ⟨k.1, hk⟩)
      else
        WithLp.toLp 2 (fun x : Fin c₁ ↦ Y x ⟨k.1, hk⟩)
    else 0
  have hv_ortho : Orthonormal ℝ (t.domRestrict v) := by
    rw [orthonormal_iff_ite]
    intro ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩
    have hk₁_lt : k₁.1 < r₁ := by
      rcases hk₁ with ⟨h, _⟩ | ⟨_, h⟩
      · exact lt_trans h hc₂_lt
      · exact h
    have hk₂_lt : k₂.1 < r₁ := by
      rcases hk₂ with ⟨h, _⟩ | ⟨_, h⟩
      · exact lt_trans h hc₂_lt
      · exact h
    let j₁ : Fin r₁ := ⟨k₁.1, hk₁_lt⟩
    let j₂ : Fin r₁ := ⟨k₂.1, hk₂_lt⟩
    let α₁ : ℝ := if h : k₁.1 < c₂ then (c ⟨k₁.1, h⟩)⁻¹ else 1
    let α₂ : ℝ := if h : k₂.1 < c₂ then (c ⟨k₂.1, h⟩)⁻¹ else 1
    have hv₁ : v k₁ = α₁ • WithLp.toLp 2 (fun x : Fin c₁ ↦ Y x j₁) := by
      dsimp [v, α₁, j₁]
      rw [dite_eq_left hk₁_lt]
      split_ifs <;> simp
    have hv₂ : v k₂ = α₂ • WithLp.toLp 2 (fun x : Fin c₁ ↦ Y x j₂) := by
      dsimp [v, α₂, j₂]
      rw [dite_eq_left hk₂_lt]
      split_ifs <;> simp
    have hinner : ⟪t.domRestrict v ⟨k₁, hk₁⟩, t.domRestrict v ⟨k₂, hk₂⟩⟫_ℝ =
        α₁ * α₂ * (Yᵀ * Y) j₁ j₂ := by
      rw [Set.domRestrict_apply, Set.domRestrict_apply, hv₁, hv₂]
      simp only [PiLp.inner_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
        RCLike.inner_apply, conj_trivial, Matrix.mul_apply, Matrix.transpose_apply,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      ring
    rw [hinner, hY_gram_entry j₁ j₂]
    by_cases h12 : k₁ = k₂
    · subst h12
      have hj : j₁ = j₂ := Fin.ext rfl
      have hsub : (⟨k₁, hk₁⟩ : t) = ⟨k₁, hk₂⟩ := Subtype.ext rfl
      simp only [hj, ↓reduceIte, hsub]
      rcases hk₁ with ⟨h, hne⟩ | ⟨hge, _⟩
      · have hj₂ : j₂.1 < c₂ := h
        dsimp only [α₁, α₂]
        rw [dite_eq_left hj₂, dite_eq_left h]
        field_simp [hne]
        congr 2
      · have hnot₂ : ¬ j₂.1 < c₂ := by simp [j₂]; omega
        have hnot₁ : ¬ k₁.1 < c₂ := by omega
        dsimp only [α₁, α₂]
        rw [dite_eq_right hnot₂, dite_eq_right hnot₁, mul_one, mul_one]
    · have hj : j₁ ≠ j₂ := fun h ↦ h12 (Fin.ext (congrArg (Fin.val : Fin r₁ → ℕ) h))
      have hsub : (⟨k₁, hk₁⟩ : t) ≠ ⟨k₂, hk₂⟩ := fun h ↦ h12 (congrArg Subtype.val h)
      simp only [hj, ↓reduceIte, hsub, mul_zero]
  have hcard : Module.finrank ℝ (EuclideanSpace ℝ (Fin c₁)) = Fintype.card (Fin c₁) := by
    rw [finrank_euclideanSpace, Fintype.card_fin]
  obtain ⟨b, hb⟩ := hv_ortho.exists_orthonormalBasis_extension_of_card_eq hcard
  have hc₂_le_c₁ : c₂ ≤ c₁ := hc₂_le.trans hr₁
  let U : Matrix (Fin c₁) (Fin c₂) ℝ :=
    Matrix.of fun x i ↦ (b (Fin.castLE hc₂_le_c₁ i)).ofLp x
  have hU : Uᵀ * U = 1 := orthonormalBasis_slice_transpose_mul_self hc₂_le_c₁ b
  have hUtY : ∀ (i : Fin c₂) (j : Fin r₁),
      (Uᵀ * Y) i j = if i.1 = j.1 then c i else 0 := by
    intro i j
    by_cases hj : j.1 < c₂
    · let j' : Fin c₂ := ⟨j.1, hj⟩
      by_cases hcj : c j' = 0
      · have hcol_sq : ∑ x : Fin c₁, Y x j ^ 2 = 0 := by
          have hjj := congrFun (congrFun hY_gram j) j
          rw [Matrix.sub_apply, Matrix.one_apply_eq, hsigma_gram j j] at hjj
          simp only [↓reduceIte, hj, ↓reduceDIte] at hjj
          have hs_sq : s j' ^ 2 = 1 := by
            have h1 := hcs_sq j'
            rw [hcj, zero_pow (by norm_num), zero_add] at h1
            exact h1
          have hi_eq : (⟨j.1, hj⟩ : Fin c₂) = j' := Fin.ext rfl
          rw [hi_eq, hs_sq, sub_self, Matrix.mul_apply] at hjj
          simpa only [Matrix.transpose_apply, ← sq] using hjj
        have hYxj : ∀ x : Fin c₁, Y x j = 0 := fun x ↦ sq_eq_zero_iff.mp
          ((Finset.sum_eq_zero_iff_of_nonneg fun x' _ ↦ sq_nonneg (Y x' j)).mp
            hcol_sq x (Finset.mem_univ x))
        rw [Matrix.mul_apply]
        have hsum0 : ∑ x : Fin c₁, Uᵀ i x * Y x j = 0 :=
          Finset.sum_eq_zero fun x _ ↦ by rw [hYxj x, mul_zero]
        rw [hsum0]
        split_ifs with hij
        · exact hcj.symm.trans (congrArg c (Fin.ext hij.symm))
        · rfl
      · have hk_mem : Fin.castLE hr₁ j ∈ t := Or.inl ⟨hj, hcj⟩
        have hbk := hb (Fin.castLE hr₁ j) hk_mem
        have hv_eq : v (Fin.castLE hr₁ j) =
            (c j')⁻¹ • WithLp.toLp 2 (fun x : Fin c₁ ↦ Y x j) := by
          simp only [v, Fin.val_castLE, j.isLt, ↓reduceDIte, hj]
          rfl
        have hYcol : WithLp.toLp 2 (fun x : Fin c₁ ↦ Y x j) =
            c j' • b (Fin.castLE hr₁ j) := by
          rw [hbk, hv_eq, smul_smul, mul_inv_cancel₀ hcj, one_smul]
        rw [orthonormalBasis_slice_transpose_mul_apply hc₂_le_c₁ b Y i j, hYcol,
          inner_smul_right, orthonormal_iff_ite.mp b.orthonormal]
        by_cases hij : i.1 = j.1
        · have hcast : Fin.castLE hc₂_le_c₁ i = Fin.castLE hr₁ j := Fin.ext hij
          have hij' : j' = i := Fin.ext hij.symm
          simp [hij, hcast, hij']
        · have hcast : Fin.castLE hc₂_le_c₁ i ≠ Fin.castLE hr₁ j :=
            fun h ↦ hij (congrArg (Fin.val : Fin c₁ → ℕ) h)
          simp [hij, hcast]
    · have hge : c₂ ≤ j.1 := Nat.le_of_not_lt hj
      have hk_mem : Fin.castLE hr₁ j ∈ t := Or.inr ⟨hge, j.isLt⟩
      have hbk := hb (Fin.castLE hr₁ j) hk_mem
      have hv_eq : v (Fin.castLE hr₁ j) = WithLp.toLp 2 (fun x : Fin c₁ ↦ Y x j) := by
        simp only [v, Fin.val_castLE, j.isLt, ↓reduceDIte, hj]
      rw [orthonormalBasis_slice_transpose_mul_apply hc₂_le_c₁ b Y i j, ← hv_eq, ← hbk,
        orthonormal_iff_ite.mp b.orthonormal]
      have hij : i.1 ≠ j.1 := by omega
      have hcast : Fin.castLE hc₂_le_c₁ i ≠ Fin.castLE hr₁ j :=
        fun h ↦ hij (congrArg (Fin.val : Fin c₁ → ℕ) h)
      simp [hij, hcast]
  have hdiag_eq : Matrix.diagonal s * (Uᵀ * Y) = Matrix.diagonal c * (Vᵀ * Q₂ * W) := by
    have hVQW : Vᵀ * Q₂ * W = D.sigmaMatrix := by
      rw [Matrix.mul_assoc, hQ₂W, ← Matrix.mul_assoc, hVtV, Matrix.one_mul]
    rw [hVQW]
    ext i j
    rw [Matrix.diagonal_mul, Matrix.diagonal_mul, hUtY i j, hsigma_apply i j]
    split_ifs <;> simp [mul_comm]
  have hcomm_A : Matrix.diagonal s * Uᵀ * A₁₁ᵀ = Matrix.diagonal c * Vᵀ * A₁₂ᵀ := by
    have hmul := congrArg (fun M : Matrix (Fin c₂) (Fin r₁) ℝ ↦ M * (Wᵀ * R)) hdiag_eq
    have hlhs : (Matrix.diagonal s * (Uᵀ * Y)) * (Wᵀ * R) =
        Matrix.diagonal s * Uᵀ * A₁₁ᵀ := by
      calc (Matrix.diagonal s * (Uᵀ * (Q₁ * W))) * (Wᵀ * R)
          = Matrix.diagonal s * Uᵀ * (Q₁ * (W * Wᵀ) * R) := by
              simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal s * Uᵀ * (Q₁ * R) := by rw [hWWt, Matrix.mul_one]
        _ = Matrix.diagonal s * Uᵀ * A₁₁ᵀ := by rw [← hA₁₁_qr]
    have hrhs : (Matrix.diagonal c * (Vᵀ * Q₂ * W)) * (Wᵀ * R) =
        Matrix.diagonal c * Vᵀ * A₁₂ᵀ := by
      calc (Matrix.diagonal c * (Vᵀ * Q₂ * W)) * (Wᵀ * R)
          = Matrix.diagonal c * Vᵀ * (Q₂ * (W * Wᵀ) * R) := by
              simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal c * Vᵀ * (Q₂ * R) := by rw [hWWt, Matrix.mul_one]
        _ = Matrix.diagonal c * Vᵀ * A₁₂ᵀ := by rw [← hA₁₂_qr]
    rwa [hlhs, hrhs] at hmul
  have hann : V * Matrix.diagonal s * Uᵀ * A₁₁ᵀ +
      (1 - V * (1 + Matrix.diagonal c) * Vᵀ) * A₁₂ᵀ = 0 := by
    have hterm1 : V * Matrix.diagonal s * Uᵀ * A₁₁ᵀ =
        V * Matrix.diagonal c * Vᵀ * A₁₂ᵀ := by
      calc V * Matrix.diagonal s * Uᵀ * A₁₁ᵀ
          = V * (Matrix.diagonal s * Uᵀ * A₁₁ᵀ) := by simp only [Matrix.mul_assoc]
        _ = V * (Matrix.diagonal c * Vᵀ * A₁₂ᵀ) := by rw [hcomm_A]
        _ = V * Matrix.diagonal c * Vᵀ * A₁₂ᵀ := by simp only [Matrix.mul_assoc]
    have hterm2 : (1 - V * (1 + Matrix.diagonal c) * Vᵀ) * A₁₂ᵀ =
        -(V * Matrix.diagonal c * Vᵀ * A₁₂ᵀ) := by
      calc (1 - V * (1 + Matrix.diagonal c) * Vᵀ) * A₁₂ᵀ
          = A₁₂ᵀ - (V * (1 + Matrix.diagonal c) * Vᵀ) * A₁₂ᵀ := by
              rw [Matrix.sub_mul, Matrix.one_mul]
        _ = A₁₂ᵀ - ((V * Vᵀ) * A₁₂ᵀ + V * Matrix.diagonal c * Vᵀ * A₁₂ᵀ) := by
              simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.mul_assoc]
        _ = A₁₂ᵀ - (A₁₂ᵀ + V * Matrix.diagonal c * Vᵀ * A₁₂ᵀ) := by
              rw [hVVt, Matrix.one_mul]
        _ = -(V * Matrix.diagonal c * Vᵀ * A₁₂ᵀ) := by abel
    rw [hterm1, hterm2, add_neg_cancel]
  exact cast_cosineSine_factors (finCongr (min_eq_right hc₂_le))
    hU hVtV hc_nonneg hs_nonneg hcs_sq hann

private lemma exists_cosineSine_rightAnnihilator_factors {r₁ c₁ c₂ : ℕ}
    (hr₁ : r₁ ≤ c₁)
    (A₁₁ : Matrix (Fin r₁) (Fin c₁) ℝ) (A₁₂ : Matrix (Fin r₁) (Fin c₂) ℝ) :
    let r := min r₁ c₂
    ∃ (U : Matrix (Fin c₁) (Fin r) ℝ) (V : Matrix (Fin c₂) (Fin r) ℝ) (c s : Fin r → ℝ),
      Uᵀ * U = 1 ∧ Vᵀ * V = 1 ∧
      (∀ i, 0 ≤ c i) ∧ (∀ i, 0 ≤ s i) ∧ (∀ i, c i ^ 2 + s i ^ 2 = 1) ∧
      V * Matrix.diagonal s * Uᵀ * A₁₁ᵀ +
        (1 - V * (1 + Matrix.diagonal c) * Vᵀ) * A₁₂ᵀ = 0 := by
  by_cases hr₂ : r₁ ≤ c₂
  · obtain ⟨U₀, V₀, c₀, s₀, X, hU₀, hV₀, hc₀, hs₀, hcs₀, hA₁₁t, hA₁₂t⟩ :=
      exists_cosineSineBlockFactors hr₁ hr₂ A₁₁ᵀ A₁₂ᵀ
    have hann₀ : V₀ * Matrix.diagonal s₀ * U₀ᵀ * A₁₁ᵀ +
        (1 - V₀ * (1 + Matrix.diagonal c₀) * V₀ᵀ) * A₁₂ᵀ = 0 := by
      have h := (cosineSine_blockHouseholder_annihilate_left
        (0 : Matrix (Fin c₁) (Fin 0) ℝ) (0 : Matrix (Fin c₂) (Fin 0) ℝ)
        hU₀ hV₀ hcs₀ hA₁₁t hA₁₂t).1
      rwa [blockHouseholder_def, Matrix.fromBlocks_multiply, Matrix.toBlocks_fromBlocks₂₁] at h
    exact cast_cosineSine_factors (finCongr (min_eq_left hr₂))
      hU₀ hV₀ hc₀ hs₀ hcs₀ hann₀
  · exact exists_cosineSine_rightAnnihilator_of_lt hr₁ (Nat.lt_of_not_ge hr₂) A₁₁ A₁₂

/-- Unconditional existence of a symmetric involutory orthogonal block Householder right
annihilator for any upper row blocks `A₁₁ : Matrix (Fin r₁) (Fin c₁) ℝ` and
`A₁₂ : Matrix (Fin r₁) (Fin c₂) ℝ` with `r₁ ≤ c₁` (using inner dimension `r = min r₁ c₂`),
annihilating the `(1, 2)` block independently of the lower blocks `A₂₁, A₂₂`. -/
theorem exists_blockHouseholder_rightAnnihilator {r₁ c₁ c₂ : ℕ}
    (hr₁ : r₁ ≤ c₁)
    (A₁₁ : Matrix (Fin r₁) (Fin c₁) ℝ) (A₁₂ : Matrix (Fin r₁) (Fin c₂) ℝ) :
    let r := min r₁ c₂
    ∃ H : Matrix (Fin c₁ ⊕ Fin c₂) (Fin c₁ ⊕ Fin c₂) ℝ,
      (∃ (U : Matrix (Fin c₁) (Fin r) ℝ) (V : Matrix (Fin c₂) (Fin r) ℝ)
        (c s : Fin r → ℝ),
        Uᵀ * U = 1 ∧ Vᵀ * V = 1 ∧
        (∀ i, 0 ≤ c i) ∧ (∀ i, 0 ≤ s i) ∧ (∀ i, c i ^ 2 + s i ^ 2 = 1) ∧
        H = blockHouseholder U V (Matrix.diagonal c) (Matrix.diagonal s)) ∧
      H.IsSymm ∧ H * H = 1 ∧ H ∈ Matrix.orthogonalGroup (Fin c₁ ⊕ Fin c₂) ℝ ∧
      ∀ {r₂ : ℕ} (A₂₁ : Matrix (Fin r₂) (Fin c₁) ℝ) (A₂₂ : Matrix (Fin r₂) (Fin c₂) ℝ),
        (Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂ * H).toBlocks₁₂ = 0 := by
  intro r
  obtain ⟨U, V, c, s, hU, hV, hc_nonneg, hs_nonneg, hcs_sq, hann_eq⟩ :=
    exists_cosineSine_rightAnnihilator_factors hr₁ A₁₁ A₁₂
  let H := blockHouseholder U V (Matrix.diagonal c) (Matrix.diagonal s)
  have hH_symm : H.IsSymm := isSymm_blockHouseholder_diagonal U V c s
  have hH_sq : H * H = 1 := blockHouseholder_diagonal_mul_self hU hV hcs_sq
  have hH_orth : H ∈ Matrix.orthogonalGroup (Fin c₁ ⊕ Fin c₂) ℝ :=
    blockHouseholder_diagonal_mem_orthogonalGroup hU hV hcs_sq
  refine ⟨H, ⟨U, V, c, s, hU, hV, hc_nonneg, hs_nonneg, hcs_sq, rfl⟩,
    hH_symm, hH_sq, hH_orth, fun {r₂} A₂₁ A₂₂ ↦ ?_⟩
  have hann : (H * Matrix.fromBlocks A₁₁ᵀ A₂₁ᵀ A₁₂ᵀ A₂₂ᵀ).toBlocks₂₁ = 0 := by
    rw [show H = blockHouseholder U V (Matrix.diagonal c) (Matrix.diagonal s) from rfl,
      blockHouseholder_def, Matrix.fromBlocks_multiply, Matrix.toBlocks_fromBlocks₂₁]
    exact hann_eq
  have htr : ((Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂ * H).toBlocks₁₂)ᵀ =
      (H * Matrix.fromBlocks A₁₁ᵀ A₂₁ᵀ A₁₂ᵀ A₂₂ᵀ).toBlocks₂₁ := by
    have hsub : ((Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂ * H).toBlocks₁₂)ᵀ =
        ((Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂ * H)ᵀ).toBlocks₂₁ := by ext j i; rfl
    rw [hsub, Matrix.transpose_mul, hH_symm.eq, Matrix.fromBlocks_transpose]
  have hzero_t : ((Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂ * H).toBlocks₁₂)ᵀ = 0 := by
    rw [htr]; exact hann
  simpa only [Matrix.transpose_transpose, Matrix.transpose_zero] using
    congrArg Matrix.transpose hzero_t

/-- Unconditional right `(1, 2)`-block annihilation via a generalized block Householder matrix
whenever `r₁ ≤ c₁` (with inner dimension `r = min r₁ c₂`). -/
theorem exists_blockHouseholder_annihilate_upperRight {r₁ r₂ c₁ c₂ : ℕ}
    (hr₁ : r₁ ≤ c₁)
    (A₁₁ : Matrix (Fin r₁) (Fin c₁) ℝ) (A₁₂ : Matrix (Fin r₁) (Fin c₂) ℝ)
    (A₂₁ : Matrix (Fin r₂) (Fin c₁) ℝ) (A₂₂ : Matrix (Fin r₂) (Fin c₂) ℝ) :
    let r := min r₁ c₂
    ∃ (U : Matrix (Fin c₁) (Fin r) ℝ) (V : Matrix (Fin c₂) (Fin r) ℝ)
      (c s : Fin r → ℝ),
      Uᵀ * U = 1 ∧ Vᵀ * V = 1 ∧
      (∀ i, 0 ≤ c i) ∧ (∀ i, 0 ≤ s i) ∧ (∀ i, c i ^ 2 + s i ^ 2 = 1) ∧
      (blockHouseholder U V (Matrix.diagonal c) (Matrix.diagonal s)).IsSymm ∧
      blockHouseholder U V (Matrix.diagonal c) (Matrix.diagonal s) *
        blockHouseholder U V (Matrix.diagonal c) (Matrix.diagonal s) = 1 ∧
      blockHouseholder U V (Matrix.diagonal c) (Matrix.diagonal s) ∈
        Matrix.orthogonalGroup (Fin c₁ ⊕ Fin c₂) ℝ ∧
      (Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂ *
        blockHouseholder U V (Matrix.diagonal c) (Matrix.diagonal s)).toBlocks₁₂ = 0 := by
  obtain ⟨H, ⟨U, V, c, s, hU, hV, hc, hs, hcs, rfl⟩, hsymm, hsq, horth, hann⟩ :=
    exists_blockHouseholder_rightAnnihilator hr₁ A₁₁ A₁₂
  exact ⟨U, V, c, s, hU, hV, hc, hs, hcs, hsymm, hsq, horth, hann A₂₁ A₂₂⟩

end CosineSineAnnihilation

/-! ### 2. Damped `1 / k` Off-Diagonal Block Householder Transformation -/

section DampedBlockHouseholder

open scoped Matrix.Norms.L2Operator in
private lemma l2_opNorm_toBlocks₂₂_le_one {c₁ c₂ : ℕ}
    {H : Matrix (Fin c₁ ⊕ Fin c₂) (Fin c₁ ⊕ Fin c₂) ℝ}
    (hH : H ∈ Matrix.orthogonalGroup (Fin c₁ ⊕ Fin c₂) ℝ) :
    ‖H.toBlocks₂₂‖ ≤ 1 := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ ?_
  rw [one_mul]
  refine le_of_sq_le_sq ?_ (norm_nonneg y)
  have hHtH : Hᵀ * H = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin c₁ ⊕ Fin c₂) ℝ).mp hH
  let z : EuclideanSpace ℝ (Fin c₁ ⊕ Fin c₂) :=
    WithLp.toLp 2 (Sum.elim (0 : Fin c₁ → ℝ) y.ofLp)
  have hHz_norm : ‖H.toEuclideanLin z‖ ^ 2 = ‖y‖ ^ 2 := by
    have hinner : ‖H.toEuclideanLin z‖ ^ 2 = ‖z‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
        PiLp.inner_apply, PiLp.inner_apply]
      simp only [Matrix.toEuclideanLin, RCLike.inner_apply, conj_trivial]
      calc ∑ i : Fin c₁ ⊕ Fin c₂,
            (∑ j : Fin c₁ ⊕ Fin c₂, H i j * z.ofLp j) *
              (∑ k : Fin c₁ ⊕ Fin c₂, H i k * z.ofLp k)
          = ∑ j : Fin c₁ ⊕ Fin c₂, ∑ k : Fin c₁ ⊕ Fin c₂,
              z.ofLp j * ((Hᵀ * H) j k * z.ofLp k) := by
            simp only [Finset.sum_mul, Finset.mul_sum, Matrix.mul_apply, Matrix.transpose_apply]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
            ring
        _ = ∑ j : Fin c₁ ⊕ Fin c₂, z.ofLp j * z.ofLp j := by
            rw [hHtH]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            simp [Matrix.one_apply]
    have hz_norm : ‖z‖ ^ 2 = ‖y‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
      simp [z]
    exact hinner.trans hz_norm
  have hle : ‖H.toBlocks₂₂.toEuclideanLin y‖ ^ 2 ≤ ‖H.toEuclideanLin z‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
    have hinr : ∑ j : Fin c₂, ‖(H.toEuclideanLin z).ofLp (Sum.inr j)‖ ^ 2 =
        ∑ j : Fin c₂, ‖(H.toBlocks₂₂.toEuclideanLin y).ofLp j‖ ^ 2 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hentry : (H.toEuclideanLin z).ofLp (Sum.inr j) =
          (H.toBlocks₂₂.toEuclideanLin y).ofLp j := by
        simp only [Matrix.toEuclideanLin, Matrix.toLpLin_toLp, Matrix.toLin'_apply,
          Matrix.mulVec, dotProduct, Fintype.sum_sum_type, z, Sum.elim_inl, Pi.zero_apply,
          mul_zero, Finset.sum_const_zero, zero_add, Sum.elim_inr]
        rfl
      rw [hentry]
    rw [hinr]
    exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  exact hle.trans_eq hHz_norm

open scoped Matrix.Norms.L2Operator in
private lemma nuclearNorm_mul_toBlocks₂₂_le {m c₁ c₂ : ℕ}
    (A₁₂ : Matrix (Fin m) (Fin c₂) ℝ)
    {H : Matrix (Fin c₁ ⊕ Fin c₂) (Fin c₁ ⊕ Fin c₂) ℝ}
    (hH : H ∈ Matrix.orthogonalGroup (Fin c₁ ⊕ Fin c₂) ℝ) :
    Matrix.nuclearNorm (A₁₂ * H.toBlocks₂₂) ≤ Matrix.nuclearNorm A₁₂ := by
  obtain ⟨G, hG_norm, hG_tr⟩ := Matrix.exists_polar_factor_trace_eq (A₁₂ * H.toBlocks₂₂)
  have htr_eq : ((G * H.toBlocks₂₂ᵀ)ᵀ * A₁₂).trace = Matrix.nuclearNorm (A₁₂ * H.toBlocks₂₂) := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
      Matrix.trace_mul_comm, Matrix.mul_assoc Gᵀ A₁₂ H.toBlocks₂₂, hG_tr]
  have hop_mul : ‖G * H.toBlocks₂₂ᵀ‖ ≤ ‖G‖ * ‖H.toBlocks₂₂ᵀ‖ := by
    rw [Matrix.l2_opNorm_def, Matrix.l2_opNorm_def, Matrix.l2_opNorm_def]
    have hcomp : ((Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap)
        (G * H.toBlocks₂₂ᵀ)) =
        ((Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) G).comp
          ((Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) H.toBlocks₂₂ᵀ) := by
      ext x i
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul (q := 2) (r := 2)]
    rw [hcomp]
    exact ContinuousLinearMap.opNorm_comp_le _ _
  have hop_t : ‖H.toBlocks₂₂ᵀ‖ = ‖H.toBlocks₂₂‖ := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.l2_opNorm_conjTranspose H.toBlocks₂₂
  have hop_le : ‖G * H.toBlocks₂₂ᵀ‖ ≤ 1 := by
    calc ‖G * H.toBlocks₂₂ᵀ‖
        ≤ ‖G‖ * ‖H.toBlocks₂₂ᵀ‖ := hop_mul
      _ = ‖G‖ * ‖H.toBlocks₂₂‖ := by rw [hop_t]
      _ ≤ 1 * 1 := mul_le_mul hG_norm (l2_opNorm_toBlocks₂₂_le_one hH) (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  calc Matrix.nuclearNorm (A₁₂ * H.toBlocks₂₂)
      = ((G * H.toBlocks₂₂ᵀ)ᵀ * A₁₂).trace := htr_eq.symm
    _ ≤ |((G * H.toBlocks₂₂ᵀ)ᵀ * A₁₂).trace| := le_abs_self _
    _ ≤ ‖G * H.toBlocks₂₂ᵀ‖ * Matrix.nuclearNorm A₁₂ :=
        Matrix.abs_trace_transpose_mul_le_opNorm_mul_nuclearNorm (G * H.toBlocks₂₂ᵀ) A₁₂
    _ ≤ 1 * Matrix.nuclearNorm A₁₂ :=
        mul_le_mul_of_nonneg_right hop_le (Matrix.nuclearNorm_nonneg A₁₂)
    _ = Matrix.nuclearNorm A₁₂ := one_mul _

/-- Generalized block Householder right annihilator constructed from `(A₁₁, (1 / (k : ℝ)) • A₁₂)`
for `m ≤ c₁` and `k : ℕ`. -/
noncomputable def dampedBlockHouseholder {m c₁ c₂ : ℕ} (hm₁ : m ≤ c₁)
    (k : ℕ) (A₁₁ : Matrix (Fin m) (Fin c₁) ℝ) (A₁₂ : Matrix (Fin m) (Fin c₂) ℝ) :
    Matrix (Fin c₁ ⊕ Fin c₂) (Fin c₁ ⊕ Fin c₂) ℝ :=
  (exists_blockHouseholder_rightAnnihilator hm₁ A₁₁ ((1 / (k : ℝ)) • A₁₂)).choose

/-- Definitional expansion of `Papers.«arxiv-0804.4305».dampedBlockHouseholder`. -/
theorem dampedBlockHouseholder_def {m c₁ c₂ : ℕ} (hm₁ : m ≤ c₁)
    (k : ℕ) (A₁₁ : Matrix (Fin m) (Fin c₁) ℝ) (A₁₂ : Matrix (Fin m) (Fin c₂) ℝ) :
    dampedBlockHouseholder hm₁ k A₁₁ A₁₂ =
      (exists_blockHouseholder_rightAnnihilator hm₁ A₁₁
        ((1 / (k : ℝ)) • A₁₂)).choose := by rfl

/-- `dampedBlockHouseholder` is symmetric. -/
theorem dampedBlockHouseholder_isSymm {m c₁ c₂ : ℕ} (hm₁ : m ≤ c₁)
    (k : ℕ) (A₁₁ : Matrix (Fin m) (Fin c₁) ℝ) (A₁₂ : Matrix (Fin m) (Fin c₂) ℝ) :
    (dampedBlockHouseholder hm₁ k A₁₁ A₁₂).IsSymm :=
  (exists_blockHouseholder_rightAnnihilator hm₁ A₁₁
    ((1 / (k : ℝ)) • A₁₂)).choose_spec.2.1

/-- `dampedBlockHouseholder` is involutory (`H * H = 1`). -/
theorem dampedBlockHouseholder_mul_self {m c₁ c₂ : ℕ} (hm₁ : m ≤ c₁)
    (k : ℕ) (A₁₁ : Matrix (Fin m) (Fin c₁) ℝ) (A₁₂ : Matrix (Fin m) (Fin c₂) ℝ) :
    dampedBlockHouseholder hm₁ k A₁₁ A₁₂ * dampedBlockHouseholder hm₁ k A₁₁ A₁₂ = 1 :=
  (exists_blockHouseholder_rightAnnihilator hm₁ A₁₁
    ((1 / (k : ℝ)) • A₁₂)).choose_spec.2.2.1

/-- `dampedBlockHouseholder` belongs to `orthogonalGroup (Fin c₁ ⊕ Fin c₂) ℝ`. -/
theorem dampedBlockHouseholder_mem_orthogonalGroup {m c₁ c₂ : ℕ} (hm₁ : m ≤ c₁)
    (k : ℕ) (A₁₁ : Matrix (Fin m) (Fin c₁) ℝ) (A₁₂ : Matrix (Fin m) (Fin c₂) ℝ) :
    dampedBlockHouseholder hm₁ k A₁₁ A₁₂ ∈
      Matrix.orthogonalGroup (Fin c₁ ⊕ Fin c₂) ℝ :=
  (exists_blockHouseholder_rightAnnihilator hm₁ A₁₁
    ((1 / (k : ℝ)) • A₁₂)).choose_spec.2.2.2.1

/-- `dampedBlockHouseholder` annihilates the `(1, 2)` block of the damped block matrix
`fromBlocks A₁₁ ((1 / (k : ℝ)) • A₁₂) A₂₁ A₂₂`. -/
theorem dampedBlockHouseholder_annihilate_damped {m r₂ c₁ c₂ : ℕ}
    (hm₁ : m ≤ c₁) (k : ℕ)
    (A₁₁ : Matrix (Fin m) (Fin c₁) ℝ) (A₁₂ : Matrix (Fin m) (Fin c₂) ℝ)
    (A₂₁ : Matrix (Fin r₂) (Fin c₁) ℝ) (A₂₂ : Matrix (Fin r₂) (Fin c₂) ℝ) :
    (Matrix.fromBlocks A₁₁ ((1 / (k : ℝ)) • A₁₂) A₂₁ A₂₂ *
      dampedBlockHouseholder hm₁ k A₁₁ A₁₂).toBlocks₁₂ = 0 :=
  (exists_blockHouseholder_rightAnnihilator hm₁ A₁₁
    ((1 / (k : ℝ)) • A₁₂)).choose_spec.2.2.2.2 A₂₁ A₂₂

private lemma dampedBlockHouseholder_mul_toBlocks₁₂_eq_neg {m c₁ c₂ : ℕ}
    (hm₁ : m ≤ c₁) (k : ℕ)
    (A₁₁ : Matrix (Fin m) (Fin c₁) ℝ) (A₁₂ : Matrix (Fin m) (Fin c₂) ℝ) :
    let H := dampedBlockHouseholder hm₁ k A₁₁ A₁₂
    A₁₁ * H.toBlocks₁₂ = -((1 / (k : ℝ)) • (A₁₂ * H.toBlocks₂₂)) := by
  intro H
  have h : (Matrix.fromBlocks A₁₁ ((1 / (k : ℝ)) • A₁₂)
      (0 : Matrix (Fin 0) (Fin c₁) ℝ) 0 * H).toBlocks₁₂ = 0 :=
    dampedBlockHouseholder_annihilate_damped hm₁ k A₁₁ A₁₂
      (0 : Matrix (Fin 0) (Fin c₁) ℝ) 0
  rw [← Matrix.fromBlocks_toBlocks H, Matrix.fromBlocks_multiply,
    Matrix.toBlocks_fromBlocks₁₂, Matrix.smul_mul] at h
  exact eq_neg_of_add_eq_zero_left h

/-- Action of `dampedBlockHouseholder` on the `(1, 2)` block of the undamped matrix
`fromBlocks A₁₁ A₁₂ A₂₁ A₂₂` when `1 ≤ k`:
`(M * H_damp).toBlocks₁₂ = (1 - (k : ℝ)) • (A₁₁ * H_damp.toBlocks₁₂)`. -/
theorem dampedBlockHouseholder_toBlocks₁₂_eq {m r₂ c₁ c₂ : ℕ}
    (hm₁ : m ≤ c₁) {k : ℕ} (hk : 1 ≤ k)
    (A₁₁ : Matrix (Fin m) (Fin c₁) ℝ) (A₁₂ : Matrix (Fin m) (Fin c₂) ℝ)
    (A₂₁ : Matrix (Fin r₂) (Fin c₁) ℝ) (A₂₂ : Matrix (Fin r₂) (Fin c₂) ℝ) :
    let H := dampedBlockHouseholder hm₁ k A₁₁ A₁₂
    (Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂ * H).toBlocks₁₂ =
      (1 - (k : ℝ)) • (A₁₁ * H.toBlocks₁₂) := by
  intro H
  have hk_ne : (k : ℝ) ≠ 0 := by positivity
  have hA₁₂ : A₁₂ * H.toBlocks₂₂ = -((k : ℝ) • (A₁₁ * H.toBlocks₁₂)) := by
    rw [dampedBlockHouseholder_mul_toBlocks₁₂_eq_neg hm₁ k A₁₁ A₁₂, smul_neg, smul_smul,
      mul_one_div_cancel hk_ne, one_smul, neg_neg]
  calc (Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂ * H).toBlocks₁₂
      = A₁₁ * H.toBlocks₁₂ + A₁₂ * H.toBlocks₂₂ := by
        conv_lhs => rw [← Matrix.fromBlocks_toBlocks H]
        rw [Matrix.fromBlocks_multiply, Matrix.toBlocks_fromBlocks₁₂]
    _ = A₁₁ * H.toBlocks₁₂ + -((k : ℝ) • (A₁₁ * H.toBlocks₁₂)) := by rw [hA₁₂]
    _ = (1 - (k : ℝ)) • (A₁₁ * H.toBlocks₁₂) := by
        rw [sub_smul, one_smul, sub_eq_add_neg]

/-- Action of `dampedBlockHouseholder` on the `(1, 2)` block of the undamped matrix
`fromBlocks A₁₁ A₁₂ A₂₁ A₂₂` expressed in terms of `A₁₂ * H.toBlocks₂₂` when `1 ≤ k`:
`(M * H_damp).toBlocks₁₂ = (1 - 1 / (k : ℝ)) • (A₁₂ * H_damp.toBlocks₂₂)`. -/
theorem dampedBlockHouseholder_undamped_toBlocks₁₂_eq {m r₂ c₁ c₂ : ℕ}
    (hm₁ : m ≤ c₁) {k : ℕ} (hk : 1 ≤ k)
    (A₁₁ : Matrix (Fin m) (Fin c₁) ℝ) (A₁₂ : Matrix (Fin m) (Fin c₂) ℝ)
    (A₂₁ : Matrix (Fin r₂) (Fin c₁) ℝ) (A₂₂ : Matrix (Fin r₂) (Fin c₂) ℝ) :
    let H := dampedBlockHouseholder hm₁ k A₁₁ A₁₂
    (Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂ * H).toBlocks₁₂ =
      (1 - 1 / (k : ℝ)) • (A₁₂ * H.toBlocks₂₂) := by
  intro H
  have hk_ne : (k : ℝ) ≠ 0 := by positivity
  calc (Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂ * H).toBlocks₁₂
      = (1 - (k : ℝ)) • (A₁₁ * H.toBlocks₁₂) :=
        dampedBlockHouseholder_toBlocks₁₂_eq hm₁ hk A₁₁ A₁₂ A₂₁ A₂₂
    _ = (1 - (k : ℝ)) • (-((1 / (k : ℝ)) • (A₁₂ * H.toBlocks₂₂))) := by
        rw [dampedBlockHouseholder_mul_toBlocks₁₂_eq_neg hm₁ k A₁₁ A₁₂]
    _ = (-((1 - (k : ℝ)) * (1 / (k : ℝ)))) • (A₁₂ * H.toBlocks₂₂) := by
        rw [smul_neg, smul_smul, ← neg_smul]
    _ = (1 - 1 / (k : ℝ)) • (A₁₂ * H.toBlocks₂₂) := by
        congr 1; field_simp [hk_ne]; ring

/-- Nuclear-norm damping bound: for `1 ≤ k` and `H = dampedBlockHouseholder hm₁ k A₁₁ A₁₂`,
`Matrix.nuclearNorm (A₁₁ * H.toBlocks₁₂) ≤ (1 / (k : ℝ)) * Matrix.nuclearNorm A₁₂`. -/
theorem dampedBlockHouseholder_nuclearNorm_mul_le {m c₁ c₂ : ℕ}
    (hm₁ : m ≤ c₁) {k : ℕ} (hk : 1 ≤ k)
    (A₁₁ : Matrix (Fin m) (Fin c₁) ℝ) (A₁₂ : Matrix (Fin m) (Fin c₂) ℝ) :
    let H := dampedBlockHouseholder hm₁ k A₁₁ A₁₂
    Matrix.nuclearNorm (A₁₁ * H.toBlocks₁₂) ≤ (1 / (k : ℝ)) * Matrix.nuclearNorm A₁₂ := by
  intro H
  have hk_pos : (0 : ℝ) < 1 / (k : ℝ) := by positivity
  rw [dampedBlockHouseholder_mul_toBlocks₁₂_eq_neg hm₁ k A₁₁ A₁₂,
    Matrix.nuclearNorm_neg, Matrix.nuclearNorm_smul, abs_of_pos hk_pos]
  exact mul_le_mul_of_nonneg_left
    (nuclearNorm_mul_toBlocks₂₂_le A₁₂ (dampedBlockHouseholder_mem_orthogonalGroup hm₁ k A₁₁ A₁₂))
    hk_pos.le

/-- At `k = 1`, `dampedBlockHouseholder` reduces to exact `(1, 2)`-block annihilation of
`fromBlocks A₁₁ A₁₂ A₂₁ A₂₂`. -/
theorem dampedBlockHouseholder_annihilate_one {m r₂ c₁ c₂ : ℕ}
    (hm₁ : m ≤ c₁)
    (A₁₁ : Matrix (Fin m) (Fin c₁) ℝ) (A₁₂ : Matrix (Fin m) (Fin c₂) ℝ)
    (A₂₁ : Matrix (Fin r₂) (Fin c₁) ℝ) (A₂₂ : Matrix (Fin r₂) (Fin c₂) ℝ) :
    (Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂ *
      dampedBlockHouseholder hm₁ 1 A₁₁ A₁₂).toBlocks₁₂ = 0 := by
  have h := dampedBlockHouseholder_toBlocks₁₂_eq hm₁ (le_refl 1) A₁₁ A₁₂ A₂₁ A₂₂
  simpa using h

end DampedBlockHouseholder

end Papers.arxiv_0804_4305
