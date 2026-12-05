module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chao Wang, Yijia Fan, Ioannis Krikidis,
   John S. Thompson, H. Vincent Poor, "Superposition-Coded Concurrent Decode-and-Forward
   Relaying", arXiv:0804.4701 (v1), https://arxiv.org/abs/0804.4701v1. Original paper copyright
   (c) 2008 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef
public import PaperLib.LinearAlgebra.Matrix.Adjugate

import TauCeti.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Spectral, Cauchy–Binet, and Block-Triangular Matrix Bounds

This module proves, under standard Lean axioms, the spectral determinant bounds,
Cauchy–Binet block-triangular minor lower bounds, and parity-alternating row-block selections
used in the outage and diversity-multiplexing analysis of superposition-coded concurrent
decode-and-forward relaying.

## Main declarations

* `Papers.arxiv_0804_4701.det_one_add_smul_conjTranspose_mul_self_eq_prod`,
  `Papers.arxiv_0804_4701.det_one_add_smul_conjTranspose_mul_self_im_eq_zero`,
  `Papers.arxiv_0804_4701.one_le_det_one_add_smul_conjTranspose_mul_self_re`,
  `Papers.arxiv_0804_4701.det_conjTranspose_mul_self_nonneg_re`,
  `Papers.arxiv_0804_4701.det_conjTranspose_mul_self_im_eq_zero`,
  `Papers.arxiv_0804_4701.pow_card_mul_det_gram_le_det_one_add_re`, and
  `Papers.arxiv_0804_4701.det_one_add_smul_gram_col_eq`: spectral determinant identities and
  monotonicity bounds for `1 + ρ • (Hᴴ * H)` and `Hᴴ * H`.
* `Papers.arxiv_0804_4701.rowTupleEmb`, `Papers.arxiv_0804_4701.rowTupleEmb_def`,
  `Papers.arxiv_0804_4701.rowTupleEmb_apply`,
  `Papers.arxiv_0804_4701.rowTupleEmb_injective`,
  `Papers.arxiv_0804_4701.det_conjTranspose_mul_self_re_eq_sum`,
  `Papers.arxiv_0804_4701.prod_blockNormSq_le_det_gram_re_of_upperTriangular`, and
  `Papers.arxiv_0804_4701.prod_blockNormSq_le_det_gram_re_of_lowerTriangular`: Cauchy–Binet
  minor expansion of `((Hᴴ * H).det).re` and block-triangular product lower bounds.
* `Papers.arxiv_0804_4701.rowBlock0`, `Papers.arxiv_0804_4701.rowBlock0_def`,
  `Papers.arxiv_0804_4701.rowBlock0_val`, `Papers.arxiv_0804_4701.rowBlock0_strict_lower`,
  `Papers.arxiv_0804_4701.isRunStart`, `Papers.arxiv_0804_4701.isRunStart_def`,
  `Papers.arxiv_0804_4701.rowBlockParity`, `Papers.arxiv_0804_4701.rowBlockParity_def`,
  `Papers.arxiv_0804_4701.rowBlockParity_mem`, `Papers.arxiv_0804_4701.rowBlockParity_ge_one`,
  `Papers.arxiv_0804_4701.add_two_lt_rowBlockParity_of_lt`,
  `Papers.arxiv_0804_4701.strictMono_rowBlockParity`,
  `Papers.arxiv_0804_4701.rowBlockParityEmb`,
  `Papers.arxiv_0804_4701.rowBlockParityEmb_def`,
  `Papers.arxiv_0804_4701.rowBlockParityEmb_apply`,
  `Papers.arxiv_0804_4701.card_filter_rowBlockParity_ge`,
  `Papers.arxiv_0804_4701.pow_mul_pow_le_max_sq`, and
  `Papers.arxiv_0804_4701.rowBlock_matrixBounds_witness`: combinatorial row-block selections,
  at-least-half parity count lower bound, exponent balancing inequality, and concrete witness.
-/

@[expose] public section

namespace Papers.arxiv_0804_4701

open scoped Matrix

/-! ### Spectral determinant inequalities -/

section SpectralBounds

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- Eigenvalue product expansion for `det (1 + ρ • (Hᴴ * H))` over `ℂ`. -/
theorem det_one_add_smul_conjTranspose_mul_self_eq_prod (H : Matrix ι κ ℂ) (ρ : ℝ) :
    (1 + (ρ : ℂ) • (Hᴴ * H)).det =
      ∏ j : κ, ((1 + ρ * (Matrix.isHermitian_conjTranspose_mul_self H).eigenvalues j : ℝ) :
        ℂ) := by
  have hsub : 1 + (ρ : ℂ) • (Hᴴ * H) = 1 - (-(ρ : ℂ)) • (Hᴴ * H) := by
    rw [neg_smul, sub_neg_eq_add]
  rw [hsub, (Matrix.isHermitian_conjTranspose_mul_self H).det_one_sub_smul (-(ρ : ℂ))]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  simp only [Complex.coe_algebraMap]
  push_cast
  ring

/-- The determinant of `1 + ρ • (Hᴴ * H)` has zero imaginary part for real `ρ`. -/
theorem det_one_add_smul_conjTranspose_mul_self_im_eq_zero (H : Matrix ι κ ℂ) (ρ : ℝ) :
    ((1 + (ρ : ℂ) • (Hᴴ * H)).det).im = 0 := by
  rw [det_one_add_smul_conjTranspose_mul_self_eq_prod, ← Complex.ofReal_prod, Complex.ofReal_im]

/-- For `0 ≤ ρ`, the real part of `det (1 + ρ • (Hᴴ * H))` is at least `1`. -/
theorem one_le_det_one_add_smul_conjTranspose_mul_self_re (H : Matrix ι κ ℂ) {ρ : ℝ}
    (hρ : 0 ≤ ρ) :
    1 ≤ ((1 + (ρ : ℂ) • (Hᴴ * H)).det).re := by
  rw [det_one_add_smul_conjTranspose_mul_self_eq_prod, ← Complex.ofReal_prod, Complex.ofReal_re]
  refine Finset.one_le_prod₀ fun j _ ↦ ?_
  have heig : 0 ≤ (Matrix.isHermitian_conjTranspose_mul_self H).eigenvalues j :=
    Matrix.eigenvalues_conjTranspose_mul_self_nonneg H j
  linarith [mul_nonneg hρ heig]

/-- The determinant of the Gram matrix `Hᴴ * H` has non-negative real part. -/
theorem det_conjTranspose_mul_self_nonneg_re (H : Matrix ι κ ℂ) :
    0 ≤ ((Hᴴ * H).det).re := by
  rw [(Matrix.isHermitian_conjTranspose_mul_self H).det_eq_prod_eigenvalues]
  simp only [Complex.coe_algebraMap]
  rw [← Complex.ofReal_prod, Complex.ofReal_re]
  exact Finset.prod_nonneg fun j _ ↦ Matrix.eigenvalues_conjTranspose_mul_self_nonneg H j

/-- The determinant of the Gram matrix `Hᴴ * H` has zero imaginary part. -/
theorem det_conjTranspose_mul_self_im_eq_zero (H : Matrix ι κ ℂ) :
    ((Hᴴ * H).det).im = 0 := by
  rw [(Matrix.isHermitian_conjTranspose_mul_self H).det_eq_prod_eigenvalues]
  simp only [Complex.coe_algebraMap]
  rw [← Complex.ofReal_prod, Complex.ofReal_im]

/-- For `0 ≤ ρ`, `ρ ^ |κ| * Re det(Hᴴ * H) ≤ Re det(1 + ρ • (Hᴴ * H))`. -/
theorem pow_card_mul_det_gram_le_det_one_add_re (H : Matrix ι κ ℂ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ρ ^ Fintype.card κ * ((Hᴴ * H).det).re ≤ ((1 + (ρ : ℂ) • (Hᴴ * H)).det).re := by
  rw [(Matrix.isHermitian_conjTranspose_mul_self H).det_eq_prod_eigenvalues,
    det_one_add_smul_conjTranspose_mul_self_eq_prod]
  simp only [Complex.coe_algebraMap]
  rw [← Complex.ofReal_prod, Complex.ofReal_re, ← Complex.ofReal_prod, Complex.ofReal_re,
    ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun j _ ↦ ?_) (fun j _ ↦ ?_)
  · exact mul_nonneg hρ (Matrix.eigenvalues_conjTranspose_mul_self_nonneg H j)
  · linarith

/-- Explicit formula for `Re det(1 + ρ • (vᴴ * v))` when `v` has a single column. -/
theorem det_one_add_smul_gram_col_eq (v : Matrix ι (Fin 1) ℂ) (ρ : ℝ) :
    ((1 + (ρ : ℂ) • (vᴴ * v)).det).re = 1 + ρ * ∑ i : ι, ‖v i 0‖ ^ 2 := by
  rw [Matrix.det_fin_one, Matrix.add_apply, Matrix.one_apply_eq, Matrix.smul_apply,
    Matrix.mul_apply, smul_eq_mul]
  have hgram : ∑ i : ι, vᴴ 0 i * v i 0 = ((∑ i : ι, ‖v i 0‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.conjTranspose_apply, ← starRingEnd_apply, RCLike.conj_mul]
    simp [Complex.coe_algebraMap]
  rw [hgram]
  have hreal :
      (1 + (ρ : ℂ) * ((∑ i : ι, ‖v i 0‖ ^ 2 : ℝ) : ℂ)) =
        ((1 + ρ * ∑ i : ι, ‖v i 0‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hreal, Complex.ofReal_re]

end SpectralBounds

/-! ### Cauchy–Binet minor bounds for block-triangular submatrices -/

section CauchyBinetBounds

/-- Order embedding picking row `finProdFinEquiv (r j, a j)` inside block `r j` for each
column `j : Fin m`. -/
def rowTupleEmb {B N m : ℕ} (r : Fin m ↪o Fin B) (a : Fin m → Fin N) :
    Fin m ↪o Fin (B * N) :=
  OrderEmbedding.ofStrictMono (fun j ↦ finProdFinEquiv (r j, a j)) fun i j hij ↦ by
    rw [Fin.lt_def]
    change (a i).val + N * (r i).val < (a j).val + N * (r j).val
    have hr : (r i).val + 1 ≤ (r j).val := r.strictMono hij
    have hai : (a i).val < N := (a i).isLt
    have hmul : N * ((r i).val + 1) ≤ N * (r j).val := Nat.mul_le_mul_left N hr
    nlinarith

/-- Definitional equation for `rowTupleEmb`. -/
theorem rowTupleEmb_def {B N m : ℕ} (r : Fin m ↪o Fin B) (a : Fin m → Fin N) :
    rowTupleEmb r a =
      OrderEmbedding.ofStrictMono (fun j ↦ finProdFinEquiv (r j, a j))
        (rowTupleEmb r a).strictMono :=
  rfl

/-- Entry evaluation of `rowTupleEmb`. -/
@[simp, grind =]
theorem rowTupleEmb_apply {B N m : ℕ} (r : Fin m ↪o Fin B) (a : Fin m → Fin N) (j : Fin m) :
    rowTupleEmb r a j = finProdFinEquiv (r j, a j) :=
  rfl

/-- Different intra-block antenna selections `a : Fin m → Fin N` yield distinct row embeddings
`rowTupleEmb r a`. -/
theorem rowTupleEmb_injective {B N m : ℕ} (r : Fin m ↪o Fin B) :
    Function.Injective (rowTupleEmb (N := N) r) := by
  intro a₁ a₂ h
  funext j
  have hj : finProdFinEquiv (r j, a₁ j) = finProdFinEquiv (r j, a₂ j) :=
    DFunLike.congr_fun h j
  exact (Prod.ext_iff.mp (finProdFinEquiv.injective hj)).2

/-- Cauchy–Binet expansion of `Re det(Hᴴ * H)` as the sum of squared moduli of maximal
minors of `H`. -/
theorem det_conjTranspose_mul_self_re_eq_sum {k m : ℕ} (H : Matrix (Fin k) (Fin m) ℂ) :
    ((Hᴴ * H).det).re = ∑ e : Fin m ↪o Fin k, ‖(H.submatrix e id).det‖ ^ 2 := by
  have hdet :
      (Hᴴ * H).det =
        ((∑ e : Fin m ↪o Fin k, ‖(H.submatrix e id).det‖ ^ 2 : ℝ) : ℂ) := by
    rw [Matrix.det_mul_eq_sum_fin_orderEmb Hᴴ H]
    push_cast
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    have hsub : Hᴴ.submatrix id e = (H.submatrix e id)ᴴ := by
      ext i j
      simp
    rw [hsub, Matrix.det_conjTranspose, ← starRingEnd_apply, RCLike.conj_mul]
    simp [Complex.coe_algebraMap]
  rw [hdet, Complex.ofReal_re]

private lemma prod_blockNormSq_le_det_gram_re_of_diag_det {B N m : ℕ}
    (H : Matrix (Fin (B * N)) (Fin m) ℂ) (r : Fin m ↪o Fin B)
    (hdet :
      ∀ a : Fin m → Fin N,
        (H.submatrix (rowTupleEmb r a) id).det = ∏ j : Fin m, H (finProdFinEquiv (r j, a j)) j) :
    ∏ j : Fin m, ∑ a : Fin N, ‖H (finProdFinEquiv (r j, a)) j‖ ^ 2 ≤ ((Hᴴ * H).det).re := by
  rw [det_conjTranspose_mul_self_re_eq_sum, Fintype.prod_sum]
  have hterm :
      ∀ a : Fin m → Fin N,
        (∏ j : Fin m, ‖H (finProdFinEquiv (r j, a j)) j‖ ^ 2) =
          ‖(H.submatrix (rowTupleEmb r a) id).det‖ ^ 2 := fun a ↦ by
    rw [Finset.prod_pow, ← norm_prod, ← hdet a]
  simp_rw [hterm]
  let emb : (Fin m → Fin N) ↪ (Fin m ↪o Fin (B * N)) :=
    ⟨rowTupleEmb r, rowTupleEmb_injective r⟩
  have hinj :
      (∑ a : Fin m → Fin N, ‖(H.submatrix (rowTupleEmb r a) id).det‖ ^ 2) =
        ∑ e ∈ Finset.univ.map emb, ‖(H.submatrix e id).det‖ ^ 2 :=
    (Finset.sum_map Finset.univ emb (fun e ↦ ‖(H.submatrix e id).det‖ ^ 2)).symm
  rw [hinj]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _

/-- Lower bound on `Re det(Hᴴ * H)` by the product of block Frobenius norms when the selected
row blocks make `H` upper triangular. -/
theorem prod_blockNormSq_le_det_gram_re_of_upperTriangular {B N m : ℕ}
    (H : Matrix (Fin (B * N)) (Fin m) ℂ) (r : Fin m ↪o Fin B)
    (hU : ∀ p q : Fin m, q < p → ∀ a : Fin N, H (finProdFinEquiv (r p, a)) q = 0) :
    ∏ j : Fin m, ∑ a : Fin N, ‖H (finProdFinEquiv (r j, a)) j‖ ^ 2 ≤ ((Hᴴ * H).det).re := by
  refine prod_blockNormSq_le_det_gram_re_of_diag_det H r fun a ↦ ?_
  have htri : (H.submatrix (rowTupleEmb r a) id).IsUpperTriangular := by
    intro p q hqp
    exact hU p q hqp (a p)
  simpa [rowTupleEmb_apply] using Matrix.det_of_isUpperTriangular htri

/-- Lower bound on `Re det(Hᴴ * H)` by the product of block Frobenius norms when the selected
row blocks make `H` lower triangular. -/
theorem prod_blockNormSq_le_det_gram_re_of_lowerTriangular {B N m : ℕ}
    (H : Matrix (Fin (B * N)) (Fin m) ℂ) (r : Fin m ↪o Fin B)
    (hL : ∀ p q : Fin m, p < q → ∀ a : Fin N, H (finProdFinEquiv (r p, a)) q = 0) :
    ∏ j : Fin m, ∑ a : Fin N, ‖H (finProdFinEquiv (r j, a)) j‖ ^ 2 ≤ ((Hᴴ * H).det).re := by
  refine prod_blockNormSq_le_det_gram_re_of_diag_det H r fun a ↦ ?_
  have htri : (H.submatrix (rowTupleEmb r a) id).IsLowerTriangular := by
    intro p q hqp
    exact hL p q (OrderDual.toDual_lt_toDual.mp hqp) (a p)
  simpa [rowTupleEmb_apply] using Matrix.det_of_isLowerTriangular _ htri

end CauchyBinetBounds

/-! ### Combinatorial row-block selections and parity bounds -/

section RowBlockSelections

/-- Coerces an increasing selection `ks : Fin m ↪o Fin T` into `Fin (T + 2)` by preserving
block indices. -/
def rowBlock0 {T m : ℕ} (ks : Fin m ↪o Fin T) : Fin m ↪o Fin (T + 2) :=
  OrderEmbedding.ofStrictMono (fun j ↦ ⟨(ks j).val, Nat.lt_trans (ks j).isLt (by omega)⟩)
    fun _ _ h ↦ ks.strictMono h

/-- Definitional equation for `rowBlock0`. -/
theorem rowBlock0_def {T m : ℕ} (ks : Fin m ↪o Fin T) :
    rowBlock0 ks =
      OrderEmbedding.ofStrictMono (fun j ↦ ⟨(ks j).val, Nat.lt_trans (ks j).isLt (by omega)⟩)
        (fun _ _ h ↦ ks.strictMono h) :=
  rfl

/-- Underlying `ℕ` value of `rowBlock0 ks j`. -/
@[simp, grind =]
theorem rowBlock0_val {T m : ℕ} (ks : Fin m ↪o Fin T) (j : Fin m) :
    (rowBlock0 ks j).val = (ks j).val :=
  rfl

/-- Strictly increasing indices under `rowBlock0` satisfy `(rowBlock0 ks p).val < (ks q).val`
for `p < q`. -/
theorem rowBlock0_strict_lower {T m : ℕ} (ks : Fin m ↪o Fin T) :
    ∀ p q : Fin m, p < q → (rowBlock0 ks p).val < (ks q).val :=
  fun _ _ hpq ↦ ks.strictMono hpq

/-- Predicate asserting that position `j : Fin m` starts a contiguous run in the increasing
index sequence `ks : Fin m ↪o Fin T`. -/
def isRunStart {T m : ℕ} (ks : Fin m ↪o Fin T) (j : Fin m) : Prop :=
  j.val = 0 ∨
    (0 < j.val → (ks ⟨j.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩).val + 1 <
      (ks j).val)

/-- Definitional equation for `isRunStart`. -/
theorem isRunStart_def {T m : ℕ} (ks : Fin m ↪o Fin T) (j : Fin m) :
    isRunStart ks j ↔
      j.val = 0 ∨
        (0 < j.val → (ks ⟨j.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩).val + 1 <
          (ks j).val) :=
  Iff.rfl

/-- Decidability of `isRunStart ks j`. -/
instance instDecidableIsRunStart {T m : ℕ} (ks : Fin m ↪o Fin T) (j : Fin m) :
    Decidable (isRunStart ks j) :=
  decidable_of_iff
    (j.val = 0 ∨ if 0 < j.val then
      (ks ⟨j.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩).val + 1 < (ks j).val
    else True)
    (by by_cases h : 0 < j.val <;> simp [isRunStart_def, h])

/-- Parity-guided shifted row block `rowBlockParity want ks j` in `Fin (T + 2)`, choosing
`ks j + 1` at a run start of matching parity and `ks j + 2` otherwise. -/
def rowBlockParity (want : Fin 2) {T m : ℕ} (ks : Fin m ↪o Fin T) (j : Fin m) :
    Fin (T + 2) :=
  if isRunStart ks j ∧ (ks j).val % 2 = want.val then
    ⟨(ks j).val + 1, by have := (ks j).isLt; omega⟩
  else
    ⟨(ks j).val + 2, by have := (ks j).isLt; omega⟩

/-- Definitional equation for `rowBlockParity`. -/
theorem rowBlockParity_def (want : Fin 2) {T m : ℕ} (ks : Fin m ↪o Fin T) (j : Fin m) :
    rowBlockParity want ks j =
      if isRunStart ks j ∧ (ks j).val % 2 = want.val then
        ⟨(ks j).val + 1, by have := (ks j).isLt; omega⟩
      else
        ⟨(ks j).val + 2, by have := (ks j).isLt; omega⟩ :=
  rfl

/-- Every parity-shifted block index equals either `ks j + 1` or `ks j + 2`. -/
theorem rowBlockParity_mem (want : Fin 2) {T m : ℕ} (ks : Fin m ↪o Fin T) (j : Fin m) :
    (rowBlockParity want ks j).val = (ks j).val + 1 ∨
      (rowBlockParity want ks j).val = (ks j).val + 2 := by
  rw [rowBlockParity_def]
  split_ifs <;> simp

/-- Every parity-shifted block index is at least `1`. -/
theorem rowBlockParity_ge_one (want : Fin 2) {T m : ℕ} (ks : Fin m ↪o Fin T) (j : Fin m) :
    1 ≤ (rowBlockParity want ks j).val := by
  rcases rowBlockParity_mem want ks j with h | h <;> omega

/-- For `q < p`, `(ks q).val + 2 < (rowBlockParity want ks p).val`, placing `(p, q)` strictly
below the channel band of width `2`. -/
theorem add_two_lt_rowBlockParity_of_lt (want : Fin 2) {T m : ℕ} (ks : Fin m ↪o Fin T) :
    ∀ p q : Fin m, q < p → (ks q).val + 2 < (rowBlockParity want ks p).val := by
  intro p q hqp
  have hks : (ks q).val < (ks p).val := ks.strictMono hqp
  rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hks) with hgap | hadj
  · have hmem := rowBlockParity_mem want ks p
    rcases hmem with hp | hp <;> omega
  · have hq_step : q.val + 1 = p.val := by
      by_contra hne
      have hlt : q.val + 1 < p.val := by
        have hpq : q.val < p.val := hqp
        omega
      let mid : Fin m := ⟨q.val + 1, by omega⟩
      have hm1 : (ks q).val < (ks mid).val := ks.strictMono (by simp [Fin.lt_def, mid])
      have hm2 : (ks mid).val < (ks p).val :=
        ks.strictMono (by simpa [Fin.lt_def, mid] using hlt)
      omega
    have hp_pos : 0 < p.val := by omega
    have hprev : (⟨p.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) p.isLt⟩ : Fin m) = q :=
      Fin.ext (by dsimp; omega)
    have hnot_start : ¬ isRunStart ks p := by
      rw [isRunStart_def]
      push Not
      refine ⟨by omega, hp_pos, ?_⟩
      rw [hprev]
      omega
    rw [rowBlockParity_def]
    split_ifs with hcond
    · exact False.elim (hnot_start hcond.1)
    · simp only
      omega

/-- The shifted row-block map `rowBlockParity want ks` is strictly increasing. -/
theorem strictMono_rowBlockParity (want : Fin 2) {T m : ℕ} (ks : Fin m ↪o Fin T) :
    StrictMono (rowBlockParity want ks) := by
  intro q p hqp
  have hmem := rowBlockParity_mem want ks q
  have hlt := add_two_lt_rowBlockParity_of_lt want ks p q hqp
  rw [Fin.lt_def]
  rcases hmem with hq | hq <;> omega

/-- Order-embedding packaging `rowBlockParity want ks`. -/
def rowBlockParityEmb (want : Fin 2) {T m : ℕ} (ks : Fin m ↪o Fin T) :
    Fin m ↪o Fin (T + 2) :=
  OrderEmbedding.ofStrictMono (rowBlockParity want ks) (strictMono_rowBlockParity want ks)

/-- Definitional equation for `rowBlockParityEmb`. -/
theorem rowBlockParityEmb_def (want : Fin 2) {T m : ℕ} (ks : Fin m ↪o Fin T) :
    rowBlockParityEmb want ks =
      OrderEmbedding.ofStrictMono (rowBlockParity want ks) (strictMono_rowBlockParity want ks) :=
  rfl

/-- Entry evaluation of `rowBlockParityEmb`. -/
@[simp, grind =]
theorem rowBlockParityEmb_apply (want : Fin 2) {T m : ℕ} (ks : Fin m ↪o Fin T) (j : Fin m) :
    rowBlockParityEmb want ks j = rowBlockParity want ks j :=
  rfl

private lemma parity_eq_of_isRunStart (want : Fin 2) {T m : ℕ} (ks : Fin m ↪o Fin T)
    {j : Fin m} (hstart : isRunStart ks j) :
    ((rowBlockParity want ks j).val - 1) % 2 = want.val := by
  have hwant : want.val < 2 := want.isLt
  rw [rowBlockParity_def]
  split_ifs with hcond
  · exact hcond.2
  · have hmod : (ks j).val % 2 ≠ want.val := fun heq ↦ hcond ⟨hstart, heq⟩
    simp only
    omega

private lemma parity_pair_of_lt (want : Fin 2) {T m : ℕ} (ks : Fin m ↪o Fin T)
    {j : ℕ} (hj : j + 1 < m) :
    ((rowBlockParity want ks ⟨j, by omega⟩).val - 1) % 2 = want.val ∨
      ((rowBlockParity want ks ⟨j + 1, hj⟩).val - 1) % 2 = want.val := by
  let j0 : Fin m := ⟨j, by omega⟩
  let j1 : Fin m := ⟨j + 1, hj⟩
  change ((rowBlockParity want ks j0).val - 1) % 2 = want.val ∨
    ((rowBlockParity want ks j1).val - 1) % 2 = want.val
  by_cases h0 : ((rowBlockParity want ks j0).val - 1) % 2 = want.val
  · exact Or.inl h0
  · refine Or.inr ?_
    by_cases hstart : isRunStart ks j1
    · exact parity_eq_of_isRunStart want ks hstart
    · have hwant : want.val < 2 := want.isLt
      have hks_mod : (ks j0).val % 2 = want.val := by
        rw [rowBlockParity_def] at h0
        split_ifs at h0 with hcond
        · exact False.elim (h0 hcond.2)
        · simp only at h0
          omega
      have hprev : (⟨j1.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j1.isLt⟩ : Fin m) = j0 :=
        Fin.ext (by simp [j0, j1])
      have hadj : (ks j0).val + 1 = (ks j1).val := by
        have hlt : (ks j0).val < (ks j1).val := ks.strictMono (by simp [Fin.lt_def, j0, j1])
        rw [isRunStart_def] at hstart
        push Not at hstart
        obtain ⟨_, _, hle⟩ := hstart
        rw [hprev] at hle
        omega
      rw [rowBlockParity_def]
      split_ifs with hcond
      · exact False.elim (hstart hcond.1)
      · simp only
        omega

private lemma two_mul_card_filter_bool :
    ∀ (m : ℕ) (f : Fin m → Bool),
      (∀ h : 0 < m, f ⟨0, h⟩ = true) →
      (∀ j : ℕ, ∀ h : j + 1 < m, f ⟨j, by omega⟩ = true ∨ f ⟨j + 1, h⟩ = true) →
      m ≤ 2 * (Finset.univ.filter (fun j : Fin m ↦ f j = true)).card := by
  intro m
  induction m using Nat.twoStepInduction with
  | zero =>
    intro _ _ _
    simp
  | one =>
    intro f h0 _
    have ht : Finset.univ.filter (fun j : Fin 1 ↦ f j = true) = Finset.univ := by
      ext j
      fin_cases j
      simpa using h0 Nat.zero_lt_one
    rw [ht, Finset.card_univ, Fintype.card_fin]
    omega
  | more k ih0 _ =>
    intro f h0 hpair
    let g : Fin k → Bool := fun i ↦ f ⟨i.val, by omega⟩
    have hg0 : ∀ h : 0 < k, g ⟨0, h⟩ = true := fun h ↦ h0 (by omega)
    have hgpair : ∀ j : ℕ, ∀ h : j + 1 < k,
        g ⟨j, by omega⟩ = true ∨ g ⟨j + 1, h⟩ = true := fun j h ↦ hpair j (by omega)
    have hk := ih0 g hg0 hgpair
    let castEmb : Fin k ↪ Fin (k + 2) := ⟨Fin.castAdd 2, Fin.castAdd_injective k 2⟩
    let S := (Finset.univ.filter (fun j : Fin k ↦ g j = true)).map castEmb
    have hS_sub : S ⊆ Finset.univ.filter (fun j : Fin (k + 2) ↦ f j = true) := by
      intro x hx
      rcases Finset.mem_map.mp hx with ⟨i, hi, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact hi
    have hS_lt : ∀ x ∈ S, x.val < k := by
      intro x hx
      rcases Finset.mem_map.mp hx with ⟨i, _, rfl⟩
      exact i.isLt
    have hcard_S : S.card = (Finset.univ.filter (fun j : Fin k ↦ g j = true)).card :=
      Finset.card_map castEmb
    have hstep : S.card + 1 ≤ (Finset.univ.filter (fun j : Fin (k + 2) ↦ f j = true)).card := by
      rcases hpair k (by omega) with hk0 | hk1
      · let x : Fin (k + 2) := ⟨k, by omega⟩
        have hx_mem : x ∈ Finset.univ.filter (fun j : Fin (k + 2) ↦ f j = true) := by
          simp [x, hk0]
        have hx_not : x ∉ S := fun hmem ↦ by
          have hx_lt := hS_lt x hmem
          dsimp [x] at hx_lt
          omega
        have hsub : insert x S ⊆ Finset.univ.filter (fun j : Fin (k + 2) ↦ f j = true) :=
          Finset.insert_subset_iff.mpr ⟨hx_mem, hS_sub⟩
        simpa [Finset.card_insert_of_notMem hx_not] using Finset.card_le_card hsub
      · let x : Fin (k + 2) := ⟨k + 1, by omega⟩
        have hx_mem : x ∈ Finset.univ.filter (fun j : Fin (k + 2) ↦ f j = true) := by
          simp [x, hk1]
        have hx_not : x ∉ S := fun hmem ↦ by
          have hx_lt := hS_lt x hmem
          dsimp [x] at hx_lt
          omega
        have hsub : insert x S ⊆ Finset.univ.filter (fun j : Fin (k + 2) ↦ f j = true) :=
          Finset.insert_subset_iff.mpr ⟨hx_mem, hS_sub⟩
        simpa [Finset.card_insert_of_notMem hx_not] using Finset.card_le_card hsub
    omega

/-- At least half of the selected columns under `rowBlockParity want ks` land on blocks of the
requested relay parity `want`. -/
theorem card_filter_rowBlockParity_ge (want : Fin 2) {T m : ℕ} (ks : Fin m ↪o Fin T) :
    m ≤ 2 * (Finset.univ.filter
      (fun j : Fin m ↦ ((rowBlockParity want ks j).val - 1) % 2 = want.val)).card := by
  let f : Fin m → Bool := fun j ↦ decide (((rowBlockParity want ks j).val - 1) % 2 = want.val)
  have h0 : ∀ h : 0 < m, f ⟨0, h⟩ = true := fun h ↦ by
    simp only [f, decide_eq_true_eq]
    exact parity_eq_of_isRunStart want ks (Or.inl rfl)
  have hpair : ∀ j : ℕ, ∀ h : j + 1 < m, f ⟨j, by omega⟩ = true ∨ f ⟨j + 1, h⟩ = true :=
    fun j h ↦ by
      simp only [f, decide_eq_true_eq]
      exact parity_pair_of_lt want ks h
  have hbool := two_mul_card_filter_bool m f h0 hpair
  simpa [f] using hbool

/-- Exponent balancing inequality: if `c₀ ≥ m / 2` and `d₁ ≥ m / 2`, then `(x₀ * x₁) ^ m` is
bounded above by the maximum of `(x₀ ^ c₀ * x₁ ^ (m - c₀)) ^ 2` and
`(x₀ ^ (m - d₁) * x₁ ^ d₁) ^ 2`. -/
theorem pow_mul_pow_le_max_sq {m c₀ d₁ : ℕ} (hc0_ge : m ≤ 2 * c₀) (hc0_le : c₀ ≤ m)
    (hd1_ge : m ≤ 2 * d₁) (hd1_le : d₁ ≤ m) {x₀ x₁ : ℝ} (hx₀ : 0 ≤ x₀) (hx₁ : 0 ≤ x₁) :
    (x₀ * x₁) ^ m ≤ max ((x₀ ^ c₀ * x₁ ^ (m - c₀)) ^ 2) ((x₀ ^ (m - d₁) * x₁ ^ d₁) ^ 2) := by
  rcases le_total x₁ x₀ with h10 | h01
  · refine le_trans ?_ (le_max_left _ _)
    have hpow : x₁ ^ (2 * c₀ - m) ≤ x₀ ^ (2 * c₀ - m) := pow_le_pow_left₀ hx₁ h10 _
    have hfac : 0 ≤ x₀ ^ m * x₁ ^ (2 * (m - c₀)) :=
      mul_nonneg (pow_nonneg hx₀ _) (pow_nonneg hx₁ _)
    calc
      (x₀ * x₁) ^ m = x₀ ^ m * x₁ ^ (2 * (m - c₀) + (2 * c₀ - m)) := by
        rw [mul_pow]
        congr 2
        omega
      _ = (x₀ ^ m * x₁ ^ (2 * (m - c₀))) * x₁ ^ (2 * c₀ - m) := by
        rw [pow_add]
        ring
      _ ≤ (x₀ ^ m * x₁ ^ (2 * (m - c₀))) * x₀ ^ (2 * c₀ - m) :=
        mul_le_mul_of_nonneg_left hpow hfac
      _ = x₀ ^ (m + (2 * c₀ - m)) * x₁ ^ (2 * (m - c₀)) := by
        rw [pow_add]
        ring
      _ = (x₀ ^ c₀ * x₁ ^ (m - c₀)) ^ 2 := by
        rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm c₀ 2, mul_comm (m - c₀) 2]
        congr 2
        omega
  · refine le_trans ?_ (le_max_right _ _)
    have hpow : x₀ ^ (2 * d₁ - m) ≤ x₁ ^ (2 * d₁ - m) := pow_le_pow_left₀ hx₀ h01 _
    have hfac : 0 ≤ x₀ ^ (2 * (m - d₁)) * x₁ ^ m :=
      mul_nonneg (pow_nonneg hx₀ _) (pow_nonneg hx₁ _)
    calc
      (x₀ * x₁) ^ m = x₀ ^ (2 * (m - d₁) + (2 * d₁ - m)) * x₁ ^ m := by
        rw [mul_pow]
        congr 2
        omega
      _ = (x₀ ^ (2 * (m - d₁)) * x₁ ^ m) * x₀ ^ (2 * d₁ - m) := by
        rw [pow_add]
        ring
      _ ≤ (x₀ ^ (2 * (m - d₁)) * x₁ ^ m) * x₁ ^ (2 * d₁ - m) :=
        mul_le_mul_of_nonneg_left hpow hfac
      _ = x₀ ^ (2 * (m - d₁)) * x₁ ^ (m + (2 * d₁ - m)) := by
        rw [pow_add]
        ring
      _ = (x₀ ^ (m - d₁) * x₁ ^ d₁) ^ 2 := by
        rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm d₁ 2, mul_comm (m - d₁) 2]
        congr 2
        omega

/-! ### Explicit non-vacuity witness -/

/-- Explicit `4 × 2` complex block-triangular channel witness verifying `rowBlockParity`,
`card_filter_rowBlockParity_ge`, `prod_blockNormSq_le_det_gram_re_of_upperTriangular`, and
`prod_blockNormSq_le_det_gram_re_of_lowerTriangular`. -/
theorem rowBlock_matrixBounds_witness :
    let ks : Fin 2 ↪o Fin 2 := RelEmbedding.refl (· ≤ ·)
    let H : Matrix (Fin (4 * 1)) (Fin 2) ℂ :=
      ![![1 + Complex.I, 0], ![1, 1 - Complex.I], ![2, 2], ![0, 1]]
    (rowBlockParity 0 ks 0).val = 1 ∧
      (rowBlockParity 0 ks 1).val = 3 ∧
      (rowBlockParity 1 ks 0).val = 2 ∧
      (rowBlockParity 1 ks 1).val = 3 ∧
      2 ≤ 2 * (Finset.univ.filter
        (fun j : Fin 2 ↦ ((rowBlockParity 0 ks j).val - 1) % 2 = (0 : Fin 2).val)).card ∧
      2 ≤ 2 * (Finset.univ.filter
        (fun j : Fin 2 ↦ ((rowBlockParity 1 ks j).val - 1) % 2 = (1 : Fin 2).val)).card ∧
      ∏ j : Fin 2, ∑ a : Fin 1, ‖H (finProdFinEquiv (rowBlockParityEmb 0 ks j, a)) j‖ ^ 2 ≤
        ((Hᴴ * H).det).re ∧
      ∏ j : Fin 2, ∑ a : Fin 1, ‖H (finProdFinEquiv (rowBlock0 ks j, a)) j‖ ^ 2 ≤
        ((Hᴴ * H).det).re := by
  intro ks H
  have h00 : (rowBlockParity 0 ks 0).val = 1 := by
    rw [rowBlockParity_def]
    split_ifs with hcond
    · rfl
    · exfalso
      exact hcond ⟨Or.inl rfl, rfl⟩
  have h01 : (rowBlockParity 0 ks 1).val = 3 := by
    rw [rowBlockParity_def]
    split_ifs with hcond
    · exfalso
      have h1 : (ks 1).val = 1 := rfl
      have h2 := hcond.2
      omega
    · rfl
  have h10 : (rowBlockParity 1 ks 0).val = 2 := by
    rw [rowBlockParity_def]
    split_ifs with hcond
    · exfalso
      have h0 : (ks 0).val = 0 := rfl
      have h2 := hcond.2
      omega
    · rfl
  have h11 : (rowBlockParity 1 ks 1).val = 3 := by
    rw [rowBlockParity_def]
    split_ifs with hcond
    · exfalso
      have hnot : ¬ isRunStart ks 1 := by
        rw [isRunStart_def]
        push Not
        refine ⟨by decide, by decide, ?_⟩
        change (ks 0).val + 1 ≤ (ks 1).val
        decide
      exact hnot hcond.1
    · rfl
  have hupper :
      ∏ j : Fin 2, ∑ a : Fin 1, ‖H (finProdFinEquiv (rowBlockParityEmb 0 ks j, a)) j‖ ^ 2 ≤
        ((Hᴴ * H).det).re := by
    refine prod_blockNormSq_le_det_gram_re_of_upperTriangular H (rowBlockParityEmb 0 ks) ?_
    intro p q hqp a
    fin_cases p <;> fin_cases q <;> fin_cases a
    · exact absurd hqp (by decide)
    · exact absurd hqp (by decide)
    · have hrow : rowBlockParityEmb 0 ks 1 = 3 := by
        ext
        simpa [rowBlockParityEmb_apply] using h01
      simp [H, hrow, finProdFinEquiv]
    · exact absurd hqp (by decide)
  have hlower :
      ∏ j : Fin 2, ∑ a : Fin 1, ‖H (finProdFinEquiv (rowBlock0 ks j, a)) j‖ ^ 2 ≤
        ((Hᴴ * H).det).re := by
    refine prod_blockNormSq_le_det_gram_re_of_lowerTriangular H (rowBlock0 ks) ?_
    intro p q hpq a
    fin_cases p <;> fin_cases q <;> fin_cases a
    · exact absurd hpq (by decide)
    · have hrow : rowBlock0 ks 0 = 0 := Fin.ext rfl
      simp [H, hrow, finProdFinEquiv]
    · exact absurd hpq (by decide)
    · exact absurd hpq (by decide)
  exact ⟨h00, h01, h10, h11, card_filter_rowBlockParity_ge 0 ks,
    card_filter_rowBlockParity_ge 1 ks, hupper, hlower⟩

end RowBlockSelections

end Papers.arxiv_0804_4701
