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

/-!
# Row-Vector Householder Reflections and First-Column Elimination

Formalization of Section 2.1 (Eqs. 1–6, line 83) of Alvaro Francisco Huertas-Rosero,
*An Algorithm for Singular Value Decomposition of Matrices in Blocks*
(`arXiv:0804.4305v2`, lines 28–84 of `SVD_block_algorithm.tex`): row-vector Householder
reflections, first-column and first-row coordinate elimination with sign pairings, and
partitioned first-row and first-column Householder block elimination.

## Main declarations

* **Row-vector Householder & first-column / first-row elimination**:
  `Papers.«arxiv-0804.4305».rowHouseholder`,
  `Papers.«arxiv-0804.4305».isSymm_rowHouseholder`,
  `Papers.«arxiv-0804.4305».rowHouseholder_mul_self`,
  `Papers.«arxiv-0804.4305».rowHouseholder_mem_orthogonalGroup`,
  `Papers.«arxiv-0804.4305».rowHouseholder_norm_toEuclideanLin`,
  `Papers.«arxiv-0804.4305».rowHouseholder_mulVec_transpose_self`,
  `Papers.«arxiv-0804.4305».rowHouseholder_elimFirstCol`,
  `Papers.«arxiv-0804.4305».rowHouseholder_elimFirstCol_posHead`,
  `Papers.«arxiv-0804.4305».rowHouseholder_elimFirstCol_negTarget`,
  `Papers.«arxiv-0804.4305».rowHouseholder_eq2_fin_four`,
  `Papers.«arxiv-0804.4305».exists_rowHouseholder_elimFirstCol_fin_four`,
  `Papers.«arxiv-0804.4305».colHouseholder_elimFirstRow`,
  `Papers.«arxiv-0804.4305».rowHouseholder_eq3_printed_not_unit`,
  `Papers.«arxiv-0804.4305».rowHouseholder_eq4_printed_counterexample`.
* **Partitioned block elimination**:
  `Papers.«arxiv-0804.4305».partitionedFirstRowCol`,
  `Papers.«arxiv-0804.4305».colElimHouseholder`,
  `Papers.«arxiv-0804.4305».isSymm_colElimHouseholder`,
  `Papers.«arxiv-0804.4305».colElimHouseholder_mul_self`,
  `Papers.«arxiv-0804.4305».colElimHouseholder_mem_orthogonalGroup`,
  `Papers.«arxiv-0804.4305».colElimHouseholder_mul_partitionedFirstRowCol`,
  `Papers.«arxiv-0804.4305».colElimHouseholder_eq6_printed_counterexample`.

## Source correspondence

Corresponds to `SVD_block_algorithm.tex` (`arXiv:0804.4305v2`):
* Section 2.1 (lines 28–84, Eqs. 1–6): Eq. 1 (`Papers.«arxiv-0804.4305».rowHouseholder`),
  Eqs. 2–4 (`Papers.«arxiv-0804.4305».rowHouseholder_elimFirstCol`,
  `Papers.«arxiv-0804.4305».rowHouseholder_eq2_fin_four`,
  `Papers.«arxiv-0804.4305».exists_rowHouseholder_elimFirstCol_fin_four`,
  `Papers.«arxiv-0804.4305».rowHouseholder_eq3_printed_not_unit`,
  `Papers.«arxiv-0804.4305».rowHouseholder_eq4_printed_counterexample`), Eqs. 5a–5b
  (`Papers.«arxiv-0804.4305».partitionedFirstRowCol`,
  `Papers.«arxiv-0804.4305».colElimHouseholder`), Eq. 6
  (`Papers.«arxiv-0804.4305».colElimHouseholder_mul_partitionedFirstRowCol`,
  `Papers.«arxiv-0804.4305».colElimHouseholder_eq6_printed_counterexample`), and line 83 right
  multiplication (`Papers.«arxiv-0804.4305».colHouseholder_elimFirstRow`).

## Formalization Notes

* **Eq. 3 (line 51)**: Printed formula for the 4-component unit row vector includes a spurious
  trailing factor `k` in the fourth entry `(X * k / √(d^2 + g^2 + k^2)) * k`; formalized as
  non-unit on `(0, 0, 0, 2)` in `Papers.«arxiv-0804.4305».rowHouseholder_eq3_printed_not_unit`.
* **Eq. 4 (line 56)**: Printed formula `X = (a + N) / (2 * N)` omits the square root and the
  relative sign pairing with `√(1 - X^2)` required for `(+N, 0, 0, 0)`; counterexample on
  `(0, 1, 0, 0)` in `Papers.«arxiv-0804.4305».rowHouseholder_eq4_printed_counterexample`,
  repaired elimination in `Papers.«arxiv-0804.4305».rowHouseholder_elimFirstCol` and
  `Papers.«arxiv-0804.4305».rowHouseholder_eq2_fin_four`.
* **Eq. 6 (lines 75–81)**: Printed `(1, 2)` block of `H_M M` carries `-M_col M_row` instead of
  `+M_0 M_row` (counterexample in
  `Papers.«arxiv-0804.4305».colElimHouseholder_eq6_printed_counterexample`), and the `(2, 2)`
  block misprints `\hat{V}_row` as `M_row` and `\hat{V}_col` as `\hat{M}_col`; exact block
  product proved in `Papers.«arxiv-0804.4305».colElimHouseholder_mul_partitionedFirstRowCol`.
-/

public section

namespace Papers.arxiv_0804_4305

open Matrix
open scoped InnerProductSpace Matrix

/-! ### 1. Row-Vector Householder Transformations and First-Column Elimination -/

section RowHouseholder

/-- Row-vector Householder reflection `H_R = 1 - 2 * Rᵀ * R` associated to a row vector
`r : Matrix (Fin 1) (Fin n) ℝ`. -/
def rowHouseholder {n : ℕ} (r : Matrix (Fin 1) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  1 - (2 : ℝ) • (rᵀ * r)

/-- Definitional expansion of `Papers.«arxiv-0804.4305».rowHouseholder`. -/
theorem rowHouseholder_def {n : ℕ} (r : Matrix (Fin 1) (Fin n) ℝ) :
    rowHouseholder r = 1 - (2 : ℝ) • (rᵀ * r) := by rfl

/-- Entrywise evaluation of `Papers.«arxiv-0804.4305».rowHouseholder`. -/
@[simp, grind =]
theorem rowHouseholder_apply {n : ℕ} (r : Matrix (Fin 1) (Fin n) ℝ) (i j : Fin n) :
    rowHouseholder r i j = (1 : Matrix (Fin n) (Fin n) ℝ) i j - 2 * (r 0 i * r 0 j) := by
  simp [rowHouseholder, Matrix.mul_apply]

/-- Every row-vector Householder matrix is symmetric. -/
theorem isSymm_rowHouseholder {n : ℕ} (r : Matrix (Fin 1) (Fin n) ℝ) :
    (rowHouseholder r).IsSymm := by
  rw [IsSymm, rowHouseholder_def, transpose_sub, transpose_one, transpose_smul, transpose_mul,
    transpose_transpose]

/-- Transposing a row-vector Householder matrix leaves it unchanged. -/
@[simp, grind =]
theorem rowHouseholder_transpose {n : ℕ} (r : Matrix (Fin 1) (Fin n) ℝ) :
    (rowHouseholder r)ᵀ = rowHouseholder r :=
  (isSymm_rowHouseholder r).eq

/-- A row-vector Householder matrix generated by a unit row vector (`r * rᵀ = 1`) is
involutive. -/
theorem rowHouseholder_mul_self {n : ℕ} {r : Matrix (Fin 1) (Fin n) ℝ} (hr : r * rᵀ = 1) :
    rowHouseholder r * rowHouseholder r = 1 := by
  have hsq : (rᵀ * r) * (rᵀ * r) = rᵀ * r := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc r, hr, Matrix.one_mul]
  simp only [rowHouseholder_def, sub_mul, mul_sub, one_mul, mul_one,
    Matrix.smul_mul, Matrix.mul_smul, hsq, smul_smul]
  rw [show (2 : ℝ) * 2 = 4 by norm_num]
  module

/-- A row-vector Householder matrix generated by a unit row vector (`r * rᵀ = 1`) is
orthogonal. -/
theorem rowHouseholder_mem_orthogonalGroup {n : ℕ} {r : Matrix (Fin 1) (Fin n) ℝ}
    (hr : r * rᵀ = 1) : rowHouseholder r ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff, rowHouseholder_transpose]
  exact rowHouseholder_mul_self hr

/-- A unit row-vector Householder reflection preserves Euclidean norms on
`EuclideanSpace ℝ (Fin n)`. -/
theorem rowHouseholder_norm_toEuclideanLin {n : ℕ} {r : Matrix (Fin 1) (Fin n) ℝ}
    (hr : r * rᵀ = 1) (v : EuclideanSpace ℝ (Fin n)) :
    ‖(rowHouseholder r).toEuclideanLin v‖ = ‖v‖ := by
  have hsq : ‖(rowHouseholder r).toEuclideanLin v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      ← LinearMap.adjoint_inner_right, ← toEuclideanLin_conjTranspose_eq_adjoint,
      conjTranspose_eq_transpose_of_trivial, rowHouseholder_transpose]
    change ⟪v, (toLpLin 2 2 (rowHouseholder r) ∘ₗ toLpLin 2 2 (rowHouseholder r)) v⟫_ℝ = ⟪v, v⟫_ℝ
    rw [← toLpLin_mul_same, rowHouseholder_mul_self hr, toLpLin_one, LinearMap.id_apply]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- A unit row-vector Householder reflection negates its defining vector `fun i ↦ r 0 i`. -/
theorem rowHouseholder_mulVec_transpose_self {n : ℕ} {r : Matrix (Fin 1) (Fin n) ℝ}
    (hr : r * rᵀ = 1) : rowHouseholder r *ᵥ (fun i ↦ r 0 i) = -(fun i ↦ r 0 i) := by
  have hrx : r *ᵥ (fun i ↦ r 0 i) = 1 := by
    ext a
    rw [Subsingleton.elim a 0]
    have h00 := congrFun (congrFun hr 0) 0
    simpa only [mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.one_apply_eq, Pi.one_apply] using h00
  rw [rowHouseholder_def, sub_mulVec, one_mulVec, smul_mulVec, ← mulVec_mulVec, hrx]
  ext i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.neg_apply, mulVec, dotProduct,
    Fin.sum_univ_one, Matrix.transpose_apply, Pi.one_apply, mul_one]
  ring

private lemma rowHouseholder_elim_params_ok {x0 s : ℝ} (hs : 0 < s) :
    let N := Real.sqrt (x0 ^ 2 + s ^ 2)
    let X := Real.sqrt ((N + x0) / (2 * N))
    0 < N ∧ X ^ 2 = (N + x0) / (2 * N) ∧ 0 ≤ 1 - X ^ 2 ∧
      Real.sqrt (1 - X ^ 2) * X = s / (2 * N) := by
  intro N X
  have hs2 : 0 < x0 ^ 2 + s ^ 2 := add_pos_of_nonneg_of_pos (sq_nonneg x0) (sq_pos_of_pos hs)
  have hN : 0 < N := Real.sqrt_pos.mpr hs2
  have hNsq : N ^ 2 = x0 ^ 2 + s ^ 2 := Real.sq_sqrt hs2.le
  have hx0_lt : |x0| < N := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg x0) (by linarith [sq_pos_of_pos hs])
  have hx0_le : -N ≤ x0 ∧ x0 ≤ N := abs_le.mp hx0_lt.le
  have hfrac_nn : 0 ≤ (N + x0) / (2 * N) := div_nonneg (by linarith) (by positivity)
  have hfrac_le : (N + x0) / (2 * N) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have hXsq : X ^ 2 = (N + x0) / (2 * N) := Real.sq_sqrt hfrac_nn
  have h1X_nn : 0 ≤ 1 - X ^ 2 := by linarith
  have hprod : Real.sqrt (1 - X ^ 2) * X = s / (2 * N) := by
    rw [← Real.sqrt_mul h1X_nn, hXsq]
    have hmul : (1 - (N + x0) / (2 * N)) * ((N + x0) / (2 * N)) = (s / (2 * N)) ^ 2 := by
      field_simp [hN.ne']; nlinarith [hNsq]
    rw [hmul, Real.sqrt_sq (by positivity)]
  exact ⟨hN, hXsq, h1X_nn, hprod⟩

private lemma rowHouseholder_elim_aux {m : ℕ} (x : Fin (m + 1) → ℝ)
    (hs : 0 < Real.sqrt (∑ i : Fin m, x i.succ ^ 2)) {s N X : ℝ}
    (hs_eq : s = Real.sqrt (∑ i : Fin m, x i.succ ^ 2))
    (hN_eq : N = Real.sqrt (x 0 ^ 2 + s ^ 2))
    (hX_eq : X = Real.sqrt ((N + x 0) / (2 * N)))
    {r : Matrix (Fin 1) (Fin (m + 1)) ℝ}
    (hr0 : r 0 0 = -Real.sqrt (1 - X ^ 2))
    (hrsucc : ∀ i : Fin m, r 0 i.succ = X * x i.succ / s) :
    0 < N ∧ X ^ 2 = (N + x 0) / (2 * N) ∧ r * rᵀ = 1 ∧
      rowHouseholder r *ᵥ x = Pi.single 0 N := by
  subst hs_eq hN_eq hX_eq
  set s := Real.sqrt (∑ i : Fin m, x i.succ ^ 2)
  set N := Real.sqrt (x 0 ^ 2 + s ^ 2)
  set X := Real.sqrt ((N + x 0) / (2 * N))
  have hs_sum : ∑ i : Fin m, x i.succ ^ 2 = s ^ 2 :=
    (Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).symm
  obtain ⟨hN, hXsq, h1X_nn, hprod⟩ := rowHouseholder_elim_params_ok (x0 := x 0) hs
  have hNsq : N ^ 2 = x 0 ^ 2 + s ^ 2 := Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hr_unit : r * rᵀ = 1 := by
    ext a b; fin_cases a; fin_cases b
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq, Fin.sum_univ_succ]
    change r 0 0 * r 0 0 + ∑ i : Fin m, r 0 i.succ * r 0 i.succ = 1
    rw [hr0]
    have htail : ∑ i : Fin m, r 0 i.succ * r 0 i.succ = X ^ 2 := by
      calc
        ∑ i : Fin m, r 0 i.succ * r 0 i.succ
            = ∑ i : Fin m, (X ^ 2 / s ^ 2) * x i.succ ^ 2 := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [hrsucc i]; ring
        _ = (X ^ 2 / s ^ 2) * ∑ i : Fin m, x i.succ ^ 2 := by rw [← Finset.mul_sum]
        _ = X ^ 2 := by rw [hs_sum]; field_simp [hs.ne']
    rw [htail, neg_mul_neg, ← sq, Real.sq_sqrt h1X_nn]; ring
  have hrx : (r *ᵥ x) 0 = -Real.sqrt (1 - X ^ 2) * x 0 + X * s := by
    rw [mulVec, dotProduct, Fin.sum_univ_succ, hr0]
    have htail : ∑ i : Fin m, r 0 i.succ * x i.succ = X * s := by
      calc
        ∑ i : Fin m, r 0 i.succ * x i.succ
            = ∑ i : Fin m, (X / s) * x i.succ ^ 2 := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [hrsucc i]; ring
        _ = (X / s) * ∑ i : Fin m, x i.succ ^ 2 := by rw [← Finset.mul_sum]
        _ = X * s := by rw [hs_sum]; field_simp [hs.ne']
    rw [htail]
  refine ⟨hN, hXsq, hr_unit, ?_⟩
  ext j
  rw [rowHouseholder_def, sub_mulVec, one_mulVec, smul_mulVec, ← mulVec_mulVec]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, Fin.sum_univ_one,
    Matrix.transpose_apply]
  have hrx' : ∑ k : Fin (m + 1), r 0 k * x k = -Real.sqrt (1 - X ^ 2) * x 0 + X * s := by
    simpa [mulVec, dotProduct] using hrx
  rw [hrx']
  cases j using Fin.cases with
  | zero =>
    simp only [Pi.single_eq_same, hr0]
    have hN_ne : N ≠ 0 := hN.ne'
    have h2r02 : 2 * Real.sqrt (1 - X ^ 2) ^ 2 = 1 - x 0 / N := by
      rw [Real.sq_sqrt h1X_nn, hXsq]
      change 2 * (1 - (N + x 0) / (2 * N)) = 1 - x 0 / N
      rw [mul_sub, mul_one, ← mul_div_assoc, mul_div_mul_left _ _ two_ne_zero,
        add_div, div_self hN_ne]
      ring
    calc
      x 0 - 2 * (-Real.sqrt (1 - X ^ 2) * (-Real.sqrt (1 - X ^ 2) * x 0 + X * s))
          = x 0 * (1 - 2 * Real.sqrt (1 - X ^ 2) ^ 2) +
              2 * (Real.sqrt (1 - X ^ 2) * X) * s := by
            ring
      _ = x 0 * (1 - (1 - x 0 / N)) + 2 * (s / (2 * N)) * s := by
            rw [h2r02, show Real.sqrt (1 - X ^ 2) * X = s / (2 * N) from hprod]
      _ = N ^ 2 / N := by rw [hNsq]; ring
      _ = N := by rw [sq, mul_div_cancel_right₀ _ hN_ne]
  | succ i =>
    simp only [Pi.single_eq_of_ne (Fin.succ_ne_zero i), hrsucc i]
    have htail_zero : 1 + 2 * (Real.sqrt (1 - X ^ 2) * X) * x 0 / s - 2 * X ^ 2 = 0 := by
      rw [hprod, hXsq]; field_simp [hs.ne', hN.ne']; ring
    calc
      x i.succ - 2 * (X * x i.succ / s * (-Real.sqrt (1 - X ^ 2) * x 0 + X * s))
          = x i.succ * (1 + 2 * (Real.sqrt (1 - X ^ 2) * X) * x 0 / s - 2 * X ^ 2) := by
            field_simp [hs.ne']; ring
      _ = 0 := by rw [htail_zero, mul_zero]

/-- **First-column Householder elimination**: given `x : Fin (m + 1) → ℝ` with positive tail
norm `s = √(∑ i, x i.succ ^ 2) > 0` and `N = √(x 0 ^ 2 + s ^ 2)`, setting
`X = √((N + x 0) / (2 * N))` (so `X ^ 2 = (N + x 0) / (2 * N)`) and
`r = (-√(1 - X ^ 2), X * x.succ / s)` produces a unit row vector (`r * rᵀ = 1`) whose
Householder reflection maps `x` to `Pi.single 0 N`. -/
theorem rowHouseholder_elimFirstCol {m : ℕ} (x : Fin (m + 1) → ℝ)
    (hs : 0 < Real.sqrt (∑ i : Fin m, x i.succ ^ 2)) :
    let s := Real.sqrt (∑ i : Fin m, x i.succ ^ 2)
    let N := Real.sqrt (x 0 ^ 2 + s ^ 2)
    let X := Real.sqrt ((N + x 0) / (2 * N))
    let r : Matrix (Fin 1) (Fin (m + 1)) ℝ :=
      Matrix.of fun _ j ↦ Fin.cases (-Real.sqrt (1 - X ^ 2)) (fun i ↦ X * x i.succ / s) j
    0 < N ∧ X ^ 2 = (N + x 0) / (2 * N) ∧ r * rᵀ = 1 ∧
      rowHouseholder r *ᵥ x = Pi.single 0 N :=
  rowHouseholder_elim_aux x hs rfl rfl rfl rfl fun _ ↦ rfl

/-- **Sign-flipped first-column Householder elimination**: keeping `+√(1 - X ^ 2)` in the leading
entry and taking `X = -√((N + x 0) / (2 * N))` defines the negated unit row vector `-r` and yields
the exact same Householder reflection mapping `x` to `Pi.single 0 N`. -/
theorem rowHouseholder_elimFirstCol_posHead {m : ℕ} (x : Fin (m + 1) → ℝ)
    (hs : 0 < Real.sqrt (∑ i : Fin m, x i.succ ^ 2)) :
    let s := Real.sqrt (∑ i : Fin m, x i.succ ^ 2)
    let N := Real.sqrt (x 0 ^ 2 + s ^ 2)
    let X := -Real.sqrt ((N + x 0) / (2 * N))
    let r : Matrix (Fin 1) (Fin (m + 1)) ℝ :=
      Matrix.of fun _ j ↦ Fin.cases (Real.sqrt (1 - X ^ 2)) (fun i ↦ X * x i.succ / s) j
    0 < N ∧ X ^ 2 = (N + x 0) / (2 * N) ∧ r * rᵀ = 1 ∧
      rowHouseholder r *ᵥ x = Pi.single 0 N := by
  intro s N X r
  obtain ⟨hN, hXsq, hr_unit, hmul⟩ := rowHouseholder_elim_aux x hs rfl rfl rfl (r := -r)
    (by dsimp [r, X]; rw [neg_sq])
    (fun i ↦ by dsimp [r, X]; rw [neg_mul, neg_div, neg_neg])
  have hH : rowHouseholder r = rowHouseholder (-r) := by
    simp [rowHouseholder_def, transpose_neg]
  refine ⟨hN, ?_, ?_, ?_⟩
  · dsimp [X]; rw [neg_sq]; exact hXsq
  · simpa [transpose_neg] using hr_unit
  · simpa [hH] using hmul

/-- **Negative-target sign pairing**: choosing `r 0 0 = +√(1 - X ^ 2)` with positive
`X = +√((N - x 0) / (2 * N))` yields `r * rᵀ = 1` and maps `x` to `-Pi.single 0 N`. -/
theorem rowHouseholder_elimFirstCol_negTarget {m : ℕ} (x : Fin (m + 1) → ℝ)
    (hs : 0 < Real.sqrt (∑ i : Fin m, x i.succ ^ 2)) :
    let s := Real.sqrt (∑ i : Fin m, x i.succ ^ 2)
    let N := Real.sqrt (x 0 ^ 2 + s ^ 2)
    let X := Real.sqrt ((N - x 0) / (2 * N))
    let r : Matrix (Fin 1) (Fin (m + 1)) ℝ :=
      Matrix.of fun _ j ↦ Fin.cases (Real.sqrt (1 - X ^ 2)) (fun i ↦ X * x i.succ / s) j
    r * rᵀ = 1 ∧ rowHouseholder r *ᵥ x = -Pi.single 0 N := by
  intro s N X r
  have hy_tail : ∑ i : Fin m, (-x) i.succ ^ 2 = ∑ i : Fin m, x i.succ ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ by simp
  have hy_hs : 0 < Real.sqrt (∑ i : Fin m, (-x) i.succ ^ 2) := by rwa [hy_tail]
  have hy_s : s = Real.sqrt (∑ i : Fin m, (-x) i.succ ^ 2) := by rw [hy_tail]
  have hy_N : N = Real.sqrt ((-x) 0 ^ 2 + s ^ 2) := by simp [N]
  have hy_X : X = Real.sqrt ((N + (-x) 0) / (2 * N)) := by simp [X, sub_eq_add_neg]
  obtain ⟨-, -, hr_unit, hmul⟩ := rowHouseholder_elim_aux (-x) hy_hs hy_s hy_N hy_X
    (r := -r) (by simp [r]) (fun i ↦ by simp [r, neg_div])
  have hH : rowHouseholder r = rowHouseholder (-r) := by
    simp [rowHouseholder_def, transpose_neg]
  refine ⟨by simpa [transpose_neg] using hr_unit, ?_⟩
  rw [hH]
  exact neg_eq_iff_eq_neg.mp (by simpa [mulVec_neg] using hmul)

/-- **Four-dimensional first-column Householder elimination**: for `a, d, g, k : ℝ` with
`0 < d ^ 2 + g ^ 2 + k ^ 2`, setting `s = √(d ^ 2 + g ^ 2 + k ^ 2)`,
`N = √(a ^ 2 + d ^ 2 + g ^ 2 + k ^ 2)`, and `X = √((N + a) / (2 * N))`, the unit row vector
`(-√(1 - X ^ 2), X d / s, X g / s, X k / s)` generates a Householder matrix mapping
`![a, d, g, k]` to `![N, 0, 0, 0]`. -/
theorem rowHouseholder_eq2_fin_four {a d g k : ℝ} (hpos : 0 < d ^ 2 + g ^ 2 + k ^ 2) :
    let s := Real.sqrt (d ^ 2 + g ^ 2 + k ^ 2)
    let N := Real.sqrt (a ^ 2 + d ^ 2 + g ^ 2 + k ^ 2)
    let X := Real.sqrt ((N + a) / (2 * N))
    let r : Matrix (Fin 1) (Fin 4) ℝ :=
      Matrix.of fun _ j ↦ ![-Real.sqrt (1 - X ^ 2), X * d / s, X * g / s, X * k / s] j
    r * rᵀ = 1 ∧ rowHouseholder r *ᵥ ![a, d, g, k] = ![N, 0, 0, 0] := by
  intro s N X r
  let x : Fin 4 → ℝ := ![a, d, g, k]
  have hs_eq : s = Real.sqrt (∑ i : Fin 3, x i.succ ^ 2) := by
    simp [s, x, Fin.sum_univ_three, add_assoc]
  have hs_pos : 0 < Real.sqrt (∑ i : Fin 3, x i.succ ^ 2) := by
    rw [← hs_eq]; exact Real.sqrt_pos.mpr hpos
  have hN_eq : N = Real.sqrt (x 0 ^ 2 + s ^ 2) := by
    rw [Real.sq_sqrt hpos.le]; simp [N, x, add_assoc]
  obtain ⟨-, -, hr_unit, hmul⟩ := rowHouseholder_elim_aux x hs_pos hs_eq hN_eq rfl
    (r := r) rfl (fun i ↦ by fin_cases i <;> rfl)
  refine ⟨hr_unit, ?_⟩
  rw [show x = ![a, d, g, k] from rfl] at hmul
  rw [hmul]
  ext i; fin_cases i <;> simp

/-- **Unconditional four-dimensional first-column Householder elimination**: for every
`a, d, g, k : ℝ` (including the degenerate case `d ^ 2 + g ^ 2 + k ^ 2 = 0`), there exists a
unit row vector `r : Matrix (Fin 1) (Fin 4) ℝ` (`r * rᵀ = 1`) whose Householder reflection maps
`![a, d, g, k]` to `![Real.sqrt (a ^ 2 + d ^ 2 + g ^ 2 + k ^ 2), 0, 0, 0]`. -/
theorem exists_rowHouseholder_elimFirstCol_fin_four (a d g k : ℝ) :
    ∃ r : Matrix (Fin 1) (Fin 4) ℝ, r * rᵀ = 1 ∧
      rowHouseholder r *ᵥ ![a, d, g, k] =
        ![Real.sqrt (a ^ 2 + d ^ 2 + g ^ 2 + k ^ 2), 0, 0, 0] := by
  rcases lt_or_eq_of_le (by positivity : 0 ≤ d ^ 2 + g ^ 2 + k ^ 2) with hpos | hzero
  · obtain ⟨hr, hmul⟩ := rowHouseholder_eq2_fin_four (a := a) hpos
    exact ⟨_, hr, hmul⟩
  · have hd : d = 0 := by nlinarith [sq_nonneg d, sq_nonneg g, sq_nonneg k]
    have hg : g = 0 := by nlinarith [sq_nonneg d, sq_nonneg g, sq_nonneg k]
    have hk : k = 0 := by nlinarith [sq_nonneg d, sq_nonneg g, sq_nonneg k]
    subst hd hg hk
    rcases le_or_gt 0 a with ha | ha
    · refine ⟨Matrix.of fun _ j ↦ ![0, 1, 0, 0] j, ?_, ?_⟩
      · ext i j; fin_cases i; fin_cases j
        simp [Matrix.mul_apply, Fin.sum_univ_four, Function.swap]
      · ext i; fin_cases i <;>
          simp [rowHouseholder_apply, mulVec, dotProduct, Fin.sum_univ_four, Real.sqrt_sq ha]
    · refine ⟨Matrix.of fun _ j ↦ ![1, 0, 0, 0] j, ?_, ?_⟩
      · ext i j; fin_cases i; fin_cases j
        simp [Matrix.mul_apply, Fin.sum_univ_four, Function.swap]
      · ext i; fin_cases i <;>
          simp [rowHouseholder_apply, mulVec, dotProduct, Fin.sum_univ_four, Real.sqrt_sq_eq_abs,
            abs_of_neg ha]; ring

/-- **First-row Householder elimination by right multiplication**: given a row matrix
`y : Matrix (Fin 1) (Fin (k + 1)) ℝ` with positive tail norm
`s = √(∑ j, y 0 j.succ ^ 2) > 0` and `N = √(y 0 0 ^ 2 + s ^ 2)`, setting
`X = √((N + y 0 0) / (2 * N))` and
`r = (-√(1 - X ^ 2), X * y 0 ·.succ / s)` produces a unit row vector (`r * rᵀ = 1`) such that
right multiplication by `rowHouseholder r` maps `y` to
`Matrix.of fun _ j ↦ if j = 0 then N else 0`. -/
theorem colHouseholder_elimFirstRow {k : ℕ} (y : Matrix (Fin 1) (Fin (k + 1)) ℝ)
    (hs : 0 < Real.sqrt (∑ j : Fin k, y 0 j.succ ^ 2)) :
    let s := Real.sqrt (∑ j : Fin k, y 0 j.succ ^ 2)
    let N := Real.sqrt (y 0 0 ^ 2 + s ^ 2)
    let X := Real.sqrt ((N + y 0 0) / (2 * N))
    let r : Matrix (Fin 1) (Fin (k + 1)) ℝ :=
      Matrix.of fun _ j ↦ Fin.cases (-Real.sqrt (1 - X ^ 2)) (fun j' ↦ X * y 0 j'.succ / s) j
    0 < N ∧ X ^ 2 = (N + y 0 0) / (2 * N) ∧ r * rᵀ = 1 ∧
      y * rowHouseholder r = Matrix.of fun _ j ↦ if j = 0 then N else 0 := by
  intro s N X r
  obtain ⟨hN, hXsq, hr_unit, hmul⟩ := rowHouseholder_elimFirstCol (fun j ↦ y 0 j) hs
  refine ⟨hN, hXsq, hr_unit, ?_⟩
  ext i j
  rw [Subsingleton.elim i 0, Matrix.mul_apply, Matrix.of_apply]
  have hrow : ∑ l : Fin (k + 1), y 0 l * rowHouseholder r l j =
      (rowHouseholder r *ᵥ fun l ↦ y 0 l) j := by
    simp only [mulVec, dotProduct]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hsymm : rowHouseholder r l j = rowHouseholder r j l :=
      (congrFun (congrFun (rowHouseholder_transpose r) l) j).symm
    rw [hsymm, mul_comm]
  rw [hrow, hmul]
  by_cases hj : j = 0 <;> simp [hj, N, s]

/-- Multiplying the fourth coordinate of the 4-component row vector
`(√(1 - X ^ 2), X d / s, X g / s, X k / s)` by an extra factor `k` produces a non-unit row
vector (`r * rᵀ ≠ 1`) on `(d, g, k) = (0, 0, 2)` for every nonzero `X`. -/
theorem rowHouseholder_eq3_printed_not_unit :
    let d : ℝ := 0
    let g : ℝ := 0
    let k : ℝ := 2
    let s := Real.sqrt (d ^ 2 + g ^ 2 + k ^ 2)
    ∀ X : ℝ, X ≠ 0 →
      let r : Matrix (Fin 1) (Fin 4) ℝ :=
        Matrix.of fun _ j ↦ ![Real.sqrt (1 - X ^ 2), X * d / s, X * g / s, (X * k / s) * k] j
      r * rᵀ ≠ 1 := by
  intro d g k s X hX r hunit
  have hs_eq : s = 2 := by
    simp only [s, d, g, k]
    norm_num
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h00 := congrFun (congrFun hunit 0) 0
  simp only [r, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply_eq,
    Fin.sum_univ_four, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    d, g, k, hs_eq] at h00
  have hterm0 : Real.sqrt (1 - X ^ 2) * Real.sqrt (1 - X ^ 2) = max (1 - X ^ 2) 0 := by
    rw [← sq, Real.sq_sqrt']
  have hX2 : 0 < X ^ 2 := sq_pos_of_ne_zero hX
  rw [hterm0] at h00
  rcases le_or_gt (1 - X ^ 2) 0 with hle | hgt
  · rw [max_eq_right hle] at h00; nlinarith
  · rw [max_eq_left hgt.le] at h00; nlinarith

/-- Setting `X = (a + N) / (2 * N)` without taking a square root in the unit-normalized row
vector `(√(1 - X ^ 2), X d / s, X g / s, X k / s)` on `(a, d, g, k) = (0, 1, 0, 0)` yields a
unit row vector `r` (`N = s = 1`, `X = 1 / 2`) whose Householder reflection fails to annihilate
the second coordinate (`(rowHouseholder r *ᵥ ![a, d, g, k]) 1 = 1 / 2`). -/
theorem rowHouseholder_eq4_printed_counterexample :
    let a : ℝ := 0
    let d : ℝ := 1
    let g : ℝ := 0
    let k : ℝ := 0
    let s := Real.sqrt (d ^ 2 + g ^ 2 + k ^ 2)
    let N := Real.sqrt (a ^ 2 + d ^ 2 + g ^ 2 + k ^ 2)
    let X := (a + N) / (2 * N)
    let r : Matrix (Fin 1) (Fin 4) ℝ :=
      Matrix.of fun _ j ↦ ![Real.sqrt (1 - X ^ 2), X * d / s, X * g / s, X * k / s] j
    r * rᵀ = 1 ∧ (rowHouseholder r *ᵥ ![a, d, g, k]) 1 = 1 / 2 ∧
      rowHouseholder r *ᵥ ![a, d, g, k] ≠ ![N, 0, 0, 0] := by
  intro a d g k s N X r
  have hs_eq : s = 1 := by simp [s, d, g, k]
  have hN_eq : N = 1 := by simp [N, a, d, g, k]
  have hX_eq : X = 1 / 2 := by simp [X, a, hN_eq]
  have hr_unit : r * rᵀ = 1 := by
    ext i j; fin_cases i; fin_cases j
    simp only [r, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply_eq,
      Fin.sum_univ_four, d, g, k, hs_eq, hX_eq, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    have hsqrt : Real.sqrt (1 - (1 / 2 : ℝ) ^ 2) * Real.sqrt (1 - (1 / 2 : ℝ) ^ 2) = 3 / 4 := by
      rw [← sq, Real.sq_sqrt (by norm_num)]; norm_num
    linarith [hsqrt]
  have hsecond : (rowHouseholder r *ᵥ ![a, d, g, k]) 1 = 1 / 2 := by
    simp only [rowHouseholder_apply, mulVec, dotProduct, r, Matrix.of_apply, Fin.sum_univ_four,
      Matrix.one_apply, a, d, g, k, hs_eq, hX_eq]
    norm_num
  refine ⟨hr_unit, hsecond, fun h ↦ ?_⟩
  have h1 := congrFun h 1
  simp only [hsecond, Matrix.cons_val_one, Matrix.cons_val_zero] at h1
  norm_num at h1

/-! ### 2. Partitioned First-Row and First-Column Elimination -/

/-- Partitioned `(1 + m) × (1 + k)` block matrix separating the `(0, 0)` scalar entry `M₀`,
first-row tail `M_row • V_row`, first-column tail `M_col • V_colᵀ`, and trailing `m × k` block
`M_block`. -/
def partitionedFirstRowCol {m k : ℕ} (M₀ M_row : ℝ) (V_row : Matrix (Fin 1) (Fin k) ℝ)
    (M_col : ℝ) (V_col : Matrix (Fin 1) (Fin m) ℝ) (M_block : Matrix (Fin m) (Fin k) ℝ) :
    Matrix (Fin 1 ⊕ Fin m) (Fin 1 ⊕ Fin k) ℝ :=
  Matrix.fromBlocks (Matrix.of fun _ _ ↦ M₀) (M_row • V_row) (M_col • V_colᵀ) M_block

/-- Definitional expansion of `Papers.«arxiv-0804.4305».partitionedFirstRowCol`. -/
theorem partitionedFirstRowCol_def {m k : ℕ} (M₀ M_row : ℝ) (V_row : Matrix (Fin 1) (Fin k) ℝ)
    (M_col : ℝ) (V_col : Matrix (Fin 1) (Fin m) ℝ) (M_block : Matrix (Fin m) (Fin k) ℝ) :
    partitionedFirstRowCol M₀ M_row V_row M_col V_col M_block =
      Matrix.fromBlocks (Matrix.of fun _ _ ↦ M₀) (M_row • V_row) (M_col • V_colᵀ) M_block := by
  rfl

@[simp, grind =]
theorem partitionedFirstRowCol_inl_inl {m k : ℕ} (M₀ M_row : ℝ)
    (V_row : Matrix (Fin 1) (Fin k) ℝ) (M_col : ℝ) (V_col : Matrix (Fin 1) (Fin m) ℝ)
    (M_block : Matrix (Fin m) (Fin k) ℝ) (i j : Fin 1) :
    partitionedFirstRowCol M₀ M_row V_row M_col V_col M_block (Sum.inl i) (Sum.inl j) = M₀ := by
  rfl

@[simp, grind =]
theorem partitionedFirstRowCol_inl_inr {m k : ℕ} (M₀ M_row : ℝ)
    (V_row : Matrix (Fin 1) (Fin k) ℝ) (M_col : ℝ) (V_col : Matrix (Fin 1) (Fin m) ℝ)
    (M_block : Matrix (Fin m) (Fin k) ℝ) (i : Fin 1) (j : Fin k) :
    partitionedFirstRowCol M₀ M_row V_row M_col V_col M_block (Sum.inl i) (Sum.inr j) =
      M_row * V_row i j := by
  rfl

@[simp, grind =]
theorem partitionedFirstRowCol_inr_inl {m k : ℕ} (M₀ M_row : ℝ)
    (V_row : Matrix (Fin 1) (Fin k) ℝ) (M_col : ℝ) (V_col : Matrix (Fin 1) (Fin m) ℝ)
    (M_block : Matrix (Fin m) (Fin k) ℝ) (i : Fin m) (j : Fin 1) :
    partitionedFirstRowCol M₀ M_row V_row M_col V_col M_block (Sum.inr i) (Sum.inl j) =
      M_col * V_col j i := by
  rfl

@[simp, grind =]
theorem partitionedFirstRowCol_inr_inr {m k : ℕ} (M₀ M_row : ℝ)
    (V_row : Matrix (Fin 1) (Fin k) ℝ) (M_col : ℝ) (V_col : Matrix (Fin 1) (Fin m) ℝ)
    (M_block : Matrix (Fin m) (Fin k) ℝ) (i : Fin m) (j : Fin k) :
    partitionedFirstRowCol M₀ M_row V_row M_col V_col M_block (Sum.inr i) (Sum.inr j) =
      M_block i j := by
  rfl

/-- Partitioned `(1 + m) × (1 + m)` reflection matrix `H_M` eliminating the first-column tail
`M_col • V_colᵀ` of `Papers.«arxiv-0804.4305».partitionedFirstRowCol`. -/
noncomputable def colElimHouseholder {m : ℕ} (M₀ M_col : ℝ) (V_col : Matrix (Fin 1) (Fin m) ℝ) :
    Matrix (Fin 1 ⊕ Fin m) (Fin 1 ⊕ Fin m) ℝ :=
  (1 / Real.sqrt (M₀ ^ 2 + M_col ^ 2)) •
    Matrix.fromBlocks (Matrix.of fun _ _ ↦ M₀) (M_col • V_col) (M_col • V_colᵀ)
      (-Real.sqrt (M₀ ^ 2 + M_col ^ 2) • (1 : Matrix (Fin m) (Fin m) ℝ) +
        (Real.sqrt (M₀ ^ 2 + M_col ^ 2) - M₀) • (V_colᵀ * V_col))

/-- Definitional expansion of `Papers.«arxiv-0804.4305».colElimHouseholder`. -/
theorem colElimHouseholder_def {m : ℕ} (M₀ M_col : ℝ) (V_col : Matrix (Fin 1) (Fin m) ℝ) :
    colElimHouseholder M₀ M_col V_col =
      (1 / Real.sqrt (M₀ ^ 2 + M_col ^ 2)) •
        Matrix.fromBlocks (Matrix.of fun _ _ ↦ M₀) (M_col • V_col) (M_col • V_colᵀ)
          (-Real.sqrt (M₀ ^ 2 + M_col ^ 2) • (1 : Matrix (Fin m) (Fin m) ℝ) +
            (Real.sqrt (M₀ ^ 2 + M_col ^ 2) - M₀) • (V_colᵀ * V_col)) := by
  rfl

@[simp, grind =]
theorem colElimHouseholder_inl_inl {m : ℕ} (M₀ M_col : ℝ) (V_col : Matrix (Fin 1) (Fin m) ℝ)
    (i j : Fin 1) :
    colElimHouseholder M₀ M_col V_col (Sum.inl i) (Sum.inl j) =
      (Real.sqrt (M₀ ^ 2 + M_col ^ 2))⁻¹ * M₀ := by
  simp [colElimHouseholder]

@[simp, grind =]
theorem colElimHouseholder_inl_inr {m : ℕ} (M₀ M_col : ℝ) (V_col : Matrix (Fin 1) (Fin m) ℝ)
    (i : Fin 1) (j : Fin m) :
    colElimHouseholder M₀ M_col V_col (Sum.inl i) (Sum.inr j) =
      (Real.sqrt (M₀ ^ 2 + M_col ^ 2))⁻¹ * (M_col * V_col i j) := by
  simp [colElimHouseholder]

@[simp, grind =]
theorem colElimHouseholder_inr_inl {m : ℕ} (M₀ M_col : ℝ) (V_col : Matrix (Fin 1) (Fin m) ℝ)
    (i : Fin m) (j : Fin 1) :
    colElimHouseholder M₀ M_col V_col (Sum.inr i) (Sum.inl j) =
      (Real.sqrt (M₀ ^ 2 + M_col ^ 2))⁻¹ * (M_col * V_col j i) := by
  simp [colElimHouseholder]

@[simp, grind =]
theorem colElimHouseholder_inr_inr {m : ℕ} (M₀ M_col : ℝ) (V_col : Matrix (Fin 1) (Fin m) ℝ)
    (i j : Fin m) :
    colElimHouseholder M₀ M_col V_col (Sum.inr i) (Sum.inr j) =
      (Real.sqrt (M₀ ^ 2 + M_col ^ 2))⁻¹ *
        (-Real.sqrt (M₀ ^ 2 + M_col ^ 2) * (1 : Matrix (Fin m) (Fin m) ℝ) i j +
          (Real.sqrt (M₀ ^ 2 + M_col ^ 2) - M₀) * (V_colᵀ * V_col) i j) := by
  simp [colElimHouseholder]

/-- Every `Papers.«arxiv-0804.4305».colElimHouseholder` matrix is symmetric. -/
theorem isSymm_colElimHouseholder {m : ℕ} (M₀ M_col : ℝ) (V_col : Matrix (Fin 1) (Fin m) ℝ) :
    (colElimHouseholder M₀ M_col V_col).IsSymm := by
  rw [IsSymm, colElimHouseholder_def, transpose_smul, fromBlocks_transpose]
  congr 1
  have h11 : (Matrix.of fun (_ _ : Fin 1) ↦ M₀)ᵀ = Matrix.of fun _ _ ↦ M₀ := by ext _ _; rfl
  have h22 : (-Real.sqrt (M₀ ^ 2 + M_col ^ 2) • (1 : Matrix (Fin m) (Fin m) ℝ) +
      (Real.sqrt (M₀ ^ 2 + M_col ^ 2) - M₀) • (V_colᵀ * V_col))ᵀ =
      -Real.sqrt (M₀ ^ 2 + M_col ^ 2) • (1 : Matrix (Fin m) (Fin m) ℝ) +
        (Real.sqrt (M₀ ^ 2 + M_col ^ 2) - M₀) • (V_colᵀ * V_col) := by
    rw [transpose_add, transpose_smul, transpose_smul, transpose_one, transpose_mul,
      transpose_transpose]
  rw [h11, transpose_smul, transpose_transpose, transpose_smul, h22]

/-- Transposing `Papers.«arxiv-0804.4305».colElimHouseholder` leaves it unchanged. -/
@[simp, grind =]
theorem colElimHouseholder_transpose {m : ℕ} (M₀ M_col : ℝ) (V_col : Matrix (Fin 1) (Fin m) ℝ) :
    (colElimHouseholder M₀ M_col V_col)ᵀ = colElimHouseholder M₀ M_col V_col :=
  (isSymm_colElimHouseholder M₀ M_col V_col).eq

private lemma finOne_const_mul_left {k : ℕ} (c : ℝ) (A : Matrix (Fin 1) (Fin k) ℝ) :
    (Matrix.of fun (_ _ : Fin 1) ↦ c) * A = c • A := by
  ext i j; fin_cases i; simp [Matrix.mul_apply]

private lemma finOne_const_mul_right {m : ℕ} (A : Matrix (Fin m) (Fin 1) ℝ) (c : ℝ) :
    A * (Matrix.of fun (_ _ : Fin 1) ↦ c) = c • A := by
  ext i j; fin_cases j; simp [Matrix.mul_apply, mul_comm]

private lemma finOne_const_eq_smul_one (c : ℝ) :
    (Matrix.of fun (_ _ : Fin 1) ↦ c) = c • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  ext i j; fin_cases i; fin_cases j; simp

private lemma colElimHouseholder_sum_sq_pos {M₀ M_col : ℝ} (hN : M₀ ≠ 0 ∨ M_col ≠ 0) :
    0 < M₀ ^ 2 + M_col ^ 2 := by
  rcases hN with h0 | hc
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h0) (sq_nonneg _)
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hc)

/-- When `V_col` is a unit row vector (`V_col * V_colᵀ = 1`) and `(M₀, M_col) ≠ (0, 0)`,
`Papers.«arxiv-0804.4305».colElimHouseholder M₀ M_col V_col` is involutive. -/
theorem colElimHouseholder_mul_self {m : ℕ} {M₀ M_col : ℝ} {V_col : Matrix (Fin 1) (Fin m) ℝ}
    (hV : V_col * V_colᵀ = 1) (hN : M₀ ≠ 0 ∨ M_col ≠ 0) :
    colElimHouseholder M₀ M_col V_col * colElimHouseholder M₀ M_col V_col = 1 := by
  set N := Real.sqrt (M₀ ^ 2 + M_col ^ 2)
  have hsum_pos : 0 < M₀ ^ 2 + M_col ^ 2 := colElimHouseholder_sum_sq_pos hN
  have hN_pos : 0 < N := Real.sqrt_pos.mpr hsum_pos
  have hN_sq : N ^ 2 = M₀ ^ 2 + M_col ^ 2 := Real.sq_sqrt hsum_pos.le
  set D : Matrix (Fin m) (Fin m) ℝ :=
    -N • (1 : Matrix (Fin m) (Fin m) ℝ) + (N - M₀) • (V_colᵀ * V_col)
  rw [colElimHouseholder_def, Matrix.smul_mul, Matrix.mul_smul, smul_smul, fromBlocks_multiply]
  have h11 : (Matrix.of fun (_ _ : Fin 1) ↦ M₀) * (Matrix.of fun (_ _ : Fin 1) ↦ M₀) +
      (M_col • V_col) * (M_col • V_colᵀ) = N ^ 2 • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [finOne_const_mul_left, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hV,
      finOne_const_eq_smul_one, smul_smul, ← add_smul, ← sq, ← sq, hN_sq]
  have h12 : (Matrix.of fun (_ _ : Fin 1) ↦ M₀) * (M_col • V_col) + (M_col • V_col) * D = 0 := by
    have hPV : V_col * (V_colᵀ * V_col) = V_col := by rw [← Matrix.mul_assoc, hV, Matrix.one_mul]
    rw [finOne_const_mul_left, smul_smul]
    simp only [D, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, hPV,
      smul_smul, ← add_smul]
    rw [show M₀ * M_col + (-N * M_col + (N - M₀) * M_col) = 0 by ring, zero_smul]
  have h21 : (M_col • V_colᵀ) * (Matrix.of fun (_ _ : Fin 1) ↦ M₀) +
      D * (M_col • V_colᵀ) = 0 := by
    have hVP : (V_colᵀ * V_col) * V_colᵀ = V_colᵀ := by rw [Matrix.mul_assoc, hV, Matrix.mul_one]
    rw [finOne_const_mul_right, smul_smul]
    simp only [D, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, hVP,
      smul_smul, ← add_smul]
    rw [show M₀ * M_col + M_col * (-N + (N - M₀)) = 0 by ring, zero_smul]
  have h22 : (M_col • V_colᵀ) * (M_col • V_col) + D * D =
      N ^ 2 • (1 : Matrix (Fin m) (Fin m) ℝ) := by
    have hPP : (V_colᵀ * V_col) * (V_colᵀ * V_col) = V_colᵀ * V_col := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc V_col, hV, Matrix.one_mul]
    simp only [D, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, hPP, smul_add, smul_smul]
    rw [show M_col * M_col = N ^ 2 - M₀ ^ 2 by linarith [hN_sq]]
    module
  rw [h11, h12, h21, h22]
  have hscale : (1 / N * (1 / N)) * N ^ 2 = 1 := by field_simp [hN_pos.ne']
  change (1 / N * (1 / N)) • Matrix.fromBlocks (N ^ 2 • (1 : Matrix (Fin 1) (Fin 1) ℝ)) 0 0
    (N ^ 2 • (1 : Matrix (Fin m) (Fin m) ℝ)) = 1
  rw [fromBlocks_smul, smul_zero, smul_zero, smul_smul, smul_smul, hscale, one_smul, one_smul,
    fromBlocks_one]

/-- When `V_col * V_colᵀ = 1` and `(M₀, M_col) ≠ (0, 0)`,
`Papers.«arxiv-0804.4305».colElimHouseholder M₀ M_col V_col` belongs to
`Matrix.orthogonalGroup`. -/
theorem colElimHouseholder_mem_orthogonalGroup {m : ℕ} {M₀ M_col : ℝ}
    {V_col : Matrix (Fin 1) (Fin m) ℝ} (hV : V_col * V_colᵀ = 1) (hN : M₀ ≠ 0 ∨ M_col ≠ 0) :
    colElimHouseholder M₀ M_col V_col ∈ Matrix.orthogonalGroup (Fin 1 ⊕ Fin m) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff, colElimHouseholder_transpose]
  exact colElimHouseholder_mul_self hV hN

/-- **Block product for first-column Householder elimination**: when `V_col * V_colᵀ = 1` and
`(M₀, M_col) ≠ (0, 0)`, left-multiplying `partitionedFirstRowCol` by `colElimHouseholder`
replaces the `(1, 1)` block by `N = √(M₀ ^ 2 + M_col ^ 2)`, annihilates the `(2, 1)` block,
sets the `(1, 2)` block to `(1 / N) • (M₀ • (M_row • V_row) + M_col • (V_col * M_block))`, and
sets the `(2, 2)` block to
`(1 / N) • ((M_col * M_row) • (V_colᵀ * V_row) - N • M_block +
  (N - M₀) • (V_colᵀ * V_col * M_block))`. -/
theorem colElimHouseholder_mul_partitionedFirstRowCol {m k : ℕ} {M₀ M_row M_col : ℝ}
    {V_row : Matrix (Fin 1) (Fin k) ℝ} {V_col : Matrix (Fin 1) (Fin m) ℝ}
    {M_block : Matrix (Fin m) (Fin k) ℝ} (hV : V_col * V_colᵀ = 1) (hN : M₀ ≠ 0 ∨ M_col ≠ 0) :
    let N := Real.sqrt (M₀ ^ 2 + M_col ^ 2)
    colElimHouseholder M₀ M_col V_col *
        partitionedFirstRowCol M₀ M_row V_row M_col V_col M_block =
      Matrix.fromBlocks (Matrix.of fun _ _ ↦ N)
        ((1 / N) • (M₀ • (M_row • V_row) + M_col • (V_col * M_block)))
        0
        ((1 / N) • ((M_col * M_row) • (V_colᵀ * V_row) - N • M_block +
          (N - M₀) • (V_colᵀ * V_col * M_block))) := by
  intro N
  have hsum_pos : 0 < M₀ ^ 2 + M_col ^ 2 := colElimHouseholder_sum_sq_pos hN
  have hN_pos : 0 < N := Real.sqrt_pos.mpr hsum_pos
  have hN_sq : N ^ 2 = M₀ ^ 2 + M_col ^ 2 := Real.sq_sqrt hsum_pos.le
  rw [colElimHouseholder_def, partitionedFirstRowCol_def, Matrix.smul_mul, fromBlocks_multiply,
    fromBlocks_smul]
  have h11 : (1 / N) •
      ((Matrix.of fun (_ _ : Fin 1) ↦ M₀) * (Matrix.of fun (_ _ : Fin 1) ↦ M₀) +
        (M_col • V_col) * (M_col • V_colᵀ)) = Matrix.of fun _ _ ↦ N := by
    rw [finOne_const_mul_left, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hV,
      finOne_const_eq_smul_one, smul_smul, ← add_smul, ← sq, ← sq, ← hN_sq, smul_smul,
      show (1 / N) * N ^ 2 = N by field_simp [hN_pos.ne']]
    ext i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0, Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul, mul_one, Matrix.of_apply]
  have h12 : (Matrix.of fun (_ _ : Fin 1) ↦ M₀) * (M_row • V_row) + (M_col • V_col) * M_block =
      M₀ • (M_row • V_row) + M_col • (V_col * M_block) := by
    rw [finOne_const_mul_left, Matrix.smul_mul]
  have h21 : (1 / N) • ((M_col • V_colᵀ) * (Matrix.of fun (_ _ : Fin 1) ↦ M₀) +
      (-N • (1 : Matrix (Fin m) (Fin m) ℝ) + (N - M₀) • (V_colᵀ * V_col)) *
        (M_col • V_colᵀ)) = 0 := by
    have hVP : (V_colᵀ * V_col) * V_colᵀ = V_colᵀ := by rw [Matrix.mul_assoc, hV, Matrix.mul_one]
    rw [finOne_const_mul_right, smul_smul]
    simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, hVP, smul_smul,
      ← add_smul]
    rw [show M₀ * M_col + M_col * (-N + (N - M₀)) = 0 by ring, mul_zero, zero_smul]
  have h22 : (M_col • V_colᵀ) * (M_row • V_row) +
      (-N • (1 : Matrix (Fin m) (Fin m) ℝ) + (N - M₀) • (V_colᵀ * V_col)) * M_block =
      (M_col * M_row) • (V_colᵀ * V_row) - N • M_block +
        (N - M₀) • (V_colᵀ * V_col * M_block) := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.add_mul, Matrix.smul_mul,
      Matrix.smul_mul, Matrix.one_mul, neg_smul]
    module
  rw [h11, h12, h21, h22]

/-- On `M₀ = 3, M_col = 4, M_row = 1, V_row = 1, V_col = 1, M_block = 0` (`N = 5`), the
`(Sum.inl 0, Sum.inr 0)` entry of `colElimHouseholder * partitionedFirstRowCol` equals `3 / 5`,
and in particular differs from `-M_col * M_row / N = -4 / 5`. -/
theorem colElimHouseholder_eq6_printed_counterexample :
    let M₀ : ℝ := 3
    let M_col : ℝ := 4
    let M_row : ℝ := 1
    let V_row : Matrix (Fin 1) (Fin 1) ℝ := 1
    let V_col : Matrix (Fin 1) (Fin 1) ℝ := 1
    let M_block : Matrix (Fin 1) (Fin 1) ℝ := 0
    let N := Real.sqrt (M₀ ^ 2 + M_col ^ 2)
    V_col * V_colᵀ = 1 ∧ N = 5 ∧
      (colElimHouseholder M₀ M_col V_col *
          partitionedFirstRowCol M₀ M_row V_row M_col V_col M_block)
        (Sum.inl 0) (Sum.inr 0) = 3 / 5 ∧
      (colElimHouseholder M₀ M_col V_col *
          partitionedFirstRowCol M₀ M_row V_row M_col V_col M_block)
        (Sum.inl 0) (Sum.inr 0) ≠ -M_col * M_row / N := by
  intro M₀ M_col M_row V_row V_col M_block N
  have hV : V_col * V_colᵀ = 1 := by simp [V_col]
  have hN : N = 5 := by
    simp only [N, M₀, M_col]
    rw [show (3 : ℝ) ^ 2 + 4 ^ 2 = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hmul := colElimHouseholder_mul_partitionedFirstRowCol
    (M₀ := M₀) (M_row := M_row) (M_col := M_col) (V_row := V_row) (V_col := V_col)
    (M_block := M_block) hV (Or.inl (by norm_num [M₀]))
  have h12 : (colElimHouseholder M₀ M_col V_col *
      partitionedFirstRowCol M₀ M_row V_row M_col V_col M_block)
      (Sum.inl 0) (Sum.inr 0) = 3 / 5 := by
    rw [hmul, fromBlocks_apply₁₂]
    simp only [M₀, M_row, M_col, V_row, V_col, M_block, one_div, Fin.isValue, Matrix.smul_apply,
      Matrix.add_apply, smul_eq_mul]
    rw [show (3 : ℝ) ^ 2 + 4 ^ 2 = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  refine ⟨hV, hN, h12, ?_⟩
  rw [h12, hN]
  norm_num [M_col, M_row]

end RowHouseholder

end Papers.arxiv_0804_4305
