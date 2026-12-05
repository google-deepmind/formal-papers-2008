module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Alvaro Francisco Huertas-Rosero,
"An Algorithm for Singular Value Decomposition of Matrices in Blocks", arXiv:0804.4305 (v2,
DCS Technical Report TR-2008-269, 2008-06-07), https://arxiv.org/abs/0804.4305.
Original paper copyright (c) 2008 Alvaro Francisco Huertas-Rosero, licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties (see Sections 5-6 of
https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements and
proof translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Bidiagonal
public import PaperLib.NumericalAnalysis.LinearAlgebra.Householder
public import Mathlib.LinearAlgebra.Matrix.Rank

import TauCeti.Analysis.Matrix.SingularValues

/-!
# Two-Sided Householder Bidiagonalization and Iterative Bidiagonal QR Sweep

Formalization of Section 2.1 (lines 89–98) and Section 2.2 (lines 100–120) of Alvaro Francisco
Huertas-Rosero, *An Algorithm for Singular Value Decomposition of Matrices in Blocks*
(`arXiv:0804.4305v2`, `SVD_block_algorithm.tex`): unconditional two-sided orthogonal upper
bidiagonalization of arbitrary real rectangular matrices in at most `2 * min m n - 1` Householder
reflection steps and one-step orthogonal QR sweeps on square matrices, together with
singular-value preservation, Frobenius-norm conservation, row-0 squared-norm concentration at
`(B * Q) 0 0 ^ 2`, and counterexamples to the literal line-119 claim that every diagonal entry's
square increases already after `B * Q` and after `Qᵀ * B * Q`.

## Main declarations

* **Two-sided Householder bidiagonalization**:
  `Papers.«arxiv-0804.4305».exists_householder_steps_isUpperBidiagonal`,
  `Papers.«arxiv-0804.4305».exists_orthogonal_isUpperBidiagonal`.
* **Iterative bidiagonal sweep**:
  `Papers.«arxiv-0804.4305».bidiagSweep_exists_orthogonal_isLowerTriangular`,
  `Papers.«arxiv-0804.4305».bidiagSweep_singularValues_eq`,
  `Papers.«arxiv-0804.4305».bidiagSweep_frobenius_sq_eq`,
  `Papers.«arxiv-0804.4305».bidiagSweep_trace_transpose_mul_self_eq`,
  `Papers.«arxiv-0804.4305».bidiagSweep_row_norm_sq_eq`,
  `Papers.«arxiv-0804.4305».bidiagSweep_top_diag_sq_eq`,
  `Papers.«arxiv-0804.4305».bidiagSweep_line119_rightStep_counterexample`,
  `Papers.«arxiv-0804.4305».bidiagSweep_line119_counterexample`.

## Source correspondence

Corresponds to `SVD_block_algorithm.tex` (`arXiv:0804.4305v2`):
* Section 2.1 (lines 89–98):
  `Papers.«arxiv-0804.4305».exists_householder_steps_isUpperBidiagonal`,
  `Papers.«arxiv-0804.4305».exists_orthogonal_isUpperBidiagonal`.
* Section 2.2 (lines 100–120):
  `Papers.«arxiv-0804.4305».bidiagSweep_exists_orthogonal_isLowerTriangular`,
  `Papers.«arxiv-0804.4305».bidiagSweep_singularValues_eq`,
  `Papers.«arxiv-0804.4305».bidiagSweep_frobenius_sq_eq`,
  `Papers.«arxiv-0804.4305».bidiagSweep_trace_transpose_mul_self_eq`,
  `Papers.«arxiv-0804.4305».bidiagSweep_row_norm_sq_eq`,
  `Papers.«arxiv-0804.4305».bidiagSweep_top_diag_sq_eq`, and line 119
  (`Papers.«arxiv-0804.4305».bidiagSweep_line119_rightStep_counterexample`,
  `Papers.«arxiv-0804.4305».bidiagSweep_line119_counterexample`).

## Formalization Notes

* **Section 2.2 (line 119)**: Printed claim that every diagonal entry's square increases in each
  step fails on the `(1, 1)` entry of full-rank upper-bidiagonal `[[1, 1], [0, 1]]` already on
  the right lower-triangularization step (`((B * Q) 1 1) ^ 2 = 1 / 2 < 1`,
  `Papers.«arxiv-0804.4305».bidiagSweep_line119_rightStep_counterexample`) and after the full
  congruence (`((Qᵀ * B * Q) 1 1) ^ 2 = 1 / 4 < 1`,
  `Papers.«arxiv-0804.4305».bidiagSweep_line119_counterexample`).
-/

public section

namespace Papers.arxiv_0804_4305

open Matrix
open scoped InnerProductSpace Matrix

/-! ### 1. Two-Sided Orthogonal Bidiagonalization -/

section Bidiagonalization

private def liftOrthogonal {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun i j ↦
    Fin.cases (Fin.cases 1 (fun _ ↦ 0) j) (fun i' ↦ Fin.cases 0 (fun j' ↦ U i' j') j) i

@[simp] private lemma liftOrthogonal_zero_zero {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ) :
    liftOrthogonal U 0 0 = 1 := rfl
@[simp] private lemma liftOrthogonal_zero_succ {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ)
    (j : Fin n) : liftOrthogonal U 0 j.succ = 0 := rfl
@[simp] private lemma liftOrthogonal_succ_zero {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ)
    (i : Fin n) : liftOrthogonal U i.succ 0 = 0 := rfl
@[simp] private lemma liftOrthogonal_succ_succ {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ)
    (i j : Fin n) : liftOrthogonal U i.succ j.succ = U i j := rfl

private lemma liftOrthogonal_transpose {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ) :
    (liftOrthogonal U)ᵀ = liftOrthogonal Uᵀ := by
  ext i j; cases i using Fin.cases <;> cases j using Fin.cases <;> simp

private lemma liftOrthogonal_mul {n : ℕ} (U V : Matrix (Fin n) (Fin n) ℝ) :
    liftOrthogonal U * liftOrthogonal V = liftOrthogonal (U * V) := by
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_succ]
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp [Matrix.mul_apply]

private lemma liftOrthogonal_one {n : ℕ} :
    liftOrthogonal (1 : Matrix (Fin n) (Fin n) ℝ) = 1 := by
  ext i j; cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [Matrix.one_apply, Fin.succ_ne_zero, Ne.symm (Fin.succ_ne_zero _)]

private lemma liftOrthogonal_mem_orthogonalGroup {n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    liftOrthogonal U ∈ Matrix.orthogonalGroup (Fin (n + 1)) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff, liftOrthogonal_transpose, liftOrthogonal_mul,
    (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hU, liftOrthogonal_one]

private lemma liftOrthogonal_mulVec_single_zero {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ) :
    liftOrthogonal U *ᵥ Pi.single 0 1 = Pi.single 0 1 := by
  ext i; cases i using Fin.cases <;> simp [mulVec, dotProduct, Fin.sum_univ_succ]

private noncomputable def liftVec {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin (n + 1)) :=
  WithLp.toLp 2 (Fin.cases 0 (fun i ↦ v.ofLp i))

private lemma liftVec_zero {n : ℕ} : liftVec (0 : EuclideanSpace ℝ (Fin n)) = 0 := by
  ext i; cases i using Fin.cases <;> simp [liftVec]

private lemma liftVec_eq_zero {n : ℕ} {v : EuclideanSpace ℝ (Fin n)} :
    liftVec v = 0 ↔ v = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ liftVec_zero⟩
  ext i
  have hi := congrArg (fun w : EuclideanSpace ℝ (Fin (n + 1)) ↦ w.ofLp i.succ) h
  simpa [liftVec] using hi

private lemma norm_sq_liftVec {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    ‖liftVec v‖ ^ 2 = ‖v‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
  simp [liftVec]

private lemma liftOrthogonal_householder {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    liftOrthogonal (Matrix.householder v) = Matrix.householder (liftVec v) := by
  by_cases hv : v = 0
  · simp [hv, liftVec_zero, liftOrthogonal_one]
  · have hlv : liftVec v ≠ 0 := fun h ↦ hv (liftVec_eq_zero.mp h)
    ext i j
    rw [Matrix.householder_of_ne_zero hv, Matrix.householder_of_ne_zero hlv, norm_sq_liftVec]
    cases i using Fin.cases <;> cases j using Fin.cases <;>
      simp [liftOrthogonal, liftVec, Matrix.one_apply, Matrix.vecMulVec_apply,
        Fin.succ_ne_zero, Ne.symm (Fin.succ_ne_zero _)]

private lemma liftOrthogonal_list_prod {n : ℕ} (L : List (Matrix (Fin n) (Fin n) ℝ)) :
    (L.map liftOrthogonal).prod = liftOrthogonal L.prod := by
  induction L with
  | nil => simp [liftOrthogonal_one]
  | cons A As ih => simp [ih, liftOrthogonal_mul]

private lemma list_prod_householder_liftVec {n k : ℕ} (u : Fin k → EuclideanSpace ℝ (Fin n)) :
    (List.ofFn fun i ↦ Matrix.householder (liftVec (u i))).prod =
      liftOrthogonal (List.ofFn fun i ↦ Matrix.householder (u i)).prod := by
  have hmap : (List.ofFn fun i ↦ Matrix.householder (liftVec (u i))) =
      (List.ofFn fun i ↦ Matrix.householder (u i)).map liftOrthogonal := by
    simp [List.map_ofFn, Function.comp_def, liftOrthogonal_householder]
  rw [hmap, liftOrthogonal_list_prod]

private lemma householder_mem_orthogonalGroup {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    Matrix.householder v ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff]
  simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
    (Matrix.mem_unitaryGroup_iff.mp (Matrix.householder_mem_unitaryGroup v))

private lemma list_prod_householder_mem_orthogonalGroup {n k : ℕ}
    (u : Fin k → EuclideanSpace ℝ (Fin n)) :
    (List.ofFn fun i ↦ Matrix.householder (u i)).prod ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
  refine Submonoid.list_prod_mem _ fun M hM ↦ ?_
  rw [List.mem_ofFn] at hM
  obtain ⟨i, rfl⟩ := hM
  exact householder_mem_orthogonalGroup (u i)

private lemma exists_householder_transpose_mulVec_eq_single {m : ℕ} (x : Fin (m + 1) → ℝ) :
    ∃ v : EuclideanSpace ℝ (Fin (m + 1)), ∃ α : ℝ,
      (Matrix.householder v)ᵀ *ᵥ x = α • Pi.single 0 1 := by
  let xL : EuclideanSpace ℝ (Fin (m + 1)) := WithLp.toLp 2 x
  let v := Matrix.householderElimVec 0 xL
  refine ⟨v, Matrix.householderTarget 0 xL, ?_⟩
  have hHx : Matrix.householder v *ᵥ x = Matrix.householderTarget 0 xL • Pi.single 0 1 := by
    simpa [v, xL, Matrix.toLpLin_apply] using
      congrArg WithLp.ofLp (Matrix.householder_householderElimVec_toEuclideanLin 0 xL)
  have hHT : (Matrix.householder v)ᵀ = Matrix.householder v := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using Matrix.conjTranspose_householder v
  rwa [hHT]

private lemma exists_householder_steps_isUpperBidiagonal_aux :
    ∀ (n m : ℕ) (hmn : 0 < min m n) (A : Matrix (Fin m) (Fin n) ℝ),
      ∃ (kL kR : ℕ) (uL : Fin kL → EuclideanSpace ℝ (Fin m))
        (uR : Fin kR → EuclideanSpace ℝ (Fin n)),
        kL + kR ≤ 2 * min m n - 1 ∧
        let U := (List.ofFn fun i ↦ Matrix.householder (uL i)).prod
        let V := (List.ofFn fun j ↦ Matrix.householder (uR j)).prod
        V *ᵥ Pi.single ⟨0, (Nat.lt_min.mp hmn).2⟩ 1 = Pi.single ⟨0, (Nat.lt_min.mp hmn).2⟩ 1 ∧
        (Uᵀ * A * V).IsUpperBidiagonal
  | 0, _, hmn, _ => absurd hmn (by simp)
  | _, 0, hmn, _ => absurd hmn (by simp)
  | 1, m' + 1, _, A => by
    obtain ⟨vL, α, hL⟩ := exists_householder_transpose_mulVec_eq_single (fun i ↦ A i 0)
    refine ⟨1, 0, fun _ ↦ vL, Fin.elim0, by simp, ?_, ?_⟩
    · simp only [List.ofFn_zero, List.prod_nil, one_mulVec]
    · simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one,
        Matrix.mul_one]
      rw [isUpperBidiagonal_iff]
      intro i j hij
      fin_cases j
      have hi0 : i ≠ 0 := fun h ↦ by simp [h] at hij
      change ((Matrix.householder vL)ᵀ * A) i 0 = 0
      have hentry :
          ((Matrix.householder vL)ᵀ * A) i 0 = ((Matrix.householder vL)ᵀ *ᵥ fun k ↦ A k 0) i := by
        simp [Matrix.mul_apply, mulVec, dotProduct]
      rw [hentry, hL, Pi.smul_apply, Pi.single_eq_of_ne hi0, smul_zero]
  | n' + 2, 1, _, A => by
    obtain ⟨vR, β, hR⟩ :=
      exists_householder_transpose_mulVec_eq_single (fun j : Fin (n' + 1) ↦ A 0 j.succ)
    refine ⟨0, 1, Fin.elim0, fun _ ↦ liftVec vR, by simp, ?_, ?_⟩
    · simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one,
        ← liftOrthogonal_householder]
      exact liftOrthogonal_mulVec_single_zero _
    · simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one,
        Matrix.transpose_one, Matrix.one_mul, ← liftOrthogonal_householder]
      rw [isUpperBidiagonal_iff]
      intro i j hij
      fin_cases i
      cases j using Fin.cases with
      | zero => simp at hij
      | succ j' =>
        cases j' using Fin.cases with
        | zero => simp at hij
        | succ j'' =>
          change (A * liftOrthogonal (Matrix.householder vR)) 0 j''.succ.succ = 0
          have h1 : (A * liftOrthogonal (Matrix.householder vR)) 0 j''.succ.succ =
              ((Matrix.householder vR)ᵀ *ᵥ fun k : Fin (n' + 1) ↦ A 0 k.succ) j''.succ := by
            rw [Matrix.mul_apply, Fin.sum_univ_succ]
            simp only [liftOrthogonal_zero_succ, mul_zero, zero_add, liftOrthogonal_succ_succ,
              mulVec, dotProduct, Matrix.transpose_apply]
            exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
          rw [h1, hR, Pi.smul_apply, Pi.single_eq_of_ne (Fin.succ_ne_zero j''), smul_zero]
  | n' + 2, m' + 2, _, A => by
    obtain ⟨vL, α, hL⟩ := exists_householder_transpose_mulVec_eq_single (fun i ↦ A i 0)
    let U₀ := Matrix.householder vL
    let A₁ := U₀ᵀ * A
    have hA₁_col0 : ∀ i : Fin (m' + 1), A₁ i.succ 0 = 0 := fun i ↦ by
      have h1 : A₁ i.succ 0 = (U₀ᵀ *ᵥ fun k ↦ A k 0) i.succ := by
        simp [A₁, Matrix.mul_apply, mulVec, dotProduct]
      rw [h1, hL, Pi.smul_apply, Pi.single_eq_of_ne (Fin.succ_ne_zero i), smul_zero]
    obtain ⟨vR, β, hR⟩ :=
      exists_householder_transpose_mulVec_eq_single (fun j : Fin (n' + 1) ↦ A₁ 0 j.succ)
    let V₀ := Matrix.householder vR
    let A₂ := A₁ * liftOrthogonal V₀
    have hA₂_col0 : ∀ i : Fin (m' + 1), A₂ i.succ 0 = 0 := fun i ↦ by
      dsimp [A₂]; rw [Matrix.mul_apply, Fin.sum_univ_succ]; simp [hA₁_col0 i]
    have hA₂_row0 : ∀ j : Fin n', A₂ 0 j.succ.succ = 0 := fun j ↦ by
      have h1 : A₂ 0 j.succ.succ = (V₀ᵀ *ᵥ fun k : Fin (n' + 1) ↦ A₁ 0 k.succ) j.succ := by
        dsimp [A₂]; rw [Matrix.mul_apply, Fin.sum_univ_succ]
        simp only [liftOrthogonal_zero_succ, mul_zero, zero_add, liftOrthogonal_succ_succ,
          mulVec, dotProduct, Matrix.transpose_apply]
        exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      rw [h1, hR, Pi.smul_apply, Pi.single_eq_of_ne (Fin.succ_ne_zero j), smul_zero]
    let B : Matrix (Fin (m' + 1)) (Fin (n' + 1)) ℝ := Matrix.of fun i j ↦ A₂ i.succ j.succ
    obtain ⟨kL', kR', uL', uR', hcount', hV₁_e0, hB_bidiag⟩ :=
      exists_householder_steps_isUpperBidiagonal_aux (n' + 1) (m' + 1) (by omega) B
    let uL : Fin (kL' + 1) → EuclideanSpace ℝ (Fin (m' + 2)) :=
      Fin.cases vL (fun i ↦ liftVec (uL' i))
    let uR : Fin (kR' + 1) → EuclideanSpace ℝ (Fin (n' + 2)) :=
      Fin.cases (liftVec vR) (fun j ↦ liftVec (uR' j))
    let U₁ := (List.ofFn fun i ↦ Matrix.householder (uL' i)).prod
    let V₁ := (List.ofFn fun j ↦ Matrix.householder (uR' j)).prod
    have hU_prod : (List.ofFn fun i ↦ Matrix.householder (uL i)).prod = U₀ * liftOrthogonal U₁ := by
      rw [List.ofFn_succ, List.prod_cons]
      simp [uL, U₀, U₁, list_prod_householder_liftVec]
    have hV_prod : (List.ofFn fun j ↦ Matrix.householder (uR j)).prod =
        liftOrthogonal V₀ * liftOrthogonal V₁ := by
      rw [List.ofFn_succ, List.prod_cons]
      simp [uR, V₀, V₁, liftOrthogonal_householder, list_prod_householder_liftVec]
    have hV₁_orth : V₁ ∈ Matrix.orthogonalGroup (Fin (n' + 1)) ℝ :=
      list_prod_householder_mem_orthogonalGroup uR'
    have hV₁_e0' : V₁ *ᵥ Pi.single 0 1 = Pi.single 0 1 := hV₁_e0
    have hV₁_T_e0 : ∀ j : Fin n', V₁ 0 j.succ = 0 := fun j ↦ by
      have hTe0 : V₁ᵀ *ᵥ Pi.single 0 1 = Pi.single 0 1 := by
        calc
          V₁ᵀ *ᵥ Pi.single 0 1 = V₁ᵀ *ᵥ (V₁ *ᵥ Pi.single 0 1) := by rw [hV₁_e0']
          _ = (V₁ᵀ * V₁) *ᵥ Pi.single 0 1 := by rw [mulVec_mulVec]
          _ = Pi.single 0 1 := by
            rw [(Matrix.mem_orthogonalGroup_iff' (Fin (n' + 1)) ℝ).mp hV₁_orth, one_mulVec]
      have hentry := congrFun hTe0 j.succ
      rw [mulVec, dotProduct, Fin.sum_univ_succ] at hentry
      simpa [Fin.succ_ne_zero j] using hentry
    refine ⟨kL' + 1, kR' + 1, uL, uR, by omega, ?_, ?_⟩
    · rw [hV_prod]
      change (liftOrthogonal V₀ * liftOrthogonal V₁) *ᵥ Pi.single 0 1 = Pi.single 0 1
      rw [← mulVec_mulVec, liftOrthogonal_mulVec_single_zero, liftOrthogonal_mulVec_single_zero]
    · rw [hU_prod, hV_prod]
      have hC_eq : (U₀ * liftOrthogonal U₁)ᵀ * A * (liftOrthogonal V₀ * liftOrthogonal V₁) =
          (liftOrthogonal U₁)ᵀ * A₂ * liftOrthogonal V₁ := by
        simp [A₂, A₁, Matrix.transpose_mul, Matrix.mul_assoc]
      rw [hC_eq, isUpperBidiagonal_iff]
      intro i j hij
      cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero => simp at hij
        | succ j' =>
          cases j' using Fin.cases with
          | zero => simp at hij
          | succ j'' =>
            rw [Matrix.mul_apply, liftOrthogonal_transpose]
            have hrow0 :
                ∀ k : Fin (n' + 2), ((liftOrthogonal U₁ᵀ) * A₂) 0 k = A₂ 0 k := fun k ↦ by
              rw [Matrix.mul_apply, Fin.sum_univ_succ]; simp
            simp_rw [hrow0]
            rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
            simp only [liftOrthogonal_zero_succ, mul_zero, zero_add, liftOrthogonal_succ_succ]
            rw [hV₁_T_e0 j'', mul_zero, zero_add]
            exact Finset.sum_eq_zero fun k _ ↦ by rw [hA₂_row0 k, zero_mul]
      | succ i' =>
        cases j using Fin.cases with
        | zero =>
          rw [Matrix.mul_apply, Fin.sum_univ_succ]
          simp only [liftOrthogonal_zero_zero, mul_one, liftOrthogonal_succ_zero, mul_zero,
            Finset.sum_const_zero, add_zero, liftOrthogonal_transpose, Matrix.mul_apply]
          rw [Fin.sum_univ_succ]
          simp only [liftOrthogonal_succ_zero, zero_mul, zero_add, liftOrthogonal_succ_succ]
          exact Finset.sum_eq_zero fun k _ ↦ by rw [hA₂_col0 k, mul_zero]
        | succ j' =>
          have hblock : ((liftOrthogonal U₁)ᵀ * A₂ * liftOrthogonal V₁) i'.succ j'.succ =
              (U₁ᵀ * B * V₁) i' j' := by
            rw [Matrix.mul_apply, Fin.sum_univ_succ, liftOrthogonal_transpose]
            simp only [liftOrthogonal_zero_succ, mul_zero, zero_add, liftOrthogonal_succ_succ]
            rw [Matrix.mul_apply]; refine Finset.sum_congr rfl fun k _ ↦ ?_
            congr 1; rw [Matrix.mul_apply, Fin.sum_univ_succ]; simp [B, Matrix.mul_apply]
          rw [hblock]
          exact (isUpperBidiagonal_iff.mp hB_bidiag) i' j'
            ⟨fun h ↦ hij.1 (by simp [h]), fun h ↦ hij.2 (by simp [h])⟩

/-- **Explicit Householder step count for two-sided bidiagonalization**: any real
`m × n` matrix `A` with `0 < min m n` is reduced to upper bidiagonal form `Uᵀ * A * V` by
products `U` and `V` of `kL` left and `kR` right Householder reflections with
`kL + kR ≤ 2 * min m n - 1`. -/
theorem exists_householder_steps_isUpperBidiagonal {m n : ℕ} (hmn : 0 < min m n)
    (A : Matrix (Fin m) (Fin n) ℝ) :
    ∃ (kL kR : ℕ) (uL : Fin kL → EuclideanSpace ℝ (Fin m))
      (uR : Fin kR → EuclideanSpace ℝ (Fin n)),
      kL + kR ≤ 2 * min m n - 1 ∧
      let U := (List.ofFn fun i ↦ Matrix.householder (uL i)).prod
      let V := (List.ofFn fun j ↦ Matrix.householder (uR j)).prod
      U ∈ Matrix.orthogonalGroup (Fin m) ℝ ∧ V ∈ Matrix.orthogonalGroup (Fin n) ℝ ∧
        (Uᵀ * A * V).IsUpperBidiagonal := by
  obtain ⟨kL, kR, uL, uR, hcount, -, hbidiag⟩ :=
    exists_householder_steps_isUpperBidiagonal_aux n m hmn A
  exact ⟨kL, kR, uL, uR, hcount, list_prod_householder_mem_orthogonalGroup uL,
    list_prod_householder_mem_orthogonalGroup uR, hbidiag⟩

/-- **Two-sided Householder bidiagonalization**: every real rectangular matrix
`A : Matrix (Fin m) (Fin n) ℝ` can be brought to upper bidiagonal form `Uᵀ * A * V` by orthogonal
matrices `U` and `V`. -/
theorem exists_orthogonal_isUpperBidiagonal {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    ∃ U ∈ Matrix.orthogonalGroup (Fin m) ℝ, ∃ V ∈ Matrix.orthogonalGroup (Fin n) ℝ,
      (Uᵀ * A * V).IsUpperBidiagonal := by
  rcases Nat.eq_zero_or_pos (min m n) with h0 | hpos
  · refine ⟨1, Submonoid.one_mem _, 1, Submonoid.one_mem _, ?_⟩
    rcases Nat.min_eq_zero_iff.mp h0 with rfl | rfl
    · rw [isUpperBidiagonal_iff]; intro i; exact Fin.elim0 i
    · rw [isUpperBidiagonal_iff]; intro _ j; exact Fin.elim0 j
  · obtain ⟨_, _, uL, uR, -, hU, hV, hbidiag⟩ := exists_householder_steps_isUpperBidiagonal hpos A
    exact ⟨_, hU, _, hV, hbidiag⟩

end Bidiagonalization

/-! ### 2. Iterative Bidiagonal Orthogonal Sweep -/

section BidiagonalSweep

private lemma mem_unitaryGroup_of_mem_orthogonalGroup {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ) : Q ∈ Matrix.unitaryGroup (Fin n) ℝ := by
  rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
  exact (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hQ

/-- **Orthogonal right lower-triangularization**: for any square real matrix
`B : Matrix (Fin n) (Fin n) ℝ`, there exists an orthogonal matrix `Q` such that `B * Q` is lower
triangular. -/
theorem bidiagSweep_exists_orthogonal_isLowerTriangular {n : ℕ}
    (B : Matrix (Fin n) (Fin n) ℝ) :
    ∃ Q ∈ Matrix.orthogonalGroup (Fin n) ℝ, (B * Q).IsLowerTriangular := by
  obtain ⟨Q, hQ, R, hR_trap, -, hBt⟩ := exists_qr_factorization Bᵀ
  have hQ_orth : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]
    simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      (Matrix.mem_unitaryGroup_iff.mp hQ)
  have hB : B = Rᵀ * Qᵀ := by
    have h := congrArg transpose hBt
    simpa only [transpose_transpose, transpose_mul] using h
  have hBQ : B * Q = Rᵀ := by
    rw [hB, Matrix.mul_assoc, (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hQ_orth,
      Matrix.mul_one]
  have hR_tri : R.IsUpperTriangular := isUpperTrapezoidal_iff_isUpperTriangular.mp hR_trap
  refine ⟨Q, hQ_orth, ?_⟩
  rw [hBQ]
  intro i j hij
  exact hR_tri hij

/-- Orthogonal congruence `B ↦ Qᵀ * B * Q` preserves all singular values. -/
theorem bidiagSweep_singularValues_eq {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    (toEuclideanLin (Qᵀ * B * Q)).singularValues = (toEuclideanLin B).singularValues := by
  have hQu : Q ∈ Matrix.unitaryGroup (Fin n) ℝ := mem_unitaryGroup_of_mem_orthogonalGroup hQ
  have hQTu : Qᵀ ∈ Matrix.unitaryGroup (Fin n) ℝ := by
    rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial,
      transpose_transpose]
    exact (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hQ
  rw [Matrix.mul_assoc, singularValues_toEuclideanLin_unitary_mul (B * Q) ⟨Qᵀ, hQTu⟩,
    singularValues_toEuclideanLin_mul_unitary B ⟨Q, hQu⟩]

/-- Orthogonal congruence `B ↦ Qᵀ * B * Q` preserves the trace of `Bᵀ * B`. -/
theorem bidiagSweep_trace_transpose_mul_self_eq {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    ((Qᵀ * B * Q)ᵀ * (Qᵀ * B * Q)).trace = (Bᵀ * B).trace := by
  have hQQ : Q * Qᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hQ
  have hmul : (Qᵀ * B * Q)ᵀ * (Qᵀ * B * Q) = Qᵀ * (Bᵀ * B) * Q := by
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
      ← Matrix.mul_assoc Q Qᵀ, hQQ, Matrix.one_mul]
  rw [hmul, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hQQ, Matrix.one_mul]

/-- Orthogonal congruence `B ↦ Qᵀ * B * Q` preserves the squared Frobenius norm. -/
theorem bidiagSweep_frobenius_sq_eq {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    ∑ i : Fin n, ∑ j : Fin n, (Qᵀ * B * Q) i j ^ 2 = ∑ i : Fin n, ∑ j : Fin n, B i j ^ 2 := by
  have htr : ∀ A : Matrix (Fin n) (Fin n) ℝ,
      ∑ i : Fin n, ∑ j : Fin n, A i j ^ 2 = (Aᵀ * A).trace := fun A ↦ by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, ← sq]
    exact Finset.sum_comm
  rw [htr, htr, bidiagSweep_trace_transpose_mul_self_eq B hQ]

/-- Right multiplication by an orthogonal matrix `Q` preserves every row's squared Euclidean
norm. -/
theorem bidiagSweep_row_norm_sq_eq {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ)
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ) (i : Fin m) :
    ∑ j : Fin n, (B * Q) i j ^ 2 = ∑ j : Fin n, B i j ^ 2 := by
  have hQQ : Q * Qᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hQ
  have hmat : (B * Q) * (B * Q)ᵀ = B * Bᵀ := by
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Q, hQQ, Matrix.one_mul]
  have hii := congrFun (congrFun hmat i) i
  simpa only [Matrix.mul_apply, Matrix.transpose_apply, ← sq] using hii

/-- **Top-diagonal square accumulation under lower-triangularization**: if `L = B * Q` is lower
triangular with `Q` orthogonal and `0 < n`, then `(L 0 0) ^ 2` equals the entire squared norm of
row `0` of `B`, i.e., `(B 0 0) ^ 2` plus the squared norms of all off-diagonal entries of row `0`.
-/
theorem bidiagSweep_top_diag_sq_eq {n : ℕ} (hn : 0 < n) {B Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ) (hL : (B * Q).IsLowerTriangular) :
    (B * Q) ⟨0, hn⟩ ⟨0, hn⟩ ^ 2 = ∑ j : Fin n, B ⟨0, hn⟩ j ^ 2 ∧
      (B * Q) ⟨0, hn⟩ ⟨0, hn⟩ ^ 2 =
        B ⟨0, hn⟩ ⟨0, hn⟩ ^ 2 + ∑ j ∈ Finset.univ.erase ⟨0, hn⟩, B ⟨0, hn⟩ j ^ 2 := by
  have hrow := bidiagSweep_row_norm_sq_eq B hQ ⟨0, hn⟩
  have hzero : ∀ j : Fin n, j ≠ ⟨0, hn⟩ → (B * Q) ⟨0, hn⟩ j = 0 := fun j hj ↦
    hL (show (⟨0, hn⟩ : Fin n) < j from lt_of_le_of_ne (Nat.zero_le (j : ℕ)) hj.symm)
  have hsum : ∑ j : Fin n, (B * Q) ⟨0, hn⟩ j ^ 2 = (B * Q) ⟨0, hn⟩ ⟨0, hn⟩ ^ 2 := by
    rw [Finset.sum_eq_single ⟨0, hn⟩ (fun j _ hj ↦ by rw [hzero j hj]; ring)
      (fun h ↦ absurd (Finset.mem_univ _) h)]
  have h1 : (B * Q) ⟨0, hn⟩ ⟨0, hn⟩ ^ 2 = ∑ j : Fin n, B ⟨0, hn⟩ j ^ 2 := hsum.symm.trans hrow
  have h2 : ∑ j : Fin n, B ⟨0, hn⟩ j ^ 2 =
      B ⟨0, hn⟩ ⟨0, hn⟩ ^ 2 + ∑ j ∈ Finset.univ.erase ⟨0, hn⟩, B ⟨0, hn⟩ j ^ 2 :=
    (Finset.add_sum_erase Finset.univ (fun j ↦ B ⟨0, hn⟩ j ^ 2) (Finset.mem_univ _)).symm
  exact ⟨h1, h1.trans h2⟩

private lemma bidiagSweep_line119_witness_props :
    let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 0 else 1
    B.IsUpperBidiagonal ∧ B.rank = 2 ∧
      (∃ Q ∈ Matrix.orthogonalGroup (Fin 2) ℝ, (B * Q).IsLowerTriangular) ∧
      ∀ Q ∈ Matrix.orthogonalGroup (Fin 2) ℝ, (B * Q).IsLowerTriangular →
        (B * Q) 1 1 = Q 1 1 ∧ Q 1 1 ^ 2 = 1 / 2 := by
  intro B
  have hB_bidiag : B.IsUpperBidiagonal := by
    rw [isUpperBidiagonal_iff]; intro i j hij; fin_cases i <;> fin_cases j <;> simp [B] at hij ⊢
  have hB_tri : B.IsUpperTriangular := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp [B] at hij ⊢
  have hB_det : B.det = 1 := by
    rw [det_of_isUpperTriangular hB_tri]; simp [B, Fin.prod_univ_two]
  have hB_rank : B.rank = 2 := by
    have hunit : IsUnit B :=
      (Matrix.isUnit_iff_isUnit_det B).mpr (by rw [hB_det]; exact isUnit_one)
    simpa only [Fintype.card_fin] using
      Matrix.mulVec_surjective_iff_rank_eq_card.mp (Matrix.mulVec_surjective_iff_isUnit.mpr hunit)
  refine ⟨hB_bidiag, hB_rank, bidiagSweep_exists_orthogonal_isLowerTriangular B, ?_⟩
  intro Q hQ hBQ
  have h01 : (B * Q) 0 1 = 0 := hBQ (by decide : (0 : Fin 2) < 1)
  have hBQ01 : Q 0 1 + Q 1 1 = 0 := by simpa [B, Matrix.mul_apply, Fin.sum_univ_two] using h01
  have hQ11 : (Qᵀ * Q) 1 1 = 1 :=
    congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff' (Fin 2) ℝ).mp hQ) 1) 1
  have hnorm1 : Q 0 1 ^ 2 + Q 1 1 ^ 2 = 1 := by
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, sq] using hQ11
  have hq11_sq : Q 1 1 ^ 2 = 1 / 2 := by
    have hneg : Q 0 1 = -Q 1 1 := eq_neg_of_add_eq_zero_left hBQ01
    rw [hneg, neg_sq] at hnorm1; linarith
  have hBQ11 : (B * Q) 1 1 = Q 1 1 := by
    simp [B, Matrix.mul_apply, Fin.sum_univ_two]
  exact ⟨hBQ11, hq11_sq⟩

/-- For the full-rank upper-bidiagonal matrix `B = [[1, 1], [0, 1]]`, there exists an orthogonal
`Q` making `B * Q` lower triangular, and for every such orthogonal `Q`, the `(1, 1)` diagonal
entry already drops in squared magnitude on the right lower-triangularization step:
`((B * Q) 1 1) ^ 2 = 1 / 2 < 1 = (B 1 1) ^ 2`. -/
theorem bidiagSweep_line119_rightStep_counterexample :
    let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 0 else 1
    B.IsUpperBidiagonal ∧ B.rank = 2 ∧
      (∃ Q ∈ Matrix.orthogonalGroup (Fin 2) ℝ, (B * Q).IsLowerTriangular) ∧
      ∀ Q ∈ Matrix.orthogonalGroup (Fin 2) ℝ, (B * Q).IsLowerTriangular →
        (B * Q) 1 1 ^ 2 = 1 / 2 ∧ (B * Q) 1 1 ^ 2 < B 1 1 ^ 2 := by
  intro B
  obtain ⟨hB_bidiag, hB_rank, hex, hstep⟩ := bidiagSweep_line119_witness_props
  refine ⟨hB_bidiag, hB_rank, hex, fun Q hQ hBQ ↦ ?_⟩
  obtain ⟨hBQ11, hq11_sq⟩ := hstep Q hQ hBQ
  have hsq : (B * Q) 1 1 ^ 2 = 1 / 2 := by rw [hBQ11, hq11_sq]
  have hB11 : B 1 1 = 1 := by simp [B]
  exact ⟨hsq, by rw [hsq, hB11]; norm_num⟩

/-- For the full-rank upper-bidiagonal matrix `B = [[1, 1], [0, 1]]`, there exists an orthogonal
`Q` making `B * Q` lower triangular, and for every such orthogonal `Q`, the `(1, 1)` diagonal
entry of `Qᵀ * B * Q` satisfies `((Qᵀ * B * Q) 1 1) ^ 2 = 1 / 4 < 1 = (B 1 1) ^ 2`. -/
theorem bidiagSweep_line119_counterexample :
    let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 0 else 1
    B.IsUpperBidiagonal ∧ B.rank = 2 ∧
      (∃ Q ∈ Matrix.orthogonalGroup (Fin 2) ℝ, (B * Q).IsLowerTriangular) ∧
      ∀ Q ∈ Matrix.orthogonalGroup (Fin 2) ℝ, (B * Q).IsLowerTriangular →
        (Qᵀ * B * Q) 1 1 ^ 2 = 1 / 4 ∧ (Qᵀ * B * Q) 1 1 ^ 2 < B 1 1 ^ 2 := by
  intro B
  obtain ⟨hB_bidiag, hB_rank, hex, hstep⟩ := bidiagSweep_line119_witness_props
  refine ⟨hB_bidiag, hB_rank, hex, fun Q hQ hBQ ↦ ?_⟩
  obtain ⟨_, hq11_sq⟩ := hstep Q hQ hBQ
  have h01 : (B * Q) 0 1 = 0 := hBQ (by decide : (0 : Fin 2) < 1)
  have hentry : (Qᵀ * B * Q) 1 1 = Q 1 1 ^ 2 := by
    rw [Matrix.mul_assoc, Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply,
      Matrix.transpose_apply, h01, mul_zero, zero_add]
    simp [B, Matrix.mul_apply, Fin.sum_univ_two, sq]
  have hsq : (Qᵀ * B * Q) 1 1 ^ 2 = 1 / 4 := by rw [hentry, hq11_sq]; norm_num
  have hB11 : B 1 1 = 1 := by simp [B]
  exact ⟨hsq, by rw [hsq, hB11]; norm_num⟩

end BidiagonalSweep

end Papers.arxiv_0804_4305
