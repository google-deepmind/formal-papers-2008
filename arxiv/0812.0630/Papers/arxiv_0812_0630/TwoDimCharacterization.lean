module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liu Weihua, Wu Junde, "The Uniqueness
   Problem of Sequence Product on Operator Effect Algebra $\varepsilon (H)$", arXiv:0812.0630
   (v1), https://arxiv.org/abs/0812.0630, DOI: https://doi.org/10.1088/1751-8113/42/18/185206.
   Original paper copyright (c) 2008 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_0812_0630.AbstractProperties
public import Mathlib.Analysis.Complex.Exponential

import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import TauCeti.Analysis.InnerProductSpace.NormalOperator

/-!
# Characterization of Sequential Products on Two-Dimensional Hilbert Spaces

This module formalizes Section 3 of Liu Weihua and Wu Junde, *The Uniqueness Problem of Sequence
Product on Operator Effect Algebra $\mathcal{E}(H)$* (`arXiv:0812.0630v1`), in Lean with
standard axioms:

1. **Sharp projections on $\mathbb{C}^2$ (Lemma 3.1)**: every sequential product on a
   two-dimensional complex Hilbert space `H` agrees with the Lüders product on sharp projection
   effects, `seq E B = E B E = ludersProduct E B`.
2. **Scalar multiples of projections (Corollary 3.2)**: for `E.IsProjectionEffect` and
   `a ∈ [0, 1]`, `seq (a • E) B = ludersProduct (a • E) B = a • (E B E)`.
3. **Phase-parameterized characterization on $\mathbb{C}^2$ (Theorem 3.2)**: for any quantum
   effect `A` diagonalized in an orthonormal basis `{e 0, e 1}` with eigenvalues `a ^ 2` and
   `b ^ 2`, there exists a phase `θ : ℝ` such that `seq A B` multiplies the off-diagonal
   matrix entry by `exp (I * θ)` (and `exp (-I * θ)` on the conjugate entry) for every `B`.

## Main declarations

* `Papers.«arxiv-0812.0630».projection_seq_eq_mul_of_finrank_two`
* `Papers.«arxiv-0812.0630».projection_seq_eq_luders_of_finrank_two`
* `Papers.«arxiv-0812.0630».coe_scale_projection_seq_eq_of_finrank_two`
* `Papers.«arxiv-0812.0630».scale_projection_seq_eq_luders_of_finrank_two`
* `Papers.«arxiv-0812.0630».exists_phase_seq_of_finrank_two`
* `Papers.«arxiv-0812.0630».exists_phase_matrix_seq_of_finrank_two`

## Source correspondence

`main.tex` (`arXiv:0812.0630v1`, Section 3):
* Lemma 3.1: `projection_seq_eq_mul_of_finrank_two`, `projection_seq_eq_luders_of_finrank_two`.
* Corollary 3.2: `coe_scale_projection_seq_eq_of_finrank_two`,
  `scale_projection_seq_eq_luders_of_finrank_two`.
* Theorem 3.2: `exists_phase_seq_of_finrank_two`, `exists_phase_matrix_seq_of_finrank_two`.
-/

namespace Papers.arxiv_0812_0630

open scoped ComplexOrder InnerProductSpace NNReal
open InnerProductSpace

@[expose] public section

section TwoDimHelpers

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private noncomputable def rankOneOp (e : OrthonormalBasis (Fin 2) ℂ H) (i j : Fin 2) :
    H →L[ℂ] H :=
  InnerProductSpace.rankOne ℂ (e i) (e j)

@[simp]
private lemma rankOneOp_apply (e : OrthonormalBasis (Fin 2) ℂ H) (i j : Fin 2) (v : H) :
    rankOneOp e i j v = ⟪e j, v⟫_ℂ • e i :=
  InnerProductSpace.rankOne_apply (e i) (e j) v

private lemma rankOneOp_apply_basis (e : OrthonormalBasis (Fin 2) ℂ H) (i j k : Fin 2) :
    rankOneOp e i j (e k) = if j = k then e i else 0 := by
  rw [rankOneOp_apply, orthonormal_iff_ite.mp e.orthonormal j k]
  split_ifs <;> simp

private lemma inner_rankOneOp_basis (e : OrthonormalBasis (Fin 2) ℂ H) (l i j k : Fin 2) :
    ⟪e l, rankOneOp e i j (e k)⟫_ℂ = if l = i ∧ j = k then 1 else 0 := by
  rw [rankOneOp_apply_basis]
  split_ifs with hjk hljk hljk
  · rw [orthonormal_iff_ite.mp e.orthonormal l i]
    simp [hljk.1]
  · rw [orthonormal_iff_ite.mp e.orthonormal l i]
    split_ifs with hli
    · exact False.elim (hljk ⟨hli, hjk⟩)
    · rfl
  · exact False.elim (hjk hljk.2)
  · simp

private lemma basis_two_repr (e : OrthonormalBasis (Fin 2) ℂ H) (v : H) :
    v = ⟪e 0, v⟫_ℂ • e 0 + ⟪e 1, v⟫_ℂ • e 1 := by
  simpa [Fin.sum_univ_two] using (e.sum_repr' v).symm

private lemma eq_of_basis_two_inner (e : OrthonormalBasis (Fin 2) ℂ H) {S T : H →L[ℂ] H}
    (h00 : ⟪e 0, S (e 0)⟫_ℂ = ⟪e 0, T (e 0)⟫_ℂ)
    (h01 : ⟪e 0, S (e 1)⟫_ℂ = ⟪e 0, T (e 1)⟫_ℂ)
    (h10 : ⟪e 1, S (e 0)⟫_ℂ = ⟪e 1, T (e 0)⟫_ℂ)
    (h11 : ⟪e 1, S (e 1)⟫_ℂ = ⟪e 1, T (e 1)⟫_ℂ) :
    S = T := by
  apply ContinuousLinearMap.coe_injective
  refine e.toBasis.ext fun i => ?_
  rw [ContinuousLinearMap.coe_coe, ContinuousLinearMap.coe_coe, OrthonormalBasis.coe_toBasis]
  fin_cases i
  · dsimp
    rw [basis_two_repr e (S (e 0)), basis_two_repr e (T (e 0)), h00, h10]
  · dsimp
    rw [basis_two_repr e (S (e 1)), basis_two_repr e (T (e 1)), h01, h11]

private lemma real_smul_eq_ofReal_smul {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V] (r : ℝ) (x : V) :
    r • x = (r : ℂ) • x := by
  rw [← algebraMap_smul ℂ r x, Complex.coe_algebraMap]

variable [CompleteSpace H]

private lemma isSelfAdjoint_rankOneOp_self (e : OrthonormalBasis (Fin 2) ℂ H) (i : Fin 2) :
    IsSelfAdjoint (rankOneOp e i i) :=
  (InnerProductSpace.isStarProjection_rankOne_self (e.orthonormal.norm_eq_one i)).isSelfAdjoint

private lemma isSelfAdjoint_symm_offDiag (e : OrthonormalBasis (Fin 2) ℂ H) :
    IsSelfAdjoint (rankOneOp e 0 1 + rankOneOp e 1 0) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y
  simp only [ContinuousLinearMap.toLinearMap_add, LinearMap.add_apply,
    ContinuousLinearMap.coe_coe, rankOneOp_apply, inner_add_left, inner_add_right,
    inner_smul_left, inner_smul_right]
  rw [← inner_conj_symm (e 1) x, ← inner_conj_symm (e 0) x,
    ← inner_conj_symm (e 1) y, ← inner_conj_symm (e 0) y,
    Complex.conj_conj, Complex.conj_conj]
  ring

private lemma isSelfAdjoint_skew_offDiag (e : OrthonormalBasis (Fin 2) ℂ H) :
    IsSelfAdjoint (Complex.I • rankOneOp e 0 1 - Complex.I • rankOneOp e 1 0) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y
  simp only [ContinuousLinearMap.toLinearMap_sub, ContinuousLinearMap.toLinearMap_smul,
    LinearMap.sub_apply, LinearMap.smul_apply, ContinuousLinearMap.coe_coe, rankOneOp_apply,
    inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, Complex.conj_I]
  rw [← inner_conj_symm (e 1) x, ← inner_conj_symm (e 0) x,
    ← inner_conj_symm (e 1) y, ← inner_conj_symm (e 0) y,
    Complex.conj_conj, Complex.conj_conj]
  ring

private lemma isSelfAdjoint_hermitianComb (e : OrthonormalBasis (Fin 2) ℂ H) (p q : ℝ) (w : ℂ) :
    IsSelfAdjoint ((p : ℂ) • rankOneOp e 0 0 + w • rankOneOp e 0 1 +
      star w • rankOneOp e 1 0 + (q : ℂ) • rankOneOp e 1 1) := by
  have heq : (p : ℂ) • rankOneOp e 0 0 + w • rankOneOp e 0 1 +
      star w • rankOneOp e 1 0 + (q : ℂ) • rankOneOp e 1 1 =
      p • rankOneOp e 0 0 + q • rankOneOp e 1 1 +
      w.re • (rankOneOp e 0 1 + rankOneOp e 1 0) +
      w.im • (Complex.I • rankOneOp e 0 1 - Complex.I • rankOneOp e 1 0) := by
    ext v
    have hw1 : w = (w.re : ℂ) + (w.im : ℂ) * Complex.I := (Complex.re_add_im w).symm
    have hw2 : star w = (w.re : ℂ) - (w.im : ℂ) * Complex.I := by
      apply Complex.ext <;> simp
    simp only [add_apply, sub_apply, smul_apply, rankOneOp_apply, real_smul_eq_ofReal_smul]
    (conv_lhs => rw [hw2])
    nth_rw 1 [hw1]
    module
  rw [heq]
  have hp_sa : IsSelfAdjoint p := by simp [IsSelfAdjoint]
  have hq_sa : IsSelfAdjoint q := by simp [IsSelfAdjoint]
  have hre_sa : IsSelfAdjoint w.re := by simp [IsSelfAdjoint]
  have him_sa : IsSelfAdjoint w.im := by simp [IsSelfAdjoint]
  exact (((hp_sa.smul (isSelfAdjoint_rankOneOp_self e 0)).add
    (hq_sa.smul (isSelfAdjoint_rankOneOp_self e 1))).add
    (hre_sa.smul (isSelfAdjoint_symm_offDiag e))).add
    (him_sa.smul (isSelfAdjoint_skew_offDiag e))

private lemma selfAdjoint_inner_im_eq_zero {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) (v : H) :
    (⟪v, T v⟫_ℂ).im = 0 := by
  have hconj : starRingEnd ℂ ⟪v, T v⟫_ℂ = ⟪v, T v⟫_ℂ := by
    rw [inner_conj_symm]
    exact hT.isSymmetric v v
  exact Complex.conj_eq_iff_im.mp hconj

private lemma selfAdjoint_inner_eq_ofReal {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) (v : H) :
    ⟪v, T v⟫_ℂ = ((⟪v, T v⟫_ℂ).re : ℂ) :=
  Complex.ext rfl (selfAdjoint_inner_im_eq_zero hT v)

private lemma selfAdjoint_inner_swap {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) (u v : H) :
    ⟪v, T u⟫_ℂ = star ⟪u, T v⟫_ℂ := by
  rw [← starRingEnd_apply, inner_conj_symm]
  exact (hT.isSymmetric v u).symm

private lemma selfAdjoint_decomp (e : OrthonormalBasis (Fin 2) ℂ H) {T : H →L[ℂ] H}
    (hT : IsSelfAdjoint T) :
    T = (⟪e 0, T (e 0)⟫_ℂ).re • rankOneOp e 0 0 +
      (⟪e 1, T (e 1)⟫_ℂ).re • rankOneOp e 1 1 +
      (⟪e 0, T (e 1)⟫_ℂ).re • (rankOneOp e 0 1 + rankOneOp e 1 0) +
      (⟪e 0, T (e 1)⟫_ℂ).im • (Complex.I • rankOneOp e 0 1 - Complex.I • rankOneOp e 1 0) := by
  refine eq_of_basis_two_inner e ?_ ?_ ?_ ?_
  · simp only [add_apply, sub_apply, smul_apply, real_smul_eq_ofReal_smul, inner_add_right,
      inner_sub_right, inner_smul_right, inner_rankOneOp_basis]
    simpa using selfAdjoint_inner_eq_ofReal hT (e 0)
  · simp only [add_apply, sub_apply, smul_apply, real_smul_eq_ofReal_smul, inner_add_right,
      inner_sub_right, inner_smul_right, inner_rankOneOp_basis]
    simp [Complex.re_add_im]
  · simp only [add_apply, sub_apply, smul_apply, real_smul_eq_ofReal_smul, inner_add_right,
      inner_sub_right, inner_smul_right, inner_rankOneOp_basis]
    simp only [Fin.isValue, one_ne_zero, and_self, and_true, and_false,
      ↓reduceIte, mul_one, mul_zero, add_zero, zero_add, zero_sub]
    rw [selfAdjoint_inner_swap hT (e 0) (e 1)]
    apply Complex.ext
    · rw [Complex.star_def, Complex.conj_re]
      simp
    · rw [Complex.star_def, Complex.conj_im, Complex.add_im, Complex.ofReal_im, zero_add,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, Complex.neg_im,
        Complex.I_im, mul_neg, mul_one]
  · simp only [add_apply, sub_apply, smul_apply, real_smul_eq_ofReal_smul, inner_add_right,
      inner_sub_right, inner_smul_right, inner_rankOneOp_basis]
    simpa using selfAdjoint_inner_eq_ofReal hT (e 1)

omit [CompleteSpace H] in
private lemma re_inner_hermitianComb (e : OrthonormalBasis (Fin 2) ℂ H) (p q : ℝ) (w : ℂ)
    (v : H) :
    RCLike.re ⟪v, ((p : ℂ) • rankOneOp e 0 0 + w • rankOneOp e 0 1 +
        star w • rankOneOp e 1 0 + (q : ℂ) • rankOneOp e 1 1) v⟫_ℂ =
      p * ‖⟪e 0, v⟫_ℂ‖ ^ 2 + 2 * RCLike.re (w * (star ⟪e 0, v⟫_ℂ * ⟪e 1, v⟫_ℂ)) +
        q * ‖⟪e 1, v⟫_ℂ‖ ^ 2 := by
  have hv0' : ⟪v, e 0⟫_ℂ = star ⟪e 0, v⟫_ℂ := by rw [← starRingEnd_apply, inner_conj_symm]
  have hv1' : ⟪v, e 1⟫_ℂ = star ⟪e 1, v⟫_ℂ := by rw [← starRingEnd_apply, inner_conj_symm]
  have h0 : star ⟪e 0, v⟫_ℂ * ⟪e 0, v⟫_ℂ = ((‖⟪e 0, v⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
  have h1 : star ⟪e 1, v⟫_ℂ * ⟪e 1, v⟫_ℂ = ((‖⟪e 1, v⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
  have hconj : star w * (star ⟪e 1, v⟫_ℂ * ⟪e 0, v⟫_ℂ) =
      star (w * (star ⟪e 0, v⟫_ℂ * ⟪e 1, v⟫_ℂ)) := by
    simp only [star_mul, star_star]
    ring
  simp only [add_apply, smul_apply, rankOneOp_apply, inner_add_right, inner_smul_right, hv0', hv1']
  have hlin : (p : ℂ) * (⟪e 0, v⟫_ℂ * star ⟪e 0, v⟫_ℂ) +
      w * (⟪e 1, v⟫_ℂ * star ⟪e 0, v⟫_ℂ) +
      star w * (⟪e 0, v⟫_ℂ * star ⟪e 1, v⟫_ℂ) +
      (q : ℂ) * (⟪e 1, v⟫_ℂ * star ⟪e 1, v⟫_ℂ) =
      ((p * ‖⟪e 0, v⟫_ℂ‖ ^ 2 : ℝ) : ℂ) +
        (w * (star ⟪e 0, v⟫_ℂ * ⟪e 1, v⟫_ℂ) + star (w * (star ⟪e 0, v⟫_ℂ * ⟪e 1, v⟫_ℂ))) +
        ((q * ‖⟪e 1, v⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm ⟪e 0, v⟫_ℂ (star ⟪e 0, v⟫_ℂ), mul_comm ⟪e 1, v⟫_ℂ (star ⟪e 0, v⟫_ℂ),
      mul_comm ⟪e 0, v⟫_ℂ (star ⟪e 1, v⟫_ℂ), mul_comm ⟪e 1, v⟫_ℂ (star ⟪e 1, v⟫_ℂ),
      h0, h1, hconj, Complex.ofReal_mul, Complex.ofReal_mul]
    ring
  rw [hlin]
  simp only [RCLike.re_eq_complex_re, Complex.add_re, Complex.ofReal_re, Complex.star_def,
    Complex.conj_re]
  ring

private lemma hermitianComb_nonneg (e : OrthonormalBasis (Fin 2) ℂ H)
    {p q : ℝ} {w : ℂ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hw : ‖w‖ ^ 2 ≤ p * q) :
    0 ≤ (p : ℂ) • rankOneOp e 0 0 + w • rankOneOp e 0 1 +
      star w • rankOneOp e 1 0 + (q : ℂ) • rankOneOp e 1 1 := by
  have hsa := isSelfAdjoint_hermitianComb e p q w
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff_complex]
  intro v
  have hsymm : ⟪((p : ℂ) • rankOneOp e 0 0 + w • rankOneOp e 0 1 +
      star w • rankOneOp e 1 0 + (q : ℂ) • rankOneOp e 1 1) v, v⟫_ℂ =
      ⟪v, ((p : ℂ) • rankOneOp e 0 0 + w • rankOneOp e 0 1 +
      star w • rankOneOp e 1 0 + (q : ℂ) • rankOneOp e 1 1) v⟫_ℂ := hsa.isSymmetric v v
  rw [hsymm]
  refine ⟨(selfAdjoint_inner_eq_ofReal hsa v).symm, ?_⟩
  rw [re_inner_hermitianComb]
  set n₀ : ℝ := ‖⟪e 0, v⟫_ℂ‖
  set n₁ : ℝ := ‖⟪e 1, v⟫_ℂ‖
  have habs :
      |RCLike.re (w * (star ⟪e 0, v⟫_ℂ * ⟪e 1, v⟫_ℂ))| ≤ Real.sqrt p * Real.sqrt q * n₀ * n₁ := by
    calc
      |RCLike.re (w * (star ⟪e 0, v⟫_ℂ * ⟪e 1, v⟫_ℂ))|
        ≤ ‖w * (star ⟪e 0, v⟫_ℂ * ⟪e 1, v⟫_ℂ)‖ := Complex.abs_re_le_norm _
      _ = ‖w‖ * (‖star ⟪e 0, v⟫_ℂ‖ * ‖⟪e 1, v⟫_ℂ‖) := by rw [norm_mul, norm_mul]
      _ = ‖w‖ * n₀ * n₁ := by rw [norm_star]; ring
      _ ≤ Real.sqrt (p * q) * n₀ * n₁ := by
          gcongr
          exact (Real.le_sqrt_of_sq_le hw)
      _ = Real.sqrt p * Real.sqrt q * n₀ * n₁ := by rw [Real.sqrt_mul hp]
  have hle : -(2 * (Real.sqrt p * Real.sqrt q * n₀ * n₁)) ≤
      2 * RCLike.re (w * (star ⟪e 0, v⟫_ℂ * ⟪e 1, v⟫_ℂ)) := by
    linarith [(abs_le.mp habs).1]
  have hsq : 0 ≤ (Real.sqrt p * n₀ - Real.sqrt q * n₁) ^ 2 := sq_nonneg _
  have hsq_exp : (Real.sqrt p * n₀ - Real.sqrt q * n₁) ^ 2 =
      p * n₀ ^ 2 - 2 * (Real.sqrt p * Real.sqrt q * n₀ * n₁) + q * n₁ ^ 2 := by
    have hp_sq : Real.sqrt p ^ 2 = p := Real.sq_sqrt hp
    have hq_sq : Real.sqrt q ^ 2 = q := Real.sq_sqrt hq
    calc
      (Real.sqrt p * n₀ - Real.sqrt q * n₁) ^ 2
        = (Real.sqrt p ^ 2) * n₀ ^ 2 - 2 * (Real.sqrt p * Real.sqrt q * n₀ * n₁) +
            (Real.sqrt q ^ 2) * n₁ ^ 2 := by ring
      _ = p * n₀ ^ 2 - 2 * (Real.sqrt p * Real.sqrt q * n₀ * n₁) + q * n₁ ^ 2 := by
            rw [hp_sq, hq_sq]
  linarith

private lemma offDiag_eq_zero_of_nonneg_of_diag_eq_zero
    (e : OrthonormalBasis (Fin 2) ℂ H) {T : H →L[ℂ] H} (hT : 0 ≤ T)
    (h11 : ⟪e 1, T (e 1)⟫_ℂ = 0) :
    ⟪e 0, T (e 1)⟫_ℂ = 0 := by
  by_contra hw
  have hpos := (ContinuousLinearMap.nonneg_iff_isPositive.mp hT).re_inner_nonneg_right
  set p : ℝ := RCLike.re ⟪e 0, T (e 0)⟫_ℂ
  set w : ℂ := ⟪e 0, T (e 1)⟫_ℂ
  have hw_pos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw)
  set t : ℝ := (p + 1) / (2 * ‖w‖ ^ 2)
  set v : H := e 0 - ((t : ℂ) * star w) • e 1
  have hv_re : RCLike.re ⟪v, T v⟫_ℂ = -1 := by
    have hT_sa : IsSelfAdjoint T := IsSelfAdjoint.of_nonneg hT
    have h10 : ⟪e 1, T (e 0)⟫_ℂ = star w := selfAdjoint_inner_swap hT_sa (e 0) (e 1)
    have h00 : ⟪e 0, T (e 0)⟫_ℂ = (p : ℂ) := selfAdjoint_inner_eq_ofReal hT_sa (e 0)
    have h01 : ⟪e 0, T (e 1)⟫_ℂ = w := rfl
    have hvv : ⟪v, T v⟫_ℂ =
        ⟪e 0, T (e 0)⟫_ℂ - ((t : ℂ) * star w) * ⟪e 0, T (e 1)⟫_ℂ -
          star ((t : ℂ) * star w) * ⟪e 1, T (e 0)⟫_ℂ +
          (star ((t : ℂ) * star w) * ((t : ℂ) * star w)) * ⟪e 1, T (e 1)⟫_ℂ := by
      simp only [v, map_sub, map_smul, inner_sub_left, inner_sub_right, inner_smul_left,
        inner_smul_right, starRingEnd_apply]
      ring
    rw [hvv, h00, h01, h10, h11, mul_zero, add_zero]
    have hww : star w * w = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
    have hconj : star ((t : ℂ) * star w) * star w = (t : ℂ) * (star w * w) := by
      simp only [star_mul, Complex.star_def, Complex.conj_ofReal, Complex.conj_conj]
      ring
    have hcalc : (p : ℂ) - ((t : ℂ) * star w) * w -
        star ((t : ℂ) * star w) * star w =
        ((p - 2 * t * ‖w‖ ^ 2 : ℝ) : ℂ) := by
      rw [hconj, mul_assoc, hww]
      push_cast
      ring
    rw [hcalc, RCLike.re_eq_complex_re, Complex.ofReal_re]
    dsimp only [t]
    field_simp [hw_pos.ne']
    ring
  have hv_nonneg := hpos v
  linarith

private lemma norm_sq_le_mul_of_nonneg (e : OrthonormalBasis (Fin 2) ℂ H)
    {T : H →L[ℂ] H} (hT : 0 ≤ T) :
    ‖⟪e 0, T (e 1)⟫_ℂ‖ ^ 2 ≤ RCLike.re ⟪e 0, T (e 0)⟫_ℂ * RCLike.re ⟪e 1, T (e 1)⟫_ℂ := by
  have hpos := (ContinuousLinearMap.nonneg_iff_isPositive.mp hT).re_inner_nonneg_right
  set p : ℝ := RCLike.re ⟪e 0, T (e 0)⟫_ℂ
  set q : ℝ := RCLike.re ⟪e 1, T (e 1)⟫_ℂ
  set w : ℂ := ⟪e 0, T (e 1)⟫_ℂ
  have hq_nn : 0 ≤ q := hpos (e 1)
  rcases eq_or_lt_of_le hq_nn with hq0 | hq_pos
  · have h11 : ⟪e 1, T (e 1)⟫_ℂ = 0 := by
      rw [selfAdjoint_inner_eq_ofReal (IsSelfAdjoint.of_nonneg hT) (e 1)]
      change (q : ℂ) = 0
      rw [← hq0, Complex.ofReal_zero]
    have hw0 : w = 0 := offDiag_eq_zero_of_nonneg_of_diag_eq_zero e hT h11
    rw [hw0, norm_zero, sq, mul_zero, ← hq0, mul_zero]
  · by_contra! hlt
    set v : H := (q : ℂ) • e 0 - star w • e 1
    have hT_sa : IsSelfAdjoint T := IsSelfAdjoint.of_nonneg hT
    have h10 : ⟪e 1, T (e 0)⟫_ℂ = star w := selfAdjoint_inner_swap hT_sa (e 0) (e 1)
    have h00 : ⟪e 0, T (e 0)⟫_ℂ = (p : ℂ) := selfAdjoint_inner_eq_ofReal hT_sa (e 0)
    have h01 : ⟪e 0, T (e 1)⟫_ℂ = w := rfl
    have h11 : ⟪e 1, T (e 1)⟫_ℂ = (q : ℂ) := selfAdjoint_inner_eq_ofReal hT_sa (e 1)
    have hv_re : RCLike.re ⟪v, T v⟫_ℂ = q * (p * q - ‖w‖ ^ 2) := by
      have hvv : ⟪v, T v⟫_ℂ =
          (star (q : ℂ) * (q : ℂ)) * ⟪e 0, T (e 0)⟫_ℂ -
            (star (q : ℂ) * star w) * ⟪e 0, T (e 1)⟫_ℂ -
            (star (star w) * (q : ℂ)) * ⟪e 1, T (e 0)⟫_ℂ +
            (star (star w) * star w) * ⟪e 1, T (e 1)⟫_ℂ := by
        simp only [v, map_sub, map_smul, inner_sub_left, inner_sub_right, inner_smul_left,
          inner_smul_right, starRingEnd_apply]
        ring
      rw [hvv, h00, h01, h10, h11]
      have hww : star w * w = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
      simp only [Complex.star_def, Complex.conj_ofReal, Complex.conj_conj]
      have hcalc : (q : ℂ) * (q : ℂ) * (p : ℂ) - (q : ℂ) * starRingEnd ℂ w * w -
          w * (q : ℂ) * starRingEnd ℂ w + w * starRingEnd ℂ w * (q : ℂ) =
          ((q * (p * q - ‖w‖ ^ 2) : ℝ) : ℂ) := by
        change (q : ℂ) * (q : ℂ) * (p : ℂ) - (q : ℂ) * star w * w -
          w * (q : ℂ) * star w + w * star w * (q : ℂ) = _
        have h1 : (q : ℂ) * star w * w = (q : ℂ) * (star w * w) := by ring
        have h2 : w * (q : ℂ) * star w = (q : ℂ) * (star w * w) := by ring
        have h3 : w * star w * (q : ℂ) = (q : ℂ) * (star w * w) := by ring
        rw [h1, h2, h3, hww]
        push_cast
        ring
      rw [hcalc, RCLike.re_eq_complex_re, Complex.ofReal_re]
    have hneg : q * (p * q - ‖w‖ ^ 2) < 0 := mul_neg_of_pos_of_neg hq_pos (sub_neg.mpr hlt)
    linarith [hpos v]

end TwoDimHelpers

section LemmaAndCorollary

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (seq : QuantumEffect H → QuantumEffect H → QuantumEffect H) [IsSequentialProduct seq]

private lemma re_inner_seqSelfAdjointExtend_projection
    (e : OrthonormalBasis (Fin 2) ℂ H) (E : QuantumEffect H) (hE : E.IsProjectionEffect)
    (hE₀ : (E : H →L[ℂ] H) (e 0) = e 0) (hE₁ : (E : H →L[ℂ] H) (e 1) = 0)
    {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) :
    RCLike.re ⟪e 0, seqSelfAdjointExtend seq E T (e 0)⟫_ℂ = RCLike.re ⟪e 0, T (e 0)⟫_ℂ := by
  let L : (H →L[ℂ] H) → H →L[ℂ] H := seqSelfAdjointExtend seq E
  set E₁ : H →L[ℂ] H := rankOneOp e 0 0
  set E₂ : H →L[ℂ] H := rankOneOp e 1 1
  set S_re : H →L[ℂ] H := rankOneOp e 0 1 + rankOneOp e 1 0
  set S_im : H →L[ℂ] H := Complex.I • rankOneOp e 0 1 - Complex.I • rankOneOp e 1 0
  have hE_eq : (E : H →L[ℂ] H) = E₁ := by
    refine eq_of_basis_two_inner e ?_ ?_ ?_ ?_ <;>
    · simp [E₁, hE₀, hE₁, orthonormal_iff_ite.mp e.orthonormal]
  have hE_sub_eq : (E.oneSub : H →L[ℂ] H) = E₂ := by
    refine eq_of_basis_two_inner e ?_ ?_ ?_ ?_ <;>
    · simp [E₂, hE₀, hE₁, orthonormal_iff_ite.mp e.orthonormal]
  have hLE₁ : L E₁ = E₁ := by
    dsimp only [L]
    rw [← hE_eq, seqSelfAdjointExtend_of_effect seq E E, projection_seq_self seq hE]
  have hLE₂ : L E₂ = 0 := by
    dsimp only [L]
    rw [← hE_sub_eq, seqSelfAdjointExtend_of_effect seq E E.oneSub,
      projection_seq_oneSub seq hE, QuantumEffect.coe_zero]
  set n : ℝ := RCLike.re ⟪e 0, L S_re (e 0)⟫_ℂ
  set m : ℝ := RCLike.re ⟪e 0, L S_im (e 0)⟫_ℂ
  have h_formula : ∀ {A : H →L[ℂ] H} (hA : IsSelfAdjoint A),
      RCLike.re ⟪e 0, L A (e 0)⟫_ℂ =
        RCLike.re ⟪e 0, A (e 0)⟫_ℂ + RCLike.re ⟪e 0, A (e 1)⟫_ℂ * n +
          (⟪e 0, A (e 1)⟫_ℂ).im * m := by
    intro A hA
    conv_lhs => rw [selfAdjoint_decomp e hA]
    change RCLike.re ⟪e 0, L ((⟪e 0, A (e 0)⟫_ℂ).re • E₁ +
        (⟪e 1, A (e 1)⟫_ℂ).re • E₂ + (⟪e 0, A (e 1)⟫_ℂ).re • S_re +
        (⟪e 0, A (e 1)⟫_ℂ).im • S_im) (e 0)⟫_ℂ = _
    have h1 : IsSelfAdjoint E₁ := isSelfAdjoint_rankOneOp_self e 0
    have h2 : IsSelfAdjoint E₂ := isSelfAdjoint_rankOneOp_self e 1
    have h3 : IsSelfAdjoint S_re := isSelfAdjoint_symm_offDiag e
    have h4 : IsSelfAdjoint S_im := isSelfAdjoint_skew_offDiag e
    have hr1 : IsSelfAdjoint (⟪e 0, A (e 0)⟫_ℂ).re := by simp [IsSelfAdjoint]
    have hr2 : IsSelfAdjoint (⟪e 1, A (e 1)⟫_ℂ).re := by simp [IsSelfAdjoint]
    have hr3 : IsSelfAdjoint (⟪e 0, A (e 1)⟫_ℂ).re := by simp [IsSelfAdjoint]
    have hr4 : IsSelfAdjoint (⟪e 0, A (e 1)⟫_ℂ).im := by simp [IsSelfAdjoint]
    dsimp only [L]
    rw [seqSelfAdjointExtend_add seq E (((hr1.smul h1).add (hr2.smul h2)).add (hr3.smul h3))
        (hr4.smul h4),
      seqSelfAdjointExtend_add seq E ((hr1.smul h1).add (hr2.smul h2)) (hr3.smul h3),
      seqSelfAdjointExtend_add seq E (hr1.smul h1) (hr2.smul h2),
      seqSelfAdjointExtend_smul seq E h1, seqSelfAdjointExtend_smul seq E h2,
      seqSelfAdjointExtend_smul seq E h3, seqSelfAdjointExtend_smul seq E h4]
    change RCLike.re ⟪e 0, ((⟪e 0, A (e 0)⟫_ℂ).re • L E₁ + (⟪e 1, A (e 1)⟫_ℂ).re • L E₂ +
        (⟪e 0, A (e 1)⟫_ℂ).re • L S_re + (⟪e 0, A (e 1)⟫_ℂ).im • L S_im) (e 0)⟫_ℂ = _
    rw [hLE₁, hLE₂, smul_zero, add_zero]
    simp only [add_apply, smul_apply, real_smul_eq_ofReal_smul, inner_add_right,
      inner_smul_right, map_add, RCLike.re_eq_complex_re, Complex.re_ofReal_mul]
    have hE1_00 : (⟪e 0, E₁ (e 0)⟫_ℂ).re = 1 := by simp [E₁]
    rw [hE1_00, mul_one]
    rfl
  have h_pos_uv : ∀ u v : ℝ, 0 ≤ 1 + u * n + v * m := by
    intro u v
    let w : ℂ := (u : ℂ) + (v : ℂ) * Complex.I
    have hw_sq : ‖w‖ ^ 2 = 1 * (u ^ 2 + v ^ 2) := by
      rw [one_mul, ← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]
    have hcomb_nn : 0 ≤ (1 : ℂ) • E₁ + w • rankOneOp e 0 1 +
        star w • rankOneOp e 1 0 + ((u ^ 2 + v ^ 2 : ℝ) : ℂ) • E₂ :=
      hermitianComb_nonneg e zero_le_one (by positivity) hw_sq.le
    have hcomb_eq : (1 : ℂ) • E₁ + w • rankOneOp e 0 1 +
        star w • rankOneOp e 1 0 + ((u ^ 2 + v ^ 2 : ℝ) : ℂ) • E₂ =
        E₁ + (u ^ 2 + v ^ 2) • E₂ + u • S_re + v • S_im := by
      ext x
      have hconj : star w = (u : ℂ) - (v : ℂ) * Complex.I := by
        apply Complex.ext <;> simp [w]
      simp only [add_apply, sub_apply, smul_apply, rankOneOp_apply, E₁, E₂, S_re, S_im,
        real_smul_eq_ofReal_smul]
      rw [hconj]
      dsimp only [w]
      module
    rw [hcomb_eq] at hcomb_nn
    have hL_nn := seqSelfAdjointExtend_nonneg seq E hcomb_nn
    have hre := (ContinuousLinearMap.nonneg_iff_isPositive.mp hL_nn).re_inner_nonneg_right (e 0)
    have h1 : IsSelfAdjoint E₁ := isSelfAdjoint_rankOneOp_self e 0
    have h2 : IsSelfAdjoint E₂ := isSelfAdjoint_rankOneOp_self e 1
    have h3 : IsSelfAdjoint S_re := isSelfAdjoint_symm_offDiag e
    have h4 : IsSelfAdjoint S_im := isSelfAdjoint_skew_offDiag e
    have hu2v2 : IsSelfAdjoint (u ^ 2 + v ^ 2) := by simp [IsSelfAdjoint]
    have hu_sa : IsSelfAdjoint u := by simp [IsSelfAdjoint]
    have hv_sa : IsSelfAdjoint v := by simp [IsSelfAdjoint]
    have hA_sa : IsSelfAdjoint (E₁ + (u ^ 2 + v ^ 2) • E₂ + u • S_re + v • S_im) :=
      ((h1.add (hu2v2.smul h2)).add (hu_sa.smul h3)).add (hv_sa.smul h4)
    change 0 ≤ RCLike.re ⟪e 0, L (E₁ + (u ^ 2 + v ^ 2) • E₂ + u • S_re + v • S_im) (e 0)⟫_ℂ at hre
    rw [h_formula hA_sa] at hre
    have h00 : RCLike.re ⟪e 0, (E₁ + (u ^ 2 + v ^ 2) • E₂ + u • S_re + v • S_im) (e 0)⟫_ℂ = 1 := by
      simp [E₁, E₂, S_re, S_im]
    have h01 : ⟪e 0, (E₁ + (u ^ 2 + v ^ 2) • E₂ + u • S_re + v • S_im) (e 1)⟫_ℂ =
        (u : ℂ) + (v : ℂ) * Complex.I := by
      simp [E₁, E₂, S_re, S_im]
    rw [h00, h01] at hre
    simpa [RCLike.re_eq_complex_re] using hre
  have hn0 : n = 0 := by
    by_contra hn
    have h := h_pos_uv (-2 / n) 0
    have hcalc : 1 + (-2 / n) * n + 0 * m = -1 := by
      field_simp [hn]
      ring
    linarith
  have hm0 : m = 0 := by
    by_contra hm
    have h := h_pos_uv 0 (-2 / m)
    have hcalc : 1 + 0 * n + (-2 / m) * m = -1 := by
      field_simp [hm]
      ring
    linarith
  change RCLike.re ⟪e 0, L T (e 0)⟫_ℂ = _
  rw [h_formula hT, hn0, hm0, mul_zero, mul_zero, add_zero, add_zero]

private lemma exists_basis_of_projection_of_finrank_two
    (hdim : Module.finrank ℂ H = 2) (E : QuantumEffect H) (hE : E.IsProjectionEffect) :
    E = 0 ∨ E = 1 ∨ ∃ e : OrthonormalBasis (Fin 2) ℂ H,
      (E : H →L[ℂ] H) (e 0) = e 0 ∧ (E : H →L[ℂ] H) (e 1) = 0 := by
  have : FiniteDimensional ℂ H := .of_finrank_pos (by omega)
  have hE_symm : LinearMap.IsSymmetric ((E : H →L[ℂ] H) : H →ₗ[ℂ] H) :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp E.isSelfAdjoint
  have : IsStarNormal ((E : H →L[ℂ] H) : H →ₗ[ℂ] H) :=
    ((LinearMap.isSymmetric_iff_isSelfAdjoint _).mp hE_symm).isStarNormal
  obtain ⟨b, μ, hb⟩ := LinearMap.exists_orthonormalBasis_apply_eq_smul_of_isStarNormal
    ((E : H →L[ℂ] H) : H →ₗ[ℂ] H) (ι := Fin 2) (by simp [hdim])
  have hμ : ∀ i : Fin 2, μ i = 0 ∨ μ i = 1 := by
    intro i
    have hEi : (E : H →L[ℂ] H) (b i) = μ i • b i := hb i
    have hidemp := DFunLike.congr_fun hE.isIdempotentElem (b i)
    rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, hEi, map_smul, hEi,
      smul_smul, ← sub_eq_zero, ← sub_smul, smul_eq_zero] at hidemp
    rcases hidemp with hmul | hbi0
    · have hfac : μ i * (μ i - 1) = 0 := by linear_combination hmul
      rcases mul_eq_zero.mp hfac with h0 | h1
      · exact Or.inl h0
      · exact Or.inr (sub_eq_zero.mp h1)
    · exact absurd hbi0 (b.orthonormal.ne_zero i)
  have hb' : ∀ i : Fin 2, (E : H →L[ℂ] H) (b i) = μ i • b i := hb
  rcases hμ 0 with h0 | h0 <;> rcases hμ 1 with h1 | h1
  · left
    apply QuantumEffect.ext
    apply ContinuousLinearMap.coe_injective
    refine b.toBasis.ext fun i => ?_
    fin_cases i
    · simp [hb' 0, h0]
    · simp [hb' 1, h1]
  · right; right
    refine ⟨b.reindex (Equiv.swap 0 1), ?_, ?_⟩
    · simp [hb' 1, h1]
    · simp [hb' 0, h0]
  · right; right
    refine ⟨b, ?_, ?_⟩
    · simp [hb' 0, h0]
    · simp [hb' 1, h1]
  · right; left
    apply QuantumEffect.ext
    apply ContinuousLinearMap.coe_injective
    refine b.toBasis.ext fun i => ?_
    fin_cases i
    · simp [hb' 0, h0]
    · simp [hb' 1, h1]

/-- **Lemma 3.1**: On a two-dimensional complex Hilbert space `H`, every sequential product
`seq` agrees with the Lüders product `E B E` on any sharp projection effect `E`. -/
theorem projection_seq_eq_mul_of_finrank_two
    (hdim : Module.finrank ℂ H = 2) (E B : QuantumEffect H) (hE : E.IsProjectionEffect) :
    ((seq E B : QuantumEffect H) : H →L[ℂ] H) = (E : H →L[ℂ] H) * B * E := by
  rcases exists_basis_of_projection_of_finrank_two hdim E hE with rfl | rfl | ⟨e, hE₀, hE₁⟩
  · simp [zero_seq seq]
  · simp [IsSequentialProduct.one_seq (seq := seq)]
  · have hE_sa : IsSelfAdjoint (E : H →L[ℂ] H) := E.isSelfAdjoint
    have hE_adj : ContinuousLinearMap.adjoint (E : H →L[ℂ] H) = E := hE_sa.adjoint_eq
    have h_mul_00 : ⟪e 0, ((E : H →L[ℂ] H) * B * E) (e 0)⟫_ℂ = ⟪e 0, (B : H →L[ℂ] H) (e 0)⟫_ℂ := by
      rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.comp_apply, hE₀, ← ContinuousLinearMap.adjoint_inner_left, hE_adj, hE₀]
    have h_mul_01 : ⟪e 0, ((E : H →L[ℂ] H) * B * E) (e 1)⟫_ℂ = 0 := by
      rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.comp_apply, hE₁, ContinuousLinearMap.map_zero,
        ContinuousLinearMap.map_zero, inner_zero_right]
    have h_mul_10 : ⟪e 1, ((E : H →L[ℂ] H) * B * E) (e 0)⟫_ℂ = 0 := by
      rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_inner_left, hE_adj, hE₁,
        inner_zero_left]
    have h_mul_11 : ⟪e 1, ((E : H →L[ℂ] H) * B * E) (e 1)⟫_ℂ = 0 := by
      rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.comp_apply, hE₁, ContinuousLinearMap.map_zero,
        ContinuousLinearMap.map_zero, inner_zero_right]
    have h_seq_00 : ⟪e 0, (seq E B : H →L[ℂ] H) (e 0)⟫_ℂ = ⟪e 0, (B : H →L[ℂ] H) (e 0)⟫_ℂ := by
      have hre := re_inner_seqSelfAdjointExtend_projection seq e E hE hE₀ hE₁ B.isSelfAdjoint
      rw [seqSelfAdjointExtend_of_effect seq E B] at hre
      rw [selfAdjoint_inner_eq_ofReal (seq E B).isSelfAdjoint (e 0),
        selfAdjoint_inner_eq_ofReal B.isSelfAdjoint (e 0)]
      exact congrArg Complex.ofReal hre
    have h_seq_11 : ⟪e 1, (seq E B : H →L[ℂ] H) (e 1)⟫_ℂ = 0 := by
      let e' : OrthonormalBasis (Fin 2) ℂ H := e.reindex (Equiv.swap 0 1)
      have hE'₀ : (E.oneSub : H →L[ℂ] H) (e' 0) = e' 0 := by simp [e', hE₁]
      have hE'₁ : (E.oneSub : H →L[ℂ] H) (e' 1) = 0 := by simp [e', hE₀]
      have hre := re_inner_seqSelfAdjointExtend_projection seq e' E.oneSub hE.one_sub hE'₀ hE'₁
        (seq E B).isSelfAdjoint
      have hcomp_zero : seq E.oneSub (seq E B) = 0 := by
        have hle1 : seq E B ≤ E := by
          simpa [seq_one seq] using seq_monotone_right seq (A := E) (le_top : B ≤ 1)
        have hle2 := seq_monotone_right seq (A := E.oneSub) hle1
        rw [oneSub_seq_projection seq hE] at hle2
        exact le_antisymm hle2 bot_le
      rw [seqSelfAdjointExtend_of_effect seq E.oneSub (seq E B), hcomp_zero,
        QuantumEffect.coe_zero, zero_apply, inner_zero_right, map_zero] at hre
      have he'0 : e' 0 = e 1 := by simp [e']
      rw [he'0] at hre
      rw [selfAdjoint_inner_eq_ofReal (seq E B).isSelfAdjoint (e 1)]
      change ((RCLike.re ⟪e 1, (seq E B : H →L[ℂ] H) (e 1)⟫_ℂ : ℝ) : ℂ) = 0
      rw [← hre, Complex.ofReal_zero]
    have h_seq_01 : ⟪e 0, (seq E B : H →L[ℂ] H) (e 1)⟫_ℂ = 0 :=
      offDiag_eq_zero_of_nonneg_of_diag_eq_zero e (seq E B).nonneg h_seq_11
    have h_seq_10 : ⟪e 1, (seq E B : H →L[ℂ] H) (e 0)⟫_ℂ = 0 := by
      rw [selfAdjoint_inner_swap (seq E B).isSelfAdjoint (e 0) (e 1), h_seq_01, star_zero]
    exact eq_of_basis_two_inner e (h_seq_00.trans h_mul_00.symm)
      (h_seq_01.trans h_mul_01.symm) (h_seq_10.trans h_mul_10.symm) (h_seq_11.trans h_mul_11.symm)

/-- **Lemma 3.1 (Lüders form)**: On a two-dimensional complex Hilbert space `H`, `seq E B` equals
`ludersProduct E B` for every sharp projection effect `E` and quantum effect `B`. -/
theorem projection_seq_eq_luders_of_finrank_two
    (hdim : Module.finrank ℂ H = 2) (E B : QuantumEffect H) (hE : E.IsProjectionEffect) :
    seq E B = ludersProduct E B := by
  apply QuantumEffect.ext
  have hsqrt : CFC.sqrt (E : H →L[ℂ] H) = E := CFC.sqrt_unique hE.isIdempotentElem E.nonneg
  rw [projection_seq_eq_mul_of_finrank_two seq hdim E B hE, coe_ludersProduct, hsqrt,
    ← ContinuousLinearMap.mul_def, ← ContinuousLinearMap.mul_def, mul_assoc]

/-- **Corollary 3.2 (operator form)**: For a sharp projection effect `E` on a two-dimensional
complex Hilbert space `H` and `a ∈ [0, 1]`, `((seq (a • E) B : QuantumEffect H) : H →L[ℂ] H) =`
`a • ((E : H →L[ℂ] H) * B * E)`. -/
theorem coe_scale_projection_seq_eq_of_finrank_two
    (hdim : Module.finrank ℂ H = 2) (E : QuantumEffect H) (hE : E.IsProjectionEffect)
    (a : ℝ) (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1) (B : QuantumEffect H) :
    ((seq (E.scale a ha₀ ha₁) B : QuantumEffect H) : H →L[ℂ] H) =
      a • ((E : H →L[ℂ] H) * B * E) := by
  rw [(scale_seq_eq_seq_scale seq a ha₀ ha₁ E B).1,
    (scale_seq_eq_seq_scale seq a ha₀ ha₁ E B).2, QuantumEffect.coe_scale,
    projection_seq_eq_mul_of_finrank_two seq hdim E B hE]

/-- **Corollary 3.2 (Lüders form)**: For a sharp projection effect `E` on a two-dimensional
complex Hilbert space `H` and `a ∈ [0, 1]`, `seq (a • E) B = ludersProduct (a • E) B`. -/
theorem scale_projection_seq_eq_luders_of_finrank_two
    (hdim : Module.finrank ℂ H = 2) (E : QuantumEffect H) (hE : E.IsProjectionEffect)
    (a : ℝ) (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1) (B : QuantumEffect H) :
    seq (E.scale a ha₀ ha₁) B = ludersProduct (E.scale a ha₀ ha₁) B := by
  apply QuantumEffect.ext
  have hs_nn : 0 ≤ Real.sqrt a • (E : H →L[ℂ] H) := by
    rw [← algebraMap_smul ℂ (Real.sqrt a) (E : H →L[ℂ] H)]
    exact smul_nonneg (Complex.real_le_real.mpr (Real.sqrt_nonneg a)) E.nonneg
  have hs_sq : (Real.sqrt a • (E : H →L[ℂ] H)) * (Real.sqrt a • (E : H →L[ℂ] H)) =
      ((E.scale a ha₀ ha₁ : QuantumEffect H) : H →L[ℂ] H) := by
    rw [smul_mul_smul_comm, Real.mul_self_sqrt ha₀, hE.isIdempotentElem, QuantumEffect.coe_scale]
  have hsqrt : CFC.sqrt ((E.scale a ha₀ ha₁ : QuantumEffect H) : H →L[ℂ] H) =
      Real.sqrt a • (E : H →L[ℂ] H) := CFC.sqrt_unique hs_sq hs_nn
  rw [coe_scale_projection_seq_eq_of_finrank_two seq hdim E hE a ha₀ ha₁ B, coe_ludersProduct,
    hsqrt]
  ext x
  simp [ContinuousLinearMap.mul_def, smul_smul, Real.mul_self_sqrt ha₀]

end LemmaAndCorollary

section TheoremThreeTwo

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
private noncomputable def diagOp (e : OrthonormalBasis (Fin 2) ℂ H) (d₀ d₁ : ℝ) :
    H →L[ℂ] H :=
  (d₀ : ℂ) • rankOneOp e 0 0 + (d₁ : ℂ) • rankOneOp e 1 1

omit [CompleteSpace H] in
@[simp]
private lemma diagOp_apply_zero (e : OrthonormalBasis (Fin 2) ℂ H) (d₀ d₁ : ℝ) :
    diagOp e d₀ d₁ (e 0) = (d₀ : ℂ) • e 0 := by
  simp [diagOp]

omit [CompleteSpace H] in
@[simp]
private lemma diagOp_apply_one (e : OrthonormalBasis (Fin 2) ℂ H) (d₀ d₁ : ℝ) :
    diagOp e d₀ d₁ (e 1) = (d₁ : ℂ) • e 1 := by
  simp [diagOp]

private lemma diagOp_nonneg (e : OrthonormalBasis (Fin 2) ℂ H) {d₀ d₁ : ℝ}
    (h₀ : 0 ≤ d₀) (h₁ : 0 ≤ d₁) :
    0 ≤ diagOp e d₀ d₁ := by
  have heq : diagOp e d₀ d₁ = (d₀ : ℂ) • rankOneOp e 0 0 + (0 : ℂ) • rankOneOp e 0 1 +
      star (0 : ℂ) • rankOneOp e 1 0 + (d₁ : ℂ) • rankOneOp e 1 1 := by
    simp [diagOp]
  rw [heq]
  exact hermitianComb_nonneg e h₀ h₁ (by simpa using mul_nonneg h₀ h₁)

omit [CompleteSpace H] in
private lemma diagOp_one (e : OrthonormalBasis (Fin 2) ℂ H) :
    diagOp e 1 1 = 1 := by
  refine eq_of_basis_two_inner e ?_ ?_ ?_ ?_ <;>
  · simp [orthonormal_iff_ite.mp e.orthonormal]

private lemma diagOp_le_one (e : OrthonormalBasis (Fin 2) ℂ H) {d₀ d₁ : ℝ}
    (h₀ : d₀ ≤ 1) (h₁ : d₁ ≤ 1) :
    diagOp e d₀ d₁ ≤ 1 := by
  rw [← sub_nonneg]
  have hsub : (1 : H →L[ℂ] H) - diagOp e d₀ d₁ = diagOp e (1 - d₀) (1 - d₁) := by
    rw [← diagOp_one e]
    ext x
    simp [diagOp, sub_smul]
    module
  rw [hsub]
  exact diagOp_nonneg e (sub_nonneg.mpr h₀) (sub_nonneg.mpr h₁)

private noncomputable def diagEffect (e : OrthonormalBasis (Fin 2) ℂ H)
    {d₀ d₁ : ℝ} (h₀₀ : 0 ≤ d₀) (h₀₁ : d₀ ≤ 1) (h₁₀ : 0 ≤ d₁) (h₁₁ : d₁ ≤ 1) :
    QuantumEffect H :=
  ⟨diagOp e d₀ d₁, diagOp_nonneg e h₀₀ h₁₀, diagOp_le_one e h₀₁ h₁₁⟩

@[simp]
private lemma coe_diagEffect (e : OrthonormalBasis (Fin 2) ℂ H)
    {d₀ d₁ : ℝ} (h₀₀ : 0 ≤ d₀) (h₀₁ : d₀ ≤ 1) (h₁₀ : 0 ≤ d₁) (h₁₁ : d₁ ≤ 1) :
    ((diagEffect e h₀₀ h₀₁ h₁₀ h₁₁ : QuantumEffect H) : H →L[ℂ] H) = diagOp e d₀ d₁ :=
  rfl

private noncomputable def projZeroEffect (e : OrthonormalBasis (Fin 2) ℂ H) : QuantumEffect H :=
  diagEffect e zero_le_one le_rfl le_rfl zero_le_one

private noncomputable def projOneEffect (e : OrthonormalBasis (Fin 2) ℂ H) : QuantumEffect H :=
  diagEffect e le_rfl zero_le_one zero_le_one le_rfl

private lemma coe_projZeroEffect (e : OrthonormalBasis (Fin 2) ℂ H) :
    ((projZeroEffect e : QuantumEffect H) : H →L[ℂ] H) = rankOneOp e 0 0 := by
  simp [projZeroEffect, diagOp]

private lemma coe_projOneEffect (e : OrthonormalBasis (Fin 2) ℂ H) :
    ((projOneEffect e : QuantumEffect H) : H →L[ℂ] H) = rankOneOp e 1 1 := by
  simp [projOneEffect, diagOp]

private lemma isProjectionEffect_projZeroEffect (e : OrthonormalBasis (Fin 2) ℂ H) :
    (projZeroEffect e).IsProjectionEffect := by
  refine ⟨?_, (projZeroEffect e).isSelfAdjoint⟩
  rw [IsIdempotentElem, coe_projZeroEffect]
  refine eq_of_basis_two_inner e ?_ ?_ ?_ ?_ <;>
  · simp [ContinuousLinearMap.mul_def, orthonormal_iff_ite.mp e.orthonormal]

private lemma isProjectionEffect_projOneEffect (e : OrthonormalBasis (Fin 2) ℂ H) :
    (projOneEffect e).IsProjectionEffect := by
  refine ⟨?_, (projOneEffect e).isSelfAdjoint⟩
  rw [IsIdempotentElem, coe_projOneEffect]
  refine eq_of_basis_two_inner e ?_ ?_ ?_ ?_ <;>
  · simp [ContinuousLinearMap.mul_def, orthonormal_iff_ite.mp e.orthonormal]

private lemma diag_bounds_of_effect (e : OrthonormalBasis (Fin 2) ℂ H) (A : QuantumEffect H)
    {d₀ d₁ : ℝ} (hA₀ : (A : H →L[ℂ] H) (e 0) = (d₀ : ℂ) • e 0)
    (hA₁ : (A : H →L[ℂ] H) (e 1) = (d₁ : ℂ) • e 1) :
    0 ≤ d₀ ∧ d₀ ≤ 1 ∧ 0 ≤ d₁ ∧ d₁ ≤ 1 := by
  have hpos := (ContinuousLinearMap.nonneg_iff_isPositive.mp A.nonneg).re_inner_nonneg_right
  have hle :=
    (ContinuousLinearMap.nonneg_iff_isPositive.mp (sub_nonneg.mpr A.le_one)).re_inner_nonneg_right
  have h00 : 0 ≤ d₀ := by simpa [hA₀] using hpos (e 0)
  have h10 : 0 ≤ d₁ := by simpa [hA₁] using hpos (e 1)
  have h01 : d₀ ≤ 1 := by
    have h := hle (e 0)
    simp only [sub_apply, one_apply_eq_self, hA₀, inner_sub_right, inner_smul_right,
      orthonormal_iff_ite.mp e.orthonormal, ↓reduceIte, mul_one, map_sub,
      RCLike.re_eq_complex_re, Complex.ofReal_re, sub_nonneg] at h
    exact h
  have h11 : d₁ ≤ 1 := by
    have h := hle (e 1)
    simp only [sub_apply, one_apply_eq_self, hA₁, inner_sub_right, inner_smul_right,
      orthonormal_iff_ite.mp e.orthonormal, ↓reduceIte, mul_one, map_sub,
      RCLike.re_eq_complex_re, Complex.ofReal_re, sub_nonneg] at h
    exact h
  exact ⟨h00, h01, h10, h11⟩

private lemma diagEffect_eq_add_scales (e : OrthonormalBasis (Fin 2) ℂ H)
    {d₀ d₁ : ℝ} (h₀₀ : 0 ≤ d₀) (h₀₁ : d₀ ≤ 1) (h₁₀ : 0 ≤ d₁) (h₁₁ : d₁ ≤ 1) :
    ((diagEffect e h₀₀ h₀₁ h₁₀ h₁₁ : QuantumEffect H) : H →L[ℂ] H) =
      (((projZeroEffect e).scale d₀ h₀₀ h₀₁ : QuantumEffect H) : H →L[ℂ] H) +
        (((projOneEffect e).scale d₁ h₁₀ h₁₁ : QuantumEffect H) : H →L[ℂ] H) := by
  refine eq_of_basis_two_inner e ?_ ?_ ?_ ?_ <;>
  · simp [coe_projZeroEffect, coe_projOneEffect, orthonormal_iff_ite.mp e.orthonormal]

private lemma comm_proj_diag
    (seq : QuantumEffect H → QuantumEffect H → QuantumEffect H) [IsSequentialProduct seq]
    (hdim : Module.finrank ℂ H = 2) (e : OrthonormalBasis (Fin 2) ℂ H)
    {d₀ d₁ : ℝ} (h₀₀ : 0 ≤ d₀) (h₀₁ : d₀ ≤ 1) (h₁₀ : 0 ≤ d₁) (h₁₁ : d₁ ≤ 1) :
    let D := diagEffect e h₀₀ h₀₁ h₁₀ h₁₁
    seq (projZeroEffect e) D = seq D (projZeroEffect e) ∧
    seq (projOneEffect e) D = seq D (projOneEffect e) := by
  intro D
  let P₀ := projZeroEffect e
  let P₁ := projOneEffect e
  let A₀ := P₀.scale d₀ h₀₀ h₀₁
  let A₁ := P₁.scale d₁ h₁₀ h₁₁
  have hadd := (diagEffect_eq_add_scales e h₀₀ h₀₁ h₁₀ h₁₁).symm
  have hsum_le : ((A₀ : QuantumEffect H) : H →L[ℂ] H) + (A₁ : H →L[ℂ] H) ≤ 1 := by
    rw [hadd]
    exact D.le_one
  have hD_eq : D = A₀.add A₁ hsum_le := QuantumEffect.ext hadd.symm
  have hcomm0 : seq P₀ A₀ = seq A₀ P₀ :=
    (comm_scale_projection_of_le seq P₀ P₀ (isProjectionEffect_projZeroEffect e)
      d₀ h₀₀ h₀₁ le_rfl).symm
  have hcomm1 : seq P₁ A₁ = seq A₁ P₁ :=
    (comm_scale_projection_of_le seq P₁ P₁ (isProjectionEffect_projOneEffect e)
      d₁ h₁₀ h₁₁ le_rfl).symm
  have hzero01 : seq P₀ A₁ = 0 := by
    apply QuantumEffect.ext
    rw [projection_seq_eq_mul_of_finrank_two seq hdim P₀ A₁ (isProjectionEffect_projZeroEffect e)]
    refine eq_of_basis_two_inner e ?_ ?_ ?_ ?_ <;>
    · simp [A₁, P₀, P₁, coe_projZeroEffect, coe_projOneEffect, ContinuousLinearMap.mul_def,
        orthonormal_iff_ite.mp e.orthonormal]
  have hzero10 : seq P₁ A₀ = 0 := by
    apply QuantumEffect.ext
    rw [projection_seq_eq_mul_of_finrank_two seq hdim P₁ A₀ (isProjectionEffect_projOneEffect e)]
    refine eq_of_basis_two_inner e ?_ ?_ ?_ ?_ <;>
    · simp [A₀, P₀, P₁, coe_projZeroEffect, coe_projOneEffect, ContinuousLinearMap.mul_def,
        orthonormal_iff_ite.mp e.orthonormal]
  rw [hD_eq]
  exact ⟨IsSequentialProduct.comm_add_of_comm (seq := seq) A₀ A₁ P₀ hcomm0
      (IsSequentialProduct.comm_of_seq_eq_zero (seq := seq) P₀ A₁ hzero01) hsum_le,
    IsSequentialProduct.comm_add_of_comm (seq := seq) A₀ A₁ P₁
      (IsSequentialProduct.comm_of_seq_eq_zero (seq := seq) P₁ A₀ hzero10) hcomm1 hsum_le⟩

private lemma seqSelfAdjointExtend_diag_basis
    (seq : QuantumEffect H → QuantumEffect H → QuantumEffect H) [IsSequentialProduct seq]
    (hdim : Module.finrank ℂ H = 2) (e : OrthonormalBasis (Fin 2) ℂ H)
    {d₀ d₁ : ℝ} (h₀₀ : 0 ≤ d₀) (h₀₁ : d₀ ≤ 1) (h₁₀ : 0 ≤ d₁) (h₁₁ : d₁ ≤ 1) :
    let D := diagEffect e h₀₀ h₀₁ h₁₀ h₁₁
    seqSelfAdjointExtend seq D (rankOneOp e 0 0) = d₀ • rankOneOp e 0 0 ∧
    seqSelfAdjointExtend seq D (rankOneOp e 1 1) = d₁ • rankOneOp e 1 1 := by
  intro D
  obtain ⟨hc0, hc1⟩ := comm_proj_diag seq hdim e h₀₀ h₀₁ h₁₀ h₁₁
  constructor
  · rw [← coe_projZeroEffect e, seqSelfAdjointExtend_of_effect, ← hc0,
      ← QuantumEffect.coe_scale d₀ h₀₀ h₀₁ (projZeroEffect e)]
    congr 1
    apply QuantumEffect.ext
    rw [projection_seq_eq_mul_of_finrank_two seq hdim (projZeroEffect e) D
      (isProjectionEffect_projZeroEffect e)]
    refine eq_of_basis_two_inner e ?_ ?_ ?_ ?_ <;>
    · simp [D, coe_projZeroEffect, ContinuousLinearMap.mul_def,
        orthonormal_iff_ite.mp e.orthonormal]
  · rw [← coe_projOneEffect e, seqSelfAdjointExtend_of_effect, ← hc1,
      ← QuantumEffect.coe_scale d₁ h₁₀ h₁₁ (projOneEffect e)]
    congr 1
    apply QuantumEffect.ext
    rw [projection_seq_eq_mul_of_finrank_two seq hdim (projOneEffect e) D
      (isProjectionEffect_projOneEffect e)]
    refine eq_of_basis_two_inner e ?_ ?_ ?_ ?_ <;>
    · simp [D, coe_projOneEffect, ContinuousLinearMap.mul_def,
        orthonormal_iff_ite.mp e.orthonormal]

private lemma hermitianComb_eq_real_imag (e : OrthonormalBasis (Fin 2) ℂ H) (p q u v : ℝ) :
    (p : ℂ) • rankOneOp e 0 0 + ((u : ℂ) + (v : ℂ) * Complex.I) • rankOneOp e 0 1 +
      star ((u : ℂ) + (v : ℂ) * Complex.I) • rankOneOp e 1 0 + (q : ℂ) • rankOneOp e 1 1 =
    p • rankOneOp e 0 0 + q • rankOneOp e 1 1 +
      u • (rankOneOp e 0 1 + rankOneOp e 1 0) +
      v • (Complex.I • rankOneOp e 0 1 - Complex.I • rankOneOp e 1 0) := by
  ext x
  have hconj : star ((u : ℂ) + (v : ℂ) * Complex.I) = (u : ℂ) - (v : ℂ) * Complex.I := by
    apply Complex.ext <;> simp
  simp only [add_apply, sub_apply, smul_apply, rankOneOp_apply, real_smul_eq_ofReal_smul]
  rw [hconj]
  module

private lemma seqSelfAdjointExtend_diag_linear
    (seq : QuantumEffect H → QuantumEffect H → QuantumEffect H) [IsSequentialProduct seq]
    (hdim : Module.finrank ℂ H = 2) (e : OrthonormalBasis (Fin 2) ℂ H)
    {d₀ d₁ : ℝ} (h₀₀ : 0 ≤ d₀) (h₀₁ : d₀ ≤ 1) (h₁₀ : 0 ≤ d₁) (h₁₁ : d₁ ≤ 1)
    (p q u v : ℝ) :
    let D := diagEffect e h₀₀ h₀₁ h₁₀ h₁₁
    let S_re := rankOneOp e 0 1 + rankOneOp e 1 0
    let S_im := Complex.I • rankOneOp e 0 1 - Complex.I • rankOneOp e 1 0
    seqSelfAdjointExtend seq D
      (p • rankOneOp e 0 0 + q • rankOneOp e 1 1 + u • S_re + v • S_im) =
    (p * d₀) • rankOneOp e 0 0 + (q * d₁) • rankOneOp e 1 1 +
      u • seqSelfAdjointExtend seq D S_re + v • seqSelfAdjointExtend seq D S_im := by
  intro D S_re S_im
  obtain ⟨hLE₁, hLE₂⟩ := seqSelfAdjointExtend_diag_basis seq hdim e h₀₀ h₀₁ h₁₀ h₁₁
  have h1 : IsSelfAdjoint (rankOneOp e 0 0) := isSelfAdjoint_rankOneOp_self e 0
  have h2 : IsSelfAdjoint (rankOneOp e 1 1) := isSelfAdjoint_rankOneOp_self e 1
  have h3 : IsSelfAdjoint S_re := isSelfAdjoint_symm_offDiag e
  have h4 : IsSelfAdjoint S_im := isSelfAdjoint_skew_offDiag e
  have hp : IsSelfAdjoint p := by simp [IsSelfAdjoint]
  have hq : IsSelfAdjoint q := by simp [IsSelfAdjoint]
  have hu : IsSelfAdjoint u := by simp [IsSelfAdjoint]
  have hv : IsSelfAdjoint v := by simp [IsSelfAdjoint]
  have h123 := ((hp.smul h1).add (hq.smul h2)).add (hu.smul h3)
  rw [seqSelfAdjointExtend_add seq D h123 (hv.smul h4),
    seqSelfAdjointExtend_add seq D ((hp.smul h1).add (hq.smul h2)) (hu.smul h3),
    seqSelfAdjointExtend_add seq D (hp.smul h1) (hq.smul h2),
    seqSelfAdjointExtend_smul seq D h1, seqSelfAdjointExtend_smul seq D h2,
    seqSelfAdjointExtend_smul seq D h3, seqSelfAdjointExtend_smul seq D h4]
  change p • seqSelfAdjointExtend seq D (rankOneOp e 0 0) +
      q • seqSelfAdjointExtend seq D (rankOneOp e 1 1) +
      u • seqSelfAdjointExtend seq D S_re + v • seqSelfAdjointExtend seq D S_im = _
  rw [hLE₁, hLE₂, smul_smul, smul_smul]

private lemma seqSelfAdjointExtend_diag_offDiag_diagZero
    (seq : QuantumEffect H → QuantumEffect H → QuantumEffect H) [IsSequentialProduct seq]
    (hdim : Module.finrank ℂ H = 2) (e : OrthonormalBasis (Fin 2) ℂ H)
    {d₀ d₁ : ℝ} (h₀₀ : 0 ≤ d₀) (h₀₁ : d₀ ≤ 1) (h₁₀ : 0 ≤ d₁) (h₁₁ : d₁ ≤ 1) :
    let D := diagEffect e h₀₀ h₀₁ h₁₀ h₁₁
    let S_re := rankOneOp e 0 1 + rankOneOp e 1 0
    let S_im := Complex.I • rankOneOp e 0 1 - Complex.I • rankOneOp e 1 0
    RCLike.re ⟪e 0, seqSelfAdjointExtend seq D S_re (e 0)⟫_ℂ = 0 ∧
    RCLike.re ⟪e 0, seqSelfAdjointExtend seq D S_im (e 0)⟫_ℂ = 0 ∧
    RCLike.re ⟪e 1, seqSelfAdjointExtend seq D S_re (e 1)⟫_ℂ = 0 ∧
    RCLike.re ⟪e 1, seqSelfAdjointExtend seq D S_im (e 1)⟫_ℂ = 0 := by
  intro D S_re S_im
  let L := seqSelfAdjointExtend seq D
  have h_quad : ∀ p q u v : ℝ, 0 ≤ p → 0 ≤ q → u ^ 2 + v ^ 2 ≤ p * q →
      ∀ i : Fin 2, 0 ≤ RCLike.re ⟪e i, ((p * d₀) • rankOneOp e 0 0 +
        (q * d₁) • rankOneOp e 1 1 + u • L S_re + v • L S_im) (e i)⟫_ℂ := by
    intro p q u v hp hq huv i
    let w : ℂ := (u : ℂ) + (v : ℂ) * Complex.I
    have hw_sq : ‖w‖ ^ 2 ≤ p * q := by
      rwa [← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]
    have hnn := hermitianComb_nonneg e hp hq hw_sq
    rw [hermitianComb_eq_real_imag e p q u v] at hnn
    have hL_nn := seqSelfAdjointExtend_nonneg seq D hnn
    rw [seqSelfAdjointExtend_diag_linear seq hdim e h₀₀ h₀₁ h₁₀ h₁₁ p q u v] at hL_nn
    exact (ContinuousLinearMap.nonneg_iff_isPositive.mp hL_nn).re_inner_nonneg_right (e i)
  have hzero_of_quad : ∀ d r : ℝ, 0 ≤ d → (∀ t : ℝ, 0 ≤ t ^ 2 * d + t * r) → r = 0 := by
    intro d r hd hq
    by_contra hr
    have hden : 0 < (d + 1) ^ 2 := by positivity
    have ht := hq (-r / (d + 1))
    have hneg : (-r / (d + 1)) ^ 2 * d + (-r / (d + 1)) * r = -(r ^ 2) / (d + 1) ^ 2 := by
      field_simp
      ring
    rw [hneg] at ht
    have hlt : -(r ^ 2) / (d + 1) ^ 2 < 0 :=
      div_neg_of_neg_of_pos (neg_neg_of_pos (sq_pos_of_ne_zero hr)) hden
    linarith
  rw [RCLike.re_eq_complex_re]
  have hsimp : ∀ (p q u v : ℝ) (i : Fin 2), 0 ≤ p → 0 ≤ q → u ^ 2 + v ^ 2 ≤ p * q →
      0 ≤ p * d₀ * (if i = (0 : Fin 2) ∧ (0 : Fin 2) = i then (1 : ℝ) else 0) +
        q * d₁ * (if i = (1 : Fin 2) ∧ (1 : Fin 2) = i then (1 : ℝ) else 0) +
        u * (⟪e i, L S_re (e i)⟫_ℂ).re + v * (⟪e i, L S_im (e i)⟫_ℂ).re := by
    intro p q u v i hp hq huv
    have h := h_quad p q u v hp hq huv i
    simp only [L, add_apply, smul_apply, real_smul_eq_ofReal_smul, inner_add_right,
      inner_smul_right, inner_rankOneOp_basis, map_add, RCLike.re_eq_complex_re,
      Complex.re_ofReal_mul, apply_ite Complex.re, Complex.one_re, Complex.zero_re] at h
    exact h
  refine ⟨hzero_of_quad d₀ _ h₀₀ fun t => ?_, hzero_of_quad d₀ _ h₀₀ fun t => ?_,
      hzero_of_quad d₁ _ h₁₀ fun t => ?_, hzero_of_quad d₁ _ h₁₀ fun t => ?_⟩
  · have h := hsimp (t ^ 2) 1 t 0 0 (sq_nonneg t) zero_le_one (by simp); simpa using h
  · have h := hsimp (t ^ 2) 1 0 t 0 (sq_nonneg t) zero_le_one (by simp); simpa using h
  · have h := hsimp 1 (t ^ 2) t 0 1 zero_le_one (sq_nonneg t) (by simp); simpa using h
  · have h := hsimp 1 (t ^ 2) 0 t 1 zero_le_one (sq_nonneg t) (by simp); simpa using h

private lemma seq_diag_entries
    (seq : QuantumEffect H → QuantumEffect H → QuantumEffect H) [IsSequentialProduct seq]
    (hdim : Module.finrank ℂ H = 2) (e : OrthonormalBasis (Fin 2) ℂ H)
    {d₀ d₁ : ℝ} (h₀₀ : 0 ≤ d₀) (h₀₁ : d₀ ≤ 1) (h₁₀ : 0 ≤ d₁) (h₁₁ : d₁ ≤ 1)
    (B : QuantumEffect H) :
    let D := diagEffect e h₀₀ h₀₁ h₁₀ h₁₁
    let S_re := rankOneOp e 0 1 + rankOneOp e 1 0
    let S_im := Complex.I • rankOneOp e 0 1 - Complex.I • rankOneOp e 1 0
    let w_re := ⟪e 0, seqSelfAdjointExtend seq D S_re (e 1)⟫_ℂ
    let w_im := ⟪e 0, seqSelfAdjointExtend seq D S_im (e 1)⟫_ℂ
    ⟪e 0, (seq D B : H →L[ℂ] H) (e 0)⟫_ℂ = (d₀ : ℂ) * ⟪e 0, (B : H →L[ℂ] H) (e 0)⟫_ℂ ∧
    ⟪e 1, (seq D B : H →L[ℂ] H) (e 1)⟫_ℂ = (d₁ : ℂ) * ⟪e 1, (B : H →L[ℂ] H) (e 1)⟫_ℂ ∧
    ⟪e 0, (seq D B : H →L[ℂ] H) (e 1)⟫_ℂ =
      ((⟪e 0, (B : H →L[ℂ] H) (e 1)⟫_ℂ).re : ℂ) * w_re +
        ((⟪e 0, (B : H →L[ℂ] H) (e 1)⟫_ℂ).im : ℂ) * w_im := by
  intro D S_re S_im w_re w_im
  let L := seqSelfAdjointExtend seq D
  obtain ⟨hre00, him00, hre11, him11⟩ :=
    seqSelfAdjointExtend_diag_offDiag_diagZero seq hdim e h₀₀ h₀₁ h₁₀ h₁₁
  have hB_sa : IsSelfAdjoint (B : H →L[ℂ] H) := B.isSelfAdjoint
  have hLB : ((seq D B : QuantumEffect H) : H →L[ℂ] H) =
      ((⟪e 0, (B : H →L[ℂ] H) (e 0)⟫_ℂ).re * d₀) • rankOneOp e 0 0 +
      ((⟪e 1, (B : H →L[ℂ] H) (e 1)⟫_ℂ).re * d₁) • rankOneOp e 1 1 +
      (⟪e 0, (B : H →L[ℂ] H) (e 1)⟫_ℂ).re • L S_re +
      (⟪e 0, (B : H →L[ℂ] H) (e 1)⟫_ℂ).im • L S_im := by
    rw [← seqSelfAdjointExtend_of_effect seq D B]
    conv_lhs => rw [selfAdjoint_decomp e hB_sa]
    exact seqSelfAdjointExtend_diag_linear seq hdim e h₀₀ h₀₁ h₁₀ h₁₁ _ _ _ _
  have hSre_sa : IsSelfAdjoint (L S_re) :=
    isSelfAdjoint_seqSelfAdjointExtend seq D (isSelfAdjoint_symm_offDiag e)
  have hSim_sa : IsSelfAdjoint (L S_im) :=
    isSelfAdjoint_seqSelfAdjointExtend seq D (isSelfAdjoint_skew_offDiag e)
  have hdiag0 : ∀ (T : H →L[ℂ] H) (i : Fin 2), IsSelfAdjoint T →
      RCLike.re ⟪e i, T (e i)⟫_ℂ = 0 → ⟪e i, T (e i)⟫_ℂ = 0 := fun T i hT hre => by
    rw [selfAdjoint_inner_eq_ofReal hT (e i)]
    exact Complex.ofReal_eq_zero.mpr hre
  have hSre00 := hdiag0 _ 0 hSre_sa hre00
  have hSim00 := hdiag0 _ 0 hSim_sa him00
  have hSre11 := hdiag0 _ 1 hSre_sa hre11
  have hSim11 := hdiag0 _ 1 hSim_sa him11
  refine ⟨?_, ?_, ?_⟩
  · rw [hLB]
    simp only [add_apply, smul_apply, real_smul_eq_ofReal_smul, inner_add_right, inner_smul_right,
      inner_rankOneOp_basis, hSre00, hSim00]
    rw [selfAdjoint_inner_eq_ofReal hB_sa (e 0)]
    simp
    ring
  · rw [hLB]
    simp only [add_apply, smul_apply, real_smul_eq_ofReal_smul, inner_add_right, inner_smul_right,
      inner_rankOneOp_basis, hSre11, hSim11]
    rw [selfAdjoint_inner_eq_ofReal hB_sa (e 1)]
    simp
    ring
  · rw [hLB]
    simp only [add_apply, smul_apply, real_smul_eq_ofReal_smul, inner_add_right, inner_smul_right,
      inner_rankOneOp_basis]
    simp [w_re, w_im, L]

omit [CompleteSpace H] in
private lemma complex_eq_pm_I_mul_of_normSq_eq {w₁ w₂ : ℂ} {c : ℝ}
    (h1 : Complex.normSq w₁ = c) (h2 : Complex.normSq w₂ = c)
    (hplus : Complex.normSq (w₁ + w₂) ≤ 2 * c)
    (hminus : Complex.normSq (w₁ - w₂) ≤ 2 * c) :
    w₂ = Complex.I * w₁ ∨ w₂ = -Complex.I * w₁ := by
  rw [Complex.normSq_apply] at h1 h2 hplus hminus
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im] at hplus hminus
  have horth : w₁.re * w₂.re + w₁.im * w₂.im = 0 := by nlinarith
  have hdet_sq : (w₂.re * w₁.im - w₂.im * w₁.re) ^ 2 = c ^ 2 := by
    calc
      (w₂.re * w₁.im - w₂.im * w₁.re) ^ 2
        = (w₁.re * w₁.re + w₁.im * w₁.im) * (w₂.re * w₂.re + w₂.im * w₂.im) -
            (w₁.re * w₂.re + w₁.im * w₂.im) ^ 2 := by ring
      _ = c * c - 0 ^ 2 := by rw [h1, h2, horth]
      _ = c ^ 2 := by ring
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hdet_sq with hdet | hdet
  · right
    have hsum : (w₂.re - w₁.im) ^ 2 + (w₂.im + w₁.re) ^ 2 = 0 := by
      calc
        (w₂.re - w₁.im) ^ 2 + (w₂.im + w₁.re) ^ 2
          = (w₂.re * w₂.re + w₂.im * w₂.im) + (w₁.re * w₁.re + w₁.im * w₁.im) -
              2 * (w₂.re * w₁.im - w₂.im * w₁.re) := by ring
        _ = c + c - 2 * c := by rw [h1, h2, hdet]
        _ = 0 := by ring
    have hre : w₂.re - w₁.im = 0 := by nlinarith [sq_nonneg (w₂.im + w₁.re)]
    have him : w₂.im + w₁.re = 0 := by nlinarith [sq_nonneg (w₂.re - w₁.im)]
    apply Complex.ext <;> simp <;> linarith
  · left
    have hsum : (w₂.re + w₁.im) ^ 2 + (w₂.im - w₁.re) ^ 2 = 0 := by
      calc
        (w₂.re + w₁.im) ^ 2 + (w₂.im - w₁.re) ^ 2
          = (w₂.re * w₂.re + w₂.im * w₂.im) + (w₁.re * w₁.re + w₁.im * w₁.im) +
              2 * (w₂.re * w₁.im - w₂.im * w₁.re) := by ring
        _ = c + c + 2 * (-c) := by rw [h1, h2, hdet]
        _ = 0 := by ring
    have hre : w₂.re + w₁.im = 0 := by nlinarith [sq_nonneg (w₂.im - w₁.re)]
    have him : w₂.im - w₁.re = 0 := by nlinarith [sq_nonneg (w₂.re + w₁.im)]
    apply Complex.ext <;> simp <;> linarith

private lemma diag_offDiag_dichotomy
    (seq : QuantumEffect H → QuantumEffect H → QuantumEffect H) [IsSequentialProduct seq]
    (hdim : Module.finrank ℂ H = 2) (e : OrthonormalBasis (Fin 2) ℂ H)
    {d₀ d₁ : ℝ} (hd₀ : 0 < d₀) (hd₀₁ : d₀ ≤ 1) (hd₁ : 0 < d₁) (hd₁₁ : d₁ ≤ 1) :
    let D := diagEffect e hd₀.le hd₀₁ hd₁.le hd₁₁
    let S_re := rankOneOp e 0 1 + rankOneOp e 1 0
    let S_im := Complex.I • rankOneOp e 0 1 - Complex.I • rankOneOp e 1 0
    let w_re := ⟪e 0, seqSelfAdjointExtend seq D S_re (e 1)⟫_ℂ
    let w_im := ⟪e 0, seqSelfAdjointExtend seq D S_im (e 1)⟫_ℂ
    (w_im = Complex.I * w_re ∨ w_im = -Complex.I * w_re) ∧ ‖w_re‖ ^ 2 = d₀ * d₁ := by
  intro D S_re S_im w_re w_im
  let L := seqSelfAdjointExtend seq D
  set E₁ : H →L[ℂ] H := rankOneOp e 0 0
  set E₂ : H →L[ℂ] H := rankOneOp e 1 1
  obtain ⟨hre00, him00, hre11, him11⟩ :=
    seqSelfAdjointExtend_diag_offDiag_diagZero seq hdim e hd₀.le hd₀₁ hd₁.le hd₁₁
  have hSre_sa : IsSelfAdjoint (L S_re) :=
    isSelfAdjoint_seqSelfAdjointExtend seq D (isSelfAdjoint_symm_offDiag e)
  have hSim_sa : IsSelfAdjoint (L S_im) :=
    isSelfAdjoint_seqSelfAdjointExtend seq D (isSelfAdjoint_skew_offDiag e)
  have h_upper : ∀ u v : ℝ,
      ‖(u : ℂ) * w_re + (v : ℂ) * w_im‖ ^ 2 ≤ d₀ * d₁ * (u ^ 2 + v ^ 2) := by
    intro u v
    let w : ℂ := (u : ℂ) + (v : ℂ) * Complex.I
    have hw_sq : ‖w‖ ^ 2 ≤ 1 * (u ^ 2 + v ^ 2) := by
      rw [one_mul, ← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]
    have hnn := hermitianComb_nonneg e zero_le_one (by positivity) hw_sq
    rw [hermitianComb_eq_real_imag e 1 (u ^ 2 + v ^ 2) u v] at hnn
    have hL_nn := seqSelfAdjointExtend_nonneg seq D hnn
    rw [seqSelfAdjointExtend_diag_linear seq hdim e hd₀.le hd₀₁ hd₁.le hd₁₁
      1 (u ^ 2 + v ^ 2) u v, one_mul] at hL_nn
    have hns := norm_sq_le_mul_of_nonneg e hL_nn
    have h00 : RCLike.re ⟪e 0, (d₀ • E₁ + ((u ^ 2 + v ^ 2) * d₁) • E₂ +
        u • L S_re + v • L S_im) (e 0)⟫_ℂ = d₀ := by
      simp only [E₁, E₂, add_apply, smul_apply, real_smul_eq_ofReal_smul, inner_add_right,
        inner_smul_right, inner_rankOneOp_basis, map_add, RCLike.re_eq_complex_re,
        Complex.re_ofReal_mul, Complex.ofReal_re, Fin.isValue, zero_ne_one, one_ne_zero, and_self,
        ↓reduceIte, mul_one, mul_zero, add_zero]
      rw [RCLike.re_eq_complex_re] at hre00 him00
      change d₀ + u * (⟪e 0, L S_re (e 0)⟫_ℂ).re + v * (⟪e 0, L S_im (e 0)⟫_ℂ).re = d₀
      rw [hre00, him00]
      ring
    have h11 : RCLike.re ⟪e 1, (d₀ • E₁ + ((u ^ 2 + v ^ 2) * d₁) • E₂ +
        u • L S_re + v • L S_im) (e 1)⟫_ℂ = (u ^ 2 + v ^ 2) * d₁ := by
      simp only [E₁, E₂, add_apply, smul_apply, real_smul_eq_ofReal_smul, inner_add_right,
        inner_smul_right, inner_rankOneOp_basis, map_add, RCLike.re_eq_complex_re,
        Complex.re_ofReal_mul, Complex.ofReal_re, Fin.isValue, zero_ne_one, one_ne_zero, and_self,
        ↓reduceIte, mul_one, mul_zero, zero_add]
      rw [RCLike.re_eq_complex_re] at hre11 him11
      change (u ^ 2 + v ^ 2) * d₁ + u * (⟪e 1, L S_re (e 1)⟫_ℂ).re +
        v * (⟪e 1, L S_im (e 1)⟫_ℂ).re = (u ^ 2 + v ^ 2) * d₁
      rw [hre11, him11]
      ring
    have h01 : ⟪e 0, (d₀ • E₁ + ((u ^ 2 + v ^ 2) * d₁) • E₂ +
        u • L S_re + v • L S_im) (e 1)⟫_ℂ = (u : ℂ) * w_re + (v : ℂ) * w_im := by
      simp [E₁, E₂, w_re, w_im, L]
    rw [h00, h11, h01] at hns
    linarith
  have h_reflect : ∀ B C : QuantumEffect H, seq D B ≤ seq D C → B ≤ C := by
    intro B C hBC
    let D' := diagEffect e hd₁.le hd₁₁ hd₀.le hd₀₁
    let P₀ := projZeroEffect e
    let P₁ := projOneEffect e
    let A'₀ := P₀.scale d₁ hd₁.le hd₁₁
    let A'₁ := P₁.scale d₀ hd₀.le hd₀₁
    have hadd := (diagEffect_eq_add_scales e hd₁.le hd₁₁ hd₀.le hd₀₁).symm
    have hsum'_le : ((A'₀ : QuantumEffect H) : H →L[ℂ] H) + (A'₁ : H →L[ℂ] H) ≤ 1 := by
      rw [hadd]
      exact D'.le_one
    have hD'_eq : D' = A'₀.add A'₁ hsum'_le := QuantumEffect.ext hadd.symm
    obtain ⟨hcomm_P0, hcomm_P1⟩ := comm_proj_diag seq hdim e hd₀.le hd₀₁ hd₁.le hd₁₁
    have hcomm_scale : ∀ (P : QuantumEffect H) (c : ℝ) (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1),
        seq P D = seq D P → seq (P.scale c hc₀ hc₁) D = seq D (P.scale c hc₀ hc₁) := by
      intro P c hc₀ hc₁ hPD
      rw [(scale_seq_eq_seq_scale seq c hc₀ hc₁ P D).1,
        (scale_seq_eq_seq_scale seq c hc₀ hc₁ P D).2, hPD,
        ← (scale_seq_eq_seq_scale seq c hc₀ hc₁ D P).2]
    have hcomm_D'D : seq D' D = seq D D' := by
      rw [hD'_eq]
      exact (IsSequentialProduct.comm_add_of_comm (seq := seq) A'₀ A'₁ D
        (hcomm_scale P₀ d₁ hd₁.le hd₁₁ hcomm_P0).symm
        (hcomm_scale P₁ d₀ hd₀.le hd₀₁ hcomm_P1).symm hsum'_le).symm
    have hprod0 : 0 ≤ d₀ * d₁ := (mul_pos hd₀ hd₁).le
    have hprod1 : d₀ * d₁ ≤ 1 :=
      (mul_le_mul hd₀₁ hd₁₁ hd₁.le zero_le_one).trans_eq (one_mul 1)
    have hD'D_eq : seq D' D = (1 : QuantumEffect H).scale (d₀ * d₁) hprod0 hprod1 := by
      obtain ⟨h00', h11', h01'⟩ := seq_diag_entries seq hdim e hd₁.le hd₁₁ hd₀.le hd₀₁ D
      apply QuantumEffect.ext
      refine eq_of_basis_two_inner e ?_ ?_ ?_ ?_
      · rw [h00']; simp [D, mul_comm]
      · rw [h01']; simp [D]
      · rw [selfAdjoint_inner_swap (seq D' D).isSelfAdjoint (e 0) (e 1), h01']; simp [D]
      · rw [h11']; simp [D]
    have hmono := seq_monotone_right seq (A := D') hBC
    rw [IsSequentialProduct.seq_assoc_of_comm (seq := seq) D' D B hcomm_D'D,
      IsSequentialProduct.seq_assoc_of_comm (seq := seq) D' D C hcomm_D'D,
      hD'D_eq, scale_one_seq_eq seq (d₀ * d₁) hprod0 hprod1 B,
      scale_one_seq_eq seq (d₀ * d₁) hprod0 hprod1 C] at hmono
    rw [QuantumEffect.le_def, ← sub_nonneg]
    have hpos_prod : 0 < d₀ * d₁ := mul_pos hd₀ hd₁
    have hsub_nn : 0 ≤ (C.scale (d₀ * d₁) hprod0 hprod1 : H →L[ℂ] H) -
        (B.scale (d₀ * d₁) hprod0 hprod1 : H →L[ℂ] H) :=
      sub_nonneg.mpr (QuantumEffect.le_def.mp hmono)
    have hinv_nn : 0 ≤ (((d₀ * d₁)⁻¹ : ℝ) : ℂ) •
        ((C.scale (d₀ * d₁) hprod0 hprod1 : H →L[ℂ] H) -
          (B.scale (d₀ * d₁) hprod0 hprod1 : H →L[ℂ] H)) :=
      smul_nonneg (Complex.real_le_real.mpr (inv_nonneg.mpr hpos_prod.le)) hsub_nn
    have hinv_eq : (((d₀ * d₁)⁻¹ : ℝ) : ℂ) •
        ((C.scale (d₀ * d₁) hprod0 hprod1 : H →L[ℂ] H) -
          (B.scale (d₀ * d₁) hprod0 hprod1 : H →L[ℂ] H)) =
        (C : H →L[ℂ] H) - (B : H →L[ℂ] H) := by
      ext x
      simp only [QuantumEffect.coe_scale, smul_sub, real_smul_eq_ofReal_smul, smul_smul,
        sub_apply, ← Complex.ofReal_mul, inv_mul_cancel₀ hpos_prod.ne',
        Complex.ofReal_one, one_smul]
    rwa [hinv_eq] at hinv_nn
  have h_lower : ∀ u v : ℝ, u ^ 2 + v ^ 2 = 1 →
      d₀ * d₁ ≤ ‖(u : ℂ) * w_re + (v : ℂ) * w_im‖ ^ 2 := by
    intro u v huv
    let z : ℂ := (u : ℂ) + (v : ℂ) * Complex.I
    have hz_sq : ‖z‖ ^ 2 = 1 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I, huv]
    let Bz_op : H →L[ℂ] H := ((1 / 2 : ℝ) : ℂ) • E₁ + ((1 / 2 : ℝ) * z) • rankOneOp e 0 1 +
      star ((1 / 2 : ℝ) * z) • rankOneOp e 1 0 + ((1 / 2 : ℝ) : ℂ) • E₂
    have hBz_nn : 0 ≤ Bz_op := by
      refine hermitianComb_nonneg e (by norm_num) (by norm_num) ?_
      rw [norm_mul, Complex.norm_of_nonneg (by norm_num), mul_pow, hz_sq]
      norm_num
    have hBz_le : Bz_op ≤ 1 := by
      rw [← sub_nonneg]
      have hsub : (1 : H →L[ℂ] H) - Bz_op =
          ((1 / 2 : ℝ) : ℂ) • E₁ + (-(1 / 2 : ℝ) * z) • rankOneOp e 0 1 +
            star (-(1 / 2 : ℝ) * z) • rankOneOp e 1 0 + ((1 / 2 : ℝ) : ℂ) • E₂ := by
        refine eq_of_basis_two_inner e ?_ ?_ ?_ ?_ <;>
          simp [Bz_op, E₁, E₂, orthonormal_iff_ite.mp e.orthonormal] <;>
          norm_num
      rw [hsub]
      refine hermitianComb_nonneg e (by norm_num) (by norm_num) ?_
      rw [norm_mul, norm_neg, Complex.norm_of_nonneg (by norm_num), mul_pow, hz_sq]
      norm_num
    let Bz : QuantumEffect H := ⟨Bz_op, hBz_nn, hBz_le⟩
    have hstep : ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 4 →
        d₀ * d₁ * (1 - 2 * ε) < ‖(u : ℂ) * w_re + (v : ℂ) * w_im‖ ^ 2 := by
      intro ε hε₀ hε₁
      let Cε := (projZeroEffect e).scale ε hε₀.le (hε₁.trans (by norm_num))
      have hnotCB : ¬ (Cε ≤ Bz) := by
        intro hCB
        have hns := norm_sq_le_mul_of_nonneg e (sub_nonneg.mpr (QuantumEffect.le_def.mp hCB))
        have h00 : RCLike.re ⟪e 0, ((Bz : H →L[ℂ] H) - (Cε : H →L[ℂ] H)) (e 0)⟫_ℂ = 1 / 2 - ε := by
          simp [Bz, Bz_op, Cε, coe_projZeroEffect, E₁, E₂]
        have h11 : RCLike.re ⟪e 1, ((Bz : H →L[ℂ] H) - (Cε : H →L[ℂ] H)) (e 1)⟫_ℂ = 1 / 2 := by
          simp [Bz, Bz_op, Cε, coe_projZeroEffect, E₁, E₂]
        have h01 : ⟪e 0, ((Bz : H →L[ℂ] H) - (Cε : H →L[ℂ] H)) (e 1)⟫_ℂ = (1 / 2 : ℝ) * z := by
          simp [Bz, Bz_op, Cε, coe_projZeroEffect, E₁, E₂]
        rw [h00, h11, h01, norm_mul, Complex.norm_of_nonneg (by norm_num), mul_pow, hz_sq] at hns
        linarith
      have hnot_pos : ¬ (0 ≤ (seq D Bz : H →L[ℂ] H) - (seq D Cε : H →L[ℂ] H)) := by
        rw [sub_nonneg, ← QuantumEffect.le_def]
        exact fun h => hnotCB (h_reflect Cε Bz h)
      obtain ⟨hB00, hB11, hB01⟩ := seq_diag_entries seq hdim e hd₀.le hd₀₁ hd₁.le hd₁₁ Bz
      obtain ⟨hC00, hC11, hC01⟩ := seq_diag_entries seq hdim e hd₀.le hd₀₁ hd₁.le hd₁₁ Cε
      set off : ℂ := ((1 / 2 : ℝ) : ℂ) * ((u : ℂ) * w_re + (v : ℂ) * w_im)
      have hM_eq : (seq D Bz : H →L[ℂ] H) - (seq D Cε : H →L[ℂ] H) =
          ((d₀ * (1 / 2 - ε) : ℝ) : ℂ) • E₁ + off • rankOneOp e 0 1 +
            star off • rankOneOp e 1 0 + ((d₁ / 2 : ℝ) : ℂ) • E₂ := by
        refine eq_of_basis_two_inner e ?_ ?_ ?_ ?_
        · simp only [D, sub_apply, add_apply, smul_apply, inner_sub_right, inner_add_right,
            inner_smul_right, inner_rankOneOp_basis, hB00, hC00]
          simp [Bz, Bz_op, Cε, coe_projZeroEffect, E₁, E₂]; ring
        · simp only [D, sub_apply, add_apply, smul_apply, inner_sub_right, inner_add_right,
            inner_smul_right, inner_rankOneOp_basis, hB01, hC01]
          simp [Bz, Bz_op, Cε, coe_projZeroEffect, E₁, E₂, z, off]; ring
        · simp only [D, sub_apply, add_apply, smul_apply, inner_sub_right, inner_add_right,
            inner_smul_right, inner_rankOneOp_basis]
          rw [selfAdjoint_inner_swap (seq D Bz).isSelfAdjoint (e 0) (e 1),
            selfAdjoint_inner_swap (seq D Cε).isSelfAdjoint (e 0) (e 1), hB01, hC01]
          simp [Bz, Bz_op, Cε, coe_projZeroEffect, E₁, E₂, z, off, w_re, w_im]; ring
        · simp only [D, sub_apply, add_apply, smul_apply, inner_sub_right, inner_add_right,
            inner_smul_right, inner_rankOneOp_basis, hB11, hC11]
          simp [Bz, Bz_op, Cε, coe_projZeroEffect, E₁, E₂]; ring
      rw [hM_eq] at hnot_pos
      have hp_nn : 0 ≤ d₀ * (1 / 2 - ε) := mul_nonneg hd₀.le (by linarith)
      have hq_nn : 0 ≤ d₁ / 2 := by positivity
      have hlt : d₀ * (1 / 2 - ε) * (d₁ / 2) < ‖off‖ ^ 2 := by
        by_contra! hle
        exact hnot_pos (hermitianComb_nonneg e hp_nn hq_nn hle)
      have hoff_norm : ‖off‖ ^ 2 = (1 / 4 : ℝ) * ‖(u : ℂ) * w_re + (v : ℂ) * w_im‖ ^ 2 := by
        dsimp only [off]
        rw [norm_mul, Complex.norm_of_nonneg (by norm_num), mul_pow]
        norm_num
      rw [hoff_norm] at hlt
      linarith
    by_contra! hlt
    set δ : ℝ := d₀ * d₁ - ‖(u : ℂ) * w_re + (v : ℂ) * w_im‖ ^ 2
    have hδ : 0 < δ := sub_pos.mpr hlt
    have hprod_pos : 0 < 4 * (d₀ * d₁) := by positivity
    let ε : ℝ := min (1 / 4) (δ / (4 * (d₀ * d₁)))
    have hε₀ : 0 < ε := lt_min (by norm_num) (div_pos hδ hprod_pos)
    have hε₁ : ε ≤ 1 / 4 := min_le_left _ _
    have hε₂ : ε ≤ δ / (4 * (d₀ * d₁)) := min_le_right _ _
    have hbound := hstep ε hε₀ hε₁
    have h2ε : 2 * ε * (d₀ * d₁) ≤ δ / 2 := by
      calc
        2 * ε * (d₀ * d₁) ≤ 2 * (δ / (4 * (d₀ * d₁))) * (d₀ * d₁) := by gcongr
        _ = δ / 2 := by field_simp [(mul_pos hd₀ hd₁).ne']; ring
    have hcalc : d₀ * d₁ * (1 - 2 * ε) = d₀ * d₁ - 2 * ε * (d₀ * d₁) := by ring
    linarith
  have hwre_sq : ‖w_re‖ ^ 2 = d₀ * d₁ := by
    have h1 := h_upper 1 0
    have h2 := h_lower 1 0 (by norm_num)
    simp only [Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, add_zero, one_pow,
      zero_pow (by norm_num : 2 ≠ 0), mul_one] at h1 h2
    linarith
  have hwim_sq : ‖w_im‖ ^ 2 = d₀ * d₁ := by
    have h1 := h_upper 0 1
    have h2 := h_lower 0 1 (by norm_num)
    simp only [Complex.ofReal_zero, zero_mul, Complex.ofReal_one, one_mul, zero_add,
      zero_pow (by norm_num : 2 ≠ 0), one_pow, mul_one] at h1 h2
    linarith
  have hplus : Complex.normSq (w_re + w_im) ≤ 2 * (d₀ * d₁) := by
    rw [Complex.normSq_eq_norm_sq]
    convert h_upper 1 1 using 1
    · simp
    · ring
  have hminus : Complex.normSq (w_re - w_im) ≤ 2 * (d₀ * d₁) := by
    rw [Complex.normSq_eq_norm_sq]
    convert h_upper 1 (-1) using 1
    · simp [sub_eq_add_neg]
    · ring
  rw [← Complex.normSq_eq_norm_sq] at hwre_sq hwim_sq
  exact ⟨complex_eq_pm_I_mul_of_normSq_eq hwre_sq hwim_sq hplus hminus,
    by rw [← Complex.normSq_eq_norm_sq]; exact hwre_sq⟩

omit [CompleteSpace H] in
private lemma exists_phase_of_norm_sq_eq {α : ℂ} {r : ℝ} (h : ‖α‖ ^ 2 = r ^ 2) :
    ∃ θ : ℝ, α = (r : ℂ) * Complex.exp (Complex.I * θ) := by
  rcases lt_trichotomy r 0 with hr_neg | rfl | hr_pos
  · refine ⟨Complex.arg (-α), ?_⟩
    have hnorm : ‖-α‖ = -r := by
      rw [norm_neg, ← Real.sqrt_sq (norm_nonneg α), h, Real.sqrt_sq_eq_abs, abs_of_neg hr_neg]
    have hpolar := Complex.norm_mul_exp_arg_mul_I (-α)
    rw [hnorm, Complex.ofReal_neg, mul_comm (Complex.arg (-α) : ℂ) Complex.I] at hpolar
    calc
      α = -(-α) := (neg_neg α).symm
      _ = -(-↑r * Complex.exp (Complex.I * ↑(-α).arg)) := by rw [hpolar]
      _ = (r : ℂ) * Complex.exp (Complex.I * ↑(-α).arg) := by ring
  · refine ⟨0, ?_⟩
    have h0 : ‖α‖ = 0 := by nlinarith [norm_nonneg α]
    simp [norm_eq_zero.mp h0]
  · refine ⟨Complex.arg α, ?_⟩
    have hnorm : ‖α‖ = r := by
      rw [← Real.sqrt_sq (norm_nonneg α), h, Real.sqrt_sq hr_pos.le]
    have hpolar := Complex.norm_mul_exp_arg_mul_I α
    rw [hnorm, mul_comm (Complex.arg α : ℂ) Complex.I] at hpolar
    exact hpolar.symm

/-- **Theorem 3.2**: On a two-dimensional complex Hilbert space `H`, if a quantum effect `A`
acts diagonally in an orthonormal basis `{e 0, e 1}` with eigenvalues `a ^ 2` and `b ^ 2`, then
there exists a phase `θ : ℝ` such that for every quantum effect `B`, `seq A B` scales the
diagonal matrix entries of `B` by `a ^ 2` and `b ^ 2` and multiplies the off-diagonal entries
by `a * b * exp (I * θ)` and `a * b * exp (-I * θ)`. -/
theorem exists_phase_seq_of_finrank_two
    (seq : QuantumEffect H → QuantumEffect H → QuantumEffect H) [IsSequentialProduct seq]
    (hdim : Module.finrank ℂ H = 2) (e : OrthonormalBasis (Fin 2) ℂ H)
    (A : QuantumEffect H) (a b : ℝ)
    (hA₀ : (A : H →L[ℂ] H) (e 0) = ((a ^ 2 : ℝ) : ℂ) • e 0)
    (hA₁ : (A : H →L[ℂ] H) (e 1) = ((b ^ 2 : ℝ) : ℂ) • e 1) :
    ∃ θ : ℝ, ∀ B : QuantumEffect H,
      ⟪e 0, (seq A B : H →L[ℂ] H) (e 0)⟫_ℂ =
        ((a ^ 2 : ℝ) : ℂ) * ⟪e 0, (B : H →L[ℂ] H) (e 0)⟫_ℂ ∧
      ⟪e 0, (seq A B : H →L[ℂ] H) (e 1)⟫_ℂ =
        ((a * b : ℝ) : ℂ) * Complex.exp (Complex.I * θ) * ⟪e 0, (B : H →L[ℂ] H) (e 1)⟫_ℂ ∧
      ⟪e 1, (seq A B : H →L[ℂ] H) (e 0)⟫_ℂ =
        ((a * b : ℝ) : ℂ) * Complex.exp (-Complex.I * θ) *
          star ⟪e 0, (B : H →L[ℂ] H) (e 1)⟫_ℂ ∧
      ⟪e 1, (seq A B : H →L[ℂ] H) (e 1)⟫_ℂ =
        ((b ^ 2 : ℝ) : ℂ) * ⟪e 1, (B : H →L[ℂ] H) (e 1)⟫_ℂ := by
  obtain ⟨ha₀, ha₁, hb₀, hb₁⟩ := diag_bounds_of_effect e A hA₀ hA₁
  have hA_eq : A = diagEffect e ha₀ ha₁ hb₀ hb₁ := by
    apply QuantumEffect.ext
    refine eq_of_basis_two_inner e ?_ ?_ ?_ ?_ <;>
    · simp [hA₀, hA₁, orthonormal_iff_ite.mp e.orthonormal]
  have h_off_implies : ∀ α : ℂ, ‖α‖ ^ 2 = (a * b) ^ 2 →
      (∀ B : QuantumEffect H,
        ⟪e 0, (seq A B : H →L[ℂ] H) (e 1)⟫_ℂ = α * ⟪e 0, (B : H →L[ℂ] H) (e 1)⟫_ℂ) →
      ∃ θ : ℝ, ∀ B : QuantumEffect H,
        ⟪e 0, (seq A B : H →L[ℂ] H) (e 0)⟫_ℂ =
          ((a ^ 2 : ℝ) : ℂ) * ⟪e 0, (B : H →L[ℂ] H) (e 0)⟫_ℂ ∧
        ⟪e 0, (seq A B : H →L[ℂ] H) (e 1)⟫_ℂ =
          ((a * b : ℝ) : ℂ) * Complex.exp (Complex.I * θ) * ⟪e 0, (B : H →L[ℂ] H) (e 1)⟫_ℂ ∧
        ⟪e 1, (seq A B : H →L[ℂ] H) (e 0)⟫_ℂ =
          ((a * b : ℝ) : ℂ) * Complex.exp (-Complex.I * θ) *
            star ⟪e 0, (B : H →L[ℂ] H) (e 1)⟫_ℂ ∧
        ⟪e 1, (seq A B : H →L[ℂ] H) (e 1)⟫_ℂ =
          ((b ^ 2 : ℝ) : ℂ) * ⟪e 1, (B : H →L[ℂ] H) (e 1)⟫_ℂ := by
    intro α hnorm hα
    obtain ⟨θ, rfl⟩ := exists_phase_of_norm_sq_eq hnorm
    refine ⟨θ, fun B => ?_⟩
    obtain ⟨h00, h11, -⟩ := seq_diag_entries seq hdim e ha₀ ha₁ hb₀ hb₁ B
    rw [← hA_eq] at h00 h11
    refine ⟨h00, hα B, ?_, h11⟩
    rw [selfAdjoint_inner_swap (seq A B).isSelfAdjoint (e 0) (e 1), hα B]
    simp only [star_mul, Complex.star_def, Complex.conj_ofReal, ← Complex.exp_conj, map_mul,
      Complex.conj_I, neg_mul]
    ring
  by_cases ha : a = 0
  · refine h_off_implies 0 (by simp [ha]) fun B => ?_
    have hA_scale : A = (projOneEffect e).scale (b ^ 2) hb₀ hb₁ := by
      apply QuantumEffect.ext
      simp [hA_eq, coe_projOneEffect, diagOp, ha, real_smul_eq_ofReal_smul]
    rw [hA_scale, coe_scale_projection_seq_eq_of_finrank_two seq hdim (projOneEffect e)
      (isProjectionEffect_projOneEffect e) (b ^ 2) hb₀ hb₁ B]
    simp [coe_projOneEffect, ContinuousLinearMap.mul_def, real_smul_eq_ofReal_smul]
  by_cases hb : b = 0
  · refine h_off_implies 0 (by simp [hb]) fun B => ?_
    have hA_scale : A = (projZeroEffect e).scale (a ^ 2) ha₀ ha₁ := by
      apply QuantumEffect.ext
      simp [hA_eq, coe_projZeroEffect, diagOp, hb, real_smul_eq_ofReal_smul]
    rw [hA_scale, coe_scale_projection_seq_eq_of_finrank_two seq hdim (projZeroEffect e)
      (isProjectionEffect_projZeroEffect e) (a ^ 2) ha₀ ha₁ B]
    simp [coe_projZeroEffect, ContinuousLinearMap.mul_def, real_smul_eq_ofReal_smul]
  have ha_pos : 0 < |a| := abs_pos.mpr ha
  have hb_pos : 0 < |b| := abs_pos.mpr hb
  have ha_le1 : |a| ≤ 1 := by nlinarith [sq_abs a]
  have hb_le1 : |b| ≤ 1 := by nlinarith [sq_abs b]
  let S := diagEffect e ha_pos.le ha_le1 hb_pos.le hb_le1
  have hSS_eq : seq S S = A := by
    obtain ⟨h00, h11, h01⟩ := seq_diag_entries seq hdim e ha_pos.le ha_le1 hb_pos.le hb_le1 S
    apply QuantumEffect.ext
    refine eq_of_basis_two_inner e ?_ ?_ ?_ ?_
    · rw [h00, hA₀]
      simp only [S, coe_diagEffect, diagOp_apply_zero, inner_smul_right,
        orthonormal_iff_ite.mp e.orthonormal, ↓reduceIte, mul_one]
      rw [← Complex.ofReal_mul, ← sq, sq_abs]
    · rw [h01, hA₁]; simp [S]
    · rw [selfAdjoint_inner_swap (seq S S).isSelfAdjoint (e 0) (e 1), h01, hA₀]; simp [S]
    · rw [h11, hA₁]
      simp only [S, coe_diagEffect, diagOp_apply_one, inner_smul_right,
        orthonormal_iff_ite.mp e.orthonormal, ↓reduceIte, mul_one]
      rw [← Complex.ofReal_mul, ← sq, sq_abs]
  obtain ⟨hdich, hw_norm⟩ :=
    diag_offDiag_dichotomy seq hdim e ha_pos ha_le1 hb_pos hb_le1
  set S_re : H →L[ℂ] H := rankOneOp e 0 1 + rankOneOp e 1 0
  set S_im : H →L[ℂ] H := Complex.I • rankOneOp e 0 1 - Complex.I • rankOneOp e 1 0
  set w_re : ℂ := ⟪e 0, seqSelfAdjointExtend seq S S_re (e 1)⟫_ℂ
  set w_im : ℂ := ⟪e 0, seqSelfAdjointExtend seq S S_im (e 1)⟫_ℂ
  rcases hdich with hw_eq | hw_eq
  · refine h_off_implies (w_re ^ 2) ?_ fun B => ?_
    · rw [norm_pow, ← pow_mul, mul_comm 2 2, pow_mul, hw_norm, mul_pow, sq_abs, sq_abs]
      ring
    · have hS_off : ∀ M : QuantumEffect H,
          ⟪e 0, (seq S M : H →L[ℂ] H) (e 1)⟫_ℂ = w_re * ⟪e 0, (M : H →L[ℂ] H) (e 1)⟫_ℂ := by
        intro M
        obtain ⟨-, -, h01⟩ := seq_diag_entries seq hdim e ha_pos.le ha_le1 hb_pos.le hb_le1 M
        change ⟪e 0, (seq S M : H →L[ℂ] H) (e 1)⟫_ℂ =
          ((⟪e 0, (M : H →L[ℂ] H) (e 1)⟫_ℂ).re : ℂ) * w_re +
            ((⟪e 0, (M : H →L[ℂ] H) (e 1)⟫_ℂ).im : ℂ) * w_im at h01
        rw [h01, hw_eq]
        conv_rhs => rw [← Complex.re_add_im ⟪e 0, (M : H →L[ℂ] H) (e 1)⟫_ℂ]
        ring
      rw [← hSS_eq, ← IsSequentialProduct.seq_assoc_of_comm (seq := seq) S S B rfl,
        hS_off (seq S B), hS_off B]
      ring
  · refine h_off_implies (w_re * star w_re) ?_ fun B => ?_
    · rw [norm_mul, norm_star, ← sq, hw_norm, mul_pow, sq_abs, sq_abs]
      ring
    · have hS_off : ∀ M : QuantumEffect H,
          ⟪e 0, (seq S M : H →L[ℂ] H) (e 1)⟫_ℂ =
            w_re * star ⟪e 0, (M : H →L[ℂ] H) (e 1)⟫_ℂ := by
        intro M
        obtain ⟨-, -, h01⟩ := seq_diag_entries seq hdim e ha_pos.le ha_le1 hb_pos.le hb_le1 M
        change ⟪e 0, (seq S M : H →L[ℂ] H) (e 1)⟫_ℂ =
          ((⟪e 0, (M : H →L[ℂ] H) (e 1)⟫_ℂ).re : ℂ) * w_re +
            ((⟪e 0, (M : H →L[ℂ] H) (e 1)⟫_ℂ).im : ℂ) * w_im at h01
        rw [h01, hw_eq]
        have hconj : star ⟪e 0, (M : H →L[ℂ] H) (e 1)⟫_ℂ =
            ((⟪e 0, (M : H →L[ℂ] H) (e 1)⟫_ℂ).re : ℂ) -
              ((⟪e 0, (M : H →L[ℂ] H) (e 1)⟫_ℂ).im : ℂ) * Complex.I := by
          apply Complex.ext <;>
            simp only [Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.sub_re,
              Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im,
              Complex.I_re, Complex.I_im] <;>
            ring
        rw [hconj]
        ring
      rw [← hSS_eq, ← IsSequentialProduct.seq_assoc_of_comm (seq := seq) S S B rfl,
        hS_off (seq S B), hS_off B, star_mul, star_star]
      ring

/-- **Theorem 3.2 (basis-column form)**: Given `A` and `B` with matrix entries
`((a ^ 2, 0), (0, b ^ 2))` and `((x, y), (star y, z))` in an orthonormal basis `{e 0, e 1}`,
there exists `θ : ℝ` such that `seq A B` acts on `e 0` and `e 1` by the matrix
`((a ^ 2 * x, a * b * exp (I * θ) * y), (a * b * exp (-I * θ) * star y, b ^ 2 * z))`. -/
theorem exists_phase_matrix_seq_of_finrank_two
    (seq : QuantumEffect H → QuantumEffect H → QuantumEffect H) [IsSequentialProduct seq]
    (hdim : Module.finrank ℂ H = 2) (e : OrthonormalBasis (Fin 2) ℂ H)
    (A B : QuantumEffect H) (a b x z : ℝ) (y : ℂ)
    (hA₀ : (A : H →L[ℂ] H) (e 0) = ((a ^ 2 : ℝ) : ℂ) • e 0)
    (hA₁ : (A : H →L[ℂ] H) (e 1) = ((b ^ 2 : ℝ) : ℂ) • e 1)
    (hB₀ : (B : H →L[ℂ] H) (e 0) = (x : ℂ) • e 0 + star y • e 1)
    (hB₁ : (B : H →L[ℂ] H) (e 1) = y • e 0 + (z : ℂ) • e 1) :
    ∃ θ : ℝ,
      (seq A B : H →L[ℂ] H) (e 0) =
        ((a ^ 2 * x : ℝ) : ℂ) • e 0 +
          (((a * b : ℝ) : ℂ) * Complex.exp (-Complex.I * θ) * star y) • e 1 ∧
      (seq A B : H →L[ℂ] H) (e 1) =
        (((a * b : ℝ) : ℂ) * Complex.exp (Complex.I * θ) * y) • e 0 +
          ((b ^ 2 * z : ℝ) : ℂ) • e 1 := by
  obtain ⟨θ, hθ⟩ := exists_phase_seq_of_finrank_two seq hdim e A a b hA₀ hA₁
  obtain ⟨h00, h01, h10, h11⟩ := hθ B
  have hBx : ⟪e 0, (B : H →L[ℂ] H) (e 0)⟫_ℂ = (x : ℂ) := by
    simp [hB₀, orthonormal_iff_ite.mp e.orthonormal]
  have hBy : ⟪e 0, (B : H →L[ℂ] H) (e 1)⟫_ℂ = y := by
    simp [hB₁, orthonormal_iff_ite.mp e.orthonormal]
  have hBz : ⟪e 1, (B : H →L[ℂ] H) (e 1)⟫_ℂ = (z : ℂ) := by
    simp [hB₁, orthonormal_iff_ite.mp e.orthonormal]
  refine ⟨θ, ?_, ?_⟩
  · conv_lhs => rw [basis_two_repr e ((seq A B : H →L[ℂ] H) (e 0))]
    rw [h00, h10, hBx, hBy, ← Complex.ofReal_mul (a ^ 2) x]
  · conv_lhs => rw [basis_two_repr e ((seq A B : H →L[ℂ] H) (e 1))]
    rw [h01, h11, hBy, hBz, ← Complex.ofReal_mul (b ^ 2) z]

end TheoremThreeTwo

end

end Papers.arxiv_0812_0630
