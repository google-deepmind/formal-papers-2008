module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. E. Mironov, "On a Commutative Ring of
   Two Variable Differential Operators with Matrix Coefficients", arXiv:0804.0117 (v1),
   https://arxiv.org/abs/0804.0117. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_0804_0117.ExplicitSetup
public import Papers.arxiv_0804_0117.OperatorEmbedding

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Explicit Example Embedding, Determinant Locus, and Cleared-Symbol Action (§3.2)

This module connects the concrete Section 3.2 Baker–Akhiezer basis `(exPsi₁, exPsi₂)` to the
general embedding machinery (`OperatorEmbedding`) and sets up the cleared-symbol identities used to
verify the explicit differential operators in `arXiv:0804.0117v1` (`main.tex:742–856`):

* `exPQ_pairwise_distinct`: pairwise projective distinctness of `exP₁, exP₂, exQ₁, exQ₂`;
* `isUnit_expDiff`, `invExpDiff`, `germEval_exDet_ne_zero_iff`, and `exBaEigenOpAlgHom`: sharp
  non-degeneracy locus `Complex.exp p₀.1 ≠ Complex.exp p₀.2` for the concrete basis;
* `mkOrder2DiffOp`, `iterPartial_expGerm`, `clearedSymbol`, `clearedActionPoly`,
  `cleared_row1_eq`, `cleared_row2_eq`: second-order operator constructor and cleared polynomial
  action criterion on `exPsi₁ p₀, exPsi₂ p₀` valid at all `p₀ : ℂ × ℂ`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_0804_0117

noncomputable section

/-! ### Pairwise Distinctness, Determinant Criterion, and Embedding -/

private lemma sqrt2_ne_one_complex : (Real.sqrt 2 : ℂ) ≠ 1 := by
  intro h
  have h2 := congrArg (· ^ 2) h
  have hsq : ((Real.sqrt 2 : ℂ) ^ 2) = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num)
  rw [hsq, one_pow] at h2
  norm_num at h2

private lemma two_sqrt2_ne_zero : (2 : ℂ) * (Real.sqrt 2 : ℂ) ≠ 0 :=
  mul_ne_zero (by norm_num) (by exact_mod_cast (Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)))

private lemma neg_two_sub_two_sqrt2_ne_zero : -2 - 2 * (Real.sqrt 2 : ℂ) ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  simp at hre
  linarith

private lemma neg_two_add_two_sqrt2_ne_zero : -2 + 2 * (Real.sqrt 2 : ℂ) ≠ 0 := by
  intro h
  have h1 : (Real.sqrt 2 : ℂ) = 1 := by linear_combination h / 2
  exact sqrt2_ne_one_complex h1

/-- Pairwise projective distinctness of the four intersection points `exP₁, exP₂, exQ₁, exQ₂`
(`main.tex:579–580, 742–750`), expressed via non-vanishing cross-ratios `t 0 * s 1 ≠ t 1 * s 0`. -/
theorem exPQ_pairwise_distinct :
    (exP₁ 0 * exP₂ 1 ≠ exP₁ 1 * exP₂ 0) ∧
    (exP₁ 0 * exQ₁ 1 ≠ exP₁ 1 * exQ₁ 0) ∧
    (exP₁ 0 * exQ₂ 1 ≠ exP₁ 1 * exQ₂ 0) ∧
    (exP₂ 0 * exQ₁ 1 ≠ exP₂ 1 * exQ₁ 0) ∧
    (exP₂ 0 * exQ₂ 1 ≠ exP₂ 1 * exQ₂ 0) ∧
    (exQ₁ 0 * exQ₂ 1 ≠ exQ₁ 1 * exQ₂ 0) := by
  simp only [exP₁_apply_zero, exP₁_apply_one, exP₂_apply_zero, exP₂_apply_one,
    exQ₁_apply_zero, exQ₁_apply_one, exQ₂_apply_zero, exQ₂_apply_one, mul_one, one_mul]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; exact two_sqrt2_ne_zero (by linear_combination -h)
  · intro h; exact (by norm_num : (-2 : ℂ) ≠ 0) (by linear_combination h)
  · intro h; exact neg_two_sub_two_sqrt2_ne_zero (by linear_combination h)
  · intro h; exact neg_two_add_two_sqrt2_ne_zero (by linear_combination h)
  · intro h; exact (by norm_num : (-2 : ℂ) ≠ 0) (by linear_combination h)
  · intro h; exact two_sqrt2_ne_zero (by linear_combination -h)

/-- Non-vanishing germ unit criterion: `expGerm p₀ 1 0 - expGerm p₀ 0 1` is a unit iff
`Complex.exp p₀.1 ≠ Complex.exp p₀.2`. -/
theorem isUnit_expDiff (p₀ : ℂ × ℂ) (hxy : Complex.exp p₀.1 ≠ Complex.exp p₀.2) :
    IsUnit (expGerm p₀ 1 0 - expGerm p₀ 0 1) := by
  rw [isUnit_germ_iff, map_sub, germEval_expGerm, germEval_expGerm]
  simp only [one_mul, zero_mul, add_zero, zero_add]
  exact sub_ne_zero.mpr hxy

/-- Inverse germ `(exp(x) - exp(y))⁻¹` in `AnalyticGerm2 p₀` when `exp p₀.1 ≠ exp p₀.2`. -/
def invExpDiff (p₀ : ℂ × ℂ) (hxy : Complex.exp p₀.1 ≠ Complex.exp p₀.2) : AnalyticGerm2 p₀ :=
  ((isUnit_expDiff p₀ hxy).unit⁻¹ : (AnalyticGerm2 p₀)ˣ)

theorem invExpDiff_def (p₀ : ℂ × ℂ) (hxy : Complex.exp p₀.1 ≠ Complex.exp p₀.2) :
    invExpDiff p₀ hxy = ((isUnit_expDiff p₀ hxy).unit⁻¹ : (AnalyticGerm2 p₀)ˣ) :=
  (rfl)

theorem expDiff_mul_invExpDiff (p₀ : ℂ × ℂ) (hxy : Complex.exp p₀.1 ≠ Complex.exp p₀.2) :
    (expGerm p₀ 1 0 - expGerm p₀ 0 1) * invExpDiff p₀ hxy = 1 :=
  (isUnit_expDiff p₀ hxy).mul_val_inv

theorem invExpDiff_mul_expDiff (p₀ : ℂ × ℂ) (hxy : Complex.exp p₀.1 ≠ Complex.exp p₀.2) :
    invExpDiff p₀ hxy * (expGerm p₀ 1 0 - expGerm p₀ 0 1) = 1 :=
  (isUnit_expDiff p₀ hxy).val_inv_mul

@[simp]
theorem germEval_invExpDiff (p₀ : ℂ × ℂ) (hxy : Complex.exp p₀.1 ≠ Complex.exp p₀.2) :
    germEval p₀ (invExpDiff p₀ hxy) = (Complex.exp p₀.1 - Complex.exp p₀.2)⁻¹ := by
  have h := congrArg (germEval p₀) (expDiff_mul_invExpDiff p₀ hxy)
  simp only [map_mul, map_sub, map_one, germEval_expGerm, one_mul, zero_mul, add_zero,
    zero_add] at h
  exact eq_inv_of_mul_eq_one_right h

/-- Exact non-vanishing criterion for the basis determinant `exDet p₀` at `p₀ : ℂ × ℂ`:
`germEval p₀ (exDet p₀) ≠ 0 ↔ Complex.exp p₀.1 ≠ Complex.exp p₀.2`. -/
theorem germEval_exDet_ne_zero_iff (p₀ : ℂ × ℂ) :
    germEval p₀ (exDet p₀) ≠ 0 ↔ Complex.exp p₀.1 ≠ Complex.exp p₀.2 := by
  rw [exDet_eq, germEval_smul, map_sub, map_add, map_ofNat, germEval_expGerm, germEval_expGerm]
  have hsqrt : -(Real.sqrt 2 : ℂ) ≠ 0 :=
    neg_ne_zero.mpr (by exact_mod_cast (Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)))
  have hexp_fac :
      (Complex.exp (1 * p₀.1 + (-1) * p₀.2) + Complex.exp ((-1) * p₀.1 + 1 * p₀.2) - 2) *
          (Complex.exp p₀.1 * Complex.exp p₀.2) =
        (Complex.exp p₀.1 - Complex.exp p₀.2) ^ 2 := by
    have h1 : Complex.exp (1 * p₀.1 + (-1) * p₀.2) * (Complex.exp p₀.1 * Complex.exp p₀.2) =
        Complex.exp p₀.1 ^ 2 := by
      have hsq : Complex.exp p₀.1 ^ 2 = Complex.exp (p₀.1 + p₀.1) := by rw [sq, Complex.exp_add]
      rw [← Complex.exp_add, ← Complex.exp_add, hsq]
      congr 1; ring
    have h2 : Complex.exp ((-1) * p₀.1 + 1 * p₀.2) * (Complex.exp p₀.1 * Complex.exp p₀.2) =
        Complex.exp p₀.2 ^ 2 := by
      have hsq : Complex.exp p₀.2 ^ 2 = Complex.exp (p₀.2 + p₀.2) := by rw [sq, Complex.exp_add]
      rw [← Complex.exp_add, ← Complex.exp_add, hsq]
      congr 1; ring
    calc (Complex.exp (1 * p₀.1 + (-1) * p₀.2) + Complex.exp ((-1) * p₀.1 + 1 * p₀.2) - 2) *
          (Complex.exp p₀.1 * Complex.exp p₀.2)
        = Complex.exp (1 * p₀.1 + (-1) * p₀.2) * (Complex.exp p₀.1 * Complex.exp p₀.2) +
            Complex.exp ((-1) * p₀.1 + 1 * p₀.2) * (Complex.exp p₀.1 * Complex.exp p₀.2) -
            2 * Complex.exp p₀.1 * Complex.exp p₀.2 := by ring
      _ = (Complex.exp p₀.1 - Complex.exp p₀.2) ^ 2 := by rw [h1, h2]; ring
  rw [not_iff_not, mul_eq_zero]
  constructor
  · rintro (h | h)
    · exact absurd h hsqrt
    · have hp : (Complex.exp (1 * p₀.1 + (-1) * p₀.2) + Complex.exp ((-1) * p₀.1 + 1 * p₀.2) - 2) *
          (Complex.exp p₀.1 * Complex.exp p₀.2) = 0 := by rw [h, zero_mul]
      rw [hexp_fac, sq_eq_zero_iff] at hp
      exact sub_eq_zero.mp hp
  · intro h; right
    have hp : (Complex.exp p₀.1 - Complex.exp p₀.2) ^ 2 = 0 := by rw [h, sub_self]; ring
    rw [← hexp_fac, mul_eq_zero] at hp
    exact hp.resolve_right (mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _))

/-- Explicit `ℂ`-algebra embedding `A_f →ₐ[ℂ] MatrixDiffOp2 p₀` attached to the concrete Section 3.2
basis `(exPsi₁ p₀, exPsi₂ p₀)` whenever `Complex.exp p₀.1 ≠ Complex.exp p₀.2`. -/
def exBaEigenOpAlgHom (p₀ : ℂ × ℂ) (hxy : Complex.exp p₀.1 ≠ Complex.exp p₀.2) :
    MeromorphicGammaRing stdVec1 stdVec2 exF 1 satisfiesGluingId1_exF exF_ne_zero →ₐ[ℂ]
      MatrixDiffOp2 p₀ :=
  baEigenOpAlgHom stdVec1_stdVec2_det one_ne_zero satisfiesGluingId1_exF exF_ne_zero hf_nz_exF
    1 1 (-1) satisfiesSectionEq4_exF₁ satisfiesSectionEq4_exF₂ exP₁ exP₂ exP₁_valid exP₂_valid
    eval_exF_exP₁ eval_exF_exP₂ eval_exF₁_exP₁ eval_exF₁_exP₂
    eval_exF₂_exP₁_ne_zero eval_exF₂_exP₂_ne_zero inter_exF_exF₁ p₀ (exH₁ p₀) (exH₂ p₀)
    (satisfiesGluingId5Num_exH₁ p₀) (satisfiesGluingId5Num_exH₂ p₀)
    (by simpa only [exDet_def] using (germEval_exDet_ne_zero_iff p₀).mpr hxy)

theorem exBaEigenOpAlgHom_mulVec (p₀ : ℂ × ℂ) (hxy : Complex.exp p₀.1 ≠ Complex.exp p₀.2)
    (lam : MeromorphicGammaRing stdVec1 stdVec2 exF 1 satisfiesGluingId1_exF exF_ne_zero) :
    matrixRingOpMulVec (exBaEigenOpAlgHom p₀ hxy lam) ![exPsi₁ p₀, exPsi₂ p₀] =
      fun i ↦ lam • ![exPsi₁ p₀, exPsi₂ p₀] i := by
  rw [exBaEigenOpAlgHom, exPsi₁_def, exPsi₂_def]
  exact baEigenOpAlgHom_mulVec ..

theorem exBaEigenOpAlgHom_unique (p₀ : ℂ × ℂ) (hxy : Complex.exp p₀.1 ≠ Complex.exp p₀.2)
    (lam : MeromorphicGammaRing stdVec1 stdVec2 exF 1 satisfiesGluingId1_exF exF_ne_zero)
    (M' : MatrixDiffOp2 p₀)
    (hM' : matrixRingOpMulVec M' ![exPsi₁ p₀, exPsi₂ p₀] =
      fun i ↦ lam • ![exPsi₁ p₀, exPsi₂ p₀] i) :
    M' = exBaEigenOpAlgHom p₀ hxy lam := by
  rw [exBaEigenOpAlgHom]
  refine baEigenOpAlgHom_unique stdVec1_stdVec2_det one_ne_zero satisfiesGluingId1_exF exF_ne_zero
    hf_nz_exF 1 1 (-1) satisfiesSectionEq4_exF₁ satisfiesSectionEq4_exF₂ exP₁ exP₂ exP₁_valid
    exP₂_valid eval_exF_exP₁ eval_exF_exP₂ eval_exF₁_exP₁ eval_exF₁_exP₂
    eval_exF₂_exP₁_ne_zero eval_exF₂_exP₂_ne_zero inter_exF_exF₁ p₀ (exH₁ p₀) (exH₂ p₀)
    (satisfiesGluingId5Num_exH₁ p₀) (satisfiesGluingId5Num_exH₂ p₀)
    (by simpa only [exDet_def] using (germEval_exDet_ne_zero_iff p₀).mpr hxy) lam M' ?_
  simpa only [← exPsi₁_def, ← exPsi₂_def] using hM'

theorem exBaEigenOpAlgHom_injective (p₀ : ℂ × ℂ) (hxy : Complex.exp p₀.1 ≠ Complex.exp p₀.2) :
    Function.Injective (exBaEigenOpAlgHom p₀ hxy) := by
  dsimp only [exBaEigenOpAlgHom]
  exact baEigenOpAlgHom_injective ..

theorem exBaEigenOpAlgHom_commute (p₀ : ℂ × ℂ) (hxy : Complex.exp p₀.1 ≠ Complex.exp p₀.2)
    (lam₁ lam₂ : MeromorphicGammaRing stdVec1 stdVec2 exF 1 satisfiesGluingId1_exF exF_ne_zero) :
    exBaEigenOpAlgHom p₀ hxy lam₁ * exBaEigenOpAlgHom p₀ hxy lam₂ =
      exBaEigenOpAlgHom p₀ hxy lam₂ * exBaEigenOpAlgHom p₀ hxy lam₁ := by
  rw [← map_mul, ← map_mul, mul_comm]

/-! ### Second-Order Differential Operator Constructor and Cleared Symbol Action -/

/-- Constructor for second-order differential operators
`c₂₀ ∂_x² + c₁₁ ∂_x ∂_y + c₀₂ ∂_y² + c₁₀ ∂_x + c₀₁ ∂_y + c₀₀`. -/
def mkOrder2DiffOp (p₀ : ℂ × ℂ) (c₂₀ c₁₁ c₀₂ c₁₀ c₀₁ c₀₀ : AnalyticGerm2 p₀) : DiffOp2 p₀ :=
  DiffOp2.monomial p₀ 2 0 c₂₀ + DiffOp2.monomial p₀ 1 1 c₁₁ + DiffOp2.monomial p₀ 0 2 c₀₂ +
    DiffOp2.monomial p₀ 1 0 c₁₀ + DiffOp2.monomial p₀ 0 1 c₀₁ + DiffOp2.monomial p₀ 0 0 c₀₀

theorem mkOrder2DiffOp_def (p₀ : ℂ × ℂ) (c₂₀ c₁₁ c₀₂ c₁₀ c₀₁ c₀₀ : AnalyticGerm2 p₀) :
    mkOrder2DiffOp p₀ c₂₀ c₁₁ c₀₂ c₁₀ c₀₁ c₀₀ =
      DiffOp2.monomial p₀ 2 0 c₂₀ + DiffOp2.monomial p₀ 1 1 c₁₁ + DiffOp2.monomial p₀ 0 2 c₀₂ +
        DiffOp2.monomial p₀ 1 0 c₁₀ + DiffOp2.monomial p₀ 0 1 c₀₁ +
        DiffOp2.monomial p₀ 0 0 c₀₀ :=
  (rfl)

theorem coeff_mkOrder2DiffOp (p₀ : ℂ × ℂ) (c₂₀ c₁₁ c₀₂ c₁₀ c₀₁ c₀₀ : AnalyticGerm2 p₀)
    (i j : ℕ) :
    (mkOrder2DiffOp p₀ c₂₀ c₁₁ c₀₂ c₁₀ c₀₁ c₀₀).coeff i j =
      (if (2, 0) = (i, j) then c₂₀ else 0) + (if (1, 1) = (i, j) then c₁₁ else 0) +
        (if (0, 2) = (i, j) then c₀₂ else 0) + (if (1, 0) = (i, j) then c₁₀ else 0) +
        (if (0, 1) = (i, j) then c₀₁ else 0) + (if (0, 0) = (i, j) then c₀₀ else 0) := by
  simp only [mkOrder2DiffOp_def, DiffOp2.coeff_add, DiffOp2.coeff_monomial]

@[simp] theorem coeff_mkOrder2DiffOp_two_zero (p₀ : ℂ × ℂ)
    (c₂₀ c₁₁ c₀₂ c₁₀ c₀₁ c₀₀ : AnalyticGerm2 p₀) :
    (mkOrder2DiffOp p₀ c₂₀ c₁₁ c₀₂ c₁₀ c₀₁ c₀₀).coeff 2 0 = c₂₀ := by
  simp [coeff_mkOrder2DiffOp]
@[simp] theorem coeff_mkOrder2DiffOp_one_one (p₀ : ℂ × ℂ)
    (c₂₀ c₁₁ c₀₂ c₁₀ c₀₁ c₀₀ : AnalyticGerm2 p₀) :
    (mkOrder2DiffOp p₀ c₂₀ c₁₁ c₀₂ c₁₀ c₀₁ c₀₀).coeff 1 1 = c₁₁ := by
  simp [coeff_mkOrder2DiffOp]
@[simp] theorem coeff_mkOrder2DiffOp_zero_two (p₀ : ℂ × ℂ)
    (c₂₀ c₁₁ c₀₂ c₁₀ c₀₁ c₀₀ : AnalyticGerm2 p₀) :
    (mkOrder2DiffOp p₀ c₂₀ c₁₁ c₀₂ c₁₀ c₀₁ c₀₀).coeff 0 2 = c₀₂ := by
  simp [coeff_mkOrder2DiffOp]
@[simp] theorem coeff_mkOrder2DiffOp_one_zero (p₀ : ℂ × ℂ)
    (c₂₀ c₁₁ c₀₂ c₁₀ c₀₁ c₀₀ : AnalyticGerm2 p₀) :
    (mkOrder2DiffOp p₀ c₂₀ c₁₁ c₀₂ c₁₀ c₀₁ c₀₀).coeff 1 0 = c₁₀ := by
  simp [coeff_mkOrder2DiffOp]
@[simp] theorem coeff_mkOrder2DiffOp_zero_one (p₀ : ℂ × ℂ)
    (c₂₀ c₁₁ c₀₂ c₁₀ c₀₁ c₀₀ : AnalyticGerm2 p₀) :
    (mkOrder2DiffOp p₀ c₂₀ c₁₁ c₀₂ c₁₀ c₀₁ c₀₀).coeff 0 1 = c₀₁ := by
  simp [coeff_mkOrder2DiffOp]
@[simp] theorem coeff_mkOrder2DiffOp_zero_zero (p₀ : ℂ × ℂ)
    (c₂₀ c₁₁ c₀₂ c₁₀ c₀₁ c₀₀ : AnalyticGerm2 p₀) :
    (mkOrder2DiffOp p₀ c₂₀ c₁₁ c₀₂ c₁₀ c₀₁ c₀₀).coeff 0 0 = c₀₀ := by
  simp [coeff_mkOrder2DiffOp]

private lemma smul_diffOp2_monomial (p₀ : ℂ × ℂ) (a : AnalyticGerm2 p₀) (i j : ℕ)
    (c : AnalyticGerm2 p₀) :
    a • DiffOp2.monomial p₀ i j c = DiffOp2.monomial p₀ i j (a * c) :=
  DiffOp2.ext_coeff fun k l ↦ by
    simp only [DiffOp2.coeff_smul_germ, DiffOp2.coeff_monomial]; split_ifs <;> simp

theorem smul_mkOrder2DiffOp (p₀ : ℂ × ℂ) (a c₂₀ c₁₁ c₀₂ c₁₀ c₀₁ c₀₀ : AnalyticGerm2 p₀) :
    a • mkOrder2DiffOp p₀ c₂₀ c₁₁ c₀₂ c₁₀ c₀₁ c₀₀ =
      mkOrder2DiffOp p₀ (a * c₂₀) (a * c₁₁) (a * c₀₂) (a * c₁₀) (a * c₀₁) (a * c₀₀) := by
  rw [mkOrder2DiffOp_def, mkOrder2DiffOp_def]
  simp only [smul_add, smul_diffOp2_monomial]

/-- Action of `iterPartial p₀ i j` on exponential germs `expGerm p₀ a b`. -/
theorem iterPartial_expGerm (p₀ : ℂ × ℂ) (a b : ℂ) (i j : ℕ) :
    iterPartial p₀ i j (expGerm p₀ a b) = (a ^ i * b ^ j) • expGerm p₀ a b := by
  have hx : ∀ k : ℕ, ((partialX p₀).toLinearMap ^ k) (expGerm p₀ a b) =
      (a ^ k) • expGerm p₀ a b := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, ih]
      change partialX p₀ (a ^ k • expGerm p₀ a b) = _
      rw [partialX_smul, partialX_expGerm, smul_smul]; congr 1
  have hy : ∀ l : ℕ, ((partialY p₀).toLinearMap ^ l) (expGerm p₀ a b) =
      (b ^ l) • expGerm p₀ a b := fun l ↦ by
    induction l with
    | zero => simp
    | succ l ih =>
      rw [pow_succ', mul_apply_eq_comp, ih]
      change partialY p₀ (b ^ l • expGerm p₀ a b) = _
      rw [partialY_smul, partialY_expGerm, smul_smul]; congr 1
  rw [iterPartial_def, mul_apply_eq_comp, hy j, map_smul, hx i, smul_smul, mul_comm]

/-- Cleared polynomial symbol `c₂₀ g₁² + c₁₁ g₁ g₂ + c₀₂ g₂² + c₁₀ g₁ g₀ + c₀₁ g₂ g₀ + c₀₀ g₀²`
over any commutative ring `R`. -/
def clearedSymbol {R : Type*} [CommRing R] (c₂₀ c₁₁ c₀₂ c₁₀ c₀₁ c₀₀ g₁ g₂ g₀ : R) : R :=
  c₂₀ * g₁ ^ 2 + c₁₁ * (g₁ * g₂) + c₀₂ * g₂ ^ 2 +
    c₁₀ * (g₁ * g₀) + c₀₁ * (g₂ * g₀) + c₀₀ * g₀ ^ 2

theorem clearedSymbol_def {R : Type*} [CommRing R] (c₂₀ c₁₁ c₀₂ c₁₀ c₀₁ c₀₀ g₁ g₂ g₀ : R) :
    clearedSymbol c₂₀ c₁₁ c₀₂ c₁₀ c₀₁ c₀₀ g₁ g₂ g₀ =
      c₂₀ * g₁ ^ 2 + c₁₁ * (g₁ * g₂) + c₀₂ * g₂ ^ 2 +
        c₁₀ * (g₁ * g₀) + c₀₁ * (g₂ * g₀) + c₀₀ * g₀ ^ 2 :=
  (rfl)

/-- Cleared polynomial expression for `D₁ • exPsi₁ + D₂ • exPsi₂` after clearing `f³` and
exponential factors over any commutative ring `R`. -/
def clearedActionPoly {R : Type*} [CommRing R] (X Y z₁ w₁ z₂ w₂ : R)
    (a₂₀ a₁₁ a₀₂ a₁₀ a₀₁ a₀₀ b₂₀ b₁₁ b₀₂ b₁₀ b₀₁ b₀₀ : R) : R :=
  let f := z₁ * z₂ + z₁ * w₂ + w₁ * w₂
  let f₁ := z₁ * z₂ + 2 * w₁ * z₂ - w₁ * w₂
  let f₂ := -z₁ * z₂ + 2 * w₁ * z₂ + w₁ * w₂
  X * Y * (w₁ * z₂) * clearedSymbol a₂₀ a₁₁ a₀₂ a₁₀ a₀₁ a₀₀ f₁ f₂ f +
    (z₁ * z₂ * Y ^ 2 * clearedSymbol b₂₀ b₁₁ b₀₂ b₁₀ b₀₁ b₀₀ (f₁ - f) (f₂ + f) f +
      z₁ * w₂ * (X * Y) * clearedSymbol b₂₀ b₁₁ b₀₂ b₁₀ b₀₁ b₀₀ f₁ f₂ f +
      w₁ * w₂ * X ^ 2 * clearedSymbol b₂₀ b₁₁ b₀₂ b₁₀ b₀₁ b₀₀ (f₁ + f) (f₂ - f) f)

theorem clearedActionPoly_def {R : Type*} [CommRing R] (X Y z₁ w₁ z₂ w₂ : R)
    (a₂₀ a₁₁ a₀₂ a₁₀ a₀₁ a₀₀ b₂₀ b₁₁ b₀₂ b₁₀ b₀₁ b₀₀ : R) :
    clearedActionPoly X Y z₁ w₁ z₂ w₂ a₂₀ a₁₁ a₀₂ a₁₀ a₀₁ a₀₀ b₂₀ b₁₁ b₀₂ b₁₀ b₀₁ b₀₀ =
      let f := z₁ * z₂ + z₁ * w₂ + w₁ * w₂
      let f₁ := z₁ * z₂ + 2 * w₁ * z₂ - w₁ * w₂
      let f₂ := -z₁ * z₂ + 2 * w₁ * z₂ + w₁ * w₂
      X * Y * (w₁ * z₂) * clearedSymbol a₂₀ a₁₁ a₀₂ a₁₀ a₀₁ a₀₀ f₁ f₂ f +
        (z₁ * z₂ * Y ^ 2 * clearedSymbol b₂₀ b₁₁ b₀₂ b₁₀ b₀₁ b₀₀ (f₁ - f) (f₂ + f) f +
          z₁ * w₂ * (X * Y) * clearedSymbol b₂₀ b₁₁ b₀₂ b₁₀ b₀₁ b₀₀ f₁ f₂ f +
          w₁ * w₂ * X ^ 2 * clearedSymbol b₂₀ b₁₁ b₀₂ b₁₀ b₀₁ b₀₀ (f₁ + f) (f₂ - f) f) :=
  (rfl)

private lemma fun_algebraMap_fin4' (p₀ : ℂ × ℂ) (a b c d : ℂ) :
    (fun i ↦ algebraMap ℂ (AnalyticGerm2 p₀) (![a, b, c, d] i)) =
      ![algebraMap ℂ (AnalyticGerm2 p₀) a, algebraMap ℂ (AnalyticGerm2 p₀) b,
        algebraMap ℂ (AnalyticGerm2 p₀) c, algebraMap ℂ (AnalyticGerm2 p₀) d] := by
  ext i; fin_cases i <;> rfl

private lemma cleared_toEnd_mkOrder2_expGerm (p₀ : ℂ × ℂ)
    (c₂₀ c₁₁ c₀₂ c₁₀ c₀₁ c₀₀ : AnalyticGerm2 p₀) (g₁ g₂ g₀ : ℂ) (hg₀ : g₀ ≠ 0) :
    algebraMap ℂ (AnalyticGerm2 p₀) (g₀ ^ 2) *
        DiffOp2.toEnd p₀ (mkOrder2DiffOp p₀ c₂₀ c₁₁ c₀₂ c₁₀ c₀₁ c₀₀)
          (expGerm p₀ (g₁ / g₀) (g₂ / g₀)) =
      clearedSymbol c₂₀ c₁₁ c₀₂ c₁₀ c₀₁ c₀₀ (algebraMap ℂ _ g₁) (algebraMap ℂ _ g₂)
        (algebraMap ℂ _ g₀) * expGerm p₀ (g₁ / g₀) (g₂ / g₀) := by
  have hpow : ∀ i j : ℕ, i + j ≤ 2 →
      algebraMap ℂ (AnalyticGerm2 p₀) (g₀ ^ 2) *
        algebraMap ℂ (AnalyticGerm2 p₀) ((g₁ / g₀) ^ i * (g₂ / g₀) ^ j) =
      algebraMap ℂ (AnalyticGerm2 p₀) (g₁ ^ i * g₂ ^ j * g₀ ^ (2 - (i + j))) := by
    intro i j hij
    rw [← map_mul]; congr 1
    have hsplit : 2 = i + j + (2 - (i + j)) := by omega
    conv_lhs => rw [hsplit, pow_add, pow_add]
    simp only [div_pow]
    field_simp [hg₀]
  rw [mkOrder2DiffOp_def, map_add, map_add, map_add, map_add, map_add]
  simp only [LinearMap.add_apply, DiffOp2.toEnd_monomial, iterPartial_expGerm, Algebra.smul_def,
    clearedSymbol_def]
  have h20 : algebraMap ℂ (AnalyticGerm2 p₀) (g₀ ^ 2) *
      algebraMap ℂ (AnalyticGerm2 p₀) ((g₁ / g₀) ^ 2 * (g₂ / g₀) ^ 0) =
      algebraMap ℂ (AnalyticGerm2 p₀) (g₁ ^ 2) := by
    simpa using hpow 2 0 (by omega)
  have h11 : algebraMap ℂ (AnalyticGerm2 p₀) (g₀ ^ 2) *
      algebraMap ℂ (AnalyticGerm2 p₀) ((g₁ / g₀) ^ 1 * (g₂ / g₀) ^ 1) =
      algebraMap ℂ (AnalyticGerm2 p₀) (g₁ * g₂) := by
    simpa using hpow 1 1 (by omega)
  have h02 : algebraMap ℂ (AnalyticGerm2 p₀) (g₀ ^ 2) *
      algebraMap ℂ (AnalyticGerm2 p₀) ((g₁ / g₀) ^ 0 * (g₂ / g₀) ^ 2) =
      algebraMap ℂ (AnalyticGerm2 p₀) (g₂ ^ 2) := by
    simpa using hpow 0 2 (by omega)
  have h10 : algebraMap ℂ (AnalyticGerm2 p₀) (g₀ ^ 2) *
      algebraMap ℂ (AnalyticGerm2 p₀) ((g₁ / g₀) ^ 1 * (g₂ / g₀) ^ 0) =
      algebraMap ℂ (AnalyticGerm2 p₀) (g₁ * g₀) := by
    simpa using hpow 1 0 (by omega)
  have h01 : algebraMap ℂ (AnalyticGerm2 p₀) (g₀ ^ 2) *
      algebraMap ℂ (AnalyticGerm2 p₀) ((g₁ / g₀) ^ 0 * (g₂ / g₀) ^ 1) =
      algebraMap ℂ (AnalyticGerm2 p₀) (g₂ * g₀) := by
    simpa using hpow 0 1 (by omega)
  simp only [pow_zero, mul_one, one_mul, pow_one, map_one, map_mul, map_pow] at *
  linear_combination (c₂₀ * expGerm p₀ (g₁ / g₀) (g₂ / g₀)) * h20 +
    (c₁₁ * expGerm p₀ (g₁ / g₀) (g₂ / g₀)) * h11 +
    (c₀₂ * expGerm p₀ (g₁ / g₀) (g₂ / g₀)) * h02 +
    (c₁₀ * expGerm p₀ (g₁ / g₀) (g₂ / g₀)) * h10 +
    (c₀₁ * expGerm p₀ (g₁ / g₀) (g₂ / g₀)) * h01

private lemma cleared_toEnd_term (p₀ : ℂ × ℂ) (fP f₁P f₂P coef g₁ g₂ : ℂ) (hfP : fP ≠ 0)
    (c₂₀ c₁₁ c₀₂ c₁₀ c₀₁ c₀₀ targetExp : AnalyticGerm2 p₀)
    (htarg : expGerm p₀ (g₁ / fP) (g₂ / fP) *
        (expGerm p₀ 1 1 * expGerm p₀ (-(f₁P / fP)) (-(f₂P / fP))) = targetExp) :
    (algebraMap ℂ (AnalyticGerm2 p₀) (fP ^ 3) *
        (expGerm p₀ 1 1 * expGerm p₀ (-(f₁P / fP)) (-(f₂P / fP)))) *
        (algebraMap ℂ (AnalyticGerm2 p₀) (fP⁻¹ * coef) *
          DiffOp2.toEnd p₀ (mkOrder2DiffOp p₀ c₂₀ c₁₁ c₀₂ c₁₀ c₀₁ c₀₀)
            (expGerm p₀ (g₁ / fP) (g₂ / fP))) =
      algebraMap ℂ (AnalyticGerm2 p₀) coef * targetExp *
        clearedSymbol c₂₀ c₁₁ c₀₂ c₁₀ c₀₁ c₀₀ (algebraMap ℂ _ g₁) (algebraMap ℂ _ g₂)
          (algebraMap ℂ _ fP) := by
  have hc : algebraMap ℂ (AnalyticGerm2 p₀) (fP ^ 3) *
        algebraMap ℂ (AnalyticGerm2 p₀) (fP⁻¹ * coef) =
      algebraMap ℂ (AnalyticGerm2 p₀) coef * algebraMap ℂ (AnalyticGerm2 p₀) (fP ^ 2) := by
    rw [← map_mul, ← map_mul]; congr 1; field_simp [hfP]
  have hce := cleared_toEnd_mkOrder2_expGerm p₀ c₂₀ c₁₁ c₀₂ c₁₀ c₀₁ c₀₀ g₁ g₂ fP hfP
  calc _ = (algebraMap ℂ (AnalyticGerm2 p₀) (fP ^ 3) *
          algebraMap ℂ (AnalyticGerm2 p₀) (fP⁻¹ * coef)) *
          DiffOp2.toEnd p₀ (mkOrder2DiffOp p₀ c₂₀ c₁₁ c₀₂ c₁₀ c₀₁ c₀₀)
            (expGerm p₀ (g₁ / fP) (g₂ / fP)) *
          (expGerm p₀ 1 1 * expGerm p₀ (-(f₁P / fP)) (-(f₂P / fP))) := by ring
    _ = algebraMap ℂ (AnalyticGerm2 p₀) coef *
          (algebraMap ℂ (AnalyticGerm2 p₀) (fP ^ 2) *
            DiffOp2.toEnd p₀ (mkOrder2DiffOp p₀ c₂₀ c₁₁ c₀₂ c₁₀ c₀₁ c₀₀)
              (expGerm p₀ (g₁ / fP) (g₂ / fP))) *
          (expGerm p₀ 1 1 * expGerm p₀ (-(f₁P / fP)) (-(f₂P / fP))) := by rw [hc]; ring
    _ = _ := by rw [hce, mul_assoc, mul_assoc, htarg]; ring

private lemma cleared_evalBA_add (p₀ : ℂ × ℂ) (P : Fin 4 → ℂ)
    (hfP : MvPolynomial.eval P exF.1 ≠ 0)
    (D₁ D₂ : DiffOp2 p₀)
    (a₂₀ a₁₁ a₀₂ a₁₀ a₀₁ a₀₀ b₂₀ b₁₁ b₀₂ b₁₀ b₀₁ b₀₀ : AnalyticGerm2 p₀)
    (hD₁ : D₁ = mkOrder2DiffOp p₀ a₂₀ a₁₁ a₀₂ a₁₀ a₀₁ a₀₀)
    (hD₂ : D₂ = mkOrder2DiffOp p₀ b₂₀ b₁₁ b₀₂ b₁₀ b₀₁ b₀₀) :
    let fP := MvPolynomial.eval P exF.1
    let f₁P := MvPolynomial.eval P exF₁.1
    let f₂P := MvPolynomial.eval P exF₂.1
    let clr := algebraMap ℂ (AnalyticGerm2 p₀) (fP ^ 3) *
      (expGerm p₀ 1 1 * expGerm p₀ (-(f₁P / fP)) (-(f₂P / fP)))
    clr * evalBA p₀ exF_ne_zero P hfP (D₁ • exPsi₁ p₀ + D₂ • exPsi₂ p₀) =
      clearedActionPoly (expGerm p₀ 1 0) (expGerm p₀ 0 1)
        (algebraMap ℂ _ (P 0)) (algebraMap ℂ _ (P 1))
        (algebraMap ℂ _ (P 2)) (algebraMap ℂ _ (P 3))
        a₂₀ a₁₁ a₀₂ a₁₀ a₀₁ a₀₀ b₂₀ b₁₁ b₀₂ b₁₀ b₀₁ b₀₀ := by
  intro fP f₁P f₂P clr
  have hP : P = ![P 0, P 1, P 2, P 3] := by ext i; fin_cases i <;> rfl
  have hfP' : fP ≠ 0 := hfP
  have hexp_arg1 : MvPolynomial.eval ![P 0, P 1, P 2, P 3] exF₁.1 /
      MvPolynomial.eval ![P 0, P 1, P 2, P 3] exF.1 = f₁P / fP := by
    dsimp only [fP, f₁P]; rw [← hP]
  have hexp_arg2 : MvPolynomial.eval ![P 0, P 1, P 2, P 3] exF₂.1 /
      MvPolynomial.eval ![P 0, P 1, P 2, P 3] exF.1 = f₂P / fP := by
    dsimp only [fP, f₂P]; rw [← hP]
  have hf_back : MvPolynomial.eval ![P 0, P 1, P 2, P 3] exF.1 = fP := by
    dsimp only [fP]; rw [← hP]
  have hexp_1 : expGerm p₀ (f₁P / fP) (f₂P / fP) *
      (expGerm p₀ 1 1 * expGerm p₀ (-(f₁P / fP)) (-(f₂P / fP))) =
      expGerm p₀ 1 0 * expGerm p₀ 0 1 := by
    rw [← expGerm_add, ← expGerm_add, ← expGerm_add]; ring_nf
  have hexp_m : expGerm p₀ ((f₁P - fP) / fP) ((f₂P + fP) / fP) *
      (expGerm p₀ 1 1 * expGerm p₀ (-(f₁P / fP)) (-(f₂P / fP))) = expGerm p₀ 0 1 ^ 2 := by
    rw [sq, ← expGerm_add, ← expGerm_add, ← expGerm_add]; congr 1 <;> field_simp [hfP'] <;> ring
  have hexp_p : expGerm p₀ ((f₁P + fP) / fP) ((f₂P - fP) / fP) *
      (expGerm p₀ 1 1 * expGerm p₀ (-(f₁P / fP)) (-(f₂P / fP))) = expGerm p₀ 1 0 ^ 2 := by
    rw [sq, ← expGerm_add, ← expGerm_add, ← expGerm_add]; congr 1 <;> field_simp [hfP'] <;> ring
  have hsub : expGerm p₀ (-1) 1 * expGerm p₀ (f₁P / fP) (f₂P / fP) =
      expGerm p₀ ((f₁P - fP) / fP) ((f₂P + fP) / fP) := by
    rw [← expGerm_add]; congr 1 <;> field_simp [hfP'] <;> ring
  have hadd : expGerm p₀ 1 (-1) * expGerm p₀ (f₁P / fP) (f₂P / fP) =
      expGerm p₀ ((f₁P + fP) / fP) ((f₂P - fP) / fP) := by
    rw [← expGerm_add]; congr 1 <;> field_simp [hfP'] <;> ring
  have hev₁ : evalBA p₀ exF_ne_zero P hfP (exPsi₁ p₀) =
      (fP⁻¹ * (P 1 * P 2)) • expGerm p₀ (f₁P / fP) (f₂P / fP) := by
    rw [exPsi₁_def, evalBA_mk]; conv_lhs => rw [hP, fun_algebraMap_fin4', eval_exH₁]
    simp only [pow_one, Algebra.smul_def, map_mul]
    rw [hexp_arg1, hexp_arg2, hf_back]
  have hev₂ : evalBA p₀ exF_ne_zero P hfP (exPsi₂ p₀) =
      (fP⁻¹ * (P 0 * P 2)) • expGerm p₀ ((f₁P - fP) / fP) ((f₂P + fP) / fP) +
      (fP⁻¹ * (P 0 * P 3)) • expGerm p₀ (f₁P / fP) (f₂P / fP) +
      (fP⁻¹ * (P 1 * P 3)) • expGerm p₀ ((f₁P + fP) / fP) ((f₂P - fP) / fP) := by
    rw [exPsi₂_def, evalBA_mk]; conv_lhs => rw [hP, fun_algebraMap_fin4', eval_exH₂]
    simp only [pow_one, Algebra.smul_def, map_mul]
    rw [hexp_arg1, hexp_arg2, hf_back, ← hsub, ← hadd]; ring
  have hf_map : algebraMap ℂ (AnalyticGerm2 p₀) fP =
      algebraMap ℂ _ (P 0) * algebraMap ℂ _ (P 2) + algebraMap ℂ _ (P 0) * algebraMap ℂ _ (P 3) +
        algebraMap ℂ _ (P 1) * algebraMap ℂ _ (P 3) := by
    dsimp only [fP]; conv_lhs => rw [hP, eval_exF]; simp only [map_add, map_mul]
  have hf₁_map : algebraMap ℂ (AnalyticGerm2 p₀) f₁P =
      algebraMap ℂ _ (P 0) * algebraMap ℂ _ (P 2) +
        2 * algebraMap ℂ _ (P 1) * algebraMap ℂ _ (P 2) -
        algebraMap ℂ _ (P 1) * algebraMap ℂ _ (P 3) := by
    dsimp only [f₁P]; conv_lhs => rw [hP, eval_exF₁]
    simp only [map_add, map_sub, map_mul, map_ofNat]
  have hf₂_map : algebraMap ℂ (AnalyticGerm2 p₀) f₂P =
      -(algebraMap ℂ _ (P 0)) * algebraMap ℂ _ (P 2) +
        2 * algebraMap ℂ _ (P 1) * algebraMap ℂ _ (P 2) +
        algebraMap ℂ _ (P 1) * algebraMap ℂ _ (P 3) := by
    dsimp only [f₂P]; conv_lhs => rw [hP, eval_exF₂]
    simp only [map_add, map_mul, map_neg, map_ofNat]
  rw [map_add, evalBA_smul_diffOp2, evalBA_smul_diffOp2, hev₁, hev₂, hD₁, hD₂]
  simp only [map_add, LinearMap.map_smul]
  simp only [Algebra.smul_def, mul_add]
  rw [cleared_toEnd_term p₀ fP f₁P f₂P (P 1 * P 2) f₁P f₂P hfP' a₂₀ a₁₁ a₀₂ a₁₀ a₀₁ a₀₀ _ hexp_1,
    cleared_toEnd_term p₀ fP f₁P f₂P (P 0 * P 2) (f₁P - fP) (f₂P + fP) hfP'
      b₂₀ b₁₁ b₀₂ b₁₀ b₀₁ b₀₀ _ hexp_m,
    cleared_toEnd_term p₀ fP f₁P f₂P (P 0 * P 3) f₁P f₂P hfP' b₂₀ b₁₁ b₀₂ b₁₀ b₀₁ b₀₀ _ hexp_1,
    cleared_toEnd_term p₀ fP f₁P f₂P (P 1 * P 3) (f₁P + fP) (f₂P - fP) hfP'
      b₂₀ b₁₁ b₀₂ b₁₀ b₀₁ b₀₀ _ hexp_p]
  dsimp only [clearedActionPoly]
  rw [map_sub, map_add, map_add, map_sub, hf_map, hf₁_map, hf₂_map, map_mul, map_mul, map_mul,
    map_mul]; ring

private lemma cleared_num_pow (P : Fin 4 → ℂ) (hfP : MvPolynomial.eval P exF.1 ≠ 0)
    (m : ℕ) (hm : m ≤ 2) (num : Bihomogeneous ℂ m m) :
    MvPolynomial.eval P exF.1 ^ 3 *
        (MvPolynomial.eval P num.1 / MvPolynomial.eval P exF.1 ^ m *
          (MvPolynomial.eval P exF.1)⁻¹) =
      MvPolynomial.eval P num.1 * MvPolynomial.eval P exF.1 ^ (2 - m) := by
  have hsp : 3 = m + 1 + (2 - m) := by omega
  have h1 : MvPolynomial.eval P exF.1 * (MvPolynomial.eval P exF.1)⁻¹ = 1 := mul_inv_cancel₀ hfP
  have h2 : MvPolynomial.eval P exF.1 ^ m * (MvPolynomial.eval P exF.1)⁻¹ ^ m = 1 := by
    rw [← mul_pow, h1, one_pow]
  calc _ = (MvPolynomial.eval P exF.1 ^ m * (MvPolynomial.eval P exF.1)⁻¹ ^ m) *
          (MvPolynomial.eval P exF.1 * (MvPolynomial.eval P exF.1)⁻¹) *
          (MvPolynomial.eval P num.1 * MvPolynomial.eval P exF.1 ^ (2 - m)) := by
        conv_lhs => rw [hsp, pow_add, pow_add]
        simp only [div_eq_mul_inv, inv_pow, pow_one]; ring
    _ = _ := by rw [h1, h2, one_mul, one_mul]

/-- Reduction of `D₁ • exPsi₁ p₀ + D₂ • exPsi₂ p₀ = scale • (lam • exPsi₁ p₀)` to a single
polynomial identity `clearedActionPoly = ...` over `AnalyticGerm2 p₀`. -/
theorem cleared_row1_eq (p₀ : ℂ × ℂ) (D₁ D₂ : DiffOp2 p₀)
    (a₂₀ a₁₁ a₀₂ a₁₀ a₀₁ a₀₀ b₂₀ b₁₁ b₀₂ b₁₀ b₀₁ b₀₀ : AnalyticGerm2 p₀)
    (hD₁ : D₁ = mkOrder2DiffOp p₀ a₂₀ a₁₁ a₀₂ a₁₀ a₀₁ a₀₀)
    (hD₂ : D₂ = mkOrder2DiffOp p₀ b₂₀ b₁₁ b₀₂ b₁₀ b₀₁ b₀₀)
    (scale : AnalyticGerm2 p₀) (m : ℕ) (hm : m ≤ 2) (num : Bihomogeneous ℂ m m)
    (hnum : SatisfiesGluingIdN stdVec1 stdVec2 1 m num)
    (hpoly : ∀ (z₁ w₁ z₂ w₂ : ℂ),
      let X := expGerm p₀ 1 0
      let Y := expGerm p₀ 0 1
      let fP := z₁ * z₂ + z₁ * w₂ + w₁ * w₂
      clearedActionPoly X Y (algebraMap ℂ _ z₁) (algebraMap ℂ _ w₁)
        (algebraMap ℂ _ z₂) (algebraMap ℂ _ w₂)
        a₂₀ a₁₁ a₀₂ a₁₀ a₀₁ a₀₀ b₂₀ b₁₁ b₀₂ b₁₀ b₀₁ b₀₀ =
      scale * (X * Y * (algebraMap ℂ _ w₁ * algebraMap ℂ _ z₂) *
        algebraMap ℂ _ (MvPolynomial.eval ![z₁, w₁, z₂, w₂] num.1 * fP ^ (2 - m)))) :
    D₁ • exPsi₁ p₀ + D₂ • exPsi₂ p₀ =
      scale • (MeromorphicGammaRing.mk satisfiesGluingId1_exF exF_ne_zero m num hnum •
        exPsi₁ p₀) := by
  rw [← sub_eq_zero]
  refine eq_zero_of_forall_evalBA_eq_zero p₀ exF_ne_zero _ fun P hfP ↦ ?_
  obtain ⟨z₁, w₁, z₂, w₂, rfl⟩ : ∃ z₁ w₁ z₂ w₂, P = ![z₁, w₁, z₂, w₂] :=
    ⟨P 0, P 1, P 2, P 3, by ext i; fin_cases i <;> rfl⟩
  let fP := MvPolynomial.eval ![z₁, w₁, z₂, w₂] exF.1
  let f₁P := MvPolynomial.eval ![z₁, w₁, z₂, w₂] exF₁.1
  let f₂P := MvPolynomial.eval ![z₁, w₁, z₂, w₂] exF₂.1
  let clr := algebraMap ℂ (AnalyticGerm2 p₀) (fP ^ 3) *
    (expGerm p₀ 1 1 * expGerm p₀ (-(f₁P / fP)) (-(f₂P / fP)))
  have hclr : IsUnit clr := ((isUnit_germ_iff p₀ _).mpr (by
      rw [germEval_algebraMap]; exact pow_ne_zero 3 hfP)).mul
    ((isUnit_expGerm p₀ 1 1).mul (isUnit_expGerm p₀ (-(f₁P / fP)) (-(f₂P / fP))))
  refine hclr.mul_right_eq_zero.mp ?_
  rw [map_sub, mul_sub, cleared_evalBA_add p₀ ![z₁, w₁, z₂, w₂] hfP D₁ D₂ _ _ _ _ _ _ _ _ _ _ _ _
    hD₁ hD₂]
  have hexp : expGerm p₀ (f₁P / fP) (f₂P / fP) *
      (expGerm p₀ 1 1 * expGerm p₀ (-(f₁P / fP)) (-(f₂P / fP))) =
      expGerm p₀ 1 0 * expGerm p₀ 0 1 := by
    rw [← expGerm_add, ← expGerm_add, ← expGerm_add]; ring_nf
  have hnp := cleared_num_pow ![z₁, w₁, z₂, w₂] hfP m hm num
  have hf_eval : MvPolynomial.eval ![z₁, w₁, z₂, w₂] exF.1 = z₁ * z₂ + z₁ * w₂ + w₁ * w₂ :=
    eval_exF z₁ w₁ z₂ w₂
  have h0 : ![z₁, w₁, z₂, w₂] 0 = z₁ := rfl
  have h1 : ![z₁, w₁, z₂, w₂] 1 = w₁ := rfl
  have h2 : ![z₁, w₁, z₂, w₂] 2 = z₂ := rfl
  have h3 : ![z₁, w₁, z₂, w₂] 3 = w₂ := rfl
  have hlam : clr * evalBA p₀ exF_ne_zero ![z₁, w₁, z₂, w₂] hfP
        (scale • (MeromorphicGammaRing.mk satisfiesGluingId1_exF exF_ne_zero m num hnum •
          exPsi₁ p₀)) =
      scale * (expGerm p₀ 1 0 * expGerm p₀ 0 1 *
        (algebraMap ℂ _ w₁ * algebraMap ℂ _ z₂) *
        algebraMap ℂ _ (MvPolynomial.eval ![z₁, w₁, z₂, w₂] num.1 *
          (z₁ * z₂ + z₁ * w₂ + w₁ * w₂) ^ (2 - m))) := by
    rw [LinearMap.map_smul, evalBA_smul_gamma, exPsi₁_def, evalBA_mk,
      MeromorphicGammaRing.evalAt_mk, fun_algebraMap_fin4', eval_exH₁]
    simp only [smul_eq_mul, Algebra.smul_def, pow_one, map_mul]
    calc _ = scale * (expGerm p₀ (f₁P / fP) (f₂P / fP) *
            (expGerm p₀ 1 1 * expGerm p₀ (-(f₁P / fP)) (-(f₂P / fP)))) *
            (algebraMap ℂ _ w₁ * algebraMap ℂ _ z₂) *
            algebraMap ℂ _ (MvPolynomial.eval ![z₁, w₁, z₂, w₂] exF.1 ^ 3 *
              (MvPolynomial.eval ![z₁, w₁, z₂, w₂] num.1 /
              MvPolynomial.eval ![z₁, w₁, z₂, w₂] exF.1 ^ m *
              (MvPolynomial.eval ![z₁, w₁, z₂, w₂] exF.1)⁻¹)) := by
            dsimp only [clr, fP, f₁P, f₂P]; simp only [map_mul]; ring
      _ = _ := by rw [hexp, hnp, hf_eval, map_mul]; ring
  rw [hlam, h0, h1, h2, h3, hpoly z₁ w₁ z₂ w₂, sub_self]

/-- Reduction of `D₁ • exPsi₁ p₀ + D₂ • exPsi₂ p₀ = scale • (lam • exPsi₂ p₀)` to a single
polynomial identity `clearedActionPoly = ...` over `AnalyticGerm2 p₀`. -/
theorem cleared_row2_eq (p₀ : ℂ × ℂ) (D₁ D₂ : DiffOp2 p₀)
    (a₂₀ a₁₁ a₀₂ a₁₀ a₀₁ a₀₀ b₂₀ b₁₁ b₀₂ b₁₀ b₀₁ b₀₀ : AnalyticGerm2 p₀)
    (hD₁ : D₁ = mkOrder2DiffOp p₀ a₂₀ a₁₁ a₀₂ a₁₀ a₀₁ a₀₀)
    (hD₂ : D₂ = mkOrder2DiffOp p₀ b₂₀ b₁₁ b₀₂ b₁₀ b₀₁ b₀₀)
    (scale : AnalyticGerm2 p₀) (m : ℕ) (hm : m ≤ 2) (num : Bihomogeneous ℂ m m)
    (hnum : SatisfiesGluingIdN stdVec1 stdVec2 1 m num)
    (hpoly : ∀ (z₁ w₁ z₂ w₂ : ℂ),
      let X := expGerm p₀ 1 0
      let Y := expGerm p₀ 0 1
      let fP := z₁ * z₂ + z₁ * w₂ + w₁ * w₂
      clearedActionPoly X Y (algebraMap ℂ _ z₁) (algebraMap ℂ _ w₁)
        (algebraMap ℂ _ z₂) (algebraMap ℂ _ w₂)
        a₂₀ a₁₁ a₀₂ a₁₀ a₀₁ a₀₀ b₂₀ b₁₁ b₀₂ b₁₀ b₀₁ b₀₀ =
      scale * ((algebraMap ℂ _ z₁ * algebraMap ℂ _ z₂ * Y ^ 2 +
        algebraMap ℂ _ z₁ * algebraMap ℂ _ w₂ * (X * Y) +
        algebraMap ℂ _ w₁ * algebraMap ℂ _ w₂ * X ^ 2) *
        algebraMap ℂ _ (MvPolynomial.eval ![z₁, w₁, z₂, w₂] num.1 * fP ^ (2 - m)))) :
    D₁ • exPsi₁ p₀ + D₂ • exPsi₂ p₀ =
      scale • (MeromorphicGammaRing.mk satisfiesGluingId1_exF exF_ne_zero m num hnum •
        exPsi₂ p₀) := by
  rw [← sub_eq_zero]
  refine eq_zero_of_forall_evalBA_eq_zero p₀ exF_ne_zero _ fun P hfP ↦ ?_
  obtain ⟨z₁, w₁, z₂, w₂, rfl⟩ : ∃ z₁ w₁ z₂ w₂, P = ![z₁, w₁, z₂, w₂] :=
    ⟨P 0, P 1, P 2, P 3, by ext i; fin_cases i <;> rfl⟩
  let fP := MvPolynomial.eval ![z₁, w₁, z₂, w₂] exF.1
  let f₁P := MvPolynomial.eval ![z₁, w₁, z₂, w₂] exF₁.1
  let f₂P := MvPolynomial.eval ![z₁, w₁, z₂, w₂] exF₂.1
  let clr := algebraMap ℂ (AnalyticGerm2 p₀) (fP ^ 3) *
    (expGerm p₀ 1 1 * expGerm p₀ (-(f₁P / fP)) (-(f₂P / fP)))
  have hclr : IsUnit clr := ((isUnit_germ_iff p₀ _).mpr (by
      rw [germEval_algebraMap]; exact pow_ne_zero 3 hfP)).mul
    ((isUnit_expGerm p₀ 1 1).mul (isUnit_expGerm p₀ (-(f₁P / fP)) (-(f₂P / fP))))
  refine hclr.mul_right_eq_zero.mp ?_
  rw [map_sub, mul_sub, cleared_evalBA_add p₀ ![z₁, w₁, z₂, w₂] hfP D₁ D₂ _ _ _ _ _ _ _ _ _ _ _ _
    hD₁ hD₂]
  have hexp_n1 : expGerm p₀ (-1) 1 * expGerm p₀ (f₁P / fP) (f₂P / fP) *
      (expGerm p₀ 1 1 * expGerm p₀ (-(f₁P / fP)) (-(f₂P / fP))) = expGerm p₀ 0 1 ^ 2 := by
    rw [sq, ← expGerm_add, ← expGerm_add, ← expGerm_add, ← expGerm_add]; ring_nf
  have hexp_0 : expGerm p₀ (f₁P / fP) (f₂P / fP) *
      (expGerm p₀ 1 1 * expGerm p₀ (-(f₁P / fP)) (-(f₂P / fP))) =
      expGerm p₀ 1 0 * expGerm p₀ 0 1 := by
    rw [← expGerm_add, ← expGerm_add, ← expGerm_add]; ring_nf
  have hexp_p1 : expGerm p₀ 1 (-1) * expGerm p₀ (f₁P / fP) (f₂P / fP) *
      (expGerm p₀ 1 1 * expGerm p₀ (-(f₁P / fP)) (-(f₂P / fP))) = expGerm p₀ 1 0 ^ 2 := by
    rw [sq, ← expGerm_add, ← expGerm_add, ← expGerm_add, ← expGerm_add]; ring_nf
  have hnp := cleared_num_pow ![z₁, w₁, z₂, w₂] hfP m hm num
  have hf_eval : MvPolynomial.eval ![z₁, w₁, z₂, w₂] exF.1 = z₁ * z₂ + z₁ * w₂ + w₁ * w₂ :=
    eval_exF z₁ w₁ z₂ w₂
  have h0 : ![z₁, w₁, z₂, w₂] 0 = z₁ := rfl
  have h1 : ![z₁, w₁, z₂, w₂] 1 = w₁ := rfl
  have h2 : ![z₁, w₁, z₂, w₂] 2 = z₂ := rfl
  have h3 : ![z₁, w₁, z₂, w₂] 3 = w₂ := rfl
  have hlam : clr * evalBA p₀ exF_ne_zero ![z₁, w₁, z₂, w₂] hfP
        (scale • (MeromorphicGammaRing.mk satisfiesGluingId1_exF exF_ne_zero m num hnum •
          exPsi₂ p₀)) =
      scale * ((algebraMap ℂ _ z₁ * algebraMap ℂ _ z₂ * expGerm p₀ 0 1 ^ 2 +
          algebraMap ℂ _ z₁ * algebraMap ℂ _ w₂ * (expGerm p₀ 1 0 * expGerm p₀ 0 1) +
          algebraMap ℂ _ w₁ * algebraMap ℂ _ w₂ * expGerm p₀ 1 0 ^ 2) *
        algebraMap ℂ _ (MvPolynomial.eval ![z₁, w₁, z₂, w₂] num.1 *
          (z₁ * z₂ + z₁ * w₂ + w₁ * w₂) ^ (2 - m))) := by
    rw [LinearMap.map_smul, evalBA_smul_gamma, exPsi₂_def, evalBA_mk,
      MeromorphicGammaRing.evalAt_mk, fun_algebraMap_fin4', eval_exH₂]
    simp only [smul_eq_mul, Algebra.smul_def, pow_one, map_mul]
    have hmul_sum :
        (expGerm p₀ (-1) 1 * (algebraMap ℂ _ z₁ * algebraMap ℂ _ z₂) +
          algebraMap ℂ _ z₁ * algebraMap ℂ _ w₂ +
          expGerm p₀ 1 (-1) * (algebraMap ℂ _ w₁ * algebraMap ℂ _ w₂)) *
        expGerm p₀ (f₁P / fP) (f₂P / fP) *
        (expGerm p₀ 1 1 * expGerm p₀ (-(f₁P / fP)) (-(f₂P / fP))) =
          algebraMap ℂ _ z₁ * algebraMap ℂ _ z₂ * expGerm p₀ 0 1 ^ 2 +
          algebraMap ℂ _ z₁ * algebraMap ℂ _ w₂ * (expGerm p₀ 1 0 * expGerm p₀ 0 1) +
          algebraMap ℂ _ w₁ * algebraMap ℂ _ w₂ * expGerm p₀ 1 0 ^ 2 := by
      calc _ = algebraMap ℂ _ z₁ * algebraMap ℂ _ z₂ *
              (expGerm p₀ (-1) 1 * expGerm p₀ (f₁P / fP) (f₂P / fP) *
                (expGerm p₀ 1 1 * expGerm p₀ (-(f₁P / fP)) (-(f₂P / fP)))) +
            algebraMap ℂ _ z₁ * algebraMap ℂ _ w₂ *
              (expGerm p₀ (f₁P / fP) (f₂P / fP) *
                (expGerm p₀ 1 1 * expGerm p₀ (-(f₁P / fP)) (-(f₂P / fP)))) +
            algebraMap ℂ _ w₁ * algebraMap ℂ _ w₂ *
              (expGerm p₀ 1 (-1) * expGerm p₀ (f₁P / fP) (f₂P / fP) *
                (expGerm p₀ 1 1 * expGerm p₀ (-(f₁P / fP)) (-(f₂P / fP)))) := by ring
        _ = _ := by rw [hexp_n1, hexp_0, hexp_p1]
    calc _ = scale *
          ((expGerm p₀ (-1) 1 * (algebraMap ℂ _ z₁ * algebraMap ℂ _ z₂) +
            algebraMap ℂ _ z₁ * algebraMap ℂ _ w₂ +
            expGerm p₀ 1 (-1) * (algebraMap ℂ _ w₁ * algebraMap ℂ _ w₂)) *
            expGerm p₀ (f₁P / fP) (f₂P / fP) *
            (expGerm p₀ 1 1 * expGerm p₀ (-(f₁P / fP)) (-(f₂P / fP)))) *
            algebraMap ℂ _ (MvPolynomial.eval ![z₁, w₁, z₂, w₂] exF.1 ^ 3 *
              (MvPolynomial.eval ![z₁, w₁, z₂, w₂] num.1 /
              MvPolynomial.eval ![z₁, w₁, z₂, w₂] exF.1 ^ m *
              (MvPolynomial.eval ![z₁, w₁, z₂, w₂] exF.1)⁻¹)) := by
            dsimp only [clr, fP, f₁P, f₂P]; simp only [map_mul]; ring
      _ = _ := by rw [hmul_sum, hnp, hf_eval, map_mul]; ring
  rw [hlam, h0, h1, h2, h3, hpoly z₁ w₁ z₂ w₂, sub_self]

end

end Papers.arxiv_0804_0117
