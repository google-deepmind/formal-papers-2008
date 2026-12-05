module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. E. Mironov, "On a Commutative Ring of
   Two Variable Differential Operators with Matrix Coefficients", arXiv:0804.0117 (v1),
   https://arxiv.org/abs/0804.0117. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_0804_0117.ExplicitOperators

import Mathlib.Tactic.Ring

/-!
# Explicit Commuting Matrix Differential Operators (§3.2, Part II)

This module completes the verification of the explicit commuting `2 × 2` matrix differential
operators from Section 3.2 (`main.tex:810–856`) of `arXiv:0804.0117v1`:

* `exOp₃_mulVec` and `exOp₄_mulVec`: eigenfunction equations for `D(λ₃)` and `D(λ₄)`;
* `exOp₁_eq_exBaEigenOpAlgHom`–`exOp₄_eq_exBaEigenOpAlgHom`: identification of `exOp₁`–`exOp₄`
  with the algebra homomorphism `exBaEigenOpAlgHom p₀ hxy`;
* `exOpFamily`, `exOp_commute`, and `nonvacuous_explicitExample_log2`: pairwise commutativity
  `[D(λᵢ), D(λⱼ)] = 0` for all `i, j ∈ {1, 2, 3, 4}` and explicit non-vacuity instantiation at
  `p₀ = (Complex.log 2, 0)`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_0804_0117

noncomputable section

/-! ### Cleared Polynomial Identities for `exLam₃` and `exLam₄` (`[CommRing R]`) -/

private lemma lam3_r1_poly {R : Type*} [CommRing R] (X Y z₁ w₁ z₂ w₂ : R) :
    let u := X - Y
    clearedActionPoly X Y z₁ w₁ z₂ w₂
        (-(X + Y) * u) 0 ((X + Y) * u) (2 * (X ^ 2 + Y ^ 2)) (2 * (X ^ 2 + Y ^ 2)) 0
        (-X * Y) (-2 * X * Y) (-X * Y) 0 0 0 =
      8 * u ^ 2 * (X * Y * (w₁ * z₂) * (z₁ * z₂ * w₁ * w₂)) := by
  simp only [clearedActionPoly_def, clearedSymbol_def]; ring

private lemma lam3_r2_poly {R : Type*} [CommRing R] (X Y z₁ w₁ z₂ w₂ : R) :
    let u := X - Y
    clearedActionPoly X Y z₁ w₁ z₂ w₂
        (2 * (2 * X * Y + X ^ 2 - Y ^ 2) * u ^ 2) (-8 * X * Y * u ^ 2)
        (2 * (2 * X * Y - X ^ 2 + Y ^ 2) * u ^ 2)
        (-4 * (2 * X ^ 2 * Y + X ^ 3 + 4 * X * Y ^ 2 - Y ^ 3) * u)
        (4 * (4 * X ^ 2 * Y - X ^ 3 + 2 * X * Y ^ 2 + Y ^ 3) * u)
        (8 * X * Y * (X ^ 2 + Y ^ 2 + 4 * X * Y))
        ((3 * X - Y) * X * Y * u) (4 * X * Y * u ^ 2) ((X - 3 * Y) * X * Y * u)
        (-12 * X ^ 2 * Y ^ 2) (-12 * X ^ 2 * Y ^ 2) 0 =
      8 * X * Y * u ^ 2 * ((z₁ * z₂ * Y ^ 2 + z₁ * w₂ * (X * Y) + w₁ * w₂ * X ^ 2) *
        (z₁ * z₂ * w₁ * w₂)) := by
  simp only [clearedActionPoly_def, clearedSymbol_def]; ring

private lemma lam4_r1_poly {R : Type*} [CommRing R] (X Y z₁ w₁ z₂ w₂ : R) :
    let u := X - Y
    clearedActionPoly X Y z₁ w₁ z₂ w₂
        ((X + 3 * Y) * u) (2 * u ^ 2) (-(3 * X + Y) * u)
        (-2 * (X ^ 2 + 3 * Y ^ 2)) (-2 * (3 * X ^ 2 + Y ^ 2)) (-8 * X * Y)
        (2 * X * Y) (4 * X * Y) (2 * X * Y) (2 * X * Y) (2 * X * Y) 0 =
      4 * u ^ 2 * (X * Y * (w₁ * z₂) * (z₁ * w₁ * w₂ ^ 2 + z₁ ^ 2 * z₂ * w₂)) := by
  simp only [clearedActionPoly_def, clearedSymbol_def]; ring

private lemma lam4_r2_poly {R : Type*} [CommRing R] (X Y z₁ w₁ z₂ w₂ : R) :
    let u := X - Y
    clearedActionPoly X Y z₁ w₁ z₂ w₂
        (4 * (Y ^ 2 - X ^ 2 - 2 * X * Y) * u ^ 2) (16 * X * Y * u ^ 2)
        (4 * (X ^ 2 - Y ^ 2 - 2 * X * Y) * u ^ 2)
        (4 * (5 * X ^ 2 * Y + X ^ 3 + 9 * X * Y ^ 2 - 3 * Y ^ 3) * u)
        (-4 * (9 * X ^ 2 * Y - 3 * X ^ 3 + 5 * X * Y ^ 2 + Y ^ 3) * u)
        (8 * (X ^ 4 + Y ^ 4 - 6 * X ^ 2 * Y ^ 2 - 4 * X ^ 3 * Y - 4 * X * Y ^ 3))
        (-(7 * X - 3 * Y) * X * Y * u) (-6 * X * Y * u ^ 2) (-(3 * X - 7 * Y) * X * Y * u)
        (-2 * X * Y * (X ^ 2 + 3 * Y ^ 2 - 16 * X * Y))
        (-2 * X * Y * (3 * X ^ 2 + Y ^ 2 - 16 * X * Y)) 0 =
      4 * X * Y * u ^ 2 * ((z₁ * z₂ * Y ^ 2 + z₁ * w₂ * (X * Y) + w₁ * w₂ * X ^ 2) *
        (z₁ * w₁ * w₂ ^ 2 + z₁ ^ 2 * z₂ * w₂)) := by
  simp only [clearedActionPoly_def, clearedSymbol_def]; ring

/-! ### Eigenfunction Equations for `exOp₃` and `exOp₄` -/

/-- Eigenfunction identity `D(λ₃) *ᵥ ![exPsi₁, exPsi₂] = exLam₃ • ![exPsi₁, exPsi₂]`. -/
theorem exOp₃_mulVec (p₀ : ℂ × ℂ) (hxy : Complex.exp p₀.1 ≠ Complex.exp p₀.2) :
    matrixRingOpMulVec (exOp₃ p₀ hxy) ![exPsi₁ p₀, exPsi₂ p₀] =
      fun i ↦ exLam₃ • ![exPsi₁ p₀, exPsi₂ p₀] i := by
  let X := expGerm p₀ 1 0
  let Y := expGerm p₀ 0 1
  let u := X - Y
  let w := invExpDiff p₀ hxy
  have hw1 := u_sq_mul_w p₀ hxy
  have hw2 := u_sq_mul_w_sq p₀ hxy
  obtain ⟨he20, he02, _, _, _, _, _, _, hem11, he1m1, he2m1, hem12⟩ := expGerm_identities p₀
  have hu : IsUnit u := isUnit_expDiff p₀ hxy
  have hs0 : IsUnit ((8 : AnalyticGerm2 p₀) * u ^ 2) :=
    (isUnit_ofNat_germ p₀ 8).mul (hu.pow 2)
  have hs1 : IsUnit ((8 : AnalyticGerm2 p₀) * (X * Y) * u ^ 2) :=
    ((isUnit_ofNat_germ p₀ 8).mul
      ((isUnit_expGerm p₀ 1 0).mul (isUnit_expGerm p₀ 0 1))).mul (hu.pow 2)
  refine mulVec_of_rows (exOp₃ p₀ hxy) exLam₃ ?_ ?_
  · have h00 : ((8 : AnalyticGerm2 p₀) * u ^ 2) • exOp₃ p₀ hxy 0 0 =
        mkOrder2DiffOp p₀ (-(X + Y) * u) 0 ((X + Y) * u)
          (2 * (X ^ 2 + Y ^ 2)) (2 * (X ^ 2 + Y ^ 2)) 0 := by
      rw [exOp₃_zero_zero, smul_mkOrder2DiffOp]; congr 1
      · calc _ = ((8 : AnalyticGerm2 p₀) * (-(1 / 8 : ℂ) • ((X + Y) * w))) * u ^ 2 := by ring
          _ = -(X + Y) * (u ^ 2 * w) := by
            rw [ofNat_mul_rat_smul p₀ 8 (-(1 / 8)) (-1) (by norm_num), map_neg, map_one]; ring
          _ = -(X + Y) * u := by rw [hw1]
      · simp
      · calc _ = ((8 : AnalyticGerm2 p₀) * ((1 / 8 : ℂ) • ((X + Y) * w))) * u ^ 2 := by ring
          _ = (X + Y) * (u ^ 2 * w) := by
            rw [ofNat_mul_rat_smul p₀ 8 (1 / 8) 1 (by norm_num), map_one]; ring
          _ = (X + Y) * u := by rw [hw1]
      · calc _ = ((8 : AnalyticGerm2 p₀) * ((1 / 4 : ℂ) •
              ((expGerm p₀ 2 0 + expGerm p₀ 0 2) * w ^ 2))) * u ^ 2 := by ring
          _ = 2 * (expGerm p₀ 2 0 + expGerm p₀ 0 2) * (u ^ 2 * w ^ 2) := by
            rw [ofNat_mul_rat_smul p₀ 8 (1 / 4) 2 (by norm_num), map_ofNat]; ring
          _ = 2 * (X ^ 2 + Y ^ 2) := by rw [hw2, he20, he02, mul_one]
      · calc _ = ((8 : AnalyticGerm2 p₀) * ((1 / 4 : ℂ) •
              ((expGerm p₀ 2 0 + expGerm p₀ 0 2) * w ^ 2))) * u ^ 2 := by ring
          _ = 2 * (expGerm p₀ 2 0 + expGerm p₀ 0 2) * (u ^ 2 * w ^ 2) := by
            rw [ofNat_mul_rat_smul p₀ 8 (1 / 4) 2 (by norm_num), map_ofNat]; ring
          _ = 2 * (X ^ 2 + Y ^ 2) := by rw [hw2, he20, he02, mul_one]
      · simp
    have h01 : ((8 : AnalyticGerm2 p₀) * u ^ 2) • exOp₃ p₀ hxy 0 1 =
        mkOrder2DiffOp p₀ (-X * Y) (-2 * X * Y) (-X * Y) 0 0 0 := by
      rw [exOp₃_zero_one, smul_mkOrder2DiffOp]; congr 1
      · calc _ = ((8 : AnalyticGerm2 p₀) * (-(1 / 8 : ℂ) • (X * Y * w ^ 2))) * u ^ 2 := by ring
          _ = -X * Y * (u ^ 2 * w ^ 2) := by
            rw [ofNat_mul_rat_smul p₀ 8 (-(1 / 8)) (-1) (by norm_num), map_neg, map_one]; ring
          _ = -X * Y := by rw [hw2, mul_one]
      · calc _ = ((8 : AnalyticGerm2 p₀) * (-(1 / 4 : ℂ) • (X * Y * w ^ 2))) * u ^ 2 := by ring
          _ = -2 * X * Y * (u ^ 2 * w ^ 2) := by
            rw [ofNat_mul_rat_smul p₀ 8 (-(1 / 4)) (-2) (by norm_num), map_neg, map_ofNat]; ring
          _ = -2 * X * Y := by rw [hw2, mul_one]
      · calc _ = ((8 : AnalyticGerm2 p₀) * (-(1 / 8 : ℂ) • (X * Y * w ^ 2))) * u ^ 2 := by ring
          _ = -X * Y * (u ^ 2 * w ^ 2) := by
            rw [ofNat_mul_rat_smul p₀ 8 (-(1 / 8)) (-1) (by norm_num), map_neg, map_one]; ring
          _ = -X * Y := by rw [hw2, mul_one]
      · simp
      · simp
      · simp
    rw [exLam₃_def]
    refine mul_row_cleared_eq hs0 (cleared_row1_eq p₀ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h00 h01
      ((8 : AnalyticGerm2 p₀) * u ^ 2) 2 le_rfl exLam₃Num satisfiesGluingIdN_exLam₃Num
      fun z₁ w₁ z₂ w₂ ↦ ?_)
    have hp := lam3_r1_poly (expGerm p₀ 1 0) (expGerm p₀ 0 1) (algebraMap ℂ _ z₁)
      (algebraMap ℂ _ w₁) (algebraMap ℂ _ z₂) (algebraMap ℂ _ w₂)
    dsimp only at hp ⊢
    rw [hp]; simp only [Nat.sub_self, pow_zero, mul_one, eval_exLam₃Num, map_mul]; ring
  · have h10 : ((8 : AnalyticGerm2 p₀) * (X * Y) * u ^ 2) • exOp₃ p₀ hxy 1 0 =
        mkOrder2DiffOp p₀ (2 * (2 * X * Y + X ^ 2 - Y ^ 2) * u ^ 2) (-8 * X * Y * u ^ 2)
          (2 * (2 * X * Y - X ^ 2 + Y ^ 2) * u ^ 2)
          (-4 * (2 * X ^ 2 * Y + X ^ 3 + 4 * X * Y ^ 2 - Y ^ 3) * u)
          (4 * (4 * X ^ 2 * Y - X ^ 3 + 2 * X * Y ^ 2 + Y ^ 3) * u)
          (8 * X * Y * (X ^ 2 + Y ^ 2 + 4 * X * Y)) := by
      rw [exOp₃_one_zero, smul_mkOrder2DiffOp]; congr 1
      · calc _ = (X * Y) * ((8 : AnalyticGerm2 p₀) * ((1 / 4 : ℂ) •
              ((2 : AnalyticGerm2 p₀) + expGerm p₀ 1 (-1) - expGerm p₀ (-1) 1))) *
              u ^ 2 := by ring
          _ = 2 * (2 * X * Y + X * Y * expGerm p₀ 1 (-1) - X * Y * expGerm p₀ (-1) 1) *
              u ^ 2 := by
            rw [ofNat_mul_rat_smul p₀ 8 (1 / 4) 2 (by norm_num), map_ofNat]; ring
          _ = _ := by rw [he1m1, hem11]
      · ring
      · calc _ = (X * Y) * ((8 : AnalyticGerm2 p₀) * ((1 / 4 : ℂ) •
              ((2 : AnalyticGerm2 p₀) - expGerm p₀ 1 (-1) + expGerm p₀ (-1) 1))) *
              u ^ 2 := by ring
          _ = 2 * (2 * X * Y - X * Y * expGerm p₀ 1 (-1) + X * Y * expGerm p₀ (-1) 1) *
              u ^ 2 := by
            rw [ofNat_mul_rat_smul p₀ 8 (1 / 4) 2 (by norm_num), map_ofNat]; ring
          _ = _ := by rw [he1m1, hem11]
      · calc _ = (X * Y) * ((8 : AnalyticGerm2 p₀) * (-(1 / 2 : ℂ) •
              (((2 : ℂ) • X + expGerm p₀ 2 (-1) + (4 : ℂ) • Y - expGerm p₀ (-1) 2) * w))) *
              u ^ 2 := by ring
          _ = -4 * (2 * X ^ 2 * Y + X * Y * expGerm p₀ 2 (-1) + 4 * X * Y ^ 2 -
              X * Y * expGerm p₀ (-1) 2) * (u ^ 2 * w) := by
            rw [ofNat_mul_rat_smul p₀ 8 (-(1 / 2)) (-4) (by norm_num)]
            simp only [Algebra.smul_def, map_neg, map_ofNat]; ring
          _ = _ := by rw [he2m1, hem12, hw1]
      · calc _ = (X * Y) * ((8 : AnalyticGerm2 p₀) * ((1 / 2 : ℂ) •
              (((4 : ℂ) • X - expGerm p₀ 2 (-1) + (2 : ℂ) • Y + expGerm p₀ (-1) 2) * w))) *
              u ^ 2 := by ring
          _ = 4 * (4 * X ^ 2 * Y - X * Y * expGerm p₀ 2 (-1) + 2 * X * Y ^ 2 +
              X * Y * expGerm p₀ (-1) 2) * (u ^ 2 * w) := by
            rw [ofNat_mul_rat_smul p₀ 8 (1 / 2) 4 (by norm_num)]
            simp only [Algebra.smul_def, map_ofNat]; ring
          _ = _ := by rw [he2m1, hem12, hw1]
      · calc _ = 8 * X * Y * (expGerm p₀ 2 0 + expGerm p₀ 0 2 + (4 : ℂ) • (X * Y)) *
              (u ^ 2 * w ^ 2) := by ring
          _ = 8 * X * Y * (X ^ 2 + Y ^ 2 + 4 * X * Y) := by
            rw [hw2, he20, he02]; simp only [Algebra.smul_def, map_ofNat]; ring
    have h11 : ((8 : AnalyticGerm2 p₀) * (X * Y) * u ^ 2) • exOp₃ p₀ hxy 1 1 =
        mkOrder2DiffOp p₀ ((3 * X - Y) * X * Y * u) (4 * X * Y * u ^ 2)
          ((X - 3 * Y) * X * Y * u) (-12 * X ^ 2 * Y ^ 2) (-12 * X ^ 2 * Y ^ 2) 0 := by
      rw [exOp₃_one_one, smul_mkOrder2DiffOp]; congr 1
      · calc _ = (X * Y) * ((8 : AnalyticGerm2 p₀) *
              ((1 / 8 : ℂ) • (((3 : ℂ) • X - Y) * w))) * u ^ 2 := by ring
          _ = (3 * X - Y) * X * Y * (u ^ 2 * w) := by
            rw [ofNat_mul_rat_smul p₀ 8 (1 / 8) 1 (by norm_num)]
            simp only [map_one, Algebra.smul_def, map_ofNat]; ring
          _ = (3 * X - Y) * X * Y * u := by rw [hw1]
      · calc _ = (X * Y) * ((8 : AnalyticGerm2 p₀) * algebraMap ℂ _ (1 / 2)) * u ^ 2 := by ring
          _ = 4 * X * Y * u ^ 2 := by
            rw [ofNat_mul_rat_alg p₀ 8 (1 / 2) 4 (by norm_num), map_ofNat]; ring
      · calc _ = (X * Y) * ((8 : AnalyticGerm2 p₀) *
              ((1 / 8 : ℂ) • ((X - (3 : ℂ) • Y) * w))) * u ^ 2 := by ring
          _ = (X - 3 * Y) * X * Y * (u ^ 2 * w) := by
            rw [ofNat_mul_rat_smul p₀ 8 (1 / 8) 1 (by norm_num)]
            simp only [map_one, Algebra.smul_def, map_ofNat]; ring
          _ = (X - 3 * Y) * X * Y * u := by rw [hw1]
      · calc _ = (X * Y) * ((8 : AnalyticGerm2 p₀) *
              (-(3 / 2 : ℂ) • (X * Y * w ^ 2))) * u ^ 2 := by ring
          _ = -12 * X ^ 2 * Y ^ 2 * (u ^ 2 * w ^ 2) := by
            rw [ofNat_mul_rat_smul p₀ 8 (-(3 / 2)) (-12) (by norm_num), map_neg, map_ofNat]; ring
          _ = -12 * X ^ 2 * Y ^ 2 := by rw [hw2, mul_one]
      · calc _ = (X * Y) * ((8 : AnalyticGerm2 p₀) *
              (-(3 / 2 : ℂ) • (X * Y * w ^ 2))) * u ^ 2 := by ring
          _ = -12 * X ^ 2 * Y ^ 2 * (u ^ 2 * w ^ 2) := by
            rw [ofNat_mul_rat_smul p₀ 8 (-(3 / 2)) (-12) (by norm_num), map_neg, map_ofNat]; ring
          _ = -12 * X ^ 2 * Y ^ 2 := by rw [hw2, mul_one]
      · simp
    rw [exLam₃_def]
    refine mul_row_cleared_eq hs1 (cleared_row2_eq p₀ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h10 h11
      ((8 : AnalyticGerm2 p₀) * (X * Y) * u ^ 2) 2 le_rfl exLam₃Num satisfiesGluingIdN_exLam₃Num
      fun z₁ w₁ z₂ w₂ ↦ ?_)
    have hp := lam3_r2_poly (expGerm p₀ 1 0) (expGerm p₀ 0 1) (algebraMap ℂ _ z₁)
      (algebraMap ℂ _ w₁) (algebraMap ℂ _ z₂) (algebraMap ℂ _ w₂)
    dsimp only at hp ⊢
    rw [hp]; simp only [Nat.sub_self, pow_zero, mul_one, eval_exLam₃Num, map_mul]; ring

/-- Eigenfunction identity `D(λ₄) *ᵥ ![exPsi₁, exPsi₂] = exLam₄ • ![exPsi₁, exPsi₂]`. -/
theorem exOp₄_mulVec (p₀ : ℂ × ℂ) (hxy : Complex.exp p₀.1 ≠ Complex.exp p₀.2) :
    matrixRingOpMulVec (exOp₄ p₀ hxy) ![exPsi₁ p₀, exPsi₂ p₀] =
      fun i ↦ exLam₄ • ![exPsi₁ p₀, exPsi₂ p₀] i := by
  let X := expGerm p₀ 1 0
  let Y := expGerm p₀ 0 1
  let u := X - Y
  let w := invExpDiff p₀ hxy
  have hw1 := u_sq_mul_w p₀ hxy
  have hw2 := u_sq_mul_w_sq p₀ hxy
  obtain ⟨he20, he02, he22, he31, he13, he40, he04, hem1m1, hem11, he1m1, he2m1, hem12⟩ :=
    expGerm_identities p₀
  have hu : IsUnit u := isUnit_expDiff p₀ hxy
  have hs0 : IsUnit ((4 : AnalyticGerm2 p₀) * u ^ 2) :=
    (isUnit_ofNat_germ p₀ 4).mul (hu.pow 2)
  have hs1 : IsUnit ((4 : AnalyticGerm2 p₀) * (X * Y) * u ^ 2) :=
    ((isUnit_ofNat_germ p₀ 4).mul
      ((isUnit_expGerm p₀ 1 0).mul (isUnit_expGerm p₀ 0 1))).mul (hu.pow 2)
  refine mulVec_of_rows (exOp₄ p₀ hxy) exLam₄ ?_ ?_
  · have h00 : ((4 : AnalyticGerm2 p₀) * u ^ 2) • exOp₄ p₀ hxy 0 0 =
        mkOrder2DiffOp p₀ ((X + 3 * Y) * u) (2 * u ^ 2) (-(3 * X + Y) * u)
          (-2 * (X ^ 2 + 3 * Y ^ 2)) (-2 * (3 * X ^ 2 + Y ^ 2)) (-8 * X * Y) := by
      rw [exOp₄_zero_zero, smul_mkOrder2DiffOp]; congr 1
      · calc _ = ((4 : AnalyticGerm2 p₀) *
              ((1 / 4 : ℂ) • ((X + (3 : ℂ) • Y) * w))) * u ^ 2 := by ring
          _ = (X + 3 * Y) * (u ^ 2 * w) := by
            rw [ofNat_mul_rat_smul p₀ 4 (1 / 4) 1 (by norm_num)]
            simp only [map_one, Algebra.smul_def, map_ofNat]; ring
          _ = (X + 3 * Y) * u := by rw [hw1]
      · calc _ = ((4 : AnalyticGerm2 p₀) * algebraMap ℂ _ (1 / 2)) * u ^ 2 := by ring
          _ = 2 * u ^ 2 := by
            rw [ofNat_mul_rat_alg p₀ 4 (1 / 2) 2 (by norm_num), map_ofNat]
      · calc _ = ((4 : AnalyticGerm2 p₀) *
              (-(1 / 4 : ℂ) • (((3 : ℂ) • X + Y) * w))) * u ^ 2 := by ring
          _ = -(3 * X + Y) * (u ^ 2 * w) := by
            rw [ofNat_mul_rat_smul p₀ 4 (-(1 / 4)) (-1) (by norm_num)]
            simp only [map_neg, map_one, Algebra.smul_def, map_ofNat]; ring
          _ = -(3 * X + Y) * u := by rw [hw1]
      · calc _ = ((4 : AnalyticGerm2 p₀) *
              (-(1 / 2 : ℂ) • ((expGerm p₀ 2 0 + (3 : ℂ) • expGerm p₀ 0 2) * w ^ 2))) *
              u ^ 2 := by ring
          _ = -2 * (expGerm p₀ 2 0 + 3 * expGerm p₀ 0 2) * (u ^ 2 * w ^ 2) := by
            rw [ofNat_mul_rat_smul p₀ 4 (-(1 / 2)) (-2) (by norm_num)]
            simp only [Algebra.smul_def, map_neg, map_ofNat]; ring
          _ = -2 * (X ^ 2 + 3 * Y ^ 2) := by rw [hw2, he20, he02, mul_one]
      · calc _ = ((4 : AnalyticGerm2 p₀) *
              (-(1 / 2 : ℂ) • (((3 : ℂ) • expGerm p₀ 2 0 + expGerm p₀ 0 2) * w ^ 2))) *
              u ^ 2 := by ring
          _ = -2 * (3 * expGerm p₀ 2 0 + expGerm p₀ 0 2) * (u ^ 2 * w ^ 2) := by
            rw [ofNat_mul_rat_smul p₀ 4 (-(1 / 2)) (-2) (by norm_num)]
            simp only [Algebra.smul_def, map_neg, map_ofNat]; ring
          _ = -2 * (3 * X ^ 2 + Y ^ 2) := by rw [hw2, he20, he02, mul_one]
      · calc _ = ((4 : AnalyticGerm2 p₀) * (-(2 : ℂ) • (X * Y * w ^ 2))) * u ^ 2 := by ring
          _ = -8 * X * Y * (u ^ 2 * w ^ 2) := by
            rw [ofNat_mul_rat_smul p₀ 4 (-2) (-8) (by norm_num), map_neg, map_ofNat]; ring
          _ = -8 * X * Y := by rw [hw2, mul_one]
    have h01 : ((4 : AnalyticGerm2 p₀) * u ^ 2) • exOp₄ p₀ hxy 0 1 =
        mkOrder2DiffOp p₀ (2 * X * Y) (4 * X * Y) (2 * X * Y) (2 * X * Y) (2 * X * Y) 0 := by
      rw [exOp₄_zero_one, smul_mkOrder2DiffOp]; congr 1
      · calc _ = ((4 : AnalyticGerm2 p₀) * ((1 / 2 : ℂ) • (X * Y * w ^ 2))) * u ^ 2 := by ring
          _ = 2 * X * Y * (u ^ 2 * w ^ 2) := by
            rw [ofNat_mul_rat_smul p₀ 4 (1 / 2) 2 (by norm_num), map_ofNat]; ring
          _ = 2 * X * Y := by rw [hw2, mul_one]
      · calc _ = 4 * X * Y * (u ^ 2 * w ^ 2) := by ring
          _ = 4 * X * Y := by rw [hw2, mul_one]
      · calc _ = ((4 : AnalyticGerm2 p₀) * ((1 / 2 : ℂ) • (X * Y * w ^ 2))) * u ^ 2 := by ring
          _ = 2 * X * Y * (u ^ 2 * w ^ 2) := by
            rw [ofNat_mul_rat_smul p₀ 4 (1 / 2) 2 (by norm_num), map_ofNat]; ring
          _ = 2 * X * Y := by rw [hw2, mul_one]
      · calc _ = ((4 : AnalyticGerm2 p₀) * ((1 / 2 : ℂ) • (X * Y * w ^ 2))) * u ^ 2 := by ring
          _ = 2 * X * Y * (u ^ 2 * w ^ 2) := by
            rw [ofNat_mul_rat_smul p₀ 4 (1 / 2) 2 (by norm_num), map_ofNat]; ring
          _ = 2 * X * Y := by rw [hw2, mul_one]
      · calc _ = ((4 : AnalyticGerm2 p₀) * ((1 / 2 : ℂ) • (X * Y * w ^ 2))) * u ^ 2 := by ring
          _ = 2 * X * Y * (u ^ 2 * w ^ 2) := by
            rw [ofNat_mul_rat_smul p₀ 4 (1 / 2) 2 (by norm_num), map_ofNat]; ring
          _ = 2 * X * Y := by rw [hw2, mul_one]
      · simp
    rw [exLam₄_def]
    refine mul_row_cleared_eq hs0 (cleared_row1_eq p₀ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h00 h01
      ((4 : AnalyticGerm2 p₀) * u ^ 2) 2 le_rfl exLam₄Num satisfiesGluingIdN_exLam₄Num
      fun z₁ w₁ z₂ w₂ ↦ ?_)
    have hp := lam4_r1_poly (expGerm p₀ 1 0) (expGerm p₀ 0 1) (algebraMap ℂ _ z₁)
      (algebraMap ℂ _ w₁) (algebraMap ℂ _ z₂) (algebraMap ℂ _ w₂)
    dsimp only at hp ⊢
    rw [hp]
    simp only [Nat.sub_self, pow_zero, mul_one, eval_exLam₄Num, map_add, map_mul, map_pow]
    ring
  · have h10 : ((4 : AnalyticGerm2 p₀) * (X * Y) * u ^ 2) • exOp₄ p₀ hxy 1 0 =
        mkOrder2DiffOp p₀ (4 * (Y ^ 2 - X ^ 2 - 2 * X * Y) * u ^ 2) (16 * X * Y * u ^ 2)
          (4 * (X ^ 2 - Y ^ 2 - 2 * X * Y) * u ^ 2)
          (4 * (5 * X ^ 2 * Y + X ^ 3 + 9 * X * Y ^ 2 - 3 * Y ^ 3) * u)
          (-4 * (9 * X ^ 2 * Y - 3 * X ^ 3 + 5 * X * Y ^ 2 + Y ^ 3) * u)
          (8 * (X ^ 4 + Y ^ 4 - 6 * X ^ 2 * Y ^ 2 - 4 * X ^ 3 * Y - 4 * X * Y ^ 3)) := by
      rw [exOp₄_one_zero, smul_mkOrder2DiffOp]; congr 1
      · calc _ = 4 * (X * Y * expGerm p₀ (-1) 1 - X * Y * expGerm p₀ 1 (-1) - 2 * X * Y) *
              u ^ 2 := by ring
          _ = _ := by rw [hem11, he1m1]
      · ring
      · calc _ = 4 * (X * Y * expGerm p₀ 1 (-1) - X * Y * expGerm p₀ (-1) 1 - 2 * X * Y) *
              u ^ 2 := by ring
          _ = _ := by rw [he1m1, hem11]
      · calc _ = 4 * (5 * X ^ 2 * Y + X * Y * expGerm p₀ 2 (-1) + 9 * X * Y ^ 2 -
              3 * (X * Y * expGerm p₀ (-1) 2)) * (u ^ 2 * w) := by
                simp only [Algebra.smul_def, map_ofNat]; ring
          _ = _ := by rw [he2m1, hem12, hw1]
      · calc _ = -4 * (9 * X ^ 2 * Y - 3 * (X * Y * expGerm p₀ 2 (-1)) + 5 * X * Y ^ 2 +
              X * Y * expGerm p₀ (-1) 2) * (u ^ 2 * w) := by
                simp only [Algebra.smul_def, map_ofNat]; ring
          _ = _ := by rw [he2m1, hem12, hw1]
      · calc _ = 8 * (X * Y * expGerm p₀ (-1) (-1)) * (expGerm p₀ 4 0 + expGerm p₀ 0 4 -
              (6 : ℂ) • expGerm p₀ 2 2 - (4 : ℂ) • expGerm p₀ 3 1 -
              (4 : ℂ) • expGerm p₀ 1 3) * (u ^ 2 * w ^ 2) := by
                simp only [Algebra.smul_def, map_ofNat]; ring
          _ = _ := by
            rw [hem1m1, hw2, he40, he04, he22, he31, he13]
            simp only [Algebra.smul_def, map_ofNat]; ring
    have h11 : ((4 : AnalyticGerm2 p₀) * (X * Y) * u ^ 2) • exOp₄ p₀ hxy 1 1 =
        mkOrder2DiffOp p₀ (-(7 * X - 3 * Y) * X * Y * u) (-6 * X * Y * u ^ 2)
          (-(3 * X - 7 * Y) * X * Y * u)
          (-2 * X * Y * (X ^ 2 + 3 * Y ^ 2 - 16 * X * Y))
          (-2 * X * Y * (3 * X ^ 2 + Y ^ 2 - 16 * X * Y)) 0 := by
      rw [exOp₄_one_one, smul_mkOrder2DiffOp]; congr 1
      · calc _ = (X * Y) * ((4 : AnalyticGerm2 p₀) *
              (-(1 / 4 : ℂ) • (((7 : ℂ) • X - (3 : ℂ) • Y) * w))) * u ^ 2 := by ring
          _ = -(7 * X - 3 * Y) * X * Y * (u ^ 2 * w) := by
            rw [ofNat_mul_rat_smul p₀ 4 (-(1 / 4)) (-1) (by norm_num)]
            simp only [map_neg, map_one, Algebra.smul_def, map_ofNat]; ring
          _ = -(7 * X - 3 * Y) * X * Y * u := by rw [hw1]
      · calc _ = (X * Y) * ((4 : AnalyticGerm2 p₀) * algebraMap ℂ _ (-3 / 2)) * u ^ 2 := by ring
          _ = -6 * X * Y * u ^ 2 := by
            rw [ofNat_mul_rat_alg p₀ 4 (-3 / 2) (-6) (by norm_num), map_neg, map_ofNat]; ring
      · calc _ = (X * Y) * ((4 : AnalyticGerm2 p₀) *
              (-(1 / 4 : ℂ) • (((3 : ℂ) • X - (7 : ℂ) • Y) * w))) * u ^ 2 := by ring
          _ = -(3 * X - 7 * Y) * X * Y * (u ^ 2 * w) := by
            rw [ofNat_mul_rat_smul p₀ 4 (-(1 / 4)) (-1) (by norm_num)]
            simp only [map_neg, map_one, Algebra.smul_def, map_ofNat]; ring
          _ = -(3 * X - 7 * Y) * X * Y * u := by rw [hw1]
      · calc _ = (X * Y) * ((4 : AnalyticGerm2 p₀) * (-(1 / 2 : ℂ) • ((expGerm p₀ 2 0 +
              (3 : ℂ) • expGerm p₀ 0 2 - (16 : ℂ) • (X * Y)) * w ^ 2))) * u ^ 2 := by ring
          _ = -2 * X * Y * (expGerm p₀ 2 0 + 3 * expGerm p₀ 0 2 - 16 * (X * Y)) *
              (u ^ 2 * w ^ 2) := by
            rw [ofNat_mul_rat_smul p₀ 4 (-(1 / 2)) (-2) (by norm_num)]
            simp only [Algebra.smul_def, map_neg, map_ofNat]; ring
          _ = -2 * X * Y * (X ^ 2 + 3 * Y ^ 2 - 16 * X * Y) := by
            rw [hw2, he20, he02]; ring
      · calc _ = (X * Y) * ((4 : AnalyticGerm2 p₀) * (-(1 / 2 : ℂ) • (((3 : ℂ) •
              expGerm p₀ 2 0 + expGerm p₀ 0 2 - (16 : ℂ) • (X * Y)) * w ^ 2))) * u ^ 2 := by ring
          _ = -2 * X * Y * (3 * expGerm p₀ 2 0 + expGerm p₀ 0 2 - 16 * (X * Y)) *
              (u ^ 2 * w ^ 2) := by
            rw [ofNat_mul_rat_smul p₀ 4 (-(1 / 2)) (-2) (by norm_num)]
            simp only [Algebra.smul_def, map_neg, map_ofNat]; ring
          _ = -2 * X * Y * (3 * X ^ 2 + Y ^ 2 - 16 * X * Y) := by
            rw [hw2, he20, he02]; ring
      · simp
    rw [exLam₄_def]
    refine mul_row_cleared_eq hs1 (cleared_row2_eq p₀ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h10 h11
      ((4 : AnalyticGerm2 p₀) * (X * Y) * u ^ 2) 2 le_rfl exLam₄Num satisfiesGluingIdN_exLam₄Num
      fun z₁ w₁ z₂ w₂ ↦ ?_)
    have hp := lam4_r2_poly (expGerm p₀ 1 0) (expGerm p₀ 0 1) (algebraMap ℂ _ z₁)
      (algebraMap ℂ _ w₁) (algebraMap ℂ _ z₂) (algebraMap ℂ _ w₂)
    dsimp only at hp ⊢
    rw [hp]
    simp only [Nat.sub_self, pow_zero, mul_one, eval_exLam₄Num, map_add, map_mul, map_pow]
    ring

/-! ### Identification with `exBaEigenOpAlgHom`, Commutativity, and Non-Vacuity -/

/-- `exOp₁ p₀` equals `exBaEigenOpAlgHom p₀ hxy exLam₁`. -/
theorem exOp₁_eq_exBaEigenOpAlgHom (p₀ : ℂ × ℂ) (hxy : Complex.exp p₀.1 ≠ Complex.exp p₀.2) :
    exOp₁ p₀ = exBaEigenOpAlgHom p₀ hxy exLam₁ :=
  exBaEigenOpAlgHom_unique p₀ hxy exLam₁ (exOp₁ p₀) (exOp₁_mulVec p₀)

/-- `exOp₂ p₀ hxy` equals `exBaEigenOpAlgHom p₀ hxy exLam₂`. -/
theorem exOp₂_eq_exBaEigenOpAlgHom (p₀ : ℂ × ℂ) (hxy : Complex.exp p₀.1 ≠ Complex.exp p₀.2) :
    exOp₂ p₀ hxy = exBaEigenOpAlgHom p₀ hxy exLam₂ :=
  exBaEigenOpAlgHom_unique p₀ hxy exLam₂ (exOp₂ p₀ hxy) (exOp₂_mulVec p₀ hxy)

/-- `exOp₃ p₀ hxy` equals `exBaEigenOpAlgHom p₀ hxy exLam₃`. -/
theorem exOp₃_eq_exBaEigenOpAlgHom (p₀ : ℂ × ℂ) (hxy : Complex.exp p₀.1 ≠ Complex.exp p₀.2) :
    exOp₃ p₀ hxy = exBaEigenOpAlgHom p₀ hxy exLam₃ :=
  exBaEigenOpAlgHom_unique p₀ hxy exLam₃ (exOp₃ p₀ hxy) (exOp₃_mulVec p₀ hxy)

/-- `exOp₄ p₀ hxy` equals `exBaEigenOpAlgHom p₀ hxy exLam₄`. -/
theorem exOp₄_eq_exBaEigenOpAlgHom (p₀ : ℂ × ℂ) (hxy : Complex.exp p₀.1 ≠ Complex.exp p₀.2) :
    exOp₄ p₀ hxy = exBaEigenOpAlgHom p₀ hxy exLam₄ :=
  exBaEigenOpAlgHom_unique p₀ hxy exLam₄ (exOp₄ p₀ hxy) (exOp₄_mulVec p₀ hxy)

/-- The four explicit commuting matrix differential operators `(D(λ₁), D(λ₂), D(λ₃), D(λ₄))`. -/
def exOpFamily (p₀ : ℂ × ℂ) (hxy : Complex.exp p₀.1 ≠ Complex.exp p₀.2) :
    Fin 4 → MatrixDiffOp2 p₀ :=
  ![exOp₁ p₀, exOp₂ p₀ hxy, exOp₃ p₀ hxy, exOp₄ p₀ hxy]

/-- The four meromorphic eigenvalues `(λ₁, λ₂, λ₃, λ₄)` in `MeromorphicGammaRing`. -/
def exLamFamily : Fin 4 →
    MeromorphicGammaRing stdVec1 stdVec2 exF 1 satisfiesGluingId1_exF exF_ne_zero :=
  ![exLam₁, exLam₂, exLam₃, exLam₄]

private lemma exOpFamily_eq (p₀ : ℂ × ℂ) (hxy : Complex.exp p₀.1 ≠ Complex.exp p₀.2)
    (i : Fin 4) :
    exOpFamily p₀ hxy i = exBaEigenOpAlgHom p₀ hxy (exLamFamily i) := by
  fin_cases i
  · exact exOp₁_eq_exBaEigenOpAlgHom p₀ hxy
  · exact exOp₂_eq_exBaEigenOpAlgHom p₀ hxy
  · exact exOp₃_eq_exBaEigenOpAlgHom p₀ hxy
  · exact exOp₄_eq_exBaEigenOpAlgHom p₀ hxy

/-- Pairwise commutativity `[D(λᵢ), D(λⱼ)] = 0` for all `i, j : Fin 4` whenever
`Complex.exp p₀.1 ≠ Complex.exp p₀.2`. -/
theorem exOp_commute (p₀ : ℂ × ℂ) (hxy : Complex.exp p₀.1 ≠ Complex.exp p₀.2) (i j : Fin 4) :
    exOpFamily p₀ hxy i * exOpFamily p₀ hxy j = exOpFamily p₀ hxy j * exOpFamily p₀ hxy i := by
  rw [exOpFamily_eq p₀ hxy i, exOpFamily_eq p₀ hxy j]
  exact exBaEigenOpAlgHom_commute p₀ hxy _ _

/-- Non-vacuity witness at `p₀ = (Complex.log 2, 0)`: all Section 3.2 hypotheses hold,
`exBaEigenOpAlgHom` is injective, the four operators satisfy `D(λᵢ) ψ = λᵢ ψ`, and all six
pairs commute. -/
theorem nonvacuous_explicitExample_log2 :
    let p₀ : ℂ × ℂ := (Complex.log 2, 0)
    ∃ hxy : Complex.exp p₀.1 ≠ Complex.exp p₀.2,
      Function.Injective (exBaEigenOpAlgHom p₀ hxy) ∧
        (∀ i : Fin 4, matrixRingOpMulVec (exOpFamily p₀ hxy i) ![exPsi₁ p₀, exPsi₂ p₀] =
          fun k ↦ exLamFamily i • ![exPsi₁ p₀, exPsi₂ p₀] k) ∧
        (∀ i j : Fin 4, exOpFamily p₀ hxy i * exOpFamily p₀ hxy j =
          exOpFamily p₀ hxy j * exOpFamily p₀ hxy i) := by
  intro p₀
  have hxy : Complex.exp p₀.1 ≠ Complex.exp p₀.2 := by
    dsimp only [p₀]
    rw [Complex.exp_log (by norm_num), Complex.exp_zero]
    norm_num
  refine ⟨hxy, exBaEigenOpAlgHom_injective p₀ hxy, fun i ↦ ?_, fun i j ↦ exOp_commute p₀ hxy i j⟩
  rw [exOpFamily_eq p₀ hxy i]
  exact exBaEigenOpAlgHom_mulVec p₀ hxy _

end

end Papers.arxiv_0804_0117
