module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. E. Mironov, "On a Commutative Ring of
   Two Variable Differential Operators with Matrix Coefficients", arXiv:0804.0117 (v1),
   https://arxiv.org/abs/0804.0117. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Papers.arxiv_0804_0117.ExplicitEmbedding

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Explicit Commuting Matrix Differential Operators (§3.2, Part I)

This module defines the four commuting `2 × 2` matrix differential operators from Section 3.2
(`main.tex:776–856`) of A. E. Mironov, *On a Commutative Ring of Two Variable Differential Operators
with Matrix Coefficients* (`arXiv:0804.0117v1`), proves the global division-free cleared action
relation for `exLam₂ • exPsi₁ p₀`, and verifies the eigenfunction equations for `D(λ₁)` and
`D(λ₂)`:

* `op2_00_cleared`, `op2_01_cleared`, and `op2_row0_cleared_mulVec`: global division-free cleared
  relation for `exLam₂ • exPsi₁ p₀` valid at all `p₀ : ℂ × ℂ` (including `(0, 0)`);
* `exOp₁`, `exOp₂`, `exOp₃`, `exOp₄`: the four commuting `2 × 2` matrix differential operators
  `D(λ₁), D(λ₂), D(λ₃), D(λ₄)` (incorporating the repaired coefficients in `[D(λ₂)]₂₂`,
  `[D(λ₃)]₁₂`, and `[D(λ₄)]₂₁`);
* `exOp₁_mulVec`, `exOp₂_mulVec`: eigenfunction equations for `D(λ₁)` and `D(λ₂)`.

The eigenfunction equations for `D(λ₃)` and `D(λ₄)`, identification with `exBaEigenOpAlgHom`, and
pairwise commutativity are proved in `ExplicitCommutingOps.lean`. All results use standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_0804_0117

noncomputable section

/-! ### Cleared Polynomial Identities for `exLam₁` and `exLam₂` (`[CommRing R]`) -/

private lemma clearedActionPoly_mul_const {R : Type*} [CommRing R] (c X Y z₁ w₁ z₂ w₂ : R)
    (a₂₀ a₁₁ a₀₂ a₁₀ a₀₁ a₀₀ b₂₀ b₁₁ b₀₂ b₁₀ b₀₁ b₀₀ : R) :
    c * clearedActionPoly X Y z₁ w₁ z₂ w₂ a₂₀ a₁₁ a₀₂ a₁₀ a₀₁ a₀₀ b₂₀ b₁₁ b₀₂ b₁₀ b₀₁ b₀₀ =
      clearedActionPoly X Y z₁ w₁ z₂ w₂ (c * a₂₀) (c * a₁₁) (c * a₀₂) (c * a₁₀) (c * a₀₁)
        (c * a₀₀) (c * b₂₀) (c * b₁₁) (c * b₀₂) (c * b₁₀) (c * b₀₁) (c * b₀₀) := by
  simp only [clearedActionPoly_def, clearedSymbol_def]; ring

private lemma lam1_poly {R : Type*} [CommRing R] (X Y z₁ w₁ z₂ w₂ : R) :
    clearedActionPoly X Y z₁ w₁ z₂ w₂ 0 0 0 1 1 0 0 0 0 0 0 0 =
      4 * (X * Y * (w₁ * z₂) * ((w₁ * z₂) * (z₁ * z₂ + z₁ * w₂ + w₁ * w₂))) ∧
    clearedActionPoly X Y z₁ w₁ z₂ w₂ 0 0 0 0 0 0 0 0 0 1 1 0 =
      4 * ((z₁ * z₂ * Y ^ 2 + z₁ * w₂ * (X * Y) + w₁ * w₂ * X ^ 2) *
        ((w₁ * z₂) * (z₁ * z₂ + z₁ * w₂ + w₁ * w₂))) := by
  constructor <;> · simp only [clearedActionPoly_def, clearedSymbol_def]; ring

private lemma lam2_r1_poly {R : Type*} [CommRing R] (X Y z₁ w₁ z₂ w₂ : R) :
    let u := X - Y
    clearedActionPoly X Y z₁ w₁ z₂ w₂
        (2 * X * u) 0 (-2 * X * u) (-4 * X * Y) (-4 * X * Y) 0
        (X * Y) (2 * X * Y) (X * Y) 0 0 0 =
      16 * u ^ 2 * (X * Y * (w₁ * z₂) * (z₁ * w₁ * z₂ ^ 2)) := by
  simp only [clearedActionPoly_def, clearedSymbol_def]; ring

private lemma lam2_r2_poly {R : Type*} [CommRing R] (X Y z₁ w₁ z₂ w₂ : R) :
    let u := X - Y
    clearedActionPoly X Y z₁ w₁ z₂ w₂
        (2 * (Y ^ 2 - X ^ 2 - 2 * X * Y) * u ^ 2) (8 * X * Y * u ^ 2)
        (2 * (X ^ 2 - Y ^ 2 - 2 * X * Y) * u ^ 2)
        (4 * (X ^ 2 * Y + X ^ 3 + 5 * X * Y ^ 2 - Y ^ 3) * u)
        (-4 * (3 * X ^ 2 * Y - X ^ 3 + 3 * X * Y ^ 2 + Y ^ 3) * u)
        (-16 * X * Y ^ 2 * (2 * X + Y))
        (-2 * X ^ 2 * Y * u) (-4 * X * Y * u ^ 2) (-2 * X * Y * (X - 2 * Y) * u)
        (4 * X * Y ^ 2 * (2 * X + Y)) (4 * X * Y ^ 2 * (2 * X + Y)) 0 =
      16 * X * Y * u ^ 2 * ((z₁ * z₂ * Y ^ 2 + z₁ * w₂ * (X * Y) + w₁ * w₂ * X ^ 2) *
        (z₁ * w₁ * z₂ ^ 2)) := by
  simp only [clearedActionPoly_def, clearedSymbol_def]; ring

/-! ### Global Cleared Identity for `exLam₂ • exPsi₁ p₀` -/

/-- Cleared `(1, 1)` entry of `(e^x - e^y)^2 D(λ₂)` defined for all `p₀ : ℂ × ℂ`. -/
def op2_00_cleared (p₀ : ℂ × ℂ) : DiffOp2 p₀ :=
  let X := expGerm p₀ 1 0
  let u := X - expGerm p₀ 0 1
  let XY := X * expGerm p₀ 0 1
  mkOrder2DiffOp p₀ ((1 / 8 : ℂ) • (X * u)) 0 (-(1 / 8 : ℂ) • (X * u))
    (-(1 / 4 : ℂ) • XY) (-(1 / 4 : ℂ) • XY) 0

/-- Cleared `(1, 2)` entry of `(e^x - e^y)^2 D(λ₂)` defined for all `p₀ : ℂ × ℂ`. -/
def op2_01_cleared (p₀ : ℂ × ℂ) : DiffOp2 p₀ :=
  let XY := expGerm p₀ 1 0 * expGerm p₀ 0 1
  mkOrder2DiffOp p₀ ((1 / 16 : ℂ) • XY) ((1 / 8 : ℂ) • XY) ((1 / 16 : ℂ) • XY) 0 0 0

theorem op2_00_cleared_def (p₀ : ℂ × ℂ) :
    op2_00_cleared p₀ =
      mkOrder2DiffOp p₀ ((1 / 8 : ℂ) • (expGerm p₀ 1 0 * (expGerm p₀ 1 0 - expGerm p₀ 0 1))) 0
        (-(1 / 8 : ℂ) • (expGerm p₀ 1 0 * (expGerm p₀ 1 0 - expGerm p₀ 0 1)))
        (-(1 / 4 : ℂ) • (expGerm p₀ 1 0 * expGerm p₀ 0 1))
        (-(1 / 4 : ℂ) • (expGerm p₀ 1 0 * expGerm p₀ 0 1)) 0 :=
  (rfl)

theorem op2_01_cleared_def (p₀ : ℂ × ℂ) :
    op2_01_cleared p₀ =
      mkOrder2DiffOp p₀ ((1 / 16 : ℂ) • (expGerm p₀ 1 0 * expGerm p₀ 0 1))
        ((1 / 8 : ℂ) • (expGerm p₀ 1 0 * expGerm p₀ 0 1))
        ((1 / 16 : ℂ) • (expGerm p₀ 1 0 * expGerm p₀ 0 1)) 0 0 0 :=
  (rfl)

/-- Helper: multiplying a scalar-multiplied germ by an `OfNat` literal clears rational factors. -/
theorem ofNat_mul_rat_smul (p₀ : ℂ × ℂ) (n : ℕ) [n.AtLeastTwo] (q r : ℂ)
    (h : (OfNat.ofNat n : ℂ) * q = r) (a : AnalyticGerm2 p₀) :
    (OfNat.ofNat n : AnalyticGerm2 p₀) * (q • a) = algebraMap ℂ (AnalyticGerm2 p₀) r * a := by
  rw [Algebra.smul_def, ← mul_assoc, ← map_ofNat (algebraMap ℂ (AnalyticGerm2 p₀)) n,
    ← map_mul, h]

/-- Helper: multiplying an embedded scalar by an `OfNat` literal clears rational factors. -/
theorem ofNat_mul_rat_alg (p₀ : ℂ × ℂ) (n : ℕ) [n.AtLeastTwo] (q r : ℂ)
    (h : (OfNat.ofNat n : ℂ) * q = r) :
    (OfNat.ofNat n : AnalyticGerm2 p₀) * algebraMap ℂ (AnalyticGerm2 p₀) q =
      algebraMap ℂ (AnalyticGerm2 p₀) r := by
  rw [← map_ofNat (algebraMap ℂ (AnalyticGerm2 p₀)) n, ← map_mul, h]

/-- Nonzero natural constants (`n ≥ 2`) are units in `AnalyticGerm2 p₀`. -/
theorem isUnit_ofNat_germ (p₀ : ℂ × ℂ) (n : ℕ) [hn : n.AtLeastTwo] :
    IsUnit (OfNat.ofNat n : AnalyticGerm2 p₀) := by
  rw [isUnit_germ_iff, map_ofNat, ← Nat.cast_ofNat]
  exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt (lt_trans Nat.zero_lt_one hn.prop))

/-- Global cleared identity valid at every `p₀ : ℂ × ℂ` (including `(0, 0)`):
`op2_00_cleared p₀ • exPsi₁ p₀ + op2_01_cleared p₀ • exPsi₂ p₀ = u^2 • (exLam₂ • exPsi₁ p₀)`. -/
theorem op2_row0_cleared_mulVec (p₀ : ℂ × ℂ) :
    op2_00_cleared p₀ • exPsi₁ p₀ + op2_01_cleared p₀ • exPsi₂ p₀ =
      ((expGerm p₀ 1 0 - expGerm p₀ 0 1) ^ 2) • (exLam₂ • exPsi₁ p₀) := by
  rw [exLam₂_def]
  refine cleared_row1_eq p₀ (op2_00_cleared p₀) (op2_01_cleared p₀) _ _ _ _ _ _ _ _ _ _ _ _
    (op2_00_cleared_def p₀) (op2_01_cleared_def p₀) ((expGerm p₀ 1 0 - expGerm p₀ 0 1) ^ 2)
    2 le_rfl exLam₂Num satisfiesGluingIdN_exLam₂Num fun z₁ w₁ z₂ w₂ ↦ ?_
  have h16 := lam2_r1_poly (expGerm p₀ 1 0) (expGerm p₀ 0 1)
    (algebraMap ℂ _ z₁) (algebraMap ℂ _ w₁) (algebraMap ℂ _ z₂) (algebraMap ℂ _ w₂)
  apply mul_left_cancel₀ (isUnit_ofNat_germ p₀ 16).ne_zero
  rw [clearedActionPoly_mul_const]
  have ha1 : (16 : AnalyticGerm2 p₀) *
      ((1 / 8 : ℂ) • (expGerm p₀ 1 0 * (expGerm p₀ 1 0 - expGerm p₀ 0 1))) =
      2 * expGerm p₀ 1 0 * (expGerm p₀ 1 0 - expGerm p₀ 0 1) := by
    rw [ofNat_mul_rat_smul p₀ 16 (1 / 8) 2 (by norm_num), map_ofNat]; ring
  have ha2 : (16 : AnalyticGerm2 p₀) *
      (-(1 / 8 : ℂ) • (expGerm p₀ 1 0 * (expGerm p₀ 1 0 - expGerm p₀ 0 1))) =
      -2 * expGerm p₀ 1 0 * (expGerm p₀ 1 0 - expGerm p₀ 0 1) := by
    rw [ofNat_mul_rat_smul p₀ 16 (-(1 / 8)) (-2) (by norm_num), map_neg, map_ofNat]; ring
  have ha3 : (16 : AnalyticGerm2 p₀) * (-(1 / 4 : ℂ) • (expGerm p₀ 1 0 * expGerm p₀ 0 1)) =
      -4 * expGerm p₀ 1 0 * expGerm p₀ 0 1 := by
    rw [ofNat_mul_rat_smul p₀ 16 (-(1 / 4)) (-4) (by norm_num), map_neg, map_ofNat]; ring
  have hb1 : (16 : AnalyticGerm2 p₀) * ((1 / 16 : ℂ) • (expGerm p₀ 1 0 * expGerm p₀ 0 1)) =
      expGerm p₀ 1 0 * expGerm p₀ 0 1 := by
    rw [ofNat_mul_rat_smul p₀ 16 (1 / 16) 1 (by norm_num), map_one, one_mul]
  have hb2 : (16 : AnalyticGerm2 p₀) * ((1 / 8 : ℂ) • (expGerm p₀ 1 0 * expGerm p₀ 0 1)) =
      2 * expGerm p₀ 1 0 * expGerm p₀ 0 1 := by
    rw [ofNat_mul_rat_smul p₀ 16 (1 / 8) 2 (by norm_num), map_ofNat]; ring
  rw [ha1, ha2, ha3, hb1, hb2, mul_zero]
  dsimp only at h16 ⊢
  rw [h16]
  simp only [Nat.sub_self, pow_zero, mul_one, eval_exLam₂Num, map_mul, map_pow]
  ring

/-! ### Explicit Operators `exOp₁, exOp₂, exOp₃, exOp₄` (`main.tex:779–856`) -/

/-- Explicit commuting matrix differential operator `D(λ₁)` (`main.tex:779–785`). -/
def exOp₁ (p₀ : ℂ × ℂ) : MatrixDiffOp2 p₀ :=
  let c := algebraMap ℂ (AnalyticGerm2 p₀) (1 / 4)
  !![mkOrder2DiffOp p₀ 0 0 0 c c 0, 0; 0, mkOrder2DiffOp p₀ 0 0 0 c c 0]

theorem exOp₁_def (p₀ : ℂ × ℂ) :
    exOp₁ p₀ =
      !![mkOrder2DiffOp p₀ 0 0 0 (algebraMap ℂ (AnalyticGerm2 p₀) (1 / 4))
          (algebraMap ℂ (AnalyticGerm2 p₀) (1 / 4)) 0, 0;
         0, mkOrder2DiffOp p₀ 0 0 0 (algebraMap ℂ (AnalyticGerm2 p₀) (1 / 4))
          (algebraMap ℂ (AnalyticGerm2 p₀) (1 / 4)) 0] :=
  (rfl)

@[simp] theorem exOp₁_zero_zero (p₀ : ℂ × ℂ) :
    exOp₁ p₀ 0 0 = mkOrder2DiffOp p₀ 0 0 0 (algebraMap ℂ (AnalyticGerm2 p₀) (1 / 4))
      (algebraMap ℂ (AnalyticGerm2 p₀) (1 / 4)) 0 := (rfl)
@[simp] theorem exOp₁_zero_one (p₀ : ℂ × ℂ) : exOp₁ p₀ 0 1 = 0 := (rfl)
@[simp] theorem exOp₁_one_zero (p₀ : ℂ × ℂ) : exOp₁ p₀ 1 0 = 0 := (rfl)
@[simp] theorem exOp₁_one_one (p₀ : ℂ × ℂ) :
    exOp₁ p₀ 1 1 = mkOrder2DiffOp p₀ 0 0 0 (algebraMap ℂ (AnalyticGerm2 p₀) (1 / 4))
      (algebraMap ℂ (AnalyticGerm2 p₀) (1 / 4)) 0 := (rfl)

/-- Explicit commuting matrix differential operator `D(λ₂)` (`main.tex:787–806`), with repaired
denominator `4` in the `(∂_x + ∂_y)` term of `[D(λ₂)]₂₂`. -/
def exOp₂ (p₀ : ℂ × ℂ) (hxy : Complex.exp p₀.1 ≠ Complex.exp p₀.2) : MatrixDiffOp2 p₀ :=
  let X := expGerm p₀ 1 0
  let Y := expGerm p₀ 0 1
  let w := invExpDiff p₀ hxy
  !![mkOrder2DiffOp p₀ ((1 / 8 : ℂ) • (X * w)) 0 (-(1 / 8 : ℂ) • (X * w))
      (-(1 / 4 : ℂ) • (X * Y * w ^ 2)) (-(1 / 4 : ℂ) • (X * Y * w ^ 2)) 0,
    mkOrder2DiffOp p₀ ((1 / 16 : ℂ) • (X * Y * w ^ 2)) ((1 / 8 : ℂ) • (X * Y * w ^ 2))
      ((1 / 16 : ℂ) • (X * Y * w ^ 2)) 0 0 0;
    mkOrder2DiffOp p₀ ((1 / 8 : ℂ) • (expGerm p₀ (-1) 1 - expGerm p₀ 1 (-1) - 2))
      (algebraMap ℂ _ (1 / 2))
      ((1 / 8 : ℂ) • (expGerm p₀ 1 (-1) - expGerm p₀ (-1) 1 - 2))
      ((1 / 4 : ℂ) • ((X + expGerm p₀ 2 (-1) + (5 : ℂ) • Y - expGerm p₀ (-1) 2) * w))
      (-(1 / 4 : ℂ) • (((3 : ℂ) • X - expGerm p₀ 2 (-1) + (3 : ℂ) • Y + expGerm p₀ (-1) 2) * w))
      (-(Y * ((2 : ℂ) • X + Y) * w ^ 2)),
    mkOrder2DiffOp p₀ (-(1 / 8 : ℂ) • (X * w)) (algebraMap ℂ _ (-1 / 4))
      (-(1 / 8 : ℂ) • ((X - (2 : ℂ) • Y) * w))
      ((1 / 4 : ℂ) • (Y * ((2 : ℂ) • X + Y) * w ^ 2))
      ((1 / 4 : ℂ) • (Y * ((2 : ℂ) • X + Y) * w ^ 2)) 0]

theorem exOp₂_def (p₀ : ℂ × ℂ) (hxy : Complex.exp p₀.1 ≠ Complex.exp p₀.2) :
    exOp₂ p₀ hxy = !![exOp₂ p₀ hxy 0 0, exOp₂ p₀ hxy 0 1; exOp₂ p₀ hxy 1 0, exOp₂ p₀ hxy 1 1] := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

@[simp] theorem exOp₂_zero_zero (p₀ : ℂ × ℂ) (hxy : Complex.exp p₀.1 ≠ Complex.exp p₀.2) :
    exOp₂ p₀ hxy 0 0 =
      mkOrder2DiffOp p₀ ((1 / 8 : ℂ) • (expGerm p₀ 1 0 * invExpDiff p₀ hxy)) 0
        (-(1 / 8 : ℂ) • (expGerm p₀ 1 0 * invExpDiff p₀ hxy))
        (-(1 / 4 : ℂ) • (expGerm p₀ 1 0 * expGerm p₀ 0 1 * invExpDiff p₀ hxy ^ 2))
        (-(1 / 4 : ℂ) • (expGerm p₀ 1 0 * expGerm p₀ 0 1 * invExpDiff p₀ hxy ^ 2)) 0 := (rfl)
@[simp] theorem exOp₂_zero_one (p₀ : ℂ × ℂ) (hxy : Complex.exp p₀.1 ≠ Complex.exp p₀.2) :
    exOp₂ p₀ hxy 0 1 =
      mkOrder2DiffOp p₀ ((1 / 16 : ℂ) • (expGerm p₀ 1 0 * expGerm p₀ 0 1 * invExpDiff p₀ hxy ^ 2))
        ((1 / 8 : ℂ) • (expGerm p₀ 1 0 * expGerm p₀ 0 1 * invExpDiff p₀ hxy ^ 2))
        ((1 / 16 : ℂ) • (expGerm p₀ 1 0 * expGerm p₀ 0 1 * invExpDiff p₀ hxy ^ 2)) 0 0 0 := (rfl)
@[simp] theorem exOp₂_one_zero (p₀ : ℂ × ℂ) (hxy : Complex.exp p₀.1 ≠ Complex.exp p₀.2) :
    exOp₂ p₀ hxy 1 0 =
      mkOrder2DiffOp p₀ ((1 / 8 : ℂ) • (expGerm p₀ (-1) 1 - expGerm p₀ 1 (-1) - 2))
        (algebraMap ℂ (AnalyticGerm2 p₀) (1 / 2))
        ((1 / 8 : ℂ) • (expGerm p₀ 1 (-1) - expGerm p₀ (-1) 1 - 2))
        ((1 / 4 : ℂ) • ((expGerm p₀ 1 0 + expGerm p₀ 2 (-1) + (5 : ℂ) • expGerm p₀ 0 1 -
          expGerm p₀ (-1) 2) * invExpDiff p₀ hxy))
        (-(1 / 4 : ℂ) • (((3 : ℂ) • expGerm p₀ 1 0 - expGerm p₀ 2 (-1) +
          (3 : ℂ) • expGerm p₀ 0 1 + expGerm p₀ (-1) 2) * invExpDiff p₀ hxy))
        (-(expGerm p₀ 0 1 * ((2 : ℂ) • expGerm p₀ 1 0 + expGerm p₀ 0 1) *
          invExpDiff p₀ hxy ^ 2)) := (rfl)
@[simp] theorem exOp₂_one_one (p₀ : ℂ × ℂ) (hxy : Complex.exp p₀.1 ≠ Complex.exp p₀.2) :
    exOp₂ p₀ hxy 1 1 =
      mkOrder2DiffOp p₀ (-(1 / 8 : ℂ) • (expGerm p₀ 1 0 * invExpDiff p₀ hxy))
        (algebraMap ℂ (AnalyticGerm2 p₀) (-1 / 4))
        (-(1 / 8 : ℂ) • ((expGerm p₀ 1 0 - (2 : ℂ) • expGerm p₀ 0 1) * invExpDiff p₀ hxy))
        ((1 / 4 : ℂ) • (expGerm p₀ 0 1 * ((2 : ℂ) • expGerm p₀ 1 0 + expGerm p₀ 0 1) *
          invExpDiff p₀ hxy ^ 2))
        ((1 / 4 : ℂ) • (expGerm p₀ 0 1 * ((2 : ℂ) • expGerm p₀ 1 0 + expGerm p₀ 0 1) *
          invExpDiff p₀ hxy ^ 2)) 0 := (rfl)

/-- Explicit commuting matrix differential operator `D(λ₃)` (`main.tex:810–827`), with repaired
`[D(λ₃)]₁₂ = -e^{x+y}/(8(e^y-e^x)^2) (∂_x + ∂_y)^2`. -/
def exOp₃ (p₀ : ℂ × ℂ) (hxy : Complex.exp p₀.1 ≠ Complex.exp p₀.2) : MatrixDiffOp2 p₀ :=
  let X := expGerm p₀ 1 0
  let Y := expGerm p₀ 0 1
  let w := invExpDiff p₀ hxy
  !![mkOrder2DiffOp p₀ (-(1 / 8 : ℂ) • ((X + Y) * w)) 0 ((1 / 8 : ℂ) • ((X + Y) * w))
      ((1 / 4 : ℂ) • ((expGerm p₀ 2 0 + expGerm p₀ 0 2) * w ^ 2))
      ((1 / 4 : ℂ) • ((expGerm p₀ 2 0 + expGerm p₀ 0 2) * w ^ 2)) 0,
    mkOrder2DiffOp p₀ (-(1 / 8 : ℂ) • (X * Y * w ^ 2)) (-(1 / 4 : ℂ) • (X * Y * w ^ 2))
      (-(1 / 8 : ℂ) • (X * Y * w ^ 2)) 0 0 0;
    mkOrder2DiffOp p₀ ((1 / 4 : ℂ) • ((2 : AnalyticGerm2 p₀) + expGerm p₀ 1 (-1) -
        expGerm p₀ (-1) 1)) (-1)
      ((1 / 4 : ℂ) • ((2 : AnalyticGerm2 p₀) - expGerm p₀ 1 (-1) + expGerm p₀ (-1) 1))
      (-(1 / 2 : ℂ) • (((2 : ℂ) • X + expGerm p₀ 2 (-1) + (4 : ℂ) • Y -
        expGerm p₀ (-1) 2) * w))
      ((1 / 2 : ℂ) • (((4 : ℂ) • X - expGerm p₀ 2 (-1) + (2 : ℂ) • Y +
        expGerm p₀ (-1) 2) * w))
      ((expGerm p₀ 2 0 + expGerm p₀ 0 2 + (4 : ℂ) • (X * Y)) * w ^ 2),
    mkOrder2DiffOp p₀ ((1 / 8 : ℂ) • (((3 : ℂ) • X - Y) * w)) (algebraMap ℂ _ (1 / 2))
      ((1 / 8 : ℂ) • ((X - (3 : ℂ) • Y) * w))
      (-(3 / 2 : ℂ) • (X * Y * w ^ 2)) (-(3 / 2 : ℂ) • (X * Y * w ^ 2)) 0]

theorem exOp₃_def (p₀ : ℂ × ℂ) (hxy : Complex.exp p₀.1 ≠ Complex.exp p₀.2) :
    exOp₃ p₀ hxy = !![exOp₃ p₀ hxy 0 0, exOp₃ p₀ hxy 0 1; exOp₃ p₀ hxy 1 0, exOp₃ p₀ hxy 1 1] := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

@[simp] theorem exOp₃_zero_zero (p₀ : ℂ × ℂ) (hxy : Complex.exp p₀.1 ≠ Complex.exp p₀.2) :
    exOp₃ p₀ hxy 0 0 =
      mkOrder2DiffOp p₀ (-(1 / 8 : ℂ) • ((expGerm p₀ 1 0 + expGerm p₀ 0 1) * invExpDiff p₀ hxy)) 0
        ((1 / 8 : ℂ) • ((expGerm p₀ 1 0 + expGerm p₀ 0 1) * invExpDiff p₀ hxy))
        ((1 / 4 : ℂ) • ((expGerm p₀ 2 0 + expGerm p₀ 0 2) * invExpDiff p₀ hxy ^ 2))
        ((1 / 4 : ℂ) • ((expGerm p₀ 2 0 + expGerm p₀ 0 2) * invExpDiff p₀ hxy ^ 2)) 0 := (rfl)
@[simp] theorem exOp₃_zero_one (p₀ : ℂ × ℂ) (hxy : Complex.exp p₀.1 ≠ Complex.exp p₀.2) :
    exOp₃ p₀ hxy 0 1 =
      mkOrder2DiffOp p₀ (-(1 / 8 : ℂ) • (expGerm p₀ 1 0 * expGerm p₀ 0 1 * invExpDiff p₀ hxy ^ 2))
        (-(1 / 4 : ℂ) • (expGerm p₀ 1 0 * expGerm p₀ 0 1 * invExpDiff p₀ hxy ^ 2))
        (-(1 / 8 : ℂ) • (expGerm p₀ 1 0 * expGerm p₀ 0 1 * invExpDiff p₀ hxy ^ 2)) 0 0 0 := (rfl)
@[simp] theorem exOp₃_one_zero (p₀ : ℂ × ℂ) (hxy : Complex.exp p₀.1 ≠ Complex.exp p₀.2) :
    exOp₃ p₀ hxy 1 0 =
      mkOrder2DiffOp p₀ ((1 / 4 : ℂ) • ((2 : AnalyticGerm2 p₀) + expGerm p₀ 1 (-1) -
          expGerm p₀ (-1) 1)) (-1)
        ((1 / 4 : ℂ) • ((2 : AnalyticGerm2 p₀) - expGerm p₀ 1 (-1) + expGerm p₀ (-1) 1))
        (-(1 / 2 : ℂ) • (((2 : ℂ) • expGerm p₀ 1 0 + expGerm p₀ 2 (-1) +
          (4 : ℂ) • expGerm p₀ 0 1 - expGerm p₀ (-1) 2) * invExpDiff p₀ hxy))
        ((1 / 2 : ℂ) • (((4 : ℂ) • expGerm p₀ 1 0 - expGerm p₀ 2 (-1) +
          (2 : ℂ) • expGerm p₀ 0 1 + expGerm p₀ (-1) 2) * invExpDiff p₀ hxy))
        ((expGerm p₀ 2 0 + expGerm p₀ 0 2 + (4 : ℂ) • (expGerm p₀ 1 0 * expGerm p₀ 0 1)) *
          invExpDiff p₀ hxy ^ 2) := (rfl)
@[simp] theorem exOp₃_one_one (p₀ : ℂ × ℂ) (hxy : Complex.exp p₀.1 ≠ Complex.exp p₀.2) :
    exOp₃ p₀ hxy 1 1 =
      mkOrder2DiffOp p₀ ((1 / 8 : ℂ) • (((3 : ℂ) • expGerm p₀ 1 0 - expGerm p₀ 0 1) *
          invExpDiff p₀ hxy)) (algebraMap ℂ (AnalyticGerm2 p₀) (1 / 2))
        ((1 / 8 : ℂ) • ((expGerm p₀ 1 0 - (3 : ℂ) • expGerm p₀ 0 1) * invExpDiff p₀ hxy))
        (-(3 / 2 : ℂ) • (expGerm p₀ 1 0 * expGerm p₀ 0 1 * invExpDiff p₀ hxy ^ 2))
        (-(3 / 2 : ℂ) • (expGerm p₀ 1 0 * expGerm p₀ 0 1 * invExpDiff p₀ hxy ^ 2)) 0 := (rfl)

/-- Explicit commuting matrix differential operator `D(λ₄)` (`main.tex:831–856`), with repaired
denominator `e^y - e^x` in the `∂_y` term of `[D(λ₄)]₂₁`. -/
def exOp₄ (p₀ : ℂ × ℂ) (hxy : Complex.exp p₀.1 ≠ Complex.exp p₀.2) : MatrixDiffOp2 p₀ :=
  let X := expGerm p₀ 1 0
  let Y := expGerm p₀ 0 1
  let w := invExpDiff p₀ hxy
  !![mkOrder2DiffOp p₀ ((1 / 4 : ℂ) • ((X + (3 : ℂ) • Y) * w)) (algebraMap ℂ _ (1 / 2))
      (-(1 / 4 : ℂ) • (((3 : ℂ) • X + Y) * w))
      (-(1 / 2 : ℂ) • ((expGerm p₀ 2 0 + (3 : ℂ) • expGerm p₀ 0 2) * w ^ 2))
      (-(1 / 2 : ℂ) • (((3 : ℂ) • expGerm p₀ 2 0 + expGerm p₀ 0 2) * w ^ 2))
      (-(2 : ℂ) • (X * Y * w ^ 2)),
    mkOrder2DiffOp p₀ ((1 / 2 : ℂ) • (X * Y * w ^ 2)) (X * Y * w ^ 2)
      ((1 / 2 : ℂ) • (X * Y * w ^ 2)) ((1 / 2 : ℂ) • (X * Y * w ^ 2))
      ((1 / 2 : ℂ) • (X * Y * w ^ 2)) 0;
    mkOrder2DiffOp p₀ (expGerm p₀ (-1) 1 - expGerm p₀ 1 (-1) - 2) 4
      (expGerm p₀ 1 (-1) - expGerm p₀ (-1) 1 - 2)
      (((5 : ℂ) • X + expGerm p₀ 2 (-1) + (9 : ℂ) • Y - (3 : ℂ) • expGerm p₀ (-1) 2) * w)
      (-(((9 : ℂ) • X - (3 : ℂ) • expGerm p₀ 2 (-1) + (5 : ℂ) • Y + expGerm p₀ (-1) 2) * w))
      ((2 : ℂ) • (expGerm p₀ (-1) (-1) * (expGerm p₀ 4 0 + expGerm p₀ 0 4 -
        (6 : ℂ) • expGerm p₀ 2 2 - (4 : ℂ) • expGerm p₀ 3 1 -
        (4 : ℂ) • expGerm p₀ 1 3) * w ^ 2)),
    mkOrder2DiffOp p₀ (-(1 / 4 : ℂ) • (((7 : ℂ) • X - (3 : ℂ) • Y) * w))
      (algebraMap ℂ _ (-3 / 2))
      (-(1 / 4 : ℂ) • (((3 : ℂ) • X - (7 : ℂ) • Y) * w))
      (-(1 / 2 : ℂ) • ((expGerm p₀ 2 0 + (3 : ℂ) • expGerm p₀ 0 2 - (16 : ℂ) • (X * Y)) * w ^ 2))
      (-(1 / 2 : ℂ) • (((3 : ℂ) • expGerm p₀ 2 0 + expGerm p₀ 0 2 - (16 : ℂ) • (X * Y)) * w ^ 2))
      0]

theorem exOp₄_def (p₀ : ℂ × ℂ) (hxy : Complex.exp p₀.1 ≠ Complex.exp p₀.2) :
    exOp₄ p₀ hxy = !![exOp₄ p₀ hxy 0 0, exOp₄ p₀ hxy 0 1; exOp₄ p₀ hxy 1 0, exOp₄ p₀ hxy 1 1] := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

@[simp] theorem exOp₄_zero_zero (p₀ : ℂ × ℂ) (hxy : Complex.exp p₀.1 ≠ Complex.exp p₀.2) :
    exOp₄ p₀ hxy 0 0 =
      mkOrder2DiffOp p₀ ((1 / 4 : ℂ) • ((expGerm p₀ 1 0 + (3 : ℂ) • expGerm p₀ 0 1) *
          invExpDiff p₀ hxy)) (algebraMap ℂ (AnalyticGerm2 p₀) (1 / 2))
        (-(1 / 4 : ℂ) • (((3 : ℂ) • expGerm p₀ 1 0 + expGerm p₀ 0 1) * invExpDiff p₀ hxy))
        (-(1 / 2 : ℂ) • ((expGerm p₀ 2 0 + (3 : ℂ) • expGerm p₀ 0 2) * invExpDiff p₀ hxy ^ 2))
        (-(1 / 2 : ℂ) • (((3 : ℂ) • expGerm p₀ 2 0 + expGerm p₀ 0 2) * invExpDiff p₀ hxy ^ 2))
        (-(2 : ℂ) • (expGerm p₀ 1 0 * expGerm p₀ 0 1 * invExpDiff p₀ hxy ^ 2)) := (rfl)
@[simp] theorem exOp₄_zero_one (p₀ : ℂ × ℂ) (hxy : Complex.exp p₀.1 ≠ Complex.exp p₀.2) :
    exOp₄ p₀ hxy 0 1 =
      mkOrder2DiffOp p₀ ((1 / 2 : ℂ) • (expGerm p₀ 1 0 * expGerm p₀ 0 1 * invExpDiff p₀ hxy ^ 2))
        (expGerm p₀ 1 0 * expGerm p₀ 0 1 * invExpDiff p₀ hxy ^ 2)
        ((1 / 2 : ℂ) • (expGerm p₀ 1 0 * expGerm p₀ 0 1 * invExpDiff p₀ hxy ^ 2))
        ((1 / 2 : ℂ) • (expGerm p₀ 1 0 * expGerm p₀ 0 1 * invExpDiff p₀ hxy ^ 2))
        ((1 / 2 : ℂ) • (expGerm p₀ 1 0 * expGerm p₀ 0 1 * invExpDiff p₀ hxy ^ 2)) 0 := (rfl)
@[simp] theorem exOp₄_one_zero (p₀ : ℂ × ℂ) (hxy : Complex.exp p₀.1 ≠ Complex.exp p₀.2) :
    exOp₄ p₀ hxy 1 0 =
      mkOrder2DiffOp p₀ (expGerm p₀ (-1) 1 - expGerm p₀ 1 (-1) - 2) 4
        (expGerm p₀ 1 (-1) - expGerm p₀ (-1) 1 - 2)
        (((5 : ℂ) • expGerm p₀ 1 0 + expGerm p₀ 2 (-1) + (9 : ℂ) • expGerm p₀ 0 1 -
          (3 : ℂ) • expGerm p₀ (-1) 2) * invExpDiff p₀ hxy)
        (-(((9 : ℂ) • expGerm p₀ 1 0 - (3 : ℂ) • expGerm p₀ 2 (-1) +
          (5 : ℂ) • expGerm p₀ 0 1 + expGerm p₀ (-1) 2) * invExpDiff p₀ hxy))
        ((2 : ℂ) • (expGerm p₀ (-1) (-1) * (expGerm p₀ 4 0 + expGerm p₀ 0 4 -
          (6 : ℂ) • expGerm p₀ 2 2 - (4 : ℂ) • expGerm p₀ 3 1 -
          (4 : ℂ) • expGerm p₀ 1 3) * invExpDiff p₀ hxy ^ 2)) := (rfl)
@[simp] theorem exOp₄_one_one (p₀ : ℂ × ℂ) (hxy : Complex.exp p₀.1 ≠ Complex.exp p₀.2) :
    exOp₄ p₀ hxy 1 1 =
      mkOrder2DiffOp p₀ (-(1 / 4 : ℂ) • (((7 : ℂ) • expGerm p₀ 1 0 - (3 : ℂ) • expGerm p₀ 0 1) *
          invExpDiff p₀ hxy)) (algebraMap ℂ (AnalyticGerm2 p₀) (-3 / 2))
        (-(1 / 4 : ℂ) • (((3 : ℂ) • expGerm p₀ 1 0 - (7 : ℂ) • expGerm p₀ 0 1) *
          invExpDiff p₀ hxy))
        (-(1 / 2 : ℂ) • ((expGerm p₀ 2 0 + (3 : ℂ) • expGerm p₀ 0 2 -
          (16 : ℂ) • (expGerm p₀ 1 0 * expGerm p₀ 0 1)) * invExpDiff p₀ hxy ^ 2))
        (-(1 / 2 : ℂ) • (((3 : ℂ) • expGerm p₀ 2 0 + expGerm p₀ 0 2 -
          (16 : ℂ) • (expGerm p₀ 1 0 * expGerm p₀ 0 1)) * invExpDiff p₀ hxy ^ 2)) 0 := (rfl)

/-! ### Shared Action Helpers and Eigenfunction Equations for `exOp₁, exOp₂` -/

/-- Cancels a unit germ scalar `s` from a cleared action equation. -/
theorem mul_row_cleared_eq {p₀ : ℂ × ℂ} {D₁ D₂ : DiffOp2 p₀}
    {lam : MeromorphicGammaRing stdVec1 stdVec2 exF 1 satisfiesGluingId1_exF exF_ne_zero}
    {ψ : BakerAkhiezerAmbient p₀ exF exF₁ exF₂ exF_ne_zero}
    {s : AnalyticGerm2 p₀} (hs : IsUnit s)
    (heq : (s • D₁) • exPsi₁ p₀ + (s • D₂) • exPsi₂ p₀ = s • (lam • ψ)) :
    D₁ • exPsi₁ p₀ + D₂ • exPsi₂ p₀ = lam • ψ := by
  have h1 : s • (D₁ • exPsi₁ p₀ + D₂ • exPsi₂ p₀) = s • (lam • ψ) := by
    rw [smul_add, ← smul_assoc, ← smul_assoc]; exact heq
  have hinv := congrArg ((↑hs.unit⁻¹ : AnalyticGerm2 p₀) • ·) h1
  rwa [smul_smul, hs.val_inv_mul, one_smul, smul_smul, hs.val_inv_mul, one_smul] at hinv

/-- Reduces `matrixRingOpMulVec M ![exPsi₁ p₀, exPsi₂ p₀] = lam • ![exPsi₁ p₀, exPsi₂ p₀]`
to its two coordinate rows. -/
theorem mulVec_of_rows {p₀ : ℂ × ℂ} (M : MatrixDiffOp2 p₀)
    (lam : MeromorphicGammaRing stdVec1 stdVec2 exF 1 satisfiesGluingId1_exF exF_ne_zero)
    (hr0 : M 0 0 • exPsi₁ p₀ + M 0 1 • exPsi₂ p₀ = lam • exPsi₁ p₀)
    (hr1 : M 1 0 • exPsi₁ p₀ + M 1 1 • exPsi₂ p₀ = lam • exPsi₂ p₀) :
    matrixRingOpMulVec M ![exPsi₁ p₀, exPsi₂ p₀] = fun i ↦ lam • ![exPsi₁ p₀, exPsi₂ p₀] i := by
  ext i; fin_cases i
  · simpa [matrixRingOpMulVec_apply, Fin.sum_univ_two] using hr0
  · simpa [matrixRingOpMulVec_apply, Fin.sum_univ_two] using hr1

/-- Collection of exponential germ monomial identities in `X = e^x`, `Y = e^y`. -/
theorem expGerm_identities (p₀ : ℂ × ℂ) :
    let X := expGerm p₀ 1 0
    let Y := expGerm p₀ 0 1
    expGerm p₀ 2 0 = X ^ 2 ∧ expGerm p₀ 0 2 = Y ^ 2 ∧
    expGerm p₀ 2 2 = X ^ 2 * Y ^ 2 ∧ expGerm p₀ 3 1 = X ^ 3 * Y ∧
    expGerm p₀ 1 3 = X * Y ^ 3 ∧ expGerm p₀ 4 0 = X ^ 4 ∧
    expGerm p₀ 0 4 = Y ^ 4 ∧ X * Y * expGerm p₀ (-1) (-1) = 1 ∧
    X * Y * expGerm p₀ (-1) 1 = Y ^ 2 ∧ X * Y * expGerm p₀ 1 (-1) = X ^ 2 ∧
    X * Y * expGerm p₀ 2 (-1) = X ^ 3 ∧ X * Y * expGerm p₀ (-1) 2 = Y ^ 3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · simp only [pow_succ, pow_zero, ← expGerm_add, ← expGerm_zero_zero p₀]
      congr 1 <;> norm_num

/-- Identity `(e^x - e^y)^2 * (e^x - e^y)^{-1} = e^x - e^y`. -/
theorem u_sq_mul_w (p₀ : ℂ × ℂ) (hxy : Complex.exp p₀.1 ≠ Complex.exp p₀.2) :
    (expGerm p₀ 1 0 - expGerm p₀ 0 1) ^ 2 * invExpDiff p₀ hxy =
      expGerm p₀ 1 0 - expGerm p₀ 0 1 := by
  linear_combination (expGerm p₀ 1 0 - expGerm p₀ 0 1) * expDiff_mul_invExpDiff p₀ hxy

/-- Identity `(e^x - e^y)^2 * (e^x - e^y)^{-2} = 1`. -/
theorem u_sq_mul_w_sq (p₀ : ℂ × ℂ) (hxy : Complex.exp p₀.1 ≠ Complex.exp p₀.2) :
    (expGerm p₀ 1 0 - expGerm p₀ 0 1) ^ 2 * invExpDiff p₀ hxy ^ 2 = 1 := by
  linear_combination ((expGerm p₀ 1 0 - expGerm p₀ 0 1) * invExpDiff p₀ hxy + 1) *
    expDiff_mul_invExpDiff p₀ hxy

/-- Eigenfunction identity `D(λ₁) *ᵥ ![exPsi₁, exPsi₂] = exLam₁ • ![exPsi₁, exPsi₂]` valid for
all `p₀ : ℂ × ℂ`. -/
theorem exOp₁_mulVec (p₀ : ℂ × ℂ) :
    matrixRingOpMulVec (exOp₁ p₀) ![exPsi₁ p₀, exPsi₂ p₀] =
      fun i ↦ exLam₁ • ![exPsi₁ p₀, exPsi₂ p₀] i := by
  have hs : IsUnit (4 : AnalyticGerm2 p₀) := isUnit_ofNat_germ p₀ 4
  have h4 : (4 : AnalyticGerm2 p₀) * algebraMap ℂ (AnalyticGerm2 p₀) (1 / 4) = 1 := by
    rw [ofNat_mul_rat_alg p₀ 4 (1 / 4) 1 (by norm_num), map_one]
  refine mulVec_of_rows (exOp₁ p₀) exLam₁ ?_ ?_
  · rw [exLam₁_def]
    refine mul_row_cleared_eq hs (cleared_row1_eq p₀ _ _ 0 0 0 1 1 0 0 0 0 0 0 0
      (by rw [exOp₁_zero_zero, smul_mkOrder2DiffOp, mul_zero, h4])
      (by rw [exOp₁_zero_one, smul_zero]; apply DiffOp2.ext_coeff; intro i j
          simp [coeff_mkOrder2DiffOp])
      4 1 (by omega) exLam₁Num satisfiesGluingIdN_exLam₁Num fun z₁ w₁ z₂ w₂ ↦ ?_)
    have hp := (lam1_poly (expGerm p₀ 1 0) (expGerm p₀ 0 1)
      (algebraMap ℂ _ z₁) (algebraMap ℂ _ w₁) (algebraMap ℂ _ z₂) (algebraMap ℂ _ w₂)).1
    dsimp only at hp ⊢
    rw [hp, show (2 : ℕ) - 1 = 1 from rfl, pow_one]
    simp only [eval_exLam₁Num, map_add, map_mul]
  · rw [exLam₁_def]
    refine mul_row_cleared_eq hs (cleared_row2_eq p₀ _ _ 0 0 0 0 0 0 0 0 0 1 1 0
      (by rw [exOp₁_one_zero, smul_zero]; apply DiffOp2.ext_coeff; intro i j
          simp [coeff_mkOrder2DiffOp])
      (by rw [exOp₁_one_one, smul_mkOrder2DiffOp, mul_zero, h4])
      4 1 (by omega) exLam₁Num satisfiesGluingIdN_exLam₁Num fun z₁ w₁ z₂ w₂ ↦ ?_)
    have hp := (lam1_poly (expGerm p₀ 1 0) (expGerm p₀ 0 1)
      (algebraMap ℂ _ z₁) (algebraMap ℂ _ w₁) (algebraMap ℂ _ z₂) (algebraMap ℂ _ w₂)).2
    dsimp only at hp ⊢
    rw [hp, show (2 : ℕ) - 1 = 1 from rfl, pow_one]
    simp only [eval_exLam₁Num, map_add, map_mul]

/-- Eigenfunction identity `D(λ₂) *ᵥ ![exPsi₁, exPsi₂] = exLam₂ • ![exPsi₁, exPsi₂]`. -/
theorem exOp₂_mulVec (p₀ : ℂ × ℂ) (hxy : Complex.exp p₀.1 ≠ Complex.exp p₀.2) :
    matrixRingOpMulVec (exOp₂ p₀ hxy) ![exPsi₁ p₀, exPsi₂ p₀] =
      fun i ↦ exLam₂ • ![exPsi₁ p₀, exPsi₂ p₀] i := by
  let X := expGerm p₀ 1 0
  let Y := expGerm p₀ 0 1
  let u := X - Y
  let w := invExpDiff p₀ hxy
  have hw1 := u_sq_mul_w p₀ hxy
  have hw2 := u_sq_mul_w_sq p₀ hxy
  obtain ⟨_, _, _, _, _, _, _, _, hem11, he1m1, he2m1, hem12⟩ := expGerm_identities p₀
  have hu : IsUnit u := isUnit_expDiff p₀ hxy
  have hs0 : IsUnit ((16 : AnalyticGerm2 p₀) * u ^ 2) :=
    (isUnit_ofNat_germ p₀ 16).mul (hu.pow 2)
  have hs1 : IsUnit ((16 : AnalyticGerm2 p₀) * (X * Y) * u ^ 2) :=
    ((isUnit_ofNat_germ p₀ 16).mul
      ((isUnit_expGerm p₀ 1 0).mul (isUnit_expGerm p₀ 0 1))).mul (hu.pow 2)
  refine mulVec_of_rows (exOp₂ p₀ hxy) exLam₂ ?_ ?_
  · have h00 : ((16 : AnalyticGerm2 p₀) * u ^ 2) • exOp₂ p₀ hxy 0 0 =
        mkOrder2DiffOp p₀ (2 * X * u) 0 (-2 * X * u) (-4 * X * Y) (-4 * X * Y) 0 := by
      rw [exOp₂_zero_zero, smul_mkOrder2DiffOp]; congr 1
      · calc _ = ((16 : AnalyticGerm2 p₀) * ((1 / 8 : ℂ) • (X * w))) * u ^ 2 := by ring
          _ = 2 * X * (u ^ 2 * w) := by
            rw [ofNat_mul_rat_smul p₀ 16 (1 / 8) 2 (by norm_num), map_ofNat]; ring
          _ = 2 * X * u := by rw [hw1]
      · simp
      · calc _ = ((16 : AnalyticGerm2 p₀) * (-(1 / 8 : ℂ) • (X * w))) * u ^ 2 := by ring
          _ = -2 * X * (u ^ 2 * w) := by
            rw [ofNat_mul_rat_smul p₀ 16 (-(1 / 8)) (-2) (by norm_num), map_neg, map_ofNat]; ring
          _ = -2 * X * u := by rw [hw1]
      · calc _ = ((16 : AnalyticGerm2 p₀) * (-(1 / 4 : ℂ) • (X * Y * w ^ 2))) * u ^ 2 := by ring
          _ = -4 * X * Y * (u ^ 2 * w ^ 2) := by
            rw [ofNat_mul_rat_smul p₀ 16 (-(1 / 4)) (-4) (by norm_num), map_neg, map_ofNat]; ring
          _ = -4 * X * Y := by rw [hw2, mul_one]
      · calc _ = ((16 : AnalyticGerm2 p₀) * (-(1 / 4 : ℂ) • (X * Y * w ^ 2))) * u ^ 2 := by ring
          _ = -4 * X * Y * (u ^ 2 * w ^ 2) := by
            rw [ofNat_mul_rat_smul p₀ 16 (-(1 / 4)) (-4) (by norm_num), map_neg, map_ofNat]; ring
          _ = -4 * X * Y := by rw [hw2, mul_one]
      · simp
    have h01 : ((16 : AnalyticGerm2 p₀) * u ^ 2) • exOp₂ p₀ hxy 0 1 =
        mkOrder2DiffOp p₀ (X * Y) (2 * X * Y) (X * Y) 0 0 0 := by
      rw [exOp₂_zero_one, smul_mkOrder2DiffOp]; congr 1
      · calc _ = ((16 : AnalyticGerm2 p₀) * ((1 / 16 : ℂ) • (X * Y * w ^ 2))) * u ^ 2 := by ring
          _ = X * Y * (u ^ 2 * w ^ 2) := by
            rw [ofNat_mul_rat_smul p₀ 16 (1 / 16) 1 (by norm_num), map_one]; ring
          _ = X * Y := by rw [hw2, mul_one]
      · calc _ = ((16 : AnalyticGerm2 p₀) * ((1 / 8 : ℂ) • (X * Y * w ^ 2))) * u ^ 2 := by ring
          _ = 2 * X * Y * (u ^ 2 * w ^ 2) := by
            rw [ofNat_mul_rat_smul p₀ 16 (1 / 8) 2 (by norm_num), map_ofNat]; ring
          _ = 2 * X * Y := by rw [hw2, mul_one]
      · calc _ = ((16 : AnalyticGerm2 p₀) * ((1 / 16 : ℂ) • (X * Y * w ^ 2))) * u ^ 2 := by ring
          _ = X * Y * (u ^ 2 * w ^ 2) := by
            rw [ofNat_mul_rat_smul p₀ 16 (1 / 16) 1 (by norm_num), map_one]; ring
          _ = X * Y := by rw [hw2, mul_one]
      · simp
      · simp
      · simp
    rw [exLam₂_def]
    refine mul_row_cleared_eq hs0 (cleared_row1_eq p₀ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h00 h01
      ((16 : AnalyticGerm2 p₀) * u ^ 2) 2 le_rfl exLam₂Num satisfiesGluingIdN_exLam₂Num
      fun z₁ w₁ z₂ w₂ ↦ ?_)
    have hp := lam2_r1_poly (expGerm p₀ 1 0) (expGerm p₀ 0 1) (algebraMap ℂ _ z₁)
      (algebraMap ℂ _ w₁) (algebraMap ℂ _ z₂) (algebraMap ℂ _ w₂)
    dsimp only at hp ⊢
    rw [hp]; simp only [Nat.sub_self, pow_zero, mul_one, eval_exLam₂Num, map_mul, map_pow]; ring
  · have h10 : ((16 : AnalyticGerm2 p₀) * (X * Y) * u ^ 2) • exOp₂ p₀ hxy 1 0 =
        mkOrder2DiffOp p₀ (2 * (Y ^ 2 - X ^ 2 - 2 * X * Y) * u ^ 2) (8 * X * Y * u ^ 2)
          (2 * (X ^ 2 - Y ^ 2 - 2 * X * Y) * u ^ 2)
          (4 * (X ^ 2 * Y + X ^ 3 + 5 * X * Y ^ 2 - Y ^ 3) * u)
          (-4 * (3 * X ^ 2 * Y - X ^ 3 + 3 * X * Y ^ 2 + Y ^ 3) * u)
          (-16 * X * Y ^ 2 * (2 * X + Y)) := by
      rw [exOp₂_one_zero, smul_mkOrder2DiffOp]; congr 1
      · calc _ = (X * Y) * ((16 : AnalyticGerm2 p₀) * ((1 / 8 : ℂ) • (expGerm p₀ (-1) 1 -
              expGerm p₀ 1 (-1) - 2))) * u ^ 2 := by ring
          _ = 2 * (X * Y * expGerm p₀ (-1) 1 - X * Y * expGerm p₀ 1 (-1) - 2 * X * Y) *
              u ^ 2 := by
            rw [ofNat_mul_rat_smul p₀ 16 (1 / 8) 2 (by norm_num), map_ofNat]; ring
          _ = _ := by rw [hem11, he1m1]
      · calc _ = (X * Y) * ((16 : AnalyticGerm2 p₀) * algebraMap ℂ _ (1 / 2)) * u ^ 2 := by ring
          _ = 8 * X * Y * u ^ 2 := by
            rw [ofNat_mul_rat_alg p₀ 16 (1 / 2) 8 (by norm_num), map_ofNat]; ring
      · calc _ = (X * Y) * ((16 : AnalyticGerm2 p₀) * ((1 / 8 : ℂ) • (expGerm p₀ 1 (-1) -
              expGerm p₀ (-1) 1 - 2))) * u ^ 2 := by ring
          _ = 2 * (X * Y * expGerm p₀ 1 (-1) - X * Y * expGerm p₀ (-1) 1 - 2 * X * Y) *
              u ^ 2 := by
            rw [ofNat_mul_rat_smul p₀ 16 (1 / 8) 2 (by norm_num), map_ofNat]; ring
          _ = _ := by rw [he1m1, hem11]
      · calc _ = (X * Y) * ((16 : AnalyticGerm2 p₀) * ((1 / 4 : ℂ) • ((X + expGerm p₀ 2 (-1) +
              (5 : ℂ) • Y - expGerm p₀ (-1) 2) * w))) * u ^ 2 := by ring
          _ = 4 * (X ^ 2 * Y + X * Y * expGerm p₀ 2 (-1) + 5 * X * Y ^ 2 -
              X * Y * expGerm p₀ (-1) 2) * (u ^ 2 * w) := by
            rw [ofNat_mul_rat_smul p₀ 16 (1 / 4) 4 (by norm_num)]
            simp only [Algebra.smul_def, map_ofNat]; ring
          _ = _ := by rw [he2m1, hem12, hw1]
      · calc _ = (X * Y) * ((16 : AnalyticGerm2 p₀) * (-(1 / 4 : ℂ) • (((3 : ℂ) • X -
              expGerm p₀ 2 (-1) + (3 : ℂ) • Y + expGerm p₀ (-1) 2) * w))) * u ^ 2 := by ring
          _ = -4 * (3 * X ^ 2 * Y - X * Y * expGerm p₀ 2 (-1) + 3 * X * Y ^ 2 +
              X * Y * expGerm p₀ (-1) 2) * (u ^ 2 * w) := by
            rw [ofNat_mul_rat_smul p₀ 16 (-(1 / 4)) (-4) (by norm_num)]
            simp only [Algebra.smul_def, map_neg, map_ofNat]; ring
          _ = _ := by rw [he2m1, hem12, hw1]
      · calc _ = -16 * X * Y ^ 2 * ((2 : ℂ) • X + Y) * (u ^ 2 * w ^ 2) := by ring
          _ = -16 * X * Y ^ 2 * (2 * X + Y) := by
            rw [hw2]; simp only [Algebra.smul_def, map_ofNat]; ring
    have h11 : ((16 : AnalyticGerm2 p₀) * (X * Y) * u ^ 2) • exOp₂ p₀ hxy 1 1 =
        mkOrder2DiffOp p₀ (-2 * X ^ 2 * Y * u) (-4 * X * Y * u ^ 2)
          (-2 * X * Y * (X - 2 * Y) * u)
          (4 * X * Y ^ 2 * (2 * X + Y)) (4 * X * Y ^ 2 * (2 * X + Y)) 0 := by
      rw [exOp₂_one_one, smul_mkOrder2DiffOp]; congr 1
      · calc _ = (X * Y) * ((16 : AnalyticGerm2 p₀) * (-(1 / 8 : ℂ) • (X * w))) * u ^ 2 := by ring
          _ = -2 * X ^ 2 * Y * (u ^ 2 * w) := by
            rw [ofNat_mul_rat_smul p₀ 16 (-(1 / 8)) (-2) (by norm_num), map_neg, map_ofNat]; ring
          _ = -2 * X ^ 2 * Y * u := by rw [hw1]
      · calc _ = (X * Y) * ((16 : AnalyticGerm2 p₀) * algebraMap ℂ _ (-1 / 4)) * u ^ 2 := by ring
          _ = -4 * X * Y * u ^ 2 := by
            rw [ofNat_mul_rat_alg p₀ 16 (-1 / 4) (-4) (by norm_num), map_neg, map_ofNat]; ring
      · calc _ = (X * Y) * ((16 : AnalyticGerm2 p₀) *
            (-(1 / 8 : ℂ) • ((X - (2 : ℂ) • Y) * w))) * u ^ 2 := by ring
          _ = -2 * X * Y * (X - 2 * Y) * (u ^ 2 * w) := by
            rw [ofNat_mul_rat_smul p₀ 16 (-(1 / 8)) (-2) (by norm_num)]
            simp only [Algebra.smul_def, map_neg, map_ofNat]; ring
          _ = -2 * X * Y * (X - 2 * Y) * u := by rw [hw1]
      · calc _ = (X * Y) * ((16 : AnalyticGerm2 p₀) *
            ((1 / 4 : ℂ) • (Y * ((2 : ℂ) • X + Y) * w ^ 2))) * u ^ 2 := by ring
          _ = 4 * X * Y ^ 2 * (2 * X + Y) * (u ^ 2 * w ^ 2) := by
            rw [ofNat_mul_rat_smul p₀ 16 (1 / 4) 4 (by norm_num)]
            simp only [Algebra.smul_def, map_ofNat]; ring
          _ = 4 * X * Y ^ 2 * (2 * X + Y) := by rw [hw2, mul_one]
      · calc _ = (X * Y) * ((16 : AnalyticGerm2 p₀) *
            ((1 / 4 : ℂ) • (Y * ((2 : ℂ) • X + Y) * w ^ 2))) * u ^ 2 := by ring
          _ = 4 * X * Y ^ 2 * (2 * X + Y) * (u ^ 2 * w ^ 2) := by
            rw [ofNat_mul_rat_smul p₀ 16 (1 / 4) 4 (by norm_num)]
            simp only [Algebra.smul_def, map_ofNat]; ring
          _ = 4 * X * Y ^ 2 * (2 * X + Y) := by rw [hw2, mul_one]
      · simp
    rw [exLam₂_def]
    refine mul_row_cleared_eq hs1 (cleared_row2_eq p₀ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h10 h11
      ((16 : AnalyticGerm2 p₀) * (X * Y) * u ^ 2) 2 le_rfl exLam₂Num satisfiesGluingIdN_exLam₂Num
      fun z₁ w₁ z₂ w₂ ↦ ?_)
    have hp := lam2_r2_poly (expGerm p₀ 1 0) (expGerm p₀ 0 1) (algebraMap ℂ _ z₁)
      (algebraMap ℂ _ w₁) (algebraMap ℂ _ z₂) (algebraMap ℂ _ w₂)
    dsimp only at hp ⊢
    rw [hp]; simp only [Nat.sub_self, pow_zero, mul_one, eval_exLam₂Num, map_mul, map_pow]; ring

end

end Papers.arxiv_0804_0117
