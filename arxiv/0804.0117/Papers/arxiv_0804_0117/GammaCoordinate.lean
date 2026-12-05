module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. E. Mironov, "On a Commutative Ring of
   Two Variable Differential Operators with Matrix Coefficients", arXiv:0804.0117 (v1),
   https://arxiv.org/abs/0804.0117. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Papers.arxiv_0804_0117.ProjectiveGamma

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Projective Coordinate Reduction, Curve Normalization, and Divisibility on $\Gamma$

This module provides coordinate-change and curve-restriction tools used in Sections 2.2 and 3.1
of A. E. Mironov, *On a Commutative Ring of Two Variable Differential Operators with Matrix
Coefficients* (`arXiv:0804.0117v1`):

* standard glued coordinates `stdVec1 = (1 : 0)`, `stdVec2 = (0 : 1)` and normalized
  bidegree-`(1, 1)` curve `fStd K = z₁ z₂ + z₁ w₂ + K w₁ z₂ + w₁ w₂`;
* diagonal `GL (Fin 2) ℂ` transformations on `MvPolynomial (Fin 4) R`, `Bihomogeneous R d₁ d₂`,
  `(1)`, `(4)`, `(n)`, and `MeromorphicGammaRing`, reducing general `p₁ ≠ p₂` (`hp`, `hA`,
  `hf_nz`) to `(stdVec1, stdVec2, fStd K, A = 1)` and classifying the degenerate `¬ hf_nz` case
  as a scalar multiple of `w₁ z₂`;
* elementary vanishing-on-`{f = 0}` divisibility `f ∣ G` over any integral domain `R` admitting
  an injective `ℂ`-algebra structure, and curve-restriction cancellation `f ∣ f₁ * G → f ∣ G`
  and `G(P₁) = 0 ∧ G(P₂) = 0` when `{f = 0} ∩ {f₁ = 0} ⊆ {[P₁], [P₂]}`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_0804_0117

noncomputable section

/-! ### Standard Coordinates `(e₁, e₂)` and Normalized Curve `fStd K` -/

/-- First standard projective coordinate vector `e₁ = (1, 0)`. -/
def stdVec1 : Fin 2 → ℂ :=
  ![1, 0]

/-- Second standard projective coordinate vector `e₂ = (0, 1)`. -/
def stdVec2 : Fin 2 → ℂ :=
  ![0, 1]

@[simp]
theorem stdVec1_apply_zero : stdVec1 0 = 1 :=
  (rfl)

@[simp]
theorem stdVec1_apply_one : stdVec1 1 = 0 :=
  (rfl)

@[simp]
theorem stdVec2_apply_zero : stdVec2 0 = 0 :=
  (rfl)

@[simp]
theorem stdVec2_apply_one : stdVec2 1 = 1 :=
  (rfl)

theorem stdVec1_ne_zero : stdVec1 ≠ 0 := by
  intro h
  have h0 : stdVec1 0 = 0 := congrFun h 0
  norm_num [stdVec1_apply_zero] at h0

theorem stdVec2_ne_zero : stdVec2 ≠ 0 := by
  intro h
  have h1 : stdVec2 1 = 0 := congrFun h 1
  norm_num [stdVec2_apply_one] at h1

theorem stdVec1_stdVec2_det : stdVec1 0 * stdVec2 1 - stdVec1 1 * stdVec2 0 ≠ 0 := by
  norm_num [stdVec1_apply_zero, stdVec1_apply_one, stdVec2_apply_zero, stdVec2_apply_one]

/-- Normalized bidegree-`(1, 1)` curve `fStd K = z₁ z₂ + z₁ w₂ + K w₁ z₂ + w₁ w₂`. -/
def fStd (K : ℂ) : Bihomogeneous ℂ 1 1 :=
  mkBihomogeneous11 1 1 K 1

theorem fStd_def (K : ℂ) : fStd K = mkBihomogeneous11 1 1 K 1 :=
  (rfl)

@[simp]
theorem eval_fStd (K z₁ w₁ z₂ w₂ : ℂ) :
    MvPolynomial.eval ![z₁, w₁, z₂, w₂] (fStd K).1 =
      z₁ * z₂ + z₁ * w₂ + K * w₁ * z₂ + w₁ * w₂ := by
  rw [fStd_def, eval_mkBihomogeneous11]
  ring

theorem fStd_ne_zero (K : ℂ) : (fStd K).1 ≠ 0 := by
  intro h
  have hev := congrArg (MvPolynomial.eval ![1, 0, 1, 0]) h
  simp only [eval_fStd] at hev
  norm_num at hev

theorem satisfiesGluingId1_fStd (K : ℂ) : SatisfiesGluingId1 stdVec1 stdVec2 (fStd K) 1 := by
  rw [satisfiesGluingId1_iff]
  intro t₁ t₂
  simp only [stdVec1_apply_zero, stdVec1_apply_one, stdVec2_apply_zero, stdVec2_apply_one,
    eval_fStd]
  ring

theorem hf_nz_fStd (K : ℂ) :
    ∃ t₁ t₂ : ℂ, MvPolynomial.eval ![t₁, t₂, stdVec2 0, stdVec2 1] (fStd K).1 ≠ 0 :=
  ⟨1, 0, by simp⟩

/-! ### Diagonal `GL (Fin 2) ℂ` Coordinate Transformations -/

/-- `R`-algebra endomorphism on `MvPolynomial (Fin 4) R` induced by simultaneous `2 × 2` linear
coordinate transformation `T` on `(z₁, w₁)` and `(z₂, w₂)`. -/
def coordMapAlgHom (R : Type*) [CommSemiring R] [Algebra ℂ R] (T : Matrix (Fin 2) (Fin 2) ℂ) :
    MvPolynomial (Fin 4) R →ₐ[R] MvPolynomial (Fin 4) R :=
  MvPolynomial.aeval ![
    MvPolynomial.C (algebraMap ℂ R (T 0 0)) * MvPolynomial.X 0 +
      MvPolynomial.C (algebraMap ℂ R (T 0 1)) * MvPolynomial.X 1,
    MvPolynomial.C (algebraMap ℂ R (T 1 0)) * MvPolynomial.X 0 +
      MvPolynomial.C (algebraMap ℂ R (T 1 1)) * MvPolynomial.X 1,
    MvPolynomial.C (algebraMap ℂ R (T 0 0)) * MvPolynomial.X 2 +
      MvPolynomial.C (algebraMap ℂ R (T 0 1)) * MvPolynomial.X 3,
    MvPolynomial.C (algebraMap ℂ R (T 1 0)) * MvPolynomial.X 2 +
      MvPolynomial.C (algebraMap ℂ R (T 1 1)) * MvPolynomial.X 3]

theorem coordMapAlgHom_X (R : Type*) [CommSemiring R] [Algebra ℂ R] (T : Matrix (Fin 2) (Fin 2) ℂ)
    (i : Fin 4) :
    coordMapAlgHom R T (MvPolynomial.X i) =
      (![
        MvPolynomial.C (algebraMap ℂ R (T 0 0)) * MvPolynomial.X 0 +
          MvPolynomial.C (algebraMap ℂ R (T 0 1)) * MvPolynomial.X 1,
        MvPolynomial.C (algebraMap ℂ R (T 1 0)) * MvPolynomial.X 0 +
          MvPolynomial.C (algebraMap ℂ R (T 1 1)) * MvPolynomial.X 1,
        MvPolynomial.C (algebraMap ℂ R (T 0 0)) * MvPolynomial.X 2 +
          MvPolynomial.C (algebraMap ℂ R (T 0 1)) * MvPolynomial.X 3,
        MvPolynomial.C (algebraMap ℂ R (T 1 0)) * MvPolynomial.X 2 +
          MvPolynomial.C (algebraMap ℂ R (T 1 1)) * MvPolynomial.X 3] i) := by
  simp [coordMapAlgHom]

private theorem coordMapAlgHom_C (R : Type*) [CommSemiring R] [Algebra ℂ R]
    (T : Matrix (Fin 2) (Fin 2) ℂ) (r : R) :
    coordMapAlgHom R T (MvPolynomial.C r) = MvPolynomial.C r := by
  simp [coordMapAlgHom]

theorem coordMapAlgHom_one (R : Type*) [CommSemiring R] [Algebra ℂ R] :
    coordMapAlgHom R (1 : Matrix (Fin 2) (Fin 2) ℂ) = AlgHom.id R (MvPolynomial (Fin 4) R) := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i <;> simp [coordMapAlgHom_X]

theorem coordMapAlgHom_mul (R : Type*) [CommSemiring R] [Algebra ℂ R]
    (T₁ T₂ : Matrix (Fin 2) (Fin 2) ℂ) :
    coordMapAlgHom R (T₁ * T₂) = (coordMapAlgHom R T₂).comp (coordMapAlgHom R T₁) := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i <;>
    simp [coordMapAlgHom_X, Matrix.mul_apply, Fin.sum_univ_two, map_add, map_mul] <;> ring

@[simp]
theorem eval_coordMapAlgHom (R : Type*) [CommSemiring R] [Algebra ℂ R]
    (T : Matrix (Fin 2) (Fin 2) ℂ) (P : MvPolynomial (Fin 4) R) (z₁ w₁ z₂ w₂ : R) :
    MvPolynomial.eval ![z₁, w₁, z₂, w₂] (coordMapAlgHom R T P) =
      MvPolynomial.eval ![
        algebraMap ℂ R (T 0 0) * z₁ + algebraMap ℂ R (T 0 1) * w₁,
        algebraMap ℂ R (T 1 0) * z₁ + algebraMap ℂ R (T 1 1) * w₁,
        algebraMap ℂ R (T 0 0) * z₂ + algebraMap ℂ R (T 0 1) * w₂,
        algebraMap ℂ R (T 1 0) * z₂ + algebraMap ℂ R (T 1 1) * w₂] P := by
  induction P using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, hp]
    congr 1
    fin_cases i <;> simp [coordMapAlgHom_X]

theorem coordMapAlgHom_map (R : Type*) [CommSemiring R] [Algebra ℂ R]
    (T : Matrix (Fin 2) (Fin 2) ℂ) (P : MvPolynomial (Fin 4) ℂ) :
    coordMapAlgHom R T (MvPolynomial.map (algebraMap ℂ R) P) =
      MvPolynomial.map (algebraMap ℂ R) (coordMapAlgHom ℂ T P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.map_X, hp]
    congr 1
    fin_cases i <;> simp [coordMapAlgHom_X]

theorem isBihomogeneous_coordMapAlgHom (R : Type*) [CommSemiring R] [Algebra ℂ R]
    (T : Matrix (Fin 2) (Fin 2) ℂ) {d₁ d₂ : ℕ} {P : MvPolynomial (Fin 4) R}
    (hP : IsBihomogeneous d₁ d₂ P) :
    IsBihomogeneous d₁ d₂ (coordMapAlgHom R T P) := by
  have h10 : ∀ i : Fin 4, (i = 0 ∨ i = 1) →
      IsBihomogeneous 1 0 (coordMapAlgHom R T (MvPolynomial.X i)) := by
    intro i hi
    rcases hi with rfl | rfl <;>
      · rw [coordMapAlgHom_X]
        exact ((isBihomogeneous_C _).mul isBihomogeneous_X_zero).add
          ((isBihomogeneous_C _).mul isBihomogeneous_X_one)
  have h01 : ∀ i : Fin 4, (i = 2 ∨ i = 3) →
      IsBihomogeneous 0 1 (coordMapAlgHom R T (MvPolynomial.X i)) := by
    intro i hi
    rcases hi with rfl | rfl <;>
      · rw [coordMapAlgHom_X]
        exact ((isBihomogeneous_C _).mul isBihomogeneous_X_two).add
          ((isBihomogeneous_C _).mul isBihomogeneous_X_three)
  have hmono : ∀ m : Fin 4 →₀ ℕ, m 0 + m 1 = d₁ → m 2 + m 3 = d₂ →
      IsBihomogeneous d₁ d₂ (coordMapAlgHom R T (MvPolynomial.monomial m (P.coeff m))) := by
    intro m hm1 hm2
    have hprod : MvPolynomial.monomial m (P.coeff m) =
        MvPolynomial.C (P.coeff m) * (MvPolynomial.X 0 ^ m 0 * MvPolynomial.X 1 ^ m 1 *
          MvPolynomial.X 2 ^ m 2 * MvPolynomial.X 3 ^ m 3) := by
      rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
        Fin.prod_univ_four]
    rw [hprod, map_mul, map_mul, map_mul, map_mul, coordMapAlgHom_C,
      map_pow, map_pow, map_pow, map_pow]
    have h0 := (h10 0 (Or.inl rfl)).pow (m 0)
    have h1 := (h10 1 (Or.inr rfl)).pow (m 1)
    have h2 := (h01 2 (Or.inl rfl)).pow (m 2)
    have h3 := (h01 3 (Or.inr rfl)).pow (m 3)
    have h01' : IsBihomogeneous d₁ 0
        (coordMapAlgHom R T (MvPolynomial.X 0) ^ m 0 *
          coordMapAlgHom R T (MvPolynomial.X 1) ^ m 1) := by
      convert h0.mul h1 using 1; omega
    have h23' : IsBihomogeneous 0 d₂
        (coordMapAlgHom R T (MvPolynomial.X 2) ^ m 2 *
          coordMapAlgHom R T (MvPolynomial.X 3) ^ m 3) := by
      convert h2.mul h3 using 1; omega
    have hfull : IsBihomogeneous d₁ d₂
        (coordMapAlgHom R T (MvPolynomial.X 0) ^ m 0 *
          coordMapAlgHom R T (MvPolynomial.X 1) ^ m 1 *
          (coordMapAlgHom R T (MvPolynomial.X 2) ^ m 2 *
            coordMapAlgHom R T (MvPolynomial.X 3) ^ m 3)) := by
      convert h01'.mul h23' using 1; omega
    simpa only [mul_assoc, zero_add] using (isBihomogeneous_C (P.coeff m)).mul hfull
  rw [P.as_sum, map_sum, ← mem_bihomogeneousSubmodule_iff]
  refine (BihomogeneousSubmodule R d₁ d₂).sum_mem fun m hm ↦ ?_
  rw [mem_bihomogeneousSubmodule_iff]
  rw [isBihomogeneous_def] at hP
  exact hmono m (hP m hm).1 (hP m hm).2

/-- Induced `R`-linear endomorphism of `Bihomogeneous R d₁ d₂` under `T`. -/
def coordMapBihom (R : Type*) [CommSemiring R] [Algebra ℂ R] (T : Matrix (Fin 2) (Fin 2) ℂ)
    (d₁ d₂ : ℕ) : Bihomogeneous R d₁ d₂ →ₗ[R] Bihomogeneous R d₁ d₂ where
  toFun P := ⟨coordMapAlgHom R T P.1,
    mem_bihomogeneousSubmodule_iff.mpr
      (isBihomogeneous_coordMapAlgHom R T (mem_bihomogeneousSubmodule_iff.mp P.2))⟩
  map_add' P Q := Subtype.ext (map_add (coordMapAlgHom R T) P.1 Q.1)
  map_smul' r P := Subtype.ext (map_smul (coordMapAlgHom R T) r P.1)

@[simp]
theorem coordMapBihom_coe (R : Type*) [CommSemiring R] [Algebra ℂ R]
    (T : Matrix (Fin 2) (Fin 2) ℂ) (d₁ d₂ : ℕ) (P : Bihomogeneous R d₁ d₂) :
    (coordMapBihom R T d₁ d₂ P).1 = coordMapAlgHom R T P.1 :=
  (rfl)

/-- `R`-algebra automorphism of `MvPolynomial (Fin 4) R` induced by `T : GL (Fin 2) ℂ`. -/
def coordMapEquiv (R : Type*) [CommSemiring R] [Algebra ℂ R] (T : GL (Fin 2) ℂ) :
    MvPolynomial (Fin 4) R ≃ₐ[R] MvPolynomial (Fin 4) R :=
  AlgEquiv.ofAlgHom (coordMapAlgHom R (T : Matrix (Fin 2) (Fin 2) ℂ))
    (coordMapAlgHom R ((T⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ))
    (by
      rw [← coordMapAlgHom_mul]
      simp [coordMapAlgHom_one])
    (by
      rw [← coordMapAlgHom_mul]
      simp [coordMapAlgHom_one])

@[simp]
theorem coordMapEquiv_apply (R : Type*) [CommSemiring R] [Algebra ℂ R] (T : GL (Fin 2) ℂ)
    (P : MvPolynomial (Fin 4) R) :
    coordMapEquiv R T P = coordMapAlgHom R (T : Matrix (Fin 2) (Fin 2) ℂ) P :=
  (rfl)

@[simp]
theorem coordMapEquiv_symm_apply (R : Type*) [CommSemiring R] [Algebra ℂ R] (T : GL (Fin 2) ℂ)
    (P : MvPolynomial (Fin 4) R) :
    (coordMapEquiv R T).symm P =
      coordMapAlgHom R ((T⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) P :=
  (rfl)

/-- `R`-linear equivalence on `Bihomogeneous R d₁ d₂` induced by `T : GL (Fin 2) ℂ`. -/
def coordMapBihomEquiv (R : Type*) [CommSemiring R] [Algebra ℂ R] (T : GL (Fin 2) ℂ)
    (d₁ d₂ : ℕ) : Bihomogeneous R d₁ d₂ ≃ₗ[R] Bihomogeneous R d₁ d₂ where
  toLinearMap := coordMapBihom R (T : Matrix (Fin 2) (Fin 2) ℂ) d₁ d₂
  invFun := coordMapBihom R ((T⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) d₁ d₂
  left_inv P := Subtype.ext ((coordMapEquiv R T).symm_apply_apply P.1)
  right_inv P := Subtype.ext ((coordMapEquiv R T).apply_symm_apply P.1)

@[simp]
theorem coordMapBihomEquiv_apply (R : Type*) [CommSemiring R] [Algebra ℂ R] (T : GL (Fin 2) ℂ)
    (d₁ d₂ : ℕ) (P : Bihomogeneous R d₁ d₂) :
    coordMapBihomEquiv R T d₁ d₂ P = coordMapBihom R (T : Matrix (Fin 2) (Fin 2) ℂ) d₁ d₂ P :=
  (rfl)

@[simp]
theorem coordMapBihomEquiv_symm_apply (R : Type*) [CommSemiring R] [Algebra ℂ R] (T : GL (Fin 2) ℂ)
    (d₁ d₂ : ℕ) (P : Bihomogeneous R d₁ d₂) :
    (coordMapBihomEquiv R T d₁ d₂).symm P =
      coordMapBihom R ((T⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) d₁ d₂ P :=
  (rfl)

/-- Matrix in `GL (Fin 2) ℂ` mapping `stdVec1 ↦ v₁` and `stdVec2 ↦ v₂`. -/
def coordGL (v₁ v₂ : Fin 2 → ℂ) (hp : v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0 ≠ 0) : GL (Fin 2) ℂ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero
    (Matrix.of fun i j ↦ if j = 0 then v₁ i else v₂ i)
    (by
      rw [Matrix.det_fin_two]
      simpa [mul_comm (v₂ 0) (v₁ 1)] using hp)

theorem coordGL_apply (v₁ v₂ : Fin 2 → ℂ) (hp : v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0 ≠ 0) (i j : Fin 2) :
    (coordGL v₁ v₂ hp : Matrix (Fin 2) (Fin 2) ℂ) i j = if j = 0 then v₁ i else v₂ i :=
  (rfl)

theorem eval_coordMapBihom_coordGL (v₁ v₂ : Fin 2 → ℂ) (hp : v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0 ≠ 0)
    {d₁ d₂ : ℕ} (g : Bihomogeneous ℂ d₁ d₂) (z₁ w₁ z₂ w₂ : ℂ) :
    MvPolynomial.eval ![z₁, w₁, z₂, w₂]
        (coordMapBihom ℂ (coordGL v₁ v₂ hp : Matrix (Fin 2) (Fin 2) ℂ) d₁ d₂ g).1 =
      MvPolynomial.eval ![
        v₁ 0 * z₁ + v₂ 0 * w₁,
        v₁ 1 * z₁ + v₂ 1 * w₁,
        v₁ 0 * z₂ + v₂ 0 * w₂,
        v₁ 1 * z₂ + v₂ 1 * w₂] g.1 := by
  simp [coordMapBihom_coe, coordGL_apply]

private theorem eval_coordGL_pullback (v₁ v₂ : Fin 2 → ℂ) (hp : v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0 ≠ 0)
    (t₁ t₂ : ℂ) :
    ∃ s₁ s₂ : ℂ, v₁ 0 * s₁ + v₂ 0 * s₂ = t₁ ∧ v₁ 1 * s₁ + v₂ 1 * s₂ = t₂ := by
  let T : GL (Fin 2) ℂ := coordGL v₁ v₂ hp
  let M : Matrix (Fin 2) (Fin 2) ℂ := (T : Matrix (Fin 2) (Fin 2) ℂ)
  let Minv : Matrix (Fin 2) (Fin 2) ℂ := ((T⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ)
  let s : Fin 2 → ℂ := Matrix.mulVec Minv ![t₁, t₂]
  have hMul : Matrix.mulVec M s = ![t₁, t₂] := by
    change Matrix.mulVec M (Matrix.mulVec Minv ![t₁, t₂]) = ![t₁, t₂]
    rw [Matrix.mulVec_mulVec]
    have hMM : M * Minv = 1 := by simp [M, Minv]
    rw [hMM, Matrix.one_mulVec]
  refine ⟨s 0, s 1, ?_, ?_⟩
  · have h0 := congrFun hMul 0
    simpa [M, T, Matrix.mulVec, dotProduct, Fin.sum_univ_two, coordGL_apply] using h0
  · have h1 := congrFun hMul 1
    simpa [M, T, Matrix.mulVec, dotProduct, Fin.sum_univ_two, coordGL_apply] using h1

private theorem forall_coordGL_pullback_iff (v₁ v₂ : Fin 2 → ℂ)
    (hp : v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0 ≠ 0) (P : ℂ → ℂ → Prop) :
    (∀ t₁ t₂ : ℂ, P t₁ t₂) ↔
      (∀ s₁ s₂ : ℂ, P (v₁ 0 * s₁ + v₂ 0 * s₂) (v₁ 1 * s₁ + v₂ 1 * s₂)) := by
  constructor
  · intro h s₁ s₂
    exact h _ _
  · intro h t₁ t₂
    obtain ⟨s₁, s₂, hs0, hs1⟩ := eval_coordGL_pullback v₁ v₂ hp t₁ t₂
    simpa [hs0, hs1] using h s₁ s₂

theorem satisfiesGluingId1_coordGL {v₁ v₂ : Fin 2 → ℂ} (hp : v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0 ≠ 0)
    {f : Bihomogeneous ℂ 1 1} {A : ℂ} :
    SatisfiesGluingId1 v₁ v₂ f A ↔
      SatisfiesGluingId1 stdVec1 stdVec2
        (coordMapBihomEquiv ℂ (coordGL v₁ v₂ hp) 1 1 f) A := by
  simp only [satisfiesGluingId1_iff, coordMapBihomEquiv_apply, eval_coordMapBihom_coordGL,
    stdVec1_apply_zero, stdVec1_apply_one, stdVec2_apply_zero, stdVec2_apply_one,
    mul_one, mul_zero, add_zero, zero_add]
  exact forall_coordGL_pullback_iff v₁ v₂ hp fun t₁ t₂ ↦
    MvPolynomial.eval ![v₁ 0, v₁ 1, t₁, t₂] f.1 = A * MvPolynomial.eval ![t₁, t₂, v₂ 0, v₂ 1] f.1

theorem satisfiesSectionEq4_coordGL {v₁ v₂ : Fin 2 → ℂ} (hp : v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0 ≠ 0)
    {f g : Bihomogeneous ℂ 1 1} {A c : ℂ} :
    SatisfiesSectionEq4 v₁ v₂ f A g c ↔
      SatisfiesSectionEq4 stdVec1 stdVec2
        (coordMapBihomEquiv ℂ (coordGL v₁ v₂ hp) 1 1 f) A
        (coordMapBihomEquiv ℂ (coordGL v₁ v₂ hp) 1 1 g) c := by
  rw [satisfiesSectionEq4_def, satisfiesSectionEq4_def]
  simp only [coordMapBihomEquiv_apply, eval_coordMapBihom_coordGL,
    stdVec1_apply_zero, stdVec1_apply_one, stdVec2_apply_zero, stdVec2_apply_one,
    mul_one, mul_zero, add_zero, zero_add]
  exact forall_coordGL_pullback_iff v₁ v₂ hp fun t₁ t₂ ↦
    MvPolynomial.eval ![v₁ 0, v₁ 1, t₁, t₂] g.1 - A * MvPolynomial.eval ![t₁, t₂, v₂ 0, v₂ 1] g.1 -
      A * c * MvPolynomial.eval ![t₁, t₂, v₂ 0, v₂ 1] f.1 = 0

theorem satisfiesGluingIdN_coordGL {v₁ v₂ : Fin 2 → ℂ} (hp : v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0 ≠ 0)
    {A : ℂ} {n : ℕ} {g : Bihomogeneous ℂ n n} :
    SatisfiesGluingIdN v₁ v₂ A n g ↔
      SatisfiesGluingIdN stdVec1 stdVec2 A n
        (coordMapBihomEquiv ℂ (coordGL v₁ v₂ hp) n n g) := by
  simp only [satisfiesGluingIdN_iff, coordMapBihomEquiv_apply, eval_coordMapBihom_coordGL,
    stdVec1_apply_zero, stdVec1_apply_one, stdVec2_apply_zero, stdVec2_apply_one,
    mul_one, mul_zero, add_zero, zero_add]
  exact forall_coordGL_pullback_iff v₁ v₂ hp fun t₁ t₂ ↦
    MvPolynomial.eval ![v₁ 0, v₁ 1, t₁, t₂] g.1 =
      A ^ n * MvPolynomial.eval ![t₁, t₂, v₂ 0, v₂ 1] g.1

theorem coordGL_f_ne_zero {v₁ v₂ : Fin 2 → ℂ} (hp : v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0 ≠ 0)
    {f : Bihomogeneous ℂ 1 1} (hf0 : f.1 ≠ 0) :
    (coordMapBihomEquiv ℂ (coordGL v₁ v₂ hp) 1 1 f).1 ≠ 0 := by
  intro h
  apply hf0
  have h' : coordMapEquiv ℂ (coordGL v₁ v₂ hp) f.1 = 0 := h
  exact (coordMapEquiv ℂ (coordGL v₁ v₂ hp)).injective (by simpa using h')

theorem hf_nz_coordGL_iff {v₁ v₂ : Fin 2 → ℂ} (hp : v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0 ≠ 0)
    {f : Bihomogeneous ℂ 1 1} :
    (∃ t₁ t₂ : ℂ, MvPolynomial.eval ![t₁, t₂, v₂ 0, v₂ 1] f.1 ≠ 0) ↔
      ∃ t₁ t₂ : ℂ, MvPolynomial.eval ![t₁, t₂, stdVec2 0, stdVec2 1]
        (coordMapBihomEquiv ℂ (coordGL v₁ v₂ hp) 1 1 f).1 ≠ 0 := by
  simp only [coordMapBihomEquiv_apply, eval_coordMapBihom_coordGL, stdVec2_apply_zero,
    stdVec2_apply_one, mul_zero, mul_one, zero_add]
  constructor
  · rintro ⟨t₁, t₂, ht⟩
    obtain ⟨s₁, s₂, hs0, hs1⟩ := eval_coordGL_pullback v₁ v₂ hp t₁ t₂
    refine ⟨s₁, s₂, ?_⟩
    simpa [hs0, hs1] using ht
  · rintro ⟨s₁, s₂, hs⟩
    exact ⟨v₁ 0 * s₁ + v₂ 0 * s₂, v₁ 1 * s₁ + v₂ 1 * s₂, hs⟩

/-- `ℂ`-algebra isomorphism from `MeromorphicGammaRing v₁ v₂ f A` to standard `(stdVec1, stdVec2)`
coordinates via `coordGL`. -/
def gammaRingEquivCoordGL {v₁ v₂ : Fin 2 → ℂ} (hp : v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0 ≠ 0)
    {f : Bihomogeneous ℂ 1 1} {A : ℂ} (hf1 : SatisfiesGluingId1 v₁ v₂ f A) (hf0 : f.1 ≠ 0) :
    MeromorphicGammaRing v₁ v₂ f A hf1 hf0 ≃ₐ[ℂ]
      MeromorphicGammaRing stdVec1 stdVec2
        (coordMapBihomEquiv ℂ (coordGL v₁ v₂ hp) 1 1 f) A
        ((satisfiesGluingId1_coordGL hp).mp hf1) (coordGL_f_ne_zero hp hf0) :=
  let T : GL (Fin 2) ℂ := coordGL v₁ v₂ hp
  let f' := coordMapBihomEquiv ℂ T 1 1 f
  let hf1' := (satisfiesGluingId1_coordGL hp).mp hf1
  let hf0' := coordGL_f_ne_zero hp hf0
  let eFwdFun : MeromorphicGammaRing v₁ v₂ f A hf1 hf0 →
      MeromorphicGammaRing stdVec1 stdVec2 f' A hf1' hf0' :=
    Quotient.lift
      (fun p ↦ MeromorphicGammaRing.mk hf1' hf0' p.1.1
        (coordMapBihomEquiv ℂ T p.1.1 p.1.1 p.1.2)
        ((satisfiesGluingIdN_coordGL hp).mp p.2))
      (by
        intro p q hpq
        have hq : p.1.2.1 * f.1 ^ q.1.1 = q.1.2.1 * f.1 ^ p.1.1 := by
          have hs := Quotient.sound hpq
          rw [← MeromorphicGammaRing.mk_def hf1 hf0 p.1.1 p.1.2 p.2,
            ← MeromorphicGammaRing.mk_def hf1 hf0 q.1.1 q.1.2 q.2,
            MeromorphicGammaRing.mk_eq_mk_iff] at hs
          exact hs
        rw [MeromorphicGammaRing.mk_eq_mk_iff]
        simpa [f'] using congrArg (coordMapEquiv ℂ T) hq)
  let eInvFun : MeromorphicGammaRing stdVec1 stdVec2 f' A hf1' hf0' →
      MeromorphicGammaRing v₁ v₂ f A hf1 hf0 :=
    Quotient.lift
      (fun p ↦ MeromorphicGammaRing.mk hf1 hf0 p.1.1
        ((coordMapBihomEquiv ℂ T p.1.1 p.1.1).symm p.1.2)
        ((satisfiesGluingIdN_coordGL hp).mpr (by
          rw [LinearEquiv.apply_symm_apply]
          exact p.2)))
      (by
        intro p q hpq
        have hq : p.1.2.1 * f'.1 ^ q.1.1 = q.1.2.1 * f'.1 ^ p.1.1 := by
          have hs := Quotient.sound hpq
          rw [← MeromorphicGammaRing.mk_def hf1' hf0' p.1.1 p.1.2 p.2,
            ← MeromorphicGammaRing.mk_def hf1' hf0' q.1.1 q.1.2 q.2,
            MeromorphicGammaRing.mk_eq_mk_iff] at hs
          exact hs
        rw [MeromorphicGammaRing.mk_eq_mk_iff]
        have h := congrArg (coordMapEquiv ℂ T).symm hq
        rw [map_mul, map_mul, map_pow, map_pow] at h
        have hff : (coordMapEquiv ℂ T).symm f'.1 = f.1 :=
          (coordMapEquiv ℂ T).symm_apply_apply f.1
        rw [hff] at h
        simpa [coordMapBihomEquiv_symm_apply, coordMapBihom_coe, coordMapEquiv_symm_apply] using h)
  have heFwd_mk : ∀ (n : ℕ) (g : Bihomogeneous ℂ n n) (hg : SatisfiesGluingIdN v₁ v₂ A n g),
      eFwdFun (MeromorphicGammaRing.mk hf1 hf0 n g hg) =
        MeromorphicGammaRing.mk hf1' hf0' n (coordMapBihomEquiv ℂ T n n g)
          ((satisfiesGluingIdN_coordGL hp).mp hg) := by
    intro n g hg
    rw [MeromorphicGammaRing.mk_def]
    rfl
  have heInv_mk : ∀ (n : ℕ) (g : Bihomogeneous ℂ n n)
      (hg : SatisfiesGluingIdN stdVec1 stdVec2 A n g),
      eInvFun (MeromorphicGammaRing.mk hf1' hf0' n g hg) =
        MeromorphicGammaRing.mk hf1 hf0 n ((coordMapBihomEquiv ℂ T n n).symm g)
          ((satisfiesGluingIdN_coordGL hp).mpr (by
            rw [LinearEquiv.apply_symm_apply]
            exact hg)) := by
    intro n g hg
    rw [MeromorphicGammaRing.mk_def]
    rfl
  have heFwd_eval : ∀ (x : MeromorphicGammaRing v₁ v₂ f A hf1 hf0) (z₁ w₁ z₂ w₂ : ℂ)
      (hfz : MvPolynomial.eval ![z₁, w₁, z₂, w₂] f'.1 ≠ 0),
      MeromorphicGammaRing.evalAt hf1' hf0' z₁ w₁ z₂ w₂ hfz (eFwdFun x) =
        MeromorphicGammaRing.evalAt hf1 hf0
          (v₁ 0 * z₁ + v₂ 0 * w₁) (v₁ 1 * z₁ + v₂ 1 * w₁)
          (v₁ 0 * z₂ + v₂ 0 * w₂) (v₁ 1 * z₂ + v₂ 1 * w₂)
          (by
            dsimp only [f', T] at hfz
            rw [coordMapBihomEquiv_apply, eval_coordMapBihom_coordGL] at hfz
            exact hfz) x := by
    intro x z₁ w₁ z₂ w₂ hfz
    obtain ⟨n, g, hg, rfl⟩ := MeromorphicGammaRing.exists_rep x
    rw [heFwd_mk, MeromorphicGammaRing.evalAt_mk, MeromorphicGammaRing.evalAt_mk]
    dsimp only [f', T]
    rw [coordMapBihomEquiv_apply, eval_coordMapBihom_coordGL, coordMapBihomEquiv_apply,
      eval_coordMapBihom_coordGL]
  { toFun := eFwdFun
    invFun := eInvFun
    left_inv := fun x ↦ by
      obtain ⟨n, g, hg, rfl⟩ := MeromorphicGammaRing.exists_rep x
      rw [heFwd_mk, heInv_mk, MeromorphicGammaRing.mk_eq_mk_iff, LinearEquiv.symm_apply_apply]
    right_inv := fun y ↦ by
      obtain ⟨n, g, hg, rfl⟩ := MeromorphicGammaRing.exists_rep y
      rw [heInv_mk, heFwd_mk, MeromorphicGammaRing.mk_eq_mk_iff, LinearEquiv.apply_symm_apply]
    map_mul' := fun x y ↦ by
      rw [← sub_eq_zero]
      refine MeromorphicGammaRing.eq_zero_of_forall_evalAt_eq_zero hf1' hf0' _
        fun z₁ w₁ z₂ w₂ hfz ↦ ?_
      rw [map_sub, map_mul, heFwd_eval, heFwd_eval, heFwd_eval, map_mul, sub_self]
    map_add' := fun x y ↦ by
      rw [← sub_eq_zero]
      refine MeromorphicGammaRing.eq_zero_of_forall_evalAt_eq_zero hf1' hf0' _
        fun z₁ w₁ z₂ w₂ hfz ↦ ?_
      rw [map_sub, map_add, heFwd_eval, heFwd_eval, heFwd_eval, map_add, sub_self]
    commutes' := fun c ↦ by
      rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
        ← MeromorphicGammaRing.mk_one hf1 hf0, ← MeromorphicGammaRing.mk_one hf1' hf0',
        MeromorphicGammaRing.mk_smul, MeromorphicGammaRing.mk_smul, heFwd_mk,
        MeromorphicGammaRing.mk_eq_mk_iff]
      simp }

/-! ### Diagonal Normalization to `fStd K` (`A = 1`) and `¬ hf_nz` Classification -/

private theorem smul_mkBihomogeneous11 (c α β γ δ : ℂ) :
    c • mkBihomogeneous11 α β γ δ =
      mkBihomogeneous11 (c * α) (c * β) (c * γ) (c * δ) := by
  apply Subtype.ext
  have hhom : IsBihomogeneous 1 1
      (c • mkBihomogeneous11 α β γ δ -
        mkBihomogeneous11 (c * α) (c * β) (c * γ) (c * δ)).1 :=
    mem_bihomogeneousSubmodule_iff.mp
      (c • mkBihomogeneous11 α β γ δ - mkBihomogeneous11 (c * α) (c * β) (c * γ) (c * δ)).2
  rw [← sub_eq_zero]
  refine hhom.isHomogeneous.eq_zero_of_forall_eval_eq_zero fun r ↦ ?_
  have hr : r = ![r 0, r 1, r 2, r 3] := by ext i; fin_cases i <;> rfl
  rw [hr, Submodule.coe_sub, Submodule.coe_smul_of_tower, MvPolynomial.eval_sub,
    MvPolynomial.smul_eq_C_mul, MvPolynomial.eval_mul, MvPolynomial.eval_C,
    eval_mkBihomogeneous11, eval_mkBihomogeneous11]
  ring

private theorem bihom11_eq_mk (g : Bihomogeneous ℂ 1 1) :
    g = mkBihomogeneous11
      (MvPolynomial.eval ![1, 0, 1, 0] g.1)
      (MvPolynomial.eval ![1, 0, 0, 1] g.1)
      (MvPolynomial.eval ![0, 1, 1, 0] g.1)
      (MvPolynomial.eval ![0, 1, 0, 1] g.1) := by
  apply Subtype.ext
  have hsub : IsBihomogeneous 1 1
      (g - mkBihomogeneous11
        (MvPolynomial.eval ![1, 0, 1, 0] g.1)
        (MvPolynomial.eval ![1, 0, 0, 1] g.1)
        (MvPolynomial.eval ![0, 1, 1, 0] g.1)
        (MvPolynomial.eval ![0, 1, 0, 1] g.1)).1 :=
    mem_bihomogeneousSubmodule_iff.mp
      (g - mkBihomogeneous11
        (MvPolynomial.eval ![1, 0, 1, 0] g.1)
        (MvPolynomial.eval ![1, 0, 0, 1] g.1)
        (MvPolynomial.eval ![0, 1, 1, 0] g.1)
        (MvPolynomial.eval ![0, 1, 0, 1] g.1)).2
  rw [← sub_eq_zero]
  refine hsub.isHomogeneous.eq_zero_of_forall_eval_eq_zero fun r ↦ ?_
  have hr : r = ![r 0, r 1, r 2, r 3] := by ext i; fin_cases i <;> rfl
  rw [hr, Submodule.coe_sub, MvPolynomial.eval_sub, eval_mkBihomogeneous11]
  have h1 := eval_right_linear g (r 0) (r 1) (r 2) (r 3)
  have h2 := eval_left_linear g (r 0) (r 1) 1 0
  have h3 := eval_left_linear g (r 0) (r 1) 0 1
  linear_combination h1 + r 2 * h2 + r 3 * h3

theorem coeff_w1w2_ne_zero_of_gluingId1 {f : Bihomogeneous ℂ 1 1} {A : ℂ}
    (_hA : A ≠ 0) (hf1 : SatisfiesGluingId1 stdVec1 stdVec2 f A)
    (hf_nz : ∃ t₁ t₂ : ℂ, MvPolynomial.eval ![t₁, t₂, stdVec2 0, stdVec2 1] f.1 ≠ 0) :
    MvPolynomial.eval ![0, 1, 0, 1] f.1 ≠ 0 ∧
      f = mkBihomogeneous11 (A ^ 2 * MvPolynomial.eval ![0, 1, 0, 1] f.1)
        (A * MvPolynomial.eval ![0, 1, 0, 1] f.1)
        (MvPolynomial.eval ![0, 1, 1, 0] f.1)
        (MvPolynomial.eval ![0, 1, 0, 1] f.1) := by
  have heq := bihom11_eq_mk f
  let α := MvPolynomial.eval ![1, 0, 1, 0] f.1
  let β := MvPolynomial.eval ![1, 0, 0, 1] f.1
  let γ := MvPolynomial.eval ![0, 1, 1, 0] f.1
  let δ := MvPolynomial.eval ![0, 1, 0, 1] f.1
  have h10 := satisfiesGluingId1_iff.mp hf1 1 0
  have h01 := satisfiesGluingId1_iff.mp hf1 0 1
  simp only [stdVec1_apply_zero, stdVec1_apply_one, stdVec2_apply_zero,
    stdVec2_apply_one] at h10 h01
  have hαβ : α = A * β := by simpa [α, β] using h10
  have hβδ : β = A * δ := by simpa [β, δ] using h01
  have hδ0 : δ ≠ 0 := by
    intro h0
    rcases hf_nz with ⟨t₁, t₂, ht⟩
    apply ht
    have hβ0 : β = 0 := by simp [hβδ, h0]
    rw [heq]
    simp only [stdVec2_apply_zero, stdVec2_apply_one, eval_mkBihomogeneous11]
    change α * t₁ * 0 + β * t₁ * 1 + γ * t₂ * 0 + δ * t₂ * 1 = 0
    simp [hβ0, h0]
  refine ⟨hδ0, ?_⟩
  conv_lhs => rw [heq]
  change mkBihomogeneous11 α β γ δ = mkBihomogeneous11 (A ^ 2 * δ) (A * δ) γ δ
  rw [hαβ, hβδ]
  congr 1
  ring

theorem eq_smul_w1z2_of_not_hf_nz {f : Bihomogeneous ℂ 1 1} {A : ℂ}
    (_hA : A ≠ 0) (hf1 : SatisfiesGluingId1 stdVec1 stdVec2 f A)
    (hnot : ¬ ∃ t₁ t₂ : ℂ, MvPolynomial.eval ![t₁, t₂, stdVec2 0, stdVec2 1] f.1 ≠ 0) :
    f = (MvPolynomial.eval ![0, 1, 1, 0] f.1) • mkBihomogeneous11 0 0 1 0 := by
  push Not at hnot
  have h01 := hnot 0 1
  have h10 := hnot 1 0
  simp only [stdVec2_apply_zero, stdVec2_apply_one] at h01 h10
  have hglue := satisfiesGluingId1_iff.mp hf1 1 0
  simp only [stdVec1_apply_zero, stdVec1_apply_one, stdVec2_apply_zero, stdVec2_apply_one,
    h10, mul_zero] at hglue
  rw [bihom11_eq_mk f, h01, h10, hglue, smul_mkBihomogeneous11]
  simp

/-- Diagonal `GL (Fin 2) ℂ` matrix `diag(A⁻¹, 1)` used to normalize `A` to `1`. -/
def scaleDiagGL (A : ℂ) (hA : A ≠ 0) : GL (Fin 2) ℂ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero
    (Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then A⁻¹ else if i = 1 ∧ j = 1 then 1 else 0)
    (by
      rw [Matrix.det_fin_two]
      simp [hA])

theorem scaleDiagGL_apply (A : ℂ) (hA : A ≠ 0) (i j : Fin 2) :
    (scaleDiagGL A hA : Matrix (Fin 2) (Fin 2) ℂ) i j =
      if i = 0 ∧ j = 0 then A⁻¹ else if i = 1 ∧ j = 1 then 1 else 0 :=
  (rfl)

theorem scaleDiagGL_inv (A : ℂ) (hA : A ≠ 0) :
    (scaleDiagGL A hA)⁻¹ = scaleDiagGL A⁻¹ (inv_ne_zero hA) := by
  refine inv_eq_of_mul_eq_one_left ?_
  ext i j
  change ∑ k : Fin 2, (scaleDiagGL A⁻¹ (inv_ne_zero hA) : Matrix _ _ ℂ) i k *
      (scaleDiagGL A hA : Matrix _ _ ℂ) k j = (1 : Matrix (Fin 2) (Fin 2) ℂ) i j
  fin_cases i <;> fin_cases j <;> simp [scaleDiagGL_apply, hA]

theorem eval_coordMap_scaleDiagGL (A : ℂ) (hA : A ≠ 0) {d₁ d₂ : ℕ}
    (g : Bihomogeneous ℂ d₁ d₂) (z₁ w₁ z₂ w₂ : ℂ) :
    MvPolynomial.eval ![z₁, w₁, z₂, w₂]
        (coordMapBihom ℂ (scaleDiagGL A hA : Matrix (Fin 2) (Fin 2) ℂ) d₁ d₂ g).1 =
      MvPolynomial.eval ![A⁻¹ * z₁, w₁, A⁻¹ * z₂, w₂] g.1 := by
  simp [coordMapBihom_coe, scaleDiagGL_apply]

theorem eval_coordMapEquiv_symm_scaleDiagGL (A : ℂ) (hA : A ≠ 0) (P : MvPolynomial (Fin 4) ℂ)
    (z₁ w₁ z₂ w₂ : ℂ) :
    MvPolynomial.eval ![z₁, w₁, z₂, w₂] ((coordMapEquiv ℂ (scaleDiagGL A hA)).symm P) =
      MvPolynomial.eval ![A * z₁, w₁, A * z₂, w₂] P := by
  simp [coordMapEquiv_symm_apply, scaleDiagGL_inv, scaleDiagGL_apply]

/-- Normalization of a bidegree-`(1, 1)` form `f` in `(stdVec1, stdVec2)` coordinates to
`fStd K` (`K = γ / (A * δ)`). -/
theorem normalize_to_fStd {f : Bihomogeneous ℂ 1 1} {A : ℂ} (hA : A ≠ 0)
    (hf1 : SatisfiesGluingId1 stdVec1 stdVec2 f A)
    (hf_nz : ∃ t₁ t₂ : ℂ, MvPolynomial.eval ![t₁, t₂, stdVec2 0, stdVec2 1] f.1 ≠ 0) :
    (MvPolynomial.eval ![0, 1, 0, 1] f.1)⁻¹ •
        coordMapBihomEquiv ℂ (scaleDiagGL A hA) 1 1 f =
      fStd (MvPolynomial.eval ![0, 1, 1, 0] f.1 /
        (A * MvPolynomial.eval ![0, 1, 0, 1] f.1)) := by
  obtain ⟨hδ0, hfeq⟩ := coeff_w1w2_ne_zero_of_gluingId1 hA hf1 hf_nz
  apply Subtype.ext
  have hhom : IsBihomogeneous 1 1
      ((MvPolynomial.eval ![0, 1, 0, 1] f.1)⁻¹ •
          coordMapBihomEquiv ℂ (scaleDiagGL A hA) 1 1 f -
        fStd (MvPolynomial.eval ![0, 1, 1, 0] f.1 /
          (A * MvPolynomial.eval ![0, 1, 0, 1] f.1))).1 :=
    mem_bihomogeneousSubmodule_iff.mp
      ((MvPolynomial.eval ![0, 1, 0, 1] f.1)⁻¹ •
          coordMapBihomEquiv ℂ (scaleDiagGL A hA) 1 1 f -
        fStd (MvPolynomial.eval ![0, 1, 1, 0] f.1 /
          (A * MvPolynomial.eval ![0, 1, 0, 1] f.1))).2
  rw [← sub_eq_zero]
  refine hhom.isHomogeneous.eq_zero_of_forall_eval_eq_zero fun r ↦ ?_
  have hr : r = ![r 0, r 1, r 2, r 3] := by ext i; fin_cases i <;> rfl
  rw [hr, Submodule.coe_sub, Submodule.coe_smul_of_tower, MvPolynomial.eval_sub,
    MvPolynomial.smul_eq_C_mul, MvPolynomial.eval_mul, MvPolynomial.eval_C,
    coordMapBihomEquiv_apply, eval_coordMap_scaleDiagGL, eval_fStd]
  conv_lhs => rw [hfeq]
  simp only [eval_mkBihomogeneous11]
  field_simp [hA, hδ0]
  ring

/-- `ℂ`-algebra isomorphism from `MeromorphicGammaRing stdVec1 stdVec2 f A` to
`MeromorphicGammaRing stdVec1 stdVec2 (fStd K) 1` when `hf_nz` holds. -/
def gammaRingEquivToStd {f : Bihomogeneous ℂ 1 1} {A : ℂ} (hA : A ≠ 0)
    (hf1 : SatisfiesGluingId1 stdVec1 stdVec2 f A) (hf0 : f.1 ≠ 0)
    (hf_nz : ∃ t₁ t₂ : ℂ, MvPolynomial.eval ![t₁, t₂, stdVec2 0, stdVec2 1] f.1 ≠ 0) :
    MeromorphicGammaRing stdVec1 stdVec2 f A hf1 hf0 ≃ₐ[ℂ]
      MeromorphicGammaRing stdVec1 stdVec2
        (fStd (MvPolynomial.eval ![0, 1, 1, 0] f.1 /
          (A * MvPolynomial.eval ![0, 1, 0, 1] f.1))) 1
        (satisfiesGluingId1_fStd _) (fStd_ne_zero _) :=
  let δ := MvPolynomial.eval ![0, 1, 0, 1] f.1
  let hδ0 := (coeff_w1w2_ne_zero_of_gluingId1 hA hf1 hf_nz).1
  let T := scaleDiagGL A hA
  let K := MvPolynomial.eval ![0, 1, 1, 0] f.1 / (A * δ)
  let hnorm := normalize_to_fStd hA hf1 hf_nz
  let hf1' := satisfiesGluingId1_fStd K
  let hf0' := fStd_ne_zero K
  let fwdBihom : (n : ℕ) → Bihomogeneous ℂ n n → Bihomogeneous ℂ n n :=
    fun n g ↦ (δ⁻¹ ^ n) • coordMapBihomEquiv ℂ T n n g
  let invBihom : (n : ℕ) → Bihomogeneous ℂ n n → Bihomogeneous ℂ n n :=
    fun n g ↦ (δ ^ n) • (coordMapBihomEquiv ℂ T n n).symm g
  have hfwd_f : fwdBihom 1 f = fStd K := by simpa [fwdBihom, pow_one] using hnorm
  have hinv_f : invBihom 1 (fStd K) = f := by
    have h1 := congrArg (fun x : Bihomogeneous ℂ 1 1 ↦
      δ • (coordMapBihomEquiv ℂ T 1 1).symm x) hfwd_f
    dsimp only [fwdBihom] at h1
    rw [pow_one, map_smul, smul_smul, mul_inv_cancel₀ hδ0, one_smul,
      LinearEquiv.symm_apply_apply] at h1
    simpa only [invBihom, pow_one] using h1.symm
  have hfwd_glue : ∀ {n : ℕ} {g : Bihomogeneous ℂ n n},
      SatisfiesGluingIdN stdVec1 stdVec2 A n g →
        SatisfiesGluingIdN stdVec1 stdVec2 1 n (fwdBihom n g) := by
    intro n g hg
    rw [satisfiesGluingIdN_iff] at hg ⊢
    simp only [stdVec1_apply_zero, stdVec1_apply_one, stdVec2_apply_zero,
      stdVec2_apply_one] at hg ⊢
    intro t₁ t₂
    simp only [fwdBihom, T, Submodule.coe_smul_of_tower, MvPolynomial.smul_eq_C_mul,
      MvPolynomial.eval_mul, MvPolynomial.eval_C, coordMapBihomEquiv_apply,
      eval_coordMap_scaleDiagGL, mul_zero, one_pow, one_mul]
    have hsc1 : MvPolynomial.eval ![A⁻¹ * 1, 0, A⁻¹ * t₁, t₂] g.1 =
        (A⁻¹) ^ n * 1 ^ n * MvPolynomial.eval ![1, 0, A⁻¹ * t₁, t₂] g.1 := by
      simpa [mul_one] using (mem_bihomogeneousSubmodule_iff.mp g.2).eval_scale
        A⁻¹ 1 1 0 (A⁻¹ * t₁) t₂
    rw [hsc1, one_pow, mul_one, hg (A⁻¹ * t₁) t₂,
      ← mul_assoc (A⁻¹ ^ n), ← mul_pow, inv_mul_cancel₀ hA, one_pow, one_mul]
  have hinv_glue : ∀ {n : ℕ} {g : Bihomogeneous ℂ n n},
      SatisfiesGluingIdN stdVec1 stdVec2 1 n g →
        SatisfiesGluingIdN stdVec1 stdVec2 A n (invBihom n g) := by
    intro n g hg
    rw [satisfiesGluingIdN_iff] at hg ⊢
    simp only [stdVec1_apply_zero, stdVec1_apply_one, stdVec2_apply_zero,
      stdVec2_apply_one] at hg ⊢
    intro t₁ t₂
    simp only [invBihom, T, Submodule.coe_smul_of_tower, MvPolynomial.smul_eq_C_mul,
      MvPolynomial.eval_mul, MvPolynomial.eval_C, coordMapBihomEquiv_symm_apply,
      coordMapBihom_coe, ← coordMapEquiv_symm_apply, eval_coordMapEquiv_symm_scaleDiagGL,
      mul_zero]
    have hsc1 : MvPolynomial.eval ![A * 1, 0, A * t₁, t₂] g.1 =
        A ^ n * 1 ^ n * MvPolynomial.eval ![1, 0, A * t₁, t₂] g.1 := by
      simpa [mul_one] using (mem_bihomogeneousSubmodule_iff.mp g.2).eval_scale
        A 1 1 0 (A * t₁) t₂
    rw [hsc1, one_pow, mul_one, hg (A * t₁) t₂, one_pow, one_mul]
    ring
  let eFwdFun : MeromorphicGammaRing stdVec1 stdVec2 f A hf1 hf0 →
      MeromorphicGammaRing stdVec1 stdVec2 (fStd K) 1 hf1' hf0' :=
    Quotient.lift
      (fun p ↦ MeromorphicGammaRing.mk hf1' hf0' p.1.1 (fwdBihom p.1.1 p.1.2) (hfwd_glue p.2))
      (by
        intro p q hpq
        have hq : p.1.2.1 * f.1 ^ q.1.1 = q.1.2.1 * f.1 ^ p.1.1 := by
          have hs := Quotient.sound hpq
          rw [← MeromorphicGammaRing.mk_def hf1 hf0 p.1.1 p.1.2 p.2,
            ← MeromorphicGammaRing.mk_def hf1 hf0 q.1.1 q.1.2 q.2,
            MeromorphicGammaRing.mk_eq_mk_iff] at hs
          exact hs
        rw [MeromorphicGammaRing.mk_eq_mk_iff]
        have h := congrArg (coordMapEquiv ℂ T) hq
        have hf_eq : (fStd K).1 = MvPolynomial.C δ⁻¹ * coordMapAlgHom ℂ T f.1 := by
          simpa [fwdBihom, MvPolynomial.smul_eq_C_mul] using congrArg Subtype.val hfwd_f.symm
        simp only [map_mul, map_pow, coordMapEquiv_apply] at h
        simp only [fwdBihom, Submodule.coe_smul_of_tower, MvPolynomial.smul_eq_C_mul,
          coordMapBihomEquiv_apply, coordMapBihom_coe, hf_eq, mul_pow, map_pow]
        have h' := congrArg (MvPolynomial.C δ⁻¹ ^ (p.1.1 + q.1.1) * ·) h
        simp only [pow_add] at h' ⊢
        linear_combination h')
  let eInvFun : MeromorphicGammaRing stdVec1 stdVec2 (fStd K) 1 hf1' hf0' →
      MeromorphicGammaRing stdVec1 stdVec2 f A hf1 hf0 :=
    Quotient.lift
      (fun p ↦ MeromorphicGammaRing.mk hf1 hf0 p.1.1 (invBihom p.1.1 p.1.2) (hinv_glue p.2))
      (by
        intro p q hpq
        have hq : p.1.2.1 * (fStd K).1 ^ q.1.1 = q.1.2.1 * (fStd K).1 ^ p.1.1 := by
          have hs := Quotient.sound hpq
          rw [← MeromorphicGammaRing.mk_def hf1' hf0' p.1.1 p.1.2 p.2,
            ← MeromorphicGammaRing.mk_def hf1' hf0' q.1.1 q.1.2 q.2,
            MeromorphicGammaRing.mk_eq_mk_iff] at hs
          exact hs
        rw [MeromorphicGammaRing.mk_eq_mk_iff]
        have h := congrArg (coordMapEquiv ℂ T).symm hq
        have hf_eq : f.1 = MvPolynomial.C δ * coordMapAlgHom ℂ (↑T⁻¹ : Matrix (Fin 2) (Fin 2) ℂ)
            (fStd K).1 := by
          simpa [invBihom, MvPolynomial.smul_eq_C_mul] using congrArg Subtype.val hinv_f.symm
        simp only [map_mul, map_pow, coordMapEquiv_symm_apply] at h
        simp only [invBihom, Submodule.coe_smul_of_tower, MvPolynomial.smul_eq_C_mul,
          coordMapBihomEquiv_symm_apply, coordMapBihom_coe, hf_eq, mul_pow, map_pow]
        have h' := congrArg (MvPolynomial.C δ ^ (p.1.1 + q.1.1) * ·) h
        simp only [pow_add] at h' ⊢
        linear_combination h')
  have heFwd_mk : ∀ (n : ℕ) (g : Bihomogeneous ℂ n n)
      (hg : SatisfiesGluingIdN stdVec1 stdVec2 A n g),
      eFwdFun (MeromorphicGammaRing.mk hf1 hf0 n g hg) =
        MeromorphicGammaRing.mk hf1' hf0' n (fwdBihom n g) (hfwd_glue hg) := by
    intro n g hg
    rw [MeromorphicGammaRing.mk_def]
    rfl
  have heInv_mk : ∀ (n : ℕ) (g : Bihomogeneous ℂ n n)
      (hg : SatisfiesGluingIdN stdVec1 stdVec2 1 n g),
      eInvFun (MeromorphicGammaRing.mk hf1' hf0' n g hg) =
        MeromorphicGammaRing.mk hf1 hf0 n (invBihom n g) (hinv_glue hg) := by
    intro n g hg
    rw [MeromorphicGammaRing.mk_def]
    rfl
  have hTf_eq : ∀ z₁ w₁ z₂ w₂ : ℂ,
      MvPolynomial.eval ![A⁻¹ * z₁, w₁, A⁻¹ * z₂, w₂] f.1 =
        δ * MvPolynomial.eval ![z₁, w₁, z₂, w₂] (fStd K).1 := by
    intro z₁ w₁ z₂ w₂
    have h1 := congrArg (fun g : Bihomogeneous ℂ 1 1 ↦
      MvPolynomial.eval ![z₁, w₁, z₂, w₂] g.1) hfwd_f
    dsimp only [fwdBihom, T] at h1
    rw [pow_one, Submodule.coe_smul_of_tower, MvPolynomial.smul_eq_C_mul,
      MvPolynomial.eval_mul, MvPolynomial.eval_C, coordMapBihomEquiv_apply,
      eval_coordMap_scaleDiagGL] at h1
    have h2 := congrArg (δ * ·) h1
    rw [← mul_assoc, mul_inv_cancel₀ hδ0, one_mul] at h2
    exact h2
  have heFwd_eval : ∀ (x : MeromorphicGammaRing stdVec1 stdVec2 f A hf1 hf0)
      (z₁ w₁ z₂ w₂ : ℂ) (hfz : MvPolynomial.eval ![z₁, w₁, z₂, w₂] (fStd K).1 ≠ 0),
      MeromorphicGammaRing.evalAt hf1' hf0' z₁ w₁ z₂ w₂ hfz (eFwdFun x) =
        MeromorphicGammaRing.evalAt hf1 hf0 (A⁻¹ * z₁) w₁ (A⁻¹ * z₂) w₂
          (by rw [hTf_eq]; exact mul_ne_zero hδ0 hfz) x := by
    intro x z₁ w₁ z₂ w₂ hfz
    obtain ⟨n, g, hg, rfl⟩ := MeromorphicGammaRing.exists_rep x
    rw [heFwd_mk, MeromorphicGammaRing.evalAt_mk, MeromorphicGammaRing.evalAt_mk, hTf_eq]
    dsimp only [fwdBihom, T]
    rw [Submodule.coe_smul_of_tower, MvPolynomial.smul_eq_C_mul, MvPolynomial.eval_mul,
      MvPolynomial.eval_C, coordMapBihomEquiv_apply, eval_coordMap_scaleDiagGL, mul_pow, inv_pow]
    field_simp [hδ0, hfz]
  { toFun := eFwdFun
    invFun := eInvFun
    left_inv := fun x ↦ by
      obtain ⟨n, g, hg, rfl⟩ := MeromorphicGammaRing.exists_rep x
      rw [heFwd_mk, heInv_mk, MeromorphicGammaRing.mk_eq_mk_iff]
      dsimp only [fwdBihom, invBihom]
      rw [map_smul, smul_smul, inv_pow, mul_inv_cancel₀ (pow_ne_zero n hδ0), one_smul,
        LinearEquiv.symm_apply_apply]
    right_inv := fun y ↦ by
      obtain ⟨n, g, hg, rfl⟩ := MeromorphicGammaRing.exists_rep y
      rw [heInv_mk, heFwd_mk, MeromorphicGammaRing.mk_eq_mk_iff]
      dsimp only [fwdBihom, invBihom]
      rw [map_smul, smul_smul, inv_pow, inv_mul_cancel₀ (pow_ne_zero n hδ0), one_smul,
        LinearEquiv.apply_symm_apply]
    map_mul' := fun x y ↦ by
      rw [← sub_eq_zero]
      refine MeromorphicGammaRing.eq_zero_of_forall_evalAt_eq_zero hf1' hf0' _
        fun z₁ w₁ z₂ w₂ hfz ↦ ?_
      rw [map_sub, map_mul, heFwd_eval, heFwd_eval, heFwd_eval, map_mul, sub_self]
    map_add' := fun x y ↦ by
      rw [← sub_eq_zero]
      refine MeromorphicGammaRing.eq_zero_of_forall_evalAt_eq_zero hf1' hf0' _
        fun z₁ w₁ z₂ w₂ hfz ↦ ?_
      rw [map_sub, map_add, heFwd_eval, heFwd_eval, heFwd_eval, map_add, sub_self]
    commutes' := fun c ↦ by
      rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
        ← MeromorphicGammaRing.mk_one hf1 hf0, ← MeromorphicGammaRing.mk_one hf1' hf0',
        MeromorphicGammaRing.mk_smul, MeromorphicGammaRing.mk_smul, heFwd_mk,
        MeromorphicGammaRing.mk_eq_mk_iff]
      simp [fwdBihom] }

end

end Papers.arxiv_0804_0117
