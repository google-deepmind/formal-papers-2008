module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. E. Mironov, "On a Commutative Ring of
   Two Variable Differential Operators with Matrix Coefficients", arXiv:0804.0117 (v1),
   https://arxiv.org/abs/0804.0117. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.AlgebraicGeometry.HodgeStructure.SiegelSpace.Basic
public import PaperLib.AlgebraicGeometry.ThetaFunction.Analytic
public import PaperLib.AlgebraicGeometry.ThetaFunction.Koizumi
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
public import Papers.arxiv_0804_0117.AnalyticDiffOp

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-!
# General Baker–Akhiezer Construction, Operator Order Filtration, and Rank Formulas

This module formalizes the general construction and rank theory from Section 1 and Section 2.1 of
A. E. Mironov, *On a Commutative Ring of Two Variable Differential Operators with Matrix
Coefficients* (`arXiv:0804.0117v1`, `main.tex:172–192, 280–466`):

* the general uniqueness-implies-freeness criterion (`main.tex:298–314`), spectral ring closure
  (`main.tex:314–324`), and pairwise commutativity of eigen-operators (`main.tex:176–192`);
* the `AnalyticGerm2 p₀`-module structure and order filtration `DiffOp2.orderSubmodule p₀ m` on
  `DiffOp2 p₀`, with exact rank `(m + 1) * (m + 2) / 2` (`m * (m + 1) / 2` for order `≤ m - 1`);
* the rank formula `(3)` (`main.tex:391–406`) for rank-2 filtered modules generated in orders `1`
  and `m₀`, together with the `g = 2`, `m₀ = 2` identity (`m ^ 2`);
* the Nakayashiki Riemann theta quotient periodicity (`main.tex:411–436`) via
  `AlgebraicGeometry.riemannTheta` on `Matrix.SiegelUpperHalfSpace (Fin g)`, and the
  graded-freeness remark (`main.tex:458–466`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open Filter Finset Topology

namespace Papers.arxiv_0804_0117

/-! ### General uniqueness-implies-freeness and commutativity (Section 2.1) -/

section GeneralConstruction

/-- Left multiplication of a `Matrix k k R` on `Fin k → M` over an arbitrary ring `R`. -/
def matrixRingOpMulVec {k : ℕ} {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (D : Matrix (Fin k) (Fin k) R) (ψ : Fin k → M) (i : Fin k) : M :=
  ∑ j : Fin k, D i j • ψ j

/-- Unfolding identity for `matrixRingOpMulVec`. -/
theorem matrixRingOpMulVec_def {k : ℕ} {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (D : Matrix (Fin k) (Fin k) R) (ψ : Fin k → M) :
    matrixRingOpMulVec D ψ = fun i ↦ ∑ j : Fin k, D i j • ψ j :=
  (rfl)

@[simp]
theorem matrixRingOpMulVec_apply {k : ℕ} {R M : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] (D : Matrix (Fin k) (Fin k) R) (ψ : Fin k → M) (i : Fin k) :
    matrixRingOpMulVec D ψ i = ∑ j : Fin k, D i j • ψ j :=
  (rfl)

theorem matrixRingOpMulVec_add {k : ℕ} {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (D₁ D₂ : Matrix (Fin k) (Fin k) R) (ψ : Fin k → M) :
    matrixRingOpMulVec (D₁ + D₂) ψ =
      matrixRingOpMulVec D₁ ψ + matrixRingOpMulVec D₂ ψ := by
  ext i
  simp [matrixRingOpMulVec_apply, add_smul, Finset.sum_add_distrib]

theorem matrixRingOpMulVec_mul {k : ℕ} {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (D₁ D₂ : Matrix (Fin k) (Fin k) R) (ψ : Fin k → M) :
    matrixRingOpMulVec (D₁ * D₂) ψ =
      matrixRingOpMulVec D₁ (matrixRingOpMulVec D₂ ψ) := by
  ext i
  simp only [matrixRingOpMulVec_apply, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum,
    mul_smul]
  rw [Finset.sum_comm]

/-- **Uniqueness implies freeness** (`main.tex:303–314`): if an equation `D *ᵥ ψ = y` has a
unique matrix solution `D : Matrix (Fin k) (Fin k) R`, then `ψ₀, …, ψ_{k-1}` are
`R`-linearly independent (forming a basis of the `R`-module they generate). -/
theorem linearIndependent_of_unique_matrix_solution {k : ℕ} {R M : Type*} [Ring R]
    [AddCommGroup M] [Module R M] (ψ : Fin k → M) (D₀ : Matrix (Fin k) (Fin k) R) (y : Fin k → M)
    (hD₀ : matrixRingOpMulVec D₀ ψ = y)
    (huniq : ∀ D : Matrix (Fin k) (Fin k) R, matrixRingOpMulVec D ψ = y → D = D₀) :
    LinearIndependent R ψ := by
  rw [linearIndependent_iff']
  intro s d hsum j hjs
  let d' : Fin k → R := fun i ↦ if i ∈ s then d i else 0
  let dMat : Matrix (Fin k) (Fin k) R := Matrix.of fun _ col ↦ d' col
  have hdMat_mul : matrixRingOpMulVec dMat ψ = 0 := by
    ext i
    simp only [matrixRingOpMulVec_apply, dMat, Matrix.of_apply, d', ite_smul, zero_smul,
      Finset.sum_ite_mem, Finset.univ_inter, Pi.zero_apply]
    exact hsum
  have heq : D₀ + dMat = D₀ := huniq (D₀ + dMat) (by
    rw [matrixRingOpMulVec_add, hD₀, hdMat_mul, add_zero])
  have hd0 : dMat j j = 0 := by
    have h1 : D₀ j j + dMat j j = D₀ j j := congrFun (congrFun heq j) j
    exact add_eq_left.mp h1
  simpa [dMat, d', hjs] using hd0

/-- **Spectral closure** (`main.tex:314–324`): if the action of `a : A` on `M` commutes with `R`
and `Da *ᵥ ψ = a • ψ`, then `a • ψ₀` remains in the `R`-span of `ψ` for all `ψ₀` in that
span. -/
theorem smul_mem_span_of_matrix_eigen {k : ℕ} {R A M : Type*} [Ring R] [CommRing A]
    [AddCommGroup M] [Module R M] [Module A M]
    (hcomm : ∀ (a : A) (r : R) (m : M), r • (a • m) = a • (r • m))
    (ψ : Fin k → M) (a : A) (Da : Matrix (Fin k) (Fin k) R)
    (heig : matrixRingOpMulVec Da ψ = fun i ↦ a • ψ i)
    {ψ₀ : M} (hψ₀ : ψ₀ ∈ Submodule.span R (Set.range ψ)) :
    a • ψ₀ ∈ Submodule.span R (Set.range ψ) := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hψ₀
  · rintro _ ⟨i, rfl⟩
    have hi := congrFun heig i
    rw [← hi, matrixRingOpMulVec_apply]
    exact Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · rw [smul_zero]
    exact Submodule.zero_mem _
  · intro x y _ _ hx hy
    rw [smul_add]
    exact Submodule.add_mem _ hx hy
  · intro r x _ hx
    rw [← hcomm]
    exact Submodule.smul_mem _ r hx

/-- **Ring embedding and pairwise commutativity** (`main.tex:176–192`): if for every `a ∈ A`
there is a unique `D(a) ∈ Matrix (Fin k) (Fin k) R` with `D(a) *ᵥ ψ = a • ψ` (where `A`
commutes with `R`), then `D` is a ring homomorphism and `[D(a), D(b)] = 0` for all `a, b`. -/
def ringHomOfUniqueMatrixEigen {k : ℕ} {R A M : Type*} [Ring R] [CommRing A]
    [AddCommGroup M] [Module R M] [Module A M]
    (hcomm : ∀ (a : A) (r : R) (m : M), r • (a • m) = a • (r • m))
    (ψ : Fin k → M) (D : A → Matrix (Fin k) (Fin k) R)
    (heig : ∀ a : A, matrixRingOpMulVec (D a) ψ = fun i ↦ a • ψ i)
    (huniq : ∀ (a : A) (M' : Matrix (Fin k) (Fin k) R),
      matrixRingOpMulVec M' ψ = (fun i ↦ a • ψ i) → M' = D a) :
    A →+* Matrix (Fin k) (Fin k) R where
  toFun := D
  map_one' := (huniq 1 (1 : Matrix (Fin k) (Fin k) R) (by
    ext i
    simp [matrixRingOpMulVec_apply, Matrix.one_apply])).symm
  map_mul' a b := by
    refine (huniq (a * b) (D a * D b) ?_).symm
    ext i
    rw [matrixRingOpMulVec_mul, heig b, matrixRingOpMulVec_apply]
    have hsmul : ∀ j, (D a) i j • (b • ψ j) = b • ((D a) i j • ψ j) :=
      fun j ↦ hcomm b ((D a) i j) (ψ j)
    simp only [hsmul, ← Finset.smul_sum]
    have ha := congrFun (heig a) i
    rw [matrixRingOpMulVec_apply] at ha
    rw [ha, ← mul_smul, mul_comm b a]
  map_zero' := (huniq 0 0 (by ext i; simp [matrixRingOpMulVec_apply])).symm
  map_add' a b := (huniq (a + b) (D a + D b) (by
    ext i
    rw [matrixRingOpMulVec_add, Pi.add_apply, heig a, heig b, add_smul])).symm

@[simp]
theorem ringHomOfUniqueMatrixEigen_apply {k : ℕ} {R A M : Type*} [Ring R] [CommRing A]
    [AddCommGroup M] [Module R M] [Module A M]
    (hcomm : ∀ (a : A) (r : R) (m : M), r • (a • m) = a • (r • m))
    (ψ : Fin k → M) (D : A → Matrix (Fin k) (Fin k) R)
    (heig : ∀ a : A, matrixRingOpMulVec (D a) ψ = fun i ↦ a • ψ i)
    (huniq : ∀ (a : A) (M' : Matrix (Fin k) (Fin k) R),
      matrixRingOpMulVec M' ψ = (fun i ↦ a • ψ i) → M' = D a) (a : A) :
    ringHomOfUniqueMatrixEigen hcomm ψ D heig huniq a = D a :=
  (rfl)

theorem commute_of_uniqueMatrixEigen {k : ℕ} {R A M : Type*} [Ring R] [CommRing A]
    [AddCommGroup M] [Module R M] [Module A M]
    (hcomm : ∀ (a : A) (r : R) (m : M), r • (a • m) = a • (r • m))
    (ψ : Fin k → M) (D : A → Matrix (Fin k) (Fin k) R)
    (heig : ∀ a : A, matrixRingOpMulVec (D a) ψ = fun i ↦ a • ψ i)
    (huniq : ∀ (a : A) (M' : Matrix (Fin k) (Fin k) R),
      matrixRingOpMulVec M' ψ = (fun i ↦ a • ψ i) → M' = D a) (a b : A) :
    D a * D b = D b * D a := by
  let f := ringHomOfUniqueMatrixEigen hcomm ψ D heig huniq
  change f a * f b = f b * f a
  rw [← map_mul, ← map_mul, mul_comm]

end GeneralConstruction

/-! ### Order filtration and rank of `DiffOp2` -/

namespace DiffOp2

/-- Left `AnalyticGerm2 p₀`-module structure on `DiffOp2 p₀` acting pointwise on coefficients. -/
noncomputable instance instModuleGerm (p₀ : ℂ × ℂ) : Module (AnalyticGerm2 p₀) (DiffOp2 p₀) where
  smul a D := ⟨a • D.coeffs⟩
  one_smul _ := DiffOp2.ext (one_smul _ _)
  mul_smul _ _ _ := DiffOp2.ext (mul_smul _ _ _)
  smul_zero _ := DiffOp2.ext (smul_zero _)
  smul_add _ _ _ := DiffOp2.ext (smul_add _ _ _)
  add_smul _ _ _ := DiffOp2.ext (add_smul _ _ _)
  zero_smul _ := DiffOp2.ext (zero_smul _ _)

/-- Extensionality for `DiffOp2 p₀` in terms of `coeff i j`. -/
theorem ext_coeff {p₀ : ℂ × ℂ} {D₁ D₂ : DiffOp2 p₀}
    (h : ∀ i j : ℕ, D₁.coeff i j = D₂.coeff i j) : D₁ = D₂ :=
  DiffOp2.ext (Finsupp.ext fun ⟨i, j⟩ ↦ by simpa only [coeff_def] using h i j)

@[simp]
theorem coeffs_smul_germ (p₀ : ℂ × ℂ) (a : AnalyticGerm2 p₀) (D : DiffOp2 p₀) :
    (a • D).coeffs = a • D.coeffs :=
  (rfl)

@[simp]
theorem coeff_smul_germ (p₀ : ℂ × ℂ) (a : AnalyticGerm2 p₀) (D : DiffOp2 p₀) (i j : ℕ) :
    (a • D).coeff i j = a * D.coeff i j := by
  rw [coeff_def, coeff_def, coeffs_smul_germ, Finsupp.smul_apply, smul_eq_mul]

@[simp]
theorem coeff_smul (p₀ : ℂ × ℂ) (c : ℂ) (D : DiffOp2 p₀) (i j : ℕ) :
    (c • D).coeff i j = c • D.coeff i j := by
  rw [coeff_def, coeff_def, coeffs_smul, Finsupp.smul_apply]

@[simp]
theorem coeff_zero (p₀ : ℂ × ℂ) (i j : ℕ) : (0 : DiffOp2 p₀).coeff i j = 0 := by
  rw [coeff_def, coeffs_zero, Finsupp.zero_apply]

@[simp]
theorem coeff_add (p₀ : ℂ × ℂ) (D₁ D₂ : DiffOp2 p₀) (i j : ℕ) :
    (D₁ + D₂).coeff i j = D₁.coeff i j + D₂.coeff i j := by
  rw [coeff_def, coeff_def, coeff_def, coeffs_add, Finsupp.add_apply]

@[simp]
theorem coeff_neg (p₀ : ℂ × ℂ) (D : DiffOp2 p₀) (i j : ℕ) :
    (-D).coeff i j = -D.coeff i j := by
  have h := congrArg (fun E : DiffOp2 p₀ ↦ E.coeff i j) (add_neg_cancel D)
  rw [coeff_add, coeff_zero] at h
  exact eq_neg_of_add_eq_zero_right h

@[simp]
theorem coeff_sub (p₀ : ℂ × ℂ) (D₁ D₂ : DiffOp2 p₀) (i j : ℕ) :
    (D₁ - D₂).coeff i j = D₁.coeff i j - D₂.coeff i j := by
  rw [sub_eq_add_neg, coeff_add, coeff_neg, sub_eq_add_neg]

theorem coeff_sum {ι : Type*} (p₀ : ℂ × ℂ) (s : Finset ι) (F : ι → DiffOp2 p₀) (i j : ℕ) :
    (∑ x ∈ s, F x).coeff i j = ∑ x ∈ s, (F x).coeff i j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih => simp [Finset.sum_insert hx, ih]

private lemma ofGerm_mul_monomial (p₀ : ℂ × ℂ) (a b : AnalyticGerm2 p₀) (i j : ℕ) :
    ofGerm p₀ a * monomial p₀ i j b = monomial p₀ i j (a * b) := by
  apply eq_of_toEnd_apply_eq p₀
  intro φ
  rw [map_mul, mul_apply_eq_comp, toEnd_monomial, toEnd_ofGerm, toEnd_monomial, mul_assoc]

private lemma smul_germ_monomial (p₀ : ℂ × ℂ) (a b : AnalyticGerm2 p₀) (i j : ℕ) :
    a • monomial p₀ i j b = monomial p₀ i j (a * b) := by
  apply ext_coeff
  intro k l
  rw [coeff_smul_germ, coeff_monomial, coeff_monomial]
  split_ifs <;> simp

theorem smul_germ_eq_ofGerm_mul (p₀ : ℂ × ℂ) (a : AnalyticGerm2 p₀) (D : DiffOp2 p₀) :
    a • D = ofGerm p₀ a * D := by
  have hD := sum_monomial_eq p₀ D
  conv_lhs => rw [hD, Finset.smul_sum]
  conv_rhs => rw [hD, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ij _ ↦ ?_
  rw [smul_germ_monomial, ofGerm_mul_monomial]

theorem isScalarTower_complex_germ (p₀ : ℂ × ℂ) :
    IsScalarTower ℂ (AnalyticGerm2 p₀) (DiffOp2 p₀) := by
  constructor
  intro c a D
  apply ext_coeff
  intro i j
  rw [coeff_smul_germ, coeff_smul, coeff_smul_germ, smul_mul_assoc]

theorem order_add_le (p₀ : ℂ × ℂ) (D₁ D₂ : DiffOp2 p₀) :
    (D₁ + D₂).order ≤ max D₁.order D₂.order := by
  rw [order_def, order_def, order_def]
  refine Finset.sup_le fun ij hij ↦ ?_
  rw [coeffs_add] at hij
  rcases Finset.mem_union.mp (Finsupp.support_add hij) with h1 | h2
  · exact le_trans (Finset.le_sup (f := fun kl : ℕ × ℕ ↦ kl.1 + kl.2) h1) (le_max_left _ _)
  · exact le_trans (Finset.le_sup (f := fun kl : ℕ × ℕ ↦ kl.1 + kl.2) h2) (le_max_right _ _)

theorem order_smul_germ_le (p₀ : ℂ × ℂ) (a : AnalyticGerm2 p₀) (D : DiffOp2 p₀) :
    (a • D).order ≤ D.order := by
  rw [order_def, order_def]
  refine Finset.sup_le fun ij hij ↦ ?_
  rw [coeffs_smul_germ] at hij
  exact Finset.le_sup (f := fun kl : ℕ × ℕ ↦ kl.1 + kl.2) (Finsupp.support_smul hij)

theorem order_smul_le (p₀ : ℂ × ℂ) (c : ℂ) (D : DiffOp2 p₀) :
    (c • D).order ≤ D.order := by
  rw [order_def, order_def]
  refine Finset.sup_le fun ij hij ↦ ?_
  rw [coeffs_smul] at hij
  exact Finset.le_sup (f := fun kl : ℕ × ℕ ↦ kl.1 + kl.2) (Finsupp.support_smul hij)

theorem order_le_iff (p₀ : ℂ × ℂ) (D : DiffOp2 p₀) (m : ℕ) :
    D.order ≤ m ↔ ∀ i j : ℕ, m < i + j → D.coeff i j = 0 := by
  rw [order_def, Finset.sup_le_iff]
  constructor
  · intro h i j hij
    rw [coeff_def]
    by_contra hne
    have hm := h (i, j) (Finsupp.mem_support_iff.mpr hne)
    omega
  · intro h ⟨i, j⟩ hij
    by_contra hlt
    exact (Finsupp.mem_support_iff.mp hij) (by simpa only [coeff_def] using h i j (by omega))

private lemma order_sum_le {ι : Type*} (p₀ : ℂ × ℂ) (s : Finset ι) (F : ι → DiffOp2 p₀)
    (m : ℕ) (hF : ∀ x ∈ s, (F x).order ≤ m) : (∑ x ∈ s, F x).order ≤ m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.sum_insert hx]
    exact (order_add_le p₀ _ _).trans
      (max_le (hF x (Finset.mem_insert_self x s))
        (ih fun y hy ↦ hF y (Finset.mem_insert_of_mem hy)))

theorem dx_mul_monomial (p₀ : ℂ × ℂ) (k l : ℕ) (b : AnalyticGerm2 p₀) :
    dx p₀ * monomial p₀ k l b =
      monomial p₀ (k + 1) l b + monomial p₀ k l (partialX p₀ b) := by
  rw [monomial_eq_ofGerm_mul_dx_pow_mul_dy_pow p₀ k l b,
    monomial_eq_ofGerm_mul_dx_pow_mul_dy_pow p₀ (k + 1) l b,
    monomial_eq_ofGerm_mul_dx_pow_mul_dy_pow p₀ k l (partialX p₀ b)]
  calc dx p₀ * (ofGerm p₀ b * dx p₀ ^ k * dy p₀ ^ l)
      = ((dx p₀ * ofGerm p₀ b) * dx p₀ ^ k) * dy p₀ ^ l := by simp only [mul_assoc]
    _ = ((ofGerm p₀ b * dx p₀ + ofGerm p₀ (partialX p₀ b)) * dx p₀ ^ k) * dy p₀ ^ l := by
        rw [dx_mul_ofGerm]
    _ = ofGerm p₀ b * (dx p₀ * dx p₀ ^ k) * dy p₀ ^ l +
          ofGerm p₀ (partialX p₀ b) * dx p₀ ^ k * dy p₀ ^ l := by
        simp only [add_mul, mul_assoc]
    _ = ofGerm p₀ b * dx p₀ ^ (k + 1) * dy p₀ ^ l +
          ofGerm p₀ (partialX p₀ b) * dx p₀ ^ k * dy p₀ ^ l := by
        rw [← pow_succ']

theorem dy_mul_monomial (p₀ : ℂ × ℂ) (k l : ℕ) (b : AnalyticGerm2 p₀) :
    dy p₀ * monomial p₀ k l b =
      monomial p₀ k (l + 1) b + monomial p₀ k l (partialY p₀ b) := by
  have hcomm : dy p₀ * dx p₀ ^ k = dx p₀ ^ k * dy p₀ :=
    (Commute.pow_right (dx_dy_comm p₀).symm k).eq
  rw [monomial_eq_ofGerm_mul_dx_pow_mul_dy_pow p₀ k l b,
    monomial_eq_ofGerm_mul_dx_pow_mul_dy_pow p₀ k (l + 1) b,
    monomial_eq_ofGerm_mul_dx_pow_mul_dy_pow p₀ k l (partialY p₀ b)]
  calc dy p₀ * (ofGerm p₀ b * dx p₀ ^ k * dy p₀ ^ l)
      = ((dy p₀ * ofGerm p₀ b) * dx p₀ ^ k) * dy p₀ ^ l := by simp only [mul_assoc]
    _ = ((ofGerm p₀ b * dy p₀ + ofGerm p₀ (partialY p₀ b)) * dx p₀ ^ k) * dy p₀ ^ l := by
        rw [dy_mul_ofGerm]
    _ = ofGerm p₀ b * (dy p₀ * dx p₀ ^ k) * dy p₀ ^ l +
          ofGerm p₀ (partialY p₀ b) * dx p₀ ^ k * dy p₀ ^ l := by
        simp only [add_mul, mul_assoc]
    _ = ofGerm p₀ b * dx p₀ ^ k * (dy p₀ * dy p₀ ^ l) +
          ofGerm p₀ (partialY p₀ b) * dx p₀ ^ k * dy p₀ ^ l := by
        rw [hcomm]; simp only [mul_assoc]
    _ = ofGerm p₀ b * dx p₀ ^ k * dy p₀ ^ (l + 1) +
          ofGerm p₀ (partialY p₀ b) * dx p₀ ^ k * dy p₀ ^ l := by
        rw [← pow_succ']

private lemma order_dx_mul_le (p₀ : ℂ × ℂ) (D : DiffOp2 p₀) :
    (dx p₀ * D).order ≤ D.order + 1 := by
  have hD := sum_monomial_eq p₀ D
  conv_lhs => rw [hD, Finset.mul_sum]
  refine order_sum_le p₀ D.coeffs.support _ (D.order + 1) fun kl hkl ↦ ?_
  have hle : kl.1 + kl.2 ≤ D.order := by
    rw [order_def]; exact Finset.le_sup (f := fun ab : ℕ × ℕ ↦ ab.1 + ab.2) hkl
  rw [dx_mul_monomial]
  refine (order_add_le p₀ _ _).trans (max_le ?_ ?_)
  · exact (order_monomial_le p₀ (kl.1 + 1) kl.2 _).trans (by omega)
  · exact (order_monomial_le p₀ kl.1 kl.2 _).trans (by omega)

private lemma order_dy_mul_le (p₀ : ℂ × ℂ) (D : DiffOp2 p₀) :
    (dy p₀ * D).order ≤ D.order + 1 := by
  have hD := sum_monomial_eq p₀ D
  conv_lhs => rw [hD, Finset.mul_sum]
  refine order_sum_le p₀ D.coeffs.support _ (D.order + 1) fun kl hkl ↦ ?_
  have hle : kl.1 + kl.2 ≤ D.order := by
    rw [order_def]; exact Finset.le_sup (f := fun ab : ℕ × ℕ ↦ ab.1 + ab.2) hkl
  rw [dy_mul_monomial]
  refine (order_add_le p₀ _ _).trans (max_le ?_ ?_)
  · exact (order_monomial_le p₀ kl.1 (kl.2 + 1) _).trans (by omega)
  · exact (order_monomial_le p₀ kl.1 kl.2 _).trans (by omega)

private lemma order_dx_pow_mul_le (p₀ : ℂ × ℂ) (i : ℕ) (D : DiffOp2 p₀) :
    (dx p₀ ^ i * D).order ≤ i + D.order := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ', mul_assoc]
    exact (order_dx_mul_le p₀ _).trans (by omega)

private lemma order_dy_pow_mul_le (p₀ : ℂ × ℂ) (j : ℕ) (D : DiffOp2 p₀) :
    (dy p₀ ^ j * D).order ≤ j + D.order := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', mul_assoc]
    exact (order_dy_mul_le p₀ _).trans (by omega)

theorem order_mul_le (p₀ : ℂ × ℂ) (D₁ D₂ : DiffOp2 p₀) :
    (D₁ * D₂).order ≤ D₁.order + D₂.order := by
  have hD₁ := sum_monomial_eq p₀ D₁
  conv_lhs => rw [hD₁, Finset.sum_mul]
  refine order_sum_le p₀ D₁.coeffs.support _ (D₁.order + D₂.order) fun ij hij ↦ ?_
  have hle : ij.1 + ij.2 ≤ D₁.order := by
    rw [order_def]; exact Finset.le_sup (f := fun ab : ℕ × ℕ ↦ ab.1 + ab.2) hij
  rw [monomial_eq_ofGerm_mul_dx_pow_mul_dy_pow, mul_assoc, mul_assoc, ← smul_germ_eq_ofGerm_mul]
  have h1 : (D₁.coeff ij.1 ij.2 • (dx p₀ ^ ij.1 * (dy p₀ ^ ij.2 * D₂))).order ≤
      (dx p₀ ^ ij.1 * (dy p₀ ^ ij.2 * D₂)).order := order_smul_germ_le p₀ _ _
  have h2 : (dx p₀ ^ ij.1 * (dy p₀ ^ ij.2 * D₂)).order ≤ ij.1 + (dy p₀ ^ ij.2 * D₂).order :=
    order_dx_pow_mul_le p₀ ij.1 _
  have h3 : (dy p₀ ^ ij.2 * D₂).order ≤ ij.2 + D₂.order :=
    order_dy_pow_mul_le p₀ ij.2 D₂
  omega

/-- The `AnalyticGerm2 p₀`-submodule of two-variable differential operators of total order `≤ m`.
-/
def orderSubmodule (p₀ : ℂ × ℂ) (m : ℕ) : Submodule (AnalyticGerm2 p₀) (DiffOp2 p₀) where
  carrier := { D | D.order ≤ m }
  zero_mem' := by simp
  add_mem' h₁ h₂ := (order_add_le p₀ _ _).trans (max_le h₁ h₂)
  smul_mem' a _ h := (order_smul_germ_le p₀ a _).trans h

/-- Unfolding identity for `DiffOp2.orderSubmodule`. -/
theorem orderSubmodule_def (p₀ : ℂ × ℂ) (m : ℕ) :
    (orderSubmodule p₀ m : Set (DiffOp2 p₀)) = { D | D.order ≤ m } :=
  (rfl)

@[simp]
theorem mem_orderSubmodule_iff {p₀ : ℂ × ℂ} {m : ℕ} {D : DiffOp2 p₀} :
    D ∈ orderSubmodule p₀ m ↔ D.order ≤ m :=
  Iff.rfl

theorem orderSubmodule_mono (p₀ : ℂ × ℂ) {m n : ℕ} (hmn : m ≤ n) :
    orderSubmodule p₀ m ≤ orderSubmodule p₀ n :=
  fun _ h ↦ le_trans h hmn

theorem dx_mem_orderSubmodule (p₀ : ℂ × ℂ) : dx p₀ ∈ orderSubmodule p₀ 1 := by
  rw [mem_orderSubmodule_iff, dx_def]
  exact order_monomial_le p₀ 1 0 1

theorem dy_mem_orderSubmodule (p₀ : ℂ × ℂ) : dy p₀ ∈ orderSubmodule p₀ 1 := by
  rw [mem_orderSubmodule_iff, dy_def]
  exact order_monomial_le p₀ 0 1 1

theorem mul_mem_orderSubmodule {p₀ : ℂ × ℂ} {m n : ℕ} {D₁ D₂ : DiffOp2 p₀}
    (h₁ : D₁ ∈ orderSubmodule p₀ m) (h₂ : D₂ ∈ orderSubmodule p₀ n) :
    D₁ * D₂ ∈ orderSubmodule p₀ (m + n) :=
  (order_mul_le p₀ D₁ D₂).trans (Nat.add_le_add h₁ h₂)

/-- Linear equivalence identifying `DiffOp2.orderSubmodule p₀ m` with coefficient arrays
indexed by `{ ij : ℕ × ℕ // ij.1 + ij.2 ≤ m }`. -/
noncomputable def orderSubmoduleLinearEquiv (p₀ : ℂ × ℂ) (m : ℕ) :
    orderSubmodule p₀ m ≃ₗ[AnalyticGerm2 p₀]
      ({ ij : ℕ × ℕ // ij.1 + ij.2 ≤ m } → AnalyticGerm2 p₀) where
  toFun D ij := D.1.coeff ij.1.1 ij.1.2
  map_add' D₁ D₂ := by ext ij; simp
  map_smul' a D := by ext ij; simp
  invFun c := ⟨∑ ij ∈ (Finset.range (m + 1) ×ˢ Finset.range (m + 1)).filter
      (fun ij : ℕ × ℕ ↦ ij.1 + ij.2 ≤ m),
      monomial p₀ ij.1 ij.2 (if h : ij.1 + ij.2 ≤ m then c ⟨ij, h⟩ else 0), by
    rw [mem_orderSubmodule_iff]
    refine Submodule.sum_mem (orderSubmodule p₀ m) (fun ij hij ↦ ?_)
    rw [mem_orderSubmodule_iff]
    rw [Finset.mem_filter] at hij
    exact (order_monomial_le p₀ ij.1 ij.2 _).trans hij.2⟩
  left_inv D := by
    refine Subtype.ext (ext_coeff fun i j ↦ ?_)
    classical
    dsimp only
    rw [coeff_sum]
    by_cases hij : i + j ≤ m
    · have hmem : (i, j) ∈ (Finset.range (m + 1) ×ˢ Finset.range (m + 1)).filter
          (fun ij : ℕ × ℕ ↦ ij.1 + ij.2 ≤ m) := by
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        exact ⟨⟨by omega, by omega⟩, hij⟩
      rw [Finset.sum_eq_single (i, j)]
      · simp [hij]
      · intro kl _ hne
        rw [coeff_monomial]
        exact ite_eq_right_iff.mpr fun h ↦ absurd h hne
      · intro hnot; exact absurd hmem hnot
    · have hD0 : D.1.coeff i j = 0 :=
        (order_le_iff p₀ D.1 m).mp D.2 i j (by omega)
      rw [hD0]
      refine Finset.sum_eq_zero fun kl hkl ↦ ?_
      rw [Finset.mem_filter] at hkl
      rw [coeff_monomial]
      exact ite_eq_right_iff.mpr fun heq ↦ by
        have hsum : kl.1 + kl.2 = i + j := congrArg (fun p : ℕ × ℕ ↦ p.1 + p.2) heq
        exact absurd (hsum ▸ hkl.2) hij
  right_inv c := by
    ext ⟨⟨i, j⟩, hij⟩
    classical
    dsimp only
    rw [coeff_sum]
    have hmem : (i, j) ∈ (Finset.range (m + 1) ×ˢ Finset.range (m + 1)).filter
        (fun kl : ℕ × ℕ ↦ kl.1 + kl.2 ≤ m) := by
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      exact ⟨⟨by omega, by omega⟩, hij⟩
    rw [Finset.sum_eq_single (i, j)]
    · simp [hij]
    · intro kl _ hne
      rw [coeff_monomial]
      exact ite_eq_right_iff.mpr fun h ↦ absurd h hne
    · intro hnot; exact absurd hmem hnot

private def triangleFinset (m : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (m + 1) ×ˢ Finset.range (m + 1)).filter (fun ij : ℕ × ℕ ↦ ij.1 + ij.2 ≤ m)

private theorem card_triangleFinset (m : ℕ) :
    (triangleFinset m).card = (m + 1) * (m + 2) / 2 := by
  induction m with
  | zero => decide
  | succ m ih =>
    have hsplit : triangleFinset (m + 1) =
        triangleFinset m ∪ (Finset.range (m + 2)).image (fun i ↦ (i, m + 1 - i)) := by
      ext ⟨i, j⟩
      simp only [triangleFinset, Finset.mem_union, Finset.mem_filter, Finset.mem_product,
        Finset.mem_range, Finset.mem_image]
      constructor
      · rintro ⟨⟨hi, hj⟩, hle⟩
        by_cases hm : i + j ≤ m
        · left; exact ⟨⟨by omega, by omega⟩, hm⟩
        · right; exact ⟨i, by omega, Prod.ext rfl (by dsimp; omega)⟩
      · rintro (⟨⟨hi, hj⟩, hle⟩ | ⟨k, hk, heq⟩)
        · exact ⟨⟨by omega, by omega⟩, by omega⟩
        · have hki : k = i := congrArg Prod.fst heq
          have hkj : m + 1 - k = j := congrArg Prod.snd heq
          exact ⟨⟨by omega, by omega⟩, by omega⟩
    have hdisj : Disjoint (triangleFinset m)
        ((Finset.range (m + 2)).image (fun i ↦ (i, m + 1 - i))) := by
      rw [Finset.disjoint_left]
      intro ⟨i, j⟩ h1 h2
      simp only [triangleFinset, Finset.mem_filter] at h1
      simp only [Finset.mem_image, Finset.mem_range] at h2
      rcases h2 with ⟨k, hk, heq⟩
      have := congrArg Prod.fst heq
      have := congrArg Prod.snd heq
      omega
    have hinj : Function.Injective (fun i ↦ (i, m + 1 - i)) :=
      fun a b h ↦ congrArg Prod.fst h
    rw [hsplit, Finset.card_union_of_disjoint hdisj, ih,
      Finset.card_image_of_injective _ hinj, Finset.card_range]
    obtain ⟨q, hq⟩ := (Nat.even_mul_succ_self (m + 1)).two_dvd
    have hq' : (m + 1) * (m + 2) / 2 = q := by
      rw [hq, Nat.mul_div_right _ zero_lt_two]
    have hq2 : (m + 1 + 1) * (m + 1 + 2) / 2 = q + (m + 2) := by
      rw [show (m + 1 + 1) * (m + 1 + 2) = (m + 1) * (m + 2) + 2 * (m + 2) by ring, hq,
        show 2 * q + 2 * (m + 2) = 2 * (q + (m + 2)) by ring, Nat.mul_div_right _ zero_lt_two]
    omega

private def orderIndexEquiv (m : ℕ) :
    { ij : ℕ × ℕ // ij.1 + ij.2 ≤ m } ≃ triangleFinset m where
  toFun ij := ⟨ij.1, by
    have h := ij.2
    simp only [triangleFinset, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    exact ⟨⟨by omega, by omega⟩, h⟩⟩
  invFun ij := ⟨ij.1, (Finset.mem_filter.mp ij.2).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable instance instFreeOrderSubmodule (p₀ : ℂ × ℂ) (m : ℕ) :
    Module.Free (AnalyticGerm2 p₀) (orderSubmodule p₀ m) := by
  let _ : Fintype { ij : ℕ × ℕ // ij.1 + ij.2 ≤ m } := Fintype.ofEquiv _ (orderIndexEquiv m).symm
  exact Module.Free.of_equiv (orderSubmoduleLinearEquiv p₀ m).symm

noncomputable instance instFiniteOrderSubmodule (p₀ : ℂ × ℂ) (m : ℕ) :
    Module.Finite (AnalyticGerm2 p₀) (orderSubmodule p₀ m) := by
  let _ : Fintype { ij : ℕ × ℕ // ij.1 + ij.2 ≤ m } := Fintype.ofEquiv _ (orderIndexEquiv m).symm
  exact Module.Finite.equiv (orderSubmoduleLinearEquiv p₀ m).symm

/-- Rank of the `AnalyticGerm2 p₀`-module of two-variable differential operators of order `≤ m`
equals `(m + 1) * (m + 2) / 2`. -/
theorem finrank_orderSubmodule (p₀ : ℂ × ℂ) (m : ℕ) :
    Module.finrank (AnalyticGerm2 p₀) (orderSubmodule p₀ m) = (m + 1) * (m + 2) / 2 := by
  let _ : Fintype { ij : ℕ × ℕ // ij.1 + ij.2 ≤ m } := Fintype.ofEquiv _ (orderIndexEquiv m).symm
  rw [(orderSubmoduleLinearEquiv p₀ m).finrank_eq, Module.finrank_fintype_fun_eq_card,
    Fintype.card_congr (orderIndexEquiv m), Fintype.card_coe, card_triangleFinset]

/-- Rank of two-variable differential operators of order `≤ m - 1` equals `m * (m + 1) / 2`
(`main.tex:363–364`). -/
theorem finrank_orderSubmodule_pred (p₀ : ℂ × ℂ) {m : ℕ} (hm : 1 ≤ m) :
    Module.finrank (AnalyticGerm2 p₀) (orderSubmodule p₀ (m - 1)) = m * (m + 1) / 2 := by
  rw [finrank_orderSubmodule]
  have h1 : m - 1 + 1 = m := by omega
  have h2 : m - 1 + 2 = m + 1 := by omega
  rw [h1, h2]

end DiffOp2

section RankFormulas

private noncomputable def actLinear (p₀ : ℂ × ℂ) {M : Type*} [AddCommGroup M]
    [Module (DiffOp2 p₀) M] [Module (AnalyticGerm2 p₀) M]
    [IsScalarTower (AnalyticGerm2 p₀) (DiffOp2 p₀) M] (ψ : M) :
    DiffOp2 p₀ →ₗ[AnalyticGerm2 p₀] M where
  toFun d := d • ψ
  map_add' _ _ := add_smul _ _ _
  map_smul' a d := smul_assoc a d ψ

/-- Direct sum `AnalyticGerm2 p₀`-submodule `N(m)` generated by
`(d₁, d₂) ∈ orderSubmodule (m - 1) × orderSubmodule (m - m₀)` acting on `(ψ₁, ψ₂)`. -/
noncomputable def filtrationRank2Submodule (p₀ : ℂ × ℂ) {M : Type*} [AddCommGroup M]
    [Module (DiffOp2 p₀) M] [Module (AnalyticGerm2 p₀) M]
    [IsScalarTower (AnalyticGerm2 p₀) (DiffOp2 p₀) M]
    (ψ₁ ψ₂ : M) (m₀ m : ℕ) : Submodule (AnalyticGerm2 p₀) M :=
  (DiffOp2.orderSubmodule p₀ (m - 1)).map (actLinear p₀ ψ₁) ⊔
    (DiffOp2.orderSubmodule p₀ (m - m₀)).map (actLinear p₀ ψ₂)

private theorem mem_filtrationRank2Submodule_iff_aux {p₀ : ℂ × ℂ} {M : Type*} [AddCommGroup M]
    [Module (DiffOp2 p₀) M] [Module (AnalyticGerm2 p₀) M]
    [IsScalarTower (AnalyticGerm2 p₀) (DiffOp2 p₀) M]
    {ψ₁ ψ₂ : M} {m₀ m : ℕ} {φ : M} :
    φ ∈ filtrationRank2Submodule p₀ ψ₁ ψ₂ m₀ m ↔
      ∃ d₁ ∈ DiffOp2.orderSubmodule p₀ (m - 1),
        ∃ d₂ ∈ DiffOp2.orderSubmodule p₀ (m - m₀), d₁ • ψ₁ + d₂ • ψ₂ = φ := by
  rw [filtrationRank2Submodule, Submodule.mem_sup]
  constructor
  · rintro ⟨_, ⟨d₁, hd₁, rfl⟩, _, ⟨d₂, hd₂, rfl⟩, rfl⟩
    exact ⟨d₁, hd₁, d₂, hd₂, rfl⟩
  · rintro ⟨d₁, hd₁, d₂, hd₂, rfl⟩
    exact ⟨d₁ • ψ₁, ⟨d₁, hd₁, rfl⟩, d₂ • ψ₂, ⟨d₂, hd₂, rfl⟩, rfl⟩

@[simp]
theorem mem_filtrationRank2Submodule_iff {p₀ : ℂ × ℂ} {M : Type*} [AddCommGroup M]
    [Module (DiffOp2 p₀) M] [Module (AnalyticGerm2 p₀) M]
    [IsScalarTower (AnalyticGerm2 p₀) (DiffOp2 p₀) M]
    {ψ₁ ψ₂ : M} {m₀ m : ℕ} {φ : M} :
    φ ∈ filtrationRank2Submodule p₀ ψ₁ ψ₂ m₀ m ↔
      ∃ d₁ ∈ DiffOp2.orderSubmodule p₀ (m - 1),
        ∃ d₂ ∈ DiffOp2.orderSubmodule p₀ (m - m₀), d₁ • ψ₁ + d₂ • ψ₂ = φ :=
  mem_filtrationRank2Submodule_iff_aux

/-- Rank formula `(3)` (`main.tex:391–406`): when `ψ₁, ψ₂` are `DiffOp2 p₀`-linearly
independent, `filtrationRank2Submodule p₀ ψ₁ ψ₂ m₀ m` is `AnalyticGerm2 p₀`-free of rank
`m * (m + 1) / 2 + (m - m₀ + 1) * (m - m₀ + 2) / 2` for `m ≥ m₀ ≥ 1`. -/
theorem finrank_filtrationRank2Submodule (p₀ : ℂ × ℂ) {M : Type*} [AddCommGroup M]
    [Module (DiffOp2 p₀) M] [Module (AnalyticGerm2 p₀) M]
    [IsScalarTower (AnalyticGerm2 p₀) (DiffOp2 p₀) M]
    {ψ₁ ψ₂ : M} (hli : LinearIndependent (DiffOp2 p₀) ![ψ₁, ψ₂])
    {m₀ m : ℕ} (hm₀ : 1 ≤ m₀) (hm : m₀ ≤ m) :
    Module.finrank (AnalyticGerm2 p₀) (filtrationRank2Submodule p₀ ψ₁ ψ₂ m₀ m) =
      m * (m + 1) / 2 + (m - m₀ + 1) * (m - m₀ + 2) / 2 := by
  let L₁ := actLinear p₀ ψ₁
  let L₂ := actLinear p₀ ψ₂
  let sumMap :
      (DiffOp2.orderSubmodule p₀ (m - 1) × DiffOp2.orderSubmodule p₀ (m - m₀)) →ₗ[
        AnalyticGerm2 p₀] filtrationRank2Submodule p₀ ψ₁ ψ₂ m₀ m :=
    { toFun := fun d ↦
        ⟨L₁ d.1.1 + L₂ d.2.1,
          Submodule.add_mem_sup (Submodule.mem_map_of_mem d.1.2) (Submodule.mem_map_of_mem d.2.2)⟩
      map_add' := fun d d' ↦ Subtype.ext (by simp [map_add]; abel)
      map_smul' := fun a d ↦ Subtype.ext (by simp [map_smul, smul_add]) }
  have hinj : Function.Injective sumMap := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨⟨d₁, hd₁⟩, ⟨d₂, hd₂⟩⟩ hzero
    have hval : d₁ • ψ₁ + d₂ • ψ₂ = 0 := congrArg Subtype.val hzero
    have h0 := (Fintype.linearIndependent_iff.mp hli) ![d₁, d₂] (by
      simpa [Fin.sum_univ_two] using hval)
    exact Prod.ext (Subtype.ext (h0 0)) (Subtype.ext (h0 1))
  have hsurj : Function.Surjective sumMap := by
    rintro ⟨x, hx⟩
    rw [filtrationRank2Submodule, Submodule.mem_sup] at hx
    rcases hx with ⟨y₁, ⟨d₁, hd₁, rfl⟩, y₂, ⟨d₂, hd₂, rfl⟩, rfl⟩
    exact ⟨(⟨d₁, hd₁⟩, ⟨d₂, hd₂⟩), rfl⟩
  let eSum :
      (DiffOp2.orderSubmodule p₀ (m - 1) × DiffOp2.orderSubmodule p₀ (m - m₀)) ≃ₗ[
        AnalyticGerm2 p₀] filtrationRank2Submodule p₀ ψ₁ ψ₂ m₀ m :=
    LinearEquiv.ofBijective sumMap ⟨hinj, hsurj⟩
  rw [← eSum.finrank_eq, Module.finrank_prod,
    DiffOp2.finrank_orderSubmodule_pred p₀ (by omega), DiffOp2.finrank_orderSubmodule]

/-- For `g = 2` and `m₀ = 2` in formula `(3)` (`main.tex:444–447`), the rank formula
`m * (m + 1) / 2 + (m - m₀ + 1) * (m - m₀ + 2) / 2` simplifies to `m ^ 2` for `m ≥ 2`. -/
theorem rank2_formula_nakayashiki_g2 {m : ℕ} (hm : 2 ≤ m) :
    m * (m + 1) / 2 + (m - 2 + 1) * (m - 2 + 2) / 2 = m ^ 2 := by
  have h1 : m - 2 + 1 = m - 1 := by omega
  have h2 : m - 2 + 2 = m := by omega
  rw [h1, h2]
  rcases Nat.even_or_odd m with ⟨r, hr⟩ | ⟨r, hr⟩
  · cases r with
    | zero => omega
    | succ r =>
      have hm_eq : m = 2 * (r + 1) := by omega
      have hsub : m - 1 = 2 * r + 1 := by omega
      rw [hsub, hm_eq]
      rw [show 2 * (r + 1) * (2 * (r + 1) + 1) = 2 * ((r + 1) * (2 * (r + 1) + 1)) by ring,
        Nat.mul_div_right _ zero_lt_two]
      rw [show (2 * r + 1) * (2 * (r + 1)) = 2 * ((2 * r + 1) * (r + 1)) by ring,
        Nat.mul_div_right _ zero_lt_two]
      ring
  · rw [hr]
    have hsub : 2 * r + 1 - 1 = 2 * r := by omega
    rw [hsub]
    rw [show (2 * r + 1) * (2 * r + 1 + 1) = 2 * ((2 * r + 1) * (r + 1)) by ring,
      Nat.mul_div_right _ zero_lt_two]
    rw [show 2 * r * (2 * r + 1) = 2 * (r * (2 * r + 1)) by ring,
      Nat.mul_div_right _ zero_lt_two]
    ring

end RankFormulas

/-! ### Nakayashiki Riemann theta quotient and graded-freeness remark (Section 2.1) -/

section NakayashikiAndGradedRemark

/-- The degree-`1` theta quotient `θ(z + c + x) / θ(z)` from Nakayashiki's Example
(`main.tex:411–436`), built on the canonical `AlgebraicGeometry.riemannTheta`. -/
noncomputable def nakayashikiThetaQuotient {g : ℕ}
    (Ω : Matrix.SiegelUpperHalfSpace (Fin g)) (c x z : Fin g → ℂ) : ℂ :=
  AlgebraicGeometry.riemannTheta g Ω.val (z + c + x) /
    AlgebraicGeometry.riemannTheta g Ω.val z

/-- Unfolding identity for `nakayashikiThetaQuotient`. -/
theorem nakayashikiThetaQuotient_def {g : ℕ}
    (Ω : Matrix.SiegelUpperHalfSpace (Fin g)) (c x z : Fin g → ℂ) :
    nakayashikiThetaQuotient Ω c x z =
      AlgebraicGeometry.riemannTheta g Ω.val (z + c + x) /
        AlgebraicGeometry.riemannTheta g Ω.val z :=
  (rfl)

/-- **Periodicity law in Nakayashiki's Example** (`main.tex:417–436`): for any
`Ω : Matrix.SiegelUpperHalfSpace (Fin g)` (where `AlgebraicGeometry.riemannTheta g Ω.val` is
absolutely convergent and satisfies `IsFundamentalTheta`), shifting `z` by a period lattice
vector `Ω *ᵥ m + n` multiplies `nakayashikiThetaQuotient Ω c x` by
`exp(-2π i ⟨m, c + x⟩)` away from the theta divisor `{θ = 0}`. -/
theorem nakayashikiThetaQuotient_add_latticePoint {g : ℕ}
    (Ω : Matrix.SiegelUpperHalfSpace (Fin g)) (c x z : Fin g → ℂ) (m n : Fin g → ℤ)
    (hz : AlgebraicGeometry.riemannTheta g Ω.val z ≠ 0) :
    Summable (AlgebraicGeometry.riemannThetaTerm g Ω.val z) ∧
      nakayashikiThetaQuotient Ω c x
          (z + AlgebraicGeometry.latticePoint g Ω.val (fun i ↦ (m i : ℂ)) (fun i ↦ (n i : ℂ))) =
        Complex.exp (-2 * ↑Real.pi * Complex.I *
            AlgebraicGeometry.complexDot g (fun i ↦ (m i : ℂ)) (c + x)) *
          nakayashikiThetaQuotient Ω c x z := by
  refine ⟨AlgebraicGeometry.summable_riemannThetaTerm g Ω.isSiegelUpperHalf z, ?_⟩
  have hθ := AlgebraicGeometry.isFundamentalTheta_iff _ _ _ |>.mp
    (AlgebraicGeometry.isFundamentalTheta_riemannTheta g Ω.isSiegelUpperHalf)
  have hnum := hθ (z + c + x) m n
  have hden := hθ z m n
  have hshift :
      z + AlgebraicGeometry.latticePoint g Ω.val (fun i ↦ (m i : ℂ)) (fun i ↦ (n i : ℂ)) + c +
        x = (z + c + x) +
          AlgebraicGeometry.latticePoint g Ω.val (fun i ↦ (m i : ℂ)) (fun i ↦ (n i : ℂ)) := by
    abel
  rw [nakayashikiThetaQuotient_def, nakayashikiThetaQuotient_def, hshift, hnum, hden]
  set E₀ : ℂ := Complex.exp (-↑Real.pi * Complex.I *
    AlgebraicGeometry.quadOmega g Ω.val (fun i ↦ (m i : ℂ)) -
    2 * ↑Real.pi * Complex.I * AlgebraicGeometry.complexDot g (fun i ↦ (m i : ℂ)) z)
  have hE₀ : E₀ ≠ 0 := Complex.exp_ne_zero _
  have hfac : Complex.exp (-↑Real.pi * Complex.I *
        AlgebraicGeometry.quadOmega g Ω.val (fun i ↦ (m i : ℂ)) -
        2 * ↑Real.pi * Complex.I * AlgebraicGeometry.complexDot g (fun i ↦ (m i : ℂ))
          (z + c + x)) =
      Complex.exp (-2 * ↑Real.pi * Complex.I *
        AlgebraicGeometry.complexDot g (fun i ↦ (m i : ℂ)) (c + x)) * E₀ := by
    rw [← Complex.exp_add]
    congr 1
    have hdot : AlgebraicGeometry.complexDot g (fun i ↦ (m i : ℂ)) (z + c + x) =
        AlgebraicGeometry.complexDot g (fun i ↦ (m i : ℂ)) z +
          AlgebraicGeometry.complexDot g (fun i ↦ (m i : ℂ)) (c + x) := by
      rw [add_assoc, AlgebraicGeometry.complexDot_add_right]
    rw [hdot]
    ring
  rw [hfac]
  field_simp [hE₀, hz]

/-- **Section 2.1 Remark (graded freeness vs. module freeness)** (`main.tex:458–466`):
if a filtered `DiffOp2 p₀`-module `M = ⋃ m, F m` has associated graded pieces matching
`filtrationRank2Submodule p₀ ψ₁ ψ₂ 1 m₀ m` (`m ≥ m₀`), then `rank_𝒪 F m` satisfies `(3)`;
conversely, a `DiffOp2 p₀`-module can be free over `DiffOp2 p₀` (e.g. `DiffOp2 p₀` itself)
while carrying an increasing `DiffOp2 p₀`-filtration `F` (with `∂_x, ∂_y : F m → F (m + 1)`)
whose rank fails `m * (m + 1) / 2`. -/
theorem free_diffOp2_module_nonstandard_filtration_rank (p₀ : ℂ × ℂ) :
    ∃ (F : ℕ → Submodule (AnalyticGerm2 p₀) (DiffOp2 p₀)),
      (∀ m, F m ≤ F (m + 1)) ∧
      (∀ m d, d ∈ F m → DiffOp2.dx p₀ * d ∈ F (m + 1)) ∧
      (∀ m d, d ∈ F m → DiffOp2.dy p₀ * d ∈ F (m + 1)) ∧
      (⨆ m : ℕ, F m = ⊤) ∧
      Module.finrank (AnalyticGerm2 p₀) (F 1) ≠ 1 * (1 + 1) / 2 := by
  refine ⟨fun m ↦ DiffOp2.orderSubmodule p₀ m,
    fun m ↦ DiffOp2.orderSubmodule_mono p₀ (Nat.le_succ m),
    fun m d hd ↦ by
      rw [DiffOp2.mem_orderSubmodule_iff] at hd ⊢
      have hord := (DiffOp2.order_mul_le p₀ (DiffOp2.dx p₀) d).trans
        (Nat.add_le_add (DiffOp2.dx_mem_orderSubmodule p₀) hd)
      omega,
    fun m d hd ↦ by
      rw [DiffOp2.mem_orderSubmodule_iff] at hd ⊢
      have hord := (DiffOp2.order_mul_le p₀ (DiffOp2.dy p₀) d).trans
        (Nat.add_le_add (DiffOp2.dy_mem_orderSubmodule p₀) hd)
      omega,
    ?_, ?_⟩
  · rw [eq_top_iff]
    intro d _
    exact Submodule.mem_iSup_of_mem d.order (DiffOp2.mem_orderSubmodule_iff.mpr le_rfl)
  · rw [DiffOp2.finrank_orderSubmodule]
    decide

end NakayashikiAndGradedRemark

end Papers.arxiv_0804_0117
