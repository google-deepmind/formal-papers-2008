module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. E. Mironov, "On a Commutative Ring of
   Two Variable Differential Operators with Matrix Coefficients", arXiv:0804.0117 (v1),
   https://arxiv.org/abs/0804.0117. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import PaperLib.Topology.ComplexProjectiveSpace.Projectivization
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Logic.Relation
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Projective Line, Glued Manifold $\Gamma$, and Function Ring $A_f$

This module formalizes the geometric and algebraic setup from Section 1 and Section 2.2 of
A. E. Mironov, *On a Commutative Ring of Two Variable Differential Operators with Matrix
Coefficients* (`arXiv:0804.0117v1`):

* the complex projective line $\mathbb{C}P^1 = \mathbb{P}\,\mathbb{C}\,(\mathrm{Fin}\ 2 \to
  \mathbb{C})$ and its homeomorphism with `TauCeti.ComplexProjectiveSpace 1`;
* the quotient surface $\Gamma = (\mathbb{C}P^1 \times \mathbb{C}P^1) / {\sim}$ obtained by
  identifying $(p_1, t) \sim (t, p_2)$ for $t \in \mathbb{C}P^1$ with $p_1 \neq p_2$;
* the module of bihomogeneous polynomials of bidegree $(d_1, d_2)$ in four homogeneous
  variables $(z_1, w_1, z_2, w_2)$, its scaling law, multiplication, and explicit linear
  equivalence with $(d_1 + 1) \times (d_2 + 1)$ coefficient arrays;
* the gluing identity `(1)` for a bidegree-$(1, 1)$ form $f$ and the $3$-dimensional space of
  bidegree-$(1, 1)$ forms satisfying the twisted section condition `(4)`;
* the commutative $\mathbb{C}$-algebra $A_f$ (`MeromorphicGammaRing`) of meromorphic functions
  on $\Gamma$ with poles supported on $\{f = 0\}$, together with projective-invariant and
  gluing-invariant point evaluation and faithfulness.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_0804_0117

noncomputable section

/-! ### Complex Projective Line and Glued Surface $\Gamma$ -/

/-- The complex projective line $\mathbb{C}P^1 = \mathbb{P}\,\mathbb{C}\,(\mathrm{Fin}\ 2 \to
\mathbb{C})$. -/
abbrev CP1 : Type :=
  Projectivization ℂ (Fin 2 → ℂ)

/-- Canonical homeomorphism between `TauCeti.ComplexProjectiveSpace 1` and `CP1`. -/
def cp1HomeomorphComplexProjectiveSpace : TauCeti.ComplexProjectiveSpace 1 ≃ₜ CP1 :=
  TauCeti.ComplexProjectiveSpace.projectivizationPiHomeomorph 1

theorem cp1HomeomorphComplexProjectiveSpace_def :
    cp1HomeomorphComplexProjectiveSpace =
      TauCeti.ComplexProjectiveSpace.projectivizationPiHomeomorph 1 :=
  (rfl)

/-- Constructor for points of `CP1` from homogeneous coordinates `(z : w) ≠ (0, 0)`. -/
def mkCP1 (v : Fin 2 → ℂ) (hv : v ≠ 0) : CP1 :=
  Projectivization.mk ℂ v hv

@[simp]
theorem mkCP1_def (v : Fin 2 → ℂ) (hv : v ≠ 0) :
    mkCP1 v hv = Projectivization.mk ℂ v hv :=
  (rfl)

theorem mkCP1_eq_mkCP1_iff {v₁ v₂ : Fin 2 → ℂ} (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) :
    mkCP1 v₁ hv₁ = mkCP1 v₂ hv₂ ↔ ∃ c : ℂˣ, c • v₂ = v₁ := by
  rw [mkCP1_def, mkCP1_def]
  exact Projectivization.mk_eq_mk_iff ℂ v₁ v₂ hv₁ hv₂

/-- Two points `[v₁], [v₂] ∈ CP1` are distinct if and only if `v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0 ≠ 0`. -/
theorem mkCP1_ne_mkCP1_iff {v₁ v₂ : Fin 2 → ℂ} (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) :
    mkCP1 v₁ hv₁ ≠ mkCP1 v₂ hv₂ ↔ v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0 ≠ 0 := by
  rw [ne_eq, mkCP1_eq_mkCP1_iff, not_iff_not]
  constructor
  · rintro ⟨c, rfl⟩
    simp only [Pi.smul_apply, Units.smul_def, smul_eq_mul]
    ring
  · intro hdet
    have h0 : v₁ 0 * v₂ 1 = v₁ 1 * v₂ 0 := sub_eq_zero.mp hdet
    by_cases hv₂0 : v₂ 0 = 0
    · have hv₂1 : v₂ 1 ≠ 0 := by
        intro h1
        apply hv₂
        ext i
        fin_cases i <;> simp [hv₂0, h1]
      have hv₁0 : v₁ 0 = 0 := by
        have h0' := h0
        rw [hv₂0, mul_zero, mul_eq_zero] at h0'
        exact h0'.resolve_right hv₂1
      have hv₁1 : v₁ 1 ≠ 0 := by
        intro h1
        apply hv₁
        ext i
        fin_cases i <;> simp [hv₁0, h1]
      refine ⟨Units.mk0 (v₁ 1 / v₂ 1) (div_ne_zero hv₁1 hv₂1), ?_⟩
      ext i
      fin_cases i
      · change (v₁ 1 / v₂ 1) * v₂ 0 = v₁ 0
        simp [hv₁0, hv₂0]
      · change (v₁ 1 / v₂ 1) * v₂ 1 = v₁ 1
        exact div_mul_cancel₀ _ hv₂1
    · have hv₁0 : v₁ 0 ≠ 0 := by
        intro h10
        have hv₁1 : v₁ 1 ≠ 0 := by
          intro h11
          apply hv₁
          ext i
          fin_cases i <;> simp [h10, h11]
        have h0' := h0
        rw [h10, zero_mul, eq_comm, mul_eq_zero] at h0'
        exact hv₂0 (h0'.resolve_left hv₁1)
      refine ⟨Units.mk0 (v₁ 0 / v₂ 0) (div_ne_zero hv₁0 hv₂0), ?_⟩
      ext i
      fin_cases i
      · change (v₁ 0 / v₂ 0) * v₂ 0 = v₁ 0
        exact div_mul_cancel₀ _ hv₂0
      · change (v₁ 0 / v₂ 0) * v₂ 1 = v₁ 1
        rw [div_mul_eq_mul_div, div_eq_iff hv₂0]
        exact h0

/-- Elementary gluing relation identifying `(p₁, t)` with `(t, p₂)` on `CP1 × CP1`. -/
inductive GammaRel (p₁ p₂ : CP1) : CP1 × CP1 → CP1 × CP1 → Prop
  | glue (t : CP1) : GammaRel p₁ p₂ (p₁, t) (t, p₂)

/-- Equivalence relation on `CP1 × CP1` generated by `(p₁, t) ~ (t, p₂)`. -/
def gammaSetoid (p₁ p₂ : CP1) : Setoid (CP1 × CP1) :=
  Relation.EqvGen.setoid (GammaRel p₁ p₂)

theorem gammaSetoid_def (p₁ p₂ : CP1) :
    gammaSetoid p₁ p₂ = Relation.EqvGen.setoid (GammaRel p₁ p₂) :=
  (rfl)

/-- The glued rational surface $\Gamma = (\mathbb{C}P^1 \times \mathbb{C}P^1) / {\sim}$
identifying $p_1 \times \mathbb{C}P^1 \sim \mathbb{C}P^1 \times p_2$. -/
abbrev Gamma (p₁ p₂ : CP1) : Type :=
  Quotient (gammaSetoid p₁ p₂)

/-- Canonical projection from `CP1 × CP1` to `Gamma p₁ p₂`. -/
def Gamma.mk (p₁ p₂ : CP1) (x : CP1 × CP1) : Gamma p₁ p₂ :=
  Quotient.mk (gammaSetoid p₁ p₂) x

theorem Gamma.mk_def (p₁ p₂ : CP1) (x : CP1 × CP1) :
    Gamma.mk p₁ p₂ x = Quotient.mk (gammaSetoid p₁ p₂) x :=
  (rfl)

/-- Gluing identification `(p₁, t) = (t, p₂)` in `Gamma p₁ p₂`. -/
theorem gamma_glue (p₁ p₂ t : CP1) :
    Gamma.mk p₁ p₂ (p₁, t) = Gamma.mk p₁ p₂ (t, p₂) := by
  rw [Gamma.mk_def, Gamma.mk_def]
  exact Quotient.sound (Relation.EqvGen.rel _ _ (GammaRel.glue t))

/-- Universal property of `Gamma p₁ p₂`: functions agreeing on `(p₁, t)` and `(t, p₂)` descend
to `Gamma p₁ p₂`. -/
def Gamma.lift {α : Sort*} (p₁ p₂ : CP1) (φ : CP1 × CP1 → α)
    (h : ∀ t : CP1, φ (p₁, t) = φ (t, p₂)) : Gamma p₁ p₂ → α :=
  Quotient.lift φ (by
    intro a b hab
    induction hab with
    | rel _ _ hxy => cases hxy with | glue t => exact h t
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2)

@[simp]
theorem Gamma.lift_mk {α : Sort*} (p₁ p₂ : CP1) (φ : CP1 × CP1 → α)
    (h : ∀ t : CP1, φ (p₁, t) = φ (t, p₂)) (x : CP1 × CP1) :
    Gamma.lift p₁ p₂ φ h (Gamma.mk p₁ p₂ x) = φ x :=
  (rfl)

theorem Gamma.inductionOn {p₁ p₂ : CP1} {motive : Gamma p₁ p₂ → Prop}
    (q : Gamma p₁ p₂) (h : ∀ x : CP1 × CP1, motive (Gamma.mk p₁ p₂ x)) :
    motive q :=
  Quotient.inductionOn q h

/-! ### Bihomogeneous Polynomials of Bidegree $(d_1, d_2)$ -/

/-- A polynomial in four variables `(z₁, w₁, z₂, w₂)` is bihomogeneous of bidegree `(d₁, d₂)`
when every monomial `m` in its support has `m 0 + m 1 = d₁` and `m 2 + m 3 = d₂`. -/
def IsBihomogeneous {R : Type*} [CommSemiring R] (d₁ d₂ : ℕ)
    (P : MvPolynomial (Fin 4) R) : Prop :=
  ∀ m ∈ P.support, m 0 + m 1 = d₁ ∧ m 2 + m 3 = d₂

theorem isBihomogeneous_def {R : Type*} [CommSemiring R] (d₁ d₂ : ℕ)
    (P : MvPolynomial (Fin 4) R) :
    IsBihomogeneous d₁ d₂ P ↔ ∀ m ∈ P.support, m 0 + m 1 = d₁ ∧ m 2 + m 3 = d₂ :=
  Iff.rfl

@[simp]
theorem isBihomogeneous_zero {R : Type*} [CommSemiring R] (d₁ d₂ : ℕ) :
    IsBihomogeneous d₁ d₂ (0 : MvPolynomial (Fin 4) R) := by
  intro m hm
  simp at hm

theorem isBihomogeneous_C {R : Type*} [CommSemiring R] (r : R) :
    IsBihomogeneous 0 0 (MvPolynomial.C r : MvPolynomial (Fin 4) R) := by
  intro m hm
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C] at hm
  split_ifs at hm with hm0
  · subst hm0; simp
  · exact absurd rfl hm

theorem isBihomogeneous_one {R : Type*} [CommSemiring R] :
    IsBihomogeneous 0 0 (1 : MvPolynomial (Fin 4) R) := by
  simpa using isBihomogeneous_C (1 : R)

theorem isBihomogeneous_X_zero {R : Type*} [CommSemiring R] :
    IsBihomogeneous 1 0 (MvPolynomial.X (0 : Fin 4) : MvPolynomial (Fin 4) R) := by
  intro m hm
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_X] at hm
  split_ifs at hm with hm0
  · subst hm0; simp
  · exact absurd rfl hm

theorem isBihomogeneous_X_one {R : Type*} [CommSemiring R] :
    IsBihomogeneous 1 0 (MvPolynomial.X (1 : Fin 4) : MvPolynomial (Fin 4) R) := by
  intro m hm
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_X] at hm
  split_ifs at hm with hm0
  · subst hm0; simp
  · exact absurd rfl hm

theorem isBihomogeneous_X_two {R : Type*} [CommSemiring R] :
    IsBihomogeneous 0 1 (MvPolynomial.X (2 : Fin 4) : MvPolynomial (Fin 4) R) := by
  intro m hm
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_X] at hm
  split_ifs at hm with hm0
  · subst hm0; simp
  · exact absurd rfl hm

theorem isBihomogeneous_X_three {R : Type*} [CommSemiring R] :
    IsBihomogeneous 0 1 (MvPolynomial.X (3 : Fin 4) : MvPolynomial (Fin 4) R) := by
  intro m hm
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_X] at hm
  split_ifs at hm with hm0
  · subst hm0; simp
  · exact absurd rfl hm

theorem IsBihomogeneous.add {R : Type*} [CommSemiring R] {d₁ d₂ : ℕ}
    {P Q : MvPolynomial (Fin 4) R} (hP : IsBihomogeneous d₁ d₂ P)
    (hQ : IsBihomogeneous d₁ d₂ Q) : IsBihomogeneous d₁ d₂ (P + Q) := by
  intro m hm
  rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with hmP | hmQ
  · exact hP m hmP
  · exact hQ m hmQ

theorem IsBihomogeneous.smul {R : Type*} [CommSemiring R] {d₁ d₂ : ℕ}
    {P : MvPolynomial (Fin 4) R} (hP : IsBihomogeneous d₁ d₂ P) (r : R) :
    IsBihomogeneous d₁ d₂ (r • P) := by
  intro m hm
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_smul, smul_eq_mul] at hm
  exact hP m (MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hm))

theorem IsBihomogeneous.neg {R : Type*} [CommRing R] {d₁ d₂ : ℕ}
    {P : MvPolynomial (Fin 4) R} (hP : IsBihomogeneous d₁ d₂ P) :
    IsBihomogeneous d₁ d₂ (-P) := by
  intro m hm
  rw [MvPolynomial.support_neg] at hm
  exact hP m hm

theorem IsBihomogeneous.sub {R : Type*} [CommRing R] {d₁ d₂ : ℕ}
    {P Q : MvPolynomial (Fin 4) R} (hP : IsBihomogeneous d₁ d₂ P)
    (hQ : IsBihomogeneous d₁ d₂ Q) : IsBihomogeneous d₁ d₂ (P - Q) := by
  rw [sub_eq_add_neg]
  exact hP.add hQ.neg

theorem IsBihomogeneous.mul {R : Type*} [CommSemiring R] {d₁ d₂ e₁ e₂ : ℕ}
    {P Q : MvPolynomial (Fin 4) R} (hP : IsBihomogeneous d₁ d₂ P)
    (hQ : IsBihomogeneous e₁ e₂ Q) : IsBihomogeneous (d₁ + e₁) (d₂ + e₂) (P * Q) := by
  intro m hm
  rcases Finset.mem_add.mp (MvPolynomial.support_mul P Q hm) with ⟨a, ha, b, hb, rfl⟩
  rcases hP a ha with ⟨ha1, ha2⟩
  rcases hQ b hb with ⟨hb1, hb2⟩
  simp only [Finsupp.coe_add, Pi.add_apply]
  exact ⟨by omega, by omega⟩

theorem IsBihomogeneous.pow {R : Type*} [CommSemiring R] {d₁ d₂ : ℕ}
    {P : MvPolynomial (Fin 4) R} (hP : IsBihomogeneous d₁ d₂ P) (n : ℕ) :
    IsBihomogeneous (n * d₁) (n * d₂) (P ^ n) := by
  induction n with
  | zero =>
    simpa using isBihomogeneous_one
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul, Nat.succ_mul]
    exact ih.mul hP

theorem IsBihomogeneous.pow_diag {R : Type*} [CommSemiring R]
    {P : MvPolynomial (Fin 4) R} (hP : IsBihomogeneous 1 1 P) (n : ℕ) :
    IsBihomogeneous n n (P ^ n) := by
  simpa using hP.pow n

theorem IsBihomogeneous.isHomogeneous {R : Type*} [CommSemiring R] {d₁ d₂ : ℕ}
    {P : MvPolynomial (Fin 4) R} (hP : IsBihomogeneous d₁ d₂ P) :
    MvPolynomial.IsHomogeneous P (d₁ + d₂) := by
  intro m hm
  rcases hP m (MvPolynomial.mem_support_iff.mpr hm) with ⟨h1, h2⟩
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_four]
  simp only [Pi.one_apply, smul_eq_mul]
  omega

/-- Bihomogeneous scaling law: rescaling `(z₁, w₁)` by `a` and `(z₂, w₂)` by `b` scales a
bidegree-`(d₁, d₂)` polynomial by `a ^ d₁ * b ^ d₂`. -/
theorem IsBihomogeneous.eval_scale {R : Type*} [CommSemiring R] {d₁ d₂ : ℕ}
    {P : MvPolynomial (Fin 4) R} (hP : IsBihomogeneous d₁ d₂ P) (a b z₁ w₁ z₂ w₂ : R) :
    MvPolynomial.eval ![a * z₁, a * w₁, b * z₂, b * w₂] P =
      a ^ d₁ * b ^ d₂ * MvPolynomial.eval ![z₁, w₁, z₂, w₂] P := by
  simp only [MvPolynomial.eval_eq']
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rcases hP m hm with ⟨hm1, hm2⟩
  simp only [Fin.prod_univ_four]
  change P.coeff m * ((a * z₁) ^ m 0 * (a * w₁) ^ m 1 * (b * z₂) ^ m 2 * (b * w₂) ^ m 3) =
    a ^ d₁ * b ^ d₂ * (P.coeff m * (z₁ ^ m 0 * w₁ ^ m 1 * z₂ ^ m 2 * w₂ ^ m 3))
  simp only [mul_pow]
  rw [← hm1, ← hm2, pow_add, pow_add]
  ring

/-- The `R`-submodule of bihomogeneous polynomials of bidegree `(d₁, d₂)`. -/
def BihomogeneousSubmodule (R : Type*) [CommSemiring R] (d₁ d₂ : ℕ) :
    Submodule R (MvPolynomial (Fin 4) R) where
  carrier := { P | IsBihomogeneous d₁ d₂ P }
  zero_mem' := isBihomogeneous_zero d₁ d₂
  add_mem' hP hQ := hP.add hQ
  smul_mem' r _ hP := hP.smul r

theorem bihomogeneousSubmodule_def (R : Type*) [CommSemiring R] (d₁ d₂ : ℕ) :
    (BihomogeneousSubmodule R d₁ d₂ : Set (MvPolynomial (Fin 4) R)) =
      { P | IsBihomogeneous d₁ d₂ P } :=
  (rfl)

@[simp]
theorem mem_bihomogeneousSubmodule_iff {R : Type*} [CommSemiring R] {d₁ d₂ : ℕ}
    {P : MvPolynomial (Fin 4) R} :
    P ∈ BihomogeneousSubmodule R d₁ d₂ ↔ IsBihomogeneous d₁ d₂ P :=
  (Iff.rfl)

/-- The `R`-module of bihomogeneous polynomials of bidegree `(d₁, d₂)`. -/
abbrev Bihomogeneous (R : Type*) [CommSemiring R] (d₁ d₂ : ℕ) : Type _ :=
  ↥(BihomogeneousSubmodule R d₁ d₂)

/-- Product of bihomogeneous forms of bidegrees `(d₁, d₂)` and `(e₁, e₂)`. -/
def Bihomogeneous.mul {R : Type*} [CommSemiring R] {d₁ d₂ e₁ e₂ : ℕ}
    (P : Bihomogeneous R d₁ d₂) (Q : Bihomogeneous R e₁ e₂) :
    Bihomogeneous R (d₁ + e₁) (d₂ + e₂) :=
  ⟨P.1 * Q.1, P.2.mul Q.2⟩

@[simp]
theorem Bihomogeneous.mul_coe {R : Type*} [CommSemiring R] {d₁ d₂ e₁ e₂ : ℕ}
    (P : Bihomogeneous R d₁ d₂) (Q : Bihomogeneous R e₁ e₂) :
    (P.mul Q).1 = P.1 * Q.1 :=
  (rfl)

/-- `n`-th power of a bidegree-`(1, 1)` form in `Bihomogeneous R n n`. -/
def Bihomogeneous.pow {R : Type*} [CommSemiring R] (f : Bihomogeneous R 1 1) (n : ℕ) :
    Bihomogeneous R n n :=
  ⟨f.1 ^ n, f.2.pow_diag n⟩

@[simp]
theorem Bihomogeneous.pow_coe {R : Type*} [CommSemiring R] (f : Bihomogeneous R 1 1) (n : ℕ) :
    (f.pow n).1 = f.1 ^ n :=
  (rfl)

/-- Explicit bidegree-`(1, 1)` form `α z₁ z₂ + β z₁ w₂ + γ w₁ z₂ + δ w₁ w₂`. -/
def mkBihomogeneous11 {R : Type*} [CommSemiring R] (α β γ δ : R) : Bihomogeneous R 1 1 :=
  ⟨MvPolynomial.C α * MvPolynomial.X 0 * MvPolynomial.X 2 +
      MvPolynomial.C β * MvPolynomial.X 0 * MvPolynomial.X 3 +
      MvPolynomial.C γ * MvPolynomial.X 1 * MvPolynomial.X 2 +
      MvPolynomial.C δ * MvPolynomial.X 1 * MvPolynomial.X 3, by
    have hα : IsBihomogeneous 1 1 (MvPolynomial.C α * MvPolynomial.X 0 * MvPolynomial.X 2) := by
      simpa using ((isBihomogeneous_C α).mul isBihomogeneous_X_zero).mul isBihomogeneous_X_two
    have hβ : IsBihomogeneous 1 1 (MvPolynomial.C β * MvPolynomial.X 0 * MvPolynomial.X 3) := by
      simpa using ((isBihomogeneous_C β).mul isBihomogeneous_X_zero).mul isBihomogeneous_X_three
    have hγ : IsBihomogeneous 1 1 (MvPolynomial.C γ * MvPolynomial.X 1 * MvPolynomial.X 2) := by
      simpa using ((isBihomogeneous_C γ).mul isBihomogeneous_X_one).mul isBihomogeneous_X_two
    have hδ : IsBihomogeneous 1 1 (MvPolynomial.C δ * MvPolynomial.X 1 * MvPolynomial.X 3) := by
      simpa using ((isBihomogeneous_C δ).mul isBihomogeneous_X_one).mul isBihomogeneous_X_three
    exact ((hα.add hβ).add hγ).add hδ⟩

@[simp]
theorem eval_mkBihomogeneous11 {R : Type*} [CommSemiring R] (α β γ δ z₁ w₁ z₂ w₂ : R) :
    MvPolynomial.eval ![z₁, w₁, z₂, w₂] (mkBihomogeneous11 α β γ δ).1 =
      α * z₁ * z₂ + β * z₁ * w₂ + γ * w₁ * z₂ + δ * w₁ * w₂ := by
  simp [mkBihomogeneous11]

/-- Monomial multi-index `(k, d₁ - k, l, d₂ - l)` for `z₁^k w₁^(d₁-k) z₂^l w₂^(d₂-l)`. -/
def bihomExp (d₁ d₂ : ℕ) (k : Fin (d₁ + 1)) (l : Fin (d₂ + 1)) : Fin 4 →₀ ℕ :=
  Finsupp.single 0 k.1 + Finsupp.single 1 (d₁ - k.1) +
    Finsupp.single 2 l.1 + Finsupp.single 3 (d₂ - l.1)

@[simp]
theorem bihomExp_zero (d₁ d₂ : ℕ) (k : Fin (d₁ + 1)) (l : Fin (d₂ + 1)) :
    bihomExp d₁ d₂ k l 0 = k.1 := by
  simp [bihomExp]

@[simp]
theorem bihomExp_one (d₁ d₂ : ℕ) (k : Fin (d₁ + 1)) (l : Fin (d₂ + 1)) :
    bihomExp d₁ d₂ k l 1 = d₁ - k.1 := by
  simp [bihomExp]

@[simp]
theorem bihomExp_two (d₁ d₂ : ℕ) (k : Fin (d₁ + 1)) (l : Fin (d₂ + 1)) :
    bihomExp d₁ d₂ k l 2 = l.1 := by
  simp [bihomExp]

@[simp]
theorem bihomExp_three (d₁ d₂ : ℕ) (k : Fin (d₁ + 1)) (l : Fin (d₂ + 1)) :
    bihomExp d₁ d₂ k l 3 = d₂ - l.1 := by
  simp [bihomExp]

theorem bihomExp_injective (d₁ d₂ : ℕ) :
    Function.Injective (fun kl : Fin (d₁ + 1) × Fin (d₂ + 1) => bihomExp d₁ d₂ kl.1 kl.2) := by
  rintro ⟨k, l⟩ ⟨k', l'⟩ h
  have h0 : bihomExp d₁ d₂ k l 0 = bihomExp d₁ d₂ k' l' 0 := congrFun (congrArg DFunLike.coe h) 0
  have h2 : bihomExp d₁ d₂ k l 2 = bihomExp d₁ d₂ k' l' 2 := congrFun (congrArg DFunLike.coe h) 2
  simp only [bihomExp_zero, bihomExp_two] at h0 h2
  ext <;> assumption

theorem bihomExp_mem_iff {d₁ d₂ : ℕ} (m : Fin 4 →₀ ℕ) :
    (m 0 + m 1 = d₁ ∧ m 2 + m 3 = d₂) ↔
      ∃ kl : Fin (d₁ + 1) × Fin (d₂ + 1), bihomExp d₁ d₂ kl.1 kl.2 = m := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨(⟨m 0, Nat.lt_succ_of_le (by omega)⟩, ⟨m 2, Nat.lt_succ_of_le (by omega)⟩), ?_⟩
    ext i
    fin_cases i <;> simp <;> omega
  · rintro ⟨⟨k, l⟩, rfl⟩
    have hk : k.1 ≤ d₁ := Nat.lt_succ_iff.mp k.2
    have hl : l.1 ≤ d₂ := Nat.lt_succ_iff.mp l.2
    simp only [bihomExp_zero, bihomExp_one, bihomExp_two, bihomExp_three]
    exact ⟨by omega, by omega⟩

/-- Explicit `R`-linear equivalence identifying `Bihomogeneous R d₁ d₂` with the coefficient
array `(Fin (d₁ + 1) × Fin (d₂ + 1) → R)`. -/
def bihomogeneousLinearEquiv (R : Type*) [CommSemiring R] (d₁ d₂ : ℕ) :
    Bihomogeneous R d₁ d₂ ≃ₗ[R] (Fin (d₁ + 1) × Fin (d₂ + 1) → R) where
  toFun g kl := g.1.coeff (bihomExp d₁ d₂ kl.1 kl.2)
  map_add' g₁ g₂ := by ext kl; simp
  map_smul' r g := by ext kl; simp
  invFun c := ⟨∑ kl : Fin (d₁ + 1) × Fin (d₂ + 1),
      MvPolynomial.monomial (bihomExp d₁ d₂ kl.1 kl.2) (c kl), by
    intro m hm
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sum] at hm
    obtain ⟨kl, _, hkl⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
    rw [MvPolynomial.coeff_monomial] at hkl
    split_ifs at hkl with heq
    · exact (bihomExp_mem_iff m).mpr ⟨kl, heq⟩
    · exact absurd rfl hkl⟩
  left_inv g := by
    ext m
    dsimp only
    rw [MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_monomial]
    by_cases hm : m ∈ g.1.support
    · obtain ⟨kl₀, hkl₀⟩ := (bihomExp_mem_iff m).mp (g.2 m hm)
      have heq : ∀ kl : Fin (d₁ + 1) × Fin (d₂ + 1),
          (bihomExp d₁ d₂ kl.1 kl.2 = m) ↔ kl = kl₀ := fun kl => by
        rw [← hkl₀, (bihomExp_injective d₁ d₂).eq_iff]
      simp only [heq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hkl₀]
    · rw [MvPolynomial.notMem_support_iff] at hm
      rw [hm]
      refine Finset.sum_eq_zero fun kl _ => ?_
      split_ifs with heq
      · rw [heq, hm]
      · rfl
  right_inv c := by
    ext kl
    simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial,
      (bihomExp_injective d₁ d₂).eq_iff, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

@[simp]
theorem bihomogeneousLinearEquiv_apply {R : Type*} [CommSemiring R] (d₁ d₂ : ℕ)
    (g : Bihomogeneous R d₁ d₂) (kl : Fin (d₁ + 1) × Fin (d₂ + 1)) :
    bihomogeneousLinearEquiv R d₁ d₂ g kl = g.1.coeff (bihomExp d₁ d₂ kl.1 kl.2) :=
  (rfl)

theorem finrank_bihomogeneous (d₁ d₂ : ℕ) :
    Module.finrank ℂ (Bihomogeneous ℂ d₁ d₂) = (d₁ + 1) * (d₂ + 1) := by
  rw [(bihomogeneousLinearEquiv ℂ d₁ d₂).finrank_eq, Module.finrank_pi]
  simp

theorem finrank_bihomogeneous_diag (n : ℕ) :
    Module.finrank ℂ (Bihomogeneous ℂ n n) = (n + 1) ^ 2 := by
  rw [finrank_bihomogeneous, sq]

/-! ### Gluing Condition `(1)` and Twisted Section Condition `(4)` -/

/-- Gluing identification condition `(1)` (`main.tex:226`) for a bidegree-`(1, 1)` form `f`
with multiplier `A`: `f(v₁, t) - A f(t, v₂) = 0` for all `t = (t₁, t₂)`. -/
def SatisfiesGluingId1 (v₁ v₂ : Fin 2 → ℂ) (f : Bihomogeneous ℂ 1 1) (A : ℂ) : Prop :=
  ∀ t₁ t₂ : ℂ,
    MvPolynomial.eval ![v₁ 0, v₁ 1, t₁, t₂] f.1 -
      A * MvPolynomial.eval ![t₁, t₂, v₂ 0, v₂ 1] f.1 = 0

theorem satisfiesGluingId1_def (v₁ v₂ : Fin 2 → ℂ) (f : Bihomogeneous ℂ 1 1) (A : ℂ) :
    SatisfiesGluingId1 v₁ v₂ f A ↔
      ∀ t₁ t₂ : ℂ,
        MvPolynomial.eval ![v₁ 0, v₁ 1, t₁, t₂] f.1 -
          A * MvPolynomial.eval ![t₁, t₂, v₂ 0, v₂ 1] f.1 = 0 :=
  Iff.rfl

@[simp]
theorem satisfiesGluingId1_iff {v₁ v₂ : Fin 2 → ℂ} {f : Bihomogeneous ℂ 1 1} {A : ℂ} :
    SatisfiesGluingId1 v₁ v₂ f A ↔
      ∀ t₁ t₂ : ℂ,
        MvPolynomial.eval ![v₁ 0, v₁ 1, t₁, t₂] f.1 =
          A * MvPolynomial.eval ![t₁, t₂, v₂ 0, v₂ 1] f.1 := by
  simp only [SatisfiesGluingId1, sub_eq_zero]

/-- Twisted section condition `(4)` (`main.tex:489`) for a bidegree-`(1, 1)` form `g` with
period `c`: `g(v₁, t) - A g(t, v₂) - A c f(t, v₂) = 0`. -/
def SatisfiesSectionEq4 (v₁ v₂ : Fin 2 → ℂ) (f : Bihomogeneous ℂ 1 1)
    (A : ℂ) (g : Bihomogeneous ℂ 1 1) (c : ℂ) : Prop :=
  ∀ t₁ t₂ : ℂ,
    MvPolynomial.eval ![v₁ 0, v₁ 1, t₁, t₂] g.1 -
      A * MvPolynomial.eval ![t₁, t₂, v₂ 0, v₂ 1] g.1 -
      A * c * MvPolynomial.eval ![t₁, t₂, v₂ 0, v₂ 1] f.1 = 0

theorem satisfiesSectionEq4_def (v₁ v₂ : Fin 2 → ℂ) (f : Bihomogeneous ℂ 1 1)
    (A : ℂ) (g : Bihomogeneous ℂ 1 1) (c : ℂ) :
    SatisfiesSectionEq4 v₁ v₂ f A g c ↔
      ∀ t₁ t₂ : ℂ,
        MvPolynomial.eval ![v₁ 0, v₁ 1, t₁, t₂] g.1 -
          A * MvPolynomial.eval ![t₁, t₂, v₂ 0, v₂ 1] g.1 -
          A * c * MvPolynomial.eval ![t₁, t₂, v₂ 0, v₂ 1] f.1 = 0 :=
  Iff.rfl

theorem SatisfiesGluingId1.satisfiesSectionEq4_zero {v₁ v₂ : Fin 2 → ℂ}
    {f : Bihomogeneous ℂ 1 1} {A : ℂ} (hf1 : SatisfiesGluingId1 v₁ v₂ f A) :
    SatisfiesSectionEq4 v₁ v₂ f A f 0 := by
  intro t₁ t₂
  simpa using hf1 t₁ t₂

/-- The `ℂ`-submodule of bidegree-`(1, 1)` forms `g` satisfying `(4)` for some period `c ∈ ℂ`. -/
def sectionEq4Submodule (v₁ v₂ : Fin 2 → ℂ) (f : Bihomogeneous ℂ 1 1) (A : ℂ) :
    Submodule ℂ (Bihomogeneous ℂ 1 1) where
  carrier := { g | ∃ c : ℂ, SatisfiesSectionEq4 v₁ v₂ f A g c }
  zero_mem' := ⟨0, fun t₁ t₂ => by simp⟩
  add_mem' := by
    rintro g₁ g₂ ⟨c₁, h₁⟩ ⟨c₂, h₂⟩
    refine ⟨c₁ + c₂, fun t₁ t₂ => ?_⟩
    have e₁ := h₁ t₁ t₂
    have e₂ := h₂ t₁ t₂
    simp only [Submodule.coe_add, MvPolynomial.eval_add]
    linear_combination e₁ + e₂
  smul_mem' := by
    rintro r g ⟨c, h⟩
    refine ⟨r * c, fun t₁ t₂ => ?_⟩
    have eg := h t₁ t₂
    change MvPolynomial.eval ![v₁ 0, v₁ 1, t₁, t₂] (r • g.1) -
      A * MvPolynomial.eval ![t₁, t₂, v₂ 0, v₂ 1] (r • g.1) -
      A * (r * c) * MvPolynomial.eval ![t₁, t₂, v₂ 0, v₂ 1] f.1 = 0
    simp only [MvPolynomial.smul_eq_C_mul, MvPolynomial.eval_mul, MvPolynomial.eval_C]
    linear_combination r * eg

theorem sectionEq4Submodule_def (v₁ v₂ : Fin 2 → ℂ) (f : Bihomogeneous ℂ 1 1) (A : ℂ) :
    (sectionEq4Submodule v₁ v₂ f A : Set (Bihomogeneous ℂ 1 1)) =
      { g | ∃ c : ℂ, SatisfiesSectionEq4 v₁ v₂ f A g c } :=
  (rfl)

@[simp]
theorem mem_sectionEq4Submodule_iff {v₁ v₂ : Fin 2 → ℂ} {f g : Bihomogeneous ℂ 1 1} {A : ℂ} :
    g ∈ sectionEq4Submodule v₁ v₂ f A ↔ ∃ c : ℂ, SatisfiesSectionEq4 v₁ v₂ f A g c :=
  (Iff.rfl)

/-- Linearity of a bidegree-`(1, 1)` form in its second projective argument `(t₁, t₂)`. -/
theorem eval_right_linear {R : Type*} [CommSemiring R] (g : Bihomogeneous R 1 1)
    (z₁ w₁ t₁ t₂ : R) :
    MvPolynomial.eval ![z₁, w₁, t₁, t₂] g.1 =
      t₁ * MvPolynomial.eval ![z₁, w₁, 1, 0] g.1 +
        t₂ * MvPolynomial.eval ![z₁, w₁, 0, 1] g.1 := by
  simp only [MvPolynomial.eval_eq', Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm2 : m 2 + m 3 = 1 := (g.2 m hm).2
  have hm23 : (m 2 = 1 ∧ m 3 = 0) ∨ (m 2 = 0 ∧ m 3 = 1) := by omega
  simp only [Fin.prod_univ_four]
  rcases hm23 with ⟨h2, h3⟩ | ⟨h2, h3⟩
  · change g.1.coeff m * (z₁ ^ m 0 * w₁ ^ m 1 * t₁ ^ m 2 * t₂ ^ m 3) =
      t₁ * (g.1.coeff m * (z₁ ^ m 0 * w₁ ^ m 1 * 1 ^ m 2 * 0 ^ m 3)) +
        t₂ * (g.1.coeff m * (z₁ ^ m 0 * w₁ ^ m 1 * 0 ^ m 2 * 1 ^ m 3))
    simp only [h2, h3, pow_one, pow_zero, mul_one, mul_zero, add_zero]
    ring
  · change g.1.coeff m * (z₁ ^ m 0 * w₁ ^ m 1 * t₁ ^ m 2 * t₂ ^ m 3) =
      t₁ * (g.1.coeff m * (z₁ ^ m 0 * w₁ ^ m 1 * 1 ^ m 2 * 0 ^ m 3)) +
        t₂ * (g.1.coeff m * (z₁ ^ m 0 * w₁ ^ m 1 * 0 ^ m 2 * 1 ^ m 3))
    simp only [h2, h3, pow_one, pow_zero, mul_one, mul_zero, zero_add]
    ring

/-- Linearity of a bidegree-`(1, 1)` form in its first projective argument `(t₁, t₂)`. -/
theorem eval_left_linear {R : Type*} [CommSemiring R] (g : Bihomogeneous R 1 1)
    (t₁ t₂ z₂ w₂ : R) :
    MvPolynomial.eval ![t₁, t₂, z₂, w₂] g.1 =
      t₁ * MvPolynomial.eval ![1, 0, z₂, w₂] g.1 +
        t₂ * MvPolynomial.eval ![0, 1, z₂, w₂] g.1 := by
  simp only [MvPolynomial.eval_eq', Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm1 : m 0 + m 1 = 1 := (g.2 m hm).1
  have hm01 : (m 0 = 1 ∧ m 1 = 0) ∨ (m 0 = 0 ∧ m 1 = 1) := by omega
  simp only [Fin.prod_univ_four]
  rcases hm01 with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · change g.1.coeff m * (t₁ ^ m 0 * t₂ ^ m 1 * z₂ ^ m 2 * w₂ ^ m 3) =
      t₁ * (g.1.coeff m * (1 ^ m 0 * 0 ^ m 1 * z₂ ^ m 2 * w₂ ^ m 3)) +
        t₂ * (g.1.coeff m * (0 ^ m 0 * 1 ^ m 1 * z₂ ^ m 2 * w₂ ^ m 3))
    simp only [h0, h1, pow_one, pow_zero, mul_one]
    ring
  · change g.1.coeff m * (t₁ ^ m 0 * t₂ ^ m 1 * z₂ ^ m 2 * w₂ ^ m 3) =
      t₁ * (g.1.coeff m * (1 ^ m 0 * 0 ^ m 1 * z₂ ^ m 2 * w₂ ^ m 3)) +
        t₂ * (g.1.coeff m * (0 ^ m 0 * 1 ^ m 1 * z₂ ^ m 2 * w₂ ^ m 3))
    simp only [h0, h1, pow_one, pow_zero, mul_one, mul_zero]
    ring

/-- Boundary defect linear map sending `g` to
`(g(v₁, (1,0)) - A g((1,0), v₂), g(v₁, (0,1)) - A g((0,1), v₂))`. -/
def gluingBoundaryMap (v₁ v₂ : Fin 2 → ℂ) (A : ℂ) :
    Bihomogeneous ℂ 1 1 →ₗ[ℂ] (ℂ × ℂ) where
  toFun g :=
    (MvPolynomial.eval ![v₁ 0, v₁ 1, 1, 0] g.1 -
        A * MvPolynomial.eval ![1, 0, v₂ 0, v₂ 1] g.1,
      MvPolynomial.eval ![v₁ 0, v₁ 1, 0, 1] g.1 -
        A * MvPolynomial.eval ![0, 1, v₂ 0, v₂ 1] g.1)
  map_add' g₁ g₂ := by ext <;> simp <;> ring
  map_smul' r g := by ext <;> simp <;> ring

/-- Boundary period vector `(A f((1,0), v₂), A f((0,1), v₂))` appearing in `(4)`. -/
def sectionBoundaryVec (v₂ : Fin 2 → ℂ) (f : Bihomogeneous ℂ 1 1) (A : ℂ) : ℂ × ℂ :=
  (A * MvPolynomial.eval ![1, 0, v₂ 0, v₂ 1] f.1,
    A * MvPolynomial.eval ![0, 1, v₂ 0, v₂ 1] f.1)

theorem mem_ker_gluingBoundaryMap_iff {v₁ v₂ : Fin 2 → ℂ} {A : ℂ} {g : Bihomogeneous ℂ 1 1} :
    g ∈ LinearMap.ker (gluingBoundaryMap v₁ v₂ A) ↔ SatisfiesGluingId1 v₁ v₂ g A := by
  rw [LinearMap.mem_ker, Prod.ext_iff]
  simp only [gluingBoundaryMap, LinearMap.coe_mk, AddHom.coe_mk, Prod.fst_zero, Prod.snd_zero]
  constructor
  · rintro ⟨h1, h2⟩ t₁ t₂
    rw [eval_right_linear g (v₁ 0) (v₁ 1) t₁ t₂, eval_left_linear g t₁ t₂ (v₂ 0) (v₂ 1)]
    linear_combination t₁ * h1 + t₂ * h2
  · intro hg
    exact ⟨hg 1 0, hg 0 1⟩

theorem satisfiesSectionEq4_iff_gluingBoundaryMap {v₁ v₂ : Fin 2 → ℂ}
    {f g : Bihomogeneous ℂ 1 1} {A c : ℂ} :
    SatisfiesSectionEq4 v₁ v₂ f A g c ↔
      gluingBoundaryMap v₁ v₂ A g = c • sectionBoundaryVec v₂ f A := by
  rw [Prod.ext_iff]
  simp only [gluingBoundaryMap, sectionBoundaryVec, LinearMap.coe_mk, AddHom.coe_mk,
    Prod.smul_mk, smul_eq_mul]
  constructor
  · intro hg
    refine ⟨?_, ?_⟩
    · have := hg 1 0; linear_combination this
    · have := hg 0 1; linear_combination this
  · rintro ⟨h1, h2⟩ t₁ t₂
    rw [eval_right_linear g (v₁ 0) (v₁ 1) t₁ t₂, eval_left_linear g t₁ t₂ (v₂ 0) (v₂ 1),
      eval_left_linear f t₁ t₂ (v₂ 0) (v₂ 1)]
    linear_combination t₁ * h1 + t₂ * h2

theorem sectionEq4Submodule_eq_comap (v₁ v₂ : Fin 2 → ℂ) (f : Bihomogeneous ℂ 1 1) (A : ℂ) :
    sectionEq4Submodule v₁ v₂ f A =
      (Submodule.span ℂ {sectionBoundaryVec v₂ f A}).comap (gluingBoundaryMap v₁ v₂ A) := by
  ext g
  simp only [mem_sectionEq4Submodule_iff, Submodule.mem_comap, Submodule.mem_span_singleton,
    satisfiesSectionEq4_iff_gluingBoundaryMap, eq_comm]

theorem gluingBoundaryMap_surjective {v₁ v₂ : Fin 2 → ℂ} {A : ℂ}
    (hp : v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0 ≠ 0) (hA : A ≠ 0) :
    Function.Surjective (gluingBoundaryMap v₁ v₂ A) := by
  rintro ⟨y₁, y₂⟩
  have hmk : ∀ α β γ δ : ℂ, gluingBoundaryMap v₁ v₂ A (mkBihomogeneous11 α β γ δ) =
      ((v₁ 0 - A * v₂ 0) * α - A * v₂ 1 * β + v₁ 1 * γ,
        v₁ 0 * β - A * v₂ 0 * γ + (v₁ 1 - A * v₂ 1) * δ) := by
    intro α β γ δ
    ext <;> simp [gluingBoundaryMap] <;> ring
  by_cases h23 : A ^ 2 * v₂ 0 * v₂ 1 - v₁ 0 * v₁ 1 ≠ 0
  · set Δ := A ^ 2 * v₂ 0 * v₂ 1 - v₁ 0 * v₁ 1
    refine ⟨mkBihomogeneous11 0 ((-A * v₂ 0 * y₁ - v₁ 1 * y₂) / Δ)
      ((-v₁ 0 * y₁ - A * v₂ 1 * y₂) / Δ) 0, ?_⟩
    rw [hmk]; ext
    · dsimp only
      have hnum : (v₁ 0 - A * v₂ 0) * 0 - A * v₂ 1 * ((-A * v₂ 0 * y₁ - v₁ 1 * y₂) / Δ) +
          v₁ 1 * ((-v₁ 0 * y₁ - A * v₂ 1 * y₂) / Δ) = Δ * y₁ / Δ := by
        simp only [Δ]; ring
      rw [hnum, mul_div_cancel_left₀ y₁ h23]
    · dsimp only
      have hnum : v₁ 0 * ((-A * v₂ 0 * y₁ - v₁ 1 * y₂) / Δ) -
          A * v₂ 0 * ((-v₁ 0 * y₁ - A * v₂ 1 * y₂) / Δ) + (v₁ 1 - A * v₂ 1) * 0 = Δ * y₂ / Δ := by
        simp only [Δ]; ring
      rw [hnum, mul_div_cancel_left₀ y₂ h23]
  · by_cases h12 : v₁ 0 * (v₁ 0 - A * v₂ 0) ≠ 0
    · have hd1 : v₁ 0 - A * v₂ 0 ≠ 0 := right_ne_zero_of_mul h12
      have hv10 : v₁ 0 ≠ 0 := left_ne_zero_of_mul h12
      refine ⟨mkBihomogeneous11 ((y₁ + A * v₂ 1 * (y₂ / v₁ 0)) / (v₁ 0 - A * v₂ 0))
        (y₂ / v₁ 0) 0 0, ?_⟩
      rw [hmk]; ext
      · dsimp only; rw [mul_div_cancel₀ _ hd1]; ring
      · dsimp only; rw [mul_div_cancel₀ _ hv10]; ring
    · by_cases h13 : -A * v₂ 0 * (v₁ 0 - A * v₂ 0) ≠ 0
      · have hd1 : v₁ 0 - A * v₂ 0 ≠ 0 := right_ne_zero_of_mul h13
        have hv20 : -A * v₂ 0 ≠ 0 := left_ne_zero_of_mul h13
        refine ⟨mkBihomogeneous11 ((y₁ - v₁ 1 * (y₂ / (-A * v₂ 0))) / (v₁ 0 - A * v₂ 0))
          0 (y₂ / (-A * v₂ 0)) 0, ?_⟩
        rw [hmk]; ext
        · dsimp only; rw [mul_div_cancel₀ _ hd1]; ring
        · dsimp only
          have hterm : v₁ 0 * 0 - A * v₂ 0 * (y₂ / (-A * v₂ 0)) + (v₁ 1 - A * v₂ 1) * 0 =
              (-A * v₂ 0) * (y₂ / (-A * v₂ 0)) := by ring
          rw [hterm, mul_div_cancel₀ _ hv20]
      · by_cases h24 : -A * v₂ 1 * (v₁ 1 - A * v₂ 1) ≠ 0
        · have hd2 : v₁ 1 - A * v₂ 1 ≠ 0 := right_ne_zero_of_mul h24
          have hv21 : -A * v₂ 1 ≠ 0 := left_ne_zero_of_mul h24
          refine ⟨mkBihomogeneous11 0 (y₁ / (-A * v₂ 1)) 0
            ((y₂ - v₁ 0 * (y₁ / (-A * v₂ 1))) / (v₁ 1 - A * v₂ 1)), ?_⟩
          rw [hmk]; ext
          · dsimp only
            have hterm : (v₁ 0 - A * v₂ 0) * 0 - A * v₂ 1 * (y₁ / (-A * v₂ 1)) + v₁ 1 * 0 =
                (-A * v₂ 1) * (y₁ / (-A * v₂ 1)) := by ring
            rw [hterm, mul_div_cancel₀ _ hv21]
          · dsimp only
            have hterm : v₁ 0 * (y₁ / (-A * v₂ 1)) - A * v₂ 0 * 0 +
                (v₁ 1 - A * v₂ 1) * ((y₂ - v₁ 0 * (y₁ / (-A * v₂ 1))) / (v₁ 1 - A * v₂ 1)) =
                v₁ 0 * (y₁ / (-A * v₂ 1)) +
                  (v₁ 1 - A * v₂ 1) * ((y₂ - v₁ 0 * (y₁ / (-A * v₂ 1))) / (v₁ 1 - A * v₂ 1)) := by
              ring
            rw [hterm, mul_div_cancel₀ _ hd2]
            ring
        · by_cases h34 : v₁ 1 * (v₁ 1 - A * v₂ 1) ≠ 0
          · have hd2 : v₁ 1 - A * v₂ 1 ≠ 0 := right_ne_zero_of_mul h34
            have hv11 : v₁ 1 ≠ 0 := left_ne_zero_of_mul h34
            refine ⟨mkBihomogeneous11 0 0 (y₁ / v₁ 1)
              ((y₂ + A * v₂ 0 * (y₁ / v₁ 1)) / (v₁ 1 - A * v₂ 1)), ?_⟩
            rw [hmk]; ext
            · dsimp only
              have hterm : (v₁ 0 - A * v₂ 0) * 0 - A * v₂ 1 * 0 + v₁ 1 * (y₁ / v₁ 1) =
                  v₁ 1 * (y₁ / v₁ 1) := by ring
              rw [hterm, mul_div_cancel₀ _ hv11]
            · dsimp only
              have hterm : v₁ 0 * 0 - A * v₂ 0 * (y₁ / v₁ 1) +
                  (v₁ 1 - A * v₂ 1) * ((y₂ + A * v₂ 0 * (y₁ / v₁ 1)) / (v₁ 1 - A * v₂ 1)) =
                  -A * v₂ 0 * (y₁ / v₁ 1) +
                    (v₁ 1 - A * v₂ 1) * ((y₂ + A * v₂ 0 * (y₁ / v₁ 1)) / (v₁ 1 - A * v₂ 1)) := by
                ring
              rw [hterm, mul_div_cancel₀ _ hd2]
              ring
          · exfalso
            push Not at h12 h13 h24 h34
            have heq0 : v₁ 0 = A * v₂ 0 := by
              by_contra hne
              have hd : v₁ 0 - A * v₂ 0 ≠ 0 := sub_ne_zero.mpr hne
              have hv10 : v₁ 0 = 0 := (mul_eq_zero.mp h12).resolve_right hd
              have hv20 : v₂ 0 = 0 := by
                have := (mul_eq_zero.mp h13).resolve_right hd
                exact (mul_eq_zero.mp this).resolve_left (neg_ne_zero.mpr hA)
              apply hp
              simp [hv10, hv20]
            have heq1 : v₁ 1 = A * v₂ 1 := by
              by_contra hne
              have hd : v₁ 1 - A * v₂ 1 ≠ 0 := sub_ne_zero.mpr hne
              have hv11 : v₁ 1 = 0 := (mul_eq_zero.mp h34).resolve_right hd
              have hv21 : v₂ 1 = 0 := by
                have := (mul_eq_zero.mp h24).resolve_right hd
                exact (mul_eq_zero.mp this).resolve_left (neg_ne_zero.mpr hA)
              apply hp
              simp [hv11, hv21]
            apply hp
            rw [heq0, heq1]
            ring

theorem finrank_ker_gluingBoundaryMap {v₁ v₂ : Fin 2 → ℂ} {A : ℂ}
    (hp : v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0 ≠ 0) (hA : A ≠ 0) :
    Module.finrank ℂ (LinearMap.ker (gluingBoundaryMap v₁ v₂ A)) = 2 := by
  have hfin : Module.Finite ℂ (Bihomogeneous ℂ 1 1) :=
    Module.Finite.equiv (bihomogeneousLinearEquiv ℂ 1 1).symm
  have h := LinearMap.finrank_range_add_finrank_ker (gluingBoundaryMap v₁ v₂ A)
  rw [LinearMap.range_eq_top.mpr (gluingBoundaryMap_surjective hp hA), finrank_top,
    Module.finrank_prod, Module.finrank_self, finrank_bihomogeneous 1 1] at h
  omega

/-- Dimension of the space of bidegree-`(1, 1)` forms satisfying `(4)` equals `3`
(`main.tex:486`). -/
theorem finrank_sectionEq4Submodule {v₁ v₂ : Fin 2 → ℂ} {f : Bihomogeneous ℂ 1 1} {A : ℂ}
    (hp : v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0 ≠ 0) (hA : A ≠ 0)
    (hf_nz : ∃ t₁ t₂ : ℂ, MvPolynomial.eval ![t₁, t₂, v₂ 0, v₂ 1] f.1 ≠ 0) :
    Module.finrank ℂ (sectionEq4Submodule v₁ v₂ f A) = 3 := by
  have hfinB : Module.Finite ℂ (Bihomogeneous ℂ 1 1) :=
    Module.Finite.equiv (bihomogeneousLinearEquiv ℂ 1 1).symm
  let u := sectionBoundaryVec v₂ f A
  have hu : u ≠ 0 := by
    intro hu0
    rcases hf_nz with ⟨t₁, t₂, hne⟩
    apply hne
    have h1 : A * MvPolynomial.eval ![1, 0, v₂ 0, v₂ 1] f.1 = 0 := congrArg Prod.fst hu0
    have h2 : A * MvPolynomial.eval ![0, 1, v₂ 0, v₂ 1] f.1 = 0 := congrArg Prod.snd hu0
    rw [eval_left_linear f t₁ t₂ (v₂ 0) (v₂ 1)]
    have e1 : MvPolynomial.eval ![1, 0, v₂ 0, v₂ 1] f.1 = 0 := (mul_eq_zero.mp h1).resolve_left hA
    have e2 : MvPolynomial.eval ![0, 1, v₂ 0, v₂ 1] f.1 = 0 := (mul_eq_zero.mp h2).resolve_left hA
    simp [e1, e2]
  rw [sectionEq4Submodule_eq_comap]
  let W := (Submodule.span ℂ {u}).comap (gluingBoundaryMap v₁ v₂ A)
  have hfinW : Module.Finite ℂ W := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian W)
  let φ : W →ₗ[ℂ] Submodule.span ℂ {u} :=
    { toFun := fun g => ⟨gluingBoundaryMap v₁ v₂ A g.1, g.2⟩
      map_add' := fun g₁ g₂ => Subtype.ext (map_add (gluingBoundaryMap v₁ v₂ A) g₁.1 g₂.1)
      map_smul' := fun r g => Subtype.ext (map_smul (gluingBoundaryMap v₁ v₂ A) r g.1) }
  have hφ_surj : Function.Surjective φ := by
    rintro ⟨y, hy⟩
    obtain ⟨g, rfl⟩ := gluingBoundaryMap_surjective hp hA y
    exact ⟨⟨g, hy⟩, rfl⟩
  have hker_eq : Module.finrank ℂ (LinearMap.ker φ) =
      Module.finrank ℂ (LinearMap.ker (gluingBoundaryMap v₁ v₂ A)) := by
    refine LinearEquiv.finrank_eq
      { toFun := fun g => ⟨g.1.1, by
          have hg := Subtype.ext_iff.mp (LinearMap.mem_ker.mp g.2)
          exact LinearMap.mem_ker.mpr hg⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun g => ⟨⟨g.1, by
          rw [Submodule.mem_comap, LinearMap.mem_ker.mp g.2]
          exact Submodule.zero_mem _⟩,
          LinearMap.mem_ker.mpr (Subtype.ext (LinearMap.mem_ker.mp g.2))⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  have hrk := LinearMap.finrank_range_add_finrank_ker φ
  rw [LinearMap.range_eq_top.mpr hφ_surj, finrank_top, finrank_span_singleton hu,
    hker_eq, finrank_ker_gluingBoundaryMap hp hA] at hrk
  change Module.finrank ℂ W = 3
  omega

/-- Any three linearly independent forms `f, f₁, f₂` satisfying `(4)` span the entire
`3`-dimensional solution space (`main.tex:493–496`). -/
theorem span_eq_sectionEq4Submodule {v₁ v₂ : Fin 2 → ℂ} {f f₁ f₂ : Bihomogeneous ℂ 1 1} {A : ℂ}
    (hp : v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0 ≠ 0) (hA : A ≠ 0) (hf1 : SatisfiesGluingId1 v₁ v₂ f A)
    (hf_nz : ∃ t₁ t₂ : ℂ, MvPolynomial.eval ![t₁, t₂, v₂ 0, v₂ 1] f.1 ≠ 0)
    (hf₁_mem : f₁ ∈ sectionEq4Submodule v₁ v₂ f A)
    (hf₂_mem : f₂ ∈ sectionEq4Submodule v₁ v₂ f A)
    (hli : LinearIndependent ℂ ![f, f₁, f₂]) :
    Submodule.span ℂ ({f, f₁, f₂} : Set (Bihomogeneous ℂ 1 1)) =
      sectionEq4Submodule v₁ v₂ f A := by
  have hfinrank : Module.finrank ℂ (sectionEq4Submodule v₁ v₂ f A) = 3 :=
    finrank_sectionEq4Submodule hp hA hf_nz
  have hfin : Module.Finite ℂ (sectionEq4Submodule v₁ v₂ f A) :=
    Module.finite_of_finrank_pos (by omega)
  have hf_mem : f ∈ sectionEq4Submodule v₁ v₂ f A := ⟨0, hf1.satisfiesSectionEq4_zero⟩
  let vec : Fin 3 → sectionEq4Submodule v₁ v₂ f A :=
    ![⟨f, hf_mem⟩, ⟨f₁, hf₁_mem⟩, ⟨f₂, hf₂_mem⟩]
  have hcomp : (sectionEq4Submodule v₁ v₂ f A).subtype ∘ vec = ![f, f₁, f₂] := by
    ext i
    fin_cases i <;> rfl
  have hliW : LinearIndependent ℂ vec := by
    have hli' : LinearIndependent ℂ ((sectionEq4Submodule v₁ v₂ f A).subtype ∘ vec) := by
      simpa only [hcomp] using hli
    exact hli'.of_comp (sectionEq4Submodule v₁ v₂ f A).subtype
  have hcard : Fintype.card (Fin 3) = Module.finrank ℂ (sectionEq4Submodule v₁ v₂ f A) := by
    rw [Fintype.card_fin, hfinrank]
  have htop : Submodule.span ℂ (Set.range vec) = ⊤ :=
    hliW.span_eq_top_of_card_eq_finrank hcard
  have hmap := congrArg (Submodule.map (sectionEq4Submodule v₁ v₂ f A).subtype) htop
  rw [Submodule.map_span, ← Set.range_comp, hcomp, Submodule.map_top, Submodule.range_subtype]
    at hmap
  have hrange : Set.range (![f, f₁, f₂] : Fin 3 → Bihomogeneous ℂ 1 1) = {f, f₁, f₂} := by
    ext x
    simp only [Set.mem_range, Fin.exists_fin_succ, Fin.isValue, Matrix.cons_val_zero,
      IsEmpty.exists_iff, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  rwa [hrange] at hmap

/-! ### Commutative Ring `MeromorphicGammaRing` ($A_f$) -/

/-- Gluing compatibility condition for a bidegree-`(n, n)` form `g`:
`g(v₁, t) - A ^ n g(t, v₂) = 0`. -/
def SatisfiesGluingIdN (v₁ v₂ : Fin 2 → ℂ) (A : ℂ) (n : ℕ)
    (g : Bihomogeneous ℂ n n) : Prop :=
  ∀ t₁ t₂ : ℂ,
    MvPolynomial.eval ![v₁ 0, v₁ 1, t₁, t₂] g.1 -
      A ^ n * MvPolynomial.eval ![t₁, t₂, v₂ 0, v₂ 1] g.1 = 0

theorem satisfiesGluingIdN_def (v₁ v₂ : Fin 2 → ℂ) (A : ℂ) (n : ℕ)
    (g : Bihomogeneous ℂ n n) :
    SatisfiesGluingIdN v₁ v₂ A n g ↔
      ∀ t₁ t₂ : ℂ,
        MvPolynomial.eval ![v₁ 0, v₁ 1, t₁, t₂] g.1 -
          A ^ n * MvPolynomial.eval ![t₁, t₂, v₂ 0, v₂ 1] g.1 = 0 :=
  Iff.rfl

@[simp]
theorem satisfiesGluingIdN_iff {v₁ v₂ : Fin 2 → ℂ} {A : ℂ} {n : ℕ}
    {g : Bihomogeneous ℂ n n} :
    SatisfiesGluingIdN v₁ v₂ A n g ↔
      ∀ t₁ t₂ : ℂ,
        MvPolynomial.eval ![v₁ 0, v₁ 1, t₁, t₂] g.1 =
          A ^ n * MvPolynomial.eval ![t₁, t₂, v₂ 0, v₂ 1] g.1 := by
  simp only [SatisfiesGluingIdN, sub_eq_zero]

theorem SatisfiesGluingId1.satisfiesGluingIdN_pow {v₁ v₂ : Fin 2 → ℂ}
    {f : Bihomogeneous ℂ 1 1} {A : ℂ} (hf1 : SatisfiesGluingId1 v₁ v₂ f A) (n : ℕ) :
    SatisfiesGluingIdN v₁ v₂ A n (f.pow n) := by
  intro t₁ t₂
  simp only [Bihomogeneous.pow_coe, MvPolynomial.eval_pow, satisfiesGluingId1_iff.mp hf1 t₁ t₂,
    mul_pow, sub_self]

/-- Numerator-degree pairs `(n, g)` representing formal quotients `g / f ^ n` on `Γ`. -/
abbrev MeromorphicGammaPre (v₁ v₂ : Fin 2 → ℂ) (A : ℂ) : Type :=
  { p : (n : ℕ) × Bihomogeneous ℂ n n // SatisfiesGluingIdN v₁ v₂ A p.1 p.2 }

/-- Equivalence relation `(n, g) ~ (m, h) ↔ g * f ^ m = h * f ^ n` on `MeromorphicGammaPre`. -/
def meromorphicGammaSetoid (v₁ v₂ : Fin 2 → ℂ) (f : Bihomogeneous ℂ 1 1) (A : ℂ)
    (hf0 : f.1 ≠ 0) : Setoid (MeromorphicGammaPre v₁ v₂ A) where
  r p q := p.1.2.1 * f.1 ^ q.1.1 = q.1.2.1 * f.1 ^ p.1.1
  iseqv :=
    { refl := fun _ => rfl
      symm := fun h => h.symm
      trans := by
        intro p q r hpq hqr
        have hmul : (p.1.2.1 * f.1 ^ r.1.1) * f.1 ^ q.1.1 =
            (r.1.2.1 * f.1 ^ p.1.1) * f.1 ^ q.1.1 := by
          calc
            (p.1.2.1 * f.1 ^ r.1.1) * f.1 ^ q.1.1 =
                (p.1.2.1 * f.1 ^ q.1.1) * f.1 ^ r.1.1 := by ring
            _ = (q.1.2.1 * f.1 ^ p.1.1) * f.1 ^ r.1.1 := by rw [hpq]
            _ = (q.1.2.1 * f.1 ^ r.1.1) * f.1 ^ p.1.1 := by ring
            _ = (r.1.2.1 * f.1 ^ q.1.1) * f.1 ^ p.1.1 := by rw [hqr]
            _ = (r.1.2.1 * f.1 ^ p.1.1) * f.1 ^ q.1.1 := by ring
        exact mul_right_cancel₀ (pow_ne_zero q.1.1 hf0) hmul }

theorem meromorphicGammaSetoid_def (v₁ v₂ : Fin 2 → ℂ) (f : Bihomogeneous ℂ 1 1) (A : ℂ)
    (hf0 : f.1 ≠ 0) (p q : MeromorphicGammaPre v₁ v₂ A) :
    (meromorphicGammaSetoid v₁ v₂ f A hf0).r p q ↔
      p.1.2.1 * f.1 ^ q.1.1 = q.1.2.1 * f.1 ^ p.1.1 :=
  (Iff.rfl)

/-- The commutative ring $A_f$ (`main.tex:235`) of meromorphic functions on $\Gamma$ with poles
supported on $\{f = 0\}$. -/
abbrev MeromorphicGammaRing (v₁ v₂ : Fin 2 → ℂ) (f : Bihomogeneous ℂ 1 1) (A : ℂ)
    (_hf1 : SatisfiesGluingId1 v₁ v₂ f A) (hf0 : f.1 ≠ 0) : Type :=
  Quotient (meromorphicGammaSetoid v₁ v₂ f A hf0)

/-- Quotient constructor for `MeromorphicGammaRing`. -/
def MeromorphicGammaRing.mk {v₁ v₂ : Fin 2 → ℂ} {f : Bihomogeneous ℂ 1 1} {A : ℂ}
    (hf1 : SatisfiesGluingId1 v₁ v₂ f A) (hf0 : f.1 ≠ 0)
    (n : ℕ) (g : Bihomogeneous ℂ n n) (hg : SatisfiesGluingIdN v₁ v₂ A n g) :
    MeromorphicGammaRing v₁ v₂ f A hf1 hf0 :=
  Quotient.mk (meromorphicGammaSetoid v₁ v₂ f A hf0) ⟨⟨n, g⟩, hg⟩

theorem MeromorphicGammaRing.mk_def {v₁ v₂ : Fin 2 → ℂ} {f : Bihomogeneous ℂ 1 1} {A : ℂ}
    (hf1 : SatisfiesGluingId1 v₁ v₂ f A) (hf0 : f.1 ≠ 0)
    (n : ℕ) (g : Bihomogeneous ℂ n n) (hg : SatisfiesGluingIdN v₁ v₂ A n g) :
    MeromorphicGammaRing.mk hf1 hf0 n g hg =
      Quotient.mk (meromorphicGammaSetoid v₁ v₂ f A hf0) ⟨⟨n, g⟩, hg⟩ :=
  (rfl)

theorem MeromorphicGammaRing.mk_eq_mk_iff {v₁ v₂ : Fin 2 → ℂ} {f : Bihomogeneous ℂ 1 1} {A : ℂ}
    {hf1 : SatisfiesGluingId1 v₁ v₂ f A} {hf0 : f.1 ≠ 0}
    {n m : ℕ} {g : Bihomogeneous ℂ n n} {h : Bihomogeneous ℂ m m}
    {hg : SatisfiesGluingIdN v₁ v₂ A n g} {hh : SatisfiesGluingIdN v₁ v₂ A m h} :
    MeromorphicGammaRing.mk hf1 hf0 n g hg = MeromorphicGammaRing.mk hf1 hf0 m h hh ↔
      g.1 * f.1 ^ m = h.1 * f.1 ^ n := by
  rw [MeromorphicGammaRing.mk_def, MeromorphicGammaRing.mk_def, Quotient.eq]
  exact meromorphicGammaSetoid_def v₁ v₂ f A hf0 ⟨⟨n, g⟩, hg⟩ ⟨⟨m, h⟩, hh⟩

/-- Pre-element for `0`. -/
def meromorphicGammaZeroPre (v₁ v₂ : Fin 2 → ℂ) (A : ℂ) : MeromorphicGammaPre v₁ v₂ A :=
  ⟨⟨0, 0⟩, fun _ _ => by simp⟩

/-- Pre-element for `1`. -/
def meromorphicGammaOnePre (v₁ v₂ : Fin 2 → ℂ) (A : ℂ) : MeromorphicGammaPre v₁ v₂ A :=
  ⟨⟨0, ⟨1, isBihomogeneous_one⟩⟩, fun _ _ => by simp⟩

/-- Pre-element for `p + q`. -/
def meromorphicGammaAddPre {v₁ v₂ : Fin 2 → ℂ} {f : Bihomogeneous ℂ 1 1} {A : ℂ}
    (hf1 : SatisfiesGluingId1 v₁ v₂ f A)
    (p q : MeromorphicGammaPre v₁ v₂ A) : MeromorphicGammaPre v₁ v₂ A :=
  ⟨⟨p.1.1 + q.1.1,
    ⟨p.1.2.1 * f.1 ^ q.1.1 + q.1.2.1 * f.1 ^ p.1.1,
      (p.1.2.2.mul (f.2.pow_diag q.1.1)).add
        (by simpa [Nat.add_comm] using q.1.2.2.mul (f.2.pow_diag p.1.1))⟩⟩, by
    intro t₁ t₂
    have hp := satisfiesGluingIdN_iff.mp p.2 t₁ t₂
    have hq := satisfiesGluingIdN_iff.mp q.2 t₁ t₂
    have hf := satisfiesGluingId1_iff.mp hf1 t₁ t₂
    simp only [MvPolynomial.eval_add, MvPolynomial.eval_mul, MvPolynomial.eval_pow,
      hp, hq, hf, mul_pow, pow_add]
    ring⟩

/-- Pre-element for `-p`. -/
def meromorphicGammaNegPre {v₁ v₂ : Fin 2 → ℂ} {A : ℂ}
    (p : MeromorphicGammaPre v₁ v₂ A) : MeromorphicGammaPre v₁ v₂ A :=
  ⟨⟨p.1.1, -p.1.2⟩, by
    intro t₁ t₂
    have hp := satisfiesGluingIdN_iff.mp p.2 t₁ t₂
    simp only [Submodule.coe_neg, MvPolynomial.eval_neg, hp]
    ring⟩

/-- Pre-element for `p * q`. -/
def meromorphicGammaMulPre {v₁ v₂ : Fin 2 → ℂ} {A : ℂ}
    (p q : MeromorphicGammaPre v₁ v₂ A) : MeromorphicGammaPre v₁ v₂ A :=
  ⟨⟨p.1.1 + q.1.1, p.1.2.mul q.1.2⟩, by
    intro t₁ t₂
    have hp := satisfiesGluingIdN_iff.mp p.2 t₁ t₂
    have hq := satisfiesGluingIdN_iff.mp q.2 t₁ t₂
    simp only [Bihomogeneous.mul_coe, MvPolynomial.eval_mul, hp, hq, pow_add]
    ring⟩

/-- Pre-element for `k • p` (`k : ℕ`). -/
def meromorphicGammaNsmulPre {v₁ v₂ : Fin 2 → ℂ} {A : ℂ}
    (k : ℕ) (p : MeromorphicGammaPre v₁ v₂ A) : MeromorphicGammaPre v₁ v₂ A :=
  ⟨⟨p.1.1, k • p.1.2⟩, by
    intro t₁ t₂
    have hp := satisfiesGluingIdN_iff.mp p.2 t₁ t₂
    change MvPolynomial.eval ![v₁ 0, v₁ 1, t₁, t₂] (k • p.1.2.1) -
      A ^ p.1.1 * MvPolynomial.eval ![t₁, t₂, v₂ 0, v₂ 1] (k • p.1.2.1) = 0
    simp only [nsmul_eq_mul, MvPolynomial.eval_mul, map_natCast, hp]
    ring⟩

/-- Pre-element for `k • p` (`k : ℤ`). -/
def meromorphicGammaZsmulPre {v₁ v₂ : Fin 2 → ℂ} {A : ℂ}
    (k : ℤ) (p : MeromorphicGammaPre v₁ v₂ A) : MeromorphicGammaPre v₁ v₂ A :=
  ⟨⟨p.1.1, k • p.1.2⟩, by
    intro t₁ t₂
    have hp := satisfiesGluingIdN_iff.mp p.2 t₁ t₂
    change MvPolynomial.eval ![v₁ 0, v₁ 1, t₁, t₂] (k • p.1.2.1) -
      A ^ p.1.1 * MvPolynomial.eval ![t₁, t₂, v₂ 0, v₂ 1] (k • p.1.2.1) = 0
    simp only [zsmul_eq_mul, MvPolynomial.eval_mul, map_intCast, hp]
    ring⟩

/-- Pre-element for `p ^ k`. -/
def meromorphicGammaNpowPre {v₁ v₂ : Fin 2 → ℂ} {A : ℂ}
    (k : ℕ) (p : MeromorphicGammaPre v₁ v₂ A) : MeromorphicGammaPre v₁ v₂ A :=
  ⟨⟨k * p.1.1, ⟨p.1.2.1 ^ k, p.1.2.2.pow k⟩⟩, by
    intro t₁ t₂
    have hp := satisfiesGluingIdN_iff.mp p.2 t₁ t₂
    simp only [MvPolynomial.eval_pow, hp, mul_pow, pow_mul]
    ring⟩

instance instCommRingMeromorphicGammaRing {v₁ v₂ : Fin 2 → ℂ} {f : Bihomogeneous ℂ 1 1} {A : ℂ}
    (hf1 : SatisfiesGluingId1 v₁ v₂ f A) (hf0 : f.1 ≠ 0) :
    CommRing (MeromorphicGammaRing v₁ v₂ f A hf1 hf0) where
  zero := Quotient.mk _ (meromorphicGammaZeroPre v₁ v₂ A)
  one := Quotient.mk _ (meromorphicGammaOnePre v₁ v₂ A)
  add := Quotient.map₂ (meromorphicGammaAddPre hf1) (by
    intro p₁ p₂ hp q₁ q₂ hq
    change (p₁.1.2.1 * f.1 ^ q₁.1.1 + q₁.1.2.1 * f.1 ^ p₁.1.1) * f.1 ^ (p₂.1.1 + q₂.1.1) =
      (p₂.1.2.1 * f.1 ^ q₂.1.1 + q₂.1.2.1 * f.1 ^ p₂.1.1) * f.1 ^ (p₁.1.1 + q₁.1.1)
    change p₁.1.2.1 * f.1 ^ p₂.1.1 = p₂.1.2.1 * f.1 ^ p₁.1.1 at hp
    change q₁.1.2.1 * f.1 ^ q₂.1.1 = q₂.1.2.1 * f.1 ^ q₁.1.1 at hq
    calc
      (p₁.1.2.1 * f.1 ^ q₁.1.1 + q₁.1.2.1 * f.1 ^ p₁.1.1) * f.1 ^ (p₂.1.1 + q₂.1.1) =
          (p₁.1.2.1 * f.1 ^ p₂.1.1) * f.1 ^ (q₁.1.1 + q₂.1.1) +
            (q₁.1.2.1 * f.1 ^ q₂.1.1) * f.1 ^ (p₁.1.1 + p₂.1.1) := by
          simp only [pow_add]; ring
      _ = (p₂.1.2.1 * f.1 ^ p₁.1.1) * f.1 ^ (q₁.1.1 + q₂.1.1) +
            (q₂.1.2.1 * f.1 ^ q₁.1.1) * f.1 ^ (p₁.1.1 + p₂.1.1) := by rw [hp, hq]
      _ = (p₂.1.2.1 * f.1 ^ q₂.1.1 + q₂.1.2.1 * f.1 ^ p₂.1.1) * f.1 ^ (p₁.1.1 + q₁.1.1) := by
          simp only [pow_add]; ring)
  neg := Quotient.map meromorphicGammaNegPre (by
    intro p q hp
    change p.1.2.1 * f.1 ^ q.1.1 = q.1.2.1 * f.1 ^ p.1.1 at hp
    change (-p.1.2.1) * f.1 ^ q.1.1 = (-q.1.2.1) * f.1 ^ p.1.1
    rw [neg_mul, neg_mul, hp])
  mul := Quotient.map₂ meromorphicGammaMulPre (by
    intro p₁ p₂ hp q₁ q₂ hq
    change p₁.1.2.1 * f.1 ^ p₂.1.1 = p₂.1.2.1 * f.1 ^ p₁.1.1 at hp
    change q₁.1.2.1 * f.1 ^ q₂.1.1 = q₂.1.2.1 * f.1 ^ q₁.1.1 at hq
    change (p₁.1.2.1 * q₁.1.2.1) * f.1 ^ (p₂.1.1 + q₂.1.1) =
      (p₂.1.2.1 * q₂.1.2.1) * f.1 ^ (p₁.1.1 + q₁.1.1)
    calc
      (p₁.1.2.1 * q₁.1.2.1) * f.1 ^ (p₂.1.1 + q₂.1.1) =
          (p₁.1.2.1 * f.1 ^ p₂.1.1) * (q₁.1.2.1 * f.1 ^ q₂.1.1) := by simp only [pow_add]; ring
      _ = (p₂.1.2.1 * f.1 ^ p₁.1.1) * (q₂.1.2.1 * f.1 ^ q₁.1.1) := by rw [hp, hq]
      _ = (p₂.1.2.1 * q₂.1.2.1) * f.1 ^ (p₁.1.1 + q₁.1.1) := by simp only [pow_add]; ring)
  nsmul k := Quotient.map (meromorphicGammaNsmulPre k) (by
    intro p q hp
    change p.1.2.1 * f.1 ^ q.1.1 = q.1.2.1 * f.1 ^ p.1.1 at hp
    change (k • p.1.2.1) * f.1 ^ q.1.1 = (k • q.1.2.1) * f.1 ^ p.1.1
    simp only [nsmul_eq_mul, mul_assoc, hp])
  zsmul k := Quotient.map (meromorphicGammaZsmulPre k) (by
    intro p q hp
    change p.1.2.1 * f.1 ^ q.1.1 = q.1.2.1 * f.1 ^ p.1.1 at hp
    change (k • p.1.2.1) * f.1 ^ q.1.1 = (k • q.1.2.1) * f.1 ^ p.1.1
    simp only [zsmul_eq_mul, mul_assoc, hp])
  npow k := Quotient.map (meromorphicGammaNpowPre k) (by
    intro p q hp
    change p.1.2.1 * f.1 ^ q.1.1 = q.1.2.1 * f.1 ^ p.1.1 at hp
    change p.1.2.1 ^ k * f.1 ^ (k * q.1.1) = q.1.2.1 ^ k * f.1 ^ (k * p.1.1)
    rw [pow_mul', pow_mul', ← mul_pow, ← mul_pow, hp])
  add_assoc a b c := Quotient.inductionOn₃ a b c fun p q r => Quotient.sound (by
    change ((p.1.2.1 * f.1 ^ q.1.1 + q.1.2.1 * f.1 ^ p.1.1) * f.1 ^ r.1.1 +
        r.1.2.1 * f.1 ^ (p.1.1 + q.1.1)) * f.1 ^ (p.1.1 + (q.1.1 + r.1.1)) =
      (p.1.2.1 * f.1 ^ (q.1.1 + r.1.1) +
        (q.1.2.1 * f.1 ^ r.1.1 + r.1.2.1 * f.1 ^ q.1.1) * f.1 ^ p.1.1) *
        f.1 ^ (p.1.1 + q.1.1 + r.1.1)
    simp only [pow_add]; ring)
  zero_add a := Quotient.inductionOn a fun p => Quotient.sound (by
    change (0 * f.1 ^ p.1.1 + p.1.2.1 * f.1 ^ 0) * f.1 ^ p.1.1 =
      p.1.2.1 * f.1 ^ (0 + p.1.1)
    simp only [pow_add]; ring)
  add_zero a := Quotient.inductionOn a fun p => Quotient.sound (by
    change (p.1.2.1 * f.1 ^ 0 + 0 * f.1 ^ p.1.1) * f.1 ^ p.1.1 =
      p.1.2.1 * f.1 ^ (p.1.1 + 0)
    simp only [pow_add]; ring)
  nsmul_zero a := Quotient.inductionOn a fun p => Quotient.sound (by
    change ((0 : ℕ) • p.1.2.1) * f.1 ^ 0 = 0 * f.1 ^ p.1.1
    simp)
  nsmul_succ k a := Quotient.inductionOn a fun p => Quotient.sound (by
    change ((k + 1) • p.1.2.1) * f.1 ^ (p.1.1 + p.1.1) =
      ((k • p.1.2.1) * f.1 ^ p.1.1 + p.1.2.1 * f.1 ^ p.1.1) * f.1 ^ p.1.1
    simp only [nsmul_eq_mul, Nat.cast_add, Nat.cast_one, pow_add]; ring)
  zsmul_zero' a := Quotient.inductionOn a fun p => Quotient.sound (by
    change ((0 : ℤ) • p.1.2.1) * f.1 ^ 0 = 0 * f.1 ^ p.1.1
    simp)
  zsmul_succ' k a := Quotient.inductionOn a fun p => Quotient.sound (by
    change ((k.succ : ℤ) • p.1.2.1) * f.1 ^ (p.1.1 + p.1.1) =
      (((k : ℤ) • p.1.2.1) * f.1 ^ p.1.1 + p.1.2.1 * f.1 ^ p.1.1) * f.1 ^ p.1.1
    simp only [zsmul_eq_mul, pow_add]; push_cast; ring)
  zsmul_neg' k a := Quotient.inductionOn a fun p => Quotient.sound (by
    change ((Int.negSucc k : ℤ) • p.1.2.1) * f.1 ^ p.1.1 =
      (-((k.succ : ℤ) • p.1.2.1)) * f.1 ^ p.1.1
    simp only [zsmul_eq_mul, Int.cast_negSucc, Int.cast_natCast]; ring)
  neg_add_cancel a := Quotient.inductionOn a fun p => Quotient.sound (by
    change ((-p.1.2.1) * f.1 ^ p.1.1 + p.1.2.1 * f.1 ^ p.1.1) * f.1 ^ 0 =
      0 * f.1 ^ (p.1.1 + p.1.1)
    ring)
  add_comm a b := Quotient.inductionOn₂ a b fun p q => Quotient.sound (by
    change (p.1.2.1 * f.1 ^ q.1.1 + q.1.2.1 * f.1 ^ p.1.1) * f.1 ^ (q.1.1 + p.1.1) =
      (q.1.2.1 * f.1 ^ p.1.1 + p.1.2.1 * f.1 ^ q.1.1) * f.1 ^ (p.1.1 + q.1.1)
    rw [Nat.add_comm q.1.1 p.1.1]; ring)
  mul_assoc a b c := Quotient.inductionOn₃ a b c fun p q r => Quotient.sound (by
    change (p.1.2.1 * q.1.2.1 * r.1.2.1) * f.1 ^ (p.1.1 + (q.1.1 + r.1.1)) =
      (p.1.2.1 * (q.1.2.1 * r.1.2.1)) * f.1 ^ (p.1.1 + q.1.1 + r.1.1)
    simp only [Nat.add_assoc, mul_assoc])
  one_mul a := Quotient.inductionOn a fun p => Quotient.sound (by
    change (1 * p.1.2.1) * f.1 ^ p.1.1 = p.1.2.1 * f.1 ^ (0 + p.1.1)
    simp)
  mul_one a := Quotient.inductionOn a fun p => Quotient.sound (by
    change (p.1.2.1 * 1) * f.1 ^ p.1.1 = p.1.2.1 * f.1 ^ (p.1.1 + 0)
    simp)
  npow_zero a := Quotient.inductionOn a fun p => Quotient.sound (by
    change p.1.2.1 ^ 0 * f.1 ^ 0 = 1 * f.1 ^ (0 * p.1.1)
    simp)
  npow_succ k a := Quotient.inductionOn a fun p => Quotient.sound (by
    change p.1.2.1 ^ (k + 1) * f.1 ^ (k * p.1.1 + p.1.1) =
      (p.1.2.1 ^ k * p.1.2.1) * f.1 ^ ((k + 1) * p.1.1)
    rw [pow_succ, Nat.succ_mul])
  left_distrib a b c := Quotient.inductionOn₃ a b c fun p q r => Quotient.sound (by
    change (p.1.2.1 * (q.1.2.1 * f.1 ^ r.1.1 + r.1.2.1 * f.1 ^ q.1.1)) *
        f.1 ^ (p.1.1 + q.1.1 + (p.1.1 + r.1.1)) =
      ((p.1.2.1 * q.1.2.1) * f.1 ^ (p.1.1 + r.1.1) +
        (p.1.2.1 * r.1.2.1) * f.1 ^ (p.1.1 + q.1.1)) * f.1 ^ (p.1.1 + (q.1.1 + r.1.1))
    simp only [pow_add]; ring)
  right_distrib a b c := Quotient.inductionOn₃ a b c fun p q r => Quotient.sound (by
    change ((p.1.2.1 * f.1 ^ q.1.1 + q.1.2.1 * f.1 ^ p.1.1) * r.1.2.1) *
        f.1 ^ (p.1.1 + r.1.1 + (q.1.1 + r.1.1)) =
      ((p.1.2.1 * r.1.2.1) * f.1 ^ (q.1.1 + r.1.1) +
        (q.1.2.1 * r.1.2.1) * f.1 ^ (p.1.1 + r.1.1)) * f.1 ^ (p.1.1 + q.1.1 + r.1.1)
    simp only [pow_add]; ring)
  zero_mul a := Quotient.inductionOn a fun p => Quotient.sound (by
    change (0 * p.1.2.1) * f.1 ^ 0 = 0 * f.1 ^ (0 + p.1.1)
    simp)
  mul_zero a := Quotient.inductionOn a fun p => Quotient.sound (by
    change (p.1.2.1 * 0) * f.1 ^ 0 = 0 * f.1 ^ (p.1.1 + 0)
    simp)
  mul_comm a b := Quotient.inductionOn₂ a b fun p q => Quotient.sound (by
    change (p.1.2.1 * q.1.2.1) * f.1 ^ (q.1.1 + p.1.1) =
      (q.1.2.1 * p.1.2.1) * f.1 ^ (p.1.1 + q.1.1)
    rw [Nat.add_comm q.1.1 p.1.1, mul_comm p.1.2.1 q.1.2.1])

/-- Scalar multiplication of `MeromorphicGammaRing` by `ℂ`. -/
def meromorphicGammaSmul {v₁ v₂ : Fin 2 → ℂ} {f : Bihomogeneous ℂ 1 1} {A : ℂ}
    {hf1 : SatisfiesGluingId1 v₁ v₂ f A} {hf0 : f.1 ≠ 0} (c : ℂ) :
    MeromorphicGammaRing v₁ v₂ f A hf1 hf0 → MeromorphicGammaRing v₁ v₂ f A hf1 hf0 :=
  Quotient.map
    (fun p => ⟨⟨p.1.1, c • p.1.2⟩, by
      intro t₁ t₂
      have hp := satisfiesGluingIdN_iff.mp p.2 t₁ t₂
      change MvPolynomial.eval ![v₁ 0, v₁ 1, t₁, t₂] (c • p.1.2.1) -
        A ^ p.1.1 * MvPolynomial.eval ![t₁, t₂, v₂ 0, v₂ 1] (c • p.1.2.1) = 0
      simp only [MvPolynomial.smul_eq_C_mul, MvPolynomial.eval_mul, MvPolynomial.eval_C, hp]
      ring⟩)
    (by
      intro p q hp
      change p.1.2.1 * f.1 ^ q.1.1 = q.1.2.1 * f.1 ^ p.1.1 at hp
      change (c • p.1.2.1) * f.1 ^ q.1.1 = (c • q.1.2.1) * f.1 ^ p.1.1
      simp only [MvPolynomial.smul_eq_C_mul, mul_assoc, hp])

theorem MeromorphicGammaRing.exists_rep {v₁ v₂ : Fin 2 → ℂ} {f : Bihomogeneous ℂ 1 1} {A : ℂ}
    {hf1 : SatisfiesGluingId1 v₁ v₂ f A} {hf0 : f.1 ≠ 0}
    (x : MeromorphicGammaRing v₁ v₂ f A hf1 hf0) :
    ∃ (n : ℕ) (g : Bihomogeneous ℂ n n) (hg : SatisfiesGluingIdN v₁ v₂ A n g),
      x = MeromorphicGammaRing.mk hf1 hf0 n g hg :=
  Quotient.inductionOn x fun p => ⟨p.1.1, p.1.2, p.2, (MeromorphicGammaRing.mk_def ..).symm⟩

private theorem meromorphicGamma_zero_eq {v₁ v₂ : Fin 2 → ℂ} {f : Bihomogeneous ℂ 1 1} {A : ℂ}
    (hf1 : SatisfiesGluingId1 v₁ v₂ f A) (hf0 : f.1 ≠ 0) :
    (0 : MeromorphicGammaRing v₁ v₂ f A hf1 hf0) =
      Quotient.mk (meromorphicGammaSetoid v₁ v₂ f A hf0) (meromorphicGammaZeroPre v₁ v₂ A) :=
  rfl

private theorem meromorphicGamma_one_eq {v₁ v₂ : Fin 2 → ℂ} {f : Bihomogeneous ℂ 1 1} {A : ℂ}
    (hf1 : SatisfiesGluingId1 v₁ v₂ f A) (hf0 : f.1 ≠ 0) :
    (1 : MeromorphicGammaRing v₁ v₂ f A hf1 hf0) =
      Quotient.mk (meromorphicGammaSetoid v₁ v₂ f A hf0) (meromorphicGammaOnePre v₁ v₂ A) :=
  rfl

private theorem meromorphicGamma_add_mk_eq {v₁ v₂ : Fin 2 → ℂ} {f : Bihomogeneous ℂ 1 1} {A : ℂ}
    (hf1 : SatisfiesGluingId1 v₁ v₂ f A) (hf0 : f.1 ≠ 0)
    (n m : ℕ) (g : Bihomogeneous ℂ n n) (h : Bihomogeneous ℂ m m)
    (hg : SatisfiesGluingIdN v₁ v₂ A n g) (hh : SatisfiesGluingIdN v₁ v₂ A m h) :
    MeromorphicGammaRing.mk hf1 hf0 n g hg + MeromorphicGammaRing.mk hf1 hf0 m h hh =
      Quotient.mk (meromorphicGammaSetoid v₁ v₂ f A hf0)
        (meromorphicGammaAddPre hf1 ⟨⟨n, g⟩, hg⟩ ⟨⟨m, h⟩, hh⟩) :=
  rfl

private theorem meromorphicGamma_mul_mk_eq {v₁ v₂ : Fin 2 → ℂ} {f : Bihomogeneous ℂ 1 1} {A : ℂ}
    (hf1 : SatisfiesGluingId1 v₁ v₂ f A) (hf0 : f.1 ≠ 0)
    (n m : ℕ) (g : Bihomogeneous ℂ n n) (h : Bihomogeneous ℂ m m)
    (hg : SatisfiesGluingIdN v₁ v₂ A n g) (hh : SatisfiesGluingIdN v₁ v₂ A m h) :
    MeromorphicGammaRing.mk hf1 hf0 n g hg * MeromorphicGammaRing.mk hf1 hf0 m h hh =
      Quotient.mk (meromorphicGammaSetoid v₁ v₂ f A hf0)
        (meromorphicGammaMulPre ⟨⟨n, g⟩, hg⟩ ⟨⟨m, h⟩, hh⟩) :=
  rfl

private theorem meromorphicGammaSmul_mk_eq {v₁ v₂ : Fin 2 → ℂ} {f : Bihomogeneous ℂ 1 1} {A : ℂ}
    (hf1 : SatisfiesGluingId1 v₁ v₂ f A) (hf0 : f.1 ≠ 0) (c : ℂ)
    (n : ℕ) (g : Bihomogeneous ℂ n n) (hg : SatisfiesGluingIdN v₁ v₂ A n g) :
    meromorphicGammaSmul c (MeromorphicGammaRing.mk hf1 hf0 n g hg) =
      Quotient.mk (meromorphicGammaSetoid v₁ v₂ f A hf0)
        ⟨⟨n, c • g⟩, by
          intro t₁ t₂
          have hp := satisfiesGluingIdN_iff.mp hg t₁ t₂
          change MvPolynomial.eval ![v₁ 0, v₁ 1, t₁, t₂] (c • g.1) -
            A ^ n * MvPolynomial.eval ![t₁, t₂, v₂ 0, v₂ 1] (c • g.1) = 0
          simp only [MvPolynomial.smul_eq_C_mul, MvPolynomial.eval_mul, MvPolynomial.eval_C, hp]
          ring⟩ :=
  rfl

instance instAlgebraComplexMeromorphicGammaRing {v₁ v₂ : Fin 2 → ℂ}
    {f : Bihomogeneous ℂ 1 1} {A : ℂ}
    (hf1 : SatisfiesGluingId1 v₁ v₂ f A) (hf0 : f.1 ≠ 0) :
    Algebra ℂ (MeromorphicGammaRing v₁ v₂ f A hf1 hf0) where
  smul := meromorphicGammaSmul
  algebraMap :=
    { toFun := fun c =>
        MeromorphicGammaRing.mk hf1 hf0 0
          ⟨MvPolynomial.C c, mem_bihomogeneousSubmodule_iff.mpr (isBihomogeneous_C c)⟩
          (satisfiesGluingIdN_iff.mpr fun _ _ => by simp)
      map_one' := by
        rw [MeromorphicGammaRing.mk_def, meromorphicGamma_one_eq]
        exact Quotient.sound (by
          change MvPolynomial.C (1 : ℂ) * f.1 ^ 0 = 1 * f.1 ^ 0
          simp)
      map_mul' := fun c₁ c₂ => by
        rw [meromorphicGamma_mul_mk_eq, MeromorphicGammaRing.mk_def]
        exact Quotient.sound (by
          change MvPolynomial.C (c₁ * c₂) * f.1 ^ (0 + 0) =
            (MvPolynomial.C c₁ * MvPolynomial.C c₂) * f.1 ^ 0
          simp)
      map_zero' := by
        rw [MeromorphicGammaRing.mk_def, meromorphicGamma_zero_eq]
        exact Quotient.sound (by
          change MvPolynomial.C (0 : ℂ) * f.1 ^ 0 = 0 * f.1 ^ 0
          simp)
      map_add' := fun c₁ c₂ => by
        rw [meromorphicGamma_add_mk_eq, MeromorphicGammaRing.mk_def]
        exact Quotient.sound (by
          change MvPolynomial.C (c₁ + c₂) * f.1 ^ (0 + 0) =
            (MvPolynomial.C c₁ * f.1 ^ 0 + MvPolynomial.C c₂ * f.1 ^ 0) * f.1 ^ 0
          simp) }
  commutes' _ _ := mul_comm _ _
  smul_def' c x := by
    obtain ⟨n, g, hg, rfl⟩ := MeromorphicGammaRing.exists_rep x
    change meromorphicGammaSmul c (MeromorphicGammaRing.mk hf1 hf0 n g hg) =
      MeromorphicGammaRing.mk hf1 hf0 0
        ⟨MvPolynomial.C c, mem_bihomogeneousSubmodule_iff.mpr (isBihomogeneous_C c)⟩
        (satisfiesGluingIdN_iff.mpr fun _ _ => by simp) *
        MeromorphicGammaRing.mk hf1 hf0 n g hg
    rw [meromorphicGammaSmul_mk_eq, meromorphicGamma_mul_mk_eq]
    exact Quotient.sound (by
      change (c • g.1) * f.1 ^ (0 + n) = (MvPolynomial.C c * g.1) * f.1 ^ n
      simp [MvPolynomial.smul_eq_C_mul])

@[simp]
theorem MeromorphicGammaRing.mk_mul {v₁ v₂ : Fin 2 → ℂ} {f : Bihomogeneous ℂ 1 1} {A : ℂ}
    (hf1 : SatisfiesGluingId1 v₁ v₂ f A) (hf0 : f.1 ≠ 0)
    (n m : ℕ) (g : Bihomogeneous ℂ n n) (h : Bihomogeneous ℂ m m)
    (hg : SatisfiesGluingIdN v₁ v₂ A n g) (hh : SatisfiesGluingIdN v₁ v₂ A m h) :
    MeromorphicGammaRing.mk hf1 hf0 n g hg * MeromorphicGammaRing.mk hf1 hf0 m h hh =
      MeromorphicGammaRing.mk hf1 hf0 (n + m) (g.mul h) (by
        intro t₁ t₂
        have hg' := satisfiesGluingIdN_iff.mp hg t₁ t₂
        have hh' := satisfiesGluingIdN_iff.mp hh t₁ t₂
        simp only [Bihomogeneous.mul_coe, MvPolynomial.eval_mul, hg', hh', pow_add]
        ring) := by
  rw [meromorphicGamma_mul_mk_eq, MeromorphicGammaRing.mk_def]
  exact Quotient.sound rfl

private theorem meromorphicGamma_smul_mk_aux {v₁ v₂ : Fin 2 → ℂ} {f : Bihomogeneous ℂ 1 1}
    {A : ℂ} (hf1 : SatisfiesGluingId1 v₁ v₂ f A) (hf0 : f.1 ≠ 0) (c : ℂ)
    (n : ℕ) (g : Bihomogeneous ℂ n n) (hg : SatisfiesGluingIdN v₁ v₂ A n g)
    (hcg : SatisfiesGluingIdN v₁ v₂ A n (c • g)) :
    c • MeromorphicGammaRing.mk hf1 hf0 n g hg =
      MeromorphicGammaRing.mk hf1 hf0 n (c • g) hcg :=
  rfl

@[simp]
theorem MeromorphicGammaRing.mk_smul {v₁ v₂ : Fin 2 → ℂ} {f : Bihomogeneous ℂ 1 1} {A : ℂ}
    (hf1 : SatisfiesGluingId1 v₁ v₂ f A) (hf0 : f.1 ≠ 0) (c : ℂ)
    (n : ℕ) (g : Bihomogeneous ℂ n n) (hg : SatisfiesGluingIdN v₁ v₂ A n g) :
    c • MeromorphicGammaRing.mk hf1 hf0 n g hg =
      MeromorphicGammaRing.mk hf1 hf0 n (c • g) (by
        intro t₁ t₂
        have hg' := satisfiesGluingIdN_iff.mp hg t₁ t₂
        change MvPolynomial.eval ![v₁ 0, v₁ 1, t₁, t₂] (c • g.1) -
          A ^ n * MvPolynomial.eval ![t₁, t₂, v₂ 0, v₂ 1] (c • g.1) = 0
        simp only [MvPolynomial.smul_eq_C_mul, MvPolynomial.eval_mul, MvPolynomial.eval_C, hg']
        ring) :=
  meromorphicGamma_smul_mk_aux hf1 hf0 c n g hg _

@[simp]
theorem MeromorphicGammaRing.mk_zero {v₁ v₂ : Fin 2 → ℂ} {f : Bihomogeneous ℂ 1 1} {A : ℂ}
    (hf1 : SatisfiesGluingId1 v₁ v₂ f A) (hf0 : f.1 ≠ 0) :
    MeromorphicGammaRing.mk hf1 hf0 0 0
      (satisfiesGluingIdN_iff.mpr fun _ _ => by simp) = 0 := by
  rw [MeromorphicGammaRing.mk_def, meromorphicGamma_zero_eq]
  exact Quotient.sound rfl

@[simp]
theorem MeromorphicGammaRing.mk_one {v₁ v₂ : Fin 2 → ℂ} {f : Bihomogeneous ℂ 1 1} {A : ℂ}
    (hf1 : SatisfiesGluingId1 v₁ v₂ f A) (hf0 : f.1 ≠ 0) :
    MeromorphicGammaRing.mk hf1 hf0 0
      ⟨1, mem_bihomogeneousSubmodule_iff.mpr isBihomogeneous_one⟩
      (satisfiesGluingIdN_iff.mpr fun _ _ => by simp) = 1 := by
  rw [MeromorphicGammaRing.mk_def, meromorphicGamma_one_eq]
  exact Quotient.sound rfl

/-- Point evaluation `g / f ^ n ↦ g(z₁, w₁, z₂, w₂) / f(z₁, w₁, z₂, w₂) ^ n` on the complement of
`{f = 0}`, as a ring homomorphism `MeromorphicGammaRing ... →+* ℂ`. -/
def MeromorphicGammaRing.evalAt {v₁ v₂ : Fin 2 → ℂ} {f : Bihomogeneous ℂ 1 1} {A : ℂ}
    (hf1 : SatisfiesGluingId1 v₁ v₂ f A) (hf0 : f.1 ≠ 0)
    (z₁ w₁ z₂ w₂ : ℂ) (hfz : MvPolynomial.eval ![z₁, w₁, z₂, w₂] f.1 ≠ 0) :
    MeromorphicGammaRing v₁ v₂ f A hf1 hf0 →+* ℂ where
  toFun := Quotient.lift
    (fun p => MvPolynomial.eval ![z₁, w₁, z₂, w₂] p.1.2.1 /
      (MvPolynomial.eval ![z₁, w₁, z₂, w₂] f.1) ^ p.1.1)
    (by
      intro p q hpq
      change p.1.2.1 * f.1 ^ q.1.1 = q.1.2.1 * f.1 ^ p.1.1 at hpq
      have hev := congrArg (MvPolynomial.eval ![z₁, w₁, z₂, w₂]) hpq
      simp only [MvPolynomial.eval_mul, MvPolynomial.eval_pow] at hev
      rw [div_eq_div_iff (pow_ne_zero _ hfz) (pow_ne_zero _ hfz)]
      exact hev)
  map_one' := by
    change MvPolynomial.eval ![z₁, w₁, z₂, w₂] (1 : MvPolynomial (Fin 4) ℂ) /
      (MvPolynomial.eval ![z₁, w₁, z₂, w₂] f.1) ^ 0 = 1
    simp
  map_mul' a b := Quotient.inductionOn₂ a b fun p q => by
    change MvPolynomial.eval ![z₁, w₁, z₂, w₂] (p.1.2.1 * q.1.2.1) /
        (MvPolynomial.eval ![z₁, w₁, z₂, w₂] f.1) ^ (p.1.1 + q.1.1) =
      (MvPolynomial.eval ![z₁, w₁, z₂, w₂] p.1.2.1 /
          (MvPolynomial.eval ![z₁, w₁, z₂, w₂] f.1) ^ p.1.1) *
        (MvPolynomial.eval ![z₁, w₁, z₂, w₂] q.1.2.1 /
          (MvPolynomial.eval ![z₁, w₁, z₂, w₂] f.1) ^ q.1.1)
    rw [MvPolynomial.eval_mul, pow_add, div_mul_div_comm]
  map_zero' := by
    change MvPolynomial.eval ![z₁, w₁, z₂, w₂] (0 : MvPolynomial (Fin 4) ℂ) /
      (MvPolynomial.eval ![z₁, w₁, z₂, w₂] f.1) ^ 0 = 0
    simp
  map_add' a b := Quotient.inductionOn₂ a b fun p q => by
    change MvPolynomial.eval ![z₁, w₁, z₂, w₂]
          (p.1.2.1 * f.1 ^ q.1.1 + q.1.2.1 * f.1 ^ p.1.1) /
        (MvPolynomial.eval ![z₁, w₁, z₂, w₂] f.1) ^ (p.1.1 + q.1.1) =
      MvPolynomial.eval ![z₁, w₁, z₂, w₂] p.1.2.1 /
          (MvPolynomial.eval ![z₁, w₁, z₂, w₂] f.1) ^ p.1.1 +
        MvPolynomial.eval ![z₁, w₁, z₂, w₂] q.1.2.1 /
          (MvPolynomial.eval ![z₁, w₁, z₂, w₂] f.1) ^ q.1.1
    rw [div_add_div _ _ (pow_ne_zero p.1.1 hfz) (pow_ne_zero q.1.1 hfz), pow_add]
    simp only [MvPolynomial.eval_add, MvPolynomial.eval_mul, MvPolynomial.eval_pow,
      mul_comm ((MvPolynomial.eval ![z₁, w₁, z₂, w₂]) f.1 ^ p.1.1)]

@[simp]
theorem MeromorphicGammaRing.evalAt_mk {v₁ v₂ : Fin 2 → ℂ} {f : Bihomogeneous ℂ 1 1} {A : ℂ}
    (hf1 : SatisfiesGluingId1 v₁ v₂ f A) (hf0 : f.1 ≠ 0)
    (z₁ w₁ z₂ w₂ : ℂ) (hfz : MvPolynomial.eval ![z₁, w₁, z₂, w₂] f.1 ≠ 0)
    (n : ℕ) (g : Bihomogeneous ℂ n n) (hg : SatisfiesGluingIdN v₁ v₂ A n g) :
    MeromorphicGammaRing.evalAt hf1 hf0 z₁ w₁ z₂ w₂ hfz
        (MeromorphicGammaRing.mk hf1 hf0 n g hg) =
      MvPolynomial.eval ![z₁, w₁, z₂, w₂] g.1 /
        (MvPolynomial.eval ![z₁, w₁, z₂, w₂] f.1) ^ n :=
  (rfl)

/-- Projective invariance of `evalAt` under independent scaling of homogeneous coordinates
`(z₁, w₁) ↦ (a z₁, a w₁)` and `(z₂, w₂) ↦ (b z₂, b w₂)` for `a ≠ 0, b ≠ 0`. -/
theorem MeromorphicGammaRing.evalAt_scale {v₁ v₂ : Fin 2 → ℂ} {f : Bihomogeneous ℂ 1 1} {A : ℂ}
    (hf1 : SatisfiesGluingId1 v₁ v₂ f A) (hf0 : f.1 ≠ 0)
    {a b z₁ w₁ z₂ w₂ : ℂ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hfz : MvPolynomial.eval ![z₁, w₁, z₂, w₂] f.1 ≠ 0)
    (hfz' : MvPolynomial.eval ![a * z₁, a * w₁, b * z₂, b * w₂] f.1 ≠ 0)
    (x : MeromorphicGammaRing v₁ v₂ f A hf1 hf0) :
    MeromorphicGammaRing.evalAt hf1 hf0 (a * z₁) (a * w₁) (b * z₂) (b * w₂) hfz' x =
      MeromorphicGammaRing.evalAt hf1 hf0 z₁ w₁ z₂ w₂ hfz x := by
  refine Quotient.inductionOn x fun p => ?_
  change MvPolynomial.eval ![a * z₁, a * w₁, b * z₂, b * w₂] p.1.2.1 /
      (MvPolynomial.eval ![a * z₁, a * w₁, b * z₂, b * w₂] f.1) ^ p.1.1 =
    MvPolynomial.eval ![z₁, w₁, z₂, w₂] p.1.2.1 /
      (MvPolynomial.eval ![z₁, w₁, z₂, w₂] f.1) ^ p.1.1
  rw [p.1.2.2.eval_scale a b z₁ w₁ z₂ w₂, f.2.eval_scale a b z₁ w₁ z₂ w₂, pow_one, pow_one,
    mul_pow, mul_pow, mul_div_mul_left _ _ (mul_ne_zero (pow_ne_zero _ ha) (pow_ne_zero _ hb))]

/-- Gluing invariance of `evalAt` across `(v₁, t) ~ (t, v₂)` on `Γ`. -/
theorem MeromorphicGammaRing.evalAt_glue {v₁ v₂ : Fin 2 → ℂ} {f : Bihomogeneous ℂ 1 1} {A : ℂ}
    (hf1 : SatisfiesGluingId1 v₁ v₂ f A) (hf0 : f.1 ≠ 0)
    (t₁ t₂ : ℂ)
    (hfz₁ : MvPolynomial.eval ![v₁ 0, v₁ 1, t₁, t₂] f.1 ≠ 0)
    (hfz₂ : MvPolynomial.eval ![t₁, t₂, v₂ 0, v₂ 1] f.1 ≠ 0)
    (x : MeromorphicGammaRing v₁ v₂ f A hf1 hf0) :
    MeromorphicGammaRing.evalAt hf1 hf0 (v₁ 0) (v₁ 1) t₁ t₂ hfz₁ x =
      MeromorphicGammaRing.evalAt hf1 hf0 t₁ t₂ (v₂ 0) (v₂ 1) hfz₂ x := by
  refine Quotient.inductionOn x fun p => ?_
  change MvPolynomial.eval ![v₁ 0, v₁ 1, t₁, t₂] p.1.2.1 /
      (MvPolynomial.eval ![v₁ 0, v₁ 1, t₁, t₂] f.1) ^ p.1.1 =
    MvPolynomial.eval ![t₁, t₂, v₂ 0, v₂ 1] p.1.2.1 /
      (MvPolynomial.eval ![t₁, t₂, v₂ 0, v₂ 1] f.1) ^ p.1.1
  have hfg : MvPolynomial.eval ![v₁ 0, v₁ 1, t₁, t₂] f.1 =
      A * MvPolynomial.eval ![t₁, t₂, v₂ 0, v₂ 1] f.1 :=
    satisfiesGluingId1_iff.mp hf1 t₁ t₂
  have hA : A ≠ 0 := by
    intro hA0
    apply hfz₁
    simp [hfg, hA0]
  rw [satisfiesGluingIdN_iff.mp p.2 t₁ t₂, hfg, mul_pow,
    mul_div_mul_left _ _ (pow_ne_zero _ hA)]

/-- Faithfulness of `evalAt`: any element of `MeromorphicGammaRing` vanishing at all points
outside `{f = 0}` is `0`. -/
theorem MeromorphicGammaRing.eq_zero_of_forall_evalAt_eq_zero {v₁ v₂ : Fin 2 → ℂ}
    {f : Bihomogeneous ℂ 1 1} {A : ℂ}
    (hf1 : SatisfiesGluingId1 v₁ v₂ f A) (hf0 : f.1 ≠ 0)
    (x : MeromorphicGammaRing v₁ v₂ f A hf1 hf0)
    (hx : ∀ (z₁ w₁ z₂ w₂ : ℂ) (hfz : MvPolynomial.eval ![z₁, w₁, z₂, w₂] f.1 ≠ 0),
      MeromorphicGammaRing.evalAt hf1 hf0 z₁ w₁ z₂ w₂ hfz x = 0) :
    x = 0 := by
  induction x using Quotient.inductionOn with
  | h p =>
    refine Quotient.sound ?_
    change p.1.2.1 * f.1 ^ 0 = 0 * f.1 ^ p.1.1
    suffices hg0 : p.1.2.1 = 0 by simp [hg0]
    have hhom : MvPolynomial.IsHomogeneous (p.1.2.1 * f.1) ((p.1.1 + 1) + (p.1.1 + 1)) :=
      (p.1.2.2.mul f.2).isHomogeneous
    have hprod0 : p.1.2.1 * f.1 = 0 := by
      refine hhom.eq_zero_of_forall_eval_eq_zero fun r => ?_
      have hr : r = ![r 0, r 1, r 2, r 3] := by
        ext i; fin_cases i <;> rfl
      rw [hr, MvPolynomial.eval_mul]
      by_cases hfr : MvPolynomial.eval ![r 0, r 1, r 2, r 3] f.1 = 0
      · simp [hfr]
      · have hev := hx (r 0) (r 1) (r 2) (r 3) hfr
        change MvPolynomial.eval ![r 0, r 1, r 2, r 3] p.1.2.1 /
          (MvPolynomial.eval ![r 0, r 1, r 2, r 3] f.1) ^ p.1.1 = 0 at hev
        have hgr : MvPolynomial.eval ![r 0, r 1, r 2, r 3] p.1.2.1 = 0 :=
          (div_eq_zero_iff.mp hev).resolve_right (pow_ne_zero _ hfr)
        simp [hgr]
    exact (mul_eq_zero.mp hprod0).resolve_right hf0

end

end Papers.arxiv_0804_0117
