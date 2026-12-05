module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. E. Mironov, "On a Commutative Ring of
   Two Variable Differential Operators with Matrix Coefficients", arXiv:0804.0117 (v1),
   https://arxiv.org/abs/0804.0117. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
public import Papers.arxiv_0804_0117.AnalyticDiffOp
public import Papers.arxiv_0804_0117.GammaCoordinate
public import Papers.arxiv_0804_0117.GeneralConstruction

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Papers.arxiv_0804_0117.GammaDivisibility

/-!
# Baker–Akhiezer Ambient Space and `DiffOp2` Module Action

This module builds the ambient Baker–Akhiezer space `BakerAkhiezerAmbient p₀ f f₁ f₂ hf0`
for Section 2.2 (`main.tex:497–554`) of A. E. Mironov, *On a Commutative Ring of Two Variable
Differential Operators with Matrix Coefficients* (`arXiv:0804.0117v1`):

* `bihomOfComplex` embedding constant complex bihomogeneous forms into
  `Bihomogeneous (AnalyticGerm2 p₀) d₁ d₂`, and coefficientwise derivations `coeffMapMvPoly` /
  `coeffMapBihom`;
* `BakerAkhiezerAmbient p₀ f f₁ f₂ hf0` of formal expressions `(g / f^n) exp(x F₁ + y F₂)`
  with `Fᵢ = fᵢ / f`, equipped with `AddCommGroup` and `Module (AnalyticGerm2 p₀)`;
* analytic-germ evaluation `evalBA` outside `{f = 0}` and its faithfulness
  `eq_zero_of_forall_evalBA_eq_zero`;
* the partial differentiation operators `dxAction`, `dyAction`, the `DiffOp2 p₀`-module structure
  on `BakerAkhiezerAmbient`, and `IsScalarTower (AnalyticGerm2 p₀) (DiffOp2 p₀) ...`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_0804_0117

noncomputable section

/-! ### Constant-Coefficient Forms and Coefficientwise Derivations -/

/-- Injectivity of `algebraMap ℂ (AnalyticGerm2 p₀)` via point evaluation at `p₀`. -/
theorem algebraMap_analyticGerm2_injective (p₀ : ℂ × ℂ) :
    Function.Injective (algebraMap ℂ (AnalyticGerm2 p₀)) := by
  intro c₁ c₂ h
  have hev := congrArg (germEval p₀) h
  simpa only [germEval_algebraMap] using hev

/-- Embedding of a constant complex bihomogeneous form into
`Bihomogeneous (AnalyticGerm2 p₀) d₁ d₂`. -/
def bihomOfComplex (p₀ : ℂ × ℂ) {d₁ d₂ : ℕ} (P : Bihomogeneous ℂ d₁ d₂) :
    Bihomogeneous (AnalyticGerm2 p₀) d₁ d₂ :=
  ⟨MvPolynomial.map (algebraMap ℂ (AnalyticGerm2 p₀)) P.1,
    mem_bihomogeneousSubmodule_iff.mpr
      ((isBihomogeneous_def d₁ d₂
          (MvPolynomial.map (algebraMap ℂ (AnalyticGerm2 p₀)) P.1)).mpr fun m hm ↦
        (isBihomogeneous_def d₁ d₂ P.1).mp (mem_bihomogeneousSubmodule_iff.mp P.2)
          m (MvPolynomial.support_map_subset _ _ hm))⟩

theorem bihomOfComplex_def (p₀ : ℂ × ℂ) {d₁ d₂ : ℕ} (P : Bihomogeneous ℂ d₁ d₂) :
    bihomOfComplex p₀ P =
      ⟨MvPolynomial.map (algebraMap ℂ (AnalyticGerm2 p₀)) P.1,
        mem_bihomogeneousSubmodule_iff.mpr
          ((isBihomogeneous_def d₁ d₂
              (MvPolynomial.map (algebraMap ℂ (AnalyticGerm2 p₀)) P.1)).mpr fun m hm ↦
            (isBihomogeneous_def d₁ d₂ P.1).mp (mem_bihomogeneousSubmodule_iff.mp P.2)
              m (MvPolynomial.support_map_subset _ _ hm))⟩ :=
  (rfl)

@[simp]
theorem bihomOfComplex_coe (p₀ : ℂ × ℂ) {d₁ d₂ : ℕ} (P : Bihomogeneous ℂ d₁ d₂) :
    (bihomOfComplex p₀ P).1 = MvPolynomial.map (algebraMap ℂ (AnalyticGerm2 p₀)) P.1 :=
  (rfl)

theorem bihomOfComplex_ne_zero (p₀ : ℂ × ℂ) {d₁ d₂ : ℕ} {P : Bihomogeneous ℂ d₁ d₂}
    (hP : P.1 ≠ 0) : (bihomOfComplex p₀ P).1 ≠ 0 := by
  rw [bihomOfComplex_coe]
  intro h
  exact hP (MvPolynomial.map_injective _ (algebraMap_analyticGerm2_injective p₀)
    (by simpa using h))

theorem eval_bihomOfComplex (p₀ : ℂ × ℂ) {d₁ d₂ : ℕ} (P : Bihomogeneous ℂ d₁ d₂)
    (t : Fin 4 → ℂ) :
    MvPolynomial.eval (fun i ↦ algebraMap ℂ (AnalyticGerm2 p₀) (t i)) (bihomOfComplex p₀ P).1 =
      algebraMap ℂ (AnalyticGerm2 p₀) (MvPolynomial.eval t P.1) := by
  rw [bihomOfComplex_coe]
  induction P.1 using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

/-- Apply a `ℂ`-linear map `L : AnalyticGerm2 p₀ →ₗ[ℂ] AnalyticGerm2 p₀` coefficientwise to a
four-variable polynomial over `AnalyticGerm2 p₀`. -/
def coeffMapMvPoly (p₀ : ℂ × ℂ) (L : AnalyticGerm2 p₀ →ₗ[ℂ] AnalyticGerm2 p₀)
    (P : MvPolynomial (Fin 4) (AnalyticGerm2 p₀)) :
    MvPolynomial (Fin 4) (AnalyticGerm2 p₀) :=
  ∑ m ∈ P.support, MvPolynomial.monomial m (L (P.coeff m))

@[simp]
theorem coeff_coeffMapMvPoly (p₀ : ℂ × ℂ) (L : AnalyticGerm2 p₀ →ₗ[ℂ] AnalyticGerm2 p₀)
    (P : MvPolynomial (Fin 4) (AnalyticGerm2 p₀)) (m : Fin 4 →₀ ℕ) :
    (coeffMapMvPoly p₀ L P).coeff m = L (P.coeff m) := by
  classical
  rw [coeffMapMvPoly, MvPolynomial.coeff_sum]
  by_cases hm : m ∈ P.support
  · rw [Finset.sum_eq_single m]
    · simp
    · intro k _ hkm
      simp [MvPolynomial.coeff_monomial, hkm]
    · intro hnot
      exact absurd hm hnot
  · rw [MvPolynomial.notMem_support_iff.mp hm, map_zero]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hkm : k ≠ m := fun heq ↦ hm (heq ▸ hk)
    simp [MvPolynomial.coeff_monomial, hkm]

@[simp]
theorem coeffMapMvPoly_add (p₀ : ℂ × ℂ) (L : AnalyticGerm2 p₀ →ₗ[ℂ] AnalyticGerm2 p₀)
    (P Q : MvPolynomial (Fin 4) (AnalyticGerm2 p₀)) :
    coeffMapMvPoly p₀ L (P + Q) = coeffMapMvPoly p₀ L P + coeffMapMvPoly p₀ L Q := by
  ext m
  simp

@[simp]
theorem coeffMapMvPoly_smul_germ (p₀ : ℂ × ℂ)
    (δ : Derivation ℂ (AnalyticGerm2 p₀) (AnalyticGerm2 p₀))
    (a : AnalyticGerm2 p₀) (P : MvPolynomial (Fin 4) (AnalyticGerm2 p₀)) :
    coeffMapMvPoly p₀ δ.toLinearMap (a • P) =
      δ a • P + a • coeffMapMvPoly p₀ δ.toLinearMap P := by
  ext m
  simp [smul_eq_mul, Derivation.leibniz]
  ring

theorem coeffMapMvPoly_mul_deriv (p₀ : ℂ × ℂ)
    (δ : Derivation ℂ (AnalyticGerm2 p₀) (AnalyticGerm2 p₀))
    (P Q : MvPolynomial (Fin 4) (AnalyticGerm2 p₀)) :
    coeffMapMvPoly p₀ δ.toLinearMap (P * Q) =
      P * coeffMapMvPoly p₀ δ.toLinearMap Q + coeffMapMvPoly p₀ δ.toLinearMap P * Q := by
  classical
  refine MvPolynomial.ext _ _ fun m ↦ ?_
  have hadd : ∀ A B : MvPolynomial (Fin 4) (AnalyticGerm2 p₀),
      (A + B).coeff m = A.coeff m + B.coeff m := fun A B ↦ by
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  rw [hadd, coeff_coeffMapMvPoly, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul,
    MvPolynomial.coeff_mul]
  change δ (∑ x ∈ Finset.antidiagonal m, P.coeff x.1 * Q.coeff x.2) =
    (∑ x ∈ Finset.antidiagonal m, P.coeff x.1 * (coeffMapMvPoly p₀ δ.toLinearMap Q).coeff x.2) +
    (∑ x ∈ Finset.antidiagonal m, (coeffMapMvPoly p₀ δ.toLinearMap P).coeff x.1 * Q.coeff x.2)
  rw [map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ab _ ↦ ?_
  simp only [coeff_coeffMapMvPoly, Derivation.coeFn_coe, Derivation.leibniz, smul_eq_mul]
  ring

theorem coeffMapMvPoly_map_deriv (p₀ : ℂ × ℂ)
    (δ : Derivation ℂ (AnalyticGerm2 p₀) (AnalyticGerm2 p₀))
    (Q : MvPolynomial (Fin 4) ℂ) :
    coeffMapMvPoly p₀ δ.toLinearMap (MvPolynomial.map (algebraMap ℂ (AnalyticGerm2 p₀)) Q) = 0 := by
  refine MvPolynomial.ext _ _ fun m ↦ ?_
  simp [MvPolynomial.coeff_map]

theorem eval_coeffMapMvPoly (p₀ : ℂ × ℂ) (L : AnalyticGerm2 p₀ →ₗ[ℂ] AnalyticGerm2 p₀)
    (P : MvPolynomial (Fin 4) (AnalyticGerm2 p₀)) (t : Fin 4 → ℂ) :
    MvPolynomial.eval (fun i ↦ algebraMap ℂ (AnalyticGerm2 p₀) (t i))
        (coeffMapMvPoly p₀ L P) =
      L (MvPolynomial.eval (fun i ↦ algebraMap ℂ (AnalyticGerm2 p₀) (t i)) P) := by
  have hprod : ∀ m : Fin 4 →₀ ℕ,
      (m.prod fun i e ↦ (algebraMap ℂ (AnalyticGerm2 p₀) (t i)) ^ e) =
        algebraMap ℂ (AnalyticGerm2 p₀) (∏ i : Fin 4, t i ^ m i) := fun m ↦ by
    rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
    simp [map_prod, map_pow]
  have hterm : ∀ (a : AnalyticGerm2 p₀) (m : Fin 4 →₀ ℕ),
      L (a * algebraMap ℂ (AnalyticGerm2 p₀) (∏ i : Fin 4, t i ^ m i)) =
        L a * algebraMap ℂ (AnalyticGerm2 p₀) (∏ i : Fin 4, t i ^ m i) := fun a m ↦ by
    rw [mul_comm, ← Algebra.smul_def, L.map_smul, Algebra.smul_def, mul_comm]
  rw [coeffMapMvPoly, map_sum]
  conv_rhs => rw [P.as_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp only [MvPolynomial.eval_monomial, hprod, hterm]

theorem isBihomogeneous_coeffMapMvPoly (p₀ : ℂ × ℂ)
    (L : AnalyticGerm2 p₀ →ₗ[ℂ] AnalyticGerm2 p₀) {d₁ d₂ : ℕ}
    {P : MvPolynomial (Fin 4) (AnalyticGerm2 p₀)} (hP : IsBihomogeneous d₁ d₂ P) :
    IsBihomogeneous d₁ d₂ (coeffMapMvPoly p₀ L P) := by
  rw [isBihomogeneous_def]
  intro m hm
  rw [MvPolynomial.mem_support_iff, coeff_coeffMapMvPoly] at hm
  have hcm : P.coeff m ≠ 0 := fun h0 ↦ hm (by simp [h0])
  exact (isBihomogeneous_def d₁ d₂ P).mp hP m (MvPolynomial.mem_support_iff.mpr hcm)

/-- Coefficientwise application of a `ℂ`-linear map to `Bihomogeneous (AnalyticGerm2 p₀) d₁ d₂`. -/
def coeffMapBihom (p₀ : ℂ × ℂ) (L : AnalyticGerm2 p₀ →ₗ[ℂ] AnalyticGerm2 p₀) {d₁ d₂ : ℕ}
    (P : Bihomogeneous (AnalyticGerm2 p₀) d₁ d₂) :
    Bihomogeneous (AnalyticGerm2 p₀) d₁ d₂ :=
  ⟨coeffMapMvPoly p₀ L P.1, mem_bihomogeneousSubmodule_iff.mpr
    (isBihomogeneous_coeffMapMvPoly p₀ L (mem_bihomogeneousSubmodule_iff.mp P.2))⟩

@[simp]
theorem coeffMapBihom_coe (p₀ : ℂ × ℂ) (L : AnalyticGerm2 p₀ →ₗ[ℂ] AnalyticGerm2 p₀) {d₁ d₂ : ℕ}
    (P : Bihomogeneous (AnalyticGerm2 p₀) d₁ d₂) :
    (coeffMapBihom p₀ L P).1 = coeffMapMvPoly p₀ L P.1 :=
  (rfl)

/-! ### Baker–Akhiezer Ambient Space and Evaluation -/

/-- Formal numerator-degree pair `(n, g)` representing `(g / f^n) exp(x F₁ + y F₂)`. -/
abbrev BakerAkhiezerPre (p₀ : ℂ × ℂ) : Type :=
  (n : ℕ) × Bihomogeneous (AnalyticGerm2 p₀) n n

/-- Equivalence relation `(n, g) ~ (m, h) ↔ g * f^m = h * f^n` on `BakerAkhiezerPre p₀`. -/
def bakerAkhiezerSetoid (p₀ : ℂ × ℂ) (f : Bihomogeneous ℂ 1 1) (hf0 : f.1 ≠ 0) :
    Setoid (BakerAkhiezerPre p₀) where
  r p q := p.2.1 * (bihomOfComplex p₀ f).1 ^ q.1 = q.2.1 * (bihomOfComplex p₀ f).1 ^ p.1
  iseqv :=
    { refl := fun _ ↦ rfl
      symm := fun h ↦ h.symm
      trans := by
        intro p q r hpq hqr
        have hfne : (bihomOfComplex p₀ f).1 ≠ 0 := bihomOfComplex_ne_zero p₀ hf0
        have hmul : (p.2.1 * (bihomOfComplex p₀ f).1 ^ r.1) * (bihomOfComplex p₀ f).1 ^ q.1 =
            (r.2.1 * (bihomOfComplex p₀ f).1 ^ p.1) * (bihomOfComplex p₀ f).1 ^ q.1 := by
          calc (p.2.1 * (bihomOfComplex p₀ f).1 ^ r.1) * (bihomOfComplex p₀ f).1 ^ q.1
              = (p.2.1 * (bihomOfComplex p₀ f).1 ^ q.1) * (bihomOfComplex p₀ f).1 ^ r.1 := by ring
            _ = (q.2.1 * (bihomOfComplex p₀ f).1 ^ p.1) * (bihomOfComplex p₀ f).1 ^ r.1 := by
                rw [hpq]
            _ = (q.2.1 * (bihomOfComplex p₀ f).1 ^ r.1) * (bihomOfComplex p₀ f).1 ^ p.1 := by ring
            _ = (r.2.1 * (bihomOfComplex p₀ f).1 ^ q.1) * (bihomOfComplex p₀ f).1 ^ p.1 := by
                rw [hqr]
            _ = (r.2.1 * (bihomOfComplex p₀ f).1 ^ p.1) * (bihomOfComplex p₀ f).1 ^ q.1 := by ring
        exact mul_right_cancel₀ (pow_ne_zero q.1 hfne) hmul }

/-- The ambient space of formal Baker–Akhiezer functions `(g / f^n) exp(x F₁ + y F₂)` at
`p₀ ∈ ℂ × ℂ`, where `Fᵢ = fᵢ / f`. -/
abbrev BakerAkhiezerAmbient (p₀ : ℂ × ℂ) (f _f₁ _f₂ : Bihomogeneous ℂ 1 1)
    (hf0 : f.1 ≠ 0) : Type :=
  Quotient (bakerAkhiezerSetoid p₀ f hf0)

/-- Quotient constructor `[(n, g)]` in `BakerAkhiezerAmbient p₀ f f₁ f₂ hf0`. -/
def mkBA {p₀ : ℂ × ℂ} {f f₁ f₂ : Bihomogeneous ℂ 1 1} (hf0 : f.1 ≠ 0)
    (n : ℕ) (g : Bihomogeneous (AnalyticGerm2 p₀) n n) :
    BakerAkhiezerAmbient p₀ f f₁ f₂ hf0 :=
  Quotient.mk (bakerAkhiezerSetoid p₀ f hf0) ⟨n, g⟩

theorem mkBA_def {p₀ : ℂ × ℂ} {f f₁ f₂ : Bihomogeneous ℂ 1 1} (hf0 : f.1 ≠ 0)
    (n : ℕ) (g : Bihomogeneous (AnalyticGerm2 p₀) n n) :
    mkBA (f₁ := f₁) (f₂ := f₂) hf0 n g = Quotient.mk (bakerAkhiezerSetoid p₀ f hf0) ⟨n, g⟩ :=
  (rfl)

theorem mkBA_eq_mkBA_iff {p₀ : ℂ × ℂ} {f f₁ f₂ : Bihomogeneous ℂ 1 1} {hf0 : f.1 ≠ 0}
    {n m : ℕ} {g : Bihomogeneous (AnalyticGerm2 p₀) n n}
    {h : Bihomogeneous (AnalyticGerm2 p₀) m m} :
    mkBA (f₁ := f₁) (f₂ := f₂) hf0 n g = mkBA (f₁ := f₁) (f₂ := f₂) hf0 m h ↔
      g.1 * (bihomOfComplex p₀ f).1 ^ m = h.1 * (bihomOfComplex p₀ f).1 ^ n :=
  Quotient.eq

theorem mkBA_injective {p₀ : ℂ × ℂ} {f f₁ f₂ : Bihomogeneous ℂ 1 1} (hf0 : f.1 ≠ 0)
    (n : ℕ) : Function.Injective (mkBA (p₀ := p₀) (f := f) (f₁ := f₁) (f₂ := f₂) hf0 n) := by
  intro g h hgh
  rw [mkBA_eq_mkBA_iff] at hgh
  have hfne : (bihomOfComplex p₀ f).1 ≠ 0 := bihomOfComplex_ne_zero p₀ hf0
  exact Subtype.ext (mul_right_cancel₀ (pow_ne_zero n hfne) hgh)

theorem exists_rep_ba {p₀ : ℂ × ℂ} {f f₁ f₂ : Bihomogeneous ℂ 1 1} {hf0 : f.1 ≠ 0}
    (ψ : BakerAkhiezerAmbient p₀ f f₁ f₂ hf0) :
    ∃ (n : ℕ) (g : Bihomogeneous (AnalyticGerm2 p₀) n n), ψ = mkBA hf0 n g :=
  Quotient.inductionOn ψ fun p ↦ ⟨p.1, p.2, rfl⟩

/-- Representative-level addition on `BakerAkhiezerPre p₀`. -/
def baAddPre {p₀ : ℂ × ℂ} (f : Bihomogeneous ℂ 1 1)
    (p q : BakerAkhiezerPre p₀) : BakerAkhiezerPre p₀ :=
  ⟨p.1 + q.1,
    ⟨p.2.1 * (bihomOfComplex p₀ f).1 ^ q.1 + q.2.1 * (bihomOfComplex p₀ f).1 ^ p.1,
      mem_bihomogeneousSubmodule_iff.mpr
        (((mem_bihomogeneousSubmodule_iff.mp p.2.2).mul
          ((mem_bihomogeneousSubmodule_iff.mp (bihomOfComplex p₀ f).2).pow_diag q.1)).add
          (by
            simpa [Nat.add_comm] using
              (mem_bihomogeneousSubmodule_iff.mp q.2.2).mul
                ((mem_bihomogeneousSubmodule_iff.mp (bihomOfComplex p₀ f).2).pow_diag p.1)))⟩⟩

/-- Representative-level negation on `BakerAkhiezerPre p₀`. -/
def baNegPre {p₀ : ℂ × ℂ} (p : BakerAkhiezerPre p₀) : BakerAkhiezerPre p₀ :=
  ⟨p.1, -p.2⟩

/-- Representative-level `AnalyticGerm2 p₀`-scalar multiplication on `BakerAkhiezerPre p₀`. -/
def baSmulGermPre {p₀ : ℂ × ℂ} (a : AnalyticGerm2 p₀)
    (p : BakerAkhiezerPre p₀) : BakerAkhiezerPre p₀ :=
  ⟨p.1, a • p.2⟩

/-- Representative-level `ℕ`-scalar multiplication on `BakerAkhiezerPre p₀`. -/
def baNsmulPre {p₀ : ℂ × ℂ} (k : ℕ) (p : BakerAkhiezerPre p₀) : BakerAkhiezerPre p₀ :=
  ⟨p.1, k • p.2⟩

/-- Representative-level `ℤ`-scalar multiplication on `BakerAkhiezerPre p₀`. -/
def baZsmulPre {p₀ : ℂ × ℂ} (k : ℤ) (p : BakerAkhiezerPre p₀) : BakerAkhiezerPre p₀ :=
  ⟨p.1, k • p.2⟩

instance instAddCommGroupBakerAkhiezerAmbient (p₀ : ℂ × ℂ) (f f₁ f₂ : Bihomogeneous ℂ 1 1)
    (hf0 : f.1 ≠ 0) : AddCommGroup (BakerAkhiezerAmbient p₀ f f₁ f₂ hf0) where
  zero := Quotient.mk _ ⟨0, 0⟩
  add := Quotient.map₂ (baAddPre f) (by
    intro p₁ p₂ hp q₁ q₂ hq
    change (p₁.2.1 * (bihomOfComplex p₀ f).1 ^ q₁.1 +
        q₁.2.1 * (bihomOfComplex p₀ f).1 ^ p₁.1) *
        (bihomOfComplex p₀ f).1 ^ (p₂.1 + q₂.1) =
      (p₂.2.1 * (bihomOfComplex p₀ f).1 ^ q₂.1 +
        q₂.2.1 * (bihomOfComplex p₀ f).1 ^ p₂.1) *
        (bihomOfComplex p₀ f).1 ^ (p₁.1 + q₁.1)
    change p₁.2.1 * (bihomOfComplex p₀ f).1 ^ p₂.1 =
      p₂.2.1 * (bihomOfComplex p₀ f).1 ^ p₁.1 at hp
    change q₁.2.1 * (bihomOfComplex p₀ f).1 ^ q₂.1 =
      q₂.2.1 * (bihomOfComplex p₀ f).1 ^ q₁.1 at hq
    simp only [pow_add]
    calc (p₁.2.1 * (bihomOfComplex p₀ f).1 ^ q₁.1 +
            q₁.2.1 * (bihomOfComplex p₀ f).1 ^ p₁.1) *
            ((bihomOfComplex p₀ f).1 ^ p₂.1 * (bihomOfComplex p₀ f).1 ^ q₂.1)
        = (p₁.2.1 * (bihomOfComplex p₀ f).1 ^ p₂.1) *
              ((bihomOfComplex p₀ f).1 ^ q₁.1 * (bihomOfComplex p₀ f).1 ^ q₂.1) +
            (q₁.2.1 * (bihomOfComplex p₀ f).1 ^ q₂.1) *
              ((bihomOfComplex p₀ f).1 ^ p₁.1 * (bihomOfComplex p₀ f).1 ^ p₂.1) := by ring
      _ = (p₂.2.1 * (bihomOfComplex p₀ f).1 ^ p₁.1) *
              ((bihomOfComplex p₀ f).1 ^ q₁.1 * (bihomOfComplex p₀ f).1 ^ q₂.1) +
            (q₂.2.1 * (bihomOfComplex p₀ f).1 ^ q₁.1) *
              ((bihomOfComplex p₀ f).1 ^ p₁.1 * (bihomOfComplex p₀ f).1 ^ p₂.1) := by rw [hp, hq]
      _ = (p₂.2.1 * (bihomOfComplex p₀ f).1 ^ q₂.1 +
            q₂.2.1 * (bihomOfComplex p₀ f).1 ^ p₂.1) *
            ((bihomOfComplex p₀ f).1 ^ p₁.1 * (bihomOfComplex p₀ f).1 ^ q₁.1) := by ring)
  neg := Quotient.map baNegPre (by
    intro p q hp
    change p.2.1 * (bihomOfComplex p₀ f).1 ^ q.1 = q.2.1 * (bihomOfComplex p₀ f).1 ^ p.1 at hp
    change (-p.2.1) * (bihomOfComplex p₀ f).1 ^ q.1 = (-q.2.1) * (bihomOfComplex p₀ f).1 ^ p.1
    rw [neg_mul, neg_mul, hp])
  nsmul k := Quotient.map (baNsmulPre k) (by
    intro p q hp
    change p.2.1 * (bihomOfComplex p₀ f).1 ^ q.1 = q.2.1 * (bihomOfComplex p₀ f).1 ^ p.1 at hp
    change (k • p.2.1) * (bihomOfComplex p₀ f).1 ^ q.1 =
      (k • q.2.1) * (bihomOfComplex p₀ f).1 ^ p.1
    simp only [nsmul_eq_mul, mul_assoc, hp])
  zsmul k := Quotient.map (baZsmulPre k) (by
    intro p q hp
    change p.2.1 * (bihomOfComplex p₀ f).1 ^ q.1 = q.2.1 * (bihomOfComplex p₀ f).1 ^ p.1 at hp
    change (k • p.2.1) * (bihomOfComplex p₀ f).1 ^ q.1 =
      (k • q.2.1) * (bihomOfComplex p₀ f).1 ^ p.1
    simp only [zsmul_eq_mul, mul_assoc, hp])
  add_assoc a b c := Quotient.inductionOn₃ a b c fun p q r ↦ Quotient.sound (by
    change ((p.2.1 * (bihomOfComplex p₀ f).1 ^ q.1 +
          q.2.1 * (bihomOfComplex p₀ f).1 ^ p.1) * (bihomOfComplex p₀ f).1 ^ r.1 +
        r.2.1 * (bihomOfComplex p₀ f).1 ^ (p.1 + q.1)) *
        (bihomOfComplex p₀ f).1 ^ (p.1 + (q.1 + r.1)) =
      (p.2.1 * (bihomOfComplex p₀ f).1 ^ (q.1 + r.1) +
        (q.2.1 * (bihomOfComplex p₀ f).1 ^ r.1 + r.2.1 * (bihomOfComplex p₀ f).1 ^ q.1) *
          (bihomOfComplex p₀ f).1 ^ p.1) *
        (bihomOfComplex p₀ f).1 ^ (p.1 + q.1 + r.1)
    simp only [pow_add]; ring)
  zero_add a := Quotient.inductionOn a fun p ↦ Quotient.sound (by
    change (0 * (bihomOfComplex p₀ f).1 ^ p.1 + p.2.1 * (bihomOfComplex p₀ f).1 ^ 0) *
        (bihomOfComplex p₀ f).1 ^ p.1 =
      p.2.1 * (bihomOfComplex p₀ f).1 ^ (0 + p.1)
    simp only [pow_add]; ring)
  add_zero a := Quotient.inductionOn a fun p ↦ Quotient.sound (by
    change (p.2.1 * (bihomOfComplex p₀ f).1 ^ 0 + 0 * (bihomOfComplex p₀ f).1 ^ p.1) *
        (bihomOfComplex p₀ f).1 ^ p.1 =
      p.2.1 * (bihomOfComplex p₀ f).1 ^ (p.1 + 0)
    simp only [pow_add]; ring)
  nsmul_zero a := Quotient.inductionOn a fun p ↦ Quotient.sound (by
    change ((0 : ℕ) • p.2.1) * (bihomOfComplex p₀ f).1 ^ 0 = 0 * (bihomOfComplex p₀ f).1 ^ p.1
    simp)
  nsmul_succ k a := Quotient.inductionOn a fun p ↦ Quotient.sound (by
    change ((k + 1) • p.2.1) * (bihomOfComplex p₀ f).1 ^ (p.1 + p.1) =
      ((k • p.2.1) * (bihomOfComplex p₀ f).1 ^ p.1 + p.2.1 * (bihomOfComplex p₀ f).1 ^ p.1) *
        (bihomOfComplex p₀ f).1 ^ p.1
    simp only [nsmul_eq_mul, Nat.cast_add, Nat.cast_one, pow_add]; ring)
  zsmul_zero' a := Quotient.inductionOn a fun p ↦ Quotient.sound (by
    change ((0 : ℤ) • p.2.1) * (bihomOfComplex p₀ f).1 ^ 0 = 0 * (bihomOfComplex p₀ f).1 ^ p.1
    simp)
  zsmul_succ' k a := Quotient.inductionOn a fun p ↦ Quotient.sound (by
    change ((k.succ : ℤ) • p.2.1) * (bihomOfComplex p₀ f).1 ^ (p.1 + p.1) =
      (((k : ℤ) • p.2.1) * (bihomOfComplex p₀ f).1 ^ p.1 +
        p.2.1 * (bihomOfComplex p₀ f).1 ^ p.1) * (bihomOfComplex p₀ f).1 ^ p.1
    simp only [zsmul_eq_mul, pow_add]; push_cast; ring)
  zsmul_neg' k a := Quotient.inductionOn a fun p ↦ Quotient.sound (by
    change ((Int.negSucc k : ℤ) • p.2.1) * (bihomOfComplex p₀ f).1 ^ p.1 =
      (-((k.succ : ℤ) • p.2.1)) * (bihomOfComplex p₀ f).1 ^ p.1
    simp only [zsmul_eq_mul, Int.cast_negSucc, Int.cast_natCast]; ring)
  neg_add_cancel a := Quotient.inductionOn a fun p ↦ Quotient.sound (by
    change ((-p.2.1) * (bihomOfComplex p₀ f).1 ^ p.1 +
        p.2.1 * (bihomOfComplex p₀ f).1 ^ p.1) * (bihomOfComplex p₀ f).1 ^ 0 =
      0 * (bihomOfComplex p₀ f).1 ^ (p.1 + p.1)
    ring)
  add_comm a b := Quotient.inductionOn₂ a b fun p q ↦ Quotient.sound (by
    change (p.2.1 * (bihomOfComplex p₀ f).1 ^ q.1 +
        q.2.1 * (bihomOfComplex p₀ f).1 ^ p.1) * (bihomOfComplex p₀ f).1 ^ (q.1 + p.1) =
      (q.2.1 * (bihomOfComplex p₀ f).1 ^ p.1 +
        p.2.1 * (bihomOfComplex p₀ f).1 ^ q.1) * (bihomOfComplex p₀ f).1 ^ (p.1 + q.1)
    rw [Nat.add_comm q.1 p.1]; ring)

instance instModuleGermBakerAkhiezerAmbient (p₀ : ℂ × ℂ) (f f₁ f₂ : Bihomogeneous ℂ 1 1)
    (hf0 : f.1 ≠ 0) : Module (AnalyticGerm2 p₀) (BakerAkhiezerAmbient p₀ f f₁ f₂ hf0) where
  smul a := Quotient.map (baSmulGermPre a) (by
    intro p q hp
    change p.2.1 * (bihomOfComplex p₀ f).1 ^ q.1 = q.2.1 * (bihomOfComplex p₀ f).1 ^ p.1 at hp
    change (a • p.2.1) * (bihomOfComplex p₀ f).1 ^ q.1 =
      (a • q.2.1) * (bihomOfComplex p₀ f).1 ^ p.1
    simp only [MvPolynomial.smul_eq_C_mul, mul_assoc, hp])
  one_smul x := Quotient.inductionOn x fun p ↦ Quotient.sound (by
    change ((1 : AnalyticGerm2 p₀) • p.2.1) * (bihomOfComplex p₀ f).1 ^ p.1 =
      p.2.1 * (bihomOfComplex p₀ f).1 ^ p.1
    simp)
  mul_smul a b x := Quotient.inductionOn x fun p ↦ Quotient.sound (by
    change ((a * b) • p.2.1) * (bihomOfComplex p₀ f).1 ^ p.1 =
      (a • (b • p.2.1)) * (bihomOfComplex p₀ f).1 ^ p.1
    rw [mul_smul])
  smul_zero a := Quotient.sound (by
    change (a • (0 : MvPolynomial (Fin 4) (AnalyticGerm2 p₀))) *
        (bihomOfComplex p₀ f).1 ^ 0 =
      0 * (bihomOfComplex p₀ f).1 ^ 0
    simp)
  smul_add a x y := Quotient.inductionOn₂ x y fun p q ↦ Quotient.sound (by
    change (a • (p.2.1 * (bihomOfComplex p₀ f).1 ^ q.1 +
        q.2.1 * (bihomOfComplex p₀ f).1 ^ p.1)) * (bihomOfComplex p₀ f).1 ^ (p.1 + q.1) =
      ((a • p.2.1) * (bihomOfComplex p₀ f).1 ^ q.1 +
        (a • q.2.1) * (bihomOfComplex p₀ f).1 ^ p.1) * (bihomOfComplex p₀ f).1 ^ (p.1 + q.1)
    simp only [MvPolynomial.smul_eq_C_mul]; ring)
  add_smul a b x := Quotient.inductionOn x fun p ↦ Quotient.sound (by
    change ((a + b) • p.2.1) * (bihomOfComplex p₀ f).1 ^ (p.1 + p.1) =
      ((a • p.2.1) * (bihomOfComplex p₀ f).1 ^ p.1 +
        (b • p.2.1) * (bihomOfComplex p₀ f).1 ^ p.1) * (bihomOfComplex p₀ f).1 ^ p.1
    simp only [MvPolynomial.smul_eq_C_mul, map_add, pow_add]; ring)
  zero_smul x := Quotient.inductionOn x fun p ↦ Quotient.sound (by
    change ((0 : AnalyticGerm2 p₀) • p.2.1) * (bihomOfComplex p₀ f).1 ^ 0 =
      0 * (bihomOfComplex p₀ f).1 ^ p.1
    simp)

@[simp]
theorem mkBA_zero {p₀ : ℂ × ℂ} {f f₁ f₂ : Bihomogeneous ℂ 1 1} (hf0 : f.1 ≠ 0) (n : ℕ) :
    mkBA (p₀ := p₀) (f := f) (f₁ := f₁) (f₂ := f₂) hf0 n 0 = 0 :=
  Quotient.sound (by
    change (0 : MvPolynomial (Fin 4) (AnalyticGerm2 p₀)) * _ = 0 * _
    simp)

@[simp]
theorem mkBA_add {p₀ : ℂ × ℂ} {f f₁ f₂ : Bihomogeneous ℂ 1 1} (hf0 : f.1 ≠ 0) (n : ℕ)
    (g h : Bihomogeneous (AnalyticGerm2 p₀) n n) :
    mkBA (f₁ := f₁) (f₂ := f₂) hf0 n g + mkBA (f₁ := f₁) (f₂ := f₂) hf0 n h =
      mkBA (f₁ := f₁) (f₂ := f₂) hf0 n (g + h) :=
  Quotient.sound (by
    change (g.1 * (bihomOfComplex p₀ f).1 ^ n + h.1 * (bihomOfComplex p₀ f).1 ^ n) *
        (bihomOfComplex p₀ f).1 ^ n =
      (g.1 + h.1) * (bihomOfComplex p₀ f).1 ^ (n + n)
    rw [pow_add]; ring)

private theorem mkBA_neg_aux {p₀ : ℂ × ℂ} {f f₁ f₂ : Bihomogeneous ℂ 1 1} (hf0 : f.1 ≠ 0)
    (n : ℕ) (g : Bihomogeneous (AnalyticGerm2 p₀) n n) :
    -mkBA (f₁ := f₁) (f₂ := f₂) hf0 n g = mkBA (f₁ := f₁) (f₂ := f₂) hf0 n (-g) :=
  rfl

@[simp]
theorem mkBA_neg {p₀ : ℂ × ℂ} {f f₁ f₂ : Bihomogeneous ℂ 1 1} (hf0 : f.1 ≠ 0) (n : ℕ)
    (g : Bihomogeneous (AnalyticGerm2 p₀) n n) :
    -mkBA (f₁ := f₁) (f₂ := f₂) hf0 n g = mkBA (f₁ := f₁) (f₂ := f₂) hf0 n (-g) :=
  mkBA_neg_aux hf0 n g

private theorem mkBA_smul_germ_aux {p₀ : ℂ × ℂ} {f f₁ f₂ : Bihomogeneous ℂ 1 1} (hf0 : f.1 ≠ 0)
    (a : AnalyticGerm2 p₀) (n : ℕ) (g : Bihomogeneous (AnalyticGerm2 p₀) n n) :
    a • mkBA (f₁ := f₁) (f₂ := f₂) hf0 n g = mkBA (f₁ := f₁) (f₂ := f₂) hf0 n (a • g) :=
  rfl

@[simp]
theorem mkBA_smul_germ {p₀ : ℂ × ℂ} {f f₁ f₂ : Bihomogeneous ℂ 1 1} (hf0 : f.1 ≠ 0)
    (a : AnalyticGerm2 p₀) (n : ℕ) (g : Bihomogeneous (AnalyticGerm2 p₀) n n) :
    a • mkBA (f₁ := f₁) (f₂ := f₂) hf0 n g = mkBA (f₁ := f₁) (f₂ := f₂) hf0 n (a • g) :=
  mkBA_smul_germ_aux hf0 a n g

theorem mkBA_mul_pow {p₀ : ℂ × ℂ} {f f₁ f₂ : Bihomogeneous ℂ 1 1} (hf0 : f.1 ≠ 0)
    (m k : ℕ) (g : Bihomogeneous (AnalyticGerm2 p₀) m m) :
    mkBA (f₁ := f₁) (f₂ := f₂) hf0 m g =
      mkBA (f₁ := f₁) (f₂ := f₂) hf0 (m + k) (g.mul ((bihomOfComplex p₀ f).pow k)) := by
  rw [mkBA_eq_mkBA_iff, Bihomogeneous.mul_coe, Bihomogeneous.pow_coe, pow_add]
  ring

/-- Evaluation of `ψ ∈ BakerAkhiezerAmbient p₀ f f₁ f₂ hf0` at a point `P = (z₁, w₁, z₂, w₂)`
with `f(P) ≠ 0`, returning an honest analytic germ in `AnalyticGerm2 p₀`. -/
def evalBA (p₀ : ℂ × ℂ) {f f₁ f₂ : Bihomogeneous ℂ 1 1} (hf0 : f.1 ≠ 0) (P : Fin 4 → ℂ)
    (hfP : MvPolynomial.eval P f.1 ≠ 0) :
    BakerAkhiezerAmbient p₀ f f₁ f₂ hf0 →ₗ[AnalyticGerm2 p₀] AnalyticGerm2 p₀ where
  toFun := Quotient.lift
    (fun p ↦ algebraMap ℂ (AnalyticGerm2 p₀) ((MvPolynomial.eval P f.1)⁻¹ ^ p.1) *
      MvPolynomial.eval (fun i ↦ algebraMap ℂ (AnalyticGerm2 p₀) (P i)) p.2.1 *
      expGerm p₀ (MvPolynomial.eval P f₁.1 / MvPolynomial.eval P f.1)
        (MvPolynomial.eval P f₂.1 / MvPolynomial.eval P f.1))
    (by
      intro p q hpq
      change p.2.1 * (bihomOfComplex p₀ f).1 ^ q.1 = q.2.1 * (bihomOfComplex p₀ f).1 ^ p.1 at hpq
      have hpq' := congrArg
        (MvPolynomial.eval (fun i ↦ algebraMap ℂ (AnalyticGerm2 p₀) (P i))) hpq
      simp only [map_mul, map_pow, eval_bihomOfComplex] at hpq'
      have hp_inv : algebraMap ℂ (AnalyticGerm2 p₀) ((MvPolynomial.eval P f.1)⁻¹ ^ p.1) *
          algebraMap ℂ (AnalyticGerm2 p₀) (MvPolynomial.eval P f.1) ^ p.1 = 1 := by
        rw [← map_pow, ← map_mul, ← mul_pow, inv_mul_cancel₀ hfP, one_pow, map_one]
      have hq_inv : algebraMap ℂ (AnalyticGerm2 p₀) ((MvPolynomial.eval P f.1)⁻¹ ^ q.1) *
          algebraMap ℂ (AnalyticGerm2 p₀) (MvPolynomial.eval P f.1) ^ q.1 = 1 := by
        rw [← map_pow, ← map_mul, ← mul_pow, inv_mul_cancel₀ hfP, one_pow, map_one]
      set Gp := MvPolynomial.eval (fun i ↦ algebraMap ℂ (AnalyticGerm2 p₀) (P i)) p.2.1
      set Gq := MvPolynomial.eval (fun i ↦ algebraMap ℂ (AnalyticGerm2 p₀) (P i)) q.2.1
      have hmul : algebraMap ℂ (AnalyticGerm2 p₀) ((MvPolynomial.eval P f.1)⁻¹ ^ p.1) * Gp =
          algebraMap ℂ (AnalyticGerm2 p₀) ((MvPolynomial.eval P f.1)⁻¹ ^ q.1) * Gq := by
        calc algebraMap ℂ (AnalyticGerm2 p₀) ((MvPolynomial.eval P f.1)⁻¹ ^ p.1) * Gp
            = algebraMap ℂ (AnalyticGerm2 p₀) ((MvPolynomial.eval P f.1)⁻¹ ^ p.1) *
                (Gp * algebraMap ℂ (AnalyticGerm2 p₀) (MvPolynomial.eval P f.1) ^ q.1) *
                algebraMap ℂ (AnalyticGerm2 p₀) ((MvPolynomial.eval P f.1)⁻¹ ^ q.1) := by
                linear_combination
                  (algebraMap ℂ (AnalyticGerm2 p₀) ((MvPolynomial.eval P f.1)⁻¹ ^ p.1) * Gp) *
                    hq_inv.symm
          _ = algebraMap ℂ (AnalyticGerm2 p₀) ((MvPolynomial.eval P f.1)⁻¹ ^ p.1) *
                (Gq * algebraMap ℂ (AnalyticGerm2 p₀) (MvPolynomial.eval P f.1) ^ p.1) *
                algebraMap ℂ (AnalyticGerm2 p₀) ((MvPolynomial.eval P f.1)⁻¹ ^ q.1) := by
                rw [hpq']
          _ = algebraMap ℂ (AnalyticGerm2 p₀) ((MvPolynomial.eval P f.1)⁻¹ ^ q.1) * Gq := by
                linear_combination
                  (algebraMap ℂ (AnalyticGerm2 p₀) ((MvPolynomial.eval P f.1)⁻¹ ^ q.1) * Gq) *
                    hp_inv
      rw [hmul])
  map_add' x y := Quotient.inductionOn₂ x y fun p q ↦ by
    change algebraMap ℂ (AnalyticGerm2 p₀) ((MvPolynomial.eval P f.1)⁻¹ ^ (p.1 + q.1)) *
        MvPolynomial.eval (fun i ↦ algebraMap ℂ (AnalyticGerm2 p₀) (P i))
          (p.2.1 * (bihomOfComplex p₀ f).1 ^ q.1 + q.2.1 * (bihomOfComplex p₀ f).1 ^ p.1) *
        expGerm p₀ (MvPolynomial.eval P f₁.1 / MvPolynomial.eval P f.1)
          (MvPolynomial.eval P f₂.1 / MvPolynomial.eval P f.1) =
      algebraMap ℂ (AnalyticGerm2 p₀) ((MvPolynomial.eval P f.1)⁻¹ ^ p.1) *
        MvPolynomial.eval (fun i ↦ algebraMap ℂ (AnalyticGerm2 p₀) (P i)) p.2.1 *
        expGerm p₀ (MvPolynomial.eval P f₁.1 / MvPolynomial.eval P f.1)
          (MvPolynomial.eval P f₂.1 / MvPolynomial.eval P f.1) +
      algebraMap ℂ (AnalyticGerm2 p₀) ((MvPolynomial.eval P f.1)⁻¹ ^ q.1) *
        MvPolynomial.eval (fun i ↦ algebraMap ℂ (AnalyticGerm2 p₀) (P i)) q.2.1 *
        expGerm p₀ (MvPolynomial.eval P f₁.1 / MvPolynomial.eval P f.1)
          (MvPolynomial.eval P f₂.1 / MvPolynomial.eval P f.1)
    simp only [map_add, map_mul, map_pow, eval_bihomOfComplex, pow_add]
    have hq_inv : algebraMap ℂ (AnalyticGerm2 p₀) (MvPolynomial.eval P f.1)⁻¹ ^ q.1 *
        algebraMap ℂ (AnalyticGerm2 p₀) (MvPolynomial.eval P f.1) ^ q.1 = 1 := by
      rw [← map_pow, ← map_pow, ← map_mul, ← mul_pow, inv_mul_cancel₀ hfP, one_pow, map_one]
    have hp_inv : algebraMap ℂ (AnalyticGerm2 p₀) (MvPolynomial.eval P f.1)⁻¹ ^ p.1 *
        algebraMap ℂ (AnalyticGerm2 p₀) (MvPolynomial.eval P f.1) ^ p.1 = 1 := by
      rw [← map_pow, ← map_pow, ← map_mul, ← mul_pow, inv_mul_cancel₀ hfP, one_pow, map_one]
    set E := expGerm p₀ (MvPolynomial.eval P f₁.1 / MvPolynomial.eval P f.1)
      (MvPolynomial.eval P f₂.1 / MvPolynomial.eval P f.1)
    set fPg := MvPolynomial.eval (fun i ↦ algebraMap ℂ (AnalyticGerm2 p₀) (P i)) p.2.1
    set fQh := MvPolynomial.eval (fun i ↦ algebraMap ℂ (AnalyticGerm2 p₀) (P i)) q.2.1
    linear_combination
      (algebraMap ℂ (AnalyticGerm2 p₀) (MvPolynomial.eval P f.1)⁻¹ ^ p.1 * fPg * E) * hq_inv +
      (algebraMap ℂ (AnalyticGerm2 p₀) (MvPolynomial.eval P f.1)⁻¹ ^ q.1 * fQh * E) * hp_inv
  map_smul' a x := Quotient.inductionOn x fun p ↦ by
    change algebraMap ℂ (AnalyticGerm2 p₀) ((MvPolynomial.eval P f.1)⁻¹ ^ p.1) *
        MvPolynomial.eval (fun i ↦ algebraMap ℂ (AnalyticGerm2 p₀) (P i)) (a • p.2.1) *
        expGerm p₀ (MvPolynomial.eval P f₁.1 / MvPolynomial.eval P f.1)
          (MvPolynomial.eval P f₂.1 / MvPolynomial.eval P f.1) =
      a * (algebraMap ℂ (AnalyticGerm2 p₀) ((MvPolynomial.eval P f.1)⁻¹ ^ p.1) *
        MvPolynomial.eval (fun i ↦ algebraMap ℂ (AnalyticGerm2 p₀) (P i)) p.2.1 *
        expGerm p₀ (MvPolynomial.eval P f₁.1 / MvPolynomial.eval P f.1)
          (MvPolynomial.eval P f₂.1 / MvPolynomial.eval P f.1))
    simp only [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C]
    ring

@[simp]
theorem evalBA_mk (p₀ : ℂ × ℂ) {f f₁ f₂ : Bihomogeneous ℂ 1 1} (hf0 : f.1 ≠ 0) (P : Fin 4 → ℂ)
    (hfP : MvPolynomial.eval P f.1 ≠ 0) (n : ℕ) (g : Bihomogeneous (AnalyticGerm2 p₀) n n) :
    evalBA (f₁ := f₁) (f₂ := f₂) p₀ hf0 P hfP (mkBA (f₁ := f₁) (f₂ := f₂) hf0 n g) =
      algebraMap ℂ (AnalyticGerm2 p₀) ((MvPolynomial.eval P f.1)⁻¹ ^ n) *
        MvPolynomial.eval (fun i ↦ algebraMap ℂ (AnalyticGerm2 p₀) (P i)) g.1 *
        expGerm p₀ (MvPolynomial.eval P f₁.1 / MvPolynomial.eval P f.1)
          (MvPolynomial.eval P f₂.1 / MvPolynomial.eval P f.1) :=
  (rfl)

/-- Faithfulness of `evalBA`: an element of `BakerAkhiezerAmbient` vanishing at all points outside
`{f = 0}` is zero. -/
theorem eq_zero_of_forall_evalBA_eq_zero (p₀ : ℂ × ℂ) {f f₁ f₂ : Bihomogeneous ℂ 1 1}
    (hf0 : f.1 ≠ 0) (ψ : BakerAkhiezerAmbient p₀ f f₁ f₂ hf0)
    (hψ : ∀ (P : Fin 4 → ℂ) (hfP : MvPolynomial.eval P f.1 ≠ 0), evalBA p₀ hf0 P hfP ψ = 0) :
    ψ = 0 := by
  obtain ⟨n, g, rfl⟩ := exists_rep_ba ψ
  rw [← mkBA_zero (p₀ := p₀) (f := f) (f₁ := f₁) (f₂ := f₂) hf0 0, mkBA_eq_mkBA_iff]
  simp only [pow_zero, ZeroMemClass.coe_zero, zero_mul, mul_one]
  have hprod : (bihomOfComplex p₀ f).1 * g.1 = 0 := by
    refine eq_zero_of_eval_algebraMap_eq_zero (algebraMap_analyticGerm2_injective p₀) _ fun P ↦ ?_
    rw [map_mul, eval_bihomOfComplex]
    by_cases hfP : MvPolynomial.eval P f.1 = 0
    · simp [hfP]
    · have hev := hψ P hfP
      rw [evalBA_mk] at hev
      have hunit1 : IsUnit (algebraMap ℂ (AnalyticGerm2 p₀) ((MvPolynomial.eval P f.1)⁻¹ ^ n)) :=
        (isUnit_germ_iff p₀ _).mpr (by simpa using pow_ne_zero n (inv_ne_zero hfP))
      have hunit2 : IsUnit (expGerm p₀ (MvPolynomial.eval P f₁.1 / MvPolynomial.eval P f.1)
          (MvPolynomial.eval P f₂.1 / MvPolynomial.eval P f.1)) :=
        isUnit_expGerm p₀ _ _
      have hg0 : MvPolynomial.eval (fun i ↦ algebraMap ℂ (AnalyticGerm2 p₀) (P i)) g.1 = 0 :=
        hunit2.mul_left_eq_zero.mp (hunit1.mul_right_eq_zero.mp (by
          simpa only [mul_assoc] using hev))
      simp [hg0]
  exact (mul_eq_zero.mp hprod).resolve_left (bihomOfComplex_ne_zero p₀ hf0)

/-! ### `DiffOp2` Action on `BakerAkhiezerAmbient` -/

/-- Bihomogeneity of the numerator produced by `∂_x`. -/
lemma dx_pre_bihom (p₀ : ℂ × ℂ) {f f₁ : Bihomogeneous ℂ 1 1} {n : ℕ}
    (g : Bihomogeneous (AnalyticGerm2 p₀) n n) :
    coeffMapMvPoly p₀ (partialX p₀).toLinearMap g.1 * (bihomOfComplex p₀ f).1 +
        g.1 * (bihomOfComplex p₀ f₁).1 ∈
      BihomogeneousSubmodule (AnalyticGerm2 p₀) (n + 1) (n + 1) :=
  mem_bihomogeneousSubmodule_iff.mpr
    (((isBihomogeneous_coeffMapMvPoly p₀ _ (mem_bihomogeneousSubmodule_iff.mp g.2)).mul
      (mem_bihomogeneousSubmodule_iff.mp (bihomOfComplex p₀ f).2)).add
      ((mem_bihomogeneousSubmodule_iff.mp g.2).mul
        (mem_bihomogeneousSubmodule_iff.mp (bihomOfComplex p₀ f₁).2)))

/-- Bihomogeneity of the numerator produced by `∂_y`. -/
lemma dy_pre_bihom (p₀ : ℂ × ℂ) {f f₂ : Bihomogeneous ℂ 1 1} {n : ℕ}
    (g : Bihomogeneous (AnalyticGerm2 p₀) n n) :
    coeffMapMvPoly p₀ (partialY p₀).toLinearMap g.1 * (bihomOfComplex p₀ f).1 +
        g.1 * (bihomOfComplex p₀ f₂).1 ∈
      BihomogeneousSubmodule (AnalyticGerm2 p₀) (n + 1) (n + 1) :=
  mem_bihomogeneousSubmodule_iff.mpr
    (((isBihomogeneous_coeffMapMvPoly p₀ _ (mem_bihomogeneousSubmodule_iff.mp g.2)).mul
      (mem_bihomogeneousSubmodule_iff.mp (bihomOfComplex p₀ f).2)).add
      ((mem_bihomogeneousSubmodule_iff.mp g.2).mul
        (mem_bihomogeneousSubmodule_iff.mp (bihomOfComplex p₀ f₂).2)))

instance instModuleComplexBakerAkhiezerAmbient (p₀ : ℂ × ℂ) (f f₁ f₂ : Bihomogeneous ℂ 1 1)
    (hf0 : f.1 ≠ 0) : Module ℂ (BakerAkhiezerAmbient p₀ f f₁ f₂ hf0) :=
  Module.compHom _ (algebraMap ℂ (AnalyticGerm2 p₀))

instance instIsScalarTowerComplexGermBA (p₀ : ℂ × ℂ) (f f₁ f₂ : Bihomogeneous ℂ 1 1)
    (hf0 : f.1 ≠ 0) :
    IsScalarTower ℂ (AnalyticGerm2 p₀) (BakerAkhiezerAmbient p₀ f f₁ f₂ hf0) :=
  IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl

private lemma coeffMapMvPoly_bihomOfComplex_pow (p₀ : ℂ × ℂ)
    (δ : Derivation ℂ (AnalyticGerm2 p₀) (AnalyticGerm2 p₀))
    (Q : Bihomogeneous ℂ 1 1) (k : ℕ) :
    coeffMapMvPoly p₀ δ.toLinearMap ((bihomOfComplex p₀ Q).1 ^ k) = 0 := by
  rw [bihomOfComplex_coe, ← map_pow, coeffMapMvPoly_map_deriv]

/-- Action of `∂_x` on `BakerAkhiezerAmbient p₀ f f₁ f₂ hf0`: sends `(g / f^n) exp(x F₁ + y F₂)`
to `((∂_x g * f + g * f₁) / f^(n + 1)) exp(x F₁ + y F₂)`. -/
def dxAction (p₀ : ℂ × ℂ) {f f₁ f₂ : Bihomogeneous ℂ 1 1} (hf0 : f.1 ≠ 0) :
    BakerAkhiezerAmbient p₀ f f₁ f₂ hf0 →ₗ[ℂ] BakerAkhiezerAmbient p₀ f f₁ f₂ hf0 where
  toFun := Quotient.lift
    (fun p ↦ mkBA hf0 (p.1 + 1)
      ⟨coeffMapMvPoly p₀ (partialX p₀).toLinearMap p.2.1 * (bihomOfComplex p₀ f).1 +
        p.2.1 * (bihomOfComplex p₀ f₁).1, dx_pre_bihom p₀ p.2⟩)
    (by
      intro p q hpq
      change p.2.1 * (bihomOfComplex p₀ f).1 ^ q.1 = q.2.1 * (bihomOfComplex p₀ f).1 ^ p.1 at hpq
      rw [mkBA_eq_mkBA_iff]
      have hd := congrArg (coeffMapMvPoly p₀ (partialX p₀).toLinearMap) hpq
      simp only [coeffMapMvPoly_mul_deriv, coeffMapMvPoly_bihomOfComplex_pow,
        mul_zero, zero_add] at hd
      change (coeffMapMvPoly p₀ (partialX p₀).toLinearMap p.2.1 * (bihomOfComplex p₀ f).1 +
          p.2.1 * (bihomOfComplex p₀ f₁).1) * (bihomOfComplex p₀ f).1 ^ (q.1 + 1) =
        (coeffMapMvPoly p₀ (partialX p₀).toLinearMap q.2.1 * (bihomOfComplex p₀ f).1 +
          q.2.1 * (bihomOfComplex p₀ f₁).1) * (bihomOfComplex p₀ f).1 ^ (p.1 + 1)
      calc (coeffMapMvPoly p₀ (partialX p₀).toLinearMap p.2.1 * (bihomOfComplex p₀ f).1 +
            p.2.1 * (bihomOfComplex p₀ f₁).1) * (bihomOfComplex p₀ f).1 ^ (q.1 + 1)
          = (coeffMapMvPoly p₀ (partialX p₀).toLinearMap p.2.1 * (bihomOfComplex p₀ f).1 ^ q.1) *
              (bihomOfComplex p₀ f).1 ^ 2 +
            (p.2.1 * (bihomOfComplex p₀ f).1 ^ q.1) *
              ((bihomOfComplex p₀ f₁).1 * (bihomOfComplex p₀ f).1) := by
            rw [pow_succ]; ring
        _ = (coeffMapMvPoly p₀ (partialX p₀).toLinearMap q.2.1 * (bihomOfComplex p₀ f).1 ^ p.1) *
              (bihomOfComplex p₀ f).1 ^ 2 +
            (q.2.1 * (bihomOfComplex p₀ f).1 ^ p.1) *
              ((bihomOfComplex p₀ f₁).1 * (bihomOfComplex p₀ f).1) := by
            rw [hd, hpq]
        _ = (coeffMapMvPoly p₀ (partialX p₀).toLinearMap q.2.1 * (bihomOfComplex p₀ f).1 +
            q.2.1 * (bihomOfComplex p₀ f₁).1) * (bihomOfComplex p₀ f).1 ^ (p.1 + 1) := by
            rw [pow_succ]; ring)
  map_add' x y := Quotient.inductionOn₂ x y fun p q ↦ by
    refine mkBA_eq_mkBA_iff.mpr ?_
    change ((coeffMapMvPoly p₀ (partialX p₀).toLinearMap
          (p.2.1 * (bihomOfComplex p₀ f).1 ^ q.1 + q.2.1 * (bihomOfComplex p₀ f).1 ^ p.1) *
          (bihomOfComplex p₀ f).1 +
        (p.2.1 * (bihomOfComplex p₀ f).1 ^ q.1 + q.2.1 * (bihomOfComplex p₀ f).1 ^ p.1) *
          (bihomOfComplex p₀ f₁).1)) *
        (bihomOfComplex p₀ f).1 ^ ((p.1 + 1) + (q.1 + 1)) =
      ((coeffMapMvPoly p₀ (partialX p₀).toLinearMap p.2.1 * (bihomOfComplex p₀ f).1 +
          p.2.1 * (bihomOfComplex p₀ f₁).1) * (bihomOfComplex p₀ f).1 ^ (q.1 + 1) +
        (coeffMapMvPoly p₀ (partialX p₀).toLinearMap q.2.1 * (bihomOfComplex p₀ f).1 +
          q.2.1 * (bihomOfComplex p₀ f₁).1) * (bihomOfComplex p₀ f).1 ^ (p.1 + 1)) *
        (bihomOfComplex p₀ f).1 ^ (p.1 + q.1 + 1)
    simp only [coeffMapMvPoly_add, coeffMapMvPoly_mul_deriv, coeffMapMvPoly_bihomOfComplex_pow,
      mul_zero, zero_add, pow_add, pow_one]
    ring
  map_smul' c x := Quotient.inductionOn x fun p ↦ by
    refine mkBA_eq_mkBA_iff.mpr ?_
    change (coeffMapMvPoly p₀ (partialX p₀).toLinearMap
          (algebraMap ℂ (AnalyticGerm2 p₀) c • p.2.1) * (bihomOfComplex p₀ f).1 +
        (algebraMap ℂ (AnalyticGerm2 p₀) c • p.2.1) * (bihomOfComplex p₀ f₁).1) *
        (bihomOfComplex p₀ f).1 ^ (p.1 + 1) =
      (algebraMap ℂ (AnalyticGerm2 p₀) c •
        (coeffMapMvPoly p₀ (partialX p₀).toLinearMap p.2.1 * (bihomOfComplex p₀ f).1 +
          p.2.1 * (bihomOfComplex p₀ f₁).1)) * (bihomOfComplex p₀ f).1 ^ (p.1 + 1)
    rw [coeffMapMvPoly_smul_germ, Derivation.map_algebraMap, zero_smul, zero_add]
    simp only [MvPolynomial.smul_eq_C_mul]
    ring

/-- Action of `∂_y` on `BakerAkhiezerAmbient p₀ f f₁ f₂ hf0`: sends `(g / f^n) exp(x F₁ + y F₂)`
to `((∂_y g * f + g * f₂) / f^(n + 1)) exp(x F₁ + y F₂)`. -/
def dyAction (p₀ : ℂ × ℂ) {f f₁ f₂ : Bihomogeneous ℂ 1 1} (hf0 : f.1 ≠ 0) :
    BakerAkhiezerAmbient p₀ f f₁ f₂ hf0 →ₗ[ℂ] BakerAkhiezerAmbient p₀ f f₁ f₂ hf0 where
  toFun := Quotient.lift
    (fun p ↦ mkBA hf0 (p.1 + 1)
      ⟨coeffMapMvPoly p₀ (partialY p₀).toLinearMap p.2.1 * (bihomOfComplex p₀ f).1 +
        p.2.1 * (bihomOfComplex p₀ f₂).1, dy_pre_bihom p₀ p.2⟩)
    (by
      intro p q hpq
      change p.2.1 * (bihomOfComplex p₀ f).1 ^ q.1 = q.2.1 * (bihomOfComplex p₀ f).1 ^ p.1 at hpq
      rw [mkBA_eq_mkBA_iff]
      have hd := congrArg (coeffMapMvPoly p₀ (partialY p₀).toLinearMap) hpq
      simp only [coeffMapMvPoly_mul_deriv, coeffMapMvPoly_bihomOfComplex_pow,
        mul_zero, zero_add] at hd
      change (coeffMapMvPoly p₀ (partialY p₀).toLinearMap p.2.1 * (bihomOfComplex p₀ f).1 +
          p.2.1 * (bihomOfComplex p₀ f₂).1) * (bihomOfComplex p₀ f).1 ^ (q.1 + 1) =
        (coeffMapMvPoly p₀ (partialY p₀).toLinearMap q.2.1 * (bihomOfComplex p₀ f).1 +
          q.2.1 * (bihomOfComplex p₀ f₂).1) * (bihomOfComplex p₀ f).1 ^ (p.1 + 1)
      calc (coeffMapMvPoly p₀ (partialY p₀).toLinearMap p.2.1 * (bihomOfComplex p₀ f).1 +
            p.2.1 * (bihomOfComplex p₀ f₂).1) * (bihomOfComplex p₀ f).1 ^ (q.1 + 1)
          = (coeffMapMvPoly p₀ (partialY p₀).toLinearMap p.2.1 * (bihomOfComplex p₀ f).1 ^ q.1) *
              (bihomOfComplex p₀ f).1 ^ 2 +
            (p.2.1 * (bihomOfComplex p₀ f).1 ^ q.1) *
              ((bihomOfComplex p₀ f₂).1 * (bihomOfComplex p₀ f).1) := by
            rw [pow_succ]; ring
        _ = (coeffMapMvPoly p₀ (partialY p₀).toLinearMap q.2.1 * (bihomOfComplex p₀ f).1 ^ p.1) *
              (bihomOfComplex p₀ f).1 ^ 2 +
            (q.2.1 * (bihomOfComplex p₀ f).1 ^ p.1) *
              ((bihomOfComplex p₀ f₂).1 * (bihomOfComplex p₀ f).1) := by
            rw [hd, hpq]
        _ = (coeffMapMvPoly p₀ (partialY p₀).toLinearMap q.2.1 * (bihomOfComplex p₀ f).1 +
            q.2.1 * (bihomOfComplex p₀ f₂).1) * (bihomOfComplex p₀ f).1 ^ (p.1 + 1) := by
            rw [pow_succ]; ring)
  map_add' x y := Quotient.inductionOn₂ x y fun p q ↦ by
    refine mkBA_eq_mkBA_iff.mpr ?_
    change ((coeffMapMvPoly p₀ (partialY p₀).toLinearMap
          (p.2.1 * (bihomOfComplex p₀ f).1 ^ q.1 + q.2.1 * (bihomOfComplex p₀ f).1 ^ p.1) *
          (bihomOfComplex p₀ f).1 +
        (p.2.1 * (bihomOfComplex p₀ f).1 ^ q.1 + q.2.1 * (bihomOfComplex p₀ f).1 ^ p.1) *
          (bihomOfComplex p₀ f₂).1)) *
        (bihomOfComplex p₀ f).1 ^ ((p.1 + 1) + (q.1 + 1)) =
      ((coeffMapMvPoly p₀ (partialY p₀).toLinearMap p.2.1 * (bihomOfComplex p₀ f).1 +
          p.2.1 * (bihomOfComplex p₀ f₂).1) * (bihomOfComplex p₀ f).1 ^ (q.1 + 1) +
        (coeffMapMvPoly p₀ (partialY p₀).toLinearMap q.2.1 * (bihomOfComplex p₀ f).1 +
          q.2.1 * (bihomOfComplex p₀ f₂).1) * (bihomOfComplex p₀ f).1 ^ (p.1 + 1)) *
        (bihomOfComplex p₀ f).1 ^ (p.1 + q.1 + 1)
    simp only [coeffMapMvPoly_add, coeffMapMvPoly_mul_deriv, coeffMapMvPoly_bihomOfComplex_pow,
      mul_zero, zero_add, pow_add, pow_one]
    ring
  map_smul' c x := Quotient.inductionOn x fun p ↦ by
    refine mkBA_eq_mkBA_iff.mpr ?_
    change (coeffMapMvPoly p₀ (partialY p₀).toLinearMap
          (algebraMap ℂ (AnalyticGerm2 p₀) c • p.2.1) * (bihomOfComplex p₀ f).1 +
        (algebraMap ℂ (AnalyticGerm2 p₀) c • p.2.1) * (bihomOfComplex p₀ f₂).1) *
        (bihomOfComplex p₀ f).1 ^ (p.1 + 1) =
      (algebraMap ℂ (AnalyticGerm2 p₀) c •
        (coeffMapMvPoly p₀ (partialY p₀).toLinearMap p.2.1 * (bihomOfComplex p₀ f).1 +
          p.2.1 * (bihomOfComplex p₀ f₂).1)) * (bihomOfComplex p₀ f).1 ^ (p.1 + 1)
    rw [coeffMapMvPoly_smul_germ, Derivation.map_algebraMap, zero_smul, zero_add]
    simp only [MvPolynomial.smul_eq_C_mul]
    ring

private theorem dxAction_mk_aux (p₀ : ℂ × ℂ) {f f₁ f₂ : Bihomogeneous ℂ 1 1} (hf0 : f.1 ≠ 0)
    (n : ℕ) (g : Bihomogeneous (AnalyticGerm2 p₀) n n) :
    dxAction (f₁ := f₁) (f₂ := f₂) p₀ hf0 (mkBA (f₁ := f₁) (f₂ := f₂) hf0 n g) =
      mkBA (f₁ := f₁) (f₂ := f₂) hf0 (n + 1)
        ⟨coeffMapMvPoly p₀ (partialX p₀).toLinearMap g.1 * (bihomOfComplex p₀ f).1 +
          g.1 * (bihomOfComplex p₀ f₁).1, dx_pre_bihom p₀ g⟩ :=
  rfl

@[simp]
theorem dxAction_mk (p₀ : ℂ × ℂ) {f f₁ f₂ : Bihomogeneous ℂ 1 1} (hf0 : f.1 ≠ 0) (n : ℕ)
    (g : Bihomogeneous (AnalyticGerm2 p₀) n n) :
    dxAction (f₁ := f₁) (f₂ := f₂) p₀ hf0 (mkBA (f₁ := f₁) (f₂ := f₂) hf0 n g) =
      mkBA (f₁ := f₁) (f₂ := f₂) hf0 (n + 1)
        ⟨coeffMapMvPoly p₀ (partialX p₀).toLinearMap g.1 * (bihomOfComplex p₀ f).1 +
          g.1 * (bihomOfComplex p₀ f₁).1, dx_pre_bihom p₀ g⟩ :=
  dxAction_mk_aux p₀ hf0 n g

private theorem dyAction_mk_aux (p₀ : ℂ × ℂ) {f f₁ f₂ : Bihomogeneous ℂ 1 1} (hf0 : f.1 ≠ 0)
    (n : ℕ) (g : Bihomogeneous (AnalyticGerm2 p₀) n n) :
    dyAction (f₁ := f₁) (f₂ := f₂) p₀ hf0 (mkBA (f₁ := f₁) (f₂ := f₂) hf0 n g) =
      mkBA (f₁ := f₁) (f₂ := f₂) hf0 (n + 1)
        ⟨coeffMapMvPoly p₀ (partialY p₀).toLinearMap g.1 * (bihomOfComplex p₀ f).1 +
          g.1 * (bihomOfComplex p₀ f₂).1, dy_pre_bihom p₀ g⟩ :=
  rfl

@[simp]
theorem dyAction_mk (p₀ : ℂ × ℂ) {f f₁ f₂ : Bihomogeneous ℂ 1 1} (hf0 : f.1 ≠ 0) (n : ℕ)
    (g : Bihomogeneous (AnalyticGerm2 p₀) n n) :
    dyAction (f₁ := f₁) (f₂ := f₂) p₀ hf0 (mkBA (f₁ := f₁) (f₂ := f₂) hf0 n g) =
      mkBA (f₁ := f₁) (f₂ := f₂) hf0 (n + 1)
        ⟨coeffMapMvPoly p₀ (partialY p₀).toLinearMap g.1 * (bihomOfComplex p₀ f).1 +
          g.1 * (bihomOfComplex p₀ f₂).1, dy_pre_bihom p₀ g⟩ :=
  dyAction_mk_aux p₀ hf0 n g

@[simp]
theorem evalBA_dxAction (p₀ : ℂ × ℂ) {f f₁ f₂ : Bihomogeneous ℂ 1 1} (hf0 : f.1 ≠ 0)
    (P : Fin 4 → ℂ) (hfP : MvPolynomial.eval P f.1 ≠ 0)
    (ψ : BakerAkhiezerAmbient p₀ f f₁ f₂ hf0) :
    evalBA p₀ hf0 P hfP (dxAction p₀ hf0 ψ) = partialX p₀ (evalBA p₀ hf0 P hfP ψ) := by
  obtain ⟨n, g, rfl⟩ := exists_rep_ba ψ
  rw [dxAction_mk, evalBA_mk, evalBA_mk]
  dsimp only
  set E := expGerm p₀ (MvPolynomial.eval P f₁.1 / MvPolynomial.eval P f.1)
    (MvPolynomial.eval P f₂.1 / MvPolynomial.eval P f.1)
  set c := MvPolynomial.eval P f.1
  set c₁ := MvPolynomial.eval P f₁.1
  rw [partialX_mul, partialX_mul, Derivation.map_algebraMap, mul_zero, add_zero,
    partialX_expGerm, Algebra.smul_def, map_add, map_mul, map_mul, eval_bihomOfComplex,
    eval_bihomOfComplex, eval_coeffMapMvPoly]
  have h1 : algebraMap ℂ (AnalyticGerm2 p₀) (c⁻¹ ^ (n + 1)) *
      algebraMap ℂ (AnalyticGerm2 p₀) c =
      algebraMap ℂ (AnalyticGerm2 p₀) (c⁻¹ ^ n) := by
    rw [← map_mul, pow_succ, mul_assoc, inv_mul_cancel₀ hfP, mul_one]
  have h2 : algebraMap ℂ (AnalyticGerm2 p₀) (c⁻¹ ^ (n + 1)) *
      algebraMap ℂ (AnalyticGerm2 p₀) c₁ =
      algebraMap ℂ (AnalyticGerm2 p₀) (c⁻¹ ^ n) *
        algebraMap ℂ (AnalyticGerm2 p₀) (c₁ / c) := by
    rw [← map_mul, ← map_mul, pow_succ, div_eq_mul_inv]
    ring_nf
  set G := MvPolynomial.eval (fun i ↦ algebraMap ℂ (AnalyticGerm2 p₀) (P i)) g.1
  change algebraMap ℂ (AnalyticGerm2 p₀) (c⁻¹ ^ (n + 1)) *
      ((partialX p₀) G * algebraMap ℂ (AnalyticGerm2 p₀) c +
        G * algebraMap ℂ (AnalyticGerm2 p₀) c₁) * E =
    algebraMap ℂ (AnalyticGerm2 p₀) (c⁻¹ ^ n) * G *
      (algebraMap ℂ (AnalyticGerm2 p₀) (c₁ / c) * E) +
      E * (algebraMap ℂ (AnalyticGerm2 p₀) (c⁻¹ ^ n) * (partialX p₀) G)
  linear_combination ((partialX p₀) G * E) * h1 + (G * E) * h2

@[simp]
theorem evalBA_dyAction (p₀ : ℂ × ℂ) {f f₁ f₂ : Bihomogeneous ℂ 1 1} (hf0 : f.1 ≠ 0)
    (P : Fin 4 → ℂ) (hfP : MvPolynomial.eval P f.1 ≠ 0)
    (ψ : BakerAkhiezerAmbient p₀ f f₁ f₂ hf0) :
    evalBA p₀ hf0 P hfP (dyAction p₀ hf0 ψ) = partialY p₀ (evalBA p₀ hf0 P hfP ψ) := by
  obtain ⟨n, g, rfl⟩ := exists_rep_ba ψ
  rw [dyAction_mk, evalBA_mk, evalBA_mk]
  dsimp only
  set E := expGerm p₀ (MvPolynomial.eval P f₁.1 / MvPolynomial.eval P f.1)
    (MvPolynomial.eval P f₂.1 / MvPolynomial.eval P f.1)
  set c := MvPolynomial.eval P f.1
  set c₂ := MvPolynomial.eval P f₂.1
  rw [partialY_mul, partialY_mul, Derivation.map_algebraMap, mul_zero, add_zero,
    partialY_expGerm, Algebra.smul_def, map_add, map_mul, map_mul, eval_bihomOfComplex,
    eval_bihomOfComplex, eval_coeffMapMvPoly]
  have h1 : algebraMap ℂ (AnalyticGerm2 p₀) (c⁻¹ ^ (n + 1)) *
      algebraMap ℂ (AnalyticGerm2 p₀) c =
      algebraMap ℂ (AnalyticGerm2 p₀) (c⁻¹ ^ n) := by
    rw [← map_mul, pow_succ, mul_assoc, inv_mul_cancel₀ hfP, mul_one]
  have h2 : algebraMap ℂ (AnalyticGerm2 p₀) (c⁻¹ ^ (n + 1)) *
      algebraMap ℂ (AnalyticGerm2 p₀) c₂ =
      algebraMap ℂ (AnalyticGerm2 p₀) (c⁻¹ ^ n) *
        algebraMap ℂ (AnalyticGerm2 p₀) (c₂ / c) := by
    rw [← map_mul, ← map_mul, pow_succ, div_eq_mul_inv]
    ring_nf
  set G := MvPolynomial.eval (fun i ↦ algebraMap ℂ (AnalyticGerm2 p₀) (P i)) g.1
  change algebraMap ℂ (AnalyticGerm2 p₀) (c⁻¹ ^ (n + 1)) *
      ((partialY p₀) G * algebraMap ℂ (AnalyticGerm2 p₀) c +
        G * algebraMap ℂ (AnalyticGerm2 p₀) c₂) * E =
    algebraMap ℂ (AnalyticGerm2 p₀) (c⁻¹ ^ n) * G *
      (algebraMap ℂ (AnalyticGerm2 p₀) (c₂ / c) * E) +
      E * (algebraMap ℂ (AnalyticGerm2 p₀) (c⁻¹ ^ n) * (partialY p₀) G)
  linear_combination ((partialY p₀) G * E) * h1 + (G * E) * h2

/-- Iterated partial derivative `∂_x^i ∘ ∂_y^j` on `BakerAkhiezerAmbient p₀ f f₁ f₂ hf0`. -/
def iterAction (p₀ : ℂ × ℂ) {f f₁ f₂ : Bihomogeneous ℂ 1 1} (hf0 : f.1 ≠ 0)
    (i j : ℕ) (ψ : BakerAkhiezerAmbient p₀ f f₁ f₂ hf0) :
    BakerAkhiezerAmbient p₀ f f₁ f₂ hf0 :=
  ((dxAction p₀ hf0 : Module.End ℂ _) ^ i) (((dyAction p₀ hf0 : Module.End ℂ _) ^ j) ψ)

private lemma evalBA_iterAction (p₀ : ℂ × ℂ) {f f₁ f₂ : Bihomogeneous ℂ 1 1} (hf0 : f.1 ≠ 0)
    (P : Fin 4 → ℂ) (hfP : MvPolynomial.eval P f.1 ≠ 0) (i j : ℕ)
    (ψ : BakerAkhiezerAmbient p₀ f f₁ f₂ hf0) :
    evalBA p₀ hf0 P hfP (iterAction p₀ hf0 i j ψ) =
      iterPartial p₀ i j (evalBA p₀ hf0 P hfP ψ) := by
  have hdx : ∀ (k : ℕ) (φ : BakerAkhiezerAmbient p₀ f f₁ f₂ hf0),
      evalBA p₀ hf0 P hfP (((dxAction p₀ hf0 : Module.End ℂ _) ^ k) φ) =
        ((partialX p₀).toLinearMap ^ k) (evalBA p₀ hf0 P hfP φ) := by
    intro k φ
    induction k generalizing φ with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, evalBA_dxAction, ih, pow_succ', mul_apply_eq_comp]
      rfl
  have hdy : ∀ (l : ℕ) (φ : BakerAkhiezerAmbient p₀ f f₁ f₂ hf0),
      evalBA p₀ hf0 P hfP (((dyAction p₀ hf0 : Module.End ℂ _) ^ l) φ) =
        ((partialY p₀).toLinearMap ^ l) (evalBA p₀ hf0 P hfP φ) := by
    intro l φ
    induction l generalizing φ with
    | zero => simp
    | succ l ih =>
      rw [pow_succ', mul_apply_eq_comp, evalBA_dyAction, ih, pow_succ', mul_apply_eq_comp]
      rfl
  rw [iterAction, hdx, hdy, iterPartial_def, mul_apply_eq_comp]

/-- Left action of `D : DiffOp2 p₀` on `BakerAkhiezerAmbient p₀ f f₁ f₂ hf0`. -/
def diffOp2SmulBA (p₀ : ℂ × ℂ) {f f₁ f₂ : Bihomogeneous ℂ 1 1} (hf0 : f.1 ≠ 0)
    (D : DiffOp2 p₀) (ψ : BakerAkhiezerAmbient p₀ f f₁ f₂ hf0) :
    BakerAkhiezerAmbient p₀ f f₁ f₂ hf0 :=
  D.coeffs.sum fun ij a ↦ a • iterAction p₀ hf0 ij.1 ij.2 ψ

private lemma evalBA_diffOp2SmulBA (p₀ : ℂ × ℂ) {f f₁ f₂ : Bihomogeneous ℂ 1 1} (hf0 : f.1 ≠ 0)
    (P : Fin 4 → ℂ) (hfP : MvPolynomial.eval P f.1 ≠ 0)
    (D : DiffOp2 p₀) (ψ : BakerAkhiezerAmbient p₀ f f₁ f₂ hf0) :
    evalBA p₀ hf0 P hfP (diffOp2SmulBA p₀ hf0 D ψ) =
      DiffOp2.toEnd p₀ D (evalBA p₀ hf0 P hfP ψ) := by
  simp only [diffOp2SmulBA, Finsupp.sum, map_sum, map_smul, evalBA_iterAction]
  conv_rhs => rw [DiffOp2.sum_monomial_eq p₀ D]
  simp only [map_sum, LinearMap.sum_apply, DiffOp2.toEnd_monomial, DiffOp2.coeff_def,
    smul_eq_mul]

instance instModuleDiffOp2BakerAkhiezerAmbient (p₀ : ℂ × ℂ) (f f₁ f₂ : Bihomogeneous ℂ 1 1)
    (hf0 : f.1 ≠ 0) : Module (DiffOp2 p₀) (BakerAkhiezerAmbient p₀ f f₁ f₂ hf0) where
  smul := diffOp2SmulBA p₀ hf0
  one_smul ψ := by
    rw [← sub_eq_zero]
    refine eq_zero_of_forall_evalBA_eq_zero p₀ hf0 _ fun P hfP ↦ ?_
    rw [map_sub]
    change evalBA p₀ hf0 P hfP (diffOp2SmulBA p₀ hf0 1 ψ) - evalBA p₀ hf0 P hfP ψ = 0
    rw [evalBA_diffOp2SmulBA, map_one, one_apply_eq_self, sub_self]
  mul_smul D₁ D₂ ψ := by
    rw [← sub_eq_zero]
    refine eq_zero_of_forall_evalBA_eq_zero p₀ hf0 _ fun P hfP ↦ ?_
    rw [map_sub]
    change evalBA p₀ hf0 P hfP (diffOp2SmulBA p₀ hf0 (D₁ * D₂) ψ) -
      evalBA p₀ hf0 P hfP (diffOp2SmulBA p₀ hf0 D₁ (diffOp2SmulBA p₀ hf0 D₂ ψ)) = 0
    rw [evalBA_diffOp2SmulBA, evalBA_diffOp2SmulBA, evalBA_diffOp2SmulBA, map_mul,
      mul_apply_eq_comp, sub_self]
  smul_zero D := by
    refine eq_zero_of_forall_evalBA_eq_zero p₀ hf0 _ fun P hfP ↦ ?_
    change evalBA p₀ hf0 P hfP (diffOp2SmulBA p₀ hf0 D 0) = 0
    rw [evalBA_diffOp2SmulBA, map_zero, map_zero]
  smul_add D ψ₁ ψ₂ := by
    rw [← sub_eq_zero]
    refine eq_zero_of_forall_evalBA_eq_zero p₀ hf0 _ fun P hfP ↦ ?_
    rw [map_sub, map_add]
    change evalBA p₀ hf0 P hfP (diffOp2SmulBA p₀ hf0 D (ψ₁ + ψ₂)) -
      (evalBA p₀ hf0 P hfP (diffOp2SmulBA p₀ hf0 D ψ₁) +
        evalBA p₀ hf0 P hfP (diffOp2SmulBA p₀ hf0 D ψ₂)) = 0
    rw [evalBA_diffOp2SmulBA, evalBA_diffOp2SmulBA, evalBA_diffOp2SmulBA, map_add, map_add,
      sub_self]
  add_smul D₁ D₂ ψ := by
    rw [← sub_eq_zero]
    refine eq_zero_of_forall_evalBA_eq_zero p₀ hf0 _ fun P hfP ↦ ?_
    rw [map_sub, map_add]
    change evalBA p₀ hf0 P hfP (diffOp2SmulBA p₀ hf0 (D₁ + D₂) ψ) -
      (evalBA p₀ hf0 P hfP (diffOp2SmulBA p₀ hf0 D₁ ψ) +
        evalBA p₀ hf0 P hfP (diffOp2SmulBA p₀ hf0 D₂ ψ)) = 0
    rw [evalBA_diffOp2SmulBA, evalBA_diffOp2SmulBA, evalBA_diffOp2SmulBA, map_add,
      LinearMap.add_apply, sub_self]
  zero_smul ψ := by
    refine eq_zero_of_forall_evalBA_eq_zero p₀ hf0 _ fun P hfP ↦ ?_
    change evalBA p₀ hf0 P hfP (diffOp2SmulBA p₀ hf0 0 ψ) = 0
    rw [evalBA_diffOp2SmulBA, map_zero, LinearMap.zero_apply]

private theorem evalBA_smul_diffOp2_aux (p₀ : ℂ × ℂ) {f f₁ f₂ : Bihomogeneous ℂ 1 1}
    (hf0 : f.1 ≠ 0) (P : Fin 4 → ℂ) (hfP : MvPolynomial.eval P f.1 ≠ 0)
    (D : DiffOp2 p₀) (ψ : BakerAkhiezerAmbient p₀ f f₁ f₂ hf0) :
    evalBA p₀ hf0 P hfP (D • ψ) = DiffOp2.toEnd p₀ D (evalBA p₀ hf0 P hfP ψ) :=
  evalBA_diffOp2SmulBA p₀ hf0 P hfP D ψ

@[simp]
theorem evalBA_smul_diffOp2 (p₀ : ℂ × ℂ) {f f₁ f₂ : Bihomogeneous ℂ 1 1} (hf0 : f.1 ≠ 0)
    (P : Fin 4 → ℂ) (hfP : MvPolynomial.eval P f.1 ≠ 0)
    (D : DiffOp2 p₀) (ψ : BakerAkhiezerAmbient p₀ f f₁ f₂ hf0) :
    evalBA p₀ hf0 P hfP (D • ψ) = DiffOp2.toEnd p₀ D (evalBA p₀ hf0 P hfP ψ) :=
  evalBA_smul_diffOp2_aux p₀ hf0 P hfP D ψ

@[simp]
theorem ofGerm_smul_ba (p₀ : ℂ × ℂ) {f f₁ f₂ : Bihomogeneous ℂ 1 1} (hf0 : f.1 ≠ 0)
    (a : AnalyticGerm2 p₀) (ψ : BakerAkhiezerAmbient p₀ f f₁ f₂ hf0) :
    DiffOp2.ofGerm p₀ a • ψ = a • ψ := by
  rw [← sub_eq_zero]
  refine eq_zero_of_forall_evalBA_eq_zero p₀ hf0 _ fun P hfP ↦ ?_
  rw [map_sub, evalBA_smul_diffOp2, DiffOp2.toEnd_ofGerm, map_smul, smul_eq_mul, sub_self]

@[simp]
theorem dx_smul_ba (p₀ : ℂ × ℂ) {f f₁ f₂ : Bihomogeneous ℂ 1 1} (hf0 : f.1 ≠ 0)
    (ψ : BakerAkhiezerAmbient p₀ f f₁ f₂ hf0) :
    DiffOp2.dx p₀ • ψ = dxAction p₀ hf0 ψ := by
  rw [← sub_eq_zero]
  refine eq_zero_of_forall_evalBA_eq_zero p₀ hf0 _ fun P hfP ↦ ?_
  rw [map_sub, evalBA_smul_diffOp2, DiffOp2.toEnd_dx, evalBA_dxAction, sub_self]

@[simp]
theorem dy_smul_ba (p₀ : ℂ × ℂ) {f f₁ f₂ : Bihomogeneous ℂ 1 1} (hf0 : f.1 ≠ 0)
    (ψ : BakerAkhiezerAmbient p₀ f f₁ f₂ hf0) :
    DiffOp2.dy p₀ • ψ = dyAction p₀ hf0 ψ := by
  rw [← sub_eq_zero]
  refine eq_zero_of_forall_evalBA_eq_zero p₀ hf0 _ fun P hfP ↦ ?_
  rw [map_sub, evalBA_smul_diffOp2, DiffOp2.toEnd_dy, evalBA_dyAction, sub_self]

instance instIsScalarTowerGermDiffOp2BA (p₀ : ℂ × ℂ) (f f₁ f₂ : Bihomogeneous ℂ 1 1)
    (hf0 : f.1 ≠ 0) :
    IsScalarTower (AnalyticGerm2 p₀) (DiffOp2 p₀) (BakerAkhiezerAmbient p₀ f f₁ f₂ hf0) where
  smul_assoc a D ψ := by
    rw [DiffOp2.smul_germ_eq_ofGerm_mul, mul_smul, ofGerm_smul_ba]

end

end Papers.arxiv_0804_0117
