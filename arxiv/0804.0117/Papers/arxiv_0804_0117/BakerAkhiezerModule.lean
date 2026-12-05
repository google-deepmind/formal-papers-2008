module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. E. Mironov, "On a Commutative Ring of
   Two Variable Differential Operators with Matrix Coefficients", arXiv:0804.0117 (v1),
   https://arxiv.org/abs/0804.0117. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_0804_0117.BakerAkhiezerAmbient

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Papers.arxiv_0804_0117.GammaDivisibility

/-!
# Glued Baker–Akhiezer Filtration $M(n)$ and Module $M$

This module formalizes the action of `MeromorphicGammaRing` ($A_f$), the glued boundary condition
`(5)` and its polynomial equivalent `(5')`, and the Baker–Akhiezer module $M = \bigcup_{n \ge 1}
M(n)$ from Section 2.2 (`main.tex:497–554`) of A. E. Mironov, *On a Commutative Ring of Two
Variable Differential Operators with Matrix Coefficients* (`arXiv:0804.0117v1`):

* `Module (MeromorphicGammaRing v₁ v₂ f A hf1 hf0)` on `BakerAkhiezerAmbient p₀ f f₁ f₂ hf0`
  and commutation with `DiffOp2 p₀` (`gamma_smul_diffOp2_comm`);
* equivalence `(5) ↔ (5')` (`satisfiesGluingId5_iff_num`, `main.tex:507–531`);
* the `AnalyticGerm2 p₀`-submodules `baFiltrationSubmodule` ($M(n)$), closure under `∂_x` and
  `∂_y` (`M(n) → M(n + 1)`), the `DiffOp2 p₀`-submodule `baModule` ($M = \bigcup_{n \ge 1} M(n)$),
  and closure of `M` under `MeromorphicGammaRing` (`gamma_smul_mem_baModule`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_0804_0117

noncomputable section

/-! ### `MeromorphicGammaRing` Action on `BakerAkhiezerAmbient` -/

/-- Representative-level action of `MeromorphicGammaPre` on `BakerAkhiezerPre p₀`. -/
def gammaSmulBAPre {v₁ v₂ : Fin 2 → ℂ} {A : ℂ} (p₀ : ℂ × ℂ)
    (p : MeromorphicGammaPre v₁ v₂ A) (q : BakerAkhiezerPre p₀) : BakerAkhiezerPre p₀ :=
  ⟨p.1.1 + q.1, (bihomOfComplex p₀ p.1.2).mul q.2⟩

/-- Multiplication action of `MeromorphicGammaRing` on `BakerAkhiezerAmbient`. -/
def gammaSmulFun {v₁ v₂ : Fin 2 → ℂ} {f f₁ f₂ : Bihomogeneous ℂ 1 1} {A : ℂ}
    (hf1 : SatisfiesGluingId1 v₁ v₂ f A) (hf0 : f.1 ≠ 0) (p₀ : ℂ × ℂ)
    (lam : MeromorphicGammaRing v₁ v₂ f A hf1 hf0)
    (ψ : BakerAkhiezerAmbient p₀ f f₁ f₂ hf0) : BakerAkhiezerAmbient p₀ f f₁ f₂ hf0 :=
  Quotient.map₂ (gammaSmulBAPre p₀) (by
    intro p₁ p₂ hp q₁ q₂ hq
    have hp' : p₁.1.2.1 * f.1 ^ p₂.1.1 = p₂.1.2.1 * f.1 ^ p₁.1.1 := by
      rw [← MeromorphicGammaRing.mk_eq_mk_iff (hf1 := hf1) (hf0 := hf0)
          (hg := p₁.2) (hh := p₂.2),
        MeromorphicGammaRing.mk_def, MeromorphicGammaRing.mk_def]
      exact Quotient.sound hp
    have hq' : q₁.2.1 * (bihomOfComplex p₀ f).1 ^ q₂.1 =
        q₂.2.1 * (bihomOfComplex p₀ f).1 ^ q₁.1 := by
      rw [← mkBA_eq_mkBA_iff (p₀ := p₀) (f := f) (f₁ := f₁) (f₂ := f₂) (hf0 := hf0)
          (n := q₁.1) (m := q₂.1) (g := q₁.2) (h := q₂.2),
        mkBA_def, mkBA_def]
      exact Quotient.sound hq
    have hp'' := congrArg (MvPolynomial.map (algebraMap ℂ (AnalyticGerm2 p₀))) hp'
    simp only [map_mul, map_pow] at hp''
    refine Quotient.exact (by
      dsimp only [gammaSmulBAPre]
      rw [← mkBA_def (f₁ := f₁) (f₂ := f₂) hf0 (p₁.1.1 + q₁.1),
        ← mkBA_def (f₁ := f₁) (f₂ := f₂) hf0 (p₂.1.1 + q₂.1),
        mkBA_eq_mkBA_iff]
      simp only [Bihomogeneous.mul_coe, bihomOfComplex_coe, pow_add] at hq' ⊢
      calc (MvPolynomial.map (algebraMap ℂ (AnalyticGerm2 p₀)) p₁.1.2.1 * q₁.2.1) *
            (MvPolynomial.map (algebraMap ℂ (AnalyticGerm2 p₀)) f.1 ^ p₂.1.1 *
              MvPolynomial.map (algebraMap ℂ (AnalyticGerm2 p₀)) f.1 ^ q₂.1)
          = (MvPolynomial.map (algebraMap ℂ (AnalyticGerm2 p₀)) p₁.1.2.1 *
                MvPolynomial.map (algebraMap ℂ (AnalyticGerm2 p₀)) f.1 ^ p₂.1.1) *
              (q₁.2.1 * MvPolynomial.map (algebraMap ℂ (AnalyticGerm2 p₀)) f.1 ^ q₂.1) := by ring
        _ = (MvPolynomial.map (algebraMap ℂ (AnalyticGerm2 p₀)) p₂.1.2.1 *
                MvPolynomial.map (algebraMap ℂ (AnalyticGerm2 p₀)) f.1 ^ p₁.1.1) *
              (q₂.2.1 * MvPolynomial.map (algebraMap ℂ (AnalyticGerm2 p₀)) f.1 ^ q₁.1) := by
              rw [hp'', hq']
        _ = (MvPolynomial.map (algebraMap ℂ (AnalyticGerm2 p₀)) p₂.1.2.1 * q₂.2.1) *
            (MvPolynomial.map (algebraMap ℂ (AnalyticGerm2 p₀)) f.1 ^ p₁.1.1 *
              MvPolynomial.map (algebraMap ℂ (AnalyticGerm2 p₀)) f.1 ^ q₁.1) := by ring)) lam ψ

private lemma gammaSmulFun_mk {v₁ v₂ : Fin 2 → ℂ} {f f₁ f₂ : Bihomogeneous ℂ 1 1} {A : ℂ}
    (hf1 : SatisfiesGluingId1 v₁ v₂ f A) (hf0 : f.1 ≠ 0) (p₀ : ℂ × ℂ)
    (m : ℕ) (h : Bihomogeneous ℂ m m) (hh : SatisfiesGluingIdN v₁ v₂ A m h)
    (n : ℕ) (g : Bihomogeneous (AnalyticGerm2 p₀) n n) :
    gammaSmulFun hf1 hf0 p₀ (MeromorphicGammaRing.mk hf1 hf0 m h hh)
        (mkBA (f₁ := f₁) (f₂ := f₂) hf0 n g) =
      mkBA (f₁ := f₁) (f₂ := f₂) hf0 (m + n) ((bihomOfComplex p₀ h).mul g) := by
  rw [gammaSmulFun, MeromorphicGammaRing.mk_def, mkBA_def, mkBA_def]
  rfl

private lemma evalBA_gammaSmul_aux {v₁ v₂ : Fin 2 → ℂ} {f f₁ f₂ : Bihomogeneous ℂ 1 1} {A : ℂ}
    (hf1 : SatisfiesGluingId1 v₁ v₂ f A) (hf0 : f.1 ≠ 0) (p₀ : ℂ × ℂ)
    (z₁ w₁ z₂ w₂ : ℂ) (hfz : MvPolynomial.eval ![z₁, w₁, z₂, w₂] f.1 ≠ 0)
    (lam : MeromorphicGammaRing v₁ v₂ f A hf1 hf0)
    (ψ : BakerAkhiezerAmbient p₀ f f₁ f₂ hf0) :
    evalBA (f₁ := f₁) (f₂ := f₂) p₀ hf0 ![z₁, w₁, z₂, w₂] hfz
        (gammaSmulFun hf1 hf0 p₀ lam ψ) =
      MeromorphicGammaRing.evalAt hf1 hf0 z₁ w₁ z₂ w₂ hfz lam •
        evalBA (f₁ := f₁) (f₂ := f₂) p₀ hf0 ![z₁, w₁, z₂, w₂] hfz ψ := by
  obtain ⟨m, h, hh, rfl⟩ := MeromorphicGammaRing.exists_rep lam
  obtain ⟨n, g, rfl⟩ := exists_rep_ba ψ
  rw [gammaSmulFun_mk, evalBA_mk, MeromorphicGammaRing.evalAt_mk, evalBA_mk]
  simp only [Bihomogeneous.mul_coe, map_mul, eval_bihomOfComplex, Algebra.smul_def,
    pow_add, div_eq_mul_inv, inv_pow]
  ring

instance instModuleGammaRingBA (v₁ v₂ : Fin 2 → ℂ) (f f₁ f₂ : Bihomogeneous ℂ 1 1)
    (A : ℂ) (hf1 : SatisfiesGluingId1 v₁ v₂ f A) (hf0 : f.1 ≠ 0) (p₀ : ℂ × ℂ) :
    Module (MeromorphicGammaRing v₁ v₂ f A hf1 hf0)
      (BakerAkhiezerAmbient p₀ f f₁ f₂ hf0) where
  smul := gammaSmulFun hf1 hf0 p₀
  one_smul ψ := by
    rw [← sub_eq_zero]
    refine eq_zero_of_forall_evalBA_eq_zero p₀ hf0 _ fun P hfP ↦ ?_
    obtain ⟨z₁, w₁, z₂, w₂, rfl⟩ : ∃ z₁ w₁ z₂ w₂, P = ![z₁, w₁, z₂, w₂] :=
      ⟨P 0, P 1, P 2, P 3, by ext i; fin_cases i <;> rfl⟩
    rw [map_sub]
    change evalBA p₀ hf0 ![z₁, w₁, z₂, w₂] hfP (gammaSmulFun hf1 hf0 p₀ 1 ψ) -
      evalBA p₀ hf0 ![z₁, w₁, z₂, w₂] hfP ψ = 0
    rw [evalBA_gammaSmul_aux, map_one, one_smul, sub_self]
  mul_smul x y ψ := by
    rw [← sub_eq_zero]
    refine eq_zero_of_forall_evalBA_eq_zero p₀ hf0 _ fun P hfP ↦ ?_
    obtain ⟨z₁, w₁, z₂, w₂, rfl⟩ : ∃ z₁ w₁ z₂ w₂, P = ![z₁, w₁, z₂, w₂] :=
      ⟨P 0, P 1, P 2, P 3, by ext i; fin_cases i <;> rfl⟩
    rw [map_sub]
    change evalBA p₀ hf0 ![z₁, w₁, z₂, w₂] hfP (gammaSmulFun hf1 hf0 p₀ (x * y) ψ) -
      evalBA p₀ hf0 ![z₁, w₁, z₂, w₂] hfP
        (gammaSmulFun hf1 hf0 p₀ x (gammaSmulFun hf1 hf0 p₀ y ψ)) = 0
    rw [evalBA_gammaSmul_aux, evalBA_gammaSmul_aux, evalBA_gammaSmul_aux, map_mul, mul_smul,
      sub_self]
  smul_zero x := by
    refine eq_zero_of_forall_evalBA_eq_zero p₀ hf0 _ fun P hfP ↦ ?_
    obtain ⟨z₁, w₁, z₂, w₂, rfl⟩ : ∃ z₁ w₁ z₂ w₂, P = ![z₁, w₁, z₂, w₂] :=
      ⟨P 0, P 1, P 2, P 3, by ext i; fin_cases i <;> rfl⟩
    change evalBA p₀ hf0 ![z₁, w₁, z₂, w₂] hfP (gammaSmulFun hf1 hf0 p₀ x 0) = 0
    rw [evalBA_gammaSmul_aux, map_zero, smul_zero]
  smul_add x ψ₁ ψ₂ := by
    rw [← sub_eq_zero]
    refine eq_zero_of_forall_evalBA_eq_zero p₀ hf0 _ fun P hfP ↦ ?_
    obtain ⟨z₁, w₁, z₂, w₂, rfl⟩ : ∃ z₁ w₁ z₂ w₂, P = ![z₁, w₁, z₂, w₂] :=
      ⟨P 0, P 1, P 2, P 3, by ext i; fin_cases i <;> rfl⟩
    rw [map_sub, map_add]
    change evalBA p₀ hf0 ![z₁, w₁, z₂, w₂] hfP (gammaSmulFun hf1 hf0 p₀ x (ψ₁ + ψ₂)) -
      (evalBA p₀ hf0 ![z₁, w₁, z₂, w₂] hfP (gammaSmulFun hf1 hf0 p₀ x ψ₁) +
        evalBA p₀ hf0 ![z₁, w₁, z₂, w₂] hfP (gammaSmulFun hf1 hf0 p₀ x ψ₂)) = 0
    rw [evalBA_gammaSmul_aux, evalBA_gammaSmul_aux, evalBA_gammaSmul_aux, map_add, smul_add,
      sub_self]
  add_smul x y ψ := by
    rw [← sub_eq_zero]
    refine eq_zero_of_forall_evalBA_eq_zero p₀ hf0 _ fun P hfP ↦ ?_
    obtain ⟨z₁, w₁, z₂, w₂, rfl⟩ : ∃ z₁ w₁ z₂ w₂, P = ![z₁, w₁, z₂, w₂] :=
      ⟨P 0, P 1, P 2, P 3, by ext i; fin_cases i <;> rfl⟩
    rw [map_sub, map_add]
    change evalBA p₀ hf0 ![z₁, w₁, z₂, w₂] hfP (gammaSmulFun hf1 hf0 p₀ (x + y) ψ) -
      (evalBA p₀ hf0 ![z₁, w₁, z₂, w₂] hfP (gammaSmulFun hf1 hf0 p₀ x ψ) +
        evalBA p₀ hf0 ![z₁, w₁, z₂, w₂] hfP (gammaSmulFun hf1 hf0 p₀ y ψ)) = 0
    rw [evalBA_gammaSmul_aux, evalBA_gammaSmul_aux, evalBA_gammaSmul_aux, map_add, add_smul,
      sub_self]
  zero_smul ψ := by
    refine eq_zero_of_forall_evalBA_eq_zero p₀ hf0 _ fun P hfP ↦ ?_
    obtain ⟨z₁, w₁, z₂, w₂, rfl⟩ : ∃ z₁ w₁ z₂ w₂, P = ![z₁, w₁, z₂, w₂] :=
      ⟨P 0, P 1, P 2, P 3, by ext i; fin_cases i <;> rfl⟩
    change evalBA p₀ hf0 ![z₁, w₁, z₂, w₂] hfP (gammaSmulFun hf1 hf0 p₀ 0 ψ) = 0
    rw [evalBA_gammaSmul_aux, map_zero, zero_smul]

private theorem mk_gamma_smul_mkBA_aux {v₁ v₂ : Fin 2 → ℂ} {f f₁ f₂ : Bihomogeneous ℂ 1 1}
    {A : ℂ} (hf1 : SatisfiesGluingId1 v₁ v₂ f A) (hf0 : f.1 ≠ 0) (p₀ : ℂ × ℂ)
    (m : ℕ) (h : Bihomogeneous ℂ m m) (hh : SatisfiesGluingIdN v₁ v₂ A m h)
    (n : ℕ) (g : Bihomogeneous (AnalyticGerm2 p₀) n n) :
    MeromorphicGammaRing.mk hf1 hf0 m h hh •
        mkBA (p₀ := p₀) (f := f) (f₁ := f₁) (f₂ := f₂) hf0 n g =
      mkBA hf0 (m + n) ((bihomOfComplex p₀ h).mul g) :=
  gammaSmulFun_mk hf1 hf0 p₀ m h hh n g

@[simp]
theorem mk_gamma_smul_mkBA {v₁ v₂ : Fin 2 → ℂ} {f f₁ f₂ : Bihomogeneous ℂ 1 1} {A : ℂ}
    (hf1 : SatisfiesGluingId1 v₁ v₂ f A) (hf0 : f.1 ≠ 0) (p₀ : ℂ × ℂ)
    (m : ℕ) (h : Bihomogeneous ℂ m m) (hh : SatisfiesGluingIdN v₁ v₂ A m h)
    (n : ℕ) (g : Bihomogeneous (AnalyticGerm2 p₀) n n) :
    MeromorphicGammaRing.mk hf1 hf0 m h hh •
        mkBA (p₀ := p₀) (f := f) (f₁ := f₁) (f₂ := f₂) hf0 n g =
      mkBA hf0 (m + n) ((bihomOfComplex p₀ h).mul g) :=
  mk_gamma_smul_mkBA_aux hf1 hf0 p₀ m h hh n g

@[simp]
theorem evalBA_smul_gamma {v₁ v₂ : Fin 2 → ℂ} {f f₁ f₂ : Bihomogeneous ℂ 1 1} {A : ℂ}
    (hf1 : SatisfiesGluingId1 v₁ v₂ f A) (hf0 : f.1 ≠ 0) (p₀ : ℂ × ℂ)
    (z₁ w₁ z₂ w₂ : ℂ) (hfz : MvPolynomial.eval ![z₁, w₁, z₂, w₂] f.1 ≠ 0)
    (lam : MeromorphicGammaRing v₁ v₂ f A hf1 hf0)
    (ψ : BakerAkhiezerAmbient p₀ f f₁ f₂ hf0) :
    evalBA p₀ hf0 ![z₁, w₁, z₂, w₂] hfz (lam • ψ) =
      MeromorphicGammaRing.evalAt hf1 hf0 z₁ w₁ z₂ w₂ hfz lam •
        evalBA p₀ hf0 ![z₁, w₁, z₂, w₂] hfz ψ :=
  evalBA_gammaSmul_aux hf1 hf0 p₀ z₁ w₁ z₂ w₂ hfz lam ψ

theorem gamma_smul_diffOp2_comm {v₁ v₂ : Fin 2 → ℂ} {f f₁ f₂ : Bihomogeneous ℂ 1 1} {A : ℂ}
    (hf1 : SatisfiesGluingId1 v₁ v₂ f A) (hf0 : f.1 ≠ 0) (p₀ : ℂ × ℂ)
    (lam : MeromorphicGammaRing v₁ v₂ f A hf1 hf0) (D : DiffOp2 p₀)
    (ψ : BakerAkhiezerAmbient p₀ f f₁ f₂ hf0) :
    D • (lam • ψ) = lam • (D • ψ) := by
  rw [← sub_eq_zero]
  refine eq_zero_of_forall_evalBA_eq_zero p₀ hf0 _ fun P hfP ↦ ?_
  obtain ⟨z₁, w₁, z₂, w₂, rfl⟩ : ∃ z₁ w₁ z₂ w₂, P = ![z₁, w₁, z₂, w₂] :=
    ⟨P 0, P 1, P 2, P 3, by ext i; fin_cases i <;> rfl⟩
  rw [map_sub, evalBA_smul_diffOp2, evalBA_smul_gamma, evalBA_smul_gamma,
    evalBA_smul_diffOp2, (DiffOp2.toEnd p₀ D).map_smul, sub_self]

theorem germ_smul_gamma_comm {v₁ v₂ : Fin 2 → ℂ} {f f₁ f₂ : Bihomogeneous ℂ 1 1} {A : ℂ}
    (hf1 : SatisfiesGluingId1 v₁ v₂ f A) (hf0 : f.1 ≠ 0) (p₀ : ℂ × ℂ)
    (lam : MeromorphicGammaRing v₁ v₂ f A hf1 hf0) (a : AnalyticGerm2 p₀)
    (ψ : BakerAkhiezerAmbient p₀ f f₁ f₂ hf0) :
    a • (lam • ψ) = lam • (a • ψ) := by
  rw [← ofGerm_smul_ba, ← ofGerm_smul_ba, gamma_smul_diffOp2_comm]

/-! ### Glued Boundary Condition `(5) ↔ (5')`, Filtration `M(n)`, and Module `M` -/

/-- Glued boundary identity `(5)` (`main.tex:507`): `ψ(v₁, t) = Λ ψ(t, v₂)` away from `{f = 0}`. -/
def SatisfiesGluingId5 (v₁ v₂ : Fin 2 → ℂ) (f f₁ f₂ : Bihomogeneous ℂ 1 1)
    (hf0 : f.1 ≠ 0) (p₀ : ℂ × ℂ) (Λ : ℂ)
    (ψ : BakerAkhiezerAmbient p₀ f f₁ f₂ hf0) : Prop :=
  ∀ (t₁ t₂ : ℂ) (hfvt : MvPolynomial.eval ![v₁ 0, v₁ 1, t₁, t₂] f.1 ≠ 0)
    (hftv : MvPolynomial.eval ![t₁, t₂, v₂ 0, v₂ 1] f.1 ≠ 0),
    evalBA p₀ hf0 ![v₁ 0, v₁ 1, t₁, t₂] hfvt ψ =
      Λ • evalBA p₀ hf0 ![t₁, t₂, v₂ 0, v₂ 1] hftv ψ

theorem satisfiesGluingId5_def (v₁ v₂ : Fin 2 → ℂ) (f f₁ f₂ : Bihomogeneous ℂ 1 1)
    (hf0 : f.1 ≠ 0) (p₀ : ℂ × ℂ) (Λ : ℂ)
    (ψ : BakerAkhiezerAmbient p₀ f f₁ f₂ hf0) :
    SatisfiesGluingId5 v₁ v₂ f f₁ f₂ hf0 p₀ Λ ψ ↔
      ∀ (t₁ t₂ : ℂ) (hfvt : MvPolynomial.eval ![v₁ 0, v₁ 1, t₁, t₂] f.1 ≠ 0)
        (hftv : MvPolynomial.eval ![t₁, t₂, v₂ 0, v₂ 1] f.1 ≠ 0),
        evalBA p₀ hf0 ![v₁ 0, v₁ 1, t₁, t₂] hfvt ψ =
          Λ • evalBA p₀ hf0 ![t₁, t₂, v₂ 0, v₂ 1] hftv ψ :=
  (Iff.rfl)

/-- Equivalent numerator polynomial boundary identity `(5')` (`main.tex:529–530`):
`g(v₁, t) = Λ A^n exp(-x c₁ - y c₂) g(t, v₂)`. -/
def SatisfiesGluingId5Num (v₁ v₂ : Fin 2 → ℂ) (A Λ c₁ c₂ : ℂ) (p₀ : ℂ × ℂ) (n : ℕ)
    (g : Bihomogeneous (AnalyticGerm2 p₀) n n) : Prop :=
  ∀ t₁ t₂ : ℂ,
    MvPolynomial.eval (fun i ↦ algebraMap ℂ (AnalyticGerm2 p₀) (![v₁ 0, v₁ 1, t₁, t₂] i)) g.1 =
      (Λ * A ^ n) • expGerm p₀ (-c₁) (-c₂) *
        MvPolynomial.eval (fun i ↦ algebraMap ℂ (AnalyticGerm2 p₀) (![t₁, t₂, v₂ 0, v₂ 1] i)) g.1

theorem satisfiesGluingId5Num_def (v₁ v₂ : Fin 2 → ℂ) (A Λ c₁ c₂ : ℂ) (p₀ : ℂ × ℂ) (n : ℕ)
    (g : Bihomogeneous (AnalyticGerm2 p₀) n n) :
    SatisfiesGluingId5Num v₁ v₂ A Λ c₁ c₂ p₀ n g ↔
      ∀ t₁ t₂ : ℂ,
        MvPolynomial.eval (fun i ↦ algebraMap ℂ (AnalyticGerm2 p₀) (![v₁ 0, v₁ 1, t₁, t₂] i))
            g.1 =
          (Λ * A ^ n) • expGerm p₀ (-c₁) (-c₂) *
            MvPolynomial.eval
              (fun i ↦ algebraMap ℂ (AnalyticGerm2 p₀) (![t₁, t₂, v₂ 0, v₂ 1] i)) g.1 :=
  (Iff.rfl)

private lemma eval_map_algebraMap_fin2 (p₀ : ℂ × ℂ) (Q₂ : MvPolynomial (Fin 2) ℂ)
    (t : Fin 2 → ℂ) :
    MvPolynomial.eval (fun i ↦ algebraMap ℂ (AnalyticGerm2 p₀) (t i))
        (MvPolynomial.map (algebraMap ℂ (AnalyticGerm2 p₀)) Q₂) =
      algebraMap ℂ (AnalyticGerm2 p₀) (MvPolynomial.eval t Q₂) := by
  induction Q₂ using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

private lemma eq_zero_of_eval_algebraMap_fin2_ne_zero (p₀ : ℂ × ℂ)
    (Q₂ : MvPolynomial (Fin 2) ℂ) (hQ₂ : Q₂ ≠ 0)
    (P₂ : MvPolynomial (Fin 2) (AnalyticGerm2 p₀))
    (hP₂ : ∀ t₁ t₂ : ℂ, MvPolynomial.eval ![t₁, t₂] Q₂ ≠ 0 →
      MvPolynomial.eval (fun i ↦ algebraMap ℂ (AnalyticGerm2 p₀) (![t₁, t₂] i)) P₂ = 0) :
    P₂ = 0 := by
  have hprod : MvPolynomial.map (algebraMap ℂ (AnalyticGerm2 p₀)) Q₂ * P₂ = 0 := by
    refine eq_zero_of_eval_algebraMap_eq_zero (algebraMap_analyticGerm2_injective p₀) _ fun t ↦ ?_
    obtain ⟨t₁, t₂, rfl⟩ : ∃ t₁ t₂ : ℂ, t = ![t₁, t₂] :=
      ⟨t 0, t 1, by ext i; fin_cases i <;> rfl⟩
    rw [map_mul, eval_map_algebraMap_fin2]
    by_cases hq0 : MvPolynomial.eval ![t₁, t₂] Q₂ = 0
    · simp [hq0]
    · simp [hP₂ t₁ t₂ hq0]
  have hQ_ne : MvPolynomial.map (algebraMap ℂ (AnalyticGerm2 p₀)) Q₂ ≠ 0 := by
    intro h0
    exact hQ₂ (MvPolynomial.map_injective _ (algebraMap_analyticGerm2_injective p₀)
      (by simpa using h0))
  exact (mul_eq_zero.mp hprod).resolve_left hQ_ne

/-- Equivalence `(5) ↔ (5')` (`main.tex:526–531`) assuming `A ≠ 0`, `(1)`, `(4)`, and `hf_nz`. -/
theorem satisfiesGluingId5_iff_num {v₁ v₂ : Fin 2 → ℂ} {f f₁ f₂ : Bihomogeneous ℂ 1 1}
    {hf0 : f.1 ≠ 0} {A Λ c₁ c₂ : ℂ} (hA : A ≠ 0) (hf1 : SatisfiesGluingId1 v₁ v₂ f A)
    (hf_nz : ∃ t₁ t₂ : ℂ, MvPolynomial.eval ![t₁, t₂, v₂ 0, v₂ 1] f.1 ≠ 0)
    (hf₁_eq4 : SatisfiesSectionEq4 v₁ v₂ f A f₁ c₁)
    (hf₂_eq4 : SatisfiesSectionEq4 v₁ v₂ f A f₂ c₂)
    (p₀ : ℂ × ℂ) (n : ℕ) (g : Bihomogeneous (AnalyticGerm2 p₀) n n) :
    SatisfiesGluingId5 v₁ v₂ f f₁ f₂ hf0 p₀ Λ (mkBA hf0 n g) ↔
      SatisfiesGluingId5Num v₁ v₂ A Λ c₁ c₂ p₀ n g := by
  have hratio : ∀ (t₁ t₂ : ℂ), MvPolynomial.eval ![t₁, t₂, v₂ 0, v₂ 1] f.1 ≠ 0 →
      MvPolynomial.eval ![v₁ 0, v₁ 1, t₁, t₂] f.1 =
        A * MvPolynomial.eval ![t₁, t₂, v₂ 0, v₂ 1] f.1 ∧
      expGerm p₀
        (MvPolynomial.eval ![v₁ 0, v₁ 1, t₁, t₂] f₁.1 /
          MvPolynomial.eval ![v₁ 0, v₁ 1, t₁, t₂] f.1)
        (MvPolynomial.eval ![v₁ 0, v₁ 1, t₁, t₂] f₂.1 /
          MvPolynomial.eval ![v₁ 0, v₁ 1, t₁, t₂] f.1) =
      expGerm p₀ c₁ c₂ *
        expGerm p₀
          (MvPolynomial.eval ![t₁, t₂, v₂ 0, v₂ 1] f₁.1 /
            MvPolynomial.eval ![t₁, t₂, v₂ 0, v₂ 1] f.1)
          (MvPolynomial.eval ![t₁, t₂, v₂ 0, v₂ 1] f₂.1 /
            MvPolynomial.eval ![t₁, t₂, v₂ 0, v₂ 1] f.1) := by
    intro t₁ t₂ hftv
    have hf_eq := satisfiesGluingId1_iff.mp hf1 t₁ t₂
    have e1 := (satisfiesSectionEq4_def ..).mp hf₁_eq4 t₁ t₂
    have e2 := (satisfiesSectionEq4_def ..).mp hf₂_eq4 t₁ t₂
    refine ⟨hf_eq, ?_⟩
    rw [← expGerm_add]
    congr 1
    · rw [hf_eq]
      field_simp [hA, hftv]
      linear_combination e1
    · rw [hf_eq]
      field_simp [hA, hftv]
      linear_combination e2
  constructor
  · intro h5
    have hdense : ∀ t₁ t₂ : ℂ, MvPolynomial.eval ![t₁, t₂, v₂ 0, v₂ 1] f.1 ≠ 0 →
        MvPolynomial.eval
            (fun i ↦ algebraMap ℂ (AnalyticGerm2 p₀) (![v₁ 0, v₁ 1, t₁, t₂] i)) g.1 =
          (Λ * A ^ n) • expGerm p₀ (-c₁) (-c₂) *
            MvPolynomial.eval
              (fun i ↦ algebraMap ℂ (AnalyticGerm2 p₀) (![t₁, t₂, v₂ 0, v₂ 1] i)) g.1 := by
      intro t₁ t₂ hftv
      obtain ⟨hf_eq, hexp⟩ := hratio t₁ t₂ hftv
      have hfvt : MvPolynomial.eval ![v₁ 0, v₁ 1, t₁, t₂] f.1 ≠ 0 := by
        rw [hf_eq]; exact mul_ne_zero hA hftv
      have h5t := h5 t₁ t₂ hfvt hftv
      rw [evalBA_mk, evalBA_mk, hexp] at h5t
      have hpow : algebraMap ℂ (AnalyticGerm2 p₀)
          ((MvPolynomial.eval ![v₁ 0, v₁ 1, t₁, t₂] f.1)⁻¹ ^ n) *
          algebraMap ℂ (AnalyticGerm2 p₀)
            (A ^ n * MvPolynomial.eval ![t₁, t₂, v₂ 0, v₂ 1] f.1 ^ n) = 1 := by
        rw [← map_mul, hf_eq]
        have hmul : (A * MvPolynomial.eval ![t₁, t₂, v₂ 0, v₂ 1] f.1)⁻¹ ^ n *
            (A ^ n * MvPolynomial.eval ![t₁, t₂, v₂ 0, v₂ 1] f.1 ^ n) = 1 := by
          rw [← mul_pow, ← mul_pow, inv_mul_cancel₀ (mul_ne_zero hA hftv), one_pow]
        rw [hmul, map_one]
      have hE1 : expGerm p₀ c₁ c₂ * expGerm p₀ (-c₁) (-c₂) = 1 := by
        rw [← expGerm_add, add_neg_cancel, add_neg_cancel, expGerm_zero_zero]
      set E₀ := expGerm p₀
        (MvPolynomial.eval ![t₁, t₂, v₂ 0, v₂ 1] f₁.1 /
          MvPolynomial.eval ![t₁, t₂, v₂ 0, v₂ 1] f.1)
        (MvPolynomial.eval ![t₁, t₂, v₂ 0, v₂ 1] f₂.1 /
          MvPolynomial.eval ![t₁, t₂, v₂ 0, v₂ 1] f.1)
      set E₀' := expGerm p₀
        (-(MvPolynomial.eval ![t₁, t₂, v₂ 0, v₂ 1] f₁.1 /
          MvPolynomial.eval ![t₁, t₂, v₂ 0, v₂ 1] f.1))
        (-(MvPolynomial.eval ![t₁, t₂, v₂ 0, v₂ 1] f₂.1 /
          MvPolynomial.eval ![t₁, t₂, v₂ 0, v₂ 1] f.1))
      have hE2 : E₀ * E₀' = 1 := by
        rw [← expGerm_add, add_neg_cancel, add_neg_cancel, expGerm_zero_zero]
      have hmult := congrArg (fun z ↦ z * (algebraMap ℂ (AnalyticGerm2 p₀)
          (A ^ n * MvPolynomial.eval ![t₁, t₂, v₂ 0, v₂ 1] f.1 ^ n) *
          expGerm p₀ (-c₁) (-c₂) * E₀')) h5t
      have hftv_inv : algebraMap ℂ (AnalyticGerm2 p₀)
          ((MvPolynomial.eval ![t₁, t₂, v₂ 0, v₂ 1] f.1)⁻¹ ^ n) *
          algebraMap ℂ (AnalyticGerm2 p₀)
            (MvPolynomial.eval ![t₁, t₂, v₂ 0, v₂ 1] f.1 ^ n) = 1 := by
        rw [← map_mul, ← mul_pow, inv_mul_cancel₀ hftv, one_pow, map_one]
      set G₁ := MvPolynomial.eval
        (fun i ↦ algebraMap ℂ (AnalyticGerm2 p₀) (![v₁ 0, v₁ 1, t₁, t₂] i)) g.1
      set G₂ := MvPolynomial.eval
        (fun i ↦ algebraMap ℂ (AnalyticGerm2 p₀) (![t₁, t₂, v₂ 0, v₂ 1] i)) g.1
      have hlhs : algebraMap ℂ (AnalyticGerm2 p₀)
            ((MvPolynomial.eval ![v₁ 0, v₁ 1, t₁, t₂] f.1)⁻¹ ^ n) * G₁ *
            (expGerm p₀ c₁ c₂ * E₀) *
          (algebraMap ℂ (AnalyticGerm2 p₀)
            (A ^ n * MvPolynomial.eval ![t₁, t₂, v₂ 0, v₂ 1] f.1 ^ n) *
            expGerm p₀ (-c₁) (-c₂) * E₀') = G₁ := by
        calc algebraMap ℂ (AnalyticGerm2 p₀)
              ((MvPolynomial.eval ![v₁ 0, v₁ 1, t₁, t₂] f.1)⁻¹ ^ n) * G₁ *
              (expGerm p₀ c₁ c₂ * E₀) *
            (algebraMap ℂ (AnalyticGerm2 p₀)
              (A ^ n * MvPolynomial.eval ![t₁, t₂, v₂ 0, v₂ 1] f.1 ^ n) *
              expGerm p₀ (-c₁) (-c₂) * E₀')
            = (algebraMap ℂ (AnalyticGerm2 p₀)
                  ((MvPolynomial.eval ![v₁ 0, v₁ 1, t₁, t₂] f.1)⁻¹ ^ n) *
                algebraMap ℂ (AnalyticGerm2 p₀)
                  (A ^ n * MvPolynomial.eval ![t₁, t₂, v₂ 0, v₂ 1] f.1 ^ n)) *
                (expGerm p₀ c₁ c₂ * expGerm p₀ (-c₁) (-c₂)) * (E₀ * E₀') * G₁ := by ring
          _ = 1 * 1 * 1 * G₁ := by rw [hpow, hE1, hE2]
          _ = G₁ := by ring
      have hrhs : (Λ • (algebraMap ℂ (AnalyticGerm2 p₀)
              ((MvPolynomial.eval ![t₁, t₂, v₂ 0, v₂ 1] f.1)⁻¹ ^ n) * G₂ * E₀)) *
          (algebraMap ℂ (AnalyticGerm2 p₀)
            (A ^ n * MvPolynomial.eval ![t₁, t₂, v₂ 0, v₂ 1] f.1 ^ n) *
            expGerm p₀ (-c₁) (-c₂) * E₀') =
          (Λ * A ^ n) • expGerm p₀ (-c₁) (-c₂) * G₂ := by
        simp only [Algebra.smul_def, map_mul]
        have hstep1 : algebraMap ℂ (AnalyticGerm2 p₀) Λ *
              (algebraMap ℂ (AnalyticGerm2 p₀)
                ((MvPolynomial.eval ![t₁, t₂, v₂ 0, v₂ 1] f.1)⁻¹ ^ n) * G₂ * E₀) *
              (algebraMap ℂ (AnalyticGerm2 p₀) (A ^ n) *
                algebraMap ℂ (AnalyticGerm2 p₀) (MvPolynomial.eval ![t₁, t₂, v₂ 0, v₂ 1] f.1 ^ n) *
                expGerm p₀ (-c₁) (-c₂) * E₀') =
            (algebraMap ℂ (AnalyticGerm2 p₀)
                ((MvPolynomial.eval ![t₁, t₂, v₂ 0, v₂ 1] f.1)⁻¹ ^ n) *
              algebraMap ℂ (AnalyticGerm2 p₀) (MvPolynomial.eval ![t₁, t₂, v₂ 0, v₂ 1] f.1 ^ n)) *
              (E₀ * E₀') *
              (algebraMap ℂ (AnalyticGerm2 p₀) Λ * algebraMap ℂ (AnalyticGerm2 p₀) (A ^ n) *
                expGerm p₀ (-c₁) (-c₂) * G₂) := by ring
        rw [hstep1, hftv_inv, hE2]
        ring
      exact hlhs.symm.trans (hmult.trans hrhs)
    let Q₂ : MvPolynomial (Fin 2) ℂ :=
      MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1,
        MvPolynomial.C (v₂ 0), MvPolynomial.C (v₂ 1)] f.1
    have hQ₂_eval : ∀ t₁ t₂ : ℂ, MvPolynomial.eval ![t₁, t₂] Q₂ =
        MvPolynomial.eval ![t₁, t₂, v₂ 0, v₂ 1] f.1 := by
      intro t₁ t₂
      dsimp only [Q₂]
      induction f.1 using MvPolynomial.induction_on with
      | C c => simp
      | add p q hp hq => simp [hp, hq]
      | mul_X p i hp =>
        simp only [map_mul, MvPolynomial.aeval_X, hp]
        congr 1
        fin_cases i <;> simp
    have hQ₂_ne : Q₂ ≠ 0 := by
      rcases hf_nz with ⟨t₁, t₂, hne⟩
      intro h0
      apply hne
      rw [← hQ₂_eval, h0, map_zero]
    let P₂ : MvPolynomial (Fin 2) (AnalyticGerm2 p₀) :=
      MvPolynomial.aeval ![MvPolynomial.C (algebraMap ℂ (AnalyticGerm2 p₀) (v₁ 0)),
        MvPolynomial.C (algebraMap ℂ (AnalyticGerm2 p₀) (v₁ 1)),
        MvPolynomial.X 0, MvPolynomial.X 1] g.1 -
      MvPolynomial.C ((Λ * A ^ n) • expGerm p₀ (-c₁) (-c₂)) *
        MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1,
          MvPolynomial.C (algebraMap ℂ (AnalyticGerm2 p₀) (v₂ 0)),
          MvPolynomial.C (algebraMap ℂ (AnalyticGerm2 p₀) (v₂ 1))] g.1
    have hP₂_eval : ∀ t₁ t₂ : ℂ,
        MvPolynomial.eval (fun i ↦ algebraMap ℂ (AnalyticGerm2 p₀) (![t₁, t₂] i)) P₂ =
          MvPolynomial.eval
              (fun i ↦ algebraMap ℂ (AnalyticGerm2 p₀) (![v₁ 0, v₁ 1, t₁, t₂] i)) g.1 -
          (Λ * A ^ n) • expGerm p₀ (-c₁) (-c₂) *
            MvPolynomial.eval
              (fun i ↦ algebraMap ℂ (AnalyticGerm2 p₀) (![t₁, t₂, v₂ 0, v₂ 1] i)) g.1 := by
      intro t₁ t₂
      have hev_aeval : ∀ (a b c d : MvPolynomial (Fin 2) (AnalyticGerm2 p₀))
          (va vb vc vd : AnalyticGerm2 p₀) (H : MvPolynomial (Fin 4) (AnalyticGerm2 p₀)),
          MvPolynomial.eval (fun i ↦ algebraMap ℂ (AnalyticGerm2 p₀) (![t₁, t₂] i)) a = va →
          MvPolynomial.eval (fun i ↦ algebraMap ℂ (AnalyticGerm2 p₀) (![t₁, t₂] i)) b = vb →
          MvPolynomial.eval (fun i ↦ algebraMap ℂ (AnalyticGerm2 p₀) (![t₁, t₂] i)) c = vc →
          MvPolynomial.eval (fun i ↦ algebraMap ℂ (AnalyticGerm2 p₀) (![t₁, t₂] i)) d = vd →
          MvPolynomial.eval (fun i ↦ algebraMap ℂ (AnalyticGerm2 p₀) (![t₁, t₂] i))
              (MvPolynomial.aeval ![a, b, c, d] H) =
            MvPolynomial.eval ![va, vb, vc, vd] H := by
        intro a b c d va vb vc vd H ha hb hc hd
        induction H using MvPolynomial.induction_on with
        | C r => simp
        | add p q hp hq => simp [hp, hq]
        | mul_X p i hp =>
          simp only [map_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X, hp]
          congr 1
          fin_cases i <;> simp [ha, hb, hc, hd]
      have hvec1 : (fun i ↦ algebraMap ℂ (AnalyticGerm2 p₀) (![v₁ 0, v₁ 1, t₁, t₂] i)) =
          ![algebraMap ℂ (AnalyticGerm2 p₀) (v₁ 0), algebraMap ℂ (AnalyticGerm2 p₀) (v₁ 1),
            algebraMap ℂ (AnalyticGerm2 p₀) t₁, algebraMap ℂ (AnalyticGerm2 p₀) t₂] := by
        ext i; fin_cases i <;> rfl
      have hvec2 : (fun i ↦ algebraMap ℂ (AnalyticGerm2 p₀) (![t₁, t₂, v₂ 0, v₂ 1] i)) =
          ![algebraMap ℂ (AnalyticGerm2 p₀) t₁, algebraMap ℂ (AnalyticGerm2 p₀) t₂,
            algebraMap ℂ (AnalyticGerm2 p₀) (v₂ 0), algebraMap ℂ (AnalyticGerm2 p₀) (v₂ 1)] := by
        ext i; fin_cases i <;> rfl
      dsimp only [P₂]
      rw [map_sub, map_mul, MvPolynomial.eval_C,
        hev_aeval _ _ _ _ (algebraMap ℂ (AnalyticGerm2 p₀) (v₁ 0))
          (algebraMap ℂ (AnalyticGerm2 p₀) (v₁ 1)) (algebraMap ℂ (AnalyticGerm2 p₀) t₁)
          (algebraMap ℂ (AnalyticGerm2 p₀) t₂) g.1 (by simp) (by simp) (by simp) (by simp),
        hev_aeval _ _ _ _ (algebraMap ℂ (AnalyticGerm2 p₀) t₁)
          (algebraMap ℂ (AnalyticGerm2 p₀) t₂) (algebraMap ℂ (AnalyticGerm2 p₀) (v₂ 0))
          (algebraMap ℂ (AnalyticGerm2 p₀) (v₂ 1)) g.1 (by simp) (by simp) (by simp) (by simp),
        hvec1, hvec2]
    have hP₂_zero : P₂ = 0 := eq_zero_of_eval_algebraMap_fin2_ne_zero p₀ Q₂ hQ₂_ne P₂
      fun t₁ t₂ hqt ↦ by
        rw [hP₂_eval, sub_eq_zero]
        exact hdense t₁ t₂ (hQ₂_eval t₁ t₂ ▸ hqt)
    intro t₁ t₂
    have h0 := congrArg (MvPolynomial.eval
      (fun i ↦ algebraMap ℂ (AnalyticGerm2 p₀) (![t₁, t₂] i))) hP₂_zero
    rw [hP₂_eval, map_zero, sub_eq_zero] at h0
    exact h0
  · intro hnum t₁ t₂ hfvt hftv
    obtain ⟨hf_eq, hexp⟩ := hratio t₁ t₂ hftv
    rw [evalBA_mk, evalBA_mk, hexp, hnum t₁ t₂]
    have hinv : algebraMap ℂ (AnalyticGerm2 p₀)
        ((MvPolynomial.eval ![v₁ 0, v₁ 1, t₁, t₂] f.1)⁻¹ ^ n) *
        algebraMap ℂ (AnalyticGerm2 p₀) (A ^ n) =
        algebraMap ℂ (AnalyticGerm2 p₀)
          ((MvPolynomial.eval ![t₁, t₂, v₂ 0, v₂ 1] f.1)⁻¹ ^ n) := by
      rw [← map_mul, hf_eq]
      congr 1
      rw [← mul_pow]
      have hmul : (A * MvPolynomial.eval ![t₁, t₂, v₂ 0, v₂ 1] f.1)⁻¹ * A =
          (MvPolynomial.eval ![t₁, t₂, v₂ 0, v₂ 1] f.1)⁻¹ := by
        field_simp [hA, hftv]
      rw [hmul]
    have hE1 : expGerm p₀ (-c₁) (-c₂) * expGerm p₀ c₁ c₂ = 1 := by
      rw [← expGerm_add, neg_add_cancel, neg_add_cancel, expGerm_zero_zero]
    simp only [Algebra.smul_def, map_mul]
    set E₀ := expGerm p₀
      (MvPolynomial.eval ![t₁, t₂, v₂ 0, v₂ 1] f₁.1 /
        MvPolynomial.eval ![t₁, t₂, v₂ 0, v₂ 1] f.1)
      (MvPolynomial.eval ![t₁, t₂, v₂ 0, v₂ 1] f₂.1 /
        MvPolynomial.eval ![t₁, t₂, v₂ 0, v₂ 1] f.1)
    set G₂ := MvPolynomial.eval
      (fun i ↦ algebraMap ℂ (AnalyticGerm2 p₀) (![t₁, t₂, v₂ 0, v₂ 1] i)) g.1
    calc algebraMap ℂ (AnalyticGerm2 p₀)
          ((MvPolynomial.eval ![v₁ 0, v₁ 1, t₁, t₂] f.1)⁻¹ ^ n) *
          (algebraMap ℂ (AnalyticGerm2 p₀) Λ * algebraMap ℂ (AnalyticGerm2 p₀) (A ^ n) *
            expGerm p₀ (-c₁) (-c₂) * G₂) * (expGerm p₀ c₁ c₂ * E₀)
        = (algebraMap ℂ (AnalyticGerm2 p₀)
            ((MvPolynomial.eval ![v₁ 0, v₁ 1, t₁, t₂] f.1)⁻¹ ^ n) *
            algebraMap ℂ (AnalyticGerm2 p₀) (A ^ n)) *
            (expGerm p₀ (-c₁) (-c₂) * expGerm p₀ c₁ c₂) *
            (algebraMap ℂ (AnalyticGerm2 p₀) Λ * G₂ * E₀) := by ring
      _ = algebraMap ℂ (AnalyticGerm2 p₀)
            ((MvPolynomial.eval ![t₁, t₂, v₂ 0, v₂ 1] f.1)⁻¹ ^ n) *
            1 * (algebraMap ℂ (AnalyticGerm2 p₀) Λ * G₂ * E₀) := by rw [hinv, hE1]
      _ = algebraMap ℂ (AnalyticGerm2 p₀) Λ *
            (algebraMap ℂ (AnalyticGerm2 p₀)
              ((MvPolynomial.eval ![t₁, t₂, v₂ 0, v₂ 1] f.1)⁻¹ ^ n) * G₂ * E₀) := by ring

/-- The `AnalyticGerm2 p₀`-submodule `M(n)` (`main.tex:502–514`) of Baker–Akhiezer functions of
pole order at most `n` satisfying `(5')`. -/
def baFiltrationSubmodule (v₁ v₂ : Fin 2 → ℂ) (f f₁ f₂ : Bihomogeneous ℂ 1 1)
    (hf0 : f.1 ≠ 0) (A Λ c₁ c₂ : ℂ) (p₀ : ℂ × ℂ) (n : ℕ) :
    Submodule (AnalyticGerm2 p₀) (BakerAkhiezerAmbient p₀ f f₁ f₂ hf0) where
  carrier := { ψ | ∃ g : Bihomogeneous (AnalyticGerm2 p₀) n n,
    SatisfiesGluingId5Num v₁ v₂ A Λ c₁ c₂ p₀ n g ∧ mkBA hf0 n g = ψ }
  zero_mem' := ⟨0, fun t₁ t₂ ↦ by simp, mkBA_zero hf0 n⟩
  add_mem' := by
    rintro _ _ ⟨g₁, hg₁, rfl⟩ ⟨g₂, hg₂, rfl⟩
    refine ⟨g₁ + g₂, fun t₁ t₂ ↦ ?_, (mkBA_add hf0 n g₁ g₂).symm⟩
    simp only [Submodule.coe_add, map_add, hg₁ t₁ t₂, hg₂ t₁ t₂]
    ring
  smul_mem' := by
    rintro a _ ⟨g, hg, rfl⟩
    refine ⟨a • g, fun t₁ t₂ ↦ ?_, (mkBA_smul_germ hf0 a n g).symm⟩
    change MvPolynomial.eval
        (fun i ↦ algebraMap ℂ (AnalyticGerm2 p₀) (![v₁ 0, v₁ 1, t₁, t₂] i)) (a • g.1) =
      (Λ * A ^ n) • expGerm p₀ (-c₁) (-c₂) *
        MvPolynomial.eval
          (fun i ↦ algebraMap ℂ (AnalyticGerm2 p₀) (![t₁, t₂, v₂ 0, v₂ 1] i)) (a • g.1)
    simp only [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C, hg t₁ t₂]
    ring

theorem baFiltrationSubmodule_def (v₁ v₂ : Fin 2 → ℂ) (f f₁ f₂ : Bihomogeneous ℂ 1 1)
    (hf0 : f.1 ≠ 0) (A Λ c₁ c₂ : ℂ) (p₀ : ℂ × ℂ) (n : ℕ) :
    (baFiltrationSubmodule v₁ v₂ f f₁ f₂ hf0 A Λ c₁ c₂ p₀ n :
        Set (BakerAkhiezerAmbient p₀ f f₁ f₂ hf0)) =
      { ψ | ∃ g : Bihomogeneous (AnalyticGerm2 p₀) n n,
        SatisfiesGluingId5Num v₁ v₂ A Λ c₁ c₂ p₀ n g ∧ mkBA hf0 n g = ψ } :=
  (rfl)

@[simp]
theorem mem_baFiltrationSubmodule_iff {v₁ v₂ : Fin 2 → ℂ} {f f₁ f₂ : Bihomogeneous ℂ 1 1}
    {hf0 : f.1 ≠ 0} {A Λ c₁ c₂ : ℂ} {p₀ : ℂ × ℂ} {n : ℕ}
    {ψ : BakerAkhiezerAmbient p₀ f f₁ f₂ hf0} :
    ψ ∈ baFiltrationSubmodule v₁ v₂ f f₁ f₂ hf0 A Λ c₁ c₂ p₀ n ↔
      ∃ g : Bihomogeneous (AnalyticGerm2 p₀) n n,
        SatisfiesGluingId5Num v₁ v₂ A Λ c₁ c₂ p₀ n g ∧ mkBA hf0 n g = ψ :=
  (Iff.rfl)

theorem baFiltrationSubmodule_mono {v₁ v₂ : Fin 2 → ℂ} {f f₁ f₂ : Bihomogeneous ℂ 1 1}
    {hf0 : f.1 ≠ 0} {A Λ c₁ c₂ : ℂ} (hf1 : SatisfiesGluingId1 v₁ v₂ f A) (p₀ : ℂ × ℂ)
    {m n : ℕ} (hmn : m ≤ n) :
    baFiltrationSubmodule v₁ v₂ f f₁ f₂ hf0 A Λ c₁ c₂ p₀ m ≤
      baFiltrationSubmodule v₁ v₂ f f₁ f₂ hf0 A Λ c₁ c₂ p₀ n := by
  rintro ψ ⟨g, hg, rfl⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  refine ⟨g.mul ((bihomOfComplex p₀ f).pow k), fun t₁ t₂ ↦ ?_, (mkBA_mul_pow hf0 m k g).symm⟩
  simp only [Bihomogeneous.mul_coe, Bihomogeneous.pow_coe, map_mul, map_pow, eval_bihomOfComplex,
    hg t₁ t₂, satisfiesGluingId1_iff.mp hf1 t₁ t₂, mul_pow, pow_add, Algebra.smul_def]
  ring

theorem dx_mem_baFiltrationSubmodule {v₁ v₂ : Fin 2 → ℂ} {f f₁ f₂ : Bihomogeneous ℂ 1 1}
    {hf0 : f.1 ≠ 0} {A Λ c₁ c₂ : ℂ} (hf1 : SatisfiesGluingId1 v₁ v₂ f A)
    (hf₁_eq4 : SatisfiesSectionEq4 v₁ v₂ f A f₁ c₁) (p₀ : ℂ × ℂ) (n : ℕ)
    {ψ : BakerAkhiezerAmbient p₀ f f₁ f₂ hf0}
    (hψ : ψ ∈ baFiltrationSubmodule v₁ v₂ f f₁ f₂ hf0 A Λ c₁ c₂ p₀ n) :
    DiffOp2.dx p₀ • ψ ∈ baFiltrationSubmodule v₁ v₂ f f₁ f₂ hf0 A Λ c₁ c₂ p₀ (n + 1) := by
  rcases hψ with ⟨g, hg, rfl⟩
  refine ⟨⟨coeffMapMvPoly p₀ (partialX p₀).toLinearMap g.1 * (bihomOfComplex p₀ f).1 +
      g.1 * (bihomOfComplex p₀ f₁).1, dx_pre_bihom p₀ g⟩, fun t₁ t₂ ↦ ?_,
    by rw [dx_smul_ba, dxAction_mk]⟩
  simp only [map_add, map_mul, eval_bihomOfComplex, eval_coeffMapMvPoly, Derivation.coeFn_coe]
  have hd := congrArg (partialX p₀) (hg t₁ t₂)
  rw [partialX_mul, partialX_smul, partialX_expGerm, Algebra.smul_def, Algebra.smul_def,
    map_mul] at hd
  have hf_eq := satisfiesGluingId1_iff.mp hf1 t₁ t₂
  have hf₁_eq := (satisfiesSectionEq4_def ..).mp hf₁_eq4 t₁ t₂
  have hf₁_eq' : MvPolynomial.eval ![v₁ 0, v₁ 1, t₁, t₂] f₁.1 =
      A * MvPolynomial.eval ![t₁, t₂, v₂ 0, v₂ 1] f₁.1 +
        A * c₁ * MvPolynomial.eval ![t₁, t₂, v₂ 0, v₂ 1] f.1 := by
    linear_combination hf₁_eq
  rw [hd, hf_eq, hf₁_eq', hg t₁ t₂]
  simp only [map_mul, map_add, map_neg, map_pow, Algebra.smul_def, pow_succ]
  ring

theorem dy_mem_baFiltrationSubmodule {v₁ v₂ : Fin 2 → ℂ} {f f₁ f₂ : Bihomogeneous ℂ 1 1}
    {hf0 : f.1 ≠ 0} {A Λ c₁ c₂ : ℂ} (hf1 : SatisfiesGluingId1 v₁ v₂ f A)
    (hf₂_eq4 : SatisfiesSectionEq4 v₁ v₂ f A f₂ c₂) (p₀ : ℂ × ℂ) (n : ℕ)
    {ψ : BakerAkhiezerAmbient p₀ f f₁ f₂ hf0}
    (hψ : ψ ∈ baFiltrationSubmodule v₁ v₂ f f₁ f₂ hf0 A Λ c₁ c₂ p₀ n) :
    DiffOp2.dy p₀ • ψ ∈ baFiltrationSubmodule v₁ v₂ f f₁ f₂ hf0 A Λ c₁ c₂ p₀ (n + 1) := by
  rcases hψ with ⟨g, hg, rfl⟩
  refine ⟨⟨coeffMapMvPoly p₀ (partialY p₀).toLinearMap g.1 * (bihomOfComplex p₀ f).1 +
      g.1 * (bihomOfComplex p₀ f₂).1, dy_pre_bihom p₀ g⟩, fun t₁ t₂ ↦ ?_,
    by rw [dy_smul_ba, dyAction_mk]⟩
  simp only [map_add, map_mul, eval_bihomOfComplex, eval_coeffMapMvPoly, Derivation.coeFn_coe]
  have hd := congrArg (partialY p₀) (hg t₁ t₂)
  rw [partialY_mul, partialY_smul, partialY_expGerm, Algebra.smul_def, Algebra.smul_def,
    map_mul] at hd
  have hf_eq := satisfiesGluingId1_iff.mp hf1 t₁ t₂
  have hf₂_eq := (satisfiesSectionEq4_def ..).mp hf₂_eq4 t₁ t₂
  have hf₂_eq' : MvPolynomial.eval ![v₁ 0, v₁ 1, t₁, t₂] f₂.1 =
      A * MvPolynomial.eval ![t₁, t₂, v₂ 0, v₂ 1] f₂.1 +
        A * c₂ * MvPolynomial.eval ![t₁, t₂, v₂ 0, v₂ 1] f.1 := by
    linear_combination hf₂_eq
  rw [hd, hf_eq, hf₂_eq', hg t₁ t₂]
  simp only [map_mul, map_add, map_neg, map_pow, Algebra.smul_def, pow_succ]
  ring

theorem diffOp2_smul_mem_baFiltrationSubmodule {v₁ v₂ : Fin 2 → ℂ} {f f₁ f₂ : Bihomogeneous ℂ 1 1}
    {hf0 : f.1 ≠ 0} {A Λ c₁ c₂ : ℂ} (hf1 : SatisfiesGluingId1 v₁ v₂ f A)
    (hf₁_eq4 : SatisfiesSectionEq4 v₁ v₂ f A f₁ c₁)
    (hf₂_eq4 : SatisfiesSectionEq4 v₁ v₂ f A f₂ c₂) (p₀ : ℂ × ℂ) (n : ℕ)
    (D : DiffOp2 p₀) {ψ : BakerAkhiezerAmbient p₀ f f₁ f₂ hf0}
    (hψ : ψ ∈ baFiltrationSubmodule v₁ v₂ f f₁ f₂ hf0 A Λ c₁ c₂ p₀ n) :
    D • ψ ∈ baFiltrationSubmodule v₁ v₂ f f₁ f₂ hf0 A Λ c₁ c₂ p₀ (n + D.order) := by
  have hmono : ∀ (i j : ℕ) (a : AnalyticGerm2 p₀),
      DiffOp2.monomial p₀ i j a • ψ ∈
        baFiltrationSubmodule v₁ v₂ f f₁ f₂ hf0 A Λ c₁ c₂ p₀ (n + i + j) := by
    intro i j a
    rw [DiffOp2.monomial_eq_ofGerm_mul_dx_pow_mul_dy_pow, mul_smul, mul_smul, ofGerm_smul_ba]
    refine Submodule.smul_mem _ a ?_
    have hdy : ∀ (l : ℕ) {φ : BakerAkhiezerAmbient p₀ f f₁ f₂ hf0},
        φ ∈ baFiltrationSubmodule v₁ v₂ f f₁ f₂ hf0 A Λ c₁ c₂ p₀ n →
        DiffOp2.dy p₀ ^ l • φ ∈
          baFiltrationSubmodule v₁ v₂ f f₁ f₂ hf0 A Λ c₁ c₂ p₀ (n + l) := by
      intro l φ hφ
      induction l with
      | zero => simpa using hφ
      | succ l ih =>
        rw [pow_succ', mul_smul]
        exact dy_mem_baFiltrationSubmodule hf1 hf₂_eq4 p₀ (n + l) ih
    have hdx : ∀ (k : ℕ) {m : ℕ} {φ : BakerAkhiezerAmbient p₀ f f₁ f₂ hf0},
        φ ∈ baFiltrationSubmodule v₁ v₂ f f₁ f₂ hf0 A Λ c₁ c₂ p₀ m →
        DiffOp2.dx p₀ ^ k • φ ∈
          baFiltrationSubmodule v₁ v₂ f f₁ f₂ hf0 A Λ c₁ c₂ p₀ (m + k) := by
      intro k m φ hφ
      induction k with
      | zero => simpa using hφ
      | succ k ih =>
        rw [pow_succ', mul_smul]
        exact dx_mem_baFiltrationSubmodule hf1 hf₁_eq4 p₀ (m + k) ih
    have h1 := hdx i (hdy j hψ)
    rwa [Nat.add_assoc, Nat.add_comm j i, ← Nat.add_assoc] at h1
  have hsum : D • ψ = ∑ ij ∈ D.coeffs.support,
      DiffOp2.monomial p₀ ij.1 ij.2 (D.coeff ij.1 ij.2) • ψ := by
    conv_lhs => rw [DiffOp2.sum_monomial_eq p₀ D]
    rw [Finset.sum_smul]
  rw [hsum]
  refine Submodule.sum_mem _ fun ij hij ↦ ?_
  have hij_le : ij.1 + ij.2 ≤ D.order := by
    rw [DiffOp2.order_def]
    exact Finset.le_sup (f := fun ab : ℕ × ℕ ↦ ab.1 + ab.2) hij
  exact baFiltrationSubmodule_mono hf1 p₀ (m := n + ij.1 + ij.2) (n := n + D.order)
    (by omega) (hmono ij.1 ij.2 (D.coeff ij.1 ij.2))

theorem gamma_mk_smul_mem_baFiltrationSubmodule {v₁ v₂ : Fin 2 → ℂ} {f f₁ f₂ : Bihomogeneous ℂ 1 1}
    {A : ℂ} (hf1 : SatisfiesGluingId1 v₁ v₂ f A) (hf0 : f.1 ≠ 0) {Λ c₁ c₂ : ℂ} (p₀ : ℂ × ℂ)
    (m : ℕ) (h : Bihomogeneous ℂ m m) (hh : SatisfiesGluingIdN v₁ v₂ A m h)
    (n : ℕ) {ψ : BakerAkhiezerAmbient p₀ f f₁ f₂ hf0}
    (hψ : ψ ∈ baFiltrationSubmodule v₁ v₂ f f₁ f₂ hf0 A Λ c₁ c₂ p₀ n) :
    MeromorphicGammaRing.mk hf1 hf0 m h hh • ψ ∈
      baFiltrationSubmodule v₁ v₂ f f₁ f₂ hf0 A Λ c₁ c₂ p₀ (m + n) := by
  rcases hψ with ⟨g, hg, rfl⟩
  refine ⟨(bihomOfComplex p₀ h).mul g, fun t₁ t₂ ↦ ?_,
    (mk_gamma_smul_mkBA hf1 hf0 p₀ m h hh n g).symm⟩
  simp only [Bihomogeneous.mul_coe, map_mul, eval_bihomOfComplex,
    satisfiesGluingIdN_iff.mp hh t₁ t₂, hg t₁ t₂, Algebra.smul_def, map_mul, pow_add]
  ring

/-- The Baker–Akhiezer `DiffOp2 p₀`-submodule `M = ⋃_{n ≥ 1} M(n)` (`main.tex:551–554`). -/
def baModule (v₁ v₂ : Fin 2 → ℂ) (f f₁ f₂ : Bihomogeneous ℂ 1 1) {A : ℂ}
    (hf1 : SatisfiesGluingId1 v₁ v₂ f A) (hf0 : f.1 ≠ 0) (Λ c₁ c₂ : ℂ)
    (hf₁_eq4 : SatisfiesSectionEq4 v₁ v₂ f A f₁ c₁)
    (hf₂_eq4 : SatisfiesSectionEq4 v₁ v₂ f A f₂ c₂) (p₀ : ℂ × ℂ) :
    Submodule (DiffOp2 p₀) (BakerAkhiezerAmbient p₀ f f₁ f₂ hf0) where
  carrier := { ψ | ∃ n : ℕ, 1 ≤ n ∧
    ψ ∈ baFiltrationSubmodule v₁ v₂ f f₁ f₂ hf0 A Λ c₁ c₂ p₀ n }
  zero_mem' := ⟨1, le_rfl, Submodule.zero_mem _⟩
  add_mem' := by
    rintro x y ⟨n₁, hn₁, hx⟩ ⟨n₂, hn₂, hy⟩
    refine ⟨max n₁ n₂, le_trans hn₁ (le_max_left n₁ n₂), ?_⟩
    exact Submodule.add_mem _
      (baFiltrationSubmodule_mono hf1 p₀ (le_max_left n₁ n₂) hx)
      (baFiltrationSubmodule_mono hf1 p₀ (le_max_right n₁ n₂) hy)
  smul_mem' := by
    rintro D x ⟨n, hn, hx⟩
    refine ⟨n + D.order, by omega, ?_⟩
    exact diffOp2_smul_mem_baFiltrationSubmodule hf1 hf₁_eq4 hf₂_eq4 p₀ n D hx

@[simp]
theorem mem_baModule_iff {v₁ v₂ : Fin 2 → ℂ} {f f₁ f₂ : Bihomogeneous ℂ 1 1} {A : ℂ}
    {hf1 : SatisfiesGluingId1 v₁ v₂ f A} {hf0 : f.1 ≠ 0} {Λ c₁ c₂ : ℂ}
    {hf₁_eq4 : SatisfiesSectionEq4 v₁ v₂ f A f₁ c₁}
    {hf₂_eq4 : SatisfiesSectionEq4 v₁ v₂ f A f₂ c₂} {p₀ : ℂ × ℂ}
    {ψ : BakerAkhiezerAmbient p₀ f f₁ f₂ hf0} :
    ψ ∈ baModule v₁ v₂ f f₁ f₂ hf1 hf0 Λ c₁ c₂ hf₁_eq4 hf₂_eq4 p₀ ↔
      ∃ n : ℕ, 1 ≤ n ∧ ψ ∈ baFiltrationSubmodule v₁ v₂ f f₁ f₂ hf0 A Λ c₁ c₂ p₀ n :=
  (Iff.rfl)

theorem gamma_smul_mem_baModule {v₁ v₂ : Fin 2 → ℂ} {f f₁ f₂ : Bihomogeneous ℂ 1 1} {A : ℂ}
    {hf1 : SatisfiesGluingId1 v₁ v₂ f A} {hf0 : f.1 ≠ 0} {Λ c₁ c₂ : ℂ}
    {hf₁_eq4 : SatisfiesSectionEq4 v₁ v₂ f A f₁ c₁}
    {hf₂_eq4 : SatisfiesSectionEq4 v₁ v₂ f A f₂ c₂} {p₀ : ℂ × ℂ}
    (lam : MeromorphicGammaRing v₁ v₂ f A hf1 hf0)
    {ψ : BakerAkhiezerAmbient p₀ f f₁ f₂ hf0}
    (hψ : ψ ∈ baModule v₁ v₂ f f₁ f₂ hf1 hf0 Λ c₁ c₂ hf₁_eq4 hf₂_eq4 p₀) :
    lam • ψ ∈ baModule v₁ v₂ f f₁ f₂ hf1 hf0 Λ c₁ c₂ hf₁_eq4 hf₂_eq4 p₀ := by
  obtain ⟨m, h, hh, rfl⟩ := MeromorphicGammaRing.exists_rep lam
  obtain ⟨n, hn, hψn⟩ := hψ
  exact ⟨m + n, by omega,
    gamma_mk_smul_mem_baFiltrationSubmodule hf1 hf0 p₀ m h hh n hψn⟩

end

end Papers.arxiv_0804_0117
