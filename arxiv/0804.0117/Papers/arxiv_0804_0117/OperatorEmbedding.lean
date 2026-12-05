module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. E. Mironov, "On a Commutative Ring of
   Two Variable Differential Operators with Matrix Coefficients", arXiv:0804.0117 (v1),
   https://arxiv.org/abs/0804.0117. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_0804_0117.BakerAkhiezerFreeness

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Papers.arxiv_0804_0117.GammaDivisibility

/-!
# Embedding of $A_f$ into Matrix Differential Operators (Theorem 1)

This module constructs the canonical `ℂ`-algebra embedding `D : A_f →ₐ[ℂ] Mat(2, 𝒟)` from
Theorem 1 (`main.tex:238–246`) of A. E. Mironov, *On a Commutative Ring of Two Variable
Differential Operators with Matrix Coefficients* (`arXiv:0804.0117v1`):

* `baEigenOpAlgHom`: for any admissible Baker–Akhiezer setup satisfying the repaired base-point
  determinant condition `germEval p₀ det ≠ 0` (`main.tex:176–192, 584–714`), yields a `ℂ`-algebra
  homomorphism `MeromorphicGammaRing v₁ v₂ f A hf1 hf0 →ₐ[ℂ] MatrixDiffOp2 p₀`, its uniqueness
  characterization `baEigenOpAlgHom_unique`, pairwise commutativity, and injectivity;
* Case A (`hf_nz`): reduces general `(v₁, v₂, f, A)` to standard form `fStd K` (`K ≠ 2` and
  `K = 2`) with explicit rational intersection points, sections `f₁, f₂`, and non-vanishing
  base-point determinant;
* Case B (`¬ hf_nz`): handles the degenerate monomial case `f' = c • w₁ z₂` via an injective
  commutative embedding `A_{f'} →ₐ[ℂ] ℂ[x, y] →ₐ[ℂ] DiffOp2 p₀ →ₐ[ℂ] MatrixDiffOp2 p₀`;
* `exists_algHom_injective_matrixDiffOp2` (**Theorem 1**, `main.tex:238–246`) and non-vacuity
  on `fStd 0`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_0804_0117

noncomputable section

/-! ### Eigen-Operator Algebra Homomorphism from Uniqueness in `M = N` -/

private noncomputable def baEigenOpMatrix {v₁ v₂ : Fin 2 → ℂ}
    (hp : v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0 ≠ 0) {f f₁ f₂ : Bihomogeneous ℂ 1 1} {A : ℂ}
    (hA : A ≠ 0) (hf1 : SatisfiesGluingId1 v₁ v₂ f A) (hf0 : f.1 ≠ 0)
    (hf_nz : ∃ t₁ t₂ : ℂ, MvPolynomial.eval ![t₁, t₂, v₂ 0, v₂ 1] f.1 ≠ 0)
    (Λ c₁ c₂ : ℂ) (hf₁_eq4 : SatisfiesSectionEq4 v₁ v₂ f A f₁ c₁)
    (hf₂_eq4 : SatisfiesSectionEq4 v₁ v₂ f A f₂ c₂)
    (P₁ P₂ : Fin 4 → ℂ)
    (hP₁ : (P₁ 0 ≠ 0 ∨ P₁ 1 ≠ 0) ∧ (P₁ 2 ≠ 0 ∨ P₁ 3 ≠ 0))
    (hP₂ : (P₂ 0 ≠ 0 ∨ P₂ 1 ≠ 0) ∧ (P₂ 2 ≠ 0 ∨ P₂ 3 ≠ 0))
    (hfP₁ : MvPolynomial.eval P₁ f.1 = 0) (hfP₂ : MvPolynomial.eval P₂ f.1 = 0)
    (hf₁P₁ : MvPolynomial.eval P₁ f₁.1 = 0) (hf₁P₂ : MvPolynomial.eval P₂ f₁.1 = 0)
    (hf₂P₁ : MvPolynomial.eval P₁ f₂.1 ≠ 0) (hf₂P₂ : MvPolynomial.eval P₂ f₂.1 ≠ 0)
    (hInter : ∀ t : Fin 4 → ℂ, (t 0 ≠ 0 ∨ t 1 ≠ 0) → (t 2 ≠ 0 ∨ t 3 ≠ 0) →
      MvPolynomial.eval t f.1 = 0 → MvPolynomial.eval t f₁.1 = 0 →
      (t 0 * P₁ 1 = t 1 * P₁ 0 ∧ t 2 * P₁ 3 = t 3 * P₁ 2) ∨
        (t 0 * P₂ 1 = t 1 * P₂ 0 ∧ t 2 * P₂ 3 = t 3 * P₂ 2))
    (p₀ : ℂ × ℂ) (h₁ h₂ : Bihomogeneous (AnalyticGerm2 p₀) 1 1)
    (hh₁ : SatisfiesGluingId5Num v₁ v₂ A Λ c₁ c₂ p₀ 1 h₁)
    (hh₂ : SatisfiesGluingId5Num v₁ v₂ A Λ c₁ c₂ p₀ 1 h₂)
    (hdet_eval : germEval p₀
      (MvPolynomial.eval (fun i ↦ algebraMap ℂ (AnalyticGerm2 p₀) (P₁ i)) h₁.1 *
        MvPolynomial.eval (fun i ↦ algebraMap ℂ (AnalyticGerm2 p₀) (P₂ i)) h₂.1 -
      MvPolynomial.eval (fun i ↦ algebraMap ℂ (AnalyticGerm2 p₀) (P₂ i)) h₁.1 *
        MvPolynomial.eval (fun i ↦ algebraMap ℂ (AnalyticGerm2 p₀) (P₁ i)) h₂.1) ≠ 0)
    (lam : MeromorphicGammaRing v₁ v₂ f A hf1 hf0) : MatrixDiffOp2 p₀ :=
  let ψ₁ := mkBA (f₁ := f₁) (f₂ := f₂) hf0 1 h₁
  let ψ₂ := mkBA (f₁ := f₁) (f₂ := f₂) hf0 1 h₂
  let hψ₁ : ψ₁ ∈ baModule v₁ v₂ f f₁ f₂ hf1 hf0 Λ c₁ c₂ hf₁_eq4 hf₂_eq4 p₀ :=
    mem_baModule_iff.mpr ⟨1, le_rfl, mem_baFiltrationSubmodule_iff.mpr ⟨h₁, hh₁, rfl⟩⟩
  let hψ₂ : ψ₂ ∈ baModule v₁ v₂ f f₁ f₂ hf1 hf0 Λ c₁ c₂ hf₁_eq4 hf₂_eq4 p₀ :=
    mem_baModule_iff.mpr ⟨1, le_rfl, mem_baFiltrationSubmodule_iff.mpr ⟨h₂, hh₂, rfl⟩⟩
  let hex₁ := unique_diffOp2_rep_of_mem_baModule hp hA hf1 hf0 hf_nz Λ c₁ c₂
    hf₁_eq4 hf₂_eq4 P₁ P₂ hP₁ hP₂ hfP₁ hfP₂ hf₁P₁ hf₁P₂ hf₂P₁ hf₂P₂ hInter
    p₀ h₁ h₂ hh₁ hh₂ hdet_eval (gamma_smul_mem_baModule lam hψ₁)
  let hex₂ := unique_diffOp2_rep_of_mem_baModule hp hA hf1 hf0 hf_nz Λ c₁ c₂
    hf₁_eq4 hf₂_eq4 P₁ P₂ hP₁ hP₂ hfP₁ hfP₂ hf₁P₁ hf₁P₂ hf₂P₁ hf₂P₂ hInter
    p₀ h₁ h₂ hh₁ hh₂ hdet_eval (gamma_smul_mem_baModule lam hψ₂)
  let d := Classical.choose hex₁
  let e := Classical.choose hex₂
  !![d.1, d.2; e.1, e.2]

private lemma baEigenOpMatrix_mulVec {v₁ v₂ : Fin 2 → ℂ}
    (hp : v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0 ≠ 0) {f f₁ f₂ : Bihomogeneous ℂ 1 1} {A : ℂ}
    (hA : A ≠ 0) (hf1 : SatisfiesGluingId1 v₁ v₂ f A) (hf0 : f.1 ≠ 0)
    (hf_nz : ∃ t₁ t₂ : ℂ, MvPolynomial.eval ![t₁, t₂, v₂ 0, v₂ 1] f.1 ≠ 0)
    (Λ c₁ c₂ : ℂ) (hf₁_eq4 : SatisfiesSectionEq4 v₁ v₂ f A f₁ c₁)
    (hf₂_eq4 : SatisfiesSectionEq4 v₁ v₂ f A f₂ c₂)
    (P₁ P₂ : Fin 4 → ℂ)
    (hP₁ : (P₁ 0 ≠ 0 ∨ P₁ 1 ≠ 0) ∧ (P₁ 2 ≠ 0 ∨ P₁ 3 ≠ 0))
    (hP₂ : (P₂ 0 ≠ 0 ∨ P₂ 1 ≠ 0) ∧ (P₂ 2 ≠ 0 ∨ P₂ 3 ≠ 0))
    (hfP₁ : MvPolynomial.eval P₁ f.1 = 0) (hfP₂ : MvPolynomial.eval P₂ f.1 = 0)
    (hf₁P₁ : MvPolynomial.eval P₁ f₁.1 = 0) (hf₁P₂ : MvPolynomial.eval P₂ f₁.1 = 0)
    (hf₂P₁ : MvPolynomial.eval P₁ f₂.1 ≠ 0) (hf₂P₂ : MvPolynomial.eval P₂ f₂.1 ≠ 0)
    (hInter : ∀ t : Fin 4 → ℂ, (t 0 ≠ 0 ∨ t 1 ≠ 0) → (t 2 ≠ 0 ∨ t 3 ≠ 0) →
      MvPolynomial.eval t f.1 = 0 → MvPolynomial.eval t f₁.1 = 0 →
      (t 0 * P₁ 1 = t 1 * P₁ 0 ∧ t 2 * P₁ 3 = t 3 * P₁ 2) ∨
        (t 0 * P₂ 1 = t 1 * P₂ 0 ∧ t 2 * P₂ 3 = t 3 * P₂ 2))
    (p₀ : ℂ × ℂ) (h₁ h₂ : Bihomogeneous (AnalyticGerm2 p₀) 1 1)
    (hh₁ : SatisfiesGluingId5Num v₁ v₂ A Λ c₁ c₂ p₀ 1 h₁)
    (hh₂ : SatisfiesGluingId5Num v₁ v₂ A Λ c₁ c₂ p₀ 1 h₂)
    (hdet_eval : germEval p₀
      (MvPolynomial.eval (fun i ↦ algebraMap ℂ (AnalyticGerm2 p₀) (P₁ i)) h₁.1 *
        MvPolynomial.eval (fun i ↦ algebraMap ℂ (AnalyticGerm2 p₀) (P₂ i)) h₂.1 -
      MvPolynomial.eval (fun i ↦ algebraMap ℂ (AnalyticGerm2 p₀) (P₂ i)) h₁.1 *
        MvPolynomial.eval (fun i ↦ algebraMap ℂ (AnalyticGerm2 p₀) (P₁ i)) h₂.1) ≠ 0)
    (lam : MeromorphicGammaRing v₁ v₂ f A hf1 hf0) :
    matrixRingOpMulVec (baEigenOpMatrix hp hA hf1 hf0 hf_nz Λ c₁ c₂ hf₁_eq4 hf₂_eq4
        P₁ P₂ hP₁ hP₂ hfP₁ hfP₂ hf₁P₁ hf₁P₂ hf₂P₁ hf₂P₂ hInter p₀ h₁ h₂ hh₁ hh₂ hdet_eval lam)
        ![mkBA (f₁ := f₁) (f₂ := f₂) hf0 1 h₁, mkBA (f₁ := f₁) (f₂ := f₂) hf0 1 h₂] =
      fun i ↦ lam •
        ![mkBA (f₁ := f₁) (f₂ := f₂) hf0 1 h₁, mkBA (f₁ := f₁) (f₂ := f₂) hf0 1 h₂] i := by
  let ψ₁ := mkBA (f₁ := f₁) (f₂ := f₂) hf0 1 h₁
  let ψ₂ := mkBA (f₁ := f₁) (f₂ := f₂) hf0 1 h₂
  let hψ₁ : ψ₁ ∈ baModule v₁ v₂ f f₁ f₂ hf1 hf0 Λ c₁ c₂ hf₁_eq4 hf₂_eq4 p₀ :=
    mem_baModule_iff.mpr ⟨1, le_rfl, mem_baFiltrationSubmodule_iff.mpr ⟨h₁, hh₁, rfl⟩⟩
  let hψ₂ : ψ₂ ∈ baModule v₁ v₂ f f₁ f₂ hf1 hf0 Λ c₁ c₂ hf₁_eq4 hf₂_eq4 p₀ :=
    mem_baModule_iff.mpr ⟨1, le_rfl, mem_baFiltrationSubmodule_iff.mpr ⟨h₂, hh₂, rfl⟩⟩
  let hex₁ := unique_diffOp2_rep_of_mem_baModule hp hA hf1 hf0 hf_nz Λ c₁ c₂
    hf₁_eq4 hf₂_eq4 P₁ P₂ hP₁ hP₂ hfP₁ hfP₂ hf₁P₁ hf₁P₂ hf₂P₁ hf₂P₂ hInter
    p₀ h₁ h₂ hh₁ hh₂ hdet_eval (gamma_smul_mem_baModule lam hψ₁)
  let hex₂ := unique_diffOp2_rep_of_mem_baModule hp hA hf1 hf0 hf_nz Λ c₁ c₂
    hf₁_eq4 hf₂_eq4 P₁ P₂ hP₁ hP₂ hfP₁ hfP₂ hf₁P₁ hf₁P₂ hf₂P₁ hf₂P₂ hInter
    p₀ h₁ h₂ hh₁ hh₂ hdet_eval (gamma_smul_mem_baModule lam hψ₂)
  ext i
  fin_cases i
  · simpa [baEigenOpMatrix, matrixRingOpMulVec_apply, Fin.sum_univ_two] using
      (Classical.choose_spec hex₁).1
  · simpa [baEigenOpMatrix, matrixRingOpMulVec_apply, Fin.sum_univ_two] using
      (Classical.choose_spec hex₂).1

private lemma baEigenOpMatrix_unique {v₁ v₂ : Fin 2 → ℂ}
    (hp : v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0 ≠ 0) {f f₁ f₂ : Bihomogeneous ℂ 1 1} {A : ℂ}
    (hA : A ≠ 0) (hf1 : SatisfiesGluingId1 v₁ v₂ f A) (hf0 : f.1 ≠ 0)
    (hf_nz : ∃ t₁ t₂ : ℂ, MvPolynomial.eval ![t₁, t₂, v₂ 0, v₂ 1] f.1 ≠ 0)
    (Λ c₁ c₂ : ℂ) (hf₁_eq4 : SatisfiesSectionEq4 v₁ v₂ f A f₁ c₁)
    (hf₂_eq4 : SatisfiesSectionEq4 v₁ v₂ f A f₂ c₂)
    (P₁ P₂ : Fin 4 → ℂ)
    (hP₁ : (P₁ 0 ≠ 0 ∨ P₁ 1 ≠ 0) ∧ (P₁ 2 ≠ 0 ∨ P₁ 3 ≠ 0))
    (hP₂ : (P₂ 0 ≠ 0 ∨ P₂ 1 ≠ 0) ∧ (P₂ 2 ≠ 0 ∨ P₂ 3 ≠ 0))
    (hfP₁ : MvPolynomial.eval P₁ f.1 = 0) (hfP₂ : MvPolynomial.eval P₂ f.1 = 0)
    (hf₁P₁ : MvPolynomial.eval P₁ f₁.1 = 0) (hf₁P₂ : MvPolynomial.eval P₂ f₁.1 = 0)
    (hf₂P₁ : MvPolynomial.eval P₁ f₂.1 ≠ 0) (hf₂P₂ : MvPolynomial.eval P₂ f₂.1 ≠ 0)
    (hInter : ∀ t : Fin 4 → ℂ, (t 0 ≠ 0 ∨ t 1 ≠ 0) → (t 2 ≠ 0 ∨ t 3 ≠ 0) →
      MvPolynomial.eval t f.1 = 0 → MvPolynomial.eval t f₁.1 = 0 →
      (t 0 * P₁ 1 = t 1 * P₁ 0 ∧ t 2 * P₁ 3 = t 3 * P₁ 2) ∨
        (t 0 * P₂ 1 = t 1 * P₂ 0 ∧ t 2 * P₂ 3 = t 3 * P₂ 2))
    (p₀ : ℂ × ℂ) (h₁ h₂ : Bihomogeneous (AnalyticGerm2 p₀) 1 1)
    (hh₁ : SatisfiesGluingId5Num v₁ v₂ A Λ c₁ c₂ p₀ 1 h₁)
    (hh₂ : SatisfiesGluingId5Num v₁ v₂ A Λ c₁ c₂ p₀ 1 h₂)
    (hdet_eval : germEval p₀
      (MvPolynomial.eval (fun i ↦ algebraMap ℂ (AnalyticGerm2 p₀) (P₁ i)) h₁.1 *
        MvPolynomial.eval (fun i ↦ algebraMap ℂ (AnalyticGerm2 p₀) (P₂ i)) h₂.1 -
      MvPolynomial.eval (fun i ↦ algebraMap ℂ (AnalyticGerm2 p₀) (P₂ i)) h₁.1 *
        MvPolynomial.eval (fun i ↦ algebraMap ℂ (AnalyticGerm2 p₀) (P₁ i)) h₂.1) ≠ 0)
    (lam : MeromorphicGammaRing v₁ v₂ f A hf1 hf0) (M' : MatrixDiffOp2 p₀)
    (hM' : matrixRingOpMulVec M'
        ![mkBA (f₁ := f₁) (f₂ := f₂) hf0 1 h₁, mkBA (f₁ := f₁) (f₂ := f₂) hf0 1 h₂] =
      fun i ↦ lam •
        ![mkBA (f₁ := f₁) (f₂ := f₂) hf0 1 h₁, mkBA (f₁ := f₁) (f₂ := f₂) hf0 1 h₂] i) :
    M' = baEigenOpMatrix hp hA hf1 hf0 hf_nz Λ c₁ c₂ hf₁_eq4 hf₂_eq4 P₁ P₂ hP₁ hP₂
      hfP₁ hfP₂ hf₁P₁ hf₁P₂ hf₂P₁ hf₂P₂ hInter p₀ h₁ h₂ hh₁ hh₂ hdet_eval lam := by
  let ψ₁ := mkBA (f₁ := f₁) (f₂ := f₂) hf0 1 h₁
  let ψ₂ := mkBA (f₁ := f₁) (f₂ := f₂) hf0 1 h₂
  let hψ₁ : ψ₁ ∈ baModule v₁ v₂ f f₁ f₂ hf1 hf0 Λ c₁ c₂ hf₁_eq4 hf₂_eq4 p₀ :=
    mem_baModule_iff.mpr ⟨1, le_rfl, mem_baFiltrationSubmodule_iff.mpr ⟨h₁, hh₁, rfl⟩⟩
  let hψ₂ : ψ₂ ∈ baModule v₁ v₂ f f₁ f₂ hf1 hf0 Λ c₁ c₂ hf₁_eq4 hf₂_eq4 p₀ :=
    mem_baModule_iff.mpr ⟨1, le_rfl, mem_baFiltrationSubmodule_iff.mpr ⟨h₂, hh₂, rfl⟩⟩
  let hex₁ := unique_diffOp2_rep_of_mem_baModule hp hA hf1 hf0 hf_nz Λ c₁ c₂
    hf₁_eq4 hf₂_eq4 P₁ P₂ hP₁ hP₂ hfP₁ hfP₂ hf₁P₁ hf₁P₂ hf₂P₁ hf₂P₂ hInter
    p₀ h₁ h₂ hh₁ hh₂ hdet_eval (gamma_smul_mem_baModule lam hψ₁)
  let hex₂ := unique_diffOp2_rep_of_mem_baModule hp hA hf1 hf0 hf_nz Λ c₁ c₂
    hf₁_eq4 hf₂_eq4 P₁ P₂ hP₁ hP₂ hfP₁ hfP₂ hf₁P₁ hf₁P₂ hf₂P₁ hf₂P₂ hInter
    p₀ h₁ h₂ hh₁ hh₂ hdet_eval (gamma_smul_mem_baModule lam hψ₂)
  have hrow0 : (M' 0 0, M' 0 1) = Classical.choose hex₁ :=
    (Classical.choose_spec hex₁).2 (M' 0 0, M' 0 1) (by
      simpa [matrixRingOpMulVec_apply, Fin.sum_univ_two] using congrFun hM' 0)
  have hrow1 : (M' 1 0, M' 1 1) = Classical.choose hex₂ :=
    (Classical.choose_spec hex₂).2 (M' 1 0, M' 1 1) (by
      simpa [matrixRingOpMulVec_apply, Fin.sum_univ_two] using congrFun hM' 1)
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j
  · exact congrArg Prod.fst hrow0
  · exact congrArg Prod.snd hrow0
  · exact congrArg Prod.fst hrow1
  · exact congrArg Prod.snd hrow1

/-- Canonical `ℂ`-algebra homomorphism `D : A_f →ₐ[ℂ] MatrixDiffOp2 p₀` attached to any
admissible Baker–Akhiezer basis `(ψ₁, ψ₂)` with `germEval p₀ det ≠ 0`. -/
def baEigenOpAlgHom {v₁ v₂ : Fin 2 → ℂ}
    (hp : v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0 ≠ 0) {f f₁ f₂ : Bihomogeneous ℂ 1 1} {A : ℂ}
    (hA : A ≠ 0) (hf1 : SatisfiesGluingId1 v₁ v₂ f A) (hf0 : f.1 ≠ 0)
    (hf_nz : ∃ t₁ t₂ : ℂ, MvPolynomial.eval ![t₁, t₂, v₂ 0, v₂ 1] f.1 ≠ 0)
    (Λ c₁ c₂ : ℂ) (hf₁_eq4 : SatisfiesSectionEq4 v₁ v₂ f A f₁ c₁)
    (hf₂_eq4 : SatisfiesSectionEq4 v₁ v₂ f A f₂ c₂)
    (P₁ P₂ : Fin 4 → ℂ)
    (hP₁ : (P₁ 0 ≠ 0 ∨ P₁ 1 ≠ 0) ∧ (P₁ 2 ≠ 0 ∨ P₁ 3 ≠ 0))
    (hP₂ : (P₂ 0 ≠ 0 ∨ P₂ 1 ≠ 0) ∧ (P₂ 2 ≠ 0 ∨ P₂ 3 ≠ 0))
    (hfP₁ : MvPolynomial.eval P₁ f.1 = 0) (hfP₂ : MvPolynomial.eval P₂ f.1 = 0)
    (hf₁P₁ : MvPolynomial.eval P₁ f₁.1 = 0) (hf₁P₂ : MvPolynomial.eval P₂ f₁.1 = 0)
    (hf₂P₁ : MvPolynomial.eval P₁ f₂.1 ≠ 0) (hf₂P₂ : MvPolynomial.eval P₂ f₂.1 ≠ 0)
    (hInter : ∀ t : Fin 4 → ℂ, (t 0 ≠ 0 ∨ t 1 ≠ 0) → (t 2 ≠ 0 ∨ t 3 ≠ 0) →
      MvPolynomial.eval t f.1 = 0 → MvPolynomial.eval t f₁.1 = 0 →
      (t 0 * P₁ 1 = t 1 * P₁ 0 ∧ t 2 * P₁ 3 = t 3 * P₁ 2) ∨
        (t 0 * P₂ 1 = t 1 * P₂ 0 ∧ t 2 * P₂ 3 = t 3 * P₂ 2))
    (p₀ : ℂ × ℂ) (h₁ h₂ : Bihomogeneous (AnalyticGerm2 p₀) 1 1)
    (hh₁ : SatisfiesGluingId5Num v₁ v₂ A Λ c₁ c₂ p₀ 1 h₁)
    (hh₂ : SatisfiesGluingId5Num v₁ v₂ A Λ c₁ c₂ p₀ 1 h₂)
    (hdet_eval : germEval p₀
      (MvPolynomial.eval (fun i ↦ algebraMap ℂ (AnalyticGerm2 p₀) (P₁ i)) h₁.1 *
        MvPolynomial.eval (fun i ↦ algebraMap ℂ (AnalyticGerm2 p₀) (P₂ i)) h₂.1 -
      MvPolynomial.eval (fun i ↦ algebraMap ℂ (AnalyticGerm2 p₀) (P₂ i)) h₁.1 *
        MvPolynomial.eval (fun i ↦ algebraMap ℂ (AnalyticGerm2 p₀) (P₁ i)) h₂.1) ≠ 0) :
    MeromorphicGammaRing v₁ v₂ f A hf1 hf0 →ₐ[ℂ] MatrixDiffOp2 p₀ :=
  let ψ := ![mkBA (f₁ := f₁) (f₂ := f₂) hf0 1 h₁, mkBA (f₁ := f₁) (f₂ := f₂) hf0 1 h₂]
  let hcomm : ∀ (lam : MeromorphicGammaRing v₁ v₂ f A hf1 hf0) (d : DiffOp2 p₀)
      (φ : BakerAkhiezerAmbient p₀ f f₁ f₂ hf0), d • (lam • φ) = lam • (d • φ) :=
    fun lam d φ ↦ gamma_smul_diffOp2_comm hf1 hf0 p₀ lam d φ
  let D := baEigenOpMatrix hp hA hf1 hf0 hf_nz Λ c₁ c₂ hf₁_eq4 hf₂_eq4 P₁ P₂ hP₁ hP₂
    hfP₁ hfP₂ hf₁P₁ hf₁P₂ hf₂P₁ hf₂P₂ hInter p₀ h₁ h₂ hh₁ hh₂ hdet_eval
  let rh := ringHomOfUniqueMatrixEigen hcomm ψ D
    (baEigenOpMatrix_mulVec hp hA hf1 hf0 hf_nz Λ c₁ c₂ hf₁_eq4 hf₂_eq4 P₁ P₂ hP₁ hP₂
      hfP₁ hfP₂ hf₁P₁ hf₁P₂ hf₂P₁ hf₂P₂ hInter p₀ h₁ h₂ hh₁ hh₂ hdet_eval)
    (baEigenOpMatrix_unique hp hA hf1 hf0 hf_nz Λ c₁ c₂ hf₁_eq4 hf₂_eq4 P₁ P₂ hP₁ hP₂
      hfP₁ hfP₂ hf₁P₁ hf₁P₂ hf₂P₁ hf₂P₂ hInter p₀ h₁ h₂ hh₁ hh₂ hdet_eval)
  { rh with
    commutes' := fun c ↦ by
      change rh (algebraMap ℂ (MeromorphicGammaRing v₁ v₂ f A hf1 hf0) c) =
        algebraMap ℂ (MatrixDiffOp2 p₀) c
      dsimp only [rh]
      rw [ringHomOfUniqueMatrixEigen_apply]
      refine (baEigenOpMatrix_unique hp hA hf1 hf0 hf_nz Λ c₁ c₂ hf₁_eq4 hf₂_eq4 P₁ P₂ hP₁ hP₂
        hfP₁ hfP₂ hf₁P₁ hf₁P₂ hf₂P₁ hf₂P₂ hInter p₀ h₁ h₂ hh₁ hh₂ hdet_eval
        (algebraMap ℂ (MeromorphicGammaRing v₁ v₂ f A hf1 hf0) c)
        (algebraMap ℂ (MatrixDiffOp2 p₀) c) ?_).symm
      have hc_diff : c • (1 : DiffOp2 p₀) =
          DiffOp2.ofGerm p₀ (algebraMap ℂ (AnalyticGerm2 p₀) c) := by
        apply DiffOp2.eq_of_toEnd_apply_eq p₀
        intro φ
        rw [← Algebra.algebraMap_eq_smul_one, AlgHom.commutes, Module.algebraMap_end_apply,
          DiffOp2.toEnd_ofGerm, Algebra.smul_def]
      have hc_gamma : algebraMap ℂ (MeromorphicGammaRing v₁ v₂ f A hf1 hf0) c =
          MeromorphicGammaRing.mk hf1 hf0 0
            (c • ⟨1, mem_bihomogeneousSubmodule_iff.mpr isBihomogeneous_one⟩)
            (satisfiesGluingIdN_iff.mpr fun _ _ ↦ by simp [MvPolynomial.smul_eq_C_mul]) := by
        rw [Algebra.algebraMap_eq_smul_one, ← MeromorphicGammaRing.mk_one hf1 hf0,
          MeromorphicGammaRing.mk_smul]
      have hsmul_ba : ∀ (φ : BakerAkhiezerAmbient p₀ f f₁ f₂ hf0),
          (c • (1 : DiffOp2 p₀)) • φ =
            (algebraMap ℂ (MeromorphicGammaRing v₁ v₂ f A hf1 hf0) c) • φ := by
        intro φ
        rw [hc_diff, ofGerm_smul_ba, ← sub_eq_zero]
        refine eq_zero_of_forall_evalBA_eq_zero p₀ hf0 _ fun P hfP ↦ ?_
        obtain ⟨z₁, w₁, z₂, w₂, rfl⟩ : ∃ z₁ w₁ z₂ w₂, P = ![z₁, w₁, z₂, w₂] :=
          ⟨P 0, P 1, P 2, P 3, by ext i; fin_cases i <;> rfl⟩
        rw [map_sub, LinearMap.map_smul, hc_gamma, evalBA_smul_gamma,
          MeromorphicGammaRing.evalAt_mk]
        simp only [Submodule.coe_smul_of_tower, mul_one, pow_zero, div_one, smul_eq_mul,
          Algebra.smul_def]
        change algebraMap ℂ (AnalyticGerm2 p₀) c *
            evalBA p₀ hf0 ![z₁, w₁, z₂, w₂] hfP φ -
          algebraMap ℂ (AnalyticGerm2 p₀) (MvPolynomial.eval ![z₁, w₁, z₂, w₂]
            (MvPolynomial.C c)) *
            evalBA p₀ hf0 ![z₁, w₁, z₂, w₂] hfP φ = 0
        rw [MvPolynomial.eval_C, sub_self]
      have hdiag : (algebraMap ℂ (MatrixDiffOp2 p₀) c) =
          Matrix.diagonal (fun _ ↦ c • (1 : DiffOp2 p₀)) := by
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [Algebra.algebraMap_eq_smul_one]
      ext i
      rw [matrixRingOpMulVec_apply, hdiag, Fin.sum_univ_two]
      fin_cases i
      · change Matrix.diagonal (fun _ ↦ c • (1 : DiffOp2 p₀)) 0 0 • _ +
            Matrix.diagonal (fun _ ↦ c • (1 : DiffOp2 p₀)) 0 1 • _ = _
        rw [Matrix.diagonal_apply_eq,
          Matrix.diagonal_apply_ne (fun _ ↦ c • (1 : DiffOp2 p₀)) (by decide : (0 : Fin 2) ≠ 1),
          zero_smul, add_zero]
        exact hsmul_ba _
      · change Matrix.diagonal (fun _ ↦ c • (1 : DiffOp2 p₀)) 1 0 • _ +
            Matrix.diagonal (fun _ ↦ c • (1 : DiffOp2 p₀)) 1 1 • _ = _
        rw [Matrix.diagonal_apply_ne (fun _ ↦ c • (1 : DiffOp2 p₀)) (by decide : (1 : Fin 2) ≠ 0),
          Matrix.diagonal_apply_eq, zero_smul, zero_add]
        exact hsmul_ba _ }

private lemma baEigenOpAlgHom_apply {v₁ v₂ : Fin 2 → ℂ}
    (hp : v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0 ≠ 0) {f f₁ f₂ : Bihomogeneous ℂ 1 1} {A : ℂ}
    (hA : A ≠ 0) (hf1 : SatisfiesGluingId1 v₁ v₂ f A) (hf0 : f.1 ≠ 0)
    (hf_nz : ∃ t₁ t₂ : ℂ, MvPolynomial.eval ![t₁, t₂, v₂ 0, v₂ 1] f.1 ≠ 0)
    (Λ c₁ c₂ : ℂ) (hf₁_eq4 : SatisfiesSectionEq4 v₁ v₂ f A f₁ c₁)
    (hf₂_eq4 : SatisfiesSectionEq4 v₁ v₂ f A f₂ c₂)
    (P₁ P₂ : Fin 4 → ℂ)
    (hP₁ : (P₁ 0 ≠ 0 ∨ P₁ 1 ≠ 0) ∧ (P₁ 2 ≠ 0 ∨ P₁ 3 ≠ 0))
    (hP₂ : (P₂ 0 ≠ 0 ∨ P₂ 1 ≠ 0) ∧ (P₂ 2 ≠ 0 ∨ P₂ 3 ≠ 0))
    (hfP₁ : MvPolynomial.eval P₁ f.1 = 0) (hfP₂ : MvPolynomial.eval P₂ f.1 = 0)
    (hf₁P₁ : MvPolynomial.eval P₁ f₁.1 = 0) (hf₁P₂ : MvPolynomial.eval P₂ f₁.1 = 0)
    (hf₂P₁ : MvPolynomial.eval P₁ f₂.1 ≠ 0) (hf₂P₂ : MvPolynomial.eval P₂ f₂.1 ≠ 0)
    (hInter : ∀ t : Fin 4 → ℂ, (t 0 ≠ 0 ∨ t 1 ≠ 0) → (t 2 ≠ 0 ∨ t 3 ≠ 0) →
      MvPolynomial.eval t f.1 = 0 → MvPolynomial.eval t f₁.1 = 0 →
      (t 0 * P₁ 1 = t 1 * P₁ 0 ∧ t 2 * P₁ 3 = t 3 * P₁ 2) ∨
        (t 0 * P₂ 1 = t 1 * P₂ 0 ∧ t 2 * P₂ 3 = t 3 * P₂ 2))
    (p₀ : ℂ × ℂ) (h₁ h₂ : Bihomogeneous (AnalyticGerm2 p₀) 1 1)
    (hh₁ : SatisfiesGluingId5Num v₁ v₂ A Λ c₁ c₂ p₀ 1 h₁)
    (hh₂ : SatisfiesGluingId5Num v₁ v₂ A Λ c₁ c₂ p₀ 1 h₂)
    (hdet_eval : germEval p₀
      (MvPolynomial.eval (fun i ↦ algebraMap ℂ (AnalyticGerm2 p₀) (P₁ i)) h₁.1 *
        MvPolynomial.eval (fun i ↦ algebraMap ℂ (AnalyticGerm2 p₀) (P₂ i)) h₂.1 -
      MvPolynomial.eval (fun i ↦ algebraMap ℂ (AnalyticGerm2 p₀) (P₂ i)) h₁.1 *
        MvPolynomial.eval (fun i ↦ algebraMap ℂ (AnalyticGerm2 p₀) (P₁ i)) h₂.1) ≠ 0)
    (lam : MeromorphicGammaRing v₁ v₂ f A hf1 hf0) :
    baEigenOpAlgHom hp hA hf1 hf0 hf_nz Λ c₁ c₂ hf₁_eq4 hf₂_eq4 P₁ P₂ hP₁ hP₂
        hfP₁ hfP₂ hf₁P₁ hf₁P₂ hf₂P₁ hf₂P₂ hInter p₀ h₁ h₂ hh₁ hh₂ hdet_eval lam =
      baEigenOpMatrix hp hA hf1 hf0 hf_nz Λ c₁ c₂ hf₁_eq4 hf₂_eq4 P₁ P₂ hP₁ hP₂
        hfP₁ hfP₂ hf₁P₁ hf₁P₂ hf₂P₁ hf₂P₂ hInter p₀ h₁ h₂ hh₁ hh₂ hdet_eval lam :=
  ringHomOfUniqueMatrixEigen_apply ..

/-- Eigenvalue equation `D(λ) *ᵥ ψ = λ • ψ` for `baEigenOpAlgHom`. -/
theorem baEigenOpAlgHom_mulVec {v₁ v₂ : Fin 2 → ℂ}
    (hp : v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0 ≠ 0) {f f₁ f₂ : Bihomogeneous ℂ 1 1} {A : ℂ}
    (hA : A ≠ 0) (hf1 : SatisfiesGluingId1 v₁ v₂ f A) (hf0 : f.1 ≠ 0)
    (hf_nz : ∃ t₁ t₂ : ℂ, MvPolynomial.eval ![t₁, t₂, v₂ 0, v₂ 1] f.1 ≠ 0)
    (Λ c₁ c₂ : ℂ) (hf₁_eq4 : SatisfiesSectionEq4 v₁ v₂ f A f₁ c₁)
    (hf₂_eq4 : SatisfiesSectionEq4 v₁ v₂ f A f₂ c₂)
    (P₁ P₂ : Fin 4 → ℂ)
    (hP₁ : (P₁ 0 ≠ 0 ∨ P₁ 1 ≠ 0) ∧ (P₁ 2 ≠ 0 ∨ P₁ 3 ≠ 0))
    (hP₂ : (P₂ 0 ≠ 0 ∨ P₂ 1 ≠ 0) ∧ (P₂ 2 ≠ 0 ∨ P₂ 3 ≠ 0))
    (hfP₁ : MvPolynomial.eval P₁ f.1 = 0) (hfP₂ : MvPolynomial.eval P₂ f.1 = 0)
    (hf₁P₁ : MvPolynomial.eval P₁ f₁.1 = 0) (hf₁P₂ : MvPolynomial.eval P₂ f₁.1 = 0)
    (hf₂P₁ : MvPolynomial.eval P₁ f₂.1 ≠ 0) (hf₂P₂ : MvPolynomial.eval P₂ f₂.1 ≠ 0)
    (hInter : ∀ t : Fin 4 → ℂ, (t 0 ≠ 0 ∨ t 1 ≠ 0) → (t 2 ≠ 0 ∨ t 3 ≠ 0) →
      MvPolynomial.eval t f.1 = 0 → MvPolynomial.eval t f₁.1 = 0 →
      (t 0 * P₁ 1 = t 1 * P₁ 0 ∧ t 2 * P₁ 3 = t 3 * P₁ 2) ∨
        (t 0 * P₂ 1 = t 1 * P₂ 0 ∧ t 2 * P₂ 3 = t 3 * P₂ 2))
    (p₀ : ℂ × ℂ) (h₁ h₂ : Bihomogeneous (AnalyticGerm2 p₀) 1 1)
    (hh₁ : SatisfiesGluingId5Num v₁ v₂ A Λ c₁ c₂ p₀ 1 h₁)
    (hh₂ : SatisfiesGluingId5Num v₁ v₂ A Λ c₁ c₂ p₀ 1 h₂)
    (hdet_eval : germEval p₀
      (MvPolynomial.eval (fun i ↦ algebraMap ℂ (AnalyticGerm2 p₀) (P₁ i)) h₁.1 *
        MvPolynomial.eval (fun i ↦ algebraMap ℂ (AnalyticGerm2 p₀) (P₂ i)) h₂.1 -
      MvPolynomial.eval (fun i ↦ algebraMap ℂ (AnalyticGerm2 p₀) (P₂ i)) h₁.1 *
        MvPolynomial.eval (fun i ↦ algebraMap ℂ (AnalyticGerm2 p₀) (P₁ i)) h₂.1) ≠ 0)
    (lam : MeromorphicGammaRing v₁ v₂ f A hf1 hf0) :
    matrixRingOpMulVec
        (baEigenOpAlgHom hp hA hf1 hf0 hf_nz Λ c₁ c₂ hf₁_eq4 hf₂_eq4 P₁ P₂ hP₁ hP₂
          hfP₁ hfP₂ hf₁P₁ hf₁P₂ hf₂P₁ hf₂P₂ hInter p₀ h₁ h₂ hh₁ hh₂ hdet_eval lam)
        ![mkBA (f₁ := f₁) (f₂ := f₂) hf0 1 h₁, mkBA (f₁ := f₁) (f₂ := f₂) hf0 1 h₂] =
      fun i ↦ lam •
        ![mkBA (f₁ := f₁) (f₂ := f₂) hf0 1 h₁, mkBA (f₁ := f₁) (f₂ := f₂) hf0 1 h₂] i := by
  rw [baEigenOpAlgHom_apply]
  exact baEigenOpMatrix_mulVec hp hA hf1 hf0 hf_nz Λ c₁ c₂ hf₁_eq4 hf₂_eq4 P₁ P₂ hP₁ hP₂
    hfP₁ hfP₂ hf₁P₁ hf₁P₂ hf₂P₁ hf₂P₂ hInter p₀ h₁ h₂ hh₁ hh₂ hdet_eval lam

/-- Uniqueness of the matrix differential operator solving `M' *ᵥ ψ = λ • ψ`. -/
theorem baEigenOpAlgHom_unique {v₁ v₂ : Fin 2 → ℂ}
    (hp : v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0 ≠ 0) {f f₁ f₂ : Bihomogeneous ℂ 1 1} {A : ℂ}
    (hA : A ≠ 0) (hf1 : SatisfiesGluingId1 v₁ v₂ f A) (hf0 : f.1 ≠ 0)
    (hf_nz : ∃ t₁ t₂ : ℂ, MvPolynomial.eval ![t₁, t₂, v₂ 0, v₂ 1] f.1 ≠ 0)
    (Λ c₁ c₂ : ℂ) (hf₁_eq4 : SatisfiesSectionEq4 v₁ v₂ f A f₁ c₁)
    (hf₂_eq4 : SatisfiesSectionEq4 v₁ v₂ f A f₂ c₂)
    (P₁ P₂ : Fin 4 → ℂ)
    (hP₁ : (P₁ 0 ≠ 0 ∨ P₁ 1 ≠ 0) ∧ (P₁ 2 ≠ 0 ∨ P₁ 3 ≠ 0))
    (hP₂ : (P₂ 0 ≠ 0 ∨ P₂ 1 ≠ 0) ∧ (P₂ 2 ≠ 0 ∨ P₂ 3 ≠ 0))
    (hfP₁ : MvPolynomial.eval P₁ f.1 = 0) (hfP₂ : MvPolynomial.eval P₂ f.1 = 0)
    (hf₁P₁ : MvPolynomial.eval P₁ f₁.1 = 0) (hf₁P₂ : MvPolynomial.eval P₂ f₁.1 = 0)
    (hf₂P₁ : MvPolynomial.eval P₁ f₂.1 ≠ 0) (hf₂P₂ : MvPolynomial.eval P₂ f₂.1 ≠ 0)
    (hInter : ∀ t : Fin 4 → ℂ, (t 0 ≠ 0 ∨ t 1 ≠ 0) → (t 2 ≠ 0 ∨ t 3 ≠ 0) →
      MvPolynomial.eval t f.1 = 0 → MvPolynomial.eval t f₁.1 = 0 →
      (t 0 * P₁ 1 = t 1 * P₁ 0 ∧ t 2 * P₁ 3 = t 3 * P₁ 2) ∨
        (t 0 * P₂ 1 = t 1 * P₂ 0 ∧ t 2 * P₂ 3 = t 3 * P₂ 2))
    (p₀ : ℂ × ℂ) (h₁ h₂ : Bihomogeneous (AnalyticGerm2 p₀) 1 1)
    (hh₁ : SatisfiesGluingId5Num v₁ v₂ A Λ c₁ c₂ p₀ 1 h₁)
    (hh₂ : SatisfiesGluingId5Num v₁ v₂ A Λ c₁ c₂ p₀ 1 h₂)
    (hdet_eval : germEval p₀
      (MvPolynomial.eval (fun i ↦ algebraMap ℂ (AnalyticGerm2 p₀) (P₁ i)) h₁.1 *
        MvPolynomial.eval (fun i ↦ algebraMap ℂ (AnalyticGerm2 p₀) (P₂ i)) h₂.1 -
      MvPolynomial.eval (fun i ↦ algebraMap ℂ (AnalyticGerm2 p₀) (P₂ i)) h₁.1 *
        MvPolynomial.eval (fun i ↦ algebraMap ℂ (AnalyticGerm2 p₀) (P₁ i)) h₂.1) ≠ 0)
    (lam : MeromorphicGammaRing v₁ v₂ f A hf1 hf0) (M' : MatrixDiffOp2 p₀)
    (hM' : matrixRingOpMulVec M'
        ![mkBA (f₁ := f₁) (f₂ := f₂) hf0 1 h₁, mkBA (f₁ := f₁) (f₂ := f₂) hf0 1 h₂] =
      fun i ↦ lam •
        ![mkBA (f₁ := f₁) (f₂ := f₂) hf0 1 h₁, mkBA (f₁ := f₁) (f₂ := f₂) hf0 1 h₂] i) :
    M' = baEigenOpAlgHom hp hA hf1 hf0 hf_nz Λ c₁ c₂ hf₁_eq4 hf₂_eq4 P₁ P₂ hP₁ hP₂
      hfP₁ hfP₂ hf₁P₁ hf₁P₂ hf₂P₁ hf₂P₂ hInter p₀ h₁ h₂ hh₁ hh₂ hdet_eval lam := by
  rw [baEigenOpAlgHom_apply]
  exact baEigenOpMatrix_unique hp hA hf1 hf0 hf_nz Λ c₁ c₂ hf₁_eq4 hf₂_eq4 P₁ P₂ hP₁ hP₂
    hfP₁ hfP₂ hf₁P₁ hf₁P₂ hf₂P₁ hf₂P₂ hInter p₀ h₁ h₂ hh₁ hh₂ hdet_eval lam M' hM'

/-- Injectivity of `baEigenOpAlgHom`. -/
theorem baEigenOpAlgHom_injective {v₁ v₂ : Fin 2 → ℂ}
    (hp : v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0 ≠ 0) {f f₁ f₂ : Bihomogeneous ℂ 1 1} {A : ℂ}
    (hA : A ≠ 0) (hf1 : SatisfiesGluingId1 v₁ v₂ f A) (hf0 : f.1 ≠ 0)
    (hf_nz : ∃ t₁ t₂ : ℂ, MvPolynomial.eval ![t₁, t₂, v₂ 0, v₂ 1] f.1 ≠ 0)
    (Λ c₁ c₂ : ℂ) (hf₁_eq4 : SatisfiesSectionEq4 v₁ v₂ f A f₁ c₁)
    (hf₂_eq4 : SatisfiesSectionEq4 v₁ v₂ f A f₂ c₂)
    (P₁ P₂ : Fin 4 → ℂ)
    (hP₁ : (P₁ 0 ≠ 0 ∨ P₁ 1 ≠ 0) ∧ (P₁ 2 ≠ 0 ∨ P₁ 3 ≠ 0))
    (hP₂ : (P₂ 0 ≠ 0 ∨ P₂ 1 ≠ 0) ∧ (P₂ 2 ≠ 0 ∨ P₂ 3 ≠ 0))
    (hfP₁ : MvPolynomial.eval P₁ f.1 = 0) (hfP₂ : MvPolynomial.eval P₂ f.1 = 0)
    (hf₁P₁ : MvPolynomial.eval P₁ f₁.1 = 0) (hf₁P₂ : MvPolynomial.eval P₂ f₁.1 = 0)
    (hf₂P₁ : MvPolynomial.eval P₁ f₂.1 ≠ 0) (hf₂P₂ : MvPolynomial.eval P₂ f₂.1 ≠ 0)
    (hInter : ∀ t : Fin 4 → ℂ, (t 0 ≠ 0 ∨ t 1 ≠ 0) → (t 2 ≠ 0 ∨ t 3 ≠ 0) →
      MvPolynomial.eval t f.1 = 0 → MvPolynomial.eval t f₁.1 = 0 →
      (t 0 * P₁ 1 = t 1 * P₁ 0 ∧ t 2 * P₁ 3 = t 3 * P₁ 2) ∨
        (t 0 * P₂ 1 = t 1 * P₂ 0 ∧ t 2 * P₂ 3 = t 3 * P₂ 2))
    (p₀ : ℂ × ℂ) (h₁ h₂ : Bihomogeneous (AnalyticGerm2 p₀) 1 1)
    (hh₁ : SatisfiesGluingId5Num v₁ v₂ A Λ c₁ c₂ p₀ 1 h₁)
    (hh₂ : SatisfiesGluingId5Num v₁ v₂ A Λ c₁ c₂ p₀ 1 h₂)
    (hdet_eval : germEval p₀
      (MvPolynomial.eval (fun i ↦ algebraMap ℂ (AnalyticGerm2 p₀) (P₁ i)) h₁.1 *
        MvPolynomial.eval (fun i ↦ algebraMap ℂ (AnalyticGerm2 p₀) (P₂ i)) h₂.1 -
      MvPolynomial.eval (fun i ↦ algebraMap ℂ (AnalyticGerm2 p₀) (P₂ i)) h₁.1 *
        MvPolynomial.eval (fun i ↦ algebraMap ℂ (AnalyticGerm2 p₀) (P₁ i)) h₂.1) ≠ 0) :
    Function.Injective (baEigenOpAlgHom hp hA hf1 hf0 hf_nz Λ c₁ c₂ hf₁_eq4 hf₂_eq4 P₁ P₂
      hP₁ hP₂ hfP₁ hfP₂ hf₁P₁ hf₁P₂ hf₂P₁ hf₂P₂ hInter p₀ h₁ h₂ hh₁ hh₂ hdet_eval) := by
  rw [injective_iff_map_eq_zero]
  intro lam hlam
  have hmul := congrFun (baEigenOpAlgHom_mulVec hp hA hf1 hf0 hf_nz Λ c₁ c₂ hf₁_eq4 hf₂_eq4
    P₁ P₂ hP₁ hP₂ hfP₁ hfP₂ hf₁P₁ hf₁P₂ hf₂P₁ hf₂P₂ hInter p₀ h₁ h₂ hh₁ hh₂ hdet_eval lam) 0
  rw [hlam, matrixRingOpMulVec_apply] at hmul
  simp only [Matrix.zero_apply, zero_smul, Finset.sum_const_zero, Matrix.cons_val_zero] at hmul
  obtain ⟨n, g, hg, rfl⟩ := MeromorphicGammaRing.exists_rep lam
  have hh₁_ne : h₁.1 ≠ 0 := by
    intro h0
    apply hdet_eval
    simp [h0]
  have hprod0 : (bihomOfComplex p₀ f).1 * (bihomOfComplex p₀ g).1 * h₁.1 = 0 := by
    refine eq_zero_of_eval_algebraMap_eq_zero (algebraMap_analyticGerm2_injective p₀) _ fun P ↦ ?_
    obtain ⟨z₁, w₁, z₂, w₂, rfl⟩ : ∃ z₁ w₁ z₂ w₂, P = ![z₁, w₁, z₂, w₂] :=
      ⟨P 0, P 1, P 2, P 3, by ext i; fin_cases i <;> rfl⟩
    simp only [map_mul, eval_bihomOfComplex]
    by_cases hfz : MvPolynomial.eval ![z₁, w₁, z₂, w₂] f.1 = 0
    · simp [hfz]
    · have hev := congrArg (evalBA p₀ hf0 ![z₁, w₁, z₂, w₂] hfz) hmul.symm
      rw [map_zero, evalBA_smul_gamma, evalBA_mk, MeromorphicGammaRing.evalAt_mk] at hev
      have hev' : (algebraMap ℂ (AnalyticGerm2 p₀)
            (MvPolynomial.eval ![z₁, w₁, z₂, w₂] g.1 /
              MvPolynomial.eval ![z₁, w₁, z₂, w₂] f.1 ^ n) *
            (algebraMap ℂ (AnalyticGerm2 p₀) ((MvPolynomial.eval ![z₁, w₁, z₂, w₂] f.1)⁻¹ ^ 1) *
              MvPolynomial.eval (fun i ↦ algebraMap ℂ (AnalyticGerm2 p₀) (![z₁, w₁, z₂, w₂] i))
                h₁.1)) *
          expGerm p₀
            (MvPolynomial.eval ![z₁, w₁, z₂, w₂] f₁.1 / MvPolynomial.eval ![z₁, w₁, z₂, w₂] f.1)
            (MvPolynomial.eval ![z₁, w₁, z₂, w₂] f₂.1 / MvPolynomial.eval ![z₁, w₁, z₂, w₂] f.1) =
          0 := by
        simpa only [Algebra.smul_def, mul_assoc] using hev
      have h1 := (isUnit_expGerm p₀ _ _).mul_left_eq_zero.mp hev'
      have h2 := congrArg (algebraMap ℂ (AnalyticGerm2 p₀)
        (MvPolynomial.eval ![z₁, w₁, z₂, w₂] f.1 ^ (n + 2)) * ·) h1
      rw [mul_zero] at h2
      have hsc :
          algebraMap ℂ (AnalyticGerm2 p₀) (MvPolynomial.eval ![z₁, w₁, z₂, w₂] f.1 ^ (n + 2)) *
            (algebraMap ℂ (AnalyticGerm2 p₀)
              (MvPolynomial.eval ![z₁, w₁, z₂, w₂] g.1 /
                MvPolynomial.eval ![z₁, w₁, z₂, w₂] f.1 ^ n) *
              (algebraMap ℂ (AnalyticGerm2 p₀) ((MvPolynomial.eval ![z₁, w₁, z₂, w₂] f.1)⁻¹ ^ 1) *
                MvPolynomial.eval (fun i ↦ algebraMap ℂ (AnalyticGerm2 p₀) (![z₁, w₁, z₂, w₂] i))
                  h₁.1)) =
            algebraMap ℂ (AnalyticGerm2 p₀) (MvPolynomial.eval ![z₁, w₁, z₂, w₂] f.1) *
              algebraMap ℂ (AnalyticGerm2 p₀) (MvPolynomial.eval ![z₁, w₁, z₂, w₂] g.1) *
              MvPolynomial.eval (fun i ↦ algebraMap ℂ (AnalyticGerm2 p₀) (![z₁, w₁, z₂, w₂] i))
                h₁.1 := by
        have hcf : MvPolynomial.eval ![z₁, w₁, z₂, w₂] f.1 ^ (n + 2) *
            ((MvPolynomial.eval ![z₁, w₁, z₂, w₂] g.1 /
                MvPolynomial.eval ![z₁, w₁, z₂, w₂] f.1 ^ n) *
              (MvPolynomial.eval ![z₁, w₁, z₂, w₂] f.1)⁻¹ ^ 1) =
            MvPolynomial.eval ![z₁, w₁, z₂, w₂] f.1 *
              MvPolynomial.eval ![z₁, w₁, z₂, w₂] g.1 := by
          field_simp [hfz]
          rw [pow_add]
          ring
        calc _ = (algebraMap ℂ (AnalyticGerm2 p₀)
              (MvPolynomial.eval ![z₁, w₁, z₂, w₂] f.1 ^ (n + 2)) *
            algebraMap ℂ (AnalyticGerm2 p₀)
              (MvPolynomial.eval ![z₁, w₁, z₂, w₂] g.1 /
                MvPolynomial.eval ![z₁, w₁, z₂, w₂] f.1 ^ n) *
            algebraMap ℂ (AnalyticGerm2 p₀) ((MvPolynomial.eval ![z₁, w₁, z₂, w₂] f.1)⁻¹ ^ 1)) *
              MvPolynomial.eval (fun i ↦ algebraMap ℂ (AnalyticGerm2 p₀) (![z₁, w₁, z₂, w₂] i))
                h₁.1 := by ring
          _ = algebraMap ℂ (AnalyticGerm2 p₀)
              (MvPolynomial.eval ![z₁, w₁, z₂, w₂] f.1 ^ (n + 2) *
                ((MvPolynomial.eval ![z₁, w₁, z₂, w₂] g.1 /
                  MvPolynomial.eval ![z₁, w₁, z₂, w₂] f.1 ^ n) *
                (MvPolynomial.eval ![z₁, w₁, z₂, w₂] f.1)⁻¹ ^ 1)) *
              MvPolynomial.eval (fun i ↦ algebraMap ℂ (AnalyticGerm2 p₀) (![z₁, w₁, z₂, w₂] i))
                h₁.1 := by simp only [map_mul, mul_assoc]
          _ = _ := by rw [hcf, map_mul]
      exact hsc.symm.trans h2
  have hg_zero : g.1 = 0 := by
    have hfg0 : (bihomOfComplex p₀ g).1 = 0 :=
      (mul_eq_zero.mp ((mul_eq_zero.mp hprod0).resolve_right hh₁_ne)).resolve_left
        (bihomOfComplex_ne_zero p₀ hf0)
    exact MvPolynomial.map_injective _ (algebraMap_analyticGerm2_injective p₀)
      (by simpa [bihomOfComplex_coe] using hfg0)
  rw [← MeromorphicGammaRing.mk_zero hf1 hf0, MeromorphicGammaRing.mk_eq_mk_iff]
  simp [hg_zero]

/-! ### Case A: Standard Curve `fStd K` (`K ≠ 2` and `K = 2`) -/

private lemma fun_algebraMap_fin4' (p₀ : ℂ × ℂ) (a b c d : ℂ) :
    (fun i ↦ algebraMap ℂ (AnalyticGerm2 p₀) (![a, b, c, d] i)) =
      ![algebraMap ℂ (AnalyticGerm2 p₀) a, algebraMap ℂ (AnalyticGerm2 p₀) b,
        algebraMap ℂ (AnalyticGerm2 p₀) c, algebraMap ℂ (AnalyticGerm2 p₀) d] := by
  ext i; fin_cases i <;> rfl

private lemma satisfiesGluingId5Num_mkH₁ (A Λ c₁ c₂ : ℂ) (p₀ : ℂ × ℂ) :
    SatisfiesGluingId5Num stdVec1 stdVec2 A Λ c₁ c₂ p₀ 1
      (mkBihomogeneous11 (0 : AnalyticGerm2 p₀) 0 1 0) := by
  rw [satisfiesGluingId5Num_def]
  intro t₁ t₂
  rw [stdVec1_apply_zero, stdVec1_apply_one, stdVec2_apply_zero, stdVec2_apply_one,
    fun_algebraMap_fin4', fun_algebraMap_fin4', eval_mkBihomogeneous11, eval_mkBihomogeneous11]
  simp only [map_zero, map_one]
  ring

private lemma satisfiesGluingId5Num_mkH₂ (Λ c₁ c₂ : ℂ) (p₀ : ℂ × ℂ) :
    SatisfiesGluingId5Num stdVec1 stdVec2 1 Λ c₁ c₂ p₀ 1
      (mkBihomogeneous11 (Λ • expGerm p₀ (-c₁) (-c₂) * (Λ • expGerm p₀ (-c₁) (-c₂)))
        (Λ • expGerm p₀ (-c₁) (-c₂)) 0 1) := by
  rw [satisfiesGluingId5Num_def]
  intro t₁ t₂
  rw [stdVec1_apply_zero, stdVec1_apply_one, stdVec2_apply_zero, stdVec2_apply_one,
    fun_algebraMap_fin4', fun_algebraMap_fin4', eval_mkBihomogeneous11, eval_mkBihomogeneous11]
  simp only [map_one, map_zero, one_pow, mul_one, Algebra.smul_def]
  ring

private noncomputable def stdCaseNeTwoAlgHom (K : ℂ) (hK2 : K ≠ 2) (p₀ : ℂ × ℂ) :
    MeromorphicGammaRing stdVec1 stdVec2 (fStd K) 1 (satisfiesGluingId1_fStd K)
        (fStd_ne_zero K) →ₐ[ℂ]
      MatrixDiffOp2 p₀ :=
  let f₁ := mkBihomogeneous11 1 0 K (-1)
  let f₂ := mkBihomogeneous11 (-1) 0 (1 - K) 1
  let c₁ : ℂ := 1
  let c₂ : ℂ := -1
  let Λ : ℂ := -Complex.exp (p₀.1 - p₀.2)
  let P₁ : Fin 4 → ℂ := ![-K, 1, 1, 0]
  let P₂ : Fin 4 → ℂ := ![-2, 1, 1, K - 2]
  let E : AnalyticGerm2 p₀ := Λ • expGerm p₀ (-c₁) (-c₂)
  let h₁ := mkBihomogeneous11 (0 : AnalyticGerm2 p₀) 0 1 0
  let h₂ := mkBihomogeneous11 (E * E) E 0 1
  have hf₁_eq4 : SatisfiesSectionEq4 stdVec1 stdVec2 (fStd K) 1 f₁ c₁ :=
    (satisfiesSectionEq4_def ..).mpr fun t₁ t₂ ↦ by
      simp only [stdVec1_apply_zero, stdVec1_apply_one, stdVec2_apply_zero, stdVec2_apply_one,
        eval_mkBihomogeneous11, eval_fStd, f₁, c₁]
      ring
  have hf₂_eq4 : SatisfiesSectionEq4 stdVec1 stdVec2 (fStd K) 1 f₂ c₂ :=
    (satisfiesSectionEq4_def ..).mpr fun t₁ t₂ ↦ by
      simp only [stdVec1_apply_zero, stdVec1_apply_one, stdVec2_apply_zero, stdVec2_apply_one,
        eval_mkBihomogeneous11, eval_fStd, f₂, c₂]
      ring
  have hP₁ : (P₁ 0 ≠ 0 ∨ P₁ 1 ≠ 0) ∧ (P₁ 2 ≠ 0 ∨ P₁ 3 ≠ 0) :=
    ⟨Or.inr one_ne_zero, Or.inl one_ne_zero⟩
  have hP₂ : (P₂ 0 ≠ 0 ∨ P₂ 1 ≠ 0) ∧ (P₂ 2 ≠ 0 ∨ P₂ 3 ≠ 0) :=
    ⟨Or.inr one_ne_zero, Or.inl one_ne_zero⟩
  have hfP₁ : MvPolynomial.eval P₁ (fStd K).1 = 0 := by
    simp only [P₁, eval_fStd]; ring
  have hfP₂ : MvPolynomial.eval P₂ (fStd K).1 = 0 := by
    simp only [P₂, eval_fStd]; ring
  have hf₁P₁ : MvPolynomial.eval P₁ f₁.1 = 0 := by
    simp only [P₁, f₁, eval_mkBihomogeneous11]; ring
  have hf₁P₂ : MvPolynomial.eval P₂ f₁.1 = 0 := by
    simp only [P₂, f₁, eval_mkBihomogeneous11]; ring
  have hf₂P₁ : MvPolynomial.eval P₁ f₂.1 ≠ 0 := by
    have hv : MvPolynomial.eval P₁ f₂.1 = 1 := by
      simp only [P₁, f₂, eval_mkBihomogeneous11]; ring
    rw [hv]; exact one_ne_zero
  have hf₂P₂ : MvPolynomial.eval P₂ f₂.1 ≠ 0 := by
    have hv : MvPolynomial.eval P₂ f₂.1 = 1 := by
      simp only [P₂, f₂, eval_mkBihomogeneous11]; ring
    rw [hv]; exact one_ne_zero
  have hInter : ∀ t : Fin 4 → ℂ, (t 0 ≠ 0 ∨ t 1 ≠ 0) → (t 2 ≠ 0 ∨ t 3 ≠ 0) →
      MvPolynomial.eval t (fStd K).1 = 0 → MvPolynomial.eval t f₁.1 = 0 →
      (t 0 * P₁ 1 = t 1 * P₁ 0 ∧ t 2 * P₁ 3 = t 3 * P₁ 2) ∨
        (t 0 * P₂ 1 = t 1 * P₂ 0 ∧ t 2 * P₂ 3 = t 3 * P₂ 2) := by
    intro t ht01 ht23 htf htf1
    have ht_eq : t = ![t 0, t 1, t 2, t 3] := by ext i; fin_cases i <;> rfl
    rw [ht_eq, eval_fStd] at htf
    rw [ht_eq, eval_mkBihomogeneous11] at htf1
    have hdiff : (t 0 + 2 * t 1) * t 3 = 0 := by linear_combination htf - htf1
    rcases mul_eq_zero.mp hdiff with h21 | ht3
    · right
      have ht1_ne : t 1 ≠ 0 := by
        intro h1
        have h0 : t 0 = 0 := by linear_combination h21 - 2 * h1
        exact ht01.elim (· h0) (· h1)
      have hsec : t 1 * ((K - 2) * t 2 - t 3) = 0 := by
        linear_combination htf - (t 2 + t 3) * h21
      have hk2 : (K - 2) * t 2 - t 3 = 0 := (mul_eq_zero.mp hsec).resolve_left ht1_ne
      rw [show P₂ 0 = -2 from rfl, show P₂ 1 = 1 from rfl,
        show P₂ 2 = 1 from rfl, show P₂ 3 = K - 2 from rfl]
      exact ⟨by linear_combination h21, by linear_combination hk2⟩
    · left
      have ht2_ne : t 2 ≠ 0 := ht23.resolve_right (not_not.mpr ht3)
      have hfst : t 2 * (t 0 + K * t 1) = 0 := by
        linear_combination htf - (t 0 + t 1) * ht3
      have hk1 : t 0 + K * t 1 = 0 := (mul_eq_zero.mp hfst).resolve_left ht2_ne
      rw [show P₁ 0 = -K from rfl, show P₁ 1 = 1 from rfl,
        show P₁ 2 = 1 from rfl, show P₁ 3 = 0 from rfl]
      exact ⟨by linear_combination hk1, by linear_combination -ht3⟩
  have hE_eval : germEval p₀ E = -1 := by
    simp only [E, Λ, c₁, c₂, germEval_smul, germEval_expGerm]
    rw [neg_mul, ← Complex.exp_add]
    have hexp : p₀.1 - p₀.2 + (-1 * p₀.1 + -(-1) * p₀.2) = 0 := by ring
    rw [hexp, Complex.exp_zero]
  have hdet_eval : germEval p₀
      (MvPolynomial.eval (fun i ↦ algebraMap ℂ (AnalyticGerm2 p₀) (P₁ i)) h₁.1 *
        MvPolynomial.eval (fun i ↦ algebraMap ℂ (AnalyticGerm2 p₀) (P₂ i)) h₂.1 -
      MvPolynomial.eval (fun i ↦ algebraMap ℂ (AnalyticGerm2 p₀) (P₂ i)) h₁.1 *
        MvPolynomial.eval (fun i ↦ algebraMap ℂ (AnalyticGerm2 p₀) (P₁ i)) h₂.1) ≠ 0 := by
    have hvec₁ : (fun i ↦ algebraMap ℂ (AnalyticGerm2 p₀) (P₁ i)) =
        ![algebraMap ℂ (AnalyticGerm2 p₀) (-K), 1, 1, 0] := by
      ext i; fin_cases i <;> simp [P₁]
    have hvec₂ : (fun i ↦ algebraMap ℂ (AnalyticGerm2 p₀) (P₂ i)) =
        ![algebraMap ℂ (AnalyticGerm2 p₀) (-2), 1, 1, algebraMap ℂ (AnalyticGerm2 p₀) (K - 2)] := by
      ext i; fin_cases i <;> simp [P₂]
    have hevP₁ : MvPolynomial.eval (fun i ↦ algebraMap ℂ (AnalyticGerm2 p₀) (P₁ i)) h₁.1 = 1 ∧
        MvPolynomial.eval (fun i ↦ algebraMap ℂ (AnalyticGerm2 p₀) (P₁ i)) h₂.1 =
          algebraMap ℂ (AnalyticGerm2 p₀) (-K) * (E * E) := by
      rw [hvec₁]; dsimp only [h₁, h₂]; rw [eval_mkBihomogeneous11, eval_mkBihomogeneous11]
      exact ⟨by ring, by ring⟩
    have hevP₂ : MvPolynomial.eval (fun i ↦ algebraMap ℂ (AnalyticGerm2 p₀) (P₂ i)) h₁.1 = 1 ∧
        MvPolynomial.eval (fun i ↦ algebraMap ℂ (AnalyticGerm2 p₀) (P₂ i)) h₂.1 =
          algebraMap ℂ (AnalyticGerm2 p₀) (-2) * (E * E) +
            algebraMap ℂ (AnalyticGerm2 p₀) (-2 * (K - 2)) * E +
            algebraMap ℂ (AnalyticGerm2 p₀) (K - 2) := by
      rw [hvec₂]; dsimp only [h₁, h₂]; rw [eval_mkBihomogeneous11, eval_mkBihomogeneous11]
      refine ⟨by ring, ?_⟩
      simp only [map_neg, map_mul, map_sub, map_ofNat]
      ring
    rw [hevP₁.1, hevP₁.2, hevP₂.1, hevP₂.2]
    simp only [map_sub, map_mul, map_add, map_one, germEval_algebraMap, hE_eval]
    have hval : 1 * (-2 * (-1 * -1) + -2 * (K - 2) * -1 + (K - 2)) - 1 * (-K * (-1 * -1)) =
        4 * (K - 2) := by ring
    rw [hval]
    exact mul_ne_zero (by norm_num) (sub_ne_zero.mpr hK2)
  baEigenOpAlgHom stdVec1_stdVec2_det one_ne_zero (satisfiesGluingId1_fStd K) (fStd_ne_zero K)
    (hf_nz_fStd K) Λ c₁ c₂ hf₁_eq4 hf₂_eq4 P₁ P₂ hP₁ hP₂ hfP₁ hfP₂ hf₁P₁ hf₁P₂ hf₂P₁ hf₂P₂
    hInter p₀ h₁ h₂ (satisfiesGluingId5Num_mkH₁ 1 Λ c₁ c₂ p₀)
    (satisfiesGluingId5Num_mkH₂ Λ c₁ c₂ p₀) hdet_eval

private noncomputable def stdCaseEqTwoAlgHom (K : ℂ) (hK2 : K = 2) (p₀ : ℂ × ℂ) :
    MeromorphicGammaRing stdVec1 stdVec2 (fStd K) 1 (satisfiesGluingId1_fStd K)
        (fStd_ne_zero K) →ₐ[ℂ]
      MatrixDiffOp2 p₀ :=
  let f₁ := mkBihomogeneous11 3 0 10 (-3)
  let f₂ := mkBihomogeneous11 (-1) 0 0 1
  let c₁ : ℂ := 3
  let c₂ : ℂ := -1
  let Λ : ℂ := -Complex.exp (3 * p₀.1 - p₀.2)
  let P₁ : Fin 4 → ℂ := ![-4, 3, 1, 2]
  let P₂ : Fin 4 → ℂ := ![-4, 1, -3, 2]
  let E : AnalyticGerm2 p₀ := Λ • expGerm p₀ (-c₁) (-c₂)
  let h₁ := mkBihomogeneous11 (0 : AnalyticGerm2 p₀) 0 1 0
  let h₂ := mkBihomogeneous11 (E * E) E 0 1
  have hf₁_eq4 : SatisfiesSectionEq4 stdVec1 stdVec2 (fStd K) 1 f₁ c₁ :=
    (satisfiesSectionEq4_def ..).mpr fun t₁ t₂ ↦ by
      simp only [stdVec1_apply_zero, stdVec1_apply_one, stdVec2_apply_zero, stdVec2_apply_one,
        eval_mkBihomogeneous11, eval_fStd, hK2, f₁, c₁]
      ring
  have hf₂_eq4 : SatisfiesSectionEq4 stdVec1 stdVec2 (fStd K) 1 f₂ c₂ :=
    (satisfiesSectionEq4_def ..).mpr fun t₁ t₂ ↦ by
      simp only [stdVec1_apply_zero, stdVec1_apply_one, stdVec2_apply_zero, stdVec2_apply_one,
        eval_mkBihomogeneous11, eval_fStd, hK2, f₂, c₂]
      ring
  have hP₁ : (P₁ 0 ≠ 0 ∨ P₁ 1 ≠ 0) ∧ (P₁ 2 ≠ 0 ∨ P₁ 3 ≠ 0) :=
    ⟨Or.inr (by dsimp [P₁]; norm_num), Or.inl one_ne_zero⟩
  have hP₂ : (P₂ 0 ≠ 0 ∨ P₂ 1 ≠ 0) ∧ (P₂ 2 ≠ 0 ∨ P₂ 3 ≠ 0) :=
    ⟨Or.inr one_ne_zero, Or.inr (by dsimp [P₂]; norm_num)⟩
  have hfP₁ : MvPolynomial.eval P₁ (fStd K).1 = 0 := by
    simp only [P₁, eval_fStd, hK2]; ring
  have hfP₂ : MvPolynomial.eval P₂ (fStd K).1 = 0 := by
    simp only [P₂, eval_fStd, hK2]; ring
  have hf₁P₁ : MvPolynomial.eval P₁ f₁.1 = 0 := by
    simp only [P₁, f₁, eval_mkBihomogeneous11]; ring
  have hf₁P₂ : MvPolynomial.eval P₂ f₁.1 = 0 := by
    simp only [P₂, f₁, eval_mkBihomogeneous11]; ring
  have hf₂P₁ : MvPolynomial.eval P₁ f₂.1 ≠ 0 := by
    have hv : MvPolynomial.eval P₁ f₂.1 = 10 := by
      simp only [P₁, f₂, eval_mkBihomogeneous11]; ring
    rw [hv]; norm_num
  have hf₂P₂ : MvPolynomial.eval P₂ f₂.1 ≠ 0 := by
    have hv : MvPolynomial.eval P₂ f₂.1 = -10 := by
      simp only [P₂, f₂, eval_mkBihomogeneous11]; ring
    rw [hv]; norm_num
  have hInter : ∀ t : Fin 4 → ℂ, (t 0 ≠ 0 ∨ t 1 ≠ 0) → (t 2 ≠ 0 ∨ t 3 ≠ 0) →
      MvPolynomial.eval t (fStd K).1 = 0 → MvPolynomial.eval t f₁.1 = 0 →
      (t 0 * P₁ 1 = t 1 * P₁ 0 ∧ t 2 * P₁ 3 = t 3 * P₁ 2) ∨
        (t 0 * P₂ 1 = t 1 * P₂ 0 ∧ t 2 * P₂ 3 = t 3 * P₂ 2) := by
    intro t ht01 ht23 htf htf1
    have ht_eq : t = ![t 0, t 1, t 2, t 3] := by ext i; fin_cases i <;> rfl
    rw [ht_eq, eval_fStd, hK2] at htf
    rw [ht_eq, eval_mkBihomogeneous11] at htf1
    have he0 : ((2 * t 2 - t 3) * (2 * t 2 + 3 * t 3)) * t 0 = 0 := by
      linear_combination (10 * t 2 - 3 * t 3) * htf - (2 * t 2 + t 3) * htf1
    have he1 : ((2 * t 2 - t 3) * (2 * t 2 + 3 * t 3)) * t 1 = 0 := by
      linear_combination -(3 * t 2) * htf + (t 2 + t 3) * htf1
    have hfac : (2 * t 2 - t 3) * (2 * t 2 + 3 * t 3) = 0 := by
      by_contra hne
      exact ht01.elim (fun h0 ↦ h0 ((mul_eq_zero.mp he0).resolve_left hne))
        (fun h1 ↦ h1 ((mul_eq_zero.mp he1).resolve_left hne))
    rcases mul_eq_zero.mp hfac with ha | hb
    · left
      have ht2_ne : t 2 ≠ 0 := by
        intro h2
        have h3 : t 3 = 0 := by linear_combination -ha + 2 * h2
        exact ht23.elim (· h2) (· h3)
      have h3t0 : t 2 * (3 * t 0 + 4 * t 1) = 0 := by
        linear_combination htf - (t 0 + t 1) * (-ha)
      have hlin : 3 * t 0 + 4 * t 1 = 0 := (mul_eq_zero.mp h3t0).resolve_left ht2_ne
      rw [show P₁ 0 = -4 from rfl, show P₁ 1 = 3 from rfl,
        show P₁ 2 = 1 from rfl, show P₁ 3 = 2 from rfl]
      exact ⟨by linear_combination hlin, by linear_combination ha⟩
    · right
      have ht3_ne : t 3 ≠ 0 := by
        intro h3
        have h2 : t 2 = 0 := by
          have h2' : 2 * t 2 = 0 := by linear_combination hb - 3 * h3
          exact (mul_eq_zero.mp h2').resolve_left (by norm_num)
        exact ht23.elim (· h2) (· h3)
      have h2f : t 3 * (t 0 + 4 * t 1) = 0 := by
        linear_combination -2 * htf + (t 0 + 2 * t 1) * hb
      have hlin : t 0 + 4 * t 1 = 0 := (mul_eq_zero.mp h2f).resolve_left ht3_ne
      rw [show P₂ 0 = -4 from rfl, show P₂ 1 = 1 from rfl,
        show P₂ 2 = -3 from rfl, show P₂ 3 = 2 from rfl]
      exact ⟨by linear_combination hlin, by linear_combination hb⟩
  have hE_eval : germEval p₀ E = -1 := by
    simp only [E, Λ, c₁, c₂, germEval_smul, germEval_expGerm]
    rw [neg_mul, ← Complex.exp_add]
    have hexp : 3 * p₀.1 - p₀.2 + (-3 * p₀.1 + -(-1) * p₀.2) = 0 := by ring
    rw [hexp, Complex.exp_zero]
  have hdet_eval : germEval p₀
      (MvPolynomial.eval (fun i ↦ algebraMap ℂ (AnalyticGerm2 p₀) (P₁ i)) h₁.1 *
        MvPolynomial.eval (fun i ↦ algebraMap ℂ (AnalyticGerm2 p₀) (P₂ i)) h₂.1 -
      MvPolynomial.eval (fun i ↦ algebraMap ℂ (AnalyticGerm2 p₀) (P₂ i)) h₁.1 *
        MvPolynomial.eval (fun i ↦ algebraMap ℂ (AnalyticGerm2 p₀) (P₁ i)) h₂.1) ≠ 0 := by
    have hvec₁ : (fun i ↦ algebraMap ℂ (AnalyticGerm2 p₀) (P₁ i)) =
        ![algebraMap ℂ (AnalyticGerm2 p₀) (-4), algebraMap ℂ (AnalyticGerm2 p₀) 3, 1,
          algebraMap ℂ (AnalyticGerm2 p₀) 2] := by
      ext i; fin_cases i <;> simp [P₁]
    have hvec₂ : (fun i ↦ algebraMap ℂ (AnalyticGerm2 p₀) (P₂ i)) =
        ![algebraMap ℂ (AnalyticGerm2 p₀) (-4), 1, algebraMap ℂ (AnalyticGerm2 p₀) (-3),
          algebraMap ℂ (AnalyticGerm2 p₀) 2] := by
      ext i; fin_cases i <;> simp [P₂]
    have hevP₁ : MvPolynomial.eval (fun i ↦ algebraMap ℂ (AnalyticGerm2 p₀) (P₁ i)) h₁.1 =
          algebraMap ℂ (AnalyticGerm2 p₀) 3 ∧
        MvPolynomial.eval (fun i ↦ algebraMap ℂ (AnalyticGerm2 p₀) (P₁ i)) h₂.1 =
          algebraMap ℂ (AnalyticGerm2 p₀) (-4) * (E * E) +
            algebraMap ℂ (AnalyticGerm2 p₀) (-8) * E +
            algebraMap ℂ (AnalyticGerm2 p₀) 6 := by
      rw [hvec₁]; dsimp only [h₁, h₂]; rw [eval_mkBihomogeneous11, eval_mkBihomogeneous11]
      refine ⟨by ring, ?_⟩
      simp only [map_neg, map_ofNat]
      ring
    have hevP₂ : MvPolynomial.eval (fun i ↦ algebraMap ℂ (AnalyticGerm2 p₀) (P₂ i)) h₁.1 =
          algebraMap ℂ (AnalyticGerm2 p₀) (-3) ∧
        MvPolynomial.eval (fun i ↦ algebraMap ℂ (AnalyticGerm2 p₀) (P₂ i)) h₂.1 =
          algebraMap ℂ (AnalyticGerm2 p₀) 12 * (E * E) +
            algebraMap ℂ (AnalyticGerm2 p₀) (-8) * E +
            algebraMap ℂ (AnalyticGerm2 p₀) 2 := by
      rw [hvec₂]; dsimp only [h₁, h₂]; rw [eval_mkBihomogeneous11, eval_mkBihomogeneous11]
      refine ⟨by ring, ?_⟩
      simp only [map_neg, map_ofNat]
      ring
    rw [hevP₁.1, hevP₁.2, hevP₂.1, hevP₂.2]
    simp only [map_sub, map_mul, map_add, map_neg, map_ofNat, hE_eval]
    norm_num
  baEigenOpAlgHom stdVec1_stdVec2_det one_ne_zero (satisfiesGluingId1_fStd K) (fStd_ne_zero K)
    (hf_nz_fStd K) Λ c₁ c₂ hf₁_eq4 hf₂_eq4 P₁ P₂ hP₁ hP₂ hfP₁ hfP₂ hf₁P₁ hf₁P₂ hf₂P₁ hf₂P₂
    hInter p₀ h₁ h₂ (satisfiesGluingId5Num_mkH₁ 1 Λ c₁ c₂ p₀)
    (satisfiesGluingId5Num_mkH₂ Λ c₁ c₂ p₀) hdet_eval

private lemma stdCaseNeTwoAlgHom_injective (K : ℂ) (hK2 : K ≠ 2) (p₀ : ℂ × ℂ) :
    Function.Injective (stdCaseNeTwoAlgHom K hK2 p₀) := by
  dsimp only [stdCaseNeTwoAlgHom]
  exact baEigenOpAlgHom_injective ..

private lemma stdCaseEqTwoAlgHom_injective (K : ℂ) (hK2 : K = 2) (p₀ : ℂ × ℂ) :
    Function.Injective (stdCaseEqTwoAlgHom K hK2 p₀) := by
  dsimp only [stdCaseEqTwoAlgHom]
  exact baEigenOpAlgHom_injective ..

/-! ### Case B: Degenerate Monomial Case `f' = c • w₁ z₂` (`¬ hf_nz`) -/

private lemma eval_aeval_w1z2_basis (P : MvPolynomial (Fin 4) ℂ) (x y : ℂ) :
    MvPolynomial.eval ![x, y]
        (MvPolynomial.aeval ![MvPolynomial.X 0, (1 : MvPolynomial (Fin 2) ℂ), 1, MvPolynomial.X 1]
          P) =
      MvPolynomial.eval ![x, 1, 1, y] P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X, hp]
    congr 1
    fin_cases i <;> simp

private noncomputable def degenerateToMvPoly (c : ℂ) (hc : c ≠ 0) (A : ℂ)
    (hf1 : SatisfiesGluingId1 stdVec1 stdVec2 (c • mkBihomogeneous11 0 0 1 0) A)
    (hf0 : (c • mkBihomogeneous11 0 0 1 0).1 ≠ 0) :
    MeromorphicGammaRing stdVec1 stdVec2 (c • mkBihomogeneous11 0 0 1 0) A hf1 hf0 →ₐ[ℂ]
      MvPolynomial (Fin 2) ℂ :=
  let f' := c • mkBihomogeneous11 0 0 1 0
  let ev2 : MvPolynomial (Fin 4) ℂ →ₐ[ℂ] MvPolynomial (Fin 2) ℂ :=
    MvPolynomial.aeval ![MvPolynomial.X 0, (1 : MvPolynomial (Fin 2) ℂ), 1, MvPolynomial.X 1]
  have hev_f' : ev2 f'.1 = MvPolynomial.C c := by
    rw [← sub_eq_zero]
    refine eq_zero_of_eval_algebraMap_eq_zero Function.injective_id _ fun xy ↦ ?_
    change MvPolynomial.eval xy (ev2 f'.1 - MvPolynomial.C c) = 0
    have hxy : xy = ![xy 0, xy 1] := by ext i; fin_cases i <;> rfl
    rw [hxy, MvPolynomial.eval_sub, eval_aeval_w1z2_basis, MvPolynomial.eval_C]
    simp [f', MvPolynomial.smul_eq_C_mul]
  let toFun : MeromorphicGammaRing stdVec1 stdVec2 f' A hf1 hf0 → MvPolynomial (Fin 2) ℂ :=
    Quotient.lift (fun p ↦ MvPolynomial.C (c⁻¹ ^ p.1.1) * ev2 p.1.2.1) (by
      intro p q hpq
      have hpq' : p.1.2.1 * f'.1 ^ q.1.1 = q.1.2.1 * f'.1 ^ p.1.1 := by
        have hs := Quotient.sound hpq
        rw [← MeromorphicGammaRing.mk_def hf1 hf0 p.1.1 p.1.2 p.2,
          ← MeromorphicGammaRing.mk_def hf1 hf0 q.1.1 q.1.2 q.2,
          MeromorphicGammaRing.mk_eq_mk_iff] at hs
        exact hs
      have h := congrArg ev2 hpq'
      simp only [map_mul, map_pow, hev_f'] at h
      have h' := congrArg (MvPolynomial.C (c⁻¹ ^ (p.1.1 + q.1.1)) * ·) h
      have hcp : (MvPolynomial.C (c⁻¹ ^ p.1.1) : MvPolynomial (Fin 2) ℂ) *
          MvPolynomial.C c ^ p.1.1 = 1 := by
        rw [← map_pow, ← map_mul, ← mul_pow, inv_mul_cancel₀ hc, one_pow, map_one]
      have hcq : (MvPolynomial.C (c⁻¹ ^ q.1.1) : MvPolynomial (Fin 2) ℂ) *
          MvPolynomial.C c ^ q.1.1 = 1 := by
        rw [← map_pow, ← map_mul, ← mul_pow, inv_mul_cancel₀ hc, one_pow, map_one]
      have hpow : (MvPolynomial.C (c⁻¹ ^ (p.1.1 + q.1.1)) : MvPolynomial (Fin 2) ℂ) =
          MvPolynomial.C (c⁻¹ ^ p.1.1) * MvPolynomial.C (c⁻¹ ^ q.1.1) := by
        rw [pow_add, map_mul]
      rw [hpow] at h'
      calc MvPolynomial.C (c⁻¹ ^ p.1.1) * ev2 p.1.2.1
          = (MvPolynomial.C (c⁻¹ ^ p.1.1) * MvPolynomial.C (c⁻¹ ^ q.1.1)) *
              (ev2 p.1.2.1 * MvPolynomial.C c ^ q.1.1) := by
              linear_combination -(MvPolynomial.C (c⁻¹ ^ p.1.1) * ev2 p.1.2.1) * hcq
        _ = (MvPolynomial.C (c⁻¹ ^ p.1.1) * MvPolynomial.C (c⁻¹ ^ q.1.1)) *
              (ev2 q.1.2.1 * MvPolynomial.C c ^ p.1.1) := by rw [h']
        _ = MvPolynomial.C (c⁻¹ ^ q.1.1) * ev2 q.1.2.1 := by
              linear_combination (MvPolynomial.C (c⁻¹ ^ q.1.1) * ev2 q.1.2.1) * hcp)
  have hmk : ∀ (n : ℕ) (g : Bihomogeneous ℂ n n) (hg : SatisfiesGluingIdN stdVec1 stdVec2 A n g),
      toFun (MeromorphicGammaRing.mk hf1 hf0 n g hg) = MvPolynomial.C (c⁻¹ ^ n) * ev2 g.1 := by
    intro n g hg
    rw [MeromorphicGammaRing.mk_def]
    rfl
  { toFun := toFun
    map_one' := by
      rw [← MeromorphicGammaRing.mk_one hf1 hf0, hmk]
      simp
    map_mul' := fun x y ↦ by
      obtain ⟨n, g, hg, rfl⟩ := MeromorphicGammaRing.exists_rep x
      obtain ⟨m, h, hh, rfl⟩ := MeromorphicGammaRing.exists_rep y
      rw [MeromorphicGammaRing.mk_mul, hmk, hmk, hmk, Bihomogeneous.mul_coe, map_mul, pow_add,
        map_mul]
      ring
    map_zero' := by
      rw [← MeromorphicGammaRing.mk_zero hf1 hf0, hmk]
      simp
    map_add' := fun x y ↦ by
      obtain ⟨n, g, hg, rfl⟩ := MeromorphicGammaRing.exists_rep x
      obtain ⟨m, h, hh, rfl⟩ := MeromorphicGammaRing.exists_rep y
      rw [hmk, hmk]
      have hadd : MeromorphicGammaRing.mk hf1 hf0 n g hg +
          MeromorphicGammaRing.mk hf1 hf0 m h hh =
          MeromorphicGammaRing.mk hf1 hf0 (n + m)
            (g.mul (f'.pow m) + bihomCast (Nat.add_comm m n) (Nat.add_comm m n)
              (h.mul (f'.pow n))) (by
              rw [satisfiesGluingIdN_iff]
              intro t₁ t₂
              have hg' := satisfiesGluingIdN_iff.mp hg t₁ t₂
              have hh' := satisfiesGluingIdN_iff.mp hh t₁ t₂
              have hf' : MvPolynomial.eval ![stdVec1 0, stdVec1 1, t₁, t₂] f'.1 =
                  A * MvPolynomial.eval ![t₁, t₂, stdVec2 0, stdVec2 1] f'.1 :=
                satisfiesGluingId1_iff.mp hf1 t₁ t₂
              simp only [Submodule.coe_add, bihomCast_coe, Bihomogeneous.mul_coe,
                Bihomogeneous.pow_coe, map_add, map_mul, map_pow, hg', hh', hf', mul_pow, pow_add]
              ring) := by
        rw [← sub_eq_zero]
        refine MeromorphicGammaRing.eq_zero_of_forall_evalAt_eq_zero hf1 hf0 _
          fun z₁ w₁ z₂ w₂ hfz ↦ ?_
        have hev_f' : MvPolynomial.eval ![z₁, w₁, z₂, w₂] f'.1 ≠ 0 := hfz
        simp only [map_sub, map_add, MeromorphicGammaRing.evalAt_mk, Submodule.coe_add,
          bihomCast_coe, Bihomogeneous.mul_coe, Bihomogeneous.pow_coe,
          MvPolynomial.eval_mul, MvPolynomial.eval_pow]
        field_simp [hev_f']
        ring
      rw [hadd, hmk]
      simp only [Submodule.coe_add, bihomCast_coe, Bihomogeneous.mul_coe, Bihomogeneous.pow_coe,
        map_add, map_mul, map_pow, hev_f']
      have hcm : (MvPolynomial.C c⁻¹ ^ m * MvPolynomial.C c ^ m : MvPolynomial (Fin 2) ℂ) = 1 := by
        rw [← mul_pow, ← map_mul, inv_mul_cancel₀ hc, map_one, one_pow]
      have hcn : (MvPolynomial.C c⁻¹ ^ n * MvPolynomial.C c ^ n : MvPolynomial (Fin 2) ℂ) = 1 := by
        rw [← mul_pow, ← map_mul, inv_mul_cancel₀ hc, map_one, one_pow]
      rw [pow_add]
      calc MvPolynomial.C c⁻¹ ^ n * MvPolynomial.C c⁻¹ ^ m *
            (ev2 g.1 * MvPolynomial.C c ^ m + ev2 h.1 * MvPolynomial.C c ^ n)
          = MvPolynomial.C c⁻¹ ^ n * ev2 g.1 * (MvPolynomial.C c⁻¹ ^ m * MvPolynomial.C c ^ m) +
            MvPolynomial.C c⁻¹ ^ m * ev2 h.1 * (MvPolynomial.C c⁻¹ ^ n * MvPolynomial.C c ^ n) := by
              ring
        _ = MvPolynomial.C c⁻¹ ^ n * ev2 g.1 + MvPolynomial.C c⁻¹ ^ m * ev2 h.1 := by
            rw [hcm, hcn, mul_one, mul_one]
    commutes' := fun r ↦ by
      rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
        ← MeromorphicGammaRing.mk_one hf1 hf0, MeromorphicGammaRing.mk_smul, hmk]
      simp [MvPolynomial.smul_eq_C_mul] }

private lemma degenerateToMvPoly_mk (c : ℂ) (hc : c ≠ 0) (A : ℂ)
    (hf1 : SatisfiesGluingId1 stdVec1 stdVec2 (c • mkBihomogeneous11 0 0 1 0) A)
    (hf0 : (c • mkBihomogeneous11 0 0 1 0).1 ≠ 0)
    (n : ℕ) (g : Bihomogeneous ℂ n n) (hg : SatisfiesGluingIdN stdVec1 stdVec2 A n g) :
    degenerateToMvPoly c hc A hf1 hf0 (MeromorphicGammaRing.mk hf1 hf0 n g hg) =
      MvPolynomial.C (c⁻¹ ^ n) *
        MvPolynomial.aeval ![MvPolynomial.X 0, (1 : MvPolynomial (Fin 2) ℂ), 1, MvPolynomial.X 1]
          g.1 := by
  dsimp only [degenerateToMvPoly]
  rw [MeromorphicGammaRing.mk_def]
  rfl

private lemma degenerateToMvPoly_injective (c : ℂ) (hc : c ≠ 0) (A : ℂ)
    (hf1 : SatisfiesGluingId1 stdVec1 stdVec2 (c • mkBihomogeneous11 0 0 1 0) A)
    (hf0 : (c • mkBihomogeneous11 0 0 1 0).1 ≠ 0) :
    Function.Injective (degenerateToMvPoly c hc A hf1 hf0) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨n, g, hg, rfl⟩ := MeromorphicGammaRing.exists_rep x
  rw [degenerateToMvPoly_mk] at hx
  have hge0 : MvPolynomial.aeval
      ![MvPolynomial.X (0 : Fin 2), (1 : MvPolynomial (Fin 2) ℂ), 1, MvPolynomial.X 1] g.1 = 0 :=
    (mul_eq_zero.mp hx).resolve_left (by simp [hc])
  refine MeromorphicGammaRing.eq_zero_of_forall_evalAt_eq_zero hf1 hf0 _ fun z₁ w₁ z₂ w₂ hfz ↦ ?_
  rw [MeromorphicGammaRing.evalAt_mk]
  have hcwz : c * (w₁ * z₂) ≠ 0 := by
    simpa [MvPolynomial.smul_eq_C_mul, mul_assoc] using hfz
  have hw₁ : w₁ ≠ 0 := left_ne_zero_of_mul (right_ne_zero_of_mul hcwz)
  have hz₂ : z₂ ≠ 0 := right_ne_zero_of_mul (right_ne_zero_of_mul hcwz)
  have hsc := (mem_bihomogeneousSubmodule_iff.mp g.2).eval_scale w₁⁻¹ z₂⁻¹ z₁ w₁ z₂ w₂
  have hw1_inv : w₁⁻¹ * w₁ = 1 := inv_mul_cancel₀ hw₁
  have hz2_inv : z₂⁻¹ * z₂ = 1 := inv_mul_cancel₀ hz₂
  rw [hw1_inv, hz2_inv] at hsc
  have hev0 : MvPolynomial.eval ![w₁⁻¹ * z₁, 1, 1, z₂⁻¹ * w₂] g.1 = 0 := by
    rw [← eval_aeval_w1z2_basis, hge0, map_zero]
  rw [hev0] at hsc
  have hg0 : MvPolynomial.eval ![z₁, w₁, z₂, w₂] g.1 = 0 :=
    (mul_eq_zero.mp hsc.symm).resolve_left
      (mul_ne_zero (pow_ne_zero n (inv_ne_zero hw₁)) (pow_ne_zero n (inv_ne_zero hz₂)))
  simp [hg0]

private noncomputable def mvPolyToDiffOp2 (p₀ : ℂ × ℂ) :
    MvPolynomial (Fin 2) ℂ →ₐ[ℂ] DiffOp2 p₀ :=
  let φ : (Fin 2 →₀ ℕ) → ℂ → DiffOp2 p₀ :=
    fun m r ↦ DiffOp2.monomial p₀ (m 0) (m 1) (algebraMap ℂ (AnalyticGerm2 p₀) r)
  let toFun : MvPolynomial (Fin 2) ℂ → DiffOp2 p₀ :=
    fun P ↦ ∑ m ∈ P.support, φ m (P.coeff m)
  have hφ_toEnd : ∀ (m : Fin 2 →₀ ℕ) (r : ℂ) (f : AnalyticGerm2 p₀),
      DiffOp2.toEnd p₀ (φ m r) f =
        algebraMap ℂ (AnalyticGerm2 p₀) r * iterPartial p₀ (m 0) (m 1) f :=
    fun m r f ↦ DiffOp2.toEnd_monomial p₀ (m 0) (m 1) (algebraMap ℂ (AnalyticGerm2 p₀) r) f
  have hiter_comm : ∀ (i j : ℕ) (s : ℂ) (f : AnalyticGerm2 p₀),
      iterPartial p₀ i j (algebraMap ℂ (AnalyticGerm2 p₀) s * f) =
        algebraMap ℂ (AnalyticGerm2 p₀) s * iterPartial p₀ i j f := by
    intro i j s f
    have hsm : algebraMap ℂ (AnalyticGerm2 p₀) s * f = s • f := (Algebra.smul_def s f).symm
    rw [hsm, (iterPartial p₀ i j).map_smul, Algebra.smul_def]
  have hiter_add : ∀ (i₁ j₁ i₂ j₂ : ℕ) (f : AnalyticGerm2 p₀),
      iterPartial p₀ i₁ j₁ (iterPartial p₀ i₂ j₂ f) =
        iterPartial p₀ (i₁ + i₂) (j₁ + j₂) f := by
    intro i₁ j₁ i₂ j₂ f
    have hcomm_xy : ∀ u v : ℕ,
        Commute ((partialX p₀).toLinearMap ^ u) ((partialY p₀).toLinearMap ^ v) :=
      fun u v ↦ Commute.pow_right (Commute.pow_left
        (LinearMap.ext fun ψ ↦ partialX_partialY_comm p₀ ψ) u) v
    simp only [iterPartial_def, ← mul_apply_eq_comp, pow_add]
    congr 1
    calc ((partialX p₀).toLinearMap ^ i₁ * (partialY p₀).toLinearMap ^ j₁) *
          ((partialX p₀).toLinearMap ^ i₂ * (partialY p₀).toLinearMap ^ j₂)
        = (partialX p₀).toLinearMap ^ i₁ *
            (((partialY p₀).toLinearMap ^ j₁ * (partialX p₀).toLinearMap ^ i₂) *
              (partialY p₀).toLinearMap ^ j₂) := by simp [mul_assoc]
      _ = (partialX p₀).toLinearMap ^ i₁ *
            (((partialX p₀).toLinearMap ^ i₂ * (partialY p₀).toLinearMap ^ j₁) *
              (partialY p₀).toLinearMap ^ j₂) := by rw [(hcomm_xy i₂ j₁).symm.eq]
      _ = ((partialX p₀).toLinearMap ^ i₁ * (partialX p₀).toLinearMap ^ i₂) *
            ((partialY p₀).toLinearMap ^ j₁ * (partialY p₀).toLinearMap ^ j₂) := by
          simp [mul_assoc]
  have hφ_mul : ∀ (m n : Fin 2 →₀ ℕ) (r s : ℂ), φ m r * φ n s = φ (m + n) (r * s) := by
    intro m n r s
    apply DiffOp2.eq_of_toEnd_apply_eq p₀
    intro f
    rw [map_mul, mul_apply_eq_comp, hφ_toEnd, hφ_toEnd, hiter_comm, hiter_add, hφ_toEnd, map_mul]
    simp only [Finsupp.coe_add, Pi.add_apply]
    ring
  have hφ_add : ∀ (m : Fin 2 →₀ ℕ) (r s : ℂ), φ m (r + s) = φ m r + φ m s := fun m r s ↦ by
    apply DiffOp2.ext_coeff
    intro i j
    simp only [φ, DiffOp2.coeff_add, DiffOp2.coeff_monomial, map_add]
    split_ifs <;> simp
  have hφ_zero : ∀ m : Fin 2 →₀ ℕ, φ m 0 = 0 := fun m ↦ by
    simp only [φ, map_zero, DiffOp2.monomial_zero]
    rfl
  have hsum_subset : ∀ (S : Finset (Fin 2 →₀ ℕ)) (P : MvPolynomial (Fin 2) ℂ),
      P.support ⊆ S → toFun P = ∑ m ∈ S, φ m (P.coeff m) := by
    intro S P hPS
    refine Finset.sum_subset hPS fun m _ hm ↦ ?_
    rw [MvPolynomial.notMem_support_iff.mp hm, hφ_zero]
  have htoFun_add : ∀ P Q : MvPolynomial (Fin 2) ℂ, toFun (P + Q) = toFun P + toFun Q := by
    classical
    intro P Q
    rw [hsum_subset (P.support ∪ Q.support) (P + Q) MvPolynomial.support_add,
      hsum_subset (P.support ∪ Q.support) P Finset.subset_union_left,
      hsum_subset (P.support ∪ Q.support) Q Finset.subset_union_right,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hφ_add]
  have htoFun_monomial : ∀ (m : Fin 2 →₀ ℕ) (r : ℂ), toFun (MvPolynomial.monomial m r) = φ m r := by
    intro m r
    by_cases hr : r = 0
    · subst hr
      simp [toFun, hφ_zero]
    · simp [toFun, MvPolynomial.support_monomial, hr]
  { toFun := toFun
    map_one' := by
      have h1 : (1 : MvPolynomial (Fin 2) ℂ) = MvPolynomial.monomial 0 1 := rfl
      rw [h1, htoFun_monomial]
      apply DiffOp2.eq_of_toEnd_apply_eq p₀
      intro f
      simp only [hφ_toEnd, map_one, Finsupp.coe_zero, Pi.zero_apply, iterPartial_zero_zero,
        one_mul, one_apply_eq_self]
    map_mul' := fun P Q ↦ by
      classical
      let addHom : MvPolynomial (Fin 2) ℂ →+ DiffOp2 p₀ :=
        { toFun := toFun
          map_zero' := by simp [toFun]
          map_add' := htoFun_add }
      have hmap_sum : ∀ (s : Finset (Fin 2 →₀ ℕ)) (F : (Fin 2 →₀ ℕ) → MvPolynomial (Fin 2) ℂ),
          toFun (∑ i ∈ s, F i) = ∑ i ∈ s, toFun (F i) :=
        fun s F ↦ map_sum addHom F s
      conv_lhs => rw [P.as_sum, Q.as_sum, Finset.sum_mul]
      rw [hmap_sum]
      conv_rhs => rw [P.as_sum, Q.as_sum, hmap_sum, hmap_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.mul_sum, hmap_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [MvPolynomial.monomial_mul_monomial, htoFun_monomial, htoFun_monomial, htoFun_monomial,
        hφ_mul]
    map_zero' := by simp [toFun]
    map_add' := htoFun_add
    commutes' := fun r ↦ by
      have hr : algebraMap ℂ (MvPolynomial (Fin 2) ℂ) r = MvPolynomial.monomial 0 r := rfl
      have hm0 : ((0 : Fin 2 →₀ ℕ) 0) = 0 := rfl
      have hm1 : ((0 : Fin 2 →₀ ℕ) 1) = 0 := rfl
      rw [hr, htoFun_monomial]
      apply DiffOp2.eq_of_toEnd_apply_eq p₀
      intro f
      rw [hφ_toEnd, hm0, hm1, iterPartial_zero_zero, AlgHom.commutes,
        Module.algebraMap_end_apply, Algebra.smul_def] }

private lemma mvPolyToDiffOp2_apply (p₀ : ℂ × ℂ) (P : MvPolynomial (Fin 2) ℂ) :
    mvPolyToDiffOp2 p₀ P =
      ∑ m ∈ P.support, DiffOp2.monomial p₀ (m 0) (m 1)
        (algebraMap ℂ (AnalyticGerm2 p₀) (P.coeff m)) :=
  rfl

private lemma mvPolyToDiffOp2_injective (p₀ : ℂ × ℂ) :
    Function.Injective (mvPolyToDiffOp2 p₀) := by
  rw [injective_iff_map_eq_zero]
  intro P hP
  ext m
  have hc := congrArg (fun D : DiffOp2 p₀ ↦ D.coeff (m 0) (m 1)) hP
  rw [mvPolyToDiffOp2_apply, DiffOp2.coeff_zero, DiffOp2.coeff_sum] at hc
  by_cases hm : m ∈ P.support
  · rw [Finset.sum_eq_single m] at hc
    · simp only [DiffOp2.coeff_monomial, ↓reduceIte] at hc
      exact algebraMap_analyticGerm2_injective p₀ (hc.trans (map_zero _).symm)
    · intro n _ hnm
      rw [DiffOp2.coeff_monomial]
      split_ifs with heq
      · exfalso
        apply hnm
        ext k
        fin_cases k
        · exact congrArg Prod.fst heq
        · exact congrArg Prod.snd heq
      · rfl
    · intro hnot; exact absurd hm hnot
  · exact MvPolynomial.notMem_support_iff.mp hm

private noncomputable def diagDiffOp2AlgHom (p₀ : ℂ × ℂ) :
    DiffOp2 p₀ →ₐ[ℂ] MatrixDiffOp2 p₀ where
  toFun d := Matrix.diagonal fun _ ↦ d
  map_one' := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  map_mul' d₁ d₂ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  map_zero' := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  map_add' d₁ d₂ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  commutes' r := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Algebra.algebraMap_eq_smul_one]

private lemma diagDiffOp2AlgHom_injective (p₀ : ℂ × ℂ) :
    Function.Injective (diagDiffOp2AlgHom p₀) := by
  intro d₁ d₂ h
  have h00 := congrFun (congrFun h 0) 0
  simpa [diagDiffOp2AlgHom] using h00

private noncomputable def gammaRingEquivOfEq {v₁ v₂ : Fin 2 → ℂ} {A : ℂ}
    {f f' : Bihomogeneous ℂ 1 1} (heq : f = f')
    (hf1 : SatisfiesGluingId1 v₁ v₂ f A) (hf0 : f.1 ≠ 0)
    (hf1' : SatisfiesGluingId1 v₁ v₂ f' A) (hf0' : f'.1 ≠ 0) :
    MeromorphicGammaRing v₁ v₂ f A hf1 hf0 ≃ₐ[ℂ]
      MeromorphicGammaRing v₁ v₂ f' A hf1' hf0' := by
  subst heq
  exact AlgEquiv.refl

/-! ### Unconditional Main Theorem 1 (`main.tex:238–246`) -/

/-- **Theorem 1** (`main.tex:238–246`): for any distinct points `p₁ ≠ p₂ ∈ ℂP¹` (`hp`), any
nonzero bidegree-`(1, 1)` form `f` (`hf0`) satisfying `(1)` with `A ≠ 0` (`hA`, `hf1`), and any
base point `p₀ ∈ ℂ × ℂ`, there exists an injective `ℂ`-algebra homomorphism
`D : MeromorphicGammaRing v₁ v₂ f A hf1 hf0 →ₐ[ℂ] MatrixDiffOp2 p₀`. -/
theorem exists_algHom_injective_matrixDiffOp2 {v₁ v₂ : Fin 2 → ℂ}
    (hp : v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0 ≠ 0) {f : Bihomogeneous ℂ 1 1} {A : ℂ} (hA : A ≠ 0)
    (hf1 : SatisfiesGluingId1 v₁ v₂ f A) (hf0 : f.1 ≠ 0) (p₀ : ℂ × ℂ) :
    ∃ D : MeromorphicGammaRing v₁ v₂ f A hf1 hf0 →ₐ[ℂ] MatrixDiffOp2 p₀,
      Function.Injective D := by
  let eGL := gammaRingEquivCoordGL hp hf1 hf0
  let f' := coordMapBihomEquiv ℂ (coordGL v₁ v₂ hp) 1 1 f
  let hf1' : SatisfiesGluingId1 stdVec1 stdVec2 f' A := (satisfiesGluingId1_coordGL hp).mp hf1
  let hf0' : f'.1 ≠ 0 := coordGL_f_ne_zero hp hf0
  by_cases hnz : ∃ t₁ t₂ : ℂ, MvPolynomial.eval ![t₁, t₂, stdVec2 0, stdVec2 1] f'.1 ≠ 0
  · let eStd := gammaRingEquivToStd hA hf1' hf0' hnz
    let K := MvPolynomial.eval ![0, 1, 1, 0] f'.1 / (A * MvPolynomial.eval ![0, 1, 0, 1] f'.1)
    by_cases hK2 : K = 2
    · refine ⟨(stdCaseEqTwoAlgHom K hK2 p₀).comp (eStd.toAlgHom.comp eGL.toAlgHom), ?_⟩
      exact (stdCaseEqTwoAlgHom_injective K hK2 p₀).comp
        (eStd.injective.comp eGL.injective)
    · refine ⟨(stdCaseNeTwoAlgHom K hK2 p₀).comp (eStd.toAlgHom.comp eGL.toAlgHom), ?_⟩
      exact (stdCaseNeTwoAlgHom_injective K hK2 p₀).comp
        (eStd.injective.comp eGL.injective)
  · let c := MvPolynomial.eval ![0, 1, 1, 0] f'.1
    have hfeq : f' = c • mkBihomogeneous11 0 0 1 0 := eq_smul_w1z2_of_not_hf_nz hA hf1' hnz
    have hc : c ≠ 0 := by
      intro h0
      apply hf0'
      rw [hfeq, h0, zero_smul]
      rfl
    have hf1'' : SatisfiesGluingId1 stdVec1 stdVec2 (c • mkBihomogeneous11 0 0 1 0) A := by
      rwa [← hfeq]
    have hf0'' : (c • mkBihomogeneous11 (0 : ℂ) 0 1 0).1 ≠ 0 := by
      rwa [← congrArg Subtype.val hfeq]
    let eCast := gammaRingEquivOfEq hfeq hf1' hf0' hf1'' hf0''
    let D₀ := (diagDiffOp2AlgHom p₀).comp
      ((mvPolyToDiffOp2 p₀).comp (degenerateToMvPoly c hc A hf1'' hf0''))
    refine ⟨D₀.comp (eCast.toAlgHom.comp eGL.toAlgHom), ?_⟩
    exact ((diagDiffOp2AlgHom_injective p₀).comp
      ((mvPolyToDiffOp2_injective p₀).comp
        (degenerateToMvPoly_injective c hc A hf1'' hf0''))).comp
      (eCast.injective.comp eGL.injective)

/-- Non-vacuity check for Theorem 1: standard coordinates `(stdVec1, stdVec2)` with `fStd 0`,
`A = 1`, and base point `p₀ = (0, 0)` satisfy all hypotheses of
`exists_algHom_injective_matrixDiffOp2` and admit an explicit `baEigenOpAlgHom`. -/
theorem nonvacuous_theorem1_stdZero :
    ∃ D : MeromorphicGammaRing stdVec1 stdVec2 (fStd 0) 1
        (satisfiesGluingId1_fStd 0) (fStd_ne_zero 0) →ₐ[ℂ] MatrixDiffOp2 (0, 0),
      Function.Injective D :=
  ⟨stdCaseNeTwoAlgHom 0 (by norm_num) (0, 0),
    stdCaseNeTwoAlgHom_injective 0 (by norm_num) (0, 0)⟩

end

end Papers.arxiv_0804_0117
