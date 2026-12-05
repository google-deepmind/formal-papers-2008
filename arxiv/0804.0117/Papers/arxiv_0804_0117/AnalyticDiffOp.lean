module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. E. Mironov, "On a Commutative Ring of
   Two Variable Differential Operators with Matrix Coefficients", arXiv:0804.0117 (v1),
   https://arxiv.org/abs/0804.0117. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.Data.Matrix.Basic
public import Mathlib.RingTheory.Derivation.Basic
public import PaperLib.Analysis.Analytic.GermRing
public import TauCeti.RingTheory.Derivation.DifferentialOperator

import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Data.Finsupp.Basic

/-!
# Analytic Function Germs and Two-Variable Differential Operators

This module sets up the local ring `AnalyticGerm2 p₀ = TauCeti.analyticGerms ℂ p₀` of germs of
holomorphic functions at `p₀ ∈ ℂ × ℂ`, the commuting partial derivations `∂_x` and `∂_y`,
the noncommutative Ore/Weyl ring `DiffOp2 p₀ = 𝒪_{p₀}[∂_x, ∂_y]` of two-variable linear
differential operators, its faithful action on `AnalyticGerm2 p₀` landing inside Grothendieck's
filtration `TauCeti.differentialOperators`, and the `2 × 2` matrix differential operator ring
`MatrixDiffOp2 p₀ = Mat(2, DiffOp2 p₀)` for `arXiv:0804.0117v1`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open Filter Finset Topology

namespace Papers.arxiv_0804_0117

/-! ### Two-variable analytic function germs -/

/-- The ring of germs of complex-analytic functions at `p₀ ∈ ℂ × ℂ`. -/
abbrev AnalyticGerm2 (p₀ : ℂ × ℂ) : Type :=
  TauCeti.analyticGerms ℂ p₀

/-- The ring `AnalyticGerm2 p₀` is an integral domain. -/
theorem isDomain_analyticGerm2 (p₀ : ℂ × ℂ) : IsDomain (AnalyticGerm2 p₀) :=
  inferInstance

/-- Evaluation of an analytic germ at its base point `p₀ : ℂ × ℂ`. -/
noncomputable def germEval (p₀ : ℂ × ℂ) : AnalyticGerm2 p₀ →+* ℂ :=
  (TauCeti.analyticGerms.eval p₀).toRingHom

/-- Unfolding lemma for `germEval p₀`. -/
theorem germEval_def (p₀ : ℂ × ℂ) :
    germEval p₀ = (TauCeti.analyticGerms.eval p₀).toRingHom :=
  (rfl)

@[simp]
theorem germEval_ofAnalyticAt (p₀ : ℂ × ℂ) (f : ℂ × ℂ → ℂ) (hf : AnalyticAt ℂ f p₀) :
    germEval p₀ (TauCeti.analyticGerms.ofAnalyticAt f hf) = f p₀ :=
  TauCeti.analyticGerms.eval_ofAnalyticAt f hf

@[simp]
theorem germEval_algebraMap (p₀ : ℂ × ℂ) (c : ℂ) :
    germEval p₀ (algebraMap ℂ (AnalyticGerm2 p₀) c) = c :=
  TauCeti.analyticGerms.eval_algebraMap p₀ c

@[simp]
theorem germEval_smul (p₀ : ℂ × ℂ) (c : ℂ) (φ : AnalyticGerm2 p₀) :
    germEval p₀ (c • φ) = c * germEval p₀ φ := by
  rw [Algebra.smul_def, map_mul, germEval_algebraMap]

/-- An analytic germ at `p₀` is a unit if and only if its value at `p₀` is nonzero. -/
theorem isUnit_germ_iff (p₀ : ℂ × ℂ) (φ : AnalyticGerm2 p₀) :
    IsUnit φ ↔ germEval p₀ φ ≠ 0 :=
  TauCeti.analyticGerms.isUnit_iff

/-- Analyticity of the first coordinate projection on `ℂ × ℂ`. -/
theorem analyticAt_fst (p₀ : ℂ × ℂ) : AnalyticAt ℂ (fun p : ℂ × ℂ ↦ p.1) p₀ :=
  (ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt p₀

/-- Analyticity of the second coordinate projection on `ℂ × ℂ`. -/
theorem analyticAt_snd (p₀ : ℂ × ℂ) : AnalyticAt ℂ (fun p : ℂ × ℂ ↦ p.2) p₀ :=
  (ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt p₀

/-- The first coordinate germ `z₁` at `p₀ : ℂ × ℂ`. -/
noncomputable def coordX (p₀ : ℂ × ℂ) : AnalyticGerm2 p₀ :=
  TauCeti.analyticGerms.ofAnalyticAt (fun p : ℂ × ℂ ↦ p.1) (analyticAt_fst p₀)

/-- Unfolding lemma for `coordX p₀`. -/
theorem coordX_def (p₀ : ℂ × ℂ) :
    coordX p₀ = TauCeti.analyticGerms.ofAnalyticAt (fun p : ℂ × ℂ ↦ p.1) (analyticAt_fst p₀) :=
  (rfl)

@[simp]
theorem germEval_coordX (p₀ : ℂ × ℂ) : germEval p₀ (coordX p₀) = p₀.1 :=
  germEval_ofAnalyticAt p₀ (fun p : ℂ × ℂ ↦ p.1) (analyticAt_fst p₀)

/-- The second coordinate germ `z₂` at `p₀ : ℂ × ℂ`. -/
noncomputable def coordY (p₀ : ℂ × ℂ) : AnalyticGerm2 p₀ :=
  TauCeti.analyticGerms.ofAnalyticAt (fun p : ℂ × ℂ ↦ p.2) (analyticAt_snd p₀)

/-- Unfolding lemma for `coordY p₀`. -/
theorem coordY_def (p₀ : ℂ × ℂ) :
    coordY p₀ = TauCeti.analyticGerms.ofAnalyticAt (fun p : ℂ × ℂ ↦ p.2) (analyticAt_snd p₀) :=
  (rfl)

@[simp]
theorem germEval_coordY (p₀ : ℂ × ℂ) : germEval p₀ (coordY p₀) = p₀.2 :=
  germEval_ofAnalyticAt p₀ (fun p : ℂ × ℂ ↦ p.2) (analyticAt_snd p₀)

/-- The centered first coordinate germ `z₁ - p₀.1` at `p₀ : ℂ × ℂ`. -/
noncomputable def shiftedCoordX (p₀ : ℂ × ℂ) : AnalyticGerm2 p₀ :=
  coordX p₀ - algebraMap ℂ (AnalyticGerm2 p₀) p₀.1

/-- Unfolding lemma for `shiftedCoordX p₀`. -/
theorem shiftedCoordX_def (p₀ : ℂ × ℂ) :
    shiftedCoordX p₀ = coordX p₀ - algebraMap ℂ (AnalyticGerm2 p₀) p₀.1 :=
  (rfl)

@[simp]
theorem germEval_shiftedCoordX (p₀ : ℂ × ℂ) : germEval p₀ (shiftedCoordX p₀) = 0 := by
  simp [shiftedCoordX_def]

/-- The centered second coordinate germ `z₂ - p₀.2` at `p₀ : ℂ × ℂ`. -/
noncomputable def shiftedCoordY (p₀ : ℂ × ℂ) : AnalyticGerm2 p₀ :=
  coordY p₀ - algebraMap ℂ (AnalyticGerm2 p₀) p₀.2

/-- Unfolding lemma for `shiftedCoordY p₀`. -/
theorem shiftedCoordY_def (p₀ : ℂ × ℂ) :
    shiftedCoordY p₀ = coordY p₀ - algebraMap ℂ (AnalyticGerm2 p₀) p₀.2 :=
  (rfl)

@[simp]
theorem germEval_shiftedCoordY (p₀ : ℂ × ℂ) : germEval p₀ (shiftedCoordY p₀) = 0 := by
  simp [shiftedCoordY_def]

/-- The shifted monomial germ `(z₁ - p₀.1)^a * (z₂ - p₀.2)^b` at `p₀`. -/
noncomputable def shiftedMonomial (p₀ : ℂ × ℂ) (a b : ℕ) : AnalyticGerm2 p₀ :=
  shiftedCoordX p₀ ^ a * shiftedCoordY p₀ ^ b

/-- Unfolding lemma for `shiftedMonomial p₀ a b`. -/
theorem shiftedMonomial_def (p₀ : ℂ × ℂ) (a b : ℕ) :
    shiftedMonomial p₀ a b = shiftedCoordX p₀ ^ a * shiftedCoordY p₀ ^ b :=
  (rfl)

/-- Analyticity of the complex exponential of a linear form on `ℂ × ℂ`. -/
theorem analyticAt_expLinear (p₀ : ℂ × ℂ) (c₁ c₂ : ℂ) :
    AnalyticAt ℂ (fun p : ℂ × ℂ ↦ Complex.exp (c₁ * p.1 + c₂ * p.2)) p₀ :=
  ((analyticAt_const.mul ((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt p₀)).add
    (analyticAt_const.mul ((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt p₀))).cexp

/-- The exponential germ `exp(c₁ * z₁ + c₂ * z₂)` at `p₀ : ℂ × ℂ`. -/
noncomputable def expGerm (p₀ : ℂ × ℂ) (c₁ c₂ : ℂ) : AnalyticGerm2 p₀ :=
  TauCeti.analyticGerms.ofAnalyticAt
    (fun p : ℂ × ℂ ↦ Complex.exp (c₁ * p.1 + c₂ * p.2))
    (analyticAt_expLinear p₀ c₁ c₂)

/-- Unfolding lemma for `expGerm p₀ c₁ c₂`. -/
theorem expGerm_def (p₀ : ℂ × ℂ) (c₁ c₂ : ℂ) :
    expGerm p₀ c₁ c₂ =
      TauCeti.analyticGerms.ofAnalyticAt
        (fun p : ℂ × ℂ ↦ Complex.exp (c₁ * p.1 + c₂ * p.2))
        (analyticAt_expLinear p₀ c₁ c₂) :=
  (rfl)

@[simp]
theorem germEval_expGerm (p₀ : ℂ × ℂ) (c₁ c₂ : ℂ) :
    germEval p₀ (expGerm p₀ c₁ c₂) = Complex.exp (c₁ * p₀.1 + c₂ * p₀.2) :=
  germEval_ofAnalyticAt p₀ _ (analyticAt_expLinear p₀ c₁ c₂)

theorem isUnit_expGerm (p₀ : ℂ × ℂ) (c₁ c₂ : ℂ) : IsUnit (expGerm p₀ c₁ c₂) := by
  rw [isUnit_germ_iff, germEval_expGerm]
  exact Complex.exp_ne_zero _

@[simp]
theorem expGerm_zero_zero (p₀ : ℂ × ℂ) : expGerm p₀ 0 0 = 1 := by
  rw [expGerm_def, ← TauCeti.analyticGerms.ofAnalyticAt_one]
  refine TauCeti.analyticGerms.ofAnalyticAt_congr (.of_forall fun p ↦ ?_)
  simp

theorem expGerm_add (p₀ : ℂ × ℂ) (c₁ c₂ d₁ d₂ : ℂ) :
    expGerm p₀ (c₁ + d₁) (c₂ + d₂) = expGerm p₀ c₁ c₂ * expGerm p₀ d₁ d₂ := by
  rw [expGerm_def, expGerm_def, expGerm_def, ← TauCeti.analyticGerms.ofAnalyticAt_mul]
  refine TauCeti.analyticGerms.ofAnalyticAt_congr (.of_forall fun p ↦ ?_)
  dsimp only [Pi.mul_apply]
  rw [← Complex.exp_add]
  congr 1
  ring

/-! ### Partial derivations on `AnalyticGerm2` -/

/-- Directional Fréchet derivative of an analytic function at `p₀` is analytic at `p₀`. -/
theorem analyticAt_fderiv_apply {f : ℂ × ℂ → ℂ} {p₀ : ℂ × ℂ}
    (hf : AnalyticAt ℂ f p₀) (v : ℂ × ℂ) :
    AnalyticAt ℂ (fun x ↦ fderiv ℂ f x v) p₀ :=
  ((ContinuousLinearMap.apply ℂ ℂ v).analyticAt _).comp hf.fderiv

private theorem fderiv_apply_eventuallyEq {f g : ℂ × ℂ → ℂ} {p₀ : ℂ × ℂ}
    (h : f =ᶠ[𝓝 p₀] g) (v : ℂ × ℂ) :
    (fun x ↦ fderiv ℂ f x v) =ᶠ[𝓝 p₀] (fun x ↦ fderiv ℂ g x v) := by
  filter_upwards [h.eventuallyEq_nhds] with x hx
  rw [hx.fderiv_eq]

private noncomputable def dirDerivFun (p₀ v : ℂ × ℂ) (f : ℂ × ℂ → ℂ) : AnalyticGerm2 p₀ := by
  classical
  exact if hf : AnalyticAt ℂ f p₀ then
    TauCeti.analyticGerms.ofAnalyticAt (fun x ↦ fderiv ℂ f x v) (analyticAt_fderiv_apply hf v)
  else 0

private theorem dirDerivFun_ofAnalyticAt {p₀ v : ℂ × ℂ} {f : ℂ × ℂ → ℂ}
    (hf : AnalyticAt ℂ f p₀) :
    dirDerivFun p₀ v f =
      TauCeti.analyticGerms.ofAnalyticAt (fun x ↦ fderiv ℂ f x v)
        (analyticAt_fderiv_apply hf v) := by
  classical
  simp [dirDerivFun, hf]

private theorem dirDerivFun_congr {p₀ v : ℂ × ℂ} {f g : ℂ × ℂ → ℂ} (hfg : f =ᶠ[𝓝 p₀] g) :
    dirDerivFun p₀ v f = dirDerivFun p₀ v g := by
  classical
  by_cases hf : AnalyticAt ℂ f p₀
  · have hg : AnalyticAt ℂ g p₀ := hf.congr hfg
    rw [dirDerivFun_ofAnalyticAt hf, dirDerivFun_ofAnalyticAt hg]
    exact TauCeti.analyticGerms.ofAnalyticAt_congr (fderiv_apply_eventuallyEq hfg v)
  · have hg : ¬ AnalyticAt ℂ g p₀ := fun hg ↦ hf (hg.congr hfg.symm)
    simp [dirDerivFun, hf, hg]

private noncomputable def dirDerivToFun (p₀ v : ℂ × ℂ) (φ : AnalyticGerm2 p₀) :
    AnalyticGerm2 p₀ :=
  (φ : Germ (𝓝 p₀) ℂ).liftOn (dirDerivFun p₀ v) (fun _ _ hfg ↦ dirDerivFun_congr hfg)

private theorem dirDerivToFun_ofAnalyticAt (p₀ v : ℂ × ℂ) (f : ℂ × ℂ → ℂ)
    (hf : AnalyticAt ℂ f p₀) :
    dirDerivToFun p₀ v (TauCeti.analyticGerms.ofAnalyticAt f hf) = dirDerivFun p₀ v f := by
  dsimp only [dirDerivToFun]
  rw [TauCeti.analyticGerms.coe_ofAnalyticAt]
  rfl

/-- Directional derivation along `v : ℂ × ℂ` on `AnalyticGerm2 p₀`. -/
noncomputable def dirDeriv (p₀ : ℂ × ℂ) (v : ℂ × ℂ) :
    Derivation ℂ (AnalyticGerm2 p₀) (AnalyticGerm2 p₀) where
  toFun := dirDerivToFun p₀ v
  map_add' φ ψ := by
    obtain ⟨f, hf, rfl⟩ := TauCeti.analyticGerms.exists_ofAnalyticAt φ
    obtain ⟨g, hg, rfl⟩ := TauCeti.analyticGerms.exists_ofAnalyticAt ψ
    rw [← TauCeti.analyticGerms.ofAnalyticAt_add, dirDerivToFun_ofAnalyticAt,
      dirDerivToFun_ofAnalyticAt, dirDerivToFun_ofAnalyticAt,
      dirDerivFun_ofAnalyticAt (hf.add hg), dirDerivFun_ofAnalyticAt hf,
      dirDerivFun_ofAnalyticAt hg, ← TauCeti.analyticGerms.ofAnalyticAt_add]
    refine TauCeti.analyticGerms.ofAnalyticAt_congr ?_
    filter_upwards [hf.eventually_analyticAt, hg.eventually_analyticAt] with x hfx hgx
    simp [fderiv_add hfx.differentiableAt hgx.differentiableAt]
  map_smul' c φ := by
    obtain ⟨f, hf, rfl⟩ := TauCeti.analyticGerms.exists_ofAnalyticAt φ
    rw [← TauCeti.analyticGerms.ofAnalyticAt_smul, RingHom.id_apply,
      dirDerivToFun_ofAnalyticAt, dirDerivToFun_ofAnalyticAt,
      dirDerivFun_ofAnalyticAt (hf.const_smul (c := c)), dirDerivFun_ofAnalyticAt hf,
      ← TauCeti.analyticGerms.ofAnalyticAt_smul]
    refine TauCeti.analyticGerms.ofAnalyticAt_congr ?_
    filter_upwards [hf.eventually_analyticAt] with x hfx
    simp [fderiv_const_smul hfx.differentiableAt c]
  map_one_eq_zero' := by
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [← TauCeti.analyticGerms.ofAnalyticAt_one, dirDerivToFun_ofAnalyticAt,
      dirDerivFun_ofAnalyticAt (f := (1 : ℂ × ℂ → ℂ)) analyticAt_const,
      ← TauCeti.analyticGerms.ofAnalyticAt_zero]
    refine TauCeti.analyticGerms.ofAnalyticAt_congr (.of_forall fun x ↦ ?_)
    simp
  leibniz' φ ψ := by
    obtain ⟨f, hf, rfl⟩ := TauCeti.analyticGerms.exists_ofAnalyticAt φ
    obtain ⟨g, hg, rfl⟩ := TauCeti.analyticGerms.exists_ofAnalyticAt ψ
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [← TauCeti.analyticGerms.ofAnalyticAt_mul, dirDerivToFun_ofAnalyticAt,
      dirDerivToFun_ofAnalyticAt, dirDerivToFun_ofAnalyticAt,
      dirDerivFun_ofAnalyticAt (hf.mul hg), dirDerivFun_ofAnalyticAt hg,
      dirDerivFun_ofAnalyticAt hf, smul_eq_mul, smul_eq_mul,
      ← TauCeti.analyticGerms.ofAnalyticAt_mul, ← TauCeti.analyticGerms.ofAnalyticAt_mul,
      ← TauCeti.analyticGerms.ofAnalyticAt_add]
    refine TauCeti.analyticGerms.ofAnalyticAt_congr ?_
    filter_upwards [hf.eventually_analyticAt, hg.eventually_analyticAt] with x hfx hgx
    simp [fderiv_mul hfx.differentiableAt hgx.differentiableAt]

private theorem dirDeriv_def (p₀ : ℂ × ℂ) (v : ℂ × ℂ) (φ : AnalyticGerm2 p₀) :
    dirDeriv p₀ v φ = dirDerivToFun p₀ v φ :=
  (rfl)

@[simp]
theorem dirDeriv_ofAnalyticAt (p₀ : ℂ × ℂ) (v : ℂ × ℂ) (f : ℂ × ℂ → ℂ)
    (hf : AnalyticAt ℂ f p₀) :
    dirDeriv p₀ v (TauCeti.analyticGerms.ofAnalyticAt f hf) =
      TauCeti.analyticGerms.ofAnalyticAt (fun x ↦ fderiv ℂ f x v)
        (analyticAt_fderiv_apply hf v) := by
  rw [dirDeriv_def, dirDerivToFun_ofAnalyticAt, dirDerivFun_ofAnalyticAt hf]

/-- Directional derivations on `AnalyticGerm2 p₀` commute by Schwarz's theorem. -/
theorem dirDeriv_comm (p₀ : ℂ × ℂ) (v w : ℂ × ℂ) (φ : AnalyticGerm2 p₀) :
    dirDeriv p₀ v (dirDeriv p₀ w φ) = dirDeriv p₀ w (dirDeriv p₀ v φ) := by
  obtain ⟨f, hf, rfl⟩ := TauCeti.analyticGerms.exists_ofAnalyticAt φ
  rw [dirDeriv_ofAnalyticAt, dirDeriv_ofAnalyticAt, dirDeriv_ofAnalyticAt, dirDeriv_ofAnalyticAt]
  refine TauCeti.analyticGerms.ofAnalyticAt_congr ?_
  filter_upwards [hf.eventually_analyticAt] with x hx
  have h1 : fderiv ℂ (fun y ↦ fderiv ℂ f y w) x v = fderiv ℂ (fderiv ℂ f) x v w := by
    have hcomp := ((ContinuousLinearMap.apply ℂ ℂ w).hasFDerivAt.comp x
      hx.fderiv.differentiableAt.hasFDerivAt).fderiv
    exact congrArg (fun L : (ℂ × ℂ) →L[ℂ] ℂ ↦ L v) hcomp
  have h2 : fderiv ℂ (fun y ↦ fderiv ℂ f y v) x w = fderiv ℂ (fderiv ℂ f) x w v := by
    have hcomp := ((ContinuousLinearMap.apply ℂ ℂ v).hasFDerivAt.comp x
      hx.fderiv.differentiableAt.hasFDerivAt).fderiv
    exact congrArg (fun L : (ℂ × ℂ) →L[ℂ] ℂ ↦ L w) hcomp
  rw [h1, h2, hx.contDiffAt.isSymmSndFDerivAt_of_omega.eq v w]

/-- Partial differentiation with respect to the first variable `x` on `AnalyticGerm2 p₀`. -/
noncomputable def partialX (p₀ : ℂ × ℂ) : Derivation ℂ (AnalyticGerm2 p₀) (AnalyticGerm2 p₀) :=
  dirDeriv p₀ (1, 0)

/-- Unfolding lemma for `partialX p₀`. -/
theorem partialX_def (p₀ : ℂ × ℂ) :
    partialX p₀ = dirDeriv p₀ (1, 0) :=
  (rfl)

/-- Partial differentiation with respect to the second variable `y` on `AnalyticGerm2 p₀`. -/
noncomputable def partialY (p₀ : ℂ × ℂ) : Derivation ℂ (AnalyticGerm2 p₀) (AnalyticGerm2 p₀) :=
  dirDeriv p₀ (0, 1)

/-- Unfolding lemma for `partialY p₀`. -/
theorem partialY_def (p₀ : ℂ × ℂ) :
    partialY p₀ = dirDeriv p₀ (0, 1) :=
  (rfl)

@[simp]
theorem partialX_ofAnalyticAt (p₀ : ℂ × ℂ) (f : ℂ × ℂ → ℂ) (hf : AnalyticAt ℂ f p₀) :
    partialX p₀ (TauCeti.analyticGerms.ofAnalyticAt f hf) =
      TauCeti.analyticGerms.ofAnalyticAt (fun x ↦ fderiv ℂ f x (1, 0))
        (analyticAt_fderiv_apply hf (1, 0)) :=
  dirDeriv_ofAnalyticAt p₀ (1, 0) f hf

@[simp]
theorem partialY_ofAnalyticAt (p₀ : ℂ × ℂ) (f : ℂ × ℂ → ℂ) (hf : AnalyticAt ℂ f p₀) :
    partialY p₀ (TauCeti.analyticGerms.ofAnalyticAt f hf) =
      TauCeti.analyticGerms.ofAnalyticAt (fun x ↦ fderiv ℂ f x (0, 1))
        (analyticAt_fderiv_apply hf (0, 1)) :=
  dirDeriv_ofAnalyticAt p₀ (0, 1) f hf

theorem partialX_mul (p₀ : ℂ × ℂ) (φ ψ : AnalyticGerm2 p₀) :
    partialX p₀ (φ * ψ) = φ * partialX p₀ ψ + ψ * partialX p₀ φ := by
  simp [Derivation.leibniz, smul_eq_mul]

theorem partialY_mul (p₀ : ℂ × ℂ) (φ ψ : AnalyticGerm2 p₀) :
    partialY p₀ (φ * ψ) = φ * partialY p₀ ψ + ψ * partialY p₀ φ := by
  simp [Derivation.leibniz, smul_eq_mul]

theorem partialX_smul (p₀ : ℂ × ℂ) (c : ℂ) (φ : AnalyticGerm2 p₀) :
    partialX p₀ (c • φ) = c • partialX p₀ φ :=
  (partialX p₀).map_smul c φ

theorem partialY_smul (p₀ : ℂ × ℂ) (c : ℂ) (φ : AnalyticGerm2 p₀) :
    partialY p₀ (c • φ) = c • partialY p₀ φ :=
  (partialY p₀).map_smul c φ

/-- Schwarz commutativity of `partialX` and `partialY` on `AnalyticGerm2 p₀`. -/
theorem partialX_partialY_comm (p₀ : ℂ × ℂ) (φ : AnalyticGerm2 p₀) :
    partialX p₀ (partialY p₀ φ) = partialY p₀ (partialX p₀ φ) :=
  dirDeriv_comm p₀ (1, 0) (0, 1) φ

@[simp]
theorem partialX_coordX (p₀ : ℂ × ℂ) : partialX p₀ (coordX p₀) = 1 := by
  rw [coordX_def, partialX_ofAnalyticAt, ← TauCeti.analyticGerms.ofAnalyticAt_one]
  refine TauCeti.analyticGerms.ofAnalyticAt_congr (.of_forall fun x ↦ ?_)
  change (fderiv ℂ (ContinuousLinearMap.fst ℂ ℂ ℂ) x) (1, 0) = 1
  rw [(ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt.fderiv]
  rfl

@[simp]
theorem partialX_coordY (p₀ : ℂ × ℂ) : partialX p₀ (coordY p₀) = 0 := by
  rw [coordY_def, partialX_ofAnalyticAt, ← TauCeti.analyticGerms.ofAnalyticAt_zero]
  refine TauCeti.analyticGerms.ofAnalyticAt_congr (.of_forall fun x ↦ ?_)
  change (fderiv ℂ (ContinuousLinearMap.snd ℂ ℂ ℂ) x) (1, 0) = 0
  rw [(ContinuousLinearMap.snd ℂ ℂ ℂ).hasFDerivAt.fderiv]
  rfl

@[simp]
theorem partialY_coordX (p₀ : ℂ × ℂ) : partialY p₀ (coordX p₀) = 0 := by
  rw [coordX_def, partialY_ofAnalyticAt, ← TauCeti.analyticGerms.ofAnalyticAt_zero]
  refine TauCeti.analyticGerms.ofAnalyticAt_congr (.of_forall fun x ↦ ?_)
  change (fderiv ℂ (ContinuousLinearMap.fst ℂ ℂ ℂ) x) (0, 1) = 0
  rw [(ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt.fderiv]
  rfl

@[simp]
theorem partialY_coordY (p₀ : ℂ × ℂ) : partialY p₀ (coordY p₀) = 1 := by
  rw [coordY_def, partialY_ofAnalyticAt, ← TauCeti.analyticGerms.ofAnalyticAt_one]
  refine TauCeti.analyticGerms.ofAnalyticAt_congr (.of_forall fun x ↦ ?_)
  change (fderiv ℂ (ContinuousLinearMap.snd ℂ ℂ ℂ) x) (0, 1) = 1
  rw [(ContinuousLinearMap.snd ℂ ℂ ℂ).hasFDerivAt.fderiv]
  rfl

@[simp]
theorem partialX_shiftedCoordX (p₀ : ℂ × ℂ) : partialX p₀ (shiftedCoordX p₀) = 1 := by
  simp [shiftedCoordX_def]

@[simp]
theorem partialX_shiftedCoordY (p₀ : ℂ × ℂ) : partialX p₀ (shiftedCoordY p₀) = 0 := by
  simp [shiftedCoordY_def]

@[simp]
theorem partialY_shiftedCoordX (p₀ : ℂ × ℂ) : partialY p₀ (shiftedCoordX p₀) = 0 := by
  simp [shiftedCoordX_def]

@[simp]
theorem partialY_shiftedCoordY (p₀ : ℂ × ℂ) : partialY p₀ (shiftedCoordY p₀) = 1 := by
  simp [shiftedCoordY_def]

private theorem hasFDerivAt_expLinear (c₁ c₂ : ℂ) (x : ℂ × ℂ) :
    HasFDerivAt (fun p : ℂ × ℂ ↦ Complex.exp (c₁ * p.1 + c₂ * p.2))
      (Complex.exp (c₁ * x.1 + c₂ * x.2) •
        (c₁ • ContinuousLinearMap.fst ℂ ℂ ℂ + c₂ • ContinuousLinearMap.snd ℂ ℂ ℂ)) x := by
  have h1 : HasFDerivAt (fun p : ℂ × ℂ ↦ c₁ * p.1) (c₁ • ContinuousLinearMap.fst ℂ ℂ ℂ) x :=
    (ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt.const_mul c₁
  have h2 : HasFDerivAt (fun p : ℂ × ℂ ↦ c₂ * p.2) (c₂ • ContinuousLinearMap.snd ℂ ℂ ℂ) x :=
    (ContinuousLinearMap.snd ℂ ℂ ℂ).hasFDerivAt.const_mul c₂
  exact (h1.add h2).cexp

@[simp]
theorem partialX_expGerm (p₀ : ℂ × ℂ) (c₁ c₂ : ℂ) :
    partialX p₀ (expGerm p₀ c₁ c₂) = c₁ • expGerm p₀ c₁ c₂ := by
  rw [expGerm_def, partialX_ofAnalyticAt, ← TauCeti.analyticGerms.ofAnalyticAt_smul]
  refine TauCeti.analyticGerms.ofAnalyticAt_congr (.of_forall fun x ↦ ?_)
  dsimp only [Pi.smul_apply, smul_eq_mul]
  rw [(hasFDerivAt_expLinear c₁ c₂ x).fderiv]
  simp [mul_comm]

@[simp]
theorem partialY_expGerm (p₀ : ℂ × ℂ) (c₁ c₂ : ℂ) :
    partialY p₀ (expGerm p₀ c₁ c₂) = c₂ • expGerm p₀ c₁ c₂ := by
  rw [expGerm_def, partialY_ofAnalyticAt, ← TauCeti.analyticGerms.ofAnalyticAt_smul]
  refine TauCeti.analyticGerms.ofAnalyticAt_congr (.of_forall fun x ↦ ?_)
  dsimp only [Pi.smul_apply, smul_eq_mul]
  rw [(hasFDerivAt_expLinear c₁ c₂ x).fderiv]
  simp [mul_comm]

/-- Iterated partial derivative operator `∂_x^i ∘ ∂_y^j` on `AnalyticGerm2 p₀`. -/
noncomputable def iterPartial (p₀ : ℂ × ℂ) (i j : ℕ) :
    AnalyticGerm2 p₀ →ₗ[ℂ] AnalyticGerm2 p₀ :=
  (partialX p₀).toLinearMap ^ i * (partialY p₀).toLinearMap ^ j

/-- Unfolding lemma for `iterPartial p₀ i j`. -/
theorem iterPartial_def (p₀ : ℂ × ℂ) (i j : ℕ) :
    iterPartial p₀ i j = (partialX p₀).toLinearMap ^ i * (partialY p₀).toLinearMap ^ j :=
  (rfl)

@[simp]
theorem iterPartial_zero_zero (p₀ : ℂ × ℂ) (φ : AnalyticGerm2 p₀) :
    iterPartial p₀ 0 0 φ = φ := by
  simp [iterPartial_def]

theorem iterPartial_succ_left (p₀ : ℂ × ℂ) (i j : ℕ) (φ : AnalyticGerm2 p₀) :
    iterPartial p₀ (i + 1) j φ = partialX p₀ (iterPartial p₀ i j φ) := by
  simp [iterPartial_def, pow_succ', mul_apply_eq_comp]

theorem iterPartial_succ_right (p₀ : ℂ × ℂ) (i j : ℕ) (φ : AnalyticGerm2 p₀) :
    iterPartial p₀ i (j + 1) φ = partialY p₀ (iterPartial p₀ i j φ) := by
  have hcomm : Commute ((partialX p₀).toLinearMap ^ i) (partialY p₀).toLinearMap :=
    Commute.pow_left (LinearMap.ext fun ψ ↦ partialX_partialY_comm p₀ ψ) i
  calc iterPartial p₀ i (j + 1) φ
      = ((partialX p₀).toLinearMap ^ i * ((partialY p₀).toLinearMap *
          (partialY p₀).toLinearMap ^ j)) φ := by simp [iterPartial_def, pow_succ']
    _ = (((partialX p₀).toLinearMap ^ i * (partialY p₀).toLinearMap) *
          (partialY p₀).toLinearMap ^ j) φ := by rw [mul_assoc]
    _ = (((partialY p₀).toLinearMap * (partialX p₀).toLinearMap ^ i) *
          (partialY p₀).toLinearMap ^ j) φ := by rw [hcomm.eq]
    _ = partialY p₀ (iterPartial p₀ i j φ) := by
      simp [iterPartial_def, mul_assoc, mul_apply_eq_comp]

private theorem derivation_pow_unit_pow {p₀ : ℂ × ℂ}
    (δ : Derivation ℂ (AnalyticGerm2 p₀) (AnalyticGerm2 p₀))
    {u : AnalyticGerm2 p₀} (hu : δ u = 1) (r a : ℕ) :
    (δ.toLinearMap ^ r) (u ^ a) =
      if r ≤ a then ((Nat.descFactorial a r : ℕ) : ℂ) • u ^ (a - r) else 0 := by
  have hpow_single : ∀ k : ℕ, δ (u ^ k) = (k : ℂ) • u ^ (k - 1) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Derivation.leibniz, hu, smul_eq_mul, smul_eq_mul, mul_one, ih,
        Nat.add_sub_cancel]
      cases k with
      | zero => simp
      | succ k =>
        rw [Nat.add_sub_cancel, pow_succ']
        simp only [Nat.cast_add, Nat.cast_one, Algebra.smul_def, map_add, map_one]
        ring
  induction r generalizing a with
  | zero => simp
  | succ r ih =>
    rw [pow_succ', mul_apply_eq_comp, ih]
    split_ifs with h1 h2 h2
    · change δ (((Nat.descFactorial a r : ℕ) : ℂ) • u ^ (a - r)) = _
      rw [δ.map_smul, hpow_single (a - r), ← mul_smul, Nat.descFactorial_succ]
      have hsub : a - r - 1 = a - (r + 1) := by omega
      rw [hsub]
      push_cast
      ring_nf
    · have ha : a = r := by omega
      subst ha
      simp
    · omega
    · simp

private theorem derivation_pow_mul_const {p₀ : ℂ × ℂ}
    (δ : Derivation ℂ (AnalyticGerm2 p₀) (AnalyticGerm2 p₀)) (r : ℕ)
    (φ ψ : AnalyticGerm2 p₀) (hψ : δ ψ = 0) :
    (δ.toLinearMap ^ r) (φ * ψ) = (δ.toLinearMap ^ r) φ * ψ := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ', mul_apply_eq_comp, ih]
    change δ ((δ.toLinearMap ^ r) φ * ψ) = _
    rw [Derivation.leibniz, hψ, smul_eq_mul, smul_eq_mul, mul_zero, zero_add]
    rw [mul_comm ψ, mul_apply_eq_comp]
    rfl

private theorem derivation_pow_const_mul {p₀ : ℂ × ℂ}
    (δ : Derivation ℂ (AnalyticGerm2 p₀) (AnalyticGerm2 p₀)) (r : ℕ)
    (φ ψ : AnalyticGerm2 p₀) (hφ : δ φ = 0) :
    (δ.toLinearMap ^ r) (φ * ψ) = φ * (δ.toLinearMap ^ r) ψ := by
  rw [mul_comm, derivation_pow_mul_const δ r ψ φ hφ, mul_comm]

/-- Explicit formula for `iterPartial p₀ r s` on `shiftedMonomial p₀ a b`. -/
theorem iterPartial_shiftedMonomial (p₀ : ℂ × ℂ) (r s a b : ℕ) :
    iterPartial p₀ r s (shiftedMonomial p₀ a b) =
      if r ≤ a ∧ s ≤ b then
        ((Nat.descFactorial a r * Nat.descFactorial b s : ℕ) : ℂ) •
          shiftedMonomial p₀ (a - r) (b - s)
      else 0 := by
  have hx0 : partialY p₀ (shiftedCoordX p₀ ^ a) = 0 := by
    induction a with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Derivation.leibniz, partialY_shiftedCoordX, smul_eq_mul, smul_eq_mul,
        mul_zero, add_zero, ih, mul_zero]
  have hy0 : partialX p₀ (shiftedCoordY p₀ ^ b) = 0 := by
    induction b with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Derivation.leibniz, partialX_shiftedCoordY, smul_eq_mul, smul_eq_mul,
        mul_zero, add_zero, ih, mul_zero]
  have hy0_pow : partialX p₀ (((partialY p₀).toLinearMap ^ s) (shiftedCoordY p₀ ^ b)) = 0 := by
    induction s with
    | zero => simp [hy0]
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp]
      change partialX p₀ (partialY p₀ (((partialY p₀).toLinearMap ^ k) (shiftedCoordY p₀ ^ b))) = 0
      rw [partialX_partialY_comm, ih, map_zero]
  rw [iterPartial_def, mul_apply_eq_comp, shiftedMonomial_def,
    derivation_pow_const_mul (partialY p₀) s _ _ hx0,
    derivation_pow_mul_const (partialX p₀) r _ _ hy0_pow,
    derivation_pow_unit_pow (partialX p₀) (partialX_shiftedCoordX p₀) r a,
    derivation_pow_unit_pow (partialY p₀) (partialY_shiftedCoordY p₀) s b]
  by_cases h1 : r ≤ a <;> by_cases h2 : s ≤ b <;>
    simp [h1, h2, ← mul_smul, shiftedMonomial_def, mul_comm ((b.descFactorial s : ℕ) : ℂ)]

theorem iterPartial_shiftedMonomial_eq_zero_of_lt_left (p₀ : ℂ × ℂ) {r s a b : ℕ} (hr : a < r) :
    iterPartial p₀ r s (shiftedMonomial p₀ a b) = 0 := by
  rw [iterPartial_shiftedMonomial]
  exact ite_eq_right_iff.mpr (fun h ↦ by omega)

theorem iterPartial_shiftedMonomial_eq_zero_of_lt_right (p₀ : ℂ × ℂ) {r s a b : ℕ} (hs : b < s) :
    iterPartial p₀ r s (shiftedMonomial p₀ a b) = 0 := by
  rw [iterPartial_shiftedMonomial]
  exact ite_eq_right_iff.mpr (fun h ↦ by omega)

@[simp]
theorem iterPartial_shiftedMonomial_self (p₀ : ℂ × ℂ) (a b : ℕ) :
    iterPartial p₀ a b (shiftedMonomial p₀ a b) =
      algebraMap ℂ (AnalyticGerm2 p₀) ((Nat.factorial a * Nat.factorial b : ℕ) : ℂ) := by
  rw [iterPartial_shiftedMonomial, ite_eq_left_iff.mpr (fun h ↦ absurd ⟨le_rfl, le_rfl⟩ h),
    Nat.sub_self, Nat.sub_self, Nat.descFactorial_self, Nat.descFactorial_self]
  simp [shiftedMonomial_def, Algebra.smul_def]

@[simp]
theorem germEval_iterPartial_shiftedMonomial (p₀ : ℂ × ℂ) (r s a b : ℕ) :
    germEval p₀ (iterPartial p₀ r s (shiftedMonomial p₀ a b)) =
      if r = a ∧ s = b then ((Nat.factorial a * Nat.factorial b : ℕ) : ℂ) else 0 := by
  by_cases hra : r = a
  · subst hra
    by_cases hsb : s = b
    · subst hsb
      simp
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.2 hsb), iterPartial_shiftedMonomial]
      split_ifs with hle
      · simp only [germEval_smul, shiftedMonomial_def, map_mul, map_pow, germEval_shiftedCoordX,
          germEval_shiftedCoordY]
        have hpos : 0 < b - s := by omega
        simp [zero_pow hpos.ne']
      · simp
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.1 hra), iterPartial_shiftedMonomial]
    split_ifs with hle
    · simp only [germEval_smul, shiftedMonomial_def, map_mul, map_pow, germEval_shiftedCoordX,
        germEval_shiftedCoordY]
      have hpos : 0 < a - r := by omega
      simp [zero_pow hpos.ne']
    · simp

/-! ### Two-variable differential operator ring `DiffOp2` -/

/-- Two-variable linear differential operators at `p₀ : ℂ × ℂ`, represented as finitely
supported polynomials `∑ (i, j), a_{i,j} ∂_x^i ∂_y^j` with coefficients in `AnalyticGerm2 p₀`. -/
@[ext]
structure DiffOp2 (p₀ : ℂ × ℂ) : Type where
  /-- Finitely supported coefficient family indexed by `(i, j) : ℕ × ℕ`. -/
  coeffs : (ℕ × ℕ) →₀ AnalyticGerm2 p₀

namespace DiffOp2

/-- The `(i, j)`-th coefficient of a two-variable differential operator. -/
def coeff {p₀ : ℂ × ℂ} (D : DiffOp2 p₀) (i j : ℕ) : AnalyticGerm2 p₀ :=
  D.coeffs (i, j)

/-- Unfolding lemma for `DiffOp2.coeff`. -/
theorem coeff_def {p₀ : ℂ × ℂ} (D : DiffOp2 p₀) (i j : ℕ) :
    D.coeff i j = D.coeffs (i, j) :=
  (rfl)

/-- The monomial differential operator `a ∂_x^i ∂_y^j`. -/
noncomputable def monomial (p₀ : ℂ × ℂ) (i j : ℕ) (a : AnalyticGerm2 p₀) : DiffOp2 p₀ :=
  ⟨Finsupp.single (i, j) a⟩

/-- Unfolding lemma for `DiffOp2.monomial`. -/
theorem monomial_def (p₀ : ℂ × ℂ) (i j : ℕ) (a : AnalyticGerm2 p₀) :
    monomial p₀ i j a = ⟨Finsupp.single (i, j) a⟩ :=
  (rfl)

@[simp]
theorem coeff_monomial (p₀ : ℂ × ℂ) (i j k l : ℕ) (a : AnalyticGerm2 p₀) :
    (monomial p₀ i j a).coeff k l = if (i, j) = (k, l) then a else 0 := by
  classical
  simp [coeff_def, monomial_def, Finsupp.single_apply]

@[simp]
theorem monomial_zero (p₀ : ℂ × ℂ) (i j : ℕ) : monomial p₀ i j 0 = ⟨0⟩ := by
  simp [monomial_def]

/-- Left multiplication operator `a` (order zero) in `DiffOp2 p₀`. -/
noncomputable def ofGerm (p₀ : ℂ × ℂ) (a : AnalyticGerm2 p₀) : DiffOp2 p₀ :=
  monomial p₀ 0 0 a

/-- Unfolding lemma for `DiffOp2.ofGerm`. -/
theorem ofGerm_def (p₀ : ℂ × ℂ) (a : AnalyticGerm2 p₀) :
    ofGerm p₀ a = monomial p₀ 0 0 a :=
  (rfl)

/-- The first partial derivative generator `∂_x` in `DiffOp2 p₀`. -/
noncomputable def dx (p₀ : ℂ × ℂ) : DiffOp2 p₀ :=
  monomial p₀ 1 0 1

/-- Unfolding lemma for `DiffOp2.dx`. -/
theorem dx_def (p₀ : ℂ × ℂ) : dx p₀ = monomial p₀ 1 0 1 :=
  (rfl)

/-- The second partial derivative generator `∂_y` in `DiffOp2 p₀`. -/
noncomputable def dy (p₀ : ℂ × ℂ) : DiffOp2 p₀ :=
  monomial p₀ 0 1 1

/-- Unfolding lemma for `DiffOp2.dy`. -/
theorem dy_def (p₀ : ℂ × ℂ) : dy p₀ = monomial p₀ 0 1 1 :=
  (rfl)

noncomputable instance instAddCommGroup (p₀ : ℂ × ℂ) : AddCommGroup (DiffOp2 p₀) where
  zero := ⟨0⟩
  add D₁ D₂ := ⟨D₁.coeffs + D₂.coeffs⟩
  neg D := ⟨-D.coeffs⟩
  sub D₁ D₂ := ⟨D₁.coeffs - D₂.coeffs⟩
  nsmul n D := ⟨n • D.coeffs⟩
  zsmul n D := ⟨n • D.coeffs⟩
  add_assoc _ _ _ := DiffOp2.ext (add_assoc _ _ _)
  zero_add _ := DiffOp2.ext (zero_add _)
  add_zero _ := DiffOp2.ext (add_zero _)
  neg_add_cancel _ := DiffOp2.ext (neg_add_cancel _)
  add_comm _ _ := DiffOp2.ext (add_comm _ _)
  sub_eq_add_neg _ _ := DiffOp2.ext (sub_eq_add_neg _ _)
  nsmul_zero x := by
    change (⟨0 • x.coeffs⟩ : DiffOp2 p₀) = ⟨0⟩
    rw [zero_nsmul]
  nsmul_succ n x := by
    change (⟨(n + 1) • x.coeffs⟩ : DiffOp2 p₀) = ⟨n • x.coeffs + x.coeffs⟩
    rw [succ_nsmul]
  zsmul_zero' x := by
    change (⟨(0 : ℤ) • x.coeffs⟩ : DiffOp2 p₀) = ⟨0⟩
    rw [zero_zsmul]
  zsmul_succ' n x := by
    change (⟨((n + 1 : ℕ) : ℤ) • x.coeffs⟩ : DiffOp2 p₀) = ⟨(n : ℤ) • x.coeffs + x.coeffs⟩
    rw [Nat.cast_succ, add_zsmul, one_zsmul]
  zsmul_neg' n x := by
    change (⟨Int.negSucc n • x.coeffs⟩ : DiffOp2 p₀) = ⟨-(((n + 1 : ℕ) : ℤ) • x.coeffs)⟩
    rw [negSucc_zsmul, natCast_zsmul]

noncomputable instance instModule (p₀ : ℂ × ℂ) : Module ℂ (DiffOp2 p₀) where
  smul c D := ⟨c • D.coeffs⟩
  one_smul _ := DiffOp2.ext (one_smul _ _)
  mul_smul _ _ _ := DiffOp2.ext (mul_smul _ _ _)
  smul_zero _ := DiffOp2.ext (smul_zero _)
  smul_add _ _ _ := DiffOp2.ext (smul_add _ _ _)
  add_smul _ _ _ := DiffOp2.ext (add_smul _ _ _)
  zero_smul x := by
    change (⟨(0 : ℂ) • x.coeffs⟩ : DiffOp2 p₀) = ⟨0⟩
    rw [zero_smul]

@[simp]
theorem coeffs_zero (p₀ : ℂ × ℂ) : (0 : DiffOp2 p₀).coeffs = 0 :=
  (rfl)

@[simp]
theorem coeffs_add (p₀ : ℂ × ℂ) (D₁ D₂ : DiffOp2 p₀) :
    (D₁ + D₂).coeffs = D₁.coeffs + D₂.coeffs :=
  (rfl)

@[simp]
theorem coeffs_smul (p₀ : ℂ × ℂ) (c : ℂ) (D : DiffOp2 p₀) :
    (c • D).coeffs = c • D.coeffs :=
  (rfl)

theorem sum_monomial_eq (p₀ : ℂ × ℂ) (D : DiffOp2 p₀) :
    D = ∑ ij ∈ D.coeffs.support, monomial p₀ ij.1 ij.2 (D.coeff ij.1 ij.2) := by
  refine DiffOp2.ext (Finsupp.ext fun ⟨i, j⟩ ↦ ?_)
  simp only [coeff_def, monomial_def]
  have hsum : (∑ ij ∈ D.coeffs.support, (⟨Finsupp.single ij (D.coeffs ij)⟩ : DiffOp2 p₀)).coeffs =
      ∑ ij ∈ D.coeffs.support, Finsupp.single ij (D.coeffs ij) := by
    induction D.coeffs.support using Finset.induction_on with
    | empty => rw [Finset.sum_empty, Finset.sum_empty, coeffs_zero]
    | @insert x s hx ih =>
      rw [Finset.sum_insert hx, Finset.sum_insert hx, coeffs_add, ih]
  rw [hsum]
  change D.coeffs (i, j) = (D.coeffs.sum Finsupp.single) (i, j)
  rw [Finsupp.sum_single]

/-- Left multiplication endomorphism on `AnalyticGerm2 p₀`. -/
noncomputable def lsmulGerm (p₀ : ℂ × ℂ) (a : AnalyticGerm2 p₀) :
    Module.End ℂ (AnalyticGerm2 p₀) :=
  Algebra.lsmul ℂ ℂ (AnalyticGerm2 p₀) a

@[simp]
theorem lsmulGerm_apply (p₀ : ℂ × ℂ) (a φ : AnalyticGerm2 p₀) :
    lsmulGerm p₀ a φ = a * φ :=
  (rfl)

private theorem derivation_pow_comp_lsmulGerm {p₀ : ℂ × ℂ}
    (δ : Derivation ℂ (AnalyticGerm2 p₀) (AnalyticGerm2 p₀)) (n : ℕ) (b : AnalyticGerm2 p₀) :
    (δ.toLinearMap ^ n) ∘ₗ lsmulGerm p₀ b =
      ∑ s ∈ Finset.range (n + 1),
        (Nat.choose n s : ℂ) •
          (lsmulGerm p₀ ((δ.toLinearMap ^ s) b) ∘ₗ (δ.toLinearMap ^ (n - s))) := by
  induction n with
  | zero =>
    refine LinearMap.ext fun φ ↦ ?_
    simp
  | succ n ih =>
    refine LinearMap.ext fun φ ↦ ?_
    have ihφ := DFunLike.congr_fun ih φ
    simp only [pow_succ', mul_apply_eq_comp, LinearMap.comp_apply, lsmulGerm_apply,
      LinearMap.sum_apply, LinearMap.smul_apply] at ihφ ⊢
    rw [ihφ, map_sum]
    simp only [Derivation.coeFn_coe]
    rw [Finset.sum_range_succ']
    have hsplit : ∀ s ∈ Finset.range n,
        δ ((Nat.choose n (s + 1) : ℂ) • ((δ.toLinearMap ^ (s + 1)) b *
          (δ.toLinearMap ^ (n - (s + 1))) φ)) =
        (Nat.choose n (s + 1) : ℂ) • ((δ.toLinearMap ^ (s + 1)) b *
          (δ.toLinearMap ^ (n - s)) φ) +
        (Nat.choose n (s + 1) : ℂ) • ((δ.toLinearMap ^ (s + 2)) b *
          (δ.toLinearMap ^ (n - (s + 1))) φ) := by
      intro s hs
      have hsn : s < n := Finset.mem_range.1 hs
      rw [δ.map_smul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, smul_add]
      congr 1
      · congr 1
        congr 1
        have hsub : n - s = (n - (s + 1)) + 1 := by omega
        rw [hsub, pow_succ', mul_apply_eq_comp]
        rfl
      · congr 1
        rw [mul_comm]
        congr 1
        have h2 : s + 2 = (s + 1) + 1 := rfl
        rw [h2, pow_succ' (δ.toLinearMap) (s + 1), mul_apply_eq_comp]
        rfl
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    have hzero : δ ((Nat.choose n 0 : ℂ) • ((δ.toLinearMap ^ 0) b *
        (δ.toLinearMap ^ (n - 0)) φ)) =
      (δ.toLinearMap ^ 1) b * (δ.toLinearMap ^ n) φ +
      b * (δ.toLinearMap ^ (n + 1)) φ := by
      simp only [Nat.choose_zero_right, Nat.cast_one, one_smul, pow_zero, one_apply_eq_self,
        Nat.sub_zero, pow_one, Derivation.leibniz, smul_eq_mul, mul_comm, add_comm,
        Derivation.coeFn_coe]
      rw [pow_succ', mul_apply_eq_comp]
      rfl
    rw [hzero]
    rw [Finset.sum_range_succ' (fun s ↦ (Nat.choose (n + 1) s : ℂ) •
      ((δ.toLinearMap ^ s) b * (δ.toLinearMap ^ (n + 1 - s)) φ))]
    rw [Finset.sum_range_succ (fun s ↦ (Nat.choose (n + 1) (s + 1) : ℂ) •
      ((δ.toLinearMap ^ (s + 1)) b * (δ.toLinearMap ^ (n + 1 - (s + 1))) φ))]
    simp only [Nat.choose_zero_right, Nat.cast_one, one_smul, pow_zero, one_apply_eq_self,
      Nat.sub_zero, Nat.choose_self, Nat.sub_self, Nat.succ_sub_succ_eq_sub]
    have hcomb : ∀ s ∈ Finset.range n,
        (Nat.choose (n + 1) (s + 1) : ℂ) •
          ((δ.toLinearMap ^ (s + 1)) b * (δ.toLinearMap ^ (n - s)) φ) =
        (Nat.choose n s : ℂ) •
          ((δ.toLinearMap ^ (s + 1)) b * (δ.toLinearMap ^ (n - s)) φ) +
        (Nat.choose n (s + 1) : ℂ) •
          ((δ.toLinearMap ^ (s + 1)) b * (δ.toLinearMap ^ (n - s)) φ) := by
      intro s _
      rw [Nat.choose_succ_succ, Nat.cast_add, add_smul]
    rw [Finset.sum_congr rfl hcomb, Finset.sum_add_distrib]
    have hshift1 :
        ∑ s ∈ Finset.range (n + 1),
          (Nat.choose n s : ℂ) • ((δ.toLinearMap ^ (s + 1)) b * (δ.toLinearMap ^ (n - s)) φ) =
        ∑ s ∈ Finset.range n,
          (Nat.choose n (s + 1) : ℂ) •
            ((δ.toLinearMap ^ (s + 2)) b * (δ.toLinearMap ^ (n - (s + 1))) φ) +
        (δ.toLinearMap ^ 1) b * (δ.toLinearMap ^ n) φ := by
      rw [Finset.sum_range_succ']
      simp [Nat.add_assoc]
    have hshift2 :
        ∑ s ∈ Finset.range (n + 1),
          (Nat.choose n s : ℂ) • ((δ.toLinearMap ^ (s + 1)) b * (δ.toLinearMap ^ (n - s)) φ) =
        ∑ s ∈ Finset.range n,
          (Nat.choose n s : ℂ) • ((δ.toLinearMap ^ (s + 1)) b * (δ.toLinearMap ^ (n - s)) φ) +
        (δ.toLinearMap ^ (n + 1)) b * φ := by
      rw [Finset.sum_range_succ]
      simp
    have hlhs :
        (∑ s ∈ Finset.range n, (Nat.choose n (s + 1) : ℂ) •
          ((δ.toLinearMap ^ (s + 1)) b * (δ.toLinearMap ^ (n - s)) φ)) +
        (∑ s ∈ Finset.range n, (Nat.choose n (s + 1) : ℂ) •
          ((δ.toLinearMap ^ (s + 2)) b * (δ.toLinearMap ^ (n - (s + 1))) φ)) +
        ((δ.toLinearMap ^ 1) b * (δ.toLinearMap ^ n) φ +
          b * (δ.toLinearMap ^ (n + 1)) φ) =
        (∑ s ∈ Finset.range (n + 1),
          (Nat.choose n s : ℂ) • ((δ.toLinearMap ^ (s + 1)) b * (δ.toLinearMap ^ (n - s)) φ)) +
        (∑ s ∈ Finset.range n, (Nat.choose n (s + 1) : ℂ) •
          ((δ.toLinearMap ^ (s + 1)) b * (δ.toLinearMap ^ (n - s)) φ)) +
        b * (δ.toLinearMap ^ (n + 1)) φ := by
      rw [hshift1]
      abel
    have hrhs :
        (∑ s ∈ Finset.range n, (Nat.choose n s : ℂ) •
          ((δ.toLinearMap ^ (s + 1)) b * (δ.toLinearMap ^ (n - s)) φ)) +
        (∑ s ∈ Finset.range n, (Nat.choose n (s + 1) : ℂ) •
          ((δ.toLinearMap ^ (s + 1)) b * (δ.toLinearMap ^ (n - s)) φ)) +
        (δ.toLinearMap ^ (n + 1)) b * φ +
        b * (δ.toLinearMap ^ (n + 1)) φ =
        (∑ s ∈ Finset.range (n + 1),
          (Nat.choose n s : ℂ) • ((δ.toLinearMap ^ (s + 1)) b * (δ.toLinearMap ^ (n - s)) φ)) +
        (∑ s ∈ Finset.range n, (Nat.choose n (s + 1) : ℂ) •
          ((δ.toLinearMap ^ (s + 1)) b * (δ.toLinearMap ^ (n - s)) φ)) +
        b * (δ.toLinearMap ^ (n + 1)) φ := by
      rw [hshift2]
      abel
    exact hlhs.trans hrhs.symm

private theorem iterPartial_comp_lsmulGerm_comp_iterPartial (p₀ : ℂ × ℂ)
    (i j k l : ℕ) (a b : AnalyticGerm2 p₀) :
    (lsmulGerm p₀ a ∘ₗ iterPartial p₀ i j) * (lsmulGerm p₀ b ∘ₗ iterPartial p₀ k l) =
      ∑ r ∈ Finset.range (i + 1), ∑ s ∈ Finset.range (j + 1),
        lsmulGerm p₀
          ((Nat.choose i r * Nat.choose j s : ℂ) • (a * iterPartial p₀ r s b)) ∘ₗ
          iterPartial p₀ (i - r + k) (j - s + l) := by
  have hcomm_xy : ∀ u v : ℕ,
      Commute ((partialX p₀).toLinearMap ^ u) ((partialY p₀).toLinearMap ^ v) :=
    fun u v ↦ Commute.pow_right (Commute.pow_left
      (LinearMap.ext fun ψ ↦ partialX_partialY_comm p₀ ψ) u) v
  have hcomp_iter : ∀ u₁ v₁ u₂ v₂ : ℕ,
      iterPartial p₀ u₁ v₁ * iterPartial p₀ u₂ v₂ = iterPartial p₀ (u₁ + u₂) (v₁ + v₂) := by
    intro u₁ v₁ u₂ v₂
    simp only [iterPartial_def, pow_add]
    calc ((partialX p₀).toLinearMap ^ u₁ * (partialY p₀).toLinearMap ^ v₁) *
          ((partialX p₀).toLinearMap ^ u₂ * (partialY p₀).toLinearMap ^ v₂)
        = (partialX p₀).toLinearMap ^ u₁ *
            (((partialY p₀).toLinearMap ^ v₁ * (partialX p₀).toLinearMap ^ u₂) *
              (partialY p₀).toLinearMap ^ v₂) := by simp [mul_assoc]
      _ = (partialX p₀).toLinearMap ^ u₁ *
            (((partialX p₀).toLinearMap ^ u₂ * (partialY p₀).toLinearMap ^ v₁) *
              (partialY p₀).toLinearMap ^ v₂) := by rw [(hcomm_xy u₂ v₁).symm.eq]
      _ = ((partialX p₀).toLinearMap ^ u₁ * (partialX p₀).toLinearMap ^ u₂) *
            ((partialY p₀).toLinearMap ^ v₁ * (partialY p₀).toLinearMap ^ v₂) := by simp [mul_assoc]
  refine LinearMap.ext fun φ ↦ ?_
  simp only [mul_apply_eq_comp, LinearMap.comp_apply, lsmulGerm_apply, LinearMap.sum_apply,
    iterPartial_def]
  have hy_step : ((partialY p₀).toLinearMap ^ j) (b * ((partialX p₀).toLinearMap ^ k)
      (((partialY p₀).toLinearMap ^ l) φ)) =
      ∑ s ∈ Finset.range (j + 1), (Nat.choose j s : ℂ) •
        (((partialY p₀).toLinearMap ^ s) b *
          ((partialY p₀).toLinearMap ^ (j - s))
            (((partialX p₀).toLinearMap ^ k) (((partialY p₀).toLinearMap ^ l) φ))) := by
    have h := DFunLike.congr_fun (derivation_pow_comp_lsmulGerm (partialY p₀) j b)
      (((partialX p₀).toLinearMap ^ k) (((partialY p₀).toLinearMap ^ l) φ))
    simpa [LinearMap.sum_apply, LinearMap.smul_apply] using h
  rw [hy_step, map_sum]
  have hx_step : ∀ s ∈ Finset.range (j + 1),
      ((partialX p₀).toLinearMap ^ i) ((Nat.choose j s : ℂ) •
        (((partialY p₀).toLinearMap ^ s) b *
          ((partialY p₀).toLinearMap ^ (j - s))
            (((partialX p₀).toLinearMap ^ k) (((partialY p₀).toLinearMap ^ l) φ)))) =
      ∑ r ∈ Finset.range (i + 1),
        ((Nat.choose i r * Nat.choose j s : ℂ) •
          (((partialX p₀).toLinearMap ^ r) (((partialY p₀).toLinearMap ^ s) b) *
            ((partialX p₀).toLinearMap ^ (i - r + k))
              (((partialY p₀).toLinearMap ^ (j - s + l)) φ))) := by
    intro s _
    rw [map_smul]
    have h := DFunLike.congr_fun
      (derivation_pow_comp_lsmulGerm (partialX p₀) i (((partialY p₀).toLinearMap ^ s) b))
      (((partialY p₀).toLinearMap ^ (j - s))
        (((partialX p₀).toLinearMap ^ k) (((partialY p₀).toLinearMap ^ l) φ)))
    simp only [LinearMap.comp_apply, lsmulGerm_apply, LinearMap.sum_apply,
      LinearMap.smul_apply] at h
    rw [h, Finset.smul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← mul_smul, mul_comm (Nat.choose j s : ℂ)]
    congr 2
    have htail : (((partialX p₀).toLinearMap ^ (i - r))
        (((partialY p₀).toLinearMap ^ (j - s))
          (((partialX p₀).toLinearMap ^ k) (((partialY p₀).toLinearMap ^ l) φ)))) =
        (((partialX p₀).toLinearMap ^ (i - r + k))
          (((partialY p₀).toLinearMap ^ (j - s + l)) φ)) := by
      have h1 := DFunLike.congr_fun (hcomp_iter (i - r) (j - s) k l) φ
      simpa [iterPartial_def, mul_apply_eq_comp] using h1
    rw [htail]
  rw [Finset.sum_congr rfl hx_step, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  simp only [Algebra.smul_def]
  ring

/-- The `ℂ`-linear action map `DiffOp2 p₀ →ₗ[ℂ] Module.End ℂ (AnalyticGerm2 p₀)`. -/
noncomputable def toEndLinear (p₀ : ℂ × ℂ) :
    DiffOp2 p₀ →ₗ[ℂ] Module.End ℂ (AnalyticGerm2 p₀) where
  toFun D := D.coeffs.sum fun ij a ↦ lsmulGerm p₀ a ∘ₗ iterPartial p₀ ij.1 ij.2
  map_add' D₁ D₂ := by
    simp only [coeffs_add]
    refine Finsupp.sum_add_index' (fun _ ↦ LinearMap.ext fun _ ↦ by simp)
      (fun _ a₁ a₂ ↦ LinearMap.ext fun φ ↦ ?_)
    simp [add_mul]
  map_smul' c D := by
    simp only [coeffs_smul, RingHom.id_apply]
    rw [Finsupp.sum_smul_index' (fun _ ↦ LinearMap.ext fun _ ↦ by simp), Finsupp.smul_sum]
    refine Finset.sum_congr rfl fun ij _ ↦ LinearMap.ext fun φ ↦ ?_
    simp [Algebra.smul_def, mul_assoc]

@[simp]
theorem toEndLinear_monomial (p₀ : ℂ × ℂ) (i j : ℕ) (a : AnalyticGerm2 p₀) :
    toEndLinear p₀ (monomial p₀ i j a) = lsmulGerm p₀ a ∘ₗ iterPartial p₀ i j := by
  refine LinearMap.ext fun φ ↦ ?_
  simp [toEndLinear, monomial_def]

/-- Faithfulness of the linear action `toEndLinear p₀` on `AnalyticGerm2 p₀`. -/
theorem toEndLinear_injective (p₀ : ℂ × ℂ) : Function.Injective (toEndLinear p₀) := by
  rw [injective_iff_map_eq_zero]
  intro D hD
  by_contra hne
  have hsupp : D.coeffs.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty, ne_eq, Finsupp.support_eq_empty]
    exact fun h0 ↦ hne (DiffOp2.ext h0)
  obtain ⟨⟨a, b⟩, hab_mem, hab_min⟩ :=
    Finset.exists_min_image D.coeffs.support (fun ij ↦ ij.1 + ij.2) hsupp
  have heval : toEndLinear p₀ D (shiftedMonomial p₀ a b) =
      ((Nat.factorial a * Nat.factorial b : ℕ) : ℂ) • D.coeff a b := by
    simp only [toEndLinear, LinearMap.coe_mk, AddHom.coe_mk, Finsupp.sum, LinearMap.sum_apply,
      LinearMap.comp_apply]
    rw [Finset.sum_eq_single (a, b)]
    · rw [lsmulGerm_apply, iterPartial_shiftedMonomial_self, Algebra.smul_def, mul_comm, coeff_def]
    · intro ⟨i, j⟩ hij hne_ij
      have hle : a + b ≤ i + j := hab_min (i, j) hij
      by_cases hia : a < i
      · rw [lsmulGerm_apply, iterPartial_shiftedMonomial_eq_zero_of_lt_left p₀ hia, mul_zero]
      · by_cases hjb : b < j
        · rw [lsmulGerm_apply, iterPartial_shiftedMonomial_eq_zero_of_lt_right p₀ hjb, mul_zero]
        · exfalso
          apply hne_ij
          ext <;> dsimp only <;> omega
    · intro hnot
      exact absurd hab_mem hnot
  rw [hD, LinearMap.zero_apply] at heval
  have hfac : ((Nat.factorial a * Nat.factorial b : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast Nat.mul_ne_zero (Nat.factorial_ne_zero a) (Nat.factorial_ne_zero b)
  have hcoeff0 : D.coeff a b = 0 := by
    have h1 := congrArg (((Nat.factorial a * Nat.factorial b : ℕ) : ℂ)⁻¹ • ·) heval.symm
    rw [smul_zero, smul_smul, inv_mul_cancel₀ hfac, one_smul] at h1
    exact h1
  exact Finsupp.notMem_support_iff.2 hcoeff0 hab_mem

/-- Ore/Weyl multiplication on `DiffOp2 p₀`. -/
noncomputable def mul (p₀ : ℂ × ℂ) (D₁ D₂ : DiffOp2 p₀) : DiffOp2 p₀ :=
  D₁.coeffs.sum fun ij a ↦ D₂.coeffs.sum fun kl b ↦
    ∑ r ∈ Finset.range (ij.1 + 1), ∑ s ∈ Finset.range (ij.2 + 1),
      monomial p₀ (ij.1 - r + kl.1) (ij.2 - s + kl.2)
        ((Nat.choose ij.1 r * Nat.choose ij.2 s : ℂ) • (a * iterPartial p₀ r s b))

theorem toEndLinear_mul (p₀ : ℂ × ℂ) (D₁ D₂ : DiffOp2 p₀) :
    toEndLinear p₀ (mul p₀ D₁ D₂) = toEndLinear p₀ D₁ * toEndLinear p₀ D₂ := by
  have hleft : toEndLinear p₀ D₁ =
      ∑ ij ∈ D₁.coeffs.support, lsmulGerm p₀ (D₁.coeffs ij) ∘ₗ iterPartial p₀ ij.1 ij.2 := rfl
  have hright : toEndLinear p₀ D₂ =
      ∑ kl ∈ D₂.coeffs.support, lsmulGerm p₀ (D₂.coeffs kl) ∘ₗ iterPartial p₀ kl.1 kl.2 := rfl
  simp only [mul, Finsupp.sum, map_sum]
  rw [hleft, hright, Finset.sum_mul]
  refine Finset.sum_congr rfl fun ij _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun kl _ ↦ ?_
  simp only [toEndLinear_monomial]
  exact (iterPartial_comp_lsmulGerm_comp_iterPartial p₀ ij.1 ij.2 kl.1 kl.2
    (D₁.coeffs ij) (D₂.coeffs kl)).symm

theorem toEndLinear_one_monomial (p₀ : ℂ × ℂ) :
    toEndLinear p₀ (monomial p₀ 0 0 1) = 1 := by
  rw [toEndLinear_monomial]
  ext φ
  simp

noncomputable instance instRing (p₀ : ℂ × ℂ) : Ring (DiffOp2 p₀) where
  toAddCommGroup := instAddCommGroup p₀
  one := monomial p₀ 0 0 1
  mul := mul p₀
  mul_assoc D₁ D₂ D₃ := toEndLinear_injective p₀ (by
    change toEndLinear p₀ (mul p₀ (mul p₀ D₁ D₂) D₃) = toEndLinear p₀ (mul p₀ D₁ (mul p₀ D₂ D₃))
    rw [toEndLinear_mul, toEndLinear_mul, toEndLinear_mul, toEndLinear_mul, mul_assoc])
  one_mul D := toEndLinear_injective p₀ (by
    change toEndLinear p₀ (mul p₀ (monomial p₀ 0 0 1) D) = toEndLinear p₀ D
    rw [toEndLinear_mul, toEndLinear_one_monomial, one_mul])
  mul_one D := toEndLinear_injective p₀ (by
    change toEndLinear p₀ (mul p₀ D (monomial p₀ 0 0 1)) = toEndLinear p₀ D
    rw [toEndLinear_mul, toEndLinear_one_monomial, mul_one])
  left_distrib D₁ D₂ D₃ := toEndLinear_injective p₀ (by
    change toEndLinear p₀ (mul p₀ D₁ (D₂ + D₃)) =
      toEndLinear p₀ (mul p₀ D₁ D₂ + mul p₀ D₁ D₃)
    rw [map_add, toEndLinear_mul, toEndLinear_mul, toEndLinear_mul, map_add, left_distrib])
  right_distrib D₁ D₂ D₃ := toEndLinear_injective p₀ (by
    change toEndLinear p₀ (mul p₀ (D₁ + D₂) D₃) =
      toEndLinear p₀ (mul p₀ D₁ D₃ + mul p₀ D₂ D₃)
    rw [map_add, toEndLinear_mul, toEndLinear_mul, toEndLinear_mul, map_add, right_distrib])
  zero_mul D := toEndLinear_injective p₀ (by
    change toEndLinear p₀ (mul p₀ 0 D) = toEndLinear p₀ 0
    rw [toEndLinear_mul, map_zero, zero_mul])
  mul_zero D := toEndLinear_injective p₀ (by
    change toEndLinear p₀ (mul p₀ D 0) = toEndLinear p₀ 0
    rw [toEndLinear_mul, map_zero, mul_zero])

theorem toEndLinear_one (p₀ : ℂ × ℂ) :
    toEndLinear p₀ 1 = 1 :=
  toEndLinear_one_monomial p₀

theorem toEndLinear_algebraMap (p₀ : ℂ × ℂ) (c : ℂ) :
    toEndLinear p₀ (c • (1 : DiffOp2 p₀)) = algebraMap ℂ (Module.End ℂ (AnalyticGerm2 p₀)) c := by
  rw [map_smul, toEndLinear_one, Algebra.algebraMap_eq_smul_one]

noncomputable instance instAlgebra (p₀ : ℂ × ℂ) : Algebra ℂ (DiffOp2 p₀) where
  algebraMap :=
    { toFun := fun c ↦ c • (1 : DiffOp2 p₀)
      map_zero' := zero_smul _ _
      map_one' := one_smul _ _
      map_add' := fun c₁ c₂ ↦ add_smul c₁ c₂ _
      map_mul' := fun c₁ c₂ ↦ toEndLinear_injective p₀ (by
        change toEndLinear p₀ ((c₁ * c₂) • (1 : DiffOp2 p₀)) =
          toEndLinear p₀ (mul p₀ (c₁ • (1 : DiffOp2 p₀)) (c₂ • (1 : DiffOp2 p₀)))
        rw [toEndLinear_mul, toEndLinear_algebraMap, toEndLinear_algebraMap,
          toEndLinear_algebraMap, map_mul]) }
  commutes' c D := toEndLinear_injective p₀ (by
    change toEndLinear p₀ (mul p₀ (c • (1 : DiffOp2 p₀)) D) =
      toEndLinear p₀ (mul p₀ D (c • (1 : DiffOp2 p₀)))
    rw [toEndLinear_mul, toEndLinear_mul, toEndLinear_algebraMap, Algebra.commutes])
  smul_def' c D := toEndLinear_injective p₀ (by
    change toEndLinear p₀ (c • D) = toEndLinear p₀ (mul p₀ (c • (1 : DiffOp2 p₀)) D)
    rw [map_smul, toEndLinear_mul, toEndLinear_algebraMap, Algebra.smul_def])

/-- Canonical `ℂ`-algebra homomorphism from `DiffOp2 p₀` to `Module.End ℂ (AnalyticGerm2 p₀)`. -/
noncomputable def toEnd (p₀ : ℂ × ℂ) :
    DiffOp2 p₀ →ₐ[ℂ] Module.End ℂ (AnalyticGerm2 p₀) where
  toFun := toEndLinear p₀
  map_one' := toEndLinear_one p₀
  map_mul' := fun D₁ D₂ ↦ toEndLinear_mul p₀ D₁ D₂
  map_zero' := (toEndLinear p₀).map_zero
  map_add' := (toEndLinear p₀).map_add
  commutes' := toEndLinear_algebraMap p₀

/-- Unfolding lemma for `DiffOp2.toEnd`. -/
theorem toEnd_def (p₀ : ℂ × ℂ) (D : DiffOp2 p₀) :
    toEnd p₀ D = toEndLinear p₀ D :=
  (rfl)

@[simp]
theorem toEnd_monomial (p₀ : ℂ × ℂ) (i j : ℕ) (a : AnalyticGerm2 p₀) (φ : AnalyticGerm2 p₀) :
    toEnd p₀ (monomial p₀ i j a) φ = a * iterPartial p₀ i j φ := by
  rw [toEnd_def, toEndLinear_monomial]
  rfl

@[simp]
theorem toEnd_ofGerm (p₀ : ℂ × ℂ) (a φ : AnalyticGerm2 p₀) :
    toEnd p₀ (ofGerm p₀ a) φ = a * φ := by
  simp [ofGerm_def]

@[simp]
theorem toEnd_dx (p₀ : ℂ × ℂ) (φ : AnalyticGerm2 p₀) :
    toEnd p₀ (dx p₀) φ = partialX p₀ φ := by
  simp [dx_def, iterPartial_def]

@[simp]
theorem toEnd_dy (p₀ : ℂ × ℂ) (φ : AnalyticGerm2 p₀) :
    toEnd p₀ (dy p₀) φ = partialY p₀ φ := by
  simp [dy_def, iterPartial_def]

/-- Faithfulness of the action `DiffOp2.toEnd p₀` on `AnalyticGerm2 p₀`. -/
theorem toEnd_injective (p₀ : ℂ × ℂ) : Function.Injective (toEnd p₀) :=
  toEndLinear_injective p₀

/-- Two operators in `DiffOp2 p₀` with identical action on `AnalyticGerm2 p₀` are equal. -/
theorem eq_of_toEnd_apply_eq (p₀ : ℂ × ℂ) {D₁ D₂ : DiffOp2 p₀}
    (h : ∀ φ : AnalyticGerm2 p₀, toEnd p₀ D₁ φ = toEnd p₀ D₂ φ) :
    D₁ = D₂ :=
  toEnd_injective p₀ (LinearMap.ext h)

/-- Commutativity `∂_x * ∂_y = ∂_y * ∂_x` in `DiffOp2 p₀`. -/
theorem dx_dy_comm (p₀ : ℂ × ℂ) : dx p₀ * dy p₀ = dy p₀ * dx p₀ := by
  apply eq_of_toEnd_apply_eq p₀
  intro φ
  simp [mul_apply_eq_comp, partialX_partialY_comm]

/-- Weyl commutation relation `∂_x * a = a * ∂_x + ∂_x(a)` in `DiffOp2 p₀`. -/
theorem dx_mul_ofGerm (p₀ : ℂ × ℂ) (a : AnalyticGerm2 p₀) :
    dx p₀ * ofGerm p₀ a = ofGerm p₀ a * dx p₀ + ofGerm p₀ (partialX p₀ a) := by
  apply eq_of_toEnd_apply_eq p₀
  intro φ
  simp [mul_apply_eq_comp, add_comm, mul_comm]

/-- Weyl commutation relation `∂_y * a = a * ∂_y + ∂_y(a)` in `DiffOp2 p₀`. -/
theorem dy_mul_ofGerm (p₀ : ℂ × ℂ) (a : AnalyticGerm2 p₀) :
    dy p₀ * ofGerm p₀ a = ofGerm p₀ a * dy p₀ + ofGerm p₀ (partialY p₀ a) := by
  apply eq_of_toEnd_apply_eq p₀
  intro φ
  simp [mul_apply_eq_comp, add_comm, mul_comm]

/-- Every monomial `monomial p₀ i j a` equals `ofGerm p₀ a * dx p₀ ^ i * dy p₀ ^ j`. -/
theorem monomial_eq_ofGerm_mul_dx_pow_mul_dy_pow (p₀ : ℂ × ℂ) (i j : ℕ) (a : AnalyticGerm2 p₀) :
    monomial p₀ i j a = ofGerm p₀ a * dx p₀ ^ i * dy p₀ ^ j := by
  apply eq_of_toEnd_apply_eq p₀
  intro φ
  have hdx : ∀ (k : ℕ) (ψ : AnalyticGerm2 p₀),
      toEnd p₀ (dx p₀ ^ k) ψ = ((partialX p₀).toLinearMap ^ k) ψ := by
    intro k ψ
    induction k generalizing ψ with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', map_mul, mul_apply_eq_comp, toEnd_dx, ih, pow_succ', mul_apply_eq_comp]
      rfl
  have hdy : ∀ (l : ℕ) (ψ : AnalyticGerm2 p₀),
      toEnd p₀ (dy p₀ ^ l) ψ = ((partialY p₀).toLinearMap ^ l) ψ := by
    intro l ψ
    induction l generalizing ψ with
    | zero => simp
    | succ l ih =>
      rw [pow_succ', map_mul, mul_apply_eq_comp, toEnd_dy, ih, pow_succ', mul_apply_eq_comp]
      rfl
  rw [toEnd_monomial, map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, hdy, hdx,
    toEnd_ofGerm, iterPartial_def, mul_apply_eq_comp]

/-- Total differential order `max_{(i,j) ∈ supp(D)} (i + j)` of an operator in `DiffOp2 p₀`. -/
def order {p₀ : ℂ × ℂ} (D : DiffOp2 p₀) : ℕ :=
  D.coeffs.support.sup fun ij ↦ ij.1 + ij.2

/-- Unfolding lemma for `DiffOp2.order`. -/
theorem order_def {p₀ : ℂ × ℂ} (D : DiffOp2 p₀) :
    D.order = D.coeffs.support.sup fun ij ↦ ij.1 + ij.2 :=
  (rfl)

@[simp]
theorem order_zero (p₀ : ℂ × ℂ) : (0 : DiffOp2 p₀).order = 0 := by
  rw [order_def]
  exact Finset.sup_empty

theorem order_monomial_le (p₀ : ℂ × ℂ) (i j : ℕ) (a : AnalyticGerm2 p₀) :
    (monomial p₀ i j a).order ≤ i + j := by
  rw [order_def, monomial_def]
  refine Finset.sup_le fun kl hkl ↦ ?_
  have heq := Finsupp.support_single_subset hkl
  rw [Finset.mem_singleton] at heq
  subst heq
  exact le_rfl

private theorem partialX_pow_mem_differentialOperators (p₀ : ℂ × ℂ) (i : ℕ) :
    (partialX p₀).toLinearMap ^ i ∈
      TauCeti.differentialOperators ℂ (AnalyticGerm2 p₀) (AnalyticGerm2 p₀) (AnalyticGerm2 p₀)
        i := by
  induction i with
  | zero =>
    exact LinearMap.restrictScalars_mem_differentialOperators_zero (LinearMap.id)
  | succ i ih =>
    rw [pow_succ', Module.End.mul_eq_comp]
    simpa [Nat.add_comm] using
      TauCeti.comp_mem_differentialOperators (partialX p₀).mem_differentialOperators_one ih

private theorem partialY_pow_mem_differentialOperators (p₀ : ℂ × ℂ) (j : ℕ) :
    (partialY p₀).toLinearMap ^ j ∈
      TauCeti.differentialOperators ℂ (AnalyticGerm2 p₀) (AnalyticGerm2 p₀) (AnalyticGerm2 p₀)
        j := by
  induction j with
  | zero =>
    exact LinearMap.restrictScalars_mem_differentialOperators_zero (LinearMap.id)
  | succ j ih =>
    rw [pow_succ', Module.End.mul_eq_comp]
    simpa [Nat.add_comm] using
      TauCeti.comp_mem_differentialOperators (partialY p₀).mem_differentialOperators_one ih

/-- Every operator `D : DiffOp2 p₀` acts as a Grothendieck differential operator of order at
most `D.order` on `AnalyticGerm2 p₀`. -/
theorem toEnd_mem_differentialOperators (p₀ : ℂ × ℂ) (D : DiffOp2 p₀) :
    toEnd p₀ D ∈
      TauCeti.differentialOperators ℂ (AnalyticGerm2 p₀) (AnalyticGerm2 p₀) (AnalyticGerm2 p₀)
        D.order := by
  rw [toEnd_def]
  simp only [toEndLinear, LinearMap.coe_mk, AddHom.coe_mk, Finsupp.sum]
  refine Submodule.sum_mem _ fun ij hij ↦ ?_
  have hle : ij.1 + ij.2 ≤ D.order := Finset.le_sup (f := fun kl : ℕ × ℕ ↦ kl.1 + kl.2) hij
  refine TauCeti.differentialOperators_mono hle ?_
  have hsmul : lsmulGerm p₀ (D.coeffs ij) ∘ₗ iterPartial p₀ ij.1 ij.2 =
      D.coeffs ij • iterPartial p₀ ij.1 ij.2 := by
    ext φ; rfl
  rw [hsmul]
  refine TauCeti.smul_mem_differentialOperators (D.coeffs ij) ?_
  rw [iterPartial_def, Module.End.mul_eq_comp]
  exact TauCeti.comp_mem_differentialOperators
    (partialX_pow_mem_differentialOperators p₀ ij.1)
    (partialY_pow_mem_differentialOperators p₀ ij.2)

end DiffOp2

/-! ### Two-by-two matrix differential operators -/

/-- The ring of `2 × 2` matrices with entries in `DiffOp2 p₀`. -/
abbrev MatrixDiffOp2 (p₀ : ℂ × ℂ) : Type :=
  Matrix (Fin 2) (Fin 2) (DiffOp2 p₀)

namespace MatrixDiffOp2

/-- Action of a `2 × 2` matrix differential operator on column vectors
`Fin 2 → AnalyticGerm2 p₀`. -/
noncomputable def mulVecAction (p₀ : ℂ × ℂ) (M : MatrixDiffOp2 p₀)
    (v : Fin 2 → AnalyticGerm2 p₀) : Fin 2 → AnalyticGerm2 p₀ :=
  fun i ↦ ∑ j : Fin 2, DiffOp2.toEnd p₀ (M i j) (v j)

/-- Unfolding lemma for `MatrixDiffOp2.mulVecAction`. -/
theorem mulVecAction_def (p₀ : ℂ × ℂ) (M : MatrixDiffOp2 p₀) (v : Fin 2 → AnalyticGerm2 p₀) :
    mulVecAction p₀ M v = fun i ↦ ∑ j : Fin 2, DiffOp2.toEnd p₀ (M i j) (v j) :=
  (rfl)

@[simp]
theorem mulVecAction_apply (p₀ : ℂ × ℂ) (M : MatrixDiffOp2 p₀)
    (v : Fin 2 → AnalyticGerm2 p₀) (i : Fin 2) :
    mulVecAction p₀ M v i = ∑ j : Fin 2, DiffOp2.toEnd p₀ (M i j) (v j) :=
  (rfl)

@[simp]
theorem mulVecAction_zero (p₀ : ℂ × ℂ) (v : Fin 2 → AnalyticGerm2 p₀) :
    mulVecAction p₀ 0 v = 0 := by
  ext i
  simp [mulVecAction_apply]

@[simp]
theorem mulVecAction_one (p₀ : ℂ × ℂ) (v : Fin 2 → AnalyticGerm2 p₀) :
    mulVecAction p₀ 1 v = v := by
  ext i
  fin_cases i <;> simp [mulVecAction_apply, Fin.sum_univ_two]

@[simp]
theorem mulVecAction_add (p₀ : ℂ × ℂ) (M N : MatrixDiffOp2 p₀) (v : Fin 2 → AnalyticGerm2 p₀) :
    mulVecAction p₀ (M + N) v = mulVecAction p₀ M v + mulVecAction p₀ N v := by
  ext i
  simp [mulVecAction_apply, Finset.sum_add_distrib]

@[simp]
theorem mulVecAction_sub (p₀ : ℂ × ℂ) (M N : MatrixDiffOp2 p₀) (v : Fin 2 → AnalyticGerm2 p₀) :
    mulVecAction p₀ (M - N) v = mulVecAction p₀ M v - mulVecAction p₀ N v := by
  ext i
  simp [mulVecAction_apply, Finset.sum_sub_distrib]

@[simp]
theorem mulVecAction_smul (p₀ : ℂ × ℂ) (c : ℂ) (M : MatrixDiffOp2 p₀)
    (v : Fin 2 → AnalyticGerm2 p₀) :
    mulVecAction p₀ (c • M) v = c • mulVecAction p₀ M v := by
  ext i
  simp [mulVecAction_apply]

@[simp]
theorem mulVecAction_mul (p₀ : ℂ × ℂ) (M N : MatrixDiffOp2 p₀) (v : Fin 2 → AnalyticGerm2 p₀) :
    mulVecAction p₀ (M * N) v = mulVecAction p₀ M (mulVecAction p₀ N v) := by
  ext i
  simp only [mulVecAction_apply, Matrix.mul_apply, map_sum, LinearMap.sum_apply, map_mul,
    mul_apply_eq_comp]
  rw [Finset.sum_comm]

/-- Canonical `ℂ`-algebra homomorphism from `MatrixDiffOp2 p₀` to
`Module.End ℂ (Fin 2 → AnalyticGerm2 p₀)`. -/
noncomputable def toEnd (p₀ : ℂ × ℂ) :
    MatrixDiffOp2 p₀ →ₐ[ℂ] Module.End ℂ (Fin 2 → AnalyticGerm2 p₀) where
  toFun M :=
    { toFun := mulVecAction p₀ M
      map_add' := fun v w ↦ by
        ext i; simp [mulVecAction_apply, Finset.sum_add_distrib]
      map_smul' := fun c v ↦ by
        ext i; simp [mulVecAction_apply] }
  map_one' := LinearMap.ext (mulVecAction_one p₀)
  map_mul' M N := LinearMap.ext (mulVecAction_mul p₀ M N)
  map_zero' := LinearMap.ext (mulVecAction_zero p₀)
  map_add' M N := LinearMap.ext (mulVecAction_add p₀ M N)
  commutes' c := LinearMap.ext fun v ↦ by
    ext i
    fin_cases i <;> simp [Matrix.algebraMap_eq_diagonal, mulVecAction_apply, Fin.sum_univ_two,
      Algebra.smul_def]

/-- Unfolding lemma for `MatrixDiffOp2.toEnd`. -/
theorem toEnd_def (p₀ : ℂ × ℂ) (M : MatrixDiffOp2 p₀) :
    toEnd p₀ M =
      { toFun := mulVecAction p₀ M
        map_add' := fun v w ↦ by
          ext i; simp [mulVecAction_apply, Finset.sum_add_distrib]
        map_smul' := fun c v ↦ by
          ext i; simp [mulVecAction_apply] } :=
  (rfl)

@[simp]
theorem toEnd_apply (p₀ : ℂ × ℂ) (M : MatrixDiffOp2 p₀) (v : Fin 2 → AnalyticGerm2 p₀) :
    toEnd p₀ M v = mulVecAction p₀ M v :=
  (rfl)

/-- Faithfulness of the matrix differential operator action: if `M` annihilates every vector
of analytic germs, then `M = 0`. -/
theorem eq_of_mulVecAction_eq_zero (p₀ : ℂ × ℂ) {M : MatrixDiffOp2 p₀}
    (h : ∀ v : Fin 2 → AnalyticGerm2 p₀, mulVecAction p₀ M v = 0) :
    M = 0 := by
  refine Matrix.ext fun i j ↦ DiffOp2.toEnd_injective p₀ (LinearMap.ext fun φ ↦ Subtype.ext ?_)
  have hi := congrFun (h (Pi.single j φ)) i
  fin_cases j
  · simp only [mulVecAction_apply, Fin.sum_univ_two, Fin.zero_eta, Fin.isValue,
      Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), map_zero,
      LinearMap.zero_apply, add_zero, Matrix.zero_apply, Pi.zero_apply] at hi ⊢
    exact congrArg Subtype.val hi
  · simp only [mulVecAction_apply, Fin.sum_univ_two, Fin.mk_one, Fin.isValue,
      Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), map_zero,
      LinearMap.zero_apply, zero_add, Matrix.zero_apply, Pi.zero_apply] at hi ⊢
    exact congrArg Subtype.val hi

/-- Uniqueness of matrix differential operators with the same action on
`Fin 2 → AnalyticGerm2 p₀`. -/
theorem eq_of_mulVecAction_eq (p₀ : ℂ × ℂ) {M N : MatrixDiffOp2 p₀}
    (h : ∀ v : Fin 2 → AnalyticGerm2 p₀, mulVecAction p₀ M v = mulVecAction p₀ N v) :
    M = N := by
  rw [← sub_eq_zero]
  exact eq_of_mulVecAction_eq_zero p₀ fun v ↦ by
    rw [mulVecAction_sub, h v, sub_self]

/-- Faithfulness of `MatrixDiffOp2.toEnd p₀`. -/
theorem toEnd_injective (p₀ : ℂ × ℂ) : Function.Injective (toEnd p₀) := by
  rw [injective_iff_map_eq_zero]
  intro M hM
  exact eq_of_mulVecAction_eq_zero p₀ fun v ↦ DFunLike.congr_fun hM v

/-- Action of a `2 × 2` matrix differential operator on pairs
`AnalyticGerm2 p₀ × AnalyticGerm2 p₀`. -/
noncomputable def prodAction (p₀ : ℂ × ℂ) (M : MatrixDiffOp2 p₀)
    (v : AnalyticGerm2 p₀ × AnalyticGerm2 p₀) : AnalyticGerm2 p₀ × AnalyticGerm2 p₀ :=
  (DiffOp2.toEnd p₀ (M 0 0) v.1 + DiffOp2.toEnd p₀ (M 0 1) v.2,
   DiffOp2.toEnd p₀ (M 1 0) v.1 + DiffOp2.toEnd p₀ (M 1 1) v.2)

/-- Unfolding lemma for `MatrixDiffOp2.prodAction`. -/
theorem prodAction_def (p₀ : ℂ × ℂ) (M : MatrixDiffOp2 p₀)
    (v : AnalyticGerm2 p₀ × AnalyticGerm2 p₀) :
    prodAction p₀ M v =
      (DiffOp2.toEnd p₀ (M 0 0) v.1 + DiffOp2.toEnd p₀ (M 0 1) v.2,
       DiffOp2.toEnd p₀ (M 1 0) v.1 + DiffOp2.toEnd p₀ (M 1 1) v.2) :=
  (rfl)

/-- Faithfulness of `MatrixDiffOp2.prodAction`: if `M` annihilates every pair of analytic germs,
then `M = 0`. -/
theorem eq_of_prodAction_eq_zero (p₀ : ℂ × ℂ) {M : MatrixDiffOp2 p₀}
    (h : ∀ v : AnalyticGerm2 p₀ × AnalyticGerm2 p₀, prodAction p₀ M v = 0) :
    M = 0 := by
  refine Matrix.ext fun i j ↦ ?_
  apply DiffOp2.toEnd_injective p₀
  ext φ
  fin_cases i <;> fin_cases j
  · simpa [prodAction_def] using congrArg Prod.fst (h (φ, 0))
  · simpa [prodAction_def] using congrArg Prod.fst (h (0, φ))
  · simpa [prodAction_def] using congrArg Prod.snd (h (φ, 0))
  · simpa [prodAction_def] using congrArg Prod.snd (h (0, φ))

end MatrixDiffOp2

end Papers.arxiv_0804_0117
