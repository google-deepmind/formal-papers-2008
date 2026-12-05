module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D. Bambusi, A. Carati, T. Penati, "Boundary
   effects on the dynamics of chains of coupled oscillators", arXiv:0802.2211,
   https://arxiv.org/abs/0802.2211, DOI: https://doi.org/10.1088/0951-7715/22/4/013. Original
   paper copyright (c) 2008 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_0802_2211.HomogeneousPolynomials

import Mathlib.Analysis.Calculus.ContDiff.CPolynomial
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Harmonic Flow and the Homological Equation Solver (`0 ≤ a < 1 / 3`)

This module formalizes the unperturbed harmonic flow, explicit integral formulas for the unperturbed
homological operator `L₀⁻¹` and normal-form projector `Q₂`, and the midpoint-centered Neumann series
homological equation solver for degrees `3` (`j = 1`) and `4` (`j = 2`) across the full range
`0 ≤ a < 1 / 3` from Sections 3.2 and 3.4 of Bambusi, Carati, and Penati (`arXiv:0802.2211v1`),
under standard Lean axioms:

1. **Rescaled quadratic Hamiltonian and `H₀₀` harmonic flow** (`hamH0Rescaled`, `harmonicFlow`):
   modewise `2π`-periodic isometric symplectomorphism `Ψ^t`, commutation with `reflectPhase`,
   skew-symmetric invariance, and Hamilton's equation `d/dt(Ψ^t z) = X_{H₀₀}(Ψ^t z)`.
2. **Unperturbed homological inverses and resonant projector** (`homologL0Inv1`, `normalFormProj2`,
   `homologL0Inv2`): explicit `0..π` integral operators on `H^1_{s,σ}` and `H^2_{s,σ}`, solving
   `{H₀₀, L₀⁻¹ f} = f` (degree `3`) and `{H₀₀, L₀⁻¹ f} = f - Q₂ f` with `IsInNormalForm (Q₂ f)`
   (degree `4`), together with `N, s, σ`-independent vector-field norm bounds.
3. **Midpoint-centered Neumann homological solver for `0 ≤ a < 1 / 3`** (`homologSol1`,
   `homologSol2`, `homologSol1_eq_sub`): splitting `hamH0Rescaled` around the midpoint frequency
   `(1 + √(1 + 4 a)) / 2`, proving strict contraction `homologicalRatio a < 1` for all
   `0 ≤ a < 1 / 3`, uniqueness, `reflectPhase` invariance, and the first-order splitting identity
   `χ₁ = L₀⁻¹ f₁ - (L₀ + L₁)⁻¹ ({H₀ - H₀₀, L₀⁻¹ f₁})` (`(3.63)`).

## Main declarations

* `Papers.«arxiv-0802.2211».hamH0Rescaled`, `harmonicFlow`: rescaled quadratic Hamiltonian and
  `H₀₀` linear isometric symplectic flow.
* `Papers.«arxiv-0802.2211».homologL0Inv1`, `normalFormProj2`, `homologL0Inv2`: unperturbed
  homological inverses and resonant normal-form projector.
* `Papers.«arxiv-0802.2211».homologicalMidpoint`, `homologicalRatio`, `homologicalConst`,
  `homologSol1`, `homologSol2`, `homologSol1_eq_sub`: Neumann homological solvers across
  `0 ≤ a < 1 / 3`, `N, s, σ`-independent norm bounds, reflection symmetry preservation, and
  first-order remainder decomposition.

## Source correspondence

* Homological equation `(3.31)` and Lemma 3.3 (`(3.32)`–`(3.43)`) in Section 3.2.
* First-order splitting `(3.63)` in Section 3.4.

## Implementation notes

* The linear flow `Ψ^t` of `X_{H₀₀}(p̂, q̂) = (-q̂, p̂)` rotates each Fourier mode with fundamental
  period `2π`. Using the half-period symmetry `Ψ^π(z) = -z` on degree-`3` and degree-`4`
  homogeneous polynomials together with centering the quadratic frequency split at
  `(1 + √(1 + 4 a)) / 2` yields Neumann convergence and the explicit `N, s, σ`-independent bound
  `homologicalConst a` across `0 ≤ a < 1 / 3`.
-/

public section

namespace Papers.arxiv_0802_2211

open Set Filter Topology intervalIntegral
open scoped RealInnerProductSpace

/-! ### 1. Rescaled Quadratic Hamiltonian and `H₀₀` Harmonic Flow -/

section HarmonicFlow

/-- Rescaled quadratic Hamiltonian `H₀(a) ∘ fromRescaledFourier`:
`∑_k ω_k (p̂_k² + q̂_k²) / 2`. -/
noncomputable def hamH0Rescaled (N : ℕ) (s σ a : ℝ) (ha : 0 ≤ a) (z : PhaseSpace N s σ) : ℝ :=
  hamH0 a (fromRescaledFourier N s σ a ha z)

lemma hamH0Rescaled_def (N : ℕ) (s σ a : ℝ) (ha : 0 ≤ a) (z : PhaseSpace N s σ) :
    hamH0Rescaled N s σ a ha z = hamH0 a (fromRescaledFourier N s σ a ha z) := by rfl

theorem hamH0Rescaled_eq_sum_coeff (N : ℕ) (s σ a : ℝ) (ha : 0 ≤ a) (z : PhaseSpace N s σ) :
    hamH0Rescaled N s σ a ha z =
      ∑ k : LatticeIdx N, modeFreq N a k.1 * ((z.1.coeff k) ^ 2 + (z.2.coeff k) ^ 2) / 2 :=
  hamH0_fromRescaledFourier a ha z

private theorem isHomogHamClass_diag_quad {N : ℕ} {s σ : ℝ} (c : LatticeIdx N → ℝ) :
    IsHomogHamClass N s σ 0 (fun z : PhaseSpace N s σ ↦
      ∑ k : LatticeIdx N, c k * ((z.1.coeff k) ^ 2 + (z.2.coeff k) ^ 2) / 2) := by
  let L1 : LatticeIdx N → PhaseSpace N s σ →L[ℝ] ℝ := fun k ↦
    LinearMap.toContinuousLinearMap ⟨⟨fun y ↦ y.1.coeff k, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  let L2 : LatticeIdx N → PhaseSpace N s σ →L[ℝ] ℝ := fun k ↦
    LinearMap.toContinuousLinearMap ⟨⟨fun y ↦ y.2.coeff k, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  let mul2 : ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ ℝ) ℝ :=
    ContinuousMultilinearMap.mkPiRing ℝ (Fin 2) (1 : ℝ)
  let quad (L : PhaseSpace N s σ →L[ℝ] ℝ) :
      ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ PhaseSpace N s σ) ℝ :=
    mul2.compContinuousLinearMap (fun _ ↦ L)
  let S : ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ PhaseSpace N s σ) ℝ :=
    ∑ k : LatticeIdx N, (c k / 2) • (quad (L1 k) + quad (L2 k))
  refine IsHomogHamClass.of_continuousMultilinear S fun z ↦ ?_
  simp only [S, quad, mul2, sum_apply, smul_apply, add_apply,
    ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.mkPiRing_apply, Fin.prod_univ_two, smul_eq_mul, L1, L2,
    LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private theorem hamiltonianVectorField_diag_quad_symm {N : ℕ} {s σ : ℝ} (c : LatticeIdx N → ℝ)
    (z : PhaseSpace N s σ) :
    (phaseSymplecticForm N s σ).hamiltonianVectorField
      (fun y : PhaseSpace N s σ ↦
        ∑ k : LatticeIdx N, c k * ((y.1.coeff k) ^ 2 + (y.2.coeff k) ^ 2) / 2) z =
      ⟨⟨fun k ↦ -c k * z.2.coeff k⟩, ⟨fun k ↦ c k * z.1.coeff k⟩⟩ := by
  let L1 : LatticeIdx N → PhaseSpace N s σ →L[ℝ] ℝ := fun k ↦
    LinearMap.toContinuousLinearMap ⟨⟨fun y ↦ y.1.coeff k, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  let L2 : LatticeIdx N → PhaseSpace N s σ →L[ℝ] ℝ := fun k ↦
    LinearMap.toContinuousLinearMap ⟨⟨fun y ↦ y.2.coeff k, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  have hsum := HasFDerivAt.sum (u := Finset.univ) fun (k : LatticeIdx N) _ ↦
    ((((L1 k).hasFDerivAt (x := z)).pow 2).add (((L2 k).hasFDerivAt (x := z)).pow 2)).const_mul
      (c k / 2)
  have hfun : (∑ k : LatticeIdx N, fun y : PhaseSpace N s σ ↦
      (c k / 2) * (((fun x ↦ (L1 k x) ^ 2) + (fun x ↦ (L2 k x) ^ 2)) y)) =
      fun y ↦ ∑ k : LatticeIdx N, c k * ((y.1.coeff k) ^ 2 + (y.2.coeff k) ^ 2) / 2 := by
    ext y; simp only [Finset.sum_apply, Pi.add_apply]
    exact Finset.sum_congr rfl fun k _ ↦ by dsimp [L1, L2]; ring
  rw [hfun] at hsum
  symm; rw [(phaseSymplecticForm N s σ).eq_hamiltonianVectorField_iff, hsum.fderiv]; intro v
  simp only [phaseSymplecticForm_apply, sum_apply, smul_apply, add_apply, nsmul_eq_mul,
    smul_eq_mul, Nat.cast_ofNat]
  refine Finset.sum_congr rfl fun k _ ↦ ?_; dsimp [L1, L2]; ring

/-- `hamH00` belongs to `IsHomogHamClass N s σ 0`. -/
theorem isHomogHamClass_hamH00 (N : ℕ) (s σ : ℝ) :
    IsHomogHamClass N s σ 0 (hamH00 (N := N) (s := s) (σ := σ)) := by
  rw [show (hamH00 (N := N) (s := s) (σ := σ)) =
      fun z ↦ ∑ k : LatticeIdx N, 1 * ((z.1.coeff k) ^ 2 + (z.2.coeff k) ^ 2) / 2 from
    funext fun z ↦ by rw [hamH00_eq_sum_coeff]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
  exact isHomogHamClass_diag_quad (fun _ ↦ 1)

/-- `hamH0Rescaled` belongs to `IsHomogHamClass N s σ 0`. -/
theorem isHomogHamClass_hamH0Rescaled (N : ℕ) (s σ a : ℝ) (ha : 0 ≤ a) :
    IsHomogHamClass N s σ 0 (hamH0Rescaled N s σ a ha) := by
  rw [show hamH0Rescaled N s σ a ha =
      fun z ↦ ∑ k : LatticeIdx N, modeFreq N a k.1 * ((z.1.coeff k) ^ 2 + (z.2.coeff k) ^ 2) / 2
    from funext (hamH0Rescaled_eq_sum_coeff N s σ a ha)]
  exact isHomogHamClass_diag_quad (fun k ↦ modeFreq N a k.1)

/-- `hamH0Rescaled` is `ContDiff ℝ ⊤`. -/
theorem contDiff_hamH0Rescaled (N : ℕ) (s σ a : ℝ) (ha : 0 ≤ a) :
    ContDiff ℝ ⊤ (hamH0Rescaled N s σ a ha) :=
  (isHomogHamClass_hamH0Rescaled N s σ a ha).contDiff

/-- Explicit Fourier-mode formula for the Hamiltonian vector field of `hamH0Rescaled`. -/
theorem hamiltonianVectorField_hamH0Rescaled (N : ℕ) (s σ a : ℝ) (ha : 0 ≤ a)
    (z : PhaseSpace N s σ) :
    (phaseSymplecticForm N s σ).hamiltonianVectorField (hamH0Rescaled N s σ a ha) z =
      ⟨⟨fun k ↦ -modeFreq N a k.1 * z.2.coeff k⟩, ⟨fun k ↦ modeFreq N a k.1 * z.1.coeff k⟩⟩ := by
  rw [show hamH0Rescaled N s σ a ha =
      fun y ↦ ∑ k : LatticeIdx N, modeFreq N a k.1 * ((y.1.coeff k) ^ 2 + (y.2.coeff k) ^ 2) / 2
    from funext (hamH0Rescaled_eq_sum_coeff N s σ a ha)]
  exact hamiltonianVectorField_diag_quad_symm (fun k ↦ modeFreq N a k.1) z

private lemma reflectPhase_coeff_of_site {N : ℕ} {s σ : ℝ} (u v : WeightedSeq N s σ)
    (huv : ∀ j, toSiteSeq u j = -toSiteSeq v (reflectIdx N j)) (k : LatticeIdx N) :
    u.coeff k = if 1 ≤ k.1 then v.coeff k else -v.coeff k := by
  let eR : LatticeIdx N ≃ LatticeIdx N :=
    ⟨reflectIdx N, reflectIdx N, reflectIdx_reflectIdx N, reflectIdx_reflectIdx N⟩
  rw [← ofSiteSeq_toSiteSeq u, ← ofSiteSeq_toSiteSeq v, ofSiteSeq_coeff, ofSiteSeq_coeff,
    ← Equiv.sum_comp eR]
  have h1 : (∑ x : LatticeIdx N, toSiteSeq u (eR x) * fourierBasisPBC N k (eR x)) =
      ∑ x : LatticeIdx N, -toSiteSeq v x * fourierBasisPBC N k (reflectIdx N x) :=
    Finset.sum_congr rfl fun j _ ↦ by
      change toSiteSeq u (reflectIdx N j) * fourierBasisPBC N k (reflectIdx N j) = _
      rw [huv, reflectIdx_reflectIdx]
  rw [h1]; simp_rw [fourierBasisPBC_reflectIdx]; split_ifs
  · exact Finset.sum_congr rfl fun _ _ ↦ by ring
  · rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma reflectPhase_coeff_fst {N : ℕ} {s σ : ℝ} (z : PhaseSpace N s σ) (k : LatticeIdx N) :
    (reflectPhase N s σ z).1.coeff k = if 1 ≤ k.1 then z.1.coeff k else -z.1.coeff k :=
  reflectPhase_coeff_of_site _ _ (toSiteSeq_reflectPhase_fst z) k

private lemma reflectPhase_coeff_snd {N : ℕ} {s σ : ℝ} (z : PhaseSpace N s σ) (k : LatticeIdx N) :
    (reflectPhase N s σ z).2.coeff k = if 1 ≤ k.1 then z.2.coeff k else -z.2.coeff k :=
  reflectPhase_coeff_of_site _ _ (toSiteSeq_reflectPhase_snd z) k

private lemma eq_of_sq_eq_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 2 = b ^ 2) :
    a = b := by
  rcases mul_eq_zero.mp (show (a - b) * (a + b) = 0 by linarith) with h1 | h1 <;> linarith

private theorem norm_reflectPhase_aux {N : ℕ} {s σ : ℝ} (z : PhaseSpace N s σ) :
    ‖reflectPhase N s σ z‖ = ‖z‖ :=
  eq_of_sq_eq_of_nonneg (norm_nonneg _) (norm_nonneg _) <| by
    simp only [PhaseSpace.norm_sq_eq, WeightedSeq.norm_sq_eq]
    congr 1 <;> [congr 1; congr 1] <;> refine Finset.sum_congr rfl fun k _ ↦ ?_ <;>
      [rw [reflectPhase_coeff_fst]; rw [reflectPhase_coeff_snd]] <;> split_ifs <;> ring

/-- `hamH0Rescaled` is invariant under `reflectPhase`. -/
@[simp] theorem hamH0Rescaled_reflectPhase (N : ℕ) (s σ a : ℝ) (ha : 0 ≤ a)
    (z : PhaseSpace N s σ) :
    hamH0Rescaled N s σ a ha (reflectPhase N s σ z) = hamH0Rescaled N s σ a ha z := by
  simp only [hamH0Rescaled_eq_sum_coeff, reflectPhase_coeff_fst, reflectPhase_coeff_snd]
  refine Finset.sum_congr rfl fun k _ ↦ ?_; split_ifs <;> ring

private noncomputable def harmonicFlowFun (N : ℕ) (s σ t : ℝ) (z : PhaseSpace N s σ) :
    PhaseSpace N s σ :=
  ⟨⟨fun k ↦ Real.cos t * z.1.coeff k - Real.sin t * z.2.coeff k⟩,
   ⟨fun k ↦ Real.sin t * z.1.coeff k + Real.cos t * z.2.coeff k⟩⟩

private lemma harmonicFlowFun_add (N : ℕ) (s σ t₁ t₂ : ℝ) (z : PhaseSpace N s σ) :
    harmonicFlowFun N s σ t₁ (harmonicFlowFun N s σ t₂ z) =
      harmonicFlowFun N s σ (t₁ + t₂) z := by
  ext k <;> simp only [harmonicFlowFun, Real.cos_add, Real.sin_add] <;> ring

/-- Exact `H₀₀` harmonic flow `Ψ^t : PhaseSpace N s σ ≃ₗᵢ[ℝ] PhaseSpace N s σ`, rotating each
Fourier mode `(p̂_k, q̂_k)` by angle `t`. -/
noncomputable def harmonicFlow (N : ℕ) (s σ t : ℝ) :
    PhaseSpace N s σ ≃ₗᵢ[ℝ] PhaseSpace N s σ where
  toFun := harmonicFlowFun N s σ t
  invFun := harmonicFlowFun N s σ (-t)
  left_inv z := by rw [harmonicFlowFun_add, neg_add_cancel]; ext k <;> simp [harmonicFlowFun]
  right_inv z := by rw [harmonicFlowFun_add, add_neg_cancel]; ext k <;> simp [harmonicFlowFun]
  map_add' _ _ := by
    ext k <;> simp only [harmonicFlowFun, PhaseSpace.add_fst, PhaseSpace.add_snd,
      WeightedSeq.add_coeff] <;> ring
  map_smul' _ _ := by
    ext k <;> simp only [harmonicFlowFun, PhaseSpace.smul_fst, PhaseSpace.smul_snd,
      WeightedSeq.smul_coeff, RingHom.id_apply] <;> ring
  norm_map' z := by
    change ‖harmonicFlowFun N s σ t z‖ = ‖z‖
    refine eq_of_sq_eq_of_nonneg (norm_nonneg _) (norm_nonneg _) ?_
    simp only [PhaseSpace.norm_sq_eq, WeightedSeq.norm_sq_eq, ← mul_add, ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_; dsimp [harmonicFlowFun]
    linear_combination sobolevWeight (2 * s) (2 * σ) k.1 *
      (z.1.coeff k ^ 2 + z.2.coeff k ^ 2) * Real.sin_sq_add_cos_sq t

@[simp] lemma harmonicFlow_fst_coeff {N : ℕ} {s σ : ℝ} (t : ℝ) (z : PhaseSpace N s σ) (k) :
    (harmonicFlow N s σ t z).1.coeff k =
      Real.cos t * z.1.coeff k - Real.sin t * z.2.coeff k := by rfl
@[simp] lemma harmonicFlow_snd_coeff {N : ℕ} {s σ : ℝ} (t : ℝ) (z : PhaseSpace N s σ) (k) :
    (harmonicFlow N s σ t z).2.coeff k =
      Real.sin t * z.1.coeff k + Real.cos t * z.2.coeff k := by rfl
@[simp] lemma harmonicFlow_zero {N : ℕ} {s σ : ℝ} (z : PhaseSpace N s σ) :
    harmonicFlow N s σ 0 z = z := by ext k <;> simp
lemma harmonicFlow_add {N : ℕ} {s σ : ℝ} (t₁ t₂ : ℝ) (z : PhaseSpace N s σ) :
    harmonicFlow N s σ t₁ (harmonicFlow N s σ t₂ z) = harmonicFlow N s σ (t₁ + t₂) z :=
  harmonicFlowFun_add N s σ t₁ t₂ z
@[simp] lemma harmonicFlow_symm (N : ℕ) (s σ t : ℝ) :
    (harmonicFlow N s σ t).symm = harmonicFlow N s σ (-t) := by ext z k <;> rfl
@[simp] lemma harmonicFlow_pi {N : ℕ} {s σ : ℝ} (z : PhaseSpace N s σ) :
    harmonicFlow N s σ Real.pi z = -z := by ext k <;> simp
lemma harmonicFlow_add_pi {N : ℕ} {s σ : ℝ} (t : ℝ) (z : PhaseSpace N s σ) :
    harmonicFlow N s σ (t + Real.pi) z = -harmonicFlow N s σ t z := by
  rw [← harmonicFlow_add, harmonicFlow_pi, map_neg]

/-- `harmonicFlow N s σ t` is an exact linear symplectomorphism for every `t : ℝ`. -/
theorem isSymplectomorphism_harmonicFlow (N : ℕ) (s σ t : ℝ) :
    TauCeti.SymplecticForm.IsSymplectomorphism
      (phaseSymplecticForm N s σ) (phaseSymplecticForm N s σ)
      (harmonicFlow N s σ t).toLinearEquiv := by
  rw [TauCeti.SymplecticForm.isSymplectomorphism_iff]; intro z w
  simp only [phaseSymplecticForm_apply, LinearIsometryEquiv.coe_toLinearEquiv,
    harmonicFlow_fst_coeff, harmonicFlow_snd_coeff]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  linear_combination (z.2.coeff k * w.1.coeff k - z.1.coeff k * w.2.coeff k) *
    Real.sin_sq_add_cos_sq t

/-- `harmonicFlow` commutes with `reflectPhase`. -/
theorem harmonicFlow_reflectPhase {N : ℕ} {s σ : ℝ} (t : ℝ) (z : PhaseSpace N s σ) :
    harmonicFlow N s σ t (reflectPhase N s σ z) = reflectPhase N s σ (harmonicFlow N s σ t z) := by
  ext k <;> simp only [harmonicFlow_fst_coeff, harmonicFlow_snd_coeff,
    reflectPhase_coeff_fst, reflectPhase_coeff_snd] <;> split_ifs <;> ring

/-- `harmonicFlow` preserves `IsSkewSymmetric`. -/
theorem isSkewSymmetric_harmonicFlow {N : ℕ} {s σ : ℝ} (t : ℝ) {z : PhaseSpace N s σ}
    (hz : IsSkewSymmetric z) : IsSkewSymmetric (harmonicFlow N s σ t z) := by
  rw [isSkewSymmetric_iff_reflectPhase] at hz ⊢; rw [← harmonicFlow_reflectPhase, hz]

/-- The harmonic flow solves the `H₀₀` Hamiltonian ODE `d/dt (Ψ^t z) = X_{H₀₀}(Ψ^t z)`. -/
theorem hasDerivAt_harmonicFlow {N : ℕ} {s σ : ℝ} (z : PhaseSpace N s σ) (t : ℝ) :
    HasDerivAt (fun τ ↦ harmonicFlow N s σ τ z)
      ((phaseSymplecticForm N s σ).hamiltonianVectorField hamH00 (harmonicFlow N s σ t z)) t := by
  have heq : (fun τ ↦ harmonicFlow N s σ τ z) =
      fun τ ↦ Real.cos τ • z + Real.sin τ • ⟨-z.2, z.1⟩ := by ext τ k <;> simp <;> ring
  rw [heq, hamiltonianVectorField_hamH00]
  convert ((Real.hasDerivAt_cos t).smul_const z).add
    ((Real.hasDerivAt_sin t).smul_const (⟨-z.2, z.1⟩ : PhaseSpace N s σ)) using 1
  ext k <;> simp <;> ring

/-- Differentiation along the `H₀₀` flow gives minus the Poisson bracket `{H₀₀, f}`. -/
theorem hasDerivAt_comp_harmonicFlow {N : ℕ} {s σ : ℝ} {f : PhaseSpace N s σ → ℝ}
    (hf : Differentiable ℝ f) (z : PhaseSpace N s σ) (t : ℝ) :
    HasDerivAt (fun τ ↦ f (harmonicFlow N s σ τ z))
      (-(phaseSymplecticForm N s σ).poissonBracket hamH00 f (harmonicFlow N s σ t z)) t := by
  rw [(phaseSymplecticForm N s σ).poissonBracket_eq_neg_fderiv, neg_neg]
  exact (hf (harmonicFlow N s σ t z)).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_harmonicFlow z t)

/-- `harmonicFlow` is continuous jointly in `(t, z)`. -/
theorem continuous_harmonicFlow_uncurry (N : ℕ) (s σ : ℝ) :
    Continuous (fun p : ℝ × PhaseSpace N s σ ↦ harmonicFlow N s σ p.1 p.2) := by
  have heq : (fun p : ℝ × PhaseSpace N s σ ↦ harmonicFlow N s σ p.1 p.2) =
      fun p ↦ Real.cos p.1 • p.2 + Real.sin p.1 •
        ((phaseSymplecticForm N s σ).hamiltonianVectorField hamH00 p.2) := by
    ext p k <;> simp [hamiltonianVectorField_hamH00] <;> ring
  rw [heq]
  have hX := ((isHomogHamClass_hamH00 N s σ).contDiff_hamiltonianVectorField).continuous
  fun_prop

private lemma continuous_harmonicFlow_clm (N : ℕ) (s σ : ℝ) :
    Continuous (fun t : ℝ ↦ (harmonicFlow N s σ t).toContinuousLinearMap) := by
  let J : PhaseSpace N s σ →L[ℝ] PhaseSpace N s σ :=
    LinearMap.toContinuousLinearMap
      ⟨⟨fun z ↦ ⟨-z.2, z.1⟩, fun _ _ ↦ by ext k <;> simp; ring⟩,
        fun _ _ ↦ by ext k <;> simp⟩
  have heq : (fun t : ℝ ↦ (harmonicFlow N s σ t).toContinuousLinearMap) =
      fun t ↦ Real.cos t • ContinuousLinearMap.id ℝ _ + Real.sin t • J := by
    ext t z k <;> simp [J] <;> ring
  rw [heq]; fun_prop

/-- Diagonal quadratic Hamiltonians are invariant under `harmonicFlow`. -/
theorem diag_quad_comp_harmonicFlow {N : ℕ} {s σ : ℝ} (c : LatticeIdx N → ℝ) (t : ℝ)
    (z : PhaseSpace N s σ) :
    (∑ k : LatticeIdx N, c k * ((harmonicFlow N s σ t z).1.coeff k ^ 2 +
        (harmonicFlow N s σ t z).2.coeff k ^ 2) / 2) =
      ∑ k : LatticeIdx N, c k * (z.1.coeff k ^ 2 + z.2.coeff k ^ 2) / 2 := by
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [harmonicFlow_fst_coeff, harmonicFlow_snd_coeff]
  linear_combination (c k / 2) * (z.1.coeff k ^ 2 + z.2.coeff k ^ 2) * Real.sin_sq_add_cos_sq t

end HarmonicFlow

/-! ### 2. Harmonic-Flow Averaging and Unperturbed Homological Operators `L₀⁻¹`, `Q₂` -/

section UnperturbedHomological

private theorem isHomogHamClass_harmonicAvg {N : ℕ} {s σ : ℝ} {r : ℕ} {w : ℝ → ℝ}
    (hw : Continuous w) {f : PhaseSpace N s σ → ℝ} (hf : IsHomogHamClass N s σ r f) :
    IsHomogHamClass N s σ r
      (fun z ↦ ∫ t in (0 : ℝ)..Real.pi, w t * f (harmonicFlow N s σ t z)) := by
  obtain ⟨S, -, hSf⟩ := (isHomogHamClass_def N s σ r f).mp hf
  have hupd_fn : ∀ [DecidableEq (Fin (r + 2))]
      (L : Fin (r + 2) → PhaseSpace N s σ →L[ℝ] PhaseSpace N s σ) (i : Fin (r + 2))
      (A : PhaseSpace N s σ →L[ℝ] PhaseSpace N s σ) (v : Fin (r + 2) → PhaseSpace N s σ),
      (fun j ↦ Function.update L i A j (v j)) =
        Function.update (fun j ↦ L j (v j)) i (A (v i)) := fun L i A v ↦
    funext fun j ↦ by simp only [Function.update_apply]; split_ifs with h <;> simp [h]
  let m0 : MultilinearMap (RingHom.id ℝ)
      (fun _ : Fin (r + 2) ↦ PhaseSpace N s σ →L[ℝ] PhaseSpace N s σ)
      (ContinuousMultilinearMap ℝ (fun _ : Fin (r + 2) ↦ PhaseSpace N s σ) ℝ) :=
    { toFun := fun L ↦ S.compContinuousLinearMap L
      map_update_add' := fun L i a b ↦ ContinuousMultilinearMap.ext fun v ↦ by
        change S (fun j ↦ Function.update L i (a + b) j (v j)) =
          S (fun j ↦ Function.update L i a j (v j)) + S (fun j ↦ Function.update L i b j (v j))
        rw [hupd_fn, hupd_fn, hupd_fn, add_apply, S.map_update_add]
      map_update_smul' := fun L i c a ↦ ContinuousMultilinearMap.ext fun v ↦ by
        change S (fun j ↦ Function.update L i (c • a) j (v j)) =
          c * S (fun j ↦ Function.update L i a j (v j))
        rw [hupd_fn, hupd_fn, smul_apply, S.map_update_smul, smul_eq_mul] }
  let Mmap := m0.mkContinuous ‖S‖ fun L ↦ ContinuousMultilinearMap.opNorm_le_bound (by positivity)
    fun v ↦ (S.le_opNorm _).trans <| by
      calc ‖S‖ * ∏ i, ‖L i (v i)‖ ≤ ‖S‖ * ∏ i, (‖L i‖ * ‖v i‖) := by
            gcongr with i _; exact (L i).le_opNorm (v i)
        _ = (‖S‖ * ∏ i, ‖L i‖) * ∏ i, ‖v i‖ := by rw [Finset.prod_mul_distrib]; ring
  let Φ : ℝ → ContinuousMultilinearMap ℝ (fun _ : Fin (r + 2) ↦ PhaseSpace N s σ) ℝ :=
    fun t ↦ w t • Mmap (fun _ ↦ (harmonicFlow N s σ t).toContinuousLinearMap)
  have hΦ_cont : Continuous Φ :=
    hw.smul ((contDiff_multilinear_diag Mmap).continuous.comp (continuous_harmonicFlow_clm N s σ))
  refine IsHomogHamClass.of_continuousMultilinear (∫ t in (0 : ℝ)..Real.pi, Φ t) fun z ↦ ?_
  have heval := ContinuousLinearMap.intervalIntegral_comp_comm
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin (r + 2) ↦ PhaseSpace N s σ) ℝ (fun _ ↦ z))
    (hΦ_cont.intervalIntegrable (μ := MeasureTheory.volume) 0 Real.pi)
  symm; change (ContinuousMultilinearMap.apply ℝ _ ℝ (fun _ ↦ z)) (∫ t in (0 : ℝ)..Real.pi, Φ t) = _
  rw [← heval]; exact intervalIntegral.integral_congr fun t _ ↦ by
    change w t * S (fun _ ↦ harmonicFlow N s σ t z) = w t * f (harmonicFlow N s σ t z); rw [hSf]

private theorem hamiltonianVectorField_harmonicAvg {N : ℕ} {s σ : ℝ} {r : ℕ} {w : ℝ → ℝ}
    (hw : Continuous w) {f : PhaseSpace N s σ → ℝ} (hf : IsHomogHamClass N s σ r f)
    (z : PhaseSpace N s σ) :
    (phaseSymplecticForm N s σ).hamiltonianVectorField
      (fun y ↦ ∫ t in (0 : ℝ)..Real.pi, w t * f (harmonicFlow N s σ t y)) z =
      ∫ t in (0 : ℝ)..Real.pi,
        w t • harmonicFlow N s σ (-t)
          ((phaseSymplecticForm N s σ).hamiltonianVectorField f (harmonicFlow N s σ t z)) := by
  let ω := phaseSymplecticForm N s σ
  have hXint_cont : Continuous (fun t : ℝ ↦
      w t • harmonicFlow N s σ (-t) (ω.hamiltonianVectorField f (harmonicFlow N s σ t z))) :=
    hw.smul ((continuous_harmonicFlow_uncurry N s σ).comp (continuous_neg.prodMk
      (hf.contDiff_hamiltonianVectorField.continuous.comp
        ((continuous_harmonicFlow_uncurry N s σ).comp (continuous_id.prodMk continuous_const)))))
  have hfd_cont : Continuous (fun p : ℝ × PhaseSpace N s σ ↦
      w p.1 • (fderiv ℝ f (harmonicFlow N s σ p.1 p.2)).comp
        (harmonicFlow N s σ p.1).toContinuousLinearMap) :=
    (hw.comp continuous_fst).smul (((hf.contDiff.continuous_fderiv (by simp)).comp
      (continuous_harmonicFlow_uncurry N s σ)).clm_comp
      ((continuous_harmonicFlow_clm N s σ).comp continuous_fst))
  let B : ℝ := sSup ((fun p : ℝ × PhaseSpace N s σ ↦
      ‖w p.1 • (fderiv ℝ f (harmonicFlow N s σ p.1 p.2)).comp
        (harmonicFlow N s σ p.1).toContinuousLinearMap‖) ''
      (Icc 0 Real.pi ×ˢ Metric.closedBall z 1))
  have hK : IsCompact (Icc (0 : ℝ) Real.pi ×ˢ Metric.closedBall z 1) :=
    have : ProperSpace (PhaseSpace N s σ) := FiniteDimensional.proper ℝ _
    isCompact_Icc.prod (isCompact_closedBall z 1)
  have hFderiv : HasFDerivAt
      (fun y ↦ ∫ t in (0 : ℝ)..Real.pi, w t * f (harmonicFlow N s σ t y))
      (∫ t in (0 : ℝ)..Real.pi, w t • (fderiv ℝ f (harmonicFlow N s σ t z)).comp
        (harmonicFlow N s σ t).toContinuousLinearMap) z := by
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le''
      (F := fun y t ↦ w t * f (harmonicFlow N s σ t y))
      (F' := fun y t ↦ w t • (fderiv ℝ f (harmonicFlow N s σ t y)).comp
        (harmonicFlow N s σ t).toContinuousLinearMap)
      (bound := fun _ ↦ B) (s := Metric.closedBall z 1)
      (Metric.closedBall_mem_nhds z zero_lt_one)
      (Eventually.of_forall fun y ↦ (hw.mul (hf.contDiff.continuous.comp
        ((continuous_harmonicFlow_uncurry N s σ).comp
          (continuous_id.prodMk continuous_const)))).aestronglyMeasurable)
      ((hw.mul (hf.contDiff.continuous.comp ((continuous_harmonicFlow_uncurry N s σ).comp
        (continuous_id.prodMk continuous_const)))).intervalIntegrable 0 Real.pi)
      (hfd_cont.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
      (MeasureTheory.ae_restrict_of_forall_mem measurableSet_uIoc fun t ht y hy ↦ by
        rw [uIoc_of_le Real.pi_pos.le] at ht
        exact le_csSup (hK.image hfd_cont.norm).bddAbove ⟨(t, y), ⟨⟨ht.1.le, ht.2⟩, hy⟩, rfl⟩)
      intervalIntegrable_const
      (MeasureTheory.ae_restrict_of_forall_mem measurableSet_uIoc fun t _ y _ ↦
        ((hf.differentiable _).hasFDerivAt.comp y
          (harmonicFlow N s σ t).toContinuousLinearMap.hasFDerivAt).const_mul (w t))
  symm; rw [ω.eq_hamiltonianVectorField_iff, hFderiv.fderiv]; intro v
  let ωv : PhaseSpace N s σ →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap ⟨⟨fun u ↦ ω u v, fun u₁ u₂ ↦ by
      change ω.toBilinForm (u₁ + u₂) v = _; rw [map_add, LinearMap.add_apply]⟩,
      fun c u ↦ by
        change ω.toBilinForm (c • u) v = c • _; rw [_root_.map_smul, LinearMap.smul_apply]⟩
  have hlhs := ContinuousLinearMap.intervalIntegral_comp_comm ωv
    (hXint_cont.intervalIntegrable (μ := MeasureTheory.volume) 0 Real.pi)
  let ev : (PhaseSpace N s σ →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v
  have hrhs := ContinuousLinearMap.intervalIntegral_comp_comm ev
    ((hfd_cont.comp (continuous_id.prodMk (continuous_const (y := z)))).intervalIntegrable
      (μ := MeasureTheory.volume) 0 Real.pi)
  refine hlhs.symm.trans ((intervalIntegral.integral_congr fun t _ ↦ ?_).trans hrhs)
  have hsm : ω (w t • harmonicFlow N s σ (-t)
      (ω.hamiltonianVectorField f (harmonicFlow N s σ t z))) v =
      w t * ω (harmonicFlow N s σ (-t)
        (ω.hamiltonianVectorField f (harmonicFlow N s σ t z))) v := by
    change ω.toBilinForm _ v = _; rw [_root_.map_smul, LinearMap.smul_apply, smul_eq_mul]
  change ω (w t • harmonicFlow N s σ (-t)
      (ω.hamiltonianVectorField f (harmonicFlow N s σ t z))) v =
    w t * fderiv ℝ f (harmonicFlow N s σ t z) (harmonicFlow N s σ t v)
  rw [hsm, ← (isSymplectomorphism_harmonicFlow N s σ t).apply]
  change w t * ω (harmonicFlow N s σ t (harmonicFlow N s σ (-t) _))
    (harmonicFlow N s σ t v) = _
  rw [harmonicFlow_add, add_neg_cancel, harmonicFlow_zero, ω.apply_hamiltonianVectorField]

private theorem hamVecNorm_harmonicAvg_le {N : ℕ} {s σ : ℝ} {r : ℕ} {w : ℝ → ℝ}
    (hw : Continuous w) {f : PhaseSpace N s σ → ℝ} (hf : IsHomogHamClass N s σ r f) :
    hamVecNorm N s σ (fun z ↦ ∫ t in (0 : ℝ)..Real.pi, w t * f (harmonicFlow N s σ t z)) ≤
      (∫ t in (0 : ℝ)..Real.pi, |w t|) * hamVecNorm N s σ f := by
  rw [(isHomogHamClass_harmonicAvg hw hf).hamVecNorm_le_iff]; intro z
  rw [hamiltonianVectorField_harmonicAvg hw hf z]
  have hni := intervalIntegral.norm_integral_le_of_norm_le (μ := MeasureTheory.volume)
    (f := fun t ↦ w t • harmonicFlow N s σ (-t)
      ((phaseSymplecticForm N s σ).hamiltonianVectorField f (harmonicFlow N s σ t z)))
    (g := fun t ↦ |w t| * (hamVecNorm N s σ f * ‖z‖ ^ (r + 1))) Real.pi_pos.le
    (Filter.Eventually.of_forall fun t _ ↦ by
      rw [norm_smul, Real.norm_eq_abs, LinearIsometryEquiv.norm_map]; gcongr
      simpa [LinearIsometryEquiv.norm_map] using
        hf.norm_hamiltonianVectorField_le (harmonicFlow N s σ t z))
    ((hw.abs.mul continuous_const).intervalIntegrable 0 Real.pi)
  simpa [intervalIntegral.integral_mul_const, mul_assoc] using hni

/-- Unperturbed degree-`3` homological inverse `(L₀⁻¹ f)(z) = (1 / 2) ∫₀^π f(Ψ^t z) dt`. -/
noncomputable def homologL0Inv1 {N : ℕ} {s σ : ℝ} (f : PhaseSpace N s σ → ℝ)
    (z : PhaseSpace N s σ) : ℝ :=
  (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..Real.pi, f (harmonicFlow N s σ t z)

lemma homologL0Inv1_def {N : ℕ} {s σ : ℝ} (f : PhaseSpace N s σ → ℝ) (z : PhaseSpace N s σ) :
    homologL0Inv1 f z = (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..Real.pi, f (harmonicFlow N s σ t z) := by
  rfl

/-- Resonant normal-form projector `(Q₂ f)(z) = (1 / π) ∫₀^π f(Ψ^t z) dt` on degree-`4`
Hamiltonians. -/
noncomputable def normalFormProj2 {N : ℕ} {s σ : ℝ} (f : PhaseSpace N s σ → ℝ)
    (z : PhaseSpace N s σ) : ℝ :=
  (1 / Real.pi) * ∫ t in (0 : ℝ)..Real.pi, f (harmonicFlow N s σ t z)

lemma normalFormProj2_def {N : ℕ} {s σ : ℝ} (f : PhaseSpace N s σ → ℝ) (z : PhaseSpace N s σ) :
    normalFormProj2 f z = (1 / Real.pi) * ∫ t in (0 : ℝ)..Real.pi, f (harmonicFlow N s σ t z) := by
  rfl

/-- Unperturbed degree-`4` homological inverse
`(L₀⁻¹ g)(z) = -(1 / π) ∫₀^π (t - π / 2) g(Ψ^t z) dt`. -/
noncomputable def homologL0Inv2 {N : ℕ} {s σ : ℝ} (f : PhaseSpace N s σ → ℝ)
    (z : PhaseSpace N s σ) : ℝ :=
  -(1 / Real.pi) * ∫ t in (0 : ℝ)..Real.pi, (t - Real.pi / 2) * f (harmonicFlow N s σ t z)

lemma homologL0Inv2_def {N : ℕ} {s σ : ℝ} (f : PhaseSpace N s σ → ℝ) (z : PhaseSpace N s σ) :
    homologL0Inv2 f z =
      -(1 / Real.pi) * ∫ t in (0 : ℝ)..Real.pi, (t - Real.pi / 2) * f (harmonicFlow N s σ t z) :=
  by rfl

/-- `homologL0Inv1 f ∈ H^1_{s,σ}` whenever `f ∈ H^1_{s,σ}`. -/
theorem isHomogHamClass_homologL0Inv1 {N : ℕ} {s σ : ℝ} {f : PhaseSpace N s σ → ℝ}
    (hf : IsHomogHamClass N s σ 1 f) : IsHomogHamClass N s σ 1 (homologL0Inv1 f) := by
  rw [show homologL0Inv1 f =
      fun z ↦ ∫ t in (0 : ℝ)..Real.pi, (1 / 2 : ℝ) * f (harmonicFlow N s σ t z) from
    funext fun z ↦ by rw [homologL0Inv1_def, intervalIntegral.integral_const_mul]]
  exact isHomogHamClass_harmonicAvg continuous_const hf

/-- Norm bound `hamVecNorm (L₀⁻¹ f) ≤ (π / 2) * hamVecNorm f` for `f ∈ H^1_{s,σ}`. -/
theorem hamVecNorm_homologL0Inv1_le {N : ℕ} {s σ : ℝ} {f : PhaseSpace N s σ → ℝ}
    (hf : IsHomogHamClass N s σ 1 f) :
    hamVecNorm N s σ (homologL0Inv1 f) ≤ (Real.pi / 2) * hamVecNorm N s σ f := by
  rw [show homologL0Inv1 f =
      fun z ↦ ∫ t in (0 : ℝ)..Real.pi, (1 / 2 : ℝ) * f (harmonicFlow N s σ t z) from
    funext fun z ↦ by rw [homologL0Inv1_def, intervalIntegral.integral_const_mul]]
  simpa [intervalIntegral.integral_const, smul_eq_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
    div_eq_mul_inv, mul_comm] using
    hamVecNorm_harmonicAvg_le (w := fun _ ↦ (1 / 2 : ℝ)) continuous_const hf

/-- `homologL0Inv1` solves the unperturbed degree-`3` homological equation `{H₀₀, L₀⁻¹ f} = f`. -/
theorem poissonBracket_hamH00_homologL0Inv1 {N : ℕ} {s σ : ℝ} {f : PhaseSpace N s σ → ℝ}
    (hf : IsHomogHamClass N s σ 1 f) (z : PhaseSpace N s σ) :
    (phaseSymplecticForm N s σ).poissonBracket hamH00 (homologL0Inv1 f) z = f z := by
  let g : ℝ → ℝ := fun τ ↦ f (harmonicFlow N s σ τ z)
  have hg_cont : Continuous g := hf.contDiff.continuous.comp
    ((continuous_harmonicFlow_uncurry N s σ).comp (continuous_id.prodMk continuous_const))
  have hshift : ∀ τ : ℝ, homologL0Inv1 f (harmonicFlow N s σ τ z) =
      (1 / 2 : ℝ) * ∫ t in τ..(τ + Real.pi), g t := fun τ ↦ by
    rw [homologL0Inv1_def]; congr 1
    have hcomp := intervalIntegral.integral_comp_add_right g τ (a := 0) (b := Real.pi)
    rw [zero_add, add_comm] at hcomp; rw [← hcomp]
    exact intervalIntegral.integral_congr fun t _ ↦ by dsimp [g]; rw [harmonicFlow_add, add_comm]
  have hd1 := hasDerivAt_comp_harmonicFlow (isHomogHamClass_homologL0Inv1 hf).differentiable z 0
  have hd2 : HasDerivAt (fun τ ↦ (1 / 2 : ℝ) * ∫ t in τ..(τ + Real.pi), g t)
      ((1 / 2 : ℝ) * (g (0 + Real.pi) - g 0)) 0 := by
    have h1 := ((intervalIntegral.integral_hasDerivAt_right
      (hg_cont.intervalIntegrable 0 (0 + Real.pi))
      (hg_cont.stronglyMeasurableAtFilter _ _) hg_cont.continuousAt).comp
      (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).add_const Real.pi))
    have h2 := intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 0)
      (hg_cont.stronglyMeasurableAtFilter _ _) hg_cont.continuousAt
    rw [show (fun τ ↦ (1 / 2 : ℝ) * ∫ t in τ..(τ + Real.pi), g t) =
        fun τ ↦ (1 / 2 : ℝ) * ((∫ t in (0 : ℝ)..(τ + Real.pi), g t) - ∫ t in (0 : ℝ)..τ, g t) from
      funext fun τ ↦ by rw [eq_sub_of_add_eq' (intervalIntegral.integral_add_adjacent_intervals
        (hg_cont.intervalIntegrable 0 τ) (hg_cont.intervalIntegrable τ (τ + Real.pi)))]]
    have h1' : HasDerivAt (fun τ ↦ ∫ t in (0 : ℝ)..(τ + Real.pi), g t)
        (g (0 + Real.pi)) 0 := by simpa [Function.comp_def, mul_one] using h1
    exact (h1'.sub h2).const_mul (1 / 2 : ℝ)
  rw [show (fun τ ↦ homologL0Inv1 f (harmonicFlow N s σ τ z)) = _ from funext hshift] at hd1
  have hu := hd1.unique hd2
  simp only [harmonicFlow_zero, g, zero_add, harmonicFlow_pi, hf.map_neg] at hu
  norm_num at hu; linarith

/-- `normalFormProj2 f ∈ H^2_{s,σ}` whenever `f ∈ H^2_{s,σ}`. -/
theorem isHomogHamClass_normalFormProj2 {N : ℕ} {s σ : ℝ} {f : PhaseSpace N s σ → ℝ}
    (hf : IsHomogHamClass N s σ 2 f) : IsHomogHamClass N s σ 2 (normalFormProj2 f) := by
  rw [show normalFormProj2 f =
      fun z ↦ ∫ t in (0 : ℝ)..Real.pi, (1 / Real.pi) * f (harmonicFlow N s σ t z) from
    funext fun z ↦ by rw [normalFormProj2_def, intervalIntegral.integral_const_mul]]
  exact isHomogHamClass_harmonicAvg continuous_const hf

/-- `normalFormProj2 f` is invariant under `harmonicFlow` for `f ∈ H^2_{s,σ}`. -/
theorem normalFormProj2_harmonicFlow {N : ℕ} {s σ : ℝ} {f : PhaseSpace N s σ → ℝ}
    (hf : IsHomogHamClass N s σ 2 f) (τ : ℝ) (z : PhaseSpace N s σ) :
    normalFormProj2 f (harmonicFlow N s σ τ z) = normalFormProj2 f z := by
  let g : ℝ → ℝ := fun u ↦ f (harmonicFlow N s σ u z)
  have hper : Function.Periodic g Real.pi := fun u ↦ by
    dsimp [g]; rw [harmonicFlow_add_pi, hf.map_neg]; norm_num
  rw [normalFormProj2_def, normalFormProj2_def]; congr 1
  have hc := intervalIntegral.integral_comp_add_right g τ (a := 0) (b := Real.pi)
  rw [zero_add, add_comm] at hc
  have h1 : (∫ t in (0 : ℝ)..Real.pi, f (harmonicFlow N s σ t (harmonicFlow N s σ τ z))) =
      ∫ t in τ..(τ + Real.pi), g t := by
    rw [← hc]; exact intervalIntegral.integral_congr fun t _ ↦ by
      dsimp [g]; rw [harmonicFlow_add, add_comm]
  rw [h1]; simpa using hper.intervalIntegral_add_eq τ 0

/-- `normalFormProj2 f` is in normal form (`IsInNormalForm`) for every `f ∈ H^2_{s,σ}`. -/
theorem isInNormalForm_normalFormProj2 {N : ℕ} {s σ : ℝ} {f : PhaseSpace N s σ → ℝ}
    (hf : IsHomogHamClass N s σ 2 f) : IsInNormalForm (normalFormProj2 f) := by
  rw [isInNormalForm_def]; intro z
  have hd1 := hasDerivAt_comp_harmonicFlow (isHomogHamClass_normalFormProj2 hf).differentiable z 0
  have hd2 : HasDerivAt (fun τ ↦ normalFormProj2 f (harmonicFlow N s σ τ z)) 0 0 := by
    rw [show (fun τ ↦ normalFormProj2 f (harmonicFlow N s σ τ z)) =
        fun _ ↦ normalFormProj2 f z from funext fun τ ↦ normalFormProj2_harmonicFlow hf τ z]
    exact hasDerivAt_const 0 _
  have hu := hd1.unique hd2; rw [harmonicFlow_zero] at hu; exact neg_eq_zero.mp hu

/-- Contraction bound `hamVecNorm (Q₂ f) ≤ hamVecNorm f` for `f ∈ H^2_{s,σ}`. -/
theorem hamVecNorm_normalFormProj2_le {N : ℕ} {s σ : ℝ} {f : PhaseSpace N s σ → ℝ}
    (hf : IsHomogHamClass N s σ 2 f) :
    hamVecNorm N s σ (normalFormProj2 f) ≤ hamVecNorm N s σ f := by
  rw [show normalFormProj2 f =
      fun z ↦ ∫ t in (0 : ℝ)..Real.pi, (1 / Real.pi) * f (harmonicFlow N s σ t z) from
    funext fun z ↦ by rw [normalFormProj2_def, intervalIntegral.integral_const_mul]]
  simpa [intervalIntegral.integral_const, smul_eq_mul, abs_of_pos (one_div_pos.mpr Real.pi_pos),
    mul_inv_cancel₀ Real.pi_ne_zero] using
    hamVecNorm_harmonicAvg_le (w := fun _ ↦ 1 / Real.pi) continuous_const hf

/-- `homologL0Inv2 f ∈ H^2_{s,σ}` whenever `f ∈ H^2_{s,σ}`. -/
theorem isHomogHamClass_homologL0Inv2 {N : ℕ} {s σ : ℝ} {f : PhaseSpace N s σ → ℝ}
    (hf : IsHomogHamClass N s σ 2 f) : IsHomogHamClass N s σ 2 (homologL0Inv2 f) := by
  rw [show homologL0Inv2 f = fun z ↦
      ∫ t in (0 : ℝ)..Real.pi, (-(1 / Real.pi) * (t - Real.pi / 2)) * f (harmonicFlow N s σ t z)
    from funext fun z ↦ by
      rw [homologL0Inv2_def, ← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun _ _ ↦ by ring]
  exact isHomogHamClass_harmonicAvg (by fun_prop) hf

private lemma hasDerivAt_quad_half (c : ℝ) (t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2 - c * x) (t - c) t :=
  (((hasDerivAt_pow 2 t).div_const 2).sub ((hasDerivAt_id t).const_mul c)).congr_deriv (by ring)

/-- Norm bound `hamVecNorm (L₀⁻¹ f) ≤ (π / 4) * hamVecNorm f` for `f ∈ H^2_{s,σ}`. -/
theorem hamVecNorm_homologL0Inv2_le {N : ℕ} {s σ : ℝ} {f : PhaseSpace N s σ → ℝ}
    (hf : IsHomogHamClass N s σ 2 f) :
    hamVecNorm N s σ (homologL0Inv2 f) ≤ (Real.pi / 4) * hamVecNorm N s σ f := by
  rw [show homologL0Inv2 f = fun z ↦
      ∫ t in (0 : ℝ)..Real.pi, (-(1 / Real.pi) * (t - Real.pi / 2)) * f (harmonicFlow N s σ t z)
    from funext fun z ↦ by
      rw [homologL0Inv2_def, ← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun _ _ ↦ by ring]
  have h := hamVecNorm_harmonicAvg_le
    (w := fun t ↦ -(1 / Real.pi) * (t - Real.pi / 2)) (by fun_prop) hf
  have hint : ∫ t in (0 : ℝ)..Real.pi, |-(1 / Real.pi) * (t - Real.pi / 2)| = Real.pi / 4 := by
    have hc : Continuous fun t : ℝ ↦ |t - Real.pi / 2| := by fun_prop
    have hlin : Continuous fun t : ℝ ↦ t - Real.pi / 2 := by fun_prop
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (μ := MeasureTheory.volume) 0 (Real.pi / 2))
      (hc.intervalIntegrable (μ := MeasureTheory.volume) (Real.pi / 2) Real.pi)
    have h1 : ∫ t in (0 : ℝ)..(Real.pi / 2), |t - Real.pi / 2| = Real.pi ^ 2 / 8 := by
      have hcon : (∫ t in (0 : ℝ)..(Real.pi / 2), |t - Real.pi / 2|) =
          ∫ t in (0 : ℝ)..(Real.pi / 2), -(t - Real.pi / 2) :=
        intervalIntegral.integral_congr fun t ht ↦ by
          rw [uIcc_of_le (by positivity)] at ht; exact abs_of_nonpos (by linarith [ht.2])
      rw [hcon, intervalIntegral.integral_neg, intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ ↦ hasDerivAt_quad_half (Real.pi / 2) t) (hlin.intervalIntegrable _ _)]; ring
    have h2 : ∫ t in (Real.pi / 2)..Real.pi, |t - Real.pi / 2| = Real.pi ^ 2 / 8 := by
      have hcon : (∫ t in (Real.pi / 2)..Real.pi, |t - Real.pi / 2|) =
          ∫ t in (Real.pi / 2)..Real.pi, (t - Real.pi / 2) :=
        intervalIntegral.integral_congr fun t ht ↦ by
          rw [uIcc_of_le (by linarith [Real.pi_pos])] at ht
          exact abs_of_nonneg (by linarith [ht.1])
      rw [hcon, intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ ↦ hasDerivAt_quad_half (Real.pi / 2) t) (hlin.intervalIntegrable _ _)]; ring
    have hrew : (∫ t in (0 : ℝ)..Real.pi, |-(1 / Real.pi) * (t - Real.pi / 2)|) =
        (1 / Real.pi) * ∫ t in (0 : ℝ)..Real.pi, |t - Real.pi / 2| := by
      rw [← intervalIntegral.integral_const_mul]; exact intervalIntegral.integral_congr fun t _ ↦ by
        rw [abs_mul, abs_neg, abs_of_pos (one_div_pos.mpr Real.pi_pos)]
    rw [hrew, ← hsplit, h1, h2]; field_simp [Real.pi_ne_zero]; ring
  rwa [hint] at h

private theorem poissonBracket_harmonicAvg {N : ℕ} {s σ : ℝ} {r : ℕ} {w : ℝ → ℝ}
    (hw : Continuous w) {H f : PhaseSpace N s σ → ℝ} (hf : IsHomogHamClass N s σ r f)
    (hHinv : ∀ t y, H (harmonicFlow N s σ t y) = H y) (hH : Differentiable ℝ H)
    (z : PhaseSpace N s σ) :
    (phaseSymplecticForm N s σ).poissonBracket H
      (fun y ↦ ∫ t in (0 : ℝ)..Real.pi, w t * f (harmonicFlow N s σ t y)) z =
      ∫ t in (0 : ℝ)..Real.pi,
        w t * (phaseSymplecticForm N s σ).poissonBracket H f (harmonicFlow N s σ t z) := by
  let ω := phaseSymplecticForm N s σ
  let ωH : PhaseSpace N s σ →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      ⟨⟨fun u ↦ ω (ω.hamiltonianVectorField H z) u, fun _ _ ↦ map_add _ _ _⟩,
        fun _ _ ↦ map_smul _ _ _⟩
  have hcont : Continuous (fun t : ℝ ↦ w t • harmonicFlow N s σ (-t)
      (ω.hamiltonianVectorField f (harmonicFlow N s σ t z))) :=
    hw.smul ((continuous_harmonicFlow_uncurry N s σ).comp (continuous_neg.prodMk
      (hf.contDiff_hamiltonianVectorField.continuous.comp
        ((continuous_harmonicFlow_uncurry N s σ).comp (continuous_id.prodMk continuous_const)))))
  have hcomm := ContinuousLinearMap.intervalIntegral_comp_comm ωH
    (hcont.intervalIntegrable (μ := MeasureTheory.volume) 0 Real.pi)
  rw [ω.poissonBracket_def, hamiltonianVectorField_harmonicAvg hw hf z]
  change ωH _ = _; rw [← hcomm]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  have hp := poissonBracket_comp_linearSymplectomorphism
    (isSymplectomorphism_harmonicFlow N s σ t) hH hf.differentiable z
  have hXf := hamiltonianVectorField_comp_linearSymplectomorphism
    (isSymplectomorphism_harmonicFlow N s σ t) hf.differentiable z
  simp only [LinearIsometryEquiv.coe_toLinearEquiv, show (fun y ↦ H (harmonicFlow N s σ t y)) = H
    from funext (hHinv t)] at hp
  rw [← hp, ω.poissonBracket_def]
  change ωH (w t • harmonicFlow N s σ (-t) (ω.hamiltonianVectorField f (harmonicFlow N s σ t z))) =
    w t * ω (ω.hamiltonianVectorField H z)
      (ω.hamiltonianVectorField (fun y ↦ f (harmonicFlow N s σ t y)) z)
  have hsymm : (harmonicFlow N s σ t).symm (ω.hamiltonianVectorField f (harmonicFlow N s σ t z)) =
      harmonicFlow N s σ (-t) (ω.hamiltonianVectorField f (harmonicFlow N s σ t z)) :=
    congrArg
      (fun E : PhaseSpace N s σ ≃ₗᵢ[ℝ] PhaseSpace N s σ ↦
        E (ω.hamiltonianVectorField f (harmonicFlow N s σ t z)))
      (harmonicFlow_symm N s σ t)
  have hXf' : (phaseSymplecticForm N s σ).hamiltonianVectorField
      (fun y ↦ f (harmonicFlow N s σ t y)) z =
      harmonicFlow N s σ (-t) (ω.hamiltonianVectorField f (harmonicFlow N s σ t z)) :=
    hXf.trans hsymm
  rw [hXf']; simp [ω, ωH]

/-- `homologL0Inv2` solves the unperturbed degree-`4` homological equation
`{H₀₀, L₀⁻¹ f} = f - Q₂ f`. -/
theorem poissonBracket_hamH00_homologL0Inv2 {N : ℕ} {s σ : ℝ} {f : PhaseSpace N s σ → ℝ}
    (hf : IsHomogHamClass N s σ 2 f) (z : PhaseSpace N s σ) :
    (phaseSymplecticForm N s σ).poissonBracket hamH00 (homologL0Inv2 f) z =
      f z - normalFormProj2 f z := by
  let g : ℝ → ℝ := fun τ ↦ f (harmonicFlow N s σ τ z)
  have hg'_cont : Continuous (fun τ ↦
      -(phaseSymplecticForm N s σ).poissonBracket hamH00 f (harmonicFlow N s σ τ z)) :=
    (((isHomogHamClass_hamH00 N s σ).poissonBracket hf).contDiff.continuous.neg).comp
      ((continuous_harmonicFlow_uncurry N s σ).comp (continuous_id.prodMk continuous_const))
  have hH00inv : ∀ t (y : PhaseSpace N s σ), hamH00 (harmonicFlow N s σ t y) = hamH00 y :=
    fun t y ↦ by
      rw [hamH00_eq_sum_coeff, hamH00_eq_sum_coeff]
      simpa [one_mul] using diag_quad_comp_harmonicFlow (fun _ ↦ 1) t y
  have hL0 : (phaseSymplecticForm N s σ).poissonBracket hamH00 (homologL0Inv2 f) z =
      -(1 / Real.pi) * ∫ t in (0 : ℝ)..Real.pi, (t - Real.pi / 2) *
        (phaseSymplecticForm N s σ).poissonBracket hamH00 f (harmonicFlow N s σ t z) := by
    rw [show homologL0Inv2 f = fun y ↦
        ∫ t in (0 : ℝ)..Real.pi, (-(1 / Real.pi) * (t - Real.pi / 2)) * f (harmonicFlow N s σ t y)
      from funext fun y ↦ by
        rw [homologL0Inv2_def, ← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun _ _ ↦ by ring,
      poissonBracket_harmonicAvg (by fun_prop) hf hH00inv (contDiff_hamH00.differentiable (by simp))
        z, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := fun t ↦ t - Real.pi / 2) (u' := fun _ ↦ 1) (v := g)
    (v' := fun τ ↦ -(phaseSymplecticForm N s σ).poissonBracket hamH00 f (harmonicFlow N s σ τ z))
    (a := 0) (b := Real.pi) (fun t _ ↦ (hasDerivAt_id t).sub_const _)
    (fun t _ ↦ hasDerivAt_comp_harmonicFlow hf.differentiable z t)
    intervalIntegrable_const (hg'_cont.intervalIntegrable 0 Real.pi)
  have hneg : ∫ t in (0 : ℝ)..Real.pi, (t - Real.pi / 2) *
        (phaseSymplecticForm N s σ).poissonBracket hamH00 f (harmonicFlow N s σ t z) =
      -(∫ t in (0 : ℝ)..Real.pi, (t - Real.pi / 2) *
        (-(phaseSymplecticForm N s σ).poissonBracket hamH00 f (harmonicFlow N s σ t z))) := by
    rw [← intervalIntegral.integral_neg]; exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  rw [hL0, hneg, hibp]
  have hpi : g Real.pi = g 0 := by
    simp only [g, harmonicFlow_pi, harmonicFlow_zero, hf.map_neg]; norm_num
  simp only [one_mul, hpi, show g 0 = f z by simp [g], normalFormProj2_def, g]
  field_simp [Real.pi_ne_zero]; ring

/-- `normalFormProj2 (homologL0Inv2 f) = 0` for every `f ∈ H^2_{s,σ}`. -/
theorem normalFormProj2_homologL0Inv2 {N : ℕ} {s σ : ℝ} {f : PhaseSpace N s σ → ℝ}
    (hf : IsHomogHamClass N s σ 2 f) (z : PhaseSpace N s σ) :
    normalFormProj2 (homologL0Inv2 f) z = 0 := by
  have hper : Function.Periodic (fun u ↦ f (harmonicFlow N s σ u z)) Real.pi :=
    fun τ ↦ by dsimp; rw [harmonicFlow_add_pi, hf.map_neg]; norm_num
  have hinner : ∀ t : ℝ, ∫ τ in (0 : ℝ)..Real.pi, f (harmonicFlow N s σ (t + τ) z) =
      ∫ u in (0 : ℝ)..Real.pi, f (harmonicFlow N s σ u z) := fun t ↦ by
    rw [intervalIntegral.integral_comp_add_left (fun u ↦ f (harmonicFlow N s σ u z)) t,
      add_zero, add_comm t Real.pi, add_comm Real.pi t]
    simpa using hper.intervalIntegral_add_eq t 0
  have hrew : (∫ τ in (0 : ℝ)..Real.pi, homologL0Inv2 f (harmonicFlow N s σ τ z)) =
      -(1 / Real.pi) * ∫ τ in (0 : ℝ)..Real.pi,
        ∫ t in (0 : ℝ)..Real.pi, (t - Real.pi / 2) * f (harmonicFlow N s σ (t + τ) z) := by
    simp only [homologL0Inv2_def, intervalIntegral.integral_const_mul]; congr 1
    exact intervalIntegral.integral_congr fun τ _ ↦
      intervalIntegral.integral_congr fun t _ ↦ by rw [harmonicFlow_add]
  have hcont : Continuous (fun p : ℝ × ℝ ↦
      (p.2 - Real.pi / 2) * f (harmonicFlow N s σ (p.2 + p.1) z)) :=
    (by fun_prop : Continuous fun p : ℝ × ℝ ↦ p.2 - Real.pi / 2).mul (hf.contDiff.continuous.comp
      ((continuous_harmonicFlow_uncurry N s σ).comp
        ((continuous_snd.add continuous_fst).prodMk continuous_const)))
  have hfub := MeasureTheory.intervalIntegral_intervalIntegral_swap
    (F := fun τ t ↦ (t - Real.pi / 2) * f (harmonicFlow N s σ (t + τ) z))
    (a := 0) (b := Real.pi) (c := 0) (d := Real.pi)
    ((hcont.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self))
  rw [normalFormProj2_def, hrew, hfub]
  simp_rw [intervalIntegral.integral_const_mul, hinner, intervalIntegral.integral_mul_const]
  have hmid : ∫ t in (0 : ℝ)..Real.pi, (t - Real.pi / 2) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ hasDerivAt_quad_half (Real.pi / 2) t)
      ((by fun_prop : Continuous fun t : ℝ ↦ t - Real.pi / 2).intervalIntegrable _ _)]; ring
  rw [hmid, zero_mul, mul_zero, mul_zero]

end UnperturbedHomological

/-! ### 3. Midpoint-Centered Neumann Homological Solver (`0 ≤ a < 1 / 3`) -/

section NeumannHomological

/-- Midpoint frequency `c(a) = (1 + √(1 + 4 a)) / 2` used to center the quadratic split. -/
noncomputable def homologicalMidpoint (a : ℝ) : ℝ := (1 + Real.sqrt (1 + 4 * a)) / 2
lemma homologicalMidpoint_def (a : ℝ) :
    homologicalMidpoint a = (1 + Real.sqrt (1 + 4 * a)) / 2 := by rfl

/-- Half-width `δ(a) = (√(1 + 4 a) - 1) / 2` of the linear frequency spectrum `[1, √(1 + 4 a)]`. -/
noncomputable def homologicalHalfWidth (a : ℝ) : ℝ := (Real.sqrt (1 + 4 * a) - 1) / 2
lemma homologicalHalfWidth_def (a : ℝ) :
    homologicalHalfWidth a = (Real.sqrt (1 + 4 * a) - 1) / 2 := by rfl

/-- Contraction ratio `q(a) = (3 π / 2) * (√(1 + 4 a) - 1) / (√(1 + 4 a) + 1) < 1`
for `0 ≤ a < 1 / 3`. -/
noncomputable def homologicalRatio (a : ℝ) : ℝ :=
  (3 * Real.pi / 2) * (Real.sqrt (1 + 4 * a) - 1) / (Real.sqrt (1 + 4 * a) + 1)
lemma homologicalRatio_def (a : ℝ) : homologicalRatio a =
    (3 * Real.pi / 2) * (Real.sqrt (1 + 4 * a) - 1) / (Real.sqrt (1 + 4 * a) + 1) := by rfl

/-- Explicit `N, s, σ`-independent homological bound constant on `0 ≤ a < 1 / 3`. -/
noncomputable def homologicalConst (a : ℝ) : ℝ :=
  (Real.pi / (1 + Real.sqrt (1 + 4 * a))) / (1 - homologicalRatio a)
lemma homologicalConst_def (a : ℝ) :
    homologicalConst a = (Real.pi / (1 + Real.sqrt (1 + 4 * a))) / (1 - homologicalRatio a) := by
  rfl

private lemma sqrt_one_add_four_mul_ge_one {a : ℝ} (ha : 0 ≤ a) : 1 ≤ Real.sqrt (1 + 4 * a) :=
  Real.sqrt_one.symm.trans_le (Real.sqrt_le_sqrt (by linarith))

/-- `homologicalRatio a < 1` for all `0 ≤ a < 1 / 3`. -/
theorem homologicalRatio_lt_one {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1 / 3) :
    homologicalRatio a < 1 := by
  have hs1 : 1 ≤ Real.sqrt (1 + 4 * a) := sqrt_one_add_four_mul_ge_one ha0
  have hden : 0 < Real.sqrt (1 + 4 * a) + 1 := by linarith
  have hlt : Real.sqrt (1 + 4 * a) < 612 / 400 :=
    (Real.sqrt_lt' (by norm_num)).mpr (by norm_num; linarith)
  rw [homologicalRatio, div_lt_one hden]; nlinarith [Real.pi_lt_d4, sub_nonneg.mpr hs1]

theorem homologicalRatio_nonneg {a : ℝ} (ha0 : 0 ≤ a) : 0 ≤ homologicalRatio a := by
  have := sqrt_one_add_four_mul_ge_one ha0; rw [homologicalRatio]; positivity

theorem homologicalConst_pos {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1 / 3) :
    0 < homologicalConst a := by
  have := sqrt_one_add_four_mul_ge_one ha0; rw [homologicalConst]
  exact div_pos (div_pos Real.pi_pos (by linarith)) (sub_pos.mpr (homologicalRatio_lt_one ha0 ha1))

private noncomputable def hamH0MidRem (N : ℕ) (s σ a : ℝ) (ha : 0 ≤ a) (z : PhaseSpace N s σ) :
    ℝ :=
  hamH0Rescaled N s σ a ha z - homologicalMidpoint a * hamH00 z
private lemma isHomogHamClass_hamH0MidRem (N : ℕ) (s σ a : ℝ) (ha : 0 ≤ a) :
    IsHomogHamClass N s σ 0 (hamH0MidRem N s σ a ha) :=
  (isHomogHamClass_hamH0Rescaled N s σ a ha).sub
    ((isHomogHamClass_hamH00 N s σ).const_mul (homologicalMidpoint a))
private lemma hamH0MidRem_eq_sum_coeff (N : ℕ) (s σ a : ℝ) (ha : 0 ≤ a) (z : PhaseSpace N s σ) :
    hamH0MidRem N s σ a ha z =
      ∑ k : LatticeIdx N, (modeFreq N a k.1 - homologicalMidpoint a) *
        ((z.1.coeff k) ^ 2 + (z.2.coeff k) ^ 2) / 2 := by
  simp only [hamH0MidRem, hamH0Rescaled_eq_sum_coeff, hamH00_eq_sum_coeff,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma hamVecNorm_hamH0MidRem_le (N : ℕ) (s σ a : ℝ) (ha : 0 ≤ a) :
    hamVecNorm N s σ (hamH0MidRem N s σ a ha) ≤ homologicalHalfWidth a := by
  rw [(isHomogHamClass_hamH0MidRem N s σ a ha).hamVecNorm_le_iff]; intro z
  let w : PhaseSpace N s σ :=
    ⟨⟨fun k ↦ -(modeFreq N a k.1 - homologicalMidpoint a) * z.2.coeff k⟩,
     ⟨fun k ↦ (modeFreq N a k.1 - homologicalMidpoint a) * z.1.coeff k⟩⟩
  have hX : (phaseSymplecticForm N s σ).hamiltonianVectorField (hamH0MidRem N s σ a ha) z = w := by
    rw [show hamH0MidRem N s σ a ha = _ from funext (hamH0MidRem_eq_sum_coeff N s σ a ha)]
    exact hamiltonianVectorField_diag_quad_symm _ z
  rw [hX, pow_one]
  have hδ : 0 ≤ homologicalHalfWidth a := by
    rw [homologicalHalfWidth]; linarith [sqrt_one_add_four_mul_ge_one ha]
  have hsq : ‖w‖ ^ 2 ≤ (homologicalHalfWidth a * ‖z‖) ^ 2 := by
    have hL : ‖w‖ ^ 2 = latticeSpacing N * ∑ k : LatticeIdx N, sobolevWeight (2 * s) (2 * σ) k.1 *
        ((w.1.coeff k) ^ 2 + (w.2.coeff k) ^ 2) := by
      simp only [PhaseSpace.norm_sq_eq, WeightedSeq.norm_sq_eq, ← mul_add, ← Finset.sum_add_distrib]
    have hR : (homologicalHalfWidth a * ‖z‖) ^ 2 = latticeSpacing N *
        ∑ k : LatticeIdx N, homologicalHalfWidth a ^ 2 * (sobolevWeight (2 * s) (2 * σ) k.1 *
          ((z.1.coeff k) ^ 2 + (z.2.coeff k) ^ 2)) := by
      simp only [mul_pow, PhaseSpace.norm_sq_eq, WeightedSeq.norm_sq_eq, ← mul_add,
        ← Finset.sum_add_distrib, ← Finset.mul_sum]; ring
    rw [hL, hR]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_) (latticeSpacing_pos N).le
    have hωlo : 1 ≤ modeFreq N a k.1 := one_le_modeFreq N ha k.1
    have hωhi : modeFreq N a k.1 ≤ Real.sqrt (1 + 4 * a) := by
      rw [modeFreq_def]; refine Real.sqrt_le_sqrt ?_
      have := Real.sin_sq_le_one ((k.1 : ℝ) * Real.pi / (2 * (N : ℝ) + 2)); nlinarith
    have hdiff : |modeFreq N a k.1 - homologicalMidpoint a| ≤ homologicalHalfWidth a := by
      rw [abs_le, homologicalMidpoint, homologicalHalfWidth]; constructor <;> linarith
    have hdsq : (modeFreq N a k.1 - homologicalMidpoint a) ^ 2 ≤ homologicalHalfWidth a ^ 2 := by
      nlinarith [abs_nonneg (modeFreq N a k.1 - homologicalMidpoint a),
        sq_abs (modeFreq N a k.1 - homologicalMidpoint a)]
    calc sobolevWeight (2 * s) (2 * σ) k.1 *
          ((-(modeFreq N a k.1 - homologicalMidpoint a) * z.2.coeff k) ^ 2 +
            ((modeFreq N a k.1 - homologicalMidpoint a) * z.1.coeff k) ^ 2)
        = (modeFreq N a k.1 - homologicalMidpoint a) ^ 2 *
            (sobolevWeight (2 * s) (2 * σ) k.1 * ((z.1.coeff k) ^ 2 + (z.2.coeff k) ^ 2)) := by
          ring
      _ ≤ homologicalHalfWidth a ^ 2 *
            (sobolevWeight (2 * s) (2 * σ) k.1 * ((z.1.coeff k) ^ 2 + (z.2.coeff k) ^ 2)) :=
          mul_le_mul_of_nonneg_right hdsq
            (mul_nonneg (sobolevWeight_pos (2 * s) (2 * σ) k.1).le (by positivity))
  nlinarith [norm_nonneg w, mul_nonneg hδ (norm_nonneg z)]

private lemma poissonBracket_hamH0Rescaled_split {N : ℕ} {s σ a : ℝ} (ha : 0 ≤ a)
    (g : PhaseSpace N s σ → ℝ) (z : PhaseSpace N s σ) :
    (phaseSymplecticForm N s σ).poissonBracket (hamH0Rescaled N s σ a ha) g z =
      homologicalMidpoint a * (phaseSymplecticForm N s σ).poissonBracket hamH00 g z +
      (phaseSymplecticForm N s σ).poissonBracket (hamH0MidRem N s σ a ha) g z := by
  have hsplit : hamH0Rescaled N s σ a ha =
      (fun w ↦ homologicalMidpoint a * hamH00 w) - -hamH0MidRem N s σ a ha := by
    ext w; simp [hamH0MidRem]
  rw [hsplit, (phaseSymplecticForm N s σ).poissonBracket_sub_left g
    ((contDiff_hamH00.differentiable (by simp) z).const_mul (homologicalMidpoint a))
    ((isHomogHamClass_hamH0MidRem N s σ a ha).neg.differentiable z),
    (phaseSymplecticForm N s σ).poissonBracket_const_mul_left,
    (phaseSymplecticForm N s σ).poissonBracket_neg_left, sub_neg_eq_add]

private lemma poissonBracket_hamH00_add {N : ℕ} {s σ : ℝ} {r : ℕ}
    (f g : HomogHamSpace N s σ r) (z : PhaseSpace N s σ) :
    (phaseSymplecticForm N s σ).poissonBracket hamH00 (f + g : HomogHamSpace N s σ r) z =
      (phaseSymplecticForm N s σ).poissonBracket hamH00 f z +
      (phaseSymplecticForm N s σ).poissonBracket hamH00 g z := by
  have h := (phaseSymplecticForm N s σ).poissonBracket_sub_right hamH00
    (f.isHomog.differentiable z) (g.isHomog.neg.differentiable z)
  change (phaseSymplecticForm N s σ).poissonBracket hamH00 (f.toFun + g.toFun) z = _
  rw [show f.toFun + g.toFun = f.toFun - -g.toFun by ext w; simp, h,
    (phaseSymplecticForm N s σ).poissonBracket_neg_right, sub_neg_eq_add]

private noncomputable def opHarmonicAvg {N : ℕ} {s σ : ℝ} {r : ℕ} {w : ℝ → ℝ} (hw : Continuous w) :
    HomogHamSpace N s σ r →L[ℝ] HomogHamSpace N s σ r :=
  LinearMap.toContinuousLinearMap
    { toFun := fun f ↦ ⟨fun z ↦ ∫ t in (0 : ℝ)..Real.pi, w t * f (harmonicFlow N s σ t z),
        isHomogHamClass_harmonicAvg hw f.isHomog⟩
      map_add' := fun f g ↦ by
        ext z; simp only [HomogHamSpace.add_apply, mul_add]
        exact intervalIntegral.integral_add
          ((hw.mul (f.isHomog.contDiff.continuous.comp ((continuous_harmonicFlow_uncurry N s σ).comp
            (continuous_id.prodMk continuous_const)))).intervalIntegrable 0 Real.pi)
          ((hw.mul (g.isHomog.contDiff.continuous.comp ((continuous_harmonicFlow_uncurry N s σ).comp
            (continuous_id.prodMk continuous_const)))).intervalIntegrable 0 Real.pi)
      map_smul' := fun c f ↦ by
        ext z; simp only [HomogHamSpace.smul_apply, RingHom.id_apply]
        rw [show (fun t ↦ w t * (c * f (harmonicFlow N s σ t z))) =
            fun t ↦ c * (w t * f (harmonicFlow N s σ t z)) by ext t; ring,
          intervalIntegral.integral_const_mul] }

private noncomputable def opL1Mid (N : ℕ) (s σ a : ℝ) (ha : 0 ≤ a) (r : ℕ) :
    HomogHamSpace N s σ r →L[ℝ] HomogHamSpace N s σ r :=
  LinearMap.toContinuousLinearMap
    { toFun := fun f ↦ ⟨(phaseSymplecticForm N s σ).poissonBracket (hamH0MidRem N s σ a ha) f, by
        simpa using (isHomogHamClass_hamH0MidRem N s σ a ha).poissonBracket f.isHomog⟩
      map_add' := fun f g ↦ by
        ext z
        have h := (phaseSymplecticForm N s σ).poissonBracket_sub_right (hamH0MidRem N s σ a ha)
          (f.isHomog.differentiable z) (g.isHomog.neg.differentiable z)
        change (phaseSymplecticForm N s σ).poissonBracket _ (f.toFun + g.toFun) z = _
        rw [show f.toFun + g.toFun = f.toFun - -g.toFun by ext y; simp, h,
          (phaseSymplecticForm N s σ).poissonBracket_neg_right, sub_neg_eq_add]; rfl
      map_smul' := fun c f ↦ by
        ext z; exact (phaseSymplecticForm N s σ).poissonBracket_const_mul_right _ c f z }

private lemma opNorm_opL1Mid_le (N : ℕ) (s σ a : ℝ) (ha : 0 ≤ a) (r : ℕ) :
    ‖opL1Mid N s σ a ha r‖ ≤ ((r : ℝ) + 2) * homologicalHalfWidth a := by
  have hδ : 0 ≤ homologicalHalfWidth a := by
    rw [homologicalHalfWidth]; linarith [sqrt_one_add_four_mul_ge_one ha]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f ↦ ?_
  rw [HomogHamSpace.norm_eq_hamVecNorm, HomogHamSpace.norm_eq_hamVecNorm]
  have hpb := hamVecNorm_poissonBracket_le (isHomogHamClass_hamH0MidRem N s σ a ha) f.isHomog
  push_cast at hpb; rw [zero_add] at hpb
  exact hpb.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hamVecNorm_hamH0MidRem_le N s σ a ha) (by positivity))
    (hamVecNorm_nonneg N s σ f))

private noncomputable def neumannInv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : E →L[ℝ] E) : E →L[ℝ] E := ∑' k : ℕ, (-T) ^ k

private lemma opNorm_neumannInv_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : E →L[ℝ] E) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (hT : ‖T‖ ≤ q) :
    ‖neumannInv T‖ ≤ (1 - q)⁻¹ := by
  have hterm : ∀ k : ℕ, ‖(-T) ^ k‖ ≤ q ^ k := fun k ↦ by
    rcases k with _ | k
    · rw [pow_zero]; exact ContinuousLinearMap.norm_id_le
    · exact (norm_pow_le' (-T) (Nat.succ_pos k)).trans
        (pow_le_pow_left₀ (norm_nonneg _) (by rwa [norm_neg]) _)
  exact tsum_of_norm_bounded (hasSum_geometric_of_lt_one hq0 hq1) hterm

private lemma neumannInv_add_self {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (T : E →L[ℝ] E) (hlt : ‖T‖ < 1) (y : E) :
    neumannInv T y + T (neumannInv T y) = y := by
  have h := congrArg (fun L : E →L[ℝ] E ↦ L y) (mul_neg_geom_series (-T) (by rwa [norm_neg]))
  rw [sub_neg_eq_add] at h; simpa [neumannInv, ContinuousLinearMap.mul_def, add_apply] using h
private lemma mul_neumannInv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (T : E →L[ℝ] E) (hlt : ‖T‖ < 1) : neumannInv T * (1 + T) = 1 := by
  have h := geom_series_mul_neg (-T) (by rwa [norm_neg]); rwa [sub_neg_eq_add] at h
private lemma neumannInv_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (T : E →L[ℝ] E) (hlt : ‖T‖ < 1) : (1 + T) * neumannInv T = 1 := by
  have h := mul_neg_geom_series (-T) (by rwa [norm_neg]); rwa [sub_neg_eq_add] at h

private noncomputable def opL0Inv1 (N : ℕ) (s σ : ℝ) :
    HomogHamSpace N s σ 1 →L[ℝ] HomogHamSpace N s σ 1 :=
  opHarmonicAvg (w := fun _ ↦ (1 / 2 : ℝ)) continuous_const
private lemma opL0Inv1_apply (N : ℕ) (s σ : ℝ) (f : HomogHamSpace N s σ 1) (z : PhaseSpace N s σ) :
    opL0Inv1 N s σ f z = homologL0Inv1 f z := by
  change (∫ t in (0 : ℝ)..Real.pi, (1 / 2 : ℝ) * f (harmonicFlow N s σ t z)) = _
  rw [homologL0Inv1_def, intervalIntegral.integral_const_mul]
private lemma opNorm_opL0Inv1_le (N : ℕ) (s σ : ℝ) : ‖opL0Inv1 N s σ‖ ≤ Real.pi / 2 :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f ↦ by
    rw [HomogHamSpace.norm_eq_hamVecNorm, HomogHamSpace.norm_eq_hamVecNorm,
      show (opL0Inv1 N s σ f).toFun = homologL0Inv1 f from funext (opL0Inv1_apply N s σ f)]
    exact hamVecNorm_homologL0Inv1_le f.isHomog

private noncomputable def opT1 (N : ℕ) (s σ a : ℝ) (ha : 0 ≤ a) :
    HomogHamSpace N s σ 1 →L[ℝ] HomogHamSpace N s σ 1 :=
  (homologicalMidpoint a)⁻¹ • (opL0Inv1 N s σ).comp (opL1Mid N s σ a ha 1)
private lemma opNorm_opT1_le (N : ℕ) (s σ a : ℝ) (ha : 0 ≤ a) :
    ‖opT1 N s σ a ha‖ ≤ homologicalRatio a := by
  have hc : 0 < homologicalMidpoint a := by
    rw [homologicalMidpoint]; linarith [sqrt_one_add_four_mul_ge_one ha]
  have hcomp : ‖(opL0Inv1 N s σ).comp (opL1Mid N s σ a ha 1)‖ ≤
      (Real.pi / 2) * ((1 + 2 : ℝ) * homologicalHalfWidth a) :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul (opNorm_opL0Inv1_le N s σ)
      (by simpa using opNorm_opL1Mid_le N s σ a ha 1) (norm_nonneg _) (by positivity))
  calc ‖opT1 N s σ a ha‖
      = (homologicalMidpoint a)⁻¹ * ‖(opL0Inv1 N s σ).comp (opL1Mid N s σ a ha 1)‖ := by
        rw [opT1, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hc)]
    _ ≤ (homologicalMidpoint a)⁻¹ * ((Real.pi / 2) * ((1 + 2) * homologicalHalfWidth a)) := by
        gcongr
    _ = homologicalRatio a := by
        rw [homologicalMidpoint, homologicalHalfWidth, homologicalRatio]
        field_simp [(by linarith [sqrt_one_add_four_mul_ge_one ha] :
          Real.sqrt (1 + 4 * a) + 1 ≠ 0)]; ring

/-- Degree-`3` homological equation solver `χ₁ = (L₀ + L₁)⁻¹ f₁` for `0 ≤ a < 1 / 3`, constructed
by midpoint-centered Neumann series. -/
noncomputable def homologSol1 {N : ℕ} {s σ a : ℝ} (ha0 : 0 ≤ a) (_ha1 : a < 1 / 3)
    {f : PhaseSpace N s σ → ℝ} (hf : IsHomogHamClass N s σ 1 f) : PhaseSpace N s σ → ℝ :=
  (neumannInv (opT1 N s σ a ha0) ((homologicalMidpoint a)⁻¹ • opL0Inv1 N s σ ⟨f, hf⟩)).toFun
theorem isHomogHamClass_homologSol1 {N : ℕ} {s σ a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1 / 3)
    {f : PhaseSpace N s σ → ℝ} (hf : IsHomogHamClass N s σ 1 f) :
    IsHomogHamClass N s σ 1 (homologSol1 ha0 ha1 hf) :=
  (neumannInv (opT1 N s σ a ha0) _).isHomog

/-- **Lemma 3.3 (`j = 1`)**: `χ₁ = homologSol1 ha0 ha1 hf` solves
`{hamH0Rescaled, χ₁} = f` (equivalently `{χ₁, hamH0Rescaled} + f = 0`) for all `0 ≤ a < 1 / 3`. -/
theorem poissonBracket_hamH0Rescaled_homologSol1 {N : ℕ} {s σ a : ℝ} (ha0 : 0 ≤ a)
    (ha1 : a < 1 / 3) {f : PhaseSpace N s σ → ℝ} (hf : IsHomogHamClass N s σ 1 f)
    (z : PhaseSpace N s σ) :
    (phaseSymplecticForm N s σ).poissonBracket (hamH0Rescaled N s σ a ha0)
      (homologSol1 ha0 ha1 hf) z = f z := by
  let y : HomogHamSpace N s σ 1 := (homologicalMidpoint a)⁻¹ • opL0Inv1 N s σ ⟨f, hf⟩
  let χ : HomogHamSpace N s σ 1 := neumannInv (opT1 N s σ a ha0) y
  have hlt : ‖opT1 N s σ a ha0‖ < 1 :=
    (opNorm_opT1_le N s σ a ha0).trans_lt (homologicalRatio_lt_one ha0 ha1)
  have hL0 := congrArg (fun g : HomogHamSpace N s σ 1 ↦
    (phaseSymplecticForm N s σ).poissonBracket hamH00 g z)
    (neumannInv_add_self (opT1 N s σ a ha0) hlt y)
  rw [poissonBracket_hamH00_add] at hL0
  have hT : (phaseSymplecticForm N s σ).poissonBracket hamH00 (opT1 N s σ a ha0 χ) z =
      (homologicalMidpoint a)⁻¹ *
        (phaseSymplecticForm N s σ).poissonBracket (hamH0MidRem N s σ a ha0) χ z := by
    rw [show (opT1 N s σ a ha0 χ).toFun = fun w ↦
        (homologicalMidpoint a)⁻¹ * homologL0Inv1 (opL1Mid N s σ a ha0 1 χ) w from
      funext fun w ↦ by simp [opT1, opL0Inv1_apply],
      (phaseSymplecticForm N s σ).poissonBracket_const_mul_right,
      poissonBracket_hamH00_homologL0Inv1 (opL1Mid N s σ a ha0 1 χ).isHomog z]; rfl
  have hy : (phaseSymplecticForm N s σ).poissonBracket hamH00 y z =
      (homologicalMidpoint a)⁻¹ * f z := by
    rw [show y.toFun = fun w ↦ (homologicalMidpoint a)⁻¹ * homologL0Inv1 f w from
      funext fun w ↦ by simp [y, opL0Inv1_apply],
      (phaseSymplecticForm N s σ).poissonBracket_const_mul_right,
      poissonBracket_hamH00_homologL0Inv1 hf z]
  rw [hT, hy] at hL0
  have hc : homologicalMidpoint a ≠ 0 := by
    rw [homologicalMidpoint]; linarith [sqrt_one_add_four_mul_ge_one ha0]
  change (phaseSymplecticForm N s σ).poissonBracket (hamH0Rescaled N s σ a ha0) χ z = f z
  rw [poissonBracket_hamH0Rescaled_split ha0 χ z]
  have hmul := congrArg (homologicalMidpoint a * ·) hL0; field_simp [hc] at hmul; linarith

theorem poissonBracket_homologSol1_hamH0Rescaled {N : ℕ} {s σ a : ℝ} (ha0 : 0 ≤ a)
    (ha1 : a < 1 / 3) {f : PhaseSpace N s σ → ℝ} (hf : IsHomogHamClass N s σ 1 f)
    (z : PhaseSpace N s σ) :
    (phaseSymplecticForm N s σ).poissonBracket (homologSol1 ha0 ha1 hf)
      (hamH0Rescaled N s σ a ha0) z + f z = 0 := by
  rw [← (phaseSymplecticForm N s σ).neg_poissonBracket,
    poissonBracket_hamH0Rescaled_homologSol1 ha0 ha1 hf z]; ring

/-- `N, s, σ`-independent norm estimate for the degree-`3` homological solver on `0 ≤ a < 1 / 3`. -/
theorem hamVecNorm_homologSol1_le {N : ℕ} {s σ a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1 / 3)
    {f : PhaseSpace N s σ → ℝ} (hf : IsHomogHamClass N s σ 1 f) :
    hamVecNorm N s σ (homologSol1 ha0 ha1 hf) ≤ homologicalConst a * hamVecNorm N s σ f := by
  have hq1 := homologicalRatio_lt_one ha0 ha1
  have hInv := opNorm_neumannInv_le (opT1 N s σ a ha0) (homologicalRatio_nonneg ha0) hq1
    (opNorm_opT1_le N s σ a ha0)
  have hc : 0 < homologicalMidpoint a := by
    rw [homologicalMidpoint]; linarith [sqrt_one_add_four_mul_ge_one ha0]
  have hy : ‖(homologicalMidpoint a)⁻¹ • opL0Inv1 N s σ ⟨f, hf⟩‖ ≤
      (Real.pi / (1 + Real.sqrt (1 + 4 * a))) * hamVecNorm N s σ f := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hc), HomogHamSpace.norm_eq_hamVecNorm,
      show (opL0Inv1 N s σ ⟨f, hf⟩).toFun = homologL0Inv1 f from
        funext (opL0Inv1_apply N s σ ⟨f, hf⟩)]
    calc (homologicalMidpoint a)⁻¹ * hamVecNorm N s σ (homologL0Inv1 f)
        ≤ (homologicalMidpoint a)⁻¹ * ((Real.pi / 2) * hamVecNorm N s σ f) := by
          gcongr; exact hamVecNorm_homologL0Inv1_le hf
      _ = (Real.pi / (1 + Real.sqrt (1 + 4 * a))) * hamVecNorm N s σ f := by
          rw [homologicalMidpoint]
          field_simp [(by linarith [sqrt_one_add_four_mul_ge_one ha0] :
            1 + Real.sqrt (1 + 4 * a) ≠ 0)]
  rw [homologSol1, ← HomogHamSpace.norm_eq_hamVecNorm]
  calc ‖neumannInv (opT1 N s σ a ha0) _‖
      ≤ ‖neumannInv (opT1 N s σ a ha0)‖ * ‖(homologicalMidpoint a)⁻¹ • opL0Inv1 N s σ ⟨f, hf⟩‖ :=
        (neumannInv (opT1 N s σ a ha0)).le_opNorm _
    _ ≤ (1 - homologicalRatio a)⁻¹ *
          ((Real.pi / (1 + Real.sqrt (1 + 4 * a))) * hamVecNorm N s σ f) :=
        mul_le_mul hInv hy (norm_nonneg _) (inv_nonneg.mpr (sub_nonneg.mpr hq1.le))
    _ = homologicalConst a * hamVecNorm N s σ f := by rw [homologicalConst]; ring

/-- Uniqueness of the degree-`3` homological solution on `0 ≤ a < 1 / 3`. -/
theorem eq_homologSol1_of_poissonBracket_eq {N : ℕ} {s σ a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1 / 3)
    {f χ : PhaseSpace N s σ → ℝ} (hf : IsHomogHamClass N s σ 1 f) (hχ : IsHomogHamClass N s σ 1 χ)
    (heq : ∀ z, (phaseSymplecticForm N s σ).poissonBracket (hamH0Rescaled N s σ a ha0) χ z = f z) :
    χ = homologSol1 ha0 ha1 hf := by
  let d : HomogHamSpace N s σ 1 := ⟨χ - homologSol1 ha0 ha1 hf,
    hχ.sub (isHomogHamClass_homologSol1 ha0 ha1 hf)⟩
  have hL0d : ∀ z, (phaseSymplecticForm N s σ).poissonBracket hamH00 d z =
      -(homologicalMidpoint a)⁻¹ *
        (phaseSymplecticForm N s σ).poissonBracket (hamH0MidRem N s σ a ha0) d z := fun z ↦ by
    have h : (phaseSymplecticForm N s σ).poissonBracket (hamH0Rescaled N s σ a ha0) d z = 0 := by
      rw [(phaseSymplecticForm N s σ).poissonBracket_sub_right _ (hχ.differentiable z)
        ((isHomogHamClass_homologSol1 ha0 ha1 hf).differentiable z), heq z,
        poissonBracket_hamH0Rescaled_homologSol1 ha0 ha1 hf z, sub_self]
    rw [poissonBracket_hamH0Rescaled_split ha0 d z] at h
    have hc : homologicalMidpoint a ≠ 0 := by
      rw [homologicalMidpoint]; linarith [sqrt_one_add_four_mul_ge_one ha0]
    field_simp [hc]; linarith
  let dL : HomogHamSpace N s σ 1 := ⟨(phaseSymplecticForm N s σ).poissonBracket hamH00 d,
    by simpa using (isHomogHamClass_hamH00 N s σ).poissonBracket d.isHomog⟩
  have hinv_id : opL0Inv1 N s σ dL = d := by
    ext z; rw [opL0Inv1_apply, homologL0Inv1_def]
    have hcont : Continuous (fun τ ↦
        -(phaseSymplecticForm N s σ).poissonBracket hamH00 d (harmonicFlow N s σ τ z)) :=
      (((isHomogHamClass_hamH00 N s σ).poissonBracket d.isHomog).contDiff.continuous.neg).comp
        ((continuous_harmonicFlow_uncurry N s σ).comp (continuous_id.prodMk continuous_const))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := Real.pi)
      (fun τ _ ↦ hasDerivAt_comp_harmonicFlow d.isHomog.differentiable z τ)
      (hcont.intervalIntegrable 0 Real.pi)
    have hneg : ∫ τ in (0 : ℝ)..Real.pi,
        (phaseSymplecticForm N s σ).poissonBracket hamH00 d (harmonicFlow N s σ τ z) =
        -(d (harmonicFlow N s σ Real.pi z) - d (harmonicFlow N s σ 0 z)) := by
      rw [← hftc, ← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_congr fun _ _ ↦ by ring
    rw [hneg, harmonicFlow_pi, harmonicFlow_zero, d.isHomog.map_neg]; norm_num; ring
  have hTfix : d = -opT1 N s σ a ha0 d := by
    conv_lhs => rw [← hinv_id]
    ext z; rw [opL0Inv1_apply, homologL0Inv1_def]
    change (1 / 2 : ℝ) * ∫ τ in (0 : ℝ)..Real.pi,
        (phaseSymplecticForm N s σ).poissonBracket hamH00 d (harmonicFlow N s σ τ z) =
      -((homologicalMidpoint a)⁻¹ * (opL0Inv1 N s σ (opL1Mid N s σ a ha0 1 d)) z)
    rw [opL0Inv1_apply, homologL0Inv1_def]
    simp_rw [hL0d, intervalIntegral.integral_const_mul]
    rw [show (fun t : ℝ ↦ (opL1Mid N s σ a ha0 1 d).toFun (harmonicFlow N s σ t z)) =
        fun t ↦ (phaseSymplecticForm N s σ).poissonBracket (hamH0MidRem N s σ a ha0)
          d.toFun (harmonicFlow N s σ t z) from rfl]
    ring
  have hnorm : ‖d‖ ≤ homologicalRatio a * ‖d‖ :=
    (norm_neg (opT1 N s σ a ha0 d) ▸ congrArg norm hTfix).le.trans
      (((opT1 N s σ a ha0).le_opNorm d).trans (mul_le_mul_of_nonneg_right
        (opNorm_opT1_le N s σ a ha0) (norm_nonneg d)))
  have hd0 : d = 0 :=
    norm_eq_zero.mp (by nlinarith [norm_nonneg d, homologicalRatio_lt_one ha0 ha1])
  ext z; exact sub_eq_zero.mp (congrArg (fun g : HomogHamSpace N s σ 1 ↦ g z) hd0)

/-- Neumann splitting identity `(3.63)`:
`χ₁ = L₀⁻¹ f₁ - (L₀ + L₁)⁻¹ ({H₀ - H₀₀, L₀⁻¹ f₁})`. -/
theorem homologSol1_eq_sub {N : ℕ} {s σ a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1 / 3)
    {f : PhaseSpace N s σ → ℝ} (hf : IsHomogHamClass N s σ 1 f) :
    homologSol1 ha0 ha1 hf =
      homologL0Inv1 f - homologSol1 ha0 ha1
        (show IsHomogHamClass N s σ 1
          ((phaseSymplecticForm N s σ).poissonBracket
            (hamH0Rescaled N s σ a ha0 - hamH00) (homologL0Inv1 f)) by
          simpa using ((isHomogHamClass_hamH0Rescaled N s σ a ha0).sub
            (isHomogHamClass_hamH00 N s σ)).poissonBracket (isHomogHamClass_homologL0Inv1 hf)) := by
  symm
  have hremClass : IsHomogHamClass N s σ 1
      ((phaseSymplecticForm N s σ).poissonBracket
        (hamH0Rescaled N s σ a ha0 - hamH00) (homologL0Inv1 f)) := by
    simpa using ((isHomogHamClass_hamH0Rescaled N s σ a ha0).sub
      (isHomogHamClass_hamH00 N s σ)).poissonBracket (isHomogHamClass_homologL0Inv1 hf)
  refine eq_homologSol1_of_poissonBracket_eq ha0 ha1 hf
    ((isHomogHamClass_homologL0Inv1 hf).sub (isHomogHamClass_homologSol1 ha0 ha1 hremClass))
    fun z ↦ ?_
  rw [(phaseSymplecticForm N s σ).poissonBracket_sub_right _
    ((isHomogHamClass_homologL0Inv1 hf).differentiable z)
    ((isHomogHamClass_homologSol1 ha0 ha1 hremClass).differentiable z),
    poissonBracket_hamH0Rescaled_homologSol1 ha0 ha1 hremClass z,
    (phaseSymplecticForm N s σ).poissonBracket_sub_left (homologL0Inv1 f)
      ((isHomogHamClass_hamH0Rescaled N s σ a ha0).differentiable z)
      (contDiff_hamH00.differentiable (by simp) z),
    poissonBracket_hamH00_homologL0Inv1 hf z]; ring

/-- If `f ∈ H^1_{s,σ}` is `reflectPhase`-invariant, then so is `homologSol1 ha0 ha1 hf`. -/
theorem homologSol1_reflectPhase {N : ℕ} {s σ a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1 / 3)
    {f : PhaseSpace N s σ → ℝ} (hf : IsHomogHamClass N s σ 1 f)
    (hInv : ∀ z, f (reflectPhase N s σ z) = f z) (z : PhaseSpace N s σ) :
    homologSol1 ha0 ha1 hf (reflectPhase N s σ z) = homologSol1 ha0 ha1 hf z := by
  let χ := homologSol1 ha0 ha1 hf
  have hχ : IsHomogHamClass N s σ 1 χ := isHomogHamClass_homologSol1 ha0 ha1 hf
  have heq : (fun y ↦ χ (reflectPhase N s σ y)) = χ :=
    eq_homologSol1_of_poissonBracket_eq ha0 ha1 hf
      (hχ.comp_clm (reflectPhase N s σ).toLinearMap.toContinuousLinearMap) fun y ↦ by
        have hp := poissonBracket_comp_linearSymplectomorphism
          (isSymplectomorphism_reflectPhase N s σ)
          (isHomogHamClass_hamH0Rescaled N s σ a ha0).differentiable hχ.differentiable y
        rw [show (fun w ↦ hamH0Rescaled N s σ a ha0 (reflectPhase N s σ w)) =
            hamH0Rescaled N s σ a ha0 from funext (hamH0Rescaled_reflectPhase N s σ a ha0)] at hp
        rw [hp, poissonBracket_hamH0Rescaled_homologSol1 ha0 ha1 hf _, hInv y]
  exact congrFun heq z

/-! #### Degree-`4` homological solver (`j = 2`) on `0 ≤ a < 1 / 3` -/

private noncomputable def opQ2 (N : ℕ) (s σ : ℝ) :
    HomogHamSpace N s σ 2 →L[ℝ] HomogHamSpace N s σ 2 :=
  opHarmonicAvg (w := fun _ ↦ 1 / Real.pi) continuous_const
private lemma opQ2_apply (N : ℕ) (s σ : ℝ) (f : HomogHamSpace N s σ 2) (z : PhaseSpace N s σ) :
    opQ2 N s σ f z = normalFormProj2 f z := by
  change (∫ t in (0 : ℝ)..Real.pi, (1 / Real.pi) * f (harmonicFlow N s σ t z)) = _
  rw [normalFormProj2_def, intervalIntegral.integral_const_mul]

private noncomputable def opL0Inv2 (N : ℕ) (s σ : ℝ) :
    HomogHamSpace N s σ 2 →L[ℝ] HomogHamSpace N s σ 2 :=
  opHarmonicAvg (w := fun t ↦ -(1 / Real.pi) * (t - Real.pi / 2)) (by fun_prop)
private lemma opL0Inv2_apply (N : ℕ) (s σ : ℝ) (f : HomogHamSpace N s σ 2) (z : PhaseSpace N s σ) :
    opL0Inv2 N s σ f z = homologL0Inv2 f z := by
  change (∫ t in (0 : ℝ)..Real.pi,
      (-(1 / Real.pi) * (t - Real.pi / 2)) * f (harmonicFlow N s σ t z)) = _
  rw [homologL0Inv2_def, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun _ _ ↦ by ring
private lemma opNorm_opL0Inv2_le (N : ℕ) (s σ : ℝ) : ‖opL0Inv2 N s σ‖ ≤ Real.pi / 4 :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f ↦ by
    rw [HomogHamSpace.norm_eq_hamVecNorm, HomogHamSpace.norm_eq_hamVecNorm,
      show (opL0Inv2 N s σ f).toFun = homologL0Inv2 f from funext (opL0Inv2_apply N s σ f)]
    exact hamVecNorm_homologL0Inv2_le f.isHomog

private lemma opQ2_comp_opL1Mid (N : ℕ) (s σ a : ℝ) (ha : 0 ≤ a)
    (f : HomogHamSpace N s σ 2) (hf : opQ2 N s σ f = 0) :
    opQ2 N s σ (opL1Mid N s σ a ha 2 f) = 0 := by
  ext z; rw [opQ2_apply, normalFormProj2_def]
  have hQ0 : (fun y ↦ ∫ t in (0 : ℝ)..Real.pi, (1 / Real.pi) * f (harmonicFlow N s σ t y)) =
      fun _ ↦ 0 := funext fun y ↦ by
    rw [intervalIntegral.integral_const_mul, ← normalFormProj2_def, ← opQ2_apply]
    exact congrArg (fun g : HomogHamSpace N s σ 2 ↦ g y) hf
  have hMidInv : ∀ t y, hamH0MidRem N s σ a ha (harmonicFlow N s σ t y) =
      hamH0MidRem N s σ a ha y := fun t y ↦ by
    rw [hamH0MidRem_eq_sum_coeff, hamH0MidRem_eq_sum_coeff]; exact diag_quad_comp_harmonicFlow _ t y
  have havg := poissonBracket_harmonicAvg (r := 2) (w := fun _ ↦ (1 / Real.pi))
    continuous_const f.isHomog hMidInv (isHomogHamClass_hamH0MidRem N s σ a ha).differentiable z
  change (1 / Real.pi) * ∫ t in (0 : ℝ)..Real.pi,
    (phaseSymplecticForm N s σ).poissonBracket (hamH0MidRem N s σ a ha) f
      (harmonicFlow N s σ t z) = 0
  rw [← intervalIntegral.integral_const_mul, ← havg, hQ0]
  exact (phaseSymplecticForm N s σ).poissonBracket_const_right _ _ _

private noncomputable def opT2 (N : ℕ) (s σ a : ℝ) (ha : 0 ≤ a) :
    HomogHamSpace N s σ 2 →L[ℝ] HomogHamSpace N s σ 2 :=
  (homologicalMidpoint a)⁻¹ • (opL0Inv2 N s σ).comp (opL1Mid N s σ a ha 2)
private lemma opNorm_opT2_le (N : ℕ) (s σ a : ℝ) (ha : 0 ≤ a) :
    ‖opT2 N s σ a ha‖ ≤ homologicalRatio a := by
  have hc : 0 < homologicalMidpoint a := by
    rw [homologicalMidpoint]; linarith [sqrt_one_add_four_mul_ge_one ha]
  have hcomp : ‖(opL0Inv2 N s σ).comp (opL1Mid N s σ a ha 2)‖ ≤
      (Real.pi / 4) * ((2 + 2 : ℝ) * homologicalHalfWidth a) :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul (opNorm_opL0Inv2_le N s σ)
      (by simpa using opNorm_opL1Mid_le N s σ a ha 2) (norm_nonneg _) (by positivity))
  have hden : 0 < Real.sqrt (1 + 4 * a) + 1 := by linarith [sqrt_one_add_four_mul_ge_one ha]
  have hnum : 0 ≤ Real.sqrt (1 + 4 * a) - 1 := sub_nonneg.mpr (sqrt_one_add_four_mul_ge_one ha)
  calc ‖opT2 N s σ a ha‖
      = (homologicalMidpoint a)⁻¹ * ‖(opL0Inv2 N s σ).comp (opL1Mid N s σ a ha 2)‖ := by
        rw [opT2, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hc)]
    _ ≤ (homologicalMidpoint a)⁻¹ * ((Real.pi / 4) * ((2 + 2) * homologicalHalfWidth a)) := by
        gcongr
    _ = (Real.pi * (Real.sqrt (1 + 4 * a) - 1)) / (Real.sqrt (1 + 4 * a) + 1) := by
        rw [homologicalMidpoint, homologicalHalfWidth]; field_simp [hden.ne']; ring
    _ ≤ homologicalRatio a := by
        rw [homologicalRatio]
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by linarith [Real.pi_pos]) hnum) hden.le

/-- Degree-`4` homological equation solver `χ₂ = (L₀ + L₁)⁻¹ (f₂ - Q₂ f₂)` for `0 ≤ a < 1 / 3`,
constructed by midpoint-centered Neumann series. -/
noncomputable def homologSol2 {N : ℕ} {s σ a : ℝ} (ha0 : 0 ≤ a) (_ha1 : a < 1 / 3)
    {f : PhaseSpace N s σ → ℝ} (hf : IsHomogHamClass N s σ 2 f) : PhaseSpace N s σ → ℝ :=
  (neumannInv (opT2 N s σ a ha0) ((homologicalMidpoint a)⁻¹ • opL0Inv2 N s σ ⟨f, hf⟩)).toFun
theorem isHomogHamClass_homologSol2 {N : ℕ} {s σ a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1 / 3)
    {f : PhaseSpace N s σ → ℝ} (hf : IsHomogHamClass N s σ 2 f) :
    IsHomogHamClass N s σ 2 (homologSol2 ha0 ha1 hf) :=
  (neumannInv (opT2 N s σ a ha0) _).isHomog
theorem normalFormProj2_homologSol2 {N : ℕ} {s σ a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1 / 3)
    {f : PhaseSpace N s σ → ℝ} (hf : IsHomogHamClass N s σ 2 f) (z : PhaseSpace N s σ) :
    normalFormProj2 (homologSol2 ha0 ha1 hf) z = 0 := by
  let y : HomogHamSpace N s σ 2 := (homologicalMidpoint a)⁻¹ • opL0Inv2 N s σ ⟨f, hf⟩
  let χ : HomogHamSpace N s σ 2 := neumannInv (opT2 N s σ a ha0) y
  have hlt : ‖opT2 N s σ a ha0‖ < 1 :=
    (opNorm_opT2_le N s σ a ha0).trans_lt (homologicalRatio_lt_one ha0 ha1)
  have h1 := congrArg (opQ2 N s σ) (neumannInv_add_self (opT2 N s σ a ha0) hlt y)
  rw [map_add] at h1
  have hQinv : ∀ g : HomogHamSpace N s σ 2,
      opQ2 N s σ ((homologicalMidpoint a)⁻¹ • opL0Inv2 N s σ g) = 0 := fun g ↦ by
    ext w; rw [opQ2_apply, normalFormProj2_def]
    simp_rw [show ∀ t, ((homologicalMidpoint a)⁻¹ • opL0Inv2 N s σ g) (harmonicFlow N s σ t w) =
        (homologicalMidpoint a)⁻¹ * homologL0Inv2 g (harmonicFlow N s σ t w) from
      fun t ↦ by rw [HomogHamSpace.smul_apply, opL0Inv2_apply]]
    rw [intervalIntegral.integral_const_mul, ← mul_assoc, mul_comm (1 / Real.pi), mul_assoc,
      ← normalFormProj2_def, normalFormProj2_homologL0Inv2 g.isHomog w, mul_zero]; rfl
  have hT_eq : opT2 N s σ a ha0 χ =
      (homologicalMidpoint a)⁻¹ • opL0Inv2 N s σ (opL1Mid N s σ a ha0 2 χ) := rfl
  rw [hT_eq, hQinv ⟨f, hf⟩, hQinv (opL1Mid N s σ a ha0 2 χ), add_zero] at h1
  change normalFormProj2 χ.toFun z = 0
  rw [← opQ2_apply]; exact congrArg (fun g : HomogHamSpace N s σ 2 ↦ g z) h1

/-- **Lemma 3.3 (`j = 2`)**: `χ₂ = homologSol2 ha0 ha1 hf` and `Z₂ = normalFormProj2 f` solve
`{hamH0Rescaled, χ₂} = f - Z₂` (equivalently `{χ₂, hamH0Rescaled} + f = Z₂`) for
`0 ≤ a < 1 / 3`. -/
theorem poissonBracket_hamH0Rescaled_homologSol2 {N : ℕ} {s σ a : ℝ} (ha0 : 0 ≤ a)
    (ha1 : a < 1 / 3) {f : PhaseSpace N s σ → ℝ} (hf : IsHomogHamClass N s σ 2 f)
    (z : PhaseSpace N s σ) :
    (phaseSymplecticForm N s σ).poissonBracket (hamH0Rescaled N s σ a ha0)
      (homologSol2 ha0 ha1 hf) z = f z - normalFormProj2 f z := by
  let y : HomogHamSpace N s σ 2 := (homologicalMidpoint a)⁻¹ • opL0Inv2 N s σ ⟨f, hf⟩
  let χ : HomogHamSpace N s σ 2 := neumannInv (opT2 N s σ a ha0) y
  have hlt : ‖opT2 N s σ a ha0‖ < 1 :=
    (opNorm_opT2_le N s σ a ha0).trans_lt (homologicalRatio_lt_one ha0 ha1)
  have hQχ : opQ2 N s σ χ = 0 := by
    ext w; rw [opQ2_apply]; exact normalFormProj2_homologSol2 ha0 ha1 hf w
  have hQL1 : normalFormProj2 (opL1Mid N s σ a ha0 2 χ) z = 0 := by
    rw [← opQ2_apply]
    exact congrArg (fun g : HomogHamSpace N s σ 2 ↦ g z) (opQ2_comp_opL1Mid N s σ a ha0 χ hQχ)
  have hL0 := congrArg (fun g : HomogHamSpace N s σ 2 ↦
    (phaseSymplecticForm N s σ).poissonBracket hamH00 g z)
    (neumannInv_add_self (opT2 N s σ a ha0) hlt y)
  rw [poissonBracket_hamH00_add] at hL0
  have hT : (phaseSymplecticForm N s σ).poissonBracket hamH00 (opT2 N s σ a ha0 χ) z =
      (homologicalMidpoint a)⁻¹ *
        (phaseSymplecticForm N s σ).poissonBracket (hamH0MidRem N s σ a ha0) χ z := by
    rw [show (opT2 N s σ a ha0 χ).toFun = fun w ↦
        (homologicalMidpoint a)⁻¹ * homologL0Inv2 (opL1Mid N s σ a ha0 2 χ) w from
      funext fun w ↦ by simp [opT2, opL0Inv2_apply],
      (phaseSymplecticForm N s σ).poissonBracket_const_mul_right,
      poissonBracket_hamH00_homologL0Inv2 (opL1Mid N s σ a ha0 2 χ).isHomog z, hQL1, sub_zero]; rfl
  have hy : (phaseSymplecticForm N s σ).poissonBracket hamH00 y z =
      (homologicalMidpoint a)⁻¹ * (f z - normalFormProj2 f z) := by
    rw [show y.toFun = fun w ↦ (homologicalMidpoint a)⁻¹ * homologL0Inv2 f w from
      funext fun w ↦ by simp [y, opL0Inv2_apply],
      (phaseSymplecticForm N s σ).poissonBracket_const_mul_right,
      poissonBracket_hamH00_homologL0Inv2 hf z]
  rw [hT, hy] at hL0
  have hc : homologicalMidpoint a ≠ 0 := by
    rw [homologicalMidpoint]; linarith [sqrt_one_add_four_mul_ge_one ha0]
  change (phaseSymplecticForm N s σ).poissonBracket (hamH0Rescaled N s σ a ha0) χ z = _
  rw [poissonBracket_hamH0Rescaled_split ha0 χ z]
  have hmul := congrArg (homologicalMidpoint a * ·) hL0
  field_simp [hc] at hmul; linarith

theorem poissonBracket_homologSol2_hamH0Rescaled {N : ℕ} {s σ a : ℝ} (ha0 : 0 ≤ a)
    (ha1 : a < 1 / 3) {f : PhaseSpace N s σ → ℝ} (hf : IsHomogHamClass N s σ 2 f)
    (z : PhaseSpace N s σ) :
    (phaseSymplecticForm N s σ).poissonBracket (homologSol2 ha0 ha1 hf)
      (hamH0Rescaled N s σ a ha0) z + f z = normalFormProj2 f z := by
  rw [← (phaseSymplecticForm N s σ).neg_poissonBracket,
    poissonBracket_hamH0Rescaled_homologSol2 ha0 ha1 hf z]; ring

/-- `N, s, σ`-independent norm estimate for the degree-`4` homological solver on `0 ≤ a < 1 / 3`. -/
theorem hamVecNorm_homologSol2_le {N : ℕ} {s σ a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1 / 3)
    {f : PhaseSpace N s σ → ℝ} (hf : IsHomogHamClass N s σ 2 f) :
    hamVecNorm N s σ (homologSol2 ha0 ha1 hf) ≤ homologicalConst a * hamVecNorm N s σ f := by
  have hq1 := homologicalRatio_lt_one ha0 ha1
  have hInv := opNorm_neumannInv_le (opT2 N s σ a ha0) (homologicalRatio_nonneg ha0) hq1
    (opNorm_opT2_le N s σ a ha0)
  have hc : 0 < homologicalMidpoint a := by
    rw [homologicalMidpoint]; linarith [sqrt_one_add_four_mul_ge_one ha0]
  have hy : ‖(homologicalMidpoint a)⁻¹ • opL0Inv2 N s σ ⟨f, hf⟩‖ ≤
      (Real.pi / (1 + Real.sqrt (1 + 4 * a))) * hamVecNorm N s σ f := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hc), HomogHamSpace.norm_eq_hamVecNorm,
      show (opL0Inv2 N s σ ⟨f, hf⟩).toFun = homologL0Inv2 f from
        funext (opL0Inv2_apply N s σ ⟨f, hf⟩)]
    have hden : 0 < 1 + Real.sqrt (1 + 4 * a) := by linarith [sqrt_one_add_four_mul_ge_one ha0]
    have hle : Real.pi / (2 * (1 + Real.sqrt (1 + 4 * a))) ≤
        Real.pi / (1 + Real.sqrt (1 + 4 * a)) :=
      div_le_div_of_nonneg_left Real.pi_pos.le hden (by linarith)
    calc (homologicalMidpoint a)⁻¹ * hamVecNorm N s σ (homologL0Inv2 f)
        ≤ (homologicalMidpoint a)⁻¹ * ((Real.pi / 4) * hamVecNorm N s σ f) :=
          mul_le_mul_of_nonneg_left (hamVecNorm_homologL0Inv2_le hf) (inv_nonneg.mpr hc.le)
      _ = (Real.pi / (2 * (1 + Real.sqrt (1 + 4 * a)))) * hamVecNorm N s σ f := by
          rw [homologicalMidpoint]; field_simp [hden.ne']; ring
      _ ≤ (Real.pi / (1 + Real.sqrt (1 + 4 * a))) * hamVecNorm N s σ f :=
          mul_le_mul_of_nonneg_right hle (hamVecNorm_nonneg N s σ f)
  rw [homologSol2, ← HomogHamSpace.norm_eq_hamVecNorm]
  calc ‖neumannInv (opT2 N s σ a ha0) _‖
      ≤ ‖neumannInv (opT2 N s σ a ha0)‖ * ‖(homologicalMidpoint a)⁻¹ • opL0Inv2 N s σ ⟨f, hf⟩‖ :=
        (neumannInv (opT2 N s σ a ha0)).le_opNorm _
    _ ≤ (1 - homologicalRatio a)⁻¹ *
          ((Real.pi / (1 + Real.sqrt (1 + 4 * a))) * hamVecNorm N s σ f) :=
        mul_le_mul hInv hy (norm_nonneg _) (inv_nonneg.mpr (sub_nonneg.mpr hq1.le))
    _ = homologicalConst a * hamVecNorm N s σ f := by rw [homologicalConst]; ring

/-- If `f` is `reflectPhase`-invariant, then `normalFormProj2 f` is `reflectPhase`-invariant. -/
theorem normalFormProj2_reflectPhase {N : ℕ} {s σ : ℝ} {f : PhaseSpace N s σ → ℝ}
    (hInv : ∀ z, f (reflectPhase N s σ z) = f z) (z : PhaseSpace N s σ) :
    normalFormProj2 f (reflectPhase N s σ z) = normalFormProj2 f z := by
  simp only [normalFormProj2_def, harmonicFlow_reflectPhase, hInv]

/-- If `f ∈ H^2_{s,σ}` is `reflectPhase`-invariant, then so is `homologSol2 ha0 ha1 hf`. -/
theorem homologSol2_reflectPhase {N : ℕ} {s σ a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1 / 3)
    {f : PhaseSpace N s σ → ℝ} (hf : IsHomogHamClass N s σ 2 f)
    (hInv : ∀ z, f (reflectPhase N s σ z) = f z) (z : PhaseSpace N s σ) :
    homologSol2 ha0 ha1 hf (reflectPhase N s σ z) = homologSol2 ha0 ha1 hf z := by
  let R : HomogHamSpace N s σ 2 →L[ℝ] HomogHamSpace N s σ 2 :=
    LinearMap.toContinuousLinearMap
      { toFun := fun g ↦ ⟨fun y ↦ g (reflectPhase N s σ y),
          g.isHomog.comp_clm (reflectPhase N s σ).toLinearMap.toContinuousLinearMap⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
  have hRL0 : R * opL0Inv2 N s σ = opL0Inv2 N s σ * R := by
    ext g y; rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
    change opL0Inv2 N s σ g (reflectPhase N s σ y) = opL0Inv2 N s σ (R g) y
    rw [opL0Inv2_apply, opL0Inv2_apply, homologL0Inv2_def, homologL0Inv2_def]
    simp_rw [harmonicFlow_reflectPhase]; rfl
  have hRL1 : R * opL1Mid N s σ a ha0 2 = opL1Mid N s σ a ha0 2 * R := by
    ext g y
    have hp := poissonBracket_comp_linearSymplectomorphism
      (isSymplectomorphism_reflectPhase N s σ)
      (isHomogHamClass_hamH0MidRem N s σ a ha0).differentiable g.isHomog.differentiable y
    rw [show (fun w ↦ hamH0MidRem N s σ a ha0 (reflectPhase N s σ w)) = hamH0MidRem N s σ a ha0
      from funext fun w ↦ by simp [hamH0MidRem, hamH0Rescaled_reflectPhase, hamH00_reflectPhase]]
      at hp
    exact hp.symm
  have hRT : R * opT2 N s σ a ha0 = opT2 N s σ a ha0 * R := by
    change R * ((homologicalMidpoint a)⁻¹ • (opL0Inv2 N s σ * opL1Mid N s σ a ha0 2)) =
      ((homologicalMidpoint a)⁻¹ • (opL0Inv2 N s σ * opL1Mid N s σ a ha0 2)) * R
    rw [mul_smul_comm, smul_mul_assoc, ← mul_assoc, hRL0, mul_assoc, hRL1, ← mul_assoc]
  have hlt : ‖opT2 N s σ a ha0‖ < 1 :=
    (opNorm_opT2_le N s σ a ha0).trans_lt (homologicalRatio_lt_one ha0 ha1)
  let U := neumannInv (opT2 N s σ a ha0)
  have hRU : R * U = U * R := calc
    R * U = (U * (1 + opT2 N s σ a ha0)) * (R * U) := by rw [mul_neumannInv _ hlt, one_mul]
      _ = U * (((1 : HomogHamSpace N s σ 2 →L[ℝ] HomogHamSpace N s σ 2) + opT2 N s σ a ha0) * R) *
          U := by simp only [mul_assoc]
      _ = U * (R * (1 + opT2 N s σ a ha0)) * U :=
          congrArg (fun X ↦ U * X * U) (by rw [add_mul, one_mul, ← hRT, mul_add, mul_one])
      _ = (U * R) * ((1 + opT2 N s σ a ha0) * U) := by simp only [mul_assoc]
      _ = U * R := by rw [neumannInv_mul _ hlt, mul_one]
  have hRy : R ((homologicalMidpoint a)⁻¹ • opL0Inv2 N s σ ⟨f, hf⟩) =
      (homologicalMidpoint a)⁻¹ • opL0Inv2 N s σ ⟨f, hf⟩ := by
    rw [map_smul]; congr 1
    calc R (opL0Inv2 N s σ ⟨f, hf⟩) = opL0Inv2 N s σ (R ⟨f, hf⟩) := by
          change (R * opL0Inv2 N s σ) ⟨f, hf⟩ = (opL0Inv2 N s σ * R) ⟨f, hf⟩
          rw [hRL0]
      _ = opL0Inv2 N s σ ⟨f, hf⟩ := by congr 1; ext y; exact hInv y
  have hfin := congrArg (fun L : HomogHamSpace N s σ 2 →L[ℝ] HomogHamSpace N s σ 2 ↦
    L ((homologicalMidpoint a)⁻¹ • opL0Inv2 N s σ ⟨f, hf⟩) z) hRU
  change (R (U _)) z = (U (R _)) z at hfin; rwa [hRy] at hfin

end NeumannHomological

end Papers.arxiv_0802_2211
