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

public import Papers.arxiv_0802_2211.KleinGordonNormalForm

import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Klein–Gordon Birkhoff Normal Form Theorem (`Theorem 3.1`, `\label{main}`)

This module formalizes **Theorem 3.1 (`\label{main}`)** of Bambusi, Carati, and Penati
(`arXiv:0802.2211v1`) across `0 ≤ a < 1 / 3` for:

1. **Periodic boundary conditions (`PBC`)**: `1 / 2 < s`, `0 ≤ σ`, `0 ≤ s₁ < s - 1 / 2`, `s₁ ≤ 2`.
2. **Skew-symmetric Dirichlet extension (`DBC`)**: `1 / 2 < s < 5 / 2`, `σ = 0`,
   `0 ≤ s₁ < s - 1 / 2`, preserving `IsSkewSymmetric` and matching `hamTotal`, `chi10`, and `hamZ0`.
3. **Intrinsic Dirichlet space (`DBCPhaseSpace N s 0`)**: lifting the normal-form transformation,
   symplecticity, inverse identity, Hamiltonian conjugacy, and bounds to `DBCPhaseSpace N s 0`.

It also proves the general symplectic Hamiltonian vector-field pullback identity
`hamiltonianVectorField_symplectomorphism_pullback` used in Section 4. All results hold under
standard Lean axioms.

## Source correspondence

* Theorem `3.1` (`(3.10)`–`(3.20)`) of `arXiv:0802.2211v1`.

## Implementation notes

* The first-order remainder `(3.16)` splits
  `𝒯(z) - (z + X_{χ₁₀}(z)) = (𝒯(z) - (z + X_{χ₁}(z))) + X_{χ₁ᵣ}(z)`, retaining both the
  `O(μ^{s₁} ‖z‖²)` piece from `X_{χ₁ᵣ}` and the `μ`-independent `O(‖z‖³)` Lie-flow remainder;
  `(3.15)` uses the repaired real-valued `χ₁₀` of `KleinGordonExplicitChi1.lean`. See
  `README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_0802_2211

open Set Filter Topology
open scoped ContDiff

section PullbackAndSymmetry

/-- Reflection `reflectPhase` commutes with `fromRescaledFourier`. -/
@[simp]
theorem fromRescaledFourier_reflectPhase (N : ℕ) (s σ a : ℝ) (ha : 0 ≤ a)
    (z : PhaseSpace N s σ) :
    fromRescaledFourier N s σ a ha (reflectPhase N s σ z) =
      reflectPhase N s σ (fromRescaledFourier N s σ a ha z) := by
  ext k
  · rw [fromRescaledFourier_fst_coeff, reflectPhase_fst_coeff, reflectPhase_fst_coeff,
      fromRescaledFourier_fst_coeff]
    split_ifs <;> ring
  · rw [fromRescaledFourier_snd_coeff, reflectPhase_snd_coeff, reflectPhase_snd_coeff,
      fromRescaledFourier_snd_coeff]
    split_ifs <;> ring

/-- Reflection `reflectPhase` commutes with `toRescaledFourier`. -/
@[simp]
theorem toRescaledFourier_reflectPhase (N : ℕ) (s σ a : ℝ) (ha : 0 ≤ a)
    (z : PhaseSpace N s σ) :
    toRescaledFourier N s σ a ha (reflectPhase N s σ z) =
      reflectPhase N s σ (toRescaledFourier N s σ a ha z) := by
  ext k
  · rw [toRescaledFourier_fst_coeff, reflectPhase_fst_coeff, reflectPhase_fst_coeff,
      toRescaledFourier_fst_coeff]
    split_ifs <;> ring
  · rw [toRescaledFourier_snd_coeff, reflectPhase_snd_coeff, reflectPhase_snd_coeff,
      toRescaledFourier_snd_coeff]
    split_ifs <;> ring

theorem isSkewSymmetric_fromRescaledFourier_iff {N : ℕ} {s σ a : ℝ} (ha : 0 ≤ a)
    (z : PhaseSpace N s σ) :
    IsSkewSymmetric (fromRescaledFourier N s σ a ha z) ↔ IsSkewSymmetric z := by
  rw [isSkewSymmetric_iff_reflectPhase, isSkewSymmetric_iff_reflectPhase,
    ← fromRescaledFourier_reflectPhase]
  exact (fromRescaledFourier N s σ a ha).injective.eq_iff

theorem isSkewSymmetric_toRescaledFourier_iff {N : ℕ} {s σ a : ℝ} (ha : 0 ≤ a)
    (z : PhaseSpace N s σ) :
    IsSkewSymmetric (toRescaledFourier N s σ a ha z) ↔ IsSkewSymmetric z := by
  rw [isSkewSymmetric_iff_reflectPhase, isSkewSymmetric_iff_reflectPhase,
    ← toRescaledFourier_reflectPhase]
  exact (toRescaledFourier N s σ a ha).injective.eq_iff

/-- Symplectic pullback of Hamiltonian vector fields on `PhaseSpace N s σ`: if `Φ` is
differentiable at `z`, `fderiv ℝ Φ z` preserves `phaseSymplecticForm`, `H_orig` is differentiable
at `Φ z`, and `H_nf` agrees with `H_orig ∘ Φ` near `z`, then
`fderiv ℝ Φ z (X_{H_nf}(z)) = X_{H_orig}(Φ z)`. -/
theorem hamiltonianVectorField_symplectomorphism_pullback {N : ℕ} {s σ : ℝ}
    {Φ : PhaseSpace N s σ → PhaseSpace N s σ} {H_orig H_nf : PhaseSpace N s σ → ℝ}
    {z : PhaseSpace N s σ} (hΦ : DifferentiableAt ℝ Φ z)
    (hSymp : ∀ u v : PhaseSpace N s σ,
      phaseSymplecticForm N s σ (fderiv ℝ Φ z u) (fderiv ℝ Φ z v) =
        phaseSymplecticForm N s σ u v)
    (hH_orig : DifferentiableAt ℝ H_orig (Φ z))
    (hEq : ∀ᶠ y in 𝓝 z, H_orig (Φ y) = H_nf y) :
    fderiv ℝ Φ z ((phaseSymplecticForm N s σ).hamiltonianVectorField H_nf z) =
      (phaseSymplecticForm N s σ).hamiltonianVectorField H_orig (Φ z) := by
  let Ω := phaseSymplecticForm N s σ
  let DΦ : PhaseSpace N s σ →ₗ[ℝ] PhaseSpace N s σ := (fderiv ℝ Φ z).toLinearMap
  have hInj : Function.Injective DΦ := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    refine Ω.nondegenerate.1 u fun v ↦ ?_
    change Ω u v = 0
    rw [← hSymp u v, show fderiv ℝ Φ z u = DΦ u from rfl, hu]
    exact Ω.toBilinForm.zero_left _
  have hSurj : Function.Surjective DΦ := LinearMap.injective_iff_surjective.mp hInj
  have hComp : HasFDerivAt (fun y ↦ H_orig (Φ y)) ((fderiv ℝ H_orig (Φ z)).comp (fderiv ℝ Φ z)) z :=
    hH_orig.hasFDerivAt.comp z hΦ.hasFDerivAt
  have hH_nf : HasFDerivAt H_nf ((fderiv ℝ H_orig (Φ z)).comp (fderiv ℝ Φ z)) z :=
    hComp.congr_of_eventuallyEq (hEq.mono fun y hy ↦ hy.symm)
  rw [(phaseSymplecticForm N s σ).eq_hamiltonianVectorField_iff]
  intro w
  obtain ⟨v, rfl⟩ := hSurj w
  change Ω (fderiv ℝ Φ z (Ω.hamiltonianVectorField H_nf z)) (fderiv ℝ Φ z v) =
    fderiv ℝ H_orig (Φ z) (fderiv ℝ Φ z v)
  rw [hSymp, Ω.apply_hamiltonianVectorField, hH_nf.fderiv, ContinuousLinearMap.comp_apply]

end PullbackAndSymmetry

section NormalFormDefinitions

/-- Continuous linear map form of `fromRescaledFourier`. -/
noncomputable def fromRescaledCLM (N : ℕ) (s σ a : ℝ) (ha : 0 ≤ a) :
    PhaseSpace N s σ →L[ℝ] PhaseSpace N s σ :=
  (fromRescaledFourier N s σ a ha).toLinearMap.toContinuousLinearMap

/-- Continuous linear map form of `toRescaledFourier`. -/
noncomputable def toRescaledCLM (N : ℕ) (s σ a : ℝ) (ha : 0 ≤ a) :
    PhaseSpace N s σ →L[ℝ] PhaseSpace N s σ :=
  (toRescaledFourier N s σ a ha).toLinearMap.toContinuousLinearMap

/-- Periodic cubic Hamiltonian `H₁^{PBC}` pulled back to rescaled Fourier coordinates. -/
noncomputable def hamH1ResPBC {N : ℕ} {s σ a : ℝ} (ha : 0 ≤ a) (α : ℝ) :
    PhaseSpace N s σ → ℝ :=
  fun w ↦ hamH1PBC α (fromRescaledFourier N s σ a ha w)

lemma hamH1ResPBC_def {N : ℕ} {s σ a : ℝ} (ha : 0 ≤ a) (α : ℝ) (w : PhaseSpace N s σ) :
    hamH1ResPBC ha α w = hamH1PBC α (fromRescaledFourier N s σ a ha w) := by rfl

/-- Homogeneous Hamiltonian witness for `hamH1ResPBC`. -/
theorem isHomog_hamH1ResPBC (N : ℕ) (s σ a : ℝ) (ha : 0 ≤ a) (α : ℝ) :
    IsHomogHamClass N s σ 1 (hamH1ResPBC (N := N) (s := s) (σ := σ) ha α) :=
  (isHomogHamClass_hamH1PBC N s σ α).comp_clm (fromRescaledCLM N s σ a ha)

/-- Skew-symmetric cubic Hamiltonian `H₁^{skew}` pulled back to rescaled Fourier coordinates. -/
noncomputable def hamH1ResSkew {N : ℕ} {s σ a : ℝ} (ha : 0 ≤ a) (α : ℝ) :
    PhaseSpace N s σ → ℝ :=
  fun w ↦ hamH1Skew α (fromRescaledFourier N s σ a ha w)

lemma hamH1ResSkew_def {N : ℕ} {s σ a : ℝ} (ha : 0 ≤ a) (α : ℝ) (w : PhaseSpace N s σ) :
    hamH1ResSkew ha α w = hamH1Skew α (fromRescaledFourier N s σ a ha w) := by rfl

/-- Homogeneous Hamiltonian witness for `hamH1ResSkew`. -/
theorem isHomog_hamH1ResSkew (N : ℕ) (s σ a : ℝ) (ha : 0 ≤ a) (α : ℝ) :
    IsHomogHamClass N s σ 1 (hamH1ResSkew (N := N) (s := s) (σ := σ) ha α) :=
  (isHomogHamClass_hamH1Skew N s σ α).comp_clm (fromRescaledCLM N s σ a ha)

/-- Quartic Hamiltonian `H₂` pulled back to rescaled Fourier coordinates. -/
noncomputable def hamH2Res {N : ℕ} {s σ a : ℝ} (ha : 0 ≤ a) (β : ℝ) :
    PhaseSpace N s σ → ℝ :=
  fun w ↦ hamH2 β (fromRescaledFourier N s σ a ha w)

lemma hamH2Res_def {N : ℕ} {s σ a : ℝ} (ha : 0 ≤ a) (β : ℝ) (w : PhaseSpace N s σ) :
    hamH2Res ha β w = hamH2 β (fromRescaledFourier N s σ a ha w) := by rfl

/-- Homogeneous Hamiltonian witness for `hamH2Res`. -/
theorem isHomog_hamH2Res (N : ℕ) (s σ a : ℝ) (ha : 0 ≤ a) (β : ℝ) :
    IsHomogHamClass N s σ 2 (hamH2Res (N := N) (s := s) (σ := σ) ha β) :=
  (isHomogHamClass_hamH2 N s σ β).comp_clm (fromRescaledCLM N s σ a ha)

/-- `N, σ`-independent ball radius `R_*(s, a, α, β)` for Theorem `3.1` (PBC). -/
noncomputable def kgRadiusPBC (s a α β : ℝ) : ℝ :=
  birkhoffRadius a (cubicPBCHamConst s * |α|) (quarticHamConst s * |β|)

lemma kgRadiusPBC_def (s a α β : ℝ) :
    kgRadiusPBC s a α β =
      birkhoffRadius a (cubicPBCHamConst s * |α|) (quarticHamConst s * |β|) := by
  rfl

theorem kgRadiusPBC_pos (s a α β : ℝ) : 0 < kgRadiusPBC s a α β :=
  birkhoffRadius_pos a _ _

/-- `N`-independent ball radius `R_*^{DBC}(s, a, α, β)` for Theorem `3.1` (DBC). -/
noncomputable def kgRadiusDBC (s a α β : ℝ) : ℝ :=
  birkhoffRadius a (cubicDBCHamConst s * |α|) (quarticHamConst s * |β|)

lemma kgRadiusDBC_def (s a α β : ℝ) :
    kgRadiusDBC s a α β =
      birkhoffRadius a (cubicDBCHamConst s * |α|) (quarticHamConst s * |β|) := by
  rfl

theorem kgRadiusDBC_pos (s a α β : ℝ) : 0 < kgRadiusDBC s a α β :=
  birkhoffRadius_pos a _ _

/-- `N`-independent radius in `DBCPhaseSpace N s 0` ensuring `‖dbcExtend w‖ < kgRadiusDBC`. -/
noncomputable def kgRadiusDBCIntrinsic (s a α β : ℝ) : ℝ :=
  kgRadiusDBC s a α β / Real.sqrt 2

lemma kgRadiusDBCIntrinsic_def (s a α β : ℝ) :
    kgRadiusDBCIntrinsic s a α β = kgRadiusDBC s a α β / Real.sqrt 2 := by
  rfl

theorem kgRadiusDBCIntrinsic_pos (s a α β : ℝ) : 0 < kgRadiusDBCIntrinsic s a α β :=
  div_pos (kgRadiusDBC_pos s a α β) (Real.sqrt_pos.mpr zero_lt_two)

/-- Explicit `N, σ`-independent normal-form constant `C_Z(s, a, α, β)` for PBC. -/
noncomputable def kgNFConstPBC (s a α β : ℝ) : ℝ :=
  birkhoffNormalFormConst a (cubicPBCHamConst s * |α|) (quarticHamConst s * |β|)

lemma kgNFConstPBC_def (s a α β : ℝ) :
    kgNFConstPBC s a α β =
      birkhoffNormalFormConst a (cubicPBCHamConst s * |α|) (quarticHamConst s * |β|) := by rfl

/-- Explicit `N, σ`-independent transformation shift constant `C_𝒯(s, a, α, β)` for PBC. -/
noncomputable def kgShiftConstPBC (s a α _β : ℝ) : ℝ :=
  16 * (homologicalConst a * (cubicPBCHamConst s * |α|)) + (1 / 12 : ℝ)

lemma kgShiftConstPBC_def (s a α _β : ℝ) :
    kgShiftConstPBC s a α _β =
      16 * (homologicalConst a * (cubicPBCHamConst s * |α|)) + (1 / 12 : ℝ) := by rfl

/-- Explicit `N, σ`-independent cubic approximation constant `C_approx(s, a, α, β)` for PBC. -/
noncomputable def kgApproxConstPBC (s a α β : ℝ) : ℝ :=
  let C₁ := homologicalConst a * (cubicPBCHamConst s * |α|)
  let C₂ := homologicalConst a * (2 * (cubicPBCHamConst s * |α|) * C₁ + quarticHamConst s * |β|)
  8 * C₂ + 128 * C₁ ^ 2 + 128 * C₁ * C₂ * (97 / 96 : ℝ)

lemma kgApproxConstPBC_def (s a α β : ℝ) :
    kgApproxConstPBC s a α β =
      let C₁ := homologicalConst a * (cubicPBCHamConst s * |α|)
      let C₂ := homologicalConst a * (2 * (cubicPBCHamConst s * |α|) * C₁ + quarticHamConst s * |β|)
      8 * C₂ + 128 * C₁ ^ 2 + 128 * C₁ * C₂ * (97 / 96 : ℝ) := by rfl

/-- Explicit `N, σ`-independent remainder constant `C_R(s, a, α, β)` for PBC. -/
noncomputable def kgRemConstPBC (s a α β : ℝ) : ℝ :=
  let M₁ := cubicPBCHamConst s * |α|
  let M₂ := quarticHamConst s * |β|
  let C₁ := homologicalConst a * M₁
  let F₂ := 2 * M₁ * C₁ + M₂
  let K₃ := 10 * M₁ * C₁ ^ 2 + 20 * M₁ * C₁ ^ 2 + 5 * M₂ * C₁
  2 ^ 10 * K₃ + 24 * F₂

lemma kgRemConstPBC_def (s a α β : ℝ) :
    kgRemConstPBC s a α β =
      let M₁ := cubicPBCHamConst s * |α|
      let M₂ := quarticHamConst s * |β|
      let C₁ := homologicalConst a * M₁
      let F₂ := 2 * M₁ * C₁ + M₂
      let K₃ := 10 * M₁ * C₁ ^ 2 + 20 * M₁ * C₁ ^ 2 + 5 * M₂ * C₁
      2 ^ 10 * K₃ + 24 * F₂ := by rfl

/-- Explicit `N`-independent normal-form constant `C_Z^{DBC}(s, a, α, β)` for DBC. -/
noncomputable def kgNFConstDBC (s a α β : ℝ) : ℝ :=
  birkhoffNormalFormConst a (cubicDBCHamConst s * |α|) (quarticHamConst s * |β|)

lemma kgNFConstDBC_def (s a α β : ℝ) :
    kgNFConstDBC s a α β =
      birkhoffNormalFormConst a (cubicDBCHamConst s * |α|) (quarticHamConst s * |β|) := by rfl

/-- Explicit `N`-independent transformation shift constant `C_𝒯^{DBC}(s, a, α, β)` for DBC. -/
noncomputable def kgShiftConstDBC (s a α _β : ℝ) : ℝ :=
  16 * (homologicalConst a * (cubicDBCHamConst s * |α|)) + (1 / 12 : ℝ)

lemma kgShiftConstDBC_def (s a α _β : ℝ) :
    kgShiftConstDBC s a α _β =
      16 * (homologicalConst a * (cubicDBCHamConst s * |α|)) + (1 / 12 : ℝ) := by rfl

/-- Explicit `N`-independent cubic approximation constant `C_approx^{DBC}(s, a, α, β)` for DBC. -/
noncomputable def kgApproxConstDBC (s a α β : ℝ) : ℝ :=
  let C₁ := homologicalConst a * (cubicDBCHamConst s * |α|)
  let C₂ := homologicalConst a * (2 * (cubicDBCHamConst s * |α|) * C₁ + quarticHamConst s * |β|)
  8 * C₂ + 128 * C₁ ^ 2 + 128 * C₁ * C₂ * (97 / 96 : ℝ)

lemma kgApproxConstDBC_def (s a α β : ℝ) :
    kgApproxConstDBC s a α β =
      let C₁ := homologicalConst a * (cubicDBCHamConst s * |α|)
      let C₂ := homologicalConst a * (2 * (cubicDBCHamConst s * |α|) * C₁ + quarticHamConst s * |β|)
      8 * C₂ + 128 * C₁ ^ 2 + 128 * C₁ * C₂ * (97 / 96 : ℝ) := by rfl

/-- Explicit `N`-independent remainder constant `C_R^{DBC}(s, a, α, β)` for DBC. -/
noncomputable def kgRemConstDBC (s a α β : ℝ) : ℝ :=
  let M₁ := cubicDBCHamConst s * |α|
  let M₂ := quarticHamConst s * |β|
  let C₁ := homologicalConst a * M₁
  let F₂ := 2 * M₁ * C₁ + M₂
  let K₃ := 10 * M₁ * C₁ ^ 2 + 20 * M₁ * C₁ ^ 2 + 5 * M₂ * C₁
  2 ^ 10 * K₃ + 24 * F₂

lemma kgRemConstDBC_def (s a α β : ℝ) :
    kgRemConstDBC s a α β =
      let M₁ := cubicDBCHamConst s * |α|
      let M₂ := quarticHamConst s * |β|
      let C₁ := homologicalConst a * M₁
      let F₂ := 2 * M₁ * C₁ + M₂
      let K₃ := 10 * M₁ * C₁ ^ 2 + 20 * M₁ * C₁ ^ 2 + 5 * M₂ * C₁
      2 ^ 10 * K₃ + 24 * F₂ := by rfl

/-- First-order PBC Birkhoff generator `χ₁^{PBC}` in rescaled coordinates. -/
noncomputable def kgGen1PBC {N : ℕ} {s σ a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1 / 3) (α : ℝ) :
    PhaseSpace N s σ → ℝ :=
  birkhoffGen1 ha0 ha1 (isHomog_hamH1ResPBC N s σ a ha0 α)

lemma kgGen1PBC_def {N : ℕ} {s σ a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1 / 3) (α : ℝ) :
    kgGen1PBC (N := N) (s := s) (σ := σ) ha0 ha1 α =
      birkhoffGen1 ha0 ha1 (isHomog_hamH1ResPBC N s σ a ha0 α) := by
  rfl

/-- PBC Birkhoff normal-form transformation `𝒯^{PBC}` in rescaled coordinates. -/
noncomputable def kgTransformPBC {N : ℕ} {s σ a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1 / 3)
    (α β : ℝ) : PhaseSpace N s σ → PhaseSpace N s σ :=
  birkhoffTransform ha0 ha1 (isHomog_hamH1ResPBC N s σ a ha0 α) (isHomog_hamH2Res N s σ a ha0 β)

lemma kgTransformPBC_def {N : ℕ} {s σ a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1 / 3) (α β : ℝ) :
    kgTransformPBC (N := N) (s := s) (σ := σ) ha0 ha1 α β =
      birkhoffTransform ha0 ha1 (isHomog_hamH1ResPBC N s σ a ha0 α)
        (isHomog_hamH2Res N s σ a ha0 β) := by
  rfl

/-- Inverse PBC Birkhoff normal-form transformation `(𝒯^{PBC})⁻¹` in rescaled coordinates. -/
noncomputable def kgTransformPBCInv {N : ℕ} {s σ a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1 / 3)
    (α β : ℝ) : PhaseSpace N s σ → PhaseSpace N s σ :=
  birkhoffTransformInv ha0 ha1 (isHomog_hamH1ResPBC N s σ a ha0 α)
    (isHomog_hamH2Res N s σ a ha0 β)

lemma kgTransformPBCInv_def {N : ℕ} {s σ a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1 / 3) (α β : ℝ) :
    kgTransformPBCInv (N := N) (s := s) (σ := σ) ha0 ha1 α β =
      birkhoffTransformInv ha0 ha1 (isHomog_hamH1ResPBC N s σ a ha0 α)
        (isHomog_hamH2Res N s σ a ha0 β) := by
  rfl

/-- PBC Birkhoff normal-form quartic term `Z^{PBC} = Z₀ + Z_r^{PBC}`. -/
noncomputable def kgNormalFormPBC {N : ℕ} {s σ a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1 / 3)
    (α β : ℝ) : PhaseSpace N s σ → ℝ :=
  fun z ↦ hamZ0 α β z + hamZrPBC ha0 ha1 α β z

lemma kgNormalFormPBC_def {N : ℕ} {s σ a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1 / 3) (α β : ℝ) :
    kgNormalFormPBC (N := N) (s := s) (σ := σ) ha0 ha1 α β =
      fun z ↦ hamZ0 α β z + hamZrPBC ha0 ha1 α β z := by
  rfl

/-- PBC Birkhoff normal-form remainder `R^{PBC}` of degree `≥ 5`. -/
noncomputable def kgRemainderPBC {N : ℕ} {s σ a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1 / 3)
    (α β : ℝ) : PhaseSpace N s σ → ℝ :=
  birkhoffRemainder ha0 ha1 (isHomog_hamH1ResPBC N s σ a ha0 α)
    (isHomog_hamH2Res N s σ a ha0 β)

lemma kgRemainderPBC_def {N : ℕ} {s σ a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1 / 3) (α β : ℝ) :
    kgRemainderPBC (N := N) (s := s) (σ := σ) ha0 ha1 α β =
      birkhoffRemainder ha0 ha1 (isHomog_hamH1ResPBC N s σ a ha0 α)
        (isHomog_hamH2Res N s σ a ha0 β) := by
  rfl

/-- First-order skew-symmetric DBC Birkhoff generator `χ₁^{skew}` in rescaled coordinates. -/
noncomputable def kgGen1Skew {N : ℕ} {s σ a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1 / 3) (α : ℝ) :
    PhaseSpace N s σ → ℝ :=
  birkhoffGen1 ha0 ha1 (isHomog_hamH1ResSkew N s σ a ha0 α)

lemma kgGen1Skew_def {N : ℕ} {s σ a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1 / 3) (α : ℝ) :
    kgGen1Skew (N := N) (s := s) (σ := σ) ha0 ha1 α =
      birkhoffGen1 ha0 ha1 (isHomog_hamH1ResSkew N s σ a ha0 α) := by
  rfl

/-- Skew-symmetric DBC Birkhoff normal-form transformation `𝒯^{skew}` in rescaled coordinates. -/
noncomputable def kgTransformSkew {N : ℕ} {s σ a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1 / 3)
    (α β : ℝ) : PhaseSpace N s σ → PhaseSpace N s σ :=
  birkhoffTransform ha0 ha1 (isHomog_hamH1ResSkew N s σ a ha0 α)
    (isHomog_hamH2Res N s σ a ha0 β)

lemma kgTransformSkew_def {N : ℕ} {s σ a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1 / 3) (α β : ℝ) :
    kgTransformSkew (N := N) (s := s) (σ := σ) ha0 ha1 α β =
      birkhoffTransform ha0 ha1 (isHomog_hamH1ResSkew N s σ a ha0 α)
        (isHomog_hamH2Res N s σ a ha0 β) := by
  rfl

/-- Inverse skew-symmetric DBC normal-form transformation `(𝒯^{skew})⁻¹` in rescaled coords. -/
noncomputable def kgTransformSkewInv {N : ℕ} {s σ a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1 / 3)
    (α β : ℝ) : PhaseSpace N s σ → PhaseSpace N s σ :=
  birkhoffTransformInv ha0 ha1 (isHomog_hamH1ResSkew N s σ a ha0 α)
    (isHomog_hamH2Res N s σ a ha0 β)

lemma kgTransformSkewInv_def {N : ℕ} {s σ a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1 / 3) (α β : ℝ) :
    kgTransformSkewInv (N := N) (s := s) (σ := σ) ha0 ha1 α β =
      birkhoffTransformInv ha0 ha1 (isHomog_hamH1ResSkew N s σ a ha0 α)
        (isHomog_hamH2Res N s σ a ha0 β) := by
  rfl

/-- Skew-symmetric DBC Birkhoff normal-form quartic term `Z^{skew} = Z₀^{skew} + Z_r^{skew}`. -/
noncomputable def kgNormalFormSkew {N : ℕ} {s σ a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1 / 3)
    (α β : ℝ) : PhaseSpace N s σ → ℝ :=
  fun z ↦ hamZ0Skew α β z + hamZrSkew ha0 ha1 α β z

lemma kgNormalFormSkew_def {N : ℕ} {s σ a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1 / 3) (α β : ℝ) :
    kgNormalFormSkew (N := N) (s := s) (σ := σ) ha0 ha1 α β =
      fun z ↦ hamZ0Skew α β z + hamZrSkew ha0 ha1 α β z := by
  rfl

/-- Skew-symmetric DBC Birkhoff normal-form remainder `R^{skew}` of degree `≥ 5`. -/
noncomputable def kgRemainderSkew {N : ℕ} {s σ a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1 / 3)
    (α β : ℝ) : PhaseSpace N s σ → ℝ :=
  birkhoffRemainder ha0 ha1 (isHomog_hamH1ResSkew N s σ a ha0 α)
    (isHomog_hamH2Res N s σ a ha0 β)

lemma kgRemainderSkew_def {N : ℕ} {s σ a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1 / 3) (α β : ℝ) :
    kgRemainderSkew (N := N) (s := s) (σ := σ) ha0 ha1 α β =
      birkhoffRemainder ha0 ha1 (isHomog_hamH1ResSkew N s σ a ha0 α)
        (isHomog_hamH2Res N s σ a ha0 β) := by
  rfl

end NormalFormDefinitions

section RadiusAndConstantBounds

private lemma lieFlowRadius_anti {r : ℕ} {x y : ℝ} (h : x ≤ y) :
    lieFlowRadius r y ≤ lieFlowRadius r x := by
  rw [lieFlowRadius_def, lieFlowRadius_def, lieOuterRadius_def, lieOuterRadius_def]
  have hx : 0 < 8 * ((r : ℝ) + 1) * max 1 x :=
    mul_pos (by positivity) (lt_of_lt_of_le zero_lt_one (le_max_left 1 x))
  have hy : 0 < 8 * ((r : ℝ) + 1) * max 1 y :=
    mul_pos (by positivity) (lt_of_lt_of_le zero_lt_one (le_max_left 1 y))
  have hle : 8 * ((r : ℝ) + 1) * max 1 x ≤ 8 * ((r : ℝ) + 1) * max 1 y :=
    mul_le_mul_of_nonneg_left (max_le_max_left 1 h) (by positivity)
  exact div_le_div_of_nonneg_right ((inv_le_inv₀ hy hx).2 hle) (by norm_num)

private lemma birkhoffRadius_anti {a m₁ M₁ m₂ M₂ : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1 / 3)
    (hm1 : 0 ≤ m₁) (h1 : m₁ ≤ M₁) (h2 : m₂ ≤ M₂) :
    birkhoffRadius a M₁ M₂ ≤ birkhoffRadius a m₁ m₂ := by
  have hc0 : 0 ≤ homologicalConst a := (homologicalConst_pos ha0 ha1).le
  have h1' : homologicalConst a * m₁ ≤ homologicalConst a * M₁ :=
    mul_le_mul_of_nonneg_left h1 hc0
  have h2' : homologicalConst a * (2 * m₁ * (homologicalConst a * m₁) + m₂) ≤
      homologicalConst a * (2 * M₁ * (homologicalConst a * M₁) + M₂) := by
    have hM1_nn : 0 ≤ M₁ := hm1.trans h1
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ h2) hc0
    exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num)) h1'
      (mul_nonneg hc0 hm1) (mul_nonneg (by norm_num) hM1_nn)
  rw [birkhoffRadius_def, birkhoffRadius_def]
  exact min_le_min (div_le_div_of_nonneg_right (lieFlowRadius_anti h1') (by norm_num))
    (div_le_div_of_nonneg_right (lieFlowRadius_anti h2') (by norm_num))

private lemma mul_birkhoffRadius_le {a m₁ m₂ : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1 / 3)
    (hm1 : 0 ≤ m₁) (hm2 : 0 ≤ m₂) :
    homologicalConst a * (2 * m₁ * (homologicalConst a * m₁) + m₂) *
      birkhoffRadius a m₁ m₂ ≤ (1 / 96 : ℝ) := by
  have hc0 : 0 ≤ homologicalConst a := (homologicalConst_pos ha0 ha1).le
  set c₁ := homologicalConst a * m₁
  set c₂ := homologicalConst a * (2 * m₁ * c₁ + m₂)
  have hc1_nn : 0 ≤ c₁ := mul_nonneg hc0 hm1
  have hc2_nn : 0 ≤ c₂ :=
    mul_nonneg hc0 (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hm1) hc1_nn) hm2)
  have hm_pos : 0 < max 1 c₂ := lt_of_lt_of_le zero_lt_one (le_max_left 1 c₂)
  have hr_le : birkhoffRadius a m₁ m₂ ≤ (96 * max 1 c₂)⁻¹ := by
    rw [birkhoffRadius_def]
    refine (min_le_right (lieFlowRadius 1 (homologicalConst a * m₁) / 2) _).trans ?_
    rw [lieFlowRadius_def, lieOuterRadius_def]
    have hcalc : (8 * (((2 : ℕ) : ℝ) + 1) * max 1 c₂)⁻¹ / 2 / 2 = (96 * max 1 c₂)⁻¹ := by
      norm_num; ring
    exact le_of_eq hcalc
  calc c₂ * birkhoffRadius a m₁ m₂
      ≤ c₂ * (96 * max 1 c₂)⁻¹ := mul_le_mul_of_nonneg_left hr_le hc2_nn
    _ ≤ max 1 c₂ * (96 * max 1 c₂)⁻¹ :=
        mul_le_mul_of_nonneg_right (le_max_right 1 c₂)
          (inv_nonneg.2 (mul_nonneg (by norm_num) hm_pos.le))
    _ = 1 / 96 := by field_simp [hm_pos.ne']

private lemma birkhoff_const_bounds {a m₁ M₁ m₂ M₂ : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1 / 3)
    (hm1 : 0 ≤ m₁) (hm2 : 0 ≤ m₂) (h1 : m₁ ≤ M₁) (h2 : m₂ ≤ M₂) :
    let C₁ := homologicalConst a * M₁
    let F₂ := 2 * M₁ * C₁ + M₂
    let C₂ := homologicalConst a * F₂
    let K₃ := 10 * M₁ * C₁ ^ 2 + 20 * M₁ * C₁ ^ 2 + 5 * M₂ * C₁
    birkhoffNormalFormConst a m₁ m₂ ≤ birkhoffNormalFormConst a M₁ M₂ ∧
      birkhoffShiftConst a m₁ m₂ ≤ 16 * C₁ + (1 / 12 : ℝ) ∧
      birkhoffApproxConst a m₁ m₂ ≤ 8 * C₂ + 128 * C₁ ^ 2 + 128 * C₁ * C₂ * (97 / 96 : ℝ) ∧
      birkhoffRemainderConst a m₁ m₂ ≤ 2 ^ 10 * K₃ + 24 * F₂ := by
  have hc0 : 0 ≤ homologicalConst a := (homologicalConst_pos ha0 ha1).le
  set c₁ := homologicalConst a * m₁; set C₁ := homologicalConst a * M₁
  set f₂ := 2 * m₁ * c₁ + m₂; set F₂ := 2 * M₁ * C₁ + M₂
  set c₂ := homologicalConst a * f₂; set C₂ := homologicalConst a * F₂
  set r := birkhoffRadius a m₁ m₂
  have hM1_nn : 0 ≤ M₁ := hm1.trans h1
  have hM2_nn : 0 ≤ M₂ := hm2.trans h2
  have hc1_nn : 0 ≤ c₁ := mul_nonneg hc0 hm1
  have hc1_le : c₁ ≤ C₁ := mul_le_mul_of_nonneg_left h1 hc0
  have hC1_nn : 0 ≤ C₁ := hc1_nn.trans hc1_le
  have hf2_nn : 0 ≤ f₂ := add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hm1) hc1_nn) hm2
  have hf2_le : f₂ ≤ F₂ := by
    refine add_le_add ?_ h2
    exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num)) hc1_le hc1_nn
      (mul_nonneg (by norm_num) hM1_nn)
  have hc2_nn : 0 ≤ c₂ := mul_nonneg hc0 hf2_nn
  have hc2_le : c₂ ≤ C₂ := mul_le_mul_of_nonneg_left hf2_le hc0
  have hC2_nn : 0 ≤ C₂ := hc2_nn.trans hc2_le
  have hcr : c₂ * r ≤ (1 / 96 : ℝ) := mul_birkhoffRadius_le ha0 ha1 hm1 hm2
  have hr_nn : 0 ≤ r := (birkhoffRadius_pos a m₁ m₂).le
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [birkhoffNormalFormConst_def, birkhoffNormalFormConst_def]
    exact hf2_le
  · rw [birkhoffShiftConst_def]
    change 16 * c₁ + 8 * c₂ * r ≤ 16 * C₁ + 1 / 12
    linarith [show 8 * c₂ * r = 8 * (c₂ * r) from by ring]
  · rw [birkhoffApproxConst_def]
    change 8 * c₂ + 128 * c₁ ^ 2 + 128 * c₁ * c₂ * (1 + c₂ * r) ≤
      8 * C₂ + 128 * C₁ ^ 2 + 128 * C₁ * C₂ * (97 / 96 : ℝ)
    have hp1 : c₁ ^ 2 ≤ C₁ ^ 2 := pow_le_pow_left₀ hc1_nn hc1_le 2
    have hp2 : c₁ * c₂ ≤ C₁ * C₂ := mul_le_mul hc1_le hc2_le hc2_nn hC1_nn
    have hcr97 : 1 + c₂ * r ≤ (97 / 96 : ℝ) := by linarith
    have hp3 : 128 * c₁ * c₂ * (1 + c₂ * r) ≤ 128 * C₁ * C₂ * (97 / 96 : ℝ) := by
      have h128 : 128 * c₁ * c₂ ≤ 128 * C₁ * C₂ := by linarith
      exact mul_le_mul h128 hcr97 (by positivity)
        (mul_nonneg (mul_nonneg (by norm_num) hC1_nn) hC2_nn)
    linarith
  · rw [birkhoffRemainderConst_def]
    set k₃ := 10 * m₁ * c₁ ^ 2 + 20 * m₁ * c₁ ^ 2 + 5 * m₂ * c₁
    set K₃ := 10 * M₁ * C₁ ^ 2 + 20 * M₁ * C₁ ^ 2 + 5 * M₂ * C₁
    have hk₃ : k₃ ≤ K₃ := by
      have hsq : c₁ ^ 2 ≤ C₁ ^ 2 := pow_le_pow_left₀ hc1_nn hc1_le 2
      have h10 : 10 * m₁ * c₁ ^ 2 ≤ 10 * M₁ * C₁ ^ 2 :=
        mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num)) hsq (sq_nonneg _)
          (mul_nonneg (by norm_num) hM1_nn)
      have h20 : 20 * m₁ * c₁ ^ 2 ≤ 20 * M₁ * C₁ ^ 2 :=
        mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num)) hsq (sq_nonneg _)
          (mul_nonneg (by norm_num) hM1_nn)
      have h5 : 5 * m₂ * c₁ ≤ 5 * M₂ * C₁ :=
        mul_le_mul (mul_le_mul_of_nonneg_left h2 (by norm_num)) hc1_le hc1_nn
          (mul_nonneg (by norm_num) hM2_nn)
      dsimp only [k₃, K₃]; linarith
    have hc2r : 2 ^ 7 * (18 * f₂ * c₂) * r ≤ 24 * F₂ := by
      have heq : 2 ^ 7 * (18 * f₂ * c₂) * r = (2304 : ℝ) * f₂ * (c₂ * r) := by ring
      rw [heq]
      calc (2304 : ℝ) * f₂ * (c₂ * r)
          ≤ (2304 : ℝ) * F₂ * (1 / 96 : ℝ) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hf2_le (by norm_num)) hcr
              (mul_nonneg hc2_nn hr_nn) (mul_nonneg (by norm_num) (hf2_nn.trans hf2_le))
        _ = 24 * F₂ := by ring
    change 2 ^ 10 * k₃ + 2 ^ 7 * (18 * f₂ * c₂) * r ≤ 2 ^ 10 * K₃ + 24 * F₂
    linarith

end RadiusAndConstantBounds

section Theorem31

/-- **Theorem 3.1 (`\label{main}`, PBC)**: for `1 / 2 < s`, `0 ≤ σ`, `0 ≤ a < 1 / 3`, and
`0 ≤ s₁ < s - 1 / 2` with `s₁ ≤ 2`, `kgTransformPBC` conjugates `hamTotalPBC ∘ fromRescaledFourier`
on `PhaseSpace N s σ` to `hamH0Rescaled + (hamZ0 + hamZrPBC) + kgRemainderPBC` with all
`N, σ`-independent bounds on `Metric.ball 0 (kgRadiusPBC s a α β)`. -/
theorem theorem_3_1_pbc (N : ℕ) {s σ a s₁ : ℝ} (hs : 1 / 2 < s) (hσ : 0 ≤ σ) (ha0 : 0 ≤ a)
    (ha1 : a < 1 / 3) (hs0 : 0 ≤ s₁) (hs' : 1 / 2 < s - s₁) (hs2 : s₁ ≤ 2) (α β : ℝ) :
    0 < kgRadiusPBC s a α β ∧
      IsHomogHamClass N s σ 2 (kgNormalFormPBC (N := N) (s := s) (σ := σ) ha0 ha1 α β) ∧
      IsInNormalForm (kgNormalFormPBC (N := N) (s := s) (σ := σ) ha0 ha1 α β) ∧
      ContDiff ℝ ∞ (kgTransformPBC (N := N) (s := s) (σ := σ) ha0 ha1 α β) ∧
      ContDiff ℝ ∞ (kgTransformPBCInv (N := N) (s := s) (σ := σ) ha0 ha1 α β) ∧
      (∀ z : PhaseSpace N s σ,
        kgTransformPBCInv ha0 ha1 α β (kgTransformPBC ha0 ha1 α β z) = z ∧
        kgTransformPBC ha0 ha1 α β (kgTransformPBCInv ha0 ha1 α β z) = z ∧
        (∀ u v : PhaseSpace N s σ,
          phaseSymplecticForm N s σ
            (fderiv ℝ (kgTransformPBC ha0 ha1 α β) z u)
            (fderiv ℝ (kgTransformPBC ha0 ha1 α β) z v) =
          phaseSymplecticForm N s σ u v) ∧
        hamTotalPBC a α β (fromRescaledFourier N s σ a ha0 (kgTransformPBC ha0 ha1 α β z)) =
          hamH0Rescaled N s σ a ha0 z + kgNormalFormPBC ha0 ha1 α β z +
            kgRemainderPBC ha0 ha1 α β z ∧
        fderiv ℝ (fun y ↦ fromRescaledFourier N s σ a ha0 (kgTransformPBC ha0 ha1 α β y)) z
          ((phaseSymplecticForm N s σ).hamiltonianVectorField
            (fun y ↦ hamH0Rescaled N s σ a ha0 y + kgNormalFormPBC ha0 ha1 α β y +
              kgRemainderPBC ha0 ha1 α β y) z) =
          (phaseSymplecticForm N s σ).hamiltonianVectorField (hamTotalPBC a α β)
            (fromRescaledFourier N s σ a ha0 (kgTransformPBC ha0 ha1 α β z))) ∧
      (∀ z ∈ Metric.ball (0 : PhaseSpace N s σ) (kgRadiusPBC s a α β),
        ‖(phaseSymplecticForm N s σ).hamiltonianVectorField
            (kgRemainderPBC ha0 ha1 α β) z‖ ≤ kgRemConstPBC s a α β * ‖z‖ ^ 4 ∧
        ‖(phaseSymplecticForm N s σ).hamiltonianVectorField
            (kgNormalFormPBC ha0 ha1 α β) z‖ ≤ kgNFConstPBC s a α β * ‖z‖ ^ 3 ∧
        ‖z - kgTransformPBC ha0 ha1 α β z‖ ≤ kgShiftConstPBC s a α β * ‖z‖ ^ 2 ∧
        ‖phaseCast N s σ (s - s₁) σ
            (kgTransformPBC ha0 ha1 α β z -
              (z + (phaseSymplecticForm N s σ).hamiltonianVectorField (chi10PBC α) z))‖ ≤
          chi1rPBCConst s s₁ a * |α| * (latticeSpacing N) ^ s₁ * ‖z‖ ^ 2 +
            kgApproxConstPBC s a α β * ‖z‖ ^ 3 ∧
        ‖phaseCast N s σ (s - s₁) σ
            ((phaseSymplecticForm N s σ).hamiltonianVectorField
              (hamZrPBC ha0 ha1 α β) z)‖ ≤
          quarticRemPBCConst s s₁ a α β * (latticeSpacing N) ^ s₁ * ‖z‖ ^ 3) := by
  let hH1 := isHomog_hamH1ResPBC N s σ a ha0 α
  let hH2 := isHomog_hamH2Res N s σ a ha0 β
  obtain ⟨-, hZ_cl, hZ_nf, hT_cd, hTi_cd, hGlobal, hBall⟩ :=
    birkhoff_normal_form (N := N) (s := s) (σ := σ) ha0 ha1 hH1 hH2
  have hM1 : hamVecNorm N s σ (hamH1ResPBC ha0 α) ≤ cubicPBCHamConst s * |α| :=
    (hH1.hamVecNorm_le_iff _).2
      (norm_hamiltonianVectorField_hamH1PBC_fromRescaledFourier_le N hs hσ ha0 α)
  have hM2 : hamVecNorm N s σ (hamH2Res ha0 β) ≤ quarticHamConst s * |β| :=
    (hH2.hamVecNorm_le_iff _).2
      (norm_hamiltonianVectorField_hamH2_fromRescaledFourier_le N hs hσ ha0 β)
  have hRad : kgRadiusPBC s a α β ≤ birkhoffRadius a (hamVecNorm N s σ (hamH1ResPBC ha0 α))
      (hamVecNorm N s σ (hamH2Res ha0 β)) :=
    birkhoffRadius_anti ha0 ha1 (hamVecNorm_nonneg _ _ _ _) hM1 hM2
  have hZeq : kgNormalFormPBC ha0 ha1 α β =
      birkhoffNormalForm ha0 ha1 (hamH2Res ha0 β) hH1 := by
    ext z; exact (birkhoffNormalForm_PBC_eq_add ha0 ha1 α β z).symm
  obtain ⟨hcZ, hcT, hcA, hcR⟩ := birkhoff_const_bounds ha0 ha1
    (hamVecNorm_nonneg N s σ _) (hamVecNorm_nonneg N s σ _) hM1 hM2
  refine ⟨kgRadiusPBC_pos s a α β, hZeq ▸ hZ_cl, hZeq ▸ hZ_nf, hT_cd, hTi_cd,
    fun z ↦ ?_, fun z hz ↦ ?_⟩
  · obtain ⟨hL, hR, hSym, hId⟩ := hGlobal z
    have hId' : hamTotalPBC a α β (fromRescaledFourier N s σ a ha0 (kgTransformPBC ha0 ha1 α β z)) =
        hamH0Rescaled N s σ a ha0 z + kgNormalFormPBC ha0 ha1 α β z +
          kgRemainderPBC ha0 ha1 α β z := by
      have htot :
          hamTotalPBC a α β (fromRescaledFourier N s σ a ha0 (kgTransformPBC ha0 ha1 α β z)) =
            hamH0Rescaled N s σ a ha0 (kgTransformPBC ha0 ha1 α β z) +
              hamH1ResPBC ha0 α (kgTransformPBC ha0 ha1 α β z) +
              hamH2Res ha0 β (kgTransformPBC ha0 ha1 α β z) := by
        rw [hamTotalPBC_def, hamH0Rescaled_def, hamH1ResPBC_def, hamH2Res_def]
      rw [htot, kgTransformPBC_def, hId, ← hZeq, ← kgRemainderPBC_def]
    have hΦ : DifferentiableAt ℝ
        (fun y ↦ fromRescaledFourier N s σ a ha0 (kgTransformPBC ha0 ha1 α β y)) z :=
      ((fromRescaledCLM N s σ a ha0).contDiff.comp hT_cd).differentiable (by simp) z
    have hSym' : ∀ u v : PhaseSpace N s σ,
        phaseSymplecticForm N s σ
          (fderiv ℝ (fun y ↦ fromRescaledFourier N s σ a ha0 (kgTransformPBC ha0 ha1 α β y)) z u)
          (fderiv ℝ (fun y ↦ fromRescaledFourier N s σ a ha0 (kgTransformPBC ha0 ha1 α β y)) z v) =
          phaseSymplecticForm N s σ u v := fun u v ↦ by
      have hfd : fderiv ℝ (fun y ↦ fromRescaledCLM N s σ a ha0 (kgTransformPBC ha0 ha1 α β y)) z =
          (fromRescaledCLM N s σ a ha0).comp (fderiv ℝ (kgTransformPBC ha0 ha1 α β) z) :=
        ((fromRescaledCLM N s σ a ha0).hasFDerivAt.comp z
          (hT_cd.differentiable (by simp) z).hasFDerivAt).fderiv
      have hf_coe (x : PhaseSpace N s σ) :
          fromRescaledCLM N s σ a ha0 x = fromRescaledFourier N s σ a ha0 x := rfl
      change phaseSymplecticForm N s σ
        (fderiv ℝ (fun y ↦ fromRescaledCLM N s σ a ha0 (kgTransformPBC ha0 ha1 α β y)) z u)
        (fderiv ℝ (fun y ↦ fromRescaledCLM N s σ a ha0 (kgTransformPBC ha0 ha1 α β y)) z v) = _
      rw [hfd, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        hf_coe, hf_coe, (isSymplectomorphism_fromRescaledFourier N s σ a ha0).apply]
      exact hSym u v
    have hPb := hamiltonianVectorField_symplectomorphism_pullback
      (H_nf := fun y ↦ hamH0Rescaled N s σ a ha0 y + kgNormalFormPBC ha0 ha1 α β y +
        kgRemainderPBC ha0 ha1 α β y)
      hΦ hSym'
      ((contDiff_hamTotalPBC a α β).differentiable (by simp) _)
      (Eventually.of_forall fun y ↦ by
        have hIdy := (hGlobal y).2.2.2
        have htot :
            hamTotalPBC a α β (fromRescaledFourier N s σ a ha0 (kgTransformPBC ha0 ha1 α β y)) =
              hamH0Rescaled N s σ a ha0 (kgTransformPBC ha0 ha1 α β y) +
                hamH1ResPBC ha0 α (kgTransformPBC ha0 ha1 α β y) +
                hamH2Res ha0 β (kgTransformPBC ha0 ha1 α β y) := by
          rw [hamTotalPBC_def, hamH0Rescaled_def, hamH1ResPBC_def, hamH2Res_def]
        rw [htot, kgTransformPBC_def, hIdy, ← hZeq, ← kgRemainderPBC_def])
    exact ⟨hL, hR, hSym, hId', hPb⟩
  · have hz' : z ∈ Metric.ball (0 : PhaseSpace N s σ)
        (birkhoffRadius a (hamVecNorm N s σ (hamH1ResPBC ha0 α))
          (hamVecNorm N s σ (hamH2Res ha0 β))) :=
      Metric.ball_subset_ball hRad hz
    obtain ⟨hbR, hbZ, hbT, hbA⟩ := hBall z hz'
    have hZ' : ‖(phaseSymplecticForm N s σ).hamiltonianVectorField
          (kgNormalFormPBC ha0 ha1 α β) z‖ ≤ kgNFConstPBC s a α β * ‖z‖ ^ 3 := by
      rw [hZeq]
      exact hbZ.trans (mul_le_mul_of_nonneg_right hcZ (pow_nonneg (norm_nonneg z) 3))
    have hR' : ‖(phaseSymplecticForm N s σ).hamiltonianVectorField
          (kgRemainderPBC ha0 ha1 α β) z‖ ≤ kgRemConstPBC s a α β * ‖z‖ ^ 4 :=
      hbR.trans (mul_le_mul_of_nonneg_right hcR (pow_nonneg (norm_nonneg z) 4))
    have hT' : ‖z - kgTransformPBC ha0 ha1 α β z‖ ≤ kgShiftConstPBC s a α β * ‖z‖ ^ 2 :=
      hbT.trans (mul_le_mul_of_nonneg_right hcT (sq_nonneg _))
    have hApprox : ‖phaseCast N s σ (s - s₁) σ (kgTransformPBC ha0 ha1 α β z -
          (z + (phaseSymplecticForm N s σ).hamiltonianVectorField (chi10PBC α) z))‖ ≤
        chi1rPBCConst s s₁ a * |α| * (latticeSpacing N) ^ s₁ * ‖z‖ ^ 2 +
          kgApproxConstPBC s a α β * ‖z‖ ^ 3 := by
      have hX_split : (phaseSymplecticForm N s σ).hamiltonianVectorField (kgGen1PBC ha0 ha1 α) z -
            (phaseSymplecticForm N s σ).hamiltonianVectorField (chi10PBC α) z =
          (phaseSymplecticForm N s σ).hamiltonianVectorField (chi1rPBC ha0 ha1 α) z := by
        symm
        rw [chi1rPBC_def, kgGen1PBC_def]
        exact (phaseSymplecticForm N s σ).hamiltonianVectorField_sub
          ((birkhoffGen1_isHomog ha0 ha1 _).differentiable z)
          ((isHomogHamClass_chi10PBC N s σ α).differentiable z)
      have hvec : kgTransformPBC ha0 ha1 α β z -
            (z + (phaseSymplecticForm N s σ).hamiltonianVectorField (chi10PBC α) z) =
          (kgTransformPBC ha0 ha1 α β z -
            (z + (phaseSymplecticForm N s σ).hamiltonianVectorField (kgGen1PBC ha0 ha1 α) z)) +
            (phaseSymplecticForm N s σ).hamiltonianVectorField (chi1rPBC ha0 ha1 α) z := by
        rw [← hX_split]; abel
      rw [hvec, map_add]
      have h1 : ‖phaseCast N s σ (s - s₁) σ (kgTransformPBC ha0 ha1 α β z -
            (z + (phaseSymplecticForm N s σ).hamiltonianVectorField (kgGen1PBC ha0 ha1 α) z))‖ ≤
          kgApproxConstPBC s a α β * ‖z‖ ^ 3 := by
        calc _ ≤ ‖kgTransformPBC ha0 ha1 α β z -
              (z + (phaseSymplecticForm N s σ).hamiltonianVectorField (kgGen1PBC ha0 ha1 α) z)‖ :=
            norm_phaseCast_le (by linarith) le_rfl _
          _ ≤ birkhoffApproxConst a (hamVecNorm N s σ (hamH1ResPBC ha0 α))
              (hamVecNorm N s σ (hamH2Res ha0 β)) * ‖z‖ ^ 3 := hbA
          _ ≤ kgApproxConstPBC s a α β * ‖z‖ ^ 3 :=
            mul_le_mul_of_nonneg_right hcA (pow_nonneg (norm_nonneg z) 3)
      have h2 := norm_phaseCast_hamiltonianVectorField_chi1rPBC_le N hs' hσ ha0 ha1 hs0 hs2 α z
      exact (norm_add_le _ _).trans (by linarith)
    exact ⟨hR', hZ', hT', hApprox,
      norm_phaseCast_hamiltonianVectorField_hamZrPBC_le N hs' hσ ha0 ha1 hs0 hs2 α β z⟩

/-- **Theorem 3.1 (`\label{main}`, skew-symmetric DBC)**: for `1 / 2 < s < 5 / 2`, `σ = 0`,
`0 ≤ a < 1 / 3`, and `0 ≤ s₁ < s - 1 / 2`, `kgTransformSkew` preserves `IsSkewSymmetric`,
conjugates `hamTotal ∘ fromRescaledFourier` on `IsSkewSymmetric` to
`hamH0Rescaled + (hamZ0 + hamZrSkew) + kgRemainderSkew`, and satisfies all `N`-independent bounds
on `Metric.ball 0 (kgRadiusDBC s a α β)`. -/
theorem theorem_3_1_dbc (N : ℕ) {s a s₁ : ℝ} (hs1 : 1 / 2 < s) (hs2 : s < 5 / 2)
    (ha0 : 0 ≤ a) (ha1 : a < 1 / 3) (hs0 : 0 ≤ s₁) (hs' : 1 / 2 < s - s₁) (α β : ℝ) :
    0 < kgRadiusDBC s a α β ∧
      IsHomogHamClass N s 0 2 (kgNormalFormSkew (N := N) (s := s) (σ := 0) ha0 ha1 α β) ∧
      IsInNormalForm (kgNormalFormSkew (N := N) (s := s) (σ := 0) ha0 ha1 α β) ∧
      ContDiff ℝ ∞ (kgTransformSkew (N := N) (s := s) (σ := 0) ha0 ha1 α β) ∧
      ContDiff ℝ ∞ (kgTransformSkewInv (N := N) (s := s) (σ := 0) ha0 ha1 α β) ∧
      (∀ z : PhaseSpace N s 0,
        kgTransformSkewInv ha0 ha1 α β (kgTransformSkew ha0 ha1 α β z) = z ∧
        kgTransformSkew ha0 ha1 α β (kgTransformSkewInv ha0 ha1 α β z) = z ∧
        (IsSkewSymmetric z → IsSkewSymmetric (kgTransformSkew ha0 ha1 α β z)) ∧
        (IsSkewSymmetric z → IsSkewSymmetric (kgTransformSkewInv ha0 ha1 α β z)) ∧
        (∀ u v : PhaseSpace N s 0,
          phaseSymplecticForm N s 0
            (fderiv ℝ (kgTransformSkew ha0 ha1 α β) z u)
            (fderiv ℝ (kgTransformSkew ha0 ha1 α β) z v) =
          phaseSymplecticForm N s 0 u v) ∧
        (IsSkewSymmetric z →
          hamTotal a α β (fromRescaledFourier N s 0 a ha0 (kgTransformSkew ha0 ha1 α β z)) =
            hamH0Rescaled N s 0 a ha0 z + (hamZ0 α β z + hamZrSkew ha0 ha1 α β z) +
              kgRemainderSkew ha0 ha1 α β z ∧
          (phaseSymplecticForm N s 0).hamiltonianVectorField (kgNormalFormSkew ha0 ha1 α β) z =
            (phaseSymplecticForm N s 0).hamiltonianVectorField
              (fun y ↦ hamZ0 α β y + hamZrSkew ha0 ha1 α β y) z ∧
          fderiv ℝ (fun y ↦ fromRescaledFourier N s 0 a ha0 (kgTransformSkew ha0 ha1 α β y)) z
            ((phaseSymplecticForm N s 0).hamiltonianVectorField
              (fun y ↦ hamH0Rescaled N s 0 a ha0 y + kgNormalFormSkew ha0 ha1 α β y +
                kgRemainderSkew ha0 ha1 α β y) z) =
            (phaseSymplecticForm N s 0).hamiltonianVectorField (hamTotal a α β)
              (fromRescaledFourier N s 0 a ha0 (kgTransformSkew ha0 ha1 α β z)))) ∧
      (∀ z ∈ Metric.ball (0 : PhaseSpace N s 0) (kgRadiusDBC s a α β),
        ‖(phaseSymplecticForm N s 0).hamiltonianVectorField
            (kgRemainderSkew ha0 ha1 α β) z‖ ≤ kgRemConstDBC s a α β * ‖z‖ ^ 4 ∧
        ‖(phaseSymplecticForm N s 0).hamiltonianVectorField
            (kgNormalFormSkew ha0 ha1 α β) z‖ ≤ kgNFConstDBC s a α β * ‖z‖ ^ 3 ∧
        ‖z - kgTransformSkew ha0 ha1 α β z‖ ≤ kgShiftConstDBC s a α β * ‖z‖ ^ 2 ∧
        ‖phaseCast N s 0 (s - s₁) 0
            (kgTransformSkew ha0 ha1 α β z -
              (z + (phaseSymplecticForm N s 0).hamiltonianVectorField (chi10Skew α) z))‖ ≤
          chi1rDBCConst s s₁ a * |α| * (latticeSpacing N) ^ s₁ * ‖z‖ ^ 2 +
            kgApproxConstDBC s a α β * ‖z‖ ^ 3 ∧
        ‖phaseCast N s 0 (s - s₁) 0
            ((phaseSymplecticForm N s 0).hamiltonianVectorField
              (hamZrSkew ha0 ha1 α β) z)‖ ≤
          quarticRemDBCConst s s₁ a α β * (latticeSpacing N) ^ s₁ * ‖z‖ ^ 3) := by
  let hH1 := isHomog_hamH1ResSkew N s 0 a ha0 α
  let hH2 := isHomog_hamH2Res N s 0 a ha0 β
  obtain ⟨-, hZ_cl, hZ_nf, hT_cd, hTi_cd, hGlobal, hBall⟩ :=
    birkhoff_normal_form (N := N) (s := s) (σ := 0) ha0 ha1 hH1 hH2
  have hM1 : hamVecNorm N s 0 (hamH1ResSkew ha0 α) ≤ cubicDBCHamConst s * |α| :=
    (hH1.hamVecNorm_le_iff _).2
      (norm_hamiltonianVectorField_hamH1Skew_fromRescaledFourier_le N hs1 hs2 ha0 α)
  have hM2 : hamVecNorm N s 0 (hamH2Res ha0 β) ≤ quarticHamConst s * |β| :=
    (hH2.hamVecNorm_le_iff _).2
      (norm_hamiltonianVectorField_hamH2_fromRescaledFourier_le N hs1 le_rfl ha0 β)
  have hRad : kgRadiusDBC s a α β ≤ birkhoffRadius a (hamVecNorm N s 0 (hamH1ResSkew ha0 α))
      (hamVecNorm N s 0 (hamH2Res ha0 β)) :=
    birkhoffRadius_anti ha0 ha1 (hamVecNorm_nonneg _ _ _ _) hM1 hM2
  have hZeq : kgNormalFormSkew ha0 ha1 α β =
      birkhoffNormalForm ha0 ha1 (hamH2Res ha0 β) hH1 := by
    ext z; exact (birkhoffNormalForm_Skew_eq_add ha0 ha1 α β z).symm
  have hInv1 : ∀ y : PhaseSpace N s 0, hamH1ResSkew ha0 α (reflectPhase N s 0 y) =
      hamH1ResSkew ha0 α y := fun y ↦ by
    dsimp [hamH1ResSkew]
    rw [fromRescaledFourier_reflectPhase, hamH1Skew_reflectPhase]
  have hInv2 : ∀ y : PhaseSpace N s 0, hamH2Res ha0 β (reflectPhase N s 0 y) =
      hamH2Res ha0 β y := fun y ↦ by
    dsimp [hamH2Res]
    rw [fromRescaledFourier_reflectPhase, hamH2_reflectPhase]
  obtain ⟨hcZ, hcT, hcA, hcR⟩ := birkhoff_const_bounds ha0 ha1
    (hamVecNorm_nonneg N s 0 _) (hamVecNorm_nonneg N s 0 _) hM1 hM2
  refine ⟨kgRadiusDBC_pos s a α β, hZeq ▸ hZ_cl, hZeq ▸ hZ_nf, hT_cd, hTi_cd,
    fun z ↦ ?_, fun z hz ↦ ?_⟩
  · obtain ⟨hL, hR, hSym, hId⟩ := hGlobal z
    have hRef := birkhoff_reflectPhase ha0 ha1 hH1 hH2 hInv1 hInv2 z
    have hSkT : IsSkewSymmetric z → IsSkewSymmetric (kgTransformSkew ha0 ha1 α β z) := fun hz ↦ by
      rw [isSkewSymmetric_iff_reflectPhase] at hz ⊢
      rw [kgTransformSkew, ← hRef.2.2.2.1, hz]
    have hSkTi : IsSkewSymmetric z → IsSkewSymmetric (kgTransformSkewInv ha0 ha1 α β z) :=
      fun hz ↦ by
        rw [isSkewSymmetric_iff_reflectPhase] at hz ⊢
        rw [kgTransformSkewInv, ← hRef.2.2.2.2.1, hz]
    refine ⟨hL, hR, hSkT, hSkTi, hSym, fun hz ↦ ?_⟩
    have hTz_sk : IsSkewSymmetric
        (fromRescaledFourier N s 0 a ha0 (kgTransformSkew ha0 ha1 α β z)) :=
      (isSkewSymmetric_fromRescaledFourier_iff ha0 _).2 (hSkT hz)
    have htot_eq : hamTotal a α β
        (fromRescaledFourier N s 0 a ha0 (kgTransformSkew ha0 ha1 α β z)) =
        hamH0Rescaled N s 0 a ha0 (kgTransformSkew ha0 ha1 α β z) +
          hamH1ResSkew ha0 α (kgTransformSkew ha0 ha1 α β z) +
          hamH2Res ha0 β (kgTransformSkew ha0 ha1 α β z) := by
      rw [hamTotal_def, hamH0Rescaled_def, hamH1ResSkew_def, hamH2Res_def,
        hamH1Skew_eq_hamH1_of_isSkewSymmetric α hTz_sk]
    have hId' : hamTotal a α β (fromRescaledFourier N s 0 a ha0 (kgTransformSkew ha0 ha1 α β z)) =
        hamH0Rescaled N s 0 a ha0 z + (hamZ0 α β z + hamZrSkew ha0 ha1 α β z) +
          kgRemainderSkew ha0 ha1 α β z := by
      rw [htot_eq, kgTransformSkew_def, hId, ← hZeq, kgNormalFormSkew_def]
      dsimp only
      rw [hamZ0Skew_eq_hamZ0_of_isSkewSymmetric α β hz, ← kgRemainderSkew_def]
    have hXZ_eq : (phaseSymplecticForm N s 0).hamiltonianVectorField
          (kgNormalFormSkew ha0 ha1 α β) z =
        (phaseSymplecticForm N s 0).hamiltonianVectorField
          (fun y ↦ hamZ0 α β y + hamZrSkew ha0 ha1 α β y) z := by
      have hd0 : DifferentiableAt ℝ (hamZ0Skew (N := N) (s := s) (σ := 0) α β) z :=
        (((isHomogHamClass_hamZ0 N s 0 (-1) 0).comp_clm (skewProj N s 0)).const_mul (α ^ 2) |>.add
          (isHomogHamClass_hamZ0 N s 0 0 β)).differentiable z |>.congr_of_eventuallyEq
          (Eventually.of_forall fun w ↦ by
            simp only [hamZ0Skew_def, hamZ0_def, nlsGammaTilde_def, Pi.add_apply]; ring)
      have hd0' : DifferentiableAt ℝ (hamZ0 (N := N) (s := s) (σ := 0) α β) z :=
        (isHomogHamClass_hamZ0 N s 0 α β).differentiable z
      have hdr : DifferentiableAt ℝ (hamZrSkew (N := N) (s := s) (σ := 0) ha0 ha1 α β) z :=
        (isHomogHamClass_hamZrSkew ha0 ha1 α β).differentiable z
      have hadd1 := (phaseSymplecticForm N s 0).hamiltonianVectorField_const_mul_add_const_mul
        hd0 hdr 1 1
      have hadd2 := (phaseSymplecticForm N s 0).hamiltonianVectorField_const_mul_add_const_mul
        hd0' hdr 1 1
      simp only [one_mul, one_smul] at hadd1 hadd2
      change (phaseSymplecticForm N s 0).hamiltonianVectorField
        (fun w ↦ hamZ0Skew α β w + hamZrSkew ha0 ha1 α β w) z = _
      rw [hadd1, hadd2, hamiltonianVectorField_hamZ0Skew_eq_of_isSkewSymmetric α β hz]
    have hΦ : DifferentiableAt ℝ
        (fun y ↦ fromRescaledFourier N s 0 a ha0 (kgTransformSkew ha0 ha1 α β y)) z :=
      ((fromRescaledCLM N s 0 a ha0).contDiff.comp hT_cd).differentiable (by simp) z
    have hSym' : ∀ u v : PhaseSpace N s 0,
        phaseSymplecticForm N s 0
          (fderiv ℝ (fun y ↦ fromRescaledFourier N s 0 a ha0 (kgTransformSkew ha0 ha1 α β y)) z u)
          (fderiv ℝ (fun y ↦ fromRescaledFourier N s 0 a ha0 (kgTransformSkew ha0 ha1 α β y)) z v) =
          phaseSymplecticForm N s 0 u v := fun u v ↦ by
      have hfd : fderiv ℝ (fun y ↦ fromRescaledCLM N s 0 a ha0 (kgTransformSkew ha0 ha1 α β y)) z =
          (fromRescaledCLM N s 0 a ha0).comp (fderiv ℝ (kgTransformSkew ha0 ha1 α β) z) :=
        ((fromRescaledCLM N s 0 a ha0).hasFDerivAt.comp z
          (hT_cd.differentiable (by simp) z).hasFDerivAt).fderiv
      have hf_coe (x : PhaseSpace N s 0) :
          fromRescaledCLM N s 0 a ha0 x = fromRescaledFourier N s 0 a ha0 x := rfl
      change phaseSymplecticForm N s 0
        (fderiv ℝ (fun y ↦ fromRescaledCLM N s 0 a ha0 (kgTransformSkew ha0 ha1 α β y)) z u)
        (fderiv ℝ (fun y ↦ fromRescaledCLM N s 0 a ha0 (kgTransformSkew ha0 ha1 α β y)) z v) = _
      rw [hfd, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        hf_coe, hf_coe, (isSymplectomorphism_fromRescaledFourier N s 0 a ha0).apply]
      exact hSym u v
    have hPb_skew := hamiltonianVectorField_symplectomorphism_pullback
      (H_nf := fun y ↦ hamH0Rescaled N s 0 a ha0 y + kgNormalFormSkew ha0 ha1 α β y +
        kgRemainderSkew ha0 ha1 α β y)
      hΦ hSym'
      (((contDiff_hamH0 a).add (contDiff_hamH1Skew α)).add (contDiff_hamH2 β)
        |>.differentiable (by simp) _)
      (Eventually.of_forall fun y ↦ by
        have htot :
            hamH0 a (fromRescaledFourier N s 0 a ha0 (kgTransformSkew ha0 ha1 α β y)) +
                hamH1Skew α (fromRescaledFourier N s 0 a ha0 (kgTransformSkew ha0 ha1 α β y)) +
                hamH2 β (fromRescaledFourier N s 0 a ha0 (kgTransformSkew ha0 ha1 α β y)) =
              hamH0Rescaled N s 0 a ha0 (kgTransformSkew ha0 ha1 α β y) +
                hamH1ResSkew ha0 α (kgTransformSkew ha0 ha1 α β y) +
                hamH2Res ha0 β (kgTransformSkew ha0 ha1 α β y) := by
          rw [← hamH0Rescaled_def, ← hamH1ResSkew_def, ← hamH2Res_def]
        exact htot.trans (by
          rw [kgTransformSkew_def, (hGlobal y).2.2.2, ← hZeq, ← kgRemainderSkew_def]))
    let w := fromRescaledFourier N s 0 a ha0 (kgTransformSkew ha0 ha1 α β z)
    have hX_orig : (phaseSymplecticForm N s 0).hamiltonianVectorField
          (fun y ↦ hamH0 a y + hamH1Skew α y + hamH2 β y) w =
        (phaseSymplecticForm N s 0).hamiltonianVectorField (hamTotal a α β) w := by
      have h0 := (contDiff_hamH0 a).differentiable (by simp) w
      have h1s := (contDiff_hamH1Skew α).differentiable (by simp) w
      have h1 := (contDiff_hamH1 α).differentiable (by simp) w
      have h2 := (contDiff_hamH2 β).differentiable (by simp) w
      have ha1 := (phaseSymplecticForm N s 0).hamiltonianVectorField_const_mul_add_const_mul
        (h0.add h1s) h2 1 1
      have ha2 := (phaseSymplecticForm N s 0).hamiltonianVectorField_const_mul_add_const_mul
        h0 h1s 1 1
      have hb1 := (phaseSymplecticForm N s 0).hamiltonianVectorField_const_mul_add_const_mul
        (h0.add h1) h2 1 1
      have hb2 := (phaseSymplecticForm N s 0).hamiltonianVectorField_const_mul_add_const_mul
        h0 h1 1 1
      simp only [one_mul, one_smul] at ha1 ha2 hb1 hb2
      have hxs : (phaseSymplecticForm N s 0).hamiltonianVectorField (hamH1Skew α) w =
          (phaseSymplecticForm N s 0).hamiltonianVectorField (hamH1 α) w := by
        rw [hamiltonianVectorField_hamH1Skew, (skewProj_eq_self_iff w).2 hTz_sk]
      have hLHS : (phaseSymplecticForm N s 0).hamiltonianVectorField
          (fun y ↦ hamH0 a y + hamH1Skew α y + hamH2 β y) w =
          ((phaseSymplecticForm N s 0).hamiltonianVectorField (hamH0 a) w +
            (phaseSymplecticForm N s 0).hamiltonianVectorField (hamH1Skew α) w) +
          (phaseSymplecticForm N s 0).hamiltonianVectorField (hamH2 β) w :=
        ha1.trans
          (congrArg (· + (phaseSymplecticForm N s 0).hamiltonianVectorField (hamH2 β) w) ha2)
      have hRHS : (phaseSymplecticForm N s 0).hamiltonianVectorField
          (hamTotal a α β) w =
          ((phaseSymplecticForm N s 0).hamiltonianVectorField (hamH0 a) w +
            (phaseSymplecticForm N s 0).hamiltonianVectorField (hamH1 α) w) +
          (phaseSymplecticForm N s 0).hamiltonianVectorField (hamH2 β) w := by
        rw [show hamTotal a α β = fun y ↦ hamH0 a y + hamH1 α y + hamH2 β y from
          funext fun y ↦ hamTotal_def a α β y]
        exact hb1.trans
          (congrArg (· + (phaseSymplecticForm N s 0).hamiltonianVectorField (hamH2 β) w) hb2)
      rw [hLHS, hRHS, hxs]
    exact ⟨hId', hXZ_eq, hPb_skew.trans hX_orig⟩
  · have hz' : z ∈ Metric.ball (0 : PhaseSpace N s 0)
        (birkhoffRadius a (hamVecNorm N s 0 (hamH1ResSkew ha0 α))
          (hamVecNorm N s 0 (hamH2Res ha0 β))) :=
      Metric.ball_subset_ball hRad hz
    obtain ⟨hbR, hbZ, hbT, hbA⟩ := hBall z hz'
    have hZ' : ‖(phaseSymplecticForm N s 0).hamiltonianVectorField
          (kgNormalFormSkew ha0 ha1 α β) z‖ ≤ kgNFConstDBC s a α β * ‖z‖ ^ 3 := by
      rw [hZeq]
      exact hbZ.trans (mul_le_mul_of_nonneg_right hcZ (pow_nonneg (norm_nonneg z) 3))
    have hR' : ‖(phaseSymplecticForm N s 0).hamiltonianVectorField
          (kgRemainderSkew ha0 ha1 α β) z‖ ≤ kgRemConstDBC s a α β * ‖z‖ ^ 4 :=
      hbR.trans (mul_le_mul_of_nonneg_right hcR (pow_nonneg (norm_nonneg z) 4))
    have hT' : ‖z - kgTransformSkew ha0 ha1 α β z‖ ≤ kgShiftConstDBC s a α β * ‖z‖ ^ 2 :=
      hbT.trans (mul_le_mul_of_nonneg_right hcT (sq_nonneg _))
    have hApprox : ‖phaseCast N s 0 (s - s₁) 0 (kgTransformSkew ha0 ha1 α β z -
          (z + (phaseSymplecticForm N s 0).hamiltonianVectorField (chi10Skew α) z))‖ ≤
        chi1rDBCConst s s₁ a * |α| * (latticeSpacing N) ^ s₁ * ‖z‖ ^ 2 +
          kgApproxConstDBC s a α β * ‖z‖ ^ 3 := by
      have hX_split : (phaseSymplecticForm N s 0).hamiltonianVectorField (kgGen1Skew ha0 ha1 α) z -
            (phaseSymplecticForm N s 0).hamiltonianVectorField (chi10Skew α) z =
          (phaseSymplecticForm N s 0).hamiltonianVectorField (chi1rSkew ha0 ha1 α) z := by
        symm
        rw [chi1rSkew_def, kgGen1Skew_def]
        exact (phaseSymplecticForm N s 0).hamiltonianVectorField_sub
          ((birkhoffGen1_isHomog ha0 ha1 _).differentiable z)
          ((isHomogHamClass_chi10Skew N s 0 α).differentiable z)
      have hvec : kgTransformSkew ha0 ha1 α β z -
            (z + (phaseSymplecticForm N s 0).hamiltonianVectorField (chi10Skew α) z) =
          (kgTransformSkew ha0 ha1 α β z -
            (z + (phaseSymplecticForm N s 0).hamiltonianVectorField (kgGen1Skew ha0 ha1 α) z)) +
            (phaseSymplecticForm N s 0).hamiltonianVectorField (chi1rSkew ha0 ha1 α) z := by
        rw [← hX_split]; abel
      rw [hvec, map_add]
      have h1 : ‖phaseCast N s 0 (s - s₁) 0 (kgTransformSkew ha0 ha1 α β z -
            (z + (phaseSymplecticForm N s 0).hamiltonianVectorField (kgGen1Skew ha0 ha1 α) z))‖ ≤
          kgApproxConstDBC s a α β * ‖z‖ ^ 3 := by
        calc _ ≤ ‖kgTransformSkew ha0 ha1 α β z -
              (z + (phaseSymplecticForm N s 0).hamiltonianVectorField (kgGen1Skew ha0 ha1 α) z)‖ :=
            norm_phaseCast_le (by linarith) le_rfl _
          _ ≤ birkhoffApproxConst a (hamVecNorm N s 0 (hamH1ResSkew ha0 α))
              (hamVecNorm N s 0 (hamH2Res ha0 β)) * ‖z‖ ^ 3 := hbA
          _ ≤ kgApproxConstDBC s a α β * ‖z‖ ^ 3 :=
            mul_le_mul_of_nonneg_right hcA (pow_nonneg (norm_nonneg z) 3)
      have h2 := norm_phaseCast_hamiltonianVectorField_chi1rSkew_le N hs' hs2 ha0 ha1 hs0 α z
      exact (norm_add_le _ _).trans (by linarith)
    exact ⟨hR', hZ', hT', hApprox,
      norm_phaseCast_hamiltonianVectorField_hamZrSkew_le N hs' hs2 ha0 ha1 hs0 α β z⟩

end Theorem31

section IntrinsicDBC

/-- Continuous linear left-inverse projection `PhaseSpace N s σ →L[ℝ] DBCPhaseSpace N s σ`
restricting `(p, q)` to the interior Dirichlet sites `{1, ..., N}`. -/
noncomputable def dbcProject (N : ℕ) (s σ : ℝ) : PhaseSpace N s σ →L[ℝ] DBCPhaseSpace N s σ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z ↦
        ⟨fun j ↦ toSiteSeq z.1 ⟨(j.1 : ℤ) + 1, by omega⟩,
         fun j ↦ toSiteSeq z.2 ⟨(j.1 : ℤ) + 1, by omega⟩⟩
      map_add' := fun z w ↦ by
        ext j <;> simp [toSiteSeq_add]
      map_smul' := fun c z ↦ by
        ext j <;> simp [toSiteSeq_smul] }

@[simp]
theorem dbcProject_dbcExtend (N : ℕ) (s σ : ℝ) (w : DBCPhaseSpace N s σ) :
    dbcProject N s σ (dbcExtend N s σ w) = w := by
  ext j
  · change toSiteSeq (dbcExtend N s σ w).1 ⟨(j.1 : ℤ) + 1, by omega⟩ = w.1 j
    rw [toSiteSeq_dbcExtend_fst, dbcExtendSite_def]
    simp only [show (1 : ℤ) ≤ (j.1 : ℤ) + 1 by omega, ↓reduceDIte]
    congr 1; ext; simp
  · change toSiteSeq (dbcExtend N s σ w).2 ⟨(j.1 : ℤ) + 1, by omega⟩ = w.2 j
    rw [toSiteSeq_dbcExtend_snd, dbcExtendSite_def]
    simp only [show (1 : ℤ) ≤ (j.1 : ℤ) + 1 by omega, ↓reduceDIte]
    congr 1; ext; simp

theorem dbcExtend_dbcProject_of_isSkewSymmetric {N : ℕ} {s σ : ℝ} {z : PhaseSpace N s σ}
    (hz : IsSkewSymmetric z) :
    dbcExtend N s σ (dbcProject N s σ z) = z := by
  obtain ⟨w, rfl⟩ := (mem_range_dbcExtend_iff z).mpr hz
  rw [dbcProject_dbcExtend]

/-- Intrinsic Birkhoff normal-form transformation on `DBCPhaseSpace N s 0` obtained by lifting
`fromRescaledFourier ∘ kgTransformSkew ∘ toRescaledFourier` via `dbcExtend`. -/
noncomputable def kgTransformDBC {N : ℕ} {s a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1 / 3) (α β : ℝ)
    (w : DBCPhaseSpace N s 0) : DBCPhaseSpace N s 0 :=
  dbcProject N s 0 (fromRescaledFourier N s 0 a ha0
    (kgTransformSkew ha0 ha1 α β (toRescaledFourier N s 0 a ha0 (dbcExtend N s 0 w))))

lemma kgTransformDBC_def {N : ℕ} {s a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1 / 3) (α β : ℝ)
    (w : DBCPhaseSpace N s 0) :
    kgTransformDBC ha0 ha1 α β w =
      dbcProject N s 0 (fromRescaledFourier N s 0 a ha0
        (kgTransformSkew ha0 ha1 α β (toRescaledFourier N s 0 a ha0 (dbcExtend N s 0 w)))) := by
  rfl

/-- Inverse intrinsic Birkhoff transformation on `DBCPhaseSpace N s 0`. -/
noncomputable def kgTransformDBCInv {N : ℕ} {s a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1 / 3) (α β : ℝ)
    (w : DBCPhaseSpace N s 0) : DBCPhaseSpace N s 0 :=
  dbcProject N s 0 (fromRescaledFourier N s 0 a ha0
    (kgTransformSkewInv ha0 ha1 α β (toRescaledFourier N s 0 a ha0 (dbcExtend N s 0 w))))

lemma kgTransformDBCInv_def {N : ℕ} {s a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1 / 3) (α β : ℝ)
    (w : DBCPhaseSpace N s 0) :
    kgTransformDBCInv ha0 ha1 α β w =
      dbcProject N s 0 (fromRescaledFourier N s 0 a ha0
        (kgTransformSkewInv ha0 ha1 α β (toRescaledFourier N s 0 a ha0 (dbcExtend N s 0 w)))) := by
  rfl

theorem dbcExtend_kgTransformDBC {N : ℕ} {s a : ℝ} (hs1 : 1 / 2 < s) (hs2 : s < 5 / 2)
    (ha0 : 0 ≤ a) (ha1 : a < 1 / 3) (α β : ℝ) (w : DBCPhaseSpace N s 0) :
    dbcExtend N s 0 (kgTransformDBC ha0 ha1 α β w) =
      fromRescaledFourier N s 0 a ha0
        (kgTransformSkew ha0 ha1 α β (toRescaledFourier N s 0 a ha0 (dbcExtend N s 0 w))) := by
  have hT :=
    (theorem_3_1_dbc N hs1 hs2 ha0 ha1 le_rfl (by linarith : 1 / 2 < s - 0) α β).2.2.2.2.2.1
  have hsk0 : IsSkewSymmetric (toRescaledFourier N s 0 a ha0 (dbcExtend N s 0 w)) :=
    (isSkewSymmetric_toRescaledFourier_iff ha0 _).2 (isSkewSymmetric_dbcExtend w)
  have hsk1 : IsSkewSymmetric (fromRescaledFourier N s 0 a ha0
      (kgTransformSkew ha0 ha1 α β (toRescaledFourier N s 0 a ha0 (dbcExtend N s 0 w)))) :=
    (isSkewSymmetric_fromRescaledFourier_iff ha0 _).2 ((hT _).2.2.1 hsk0)
  exact dbcExtend_dbcProject_of_isSkewSymmetric hsk1

theorem dbcExtend_kgTransformDBCInv {N : ℕ} {s a : ℝ} (hs1 : 1 / 2 < s) (hs2 : s < 5 / 2)
    (ha0 : 0 ≤ a) (ha1 : a < 1 / 3) (α β : ℝ) (w : DBCPhaseSpace N s 0) :
    dbcExtend N s 0 (kgTransformDBCInv ha0 ha1 α β w) =
      fromRescaledFourier N s 0 a ha0
        (kgTransformSkewInv ha0 ha1 α β (toRescaledFourier N s 0 a ha0 (dbcExtend N s 0 w))) := by
  have hT :=
    (theorem_3_1_dbc N hs1 hs2 ha0 ha1 le_rfl (by linarith : 1 / 2 < s - 0) α β).2.2.2.2.2.1
  have hsk0 : IsSkewSymmetric (toRescaledFourier N s 0 a ha0 (dbcExtend N s 0 w)) :=
    (isSkewSymmetric_toRescaledFourier_iff ha0 _).2 (isSkewSymmetric_dbcExtend w)
  have hsk1 : IsSkewSymmetric (fromRescaledFourier N s 0 a ha0
      (kgTransformSkewInv ha0 ha1 α β (toRescaledFourier N s 0 a ha0 (dbcExtend N s 0 w)))) :=
    (isSkewSymmetric_fromRescaledFourier_iff ha0 _).2 ((hT _).2.2.2.1 hsk0)
  exact dbcExtend_dbcProject_of_isSkewSymmetric hsk1

/-- **Theorem 3.1 (`\label{main}`, intrinsic `DBCPhaseSpace N s 0` lift)**: `kgTransformDBC` is a
global `ContDiff ℝ ∞` symplectomorphism of `DBCPhaseSpace N s 0` with inverse `kgTransformDBCInv`,
conjugating `dbcHamTotal` to `dbcHamH0 + (1/2) * (Z^{skew} + R^{skew}) ∘ toRescaledFourier` and
satisfying an `N`-independent `O(‖w‖²)` shift bound near `0`. -/
theorem theorem_3_1_dbc_intrinsic (N : ℕ) {s a : ℝ} (hs1 : 1 / 2 < s) (hs2 : s < 5 / 2)
    (ha0 : 0 ≤ a) (ha1 : a < 1 / 3) (α β : ℝ) :
    0 < kgRadiusDBCIntrinsic s a α β ∧
      ContDiff ℝ ∞ (kgTransformDBC (N := N) (s := s) ha0 ha1 α β) ∧
      ContDiff ℝ ∞ (kgTransformDBCInv (N := N) (s := s) ha0 ha1 α β) ∧
      (∀ w : DBCPhaseSpace N s 0,
        kgTransformDBCInv ha0 ha1 α β (kgTransformDBC ha0 ha1 α β w) = w ∧
        kgTransformDBC ha0 ha1 α β (kgTransformDBCInv ha0 ha1 α β w) = w ∧
        (∀ u v : DBCPhaseSpace N s 0,
          dbcSymplecticForm N s 0
            (fderiv ℝ (kgTransformDBC ha0 ha1 α β) w u)
            (fderiv ℝ (kgTransformDBC ha0 ha1 α β) w v) =
          dbcSymplecticForm N s 0 u v) ∧
        dbcHamTotal a α β (kgTransformDBC ha0 ha1 α β w) =
          dbcHamH0 a w + (1 / 2 : ℝ) *
            ((hamZ0 α β (toRescaledFourier N s 0 a ha0 (dbcExtend N s 0 w)) +
              hamZrSkew ha0 ha1 α β (toRescaledFourier N s 0 a ha0 (dbcExtend N s 0 w))) +
              kgRemainderSkew ha0 ha1 α β
                (toRescaledFourier N s 0 a ha0 (dbcExtend N s 0 w)))) ∧
      (∀ w ∈ Metric.ball (0 : DBCPhaseSpace N s 0)
          (kgRadiusDBCIntrinsic s a α β / Real.sqrt (Real.sqrt (1 + 4 * a))),
        ‖w - kgTransformDBC ha0 ha1 α β w‖ ≤
          Real.sqrt 2 * (1 + 4 * a) * kgShiftConstDBC s a α β * ‖w‖ ^ 2) := by
  obtain ⟨hRad, -, -, hT_cd, hTi_cd, hGlobal, hBall⟩ :=
    theorem_3_1_dbc N hs1 hs2 ha0 ha1 le_rfl (by linarith : 1 / 2 < s - 0) α β
  let extCLM : DBCPhaseSpace N s 0 →L[ℝ] PhaseSpace N s 0 :=
    (dbcExtend N s 0).toContinuousLinearMap
  have hCD : ContDiff ℝ ∞ (kgTransformDBC (N := N) (s := s) ha0 ha1 α β) :=
    (dbcProject N s 0).contDiff.comp ((fromRescaledCLM N s 0 a ha0).contDiff.comp
      (hT_cd.comp ((toRescaledCLM N s 0 a ha0).contDiff.comp extCLM.contDiff)))
  have hCDi : ContDiff ℝ ∞ (kgTransformDBCInv (N := N) (s := s) ha0 ha1 α β) :=
    (dbcProject N s 0).contDiff.comp ((fromRescaledCLM N s 0 a ha0).contDiff.comp
      (hTi_cd.comp ((toRescaledCLM N s 0 a ha0).contDiff.comp extCLM.contDiff)))
  refine ⟨kgRadiusDBCIntrinsic_pos s a α β, hCD, hCDi, fun w ↦ ?_, fun w hw ↦ ?_⟩
  · have hL : kgTransformDBCInv ha0 ha1 α β (kgTransformDBC ha0 ha1 α β w) = w := by
      rw [kgTransformDBCInv_def, dbcExtend_kgTransformDBC hs1 hs2 ha0 ha1 α β w,
        ← fromRescaledFourier_symm, LinearEquiv.symm_apply_apply, (hGlobal _).1,
        (fromRescaledFourier N s 0 a ha0).apply_symm_apply, dbcProject_dbcExtend]
    have hR : kgTransformDBC ha0 ha1 α β (kgTransformDBCInv ha0 ha1 α β w) = w := by
      rw [kgTransformDBC_def, dbcExtend_kgTransformDBCInv hs1 hs2 ha0 ha1 α β w,
        ← fromRescaledFourier_symm, LinearEquiv.symm_apply_apply, (hGlobal _).2.1,
        (fromRescaledFourier N s 0 a ha0).apply_symm_apply, dbcProject_dbcExtend]
    have hSym : ∀ u v : DBCPhaseSpace N s 0,
        dbcSymplecticForm N s 0
          (fderiv ℝ (kgTransformDBC ha0 ha1 α β) w u)
          (fderiv ℝ (kgTransformDBC ha0 ha1 α β) w v) =
        dbcSymplecticForm N s 0 u v := fun u v ↦ by
      have hext_fun : (fun x ↦ extCLM (kgTransformDBC ha0 ha1 α β x)) =
          fun x ↦ fromRescaledCLM N s 0 a ha0
            (kgTransformSkew ha0 ha1 α β (toRescaledCLM N s 0 a ha0 (extCLM x))) :=
        funext fun x ↦ dbcExtend_kgTransformDBC hs1 hs2 ha0 ha1 α β x
      have hfd1 : HasFDerivAt (fun x ↦ extCLM (kgTransformDBC ha0 ha1 α β x))
          (extCLM.comp (fderiv ℝ (kgTransformDBC ha0 ha1 α β) w)) w :=
        extCLM.hasFDerivAt.comp w (hCD.differentiable (by simp) w).hasFDerivAt
      have hfd2 : HasFDerivAt (fun x ↦ fromRescaledCLM N s 0 a ha0
            (kgTransformSkew ha0 ha1 α β (toRescaledCLM N s 0 a ha0 (extCLM x))))
          ((fromRescaledCLM N s 0 a ha0).comp ((fderiv ℝ (kgTransformSkew ha0 ha1 α β)
            (toRescaledFourier N s 0 a ha0 (dbcExtend N s 0 w))).comp
              ((toRescaledCLM N s 0 a ha0).comp extCLM))) w :=
        (fromRescaledCLM N s 0 a ha0).hasFDerivAt.comp _
          ((hT_cd.differentiable (by simp) _).hasFDerivAt.comp w
            ((toRescaledCLM N s 0 a ha0).hasFDerivAt.comp w extCLM.hasFDerivAt))
      rw [hext_fun] at hfd1
      have hfd_eq := hfd1.unique hfd2
      have hu := congrArg (fun L : DBCPhaseSpace N s 0 →L[ℝ] PhaseSpace N s 0 ↦ L u) hfd_eq
      have hv := congrArg (fun L : DBCPhaseSpace N s 0 →L[ℝ] PhaseSpace N s 0 ↦ L v) hfd_eq
      simp only [ContinuousLinearMap.comp_apply] at hu hv
      have hf_coe (x : PhaseSpace N s 0) :
          fromRescaledCLM N s 0 a ha0 x = fromRescaledFourier N s 0 a ha0 x := rfl
      have ht_coe (x : PhaseSpace N s 0) :
          toRescaledCLM N s 0 a ha0 x = toRescaledFourier N s 0 a ha0 x := rfl
      have h2 :
          2 * dbcSymplecticForm N s 0 (fderiv ℝ (kgTransformDBC ha0 ha1 α β) w u)
            (fderiv ℝ (kgTransformDBC ha0 ha1 α β) w v) =
          2 * dbcSymplecticForm N s 0 u v := by
        calc 2 * dbcSymplecticForm N s 0
              (fderiv ℝ (kgTransformDBC ha0 ha1 α β) w u)
              (fderiv ℝ (kgTransformDBC ha0 ha1 α β) w v)
            = phaseSymplecticForm N s 0
                (extCLM (fderiv ℝ (kgTransformDBC ha0 ha1 α β) w u))
                (extCLM (fderiv ℝ (kgTransformDBC ha0 ha1 α β) w v)) :=
              (phaseSymplecticForm_dbcExtend N s 0 _ _).symm
          _ = phaseSymplecticForm N s 0
                (fromRescaledCLM N s 0 a ha0
                  (fderiv ℝ (kgTransformSkew ha0 ha1 α β)
                    (toRescaledFourier N s 0 a ha0 (dbcExtend N s 0 w))
                    (toRescaledCLM N s 0 a ha0 (extCLM u))))
                (fromRescaledCLM N s 0 a ha0
                  (fderiv ℝ (kgTransformSkew ha0 ha1 α β)
                    (toRescaledFourier N s 0 a ha0 (dbcExtend N s 0 w))
                    (toRescaledCLM N s 0 a ha0 (extCLM v)))) := by
              rw [hu, hv]
          _ = phaseSymplecticForm N s 0 (extCLM u) (extCLM v) := by
              simp only [hf_coe, ht_coe,
                (isSymplectomorphism_fromRescaledFourier N s 0 a ha0).apply,
                (hGlobal _).2.2.2.2.1,
                (isSymplectomorphism_toRescaledFourier N s 0 a ha0).apply]
          _ = 2 * dbcSymplecticForm N s 0 u v := phaseSymplecticForm_dbcExtend N s 0 u v
      linarith
    have hHam : dbcHamTotal a α β (kgTransformDBC ha0 ha1 α β w) =
        dbcHamH0 a w + (1 / 2 : ℝ) *
          ((hamZ0 α β (toRescaledFourier N s 0 a ha0 (dbcExtend N s 0 w)) +
            hamZrSkew ha0 ha1 α β (toRescaledFourier N s 0 a ha0 (dbcExtend N s 0 w))) +
            kgRemainderSkew ha0 ha1 α β
              (toRescaledFourier N s 0 a ha0 (dbcExtend N s 0 w))) := by
      have hsk : IsSkewSymmetric (toRescaledFourier N s 0 a ha0 (dbcExtend N s 0 w)) :=
        (isSkewSymmetric_toRescaledFourier_iff ha0 _).2 (isSkewSymmetric_dbcExtend w)
      have htot := ((hGlobal _).2.2.2.2.2 hsk).1
      have hH0 : hamH0Rescaled N s 0 a ha0 (toRescaledFourier N s 0 a ha0 (dbcExtend N s 0 w)) =
          2 * dbcHamH0 a w := by
        rw [hamH0Rescaled_def, ← fromRescaledFourier_symm, LinearEquiv.apply_symm_apply,
          hamH0_dbcExtend]
      have h2 : 2 * dbcHamTotal a α β (kgTransformDBC ha0 ha1 α β w) =
          hamTotal a α β (dbcExtend N s 0 (kgTransformDBC ha0 ha1 α β w)) :=
        (hamTotal_dbcExtend a α β _).symm
      rw [dbcExtend_kgTransformDBC hs1 hs2 ha0 ha1 α β w] at h2
      rw [htot, hH0] at h2
      linarith
    exact ⟨hL, hR, hSym, hHam⟩
  · let z := toRescaledFourier N s 0 a ha0 (dbcExtend N s 0 w)
    have hw_norm : ‖w‖ < kgRadiusDBC s a α β / Real.sqrt 2 /
        Real.sqrt (Real.sqrt (1 + 4 * a)) := by
      simpa only [Metric.mem_ball, dist_zero_right, kgRadiusDBCIntrinsic_def] using hw
    have hz_norm : ‖z‖ ≤ Real.sqrt (Real.sqrt (1 + 4 * a)) * (Real.sqrt 2 * ‖w‖) :=
      (norm_toRescaledFourier_le N s 0 ha0 (dbcExtend N s 0 w)).trans_eq
        (by rw [norm_dbcExtend])
    have hz_lt : z ∈ Metric.ball (0 : PhaseSpace N s 0) (kgRadiusDBC s a α β) := by
      rw [Metric.mem_ball, dist_zero_right]
      have hmul :
          Real.sqrt (Real.sqrt (1 + 4 * a)) * (Real.sqrt 2 * ‖w‖) < kgRadiusDBC s a α β := by
        have hpos1 : 0 < Real.sqrt (Real.sqrt (1 + 4 * a)) := by positivity
        have hpos2 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 zero_lt_two
        have hlt1 :
            Real.sqrt (Real.sqrt (1 + 4 * a)) * ‖w‖ < kgRadiusDBC s a α β / Real.sqrt 2 := by
          rw [mul_comm, ← lt_div_iff₀ hpos1]; exact hw_norm
        calc Real.sqrt (Real.sqrt (1 + 4 * a)) * (Real.sqrt 2 * ‖w‖)
            = Real.sqrt 2 * (Real.sqrt (Real.sqrt (1 + 4 * a)) * ‖w‖) := by ring
          _ < Real.sqrt 2 * (kgRadiusDBC s a α β / Real.sqrt 2) :=
            mul_lt_mul_of_pos_left hlt1 hpos2
          _ = kgRadiusDBC s a α β := mul_div_cancel₀ _ hpos2.ne'
      exact hz_norm.trans_lt hmul
    have hshift := (hBall z hz_lt).2.2.1
    have hext_diff : dbcExtend N s 0 (w - kgTransformDBC ha0 ha1 α β w) =
        fromRescaledFourier N s 0 a ha0 (z - kgTransformSkew ha0 ha1 α β z) := by
      rw [map_sub, dbcExtend_kgTransformDBC hs1 hs2 ha0 ha1 α β w, map_sub]
      congr 1
      dsimp only [z]
      rw [← fromRescaledFourier_symm]
      exact ((fromRescaledFourier N s 0 a ha0).apply_symm_apply _).symm
    have hrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.2 zero_lt_two
    have hrt_sq : Real.sqrt (Real.sqrt (1 + 4 * a)) *
        (Real.sqrt (Real.sqrt (1 + 4 * a)) * (Real.sqrt 2 * ‖w‖)) ^ 2 =
        2 * Real.sqrt (1 + 4 * a) * Real.sqrt (Real.sqrt (1 + 4 * a)) * ‖w‖ ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt zero_le_two]
      ring
    have hcube : Real.sqrt (1 + 4 * a) * Real.sqrt (Real.sqrt (1 + 4 * a)) ≤ 1 + 4 * a := by
      have h1_le : 1 ≤ Real.sqrt (1 + 4 * a) :=
        Real.sqrt_one.symm.trans_le (Real.sqrt_le_sqrt (by linarith))
      have hrt4 : Real.sqrt (Real.sqrt (1 + 4 * a)) ≤ Real.sqrt (1 + 4 * a) :=
        (Real.sqrt_le_sqrt (by nlinarith)).trans_eq (Real.sqrt_sq (Real.sqrt_nonneg _))
      calc Real.sqrt (1 + 4 * a) * Real.sqrt (Real.sqrt (1 + 4 * a))
          ≤ Real.sqrt (1 + 4 * a) * Real.sqrt (1 + 4 * a) :=
            mul_le_mul_of_nonneg_left hrt4 (Real.sqrt_nonneg _)
        _ = 1 + 4 * a := Real.mul_self_sqrt (by linarith)
    have hkc : 0 ≤ kgShiftConstDBC s a α β := by
      rw [kgShiftConstDBC_def]
      have hc := (homologicalConst_pos ha0 ha1).le
      have hc2 := (cubicDBCHamConst_pos hs1).le
      positivity
    have hmul_bound : Real.sqrt 2 * ‖w - kgTransformDBC ha0 ha1 α β w‖ ≤
        Real.sqrt 2 * (Real.sqrt 2 * (1 + 4 * a) * kgShiftConstDBC s a α β * ‖w‖ ^ 2) := by
      calc Real.sqrt 2 * ‖w - kgTransformDBC ha0 ha1 α β w‖
          = ‖dbcExtend N s 0 (w - kgTransformDBC ha0 ha1 α β w)‖ :=
            (norm_dbcExtend N s 0 _).symm
        _ = ‖fromRescaledFourier N s 0 a ha0 (z - kgTransformSkew ha0 ha1 α β z)‖ := by
            rw [hext_diff]
        _ ≤ Real.sqrt (Real.sqrt (1 + 4 * a)) * ‖z - kgTransformSkew ha0 ha1 α β z‖ :=
            norm_fromRescaledFourier_le N s 0 ha0 _
        _ ≤ Real.sqrt (Real.sqrt (1 + 4 * a)) * (kgShiftConstDBC s a α β * ‖z‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hshift (Real.sqrt_nonneg _)
        _ ≤ Real.sqrt (Real.sqrt (1 + 4 * a)) * (kgShiftConstDBC s a α β *
              (Real.sqrt (Real.sqrt (1 + 4 * a)) * (Real.sqrt 2 * ‖w‖)) ^ 2) := by
            gcongr
        _ = 2 * (Real.sqrt (1 + 4 * a) * Real.sqrt (Real.sqrt (1 + 4 * a))) *
              kgShiftConstDBC s a α β * ‖w‖ ^ 2 := by
            linear_combination kgShiftConstDBC s a α β * hrt_sq
        _ ≤ 2 * (1 + 4 * a) * kgShiftConstDBC s a α β * ‖w‖ ^ 2 := by
            gcongr
        _ = Real.sqrt 2 * (Real.sqrt 2 * (1 + 4 * a) * kgShiftConstDBC s a α β * ‖w‖ ^ 2) := by
            have h2s : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
            linear_combination -((1 + 4 * a) * kgShiftConstDBC s a α β * ‖w‖ ^ 2) * h2s
    exact (mul_le_mul_iff_right₀ hrt2_pos).mp hmul_bound

end IntrinsicDBC

end Papers.arxiv_0802_2211
