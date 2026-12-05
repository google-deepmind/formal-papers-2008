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

public import Papers.arxiv_0802_2211.MixedHomologicalBounds

import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Explicit Leading Cubic Normal-Form Generator `χ₁₀` (`Section 3.4` / `Theorem 3.1`)

This module formalizes the explicit leading cubic generator `χ₁₀` solving `{H₀₀, χ₁₀} = -H₁`,
its complex `(ξ, η)` and `(ψ, ψ̄)` expressions, the sharp `2/3` lower bound refuting the printed
`1/2` bounds `(3.32)`/`(3.67)`, `N`-independent upper bounds on `hamVecNorm χ₁₀`, and constant-`1`
Hilbert polarization for symmetric bilinear maps, under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-0802.2211».chi10PBC`, `chi10`, `chi10Skew`: explicit unperturbed degree-`3`
  normal-form generators solving `{H₀₀, χ₁₀} = -H₁`.
* `Papers.«arxiv-0802.2211».chi10_eq_sum_xi_eta`, `chi10_eq_sum_psi`,
  `toPsiSite_hamiltonianVectorField_chi10`: complex `(ξ, η)` and `(ψ, ψ̄)` formulas.
* `Papers.«arxiv-0802.2211».two_thirds_hamVecNorm_hamH1PBC_le_chi10PBC`,
  `two_thirds_hamVecNorm_hamH1_le_chi10`, `two_thirds_hamVecNorm_hamH1Skew_le_chi10Skew`,
  `hamVecNorm_chi10PBC_le`, `hamVecNorm_chi10Skew_le`: sharp `2/3` lower bounds and uniform upper
  bounds for `χ₁₀`.
* `Papers.«arxiv-0802.2211».opNorm_symmBilinear_le_of_diag`: constant-`1` Hilbert polarization
  for symmetric bilinear maps between normed spaces.
-/

public section

namespace Papers.arxiv_0802_2211

open scoped RealInnerProductSpace

section ExplicitChi10

private noncomputable def siteFstCLM' (N : ℕ) (s σ : ℝ) (j : LatticeIdx N) :
    PhaseSpace N s σ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap ⟨⟨fun z ↦ toSiteSeq z.1 j, fun _ _ ↦ by simp⟩, fun _ _ ↦ by simp⟩

private noncomputable def siteSndCLM' (N : ℕ) (s σ : ℝ) (j : LatticeIdx N) :
    PhaseSpace N s σ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap ⟨⟨fun z ↦ toSiteSeq z.2 j, fun _ _ ↦ by simp⟩, fun _ _ ↦ by simp⟩

@[simp] private lemma siteFstCLM'_apply (N : ℕ) (s σ : ℝ) (j : LatticeIdx N)
    (z : PhaseSpace N s σ) : siteFstCLM' N s σ j z = toSiteSeq z.1 j := rfl

@[simp] private lemma siteSndCLM'_apply (N : ℕ) (s σ : ℝ) (j : LatticeIdx N)
    (z : PhaseSpace N s σ) : siteSndCLM' N s σ j z = toSiteSeq z.2 j := rfl

private lemma isHomogHamClass_siteTriple (N : ℕ) (s σ : ℝ) (w : LatticeIdx N → ℝ)
    (L₀ L₁ L₂ : LatticeIdx N → PhaseSpace N s σ →L[ℝ] ℝ) :
    IsHomogHamClass N s σ 1 (fun z ↦ ∑ j : LatticeIdx N, w j * (L₀ j z * L₁ j z * L₂ j z)) := by
  let mul3 : ContinuousMultilinearMap ℝ (fun _ : Fin 3 ↦ ℝ) ℝ :=
    ContinuousMultilinearMap.mkPiRing ℝ (Fin 3) (1 : ℝ)
  let M : ContinuousMultilinearMap ℝ (fun _ : Fin 3 ↦ PhaseSpace N s σ) ℝ :=
    ∑ j : LatticeIdx N, w j • mul3.compContinuousLinearMap ![L₀ j, L₁ j, L₂ j]
  refine IsHomogHamClass.of_continuousMultilinear M fun z ↦ ?_
  simp only [M, mul3, sum_apply, smul_apply, ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.mkPiRing_apply, Fin.prod_univ_three, smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h0 : (![L₀ j, L₁ j, L₂ j] : Fin 3 → _) 0 = L₀ j := rfl
  have h1 : (![L₀ j, L₁ j, L₂ j] : Fin 3 → _) 1 = L₁ j := rfl
  have h2 : (![L₀ j, L₁ j, L₂ j] : Fin 3 → _) 2 = L₂ j := rfl
  rw [h0, h1, h2]; ring

private lemma isHomogHamClass_siteQuad (N : ℕ) (s σ : ℝ) (w : LatticeIdx N → ℝ)
    (L₀ L₁ L₂ L₃ : LatticeIdx N → PhaseSpace N s σ →L[ℝ] ℝ) :
    IsHomogHamClass N s σ 2
      (fun z ↦ ∑ j : LatticeIdx N, w j * (L₀ j z * L₁ j z * L₂ j z * L₃ j z)) := by
  let mul4 : ContinuousMultilinearMap ℝ (fun _ : Fin 4 ↦ ℝ) ℝ :=
    ContinuousMultilinearMap.mkPiRing ℝ (Fin 4) (1 : ℝ)
  let M : ContinuousMultilinearMap ℝ (fun _ : Fin 4 ↦ PhaseSpace N s σ) ℝ :=
    ∑ j : LatticeIdx N, w j • mul4.compContinuousLinearMap ![L₀ j, L₁ j, L₂ j, L₃ j]
  refine IsHomogHamClass.of_continuousMultilinear M fun z ↦ ?_
  simp only [M, mul4, sum_apply, smul_apply, ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.mkPiRing_apply, Fin.prod_univ_four, smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h0 : (![L₀ j, L₁ j, L₂ j, L₃ j] : Fin 4 → _) 0 = L₀ j := rfl
  have h1 : (![L₀ j, L₁ j, L₂ j, L₃ j] : Fin 4 → _) 1 = L₁ j := rfl
  have h2 : (![L₀ j, L₁ j, L₂ j, L₃ j] : Fin 4 → _) 2 = L₂ j := rfl
  have h3 : (![L₀ j, L₁ j, L₂ j, L₃ j] : Fin 4 → _) 3 = L₃ j := rfl
  rw [h0, h1, h2, h3]; ring

theorem isHomogHamClass_hamH1PBC (N : ℕ) (s σ α : ℝ) :
    IsHomogHamClass N s σ 1 (hamH1PBC (N := N) (s := s) (σ := σ) α) := by
  have h := isHomogHamClass_siteTriple N s σ (fun _ ↦ α / 3)
    (siteSndCLM' N s σ) (siteSndCLM' N s σ) (siteSndCLM' N s σ)
  convert h using 1; ext z; rw [hamH1PBC_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by simp only [siteSndCLM'_apply]; ring

theorem isHomogHamClass_hamH1 (N : ℕ) (s σ α : ℝ) :
    IsHomogHamClass N s σ 1 (hamH1 (N := N) (s := s) (σ := σ) α) := by
  have h := isHomogHamClass_siteTriple N s σ (fun j ↦ (α / 3) * stepSeq j.1)
    (siteSndCLM' N s σ) (siteSndCLM' N s σ) (siteSndCLM' N s σ)
  convert h using 1; ext z; rw [hamH1_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by simp only [siteSndCLM'_apply]; ring

theorem isHomogHamClass_hamH1Skew (N : ℕ) (s σ α : ℝ) :
    IsHomogHamClass N s σ 1 (hamH1Skew (N := N) (s := s) (σ := σ) α) := by
  rw [show (hamH1Skew (N := N) (s := s) (σ := σ) α) =
      fun z ↦ hamH1 α (skewProj N s σ z) from funext (hamH1Skew_def α)]
  exact (isHomogHamClass_hamH1 N s σ α).comp_clm (skewProj N s σ)

theorem isHomogHamClass_hamH2 (N : ℕ) (s σ β : ℝ) :
    IsHomogHamClass N s σ 2 (hamH2 (N := N) (s := s) (σ := σ) β) := by
  have h := isHomogHamClass_siteQuad N s σ (fun _ ↦ β / 4)
    (siteSndCLM' N s σ) (siteSndCLM' N s σ) (siteSndCLM' N s σ) (siteSndCLM' N s σ)
  convert h using 1; ext z; rw [hamH2_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by simp only [siteSndCLM'_apply]; ring

/-- Explicit leading cubic normal-form generator for PBC (`Lemma 3.7` / Theorem `3.1`):
`χ₁₀^{PBC}(p, q) = -(α / 9) ∑_j (2 p_j³ + 3 p_j q_j²)`. -/
noncomputable def chi10PBC {N : ℕ} {s σ : ℝ} (α : ℝ) (z : PhaseSpace N s σ) : ℝ :=
  -(α / 9) * ∑ j : LatticeIdx N,
    (2 * toSiteSeq z.1 j ^ 3 + 3 * toSiteSeq z.1 j * toSiteSeq z.2 j ^ 2)

lemma chi10PBC_def {N : ℕ} {s σ : ℝ} (α : ℝ) (z : PhaseSpace N s σ) :
    chi10PBC α z = -(α / 9) * ∑ j : LatticeIdx N,
      (2 * toSiteSeq z.1 j ^ 3 + 3 * toSiteSeq z.1 j * toSiteSeq z.2 j ^ 2) := by rfl

@[simp] lemma chi10PBC_zero_left {N : ℕ} {s σ : ℝ} (z : PhaseSpace N s σ) :
    chi10PBC 0 z = 0 := by simp [chi10PBC_def]

@[simp] lemma chi10PBC_zero_right {N : ℕ} {s σ : ℝ} (α : ℝ) :
    chi10PBC α (0 : PhaseSpace N s σ) = 0 := by simp [chi10PBC_def]

/-- Explicit leading cubic normal-form generator for extended DBC (`Lemma 3.7` / Theorem `3.1`):
`χ₁₀(p, q) = -(α / 9) ∑_j s_j (2 p_j³ + 3 p_j q_j²)`. -/
noncomputable def chi10 {N : ℕ} {s σ : ℝ} (α : ℝ) (z : PhaseSpace N s σ) : ℝ :=
  -(α / 9) * ∑ j : LatticeIdx N,
    stepSeq j.1 * (2 * toSiteSeq z.1 j ^ 3 + 3 * toSiteSeq z.1 j * toSiteSeq z.2 j ^ 2)

lemma chi10_def {N : ℕ} {s σ : ℝ} (α : ℝ) (z : PhaseSpace N s σ) :
    chi10 α z = -(α / 9) * ∑ j : LatticeIdx N,
      stepSeq j.1 * (2 * toSiteSeq z.1 j ^ 3 + 3 * toSiteSeq z.1 j * toSiteSeq z.2 j ^ 2) := by rfl

@[simp] lemma chi10_zero_left {N : ℕ} {s σ : ℝ} (z : PhaseSpace N s σ) :
    chi10 0 z = 0 := by simp [chi10_def]

@[simp] lemma chi10_zero_right {N : ℕ} {s σ : ℝ} (α : ℝ) :
    chi10 α (0 : PhaseSpace N s σ) = 0 := by simp [chi10_def]

/-- Skew-symmetrized `χ₁₀` agreeing with `chi10` on `IsSkewSymmetric` and globally invariant under
`reflectPhase`. -/
noncomputable def chi10Skew {N : ℕ} {s σ : ℝ} (α : ℝ) (z : PhaseSpace N s σ) : ℝ :=
  chi10 α (skewProj N s σ z)

lemma chi10Skew_def {N : ℕ} {s σ : ℝ} (α : ℝ) (z : PhaseSpace N s σ) :
    chi10Skew α z = chi10 α (skewProj N s σ z) := by rfl

@[simp] lemma chi10Skew_zero_left {N : ℕ} {s σ : ℝ} (z : PhaseSpace N s σ) :
    chi10Skew 0 z = 0 := by simp [chi10Skew_def]

@[simp] lemma chi10Skew_zero_right {N : ℕ} {s σ : ℝ} (α : ℝ) :
    chi10Skew α (0 : PhaseSpace N s σ) = 0 := by simp [chi10Skew_def]

theorem chi10Skew_eq_chi10_of_isSkewSymmetric {N : ℕ} {s σ : ℝ} (α : ℝ)
    {z : PhaseSpace N s σ} (hz : IsSkewSymmetric z) :
    chi10Skew α z = chi10 α z := by
  rw [chi10Skew_def, (skewProj_eq_self_iff z).2 hz]

@[simp] theorem chi10Skew_reflectPhase {N : ℕ} {s σ : ℝ} (α : ℝ) (z : PhaseSpace N s σ) :
    chi10Skew α (reflectPhase N s σ z) = chi10Skew α z := by
  rw [chi10Skew_def, chi10Skew_def, skewProj_reflectPhase]

@[simp] theorem chi10PBC_reflectPhase {N : ℕ} {s σ : ℝ} (α : ℝ) (z : PhaseSpace N s σ) :
    chi10PBC α (reflectPhase N s σ z) = -chi10PBC α z := by
  let e : LatticeIdx N ≃ LatticeIdx N :=
    ⟨reflectIdx N, reflectIdx N, reflectIdx_reflectIdx N, reflectIdx_reflectIdx N⟩
  simp only [chi10PBC_def, toSiteSeq_reflectPhase_fst, toSiteSeq_reflectPhase_snd]
  have hsum : (∑ j : LatticeIdx N, (2 * (-toSiteSeq z.1 (reflectIdx N j)) ^ 3 +
      3 * -toSiteSeq z.1 (reflectIdx N j) * (-toSiteSeq z.2 (reflectIdx N j)) ^ 2)) =
      -(∑ j : LatticeIdx N, (2 * toSiteSeq z.1 j ^ 3 +
        3 * toSiteSeq z.1 j * toSiteSeq z.2 j ^ 2)) := by
    rw [← Finset.sum_neg_distrib, ← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change 2 * (-toSiteSeq z.1 (reflectIdx N (reflectIdx N j))) ^ 3 +
        3 * -toSiteSeq z.1 (reflectIdx N (reflectIdx N j)) *
          (-toSiteSeq z.2 (reflectIdx N (reflectIdx N j))) ^ 2 = _
    simp only [reflectIdx_reflectIdx]; ring
  rw [hsum]; ring

theorem isHomogHamClass_chi10PBC (N : ℕ) (s σ α : ℝ) :
    IsHomogHamClass N s σ 1 (chi10PBC (N := N) (s := s) (σ := σ) α) := by
  have h1 := isHomogHamClass_siteTriple N s σ (fun _ ↦ -(2 * α / 9))
    (siteFstCLM' N s σ) (siteFstCLM' N s σ) (siteFstCLM' N s σ)
  have h2 := isHomogHamClass_siteTriple N s σ (fun _ ↦ -(α / 3))
    (siteFstCLM' N s σ) (siteSndCLM' N s σ) (siteSndCLM' N s σ)
  convert h1.add h2 using 1; ext z
  simp only [chi10PBC_def, Pi.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by
    simp only [siteFstCLM'_apply, siteSndCLM'_apply]; ring

theorem isHomogHamClass_chi10 (N : ℕ) (s σ α : ℝ) :
    IsHomogHamClass N s σ 1 (chi10 (N := N) (s := s) (σ := σ) α) := by
  have h1 := isHomogHamClass_siteTriple N s σ (fun j ↦ -(2 * α / 9) * stepSeq j.1)
    (siteFstCLM' N s σ) (siteFstCLM' N s σ) (siteFstCLM' N s σ)
  have h2 := isHomogHamClass_siteTriple N s σ (fun j ↦ -(α / 3) * stepSeq j.1)
    (siteFstCLM' N s σ) (siteSndCLM' N s σ) (siteSndCLM' N s σ)
  convert h1.add h2 using 1; ext z
  simp only [chi10_def, Pi.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by
    simp only [siteFstCLM'_apply, siteSndCLM'_apply]; ring

theorem isHomogHamClass_chi10Skew (N : ℕ) (s σ α : ℝ) :
    IsHomogHamClass N s σ 1 (chi10Skew (N := N) (s := s) (σ := σ) α) := by
  rw [show (chi10Skew (N := N) (s := s) (σ := σ) α) =
      fun z ↦ chi10 α (skewProj N s σ z) from funext (chi10Skew_def α)]
  exact (isHomogHamClass_chi10 N s σ α).comp_clm (skewProj N s σ)

theorem contDiff_chi10PBC {N : ℕ} {s σ : ℝ} (α : ℝ) :
    ContDiff ℝ ⊤ (chi10PBC (N := N) (s := s) (σ := σ) α) :=
  (isHomogHamClass_chi10PBC N s σ α).contDiff

theorem contDiff_chi10 {N : ℕ} {s σ : ℝ} (α : ℝ) :
    ContDiff ℝ ⊤ (chi10 (N := N) (s := s) (σ := σ) α) :=
  (isHomogHamClass_chi10 N s σ α).contDiff

theorem contDiff_chi10Skew {N : ℕ} {s σ : ℝ} (α : ℝ) :
    ContDiff ℝ ⊤ (chi10Skew (N := N) (s := s) (σ := σ) α) :=
  (isHomogHamClass_chi10Skew N s σ α).contDiff

private lemma hamiltonianVectorField_chi10_weighted {N : ℕ} {s σ : ℝ} (α : ℝ)
    (w : LatticeIdx N → ℝ) (z : PhaseSpace N s σ) :
    (phaseSymplecticForm N s σ).hamiltonianVectorField
        (fun y : PhaseSpace N s σ ↦ -(α / 9) * ∑ j : LatticeIdx N,
          w j * (2 * toSiteSeq y.1 j ^ 3 + 3 * toSiteSeq y.1 j * toSiteSeq y.2 j ^ 2)) z =
      ⟨ofSiteSeq N s σ (fun j ↦ (2 * α / 3) * w j * toSiteSeq z.1 j * toSiteSeq z.2 j),
       ofSiteSeq N s σ (fun j ↦
         -(α / 3) * w j * (2 * toSiteSeq z.1 j ^ 2 + toSiteSeq z.2 j ^ 2))⟩ := by
  have hterm (j : LatticeIdx N) :=
    ((((siteFstCLM' N s σ j).hasFDerivAt (x := z)).pow 3 |>.const_mul (2 : ℝ)).fun_add
      ((((siteFstCLM' N s σ j).hasFDerivAt (x := z)).const_mul (3 : ℝ)).fun_mul
        (((siteSndCLM' N s σ j).hasFDerivAt (x := z)).pow 2))).const_mul (w j)
  have hsum := (HasFDerivAt.sum (u := Finset.univ) fun j _ ↦ hterm j).const_mul (-(α / 9))
  let g : PhaseSpace N s σ → ℝ := fun y ↦ -(α / 9) * ∑ j : LatticeIdx N,
    w j * (2 * toSiteSeq y.1 j ^ 3 + 3 * toSiteSeq y.1 j * toSiteSeq y.2 j ^ 2)
  have hg : g = fun y ↦ -(α / 9) * (∑ j : LatticeIdx N, fun y' : PhaseSpace N s σ ↦ w j *
      (2 * siteFstCLM' N s σ j y' ^ 3 +
        3 * siteFstCLM' N s σ j y' * siteSndCLM' N s σ j y' ^ 2)) y := by
    ext y; simp only [g, Finset.sum_apply, siteFstCLM'_apply, siteSndCLM'_apply]
  have hd := hg ▸ hsum
  symm; rw [(phaseSymplecticForm N s σ).eq_hamiltonianVectorField_iff, hd.fderiv]; intro v
  rw [phaseSymplecticForm_eq_sum_site]
  simp only [toSiteSeq_ofSiteSeq, smul_apply, FunLike.coe_sum,
    Finset.sum_apply, add_apply, smul_eq_mul, nsmul_eq_mul, siteFstCLM'_apply,
    siteSndCLM'_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; ring

/-- Explicit site-coordinate vector field of `chi10PBC`. -/
theorem hamiltonianVectorField_chi10PBC {N : ℕ} {s σ : ℝ} (α : ℝ) (z : PhaseSpace N s σ) :
    (phaseSymplecticForm N s σ).hamiltonianVectorField (chi10PBC α) z =
      ⟨ofSiteSeq N s σ (fun j ↦ (2 * α / 3) * toSiteSeq z.1 j * toSiteSeq z.2 j),
       ofSiteSeq N s σ (fun j ↦ -(α / 3) * (2 * toSiteSeq z.1 j ^ 2 + toSiteSeq z.2 j ^ 2))⟩ := by
  have hfn : chi10PBC (N := N) (s := s) (σ := σ) α = fun y ↦ -(α / 9) * ∑ j : LatticeIdx N,
      (1 : ℝ) * (2 * toSiteSeq y.1 j ^ 3 + 3 * toSiteSeq y.1 j * toSiteSeq y.2 j ^ 2) := by
    ext y; rw [chi10PBC_def]; simp only [one_mul]
  rw [hfn]
  simpa only [mul_one] using hamiltonianVectorField_chi10_weighted α (fun _ ↦ 1) z

/-- Explicit site-coordinate vector field of `chi10`. -/
theorem hamiltonianVectorField_chi10 {N : ℕ} {s σ : ℝ} (α : ℝ) (z : PhaseSpace N s σ) :
    (phaseSymplecticForm N s σ).hamiltonianVectorField (chi10 α) z =
      ⟨ofSiteSeq N s σ (fun j ↦ (2 * α / 3) * stepSeq j.1 * toSiteSeq z.1 j * toSiteSeq z.2 j),
       ofSiteSeq N s σ (fun j ↦ -(α / 3) * stepSeq j.1 *
         (2 * toSiteSeq z.1 j ^ 2 + toSiteSeq z.2 j ^ 2))⟩ := by
  rw [show chi10 (N := N) (s := s) (σ := σ) α = fun y ↦ -(α / 9) * ∑ j : LatticeIdx N,
      stepSeq j.1 * (2 * toSiteSeq y.1 j ^ 3 + 3 * toSiteSeq y.1 j * toSiteSeq y.2 j ^ 2) from
    funext (chi10_def α)]
  exact hamiltonianVectorField_chi10_weighted α (fun j ↦ stepSeq j.1) z

private lemma isSkewSymmetric_X_chi10 {N : ℕ} {s σ : ℝ} (α : ℝ) {w : PhaseSpace N s σ}
    (hw : IsSkewSymmetric w) :
    IsSkewSymmetric ((phaseSymplecticForm N s σ).hamiltonianVectorField (chi10 α) w) := by
  rw [hamiltonianVectorField_chi10, isSkewSymmetric_def]
  intro j; simp only [toSiteSeq_ofSiteSeq]
  by_cases hj : j.1 = -(N : ℤ) - 1
  · have hq0 : toSiteSeq w.2 ⟨-(N : ℤ) - 1, by omega⟩ = 0 := hw.nyquist_snd_eq_zero
    have hp0 : toSiteSeq w.1 ⟨-(N : ℤ) - 1, by omega⟩ = 0 := by
      have h := ((isSkewSymmetric_def w ▸ hw) ⟨-(N : ℤ) - 1, by omega⟩).1
      rw [reflectIdx_of_eq rfl] at h; linarith
    rw [show j = ⟨-(N : ℤ) - 1, by omega⟩ by ext; exact hj, reflectIdx_of_eq rfl, hp0, hq0]
    constructor <;> ring
  · have hwj := (isSkewSymmetric_def w ▸ hw) j
    rw [reflectIdx_of_ne hj, stepSeq_neg, ← reflectIdx_of_ne hj, hwj.1, hwj.2]
    constructor <;> ring

/-- Exact vector field of `chi10Skew`: `X_{chi10Skew α}(z) = X_{chi10 α}(skewProj z)`. -/
theorem hamiltonianVectorField_chi10Skew {N : ℕ} {s σ : ℝ} (α : ℝ) (z : PhaseSpace N s σ) :
    (phaseSymplecticForm N s σ).hamiltonianVectorField (chi10Skew α) z =
      (phaseSymplecticForm N s σ).hamiltonianVectorField (chi10 α) (skewProj N s σ z) := by
  symm; rw [(phaseSymplecticForm N s σ).eq_hamiltonianVectorField_iff]; intro v
  have hcomp : HasFDerivAt (chi10Skew α)
      ((fderiv ℝ (chi10 α) (skewProj N s σ z)).comp (skewProj N s σ)) z :=
    (((contDiff_chi10 α).differentiable (by simp) (skewProj N s σ z)).hasFDerivAt).comp z
      (skewProj N s σ).hasFDerivAt
  rw [hcomp.fderiv, ContinuousLinearMap.comp_apply,
    ← (phaseSymplecticForm N s σ).apply_hamiltonianVectorField (chi10 α) (skewProj N s σ z),
    ← phaseSymplecticForm_skewProj_left,
    (skewProj_eq_self_iff _).2 (isSkewSymmetric_X_chi10 α (isSkewSymmetric_skewProj N s σ z))]

theorem isSkewSymmetric_hamiltonianVectorField_chi10Skew {N : ℕ} {s σ : ℝ} (α : ℝ)
    (z : PhaseSpace N s σ) :
    IsSkewSymmetric ((phaseSymplecticForm N s σ).hamiltonianVectorField (chi10Skew α) z) := by
  rw [hamiltonianVectorField_chi10Skew]
  exact isSkewSymmetric_X_chi10 α (isSkewSymmetric_skewProj N s σ z)

/-- Exact homological equation `{H₀₀, chi10PBC α} = -hamH1PBC α`. -/
theorem poissonBracket_hamH00_chi10PBC {N : ℕ} {s σ : ℝ} (α : ℝ) (z : PhaseSpace N s σ) :
    (phaseSymplecticForm N s σ).poissonBracket hamH00 (chi10PBC α) z = -hamH1PBC α z := by
  rw [(phaseSymplecticForm N s σ).poissonBracket_def, hamiltonianVectorField_hamH00,
    hamiltonianVectorField_chi10PBC, phaseSymplecticForm_eq_sum_site, hamH1PBC_def]
  simp only [toSiteSeq_ofSiteSeq, toSiteSeq_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; ring

/-- Exact homological equation `{H₀₀, chi10 α} = -hamH1 α`. -/
theorem poissonBracket_hamH00_chi10 {N : ℕ} {s σ : ℝ} (α : ℝ) (z : PhaseSpace N s σ) :
    (phaseSymplecticForm N s σ).poissonBracket hamH00 (chi10 α) z = -hamH1 α z := by
  rw [(phaseSymplecticForm N s σ).poissonBracket_def, hamiltonianVectorField_hamH00,
    hamiltonianVectorField_chi10, phaseSymplecticForm_eq_sum_site, hamH1_def]
  simp only [toSiteSeq_ofSiteSeq, toSiteSeq_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; ring

/-- Exact homological equation `{H₀₀, chi10Skew α} = -hamH1Skew α`. -/
theorem poissonBracket_hamH00_chi10Skew {N : ℕ} {s σ : ℝ} (α : ℝ) (z : PhaseSpace N s σ) :
    (phaseSymplecticForm N s σ).poissonBracket hamH00 (chi10Skew α) z = -hamH1Skew α z := by
  rw [(phaseSymplecticForm N s σ).poissonBracket_def, hamiltonianVectorField_hamH00,
    hamiltonianVectorField_chi10Skew]
  conv_lhs =>
    rhs
    rw [← (skewProj_eq_self_iff _).2 (isSkewSymmetric_X_chi10 α (isSkewSymmetric_skewProj N s σ z))]
  rw [← phaseSymplecticForm_skewProj_left,
    show skewProj N s σ ⟨-z.2, z.1⟩ = ⟨-(skewProj N s σ z).2, (skewProj N s σ z).1⟩ by
      ext k <;> simp only [skewProj_fst_coeff, skewProj_snd_coeff, WeightedSeq.neg_coeff];
        split_ifs <;> ring,
    ← hamiltonianVectorField_hamH00 (skewProj N s σ z),
    ← (phaseSymplecticForm N s σ).poissonBracket_def, poissonBracket_hamH00_chi10, hamH1Skew_def]

private lemma homologL0Inv1_poissonBracket_hamH00_eq {N : ℕ} {s σ : ℝ}
    {f : PhaseSpace N s σ → ℝ} (hf : IsHomogHamClass N s σ 1 f) (z : PhaseSpace N s σ) :
    homologL0Inv1 ((phaseSymplecticForm N s σ).poissonBracket hamH00 f) z = f z := by
  rw [homologL0Inv1_def]
  have hcont : Continuous (fun τ ↦
      -(phaseSymplecticForm N s σ).poissonBracket hamH00 f (harmonicFlow N s σ τ z)) :=
    (((isHomogHamClass_hamH00 N s σ).poissonBracket hf).contDiff.continuous.neg).comp
      ((continuous_harmonicFlow_uncurry N s σ).comp (continuous_id.prodMk continuous_const))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := Real.pi)
    (fun τ _ ↦ hasDerivAt_comp_harmonicFlow hf.differentiable z τ)
    (hcont.intervalIntegrable 0 Real.pi)
  have hneg : ∫ τ in (0 : ℝ)..Real.pi,
      (phaseSymplecticForm N s σ).poissonBracket hamH00 f (harmonicFlow N s σ τ z) =
      -(f (harmonicFlow N s σ Real.pi z) - f (harmonicFlow N s σ 0 z)) := by
    rw [← hftc, ← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  rw [hneg, harmonicFlow_pi, harmonicFlow_zero, hf.map_neg]; norm_num; ring

theorem homologL0Inv1_neg_hamH1PBC {N : ℕ} {s σ : ℝ} (α : ℝ) (z : PhaseSpace N s σ) :
    homologL0Inv1 (-hamH1PBC α) z = chi10PBC α z := by
  rw [show (-hamH1PBC α : PhaseSpace N s σ → ℝ) =
      (phaseSymplecticForm N s σ).poissonBracket hamH00 (chi10PBC α) from
    funext fun y ↦ (poissonBracket_hamH00_chi10PBC α y).symm]
  exact homologL0Inv1_poissonBracket_hamH00_eq (isHomogHamClass_chi10PBC N s σ α) z

theorem homologL0Inv1_neg_hamH1 {N : ℕ} {s σ : ℝ} (α : ℝ) (z : PhaseSpace N s σ) :
    homologL0Inv1 (-hamH1 α) z = chi10 α z := by
  rw [show (-hamH1 α : PhaseSpace N s σ → ℝ) =
      (phaseSymplecticForm N s σ).poissonBracket hamH00 (chi10 α) from
    funext fun y ↦ (poissonBracket_hamH00_chi10 α y).symm]
  exact homologL0Inv1_poissonBracket_hamH00_eq (isHomogHamClass_chi10 N s σ α) z

theorem homologL0Inv1_neg_hamH1Skew {N : ℕ} {s σ : ℝ} (α : ℝ) (z : PhaseSpace N s σ) :
    homologL0Inv1 (-hamH1Skew α) z = chi10Skew α z := by
  rw [show (-hamH1Skew α : PhaseSpace N s σ → ℝ) =
      (phaseSymplecticForm N s σ).poissonBracket hamH00 (chi10Skew α) from
    funext fun y ↦ (poissonBracket_hamH00_chi10Skew α y).symm]
  exact homologL0Inv1_poissonBracket_hamH00_eq (isHomogHamClass_chi10Skew N s σ α) z

end ExplicitChi10

section ComplexChi10

private lemma csqrt2_sq' : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
  exact_mod_cast Real.sq_sqrt (by norm_num)

private lemma cI3' : Complex.I ^ 3 = -Complex.I := by
  calc Complex.I ^ 3 = Complex.I ^ 2 * Complex.I := by ring
    _ = -Complex.I := by rw [Complex.I_sq]; ring

private lemma cI4' : Complex.I ^ 4 = 1 := by
  calc Complex.I ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
    _ = 1 := by rw [Complex.I_sq]; ring

private lemma cI5' : Complex.I ^ 5 = Complex.I := by
  calc Complex.I ^ 5 = Complex.I ^ 4 * Complex.I := by ring
    _ = Complex.I := by rw [cI4']; ring

private lemma csqrt2_pow4' : (Real.sqrt 2 : ℂ) ^ 4 = 4 := by
  calc (Real.sqrt 2 : ℂ) ^ 4 = ((Real.sqrt 2 : ℂ) ^ 2) ^ 2 := by ring
    _ = 4 := by rw [csqrt2_sq']; ring

private lemma chi10_site_eq_xi_eta (p q : ℝ) :
    ((-(2 * p ^ 3 + 3 * p * q ^ 2) / 9 : ℝ) : ℂ) =
      ((1 : ℂ) / (6 * Real.sqrt 2)) *
        ((1 / 3 : ℂ) * (((p : ℂ) + Complex.I * (q : ℂ)) / Real.sqrt 2) ^ 3 -
          (Complex.I / 3 : ℂ) *
            (((p : ℂ) - Complex.I * (q : ℂ)) / (Complex.I * Real.sqrt 2)) ^ 3 +
          3 * (((p : ℂ) + Complex.I * (q : ℂ)) / Real.sqrt 2) *
            (((p : ℂ) - Complex.I * (q : ℂ)) / (Complex.I * Real.sqrt 2)) ^ 2 -
          3 * Complex.I * (((p : ℂ) + Complex.I * (q : ℂ)) / Real.sqrt 2) ^ 2 *
            (((p : ℂ) - Complex.I * (q : ℂ)) / (Complex.I * Real.sqrt 2))) := by
  have hsq : (Real.sqrt 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (by norm_num)).ne'
  field_simp [hsq, Complex.I_ne_zero]
  push_cast
  ring_nf
  simp only [csqrt2_pow4', Complex.I_sq, cI3', cI4', cI5']
  ring

/-- Complex `(ξ, η)` identity for `chi10` (`Lemma 3.7`):
`χ₁₀ = (α / (6 √2)) ∑_j s_j ((1/3) ξ_j³ - (i/3) η_j³ + 3 ξ_j η_j² - 3 i ξ_j² η_j)`. -/
theorem chi10_eq_sum_xi_eta {N : ℕ} {s σ : ℝ} (α : ℝ) (z : PhaseSpace N s σ) :
    (chi10 α z : ℂ) = ((α : ℂ) / (6 * Real.sqrt 2)) * ∑ j : LatticeIdx N,
      (stepSeq j.1 : ℂ) * ((1 / 3 : ℂ) * toXiSite z j ^ 3 -
        (Complex.I / 3 : ℂ) * toEtaSite z j ^ 3 +
        3 * toXiSite z j * toEtaSite z j ^ 2 -
        3 * Complex.I * toXiSite z j ^ 2 * toEtaSite z j) := by
  rw [chi10_def]
  simp only [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_div,
    Complex.ofReal_ofNat, Complex.ofReal_sum, Complex.ofReal_add, Complex.ofReal_pow,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hs := chi10_site_eq_xi_eta (toSiteSeq z.1 j) (toSiteSeq z.2 j)
  rw [← toXiSite_def, ← toEtaSite_def] at hs
  push_cast at hs
  linear_combination ((α : ℂ) * (stepSeq j.1 : ℂ)) * hs

/-- Complex `(ξ, η)` identity for `chi10PBC`. -/
theorem chi10PBC_eq_sum_xi_eta {N : ℕ} {s σ : ℝ} (α : ℝ) (z : PhaseSpace N s σ) :
    (chi10PBC α z : ℂ) = ((α : ℂ) / (6 * Real.sqrt 2)) * ∑ j : LatticeIdx N,
      ((1 / 3 : ℂ) * toXiSite z j ^ 3 - (Complex.I / 3 : ℂ) * toEtaSite z j ^ 3 +
        3 * toXiSite z j * toEtaSite z j ^ 2 -
        3 * Complex.I * toXiSite z j ^ 2 * toEtaSite z j) := by
  rw [chi10PBC_def]
  simp only [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_div,
    Complex.ofReal_ofNat, Complex.ofReal_sum, Complex.ofReal_add, Complex.ofReal_pow,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hs := chi10_site_eq_xi_eta (toSiteSeq z.1 j) (toSiteSeq z.2 j)
  rw [← toXiSite_def, ← toEtaSite_def] at hs
  push_cast at hs
  linear_combination (α : ℂ) * hs

/-- Complex `(ψ, ψ̄)` identity for `chi10` (`Theorem 3.1` item 2, repaired signs & no `i`):
`χ₁₀ = (α / (6 √2)) ∑_j s_j ((1/3) ψ_j³ - 3 ψ_j² ψ̄_j - 3 ψ_j ψ̄_j² + (1/3) ψ̄_j³)`. -/
theorem chi10_eq_sum_psi {N : ℕ} {s σ : ℝ} (α : ℝ) (z : PhaseSpace N s σ) :
    (chi10 α z : ℂ) = ((α : ℂ) / (6 * Real.sqrt 2)) * ∑ j : LatticeIdx N,
      (stepSeq j.1 : ℂ) * ((1 / 3 : ℂ) * toPsiSite z j ^ 3 -
        3 * toPsiSite z j ^ 2 * star (toPsiSite z j) -
        3 * toPsiSite z j * star (toPsiSite z j) ^ 2 +
        (1 / 3 : ℂ) * star (toPsiSite z j) ^ 3) := by
  rw [chi10_eq_sum_xi_eta]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [toPsiSite_eq_toXiSite, toEtaSite_eq_neg_I_mul_star_toXiSite, starRingEnd_apply]
  ring_nf; simp only [Complex.I_sq, cI4']; ring

/-- Complex `(ψ, ψ̄)` identity for `chi10PBC`. -/
theorem chi10PBC_eq_sum_psi {N : ℕ} {s σ : ℝ} (α : ℝ) (z : PhaseSpace N s σ) :
    (chi10PBC α z : ℂ) = ((α : ℂ) / (6 * Real.sqrt 2)) * ∑ j : LatticeIdx N,
      ((1 / 3 : ℂ) * toPsiSite z j ^ 3 - 3 * toPsiSite z j ^ 2 * star (toPsiSite z j) -
        3 * toPsiSite z j * star (toPsiSite z j) ^ 2 +
        (1 / 3 : ℂ) * star (toPsiSite z j) ^ 3) := by
  rw [chi10PBC_eq_sum_xi_eta]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [toPsiSite_eq_toXiSite, toEtaSite_eq_neg_I_mul_star_toXiSite, starRingEnd_apply]
  ring_nf; simp only [Complex.I_sq, cI4']; ring

private lemma toPsiSite_X_chi10_site (p q : ℝ) :
    (((2 / 3 : ℝ) * p * q : ℝ) : ℂ) / Real.sqrt 2 +
        Complex.I * (((-(1 / 3 : ℝ) * (2 * p ^ 2 + q ^ 2) : ℝ) : ℂ) / Real.sqrt 2) =
      ((1 : ℂ) / (6 * Real.sqrt 2)) *
        (-3 * Complex.I * (((p : ℂ) + Complex.I * (q : ℂ)) / Real.sqrt 2) ^ 2 -
          6 * Complex.I *
            ((‖((p : ℂ) + Complex.I * (q : ℂ)) / Real.sqrt 2‖ ^ 2 : ℝ) : ℂ) +
          Complex.I * (star (((p : ℂ) + Complex.I * (q : ℂ)) / Real.sqrt 2)) ^ 2) := by
  have hsq : (Real.sqrt 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (by norm_num)).ne'
  have hnorm : ((‖((p : ℂ) + Complex.I * (q : ℂ)) / Real.sqrt 2‖ ^ 2 : ℝ) : ℂ) =
      ((p : ℂ) ^ 2 + (q : ℂ) ^ 2) / 2 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), div_pow,
      Real.sq_sqrt (by norm_num), Complex.sq_norm]
    have hns : Complex.normSq ((p : ℂ) + Complex.I * (q : ℂ)) = p ^ 2 + q ^ 2 := by
      rw [Complex.normSq_apply]; simp; ring
    rw [hns]; push_cast; ring
  have hstar : star (((p : ℂ) + Complex.I * (q : ℂ)) / Real.sqrt 2) =
      ((p : ℂ) - Complex.I * (q : ℂ)) / Real.sqrt 2 := by
    simp only [star_div₀, Complex.star_def, map_add, map_mul, Complex.conj_I, Complex.conj_ofReal]
    ring
  rw [hnorm, hstar]
  field_simp [hsq]
  push_cast
  ring_nf
  simp only [csqrt2_sq', Complex.I_sq, cI3']
  ring

/-- Complex site formula for `X_{χ₁₀}` (Section `4` display at `BambusiCaratiPenati.tex:1869`):
`(X_{χ₁₀}(z))_j = (α s_j / (6 √2)) (-3 i ψ_j² - 6 i |ψ_j|² + i ψ̄_j²)`. -/
theorem toPsiSite_hamiltonianVectorField_chi10 {N : ℕ} {s σ : ℝ} (α : ℝ)
    (z : PhaseSpace N s σ) (j : LatticeIdx N) :
    toPsiSite ((phaseSymplecticForm N s σ).hamiltonianVectorField (chi10 α) z) j =
      ((α : ℂ) / (6 * Real.sqrt 2)) * (stepSeq j.1 : ℂ) *
        (-3 * Complex.I * toPsiSite z j ^ 2 -
          6 * Complex.I * ((‖toPsiSite z j‖ ^ 2 : ℝ) : ℂ) +
          Complex.I * star (toPsiSite z j) ^ 2) := by
  rw [toPsiSite_eq_toXiSite, toPsiSite_eq_toXiSite, toXiSite_def, toXiSite_def,
    hamiltonianVectorField_chi10, toSiteSeq_ofSiteSeq, toSiteSeq_ofSiteSeq]
  have hs := toPsiSite_X_chi10_site (toSiteSeq z.1 j) (toSiteSeq z.2 j)
  have hsplit : (((2 * α / 3 * stepSeq j.1 * toSiteSeq z.1 j * toSiteSeq z.2 j : ℝ) : ℂ) +
      Complex.I * ((-(α / 3) * stepSeq j.1 *
        (2 * toSiteSeq z.1 j ^ 2 + toSiteSeq z.2 j ^ 2) : ℝ) : ℂ)) / Real.sqrt 2 =
      (α : ℂ) * (stepSeq j.1 : ℂ) *
        ((((2 / 3 : ℝ) * toSiteSeq z.1 j * toSiteSeq z.2 j : ℝ) : ℂ) / Real.sqrt 2 +
          Complex.I * (((-(1 / 3 : ℝ) *
            (2 * toSiteSeq z.1 j ^ 2 + toSiteSeq z.2 j ^ 2) : ℝ) : ℂ) / Real.sqrt 2)) := by
    push_cast; ring
  rw [hsplit, hs]; ring

end ComplexChi10

section Chi10BoundsAndPolarization

private lemma two_thirds_hamVecNorm_of_witness {N : ℕ} {s σ : ℝ}
    {f₁ fχ : PhaseSpace N s σ → ℝ} (hf1 : IsHomogHamClass N s σ 1 f₁)
    (hfχ : IsHomogHamClass N s σ 1 fχ)
    (hWit : ∀ z : PhaseSpace N s σ, ∃ z' : PhaseSpace N s σ,
      ‖z'‖ ≤ ‖z‖ ∧
      ‖(phaseSymplecticForm N s σ).hamiltonianVectorField fχ z'‖ =
        (2 / 3 : ℝ) * ‖(phaseSymplecticForm N s σ).hamiltonianVectorField f₁ z‖) :
    (2 / 3 : ℝ) * hamVecNorm N s σ f₁ ≤ hamVecNorm N s σ fχ := by
  rw [mul_comm, ← le_div_iff₀ (by positivity : (0 : ℝ) < 2 / 3), hf1.hamVecNorm_le_iff]
  intro z
  obtain ⟨z', hz', hnorm_eq⟩ := hWit z
  have hbd : (2 / 3 : ℝ) * ‖(phaseSymplecticForm N s σ).hamiltonianVectorField f₁ z‖ ≤
      hamVecNorm N s σ fχ * ‖z'‖ ^ 2 := by
    simpa only [hnorm_eq, show (1 + 1 : ℕ) = 2 from rfl] using
      hfχ.norm_hamiltonianVectorField_le z'
  have hnn : 0 ≤ hamVecNorm N s σ fχ / (2 / 3) :=
    div_nonneg (hamVecNorm_nonneg N s σ fχ) (by norm_num)
  calc ‖(phaseSymplecticForm N s σ).hamiltonianVectorField f₁ z‖
      ≤ (hamVecNorm N s σ fχ * ‖z'‖ ^ 2) / (2 / 3) :=
        (le_div_iff₀ (by positivity)).2 (by linarith [hbd])
    _ = (hamVecNorm N s σ fχ / (2 / 3)) * ‖z'‖ ^ 2 := by ring
    _ ≤ (hamVecNorm N s σ fχ / (2 / 3)) * ‖z‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz' 2) hnn

private lemma norm_ofSiteSeq_two_thirds_eq {N : ℕ} {s σ : ℝ} (f g : LatticeIdx N → ℝ)
    (hfg : ∀ j, g j = (2 / 3 : ℝ) * f j) :
    ‖(⟨0, ofSiteSeq N s σ g⟩ : PhaseSpace N s σ)‖ =
      (2 / 3 : ℝ) * ‖(⟨ofSiteSeq N s σ f, 0⟩ : PhaseSpace N s σ)‖ := by
  have hsm : ofSiteSeq N s σ g = (2 / 3 : ℝ) • ofSiteSeq N s σ f := by
    rw [← ofSiteSeq_toSiteSeq ((2 / 3 : ℝ) • ofSiteSeq N s σ f)]; congr 1; ext j
    simp only [toSiteSeq_smul, toSiteSeq_ofSiteSeq, hfg]
  have h0 : ‖(⟨0, ofSiteSeq N s σ g⟩ : PhaseSpace N s σ)‖ = ‖ofSiteSeq N s σ g‖ :=
    (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1
      (by rw [PhaseSpace.norm_sq_eq, norm_zero]; ring)
  have h1 : ‖(⟨ofSiteSeq N s σ f, 0⟩ : PhaseSpace N s σ)‖ = ‖ofSiteSeq N s σ f‖ :=
    (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1
      (by rw [PhaseSpace.norm_sq_eq, norm_zero]; ring)
  rw [h0, h1, hsm, norm_smul, Real.norm_of_nonneg (by positivity)]

/-- Sharp `2/3` lower bound at `a = 0`: `(2/3) ‖X_{H₁^{PBC}}‖ ≤ ‖X_{χ₁₀^{PBC}}‖`, refuting the
printed `1/2` bound `(3.32)`/`(3.67)` whenever `α ≠ 0`. -/
theorem two_thirds_hamVecNorm_hamH1PBC_le_chi10PBC (N : ℕ) (s σ α : ℝ) :
    (2 / 3 : ℝ) * hamVecNorm N s σ (hamH1PBC α) ≤ hamVecNorm N s σ (chi10PBC α) := by
  refine two_thirds_hamVecNorm_of_witness (isHomogHamClass_hamH1PBC N s σ α)
    (isHomogHamClass_chi10PBC N s σ α) fun z ↦ ⟨⟨z.2, 0⟩, ?_, ?_⟩
  · exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1
      (by rw [PhaseSpace.norm_sq_eq, PhaseSpace.norm_sq_eq]; simp)
  · have hXχ : (phaseSymplecticForm N s σ).hamiltonianVectorField (chi10PBC α) ⟨z.2, 0⟩ =
        ⟨0, ofSiteSeq N s σ (fun j ↦ -(2 * α / 3) * toSiteSeq z.2 j ^ 2)⟩ := by
      rw [hamiltonianVectorField_chi10PBC]; congr 1
      · ext k; simp only [toSiteSeq_zero, mul_zero, WeightedSeq.zero_coeff,
          ofSiteSeq_coeff, zero_mul, Finset.sum_const_zero]
      · congr 1; ext j; simp only [toSiteSeq_zero]; ring
    rw [hamiltonianVectorField_hamH1PBC, hXχ]
    exact norm_ofSiteSeq_two_thirds_eq _ _ fun _ ↦ by ring

/-- Sharp `2/3` lower bound at `a = 0` for `chi10` vs `hamH1`. -/
theorem two_thirds_hamVecNorm_hamH1_le_chi10 (N : ℕ) (s σ α : ℝ) :
    (2 / 3 : ℝ) * hamVecNorm N s σ (hamH1 α) ≤ hamVecNorm N s σ (chi10 α) := by
  refine two_thirds_hamVecNorm_of_witness (isHomogHamClass_hamH1 N s σ α)
    (isHomogHamClass_chi10 N s σ α) fun z ↦ ⟨⟨z.2, 0⟩, ?_, ?_⟩
  · exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1
      (by rw [PhaseSpace.norm_sq_eq, PhaseSpace.norm_sq_eq]; simp)
  · have hXχ : (phaseSymplecticForm N s σ).hamiltonianVectorField (chi10 α) ⟨z.2, 0⟩ =
        ⟨0, ofSiteSeq N s σ (fun j ↦ -(2 * α / 3) * stepSeq j.1 * toSiteSeq z.2 j ^ 2)⟩ := by
      rw [hamiltonianVectorField_chi10]; congr 1
      · ext k; simp only [toSiteSeq_zero, mul_zero, WeightedSeq.zero_coeff,
          ofSiteSeq_coeff, zero_mul, Finset.sum_const_zero]
      · congr 1; ext j; simp only [toSiteSeq_zero]; ring
    rw [hamiltonianVectorField_hamH1, hXχ]
    exact norm_ofSiteSeq_two_thirds_eq _ _ fun _ ↦ by ring

/-- Sharp `2/3` lower bound at `a = 0` for `chi10Skew` vs `hamH1Skew`. -/
theorem two_thirds_hamVecNorm_hamH1Skew_le_chi10Skew (N : ℕ) (s σ α : ℝ) :
    (2 / 3 : ℝ) * hamVecNorm N s σ (hamH1Skew α) ≤ hamVecNorm N s σ (chi10Skew α) := by
  refine two_thirds_hamVecNorm_of_witness (isHomogHamClass_hamH1Skew N s σ α)
    (isHomogHamClass_chi10Skew N s σ α) fun z ↦ ?_
  let zs := skewProj N s σ z
  let z' : PhaseSpace N s σ := ⟨zs.2, 0⟩
  have hzs_sk : IsSkewSymmetric zs := isSkewSymmetric_skewProj N s σ z
  have hz'_sk : IsSkewSymmetric z' := by
    rw [isSkewSymmetric_def]; intro j
    exact ⟨((isSkewSymmetric_def zs ▸ hzs_sk) j).2, by simp only [z', toSiteSeq_zero, neg_zero]⟩
  refine ⟨z', ?_, ?_⟩
  · have h1 : ‖z'‖ ≤ ‖zs‖ :=
      (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1
        (by rw [PhaseSpace.norm_sq_eq, PhaseSpace.norm_sq_eq]; simp [z'])
    exact h1.trans (norm_skewProj_le N s σ z)
  · have hX1 : (phaseSymplecticForm N s σ).hamiltonianVectorField (hamH1Skew α) z =
        ⟨ofSiteSeq N s σ (fun j ↦ -α * stepSeq j.1 * toSiteSeq zs.2 j ^ 2), 0⟩ := by
      rw [hamiltonianVectorField_hamH1Skew, hamiltonianVectorField_hamH1]
    have hXχ : (phaseSymplecticForm N s σ).hamiltonianVectorField (chi10Skew α) z' =
        ⟨0, ofSiteSeq N s σ (fun j ↦ -(2 * α / 3) * stepSeq j.1 * toSiteSeq zs.2 j ^ 2)⟩ := by
      rw [hamiltonianVectorField_chi10Skew, (skewProj_eq_self_iff z').2 hz'_sk,
        hamiltonianVectorField_chi10]
      congr 1
      · ext k; simp only [z', toSiteSeq_zero, mul_zero, WeightedSeq.zero_coeff,
          ofSiteSeq_coeff, zero_mul, Finset.sum_const_zero]
      · congr 1; ext j; simp only [z', toSiteSeq_zero]; ring
    rw [hX1, hXχ]
    exact norm_ofSiteSeq_two_thirds_eq _ _ fun _ ↦ by ring

/-- `N`- and `σ`-independent upper bound `‖X_{χ₁₀^{PBC}}‖ ≤ (π / 2) G₁^{PBC}(s) |α|`. -/
theorem hamVecNorm_chi10PBC_le (N : ℕ) {s σ : ℝ} (hs : 1 / 2 < s) (hσ : 0 ≤ σ) (α : ℝ) :
    hamVecNorm N s σ (chi10PBC α) ≤ (Real.pi / 2) * (cubicPBCHamConst s * |α|) := by
  rw [show (chi10PBC α : PhaseSpace N s σ → ℝ) = homologL0Inv1 (-hamH1PBC α) from
    funext fun z ↦ (homologL0Inv1_neg_hamH1PBC α z).symm]
  have h1 := hamVecNorm_homologL0Inv1_le (isHomogHamClass_hamH1PBC N s σ α).neg
  rw [hamVecNorm_neg_eq] at h1
  have hH1 : hamVecNorm N s σ (hamH1PBC α) ≤ cubicPBCHamConst s * |α| :=
    ((isHomogHamClass_hamH1PBC N s σ α).hamVecNorm_le_iff _).2
      (norm_hamiltonianVectorField_hamH1PBC_le N hs hσ α)
  exact h1.trans (mul_le_mul_of_nonneg_left hH1 (by positivity))

/-- `N`-independent upper bound `‖X_{χ₁₀^{skew}}‖ ≤ (π / 2) G₁^{DBC}(s) |α|` for
`1 / 2 < s < 5 / 2`. -/
theorem hamVecNorm_chi10Skew_le (N : ℕ) {s : ℝ} (hs1 : 1 / 2 < s) (hs2 : s < 5 / 2) (α : ℝ) :
    hamVecNorm N s 0 (chi10Skew α) ≤ (Real.pi / 2) * (cubicDBCHamConst s * |α|) := by
  rw [show (chi10Skew α : PhaseSpace N s 0 → ℝ) = homologL0Inv1 (-hamH1Skew α) from
    funext fun z ↦ (homologL0Inv1_neg_hamH1Skew α z).symm]
  have h1 := hamVecNorm_homologL0Inv1_le (isHomogHamClass_hamH1Skew N s 0 α).neg
  rw [hamVecNorm_neg_eq] at h1
  have hH1 : hamVecNorm N s 0 (hamH1Skew α) ≤ cubicDBCHamConst s * |α| :=
    ((isHomogHamClass_hamH1Skew N s 0 α).hamVecNorm_le_iff _).2
      (norm_hamiltonianVectorField_hamH1Skew_le N hs1 hs2 α)
  exact h1.trans (mul_le_mul_of_nonneg_left hH1 (by positivity))

/-- Constant-`1` Hilbert polarization inequality for symmetric bilinear maps between normed spaces:
if `∀ w, ‖M (fun _ ↦ w)‖ ≤ K * ‖w‖ ^ 2`, then `‖M v‖ ≤ K * ‖v 0‖ * ‖v 1‖`. -/
theorem opNorm_symmBilinear_le_of_diag {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ E) F)
    (hM : M.toMultilinearMap.IsSymmetric) {K : ℝ}
    (hdiag : ∀ w : E, ‖M (fun _ ↦ w)‖ ≤ K * ‖w‖ ^ 2) (v : Fin 2 → E) :
    ‖M v‖ ≤ K * ‖v 0‖ * ‖v 1‖ := by
  by_cases h0 : v 0 = 0
  · have hMv : M v = 0 := M.map_coord_zero 0 h0
    simp [hMv, h0]
  by_cases h1 : v 1 = 0
  · have hMv : M v = 0 := M.map_coord_zero 1 h1
    simp [hMv, h1]
  let u₀ : E := ‖v 0‖⁻¹ • v 0
  let u₁ : E := ‖v 1‖⁻¹ • v 1
  have hu₀ : ‖u₀‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr h0)]
  have hu₁ : ‖u₁‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr h1)]
  have hM10 : M ![u₁, u₀] = M ![u₀, u₁] := by
    have hcomp : (![u₀, u₁] : Fin 2 → E) ∘ Equiv.swap 0 1 = ![u₁, u₀] := by
      ext i; fin_cases i <;> rfl
    rw [← hcomp]; exact hM.apply_comp (Equiv.swap 0 1) ![u₀, u₁]
  have hpol : (4 : ℝ) • M ![u₀, u₁] = M (fun _ ↦ u₀ + u₁) - M (fun _ ↦ u₀ - u₁) := by
    have ha : M (fun _ ↦ u₀ + u₁) = M ![u₀, u₀] + M ![u₀, u₁] + M ![u₁, u₀] + M ![u₁, u₁] := by
      have hp1 : (fun _ : Fin 2 ↦ u₀ + u₁) =
          Function.update (fun _ : Fin 2 ↦ u₀ + u₁) 0 (u₀ + u₁) := by ext i; fin_cases i <;> rfl
      rw [hp1, M.map_update_add]
      have hp2 : Function.update (fun _ : Fin 2 ↦ u₀ + u₁) 0 u₀ =
          Function.update ![u₀, u₀ + u₁] 1 (u₀ + u₁) := by ext i; fin_cases i <;> rfl
      have hp3 : Function.update (fun _ : Fin 2 ↦ u₀ + u₁) 0 u₁ =
          Function.update ![u₁, u₀ + u₁] 1 (u₀ + u₁) := by ext i; fin_cases i <;> rfl
      rw [hp2, hp3, M.map_update_add, M.map_update_add]
      have ha0 : Function.update ![u₀, u₀ + u₁] 1 u₀ = ![u₀, u₀] := by ext i; fin_cases i <;> rfl
      have ha1 : Function.update ![u₀, u₀ + u₁] 1 u₁ = ![u₀, u₁] := by ext i; fin_cases i <;> rfl
      have ha2 : Function.update ![u₁, u₀ + u₁] 1 u₀ = ![u₁, u₀] := by ext i; fin_cases i <;> rfl
      have ha3 : Function.update ![u₁, u₀ + u₁] 1 u₁ = ![u₁, u₁] := by ext i; fin_cases i <;> rfl
      rw [ha0, ha1, ha2, ha3]; abel
    have hs : M (fun _ ↦ u₀ - u₁) = M ![u₀, u₀] - M ![u₀, u₁] - M ![u₁, u₀] + M ![u₁, u₁] := by
      have hp1 : (fun _ : Fin 2 ↦ u₀ - u₁) =
          Function.update (fun _ : Fin 2 ↦ u₀ - u₁) 0 (u₀ - u₁) := by ext i; fin_cases i <;> rfl
      rw [hp1, M.map_update_sub]
      have hp2 : Function.update (fun _ : Fin 2 ↦ u₀ - u₁) 0 u₀ =
          Function.update ![u₀, u₀ - u₁] 1 (u₀ - u₁) := by ext i; fin_cases i <;> rfl
      have hp3 : Function.update (fun _ : Fin 2 ↦ u₀ - u₁) 0 u₁ =
          Function.update ![u₁, u₀ - u₁] 1 (u₀ - u₁) := by ext i; fin_cases i <;> rfl
      rw [hp2, hp3, M.map_update_sub, M.map_update_sub]
      have hs0 : Function.update ![u₀, u₀ - u₁] 1 u₀ = ![u₀, u₀] := by ext i; fin_cases i <;> rfl
      have hs1 : Function.update ![u₀, u₀ - u₁] 1 u₁ = ![u₀, u₁] := by ext i; fin_cases i <;> rfl
      have hs2 : Function.update ![u₁, u₀ - u₁] 1 u₀ = ![u₁, u₀] := by ext i; fin_cases i <;> rfl
      have hs3 : Function.update ![u₁, u₀ - u₁] 1 u₁ = ![u₁, u₁] := by ext i; fin_cases i <;> rfl
      rw [hs0, hs1, hs2, hs3]; abel
    rw [ha, hs, hM10]; module
  have hunit : ‖M ![u₀, u₁]‖ ≤ K := by
    have h4 : 4 * ‖M ![u₀, u₁]‖ ≤ 4 * K := by
      calc 4 * ‖M ![u₀, u₁]‖ = ‖(4 : ℝ) • M ![u₀, u₁]‖ := by
            rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
        _ = ‖M (fun _ ↦ u₀ + u₁) - M (fun _ ↦ u₀ - u₁)‖ := by rw [hpol]
        _ ≤ ‖M (fun _ ↦ u₀ + u₁)‖ + ‖M (fun _ ↦ u₀ - u₁)‖ := norm_sub_le _ _
        _ ≤ K * ‖u₀ + u₁‖ ^ 2 + K * ‖u₀ - u₁‖ ^ 2 := add_le_add (hdiag _) (hdiag _)
        _ = K * (‖u₀ + u₁‖ ^ 2 + ‖u₀ - u₁‖ ^ 2) := by ring
        _ = K * (2 * (‖u₀‖ ^ 2 + ‖u₁‖ ^ 2)) := by rw [parallelogram_law_with_norm ℝ u₀ u₁]
        _ = 4 * K := by rw [hu₀, hu₁]; ring
    linarith
  have hv_eq : v = fun i ↦ ![‖v 0‖, ‖v 1‖] i • ![u₀, u₁] i := by
    ext i; fin_cases i
    · dsimp [u₀]; rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr h0), one_smul]
    · dsimp [u₁]; rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr h1), one_smul]
  have hsm : M v = (‖v 0‖ * ‖v 1‖) • M ![u₀, u₁] := by
    conv_lhs => rw [hv_eq]
    change M.toMultilinearMap (fun i ↦ ![‖v 0‖, ‖v 1‖] i • ![u₀, u₁] i) = _
    rw [M.toMultilinearMap.map_smul_univ]; simp [Fin.prod_univ_two]
  rw [hsm, norm_smul, Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  calc ‖v 0‖ * ‖v 1‖ * ‖M ![u₀, u₁]‖ ≤ ‖v 0‖ * ‖v 1‖ * K :=
        mul_le_mul_of_nonneg_left hunit (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = K * ‖v 0‖ * ‖v 1‖ := by ring

end Chi10BoundsAndPolarization

end Papers.arxiv_0802_2211
