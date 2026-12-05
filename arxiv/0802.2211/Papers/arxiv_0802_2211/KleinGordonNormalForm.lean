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

public import Papers.arxiv_0802_2211.AnalyticNLSCore
public import Papers.arxiv_0802_2211.KleinGordonQuarticSplitting

import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Normal-Form Splitting `Z = Z₀ + Z_r` and NLS Nonlinearity (`Corollary 3.5`, `\label{C.l.2}`)

This module formalizes **Corollary 3.5 (`\label{C.l.2}`)** of Bambusi, Carati, and Penati
(`arXiv:0802.2211v1`), proving that `Q₂ H₂₀^{PBC} = Z₀(ψ) = γ̃ ∑_j |ψ_j|⁴`, defining the
skew-symmetrized version `hamZ0Skew` agreeing with `hamZ0` on `IsSkewSymmetric`, splitting
`birkhoffNormalForm = hamZ0 + hamZrPBC` (and `hamZ0Skew + hamZrSkew`), bounding `Z_r` by
`O(μ^{s₁})` from `PhaseSpace N s σ` to `PhaseSpace N (s - s₁) σ`, and computing the exact
complex vector field `toPsiSite (X_{Z₀}(z)) j = 2 i γ̃ |ψ_j|² ψ_j`, under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-0802.2211».hamZ0`, `hamZ0Skew`: leading normal-form quartic Hamiltonians
  `Z₀(ψ) = γ̃ ∑_j |ψ_j|⁴` and its globally `reflectPhase`-invariant extension.
* `Papers.«arxiv-0802.2211».toPsiSite_harmonicFlow`, `normalFormProj2_hamH20PBC`,
  `normalFormProj2_hamH20Skew`: harmonic rotation action on `ψ_j` and exact normal-form
  averaging of `H₂₀`.
* `Papers.«arxiv-0802.2211».hamZrPBC`, `hamZrSkew`, `birkhoffNormalForm_PBC_eq_add`,
  `birkhoffNormalForm_Skew_eq_add`, `norm_castSymmVecField_hamZrPBC_le`,
  `norm_phaseCast_hamiltonianVectorField_hamZrPBC_le`, `norm_castSymmVecField_hamZrSkew_le`,
  `norm_phaseCast_hamiltonianVectorField_hamZrSkew_le`: **Corollary 3.5 (`\label{C.l.2}`)**.
* `Papers.«arxiv-0802.2211».hamiltonianVectorField_hamZ0`,
  `toPsiSite_hamiltonianVectorField_hamZ0`,
  `hamiltonianVectorField_hamZ0Skew_eq_of_isSkewSymmetric`: explicit real and complex Hamiltonian
  vector field of `Z₀`.
-/

public section

namespace Papers.arxiv_0802_2211

section Corollary35

private lemma stepSeq_sq_eq_one_of_ne_zero' {j : ℤ} (hj : j ≠ 0) : stepSeq j ^ 2 = 1 := by
  rcases lt_trichotomy j 0 with h | rfl | h
  · rw [stepSeq_of_neg h]; ring
  · exact absurd rfl hj
  · rw [stepSeq_of_pos h]; ring

private lemma stepSeq_sq_mul_sq' {N : ℕ} {s σ : ℝ} {z : PhaseSpace N s σ}
    (hz : IsSkewSymmetric z) (j : LatticeIdx N) :
    stepSeq j.1 ^ 2 * toSiteSeq z.2 j ^ 2 = toSiteSeq z.2 j ^ 2 := by
  by_cases hj : j.1 = 0
  · rw [isSkewSymmetric_def] at hz
    have hq0 : toSiteSeq z.2 ⟨0, by omega⟩ = 0 := by
      have h := (hz ⟨0, by omega⟩).2
      rw [reflectIdx_of_ne (by dsimp; omega)] at h
      simp only [neg_zero] at h
      linarith
    rw [show j = ⟨0, by omega⟩ by ext; exact hj, hq0]; ring
  · rw [stepSeq_sq_eq_one_of_ne_zero' hj, one_mul]

/-- Canonical leading resonant normal-form term `Z₀(ψ) = γ̃ ∑_j |ψ_j|⁴` (`Corollary 3.5`). -/
noncomputable def hamZ0 {N : ℕ} {s σ : ℝ} (α β : ℝ) (z : PhaseSpace N s σ) : ℝ :=
  nlsGammaTilde α β * ∑ j : LatticeIdx N, ‖toPsiSite z j‖ ^ 4

lemma hamZ0_def {N : ℕ} {s σ : ℝ} (α β : ℝ) (z : PhaseSpace N s σ) :
    hamZ0 α β z = nlsGammaTilde α β * ∑ j : LatticeIdx N, ‖toPsiSite z j‖ ^ 4 := by
  rfl

/-- Skew-symmetrized resonant normal-form term agreeing with `hamZ0` on `IsSkewSymmetric`. -/
noncomputable def hamZ0Skew {N : ℕ} {s σ : ℝ} (α β : ℝ) (z : PhaseSpace N s σ) : ℝ :=
  (-(5 / 12 : ℝ) * α ^ 2) * ∑ j : LatticeIdx N, ‖toPsiSite (skewProj N s σ z) j‖ ^ 4 +
    ((3 / 8 : ℝ) * β) * ∑ j : LatticeIdx N, ‖toPsiSite z j‖ ^ 4

lemma hamZ0Skew_def {N : ℕ} {s σ : ℝ} (α β : ℝ) (z : PhaseSpace N s σ) :
    hamZ0Skew α β z =
      (-(5 / 12 : ℝ) * α ^ 2) * ∑ j : LatticeIdx N, ‖toPsiSite (skewProj N s σ z) j‖ ^ 4 +
        ((3 / 8 : ℝ) * β) * ∑ j : LatticeIdx N, ‖toPsiSite z j‖ ^ 4 := by
  rfl

theorem hamZ0_eq_sum_pq {N : ℕ} {s σ : ℝ} (α β : ℝ) (z : PhaseSpace N s σ) :
    hamZ0 α β z = (nlsGammaTilde α β / 4) *
      ∑ j : LatticeIdx N, (toSiteSeq z.1 j ^ 2 + toSiteSeq z.2 j ^ 2) ^ 2 := by
  rw [hamZ0_def]
  have hnorm : ∀ j : LatticeIdx N, ‖toPsiSite z j‖ ^ 4 =
      ((toSiteSeq z.1 j ^ 2 + toSiteSeq z.2 j ^ 2) / 2) ^ 2 := fun j ↦ by
    have hsq : ‖toPsiSite z j‖ ^ 2 = (toSiteSeq z.1 j ^ 2 + toSiteSeq z.2 j ^ 2) / 2 := by
      rw [toPsiSite_eq_toXiSite, toXiSite_def, norm_div, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), div_pow, Real.sq_sqrt (by norm_num),
        Complex.sq_norm]
      have hns : Complex.normSq ((toSiteSeq z.1 j : ℂ) + Complex.I * (toSiteSeq z.2 j : ℂ)) =
          toSiteSeq z.1 j ^ 2 + toSiteSeq z.2 j ^ 2 := by
        rw [Complex.normSq_apply]; simp; ring
      rw [hns]
    rw [show ‖toPsiSite z j‖ ^ 4 = (‖toPsiSite z j‖ ^ 2) ^ 2 by ring, hsq]
  simp_rw [hnorm, div_pow]; rw [← Finset.sum_div]; ring

theorem isHomogHamClass_hamZ0 (N : ℕ) (s σ α β : ℝ) :
    IsHomogHamClass N s σ 2 (hamZ0 (N := N) (s := s) (σ := σ) α β) := by
  let site1 : LatticeIdx N → PhaseSpace N s σ →L[ℝ] ℝ := fun j ↦
    LinearMap.toContinuousLinearMap ⟨⟨fun z ↦ toSiteSeq z.1 j, fun _ _ ↦ by simp⟩,
      fun _ _ ↦ by simp⟩
  let site2 : LatticeIdx N → PhaseSpace N s σ →L[ℝ] ℝ := fun j ↦
    LinearMap.toContinuousLinearMap ⟨⟨fun z ↦ toSiteSeq z.2 j, fun _ _ ↦ by simp⟩,
      fun _ _ ↦ by simp⟩
  let mul4 : ContinuousMultilinearMap ℝ (fun _ : Fin 4 ↦ ℝ) ℝ :=
    ContinuousMultilinearMap.mkPiRing ℝ (Fin 4) (1 : ℝ)
  let quad4 (L₀ L₁ L₂ L₃ : PhaseSpace N s σ →L[ℝ] ℝ) :
      ContinuousMultilinearMap ℝ (fun _ : Fin 4 ↦ PhaseSpace N s σ) ℝ :=
    mul4.compContinuousLinearMap ![L₀, L₁, L₂, L₃]
  let S : ContinuousMultilinearMap ℝ (fun _ : Fin 4 ↦ PhaseSpace N s σ) ℝ :=
    (nlsGammaTilde α β / 4) • ∑ j : LatticeIdx N,
      (quad4 (site1 j) (site1 j) (site1 j) (site1 j) +
        (2 : ℝ) • quad4 (site1 j) (site1 j) (site2 j) (site2 j) +
        quad4 (site2 j) (site2 j) (site2 j) (site2 j))
  refine IsHomogHamClass.of_continuousMultilinear S fun z ↦ ?_
  rw [hamZ0_eq_sum_pq]
  have hquad (L₀ L₁ L₂ L₃ : PhaseSpace N s σ →L[ℝ] ℝ) :
      quad4 L₀ L₁ L₂ L₃ (fun _ ↦ z) = L₀ z * L₁ z * L₂ z * L₃ z := by
    simp [quad4, mul4, Fin.prod_univ_four]
  simp only [S, smul_apply, sum_apply, add_apply, smul_eq_mul, hquad, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hs1 : site1 j z = toSiteSeq z.1 j := rfl
  have hs2 : site2 j z = toSiteSeq z.2 j := rfl
  rw [hs1, hs2]; ring

theorem hamZ0Skew_eq_hamZ0_of_isSkewSymmetric {N : ℕ} {s σ : ℝ} (α β : ℝ)
    {z : PhaseSpace N s σ} (hz : IsSkewSymmetric z) :
    hamZ0Skew α β z = hamZ0 α β z := by
  rw [hamZ0Skew_def, hamZ0_def, nlsGammaTilde_def, (skewProj_eq_self_iff z).2 hz]; ring

@[simp] theorem hamZ0_reflectPhase {N : ℕ} {s σ : ℝ} (α β : ℝ) (z : PhaseSpace N s σ) :
    hamZ0 α β (reflectPhase N s σ z) = hamZ0 α β z := by
  rw [hamZ0_eq_sum_pq, hamZ0_eq_sum_pq]
  let e : LatticeIdx N ≃ LatticeIdx N :=
    ⟨reflectIdx N, reflectIdx N, reflectIdx_reflectIdx N, reflectIdx_reflectIdx N⟩
  congr 1; rw [← Equiv.sum_comp e]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  change (toSiteSeq (reflectPhase N s σ z).1 (reflectIdx N j) ^ 2 +
      toSiteSeq (reflectPhase N s σ z).2 (reflectIdx N j) ^ 2) ^ 2 = _
  rw [toSiteSeq_reflectPhase_fst, toSiteSeq_reflectPhase_snd, reflectIdx_reflectIdx]; ring

@[simp] theorem hamZ0Skew_reflectPhase {N : ℕ} {s σ : ℝ} (α β : ℝ) (z : PhaseSpace N s σ) :
    hamZ0Skew α β (reflectPhase N s σ z) = hamZ0Skew α β z := by
  simp only [hamZ0Skew_def, skewProj_reflectPhase]
  congr 1
  have h1 := hamZ0_reflectPhase (N := N) (s := s) (σ := σ) 0 1 z
  rw [hamZ0_def, hamZ0_def, nlsGammaTilde_def] at h1
  norm_num at h1; rw [h1]

/-- Explicit complex normal-mode rotation `ψ_j(Ψ^t z) = e^{i t} ψ_j(z)` under `harmonicFlow`. -/
theorem toPsiSite_harmonicFlow {N : ℕ} {s σ : ℝ} (t : ℝ) (z : PhaseSpace N s σ)
    (j : LatticeIdx N) :
    toPsiSite (harmonicFlow N s σ t z) j = Complex.exp (Complex.I * t) * toPsiSite z j := by
  rw [toPsiSite_def, toPsiSite_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [psiCoeff_def, psiCoeff_def, harmonicFlow_fst_coeff, harmonicFlow_snd_coeff,
    mul_comm Complex.I (t : ℂ), Complex.exp_mul_I]
  push_cast; ring_nf; rw [Complex.I_sq]; ring

private lemma integral_zero_pi_exp_even_int {m : ℤ} (hm : m ≠ 0) (hm_even : Even m) :
    (∫ t in (0 : ℝ)..Real.pi, Complex.exp ((m : ℂ) * Complex.I * t)) = 0 := by
  have hm_ne : (m : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (Int.cast_ne_zero.2 hm) Complex.I_ne_zero
  have hder : ∀ t : ℝ, HasDerivAt (fun τ : ℝ ↦ Complex.exp ((m : ℂ) * Complex.I * τ) /
      ((m : ℂ) * Complex.I)) (Complex.exp ((m : ℂ) * Complex.I * t)) t := fun t ↦ by
    have h1 := ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_id t)).const_mul
      ((m : ℂ) * Complex.I)).cexp.div_const ((m : ℂ) * Complex.I)
    convert h1 using 1
    · ext τ; simp [mul_assoc]
    · simp [hm_ne, mul_assoc]
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := Real.pi)
    (fun t _ ↦ hder t) ((by fun_prop : Continuous _).intervalIntegrable 0 Real.pi)
  rw [hint, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  obtain ⟨r, rfl⟩ := hm_even
  have hexp : Complex.exp (((r + r : ℤ) : ℂ) * Complex.I * Real.pi) = 1 := by
    rw [show (((r + r : ℤ) : ℂ) * Complex.I * Real.pi) = (r : ℂ) * (2 * Real.pi * Complex.I) by
      push_cast; ring, Complex.exp_int_mul_two_pi_mul_I]
  rw [hexp, sub_self]

private lemma normalFormProj2_hamH20PBC_aux {N : ℕ} {s σ : ℝ} (α β : ℝ)
    (w : PhaseSpace N s σ) :
    (normalFormProj2 (hamH20PBC α β) w : ℂ) =
      ((-5 / 12 : ℂ) * (α : ℂ) ^ 2 + (3 / 8 : ℂ) * (β : ℂ)) *
        ∑ j : LatticeIdx N, ((‖toPsiSite w j‖ ^ 2 : ℝ) : ℂ) ^ 2 := by
  rw [normalFormProj2_def, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one,
    ← intervalIntegral.integral_ofReal]
  have heq : (fun t : ℝ ↦ (hamH20PBC α β (harmonicFlow N s σ t w) : ℂ)) = fun t : ℝ ↦
      ∑ j : LatticeIdx N,
        (((α : ℂ) ^ 2 / 24 + (β : ℂ) / 16) * (toPsiSite w j ^ 4 * Complex.exp (4 * Complex.I * t)) +
         (4 * (α : ℂ) ^ 2 / 24 - 4 * (β : ℂ) / 16) *
           (toPsiSite w j ^ 3 * star (toPsiSite w j) * Complex.exp (2 * Complex.I * t)) +
         ((-10 : ℂ) * (α : ℂ) ^ 2 / 24 + 6 * (β : ℂ) / 16) *
           (((‖toPsiSite w j‖ ^ 2 : ℝ) : ℂ) ^ 2) +
         (4 * (α : ℂ) ^ 2 / 24 - 4 * (β : ℂ) / 16) *
           (toPsiSite w j * star (toPsiSite w j) ^ 3 * Complex.exp (-2 * Complex.I * t)) +
         ((α : ℂ) ^ 2 / 24 + (β : ℂ) / 16) *
           (star (toPsiSite w j) ^ 4 * Complex.exp (-4 * Complex.I * t))) := by
    ext t
    rw [hamH20PBC_eq_sum_psi, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [toPsiSite_harmonicFlow, norm_mul, show ‖Complex.exp (Complex.I * t)‖ = 1 by
      rw [mul_comm, Complex.norm_exp_ofReal_mul_I], one_mul, star_mul',
      show star (Complex.exp (Complex.I * t)) = Complex.exp (-Complex.I * t) by
        change (starRingEnd ℂ) (Complex.exp (Complex.I * t)) = Complex.exp (-Complex.I * t)
        rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]]
    have h4 : Complex.exp (Complex.I * t) ^ 4 = Complex.exp (4 * Complex.I * t) := by
      rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    have h3 : Complex.exp (Complex.I * t) ^ 3 = Complex.exp (3 * Complex.I * t) := by
      rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    have hs3 : Complex.exp (-Complex.I * t) ^ 3 = Complex.exp (-3 * Complex.I * t) := by
      rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    have hs4 : Complex.exp (-Complex.I * t) ^ 4 = Complex.exp (-4 * Complex.I * t) := by
      rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    have h2 : Complex.exp (3 * Complex.I * t) * Complex.exp (-Complex.I * t) =
        Complex.exp (2 * Complex.I * t) := by rw [← Complex.exp_add]; congr 1; ring
    have hs2 : Complex.exp (Complex.I * t) * Complex.exp (-3 * Complex.I * t) =
        Complex.exp (-2 * Complex.I * t) := by rw [← Complex.exp_add]; congr 1; ring
    rw [mul_pow, mul_pow, mul_pow, mul_pow, h4, h3, hs3, hs4]
    linear_combination (((α : ℂ) ^ 2 / 6 - (β : ℂ) / 4) *
        (toPsiSite w j ^ 3 * star (toPsiSite w j))) * h2 +
      (((α : ℂ) ^ 2 / 6 - (β : ℂ) / 4) *
        (toPsiSite w j * star (toPsiSite w j) ^ 3)) * hs2
  rw [heq, intervalIntegral.integral_finsetSum fun j _ ↦
    (by fun_prop : Continuous _).intervalIntegrable 0 Real.pi]
  have hterm : ∀ j : LatticeIdx N,
      (∫ t in (0 : ℝ)..Real.pi,
        (((α : ℂ) ^ 2 / 24 + (β : ℂ) / 16) * (toPsiSite w j ^ 4 * Complex.exp (4 * Complex.I * t)) +
         (4 * (α : ℂ) ^ 2 / 24 - 4 * (β : ℂ) / 16) *
           (toPsiSite w j ^ 3 * star (toPsiSite w j) * Complex.exp (2 * Complex.I * t)) +
         ((-10 : ℂ) * (α : ℂ) ^ 2 / 24 + 6 * (β : ℂ) / 16) *
           (((‖toPsiSite w j‖ ^ 2 : ℝ) : ℂ) ^ 2) +
         (4 * (α : ℂ) ^ 2 / 24 - 4 * (β : ℂ) / 16) *
           (toPsiSite w j * star (toPsiSite w j) ^ 3 * Complex.exp (-2 * Complex.I * t)) +
         ((α : ℂ) ^ 2 / 24 + (β : ℂ) / 16) *
           (star (toPsiSite w j) ^ 4 * Complex.exp (-4 * Complex.I * t)))) =
      (Real.pi : ℂ) * (((-10 : ℂ) * (α : ℂ) ^ 2 / 24 + 6 * (β : ℂ) / 16) *
        ((‖toPsiSite w j‖ ^ 2 : ℝ) : ℂ) ^ 2) := fun j ↦ by
    have h4 : ∫ t in (0 : ℝ)..Real.pi, ((α : ℂ) ^ 2 / 24 + (β : ℂ) / 16) *
        (toPsiSite w j ^ 4 * Complex.exp (4 * Complex.I * t)) = 0 := by
      trans (((α : ℂ) ^ 2 / 24 + (β : ℂ) / 16) * toPsiSite w j ^ 4) *
          ∫ t in (0 : ℝ)..Real.pi, Complex.exp (((4 : ℤ) : ℂ) * Complex.I * t)
      · rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun t _ ↦ ?_; norm_num; ring
      · rw [integral_zero_pi_exp_even_int (by norm_num) ⟨2, by norm_num⟩, mul_zero]
    have h2 : ∫ t in (0 : ℝ)..Real.pi, (4 * (α : ℂ) ^ 2 / 24 - 4 * (β : ℂ) / 16) *
        (toPsiSite w j ^ 3 * star (toPsiSite w j) * Complex.exp (2 * Complex.I * t)) = 0 := by
      trans ((4 * (α : ℂ) ^ 2 / 24 - 4 * (β : ℂ) / 16) *
          (toPsiSite w j ^ 3 * star (toPsiSite w j))) *
          ∫ t in (0 : ℝ)..Real.pi, Complex.exp (((2 : ℤ) : ℂ) * Complex.I * t)
      · rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun t _ ↦ ?_; norm_num; ring
      · rw [integral_zero_pi_exp_even_int (by norm_num) ⟨1, by norm_num⟩, mul_zero]
    have hm2 : ∫ t in (0 : ℝ)..Real.pi, (4 * (α : ℂ) ^ 2 / 24 - 4 * (β : ℂ) / 16) *
        (toPsiSite w j * star (toPsiSite w j) ^ 3 * Complex.exp (-2 * Complex.I * t)) = 0 := by
      trans ((4 * (α : ℂ) ^ 2 / 24 - 4 * (β : ℂ) / 16) *
          (toPsiSite w j * star (toPsiSite w j) ^ 3)) *
          ∫ t in (0 : ℝ)..Real.pi, Complex.exp (((-2 : ℤ) : ℂ) * Complex.I * t)
      · rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun t _ ↦ ?_; norm_num; ring
      · rw [integral_zero_pi_exp_even_int (by norm_num) ⟨-1, by norm_num⟩, mul_zero]
    have hm4 : ∫ t in (0 : ℝ)..Real.pi, ((α : ℂ) ^ 2 / 24 + (β : ℂ) / 16) *
        (star (toPsiSite w j) ^ 4 * Complex.exp (-4 * Complex.I * t)) = 0 := by
      trans (((α : ℂ) ^ 2 / 24 + (β : ℂ) / 16) * star (toPsiSite w j) ^ 4) *
          ∫ t in (0 : ℝ)..Real.pi, Complex.exp (((-4 : ℤ) : ℂ) * Complex.I * t)
      · rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun t _ ↦ ?_; norm_num; ring
      · rw [integral_zero_pi_exp_even_int (by norm_num) ⟨-2, by norm_num⟩, mul_zero]
    have hzero : ∫ t in (0 : ℝ)..Real.pi,
        ((-10 : ℂ) * (α : ℂ) ^ 2 / 24 + 6 * (β : ℂ) / 16) *
          (((‖toPsiSite w j‖ ^ 2 : ℝ) : ℂ) ^ 2) =
        (Real.pi : ℂ) * (((-10 : ℂ) * (α : ℂ) ^ 2 / 24 + 6 * (β : ℂ) / 16) *
          (((‖toPsiSite w j‖ ^ 2 : ℝ) : ℂ) ^ 2)) := by
      simp only [intervalIntegral.integral_const, sub_zero, Complex.real_smul]
    rw [intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable 0 Real.pi)
        ((by fun_prop : Continuous _).intervalIntegrable 0 Real.pi),
      intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable 0 Real.pi)
        ((by fun_prop : Continuous _).intervalIntegrable 0 Real.pi),
      intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable 0 Real.pi)
        ((by fun_prop : Continuous _).intervalIntegrable 0 Real.pi),
      intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable 0 Real.pi)
        ((by fun_prop : Continuous _).intervalIntegrable 0 Real.pi)]
    rw [h4, h2, hzero, hm2, hm4]; ring
  simp_rw [hterm, ← Finset.mul_sum]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  field_simp [hpi]; ring

/-- **Corollary 3.5 (`\label{C.l.2}`, PBC)**: `Q₂ H₂₀^{PBC} = Z₀`. -/
theorem normalFormProj2_hamH20PBC {N : ℕ} {s σ : ℝ} (α β : ℝ) (z : PhaseSpace N s σ) :
    normalFormProj2 (hamH20PBC α β) z = hamZ0 α β z := by
  apply Complex.ofReal_injective
  rw [normalFormProj2_hamH20PBC_aux, hamZ0_def, nlsGammaTilde_def]
  push_cast
  refine congrArg₂ (· * ·) (by ring) (Finset.sum_congr rfl fun j _ ↦ ?_)
  ring

/-- **Corollary 3.5 (`\label{C.l.2}`, DBC)**: `Q₂ H₂₀^{skew} = hamZ0Skew`. -/
theorem normalFormProj2_hamH20Skew {N : ℕ} {s σ : ℝ} (α β : ℝ) (z : PhaseSpace N s σ) :
    normalFormProj2 (hamH20Skew α β) z = hamZ0Skew α β z := by
  let fA : PhaseSpace N s σ → ℝ := fun w ↦ hamH20PBC α 0 (skewProj N s σ w)
  let fB : PhaseSpace N s σ → ℝ := fun w ↦ hamH20PBC 0 β w
  have hf : hamH20Skew α β = fun w ↦ fA w + fB w := funext fun w ↦ by
    dsimp only [fA, fB]
    rw [hamH20Skew_def, poissonBracket_hamH1Skew_chi10Skew, poissonBracket_hamH1_chi10,
      hamH2_def, hamH20PBC_eq_sum_site, hamH20PBC_eq_sum_site]
    have hsk := isSkewSymmetric_skewProj N s σ w
    have hsum : (∑ j : LatticeIdx N, stepSeq j.1 ^ 2 * toSiteSeq (skewProj N s σ w).2 j ^ 2 *
          (2 * toSiteSeq (skewProj N s σ w).1 j ^ 2 + toSiteSeq (skewProj N s σ w).2 j ^ 2)) =
        ∑ j : LatticeIdx N, toSiteSeq (skewProj N s σ w).2 j ^ 2 *
          (2 * toSiteSeq (skewProj N s σ w).1 j ^ 2 +
            toSiteSeq (skewProj N s σ w).2 j ^ 2) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [stepSeq_sq_mul_sq' hsk j]
    rw [hsum]; ring
  have hcontA : Continuous fun t ↦ hamH20PBC α 0 (harmonicFlow N s σ t (skewProj N s σ z)) :=
    (contDiff_hamH20PBC α 0).continuous.comp
      ((continuous_harmonicFlow_uncurry N s σ).comp (continuous_id.prodMk continuous_const))
  have hcontB : Continuous fun t ↦ hamH20PBC 0 β (harmonicFlow N s σ t z) :=
    (contDiff_hamH20PBC 0 β).continuous.comp
      ((continuous_harmonicFlow_uncurry N s σ).comp (continuous_id.prodMk continuous_const))
  have hsplit : normalFormProj2 (hamH20Skew α β) z =
      normalFormProj2 (hamH20PBC α 0) (skewProj N s σ z) + normalFormProj2 (hamH20PBC 0 β) z := by
    rw [normalFormProj2_def, normalFormProj2_def, normalFormProj2_def, hf]
    have hcongr : (∫ t in (0 : ℝ)..Real.pi,
          (fA (harmonicFlow N s σ t z) + fB (harmonicFlow N s σ t z))) =
        (∫ t in (0 : ℝ)..Real.pi, hamH20PBC α 0 (harmonicFlow N s σ t (skewProj N s σ z))) +
          ∫ t in (0 : ℝ)..Real.pi, hamH20PBC 0 β (harmonicFlow N s σ t z) := by
      rw [← intervalIntegral.integral_add (hcontA.intervalIntegrable 0 Real.pi)
        (hcontB.intervalIntegrable 0 Real.pi)]
      exact intervalIntegral.integral_congr fun t _ ↦ by
        simp only [fA, fB, skewProj_apply, map_smul, map_add, harmonicFlow_reflectPhase]
    rw [hcongr, mul_add]
  rw [hsplit, normalFormProj2_hamH20PBC, normalFormProj2_hamH20PBC, hamZ0_def, hamZ0_def,
    hamZ0Skew_def, nlsGammaTilde_def, nlsGammaTilde_def]
  ring

/-- Higher-order normal-form remainder `Z_r^{PBC} = Q₂ H₂₁^{PBC}` (`Corollary 3.5`). -/
noncomputable def hamZrPBC {N : ℕ} {s σ a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1 / 3) (α β : ℝ)
    (z : PhaseSpace N s σ) : ℝ :=
  normalFormProj2 (hamH21PBC ha0 ha1 α β) z

lemma hamZrPBC_def {N : ℕ} {s σ a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1 / 3) (α β : ℝ)
    (z : PhaseSpace N s σ) :
    hamZrPBC ha0 ha1 α β z = normalFormProj2 (hamH21PBC ha0 ha1 α β) z := by
  rfl

theorem isHomogHamClass_hamZrPBC {N : ℕ} {s σ a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1 / 3) (α β : ℝ) :
    IsHomogHamClass N s σ 2 (hamZrPBC (N := N) (s := s) (σ := σ) ha0 ha1 α β) :=
  isHomogHamClass_normalFormProj2 (isHomogHamClass_hamH21PBC ha0 ha1 α β)

/-- Higher-order normal-form remainder `Z_r^{skew} = Q₂ H₂₁^{skew}` (`Corollary 3.5`, DBC). -/
noncomputable def hamZrSkew {N : ℕ} {s σ a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1 / 3) (α β : ℝ)
    (z : PhaseSpace N s σ) : ℝ :=
  normalFormProj2 (hamH21Skew ha0 ha1 α β) z

lemma hamZrSkew_def {N : ℕ} {s σ a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1 / 3) (α β : ℝ)
    (z : PhaseSpace N s σ) :
    hamZrSkew ha0 ha1 α β z = normalFormProj2 (hamH21Skew ha0 ha1 α β) z := by
  rfl

theorem isHomogHamClass_hamZrSkew {N : ℕ} {s σ a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1 / 3)
    (α β : ℝ) :
    IsHomogHamClass N s σ 2 (hamZrSkew (N := N) (s := s) (σ := σ) ha0 ha1 α β) :=
  isHomogHamClass_normalFormProj2 (isHomogHamClass_hamH21Skew ha0 ha1 α β)

/-- Exact splitting `birkhoffNormalForm = hamZ0 + hamZrPBC` (`Corollary 3.5`, PBC). -/
theorem birkhoffNormalForm_PBC_eq_add {N : ℕ} {s σ a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1 / 3)
    (α β : ℝ) (z : PhaseSpace N s σ) :
    birkhoffNormalForm ha0 ha1 (fun w ↦ hamH2 β (fromRescaledFourier N s σ a ha0 w))
        ((isHomogHamClass_hamH1PBC N s σ α).comp_clm
          (fromRescaledFourier N s σ a ha0).toLinearMap.toContinuousLinearMap) z =
      hamZ0 α β z + hamZrPBC ha0 ha1 α β z := by
  have hc1 : Continuous fun t ↦ hamH20PBC α β (harmonicFlow N s σ t z) :=
    (contDiff_hamH20PBC α β).continuous.comp
      ((continuous_harmonicFlow_uncurry N s σ).comp (continuous_id.prodMk continuous_const))
  have hc2 : Continuous fun t ↦ hamH21PBC ha0 ha1 α β (harmonicFlow N s σ t z) :=
    (isHomogHamClass_hamH21PBC ha0 ha1 α β).contDiff.continuous.comp
      ((continuous_harmonicFlow_uncurry N s σ).comp (continuous_id.prodMk continuous_const))
  rw [birkhoffNormalForm_def, hamZrPBC_def, ← normalFormProj2_hamH20PBC α β z, normalFormProj2_def,
    normalFormProj2_def, normalFormProj2_def, ← mul_add,
    ← intervalIntegral.integral_add (hc1.intervalIntegrable 0 Real.pi)
      (hc2.intervalIntegrable 0 Real.pi)]
  congr 1; exact intervalIntegral.integral_congr fun t _ ↦ by
    simp only [hamH21PBC_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [birkhoffGen1_def]; ring

/-- Exact splitting `birkhoffNormalForm = hamZ0Skew + hamZrSkew` (`Corollary 3.5`, DBC). -/
theorem birkhoffNormalForm_Skew_eq_add {N : ℕ} {s σ a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1 / 3)
    (α β : ℝ) (z : PhaseSpace N s σ) :
    birkhoffNormalForm ha0 ha1 (fun w ↦ hamH2 β (fromRescaledFourier N s σ a ha0 w))
        ((isHomogHamClass_hamH1Skew N s σ α).comp_clm
          (fromRescaledFourier N s σ a ha0).toLinearMap.toContinuousLinearMap) z =
      hamZ0Skew α β z + hamZrSkew ha0 ha1 α β z := by
  have hc1 : Continuous fun t ↦ hamH20Skew α β (harmonicFlow N s σ t z) :=
    (contDiff_hamH20Skew α β).continuous.comp
      ((continuous_harmonicFlow_uncurry N s σ).comp (continuous_id.prodMk continuous_const))
  have hc2 : Continuous fun t ↦ hamH21Skew ha0 ha1 α β (harmonicFlow N s σ t z) :=
    (isHomogHamClass_hamH21Skew ha0 ha1 α β).contDiff.continuous.comp
      ((continuous_harmonicFlow_uncurry N s σ).comp (continuous_id.prodMk continuous_const))
  rw [birkhoffNormalForm_def, hamZrSkew_def, ← normalFormProj2_hamH20Skew α β z,
    normalFormProj2_def, normalFormProj2_def, normalFormProj2_def, ← mul_add,
    ← intervalIntegral.integral_add (hc1.intervalIntegrable 0 Real.pi)
      (hc2.intervalIntegrable 0 Real.pi)]
  congr 1; exact intervalIntegral.integral_congr fun t _ ↦ by
    simp only [hamH21Skew_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [birkhoffGen1_def]; ring

/-- **Corollary 3.5 (`\label{C.l.2}`, PBC)**:
`‖castSymmVecField Z_r^{PBC}‖ ≤ C₉ μ^{s₁}` and pointwise vector-field bound
`‖X_{Z_r^{PBC}}(z)‖_{s - s₁, σ} ≤ C₉ μ^{s₁} ‖z‖_{s,σ}³`. -/
theorem norm_castSymmVecField_hamZrPBC_le (N : ℕ) {s σ a s₁ : ℝ} (hs' : 1 / 2 < s - s₁)
    (hσ : 0 ≤ σ) (ha0 : 0 ≤ a) (ha1 : a < 1 / 3) (hs0 : 0 ≤ s₁) (hs2 : s₁ ≤ 2) (α β : ℝ) :
    ‖castSymmVecField N s σ (s - s₁) σ
        ⟨hamZrPBC ha0 ha1 α β, isHomogHamClass_hamZrPBC ha0 ha1 α β⟩‖ ≤
      quarticRemPBCConst s s₁ a α β * (latticeSpacing N) ^ s₁ :=
  (norm_castSymmVecField_normalFormProj2_le (s' := s - s₁) (σ' := σ)
    (isHomogHamClass_hamH21PBC ha0 ha1 α β)).trans
    (norm_castSymmVecField_hamH21PBC_le N hs' hσ ha0 ha1 hs0 hs2 α β)

theorem norm_phaseCast_hamiltonianVectorField_hamZrPBC_le (N : ℕ) {s σ a s₁ : ℝ}
    (hs' : 1 / 2 < s - s₁) (hσ : 0 ≤ σ) (ha0 : 0 ≤ a) (ha1 : a < 1 / 3) (hs0 : 0 ≤ s₁)
    (hs2 : s₁ ≤ 2) (α β : ℝ) (z : PhaseSpace N s σ) :
    ‖phaseCast N s σ (s - s₁) σ
        ((phaseSymplecticForm N s σ).hamiltonianVectorField (hamZrPBC ha0 ha1 α β) z)‖ ≤
      quarticRemPBCConst s s₁ a α β * (latticeSpacing N) ^ s₁ * ‖z‖ ^ 3 :=
  (norm_phaseCast_hamiltonianVectorField_le
    ⟨hamZrPBC ha0 ha1 α β, isHomogHamClass_hamZrPBC ha0 ha1 α β⟩ z).trans
    (mul_le_mul_of_nonneg_right
      (norm_castSymmVecField_hamZrPBC_le N hs' hσ ha0 ha1 hs0 hs2 α β) (by positivity))

/-- **Corollary 3.5 (`\label{C.l.2}`, DBC)**:
`‖castSymmVecField Z_r^{skew}‖ ≤ C₉^{DBC} μ^{s₁}` and pointwise vector-field bound
`‖X_{Z_r^{skew}}(z)‖_{s - s₁, 0} ≤ C₉^{DBC} μ^{s₁} ‖z‖_{s,0}³`. -/
theorem norm_castSymmVecField_hamZrSkew_le (N : ℕ) {s a s₁ : ℝ} (hs' : 1 / 2 < s - s₁)
    (hs2' : s < 5 / 2) (ha0 : 0 ≤ a) (ha1 : a < 1 / 3) (hs0 : 0 ≤ s₁) (α β : ℝ) :
    ‖castSymmVecField N s 0 (s - s₁) 0
        ⟨hamZrSkew ha0 ha1 α β, isHomogHamClass_hamZrSkew ha0 ha1 α β⟩‖ ≤
      quarticRemDBCConst s s₁ a α β * (latticeSpacing N) ^ s₁ :=
  (norm_castSymmVecField_normalFormProj2_le (s' := s - s₁) (σ' := 0)
    (isHomogHamClass_hamH21Skew ha0 ha1 α β)).trans
    (norm_castSymmVecField_hamH21Skew_le N hs' hs2' ha0 ha1 hs0 α β)

theorem norm_phaseCast_hamiltonianVectorField_hamZrSkew_le (N : ℕ) {s a s₁ : ℝ}
    (hs' : 1 / 2 < s - s₁) (hs2' : s < 5 / 2) (ha0 : 0 ≤ a) (ha1 : a < 1 / 3) (hs0 : 0 ≤ s₁)
    (α β : ℝ) (z : PhaseSpace N s 0) :
    ‖phaseCast N s 0 (s - s₁) 0
        ((phaseSymplecticForm N s 0).hamiltonianVectorField (hamZrSkew ha0 ha1 α β) z)‖ ≤
      quarticRemDBCConst s s₁ a α β * (latticeSpacing N) ^ s₁ * ‖z‖ ^ 3 :=
  (norm_phaseCast_hamiltonianVectorField_le
    ⟨hamZrSkew ha0 ha1 α β, isHomogHamClass_hamZrSkew ha0 ha1 α β⟩ z).trans
    (mul_le_mul_of_nonneg_right
      (norm_castSymmVecField_hamZrSkew_le N hs' hs2' ha0 ha1 hs0 α β) (by positivity))

private noncomputable def siteFstCLM'' (N : ℕ) (s σ : ℝ) (j : LatticeIdx N) :
    PhaseSpace N s σ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap ⟨⟨fun z ↦ toSiteSeq z.1 j, fun _ _ ↦ by simp⟩, fun _ _ ↦ by simp⟩

private noncomputable def siteSndCLM'' (N : ℕ) (s σ : ℝ) (j : LatticeIdx N) :
    PhaseSpace N s σ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap ⟨⟨fun z ↦ toSiteSeq z.2 j, fun _ _ ↦ by simp⟩, fun _ _ ↦ by simp⟩

@[simp] private lemma siteFstCLM''_apply (N : ℕ) (s σ : ℝ) (j : LatticeIdx N)
    (z : PhaseSpace N s σ) : siteFstCLM'' N s σ j z = toSiteSeq z.1 j := rfl

@[simp] private lemma siteSndCLM''_apply (N : ℕ) (s σ : ℝ) (j : LatticeIdx N)
    (z : PhaseSpace N s σ) : siteSndCLM'' N s σ j z = toSiteSeq z.2 j := rfl

/-- Explicit real site-coordinate vector field of `hamZ0`. -/
theorem hamiltonianVectorField_hamZ0 {N : ℕ} {s σ : ℝ} (α β : ℝ) (z : PhaseSpace N s σ) :
    (phaseSymplecticForm N s σ).hamiltonianVectorField (hamZ0 α β) z =
      ⟨ofSiteSeq N s σ (fun j ↦ -nlsGammaTilde α β *
          (toSiteSeq z.1 j ^ 2 + toSiteSeq z.2 j ^ 2) * toSiteSeq z.2 j),
       ofSiteSeq N s σ (fun j ↦ nlsGammaTilde α β *
          (toSiteSeq z.1 j ^ 2 + toSiteSeq z.2 j ^ 2) * toSiteSeq z.1 j)⟩ := by
  have hterm (j : LatticeIdx N) :=
    ((((siteFstCLM'' N s σ j).hasFDerivAt (x := z)).pow 2).fun_add
      (((siteSndCLM'' N s σ j).hasFDerivAt (x := z)).pow 2)).pow 2
  have hsum := (HasFDerivAt.sum (u := Finset.univ) fun j _ ↦ hterm j).const_mul
    (nlsGammaTilde α β / 4)
  have hfn : (fun y : PhaseSpace N s σ ↦ (nlsGammaTilde α β / 4) * (∑ j : LatticeIdx N,
      fun y' ↦ (siteFstCLM'' N s σ j y' ^ 2 + siteSndCLM'' N s σ j y' ^ 2) ^ 2) y) =
      hamZ0 α β := funext fun y ↦ by
    rw [hamZ0_eq_sum_pq]; simp only [Finset.sum_apply, siteFstCLM''_apply, siteSndCLM''_apply]
  rw [hfn] at hsum
  symm; rw [(phaseSymplecticForm N s σ).eq_hamiltonianVectorField_iff, hsum.fderiv]; intro v
  rw [phaseSymplecticForm_eq_sum_site]
  simp only [toSiteSeq_ofSiteSeq, smul_apply, FunLike.coe_sum, Finset.sum_apply, add_apply,
    smul_eq_mul, nsmul_eq_mul, siteFstCLM''_apply, siteSndCLM''_apply, Nat.cast_ofNat,
    Nat.reduceSub, pow_one, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; ring

/-- Exact complex vector field `toPsiSite (X_{Z₀}(z)) j = 2 i γ̃ |ψ_j|² ψ_j` (`(4.1)`). -/
theorem toPsiSite_hamiltonianVectorField_hamZ0 {N : ℕ} {s σ : ℝ} (α β : ℝ)
    (z : PhaseSpace N s σ) (j : LatticeIdx N) :
    toPsiSite ((phaseSymplecticForm N s σ).hamiltonianVectorField (hamZ0 α β) z) j =
      2 * Complex.I * (nlsGammaTilde α β : ℂ) * ((‖toPsiSite z j‖ ^ 2 : ℝ) : ℂ) *
        toPsiSite z j := by
  rw [toPsiSite_eq_toXiSite, toPsiSite_eq_toXiSite, toXiSite_def, toXiSite_def,
    hamiltonianVectorField_hamZ0, toSiteSeq_ofSiteSeq, toSiteSeq_ofSiteSeq]
  have hnorm : ((‖(((toSiteSeq z.1 j : ℂ) + Complex.I * (toSiteSeq z.2 j : ℂ)) /
      Real.sqrt 2)‖ ^ 2 : ℝ) : ℂ) =
      ((toSiteSeq z.1 j : ℂ) ^ 2 + (toSiteSeq z.2 j : ℂ) ^ 2) / 2 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), div_pow,
      Real.sq_sqrt (by norm_num), Complex.sq_norm]
    have hns : Complex.normSq ((toSiteSeq z.1 j : ℂ) + Complex.I * (toSiteSeq z.2 j : ℂ)) =
        toSiteSeq z.1 j ^ 2 + toSiteSeq z.2 j ^ 2 := by
      rw [Complex.normSq_apply]; simp; ring
    rw [hns]; push_cast; ring
  rw [hnorm]; push_cast
  have hsq : (Real.sqrt 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (by norm_num)).ne'
  field_simp [hsq]; ring_nf; rw [Complex.I_sq]; ring

theorem isSkewSymmetric_hamiltonianVectorField_hamZ0 {N : ℕ} {s σ : ℝ} (α β : ℝ)
    {z : PhaseSpace N s σ} (hz : IsSkewSymmetric z) :
    IsSkewSymmetric ((phaseSymplecticForm N s σ).hamiltonianVectorField (hamZ0 α β) z) := by
  rw [hamiltonianVectorField_hamZ0, isSkewSymmetric_def]
  intro j; simp only [toSiteSeq_ofSiteSeq]
  have h1 := ((isSkewSymmetric_def z ▸ hz) j).1
  have h2 := ((isSkewSymmetric_def z ▸ hz) j).2
  rw [h1, h2]; constructor <;> ring

/-- On `IsSkewSymmetric`, `X_{hamZ0Skew}` agrees identically with `X_{hamZ0}`. -/
theorem hamiltonianVectorField_hamZ0Skew_eq_of_isSkewSymmetric {N : ℕ} {s σ : ℝ} (α β : ℝ)
    {z : PhaseSpace N s σ} (hz : IsSkewSymmetric z) :
    (phaseSymplecticForm N s σ).hamiltonianVectorField (hamZ0Skew α β) z =
      (phaseSymplecticForm N s σ).hamiltonianVectorField (hamZ0 α β) z := by
  have hpart : (phaseSymplecticForm N s σ).hamiltonianVectorField
      (fun w ↦ hamZ0 (-1) 0 (skewProj N s σ w)) z =
      (phaseSymplecticForm N s σ).hamiltonianVectorField (hamZ0 (-1) 0) z := by
    symm; rw [(phaseSymplecticForm N s σ).eq_hamiltonianVectorField_iff]; intro v
    have hcomp : HasFDerivAt (fun w ↦ hamZ0 (-1) 0 (skewProj N s σ w))
        ((fderiv ℝ (hamZ0 (-1) 0) (skewProj N s σ z)).comp (skewProj N s σ)) z :=
      (((isHomogHamClass_hamZ0 N s σ (-1) 0).differentiable _).hasFDerivAt).comp z
        (skewProj N s σ).hasFDerivAt
    rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, (skewProj_eq_self_iff z).2 hz,
      ← (phaseSymplecticForm N s σ).apply_hamiltonianVectorField (hamZ0 (-1) 0) z,
      ← phaseSymplecticForm_skewProj_left,
      (skewProj_eq_self_iff _).2 (isSkewSymmetric_hamiltonianVectorField_hamZ0 (-1) 0 hz)]
  have hsplit : hamZ0Skew (N := N) (s := s) (σ := σ) α β =
      fun w ↦ (α ^ 2) * hamZ0 (-1) 0 (skewProj N s σ w) + (1 : ℝ) * hamZ0 0 β w :=
    funext fun w ↦ by
      rw [hamZ0Skew_def, hamZ0_def, hamZ0_def, nlsGammaTilde_def, nlsGammaTilde_def]; ring
  have hsplit2 : hamZ0 (N := N) (s := s) (σ := σ) α β =
      fun w ↦ (α ^ 2) * hamZ0 (-1) 0 w + (1 : ℝ) * hamZ0 0 β w := funext fun w ↦ by
    rw [hamZ0_def, hamZ0_def, hamZ0_def, nlsGammaTilde_def, nlsGammaTilde_def, nlsGammaTilde_def]
    ring
  have hd1 : DifferentiableAt ℝ (fun w ↦ hamZ0 (N := N) (s := s) (σ := σ) (-1) 0
      (skewProj N s σ w)) z :=
    ((isHomogHamClass_hamZ0 N s σ (-1) 0).comp_clm (skewProj N s σ)).differentiable z
  have hd2 : DifferentiableAt ℝ (hamZ0 (N := N) (s := s) (σ := σ) 0 β) z :=
    (isHomogHamClass_hamZ0 N s σ 0 β).differentiable z
  have hd1' : DifferentiableAt ℝ (hamZ0 (N := N) (s := s) (σ := σ) (-1) 0) z :=
    (isHomogHamClass_hamZ0 N s σ (-1) 0).differentiable z
  rw [hsplit, hsplit2,
    (phaseSymplecticForm N s σ).hamiltonianVectorField_const_mul_add_const_mul hd1 hd2 (α ^ 2) 1,
    (phaseSymplecticForm N s σ).hamiltonianVectorField_const_mul_add_const_mul hd1' hd2 (α ^ 2) 1,
    hpart]

end Corollary35

end Papers.arxiv_0802_2211
