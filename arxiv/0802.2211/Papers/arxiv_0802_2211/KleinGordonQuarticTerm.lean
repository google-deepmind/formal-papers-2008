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

public import Papers.arxiv_0802_2211.KleinGordonChi1Splitting

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Leading Quartic Normal-Form Hamiltonian `H₂₀ = (1/2) {H₁, χ₁₀} + H₂` (`(3.69)` and `(3.72)`)

This module formalizes the leading quartic terms `H₂₀^{PBC}`, `H₂₀`, and `H₂₀^{skew}` arising in
the second step of the Birkhoff normal form, together with their homogeneity, smoothness, Poisson
bracket evaluations, real site formulas, and complex `(ξ, η)` and repaired `(ψ, ψ̄)` expansions
(`(3.69)` and `(3.72)`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-0802.2211».hamH20PBC`, `hamH20`, `hamH20Skew`: explicit leading quartic
  Hamiltonians `(1/2) {H₁, χ₁₀} + H₂`.
* `Papers.«arxiv-0802.2211».poissonBracket_hamH1PBC_chi10PBC`, `poissonBracket_hamH1_chi10`,
  `poissonBracket_hamH1Skew_chi10Skew`: explicit Poisson brackets `{H₁, χ₁₀}`.
* `Papers.«arxiv-0802.2211».hamH20PBC_eq_sum_site`, `hamH20PBC_eq_sum_xi_eta`,
  `hamH20PBC_eq_sum_psi`, `hamH20_eq_sum_psi_of_isSkewSymmetric`: real, `(ξ, η)`, and
  repaired `(ψ, ψ̄)` formulas.

## Implementation notes

* In Corollary `3.4` (`(3.72)`), substituting `i η_j = ψ̄_j` into the preceding `(ξ, η)` expansion
  yields real-valued coefficients `+4 ψ³ ψ̄` and `+4 ψ ψ̄³` (and similarly in the `β`-part); see
  `hamH20PBC_eq_sum_psi`, `hamH20_eq_sum_psi_of_isSkewSymmetric`, and `README.md`
  (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_0802_2211

section QuarticLeadingTerm

private lemma stepSeq_sq_eq_one_of_ne_zero {j : ℤ} (hj : j ≠ 0) : stepSeq j ^ 2 = 1 := by
  rcases lt_trichotomy j 0 with h | rfl | h
  · rw [stepSeq_of_neg h]; ring
  · exact absurd rfl hj
  · rw [stepSeq_of_pos h]; ring

private lemma stepSeq_sq_mul_sq {N : ℕ} {s σ : ℝ} {z : PhaseSpace N s σ}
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
  · rw [stepSeq_sq_eq_one_of_ne_zero hj, one_mul]

/-- Leading quartic term `H₂₀^{PBC} = (1/2) {H₁^{PBC}, χ₁₀^{PBC}} + H₂`. -/
noncomputable def hamH20PBC {N : ℕ} {s σ : ℝ} (α β : ℝ) (z : PhaseSpace N s σ) : ℝ :=
  (1 / 2 : ℝ) * (phaseSymplecticForm N s σ).poissonBracket (hamH1PBC α) (chi10PBC α) z +
    hamH2 β z

lemma hamH20PBC_def {N : ℕ} {s σ : ℝ} (α β : ℝ) (z : PhaseSpace N s σ) :
    hamH20PBC α β z =
      (1 / 2 : ℝ) * (phaseSymplecticForm N s σ).poissonBracket (hamH1PBC α) (chi10PBC α) z +
        hamH2 β z := by
  rfl

/-- Leading quartic term `H₂₀ = (1/2) {H₁, χ₁₀} + H₂` for the extended DBC system. -/
noncomputable def hamH20 {N : ℕ} {s σ : ℝ} (α β : ℝ) (z : PhaseSpace N s σ) : ℝ :=
  (1 / 2 : ℝ) * (phaseSymplecticForm N s σ).poissonBracket (hamH1 α) (chi10 α) z + hamH2 β z

lemma hamH20_def {N : ℕ} {s σ : ℝ} (α β : ℝ) (z : PhaseSpace N s σ) :
    hamH20 α β z =
      (1 / 2 : ℝ) * (phaseSymplecticForm N s σ).poissonBracket (hamH1 α) (chi10 α) z +
        hamH2 β z := by
  rfl

/-- Globally `reflectPhase`-invariant leading quartic term
`H₂₀^{skew} = (1/2) {H₁^{skew}, χ₁₀^{skew}} + H₂`. -/
noncomputable def hamH20Skew {N : ℕ} {s σ : ℝ} (α β : ℝ) (z : PhaseSpace N s σ) : ℝ :=
  (1 / 2 : ℝ) * (phaseSymplecticForm N s σ).poissonBracket (hamH1Skew α) (chi10Skew α) z +
    hamH2 β z

lemma hamH20Skew_def {N : ℕ} {s σ : ℝ} (α β : ℝ) (z : PhaseSpace N s σ) :
    hamH20Skew α β z =
      (1 / 2 : ℝ) * (phaseSymplecticForm N s σ).poissonBracket (hamH1Skew α) (chi10Skew α) z +
        hamH2 β z := by
  rfl

theorem isHomogHamClass_hamH20PBC (N : ℕ) (s σ α β : ℝ) :
    IsHomogHamClass N s σ 2 (hamH20PBC (N := N) (s := s) (σ := σ) α β) :=
  (((isHomogHamClass_hamH1PBC N s σ α).poissonBracket
    (isHomogHamClass_chi10PBC N s σ α)).smul (1 / 2 : ℝ)).add (isHomogHamClass_hamH2 N s σ β)

theorem isHomogHamClass_hamH20 (N : ℕ) (s σ α β : ℝ) :
    IsHomogHamClass N s σ 2 (hamH20 (N := N) (s := s) (σ := σ) α β) :=
  (((isHomogHamClass_hamH1 N s σ α).poissonBracket
    (isHomogHamClass_chi10 N s σ α)).smul (1 / 2 : ℝ)).add (isHomogHamClass_hamH2 N s σ β)

theorem isHomogHamClass_hamH20Skew (N : ℕ) (s σ α β : ℝ) :
    IsHomogHamClass N s σ 2 (hamH20Skew (N := N) (s := s) (σ := σ) α β) :=
  (((isHomogHamClass_hamH1Skew N s σ α).poissonBracket
    (isHomogHamClass_chi10Skew N s σ α)).smul (1 / 2 : ℝ)).add (isHomogHamClass_hamH2 N s σ β)

theorem contDiff_hamH20PBC {N : ℕ} {s σ : ℝ} (α β : ℝ) :
    ContDiff ℝ ⊤ (hamH20PBC (N := N) (s := s) (σ := σ) α β) :=
  (isHomogHamClass_hamH20PBC N s σ α β).contDiff

theorem contDiff_hamH20 {N : ℕ} {s σ : ℝ} (α β : ℝ) :
    ContDiff ℝ ⊤ (hamH20 (N := N) (s := s) (σ := σ) α β) :=
  (isHomogHamClass_hamH20 N s σ α β).contDiff

theorem contDiff_hamH20Skew {N : ℕ} {s σ : ℝ} (α β : ℝ) :
    ContDiff ℝ ⊤ (hamH20Skew (N := N) (s := s) (σ := σ) α β) :=
  (isHomogHamClass_hamH20Skew N s σ α β).contDiff

/-- Explicit Poisson bracket `{H₁^{PBC}, χ₁₀^{PBC}} = -(α²/3) ∑_j q_j² (2 p_j² + q_j²)`. -/
theorem poissonBracket_hamH1PBC_chi10PBC {N : ℕ} {s σ : ℝ} (α : ℝ) (z : PhaseSpace N s σ) :
    (phaseSymplecticForm N s σ).poissonBracket (hamH1PBC α) (chi10PBC α) z =
      -(α ^ 2 / 3) * ∑ j : LatticeIdx N,
        toSiteSeq z.2 j ^ 2 * (2 * toSiteSeq z.1 j ^ 2 + toSiteSeq z.2 j ^ 2) := by
  rw [(phaseSymplecticForm N s σ).poissonBracket_def, hamiltonianVectorField_hamH1PBC,
    hamiltonianVectorField_chi10PBC, phaseSymplecticForm_eq_sum_site, Finset.mul_sum]
  simp only [toSiteSeq_ofSiteSeq, toSiteSeq_zero]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; ring

/-- Explicit Poisson bracket `{H₁, χ₁₀} = -(α²/3) ∑_j s_j² q_j² (2 p_j² + q_j²)`. -/
theorem poissonBracket_hamH1_chi10 {N : ℕ} {s σ : ℝ} (α : ℝ) (z : PhaseSpace N s σ) :
    (phaseSymplecticForm N s σ).poissonBracket (hamH1 α) (chi10 α) z =
      -(α ^ 2 / 3) * ∑ j : LatticeIdx N,
        stepSeq j.1 ^ 2 * toSiteSeq z.2 j ^ 2 *
          (2 * toSiteSeq z.1 j ^ 2 + toSiteSeq z.2 j ^ 2) := by
  rw [(phaseSymplecticForm N s σ).poissonBracket_def, hamiltonianVectorField_hamH1,
    hamiltonianVectorField_chi10, phaseSymplecticForm_eq_sum_site, Finset.mul_sum]
  simp only [toSiteSeq_ofSiteSeq, toSiteSeq_zero]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; ring

/-- Explicit Poisson bracket `{H₁^{skew}, χ₁₀^{skew}}(z) = {H₁, χ₁₀}(skewProj z)`. -/
theorem poissonBracket_hamH1Skew_chi10Skew {N : ℕ} {s σ : ℝ} (α : ℝ) (z : PhaseSpace N s σ) :
    (phaseSymplecticForm N s σ).poissonBracket (hamH1Skew α) (chi10Skew α) z =
      (phaseSymplecticForm N s σ).poissonBracket (hamH1 α) (chi10 α) (skewProj N s σ z) := by
  rw [(phaseSymplecticForm N s σ).poissonBracket_def,
    (phaseSymplecticForm N s σ).poissonBracket_def,
    hamiltonianVectorField_hamH1Skew, hamiltonianVectorField_chi10Skew]

/-- Real site-coordinate formula for `H₂₀^{PBC}`. -/
theorem hamH20PBC_eq_sum_site {N : ℕ} {s σ : ℝ} (α β : ℝ) (z : PhaseSpace N s σ) :
    hamH20PBC α β z =
      -(α ^ 2 / 6) * ∑ j : LatticeIdx N,
          toSiteSeq z.2 j ^ 2 * (2 * toSiteSeq z.1 j ^ 2 + toSiteSeq z.2 j ^ 2) +
        (β / 4) * ∑ j : LatticeIdx N, toSiteSeq z.2 j ^ 4 := by
  rw [hamH20PBC_def, poissonBracket_hamH1PBC_chi10PBC, hamH2_def]; ring

/-- On `IsSkewSymmetric`, `hamH20` equals `hamH20PBC`. -/
theorem hamH20_eq_hamH20PBC_of_isSkewSymmetric {N : ℕ} {s σ : ℝ} (α β : ℝ)
    {z : PhaseSpace N s σ} (hz : IsSkewSymmetric z) :
    hamH20 α β z = hamH20PBC α β z := by
  rw [hamH20_def, poissonBracket_hamH1_chi10, hamH2_def, hamH20PBC_eq_sum_site]
  congr 1; rw [← mul_assoc]; congr 1
  · ring
  · refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [stepSeq_sq_mul_sq hz j]

/-- On `IsSkewSymmetric`, `hamH20Skew` equals `hamH20PBC`. -/
theorem hamH20Skew_eq_hamH20PBC_of_isSkewSymmetric {N : ℕ} {s σ : ℝ} (α β : ℝ)
    {z : PhaseSpace N s σ} (hz : IsSkewSymmetric z) :
    hamH20Skew α β z = hamH20PBC α β z := by
  rw [hamH20Skew_def, poissonBracket_hamH1Skew_chi10Skew, (skewProj_eq_self_iff z).2 hz,
    ← hamH20_def, hamH20_eq_hamH20PBC_of_isSkewSymmetric α β hz]

@[simp] theorem hamH20Skew_reflectPhase {N : ℕ} {s σ : ℝ} (α β : ℝ) (z : PhaseSpace N s σ) :
    hamH20Skew α β (reflectPhase N s σ z) = hamH20Skew α β z := by
  rw [hamH20Skew_def, hamH20Skew_def, poissonBracket_hamH1Skew_chi10Skew,
    poissonBracket_hamH1Skew_chi10Skew, skewProj_reflectPhase, hamH2_reflectPhase]

private lemma csqrt2_sq'' : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
  exact_mod_cast Real.sq_sqrt (by norm_num)

private lemma csqrt2_pow4'' : (Real.sqrt 2 : ℂ) ^ 4 = 4 := by
  calc (Real.sqrt 2 : ℂ) ^ 4 = ((Real.sqrt 2 : ℂ) ^ 2) ^ 2 := by ring
    _ = 4 := by rw [csqrt2_sq'']; ring

private lemma cI3'' : Complex.I ^ 3 = -Complex.I := by
  rw [pow_succ, Complex.I_sq]; ring

private lemma cI4'' : Complex.I ^ 4 = 1 := by
  rw [pow_succ, cI3'']; simp

private lemma cI5'' : Complex.I ^ 5 = Complex.I := by
  rw [pow_succ, cI4'', one_mul]

private lemma cI6'' : Complex.I ^ 6 = -1 := by
  rw [pow_succ, cI5'', ← sq, Complex.I_sq]

private lemma cI7'' : Complex.I ^ 7 = -Complex.I := by
  rw [pow_succ, cI6'']; ring

private lemma cI8'' : Complex.I ^ 8 = 1 := by
  rw [pow_succ, cI7'']; simp

private lemma site_q2_2p2_q2_eq_xi_eta (p q : ℝ) :
    (-(q ^ 2 * (2 * p ^ 2 + q ^ 2)) / 6 : ℂ) =
      ((1 : ℂ) / 24) *
        ((((p : ℂ) + Complex.I * (q : ℂ)) / Real.sqrt 2) ^ 4 +
          4 * Complex.I * (((p : ℂ) + Complex.I * (q : ℂ)) / Real.sqrt 2) ^ 3 *
            (((p : ℂ) - Complex.I * (q : ℂ)) / (Complex.I * Real.sqrt 2)) +
          10 * (((p : ℂ) + Complex.I * (q : ℂ)) / Real.sqrt 2) ^ 2 *
            (((p : ℂ) - Complex.I * (q : ℂ)) / (Complex.I * Real.sqrt 2)) ^ 2 -
          4 * Complex.I * (((p : ℂ) + Complex.I * (q : ℂ)) / Real.sqrt 2) *
            (((p : ℂ) - Complex.I * (q : ℂ)) / (Complex.I * Real.sqrt 2)) ^ 3 +
          (((p : ℂ) - Complex.I * (q : ℂ)) / (Complex.I * Real.sqrt 2)) ^ 4) := by
  have hsq : (Real.sqrt 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (by norm_num)).ne'
  field_simp [hsq, Complex.I_ne_zero]
  push_cast; ring_nf
  simp only [csqrt2_pow4'', Complex.I_sq, cI3'', cI4'', cI5'', cI6'', cI7'', cI8'']
  ring

private lemma site_H20_eq_psi (α β : ℝ) (ψ : ℂ) :
    ((α : ℂ) ^ 2 / 24) *
        (ψ ^ 4 + 4 * Complex.I * ψ ^ 3 * (-Complex.I * star ψ) +
          10 * ψ ^ 2 * (-Complex.I * star ψ) ^ 2 -
          4 * Complex.I * ψ * (-Complex.I * star ψ) ^ 3 + (-Complex.I * star ψ) ^ 4) +
      ((β : ℂ) / 16) *
        (ψ ^ 4 - 4 * Complex.I * ψ ^ 3 * (-Complex.I * star ψ) -
          6 * ψ ^ 2 * (-Complex.I * star ψ) ^ 2 +
          4 * Complex.I * ψ * (-Complex.I * star ψ) ^ 3 + (-Complex.I * star ψ) ^ 4) =
      ((α : ℂ) ^ 2 / 24) *
          (ψ ^ 4 + 4 * ψ ^ 3 * star ψ - 10 * ((‖ψ‖ ^ 2 : ℝ) : ℂ) ^ 2 +
            4 * ψ * star ψ ^ 3 + star ψ ^ 4) +
        ((β : ℂ) / 16) *
          (ψ ^ 4 - 4 * ψ ^ 3 * star ψ + 6 * ((‖ψ‖ ^ 2 : ℝ) : ℂ) ^ 2 -
            4 * ψ * star ψ ^ 3 + star ψ ^ 4) := by
  have hnorm : ((‖ψ‖ ^ 2 : ℝ) : ℂ) = ψ * star ψ := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj ψ, Complex.star_def]
  rw [hnorm]; ring_nf; simp only [Complex.I_sq, cI4'']; ring

/-- Complex `(ξ, η)` expansion of `H₂₀^{PBC}` (`(3.49)`). -/
theorem hamH20PBC_eq_sum_xi_eta {N : ℕ} {s σ : ℝ} (α β : ℝ) (z : PhaseSpace N s σ) :
    (hamH20PBC α β z : ℂ) =
      ((α : ℂ) ^ 2 / 24) * ∑ j : LatticeIdx N,
          (toXiSite z j ^ 4 + 4 * Complex.I * toXiSite z j ^ 3 * toEtaSite z j +
            10 * toXiSite z j ^ 2 * toEtaSite z j ^ 2 -
            4 * Complex.I * toXiSite z j * toEtaSite z j ^ 3 + toEtaSite z j ^ 4) +
        ((β : ℂ) / 16) * ∑ j : LatticeIdx N,
          (toXiSite z j ^ 4 - 4 * Complex.I * toXiSite z j ^ 3 * toEtaSite z j -
            6 * toXiSite z j ^ 2 * toEtaSite z j ^ 2 +
            4 * Complex.I * toXiSite z j * toEtaSite z j ^ 3 + toEtaSite z j ^ 4) := by
  rw [hamH20PBC_def, Complex.ofReal_add, hamH2_eq_sum_xi_eta, Complex.ofReal_mul,
    poissonBracket_hamH1PBC_chi10PBC]
  congr 1
  simp only [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_pow,
    Complex.ofReal_ofNat, Complex.ofReal_sum, Complex.ofReal_add, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hs := site_q2_2p2_q2_eq_xi_eta (toSiteSeq z.1 j) (toSiteSeq z.2 j)
  rw [← toXiSite_def, ← toEtaSite_def] at hs
  push_cast at hs ⊢
  linear_combination (α : ℂ) ^ 2 * hs

/-- Repaired `(ψ, ψ̄)` expansion of `H₂₀^{PBC}` (`(3.72)` without the spurious `i` on `ψ³ ψ̄` and
`ψ ψ̄³`). -/
theorem hamH20PBC_eq_sum_psi {N : ℕ} {s σ : ℝ} (α β : ℝ) (z : PhaseSpace N s σ) :
    (hamH20PBC α β z : ℂ) =
      ((α : ℂ) ^ 2 / 24) * ∑ j : LatticeIdx N,
          (toPsiSite z j ^ 4 + 4 * toPsiSite z j ^ 3 * star (toPsiSite z j) -
            10 * ((‖toPsiSite z j‖ ^ 2 : ℝ) : ℂ) ^ 2 +
            4 * toPsiSite z j * star (toPsiSite z j) ^ 3 + star (toPsiSite z j) ^ 4) +
        ((β : ℂ) / 16) * ∑ j : LatticeIdx N,
          (toPsiSite z j ^ 4 - 4 * toPsiSite z j ^ 3 * star (toPsiSite z j) +
            6 * ((‖toPsiSite z j‖ ^ 2 : ℝ) : ℂ) ^ 2 -
            4 * toPsiSite z j * star (toPsiSite z j) ^ 3 + star (toPsiSite z j) ^ 4) := by
  rw [hamH20PBC_eq_sum_xi_eta, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h := site_H20_eq_psi α β (toPsiSite z j)
  rw [← toPsiSite_eq_toXiSite z j]
  rwa [toEtaSite_eq_neg_I_mul_star_toXiSite, ← toPsiSite_eq_toXiSite, starRingEnd_apply]

/-- Repaired `(ψ, ψ̄)` expansion of `hamH20` on `IsSkewSymmetric` (`(3.72)`). -/
theorem hamH20_eq_sum_psi_of_isSkewSymmetric {N : ℕ} {s σ : ℝ} (α β : ℝ)
    {z : PhaseSpace N s σ} (hz : IsSkewSymmetric z) :
    (hamH20 α β z : ℂ) =
      ((α : ℂ) ^ 2 / 24) * ∑ j : LatticeIdx N,
          (toPsiSite z j ^ 4 + 4 * toPsiSite z j ^ 3 * star (toPsiSite z j) -
            10 * ((‖toPsiSite z j‖ ^ 2 : ℝ) : ℂ) ^ 2 +
            4 * toPsiSite z j * star (toPsiSite z j) ^ 3 + star (toPsiSite z j) ^ 4) +
        ((β : ℂ) / 16) * ∑ j : LatticeIdx N,
          (toPsiSite z j ^ 4 - 4 * toPsiSite z j ^ 3 * star (toPsiSite z j) +
            6 * ((‖toPsiSite z j‖ ^ 2 : ℝ) : ℂ) ^ 2 -
            4 * toPsiSite z j * star (toPsiSite z j) ^ 3 + star (toPsiSite z j) ^ 4) := by
  rw [hamH20_eq_hamH20PBC_of_isSkewSymmetric α β hz, hamH20PBC_eq_sum_psi]

end QuarticLeadingTerm

end Papers.arxiv_0802_2211
