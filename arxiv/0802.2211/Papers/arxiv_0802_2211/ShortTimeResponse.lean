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

public import Papers.arxiv_0802_2211.NLSLemma41DBC

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Leading Short-Time Response `dbcZ10` and `pbcZ10` (`(2.21)` / `(4.12)`–`(4.14)`)

This module defines the canonical leading `O(μ²)` boundary/bulk response
`z₁₀(t) = X_{χ₁₀}(e^{i t} z^a_0) - e^{A t} X_{χ₁₀}(z^a_0)` from equations `(2.21)` (`\label{phi.1}`)
and `(4.12)`–`(4.14)` (`\label{psi1psi2}`, `\label{e.333}`–`\label{e.334}`) of Bambusi, Carati, and
Penati (`arXiv:0802.2211v1`), under standard Lean axioms:

* `Papers.«arxiv-0802.2211».dbcZ10`, `dbcZ10_zero`, `isSkewSymmetric_dbcZ10`, `norm_dbcZ10_le`:
  DBC definition, zero initial value, skew-symmetry preservation, and uniform `H^{s,0}` bound across
  `1 / 2 < s < 5 / 2`.
* `Papers.«arxiv-0802.2211».pbcZ10`, `pbcZ10_zero`, `norm_pbcZ10_le`:
  PBC definition, zero initial value, and uniform `H^{s,σ'}` bound across `1 / 2 < s`, `0 ≤ σ'`.
* `Papers.«arxiv-0802.2211».psiCoeff_dbcZ10_of_purelyImaginary`,
  `Papers.«arxiv-0802.2211».psiCoeff_pbcZ10_of_purelyImaginary`: exact discrete Fourier formulas
  `(2.21)` for purely imaginary initial data (`φ₀(x) = i z₀(x)`).
* `Papers.«arxiv-0802.2211».ofSiteSeq_stepSeq_im_sq_eq_restrictFn_oddStepSq`: identification of the
  step-weighted quadratic site sequence `s_j (Im φ₀(μ j))²` with `-restrictFn (oddStepSq φ₀)`.
* `Papers.«arxiv-0802.2211».phaseCast_hamiltonianVectorField_chi10Skew`, `phaseCast_dbcZ10`,
  `phaseCast_hamiltonianVectorField_chi10PBC`, `phaseCast_pbcZ10`:
  compatibility of `X_{χ₁₀^{skew}}`, `dbcZ10`, `X_{χ₁₀^{PBC}}`, and `pbcZ10` with `phaseCast`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped Real NNReal RealInnerProductSpace

namespace Papers.arxiv_0802_2211

/-- Canonical leading `O(μ²)` DBC correction `(2.21)` in `PhaseSpace N s 0`:
`z₁₀(t) = X_{χ₁₀^{skew}}(e^{i t} z^a_0) - e^{A t} X_{χ₁₀^{skew}}(z^a_0)`, where
`z^a_0 = gridEmbed φ₀`. -/
@[expose] def dbcZ10 (N : ℕ) {s : ℝ} (hs : 1 / 2 < s) (a α : ℝ)
    (φ₀ : AnalyticCircleSobolev s 0) (t : ℝ) : PhaseSpace N s 0 :=
  let z_a0 := gridEmbed N hs le_rfl φ₀
  (phaseSymplecticForm N s 0).hamiltonianVectorField (chi10Skew α) (harmonicFlow N s 0 t z_a0) -
    phaseRotation N s 0 (fun k ↦ modeFreq N a k.1) t
      ((phaseSymplecticForm N s 0).hamiltonianVectorField (chi10Skew α) z_a0)

theorem dbcZ10_def (N : ℕ) {s : ℝ} (hs : 1 / 2 < s) (a α : ℝ)
    (φ₀ : AnalyticCircleSobolev s 0) (t : ℝ) :
    dbcZ10 N hs a α φ₀ t =
      (phaseSymplecticForm N s 0).hamiltonianVectorField (chi10Skew α)
          (harmonicFlow N s 0 t (gridEmbed N hs le_rfl φ₀)) -
        phaseRotation N s 0 (fun k ↦ modeFreq N a k.1) t
          ((phaseSymplecticForm N s 0).hamiltonianVectorField (chi10Skew α)
            (gridEmbed N hs le_rfl φ₀)) := rfl

@[simp]
theorem dbcZ10_zero (N : ℕ) {s : ℝ} (hs : 1 / 2 < s) (a α : ℝ)
    (φ₀ : AnalyticCircleSobolev s 0) : dbcZ10 N hs a α φ₀ 0 = 0 := by
  rw [dbcZ10_def, harmonicFlow_zero,
    (isUnitaryGroupGenerator_phaseRotation N s 0 (fun k ↦ modeFreq N a k.1)).map_zero]
  simp

private lemma isSkewSymmetric_phaseRotation {N : ℕ} {s σ : ℝ}
    (freq : LatticeIdx N → ℝ) (t : ℝ) {z : PhaseSpace N s σ} (hz : IsSkewSymmetric z) :
    IsSkewSymmetric (phaseRotation N s σ freq t z) := by
  rw [isSkewSymmetric_iff_coeff] at hz ⊢
  intro k hk
  obtain ⟨h1, h2⟩ := hz k hk
  simp [phaseRotation_fst_coeff, phaseRotation_snd_coeff, h1, h2]

theorem isSkewSymmetric_dbcZ10 (N : ℕ) {s : ℝ} (hs : 1 / 2 < s) (a α : ℝ)
    (φ₀ : AnalyticCircleSobolev s 0) (t : ℝ) :
    IsSkewSymmetric (dbcZ10 N hs a α φ₀ t) := by
  rw [dbcZ10_def, isSkewSymmetric_iff_reflectPhase, map_sub]
  have h1 := (isSkewSymmetric_iff_reflectPhase _).1
    (isSkewSymmetric_hamiltonianVectorField_chi10Skew α
      (harmonicFlow N s 0 t (gridEmbed N hs le_rfl φ₀)))
  have h2 := (isSkewSymmetric_iff_reflectPhase _).1
    (isSkewSymmetric_phaseRotation (fun k ↦ modeFreq N a k.1) t
      (isSkewSymmetric_hamiltonianVectorField_chi10Skew α (gridEmbed N hs le_rfl φ₀)))
  rw [h1, h2]

theorem norm_dbcZ10_le (N : ℕ) {s : ℝ} (hs1 : 1 / 2 < s) (hs2 : s < 5 / 2) (a α : ℝ)
    (φ₀ : AnalyticCircleSobolev s 0) (t : ℝ) :
    ‖dbcZ10 N hs1 a α φ₀ t‖ ≤
      2 * (Real.pi * cubicDBCHamConst s * |α| * restrictConst s ^ 2 * ‖φ₀‖ ^ 2) := by
  let z_a0 := gridEmbed N hs1 le_rfl φ₀
  have hK := hamVecNorm_chi10Skew_le N hs1 hs2 α
  have hrc := (restrictConst_pos hs1).le
  have hcc := (cubicDBCHamConst_pos hs1).le
  have hz_norm : ‖z_a0‖ ≤ Real.sqrt 2 * restrictConst s * ‖φ₀‖ := norm_gridEmbed_le N hs1 le_rfl φ₀
  have hterm : ∀ w : PhaseSpace N s 0, ‖w‖ ≤ Real.sqrt 2 * restrictConst s * ‖φ₀‖ →
      ‖(phaseSymplecticForm N s 0).hamiltonianVectorField (chi10Skew α) w‖ ≤
        Real.pi * cubicDBCHamConst s * |α| * restrictConst s ^ 2 * ‖φ₀‖ ^ 2 := fun w hw ↦ by
    have hb := (isHomogHamClass_chi10Skew N s 0 α).norm_hamiltonianVectorField_le w
    calc _ ≤ hamVecNorm N s 0 (chi10Skew α) * ‖w‖ ^ 2 := by
            simpa only [show (1 + 1 : ℕ) = 2 from rfl] using hb
      _ ≤ (Real.pi / 2 * (cubicDBCHamConst s * |α|)) *
            (Real.sqrt 2 * restrictConst s * ‖φ₀‖) ^ 2 :=
            mul_le_mul hK (pow_le_pow_left₀ (norm_nonneg _) hw 2) (sq_nonneg _) (by positivity)
      _ = Real.pi * cubicDBCHamConst s * |α| * restrictConst s ^ 2 * ‖φ₀‖ ^ 2 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt zero_le_two]; ring
  have h1 := hterm (harmonicFlow N s 0 t z_a0) (by
    rw [(harmonicFlow N s 0 t).norm_map]; exact hz_norm)
  have h2 : ‖phaseRotation N s 0 (fun k ↦ modeFreq N a k.1) t
        ((phaseSymplecticForm N s 0).hamiltonianVectorField (chi10Skew α) z_a0)‖ ≤
      Real.pi * cubicDBCHamConst s * |α| * restrictConst s ^ 2 * ‖φ₀‖ ^ 2 := by
    rw [(isUnitaryGroupGenerator_phaseRotation N s 0 _).norm_map]
    exact hterm z_a0 hz_norm
  rw [dbcZ10_def]
  exact (norm_sub_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

/-- Canonical leading `O(μ²)` PBC correction `(2.21)` in `PhaseSpace N s σ`:
`z₁₀^{PBC}(t) = X_{χ₁₀^{PBC}}(e^{i t} z^a_0) - e^{A t} X_{χ₁₀^{PBC}}(z^a_0)`. -/
@[expose] def pbcZ10 (N : ℕ) {s σ : ℝ} (hs : 1 / 2 < s) (hσ : 0 ≤ σ) (a α : ℝ)
    (φ₀ : AnalyticCircleSobolev s σ) (t : ℝ) : PhaseSpace N s σ :=
  let z_a0 := gridEmbed N hs hσ φ₀
  (phaseSymplecticForm N s σ).hamiltonianVectorField (chi10PBC α) (harmonicFlow N s σ t z_a0) -
    phaseRotation N s σ (fun k ↦ modeFreq N a k.1) t
      ((phaseSymplecticForm N s σ).hamiltonianVectorField (chi10PBC α) z_a0)

theorem pbcZ10_def (N : ℕ) {s σ : ℝ} (hs : 1 / 2 < s) (hσ : 0 ≤ σ) (a α : ℝ)
    (φ₀ : AnalyticCircleSobolev s σ) (t : ℝ) :
    pbcZ10 N hs hσ a α φ₀ t =
      (phaseSymplecticForm N s σ).hamiltonianVectorField (chi10PBC α)
          (harmonicFlow N s σ t (gridEmbed N hs hσ φ₀)) -
        phaseRotation N s σ (fun k ↦ modeFreq N a k.1) t
          ((phaseSymplecticForm N s σ).hamiltonianVectorField (chi10PBC α)
            (gridEmbed N hs hσ φ₀)) := rfl

@[simp]
theorem pbcZ10_zero (N : ℕ) {s σ : ℝ} (hs : 1 / 2 < s) (hσ : 0 ≤ σ) (a α : ℝ)
    (φ₀ : AnalyticCircleSobolev s σ) : pbcZ10 N hs hσ a α φ₀ 0 = 0 := by
  rw [pbcZ10_def, harmonicFlow_zero,
    (isUnitaryGroupGenerator_phaseRotation N s σ (fun k ↦ modeFreq N a k.1)).map_zero]
  simp

theorem norm_pbcZ10_le (N : ℕ) {s σ : ℝ} (hs : 1 / 2 < s) (hσ : 0 ≤ σ) (a α : ℝ)
    (φ₀ : AnalyticCircleSobolev s σ) (t : ℝ) :
    ‖pbcZ10 N hs hσ a α φ₀ t‖ ≤
      2 * (Real.pi * cubicPBCHamConst s * |α| * restrictConst s ^ 2 * ‖φ₀‖ ^ 2) := by
  let z_a0 := gridEmbed N hs hσ φ₀
  have hK := hamVecNorm_chi10PBC_le N hs hσ α
  have hrc := (restrictConst_pos hs).le
  have hcc := (cubicPBCHamConst_pos hs).le
  have hz_norm : ‖z_a0‖ ≤ Real.sqrt 2 * restrictConst s * ‖φ₀‖ := norm_gridEmbed_le N hs hσ φ₀
  have hterm : ∀ w : PhaseSpace N s σ, ‖w‖ ≤ Real.sqrt 2 * restrictConst s * ‖φ₀‖ →
      ‖(phaseSymplecticForm N s σ).hamiltonianVectorField (chi10PBC α) w‖ ≤
        Real.pi * cubicPBCHamConst s * |α| * restrictConst s ^ 2 * ‖φ₀‖ ^ 2 := fun w hw ↦ by
    have hb := (isHomogHamClass_chi10PBC N s σ α).norm_hamiltonianVectorField_le w
    calc _ ≤ hamVecNorm N s σ (chi10PBC α) * ‖w‖ ^ 2 := by
            simpa only [show (1 + 1 : ℕ) = 2 from rfl] using hb
      _ ≤ (Real.pi / 2 * (cubicPBCHamConst s * |α|)) *
            (Real.sqrt 2 * restrictConst s * ‖φ₀‖) ^ 2 :=
            mul_le_mul hK (pow_le_pow_left₀ (norm_nonneg _) hw 2) (sq_nonneg _) (by positivity)
      _ = Real.pi * cubicPBCHamConst s * |α| * restrictConst s ^ 2 * ‖φ₀‖ ^ 2 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt zero_le_two]; ring
  have h1 := hterm (harmonicFlow N s σ t z_a0) (by
    rw [(harmonicFlow N s σ t).norm_map]; exact hz_norm)
  have h2 : ‖phaseRotation N s σ (fun k ↦ modeFreq N a k.1) t
        ((phaseSymplecticForm N s σ).hamiltonianVectorField (chi10PBC α) z_a0)‖ ≤
      Real.pi * cubicPBCHamConst s * |α| * restrictConst s ^ 2 * ‖φ₀‖ ^ 2 := by
    rw [(isUnitaryGroupGenerator_phaseRotation N s σ _).norm_map]
    exact hterm z_a0 hz_norm
  rw [pbcZ10_def]
  exact (norm_sub_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

lemma psiCoeff_phaseRotation {N : ℕ} {s σ : ℝ} (freq : LatticeIdx N → ℝ) (t : ℝ)
    (z : PhaseSpace N s σ) (k : LatticeIdx N) :
    psiCoeff (phaseRotation N s σ freq t z) k =
      Complex.exp (Complex.I * (freq k : ℂ) * (t : ℂ)) * psiCoeff z k := by
  rw [psiCoeff_def, psiCoeff_def, phaseRotation_fst_coeff, phaseRotation_snd_coeff]
  conv_rhs =>
    rw [mul_assoc, mul_comm Complex.I, ← Complex.ofReal_mul, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

lemma psiCoeff_eq_sum_toPsiSite {N : ℕ} {s σ : ℝ} (z : PhaseSpace N s σ) (m : LatticeIdx N) :
    psiCoeff z m = ∑ j : LatticeIdx N, toPsiSite z j * (fourierBasisPBC N m j : ℂ) := by
  simp_rw [toPsiSite_def, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hterm : ∀ k : LatticeIdx N,
      (∑ j : LatticeIdx N, psiCoeff z k * (fourierBasisPBC N k j : ℂ) *
          (fourierBasisPBC N m j : ℂ)) =
        if k = m then psiCoeff z m else 0 := fun k ↦ by
    have hortho : (∑ j : LatticeIdx N,
          (fourierBasisPBC N k j : ℂ) * (fourierBasisPBC N m j : ℂ)) =
        if k = m then 1 else 0 := by
      have h := congrArg Complex.ofReal (sum_fourierBasisPBC_mul N k m)
      rw [Complex.ofReal_sum, apply_ite Complex.ofReal, Complex.ofReal_one,
        Complex.ofReal_zero] at h
      simpa only [Complex.ofReal_mul] using h
    calc _ = psiCoeff z k * ∑ j : LatticeIdx N,
            (fourierBasisPBC N k j : ℂ) * (fourierBasisPBC N m j : ℂ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ = psiCoeff z k * (if k = m then 1 else 0) := by rw [hortho]
      _ = if k = m then psiCoeff z m else 0 := by split_ifs with h <;> simp [h]
  simp [hterm]

private lemma toPsiSite_hamiltonianVectorField_chi10PBC {N : ℕ} {s σ : ℝ} (α : ℝ)
    (z : PhaseSpace N s σ) (j : LatticeIdx N) :
    toPsiSite ((phaseSymplecticForm N s σ).hamiltonianVectorField (chi10PBC α) z) j =
      ((α : ℂ) / (6 * Real.sqrt 2)) *
        (-3 * Complex.I * toPsiSite z j ^ 2 -
          6 * Complex.I * ((‖toPsiSite z j‖ ^ 2 : ℝ) : ℂ) +
          Complex.I * star (toPsiSite z j) ^ 2) := by
  have hsq : (Real.sqrt 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (by norm_num)).ne'
  have hnorm : ((‖toPsiSite z j‖ ^ 2 : ℝ) : ℂ) =
      ((toSiteSeq z.1 j : ℂ) ^ 2 + (toSiteSeq z.2 j : ℂ) ^ 2) / 2 := by
    rw [toPsiSite_eq_toXiSite, toXiSite_def, norm_div, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), div_pow, Real.sq_sqrt (by norm_num),
      Complex.sq_norm]
    have hns : Complex.normSq ((toSiteSeq z.1 j : ℂ) + Complex.I * (toSiteSeq z.2 j : ℂ)) =
        toSiteSeq z.1 j ^ 2 + toSiteSeq z.2 j ^ 2 := by
      rw [Complex.normSq_apply]; simp; ring
    rw [hns]; push_cast; ring
  have hstar : star (toPsiSite z j) =
      ((toSiteSeq z.1 j : ℂ) - Complex.I * (toSiteSeq z.2 j : ℂ)) / Real.sqrt 2 := by
    rw [toPsiSite_eq_toXiSite, toXiSite_def]
    simp only [star_div₀, Complex.star_def, map_add, map_mul, Complex.conj_I, Complex.conj_ofReal]
    ring
  rw [toPsiSite_eq_toXiSite, toXiSite_def, hamiltonianVectorField_chi10PBC,
    toSiteSeq_ofSiteSeq, toSiteSeq_ofSiteSeq, hnorm, hstar, toPsiSite_eq_toXiSite, toXiSite_def]
  have hsq2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt zero_le_two
  have hI3 : Complex.I ^ 3 = -Complex.I := by
    calc Complex.I ^ 3 = Complex.I ^ 2 * Complex.I := by ring
      _ = -Complex.I := by rw [Complex.I_sq]; ring
  field_simp [hsq]
  push_cast; ring_nf; simp only [hsq2, Complex.I_sq, hI3]; ring

/-- Exact complex Fourier formula `(2.21)` (`\label{phi.1}`) for `dbcZ10` when `φ₀` is odd and
purely imaginary:
`√2 (ψ₁₀)ˆ_k = (α / 12) (4 i e^{i ω_k t} + 3 i e^{2 i t} - i e^{-2 i t} - 6 i) (s z₀²)ˆ_k`. -/
theorem psiCoeff_dbcZ10_of_purelyImaginary {N : ℕ} {s : ℝ} (hs : 1 / 2 < s) (a α : ℝ)
    {φ₀ : AnalyticCircleSobolev s 0} (hodd : IsOddAnalytic φ₀)
    (him : ∀ x : ℝ, (evalPaper hs le_rfl φ₀ x).re = 0) (t : ℝ) (k : LatticeIdx N) :
    Real.sqrt 2 * psiCoeff (dbcZ10 N hs a α φ₀ t) k =
      ((α : ℂ) / 12) *
        (4 * Complex.I * Complex.exp (Complex.I * (modeFreq N a k.1 : ℂ) * (t : ℂ)) +
          3 * Complex.I * Complex.exp (2 * Complex.I * (t : ℂ)) -
          Complex.I * Complex.exp (-2 * Complex.I * (t : ℂ)) - 6 * Complex.I) *
        ((ofSiteSeq N s 0 (fun j ↦ stepSeq j.1 *
          (evalPaper hs le_rfl φ₀ (latticeSpacing N * j.1)).im ^ 2)).coeff k : ℂ) := by
  let z_a0 := gridEmbed N hs le_rfl φ₀
  have hsk0 : IsSkewSymmetric z_a0 := isSkewSymmetric_gridEmbed_of_isOdd (N := N) hs le_rfl hodd
  have hskt : IsSkewSymmetric (harmonicFlow N s 0 t z_a0) := by
    rw [isSkewSymmetric_iff_reflectPhase, ← harmonicFlow_reflectPhase,
      (isSkewSymmetric_iff_reflectPhase _).1 hsk0]
  have hX0 : (phaseSymplecticForm N s 0).hamiltonianVectorField (chi10Skew α) z_a0 =
      (phaseSymplecticForm N s 0).hamiltonianVectorField (chi10 α) z_a0 := by
    rw [hamiltonianVectorField_chi10Skew, (skewProj_eq_self_iff z_a0).2 hsk0]
  have hXt : (phaseSymplecticForm N s 0).hamiltonianVectorField (chi10Skew α)
        (harmonicFlow N s 0 t z_a0) =
      (phaseSymplecticForm N s 0).hamiltonianVectorField (chi10 α)
        (harmonicFlow N s 0 t z_a0) := by
    rw [hamiltonianVectorField_chi10Skew, (skewProj_eq_self_iff _).2 hskt]
  have hu : ∀ j : LatticeIdx N,
      toPsiSite z_a0 j = Complex.I *
        ((evalPaper hs le_rfl φ₀ (latticeSpacing N * j.1)).im : ℂ) / Real.sqrt 2 := fun j ↦ by
    rw [toPsiSite_gridEmbed]
    have hre := him (latticeSpacing N * j.1)
    have hval : evalPaper hs le_rfl φ₀ (latticeSpacing N * j.1) =
        Complex.I * ((evalPaper hs le_rfl φ₀ (latticeSpacing N * j.1)).im : ℂ) := by
      apply Complex.ext <;> simp [hre]
    conv_lhs => rw [hval]
  have hsite_0 : ∀ j : LatticeIdx N,
      toPsiSite ((phaseSymplecticForm N s 0).hamiltonianVectorField (chi10 α) z_a0) j =
        ((α : ℂ) / (12 * Real.sqrt 2)) * (-4 * Complex.I) *
          ((stepSeq j.1 * (evalPaper hs le_rfl φ₀ (latticeSpacing N * j.1)).im ^ 2 : ℝ) : ℂ) :=
    fun j ↦ by
      rw [toPsiSite_hamiltonianVectorField_chi10, hu j]
      set u : ℝ := (evalPaper hs le_rfl φ₀ (latticeSpacing N * j.1)).im
      have hnorm : ((‖Complex.I * (u : ℂ) / Real.sqrt 2‖ ^ 2 : ℝ) : ℂ) =
          ((u : ℂ) ^ 2 / 2) := by
        rw [norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg (Real.sqrt_nonneg _), div_pow, Real.sq_sqrt zero_le_two,
          Real.norm_eq_abs, sq_abs]
        push_cast; ring
      have hstar : star (Complex.I * (u : ℂ) / Real.sqrt 2) =
          -Complex.I * (u : ℂ) / Real.sqrt 2 := by
        simp [div_eq_mul_inv]
      have hsq2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt zero_le_two
      have hsq2_ne : (Real.sqrt 2 : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 zero_lt_two).ne'
      rw [hnorm, hstar]
      field_simp [hsq2_ne]
      push_cast; ring_nf; rw [hsq2, Complex.I_sq]; ring
  have hsite_t : ∀ j : LatticeIdx N,
      toPsiSite ((phaseSymplecticForm N s 0).hamiltonianVectorField (chi10 α)
          (harmonicFlow N s 0 t z_a0)) j =
        ((α : ℂ) / (12 * Real.sqrt 2)) *
          (3 * Complex.I * Complex.exp (2 * Complex.I * (t : ℂ)) -
            Complex.I * Complex.exp (-2 * Complex.I * (t : ℂ)) - 6 * Complex.I) *
          ((stepSeq j.1 * (evalPaper hs le_rfl φ₀ (latticeSpacing N * j.1)).im ^ 2 : ℝ) : ℂ) :=
    fun j ↦ by
      rw [toPsiSite_hamiltonianVectorField_chi10, toPsiSite_harmonicFlow, hu j]
      set u : ℝ := (evalPaper hs le_rfl φ₀ (latticeSpacing N * j.1)).im
      set e : ℂ := Complex.exp (Complex.I * (t : ℂ))
      have he_norm : ‖e‖ = 1 := by
        dsimp only [e]; rw [mul_comm Complex.I]; exact Complex.norm_exp_ofReal_mul_I t
      have he_star : star e = Complex.exp (-Complex.I * (t : ℂ)) := by
        dsimp only [e]
        rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
          neg_mul]
      have hnorm : ((‖e * (Complex.I * (u : ℂ) / Real.sqrt 2)‖ ^ 2 : ℝ) : ℂ) =
          ((u : ℂ) ^ 2 / 2) := by
        rw [norm_mul, he_norm, one_mul, norm_div, norm_mul, Complex.norm_I, one_mul,
          Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
          div_pow, Real.sq_sqrt zero_le_two, Real.norm_eq_abs, sq_abs]
        push_cast; ring
      have hstar : star (e * (Complex.I * (u : ℂ) / Real.sqrt 2)) =
          Complex.exp (-Complex.I * (t : ℂ)) * (-Complex.I * (u : ℂ) / Real.sqrt 2) := by
        rw [star_mul, mul_comm, he_star]; simp [div_eq_mul_inv]
      have he2 : e ^ 2 = Complex.exp (2 * Complex.I * (t : ℂ)) := by
        dsimp only [e]; rw [← Complex.exp_nat_mul]; congr 1; ring
      have hem2 : Complex.exp (-Complex.I * (t : ℂ)) ^ 2 =
          Complex.exp (-2 * Complex.I * (t : ℂ)) := by
        rw [← Complex.exp_nat_mul]; congr 1; ring
      have hsq2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt zero_le_two
      have hsq2_ne : (Real.sqrt 2 : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 zero_lt_two).ne'
      rw [hnorm, hstar, mul_pow, mul_pow, he2, hem2]
      field_simp [hsq2_ne]
      push_cast; ring_nf; rw [hsq2, Complex.I_sq]; ring
  set F : ℂ := ((ofSiteSeq N s 0 (fun j ↦
    stepSeq j.1 * (evalPaper hs le_rfl φ₀ (latticeSpacing N * j.1)).im ^ 2)).coeff k : ℂ)
  have hF_eq : F = ∑ j : LatticeIdx N,
      ((stepSeq j.1 * (evalPaper hs le_rfl φ₀ (latticeSpacing N * j.1)).im ^ 2 : ℝ) : ℂ) *
        (fourierBasisPBC N k j : ℂ) := by
    simp only [F, ofSiteSeq_coeff, Complex.ofReal_sum, Complex.ofReal_mul]
  have hpsi_0 : psiCoeff ((phaseSymplecticForm N s 0).hamiltonianVectorField (chi10 α) z_a0) k =
      ((α : ℂ) / (12 * Real.sqrt 2)) * (-4 * Complex.I) * F := by
    rw [psiCoeff_eq_sum_toPsiSite]
    simp_rw [hsite_0, mul_assoc, ← Finset.mul_sum, ← hF_eq]
  have hpsi_t : psiCoeff ((phaseSymplecticForm N s 0).hamiltonianVectorField (chi10 α)
        (harmonicFlow N s 0 t z_a0)) k =
      ((α : ℂ) / (12 * Real.sqrt 2)) *
        (3 * Complex.I * Complex.exp (2 * Complex.I * (t : ℂ)) -
          Complex.I * Complex.exp (-2 * Complex.I * (t : ℂ)) - 6 * Complex.I) * F := by
    rw [psiCoeff_eq_sum_toPsiSite]
    simp_rw [hsite_t, mul_assoc, ← Finset.mul_sum, ← hF_eq]
  have hpsi_sub : ∀ u v : PhaseSpace N s 0, psiCoeff (u - v) k = psiCoeff u k - psiCoeff v k := by
    intro u v; simp only [psiCoeff_def, PhaseSpace.sub_fst, PhaseSpace.sub_snd,
      WeightedSeq.sub_coeff, Complex.ofReal_sub]; ring
  have hsq2_ne : (Real.sqrt 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 zero_lt_two).ne'
  rw [dbcZ10_def, hpsi_sub, hXt, hX0, psiCoeff_phaseRotation, hpsi_t, hpsi_0]
  field_simp [hsq2_ne]
  ring

/-- Exact complex Fourier formula `(2.21)` (`\label{phi.1}`) for `pbcZ10` when `φ₀` is purely
imaginary (`φ₀ = i z₀`):
`√2 (ψ₁₀^{PBC})ˆ_k = (α / 12) (4 i e^{i ω_k t} + 3 i e^{2 i t} - i e^{-2 i t} - 6 i) (z₀²)ˆ_k`. -/
theorem psiCoeff_pbcZ10_of_purelyImaginary {N : ℕ} {s σ : ℝ} (hs : 1 / 2 < s) (hσ : 0 ≤ σ)
    (a α : ℝ) {φ₀ : AnalyticCircleSobolev s σ}
    (him : ∀ x : ℝ, (evalPaper hs hσ φ₀ x).re = 0) (t : ℝ) (k : LatticeIdx N) :
    Real.sqrt 2 * psiCoeff (pbcZ10 N hs hσ a α φ₀ t) k =
      ((α : ℂ) / 12) *
        (4 * Complex.I * Complex.exp (Complex.I * (modeFreq N a k.1 : ℂ) * (t : ℂ)) +
          3 * Complex.I * Complex.exp (2 * Complex.I * (t : ℂ)) -
          Complex.I * Complex.exp (-2 * Complex.I * (t : ℂ)) - 6 * Complex.I) *
        ((ofSiteSeq N s σ (fun j ↦
          (evalPaper hs hσ φ₀ (latticeSpacing N * j.1)).im ^ 2)).coeff k : ℂ) := by
  let z_a0 := gridEmbed N hs hσ φ₀
  have hu : ∀ j : LatticeIdx N,
      toPsiSite z_a0 j = Complex.I *
        ((evalPaper hs hσ φ₀ (latticeSpacing N * j.1)).im : ℂ) / Real.sqrt 2 := fun j ↦ by
    rw [toPsiSite_gridEmbed]
    have hre := him (latticeSpacing N * j.1)
    have hval : evalPaper hs hσ φ₀ (latticeSpacing N * j.1) =
        Complex.I * ((evalPaper hs hσ φ₀ (latticeSpacing N * j.1)).im : ℂ) := by
      apply Complex.ext <;> simp [hre]
    conv_lhs => rw [hval]
  have hsite_0 : ∀ j : LatticeIdx N,
      toPsiSite ((phaseSymplecticForm N s σ).hamiltonianVectorField (chi10PBC α) z_a0) j =
        ((α : ℂ) / (12 * Real.sqrt 2)) * (-4 * Complex.I) *
          (((evalPaper hs hσ φ₀ (latticeSpacing N * j.1)).im ^ 2 : ℝ) : ℂ) := fun j ↦ by
    rw [toPsiSite_hamiltonianVectorField_chi10PBC, hu j]
    set u : ℝ := (evalPaper hs hσ φ₀ (latticeSpacing N * j.1)).im
    have hnorm : ((‖Complex.I * (u : ℂ) / Real.sqrt 2‖ ^ 2 : ℝ) : ℂ) = ((u : ℂ) ^ 2 / 2) := by
      rw [norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), div_pow, Real.sq_sqrt zero_le_two,
        Real.norm_eq_abs, sq_abs]
      push_cast; ring
    have hstar : star (Complex.I * (u : ℂ) / Real.sqrt 2) =
        -Complex.I * (u : ℂ) / Real.sqrt 2 := by
      simp [div_eq_mul_inv]
    have hsq2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt zero_le_two
    have hsq2_ne : (Real.sqrt 2 : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 zero_lt_two).ne'
    rw [hnorm, hstar]
    field_simp [hsq2_ne]
    push_cast; ring_nf; rw [hsq2, Complex.I_sq]; ring
  have hsite_t : ∀ j : LatticeIdx N,
      toPsiSite ((phaseSymplecticForm N s σ).hamiltonianVectorField (chi10PBC α)
          (harmonicFlow N s σ t z_a0)) j =
        ((α : ℂ) / (12 * Real.sqrt 2)) *
          (3 * Complex.I * Complex.exp (2 * Complex.I * (t : ℂ)) -
            Complex.I * Complex.exp (-2 * Complex.I * (t : ℂ)) - 6 * Complex.I) *
          (((evalPaper hs hσ φ₀ (latticeSpacing N * j.1)).im ^ 2 : ℝ) : ℂ) := fun j ↦ by
    rw [toPsiSite_hamiltonianVectorField_chi10PBC, toPsiSite_harmonicFlow, hu j]
    set u : ℝ := (evalPaper hs hσ φ₀ (latticeSpacing N * j.1)).im
    set e : ℂ := Complex.exp (Complex.I * (t : ℂ))
    have he_norm : ‖e‖ = 1 := by
      dsimp only [e]; rw [mul_comm Complex.I]; exact Complex.norm_exp_ofReal_mul_I t
    have he_star : star e = Complex.exp (-Complex.I * (t : ℂ)) := by
      dsimp only [e]
      rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
        neg_mul]
    have hnorm : ((‖e * (Complex.I * (u : ℂ) / Real.sqrt 2)‖ ^ 2 : ℝ) : ℂ) =
        ((u : ℂ) ^ 2 / 2) := by
      rw [norm_mul, he_norm, one_mul, norm_div, norm_mul, Complex.norm_I, one_mul,
        Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        div_pow, Real.sq_sqrt zero_le_two, Real.norm_eq_abs, sq_abs]
      push_cast; ring
    have hstar : star (e * (Complex.I * (u : ℂ) / Real.sqrt 2)) =
        Complex.exp (-Complex.I * (t : ℂ)) * (-Complex.I * (u : ℂ) / Real.sqrt 2) := by
      rw [star_mul, mul_comm, he_star]; simp [div_eq_mul_inv]
    have he2 : e ^ 2 = Complex.exp (2 * Complex.I * (t : ℂ)) := by
      dsimp only [e]; rw [← Complex.exp_nat_mul]; congr 1; ring
    have hem2 : Complex.exp (-Complex.I * (t : ℂ)) ^ 2 =
        Complex.exp (-2 * Complex.I * (t : ℂ)) := by
      rw [← Complex.exp_nat_mul]; congr 1; ring
    have hsq2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt zero_le_two
    have hsq2_ne : (Real.sqrt 2 : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 zero_lt_two).ne'
    rw [hnorm, hstar, mul_pow, mul_pow, he2, hem2]
    field_simp [hsq2_ne]
    push_cast; ring_nf; rw [hsq2, Complex.I_sq]; ring
  set F : ℂ := ((ofSiteSeq N s σ (fun j ↦
    (evalPaper hs hσ φ₀ (latticeSpacing N * j.1)).im ^ 2)).coeff k : ℂ)
  have hF_eq : F = ∑ j : LatticeIdx N,
      (((evalPaper hs hσ φ₀ (latticeSpacing N * j.1)).im ^ 2 : ℝ) : ℂ) *
        (fourierBasisPBC N k j : ℂ) := by
    simp only [F, ofSiteSeq_coeff, Complex.ofReal_sum, Complex.ofReal_mul]
  have hpsi_0 : psiCoeff ((phaseSymplecticForm N s σ).hamiltonianVectorField (chi10PBC α) z_a0) k =
      ((α : ℂ) / (12 * Real.sqrt 2)) * (-4 * Complex.I) * F := by
    rw [psiCoeff_eq_sum_toPsiSite]
    simp_rw [hsite_0, mul_assoc, ← Finset.mul_sum, ← hF_eq]
  have hpsi_t : psiCoeff ((phaseSymplecticForm N s σ).hamiltonianVectorField (chi10PBC α)
        (harmonicFlow N s σ t z_a0)) k =
      ((α : ℂ) / (12 * Real.sqrt 2)) *
        (3 * Complex.I * Complex.exp (2 * Complex.I * (t : ℂ)) -
          Complex.I * Complex.exp (-2 * Complex.I * (t : ℂ)) - 6 * Complex.I) * F := by
    rw [psiCoeff_eq_sum_toPsiSite]
    simp_rw [hsite_t, mul_assoc, ← Finset.mul_sum, ← hF_eq]
  have hpsi_sub : ∀ u v : PhaseSpace N s σ, psiCoeff (u - v) k = psiCoeff u k - psiCoeff v k := by
    intro u v; simp only [psiCoeff_def, PhaseSpace.sub_fst, PhaseSpace.sub_snd,
      WeightedSeq.sub_coeff, Complex.ofReal_sub]; ring
  have hsq2_ne : (Real.sqrt 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 zero_lt_two).ne'
  rw [pbcZ10_def, hpsi_sub, psiCoeff_phaseRotation, hpsi_t, hpsi_0]
  field_simp [hsq2_ne]
  ring

/-- Identification of the discrete step-squared coefficient in `(2.21)` with `-oddStepSq φ₀`
across the full DBC range `1 / 2 < s < 5 / 2`. -/
theorem ofSiteSeq_stepSeq_im_sq_eq_restrictFn_oddStepSq {N : ℕ} {s : ℝ} (hs1 : 1 / 2 < s)
    (hs2 : s < 5 / 2) {φ₀ : AnalyticCircleSobolev s 0} (hodd : IsOddAnalytic φ₀)
    (him : ∀ x : ℝ, (evalPaper hs1 le_rfl φ₀ x).re = 0) :
    ofSiteSeq N s 0 (fun j ↦
        stepSeq j.1 * (evalPaper hs1 le_rfl φ₀ (latticeSpacing N * j.1)).im ^ 2) =
      restrictFn N s 0 hs1 le_rfl (-oddStepSq hs1 hs2 φ₀) := by
  have := fact_two_pi_pos
  have hnyq : evalPaper hs1 le_rfl φ₀ (latticeSpacing N * (-(N : ℤ) - 1 : ℤ)) = 0 := by
    have hmul : latticeSpacing N * (-(N : ℤ) - 1 : ℤ) = -Real.pi := by
      rw [latticeSpacing_def]; push_cast
      have hN1 : (N : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hN1]; ring
    have heq_add : ((-Real.pi : ℝ) : AddCircle (2 * Real.pi)) =
        ((Real.pi : ℝ) : AddCircle (2 * Real.pi)) := by
      rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
      refine ⟨1, ?_⟩
      simp; ring
    have hev_pi : evalPaper hs1 le_rfl φ₀ (-Real.pi) = evalPaper hs1 le_rfl φ₀ Real.pi := by
      rw [evalPaper_def, evalPaper_def, evalAnalytic_def, evalAnalytic_def, heq_add]
    have hneg_pi := (isOddAnalytic_iff_evalPaper_neg hs1 le_rfl φ₀).1 hodd Real.pi
    rw [hmul, hev_pi]
    rw [hev_pi] at hneg_pi
    have hpi0 : evalPaper hs1 le_rfl φ₀ Real.pi = 0 := by
      have hadd := add_eq_zero_iff_eq_neg.2 hneg_pi
      have h2 : (2 : ℂ) * evalPaper hs1 le_rfl φ₀ Real.pi = 0 := by linear_combination hadd
      exact (mul_eq_zero.1 h2).resolve_left (by norm_num)
    exact hpi0
  rw [← ofSiteSeq_toSiteSeq (restrictFn N s 0 hs1 le_rfl (-oddStepSq hs1 hs2 φ₀))]
  congr 1; ext j
  rw [toSiteSeq_restrictFn, ← evalPaper_def, evalPaper_neg, evalPaper_oddStepSq,
    oddProj_eq_self hodd]
  by_cases hj : -(N : ℤ) ≤ j.1
  · rw [circleSign_latticeSpacing_mul N hj]
    set u : ℝ := (evalPaper hs1 le_rfl φ₀ (latticeSpacing N * j.1)).im
    have hval : evalPaper hs1 le_rfl φ₀ (latticeSpacing N * j.1) = Complex.I * (u : ℂ) := by
      apply Complex.ext <;> simp [u, him _]
    conv_rhs => rw [hval]
    simp only [Complex.neg_re, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, sq]
    ring
  · have hj_eq : j = ⟨-(N : ℤ) - 1, by omega⟩ := by ext; have := j.2; dsimp at *; omega
    rw [hj_eq, hnyq]; simp

theorem phaseCast_phaseRotation {N : ℕ} {s₁ σ₁ s₂ σ₂ : ℝ}
    (freq : LatticeIdx N → ℝ) (t : ℝ) (z : PhaseSpace N s₁ σ₁) :
    phaseCast N s₁ σ₁ s₂ σ₂ (phaseRotation N s₁ σ₁ freq t z) =
      phaseRotation N s₂ σ₂ freq t (phaseCast N s₁ σ₁ s₂ σ₂ z) := by
  ext k <;> simp [phaseRotation_fst_coeff, phaseRotation_snd_coeff]

theorem phaseCast_hamiltonianVectorField_chi10Skew {N : ℕ} {r s : ℝ} (α : ℝ)
    (w : PhaseSpace N r 0) :
    phaseCast N r 0 s 0 ((phaseSymplecticForm N r 0).hamiltonianVectorField (chi10Skew α) w) =
      (phaseSymplecticForm N s 0).hamiltonianVectorField (chi10Skew α) (phaseCast N r 0 s 0 w) :=
  hamiltonianVectorField_phaseCast (F := chi10Skew α) (F' := chi10Skew α)
    ((isHomogHamClass_chi10Skew N s 0 α).differentiable)
    (fun u ↦ by
      rw [chi10Skew_def, chi10Skew_def, ← phaseCast_skewProj, chi10_def, chi10_def]
      simp only [phaseCast_fst, phaseCast_snd, toSiteSeq_weightedCast]) w

theorem phaseCast_hamiltonianVectorField_chi10PBC {N : ℕ} {r σr s σs : ℝ} (α : ℝ)
    (w : PhaseSpace N r σr) :
    phaseCast N r σr s σs
        ((phaseSymplecticForm N r σr).hamiltonianVectorField (chi10PBC α) w) =
      (phaseSymplecticForm N s σs).hamiltonianVectorField (chi10PBC α)
        (phaseCast N r σr s σs w) :=
  hamiltonianVectorField_phaseCast (F := chi10PBC α) (F' := chi10PBC α)
    ((isHomogHamClass_chi10PBC N s σs α).differentiable)
    (fun u ↦ by
      rw [chi10PBC_def, chi10PBC_def]
      simp only [phaseCast_fst, phaseCast_snd, toSiteSeq_weightedCast]) w

theorem phaseCast_dbcZ10 {N : ℕ} {r s a : ℝ} (hr : 1 / 2 < r) (hs : 1 / 2 < s) (α : ℝ)
    (φ₀ : AnalyticCircleSobolev r 0) (hsr : s ≤ r) (t : ℝ) :
    phaseCast N r 0 s 0 (dbcZ10 N hr a α φ₀ t) =
      dbcZ10 N hs a α (AnalyticCircleSobolev.inclusion hsr le_rfl φ₀) t := by
  dsimp only [dbcZ10]
  have hinc : phaseCast N r 0 s 0 (gridEmbed N hr le_rfl φ₀) =
      gridEmbed N hs le_rfl (AnalyticCircleSobolev.inclusion hsr le_rfl φ₀) :=
    phaseCast_gridEmbed N hs le_rfl hsr le_rfl φ₀
  rw [map_sub, phaseCast_hamiltonianVectorField_chi10Skew, phaseCast_phaseRotation,
    phaseCast_hamiltonianVectorField_chi10Skew, phaseCast_harmonicFlow, hinc]

theorem phaseCast_pbcZ10 {N : ℕ} {r σr s σs a : ℝ} (hr : 1 / 2 < r) (hσr : 0 ≤ σr)
    (hs : 1 / 2 < s) (hσs : 0 ≤ σs) (α : ℝ) (φ₀ : AnalyticCircleSobolev r σr)
    (hsr : s ≤ r) (hσsr : σs ≤ σr) (t : ℝ) :
    phaseCast N r σr s σs (pbcZ10 N hr hσr a α φ₀ t) =
      pbcZ10 N hs hσs a α (AnalyticCircleSobolev.inclusion hsr hσsr φ₀) t := by
  dsimp only [pbcZ10]
  have hinc : phaseCast N r σr s σs (gridEmbed N hr hσr φ₀) =
      gridEmbed N hs hσs (AnalyticCircleSobolev.inclusion hsr hσsr φ₀) :=
    phaseCast_gridEmbed N hs hσs hsr hσsr φ₀
  rw [map_sub, phaseCast_hamiltonianVectorField_chi10PBC, phaseCast_phaseRotation,
    phaseCast_hamiltonianVectorField_chi10PBC, phaseCast_harmonicFlow, hinc]

end Papers.arxiv_0802_2211

end
