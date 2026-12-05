module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrey Novitsky, "Electrodynamic spherical
   harmonic", arXiv:0803.4093 (v1), https://arxiv.org/abs/0803.4093. Original paper copyright
   (c) 2008 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_0803_4093.SphericalHarmonics
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Electrodynamic Spherical Harmonic: Definition, Orthonormality, Invariants, and Generalization

Formalizes Section 3 of Andrey Novitsky, *"Electrodynamic spherical harmonic"*
(`arXiv:0803.4093v1`):
the second-rank tensor spherical harmonic $F_{lm}(\theta, \varphi)$, its action on the spherical
basis $(\mathbf{e}_r, \mathbf{e}_\theta, \mathbf{e}_\varphi)$, its homogeneous degree-zero 3D
extension, the Hermitian product $F_{l'm'}^+ F_{lm}$ and $L^2(\mathbb{S}^2)$ orthonormalization in
the spherical frame (together with a counterexample to the literal unprimed index typo in Eq. (14)),
the explicit derivative, ladder-operator, and scalar-harmonic expansions, commutation with the basic
spherical tensors, the tensor invariants ($\mathrm{tr}$, $\det$, classical adjugate
$\overline{F}_{lm}$, $\mathrm{tr}(\overline{F}_{lm})$, $\mathrm{tr}(F_{lm}^2)$), and the
generalized tensor spherical harmonic $G_{lm}$ on arbitrary orthonormal triads.

## Main declarations

* Definition, basis action, and 3D extension: `electrodynamicHarmonic`,
  `electrodynamicHarmonic_mulVec_radial`, `electrodynamicHarmonic_mulVec_theta`,
  `electrodynamicHarmonic_mulVec_phi`, `electrodynamicHarmonic_zero_zero`,
  `electrodynamicHarmonic_zero_mulVec`, `sphericalFrameMat`, `inSphericalFrame`,
  `electrodynamicHarmonicSpherical`, `electrodynamicHarmonic3D`,
  `electrodynamicHarmonic3D_sphericalPt`.
* Hermitian product and orthonormalization: `conjTranspose_electrodynamicHarmonic_mul`,
  `orthog_inSphericalFrame_electrodynamicHarmonic`, `orthog_electrodynamicHarmonicSpherical`,
  `orthog_electrodynamicHarmonicSpherical_mulVec`, and the erratum counterexample
  `orthog_electrodynamicHarmonic_diag_ne_offDiag`.
* Explicit forms and commutation: `electrodynamicHarmonic_eq_deriv`,
  `electrodynamicHarmonic_eq_ladder`, `electrodynamicHarmonic_eq_scalarHarmonics`,
  `electrodynamicHarmonic_comm_radialUnitProjector`,
  `electrodynamicHarmonic_comm_tangentialUnitProjector`,
  `electrodynamicHarmonic_comm_crossProductMatrix_radial`.
* Tensor invariants: `trace_electrodynamicHarmonic`, `det_electrodynamicHarmonic`,
  `adjugate_electrodynamicHarmonic`, `adjugate_mul_electrodynamicHarmonic`,
  `electrodynamicHarmonic_mul_adjugate`, `trace_adjugate_electrodynamicHarmonic`,
  `trace_sq_electrodynamicHarmonic`.
* Generalized tensor harmonic: `generalizedElectrodynamicHarmonic`,
  `generalizedElectrodynamicHarmonic_spherical`,
  `conjTranspose_generalizedElectrodynamicHarmonic_mul`,
  `orthog_generalizedElectrodynamicHarmonic`, `trace_generalizedElectrodynamicHarmonic_neg_phi`,
  `det_generalizedElectrodynamicHarmonic_neg_phi`.

## Source correspondence

* `main.tex` (`arXiv:0803.4093v1`, Section 3, lines 195–346):
  - Eq. (12) and dyad orthogonality: `electrodynamicHarmonic`,
    `radial_smul_dot_vecSphericalHarmonic`, `radial_smul_dot_cross_vecSphericalHarmonic`,
    `vecSphericalHarmonic_dot_cross_self`, `hermitianDot_radial_smul_vecSphericalHarmonic`,
    `hermitianDot_radial_smul_cross_vecSphericalHarmonic`.
  - Section 3.1, Eqs. (13) and (14):
    `conjTranspose_electrodynamicHarmonic_mul`, `orthog_inSphericalFrame_electrodynamicHarmonic`,
    `orthog_electrodynamicHarmonicSpherical`, `orthog_electrodynamicHarmonic_diag_ne_offDiag`.
  - Section 3.2, Eqs. (16), (18), scalar expansion, commutation:
    `electrodynamicHarmonic_eq_deriv`, `electrodynamicHarmonic_eq_ladder`,
    `electrodynamicHarmonic_eq_scalarHarmonics`, `electrodynamicHarmonic_comm_radialUnitProjector`,
    `electrodynamicHarmonic_comm_tangentialUnitProjector`,
    `electrodynamicHarmonic_comm_crossProductMatrix_radial`.
  - Section 3.3, Eqs. (19), (20), (21), (22):
    `trace_electrodynamicHarmonic`, `det_electrodynamicHarmonic`,
    `adjugate_electrodynamicHarmonic`, `trace_adjugate_electrodynamicHarmonic`,
    `trace_sq_electrodynamicHarmonic`.
  - Section 3.4, Eq. (23): `generalizedElectrodynamicHarmonic`,
    `orthog_generalizedElectrodynamicHarmonic`, `trace_generalizedElectrodynamicHarmonic_neg_phi`.

## Formalization Notes

* Section 3.1, Eq. (14) (line 229 of `main.tex` in `arXiv:0803.4093v1`) writes
  $F_{lm}^+(\theta, \varphi) F_{lm}(\theta, \varphi)$ on the left-hand side while writing
  $\mathbf{1}\, \delta_{l'l} \delta_{m'm}$ on the right-hand side; the intended integrand is
  $F_{l'm'}^+(\theta, \varphi) F_{lm}(\theta, \varphi)$ (matching Eq. (13) immediately
  above it), as witnessed by `orthog_electrodynamicHarmonic_diag_ne_offDiag`.
-/

public section

namespace Papers.arxiv_0803_4093

open Complex Electromagnetism Geometry.Sphere Matrix MeasureTheory SphericalHarmonic TauCeti
open scoped Matrix Matrix.Norms.Elementwise Real Topology

/-! ### Section 1: Definition, Basis Action, Spherical Frame, and 3D Extension -/

section DefinitionAndFrame

private lemma vecMulVec_mulVec (u v w : Vec3C) :
    Matrix.vecMulVec u v *ᵥ w = (v ⬝ᵥ w) • u := by
  ext i
  simp [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Fin.sum_univ_three]
  ring

private lemma vecMulVec_mul_vecMulVec (a b c d : Vec3C) :
    Matrix.vecMulVec a b * Matrix.vecMulVec c d = (b ⬝ᵥ c) • Matrix.vecMulVec a d := by
  ext i k
  simp [Matrix.mul_apply, dotProduct, Matrix.vecMulVec_apply, Fin.sum_univ_three]
  ring

private lemma star_realToComplexVec (u : Vec3R) :
    star (realToComplexVec u) = realToComplexVec u := by
  ext i; simp

private lemma star_cross_vec3C (u v : Vec3C) :
    star (u ⨯₃ v) = star u ⨯₃ star v := by
  ext i; fin_cases i <;> simp [cross_apply]

private lemma conjTranspose_vecMulVec_real_right (u : Vec3C) (v : Vec3R) :
    (Matrix.vecMulVec u (realToComplexVec v))ᴴ =
      Matrix.vecMulVec (realToComplexVec v) (star u) := by
  rw [Matrix.conjTranspose_vecMulVec, star_realToComplexVec]

private lemma hermitianDot_eq_star_dotProduct (u v : Vec3C) :
    hermitianDot u v = star u ⬝ᵥ v := by
  simp [hermitianDot_def, dotProduct]

private lemma sum_ofReal_mul (u v : Vec3R) :
    (∑ k : Fin 3, (u k : ℂ) * (v k : ℂ)) = ((u ⬝ᵥ v : ℝ) : ℂ) := by
  simp [dotProduct]

/-- Electrodynamic spherical harmonic tensor
$F_{lm}(\theta, \varphi) = Y_{lm} \mathbf{e}_r \otimes \mathbf{e}_r + \mathbf{X}_{lm} \otimes
\mathbf{e}_\theta + (\mathbf{e}_r \times \mathbf{X}_{lm}) \otimes \mathbf{e}_\varphi$
(`main.tex` Eq. (12)). -/
noncomputable def electrodynamicHarmonic (l : ℕ) (m : ℤ) (θ φ : ℝ) : Mat3C :=
  scalarSphericalHarmonic l m θ φ • radialUnitProjector θ φ +
    Matrix.vecMulVec (vecSphericalHarmonic l m θ φ) (realToComplexVec (colatUnitTheta θ φ)) +
    Matrix.vecMulVec (realToComplexVec (colatUnitRadial θ φ) ⨯₃ vecSphericalHarmonic l m θ φ)
      (realToComplexVec (colatUnitPhi φ))

/-- Unfolding equation for `electrodynamicHarmonic`. -/
theorem electrodynamicHarmonic_def (l : ℕ) (m : ℤ) (θ φ : ℝ) :
    electrodynamicHarmonic l m θ φ =
      scalarSphericalHarmonic l m θ φ • radialUnitProjector θ φ +
        Matrix.vecMulVec (vecSphericalHarmonic l m θ φ) (realToComplexVec (colatUnitTheta θ φ)) +
        Matrix.vecMulVec (realToComplexVec (colatUnitRadial θ φ) ⨯₃ vecSphericalHarmonic l m θ φ)
          (realToComplexVec (colatUnitPhi φ)) := by rfl

/-- Action of `electrodynamicHarmonic` on a general vector $\mathbf{v} \in \mathbb{C}^3$. -/
theorem electrodynamicHarmonic_mulVec (l : ℕ) (m : ℤ) (θ φ : ℝ) (v : Vec3C) :
    electrodynamicHarmonic l m θ φ *ᵥ v =
      (scalarSphericalHarmonic l m θ φ * (realToComplexVec (colatUnitRadial θ φ) ⬝ᵥ v)) •
        realToComplexVec (colatUnitRadial θ φ) +
      (realToComplexVec (colatUnitTheta θ φ) ⬝ᵥ v) • vecSphericalHarmonic l m θ φ +
      (realToComplexVec (colatUnitPhi φ) ⬝ᵥ v) •
        (realToComplexVec (colatUnitRadial θ φ) ⨯₃ vecSphericalHarmonic l m θ φ) := by
  rw [electrodynamicHarmonic_def, radialUnitProjector_def, Matrix.add_mulVec, Matrix.add_mulVec,
    Matrix.smul_mulVec, vecMulVec_mulVec, vecMulVec_mulVec, vecMulVec_mulVec, smul_smul]

/-- Action of `electrodynamicHarmonic` on $\mathbf{e}_r$:
$F_{lm} \mathbf{e}_r = Y_{lm} \mathbf{e}_r$. -/
@[simp]
theorem electrodynamicHarmonic_mulVec_radial (l : ℕ) (m : ℤ) (θ φ : ℝ) :
    electrodynamicHarmonic l m θ φ *ᵥ realToComplexVec (colatUnitRadial θ φ) =
      scalarSphericalHarmonic l m θ φ • realToComplexVec (colatUnitRadial θ φ) := by
  rw [electrodynamicHarmonic_mulVec, realToComplexVec_dotProduct, realToComplexVec_dotProduct,
    realToComplexVec_dotProduct, colatUnitRadial_dot_self, colatUnitTheta_dot_colatUnitRadial,
    colatUnitPhi_dot_colatUnitRadial]
  simp

/-- Action of `electrodynamicHarmonic` on $\mathbf{e}_\theta$:
$F_{lm} \mathbf{e}_\theta = \mathbf{X}_{lm}$. -/
@[simp]
theorem electrodynamicHarmonic_mulVec_theta (l : ℕ) (m : ℤ) (θ φ : ℝ) :
    electrodynamicHarmonic l m θ φ *ᵥ realToComplexVec (colatUnitTheta θ φ) =
      vecSphericalHarmonic l m θ φ := by
  rw [electrodynamicHarmonic_mulVec, realToComplexVec_dotProduct, realToComplexVec_dotProduct,
    realToComplexVec_dotProduct, colatUnitRadial_dot_colatUnitTheta, colatUnitTheta_dot_self,
    colatUnitPhi_dot_colatUnitTheta]
  simp

/-- Action of `electrodynamicHarmonic` on $\mathbf{e}_\varphi$:
$F_{lm} \mathbf{e}_\varphi = \mathbf{e}_r \times \mathbf{X}_{lm}$. -/
theorem electrodynamicHarmonic_mulVec_phi (l : ℕ) (m : ℤ) (θ φ : ℝ) :
    electrodynamicHarmonic l m θ φ *ᵥ realToComplexVec (colatUnitPhi φ) =
      realToComplexVec (colatUnitRadial θ φ) ⨯₃ vecSphericalHarmonic l m θ φ := by
  rw [electrodynamicHarmonic_mulVec, realToComplexVec_dotProduct, realToComplexVec_dotProduct,
    realToComplexVec_dotProduct, colatUnitRadial_dot_colatUnitPhi, colatUnitTheta_dot_colatUnitPhi,
    colatUnitPhi_dot_self]
  simp

/-- `simp`-normal-form variant of `electrodynamicHarmonic_mulVec_phi` after
`colatUnitPhi_eq_unitTangentPhi`. -/
@[simp]
theorem electrodynamicHarmonic_mulVec_unitTangentPhi (l : ℕ) (m : ℤ) (θ φ : ℝ) :
    electrodynamicHarmonic l m θ φ *ᵥ realToComplexVec (unitTangentPhi φ) =
      realToComplexVec (colatUnitRadial θ φ) ⨯₃ vecSphericalHarmonic l m θ φ := by
  rw [← colatUnitPhi_eq_unitTangentPhi, electrodynamicHarmonic_mulVec_phi]

/-- At degree $l = 0$, $\mathbf{L}_{\mathrm{sph}} Y_{0m} = 0$ because $Y_{0m}$ is constant in both
$\theta$ and $\varphi$. -/
theorem angMomSpherical_scalarSphericalHarmonic_zero (m : ℤ) (θ φ : ℝ) :
    angMomSpherical (scalarSphericalHarmonic 0 m) θ φ = 0 := by
  have hconst : ∃ c : ℂ, ∀ t p : ℝ, scalarSphericalHarmonic 0 m t p = c := by
    by_cases hm : m = 0
    · subst hm
      refine ⟨((Real.sqrt ((2 * (0 : ℝ) + 1) / (4 * π)) : ℝ) : ℂ), fun t p ↦ ?_⟩
      rw [scalarSphericalHarmonic_def, SphericalHarmonic.sphericalHarmonic_zero_right]
      simp
    · refine ⟨0, fun t p ↦ ?_⟩
      rcases lt_or_gt_of_ne hm with hlt | hgt
      · rw [scalarSphericalHarmonic_def, SphericalHarmonic.sphericalHarmonic_eq_zero_of_lt
          (by omega : m < -((0 : ℕ) : ℤ))]
      · rw [scalarSphericalHarmonic_def, SphericalHarmonic.sphericalHarmonic_eq_zero_of_gt
          (by omega : ((0 : ℕ) : ℤ) < m)]
  obtain ⟨c, hc⟩ := hconst
  rw [angMomSpherical_def, show (fun t ↦ scalarSphericalHarmonic 0 m t φ) = fun _ ↦ c by
      ext t; exact hc t φ,
    show (fun p ↦ scalarSphericalHarmonic 0 m θ p) = fun _ ↦ c by
      ext p; exact hc θ p,
    deriv_const, deriv_const]
  simp

/-- At degree $l = 0$, the vector spherical harmonic vanishes: $\mathbf{X}_{0m} = 0$. -/
@[simp]
theorem vecSphericalHarmonic_zero (m : ℤ) (θ φ : ℝ) :
    vecSphericalHarmonic 0 m θ φ = 0 := by
  rw [vecSphericalHarmonic_def, angMomSpherical_scalarSphericalHarmonic_zero, smul_zero]

/-- At degree $l = 0$, $F_{0m} = Y_{0m} (\mathbf{e}_r \otimes \mathbf{e}_r)$ reduces to its
longitudinal part. -/
theorem electrodynamicHarmonic_zero (m : ℤ) (θ φ : ℝ) :
    electrodynamicHarmonic 0 m θ φ =
      scalarSphericalHarmonic 0 m θ φ • radialUnitProjector θ φ := by
  simp [electrodynamicHarmonic_def]

/-- At $(l, m) = (0, 0)$, $F_{00} = Y_{00} (\mathbf{e}_r \otimes \mathbf{e}_r)$. -/
theorem electrodynamicHarmonic_zero_zero (θ φ : ℝ) :
    electrodynamicHarmonic 0 0 θ φ =
      scalarSphericalHarmonic 0 0 θ φ • radialUnitProjector θ φ :=
  electrodynamicHarmonic_zero 0 θ φ

/-- Action of $F_{0m}$ on any vector $\mathbf{v} \in \mathbb{C}^3$:
$F_{0m} \mathbf{v} = Y_{0m} (\mathbf{e}_r \cdot \mathbf{v}) \mathbf{e}_r$. -/
theorem electrodynamicHarmonic_zero_mulVec (m : ℤ) (θ φ : ℝ) (v : Vec3C) :
    electrodynamicHarmonic 0 m θ φ *ᵥ v =
      (scalarSphericalHarmonic 0 m θ φ * (realToComplexVec (colatUnitRadial θ φ) ⬝ᵥ v)) •
        realToComplexVec (colatUnitRadial θ φ) := by
  simp [electrodynamicHarmonic_mulVec]

/-- $F_{0m} \mathbf{v} = 0$ whenever $\mathbf{v}$ is orthogonal to $\mathbf{e}_r$. -/
theorem electrodynamicHarmonic_zero_mulVec_of_ortho (m : ℤ) (θ φ : ℝ) {v : Vec3C}
    (hv : realToComplexVec (colatUnitRadial θ φ) ⬝ᵥ v = 0) :
    electrodynamicHarmonic 0 m θ φ *ᵥ v = 0 := by
  rw [electrodynamicHarmonic_zero_mulVec, hv, mul_zero, zero_smul]

/-- Bilinear orthogonality $(Y_{lm} \mathbf{e}_r) \cdot \mathbf{X}_{lm} = 0$ of the first two
left dyad vectors in Eq. (12). -/
theorem radial_smul_dot_vecSphericalHarmonic (l : ℕ) (m : ℤ) (θ φ : ℝ) :
    (scalarSphericalHarmonic l m θ φ • realToComplexVec (colatUnitRadial θ φ)) ⬝ᵥ
      vecSphericalHarmonic l m θ φ = 0 := by
  rw [smul_dotProduct, colatUnitRadial_dot_vecSphericalHarmonic, smul_zero]

/-- Bilinear orthogonality $(Y_{lm} \mathbf{e}_r) \cdot (\mathbf{e}_r \times \mathbf{X}_{lm}) = 0$
of the first and third left dyad vectors in Eq. (12). -/
theorem radial_smul_dot_cross_vecSphericalHarmonic (l : ℕ) (m : ℤ) (θ φ : ℝ) :
    (scalarSphericalHarmonic l m θ φ • realToComplexVec (colatUnitRadial θ φ)) ⬝ᵥ
      (realToComplexVec (colatUnitRadial θ φ) ⨯₃ vecSphericalHarmonic l m θ φ) = 0 := by
  rw [smul_dotProduct, dot_self_cross, smul_zero]

/-- Bilinear orthogonality $\mathbf{X}_{lm} \cdot (\mathbf{e}_r \times \mathbf{X}_{lm}) = 0$
of the second and third left dyad vectors in Eq. (12). -/
theorem vecSphericalHarmonic_dot_cross_self (l : ℕ) (m : ℤ) (θ φ : ℝ) :
    vecSphericalHarmonic l m θ φ ⬝ᵥ
      (realToComplexVec (colatUnitRadial θ φ) ⨯₃ vecSphericalHarmonic l m θ φ) = 0 :=
  dot_cross_self _ _

/-- Hermitian orthogonality $\langle Y_{lm} \mathbf{e}_r, \mathbf{X}_{lm} \rangle = 0$ of the first
two left dyad vectors in Eq. (12). -/
theorem hermitianDot_radial_smul_vecSphericalHarmonic (l : ℕ) (m : ℤ) (θ φ : ℝ) :
    hermitianDot (scalarSphericalHarmonic l m θ φ • realToComplexVec (colatUnitRadial θ φ))
      (vecSphericalHarmonic l m θ φ) = 0 := by
  rw [hermitianDot_smul_left, hermitianDot_colatUnitRadial_vecSphericalHarmonic, mul_zero]

/-- Hermitian orthogonality $\langle Y_{lm} \mathbf{e}_r, \mathbf{e}_r \times \mathbf{X}_{lm}
\rangle = 0$ of the first and third left dyad vectors in Eq. (12). -/
theorem hermitianDot_radial_smul_cross_vecSphericalHarmonic (l : ℕ) (m : ℤ) (θ φ : ℝ) :
    hermitianDot (scalarSphericalHarmonic l m θ φ • realToComplexVec (colatUnitRadial θ φ))
      (realToComplexVec (colatUnitRadial θ φ) ⨯₃ vecSphericalHarmonic l m θ φ) = 0 := by
  rw [hermitianDot_smul_left, hermitianDot_eq_star_dotProduct, star_realToComplexVec,
    dot_self_cross, mul_zero]

/-- Pointwise relation between $\langle \mathbf{X}_{lm}, \mathbf{e}_r \times \mathbf{X}_{lm}
\rangle$ and the skew-Hermitian cross coefficient in Eq. (13). -/
theorem hermitianDot_vecSphericalHarmonic_cross_eq (l : ℕ) (m : ℤ) (θ φ : ℝ) :
    hermitianDot (vecSphericalHarmonic l m θ φ)
        (realToComplexVec (colatUnitRadial θ φ) ⨯₃ vecSphericalHarmonic l m θ φ) =
      -(realToComplexVec (colatUnitRadial θ φ) ⬝ᵥ
        (star (vecSphericalHarmonic l m θ φ) ⨯₃ vecSphericalHarmonic l m θ φ)) := by
  rw [hermitianDot_eq_star_dotProduct]
  simp only [dotProduct, Fin.sum_univ_three, cross_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

/-- For zonal modes ($m = 0$), $\mathbf{X}_{l0}$ and $\mathbf{e}_r \times \mathbf{X}_{l0}$ are also
pointwise Hermitian-orthogonal: $\langle \mathbf{X}_{l0}, \mathbf{e}_r \times \mathbf{X}_{l0}
\rangle = 0$. -/
theorem hermitianDot_vecSphericalHarmonic_zero_cross (l : ℕ) (θ φ : ℝ) :
    hermitianDot (vecSphericalHarmonic l 0 θ φ)
      (realToComplexVec (colatUnitRadial θ φ) ⨯₃ vecSphericalHarmonic l 0 θ φ) = 0 := by
  have hdφ : deriv (fun p ↦ scalarSphericalHarmonic l 0 θ p) φ = 0 := by
    rw [show (fun p ↦ scalarSphericalHarmonic l 0 θ p) =
        fun p ↦ SphericalHarmonic.sphericalHarmonic l 0 p θ by
      ext p; exact scalarSphericalHarmonic_def l 0 θ p,
      SphericalHarmonic.deriv_sphericalHarmonic_theta]
    simp
  rw [vecSphericalHarmonic_def, angMomSpherical_def, hdφ, mul_zero, zero_smul, add_zero,
    smul_smul, map_smul, ← realToComplexVec_crossProduct, colatUnitRadial_cross_colatUnitPhi,
    realToComplexVec_neg, smul_neg, ← neg_smul, hermitianDot_smul_left, hermitianDot_smul_right,
    hermitianDot_eq_star_dotProduct, star_realToComplexVec, realToComplexVec_dotProduct,
    colatUnitPhi_dot_colatUnitTheta, Complex.ofReal_zero, mul_zero, mul_zero]

/-- Unitary/special-orthogonal frame matrix $U(\theta, \varphi) = (\mathbf{e}_r \mid
\mathbf{e}_\theta \mid \mathbf{e}_\varphi) \in \mathbb{C}^{3 \times 3}$ whose columns are the
spherical basis vectors. -/
noncomputable def sphericalFrameMat (θ φ : ℝ) : Mat3C :=
  Matrix.of fun i (j : Fin 3) ↦
    match j with
    | 0 => realToComplexVec (colatUnitRadial θ φ) i
    | 1 => realToComplexVec (colatUnitTheta θ φ) i
    | 2 => realToComplexVec (colatUnitPhi φ) i

/-- Unfolding equation for `sphericalFrameMat`. -/
theorem sphericalFrameMat_def (θ φ : ℝ) :
    sphericalFrameMat θ φ =
      Matrix.of fun i (j : Fin 3) ↦
        match j with
        | 0 => realToComplexVec (colatUnitRadial θ φ) i
        | 1 => realToComplexVec (colatUnitTheta θ φ) i
        | 2 => realToComplexVec (colatUnitPhi φ) i := by rfl

/-- Action of `sphericalFrameMat θ φ` on a spherical-component vector $(v_r, v_\theta, v_\varphi)$.
-/
theorem sphericalFrameMat_mulVec (θ φ : ℝ) (v : Vec3C) :
    sphericalFrameMat θ φ *ᵥ v =
      v 0 • realToComplexVec (colatUnitRadial θ φ) +
        v 1 • realToComplexVec (colatUnitTheta θ φ) +
        v 2 • realToComplexVec (colatUnitPhi φ) := by
  ext i
  simp [sphericalFrameMat_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three, mul_comm]

/-- Since the columns of `sphericalFrameMat` are real, its conjugate transpose equals its transpose.
-/
theorem conjTranspose_sphericalFrameMat_eq_transpose (θ φ : ℝ) :
    (sphericalFrameMat θ φ)ᴴ = (sphericalFrameMat θ φ)ᵀ := by
  ext i j
  fin_cases i <;> simp [sphericalFrameMat_def, Matrix.conjTranspose_apply]

/-- Orthonormality of the columns of `sphericalFrameMat`: $U(\theta, \varphi)^{\mathsf{H}}
U(\theta, \varphi) = \mathbf{1}$. -/
@[simp]
theorem conjTranspose_sphericalFrameMat_mul_self (θ φ : ℝ) :
    (sphericalFrameMat θ φ)ᴴ * sphericalFrameMat θ φ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, sphericalFrameMat_def, sum_ofReal_mul]

/-- Completeness of the columns of `sphericalFrameMat`: $U(\theta, \varphi)
U(\theta, \varphi)^{\mathsf{H}} = \mathbf{1}$. -/
@[simp]
theorem sphericalFrameMat_mul_conjTranspose_self (θ φ : ℝ) :
    sphericalFrameMat θ φ * (sphericalFrameMat θ φ)ᴴ = 1 :=
  mul_eq_one_comm.mpr (conjTranspose_sphericalFrameMat_mul_self θ φ)

/-- Right-handed orientation $\det U(\theta, \varphi) = 1$ of `sphericalFrameMat`. -/
@[simp]
theorem det_sphericalFrameMat (θ φ : ℝ) :
    (sphericalFrameMat θ φ).det = 1 := by
  rw [Matrix.det_fin_three]
  simp only [sphericalFrameMat_def, Matrix.of_apply, realToComplexVec_apply, colatUnitRadial_def,
    colatUnitTheta_def, colatUnitPhi_def, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Complex.ofReal_mul,
    Complex.ofReal_neg, Complex.ofReal_zero]
  have hθ : (Real.sin θ : ℂ) ^ 2 + (Real.cos θ : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.sin_sq_add_cos_sq θ
  have hφ : (Real.sin φ : ℂ) ^ 2 + (Real.cos φ : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.sin_sq_add_cos_sq φ
  linear_combination (Real.sin φ : ℂ) ^ 2 * hθ + (Real.cos φ : ℂ) ^ 2 * hθ + hφ

/-- Representation $U(\theta, \varphi)^{\mathsf{H}} M U(\theta, \varphi)$ of a Cartesian tensor
$M \in \mathbb{C}^{3 \times 3}$ in the spherical basis $(\mathbf{e}_r, \mathbf{e}_\theta,
\mathbf{e}_\varphi)$, rendering the spherical basis dyads angle-independent (`main.tex` lines
233–241). -/
noncomputable def inSphericalFrame (θ φ : ℝ) (M : Mat3C) : Mat3C :=
  (sphericalFrameMat θ φ)ᴴ * M * sphericalFrameMat θ φ

/-- Unfolding equation for `inSphericalFrame`. -/
theorem inSphericalFrame_def (θ φ : ℝ) (M : Mat3C) :
    inSphericalFrame θ φ M = (sphericalFrameMat θ φ)ᴴ * M * sphericalFrameMat θ φ := by rfl

/-- Electrodynamic spherical harmonic right-composed with the spherical frame matrix,
$F_{lm}^{\mathrm{sph}}(\theta, \varphi) = F_{lm}(\theta, \varphi) U(\theta, \varphi)$, mapping
spherical-component vectors $(v_r, v_\theta, v_\varphi)$ directly to 3D Cartesian vector fields. -/
noncomputable def electrodynamicHarmonicSpherical (l : ℕ) (m : ℤ) (θ φ : ℝ) : Mat3C :=
  electrodynamicHarmonic l m θ φ * sphericalFrameMat θ φ

/-- Unfolding equation for `electrodynamicHarmonicSpherical`. -/
theorem electrodynamicHarmonicSpherical_def (l : ℕ) (m : ℤ) (θ φ : ℝ) :
    electrodynamicHarmonicSpherical l m θ φ =
      electrodynamicHarmonic l m θ φ * sphericalFrameMat θ φ := by rfl

/-- Action of `electrodynamicHarmonicSpherical` on spherical components $(v_r, v_\theta, v_\varphi)$
yields $v_r Y_{lm} \mathbf{e}_r + v_\theta \mathbf{X}_{lm} + v_\varphi (\mathbf{e}_r \times
\mathbf{X}_{lm})$. -/
theorem electrodynamicHarmonicSpherical_mulVec (l : ℕ) (m : ℤ) (θ φ : ℝ) (v : Vec3C) :
    electrodynamicHarmonicSpherical l m θ φ *ᵥ v =
      v 0 • (scalarSphericalHarmonic l m θ φ • realToComplexVec (colatUnitRadial θ φ)) +
        v 1 • vecSphericalHarmonic l m θ φ +
        v 2 • (realToComplexVec (colatUnitRadial θ φ) ⨯₃ vecSphericalHarmonic l m θ φ) := by
  rw [electrodynamicHarmonicSpherical_def, ← Matrix.mulVec_mulVec, sphericalFrameMat_mulVec,
    Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
    Matrix.mulVec_smul, electrodynamicHarmonic_mulVec_radial, electrodynamicHarmonic_mulVec_theta,
    electrodynamicHarmonic_mulVec_phi]

/-- Homogeneous degree-zero three-dimensional extension of `electrodynamicHarmonicSpherical` to
$\mathbb{R}^3 \setminus \{0\}$, with columns $(Y_{lm}(\mathbf{x}) \hat{\mathbf{x}},\,
\mathbf{X}_{lm}(\mathbf{x}),\, \hat{\mathbf{x}} \times \mathbf{X}_{lm}(\mathbf{x}))$. -/
noncomputable def electrodynamicHarmonic3D (l : ℕ) (m : ℤ) (x : Vec3R) : Mat3C :=
  Matrix.of fun i (j : Fin 3) ↦
    match j with
    | 0 => (scalarHarmonic3D l m x • realToComplexVec (unitRadialNormal x)) i
    | 1 => vecHarmonic3D l m x i
    | 2 => (realToComplexVec (unitRadialNormal x) ⨯₃ vecHarmonic3D l m x) i

/-- Unfolding equation for `electrodynamicHarmonic3D`. -/
theorem electrodynamicHarmonic3D_def (l : ℕ) (m : ℤ) (x : Vec3R) :
    electrodynamicHarmonic3D l m x =
      Matrix.of fun i (j : Fin 3) ↦
        match j with
        | 0 => (scalarHarmonic3D l m x • realToComplexVec (unitRadialNormal x)) i
        | 1 => vecHarmonic3D l m x i
        | 2 => (realToComplexVec (unitRadialNormal x) ⨯₃ vecHarmonic3D l m x) i := by rfl

/-- Action of `electrodynamicHarmonic3D` on a spherical-component amplitude vector. -/
theorem electrodynamicHarmonic3D_mulVec (l : ℕ) (m : ℤ) (x : Vec3R) (v : Vec3C) :
    electrodynamicHarmonic3D l m x *ᵥ v =
      v 0 • (scalarHarmonic3D l m x • realToComplexVec (unitRadialNormal x)) +
        v 1 • vecHarmonic3D l m x +
        v 2 • (realToComplexVec (unitRadialNormal x) ⨯₃ vecHarmonic3D l m x) := by
  ext i
  simp [electrodynamicHarmonic3D_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three, mul_comm]

/-- Evaluation of `electrodynamicHarmonic3D` at $\mathbf{r}(r, \theta, \varphi)$ for $r > 0$ and
$\theta \in (0, \pi)$ recovers `electrodynamicHarmonicSpherical l m θ φ`. -/
theorem electrodynamicHarmonic3D_sphericalPt (l : ℕ) (m : ℤ) {r θ : ℝ} (hr : 0 < r)
    (hθ : θ ∈ Set.Ioo 0 π) (φ : ℝ) :
    electrodynamicHarmonic3D l m (sphericalPt r θ φ) =
      electrodynamicHarmonicSpherical l m θ φ := by
  ext i j
  have hcol : ∀ k : Fin 3,
      (electrodynamicHarmonic3D l m (sphericalPt r θ φ) *ᵥ Pi.single k 1) i =
        (electrodynamicHarmonicSpherical l m θ φ *ᵥ Pi.single k 1) i := fun k ↦ by
    rw [electrodynamicHarmonic3D_mulVec, electrodynamicHarmonicSpherical_mulVec,
      scalarHarmonic3D_sphericalPt l m hr (Set.Ioo_subset_Icc_self hθ) φ,
      unitRadialNormal_sphericalPt hr θ φ, vecHarmonic3D_sphericalPt l m hr hθ φ]
  have hL : (electrodynamicHarmonic3D l m (sphericalPt r θ φ) *ᵥ Pi.single j 1) i =
      electrodynamicHarmonic3D l m (sphericalPt r θ φ) i j := by
    fin_cases j <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hR : (electrodynamicHarmonicSpherical l m θ φ *ᵥ Pi.single j 1) i =
      electrodynamicHarmonicSpherical l m θ φ i j := by
    fin_cases j <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  rw [← hL, ← hR, hcol j]

end DefinitionAndFrame

/-! ### Section 2: Generalization $G_{lm}$, Hermitian Product, and Orthonormalization -/

section OrthonormalizationAndGeneralization

/-- Generalized electrodynamic spherical harmonic
$G_{lm}(\theta, \varphi) = Y_{lm} \mathbf{e}_r \otimes \mathbf{a} + \mathbf{X}_{lm} \otimes
\mathbf{b} + (\mathbf{e}_r \times \mathbf{X}_{lm}) \otimes \mathbf{c}$
(`main.tex` Eq. (23)). -/
noncomputable def generalizedElectrodynamicHarmonic (l : ℕ) (m : ℤ) (a b c : Vec3R)
    (θ φ : ℝ) : Mat3C :=
  scalarSphericalHarmonic l m θ φ •
      Matrix.vecMulVec (realToComplexVec (colatUnitRadial θ φ)) (realToComplexVec a) +
    Matrix.vecMulVec (vecSphericalHarmonic l m θ φ) (realToComplexVec b) +
    Matrix.vecMulVec (realToComplexVec (colatUnitRadial θ φ) ⨯₃ vecSphericalHarmonic l m θ φ)
      (realToComplexVec c)

/-- Unfolding equation for `generalizedElectrodynamicHarmonic`. -/
theorem generalizedElectrodynamicHarmonic_def (l : ℕ) (m : ℤ) (a b c : Vec3R) (θ φ : ℝ) :
    generalizedElectrodynamicHarmonic l m a b c θ φ =
      scalarSphericalHarmonic l m θ φ •
          Matrix.vecMulVec (realToComplexVec (colatUnitRadial θ φ)) (realToComplexVec a) +
        Matrix.vecMulVec (vecSphericalHarmonic l m θ φ) (realToComplexVec b) +
        Matrix.vecMulVec (realToComplexVec (colatUnitRadial θ φ) ⨯₃ vecSphericalHarmonic l m θ φ)
          (realToComplexVec c) := by rfl

/-- Specializing `generalizedElectrodynamicHarmonic` to $(\mathbf{e}_r, \mathbf{e}_\theta,
\mathbf{e}_\varphi)$ recovers `electrodynamicHarmonic`. -/
theorem generalizedElectrodynamicHarmonic_spherical (l : ℕ) (m : ℤ) (θ φ : ℝ) :
    generalizedElectrodynamicHarmonic l m (colatUnitRadial θ φ) (colatUnitTheta θ φ)
      (colatUnitPhi φ) θ φ = electrodynamicHarmonic l m θ φ := by
  rw [generalizedElectrodynamicHarmonic_def, electrodynamicHarmonic_def, radialUnitProjector_def]

/-- `electrodynamicHarmonicSpherical` coincides with `generalizedElectrodynamicHarmonic` on the
standard Cartesian triad $(\mathbf{e}_0, \mathbf{e}_1, \mathbf{e}_2)$. -/
theorem electrodynamicHarmonicSpherical_eq_generalized (l : ℕ) (m : ℤ) (θ φ : ℝ) :
    electrodynamicHarmonicSpherical l m θ φ =
      generalizedElectrodynamicHarmonic l m (stdBasisR 0) (stdBasisR 1) (stdBasisR 2) θ φ := by
  ext i j
  have hmul : ∀ k : Fin 3,
      (electrodynamicHarmonicSpherical l m θ φ *ᵥ realToComplexVec (stdBasisR k)) i =
        (generalizedElectrodynamicHarmonic l m (stdBasisR 0) (stdBasisR 1) (stdBasisR 2) θ φ *ᵥ
          realToComplexVec (stdBasisR k)) i := fun k ↦ by
    rw [electrodynamicHarmonicSpherical_mulVec, generalizedElectrodynamicHarmonic_def,
      Matrix.add_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, vecMulVec_mulVec, vecMulVec_mulVec,
      vecMulVec_mulVec, realToComplexVec_dotProduct, realToComplexVec_dotProduct,
      realToComplexVec_dotProduct]
    fin_cases k <;> simp [dotProduct, stdBasisR_apply]
  have hL : (electrodynamicHarmonicSpherical l m θ φ *ᵥ realToComplexVec (stdBasisR j)) i =
      electrodynamicHarmonicSpherical l m θ φ i j := by
    fin_cases j <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, stdBasisR_apply]
  have hR : (generalizedElectrodynamicHarmonic l m (stdBasisR 0) (stdBasisR 1) (stdBasisR 2) θ φ *ᵥ
      realToComplexVec (stdBasisR j)) i =
      generalizedElectrodynamicHarmonic l m (stdBasisR 0) (stdBasisR 1) (stdBasisR 2) θ φ i j := by
    fin_cases j <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, stdBasisR_apply]
  rw [← hL, ← hR, hmul j]

/-- Hermitian product $G_{l'm'}^+ G_{lm}$ for any right dyad vectors $\mathbf{a}, \mathbf{b},
\mathbf{c} \in \mathbb{R}^3$. -/
theorem conjTranspose_generalizedElectrodynamicHarmonic_mul (l l' : ℕ) (m m' : ℤ)
    (a b c : Vec3R) (θ φ : ℝ) :
    (generalizedElectrodynamicHarmonic l' m' a b c θ φ)ᴴ *
        generalizedElectrodynamicHarmonic l m a b c θ φ =
      (star (scalarSphericalHarmonic l' m' θ φ) * scalarSphericalHarmonic l m θ φ) •
        Matrix.vecMulVec (realToComplexVec a) (realToComplexVec a) +
      hermitianDot (vecSphericalHarmonic l' m' θ φ) (vecSphericalHarmonic l m θ φ) •
        (Matrix.vecMulVec (realToComplexVec b) (realToComplexVec b) +
          Matrix.vecMulVec (realToComplexVec c) (realToComplexVec c)) +
      (realToComplexVec (colatUnitRadial θ φ) ⬝ᵥ
        (star (vecSphericalHarmonic l' m' θ φ) ⨯₃ vecSphericalHarmonic l m θ φ)) •
        (Matrix.vecMulVec (realToComplexVec c) (realToComplexVec b) -
          Matrix.vecMulVec (realToComplexVec b) (realToComplexVec c)) := by
  rw [generalizedElectrodynamicHarmonic_def, generalizedElectrodynamicHarmonic_def,
    Matrix.conjTranspose_add, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
    conjTranspose_vecMulVec_real_right, conjTranspose_vecMulVec_real_right,
    conjTranspose_vecMulVec_real_right, star_realToComplexVec, star_cross_vec3C,
    star_realToComplexVec]
  set er := realToComplexVec (colatUnitRadial θ φ)
  set X' := vecSphericalHarmonic l' m' θ φ
  set X := vecSphericalHarmonic l m θ φ
  have her_unit : er ⬝ᵥ er = 1 := by
    rw [realToComplexVec_dotProduct, colatUnitRadial_dot_self, Complex.ofReal_one]
  have her_X : er ⬝ᵥ X = 0 := colatUnitRadial_dot_vecSphericalHarmonic l m θ φ
  have her_X' : star X' ⬝ᵥ er = 0 := by
    rw [← hermitianDot_eq_star_dotProduct, ← hermitianDot_conj_symm,
      hermitianDot_colatUnitRadial_vecSphericalHarmonic, star_zero]
  have her_cross : er ⬝ᵥ (er ⨯₃ X) = 0 := dot_self_cross er X
  have hcross_er : (er ⨯₃ star X') ⬝ᵥ er = 0 := by rw [dotProduct_comm, dot_self_cross]
  have hcross_cross : (er ⨯₃ star X') ⬝ᵥ (er ⨯₃ X) = hermitianDot X' X := by
    have h1 : (er ⨯₃ star X') ⬝ᵥ (er ⨯₃ X) = star X' ⬝ᵥ -(er ⨯₃ (er ⨯₃ X)) := by
      simp only [dotProduct, Fin.sum_univ_three, cross_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Pi.neg_apply]
      ring
    rw [h1, crossProduct_self_crossProduct_of_unit_of_ortho her_unit her_X, neg_neg,
      hermitianDot_eq_star_dotProduct]
  have hcyc1 : star X' ⬝ᵥ (er ⨯₃ X) = -(er ⬝ᵥ (star X' ⨯₃ X)) := by
    simp only [dotProduct, Fin.sum_univ_three, cross_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    ring
  have hcyc2 : (er ⨯₃ star X') ⬝ᵥ X = er ⬝ᵥ (star X' ⨯₃ X) := by
    simp only [dotProduct, Fin.sum_univ_three, cross_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    ring
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, vecMulVec_mul_vecMulVec]
  rw [her_unit, her_X', hcross_er, her_X, hcyc2, her_cross, hcyc1, hcross_cross,
    ← hermitianDot_eq_star_dotProduct]
  simp only [zero_smul, smul_zero, one_smul, smul_smul, neg_smul, smul_add, smul_sub, add_zero]
  rw [mul_comm (scalarSphericalHarmonic l m θ φ)]
  abel

/-- Hermitian product identity (`main.tex` Eq. (13)):
$F_{l'm'}^+ F_{lm} = Y_{l'm'}^* Y_{lm} (\mathbf{e}_r \otimes \mathbf{e}_r) +
\langle \mathbf{X}_{l'm'}, \mathbf{X}_{lm} \rangle I +
(\mathbf{e}_r \cdot (\mathbf{X}_{l'm'}^* \times \mathbf{X}_{lm})) \mathbf{e}_r^\times$. -/
theorem conjTranspose_electrodynamicHarmonic_mul (l l' : ℕ) (m m' : ℤ) (θ φ : ℝ) :
    (electrodynamicHarmonic l' m' θ φ)ᴴ * electrodynamicHarmonic l m θ φ =
      (star (scalarSphericalHarmonic l' m' θ φ) * scalarSphericalHarmonic l m θ φ) •
        radialUnitProjector θ φ +
      hermitianDot (vecSphericalHarmonic l' m' θ φ) (vecSphericalHarmonic l m θ φ) •
        tangentialUnitProjector θ φ +
      (realToComplexVec (colatUnitRadial θ φ) ⬝ᵥ
        (star (vecSphericalHarmonic l' m' θ φ) ⨯₃ vecSphericalHarmonic l m θ φ)) •
        crossProductMatrix ℂ (realToComplexVec (colatUnitRadial θ φ)) := by
  rw [← generalizedElectrodynamicHarmonic_spherical l' m' θ φ,
    ← generalizedElectrodynamicHarmonic_spherical l m θ φ,
    conjTranspose_generalizedElectrodynamicHarmonic_mul, radialUnitProjector_def,
    tangentialUnitProjector_eq_dyads, crossProductMatrix_colatUnitRadial_eq_dyads]

/-- Relation between `electrodynamicHarmonicSpherical` and `inSphericalFrame`:
$(F_{l'm'}^{\mathrm{sph}})^{\mathsf{H}} F_{lm}^{\mathrm{sph}} =
\mathrm{inSphericalFrame}\ \theta\ \varphi\ (F_{l'm'}^{\mathsf{H}} F_{lm})$. -/
theorem conjTranspose_electrodynamicHarmonicSpherical_mul (l l' : ℕ) (m m' : ℤ) (θ φ : ℝ) :
    (electrodynamicHarmonicSpherical l' m' θ φ)ᴴ * electrodynamicHarmonicSpherical l m θ φ =
      inSphericalFrame θ φ
        ((electrodynamicHarmonic l' m' θ φ)ᴴ * electrodynamicHarmonic l m θ φ) := by
  rw [electrodynamicHarmonicSpherical_def, electrodynamicHarmonicSpherical_def,
    Matrix.conjTranspose_mul, inSphericalFrame_def]
  simp only [Matrix.mul_assoc]

private lemma intervalIntegral_smul_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedSpace ℝ E] [CompleteSpace E] (a b : ℝ) (f : ℝ → ℂ) (v : E) :
    ∫ x in a..b, f x • v = (∫ x in a..b, f x) • v := by
  simp only [intervalIntegral]
  rw [_root_.integral_smul_const, _root_.integral_smul_const, sub_smul]

private lemma continuous_sphericalPt_uncurry :
    Continuous (fun p : ℝ × ℝ ↦ sphericalPt 1 p.1 p.2) := by
  rw [continuous_pi_iff]; intro i
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, sphericalPt_def, colatUnitRadial_def,
      Pi.smul_apply, smul_eq_mul, one_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  · exact (Real.continuous_sin.comp continuous_fst).mul (Real.continuous_cos.comp continuous_snd)
  · exact (Real.continuous_sin.comp continuous_fst).mul (Real.continuous_sin.comp continuous_snd)
  · exact Real.continuous_cos.comp continuous_fst

private lemma continuous_scalarHarmonic3D_sphericalPt (l : ℕ) (m : ℤ) :
    Continuous (fun p : ℝ × ℝ ↦ scalarHarmonic3D l m (sphericalPt 1 p.1 p.2)) :=
  continuous_iff_continuousAt.mpr fun p ↦ ContinuousAt.comp
    (g := scalarHarmonic3D l m) (f := fun q : ℝ × ℝ ↦ sphericalPt 1 q.1 q.2)
    (contDiffAt_scalarHarmonic3D l m (sphericalPt_ne_zero zero_lt_one p.1 p.2) 1).continuousAt
    continuous_sphericalPt_uncurry.continuousAt

private lemma continuous_vecHarmonic3D_sphericalPt (l : ℕ) (m : ℤ) :
    Continuous (fun p : ℝ × ℝ ↦ vecHarmonic3D l m (sphericalPt 1 p.1 p.2)) :=
  continuous_iff_continuousAt.mpr fun p ↦ ContinuousAt.comp
    (g := vecHarmonic3D l m) (f := fun q : ℝ × ℝ ↦ sphericalPt 1 q.1 q.2)
    (contDiffAt_vecHarmonic3D l m (sphericalPt_ne_zero zero_lt_one p.1 p.2) 1).continuousAt
    continuous_sphericalPt_uncurry.continuousAt

private lemma integral_harmonic_linComb {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedSpace ℝ E] [CompleteSpace E] {l l' : ℕ} {m m' : ℤ}
    (hl : 1 ≤ l) (hl' : 1 ≤ l') (hm : |m| ≤ (l : ℤ)) (hm' : |m'| ≤ (l' : ℤ)) (e₁ e₂ e₃ : E) :
    ∫ θ in (0 : ℝ)..π,
        (Real.sin θ : ℂ) •
          ∫ φ in (0 : ℝ)..(2 * π),
            ((star (scalarSphericalHarmonic l' m' θ φ) * scalarSphericalHarmonic l m θ φ) • e₁ +
              hermitianDot (vecSphericalHarmonic l' m' θ φ) (vecSphericalHarmonic l m θ φ) • e₂ +
              (realToComplexVec (colatUnitRadial θ φ) ⬝ᵥ
                (star (vecSphericalHarmonic l' m' θ φ) ⨯₃ vecSphericalHarmonic l m θ φ)) • e₃) =
      if (l', m') = (l, m) then e₁ + e₂ else 0 := by
  let f₁ : ℝ → ℝ → ℂ := fun θ φ ↦
    star (scalarSphericalHarmonic l' m' θ φ) * scalarSphericalHarmonic l m θ φ
  let f₂ : ℝ → ℝ → ℂ := fun θ φ ↦
    hermitianDot (vecSphericalHarmonic l' m' θ φ) (vecSphericalHarmonic l m θ φ)
  let f₃ : ℝ → ℝ → ℂ := fun θ φ ↦
    realToComplexVec (colatUnitRadial θ φ) ⬝ᵥ
      (star (vecSphericalHarmonic l' m' θ φ) ⨯₃ vecSphericalHarmonic l m θ φ)
  let f₁c : ℝ → ℝ → ℂ := fun θ φ ↦
    star (scalarHarmonic3D l' m' (sphericalPt 1 θ φ)) *
      scalarHarmonic3D l m (sphericalPt 1 θ φ)
  let f₂c : ℝ → ℝ → ℂ := fun θ φ ↦
    hermitianDot (vecHarmonic3D l' m' (sphericalPt 1 θ φ))
      (vecHarmonic3D l m (sphericalPt 1 θ φ))
  let f₃c : ℝ → ℝ → ℂ := fun θ φ ↦
    realToComplexVec (colatUnitRadial θ φ) ⬝ᵥ
      (star (vecHarmonic3D l' m' (sphericalPt 1 θ φ)) ⨯₃
        vecHarmonic3D l m (sphericalPt 1 θ φ))
  have hc1 : Continuous f₁c.uncurry :=
    (continuous_star.comp (continuous_scalarHarmonic3D_sphericalPt l' m')).mul
      (continuous_scalarHarmonic3D_sphericalPt l m)
  have hc2 : Continuous f₂c.uncurry := by
    change Continuous (fun p : ℝ × ℝ ↦ hermitianDot (vecHarmonic3D l' m' (sphericalPt 1 p.1 p.2))
      (vecHarmonic3D l m (sphericalPt 1 p.1 p.2)))
    simp only [hermitianDot_def, Fin.sum_univ_three]
    have hX' := continuous_vecHarmonic3D_sphericalPt l' m'
    have hX := continuous_vecHarmonic3D_sphericalPt l m
    fun_prop
  have hc3 : Continuous f₃c.uncurry := by
    have her : Continuous (fun p : ℝ × ℝ ↦ realToComplexVec (colatUnitRadial p.1 p.2)) := by
      rw [continuous_pi_iff]; intro i
      fin_cases i <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, realToComplexVec_apply,
          colatUnitRadial_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons, Complex.ofReal_mul] <;>
        fun_prop
    have hX' := continuous_vecHarmonic3D_sphericalPt l' m'
    have hX := continuous_vecHarmonic3D_sphericalPt l m
    change Continuous (fun p : ℝ × ℝ ↦ realToComplexVec (colatUnitRadial p.1 p.2) ⬝ᵥ
      (star (vecHarmonic3D l' m' (sphericalPt 1 p.1 p.2)) ⨯₃
        vecHarmonic3D l m (sphericalPt 1 p.1 p.2)))
    simp only [dotProduct, Fin.sum_univ_three, cross_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Pi.star_apply]
    fun_prop
  have heq1 : ∀ θ ∈ Set.Ioo (0 : ℝ) π, ∀ φ : ℝ, f₁c θ φ = f₁ θ φ := fun θ hθ φ ↦ by
    simp only [f₁c, f₁, scalarHarmonic3D_sphericalPt _ _ zero_lt_one (Set.Ioo_subset_Icc_self hθ) φ]
  have heq2 : ∀ θ ∈ Set.Ioo (0 : ℝ) π, ∀ φ : ℝ, f₂c θ φ = f₂ θ φ := fun θ hθ φ ↦ by
    simp only [f₂c, f₂, vecHarmonic3D_sphericalPt _ _ zero_lt_one hθ φ]
  have heq3 : ∀ θ ∈ Set.Ioo (0 : ℝ) π, ∀ φ : ℝ, f₃c θ φ = f₃ θ φ := fun θ hθ φ ↦ by
    simp only [f₃c, f₃, vecHarmonic3D_sphericalPt _ _ zero_lt_one hθ φ]
  have hcongr : (∫ θ in (0 : ℝ)..π, (Real.sin θ : ℂ) • ∫ φ in (0 : ℝ)..(2 * π),
        (f₁ θ φ • e₁ + f₂ θ φ • e₂ + f₃ θ φ • e₃)) =
      ∫ θ in (0 : ℝ)..π,
        (((∫ φ in (0 : ℝ)..(2 * π), f₁ θ φ) * (Real.sin θ : ℂ)) • e₁ +
          ((∫ φ in (0 : ℝ)..(2 * π), f₂ θ φ) * (Real.sin θ : ℂ)) • e₂ +
          ((∫ φ in (0 : ℝ)..(2 * π), f₃ θ φ) * (Real.sin θ : ℂ)) • e₃) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton π)] with θ hθπ hθu
    rw [Set.uIoc_of_le Real.pi_pos.le] at hθu
    have hθ : θ ∈ Set.Ioo (0 : ℝ) π := ⟨hθu.1, lt_of_le_of_ne hθu.2 hθπ⟩
    have hi1 : IntervalIntegrable (f₁ θ) volume 0 (2 * π) := by
      rw [← funext (heq1 θ hθ)]
      exact (hc1.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (f₂ θ) volume 0 (2 * π) := by
      rw [← funext (heq2 θ hθ)]
      exact (hc2.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
    have hi3 : IntervalIntegrable (f₃ θ) volume 0 (2 * π) := by
      rw [← funext (heq3 θ hθ)]
      exact (hc3.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
    rw [intervalIntegral.integral_add
        ((hi1.smul_continuousOn continuousOn_const).add (hi2.smul_continuousOn continuousOn_const))
        (hi3.smul_continuousOn continuousOn_const),
      intervalIntegral.integral_add
        (hi1.smul_continuousOn continuousOn_const) (hi2.smul_continuousOn continuousOn_const),
      intervalIntegral_smul_const, intervalIntegral_smul_const, intervalIntegral_smul_const,
      smul_add, smul_add, smul_smul, smul_smul, smul_smul]
    simp only [mul_comm (Real.sin θ : ℂ)]
  have hint_θ {g gc : ℝ → ℂ} (hc : Continuous gc)
      (heq : ∀ θ ∈ Set.Ioo (0 : ℝ) π, gc θ = g θ) : IntervalIntegrable g volume 0 π := by
    refine (hc.intervalIntegrable 0 π).congr_ae ?_
    change ∀ᵐ θ ∂volume.restrict (Set.uIoc 0 π), gc θ = g θ
    rw [Set.uIoc_of_le Real.pi_pos.le, ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton π)] with θ hθπ hθ
    exact heq θ ⟨hθ.1, lt_of_le_of_ne hθ.2 hθπ⟩
  have hsin_c : Continuous (fun θ : ℝ ↦ (Real.sin θ : ℂ)) :=
    Complex.continuous_ofReal.comp Real.continuous_sin
  have hg1 : IntervalIntegrable (fun θ ↦ (∫ φ in (0 : ℝ)..(2 * π), f₁ θ φ) * (Real.sin θ : ℂ))
      volume 0 π :=
    hint_θ ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        hc1 0 (2 * π)).mul hsin_c)
      fun θ hθ ↦ by dsimp; rw [funext (heq1 θ hθ)]
  have hg2 : IntervalIntegrable (fun θ ↦ (∫ φ in (0 : ℝ)..(2 * π), f₂ θ φ) * (Real.sin θ : ℂ))
      volume 0 π :=
    hint_θ ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        hc2 0 (2 * π)).mul hsin_c)
      fun θ hθ ↦ by dsimp; rw [funext (heq2 θ hθ)]
  have hg3 : IntervalIntegrable (fun θ ↦ (∫ φ in (0 : ℝ)..(2 * π), f₃ θ φ) * (Real.sin θ : ℂ))
      volume 0 π :=
    hint_θ ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        hc3 0 (2 * π)).mul hsin_c)
      fun θ hθ ↦ by dsimp; rw [funext (heq3 θ hθ)]
  change ∫ θ in (0 : ℝ)..π, (Real.sin θ : ℂ) • ∫ φ in (0 : ℝ)..(2 * π),
    (f₁ θ φ • e₁ + f₂ θ φ • e₂ + f₃ θ φ • e₃) = _
  rw [hcongr,
    intervalIntegral.integral_add
      ((hg1.smul_continuousOn continuousOn_const).add (hg2.smul_continuousOn continuousOn_const))
      (hg3.smul_continuousOn continuousOn_const),
    intervalIntegral.integral_add
      (hg1.smul_continuousOn continuousOn_const) (hg2.smul_continuousOn continuousOn_const),
    intervalIntegral_smul_const, intervalIntegral_smul_const, intervalIntegral_smul_const]
  have ho1 : (∫ θ in (0 : ℝ)..π, (∫ φ in (0 : ℝ)..(2 * π), f₁ θ φ) * (Real.sin θ : ℂ)) =
      if (l', m') = (l, m) then 1 else 0 := orthog_scalarSphericalHarmonic hm hm'
  have ho2 : (∫ θ in (0 : ℝ)..π, (∫ φ in (0 : ℝ)..(2 * π), f₂ θ φ) * (Real.sin θ : ℂ)) =
      if (l', m') = (l, m) then 1 else 0 := orthog_vecSphericalHarmonic hl hl' hm hm'
  have ho3 : (∫ θ in (0 : ℝ)..π, (∫ φ in (0 : ℝ)..(2 * π), f₃ θ φ) * (Real.sin θ : ℂ)) = 0 :=
    orthog_cross_vecSphericalHarmonic l l' m m'
  rw [ho1, ho2, ho3, zero_smul, add_zero, ← smul_add]
  by_cases hlm : (l', m') = (l, m) <;> simp [hlm]

private lemma orthonormal_triad_dyads_eq_one {a b c : Vec3R}
    (ha : a ⬝ᵥ a = 1) (hb : b ⬝ᵥ b = 1) (hc : c ⬝ᵥ c = 1)
    (hab : a ⬝ᵥ b = 0) (hac : a ⬝ᵥ c = 0) (hbc : b ⬝ᵥ c = 0) :
    Matrix.vecMulVec (realToComplexVec a) (realToComplexVec a) +
      Matrix.vecMulVec (realToComplexVec b) (realToComplexVec b) +
      Matrix.vecMulVec (realToComplexVec c) (realToComplexVec c) = 1 := by
  let Q : Mat3C := Matrix.of fun i (j : Fin 3) ↦
    match j with
    | 0 => realToComplexVec a i
    | 1 => realToComplexVec b i
    | 2 => realToComplexVec c i
  have hba : b ⬝ᵥ a = 0 := by rw [dotProduct_comm, hab]
  have hca : c ⬝ᵥ a = 0 := by rw [dotProduct_comm, hac]
  have hcb : c ⬝ᵥ b = 0 := by rw [dotProduct_comm, hbc]
  have hQTQ : Qᵀ * Q = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Q, sum_ofReal_mul, ha, hb, hc, hab, hac, hbc, hba, hca, hcb]
  rw [← mul_eq_one_comm.mpr hQTQ]
  ext i j
  simp [Q, Matrix.mul_apply, Fin.sum_univ_three, Matrix.vecMulVec_apply]

/-- Orthonormalization of the generalized electrodynamic spherical harmonic $G_{lm}$ (`main.tex`
Eq. (23), lines 330–337): for any constant orthonormal triad $\mathbf{a}, \mathbf{b},
\mathbf{c} \in \mathbb{R}^3$ and $l, l' \ge 1$, $|m| \le l$, $|m'| \le l'$,
$\int_0^\pi \sin\theta \left(\int_0^{2\pi} G_{l'm'}^+ G_{lm}\, \mathrm{d}\varphi\right)
\mathrm{d}\theta = \mathbf{1}\, \delta_{l'l} \delta_{m'm}$. -/
theorem orthog_generalizedElectrodynamicHarmonic {l l' : ℕ} {m m' : ℤ}
    (hl : 1 ≤ l) (hl' : 1 ≤ l') (hm : |m| ≤ (l : ℤ)) (hm' : |m'| ≤ (l' : ℤ))
    {a b c : Vec3R} (ha : a ⬝ᵥ a = 1) (hb : b ⬝ᵥ b = 1) (hc : c ⬝ᵥ c = 1)
    (hab : a ⬝ᵥ b = 0) (hac : a ⬝ᵥ c = 0) (hbc : b ⬝ᵥ c = 0) :
    ∫ θ in (0 : ℝ)..π,
        (Real.sin θ : ℂ) •
          ∫ φ in (0 : ℝ)..(2 * π),
            (generalizedElectrodynamicHarmonic l' m' a b c θ φ)ᴴ *
              generalizedElectrodynamicHarmonic l m a b c θ φ =
      if (l', m') = (l, m) then (1 : Mat3C) else 0 := by
  simp_rw [conjTranspose_generalizedElectrodynamicHarmonic_mul]
  rw [integral_harmonic_linComb hl hl' hm hm', ← add_assoc,
    orthonormal_triad_dyads_eq_one ha hb hc hab hac hbc]

/-- Orthonormalization of `electrodynamicHarmonicSpherical` over $[0, \pi] \times [0, 2\pi]$
with surface weight $\sin\theta$ (`main.tex` Eq. (14), repaired index $l'm'$). -/
theorem orthog_electrodynamicHarmonicSpherical {l l' : ℕ} {m m' : ℤ}
    (hl : 1 ≤ l) (hl' : 1 ≤ l') (hm : |m| ≤ (l : ℤ)) (hm' : |m'| ≤ (l' : ℤ)) :
    ∫ θ in (0 : ℝ)..π,
        (Real.sin θ : ℂ) •
          ∫ φ in (0 : ℝ)..(2 * π),
            (electrodynamicHarmonicSpherical l' m' θ φ)ᴴ *
              electrodynamicHarmonicSpherical l m θ φ =
      if (l', m') = (l, m) then (1 : Mat3C) else 0 := by
  simp_rw [electrodynamicHarmonicSpherical_eq_generalized]
  exact orthog_generalizedElectrodynamicHarmonic hl hl' hm hm'
    (by simp [dotProduct, stdBasisR_apply]) (by simp [dotProduct, stdBasisR_apply])
    (by simp [dotProduct, stdBasisR_apply]) (by simp [dotProduct, stdBasisR_apply])
    (by simp [dotProduct, stdBasisR_apply]) (by simp [dotProduct, stdBasisR_apply])

/-- Orthonormalization of $F_{l'm'}^+ F_{lm}$ expressed in the spherical frame (`main.tex`
Eq. (14), lines 229–239). -/
theorem orthog_inSphericalFrame_electrodynamicHarmonic {l l' : ℕ} {m m' : ℤ}
    (hl : 1 ≤ l) (hl' : 1 ≤ l') (hm : |m| ≤ (l : ℤ)) (hm' : |m'| ≤ (l' : ℤ)) :
    ∫ θ in (0 : ℝ)..π,
        (Real.sin θ : ℂ) •
          ∫ φ in (0 : ℝ)..(2 * π),
            inSphericalFrame θ φ
              ((electrodynamicHarmonic l' m' θ φ)ᴴ * electrodynamicHarmonic l m θ φ) =
      if (l', m') = (l, m) then (1 : Mat3C) else 0 := by
  simp_rw [← conjTranspose_electrodynamicHarmonicSpherical_mul]
  exact orthog_electrodynamicHarmonicSpherical hl hl' hm hm'

/-- Spherical-component vector projection identity for mode extraction (`main.tex` line 537):
integrating $(F_{l'm'}^{\mathrm{sph}})^{\mathsf{H}} (F_{lm}^{\mathrm{sph}} \mathbf{v})$ against
$\sin\theta$ singles out $\mathbf{v}\, \delta_{l'l} \delta_{m'm}$. -/
theorem orthog_electrodynamicHarmonicSpherical_mulVec {l l' : ℕ} {m m' : ℤ}
    (hl : 1 ≤ l) (hl' : 1 ≤ l') (hm : |m| ≤ (l : ℤ)) (hm' : |m'| ≤ (l' : ℤ)) (v : Vec3C) :
    ∫ θ in (0 : ℝ)..π,
        (Real.sin θ : ℂ) •
          ∫ φ in (0 : ℝ)..(2 * π),
            (electrodynamicHarmonicSpherical l' m' θ φ)ᴴ *ᵥ
              (electrodynamicHarmonicSpherical l m θ φ *ᵥ v) =
      if (l', m') = (l, m) then v else 0 := by
  simp_rw [Matrix.mulVec_mulVec, electrodynamicHarmonicSpherical_eq_generalized,
    conjTranspose_generalizedElectrodynamicHarmonic_mul, Matrix.add_mulVec, Matrix.smul_mulVec]
  rw [integral_harmonic_linComb hl hl' hm hm', ← Matrix.add_mulVec, ← add_assoc,
    orthonormal_triad_dyads_eq_one (by simp [dotProduct, stdBasisR_apply])
      (by simp [dotProduct, stdBasisR_apply]) (by simp [dotProduct, stdBasisR_apply])
      (by simp [dotProduct, stdBasisR_apply]) (by simp [dotProduct, stdBasisR_apply])
      (by simp [dotProduct, stdBasisR_apply]), Matrix.one_mulVec]

/-- Source erratum counterexample for literal Eq. (14) (`main.tex` line 229 in
`arXiv:0803.4093v1`): at $(l, m) = (1, 0)$ and $(l', m') = (1, 1)$, the unprimed diagonal integral
$\int_0^\pi \int_0^{2\pi} F_{10}^+ F_{10} \sin\theta\, \mathrm{d}\varphi\, \mathrm{d}\theta$ equals
$\mathbf{1}$, which differs from $\mathbf{1}\, \delta_{1,1} \delta_{1,0} = 0$. -/
theorem orthog_electrodynamicHarmonic_diag_ne_offDiag :
    (∫ θ in (0 : ℝ)..π,
        (Real.sin θ : ℂ) •
          ∫ φ in (0 : ℝ)..(2 * π),
            (electrodynamicHarmonicSpherical 1 0 θ φ)ᴴ *
              electrodynamicHarmonicSpherical 1 0 θ φ) ≠
      if ((1 : ℕ), (1 : ℤ)) = (1, 0) then (1 : Mat3C) else 0 := by
  rw [orthog_electrodynamicHarmonicSpherical le_rfl le_rfl (by norm_num) (by norm_num)]
  simp only [↓reduceIte, Prod.mk.injEq, true_and]
  intro h10
  have h00 := congr_fun (congr_fun h10 0) 0
  norm_num at h00

end OrthonormalizationAndGeneralization

/-! ### Section 3: Explicit Forms and Commutation Relations -/

section ExplicitFormAndCommutation

private lemma vec_dyad_combination_eq (θ φ : ℝ) (α β : ℂ) :
    let u := α • realToComplexVec (colatUnitPhi φ) + β • realToComplexVec (colatUnitTheta θ φ)
    Matrix.vecMulVec u (realToComplexVec (colatUnitTheta θ φ)) +
        Matrix.vecMulVec (realToComplexVec (colatUnitRadial θ φ) ⨯₃ u)
          (realToComplexVec (colatUnitPhi φ)) =
      β • tangentialUnitProjector θ φ +
        α • crossProductMatrix ℂ (realToComplexVec (colatUnitRadial θ φ)) := by
  intro u
  have hcross : realToComplexVec (colatUnitRadial θ φ) ⨯₃ u =
      (-α) • realToComplexVec (colatUnitTheta θ φ) +
        β • realToComplexVec (colatUnitPhi φ) := by
    dsimp [u]
    rw [map_add, map_smul, map_smul, ← realToComplexVec_crossProduct,
      ← realToComplexVec_crossProduct, colatUnitRadial_cross_colatUnitPhi,
      colatUnitRadial_cross_colatUnitTheta, realToComplexVec_neg, smul_neg, neg_smul]
  rw [hcross, tangentialUnitProjector_eq_dyads, crossProductMatrix_colatUnitRadial_eq_dyads]
  dsimp [u]
  ext i j
  simp [Matrix.vecMulVec_apply]
  ring

/-- Unconditional decomposition of $F_{lm}(\theta, \varphi)$ as a linear combination of the three
basic spherical tensors $\mathbf{e}_r \otimes \mathbf{e}_r$, $I$, and $\mathbf{e}_r^\times$. -/
theorem electrodynamicHarmonic_eq_basic_tensors (l : ℕ) (m : ℤ) (θ φ : ℝ) :
    electrodynamicHarmonic l m θ φ =
      scalarSphericalHarmonic l m θ φ • radialUnitProjector θ φ +
      (((Real.sqrt ((l : ℝ) * ((l : ℝ) + 1)) : ℝ) : ℂ)⁻¹ *
          (Complex.I * (Real.sin θ : ℂ)⁻¹ *
            deriv (fun p ↦ scalarSphericalHarmonic l m θ p) φ)) •
        tangentialUnitProjector θ φ +
      (((Real.sqrt ((l : ℝ) * ((l : ℝ) + 1)) : ℝ) : ℂ)⁻¹ *
          (-Complex.I * deriv (fun t ↦ scalarSphericalHarmonic l m t φ) θ)) •
        crossProductMatrix ℂ (realToComplexVec (colatUnitRadial θ φ)) := by
  have hX : vecSphericalHarmonic l m θ φ =
      (((Real.sqrt ((l : ℝ) * ((l : ℝ) + 1)) : ℝ) : ℂ)⁻¹ *
          (-Complex.I * deriv (fun t ↦ scalarSphericalHarmonic l m t φ) θ)) •
        realToComplexVec (colatUnitPhi φ) +
      (((Real.sqrt ((l : ℝ) * ((l : ℝ) + 1)) : ℝ) : ℂ)⁻¹ *
          (Complex.I * (Real.sin θ : ℂ)⁻¹ *
            deriv (fun p ↦ scalarSphericalHarmonic l m θ p) φ)) •
        realToComplexVec (colatUnitTheta θ φ) := by
    rw [vecSphericalHarmonic_def, angMomSpherical_def, smul_add, smul_smul, smul_smul]
  rw [electrodynamicHarmonic_def, add_assoc, hX, vec_dyad_combination_eq, ← add_assoc]

/-- Explicit angle-derivative formula for `electrodynamicHarmonic` (`main.tex` Eq. (16)) for
$l \ge 1$ and $\sin\theta \ne 0$. -/
theorem electrodynamicHarmonic_eq_deriv {l : ℕ} (hl : 1 ≤ l) (m : ℤ) {θ : ℝ}
    (hsin : Real.sin θ ≠ 0) (φ : ℝ) :
    electrodynamicHarmonic l m θ φ =
      scalarSphericalHarmonic l m θ φ • radialUnitProjector θ φ +
      (Complex.I / ((Real.sin θ : ℂ) * ((Real.sqrt ((l : ℝ) * ((l : ℝ) + 1)) : ℝ) : ℂ))) •
        (deriv (fun p ↦ scalarSphericalHarmonic l m θ p) φ • tangentialUnitProjector θ φ -
          ((Real.sin θ : ℂ) * deriv (fun t ↦ scalarSphericalHarmonic l m t φ) θ) •
            crossProductMatrix ℂ (realToComplexVec (colatUnitRadial θ φ))) := by
  have hsC : (Real.sin θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin
  have hlC : ((Real.sqrt ((l : ℝ) * ((l : ℝ) + 1)) : ℝ) : ℂ) ≠ 0 := by
    refine Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ?_).ne'
    have : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
    positivity
  rw [electrodynamicHarmonic_eq_basic_tensors]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  field_simp [hsC, hlC]
  ring

/-- Explicit ladder-operator formula for `electrodynamicHarmonic` (`main.tex` Eq. (18)) for
$l \ge 1$, $r > 0$, and $\theta \in (0, \pi)$, using
$L_\pm = L_x \pm \mathrm{i} L_y$. -/
theorem electrodynamicHarmonic_eq_ladder {l : ℕ} (hl : 1 ≤ l) (m : ℤ) {r θ : ℝ}
    (hr : 0 < r) (hθ : θ ∈ Set.Ioo 0 π) (φ : ℝ) :
    electrodynamicHarmonic l m θ φ =
      scalarSphericalHarmonic l m θ φ • radialUnitProjector θ φ -
      (1 / ((Real.sin θ : ℂ) * ((Real.sqrt ((l : ℝ) * ((l : ℝ) + 1)) : ℝ) : ℂ))) •
        (orbitalAngMomComp 2 (scalarHarmonic3D l m) (sphericalPt r θ φ) •
          tangentialUnitProjector θ φ +
        (Complex.I * (Real.sin θ : ℂ) / 2 *
          (Complex.exp (-Complex.I * (φ : ℂ)) *
              angMomPlus (scalarHarmonic3D l m) (sphericalPt r θ φ) -
            Complex.exp (Complex.I * (φ : ℂ)) *
              angMomMinus (scalarHarmonic3D l m) (sphericalPt r θ φ))) •
          crossProductMatrix ℂ (realToComplexVec (colatUnitRadial θ φ))) := by
  have hsin : Real.sin θ ≠ 0 := (Real.sin_pos_of_mem_Ioo hθ).ne'
  have hsC : (Real.sin θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin
  have hlC : ((Real.sqrt ((l : ℝ) * ((l : ℝ) + 1)) : ℝ) : ℂ) ≠ 0 := by
    refine Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ?_).ne'
    have : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
    positivity
  have hdiff := differentiableAt_scalarHarmonic3D l m (sphericalPt_ne_zero hr θ φ)
  have hdφ : deriv (fun p ↦ scalarSphericalHarmonic l m θ p) φ =
      Complex.I * orbitalAngMomComp 2 (scalarHarmonic3D l m) (sphericalPt r θ φ) := by
    rw [show (fun p ↦ scalarSphericalHarmonic l m θ p) =
        fun p ↦ scalarHarmonic3D l m (sphericalPt r θ p) by
      ext p; exact (scalarHarmonic3D_sphericalPt l m hr (Set.Ioo_subset_Icc_self hθ) p).symm,
      deriv_phi_eq_I_mul_orbitalAngMomZ hdiff]
  have hdθ : deriv (fun t ↦ scalarSphericalHarmonic l m t φ) θ =
      (1 / 2 : ℂ) * (Complex.exp (-Complex.I * (φ : ℂ)) *
          angMomPlus (scalarHarmonic3D l m) (sphericalPt r θ φ) -
        Complex.exp (Complex.I * (φ : ℂ)) *
          angMomMinus (scalarHarmonic3D l m) (sphericalPt r θ φ)) := by
    have hev : (fun t ↦ scalarSphericalHarmonic l m t φ) =ᶠ[𝓝 θ]
        fun t ↦ scalarHarmonic3D l m (sphericalPt r t φ) := by
      filter_upwards [Ioo_mem_nhds hθ.1 hθ.2] with t ht
        using (scalarHarmonic3D_sphericalPt l m hr (Set.Ioo_subset_Icc_self ht) φ).symm
    rw [hev.deriv_eq, deriv_theta_eq_half_ladder hdiff]
  rw [electrodynamicHarmonic_eq_deriv hl m hsin φ, hdφ, hdθ]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  field_simp [hsC, hlC]
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- Operator-free explicit formula for `electrodynamicHarmonic` purely in terms of scalar spherical
harmonics $Y_{lm}, Y_{l,m+1}, Y_{l,m-1}$ and the tensors $\mathbf{e}_r \otimes \mathbf{e}_r$, $I$,
and $\mathbf{e}_r^\times$ (`main.tex` lines 284–287). -/
theorem electrodynamicHarmonic_eq_scalarHarmonics {l : ℕ} (hl : 1 ≤ l) (m : ℤ) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo 0 π) (φ : ℝ) :
    electrodynamicHarmonic l m θ φ =
      scalarSphericalHarmonic l m θ φ • radialUnitProjector θ φ -
      (1 / ((Real.sin θ : ℂ) * ((Real.sqrt ((l : ℝ) * ((l : ℝ) + 1)) : ℝ) : ℂ))) •
        (((m : ℂ) * scalarSphericalHarmonic l m θ φ) • tangentialUnitProjector θ φ +
          (Complex.I * (Real.sin θ : ℂ) / 2 *
            (Complex.exp (-Complex.I * (φ : ℂ)) *
                (((Real.sqrt (((l : ℝ) - (m : ℝ)) * ((l : ℝ) + (m : ℝ) + 1)) : ℝ) : ℂ) *
                  scalarSphericalHarmonic l (m + 1) θ φ) -
              Complex.exp (Complex.I * (φ : ℂ)) *
                (((Real.sqrt (((l : ℝ) + (m : ℝ)) * ((l : ℝ) - (m : ℝ) + 1)) : ℝ) : ℂ) *
                  scalarSphericalHarmonic l (m - 1) θ φ))) •
            crossProductMatrix ℂ (realToComplexVec (colatUnitRadial θ φ))) := by
  rw [electrodynamicHarmonic_eq_ladder hl m zero_lt_one hθ φ,
    orbitalAngMomZ_scalarHarmonic3D l m (sphericalPt_ne_zero zero_lt_one θ φ),
    scalarHarmonic3D_sphericalPt l m zero_lt_one (Set.Ioo_subset_Icc_self hθ) φ,
    angMomPlus_scalarHarmonic3D l m zero_lt_one hθ φ,
    angMomMinus_scalarHarmonic3D l m zero_lt_one hθ φ]

private lemma radialUnitProjector_mul_self (θ φ : ℝ) :
    radialUnitProjector θ φ * radialUnitProjector θ φ = radialUnitProjector θ φ := by
  rw [radialUnitProjector_def, vecMulVec_mul_vecMulVec, realToComplexVec_dotProduct,
    colatUnitRadial_dot_self, Complex.ofReal_one, one_smul]

private lemma radialUnitProjector_mul_tangentialUnitProjector (θ φ : ℝ) :
    radialUnitProjector θ φ * tangentialUnitProjector θ φ = 0 := by
  rw [tangentialUnitProjector_def, mul_sub, mul_one, radialUnitProjector_mul_self, sub_self]

private lemma tangentialUnitProjector_mul_radialUnitProjector (θ φ : ℝ) :
    tangentialUnitProjector θ φ * radialUnitProjector θ φ = 0 := by
  rw [tangentialUnitProjector_def, sub_mul, one_mul, radialUnitProjector_mul_self, sub_self]

private lemma radialUnitProjector_mul_cross_radial (θ φ : ℝ) :
    radialUnitProjector θ φ * crossProductMatrix ℂ (realToComplexVec (colatUnitRadial θ φ)) =
      0 := by
  rw [radialUnitProjector_def, crossProductMatrix_colatUnitRadial_eq_dyads, mul_sub,
    vecMulVec_mul_vecMulVec, vecMulVec_mul_vecMulVec, realToComplexVec_dotProduct,
    realToComplexVec_dotProduct, colatUnitRadial_dot_colatUnitPhi,
    colatUnitRadial_dot_colatUnitTheta]
  simp

private lemma cross_radial_mul_radialUnitProjector (θ φ : ℝ) :
    crossProductMatrix ℂ (realToComplexVec (colatUnitRadial θ φ)) * radialUnitProjector θ φ =
      0 := by
  rw [radialUnitProjector_def, crossProductMatrix_colatUnitRadial_eq_dyads, sub_mul,
    vecMulVec_mul_vecMulVec, vecMulVec_mul_vecMulVec, realToComplexVec_dotProduct,
    realToComplexVec_dotProduct, colatUnitTheta_dot_colatUnitRadial,
    colatUnitPhi_dot_colatUnitRadial]
  simp

private lemma tangentialUnitProjector_comm_cross_radial (θ φ : ℝ) :
    tangentialUnitProjector θ φ * crossProductMatrix ℂ (realToComplexVec (colatUnitRadial θ φ)) =
      crossProductMatrix ℂ (realToComplexVec (colatUnitRadial θ φ)) *
        tangentialUnitProjector θ φ := by
  rw [tangentialUnitProjector_def, sub_mul, one_mul, mul_sub, mul_one,
    radialUnitProjector_mul_cross_radial, cross_radial_mul_radialUnitProjector]

/-- Commutation $[F_{lm}, \mathbf{e}_r \otimes \mathbf{e}_r] = 0$ (`main.tex` lines 288–290). -/
theorem electrodynamicHarmonic_comm_radialUnitProjector (l : ℕ) (m : ℤ) (θ φ : ℝ) :
    electrodynamicHarmonic l m θ φ * radialUnitProjector θ φ =
      radialUnitProjector θ φ * electrodynamicHarmonic l m θ φ := by
  rw [electrodynamicHarmonic_eq_basic_tensors]
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
    tangentialUnitProjector_mul_radialUnitProjector,
    radialUnitProjector_mul_tangentialUnitProjector, cross_radial_mul_radialUnitProjector,
    radialUnitProjector_mul_cross_radial, smul_zero, add_zero]

/-- Commutation $[F_{lm}, I] = 0$ (`main.tex` lines 288–290). -/
theorem electrodynamicHarmonic_comm_tangentialUnitProjector (l : ℕ) (m : ℤ) (θ φ : ℝ) :
    electrodynamicHarmonic l m θ φ * tangentialUnitProjector θ φ =
      tangentialUnitProjector θ φ * electrodynamicHarmonic l m θ φ := by
  rw [electrodynamicHarmonic_eq_basic_tensors]
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
    radialUnitProjector_mul_tangentialUnitProjector,
    tangentialUnitProjector_mul_radialUnitProjector, tangentialUnitProjector_comm_cross_radial,
    smul_zero, zero_add]

/-- Commutation $[F_{lm}, \mathbf{e}_r^\times] = 0$ (`main.tex` lines 288–290 and 391). -/
theorem electrodynamicHarmonic_comm_crossProductMatrix_radial (l : ℕ) (m : ℤ) (θ φ : ℝ) :
    electrodynamicHarmonic l m θ φ *
        crossProductMatrix ℂ (realToComplexVec (colatUnitRadial θ φ)) =
      crossProductMatrix ℂ (realToComplexVec (colatUnitRadial θ φ)) *
        electrodynamicHarmonic l m θ φ := by
  rw [electrodynamicHarmonic_eq_basic_tensors]
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
    radialUnitProjector_mul_cross_radial, cross_radial_mul_radialUnitProjector,
    tangentialUnitProjector_comm_cross_radial, smul_zero, zero_add]

end ExplicitFormAndCommutation

/-! ### Section 4: Tensor Invariants and Generalized Invariants -/

section Invariants

private lemma colatUnitPhi_dot_cross_radial (θ φ : ℝ) (u : Vec3C) :
    (realToComplexVec (colatUnitRadial θ φ) ⨯₃ u) ⬝ᵥ realToComplexVec (colatUnitPhi φ) =
      realToComplexVec (colatUnitTheta θ φ) ⬝ᵥ u := by
  have hcyc : (realToComplexVec (colatUnitRadial θ φ) ⨯₃ u) ⬝ᵥ realToComplexVec (colatUnitPhi φ) =
      (realToComplexVec (colatUnitPhi φ) ⨯₃ realToComplexVec (colatUnitRadial θ φ)) ⬝ᵥ u := by
    simp only [dotProduct, Fin.sum_univ_three, cross_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    ring
  rw [hcyc, ← realToComplexVec_crossProduct, colatUnitPhi_cross_colatUnitRadial]

private lemma frame_conj_block (θ φ : ℝ) (y β α : ℂ) :
    sphericalFrameMat θ φ * Matrix.of (![![y, 0, 0], ![0, β, -α], ![0, α, β]]) *
        (sphericalFrameMat θ φ)ᵀ =
      y • radialUnitProjector θ φ + β • tangentialUnitProjector θ φ +
        α • crossProductMatrix ℂ (realToComplexVec (colatUnitRadial θ φ)) := by
  ext i j
  simp [sphericalFrameMat_def, radialUnitProjector_def, tangentialUnitProjector_eq_dyads,
    crossProductMatrix_colatUnitRadial_eq_dyads, Matrix.mul_apply, Fin.sum_univ_three,
    Matrix.vecMulVec_apply]
  ring

private lemma electrodynamicHarmonic_eq_frame_conj (l : ℕ) (m : ℤ) (θ φ : ℝ) :
    let β := realToComplexVec (colatUnitTheta θ φ) ⬝ᵥ vecSphericalHarmonic l m θ φ
    let α := realToComplexVec (colatUnitPhi φ) ⬝ᵥ vecSphericalHarmonic l m θ φ
    electrodynamicHarmonic l m θ φ =
      sphericalFrameMat θ φ *
        Matrix.of (![![scalarSphericalHarmonic l m θ φ, 0, 0], ![0, β, -α], ![0, α, β]]) *
        (sphericalFrameMat θ φ)ᵀ := by
  intro β α
  have hX : vecSphericalHarmonic l m θ φ =
      α • realToComplexVec (colatUnitPhi φ) + β • realToComplexVec (colatUnitTheta θ φ) := by
    have h1 := congr_arg (fun M : Mat3C ↦ M *ᵥ vecSphericalHarmonic l m θ φ)
      (radial_add_theta_add_phi_dyads θ φ)
    rw [Matrix.one_mulVec, Matrix.add_mulVec, Matrix.add_mulVec, vecMulVec_mulVec,
      vecMulVec_mulVec, vecMulVec_mulVec, colatUnitRadial_dot_vecSphericalHarmonic, zero_smul,
      zero_add, add_comm] at h1
    exact h1.symm
  rw [frame_conj_block, electrodynamicHarmonic_def, add_assoc]
  conv_lhs => arg 2; rw [hX]
  rw [vec_dyad_combination_eq, ← add_assoc]

private lemma vecSphericalHarmonic_dot_self_eq (l : ℕ) (m : ℤ) (θ φ : ℝ) :
    vecSphericalHarmonic l m θ φ ⬝ᵥ vecSphericalHarmonic l m θ φ =
      (realToComplexVec (colatUnitTheta θ φ) ⬝ᵥ vecSphericalHarmonic l m θ φ) ^ 2 +
        (realToComplexVec (colatUnitPhi φ) ⬝ᵥ vecSphericalHarmonic l m θ φ) ^ 2 := by
  set X := vecSphericalHarmonic l m θ φ
  have hexp : X = (realToComplexVec (colatUnitTheta θ φ) ⬝ᵥ X) •
        realToComplexVec (colatUnitTheta θ φ) +
      (realToComplexVec (colatUnitPhi φ) ⬝ᵥ X) • realToComplexVec (colatUnitPhi φ) := by
    have h1 := congr_arg (fun M : Mat3C ↦ M *ᵥ X) (radial_add_theta_add_phi_dyads θ φ)
    rw [Matrix.one_mulVec, Matrix.add_mulVec, Matrix.add_mulVec, vecMulVec_mulVec,
      vecMulVec_mulVec, vecMulVec_mulVec, colatUnitRadial_dot_vecSphericalHarmonic, zero_smul,
      zero_add] at h1
    exact h1.symm
  conv_lhs => rw [hexp]
  simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
    realToComplexVec_dotProduct, colatUnitTheta_dot_self, colatUnitPhi_dot_self,
    colatUnitTheta_dot_colatUnitPhi, colatUnitPhi_dot_colatUnitTheta, Complex.ofReal_one,
    Complex.ofReal_zero, smul_eq_mul, mul_one, mul_zero, add_zero, zero_add]
  ring

/-- First invariant: trace of the electrodynamic spherical harmonic (`main.tex` Eq. (19)),
$\mathrm{tr}(F_{lm}) = Y_{lm} + 2 (\mathbf{e}_\theta \cdot
\mathbf{X}_{lm})$. -/
theorem trace_electrodynamicHarmonic (l : ℕ) (m : ℤ) (θ φ : ℝ) :
    Matrix.trace (electrodynamicHarmonic l m θ φ) =
      scalarSphericalHarmonic l m θ φ +
        2 * (realToComplexVec (colatUnitTheta θ φ) ⬝ᵥ vecSphericalHarmonic l m θ φ) := by
  rw [electrodynamicHarmonic_def, radialUnitProjector_def, Matrix.trace_add, Matrix.trace_add,
    Matrix.trace_smul, Matrix.trace_vecMulVec, Matrix.trace_vecMulVec, Matrix.trace_vecMulVec,
    realToComplexVec_dotProduct, colatUnitRadial_dot_self, Complex.ofReal_one, smul_eq_mul,
    mul_one, dotProduct_comm (vecSphericalHarmonic l m θ φ), colatUnitPhi_dot_cross_radial]
  ring

/-- Second invariant: determinant of the electrodynamic spherical harmonic (`main.tex` Eq. (20)),
$\det(F_{lm}) = Y_{lm} (\mathbf{X}_{lm} \cdot \mathbf{X}_{lm})$. -/
theorem det_electrodynamicHarmonic (l : ℕ) (m : ℤ) (θ φ : ℝ) :
    (electrodynamicHarmonic l m θ φ).det =
      scalarSphericalHarmonic l m θ φ *
        (vecSphericalHarmonic l m θ φ ⬝ᵥ vecSphericalHarmonic l m θ φ) := by
  rw [electrodynamicHarmonic_eq_frame_conj, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
    det_sphericalFrameMat, one_mul, mul_one, Matrix.det_fin_three, vecSphericalHarmonic_dot_self_eq]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  ring

/-- Classical adjugate tensor $\overline{F}_{lm}$ (`main.tex` Eq. (21)):
$\overline{F}_{lm} = (\mathbf{X}_{lm} \cdot \mathbf{X}_{lm}) (\mathbf{e}_r \otimes \mathbf{e}_r) +
Y_{lm} (\mathbf{e}_\theta \otimes \mathbf{X}_{lm}) +
Y_{lm} (\mathbf{e}_\varphi \otimes (\mathbf{e}_r \times \mathbf{X}_{lm}))$. -/
theorem adjugate_electrodynamicHarmonic (l : ℕ) (m : ℤ) (θ φ : ℝ) :
    (electrodynamicHarmonic l m θ φ).adjugate =
      (vecSphericalHarmonic l m θ φ ⬝ᵥ vecSphericalHarmonic l m θ φ) • radialUnitProjector θ φ +
        scalarSphericalHarmonic l m θ φ •
          Matrix.vecMulVec (realToComplexVec (colatUnitTheta θ φ)) (vecSphericalHarmonic l m θ φ) +
        scalarSphericalHarmonic l m θ φ •
          Matrix.vecMulVec (realToComplexVec (colatUnitPhi φ))
            (realToComplexVec (colatUnitRadial θ φ) ⨯₃ vecSphericalHarmonic l m θ φ) := by
  set U := sphericalFrameMat θ φ
  set y := scalarSphericalHarmonic l m θ φ
  set β := realToComplexVec (colatUnitTheta θ φ) ⬝ᵥ vecSphericalHarmonic l m θ φ
  set α := realToComplexVec (colatUnitPhi φ) ⬝ᵥ vecSphericalHarmonic l m θ φ
  have hUTU : Uᵀ * U = 1 := by
    rw [← conjTranspose_sphericalFrameMat_eq_transpose, conjTranspose_sphericalFrameMat_mul_self]
  have hadjU : U.adjugate = Uᵀ := by
    have h1 := Matrix.mul_adjugate U
    rw [det_sphericalFrameMat, one_smul] at h1
    calc U.adjugate = (Uᵀ * U) * U.adjugate := by rw [hUTU, one_mul]
      _ = Uᵀ * (U * U.adjugate) := by rw [Matrix.mul_assoc]
      _ = Uᵀ := by rw [h1, mul_one]
  have hadjUT : (Uᵀ).adjugate = U := by
    rw [← Matrix.adjugate_transpose, hadjU, Matrix.transpose_transpose]
  let B : Mat3C := Matrix.of (![![y, 0, 0], ![0, β, -α], ![0, α, β]])
  have hB_adj :
      B.adjugate =
        Matrix.of (![![β ^ 2 + α ^ 2, 0, 0], ![0, y * β, -(-(y * α))], ![0, -(y * α), y * β]]) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [B, Matrix.adjugate_fin_three]; ring
  have hF_eq : electrodynamicHarmonic l m θ φ = U * B * Uᵀ :=
    electrodynamicHarmonic_eq_frame_conj l m θ φ
  have hadj : (electrodynamicHarmonic l m θ φ).adjugate =
      (vecSphericalHarmonic l m θ φ ⬝ᵥ vecSphericalHarmonic l m θ φ) • radialUnitProjector θ φ +
        (y * β) • tangentialUnitProjector θ φ +
        (-(y * α)) • crossProductMatrix ℂ (realToComplexVec (colatUnitRadial θ φ)) := by
    rw [hF_eq, Matrix.adjugate_mul_distrib, Matrix.adjugate_mul_distrib, hadjUT, hadjU,
      ← Matrix.mul_assoc, hB_adj]
    dsimp only [U]
    rw [frame_conj_block, ← vecSphericalHarmonic_dot_self_eq]
  have hX : vecSphericalHarmonic l m θ φ =
      α • realToComplexVec (colatUnitPhi φ) + β • realToComplexVec (colatUnitTheta θ φ) := by
    have h1 := congr_arg (fun M : Mat3C ↦ M *ᵥ vecSphericalHarmonic l m θ φ)
      (radial_add_theta_add_phi_dyads θ φ)
    rw [Matrix.one_mulVec, Matrix.add_mulVec, Matrix.add_mulVec, vecMulVec_mulVec,
      vecMulVec_mulVec, vecMulVec_mulVec, colatUnitRadial_dot_vecSphericalHarmonic, zero_smul,
      zero_add, add_comm] at h1
    exact h1.symm
  have hRHS : Matrix.vecMulVec (realToComplexVec (colatUnitTheta θ φ))
        (vecSphericalHarmonic l m θ φ) +
      Matrix.vecMulVec (realToComplexVec (colatUnitPhi φ))
        (realToComplexVec (colatUnitRadial θ φ) ⨯₃ vecSphericalHarmonic l m θ φ) =
      β • tangentialUnitProjector θ φ -
        α • crossProductMatrix ℂ (realToComplexVec (colatUnitRadial θ φ)) := by
    rw [← Matrix.transpose_vecMulVec (vecSphericalHarmonic l m θ φ),
      ← Matrix.transpose_vecMulVec (_ ⨯₃ _), ← Matrix.transpose_add, hX, vec_dyad_combination_eq,
      Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_smul,
      TauCeti.transpose_crossProductMatrix, tangentialUnitProjector_eq_dyads, Matrix.transpose_add,
      Matrix.transpose_vecMulVec, Matrix.transpose_vecMulVec, smul_neg, sub_eq_add_neg]
  rw [hadj]
  conv_rhs => rw [add_assoc, ← smul_add, hRHS]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Defining left-adjugate relation $\overline{F}_{lm} F_{lm} = \det(F_{lm}) \mathbf{1}$
(`main.tex` lines 308–309). -/
theorem adjugate_mul_electrodynamicHarmonic (l : ℕ) (m : ℤ) (θ φ : ℝ) :
    (electrodynamicHarmonic l m θ φ).adjugate * electrodynamicHarmonic l m θ φ =
      (electrodynamicHarmonic l m θ φ).det • (1 : Mat3C) :=
  Matrix.adjugate_mul (electrodynamicHarmonic l m θ φ)

/-- Defining right-adjugate relation $F_{lm} \overline{F}_{lm} = \det(F_{lm}) \mathbf{1}$
(`main.tex` lines 308–309). -/
theorem electrodynamicHarmonic_mul_adjugate (l : ℕ) (m : ℤ) (θ φ : ℝ) :
    electrodynamicHarmonic l m θ φ * (electrodynamicHarmonic l m θ φ).adjugate =
      (electrodynamicHarmonic l m θ φ).det • (1 : Mat3C) :=
  Matrix.mul_adjugate (electrodynamicHarmonic l m θ φ)

/-- Third invariant: trace of the adjugate tensor (`main.tex` Eq. (22)),
$\mathrm{tr}(\overline{F}_{lm}) = \mathbf{X}_{lm} \cdot \mathbf{X}_{lm} +
2 Y_{lm} (\mathbf{e}_\theta \cdot \mathbf{X}_{lm})$. -/
theorem trace_adjugate_electrodynamicHarmonic (l : ℕ) (m : ℤ) (θ φ : ℝ) :
    Matrix.trace (electrodynamicHarmonic l m θ φ).adjugate =
      (vecSphericalHarmonic l m θ φ ⬝ᵥ vecSphericalHarmonic l m θ φ) +
        2 * scalarSphericalHarmonic l m θ φ *
          (realToComplexVec (colatUnitTheta θ φ) ⬝ᵥ vecSphericalHarmonic l m θ φ) := by
  rw [adjugate_electrodynamicHarmonic, radialUnitProjector_def, Matrix.trace_add, Matrix.trace_add,
    Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_vecMulVec,
    Matrix.trace_vecMulVec, Matrix.trace_vecMulVec, realToComplexVec_dotProduct,
    colatUnitRadial_dot_self, Complex.ofReal_one,
    dotProduct_comm (realToComplexVec (colatUnitPhi φ)), colatUnitPhi_dot_cross_radial]
  simp only [smul_eq_mul, mul_one]
  ring

/-- Trace of the squared electrodynamic spherical harmonic (`main.tex` lines 321–322):
$\mathrm{tr}(F_{lm}^2) = (\mathrm{tr}\, F_{lm})^2 - 2\, \mathrm{tr}(\overline{F}_{lm})$. -/
theorem trace_sq_electrodynamicHarmonic (l : ℕ) (m : ℤ) (θ φ : ℝ) :
    Matrix.trace (electrodynamicHarmonic l m θ φ ^ 2) =
      (Matrix.trace (electrodynamicHarmonic l m θ φ)) ^ 2 -
        2 * Matrix.trace (electrodynamicHarmonic l m θ φ).adjugate := by
  set A := electrodynamicHarmonic l m θ φ
  rw [sq, Matrix.trace_fin_three, Matrix.trace_fin_three, Matrix.trace_fin_three]
  simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.adjugate_fin_three, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  ring

/-- Simplified trace invariant for the reflected generalized harmonic $G_{lm}$ with
$(\mathbf{a}, \mathbf{b}, \mathbf{c}) = (\mathbf{e}_r, \mathbf{e}_\theta, -\mathbf{e}_\varphi)$
(`main.tex` lines 341–345): $\mathrm{tr}(G_{lm}) = Y_{lm}$. -/
theorem trace_generalizedElectrodynamicHarmonic_neg_phi (l : ℕ) (m : ℤ) (θ φ : ℝ) :
    Matrix.trace
      (generalizedElectrodynamicHarmonic l m (colatUnitRadial θ φ) (colatUnitTheta θ φ)
        (-colatUnitPhi φ) θ φ) =
      scalarSphericalHarmonic l m θ φ := by
  rw [generalizedElectrodynamicHarmonic_def, realToComplexVec_neg, Matrix.trace_add,
    Matrix.trace_add, Matrix.trace_smul, Matrix.trace_vecMulVec, Matrix.trace_vecMulVec,
    Matrix.trace_vecMulVec, realToComplexVec_dotProduct, colatUnitRadial_dot_self,
    Complex.ofReal_one, smul_eq_mul, mul_one, dotProduct_neg, colatUnitPhi_dot_cross_radial,
    dotProduct_comm (vecSphericalHarmonic l m θ φ)]
  ring

/-- Simplified determinant invariant for the reflected generalized harmonic $G_{lm}$ with
$(\mathbf{a}, \mathbf{b}, \mathbf{c}) = (\mathbf{e}_r, \mathbf{e}_\theta, -\mathbf{e}_\varphi)$
(`main.tex` lines 341–344): $\det(G_{lm}) = -Y_{lm} (\mathbf{X}_{lm} \cdot \mathbf{X}_{lm})$. -/
theorem det_generalizedElectrodynamicHarmonic_neg_phi (l : ℕ) (m : ℤ) (θ φ : ℝ) :
    (generalizedElectrodynamicHarmonic l m (colatUnitRadial θ φ) (colatUnitTheta θ φ)
      (-colatUnitPhi φ) θ φ).det =
      -(scalarSphericalHarmonic l m θ φ *
        (vecSphericalHarmonic l m θ φ ⬝ᵥ vecSphericalHarmonic l m θ φ)) := by
  let RMat : Mat3C := Matrix.of (![![1, 0, 0], ![0, 1, 0], ![0, 0, -1]])
  have hrel : generalizedElectrodynamicHarmonic l m (colatUnitRadial θ φ) (colatUnitTheta θ φ)
        (-colatUnitPhi φ) θ φ =
      electrodynamicHarmonic l m θ φ *
        (sphericalFrameMat θ φ * RMat * (sphericalFrameMat θ φ)ᴴ) := by
    refine Matrix.ext fun i j ↦ ?_
    have hmul : ∀ v : Vec3C,
        (generalizedElectrodynamicHarmonic l m (colatUnitRadial θ φ) (colatUnitTheta θ φ)
          (-colatUnitPhi φ) θ φ *ᵥ v) =
        (electrodynamicHarmonic l m θ φ *
          (sphericalFrameMat θ φ * RMat * (sphericalFrameMat θ φ)ᴴ)) *ᵥ v := fun v ↦ by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      have h1 : RMat *ᵥ ((sphericalFrameMat θ φ)ᴴ *ᵥ v) =
          ![realToComplexVec (colatUnitRadial θ φ) ⬝ᵥ v,
            realToComplexVec (colatUnitTheta θ φ) ⬝ᵥ v,
            -(realToComplexVec (colatUnitPhi φ) ⬝ᵥ v)] := by
        ext k; fin_cases k <;>
          simp [RMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.conjTranspose_apply,
            sphericalFrameMat_def]
      rw [h1, sphericalFrameMat_mulVec, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul,
        Matrix.mulVec_smul, Matrix.mulVec_smul, electrodynamicHarmonic_mulVec_radial,
        electrodynamicHarmonic_mulVec_theta, electrodynamicHarmonic_mulVec_phi,
        generalizedElectrodynamicHarmonic_def, realToComplexVec_neg, Matrix.add_mulVec,
        Matrix.add_mulVec, Matrix.smul_mulVec, vecMulVec_mulVec, vecMulVec_mulVec,
        vecMulVec_mulVec, neg_dotProduct]
      simp [smul_smul, mul_comm]
    have hji := congr_fun (hmul (Pi.single j 1)) i
    have hL : ∀ M : Mat3C, (M *ᵥ Pi.single j 1) i = M i j := fun M ↦ by
      fin_cases j <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    rwa [hL, hL] at hji
  have hdetUH : ((sphericalFrameMat θ φ)ᴴ).det = 1 := by
    rw [conjTranspose_sphericalFrameMat_eq_transpose, Matrix.det_transpose, det_sphericalFrameMat]
  have hdetR : RMat.det = -1 := by simp [RMat, Matrix.det_fin_three]
  rw [hrel, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, det_sphericalFrameMat, hdetR, hdetUH,
    det_electrodynamicHarmonic]
  ring

end Invariants

end Papers.arxiv_0803_4093
