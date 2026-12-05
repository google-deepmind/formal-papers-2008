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

public import PaperLib.Analysis.Electromagnetism.Basic
public import PaperLib.Geometry.Sphere.ColatitudeChart
public import TauCeti.LinearAlgebra.Matrix.CrossProduct

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Spherical Projectors, Gradient Decomposition, and Orbital Angular Momentum

Formalizes the three-dimensional projection decomposition of the identity tensor, the separation
of the gradient $\nabla$ and Laplacian $\Delta$ into radial and orbital angular momentum parts,
the operator identities $\mathbf{r} \cdot \mathbf{L} = 0$, $(\mathbf{L} \cdot \mathbf{r}) = 0$,
$\mathbf{L}^2 \mathbf{L} = \mathbf{L} \mathbf{L}^2$, and $\mathbf{L} \times \mathbf{L} =
\mathrm{i}\mathbf{L}$, the spherical-coordinate formula for $\mathbf{L}$, and the ladder
operators $L_z, L_\pm = L_x \pm \mathrm{i} L_y$ (together with a counterexample showing the
discrepancy in the paper's omitted $\mathrm{i}$ in $L_\pm = L_x \pm L_y$).

## Main declarations

* Projectors and dual cross-product dyads: `radialProjector`, `tangentialProjector`,
  `radialProjector_add_tangentialProjector`, `radialUnitProjector`, `tangentialUnitProjector`,
  `tangentialUnitProjector_eq_neg_sq_cross`, `tangentialUnitProjector_eq_dyads`,
  `crossProductMatrix_colatUnitRadial_eq_dyads`, `crossProductMatrix_colatUnitPhi_eq_dyads`.
* Orbital angular momentum operators: `orbitalAngMomOp`, `orbitalAngMomComp`, `orbitalAngMomSq`,
  `orbitalAngMomDiv`, `orbitalAngMomCross`, `radialDerivOp`, `laplacian3DC`.
* Operator identities: `grad3DC_eq_projector_decomp`, `grad3DC_eq_radial_sub_cross_angMom`,
  `laplacian3DC_eq_radial_sub_angMomSq`, `dot_orbitalAngMomOp_eq_zero`,
  `orbitalAngMomDiv_radial_eq_zero`, `orbitalAngMomCross_eq_I_smul`,
  `orbitalAngMomSq_comp_comm`.
* Spherical expression and ladder operators: `angMomSpherical`,
  `orbitalAngMomOp_eq_angMomSpherical`, `angMomPlus`, `angMomMinus`,
  `deriv_phi_eq_I_mul_orbitalAngMomZ`, `deriv_theta_eq_half_ladder`,
  and the erratum counterexample `deriv_theta_ne_half_naive_ladder`.

## Source correspondence

* `main.tex` (`arXiv:0803.4093v1`, Sections 2 and 3.2):
  - Unnumbered projection decomposition (lines 93–98), Eq. (1), and Eq. (2):
    `radialProjector_add_tangentialProjector`, `orbitalAngMomOp`,
    `grad3DC_eq_radial_sub_cross_angMom`.
  - Eq. (3): `laplacian3DC`, `laplacian3DC_eq_radial_sub_angMomSq`.
  - Eq. (4): `dot_orbitalAngMomOp_eq_zero`,
    `orbitalAngMomDiv_radial_eq_zero`, `orbitalAngMomSq_comp_comm`,
    `orbitalAngMomCross_eq_I_smul`.
  - Eq. (15) and ladder relations: `angMomSpherical`,
    `orbitalAngMomOp_eq_angMomSpherical`, `deriv_phi_eq_I_mul_orbitalAngMomZ`,
    `deriv_theta_eq_half_ladder`.

## Formalization Notes

* Section 3.2 (line 263 of `main.tex` in `arXiv:0803.4093v1`) defines $L_\pm = L_x \pm L_y$
  (omitting $\mathrm{i}$ before $L_y$). Both $\partial_\theta = \frac{1}{2}(\mathrm{e}^{-\rmi
  \varphi} L_+ - \mathrm{e}^{\rmi \varphi} L_-)$ and the ladder action on $Y_{lm}$ fail for
  $L_x \pm L_y$ (`deriv_theta_ne_half_naive_ladder`), and hold with $L_\pm = L_x \pm \mathrm{i}
  L_y$ (`deriv_theta_eq_half_ladder`).
-/

public section

namespace Papers.arxiv_0803_4093

open Complex Electromagnetism Geometry.Sphere Matrix TauCeti
open scoped Matrix Real Topology

/-! ### Section 1: Projectors and Dyadic Spherical Frame Identities -/

section Projectors

/-- Radial projector $\frac{\mathbf{r} \otimes \mathbf{r}}{r^2}$ on $\mathbb{C}^3$ at $\mathbf{r}
\in \mathbb{R}^3$. -/
noncomputable def radialProjector (r : Vec3R) : Mat3C :=
  (normSqR r : ℂ)⁻¹ • Matrix.vecMulVec (realToComplexVec r) (realToComplexVec r)

theorem radialProjector_def (r : Vec3R) :
    radialProjector r =
      (normSqR r : ℂ)⁻¹ • Matrix.vecMulVec (realToComplexVec r) (realToComplexVec r) := by rfl

/-- Tangential plane projector $-\frac{(\mathbf{r}^\times)^2}{r^2}$ on $\mathbb{C}^3$ at
$\mathbf{r} \in \mathbb{R}^3$. -/
noncomputable def tangentialProjector (r : Vec3R) : Mat3C :=
  -((normSqR r : ℂ)⁻¹ •
    (crossProductMatrix ℂ (realToComplexVec r) * crossProductMatrix ℂ (realToComplexVec r)))

theorem tangentialProjector_def (r : Vec3R) :
    tangentialProjector r =
      -((normSqR r : ℂ)⁻¹ •
        (crossProductMatrix ℂ (realToComplexVec r) * crossProductMatrix ℂ (realToComplexVec r))) :=
  by rfl

private lemma vecMulVec_mulVec_stdBasis (u v : Vec3C) (j : Fin 3) :
    (Matrix.vecMulVec u v *ᵥ realToComplexVec (stdBasisR j)) =
      (v ⬝ᵥ realToComplexVec (stdBasisR j)) • u := by
  ext i
  fin_cases j <;>
    simp [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Fin.sum_univ_three, stdBasisR_apply,
      mul_comm]

private lemma mat_eq_of_mulVec_stdBasis {A B : Mat3C}
    (h : ∀ j : Fin 3, A *ᵥ realToComplexVec (stdBasisR j) =
      B *ᵥ realToComplexVec (stdBasisR j)) : A = B := by
  ext i j
  have hij := congr_fun (h j) i
  have hL : (A *ᵥ realToComplexVec (stdBasisR j)) i = A i j := by
    fin_cases j <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, stdBasisR_apply]
  have hR : (B *ᵥ realToComplexVec (stdBasisR j)) i = B i j := by
    fin_cases j <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, stdBasisR_apply]
  rwa [hL, hR] at hij

/-- Projection decomposition of the identity tensor:
$\frac{\mathbf{r} \otimes \mathbf{r}}{r^2} - \frac{(\mathbf{r}^\times)^2}{r^2} = \mathbf{1}$
for $\mathbf{r} \ne 0$. -/
theorem radialProjector_add_tangentialProjector {r : Vec3R} (hr : r ≠ 0) :
    radialProjector r + tangentialProjector r = 1 := by
  have hr2 : (normSqR r : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (normSqR_pos hr).ne'
  refine mat_eq_of_mulVec_stdBasis fun j ↦ ?_
  set u := realToComplexVec r
  set v := realToComplexVec (stdBasisR j)
  have hu : u ⬝ᵥ u = (normSqR r : ℂ) := by
    rw [realToComplexVec_dotProduct, normSqR_def]
  rw [Matrix.add_mulVec, radialProjector_def, tangentialProjector_def, Matrix.neg_mulVec,
    Matrix.smul_mulVec, Matrix.smul_mulVec, vecMulVec_mulVec_stdBasis,
    ← Matrix.mulVec_mulVec, crossProductMatrix_mulVec, crossProductMatrix_mulVec,
    cross_cross_eq_smul_sub_smul', hu, Matrix.one_mulVec, smul_sub, smul_smul, smul_smul,
    inv_mul_cancel₀ hr2, one_smul]
  abel

/-- Unit radial projector $\mathbf{e}_r \otimes \mathbf{e}_r$ at colatitude $\theta$ and azimuth
$\varphi$. -/
noncomputable def radialUnitProjector (θ φ : ℝ) : Mat3C :=
  Matrix.vecMulVec (realToComplexVec (colatUnitRadial θ φ))
    (realToComplexVec (colatUnitRadial θ φ))

theorem radialUnitProjector_def (θ φ : ℝ) :
    radialUnitProjector θ φ = Matrix.vecMulVec (realToComplexVec (colatUnitRadial θ φ))
      (realToComplexVec (colatUnitRadial θ φ)) := by rfl

/-- Tangential plane projector $I = \mathbf{1} - \mathbf{e}_r \otimes \mathbf{e}_r$ at
$(\theta, \varphi)$. -/
noncomputable def tangentialUnitProjector (θ φ : ℝ) : Mat3C :=
  1 - radialUnitProjector θ φ

theorem tangentialUnitProjector_def (θ φ : ℝ) :
    tangentialUnitProjector θ φ = 1 - radialUnitProjector θ φ := by rfl

/-- $I = -\mathbf{e}_r^\times \mathbf{e}_r^\times$ at $(\theta, \varphi)$. -/
theorem tangentialUnitProjector_eq_neg_sq_cross (θ φ : ℝ) :
    tangentialUnitProjector θ φ =
      -(crossProductMatrix ℂ (realToComplexVec (colatUnitRadial θ φ)) *
        crossProductMatrix ℂ (realToComplexVec (colatUnitRadial θ φ))) := by
  have h1 : colatUnitRadial θ φ ≠ 0 := fun h0 ↦ by
    have hdot := colatUnitRadial_dot_self θ φ
    rw [h0, zero_dotProduct] at hdot
    exact zero_ne_one hdot
  have hnorm : normSqR (colatUnitRadial θ φ) = 1 := colatUnitRadial_dot_self θ φ
  have hdecomp := radialProjector_add_tangentialProjector h1
  rw [radialProjector_def, tangentialProjector_def, hnorm, Complex.ofReal_one, inv_one, one_smul,
    one_smul, ← radialUnitProjector_def] at hdecomp
  rw [tangentialUnitProjector_def, ← hdecomp]
  abel

/-- Orthonormal completeness $\mathbf{e}_r \otimes \mathbf{e}_r + \mathbf{e}_\theta \otimes
\mathbf{e}_\theta + \mathbf{e}_\varphi \otimes \mathbf{e}_\varphi = \mathbf{1}$. -/
theorem radial_add_theta_add_phi_dyads (θ φ : ℝ) :
    Matrix.vecMulVec (realToComplexVec (colatUnitRadial θ φ))
        (realToComplexVec (colatUnitRadial θ φ)) +
      Matrix.vecMulVec (realToComplexVec (colatUnitTheta θ φ))
        (realToComplexVec (colatUnitTheta θ φ)) +
      Matrix.vecMulVec (realToComplexVec (colatUnitPhi φ))
        (realToComplexVec (colatUnitPhi φ)) = 1 := by
  refine mat_eq_of_mulVec_stdBasis fun j ↦ ?_
  have hexp := congr_arg realToComplexVec (colat_eq_triad_expansion θ φ (stdBasisR j))
  rw [realToComplexVec_add, realToComplexVec_add, realToComplexVec_smul,
    realToComplexVec_smul, realToComplexVec_smul] at hexp
  simp only [Matrix.add_mulVec, vecMulVec_mulVec_stdBasis, realToComplexVec_dotProduct,
    Matrix.one_mulVec]
  rw [dotProduct_comm (stdBasisR j) (colatUnitRadial θ φ),
    dotProduct_comm (stdBasisR j) (colatUnitTheta θ φ),
    dotProduct_comm (stdBasisR j) (colatUnitPhi φ)] at hexp
  exact hexp.symm

/-- $I = \mathbf{e}_\theta \otimes \mathbf{e}_\theta + \mathbf{e}_\varphi \otimes
\mathbf{e}_\varphi$. -/
theorem tangentialUnitProjector_eq_dyads (θ φ : ℝ) :
    tangentialUnitProjector θ φ =
      Matrix.vecMulVec (realToComplexVec (colatUnitTheta θ φ))
          (realToComplexVec (colatUnitTheta θ φ)) +
        Matrix.vecMulVec (realToComplexVec (colatUnitPhi φ))
          (realToComplexVec (colatUnitPhi φ)) := by
  rw [tangentialUnitProjector_def, radialUnitProjector_def, ← radial_add_theta_add_phi_dyads θ φ]
  abel

/-- $\mathbf{e}_r^\times = \mathbf{e}_\varphi \otimes \mathbf{e}_\theta -
\mathbf{e}_\theta \otimes \mathbf{e}_\varphi$. -/
theorem crossProductMatrix_colatUnitRadial_eq_dyads (θ φ : ℝ) :
    crossProductMatrix ℂ (realToComplexVec (colatUnitRadial θ φ)) =
      Matrix.vecMulVec (realToComplexVec (colatUnitPhi φ))
          (realToComplexVec (colatUnitTheta θ φ)) -
        Matrix.vecMulVec (realToComplexVec (colatUnitTheta θ φ))
          (realToComplexVec (colatUnitPhi φ)) := by
  refine mat_eq_of_mulVec_stdBasis fun j ↦ ?_
  rw [crossProductMatrix_mulVec, Matrix.sub_mulVec, vecMulVec_mulVec_stdBasis,
    vecMulVec_mulVec_stdBasis]
  conv_lhs => rw [colat_eq_triad_expansion θ φ (stdBasisR j)]
  rw [realToComplexVec_add, realToComplexVec_add, realToComplexVec_smul,
    realToComplexVec_smul, realToComplexVec_smul, map_add, map_add, map_smul, map_smul,
    map_smul, cross_self, smul_zero, zero_add, ← realToComplexVec_crossProduct,
    ← realToComplexVec_crossProduct, colatUnitRadial_cross_colatUnitTheta,
    colatUnitRadial_cross_colatUnitPhi, realToComplexVec_neg, smul_neg,
    realToComplexVec_dotProduct, realToComplexVec_dotProduct,
    dotProduct_comm (stdBasisR j) (colatUnitTheta θ φ),
    dotProduct_comm (stdBasisR j) (colatUnitPhi φ), sub_eq_add_neg]

/-- $\mathbf{e}_\varphi^\times = \mathbf{e}_\theta \otimes \mathbf{e}_r -
\mathbf{e}_r \otimes \mathbf{e}_\theta$. -/
theorem crossProductMatrix_colatUnitPhi_eq_dyads (θ φ : ℝ) :
    crossProductMatrix ℂ (realToComplexVec (colatUnitPhi φ)) =
      Matrix.vecMulVec (realToComplexVec (colatUnitTheta θ φ))
          (realToComplexVec (colatUnitRadial θ φ)) -
        Matrix.vecMulVec (realToComplexVec (colatUnitRadial θ φ))
          (realToComplexVec (colatUnitTheta θ φ)) := by
  refine mat_eq_of_mulVec_stdBasis fun j ↦ ?_
  rw [crossProductMatrix_mulVec, Matrix.sub_mulVec, vecMulVec_mulVec_stdBasis,
    vecMulVec_mulVec_stdBasis]
  conv_lhs => rw [colat_eq_triad_expansion θ φ (stdBasisR j)]
  rw [realToComplexVec_add, realToComplexVec_add, realToComplexVec_smul,
    realToComplexVec_smul, realToComplexVec_smul, map_add, map_add, map_smul, map_smul,
    map_smul, cross_self, smul_zero, add_zero, ← realToComplexVec_crossProduct,
    ← realToComplexVec_crossProduct, colatUnitPhi_cross_colatUnitRadial,
    colatUnitPhi_cross_colatUnitTheta, realToComplexVec_neg, smul_neg,
    realToComplexVec_dotProduct, realToComplexVec_dotProduct,
    dotProduct_comm (stdBasisR j) (colatUnitRadial θ φ),
    dotProduct_comm (stdBasisR j) (colatUnitTheta θ φ), sub_eq_add_neg]

end Projectors

/-! ### Section 2: Orbital Angular Momentum Operator Identities -/

section OrbitalAngularMomentum

/-- Orbital angular momentum operator $\mathbf{L} f = \frac{1}{\mathrm{i}} \mathbf{r} \times
\nabla f = -\mathrm{i} (\mathbf{r} \times \nabla f)$ on scalar fields $\mathbb{R}^3 \to
\mathbb{C}$. -/
noncomputable def orbitalAngMomOp (f : Vec3R → ℂ) (x : Vec3R) : Vec3C :=
  (-Complex.I) • (realToComplexVec x ⨯₃ grad3DC f x)

theorem orbitalAngMomOp_def (f : Vec3R → ℂ) (x : Vec3R) :
    orbitalAngMomOp f x = (-Complex.I) • (realToComplexVec x ⨯₃ grad3DC f x) := by rfl

/-- $k$-th Cartesian component $L_k f$ of the orbital angular momentum operator. -/
noncomputable def orbitalAngMomComp (k : Fin 3) (f : Vec3R → ℂ) (x : Vec3R) : ℂ :=
  orbitalAngMomOp f x k

theorem orbitalAngMomComp_def (k : Fin 3) (f : Vec3R → ℂ) (x : Vec3R) :
    orbitalAngMomComp k f x = orbitalAngMomOp f x k := by rfl

lemma orbitalAngMomComp_zero (f : Vec3R → ℂ) (x : Vec3R) :
    orbitalAngMomComp 0 f x =
      -Complex.I * ((x 1 : ℂ) * partialDerivC 2 f x - (x 2 : ℂ) * partialDerivC 1 f x) := by
  simp [orbitalAngMomComp, orbitalAngMomOp, cross_apply, grad3DC_apply]

lemma orbitalAngMomComp_one (f : Vec3R → ℂ) (x : Vec3R) :
    orbitalAngMomComp 1 f x =
      -Complex.I * ((x 2 : ℂ) * partialDerivC 0 f x - (x 0 : ℂ) * partialDerivC 2 f x) := by
  simp [orbitalAngMomComp, orbitalAngMomOp, cross_apply, grad3DC_apply]

lemma orbitalAngMomComp_two (f : Vec3R → ℂ) (x : Vec3R) :
    orbitalAngMomComp 2 f x =
      -Complex.I * ((x 0 : ℂ) * partialDerivC 1 f x - (x 1 : ℂ) * partialDerivC 0 f x) := by
  simp [orbitalAngMomComp, orbitalAngMomOp, cross_apply, grad3DC_apply]

/-- Squared orbital angular momentum operator $\mathbf{L}^2 f = \sum_{k=0}^2 L_k (L_k f)$. -/
noncomputable def orbitalAngMomSq (f : Vec3R → ℂ) (x : Vec3R) : ℂ :=
  ∑ k : Fin 3, orbitalAngMomComp k (orbitalAngMomComp k f) x

theorem orbitalAngMomSq_def (f : Vec3R → ℂ) (x : Vec3R) :
    orbitalAngMomSq f x = ∑ k : Fin 3, orbitalAngMomComp k (orbitalAngMomComp k f) x := by rfl

/-- Angular momentum divergence $\mathbf{L} \cdot \mathbf{u} = \sum_{k=0}^2 L_k u_k$. -/
noncomputable def orbitalAngMomDiv (u : Vec3R → Vec3C) (x : Vec3R) : ℂ :=
  ∑ k : Fin 3, orbitalAngMomComp k (fun y ↦ u y k) x

theorem orbitalAngMomDiv_def (u : Vec3R → Vec3C) (x : Vec3R) :
    orbitalAngMomDiv u x = ∑ k : Fin 3, orbitalAngMomComp k (fun y ↦ u y k) x := by rfl

/-- Operator cross product $(\mathbf{L} \times \mathbf{L}) f$ with components $L_1 L_2 f -
L_2 L_1 f$, etc. -/
noncomputable def orbitalAngMomCross (f : Vec3R → ℂ) (x : Vec3R) : Vec3C :=
  ![orbitalAngMomComp 1 (orbitalAngMomComp 2 f) x -
      orbitalAngMomComp 2 (orbitalAngMomComp 1 f) x,
    orbitalAngMomComp 2 (orbitalAngMomComp 0 f) x -
      orbitalAngMomComp 0 (orbitalAngMomComp 2 f) x,
    orbitalAngMomComp 0 (orbitalAngMomComp 1 f) x -
      orbitalAngMomComp 1 (orbitalAngMomComp 0 f) x]

theorem orbitalAngMomCross_def (f : Vec3R → ℂ) (x : Vec3R) :
    orbitalAngMomCross f x =
      ![orbitalAngMomComp 1 (orbitalAngMomComp 2 f) x -
          orbitalAngMomComp 2 (orbitalAngMomComp 1 f) x,
        orbitalAngMomComp 2 (orbitalAngMomComp 0 f) x -
          orbitalAngMomComp 0 (orbitalAngMomComp 2 f) x,
        orbitalAngMomComp 0 (orbitalAngMomComp 1 f) x -
          orbitalAngMomComp 1 (orbitalAngMomComp 0 f) x] := by rfl

/-- Radial derivative $\partial_r f(\mathbf{x}) = \hat{\mathbf{x}} \cdot \nabla f(\mathbf{x})$. -/
noncomputable def radialDerivOp (f : Vec3R → ℂ) (x : Vec3R) : ℂ :=
  realToComplexVec (unitRadialNormal x) ⬝ᵥ grad3DC f x

theorem radialDerivOp_def (f : Vec3R → ℂ) (x : Vec3R) :
    radialDerivOp f x = realToComplexVec (unitRadialNormal x) ⬝ᵥ grad3DC f x := by rfl

/-- Cartesian scalar Laplacian $\Delta f = \sum_{i=0}^2 \partial_i^2 f$. -/
noncomputable def laplacian3DC (f : Vec3R → ℂ) (x : Vec3R) : ℂ :=
  ∑ i : Fin 3, partialDerivC i (partialDerivC i f) x

theorem laplacian3DC_def (f : Vec3R → ℂ) (x : Vec3R) :
    laplacian3DC f x = ∑ i : Fin 3, partialDerivC i (partialDerivC i f) x := by rfl

/-- Dyadic and cross-product projector decomposition of the gradient:
$\nabla f(\mathbf{x}) = \frac{1}{r^2} (\mathbf{r} \cdot \nabla f(\mathbf{x})) \mathbf{r} -
\frac{1}{r^2} \mathbf{r}^\times (\mathbf{r}^\times \nabla f(\mathbf{x}))$ for $\mathbf{x} \ne
0$. -/
theorem grad3DC_eq_projector_decomp (f : Vec3R → ℂ) {x : Vec3R} (hx : x ≠ 0) :
    grad3DC f x =
      (radialProjector x + tangentialProjector x) *ᵥ grad3DC f x := by
  rw [radialProjector_add_tangentialProjector hx, Matrix.one_mulVec]

/-- Gradient separation:
$\nabla f = \frac{\mathbf{r}}{r} \frac{\partial f}{\partial r} - \frac{\mathrm{i}}{r^2}
\mathbf{r} \times \mathbf{L} f$ for $\mathbf{r} \ne 0$. -/
theorem grad3DC_eq_radial_sub_cross_angMom (f : Vec3R → ℂ) {x : Vec3R} (hx : x ≠ 0) :
    grad3DC f x =
      radialDerivOp f x • realToComplexVec (unitRadialNormal x) -
        (Complex.I / (normSqR x : ℂ)) • (realToComplexVec x ⨯₃ orbitalAngMomOp f x) := by
  have hr2 : (normSqR x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (normSqR_pos hx).ne'
  have hsq : (euclidNormR x : ℂ) * (euclidNormR x : ℂ) = (normSqR x : ℂ) := by
    rw [← Complex.ofReal_mul, ← sq, euclidNormR_sq]
  rw [orbitalAngMomOp_def, map_smul, cross_cross_eq_smul_sub_smul', radialDerivOp_def,
    unitRadialNormal_def, realToComplexVec_smul, smul_dotProduct, smul_smul, smul_smul]
  have hdot : realToComplexVec x ⬝ᵥ realToComplexVec x = (normSqR x : ℂ) := by
    rw [realToComplexVec_dotProduct, normSqR_def]
  rw [hdot]
  ext i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_inv, realToComplexVec_apply]
  rw [show (Complex.I / (normSqR x : ℂ)) * (-Complex.I) = ((normSqR x : ℂ))⁻¹ by
    field_simp [hr2]; linear_combination -Complex.I_sq]
  have hinv : ((euclidNormR x : ℂ))⁻¹ * ((euclidNormR x : ℂ))⁻¹ = (normSqR x : ℂ)⁻¹ := by
    rw [← mul_inv, hsq]
  rw [show ((euclidNormR x : ℂ))⁻¹ * (realToComplexVec x ⬝ᵥ grad3DC f x) * ((euclidNormR x : ℂ))⁻¹ =
      (((euclidNormR x : ℂ))⁻¹ * ((euclidNormR x : ℂ))⁻¹) *
        (realToComplexVec x ⬝ᵥ grad3DC f x) by ring, hinv]
  field_simp [hr2]
  ring

/-- Radial-orthogonality property $\mathbf{r} \cdot \mathbf{L} f = 0$. -/
theorem dot_orbitalAngMomOp_eq_zero (f : Vec3R → ℂ) (x : Vec3R) :
    realToComplexVec x ⬝ᵥ orbitalAngMomOp f x = 0 := by
  rw [orbitalAngMomOp_def, dotProduct_smul, dot_self_cross, smul_zero]

/-- Identity $\mathbf{L} \cdot \mathbf{u} = -\mathrm{i}\, \mathbf{r} \cdot (\nabla \times
\mathbf{u})$. -/
theorem orbitalAngMomDiv_eq_neg_I_mul_dot_curl (u : Vec3R → Vec3C) (x : Vec3R) :
    orbitalAngMomDiv u x = -Complex.I * (realToComplexVec x ⬝ᵥ curl3DC u x) := by
  rw [orbitalAngMomDiv_def, Fin.sum_univ_three, orbitalAngMomComp_zero, orbitalAngMomComp_one,
    orbitalAngMomComp_two, dotProduct, Fin.sum_univ_three]
  simp only [realToComplexVec_apply, curl3DC_apply_zero, curl3DC_apply_one, curl3DC_apply_two]
  ring

private lemma partialDerivC_coord (j i : Fin 3) (x : Vec3R) :
    partialDerivC i (fun y : Vec3R ↦ (y j : ℂ)) x = if i = j then 1 else 0 := by
  have hfd : HasFDerivAt (fun y : Vec3R ↦ (y j : ℂ))
      (Complex.ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j)) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j).hasFDerivAt
  rw [partialDerivC_def, hfd.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    Complex.ofRealCLM_apply, stdBasisR_apply]
  by_cases hij : i = j
  · simp [hij]
  · simp [hij, Ne.symm hij]

/-- Second angular-momentum identity $(\mathbf{L} \cdot \mathbf{r}) = 0$, formalized as
$\mathbf{L} \cdot (f \mathbf{r}) = 0$ for any differentiable scalar field $f$. -/
theorem orbitalAngMomDiv_radial_eq_zero {f : Vec3R → ℂ} {x : Vec3R}
    (hf : DifferentiableAt ℝ f x) :
    orbitalAngMomDiv (fun y ↦ f y • realToComplexVec y) x = 0 := by
  have hdiff : ∀ j : Fin 3, DifferentiableAt ℝ (fun y : Vec3R ↦ (y j : ℂ)) x := fun j ↦
    Complex.ofRealCLM.differentiableAt.comp x
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j).differentiableAt
  rw [orbitalAngMomDiv_eq_neg_I_mul_dot_curl]
  have hp (i j : Fin 3) : partialDerivC i (fun y ↦ f y * (y j : ℂ)) x =
      partialDerivC i f x * (x j : ℂ) + f x * (if i = j then 1 else 0) := by
    rw [partialDerivC_smul_field hf (hdiff j) i, partialDerivC_coord]
  rw [dotProduct, Fin.sum_univ_three]
  simp only [realToComplexVec_apply, curl3DC_apply_zero, curl3DC_apply_one, curl3DC_apply_two,
    Pi.smul_apply, smul_eq_mul, hp]
  norm_num; ring

private lemma partialDerivC_coord_mul {g : Vec3R → ℂ} {x : Vec3R}
    (hg : DifferentiableAt ℝ g x) (j i : Fin 3) :
    partialDerivC i (fun y : Vec3R ↦ (y j : ℂ) * g y) x =
      (if i = j then (1 : ℂ) else 0) * g x + (x j : ℂ) * partialDerivC i g x := by
  have hcoord : DifferentiableAt ℝ (fun y : Vec3R ↦ (y j : ℂ)) x :=
    Complex.ofRealCLM.differentiableAt.comp x
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j).differentiableAt
  rw [partialDerivC_smul_field hcoord hg i, partialDerivC_coord]

private lemma differentiableAt_partialDerivC {f : Vec3R → ℂ} {x : Vec3R}
    (hf : ContDiffAt ℝ 2 f x) (i : Fin 3) : DifferentiableAt ℝ (partialDerivC i f) x := by
  have hdf : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  change DifferentiableAt ℝ (fun y ↦ fderiv ℝ f y (stdBasisR i)) x
  exact (ContinuousLinearMap.apply ℝ ℂ (stdBasisR i)).differentiableAt.comp x hdf

private lemma contDiffAt_partialDerivC {f : Vec3R → ℂ} {x : Vec3R}
    (hf : ContDiffAt ℝ 3 f x) (i : Fin 3) : ContDiffAt ℝ 2 (partialDerivC i f) x := by
  have hdf : ContDiffAt ℝ 2 (fderiv ℝ f) x := hf.fderiv_right (m := 2) (by norm_num)
  change ContDiffAt ℝ 2 (fun y ↦ fderiv ℝ f y (stdBasisR i)) x
  exact (ContinuousLinearMap.apply ℝ ℂ (stdBasisR i)).contDiff.contDiffAt.comp x hdf

private lemma contDiffAt_orbitalAngMomComp {f : Vec3R → ℂ} {x : Vec3R}
    (hf : ContDiffAt ℝ 3 f x) (k : Fin 3) : ContDiffAt ℝ 2 (orbitalAngMomComp k f) x := by
  have hcoord (j : Fin 3) : ContDiffAt ℝ 2 (fun y : Vec3R ↦ (y j : ℂ)) x :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp x
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j).contDiff.contDiffAt
  fin_cases k <;> dsimp
  · rw [show orbitalAngMomComp 0 f = fun y ↦
        -Complex.I * ((y 1 : ℂ) * partialDerivC 2 f y - (y 2 : ℂ) * partialDerivC 1 f y) by
        ext y; exact orbitalAngMomComp_zero f y]
    exact contDiffAt_const.mul
      (((hcoord 1).mul (contDiffAt_partialDerivC hf 2)).sub
        ((hcoord 2).mul (contDiffAt_partialDerivC hf 1)))
  · rw [show orbitalAngMomComp 1 f = fun y ↦
        -Complex.I * ((y 2 : ℂ) * partialDerivC 0 f y - (y 0 : ℂ) * partialDerivC 2 f y) by
        ext y; exact orbitalAngMomComp_one f y]
    exact contDiffAt_const.mul
      (((hcoord 2).mul (contDiffAt_partialDerivC hf 0)).sub
        ((hcoord 0).mul (contDiffAt_partialDerivC hf 2)))
  · rw [show orbitalAngMomComp 2 f = fun y ↦
        -Complex.I * ((y 0 : ℂ) * partialDerivC 1 f y - (y 1 : ℂ) * partialDerivC 0 f y) by
        ext y; exact orbitalAngMomComp_two f y]
    exact contDiffAt_const.mul
      (((hcoord 0).mul (contDiffAt_partialDerivC hf 1)).sub
        ((hcoord 1).mul (contDiffAt_partialDerivC hf 0)))

private lemma differentiableAt_orbitalAngMomComp {f : Vec3R → ℂ} {x : Vec3R}
    (hf : ContDiffAt ℝ 2 f x) (k : Fin 3) : DifferentiableAt ℝ (orbitalAngMomComp k f) x := by
  have hcoord (j : Fin 3) : DifferentiableAt ℝ (fun y : Vec3R ↦ (y j : ℂ)) x :=
    Complex.ofRealCLM.differentiableAt.comp x
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j).differentiableAt
  fin_cases k <;> dsimp
  · rw [show orbitalAngMomComp 0 f = fun y ↦
        -Complex.I * ((y 1 : ℂ) * partialDerivC 2 f y - (y 2 : ℂ) * partialDerivC 1 f y) by
        ext y; exact orbitalAngMomComp_zero f y]
    exact (((hcoord 1).mul (differentiableAt_partialDerivC hf 2)).sub
      ((hcoord 2).mul (differentiableAt_partialDerivC hf 1))).const_mul _
  · rw [show orbitalAngMomComp 1 f = fun y ↦
        -Complex.I * ((y 2 : ℂ) * partialDerivC 0 f y - (y 0 : ℂ) * partialDerivC 2 f y) by
        ext y; exact orbitalAngMomComp_one f y]
    exact (((hcoord 2).mul (differentiableAt_partialDerivC hf 0)).sub
      ((hcoord 0).mul (differentiableAt_partialDerivC hf 2))).const_mul _
  · rw [show orbitalAngMomComp 2 f = fun y ↦
        -Complex.I * ((y 0 : ℂ) * partialDerivC 1 f y - (y 1 : ℂ) * partialDerivC 0 f y) by
        ext y; exact orbitalAngMomComp_two f y]
    exact (((hcoord 0).mul (differentiableAt_partialDerivC hf 1)).sub
      ((hcoord 1).mul (differentiableAt_partialDerivC hf 0))).const_mul _

private lemma partialDerivC_orbitalAngMomComp {f : Vec3R → ℂ} {x : Vec3R}
    (hf : ContDiffAt ℝ 2 f x) (i k : Fin 3) :
    partialDerivC i (orbitalAngMomComp k f) x =
      match k with
      | 0 => -Complex.I * ((if i = 1 then (1 : ℂ) else 0) * partialDerivC 2 f x +
          (x 1 : ℂ) * partialDerivC i (partialDerivC 2 f) x -
          ((if i = 2 then (1 : ℂ) else 0) * partialDerivC 1 f x +
          (x 2 : ℂ) * partialDerivC i (partialDerivC 1 f) x))
      | 1 => -Complex.I * ((if i = 2 then (1 : ℂ) else 0) * partialDerivC 0 f x +
          (x 2 : ℂ) * partialDerivC i (partialDerivC 0 f) x -
          ((if i = 0 then (1 : ℂ) else 0) * partialDerivC 2 f x +
          (x 0 : ℂ) * partialDerivC i (partialDerivC 2 f) x))
      | 2 => -Complex.I * ((if i = 0 then (1 : ℂ) else 0) * partialDerivC 1 f x +
          (x 0 : ℂ) * partialDerivC i (partialDerivC 1 f) x -
          ((if i = 1 then (1 : ℂ) else 0) * partialDerivC 0 f x +
          (x 1 : ℂ) * partialDerivC i (partialDerivC 0 f) x)) := by
  have hd (j : Fin 3) := differentiableAt_partialDerivC hf j
  have hcoord (j : Fin 3) : DifferentiableAt ℝ (fun y : Vec3R ↦ (y j : ℂ)) x :=
    Complex.ofRealCLM.differentiableAt.comp x
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j).differentiableAt
  have hsub (a b c d : Fin 3) :
      partialDerivC i (fun y ↦ -Complex.I * ((y a : ℂ) * partialDerivC b f y -
          (y c : ℂ) * partialDerivC d f y)) x =
        -Complex.I * ((if i = a then (1 : ℂ) else 0) * partialDerivC b f x +
          (x a : ℂ) * partialDerivC i (partialDerivC b f) x -
          ((if i = c then (1 : ℂ) else 0) * partialDerivC d f x +
          (x c : ℂ) * partialDerivC i (partialDerivC d f) x)) := by
    let g : Vec3R → ℂ := fun y ↦ (y a : ℂ) * partialDerivC b f y
    let h : Vec3R → ℂ := fun y ↦ (y c : ℂ) * partialDerivC d f y
    have hg : DifferentiableAt ℝ g x := (hcoord a).mul (hd b)
    have hh : DifferentiableAt ℝ h x := (hcoord c).mul (hd d)
    have hsmul : partialDerivC i (fun y ↦ -Complex.I * (g y - h y)) x =
        -Complex.I * partialDerivC i (fun y ↦ g y - h y) x := by
      convert partialDerivC_smul_complex (-Complex.I) (hg.sub hh) i
    rw [hsmul, partialDerivC_sub hg hh i, partialDerivC_coord_mul (hd b) a i,
      partialDerivC_coord_mul (hd d) c i]
  fin_cases k <;> dsimp
  · rw [show orbitalAngMomComp 0 f = fun y ↦
        -Complex.I * ((y 1 : ℂ) * partialDerivC 2 f y - (y 2 : ℂ) * partialDerivC 1 f y) by
        ext y; exact orbitalAngMomComp_zero f y]
    exact hsub 1 2 2 1
  · rw [show orbitalAngMomComp 1 f = fun y ↦
        -Complex.I * ((y 2 : ℂ) * partialDerivC 0 f y - (y 0 : ℂ) * partialDerivC 2 f y) by
        ext y; exact orbitalAngMomComp_one f y]
    exact hsub 2 0 0 2
  · rw [show orbitalAngMomComp 2 f = fun y ↦
        -Complex.I * ((y 0 : ℂ) * partialDerivC 1 f y - (y 1 : ℂ) * partialDerivC 0 f y) by
        ext y; exact orbitalAngMomComp_two f y]
    exact hsub 0 1 1 0

/-- Angular momentum commutation relation $\mathbf{L} \times \mathbf{L} = \mathrm{i}\mathbf{L}$
for $C^2$ scalar fields. -/
theorem orbitalAngMomCross_eq_I_smul {f : Vec3R → ℂ} {x : Vec3R} (hf : ContDiffAt ℝ 2 f x) :
    orbitalAngMomCross f x = Complex.I • orbitalAngMomOp f x := by
  have h01 := partialDerivC_comm hf 0 1
  have h02 := partialDerivC_comm hf 0 2
  have h12 := partialDerivC_comm hf 1 2
  ext k
  fin_cases k
  · simp only [Fin.zero_eta, orbitalAngMomCross_def, Matrix.cons_val_zero, Pi.smul_apply,
      smul_eq_mul, ← orbitalAngMomComp_def, orbitalAngMomComp_zero, orbitalAngMomComp_one,
      orbitalAngMomComp_two, partialDerivC_orbitalAngMomComp hf]
    norm_num; ring_nf; simp only [Complex.I_sq]; rw [h01, h02, h12]; ring
  · simp only [Fin.mk_one, orbitalAngMomCross_def, Matrix.cons_val_one, Matrix.cons_val_zero,
      Pi.smul_apply, smul_eq_mul, ← orbitalAngMomComp_def, orbitalAngMomComp_zero,
      orbitalAngMomComp_one, orbitalAngMomComp_two, partialDerivC_orbitalAngMomComp hf]
    norm_num; ring_nf; simp only [Complex.I_sq]; rw [h01, h02, h12]; ring
  · simp only [Fin.reduceFinMk, orbitalAngMomCross_def, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, Pi.smul_apply, smul_eq_mul, ← orbitalAngMomComp_def, orbitalAngMomComp_zero,
      orbitalAngMomComp_one, orbitalAngMomComp_two, partialDerivC_orbitalAngMomComp hf]
    norm_num; ring_nf; simp only [Complex.I_sq]; rw [h01, h02, h12]; ring

/-- Componentwise commutator identity $[L_x, L_y] f = \mathrm{i} L_z f$. -/
theorem orbitalAngMomComp_comm_zero_one {f : Vec3R → ℂ} {x : Vec3R} (hf : ContDiffAt ℝ 2 f x) :
    orbitalAngMomComp 0 (orbitalAngMomComp 1 f) x -
      orbitalAngMomComp 1 (orbitalAngMomComp 0 f) x = Complex.I * orbitalAngMomComp 2 f x := by
  have h := congr_fun (orbitalAngMomCross_eq_I_smul hf) 2
  simpa [orbitalAngMomCross_def, orbitalAngMomComp_def] using h

/-- Componentwise commutator identity $[L_y, L_z] f = \mathrm{i} L_x f$. -/
theorem orbitalAngMomComp_comm_one_two {f : Vec3R → ℂ} {x : Vec3R} (hf : ContDiffAt ℝ 2 f x) :
    orbitalAngMomComp 1 (orbitalAngMomComp 2 f) x -
      orbitalAngMomComp 2 (orbitalAngMomComp 1 f) x = Complex.I * orbitalAngMomComp 0 f x := by
  have h := congr_fun (orbitalAngMomCross_eq_I_smul hf) 0
  simpa [orbitalAngMomCross_def, orbitalAngMomComp_def] using h

/-- Componentwise commutator identity $[L_z, L_x] f = \mathrm{i} L_y f$. -/
theorem orbitalAngMomComp_comm_two_zero {f : Vec3R → ℂ} {x : Vec3R} (hf : ContDiffAt ℝ 2 f x) :
    orbitalAngMomComp 2 (orbitalAngMomComp 0 f) x -
      orbitalAngMomComp 0 (orbitalAngMomComp 2 f) x = Complex.I * orbitalAngMomComp 1 f x := by
  have h := congr_fun (orbitalAngMomCross_eq_I_smul hf) 1
  simpa [orbitalAngMomCross_def, orbitalAngMomComp_def] using h

private lemma orbitalAngMomComp_add {g h : Vec3R → ℂ} {x : Vec3R}
    (hg : DifferentiableAt ℝ g x) (hh : DifferentiableAt ℝ h x) (k : Fin 3) :
    orbitalAngMomComp k (fun y ↦ g y + h y) x =
      orbitalAngMomComp k g x + orbitalAngMomComp k h x := by
  fin_cases k <;> dsimp
  · simp [orbitalAngMomComp_zero, partialDerivC_add hg hh]; ring
  · simp [orbitalAngMomComp_one, partialDerivC_add hg hh]; ring
  · simp [orbitalAngMomComp_two, partialDerivC_add hg hh]; ring

private lemma orbitalAngMomComp_sub {g h : Vec3R → ℂ} {x : Vec3R}
    (hg : DifferentiableAt ℝ g x) (hh : DifferentiableAt ℝ h x) (k : Fin 3) :
    orbitalAngMomComp k (fun y ↦ g y - h y) x =
      orbitalAngMomComp k g x - orbitalAngMomComp k h x := by
  fin_cases k <;> dsimp
  · simp [orbitalAngMomComp_zero, partialDerivC_sub hg hh]; ring
  · simp [orbitalAngMomComp_one, partialDerivC_sub hg hh]; ring
  · simp [orbitalAngMomComp_two, partialDerivC_sub hg hh]; ring

private lemma orbitalAngMomComp_smul (c : ℂ) {g : Vec3R → ℂ} {x : Vec3R}
    (hg : DifferentiableAt ℝ g x) (k : Fin 3) :
    orbitalAngMomComp k (fun y ↦ c * g y) x = c * orbitalAngMomComp k g x := by
  have hs (i : Fin 3) : partialDerivC i (fun y ↦ c * g y) x = c * partialDerivC i g x := by
    simpa [smul_eq_mul] using partialDerivC_smul_complex c hg i
  fin_cases k <;> dsimp
  · simp [orbitalAngMomComp_zero, hs]; ring
  · simp [orbitalAngMomComp_one, hs]; ring
  · simp [orbitalAngMomComp_two, hs]; ring

private lemma orbitalAngMomComp_congr_nhds {g h : Vec3R → ℂ} {x : Vec3R}
    (hgh : g =ᶠ[𝓝 x] h) (k : Fin 3) :
    orbitalAngMomComp k g x = orbitalAngMomComp k h x := by
  fin_cases k <;> dsimp
  · simp [orbitalAngMomComp_zero, partialDerivC_congr_nhds hgh]
  · simp [orbitalAngMomComp_one, partialDerivC_congr_nhds hgh]
  · simp [orbitalAngMomComp_two, partialDerivC_congr_nhds hgh]

private lemma orbitalAngMomComp_sq_comm_cyc {f : Vec3R → ℂ} {x : Vec3R}
    (hf : ContDiffAt ℝ 3 f x) (a b c : Fin 3) (ε : ℂ)
    (hc : ∀ {g : Vec3R → ℂ} {y : Vec3R}, ContDiffAt ℝ 2 g y →
      orbitalAngMomComp a (orbitalAngMomComp b g) y -
        orbitalAngMomComp b (orbitalAngMomComp a g) y = ε * orbitalAngMomComp c g y) :
    orbitalAngMomComp a (orbitalAngMomComp b (orbitalAngMomComp b f)) x -
      orbitalAngMomComp b (orbitalAngMomComp b (orbitalAngMomComp a f)) x =
        ε * (orbitalAngMomComp c (orbitalAngMomComp b f) x +
          orbitalAngMomComp b (orbitalAngMomComp c f) x) := by
  have hev : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 f y := (hf.of_le (by norm_num)).eventually (by simp)
  have h1 : orbitalAngMomComp a (orbitalAngMomComp b (orbitalAngMomComp b f)) x -
      orbitalAngMomComp b (orbitalAngMomComp a (orbitalAngMomComp b f)) x =
      ε * orbitalAngMomComp c (orbitalAngMomComp b f) x :=
    hc (contDiffAt_orbitalAngMomComp hf b)
  have hnhds : (fun y ↦ orbitalAngMomComp a (orbitalAngMomComp b f) y -
      orbitalAngMomComp b (orbitalAngMomComp a f) y) =ᶠ[𝓝 x]
      fun y ↦ ε * orbitalAngMomComp c f y := by
    filter_upwards [hev] with y hy
    exact hc hy
  have hda : DifferentiableAt ℝ (orbitalAngMomComp a (orbitalAngMomComp b f)) x :=
    differentiableAt_orbitalAngMomComp (contDiffAt_orbitalAngMomComp hf b) a
  have hdb : DifferentiableAt ℝ (orbitalAngMomComp b (orbitalAngMomComp a f)) x :=
    differentiableAt_orbitalAngMomComp (contDiffAt_orbitalAngMomComp hf a) b
  have hdc : DifferentiableAt ℝ (orbitalAngMomComp c f) x :=
    (contDiffAt_orbitalAngMomComp hf c).differentiableAt (by norm_num)
  have h2 : orbitalAngMomComp b (orbitalAngMomComp a (orbitalAngMomComp b f)) x -
      orbitalAngMomComp b (orbitalAngMomComp b (orbitalAngMomComp a f)) x =
      ε * orbitalAngMomComp b (orbitalAngMomComp c f) x := by
    rw [← orbitalAngMomComp_sub hda hdb b, orbitalAngMomComp_congr_nhds hnhds b,
      orbitalAngMomComp_smul ε hdc b]
  linear_combination h1 + h2

/-- Casimir commutation $\mathbf{L}^2 (L_j f) = L_j (\mathbf{L}^2 f)$ for $C^3$ scalar
fields. -/
theorem orbitalAngMomSq_comp_comm {f : Vec3R → ℂ} {x : Vec3R} (hf : ContDiffAt ℝ 3 f x)
    (j : Fin 3) :
    orbitalAngMomSq (orbitalAngMomComp j f) x = orbitalAngMomComp j (orbitalAngMomSq f) x := by
  have hd : ∀ k : Fin 3, DifferentiableAt ℝ (orbitalAngMomComp k (orbitalAngMomComp k f)) x :=
    fun k ↦ differentiableAt_orbitalAngMomComp (contDiffAt_orbitalAngMomComp hf k) k
  rw [orbitalAngMomSq_def, Fin.sum_univ_three]
  have hrhs : orbitalAngMomComp j (orbitalAngMomSq f) x =
      orbitalAngMomComp j (orbitalAngMomComp 0 (orbitalAngMomComp 0 f)) x +
        orbitalAngMomComp j (orbitalAngMomComp 1 (orbitalAngMomComp 1 f)) x +
        orbitalAngMomComp j (orbitalAngMomComp 2 (orbitalAngMomComp 2 f)) x := by
    rw [show orbitalAngMomSq f = fun y ↦ (orbitalAngMomComp 0 (orbitalAngMomComp 0 f) y +
          orbitalAngMomComp 1 (orbitalAngMomComp 1 f) y) +
          orbitalAngMomComp 2 (orbitalAngMomComp 2 f) y by
        ext y; rw [orbitalAngMomSq_def, Fin.sum_univ_three],
      orbitalAngMomComp_add ((hd 0).fun_add (hd 1)) (hd 2) j,
      orbitalAngMomComp_add (hd 0) (hd 1) j]
  rw [hrhs]
  have h01 : ∀ {g : Vec3R → ℂ} {y : Vec3R}, ContDiffAt ℝ 2 g y →
      orbitalAngMomComp 0 (orbitalAngMomComp 1 g) y -
        orbitalAngMomComp 1 (orbitalAngMomComp 0 g) y = Complex.I * orbitalAngMomComp 2 g y :=
    fun {g y} hg ↦ orbitalAngMomComp_comm_zero_one hg
  have h10 : ∀ {g : Vec3R → ℂ} {y : Vec3R}, ContDiffAt ℝ 2 g y →
      orbitalAngMomComp 1 (orbitalAngMomComp 0 g) y -
        orbitalAngMomComp 0 (orbitalAngMomComp 1 g) y = (-Complex.I) * orbitalAngMomComp 2 g y :=
    fun {g y} hg ↦ by linear_combination -(orbitalAngMomComp_comm_zero_one hg)
  have h12 : ∀ {g : Vec3R → ℂ} {y : Vec3R}, ContDiffAt ℝ 2 g y →
      orbitalAngMomComp 1 (orbitalAngMomComp 2 g) y -
        orbitalAngMomComp 2 (orbitalAngMomComp 1 g) y = Complex.I * orbitalAngMomComp 0 g y :=
    fun {g y} hg ↦ orbitalAngMomComp_comm_one_two hg
  have h21 : ∀ {g : Vec3R → ℂ} {y : Vec3R}, ContDiffAt ℝ 2 g y →
      orbitalAngMomComp 2 (orbitalAngMomComp 1 g) y -
        orbitalAngMomComp 1 (orbitalAngMomComp 2 g) y = (-Complex.I) * orbitalAngMomComp 0 g y :=
    fun {g y} hg ↦ by linear_combination -(orbitalAngMomComp_comm_one_two hg)
  have h20 : ∀ {g : Vec3R → ℂ} {y : Vec3R}, ContDiffAt ℝ 2 g y →
      orbitalAngMomComp 2 (orbitalAngMomComp 0 g) y -
        orbitalAngMomComp 0 (orbitalAngMomComp 2 g) y = Complex.I * orbitalAngMomComp 1 g y :=
    fun {g y} hg ↦ orbitalAngMomComp_comm_two_zero hg
  have h02 : ∀ {g : Vec3R → ℂ} {y : Vec3R}, ContDiffAt ℝ 2 g y →
      orbitalAngMomComp 0 (orbitalAngMomComp 2 g) y -
        orbitalAngMomComp 2 (orbitalAngMomComp 0 g) y = (-Complex.I) * orbitalAngMomComp 1 g y :=
    fun {g y} hg ↦ by linear_combination -(orbitalAngMomComp_comm_two_zero hg)
  fin_cases j <;> dsimp
  · have c1 := orbitalAngMomComp_sq_comm_cyc hf 0 1 2 Complex.I h01
    have c2 := orbitalAngMomComp_sq_comm_cyc hf 0 2 1 (-Complex.I) h02
    linear_combination -(c1 + c2)
  · have c0 := orbitalAngMomComp_sq_comm_cyc hf 1 0 2 (-Complex.I) h10
    have c2 := orbitalAngMomComp_sq_comm_cyc hf 1 2 0 Complex.I h12
    linear_combination -(c0 + c2)
  · have c0 := orbitalAngMomComp_sq_comm_cyc hf 2 0 1 Complex.I h20
    have c1 := orbitalAngMomComp_sq_comm_cyc hf 2 1 0 (-Complex.I) h21
    linear_combination -(c0 + c1)

/-- Explicit formula for $\mathbf{L}^2 f$ in terms of Cartesian first and second derivatives. -/
theorem orbitalAngMomSq_eq {f : Vec3R → ℂ} {x : Vec3R} (hf : ContDiffAt ℝ 2 f x) :
    orbitalAngMomSq f x =
      2 * (realToComplexVec x ⬝ᵥ grad3DC f x) +
        (∑ i : Fin 3, ∑ j : Fin 3, (x i : ℂ) * (x j : ℂ) * partialDerivC i (partialDerivC j f) x) -
        (normSqR x : ℂ) * laplacian3DC f x := by
  have h01 := partialDerivC_comm hf 0 1
  have h02 := partialDerivC_comm hf 0 2
  have h12 := partialDerivC_comm hf 1 2
  rw [orbitalAngMomSq_def, Fin.sum_univ_three, orbitalAngMomComp_zero, orbitalAngMomComp_one,
    orbitalAngMomComp_two, partialDerivC_orbitalAngMomComp hf,
    partialDerivC_orbitalAngMomComp hf, partialDerivC_orbitalAngMomComp hf,
    partialDerivC_orbitalAngMomComp hf, partialDerivC_orbitalAngMomComp hf,
    partialDerivC_orbitalAngMomComp hf, dotProduct, Fin.sum_univ_three,
    laplacian3DC_def, Fin.sum_univ_three, normSqR_eq_sum_sq]
  simp only [Fin.sum_univ_three, realToComplexVec_apply, grad3DC_apply, Complex.ofReal_add,
    Complex.ofReal_pow]
  norm_num
  ring_nf
  simp only [Complex.I_sq]
  rw [h01, h02, h12]
  ring

private lemma hasDerivAt_radial_slice {f : Vec3R → ℂ} {u : Vec3R} {t : ℝ}
    (hf : DifferentiableAt ℝ f (t • u)) :
    HasDerivAt (fun s : ℝ ↦ f (s • u)) (realToComplexVec u ⬝ᵥ grad3DC f (t • u)) t := by
  have hline : HasDerivAt (fun s : ℝ ↦ s • u) u t := by
    simpa using (hasDerivAt_id' t).smul_const u
  have hc := hf.hasFDerivAt.comp_hasDerivAt t hline
  refine hc.congr_deriv ?_
  have hu : u = ∑ i : Fin 3, u i • stdBasisR i := by
    ext j; fin_cases j <;> simp [stdBasisR_apply]
  conv_lhs => arg 2; rw [hu]
  rw [map_sum]
  simp only [map_smul, Complex.real_smul, dotProduct, Fin.sum_univ_three, realToComplexVec_apply,
    grad3DC_apply, partialDerivC_def]

/-- Spherical Laplace operator identity:
$\Delta f(\mathbf{x}) = \frac{1}{r^2} \frac{\partial}{\partial r} \left(r^2 \frac{\partial
f}{\partial r}\right) - \frac{\mathbf{L}^2 f(\mathbf{x})}{r^2}$
for any $C^2$ scalar field at $\mathbf{x} \ne 0$. -/
theorem laplacian3DC_eq_radial_sub_angMomSq {f : Vec3R → ℂ} {x : Vec3R}
    (hx : x ≠ 0) (hf : ContDiffAt ℝ 2 f x) :
    laplacian3DC f x =
      (normSqR x : ℂ)⁻¹ * deriv (fun r : ℝ ↦
        (r : ℂ) ^ 2 * deriv (fun s : ℝ ↦ f (s • unitRadialNormal x)) r) (euclidNormR x) -
        (normSqR x : ℂ)⁻¹ * orbitalAngMomSq f x := by
  set u := unitRadialNormal x
  set r₀ := euclidNormR x
  have hr₀_eq : r₀ • u = x := euclidNormR_smul_unitRadialNormal x
  have hr2 : (normSqR x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (normSqR_pos hx).ne'
  have hcont_t : ContinuousAt (fun t : ℝ ↦ t • u) r₀ :=
    continuousAt_id.smul continuousAt_const
  have hev_diff : ∀ᶠ t in 𝓝 r₀, DifferentiableAt ℝ f (t • u) := by
    have h1 : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 f y := hf.eventually (by simp)
    rw [← hr₀_eq] at h1
    filter_upwards [hcont_t.eventually h1] with t ht
    exact ht.differentiableAt (by norm_num)
  have hev_deriv : (fun t : ℝ ↦ (t : ℂ) ^ 2 * deriv (fun s : ℝ ↦ f (s • u)) t) =ᶠ[𝓝 r₀]
      fun t : ℝ ↦ (t : ℂ) ^ 2 * (realToComplexVec u ⬝ᵥ grad3DC f (t • u)) := by
    filter_upwards [hev_diff] with t ht
    rw [(hasDerivAt_radial_slice ht).deriv]
  have hf_comp (i : Fin 3) : HasDerivAt (fun t : ℝ ↦ partialDerivC i f (t • u))
      ((u 0 : ℂ) * partialDerivC 0 (partialDerivC i f) x +
        (u 1 : ℂ) * partialDerivC 1 (partialDerivC i f) x +
        (u 2 : ℂ) * partialDerivC 2 (partialDerivC i f) x) r₀ := by
    have hdi := differentiableAt_partialDerivC hf i
    rw [← hr₀_eq] at hdi
    have h : HasDerivAt (fun t : ℝ ↦ partialDerivC i f (t • u))
        (realToComplexVec u ⬝ᵥ grad3DC (partialDerivC i f) (r₀ • u)) r₀ :=
      hasDerivAt_radial_slice hdi
    rw [hr₀_eq] at h
    simpa [dotProduct, Fin.sum_univ_three, realToComplexVec_apply, grad3DC_apply] using h
  have hgrad : HasDerivAt (fun t : ℝ ↦ realToComplexVec u ⬝ᵥ grad3DC f (t • u))
      (∑ i : Fin 3, (u i : ℂ) * ∑ j : Fin 3, (u j : ℂ) * partialDerivC j (partialDerivC i f) x)
      r₀ := by
    simp only [dotProduct, Fin.sum_univ_three, realToComplexVec_apply, grad3DC_apply]
    exact (((hf_comp 0).const_mul (u 0 : ℂ)).fun_add ((hf_comp 1).const_mul (u 1 : ℂ))).fun_add
      ((hf_comp 2).const_mul (u 2 : ℂ))
  have hsq : HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ 2) (2 * (r₀ : ℂ)) r₀ := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := r₀)).fun_pow 2
  have hprod : HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ 2 * (realToComplexVec u ⬝ᵥ grad3DC f (t • u)))
      (2 * (r₀ : ℂ) * (realToComplexVec u ⬝ᵥ grad3DC f x) +
        (r₀ : ℂ) ^ 2 * (∑ i : Fin 3, (u i : ℂ) *
          ∑ j : Fin 3, (u j : ℂ) * partialDerivC j (partialDerivC i f) x)) r₀ := by
    have h0 := hsq.fun_mul hgrad
    rw [hr₀_eq] at h0
    exact h0
  rw [hev_deriv.deriv_eq, hprod.deriv, orbitalAngMomSq_eq hf]
  have hxu : ∀ i : Fin 3, (r₀ : ℂ) * (u i : ℂ) = (x i : ℂ) := fun i ↦ by
    have hi := congr_fun hr₀_eq i
    simp only [Pi.smul_apply, smul_eq_mul] at hi
    exact_mod_cast hi
  have hnorm_sq : (r₀ : ℂ) ^ 2 = (normSqR x : ℂ) := by
    rw [← Complex.ofReal_pow, euclidNormR_sq]
  have h1 : (2 * (r₀ : ℂ)) * (realToComplexVec u ⬝ᵥ grad3DC f x) =
      2 * (realToComplexVec x ⬝ᵥ grad3DC f x) := by
    simp only [dotProduct, Fin.sum_univ_three, realToComplexVec_apply]
    have h0 := hxu 0; have h1' := hxu 1; have h2 := hxu 2
    linear_combination 2 * grad3DC f x 0 * h0 + 2 * grad3DC f x 1 * h1' + 2 * grad3DC f x 2 * h2
  have h2 : (r₀ : ℂ) ^ 2 * (∑ i : Fin 3, (u i : ℂ) *
      ∑ j : Fin 3, (u j : ℂ) * partialDerivC j (partialDerivC i f) x) =
      ∑ i : Fin 3, ∑ j : Fin 3, (x i : ℂ) * (x j : ℂ) * partialDerivC i (partialDerivC j f) x := by
    simp only [Fin.sum_univ_three]
    have h0 := hxu 0; have h1' := hxu 1; have h2' := hxu 2
    have h01 := partialDerivC_comm hf 0 1
    have h02 := partialDerivC_comm hf 0 2
    have h12 := partialDerivC_comm hf 1 2
    calc (r₀ : ℂ) ^ 2 * ((u 0 : ℂ) * ((u 0 : ℂ) * partialDerivC 0 (partialDerivC 0 f) x +
            (u 1 : ℂ) * partialDerivC 1 (partialDerivC 0 f) x +
            (u 2 : ℂ) * partialDerivC 2 (partialDerivC 0 f) x) +
          (u 1 : ℂ) * ((u 0 : ℂ) * partialDerivC 0 (partialDerivC 1 f) x +
            (u 1 : ℂ) * partialDerivC 1 (partialDerivC 1 f) x +
            (u 2 : ℂ) * partialDerivC 2 (partialDerivC 1 f) x) +
          (u 2 : ℂ) * ((u 0 : ℂ) * partialDerivC 0 (partialDerivC 2 f) x +
            (u 1 : ℂ) * partialDerivC 1 (partialDerivC 2 f) x +
            (u 2 : ℂ) * partialDerivC 2 (partialDerivC 2 f) x))
        = ((r₀ : ℂ) * (u 0 : ℂ)) * ((r₀ : ℂ) * (u 0 : ℂ)) * partialDerivC 0 (partialDerivC 0 f) x +
          ((r₀ : ℂ) * (u 0 : ℂ)) * ((r₀ : ℂ) * (u 1 : ℂ)) * partialDerivC 1 (partialDerivC 0 f) x +
          ((r₀ : ℂ) * (u 0 : ℂ)) * ((r₀ : ℂ) * (u 2 : ℂ)) * partialDerivC 2 (partialDerivC 0 f) x +
          ((r₀ : ℂ) * (u 1 : ℂ)) * ((r₀ : ℂ) * (u 0 : ℂ)) * partialDerivC 0 (partialDerivC 1 f) x +
          ((r₀ : ℂ) * (u 1 : ℂ)) * ((r₀ : ℂ) * (u 1 : ℂ)) * partialDerivC 1 (partialDerivC 1 f) x +
          ((r₀ : ℂ) * (u 1 : ℂ)) * ((r₀ : ℂ) * (u 2 : ℂ)) * partialDerivC 2 (partialDerivC 1 f) x +
          ((r₀ : ℂ) * (u 2 : ℂ)) * ((r₀ : ℂ) * (u 0 : ℂ)) * partialDerivC 0 (partialDerivC 2 f) x +
          ((r₀ : ℂ) * (u 2 : ℂ)) * ((r₀ : ℂ) * (u 1 : ℂ)) * partialDerivC 1 (partialDerivC 2 f) x +
          ((r₀ : ℂ) * (u 2 : ℂ)) * ((r₀ : ℂ) * (u 2 : ℂ)) *
            partialDerivC 2 (partialDerivC 2 f) x := by ring
      _ = _ := by rw [h0, h1', h2', h01, h02, h12]; ring
  rw [h1, h2]
  field_simp [hr2]
  ring

end OrbitalAngularMomentum

/-! ### Section 3: Spherical Coordinates Expression and Ladder Operators -/

section SphericalCoordinatesAndLadders

/-- Spherical coordinate parametrization $(r, \theta, \varphi) \mapsto r \mathbf{e}_r(\theta,
\varphi) \in \mathbb{R}^3$. -/
noncomputable def sphericalPt (r θ φ : ℝ) : Vec3R := r • colatUnitRadial θ φ

theorem sphericalPt_def (r θ φ : ℝ) : sphericalPt r θ φ = r • colatUnitRadial θ φ := by rfl

lemma euclidNormR_sphericalPt {r : ℝ} (hr : 0 ≤ r) (θ φ : ℝ) :
    euclidNormR (sphericalPt r θ φ) = r := by
  rw [sphericalPt_def, euclidNormR_smul_nonneg hr, euclidNormR_def,
    normSqR_def, colatUnitRadial_dot_self, Real.sqrt_one, mul_one]

lemma unitRadialNormal_sphericalPt {r : ℝ} (hr : 0 < r) (θ φ : ℝ) :
    unitRadialNormal (sphericalPt r θ φ) = colatUnitRadial θ φ := by
  rw [unitRadialNormal_def, euclidNormR_sphericalPt hr.le, sphericalPt_def, smul_smul,
    inv_mul_cancel₀ hr.ne', one_smul]

lemma sphericalPt_ne_zero {r : ℝ} (hr : 0 < r) (θ φ : ℝ) : sphericalPt r θ φ ≠ 0 :=
  ne_zero_of_euclidNormR_pos (by rw [euclidNormR_sphericalPt hr.le]; exact hr)

/-- Explicit angular momentum operator in spherical coordinates:
$\mathbf{L}_{\mathrm{sph}} F = -\mathrm{i} \mathbf{e}_\varphi \frac{\partial F}{\partial \theta}
+ \mathrm{i} \frac{\mathbf{e}_\theta}{\sin\theta} \frac{\partial F}{\partial \varphi}$. -/
noncomputable def angMomSpherical (F : ℝ → ℝ → ℂ) (θ φ : ℝ) : Vec3C :=
  (-Complex.I * deriv (fun t ↦ F t φ) θ) • realToComplexVec (colatUnitPhi φ) +
    (Complex.I * (Real.sin θ : ℂ)⁻¹ * deriv (fun p ↦ F θ p) φ) •
      realToComplexVec (colatUnitTheta θ φ)

theorem angMomSpherical_def (F : ℝ → ℝ → ℂ) (θ φ : ℝ) :
    angMomSpherical F θ φ =
      (-Complex.I * deriv (fun t ↦ F t φ) θ) • realToComplexVec (colatUnitPhi φ) +
        (Complex.I * (Real.sin θ : ℂ)⁻¹ * deriv (fun p ↦ F θ p) φ) •
          realToComplexVec (colatUnitTheta θ φ) := by rfl

private lemma hasDerivAt_sphericalPt_theta (r θ φ : ℝ) :
    HasDerivAt (fun t ↦ sphericalPt r t φ) (r • colatUnitTheta θ φ) θ := by
  simpa [sphericalPt_def] using
    (hasDerivAt_const θ r).fun_smul (hasDerivAt_colatUnitRadial_theta θ φ)

private lemma hasDerivAt_sphericalPt_phi (r θ φ : ℝ) :
    HasDerivAt (fun p ↦ sphericalPt r θ p) ((r * Real.sin θ) • colatUnitPhi φ) φ := by
  simpa [sphericalPt_def, smul_smul] using
    (hasDerivAt_const φ r).fun_smul (hasDerivAt_colatUnitRadial_phi θ φ)

private lemma dot_colat_eq_deriv_theta {f : Vec3R → ℂ} {r θ φ : ℝ}
    (hf : DifferentiableAt ℝ f (sphericalPt r θ φ)) :
    (r : ℂ) * (realToComplexVec (colatUnitTheta θ φ) ⬝ᵥ grad3DC f (sphericalPt r θ φ)) =
      deriv (fun t ↦ f (sphericalPt r t φ)) θ := by
  have hd : HasDerivAt (fun t ↦ f (sphericalPt r t φ))
      (fderiv ℝ f (sphericalPt r θ φ) (r • colatUnitTheta θ φ)) θ :=
    hf.hasFDerivAt.comp_hasDerivAt θ (hasDerivAt_sphericalPt_theta r θ φ)
  have hvec : r • colatUnitTheta θ φ =
      ∑ i : Fin 3, (r * colatUnitTheta θ φ i) • stdBasisR i := by
    ext j; fin_cases j <;> simp [stdBasisR_apply]
  have heq : fderiv ℝ f (sphericalPt r θ φ) (r • colatUnitTheta θ φ) =
      (r : ℂ) * (realToComplexVec (colatUnitTheta θ φ) ⬝ᵥ grad3DC f (sphericalPt r θ φ)) := by
    conv_lhs => arg 2; rw [hvec]
    rw [map_sum]
    simp only [map_smul, Complex.real_smul, dotProduct, Fin.sum_univ_three,
      realToComplexVec_apply, grad3DC_apply, partialDerivC_def, Complex.ofReal_mul]
    ring
  rw [hd.deriv, heq]

private lemma dot_colatPhi_eq_deriv_phi {f : Vec3R → ℂ} {r θ φ : ℝ}
    (hf : DifferentiableAt ℝ f (sphericalPt r θ φ)) :
    (r : ℂ) * (Real.sin θ : ℂ) *
        (realToComplexVec (colatUnitPhi φ) ⬝ᵥ grad3DC f (sphericalPt r θ φ)) =
      deriv (fun p ↦ f (sphericalPt r θ p)) φ := by
  have hd : HasDerivAt (fun p ↦ f (sphericalPt r θ p))
      (fderiv ℝ f (sphericalPt r θ φ) ((r * Real.sin θ) • colatUnitPhi φ)) φ :=
    hf.hasFDerivAt.comp_hasDerivAt φ (hasDerivAt_sphericalPt_phi r θ φ)
  have hvec : (r * Real.sin θ) • colatUnitPhi φ =
      ∑ i : Fin 3, ((r * Real.sin θ) * colatUnitPhi φ i) • stdBasisR i := by
    ext j; fin_cases j <;> simp [stdBasisR_apply]
  have heq : fderiv ℝ f (sphericalPt r θ φ) ((r * Real.sin θ) • colatUnitPhi φ) =
      (r : ℂ) * (Real.sin θ : ℂ) *
        (realToComplexVec (colatUnitPhi φ) ⬝ᵥ grad3DC f (sphericalPt r θ φ)) := by
    conv_lhs => arg 2; rw [hvec]
    rw [map_sum]
    simp only [map_smul, Complex.real_smul, dotProduct, Fin.sum_univ_three,
      realToComplexVec_apply, grad3DC_apply, partialDerivC_def, Complex.ofReal_mul]
    ring
  rw [hd.deriv, heq]

private lemma triad_expansion_vec3C (θ φ : ℝ) (v : Vec3C) :
    v = (realToComplexVec (colatUnitRadial θ φ) ⬝ᵥ v) •
          realToComplexVec (colatUnitRadial θ φ) +
        (realToComplexVec (colatUnitTheta θ φ) ⬝ᵥ v) •
          realToComplexVec (colatUnitTheta θ φ) +
        (realToComplexVec (colatUnitPhi φ) ⬝ᵥ v) •
          realToComplexVec (colatUnitPhi φ) := by
  have h1 := congr_arg (fun M : Mat3C ↦ M *ᵥ v) (radial_add_theta_add_phi_dyads θ φ)
  rw [Matrix.one_mulVec, Matrix.add_mulVec, Matrix.add_mulVec] at h1
  have hmul (u : Vec3C) : Matrix.vecMulVec u u *ᵥ v = (u ⬝ᵥ v) • u := by
    ext i
    simp [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Fin.sum_univ_three, mul_comm,
      mul_left_comm]
    ring
  rw [hmul, hmul, hmul] at h1
  exact h1.symm

private lemma smul_cross_vec3C (c : ℂ) (u v : Vec3C) : (c • u) ⨯₃ v = c • (u ⨯₃ v) := by
  ext i; fin_cases i <;> simp [cross_apply]

/-- Explicit spherical-coordinate expression for the orbital angular momentum operator:
$\mathbf{L} f(\mathbf{r}(r,\theta,\varphi)) = -\mathrm{i} \mathbf{e}_\varphi \partial_\theta f
+ \mathrm{i} \frac{\mathbf{e}_\theta}{\sin\theta} \partial_\varphi f$ for $r \ne 0$ and
$\sin\theta \ne 0$. -/
theorem orbitalAngMomOp_eq_angMomSpherical {f : Vec3R → ℂ} {r θ φ : ℝ}
    (hr : r ≠ 0) (hsin : Real.sin θ ≠ 0) (hf : DifferentiableAt ℝ f (sphericalPt r θ φ)) :
    orbitalAngMomOp f (sphericalPt r θ φ) =
      angMomSpherical (fun t p ↦ f (sphericalPt r t p)) θ φ := by
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  have hsC : (Real.sin θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin
  have hd_theta : realToComplexVec (colatUnitTheta θ φ) ⬝ᵥ grad3DC f (sphericalPt r θ φ) =
      (r : ℂ)⁻¹ * deriv (fun t ↦ f (sphericalPt r t φ)) θ := by
    rw [← dot_colat_eq_deriv_theta hf, ← mul_assoc, inv_mul_cancel₀ hrC, one_mul]
  have hd_phi : realToComplexVec (colatUnitPhi φ) ⬝ᵥ grad3DC f (sphericalPt r θ φ) =
      (r : ℂ)⁻¹ * (Real.sin θ : ℂ)⁻¹ * deriv (fun p ↦ f (sphericalPt r θ p)) φ := by
    rw [← dot_colatPhi_eq_deriv_phi hf]
    field_simp [hrC, hsC]
  rw [orbitalAngMomOp_def, sphericalPt_def, realToComplexVec_smul, smul_cross_vec3C]
  conv_lhs =>
    arg 2; arg 2; arg 2
    rw [triad_expansion_vec3C θ φ (grad3DC f (r • colatUnitRadial θ φ))]
  rw [map_add, map_add, map_smul, map_smul, map_smul, cross_self, smul_zero, zero_add,
    ← realToComplexVec_crossProduct, ← realToComplexVec_crossProduct,
    colatUnitRadial_cross_colatUnitTheta, colatUnitRadial_cross_colatUnitPhi,
    realToComplexVec_neg, smul_neg, ← sphericalPt_def, hd_theta, hd_phi]
  ext i
  simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, angMomSpherical_def]
  field_simp [hrC, hsC]
  ring

/-- Raising ladder operator $L_+ f = L_x f + \mathrm{i} L_y f$. -/
noncomputable def angMomPlus (f : Vec3R → ℂ) (x : Vec3R) : ℂ :=
  orbitalAngMomComp 0 f x + Complex.I * orbitalAngMomComp 1 f x

theorem angMomPlus_def (f : Vec3R → ℂ) (x : Vec3R) :
    angMomPlus f x = orbitalAngMomComp 0 f x + Complex.I * orbitalAngMomComp 1 f x := by rfl

/-- Lowering ladder operator $L_- f = L_x f - \mathrm{i} L_y f$. -/
noncomputable def angMomMinus (f : Vec3R → ℂ) (x : Vec3R) : ℂ :=
  orbitalAngMomComp 0 f x - Complex.I * orbitalAngMomComp 1 f x

theorem angMomMinus_def (f : Vec3R → ℂ) (x : Vec3R) :
    angMomMinus f x = orbitalAngMomComp 0 f x - Complex.I * orbitalAngMomComp 1 f x := by rfl

/-- Azimuthal derivative identity $\partial_\varphi f = \mathrm{i} L_z f$. -/
theorem deriv_phi_eq_I_mul_orbitalAngMomZ {f : Vec3R → ℂ} {r θ φ : ℝ}
    (hf : DifferentiableAt ℝ f (sphericalPt r θ φ)) :
    deriv (fun p ↦ f (sphericalPt r θ p)) φ =
      Complex.I * orbitalAngMomComp 2 f (sphericalPt r θ φ) := by
  rw [← dot_colatPhi_eq_deriv_phi hf, orbitalAngMomComp_two, sphericalPt_def, dotProduct,
    Fin.sum_univ_three]
  simp only [realToComplexVec_apply, grad3DC_apply, colatUnitPhi_def, colatUnitRadial_def,
    Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_zero]
  ring_nf
  simp [Complex.I_sq]

/-- Polar derivative ladder identity
$\partial_\theta f = \frac{1}{2} (\mathrm{e}^{-\mathrm{i}\varphi} L_+ f -
\mathrm{e}^{\mathrm{i}\varphi} L_- f)$ for $L_\pm = L_x \pm \mathrm{i} L_y$. -/
theorem deriv_theta_eq_half_ladder {f : Vec3R → ℂ} {r θ φ : ℝ}
    (hf : DifferentiableAt ℝ f (sphericalPt r θ φ)) :
    deriv (fun t ↦ f (sphericalPt r t φ)) θ =
      (1 / 2 : ℂ) * (Complex.exp (-Complex.I * (φ : ℂ)) * angMomPlus f (sphericalPt r θ φ) -
        Complex.exp (Complex.I * (φ : ℂ)) * angMomMinus f (sphericalPt r θ φ)) := by
  rw [← dot_colat_eq_deriv_theta hf, angMomPlus_def, angMomMinus_def, orbitalAngMomComp_zero,
    orbitalAngMomComp_one, sphericalPt_def, dotProduct, Fin.sum_univ_three]
  have hexp1 : Complex.exp (Complex.I * (φ : ℂ)) =
      (Real.cos φ : ℂ) + Complex.I * (Real.sin φ : ℂ) := by
    rw [mul_comm Complex.I (φ : ℂ), Complex.exp_mul_I, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin]; ring
  have hexp2 : Complex.exp (-Complex.I * (φ : ℂ)) =
      (Real.cos φ : ℂ) - Complex.I * (Real.sin φ : ℂ) := by
    rw [show -Complex.I * (φ : ℂ) = ((-φ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  rw [hexp1, hexp2]
  simp only [realToComplexVec_apply, grad3DC_apply, colatUnitTheta_def, colatUnitRadial_def,
    Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, Complex.ofReal_mul, Complex.ofReal_neg]
  have htrig : (Real.cos φ : ℂ) ^ 2 + (Real.sin φ : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq φ
  ring_nf
  simp only [Complex.I_sq]
  rw [eq_sub_of_add_eq' htrig]
  ring

/-- Counterexample showing that the naive operator $L_\pm^{\mathrm{naive}} = L_x \pm L_y$
(omitting $\mathrm{i}$ before $L_y$) violates the polar derivative relation
$\partial_\theta f = \frac{1}{2} (\mathrm{e}^{-\mathrm{i}\varphi} L_+ -
\mathrm{e}^{\mathrm{i}\varphi} L_-)$ on $f(\mathbf{x}) = x_2$ at
$(r, \theta, \varphi) = (1, \pi/2, 0)$. -/
theorem deriv_theta_ne_half_naive_ladder :
    let f : Vec3R → ℂ := fun y ↦ (y 2 : ℂ)
    let x := sphericalPt 1 (π / 2) 0
    let LplusNaive := orbitalAngMomComp 0 f x + orbitalAngMomComp 1 f x
    let LminusNaive := orbitalAngMomComp 0 f x - orbitalAngMomComp 1 f x
    deriv (fun t ↦ f (sphericalPt 1 t 0)) (π / 2) ≠
      (1 / 2 : ℂ) * (Complex.exp (-Complex.I * ((0 : ℝ) : ℂ)) * LplusNaive -
        Complex.exp (Complex.I * ((0 : ℝ) : ℂ)) * LminusNaive) := by
  intro f x LplusNaive LminusNaive
  have hf : DifferentiableAt ℝ f x :=
    Complex.ofRealCLM.differentiableAt.comp x
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2).differentiableAt
  have hx_pt : x = ![1, 0, 0] := by
    ext i; fin_cases i <;> simp [x, sphericalPt_def, colatUnitRadial_def]
  have hp1 : partialDerivC 1 f x = 0 := partialDerivC_coord 2 1 x
  have hp2 : partialDerivC 2 f x = 1 := partialDerivC_coord 2 2 x
  have hp0 : partialDerivC 0 f x = 0 := partialDerivC_coord 2 0 x
  have hL1 : orbitalAngMomComp 1 f x = Complex.I := by
    rw [orbitalAngMomComp_one, hp0, hp2, hx_pt]
    simp
  have hL0 : orbitalAngMomComp 0 f x = 0 := by
    rw [orbitalAngMomComp_zero, hp1, hp2, hx_pt]
    simp
  have hd : deriv (fun t ↦ f (sphericalPt 1 t 0)) (π / 2) = -1 := by
    have hfun : (fun t ↦ f (sphericalPt 1 t 0)) = fun t ↦ (Real.cos t : ℂ) := by
      ext t; simp [f, sphericalPt_def, colatUnitRadial_def]
    rw [hfun]
    have hcos : HasDerivAt (fun t ↦ (Real.cos t : ℂ)) ((-Real.sin (π / 2) : ℝ) : ℂ) (π / 2) := by
      simpa using (Real.hasDerivAt_cos (π / 2)).ofReal_comp
    rw [hcos.deriv, Real.sin_pi_div_two]
    simp
  rw [hd]
  dsimp [LplusNaive, LminusNaive]
  rw [hL0, hL1]
  simp only [mul_zero, Complex.exp_zero, one_mul, zero_add, zero_sub]
  intro heq
  have him := congr_arg Complex.im heq
  norm_num at him

end SphericalCoordinatesAndLadders

end Papers.arxiv_0803_4093
