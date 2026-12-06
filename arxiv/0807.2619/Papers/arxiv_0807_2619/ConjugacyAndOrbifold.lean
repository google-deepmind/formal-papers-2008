module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. G. Barriuso, J. J. Monzon, L. L.
   Sanchez-Soto, A. F. Costa, "Escherlike quasiperiodic heterostructures", arXiv:0807.2619 (v1),
   https://arxiv.org/abs/0807.2619. Original paper copyright (c) 2008 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.ModularCurve.AnalyticGenus
public import PaperLib.Geometry.Orbifold.RiemannSurface
public import PaperLib.NumberTheory.Modular.LevelTwoDomain
public import Papers.arxiv_0807_2619.HyperbolicTiling
public import Papers.arxiv_0807_2619.TransferMatrix
public import TauCeti.Analysis.Complex.Fuchsian.Arithmetic

import Mathlib.Tactic.FinCases
import TauCeti.Analysis.Complex.Fuchsian.LevelOne.Basic
import TauCeti.Analysis.Complex.Fuchsian.LevelOne.Signature
import TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic.Endpoint
import TauCeti.NumberTheory.ModularForms.WithCenter

/-!
# Fuchsian Group Conjugacy to $\Gamma_\theta$, Ideal Domain, and Orbifold Topology

This module establishes the exact group isomorphism and geometric conjugacy between the paper's
Fuchsian group $\langle \mathsf{A}, \mathsf{B} \rangle \le \mathrm{SU}(1,1)$ (`prlv1.tex:255–288`)
and the modular theta subgroup
$\Gamma_\theta = \langle T^2, S \rangle \le \mathrm{SL}(2,\mathbb{Z})$,
computes the exact topological invariants of the quotient 2-orbifold, and documents the cusp-count
discrepancy (`prlv1.tex:427–430`):

1. **Explicit $\mathrm{SL}(2,\mathbb{R})$ conjugacy**: `su11ToUpperHalfPlaneHom` sends
   $\langle \mathsf{A}, \mathsf{B} \rangle$ via conjugation by `gammaThetaConjSL2R` onto
   `ModularGroup.GammaTheta`, identifying `standardIdealTriangle.carrier` with
   `ModularGroup.fdThree` (hyperbolic area $\pi$, `volume_fdThree`, `prlv1.tex:332`).
2. **Exact orbifold invariants of $\mathbb{H} / \Gamma_\theta$**: projective index $3$
   (`gammaTheta_withCenter_index`), covolume $\pi$, $1$ elliptic orbit of order $2$, $0$ elliptic
   orbits of order $3$, **$2$ cusps** ($[\infty]$ and $[1]$, `gammaTheta_cuspCount`), genus $0$
   ($\chi(X(\Gamma_\theta)) = 2$), and orbifold Euler characteristic $-1/2$
   (`gammaTheta_orbifoldEulerChar`).
3. **Cusp-count discrepancy (`prlv1.tex:427–430`)**: disproof of the remark claiming $1$ cusp
   (`prlv1_cusp_count_ne_one` and `prlv1_claimed_signature_not_hyperbolic`, since $(0; [2]; 1)$ has
   orbifold Euler characteristic $+1/2 > 0$), together with the repaired signature $(0; [2]; 2)$
   via `modularRiemannSurfaceSignature` (`prlv1_repaired_signature_isHyperbolic`).

All results in this module are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_0807_2619

open Complex Matrix Matrix.SpecialLinearGroup Matrix.ProjectiveSpecialLinearGroup
  MeasureTheory ModularGroup MulAction Orbifold TauCeti TauCeti.UpperHalfPlane UpperHalfPlane
open scoped MatrixGroups OnePoint

private lemma sl_ext {R : Type*} [CommRing R] {A B : SL(2, R)}
    (h : (A : Matrix (Fin 2) (Fin 2) R) = (B : Matrix (Fin 2) (Fin 2) R)) : A = B :=
  Subtype.ext h

private lemma sl_coe_mul {R : Type*} [CommRing R] (A B : SL(2, R)) :
    ((A * B : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) =
      (A : Matrix (Fin 2) (Fin 2) R) * (B : Matrix (Fin 2) (Fin 2) R) := rfl

private lemma sl_coe_inv {R : Type*} [CommRing R] (A : SL(2, R)) :
    ((A⁻¹ : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) =
      adjugate (A : Matrix (Fin 2) (Fin 2) R) := rfl

private lemma sl_coe_one {R : Type*} [CommRing R] :
    ((1 : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) = 1 := rfl

private lemma sl_coe_neg {R : Type*} [CommRing R] (A : SL(2, R)) :
    ((-A : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) = -(A : Matrix (Fin 2) (Fin 2) R) := rfl

private lemma sl_coe_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (A : SL(2, R)) :
    ((SpecialLinearGroup.map f A : SL(2, S)) : Matrix (Fin 2) (Fin 2) S) =
      (A : Matrix (Fin 2) (Fin 2) R).map f := rfl

private lemma sl_coe_T_zpow (n : ℤ) :
    ((ModularGroup.T ^ n : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = !![1, n; 0, 1] :=
  ModularGroup.coe_T_zpow n

private lemma sl_coe_S :
    ((ModularGroup.S : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = !![0, -1; 1, 0] := rfl

private lemma sl_coe_T :
    ((ModularGroup.T : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 1; 0, 1] := rfl

private lemma sl_S_mul_apply_00 (γ : SL(2, ℤ)) : (ModularGroup.S * γ) 0 0 = -γ 1 0 := by
  rw [sl_coe_mul, sl_coe_S]
  simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma sl_S_mul_apply_10 (γ : SL(2, ℤ)) : (ModularGroup.S * γ) 1 0 = γ 0 0 := by
  rw [sl_coe_mul, sl_coe_S]
  simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma sl_S_T_zpow_mul_apply_00 (q : ℤ) (γ : SL(2, ℤ)) :
    (ModularGroup.S * (ModularGroup.T ^ (2 * (-q)) * γ)) 0 0 = -γ 1 0 := by
  rw [sl_coe_mul, sl_coe_mul, sl_coe_S, sl_coe_T_zpow,
    Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.mul_apply, Fin.sum_univ_two]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Fin.isValue]
  ring

private lemma sl_S_T_zpow_mul_apply_10 (q : ℤ) (γ : SL(2, ℤ)) :
    (ModularGroup.S * (ModularGroup.T ^ (2 * (-q)) * γ)) 1 0 = γ 0 0 - 2 * q * γ 1 0 := by
  rw [sl_coe_mul, sl_coe_mul, sl_coe_S, sl_coe_T_zpow,
    Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.mul_apply, Fin.sum_univ_two]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Fin.isValue]
  ring

/-! ## 1. The Fuchsian Group $\langle \mathsf{A}, \mathsf{B} \rangle$ and $\Gamma_\theta$ -/

/-- Generator $\mathsf{A}$ bundled as an element of `SU11`. -/
noncomputable def su11A : SU11 :=
  ⟨⟨matrixA, det_matrixA⟩, (mem_SU11_iff _).mpr isSU11_matrixA⟩

/-- Generator $\mathsf{B}$ bundled as an element of `SU11`. -/
noncomputable def su11B : SU11 :=
  ⟨⟨matrixB, det_matrixB⟩, (mem_SU11_iff _).mpr isSU11_matrixB⟩

@[simp] lemma su11A_coe :
    ((su11A : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) = matrixA := by rfl

@[simp] lemma su11B_coe :
    ((su11B : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) = matrixB := by rfl

/-- The Fuchsian group $\langle \mathsf{A}, \mathsf{B} \rangle \le \mathrm{SU}(1,1)$ generated by
Eq. (7) (`prlv1.tex:257–280, 326–331`). -/
noncomputable def fuchsianGroupAB : Subgroup SU11 :=
  Subgroup.closure {su11A, su11B}

lemma fuchsianGroupAB_def :
    fuchsianGroupAB = Subgroup.closure {su11A, su11B} := by rfl

/-- Multiplicative group homomorphism `SU11 →* SL(2, ℝ)` acting equivariantly on
`UpperHalfPlane` via `diskToUpperHalfPlane` (`prlv1.tex:203–207`). -/
noncomputable def su11ToUpperHalfPlaneHom : SU11 →* SL(2, ℝ) where
  toFun M :=
    su11ToUpperHalfPlaneSL2R ((M : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ)
      ((mem_SU11_iff _).mp M.2)
  map_one' := by
    apply sl_ext
    rw [su11ToUpperHalfPlaneSL2R_coe, sl_coe_one]
    change !![1, 0; 0, -1] * su11ToRealMatrix (1 : Matrix (Fin 2) (Fin 2) ℂ) *
        !![1, 0; 0, -1] = 1
    rw [su11ToRealMatrix_one, Matrix.mul_one]
    ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  map_mul' M₁ M₂ := by
    apply sl_ext
    rw [sl_coe_mul, su11ToUpperHalfPlaneSL2R_coe,
      su11ToUpperHalfPlaneSL2R_coe, su11ToUpperHalfPlaneSL2R_coe]
    set X₁ : Matrix (Fin 2) (Fin 2) ℂ := ((M₁ : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ)
    set X₂ : Matrix (Fin 2) (Fin 2) ℂ := ((M₂ : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ)
    have hm : (((M₁ * M₂ : SU11) : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) = X₁ * X₂ := rfl
    change !![1, 0; 0, -1] *
        su11ToRealMatrix (((M₁ * M₂ : SU11) : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) *
        !![1, 0; 0, -1] =
      (!![1, 0; 0, -1] * su11ToRealMatrix X₁ * !![1, 0; 0, -1]) *
        (!![1, 0; 0, -1] * su11ToRealMatrix X₂ * !![1, 0; 0, -1])
    rw [hm, su11ToRealMatrix_mul ((mem_SU11_iff _).mp M₁.2) ((mem_SU11_iff _).mp M₂.2)]
    have hd2 : (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℝ) * !![1, 0; 0, -1] = 1 := by
      ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    calc !![1, 0; 0, -1] * (su11ToRealMatrix X₁ * su11ToRealMatrix X₂) * !![1, 0; 0, -1]
        = !![1, 0; 0, -1] * su11ToRealMatrix X₁ *
            (!![1, 0; 0, -1] * !![1, 0; 0, -1]) * su11ToRealMatrix X₂ * !![1, 0; 0, -1] := by
          rw [hd2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = (!![1, 0; 0, -1] * su11ToRealMatrix X₁ * !![1, 0; 0, -1]) *
            (!![1, 0; 0, -1] * su11ToRealMatrix X₂ * !![1, 0; 0, -1]) := by
          simp only [Matrix.mul_assoc]

lemma su11ToUpperHalfPlaneHom_apply_coe (M : SU11) :
    (su11ToUpperHalfPlaneHom M : Matrix (Fin 2) (Fin 2) ℝ) =
      !![1, 0; 0, -1] * su11ToRealMatrix ((M : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) *
        !![1, 0; 0, -1] := by
  rw [su11ToUpperHalfPlaneHom, MonoidHom.coe_mk, OneHom.coe_mk, su11ToUpperHalfPlaneSL2R_coe]

lemma su11ToUpperHalfPlaneHom_injective : Function.Injective su11ToUpperHalfPlaneHom := by
  intro M₁ M₂ h
  have hd2 : (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℝ) * !![1, 0; 0, -1] = 1 := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hmat := congrArg (fun N : SL(2, ℝ) =>
    !![1, 0; 0, -1] * (N : Matrix (Fin 2) (Fin 2) ℝ) * !![1, 0; 0, -1]) h
  rw [su11ToUpperHalfPlaneHom_apply_coe, su11ToUpperHalfPlaneHom_apply_coe] at hmat
  have hreal : su11ToRealMatrix ((M₁ : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) =
      su11ToRealMatrix ((M₂ : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) := by
    calc su11ToRealMatrix ((M₁ : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ)
        = (!![1, 0; 0, -1] * !![1, 0; 0, -1]) *
            su11ToRealMatrix ((M₁ : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) *
            (!![1, 0; 0, -1] * !![1, 0; 0, -1]) := by
          rw [hd2, Matrix.one_mul, Matrix.mul_one]
      _ = !![1, 0; 0, -1] *
            (!![1, 0; 0, -1] * su11ToRealMatrix ((M₁ : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) *
              !![1, 0; 0, -1]) * !![1, 0; 0, -1] := by
          simp only [Matrix.mul_assoc]
      _ = !![1, 0; 0, -1] *
            (!![1, 0; 0, -1] * su11ToRealMatrix ((M₂ : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) *
              !![1, 0; 0, -1]) * !![1, 0; 0, -1] := hmat
      _ = su11ToRealMatrix ((M₂ : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) := by
          calc !![1, 0; 0, -1] *
                (!![1, 0; 0, -1] *
                  su11ToRealMatrix ((M₂ : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) *
                  !![1, 0; 0, -1]) * !![1, 0; 0, -1]
              = (!![1, 0; 0, -1] * !![1, 0; 0, -1]) *
                  su11ToRealMatrix ((M₂ : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) *
                  (!![1, 0; 0, -1] * !![1, 0; 0, -1]) := by
                simp only [Matrix.mul_assoc]
            _ = su11ToRealMatrix ((M₂ : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) := by
                rw [hd2, Matrix.one_mul, Matrix.mul_one]
  have hc := congrArg realMatrixToSU11 hreal
  rw [realMatrixToSU11_su11ToRealMatrix ((mem_SU11_iff _).mp M₁.2),
    realMatrixToSU11_su11ToRealMatrix ((mem_SU11_iff _).mp M₂.2)] at hc
  exact Subtype.ext (Subtype.ext hc)

private lemma real_sqrt3_pos : (0 : ℝ) < Real.sqrt 3 := by positivity
private lemma real_sqrt3_ne_zero : Real.sqrt 3 ≠ 0 := real_sqrt3_pos.ne'
private lemma real_sqrt3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
private lemma real_sqrt_two_sqrt3_pos : 0 < Real.sqrt (2 * Real.sqrt 3) := by positivity
private lemma real_sqrt_two_sqrt3_ne_zero : Real.sqrt (2 * Real.sqrt 3) ≠ 0 :=
  real_sqrt_two_sqrt3_pos.ne'
private lemma real_sqrt_two_sqrt3_sq : Real.sqrt (2 * Real.sqrt 3) ^ 2 = 2 * Real.sqrt 3 :=
  Real.sq_sqrt (by positivity)

/-- Explicit conjugating matrix $C = \frac{1}{\sqrt{2\sqrt{3}}}
\begin{pmatrix} -\sqrt{3} & -\sqrt{3} \\ 1 & -1 \end{pmatrix} \in \mathrm{SL}(2,\mathbb{R})$
sending the upper half-plane image of $\langle \mathsf{A}, \mathsf{B} \rangle$ to
`ModularGroup.GammaTheta`. -/
noncomputable def gammaThetaConjSL2R : SL(2, ℝ) :=
  ⟨(1 / Real.sqrt (2 * Real.sqrt 3)) •
      !![-Real.sqrt 3, -Real.sqrt 3; 1, -1], by
    rw [det_fin_two]
    dsimp
    have hsq := real_sqrt_two_sqrt3_sq
    field_simp [real_sqrt_two_sqrt3_ne_zero]
    nlinarith⟩

private lemma gammaThetaConjSL2R_coe :
    (gammaThetaConjSL2R : Matrix (Fin 2) (Fin 2) ℝ) =
      (1 / Real.sqrt (2 * Real.sqrt 3)) • !![-Real.sqrt 3, -Real.sqrt 3; 1, -1] := by rfl

private lemma gammaThetaConjSL2R_inv_coe :
    ((gammaThetaConjSL2R⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) =
      (1 / Real.sqrt (2 * Real.sqrt 3)) • !![-1, Real.sqrt 3; -1, -Real.sqrt 3] := by
  rw [sl_coe_inv, adjugate_fin_two, gammaThetaConjSL2R_coe]
  ext i j; fin_cases i <;> fin_cases j <;> simp

private lemma gammaThetaConj_scalar_eq :
    (1 / Real.sqrt (2 * Real.sqrt 3)) *
        (1 / Real.sqrt (2 * Real.sqrt 3)) * (1 / Real.sqrt 3) = (1 / 6 : ℝ) := by
  have hsq1 : Real.sqrt (2 * Real.sqrt 3) ^ 2 = 2 * Real.sqrt 3 := real_sqrt_two_sqrt3_sq
  have hsq2 : Real.sqrt 3 ^ 2 = 3 := real_sqrt3_sq
  field_simp [real_sqrt3_ne_zero, real_sqrt_two_sqrt3_ne_zero]
  nlinarith

/-- Exact conjugation sending `su11A` in `SL(2, ℝ)` to `ModularGroup.T ^ (-2 : ℤ)`. -/
theorem gammaThetaConjSL2R_conj_su11A :
    gammaThetaConjSL2R * su11ToUpperHalfPlaneHom su11A * gammaThetaConjSL2R⁻¹ =
      (SpecialLinearGroup.map (Int.castRingHom ℝ)) (ModularGroup.T ^ (-2 : ℤ)) := by
  apply sl_ext
  rw [sl_coe_mul, sl_coe_mul, sl_coe_map]
  have hcast : ((ModularGroup.T ^ (-2 : ℤ) : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ).map
      (Int.castRingHom ℝ) = !![1, -2; 0, 1] := by
    rw [sl_coe_T_zpow]
    ext a b; fin_cases a <;> fin_cases b <;> simp
  rw [hcast, gammaThetaConjSL2R_coe, gammaThetaConjSL2R_inv_coe,
    su11ToUpperHalfPlaneHom_apply_coe, su11A_coe]
  have hA_real : su11ToRealMatrix matrixA =
      !![1 + 1 / Real.sqrt 3, 1 / Real.sqrt 3; -1 / Real.sqrt 3, 1 - 1 / Real.sqrt 3] := by
    rw [su11ToRealMatrix_def, matrixA_apply_zero_zero, matrixA_apply_zero_one]
    have hreI : (Complex.I / (Real.sqrt 3 : ℂ)).re = 0 := by simp
    have himI : (Complex.I / (Real.sqrt 3 : ℂ)).im = 1 / Real.sqrt 3 := by
      simp [Complex.div_ofReal_im]
    have hre1 : (1 / (Real.sqrt 3 : ℂ)).re = 1 / Real.sqrt 3 := by
      rw [show (1 : ℂ) / (Real.sqrt 3 : ℂ) = ((1 / Real.sqrt 3 : ℝ) : ℂ) by push_cast; rfl,
        Complex.ofReal_re]
    have him1 : (1 / (Real.sqrt 3 : ℂ)).im = 0 := by simp
    ext a b; fin_cases a <;> fin_cases b <;> dsimp <;>
      simp only [hreI, himI, hre1, him1] <;> ring
  have hA : !![1, 0; 0, -1] * su11ToRealMatrix matrixA * !![1, 0; 0, -1] =
      (1 / Real.sqrt 3) • !![Real.sqrt 3 + 1, -1; 1, Real.sqrt 3 - 1] := by
    rw [hA_real]
    ext a b
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul]
    fin_cases a <;> fin_cases b <;> dsimp <;> (field_simp [real_sqrt3_ne_zero]; ring)
  rw [hA, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
    smul_smul, smul_smul, gammaThetaConj_scalar_eq]
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul]
  fin_cases i <;> fin_cases j <;> (dsimp; ring_nf)
  all_goals (simp only [real_sqrt3_sq]; norm_num)

/-- Exact conjugation sending `su11B` in `SL(2, ℝ)` to `ModularGroup.S`. -/
theorem gammaThetaConjSL2R_conj_su11B :
    gammaThetaConjSL2R * su11ToUpperHalfPlaneHom su11B * gammaThetaConjSL2R⁻¹ =
      (SpecialLinearGroup.map (Int.castRingHom ℝ)) ModularGroup.S := by
  apply sl_ext
  rw [sl_coe_mul, sl_coe_mul, sl_coe_map, sl_coe_S]
  rw [gammaThetaConjSL2R_coe, gammaThetaConjSL2R_inv_coe,
    su11ToUpperHalfPlaneHom_apply_coe, su11B_coe]
  have hB_real : su11ToRealMatrix matrixB =
      !![-1 / Real.sqrt 3, 2 / Real.sqrt 3; -2 / Real.sqrt 3, 1 / Real.sqrt 3] := by
    rw [su11ToRealMatrix_def, matrixB_apply_zero_zero, matrixB_apply_zero_one]
    have hre2I : (2 * Complex.I / (Real.sqrt 3 : ℂ)).re = 0 := by simp
    have him2I : (2 * Complex.I / (Real.sqrt 3 : ℂ)).im = 2 / Real.sqrt 3 := by
      simp [Complex.div_ofReal_im]
    have hre1 : (-1 / (Real.sqrt 3 : ℂ)).re = -1 / Real.sqrt 3 := by
      rw [show (-1 : ℂ) / (Real.sqrt 3 : ℂ) = ((-1 / Real.sqrt 3 : ℝ) : ℂ) by push_cast; rfl,
        Complex.ofReal_re]
    have him1 : (-1 / (Real.sqrt 3 : ℂ)).im = 0 := by simp
    ext a b; fin_cases a <;> fin_cases b <;> dsimp <;>
      simp only [hre2I, him2I, hre1, him1] <;> ring
  have hB : !![1, 0; 0, -1] * su11ToRealMatrix matrixB * !![1, 0; 0, -1] =
      (1 / Real.sqrt 3) • !![-1, -2; 2, 1] := by
    rw [hB_real]
    ext a b
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul]
    fin_cases a <;> fin_cases b <;> dsimp <;> (field_simp [real_sqrt3_ne_zero]; ring)
  rw [hB, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
    smul_smul, smul_smul, gammaThetaConj_scalar_eq]
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul,
    Matrix.map_apply, Int.coe_castRingHom]
  fin_cases i <;> fin_cases j <;> (dsimp; ring_nf)
  simp only [real_sqrt3_sq]; norm_num

private lemma exists_rounded_even_multiple_lt (a c : ℤ) (hc : c ≠ 0)
    (hpar : ¬ (2 ∣ a ∧ 2 ∣ c) ∧ ¬ (2 ∣ a - c)) :
    ∃ q : ℤ, |a - 2 * q * c| < |c| := by
  have hdiv : ∃ r k : ℤ, a = 2 * k * c + r ∧ |r| ≤ |c| := by
    let k0 : ℤ := a / (2 * c)
    let r0 : ℤ := a % (2 * c)
    have hmod := Int.emod_add_mul_ediv a (2 * c)
    have hr0_nonneg : 0 ≤ r0 := Int.emod_nonneg a (mul_ne_zero two_ne_zero hc)
    have hr0_lt : r0 < 2 * |c| := by
      have := Int.emod_lt_abs a (mul_ne_zero two_ne_zero hc)
      rwa [abs_mul, abs_of_pos (by norm_num : (0 : ℤ) < 2)] at this
    rcases le_total r0 |c| with hle | hgt
    · exact ⟨r0, k0, by linear_combination -hmod, by rwa [abs_of_nonneg hr0_nonneg]⟩
    · rcases le_or_gt 0 c with hc0 | hc0
      · refine ⟨r0 - 2 * c, k0 + 1, by linear_combination -hmod, ?_⟩
        rw [abs_of_nonneg hc0] at hgt hr0_lt ⊢; rw [abs_of_nonpos (by omega)]; omega
      · refine ⟨r0 + 2 * c, k0 - 1, by linear_combination -hmod, ?_⟩
        rw [abs_of_neg hc0] at hgt hr0_lt ⊢; rw [abs_of_nonpos (by omega)]; omega
  rcases hdiv with ⟨r, k, ha_eq, hr_le⟩
  refine ⟨k, ?_⟩
  have hr_eq : a - 2 * k * c = r := by linear_combination ha_eq
  rw [hr_eq]
  rcases lt_or_eq_of_le hr_le with hlt | heq
  · exact hlt
  · exfalso
    rcases abs_eq (by positivity : (0 : ℤ) ≤ |c|) |>.mp heq with rfl | hneg
    · have hc_eq : a = (2 * k + 1) * c ∨ a = (2 * k - 1) * c := by
        rcases le_or_gt 0 c with hc0 | hc0
        · left; rw [abs_of_nonneg hc0] at ha_eq; linear_combination ha_eq
        · right; rw [abs_of_neg hc0] at ha_eq; linear_combination ha_eq
      rcases hc_eq with ha' | ha'
      · exact hpar.2 ⟨k * c, by linear_combination ha'⟩
      · exact hpar.2 ⟨(k - 1) * c, by linear_combination ha'⟩
    · have hc_eq : a = (2 * k - 1) * c ∨ a = (2 * k + 1) * c := by
        rcases le_or_gt 0 c with hc0 | hc0
        · left; rw [abs_of_nonneg hc0] at hneg; linear_combination ha_eq + hneg
        · right; rw [abs_of_neg hc0] at hneg; linear_combination ha_eq + hneg
      rcases hc_eq with ha' | ha'
      · exact hpar.2 ⟨(k - 1) * c, by linear_combination ha'⟩
      · exact hpar.2 ⟨k * c, by linear_combination ha'⟩

private lemma opp_parity_of_mem_GammaTheta {g : SL(2, ℤ)} (hg : g ∈ ModularGroup.GammaTheta) :
    ¬ (2 ∣ g 0 0 ∧ 2 ∣ g 1 0) ∧ ¬ (2 ∣ g 0 0 - g 1 0) := by
  have hdet := g.det_coe; rw [det_fin_two] at hdet
  rcases (ModularGroup.mem_GammaTheta_iff.mp hg) with ⟨h00, h11⟩ | ⟨h01, h10⟩
  · refine ⟨fun ⟨_, h10⟩ => ?_, fun hsub => ?_⟩
    · have h2 : (2 : ℤ) ∣ g 0 0 * g 1 1 - g 0 1 * g 1 0 :=
        dvd_sub (dvd_mul_of_dvd_left h00 _) (dvd_mul_of_dvd_right h10 _)
      rw [hdet] at h2; omega
    · rcases h00 with ⟨k, hk⟩
      have : (2 : ℤ) ∣ g 1 0 := by rcases hsub with ⟨m, hm⟩; exact ⟨k - m, by omega⟩
      have h2 : (2 : ℤ) ∣ g 0 0 * g 1 1 - g 0 1 * g 1 0 :=
        dvd_sub (dvd_mul_of_dvd_left ⟨k, hk⟩ _) (dvd_mul_of_dvd_right this _)
      rw [hdet] at h2; omega
  · refine ⟨fun ⟨h00, _⟩ => ?_, fun hsub => ?_⟩
    · have h2 : (2 : ℤ) ∣ g 0 0 * g 1 1 - g 0 1 * g 1 0 :=
        dvd_sub (dvd_mul_of_dvd_left h00 _) (dvd_mul_of_dvd_left h01 _)
      rw [hdet] at h2; omega
    · rcases h10 with ⟨k, hk⟩
      have h00 : (2 : ℤ) ∣ g 0 0 := by rcases hsub with ⟨m, hm⟩; exact ⟨m + k, by omega⟩
      have h2 : (2 : ℤ) ∣ g 0 0 * g 1 1 - g 0 1 * g 1 0 :=
        dvd_sub (dvd_mul_of_dvd_left h00 _) (dvd_mul_of_dvd_left h01 _)
      rw [hdet] at h2; omega

/-- Every element of `ModularGroup.GammaTheta` is generated by `T ^ 2` and `S`
(`prlv1.tex:255–288`). -/
theorem closure_T_sq_S_eq_GammaTheta :
    Subgroup.closure {ModularGroup.T ^ (2 : ℤ), ModularGroup.S} = ModularGroup.GammaTheta := by
  refine le_antisymm ?_ ?_
  · rw [Subgroup.closure_le]
    rintro g (rfl | rfl)
    · exact ModularGroup.T_sq_mem_GammaTheta
    · exact ModularGroup.S_mem_GammaTheta
  · set H : Subgroup SL(2, ℤ) := Subgroup.closure {ModularGroup.T ^ (2 : ℤ), ModularGroup.S}
    have hT2 : ModularGroup.T ^ (2 : ℤ) ∈ H := Subgroup.subset_closure (Or.inl rfl)
    have hS : ModularGroup.S ∈ H := Subgroup.subset_closure (Or.inr rfl)
    have hneg1 : (-1 : SL(2, ℤ)) ∈ H := by
      have hSS : ModularGroup.S * ModularGroup.S = -1 := by
        apply sl_ext; rw [sl_coe_mul, sl_coe_S, sl_coe_neg, sl_coe_one]
        ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      rw [← hSS]; exact H.mul_mem hS hS
    have hT2k : ∀ k : ℤ, ModularGroup.T ^ (2 * k) ∈ H := fun k => by
      rw [_root_.zpow_mul]; exact H.zpow_mem hT2 k
    have main : ∀ n : ℕ, ∀ g : SL(2, ℤ), g ∈ ModularGroup.GammaTheta → (g 1 0).natAbs ≤ n →
        g ∈ H := by
      intro n
      induction n with
      | zero =>
        intro g hg h0
        have hc0 : g 1 0 = 0 := by omega
        have hdet := g.det_coe; rw [det_fin_two] at hdet
        have hc0' : (g : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 0 := hc0
        rw [hc0', mul_zero, sub_zero] at hdet
        have hb2 : 2 ∣ g 0 1 := by
          rcases (ModularGroup.mem_GammaTheta_iff.mp hg) with ⟨ha, _⟩ | ⟨hb, _⟩
          · exfalso
            rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hdet with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
              omega
          · exact hb
        rcases hb2 with ⟨k, hk⟩
        rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hdet with ⟨ha, hd⟩ | ⟨ha, hd⟩
        · have hg_eq : g = ModularGroup.T ^ (2 * k) := by
            apply sl_ext; rw [sl_coe_T_zpow]
            ext i j; fin_cases i <;> fin_cases j <;> simp [ha, hc0', hd, hk]
          rw [hg_eq]; exact hT2k k
        · have hg_eq : g = -1 * ModularGroup.T ^ (-2 * k) := by
            apply sl_ext; rw [sl_coe_mul, sl_coe_neg, sl_coe_one, sl_coe_T_zpow]
            ext i j; fin_cases i <;> fin_cases j <;> simp [ha, hc0', hd, hk]
          rw [hg_eq, show (-2 : ℤ) * k = 2 * (-k) by ring]
          exact H.mul_mem hneg1 (hT2k (-k))
      | succ n ih =>
        intro g hg hle
        by_cases hlt : (g 1 0).natAbs ≤ n
        · exact ih g hg hlt
        · have hne0 : g 1 0 ≠ 0 := by omega
          by_cases hab : |g 0 0| < |g 1 0|
          · let g' := ModularGroup.S * g
            have hg' : g' ∈ ModularGroup.GammaTheta :=
              ModularGroup.GammaTheta.mul_mem ModularGroup.S_mem_GammaTheta hg
            have hnat : (g' 1 0).natAbs ≤ n := by
              have hc : g' 1 0 = g 0 0 := sl_S_mul_apply_10 g
              have hlt_abs : (g 0 0).natAbs < (g 1 0).natAbs := by zify; exact hab
              rw [hc]; omega
            have hmem := ih g' hg' hnat
            simpa [g', mul_assoc] using H.mul_mem (H.inv_mem hS) hmem
          · obtain ⟨q, hq⟩ := exists_rounded_even_multiple_lt (g 0 0) (g 1 0) hne0
              (opp_parity_of_mem_GammaTheta hg)
            have hT2q : ModularGroup.T ^ (2 * (-q)) ∈ ModularGroup.GammaTheta := by
              rw [_root_.zpow_mul]
              exact ModularGroup.GammaTheta.zpow_mem ModularGroup.T_sq_mem_GammaTheta _
            let g' := ModularGroup.S * (ModularGroup.T ^ (2 * (-q)) * g)
            have hg' : g' ∈ ModularGroup.GammaTheta :=
              ModularGroup.GammaTheta.mul_mem ModularGroup.S_mem_GammaTheta
                (ModularGroup.GammaTheta.mul_mem hT2q hg)
            have hnat : (g' 1 0).natAbs ≤ n := by
              have hc : g' 1 0 = g 0 0 - 2 * q * g 1 0 := sl_S_T_zpow_mul_apply_10 q g
              have hlt_abs : (g' 1 0).natAbs < (g 1 0).natAbs := by
                zify; rw [hc]; exact hq
              omega
            have hmem := ih g' hg' hnat
            have hrec : g = (ModularGroup.T ^ (2 * q)) * (ModularGroup.S⁻¹ * g') := by
              dsimp [g']
              rw [← mul_assoc ModularGroup.S⁻¹ ModularGroup.S, inv_mul_cancel, one_mul,
                ← mul_assoc, ← _root_.zpow_add, show 2 * q + 2 * (-q) = 0 by ring,
                zpow_zero, one_mul]
            rw [hrec]; exact H.mul_mem (hT2k q) (H.mul_mem (H.inv_mem hS) hmem)
    exact fun g hg => main (g 1 0).natAbs g hg le_rfl

/-- Exact conjugacy theorem: under `su11ToUpperHalfPlaneHom` followed by conjugation by
`gammaThetaConjSL2R`, the image of `fuchsianGroupAB` equals `ModularGroup.GammaTheta` inside
`SL(2, ℝ)` (`prlv1.tex:255–288, 427–430`). -/
theorem map_fuchsianGroupAB_conj_eq_GammaTheta :
    (fuchsianGroupAB.map su11ToUpperHalfPlaneHom).map
        (MulAut.conj gammaThetaConjSL2R).toMonoidHom =
      ModularGroup.GammaTheta.map (SpecialLinearGroup.map (Int.castRingHom ℝ)) := by
  let φ : SU11 →* SL(2, ℝ) :=
    (MulAut.conj gammaThetaConjSL2R).toMonoidHom.comp su11ToUpperHalfPlaneHom
  rw [Subgroup.map_map]
  change fuchsianGroupAB.map φ =
    ModularGroup.GammaTheta.map (SpecialLinearGroup.map (Int.castRingHom ℝ))
  rw [fuchsianGroupAB_def, MonoidHom.map_closure, ← closure_T_sq_S_eq_GammaTheta,
    MonoidHom.map_closure]
  refine le_antisymm ?_ ?_ <;> rw [Subgroup.closure_le]
  · rintro g ⟨x, rfl | rfl, rfl⟩
    · have hmem : (SpecialLinearGroup.map (Int.castRingHom ℝ)) (ModularGroup.T ^ (2 : ℤ)) ∈
          Subgroup.closure ((SpecialLinearGroup.map (Int.castRingHom ℝ)) ''
            {ModularGroup.T ^ (2 : ℤ), ModularGroup.S}) :=
        Subgroup.subset_closure ⟨ModularGroup.T ^ (2 : ℤ), Or.inl rfl, rfl⟩
      have hinv := Subgroup.inv_mem _ hmem
      have hpow : (SpecialLinearGroup.map (Int.castRingHom ℝ)) (ModularGroup.T ^ (2 : ℤ))⁻¹ =
          φ su11A := by
        rw [← _root_.zpow_neg]
        exact gammaThetaConjSL2R_conj_su11A.symm
      rwa [← map_inv, hpow] at hinv
    · exact Subgroup.subset_closure
        ⟨ModularGroup.S, Or.inr rfl, gammaThetaConjSL2R_conj_su11B.symm⟩
  · rintro g ⟨x, rfl | rfl, rfl⟩
    · have hA_mem : φ su11A ∈ Subgroup.closure (φ '' {su11A, su11B}) :=
        Subgroup.subset_closure ⟨su11A, Or.inl rfl, rfl⟩
      have hinv := Subgroup.inv_mem _ hA_mem
      have hpow : (SpecialLinearGroup.map (Int.castRingHom ℝ)) (ModularGroup.T ^ (2 : ℤ)) =
          (φ su11A)⁻¹ := by
        have hcon := congrArg Inv.inv gammaThetaConjSL2R_conj_su11A
        simpa [φ, ← map_inv, _root_.zpow_neg] using hcon.symm
      rwa [hpow]
    · exact Subgroup.subset_closure ⟨su11B, Or.inr rfl, gammaThetaConjSL2R_conj_su11B⟩

/-- Every point of `ModularGroup.fdThree` lies in `standardIdealTriangle.carrier`, and
conversely: the fundamental domain $\mathcal{F}_3$ of $\Gamma_\theta$ is literally the ideal
triangle with vertices $-1, 1, \infty$ (`prlv1.tex:326–332`). -/
theorem fdThree_eq_standardIdealTriangle_carrier :
    ModularGroup.fdThree = standardIdealTriangle.carrier := by
  ext z
  rw [ModularGroup.mem_fdThree_iff', ConvexPolygon.mem_carrier_iff_sideForm_nonpos]
  have hv0 : standardIdealTriangle.vertex 0 = .inr ((-1 : ℝ) : OnePoint ℝ) :=
    standardIdealTriangle_vertex_zero
  have hv1 : standardIdealTriangle.vertex 1 = .inr ((1 : ℝ) : OnePoint ℝ) :=
    standardIdealTriangle_vertex_one
  have hv2 : standardIdealTriangle.vertex 2 = .inr (∞ : OnePoint ℝ) :=
    standardIdealTriangle_vertex_two
  have h0_smul : standardIdealTriangle.sideGeodesic 0 • ((0 : ℝ) : OnePoint ℝ) =
      ((-1 : ℝ) : OnePoint ℝ) ∧
      standardIdealTriangle.sideGeodesic 0 • (∞ : OnePoint ℝ) = ((1 : ℝ) : OnePoint ℝ) := by
    have h := standardIdealTriangle.isGeodesicFromTo_sideGeodesic 0
    rw [hv0, show (0 + 1 : Fin 3) = 1 from rfl, hv1] at h
    exact isGeodesicFromTo_inr_inr.mp h
  have h1_smul : standardIdealTriangle.sideGeodesic 1 • ((0 : ℝ) : OnePoint ℝ) =
      ((1 : ℝ) : OnePoint ℝ) ∧
      standardIdealTriangle.sideGeodesic 1 • (∞ : OnePoint ℝ) = (∞ : OnePoint ℝ) := by
    have h := standardIdealTriangle.isGeodesicFromTo_sideGeodesic 1
    rw [hv1, show (1 + 1 : Fin 3) = 2 from rfl, hv2] at h
    exact isGeodesicFromTo_inr_inr.mp h
  have h2_smul : standardIdealTriangle.sideGeodesic 2 • ((0 : ℝ) : OnePoint ℝ) =
      (∞ : OnePoint ℝ) ∧
      standardIdealTriangle.sideGeodesic 2 • (∞ : OnePoint ℝ) = ((-1 : ℝ) : OnePoint ℝ) := by
    have h := standardIdealTriangle.isGeodesicFromTo_sideGeodesic 2
    rw [hv2, show (2 + 1 : Fin 3) = 0 from rfl, hv0] at h
    exact isGeodesicFromTo_inr_inr.mp h
  have hsf0 : sideForm (standardIdealTriangle.sideGeodesic 0) (z : ℂ) ≤ 0 ↔
      1 ≤ Complex.normSq (z : ℂ) := by
    obtain ⟨κ, hκ, hsf⟩ := exists_sideForm_eq_of_smul_zero_of_smul_infty h0_smul.1 h0_smul.2
    have hval := hsf (z : ℂ)
    have h1 : ((1 : ℝ) - (-1 : ℝ)) = 2 := by norm_num
    have h2 : (((-1 : ℝ) + (1 : ℝ)) / 2 : ℝ) = 0 := by norm_num
    rw [h1, h2] at hval
    simp only [Complex.ofReal_zero, sub_zero] at hval
    rw [hval]
    have hc : 0 < κ * 2 := by linarith
    constructor <;> intro h <;> nlinarith
  have hsf1 : sideForm (standardIdealTriangle.sideGeodesic 1) (z : ℂ) = z.re - 1 :=
    sideForm_eq_of_smul_infty_eq_infty h1_smul.1 h1_smul.2 (z : ℂ)
  have hsf2 : sideForm (standardIdealTriangle.sideGeodesic 2) (z : ℂ) = -1 - z.re :=
    sideForm_eq_of_smul_zero_eq_infty h2_smul.1 h2_smul.2 (z : ℂ)
  constructor
  · rintro ⟨hn, hl, hr⟩ i
    fin_cases i
    · exact hsf0.mpr hn
    · change sideForm (standardIdealTriangle.sideGeodesic 1) (z : ℂ) ≤ 0
      rw [hsf1]; linarith
    · change sideForm (standardIdealTriangle.sideGeodesic 2) (z : ℂ) ≤ 0
      rw [hsf2]; linarith
  · intro h
    exact ⟨hsf0.mp (h 0), by linarith [hsf2 ▸ h 2], by linarith [hsf1 ▸ h 1]⟩

/-- The fundamental domain `ModularGroup.fdThree` of $\Gamma_\theta$ has hyperbolic area $\pi$
(`prlv1.tex:332`). -/
theorem volume_fdThree : volume ModularGroup.fdThree = ENNReal.ofReal Real.pi := by
  rw [fdThree_eq_standardIdealTriangle_carrier, volume_standardIdealTriangle]

/-- `gammaThetaConjSL2R` maps the Cayley upper-half-plane fixed point of $\mathsf{B}$ to $i$. -/
theorem gammaThetaConjSL2R_smul_cayley_fixedPointB :
    gammaThetaConjSL2R •
      diskToUpperHalfPlane (Complex.UnitDisc.mk diskFixedPointB
        ((mem_openUnitDisk_iff diskFixedPointB).mp diskFixedPointB_mem_openUnitDisk)) =
      UpperHalfPlane.I := by
  apply UpperHalfPlane.coe_injective
  rw [UpperHalfPlane.coe_specialLinearGroup_apply, coe_diskToUpperHalfPlane,
    UpperHalfPlane.coe_I]
  simp only [Complex.UnitDisc.coe_mk]
  have hz : Complex.I * (1 + diskFixedPointB) / (1 - diskFixedPointB) =
      -(1 : ℂ) / 2 + Complex.I * ((Real.sqrt 3 : ℂ) / 2) := by
    rw [diskFixedPointB_def]
    have hden : (1 : ℂ) - Complex.I * (2 - (Real.sqrt 3 : ℂ)) ≠ 0 := by
      intro h0
      have him := congrArg Complex.im h0
      simp at him
      have hsq : Real.sqrt 3 ^ 2 = 3 := real_sqrt3_sq
      nlinarith
    rw [div_eq_iff hden]
    ring_nf
    simp only [Complex.I_sq, ← Complex.ofReal_pow, real_sqrt3_sq, Complex.ofReal_ofNat]
    ring
  rw [hz]
  simp only [gammaThetaConjSL2R_coe, Algebra.algebraMap_self, RingHom.id_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  push_cast
  have hs0 : (Real.sqrt (2 * Real.sqrt 3) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr real_sqrt_two_sqrt3_ne_zero
  rw [div_eq_iff]
  · field_simp [hs0]
    ring_nf
    simp only [Complex.I_sq, ← Complex.ofReal_pow, real_sqrt3_sq, Complex.ofReal_ofNat]
    ring
  · intro h0
    have him := congrArg Complex.im h0
    simp at him

/-- `gammaThetaConjSL2R` maps the Cayley boundary points $(1, -(2+\sqrt{3}), -(2-\sqrt{3}))$ of
the ideal vertices $(-i, e^{i\pi/6}, e^{i 5\pi/6})$ to $(\infty, -1, 1)$
(`prlv1.tex:328–332`). -/
theorem gammaThetaConjSL2R_smul_idealVertices :
    (gammaThetaConjSL2R : PSL(2, ℝ)) • ((1 : ℝ) : OnePoint ℝ) = ∞ ∧
    (gammaThetaConjSL2R : PSL(2, ℝ)) • ((-(2 + Real.sqrt 3) : ℝ) : OnePoint ℝ) =
      ((-1 : ℝ) : OnePoint ℝ) ∧
    (gammaThetaConjSL2R : PSL(2, ℝ)) • ((-(2 - Real.sqrt 3) : ℝ) : OnePoint ℝ) =
      ((1 : ℝ) : OnePoint ℝ) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [OnePoint.pslMk_smul, OnePoint.smul_some_eq_infty_iff]
    simp [Matrix.SpecialLinearGroup.coe_GL_coe_matrix, gammaThetaConjSL2R_coe]
  · rw [OnePoint.pslMk_smul, OnePoint.smul_some_eq_ite]
    have hden : (1 : ℝ) / Real.sqrt (2 * Real.sqrt 3) * 1 * -(2 + Real.sqrt 3) +
        (1 : ℝ) / Real.sqrt (2 * Real.sqrt 3) * (-1) ≠ 0 := by
      have hpos : 0 < Real.sqrt 3 := real_sqrt3_pos
      have hs0 := real_sqrt_two_sqrt3_pos
      nlinarith [mul_pos (one_div_pos.mpr hs0) (show 0 < 3 + Real.sqrt 3 by linarith)]
    simp only [Matrix.SpecialLinearGroup.coe_GL_coe_matrix, gammaThetaConjSL2R_coe,
      Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [ite_eq_right_iff.mpr fun h => absurd h hden]
    congr 1
    rw [div_eq_iff hden]
    ring_nf; rw [real_sqrt3_sq]; ring
  · rw [OnePoint.pslMk_smul, OnePoint.smul_some_eq_ite]
    have hden : (1 : ℝ) / Real.sqrt (2 * Real.sqrt 3) * 1 * -(2 - Real.sqrt 3) +
        (1 : ℝ) / Real.sqrt (2 * Real.sqrt 3) * (-1) ≠ 0 := by
      have hlt : Real.sqrt 3 < 2 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      intro h0
      have hmul := congrArg (· * Real.sqrt (2 * Real.sqrt 3)) h0
      field_simp [real_sqrt_two_sqrt3_ne_zero] at hmul
      linarith
    simp only [Matrix.SpecialLinearGroup.coe_GL_coe_matrix, gammaThetaConjSL2R_coe,
      Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [ite_eq_right_iff.mpr fun h => absurd h hden]
    congr 1
    rw [div_eq_iff hden]
    ring_nf; rw [real_sqrt3_sq]; ring

/-! ## 2. Exact Orbifold Topology of $\mathbb{H} / \Gamma_\theta$ and Cusp-Count Note -/

/-- Effective Fuchsian image $\overline{\Gamma}_\theta \le \mathrm{PSL}(2,\mathbb{R})$. -/
noncomputable def gammaThetaEffective : Subgroup PSL(2, ℝ) :=
  ModularGroup.GammaTheta.map sl2zToPSL2R

lemma gammaThetaEffective_def :
    gammaThetaEffective = ModularGroup.GammaTheta.map sl2zToPSL2R := by rfl

local instance instGammaThetaFiniteIndex : ModularGroup.GammaTheta.FiniteIndex :=
  ⟨by rw [ModularGroup.index_GammaTheta]; norm_num⟩

/-- `gammaThetaEffective` is a cofinite Fuchsian group (`prlv1.tex:427–430`). -/
theorem gammaTheta_isCofinite : gammaThetaEffective.IsCofinite :=
  Subgroup.isCofinite_map_sl2zToPSL2R ModularGroup.GammaTheta

/-- `-I ∈ GammaTheta`, so `GammaTheta.withCenter = GammaTheta` (`prlv1.tex:427–430`). -/
theorem gammaTheta_withCenter_eq :
    ModularGroup.GammaTheta.withCenter = ModularGroup.GammaTheta := by
  ext g
  rw [Subgroup.mem_withCenter_iff_exists_eq_or_eq_neg]
  constructor
  · rintro ⟨g', hg', rfl | rfl⟩
    · exact hg'
    · exact ModularGroup.neg_mem_GammaTheta_iff.mpr hg'
  · intro hg
    exact ⟨g, hg, Or.inl rfl⟩

/-- The projective index $[\mathrm{PSL}(2,\mathbb{Z}) : \overline{\Gamma}_\theta] = 3$. -/
theorem gammaTheta_withCenter_index : ModularGroup.GammaTheta.withCenter.index = 3 := by
  rw [gammaTheta_withCenter_eq, ModularGroup.index_GammaTheta]

/-- The covolume of `gammaThetaEffective` (and hence of $\langle \mathsf{A}, \mathsf{B} \rangle$)
equals $\pi$ (`prlv1.tex:332, 427–430`). -/
theorem gammaTheta_covolume :
    MeasureTheory.covolume gammaThetaEffective ℍ = ENNReal.ofReal Real.pi := by
  have hle : gammaThetaEffective ≤ psl2zToPSL2R.range :=
    ModularGroup.GammaTheta.map_sl2zToPSL2R_le_range_psl2zToPSL2R
  rw [MeasureTheory.covolume_eq_card_mul_covolume hle,
    TauCeti.ModularGroup.covolume_psl2zToPSL2RRange]
  have hidx : (gammaThetaEffective.subgroupOf psl2zToPSL2R.range).index = 3 := by
    rw [gammaThetaEffective_def, ← Subgroup.relIndex,
      ModularGroup.GammaTheta.relIndex_map_sl2zToPSL2R, gammaTheta_withCenter_index]
  have hfin : (gammaThetaEffective.subgroupOf psl2zToPSL2R.range).FiniteIndex :=
    ⟨by rw [hidx]; norm_num⟩
  have hrel : ENat.card (psl2zToPSL2R.range ⧸
      gammaThetaEffective.subgroupOf psl2zToPSL2R.range) = 3 := by
    rw [ENat.card_eq_coe_natCard, ← Subgroup.index_eq_card, hidx]
    rfl
  rw [hrel]
  norm_cast
  rw [show (3 : ENNReal) = ENNReal.ofReal 3 from by simp, ← ENNReal.ofReal_mul (by norm_num)]
  congr 1; ring

private lemma conj_S_mem_GammaTheta_iff (γ : SL(2, ℤ)) :
    γ * ModularGroup.S * γ⁻¹ ∈ ModularGroup.GammaTheta ↔ γ ∈ ModularGroup.GammaTheta := by
  let φ : SL(2, ℤ) →* SL(2, ZMod 2) := SpecialLinearGroup.map (Int.castRingHom (ZMod 2))
  have hS : φ ModularGroup.S ≠ 1 := by
    intro h0
    have h01 := congrArg (fun M : SL(2, ZMod 2) => M 0 1) h0
    simp [φ, ModularGroup.coe_S] at h01
  have hconj : γ * ModularGroup.S * γ⁻¹ ∈ ModularGroup.GammaTheta ↔
      φ γ * φ ModularGroup.S * (φ γ)⁻¹ = 1 ∨
      φ γ * φ ModularGroup.S * (φ γ)⁻¹ = φ ModularGroup.S := by
    rw [ModularGroup.mem_GammaTheta_iff_modTwo]
    simp [φ, map_mul, map_inv]
  rw [hconj, ModularGroup.mem_GammaTheta_iff_modTwo]
  rcases ModularGroup.GammaTheta_left_coset_decomp γ with hγ | hTγ | hSTγ
  · have hmem := ModularGroup.mem_GammaTheta_iff_modTwo.mp hγ
    refine iff_of_true ?_ hmem
    right
    rcases hmem with h1 | hS'
    · simp only [φ] at h1 ⊢; rw [h1, one_mul, inv_one, mul_one]
    · simp only [φ] at hS' ⊢; rw [hS']; decide
  · have hmod := ModularGroup.mem_GammaTheta_iff_modTwo.mp hTγ
    have hfalse : ¬ (φ γ * φ ModularGroup.S * (φ γ)⁻¹ = 1 ∨
        φ γ * φ ModularGroup.S * (φ γ)⁻¹ = φ ModularGroup.S) := by
      have hconj1 : ¬ (φ γ * φ ModularGroup.S * (φ γ)⁻¹ = 1) := by
        intro h1
        have hS1 : φ ModularGroup.S = 1 := by
          calc φ ModularGroup.S
              = (φ γ)⁻¹ * (φ γ * φ ModularGroup.S * (φ γ)⁻¹) * φ γ := by group
            _ = 1 := by rw [h1]; group
        exact hS hS1
      refine not_or.mpr ⟨hconj1, fun h2 => ?_⟩
      rcases hmod with h1 | hS'
      · have hγT : φ γ = φ ModularGroup.T := by
          have := congrArg (fun M => φ ModularGroup.T * M) h1
          simpa [φ, ← map_mul, ← mul_assoc] using this
        rw [hγT] at h2; revert h2; decide
      · have hγTS : φ γ = φ (ModularGroup.T * ModularGroup.S) := by
          have := congrArg (fun M => φ ModularGroup.T * M) hS'
          simpa [φ, ← map_mul, ← mul_assoc] using this
        rw [hγTS] at h2; revert h2; decide
    exact iff_of_false hfalse (fun hmem =>
      ModularGroup.T_notMem_GammaTheta (by
        have hmem' := ModularGroup.mem_GammaTheta_iff_modTwo.mpr hmem
        have h : ModularGroup.T⁻¹ ∈ ModularGroup.GammaTheta := by
          have hm := ModularGroup.GammaTheta.mul_mem hTγ (ModularGroup.GammaTheta.inv_mem hmem')
          rw [mul_assoc, mul_inv_cancel, mul_one] at hm
          exact hm
        have hT := ModularGroup.GammaTheta.inv_mem h
        rwa [inv_inv] at hT))
  · have hmod := ModularGroup.mem_GammaTheta_iff_modTwo.mp hSTγ
    have hfalse : ¬ (φ γ * φ ModularGroup.S * (φ γ)⁻¹ = 1 ∨
        φ γ * φ ModularGroup.S * (φ γ)⁻¹ = φ ModularGroup.S) := by
      have hconj1 : ¬ (φ γ * φ ModularGroup.S * (φ γ)⁻¹ = 1) := by
        intro h1
        have hS1 : φ ModularGroup.S = 1 := by
          calc φ ModularGroup.S
              = (φ γ)⁻¹ * (φ γ * φ ModularGroup.S * (φ γ)⁻¹) * φ γ := by group
            _ = 1 := by rw [h1]; group
        exact hS hS1
      refine not_or.mpr ⟨hconj1, fun h2 => ?_⟩
      rcases hmod with h1 | hS'
      · have hγST : φ γ = φ (ModularGroup.S * ModularGroup.T) := by
          have := congrArg (fun M => φ (ModularGroup.S * ModularGroup.T) * M) h1
          simpa [φ, ← map_mul, ← mul_assoc] using this
        rw [hγST] at h2; revert h2; decide
      · have hγSTS : φ γ = φ (ModularGroup.S * ModularGroup.T * ModularGroup.S) := by
          have := congrArg (fun M => φ (ModularGroup.S * ModularGroup.T) * M) hS'
          simpa [φ, ← map_mul, ← mul_assoc] using this
        rw [hγSTS] at h2; revert h2; decide
    have hnot : γ ∉ ModularGroup.GammaTheta := fun hmem => by
      have hSTinv : (ModularGroup.S * ModularGroup.T)⁻¹ ∈ ModularGroup.GammaTheta := by
        have hm := ModularGroup.GammaTheta.mul_mem hSTγ (ModularGroup.GammaTheta.inv_mem hmem)
        rw [mul_assoc, mul_inv_cancel, mul_one] at hm
        exact hm
      have hST : ModularGroup.S * ModularGroup.T ∈ ModularGroup.GammaTheta := by
        have h := ModularGroup.GammaTheta.inv_mem hSTinv
        rwa [inv_inv] at h
      have hT : ModularGroup.T ∈ ModularGroup.GammaTheta := by
        have h := ModularGroup.GammaTheta.mul_mem
          (ModularGroup.GammaTheta.inv_mem ModularGroup.S_mem_GammaTheta) hST
        rw [← mul_assoc, inv_mul_cancel, one_mul] at h
        exact h
      exact ModularGroup.T_notMem_GammaTheta hT
    exact iff_of_false hfalse (mt ModularGroup.mem_GammaTheta_iff_modTwo.mpr hnot)

/-- $\Gamma_\theta$ has no elliptic points of order $3$: `orderThreeEllipticCount = 0`
(`prlv1.tex:427–430`). -/
theorem gammaTheta_orderThreeEllipticCount :
    ModularGroup.GammaTheta.orderThreeEllipticCount = 0 := by
  rw [Subgroup.orderThreeEllipticCount_def, Nat.card_eq_zero]
  left
  refine ⟨fun ⟨q, hq⟩ => ?_⟩
  induction q using Quotient.inductionOn' with
  | h z =>
    rw [cardStabilizerOnOrbit_mk] at hq
    rcases ModularGroup.GammaTheta.exists_smul_eq_of_card_stabilizer_ne_one (z := z) (by omega)
      with ⟨_, _, h2⟩ | ⟨γ, hγρ, _⟩
    · omega
    · rw [← hγρ, ModularGroup.GammaTheta.card_stabilizer_map_smul_ρ] at hq
      split_ifs at hq with hmem
      · have hmod := ModularGroup.mem_GammaTheta_iff_modTwo.mp hmem
        let φ : SL(2, ℤ) →* SL(2, ZMod 2) := SpecialLinearGroup.map (Int.castRingHom (ZMod 2))
        have hc : φ (γ * (ModularGroup.T⁻¹ * ModularGroup.S) * γ⁻¹) =
            φ γ * φ (ModularGroup.T⁻¹ * ModularGroup.S) * (φ γ)⁻¹ := by
          simp [φ, map_mul, map_inv]
        have h3 : (φ (γ * (ModularGroup.T⁻¹ * ModularGroup.S) * γ⁻¹)) ^ 3 = 1 := by
          rw [hc, _root_.conj_pow]
          have hord : (φ (ModularGroup.T⁻¹ * ModularGroup.S)) ^ 3 = 1 := by decide
          rw [hord, mul_one, mul_inv_cancel]
        have hne1 : φ (γ * (ModularGroup.T⁻¹ * ModularGroup.S) * γ⁻¹) ≠ 1 := by
          rw [hc]; intro h1
          have h0 : φ (ModularGroup.T⁻¹ * ModularGroup.S) = 1 := by
            calc φ (ModularGroup.T⁻¹ * ModularGroup.S)
                = (φ γ)⁻¹ * (φ γ * φ (ModularGroup.T⁻¹ * ModularGroup.S) * (φ γ)⁻¹) *
                    φ γ := by group
              _ = 1 := by rw [h1]; group
          revert h0; decide
        rcases hmod with h1 | hS
        · exact hne1 h1
        · have h2 : (φ ModularGroup.S) ^ 2 = 1 := by decide
          have hx2 : (φ (γ * (ModularGroup.T⁻¹ * ModularGroup.S) * γ⁻¹)) ^ 2 = 1 := by
            rw [hS]; exact h2
          have h1 : φ (γ * (ModularGroup.T⁻¹ * ModularGroup.S) * γ⁻¹) = 1 := by
            calc φ (γ * (ModularGroup.T⁻¹ * ModularGroup.S) * γ⁻¹)
                = φ (γ * (ModularGroup.T⁻¹ * ModularGroup.S) * γ⁻¹) * 1 := (mul_one _).symm
              _ = φ (γ * (ModularGroup.T⁻¹ * ModularGroup.S) * γ⁻¹) *
                    (φ (γ * (ModularGroup.T⁻¹ * ModularGroup.S) * γ⁻¹)) ^ 2 := by
                  rw [hx2]
              _ = (φ (γ * (ModularGroup.T⁻¹ * ModularGroup.S) * γ⁻¹)) ^ 3 := by
                  rw [← pow_succ']
              _ = 1 := h3
          exact hne1 h1
      · omega

/-- $\Gamma_\theta$ has a unique elliptic orbit of order $2$ (`[I]`):
`orderTwoEllipticCount = 1` (`prlv1.tex:429–430`). -/
theorem gammaTheta_orderTwoEllipticCount :
    ModularGroup.GammaTheta.orderTwoEllipticCount = 1 := by
  rw [Subgroup.orderTwoEllipticCount_def]
  let qI : orbitRel.Quotient (ModularGroup.GammaTheta.map sl2zToPSL2R) ℍ :=
    Quotient.mk'' UpperHalfPlane.I
  have hqI : cardStabilizerOnOrbit qI = 2 := by
    rw [cardStabilizerOnOrbit_mk, ← one_smul SL(2, ℤ) UpperHalfPlane.I,
      ModularGroup.GammaTheta.card_stabilizer_map_smul_I 1]
    simp
  have huniq :
      ∀ x : {q : orbitRel.Quotient (ModularGroup.GammaTheta.map sl2zToPSL2R) ℍ //
        cardStabilizerOnOrbit q = 2}, x = ⟨qI, hqI⟩ := by
    rintro ⟨q, hq⟩
    apply Subtype.ext
    induction q using Quotient.inductionOn' with
    | h z =>
      rw [cardStabilizerOnOrbit_mk] at hq
      rcases ModularGroup.GammaTheta.exists_smul_eq_of_card_stabilizer_ne_one (z := z)
        (by omega) with ⟨γ, hγI, _⟩ | ⟨_, _, h3⟩
      · rw [← hγI, ModularGroup.GammaTheta.card_stabilizer_map_smul_I] at hq
        split_ifs at hq with hmem
        · have hγ : γ ∈ ModularGroup.GammaTheta := (conj_S_mem_GammaTheta_iff γ).mp hmem
          exact Quotient.sound' (MulAction.orbitRel_apply.mpr
            ⟨⟨sl2zToPSL2R γ, Subgroup.mem_map_of_mem _ hγ⟩, by
              change sl2zToPSL2R γ • UpperHalfPlane.I = z
              rw [← hγI]
              exact sl2zToPSL2R_smul γ UpperHalfPlane.I⟩)
        · omega
      · omega
  exact Nat.card_eq_one_iff_unique.mpr
    ⟨⟨fun x y => (huniq x).trans (huniq y).symm⟩, ⟨⟨qI, hqI⟩⟩⟩

private lemma cuspOrbit_of_even_mem {n : ℕ} {γ : SL(2, ℤ)} (habs : (γ 1 0).natAbs ≤ n)
    (heven : 2 ∣ γ 0 0 ∨ 2 ∣ γ 1 0) :
    ModularGroup.GammaTheta.cuspOrbitOfSL2Z γ =
      ModularGroup.GammaTheta.cuspOrbitOfSL2Z 1 := by
  induction n generalizing γ with
  | zero =>
    rw [ModularGroup.GammaTheta.cuspOrbitOfSL2Z_eq_iff]
    refine ⟨1, ModularGroup.GammaTheta.one_mem, ?_⟩
    simp; omega
  | succ n ih =>
    by_cases hle : (γ 1 0).natAbs ≤ n
    · exact ih hle heven
    · have hc0 : γ 1 0 ≠ 0 := by omega
      have hdet := γ.det_coe; rw [det_fin_two] at hdet
      have hpar : ¬ (2 ∣ γ 0 0 ∧ 2 ∣ γ 1 0) ∧ ¬ (2 ∣ γ 0 0 - γ 1 0) := by
        refine ⟨fun ⟨h0, h1⟩ => ?_, fun hsub => ?_⟩
        · have h2 := dvd_sub (dvd_mul_of_dvd_left h0 (γ 1 1)) (dvd_mul_of_dvd_right h1 (γ 0 1))
          rw [hdet] at h2; omega
        · rcases heven with h0 | h1
          · have h1 : 2 ∣ γ 1 0 := by
              rcases h0 with ⟨k, hk⟩; rcases hsub with ⟨m, hm⟩; exact ⟨k - m, by omega⟩
            have h2 := dvd_sub (dvd_mul_of_dvd_left h0 (γ 1 1)) (dvd_mul_of_dvd_right h1 (γ 0 1))
            rw [hdet] at h2; omega
          · have h0 : 2 ∣ γ 0 0 := by
              rcases h1 with ⟨k, hk⟩; rcases hsub with ⟨m, hm⟩; exact ⟨m + k, by omega⟩
            have h2 := dvd_sub (dvd_mul_of_dvd_left h0 (γ 1 1)) (dvd_mul_of_dvd_right h1 (γ 0 1))
            rw [hdet] at h2; omega
      by_cases hab : |γ 0 0| < |γ 1 0|
      · let γ' := ModularGroup.S * γ
        have heq : ModularGroup.GammaTheta.cuspOrbitOfSL2Z γ =
            ModularGroup.GammaTheta.cuspOrbitOfSL2Z γ' := by
          rw [ModularGroup.GammaTheta.cuspOrbitOfSL2Z_eq_iff]
          refine ⟨ModularGroup.S⁻¹,
            ModularGroup.GammaTheta.inv_mem ModularGroup.S_mem_GammaTheta, ?_⟩
          simp [γ', mul_assoc]
        rw [heq]
        have ha : γ' 0 0 = -γ 1 0 := sl_S_mul_apply_00 γ
        have hc : γ' 1 0 = γ 0 0 := sl_S_mul_apply_10 γ
        refine ih (γ := γ') ?_ ?_
        · have hlt_abs : (γ 0 0).natAbs < (γ 1 0).natAbs := by zify; exact hab
          rw [hc]; omega
        · rcases heven with h0 | h1
          · exact Or.inr (hc ▸ h0)
          · exact Or.inl (ha ▸ dvd_neg.mpr h1)
      · obtain ⟨q, hq⟩ := exists_rounded_even_multiple_lt (γ 0 0) (γ 1 0) hc0 hpar
        let γ' := ModularGroup.S * (ModularGroup.T ^ (2 * (-q)) * γ)
        have hT2q : ModularGroup.T ^ (2 * (-q)) ∈ ModularGroup.GammaTheta := by
          rw [_root_.zpow_mul]
          exact ModularGroup.GammaTheta.zpow_mem ModularGroup.T_sq_mem_GammaTheta _
        have hmem : ModularGroup.S * ModularGroup.T ^ (2 * (-q)) ∈ ModularGroup.GammaTheta :=
          ModularGroup.GammaTheta.mul_mem ModularGroup.S_mem_GammaTheta hT2q
        have heq : ModularGroup.GammaTheta.cuspOrbitOfSL2Z γ =
            ModularGroup.GammaTheta.cuspOrbitOfSL2Z γ' := by
          rw [ModularGroup.GammaTheta.cuspOrbitOfSL2Z_eq_iff]
          refine ⟨(ModularGroup.S * ModularGroup.T ^ (2 * (-q)))⁻¹,
            ModularGroup.GammaTheta.inv_mem hmem, ?_⟩
          simp [γ', mul_assoc]
        rw [heq]
        have ha : γ' 0 0 = -γ 1 0 := sl_S_T_zpow_mul_apply_00 q γ
        have hc : γ' 1 0 = γ 0 0 - 2 * q * γ 1 0 := sl_S_T_zpow_mul_apply_10 q γ
        refine ih (γ := γ') ?_ ?_
        · have hlt_abs : (γ' 1 0).natAbs < (γ 1 0).natAbs := by zify; rw [hc]; exact hq
          omega
        · rcases heven with h0 | h1
          · exact Or.inr (hc ▸ dvd_sub h0 ⟨q * γ 1 0, by ring⟩)
          · exact Or.inl (ha ▸ dvd_neg.mpr h1)

private lemma cuspOrbit_of_both_odd {n : ℕ} {γ : SL(2, ℤ)} (habs : (γ 1 0).natAbs ≤ n)
    (hodd0 : ¬ 2 ∣ γ 0 0) (hodd1 : ¬ 2 ∣ γ 1 0) :
    ModularGroup.GammaTheta.cuspOrbitOfSL2Z γ =
      ModularGroup.GammaTheta.cuspOrbitOfSL2Z (ModularGroup.T * ModularGroup.S) := by
  induction n generalizing γ with
  | zero =>
    exfalso; have hc0 : γ 1 0 = 0 := by omega
    exact hodd1 (hc0 ▸ dvd_zero 2)
  | succ n ih =>
    by_cases hle : (γ 1 0).natAbs ≤ n
    · exact ih hle hodd0 hodd1
    · have hc0 : γ 1 0 ≠ 0 := by omega
      have hdet := γ.det_coe; rw [det_fin_two] at hdet
      by_cases heq1 : γ 0 0 = γ 1 0
      · rw [ModularGroup.GammaTheta.cuspOrbitOfSL2Z_eq_iff]
        refine ⟨1, ModularGroup.GammaTheta.one_mem, ?_⟩
        rw [sl_coe_mul, sl_coe_mul, sl_coe_inv, sl_coe_one, sl_coe_mul,
          sl_coe_T, sl_coe_S, adjugate_fin_two]
        simp [Matrix.mul_apply, Fin.sum_univ_two, heq1]
      · by_cases hab : |γ 0 0| < |γ 1 0|
        · let γ' := ModularGroup.S * γ
          have heq : ModularGroup.GammaTheta.cuspOrbitOfSL2Z γ =
              ModularGroup.GammaTheta.cuspOrbitOfSL2Z γ' := by
            rw [ModularGroup.GammaTheta.cuspOrbitOfSL2Z_eq_iff]
            exact ⟨ModularGroup.S⁻¹,
              ModularGroup.GammaTheta.inv_mem ModularGroup.S_mem_GammaTheta,
              by simp [γ', mul_assoc]⟩
          rw [heq]
          have ha : γ' 0 0 = -γ 1 0 := sl_S_mul_apply_00 γ
          have hc : γ' 1 0 = γ 0 0 := sl_S_mul_apply_10 γ
          refine ih (γ := γ') ?_ ?_ ?_
          · have hlt_abs : (γ 0 0).natAbs < (γ 1 0).natAbs := by zify; exact hab
            rw [hc]; omega
          · rw [ha, Int.dvd_neg]; exact hodd1
          · rw [hc]; exact hodd0
        · have hdiv : ∃ r q : ℤ, γ 0 0 = 2 * q * γ 1 0 + r ∧ |r| ≤ |γ 1 0| := by
            let k0 : ℤ := γ 0 0 / (2 * γ 1 0)
            let r0 : ℤ := γ 0 0 % (2 * γ 1 0)
            have hmod := Int.emod_add_mul_ediv (γ 0 0) (2 * γ 1 0)
            have hr0_nonneg : 0 ≤ r0 := Int.emod_nonneg (γ 0 0) (mul_ne_zero two_ne_zero hc0)
            have hr0_lt : r0 < 2 * |γ 1 0| := by
              have := Int.emod_lt_abs (γ 0 0) (mul_ne_zero two_ne_zero hc0)
              rwa [abs_mul, abs_of_pos (by norm_num : (0 : ℤ) < 2)] at this
            rcases le_total r0 |γ 1 0| with hle' | hgt
            · exact ⟨r0, k0, by linear_combination -hmod, by rwa [abs_of_nonneg hr0_nonneg]⟩
            · rcases le_or_gt 0 (γ 1 0) with hc_pos | hc_neg
              · refine ⟨r0 - 2 * γ 1 0, k0 + 1, by linear_combination -hmod, ?_⟩
                rw [abs_of_nonneg hc_pos] at hgt hr0_lt ⊢; rw [abs_of_nonpos (by omega)]; omega
              · refine ⟨r0 + 2 * γ 1 0, k0 - 1, by linear_combination -hmod, ?_⟩
                rw [abs_of_neg hc_neg] at hgt hr0_lt ⊢; rw [abs_of_nonpos (by omega)]; omega
          rcases hdiv with ⟨r, q, ha_eq, hr_le⟩
          rcases lt_or_eq_of_le hr_le with hlt | heq
          · let γ' := ModularGroup.S * (ModularGroup.T ^ (2 * (-q)) * γ)
            have hT2q : ModularGroup.T ^ (2 * (-q)) ∈ ModularGroup.GammaTheta := by
              rw [_root_.zpow_mul]
              exact ModularGroup.GammaTheta.zpow_mem ModularGroup.T_sq_mem_GammaTheta _
            have hmem : ModularGroup.S * ModularGroup.T ^ (2 * (-q)) ∈ ModularGroup.GammaTheta :=
              ModularGroup.GammaTheta.mul_mem ModularGroup.S_mem_GammaTheta hT2q
            have heq' : ModularGroup.GammaTheta.cuspOrbitOfSL2Z γ =
                ModularGroup.GammaTheta.cuspOrbitOfSL2Z γ' := by
              rw [ModularGroup.GammaTheta.cuspOrbitOfSL2Z_eq_iff]
              exact ⟨(ModularGroup.S * ModularGroup.T ^ (2 * (-q)))⁻¹,
                ModularGroup.GammaTheta.inv_mem hmem, by simp [γ', mul_assoc]⟩
            rw [heq']
            have ha : γ' 0 0 = -γ 1 0 := sl_S_T_zpow_mul_apply_00 q γ
            have hc : γ' 1 0 = r := by
              rw [show γ' = ModularGroup.S * (ModularGroup.T ^ (2 * (-q)) * γ) from rfl,
                sl_S_T_zpow_mul_apply_10, ha_eq]
              ring
            refine ih (γ := γ') ?_ ?_ ?_
            · have hlt_abs : r.natAbs < (γ 1 0).natAbs := by zify; exact hlt
              rw [hc]; omega
            · rw [ha, Int.dvd_neg]; exact hodd1
            · rw [hc]; intro hr2
              exact hodd0 (by rw [ha_eq]; exact dvd_add ⟨q * γ 1 0, by ring⟩ hr2)
          · have hdvd : γ 1 0 ∣ γ 0 0 := by
              rcases abs_eq_abs.mp heq with rfl | rfl
              · exact ⟨2 * q + 1, by linear_combination ha_eq⟩
              · exact ⟨2 * q - 1, by linear_combination ha_eq⟩
            rcases hdvd with ⟨u, hu⟩
            have h1_dvd : γ 1 0 ∣ 1 := by
              rw [hu] at hdet; exact ⟨u * γ 1 1 - γ 0 1, by linear_combination -hdet⟩
            rcases Int.isUnit_iff.mp (isUnit_of_dvd_one h1_dvd) with hc1 | hc1
            · rw [ModularGroup.GammaTheta.cuspOrbitOfSL2Z_eq_iff]
              have hu_odd : Odd u := by
                rw [hu, hc1, one_mul] at hodd0
                exact Int.not_even_iff_odd.mp (fun ⟨k, hk⟩ => hodd0 ⟨k, by omega⟩)
              obtain ⟨k, hk⟩ := hu_odd
              refine ⟨ModularGroup.T ^ (2 * k), ?_, ?_⟩
              · rw [_root_.zpow_mul]
                exact ModularGroup.GammaTheta.zpow_mem ModularGroup.T_sq_mem_GammaTheta _
              · rw [sl_coe_mul, sl_coe_mul, sl_coe_inv, sl_coe_mul,
                  sl_coe_T_zpow, sl_coe_T, sl_coe_S, adjugate_fin_two]
                simp only [Fin.isValue, cons_mul, Nat.succ_eq_add_one, Nat.reduceAdd,
                  vecMul_cons, head_cons, smul_cons, Int.zsmul_eq_mul, mul_one, smul_empty,
                  tail_cons, _root_.neg_smul, mul_zero, neg_cons, neg_zero, neg_empty,
                  empty_vecMul, add_zero, add_cons, empty_add_empty, empty_mul,
                  Equiv.symm_apply_apply, Int.reduceNeg, one_smul, zero_add, zero_smul, mul_neg,
                  neg_neg, of_apply, cons_val', cons_val_zero, cons_val_fin_one, cons_val_one]
                rw [hu, hk, hc1]; ring
            · rw [ModularGroup.GammaTheta.cuspOrbitOfSL2Z_eq_iff]
              have hu_odd : Odd u := by
                rw [hu, hc1, neg_one_mul] at hodd0
                exact Int.not_even_iff_odd.mp (fun ⟨k, hk⟩ => hodd0 ⟨-k, by omega⟩)
              obtain ⟨k, hk⟩ := hu_odd
              refine ⟨ModularGroup.T ^ (2 * k), ?_, ?_⟩
              · rw [_root_.zpow_mul]
                exact ModularGroup.GammaTheta.zpow_mem ModularGroup.T_sq_mem_GammaTheta _
              · rw [sl_coe_mul, sl_coe_mul, sl_coe_inv, sl_coe_mul,
                  sl_coe_T_zpow, sl_coe_T, sl_coe_S, adjugate_fin_two]
                simp only [Fin.isValue, cons_mul, Nat.succ_eq_add_one, Nat.reduceAdd,
                  vecMul_cons, head_cons, smul_cons, Int.zsmul_eq_mul, mul_one, smul_empty,
                  tail_cons, _root_.neg_smul, mul_zero, neg_cons, neg_zero, neg_empty,
                  empty_vecMul, add_zero, add_cons, empty_add_empty, empty_mul,
                  Equiv.symm_apply_apply, Int.reduceNeg, one_smul, zero_add, zero_smul, mul_neg,
                  neg_neg, of_apply, cons_val', cons_val_zero, cons_val_fin_one, cons_val_one]
                rw [hu, hk, hc1]; ring

/-- $\Gamma_\theta$ has **exactly two** distinct cusp orbits, represented by $[\infty]$ and
$[1] = [(T \cdot S) \cdot \infty]$ (`prlv1.tex:427–430`). -/
theorem gammaTheta_cuspOrbit_ne :
    ModularGroup.GammaTheta.cuspOrbitOfSL2Z 1 ≠
      ModularGroup.GammaTheta.cuspOrbitOfSL2Z (ModularGroup.T * ModularGroup.S) := by
  intro heq
  rw [ModularGroup.GammaTheta.cuspOrbitOfSL2Z_eq_iff] at heq
  rcases heq with ⟨h, hh, hc⟩
  rw [inv_one, one_mul, sl_coe_mul, sl_coe_mul, sl_coe_T, sl_coe_S] at hc
  have heq' : h 1 0 + h 1 1 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using hc
  have hdet := h.det_coe; rw [det_fin_two] at hdet
  rcases ModularGroup.mem_GammaTheta_iff.mp hh with ⟨_, h11⟩ | ⟨h01, h10⟩
  · have h10 : 2 ∣ h 1 0 := by rcases h11 with ⟨k, hk⟩; exact ⟨-k, by omega⟩
    have h2 : (2 : ℤ) ∣ h 0 0 * h 1 1 - h 0 1 * h 1 0 :=
      dvd_sub (dvd_mul_of_dvd_right h11 _) (dvd_mul_of_dvd_right h10 _)
    rw [hdet] at h2; omega
  · have h11 : 2 ∣ h 1 1 := by rcases h10 with ⟨k, hk⟩; exact ⟨-k, by omega⟩
    have h2 : (2 : ℤ) ∣ h 0 0 * h 1 1 - h 0 1 * h 1 0 :=
      dvd_sub (dvd_mul_of_dvd_right h11 _) (dvd_mul_of_dvd_left h01 _)
    rw [hdet] at h2; omega

/-- Every cusp orbit of $\Gamma_\theta$ equals either $[\infty]$ or $[1]$. -/
theorem gammaTheta_cuspOrbit_eq_one_or_TS
    (C : (ModularGroup.GammaTheta.map sl2zToPSL2R).CuspOrbit) :
    C = ModularGroup.GammaTheta.cuspOrbitOfSL2Z 1 ∨
      C = ModularGroup.GammaTheta.cuspOrbitOfSL2Z (ModularGroup.T * ModularGroup.S) := by
  obtain ⟨γ, rfl⟩ := ModularGroup.GammaTheta.cuspOrbitOfSL2Z_surjective C
  by_cases h0 : 2 ∣ γ 0 0
  · exact Or.inl (cuspOrbit_of_even_mem le_rfl (Or.inl h0))
  · by_cases h1 : 2 ∣ γ 1 0
    · exact Or.inl (cuspOrbit_of_even_mem le_rfl (Or.inr h1))
    · exact Or.inr (cuspOrbit_of_both_odd le_rfl h0 h1)

/-- $\Gamma_\theta$ has **2** cusps: `ModularGroup.GammaTheta.cuspCount = 2`
(`prlv1.tex:427–430`). -/
theorem gammaTheta_cuspCount : ModularGroup.GammaTheta.cuspCount = 2 := by
  rw [Subgroup.cuspCount_def]
  let f : Fin 2 → (ModularGroup.GammaTheta.map sl2zToPSL2R).CuspOrbit :=
    ![ModularGroup.GammaTheta.cuspOrbitOfSL2Z 1,
      ModularGroup.GammaTheta.cuspOrbitOfSL2Z (ModularGroup.T * ModularGroup.S)]
  have hbij : Function.Bijective f := by
    refine ⟨fun i j hij => ?_, fun C => ?_⟩
    · fin_cases i <;> fin_cases j <;> try rfl
      · exact absurd hij gammaTheta_cuspOrbit_ne
      · exact absurd hij.symm gammaTheta_cuspOrbit_ne
    · rcases gammaTheta_cuspOrbit_eq_one_or_TS C with rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hbij), Nat.card_fin]

/-- The compactified quotient $X(\Gamma_\theta)$ has **genus $0$** (`prlv1.tex:429`). -/
theorem gammaTheta_modularCurveGenus : ModularGroup.GammaTheta.modularCurveGenus = 0 := by
  have h := ModularGroup.GammaTheta.twelve_mul_modularCurveGenus_sub_one
  rw [gammaTheta_withCenter_index, gammaTheta_orderTwoEllipticCount,
    gammaTheta_orderThreeEllipticCount, gammaTheta_cuspCount] at h
  omega

/-- The compactified quotient $X(\Gamma_\theta)$ has topological Euler characteristic
$\chi(X(\Gamma_\theta)) = 2$ (`prlv1.tex:429`). -/
theorem gammaTheta_eulerChar_compactifiedQuotient :
    eulerChar (ModularGroup.GammaTheta.map sl2zToPSL2R).CompactifiedQuotient = 2 := by
  rw [ModularGroup.GammaTheta.eulerChar_compactifiedQuotient_eq_two_sub_two_mul_genus,
    gammaTheta_modularCurveGenus]
  norm_num

/-- The non-cocompact orbifold Riemann surface signature
$(g(X(H)); [2, \dots, 2, 3, \dots, 3]; \varepsilon_\infty(H))$ associated to a subgroup
$H \le \mathrm{SL}(2,\mathbb{Z})$. -/
noncomputable def modularRiemannSurfaceSignature (H : Subgroup SL(2, ℤ)) :
    RiemannSurfaceSignature :=
  ⟨H.modularCurveGenus,
    List.replicate H.orderTwoEllipticCount 2 ++ List.replicate H.orderThreeEllipticCount 3,
    H.cuspCount⟩

lemma modularRiemannSurfaceSignature_def (H : Subgroup SL(2, ℤ)) :
    modularRiemannSurfaceSignature H =
      ⟨H.modularCurveGenus,
        List.replicate H.orderTwoEllipticCount 2 ++ List.replicate H.orderThreeEllipticCount 3,
        H.cuspCount⟩ := by rfl

/-- The orbifold Riemann surface signature of $\mathbb{H}/\Gamma_\theta$ is $(0; [2]; 2)$
(genus $0$, one conical point of order $2$, and $2$ cusps, `prlv1.tex:427–430`). -/
theorem gammaTheta_riemannSurfaceSignature :
    modularRiemannSurfaceSignature ModularGroup.GammaTheta = ⟨0, [2], 2⟩ := by
  rw [modularRiemannSurfaceSignature_def, gammaTheta_modularCurveGenus,
    gammaTheta_orderTwoEllipticCount, gammaTheta_orderThreeEllipticCount, gammaTheta_cuspCount]
  rfl

/-- The orbifold Riemann surface signature $(0; [2]; 2)$ of $\mathbb{H}/\Gamma_\theta$ is ordered
(all elliptic branch periods satisfy $m_j \ge 2$). -/
theorem gammaTheta_riemannSurfaceSignature_isOrdered :
    (modularRiemannSurfaceSignature ModularGroup.GammaTheta).IsOrdered := by
  rw [gammaTheta_riemannSurfaceSignature]
  exact ⟨by decide, by decide⟩

/-- The orbifold Euler characteristic of $\mathbb{H}/\Gamma_\theta$ (with signature
$(0; [2]; 2)$) equals $-1/2$, matching $\mathrm{vol}(\mathbb{H}/\Gamma_\theta) =
-2\pi \chi_{\mathrm{orb}} = \pi$ (`prlv1.tex:332, 427–430`). -/
theorem gammaTheta_orbifoldEulerChar :
    (modularRiemannSurfaceSignature ModularGroup.GammaTheta).orbifoldEulerChar = -(1 : ℚ) / 2 := by
  rw [gammaTheta_riemannSurfaceSignature, RiemannSurfaceSignature.orbifoldEulerChar_def,
    RiemannSurfaceSignature.eulerMeasure_def]
  simp
  norm_num

/-- Covolume-area identity $\mathrm{vol}(\mathbb{H}/\Gamma_\theta) = -2\pi\chi_{\mathrm{orb}}$
(`prlv1.tex:332, 427–430`). -/
theorem gammaTheta_covolume_eq_orbifoldEulerChar :
    MeasureTheory.covolume gammaThetaEffective ℍ =
      ENNReal.ofReal
        (-2 * Real.pi *
          ((modularRiemannSurfaceSignature ModularGroup.GammaTheta).orbifoldEulerChar : ℝ)) := by
  rw [gammaTheta_covolume, gammaTheta_orbifoldEulerChar]
  congr 1; push_cast; ring

/-- **Formalization note (`prlv1.tex:427–430`)**: The quotient orbifold $\mathbb{D} / \langle
\mathsf{A}, \mathsf{B} \rangle \cong \mathbb{H} / \Gamma_\theta$ does **not** have $1$ cusp; it
has $2$ cusps (`[∞]` and `[1]`). -/
theorem prlv1_cusp_count_ne_one : ModularGroup.GammaTheta.cuspCount ≠ 1 := by
  rw [gammaTheta_cuspCount]; decide

/-- **Formalization note (`prlv1.tex:429–430`)**: A genus-$0$ 2-orbifold with signature
$(0; [2]; 1)$ (one conical point of order $2$ and only one cusp) is ordered but has positive
orbifold Euler characteristic $+1/2 > 0$, contradicting hyperbolicity
($\chi_{\mathrm{orb}} < 0$). -/
theorem prlv1_claimed_signature_not_hyperbolic :
    (RiemannSurfaceSignature.mk 0 [2] 1).IsOrdered ∧
      ¬ (RiemannSurfaceSignature.mk 0 [2] 1).IsHyperbolic ∧
      (RiemannSurfaceSignature.mk 0 [2] 1).orbifoldEulerChar = (1 : ℚ) / 2 := by
  have hord : (RiemannSurfaceSignature.mk 0 [2] 1).IsOrdered := ⟨by decide, by decide⟩
  have he : (RiemannSurfaceSignature.mk 0 [2] 1).orbifoldEulerChar = (1 : ℚ) / 2 := by
    rw [RiemannSurfaceSignature.orbifoldEulerChar_def, RiemannSurfaceSignature.eulerMeasure_def]
    simp
    norm_num
  refine ⟨hord, fun hh => ?_, he⟩
  rw [RiemannSurfaceSignature.isHyperbolic_iff_orbifoldEulerChar_lt_zero, he] at hh
  norm_num at hh

/-- **Adjusted formulation (`prlv1.tex:427–430`)**: With both cusps included, the quotient
orbifold $\mathbb{D} / \langle \mathsf{A}, \mathsf{B} \rangle \cong \mathbb{H} / \Gamma_\theta$ has
genus $0$, one conical point of order $2$, two cusps (`cuspCount = 2`), ordered hyperbolic
signature $(0; [2]; 2)$ (`IsOrdered` and `IsHyperbolic`), orbifold Euler characteristic $-1/2$,
and covolume $\pi = -2\pi \chi_{\mathrm{orb}}$. -/
theorem prlv1_repaired_signature_isHyperbolic :
    ModularGroup.GammaTheta.modularCurveGenus = 0 ∧
      ModularGroup.GammaTheta.orderTwoEllipticCount = 1 ∧
      ModularGroup.GammaTheta.orderThreeEllipticCount = 0 ∧
      ModularGroup.GammaTheta.cuspCount = 2 ∧
      (modularRiemannSurfaceSignature ModularGroup.GammaTheta).IsOrdered ∧
      (modularRiemannSurfaceSignature ModularGroup.GammaTheta).IsHyperbolic ∧
      (modularRiemannSurfaceSignature ModularGroup.GammaTheta).orbifoldEulerChar =
        -(1 : ℚ) / 2 ∧
      MeasureTheory.covolume gammaThetaEffective ℍ = ENNReal.ofReal Real.pi := by
  refine ⟨gammaTheta_modularCurveGenus, gammaTheta_orderTwoEllipticCount,
    gammaTheta_orderThreeEllipticCount, gammaTheta_cuspCount,
    gammaTheta_riemannSurfaceSignature_isOrdered, ?_,
    gammaTheta_orbifoldEulerChar, gammaTheta_covolume⟩
  rw [RiemannSurfaceSignature.isHyperbolic_iff_orbifoldEulerChar_lt_zero,
    gammaTheta_orbifoldEulerChar]
  norm_num

end Papers.arxiv_0807_2619
