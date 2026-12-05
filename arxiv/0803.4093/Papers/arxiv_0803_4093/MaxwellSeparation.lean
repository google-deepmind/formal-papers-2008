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

public import Papers.arxiv_0803_4093.CurlSeparation
public import Papers.arxiv_0803_4093.RadialBessel

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.RingTheory.MvPolynomial.Homogeneous

/-!
# Separation of Variables for Time-Harmonic Maxwell Equations

Formalizes the separated curl reduction (Eq. (33)) and the bidirectional equivalence
(Eq. (24) $\Leftrightarrow$ Eq. (34)) between monochromatic Maxwell's equations on
$\mathbb{R}^3 \setminus \{0\}$ and the separated radial ODE system from Section 4 of
Andrey Novitsky, *"Electrodynamic spherical harmonic"* (`arXiv:0803.4093v1`).

## Main declarations

* `orbitalAngMomOp_dot_separatedField3D_sphericalPt`,
  `orbitalAngMomDiv_separatedField3D_sphericalPt`, `curl3DC_separatedField3D`,
  `curl3DC_separatedField3D_sphericalPt` — separated curl terms and reduction (Eq. (33)).
* `SatisfiesIsotropicMonochromaticMaxwell`,
  `satisfiesIsotropicMonochromaticMaxwell_iff_complexMaxwell`,
  `satisfiesIsotropicMonochromaticMaxwell_freeSpace_iff`,
  `separatedField3D_satisfiesIsotropicMonochromaticMaxwell`,
  `isRadialMaxwellPair_of_separated_maxwell`,
  `separatedField3D_satisfiesMaxwell_iff_isRadialMaxwellPair` — bidirectional reduction
  (Eq. (24) $\Leftrightarrow$ Eq. (34)) and bridges to
  `Electromagnetism.SatisfiesComplexMaxwellEquations` and `SatisfiesMaxwellEquations`.

## Source correspondence

* `main.tex` (`arXiv:0803.4093v1`, Section 4, lines 350–439):
  - Eq. (24): `SatisfiesIsotropicMonochromaticMaxwell` and bridges.
  - Lines 394–424 (Eq. (33)): `orbitalAngMomOp_dot_separatedField3D_sphericalPt`,
    `orbitalAngMomDiv_separatedField3D_sphericalPt`, `curl3DC_separatedField3D`,
    `curl3DC_separatedField3D_sphericalPt`.
  - Equivalence Eq. (24) $\Leftrightarrow$ Eq. (34):
    `separatedField3D_satisfiesIsotropicMonochromaticMaxwell`,
    `isRadialMaxwellPair_of_separated_maxwell`,
    `separatedField3D_satisfiesMaxwell_iff_isRadialMaxwellPair`.

## Formalization Notes

None in the separated curl reduction or bidirectional equivalence.
-/

public section

namespace Papers.arxiv_0803_4093

open Complex Electromagnetism Filter Geometry.Sphere Matrix MeasureTheory SphericalHarmonic TauCeti
open scoped Matrix Real Topology

/-! ### Section 1: Separated Curl Reduction -/

section SeparatedCurl

private lemma differentiableAt_vec_comp_local {E : Vec3R → Vec3C} {x : Vec3R}
    (hE : DifferentiableAt ℝ E x) (k : Fin 3) : DifferentiableAt ℝ (fun y ↦ E y k) x :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℂ) k).differentiableAt.comp x hE

private lemma orbitalAngMomOp_add_local {f g : Vec3R → ℂ} {x : Vec3R}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    orbitalAngMomOp (fun y ↦ f y + g y) x = orbitalAngMomOp f x + orbitalAngMomOp g x := by
  rw [orbitalAngMomOp_def, orbitalAngMomOp_def, orbitalAngMomOp_def, grad3DC_add hf hg,
    map_add, smul_add]

private lemma orbitalAngMomOp_congr_nhds_local {f g : Vec3R → ℂ} {x : Vec3R}
    (hfg : f =ᶠ[𝓝 x] g) : orbitalAngMomOp f x = orbitalAngMomOp g x := by
  have hgrad : grad3DC f x = grad3DC g x := by
    ext i; exact partialDerivC_congr_nhds hfg i
  rw [orbitalAngMomOp_def, orbitalAngMomOp_def, hgrad]

private lemma smul_cross_left_local (c : ℂ) (u v : Vec3C) : (c • u) ⨯₃ v = c • (u ⨯₃ v) := by
  ext i; fin_cases i <;> simp [cross_apply]

private lemma vecMulVec_mulVec_local (a b v : Vec3C) :
    Matrix.vecMulVec a b *ᵥ v = (b ⬝ᵥ v) • a := by
  ext i; simp [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Fin.sum_univ_three]; ring

private lemma deriv_radialSphericalVec_local {Er Eθ Eφ : ℝ → ℂ} {r : ℝ} (θ φ : ℝ)
    (hEr : DifferentiableAt ℝ Er r) (hEθ : DifferentiableAt ℝ Eθ r)
    (hEφ : DifferentiableAt ℝ Eφ r) :
    deriv (radialSphericalVec Er Eθ Eφ θ φ) r =
      radialSphericalVec (deriv Er) (deriv Eθ) (deriv Eφ) θ φ r := by
  rw [show radialSphericalVec Er Eθ Eφ θ φ = fun s ↦
        Er s • realToComplexVec (colatUnitRadial θ φ) +
          Eθ s • realToComplexVec (colatUnitTheta θ φ) +
          Eφ s • realToComplexVec (colatUnitPhi φ) by
      funext s; exact radialSphericalVec_def Er Eθ Eφ θ φ s,
    radialSphericalVec_def]
  exact (((hEr.hasDerivAt.smul_const (realToComplexVec (colatUnitRadial θ φ))).fun_add
    (hEθ.hasDerivAt.smul_const (realToComplexVec (colatUnitTheta θ φ)))).fun_add
    (hEφ.hasDerivAt.smul_const (realToComplexVec (colatUnitPhi φ)))).deriv

private lemma orbitalAngMomOp_scalarHarmonic3D_eq_sqrt_vecHarmonic3D (l : ℕ) (m : ℤ) (x : Vec3R) :
    orbitalAngMomOp (scalarHarmonic3D l m) x =
      ((Real.sqrt ((l : ℝ) * ((l : ℝ) + 1)) : ℝ) : ℂ) • vecHarmonic3D l m x := by
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · have hconst : scalarHarmonic3D 0 m =
        fun _ ↦ MvPolynomial.eval 0 (SphericalHarmonic.solidHarmonicPoly3D 0 m) := by
      ext y
      have hhom := (SphericalHarmonic.mem_complexHarmonicHomog3D_iff.mp
        (SphericalHarmonic.solidHarmonicPoly3D_mem_complexHarmonicHomog3D 0 m)).1
      have h0 := hhom.eval_smul (0 : ℂ) (realToComplexVec y)
      rw [zero_smul, pow_zero, one_mul] at h0
      rw [scalarHarmonic3D_def, pow_zero, inv_one, one_mul, ← h0]
    simp [hconst, orbitalAngMomOp_def, vecHarmonic3D_def]
  · have hpos : 0 < (l : ℝ) * ((l : ℝ) + 1) := by
      have : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
      positivity
    have hs : ((Real.sqrt ((l : ℝ) * ((l : ℝ) + 1)) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hpos).ne'
    rw [vecHarmonic3D_def, smul_smul, mul_inv_cancel₀ hs, one_smul]

private lemma orbitalAngMomOp_dot_separatedField3D (l : ℕ) (m : ℤ) {Er Eθ Eφ : ℝ → ℂ} {x : Vec3R}
    (hx : x ≠ 0) (hEr : DifferentiableAt ℝ Er (euclidNormR x))
    (hEθ : DifferentiableAt ℝ Eθ (euclidNormR x))
    (hEφ : DifferentiableAt ℝ Eφ (euclidNormR x)) :
    orbitalAngMomOp
        (fun y ↦ realToComplexVec (unitRadialNormal x) ⬝ᵥ separatedField3D l m Er Eθ Eφ y) x =
      (Er (euclidNormR x) * ((Real.sqrt ((l : ℝ) * ((l : ℝ) + 1)) : ℝ) : ℂ)) •
          vecHarmonic3D l m x +
        Complex.I •
          (Eθ (euclidNormR x) • (realToComplexVec (unitRadialNormal x) ⨯₃ vecHarmonic3D l m x) -
            Eφ (euclidNormR x) • vecHarmonic3D l m x) := by
  set E := separatedField3D l m Er Eθ Eφ
  have hE_diff := differentiableAt_separatedField3D l m hx hEr hEθ hEφ
  have hu_diff := differentiableAt_realToComplexVec_unitRadialNormal hx
  have hprod_L : orbitalAngMomOp
        (fun y ↦ realToComplexVec (unitRadialNormal y) ⬝ᵥ E y) x =
      orbitalAngMomOp (fun y ↦ realToComplexVec (unitRadialNormal x) ⬝ᵥ E y) x +
        orbitalAngMomOp (fun y ↦ realToComplexVec (unitRadialNormal y) ⬝ᵥ E x) x := by
    have hgrad : grad3DC (fun y ↦ realToComplexVec (unitRadialNormal y) ⬝ᵥ E y) x =
        grad3DC (fun y ↦ realToComplexVec (unitRadialNormal x) ⬝ᵥ E y) x +
          grad3DC (fun y ↦ realToComplexVec (unitRadialNormal y) ⬝ᵥ E x) x := by
      ext i
      have hu_j : ∀ j : Fin 3, DifferentiableAt ℝ (fun y ↦ (unitRadialNormal y j : ℂ)) x :=
        fun j ↦ differentiableAt_vec_comp_local hu_diff j
      have hE_j : ∀ j : Fin 3, DifferentiableAt ℝ (fun y ↦ E y j) x :=
        fun j ↦ differentiableAt_vec_comp_local hE_diff j
      have hterm (j : Fin 3) :
          partialDerivC i (fun y ↦ (unitRadialNormal y j : ℂ) * E y j) x =
            partialDerivC i (fun y ↦ (unitRadialNormal x j : ℂ) * E y j) x +
              partialDerivC i (fun y ↦ (unitRadialNormal y j : ℂ) * E x j) x := by
        have h1 : partialDerivC i (fun y ↦ (unitRadialNormal x j : ℂ) * E y j) x =
            (unitRadialNormal x j : ℂ) * partialDerivC i (fun y ↦ E y j) x := by
          simpa [smul_eq_mul] using
            partialDerivC_smul_complex (unitRadialNormal x j : ℂ) (hE_j j) i
        have h2 : partialDerivC i (fun y ↦ (unitRadialNormal y j : ℂ) * E x j) x =
            partialDerivC i (fun y ↦ (unitRadialNormal y j : ℂ)) x * E x j := by
          simpa using partialDerivC_smul_field (hu_j j) (differentiableAt_const (c := E x j)) i
        rw [partialDerivC_smul_field (hu_j j) (hE_j j) i, h1, h2]
        ring
      rw [grad3DC_apply, Pi.add_apply, grad3DC_apply, grad3DC_apply,
        show (fun y ↦ realToComplexVec (unitRadialNormal y) ⬝ᵥ E y) =
          fun y ↦ ((unitRadialNormal y 0 : ℂ) * E y 0 + (unitRadialNormal y 1 : ℂ) * E y 1) +
            (unitRadialNormal y 2 : ℂ) * E y 2 by
          ext y; simp [dotProduct, Fin.sum_univ_three],
        show (fun y ↦ realToComplexVec (unitRadialNormal x) ⬝ᵥ E y) =
          fun y ↦ ((unitRadialNormal x 0 : ℂ) * E y 0 + (unitRadialNormal x 1 : ℂ) * E y 1) +
            (unitRadialNormal x 2 : ℂ) * E y 2 by
          ext y; simp [dotProduct, Fin.sum_univ_three],
        show (fun y ↦ realToComplexVec (unitRadialNormal y) ⬝ᵥ E x) =
          fun y ↦ ((unitRadialNormal y 0 : ℂ) * E x 0 + (unitRadialNormal y 1 : ℂ) * E x 1) +
            (unitRadialNormal y 2 : ℂ) * E x 2 by
          ext y; simp [dotProduct, Fin.sum_univ_three],
        partialDerivC_add (((hu_j 0).fun_mul (hE_j 0)).fun_add ((hu_j 1).fun_mul (hE_j 1)))
          ((hu_j 2).fun_mul (hE_j 2)) i,
        partialDerivC_add ((hu_j 0).fun_mul (hE_j 0)) ((hu_j 1).fun_mul (hE_j 1)) i,
        partialDerivC_add (((hE_j 0).const_mul _).fun_add ((hE_j 1).const_mul _))
          ((hE_j 2).const_mul _) i,
        partialDerivC_add ((hE_j 0).const_mul _) ((hE_j 1).const_mul _) i,
        partialDerivC_add (((hu_j 0).mul_const _).fun_add ((hu_j 1).mul_const _))
          ((hu_j 2).mul_const _) i,
        partialDerivC_add ((hu_j 0).mul_const _) ((hu_j 1).mul_const _) i,
        hterm 0, hterm 1, hterm 2]
      ring
    rw [orbitalAngMomOp_def, orbitalAngMomOp_def, orbitalAngMomOp_def, hgrad, map_add, smul_add]
  have hev_dot : (fun y ↦ realToComplexVec (unitRadialNormal y) ⬝ᵥ E y) =ᶠ[𝓝 x]
      fun y ↦ Er (euclidNormR y) * scalarHarmonic3D l m y := by
    filter_upwards [eventually_ne_nhds hx] with y hy
    have hu_y : realToComplexVec (unitRadialNormal y) ⬝ᵥ realToComplexVec (unitRadialNormal y) =
        1 := by
      rw [realToComplexVec_dotProduct, ← normSqR_def, normSqR_unitRadialNormal hy,
        Complex.ofReal_one]
    simp only [E, separatedField3D_def, dotProduct_add, dotProduct_smul, hu_y,
      unitRadialNormal_dot_vecHarmonic3D, dot_self_cross, smul_eq_mul, mul_one, mul_zero, add_zero]
  have hL_yy : orbitalAngMomOp (fun y ↦ realToComplexVec (unitRadialNormal y) ⬝ᵥ E y) x =
      (Er (euclidNormR x) * ((Real.sqrt ((l : ℝ) * ((l : ℝ) + 1)) : ℝ) : ℂ)) •
        vecHarmonic3D l m x := by
    rw [orbitalAngMomOp_congr_nhds_local hev_dot,
      orbitalAngMomOp_comp_euclidNormR_mul hx hEr (differentiableAt_scalarHarmonic3D l m hx),
      orbitalAngMomOp_scalarHarmonic3D_eq_sqrt_vecHarmonic3D, smul_smul]
  have hL_yx := orbitalAngMomOp_unitRadialNormal_dot (E x) hx
  rw [crossProductMatrix_mulVec, cross_unitRadialNormal_separatedField3D l m Er Eθ Eφ hx] at hL_yx
  rw [hL_yy, hL_yx] at hprod_L
  ext i
  have hi := congr_fun hprod_L i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
  linear_combination -hi

/-- Second summand of the curl separation formula (`main.tex` lines 394 & 408):
$\mathbf{L}(\mathbf{e}_r \cdot \stackrel{\downarrow}{\mathbf{E}}) =
F_{lm} (\sqrt{l(l+1)}\, \mathbf{e}_\theta \otimes \mathbf{e}_r + \mathrm{i}\, \mathbf{e}_r^\times)
\mathbf{E}^l$ at $\mathbf{r}(r, \theta, \varphi)$. -/
theorem orbitalAngMomOp_dot_separatedField3D_sphericalPt (l : ℕ) (m : ℤ) {Er Eθ Eφ : ℝ → ℂ}
    {r θ : ℝ} (hr : 0 < r) (hθ : θ ∈ Set.Ioo 0 π) (φ : ℝ)
    (hEr : DifferentiableAt ℝ Er r) (hEθ : DifferentiableAt ℝ Eθ r)
    (hEφ : DifferentiableAt ℝ Eφ r) :
    orbitalAngMomVec (separatedField3D l m Er Eθ Eφ) (realToComplexVec (colatUnitRadial θ φ))
        (sphericalPt r θ φ) =
      electrodynamicHarmonic l m θ φ *ᵥ
        ((((Real.sqrt ((l : ℝ) * ((l : ℝ) + 1)) : ℝ) : ℂ) •
            Matrix.vecMulVec (realToComplexVec (colatUnitTheta θ φ))
              (realToComplexVec (colatUnitRadial θ φ)) +
          Complex.I • crossProductMatrix ℂ (realToComplexVec (colatUnitRadial θ φ))) *ᵥ
          radialSphericalVec Er Eθ Eφ θ φ r) := by
  rw [orbitalAngMomVec_def]
  have hx : sphericalPt r θ φ ≠ 0 := sphericalPt_ne_zero hr θ φ
  have hen : euclidNormR (sphericalPt r θ φ) = r := euclidNormR_sphericalPt hr.le θ φ
  rw [← unitRadialNormal_sphericalPt hr θ φ]
  nth_rw 2 [unitRadialNormal_sphericalPt hr θ φ]
  rw [orbitalAngMomOp_dot_separatedField3D l m hx (by rwa [hen]) (by rwa [hen]) (by rwa [hen]),
    hen, unitRadialNormal_sphericalPt hr, vecHarmonic3D_sphericalPt l m hr hθ]
  have hrhs : ((((Real.sqrt ((l : ℝ) * ((l : ℝ) + 1)) : ℝ) : ℂ) •
        Matrix.vecMulVec (realToComplexVec (colatUnitTheta θ φ))
          (realToComplexVec (colatUnitRadial θ φ)) +
      Complex.I • crossProductMatrix ℂ (realToComplexVec (colatUnitRadial θ φ))) *ᵥ
      radialSphericalVec Er Eθ Eφ θ φ r) =
      radialSphericalVec 0
        (fun s ↦ ((Real.sqrt ((l : ℝ) * ((l : ℝ) + 1)) : ℝ) : ℂ) * Er s - Complex.I * Eφ s)
        (fun s ↦ Complex.I * Eθ s) θ φ r := by
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, vecMulVec_mulVec_local,
      crossProductMatrix_mulVec, radialSphericalVec_def, radialSphericalVec_def,
      dotProduct_add, dotProduct_add, dotProduct_smul, dotProduct_smul, dotProduct_smul,
      realToComplexVec_dotProduct, realToComplexVec_dotProduct, realToComplexVec_dotProduct,
      colatUnitRadial_dot_self, colatUnitRadial_dot_colatUnitTheta,
      colatUnitRadial_dot_colatUnitPhi, map_add, map_add, map_smul, map_smul, map_smul,
      cross_self, ← realToComplexVec_crossProduct, ← realToComplexVec_crossProduct,
      colatUnitRadial_cross_colatUnitTheta, colatUnitRadial_cross_colatUnitPhi,
      realToComplexVec_neg]
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, Pi.zero_apply, smul_eq_mul,
      Complex.ofReal_one, Complex.ofReal_zero]
    ring
  rw [hrhs, electrodynamicHarmonic_mulVec_radialSphericalVec]
  ext i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, zero_mul]
  ring

private lemma orbitalAngMomDiv_add_local {U V : Vec3R → Vec3C} {x : Vec3R}
    (hU : DifferentiableAt ℝ U x) (hV : DifferentiableAt ℝ V x) :
    orbitalAngMomDiv (fun y ↦ U y + V y) x = orbitalAngMomDiv U x + orbitalAngMomDiv V x := by
  rw [orbitalAngMomDiv_eq_neg_I_mul_dot_curl, orbitalAngMomDiv_eq_neg_I_mul_dot_curl,
    orbitalAngMomDiv_eq_neg_I_mul_dot_curl, curl3DC_add hU hV, dotProduct_add, mul_add]

private lemma orbitalAngMomDiv_comp_euclidNormR_smul {ψ : ℝ → ℂ} {V : Vec3R → Vec3C} {x : Vec3R}
    (hx : x ≠ 0) (hψ : DifferentiableAt ℝ ψ (euclidNormR x)) (hV : DifferentiableAt ℝ V x) :
    orbitalAngMomDiv (fun y ↦ ψ (euclidNormR y) • V y) x =
      ψ (euclidNormR x) * orbitalAngMomDiv V x := by
  have hψe : DifferentiableAt ℝ (fun y ↦ ψ (euclidNormR y)) x :=
    hψ.comp x ((contDiffAt_euclidNormR hx 1).differentiableAt one_ne_zero)
  have hxu : realToComplexVec x = (euclidNormR x : ℂ) • realToComplexVec (unitRadialNormal x) := by
    rw [← realToComplexVec_smul, euclidNormR_smul_unitRadialNormal]
  rw [orbitalAngMomDiv_eq_neg_I_mul_dot_curl, orbitalAngMomDiv_eq_neg_I_mul_dot_curl,
    curl3DC_smul_field hψe hV, grad3DC_comp_euclidNormR hx hψ, dotProduct_add, dotProduct_smul,
    smul_cross_left_local, dotProduct_smul, hxu, smul_dotProduct, dot_self_cross]
  simp only [smul_eq_mul, mul_zero, zero_add]; ring

private lemma orbitalAngMomDiv_separatedField3D (l : ℕ) (m : ℤ) {Er Eθ Eφ : ℝ → ℂ} {x : Vec3R}
    (hx : x ≠ 0) (hEr : DifferentiableAt ℝ Er (euclidNormR x))
    (hEθ : DifferentiableAt ℝ Eθ (euclidNormR x))
    (hEφ : DifferentiableAt ℝ Eφ (euclidNormR x)) :
    orbitalAngMomDiv (separatedField3D l m Er Eθ Eφ) x =
      Eθ (euclidNormR x) * ((Real.sqrt ((l : ℝ) * ((l : ℝ) + 1)) : ℝ) : ℂ) *
        scalarHarmonic3D l m x := by
  have hen : DifferentiableAt ℝ euclidNormR x :=
    (contDiffAt_euclidNormR hx 1).differentiableAt one_ne_zero
  have hu := differentiableAt_realToComplexVec_unitRadialNormal hx
  have hY := differentiableAt_scalarHarmonic3D l m hx
  have hX := differentiableAt_vecHarmonic3D l m hx
  have h1_diff : DifferentiableAt ℝ
      (fun y ↦ (Er (euclidNormR y) * scalarHarmonic3D l m y) •
        realToComplexVec (unitRadialNormal y)) x :=
    ((hEr.comp x hen).mul hY).smul hu
  have h2_diff : DifferentiableAt ℝ (fun y ↦ Eθ (euclidNormR y) • vecHarmonic3D l m y) x :=
    (hEθ.comp x hen).smul hX
  have h3_diff : DifferentiableAt ℝ
      (fun y ↦ Eφ (euclidNormR y) •
        (realToComplexVec (unitRadialNormal y) ⨯₃ vecHarmonic3D l m y)) x :=
    (hEφ.comp x hen).smul (differentiableAt_cross_vec3C hu hX)
  have h1_zero : orbitalAngMomDiv
      (fun y ↦ (Er (euclidNormR y) * scalarHarmonic3D l m y) •
        realToComplexVec (unitRadialNormal y)) x = 0 := by
    have hr_ne : (euclidNormR x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (euclidNormR_pos hx).ne'
    have hinv_diff : DifferentiableAt ℝ (fun y : Vec3R ↦ ((euclidNormR y : ℂ))⁻¹) x :=
      (((hasDerivAt_inv hr_ne).comp_ofReal).differentiableAt).comp x hen
    have hfun : (fun y ↦ (Er (euclidNormR y) * scalarHarmonic3D l m y) •
          realToComplexVec (unitRadialNormal y)) =
        fun y ↦ (Er (euclidNormR y) * scalarHarmonic3D l m y * ((euclidNormR y : ℂ))⁻¹) •
          realToComplexVec y := by
      ext y i; simp [unitRadialNormal_def, mul_assoc]
    rw [hfun]
    exact orbitalAngMomDiv_radial_eq_zero (((hEr.comp x hen).mul hY).mul hinv_diff)
  have h2_eq : orbitalAngMomDiv (fun y ↦ Eθ (euclidNormR y) • vecHarmonic3D l m y) x =
      Eθ (euclidNormR x) * (((Real.sqrt ((l : ℝ) * ((l : ℝ) + 1)) : ℝ) : ℂ) *
        scalarHarmonic3D l m x) := by
    rw [orbitalAngMomDiv_comp_euclidNormR_smul hx hEθ hX, orbitalAngMomDiv_vecHarmonic3D l m hx]
  have h3_zero : orbitalAngMomDiv
      (fun y ↦ Eφ (euclidNormR y) •
        (realToComplexVec (unitRadialNormal y) ⨯₃ vecHarmonic3D l m y)) x = 0 := by
    rw [orbitalAngMomDiv_comp_euclidNormR_smul hx hEφ (differentiableAt_cross_vec3C hu hX),
      orbitalAngMomDiv_radial_cross_vecHarmonic3D l m hx, mul_zero]
  rw [show separatedField3D l m Er Eθ Eφ =
      fun y ↦ ((Er (euclidNormR y) * scalarHarmonic3D l m y) •
          realToComplexVec (unitRadialNormal y) +
        Eθ (euclidNormR y) • vecHarmonic3D l m y) +
        Eφ (euclidNormR y) • (realToComplexVec (unitRadialNormal y) ⨯₃ vecHarmonic3D l m y) from
      funext fun y ↦ separatedField3D_def l m Er Eθ Eφ y,
    orbitalAngMomDiv_add_local (h1_diff.fun_add h2_diff) h3_diff,
    orbitalAngMomDiv_add_local h1_diff h2_diff, h1_zero, h2_eq, h3_zero]
  ring

/-- Third summand of the curl separation formula (`main.tex` line 414):
$(\mathbf{L} \cdot \mathbf{E})\, \mathbf{e}_r =
\sqrt{l(l+1)}\, F_{lm} (\mathbf{e}_r \otimes \mathbf{e}_\theta) \mathbf{E}^l$ at
$\mathbf{r}(r, \theta, \varphi)$. -/
theorem orbitalAngMomDiv_separatedField3D_sphericalPt (l : ℕ) (m : ℤ) {Er Eθ Eφ : ℝ → ℂ}
    {r θ : ℝ} (hr : 0 < r) (hθ : θ ∈ Set.Ioo 0 π) (φ : ℝ)
    (hEr : DifferentiableAt ℝ Er r) (hEθ : DifferentiableAt ℝ Eθ r)
    (hEφ : DifferentiableAt ℝ Eφ r) :
    orbitalAngMomDiv (separatedField3D l m Er Eθ Eφ) (sphericalPt r θ φ) •
        realToComplexVec (colatUnitRadial θ φ) =
      electrodynamicHarmonic l m θ φ *ᵥ
        ((((Real.sqrt ((l : ℝ) * ((l : ℝ) + 1)) : ℝ) : ℂ) •
            Matrix.vecMulVec (realToComplexVec (colatUnitRadial θ φ))
              (realToComplexVec (colatUnitTheta θ φ))) *ᵥ
          radialSphericalVec Er Eθ Eφ θ φ r) := by
  have hx : sphericalPt r θ φ ≠ 0 := sphericalPt_ne_zero hr θ φ
  have hen : euclidNormR (sphericalPt r θ φ) = r := euclidNormR_sphericalPt hr.le θ φ
  rw [orbitalAngMomDiv_separatedField3D l m hx (by rwa [hen]) (by rwa [hen]) (by rwa [hen]), hen,
    scalarHarmonic3D_sphericalPt l m hr (Set.Ioo_subset_Icc_self hθ)]
  have hrhs : ((((Real.sqrt ((l : ℝ) * ((l : ℝ) + 1)) : ℝ) : ℂ) •
        Matrix.vecMulVec (realToComplexVec (colatUnitRadial θ φ))
          (realToComplexVec (colatUnitTheta θ φ))) *ᵥ
      radialSphericalVec Er Eθ Eφ θ φ r) =
      radialSphericalVec
        (fun s ↦ ((Real.sqrt ((l : ℝ) * ((l : ℝ) + 1)) : ℝ) : ℂ) * Eθ s) 0 0 θ φ r := by
    rw [Matrix.smul_mulVec, vecMulVec_mulVec_local, radialSphericalVec_def, radialSphericalVec_def,
      dotProduct_add, dotProduct_add, dotProduct_smul, dotProduct_smul, dotProduct_smul,
      realToComplexVec_dotProduct, realToComplexVec_dotProduct, realToComplexVec_dotProduct,
      colatUnitTheta_dot_colatUnitRadial, colatUnitTheta_dot_self, colatUnitTheta_dot_colatUnitPhi]
    simp [smul_smul, mul_comm]
  rw [hrhs, electrodynamicHarmonic_mulVec_radialSphericalVec]
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, zero_mul, add_zero]
  ring

/-- Coordinate-free curl formula for `separatedField3D` at every point $\mathbf{x} \in
\mathbb{R}^3 \setminus \{0\}$. -/
theorem curl3DC_separatedField3D (l : ℕ) (m : ℤ) {Er Eθ Eφ : ℝ → ℂ} {x : Vec3R}
    (hx : x ≠ 0) (hEr : DifferentiableAt ℝ Er (euclidNormR x))
    (hEθ : DifferentiableAt ℝ Eθ (euclidNormR x))
    (hEφ : DifferentiableAt ℝ Eφ (euclidNormR x)) :
    curl3DC (separatedField3D l m Er Eθ Eφ) x =
      separatedField3D l m
        (fun s ↦ (Complex.I * ((Real.sqrt ((l : ℝ) * ((l : ℝ) + 1)) : ℝ) : ℂ) / (s : ℂ)) * Eθ s)
        (fun s ↦ -deriv Eφ s - (s : ℂ)⁻¹ * Eφ s -
          (Complex.I * ((Real.sqrt ((l : ℝ) * ((l : ℝ) + 1)) : ℝ) : ℂ) / (s : ℂ)) * Er s)
        (fun s ↦ deriv Eθ s + (s : ℂ)⁻¹ * Eθ s) x := by
  have hr_ne : (euclidNormR x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (euclidNormR_pos hx).ne'
  set u := realToComplexVec (unitRadialNormal x)
  have hu_unit : u ⬝ᵥ u = 1 := by
    rw [realToComplexVec_dotProduct, ← normSqR_def, normSqR_unitRadialNormal hx, Complex.ofReal_one]
  have hu_ortho : u ⬝ᵥ vecHarmonic3D l m x = 0 := unitRadialNormal_dot_vecHarmonic3D l m x
  rw [curl3DC_eq_radial_angMom hx (differentiableAt_separatedField3D l m hx hEr hEθ hEφ),
    orbitalAngMomVec_def, radialDerivVec_separatedField3D l m hx hEr hEθ hEφ,
    orbitalAngMomOp_dot_separatedField3D l m hx hEr hEθ hEφ,
    orbitalAngMomDiv_separatedField3D l m hx hEr hEθ hEφ, crossProductMatrix_mulVec,
    map_add, map_add, map_smul, map_smul, map_smul, cross_self, smul_zero, zero_add,
    crossProduct_self_crossProduct_of_unit_of_ortho hu_unit hu_ortho, smul_neg,
    separatedField3D_def]
  ext i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
  field_simp [hr_ne]; ring_nf; simp only [Complex.I_sq]; ring

/-- Evaluation of `radialCurlOp` on `radialSphericalVec` in the spherical triad. -/
theorem radialCurlOp_radialSphericalVec (l : ℕ) {Er Eθ Eφ : ℝ → ℂ} (θ φ : ℝ) {r : ℝ}
    (hEr : DifferentiableAt ℝ Er r) (hEθ : DifferentiableAt ℝ Eθ r)
    (hEφ : DifferentiableAt ℝ Eφ r) :
    radialCurlOp l θ φ r (radialSphericalVec Er Eθ Eφ θ φ) =
      radialSphericalVec
        (fun s ↦ (Complex.I * ((Real.sqrt ((l : ℝ) * ((l : ℝ) + 1)) : ℝ) : ℂ) / (s : ℂ)) * Eθ s)
        (fun s ↦ -deriv Eφ s - (s : ℂ)⁻¹ * Eφ s -
          (Complex.I * ((Real.sqrt ((l : ℝ) * ((l : ℝ) + 1)) : ℝ) : ℂ) / (s : ℂ)) * Er s)
        (fun s ↦ deriv Eθ s + (s : ℂ)⁻¹ * Eθ s) θ φ r := by
  rw [radialCurlOp_def, deriv_radialSphericalVec_local θ φ hEr hEθ hEφ,
    crossProductMatrix_colatUnitRadial_eq_dyads, crossProductMatrix_colatUnitPhi_eq_dyads θ φ]
  simp only [radialSphericalVec_def, Matrix.sub_mulVec, vecMulVec_mulVec_local, dotProduct_add,
    dotProduct_smul, realToComplexVec_dotProduct, colatUnitRadial_dot_self,
    colatUnitRadial_dot_colatUnitTheta, colatUnitRadial_dot_colatUnitPhi,
    colatUnitTheta_dot_colatUnitRadial, colatUnitTheta_dot_self, colatUnitTheta_dot_colatUnitPhi,
    colatUnitPhi_dot_colatUnitRadial, colatUnitPhi_dot_colatUnitTheta, colatUnitPhi_dot_self,
    Complex.ofReal_one, Complex.ofReal_zero, smul_eq_mul, mul_one, mul_zero, add_zero, zero_add]
  ext i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Separated curl identity (Eq. (33), `main.tex` lines 420–424):
$\nabla \times (F_{lm} \mathbf{E}^l) = F_{lm}(\theta, \varphi)
\left(\mathbf{e}_r^\times \partial_r + \frac{1}{r} \mathbf{e}_r^\times -
\frac{\mathrm{i}\sqrt{l(l+1)}}{r} \mathbf{e}_\varphi^\times\right) \mathbf{E}^l(r)$
for $r > 0$ and $\theta \in (0, \pi)$. -/
theorem curl3DC_separatedField3D_sphericalPt (l : ℕ) (m : ℤ) {Er Eθ Eφ : ℝ → ℂ} {r θ : ℝ}
    (hr : 0 < r) (hθ : θ ∈ Set.Ioo 0 π) (φ : ℝ)
    (hEr : DifferentiableAt ℝ Er r) (hEθ : DifferentiableAt ℝ Eθ r)
    (hEφ : DifferentiableAt ℝ Eφ r) :
    curl3DC (separatedField3D l m Er Eθ Eφ) (sphericalPt r θ φ) =
      electrodynamicHarmonic l m θ φ *ᵥ
        radialCurlOp l θ φ r (radialSphericalVec Er Eθ Eφ θ φ) := by
  have hx : sphericalPt r θ φ ≠ 0 := sphericalPt_ne_zero hr θ φ
  have hen : euclidNormR (sphericalPt r θ φ) = r := euclidNormR_sphericalPt hr.le θ φ
  rw [curl3DC_separatedField3D l m hx (by rwa [hen]) (by rwa [hen]) (by rwa [hen]),
    separatedField3D_sphericalPt _ _ _ _ _ hr hθ, radialCurlOp_radialSphericalVec l θ φ hEr hEθ hEφ]

end SeparatedCurl

/-! ### Section 2: Equivalence Between Separated Maxwell Equations and Radial ODEs -/

section MaxwellRadialEquivalence

/-- Monochromatic Maxwell equations (Eq. (24), `main.tex` lines 353–356) on
$\Omega \subseteq \mathbb{R}^3$ for wavenumber $k \in \mathbb{C}$ and radially varying scalar
permittivity $\varepsilon(r)$ and permeability $\mu(r)$:
$\nabla \times \mathbf{E} = \mathrm{i} k \mu(r) \mathbf{H}$ and
$\nabla \times \mathbf{H} = -\mathrm{i} k \varepsilon(r) \mathbf{E}$. -/
def SatisfiesIsotropicMonochromaticMaxwell (Ω : Set Vec3R) (k : ℂ) (ε μ : ℝ → ℂ)
    (E H : Vec3R → Vec3C) : Prop :=
  ∀ x ∈ Ω,
    curl3DC E x = (Complex.I * k * μ (euclidNormR x)) • H x ∧
      curl3DC H x = (-Complex.I * k * ε (euclidNormR x)) • E x

/-- Unfolding equation for `SatisfiesIsotropicMonochromaticMaxwell`. -/
theorem satisfiesIsotropicMonochromaticMaxwell_def (Ω : Set Vec3R) (k : ℂ) (ε μ : ℝ → ℂ)
    (E H : Vec3R → Vec3C) :
    SatisfiesIsotropicMonochromaticMaxwell Ω k ε μ E H =
      (∀ x ∈ Ω,
        curl3DC E x = (Complex.I * k * μ (euclidNormR x)) • H x ∧
          curl3DC H x = (-Complex.I * k * ε (euclidNormR x)) • E x) := by rfl

@[simp]
theorem satisfiesIsotropicMonochromaticMaxwell_iff (Ω : Set Vec3R) (k : ℂ) (ε μ : ℝ → ℂ)
    (E H : Vec3R → Vec3C) :
    SatisfiesIsotropicMonochromaticMaxwell Ω k ε μ E H ↔
      ∀ x ∈ Ω,
        curl3DC E x = (Complex.I * k * μ (euclidNormR x)) • H x ∧
          curl3DC H x = (-Complex.I * k * ε (euclidNormR x)) • E x := by rfl

/-- Exact bridge between `SatisfiesIsotropicMonochromaticMaxwell` at real frequency $\omega \in
\mathbb{R}$ and `Electromagnetism.SatisfiesComplexMaxwellEquations` with isotropic scalar-multiple
material tensors $\varepsilon(\|\mathbf{x}\|_2) \mathbf{1}$ and
$\mu(\|\mathbf{x}\|_2) \mathbf{1}$. -/
theorem satisfiesIsotropicMonochromaticMaxwell_iff_complexMaxwell {Ω : Set Vec3R}
    {ω : ℝ} {ε μ : ℝ → ℂ} {E H : Vec3R → Vec3C} :
    SatisfiesIsotropicMonochromaticMaxwell Ω (ω : ℂ) ε μ E H ↔
      Electromagnetism.SatisfiesComplexMaxwellEquations Ω
        (fun x ↦ ε (euclidNormR x) • (1 : Mat3C))
        (fun x ↦ μ (euclidNormR x) • (1 : Mat3C)) 0 ω E H := by
  simp [SatisfiesIsotropicMonochromaticMaxwell,
    Electromagnetism.satisfiesComplexMaxwellEquations_iff, Matrix.smul_mulVec, smul_smul,
    mul_assoc]

/-- Exact bridge between `SatisfiesIsotropicMonochromaticMaxwell` in vacuum
($\varepsilon = 1, \mu = 1, k = \omega$) and `Electromagnetism.SatisfiesFreeSpaceMaxwell`. -/
theorem satisfiesIsotropicMonochromaticMaxwell_freeSpace_iff {Ω : Set Vec3R}
    {ω : ℝ} {E H : Vec3R → Vec3C} :
    SatisfiesIsotropicMonochromaticMaxwell Ω (ω : ℂ) (fun _ ↦ 1) (fun _ ↦ 1) E H ↔
      Electromagnetism.SatisfiesFreeSpaceMaxwell Ω ω E H := by
  simp [SatisfiesIsotropicMonochromaticMaxwell, Electromagnetism.satisfiesFreeSpaceMaxwell_iff]

/-- Exact bridge between `SatisfiesIsotropicMonochromaticMaxwell` in vacuum and
`Electromagnetism.SatisfiesMaxwellEquations` with $(\mathbf{1}, \mathbf{1}, 0, 0)$. -/
theorem satisfiesIsotropicMonochromaticMaxwell_maxwellEquations_freeSpace_iff {Ω : Set Vec3R}
    {ω : ℝ} {E H : Vec3R → Vec3C} :
    SatisfiesIsotropicMonochromaticMaxwell Ω (ω : ℂ) (fun _ ↦ 1) (fun _ ↦ 1) E H ↔
      Electromagnetism.SatisfiesMaxwellEquations Ω (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 0) 0 ω E H := by
  rw [satisfiesIsotropicMonochromaticMaxwell_freeSpace_iff,
    Electromagnetism.satisfiesMaxwellEquations_freeSpace_iff]

private lemma radialSphericalVec_eq_smul_iff {A₁ A₂ A₃ B₁ B₂ B₃ : ℝ → ℂ} {c : ℂ}
    (θ φ r : ℝ) :
    radialSphericalVec A₁ A₂ A₃ θ φ r = c • radialSphericalVec B₁ B₂ B₃ θ φ r ↔
      A₁ r = c * B₁ r ∧ A₂ r = c * B₂ r ∧ A₃ r = c * B₃ r := by
  constructor
  · intro h
    have hdr := congr_arg (fun v : Vec3C ↦ realToComplexVec (colatUnitRadial θ φ) ⬝ᵥ v) h
    have hdt := congr_arg (fun v : Vec3C ↦ realToComplexVec (colatUnitTheta θ φ) ⬝ᵥ v) h
    have hdp := congr_arg (fun v : Vec3C ↦ realToComplexVec (colatUnitPhi φ) ⬝ᵥ v) h
    simp only [radialSphericalVec_def, dotProduct_add, dotProduct_smul, realToComplexVec_dotProduct,
      colatUnitRadial_dot_self, colatUnitRadial_dot_colatUnitTheta,
      colatUnitRadial_dot_colatUnitPhi, colatUnitTheta_dot_colatUnitRadial, colatUnitTheta_dot_self,
      colatUnitTheta_dot_colatUnitPhi, colatUnitPhi_dot_colatUnitRadial,
      colatUnitPhi_dot_colatUnitTheta, colatUnitPhi_dot_self, Complex.ofReal_one,
      Complex.ofReal_zero, smul_eq_mul, mul_one, mul_zero, add_zero, zero_add] at hdr hdt hdp
    exact ⟨hdr, hdt, hdp⟩
  · rintro ⟨h1, h2, h3⟩
    rw [radialSphericalVec_def, radialSphericalVec_def, h1, h2, h3]
    ext i; simp [Pi.smul_apply, smul_eq_mul]; ring

/-- Sufficiency of the radial ODE system (Eq. (34) $\Rightarrow$ Eq. (24)): if the
radial spherical profiles $(\mathbf{E}^l, \mathbf{H}^l)$ satisfy `IsRadialMaxwellPair` for every
$r > 0$, then the 3D separated fields satisfy `SatisfiesIsotropicMonochromaticMaxwell` on the
entire punctured space $\mathbb{R}^3 \setminus \{0\}$. -/
theorem separatedField3D_satisfiesIsotropicMonochromaticMaxwell (l : ℕ) (m : ℤ)
    {k : ℂ} {ε μ : ℝ → ℂ} {Er Eθ Eφ Hr Hθ Hφ : ℝ → ℂ} (θ φ : ℝ)
    (hdiff : ∀ r : ℝ, 0 < r →
      DifferentiableAt ℝ Er r ∧ DifferentiableAt ℝ Eθ r ∧ DifferentiableAt ℝ Eφ r ∧
        DifferentiableAt ℝ Hr r ∧ DifferentiableAt ℝ Hθ r ∧ DifferentiableAt ℝ Hφ r)
    (hode : ∀ r : ℝ, 0 < r →
      IsRadialMaxwellPair l k ε μ θ φ
        (radialSphericalVec Er Eθ Eφ θ φ) (radialSphericalVec Hr Hθ Hφ θ φ) r) :
    SatisfiesIsotropicMonochromaticMaxwell {x : Vec3R | x ≠ 0} k ε μ
      (separatedField3D l m Er Eθ Eφ) (separatedField3D l m Hr Hθ Hφ) := by
  intro x hx
  have hr : 0 < euclidNormR x := euclidNormR_pos hx
  obtain ⟨hEr, hEθ, hEφ, hHr, hHθ, hHφ⟩ := hdiff (euclidNormR x) hr
  have hpair := hode (euclidNormR x) hr
  rw [isRadialMaxwellPair_iff] at hpair
  obtain ⟨hcurlE, hcurlH⟩ := hpair
  rw [radialCurlOp_radialSphericalVec l θ φ hEr hEθ hEφ, radialSphericalVec_eq_smul_iff] at hcurlE
  rw [radialCurlOp_radialSphericalVec l θ φ hHr hHθ hHφ, radialSphericalVec_eq_smul_iff] at hcurlH
  rcases hcurlE with ⟨hE1, hE2, hE3⟩
  rcases hcurlH with ⟨hH1, hH2, hH3⟩
  constructor
  · rw [curl3DC_separatedField3D l m hx hEr hEθ hEφ, separatedField3D_def, separatedField3D_def,
      hE1, hE2, hE3]
    ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  · rw [curl3DC_separatedField3D l m hx hHr hHθ hHφ, separatedField3D_def, separatedField3D_def,
      hH1, hH2, hH3]
    ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Necessity of the radial ODE system (Eq. (24) $\Rightarrow$ Eq. (34)): for $l \ge 1$
and $|m| \le l$, if a separated electromagnetic field pair satisfies Maxwell's equations on the
sphere of radius $r > 0$ away from the poles, then its radial profile satisfies
`IsRadialMaxwellPair` at radius $r$ for every $(\theta, \varphi)$ via orthonormalization of
$F_{lm}$. -/
theorem isRadialMaxwellPair_of_separated_maxwell {l : ℕ} {m : ℤ} {k : ℂ} {ε μ : ℝ → ℂ}
    {Er Eθ Eφ Hr Hθ Hφ : ℝ → ℂ} {r : ℝ} (hl : 1 ≤ l) (hm : |m| ≤ (l : ℤ)) (hr : 0 < r)
    (hEr : DifferentiableAt ℝ Er r) (hEθ : DifferentiableAt ℝ Eθ r)
    (hEφ : DifferentiableAt ℝ Eφ r) (hHr : DifferentiableAt ℝ Hr r)
    (hHθ : DifferentiableAt ℝ Hθ r) (hHφ : DifferentiableAt ℝ Hφ r)
    (hmax : ∀ θ' ∈ Set.Ioo (0 : ℝ) π, ∀ φ' : ℝ,
      curl3DC (separatedField3D l m Er Eθ Eφ) (sphericalPt r θ' φ') =
          (Complex.I * k * μ r) • separatedField3D l m Hr Hθ Hφ (sphericalPt r θ' φ') ∧
        curl3DC (separatedField3D l m Hr Hθ Hφ) (sphericalPt r θ' φ') =
          (-Complex.I * k * ε r) • separatedField3D l m Er Eθ Eφ (sphericalPt r θ' φ'))
    (θ φ : ℝ) :
    IsRadialMaxwellPair l k ε μ θ φ
      (radialSphericalVec Er Eθ Eφ θ φ) (radialSphericalVec Hr Hθ Hφ θ φ) r := by
  have hextract {A₁ A₂ A₃ B₁ B₂ B₃ : ℝ → ℂ} {c : ℂ}
      (hA₁ : DifferentiableAt ℝ A₁ r) (hA₂ : DifferentiableAt ℝ A₂ r)
      (hA₃ : DifferentiableAt ℝ A₃ r)
      (hpt : ∀ θ' ∈ Set.Ioo (0 : ℝ) π, ∀ φ' : ℝ,
        curl3DC (separatedField3D l m A₁ A₂ A₃) (sphericalPt r θ' φ') =
          c • separatedField3D l m B₁ B₂ B₃ (sphericalPt r θ' φ')) :
      radialCurlOp l θ φ r (radialSphericalVec A₁ A₂ A₃ θ φ) =
        c • radialSphericalVec B₁ B₂ B₃ θ φ r := by
    let vL : Vec3C :=
      ![(Complex.I * ((Real.sqrt ((l : ℝ) * ((l : ℝ) + 1)) : ℝ) : ℂ) / (r : ℂ)) * A₂ r,
        -deriv A₃ r - (r : ℂ)⁻¹ * A₃ r -
          (Complex.I * ((Real.sqrt ((l : ℝ) * ((l : ℝ) + 1)) : ℝ) : ℂ) / (r : ℂ)) * A₁ r,
        deriv A₂ r + (r : ℂ)⁻¹ * A₂ r]
    let vR : Vec3C := c • ![B₁ r, B₂ r, B₃ r]
    have hvec_eq : ∀ θ' ∈ Set.Ioo (0 : ℝ) π, ∀ φ' : ℝ,
        electrodynamicHarmonicSpherical l m θ' φ' *ᵥ vL =
          electrodynamicHarmonicSpherical l m θ' φ' *ᵥ vR := by
      intro θ' hθ' φ'
      have h1 := hpt θ' hθ' φ'
      rw [curl3DC_separatedField3D_sphericalPt l m hr hθ' φ' hA₁ hA₂ hA₃,
        radialCurlOp_radialSphericalVec l θ' φ' hA₁ hA₂ hA₃,
        separatedField3D_sphericalPt_spherical l m B₁ B₂ B₃ hr hθ' φ', ← Matrix.mulVec_smul] at h1
      rw [radialSphericalVec_eq_sphericalFrameMat_mulVec, Matrix.mulVec_mulVec,
        ← electrodynamicHarmonicSpherical_def] at h1
      exact h1
    have hL_int := orthog_electrodynamicHarmonicSpherical_mulVec hl hl hm hm vL
    have hR_int := orthog_electrodynamicHarmonicSpherical_mulVec hl hl hm hm vR
    simp only [↓reduceIte] at hL_int hR_int
    have hint_eq : (∫ θ' in (0 : ℝ)..π,
          (Real.sin θ' : ℂ) •
            ∫ φ' in (0 : ℝ)..(2 * π),
              (electrodynamicHarmonicSpherical l m θ' φ')ᴴ *ᵥ
                (electrodynamicHarmonicSpherical l m θ' φ' *ᵥ vL)) =
        ∫ θ' in (0 : ℝ)..π,
          (Real.sin θ' : ℂ) •
            ∫ φ' in (0 : ℝ)..(2 * π),
              (electrodynamicHarmonicSpherical l m θ' φ')ᴴ *ᵥ
                (electrodynamicHarmonicSpherical l m θ' φ' *ᵥ vR) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton π)] with θ' hθ'π hθ'u
      rw [Set.uIoc_of_le Real.pi_pos.le] at hθ'u
      have hθ' : θ' ∈ Set.Ioo (0 : ℝ) π := ⟨hθ'u.1, lt_of_le_of_ne hθ'u.2 hθ'π⟩
      congr 1
      refine intervalIntegral.integral_congr fun φ' _ ↦ ?_
      rw [hvec_eq θ' hθ' φ']
    rw [hL_int, hR_int] at hint_eq
    rw [radialCurlOp_radialSphericalVec l θ φ hA₁ hA₂ hA₃, radialSphericalVec_eq_smul_iff]
    exact ⟨congr_fun hint_eq 0, congr_fun hint_eq 1, congr_fun hint_eq 2⟩
  rw [isRadialMaxwellPair_iff]
  exact ⟨hextract hEr hEθ hEφ fun θ' hθ' φ' ↦ (hmax θ' hθ' φ').1,
    hextract hHr hHθ hHφ fun θ' hθ' φ' ↦ (hmax θ' hθ' φ').2⟩

/-- Full bidirectional equivalence (Eq. (24) $\Leftrightarrow$ Eq. (34)) between
`SatisfiesIsotropicMonochromaticMaxwell` on $\mathbb{R}^3 \setminus \{0\}$ for a separated mode
$(l, m)$ ($l \ge 1$, $|m| \le l$) and `IsRadialMaxwellPair` for all $r > 0$. -/
theorem separatedField3D_satisfiesMaxwell_iff_isRadialMaxwellPair {l : ℕ} {m : ℤ}
    (hl : 1 ≤ l) (hm : |m| ≤ (l : ℤ)) {k : ℂ} {ε μ : ℝ → ℂ}
    {Er Eθ Eφ Hr Hθ Hφ : ℝ → ℂ} (θ φ : ℝ)
    (hdiff : ∀ r : ℝ, 0 < r →
      DifferentiableAt ℝ Er r ∧ DifferentiableAt ℝ Eθ r ∧ DifferentiableAt ℝ Eφ r ∧
        DifferentiableAt ℝ Hr r ∧ DifferentiableAt ℝ Hθ r ∧ DifferentiableAt ℝ Hφ r) :
    SatisfiesIsotropicMonochromaticMaxwell {x : Vec3R | x ≠ 0} k ε μ
        (separatedField3D l m Er Eθ Eφ) (separatedField3D l m Hr Hθ Hφ) ↔
      ∀ r : ℝ, 0 < r →
        IsRadialMaxwellPair l k ε μ θ φ
          (radialSphericalVec Er Eθ Eφ θ φ) (radialSphericalVec Hr Hθ Hφ θ φ) r := by
  constructor
  · intro hmax r hr
    obtain ⟨hEr, hEθ, hEφ, hHr, hHθ, hHφ⟩ := hdiff r hr
    refine isRadialMaxwellPair_of_separated_maxwell hl hm hr hEr hEθ hEφ hHr hHθ hHφ ?_ θ φ
    intro θ' _ φ'
    have hpt := hmax (sphericalPt r θ' φ') (sphericalPt_ne_zero hr θ' φ')
    simpa [euclidNormR_sphericalPt hr.le θ' φ'] using hpt
  · exact separatedField3D_satisfiesIsotropicMonochromaticMaxwell l m θ φ hdiff

end MaxwellRadialEquivalence

end Papers.arxiv_0803_4093
