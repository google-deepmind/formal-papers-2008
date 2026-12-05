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

public import Papers.arxiv_0803_4093.AngularMomentum
public import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.Harmonics
public import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.Orthogonality
public import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.SolidHarmonics

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.Calculus.FDeriv.OfReal
import TauCeti.RingTheory.MvPolynomial.Homogeneous

/-!
# Scalar and Vector Spherical Harmonics

Formalizes the scalar spherical harmonics $Y_{lm}(\theta, \varphi)$ and their homogeneous
degree-zero 3D extensions, the eigenvalue equations $\mathbf{L}^2 Y_{lm} = l(l+1) Y_{lm}$ and
$L_z Y_{lm} = m Y_{lm}$, the ladder operator actions $L_\pm Y_{lm}$ (with a counterexample for the
omitted $\mathrm{i}$ in $L_\pm = L_x \pm L_y$), scalar orthonormality, and the vector spherical
harmonics $\mathbf{X}_{lm} = \frac{1}{\sqrt{l(l+1)}} \mathbf{L} Y_{lm}$ together with their radial
orthogonality, $\mathbf{L}^2$ eigenfunction equation, $L^2(\mathbb{S}^2)$ orthonormality,
cross-product orthogonality, and angular-momentum divergence identities.

## Main declarations

* Scalar harmonics: `scalarSphericalHarmonic`, `scalarHarmonic3D`, `scalarHarmonic3D_sphericalPt`,
  `scalarHarmonic3D_smul_pos`, `contDiffAt_scalarHarmonic3D`, `differentiableAt_scalarHarmonic3D`,
  `radialDerivOp_scalarHarmonic3D`, `deriv_radial_scalarHarmonic3D`.
* Eigenvalues and ladders: `orbitalAngMomSq_scalarHarmonic3D`, `orbitalAngMomZ_scalarHarmonic3D`,
  `angMomPlus_scalarHarmonic3D`, `angMomMinus_scalarHarmonic3D`,
  `naiveAngMomPlus_scalarHarmonic3D_one_zero_ne`.
* Scalar orthonormality: `orthog_scalarSphericalHarmonic`.
* Vector harmonics: `vecSphericalHarmonic`, `vecHarmonic3D`, `vecHarmonic3D_sphericalPt`,
  `contDiffAt_vecHarmonic3D`, `differentiableAt_vecHarmonic3D`,
  `colatUnitRadial_dot_vecSphericalHarmonic`, `vecSphericalHarmonic_dot_colatUnitRadial`,
  `hermitianDot_colatUnitRadial_vecSphericalHarmonic`, `orbitalAngMomSq_vecHarmonic3D`,
  `orthog_vecSphericalHarmonic`, `orthog_cross_vecSphericalHarmonic`,
  `orbitalAngMomDiv_vecHarmonic3D`, `orbitalAngMomDiv_radial_cross_vecHarmonic3D`.

## Source correspondence

* `main.tex` (`arXiv:0803.4093v1`, Sections 2 and 3.2):
  - Eq. (5), Eq. (6), Eq. (7): `scalarSphericalHarmonic`, `scalarHarmonic3D`,
    `orbitalAngMomSq_scalarHarmonic3D`, `orbitalAngMomZ_scalarHarmonic3D`,
    `orthog_scalarSphericalHarmonic`.
  - Eq. (8), Eq. (9), Eq. (10), Eq. (11):
    `vecSphericalHarmonic`, `vecHarmonic3D`, `orbitalAngMomSq_vecHarmonic3D`,
    `orthog_vecSphericalHarmonic`, `orthog_cross_vecSphericalHarmonic`,
    `orbitalAngMomDiv_vecHarmonic3D`, `orbitalAngMomDiv_radial_cross_vecHarmonic3D`.
  - Section 3.2 ladder action on $Y_{lm}$ (and omitted-$\mathrm{i}$ erratum at lines 263, 271):
    `angMomPlus_scalarHarmonic3D`, `angMomMinus_scalarHarmonic3D`,
    `naiveAngMomPlus_scalarHarmonic3D_one_zero_ne`.

## Formalization Notes

* Section 3.2 (lines 263 and 271 of `main.tex` in `arXiv:0803.4093v1`) writes $L_\pm = L_x \pm L_y$
  without the factor $\mathrm{i}$ before $L_y$; under that literal definition the raising relation
  $L_+ Y_{10} = \sqrt{2}\, Y_{11}$ fails (`naiveAngMomPlus_scalarHarmonic3D_one_zero_ne`), whereas
  both ladder relations hold for $L_\pm = L_x \pm \mathrm{i} L_y$ (`angMomPlus_scalarHarmonic3D`,
  `angMomMinus_scalarHarmonic3D`).
-/

public section

namespace Papers.arxiv_0803_4093

open Electromagnetism Geometry.Sphere MeasureTheory SphericalHarmonic
open scoped Matrix Real Topology

/-! ### Section 1: Scalar Spherical Harmonics and 3D Homogeneous Extensions -/

section ScalarHarmonics

/-- Scalar spherical harmonic $Y_{lm}(\theta, \varphi)$ in colatitude $\theta$ and azimuth
$\varphi$. -/
noncomputable def scalarSphericalHarmonic (l : ℕ) (m : ℤ) (θ φ : ℝ) : ℂ :=
  SphericalHarmonic.sphericalHarmonic l m φ θ

/-- Unfolding equation for `scalarSphericalHarmonic`. -/
theorem scalarSphericalHarmonic_def (l : ℕ) (m : ℤ) (θ φ : ℝ) :
    scalarSphericalHarmonic l m θ φ = SphericalHarmonic.sphericalHarmonic l m φ θ := by rfl

/-- Homogeneous degree-zero three-dimensional extension $r^{-l} \mathcal{Y}_{lm}(\mathbf{x})$ of
the scalar spherical harmonic $Y_{lm}$. -/
noncomputable def scalarHarmonic3D (l : ℕ) (m : ℤ) (x : Vec3R) : ℂ :=
  ((euclidNormR x : ℂ) ^ l)⁻¹ *
    MvPolynomial.eval (realToComplexVec x) (SphericalHarmonic.solidHarmonicPoly3D l m)

/-- Unfolding equation for `scalarHarmonic3D`. -/
theorem scalarHarmonic3D_def (l : ℕ) (m : ℤ) (x : Vec3R) :
    scalarHarmonic3D l m x = ((euclidNormR x : ℂ) ^ l)⁻¹ *
      MvPolynomial.eval (realToComplexVec x) (SphericalHarmonic.solidHarmonicPoly3D l m) := by rfl

/-- Evaluation of `scalarHarmonic3D` in spherical coordinates $(r, \theta, \varphi)$ for $r > 0$
and $\theta \in [0, \pi]$ recovers $Y_{lm}(\theta, \varphi)$. -/
theorem scalarHarmonic3D_sphericalPt (l : ℕ) (m : ℤ) {r θ : ℝ} (hr : 0 < r)
    (hθ : θ ∈ Set.Icc 0 π) (φ : ℝ) :
    scalarHarmonic3D l m (sphericalPt r θ φ) = scalarSphericalHarmonic l m θ φ := by
  have hrC : (r : ℂ) ^ l ≠ 0 := pow_ne_zero l (Complex.ofReal_ne_zero.mpr hr.ne')
  have hpt : realToComplexVec (sphericalPt r θ φ) =
      fun i ↦ ((SphericalHarmonic.polarPoint3D r θ φ i : ℝ) : ℂ) := by
    ext i; fin_cases i <;> simp [sphericalPt_def, colatUnitRadial_def, mul_assoc]
  rw [scalarHarmonic3D_def, euclidNormR_sphericalPt hr.le, hpt,
    SphericalHarmonic.eval_solidHarmonicPoly3D_polarPoint3D l m r hθ φ,
    ← mul_assoc, inv_mul_cancel₀ hrC, one_mul, scalarSphericalHarmonic_def]

private lemma eval_solidHarmonicPoly3D_smul (l : ℕ) (m : ℤ) (s : ℝ) (x : Vec3R) :
    MvPolynomial.eval (realToComplexVec (s • x)) (SphericalHarmonic.solidHarmonicPoly3D l m) =
      (s : ℂ) ^ l *
        MvPolynomial.eval (realToComplexVec x) (SphericalHarmonic.solidHarmonicPoly3D l m) := by
  have hhom := (SphericalHarmonic.mem_complexHarmonicHomog3D_iff.mp
    (SphericalHarmonic.solidHarmonicPoly3D_mem_complexHarmonicHomog3D l m)).1
  rw [realToComplexVec_smul, hhom.eval_smul]

/-- Positive radial scaling invariance of `scalarHarmonic3D`. -/
theorem scalarHarmonic3D_smul_pos (l : ℕ) (m : ℤ) {s : ℝ} (hs : 0 < s) (x : Vec3R) :
    scalarHarmonic3D l m (s • x) = scalarHarmonic3D l m x := by
  have hsC : (s : ℂ) ^ l ≠ 0 := pow_ne_zero l (Complex.ofReal_ne_zero.mpr hs.ne')
  rw [scalarHarmonic3D_def, scalarHarmonic3D_def, euclidNormR_smul_nonneg hs.le,
    eval_solidHarmonicPoly3D_smul, Complex.ofReal_mul, mul_pow, mul_inv]
  field_simp [hsC]

private lemma contDiff_eval_mvPoly (p : MvPolynomial (Fin 3) ℂ) (n : WithTop ℕ∞) :
    ContDiff ℝ n (fun x : Vec3R ↦ MvPolynomial.eval (realToComplexVec x) p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using contDiff_const
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | mul_X p i hp =>
    have hc : ContDiff ℝ n (fun x : Vec3R ↦ (x i : ℂ)) := Complex.ofRealCLM.contDiff.comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).contDiff
    simpa only [map_mul, MvPolynomial.eval_X, realToComplexVec_apply] using hp.mul hc

private lemma contDiff_normSqR (n : WithTop ℕ∞) : ContDiff ℝ n normSqR := by
  have hc (i : Fin 3) : ContDiff ℝ n (fun x : Vec3R ↦ x i) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).contDiff
  rw [show normSqR = fun x : Vec3R ↦ x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 by
    ext x; exact normSqR_eq_sum_sq x]
  exact (((hc 0).pow 2).add ((hc 1).pow 2)).add ((hc 2).pow 2)

private lemma contDiffAt_euclidNormR {x : Vec3R} (hx : x ≠ 0) (n : WithTop ℕ∞) :
    ContDiffAt ℝ n euclidNormR x := by
  rw [show euclidNormR = Real.sqrt ∘ normSqR by ext y; exact euclidNormR_def y]
  exact (Real.contDiffAt_sqrt (normSqR_pos hx).ne').comp x (contDiff_normSqR n).contDiffAt

/-- Smoothness of `scalarHarmonic3D` away from the origin. -/
theorem contDiffAt_scalarHarmonic3D (l : ℕ) (m : ℤ) {x : Vec3R} (hx : x ≠ 0) (n : WithTop ℕ∞) :
    ContDiffAt ℝ n (scalarHarmonic3D l m) x := by
  have hinv : ContDiffAt ℝ n (fun y : Vec3R ↦ ((euclidNormR y : ℂ) ^ l)⁻¹) x := by
    rw [show (fun y : Vec3R ↦ ((euclidNormR y : ℂ) ^ l)⁻¹) =
      fun y ↦ (((euclidNormR y ^ l)⁻¹ : ℝ) : ℂ) by ext y; simp]
    exact Complex.ofRealCLM.contDiff.contDiffAt.comp x
      (((contDiffAt_euclidNormR hx n).pow l).inv (pow_ne_zero l (euclidNormR_pos hx).ne'))
  exact hinv.mul (contDiff_eval_mvPoly (SphericalHarmonic.solidHarmonicPoly3D l m) n).contDiffAt

/-- Differentiability of `scalarHarmonic3D` away from the origin. -/
theorem differentiableAt_scalarHarmonic3D (l : ℕ) (m : ℤ) {x : Vec3R} (hx : x ≠ 0) :
    DifferentiableAt ℝ (scalarHarmonic3D l m) x :=
  (contDiffAt_scalarHarmonic3D l m hx 1).differentiableAt one_ne_zero

/-- Radial derivative of `scalarHarmonic3D` vanishes away from the origin. -/
theorem radialDerivOp_scalarHarmonic3D (l : ℕ) (m : ℤ) {x : Vec3R} (hx : x ≠ 0) :
    radialDerivOp (scalarHarmonic3D l m) x = 0 := by
  set r := euclidNormR x; set u := unitRadialNormal x
  have hru : r • u = x := euclidNormR_smul_unitRadialNormal x
  have hf : DifferentiableAt ℝ (scalarHarmonic3D l m) (r • u) := by
    rw [hru]; exact differentiableAt_scalarHarmonic3D l m hx
  have hd1 : HasDerivAt (fun s : ℝ ↦ scalarHarmonic3D l m (s • u))
      (radialDerivOp (scalarHarmonic3D l m) x) r := by
    refine (hf.hasFDerivAt.comp_hasDerivAt r
      (by simpa using (hasDerivAt_id' r).smul_const u)).congr_deriv ?_
    have hu : u = ∑ i : Fin 3, u i • stdBasisR i := by ext j; fin_cases j <;> simp [stdBasisR_apply]
    rw [hru, radialDerivOp_def]; conv_lhs => arg 2; rw [hu]
    rw [map_sum]; simp [Complex.real_smul, dotProduct, Fin.sum_univ_three, grad3DC_apply,
      partialDerivC_def, u]
  have hev : (fun s : ℝ ↦ scalarHarmonic3D l m (s • u)) =ᶠ[𝓝 r] fun _ ↦ scalarHarmonic3D l m u := by
    filter_upwards [Ioi_mem_nhds (euclidNormR_pos hx)] with s hs
      using scalarHarmonic3D_smul_pos l m hs u
  exact hd1.unique ((hasDerivAt_const r (scalarHarmonic3D l m u)).congr_of_eventuallyEq hev)

/-- Radial slice derivative of `scalarHarmonic3D` along `sphericalPt s θ φ` vanishes for $r > 0$. -/
theorem deriv_radial_scalarHarmonic3D (l : ℕ) (m : ℤ) {r : ℝ} (hr : 0 < r) (θ φ : ℝ) :
    deriv (fun s ↦ scalarHarmonic3D l m (sphericalPt s θ φ)) r = 0 := by
  have hev : (fun s : ℝ ↦ scalarHarmonic3D l m (sphericalPt s θ φ)) =ᶠ[𝓝 r]
      fun _ ↦ scalarHarmonic3D l m (colatUnitRadial θ φ) := by
    filter_upwards [Ioi_mem_nhds hr] with s hs
    simpa [sphericalPt_def] using scalarHarmonic3D_smul_pos l m hs (colatUnitRadial θ φ)
  rw [hev.deriv_eq, deriv_const]

end ScalarHarmonics

/-! ### Section 2: Angular-Momentum Eigenvalue Equations and Ladder Operators -/

section EigenvaluesAndLadders

private lemma partialDerivC_eval_mvPoly (p : MvPolynomial (Fin 3) ℂ) (i : Fin 3) (x : Vec3R) :
    partialDerivC i (fun y : Vec3R ↦ MvPolynomial.eval (realToComplexVec y) p) x =
      MvPolynomial.eval (realToComplexVec x) (MvPolynomial.pderiv i p) := by
  have hcoord (j : Fin 3) :
      partialDerivC i (fun y : Vec3R ↦ (y j : ℂ)) x = if i = j then 1 else 0 := by
    have hfd : HasFDerivAt (fun y : Vec3R ↦ y j)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j) x :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j).hasFDerivAt
    rw [partialDerivC_def, TauCeti.fderiv_ofReal_comp_apply, hfd.fderiv]
    rcases eq_or_ne i j with rfl | hij
    · simp [stdBasisR_apply]
    · simp [stdBasisR_apply, hij, hij.symm]
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    have hdp := (contDiff_eval_mvPoly p 1).contDiffAt.differentiableAt one_ne_zero (x := x)
    have hdq := (contDiff_eval_mvPoly q 1).contDiffAt.differentiableAt one_ne_zero (x := x)
    simp only [map_add]; rw [partialDerivC_add hdp hdq i, hp, hq]
  | mul_X p j hp =>
    have hdp := (contDiff_eval_mvPoly p 1).contDiffAt.differentiableAt one_ne_zero (x := x)
    have hdj : DifferentiableAt ℝ (fun y : Vec3R ↦ (y j : ℂ)) x :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j).differentiableAt.ofReal_comp
    rw [show (fun y : Vec3R ↦ MvPolynomial.eval (realToComplexVec y) (p * MvPolynomial.X j)) =
        fun y ↦ MvPolynomial.eval (realToComplexVec y) p * (y j : ℂ) by ext y; simp,
      partialDerivC_smul_field hdp hdj i, hp, hcoord j, Derivation.leibniz, MvPolynomial.pderiv_X]
    rcases eq_or_ne i j with rfl | hij
    · simp [mul_comm, add_comm]
    · simp [hij, hij.symm, mul_comm, add_comm]

private lemma orbitalAngMomSq_solidHarmonicPoly3D (l : ℕ) (m : ℤ) {x : Vec3R} (hx : x ≠ 0) :
    orbitalAngMomSq (fun y : Vec3R ↦ MvPolynomial.eval (realToComplexVec y)
      (SphericalHarmonic.solidHarmonicPoly3D l m)) x =
      (l : ℂ) * ((l : ℂ) + 1) *
        MvPolynomial.eval (realToComplexVec x) (SphericalHarmonic.solidHarmonicPoly3D l m) := by
  set P : Vec3R → ℂ := fun y ↦
    MvPolynomial.eval (realToComplexVec y) (SphericalHarmonic.solidHarmonicPoly3D l m)
  have hlap0 : laplacian3DC P x = 0 := by
    have hharm := (SphericalHarmonic.mem_complexHarmonicHomog3D_iff.mp
      (SphericalHarmonic.solidHarmonicPoly3D_mem_complexHarmonicHomog3D l m)).2
    have hstep (i : Fin 3) : partialDerivC i (partialDerivC i P) x = MvPolynomial.eval
        (realToComplexVec x) (MvPolynomial.pderiv i (MvPolynomial.pderiv i
          (solidHarmonicPoly3D l m))) := by
      rw [show partialDerivC i P = fun y ↦ MvPolynomial.eval (realToComplexVec y)
          (MvPolynomial.pderiv i (solidHarmonicPoly3D l m)) by
          ext y; exact partialDerivC_eval_mvPoly _ i y, partialDerivC_eval_mvPoly]
    rw [laplacian3DC_def]; simp_rw [hstep, ← map_sum, hharm, map_zero]
  have hP2 : ContDiffAt ℝ 2 P x :=
    (contDiff_eval_mvPoly (SphericalHarmonic.solidHarmonicPoly3D l m) 2).contDiffAt
  have hlap := laplacian3DC_eq_radial_sub_angMomSq hx hP2
  rw [hlap0] at hlap
  set u := unitRadialNormal x; set r₀ := euclidNormR x
  have hPu : P (r₀ • u) = P x := by rw [euclidNormR_smul_unitRadialNormal]
  have hslice (s : ℝ) : P (s • u) = (s : ℂ) ^ l * P u := eval_solidHarmonicPoly3D_smul l m s u
  have hrad : deriv (fun r : ℝ ↦ (r : ℂ) ^ 2 * deriv (fun s : ℝ ↦ P (s • u)) r) r₀ =
      (l : ℂ) * ((l : ℂ) + 1) * P x := by
    simp_rw [hslice]
    rcases Nat.eq_zero_or_pos l with rfl | hl
    · simp
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne'
      have hdk (k : ℕ) (r : ℝ) (c : ℂ) : deriv (fun s : ℝ ↦ (s : ℂ) ^ (k + 1) * c) r =
          ((k + 1 : ℕ) : ℂ) * (r : ℂ) ^ k * c := by
        simpa [Nat.add_sub_cancel, mul_assoc] using
          (((Complex.ofRealCLM.hasDerivAt (x := r)).fun_pow (k + 1)).mul_const c).deriv
      have hfun : (fun r : ℝ ↦ (r : ℂ) ^ 2 * deriv (fun s : ℝ ↦ (s : ℂ) ^ (d + 1) * P u) r) =
          fun r : ℝ ↦ (r : ℂ) ^ ((d + 1) + 1) * (((d + 1 : ℕ) : ℂ) * P u) := by
        ext r; rw [hdk d r (P u)]; ring
      rw [hfun, hdk (d + 1) r₀ (((d + 1 : ℕ) : ℂ) * P u), ← hPu, hslice r₀,
        Nat.succ_eq_add_one]; push_cast; ring
  rw [hrad] at hlap
  have hr2 : (normSqR x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (normSqR_pos hx).ne'
  have hsub : (normSqR x : ℂ)⁻¹ * ((l : ℂ) * ((l : ℂ) + 1) * P x - orbitalAngMomSq P x) = 0 := by
    linear_combination -hlap
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_left (inv_ne_zero hr2))).symm

private lemma grad3DC_comp_normSqR {φ : ℝ → ℝ} {x : Vec3R}
    (hφ : DifferentiableAt ℝ φ (normSqR x)) :
    grad3DC (fun y : Vec3R ↦ (φ (normSqR y) : ℂ)) x =
      ((2 * deriv φ (normSqR x) : ℝ) : ℂ) • realToComplexVec x := by
  ext i
  let pr (j : Fin 3) := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j
  have hc (j : Fin 3) : HasFDerivAt (fun y : Vec3R ↦ y j * y j) (x j • pr j + x j • pr j) x :=
    (pr j).hasFDerivAt.mul (pr j).hasFDerivAt
  have hnsq : HasFDerivAt normSqR (((x 0 • pr 0 + x 0 • pr 0) + (x 1 • pr 1 + x 1 • pr 1)) +
      (x 2 • pr 2 + x 2 • pr 2)) x := by
    rw [show normSqR = fun y : Vec3R ↦ (y 0 * y 0 + y 1 * y 1) + y 2 * y 2 by
      ext y; rw [normSqR_eq_sum_sq]; ring]
    exact ((hc 0).add (hc 1)).add (hc 2)
  have hfd := hφ.hasDerivAt.comp_hasFDerivAt x hnsq
  change HasFDerivAt (fun y : Vec3R ↦ φ (normSqR y)) _ x at hfd
  rw [grad3DC_apply, partialDerivC_def, TauCeti.fderiv_ofReal_comp_apply, hfd.fderiv]
  fin_cases i <;> simp [pr, stdBasisR_apply] <;> ring

private lemma orbitalAngMomOp_radial_mul {φ : ℝ → ℝ} {g : Vec3R → ℂ} {x : Vec3R}
    (hφ : DifferentiableAt ℝ φ (normSqR x)) (hg : DifferentiableAt ℝ g x) :
    orbitalAngMomOp (fun y ↦ (φ (normSqR y) : ℂ) * g y) x =
      (φ (normSqR x) : ℂ) • orbitalAngMomOp g x := by
  have hd_rad : DifferentiableAt ℝ (fun y : Vec3R ↦ (φ (normSqR y) : ℂ)) x :=
    (hφ.comp x ((contDiff_normSqR 1).contDiffAt.differentiableAt one_ne_zero)).ofReal_comp
  have hgrad : grad3DC (fun y ↦ (φ (normSqR y) : ℂ) * g y) x =
      g x • grad3DC (fun y ↦ (φ (normSqR y) : ℂ)) x + (φ (normSqR x) : ℂ) • grad3DC g x := by
    ext i; simp only [grad3DC_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      partialDerivC_smul_field hd_rad hg i]; ring
  rw [orbitalAngMomOp_def, hgrad, grad3DC_comp_normSqR hφ, map_add, map_smul, map_smul,
    map_smul, cross_self, smul_zero, smul_zero, zero_add, orbitalAngMomOp_def, smul_comm]

private lemma contDiffAt_orbitalAngMomComp_local {f : Vec3R → ℂ} {x : Vec3R} {n : WithTop ℕ∞}
    (hf : ContDiffAt ℝ (n + 1) f x) (k : Fin 3) : ContDiffAt ℝ n (orbitalAngMomComp k f) x := by
  have hc (j : Fin 3) : ContDiffAt ℝ n (fun y : Vec3R ↦ (y j : ℂ)) x :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp x
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j).contDiff.contDiffAt
  have hp (i : Fin 3) : ContDiffAt ℝ n (partialDerivC i f) x :=
    (ContinuousLinearMap.apply ℝ ℂ (stdBasisR i)).contDiff.contDiffAt.comp x
      (hf.fderiv_right le_rfl)
  fin_cases k <;> dsimp
  · rw [funext (orbitalAngMomComp_zero f)]
    exact contDiffAt_const.mul (((hc 1).mul (hp 2)).sub ((hc 2).mul (hp 1)))
  · rw [funext (orbitalAngMomComp_one f)]
    exact contDiffAt_const.mul (((hc 2).mul (hp 0)).sub ((hc 0).mul (hp 2)))
  · rw [funext (orbitalAngMomComp_two f)]
    exact contDiffAt_const.mul (((hc 0).mul (hp 1)).sub ((hc 1).mul (hp 0)))

private lemma orbitalAngMomComp_congr_nhds_local {g h : Vec3R → ℂ} {x : Vec3R}
    (hgh : g =ᶠ[𝓝 x] h) (k : Fin 3) : orbitalAngMomComp k g x = orbitalAngMomComp k h x := by
  fin_cases k <;> dsimp <;> simp [orbitalAngMomComp_zero, orbitalAngMomComp_one,
    orbitalAngMomComp_two, partialDerivC_congr_nhds hgh]

/-- Squared orbital angular momentum eigenvalue equation
$\mathbf{L}^2 Y_{lm}(\mathbf{x}) = l(l+1) Y_{lm}(\mathbf{x})$ for $\mathbf{x} \ne 0$. -/
theorem orbitalAngMomSq_scalarHarmonic3D (l : ℕ) (m : ℤ) {x : Vec3R} (hx : x ≠ 0) :
    orbitalAngMomSq (scalarHarmonic3D l m) x =
      (l : ℂ) * ((l : ℂ) + 1) * scalarHarmonic3D l m x := by
  let φ : ℝ → ℝ := fun t ↦ (Real.sqrt t ^ l)⁻¹
  let P : Vec3R → ℂ := fun y ↦
    MvPolynomial.eval (realToComplexVec y) (SphericalHarmonic.solidHarmonicPoly3D l m)
  have hφ_diff : ∀ {y : Vec3R}, y ≠ 0 → DifferentiableAt ℝ φ (normSqR y) := fun {y} hy ↦
    (((Real.contDiffAt_sqrt (normSqR_pos hy).ne' (n := 1)).pow l).inv
      (pow_ne_zero l (euclidNormR_pos hy).ne')).differentiableAt one_ne_zero
  have hY_eq : scalarHarmonic3D l m = fun y ↦ (φ (normSqR y) : ℂ) * P y := by
    ext y; simp [scalarHarmonic3D_def, φ, P, euclidNormR_def]
  have hstep (k : Fin 3) : orbitalAngMomComp k (orbitalAngMomComp k (scalarHarmonic3D l m)) x =
      (φ (normSqR x) : ℂ) * orbitalAngMomComp k (orbitalAngMomComp k P) x := by
    have hev : orbitalAngMomComp k (scalarHarmonic3D l m) =ᶠ[𝓝 x]
        fun y ↦ (φ (normSqR y) : ℂ) * orbitalAngMomComp k P y := by
      filter_upwards [eventually_ne_nhds hx] with y hy
      rw [hY_eq, orbitalAngMomComp_def, orbitalAngMomOp_radial_mul (hφ_diff hy)
        ((contDiff_eval_mvPoly (solidHarmonicPoly3D l m) 1).contDiffAt.differentiableAt
          one_ne_zero), Pi.smul_apply, smul_eq_mul, orbitalAngMomComp_def]
    have hdP : DifferentiableAt ℝ (orbitalAngMomComp k P) x :=
      (contDiffAt_orbitalAngMomComp_local (n := 1)
        (contDiff_eval_mvPoly (solidHarmonicPoly3D l m) 2).contDiffAt k).differentiableAt
          one_ne_zero
    rw [orbitalAngMomComp_congr_nhds_local hev k, orbitalAngMomComp_def,
      orbitalAngMomOp_radial_mul (hφ_diff hx) hdP, Pi.smul_apply, smul_eq_mul,
      orbitalAngMomComp_def]
  rw [orbitalAngMomSq_def]; simp_rw [hstep, ← Finset.mul_sum, ← orbitalAngMomSq_def]
  dsimp only [P]; rw [orbitalAngMomSq_solidHarmonicPoly3D l m hx, congr_fun hY_eq x]; ring

/-- Azimuthal angular momentum eigenvalue equation
$L_z Y_{lm}(\mathbf{x}) = m Y_{lm}(\mathbf{x})$ for $\mathbf{x} \ne 0$. -/
theorem orbitalAngMomZ_scalarHarmonic3D (l : ℕ) (m : ℤ) {x : Vec3R} (hx : x ≠ 0) :
    orbitalAngMomComp 2 (scalarHarmonic3D l m) x = (m : ℂ) * scalarHarmonic3D l m x := by
  set r := euclidNormR x; set u := unitRadialNormal x; have hr : 0 < r := euclidNormR_pos hx
  have hsq : ‖WithLp.toLp 2 u‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]; simpa [Fin.sum_univ_three, normSqR_eq_sum_sq, Real.norm_eq_abs,
      sq_abs] using normSqR_unitRadialNormal hx
  have hu_norm : ‖WithLp.toLp 2 u‖ = 1 := by nlinarith [norm_nonneg (WithLp.toLp 2 u)]
  obtain ⟨θ, hθ, φ, -, hω⟩ := SphericalHarmonic.exists_colatSpherePoint_eq
    ⟨WithLp.toLp 2 u, by simp [hu_norm]⟩
  have hx_eq : sphericalPt r θ φ = x := by
    have hval := congr_arg Subtype.val hω; rw [SphericalHarmonic.coe_colatSpherePoint] at hval
    have hu_eq : colatUnitRadial θ φ = u := by
      ext i; have hi := congr_fun (congr_arg WithLp.ofLp hval) i
      fin_cases i <;> simpa [colatUnitRadial_def] using hi
    rw [sphericalPt_def, hu_eq, euclidNormR_smul_unitRadialNormal]
  rw [← hx_eq]
  have hd := deriv_phi_eq_I_mul_orbitalAngMomZ
    (differentiableAt_scalarHarmonic3D l m (sphericalPt_ne_zero hr θ φ))
  rw [show (fun p ↦ scalarHarmonic3D l m (sphericalPt r θ p)) =
      fun p ↦ SphericalHarmonic.sphericalHarmonic l m p θ by
        ext p; rw [scalarHarmonic3D_sphericalPt l m hr hθ p, scalarSphericalHarmonic_def],
    SphericalHarmonic.deriv_sphericalHarmonic_theta, ← scalarSphericalHarmonic_def,
    ← scalarHarmonic3D_sphericalPt l m hr hθ φ, mul_assoc] at hd
  exact mul_left_cancel₀ Complex.I_ne_zero hd.symm

private lemma exp_I_mul_ofReal (φ : ℝ) :
    Complex.exp (Complex.I * (φ : ℂ)) = (Real.cos φ : ℂ) + Complex.I * (Real.sin φ : ℂ) := by
  rw [mul_comm Complex.I (φ : ℂ), Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]; ring

private lemma angMomPlus_eq_spherical {f : Vec3R → ℂ} {r θ φ : ℝ}
    (hr : 0 < r) (hθ : θ ∈ Set.Ioo 0 π) (hf : DifferentiableAt ℝ f (sphericalPt r θ φ)) :
    angMomPlus f (sphericalPt r θ φ) =
      ((Real.cos φ : ℂ) + Complex.I * (Real.sin φ : ℂ)) *
        (deriv (fun t ↦ f (sphericalPt r t φ)) θ +
          Complex.I * ((Real.cos θ / Real.sin θ : ℝ) : ℂ) *
            deriv (fun p ↦ f (sphericalPt r θ p)) φ) := by
  have hsin : Real.sin θ ≠ 0 := (Real.sin_pos_of_mem_Ioo hθ).ne'
  have hsC : (Real.sin θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin
  have hop := orbitalAngMomOp_eq_angMomSpherical hr.ne' hsin hf
  rw [angMomPlus_def, orbitalAngMomComp_def, orbitalAngMomComp_def, congr_fun hop 0,
    congr_fun hop 1, angMomSpherical_def]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, realToComplexVec_apply, colatUnitPhi_def,
    colatUnitTheta_def, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofReal_neg,
    Complex.ofReal_mul, Complex.ofReal_div]
  field_simp [hsC]; ring_nf; simp only [Complex.I_sq]; ring

private lemma angMomMinus_eq_spherical {f : Vec3R → ℂ} {r θ φ : ℝ}
    (hr : 0 < r) (hθ : θ ∈ Set.Ioo 0 π) (hf : DifferentiableAt ℝ f (sphericalPt r θ φ)) :
    angMomMinus f (sphericalPt r θ φ) =
      ((Real.cos φ : ℂ) - Complex.I * (Real.sin φ : ℂ)) *
        (-deriv (fun t ↦ f (sphericalPt r t φ)) θ +
          Complex.I * ((Real.cos θ / Real.sin θ : ℝ) : ℂ) *
            deriv (fun p ↦ f (sphericalPt r θ p)) φ) := by
  have hsin : Real.sin θ ≠ 0 := (Real.sin_pos_of_mem_Ioo hθ).ne'
  have hsC : (Real.sin θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin
  have hop := orbitalAngMomOp_eq_angMomSpherical hr.ne' hsin hf
  rw [angMomMinus_def, orbitalAngMomComp_def, orbitalAngMomComp_def, congr_fun hop 0,
    congr_fun hop 1, angMomSpherical_def]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, realToComplexVec_apply, colatUnitPhi_def,
    colatUnitTheta_def, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofReal_neg,
    Complex.ofReal_mul, Complex.ofReal_div]
  field_simp [hsC]; ring_nf; simp only [Complex.I_sq]; ring

private lemma scalarHarmonic3D_eq_zero_of_abs_gt {l : ℕ} {m : ℤ} (hm : ¬ |m| ≤ (l : ℤ)) :
    scalarHarmonic3D l m = 0 := by
  ext x; simp [scalarHarmonic3D_def, SphericalHarmonic.solidHarmonicPoly3D_def, hm]

/-- Raising ladder operator action
$L_+ Y_{lm}(\mathbf{r}(r,\theta,\varphi)) = \sqrt{(l-m)(l+m+1)}\, Y_{l,m+1}(\theta,\varphi)$
for $r > 0$ and $\theta \in (0, \pi)$. -/
theorem angMomPlus_scalarHarmonic3D (l : ℕ) (m : ℤ) {r θ : ℝ} (hr : 0 < r)
    (hθ : θ ∈ Set.Ioo 0 π) (φ : ℝ) :
    angMomPlus (scalarHarmonic3D l m) (sphericalPt r θ φ) =
      ((Real.sqrt (((l : ℝ) - (m : ℝ)) * ((l : ℝ) + (m : ℝ) + 1)) : ℝ) : ℂ) *
        scalarSphericalHarmonic l (m + 1) θ φ := by
  by_cases hm : -(l : ℤ) ≤ m
  · rw [angMomPlus_eq_spherical hr hθ
      (differentiableAt_scalarHarmonic3D l m (sphericalPt_ne_zero hr θ φ))]
    have hev_t : (fun t ↦ scalarHarmonic3D l m (sphericalPt r t φ)) =ᶠ[𝓝 θ]
        fun t ↦ SphericalHarmonic.sphericalHarmonic l m φ t := by
      filter_upwards [Ioo_mem_nhds hθ.1 hθ.2] with t ht
      rw [scalarHarmonic3D_sphericalPt l m hr (Set.Ioo_subset_Icc_self ht) φ,
        scalarSphericalHarmonic_def]
    have hexp : ((Real.cos φ : ℂ) + Complex.I * (Real.sin φ : ℂ)) *
        Complex.exp (-Complex.I * (φ : ℂ)) = 1 := by
      rw [← exp_I_mul_ofReal, ← Complex.exp_add,
        show Complex.I * (φ : ℂ) + -Complex.I * (φ : ℂ) = 0 by ring, Complex.exp_zero]
    rw [hev_t.deriv_eq, SphericalHarmonic.deriv_sphericalHarmonic_phi hm φ hθ,
      show (fun p ↦ scalarHarmonic3D l m (sphericalPt r θ p)) =
        fun p ↦ SphericalHarmonic.sphericalHarmonic l m p θ by
        ext p; rw [scalarHarmonic3D_sphericalPt l m hr (Set.Ioo_subset_Icc_self hθ) p,
          scalarSphericalHarmonic_def],
      SphericalHarmonic.deriv_sphericalHarmonic_theta, scalarSphericalHarmonic_def]
    linear_combination
      ((Real.cos φ : ℂ) + Complex.I * (Real.sin φ : ℂ)) * (m : ℂ) *
        ((Real.cos θ / Real.sin θ : ℝ) : ℂ) * sphericalHarmonic l m φ θ * Complex.I_sq +
      ((Real.sqrt (((l : ℝ) - (m : ℝ)) * ((l : ℝ) + (m : ℝ) + 1)) : ℝ) : ℂ) *
        sphericalHarmonic l (m + 1) φ θ * hexp
  · rw [scalarHarmonic3D_eq_zero_of_abs_gt (by rw [abs_le]; omega : ¬ |m| ≤ (l : ℤ)),
      show angMomPlus 0 (sphericalPt r θ φ) = 0 by
        simp [angMomPlus_def, orbitalAngMomComp_zero, orbitalAngMomComp_one]]
    by_cases hm1 : m = -(l : ℤ) - 1
    · subst hm1; rw [show ((l : ℝ) + (((-(l : ℤ) - 1 : ℤ) : ℝ)) + 1) = 0 by push_cast; ring,
        mul_zero, Real.sqrt_zero, Complex.ofReal_zero, zero_mul]
    · rw [scalarSphericalHarmonic_def,
        SphericalHarmonic.sphericalHarmonic_eq_zero_of_lt (by omega : m + 1 < -(l : ℤ)), mul_zero]

private lemma deriv_sphericalHarmonic_phi_down {l : ℕ} {m : ℤ} (hm : m ≤ (l : ℤ)) (φ : ℝ)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 π) :
    deriv (fun t ↦ SphericalHarmonic.sphericalHarmonic l m φ t) θ =
      -(m : ℂ) * ((Real.cos θ / Real.sin θ : ℝ) : ℂ) *
        SphericalHarmonic.sphericalHarmonic l m φ θ -
      ((Real.sqrt (((l : ℝ) + (m : ℝ)) * ((l : ℝ) - (m : ℝ) + 1)) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (φ : ℂ)) * SphericalHarmonic.sphericalHarmonic l (m - 1) φ θ := by
  have hsym (t : ℝ) : SphericalHarmonic.sphericalHarmonic l m φ t =
      (-1 : ℂ) ^ m * star (SphericalHarmonic.sphericalHarmonic l (-m) φ t) := by
    rw [SphericalHarmonic.star_sphericalHarmonic_neg, ← mul_assoc, ← zpow_add₀ (by norm_num),
      show m + m = 2 * m by ring, zpow_mul]; norm_num
  have hd := SphericalHarmonic.hasDerivAt_sphericalHarmonic_phi (n := l) (m := -m) (by omega) φ hθ
  have hmul := (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt θ hd).const_mul
    ((-1 : ℂ) ^ m)
  change HasDerivAt (fun t ↦ (-1 : ℂ) ^ m * star (sphericalHarmonic l (-m) φ t))
    ((-1 : ℂ) ^ m * star _) θ at hmul
  rw [show (fun t ↦ (-1 : ℂ) ^ m * star (sphericalHarmonic l (-m) φ t)) =
    fun t ↦ sphericalHarmonic l m φ t by ext t; exact (hsym t).symm] at hmul
  have hexp_star : star (Complex.exp (-Complex.I * (φ : ℂ))) =
      Complex.exp (Complex.I * (φ : ℂ)) := by
    rw [Complex.star_def, ← Complex.exp_conj]; congr 1; simp [Complex.conj_ofReal]
  have hsr (a : ℝ) : star (a : ℂ) = (a : ℂ) := Complex.conj_ofReal a
  have hsign : (-1 : ℂ) ^ m * (-1 : ℂ) ^ (m - 1) = -1 := by
    rw [← zpow_add₀ (by norm_num), show m + (m - 1) = 2 * m - 1 by ring, zpow_sub₀ (by norm_num),
      zpow_mul]; norm_num
  rw [hmul.deriv, show -m + 1 = -(m - 1) by omega, star_add, star_mul', star_mul', star_mul',
    star_mul', hexp_star, SphericalHarmonic.star_sphericalHarmonic_neg l (m - 1) φ θ, hsr, hsr]
  simp only [Int.cast_neg, star_neg, star_intCast, sub_neg_eq_add,
    show ((l : ℝ) + -(m : ℝ) + 1) = ((l : ℝ) - (m : ℝ) + 1) by ring]
  linear_combination
    (m : ℂ) * ((Real.cos θ / Real.sin θ : ℝ) : ℂ) * hsym θ +
    ((Real.sqrt (((l : ℝ) + (m : ℝ)) * ((l : ℝ) - (m : ℝ) + 1)) : ℝ) : ℂ) *
      Complex.exp (Complex.I * (φ : ℂ)) * sphericalHarmonic l (m - 1) φ θ * hsign

/-- Lowering ladder operator action
$L_- Y_{lm}(\mathbf{r}(r,\theta,\varphi)) = \sqrt{(l+m)(l-m+1)}\, Y_{l,m-1}(\theta,\varphi)$
for $r > 0$ and $\theta \in (0, \pi)$. -/
theorem angMomMinus_scalarHarmonic3D (l : ℕ) (m : ℤ) {r θ : ℝ} (hr : 0 < r)
    (hθ : θ ∈ Set.Ioo 0 π) (φ : ℝ) :
    angMomMinus (scalarHarmonic3D l m) (sphericalPt r θ φ) =
      ((Real.sqrt (((l : ℝ) + (m : ℝ)) * ((l : ℝ) - (m : ℝ) + 1)) : ℝ) : ℂ) *
        scalarSphericalHarmonic l (m - 1) θ φ := by
  by_cases hm : m ≤ (l : ℤ)
  · rw [angMomMinus_eq_spherical hr hθ
      (differentiableAt_scalarHarmonic3D l m (sphericalPt_ne_zero hr θ φ))]
    have hev_t : (fun t ↦ scalarHarmonic3D l m (sphericalPt r t φ)) =ᶠ[𝓝 θ]
        fun t ↦ SphericalHarmonic.sphericalHarmonic l m φ t := by
      filter_upwards [Ioo_mem_nhds hθ.1 hθ.2] with t ht
      rw [scalarHarmonic3D_sphericalPt l m hr (Set.Ioo_subset_Icc_self ht) φ,
        scalarSphericalHarmonic_def]
    have hexp : ((Real.cos φ : ℂ) - Complex.I * (Real.sin φ : ℂ)) *
        Complex.exp (Complex.I * (φ : ℂ)) = 1 := by
      have hc := exp_I_mul_ofReal (-φ)
      rw [Complex.ofReal_neg, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg] at hc
      rw [show (Real.cos φ : ℂ) - Complex.I * (Real.sin φ : ℂ) =
          Complex.exp (Complex.I * -(φ : ℂ)) by rw [hc]; ring,
        ← Complex.exp_add, show Complex.I * -(φ : ℂ) + Complex.I * (φ : ℂ) = 0 by ring,
        Complex.exp_zero]
    rw [hev_t.deriv_eq, deriv_sphericalHarmonic_phi_down hm φ hθ,
      show (fun p ↦ scalarHarmonic3D l m (sphericalPt r θ p)) =
        fun p ↦ SphericalHarmonic.sphericalHarmonic l m p θ by
        ext p; rw [scalarHarmonic3D_sphericalPt l m hr (Set.Ioo_subset_Icc_self hθ) p,
          scalarSphericalHarmonic_def],
      SphericalHarmonic.deriv_sphericalHarmonic_theta, scalarSphericalHarmonic_def]
    linear_combination
      ((Real.cos φ : ℂ) - Complex.I * (Real.sin φ : ℂ)) * (m : ℂ) *
        ((Real.cos θ / Real.sin θ : ℝ) : ℂ) * sphericalHarmonic l m φ θ * Complex.I_sq +
      ((Real.sqrt (((l : ℝ) + (m : ℝ)) * ((l : ℝ) - (m : ℝ) + 1)) : ℝ) : ℂ) *
        sphericalHarmonic l (m - 1) φ θ * hexp
  · rw [scalarHarmonic3D_eq_zero_of_abs_gt (by rw [abs_le]; omega : ¬ |m| ≤ (l : ℤ)),
      show angMomMinus 0 (sphericalPt r θ φ) = 0 by
        simp [angMomMinus_def, orbitalAngMomComp_zero, orbitalAngMomComp_one]]
    by_cases hm1 : m = (l : ℤ) + 1
    · subst hm1; rw [show ((l : ℝ) - (((l : ℤ) + 1 : ℤ) : ℝ) + 1) = 0 by push_cast; ring,
        mul_zero, Real.sqrt_zero, Complex.ofReal_zero, zero_mul]
    · rw [scalarSphericalHarmonic_def,
        SphericalHarmonic.sphericalHarmonic_eq_zero_of_gt (by omega : (l : ℤ) < m - 1), mul_zero]

/-- Discrepancy witness showing that the naive operator $L_x + L_y$ (omitting $\mathrm{i}$ before
$L_y$) fails to satisfy the raising relation $(L_x + L_y) Y_{10} = \sqrt{2}\, Y_{11}$ at
$(r, \theta, \varphi) = (1, \pi/2, 0)$. -/
theorem naiveAngMomPlus_scalarHarmonic3D_one_zero_ne :
    let x := sphericalPt 1 (π / 2) 0
    orbitalAngMomComp 0 (scalarHarmonic3D 1 0) x +
        orbitalAngMomComp 1 (scalarHarmonic3D 1 0) x ≠
      ((Real.sqrt 2 : ℝ) : ℂ) * scalarSphericalHarmonic 1 1 (π / 2) 0 := by
  intro x
  have hθ : π / 2 ∈ Set.Ioo (0 : ℝ) π := ⟨by positivity, by linarith [Real.pi_pos]⟩
  have hplus := angMomPlus_scalarHarmonic3D 1 0 zero_lt_one hθ 0
  have hminus := angMomMinus_scalarHarmonic3D 1 0 zero_lt_one hθ 0
  rw [show (((1 : ℕ) : ℝ) - ((0 : ℤ) : ℝ)) * (((1 : ℕ) : ℝ) + ((0 : ℤ) : ℝ) + 1) = 2 by norm_num,
    show ((0 : ℤ) + 1) = 1 by omega] at hplus
  rw [show (((1 : ℕ) : ℝ) + ((0 : ℤ) : ℝ)) * (((1 : ℕ) : ℝ) - ((0 : ℤ) : ℝ) + 1) = 2 by norm_num,
    show ((0 : ℤ) - 1) = -1 by omega] at hminus
  have hsym : scalarSphericalHarmonic 1 (-1) (π / 2) 0 =
      -scalarSphericalHarmonic 1 1 (π / 2) 0 := by
    rw [scalarSphericalHarmonic_def, scalarSphericalHarmonic_def,
      SphericalHarmonic.sphericalHarmonic_def, SphericalHarmonic.sphericalHarmonic_def]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one,
      Real.assocLegendre_one_one_cos_pi_div_two, Real.assocLegendre_one_neg_one_cos_pi_div_two]
    have h := SphericalHarmonic.normFactor_neg_mul_factorial_ratio (n := 1) (k := 1) le_rfl
    norm_num [Nat.factorial] at h
    rw [show SphericalHarmonic.normFactor 1 (-1) = 2 * SphericalHarmonic.normFactor 1 1 by linarith]
    push_cast; ring
  rw [hsym] at hminus
  have hL0 : orbitalAngMomComp 0 (scalarHarmonic3D 1 0) x = 0 := by
    rw [angMomPlus_def] at hplus; rw [angMomMinus_def] at hminus
    exact (mul_eq_zero.mp (by linear_combination hplus + hminus :
      (2 : ℂ) * orbitalAngMomComp 0 (scalarHarmonic3D 1 0) x = 0)).resolve_left (by norm_num)
  have hL1 : orbitalAngMomComp 1 (scalarHarmonic3D 1 0) x =
      -Complex.I * (((Real.sqrt 2 : ℝ) : ℂ) * scalarSphericalHarmonic 1 1 (π / 2) 0) := by
    rw [angMomPlus_def, hL0, zero_add] at hplus
    linear_combination -Complex.I * hplus +
      orbitalAngMomComp 1 (scalarHarmonic3D 1 0) x * Complex.I_sq
  have hY11_ne : scalarSphericalHarmonic 1 1 (π / 2) 0 ≠ 0 := by
    rw [scalarSphericalHarmonic_def, SphericalHarmonic.sphericalHarmonic_def,
      Real.assocLegendre_one_one_cos_pi_div_two]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, mul_neg, ne_eq,
      Complex.ofReal_eq_zero, neg_eq_zero]
    exact (SphericalHarmonic.normFactor_pos (n := 1) (m := 1) (by norm_num)).ne'
  rw [hL0, hL1, zero_add]; intro heq
  have hmul : (1 + Complex.I) * (((Real.sqrt 2 : ℝ) : ℂ) *
      scalarSphericalHarmonic 1 1 (π / 2) 0) = 0 := by linear_combination -heq
  have h1I : (1 : ℂ) + Complex.I ≠ 0 := fun h0 ↦ by
    have := congr_arg Complex.im h0; norm_num at this
  have hsq2 : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
  exact hY11_ne ((mul_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left h1I)).resolve_left hsq2)

end EigenvaluesAndLadders

/-! ### Section 3: Scalar Spherical Harmonic Orthonormality -/

section ScalarOrthonormality

/-- Orthonormality of scalar spherical harmonics $Y_{lm}(\theta, \varphi)$ over
$[0, \pi] \times [0, 2\pi]$ with surface weight $\sin\theta$ for $|m| \le l$ and $|m'| \le l'$. -/
theorem orthog_scalarSphericalHarmonic {l l' : ℕ} {m m' : ℤ}
    (hm : |m| ≤ (l : ℤ)) (hm' : |m'| ≤ (l' : ℤ)) :
    ∫ θ in (0 : ℝ)..π,
        (∫ φ in (0 : ℝ)..(2 * π),
          star (scalarSphericalHarmonic l' m' θ φ) * scalarSphericalHarmonic l m θ φ) *
        (Real.sin θ : ℂ) =
      if (l', m') = (l, m) then 1 else 0 := by
  have h := SphericalHarmonic.sphericalInner_sphericalHarmonic hm hm'
  rw [SphericalHarmonic.sphericalInner_def] at h
  simp_rw [scalarSphericalHarmonic_def, mul_comm (star _) _]
  rw [h]; simp only [eq_comm]

end ScalarOrthonormality

/-! ### Section 4: Vector Spherical Harmonics and Their Properties -/

section VectorHarmonics

/-- Vector spherical harmonic
$\mathbf{X}_{lm}(\theta, \varphi) = \frac{1}{\sqrt{l(l+1)}} \mathbf{L}_{\mathrm{sph}}
Y_{lm}(\theta, \varphi)$. -/
noncomputable def vecSphericalHarmonic (l : ℕ) (m : ℤ) (θ φ : ℝ) : Vec3C :=
  ((Real.sqrt ((l : ℝ) * ((l : ℝ) + 1)) : ℝ) : ℂ)⁻¹ •
    angMomSpherical (scalarSphericalHarmonic l m) θ φ

/-- Unfolding equation for `vecSphericalHarmonic`. -/
theorem vecSphericalHarmonic_def (l : ℕ) (m : ℤ) (θ φ : ℝ) :
    vecSphericalHarmonic l m θ φ = ((Real.sqrt ((l : ℝ) * ((l : ℝ) + 1)) : ℝ) : ℂ)⁻¹ •
      angMomSpherical (scalarSphericalHarmonic l m) θ φ := by rfl

/-- Three-dimensional homogeneous degree-zero extension
$\frac{1}{\sqrt{l(l+1)}} \mathbf{L} Y_{lm}(\mathbf{x})$ of $\mathbf{X}_{lm}$. -/
noncomputable def vecHarmonic3D (l : ℕ) (m : ℤ) (x : Vec3R) : Vec3C :=
  ((Real.sqrt ((l : ℝ) * ((l : ℝ) + 1)) : ℝ) : ℂ)⁻¹ • orbitalAngMomOp (scalarHarmonic3D l m) x

/-- Unfolding equation for `vecHarmonic3D`. -/
theorem vecHarmonic3D_def (l : ℕ) (m : ℤ) (x : Vec3R) :
    vecHarmonic3D l m x = ((Real.sqrt ((l : ℝ) * ((l : ℝ) + 1)) : ℝ) : ℂ)⁻¹ •
      orbitalAngMomOp (scalarHarmonic3D l m) x := by rfl

/-- Evaluation of `vecHarmonic3D` in spherical coordinates $(r, \theta, \varphi)$ for $r > 0$
and $\theta \in (0, \pi)$ recovers $\mathbf{X}_{lm}(\theta, \varphi)$. -/
theorem vecHarmonic3D_sphericalPt (l : ℕ) (m : ℤ) {r θ : ℝ} (hr : 0 < r)
    (hθ : θ ∈ Set.Ioo 0 π) (φ : ℝ) :
    vecHarmonic3D l m (sphericalPt r θ φ) = vecSphericalHarmonic l m θ φ := by
  rw [vecHarmonic3D_def, vecSphericalHarmonic_def, orbitalAngMomOp_eq_angMomSpherical hr.ne'
    (Real.sin_pos_of_mem_Ioo hθ).ne'
    (differentiableAt_scalarHarmonic3D l m (sphericalPt_ne_zero hr θ φ))]
  congr 1; rw [angMomSpherical_def, angMomSpherical_def]
  have hev_t : (fun t ↦ scalarHarmonic3D l m (sphericalPt r t φ)) =ᶠ[𝓝 θ]
      fun t ↦ scalarSphericalHarmonic l m t φ := by
    filter_upwards [Ioo_mem_nhds hθ.1 hθ.2] with t ht
      using scalarHarmonic3D_sphericalPt l m hr (Set.Ioo_subset_Icc_self ht) φ
  rw [hev_t.deriv_eq, show (fun p ↦ scalarHarmonic3D l m (sphericalPt r θ p)) =
    fun p ↦ scalarSphericalHarmonic l m θ p by
    ext p; exact scalarHarmonic3D_sphericalPt l m hr (Set.Ioo_subset_Icc_self hθ) p]

/-- Smoothness of `vecHarmonic3D` away from the origin. -/
theorem contDiffAt_vecHarmonic3D (l : ℕ) (m : ℤ) {x : Vec3R} (hx : x ≠ 0) (n : WithTop ℕ∞) :
    ContDiffAt ℝ n (vecHarmonic3D l m) x := by
  rw [contDiffAt_pi]; intro k
  rw [show (fun y ↦ vecHarmonic3D l m y k) = fun y ↦
      ((Real.sqrt ((l : ℝ) * ((l : ℝ) + 1)) : ℝ) : ℂ)⁻¹ *
        orbitalAngMomComp k (scalarHarmonic3D l m) y by
    ext y; simp [vecHarmonic3D_def, orbitalAngMomComp_def]]
  exact contDiffAt_const.mul
    (contDiffAt_orbitalAngMomComp_local (contDiffAt_scalarHarmonic3D l m hx (n + 1)) k)

/-- Differentiability of `vecHarmonic3D` away from the origin. -/
theorem differentiableAt_vecHarmonic3D (l : ℕ) (m : ℤ) {x : Vec3R} (hx : x ≠ 0) :
    DifferentiableAt ℝ (vecHarmonic3D l m) x :=
  (contDiffAt_vecHarmonic3D l m hx 1).differentiableAt one_ne_zero

/-- Radial orthogonality $\mathbf{e}_r(\theta, \varphi) \cdot \mathbf{X}_{lm}(\theta, \varphi) =
0$. -/
theorem colatUnitRadial_dot_vecSphericalHarmonic (l : ℕ) (m : ℤ) (θ φ : ℝ) :
    realToComplexVec (colatUnitRadial θ φ) ⬝ᵥ vecSphericalHarmonic l m θ φ = 0 := by
  rw [vecSphericalHarmonic_def, angMomSpherical_def, dotProduct_smul, dotProduct_add,
    dotProduct_smul, dotProduct_smul, realToComplexVec_dotProduct, realToComplexVec_dotProduct,
    colatUnitRadial_dot_colatUnitPhi, colatUnitRadial_dot_colatUnitTheta]; simp

/-- Commuted radial orthogonality
$\mathbf{X}_{lm}(\theta, \varphi) \cdot \mathbf{e}_r(\theta, \varphi) = 0$. -/
theorem vecSphericalHarmonic_dot_colatUnitRadial (l : ℕ) (m : ℤ) (θ φ : ℝ) :
    vecSphericalHarmonic l m θ φ ⬝ᵥ realToComplexVec (colatUnitRadial θ φ) = 0 := by
  rw [dotProduct_comm, colatUnitRadial_dot_vecSphericalHarmonic]

/-- Hermitian radial orthogonality
$\langle \mathbf{e}_r(\theta, \varphi), \mathbf{X}_{lm}(\theta, \varphi) \rangle = 0$. -/
theorem hermitianDot_colatUnitRadial_vecSphericalHarmonic (l : ℕ) (m : ℤ) (θ φ : ℝ) :
    hermitianDot (realToComplexVec (colatUnitRadial θ φ)) (vecSphericalHarmonic l m θ φ) = 0 := by
  rw [show hermitianDot (realToComplexVec (colatUnitRadial θ φ)) (vecSphericalHarmonic l m θ φ) =
      realToComplexVec (colatUnitRadial θ φ) ⬝ᵥ vecSphericalHarmonic l m θ φ by
    simp [hermitianDot_def, dotProduct, Fin.sum_univ_three],
    colatUnitRadial_dot_vecSphericalHarmonic]

private lemma orbitalAngMomComp_const_mul (c : ℂ) {g : Vec3R → ℂ} {x : Vec3R}
    (hg : DifferentiableAt ℝ g x) (k : Fin 3) :
    orbitalAngMomComp k (fun y ↦ c * g y) x = c * orbitalAngMomComp k g x := by
  have hs (i : Fin 3) : partialDerivC i (fun y ↦ c * g y) x = c * partialDerivC i g x := by
    simpa [smul_eq_mul] using partialDerivC_smul_complex c hg i
  fin_cases k <;> dsimp <;>
    simp [orbitalAngMomComp_zero, orbitalAngMomComp_one, orbitalAngMomComp_two, hs] <;> ring

/-- Componentwise squared orbital angular momentum eigenvalue equation
$\mathbf{L}^2 (\mathbf{X}_{lm})_k(\mathbf{x}) = l(l+1) (\mathbf{X}_{lm})_k(\mathbf{x})$ for
$\mathbf{x} \ne 0$. -/
theorem orbitalAngMomSq_vecHarmonic3D (l : ℕ) (m : ℤ) {x : Vec3R} (hx : x ≠ 0) (k : Fin 3) :
    orbitalAngMomSq (fun y ↦ vecHarmonic3D l m y k) x =
      (l : ℂ) * ((l : ℂ) + 1) * vecHarmonic3D l m x k := by
  set c : ℂ := ((Real.sqrt ((l : ℝ) * ((l : ℝ) + 1)) : ℝ) : ℂ)⁻¹
  let g : Vec3R → ℂ := orbitalAngMomComp k (scalarHarmonic3D l m)
  have hg_smooth (n : WithTop ℕ∞) : ContDiffAt ℝ n g x :=
    contDiffAt_orbitalAngMomComp_local (contDiffAt_scalarHarmonic3D l m hx (n + 1)) k
  have hstep (j : Fin 3) : orbitalAngMomComp j (orbitalAngMomComp j (fun y ↦ c * g y)) x =
      c * orbitalAngMomComp j (orbitalAngMomComp j g) x := by
    have hev : orbitalAngMomComp j (fun y ↦ c * g y) =ᶠ[𝓝 x]
        fun y ↦ c * orbitalAngMomComp j g y := by
      filter_upwards [(hg_smooth 1).eventually (by simp)] with y hy
        using orbitalAngMomComp_const_mul c (hy.differentiableAt one_ne_zero) j
    have hdj := (contDiffAt_orbitalAngMomComp_local (n := 1) (hg_smooth 2) j).differentiableAt
      one_ne_zero
    rw [orbitalAngMomComp_congr_nhds_local hev j, orbitalAngMomComp_const_mul c hdj j]
  have hev_sq : orbitalAngMomSq (scalarHarmonic3D l m) =ᶠ[𝓝 x]
      fun y ↦ ((l : ℂ) * ((l : ℂ) + 1)) * scalarHarmonic3D l m y := by
    filter_upwards [eventually_ne_nhds hx] with y hy
      using by simpa [mul_assoc] using orbitalAngMomSq_scalarHarmonic3D l m hy
  rw [show (fun y ↦ vecHarmonic3D l m y k) = fun y ↦ c * g y by
      ext y; simp [vecHarmonic3D_def, g, c, orbitalAngMomComp_def], orbitalAngMomSq_def]
  simp_rw [hstep, ← Finset.mul_sum, ← orbitalAngMomSq_def]
  rw [orbitalAngMomSq_comp_comm (contDiffAt_scalarHarmonic3D l m hx 3) k,
    orbitalAngMomComp_congr_nhds_local hev_sq k,
    orbitalAngMomComp_const_mul _ (differentiableAt_scalarHarmonic3D l m hx) k]
  simp only [vecHarmonic3D_def, Pi.smul_apply, smul_eq_mul, ← orbitalAngMomComp_def, c]; ring

private noncomputable def polarAmp (l : ℕ) (m : ℤ) (θ : ℝ) : ℝ :=
  SphericalHarmonic.normFactor l m * Real.assocLegendre l m (Real.cos θ)

private lemma deriv_theta_scalarSphericalHarmonic (l : ℕ) (m : ℤ) (θ φ : ℝ) :
    deriv (fun t ↦ scalarSphericalHarmonic l m t φ) θ =
      ((deriv (polarAmp l m) θ : ℝ) : ℂ) * Complex.exp (Complex.I * (m : ℂ) * (φ : ℂ)) := by
  have hd_real (g : ℝ → ℝ) : deriv (fun t : ℝ ↦ (g t : ℂ)) θ = ((deriv g θ : ℝ) : ℂ) := by
    rw [← fderiv_apply_one_eq_deriv, TauCeti.fderiv_ofReal_comp_apply, fderiv_apply_one_eq_deriv]
  rw [show (fun t ↦ scalarSphericalHarmonic l m t φ) =
      Complex.exp (Complex.I * (m : ℂ) * (φ : ℂ)) • fun t : ℝ ↦ (polarAmp l m t : ℂ) by
    ext t; simp [scalarSphericalHarmonic_def, SphericalHarmonic.sphericalHarmonic_def, polarAmp,
      mul_comm], deriv_const_smul_field, hd_real, smul_eq_mul, mul_comm]

private lemma deriv_phi_scalarSphericalHarmonic (l : ℕ) (m : ℤ) (θ φ : ℝ) :
    deriv (fun p ↦ scalarSphericalHarmonic l m θ p) φ =
      Complex.I * (m : ℂ) * (polarAmp l m θ : ℂ) *
        Complex.exp (Complex.I * (m : ℂ) * (φ : ℂ)) := by
  rw [show (fun p ↦ scalarSphericalHarmonic l m θ p) =
      fun p ↦ SphericalHarmonic.sphericalHarmonic l m p θ by
    ext p; exact scalarSphericalHarmonic_def l m θ p,
    SphericalHarmonic.deriv_sphericalHarmonic_theta, SphericalHarmonic.sphericalHarmonic_def]
  simp only [polarAmp]; ring

private lemma hermitianDot_vecSphericalHarmonic_eq (l l' : ℕ) (m m' : ℤ) (θ φ : ℝ) :
    hermitianDot (vecSphericalHarmonic l' m' θ φ) (vecSphericalHarmonic l m θ φ) =
      ((((Real.sqrt ((l' : ℝ) * ((l' : ℝ) + 1)))⁻¹ * (Real.sqrt ((l : ℝ) * ((l : ℝ) + 1)))⁻¹ *
          (deriv (polarAmp l' m') θ * deriv (polarAmp l m) θ +
            (Real.sin θ ^ 2)⁻¹ * (m' : ℝ) * (m : ℝ) * polarAmp l' m' θ * polarAmp l m θ) : ℝ) :
        ℂ)) * (star (Complex.exp (Complex.I * (m' : ℂ) * (φ : ℂ))) *
          Complex.exp (Complex.I * (m : ℂ) * (φ : ℂ))) := by
  have hreal (u v : Vec3R) : hermitianDot (realToComplexVec u) (realToComplexVec v) =
      ((u ⬝ᵥ v : ℝ) : ℂ) := by simp [hermitianDot_def, dotProduct, Fin.sum_univ_three]
  have hsr (a : ℝ) : star (a : ℂ) = (a : ℂ) := Complex.conj_ofReal a
  have hsI : star (Complex.I : ℂ) = -Complex.I := by rw [Complex.star_def, Complex.conj_I]
  rw [vecSphericalHarmonic_def, vecSphericalHarmonic_def, hermitianDot_smul_left,
    hermitianDot_smul_right, angMomSpherical_def, angMomSpherical_def,
    hermitianDot_add_left, hermitianDot_add_right, hermitianDot_add_right,
    hermitianDot_smul_left, hermitianDot_smul_right, hermitianDot_smul_left,
    hermitianDot_smul_right, hermitianDot_smul_left, hermitianDot_smul_right,
    hermitianDot_smul_left, hermitianDot_smul_right, hreal, hreal, hreal, hreal,
    colatUnitPhi_dot_self, colatUnitTheta_dot_self, colatUnitPhi_dot_colatUnitTheta,
    colatUnitTheta_dot_colatUnitPhi, deriv_theta_scalarSphericalHarmonic,
    deriv_theta_scalarSphericalHarmonic, deriv_phi_scalarSphericalHarmonic,
    deriv_phi_scalarSphericalHarmonic]
  simp only [Complex.ofReal_one, Complex.ofReal_zero, mul_one, mul_zero, add_zero, zero_add,
    star_mul', star_neg, star_inv₀, star_intCast, hsI, hsr, Complex.ofReal_mul, Complex.ofReal_add,
    Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_intCast]
  have hI4 : (Complex.I : ℂ) ^ 4 = 1 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Complex.I_sq]; norm_num
  ring_nf; simp only [hI4, Complex.I_sq]; ring

private lemma integral_star_exp_mul_exp_two_pi (m' m : ℤ) :
    ∫ φ in (0 : ℝ)..(2 * π),
        star (Complex.exp (Complex.I * (m' : ℂ) * (φ : ℂ))) *
          Complex.exp (Complex.I * (m : ℂ) * (φ : ℂ)) =
      if m' = m then (2 * π : ℂ) else 0 := by
  rw [show (fun φ : ℝ ↦ star (Complex.exp (Complex.I * (m' : ℂ) * (φ : ℂ))) *
        Complex.exp (Complex.I * (m : ℂ) * (φ : ℂ))) =
      fun φ : ℝ ↦ Complex.exp (Complex.I * ((m - m' : ℤ) : ℂ) * (φ : ℂ)) by
    ext φ; rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]; congr 1
    simp only [map_mul, Complex.conj_I, map_intCast, Complex.conj_ofReal, Int.cast_sub]; ring]
  by_cases hm : m' = m
  · subst hm; simp
  · simp only [hm, ↓reduceIte]
    have hc : Complex.I * ((m - m' : ℤ) : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm hm)))
    have hd (φ : ℝ) : HasDerivAt (fun t : ℝ ↦ (Complex.I * ((m - m' : ℤ) : ℂ))⁻¹ *
        Complex.exp (Complex.I * ((m - m' : ℤ) : ℂ) * (t : ℂ)))
        (Complex.exp (Complex.I * ((m - m' : ℤ) : ℂ) * (φ : ℂ))) φ := by
      refine (((Complex.ofRealCLM.hasDerivAt (x := φ)).const_mul
        (Complex.I * ((m - m' : ℤ) : ℂ))).cexp.const_mul _).congr_deriv ?_
      simp only [Complex.ofRealCLM_apply, Complex.ofReal_one]; field_simp [hc]
    have hcont : Continuous (fun φ : ℝ ↦ Complex.exp (Complex.I * ((m - m' : ℤ) : ℂ) * (φ : ℂ))) :=
      Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun φ _ ↦ hd φ)
      (hcont.intervalIntegrable _ _),
      show Complex.I * ((m - m' : ℤ) : ℂ) * ((2 * π : ℝ) : ℂ) =
        ((m - m' : ℤ) : ℂ) * (2 * (π : ℂ) * Complex.I) by push_cast; ring,
      Complex.exp_int_mul_two_pi_mul_I (m - m')]; simp

private lemma intervalIntegral_congr_Ioo {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f₁ f₂ : ℝ → E} (h : ∀ θ ∈ Set.Ioo (0 : ℝ) π, f₁ θ = f₂ θ) :
    ∫ θ in (0 : ℝ)..π, f₁ θ = ∫ θ in (0 : ℝ)..π, f₂ θ := by
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton π)] with θ hθπ hθ
  rw [Set.uIoc_of_le Real.pi_pos.le] at hθ
  exact h θ ⟨hθ.1, lt_of_le_of_ne hθ.2 hθπ⟩

private noncomputable def legSinMode (n k : ℕ) (θ : ℝ) : ℝ :=
  Real.sin θ ^ k * ((Polynomial.derivative^[k]) (Polynomial.legendre n)).eval (Real.cos θ)

private noncomputable def legSinDeriv (n k : ℕ) (θ : ℝ) : ℝ :=
  match k with
  | 0 => -Real.sin θ * (Polynomial.derivative (Polynomial.legendre n)).eval (Real.cos θ)
  | r + 1 =>
    ((r + 1 : ℕ) : ℝ) * Real.sin θ ^ r * Real.cos θ *
        ((Polynomial.derivative^[r + 1]) (Polynomial.legendre n)).eval (Real.cos θ) -
      Real.sin θ ^ (r + 2) *
        ((Polynomial.derivative^[r + 2]) (Polynomial.legendre n)).eval (Real.cos θ)

private noncomputable def legAzimTerm (l' l k : ℕ) (θ : ℝ) : ℝ :=
  match k with
  | 0 => 0
  | r + 1 => ((r + 1 : ℕ) : ℝ) ^ 2 *
      (Real.sin θ ^ r * ((Polynomial.derivative^[r + 1]) (Polynomial.legendre l')).eval
        (Real.cos θ)) *
      (Real.sin θ ^ r * ((Polynomial.derivative^[r + 1]) (Polynomial.legendre l)).eval
        (Real.cos θ))

private lemma hasDerivAt_poly_eval_cos (p : Polynomial ℝ) (θ : ℝ) :
    HasDerivAt (fun t ↦ p.eval (Real.cos t))
      (-Real.sin θ * (Polynomial.derivative p).eval (Real.cos θ)) θ :=
  ((p.hasDerivAt (Real.cos θ)).comp θ (Real.hasDerivAt_cos θ)).congr_deriv (by ring)

private lemma hasDerivAt_legSinMode (n k : ℕ) (θ : ℝ) :
    HasDerivAt (legSinMode n k) (legSinDeriv n k θ) θ := by
  cases k with
  | zero =>
    change HasDerivAt (fun t ↦ Real.sin t ^ 0 *
      ((Polynomial.derivative^[0]) (Polynomial.legendre n)).eval (Real.cos t)) _ θ
    simpa only [pow_zero, one_mul, Function.iterate_zero, id_eq, legSinDeriv] using
      hasDerivAt_poly_eval_cos (Polynomial.legendre n) θ
  | succ r =>
    let Q := (Polynomial.derivative^[r + 1]) (Polynomial.legendre n)
    have hs : HasDerivAt (fun t ↦ Real.sin t ^ (r + 1))
        (((r + 1 : ℕ) : ℝ) * Real.sin θ ^ r * Real.cos θ) θ := by
      simpa [Nat.add_sub_cancel] using (Real.hasDerivAt_sin θ).fun_pow (r + 1)
    have hQ : HasDerivAt (fun t ↦ Q.eval (Real.cos t)) (-Real.sin θ *
        ((Polynomial.derivative^[r + 2]) (Polynomial.legendre n)).eval (Real.cos θ)) θ := by
      simpa [Q, ← Function.iterate_succ_apply' Polynomial.derivative] using
        hasDerivAt_poly_eval_cos Q θ
    exact (hs.fun_mul hQ).congr_deriv (by simp only [legSinDeriv, Q]; ring)

private lemma hasDerivAt_sin_mul_legSinDeriv (n k : ℕ) (θ : ℝ) :
    HasDerivAt (fun t ↦ Real.sin t * legSinDeriv n k t)
      ((match k with
        | 0 => 0
        | r + 1 => ((r + 1 : ℕ) : ℝ) ^ 2 * Real.sin θ ^ r *
            ((Polynomial.derivative^[r + 1]) (Polynomial.legendre n)).eval (Real.cos θ)) -
        (n : ℝ) * ((n : ℝ) + 1) * legSinMode n k θ * Real.sin θ) θ := by
  have htrig : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  cases k with
  | zero =>
    rw [show (fun t ↦ Real.sin t * legSinDeriv n 0 t) =
      fun t ↦ -Real.sin t ^ 2 * (Polynomial.derivative (Polynomial.legendre n)).eval (Real.cos t)
      by ext t; simp [legSinDeriv]; ring]
    have hs : HasDerivAt (fun t ↦ -Real.sin t ^ 2) (-(2 * Real.sin θ ^ 1 * Real.cos θ)) θ := by
      simpa [Nat.add_sub_cancel] using ((Real.hasDerivAt_sin θ).fun_pow 2).fun_neg
    have hP' : HasDerivAt (fun t ↦ (Polynomial.derivative (Polynomial.legendre n)).eval
        (Real.cos t)) (-Real.sin θ * ((Polynomial.derivative^[2]) (Polynomial.legendre n)).eval
          (Real.cos θ)) θ := by
      simpa [Function.iterate_succ_apply'] using
        hasDerivAt_poly_eval_cos (Polynomial.derivative (Polynomial.legendre n)) θ
    refine (hs.fun_mul hP').congr_deriv ?_
    have hode := Polynomial.iterate_derivative_legendre_eval_ode n 0 (Real.cos θ)
    simp only [legSinMode, Function.iterate_zero, id_eq, Function.iterate_one, Nat.cast_zero,
      sub_zero, add_zero, zero_add, pow_zero, one_mul, pow_one] at hode ⊢
    linear_combination Real.sin θ * hode +
      Real.sin θ * ((Polynomial.derivative^[2]) (Polynomial.legendre n)).eval (Real.cos θ) * htrig
  | succ r =>
    let Q := (Polynomial.derivative^[r + 1]) (Polynomial.legendre n)
    let Q' := (Polynomial.derivative^[r + 2]) (Polynomial.legendre n)
    let Q'' := (Polynomial.derivative^[r + 3]) (Polynomial.legendre n)
    rw [show (fun t ↦ Real.sin t * legSinDeriv n (r + 1) t) =
      fun t ↦ ((r + 1 : ℕ) : ℝ) * ((Real.sin t ^ (r + 1) * Real.cos t) * Q.eval (Real.cos t)) -
        Real.sin t ^ (r + 3) * Q'.eval (Real.cos t) by ext t; simp only [legSinDeriv, Q, Q']; ring]
    have hs1 : HasDerivAt (fun t ↦ Real.sin t ^ (r + 1))
        (((r + 1 : ℕ) : ℝ) * Real.sin θ ^ r * Real.cos θ) θ := by
      simpa [Nat.add_sub_cancel] using (Real.hasDerivAt_sin θ).fun_pow (r + 1)
    have hs3 : HasDerivAt (fun t ↦ Real.sin t ^ (r + 3))
        (((r + 3 : ℕ) : ℝ) * Real.sin θ ^ (r + 2) * Real.cos θ) θ := by
      simpa [Nat.add_sub_cancel] using (Real.hasDerivAt_sin θ).fun_pow (r + 3)
    have hQ : HasDerivAt (fun t ↦ Q.eval (Real.cos t)) (-Real.sin θ * Q'.eval (Real.cos θ)) θ := by
      simpa [Q, Q', ← Function.iterate_succ_apply' Polynomial.derivative] using
        hasDerivAt_poly_eval_cos Q θ
    have hQ' : HasDerivAt (fun t ↦ Q'.eval (Real.cos t))
        (-Real.sin θ * Q''.eval (Real.cos θ)) θ := by
      simpa [Q', Q'', ← Function.iterate_succ_apply' Polynomial.derivative] using
        hasDerivAt_poly_eval_cos Q' θ
    refine ((((hs1.fun_mul (Real.hasDerivAt_cos θ)).fun_mul hQ).const_mul
      ((r + 1 : ℕ) : ℝ)).fun_sub (hs3.fun_mul hQ')).congr_deriv ?_
    have hode := Polynomial.iterate_derivative_legendre_eval_ode n (r + 1) (Real.cos θ)
    simp only [show r + 1 + 2 = r + 3 by omega, show r + 1 + 1 = r + 2 by omega] at hode
    simp only [legSinMode]; dsimp only [Q, Q', Q''] at hode ⊢; push_cast at hode ⊢
    linear_combination Real.sin θ ^ (r + 2) * hode +
      (((r : ℝ) + 1) ^ 2 * Real.sin θ ^ r *
          ((Polynomial.derivative^[r + 1]) (Polynomial.legendre n)).eval (Real.cos θ) +
        Real.sin θ ^ (r + 2) *
          ((Polynomial.derivative^[r + 3]) (Polynomial.legendre n)).eval (Real.cos θ)) * htrig

private lemma continuous_poly_eval_cos (p : Polynomial ℝ) :
    Continuous (fun θ : ℝ ↦ p.eval (Real.cos θ)) :=
  p.continuous.comp Real.continuous_cos

private lemma continuous_legSinMode (n k : ℕ) : Continuous (legSinMode n k) :=
  (Real.continuous_sin.pow k).mul (continuous_poly_eval_cos _)

private lemma continuous_legSinDeriv (n k : ℕ) : Continuous (legSinDeriv n k) := by
  cases k with
  | zero => exact Real.continuous_sin.neg.mul (continuous_poly_eval_cos _)
  | succ r =>
    exact (((continuous_const.mul (Real.continuous_sin.pow r)).mul Real.continuous_cos).mul
      (continuous_poly_eval_cos _)).sub
      ((Real.continuous_sin.pow (r + 2)).mul (continuous_poly_eval_cos _))

private lemma integral_legSinMode_sturm_liouville (l' l k : ℕ) :
    ∫ θ in (0 : ℝ)..π,
        (legSinDeriv l' k θ * legSinDeriv l k θ + legAzimTerm l' l k θ) * Real.sin θ =
      (l : ℝ) * ((l : ℝ) + 1) *
        ∫ θ in (0 : ℝ)..π, legSinMode l' k θ * legSinMode l k θ * Real.sin θ := by
  let W : ℝ → ℝ := fun θ ↦ legSinMode l' k θ * (Real.sin θ * legSinDeriv l k θ)
  let A : ℝ → ℝ := fun θ ↦
    (legSinDeriv l' k θ * legSinDeriv l k θ + legAzimTerm l' l k θ) * Real.sin θ
  let B : ℝ → ℝ := fun θ ↦
    (l : ℝ) * ((l : ℝ) + 1) * (legSinMode l' k θ * legSinMode l k θ * Real.sin θ)
  have hW (θ : ℝ) : HasDerivAt W (A θ - B θ) θ :=
    ((hasDerivAt_legSinMode l' k θ).fun_mul (hasDerivAt_sin_mul_legSinDeriv l k θ)).congr_deriv
      (by cases k <;> simp [A, B, legSinMode, legAzimTerm] <;> ring)
  have hcont_azim : Continuous (legAzimTerm l' l k) := by
    cases k with
    | zero => exact continuous_const
    | succ r =>
      exact (continuous_const.mul ((Real.continuous_sin.pow r).mul
        (continuous_poly_eval_cos _))).mul
        ((Real.continuous_sin.pow r).mul (continuous_poly_eval_cos _))
  have hcont_A : Continuous A :=
    (((continuous_legSinDeriv l' k).mul (continuous_legSinDeriv l k)).add hcont_azim).mul
      Real.continuous_sin
  have hcont_B : Continuous B :=
    continuous_const.mul (((continuous_legSinMode l' k).mul (continuous_legSinMode l k)).mul
      Real.continuous_sin)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := π)
    (fun θ _ ↦ hW θ) ((hcont_A.sub hcont_B).intervalIntegrable _ _)
  rw [show W π = 0 by simp [W], show W 0 = 0 by simp [W], sub_self,
    intervalIntegral.integral_sub (hcont_A.intervalIntegrable _ _)
      (hcont_B.intervalIntegrable _ _)] at hftc
  have hB : ∫ θ in (0 : ℝ)..π, B θ = (l : ℝ) * ((l : ℝ) + 1) *
      ∫ θ in (0 : ℝ)..π, legSinMode l' k θ * legSinMode l k θ * Real.sin θ := by simp [B]
  linarith

private noncomputable def polarScale (l : ℕ) (m : ℤ) : ℝ :=
  SphericalHarmonic.normFactor l m *
    if 0 ≤ m then (-1 : ℝ) ^ m.natAbs
    else ((l - m.natAbs).factorial : ℝ) / ((l + m.natAbs).factorial : ℝ)

private lemma polarAmp_eq_on_Icc (l : ℕ) (m : ℤ) {θ : ℝ} (hθ : θ ∈ Set.Icc 0 π) :
    polarAmp l m θ = polarScale l m * legSinMode l m.natAbs θ := by
  rw [polarAmp, Real.assocLegendre_cos l m hθ, polarScale, legSinMode]; ring

private lemma deriv_polarAmp_eq_on_Ioo (l : ℕ) (m : ℤ) {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 π) :
    deriv (polarAmp l m) θ = polarScale l m * legSinDeriv l m.natAbs θ := by
  have hev : polarAmp l m =ᶠ[𝓝 θ] fun t ↦ polarScale l m * legSinMode l m.natAbs t := by
    filter_upwards [Ioo_mem_nhds hθ.1 hθ.2] with t ht
      using polarAmp_eq_on_Icc l m (Set.Ioo_subset_Icc_self ht)
  rw [hev.deriv_eq, ((hasDerivAt_legSinMode l m.natAbs θ).const_mul (polarScale l m)).deriv]

/-- Orthonormality of vector spherical harmonics $\mathbf{X}_{lm}(\theta, \varphi)$ over
$[0, \pi] \times [0, 2\pi]$ with surface weight $\sin\theta$ for $l, l' \ge 1$, $|m| \le l$, and
$|m'| \le l'$. -/
theorem orthog_vecSphericalHarmonic {l l' : ℕ} {m m' : ℤ}
    (hl : 1 ≤ l) (hl' : 1 ≤ l') (hm : |m| ≤ (l : ℤ)) (hm' : |m'| ≤ (l' : ℤ)) :
    ∫ θ in (0 : ℝ)..π,
        (∫ φ in (0 : ℝ)..(2 * π),
          hermitianDot (vecSphericalHarmonic l' m' θ φ) (vecSphericalHarmonic l m θ φ)) *
        (Real.sin θ : ℂ) =
      if (l', m') = (l, m) then 1 else 0 := by
  have hinner (θ : ℝ) : ∫ φ in (0 : ℝ)..(2 * π),
        hermitianDot (vecSphericalHarmonic l' m' θ φ) (vecSphericalHarmonic l m θ φ) =
      ((((Real.sqrt ((l' : ℝ) * ((l' : ℝ) + 1)))⁻¹ * (Real.sqrt ((l : ℝ) * ((l : ℝ) + 1)))⁻¹ *
          (deriv (polarAmp l' m') θ * deriv (polarAmp l m) θ +
            (Real.sin θ ^ 2)⁻¹ * (m' : ℝ) * (m : ℝ) * polarAmp l' m' θ * polarAmp l m θ) : ℝ) :
        ℂ)) * (if m' = m then (2 * π : ℂ) else 0) := by
    simp_rw [hermitianDot_vecSphericalHarmonic_eq]
    rw [intervalIntegral.integral_const_mul, integral_star_exp_mul_exp_two_pi]
  simp_rw [hinner]
  by_cases hmm : m' = m
  · subst hmm; simp only [↓reduceIte]
    set k := m'.natAbs
    set κ' := (Real.sqrt ((l' : ℝ) * ((l' : ℝ) + 1)))⁻¹
    set κ := (Real.sqrt ((l : ℝ) * ((l : ℝ) + 1)))⁻¹
    have hae : (∫ θ in (0 : ℝ)..π,
        (((κ' * κ * (deriv (polarAmp l' m') θ * deriv (polarAmp l m') θ +
          (Real.sin θ ^ 2)⁻¹ * (m' : ℝ) * (m' : ℝ) * polarAmp l' m' θ * polarAmp l m' θ) : ℝ) :
          ℂ) * (2 * π : ℂ)) * (Real.sin θ : ℂ)) =
        ∫ θ in (0 : ℝ)..π, ((2 * π * κ' * κ * polarScale l' m' * polarScale l m' : ℝ) : ℂ) *
          (((legSinDeriv l' k θ * legSinDeriv l k θ + legAzimTerm l' l k θ) * Real.sin θ : ℝ) :
            ℂ) :=
      intervalIntegral_congr_Ioo fun θ hθ ↦ by
        have hsin : Real.sin θ ≠ 0 := (Real.sin_pos_of_mem_Ioo hθ).ne'
        have hmsq : (m' : ℝ) * (m' : ℝ) = (k : ℝ) ^ 2 := by
          have : |(m' : ℝ)| = (k : ℝ) := by simp [k]
          nlinarith [sq_abs (m' : ℝ)]
        have hreal : (κ' * κ * (deriv (polarAmp l' m') θ * deriv (polarAmp l m') θ +
            (Real.sin θ ^ 2)⁻¹ * (m' : ℝ) * (m' : ℝ) * polarAmp l' m' θ * polarAmp l m' θ)) *
            (2 * π) * Real.sin θ = (2 * π * κ' * κ * polarScale l' m' * polarScale l m') *
              ((legSinDeriv l' k θ * legSinDeriv l k θ + legAzimTerm l' l k θ) * Real.sin θ) := by
          rw [deriv_polarAmp_eq_on_Ioo l' m' hθ, deriv_polarAmp_eq_on_Ioo l m' hθ,
            polarAmp_eq_on_Icc l' m' (Set.Ioo_subset_Icc_self hθ),
            polarAmp_eq_on_Icc l m' (Set.Ioo_subset_Icc_self hθ),
            show (Real.sin θ ^ 2)⁻¹ * (m' : ℝ) * (m' : ℝ) =
              (Real.sin θ ^ 2)⁻¹ * ((m' : ℝ) * (m' : ℝ)) by ring, hmsq]
          change (κ' * κ * (polarScale l' m' * legSinDeriv l' k θ *
              (polarScale l m' * legSinDeriv l k θ) +
              (Real.sin θ ^ 2)⁻¹ * (k : ℝ) ^ 2 * (polarScale l' m' * legSinMode l' k θ) *
                (polarScale l m' * legSinMode l k θ))) * (2 * π) * Real.sin θ = _
          cases k with
          | zero => simp [legAzimTerm]; ring
          | succ r => simp only [legSinMode, legAzimTerm]; field_simp [hsin]; ring
        simpa only [Complex.ofReal_mul, Complex.ofReal_ofNat] using congr_arg Complex.ofReal hreal
    rw [hae, intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
      integral_legSinMode_sturm_liouville]
    have hscal := orthog_scalarSphericalHarmonic hm hm'
    have hscal_inner (θ : ℝ) : ∫ φ in (0 : ℝ)..(2 * π),
          star (scalarSphericalHarmonic l' m' θ φ) * scalarSphericalHarmonic l m' θ φ =
        ((2 * π * polarAmp l' m' θ * polarAmp l m' θ : ℝ) : ℂ) := by
      have hsr (a : ℝ) : star (a : ℂ) = (a : ℂ) := Complex.conj_ofReal a
      rw [show (fun φ : ℝ ↦
            star (scalarSphericalHarmonic l' m' θ φ) * scalarSphericalHarmonic l m' θ φ) =
          fun φ : ℝ ↦ ((polarAmp l' m' θ * polarAmp l m' θ : ℝ) : ℂ) *
            (star (Complex.exp (Complex.I * (m' : ℂ) * (φ : ℂ))) *
              Complex.exp (Complex.I * (m' : ℂ) * (φ : ℂ))) by
        ext φ; simp only [scalarSphericalHarmonic_def, SphericalHarmonic.sphericalHarmonic_def,
          polarAmp, star_mul', hsr, Complex.ofReal_mul]; ring,
        intervalIntegral.integral_const_mul, integral_star_exp_mul_exp_two_pi]
      simp only [↓reduceIte]; push_cast; ring
    simp_rw [hscal_inner] at hscal
    have hscal_ae : (∫ θ in (0 : ℝ)..π,
        ((2 * π * polarAmp l' m' θ * polarAmp l m' θ : ℝ) : ℂ) * (Real.sin θ : ℂ)) =
        ∫ θ in (0 : ℝ)..π, ((2 * π * polarScale l' m' * polarScale l m' : ℝ) : ℂ) *
          ((legSinMode l' k θ * legSinMode l k θ * Real.sin θ : ℝ) : ℂ) :=
      intervalIntegral_congr_Ioo fun θ hθ ↦ by
        rw [polarAmp_eq_on_Icc l' m' (Set.Ioo_subset_Icc_self hθ),
          polarAmp_eq_on_Icc l m' (Set.Ioo_subset_Icc_self hθ)]
        change (((2 * π * (polarScale l' m' * legSinMode l' k θ) *
          (polarScale l m' * legSinMode l k θ) : ℝ) : ℂ) * (Real.sin θ : ℂ)) = _
        simp only [Complex.ofReal_mul]; ring
    rw [hscal_ae, intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal] at hscal
    rw [show ((2 * π * κ' * κ * polarScale l' m' * polarScale l m' : ℝ) : ℂ) *
          (((l : ℝ) * ((l : ℝ) + 1) *
            ∫ θ in (0 : ℝ)..π, legSinMode l' k θ * legSinMode l k θ * Real.sin θ : ℝ) : ℂ) =
        ((κ' * κ * ((l : ℝ) * ((l : ℝ) + 1)) : ℝ) : ℂ) *
          (((2 * π * polarScale l' m' * polarScale l m' : ℝ) : ℂ) *
            ((∫ θ in (0 : ℝ)..π, legSinMode l' k θ * legSinMode l k θ * Real.sin θ : ℝ) : ℂ)) by
        simp only [Complex.ofReal_mul]; ring, hscal]
    by_cases hll : l' = l
    · subst hll; simp only [↓reduceIte, mul_one]
      have hpos : 0 < (l' : ℝ) * ((l' : ℝ) + 1) := by
        have : (1 : ℝ) ≤ (l' : ℝ) := by exact_mod_cast hl'
        positivity
      exact_mod_cast (by dsimp [κ']; rw [← mul_inv, ← sq, Real.sq_sqrt hpos.le,
        inv_mul_cancel₀ hpos.ne'] : κ' * κ' * ((l' : ℝ) * ((l' : ℝ) + 1)) = 1)
    · simp [hll]
  · simp [hmm]

private lemma smul_cross (c : ℂ) (u v : Vec3C) : (c • u) ⨯₃ v = c • (u ⨯₃ v) := by
  ext i; fin_cases i <;> simp [cross_apply]

private lemma radial_dot_star_cross_vecSphericalHarmonic_eq (l l' : ℕ) (m m' : ℤ) (θ φ : ℝ) :
    realToComplexVec (colatUnitRadial θ φ) ⬝ᵥ
      (star (vecSphericalHarmonic l' m' θ φ) ⨯₃ vecSphericalHarmonic l m θ φ) =
      Complex.I * (Real.sin θ : ℂ)⁻¹ *
        ((((Real.sqrt ((l' : ℝ) * ((l' : ℝ) + 1)))⁻¹ * (Real.sqrt ((l : ℝ) * ((l : ℝ) + 1)))⁻¹ *
            ((m' : ℝ) * polarAmp l' m' θ * deriv (polarAmp l m) θ +
              (m : ℝ) * deriv (polarAmp l' m') θ * polarAmp l m θ) : ℝ) : ℂ)) *
        (star (Complex.exp (Complex.I * (m' : ℂ) * (φ : ℂ))) *
          Complex.exp (Complex.I * (m : ℂ) * (φ : ℂ))) := by
  have hbasis (a' b' a b : ℂ) : realToComplexVec (colatUnitRadial θ φ) ⬝ᵥ
      (star (a' • realToComplexVec (colatUnitPhi φ) + b' • realToComplexVec (colatUnitTheta θ φ)) ⨯₃
        (a • realToComplexVec (colatUnitPhi φ) + b • realToComplexVec (colatUnitTheta θ φ))) =
      star b' * a - star a' * b := by
    rw [show star (a' • realToComplexVec (colatUnitPhi φ) +
          b' • realToComplexVec (colatUnitTheta θ φ)) =
        star a' • realToComplexVec (colatUnitPhi φ) + star b' • realToComplexVec
          (colatUnitTheta θ φ) by ext i; simp]
    simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, cross_self,
      ← realToComplexVec_crossProduct, colatUnitPhi_cross_colatUnitTheta,
      colatUnitTheta_cross_colatUnitPhi, realToComplexVec_neg, smul_zero, zero_add, add_zero,
      smul_neg, dotProduct_add, dotProduct_smul, dotProduct_neg, realToComplexVec_dotProduct,
      colatUnitRadial_dot_self, Complex.ofReal_one, smul_eq_mul, mul_one]; ring
  have hstar_smul (r : ℝ) (v : Vec3C) : star (((r : ℂ))⁻¹ • v) = ((r : ℂ))⁻¹ • star v := by
    ext i; simp
  have hsr (a : ℝ) : star (a : ℂ) = (a : ℂ) := Complex.conj_ofReal a
  have hsI : star (Complex.I : ℂ) = -Complex.I := by rw [Complex.star_def, Complex.conj_I]
  rw [vecSphericalHarmonic_def, vecSphericalHarmonic_def, hstar_smul, smul_cross, map_smul,
    dotProduct_smul, dotProduct_smul, angMomSpherical_def, angMomSpherical_def, hbasis,
    deriv_theta_scalarSphericalHarmonic, deriv_theta_scalarSphericalHarmonic,
    deriv_phi_scalarSphericalHarmonic, deriv_phi_scalarSphericalHarmonic]
  simp only [smul_eq_mul, star_mul', star_neg, star_inv₀, star_intCast, hsI, hsr,
    Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_inv, Complex.ofReal_intCast]
  have hI3 : (Complex.I : ℂ) ^ 3 = -Complex.I := by
    rw [show (3 : ℕ) = 2 + 1 by rfl, pow_add, pow_one, Complex.I_sq]; ring
  ring_nf; simp only [hI3]; ring

/-- Radial cross-product orthogonality
$\int_0^\pi \int_0^{2\pi} \mathbf{e}_r \cdot (\mathbf{X}_{l'm'}^* \times \mathbf{X}_{lm})
\sin\theta\, \mathrm{d}\varphi\, \mathrm{d}\theta = 0$ for all $l, l' \in \mathbb{N}$ and
$m, m' \in \mathbb{Z}$. -/
theorem orthog_cross_vecSphericalHarmonic (l l' : ℕ) (m m' : ℤ) :
    ∫ θ in (0 : ℝ)..π,
        (∫ φ in (0 : ℝ)..(2 * π),
          realToComplexVec (colatUnitRadial θ φ) ⬝ᵥ
            (star (vecSphericalHarmonic l' m' θ φ) ⨯₃ vecSphericalHarmonic l m θ φ)) *
        (Real.sin θ : ℂ) = 0 := by
  have hinner (θ : ℝ) : ∫ φ in (0 : ℝ)..(2 * π),
        realToComplexVec (colatUnitRadial θ φ) ⬝ᵥ
          (star (vecSphericalHarmonic l' m' θ φ) ⨯₃ vecSphericalHarmonic l m θ φ) =
      (Complex.I * (Real.sin θ : ℂ)⁻¹ *
        ((((Real.sqrt ((l' : ℝ) * ((l' : ℝ) + 1)))⁻¹ * (Real.sqrt ((l : ℝ) * ((l : ℝ) + 1)))⁻¹ *
            ((m' : ℝ) * polarAmp l' m' θ * deriv (polarAmp l m) θ +
              (m : ℝ) * deriv (polarAmp l' m') θ * polarAmp l m θ) : ℝ) : ℂ))) *
        (if m' = m then (2 * π : ℂ) else 0) := by
    simp_rw [radial_dot_star_cross_vecSphericalHarmonic_eq]
    rw [intervalIntegral.integral_const_mul, integral_star_exp_mul_exp_two_pi]
  simp_rw [hinner]
  by_cases hmm : m' = m
  · subst hmm
    by_cases hm0 : m' = 0
    · subst hm0; simp
    · simp only [↓reduceIte]
      set k := m'.natAbs; have hk : k ≠ 0 := Int.natAbs_ne_zero.mpr hm0
      set κ' := (Real.sqrt ((l' : ℝ) * ((l' : ℝ) + 1)))⁻¹
      set κ := (Real.sqrt ((l : ℝ) * ((l : ℝ) + 1)))⁻¹
      have hae : (∫ θ in (0 : ℝ)..π,
          ((Complex.I * (Real.sin θ : ℂ)⁻¹ *
            (((κ' * κ * ((m' : ℝ) * polarAmp l' m' θ * deriv (polarAmp l m') θ +
              (m' : ℝ) * deriv (polarAmp l' m') θ * polarAmp l m' θ) : ℝ) : ℂ))) *
            (2 * π : ℂ)) * (Real.sin θ : ℂ)) =
          ∫ θ in (0 : ℝ)..π, (Complex.I * ((2 * π * κ' * κ * (m' : ℝ) * polarScale l' m' *
            polarScale l m' : ℝ) : ℂ)) * ((legSinDeriv l' k θ * legSinMode l k θ +
              legSinMode l' k θ * legSinDeriv l k θ : ℝ) : ℂ) :=
        intervalIntegral_congr_Ioo fun θ hθ ↦ by
          have hsC : (Real.sin θ : ℂ) ≠ 0 :=
            Complex.ofReal_ne_zero.mpr (Real.sin_pos_of_mem_Ioo hθ).ne'
          rw [deriv_polarAmp_eq_on_Ioo l' m' hθ, deriv_polarAmp_eq_on_Ioo l m' hθ,
            polarAmp_eq_on_Icc l' m' (Set.Ioo_subset_Icc_self hθ),
            polarAmp_eq_on_Icc l m' (Set.Ioo_subset_Icc_self hθ)]
          change ((Complex.I * (Real.sin θ : ℂ)⁻¹ *
            (((κ' * κ * ((m' : ℝ) * (polarScale l' m' * legSinMode l' k θ) *
              (polarScale l m' * legSinDeriv l k θ) + (m' : ℝ) * (polarScale l' m' *
                legSinDeriv l' k θ) * (polarScale l m' * legSinMode l k θ)) : ℝ) : ℂ))) *
            (2 * π : ℂ)) * (Real.sin θ : ℂ) = _
          simp only [Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_ofNat]
          field_simp [hsC]; ring
      rw [hae, intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]
      have hprod (θ : ℝ) : HasDerivAt (fun t ↦ legSinMode l' k t * legSinMode l k t)
          (legSinDeriv l' k θ * legSinMode l k θ + legSinMode l' k θ * legSinDeriv l k θ) θ :=
        (hasDerivAt_legSinMode l' k θ).fun_mul (hasDerivAt_legSinMode l k θ)
      have hint := (((continuous_legSinDeriv l' k).mul (continuous_legSinMode l k)).add
        ((continuous_legSinMode l' k).mul (continuous_legSinDeriv l k))).intervalIntegrable
        (μ := MeasureTheory.volume) 0 π
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ ↦ hprod θ) hint]
      simp [legSinMode, zero_pow hk]
  · simp [hmm]

/-- Angular-momentum divergence identity
$\mathbf{L} \cdot \mathbf{X}_{lm}(\mathbf{x}) = \sqrt{l(l+1)}\, Y_{lm}(\mathbf{x})$ for
$\mathbf{x} \ne 0$. -/
theorem orbitalAngMomDiv_vecHarmonic3D (l : ℕ) (m : ℤ) {x : Vec3R} (hx : x ≠ 0) :
    orbitalAngMomDiv (vecHarmonic3D l m) x =
      ((Real.sqrt ((l : ℝ) * ((l : ℝ) + 1)) : ℝ) : ℂ) * scalarHarmonic3D l m x := by
  set s : ℝ := Real.sqrt ((l : ℝ) * ((l : ℝ) + 1))
  have hstep (k : Fin 3) : orbitalAngMomComp k (fun y ↦ vecHarmonic3D l m y k) x =
      (s : ℂ)⁻¹ * orbitalAngMomComp k (orbitalAngMomComp k (scalarHarmonic3D l m)) x := by
    have hd := (contDiffAt_orbitalAngMomComp_local (n := 1)
      (contDiffAt_scalarHarmonic3D l m hx 2) k).differentiableAt one_ne_zero
    rw [show (fun y ↦ vecHarmonic3D l m y k) =
        fun y ↦ (s : ℂ)⁻¹ * orbitalAngMomComp k (scalarHarmonic3D l m) y by
      ext y; simp [vecHarmonic3D_def, s, orbitalAngMomComp_def]]
    exact orbitalAngMomComp_const_mul (s : ℂ)⁻¹ hd k
  rw [orbitalAngMomDiv_def]
  simp_rw [hstep, ← Finset.mul_sum, ← orbitalAngMomSq_def, orbitalAngMomSq_scalarHarmonic3D l m hx]
  have hsq : (s : ℂ) ^ 2 = (l : ℂ) * ((l : ℂ) + 1) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity : 0 ≤ (l : ℝ) * ((l : ℝ) + 1))]
    push_cast; rfl
  rw [← hsq]
  by_cases hs : (s : ℂ) = 0 <;> [simp [hs]; field_simp [hs]]

/-- Angular-momentum divergence of the transverse cross harmonic vanishes:
$\mathbf{L} \cdot (\mathbf{e}_r \times \mathbf{X}_{lm})(\mathbf{x}) = 0$ for $\mathbf{x} \ne
0$. -/
theorem orbitalAngMomDiv_radial_cross_vecHarmonic3D (l : ℕ) (m : ℤ) {x : Vec3R} (hx : x ≠ 0) :
    orbitalAngMomDiv
      (fun y ↦ realToComplexVec (unitRadialNormal y) ⨯₃ vecHarmonic3D l m y) x = 0 := by
  set c : ℂ := ((Real.sqrt ((l : ℝ) * ((l : ℝ) + 1)) : ℝ) : ℂ)⁻¹
  let ψ : Vec3R → ℂ := fun y ↦ (c * Complex.I) * (euclidNormR y : ℂ)
  let G : Vec3R → Vec3C := grad3DC (scalarHarmonic3D l m)
  have hev : (fun y ↦ realToComplexVec (unitRadialNormal y) ⨯₃ vecHarmonic3D l m y) =ᶠ[𝓝 x]
      fun y ↦ ψ y • G y := by
    filter_upwards [eventually_ne_nhds hx] with y hy
    have hgrad := grad3DC_eq_radial_sub_cross_angMom (scalarHarmonic3D l m) hy
    rw [radialDerivOp_scalarHarmonic3D l m hy, zero_smul, zero_sub] at hgrad
    have hr : (euclidNormR y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (euclidNormR_pos hy).ne'
    have hnsq : (normSqR y : ℂ) = (euclidNormR y : ℂ) ^ 2 :=
      by exact_mod_cast (euclidNormR_sq y).symm
    have hcross : realToComplexVec y ⨯₃ orbitalAngMomOp (scalarHarmonic3D l m) y =
        (Complex.I * (euclidNormR y : ℂ) ^ 2) • G y := by
      ext i; have hi := congr_fun hgrad i
      simp only [G, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, hnsq] at hi ⊢
      rw [hi]; field_simp [hr]; ring_nf; simp only [Complex.I_sq]; ring
    rw [unitRadialNormal_def, realToComplexVec_smul, vecHarmonic3D_def, smul_cross, map_smul,
      hcross, smul_smul, smul_smul]
    congr 1; simp only [ψ, c, Complex.ofReal_inv]; field_simp [hr]
  have hr_diff : DifferentiableAt ℝ (fun y : Vec3R ↦ (euclidNormR y : ℂ)) x :=
    ((contDiffAt_euclidNormR hx 1).differentiableAt one_ne_zero).ofReal_comp
  have hG_diff : DifferentiableAt ℝ G x := differentiableAt_pi.mpr fun i ↦
    (ContinuousLinearMap.apply ℝ ℂ (stdBasisR i)).differentiableAt.comp x
      (((contDiffAt_scalarHarmonic3D l m hx 2).fderiv_right (m := 1) le_rfl).differentiableAt
        one_ne_zero)
  have hgrad_ψ : grad3DC ψ x =
      ((c * Complex.I) * ((2 * deriv Real.sqrt (normSqR x) : ℝ) : ℂ)) • realToComplexVec x := by
    rw [show ψ = fun y ↦ (c * Complex.I) * ((Real.sqrt (normSqR y) : ℝ) : ℂ) by
        ext y; simp [ψ, euclidNormR_def],
      grad3DC_smul (c * Complex.I) (by simpa [euclidNormR_def] using hr_diff),
      grad3DC_comp_normSqR
        ((Real.contDiffAt_sqrt (normSqR_pos hx).ne' (n := 1)).differentiableAt one_ne_zero),
      smul_smul]
  rw [orbitalAngMomDiv_eq_neg_I_mul_dot_curl, curl3DC_congr_nhds hev,
    curl3DC_smul_field (hr_diff.const_mul _) hG_diff,
    curl3DC_grad3DC (contDiffAt_scalarHarmonic3D l m hx 2), smul_zero, add_zero, hgrad_ψ,
    smul_cross, dotProduct_smul, dot_self_cross, smul_zero, mul_zero]

end VectorHarmonics

end Papers.arxiv_0803_4093
