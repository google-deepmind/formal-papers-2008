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

public import Papers.arxiv_0803_4093.ElectrodynamicHarmonic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Calculus.FDeriv.OfReal
import TauCeti.RingTheory.MvPolynomial.Homogeneous

/-!
# Vector Radial Derivative, Curl Separation, and Separated Field Ansatz

Formalizes the three-dimensional curl separation identity and the separated electromagnetic field
ansatz $\mathbf{E}(\mathbf{r}) = F_{lm}(\theta, \varphi) \mathbf{E}^l(r)$ from Section 4 of
Andrey Novitsky, *"Electrodynamic spherical harmonic"* (`arXiv:0803.4093v1`).

## Main declarations

* `radialDerivVec`, `orbitalAngMomVec`, `curl3DC_eq_radial_angMom`,
  `orbitalAngMomOp_unitRadialNormal_dot` — 3D curl separation (Eq. (27)) and Eq. (30).
* `radialSphericalVec`, `separatedField3D`, `separatedField3D_sphericalPt`,
  `separatedField3D_sphericalPt_spherical`, `cross_radialDerivVec_separatedField3D_sphericalPt` —
  separated ansatz (Eq. (25)) and radial-derivative term (`main.tex` line 388).

## Source correspondence

* `main.tex` (`arXiv:0803.4093v1`, Section 4, lines 364–405):
  - Eq. (25) and Eq. (26): `radialSphericalVec`, `separatedField3D`,
    `separatedField3D_sphericalPt`.
  - Eq. (27) and line 404 (Eq. (30)): `curl3DC_eq_radial_angMom`,
    `orbitalAngMomOp_unitRadialNormal_dot`.
  - Line 388: `cross_radialDerivVec_separatedField3D_sphericalPt`.

## Formalization Notes

None in the curl separation and ansatz identities.
-/

public section

namespace Papers.arxiv_0803_4093

open Complex Electromagnetism Filter Geometry.Sphere Matrix SphericalHarmonic TauCeti
open scoped Matrix Real Topology

/-! ### Section 1: Vector Radial Derivative and Curl Separation Identity -/

section CurlSeparation

/-- Componentwise radial derivative $(\partial_r \mathbf{E})_k(\mathbf{x}) =
\hat{\mathbf{x}} \cdot \nabla E_k(\mathbf{x})$ of a 3D complex vector field. -/
noncomputable def radialDerivVec (E : Vec3R → Vec3C) (x : Vec3R) : Vec3C :=
  fun k ↦ radialDerivOp (fun y ↦ E y k) x

/-- Unfolding equation for `radialDerivVec`. -/
theorem radialDerivVec_def (E : Vec3R → Vec3C) (x : Vec3R) :
    radialDerivVec E x = fun k ↦ radialDerivOp (fun y ↦ E y k) x := by rfl

@[simp]
theorem radialDerivVec_apply (E : Vec3R → Vec3C) (x : Vec3R) (k : Fin 3) :
    radialDerivVec E x k = radialDerivOp (fun y ↦ E y k) x := by rfl

private lemma differentiableAt_vec_comp {E : Vec3R → Vec3C} {x : Vec3R}
    (hE : DifferentiableAt ℝ E x) (k : Fin 3) : DifferentiableAt ℝ (fun y ↦ E y k) x :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℂ) k).differentiableAt.comp x hE

private lemma orbitalAngMomOp_add {f g : Vec3R → ℂ} {x : Vec3R}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    orbitalAngMomOp (fun y ↦ f y + g y) x = orbitalAngMomOp f x + orbitalAngMomOp g x := by
  rw [orbitalAngMomOp_def, orbitalAngMomOp_def, orbitalAngMomOp_def, grad3DC_add hf hg,
    map_add, smul_add]

private lemma orbitalAngMomOp_const_mul (c : ℂ) {f : Vec3R → ℂ} {x : Vec3R}
    (hf : DifferentiableAt ℝ f x) :
    orbitalAngMomOp (fun y ↦ c * f y) x = c • orbitalAngMomOp f x := by
  rw [orbitalAngMomOp_def, orbitalAngMomOp_def, grad3DC_smul c hf, map_smul, smul_comm]

private lemma orbitalAngMomOp_congr_nhds {f g : Vec3R → ℂ} {x : Vec3R}
    (hfg : f =ᶠ[𝓝 x] g) : orbitalAngMomOp f x = orbitalAngMomOp g x := by
  have hgrad : grad3DC f x = grad3DC g x := by
    ext i; exact partialDerivC_congr_nhds hfg i
  rw [orbitalAngMomOp_def, orbitalAngMomOp_def, hgrad]

private lemma smul_cross_left (c : ℂ) (u v : Vec3C) : (c • u) ⨯₃ v = c • (u ⨯₃ v) := by
  ext i; fin_cases i <;> simp [cross_apply]

/-- Directional orbital angular momentum operator
$\mathbf{L}(\mathbf{v} \cdot \mathbf{E})(\mathbf{x})$ along a fixed vector
$\mathbf{v} \in \mathbb{C}^3$ (Eq. (27)). -/
noncomputable def orbitalAngMomVec (E : Vec3R → Vec3C) (v : Vec3C) (x : Vec3R) : Vec3C :=
  orbitalAngMomOp (fun y ↦ v ⬝ᵥ E y) x

/-- Unfolding equation for `orbitalAngMomVec`. -/
theorem orbitalAngMomVec_def (E : Vec3R → Vec3C) (v : Vec3C) (x : Vec3R) :
    orbitalAngMomVec E v x = orbitalAngMomOp (fun y ↦ v ⬝ᵥ E y) x := by rfl

/-- Decomposition of the curl into radial and orbital angular momentum operators (Eq. (27)):
$\nabla \times \mathbf{E} = \mathbf{e}_r^\times \partial_r \mathbf{E} -
\frac{\mathrm{i}}{r} \mathbf{L}(\mathbf{e}_r(\mathbf{x}) \cdot \mathbf{E}) +
\frac{\mathrm{i}}{r} (\mathbf{L} \cdot \mathbf{E})\, \mathbf{e}_r$ for $\mathbf{x} \ne 0$. -/
theorem curl3DC_eq_radial_angMom {E : Vec3R → Vec3C} {x : Vec3R} (hx : x ≠ 0)
    (hE : DifferentiableAt ℝ E x) :
    curl3DC E x =
      crossProductMatrix ℂ (realToComplexVec (unitRadialNormal x)) *ᵥ radialDerivVec E x -
        (Complex.I / (euclidNormR x : ℂ)) •
          orbitalAngMomVec E (realToComplexVec (unitRadialNormal x)) x +
        (Complex.I / (euclidNormR x : ℂ) * orbitalAngMomDiv E x) •
          realToComplexVec (unitRadialNormal x) := by
  rw [orbitalAngMomVec_def]
  set u : Vec3C := realToComplexVec (unitRadialNormal x)
  set r : ℂ := (euclidNormR x : ℂ)
  have hr_ne : r ≠ 0 := Complex.ofReal_ne_zero.mpr (euclidNormR_pos hx).ne'
  have hnsq : (normSqR x : ℂ) = r ^ 2 := by
    rw [← euclidNormR_sq, Complex.ofReal_pow]
  have hxu : realToComplexVec x = r • u := by
    rw [← realToComplexVec_smul, euclidNormR_smul_unitRadialNormal]
  have hEm (m : Fin 3) : DifferentiableAt ℝ (fun y ↦ E y m) x := differentiableAt_vec_comp hE m
  have hgrad (m : Fin 3) : grad3DC (fun y ↦ E y m) x =
      radialDerivOp (fun y ↦ E y m) x • u -
        (Complex.I / r) • (u ⨯₃ orbitalAngMomOp (fun y ↦ E y m) x) := by
    rw [grad3DC_eq_radial_sub_cross_angMom _ hx, hnsq, hxu, smul_cross_left, smul_smul]
    congr 2
    field_simp [hr_ne]
  have hdot_basis (v : Vec3C) (m : Fin 3) : v ⬝ᵥ realToComplexVec (stdBasisR m) = v m := by
    fin_cases m <;> simp [dotProduct, Fin.sum_univ_three, stdBasisR_apply]
  have hsum_basis (v : Vec3C) : ∑ m : Fin 3, v m • realToComplexVec (stdBasisR m) = v := by
    ext i; fin_cases i <;> simp [Fin.sum_univ_three, stdBasisR_apply]
  have hL_dot : orbitalAngMomOp (fun y ↦ u ⬝ᵥ E y) x =
      ∑ m : Fin 3, u m • orbitalAngMomOp (fun y ↦ E y m) x := by
    have hfun : (fun y ↦ u ⬝ᵥ E y) =
        fun y ↦ (u 0 * E y 0 + u 1 * E y 1) + u 2 * E y 2 := by
      ext y; simp [dotProduct, Fin.sum_univ_three]
    rw [hfun,
      orbitalAngMomOp_add (((hEm 0).const_mul (u 0)).fun_add ((hEm 1).const_mul (u 1)))
        ((hEm 2).const_mul (u 2)),
      orbitalAngMomOp_add ((hEm 0).const_mul (u 0)) ((hEm 1).const_mul (u 1)),
      orbitalAngMomOp_const_mul (u 0) (hEm 0),
      orbitalAngMomOp_const_mul (u 1) (hEm 1),
      orbitalAngMomOp_const_mul (u 2) (hEm 2), Fin.sum_univ_three]
  rw [curl3DC_eq_sum_grad3DC_cross_stdBasis]
  have hterm (m : Fin 3) :
      grad3DC (fun y ↦ E y m) x ⨯₃ realToComplexVec (stdBasisR m) =
        u ⨯₃ (radialDerivVec E x m • realToComplexVec (stdBasisR m)) -
          (Complex.I / r) •
            (u m • orbitalAngMomOp (fun y ↦ E y m) x -
              orbitalAngMomComp m (fun y ↦ E y m) x • u) := by
    rw [hgrad m, LinearMap.map_sub₂, smul_cross_left, smul_cross_left,
      cross_cross_eq_smul_sub_smul, hdot_basis u m, hdot_basis _ m, ← orbitalAngMomComp_def,
      radialDerivVec_apply, ← map_smul]
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, ← map_sum, hsum_basis, ← crossProductMatrix_mulVec,
    ← Finset.smul_sum, Finset.sum_sub_distrib, ← hL_dot, ← Finset.sum_smul, ← orbitalAngMomDiv_def,
    smul_sub, smul_smul]
  abel

private lemma contDiff_normSqR_local (n : WithTop ℕ∞) : ContDiff ℝ n normSqR := by
  have hc (i : Fin 3) : ContDiff ℝ n (fun x : Vec3R ↦ x i) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).contDiff
  rw [show normSqR = fun x : Vec3R ↦ x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 by
    ext x; exact normSqR_eq_sum_sq x]
  exact (((hc 0).pow 2).add ((hc 1).pow 2)).add ((hc 2).pow 2)

/-- Smoothness of `euclidNormR` away from the origin. -/
theorem contDiffAt_euclidNormR {x : Vec3R} (hx : x ≠ 0) (n : WithTop ℕ∞) :
    ContDiffAt ℝ n euclidNormR x := by
  rw [show euclidNormR = Real.sqrt ∘ normSqR by ext y; exact euclidNormR_def y]
  exact (Real.contDiffAt_sqrt (normSqR_pos hx).ne').comp x (contDiff_normSqR_local n).contDiffAt

private lemma contDiffAt_unitRadialNormal_local {x : Vec3R} (hx : x ≠ 0) (n : WithTop ℕ∞) :
    ContDiffAt ℝ n unitRadialNormal x := by
  rw [show unitRadialNormal = fun y : Vec3R ↦ (euclidNormR y)⁻¹ • y by
    funext y; exact unitRadialNormal_def y]
  exact ((contDiffAt_euclidNormR hx n).inv (euclidNormR_pos hx).ne').smul contDiffAt_id

private lemma grad3DC_euclidNormR {x : Vec3R} (hx : x ≠ 0) :
    grad3DC (fun y : Vec3R ↦ (euclidNormR y : ℂ)) x =
      realToComplexVec (unitRadialNormal x) := by
  ext i
  let pr (j : Fin 3) := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j
  have hc (j : Fin 3) : HasFDerivAt (fun y : Vec3R ↦ y j * y j) (x j • pr j + x j • pr j) x :=
    (pr j).hasFDerivAt.mul (pr j).hasFDerivAt
  have hnsq : HasFDerivAt normSqR (((x 0 • pr 0 + x 0 • pr 0) + (x 1 • pr 1 + x 1 • pr 1)) +
      (x 2 • pr 2 + x 2 • pr 2)) x := by
    rw [show normSqR = fun y : Vec3R ↦ (y 0 * y 0 + y 1 * y 1) + y 2 * y 2 by
      ext y; rw [normSqR_eq_sum_sq]; ring]
    exact ((hc 0).add (hc 1)).add (hc 2)
  have hsq : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt (normSqR x))) (normSqR x) :=
    Real.hasDerivAt_sqrt (normSqR_pos hx).ne'
  have hfd := hsq.comp_hasFDerivAt x hnsq
  change HasFDerivAt euclidNormR _ x at hfd
  have hr : (euclidNormR x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (euclidNormR_pos hx).ne'
  rw [grad3DC_apply, partialDerivC_def, TauCeti.fderiv_ofReal_comp_apply, hfd.fderiv,
    ← euclidNormR_def]
  fin_cases i <;>
    (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq, pr, add_apply, smul_apply,
        ContinuousLinearMap.proj_apply, stdBasisR_apply, unitRadialNormal_def,
        realToComplexVec_apply, Pi.smul_apply, smul_eq_mul, ↓reduceIte, one_div,
        _root_.mul_inv_rev, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_inv,
        Complex.ofReal_ofNat, Complex.ofReal_one, Complex.ofReal_zero]
     field_simp [hr]; ring)

/-- Radial chain rule for the gradient: $\nabla(f \circ \|\cdot\|_2)(\mathbf{x}) =
f'(\|\mathbf{x}\|_2) \hat{\mathbf{x}}$ for $\mathbf{x} \ne 0$. -/
theorem grad3DC_comp_euclidNormR {f : ℝ → ℂ} {x : Vec3R} (hx : x ≠ 0)
    (hf : DifferentiableAt ℝ f (euclidNormR x)) :
    grad3DC (fun y ↦ f (euclidNormR y)) x =
      deriv f (euclidNormR x) • realToComplexVec (unitRadialNormal x) := by
  have hen : DifferentiableAt ℝ euclidNormR x :=
    (contDiffAt_euclidNormR hx 1).differentiableAt one_ne_zero
  ext i
  have hi := congr_fun (grad3DC_euclidNormR hx) i
  rw [grad3DC_apply, partialDerivC_def, TauCeti.fderiv_ofReal_comp_apply] at hi
  rw [grad3DC_apply, partialDerivC_def, show (fun y ↦ f (euclidNormR y)) = f ∘ euclidNormR from rfl,
    fderiv_comp x hf hen, ContinuousLinearMap.comp_apply,
    ← fderiv_apply_one_eq_deriv]
  have hlin : fderiv ℝ f (euclidNormR x) (fderiv ℝ euclidNormR x (stdBasisR i)) =
      (fderiv ℝ euclidNormR x (stdBasisR i)) • fderiv ℝ f (euclidNormR x) 1 := by
    simp
  rw [hlin, Complex.real_smul, hi, fderiv_apply_one_eq_deriv]
  simp [smul_eq_mul, mul_comm]

/-- Radial-factor commutation for the orbital angular momentum operator:
$\mathbf{L}((f \circ \|\cdot\|_2)\, g)(\mathbf{x}) = f(\|\mathbf{x}\|_2) \mathbf{L}g(\mathbf{x})$
for $\mathbf{x} \ne 0$. -/
theorem orbitalAngMomOp_comp_euclidNormR_mul {f : ℝ → ℂ} {g : Vec3R → ℂ} {x : Vec3R}
    (hx : x ≠ 0) (hf : DifferentiableAt ℝ f (euclidNormR x)) (hg : DifferentiableAt ℝ g x) :
    orbitalAngMomOp (fun y ↦ f (euclidNormR y) * g y) x =
      f (euclidNormR x) • orbitalAngMomOp g x := by
  have hfe : DifferentiableAt ℝ (fun y ↦ f (euclidNormR y)) x :=
    hf.comp x ((contDiffAt_euclidNormR hx 1).differentiableAt one_ne_zero)
  have hgrad : grad3DC (fun y ↦ f (euclidNormR y) * g y) x =
      g x • grad3DC (fun y ↦ f (euclidNormR y)) x + f (euclidNormR x) • grad3DC g x := by
    ext i
    simp only [grad3DC_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      partialDerivC_smul_field hfe hg i]
    ring
  have hxu : realToComplexVec x = (euclidNormR x : ℂ) • realToComplexVec (unitRadialNormal x) := by
    rw [← realToComplexVec_smul, euclidNormR_smul_unitRadialNormal]
  rw [orbitalAngMomOp_def, hgrad, grad3DC_comp_euclidNormR hx hf, map_add, map_smul, map_smul,
    map_smul, hxu, smul_cross_left, cross_self, smul_zero, smul_zero, smul_zero, zero_add,
    ← hxu, orbitalAngMomOp_def, smul_comm]

/-- Action of the orbital angular momentum operator on $\mathbf{y} \mapsto \mathbf{e}_r(\mathbf{y})
\cdot \mathbf{v}$ for a constant vector $\mathbf{v} \in \mathbb{C}^3$ (`main.tex` lines 403–405):
$\mathbf{L}(\mathbf{e}_r \cdot \mathbf{v})(\mathbf{x}) =
-\mathrm{i}\, \mathbf{e}_r(\mathbf{x})^\times \mathbf{v}$ for $\mathbf{x} \ne 0$. -/
theorem orbitalAngMomOp_unitRadialNormal_dot (v : Vec3C) {x : Vec3R} (hx : x ≠ 0) :
    orbitalAngMomOp (fun y ↦ realToComplexVec (unitRadialNormal y) ⬝ᵥ v) x =
      (-Complex.I) • (crossProductMatrix ℂ (realToComplexVec (unitRadialNormal x)) *ᵥ v) := by
  have hfun : (fun y : Vec3R ↦ realToComplexVec (unitRadialNormal y) ⬝ᵥ v) =
      fun y ↦ ((euclidNormR y : ℂ))⁻¹ * (realToComplexVec y ⬝ᵥ v) := by
    ext y
    rw [unitRadialNormal_def, realToComplexVec_smul, smul_dotProduct, smul_eq_mul,
      Complex.ofReal_inv]
  have hr_ne : (euclidNormR x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (euclidNormR_pos hx).ne'
  have hinv : DifferentiableAt ℝ (fun s : ℝ ↦ ((s : ℂ))⁻¹) (euclidNormR x) :=
    ((hasDerivAt_inv hr_ne).comp_ofReal).differentiableAt
  have hcoord_diff (j : Fin 3) : DifferentiableAt ℝ (fun y : Vec3R ↦ (y j : ℂ)) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j).differentiableAt.ofReal_comp
  have hcoord_pd (j i : Fin 3) :
      partialDerivC i (fun y : Vec3R ↦ (y j : ℂ)) x = if i = j then 1 else 0 := by
    have hfd : HasFDerivAt (fun y : Vec3R ↦ y j)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j) x :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j).hasFDerivAt
    rw [partialDerivC_def, TauCeti.fderiv_ofReal_comp_apply, hfd.fderiv]
    rcases eq_or_ne i j with rfl | hij
    · simp [stdBasisR_apply]
    · simp [stdBasisR_apply, hij, hij.symm]
  have hlin_diff : DifferentiableAt ℝ (fun y : Vec3R ↦ realToComplexVec y ⬝ᵥ v) x := by
    rw [show (fun y : Vec3R ↦ realToComplexVec y ⬝ᵥ v) =
        fun y ↦ ((y 0 : ℂ) * v 0 + (y 1 : ℂ) * v 1) + (y 2 : ℂ) * v 2 by
      ext y; simp [dotProduct, Fin.sum_univ_three]]
    exact (((hcoord_diff 0).mul_const _).fun_add ((hcoord_diff 1).mul_const _)).fun_add
      ((hcoord_diff 2).mul_const _)
  have hgrad_lin : grad3DC (fun y : Vec3R ↦ realToComplexVec y ⬝ᵥ v) x = v := by
    ext i
    have hterm (j : Fin 3) : partialDerivC i (fun y : Vec3R ↦ v j * (y j : ℂ)) x =
        v j * (if i = j then 1 else 0) := by
      simpa [smul_eq_mul, hcoord_pd j i] using partialDerivC_smul_complex (v j) (hcoord_diff j) i
    rw [show (fun y : Vec3R ↦ realToComplexVec y ⬝ᵥ v) =
        fun y ↦ (v 0 * (y 0 : ℂ) + v 1 * (y 1 : ℂ)) + v 2 * (y 2 : ℂ) by
      ext y; simp [dotProduct, Fin.sum_univ_three, mul_comm],
      grad3DC_apply,
      partialDerivC_add (((hcoord_diff 0).const_mul _).fun_add ((hcoord_diff 1).const_mul _))
        ((hcoord_diff 2).const_mul _) i,
      partialDerivC_add ((hcoord_diff 0).const_mul _) ((hcoord_diff 1).const_mul _) i,
      hterm 0, hterm 1, hterm 2]
    fin_cases i <;> simp
  rw [hfun, orbitalAngMomOp_comp_euclidNormR_mul hx hinv hlin_diff, orbitalAngMomOp_def,
    hgrad_lin, crossProductMatrix_mulVec, unitRadialNormal_def, realToComplexVec_smul,
    Complex.ofReal_inv, smul_cross_left, smul_comm]

end CurlSeparation

/-! ### Section 2: Separated 3D Field Ansatz and Radial Derivative Reduction -/

section SeparatedFieldAnsatz

/-- Radial profile vector $\mathbf{E}^l(r) = E_r(r) \mathbf{e}_r(\theta, \varphi) +
E_\theta(r) \mathbf{e}_\theta(\theta, \varphi) + E_\varphi(r) \mathbf{e}_\varphi(\varphi)$
whose spherical components depend only on $r$ (`main.tex` lines 372–374). -/
noncomputable def radialSphericalVec (Er Eθ Eφ : ℝ → ℂ) (θ φ r : ℝ) : Vec3C :=
  Er r • realToComplexVec (colatUnitRadial θ φ) +
    Eθ r • realToComplexVec (colatUnitTheta θ φ) +
    Eφ r • realToComplexVec (colatUnitPhi φ)

/-- Unfolding equation for `radialSphericalVec`. -/
theorem radialSphericalVec_def (Er Eθ Eφ : ℝ → ℂ) (θ φ r : ℝ) :
    radialSphericalVec Er Eθ Eφ θ φ r =
      Er r • realToComplexVec (colatUnitRadial θ φ) +
        Eθ r • realToComplexVec (colatUnitTheta θ φ) +
        Eφ r • realToComplexVec (colatUnitPhi φ) := by rfl

/-- Three-dimensional separated electromagnetic vector field on $\mathbb{R}^3 \setminus \{0\}$
corresponding to $\mathbf{E}(\mathbf{r}) = F_{lm}(\theta, \varphi) \mathbf{E}^l(r)$
(Eq. (25), `main.tex` lines 365–374):
$(E_r(r) Y_{lm}(\mathbf{x})) \hat{\mathbf{x}} + E_\theta(r) \mathbf{X}_{lm}(\mathbf{x}) +
E_\varphi(r) (\hat{\mathbf{x}} \times \mathbf{X}_{lm}(\mathbf{x}))$. -/
noncomputable def separatedField3D (l : ℕ) (m : ℤ) (Er Eθ Eφ : ℝ → ℂ) (x : Vec3R) : Vec3C :=
  (Er (euclidNormR x) * scalarHarmonic3D l m x) • realToComplexVec (unitRadialNormal x) +
    Eθ (euclidNormR x) • vecHarmonic3D l m x +
    Eφ (euclidNormR x) • (realToComplexVec (unitRadialNormal x) ⨯₃ vecHarmonic3D l m x)

/-- Unfolding equation for `separatedField3D`. -/
theorem separatedField3D_def (l : ℕ) (m : ℤ) (Er Eθ Eφ : ℝ → ℂ) (x : Vec3R) :
    separatedField3D l m Er Eθ Eφ x =
      (Er (euclidNormR x) * scalarHarmonic3D l m x) • realToComplexVec (unitRadialNormal x) +
        Eθ (euclidNormR x) • vecHarmonic3D l m x +
        Eφ (euclidNormR x) •
          (realToComplexVec (unitRadialNormal x) ⨯₃ vecHarmonic3D l m x) := by rfl

/-- Differentiability of `fun y ↦ realToComplexVec (unitRadialNormal y)` away from `0`. -/
theorem differentiableAt_realToComplexVec_unitRadialNormal {x : Vec3R} (hx : x ≠ 0) :
    DifferentiableAt ℝ (fun y ↦ realToComplexVec (unitRadialNormal y)) x := by
  rw [differentiableAt_pi]; intro i
  have hu := (contDiffAt_unitRadialNormal_local hx 1).differentiableAt one_ne_zero
  exact (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).differentiableAt.comp x
    hu).ofReal_comp)

/-- Differentiability of the pointwise cross product of two differentiable 3D vector fields. -/
theorem differentiableAt_cross_vec3C {F G : Vec3R → Vec3C} {x : Vec3R}
    (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x) :
    DifferentiableAt ℝ (fun y ↦ F y ⨯₃ G y) x := by
  have hFi := differentiableAt_vec_comp hF
  have hGi := differentiableAt_vec_comp hG
  rw [differentiableAt_pi]; intro i
  fin_cases i <;> dsimp [cross_apply]
  · exact ((hFi 1).mul (hGi 2)).sub ((hFi 2).mul (hGi 1))
  · exact ((hFi 2).mul (hGi 0)).sub ((hFi 0).mul (hGi 2))
  · exact ((hFi 0).mul (hGi 1)).sub ((hFi 1).mul (hGi 0))

/-- Differentiability of `separatedField3D` at $\mathbf{x} \ne 0$ when the radial component
functions $E_r, E_\theta, E_\varphi$ are differentiable at $r = \|\mathbf{x}\|_2$. -/
theorem differentiableAt_separatedField3D (l : ℕ) (m : ℤ) {Er Eθ Eφ : ℝ → ℂ} {x : Vec3R}
    (hx : x ≠ 0) (hEr : DifferentiableAt ℝ Er (euclidNormR x))
    (hEθ : DifferentiableAt ℝ Eθ (euclidNormR x))
    (hEφ : DifferentiableAt ℝ Eφ (euclidNormR x)) :
    DifferentiableAt ℝ (separatedField3D l m Er Eθ Eφ) x := by
  have hen : DifferentiableAt ℝ euclidNormR x :=
    (contDiffAt_euclidNormR hx 1).differentiableAt one_ne_zero
  have hu := differentiableAt_realToComplexVec_unitRadialNormal hx
  have hY := differentiableAt_scalarHarmonic3D l m hx
  have hX := differentiableAt_vecHarmonic3D l m hx
  have h1 : DifferentiableAt ℝ
      (fun y ↦ (Er (euclidNormR y) * scalarHarmonic3D l m y) •
        realToComplexVec (unitRadialNormal y)) x :=
    ((hEr.comp x hen).mul hY).smul hu
  have h2 : DifferentiableAt ℝ (fun y ↦ Eθ (euclidNormR y) • vecHarmonic3D l m y) x :=
    (hEθ.comp x hen).smul hX
  have h3 : DifferentiableAt ℝ
      (fun y ↦ Eφ (euclidNormR y) •
        (realToComplexVec (unitRadialNormal y) ⨯₃ vecHarmonic3D l m y)) x :=
    (hEφ.comp x hen).smul (differentiableAt_cross_vec3C hu hX)
  exact (h1.add h2).add h3

/-- Smoothness ($C^n$) of `separatedField3D` at $\mathbf{x} \ne 0$ when $E_r, E_\theta, E_\varphi$
are $C^n$ at $r = \|\mathbf{x}\|_2$. -/
theorem contDiffAt_separatedField3D (l : ℕ) (m : ℤ) {Er Eθ Eφ : ℝ → ℂ} {x : Vec3R}
    {n : WithTop ℕ∞} (hx : x ≠ 0) (hEr : ContDiffAt ℝ n Er (euclidNormR x))
    (hEθ : ContDiffAt ℝ n Eθ (euclidNormR x)) (hEφ : ContDiffAt ℝ n Eφ (euclidNormR x)) :
    ContDiffAt ℝ n (separatedField3D l m Er Eθ Eφ) x := by
  have hen := contDiffAt_euclidNormR hx n
  have hu : ∀ j : Fin 3, ContDiffAt ℝ n (fun y ↦ (unitRadialNormal y j : ℂ)) x := fun j ↦
    Complex.ofRealCLM.contDiff.contDiffAt.comp x
      ((contDiffAt_pi.mp (contDiffAt_unitRadialNormal_local hx n)) j)
  have hY := contDiffAt_scalarHarmonic3D l m hx n
  have hX := contDiffAt_pi.mp (contDiffAt_vecHarmonic3D l m hx n)
  have hcr : ∀ j : Fin 3,
      ContDiffAt ℝ n (fun y ↦ (realToComplexVec (unitRadialNormal y) ⨯₃ vecHarmonic3D l m y) j)
        x := fun j ↦ by
    fin_cases j <;> dsimp [cross_apply, realToComplexVec_apply]
    · exact ((hu 1).mul (hX 2)).sub ((hu 2).mul (hX 1))
    · exact ((hu 2).mul (hX 0)).sub ((hu 0).mul (hX 2))
    · exact ((hu 0).mul (hX 1)).sub ((hu 1).mul (hX 0))
  rw [contDiffAt_pi]; intro i
  simp only [separatedField3D_def, Pi.add_apply, Pi.smul_apply, realToComplexVec_apply,
    smul_eq_mul]
  exact ((((hEr.comp x hen).mul hY).mul (hu i)).add ((hEθ.comp x hen).mul (hX i))).add
    ((hEφ.comp x hen).mul (hcr i))

/-- `separatedField3D` equals `electrodynamicHarmonic3D` acting on the spherical-component radial
vector `![Er (euclidNormR x), Eθ (euclidNormR x), Eφ (euclidNormR x)]`. -/
theorem separatedField3D_eq_electrodynamicHarmonic3D_mulVec (l : ℕ) (m : ℤ) (Er Eθ Eφ : ℝ → ℂ)
    (x : Vec3R) :
    separatedField3D l m Er Eθ Eφ x =
      electrodynamicHarmonic3D l m x *ᵥ
        ![Er (euclidNormR x), Eθ (euclidNormR x), Eφ (euclidNormR x)] := by
  rw [separatedField3D_def, electrodynamicHarmonic3D_mulVec]
  simp [smul_smul]

/-- Expressing `radialSphericalVec` as `sphericalFrameMat θ φ *ᵥ ![Er r, Eθ r, Eφ r]`. -/
theorem radialSphericalVec_eq_sphericalFrameMat_mulVec (Er Eθ Eφ : ℝ → ℂ) (θ φ r : ℝ) :
    radialSphericalVec Er Eθ Eφ θ φ r =
      sphericalFrameMat θ φ *ᵥ ![Er r, Eθ r, Eφ r] := by
  rw [sphericalFrameMat_mulVec, radialSphericalVec_def]
  simp

/-- Action of `electrodynamicHarmonic` on `radialSphericalVec`. -/
theorem electrodynamicHarmonic_mulVec_radialSphericalVec (l : ℕ) (m : ℤ) (Er Eθ Eφ : ℝ → ℂ)
    (θ φ r : ℝ) :
    electrodynamicHarmonic l m θ φ *ᵥ radialSphericalVec Er Eθ Eφ θ φ r =
      (Er r * scalarSphericalHarmonic l m θ φ) • realToComplexVec (colatUnitRadial θ φ) +
        Eθ r • vecSphericalHarmonic l m θ φ +
        Eφ r • (realToComplexVec (colatUnitRadial θ φ) ⨯₃ vecSphericalHarmonic l m θ φ) := by
  rw [radialSphericalVec_eq_sphericalFrameMat_mulVec, Matrix.mulVec_mulVec,
    ← electrodynamicHarmonicSpherical_def, electrodynamicHarmonicSpherical_mulVec]
  simp [smul_smul]

/-- Evaluation of `separatedField3D` at `sphericalPt r θ φ` ($r > 0$, $\theta \in (0, \pi)$)
matches the electrodynamic spherical harmonic ansatz
$\mathbf{E}(\mathbf{r}) = F_{lm}(\theta, \varphi) \mathbf{E}^l(r)$ (Eq. (25)). -/
theorem separatedField3D_sphericalPt (l : ℕ) (m : ℤ) (Er Eθ Eφ : ℝ → ℂ) {r θ : ℝ}
    (hr : 0 < r) (hθ : θ ∈ Set.Ioo 0 π) (φ : ℝ) :
    separatedField3D l m Er Eθ Eφ (sphericalPt r θ φ) =
      electrodynamicHarmonic l m θ φ *ᵥ radialSphericalVec Er Eθ Eφ θ φ r := by
  rw [separatedField3D_def, euclidNormR_sphericalPt hr.le, unitRadialNormal_sphericalPt hr,
    scalarHarmonic3D_sphericalPt l m hr (Set.Ioo_subset_Icc_self hθ),
    vecHarmonic3D_sphericalPt l m hr hθ, electrodynamicHarmonic_mulVec_radialSphericalVec]

/-- Spherical-component form of `separatedField3D_sphericalPt` via
`electrodynamicHarmonicSpherical`. -/
theorem separatedField3D_sphericalPt_spherical (l : ℕ) (m : ℤ) (Er Eθ Eφ : ℝ → ℂ) {r θ : ℝ}
    (hr : 0 < r) (hθ : θ ∈ Set.Ioo 0 π) (φ : ℝ) :
    separatedField3D l m Er Eθ Eφ (sphericalPt r θ φ) =
      electrodynamicHarmonicSpherical l m θ φ *ᵥ ![Er r, Eθ r, Eφ r] := by
  rw [separatedField3D_sphericalPt l m Er Eθ Eφ hr hθ φ,
    radialSphericalVec_eq_sphericalFrameMat_mulVec, Matrix.mulVec_mulVec,
    electrodynamicHarmonicSpherical_def]

private lemma vecHarmonic3D_smul_pos (l : ℕ) (m : ℤ) {s : ℝ} (hs : 0 < s) {x : Vec3R}
    (hx : x ≠ 0) :
    vecHarmonic3D l m (s • x) = vecHarmonic3D l m x := by
  have hscale : (fun y ↦ scalarHarmonic3D l m (s • y)) = scalarHarmonic3D l m := by
    ext y; exact scalarHarmonic3D_smul_pos l m hs y
  have hlin : HasFDerivAt (fun y : Vec3R ↦ s • y) (s • ContinuousLinearMap.id ℝ Vec3R) x := by
    simpa using (hasFDerivAt_id (𝕜 := ℝ) x).const_smul s
  have hYs : DifferentiableAt ℝ (scalarHarmonic3D l m) (s • x) :=
    differentiableAt_scalarHarmonic3D l m (smul_ne_zero hs.ne' hx)
  have hcomp := hYs.hasFDerivAt.comp x hlin
  change HasFDerivAt (fun y ↦ scalarHarmonic3D l m (s • y)) _ x at hcomp
  rw [hscale] at hcomp
  have hgrad : grad3DC (scalarHarmonic3D l m) x =
      (s : ℂ) • grad3DC (scalarHarmonic3D l m) (s • x) := by
    ext i
    rw [grad3DC_apply, partialDerivC_def, hcomp.fderiv, ContinuousLinearMap.comp_apply,
      smul_apply, ContinuousLinearMap.id_apply, map_smul,
      Complex.real_smul, Pi.smul_apply, grad3DC_apply, partialDerivC_def, smul_eq_mul]
  rw [vecHarmonic3D_def, vecHarmonic3D_def, orbitalAngMomOp_def, orbitalAngMomOp_def,
    realToComplexVec_smul, smul_cross_left, hgrad, map_smul]

private lemma hasDerivAt_radial_slice_local {f : Vec3R → ℂ} {u : Vec3R} {t : ℝ}
    (hf : DifferentiableAt ℝ f (t • u)) :
    HasDerivAt (fun s : ℝ ↦ f (s • u)) (realToComplexVec u ⬝ᵥ grad3DC f (t • u)) t := by
  have hline : HasDerivAt (fun s : ℝ ↦ s • u) u t := by
    simpa using (hasDerivAt_id' t).smul_const u
  refine (hf.hasFDerivAt.comp_hasDerivAt t hline).congr_deriv ?_
  have hu : u = ∑ i : Fin 3, u i • stdBasisR i := by
    ext j; fin_cases j <;> simp [stdBasisR_apply]
  conv_lhs => arg 2; rw [hu]
  rw [map_sum]
  simp [Complex.real_smul, dotProduct, Fin.sum_univ_three, grad3DC_apply, partialDerivC_def]

/-- Radial derivative of `separatedField3D` at $\mathbf{x} \ne 0$: differentiates only the radial
profile functions $E_r, E_\theta, E_\varphi$. -/
theorem radialDerivVec_separatedField3D (l : ℕ) (m : ℤ) {Er Eθ Eφ : ℝ → ℂ} {x : Vec3R}
    (hx : x ≠ 0) (hEr : DifferentiableAt ℝ Er (euclidNormR x))
    (hEθ : DifferentiableAt ℝ Eθ (euclidNormR x))
    (hEφ : DifferentiableAt ℝ Eφ (euclidNormR x)) :
    radialDerivVec (separatedField3D l m Er Eθ Eφ) x =
      (deriv Er (euclidNormR x) * scalarHarmonic3D l m x) •
          realToComplexVec (unitRadialNormal x) +
        deriv Eθ (euclidNormR x) • vecHarmonic3D l m x +
        deriv Eφ (euclidNormR x) •
          (realToComplexVec (unitRadialNormal x) ⨯₃ vecHarmonic3D l m x) := by
  set r := euclidNormR x
  set u := unitRadialNormal x
  have hr_pos : 0 < r := euclidNormR_pos hx
  have hru : r • u = x := euclidNormR_smul_unitRadialNormal x
  have hE_diff := differentiableAt_separatedField3D l m hx hEr hEθ hEφ
  ext k
  have hd1 : HasDerivAt (fun s : ℝ ↦ separatedField3D l m Er Eθ Eφ (s • u) k)
      (radialDerivVec (separatedField3D l m Er Eθ Eφ) x k) r := by
    have hcomp := differentiableAt_vec_comp hE_diff k
    rw [← hru] at hcomp
    simpa [radialDerivVec_apply, radialDerivOp_def, hru] using hasDerivAt_radial_slice_local hcomp
  have hev : (fun s : ℝ ↦ separatedField3D l m Er Eθ Eφ (s • u) k) =ᶠ[𝓝 r]
      fun s : ℝ ↦
        (Er s * scalarHarmonic3D l m x) * (u k : ℂ) +
          Eθ s * vecHarmonic3D l m x k +
          Eφ s * (realToComplexVec u ⨯₃ vecHarmonic3D l m x) k := by
    filter_upwards [Ioi_mem_nhds hr_pos] with s hs
    have hsu_x : s • u = (s / r) • x := by
      rw [← hru, smul_smul, div_mul_cancel₀ _ hr_pos.ne']
    have hsr_pos : 0 < s / r := div_pos hs hr_pos
    have hen_s : euclidNormR (s • u) = s := by
      rw [euclidNormR_smul_nonneg hs.le, euclidNormR_unitRadialNormal hx, mul_one]
    have hur_s : unitRadialNormal (s • u) = u := by
      rw [hsu_x, unitRadialNormal_smul_pos hsr_pos]
    have hY_s : scalarHarmonic3D l m (s • u) = scalarHarmonic3D l m x := by
      rw [hsu_x, scalarHarmonic3D_smul_pos l m hsr_pos]
    have hX_s : vecHarmonic3D l m (s • u) = vecHarmonic3D l m x := by
      rw [hsu_x, vecHarmonic3D_smul_pos l m hsr_pos hx]
    simp [separatedField3D_def, hen_s, hur_s, hY_s, hX_s]
  have hd2 : HasDerivAt
      (fun s : ℝ ↦
        (Er s * scalarHarmonic3D l m x) * (u k : ℂ) +
          Eθ s * vecHarmonic3D l m x k +
          Eφ s * (realToComplexVec u ⨯₃ vecHarmonic3D l m x) k)
      ((deriv Er r * scalarHarmonic3D l m x) * (u k : ℂ) +
        deriv Eθ r * vecHarmonic3D l m x k +
        deriv Eφ r * (realToComplexVec u ⨯₃ vecHarmonic3D l m x) k) r :=
    (((hEr.hasDerivAt.mul_const _).mul_const _).fun_add
      (hEθ.hasDerivAt.mul_const _)).fun_add (hEφ.hasDerivAt.mul_const _)
  simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
    hd1.unique (hd2.congr_of_eventuallyEq hev)

private lemma deriv_radialSphericalVec {Er Eθ Eφ : ℝ → ℂ} {r : ℝ} (θ φ : ℝ)
    (hEr : DifferentiableAt ℝ Er r) (hEθ : DifferentiableAt ℝ Eθ r)
    (hEφ : DifferentiableAt ℝ Eφ r) :
    deriv (radialSphericalVec Er Eθ Eφ θ φ) r =
      radialSphericalVec (deriv Er) (deriv Eθ) (deriv Eφ) θ φ r :=
  (((hEr.hasDerivAt.smul_const (realToComplexVec (colatUnitRadial θ φ))).fun_add
    (hEθ.hasDerivAt.smul_const (realToComplexVec (colatUnitTheta θ φ)))).fun_add
    (hEφ.hasDerivAt.smul_const (realToComplexVec (colatUnitPhi φ)))).deriv

/-- Radial orthogonality $\hat{\mathbf{x}} \cdot \mathbf{X}_{lm}(\mathbf{x}) = 0$ of the 3D
vector spherical harmonic. -/
theorem unitRadialNormal_dot_vecHarmonic3D (l : ℕ) (m : ℤ) (x : Vec3R) :
    realToComplexVec (unitRadialNormal x) ⬝ᵥ vecHarmonic3D l m x = 0 := by
  rw [unitRadialNormal_def, realToComplexVec_smul, vecHarmonic3D_def, smul_dotProduct,
    dotProduct_smul, dot_orbitalAngMomOp_eq_zero, smul_zero, smul_zero]

/-- Cross product $\hat{\mathbf{x}} \times \mathbf{E}(\mathbf{x})$ for `separatedField3D` at
$\mathbf{x} \ne 0$. -/
theorem cross_unitRadialNormal_separatedField3D (l : ℕ) (m : ℤ) (Er Eθ Eφ : ℝ → ℂ)
    {x : Vec3R} (hx : x ≠ 0) :
    realToComplexVec (unitRadialNormal x) ⨯₃ separatedField3D l m Er Eθ Eφ x =
      Eθ (euclidNormR x) • (realToComplexVec (unitRadialNormal x) ⨯₃ vecHarmonic3D l m x) -
        Eφ (euclidNormR x) • vecHarmonic3D l m x := by
  set u := realToComplexVec (unitRadialNormal x)
  have hu_unit : u ⬝ᵥ u = 1 := by
    rw [realToComplexVec_dotProduct, ← normSqR_def, normSqR_unitRadialNormal hx, Complex.ofReal_one]
  have hu_ortho : u ⬝ᵥ vecHarmonic3D l m x = 0 := unitRadialNormal_dot_vecHarmonic3D l m x
  rw [separatedField3D_def, map_add, map_add, map_smul, map_smul, map_smul, cross_self, smul_zero,
    zero_add, crossProduct_self_crossProduct_of_unit_of_ortho hu_unit hu_ortho, smul_neg,
    sub_eq_add_neg]

/-- First summand of the curl separation formula (`main.tex` line 388):
$\mathbf{e}_r^\times \partial_r (F_{lm} \mathbf{E}^l) = F_{lm} \mathbf{e}_r^\times
\partial_r \mathbf{E}^l$ at $\mathbf{r}(r, \theta, \varphi)$. -/
theorem cross_radialDerivVec_separatedField3D_sphericalPt (l : ℕ) (m : ℤ) {Er Eθ Eφ : ℝ → ℂ}
    {r θ : ℝ} (hr : 0 < r) (hθ : θ ∈ Set.Ioo 0 π) (φ : ℝ)
    (hEr : DifferentiableAt ℝ Er r) (hEθ : DifferentiableAt ℝ Eθ r)
    (hEφ : DifferentiableAt ℝ Eφ r) :
    crossProductMatrix ℂ (realToComplexVec (colatUnitRadial θ φ)) *ᵥ
        radialDerivVec (separatedField3D l m Er Eθ Eφ) (sphericalPt r θ φ) =
      electrodynamicHarmonic l m θ φ *ᵥ
        (crossProductMatrix ℂ (realToComplexVec (colatUnitRadial θ φ)) *ᵥ
          deriv (radialSphericalVec Er Eθ Eφ θ φ) r) := by
  have hx : sphericalPt r θ φ ≠ 0 := sphericalPt_ne_zero hr θ φ
  have hen : euclidNormR (sphericalPt r θ φ) = r := euclidNormR_sphericalPt hr.le θ φ
  rw [radialDerivVec_separatedField3D l m hx (by rwa [hen]) (by rwa [hen]) (by rwa [hen]), hen,
    unitRadialNormal_sphericalPt hr,
    scalarHarmonic3D_sphericalPt l m hr (Set.Ioo_subset_Icc_self hθ),
    vecHarmonic3D_sphericalPt l m hr hθ, deriv_radialSphericalVec θ φ hEr hEθ hEφ,
    crossProductMatrix_mulVec, crossProductMatrix_mulVec]
  set er := realToComplexVec (colatUnitRadial θ φ)
  have her_unit : er ⬝ᵥ er = 1 := by simp [er, realToComplexVec_dotProduct]
  have her_X : er ⬝ᵥ vecSphericalHarmonic l m θ φ = 0 :=
    colatUnitRadial_dot_vecSphericalHarmonic l m θ φ
  rw [map_add, map_add, map_smul, map_smul, map_smul, cross_self, smul_zero, zero_add,
    crossProduct_self_crossProduct_of_unit_of_ortho her_unit her_X, smul_neg]
  have hrhs : er ⨯₃ radialSphericalVec (deriv Er) (deriv Eθ) (deriv Eφ) θ φ r =
      radialSphericalVec 0 (fun s ↦ -deriv Eφ s) (deriv Eθ) θ φ r := by
    rw [radialSphericalVec_def, radialSphericalVec_def, map_add, map_add, map_smul, map_smul,
      map_smul, cross_self, smul_zero, zero_add, ← realToComplexVec_crossProduct,
      ← realToComplexVec_crossProduct, colatUnitRadial_cross_colatUnitTheta,
      colatUnitRadial_cross_colatUnitPhi, realToComplexVec_neg, smul_neg]
    simp; abel
  rw [hrhs, electrodynamicHarmonic_mulVec_radialSphericalVec]
  simp [neg_smul]; abel

end SeparatedFieldAnsatz

end Papers.arxiv_0803_4093
