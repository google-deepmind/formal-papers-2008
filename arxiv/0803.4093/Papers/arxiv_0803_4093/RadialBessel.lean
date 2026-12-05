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

public import PaperLib.Analysis.SpecialFunctions.SphericalBessel.Basic
public import Papers.arxiv_0803_4093.AngularMomentum

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Complex.RealDeriv

/-!
# Radial Spherical Bessel Equations and Tangential-Longitudinal Maxwell System

Formalizes the radial ordinary differential equations obtained after separating angular variables
in time-harmonic Maxwell equations: the negative-order spherical Bessel function
$j_{-l-1}(z) = (-1)^{l+1} y_l(z)$ and second-kind spherical Hankel function $h_l^{(2)}(z)$,
their Riccati companions and Wronskians, the scaled second-order radial Riccati-Bessel wave
equation, the radial Maxwell curl system (for radially inhomogeneous $\varepsilon(r), \mu(r)$ and
homogeneous media), elimination of the longitudinal field components $E_r^l, H_r^l$, the
tangential evolution matrix $M$, the transverse wave tensors $\eta, \zeta$, the longitudinal lift
operator $V^l(r)$, and the full radial Maxwell reconstruction theorem.

## Main declarations

* Negative-order spherical Bessel, second-kind Hankel, and Wronskians:
  `sphericalBesselNeg`, `sphericalBesselNeg_zero`, `sphericalBesselNeg_one`, `riccatiBesselNeg`,
  `riccatiHankel2`, `hasDerivAt_sphericalHankel2`, `deriv_sphericalHankel2`, `riccatiHankel2_eq`,
  `hasDerivAt_riccatiHankel2`, `deriv_riccatiHankel2`, `hasDerivAt_sphericalBesselNeg`,
  `deriv_sphericalBesselNeg`, `riccatiBesselNeg_eq`, `hasDerivAt_riccatiBesselNeg`,
  `deriv_riccatiBesselNeg`, `wronskian_sphericalBesselJ_neg`,
  `wronskian_sphericalBesselJ_neg_ne_zero`, `wronskian_sphericalHankel1_hankel2`,
  `wronskian_sphericalHankel1_hankel2_ne_zero`.
* Scaled radial Riccati-Bessel wave equation:
  `IsRadialRiccatiSolution`, `differentiableAt_sphericalBesselJ_scaled`,
  `isRadialRiccatiSolution_sphericalBesselJ`, `differentiableAt_sphericalBesselNeg_scaled`,
  `isRadialRiccatiSolution_sphericalBesselNeg`, `differentiableAt_sphericalHankel1_scaled`,
  `isRadialRiccatiSolution_sphericalHankel1`, `differentiableAt_sphericalHankel2_scaled`,
  `isRadialRiccatiSolution_sphericalHankel2`, `isRadialRiccatiSolution_linear_combination`.
* Radial Maxwell system and tangential evolution:
  `radialCurlOp`, `IsRadialMaxwellPair`, `radial_electric_comp_eq`, `radial_magnetic_comp_eq`,
  `tangentialCouplingA`, `tangentialEvolutionM`, `IsTangentialEvolution`,
  `deriv_mul_tangential_magnetic_eq`, `deriv_mul_tangential_electric_eq`,
  `isTangentialEvolution_of_isRadialMaxwellPair`, `phi_magnetic_comp_of_tangentialEvolution`,
  `phi_electric_comp_of_tangentialEvolution`, `phi_pair_of_tangentialEvolution`,
  `isRadialRiccatiSolution_theta_of_tangentialEvolution`.
* Transverse wave tensors $\eta, \zeta$, longitudinal lift $V^l$, and reconstruction:
  `etaTensor`, `zetaTensor`, `transverseWaveW`, `radial_dot_transverseWaveW`,
  `theta_dot_transverseWaveW`, `phi_dot_transverseWaveW`,
  `tangentialUnitProjector_transverseWaveW`, `longitudinalLiftV`, `longitudinalLiftV_eq`,
  `longitudinalLiftV_add`, `longitudinalLiftV_smul`, `tangentialUnitProjector_longitudinalLiftV`,
  `radialPartialWave`, `tangentialUnitProjector_radialPartialWave`,
  `reconstruction_longitudinalLiftV_transverseWaveW`, `reconstruction_sphericalBessel`,
  `reconstruction_sphericalHankel`.

## Source correspondence

* `main.tex` (`arXiv:0803.4093v1`, Sections 4 and 5):
  - Eq. (34): `radialCurlOp`, `IsRadialMaxwellPair`.
  - Eq. (35): `radial_electric_comp_eq`, `radial_magnetic_comp_eq`.
  - Eqs. (36), (37): `tangentialCouplingA`, `tangentialEvolutionM`,
    `IsTangentialEvolution`, `deriv_mul_tangential_magnetic_eq`,
    `deriv_mul_tangential_electric_eq`, `isTangentialEvolution_of_isRadialMaxwellPair`.
  - Eq. (38) and Bessel/Hankel basis: `IsRadialRiccatiSolution`,
    `sphericalBesselNeg`, `wronskian_sphericalBesselJ_neg`,
    `wronskian_sphericalHankel1_hankel2`, `isRadialRiccatiSolution_sphericalBesselJ`,
    `isRadialRiccatiSolution_sphericalBesselNeg`, `isRadialRiccatiSolution_sphericalHankel1`,
    `isRadialRiccatiSolution_sphericalHankel2`, `isRadialRiccatiSolution_linear_combination`,
    `isRadialRiccatiSolution_theta_of_tangentialEvolution`.
  - Eq. (40): `phi_magnetic_comp_of_tangentialEvolution`,
    `phi_electric_comp_of_tangentialEvolution`, `phi_pair_of_tangentialEvolution`,
    `phi_dot_transverseWaveW`.
  - Eqs. (41), (42), (43): `etaTensor`,
    `zetaTensor`, `transverseWaveW`, `theta_dot_transverseWaveW`, `longitudinalLiftV`,
    `radialPartialWave`, `reconstruction_longitudinalLiftV_transverseWaveW`,
    `reconstruction_sphericalBessel`, `reconstruction_sphericalHankel`.

## Formalization Notes

None in Sections 4 and 5.
-/

public section

namespace Papers.arxiv_0803_4093

open Complex Electromagnetism Filter Geometry.Sphere Matrix TauCeti
open scoped Matrix Real Topology

/-! ### Section 1: Spherical Bessel $j_{-l-1}$, Hankel $h_l^{(2)}$, Wronskians, and Riccati ODE -/

section SphericalBesselAndRiccati

/-- Negative-order spherical Bessel function $j_{-l-1}(z) = (-1)^{l+1} y_l(z)$ on $\mathbb{C}$. -/
noncomputable def sphericalBesselNeg (l : ℕ) (z : ℂ) : ℂ :=
  (-1 : ℂ) ^ (l + 1) * Complex.sphericalBesselY l z

theorem sphericalBesselNeg_def (l : ℕ) (z : ℂ) :
    sphericalBesselNeg l z = (-1 : ℂ) ^ (l + 1) * Complex.sphericalBesselY l z := by rfl

/-- Closed form $j_{-1}(z) = \frac{\cos z}{z}$ on $\mathbb{C}$. -/
theorem sphericalBesselNeg_zero (z : ℂ) : sphericalBesselNeg 0 z = Complex.cos z / z := by
  rw [sphericalBesselNeg_def, Complex.sphericalBesselY_zero]; ring

/-- Closed form $j_{-2}(z) = -\frac{\cos z}{z^2} - \frac{\sin z}{z}$ on $\mathbb{C}$. -/
theorem sphericalBesselNeg_one (z : ℂ) :
    sphericalBesselNeg 1 z = -Complex.cos z / z ^ 2 - Complex.sin z / z := by
  rw [sphericalBesselNeg_def, Complex.sphericalBesselY_one]; ring

/-- Riccati companion $z \mapsto j_{-l-1}(z) + z j_{-l-1}'(z)$ of `sphericalBesselNeg`. -/
noncomputable def riccatiBesselNeg (l : ℕ) (z : ℂ) : ℂ :=
  sphericalBesselNeg l z + z * deriv (sphericalBesselNeg l) z

theorem riccatiBesselNeg_def (l : ℕ) (z : ℂ) :
    riccatiBesselNeg l z = sphericalBesselNeg l z + z * deriv (sphericalBesselNeg l) z := by rfl

/-- Riccati-Hankel function of the second kind $h_l^{(2)}(z) + z (h_l^{(2)})'(z)$. -/
noncomputable def riccatiHankel2 (l : ℕ) (z : ℂ) : ℂ :=
  Complex.sphericalHankel2 l z + z * deriv (Complex.sphericalHankel2 l) z

theorem riccatiHankel2_def (l : ℕ) (z : ℂ) :
    riccatiHankel2 l z =
      Complex.sphericalHankel2 l z + z * deriv (Complex.sphericalHankel2 l) z := by rfl

/-- Lowering derivative formula $(h_l^{(2)})'(z) = \frac{l}{z} h_l^{(2)}(z) - h_{l+1}^{(2)}(z)$
for $z \ne 0$. -/
theorem hasDerivAt_sphericalHankel2 (l : ℕ) {z : ℂ} (hz : z ≠ 0) :
    HasDerivAt (Complex.sphericalHankel2 l)
      ((l : ℂ) / z * Complex.sphericalHankel2 l z - Complex.sphericalHankel2 (l + 1) z) z :=
  (((Complex.hasDerivAt_sphericalBesselJ l hz).fun_sub
      ((Complex.hasDerivAt_sphericalBesselY l hz).const_mul Complex.I)).congr_of_eventuallyEq
      (Eventually.of_forall fun w ↦ Complex.sphericalHankel2_def l w)).congr_deriv
    (by rw [Complex.sphericalHankel2_def, Complex.sphericalHankel2_def]; ring)

/-- Derivative formula for `Complex.sphericalHankel2` at $z \ne 0$. -/
theorem deriv_sphericalHankel2 (l : ℕ) {z : ℂ} (hz : z ≠ 0) :
    deriv (Complex.sphericalHankel2 l) z =
      (l : ℂ) / z * Complex.sphericalHankel2 l z - Complex.sphericalHankel2 (l + 1) z :=
  (hasDerivAt_sphericalHankel2 l hz).deriv

/-- Algebraic Riccati identity $h_l^{(2)}(z) + z (h_l^{(2)})'(z) = (l + 1) h_l^{(2)}(z) -
z h_{l+1}^{(2)}(z)$ for $z \ne 0$. -/
theorem riccatiHankel2_eq (l : ℕ) {z : ℂ} (hz : z ≠ 0) :
    riccatiHankel2 l z =
      ((l : ℂ) + 1) * Complex.sphericalHankel2 l z - z * Complex.sphericalHankel2 (l + 1) z := by
  rw [riccatiHankel2_def, deriv_sphericalHankel2 l hz]; field_simp [hz]; ring

private lemma riccatiHankel2_eq_sub_mul_I (l : ℕ) {z : ℂ} (hz : z ≠ 0) :
    riccatiHankel2 l z = Complex.riccatiBesselJ l z - Complex.I * Complex.riccatiBesselY l z := by
  rw [riccatiHankel2_eq l hz, Complex.riccatiBesselJ_eq l z, Complex.riccatiBesselY_eq l hz,
    Complex.sphericalHankel2_def, Complex.sphericalHankel2_def]; ring

/-- First-order spherical Bessel ODE for `riccatiHankel2` at $z \ne 0$. -/
theorem hasDerivAt_riccatiHankel2 (l : ℕ) {z : ℂ} (hz : z ≠ 0) :
    HasDerivAt (riccatiHankel2 l)
      (((l : ℂ) * ((l : ℂ) + 1) / z - z) * Complex.sphericalHankel2 l z) z :=
  (((Complex.hasDerivAt_riccatiBesselJ l hz).fun_sub
      ((Complex.hasDerivAt_riccatiBesselY l hz).const_mul Complex.I)).congr_of_eventuallyEq
      (by filter_upwards [eventually_ne_nhds hz] with w hw using
        riccatiHankel2_eq_sub_mul_I l hw)).congr_deriv (by rw [Complex.sphericalHankel2_def]; ring)

/-- Derivative formula for `riccatiHankel2` at $z \ne 0$. -/
theorem deriv_riccatiHankel2 (l : ℕ) {z : ℂ} (hz : z ≠ 0) :
    deriv (riccatiHankel2 l) z =
      ((l : ℂ) * ((l : ℂ) + 1) / z - z) * Complex.sphericalHankel2 l z :=
  (hasDerivAt_riccatiHankel2 l hz).deriv

/-- Derivative formula $j_{-l-1}'(z) = \frac{l}{z} j_{-l-1}(z) + j_{-l-2}(z)$ for $z \ne 0$. -/
theorem hasDerivAt_sphericalBesselNeg (l : ℕ) {z : ℂ} (hz : z ≠ 0) :
    HasDerivAt (sphericalBesselNeg l)
      ((l : ℂ) / z * sphericalBesselNeg l z + sphericalBesselNeg (l + 1) z) z :=
  (((Complex.hasDerivAt_sphericalBesselY l hz).const_mul ((-1 : ℂ) ^ (l + 1))).congr_of_eventuallyEq
      (Eventually.of_forall fun w ↦ sphericalBesselNeg_def l w)).congr_deriv
    (by rw [sphericalBesselNeg_def, sphericalBesselNeg_def, pow_succ (-1 : ℂ) (l + 1)]; ring)

/-- Derivative formula for `sphericalBesselNeg` at $z \ne 0$. -/
theorem deriv_sphericalBesselNeg (l : ℕ) {z : ℂ} (hz : z ≠ 0) :
    deriv (sphericalBesselNeg l) z =
      (l : ℂ) / z * sphericalBesselNeg l z + sphericalBesselNeg (l + 1) z :=
  (hasDerivAt_sphericalBesselNeg l hz).deriv

/-- Algebraic Riccati identity $j_{-l-1}(z) + z j_{-l-1}'(z) = (l + 1) j_{-l-1}(z) +
z j_{-l-2}(z)$ for $z \ne 0$. -/
theorem riccatiBesselNeg_eq (l : ℕ) {z : ℂ} (hz : z ≠ 0) :
    riccatiBesselNeg l z =
      ((l : ℂ) + 1) * sphericalBesselNeg l z + z * sphericalBesselNeg (l + 1) z := by
  rw [riccatiBesselNeg_def, deriv_sphericalBesselNeg l hz]; field_simp [hz]; ring

private lemma riccatiBesselNeg_eq_mul_riccatiBesselY (l : ℕ) {z : ℂ} (hz : z ≠ 0) :
    riccatiBesselNeg l z = (-1 : ℂ) ^ (l + 1) * Complex.riccatiBesselY l z := by
  rw [riccatiBesselNeg_eq l hz, Complex.riccatiBesselY_eq l hz, sphericalBesselNeg_def,
    sphericalBesselNeg_def, pow_succ (-1 : ℂ) (l + 1)]; ring

/-- First-order spherical Bessel ODE for `riccatiBesselNeg` at $z \ne 0$. -/
theorem hasDerivAt_riccatiBesselNeg (l : ℕ) {z : ℂ} (hz : z ≠ 0) :
    HasDerivAt (riccatiBesselNeg l)
      (((l : ℂ) * ((l : ℂ) + 1) / z - z) * sphericalBesselNeg l z) z :=
  (((Complex.hasDerivAt_riccatiBesselY l hz).const_mul ((-1 : ℂ) ^ (l + 1))).congr_of_eventuallyEq
      (by filter_upwards [eventually_ne_nhds hz] with w hw using
        riccatiBesselNeg_eq_mul_riccatiBesselY l hw)).congr_deriv
    (by rw [sphericalBesselNeg_def]; ring)

/-- Derivative formula for `riccatiBesselNeg` at $z \ne 0$. -/
theorem deriv_riccatiBesselNeg (l : ℕ) {z : ℂ} (hz : z ≠ 0) :
    deriv (riccatiBesselNeg l) z =
      ((l : ℂ) * ((l : ℂ) + 1) / z - z) * sphericalBesselNeg l z :=
  (hasDerivAt_riccatiBesselNeg l hz).deriv

private lemma wronskian_sphericalBesselJ_Y (l : ℕ) {z : ℂ} (hz : z ≠ 0) :
    Complex.sphericalBesselJ l z * deriv (Complex.sphericalBesselY l) z -
      Complex.sphericalBesselY l z * deriv (Complex.sphericalBesselJ l) z = 1 / z ^ 2 := by
  have hw := Complex.sphericalWronskian_eq l hz
  rw [Complex.sphericalWronskian_def, Complex.deriv_sphericalHankel1 l hz,
    Complex.deriv_sphericalBesselJ l hz, Complex.sphericalHankel1_def,
    Complex.sphericalHankel1_def] at hw
  rw [Complex.deriv_sphericalBesselJ l hz, Complex.deriv_sphericalBesselY l hz]
  apply mul_left_cancel₀ Complex.I_ne_zero
  rw [div_eq_mul_inv] at hw ⊢; linear_combination hw

/-- Wronskian $W(j_l, j_{-l-1})(z) = \frac{(-1)^{l+1}}{z^2}$ for $z \ne 0$. -/
theorem wronskian_sphericalBesselJ_neg (l : ℕ) {z : ℂ} (hz : z ≠ 0) :
    Complex.sphericalBesselJ l z * deriv (sphericalBesselNeg l) z -
      sphericalBesselNeg l z * deriv (Complex.sphericalBesselJ l) z =
      (-1 : ℂ) ^ (l + 1) / z ^ 2 := by
  have hy := wronskian_sphericalBesselJ_Y l hz
  rw [deriv_sphericalBesselNeg l hz, sphericalBesselNeg_def, sphericalBesselNeg_def,
    pow_succ (-1 : ℂ) (l + 1)]
  rw [Complex.deriv_sphericalBesselY l hz] at hy
  rw [div_eq_mul_inv] at hy ⊢; linear_combination (-1 : ℂ) ^ (l + 1) * hy

/-- Nonvanishing of the Wronskian $W(j_l, j_{-l-1})(z)$ for $z \ne 0$. -/
theorem wronskian_sphericalBesselJ_neg_ne_zero (l : ℕ) {z : ℂ} (hz : z ≠ 0) :
    Complex.sphericalBesselJ l z * deriv (sphericalBesselNeg l) z -
      sphericalBesselNeg l z * deriv (Complex.sphericalBesselJ l) z ≠ 0 := by
  rw [wronskian_sphericalBesselJ_neg l hz]
  exact div_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero 2 hz)

/-- Wronskian $W(h_l^{(1)}, h_l^{(2)})(z) = -\frac{2\mathrm{i}}{z^2}$ for $z \ne 0$. -/
theorem wronskian_sphericalHankel1_hankel2 (l : ℕ) {z : ℂ} (hz : z ≠ 0) :
    Complex.sphericalHankel1 l z * deriv (Complex.sphericalHankel2 l) z -
      Complex.sphericalHankel2 l z * deriv (Complex.sphericalHankel1 l) z =
      -2 * Complex.I / z ^ 2 := by
  have hy := wronskian_sphericalBesselJ_Y l hz
  rw [deriv_sphericalHankel2 l hz, Complex.deriv_sphericalHankel1 l hz,
    Complex.sphericalHankel1_def, Complex.sphericalHankel1_def,
    Complex.sphericalHankel2_def, Complex.sphericalHankel2_def]
  rw [Complex.deriv_sphericalBesselJ l hz, Complex.deriv_sphericalBesselY l hz] at hy
  rw [div_eq_mul_inv] at hy ⊢; linear_combination -2 * Complex.I * hy

/-- Nonvanishing of the Wronskian $W(h_l^{(1)}, h_l^{(2)})(z)$ for $z \ne 0$. -/
theorem wronskian_sphericalHankel1_hankel2_ne_zero (l : ℕ) {z : ℂ} (hz : z ≠ 0) :
    Complex.sphericalHankel1 l z * deriv (Complex.sphericalHankel2 l) z -
      Complex.sphericalHankel2 l z * deriv (Complex.sphericalHankel1 l) z ≠ 0 := by
  rw [wronskian_sphericalHankel1_hankel2 l hz]
  exact div_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) (pow_ne_zero 2 hz)

/-- Scaled second-order radial Riccati-Bessel wave equation
$\frac{\mathrm{d}^2 (r f(r))}{\mathrm{d}r^2} +
\left(k^2 \varepsilon \mu - \frac{l(l+1)}{r^2}\right) (r f(r)) = 0$ at radius $r \in \mathbb{R}$. -/
def IsRadialRiccatiSolution (l : ℕ) (k ε μ : ℂ) (f : ℝ → ℂ) (r : ℝ) : Prop :=
  deriv (fun t : ℝ ↦ deriv (fun s : ℝ ↦ (s : ℂ) * f s) t) r +
    (k ^ 2 * ε * μ - ((l : ℂ) * ((l : ℂ) + 1)) / (r : ℂ) ^ 2) * ((r : ℂ) * f r) = 0

theorem isRadialRiccatiSolution_def (l : ℕ) (k ε μ : ℂ) (f : ℝ → ℂ) (r : ℝ) :
    IsRadialRiccatiSolution l k ε μ f r =
      (deriv (fun t : ℝ ↦ deriv (fun s : ℝ ↦ (s : ℂ) * f s) t) r +
        (k ^ 2 * ε * μ - ((l : ℂ) * ((l : ℂ) + 1)) / (r : ℂ) ^ 2) * ((r : ℂ) * f r) = 0) :=
  by rfl

@[simp]
theorem isRadialRiccatiSolution_iff (l : ℕ) (k ε μ : ℂ) (f : ℝ → ℂ) (r : ℝ) :
    IsRadialRiccatiSolution l k ε μ f r ↔
      deriv (fun t : ℝ ↦ deriv (fun s : ℝ ↦ (s : ℂ) * f s) t) r +
        (k ^ 2 * ε * μ - ((l : ℂ) * ((l : ℂ) + 1)) / (r : ℂ) ^ 2) * ((r : ℂ) * f r) = 0 :=
  by rfl

private lemma hasDerivAt_comp_mul_ofReal {H : ℂ → ℂ} {H' α : ℂ} {t : ℝ}
    (hH : HasDerivAt H H' (α * (t : ℂ))) :
    HasDerivAt (fun s : ℝ ↦ H (α * (s : ℂ))) (H' * α) t :=
  (hH.comp (t : ℂ) (((hasDerivAt_id' (t : ℂ)).const_mul α).congr_deriv (mul_one α))).comp_ofReal

private lemma scaled_riccati_master (l : ℕ) {g R : ℂ → ℂ}
    (hg : ∀ {z : ℂ}, z ≠ 0 → ∃ g', HasDerivAt g g' z ∧ g z + z * g' = R z)
    (hR : ∀ {z : ℂ}, z ≠ 0 → HasDerivAt R (((l : ℂ) * ((l : ℂ) + 1) / z - z) * g z) z)
    {n k ε μ : ℂ} (hn : n ^ 2 = ε * μ) (hnk : n * k ≠ 0) {r : ℝ} (hr : r ≠ 0) :
    DifferentiableAt ℝ (fun s : ℝ ↦ g (n * k * (s : ℂ))) r ∧
      DifferentiableAt ℝ (deriv fun s : ℝ ↦ (s : ℂ) * g (n * k * (s : ℂ))) r ∧
      IsRadialRiccatiSolution l k ε μ (fun s : ℝ ↦ g (n * k * (s : ℂ))) r := by
  have hn0 : n ≠ 0 := left_ne_zero_of_mul hnk
  have hk0 : k ≠ 0 := right_ne_zero_of_mul hnk
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  have hαr : n * k * (r : ℂ) ≠ 0 := mul_ne_zero hnk hrC
  obtain ⟨g', hg_r, _⟩ := hg hαr
  have hev : (deriv fun s : ℝ ↦ (s : ℂ) * g (n * k * (s : ℂ))) =ᶠ[𝓝 r]
      fun t : ℝ ↦ R (n * k * (t : ℂ)) := by
    filter_upwards [eventually_ne_nhds hr] with t ht
    obtain ⟨gt', hgt, hRt⟩ := hg (mul_ne_zero hnk (Complex.ofReal_ne_zero.mpr ht))
    have hmul : HasDerivAt (fun w : ℂ ↦ w * g w) (R (n * k * (t : ℂ))) (n * k * (t : ℂ)) :=
      ((hasDerivAt_id' (n * k * (t : ℂ))).mul hgt).congr_deriv (by rw [one_mul, hRt])
    have hsc := (hasDerivAt_comp_mul_ofReal hmul).const_mul (n * k)⁻¹
    have hcongr : (fun s : ℝ ↦ (n * k)⁻¹ * ((n * k * (s : ℂ)) * g (n * k * (s : ℂ)))) =
        fun s : ℝ ↦ (s : ℂ) * g (n * k * (s : ℂ)) := by ext s; field_simp [hn0, hk0]
    rw [← hcongr]; exact (hsc.congr_deriv (by field_simp [hn0, hk0])).deriv
  have hR_d := hasDerivAt_comp_mul_ofReal (hR hαr)
  refine ⟨(hasDerivAt_comp_mul_ofReal hg_r).differentiableAt,
    hR_d.differentiableAt.congr_of_eventuallyEq hev, ?_⟩
  rw [isRadialRiccatiSolution_iff, hev.deriv_eq, hR_d.deriv, mul_assoc (k ^ 2) ε μ, ← hn]
  field_simp [hn0, hk0, hrC]; ring

/-- Differentiability of $s \mapsto j_l(n k s)$ and $(s j_l(n k s))'$ at $r \ne 0$. -/
theorem differentiableAt_sphericalBesselJ_scaled (l : ℕ) {n k : ℂ} (hnk : n * k ≠ 0)
    {r : ℝ} (hr : r ≠ 0) :
    DifferentiableAt ℝ (fun s : ℝ ↦ Complex.sphericalBesselJ l (n * k * (s : ℂ))) r ∧
      DifferentiableAt ℝ
        (deriv fun s : ℝ ↦ (s : ℂ) * Complex.sphericalBesselJ l (n * k * (s : ℂ))) r := by
  have h := scaled_riccati_master l (R := Complex.riccatiBesselJ l)
    (fun hz ↦ ⟨_, Complex.hasDerivAt_sphericalBesselJ l hz,
      by rw [Complex.riccatiBesselJ_def, Complex.deriv_sphericalBesselJ l hz]⟩)
    (fun hz ↦ Complex.hasDerivAt_riccatiBesselJ l hz) (ε := n ^ 2) (μ := 1) (by ring) hnk hr
  exact ⟨h.1, h.2.1⟩

/-- $s \mapsto j_l(n k s)$ solves `IsRadialRiccatiSolution` when $n^2 = \varepsilon \mu$,
$n k \ne 0$, and $r \ne 0$. -/
theorem isRadialRiccatiSolution_sphericalBesselJ (l : ℕ) {n k ε μ : ℂ}
    (hn : n ^ 2 = ε * μ) (hnk : n * k ≠ 0) {r : ℝ} (hr : r ≠ 0) :
    IsRadialRiccatiSolution l k ε μ
      (fun s : ℝ ↦ Complex.sphericalBesselJ l (n * k * (s : ℂ))) r :=
  (scaled_riccati_master l
    (fun hz ↦ ⟨_, Complex.hasDerivAt_sphericalBesselJ l hz,
      by rw [Complex.riccatiBesselJ_def, Complex.deriv_sphericalBesselJ l hz]⟩)
    (fun hz ↦ Complex.hasDerivAt_riccatiBesselJ l hz) hn hnk hr).2.2

/-- Differentiability of $s \mapsto j_{-l-1}(n k s)$ and $(s j_{-l-1}(n k s))'$ at $r \ne 0$. -/
theorem differentiableAt_sphericalBesselNeg_scaled (l : ℕ) {n k : ℂ} (hnk : n * k ≠ 0)
    {r : ℝ} (hr : r ≠ 0) :
    DifferentiableAt ℝ (fun s : ℝ ↦ sphericalBesselNeg l (n * k * (s : ℂ))) r ∧
      DifferentiableAt ℝ
        (deriv fun s : ℝ ↦ (s : ℂ) * sphericalBesselNeg l (n * k * (s : ℂ))) r := by
  have h := scaled_riccati_master l (R := riccatiBesselNeg l)
    (fun hz ↦ ⟨_, hasDerivAt_sphericalBesselNeg l hz,
      by rw [riccatiBesselNeg_def, deriv_sphericalBesselNeg l hz]⟩)
    (fun hz ↦ hasDerivAt_riccatiBesselNeg l hz) (ε := n ^ 2) (μ := 1) (by ring) hnk hr
  exact ⟨h.1, h.2.1⟩

/-- $s \mapsto j_{-l-1}(n k s)$ solves `IsRadialRiccatiSolution` when $n^2 = \varepsilon \mu$,
$n k \ne 0$, and $r \ne 0$. -/
theorem isRadialRiccatiSolution_sphericalBesselNeg (l : ℕ) {n k ε μ : ℂ}
    (hn : n ^ 2 = ε * μ) (hnk : n * k ≠ 0) {r : ℝ} (hr : r ≠ 0) :
    IsRadialRiccatiSolution l k ε μ
      (fun s : ℝ ↦ sphericalBesselNeg l (n * k * (s : ℂ))) r :=
  (scaled_riccati_master l
    (fun hz ↦ ⟨_, hasDerivAt_sphericalBesselNeg l hz,
      by rw [riccatiBesselNeg_def, deriv_sphericalBesselNeg l hz]⟩)
    (fun hz ↦ hasDerivAt_riccatiBesselNeg l hz) hn hnk hr).2.2

/-- Differentiability of $s \mapsto h_l^{(1)}(n k s)$ and $(s h_l^{(1)}(n k s))'$ at $r \ne 0$. -/
theorem differentiableAt_sphericalHankel1_scaled (l : ℕ) {n k : ℂ} (hnk : n * k ≠ 0)
    {r : ℝ} (hr : r ≠ 0) :
    DifferentiableAt ℝ (fun s : ℝ ↦ Complex.sphericalHankel1 l (n * k * (s : ℂ))) r ∧
      DifferentiableAt ℝ
        (deriv fun s : ℝ ↦ (s : ℂ) * Complex.sphericalHankel1 l (n * k * (s : ℂ))) r := by
  have h := scaled_riccati_master l (R := Complex.riccatiHankel1 l)
    (fun hz ↦ ⟨_, Complex.hasDerivAt_sphericalHankel1 l hz,
      by rw [Complex.riccatiHankel1_def, Complex.deriv_sphericalHankel1 l hz]⟩)
    (fun hz ↦ Complex.hasDerivAt_riccatiHankel1 l hz) (ε := n ^ 2) (μ := 1) (by ring) hnk hr
  exact ⟨h.1, h.2.1⟩

/-- $s \mapsto h_l^{(1)}(n k s)$ solves `IsRadialRiccatiSolution` when $n^2 = \varepsilon \mu$,
$n k \ne 0$, and $r \ne 0$. -/
theorem isRadialRiccatiSolution_sphericalHankel1 (l : ℕ) {n k ε μ : ℂ}
    (hn : n ^ 2 = ε * μ) (hnk : n * k ≠ 0) {r : ℝ} (hr : r ≠ 0) :
    IsRadialRiccatiSolution l k ε μ
      (fun s : ℝ ↦ Complex.sphericalHankel1 l (n * k * (s : ℂ))) r :=
  (scaled_riccati_master l
    (fun hz ↦ ⟨_, Complex.hasDerivAt_sphericalHankel1 l hz,
      by rw [Complex.riccatiHankel1_def, Complex.deriv_sphericalHankel1 l hz]⟩)
    (fun hz ↦ Complex.hasDerivAt_riccatiHankel1 l hz) hn hnk hr).2.2

/-- Differentiability of $s \mapsto h_l^{(2)}(n k s)$ and $(s h_l^{(2)}(n k s))'$ at $r \ne 0$. -/
theorem differentiableAt_sphericalHankel2_scaled (l : ℕ) {n k : ℂ} (hnk : n * k ≠ 0)
    {r : ℝ} (hr : r ≠ 0) :
    DifferentiableAt ℝ (fun s : ℝ ↦ Complex.sphericalHankel2 l (n * k * (s : ℂ))) r ∧
      DifferentiableAt ℝ
        (deriv fun s : ℝ ↦ (s : ℂ) * Complex.sphericalHankel2 l (n * k * (s : ℂ))) r := by
  have h := scaled_riccati_master l (R := riccatiHankel2 l)
    (fun hz ↦ ⟨_, hasDerivAt_sphericalHankel2 l hz,
      by rw [riccatiHankel2_def, deriv_sphericalHankel2 l hz]⟩)
    (fun hz ↦ hasDerivAt_riccatiHankel2 l hz) (ε := n ^ 2) (μ := 1) (by ring) hnk hr
  exact ⟨h.1, h.2.1⟩

/-- $s \mapsto h_l^{(2)}(n k s)$ solves `IsRadialRiccatiSolution` when $n^2 = \varepsilon \mu$,
$n k \ne 0$, and $r \ne 0$. -/
theorem isRadialRiccatiSolution_sphericalHankel2 (l : ℕ) {n k ε μ : ℂ}
    (hn : n ^ 2 = ε * μ) (hnk : n * k ≠ 0) {r : ℝ} (hr : r ≠ 0) :
    IsRadialRiccatiSolution l k ε μ
      (fun s : ℝ ↦ Complex.sphericalHankel2 l (n * k * (s : ℂ))) r :=
  (scaled_riccati_master l
    (fun hz ↦ ⟨_, hasDerivAt_sphericalHankel2 l hz,
      by rw [riccatiHankel2_def, deriv_sphericalHankel2 l hz]⟩)
    (fun hz ↦ hasDerivAt_riccatiHankel2 l hz) hn hnk hr).2.2

/-- Superposition principle for `IsRadialRiccatiSolution`: any $\mathbb{C}$-linear combination
$c_1 f_1 + c_2 f_2$ of radial solutions is differentiable and solves `IsRadialRiccatiSolution`. -/
theorem isRadialRiccatiSolution_linear_combination (l : ℕ) {k ε μ : ℂ} (c₁ c₂ : ℂ)
    {f₁ f₂ : ℝ → ℂ} {r : ℝ}
    (hf₁_nhds : ∀ᶠ s in 𝓝 r, DifferentiableAt ℝ f₁ s)
    (hf₂_nhds : ∀ᶠ s in 𝓝 r, DifferentiableAt ℝ f₂ s)
    (hd₁ : DifferentiableAt ℝ (deriv fun s : ℝ ↦ (s : ℂ) * f₁ s) r)
    (hd₂ : DifferentiableAt ℝ (deriv fun s : ℝ ↦ (s : ℂ) * f₂ s) r)
    (hsol₁ : IsRadialRiccatiSolution l k ε μ f₁ r)
    (hsol₂ : IsRadialRiccatiSolution l k ε μ f₂ r) :
    DifferentiableAt ℝ (fun s : ℝ ↦ c₁ * f₁ s + c₂ * f₂ s) r ∧
      IsRadialRiccatiSolution l k ε μ (fun s : ℝ ↦ c₁ * f₁ s + c₂ * f₂ s) r := by
  refine ⟨(hf₁_nhds.self_of_nhds.const_mul c₁).add (hf₂_nhds.self_of_nhds.const_mul c₂), ?_⟩
  have hev : (fun t : ℝ ↦ deriv (fun s : ℝ ↦ (s : ℂ) * (c₁ * f₁ s + c₂ * f₂ s)) t) =ᶠ[𝓝 r]
      fun t : ℝ ↦ c₁ * deriv (fun s : ℝ ↦ (s : ℂ) * f₁ s) t +
        c₂ * deriv (fun s : ℝ ↦ (s : ℂ) * f₂ s) t := by
    filter_upwards [hf₁_nhds, hf₂_nhds] with t ht₁ ht₂
    have hs : DifferentiableAt ℝ (fun s : ℝ ↦ (s : ℂ)) t := Complex.ofRealCLM.differentiableAt
    have hlin : (fun s : ℝ ↦ (s : ℂ) * (c₁ * f₁ s + c₂ * f₂ s)) =
        fun s : ℝ ↦ c₁ * ((s : ℂ) * f₁ s) + c₂ * ((s : ℂ) * f₂ s) := by ext s; ring
    rw [hlin, (((hs.fun_mul ht₁).hasDerivAt.const_mul c₁).fun_add
      ((hs.fun_mul ht₂).hasDerivAt.const_mul c₂)).deriv]
  rw [isRadialRiccatiSolution_iff] at hsol₁ hsol₂ ⊢
  rw [hev.deriv_eq, ((hd₁.hasDerivAt.const_mul c₁).fun_add (hd₂.hasDerivAt.const_mul c₂)).deriv]
  linear_combination c₁ * hsol₁ + c₂ * hsol₂

end SphericalBesselAndRiccati

/-! ### Section 2: Radial Maxwell ODE System, Longitudinal Elimination, and Tangential Evolution -/

section RadialMaxwellAndTangentialEvolution

private noncomputable def erC (θ φ : ℝ) : Vec3C := realToComplexVec (colatUnitRadial θ φ)
private noncomputable def etC (θ φ : ℝ) : Vec3C := realToComplexVec (colatUnitTheta θ φ)
private noncomputable def epC (φ : ℝ) : Vec3C := realToComplexVec (colatUnitPhi φ)

private lemma erC_dot_self (θ φ : ℝ) : erC θ φ ⬝ᵥ erC θ φ = 1 := by
  simp [erC, realToComplexVec_dotProduct]
private lemma etC_dot_self (θ φ : ℝ) : etC θ φ ⬝ᵥ etC θ φ = 1 := by
  simp [etC, realToComplexVec_dotProduct]
private lemma epC_dot_self (φ : ℝ) : epC φ ⬝ᵥ epC φ = 1 := by
  simp [epC, realToComplexVec_dotProduct]
private lemma erC_dot_etC (θ φ : ℝ) : erC θ φ ⬝ᵥ etC θ φ = 0 := by
  simp [erC, etC, realToComplexVec_dotProduct]
private lemma etC_dot_erC (θ φ : ℝ) : etC θ φ ⬝ᵥ erC θ φ = 0 := by
  simp [erC, etC, realToComplexVec_dotProduct]
private lemma erC_dot_epC (θ φ : ℝ) : erC θ φ ⬝ᵥ epC φ = 0 := by
  simp [erC, epC, realToComplexVec_dotProduct]
private lemma epC_dot_erC (θ φ : ℝ) : epC φ ⬝ᵥ erC θ φ = 0 := by
  simp [erC, epC, realToComplexVec_dotProduct]
private lemma etC_dot_epC (θ φ : ℝ) : etC θ φ ⬝ᵥ epC φ = 0 := by
  simp [etC, epC, realToComplexVec_dotProduct]
private lemma epC_dot_etC (θ φ : ℝ) : epC φ ⬝ᵥ etC θ φ = 0 := by
  simp [etC, epC, realToComplexVec_dotProduct]

private lemma vecMulVec_mulVec_eq (a b v : Vec3C) : Matrix.vecMulVec a b *ᵥ v = (b ⬝ᵥ v) • a := by
  ext i; simp [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Fin.sum_univ_three]; ring

private lemma vec3C_eq_of_colat_dots (θ φ : ℝ) {u v : Vec3C}
    (hr : erC θ φ ⬝ᵥ u = erC θ φ ⬝ᵥ v) (ht : etC θ φ ⬝ᵥ u = etC θ φ ⬝ᵥ v)
    (hp : epC φ ⬝ᵥ u = epC φ ⬝ᵥ v) : u = v := by
  have hexp (w : Vec3C) : w =
      (erC θ φ ⬝ᵥ w) • erC θ φ + (etC θ φ ⬝ᵥ w) • etC θ φ + (epC φ ⬝ᵥ w) • epC φ := by
    have h1 := congr_arg (fun M : Mat3C ↦ M *ᵥ w) (radial_add_theta_add_phi_dyads θ φ)
    simpa only [Matrix.one_mulVec, Matrix.add_mulVec, vecMulVec_mulVec_eq, erC, etC, epC]
      using h1.symm
  rw [hexp u, hexp v, hr, ht, hp]

private lemma cross_erC_mulVec (θ φ : ℝ) (v : Vec3C) :
    crossProductMatrix ℂ (realToComplexVec (colatUnitRadial θ φ)) *ᵥ v =
      (etC θ φ ⬝ᵥ v) • epC φ - (epC φ ⬝ᵥ v) • etC θ φ := by
  rw [crossProductMatrix_colatUnitRadial_eq_dyads, Matrix.sub_mulVec, vecMulVec_mulVec_eq,
    vecMulVec_mulVec_eq, etC, epC]

private lemma cross_epC_mulVec (θ φ : ℝ) (v : Vec3C) :
    crossProductMatrix ℂ (realToComplexVec (colatUnitPhi φ)) *ᵥ v =
      (erC θ φ ⬝ᵥ v) • etC θ φ - (etC θ φ ⬝ᵥ v) • erC θ φ := by
  rw [crossProductMatrix_colatUnitPhi_eq_dyads θ φ, Matrix.sub_mulVec, vecMulVec_mulVec_eq,
    vecMulVec_mulVec_eq, erC, etC]

private lemma tangentialUnitProjector_mulVec_eq (θ φ : ℝ) (v : Vec3C) :
    tangentialUnitProjector θ φ *ᵥ v = (etC θ φ ⬝ᵥ v) • etC θ φ + (epC φ ⬝ᵥ v) • epC φ := by
  rw [tangentialUnitProjector_eq_dyads, Matrix.add_mulVec, vecMulVec_mulVec_eq,
    vecMulVec_mulVec_eq, etC, epC]

private lemma sq_sqrt_mul_succ_cast (l : ℕ) :
    ((Real.sqrt ((l : ℝ) * ((l : ℝ) + 1)) : ℝ) : ℂ) ^ 2 = (l : ℂ) * ((l : ℂ) + 1) := by
  exact_mod_cast Real.sq_sqrt (show (0 : ℝ) ≤ (l : ℝ) * ((l : ℝ) + 1) by positivity)

private lemma hasDerivAt_dot_const (c : Vec3C) {u : ℝ → Vec3C} {r : ℝ}
    (hu : DifferentiableAt ℝ u r) :
    HasDerivAt (fun s : ℝ ↦ c ⬝ᵥ u s) (c ⬝ᵥ deriv u r) r := by
  have hpi : ∀ i, DifferentiableAt ℝ (fun s ↦ u s i) r := differentiableAt_pi.mp hu
  rw [deriv_pi hpi]; simp only [dotProduct, Fin.sum_univ_three]
  exact (((hpi 0).hasDerivAt.const_mul (c 0)).fun_add
    ((hpi 1).hasDerivAt.const_mul (c 1))).fun_add ((hpi 2).hasDerivAt.const_mul (c 2))

private lemma hasDerivAt_ofReal_smul_vec {u : ℝ → Vec3C} {r : ℝ} (hu : DifferentiableAt ℝ u r) :
    HasDerivAt (fun s : ℝ ↦ (s : ℂ) • u s) (u r + (r : ℂ) • deriv u r) r := by
  have hc : (fun s : ℝ ↦ (s : ℂ) • u s) = fun s : ℝ ↦ s • u s := by
    ext s i; exact (@Complex.real_smul s (u s i)).symm
  rw [hc]
  exact ((hasDerivAt_id r).smul hu.hasDerivAt).congr_deriv
    (by ext i; simp [Complex.real_smul, add_comm])

private lemma hasDerivAt_mulVec_const (M : Mat3C) {u : ℝ → Vec3C} {u' : Vec3C} {r : ℝ}
    (hu : HasDerivAt u u' r) : HasDerivAt (fun s : ℝ ↦ M *ᵥ u s) (M *ᵥ u') r := by
  have hpi := hasDerivAt_pi.mp hu
  rw [hasDerivAt_pi]; intro i; simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  exact (((hpi 0).const_mul (M i 0)).fun_add ((hpi 1).const_mul (M i 1))).fun_add
    ((hpi 2).const_mul (M i 2))

private lemma hasDerivAt_smul_const_vec {g : ℝ → ℂ} {g' : ℂ} (v : Vec3C) {r : ℝ}
    (hg : HasDerivAt g g' r) : HasDerivAt (fun s : ℝ ↦ g s • v) (g' • v) r := by
  rw [hasDerivAt_pi]; intro i; simpa [Pi.smul_apply, smul_eq_mul] using hg.mul_const (v i)

/-- Radial curl operator $\left(\mathbf{e}_r^\times \frac{\mathrm{d}}{\mathrm{d}r} +
\frac{1}{r} \mathbf{e}_r^\times - \frac{\mathrm{i}\sqrt{l(l+1)}}{r}
\mathbf{e}_\varphi^\times\right) \mathbf{u}(r)$. -/
noncomputable def radialCurlOp (l : ℕ) (θ φ r : ℝ) (u : ℝ → Vec3C) : Vec3C :=
  crossProductMatrix ℂ (realToComplexVec (colatUnitRadial θ φ)) *ᵥ deriv u r +
    (r : ℂ)⁻¹ • (crossProductMatrix ℂ (realToComplexVec (colatUnitRadial θ φ)) *ᵥ u r) -
    (Complex.I * ((Real.sqrt ((l : ℝ) * ((l : ℝ) + 1)) : ℝ) : ℂ) / (r : ℂ)) •
      (crossProductMatrix ℂ (realToComplexVec (colatUnitPhi φ)) *ᵥ u r)

theorem radialCurlOp_def (l : ℕ) (θ φ r : ℝ) (u : ℝ → Vec3C) :
    radialCurlOp l θ φ r u =
      crossProductMatrix ℂ (realToComplexVec (colatUnitRadial θ φ)) *ᵥ deriv u r +
        (r : ℂ)⁻¹ • (crossProductMatrix ℂ (realToComplexVec (colatUnitRadial θ φ)) *ᵥ u r) -
        (Complex.I * ((Real.sqrt ((l : ℝ) * ((l : ℝ) + 1)) : ℝ) : ℂ) / (r : ℂ)) •
          (crossProductMatrix ℂ (realToComplexVec (colatUnitPhi φ)) *ᵥ u r) := by rfl

private lemma erC_dot_radialCurlOp (l : ℕ) (θ φ r : ℝ) (u : ℝ → Vec3C) :
    erC θ φ ⬝ᵥ radialCurlOp l θ φ r u =
      (Complex.I * ((Real.sqrt ((l : ℝ) * ((l : ℝ) + 1)) : ℝ) : ℂ) / (r : ℂ)) *
        (etC θ φ ⬝ᵥ u r) := by
  rw [radialCurlOp_def, cross_erC_mulVec, cross_erC_mulVec, cross_epC_mulVec θ φ]
  simp only [dotProduct_sub, dotProduct_add, dotProduct_smul, smul_eq_mul, erC_dot_self,
    erC_dot_etC, erC_dot_epC]; ring

private lemma etC_dot_radialCurlOp (l : ℕ) (θ φ r : ℝ) (u : ℝ → Vec3C) :
    etC θ φ ⬝ᵥ radialCurlOp l θ φ r u =
      -(epC φ ⬝ᵥ deriv u r) - (r : ℂ)⁻¹ * (epC φ ⬝ᵥ u r) -
        (Complex.I * ((Real.sqrt ((l : ℝ) * ((l : ℝ) + 1)) : ℝ) : ℂ) / (r : ℂ)) *
          (erC θ φ ⬝ᵥ u r) := by
  rw [radialCurlOp_def, cross_erC_mulVec, cross_erC_mulVec, cross_epC_mulVec θ φ]
  simp only [dotProduct_sub, dotProduct_add, dotProduct_smul, smul_eq_mul, etC_dot_self,
    etC_dot_erC, etC_dot_epC]; ring

private lemma epC_dot_radialCurlOp (l : ℕ) (θ φ r : ℝ) (u : ℝ → Vec3C) :
    epC φ ⬝ᵥ radialCurlOp l θ φ r u =
      (etC θ φ ⬝ᵥ deriv u r) + (r : ℂ)⁻¹ * (etC θ φ ⬝ᵥ u r) := by
  rw [radialCurlOp_def, cross_erC_mulVec, cross_erC_mulVec, cross_epC_mulVec θ φ]
  simp only [dotProduct_sub, dotProduct_add, dotProduct_smul, smul_eq_mul, epC_dot_self,
    epC_dot_erC, epC_dot_etC]; ring

/-- Pointwise radial Maxwell ODE system at radius $r$ for multipole degree $l$, wavenumber $k$,
and radially varying medium parameters $\varepsilon(r), \mu(r)$. -/
def IsRadialMaxwellPair (l : ℕ) (k : ℂ) (ε μ : ℝ → ℂ) (θ φ : ℝ)
    (El Hl : ℝ → Vec3C) (r : ℝ) : Prop :=
  radialCurlOp l θ φ r El = (Complex.I * k * μ r) • Hl r ∧
    radialCurlOp l θ φ r Hl = (-Complex.I * k * ε r) • El r

theorem isRadialMaxwellPair_def (l : ℕ) (k : ℂ) (ε μ : ℝ → ℂ) (θ φ : ℝ)
    (El Hl : ℝ → Vec3C) (r : ℝ) :
    IsRadialMaxwellPair l k ε μ θ φ El Hl r =
      (radialCurlOp l θ φ r El = (Complex.I * k * μ r) • Hl r ∧
        radialCurlOp l θ φ r Hl = (-Complex.I * k * ε r) • El r) := by rfl

@[simp]
theorem isRadialMaxwellPair_iff (l : ℕ) (k : ℂ) (ε μ : ℝ → ℂ) (θ φ : ℝ)
    (El Hl : ℝ → Vec3C) (r : ℝ) :
    IsRadialMaxwellPair l k ε μ θ φ El Hl r ↔
      radialCurlOp l θ φ r El = (Complex.I * k * μ r) • Hl r ∧
        radialCurlOp l θ φ r Hl = (-Complex.I * k * ε r) • El r := by rfl

/-- Longitudinal electric component elimination
$E_r^l(r) = -\frac{\sqrt{l(l+1)}}{\varepsilon(r) k r} H_\theta^l(r)$ for radially varying media. -/
theorem radial_electric_comp_eq {l : ℕ} {k : ℂ} {ε μ : ℝ → ℂ} {θ φ r : ℝ}
    {El Hl : ℝ → Vec3C} (hk : k ≠ 0) (hε : ε r ≠ 0) (hr : r ≠ 0)
    (h : IsRadialMaxwellPair l k ε μ θ φ El Hl r) :
    realToComplexVec (colatUnitRadial θ φ) ⬝ᵥ El r =
      -(((Real.sqrt ((l : ℝ) * ((l : ℝ) + 1)) : ℝ) : ℂ) / (ε r * k * (r : ℂ))) *
        (realToComplexVec (colatUnitTheta θ φ) ⬝ᵥ Hl r) := by
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  have hdot := congr_arg (fun w : Vec3C ↦ erC θ φ ⬝ᵥ w) h.2
  rw [erC_dot_radialCurlOp, dotProduct_smul, smul_eq_mul] at hdot
  change erC θ φ ⬝ᵥ El r =
    -(((Real.sqrt ((l : ℝ) * ((l : ℝ) + 1)) : ℝ) : ℂ) / (ε r * k * (r : ℂ))) * (etC θ φ ⬝ᵥ Hl r)
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hk) hε)
  rw [← hdot]; field_simp [hk, hε, hrC]

/-- Longitudinal magnetic component elimination
$H_r^l(r) = \frac{\sqrt{l(l+1)}}{\mu(r) k r} E_\theta^l(r)$ for radially varying media. -/
theorem radial_magnetic_comp_eq {l : ℕ} {k : ℂ} {ε μ : ℝ → ℂ} {θ φ r : ℝ}
    {El Hl : ℝ → Vec3C} (hk : k ≠ 0) (hμ : μ r ≠ 0) (hr : r ≠ 0)
    (h : IsRadialMaxwellPair l k ε μ θ φ El Hl r) :
    realToComplexVec (colatUnitRadial θ φ) ⬝ᵥ Hl r =
      (((Real.sqrt ((l : ℝ) * ((l : ℝ) + 1)) : ℝ) : ℂ) / (μ r * k * (r : ℂ))) *
        (realToComplexVec (colatUnitTheta θ φ) ⬝ᵥ El r) := by
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  have hdot := congr_arg (fun w : Vec3C ↦ erC θ φ ⬝ᵥ w) h.1
  rw [erC_dot_radialCurlOp, dotProduct_smul, smul_eq_mul] at hdot
  change erC θ φ ⬝ᵥ Hl r =
    (((Real.sqrt ((l : ℝ) * ((l : ℝ) + 1)) : ℝ) : ℂ) / (μ r * k * (r : ℂ))) * (etC θ φ ⬝ᵥ El r)
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero Complex.I_ne_zero hk) hμ)
  rw [← hdot]; field_simp [hk, hμ, hrC]

/-- Tangential coupling tensor
$A = \mathbf{e}_r^\times - \frac{l(l+1)}{\varepsilon \mu k^2 r^2} \mathbf{e}_\varphi \otimes
\mathbf{e}_\theta$. -/
noncomputable def tangentialCouplingA (l : ℕ) (k ε μ : ℂ) (θ φ r : ℝ) : Mat3C :=
  crossProductMatrix ℂ (realToComplexVec (colatUnitRadial θ φ)) -
    (((l : ℂ) * ((l : ℂ) + 1)) / (ε * μ * k ^ 2 * (r : ℂ) ^ 2)) •
      Matrix.vecMulVec (realToComplexVec (colatUnitPhi φ)) (realToComplexVec (colatUnitTheta θ φ))

theorem tangentialCouplingA_def (l : ℕ) (k ε μ : ℂ) (θ φ r : ℝ) :
    tangentialCouplingA l k ε μ θ φ r =
      crossProductMatrix ℂ (realToComplexVec (colatUnitRadial θ φ)) -
        (((l : ℂ) * ((l : ℂ) + 1)) / (ε * μ * k ^ 2 * (r : ℂ) ^ 2)) •
          Matrix.vecMulVec (realToComplexVec (colatUnitPhi φ))
            (realToComplexVec (colatUnitTheta θ φ)) := by rfl

private lemma tangentialCouplingA_mulVec (l : ℕ) (k ε μ : ℂ) (θ φ r : ℝ) (v : Vec3C) :
    tangentialCouplingA l k ε μ θ φ r *ᵥ v =
      -(epC φ ⬝ᵥ v) • etC θ φ +
        ((1 - ((l : ℂ) * ((l : ℂ) + 1)) / (ε * μ * k ^ 2 * (r : ℂ) ^ 2)) *
          (etC θ φ ⬝ᵥ v)) • epC φ := by
  rw [tangentialCouplingA_def, Matrix.sub_mulVec, Matrix.smul_mulVec, cross_erC_mulVec,
    vecMulVec_mulVec_eq, etC, epC]
  ext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Block tangential evolution operator
$M \begin{pmatrix} \mathbf{H}_t \\ \mathbf{E}_t \end{pmatrix} =
\begin{pmatrix} \varepsilon A \mathbf{E}_t \\ -\mu A \mathbf{H}_t \end{pmatrix}$. -/
noncomputable def tangentialEvolutionM (l : ℕ) (k ε μ : ℂ) (θ φ r : ℝ)
    (W : Vec3C × Vec3C) : Vec3C × Vec3C :=
  (ε • (tangentialCouplingA l k ε μ θ φ r *ᵥ W.2),
    (-μ) • (tangentialCouplingA l k ε μ θ φ r *ᵥ W.1))

theorem tangentialEvolutionM_def (l : ℕ) (k ε μ : ℂ) (θ φ r : ℝ) (W : Vec3C × Vec3C) :
    tangentialEvolutionM l k ε μ θ φ r W =
      (ε • (tangentialCouplingA l k ε μ θ φ r *ᵥ W.2),
        (-μ) • (tangentialCouplingA l k ε μ θ φ r *ᵥ W.1)) := by rfl

@[simp]
theorem tangentialEvolutionM_fst (l : ℕ) (k ε μ : ℂ) (θ φ r : ℝ) (W : Vec3C × Vec3C) :
    (tangentialEvolutionM l k ε μ θ φ r W).1 = ε • (tangentialCouplingA l k ε μ θ φ r *ᵥ W.2) :=
  by rfl

@[simp]
theorem tangentialEvolutionM_snd (l : ℕ) (k ε μ : ℂ) (θ φ r : ℝ) (W : Vec3C × Vec3C) :
    (tangentialEvolutionM l k ε μ θ φ r W).2 = (-μ) • (tangentialCouplingA l k ε μ θ φ r *ᵥ W.1) :=
  by rfl

/-- First-order matrix ODE $\frac{\mathrm{d}(r W)}{\mathrm{d}r} = \mathrm{i} k M(r) (r W)$ for the
tangential field pair $W = (\mathbf{H}_t^l, \mathbf{E}_t^l)$ in radially varying media. -/
def IsTangentialEvolution (l : ℕ) (k : ℂ) (ε μ : ℝ → ℂ) (θ φ : ℝ)
    (W : ℝ → Vec3C × Vec3C) (r : ℝ) : Prop :=
  deriv (fun s : ℝ ↦ (s : ℂ) • (W s).1) r =
      (Complex.I * k) •
        (tangentialEvolutionM l k (ε r) (μ r) θ φ r ((r : ℂ) • (W r).1, (r : ℂ) • (W r).2)).1 ∧
    deriv (fun s : ℝ ↦ (s : ℂ) • (W s).2) r =
      (Complex.I * k) •
        (tangentialEvolutionM l k (ε r) (μ r) θ φ r ((r : ℂ) • (W r).1, (r : ℂ) • (W r).2)).2

theorem isTangentialEvolution_def (l : ℕ) (k : ℂ) (ε μ : ℝ → ℂ) (θ φ : ℝ)
    (W : ℝ → Vec3C × Vec3C) (r : ℝ) :
    IsTangentialEvolution l k ε μ θ φ W r =
      (deriv (fun s : ℝ ↦ (s : ℂ) • (W s).1) r =
          (Complex.I * k) •
            (tangentialEvolutionM l k (ε r) (μ r) θ φ r ((r : ℂ) • (W r).1, (r : ℂ) • (W r).2)).1 ∧
        deriv (fun s : ℝ ↦ (s : ℂ) • (W s).2) r =
          (Complex.I * k) •
            (tangentialEvolutionM l k (ε r) (μ r) θ φ r
              ((r : ℂ) • (W r).1, (r : ℂ) • (W r).2)).2) := by rfl

@[simp]
theorem isTangentialEvolution_iff (l : ℕ) (k : ℂ) (ε μ : ℝ → ℂ) (θ φ : ℝ)
    (W : ℝ → Vec3C × Vec3C) (r : ℝ) :
    IsTangentialEvolution l k ε μ θ φ W r ↔
      deriv (fun s : ℝ ↦ (s : ℂ) • (W s).1) r =
          (Complex.I * k) •
            (tangentialEvolutionM l k (ε r) (μ r) θ φ r ((r : ℂ) • (W r).1, (r : ℂ) • (W r).2)).1 ∧
        deriv (fun s : ℝ ↦ (s : ℂ) • (W s).2) r =
          (Complex.I * k) •
            (tangentialEvolutionM l k (ε r) (μ r) θ φ r
              ((r : ℂ) • (W r).1, (r : ℂ) • (W r).2)).2 := by rfl

private lemma tangential_step_aux {l : ℕ} {k a b : ℂ} {θ φ r : ℝ} {U V : ℝ → Vec3C}
    (hk : k ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) (hr : r ≠ 0) (hU : DifferentiableAt ℝ U r)
    (hcurlU : radialCurlOp l θ φ r U = (-Complex.I * k * a) • V r)
    (hcurlV : radialCurlOp l θ φ r V = (Complex.I * k * b) • U r) :
    deriv (fun s : ℝ ↦ (s : ℂ) • (tangentialUnitProjector θ φ *ᵥ U s)) r =
      (Complex.I * k) •
        (a • (tangentialCouplingA l k a b θ φ r *ᵥ
          ((r : ℂ) • (tangentialUnitProjector θ φ *ᵥ V r)))) := by
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  have hcongr : (fun s : ℝ ↦ (s : ℂ) • (tangentialUnitProjector θ φ *ᵥ U s)) =
      fun s : ℝ ↦ tangentialUnitProjector θ φ *ᵥ ((s : ℂ) • U s) := by
    ext s i; simp [Matrix.mulVec_smul]
  have hlong := radial_magnetic_comp_eq (ε := fun _ ↦ a) (μ := fun _ ↦ b) hk hb hr ⟨hcurlV, hcurlU⟩
  change erC θ φ ⬝ᵥ U r =
    (((Real.sqrt ((l : ℝ) * ((l : ℝ) + 1)) : ℝ) : ℂ) / (b * k * (r : ℂ))) * (etC θ φ ⬝ᵥ V r)
      at hlong
  have hp_ode := congr_arg (fun w : Vec3C ↦ epC φ ⬝ᵥ w) hcurlU
  have ht_ode := congr_arg (fun w : Vec3C ↦ etC θ φ ⬝ᵥ w) hcurlU
  rw [epC_dot_radialCurlOp, dotProduct_smul, smul_eq_mul] at hp_ode
  rw [etC_dot_radialCurlOp, dotProduct_smul, smul_eq_mul, hlong] at ht_ode
  rw [hcongr,
    (hasDerivAt_mulVec_const (tangentialUnitProjector θ φ) (hasDerivAt_ofReal_smul_vec hU)).deriv,
    tangentialCouplingA_mulVec, tangentialUnitProjector_mulVec_eq θ φ (U r + (r : ℂ) • deriv U r),
    tangentialUnitProjector_mulVec_eq θ φ (V r)]
  refine vec3C_eq_of_colat_dots θ φ ?_ ?_ ?_
  · simp [dotProduct_add, dotProduct_smul, erC_dot_etC, erC_dot_epC]
  · simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, etC_dot_self, etC_dot_epC,
      epC_dot_self, epC_dot_etC, mul_zero, add_zero, zero_add, mul_one]
    have hp_mul : etC θ φ ⬝ᵥ U r + (r : ℂ) * (etC θ φ ⬝ᵥ deriv U r) =
        (r : ℂ) * (-Complex.I * k * a * (epC φ ⬝ᵥ V r)) := by
      rw [← hp_ode]; field_simp [hrC]; ring
    linear_combination hp_mul
  · simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, epC_dot_self, epC_dot_etC,
      etC_dot_self, etC_dot_epC, mul_zero, add_zero, zero_add, mul_one]
    have ht_mul : epC φ ⬝ᵥ U r + (r : ℂ) * (epC φ ⬝ᵥ deriv U r) =
        -(r : ℂ) * (-Complex.I * k * a * (etC θ φ ⬝ᵥ V r)) -
          Complex.I * ((Real.sqrt ((l : ℝ) * ((l : ℝ) + 1)) : ℝ) : ℂ) ^ 2 / (b * k * (r : ℂ)) *
            (etC θ φ ⬝ᵥ V r) := by
      have h1 := congr_arg (fun z : ℂ ↦ -(r : ℂ) * z) ht_ode
      field_simp [hrC, hb, hk] at h1 ⊢; linear_combination h1
    rw [sq_sqrt_mul_succ_cast] at ht_mul
    rw [ht_mul]; field_simp [hk, ha, hb, hrC]

/-- Tangential magnetic evolution equation
$\frac{\mathrm{d}(r \mathbf{H}_t^l)}{\mathrm{d}r} = \mathrm{i} k (M(r) (r W)).1$ for radially
varying $\varepsilon(r), \mu(r)$. -/
theorem deriv_mul_tangential_magnetic_eq {l : ℕ} {k : ℂ} {ε μ : ℝ → ℂ} {θ φ r : ℝ}
    {El Hl : ℝ → Vec3C} (hk : k ≠ 0) (hε : ε r ≠ 0) (hμ : μ r ≠ 0) (hr : r ≠ 0)
    (hHl : DifferentiableAt ℝ Hl r) (h : IsRadialMaxwellPair l k ε μ θ φ El Hl r) :
    deriv (fun s : ℝ ↦ (s : ℂ) • (tangentialUnitProjector θ φ *ᵥ Hl s)) r =
      (Complex.I * k) •
        (tangentialEvolutionM l k (ε r) (μ r) θ φ r
          ((r : ℂ) • (tangentialUnitProjector θ φ *ᵥ Hl r),
            (r : ℂ) • (tangentialUnitProjector θ φ *ᵥ El r))).1 :=
  tangential_step_aux hk hε hμ hr hHl h.2 h.1

/-- Tangential electric evolution equation
$\frac{\mathrm{d}(r \mathbf{E}_t^l)}{\mathrm{d}r} = \mathrm{i} k (M(r) (r W)).2$ for radially
varying $\varepsilon(r), \mu(r)$. -/
theorem deriv_mul_tangential_electric_eq {l : ℕ} {k : ℂ} {ε μ : ℝ → ℂ} {θ φ r : ℝ}
    {El Hl : ℝ → Vec3C} (hk : k ≠ 0) (hε : ε r ≠ 0) (hμ : μ r ≠ 0) (hr : r ≠ 0)
    (hEl : DifferentiableAt ℝ El r) (h : IsRadialMaxwellPair l k ε μ θ φ El Hl r) :
    deriv (fun s : ℝ ↦ (s : ℂ) • (tangentialUnitProjector θ φ *ᵥ El s)) r =
      (Complex.I * k) •
        (tangentialEvolutionM l k (ε r) (μ r) θ φ r
          ((r : ℂ) • (tangentialUnitProjector θ φ *ᵥ Hl r),
            (r : ℂ) • (tangentialUnitProjector θ φ *ᵥ El r))).2 := by
  have h1 := tangential_step_aux (U := El) (V := Hl) hk (neg_ne_zero.mpr hμ)
    (neg_ne_zero.mpr hε) hr hEl
    (by rw [h.1]; ext i; simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (by rw [h.2]; ext i; simp only [Pi.smul_apply, smul_eq_mul]; ring)
  rw [show tangentialCouplingA l k (-μ r) (-ε r) θ φ r =
      tangentialCouplingA l k (ε r) (μ r) θ φ r by
    rw [tangentialCouplingA_def, tangentialCouplingA_def]; congr 2; ring] at h1
  rw [tangentialEvolutionM_snd]
  exact h1

/-- Combined tangential evolution `IsTangentialEvolution` for $(\mathbf{H}_t^l, \mathbf{E}_t^l)$
deduced from `IsRadialMaxwellPair` in radially inhomogeneous media. -/
theorem isTangentialEvolution_of_isRadialMaxwellPair {l : ℕ} {k : ℂ} {ε μ : ℝ → ℂ} {θ φ r : ℝ}
    {El Hl : ℝ → Vec3C} (hk : k ≠ 0) (hε : ε r ≠ 0) (hμ : μ r ≠ 0) (hr : r ≠ 0)
    (hEl : DifferentiableAt ℝ El r) (hHl : DifferentiableAt ℝ Hl r)
    (h : IsRadialMaxwellPair l k ε μ θ φ El Hl r) :
    IsTangentialEvolution l k ε μ θ φ
      (fun s ↦ (tangentialUnitProjector θ φ *ᵥ Hl s, tangentialUnitProjector θ φ *ᵥ El s)) r :=
  ⟨deriv_mul_tangential_magnetic_eq hk hε hμ hr hHl h,
    deriv_mul_tangential_electric_eq hk hε hμ hr hEl h⟩

private lemma deriv_ofReal_mul_dot (c : Vec3C) {u : ℝ → Vec3C} {r : ℝ}
    (hu : DifferentiableAt ℝ u r) :
    deriv (fun s : ℝ ↦ (s : ℂ) * (c ⬝ᵥ u s)) r = c ⬝ᵥ deriv (fun s : ℝ ↦ (s : ℂ) • u s) r := by
  have hc : (fun s : ℝ ↦ (s : ℂ) * (c ⬝ᵥ u s)) = fun s : ℝ ↦ c ⬝ᵥ ((s : ℂ) • u s) := by
    ext s; simp [dotProduct_smul]
  rw [hc]; exact (hasDerivAt_dot_const c (hasDerivAt_ofReal_smul_vec hu).differentiableAt).deriv

/-- Azimuthal magnetic component formula $H_\varphi^l(r) = -\frac{\mathrm{i}}{\mu k r}
\frac{\mathrm{d}(r E_\theta^l)}{\mathrm{d}r}$ for solutions of `IsTangentialEvolution`. -/
theorem phi_magnetic_comp_of_tangentialEvolution {l : ℕ} {k ε μ : ℂ} {θ φ r : ℝ}
    {W : ℝ → Vec3C × Vec3C} (hk : k ≠ 0) (hμ : μ ≠ 0) (hr : r ≠ 0)
    (hW₂ : DifferentiableAt ℝ (fun s ↦ (W s).2) r)
    (h : IsTangentialEvolution l k (fun _ ↦ ε) (fun _ ↦ μ) θ φ W r) :
    realToComplexVec (colatUnitPhi φ) ⬝ᵥ (W r).1 =
      -(Complex.I / (μ * k * (r : ℂ))) *
        deriv (fun s : ℝ ↦ (s : ℂ) * (realToComplexVec (colatUnitTheta θ φ) ⬝ᵥ (W s).2)) r := by
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  change epC φ ⬝ᵥ (W r).1 =
    -(Complex.I / (μ * k * (r : ℂ))) * deriv (fun s : ℝ ↦ (s : ℂ) * (etC θ φ ⬝ᵥ (W s).2)) r
  rw [deriv_ofReal_mul_dot (etC θ φ) hW₂, h.2, tangentialEvolutionM_snd, tangentialCouplingA_mulVec]
  simp only [dotProduct_smul, dotProduct_add, smul_eq_mul, etC_dot_self, etC_dot_epC, mul_zero,
    add_zero, mul_one]
  field_simp [hk, hμ, hrC]; simp only [Complex.I_sq]; ring

/-- Azimuthal electric component formula $E_\varphi^l(r) = \frac{\mathrm{i}}{\varepsilon k r}
\frac{\mathrm{d}(r H_\theta^l)}{\mathrm{d}r}$ for solutions of `IsTangentialEvolution`. -/
theorem phi_electric_comp_of_tangentialEvolution {l : ℕ} {k ε μ : ℂ} {θ φ r : ℝ}
    {W : ℝ → Vec3C × Vec3C} (hk : k ≠ 0) (hε : ε ≠ 0) (hr : r ≠ 0)
    (hW₁ : DifferentiableAt ℝ (fun s ↦ (W s).1) r)
    (h : IsTangentialEvolution l k (fun _ ↦ ε) (fun _ ↦ μ) θ φ W r) :
    realToComplexVec (colatUnitPhi φ) ⬝ᵥ (W r).2 =
      (Complex.I / (ε * k * (r : ℂ))) *
        deriv (fun s : ℝ ↦ (s : ℂ) * (realToComplexVec (colatUnitTheta θ φ) ⬝ᵥ (W s).1)) r := by
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  change epC φ ⬝ᵥ (W r).2 =
    (Complex.I / (ε * k * (r : ℂ))) * deriv (fun s : ℝ ↦ (s : ℂ) * (etC θ φ ⬝ᵥ (W s).1)) r
  rw [deriv_ofReal_mul_dot (etC θ φ) hW₁, h.1, tangentialEvolutionM_fst, tangentialCouplingA_mulVec]
  simp only [dotProduct_smul, dotProduct_add, smul_eq_mul, etC_dot_self, etC_dot_epC, mul_zero,
    add_zero, mul_one]
  field_simp [hk, hε, hrC]; simp only [Complex.I_sq]; ring

/-- Matrix form $W_\varphi = \frac{\mathrm{i}}{k r \varepsilon \mu}
\begin{pmatrix} 0 & -\varepsilon \\ \mu & 0 \end{pmatrix}
\frac{\mathrm{d}(r W_\theta)}{\mathrm{d}r}$ expressing the azimuthal projection pair. -/
theorem phi_pair_of_tangentialEvolution {l : ℕ} {k ε μ : ℂ} {θ φ r : ℝ}
    {W : ℝ → Vec3C × Vec3C} (hk : k ≠ 0) (hε : ε ≠ 0) (hμ : μ ≠ 0) (hr : r ≠ 0)
    (hW₁ : DifferentiableAt ℝ (fun s ↦ (W s).1) r)
    (hW₂ : DifferentiableAt ℝ (fun s ↦ (W s).2) r)
    (h : IsTangentialEvolution l k (fun _ ↦ ε) (fun _ ↦ μ) θ φ W r) :
    (realToComplexVec (colatUnitPhi φ) ⬝ᵥ (W r).1,
        realToComplexVec (colatUnitPhi φ) ⬝ᵥ (W r).2) =
      ((Complex.I / (k * (r : ℂ) * ε * μ)) *
          (-ε * deriv (fun s : ℝ ↦ (s : ℂ) *
            (realToComplexVec (colatUnitTheta θ φ) ⬝ᵥ (W s).2)) r),
        (Complex.I / (k * (r : ℂ) * ε * μ)) *
          (μ * deriv (fun s : ℝ ↦ (s : ℂ) *
            (realToComplexVec (colatUnitTheta θ φ) ⬝ᵥ (W s).1)) r)) := by
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  rw [phi_magnetic_comp_of_tangentialEvolution hk hμ hr hW₂ h,
    phi_electric_comp_of_tangentialEvolution hk hε hr hW₁ h]
  ext <;> dsimp <;> field_simp [hk, hε, hμ, hrC]

private lemma riccati_theta_aux {l : ℕ} {k ε μ a b : ℂ} {θ φ r : ℝ} {U V : ℝ → Vec3C}
    (hk : k ≠ 0) (hε : ε ≠ 0) (hμ : μ ≠ 0) (hr : r ≠ 0) (hab : a * b = ε * μ)
    (hV_r : DifferentiableAt ℝ V r)
    (hevU : ∀ᶠ s in 𝓝 r, DifferentiableAt ℝ U s ∧
      deriv (fun t : ℝ ↦ (t : ℂ) • U t) s =
        (Complex.I * k) • (a • (tangentialCouplingA l k ε μ θ φ s *ᵥ ((s : ℂ) • V s))))
    (hV_eq : deriv (fun t : ℝ ↦ (t : ℂ) • V t) r =
      (Complex.I * k) • ((-b) • (tangentialCouplingA l k ε μ θ φ r *ᵥ ((r : ℂ) • U r)))) :
    IsRadialRiccatiSolution l k ε μ (fun s ↦ realToComplexVec (colatUnitTheta θ φ) ⬝ᵥ U s) r := by
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  have hb0 : b ≠ 0 := fun h0 ↦ mul_ne_zero hε hμ (by rw [← hab, h0, mul_zero])
  have hev : (fun t : ℝ ↦ deriv (fun s : ℝ ↦ (s : ℂ) * (etC θ φ ⬝ᵥ U s)) t) =ᶠ[𝓝 r]
      fun t : ℝ ↦ (-Complex.I * k * a) * ((t : ℂ) * (epC φ ⬝ᵥ V t)) := by
    filter_upwards [hevU] with t ⟨hUt, hUt_eq⟩
    rw [deriv_ofReal_mul_dot (etC θ φ) hUt, hUt_eq, tangentialCouplingA_mulVec]
    simp only [dotProduct_smul, dotProduct_add, smul_eq_mul, etC_dot_self, etC_dot_epC, mul_zero,
      add_zero]; ring
  have hd_p : HasDerivAt (fun t : ℝ ↦ (t : ℂ) * (epC φ ⬝ᵥ V t))
      (epC φ ⬝ᵥ deriv (fun s : ℝ ↦ (s : ℂ) • V s) r) r := by
    have hc : (fun t : ℝ ↦ (t : ℂ) * (epC φ ⬝ᵥ V t)) = fun t : ℝ ↦ epC φ ⬝ᵥ ((t : ℂ) • V t) := by
      ext t; simp [dotProduct_smul]
    rw [hc]; exact hasDerivAt_dot_const (epC φ) (hasDerivAt_ofReal_smul_vec hV_r).differentiableAt
  rw [isRadialRiccatiSolution_iff]
  change deriv (fun t : ℝ ↦ deriv (fun s : ℝ ↦ (s : ℂ) * (etC θ φ ⬝ᵥ U s)) t) r +
    (k ^ 2 * ε * μ - ((l : ℂ) * ((l : ℂ) + 1)) / (r : ℂ) ^ 2) * ((r : ℂ) * (etC θ φ ⬝ᵥ U r)) = 0
  rw [hev.deriv_eq, (hd_p.const_mul (-Complex.I * k * a)).deriv, hV_eq, tangentialCouplingA_mulVec]
  simp only [dotProduct_smul, dotProduct_add, smul_eq_mul, epC_dot_self, epC_dot_etC, mul_zero,
    zero_add, mul_one]
  rw [eq_div_of_mul_eq hb0 hab]
  field_simp [hk, hε, hμ, hb0, hrC]; simp only [Complex.I_sq]; ring

/-- Decoupled second-order Riccati-Bessel wave equations for both components of
$W_\theta = (H_\theta^l, E_\theta^l)$ in a homogeneous medium $(\varepsilon, \mu)$. -/
theorem isRadialRiccatiSolution_theta_of_tangentialEvolution {l : ℕ} {k ε μ : ℂ} {θ φ r : ℝ}
    {W : ℝ → Vec3C × Vec3C} (hk : k ≠ 0) (hε : ε ≠ 0) (hμ : μ ≠ 0) (hr : r ≠ 0)
    (hnhds : ∀ᶠ s in 𝓝 r, DifferentiableAt ℝ (fun t ↦ (W t).1) s ∧
      DifferentiableAt ℝ (fun t ↦ (W t).2) s ∧
      IsTangentialEvolution l k (fun _ ↦ ε) (fun _ ↦ μ) θ φ W s) :
    IsRadialRiccatiSolution l k ε μ
        (fun s ↦ realToComplexVec (colatUnitTheta θ φ) ⬝ᵥ (W s).1) r ∧
      IsRadialRiccatiSolution l k ε μ
        (fun s ↦ realToComplexVec (colatUnitTheta θ φ) ⬝ᵥ (W s).2) r := by
  obtain ⟨hW₁_r, hW₂_r, h_r⟩ := hnhds.self_of_nhds
  exact ⟨riccati_theta_aux hk hε hμ hr rfl hW₂_r
      (by filter_upwards [hnhds] with s hs using ⟨hs.1, hs.2.2.1⟩) h_r.2,
    riccati_theta_aux (a := -μ) (b := -ε) hk hε hμ hr (by ring) hW₁_r
      (by filter_upwards [hnhds] with s hs using ⟨hs.2.1, hs.2.2.2⟩)
      (by simpa [neg_neg] using h_r.1)⟩

end RadialMaxwellAndTangentialEvolution

/-! ### Section 3: Transverse Wave Tensors $\eta, \zeta$, Lift $V^l$, and Reconstruction -/

section TransverseTensorsAndReconstruction

/-- Transverse magnetic radial tensor
$\eta(r) = f(r)\, \mathbf{e}_\theta \otimes \mathbf{e}_\theta -
\frac{\mathrm{i}}{\mu k r} \frac{\mathrm{d}(r f)}{\mathrm{d}r}\,
\mathbf{e}_\varphi \otimes \mathbf{e}_\varphi$. -/
noncomputable def etaTensor (k μ : ℂ) (f : ℝ → ℂ) (θ φ r : ℝ) : Mat3C :=
  f r • Matrix.vecMulVec (realToComplexVec (colatUnitTheta θ φ))
      (realToComplexVec (colatUnitTheta θ φ)) -
    (Complex.I / (μ * k * (r : ℂ)) * deriv (fun s : ℝ ↦ (s : ℂ) * f s) r) •
      Matrix.vecMulVec (realToComplexVec (colatUnitPhi φ)) (realToComplexVec (colatUnitPhi φ))

theorem etaTensor_def (k μ : ℂ) (f : ℝ → ℂ) (θ φ r : ℝ) :
    etaTensor k μ f θ φ r =
      f r • Matrix.vecMulVec (realToComplexVec (colatUnitTheta θ φ))
          (realToComplexVec (colatUnitTheta θ φ)) -
        (Complex.I / (μ * k * (r : ℂ)) * deriv (fun s : ℝ ↦ (s : ℂ) * f s) r) •
          Matrix.vecMulVec (realToComplexVec (colatUnitPhi φ))
            (realToComplexVec (colatUnitPhi φ)) := by rfl

/-- Transverse electric radial tensor
$\zeta(r) = f(r)\, \mathbf{e}_\theta \otimes \mathbf{e}_\varphi +
\frac{\mathrm{i}}{\varepsilon k r} \frac{\mathrm{d}(r f)}{\mathrm{d}r}\,
\mathbf{e}_\varphi \otimes \mathbf{e}_\theta$. -/
noncomputable def zetaTensor (k ε : ℂ) (f : ℝ → ℂ) (θ φ r : ℝ) : Mat3C :=
  f r • Matrix.vecMulVec (realToComplexVec (colatUnitTheta θ φ))
      (realToComplexVec (colatUnitPhi φ)) +
    (Complex.I / (ε * k * (r : ℂ)) * deriv (fun s : ℝ ↦ (s : ℂ) * f s) r) •
      Matrix.vecMulVec (realToComplexVec (colatUnitPhi φ)) (realToComplexVec (colatUnitTheta θ φ))

theorem zetaTensor_def (k ε : ℂ) (f : ℝ → ℂ) (θ φ r : ℝ) :
    zetaTensor k ε f θ φ r =
      f r • Matrix.vecMulVec (realToComplexVec (colatUnitTheta θ φ))
          (realToComplexVec (colatUnitPhi φ)) +
        (Complex.I / (ε * k * (r : ℂ)) * deriv (fun s : ℝ ↦ (s : ℂ) * f s) r) •
          Matrix.vecMulVec (realToComplexVec (colatUnitPhi φ))
            (realToComplexVec (colatUnitTheta θ φ)) := by rfl

private lemma etaTensor_mulVec (k μ : ℂ) (f : ℝ → ℂ) (θ φ r : ℝ) (c : Vec3C) :
    etaTensor k μ f θ φ r *ᵥ c =
      (f r * (etC θ φ ⬝ᵥ c)) • etC θ φ -
        ((Complex.I / (μ * k * (r : ℂ)) * deriv (fun s : ℝ ↦ (s : ℂ) * f s) r) *
          (epC φ ⬝ᵥ c)) • epC φ := by
  rw [etaTensor_def, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    vecMulVec_mulVec_eq, vecMulVec_mulVec_eq, smul_smul, smul_smul, etC, epC]

private lemma zetaTensor_mulVec (k ε : ℂ) (f : ℝ → ℂ) (θ φ r : ℝ) (c : Vec3C) :
    zetaTensor k ε f θ φ r *ᵥ c =
      (f r * (epC φ ⬝ᵥ c)) • etC θ φ +
        ((Complex.I / (ε * k * (r : ℂ)) * deriv (fun s : ℝ ↦ (s : ℂ) * f s) r) *
          (etC θ φ ⬝ᵥ c)) • epC φ := by
  rw [zetaTensor_def, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    vecMulVec_mulVec_eq, vecMulVec_mulVec_eq, smul_smul, smul_smul, etC, epC]

/-- Transverse tangential wave pair
$W(r) = (\eta_1(r) \mathbf{c}_1 + \eta_2(r) \mathbf{c}_2,\,
\zeta_1(r) \mathbf{c}_1 + \zeta_2(r) \mathbf{c}_2)$. -/
noncomputable def transverseWaveW (k ε μ : ℂ) (f₁ f₂ : ℝ → ℂ) (c₁ c₂ : Vec3C)
    (θ φ r : ℝ) : Vec3C × Vec3C :=
  (etaTensor k μ f₁ θ φ r *ᵥ c₁ + etaTensor k μ f₂ θ φ r *ᵥ c₂,
    zetaTensor k ε f₁ θ φ r *ᵥ c₁ + zetaTensor k ε f₂ θ φ r *ᵥ c₂)

theorem transverseWaveW_def (k ε μ : ℂ) (f₁ f₂ : ℝ → ℂ) (c₁ c₂ : Vec3C) (θ φ r : ℝ) :
    transverseWaveW k ε μ f₁ f₂ c₁ c₂ θ φ r =
      (etaTensor k μ f₁ θ φ r *ᵥ c₁ + etaTensor k μ f₂ θ φ r *ᵥ c₂,
        zetaTensor k ε f₁ θ φ r *ᵥ c₁ + zetaTensor k ε f₂ θ φ r *ᵥ c₂) := by rfl

/-- Orthogonality of `transverseWaveW` to the radial unit vector $\mathbf{e}_r$. -/
theorem radial_dot_transverseWaveW (k ε μ : ℂ) (f₁ f₂ : ℝ → ℂ) (c₁ c₂ : Vec3C) (θ φ r : ℝ) :
    realToComplexVec (colatUnitRadial θ φ) ⬝ᵥ (transverseWaveW k ε μ f₁ f₂ c₁ c₂ θ φ r).1 = 0 ∧
      realToComplexVec (colatUnitRadial θ φ) ⬝ᵥ
        (transverseWaveW k ε μ f₁ f₂ c₁ c₂ θ φ r).2 = 0 := by
  rw [transverseWaveW_def]
  change erC θ φ ⬝ᵥ _ = 0 ∧ erC θ φ ⬝ᵥ _ = 0
  simp [etaTensor_mulVec, zetaTensor_mulVec, dotProduct_add, dotProduct_sub, dotProduct_smul,
    erC_dot_etC, erC_dot_epC]

/-- Colatitude $\mathbf{e}_\theta$-projections of `transverseWaveW`. -/
theorem theta_dot_transverseWaveW (k ε μ : ℂ) (f₁ f₂ : ℝ → ℂ) (c₁ c₂ : Vec3C) (θ φ r : ℝ) :
    realToComplexVec (colatUnitTheta θ φ) ⬝ᵥ (transverseWaveW k ε μ f₁ f₂ c₁ c₂ θ φ r).1 =
        realToComplexVec (colatUnitTheta θ φ) ⬝ᵥ (f₁ r • c₁ + f₂ r • c₂) ∧
      realToComplexVec (colatUnitTheta θ φ) ⬝ᵥ (transverseWaveW k ε μ f₁ f₂ c₁ c₂ θ φ r).2 =
        realToComplexVec (colatUnitPhi φ) ⬝ᵥ (f₁ r • c₁ + f₂ r • c₂) := by
  rw [transverseWaveW_def]
  change etC θ φ ⬝ᵥ _ = etC θ φ ⬝ᵥ _ ∧ etC θ φ ⬝ᵥ _ = epC φ ⬝ᵥ _
  simp only [etaTensor_mulVec, zetaTensor_mulVec, dotProduct_add, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, etC_dot_self, etC_dot_epC]
  constructor <;> ring

/-- Azimuthal $\mathbf{e}_\varphi$-projections of `transverseWaveW`. -/
theorem phi_dot_transverseWaveW (k ε μ : ℂ) {f₁ f₂ : ℝ → ℂ} (c₁ c₂ : Vec3C) (θ φ : ℝ) {r : ℝ}
    (hf₁ : DifferentiableAt ℝ f₁ r) (hf₂ : DifferentiableAt ℝ f₂ r) :
    realToComplexVec (colatUnitPhi φ) ⬝ᵥ (transverseWaveW k ε μ f₁ f₂ c₁ c₂ θ φ r).1 =
        -(Complex.I / (μ * k * (r : ℂ))) * deriv (fun s : ℝ ↦
          (s : ℂ) * (realToComplexVec (colatUnitTheta θ φ) ⬝ᵥ
            (transverseWaveW k ε μ f₁ f₂ c₁ c₂ θ φ s).2)) r ∧
      realToComplexVec (colatUnitPhi φ) ⬝ᵥ (transverseWaveW k ε μ f₁ f₂ c₁ c₂ θ φ r).2 =
        (Complex.I / (ε * k * (r : ℂ))) * deriv (fun s : ℝ ↦
          (s : ℂ) * (realToComplexVec (colatUnitTheta θ φ) ⬝ᵥ
            (transverseWaveW k ε μ f₁ f₂ c₁ c₂ θ φ s).1)) r := by
  have hs : DifferentiableAt ℝ (fun s : ℝ ↦ (s : ℂ)) r := Complex.ofRealCLM.differentiableAt
  have hg₁ : DifferentiableAt ℝ (fun s : ℝ ↦ (s : ℂ) * f₁ s) r := hs.mul hf₁
  have hg₂ : DifferentiableAt ℝ (fun s : ℝ ↦ (s : ℂ) * f₂ s) r := hs.mul hf₂
  have hθ₁ : (fun s : ℝ ↦ (s : ℂ) *
        (realToComplexVec (colatUnitTheta θ φ) ⬝ᵥ (transverseWaveW k ε μ f₁ f₂ c₁ c₂ θ φ s).1)) =
      fun s : ℝ ↦ (etC θ φ ⬝ᵥ c₁) * ((s : ℂ) * f₁ s) + (etC θ φ ⬝ᵥ c₂) * ((s : ℂ) * f₂ s) := by
    ext s; rw [(theta_dot_transverseWaveW k ε μ f₁ f₂ c₁ c₂ θ φ s).1]
    simp only [etC, dotProduct_add, dotProduct_smul, smul_eq_mul]; ring
  have hθ₂ : (fun s : ℝ ↦ (s : ℂ) *
        (realToComplexVec (colatUnitTheta θ φ) ⬝ᵥ (transverseWaveW k ε μ f₁ f₂ c₁ c₂ θ φ s).2)) =
      fun s : ℝ ↦ (epC φ ⬝ᵥ c₁) * ((s : ℂ) * f₁ s) + (epC φ ⬝ᵥ c₂) * ((s : ℂ) * f₂ s) := by
    ext s; rw [(theta_dot_transverseWaveW k ε μ f₁ f₂ c₁ c₂ θ φ s).2]
    simp only [epC, dotProduct_add, dotProduct_smul, smul_eq_mul]; ring
  rw [hθ₁, hθ₂,
    ((hg₁.hasDerivAt.const_mul (etC θ φ ⬝ᵥ c₁)).fun_add
      (hg₂.hasDerivAt.const_mul (etC θ φ ⬝ᵥ c₂))).deriv,
    ((hg₁.hasDerivAt.const_mul (epC φ ⬝ᵥ c₁)).fun_add
      (hg₂.hasDerivAt.const_mul (epC φ ⬝ᵥ c₂))).deriv,
    transverseWaveW_def]
  change epC φ ⬝ᵥ _ = _ ∧ epC φ ⬝ᵥ _ = _
  simp only [etaTensor_mulVec, zetaTensor_mulVec, dotProduct_add, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, epC_dot_self, epC_dot_etC]
  constructor <;> ring

/-- Longitudinal lift block operator
$V^l(r) = \begin{pmatrix} \mathbf{1} & \frac{\sqrt{l(l+1)}}{\mu k r} \mathbf{e}_r \otimes
\mathbf{e}_\theta \\ -\frac{\sqrt{l(l+1)}}{\varepsilon k r} \mathbf{e}_r \otimes \mathbf{e}_\theta &
\mathbf{1} \end{pmatrix}$. -/
noncomputable def longitudinalLiftV (l : ℕ) (k ε μ : ℂ) (θ φ r : ℝ)
    (W : Vec3C × Vec3C) : Vec3C × Vec3C :=
  (W.1 + (((Real.sqrt ((l : ℝ) * ((l : ℝ) + 1)) : ℝ) : ℂ) / (μ * k * (r : ℂ))) •
      (Matrix.vecMulVec (realToComplexVec (colatUnitRadial θ φ))
        (realToComplexVec (colatUnitTheta θ φ)) *ᵥ W.2),
    W.2 - (((Real.sqrt ((l : ℝ) * ((l : ℝ) + 1)) : ℝ) : ℂ) / (ε * k * (r : ℂ))) •
      (Matrix.vecMulVec (realToComplexVec (colatUnitRadial θ φ))
        (realToComplexVec (colatUnitTheta θ φ)) *ᵥ W.1))

theorem longitudinalLiftV_def (l : ℕ) (k ε μ : ℂ) (θ φ r : ℝ) (W : Vec3C × Vec3C) :
    longitudinalLiftV l k ε μ θ φ r W =
      (W.1 + (((Real.sqrt ((l : ℝ) * ((l : ℝ) + 1)) : ℝ) : ℂ) / (μ * k * (r : ℂ))) •
          (Matrix.vecMulVec (realToComplexVec (colatUnitRadial θ φ))
            (realToComplexVec (colatUnitTheta θ φ)) *ᵥ W.2),
        W.2 - (((Real.sqrt ((l : ℝ) * ((l : ℝ) + 1)) : ℝ) : ℂ) / (ε * k * (r : ℂ))) •
          (Matrix.vecMulVec (realToComplexVec (colatUnitRadial θ φ))
            (realToComplexVec (colatUnitTheta θ φ)) *ᵥ W.1)) := by rfl

/-- Explicit radial-component expansion of `longitudinalLiftV`. -/
theorem longitudinalLiftV_eq (l : ℕ) (k ε μ : ℂ) (θ φ r : ℝ) (W : Vec3C × Vec3C) :
    longitudinalLiftV l k ε μ θ φ r W =
      (W.1 + ((((Real.sqrt ((l : ℝ) * ((l : ℝ) + 1)) : ℝ) : ℂ) / (μ * k * (r : ℂ))) *
          (realToComplexVec (colatUnitTheta θ φ) ⬝ᵥ W.2)) •
            realToComplexVec (colatUnitRadial θ φ),
        W.2 - ((((Real.sqrt ((l : ℝ) * ((l : ℝ) + 1)) : ℝ) : ℂ) / (ε * k * (r : ℂ))) *
          (realToComplexVec (colatUnitTheta θ φ) ⬝ᵥ W.1)) •
            realToComplexVec (colatUnitRadial θ φ)) := by
  rw [longitudinalLiftV_def, vecMulVec_mulVec_eq, vecMulVec_mulVec_eq, smul_smul, smul_smul]

/-- Tangential projection invariance of `transverseWaveW`. -/
theorem tangentialUnitProjector_transverseWaveW (k ε μ : ℂ) (f₁ f₂ : ℝ → ℂ) (c₁ c₂ : Vec3C)
    (θ φ r : ℝ) :
    (tangentialUnitProjector θ φ *ᵥ (transverseWaveW k ε μ f₁ f₂ c₁ c₂ θ φ r).1,
        tangentialUnitProjector θ φ *ᵥ (transverseWaveW k ε μ f₁ f₂ c₁ c₂ θ φ r).2) =
      transverseWaveW k ε μ f₁ f₂ c₁ c₂ θ φ r := by
  have hr := radial_dot_transverseWaveW k ε μ f₁ f₂ c₁ c₂ θ φ r
  change erC θ φ ⬝ᵥ _ = 0 ∧ erC θ φ ⬝ᵥ _ = 0 at hr
  refine Prod.ext (vec3C_eq_of_colat_dots θ φ ?_ ?_ ?_) (vec3C_eq_of_colat_dots θ φ ?_ ?_ ?_)
  · simp [tangentialUnitProjector_mulVec_eq, dotProduct_add, dotProduct_smul, erC_dot_etC,
      erC_dot_epC, hr.1]
  · simp [tangentialUnitProjector_mulVec_eq, dotProduct_add, dotProduct_smul, etC_dot_self,
      etC_dot_epC]
  · simp [tangentialUnitProjector_mulVec_eq, dotProduct_add, dotProduct_smul, epC_dot_self,
      epC_dot_etC]
  · simp [tangentialUnitProjector_mulVec_eq, dotProduct_add, dotProduct_smul, erC_dot_etC,
      erC_dot_epC, hr.2]
  · simp [tangentialUnitProjector_mulVec_eq, dotProduct_add, dotProduct_smul, etC_dot_self,
      etC_dot_epC]
  · simp [tangentialUnitProjector_mulVec_eq, dotProduct_add, dotProduct_smul, epC_dot_self,
      epC_dot_etC]

/-- Additivity of the longitudinal lift block operator `longitudinalLiftV`. -/
theorem longitudinalLiftV_add (l : ℕ) (k ε μ : ℂ) (θ φ r : ℝ) (W₁ W₂ : Vec3C × Vec3C) :
    longitudinalLiftV l k ε μ θ φ r (W₁ + W₂) =
      longitudinalLiftV l k ε μ θ φ r W₁ + longitudinalLiftV l k ε μ θ φ r W₂ := by
  ext i <;> simp [longitudinalLiftV_def, Matrix.mulVec_add, smul_add] <;> ring

/-- Scalar-multiplication linearity of the longitudinal lift block operator `longitudinalLiftV`. -/
theorem longitudinalLiftV_smul (l : ℕ) (k ε μ α : ℂ) (θ φ r : ℝ) (W : Vec3C × Vec3C) :
    longitudinalLiftV l k ε μ θ φ r (α • W) = α • longitudinalLiftV l k ε μ θ φ r W := by
  ext i <;> simp [longitudinalLiftV_def, Matrix.mulVec_smul] <;> ring

/-- Tangential projection invariance of `longitudinalLiftV`. -/
theorem tangentialUnitProjector_longitudinalLiftV (l : ℕ) (k ε μ : ℂ) (θ φ r : ℝ)
    (W : Vec3C × Vec3C) :
    (tangentialUnitProjector θ φ *ᵥ (longitudinalLiftV l k ε μ θ φ r W).1,
        tangentialUnitProjector θ φ *ᵥ (longitudinalLiftV l k ε μ θ φ r W).2) =
      (tangentialUnitProjector θ φ *ᵥ W.1, tangentialUnitProjector θ φ *ᵥ W.2) := by
  rw [longitudinalLiftV_eq, show realToComplexVec (colatUnitRadial θ φ) = erC θ φ from rfl]
  ext <;> dsimp <;>
    simp [tangentialUnitProjector_mulVec_eq, dotProduct_add, dotProduct_sub, dotProduct_smul,
      etC_dot_erC, epC_dot_erC]

/-- Full 3D radial partial wave pair
$(\mathbf{H}^l(r), \mathbf{E}^l(r)) = V^l(r) W(r)$ obtained by applying `longitudinalLiftV` to
`transverseWaveW`. -/
noncomputable def radialPartialWave (l : ℕ) (k ε μ : ℂ) (f₁ f₂ : ℝ → ℂ) (c₁ c₂ : Vec3C)
    (θ φ r : ℝ) : Vec3C × Vec3C :=
  longitudinalLiftV l k ε μ θ φ r (transverseWaveW k ε μ f₁ f₂ c₁ c₂ θ φ r)

theorem radialPartialWave_def (l : ℕ) (k ε μ : ℂ) (f₁ f₂ : ℝ → ℂ) (c₁ c₂ : Vec3C) (θ φ r : ℝ) :
    radialPartialWave l k ε μ f₁ f₂ c₁ c₂ θ φ r =
      longitudinalLiftV l k ε μ θ φ r (transverseWaveW k ε μ f₁ f₂ c₁ c₂ θ φ r) := by rfl

/-- Applying `tangentialUnitProjector` to `radialPartialWave` recovers `transverseWaveW`. -/
theorem tangentialUnitProjector_radialPartialWave (l : ℕ) (k ε μ : ℂ) (f₁ f₂ : ℝ → ℂ)
    (c₁ c₂ : Vec3C) (θ φ r : ℝ) :
    (tangentialUnitProjector θ φ *ᵥ (radialPartialWave l k ε μ f₁ f₂ c₁ c₂ θ φ r).1,
        tangentialUnitProjector θ φ *ᵥ (radialPartialWave l k ε μ f₁ f₂ c₁ c₂ θ φ r).2) =
      transverseWaveW k ε μ f₁ f₂ c₁ c₂ θ φ r := by
  rw [radialPartialWave_def, tangentialUnitProjector_longitudinalLiftV,
    tangentialUnitProjector_transverseWaveW]

private lemma dyad_mode_diff_and_deriv {f : ℝ → ℂ} (α γ : ℂ) (θ φ : ℝ) {r : ℝ} (hγ_den : r ≠ 0)
    (hf : DifferentiableAt ℝ f r) (hdg : DifferentiableAt ℝ (deriv fun s : ℝ ↦ (s : ℂ) * f s) r) :
    DifferentiableAt ℝ (fun s : ℝ ↦ (f s * α) • etC θ φ +
        (γ * (s : ℂ)⁻¹ * deriv (fun t : ℝ ↦ (t : ℂ) * f t) s) • epC φ) r ∧
      deriv (fun s : ℝ ↦ (s : ℂ) • ((f s * α) • etC θ φ +
          (γ * (s : ℂ)⁻¹ * deriv (fun t : ℝ ↦ (t : ℂ) * f t) s) • epC φ)) r =
        (deriv (fun t : ℝ ↦ (t : ℂ) * f t) r * α) • etC θ φ +
          (γ * deriv (deriv fun t : ℝ ↦ (t : ℂ) * f t) r) • epC φ := by
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hγ_den
  set g : ℝ → ℂ := fun t ↦ (t : ℂ) * f t
  have hg : DifferentiableAt ℝ g r := (Complex.ofRealCLM.differentiableAt (x := r)).mul hf
  have hinv : DifferentiableAt ℝ (fun s : ℝ ↦ ((s : ℂ))⁻¹) r :=
    ((hasDerivAt_inv hrC).comp_ofReal).differentiableAt
  refine ⟨(hasDerivAt_smul_const_vec (etC θ φ) (hf.mul_const α).hasDerivAt).differentiableAt.add
    (hasDerivAt_smul_const_vec (epC φ)
      (((hinv.const_mul γ).mul hdg).hasDerivAt)).differentiableAt, ?_⟩
  have hev : (fun s : ℝ ↦ (s : ℂ) • ((f s * α) • etC θ φ + (γ * (s : ℂ)⁻¹ * deriv g s) • epC φ))
      =ᶠ[𝓝 r] fun s : ℝ ↦ (g s * α) • etC θ φ + (γ * deriv g s) • epC φ := by
    filter_upwards [eventually_ne_nhds hγ_den] with s hs_ne
    have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_ne
    ext i; simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, g]; field_simp [hsC]
  rw [hev.deriv_eq]
  exact ((hasDerivAt_smul_const_vec (etC θ φ) (hg.hasDerivAt.mul_const α)).fun_add
    (hasDerivAt_smul_const_vec (epC φ) (hdg.hasDerivAt.const_mul γ))).deriv

private lemma single_mode_tangentialEvolution {l : ℕ} {k ε μ : ℂ} {f : ℝ → ℂ} (c : Vec3C)
    {θ φ r : ℝ} (hk : k ≠ 0) (hε : ε ≠ 0) (hμ : μ ≠ 0) (hr : r ≠ 0)
    (hf : DifferentiableAt ℝ f r) (hdg : DifferentiableAt ℝ (deriv fun s : ℝ ↦ (s : ℂ) * f s) r)
    (hsol : IsRadialRiccatiSolution l k ε μ f r) :
    DifferentiableAt ℝ (fun s : ℝ ↦ etaTensor k μ f θ φ s *ᵥ c) r ∧
      DifferentiableAt ℝ (fun s : ℝ ↦ zetaTensor k ε f θ φ s *ᵥ c) r ∧
      IsTangentialEvolution l k (fun _ ↦ ε) (fun _ ↦ μ) θ φ
        (fun s ↦ (etaTensor k μ f θ φ s *ᵥ c, zetaTensor k ε f θ φ s *ᵥ c)) r := by
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  set g : ℝ → ℂ := fun s ↦ (s : ℂ) * f s
  have hη_eq : (fun s : ℝ ↦ etaTensor k μ f θ φ s *ᵥ c) =
      fun s : ℝ ↦ (f s * (etC θ φ ⬝ᵥ c)) • etC θ φ +
        ((-(Complex.I / (μ * k)) * (epC φ ⬝ᵥ c)) * (s : ℂ)⁻¹ * deriv g s) • epC φ := by
    ext s i; rw [etaTensor_mulVec]; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, g]; ring
  have hζ_eq : (fun s : ℝ ↦ zetaTensor k ε f θ φ s *ᵥ c) =
      fun s : ℝ ↦ (f s * (epC φ ⬝ᵥ c)) • etC θ φ +
        (((Complex.I / (ε * k)) * (etC θ φ ⬝ᵥ c)) * (s : ℂ)⁻¹ * deriv g s) • epC φ := by
    ext s i; rw [zetaTensor_mulVec]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, g]; ring
  obtain ⟨hd_η, hder_η⟩ :=
    dyad_mode_diff_and_deriv (etC θ φ ⬝ᵥ c) (-(Complex.I / (μ * k)) * (epC φ ⬝ᵥ c)) θ φ hr hf hdg
  obtain ⟨hd_ζ, hder_ζ⟩ :=
    dyad_mode_diff_and_deriv (epC φ ⬝ᵥ c) ((Complex.I / (ε * k)) * (etC θ φ ⬝ᵥ c)) θ φ hr hf hdg
  have hd2g : deriv (deriv g) r =
      -((k ^ 2 * ε * μ - ((l : ℂ) * ((l : ℂ) + 1)) / (r : ℂ) ^ 2) * g r) :=
    eq_neg_of_add_eq_zero_left (by rw [isRadialRiccatiSolution_iff] at hsol; exact hsol)
  refine ⟨hη_eq ▸ hd_η, hζ_eq ▸ hd_ζ, ?_, ?_⟩
  · dsimp only
    rw [congr_arg (fun F : ℝ → Vec3C ↦ fun s : ℝ ↦ (s : ℂ) • F s) hη_eq, hder_η,
      tangentialEvolutionM_fst, tangentialCouplingA_mulVec, zetaTensor_mulVec]
    refine vec3C_eq_of_colat_dots θ φ ?_ ?_ ?_
    · simp [dotProduct_add, dotProduct_smul, erC_dot_etC, erC_dot_epC]
    · simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, etC_dot_self, etC_dot_epC,
        epC_dot_self, epC_dot_etC, mul_zero, add_zero, zero_add, mul_one]
      change deriv g r * (etC θ φ ⬝ᵥ c) = _
      field_simp [hk, hε, hrC]; ring_nf; simp only [Complex.I_sq]; ring
    · simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, epC_dot_self, epC_dot_etC,
        etC_dot_self, etC_dot_epC, mul_zero, add_zero, zero_add, mul_one]
      change -(Complex.I / (μ * k)) * (epC φ ⬝ᵥ c) * deriv (deriv g) r = _
      rw [hd2g]; dsimp only [g]; field_simp [hk, hε, hμ, hrC]
  · dsimp only
    rw [congr_arg (fun F : ℝ → Vec3C ↦ fun s : ℝ ↦ (s : ℂ) • F s) hζ_eq, hder_ζ,
      tangentialEvolutionM_snd, tangentialCouplingA_mulVec, etaTensor_mulVec]
    refine vec3C_eq_of_colat_dots θ φ ?_ ?_ ?_
    · simp [dotProduct_add, dotProduct_sub, dotProduct_smul, erC_dot_etC, erC_dot_epC]
    · simp only [dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul, etC_dot_self,
        etC_dot_epC, epC_dot_self, epC_dot_etC, mul_zero, add_zero, sub_zero, mul_one]
      change deriv g r * (epC φ ⬝ᵥ c) = _
      field_simp [hk, hμ, hrC]; ring_nf; simp only [Complex.I_sq]; ring
    · simp only [dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul, epC_dot_self,
        epC_dot_etC, etC_dot_self, etC_dot_epC, mul_zero, sub_zero, zero_add, mul_one]
      change Complex.I / (ε * k) * (etC θ φ ⬝ᵥ c) * deriv (deriv g) r = _
      rw [hd2g]; dsimp only [g]; field_simp [hk, hε, hμ, hrC]

private lemma radialCurlOp_lift_aux {l : ℕ} {k ε μ a b : ℂ} {θ φ r : ℝ} {U V : ℝ → Vec3C}
    (hk : k ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) (hr : r ≠ 0) (hab : a * b = ε * μ)
    (htangU : erC θ φ ⬝ᵥ U r = 0) (htangV : erC θ φ ⬝ᵥ V r = 0)
    (hU : DifferentiableAt ℝ U r) (hV : DifferentiableAt ℝ V r)
    (hevU : deriv (fun s : ℝ ↦ (s : ℂ) • U s) r =
      (Complex.I * k) • ((-b) • (tangentialCouplingA l k ε μ θ φ r *ᵥ ((r : ℂ) • V r)))) :
    DifferentiableAt ℝ (fun s ↦ U s -
        ((((Real.sqrt ((l : ℝ) * ((l : ℝ) + 1)) : ℝ) : ℂ) / (a * k)) * (s : ℂ)⁻¹ *
          (etC θ φ ⬝ᵥ V s)) • erC θ φ) r ∧
      radialCurlOp l θ φ r
          (fun s ↦ U s - ((((Real.sqrt ((l : ℝ) * ((l : ℝ) + 1)) : ℝ) : ℂ) / (a * k)) *
            (s : ℂ)⁻¹ * (etC θ φ ⬝ᵥ V s)) • erC θ φ) =
        (Complex.I * k * b) •
          (V r + ((((Real.sqrt ((l : ℝ) * ((l : ℝ) + 1)) : ℝ) : ℂ) / (b * k * (r : ℂ))) *
            (etC θ φ ⬝ᵥ U r)) • erC θ φ) := by
  set lam : ℂ := ((Real.sqrt ((l : ℝ) * ((l : ℝ) + 1)) : ℝ) : ℂ)
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  have hε0 : ε ≠ 0 := fun h0 ↦ mul_ne_zero ha hb (by rw [hab, h0, zero_mul])
  have hμ0 : μ ≠ 0 := fun h0 ↦ mul_ne_zero ha hb (by rw [hab, h0, mul_zero])
  have hlamsq : lam ^ 2 = (l : ℂ) * ((l : ℂ) + 1) := sq_sqrt_mul_succ_cast l
  have hinv : DifferentiableAt ℝ (fun s : ℝ ↦ ((s : ℂ))⁻¹) r :=
    ((hasDerivAt_inv hrC).comp_ofReal).differentiableAt
  set cU : ℝ → ℂ := fun s ↦ (lam / (a * k)) * (s : ℂ)⁻¹ * (etC θ φ ⬝ᵥ V s)
  have hcU : DifferentiableAt ℝ cU r :=
    (hinv.const_mul _).mul (hasDerivAt_dot_const (etC θ φ) hV).differentiableAt
  have hd_lift : deriv (fun s ↦ U s - cU s • erC θ φ) r = deriv U r - deriv cU r • erC θ φ :=
    (hU.hasDerivAt.fun_sub (hasDerivAt_smul_const_vec (erC θ φ) hcU.hasDerivAt)).deriv
  have hdU := (hasDerivAt_ofReal_smul_vec hU).deriv
  refine ⟨hU.sub (hasDerivAt_smul_const_vec (erC θ φ) hcU.hasDerivAt).differentiableAt,
    vec3C_eq_of_colat_dots θ φ ?_ ?_ ?_⟩
  · rw [erC_dot_radialCurlOp]
    simp only [dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul, erC_dot_self,
      etC_dot_erC, htangV, lam]
    field_simp [hk, hb, hrC]; ring
  · rw [etC_dot_radialCurlOp, hd_lift]
    have h_ep := congr_arg (fun w : Vec3C ↦ epC φ ⬝ᵥ w) hevU
    rw [hdU, tangentialCouplingA_mulVec] at h_ep
    simp only [dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul, epC_dot_self,
      epC_dot_etC, epC_dot_erC, erC_dot_self, etC_dot_erC, htangU, mul_zero, add_zero, sub_zero,
      zero_add, mul_one, cU] at h_ep ⊢
    rw [show ((Real.sqrt ((l : ℝ) * ((l : ℝ) + 1)) : ℝ) : ℂ) = lam from rfl]
    rw [← hlamsq] at h_ep
    rw [eq_div_of_mul_eq hb hab]
    field_simp [hk, hb, hε0, hμ0, hrC] at h_ep ⊢
    linear_combination -h_ep
  · rw [epC_dot_radialCurlOp, hd_lift]
    have h_et := congr_arg (fun w : Vec3C ↦ etC θ φ ⬝ᵥ w) hevU
    rw [hdU, tangentialCouplingA_mulVec] at h_et
    simp only [dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul, etC_dot_self,
      etC_dot_epC, etC_dot_erC, epC_dot_erC, mul_zero, add_zero, sub_zero, mul_one] at h_et ⊢
    field_simp [hrC] at h_et ⊢; linear_combination h_et

/-- Fundamental radial Maxwell reconstruction theorem: for any two solutions $f_1, f_2$ of
`IsRadialRiccatiSolution` at $r \ne 0$ and any amplitude vectors $\mathbf{c}_1, \mathbf{c}_2$,
`radialPartialWave` yields differentiable radial fields satisfying both `IsTangentialEvolution`
and `IsRadialMaxwellPair`. -/
theorem reconstruction_longitudinalLiftV_transverseWaveW (l : ℕ) {k ε μ : ℂ}
    {f₁ f₂ : ℝ → ℂ} (c₁ c₂ : Vec3C) (θ φ : ℝ) {r : ℝ}
    (hk : k ≠ 0) (hε : ε ≠ 0) (hμ : μ ≠ 0) (hr : r ≠ 0)
    (hf₁ : DifferentiableAt ℝ f₁ r) (hf₂ : DifferentiableAt ℝ f₂ r)
    (hdg₁ : DifferentiableAt ℝ (deriv fun s : ℝ ↦ (s : ℂ) * f₁ s) r)
    (hdg₂ : DifferentiableAt ℝ (deriv fun s : ℝ ↦ (s : ℂ) * f₂ s) r)
    (hsol₁ : IsRadialRiccatiSolution l k ε μ f₁ r)
    (hsol₂ : IsRadialRiccatiSolution l k ε μ f₂ r) :
    (DifferentiableAt ℝ (fun s ↦ (radialPartialWave l k ε μ f₁ f₂ c₁ c₂ θ φ s).2) r ∧
        DifferentiableAt ℝ (fun s ↦ (radialPartialWave l k ε μ f₁ f₂ c₁ c₂ θ φ s).1) r) ∧
      IsTangentialEvolution l k (fun _ ↦ ε) (fun _ ↦ μ) θ φ
        (fun s ↦ transverseWaveW k ε μ f₁ f₂ c₁ c₂ θ φ s) r ∧
      IsRadialMaxwellPair l k (fun _ ↦ ε) (fun _ ↦ μ) θ φ
        (fun s ↦ (radialPartialWave l k ε μ f₁ f₂ c₁ c₂ θ φ s).2)
        (fun s ↦ (radialPartialWave l k ε μ f₁ f₂ c₁ c₂ θ φ s).1) r := by
  set W := fun s ↦ transverseWaveW k ε μ f₁ f₂ c₁ c₂ θ φ s
  obtain ⟨hη₁, hζ₁, hev₁⟩ := single_mode_tangentialEvolution c₁ hk hε hμ hr hf₁ hdg₁ hsol₁
  obtain ⟨hη₂, hζ₂, hev₂⟩ := single_mode_tangentialEvolution c₂ hk hε hμ hr hf₂ hdg₂ hsol₂
  have hW_ev : IsTangentialEvolution l k (fun _ ↦ ε) (fun _ ↦ μ) θ φ W r := by
    constructor
    · have hadd : (fun s : ℝ ↦ (s : ℂ) • (W s).1) =
          fun s : ℝ ↦ (s : ℂ) • (etaTensor k μ f₁ θ φ s *ᵥ c₁) +
            (s : ℂ) • (etaTensor k μ f₂ θ φ s *ᵥ c₂) := by
        ext s i; simp [W, transverseWaveW_def]; ring
      rw [hadd, deriv_fun_add (hasDerivAt_ofReal_smul_vec hη₁).differentiableAt
        (hasDerivAt_ofReal_smul_vec hη₂).differentiableAt, hev₁.1, hev₂.1]
      simp only [W, transverseWaveW_def, tangentialEvolutionM_fst, smul_add, Matrix.mulVec_add]
    · have hadd : (fun s : ℝ ↦ (s : ℂ) • (W s).2) =
          fun s : ℝ ↦ (s : ℂ) • (zetaTensor k ε f₁ θ φ s *ᵥ c₁) +
            (s : ℂ) • (zetaTensor k ε f₂ θ φ s *ᵥ c₂) := by
        ext s i; simp [W, transverseWaveW_def]; ring
      rw [hadd, deriv_fun_add (hasDerivAt_ofReal_smul_vec hζ₁).differentiableAt
        (hasDerivAt_ofReal_smul_vec hζ₂).differentiableAt, hev₁.2, hev₂.2]
      simp only [W, transverseWaveW_def, tangentialEvolutionM_snd, smul_add, Matrix.mulVec_add]
  have htang := radial_dot_transverseWaveW k ε μ f₁ f₂ c₁ c₂ θ φ r
  change erC θ φ ⬝ᵥ (W r).1 = 0 ∧ erC θ φ ⬝ᵥ (W r).2 = 0 at htang
  have hW₁_diff : DifferentiableAt ℝ (fun s ↦ (W s).1) r := hη₁.add hη₂
  have hW₂_diff : DifferentiableAt ℝ (fun s ↦ (W s).2) r := hζ₁.add hζ₂
  have hE := radialCurlOp_lift_aux (l := l) (k := k) (ε := ε) (μ := μ) (a := ε) (b := μ)
    (U := fun s ↦ (W s).2) (V := fun s ↦ (W s).1)
    hk hε hμ hr rfl htang.2 htang.1 hW₂_diff hW₁_diff hW_ev.2
  have hH := radialCurlOp_lift_aux (l := l) (k := k) (ε := ε) (μ := μ) (a := -μ) (b := -ε)
    (U := fun s ↦ (W s).1) (V := fun s ↦ (W s).2)
    hk (neg_ne_zero.mpr hμ) (neg_ne_zero.mpr hε) hr (by ring) htang.1 htang.2 hW₁_diff hW₂_diff
    (by simpa [neg_neg] using hW_ev.1)
  have hEl_eq : (fun s ↦ (radialPartialWave l k ε μ f₁ f₂ c₁ c₂ θ φ s).2) =
      fun s ↦ (W s).2 - ((((Real.sqrt ((l : ℝ) * ((l : ℝ) + 1)) : ℝ) : ℂ) / (ε * k)) *
        (s : ℂ)⁻¹ * (etC θ φ ⬝ᵥ (W s).1)) • erC θ φ := by
    ext s i; rw [radialPartialWave_def, longitudinalLiftV_eq]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, W, erC, etC]; ring
  have hHl_eq : (fun s ↦ (radialPartialWave l k ε μ f₁ f₂ c₁ c₂ θ φ s).1) =
      fun s ↦ (W s).1 - ((((Real.sqrt ((l : ℝ) * ((l : ℝ) + 1)) : ℝ) : ℂ) / ((-μ) * k)) *
        (s : ℂ)⁻¹ * (etC θ φ ⬝ᵥ (W s).2)) • erC θ φ := by
    ext s i; rw [radialPartialWave_def, longitudinalLiftV_eq]
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, W, erC, etC]; ring
  have hHl_r : (radialPartialWave l k ε μ f₁ f₂ c₁ c₂ θ φ r).1 =
      (W r).1 + ((((Real.sqrt ((l : ℝ) * ((l : ℝ) + 1)) : ℝ) : ℂ) / (μ * k * (r : ℂ))) *
        (etC θ φ ⬝ᵥ (W r).2)) • erC θ φ := by
    rw [radialPartialWave_def, longitudinalLiftV_eq]; rfl
  have hEl_r : (radialPartialWave l k ε μ f₁ f₂ c₁ c₂ θ φ r).2 =
      (W r).2 + ((((Real.sqrt ((l : ℝ) * ((l : ℝ) + 1)) : ℝ) : ℂ) / ((-ε) * k * (r : ℂ))) *
        (etC θ φ ⬝ᵥ (W r).1)) • erC θ φ := by
    ext i; rw [radialPartialWave_def, longitudinalLiftV_eq]
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, W, erC, etC]; ring
  refine ⟨⟨hEl_eq ▸ hE.1, hHl_eq ▸ hH.1⟩, hW_ev, ?_, ?_⟩
  · dsimp only; rw [hEl_eq, hHl_r]; exact hE.2
  · dsimp only; rw [hHl_eq, hEl_r]; simpa [mul_neg, neg_mul] using hH.2

/-- Radial Maxwell reconstruction specialized to the spherical Bessel basis
$(j_l(n k r),\, j_{-l-1}(n k r))$ with $n^2 = \varepsilon \mu$. -/
theorem reconstruction_sphericalBessel (l : ℕ) {n k ε μ : ℂ} (c₁ c₂ : Vec3C) (θ φ : ℝ) {r : ℝ}
    (hn : n ^ 2 = ε * μ) (hk : k ≠ 0) (hε : ε ≠ 0) (hμ : μ ≠ 0) (hr : r ≠ 0) :
    (DifferentiableAt ℝ (fun s ↦ (radialPartialWave l k ε μ
          (fun t ↦ Complex.sphericalBesselJ l (n * k * (t : ℂ)))
          (fun t ↦ sphericalBesselNeg l (n * k * (t : ℂ))) c₁ c₂ θ φ s).2) r ∧
        DifferentiableAt ℝ (fun s ↦ (radialPartialWave l k ε μ
          (fun t ↦ Complex.sphericalBesselJ l (n * k * (t : ℂ)))
          (fun t ↦ sphericalBesselNeg l (n * k * (t : ℂ))) c₁ c₂ θ φ s).1) r) ∧
      IsTangentialEvolution l k (fun _ ↦ ε) (fun _ ↦ μ) θ φ
        (fun s ↦ transverseWaveW k ε μ
          (fun t ↦ Complex.sphericalBesselJ l (n * k * (t : ℂ)))
          (fun t ↦ sphericalBesselNeg l (n * k * (t : ℂ))) c₁ c₂ θ φ s) r ∧
      IsRadialMaxwellPair l k (fun _ ↦ ε) (fun _ ↦ μ) θ φ
        (fun s ↦ (radialPartialWave l k ε μ
          (fun t ↦ Complex.sphericalBesselJ l (n * k * (t : ℂ)))
          (fun t ↦ sphericalBesselNeg l (n * k * (t : ℂ))) c₁ c₂ θ φ s).2)
        (fun s ↦ (radialPartialWave l k ε μ
          (fun t ↦ Complex.sphericalBesselJ l (n * k * (t : ℂ)))
          (fun t ↦ sphericalBesselNeg l (n * k * (t : ℂ))) c₁ c₂ θ φ s).1) r := by
  have hn0 : n ≠ 0 := fun h0 ↦ mul_ne_zero hε hμ (by rw [← hn, h0]; norm_num)
  have hnk : n * k ≠ 0 := mul_ne_zero hn0 hk
  obtain ⟨hf₁, hdg₁⟩ := differentiableAt_sphericalBesselJ_scaled l hnk hr
  obtain ⟨hf₂, hdg₂⟩ := differentiableAt_sphericalBesselNeg_scaled l hnk hr
  exact reconstruction_longitudinalLiftV_transverseWaveW l c₁ c₂ θ φ hk hε hμ hr hf₁ hf₂ hdg₁ hdg₂
    (isRadialRiccatiSolution_sphericalBesselJ l hn hnk hr)
    (isRadialRiccatiSolution_sphericalBesselNeg l hn hnk hr)

/-- Radial Maxwell reconstruction specialized to the spherical Hankel basis
$(h_l^{(1)}(n k r),\, h_l^{(2)}(n k r))$ with $n^2 = \varepsilon \mu$. -/
theorem reconstruction_sphericalHankel (l : ℕ) {n k ε μ : ℂ} (c₁ c₂ : Vec3C) (θ φ : ℝ) {r : ℝ}
    (hn : n ^ 2 = ε * μ) (hk : k ≠ 0) (hε : ε ≠ 0) (hμ : μ ≠ 0) (hr : r ≠ 0) :
    (DifferentiableAt ℝ (fun s ↦ (radialPartialWave l k ε μ
          (fun t ↦ Complex.sphericalHankel1 l (n * k * (t : ℂ)))
          (fun t ↦ Complex.sphericalHankel2 l (n * k * (t : ℂ))) c₁ c₂ θ φ s).2) r ∧
        DifferentiableAt ℝ (fun s ↦ (radialPartialWave l k ε μ
          (fun t ↦ Complex.sphericalHankel1 l (n * k * (t : ℂ)))
          (fun t ↦ Complex.sphericalHankel2 l (n * k * (t : ℂ))) c₁ c₂ θ φ s).1) r) ∧
      IsTangentialEvolution l k (fun _ ↦ ε) (fun _ ↦ μ) θ φ
        (fun s ↦ transverseWaveW k ε μ
          (fun t ↦ Complex.sphericalHankel1 l (n * k * (t : ℂ)))
          (fun t ↦ Complex.sphericalHankel2 l (n * k * (t : ℂ))) c₁ c₂ θ φ s) r ∧
      IsRadialMaxwellPair l k (fun _ ↦ ε) (fun _ ↦ μ) θ φ
        (fun s ↦ (radialPartialWave l k ε μ
          (fun t ↦ Complex.sphericalHankel1 l (n * k * (t : ℂ)))
          (fun t ↦ Complex.sphericalHankel2 l (n * k * (t : ℂ))) c₁ c₂ θ φ s).2)
        (fun s ↦ (radialPartialWave l k ε μ
          (fun t ↦ Complex.sphericalHankel1 l (n * k * (t : ℂ)))
          (fun t ↦ Complex.sphericalHankel2 l (n * k * (t : ℂ))) c₁ c₂ θ φ s).1) r := by
  have hn0 : n ≠ 0 := fun h0 ↦ mul_ne_zero hε hμ (by rw [← hn, h0]; norm_num)
  have hnk : n * k ≠ 0 := mul_ne_zero hn0 hk
  obtain ⟨hf₁, hdg₁⟩ := differentiableAt_sphericalHankel1_scaled l hnk hr
  obtain ⟨hf₂, hdg₂⟩ := differentiableAt_sphericalHankel2_scaled l hnk hr
  exact reconstruction_longitudinalLiftV_transverseWaveW l c₁ c₂ θ φ hk hε hμ hr hf₁ hf₂ hdg₁ hdg₂
    (isRadialRiccatiSolution_sphericalHankel1 l hn hnk hr)
    (isRadialRiccatiSolution_sphericalHankel2 l hn hnk hr)

end TransverseTensorsAndReconstruction

end Papers.arxiv_0803_4093
