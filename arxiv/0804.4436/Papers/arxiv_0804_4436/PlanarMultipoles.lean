module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alan Rufty, "Uniqueness Theorems for Point
   Source Expansions: DIDACKS V", arXiv:0804.4436 (v1), https://arxiv.org/abs/0804.4436v1. Public
   domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_0804_4436.ComplexUniqueness

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Planar Point-Source and Multipole Uniqueness

This module formalizes the planar point-mass, point-dipole, and higher-order multipole potentials,
their harmonic completion identities via complex logarithmic and pole expansions, and the
resulting exterior-disk uniqueness theorems from Alan Rufty, *Uniqueness Theorems for Point Source
Expansions: DIDACKS V* (`arXiv:0804.4436v1`, Sections 2, 3, and 5).

## Main declarations

* `planarPointMassBasis`, `planarPointMassPotential`, `planarNormalizedLogBasis`,
  `planarNormalizedPointMassPotential`: planar logarithmic point-mass basis functions and
  potentials on `EuclideanSpace ℝ (Fin 2)`, together with
  `planarNormalizedLogBasis_eq_re_complexLogBasis`, `planarPointMassPotential_eq_normalized_add`,
  and `tendsto_planarNormalizedLogBasis_cocompact`.
* `partialDerivR2`, `planarMultipole1`, `planarPointDipolePotential`: coordinate partial
  derivatives via `fderiv`, first-order planar multipole basis functions, and point-dipole
  potentials, with closed-form rational formulas (`planarMultipole1_zero_eq`,
  `planarMultipole1_one_eq`) and `planarPointDipolePotential_eq_multipole`.
* `planarMultipoleA`, `planarMultipoleB`, `planarMultipoleExpansion`: higher-order planar multipole
  basis functions of orders `1`, `2`, and `3` defined via iterated `partialDerivR2` derivatives,
  their closed-form rational expressions (`planarMultipoleA_one_eq`, `planarMultipoleB_one_eq`,
  `planarMultipoleA_two_eq`, `planarMultipoleB_two_eq`, `planarMultipoleA_three_eq`,
  `planarMultipoleB_three_eq`), and harmonic completion identities (`re_mul_simplePoleBasis_eq`,
  `re_mul_higherPoleBasis_two_eq`, `re_mul_higherPoleBasis_three_eq`).
* `r2HigherMultipole_eq_zero_iff`, `r2NormalizedPointMass_eq_zero_iff`,
  `r2PointMass_eq_zero_iff`, `r2PointDipole_eq_zero_iff`, `r2PointQuadrupole_eq_zero_iff`:
  exterior unit-disk uniqueness theorems for finite planar multipole expansions of orders `1` to
  `3`, point-mass potentials, point-dipole potentials, and point-quadrupole potentials.

## Source correspondence

* Section 2, Eq. (2): `planarPointMassBasis`,
  `planarPointMassPotential`.
* Section 2, Eqs. (6), (7):
  `planarNormalizedLogBasis`, `planarNormalizedPointMassPotential`,
  `planarNormalizedLogBasis_eq_re_complexLogBasis`, `planarPointMassPotential_eq_normalized_add`,
  `tendsto_planarNormalizedLogBasis_cocompact`.
* Section 2, Eq. (4) and Section 3,
  Eqs. (15), (16), (17): `partialDerivR2`,
  `planarMultipole1`, `planarMultipole1_zero_eq`, `planarMultipole1_one_eq`,
  `planarPointDipolePotential`, `planarPointDipolePotential_eq_multipole`,
  `re_mul_simplePoleBasis_eq`.
* Section 5, Eqs. (33)–(39): `planarMultipoleA`,
  `planarMultipoleB`, `planarMultipoleA_one_eq`, `planarMultipoleB_one_eq`,
  `planarMultipoleA_two_eq`, `planarMultipoleB_two_eq`, `planarMultipoleA_three_eq`,
  `planarMultipoleB_three_eq`, `re_mul_higherPoleBasis_two_eq`,
  `re_mul_higherPoleBasis_three_eq`, `planarMultipoleExpansion`.
* Section 5, Theorem 5 and Theorem 6:
  `r2HigherMultipole_eq_zero_iff`,
  `r2NormalizedPointMass_eq_zero_iff`, `r2PointMass_eq_zero_iff`, `r2PointDipole_eq_zero_iff`,
  `r2PointQuadrupole_eq_zero_iff`.

## Formalization Notes

* In `arXiv:0804.4436v1`, Section 5, Eq. (37a), the display formula for
  `\mathbb{B}_k^{(1)}` prints `-(x - x_k)/|\vec{X} - \vec{X}_k|^2` instead of
  `-(y - y_k)/|\vec{X} - \vec{X}_k|^2` (cf. Eq. (17) and Eq. (34));
  `erratum_Av1_counterexample` exhibits an explicit counterexample to the printed formula and
  `planarMultipoleB_one_eq` establishes the amended identity matching
  `\partial_y \ln(|\vec{X} - \vec{X}_k|^{-1})`.
* In `arXiv:0804.4436v1`, Section 5, Eq. (38b), the second display formula prints
  `(z - z_k)^6` in the denominator on the left-hand side instead of `(z - z_k)^3`
  (cf. Eq. (39b)); `erratum_Pvals_counterexample` exhibits an explicit counterexample
  to the printed sixth-power formula and `re_mul_higherPoleBasis_three_eq` establishes the
  amended identity for `(z - z_k)^3`.
-/

@[expose] public section

open Filter Metric Set
open scoped Topology

namespace Papers.arxiv_0804_4436

/-! ### Planar Point-Mass Potentials and Normalized Logarithmic Basis -/

/-- Planar point-mass logarithmic basis function `X ↦ Real.log (‖X - X₀‖⁻¹)` on
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def planarPointMassBasis (X₀ X : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.log (‖X - X₀‖⁻¹)

@[simp]
theorem planarPointMassBasis_apply (X₀ X : EuclideanSpace ℝ (Fin 2)) :
    planarPointMassBasis X₀ X = Real.log (‖X - X₀‖⁻¹) :=
  rfl

/-- Planar point-mass potential `X ↦ ∑ k, m k * Real.log (‖X - X₀ k‖⁻¹)` generated by a finite
collection of planar point masses `m` at locations `X₀`. -/
noncomputable def planarPointMassPotential {N_k : ℕ} (m : Fin N_k → ℝ)
    (X₀ : Fin N_k → EuclideanSpace ℝ (Fin 2)) (X : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∑ k, m k * planarPointMassBasis (X₀ k) X

@[simp]
theorem planarPointMassPotential_apply {N_k : ℕ} (m : Fin N_k → ℝ)
    (X₀ : Fin N_k → EuclideanSpace ℝ (Fin 2)) (X : EuclideanSpace ℝ (Fin 2)) :
    planarPointMassPotential m X₀ X = ∑ k, m k * planarPointMassBasis (X₀ k) X :=
  rfl

/-- Normalized planar logarithmic point-source basis function `X ↦ Real.log (‖X‖ / ‖X - X₀‖)`
vanishing at infinity. -/
noncomputable def planarNormalizedLogBasis (X₀ X : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.log (‖X‖ / ‖X - X₀‖)

@[simp]
theorem planarNormalizedLogBasis_apply (X₀ X : EuclideanSpace ℝ (Fin 2)) :
    planarNormalizedLogBasis X₀ X = Real.log (‖X‖ / ‖X - X₀‖) :=
  rfl

/-- Normalized planar point-mass potential `X ↦ ∑ k, m k * Real.log (‖X‖ / ‖X - X₀ k‖)`. -/
noncomputable def planarNormalizedPointMassPotential {N_k : ℕ} (m : Fin N_k → ℝ)
    (X₀ : Fin N_k → EuclideanSpace ℝ (Fin 2)) (X : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∑ k, m k * planarNormalizedLogBasis (X₀ k) X

@[simp]
theorem planarNormalizedPointMassPotential_apply {N_k : ℕ} (m : Fin N_k → ℝ)
    (X₀ : Fin N_k → EuclideanSpace ℝ (Fin 2)) (X : EuclideanSpace ℝ (Fin 2)) :
    planarNormalizedPointMassPotential m X₀ X = ∑ k, m k * planarNormalizedLogBasis (X₀ k) X :=
  rfl

/-- For `‖X₀‖ < ‖X‖`, the normalized planar logarithmic basis function agrees with the real part
of `complexLogBasis (r2ToComplex X₀) (r2ToComplex X)`. -/
theorem planarNormalizedLogBasis_eq_re_complexLogBasis
    {X₀ X : EuclideanSpace ℝ (Fin 2)} (h : ‖X₀‖ < ‖X‖) :
    planarNormalizedLogBasis X₀ X =
      (complexLogBasis (r2ToComplex X₀) (r2ToComplex X)).re := by
  have hlt : ‖r2ToComplex X₀‖ < ‖r2ToComplex X‖ := by
    simpa only [r2ToComplex.norm_map] using h
  rw [re_complexLogBasis hlt, planarNormalizedLogBasis_apply, ← map_sub,
    r2ToComplex.norm_map, r2ToComplex.norm_map]

/-- Whenever `‖X₀ k‖ < ‖X‖` for all `k`, a planar point-mass potential decomposes into the
normalized planar point-mass potential plus `(∑ k, m k) * Real.log (‖X‖⁻¹)`. -/
theorem planarPointMassPotential_eq_normalized_add {N_k : ℕ} (m : Fin N_k → ℝ)
    {X₀ : Fin N_k → EuclideanSpace ℝ (Fin 2)} {X : EuclideanSpace ℝ (Fin 2)}
    (h : ∀ k, ‖X₀ k‖ < ‖X‖) :
    planarPointMassPotential m X₀ X =
      planarNormalizedPointMassPotential m X₀ X + (∑ k, m k) * Real.log (‖X‖⁻¹) := by
  by_cases hN : N_k = 0
  · subst hN
    simp
  · obtain ⟨k₀⟩ : Nonempty (Fin N_k) := ⟨⟨0, Nat.pos_of_ne_zero hN⟩⟩
    have hX_pos : 0 < ‖X‖ := (norm_nonneg (X₀ k₀)).trans_lt (h k₀)
    have hterm : ∀ k : Fin N_k,
        m k * planarPointMassBasis (X₀ k) X =
          m k * planarNormalizedLogBasis (X₀ k) X + m k * Real.log (‖X‖⁻¹) := by
      intro k
      have hsub_pos : 0 < ‖X - X₀ k‖ :=
        lt_of_lt_of_le (sub_pos.mpr (h k)) (norm_sub_norm_le X (X₀ k))
      have hdiv_ne : ‖X‖ / ‖X - X₀ k‖ ≠ 0 := (div_pos hX_pos hsub_pos).ne'
      have hinv_ne : ‖X‖⁻¹ ≠ 0 := inv_ne_zero hX_pos.ne'
      have hprod : ‖X - X₀ k‖⁻¹ = (‖X‖ / ‖X - X₀ k‖) * ‖X‖⁻¹ := by
        field_simp [hX_pos.ne', hsub_pos.ne']
      rw [planarPointMassBasis_apply, planarNormalizedLogBasis_apply, hprod,
        Real.log_mul hdiv_ne hinv_ne, mul_add]
    simp_rw [planarPointMassPotential_apply, hterm, Finset.sum_add_distrib, ← Finset.sum_mul,
      planarNormalizedPointMassPotential_apply]

/-- The normalized planar logarithmic basis function `planarNormalizedLogBasis X₀` tends to `0`
along `Filter.cocompact (EuclideanSpace ℝ (Fin 2))`. -/
theorem tendsto_planarNormalizedLogBasis_cocompact (X₀ : EuclideanSpace ℝ (Fin 2)) :
    Filter.Tendsto (planarNormalizedLogBasis X₀)
      (Filter.cocompact (EuclideanSpace ℝ (Fin 2))) (𝓝 0) := by
  have hnorm : Filter.Tendsto (fun X : EuclideanSpace ℝ (Fin 2) ↦ ‖X‖)
      (Filter.cocompact (EuclideanSpace ℝ (Fin 2))) Filter.atTop :=
    tendsto_norm_cocompact_atTop
  have hgt : ∀ᶠ X : EuclideanSpace ℝ (Fin 2) in Filter.cocompact (EuclideanSpace ℝ (Fin 2)),
      ‖X₀‖ < ‖X‖ :=
    hnorm.eventually_gt_atTop ‖X₀‖
  have hlow : Filter.Tendsto (fun X : EuclideanSpace ℝ (Fin 2) ↦ (1 + ‖X₀‖ / ‖X‖)⁻¹)
      (Filter.cocompact (EuclideanSpace ℝ (Fin 2))) (𝓝 1) := by
    have h1 : Filter.Tendsto (fun X : EuclideanSpace ℝ (Fin 2) ↦ 1 + ‖X₀‖ / ‖X‖)
        (Filter.cocompact (EuclideanSpace ℝ (Fin 2))) (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hnorm)
    simpa using h1.inv₀ (by norm_num)
  have hhigh : Filter.Tendsto (fun X : EuclideanSpace ℝ (Fin 2) ↦ (1 - ‖X₀‖ / ‖X‖)⁻¹)
      (Filter.cocompact (EuclideanSpace ℝ (Fin 2))) (𝓝 1) := by
    have h1 : Filter.Tendsto (fun X : EuclideanSpace ℝ (Fin 2) ↦ 1 - ‖X₀‖ / ‖X‖)
        (Filter.cocompact (EuclideanSpace ℝ (Fin 2))) (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hnorm)
    simpa using h1.inv₀ (by norm_num)
  have hratio : Filter.Tendsto (fun X : EuclideanSpace ℝ (Fin 2) ↦ ‖X‖ / ‖X - X₀‖)
      (Filter.cocompact (EuclideanSpace ℝ (Fin 2))) (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh ?_ ?_
    · filter_upwards [hgt] with X hX
      have hX_pos : 0 < ‖X‖ := (norm_nonneg X₀).trans_lt hX
      have hsub_pos : 0 < ‖X - X₀‖ :=
        lt_of_lt_of_le (sub_pos.mpr hX) (norm_sub_norm_le X X₀)
      have htri : ‖X - X₀‖ ≤ ‖X‖ + ‖X₀‖ := norm_sub_le X X₀
      have hsum_pos : 0 < ‖X‖ + ‖X₀‖ := by positivity
      have hrew : (1 + ‖X₀‖ / ‖X‖)⁻¹ = ‖X‖ / (‖X‖ + ‖X₀‖) := by
        field_simp [hX_pos.ne']
      rw [hrew]
      exact div_le_div_of_nonneg_left hX_pos.le hsub_pos htri
    · filter_upwards [hgt] with X hX
      have hX_pos : 0 < ‖X‖ := (norm_nonneg X₀).trans_lt hX
      have hsub_pos : 0 < ‖X - X₀‖ :=
        lt_of_lt_of_le (sub_pos.mpr hX) (norm_sub_norm_le X X₀)
      have hdiff_pos : 0 < ‖X‖ - ‖X₀‖ := sub_pos.mpr hX
      have hrew : (1 - ‖X₀‖ / ‖X‖)⁻¹ = ‖X‖ / (‖X‖ - ‖X₀‖) := by
        field_simp [hX_pos.ne']
      rw [hrew]
      exact div_le_div_of_nonneg_left hX_pos.le hdiff_pos (norm_sub_norm_le X X₀)
  have hlog1 : Filter.Tendsto (fun X : EuclideanSpace ℝ (Fin 2) ↦ Real.log (‖X‖ / ‖X - X₀‖))
      (Filter.cocompact (EuclideanSpace ℝ (Fin 2))) (𝓝 (Real.log 1)) :=
    (Real.continuousAt_log one_ne_zero).tendsto.comp hratio
  rw [funext (planarNormalizedLogBasis_apply X₀)]
  simpa using hlog1

/-! ### Planar Multipole Basis Functions via Fréchet Derivatives -/

/-- Coordinate partial derivative `∂_i f(X)` of `f : EuclideanSpace ℝ (Fin 2) → ℝ` defined via
the Fréchet derivative `fderiv ℝ f X` evaluated on `EuclideanSpace.single i 1`. -/
noncomputable def partialDerivR2 (i : Fin 2) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (X : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  fderiv ℝ f X (EuclideanSpace.single i 1)

@[simp]
theorem partialDerivR2_apply (i : Fin 2) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (X : EuclideanSpace ℝ (Fin 2)) :
    partialDerivR2 i f X = fderiv ℝ f X (EuclideanSpace.single i 1) :=
  rfl

/-- First-order planar multipole basis function `∂_i (planarPointMassBasis X₀)(X)` in coordinate
direction `i : Fin 2`. -/
noncomputable def planarMultipole1 (i : Fin 2) (X₀ X : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  partialDerivR2 i (planarPointMassBasis X₀) X

@[simp]
theorem planarMultipole1_apply (i : Fin 2) (X₀ X : EuclideanSpace ℝ (Fin 2)) :
    planarMultipole1 i X₀ X = partialDerivR2 i (planarPointMassBasis X₀) X :=
  rfl

private lemma norm_sq_eq_coords_sq (X₀ X : EuclideanSpace ℝ (Fin 2)) :
    ‖X - X₀‖ ^ 2 = (X 0 - X₀ 0) ^ 2 + (X 1 - X₀ 1) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  rfl

private lemma coords_sq_pos {X₀ X : EuclideanSpace ℝ (Fin 2)} (h : X ≠ X₀) :
    0 < (X 0 - X₀ 0) ^ 2 + (X 1 - X₀ 1) ^ 2 := by
  rw [← norm_sq_eq_coords_sq]
  exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr h))

@[fun_prop]
private lemma differentiableAt_coordR2 (i : Fin 2) (X : EuclideanSpace ℝ (Fin 2)) :
    DifferentiableAt ℝ (fun Y : EuclideanSpace ℝ (Fin 2) ↦ Y i) X :=
  (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).differentiableAt

private lemma partialDerivR2_eq_deriv {i : Fin 2}
    {f g : EuclideanSpace ℝ (Fin 2) → ℝ} {X : EuclideanSpace ℝ (Fin 2)}
    (hfg : f =ᶠ[𝓝 X] g) (hg : DifferentiableAt ℝ g X) {v : ℝ}
    (hv : HasDerivAt (fun t : ℝ ↦ g (X + t • EuclideanSpace.single i (1 : ℝ))) v 0) :
    partialDerivR2 i f X = v := by
  rw [partialDerivR2_apply, hfg.fderiv_eq]
  have hγ : HasDerivAt (fun t : ℝ ↦ X + t • EuclideanSpace.single i (1 : ℝ))
      (EuclideanSpace.single i (1 : ℝ)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single i (1 : ℝ))).const_add X
  have hfg' : HasFDerivAt g (fderiv ℝ g X) (X + (0 : ℝ) • EuclideanSpace.single i (1 : ℝ)) := by
    simpa using hg.hasFDerivAt
  exact (hfg'.comp_hasDerivAt 0 hγ).unique hv

private lemma add_smul_single_zero (X : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    (X + t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0 = X 0 + t ∧
      (X + t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 1 = X 1 := by
  simp

private lemma add_smul_single_one (X : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    (X + t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 0 = X 0 ∧
      (X + t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 1 = X 1 + t := by
  simp

private noncomputable def logCoordsAux (X₀ Y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -(1 / 2 : ℝ) * Real.log ((Y 0 - X₀ 0) ^ 2 + (Y 1 - X₀ 1) ^ 2)

private lemma planarPointMassBasis_eventuallyEq_logCoords {X₀ X : EuclideanSpace ℝ (Fin 2)}
    (h : X ≠ X₀) :
    planarPointMassBasis X₀ =ᶠ[𝓝 X] logCoordsAux X₀ :=
  Filter.eventually_of_mem (isOpen_ne.mem_nhds h) fun Y _ ↦ by
    unfold logCoordsAux
    rw [planarPointMassBasis_apply, Real.log_inv, ← norm_sq_eq_coords_sq, Real.log_pow]
    ring

private lemma differentiableAt_logCoordsAux {X₀ X : EuclideanSpace ℝ (Fin 2)} (h : X ≠ X₀) :
    DifferentiableAt ℝ (logCoordsAux X₀) X := by
  have hr2_ne : (X 0 - X₀ 0) ^ 2 + (X 1 - X₀ 1) ^ 2 ≠ 0 := (coords_sq_pos h).ne'
  unfold logCoordsAux
  fun_prop (disch := exact hr2_ne)

private lemma hasDerivAt_quad_zero (a b : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (a + t) ^ 2 + b ^ 2) (2 * a) 0 := by
  have h1 : HasDerivAt (fun t : ℝ ↦ a + t) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add a
  convert (h1.pow 2).add (hasDerivAt_const (0 : ℝ) (b ^ 2)) using 1
  ring

private lemma hasDerivAt_quad_one (a b : ℝ) :
    HasDerivAt (fun t : ℝ ↦ a ^ 2 + (b + t) ^ 2) (2 * b) 0 := by
  have h1 : HasDerivAt (fun t : ℝ ↦ b + t) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add b
  convert (hasDerivAt_const (0 : ℝ) (a ^ 2)).add (h1.pow 2) using 1
  ring

private lemma partialDerivR2_zero_basis_coords {X₀ X : EuclideanSpace ℝ (Fin 2)} (h : X ≠ X₀) :
    partialDerivR2 0 (planarPointMassBasis X₀) X =
      -(X 0 - X₀ 0) / ((X 0 - X₀ 0) ^ 2 + (X 1 - X₀ 1) ^ 2) := by
  have hr2_ne : (X 0 - X₀ 0) ^ 2 + (X 1 - X₀ 1) ^ 2 ≠ 0 := (coords_sq_pos h).ne'
  have hv : HasDerivAt (fun t : ℝ ↦ logCoordsAux X₀ (X + t • EuclideanSpace.single 0 (1 : ℝ)))
      (-(X 0 - X₀ 0) / ((X 0 - X₀ 0) ^ 2 + (X 1 - X₀ 1) ^ 2)) 0 := by
    have hfun : (fun t : ℝ ↦ logCoordsAux X₀ (X + t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ))) =
        fun t : ℝ ↦ -(1 / 2 : ℝ) * Real.log ((X 0 - X₀ 0 + t) ^ 2 + (X 1 - X₀ 1) ^ 2) := by
      ext t
      obtain ⟨h0, h1⟩ := add_smul_single_zero X t
      dsimp only [logCoordsAux]
      rw [h0, h1]
      ring_nf
    rw [hfun]
    have hlog : HasDerivAt
        (fun t : ℝ ↦ Real.log ((X 0 - X₀ 0 + t) ^ 2 + (X 1 - X₀ 1) ^ 2))
        ((2 * (X 0 - X₀ 0)) / ((X 0 - X₀ 0) ^ 2 + (X 1 - X₀ 1) ^ 2)) 0 := by
      simpa using (hasDerivAt_quad_zero (X 0 - X₀ 0) (X 1 - X₀ 1)).log
        (by simpa using hr2_ne)
    convert hlog.const_mul (-(1 / 2 : ℝ)) using 1
    ring
  exact partialDerivR2_eq_deriv (planarPointMassBasis_eventuallyEq_logCoords h)
    (differentiableAt_logCoordsAux h) hv

private lemma partialDerivR2_one_basis_coords {X₀ X : EuclideanSpace ℝ (Fin 2)} (h : X ≠ X₀) :
    partialDerivR2 1 (planarPointMassBasis X₀) X =
      -(X 1 - X₀ 1) / ((X 0 - X₀ 0) ^ 2 + (X 1 - X₀ 1) ^ 2) := by
  have hr2_ne : (X 0 - X₀ 0) ^ 2 + (X 1 - X₀ 1) ^ 2 ≠ 0 := (coords_sq_pos h).ne'
  have hv : HasDerivAt (fun t : ℝ ↦ logCoordsAux X₀ (X + t • EuclideanSpace.single 1 (1 : ℝ)))
      (-(X 1 - X₀ 1) / ((X 0 - X₀ 0) ^ 2 + (X 1 - X₀ 1) ^ 2)) 0 := by
    have hfun : (fun t : ℝ ↦ logCoordsAux X₀ (X + t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ))) =
        fun t : ℝ ↦ -(1 / 2 : ℝ) * Real.log ((X 0 - X₀ 0) ^ 2 + (X 1 - X₀ 1 + t) ^ 2) := by
      ext t
      obtain ⟨h0, h1⟩ := add_smul_single_one X t
      dsimp only [logCoordsAux]
      rw [h0, h1]
      ring_nf
    rw [hfun]
    have hlog : HasDerivAt
        (fun t : ℝ ↦ Real.log ((X 0 - X₀ 0) ^ 2 + (X 1 - X₀ 1 + t) ^ 2))
        ((2 * (X 1 - X₀ 1)) / ((X 0 - X₀ 0) ^ 2 + (X 1 - X₀ 1) ^ 2)) 0 := by
      simpa using (hasDerivAt_quad_one (X 0 - X₀ 0) (X 1 - X₀ 1)).log
        (by simpa using hr2_ne)
    convert hlog.const_mul (-(1 / 2 : ℝ)) using 1
    ring
  exact partialDerivR2_eq_deriv (planarPointMassBasis_eventuallyEq_logCoords h)
    (differentiableAt_logCoordsAux h) hv

/-- Closed-form expression for the `x`-coordinate first-order planar multipole basis function
away from the source `X ≠ X₀`: `planarMultipole1 0 X₀ X = -(X 0 - X₀ 0) / ‖X - X₀‖ ^ 2`. -/
theorem planarMultipole1_zero_eq {X₀ X : EuclideanSpace ℝ (Fin 2)} (h : X ≠ X₀) :
    planarMultipole1 0 X₀ X = -(X 0 - X₀ 0) / ‖X - X₀‖ ^ 2 := by
  rw [planarMultipole1_apply, partialDerivR2_zero_basis_coords h, norm_sq_eq_coords_sq]

/-- Closed-form expression for the `y`-coordinate first-order planar multipole basis function
away from the source `X ≠ X₀`: `planarMultipole1 1 X₀ X = -(X 1 - X₀ 1) / ‖X - X₀‖ ^ 2`. -/
theorem planarMultipole1_one_eq {X₀ X : EuclideanSpace ℝ (Fin 2)} (h : X ≠ X₀) :
    planarMultipole1 1 X₀ X = -(X 1 - X₀ 1) / ‖X - X₀‖ ^ 2 := by
  rw [planarMultipole1_apply, partialDerivR2_one_basis_coords h, norm_sq_eq_coords_sq]

/-- Planar point-dipole potential generated by dipole moments `D` at locations `X₀`:
`∑ k, fderiv ℝ (planarPointMassBasis (X₀ k)) X (D k)`. -/
noncomputable def planarPointDipolePotential {N_k : ℕ}
    (D X₀ : Fin N_k → EuclideanSpace ℝ (Fin 2)) (X : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∑ k, fderiv ℝ (planarPointMassBasis (X₀ k)) X (D k)

@[simp]
theorem planarPointDipolePotential_apply {N_k : ℕ}
    (D X₀ : Fin N_k → EuclideanSpace ℝ (Fin 2)) (X : EuclideanSpace ℝ (Fin 2)) :
    planarPointDipolePotential D X₀ X =
      ∑ k, fderiv ℝ (planarPointMassBasis (X₀ k)) X (D k) :=
  rfl

private lemma differentiableAt_planarPointMassBasis {X₀ X : EuclideanSpace ℝ (Fin 2)}
    (h : X ≠ X₀) :
    DifferentiableAt ℝ (planarPointMassBasis X₀) X :=
  (differentiableAt_logCoordsAux h).congr_of_eventuallyEq
    (planarPointMassBasis_eventuallyEq_logCoords h)

private lemma fderiv_apply_of_differentiableAt {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    {X : EuclideanSpace ℝ (Fin 2)} (hf : DifferentiableAt ℝ f X)
    (v : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ f X v = v 0 * partialDerivR2 0 f X + v 1 * partialDerivR2 1 f X := by
  have hfd := hf.hasFDerivAt
  have hv : v = v 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      v 1 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
    ext i
    fin_cases i <;> simp
  conv_lhs => rw [hv]
  rw [hfd.fderiv, (fderiv ℝ f X).map_add, (fderiv ℝ f X).map_smul, (fderiv ℝ f X).map_smul,
    smul_eq_mul, smul_eq_mul]
  rfl

/-- Decomposition of a planar point-dipole potential away from the source locations `∀ k, X ≠ X₀ k`
into `x`- and `y`-oriented first-order multipole basis functions. -/
theorem planarPointDipolePotential_eq_multipole {N_k : ℕ}
    (D X₀ : Fin N_k → EuclideanSpace ℝ (Fin 2)) {X : EuclideanSpace ℝ (Fin 2)}
    (h : ∀ k, X ≠ X₀ k) :
    planarPointDipolePotential D X₀ X =
      ∑ k, (D k 0 * planarMultipole1 0 (X₀ k) X + D k 1 * planarMultipole1 1 (X₀ k) X) := by
  rw [planarPointDipolePotential_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  exact fderiv_apply_of_differentiableAt (differentiableAt_planarPointMassBasis (h k)) (D k)

/-! ### Higher-Order Planar Multipoles and Harmonic Completion Identities -/

/-- First family `A^{(n)}` of planar multipole basis functions of order `n` (`n = 1, 2, 3`),
defined via iterated coordinate partial derivatives of `planarPointMassBasis X₀` (`∂_x Φ`,
`∂_x^2 Φ`, `∂_x^3 Φ`) and `0` otherwise. -/
noncomputable def planarMultipoleA (n : ℕ) (X₀ X : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  match n with
  | 1 => partialDerivR2 0 (planarPointMassBasis X₀) X
  | 2 => partialDerivR2 0 (fun Y ↦ partialDerivR2 0 (planarPointMassBasis X₀) Y) X
  | 3 => partialDerivR2 0
      (fun Y ↦ partialDerivR2 0 (fun Z ↦ partialDerivR2 0 (planarPointMassBasis X₀) Z) Y) X
  | _ => 0

/-- Second family `B^{(n)}` of planar multipole basis functions of order `n` (`n = 1, 2, 3`),
defined via iterated coordinate partial derivatives of `planarPointMassBasis X₀` (`∂_y Φ`,
`∂_y ∂_x Φ`, `∂_y^3 Φ`) and `0` otherwise. -/
noncomputable def planarMultipoleB (n : ℕ) (X₀ X : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  match n with
  | 1 => partialDerivR2 1 (planarPointMassBasis X₀) X
  | 2 => partialDerivR2 1 (fun Y ↦ partialDerivR2 0 (planarPointMassBasis X₀) Y) X
  | 3 => partialDerivR2 1
      (fun Y ↦ partialDerivR2 1 (fun Z ↦ partialDerivR2 1 (planarPointMassBasis X₀) Z) Y) X
  | _ => 0

private noncomputable def firstDerivCoordsAux (i : Fin 2)
    (X₀ Y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -(Y i - X₀ i) / ((Y 0 - X₀ 0) ^ 2 + (Y 1 - X₀ 1) ^ 2)

private lemma partialDerivR2_eventuallyEq_firstDerivCoords {i : Fin 2}
    {X₀ X : EuclideanSpace ℝ (Fin 2)} (h : X ≠ X₀) :
    (fun Y ↦ partialDerivR2 i (planarPointMassBasis X₀) Y) =ᶠ[𝓝 X]
      firstDerivCoordsAux i X₀ := by
  fin_cases i
  · exact Filter.eventually_of_mem (isOpen_ne.mem_nhds h) fun Y hY ↦
      partialDerivR2_zero_basis_coords hY
  · exact Filter.eventually_of_mem (isOpen_ne.mem_nhds h) fun Y hY ↦
      partialDerivR2_one_basis_coords hY

private lemma differentiableAt_firstDerivCoordsAux {i : Fin 2}
    {X₀ X : EuclideanSpace ℝ (Fin 2)} (h : X ≠ X₀) :
    DifferentiableAt ℝ (firstDerivCoordsAux i X₀) X := by
  have hr2_ne : (X 0 - X₀ 0) ^ 2 + (X 1 - X₀ 1) ^ 2 ≠ 0 := (coords_sq_pos h).ne'
  unfold firstDerivCoordsAux
  fun_prop (disch := exact hr2_ne)

private lemma partialDerivR2_xx_coords {X₀ X : EuclideanSpace ℝ (Fin 2)} (h : X ≠ X₀) :
    partialDerivR2 0 (fun Y ↦ partialDerivR2 0 (planarPointMassBasis X₀) Y) X =
      ((X 0 - X₀ 0) ^ 2 - (X 1 - X₀ 1) ^ 2) /
        ((X 0 - X₀ 0) ^ 2 + (X 1 - X₀ 1) ^ 2) ^ 2 := by
  let a := X 0 - X₀ 0
  let b := X 1 - X₀ 1
  have hab_ne : a ^ 2 + b ^ 2 ≠ 0 := (coords_sq_pos h).ne'
  have hv : HasDerivAt
      (fun t : ℝ ↦ firstDerivCoordsAux 0 X₀ (X + t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)))
      ((a ^ 2 - b ^ 2) / (a ^ 2 + b ^ 2) ^ 2) 0 := by
    have hfun : (fun t : ℝ ↦
        firstDerivCoordsAux 0 X₀ (X + t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ))) =
        fun t : ℝ ↦ -(a + t) / ((a + t) ^ 2 + b ^ 2) := by
      ext t
      obtain ⟨h0, h1⟩ := add_smul_single_zero X t
      unfold firstDerivCoordsAux
      rw [h0, h1, show X 0 + t - X₀ 0 = a + t by ring]
    rw [hfun]
    have hnum : HasDerivAt (fun t : ℝ ↦ -(a + t)) (-1) 0 :=
      ((hasDerivAt_id (0 : ℝ)).const_add a).neg
    have hden : HasDerivAt (fun t : ℝ ↦ (a + t) ^ 2 + b ^ 2) (2 * a) 0 :=
      hasDerivAt_quad_zero a b
    convert hnum.div hden (by simpa using hab_ne) using 1
    field_simp [hab_ne]
    ring
  exact partialDerivR2_eq_deriv (partialDerivR2_eventuallyEq_firstDerivCoords h)
    (differentiableAt_firstDerivCoordsAux h) hv

private lemma partialDerivR2_yx_coords {X₀ X : EuclideanSpace ℝ (Fin 2)} (h : X ≠ X₀) :
    partialDerivR2 1 (fun Y ↦ partialDerivR2 0 (planarPointMassBasis X₀) Y) X =
      2 * (X 0 - X₀ 0) * (X 1 - X₀ 1) /
        ((X 0 - X₀ 0) ^ 2 + (X 1 - X₀ 1) ^ 2) ^ 2 := by
  let a := X 0 - X₀ 0
  let b := X 1 - X₀ 1
  have hab_ne : a ^ 2 + b ^ 2 ≠ 0 := (coords_sq_pos h).ne'
  have hv : HasDerivAt
      (fun t : ℝ ↦ firstDerivCoordsAux 0 X₀ (X + t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))
      (2 * a * b / (a ^ 2 + b ^ 2) ^ 2) 0 := by
    have hfun : (fun t : ℝ ↦
        firstDerivCoordsAux 0 X₀ (X + t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ))) =
        fun t : ℝ ↦ -a / (a ^ 2 + (b + t) ^ 2) := by
      ext t
      obtain ⟨h0, h1⟩ := add_smul_single_one X t
      unfold firstDerivCoordsAux
      rw [h0, h1, show X 1 + t - X₀ 1 = b + t by ring]
    rw [hfun]
    have hnum : HasDerivAt (fun _ : ℝ ↦ -a) 0 0 := hasDerivAt_const 0 (-a)
    have hden : HasDerivAt (fun t : ℝ ↦ a ^ 2 + (b + t) ^ 2) (2 * b) 0 :=
      hasDerivAt_quad_one a b
    convert hnum.div hden (by simpa using hab_ne) using 1
    field_simp [hab_ne]
    ring
  exact partialDerivR2_eq_deriv (partialDerivR2_eventuallyEq_firstDerivCoords h)
    (differentiableAt_firstDerivCoordsAux h) hv

private lemma partialDerivR2_yy_coords {X₀ X : EuclideanSpace ℝ (Fin 2)} (h : X ≠ X₀) :
    partialDerivR2 1 (fun Y ↦ partialDerivR2 1 (planarPointMassBasis X₀) Y) X =
      ((X 1 - X₀ 1) ^ 2 - (X 0 - X₀ 0) ^ 2) /
        ((X 0 - X₀ 0) ^ 2 + (X 1 - X₀ 1) ^ 2) ^ 2 := by
  let a := X 0 - X₀ 0
  let b := X 1 - X₀ 1
  have hab_ne : a ^ 2 + b ^ 2 ≠ 0 := (coords_sq_pos h).ne'
  have hv : HasDerivAt
      (fun t : ℝ ↦ firstDerivCoordsAux 1 X₀ (X + t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))
      ((b ^ 2 - a ^ 2) / (a ^ 2 + b ^ 2) ^ 2) 0 := by
    have hfun : (fun t : ℝ ↦
        firstDerivCoordsAux 1 X₀ (X + t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ))) =
        fun t : ℝ ↦ -(b + t) / (a ^ 2 + (b + t) ^ 2) := by
      ext t
      obtain ⟨h0, h1⟩ := add_smul_single_one X t
      unfold firstDerivCoordsAux
      rw [h0, h1, show X 1 + t - X₀ 1 = b + t by ring]
    rw [hfun]
    have hnum : HasDerivAt (fun t : ℝ ↦ -(b + t)) (-1) 0 :=
      ((hasDerivAt_id (0 : ℝ)).const_add b).neg
    have hden : HasDerivAt (fun t : ℝ ↦ a ^ 2 + (b + t) ^ 2) (2 * b) 0 :=
      hasDerivAt_quad_one a b
    convert hnum.div hden (by simpa using hab_ne) using 1
    field_simp [hab_ne]
    ring
  exact partialDerivR2_eq_deriv (partialDerivR2_eventuallyEq_firstDerivCoords h)
    (differentiableAt_firstDerivCoordsAux h) hv

/-- Closed-form expression for `planarMultipoleA 1 X₀ X` away from the source `X ≠ X₀`. -/
theorem planarMultipoleA_one_eq {X₀ X : EuclideanSpace ℝ (Fin 2)} (h : X ≠ X₀) :
    planarMultipoleA 1 X₀ X = -(X 0 - X₀ 0) / ‖X - X₀‖ ^ 2 :=
  planarMultipole1_zero_eq h

/-- Closed-form expression for `planarMultipoleB 1 X₀ X` away from the source `X ≠ X₀`. -/
theorem planarMultipoleB_one_eq {X₀ X : EuclideanSpace ℝ (Fin 2)} (h : X ≠ X₀) :
    planarMultipoleB 1 X₀ X = -(X 1 - X₀ 1) / ‖X - X₀‖ ^ 2 :=
  planarMultipole1_one_eq h

/-- Closed-form expression for `planarMultipoleA 2 X₀ X` away from the source `X ≠ X₀`. -/
theorem planarMultipoleA_two_eq {X₀ X : EuclideanSpace ℝ (Fin 2)} (h : X ≠ X₀) :
    planarMultipoleA 2 X₀ X = ((X 0 - X₀ 0) ^ 2 - (X 1 - X₀ 1) ^ 2) / ‖X - X₀‖ ^ 4 := by
  rw [planarMultipoleA, partialDerivR2_xx_coords h,
    show ‖X - X₀‖ ^ 4 = (‖X - X₀‖ ^ 2) ^ 2 by ring, norm_sq_eq_coords_sq]

/-- Closed-form expression for `planarMultipoleB 2 X₀ X` away from the source `X ≠ X₀`. -/
theorem planarMultipoleB_two_eq {X₀ X : EuclideanSpace ℝ (Fin 2)} (h : X ≠ X₀) :
    planarMultipoleB 2 X₀ X = 2 * (X 0 - X₀ 0) * (X 1 - X₀ 1) / ‖X - X₀‖ ^ 4 := by
  rw [planarMultipoleB, partialDerivR2_yx_coords h,
    show ‖X - X₀‖ ^ 4 = (‖X - X₀‖ ^ 2) ^ 2 by ring, norm_sq_eq_coords_sq]

private noncomputable def secondDiagDerivCoordsAux (i : Fin 2)
    (X₀ Y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ((Y i - X₀ i) ^ 2 - (Y (1 - i) - X₀ (1 - i)) ^ 2) /
    ((Y 0 - X₀ 0) ^ 2 + (Y 1 - X₀ 1) ^ 2) ^ 2

private lemma differentiableAt_secondDiagDerivCoordsAux (i : Fin 2)
    {X₀ X : EuclideanSpace ℝ (Fin 2)} (h : X ≠ X₀) :
    DifferentiableAt ℝ (secondDiagDerivCoordsAux i X₀) X := by
  have hr2_ne : (X 0 - X₀ 0) ^ 2 + (X 1 - X₀ 1) ^ 2 ≠ 0 := (coords_sq_pos h).ne'
  unfold secondDiagDerivCoordsAux
  fun_prop (disch := exact pow_ne_zero 2 hr2_ne)

private lemma hasDerivAt_quot_sq_sub (u v : ℝ) (huv : u ^ 2 + v ^ 2 ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ ((u + t) ^ 2 - v ^ 2) / ((u + t) ^ 2 + v ^ 2) ^ 2)
      (2 * u * (3 * v ^ 2 - u ^ 2) / (u ^ 2 + v ^ 2) ^ 3) 0 := by
  have h1 : HasDerivAt (fun t : ℝ ↦ u + t) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add u
  have hnum : HasDerivAt (fun t : ℝ ↦ (u + t) ^ 2 - v ^ 2) (2 * u) 0 := by
    convert (h1.pow 2).sub (hasDerivAt_const (0 : ℝ) (v ^ 2)) using 1
    ring
  have hden : HasDerivAt (fun t : ℝ ↦ ((u + t) ^ 2 + v ^ 2) ^ 2)
      (2 * (u ^ 2 + v ^ 2) * (2 * u)) 0 := by
    convert (hasDerivAt_quad_zero u v).pow 2 using 1
    ring
  convert hnum.div hden (pow_ne_zero 2 (by simpa using huv)) using 1
  field_simp [huv]
  ring

/-- Closed-form expression for `planarMultipoleA 3 X₀ X` away from the source `X ≠ X₀`. -/
theorem planarMultipoleA_three_eq {X₀ X : EuclideanSpace ℝ (Fin 2)} (h : X ≠ X₀) :
    planarMultipoleA 3 X₀ X =
      2 * (X 0 - X₀ 0) * (3 * (X 1 - X₀ 1) ^ 2 - (X 0 - X₀ 0) ^ 2) / ‖X - X₀‖ ^ 6 := by
  have hev : (fun Y ↦ partialDerivR2 0
      (fun Z ↦ partialDerivR2 0 (planarPointMassBasis X₀) Z) Y) =ᶠ[𝓝 X]
      secondDiagDerivCoordsAux 0 X₀ :=
    Filter.eventually_of_mem (isOpen_ne.mem_nhds h) fun Y hY ↦
      partialDerivR2_xx_coords hY
  let a := X 0 - X₀ 0
  let b := X 1 - X₀ 1
  have hab_ne : a ^ 2 + b ^ 2 ≠ 0 := (coords_sq_pos h).ne'
  have hfun : (fun t : ℝ ↦
      secondDiagDerivCoordsAux 0 X₀ (X + t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ))) =
      fun t : ℝ ↦ ((a + t) ^ 2 - b ^ 2) / ((a + t) ^ 2 + b ^ 2) ^ 2 := by
    ext t
    obtain ⟨h0, h1⟩ := add_smul_single_zero X t
    unfold secondDiagDerivCoordsAux
    simp only [Fin.isValue, sub_zero]
    rw [h0, h1, show X 0 + t - X₀ 0 = a + t by ring]
  have hv : HasDerivAt (fun t : ℝ ↦
      secondDiagDerivCoordsAux 0 X₀ (X + t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)))
      (2 * a * (3 * b ^ 2 - a ^ 2) / (a ^ 2 + b ^ 2) ^ 3) 0 := by
    rw [hfun]
    exact hasDerivAt_quot_sq_sub a b hab_ne
  rw [planarMultipoleA,
    partialDerivR2_eq_deriv hev (differentiableAt_secondDiagDerivCoordsAux 0 h) hv,
    show ‖X - X₀‖ ^ 6 = (‖X - X₀‖ ^ 2) ^ 3 by ring, norm_sq_eq_coords_sq]

/-- Closed-form expression for `planarMultipoleB 3 X₀ X` away from the source `X ≠ X₀`. -/
theorem planarMultipoleB_three_eq {X₀ X : EuclideanSpace ℝ (Fin 2)} (h : X ≠ X₀) :
    planarMultipoleB 3 X₀ X =
      2 * (X 1 - X₀ 1) * (3 * (X 0 - X₀ 0) ^ 2 - (X 1 - X₀ 1) ^ 2) / ‖X - X₀‖ ^ 6 := by
  have hev : (fun Y ↦ partialDerivR2 1
      (fun Z ↦ partialDerivR2 1 (planarPointMassBasis X₀) Z) Y) =ᶠ[𝓝 X]
      secondDiagDerivCoordsAux 1 X₀ :=
    Filter.eventually_of_mem (isOpen_ne.mem_nhds h) fun Y hY ↦
      partialDerivR2_yy_coords hY
  let a := X 0 - X₀ 0
  let b := X 1 - X₀ 1
  have hab_ne : a ^ 2 + b ^ 2 ≠ 0 := (coords_sq_pos h).ne'
  have hfun : (fun t : ℝ ↦
      secondDiagDerivCoordsAux 1 X₀ (X + t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ))) =
      fun t : ℝ ↦ ((b + t) ^ 2 - a ^ 2) / ((b + t) ^ 2 + a ^ 2) ^ 2 := by
    ext t
    obtain ⟨h0, h1⟩ := add_smul_single_one X t
    unfold secondDiagDerivCoordsAux
    simp only [Fin.isValue, sub_self]
    rw [h0, h1, show X 1 + t - X₀ 1 = b + t by ring, add_comm (a ^ 2) ((b + t) ^ 2)]
  have hv : HasDerivAt (fun t : ℝ ↦
      secondDiagDerivCoordsAux 1 X₀ (X + t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))
      (2 * b * (3 * a ^ 2 - b ^ 2) / (a ^ 2 + b ^ 2) ^ 3) 0 := by
    rw [hfun, add_comm (a ^ 2) (b ^ 2)]
    exact hasDerivAt_quot_sq_sub b a (by rw [add_comm]; exact hab_ne)
  rw [planarMultipoleB,
    partialDerivR2_eq_deriv hev (differentiableAt_secondDiagDerivCoordsAux 1 h) hv,
    show ‖X - X₀‖ ^ 6 = (‖X - X₀‖ ^ 2) ^ 3 by ring, norm_sq_eq_coords_sq]

private lemma r2ToComplex_sub_inv (X₀ X : EuclideanSpace ℝ (Fin 2)) :
    (r2ToComplex X - r2ToComplex X₀)⁻¹ =
      (((X 0 - X₀ 0 : ℝ) : ℂ) - ((X 1 - X₀ 1 : ℝ) : ℂ) * Complex.I) *
        (((‖X - X₀‖ ^ 2)⁻¹ : ℝ) : ℂ) := by
  let w : ℂ := r2ToComplex X - r2ToComplex X₀
  have hnsq : Complex.normSq w = ‖X - X₀‖ ^ 2 := by
    rw [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, r2ToComplex_re, r2ToComplex_re,
      r2ToComplex_im, r2ToComplex_im, norm_sq_eq_coords_sq]
    ring
  have hconj : starRingEnd ℂ w = ((X 0 - X₀ 0 : ℝ) : ℂ) - ((X 1 - X₀ 1 : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext
    · simp [w]
    · simp [w]
      ring
  rw [Complex.inv_def, hnsq, hconj]

private lemma mul_r2ToComplex_sub_inv_pow (X₀ X : EuclideanSpace ℝ (Fin 2)) (μ : ℂ) (n : ℕ) :
    (μ * ((r2ToComplex X - r2ToComplex X₀) ^ n)⁻¹).re =
      (μ * (((X 0 - X₀ 0 : ℝ) : ℂ) - ((X 1 - X₀ 1 : ℝ) : ℂ) * Complex.I) ^ n).re *
        (‖X - X₀‖ ^ (2 * n))⁻¹ := by
  rw [← inv_pow, r2ToComplex_sub_inv, mul_pow, ← mul_assoc, ← Complex.ofReal_pow, inv_pow,
    ← pow_mul, Complex.re_mul_ofReal]

/-- Harmonic completion identity for simple poles: for `X ≠ X₀` and `μ : ℂ`, the real part of
`μ * simplePoleBasis (r2ToComplex X₀) (r2ToComplex X)` equals
`-μ.re * planarMultipole1 0 X₀ X - μ.im * planarMultipole1 1 X₀ X`. -/
theorem re_mul_simplePoleBasis_eq {X₀ X : EuclideanSpace ℝ (Fin 2)} (h : X ≠ X₀) (μ : ℂ) :
    (μ * simplePoleBasis (r2ToComplex X₀) (r2ToComplex X)).re =
      -μ.re * planarMultipole1 0 X₀ X - μ.im * planarMultipole1 1 X₀ X := by
  have hne : ‖X - X₀‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr h)
  rw [simplePoleBasis_apply, ← pow_one (r2ToComplex X - r2ToComplex X₀),
    mul_r2ToComplex_sub_inv_pow, planarMultipole1_zero_eq h, planarMultipole1_one_eq h]
  simp only [pow_one, mul_one, Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im]
  field_simp [hne]
  ring

/-- Harmonic completion identity for second-order poles: for `X ≠ X₀` and `μ : ℂ`, the real part of
`μ * higherPoleBasis 2 (r2ToComplex X₀) (r2ToComplex X)` equals
`μ.re * planarMultipoleA 2 X₀ X + μ.im * planarMultipoleB 2 X₀ X`. -/
theorem re_mul_higherPoleBasis_two_eq {X₀ X : EuclideanSpace ℝ (Fin 2)} (h : X ≠ X₀) (μ : ℂ) :
    (μ * higherPoleBasis 2 (r2ToComplex X₀) (r2ToComplex X)).re =
      μ.re * planarMultipoleA 2 X₀ X + μ.im * planarMultipoleB 2 X₀ X := by
  have hne : ‖X - X₀‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr h)
  rw [higherPoleBasis_apply, mul_r2ToComplex_sub_inv_pow, planarMultipoleA_two_eq h,
    planarMultipoleB_two_eq h]
  simp only [pow_succ, pow_zero, one_mul, Complex.mul_re, Complex.sub_re, Complex.sub_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im]
  field_simp [hne]
  ring

/-- Harmonic completion identity for third-order poles: for `X ≠ X₀` and `μ : ℂ`, the real part of
`μ * higherPoleBasis 3 (r2ToComplex X₀) (r2ToComplex X)` equals
`-(μ.re / 2) * planarMultipoleA 3 X₀ X + (μ.im / 2) * planarMultipoleB 3 X₀ X`. -/
theorem re_mul_higherPoleBasis_three_eq {X₀ X : EuclideanSpace ℝ (Fin 2)} (h : X ≠ X₀) (μ : ℂ) :
    (μ * higherPoleBasis 3 (r2ToComplex X₀) (r2ToComplex X)).re =
      -(μ.re / 2) * planarMultipoleA 3 X₀ X + (μ.im / 2) * planarMultipoleB 3 X₀ X := by
  have hne : ‖X - X₀‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr h)
  rw [higherPoleBasis_apply, mul_r2ToComplex_sub_inv_pow, planarMultipoleA_three_eq h,
    planarMultipoleB_three_eq h]
  simp only [pow_succ, pow_zero, one_mul, Complex.mul_re, Complex.sub_re, Complex.sub_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im]
  field_simp [hne]
  ring

/-! ### Planar Point-Source and Multipole Uniqueness Theorems -/

/-- Finite planar multipole expansion of order `n` generated by coefficient families `a b` at
source locations `X₀`. -/
noncomputable def planarMultipoleExpansion {N_k : ℕ} (n : ℕ) (a b : Fin N_k → ℝ)
    (X₀ : Fin N_k → EuclideanSpace ℝ (Fin 2)) (X : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∑ k, (a k * planarMultipoleA n (X₀ k) X + b k * planarMultipoleB n (X₀ k) X)

@[simp]
theorem planarMultipoleExpansion_apply {N_k : ℕ} (n : ℕ) (a b : Fin N_k → ℝ)
    (X₀ : Fin N_k → EuclideanSpace ℝ (Fin 2)) (X : EuclideanSpace ℝ (Fin 2)) :
    planarMultipoleExpansion n a b X₀ X =
      ∑ k, (a k * planarMultipoleA n (X₀ k) X + b k * planarMultipoleB n (X₀ k) X) :=
  rfl

private lemma ne_of_norm_lt_one_of_one_le {X₀ X : EuclideanSpace ℝ (Fin 2)}
    (hX₀ : ‖X₀‖ < 1) (hX : 1 ≤ ‖X‖) : X ≠ X₀ :=
  fun heq ↦ by rw [← heq] at hX₀; linarith

/-- Uniqueness of finite planar multipole expansions of fixed order `n` (`0 < n < 4`) on the
exterior of the unit disk `{X | 1 ≤ ‖X‖}` when the interior source locations `X₀` satisfy
`0 < ‖X₀ k‖ < 1` and are pairwise distinct. -/
theorem r2HigherMultipole_eq_zero_iff {N_k n : ℕ} (hn_pos : 0 < n) (hn_lt : n < 4)
    {X₀ : Fin N_k → EuclideanSpace ℝ (Fin 2)}
    (hX₀_pos : ∀ k, 0 < ‖X₀ k‖) (hX₀_lt : ∀ k, ‖X₀ k‖ < 1)
    (hX₀_inj : Function.Injective X₀) (a b : Fin N_k → ℝ) :
    (∀ X : EuclideanSpace ℝ (Fin 2), 1 ≤ ‖X‖ →
      planarMultipoleExpansion n a b X₀ X = 0) ↔ (∀ k, a k = 0 ∧ b k = 0) := by
  refine ⟨fun hsum ↦ ?_, fun hab X _ ↦ Finset.sum_eq_zero fun k _ ↦ by
    simp [(hab k).1, (hab k).2]⟩
  let z₀ : Fin N_k → ℂ := fun k ↦ r2ToComplex (X₀ k)
  have hz₀_pos : ∀ k, 0 < ‖z₀ k‖ := fun k ↦ by rw [r2ToComplex.norm_map]; exact hX₀_pos k
  have hz₀_lt : ∀ k, ‖z₀ k‖ < 1 := fun k ↦ by rw [r2ToComplex.norm_map]; exact hX₀_lt k
  have hz₀_inj : Function.Injective z₀ := r2ToComplex.injective.comp hX₀_inj
  have hf := isUniqueComplexExpansion_higherPole hn_pos hz₀_pos hz₀_lt hz₀_inj
  have hX_ne : ∀ {X : EuclideanSpace ℝ (Fin 2)}, 1 ≤ ‖X‖ → ∀ k, X ≠ X₀ k :=
    fun hX k ↦ ne_of_norm_lt_one_of_one_le (hX₀_lt k) hX
  have hn_cases : n = 1 ∨ n = 2 ∨ n = 3 := by omega
  rcases hn_cases with rfl | rfl | rfl
  · have huniq := complexToR2_uniqueness hf (fun k ↦ -a k) (fun k ↦ b k) fun X hX ↦ by
      have hsumX := hsum X hX
      simp only [planarMultipoleExpansion_apply] at hsumX
      rw [← hsumX]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      let μ : ℂ := ⟨-a k, -b k⟩
      have hre := re_mul_simplePoleBasis_eq (hX_ne hX k) μ
      have hAB1 : planarMultipoleA 1 (X₀ k) X = planarMultipole1 0 (X₀ k) X ∧
          planarMultipoleB 1 (X₀ k) X = planarMultipole1 1 (X₀ k) X := ⟨rfl, rfl⟩
      have hpole : higherPoleBasis 1 (z₀ k) (r2ToComplex X) =
          simplePoleBasis (z₀ k) (r2ToComplex X) := by
        rw [higherPoleBasis_apply, simplePoleBasis_apply, pow_one]
      rw [hpole]
      have hconj : (-a k) * (simplePoleBasis (z₀ k) (r2ToComplex X)).re +
          (b k) * (simplePoleBasis (z₀ k) (r2ToComplex X)).im =
          (μ * simplePoleBasis (z₀ k) (r2ToComplex X)).re := by
        simp [Complex.mul_re, μ]
      rw [hconj, hre, hAB1.1, hAB1.2]
      simp [μ]
    intro k
    exact ⟨neg_eq_zero.mp (huniq.1 k), huniq.2 k⟩
  · have huniq := complexToR2_uniqueness hf a (fun k ↦ -b k) fun X hX ↦ by
      have hsumX := hsum X hX
      simp only [planarMultipoleExpansion_apply] at hsumX
      rw [← hsumX]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      let μ : ℂ := ⟨a k, b k⟩
      have hre := re_mul_higherPoleBasis_two_eq (hX_ne hX k) μ
      have hconj : a k * (higherPoleBasis 2 (z₀ k) (r2ToComplex X)).re +
          (-b k) * (higherPoleBasis 2 (z₀ k) (r2ToComplex X)).im =
          (μ * higherPoleBasis 2 (z₀ k) (r2ToComplex X)).re := by
        simp [Complex.mul_re, μ]
        ring
      rw [hconj, hre]
    intro k
    exact ⟨huniq.1 k, neg_eq_zero.mp (huniq.2 k)⟩
  · have huniq := complexToR2_uniqueness hf (fun k ↦ -2 * a k) (fun k ↦ -2 * b k) fun X hX ↦ by
      have hsumX := hsum X hX
      simp only [planarMultipoleExpansion_apply] at hsumX
      rw [← hsumX]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      let μ : ℂ := ⟨-2 * a k, 2 * b k⟩
      have hre := re_mul_higherPoleBasis_three_eq (hX_ne hX k) μ
      have hconj : (-2 * a k) * (higherPoleBasis 3 (z₀ k) (r2ToComplex X)).re +
          (-2 * b k) * (higherPoleBasis 3 (z₀ k) (r2ToComplex X)).im =
          (μ * higherPoleBasis 3 (z₀ k) (r2ToComplex X)).re := by
        simp [Complex.mul_re, μ]
        ring
      rw [hconj, hre]
      simp [μ]
      ring
    intro k
    have ha : -2 * a k = 0 := huniq.1 k
    have hb : -2 * b k = 0 := huniq.2 k
    exact ⟨by linarith, by linarith⟩

/-- Uniqueness of normalized planar point-mass potentials on the exterior of the unit disk
`{X | 1 ≤ ‖X‖}` when the interior point-mass locations `X₀` satisfy `0 < ‖X₀ k‖ < 1` and are
pairwise distinct. -/
theorem r2NormalizedPointMass_eq_zero_iff {N_k : ℕ}
    {X₀ : Fin N_k → EuclideanSpace ℝ (Fin 2)}
    (hX₀_pos : ∀ k, 0 < ‖X₀ k‖) (hX₀_lt : ∀ k, ‖X₀ k‖ < 1)
    (hX₀_inj : Function.Injective X₀) (m : Fin N_k → ℝ) :
    (∀ X : EuclideanSpace ℝ (Fin 2), 1 ≤ ‖X‖ →
      planarNormalizedPointMassPotential m X₀ X = 0) ↔ (∀ k, m k = 0) := by
  refine ⟨fun hsum ↦ ?_, fun hm X _ ↦ Finset.sum_eq_zero fun k _ ↦ by simp [hm k]⟩
  let z₀ : Fin N_k → ℂ := fun k ↦ r2ToComplex (X₀ k)
  have hz₀_pos : ∀ k, 0 < ‖z₀ k‖ := fun k ↦ by rw [r2ToComplex.norm_map]; exact hX₀_pos k
  have hz₀_lt : ∀ k, ‖z₀ k‖ < 1 := fun k ↦ by rw [r2ToComplex.norm_map]; exact hX₀_lt k
  have hz₀_inj : Function.Injective z₀ := r2ToComplex.injective.comp hX₀_inj
  have hf := isUniqueComplexExpansion_complexLog hz₀_pos hz₀_lt hz₀_inj
  refine (complexToR2_uniqueness hf m 0 fun X hX ↦ ?_).1
  have hsumX := hsum X hX
  simp only [planarNormalizedPointMassPotential_apply] at hsumX
  rw [← hsumX]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hlt : ‖X₀ k‖ < ‖X‖ := (hX₀_lt k).trans_le hX
  rw [planarNormalizedLogBasis_eq_re_complexLogBasis hlt]
  simp [z₀]

/-- Uniqueness of planar point-mass potentials on the exterior of the unit disk `{X | 1 ≤ ‖X‖}`
when the interior point-mass locations `X₀` satisfy `0 < ‖X₀ k‖ < 1` and are pairwise
distinct. -/
theorem r2PointMass_eq_zero_iff {N_k : ℕ}
    {X₀ : Fin N_k → EuclideanSpace ℝ (Fin 2)}
    (hX₀_pos : ∀ k, 0 < ‖X₀ k‖) (hX₀_lt : ∀ k, ‖X₀ k‖ < 1)
    (hX₀_inj : Function.Injective X₀) (m : Fin N_k → ℝ) :
    (∀ X : EuclideanSpace ℝ (Fin 2), 1 ≤ ‖X‖ →
      planarPointMassPotential m X₀ X = 0) ↔ (∀ k, m k = 0) := by
  refine ⟨fun hsum ↦ ?_, fun hm X _ ↦ Finset.sum_eq_zero fun k _ ↦ by simp [hm k]⟩
  let M : ℝ := ∑ k, m k
  have hnorm_pot : ∀ X : EuclideanSpace ℝ (Fin 2), 1 ≤ ‖X‖ →
      planarNormalizedPointMassPotential m X₀ X = M * Real.log ‖X‖ := by
    intro X hX
    have hlt : ∀ k, ‖X₀ k‖ < ‖X‖ := fun k ↦ (hX₀_lt k).trans_le hX
    have hdec := planarPointMassPotential_eq_normalized_add m hlt
    rw [hsum X hX, Real.log_inv] at hdec
    change 0 = planarNormalizedPointMassPotential m X₀ X + M * -Real.log ‖X‖ at hdec
    linarith
  have hM0 : M = 0 := by
    by_contra hM
    let u : ℕ → EuclideanSpace ℝ (Fin 2) :=
      fun n ↦ ((n + 2 : ℕ) : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    have hu_norm : ∀ n : ℕ, ‖u n‖ = (n + 2 : ℝ) := by
      intro n
      have hsingle : ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ = 1 := by simp
      rw [norm_smul, Real.norm_of_nonneg (by positivity), hsingle, mul_one]
      push_cast; rfl
    have hu_ge : ∀ n : ℕ, 1 ≤ ‖u n‖ := fun n ↦ by
      rw [hu_norm n]; exact_mod_cast (by omega : 1 ≤ n + 2)
    have hu_cocompact : Filter.Tendsto u Filter.atTop
        (Filter.cocompact (EuclideanSpace ℝ (Fin 2))) := by
      refine tendsto_cocompact_of_tendsto_dist_comp_atTop
        (0 : EuclideanSpace ℝ (Fin 2)) ?_
      simp_rw [dist_zero_right, hu_norm]
      exact Filter.Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds
    have hpot_tend : Filter.Tendsto
        (fun n : ℕ ↦ planarNormalizedPointMassPotential m X₀ (u n)) Filter.atTop (𝓝 0) := by
      suffices h : ∀ s : Finset (Fin N_k), Filter.Tendsto
          (fun X ↦ ∑ k ∈ s, m k * planarNormalizedLogBasis (X₀ k) X)
          (Filter.cocompact (EuclideanSpace ℝ (Fin 2))) (𝓝 0) from
        (h Finset.univ).comp hu_cocompact
      intro s
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        simpa using (tendsto_const_nhds.mul
          (tendsto_planarNormalizedLogBasis_cocompact (X₀ a))).add ih
    have hlog_tend : Filter.Tendsto (fun n : ℕ ↦ Real.log ((n + 2 : ℕ) : ℝ))
        Filter.atTop (𝓝 0) := by
      have hrew : (fun n : ℕ ↦ Real.log ((n + 2 : ℕ) : ℝ)) =
          fun n : ℕ ↦ planarNormalizedPointMassPotential m X₀ (u n) / M := by
        ext n
        rw [hnorm_pot (u n) (hu_ge n), hu_norm n]
        push_cast
        field_simp [hM]
      rw [hrew]
      simpa using hpot_tend.div_const M
    exact not_tendsto_atTop_of_tendsto_nhds hlog_tend
      (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)))
  refine (r2NormalizedPointMass_eq_zero_iff hX₀_pos hX₀_lt hX₀_inj m).mp fun X hX ↦ ?_
  rw [hnorm_pot X hX, hM0, zero_mul]

/-- Uniqueness of planar point-dipole potentials on the exterior of the unit disk `{X | 1 ≤ ‖X‖}`
when the interior dipole locations `X₀` satisfy `0 < ‖X₀ k‖ < 1` and are pairwise distinct. -/
theorem r2PointDipole_eq_zero_iff {N_k : ℕ}
    {X₀ : Fin N_k → EuclideanSpace ℝ (Fin 2)}
    (hX₀_pos : ∀ k, 0 < ‖X₀ k‖) (hX₀_lt : ∀ k, ‖X₀ k‖ < 1)
    (hX₀_inj : Function.Injective X₀)
    (D : Fin N_k → EuclideanSpace ℝ (Fin 2)) :
    (∀ X : EuclideanSpace ℝ (Fin 2), 1 ≤ ‖X‖ →
      planarPointDipolePotential D X₀ X = 0) ↔ (∀ k, D k = 0) := by
  refine ⟨fun hsum ↦ ?_, fun hD X _ ↦ Finset.sum_eq_zero fun k _ ↦ by simp [hD k]⟩
  have hexp : ∀ X : EuclideanSpace ℝ (Fin 2), 1 ≤ ‖X‖ →
      planarMultipoleExpansion 1 (fun k ↦ D k 0) (fun k ↦ D k 1) X₀ X = 0 := by
    intro X hX
    have hdip := planarPointDipolePotential_eq_multipole D X₀
      fun k ↦ ne_of_norm_lt_one_of_one_le (hX₀_lt k) hX
    rw [hsum X hX] at hdip
    simpa [planarMultipoleExpansion_apply, planarMultipoleA, planarMultipoleB] using hdip.symm
  have hab := (r2HigherMultipole_eq_zero_iff (n := 1) (by omega) (by omega)
    hX₀_pos hX₀_lt hX₀_inj (fun k ↦ D k 0) (fun k ↦ D k 1)).mp hexp
  intro k; ext i; fin_cases i
  · exact (hab k).1
  · exact (hab k).2

/-- Uniqueness of planar point-quadrupole potentials on the exterior of the unit disk
`{X | 1 ≤ ‖X‖}` when the interior quadrupole locations `X₀` satisfy `0 < ‖X₀ k‖ < 1` and are
pairwise distinct. -/
theorem r2PointQuadrupole_eq_zero_iff {N_k : ℕ}
    {X₀ : Fin N_k → EuclideanSpace ℝ (Fin 2)}
    (hX₀_pos : ∀ k, 0 < ‖X₀ k‖) (hX₀_lt : ∀ k, ‖X₀ k‖ < 1)
    (hX₀_inj : Function.Injective X₀) (a b : Fin N_k → ℝ) :
    (∀ X : EuclideanSpace ℝ (Fin 2), 1 ≤ ‖X‖ →
      planarMultipoleExpansion 2 a b X₀ X = 0) ↔ (∀ k, a k = 0 ∧ b k = 0) :=
  r2HigherMultipole_eq_zero_iff (n := 2) (by omega) (by omega) hX₀_pos hX₀_lt hX₀_inj a b

private lemma norm_half_zero_bounds :
    0 < ‖(!₂[(1 / 2 : ℝ), 0] : EuclideanSpace ℝ (Fin 2))‖ ∧
      ‖(!₂[(1 / 2 : ℝ), 0] : EuclideanSpace ℝ (Fin 2))‖ < 1 := by
  have hsq : ‖(!₂[(1 / 2 : ℝ), 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 / 4 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; norm_num
  have hne : (!₂[(1 / 2 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) ≠ 0 := by
    intro h; have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h; norm_num at h0
  exact ⟨norm_pos_iff.mpr hne, (sq_lt_sq₀ (norm_nonneg _) (by norm_num)).mp (by linarith)⟩

/-- Counterexample on genuine interior and exterior points `X₀ = !₂[1 / 2, 0]` (`0 < ‖X₀‖ < 1`)
and `X = !₂[0, 1]` (`1 ≤ ‖X‖`) showing that `planarMultipoleB 1 X₀ X` does not equal
`-(X 0 - X₀ 0) / ‖X - X₀‖ ^ 2`. -/
theorem erratum_Av1_counterexample :
    ∃ X₀ X : EuclideanSpace ℝ (Fin 2),
      0 < ‖X₀‖ ∧ ‖X₀‖ < 1 ∧ 1 ≤ ‖X‖ ∧
        planarMultipoleB 1 X₀ X ≠ -(X 0 - X₀ 0) / ‖X - X₀‖ ^ 2 := by
  refine ⟨!₂[1 / 2, 0], !₂[0, 1], norm_half_zero_bounds.1, norm_half_zero_bounds.2, ?_, ?_⟩
  · exact (sq_le_sq₀ (by norm_num) (norm_nonneg _)).mp
      (by rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; norm_num)
  · have hne : (!₂[(0 : ℝ), 1] : EuclideanSpace ℝ (Fin 2)) ≠ !₂[1 / 2, 0] := by
      intro h; have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h; norm_num at h0
    rw [planarMultipoleB_one_eq hne, norm_sq_eq_coords_sq]
    norm_num

/-- Counterexample on genuine interior and exterior points `X₀ = !₂[1 / 2, 0]` (`0 < ‖X₀‖ < 1`),
`X = !₂[2, 0]` (`1 ≤ ‖X‖`), and `μ = 1` showing that `(μ * higherPoleBasis 6 ...).re` does
not equal the third-order multipole rational expression. -/
theorem erratum_Pvals_counterexample :
    ∃ (X₀ X : EuclideanSpace ℝ (Fin 2)) (μ : ℂ),
      0 < ‖X₀‖ ∧ ‖X₀‖ < 1 ∧ 1 ≤ ‖X‖ ∧
        (μ * higherPoleBasis 6 (r2ToComplex X₀) (r2ToComplex X)).re ≠
          (μ.re * (X 0 - X₀ 0) * ((X 0 - X₀ 0) ^ 2 - 3 * (X 1 - X₀ 1) ^ 2) +
            μ.im * (X 1 - X₀ 1) * (3 * (X 0 - X₀ 0) ^ 2 - (X 1 - X₀ 1) ^ 2)) /
              ‖X - X₀‖ ^ 6 := by
  refine ⟨!₂[1 / 2, 0], !₂[2, 0], 1, norm_half_zero_bounds.1, norm_half_zero_bounds.2, ?_, ?_⟩
  · exact (sq_le_sq₀ (by norm_num) (norm_nonneg _)).mp
      (by rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; norm_num)
  · have h6 : ‖(!₂[(2 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) - !₂[1 / 2, 0]‖ ^ 6 =
        (‖(!₂[(2 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) - !₂[1 / 2, 0]‖ ^ 2) ^ 3 := by ring
    rw [higherPoleBasis_apply, h6, norm_sq_eq_coords_sq]
    simp [r2ToComplex_apply]
    norm_num

end Papers.arxiv_0804_4436
