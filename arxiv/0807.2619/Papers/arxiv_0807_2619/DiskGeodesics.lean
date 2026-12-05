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

public import Mathlib.Topology.Instances.AddCircle.Defs
public import Papers.arxiv_0807_2619.ConjugacyAndOrbifold
public import Papers.arxiv_0807_2619.HyperbolicTiling
public import Papers.arxiv_0807_2619.TransferMatrix
public import TauCeti.Analysis.Complex.Conformal.Poincare.Geodesic
public import TauCeti.Analysis.Complex.Conformal.Poincare.OrthogonalCircle
public import TauCeti.Analysis.Complex.UpperHalfPlane.Cayley
public import TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic
public import TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic.Endpoint
public import TauCeti.Topology.Compactification.OnePoint.ProjectiveLine

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import TauCeti.Analysis.Complex.Conformal.Hyperbolic.ClosedForm

/-!
# Poincaré Disk Geodesics, Line Trichotomy, and Closed Orbifold Geodesics

This module formalizes the Poincaré unit-disk hyperbolic geometry, orthogonal-circle geodesics,
invariant hyperbolic axes, and closed orbifold geodesic projections from Barriuso, Monzón,
Sánchez-Soto, and Costa, *Escherlike quasiperiodic heterostructures* (`arXiv:0807.2619v1`,
lines 170–178, 193–207, and 430–434):

1. **Unit-disk hyperbolic isometries and Cayley metric identity**: Every `M : SU11` acts as a
   standard disk automorphism (`su11TransferEquiv`) and an isometry of `TauCeti.PoincareDisc`;
   `diskToUpperHalfPlaneEquiv : Complex.UnitDisc ≃ ℍ` is equivariant and scales distances by `2`.
2. **Hyperbolic lines and trichotomy**: `unitDiscGeodesicLine g` is a unit-speed geodesic in
   `TauCeti.PoincareDisc`, tracing either a Euclidean diameter or an orthogonal circular arc;
   distinct hyperbolic lines partition into mutually exclusive intersecting, parallel, and
   ultraparallel pairs, with concrete non-vacuity witnesses for all three types.
3. **Boundary Cayley map and invariant axes**: `boundaryCayleyExt : OnePoint ℝ → ℂ` identifies
   `OnePoint ℝ` equivariantly with `unitCircle`, and every hyperbolic `M : SU11` translates along
   an invariant geodesic connecting its two boundary fixed points.
4. **Closed geodesic projections**: Projecting the invariant axis of any hyperbolic
   `M ∈ fuchsianGroupAB` onto `ℍ / gammaThetaEffective` produces a non-constant periodic geodesic
   factoring continuously through `AddCircle p` (`p > 0`).

All results in this module are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_0807_2619

open Complex Matrix Matrix.SpecialLinearGroup Matrix.ProjectiveSpecialLinearGroup
  ModularGroup MulAction TauCeti TauCeti.UpperHalfPlane UpperHalfPlane
open scoped ComplexConjugate MatrixGroups OnePoint Topology

/-! ## 1. $\mathrm{SU}(1,1)$ Unit-Disk Isometries and Cayley Metric Identity -/

private lemma coe_su11_mul (M₁ M₂ : SU11) :
    (((M₁ * M₂ : SU11) : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) =
      ((M₁ : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) *
        ((M₂ : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) := rfl

private lemma coe_su11_one :
    (((1 : SU11) : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) = 1 := rfl

/-- The Möbius transfer action of `M : SU11` as a self-equivalence of `Complex.UnitDisc`
(`prlv1.tex:170–173`). -/
noncomputable def su11TransferEquiv (M : SU11) : Complex.UnitDisc ≃ Complex.UnitDisc where
  toFun z := Complex.UnitDisc.mk
    (transferFun ((M : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) (z : ℂ))
    ((mem_openUnitDisk_iff _).mp (((mem_SU11_iff _).mp M.2).transferFun_mem_openUnitDisk
      ((mem_openUnitDisk_iff _).mpr z.norm_lt_one)))
  invFun z := Complex.UnitDisc.mk
    (transferFun ((M⁻¹ : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) (z : ℂ))
    ((mem_openUnitDisk_iff _).mp (((mem_SU11_iff _).mp M⁻¹.2).transferFun_mem_openUnitDisk
      ((mem_openUnitDisk_iff _).mpr z.norm_lt_one)))
  left_inv z := by
    apply Complex.UnitDisc.coe_injective
    simp only [Complex.UnitDisc.coe_mk]
    have hmul := ((mem_SU11_iff _).mp M⁻¹.2).transferFun_mul ((mem_SU11_iff _).mp M.2)
      z.norm_lt_one.le
    rw [← coe_su11_mul, inv_mul_cancel, coe_su11_one, transferFun_one] at hmul
    exact hmul.symm
  right_inv z := by
    apply Complex.UnitDisc.coe_injective
    simp only [Complex.UnitDisc.coe_mk]
    have hmul := ((mem_SU11_iff _).mp M.2).transferFun_mul ((mem_SU11_iff _).mp M⁻¹.2)
      z.norm_lt_one.le
    rw [← coe_su11_mul, mul_inv_cancel, coe_su11_one, transferFun_one] at hmul
    exact hmul.symm

lemma su11TransferEquiv_def (M : SU11) (z : Complex.UnitDisc) :
    (su11TransferEquiv M z : ℂ) =
      transferFun ((M : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) (z : ℂ) := by rfl

@[simp] theorem coe_su11TransferEquiv_apply (M : SU11) (z : Complex.UnitDisc) :
    (su11TransferEquiv M z : ℂ) =
      transferFun ((M : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) (z : ℂ) := by rfl

@[simp] theorem su11TransferEquiv_one : su11TransferEquiv 1 = Equiv.refl Complex.UnitDisc := by
  ext z; simp

theorem su11TransferEquiv_mul (M₁ M₂ : SU11) :
    su11TransferEquiv (M₁ * M₂) = (su11TransferEquiv M₂).trans (su11TransferEquiv M₁) := by
  ext z
  simp only [coe_su11TransferEquiv_apply, Equiv.trans_apply, coe_su11_mul]
  exact ((mem_SU11_iff _).mp M₁.2).transferFun_mul ((mem_SU11_iff _).mp M₂.2)
    z.norm_lt_one.le

@[simp] theorem su11TransferEquiv_symm (M : SU11) :
    (su11TransferEquiv M).symm = su11TransferEquiv M⁻¹ := by
  ext z; rfl

/-- Identification of `su11TransferEquiv M` with `TauCeti.unitDiscStandardAutomorphismEquiv u a`
for `u = star α / α` and `a = -star β / star α`. -/
theorem su11TransferEquiv_eq_unitDiscStandardAutomorphismEquiv (M : SU11) :
    ∃ (u : Circle) (a : Complex.UnitDisc),
      (u : ℂ) = star (((M : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) 0 0) /
          ((M : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) 0 0 ∧
        (a : ℂ) = -star (((M : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) 0 1) /
          star (((M : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) 0 0) ∧
        su11TransferEquiv M = TauCeti.unitDiscStandardAutomorphismEquiv u a := by
  set X : Matrix (Fin 2) (Fin 2) ℂ := ((M : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ)
  set α : ℂ := X 0 0
  set β : ℂ := X 0 1
  have hSU : IsSU11 X := (mem_SU11_iff _).mp M.2
  have hα : α ≠ 0 := hSU.zero_zero_ne_zero
  have hαs : star α ≠ 0 := star_ne_zero.mpr hα
  have hu_norm : ‖star α / α‖ = 1 := by
    rw [norm_div, norm_star, div_self (norm_ne_zero_iff.mpr hα)]
  have ha_norm : ‖-star β / star α‖ < 1 := by
    rw [norm_div, norm_neg, norm_star, norm_star, div_lt_one (norm_pos_iff.mpr hα)]
    have hsq : ‖β‖ ^ 2 < ‖α‖ ^ 2 := by
      linarith [hSU.norm_zero_zero_sq_sub_norm_zero_one_sq]
    nlinarith [norm_nonneg α, norm_nonneg β]
  let u : Circle := ⟨star α / α, Metric.mem_sphere.mpr (by simpa [dist_zero_right] using hu_norm)⟩
  let a : Complex.UnitDisc := Complex.UnitDisc.mk (-star β / star α) ha_norm
  refine ⟨u, a, rfl, rfl, ?_⟩
  ext z
  rw [coe_su11TransferEquiv_apply, TauCeti.coe_unitDiscStandardAutomorphismEquiv_apply]
  have hden₁ : α + β * (z : ℂ) ≠ 0 := hSU.denom_ne_zero_of_norm_le_one z.norm_lt_one.le
  have hden₂ : 1 - (starRingEnd ℂ) (a : ℂ) * (z : ℂ) ≠ 0 :=
    TauCeti.one_sub_conj_mul_ne_zero_unitDisc z a
  have h10 : ((M : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = star β := hSU.one_zero
  have h11 : ((M : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = star α := hSU.one_one
  rw [transferFun_def, h10, h11]
  change (star β + star α * (z : ℂ)) / (α + β * (z : ℂ)) =
    (star α / α) * (((z : ℂ) - (-star β / star α)) /
      (1 - (starRingEnd ℂ) (-star β / star α) * (z : ℂ)))
  have hconj : (starRingEnd ℂ) (-star β / star α) = -β / α := by simp
  rw [hconj]
  field_simp [hα, hαs, hden₁]; ring

/-- Every `M : SU11` acts as an isometry of `TauCeti.PoincareDisc` (`prlv1.tex:170–173`). -/
theorem su11Transfer_isometry (M : SU11) :
    Isometry fun z : TauCeti.PoincareDisc =>
      Complex.UnitDisc.toPoincare (su11TransferEquiv M (TauCeti.PoincareDisc.toUnitDisc z)) := by
  obtain ⟨u, a, -, -, heq⟩ := su11TransferEquiv_eq_unitDiscStandardAutomorphismEquiv M
  simp only [heq]
  exact TauCeti.PoincareDisc.isometry_unitDiscStandardAutomorphismEquiv u a

/-- Hyperbolic distance on `Complex.UnitDisc` is invariant under `su11TransferEquiv M`. -/
theorem hyperbolicDist_su11TransferEquiv (M : SU11) (z w : Complex.UnitDisc) :
    TauCeti.hyperbolicDist (su11TransferEquiv M z : ℂ) (su11TransferEquiv M w : ℂ) =
      TauCeti.hyperbolicDist (z : ℂ) (w : ℂ) := by
  have h := (su11Transfer_isometry M).dist_eq
    (Complex.UnitDisc.toPoincare z) (Complex.UnitDisc.toPoincare w)
  simpa only [TauCeti.PoincareDisc.dist_eq, TauCeti.PoincareDisc.toUnitDisc_toPoincare] using h

/-- Inverse Cayley equivalence `Complex.UnitDisc ≃ ℍ` (`prlv1.tex:203–207`). -/
noncomputable def diskToUpperHalfPlaneEquiv : Complex.UnitDisc ≃ ℍ where
  toFun := diskToUpperHalfPlane
  invFun w := Complex.UnitDisc.mk (((w : ℂ) - Complex.I) / ((w : ℂ) + Complex.I)) <|
    (Metric.mem_ball.trans (by rw [dist_zero_right])).mp
      (TauCeti.bijOn_sub_I_div_add_I_upperHalfPlaneSet.mapsTo w.im_pos)
  left_inv z := by
    apply Complex.UnitDisc.coe_injective
    simp only [Complex.UnitDisc.coe_mk, coe_diskToUpperHalfPlane]
    have h1z : 1 - (z : ℂ) ≠ 0 := sub_ne_zero.mpr z.coe_ne_one.symm
    have hden : (diskToUpperHalfPlane z : ℂ) + Complex.I ≠ 0 :=
      TauCeti.add_I_ne_zero_of_im_nonneg (diskToUpperHalfPlane z).im_pos.le
    rw [coe_diskToUpperHalfPlane] at hden
    field_simp [h1z, hden]; ring
  right_inv w := by
    apply UpperHalfPlane.coe_injective
    simp only [coe_diskToUpperHalfPlane, Complex.UnitDisc.coe_mk]
    exact TauCeti.I_mul_one_add_sub_I_div_add_I_div_one_sub
      (TauCeti.add_I_ne_zero_of_im_nonneg w.im_pos.le)

lemma diskToUpperHalfPlaneEquiv_def :
    (diskToUpperHalfPlaneEquiv : Complex.UnitDisc → ℍ) = diskToUpperHalfPlane := by rfl

@[simp] theorem diskToUpperHalfPlaneEquiv_apply (z : Complex.UnitDisc) :
    diskToUpperHalfPlaneEquiv z = diskToUpperHalfPlane z := by rfl

@[simp] theorem coe_diskToUpperHalfPlaneEquiv_symm (w : ℍ) :
    (diskToUpperHalfPlaneEquiv.symm w : ℂ) =
      ((w : ℂ) - Complex.I) / ((w : ℂ) + Complex.I) := by rfl

theorem continuous_diskToUpperHalfPlane : Continuous diskToUpperHalfPlane := by
  rw [UpperHalfPlane.isOpenEmbedding_coe.isInducing.continuous_iff]
  have hfun : (UpperHalfPlane.coe ∘ diskToUpperHalfPlane) =
      fun z : Complex.UnitDisc => Complex.I * (1 + (z : ℂ)) / (1 - (z : ℂ)) :=
    funext coe_diskToUpperHalfPlane
  rw [hfun]
  refine (continuous_const.mul (continuous_const.add Complex.UnitDisc.continuous_coe)).div
    (continuous_const.sub Complex.UnitDisc.continuous_coe) fun z =>
    sub_ne_zero.mpr z.coe_ne_one.symm

theorem continuous_diskToUpperHalfPlaneEquiv_symm :
    Continuous diskToUpperHalfPlaneEquiv.symm := by
  rw [Complex.UnitDisc.isEmbedding_coe.isInducing.continuous_iff]
  refine (UpperHalfPlane.continuous_coe.sub continuous_const).div
    (UpperHalfPlane.continuous_coe.add continuous_const) fun w =>
    TauCeti.add_I_ne_zero_of_im_nonneg w.im_pos.le

/-- Equivariance of `diskToUpperHalfPlaneEquiv` with respect to `su11ToUpperHalfPlaneHom`
(`prlv1.tex:203–207`). -/
theorem diskToUpperHalfPlaneEquiv_su11TransferEquiv (M : SU11) (z : Complex.UnitDisc) :
    diskToUpperHalfPlaneEquiv (su11TransferEquiv M z) =
      su11ToUpperHalfPlaneHom M • diskToUpperHalfPlaneEquiv z := by
  rw [diskToUpperHalfPlaneEquiv_apply, diskToUpperHalfPlaneEquiv_apply]
  have hM := ((mem_SU11_iff _).mp M.2).diskToUpperHalfPlane_transferFun z
  have harg : su11TransferEquiv M z = Complex.UnitDisc.mk
      (transferFun ((M : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) (z : ℂ))
      ((mem_openUnitDisk_iff _).mp (((mem_SU11_iff _).mp M.2).transferFun_mem_openUnitDisk
        ((mem_openUnitDisk_iff _).mpr z.norm_lt_one))) := by rfl
  have hSL : su11ToUpperHalfPlaneSL2R ((M : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ)
      ((mem_SU11_iff _).mp M.2) = su11ToUpperHalfPlaneHom M :=
    Subtype.ext (by rw [su11ToUpperHalfPlaneSL2R_coe, su11ToUpperHalfPlaneHom_apply_coe])
  rw [harg, hM, hSL]

theorem diskToUpperHalfPlaneEquiv_symm_smul (M : SU11) (w : ℍ) :
    diskToUpperHalfPlaneEquiv.symm (su11ToUpperHalfPlaneHom M • w) =
      su11TransferEquiv M (diskToUpperHalfPlaneEquiv.symm w) := by
  apply diskToUpperHalfPlaneEquiv.injective
  rw [diskToUpperHalfPlaneEquiv_su11TransferEquiv, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply]

/-- Cayley metric identity: `dist` on `ℍ` equals `2 * TauCeti.hyperbolicDist` on
`Complex.UnitDisc` (`prlv1.tex:203–207`). -/
theorem dist_diskToUpperHalfPlane (z w : Complex.UnitDisc) :
    dist (diskToUpperHalfPlane z) (diskToUpperHalfPlane w) =
      2 * TauCeti.hyperbolicDist (z : ℂ) (w : ℂ) := by
  have hz : ‖(z : ℂ)‖ < 1 := z.norm_lt_one
  have hw : ‖(w : ℂ)‖ < 1 := w.norm_lt_one
  have h1z : 1 - (z : ℂ) ≠ 0 := sub_ne_zero.mpr z.coe_ne_one.symm
  have h1w : 1 - (w : ℂ) ≠ 0 := sub_ne_zero.mpr w.coe_ne_one.symm
  have him_expr : ∀ u : Complex.UnitDisc,
      (diskToUpperHalfPlane u).im = (1 - ‖(u : ℂ)‖ ^ 2) / ‖1 - (u : ℂ)‖ ^ 2 := fun u => by
    have hu_sq : ‖(u : ℂ)‖ ^ 2 = Complex.normSq (u : ℂ) := (Complex.normSq_eq_norm_sq _).symm
    have h1u_sq : ‖1 - (u : ℂ)‖ ^ 2 = Complex.normSq (1 - (u : ℂ)) :=
      (Complex.normSq_eq_norm_sq _).symm
    rw [hu_sq, h1u_sq, ← UpperHalfPlane.coe_im, coe_diskToUpperHalfPlane, Complex.div_im,
      Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add, Complex.mul_re,
      Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub]
    simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, zero_add,
      Complex.sub_re, Complex.sub_im, Complex.normSq_apply]
    ring
  have hdiff : dist ((diskToUpperHalfPlane z : ℂ)) ((diskToUpperHalfPlane w : ℂ)) ^ 2 =
      4 * ‖(z : ℂ) - (w : ℂ)‖ ^ 2 / (‖1 - (z : ℂ)‖ ^ 2 * ‖1 - (w : ℂ)‖ ^ 2) := by
    have hsub : (diskToUpperHalfPlane z : ℂ) - (diskToUpperHalfPlane w : ℂ) =
        2 * Complex.I * ((z : ℂ) - (w : ℂ)) / ((1 - (z : ℂ)) * (1 - (w : ℂ))) := by
      simp only [coe_diskToUpperHalfPlane]
      field_simp [h1z, h1w]
      ring
    rw [Complex.dist_eq, hsub, norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat,
      Complex.norm_I, mul_one, div_pow, mul_pow, mul_pow]
    norm_num
  have hcosh_eq : Real.cosh (dist (diskToUpperHalfPlane z) (diskToUpperHalfPlane w)) =
      Real.cosh (2 * TauCeti.hyperbolicDist (z : ℂ) (w : ℂ)) := by
    rw [UpperHalfPlane.cosh_dist, TauCeti.cosh_two_mul_hyperbolicDist hz hw, hdiff,
      him_expr z, him_expr w]
    have hnz : ‖1 - (z : ℂ)‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr h1z)
    have hnw : ‖1 - (w : ℂ)‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr h1w)
    have hdz : 1 - ‖(z : ℂ)‖ ^ 2 ≠ 0 :=
      (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one hz).ne'
    have hdw : 1 - ‖(w : ℂ)‖ ^ 2 ≠ 0 :=
      (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one hw).ne'
    field_simp [hnz, hnw, hdz, hdw]
    ring
  exact Real.cosh_strictMonoOn.injOn dist_nonneg
    (mul_nonneg (by norm_num) (TauCeti.hyperbolicDist_nonneg _ _)) hcosh_eq

/-! ## 2. Hyperbolic Lines in $\mathbb{D}$ and the Three Line Types -/

/-- Unit-speed geodesic line in `Complex.UnitDisc` transported from
`TauCeti.UpperHalfPlane.geodesicLine g` (`prlv1.tex:172–175`). -/
noncomputable def unitDiscGeodesicLine (g : PSL(2, ℝ)) (t : ℝ) : Complex.UnitDisc :=
  diskToUpperHalfPlaneEquiv.symm (TauCeti.UpperHalfPlane.geodesicLine g (2 * t))

lemma unitDiscGeodesicLine_def (g : PSL(2, ℝ)) (t : ℝ) :
    unitDiscGeodesicLine g t =
      diskToUpperHalfPlaneEquiv.symm (TauCeti.UpperHalfPlane.geodesicLine g (2 * t)) := by rfl

theorem diskToUpperHalfPlaneEquiv_unitDiscGeodesicLine (g : PSL(2, ℝ)) (t : ℝ) :
    diskToUpperHalfPlaneEquiv (unitDiscGeodesicLine g t) =
      TauCeti.UpperHalfPlane.geodesicLine g (2 * t) := by
  rw [unitDiscGeodesicLine_def, Equiv.apply_symm_apply]

@[simp] theorem diskToUpperHalfPlane_unitDiscGeodesicLine (g : PSL(2, ℝ)) (t : ℝ) :
    diskToUpperHalfPlane (unitDiscGeodesicLine g t) =
      TauCeti.UpperHalfPlane.geodesicLine g (2 * t) := by
  rw [← diskToUpperHalfPlaneEquiv_apply, diskToUpperHalfPlaneEquiv_unitDiscGeodesicLine]

theorem su11TransferEquiv_unitDiscGeodesicLine (M : SU11) (g : PSL(2, ℝ)) (t : ℝ) :
    su11TransferEquiv M (unitDiscGeodesicLine g t) =
      unitDiscGeodesicLine ((su11ToUpperHalfPlaneHom M : PSL(2, ℝ)) * g) t := by
  apply diskToUpperHalfPlaneEquiv.injective
  rw [diskToUpperHalfPlaneEquiv_su11TransferEquiv,
    diskToUpperHalfPlaneEquiv_unitDiscGeodesicLine,
    diskToUpperHalfPlaneEquiv_unitDiscGeodesicLine,
    ← UpperHalfPlane.pslMk_smul, TauCeti.UpperHalfPlane.smul_geodesicLine]

theorem unitDiscGeodesicLine_mul_dilation (g : PSL(2, ℝ)) (s t : ℝ) :
    unitDiscGeodesicLine (g * (Matrix.SpecialLinearGroup.dilation s : PSL(2, ℝ))) t =
      unitDiscGeodesicLine g (t + s / 2) := by
  rw [unitDiscGeodesicLine_def, unitDiscGeodesicLine_def,
    TauCeti.UpperHalfPlane.geodesicLine_mul_dilation,
    show s + 2 * t = 2 * (t + s / 2) by ring]

/-- Every `unitDiscGeodesicLine g` is an isometric embedding of `ℝ` into
`TauCeti.PoincareDisc`. -/
theorem isometry_unitDiscGeodesicLine (g : PSL(2, ℝ)) :
    Isometry fun t : ℝ => Complex.UnitDisc.toPoincare (unitDiscGeodesicLine g t) := by
  refine Isometry.of_dist_eq fun t₁ t₂ => ?_
  have hdist := dist_diskToUpperHalfPlane (unitDiscGeodesicLine g t₁) (unitDiscGeodesicLine g t₂)
  rw [← diskToUpperHalfPlaneEquiv_apply, ← diskToUpperHalfPlaneEquiv_apply,
    diskToUpperHalfPlaneEquiv_unitDiscGeodesicLine,
    diskToUpperHalfPlaneEquiv_unitDiscGeodesicLine,
    TauCeti.UpperHalfPlane.dist_geodesicLine] at hdist
  rw [TauCeti.PoincareDisc.dist_eq, TauCeti.PoincareDisc.toUnitDisc_toPoincare,
    TauCeti.PoincareDisc.toUnitDisc_toPoincare, Real.dist_eq]
  have h2 : |2 * t₁ - 2 * t₂| = 2 * |t₁ - t₂| := by
    rw [show 2 * t₁ - 2 * t₂ = 2 * (t₁ - t₂) by ring, abs_mul, abs_of_pos (by norm_num)]
  linarith

theorem continuous_unitDiscGeodesicLine (g : PSL(2, ℝ)) :
    Continuous (unitDiscGeodesicLine g) :=
  continuous_diskToUpperHalfPlaneEquiv_symm.comp
    ((TauCeti.UpperHalfPlane.isometry_geodesicLine g).continuous.comp
      (continuous_const.mul continuous_id))

/-- Every hyperbolic geodesic `unitDiscGeodesicLine g` traces either a Euclidean diameter or an
arc of a circle orthogonal to the unit circle (`prlv1.tex:172–175`). -/
theorem range_unitDiscGeodesicLine_eq_ball_inter_or (g : PSL(2, ℝ)) :
    (∃ v : ℂ, ‖v‖ = 1 ∧
        Set.range (fun t : ℝ => (unitDiscGeodesicLine g t : ℂ)) =
          Metric.ball (0 : ℂ) 1 ∩ {z : ℂ | (v * z).im = 0}) ∨
      ∃ c : ℂ, ∃ R : ℝ, 0 < R ∧ ‖c‖ ^ 2 = R ^ 2 + 1 ∧
        Set.range (fun t : ℝ => (unitDiscGeodesicLine g t : ℂ)) =
          Metric.ball (0 : ℂ) 1 ∩ Metric.sphere c R := by
  simpa [TauCeti.PoincareDisc.toUnitDisc_toPoincare] using
    TauCeti.PoincareDisc.range_coe_toUnitDisc_eq_ball_inter_or_of_isometry
      (isometry_unitDiscGeodesicLine g)

/-- A hyperbolic line in `openUnitDisk`, represented as either a Euclidean diameter or an
orthogonal circular arc (`prlv1.tex:172–175`). -/
def IsHyperbolicLine (L : Set ℂ) : Prop :=
  (∃ v : ℂ, ‖v‖ = 1 ∧ L = Metric.ball (0 : ℂ) 1 ∩ {z : ℂ | (v * z).im = 0}) ∨
    ∃ c : ℂ, ∃ R : ℝ, 0 < R ∧ ‖c‖ ^ 2 = R ^ 2 + 1 ∧
      L = Metric.ball (0 : ℂ) 1 ∩ Metric.sphere c R

lemma isHyperbolicLine_def (L : Set ℂ) :
    IsHyperbolicLine L ↔
      (∃ v : ℂ, ‖v‖ = 1 ∧ L = Metric.ball (0 : ℂ) 1 ∩ {z : ℂ | (v * z).im = 0}) ∨
        ∃ c : ℂ, ∃ R : ℝ, 0 < R ∧ ‖c‖ ^ 2 = R ^ 2 + 1 ∧
          L = Metric.ball (0 : ℂ) 1 ∩ Metric.sphere c R := by rfl

theorem isHyperbolicLine_range_unitDiscGeodesicLine (g : PSL(2, ℝ)) :
    IsHyperbolicLine (Set.range (fun t : ℝ => (unitDiscGeodesicLine g t : ℂ))) :=
  range_unitDiscGeodesicLine_eq_ball_inter_or g

theorem IsHyperbolicLine.subset_openUnitDisk {L : Set ℂ} (hL : IsHyperbolicLine L) :
    L ⊆ openUnitDisk := by
  rw [openUnitDisk_def]
  rcases hL with ⟨v, -, rfl⟩ | ⟨c, R, -, -, rfl⟩ <;> exact Set.inter_subset_left

private lemma isClosed_setOf_im_mul_eq_zero (v : ℂ) :
    IsClosed {z : ℂ | (v * z).im = 0} :=
  isClosed_eq (Complex.continuous_im.comp (continuous_const.mul continuous_id)) continuous_const

theorem IsHyperbolicLine.isClosed_preimage {L : Set ℂ} (hL : IsHyperbolicLine L) :
    IsClosed {z : Complex.UnitDisc | (z : ℂ) ∈ L} := by
  rcases hL with ⟨v, -, rfl⟩ | ⟨c, R, -, -, rfl⟩
  · have heq : {z : Complex.UnitDisc | (z : ℂ) ∈
        Metric.ball (0 : ℂ) 1 ∩ {z : ℂ | (v * z).im = 0}} =
        ((↑) : Complex.UnitDisc → ℂ) ⁻¹' {z : ℂ | (v * z).im = 0} := by
      ext z; simp [z.norm_lt_one]
    rw [heq]
    exact (isClosed_setOf_im_mul_eq_zero v).preimage Complex.UnitDisc.continuous_coe
  · have heq : {z : Complex.UnitDisc | (z : ℂ) ∈
        Metric.ball (0 : ℂ) 1 ∩ Metric.sphere c R} =
        ((↑) : Complex.UnitDisc → ℂ) ⁻¹' Metric.sphere c R := by
      ext z; simp [z.norm_lt_one]
    rw [heq]
    exact Metric.isClosed_sphere.preimage Complex.UnitDisc.continuous_coe

private lemma closure_ball_inter_diameter {v : ℂ} :
    closure (Metric.ball (0 : ℂ) 1 ∩ {z : ℂ | (v * z).im = 0}) =
      Metric.closedBall (0 : ℂ) 1 ∩ {z : ℂ | (v * z).im = 0} := by
  apply Set.Subset.antisymm
  · exact closure_minimal (Set.inter_subset_inter_left _ Metric.ball_subset_closedBall)
      (Metric.isClosed_closedBall.inter (isClosed_setOf_im_mul_eq_zero v))
  · intro z hz
    rcases hz with ⟨hz_b, hz_d⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hz_b
    rcases lt_or_eq_of_le hz_b with hlt | heq
    · exact subset_closure ⟨Metric.mem_ball.mpr (by simpa [dist_zero_right] using hlt), hz_d⟩
    · rw [Metric.mem_closure_iff]
      intro ε hε
      let t : ℝ := 1 - min (ε / 2) (1 / 2)
      have ht_pos : 0 < t := by have := min_le_right (ε / 2) (1 / 2); linarith
      have ht_lt : t < 1 := by
        have : 0 < min (ε / 2) (1 / 2) := lt_min (by linarith) (by norm_num)
        linarith
      refine ⟨(t : ℂ) * z, ⟨?_, ?_⟩, ?_⟩
      · rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos ht_pos, heq, mul_one]
        exact ht_lt
      · rw [Set.mem_ofPred_eq, show v * ((t : ℂ) * z) = (t : ℂ) * (v * z) by ring,
          Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
        rw [Set.mem_ofPred_eq] at hz_d
        rw [hz_d, mul_zero]
      · rw [dist_eq_norm, show z - (t : ℂ) * z = ((1 - t : ℝ) : ℂ) * z by push_cast; ring,
          norm_mul, Complex.norm_real, Real.norm_eq_abs, heq, mul_one,
          abs_of_pos (sub_pos.mpr ht_lt)]
        have := min_le_left (ε / 2) (1 / 2)
        linarith [show 1 - t = min (ε / 2) (1 / 2) by ring]

private lemma closure_ball_inter_orthogonal_sphere {c : ℂ} {R : ℝ} (hR : 0 < R)
    (horth : ‖c‖ ^ 2 = R ^ 2 + 1) :
    closure (Metric.ball (0 : ℂ) 1 ∩ Metric.sphere c R) =
      Metric.closedBall (0 : ℂ) 1 ∩ Metric.sphere c R := by
  apply Set.Subset.antisymm
  · exact closure_minimal (Set.inter_subset_inter_left _ Metric.ball_subset_closedBall)
      (Metric.isClosed_closedBall.inter Metric.isClosed_sphere)
  · intro z hz
    rcases hz with ⟨hz_b, hz_s⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hz_b
    rcases lt_or_eq_of_le hz_b with hlt | heq
    · exact subset_closure ⟨Metric.mem_ball.mpr (by simpa [dist_zero_right] using hlt), hz_s⟩
    · rw [Metric.mem_sphere, Complex.dist_eq] at hz_s
      let w : ℂ := z - c
      have hw : ‖w‖ = R := hz_s
      have hcw_normSq : (c * star w).re ^ 2 + (c * star w).im ^ 2 = ‖c‖ ^ 2 * ‖w‖ ^ 2 := by
        calc (c * star w).re ^ 2 + (c * star w).im ^ 2
            = Complex.normSq (c * star w) := by rw [Complex.normSq_apply]; ring
          _ = ‖c * star w‖ ^ 2 := Complex.normSq_eq_norm_sq _
          _ = ‖c‖ ^ 2 * ‖w‖ ^ 2 := by rw [norm_mul, norm_star, mul_pow]
      have hcw_re : (c * star w).re = -R ^ 2 := by
        have hz2 : ‖c + w‖ ^ 2 = 1 := by
          rw [show c + w = z by simp [w], heq, one_pow]
        have hexp : ‖c + w‖ ^ 2 = ‖c‖ ^ 2 + ‖w‖ ^ 2 + 2 * (c * star w).re := by
          simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re,
            Complex.add_im, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
          ring
        have hw2 : ‖w‖ ^ 2 = R ^ 2 := by rw [hw]
        linarith [horth, hw2]
      have hcw_im_sq : (c * star w).im ^ 2 = R ^ 2 := by
        rw [horth, hw] at hcw_normSq
        linarith [show (c * star w).re ^ 2 = R ^ 4 by rw [hcw_re]; ring]
      set m : ℝ := (c * star w).im
      have hm_abs : |m| = R := by
        rw [← Real.sqrt_sq_eq_abs, hcw_im_sq, Real.sqrt_sq hR.le]
      rw [Metric.mem_closure_iff]
      intro ε hε
      let δ : ℝ := min (min (ε / (2 * R + 1)) (Real.pi / 3)) (1 / (2 * R))
      have hδ_pos : 0 < δ := lt_min (lt_min (div_pos hε (by linarith)) (by positivity))
        (one_div_pos.mpr (by linarith))
      have hδ_le_pi : δ ≤ Real.pi / 3 := le_trans (min_le_left _ _) (min_le_right _ _)
      have hδ_le_invR : δ ≤ 1 / (2 * R) := min_le_right _ _
      have hδ_le_eps : δ ≤ ε / (2 * R + 1) := le_trans (min_le_left _ _) (min_le_left _ _)
      let θ : ℝ := if 0 < m then -δ else δ
      let u : ℂ := ((Real.cos θ : ℝ) : ℂ) + ((Real.sin θ : ℝ) : ℂ) * Complex.I
      have hu_norm : ‖u‖ = 1 := by
        have hu_sq : ‖u‖ ^ 2 = 1 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
          simp only [u, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
            Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
          have hsc := Real.sin_sq_add_cos_sq θ
          linear_combination hsc
        nlinarith [norm_nonneg u]
      have hm_sin : Real.sin θ * m = -R * Real.sin δ := by
        dsimp [θ]
        split_ifs with hm
        · have hmR : m = R := by rw [← abs_of_pos hm, hm_abs]
          rw [Real.sin_neg, hmR]; ring
        · push Not at hm
          have hmR : -m = R := by rw [← abs_of_nonpos hm, hm_abs]
          rw [← hmR]; ring
      have hcos_θ : Real.cos θ = Real.cos δ := by dsimp [θ]; split_ifs <;> simp
      have hsin_half_pos : 0 < Real.sin (δ / 2) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
      have hsin_half_le : Real.sin (δ / 2) ≤ δ / 2 := Real.sin_le (by linarith)
      have hcos_half_gt : (1 / 2 : ℝ) < Real.cos (δ / 2) := by
        have h1 : Real.cos (Real.pi / 6) ≤ Real.cos (δ / 2) :=
          Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
            (by linarith)
        rw [Real.cos_pi_div_six] at h1
        have hsq3 : (1 : ℝ) < Real.sqrt 3 := by
          rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
        linarith
      have h1sub_cos : 1 - Real.cos δ = 2 * Real.sin (δ / 2) ^ 2 := by
        have hcs := Real.cos_two_mul (δ / 2)
        rw [show 2 * (δ / 2) = δ by ring] at hcs
        have hsc := Real.sin_sq_add_cos_sq (δ / 2)
        linarith
      have hsin_double : Real.sin δ = 2 * Real.sin (δ / 2) * Real.cos (δ / 2) := by
        simpa [show 2 * (δ / 2) = δ by ring] using Real.sin_two_mul (δ / 2)
      have hnorm_lt : ‖c + u * w‖ < 1 := by
        have hsq_exp : ‖c + u * w‖ ^ 2 =
            ‖c‖ ^ 2 + ‖w‖ ^ 2 + 2 * (Real.cos θ * (c * star w).re + Real.sin θ * m) := by
          simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re,
            Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re,
            Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
            u, m]
          linear_combination (w.re ^ 2 + w.im ^ 2) * Real.sin_sq_add_cos_sq θ
        rw [horth, hw, hcos_θ, hcw_re, hm_sin] at hsq_exp
        have hstep1 : 1 - Real.cos δ ≤ δ * Real.sin (δ / 2) := by
          rw [h1sub_cos]
          have hle : 2 * Real.sin (δ / 2) ≤ δ := by linarith
          calc 2 * Real.sin (δ / 2) ^ 2 = (2 * Real.sin (δ / 2)) * Real.sin (δ / 2) := by ring
            _ ≤ δ * Real.sin (δ / 2) := mul_le_mul_of_nonneg_right hle hsin_half_pos.le
        have hstep2 : Real.sin (δ / 2) < Real.sin δ := by
          rw [hsin_double]
          have h1 : 1 < 2 * Real.cos (δ / 2) := by linarith
          calc Real.sin (δ / 2) = Real.sin (δ / 2) * 1 := by ring
            _ < Real.sin (δ / 2) * (2 * Real.cos (δ / 2)) :=
              mul_lt_mul_of_pos_left h1 hsin_half_pos
            _ = 2 * Real.sin (δ / 2) * Real.cos (δ / 2) := by ring
        have hRδ : R * δ ≤ 1 / 2 := by
          calc R * δ ≤ R * (1 / (2 * R)) := mul_le_mul_of_nonneg_left hδ_le_invR hR.le
            _ = 1 / 2 := by field_simp [hR.ne']
        have hmul_le : R * (1 - Real.cos δ) ≤ (1 / 2) * Real.sin (δ / 2) := by
          calc R * (1 - Real.cos δ)
              ≤ R * (δ * Real.sin (δ / 2)) := mul_le_mul_of_nonneg_left hstep1 hR.le
            _ = (R * δ) * Real.sin (δ / 2) := by ring
            _ ≤ (1 / 2) * Real.sin (δ / 2) := mul_le_mul_of_nonneg_right hRδ hsin_half_pos.le
        have hlt_sin : R * (1 - Real.cos δ) < Real.sin δ := by linarith
        have hpos_prod : 0 < 2 * R * (Real.sin δ - R * (1 - Real.cos δ)) :=
          mul_pos (by positivity) (by linarith)
        have hsq_lt : ‖c + u * w‖ ^ 2 < 1 := by linarith
        exact (sq_lt_one_iff₀ (norm_nonneg (c + u * w))).mp hsq_lt
      refine ⟨c + u * w,
        ⟨Metric.mem_ball.mpr (by simpa [dist_zero_right] using hnorm_lt), ?_⟩, ?_⟩
      · rw [Metric.mem_sphere, Complex.dist_eq, add_sub_cancel_left, norm_mul, hu_norm, one_mul,
          hw]
      · rw [dist_eq_norm, show z - (c + u * w) = (1 - u) * w by simp [w]; ring, norm_mul, hw]
        have h1u : ‖1 - u‖ ≤ δ := by
          have h1u_sq : ‖1 - u‖ ^ 2 = 2 * (1 - Real.cos θ) := by
            simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re,
              Complex.sub_im, Complex.one_re, Complex.one_im, Complex.add_re, Complex.add_im,
              Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
              Complex.I_im, u]
            linear_combination Real.sin_sq_add_cos_sq θ
          rw [hcos_θ, h1sub_cos] at h1u_sq
          have hsin_sq : Real.sin (δ / 2) ^ 2 ≤ (δ / 2) ^ 2 :=
            sq_le_sq' (by linarith) hsin_half_le
          have hle : ‖1 - u‖ ^ 2 ≤ δ ^ 2 := by linarith
          exact (sq_le_sq₀ (norm_nonneg (1 - u)) hδ_pos.le).mp hle
        have hmul : ‖1 - u‖ * R ≤ δ * R := mul_le_mul_of_nonneg_right h1u hR.le
        have hδR : δ * R < ε := by
          have hpos : 0 < 2 * R + 1 := by linarith
          calc δ * R ≤ (ε / (2 * R + 1)) * R := mul_le_mul_of_nonneg_right hδ_le_eps hR.le
            _ < (ε / (2 * R + 1)) * (2 * R + 1) := by
                exact mul_lt_mul_of_pos_left (by linarith) (div_pos hε hpos)
            _ = ε := div_mul_cancel₀ ε hpos.ne'
        linarith

theorem IsHyperbolicLine.closure_subset_closedBall {L : Set ℂ} (hL : IsHyperbolicLine L) :
    closure L ⊆ Metric.closedBall (0 : ℂ) 1 := by
  have hsub := hL.subset_openUnitDisk
  rw [openUnitDisk_def] at hsub
  exact closure_minimal (hsub.trans Metric.ball_subset_closedBall) Metric.isClosed_closedBall

/-- Two subsets of `openUnitDisk` are intersecting if they share a point in `openUnitDisk`
(`prlv1.tex:175–176`). -/
def AreIntersectingLines (L₁ L₂ : Set ℂ) : Prop :=
  (L₁ ∩ L₂).Nonempty

lemma areIntersectingLines_def (L₁ L₂ : Set ℂ) :
    AreIntersectingLines L₁ L₂ ↔ (L₁ ∩ L₂).Nonempty := by rfl

/-- Two subsets of `openUnitDisk` are parallel if their closures meet on the boundary circle
`unitCircle` (`prlv1.tex:176–177`). -/
def AreParallelLines (L₁ L₂ : Set ℂ) : Prop :=
  (closure L₁ ∩ closure L₂ ∩ unitCircle).Nonempty

lemma areParallelLines_def (L₁ L₂ : Set ℂ) :
    AreParallelLines L₁ L₂ ↔ (closure L₁ ∩ closure L₂ ∩ unitCircle).Nonempty := by rfl

/-- Two subsets of `openUnitDisk` are ultraparallel if they are neither intersecting nor parallel
(`prlv1.tex:177–178`). -/
def AreUltraparallelLines (L₁ L₂ : Set ℂ) : Prop :=
  Disjoint L₁ L₂ ∧ Disjoint (closure L₁ ∩ closure L₂) unitCircle

lemma areUltraparallelLines_def (L₁ L₂ : Set ℂ) :
    AreUltraparallelLines L₁ L₂ ↔
      Disjoint L₁ L₂ ∧ Disjoint (closure L₁ ∩ closure L₂) unitCircle := by rfl

theorem not_areIntersectingLines_of_areUltraparallelLines {L₁ L₂ : Set ℂ}
    (h : AreUltraparallelLines L₁ L₂) : ¬ AreIntersectingLines L₁ L₂ :=
  fun hint => Set.not_disjoint_iff.mpr hint h.1

theorem not_areParallelLines_of_areUltraparallelLines {L₁ L₂ : Set ℂ}
    (h : AreUltraparallelLines L₁ L₂) : ¬ AreParallelLines L₁ L₂ :=
  fun hpar => Set.not_disjoint_iff.mpr hpar h.2

private lemma inner_re_eq_one_of_mem_unitCircle_sphere {c ζ : ℂ} {R : ℝ}
    (horth : ‖c‖ ^ 2 = R ^ 2 + 1) (hζ : ‖ζ‖ = 1) (hsp : ‖ζ - c‖ = R) :
    (ζ * star c).re = 1 := by
  have hexp : ‖ζ - c‖ ^ 2 = ‖ζ‖ ^ 2 - 2 * (ζ * star c).re + ‖c‖ ^ 2 := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re,
      Complex.sub_im, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring
  rw [hsp, hζ, horth, one_pow] at hexp; linarith

private lemma two_mul_inner_re_of_mem_sphere {c z : ℂ} {R : ℝ}
    (horth : ‖c‖ ^ 2 = R ^ 2 + 1) (hsp : ‖z - c‖ = R) :
    2 * (z * star c).re = ‖z‖ ^ 2 + 1 := by
  have hexp : ‖z - c‖ ^ 2 = ‖z‖ ^ 2 - 2 * (z * star c).re + ‖c‖ ^ 2 := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re,
      Complex.sub_im, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring
  rw [hsp, horth] at hexp; linarith

private lemma diameter_eq_of_unit_mem {v₁ v₂ ζ : ℂ} (hv₁ : ‖v₁‖ = 1) (hv₂ : ‖v₂‖ = 1)
    (hζ : ‖ζ‖ = 1) (h₁ : (v₁ * ζ).im = 0) (h₂ : (v₂ * ζ).im = 0) :
    {z : ℂ | (v₁ * z).im = 0} = {z : ℂ | (v₂ * z).im = 0} := by
  have hmul : ∀ {v : ℂ}, ‖v‖ = 1 → (v * ζ).im = 0 → v = star ζ ∨ v = -star ζ := by
    intro v hv him
    have hre : v * ζ = (((v * ζ).re : ℝ) : ℂ) := Complex.ext rfl (by simpa using him)
    have hnorm : |(v * ζ).re| = 1 := by
      have := congrArg norm hre
      rw [norm_mul, hv, hζ, mul_one, Complex.norm_real, Real.norm_eq_abs] at this
      exact this.symm
    have hζs : ζ * star ζ = 1 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hζ, one_pow,
        Complex.ofReal_one]
    rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp hnorm with hr | hr
    · left; rw [hr, Complex.ofReal_one] at hre
      calc v = v * (ζ * star ζ) := by rw [hζs, mul_one]
        _ = (v * ζ) * star ζ := by ring
        _ = star ζ := by rw [hre, one_mul]
    · right; rw [hr, Complex.ofReal_neg, Complex.ofReal_one] at hre
      calc v = v * (ζ * star ζ) := by rw [hζs, mul_one]
        _ = (v * ζ) * star ζ := by ring
        _ = -star ζ := by rw [hre, neg_one_mul]
  rcases hmul hv₁ h₁ with rfl | rfl <;> rcases hmul hv₂ h₂ with rfl | rfl <;> ext z <;>
    simp only [Set.mem_ofPred_eq, neg_mul, Complex.neg_im, Complex.mul_im,
      Complex.star_def, Complex.conj_re, Complex.conj_im] <;>
    exact ⟨fun h => by linarith, fun h => by linarith⟩

private lemma not_mem_circle_and_diameter_inter {v c : ℂ} {R : ℝ} (hv : ‖v‖ = 1)
    (horth : ‖c‖ ^ 2 = R ^ 2 + 1) {z ζ : ℂ} (hz : ‖z‖ < 1) (hzv : (v * z).im = 0)
    (hzc : ‖z - c‖ = R) (hζ : ‖ζ‖ = 1) (hζv : (v * ζ).im = 0) (hζc : ‖ζ - c‖ = R) : False := by
  have hζ_re : (v * ζ).re ≠ 0 := fun h0 => by
    have hvz : v * ζ = 0 := Complex.ext h0 hζv
    have hn := congrArg norm hvz
    rw [norm_mul, hv, hζ, mul_one, norm_zero] at hn; norm_num at hn
  have hvζ : v * ζ = (((v * ζ).re : ℝ) : ℂ) := Complex.ext rfl (by simpa using hζv)
  have hvz : v * z = (((v * z).re : ℝ) : ℂ) := Complex.ext rfl (by simpa using hzv)
  let s : ℝ := (v * z).re / (v * ζ).re
  have hv0 : v ≠ 0 := norm_ne_zero_iff.mp (by rw [hv]; exact one_ne_zero)
  have hzs : z = (s : ℂ) * ζ := by
    apply mul_left_cancel₀ hv0
    rw [hvz, show v * ((s : ℂ) * ζ) = (s : ℂ) * (v * ζ) by ring, hvζ]
    push_cast [s]; rw [div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hζ_re)]
  have hs_lt : |s| < 1 := by
    have := congrArg norm hzs
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hζ, mul_one] at this; linarith
  have h1 := inner_re_eq_one_of_mem_unitCircle_sphere horth hζ hζc
  have h2 := two_mul_inner_re_of_mem_sphere horth hzc
  rw [hzs, show (s : ℂ) * ζ * star c = (s : ℂ) * (ζ * star c) by ring,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, h1, mul_one,
    norm_mul, Complex.norm_real, Real.norm_eq_abs, hζ, mul_one, sq_abs] at h2
  have hs1 : s = 1 := by nlinarith
  rw [hs1, abs_one] at hs_lt; exact lt_irrefl 1 hs_lt

/-- Two distinct hyperbolic lines cannot intersect both inside `openUnitDisk` and on
`unitCircle`. -/
theorem disjoint_closure_inter_unitCircle_of_areIntersectingLines {L₁ L₂ : Set ℂ}
    (h₁ : IsHyperbolicLine L₁) (h₂ : IsHyperbolicLine L₂) (hne : L₁ ≠ L₂)
    (hint : AreIntersectingLines L₁ L₂) :
    Disjoint (closure L₁ ∩ closure L₂) unitCircle := by
  rw [Set.disjoint_left]
  rintro ζ ⟨hζ₁, hζ₂⟩ hζC
  rw [mem_unitCircle_iff] at hζC
  obtain ⟨z, hz₁, hz₂⟩ := hint
  rcases h₁ with ⟨v₁, hv₁, rfl⟩ | ⟨c₁, R₁, hR₁, ho₁, rfl⟩ <;>
    rcases h₂ with ⟨v₂, hv₂, rfl⟩ | ⟨c₂, R₂, hR₂, ho₂, rfl⟩
  · rw [closure_ball_inter_diameter] at hζ₁ hζ₂
    exact hne (by rw [diameter_eq_of_unit_mem hv₁ hv₂ hζC hζ₁.2 hζ₂.2])
  · rw [closure_ball_inter_diameter] at hζ₁
    rw [closure_ball_inter_orthogonal_sphere hR₂ ho₂] at hζ₂
    exact not_mem_circle_and_diameter_inter hv₁ ho₂
      (by simpa [Metric.mem_ball, dist_zero_right] using hz₁.1) hz₁.2
      (by simpa [Metric.mem_sphere, Complex.dist_eq] using hz₂.2)
      hζC hζ₁.2 (by simpa [Metric.mem_sphere, Complex.dist_eq] using hζ₂.2)
  · rw [closure_ball_inter_orthogonal_sphere hR₁ ho₁] at hζ₁
    rw [closure_ball_inter_diameter] at hζ₂
    exact not_mem_circle_and_diameter_inter hv₂ ho₁
      (by simpa [Metric.mem_ball, dist_zero_right] using hz₂.1) hz₂.2
      (by simpa [Metric.mem_sphere, Complex.dist_eq] using hz₁.2)
      hζC hζ₂.2 (by simpa [Metric.mem_sphere, Complex.dist_eq] using hζ₁.2)
  · rw [closure_ball_inter_orthogonal_sphere hR₁ ho₁] at hζ₁
    rw [closure_ball_inter_orthogonal_sphere hR₂ ho₂] at hζ₂
    have hc_ne : c₁ ≠ c₂ := by
      rintro rfl
      have hRsq : R₁ ^ 2 = R₂ ^ 2 := by linarith
      have hR : R₁ = R₂ := by nlinarith
      subst hR; exact hne rfl
    have hζc₁ : ‖ζ - c₁‖ = R₁ := by simpa [Complex.dist_eq] using hζ₁.2
    have hζc₂ : ‖ζ - c₂‖ = R₂ := by simpa [Complex.dist_eq] using hζ₂.2
    have hzc₁ : ‖z - c₁‖ = R₁ := by simpa [Complex.dist_eq] using hz₁.2
    have hzc₂ : ‖z - c₂‖ = R₂ := by simpa [Complex.dist_eq] using hz₂.2
    have h1 := inner_re_eq_one_of_mem_unitCircle_sphere ho₁ hζC hζc₁
    have h2 := inner_re_eq_one_of_mem_unitCircle_sphere ho₂ hζC hζc₂
    have hz1 := two_mul_inner_re_of_mem_sphere ho₁ hzc₁
    have hz2 := two_mul_inner_re_of_mem_sphere ho₂ hzc₂
    let d : ℂ := c₁ - c₂
    have hd0 : d ≠ 0 := sub_ne_zero.mpr hc_ne
    have hsd : star d = star c₁ - star c₂ := star_sub c₁ c₂
    have hζd : (ζ * star d).re = 0 := by
      rw [hsd, mul_sub, Complex.sub_re]; linarith
    have hzd : (z * star d).re = 0 := by
      rw [hsd, mul_sub, Complex.sub_re]; linarith
    have hζ_im : ζ * star d = Complex.I * (((ζ * star d).im : ℝ) : ℂ) :=
      Complex.ext (by rw [hζd]; simp) (by simp)
    have hz_im : z * star d = Complex.I * (((z * star d).im : ℝ) : ℂ) :=
      Complex.ext (by rw [hzd]; simp) (by simp)
    have hζ_im0 : (ζ * star d).im ≠ 0 := fun h0 => by
      rcases mul_eq_zero.mp (by rw [hζ_im, h0]; simp : ζ * star d = 0) with hζ0 | hd'
      · have hn := congrArg norm hζ0; rw [hζC, norm_zero] at hn; norm_num at hn
      · exact hd0 (star_eq_zero.mp hd')
    let s : ℝ := (z * star d).im / (ζ * star d).im
    have hzs : z = (s : ℂ) * ζ := by
      apply mul_right_cancel₀ (star_ne_zero.mpr hd0)
      have hs_eq : (z * star d).im = s * (ζ * star d).im := (div_mul_cancel₀ _ hζ_im0).symm
      rw [hz_im, show (s : ℂ) * ζ * star d = (s : ℂ) * (ζ * star d) by ring, hζ_im, hs_eq]
      push_cast; ring
    have hs_lt : |s| < 1 := by
      have hnorm := congrArg norm hzs
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hζC, mul_one] at hnorm
      rw [← hnorm]; simpa [Metric.mem_ball, dist_zero_right] using hz₁.1
    rw [hzs, show (s : ℂ) * ζ * star c₁ = (s : ℂ) * (ζ * star c₁) by ring,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, h1, mul_one,
      norm_mul, Complex.norm_real, Real.norm_eq_abs, hζC, mul_one, sq_abs] at hz1
    have hs1 : s = 1 := by nlinarith
    rw [hs1, abs_one] at hs_lt; exact lt_irrefl 1 hs_lt

theorem not_areIntersectingLines_of_areParallelLines {L₁ L₂ : Set ℂ}
    (h₁ : IsHyperbolicLine L₁) (h₂ : IsHyperbolicLine L₂) (hne : L₁ ≠ L₂)
    (h : AreParallelLines L₁ L₂) : ¬ AreIntersectingLines L₁ L₂ :=
  fun hint => Set.not_disjoint_iff.mpr h
    (disjoint_closure_inter_unitCircle_of_areIntersectingLines h₁ h₂ hne hint)

/-- Trichotomy for hyperbolic lines in `openUnitDisk`: every pair of distinct hyperbolic lines
is uniquely intersecting, parallel, or ultraparallel (`prlv1.tex:175–178`). -/
theorem hyperbolicLines_trichotomy {L₁ L₂ : Set ℂ} (h₁ : IsHyperbolicLine L₁)
    (h₂ : IsHyperbolicLine L₂) (hne : L₁ ≠ L₂) :
    (AreIntersectingLines L₁ L₂ ∧ ¬ AreParallelLines L₁ L₂ ∧ ¬ AreUltraparallelLines L₁ L₂) ∨
      (AreParallelLines L₁ L₂ ∧ ¬ AreIntersectingLines L₁ L₂ ∧ ¬ AreUltraparallelLines L₁ L₂) ∨
      (AreUltraparallelLines L₁ L₂ ∧ ¬ AreIntersectingLines L₁ L₂ ∧
        ¬ AreParallelLines L₁ L₂) := by
  by_cases hint : (L₁ ∩ L₂).Nonempty
  · have hbd_disj := disjoint_closure_inter_unitCircle_of_areIntersectingLines h₁ h₂ hne hint
    exact Or.inl ⟨hint, fun hpar => Set.not_disjoint_iff.mpr hpar hbd_disj,
      fun hult => Set.not_disjoint_iff.mpr hint hult.1⟩
  · have hdisj : Disjoint L₁ L₂ :=
      Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp hint)
    by_cases hbd : (closure L₁ ∩ closure L₂ ∩ unitCircle).Nonempty
    · exact Or.inr (Or.inl ⟨hbd,
        not_areIntersectingLines_of_areParallelLines h₁ h₂ hne hbd,
        fun hult => Set.not_disjoint_iff.mpr hbd hult.2⟩)
    · have hult : AreUltraparallelLines L₁ L₂ := ⟨hdisj,
        Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp hbd)⟩
      exact Or.inr (Or.inr ⟨hult, not_areIntersectingLines_of_areUltraparallelLines hult,
        not_areParallelLines_of_areUltraparallelLines hult⟩)

/-- Non-vacuity witness for intersecting hyperbolic lines in `openUnitDisk`. -/
theorem intersectingLines_witness :
    ∃ L₁ L₂ : Set ℂ, IsHyperbolicLine L₁ ∧ IsHyperbolicLine L₂ ∧ L₁ ≠ L₂ ∧
      AreIntersectingLines L₁ L₂ := by
  let L₁ : Set ℂ := Metric.ball (0 : ℂ) 1 ∩ {z : ℂ | ((1 : ℂ) * z).im = 0}
  let L₂ : Set ℂ := Metric.ball (0 : ℂ) 1 ∩ {z : ℂ | (Complex.I * z).im = 0}
  refine ⟨L₁, L₂, Or.inl ⟨1, norm_one, rfl⟩, Or.inl ⟨Complex.I, Complex.norm_I, rfl⟩, ?_, ?_⟩
  · intro heq
    have hmem : (1 / 2 : ℂ) ∈ L₁ :=
      ⟨Metric.mem_ball.mpr (by simp [dist_zero_right]; norm_num), by simp⟩
    rw [heq] at hmem; norm_num [L₂] at hmem
  · exact ⟨0, ⟨Metric.mem_ball_self zero_lt_one, by simp⟩,
      ⟨Metric.mem_ball_self zero_lt_one, by simp⟩⟩

/-- Non-vacuity witness for parallel hyperbolic lines in `openUnitDisk`. -/
theorem parallelLines_witness :
    ∃ L₁ L₂ : Set ℂ, IsHyperbolicLine L₁ ∧ IsHyperbolicLine L₂ ∧ L₁ ≠ L₂ ∧
      AreParallelLines L₁ L₂ := by
  let L₁ : Set ℂ := Metric.ball (0 : ℂ) 1 ∩ {z : ℂ | ((1 : ℂ) * z).im = 0}
  let L₂ : Set ℂ := Metric.ball (0 : ℂ) 1 ∩ Metric.sphere (1 + Complex.I) 1
  have ho₂ : ‖(1 + Complex.I : ℂ)‖ ^ 2 = (1 : ℝ) ^ 2 + 1 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; norm_num
  refine ⟨L₁, L₂, Or.inl ⟨1, norm_one, rfl⟩, Or.inr ⟨1 + Complex.I, 1, one_pos, ho₂, rfl⟩,
    ?_, ⟨1, ⟨?_, ?_⟩, by simp⟩⟩
  · intro heq
    have h0 : (0 : ℂ) ∈ L₁ := ⟨Metric.mem_ball_self zero_lt_one, by simp⟩
    rw [heq] at h0
    have hsp := h0.2
    rw [Metric.mem_sphere, dist_zero_left, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ho₂] at hsp
    norm_num at hsp
  · rw [closure_ball_inter_diameter]; exact ⟨Metric.mem_closedBall.mpr (by simp), by simp⟩
  · rw [closure_ball_inter_orthogonal_sphere one_pos ho₂]
    refine ⟨Metric.mem_closedBall.mpr (by simp), ?_⟩
    rw [Metric.mem_sphere, Complex.dist_eq, show (1 : ℂ) - (1 + Complex.I) = -Complex.I by ring,
      norm_neg, Complex.norm_I]

/-- Non-vacuity witness for ultraparallel hyperbolic lines in `openUnitDisk`. -/
theorem ultraparallelLines_witness :
    ∃ L₁ L₂ : Set ℂ, IsHyperbolicLine L₁ ∧ IsHyperbolicLine L₂ ∧ L₁ ≠ L₂ ∧
      AreUltraparallelLines L₁ L₂ := by
  let L₁ : Set ℂ := Metric.ball (0 : ℂ) 1 ∩ Metric.sphere (5 / 4 : ℂ) (3 / 4)
  let L₂ : Set ℂ := Metric.ball (0 : ℂ) 1 ∩ Metric.sphere (-(5 / 4) : ℂ) (3 / 4)
  have ho₁ : ‖(5 / 4 : ℂ)‖ ^ 2 = (3 / 4 : ℝ) ^ 2 + 1 := by norm_num
  have ho₂ : ‖(-(5 / 4) : ℂ)‖ ^ 2 = (3 / 4 : ℝ) ^ 2 + 1 := by norm_num
  have hcl_disj : Disjoint (closure L₁) (closure L₂) := by
    rw [closure_ball_inter_orthogonal_sphere (by norm_num) ho₁,
      closure_ball_inter_orthogonal_sphere (by norm_num) ho₂, Set.disjoint_left]
    rintro z ⟨_, h1⟩ ⟨_, h2⟩; rw [Metric.mem_sphere, Complex.dist_eq] at h1 h2
    have hre1 : |z.re - 5 / 4| ≤ 3 / 4 := by
      simpa using (Complex.abs_re_le_norm (z - (5 / 4 : ℂ))).trans h1.le
    have hre2 : |z.re + 5 / 4| ≤ 3 / 4 := by
      simpa [sub_neg_eq_add] using (Complex.abs_re_le_norm (z - (-(5 / 4) : ℂ))).trans h2.le
    linarith [abs_le.mp hre1, abs_le.mp hre2]
  have hdisj : Disjoint L₁ L₂ := hcl_disj.mono subset_closure subset_closure
  refine ⟨L₁, L₂, Or.inr ⟨5 / 4, 3 / 4, by norm_num, ho₁, rfl⟩,
    Or.inr ⟨-(5 / 4), 3 / 4, by norm_num, ho₂, rfl⟩, ?_, hdisj, ?_⟩
  · intro heq
    have hmem : (1 / 2 : ℂ) ∈ L₁ := by
      refine ⟨Metric.mem_ball.mpr (by simp [dist_zero_right]; norm_num), ?_⟩
      rw [Metric.mem_sphere, Complex.dist_eq,
        show (1 / 2 : ℂ) - 5 / 4 = ((-3 / 4 : ℝ) : ℂ) by norm_num,
        Complex.norm_real, Real.norm_eq_abs]; norm_num
    exact hdisj.le_bot ⟨hmem, heq ▸ hmem⟩
  · rw [Set.disjoint_left]; rintro z ⟨hz1, hz2⟩ _; exact hcl_disj.le_bot ⟨hz1, hz2⟩

/-! ## 3. Boundary Cayley Map and Invariant Geodesic Axis -/

/-- Extended boundary Cayley map `OnePoint ℝ → ℂ`, sending `∞ ↦ 1` and `x ↦ (x - i)/(x + i)`
(`prlv1.tex:193–207`). -/
noncomputable def boundaryCayleyExt (ξ : OnePoint ℝ) : ℂ :=
  ξ.elim 1 (fun x => (TauCeti.boundaryCayley x : ℂ))

lemma boundaryCayleyExt_def :
    boundaryCayleyExt =
      fun ξ : OnePoint ℝ => ξ.elim 1 (fun x => (TauCeti.boundaryCayley x : ℂ)) := by rfl

@[simp] theorem boundaryCayleyExt_infty : boundaryCayleyExt ∞ = 1 := by rfl

@[simp] theorem boundaryCayleyExt_coe (x : ℝ) :
    boundaryCayleyExt (x : OnePoint ℝ) = (TauCeti.boundaryCayley x : ℂ) := by rfl

theorem boundaryCayleyExt_mem_unitCircle (ξ : OnePoint ℝ) :
    boundaryCayleyExt ξ ∈ unitCircle := by
  rw [mem_unitCircle_iff]; induction ξ using OnePoint.rec <;> simp

theorem boundaryCayleyExt_injective : Function.Injective boundaryCayleyExt := by
  intro ξ η h
  induction ξ using OnePoint.rec with
  | infty =>
    induction η using OnePoint.rec with
    | infty => rfl
    | coe y =>
      simp only [boundaryCayleyExt_infty, boundaryCayleyExt_coe] at h
      exact absurd (Circle.ext h.symm) (TauCeti.boundaryCayley_ne_one y)
  | coe x =>
    induction η using OnePoint.rec with
    | infty =>
      simp only [boundaryCayleyExt_infty, boundaryCayleyExt_coe] at h
      exact absurd (Circle.ext h) (TauCeti.boundaryCayley_ne_one x)
    | coe y =>
      simp only [boundaryCayleyExt_coe, TauCeti.coe_boundaryCayley] at h
      have hxy := TauCeti.injOn_sub_I_div_add_I
        (TauCeti.add_I_ne_zero_of_im_nonneg (by simp))
        (TauCeti.add_I_ne_zero_of_im_nonneg (by simp)) h
      exact congrArg ((↑) : ℝ → OnePoint ℝ) (Complex.ofReal_injective hxy)

theorem range_boundaryCayleyExt : Set.range boundaryCayleyExt = unitCircle := by
  apply Set.Subset.antisymm
  · rintro _ ⟨ξ, rfl⟩; exact boundaryCayleyExt_mem_unitCircle ξ
  · intro w hw; rw [mem_unitCircle_iff] at hw
    by_cases hw1 : w = 1
    · exact ⟨∞, by simp [hw1]⟩
    · have hw_mem : w ∈ Metric.closedBall (0 : ℂ) 1 \ {1} :=
        ⟨Metric.mem_closedBall.mpr (by simpa [dist_zero_right] using hw.le), hw1⟩
      obtain ⟨z, hz_im, hz_eq⟩ := TauCeti.bijOn_sub_I_div_add_I_im_nonneg.surjOn hw_mem
      dsimp only at hz_eq
      have hz_im0 : z.im = 0 := by
        by_contra hne
        have hlt := (TauCeti.norm_sub_I_div_add_I_lt_one_iff
          (TauCeti.add_I_ne_zero_of_im_nonneg hz_im)).mpr (lt_of_le_of_ne hz_im (Ne.symm hne))
        rw [hz_eq, hw] at hlt; exact lt_irrefl 1 hlt
      refine ⟨(z.re : OnePoint ℝ), ?_⟩
      rw [boundaryCayleyExt_coe, TauCeti.coe_boundaryCayley,
        ← (Complex.ext rfl (by simp [hz_im0]) : z = (z.re : ℂ)), hz_eq]

private lemma cayleyMatrix_conj_eq (M : SU11) :
    ((M : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) * !![-Complex.I, 1; -Complex.I, -1] =
      !![-Complex.I, 1; -Complex.I, -1] *
        ((su11ToUpperHalfPlaneHom M : SL(2, ℝ)) :
          Matrix (Fin 2) (Fin 2) ℝ).map Complex.ofReal := by
  let X : Matrix (Fin 2) (Fin 2) ℂ := ((M : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ)
  let N : Matrix (Fin 2) (Fin 2) ℝ :=
    ((su11ToUpperHalfPlaneHom M : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ)
  have hSU : IsSU11 X := (mem_SU11_iff _).mp M.2
  have hconj := hSU.cayleyUpperHalfConj_eq
  have hA : su11ToUpperHalfPlaneSL2R X hSU = su11ToUpperHalfPlaneHom M :=
    Subtype.ext (by rw [su11ToUpperHalfPlaneSL2R_coe, su11ToUpperHalfPlaneHom_apply_coe])
  rw [hA] at hconj
  have hK : !![-Complex.I, (1 : ℂ); -Complex.I, -1] = (2 : ℂ) • cayleyUpperHalfConjMatrix⁻¹ := by
    rw [cayleyUpperHalfConjMatrix_inv, smul_smul]; norm_num
  have hKC : cayleyUpperHalfConjMatrix⁻¹ * cayleyUpperHalfConjMatrix = 1 := by
    rw [cayleyUpperHalfConjMatrix_inv, cayleyUpperHalfConjMatrix_def]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;> rw [Complex.I_sq] <;> norm_num
  calc X * !![-Complex.I, 1; -Complex.I, -1]
      = (2 : ℂ) • (cayleyUpperHalfConjMatrix⁻¹ *
          (cayleyUpperHalfConjMatrix * X * cayleyUpperHalfConjMatrix⁻¹)) := by
        rw [hK, Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hKC, one_mul]
    _ = (2 : ℂ) • (cayleyUpperHalfConjMatrix⁻¹ * N.map Complex.ofReal) := by rw [hconj]
    _ = !![-Complex.I, 1; -Complex.I, -1] * N.map Complex.ofReal := by rw [hK, Matrix.smul_mul]

/-- Equivariance of `boundaryCayleyExt` between `transferFun M` on `unitCircle` and the
`PSL(2, ℝ)` action on `OnePoint ℝ`. -/
theorem transferFun_boundaryCayleyExt (M : SU11) (ξ : OnePoint ℝ) :
    transferFun ((M : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) (boundaryCayleyExt ξ) =
      boundaryCayleyExt ((su11ToUpperHalfPlaneHom M : PSL(2, ℝ)) • ξ) := by
  let X : Matrix (Fin 2) (Fin 2) ℂ := ((M : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ)
  let A : SL(2, ℝ) := su11ToUpperHalfPlaneHom M
  let K : Matrix (Fin 2) (Fin 2) ℂ := !![-Complex.I, 1; -Complex.I, -1]
  have hSU : IsSU11 X := (mem_SU11_iff _).mp M.2
  have hden : X 0 0 + X 0 1 * boundaryCayleyExt ξ ≠ 0 :=
    hSU.denom_ne_zero_of_norm_le_one
      ((mem_unitCircle_iff _).mp (boundaryCayleyExt_mem_unitCircle ξ)).le
  have hconj := congrArg (fun M => M.mulVec) (cayleyMatrix_conj_eq M)
  have hcore : ∀ (v : Fin 2 → ℝ), ∀ (w₀ : ℂ), w₀ ≠ 0 →
      K.mulVec (Complex.ofReal ∘ v) 0 = w₀ →
      K.mulVec (Complex.ofReal ∘ v) 1 = w₀ * boundaryCayleyExt ξ →
      transferFun X (boundaryCayleyExt ξ) =
        K.mulVec (Complex.ofReal ∘ (A : Matrix (Fin 2) (Fin 2) ℝ).mulVec v) 1 /
          K.mulVec (Complex.ofReal ∘ (A : Matrix (Fin 2) (Fin 2) ℝ).mulVec v) 0 := by
    intro v w₀ hw₀ h0 h1
    have hmul : X.mulVec (K.mulVec (Complex.ofReal ∘ v)) =
        K.mulVec (Complex.ofReal ∘ (A : Matrix (Fin 2) (Fin 2) ℝ).mulVec v) := by
      have hmap : ((A : Matrix (Fin 2) (Fin 2) ℝ).map Complex.ofReal).mulVec
            (Complex.ofReal ∘ v) =
          Complex.ofReal ∘ ((A : Matrix (Fin 2) (Fin 2) ℝ).mulVec v) := by
        ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      rw [← hmap, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      exact congrFun hconj (Complex.ofReal ∘ v)
    have hx0' : (X.mulVec (K.mulVec (Complex.ofReal ∘ v))) 0 =
        X 0 0 * (K.mulVec (Complex.ofReal ∘ v)) 0 +
          X 0 1 * (K.mulVec (Complex.ofReal ∘ v)) 1 := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hx1' : (X.mulVec (K.mulVec (Complex.ofReal ∘ v))) 1 =
        X 1 0 * (K.mulVec (Complex.ofReal ∘ v)) 0 +
          X 1 1 * (K.mulVec (Complex.ofReal ∘ v)) 1 := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [← hmul, hx0', hx1', h0, h1,
      show X 0 0 * w₀ + X 0 1 * (w₀ * boundaryCayleyExt ξ) =
        w₀ * (X 0 0 + X 0 1 * boundaryCayleyExt ξ) by ring,
      show X 1 0 * w₀ + X 1 1 * (w₀ * boundaryCayleyExt ξ) =
        w₀ * (X 1 0 + X 1 1 * boundaryCayleyExt ξ) by ring,
      mul_div_mul_left _ _ hw₀, transferFun_def]
  have hratio : ∀ (a c : ℝ), -Complex.I * (a : ℂ) + (c : ℂ) ≠ 0 →
      (-Complex.I * (a : ℂ) - (c : ℂ)) / (-Complex.I * (a : ℂ) + (c : ℂ)) =
        boundaryCayleyExt (if c = 0 then ∞ else ((a / c : ℝ) : OnePoint ℝ)) := by
    intro a c hne
    by_cases hc : c = 0
    · simp only [hc, Complex.ofReal_zero, sub_zero, add_zero, ↓reduceIte,
        boundaryCayleyExt_infty]
      rw [hc, Complex.ofReal_zero, add_zero] at hne; exact div_self hne
    · simp only [hc, ↓reduceIte, boundaryCayleyExt_coe, TauCeti.coe_boundaryCayley]
      have hcC : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
      have hac : (a : ℂ) / (c : ℂ) + Complex.I ≠ 0 :=
        TauCeti.add_I_ne_zero_of_im_nonneg (by simp)
      push_cast; rw [div_eq_div_iff hne hac]; field_simp [hcC]
      ring_nf; rw [Complex.I_sq]; ring
  induction ξ using OnePoint.rec with
  | infty =>
    have hres := hcore ![1, 0] (-Complex.I) (neg_ne_zero.mpr Complex.I_ne_zero)
      (by simp [K, Matrix.mulVec, dotProduct, Fin.sum_univ_two])
      (by simp [K, Matrix.mulVec, dotProduct, Fin.sum_univ_two])
    have hK0 : K.mulVec (Complex.ofReal ∘ (A : Matrix (Fin 2) (Fin 2) ℝ).mulVec ![1, 0]) 0 =
        -Complex.I * (A 0 0 : ℂ) + (A 1 0 : ℂ) := by
      simp [K, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hK1 : K.mulVec (Complex.ofReal ∘ (A : Matrix (Fin 2) (Fin 2) ℝ).mulVec ![1, 0]) 1 =
        -Complex.I * (A 0 0 : ℂ) - (A 1 0 : ℂ) := by
      simp [K, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
    have hne : -Complex.I * (A 0 0 : ℂ) + (A 1 0 : ℂ) ≠ 0 := fun h0 => by
      have hre := congrArg Complex.re h0; have him := congrArg Complex.im h0
      simp only [Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.I_re, Complex.neg_im,
        Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_im, Complex.mul_im,
        zero_mul, zero_add, Complex.zero_re, Complex.zero_im, neg_zero] at hre him
      have hdet := A.det_coe
      rw [Matrix.det_fin_two, show (A : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = 0 by linarith,
        show (A : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0 by linarith] at hdet
      norm_num at hdet
    rw [hres, hK0, hK1, hratio (A 0 0) (A 1 0) hne, OnePoint.pslMk_smul,
      OnePoint.smul_infty_eq_ite]
    simp only [A, Matrix.SpecialLinearGroup.coe_GL_coe_matrix]
    congr 1
  | coe x =>
    have hw0 : -Complex.I * ((x : ℂ) + Complex.I) ≠ 0 :=
      mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)
        (TauCeti.add_I_ne_zero_of_im_nonneg (by simp))
    have hres := hcore ![x, 1] (-Complex.I * ((x : ℂ) + Complex.I)) hw0
      (by
        simp [K, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        ring_nf; rw [Complex.I_sq]; ring)
      (by
        simp only [K, Matrix.mulVec, dotProduct, Fin.sum_univ_two, boundaryCayleyExt_coe,
          TauCeti.coe_boundaryCayley, Function.comp_apply, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofReal_one]
        have hxI : (x : ℂ) + Complex.I ≠ 0 := TauCeti.add_I_ne_zero_of_im_nonneg (by simp)
        field_simp [hxI]; ring_nf; rw [Complex.I_sq]; ring)
    let a' : ℝ := A 0 0 * x + A 0 1
    let c' : ℝ := A 1 0 * x + A 1 1
    have hK0 : K.mulVec (Complex.ofReal ∘ (A : Matrix (Fin 2) (Fin 2) ℝ).mulVec ![x, 1]) 0 =
        -Complex.I * (a' : ℂ) + (c' : ℂ) := by
      simp [K, Matrix.mulVec, dotProduct, Fin.sum_univ_two, a', c']
    have hK1 : K.mulVec (Complex.ofReal ∘ (A : Matrix (Fin 2) (Fin 2) ℝ).mulVec ![x, 1]) 1 =
        -Complex.I * (a' : ℂ) - (c' : ℂ) := by
      simp [K, Matrix.mulVec, dotProduct, Fin.sum_univ_two, a', c']; ring
    have hne : -Complex.I * (a' : ℂ) + (c' : ℂ) ≠ 0 := fun h0 => by
      have hre := congrArg Complex.re h0; have him := congrArg Complex.im h0
      simp only [Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.I_re, Complex.neg_im,
        Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_im, Complex.mul_im,
        zero_mul, zero_add, Complex.zero_re, Complex.zero_im, neg_zero] at hre him
      have hdet := A.det_coe; rw [Matrix.det_fin_two] at hdet
      have hac_det : A 0 0 * c' - A 1 0 * a' = A 0 0 * A 1 1 - A 0 1 * A 1 0 := by
        dsimp [a', c']; ring
      rw [hdet, show c' = 0 by linarith, show a' = 0 by linarith,
        mul_zero, mul_zero, sub_self] at hac_det
      norm_num at hac_det
    rw [hres, hK0, hK1, hratio a' c' hne, OnePoint.pslMk_smul, OnePoint.smul_some_eq_ite]
    simp only [A, Matrix.SpecialLinearGroup.coe_GL_coe_matrix, a', c']
    congr 1

private lemma geodesicLine_mk_cayley_coe (A : SL(2, ℝ)) (t : ℝ) :
    (unitDiscGeodesicLine (A : PSL(2, ℝ)) t : ℂ) =
      (((A 0 0 * Complex.I + A 1 0 : ℂ) * (Real.exp (2 * t) : ℂ) +
          (A 0 1 - Complex.I * A 1 1)) /
        ((A 0 0 * Complex.I - A 1 0 : ℂ) * (Real.exp (2 * t) : ℂ) +
          (A 0 1 + Complex.I * A 1 1))) := by
  let τ : ℍ := UpperHalfPlane.mk ⟨0, Real.exp (2 * t)⟩ (Real.exp_pos (2 * t))
  have hτ : (τ : ℂ) = Complex.I * (Real.exp (2 * t) : ℂ) := by
    apply Complex.ext
    · simp only [τ, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
        Complex.ofReal_im]; ring
    · simp only [τ, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
        Complex.ofReal_im]; ring
  have hden1 : (A 1 0 : ℂ) * (τ : ℂ) + A 1 1 ≠ 0 := by
    have hd := UpperHalfPlane.denom_ne_zero (Matrix.SpecialLinearGroup.mapGL ℝ A) τ
    simpa [UpperHalfPlane.denom, Matrix.SpecialLinearGroup.mapGL_coe_matrix] using hd
  have hden1' : (A 1 0 : ℂ) * (Complex.I * (Real.exp (2 * t) : ℂ)) + A 1 1 ≠ 0 := by
    simpa [hτ] using hden1
  rw [unitDiscGeodesicLine_def, coe_diskToUpperHalfPlaneEquiv_symm,
    TauCeti.UpperHalfPlane.geodesicLine_def, UpperHalfPlane.pslMk_smul]
  change (((A • τ : ℍ) : ℂ) - Complex.I) / (((A • τ : ℍ) : ℂ) + Complex.I) = _
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  simp only [Algebra.algebraMap_self, RingHom.id_apply]
  rw [hτ, div_sub' hden1', div_add' _ _ _ hden1', div_div_div_cancel_right₀ hden1']
  congr 1 <;> (ring_nf; rw [Complex.I_sq]; ring)

theorem tendsto_unitDiscGeodesicLine_atTop (g : PSL(2, ℝ)) :
    Filter.Tendsto (fun t : ℝ => (unitDiscGeodesicLine g t : ℂ)) Filter.atTop
      (𝓝 (boundaryCayleyExt (g • ∞))) := by
  induction g using QuotientGroup.induction_on with | H A =>
  let cTop : ℂ := A 0 0 * Complex.I + A 1 0
  let cBot : ℂ := A 0 0 * Complex.I - A 1 0
  let dTop : ℂ := A 0 1 - Complex.I * A 1 1
  let dBot : ℂ := A 0 1 + Complex.I * A 1 1
  have hcBot : cBot ≠ 0 := fun h0 => by
    have h00 : (A : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = 0 := by
      have him := congrArg Complex.im h0; simp [cBot] at him; linarith
    have h10 : (A : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0 := by
      have hre := congrArg Complex.re h0; simp [cBot] at hre; linarith
    have hdet := A.det_coe; rw [Matrix.det_fin_two, h00, h10] at hdet; norm_num at hdet
  have hlim_eq : cTop / cBot = boundaryCayleyExt ((A : PSL(2, ℝ)) • ∞) := by
    rw [OnePoint.pslMk_smul, OnePoint.smul_infty_eq_ite]
    simp only [Matrix.SpecialLinearGroup.coe_GL_coe_matrix]
    change cTop / cBot =
      boundaryCayleyExt (if A 1 0 = 0 then ∞ else ((A 0 0 / A 1 0 : ℝ) : OnePoint ℝ))
    by_cases hc : A 1 0 = 0
    · simp only [hc, ↓reduceIte, boundaryCayleyExt_infty]
      dsimp [cTop, cBot] at hcBot ⊢
      rw [hc, Complex.ofReal_zero, add_zero, sub_zero]
      rw [hc, Complex.ofReal_zero, sub_zero] at hcBot
      exact div_self hcBot
    · simp only [hc, ↓reduceIte, boundaryCayleyExt_coe, TauCeti.coe_boundaryCayley]
      have h10 : (A 1 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
      have hden : (A 0 0 : ℂ) / (A 1 0 : ℂ) + Complex.I ≠ 0 :=
        TauCeti.add_I_ne_zero_of_im_nonneg (by simp)
      rw [Complex.ofReal_div, div_eq_div_iff hcBot hden]
      dsimp [cTop, cBot]; field_simp [h10]
      ring_nf; rw [Complex.I_sq]; ring
  rw [← hlim_eq]
  have hexp_real : Filter.Tendsto (fun t : ℝ => (Real.exp (2 * t))⁻¹) Filter.atTop (𝓝 0) :=
    (Real.tendsto_exp_atTop.comp
      (Filter.Tendsto.const_mul_atTop zero_lt_two Filter.tendsto_id)).inv_tendsto_atTop
  have hinv : Filter.Tendsto (fun t : ℝ => (Real.exp (2 * t) : ℂ)⁻¹) Filter.atTop (𝓝 0) := by
    have hc := Complex.continuous_ofReal.continuousAt.tendsto.comp hexp_real
    simpa only [Function.comp_def, Complex.ofReal_inv, Complex.ofReal_zero] using hc
  have hnum : Filter.Tendsto (fun t : ℝ => cTop + dTop * (Real.exp (2 * t) : ℂ)⁻¹)
      Filter.atTop (𝓝 cTop) := by simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hinv)
  have hden : Filter.Tendsto (fun t : ℝ => cBot + dBot * (Real.exp (2 * t) : ℂ)⁻¹)
      Filter.atTop (𝓝 cBot) := by simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hinv)
  refine (hnum.div hden hcBot).congr (fun t => ?_)
  rw [geodesicLine_mk_cayley_coe]
  have he : (Real.exp (2 * t) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)
  dsimp [cTop, cBot, dTop, dBot]; field_simp [he]

theorem tendsto_unitDiscGeodesicLine_atBot (g : PSL(2, ℝ)) :
    Filter.Tendsto (fun t : ℝ => (unitDiscGeodesicLine g t : ℂ)) Filter.atBot
      (𝓝 (boundaryCayleyExt (g • (0 : ℝ)))) := by
  induction g using QuotientGroup.induction_on with | H A =>
  let cTop : ℂ := A 0 0 * Complex.I + A 1 0
  let cBot : ℂ := A 0 0 * Complex.I - A 1 0
  let dTop : ℂ := A 0 1 - Complex.I * A 1 1
  let dBot : ℂ := A 0 1 + Complex.I * A 1 1
  have hdBot : dBot ≠ 0 := fun h0 => by
    have h01 : (A : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = 0 := by
      have hre := congrArg Complex.re h0; simp [dBot] at hre; linarith
    have h11 : (A : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = 0 := by
      have him := congrArg Complex.im h0; simp [dBot] at him; linarith
    have hdet := A.det_coe; rw [Matrix.det_fin_two, h01, h11] at hdet; norm_num at hdet
  have hlim_eq : dTop / dBot = boundaryCayleyExt ((A : PSL(2, ℝ)) • (0 : ℝ)) := by
    rw [OnePoint.pslMk_smul, OnePoint.smul_some_eq_ite]
    simp only [Matrix.SpecialLinearGroup.coe_GL_coe_matrix, mul_zero, zero_add]
    change dTop / dBot =
      boundaryCayleyExt (if A 1 1 = 0 then ∞ else ((A 0 1 / A 1 1 : ℝ) : OnePoint ℝ))
    by_cases hd : A 1 1 = 0
    · simp only [hd, ↓reduceIte, boundaryCayleyExt_infty]
      dsimp [dTop, dBot] at hdBot ⊢
      rw [hd, Complex.ofReal_zero, mul_zero, sub_zero, add_zero]
      rw [hd, Complex.ofReal_zero, mul_zero, add_zero] at hdBot
      exact div_self hdBot
    · simp only [hd, ↓reduceIte, boundaryCayleyExt_coe, TauCeti.coe_boundaryCayley]
      have h11 : (A 1 1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd
      have hden : (A 0 1 : ℂ) / (A 1 1 : ℂ) + Complex.I ≠ 0 :=
        TauCeti.add_I_ne_zero_of_im_nonneg (by simp)
      rw [Complex.ofReal_div, div_eq_div_iff hdBot hden]
      dsimp [dTop, dBot]; field_simp [h11]
  rw [← hlim_eq]
  have hexp : Filter.Tendsto (fun t : ℝ => (Real.exp (2 * t) : ℂ)) Filter.atBot (𝓝 0) := by
    have h2 : Filter.Tendsto (fun t : ℝ => 2 * t) Filter.atBot Filter.atBot :=
      (Filter.tendsto_const_mul_atBot_of_pos zero_lt_two).mpr Filter.tendsto_id
    have hc := Complex.continuous_ofReal.continuousAt.tendsto.comp
      (Real.tendsto_exp_atBot.comp h2)
    simpa only [Function.comp_def, Complex.ofReal_zero] using hc
  have hnum : Filter.Tendsto (fun t : ℝ => cTop * (Real.exp (2 * t) : ℂ) + dTop)
      Filter.atBot (𝓝 dTop) := by simpa using (tendsto_const_nhds.mul hexp).add tendsto_const_nhds
  have hden : Filter.Tendsto (fun t : ℝ => cBot * (Real.exp (2 * t) : ℂ) + dBot)
      Filter.atBot (𝓝 dBot) := by simpa using (tendsto_const_nhds.mul hexp).add tendsto_const_nhds
  refine (hnum.div hden hdBot).congr (fun t => ?_)
  exact (geodesicLine_mk_cayley_coe A t).symm

/-- Every hyperbolic action `M : SU11` translates nontrivially along an invariant geodesic axis
joining its two boundary fixed points on `unitCircle` (`prlv1.tex:193–197`). -/
theorem IsHyperbolicAction.exists_invariant_geodesicLine {M : SU11}
    (hH : IsHyperbolicAction ((M : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ)) :
    ∃ (g : PSL(2, ℝ)) (s : ℝ), s ≠ 0 ∧
      (∀ t : ℝ, su11TransferEquiv M (unitDiscGeodesicLine g t) =
        unitDiscGeodesicLine g (t + s / 2)) ∧
      transferFun ((M : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) ''
          Set.range (fun t : ℝ => (unitDiscGeodesicLine g t : ℂ)) =
        Set.range (fun t : ℝ => (unitDiscGeodesicLine g t : ℂ)) ∧
      ({boundaryCayleyExt (g • (0 : ℝ)), boundaryCayleyExt (g • ∞)} : Set ℂ) =
        {fixedPointPlus ((M : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ),
          fixedPointMinus ((M : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ)} ∧
      Filter.Tendsto (fun t : ℝ => (unitDiscGeodesicLine g t : ℂ)) Filter.atTop
        (𝓝 (boundaryCayleyExt (g • ∞))) ∧
      Filter.Tendsto (fun t : ℝ => (unitDiscGeodesicLine g t : ℂ)) Filter.atBot
        (𝓝 (boundaryCayleyExt (g • (0 : ℝ)))) := by
  let X : Matrix (Fin 2) (Fin 2) ℂ := ((M : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ)
  have hSU : IsSU11 X := (mem_SU11_iff _).mp M.2
  let A : SL(2, ℝ) := su11ToUpperHalfPlaneHom M
  have htr : 2 < |(A : Matrix (Fin 2) (Fin 2) ℝ).trace| := by
    have htr_eq : (A : Matrix (Fin 2) (Fin 2) ℝ).trace = (X.trace).re := by
      rw [su11ToUpperHalfPlaneHom_apply_coe M, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
      have hd2 : (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℝ) * !![1, 0; 0, -1] = 1 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      rw [hd2, Matrix.one_mul, su11ToRealMatrix_trace hSU]
    have h4 : 4 < (X.trace).re ^ 2 := (isHyperbolicAction_iff X).mp hH
    rw [htr_eq]; rw [← sq_abs] at h4; nlinarith [abs_nonneg (X.trace).re]
  obtain ⟨g, s, hs, hA⟩ := TauCeti.UpperHalfPlane.exists_eq_conj_dilation_of_two_lt_abs_trace htr
  have htrans : ∀ t : ℝ, su11TransferEquiv M (unitDiscGeodesicLine g t) =
      unitDiscGeodesicLine g (t + s / 2) := fun t => by
    rw [su11TransferEquiv_unitDiscGeodesicLine]
    change unitDiscGeodesicLine ((A : PSL(2, ℝ)) * g) t = unitDiscGeodesicLine g (t + s / 2)
    rw [hA, mul_assoc, mul_assoc, inv_mul_cancel, mul_one, unitDiscGeodesicLine_mul_dilation]
  have hset : transferFun X '' Set.range (fun t : ℝ => (unitDiscGeodesicLine g t : ℂ)) =
      Set.range (fun t : ℝ => (unitDiscGeodesicLine g t : ℂ)) := by
    ext w; simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and]; constructor
    · rintro ⟨t, rfl⟩; exact ⟨t + s / 2, by rw [← htrans t, coe_su11TransferEquiv_apply]⟩
    · rintro ⟨t, rfl⟩
      have heq := congrArg ((↑) : Complex.UnitDisc → ℂ) (htrans (t - s / 2))
      rw [coe_su11TransferEquiv_apply, sub_add_cancel] at heq; exact ⟨t - s / 2, heq⟩
  have hfix : ∀ ξ : OnePoint ℝ, (A : PSL(2, ℝ)) • (g • ξ) = g • ξ →
      boundaryCayleyExt (g • ξ) = fixedPointPlus X ∨
        boundaryCayleyExt (g • ξ) = fixedPointMinus X := fun ξ hξ => by
    have htf : transferFun X (boundaryCayleyExt (g • ξ)) = boundaryCayleyExt (g • ξ) := by
      rw [transferFun_boundaryCayleyExt]
      change boundaryCayleyExt ((A : PSL(2, ℝ)) • (g • ξ)) = _; rw [hξ]
    have hm : ‖boundaryCayleyExt (g • ξ)‖ ≤ 1 :=
      ((mem_unitCircle_iff _).mp (boundaryCayleyExt_mem_unitCircle _)).le
    rw [hSU.transferFun_eq_self_iff (hSU.denom_ne_zero_of_norm_le_one hm),
      hSU.quad_eq_zero_iff (hH.beta_ne_zero hSU)] at htf
    exact htf
  have hfix0 := hfix ((0 : ℝ) : OnePoint ℝ) (by
    rw [hA, mul_smul, mul_smul, inv_smul_smul, TauCeti.UpperHalfPlane.dilation_smul_zero])
  have hfixInf := hfix ∞ (by
    rw [hA, mul_smul, mul_smul, inv_smul_smul, TauCeti.UpperHalfPlane.dilation_smul_infty])
  have hne_bd : boundaryCayleyExt (g • (0 : ℝ)) ≠ boundaryCayleyExt (g • ∞) := fun h =>
    OnePoint.coe_ne_infty 0 (MulAction.injective g (boundaryCayleyExt_injective h))
  have hpairs : ({boundaryCayleyExt (g • (0 : ℝ)), boundaryCayleyExt (g • ∞)} : Set ℂ) =
      {fixedPointPlus X, fixedPointMinus X} := by
    rcases hfix0 with h0 | h0 <;> rcases hfixInf with hI | hI
    · exact absurd (h0.trans hI.symm) hne_bd
    · rw [h0, hI]
    · rw [h0, hI, Set.pair_comm]
    · exact absurd (h0.trans hI.symm) hne_bd
  exact ⟨g, s, hs, htrans, hset, hpairs,
    tendsto_unitDiscGeodesicLine_atTop g, tendsto_unitDiscGeodesicLine_atBot g⟩

/-! ## 4. Closed Geodesic Projections onto
$\mathbb{D}/\langle \mathsf{A}, \mathsf{B} \rangle \cong \mathbb{H}/\Gamma_\theta$ -/

/-- Projection from the unit disk $\mathbb{D}$ onto the modular orbifold
$\mathbb{H}/\Gamma_\theta$ via the Cayley equivalence and `gammaThetaConjSL2R`
(`prlv1.tex:430–434`). -/
noncomputable def diskToOrbifold (z : Complex.UnitDisc) :
    MulAction.orbitRel.Quotient gammaThetaEffective ℍ :=
  Quotient.mk'' (gammaThetaConjSL2R • diskToUpperHalfPlane z)

lemma diskToOrbifold_def (z : Complex.UnitDisc) :
    diskToOrbifold z = Quotient.mk'' (gammaThetaConjSL2R • diskToUpperHalfPlane z) := by rfl

theorem continuous_diskToOrbifold : Continuous diskToOrbifold :=
  continuous_quotient_mk'.comp
    ((continuous_const_smul gammaThetaConjSL2R).comp continuous_diskToUpperHalfPlane)

/-- `diskToOrbifold` is invariant under the action of `fuchsianGroupAB` (`prlv1.tex:430–434`). -/
theorem diskToOrbifold_su11TransferEquiv {M : SU11} (hM : M ∈ fuchsianGroupAB)
    (z : Complex.UnitDisc) :
    diskToOrbifold (su11TransferEquiv M z) = diskToOrbifold z := by
  let N : SL(2, ℝ) :=
    gammaThetaConjSL2R * su11ToUpperHalfPlaneHom M * gammaThetaConjSL2R⁻¹
  have hN_mem : N ∈ ModularGroup.GammaTheta.map (SpecialLinearGroup.map (Int.castRingHom ℝ)) := by
    rw [← map_fuchsianGroupAB_conj_eq_GammaTheta]
    exact Subgroup.mem_map_of_mem _ (Subgroup.mem_map_of_mem _ hM)
  obtain ⟨γ, hγ, hγN⟩ := Subgroup.mem_map.mp hN_mem
  rw [diskToOrbifold_def, diskToOrbifold_def]
  apply Quotient.sound'
  rw [gammaThetaEffective_def, Subgroup.orbitRel_map_sl2zToPSL2R_iff]
  refine ⟨γ, hγ, ?_⟩
  rw [← UpperHalfPlane.sl2zToPSL2R_smul, sl2zToPSL2R_apply, hγN, UpperHalfPlane.pslMk_smul]
  dsimp [N]
  rw [mul_smul, mul_smul, inv_smul_smul, ← diskToUpperHalfPlaneEquiv_apply,
    ← diskToUpperHalfPlaneEquiv_apply, diskToUpperHalfPlaneEquiv_su11TransferEquiv]

/-- Every hyperbolic element `M ∈ fuchsianGroupAB` projects its invariant geodesic axis onto a
non-constant periodic closed geodesic on the orbifold $\mathbb{H}/\Gamma_\theta$, factoring
continuously through `AddCircle p` (`prlv1.tex:430–434`). -/
theorem exists_closed_geodesic_projection {M : SU11} (hM : M ∈ fuchsianGroupAB)
    (hH : IsHyperbolicAction ((M : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ)) :
    ∃ (g : PSL(2, ℝ)) (p : ℝ)
      (cBar : AddCircle p → MulAction.orbitRel.Quotient gammaThetaEffective ℍ),
      0 < p ∧
      (∃ s : ℝ, s ≠ 0 ∧ p = |s| / 2 ∧
        ∀ t : ℝ, su11TransferEquiv M (unitDiscGeodesicLine g t) =
          unitDiscGeodesicLine g (t + s / 2)) ∧
      Continuous (diskToOrbifold ∘ unitDiscGeodesicLine g) ∧
      (∀ t : ℝ, (diskToOrbifold ∘ unitDiscGeodesicLine g) (t + p) =
        (diskToOrbifold ∘ unitDiscGeodesicLine g) t) ∧
      Continuous cBar ∧
      (∀ t : ℝ, cBar (t : AddCircle p) = (diskToOrbifold ∘ unitDiscGeodesicLine g) t) ∧
      ∃ t₁ t₂ : ℝ, (diskToOrbifold ∘ unitDiscGeodesicLine g) t₁ ≠
        (diskToOrbifold ∘ unitDiscGeodesicLine g) t₂ := by
  obtain ⟨g, s, hs, htrans, -, -, -, -⟩ := hH.exists_invariant_geodesicLine
  let p : ℝ := |s| / 2
  have hp_pos : 0 < p := by positivity
  let c : ℝ → MulAction.orbitRel.Quotient gammaThetaEffective ℍ :=
    diskToOrbifold ∘ unitDiscGeodesicLine g
  have hc_cont : Continuous c :=
    continuous_diskToOrbifold.comp (continuous_unitDiscGeodesicLine g)
  have hc_per : ∀ t : ℝ, c (t + p) = c t := fun t => by
    dsimp [c, p]
    rcases le_or_gt 0 s with hs0 | hs0
    · rw [abs_of_nonneg hs0, ← htrans t, diskToOrbifold_su11TransferEquiv hM]
    · rw [abs_of_neg hs0]
      calc diskToOrbifold (unitDiscGeodesicLine g (t + -s / 2))
          = diskToOrbifold (su11TransferEquiv M (unitDiscGeodesicLine g (t + -s / 2))) :=
            (diskToOrbifold_su11TransferEquiv hM _).symm
        _ = diskToOrbifold (unitDiscGeodesicLine g ((t + -s / 2) + s / 2)) := by rw [htrans]
        _ = diskToOrbifold (unitDiscGeodesicLine g t) := by
          rw [show (t + -s / 2) + s / 2 = t by ring]
  have hc_zper : ∀ n : ℤ, ∀ t : ℝ, c (t + (n : ℝ) * p) = c t := fun n => by
    induction n using Int.induction_on with
    | zero => intro t; simp
    | succ n ih =>
      intro t; rw [Int.cast_add, Int.cast_one, add_mul, one_mul, ← add_assoc, hc_per, ih]
    | pred n ih =>
      intro t
      have heq : t + ((-↑n - 1 : ℤ) : ℝ) * p + p = t + ((-↑n : ℤ) : ℝ) * p := by
        push_cast; ring
      rw [← hc_per (t + ((-↑n - 1 : ℤ) : ℝ) * p), heq, ih]
  let cBar : AddCircle p → MulAction.orbitRel.Quotient gammaThetaEffective ℍ :=
    Quotient.lift c fun x y hxy => by
      change QuotientAddGroup.leftRel (AddSubgroup.zmultiples p) x y at hxy
      rw [QuotientAddGroup.leftRel_apply, AddSubgroup.mem_zmultiples_iff] at hxy
      obtain ⟨n, hn⟩ := hxy
      have hy : y = x + (n : ℝ) * p := by
        simpa [zsmul_eq_mul] using (congrArg (x + ·) hn).symm
      rw [hy, hc_zper]
  have hcBar_cont : Continuous cBar := hc_cont.quotient_lift _
  have hc_nonconst : ∃ t₁ t₂ : ℝ, c t₁ ≠ c t₂ := by
    by_contra hconst; push Not at hconst
    have hrel : ∀ t : ℝ, ∃ γ : SL(2, ℤ),
        γ • (gammaThetaConjSL2R • TauCeti.UpperHalfPlane.geodesicLine g 0) =
          gammaThetaConjSL2R • TauCeti.UpperHalfPlane.geodesicLine g (2 * t) := fun t => by
      have heq := Quotient.exact' (hconst t 0)
      rw [gammaThetaEffective_def, Subgroup.orbitRel_map_sl2zToPSL2R_iff] at heq
      obtain ⟨γ, _, hsm⟩ := heq
      dsimp [c, diskToOrbifold] at hsm
      rw [← diskToUpperHalfPlaneEquiv_apply, ← diskToUpperHalfPlaneEquiv_apply,
        diskToUpperHalfPlaneEquiv_unitDiscGeodesicLine,
        diskToUpperHalfPlaneEquiv_unitDiscGeodesicLine, mul_zero] at hsm
      exact ⟨γ, hsm⟩
    choose ψ hψ using hrel
    have hψ_inj : Function.Injective ψ := fun t₁ t₂ h12 => by
      have hw : gammaThetaConjSL2R • TauCeti.UpperHalfPlane.geodesicLine g (2 * t₁) =
          gammaThetaConjSL2R • TauCeti.UpperHalfPlane.geodesicLine g (2 * t₂) := by
        rw [← hψ t₁, ← hψ t₂, h12]
      exact mul_left_cancel₀ two_ne_zero (TauCeti.UpperHalfPlane.geodesicLine_injective g
        (MulAction.injective gammaThetaConjSL2R hw))
    exact not_countable hψ_inj.countable
  exact ⟨g, p, cBar, hp_pos, ⟨s, hs, rfl, htrans⟩, hc_cont, hc_per, hcBar_cont,
    fun _ => rfl, hc_nonconst⟩

/-- Non-vacuity witness for `exists_closed_geodesic_projection`: `su11B * su11A ^ 2` is a
hyperbolic element of `fuchsianGroupAB` (`prlv1.tex:391–397, 430–434`). -/
theorem exists_hyperbolic_mem_fuchsianGroupAB :
    ∃ M ∈ fuchsianGroupAB,
      IsHyperbolicAction ((M : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) := by
  have hA : su11A ∈ fuchsianGroupAB := by
    rw [fuchsianGroupAB_def]; exact Subgroup.subset_closure (Or.inl rfl)
  have hB : su11B ∈ fuchsianGroupAB := by
    rw [fuchsianGroupAB_def]; exact Subgroup.subset_closure (Or.inr rfl)
  refine ⟨su11B * su11A ^ 2, fuchsianGroupAB.mul_mem hB (fuchsianGroupAB.pow_mem hA 2), ?_⟩
  rw [isHyperbolicAction_iff]
  have hmat : (((su11B * su11A ^ 2 : SU11) : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) =
      matrixB * matrixZPow matrixA 2 := by
    rw [pow_two, coe_su11_mul, coe_su11_mul, su11B_coe, su11A_coe, ← pow_two,
      ← matrixZPow_natCast matrixA 2]; rfl
  rw [hmat, trace_matrixB_mul_matrixZPow_matrixA 2]; norm_num

end Papers.arxiv_0807_2619
