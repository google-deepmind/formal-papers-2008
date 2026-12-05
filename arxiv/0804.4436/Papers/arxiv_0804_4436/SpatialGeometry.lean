module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alan Rufty, "Uniqueness Theorems for Point
   Source Expansions: DIDACKS V", arXiv:0804.4436 (v1), https://arxiv.org/abs/0804.4436v1. Public
   domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.MetricSpace.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Analysis.SpecialFunctions.Sqrt

/-!
# Spatial Direction Counting, Orthogonal Projections, and Line Integrals

This module formalizes the higher-dimensional spatial direction counting lemma, orthogonal
hyperplane projection existence via reflections, and exact improper line-integral identities from
Alan Rufty, *Uniqueness Theorems for Point Source Expansions: DIDACKS V* (`arXiv:0804.4436v1`,
Section 6).

## Main declarations

* `unitDirection`: normalized displacement vector `(‖y - x‖)⁻¹ • (y - x)` in
  `EuclideanSpace ℝ (Fin N)`.
* `distinctPointDirections`, `mem_distinctPointDirections`, `distinctPointDirections_card_le`:
  finite set of pairwise unit directions between distinct points of a finite configuration and its
  unit-norm and quadratic cardinality bound `≤ 2 * N_k * (N_k - 1)`.
* `infinite_sphere_euclideanSpace`: infinitude of the unit sphere in `EuclideanSpace ℝ (Fin N)` for
  `1 < N`.
* `projHyperplane`, `projHyperplane_apply`, `norm_projHyperplane_le`: orthogonal coordinate
  projection from `EuclideanSpace ℝ (Fin N)` onto `EuclideanSpace ℝ (Fin (N - 1))`.
* `exists_rotation_proj_injective`, `exists_rotation_proj_injective_and_nonzero`: existence of an
  orthogonal transformation (realized via a Householder reflection) making the projected point
  configuration injective, and simultaneously keeping projected source positions and dipole vectors
  nonzero.
* `tendsto_integral_inv_sqrt_sub_inv_sqrt`, `integrable_inv_sqrt_sub_inv_sqrt`,
  `integral_inv_sqrt_sub_inv_sqrt`: symmetric-interval limit, Lebesgue integrability, and exact
  logarithmic evaluation `2 * Real.log (b / a)` of the regularized point-mass line integral.
* `integrable_inv_sqrt_cube`, `integral_inv_sqrt_cube`, `integrable_sub_div_sqrt_cube`,
  `integral_sub_div_sqrt_cube`: Lebesgue integrability and exact evaluations `2 / a ^ 2` and `0` of
  the transverse and longitudinal dipole line integrals.

## Source correspondence

* Section 6, Lemma 1: `unitDirection`,
  `distinctPointDirections`, `distinctPointDirections_card_le`, `infinite_sphere_euclideanSpace`,
  `projHyperplane`, `exists_rotation_proj_injective`,
  `exists_rotation_proj_injective_and_nonzero`.
* Section 6, Eq. (42): `tendsto_integral_inv_sqrt_sub_inv_sqrt`,
  `integrable_inv_sqrt_sub_inv_sqrt`, `integral_inv_sqrt_sub_inv_sqrt`.
* Section 6, Eqs. (45), (45a), (45b):
  `integrable_inv_sqrt_cube`, `integral_inv_sqrt_cube`, `integrable_sub_div_sqrt_cube`,
  `integral_sub_div_sqrt_cube`.
-/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped Topology RealInnerProductSpace

namespace Papers.arxiv_0804_4436

/-! ### Unit Directions and Direction Counting -/

/-- Normalized direction vector `(‖y - x‖)⁻¹ • (y - x)` from `x` to `y` in
`EuclideanSpace ℝ (Fin N)` (equal to `0` when `x = y`). -/
noncomputable def unitDirection {N : ℕ} (x y : EuclideanSpace ℝ (Fin N)) :
    EuclideanSpace ℝ (Fin N) :=
  (‖y - x‖)⁻¹ • (y - x)

/-- Unfolding lemma for `unitDirection`. -/
theorem unitDirection_def {N : ℕ} (x y : EuclideanSpace ℝ (Fin N)) :
    unitDirection x y = (‖y - x‖)⁻¹ • (y - x) :=
  rfl

/-- The unit direction from a point to itself vanishes. -/
@[simp]
theorem unitDirection_self {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) : unitDirection x x = 0 := by
  simp [unitDirection]

/-- Reversing endpoints negates `unitDirection`. -/
theorem unitDirection_neg {N : ℕ} (x y : EuclideanSpace ℝ (Fin N)) :
    unitDirection y x = -unitDirection x y := by
  rw [unitDirection_def, unitDirection_def, norm_sub_rev x y, ← neg_sub y x, smul_neg]

/-- For distinct points `x ≠ y`, `unitDirection x y` has unit norm. -/
theorem norm_unitDirection {N : ℕ} {x y : EuclideanSpace ℝ (Fin N)} (hxy : x ≠ y) :
    ‖unitDirection x y‖ = 1 := by
  rw [unitDirection_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy.symm))]

/-- For distinct points `x ≠ y`, `unitDirection x y` lies on the unit sphere around `0`. -/
theorem mem_sphere_unitDirection {N : ℕ} {x y : EuclideanSpace ℝ (Fin N)} (hxy : x ≠ y) :
    unitDirection x y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1 := by
  rw [Metric.mem_sphere, dist_zero_right]
  exact norm_unitDirection hxy

/-- Finite set of unit directions determined by all ordered pairs `(i, j)` with `i ≠ j` in a
point configuration `X : Fin N_k → EuclideanSpace ℝ (Fin N)`. -/
noncomputable def distinctPointDirections {N N_k : ℕ}
    (X : Fin N_k → EuclideanSpace ℝ (Fin N)) : Finset (EuclideanSpace ℝ (Fin N)) := by
  classical
  exact ((Finset.univ : Finset (Fin N_k)).offDiag).image
    (fun p : Fin N_k × Fin N_k ↦ unitDirection (X p.1) (X p.2))

/-- Membership characterization for `distinctPointDirections`. -/
@[simp]
theorem mem_distinctPointDirections {N N_k : ℕ} (X : Fin N_k → EuclideanSpace ℝ (Fin N))
    {v : EuclideanSpace ℝ (Fin N)} :
    v ∈ distinctPointDirections X ↔
      ∃ i j : Fin N_k, i ≠ j ∧ unitDirection (X i) (X j) = v := by
  classical
  unfold distinctPointDirections
  simp

/-- Tight quadratic bound `(distinctPointDirections X).card ≤ N_k * (N_k - 1)` on the number of
pairwise directions of `N_k` points. -/
theorem distinctPointDirections_card_le_mul {N N_k : ℕ}
    (X : Fin N_k → EuclideanSpace ℝ (Fin N)) :
    (distinctPointDirections X).card ≤ N_k * (N_k - 1) := by
  classical
  unfold distinctPointDirections
  refine Finset.card_image_le.trans ?_
  rw [Finset.offDiag_card, Finset.card_fin, Nat.mul_sub_left_distrib, Nat.mul_one]

/-- An array of `N_k` distinct points in `EuclideanSpace ℝ (Fin N)` determines a finite set of
unit directions (`‖v‖ = 1`) of cardinality at most `2 * N_k * (N_k - 1)`. -/
theorem distinctPointDirections_card_le {N N_k : ℕ}
    {X : Fin N_k → EuclideanSpace ℝ (Fin N)} (hX : Function.Injective X) :
    (∀ v ∈ distinctPointDirections X, ‖v‖ = 1) ∧
      (distinctPointDirections X).card ≤ 2 * N_k * (N_k - 1) := by
  refine ⟨fun v hv ↦ ?_, ?_⟩
  · obtain ⟨i, j, hij, rfl⟩ := (mem_distinctPointDirections X).mp hv
    exact norm_unitDirection (hX.ne hij)
  · have hle : (distinctPointDirections X).card ≤ N_k * (N_k - 1) :=
      distinctPointDirections_card_le_mul X
    calc (distinctPointDirections X).card
        ≤ N_k * (N_k - 1) := hle
      _ = 1 * (N_k * (N_k - 1)) := (one_mul _).symm
      _ ≤ 2 * (N_k * (N_k - 1)) := Nat.mul_le_mul_right _ (by omega)
      _ = 2 * N_k * (N_k - 1) := (Nat.mul_assoc 2 N_k (N_k - 1)).symm

/-! ### Infinitude of the Unit Sphere and Orthogonal Hyperplane Projections -/

/-- For `1 < N`, the unit sphere `Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1` is infinite. -/
theorem infinite_sphere_euclideanSpace {N : ℕ} (hN : 1 < N) :
    (Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1).Infinite := by
  let i₀ : Fin N := ⟨0, by omega⟩
  let i₁ : Fin N := ⟨1, by omega⟩
  have hi₀₁ : i₀ ≠ i₁ := by
    intro h
    have : (0 : ℕ) = 1 := congrArg Fin.val h
    omega
  let u₀ : EuclideanSpace ℝ (Fin N) := EuclideanSpace.single i₀ (1 : ℝ)
  let u₁ : EuclideanSpace ℝ (Fin N) := EuclideanSpace.single i₁ (1 : ℝ)
  have hu₀_norm : ‖u₀‖ = 1 := EuclideanSpace.orthonormal_single.norm_eq_one i₀
  have hu₁_norm : ‖u₁‖ = 1 := EuclideanSpace.orthonormal_single.norm_eq_one i₁
  have hinner : inner ℝ u₀ u₁ = 0 := EuclideanSpace.orthonormal_single.inner_eq_zero hi₀₁
  let γ : ℝ → EuclideanSpace ℝ (Fin N) := fun t ↦ Real.cos t • u₀ + Real.sin t • u₁
  have hγ_mem : ∀ t : ℝ, γ t ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1 := by
    intro t
    rw [Metric.mem_sphere, dist_zero_right]
    have hperp : inner ℝ (Real.cos t • u₀) (Real.sin t • u₁) = 0 := by
      rw [inner_smul_left, inner_smul_right, hinner, mul_zero, mul_zero]
    have hsq : ‖γ t‖ ^ 2 = 1 := by
      calc ‖Real.cos t • u₀ + Real.sin t • u₁‖ ^ 2
          = ‖Real.cos t • u₀‖ ^ 2 + 2 * inner ℝ (Real.cos t • u₀) (Real.sin t • u₁) +
              ‖Real.sin t • u₁‖ ^ 2 := norm_add_sq_real _ _
        _ = (Real.cos t) ^ 2 + (Real.sin t) ^ 2 := by
            rw [hperp, mul_zero, add_zero, norm_smul, norm_smul, hu₀_norm, hu₁_norm,
              mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
        _ = 1 := Real.cos_sq_add_sin_sq t
    exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg (γ t)])
  have hγ_inj : Set.InjOn γ (Set.Icc 0 Real.pi) := by
    intro t₁ ht₁ t₂ ht₂ hEq
    have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin N) ↦ v i₀) hEq
    have h00 : u₀ i₀ = 1 := by simp [u₀]
    have h10 : u₁ i₀ = 0 := by simp [u₁, hi₀₁.symm]
    simp only [γ, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, h00, h10,
      mul_one, mul_zero, add_zero] at hcoord
    exact Real.injOn_cos ht₁ ht₂ hcoord
  exact ((Set.Icc_infinite Real.pi_pos).image hγ_inj).mono
    (Set.image_subset_iff.mpr fun t _ ↦ hγ_mem t)

/-- Orthogonal projection of `EuclideanSpace ℝ (Fin N)` onto its first `N - 1` coordinates in
`EuclideanSpace ℝ (Fin (N - 1))`. -/
def projHyperplane {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin (N - 1)) :=
  (WithLp.equiv 2 (Fin (N - 1) → ℝ)).symm fun j : Fin (N - 1) ↦ x ⟨j.1, by omega⟩

/-- Coordinate evaluation of `projHyperplane`. -/
@[simp]
theorem projHyperplane_apply {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) (j : Fin (N - 1)) :
    projHyperplane x j = x ⟨j.1, by omega⟩ :=
  rfl

/-- `projHyperplane` sends `0` to `0`. -/
@[simp]
theorem projHyperplane_zero {N : ℕ} :
    projHyperplane (0 : EuclideanSpace ℝ (Fin N)) = 0 := by
  ext j
  simp

/-- `projHyperplane` preserves vector addition. -/
@[simp]
theorem projHyperplane_add {N : ℕ} (x y : EuclideanSpace ℝ (Fin N)) :
    projHyperplane (x + y) = projHyperplane x + projHyperplane y := by
  ext j
  simp

/-- `projHyperplane` preserves vector subtraction. -/
@[simp]
theorem projHyperplane_sub {N : ℕ} (x y : EuclideanSpace ℝ (Fin N)) :
    projHyperplane (x - y) = projHyperplane x - projHyperplane y := by
  ext j
  simp

/-- `projHyperplane` preserves negation. -/
@[simp]
theorem projHyperplane_neg {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) :
    projHyperplane (-x) = -projHyperplane x := by
  ext j
  simp

/-- `projHyperplane` preserves scalar multiplication. -/
@[simp]
theorem projHyperplane_smul {N : ℕ} (c : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    projHyperplane (c • x) = c • projHyperplane x := by
  ext j
  simp

/-- Pythagorean decomposition of `‖x‖ ^ 2` into `‖projHyperplane x‖ ^ 2` and the last coordinate
squared when `0 < N`. -/
theorem norm_sq_eq_norm_sq_projHyperplane_add {N : ℕ} (hN : 0 < N)
    (x : EuclideanSpace ℝ (Fin N)) :
    ‖x‖ ^ 2 = ‖projHyperplane x‖ ^ 2 + (x ⟨N - 1, by omega⟩) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq x, EuclideanSpace.real_norm_sq_eq (projHyperplane x)]
  let e : Fin ((N - 1) + 1) ≃ Fin N := finCongr (by omega)
  rw [← e.sum_comp, Fin.sum_univ_castSucc]
  rfl

/-- `projHyperplane` is non-expansive: `‖projHyperplane x‖ ≤ ‖x‖`. -/
@[simp]
theorem norm_projHyperplane_le {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) :
    ‖projHyperplane x‖ ≤ ‖x‖ := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have hzero : projHyperplane x = 0 := by
      ext j
      have hj := j.isLt
      exact False.elim (by omega)
    rw [hzero, norm_zero]
    exact norm_nonneg x
  · have hsq : ‖projHyperplane x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
      rw [norm_sq_eq_norm_sq_projHyperplane_add hN x]
      linarith [sq_nonneg (x ⟨N - 1, by omega⟩)]
    exact le_of_sq_le_sq hsq (norm_nonneg x)

private noncomputable def householderReflection {N : ℕ} (v : EuclideanSpace ℝ (Fin N)) :
    EuclideanSpace ℝ (Fin N) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N) :=
  let f : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N) :=
    { toFun := fun x ↦ x - (2 * inner ℝ v x / ‖v‖ ^ 2) • v
      map_add' := fun x y ↦ by
        simp only [inner_add_right]
        rw [show 2 * (inner ℝ v x + inner ℝ v y) / ‖v‖ ^ 2 =
          2 * inner ℝ v x / ‖v‖ ^ 2 + 2 * inner ℝ v y / ‖v‖ ^ 2 by ring, add_smul]
        abel
      map_smul' := fun c x ↦ by
        simp only [inner_smul_right, RingHom.id_apply]
        rw [show 2 * (c * inner ℝ v x) / ‖v‖ ^ 2 = c * (2 * inner ℝ v x / ‖v‖ ^ 2) by ring,
          mul_smul, ← smul_sub] }
  have h_inv : Function.Involutive f := by
    intro x
    dsimp [f]
    have hinner : inner ℝ v (x - (2 * inner ℝ v x / ‖v‖ ^ 2) • v) = -inner ℝ v x := by
      rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
      by_cases hv : ‖v‖ = 0
      · have hv0 : v = 0 := norm_eq_zero.mp hv
        simp [hv0]
      · field_simp [hv]
        ring
    rw [hinner]
    rw [show 2 * -inner ℝ v x / ‖v‖ ^ 2 = -(2 * inner ℝ v x / ‖v‖ ^ 2) by ring, neg_smul,
      sub_neg_eq_add, sub_add_cancel]
  have h_norm : ∀ x, ‖f x‖ = ‖x‖ := by
    intro x
    rw [← sq_eq_sq₀ (norm_nonneg (f x)) (norm_nonneg x)]
    dsimp [f]
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    by_cases hv : ‖v‖ = 0
    · have hv0 : v = 0 := norm_eq_zero.mp hv
      simp [hv0]
    · rw [real_inner_comm x v]
      field_simp [hv]
      ring
  { toLinearEquiv := LinearEquiv.ofInvolutive f h_inv
    norm_map' := h_norm }

private theorem householderReflection_sub {N : ℕ} {u w : EuclideanSpace ℝ (Fin N)}
    (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) :
    householderReflection (u - w) u = w := by
  change u - (2 * inner ℝ (u - w) u / ‖u - w‖ ^ 2) • (u - w) = w
  by_cases huw : ‖u - w‖ = 0
  · have hsub0 : u - w = 0 := norm_eq_zero.mp huw
    have huw_eq : u = w := sub_eq_zero.mp hsub0
    simp [huw_eq]
  · have hinner : inner ℝ (u - w) u = 1 - inner ℝ w u := by
      rw [inner_sub_left, real_inner_self_eq_norm_sq, hu, one_pow]
    have hnorm_sq : ‖u - w‖ ^ 2 = 2 * (1 - inner ℝ w u) := by
      rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hu, hw, real_inner_comm u w]
      ring
    have hcoeff : 2 * inner ℝ (u - w) u / ‖u - w‖ ^ 2 = 1 := by
      rw [hinner, hnorm_sq]
      have hne : (1 : ℝ) - inner ℝ w u ≠ 0 := by
        intro h0
        apply huw
        rw [← sq_eq_zero_iff, hnorm_sq, h0, mul_zero]
      field_simp [hne]
    rw [hcoeff, one_smul, sub_sub_cancel]

private theorem eq_single_or_neg_single_of_projHyperplane_eq_zero {N : ℕ} (hN : 0 < N)
    {v : EuclideanSpace ℝ (Fin N)} (hv_norm : ‖v‖ = 1) (hv_proj : projHyperplane v = 0) :
    v = EuclideanSpace.single ⟨N - 1, by omega⟩ (1 : ℝ) ∨
      v = -EuclideanSpace.single ⟨N - 1, by omega⟩ (1 : ℝ) := by
  have hsq : (v ⟨N - 1, by omega⟩) ^ 2 = 1 := by
    have h := norm_sq_eq_norm_sq_projHyperplane_add hN v
    rw [hv_norm, hv_proj, norm_zero, one_pow, zero_pow two_ne_zero, zero_add] at h
    exact h.symm
  have hcoord_zero : ∀ i : Fin N, i ≠ ⟨N - 1, by omega⟩ → v i = 0 := by
    intro i hi
    have hlt : i.1 < N - 1 := by
      have hiN : i.1 < N := i.isLt
      have hne : i.1 ≠ N - 1 := fun heq ↦ hi (Fin.ext heq)
      omega
    have h := congrArg (fun w : EuclideanSpace ℝ (Fin (N - 1)) ↦ w ⟨i.1, hlt⟩) hv_proj
    simpa [projHyperplane_apply] using h
  rcases sq_eq_one_iff.mp hsq with h1 | hm1
  · left
    ext i
    by_cases hi : i = ⟨N - 1, by omega⟩
    · subst hi
      simp [h1]
    · simp [hi, hcoord_zero i hi]
  · right
    ext i
    by_cases hi : i = ⟨N - 1, by omega⟩
    · subst hi
      simp [hm1]
    · simp [hi, hcoord_zero i hi]

private theorem unitDirection_eq_of_projHyperplane_eq_zero {N : ℕ} (hN : 0 < N)
    (R : EuclideanSpace ℝ (Fin N) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N))
    {u w : EuclideanSpace ℝ (Fin N)}
    (hRu : R u = EuclideanSpace.single ⟨N - 1, by omega⟩ (1 : ℝ))
    (hw : w ≠ 0) (hproj : projHyperplane (R w) = 0) :
    u = unitDirection 0 w ∨ u = -unitDirection 0 w := by
  let eₙ : EuclideanSpace ℝ (Fin N) := EuclideanSpace.single ⟨N - 1, by omega⟩ (1 : ℝ)
  have h0w : (0 : EuclideanSpace ℝ (Fin N)) ≠ w := hw.symm
  let v : EuclideanSpace ℝ (Fin N) := R (unitDirection 0 w)
  have hv_norm : ‖v‖ = 1 := by
    rw [R.norm_map, norm_unitDirection h0w]
  have hv_proj : projHyperplane v = 0 := by
    dsimp [v, unitDirection]
    rw [sub_zero, map_smul, projHyperplane_smul]
    change (‖w‖)⁻¹ • projHyperplane (R w) = 0
    rw [hproj, smul_zero]
  rcases eq_single_or_neg_single_of_projHyperplane_eq_zero hN hv_norm hv_proj with hpos | hneg
  · left
    exact R.injective (hRu.trans hpos.symm)
  · right
    have hRneg : R (-unitDirection 0 w) = eₙ := by
      rw [map_neg, show R (unitDirection 0 w) = -eₙ from hneg, neg_neg]
    exact R.injective (hRu.trans hRneg.symm)

private theorem exists_linearIsometryEquiv_map_eq {N : ℕ}
    {u w : EuclideanSpace ℝ (Fin N)} (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) :
    ∃ R : EuclideanSpace ℝ (Fin N) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N), R u = w :=
  ⟨householderReflection (u - w), householderReflection_sub hu hw⟩

private theorem exists_reflection_proj_injective_and_nonzero_family {N N_k M : ℕ}
    {X : Fin N_k → EuclideanSpace ℝ (Fin N)} (hN : 1 < N) (hX : Function.Injective X)
    {V : Fin M → EuclideanSpace ℝ (Fin N)} (hV : ∀ m, V m ≠ 0) :
    ∃ R : EuclideanSpace ℝ (Fin N) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N),
      Function.Injective (fun k ↦ projHyperplane (R (X k))) ∧
      (∀ m, projHyperplane (R (V m)) ≠ 0) := by
  have hbad_fin : ((distinctPointDirections X : Set _) ∪
      (Set.range (fun m ↦ unitDirection 0 (V m)) ∪
       Set.range (fun m ↦ -unitDirection 0 (V m)))).Finite :=
    (distinctPointDirections X).finite_toSet.union
      ((Set.finite_range _).union (Set.finite_range _))
  obtain ⟨u, hu_sphere, hu_not_bad⟩ :=
    ((infinite_sphere_euclideanSpace hN).sdiff hbad_fin).nonempty
  have hu_norm : ‖u‖ = 1 := by
    rwa [Metric.mem_sphere, dist_zero_right] at hu_sphere
  have heₙ : ‖EuclideanSpace.single (𝕜 := ℝ) (⟨N - 1, by omega⟩ : Fin N) (1 : ℝ)‖ = 1 :=
    EuclideanSpace.orthonormal_single.norm_eq_one (⟨N - 1, by omega⟩ : Fin N)
  obtain ⟨R, hRu⟩ := exists_linearIsometryEquiv_map_eq hu_norm heₙ
  refine ⟨R, ?_, ?_⟩
  · intro i j hij_proj
    dsimp only at hij_proj
    by_contra hij
    have hXij : X j - X i ≠ 0 := sub_ne_zero.mpr (hX.ne (Ne.symm hij))
    have hproj_sub : projHyperplane (R (X j - X i)) = 0 := by
      rw [R.map_sub, projHyperplane_sub, hij_proj, sub_self]
    have hu_mem : u ∈ distinctPointDirections X := by
      have hdir : unitDirection (X i) (X j) = unitDirection 0 (X j - X i) := by
        rw [unitDirection_def, unitDirection_def, sub_zero]
      rcases unitDirection_eq_of_projHyperplane_eq_zero (by omega) R hRu hXij
          hproj_sub with hu1 | hu2
      · rw [mem_distinctPointDirections]
        exact ⟨i, j, hij, hdir.trans hu1.symm⟩
      · rw [mem_distinctPointDirections]
        refine ⟨j, i, Ne.symm hij, ?_⟩
        rw [unitDirection_neg, hdir, ← hu2]
    exact hu_not_bad (Or.inl (Finset.mem_coe.mpr hu_mem))
  · intro m hproj_m
    rcases unitDirection_eq_of_projHyperplane_eq_zero (by omega) R hRu (hV m)
        hproj_m with hu1 | hu2
    · exact hu_not_bad (Or.inr (Or.inl ⟨m, hu1.symm⟩))
    · exact hu_not_bad (Or.inr (Or.inr ⟨m, hu2.symm⟩))

/-- For `1 < N`, any injective finite configuration `X : Fin N_k → EuclideanSpace ℝ (Fin N)` can
be rotated by a linear isometry equivalence `R` so that `projHyperplane ∘ R ∘ X` remains
injective. -/
theorem exists_rotation_proj_injective {N N_k : ℕ}
    {X : Fin N_k → EuclideanSpace ℝ (Fin N)} (hN : 1 < N) (hX : Function.Injective X) :
    ∃ R : EuclideanSpace ℝ (Fin N) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N),
      Function.Injective (fun k ↦ projHyperplane (R (X k))) := by
  obtain ⟨R, hR, _⟩ := exists_reflection_proj_injective_and_nonzero_family
    (V := Fin.elim0) hN hX (fun m ↦ Fin.elim0 m)
  exact ⟨R, hR⟩

/-- For `1 < N`, given an injective configuration `X : Fin N_k → EuclideanSpace ℝ (Fin N)` of
nonzero points and a family `D : Fin N_k → EuclideanSpace ℝ (Fin N)` of nonzero vectors, there
exists a linear isometry equivalence `R` such that `projHyperplane ∘ R ∘ X` is injective and
every `projHyperplane (R (X k))` and `projHyperplane (R (D k))` is nonzero. -/
theorem exists_rotation_proj_injective_and_nonzero {N N_k : ℕ}
    {X : Fin N_k → EuclideanSpace ℝ (Fin N)} (hN : 1 < N) (hX : Function.Injective X)
    (hX0 : ∀ k, X k ≠ 0) {D : Fin N_k → EuclideanSpace ℝ (Fin N)} (hD0 : ∀ k, D k ≠ 0) :
    ∃ R : EuclideanSpace ℝ (Fin N) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N),
      Function.Injective (fun k ↦ projHyperplane (R (X k))) ∧
      (∀ k, projHyperplane (R (X k)) ≠ 0) ∧
      (∀ k, projHyperplane (R (D k)) ≠ 0) := by
  let V : Fin (N_k + N_k) → EuclideanSpace ℝ (Fin N) := Fin.addCases X D
  have hV : ∀ m, V m ≠ 0 := by
    intro m
    induction m using Fin.addCases with
    | left k =>
        dsimp [V]
        rw [Fin.addCases_left]
        exact hX0 k
    | right k =>
        dsimp [V]
        rw [Fin.addCases_right]
        exact hD0 k
  obtain ⟨R, hR_inj, hR_ne⟩ := exists_reflection_proj_injective_and_nonzero_family hN hX hV
  refine ⟨R, hR_inj, fun k ↦ ?_, fun k ↦ ?_⟩
  · have hk := hR_ne (Fin.castAdd N_k k)
    dsimp [V] at hk
    rwa [Fin.addCases_left] at hk
  · have hk := hR_ne (Fin.natAdd N_k k)
    dsimp [V] at hk
    rwa [Fin.addCases_right] at hk

/-! ### Exact Line Integrals Along the Axial Coordinate -/

private noncomputable def logAntideriv (a z₀ z : ℝ) : ℝ :=
  Real.log ((z - z₀) + Real.sqrt (a ^ 2 + (z - z₀) ^ 2))

private theorem add_sqrt_sq_add_sq_pos {a : ℝ} (ha : 0 < a) (t : ℝ) :
    0 < t + Real.sqrt (a ^ 2 + t ^ 2) := by
  rw [add_comm (a ^ 2) (t ^ 2)]
  exact Real.add_sqrt_sq_add_pos (sq_pos_of_pos ha) t

private theorem hasDerivAt_logAntideriv {a : ℝ} (ha : 0 < a) (z₀ z : ℝ) :
    HasDerivAt (logAntideriv a z₀) (Real.sqrt (a ^ 2 + (z - z₀) ^ 2))⁻¹ z := by
  have harg_pos : 0 < (z - z₀) + Real.sqrt (a ^ 2 + (z - z₀) ^ 2) :=
    add_sqrt_sq_add_sq_pos ha (z - z₀)
  have hsub : HasDerivAt (fun w : ℝ ↦ w - z₀) 1 z := (hasDerivAt_id z).sub_const z₀
  have hinner : HasDerivAt (fun w : ℝ ↦ (w - z₀) + Real.sqrt (a ^ 2 + (w - z₀) ^ 2))
      (((z - z₀) + Real.sqrt (a ^ 2 + (z - z₀) ^ 2)) / Real.sqrt (a ^ 2 + (z - z₀) ^ 2)) z := by
    have h := (Real.hasDerivAt_add_sqrt_sq_add (sq_pos_of_pos ha) (z - z₀)).comp z hsub
    simpa only [Function.comp_def, add_comm (a ^ 2), mul_one] using h
  refine (hinner.log harg_pos.ne').congr_deriv ?_
  have hsqrt_ne : Real.sqrt (a ^ 2 + (z - z₀) ^ 2) ≠ 0 := by positivity
  field_simp [harg_pos.ne', hsqrt_ne]

private theorem tendsto_div_add_sqrt_atTop (a c : ℝ) :
    Filter.Tendsto (fun L : ℝ ↦ ((L + c) + Real.sqrt (a ^ 2 + (L + c) ^ 2)) / L)
      Filter.atTop (nhds 2) := by
  have hlin : Filter.Tendsto (fun L : ℝ ↦ 1 + c / L) Filter.atTop (nhds (1 + 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
  have haL : Filter.Tendsto (fun L : ℝ ↦ a / L) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hrad : Filter.Tendsto
      (fun L : ℝ ↦ Real.sqrt ((a / L) ^ 2 + (1 + c / L) ^ 2))
      Filter.atTop (nhds (Real.sqrt (0 ^ 2 + (1 + 0) ^ 2))) :=
    Real.continuous_sqrt.continuousAt.tendsto.comp ((haL.pow 2).add (hlin.pow 2))
  have hsum : Filter.Tendsto
      (fun L : ℝ ↦ (1 + c / L) + Real.sqrt ((a / L) ^ 2 + (1 + c / L) ^ 2))
      Filter.atTop (nhds 2) := by
    convert hlin.add hrad using 2
    norm_num
  refine hsum.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with L hL
  have hL_ne : L ≠ 0 := hL.ne'
  have hL_inv : L⁻¹ * Real.sqrt (a ^ 2 + (L + c) ^ 2) =
      Real.sqrt ((a / L) ^ 2 + (1 + c / L) ^ 2) := by
    rw [← Real.sqrt_sq (inv_nonneg.mpr hL.le), ← Real.sqrt_mul (sq_nonneg _)]
    congr 1
    field_simp [hL_ne]
  calc (1 + c / L) + Real.sqrt ((a / L) ^ 2 + (1 + c / L) ^ 2)
      = (L + c) / L + L⁻¹ * Real.sqrt (a ^ 2 + (L + c) ^ 2) := by
          rw [hL_inv]
          field_simp [hL_ne]
    _ = ((L + c) + Real.sqrt (a ^ 2 + (L + c) ^ 2)) / L := by
          field_simp [hL_ne]

private theorem neg_add_sqrt_sq_add_eq {c : ℝ} (hc : 0 < c) (t : ℝ) :
    -t + Real.sqrt (c ^ 2 + t ^ 2) = c ^ 2 / (t + Real.sqrt (c ^ 2 + t ^ 2)) := by
  have hpos : 0 < t + Real.sqrt (c ^ 2 + t ^ 2) := add_sqrt_sq_add_sq_pos hc t
  have hrad : 0 ≤ c ^ 2 + t ^ 2 := by positivity
  rw [eq_div_iff hpos.ne']
  calc (-t + Real.sqrt (c ^ 2 + t ^ 2)) * (t + Real.sqrt (c ^ 2 + t ^ 2))
      = (Real.sqrt (c ^ 2 + t ^ 2)) ^ 2 - t ^ 2 := by ring
    _ = (c ^ 2 + t ^ 2) - t ^ 2 := by rw [Real.sq_sqrt hrad]
    _ = c ^ 2 := by ring

/-- Symmetric-interval limit of the regularized point-mass line integral along the `z`-axis:
`∫ z in (-L)..L, ((√(a ^ 2 + (z - z₀) ^ 2))⁻¹ - (√(b ^ 2 + z ^ 2))⁻¹) → 2 * Real.log (b / a)`
as `L → ∞` for `0 < a` and `0 < b`. -/
theorem tendsto_integral_inv_sqrt_sub_inv_sqrt {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (z₀ : ℝ) :
    Filter.Tendsto
      (fun L : ℝ ↦ ∫ z in (-L)..L,
        ((Real.sqrt (a ^ 2 + (z - z₀) ^ 2))⁻¹ - (Real.sqrt (b ^ 2 + z ^ 2))⁻¹))
      Filter.atTop (nhds (2 * Real.log (b / a))) := by
  let f : ℝ → ℝ := fun z ↦
    (Real.sqrt (a ^ 2 + (z - z₀) ^ 2))⁻¹ - (Real.sqrt (b ^ 2 + z ^ 2))⁻¹
  let F : ℝ → ℝ := logAntideriv a z₀ - fun z ↦ logAntideriv b 0 z
  have hF_deriv : ∀ z : ℝ, HasDerivAt F (f z) z := by
    intro z
    have h1 := hasDerivAt_logAntideriv ha z₀ z
    have h2 := hasDerivAt_logAntideriv hb 0 z
    exact (h1.sub h2).congr_deriv (by simp [f])
  have hf_cont : Continuous f := by
    refine Continuous.sub ?_ ?_
    · refine Continuous.inv₀ (by fun_prop) fun z ↦ ?_
      have : 0 < a ^ 2 + (z - z₀) ^ 2 := by positivity
      exact (Real.sqrt_pos.mpr this).ne'
    · refine Continuous.inv₀ (by fun_prop) fun z ↦ ?_
      have : 0 < b ^ 2 + z ^ 2 := by positivity
      exact (Real.sqrt_pos.mpr this).ne'
  have hint_eq : (fun L : ℝ ↦ ∫ z in (-L)..L, f z) = fun L : ℝ ↦ F L - F (-L) := by
    ext L
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun z _ ↦ hF_deriv z) (hf_cont.intervalIntegrable (-L) L)
  rw [hint_eq]
  have htop_ratio : Filter.Tendsto
      (fun L : ℝ ↦ ((L - z₀) + Real.sqrt (a ^ 2 + (L - z₀) ^ 2)) /
        (L + Real.sqrt (b ^ 2 + L ^ 2)))
      Filter.atTop (nhds 1) := by
    have hnum := tendsto_div_add_sqrt_atTop a (-z₀)
    have hden := tendsto_div_add_sqrt_atTop b 0
    have hdiv : Filter.Tendsto
        (fun L : ℝ ↦ (((L + -z₀) + Real.sqrt (a ^ 2 + (L + -z₀) ^ 2)) / L) /
          (((L + 0) + Real.sqrt (b ^ 2 + (L + 0) ^ 2)) / L))
        Filter.atTop (nhds (2 / 2)) := hnum.div hden two_ne_zero
    rw [div_self two_ne_zero] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with L hL
    have hL_ne : L ≠ 0 := hL.ne'
    rw [← sub_eq_add_neg L z₀, add_zero]
    field_simp [hL_ne]
  have htop : Filter.Tendsto F Filter.atTop (nhds 0) := by
    have hlog := (Real.continuousAt_log one_ne_zero).tendsto.comp htop_ratio
    rw [Real.log_one] at hlog
    refine hlog.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with L _
    have h1 : 0 < (L - z₀) + Real.sqrt (a ^ 2 + (L - z₀) ^ 2) :=
      add_sqrt_sq_add_sq_pos ha (L - z₀)
    have h2 : 0 < L + Real.sqrt (b ^ 2 + L ^ 2) := by
      simpa using add_sqrt_sq_add_sq_pos hb L
    simp only [F, Pi.sub_apply, logAntideriv, sub_zero, Function.comp_def]
    rw [Real.log_div h1.ne' h2.ne']
  have hbot_ratio : Filter.Tendsto
      (fun L : ℝ ↦ ((-L - z₀) + Real.sqrt (a ^ 2 + (-L - z₀) ^ 2)) /
        (-L + Real.sqrt (b ^ 2 + (-L) ^ 2)))
      Filter.atTop (nhds (a ^ 2 / b ^ 2)) := by
    have hnum := tendsto_div_add_sqrt_atTop b 0
    have hden := tendsto_div_add_sqrt_atTop a z₀
    have hquot : Filter.Tendsto
        (fun L : ℝ ↦ (a ^ 2 / b ^ 2) *
          ((((L + 0) + Real.sqrt (b ^ 2 + (L + 0) ^ 2)) / L) /
            (((L + z₀) + Real.sqrt (a ^ 2 + (L + z₀) ^ 2)) / L)))
        Filter.atTop (nhds ((a ^ 2 / b ^ 2) * (2 / 2))) :=
      tendsto_const_nhds.mul (hnum.div hden two_ne_zero)
    have hlim_eq : (a ^ 2 / b ^ 2) * ((2 : ℝ) / 2) = a ^ 2 / b ^ 2 := by
      rw [div_self two_ne_zero, mul_one]
    rw [hlim_eq] at hquot
    refine hquot.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with L hL
    have hL_ne : L ≠ 0 := hL.ne'
    have h1 : (-L - z₀) + Real.sqrt (a ^ 2 + (-L - z₀) ^ 2) =
        a ^ 2 / ((L + z₀) + Real.sqrt (a ^ 2 + (L + z₀) ^ 2)) := by
      have h := neg_add_sqrt_sq_add_eq ha (L + z₀)
      have hsq : (-L - z₀) ^ 2 = (L + z₀) ^ 2 := by ring
      have hlin : -L - z₀ = -(L + z₀) := by ring
      rwa [hsq, hlin]
    have h2 : -L + Real.sqrt (b ^ 2 + (-L) ^ 2) =
        b ^ 2 / (L + Real.sqrt (b ^ 2 + L ^ 2)) := by
      have h := neg_add_sqrt_sq_add_eq hb L
      rwa [neg_sq]
    rw [h1, h2, add_zero]
    have hp1 : 0 < L + Real.sqrt (b ^ 2 + L ^ 2) := by
      simpa using add_sqrt_sq_add_sq_pos hb L
    have hp2 : 0 < (L + z₀) + Real.sqrt (a ^ 2 + (L + z₀) ^ 2) :=
      add_sqrt_sq_add_sq_pos ha (L + z₀)
    field_simp [hL_ne, hb.ne', hp1.ne', hp2.ne']
  have hbot : Filter.Tendsto (fun L : ℝ ↦ F (-L)) Filter.atTop
      (nhds (Real.log (a ^ 2 / b ^ 2))) := by
    have hab_ne : a ^ 2 / b ^ 2 ≠ 0 := by positivity
    have hlog := (Real.continuousAt_log hab_ne).tendsto.comp hbot_ratio
    refine hlog.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with L _
    have h1 : 0 < (-L - z₀) + Real.sqrt (a ^ 2 + (-L - z₀) ^ 2) :=
      add_sqrt_sq_add_sq_pos ha (-L - z₀)
    have h2 : 0 < -L + Real.sqrt (b ^ 2 + (-L) ^ 2) := by
      simpa using add_sqrt_sq_add_sq_pos hb (-L)
    simp only [F, Pi.sub_apply, logAntideriv, sub_zero, Function.comp_def]
    rw [Real.log_div h1.ne' h2.ne']
  have hsub := htop.sub hbot
  have hlog_eq : (0 : ℝ) - Real.log (a ^ 2 / b ^ 2) = 2 * Real.log (b / a) := by
    rw [zero_sub, ← div_pow, Real.log_pow, Nat.cast_ofNat, ← mul_neg, ← Real.log_inv, inv_div]
  rwa [hlog_eq] at hsub

/-- For `0 < a`, `0 < b`, and `z₀ : ℝ`, the regularized point-mass difference
`z ↦ (√(a ^ 2 + (z - z₀) ^ 2))⁻¹ - (√(b ^ 2 + z ^ 2))⁻¹` is Lebesgue integrable on `ℝ`. -/
theorem integrable_inv_sqrt_sub_inv_sqrt {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (z₀ : ℝ) :
    MeasureTheory.Integrable (fun z : ℝ ↦
      (Real.sqrt (a ^ 2 + (z - z₀) ^ 2))⁻¹ - (Real.sqrt (b ^ 2 + z ^ 2))⁻¹) := by
  let f : ℝ → ℝ := fun z ↦
    (Real.sqrt (a ^ 2 + (z - z₀) ^ 2))⁻¹ - (Real.sqrt (b ^ 2 + z ^ 2))⁻¹
  have hf_cont : Continuous f := by
    refine Continuous.sub ?_ ?_
    · refine Continuous.inv₀ (by fun_prop) fun z ↦ ?_
      have : 0 < a ^ 2 + (z - z₀) ^ 2 := by positivity
      exact (Real.sqrt_pos.mpr this).ne'
    · refine Continuous.inv₀ (by fun_prop) fun z ↦ ?_
      have : 0 < b ^ 2 + z ^ 2 := by positivity
      exact (Real.sqrt_pos.mpr this).ne'
  let c₁ : ℝ := (1 + |z₀| / a)⁻¹
  have hc₁ : 0 < c₁ := by positivity
  let c₂ : ℝ := min c₁ (a / b)
  have hc₂ : 0 < c₂ := lt_min hc₁ (div_pos ha hb)
  let C₁ : ℝ := |b ^ 2 - a ^ 2 - z₀ ^ 2| / b + 2 * |z₀|
  have hC₁ : 0 ≤ C₁ := by positivity
  let K : ℝ := C₁ * (1 + b⁻¹ ^ 2) / (c₂ / 2)
  have hmaj : MeasureTheory.Integrable (fun z : ℝ ↦ K * (z ^ 2 + 1 ^ 2)⁻¹) :=
    (TauCeti.integrable_inv_sq_add_sq one_ne_zero).const_mul K
  refine hmaj.mono' hf_cont.aestronglyMeasurable (Filter.Eventually.of_forall fun z ↦ ?_)
  let R₁ : ℝ := Real.sqrt (a ^ 2 + (z - z₀) ^ 2)
  let R₂ : ℝ := Real.sqrt (b ^ 2 + z ^ 2)
  have haR₁ : a ≤ R₁ := Real.le_sqrt_of_sq_le (by linarith [sq_nonneg (z - z₀)])
  have hzR₁ : |z - z₀| ≤ R₁ := Real.abs_le_sqrt (by linarith [sq_nonneg a])
  have hbR₂ : b ≤ R₂ := Real.le_sqrt_of_sq_le (by linarith [sq_nonneg z])
  have hzR₂ : |z| ≤ R₂ := Real.abs_le_sqrt (by linarith [sq_nonneg b])
  have hR₁_pos : 0 < R₁ := ha.trans_le haR₁
  have hR₂_pos : 0 < R₂ := hb.trans_le hbR₂
  have hR₁_sq : R₁ ^ 2 = a ^ 2 + (z - z₀) ^ 2 := Real.sq_sqrt (by positivity)
  have hR₂_sq : R₂ ^ 2 = b ^ 2 + z ^ 2 := Real.sq_sqrt (by positivity)
  have hz_bound : |z| ≤ (1 + |z₀| / a) * R₁ := by
    have htri : |z| ≤ |z - z₀| + |z₀| := by
      simpa [sub_add_cancel] using abs_add_le (z - z₀) z₀
    have hz₀_le : |z₀| ≤ (|z₀| / a) * R₁ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ ha]
      exact mul_le_mul_of_nonneg_left haR₁ (abs_nonneg z₀)
    nlinarith
  have hc₁_le : c₁ * |z| ≤ R₁ := by
    dsimp [c₁]
    rw [inv_mul_le_iff₀ (by positivity)]
    exact hz_bound
  have hden_quad : c₂ * R₂ ^ 2 ≤ 2 * R₁ * (R₁ + R₂) := by
    have h1 : c₁ * z ^ 2 ≤ R₁ * (R₁ + R₂) := by
      calc c₁ * z ^ 2
          = (c₁ * |z|) * |z| := by rw [← sq_abs z]; ring
        _ ≤ R₁ * (R₁ + R₂) := by
            refine mul_le_mul hc₁_le (by linarith) (abs_nonneg z) hR₁_pos.le
    have h2 : a * b ≤ R₁ * (R₁ + R₂) :=
      mul_le_mul haR₁ (by linarith) hb.le hR₁_pos.le
    have hc₂_z : c₂ * z ^ 2 ≤ c₁ * z ^ 2 :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg z)
    have hc₂_b : c₂ * b ^ 2 ≤ a * b := by
      calc c₂ * b ^ 2
          ≤ (a / b) * b ^ 2 := mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg b)
        _ = a * b := by field_simp [hb.ne']
    rw [hR₂_sq]
    linarith
  have hden_cube : (c₂ / 2) * R₂ ^ 3 ≤ R₁ * R₂ * (R₁ + R₂) := by
    have h := mul_le_mul_of_nonneg_right hden_quad hR₂_pos.le
    linarith
  have hnum_diff : |R₂ ^ 2 - R₁ ^ 2| ≤ C₁ * R₂ := by
    have hdiff_eq : R₂ ^ 2 - R₁ ^ 2 = (b ^ 2 - a ^ 2 - z₀ ^ 2) + 2 * z₀ * z := by
      rw [hR₂_sq, hR₁_sq]
      ring
    have h1 : |b ^ 2 - a ^ 2 - z₀ ^ 2| ≤ (|b ^ 2 - a ^ 2 - z₀ ^ 2| / b) * R₂ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hb]
      exact mul_le_mul_of_nonneg_left hbR₂ (abs_nonneg _)
    have h2 : |2 * z₀ * z| ≤ 2 * |z₀| * R₂ := by
      rw [abs_mul, abs_mul, abs_of_pos two_pos]
      exact mul_le_mul_of_nonneg_left hzR₂ (by positivity : 0 ≤ 2 * |z₀|)
    rw [hdiff_eq]
    exact (abs_add_le _ _).trans (by dsimp [C₁]; linarith)
  have hz_sq_one : z ^ 2 + 1 ^ 2 ≤ (1 + b⁻¹ ^ 2) * R₂ ^ 2 := by
    have h1 : (1 : ℝ) ≤ b⁻¹ * R₂ := by
      rw [inv_mul_eq_div, le_div_iff₀ hb, one_mul]
      exact hbR₂
    have h1sq : (1 : ℝ) ^ 2 ≤ b⁻¹ ^ 2 * R₂ ^ 2 := by
      have h := mul_self_le_mul_self zero_le_one h1
      linarith
    have hzsq : z ^ 2 ≤ R₂ ^ 2 := by
      rw [hR₂_sq]
      linarith [sq_nonneg b]
    linarith
  have hf_eq : R₁⁻¹ - R₂⁻¹ = (R₂ ^ 2 - R₁ ^ 2) / (R₁ * R₂ * (R₁ + R₂)) := by
    have hsum_pos : 0 < R₁ + R₂ := add_pos hR₁_pos hR₂_pos
    field_simp [hR₁_pos.ne', hR₂_pos.ne', hsum_pos.ne']
    ring
  have hden_pos : 0 < R₁ * R₂ * (R₁ + R₂) := by positivity
  have hz1_pos : 0 < z ^ 2 + 1 ^ 2 := by positivity
  rw [Real.norm_eq_abs, hf_eq, abs_div, abs_of_pos hden_pos, div_le_iff₀ hden_pos]
  calc |R₂ ^ 2 - R₁ ^ 2|
      ≤ C₁ * R₂ := hnum_diff
    _ = C₁ * R₂ * 1 := (mul_one _).symm
    _ ≤ C₁ * R₂ * ((1 + b⁻¹ ^ 2) * R₂ ^ 2 * (z ^ 2 + 1 ^ 2)⁻¹) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [← div_eq_mul_inv, one_le_div hz1_pos]
          exact hz_sq_one
    _ = K * (z ^ 2 + 1 ^ 2)⁻¹ * ((c₂ / 2) * R₂ ^ 3) := by
          dsimp [K]
          field_simp [hc₂.ne']
    _ ≤ K * (z ^ 2 + 1 ^ 2)⁻¹ * (R₁ * R₂ * (R₁ + R₂)) := by
          refine mul_le_mul_of_nonneg_left hden_cube ?_
          have : 0 ≤ K := by positivity
          exact mul_nonneg this (inv_nonneg.mpr hz1_pos.le)

/-- For `0 < a`, `0 < b`, and `z₀ : ℝ`, the Lebesgue integral of
`z ↦ (√(a ^ 2 + (z - z₀) ^ 2))⁻¹ - (√(b ^ 2 + z ^ 2))⁻¹` over `ℝ` equals `2 * Real.log (b / a)`. -/
theorem integral_inv_sqrt_sub_inv_sqrt {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (z₀ : ℝ) :
    ∫ z : ℝ, ((Real.sqrt (a ^ 2 + (z - z₀) ^ 2))⁻¹ - (Real.sqrt (b ^ 2 + z ^ 2))⁻¹) =
      2 * Real.log (b / a) := by
  have hint := integrable_inv_sqrt_sub_inv_sqrt ha hb z₀
  have htend_int := MeasureTheory.intervalIntegral_tendsto_integral
    hint tendsto_neg_atTop_atBot tendsto_id
  exact tendsto_nhds_unique htend_int (tendsto_integral_inv_sqrt_sub_inv_sqrt ha hb z₀)

/-- For `0 < a` and `z₀ : ℝ`, the transverse dipole integrand
`z ↦ ((√(a ^ 2 + (z - z₀) ^ 2)) ^ 3)⁻¹` is Lebesgue integrable on `ℝ`. -/
theorem integrable_inv_sqrt_cube {a : ℝ} (ha : 0 < a) (z₀ : ℝ) :
    MeasureTheory.Integrable (fun z : ℝ ↦ ((Real.sqrt (a ^ 2 + (z - z₀) ^ 2)) ^ 3)⁻¹) := by
  have hcont : Continuous (fun z : ℝ ↦ ((Real.sqrt (a ^ 2 + (z - z₀) ^ 2)) ^ 3)⁻¹) := by
    refine Continuous.inv₀ (by fun_prop) fun z ↦ ?_
    have : 0 < a ^ 2 + (z - z₀) ^ 2 := by positivity
    exact pow_ne_zero 3 (Real.sqrt_pos.mpr this).ne'
  have hmaj : MeasureTheory.Integrable (fun z : ℝ ↦ a⁻¹ * ((z - z₀) ^ 2 + a ^ 2)⁻¹) :=
    ((TauCeti.integrable_inv_sq_add_sq ha.ne').comp_sub_right z₀).const_mul a⁻¹
  refine hmaj.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun z ↦ ?_)
  let r : ℝ := Real.sqrt (a ^ 2 + (z - z₀) ^ 2)
  have har : a ≤ r := Real.le_sqrt_of_sq_le (by linarith [sq_nonneg (z - z₀)])
  have hr_pos : 0 < r := ha.trans_le har
  have hr_sq : r ^ 2 = a ^ 2 + (z - z₀) ^ 2 := Real.sq_sqrt (by positivity)
  have hden_pos : 0 < ((z - z₀) ^ 2 + a ^ 2) * a := by positivity
  have hden_le : ((z - z₀) ^ 2 + a ^ 2) * a ≤ r ^ 3 := by
    calc ((z - z₀) ^ 2 + a ^ 2) * a
        = r ^ 2 * a := by rw [hr_sq, add_comm]
      _ ≤ r ^ 2 * r := mul_le_mul_of_nonneg_left har (sq_nonneg r)
      _ = r ^ 3 := by ring
  rw [Real.norm_of_nonneg (inv_nonneg.mpr (pow_nonneg hr_pos.le 3)),
    show a⁻¹ * ((z - z₀) ^ 2 + a ^ 2)⁻¹ = (((z - z₀) ^ 2 + a ^ 2) * a)⁻¹ by
      rw [← mul_inv, mul_comm a]]
  exact inv_anti₀ hden_pos hden_le

/-- For `0 < a` and `z₀ : ℝ`, the Lebesgue integral of
`z ↦ ((√(a ^ 2 + (z - z₀) ^ 2)) ^ 3)⁻¹` over `ℝ` equals `2 / a ^ 2`. -/
theorem integral_inv_sqrt_cube {a : ℝ} (ha : 0 < a) (z₀ : ℝ) :
    ∫ z : ℝ, ((Real.sqrt (a ^ 2 + (z - z₀) ^ 2)) ^ 3)⁻¹ = 2 / a ^ 2 := by
  let g : ℝ → ℝ := fun z ↦ ((Real.sqrt (a ^ 2 + (z - z₀) ^ 2)) ^ 3)⁻¹
  let G : ℝ → ℝ := fun z ↦ (z - z₀) / (a ^ 2 * Real.sqrt (a ^ 2 + (z - z₀) ^ 2))
  have hderiv : ∀ z : ℝ, HasDerivAt G (g z) z := by
    intro z
    have hs_pos : 0 < a ^ 2 + (z - z₀) ^ 2 := by positivity
    have hr_pos : 0 < Real.sqrt (a ^ 2 + (z - z₀) ^ 2) := Real.sqrt_pos.mpr hs_pos
    have hu : HasDerivAt (fun w : ℝ ↦ w - z₀) 1 z := (hasDerivAt_id z).sub_const z₀
    have hs : HasDerivAt (fun w : ℝ ↦ a ^ 2 + (w - z₀) ^ 2) (2 * (z - z₀)) z := by
      have h := (hasDerivAt_pow 2 (z - z₀)).comp z hu
      simpa using h.const_add (a ^ 2)
    have hr : HasDerivAt (fun w : ℝ ↦ Real.sqrt (a ^ 2 + (w - z₀) ^ 2))
        ((2 * (z - z₀)) / (2 * Real.sqrt (a ^ 2 + (z - z₀) ^ 2))) z :=
      hs.sqrt hs_pos.ne'
    have hden : HasDerivAt (fun w : ℝ ↦ a ^ 2 * Real.sqrt (a ^ 2 + (w - z₀) ^ 2))
        (a ^ 2 * ((2 * (z - z₀)) / (2 * Real.sqrt (a ^ 2 + (z - z₀) ^ 2)))) z :=
      hr.const_mul (a ^ 2)
    have hden_ne : a ^ 2 * Real.sqrt (a ^ 2 + (z - z₀) ^ 2) ≠ 0 := by positivity
    refine (hu.div hden hden_ne).congr_deriv ?_
    have hr_sq : Real.sqrt (a ^ 2 + (z - z₀) ^ 2) ^ 2 = a ^ 2 + (z - z₀) ^ 2 :=
      Real.sq_sqrt hs_pos.le
    dsimp [g]
    field_simp [ha.ne', hr_pos.ne']
    rw [hr_sq]
    ring
  have hratio : Filter.Tendsto
      (fun z : ℝ ↦ (a ^ 2 * Real.sqrt ((a / (z - z₀)) ^ 2 + 1))⁻¹)
      Filter.atTop (nhds (a ^ 2)⁻¹) := by
    have hsub_top : Filter.Tendsto (fun z : ℝ ↦ z - z₀) Filter.atTop Filter.atTop :=
      tendsto_id.atTop_add tendsto_const_nhds
    have hadiv : Filter.Tendsto (fun z : ℝ ↦ a / (z - z₀)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop hsub_top
    have hsqrt : Filter.Tendsto (fun z : ℝ ↦ Real.sqrt ((a / (z - z₀)) ^ 2 + 1))
        Filter.atTop (nhds (Real.sqrt (0 ^ 2 + 1))) :=
      Real.continuous_sqrt.continuousAt.tendsto.comp ((hadiv.pow 2).add tendsto_const_nhds)
    have hlim : (a ^ 2 * Real.sqrt (0 ^ 2 + 1))⁻¹ = (a ^ 2)⁻¹ := by norm_num
    rw [← hlim]
    exact (tendsto_const_nhds.mul hsqrt).inv₀ (by norm_num [ha.ne'])
  have htop : Filter.Tendsto G Filter.atTop (nhds (a ^ 2)⁻¹) := by
    refine hratio.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop z₀] with z hz
    have hpos : 0 < z - z₀ := sub_pos.mpr hz
    have hmul : (z - z₀) * Real.sqrt ((a / (z - z₀)) ^ 2 + 1) =
        Real.sqrt (a ^ 2 + (z - z₀) ^ 2) := by
      nth_rw 1 [← Real.sqrt_sq hpos.le]
      rw [← Real.sqrt_mul (sq_nonneg _)]
      congr 1
      field_simp [hpos.ne']
    dsimp [G]
    rw [← hmul]
    field_simp [hpos.ne', ha.ne']
  have hratio_bot : Filter.Tendsto
      (fun z : ℝ ↦ -(a ^ 2 * Real.sqrt ((a / (z - z₀)) ^ 2 + 1))⁻¹)
      Filter.atBot (nhds (-(a ^ 2)⁻¹)) := by
    have hsub_bot : Filter.Tendsto (fun z : ℝ ↦ z - z₀) Filter.atBot Filter.atBot :=
      tendsto_id.atBot_add tendsto_const_nhds
    have hadiv : Filter.Tendsto (fun z : ℝ ↦ a / (z - z₀)) Filter.atBot (nhds 0) :=
      tendsto_const_nhds.div_atBot hsub_bot
    have hsqrt : Filter.Tendsto (fun z : ℝ ↦ Real.sqrt ((a / (z - z₀)) ^ 2 + 1))
        Filter.atBot (nhds (Real.sqrt (0 ^ 2 + 1))) :=
      Real.continuous_sqrt.continuousAt.tendsto.comp ((hadiv.pow 2).add tendsto_const_nhds)
    have hlim : -(a ^ 2 * Real.sqrt (0 ^ 2 + 1))⁻¹ = -(a ^ 2)⁻¹ := by norm_num
    rw [← hlim]
    exact ((tendsto_const_nhds.mul hsqrt).inv₀ (by norm_num [ha.ne'])).neg
  have hbot : Filter.Tendsto G Filter.atBot (nhds (-(a ^ 2)⁻¹)) := by
    refine hratio_bot.congr' ?_
    filter_upwards [Filter.eventually_lt_atBot z₀] with z hz
    have hpos : 0 < z₀ - z := sub_pos.mpr hz
    have hmul : (z₀ - z) * Real.sqrt ((a / (z - z₀)) ^ 2 + 1) =
        Real.sqrt (a ^ 2 + (z - z₀) ^ 2) := by
      nth_rw 1 [← Real.sqrt_sq hpos.le]
      rw [← Real.sqrt_mul (sq_nonneg _)]
      congr 1
      have hne : z - z₀ ≠ 0 := sub_ne_zero.mpr hz.ne
      field_simp [hne]
      ring
    dsimp [G]
    rw [← hmul]
    have hne : z - z₀ ≠ 0 := sub_ne_zero.mpr hz.ne
    have hsqrt_pos : 0 < Real.sqrt ((a / (z - z₀)) ^ 2 + 1) := by positivity
    field_simp [hne, hpos.ne', ha.ne', hsqrt_pos.ne']
    ring
  rw [MeasureTheory.integral_of_hasDerivAt_of_tendsto
    hderiv (integrable_inv_sqrt_cube ha z₀) hbot htop]
  ring

/-- For `0 < a` and `z₀ : ℝ`, the longitudinal dipole integrand
`z ↦ (z - z₀) / (√(a ^ 2 + (z - z₀) ^ 2)) ^ 3` is Lebesgue integrable on `ℝ`. -/
theorem integrable_sub_div_sqrt_cube {a : ℝ} (ha : 0 < a) (z₀ : ℝ) :
    MeasureTheory.Integrable
      (fun z : ℝ ↦ (z - z₀) / (Real.sqrt (a ^ 2 + (z - z₀) ^ 2)) ^ 3) := by
  have hcont : Continuous (fun z : ℝ ↦ (z - z₀) / (Real.sqrt (a ^ 2 + (z - z₀) ^ 2)) ^ 3) := by
    refine Continuous.div (by fun_prop) (by fun_prop) fun z ↦ ?_
    have : 0 < a ^ 2 + (z - z₀) ^ 2 := by positivity
    exact pow_ne_zero 3 (Real.sqrt_pos.mpr this).ne'
  have hmaj : MeasureTheory.Integrable (fun z : ℝ ↦ ((z - z₀) ^ 2 + a ^ 2)⁻¹) :=
    (TauCeti.integrable_inv_sq_add_sq ha.ne').comp_sub_right z₀
  refine hmaj.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun z ↦ ?_)
  let r : ℝ := Real.sqrt (a ^ 2 + (z - z₀) ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hz_le : |z - z₀| ≤ r := Real.abs_le_sqrt (by linarith [sq_nonneg a])
  have hr_sq : r ^ 2 = a ^ 2 + (z - z₀) ^ 2 := Real.sq_sqrt (by positivity)
  rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_pos hr_pos]
  calc |z - z₀| / r ^ 3
      ≤ r / r ^ 3 := div_le_div_of_nonneg_right hz_le (pow_nonneg hr_pos.le 3)
    _ = (r ^ 2)⁻¹ := by
          field_simp [hr_pos.ne']
    _ = ((z - z₀) ^ 2 + a ^ 2)⁻¹ := by rw [hr_sq, add_comm]

/-- For `0 < a` and `z₀ : ℝ`, the Lebesgue integral of
`z ↦ (z - z₀) / (√(a ^ 2 + (z - z₀) ^ 2)) ^ 3` over `ℝ` equals `0`. -/
theorem integral_sub_div_sqrt_cube {a : ℝ} (ha : 0 < a) (z₀ : ℝ) :
    ∫ z : ℝ, (z - z₀) / (Real.sqrt (a ^ 2 + (z - z₀) ^ 2)) ^ 3 = 0 := by
  let h : ℝ → ℝ := fun z ↦ (z - z₀) / (Real.sqrt (a ^ 2 + (z - z₀) ^ 2)) ^ 3
  let H : ℝ → ℝ := fun z ↦ -(Real.sqrt (a ^ 2 + (z - z₀) ^ 2))⁻¹
  have hderiv : ∀ z : ℝ, HasDerivAt H (h z) z := by
    intro z
    have hs_pos : 0 < a ^ 2 + (z - z₀) ^ 2 := by positivity
    have hr_pos : 0 < Real.sqrt (a ^ 2 + (z - z₀) ^ 2) := Real.sqrt_pos.mpr hs_pos
    have hu : HasDerivAt (fun w : ℝ ↦ w - z₀) 1 z := (hasDerivAt_id z).sub_const z₀
    have hs : HasDerivAt (fun w : ℝ ↦ a ^ 2 + (w - z₀) ^ 2) (2 * (z - z₀)) z := by
      have h' := (hasDerivAt_pow 2 (z - z₀)).comp z hu
      simpa using h'.const_add (a ^ 2)
    have hr : HasDerivAt (fun w : ℝ ↦ Real.sqrt (a ^ 2 + (w - z₀) ^ 2))
        ((2 * (z - z₀)) / (2 * Real.sqrt (a ^ 2 + (z - z₀) ^ 2))) z :=
      hs.sqrt hs_pos.ne'
    refine (hr.inv hr_pos.ne').neg.congr_deriv ?_
    dsimp [h]
    field_simp [hr_pos.ne']
  have hbound : ∀ z : ℝ, z ≠ z₀ → ‖H z‖ ≤ |z - z₀|⁻¹ := by
    intro z hz
    have hpos : 0 < |z - z₀| := abs_pos.mpr (sub_ne_zero.mpr hz)
    have hle : |z - z₀| ≤ Real.sqrt (a ^ 2 + (z - z₀) ^ 2) :=
      Real.abs_le_sqrt (by linarith [sq_nonneg a])
    rw [Real.norm_eq_abs, abs_neg, abs_inv,
      abs_of_pos (Real.sqrt_pos.mpr (by positivity))]
    exact inv_anti₀ hpos hle
  have htop : Filter.Tendsto H Filter.atTop (nhds 0) := by
    have hinv : Filter.Tendsto (fun z : ℝ ↦ |z - z₀|⁻¹) Filter.atTop (nhds 0) := by
      have hsub : Filter.Tendsto (fun z : ℝ ↦ z - z₀) Filter.atTop Filter.atTop :=
        tendsto_id.atTop_add tendsto_const_nhds
      exact tendsto_inv_atTop_zero.comp (tendsto_abs_atTop_atTop.comp hsub)
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (Filter.Eventually.of_forall fun z ↦ norm_nonneg (H z)) ?_ hinv)
    filter_upwards [Filter.eventually_gt_atTop z₀] with z hz
    exact hbound z hz.ne'
  have hbot : Filter.Tendsto H Filter.atBot (nhds 0) := by
    have hinv : Filter.Tendsto (fun z : ℝ ↦ |z - z₀|⁻¹) Filter.atBot (nhds 0) := by
      have hsub : Filter.Tendsto (fun z : ℝ ↦ z - z₀) Filter.atBot Filter.atBot :=
        tendsto_id.atBot_add tendsto_const_nhds
      exact tendsto_inv_atTop_zero.comp (tendsto_abs_atBot_atTop.comp hsub)
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (Filter.Eventually.of_forall fun z ↦ norm_nonneg (H z)) ?_ hinv)
    filter_upwards [Filter.eventually_lt_atBot z₀] with z hz
    exact hbound z hz.ne
  rw [MeasureTheory.integral_of_hasDerivAt_of_tendsto
    hderiv (integrable_sub_div_sqrt_cube ha z₀) hbot htop, sub_self]

end Papers.arxiv_0804_4436
