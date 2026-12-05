module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianshu Luo, Yimu Guo, "A Sort of Relation
   among a Dissipative Mechanical System and Conservative Ones", arXiv:0803.2330 (v4),
   https://arxiv.org/abs/0803.2330. Original paper copyright (c) 2008 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Papers.arxiv_0803_2330.ClassicalFormulations
public import TauCeti.Geometry.Symplectic.Hamiltonian.Flow
public import TauCeti.Geometry.Symplectic.Hamiltonian.Standard

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.TietzeExtension
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Dynamics.Flow.OfLipschitz
import TauCeti.Dynamics.Flow.Variational
import TauCeti.Geometry.Symplectic.Darboux.Basis
import TauCeti.Geometry.Symplectic.SymplecticTransport

/-!
# Phase-Space Substitution of Conservative Systems for Dissipative Mechanical Systems

This module formalizes under standard Lean axioms the phase-space theory, line-integral
identities, Liouville's volume-preservation theorem, and uniqueness analysis from Section 2 and
Section 3.4 of Tianshu Luo and Yimu Guo, *A Sort of Relation Between a Dissipative Mechanical System
and Conservative Ones* (`arXiv:0803.2330v4`), building on `ClassicalFormulations` for Section 1.

## Main declarations

* `ConfigSpace`, `PhaseSpace`, `posGrad`, `momGrad`, `IsDissipativePhaseCurve`,
  `IsGlobalDissipativePhaseCurve`, `IsConservativePhaseCurve`, `IsGlobalConservativePhaseCurve`,
  `common_phaseCurve_iff_grad_eq_on_curve`, `hamiltonian_lineIntegral_eq`,
  `common_phaseCurve_energy_work_eq`: phase-space partial gradients, dissipative and conservative
  systems, gradient coincidence, and energy-work line-integral identities.
* `coordWorkPotential`, `substitutingHamiltonian`,
  `exists_substitutingHamiltonian_of_global_coordInverse`,
  `exists_substitutingHamiltonian_on_compact_of_injOn`,
  `exists_substitutingHamiltonian_on_Icc_of_injOn`,
  `exists_local_substitutingHamiltonian_of_vel_ne_zero`,
  `underdamped_oscillation_no_global_positionOnly_force`,
  `no_momentumPreserving_conservative_on_underdamped_oscillation`: local and global existence of
  substituting conservative Hamiltonians together with obstructions to global position-only
  representations and momentum-preserving global substitutions.
* `liouville_det_fderiv_hamiltonianFlow`, `liouville_volume_image_hamiltonianFlow`,
  `liouville_measurePreserving_hamiltonianFlow`: Liouville's theorem for `C²` globally Lipschitz
  Hamiltonian flows on `PhaseSpace n`.
* `two_distinct_common_phaseCurves_counterexample`,
  `not_exists_contDiff_conservative_unique_common_phaseCurve`,
  `unique_common_phaseCurve_of_eq_init`, `no_common_flow_on_nonempty_open_of_volume_ne`:
  non-uniqueness counterexamples (including an unconditional obstruction across all `C¹`
  conservative Hamiltonians) and sharp initial-state / open-region uniqueness theorems.
* `substitutingFamily`, `dampedFreeSubstitutingFamily_reproduces_orbit`,
  `dampedFreeSubstitutingFamily_accel_ne_of_asymptotic_ne`: initial-condition-indexed family of
  substituting conservative systems.

## Source correspondence

* Section 1, Eq. (9) and Section 2.1, Eqs. (10)–(17): `IsDissipativePhaseCurve`,
  `IsGlobalDissipativePhaseCurve`, `IsConservativePhaseCurve`, `IsGlobalConservativePhaseCurve`,
  `common_phaseCurve_iff_grad_eq_on_curve`, `hamiltonian_lineIntegral_eq`,
  `common_phaseCurve_energy_work_eq`.
* Section 2.1, Eqs. (18)–(24) and Proposition 1 (existence): `coordWorkPotential`,
  `substitutingHamiltonian`, `isGlobalConservativePhaseCurve_substitutingHamiltonian`,
  `exists_substitutingHamiltonian_of_global_coordInverse`,
  `exists_substitutingHamiltonian_on_compact_of_injOn`,
  `exists_substitutingHamiltonian_on_Icc_of_injOn`,
  `exists_local_substitutingHamiltonian_of_vel_ne_zero`.
* Section 2.1, Theorem 1: `liouville_det_fderiv_hamiltonianFlow`,
  `liouville_volume_image_hamiltonianFlow`, `liouville_measurePreserving_hamiltonianFlow`.
* Section 2.1, Proposition 1 (uniqueness) and Section 3.4, Figure 1:
  `two_distinct_common_phaseCurves_counterexample`,
  `not_exists_contDiff_conservative_unique_common_phaseCurve`,
  `unique_common_phaseCurve_of_eq_init`, `no_common_flow_on_nonempty_open_of_volume_ne`,
  `substitutingFamily`, `dampedFreeSubstitutingFamily_reproduces_orbit`,
  `dampedFreeSubstitutingFamily_accel_ne_of_asymptotic_ne`.

## Formalization notes

* Section 2.1, Proposition 1, second part claims global uniqueness of the shared phase curve
  because `\Omega = \{z_1, z_2\}` would violate Liouville's theorem; a two-point set has measure
  zero (`two_distinct_common_phaseCurves_counterexample`), in fact no `C¹` conservative Hamiltonian
  sharing a decaying orbit avoids also sharing the equilibrium orbit
  (`not_exists_contDiff_conservative_unique_common_phaseCurve`), and the sharp uniqueness theorems
  are `unique_common_phaseCurve_of_eq_init` and `no_common_flow_on_nonempty_open_of_volume_ne`.
-/

public section

namespace Papers.arxiv_0803_2330

open MeasureTheory Set intervalIntegral
open scoped Gradient InnerProductSpace NNReal Topology

/-! ### Phase-space carrier, partial gradients, dissipative and conservative systems -/

/-- Configuration space `ℝⁿ` with its standard Euclidean inner product. -/
abbrev ConfigSpace (n : ℕ) : Type := EuclideanSpace ℝ (Fin n)

/-- Canonical cotangent phase space `ℝⁿ × ℝⁿ` of generalized coordinates `q` and momenta `p`. -/
abbrev PhaseSpace (n : ℕ) : Type := ConfigSpace n × ConfigSpace n

/-- Partial gradient `∇_q H(q, p)` with respect to generalized coordinates `q`. -/
noncomputable def posGrad {n : ℕ} (H : PhaseSpace n → ℝ) (z : PhaseSpace n) : ConfigSpace n :=
  ∇ (fun q ↦ H (q, z.2)) z.1

/-- Partial gradient `∇_p H(q, p)` with respect to canonical momenta `p`. -/
noncomputable def momGrad {n : ℕ} (H : PhaseSpace n → ℝ) (z : PhaseSpace n) : ConfigSpace n :=
  ∇ (fun p ↦ H (z.1, p)) z.2

/-- Definitional unfolding of `posGrad`. -/
theorem posGrad_def {n : ℕ} (H : PhaseSpace n → ℝ) (z : PhaseSpace n) :
    posGrad H z = ∇ (fun q ↦ H (q, z.2)) z.1 := (rfl)

/-- Definitional unfolding of `momGrad`. -/
theorem momGrad_def {n : ℕ} (H : PhaseSpace n → ℝ) (z : PhaseSpace n) :
    momGrad H z = ∇ (fun p ↦ H (z.1, p)) z.2 := (rfl)

/-- Inner product with `posGrad H z` equals the coordinate Fréchet derivative of `H`. -/
@[simp] theorem inner_posGrad_left {n : ℕ} (H : PhaseSpace n → ℝ) (z : PhaseSpace n)
    (u : ConfigSpace n) : ⟪posGrad H z, u⟫_ℝ = fderiv ℝ (fun q ↦ H (q, z.2)) z.1 u :=
  inner_gradient_left

/-- Inner product with `momGrad H z` equals the momentum Fréchet derivative of `H`. -/
@[simp] theorem inner_momGrad_left {n : ℕ} (H : PhaseSpace n → ℝ) (z : PhaseSpace n)
    (v : ConfigSpace n) : ⟪momGrad H z, v⟫_ℝ = fderiv ℝ (fun p ↦ H (z.1, p)) z.2 v :=
  inner_gradient_left

/-- Decomposition of the Fréchet derivative of a differentiable phase-space function into its
coordinate and momentum partial gradients. -/
theorem hasFDerivAt_of_differentiableAt_phaseSpace {n : ℕ} {H : PhaseSpace n → ℝ}
    {z : PhaseSpace n} (hH : DifferentiableAt ℝ H z) :
    HasFDerivAt H ((innerSL ℝ (posGrad H z)).coprod (innerSL ℝ (momGrad H z))) z := by
  refine hH.hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
  simpa [ContinuousLinearMap.coprod_apply, innerSL_apply_apply, inner_posGrad_left,
    inner_momGrad_left] using
    TauCeti.fderiv_apply_eq_fderiv_slice_left_add_fderiv_slice_right (a := z.1) (b := z.2) hH w

/-- On `PhaseSpace n`, the canonical Hamiltonian vector field of `H` with respect to
`TauCeti.stdSymplecticForm` is `(∇_p H, -∇_q H)` wherever `H` is differentiable. -/
theorem stdSymplecticForm_hamiltonianVectorField_eq {n : ℕ} {H : PhaseSpace n → ℝ}
    {z : PhaseSpace n} (hH : DifferentiableAt ℝ H z) :
    (TauCeti.stdSymplecticForm (V := ConfigSpace n)).hamiltonianVectorField H z =
      (momGrad H z, -posGrad H z) :=
  TauCeti.stdSymplecticForm_hamiltonianVectorField (hasFDerivAt_of_differentiableAt_phaseSpace hH)

/-- Dissipative phase curve on `s` with baseline Hamiltonian `H` and damping force `F(q, q')`. -/
def IsDissipativePhaseCurve {n : ℕ} (H : PhaseSpace n → ℝ)
    (F : ConfigSpace n × ConfigSpace n → ConfigSpace n) (γ : ℝ → PhaseSpace n) (s : Set ℝ) : Prop :=
  ∀ t ∈ s, HasDerivWithinAt (fun τ ↦ (γ τ).1) (momGrad H (γ t)) s t ∧
    HasDerivWithinAt (fun τ ↦ (γ τ).2) (-posGrad H (γ t) + F ((γ t).1, momGrad H (γ t))) s t

/-- Global-time dissipative phase curve on `ℝ`. -/
def IsGlobalDissipativePhaseCurve {n : ℕ} (H : PhaseSpace n → ℝ)
    (F : ConfigSpace n × ConfigSpace n → ConfigSpace n) (γ : ℝ → PhaseSpace n) : Prop :=
  ∀ t : ℝ, HasDerivAt (fun τ ↦ (γ τ).1) (momGrad H (γ t)) t ∧
    HasDerivAt (fun τ ↦ (γ τ).2) (-posGrad H (γ t) + F ((γ t).1, momGrad H (γ t))) t

/-- Equivalence between `IsDissipativePhaseCurve` on `Set.univ` and
`IsGlobalDissipativePhaseCurve`. -/
@[simp] theorem isDissipativePhaseCurve_univ_iff {n : ℕ} (H : PhaseSpace n → ℝ)
    (F : ConfigSpace n × ConfigSpace n → ConfigSpace n) (γ : ℝ → PhaseSpace n) :
    IsDissipativePhaseCurve H F γ univ ↔ IsGlobalDissipativePhaseCurve H F γ := by
  simp [IsDissipativePhaseCurve, IsGlobalDissipativePhaseCurve]

/-- Conservative Hamiltonian phase curve on `s` with Hamiltonian `Hhat`. -/
def IsConservativePhaseCurve {n : ℕ} (Hhat : PhaseSpace n → ℝ)
    (γ : ℝ → PhaseSpace n) (s : Set ℝ) : Prop :=
  ∀ t ∈ s, HasDerivWithinAt (fun τ ↦ (γ τ).1) (momGrad Hhat (γ t)) s t ∧
    HasDerivWithinAt (fun τ ↦ (γ τ).2) (-posGrad Hhat (γ t)) s t

/-- Global-time conservative phase curve on `ℝ`. -/
def IsGlobalConservativePhaseCurve {n : ℕ} (Hhat : PhaseSpace n → ℝ)
    (γ : ℝ → PhaseSpace n) : Prop :=
  ∀ t : ℝ, HasDerivAt (fun τ ↦ (γ τ).1) (momGrad Hhat (γ t)) t ∧
    HasDerivAt (fun τ ↦ (γ τ).2) (-posGrad Hhat (γ t)) t

/-- Equivalence between `IsConservativePhaseCurve` on `Set.univ` and
`IsGlobalConservativePhaseCurve`. -/
@[simp] theorem isConservativePhaseCurve_univ_iff {n : ℕ} (Hhat : PhaseSpace n → ℝ)
    (γ : ℝ → PhaseSpace n) :
    IsConservativePhaseCurve Hhat γ univ ↔ IsGlobalConservativePhaseCurve Hhat γ := by
  simp [IsConservativePhaseCurve, IsGlobalConservativePhaseCurve]

/-- Equivalence between `IsGlobalConservativePhaseCurve` and integral curves of
`TauCeti.stdSymplecticForm.hamiltonianVectorField`. -/
theorem isGlobalConservativePhaseCurve_iff_hamiltonianVectorField {n : ℕ}
    {Hhat : PhaseSpace n → ℝ} {γ : ℝ → PhaseSpace n}
    (hHhat : ∀ t, DifferentiableAt ℝ Hhat (γ t)) :
    IsGlobalConservativePhaseCurve Hhat γ ↔
      ∀ t, HasDerivAt γ
        ((TauCeti.stdSymplecticForm (V := ConfigSpace n)).hamiltonianVectorField Hhat (γ t)) t := by
  refine ⟨fun h t ↦ ?_, fun h t ↦ ?_⟩
  · rw [stdSymplecticForm_hamiltonianVectorField_eq (hHhat t)]; exact (h t).1.prodMk (h t).2
  · have ht := h t
    rw [stdSymplecticForm_hamiltonianVectorField_eq (hHhat t)] at ht; exact ⟨ht.fst, ht.snd⟩

/-- Set-restricted equivalence between `IsConservativePhaseCurve` and integral curves of
`TauCeti.stdSymplecticForm.hamiltonianVectorField`. -/
theorem isConservativePhaseCurve_iff_hamiltonianVectorField {n : ℕ}
    {Hhat : PhaseSpace n → ℝ} {γ : ℝ → PhaseSpace n} {s : Set ℝ}
    (hHhat : ∀ t ∈ s, DifferentiableAt ℝ Hhat (γ t)) :
    IsConservativePhaseCurve Hhat γ s ↔
      ∀ t ∈ s, HasDerivWithinAt γ
        ((TauCeti.stdSymplecticForm (V := ConfigSpace n)).hamiltonianVectorField Hhat (γ t))
        s t := by
  refine ⟨fun h t ht ↦ ?_, fun h t ht ↦ ?_⟩
  · rw [stdSymplecticForm_hamiltonianVectorField_eq (hHhat t ht)]
    exact (h t ht).1.prodMk (h t ht).2
  · have hderiv := h t ht
    rw [stdSymplecticForm_hamiltonianVectorField_eq (hHhat t ht)] at hderiv
    exact ⟨hderiv.fst, hderiv.snd⟩

/-- Gradient coincidence criterion along a shared trajectory: a global phase curve `γ` of `(H, F)`
is simultaneously a conservative phase curve of `Hhat` if and only if
`∇_q Hhat = ∇_q H - F(q, q')` and `∇_p Hhat = ∇_p H` at every point along `γ`. -/
theorem common_phaseCurve_iff_grad_eq_on_curve {n : ℕ}
    {H Hhat : PhaseSpace n → ℝ} {F : ConfigSpace n × ConfigSpace n → ConfigSpace n}
    {γ : ℝ → PhaseSpace n} (hDiss : IsGlobalDissipativePhaseCurve H F γ) :
    IsGlobalConservativePhaseCurve Hhat γ ↔
      ∀ t, posGrad Hhat (γ t) = posGrad H (γ t) - F ((γ t).1, deriv (Prod.fst ∘ γ) t) ∧
        momGrad Hhat (γ t) = momGrad H (γ t) := by
  constructor
  · intro hCons t
    have hq_eq := (hCons t).1.unique (hDiss t).1
    have hp_eq := (hCons t).2.unique (hDiss t).2
    have hderiv_q : deriv (Prod.fst ∘ γ) t = momGrad H (γ t) := (hDiss t).1.deriv
    refine ⟨?_, hq_eq⟩; rw [hderiv_q, ← neg_neg (posGrad Hhat (γ t)), hp_eq]; abel
  · intro hGrad t
    have hderiv_q : deriv (Prod.fst ∘ γ) t = momGrad H (γ t) := (hDiss t).1.deriv
    obtain ⟨hq, hp⟩ := hGrad t; rw [hderiv_q] at hq
    refine ⟨hp ▸ (hDiss t).1, ?_⟩
    have hneg : -posGrad Hhat (γ t) = -posGrad H (γ t) + F ((γ t).1, momGrad H (γ t)) := by
      rw [hq]; abel
    exact hneg ▸ (hDiss t).2

/-- Set-restricted gradient coincidence criterion on any domain `s` with unique differentials. -/
theorem common_phaseCurveOn_iff_grad_eq_on_curve {n : ℕ}
    {H Hhat : PhaseSpace n → ℝ} {F : ConfigSpace n × ConfigSpace n → ConfigSpace n}
    {γ : ℝ → PhaseSpace n} {s : Set ℝ} (hs : UniqueDiffOn ℝ s)
    (hDiss : IsDissipativePhaseCurve H F γ s) :
    IsConservativePhaseCurve Hhat γ s ↔
      ∀ t ∈ s, posGrad Hhat (γ t) = posGrad H (γ t) - F ((γ t).1, derivWithin (Prod.fst ∘ γ) s t) ∧
        momGrad Hhat (γ t) = momGrad H (γ t) := by
  constructor
  · intro hCons t ht
    have hq_eq :=
      ((hCons t ht).1.derivWithin (hs t ht)).symm.trans ((hDiss t ht).1.derivWithin (hs t ht))
    have hp_eq :=
      ((hCons t ht).2.derivWithin (hs t ht)).symm.trans ((hDiss t ht).2.derivWithin (hs t ht))
    have hderiv_q : derivWithin (Prod.fst ∘ γ) s t = momGrad H (γ t) :=
      (hDiss t ht).1.derivWithin (hs t ht)
    refine ⟨?_, hq_eq⟩; rw [hderiv_q, ← neg_neg (posGrad Hhat (γ t)), hp_eq]; abel
  · intro hGrad t ht
    have hderiv_q : derivWithin (Prod.fst ∘ γ) s t = momGrad H (γ t) :=
      (hDiss t ht).1.derivWithin (hs t ht)
    obtain ⟨hq, hp⟩ := hGrad t ht; rw [hderiv_q] at hq
    refine ⟨hp ▸ (hDiss t ht).1, ?_⟩
    have hneg : -posGrad Hhat (γ t) = -posGrad H (γ t) + F ((γ t).1, momGrad H (γ t)) := by
      rw [hq]; abel
    exact hneg ▸ (hDiss t ht).2

/-! ### Line-integral expansions and mechanical energy-work identities -/

/-- Chain-rule derivative of a differentiable phase-space observable `H` along `γ`. -/
theorem hasDerivAt_phaseSpace_comp {n : ℕ} {H : PhaseSpace n → ℝ} {γ : ℝ → PhaseSpace n}
    {vq vp : ConfigSpace n} {t : ℝ} (hH : DifferentiableAt ℝ H (γ t))
    (hq : HasDerivAt (fun τ ↦ (γ τ).1) vq t) (hp : HasDerivAt (fun τ ↦ (γ τ).2) vp t) :
    HasDerivAt (fun τ ↦ H (γ τ)) (⟪posGrad H (γ t), vq⟫_ℝ + ⟪momGrad H (γ t), vp⟫_ℝ) t := by
  simpa [Function.comp_def, ContinuousLinearMap.coprod_apply, innerSL_apply_apply] using
    (hasFDerivAt_of_differentiableAt_phaseSpace hH).comp_hasDerivAt t (hq.prodMk hp)

/-- Instantaneous mechanical power identity along a dissipative phase curve:
`d/dt H(γ t) = ⟪F(q(t), q'(t)), q'(t)⟫`. -/
theorem hasDerivAt_energy_along_dissipativePhaseCurve {n : ℕ}
    {H : PhaseSpace n → ℝ} {F : ConfigSpace n × ConfigSpace n → ConfigSpace n}
    {γ : ℝ → PhaseSpace n} (hDiss : IsGlobalDissipativePhaseCurve H F γ)
    {t : ℝ} (hH : DifferentiableAt ℝ H (γ t)) :
    HasDerivAt (fun τ ↦ H (γ τ)) ⟪F ((γ t).1, momGrad H (γ t)), momGrad H (γ t)⟫_ℝ t := by
  refine (hasDerivAt_phaseSpace_comp hH (hDiss t).1 (hDiss t).2).congr_deriv ?_
  rw [inner_add_right, inner_neg_right, real_inner_comm (momGrad H (γ t)) (posGrad H (γ t)),
    real_inner_comm (momGrad H (γ t))]; ring

/-- Instantaneous energy conservation along a conservative phase curve: `d/dt Hhat(γ t) = 0`. -/
theorem hasDerivAt_energy_along_conservativePhaseCurve {n : ℕ}
    {Hhat : PhaseSpace n → ℝ} {γ : ℝ → PhaseSpace n}
    (hCons : IsGlobalConservativePhaseCurve Hhat γ) {t : ℝ}
    (hHhat : DifferentiableAt ℝ Hhat (γ t)) :
    HasDerivAt (fun τ ↦ Hhat (γ τ)) 0 t := by
  refine (hasDerivAt_phaseSpace_comp hHhat (hCons t).1 (hCons t).2).congr_deriv ?_
  rw [inner_neg_right, real_inner_comm (momGrad Hhat (γ t)) (posGrad Hhat (γ t))]; ring

/-- Conservation of a differentiable Hamiltonian `Hhat` along any global conservative phase
curve. -/
theorem conservative_hamiltonian_conserved_on_curve {n : ℕ}
    {Hhat : PhaseSpace n → ℝ} {γ : ℝ → PhaseSpace n}
    (hCons : IsGlobalConservativePhaseCurve Hhat γ)
    (hHhat : ∀ t, DifferentiableAt ℝ Hhat (γ t)) (t₀ t : ℝ) :
    Hhat (γ t) = Hhat (γ t₀) :=
  is_const_of_deriv_eq_zero
    (fun s ↦ (hasDerivAt_energy_along_conservativePhaseCurve hCons (hHhat s)).differentiableAt)
    (fun s ↦ (hasDerivAt_energy_along_conservativePhaseCurve hCons (hHhat s)).deriv) t t₀

private theorem continuous_posGrad_of_contDiff {n : ℕ} {H : PhaseSpace n → ℝ}
    (hH : ContDiff ℝ 1 H) : Continuous (posGrad H) := by
  have hf := (hH.continuous_fderiv one_ne_zero).clm_comp
    (continuous_const (y := ContinuousLinearMap.inl ℝ (ConfigSpace n) (ConfigSpace n)))
  refine ((InnerProductSpace.toDual ℝ (ConfigSpace n)).symm.continuous.comp hf).congr fun z ↦ ?_
  simp [posGrad, gradient, TauCeti.fderiv_slice_left (hH.differentiable one_ne_zero (z.1, z.2))]

private theorem continuous_momGrad_of_contDiff {n : ℕ} {H : PhaseSpace n → ℝ}
    (hH : ContDiff ℝ 1 H) : Continuous (momGrad H) := by
  have hf := (hH.continuous_fderiv one_ne_zero).clm_comp
    (continuous_const (y := ContinuousLinearMap.inr ℝ (ConfigSpace n) (ConfigSpace n)))
  refine ((InnerProductSpace.toDual ℝ (ConfigSpace n)).symm.continuous.comp hf).congr fun z ↦ ?_
  simp [momGrad, gradient, TauCeti.fderiv_slice_right (hH.differentiable one_ne_zero (z.1, z.2))]

/-- Line-integral expansion of a `C¹` phase-space Hamiltonian `H` along any `C¹` curve `γ`:
`H(γ t) = ∫_{t₀}^t (⟪∇_q H, q'⟫ + ⟪∇_p H, p'⟫) dτ + H(γ t₀)`. -/
theorem hamiltonian_lineIntegral_eq {n : ℕ} {H : PhaseSpace n → ℝ} {γ : ℝ → PhaseSpace n}
    (hH : ContDiff ℝ 1 H) (hγ : ContDiff ℝ 1 γ) (t₀ t : ℝ) :
    H (γ t) = (∫ τ in t₀..t, (⟪posGrad H (γ τ), deriv (Prod.fst ∘ γ) τ⟫_ℝ +
      ⟪momGrad H (γ τ), deriv (Prod.snd ∘ γ) τ⟫_ℝ)) + H (γ t₀) := by
  have hq : ContDiff ℝ 1 (Prod.fst ∘ γ) := contDiff_fst.comp hγ
  have hp : ContDiff ℝ 1 (Prod.snd ∘ γ) := contDiff_snd.comp hγ
  have hderiv : ∀ τ ∈ uIcc t₀ t, HasDerivAt (fun s ↦ H (γ s))
      (⟪posGrad H (γ τ), deriv (Prod.fst ∘ γ) τ⟫_ℝ +
        ⟪momGrad H (γ τ), deriv (Prod.snd ∘ γ) τ⟫_ℝ) τ := fun τ _ ↦
    hasDerivAt_phaseSpace_comp (hH.differentiable one_ne_zero (γ τ))
      ((hq.differentiable one_ne_zero τ).hasDerivAt) ((hp.differentiable one_ne_zero τ).hasDerivAt)
  have hcont : Continuous fun τ ↦
      ⟪posGrad H (γ τ), deriv (Prod.fst ∘ γ) τ⟫_ℝ +
        ⟪momGrad H (γ τ), deriv (Prod.snd ∘ γ) τ⟫_ℝ :=
    (((continuous_posGrad_of_contDiff hH).comp hγ.continuous).inner
      (hq.continuous_deriv le_rfl)).add
    (((continuous_momGrad_of_contDiff hH).comp hγ.continuous).inner
      (hp.continuous_deriv le_rfl))
  linarith [integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable t₀ t)]

/-- When `γ t₀ = 0` and `H 0 = 0`, the integration constant `const₁ = H(γ t₀)` vanishes. -/
theorem hamiltonian_lineIntegral_eq_of_init_zero {n : ℕ} {H : PhaseSpace n → ℝ}
    {γ : ℝ → PhaseSpace n} (hH : ContDiff ℝ 1 H) (hγ : ContDiff ℝ 1 γ)
    {t₀ : ℝ} (hγ₀ : γ t₀ = 0) (hH₀ : H 0 = 0) (t : ℝ) :
    H (γ t) = ∫ τ in t₀..t, (⟪posGrad H (γ τ), deriv (Prod.fst ∘ γ) τ⟫_ℝ +
      ⟪momGrad H (γ τ), deriv (Prod.snd ∘ γ) τ⟫_ℝ) := by
  rw [hamiltonian_lineIntegral_eq hH hγ t₀ t, hγ₀, hH₀, add_zero]

/-- Along a common phase curve `γ` of `(H, F)` and `Hhat`, the coordinate and momentum line
integrals of `Hhat` match those of `H - F` and `H` respectively. -/
theorem common_phaseCurve_partial_lineIntegrals_eq {n : ℕ}
    {H Hhat : PhaseSpace n → ℝ} {F : ConfigSpace n × ConfigSpace n → ConfigSpace n}
    {γ : ℝ → PhaseSpace n} (hDiss : IsGlobalDissipativePhaseCurve H F γ)
    (hCons : IsGlobalConservativePhaseCurve Hhat γ) (t₀ t : ℝ) :
    (∫ τ in t₀..t, ⟪posGrad Hhat (γ τ), deriv (Prod.fst ∘ γ) τ⟫_ℝ) =
      (∫ τ in t₀..t,
        ⟪posGrad H (γ τ) - F ((γ τ).1, deriv (Prod.fst ∘ γ) τ), deriv (Prod.fst ∘ γ) τ⟫_ℝ) ∧
    (∫ τ in t₀..t, ⟪momGrad Hhat (γ τ), deriv (Prod.snd ∘ γ) τ⟫_ℝ) =
      (∫ τ in t₀..t, ⟪momGrad H (γ τ), deriv (Prod.snd ∘ γ) τ⟫_ℝ) := by
  have hgrad := (common_phaseCurve_iff_grad_eq_on_curve hDiss).mp hCons
  exact ⟨by congr 1 with τ; rw [(hgrad τ).1], by congr 1 with τ; rw [(hgrad τ).2]⟩

/-- Line-integral expansion of a `C¹` conservative Hamiltonian `Hhat` along a `C¹` trajectory. -/
theorem conservative_hamiltonian_lineIntegral_eq {n : ℕ} {Hhat : PhaseSpace n → ℝ}
    {γ : ℝ → PhaseSpace n} (hHhat : ContDiff ℝ 1 Hhat) (hγ : ContDiff ℝ 1 γ) (t₀ t : ℝ) :
    Hhat (γ t) = (∫ τ in t₀..t, (⟪posGrad Hhat (γ τ), deriv (Prod.fst ∘ γ) τ⟫_ℝ +
      ⟪momGrad Hhat (γ τ), deriv (Prod.snd ∘ γ) τ⟫_ℝ)) + Hhat (γ t₀) :=
  hamiltonian_lineIntegral_eq hHhat hγ t₀ t

private theorem dissipativeOn_Icc_energy_sub_work_eq_init {n : ℕ}
    {H : PhaseSpace n → ℝ} {F : ConfigSpace n × ConfigSpace n → ConfigSpace n}
    {γ : ℝ → PhaseSpace n} {a b t₀ t : ℝ} (ht₀ : t₀ ∈ Icc a b) (ht : t ∈ Icc a b)
    (hH : ContDiff ℝ 1 H) (hF : Continuous F) (hDiss : IsDissipativePhaseCurve H F γ (Icc a b)) :
    H (γ t) - (∫ τ in t₀..t, ⟪F ((γ τ).1, deriv (Prod.fst ∘ γ) τ), deriv (Prod.fst ∘ γ) τ⟫_ℝ) =
      H (γ t₀) := by
  rcases eq_or_ne t t₀ with rfl | hne
  · simp
  · let u := min t₀ t; let v := max t₀ t
    have huv : u < v := min_lt_max.2 hne.symm
    have huv_sub : Icc u v ⊆ Icc a b := Icc_subset_Icc (le_min ht₀.1 ht.1) (max_le ht₀.2 ht.2)
    have hγ_cont : ContinuousOn γ (Icc u v) := fun τ hτ ↦
      ((hDiss τ (huv_sub hτ)).1.prodMk (hDiss τ (huv_sub hτ)).2).continuousWithinAt.mono huv_sub
    have hnhds : ∀ τ ∈ Ioo u v, Icc a b ∈ 𝓝 τ := fun τ hτ ↦ Icc_mem_nhds
      (lt_of_le_of_lt (le_min ht₀.1 ht.1) hτ.1) (lt_of_lt_of_le hτ.2 (max_le ht₀.2 ht.2))
    let P : ℝ → ℝ := fun τ ↦ ⟪F ((γ τ).1, momGrad H (γ τ)), momGrad H (γ τ)⟫_ℝ
    have hmom : ContinuousOn (fun τ ↦ momGrad H (γ τ)) (Icc u v) :=
      (continuous_momGrad_of_contDiff hH).comp_continuousOn hγ_cont
    have hP_cont : ContinuousOn P (Icc u v) :=
      (hF.comp_continuousOn ((continuous_fst.comp_continuousOn hγ_cont).prodMk hmom)).inner hmom
    have hderiv : ∀ τ ∈ Ioo u v, HasDerivAt (fun s ↦ H (γ s)) (P τ) τ := fun τ hτ ↦ by
      have hτ_diss := hDiss τ (huv_sub (Ioo_subset_Icc_self hτ))
      refine (hasDerivAt_phaseSpace_comp (hH.differentiable one_ne_zero (γ τ))
        (hτ_diss.1.hasDerivAt (hnhds τ hτ))
        (hτ_diss.2.hasDerivAt (hnhds τ hτ))).congr_deriv ?_
      dsimp only [P]
      rw [inner_add_right, inner_neg_right,
        real_inner_comm (momGrad H (γ τ)) (posGrad H (γ τ)), real_inner_comm (momGrad H (γ τ))]
      ring
    have hint_P : (∫ τ in u..v, P τ) = H (γ v) - H (γ u) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le huv.le
        (hH.continuous.comp_continuousOn hγ_cont) hderiv (hP_cont.intervalIntegrable_of_Icc huv.le)
    have hint_eq : (∫ τ in u..v,
        ⟪F ((γ τ).1, deriv (Prod.fst ∘ γ) τ), deriv (Prod.fst ∘ γ) τ⟫_ℝ) = ∫ τ in u..v, P τ := by
      rw [intervalIntegral.integral_of_le huv.le, intervalIntegral.integral_of_le huv.le,
        MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
      exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ by
        have hdq := ((hDiss τ (huv_sub (Ioo_subset_Icc_self hτ))).1.hasDerivAt (hnhds τ hτ)).deriv
        change deriv (Prod.fst ∘ γ) τ = momGrad H (γ τ) at hdq
        dsimp only [P]; rw [hdq]
    have hbal := hint_eq.trans hint_P
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hsymm : (∫ τ in t₀..t,
          ⟪F ((γ τ).1, deriv (Prod.fst ∘ γ) τ), deriv (Prod.fst ∘ γ) τ⟫_ℝ) =
          -(H (γ t₀) - H (γ t)) := by
        rw [intervalIntegral.integral_symm]
        simpa [u, v, min_eq_right hlt.le, max_eq_left hlt.le] using congrArg Neg.neg hbal
      linarith
    · have heq : (∫ τ in t₀..t,
          ⟪F ((γ τ).1, deriv (Prod.fst ∘ γ) τ), deriv (Prod.fst ∘ γ) τ⟫_ℝ) =
          H (γ t) - H (γ t₀) := by
        simpa [u, v, min_eq_left hgt.le, max_eq_right hgt.le] using hbal
      linarith

/-- Mechanical energy-work balance along a dissipative trajectory:
`H(γ t) - ∫_{t₀}^t ⟪F(q, q'), q'⟫ dτ = H(γ t₀)`. -/
theorem dissipative_energy_sub_work_eq_init {n : ℕ}
    {H : PhaseSpace n → ℝ} {F : ConfigSpace n × ConfigSpace n → ConfigSpace n}
    {γ : ℝ → PhaseSpace n} (hDiss : IsGlobalDissipativePhaseCurve H F γ)
    (hH : ContDiff ℝ 1 H) (hF : Continuous F) (t₀ t : ℝ) :
    H (γ t) - (∫ τ in t₀..t, ⟪F ((γ τ).1, deriv (Prod.fst ∘ γ) τ), deriv (Prod.fst ∘ γ) τ⟫_ℝ) =
      H (γ t₀) :=
  dissipativeOn_Icc_energy_sub_work_eq_init left_mem_uIcc right_mem_uIcc hH hF
    (fun τ _ ↦ ⟨(hDiss τ).1.hasDerivWithinAt, (hDiss τ).2.hasDerivWithinAt⟩)

/-- Along a common trajectory `γ` of `(H, F)` and `Hhat`,
`Hhat(γ t) = H(γ t) - ∫_{t₀}^t ⟪F(q, q'), q'⟫ dτ + (Hhat(γ t₀) - H(γ t₀))`. -/
theorem common_phaseCurve_energy_work_eq {n : ℕ}
    {H Hhat : PhaseSpace n → ℝ} {F : ConfigSpace n × ConfigSpace n → ConfigSpace n}
    {γ : ℝ → PhaseSpace n} (hDiss : IsGlobalDissipativePhaseCurve H F γ)
    (hCons : IsGlobalConservativePhaseCurve Hhat γ)
    (hH : ContDiff ℝ 1 H) (hHhat : ∀ τ, DifferentiableAt ℝ Hhat (γ τ))
    (hF : Continuous F) (t₀ t : ℝ) :
    Hhat (γ t) = H (γ t) -
      (∫ τ in t₀..t, ⟪F ((γ τ).1, deriv (Prod.fst ∘ γ) τ), deriv (Prod.fst ∘ γ) τ⟫_ℝ) +
      (Hhat (γ t₀) - H (γ t₀)) := by
  linarith [conservative_hamiltonian_conserved_on_curve hCons hHhat t₀ t,
    dissipative_energy_sub_work_eq_init hDiss hH hF t₀ t]

/-! ### Coordinate work potentials and the substituting Hamiltonian (Proposition 1, existence) -/

/-- Coordinate-wise conservative work potential `W(q) = ∑ i, ∫_{q₀_i}^{q_i} ℱ_i(u) du`. -/
noncomputable def coordWorkPotential {n : ℕ} (calF : Fin n → ℝ → ℝ) (q₀ q : ConfigSpace n) : ℝ :=
  ∑ i, ∫ u in (q₀ i)..(q i), calF i u

/-- Definitional unfolding of `coordWorkPotential`. -/
theorem coordWorkPotential_def {n : ℕ} (calF : Fin n → ℝ → ℝ) (q₀ q : ConfigSpace n) :
    coordWorkPotential calF q₀ q = ∑ i, ∫ u in (q₀ i)..(q i), calF i u := (rfl)

/-- Vanishing of `coordWorkPotential` at its basepoint `q₀`. -/
@[simp] theorem coordWorkPotential_self {n : ℕ} (calF : Fin n → ℝ → ℝ) (q₀ : ConfigSpace n) :
    coordWorkPotential calF q₀ q₀ = 0 := by simp [coordWorkPotential]

/-- Antiderivative form `W_i(q_i) = ∫_{q₀_i}^{q_i} ℱ_i(u) du + W₀_i` with offsets `W₀_i`. -/
noncomputable def coordWorkPotentialWithOffset {n : ℕ} (calF : Fin n → ℝ → ℝ)
    (W₀ : Fin n → ℝ) (q₀ q : ConfigSpace n) : ℝ :=
  ∑ i, ((∫ u in (q₀ i)..(q i), calF i u) + W₀ i)

/-- Choosing `const = -∑ i, W₀_i` cancels the initial antiderivative offsets. -/
theorem coordWorkPotentialWithOffset_add_const {n : ℕ} (calF : Fin n → ℝ → ℝ)
    (W₀ : Fin n → ℝ) (q₀ q : ConfigSpace n) :
    coordWorkPotentialWithOffset calF W₀ q₀ q + (-∑ i, W₀ i) = coordWorkPotential calF q₀ q := by
  simp [coordWorkPotentialWithOffset, coordWorkPotential, Finset.sum_add_distrib]

/-- The substituting Hamiltonian `Hhat(q, p) = H(q, p) - ∑ i, ∫_{q₀_i}^{q_i} ℱ_i(u) du`. -/
noncomputable def substitutingHamiltonian {n : ℕ} (H : PhaseSpace n → ℝ)
    (calF : Fin n → ℝ → ℝ) (q₀ : ConfigSpace n) (z : PhaseSpace n) : ℝ :=
  H z - coordWorkPotential calF q₀ z.1

/-- Definitional unfolding of `substitutingHamiltonian`. -/
theorem substitutingHamiltonian_def {n : ℕ} (H : PhaseSpace n → ℝ)
    (calF : Fin n → ℝ → ℝ) (q₀ : ConfigSpace n) (z : PhaseSpace n) :
    substitutingHamiltonian H calF q₀ z = H z - coordWorkPotential calF q₀ z.1 := (rfl)

/-- Value of `substitutingHamiltonian` at the basepoint `q₀ = z₀.1` equals `H z₀`. -/
@[simp] theorem substitutingHamiltonian_at_basepoint {n : ℕ} (H : PhaseSpace n → ℝ)
    (calF : Fin n → ℝ → ℝ) (z₀ : PhaseSpace n) :
    substitutingHamiltonian H calF z₀.1 z₀ = H z₀ := by simp [substitutingHamiltonian]

/-- Gradient of `coordWorkPotential`: when each `ℱ_i` is continuous, `W` has gradient
`(ℱ_1(q_1), …, ℱ_n(q_n))` at every `q`. -/
theorem hasGradientAt_coordWorkPotential {n : ℕ} {calF : Fin n → ℝ → ℝ}
    (hcont : ∀ i, Continuous (calF i)) (q₀ q : ConfigSpace n) :
    HasGradientAt (coordWorkPotential calF q₀) (WithLp.toLp 2 fun i ↦ calF i (q i)) q := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hterm : ∀ i : Fin n, HasFDerivAt (fun x : ConfigSpace n ↦ ∫ u in (q₀ i)..(x i), calF i u)
      ((calF i (q i)) • (EuclideanSpace.proj i : ConfigSpace n →L[ℝ] ℝ)) q := fun i ↦ by
    have hint := ((hcont i).integral_hasStrictDerivAt (q₀ i) (q i)).hasDerivAt
    have hproj : HasFDerivAt (fun x : ConfigSpace n ↦ x i)
        (EuclideanSpace.proj i : ConfigSpace n →L[ℝ] ℝ) q :=
      (EuclideanSpace.proj i : ConfigSpace n →L[ℝ] ℝ).hasFDerivAt
    convert hint.comp_hasFDerivAt q hproj using 1; ext v; simp
  have hsum : HasFDerivAt (coordWorkPotential calF q₀)
      (∑ i : Fin n, (calF i (q i)) • (EuclideanSpace.proj i : ConfigSpace n →L[ℝ] ℝ)) q :=
    (HasFDerivAt.sum (u := (Finset.univ : Finset (Fin n))) fun i _ ↦ hterm i
      ).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ by simp [coordWorkPotential])
  exact hsum.congr_fderiv (ContinuousLinearMap.ext fun v ↦ by simp [PiLp.inner_apply, mul_comm])

/-- Differentiability of `coordWorkPotential` when each coordinate force `ℱ_i` is continuous. -/
theorem differentiable_coordWorkPotential {n : ℕ} {calF : Fin n → ℝ → ℝ}
    (hcont : ∀ i, Continuous (calF i)) (q₀ : ConfigSpace n) :
    Differentiable ℝ (coordWorkPotential calF q₀) := fun q ↦
  (hasGradientAt_coordWorkPotential hcont q₀ q).differentiableAt

/-- Closed-form gradient of `coordWorkPotential` when each coordinate force `ℱ_i` is continuous. -/
@[simp] theorem gradient_coordWorkPotential {n : ℕ} {calF : Fin n → ℝ → ℝ}
    (hcont : ∀ i, Continuous (calF i)) (q₀ q : ConfigSpace n) :
    ∇ (coordWorkPotential calF q₀) q = WithLp.toLp 2 fun i ↦ calF i (q i) :=
  (hasGradientAt_coordWorkPotential hcont q₀ q).gradient

/-- Differentiability of `substitutingHamiltonian` wherever `H` is differentiable. -/
theorem differentiableAt_substitutingHamiltonian {n : ℕ} {H : PhaseSpace n → ℝ}
    {calF : Fin n → ℝ → ℝ} (hcont : ∀ i, Continuous (calF i)) (q₀ : ConfigSpace n)
    {z : PhaseSpace n} (hH : DifferentiableAt ℝ H z) :
    DifferentiableAt ℝ (substitutingHamiltonian H calF q₀) z :=
  hH.sub (((differentiable_coordWorkPotential hcont q₀) z.1).comp z differentiableAt_fst)

private theorem hasGradientAt_sub_apply {n : ℕ} {f g : ConfigSpace n → ℝ} {f' g' x : ConfigSpace n}
    (hf : HasGradientAt f f' x) (hg : HasGradientAt g g' x) :
    HasGradientAt (fun q ↦ f q - g q) (f' - g') x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_sub]; exact hf.hasFDerivAt.sub hg.hasFDerivAt

/-- Coordinate partial gradient of `substitutingHamiltonian`:
`∇_q Hhat(q, p) = ∇_q H(q, p) - ℱ(q)`. -/
theorem posGrad_substitutingHamiltonian {n : ℕ} {H : PhaseSpace n → ℝ}
    {calF : Fin n → ℝ → ℝ} (hcont : ∀ i, Continuous (calF i)) (q₀ : ConfigSpace n)
    {z : PhaseSpace n} (hH : DifferentiableAt ℝ (fun q ↦ H (q, z.2)) z.1) :
    posGrad (substitutingHamiltonian H calF q₀) z =
      posGrad H z - WithLp.toLp 2 fun i ↦ calF i (z.1 i) :=
  (hasGradientAt_sub_apply hH.hasGradientAt
    (hasGradientAt_coordWorkPotential hcont q₀ z.1)).gradient

/-- Momentum partial gradient of `substitutingHamiltonian`:
`∇_p Hhat(q, p) = ∇_p H(q, p)` because `W(q)` is independent of `p`. -/
@[simp] theorem momGrad_substitutingHamiltonian {n : ℕ} (H : PhaseSpace n → ℝ)
    (calF : Fin n → ℝ → ℝ) (q₀ : ConfigSpace n) (z : PhaseSpace n) :
    momGrad (substitutingHamiltonian H calF q₀) z = momGrad H z := by
  unfold momGrad substitutingHamiltonian; rw [gradient]
  have hsub : (fun p ↦ H (z.1, p) - coordWorkPotential calF q₀ z.1) =
      fun p ↦ H (z.1, p) + (-coordWorkPotential calF q₀ z.1) := by ext p; ring
  rw [hsub, fderiv_add_const]; rfl

/-- Work line-integral identity along a trajectory where `ℱ_i(q_i(τ)) = F_i(q(τ), q'(τ))`:
`∫_{t₀}^t ⟪F(q, q'), q'⟫ dτ = coordWorkPotential ℱ (q(t₀)) (q(t))`. -/
theorem work_lineIntegral_eq_coordWorkPotential {n : ℕ}
    {H : PhaseSpace n → ℝ} {F : ConfigSpace n × ConfigSpace n → ConfigSpace n}
    {calF : Fin n → ℝ → ℝ} {γ : ℝ → PhaseSpace n} {t₀ t : ℝ}
    (hcont : ∀ i, Continuous (calF i)) (hDiss : IsGlobalDissipativePhaseCurve H F γ)
    (hmom_cont : ContinuousOn (fun τ ↦ momGrad H (γ τ)) (uIcc t₀ t))
    (hmatch : ∀ τ ∈ uIcc t₀ t, ∀ i, calF i ((γ τ).1 i) = F ((γ τ).1, momGrad H (γ τ)) i) :
    (∫ τ in t₀..t, ⟪F ((γ τ).1, deriv (Prod.fst ∘ γ) τ), deriv (Prod.fst ∘ γ) τ⟫_ℝ) =
      coordWorkPotential calF (γ t₀).1 (γ t).1 := by
  have hderiv_q : ∀ τ, deriv (Prod.fst ∘ γ) τ = momGrad H (γ τ) := fun τ ↦ (hDiss τ).1.deriv
  have hqi : ∀ i τ, HasDerivAt (fun s : ℝ ↦ (γ s).1.ofLp i) ((momGrad H (γ τ)).ofLp i) τ :=
    fun i τ ↦ by simpa [Function.comp_def] using
      (EuclideanSpace.proj i : ConfigSpace n →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt τ (hDiss τ).1
  have hqi_cont : ∀ i, Continuous fun s : ℝ ↦ (γ s).1.ofLp i := fun i ↦
    continuous_iff_continuousAt.2 fun s ↦ (hqi i s).continuousAt
  have hf_cont : ∀ i, ContinuousOn (fun τ ↦ momGrad H (γ τ) i * calF i ((γ τ).1 i)) (uIcc t₀ t) :=
    fun i ↦ (((EuclideanSpace.proj i : ConfigSpace n →L[ℝ] ℝ).continuous.comp_continuousOn
      hmom_cont).mul ((hcont i).comp (hqi_cont i)).continuousOn)
  have hterm : ∀ i : Fin n, (∫ τ in t₀..t, momGrad H (γ τ) i * calF i ((γ τ).1 i)) =
      ∫ u in ((γ t₀).1 i)..((γ t).1 i), calF i u := fun i ↦ by
    let g : ℝ → ℝ := fun τ ↦ ∫ u in ((γ t₀).1 i)..((γ τ).1.ofLp i), calF i u
    have hg_deriv : ∀ τ ∈ uIcc t₀ t, HasDerivAt g (momGrad H (γ τ) i * calF i ((γ τ).1 i)) τ :=
      fun τ _ ↦ by
        have hint : HasDerivAt (fun u : ℝ ↦ ∫ s in ((γ t₀).1 i)..u, calF i s)
            (calF i ((γ τ).1.ofLp i)) ((γ τ).1.ofLp i) :=
          ((hcont i).integral_hasStrictDerivAt ((γ t₀).1 i) ((γ τ).1.ofLp i)).hasDerivAt
        exact (hint.comp τ (hqi i τ)).congr_deriv (mul_comm _ _)
    simpa [g] using integral_eq_sub_of_hasDerivAt hg_deriv (hf_cont i).intervalIntegrable
  calc (∫ τ in t₀..t, ⟪F ((γ τ).1, deriv (Prod.fst ∘ γ) τ), deriv (Prod.fst ∘ γ) τ⟫_ℝ)
      = ∫ τ in t₀..t, ∑ i : Fin n, momGrad H (γ τ) i * calF i ((γ τ).1 i) :=
        intervalIntegral.integral_congr fun τ hτ ↦ by
          rw [hderiv_q τ, PiLp.inner_apply]
          exact Finset.sum_congr rfl fun i _ ↦ by simp [hmatch τ hτ i]
    _ = ∑ i : Fin n, ∫ τ in t₀..t, momGrad H (γ τ) i * calF i ((γ τ).1 i) :=
        intervalIntegral.integral_finsetSum fun i _ ↦ (hf_cont i).intervalIntegrable
    _ = coordWorkPotential calF (γ t₀).1 (γ t).1 := Finset.sum_congr rfl fun i _ ↦ hterm i

/-- When continuous coordinate forces `ℱ_i(q_i)` agree with `F_i(q, q')` along a dissipative
phase curve `γ` on `s`, `γ` is a conservative phase curve of `substitutingHamiltonian H ℱ q₀`. -/
theorem isConservativePhaseCurve_substitutingHamiltonian {n : ℕ}
    {H : PhaseSpace n → ℝ} {F : ConfigSpace n × ConfigSpace n → ConfigSpace n}
    {calF : Fin n → ℝ → ℝ} {γ : ℝ → PhaseSpace n} {s : Set ℝ}
    (hcont : ∀ i, Continuous (calF i)) (q₀ : ConfigSpace n)
    (hH : ∀ t ∈ s, DifferentiableAt ℝ H (γ t)) (hDiss : IsDissipativePhaseCurve H F γ s)
    (hmatch : ∀ t ∈ s, ∀ i, calF i ((γ t).1 i) = F ((γ t).1, momGrad H (γ t)) i) :
    IsConservativePhaseCurve (substitutingHamiltonian H calF q₀) γ s := fun t ht ↦ by
  have hHslice : DifferentiableAt ℝ (fun q ↦ H (q, (γ t).2)) (γ t).1 :=
    (hH t ht).comp (γ t).1 (differentiableAt_id.prodMk (differentiableAt_const _))
  have hvec : (WithLp.toLp 2 fun i ↦ calF i ((γ t).1 i)) = F ((γ t).1, momGrad H (γ t)) := by
    ext i; exact hmatch t ht i
  refine ⟨by simpa [momGrad_substitutingHamiltonian] using (hDiss t ht).1, ?_⟩
  rw [posGrad_substitutingHamiltonian hcont q₀ hHslice, hvec]
  exact (show -(posGrad H (γ t) - F ((γ t).1, momGrad H (γ t))) =
    -posGrad H (γ t) + F ((γ t).1, momGrad H (γ t)) by abel) ▸ (hDiss t ht).2

/-- Global-time conservative trajectory theorem for `substitutingHamiltonian`. -/
theorem isGlobalConservativePhaseCurve_substitutingHamiltonian {n : ℕ}
    {H : PhaseSpace n → ℝ} {F : ConfigSpace n × ConfigSpace n → ConfigSpace n}
    {calF : Fin n → ℝ → ℝ} {γ : ℝ → PhaseSpace n}
    (hcont : ∀ i, Continuous (calF i)) (q₀ : ConfigSpace n) (hH : ∀ t, DifferentiableAt ℝ H (γ t))
    (hDiss : IsGlobalDissipativePhaseCurve H F γ)
    (hmatch : ∀ t i, calF i ((γ t).1 i) = F ((γ t).1, momGrad H (γ t)) i) :
    IsGlobalConservativePhaseCurve (substitutingHamiltonian H calF q₀) γ ∧
      ∀ t₀ t, substitutingHamiltonian H calF q₀ (γ t) =
        H (γ t₀) - coordWorkPotential calF q₀ (γ t₀).1 := by
  have hCons := (isConservativePhaseCurve_univ_iff _ _).1
    (isConservativePhaseCurve_substitutingHamiltonian hcont q₀ (fun t _ ↦ hH t)
      ((isDissipativePhaseCurve_univ_iff H F γ).2 hDiss) (fun t _ i ↦ hmatch t i))
  refine ⟨hCons, fun t₀ t ↦ ?_⟩
  rw [conservative_hamiltonian_conserved_on_curve hCons
    (fun s ↦ differentiableAt_substitutingHamiltonian hcont q₀ (hH s)) t₀ t]; rfl

/-- Global existence of a substituting conservative Hamiltonian when each coordinate `t ↦ q_i(t)`
along `γ` admits a continuous global left inverse `t_inv i : ℝ → ℝ`. -/
theorem exists_substitutingHamiltonian_of_global_coordInverse {n : ℕ}
    {H : PhaseSpace n → ℝ} {F : ConfigSpace n × ConfigSpace n → ConfigSpace n}
    {γ : ℝ → PhaseSpace n} (hH : ContDiff ℝ 1 H) (hF : Continuous F)
    (hDiss : IsGlobalDissipativePhaseCurve H F γ)
    {t_inv : Fin n → ℝ → ℝ} (ht_cont : ∀ i, Continuous (t_inv i))
    (ht_left : ∀ t i, t_inv i ((γ t).1 i) = t) (t₀ : ℝ) :
    ∃ calF : Fin n → ℝ → ℝ, (∀ i, Continuous (calF i)) ∧
      Differentiable ℝ (substitutingHamiltonian H calF (γ t₀).1) ∧
      IsGlobalConservativePhaseCurve (substitutingHamiltonian H calF (γ t₀).1) γ ∧
      (∀ t, substitutingHamiltonian H calF (γ t₀).1 (γ t) = H (γ t₀)) ∧
      (∀ t, substitutingHamiltonian H calF (γ t₀).1 (γ t) = H (γ t) -
        ∫ τ in t₀..t, ⟪F ((γ τ).1, deriv (Prod.fst ∘ γ) τ), deriv (Prod.fst ∘ γ) τ⟫_ℝ) := by
  have hγ_cont : Continuous γ :=
    continuous_iff_continuousAt.2 fun τ ↦ ((hDiss τ).1.prodMk (hDiss τ).2).continuousAt
  have hforce_cont : Continuous fun τ ↦ F ((γ τ).1, momGrad H (γ τ)) :=
    hF.comp ((continuous_fst.comp hγ_cont).prodMk
      ((continuous_momGrad_of_contDiff hH).comp hγ_cont))
  let calF : Fin n → ℝ → ℝ := fun i u ↦ F ((γ (t_inv i u)).1, momGrad H (γ (t_inv i u))) i
  have hcalF_cont : ∀ i, Continuous (calF i) := fun i ↦
    (EuclideanSpace.proj i : ConfigSpace n →L[ℝ] ℝ).continuous.comp (hforce_cont.comp (ht_cont i))
  obtain ⟨hCons, hval⟩ := isGlobalConservativePhaseCurve_substitutingHamiltonian hcalF_cont
    (γ t₀).1 (fun t ↦ hH.differentiable one_ne_zero (γ t)) hDiss
    (fun t i ↦ by simp [calF, ht_left t i])
  refine ⟨calF, hcalF_cont,
    fun z ↦ differentiableAt_substitutingHamiltonian hcalF_cont (γ t₀).1
      (hH.differentiable one_ne_zero z),
    hCons, fun t ↦ by simpa using hval t₀ t, fun t ↦ ?_⟩
  rw [hval t₀ t, coordWorkPotential_self, sub_zero,
    ← dissipative_energy_sub_work_eq_init hDiss hH hF t₀ t]

/-- Existence of a globally differentiable substituting conservative Hamiltonian on any compact
time domain `K` on which each coordinate `t ↦ q_i(t)` is injective. -/
theorem exists_substitutingHamiltonian_on_compact_of_injOn {n : ℕ}
    {H : PhaseSpace n → ℝ} {F : ConfigSpace n × ConfigSpace n → ConfigSpace n}
    {γ : ℝ → PhaseSpace n} {K : Set ℝ} (hK : IsCompact K)
    (hH : ContDiff ℝ 1 H) (hF : Continuous F) (hDiss : IsDissipativePhaseCurve H F γ K)
    (hinj : ∀ i, InjOn (fun t ↦ (γ t).1 i) K) (q₀ : ConfigSpace n) :
    ∃ calF : Fin n → ℝ → ℝ, (∀ i, Continuous (calF i)) ∧
      Differentiable ℝ (substitutingHamiltonian H calF q₀) ∧
      IsConservativePhaseCurve (substitutingHamiltonian H calF q₀) γ K := by
  have hγ_cont : ContinuousOn γ K := fun t ht ↦
    ((hDiss t ht).1.prodMk (hDiss t ht).2).continuousWithinAt
  have hforce_cont : ContinuousOn (fun t ↦ F ((γ t).1, momGrad H (γ t))) K :=
    hF.comp_continuousOn ((continuous_fst.comp_continuousOn hγ_cont).prodMk
      ((continuous_momGrad_of_contDiff hH).comp_continuousOn hγ_cont))
  have hex : ∀ i : Fin n, ∃ g : C(ℝ, ℝ),
      ∀ t ∈ K, g ((γ t).1 i) = F ((γ t).1, momGrad H (γ t)) i := fun i ↦ by
    let qi : ℝ → ℝ := fun t ↦ (γ t).1 i
    have hqi_cont : ContinuousOn qi K :=
      ((EuclideanSpace.proj i : ConfigSpace n →L[ℝ] ℝ).continuous.comp
        continuous_fst).comp_continuousOn hγ_cont
    have _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
    let e0 : K ≃ (qi '' K) := (hinj i).bijOn_image.equiv
    have he0_cont : Continuous e0 :=
      Continuous.subtype_mk (hqi_cont.comp_continuous continuous_subtype_val Subtype.prop) _
    let e : K ≃ₜ (qi '' K) := he0_cont.homeoOfEquivCompactToT2
    let f_img : C(qi '' K, ℝ) :=
      ⟨fun y ↦ F ((γ (e.symm y)).1, momGrad H (γ (e.symm y))) i,
        (((EuclideanSpace.proj i : ConfigSpace n →L[ℝ] ℝ).continuous.comp_continuousOn
          hforce_cont).comp_continuous (continuous_subtype_val.comp e.symm.continuous)
          fun y ↦ (e.symm y).2)⟩
    obtain ⟨g, hg⟩ := f_img.exists_restrict_eq (hK.image_of_continuousOn hqi_cont).isClosed
    refine ⟨g, fun t ht ↦ ?_⟩
    have hmem : qi t ∈ qi '' K := ⟨t, ht, rfl⟩
    have heq_sub : e.symm ⟨qi t, hmem⟩ = ⟨t, ht⟩ := e.symm_apply_eq.mpr rfl
    have hfval : f_img ⟨qi t, hmem⟩ = F ((γ t).1, momGrad H (γ t)) i := by
      change (F ((γ (e.symm ⟨qi t, hmem⟩)).1, momGrad H (γ (e.symm ⟨qi t, hmem⟩)))).ofLp i = _
      rw [congrArg Subtype.val heq_sub]
    exact (congrArg (fun φ : C(qi '' K, ℝ) ↦ φ ⟨qi t, hmem⟩) hg).trans hfval
  choose g hg using hex
  exact ⟨fun i ↦ g i, fun i ↦ (g i).continuous,
    fun z ↦ differentiableAt_substitutingHamiltonian (fun i ↦ (g i).continuous) q₀
      (hH.differentiable one_ne_zero z),
    isConservativePhaseCurve_substitutingHamiltonian (fun i ↦ (g i).continuous) q₀
      (fun t _ ↦ hH.differentiable one_ne_zero (γ t)) hDiss (fun t ht i ↦ hg i t ht)⟩

private theorem conservativeOn_Icc_hamiltonian_conserved {n : ℕ}
    {Hhat : PhaseSpace n → ℝ} {γ : ℝ → PhaseSpace n} {a b t₀ t : ℝ}
    (ht₀ : t₀ ∈ Icc a b) (ht : t ∈ Icc a b) (hHhat : Differentiable ℝ Hhat)
    (hCons : IsConservativePhaseCurve Hhat γ (Icc a b)) :
    Hhat (γ t) = Hhat (γ t₀) := by
  rcases eq_or_ne t t₀ with rfl | hne
  · rfl
  · let u := min t₀ t; let v := max t₀ t
    have huv : u < v := min_lt_max.2 hne.symm
    have huv_sub : Icc u v ⊆ Icc a b := Icc_subset_Icc (le_min ht₀.1 ht.1) (max_le ht₀.2 ht.2)
    have hγ_cont : ContinuousOn γ (Icc u v) := fun τ hτ ↦
      ((hCons τ (huv_sub hτ)).1.prodMk (hCons τ (huv_sub hτ)).2).continuousWithinAt.mono huv_sub
    have hderiv : ∀ τ ∈ Ioo u v, HasDerivAt (fun s ↦ Hhat (γ s)) 0 τ := fun τ hτ ↦ by
      have hnhds : Icc a b ∈ 𝓝 τ := Icc_mem_nhds
        (lt_of_le_of_lt (le_min ht₀.1 ht.1) hτ.1) (lt_of_lt_of_le hτ.2 (max_le ht₀.2 ht.2))
      have hτ_cons := hCons τ (huv_sub (Ioo_subset_Icc_self hτ))
      refine (hasDerivAt_phaseSpace_comp (hHhat (γ τ)) (hτ_cons.1.hasDerivAt hnhds)
        (hτ_cons.2.hasDerivAt hnhds)).congr_deriv ?_
      rw [inner_neg_right, real_inner_comm (momGrad Hhat (γ τ)) (posGrad Hhat (γ τ))]; ring
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le huv.le
      (hHhat.continuous.comp_continuousOn hγ_cont) hderiv intervalIntegrable_const
    rw [intervalIntegral.integral_zero] at hint
    dsimp only [Function.comp_def] at hint
    have heq : Hhat (γ u) = Hhat (γ v) := (sub_eq_zero.mp hint.symm).symm
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · simpa [u, v, min_eq_right hlt.le, max_eq_left hlt.le] using heq
    · simpa [u, v, min_eq_left hgt.le, max_eq_right hgt.le] using heq.symm

/-- Existence of a globally differentiable substituting conservative Hamiltonian on a compact
interval `Icc a b` (`t₀ ∈ Icc a b`) on which each coordinate `t ↦ q_i(t)` is injective, together
with equality between `Hhat(γ t)`, the initial energy `H(γ t₀)`, and the mechanical energy-work
difference `H(γ t) - ∫_{t₀}^t ⟪F, q'⟫`. -/
theorem exists_substitutingHamiltonian_on_Icc_of_injOn {n : ℕ}
    {H : PhaseSpace n → ℝ} {F : ConfigSpace n × ConfigSpace n → ConfigSpace n}
    {γ : ℝ → PhaseSpace n} {a b t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b)
    (hH : ContDiff ℝ 1 H) (hF : Continuous F) (hDiss : IsDissipativePhaseCurve H F γ (Icc a b))
    (hinj : ∀ i, InjOn (fun t ↦ (γ t).1 i) (Icc a b)) :
    ∃ calF : Fin n → ℝ → ℝ, (∀ i, Continuous (calF i)) ∧
      Differentiable ℝ (substitutingHamiltonian H calF (γ t₀).1) ∧
      IsConservativePhaseCurve (substitutingHamiltonian H calF (γ t₀).1) γ (Icc a b) ∧
      (∀ t ∈ Icc a b, substitutingHamiltonian H calF (γ t₀).1 (γ t) = H (γ t₀)) ∧
      (∀ t ∈ Icc a b, substitutingHamiltonian H calF (γ t₀).1 (γ t) = H (γ t) -
        ∫ τ in t₀..t, ⟪F ((γ τ).1, deriv (Prod.fst ∘ γ) τ), deriv (Prod.fst ∘ γ) τ⟫_ℝ) := by
  obtain ⟨calF, hcalF_cont, hHhat_diff, hCons⟩ :=
    exists_substitutingHamiltonian_on_compact_of_injOn isCompact_Icc hH hF hDiss hinj (γ t₀).1
  refine ⟨calF, hcalF_cont, hHhat_diff, hCons, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · simpa using conservativeOn_Icc_hamiltonian_conserved ht₀ ht hHhat_diff hCons
  · have hcons_val := conservativeOn_Icc_hamiltonian_conserved ht₀ ht hHhat_diff hCons
    have hdiss_val := dissipativeOn_Icc_energy_sub_work_eq_init ht₀ ht hH hF hDiss
    simp only [substitutingHamiltonian_at_basepoint] at hcons_val; linarith

/-- Local existence of a substituting conservative Hamiltonian around any time `t₀` at which all
coordinate velocities `q'_i(t₀) = ∇_p H(γ t₀)_i` are nonzero, reproducing the dissipative
trajectory on `[t₀ - δ, t₀ + δ]` with Hamiltonian value equal to `H(γ t₀)` and to the
energy-work balance `H(γ t) - ∫_{t₀}^t ⟪F, q'⟫`. -/
theorem exists_local_substitutingHamiltonian_of_vel_ne_zero {n : ℕ}
    {H : PhaseSpace n → ℝ} {F : ConfigSpace n × ConfigSpace n → ConfigSpace n}
    {γ : ℝ → PhaseSpace n} (hH : ContDiff ℝ 1 H) (hF : Continuous F)
    (hγ : ContDiff ℝ 1 γ) (hDiss : IsGlobalDissipativePhaseCurve H F γ)
    {t₀ : ℝ} (hvel : ∀ i, momGrad H (γ t₀) i ≠ 0) :
    ∃ δ > 0, ∃ calF : Fin n → ℝ → ℝ, (∀ i, Continuous (calF i)) ∧
      Differentiable ℝ (substitutingHamiltonian H calF (γ t₀).1) ∧
      IsConservativePhaseCurve (substitutingHamiltonian H calF (γ t₀).1) γ
        (Icc (t₀ - δ) (t₀ + δ)) ∧
      (∀ t ∈ Icc (t₀ - δ) (t₀ + δ),
        substitutingHamiltonian H calF (γ t₀).1 (γ t) = H (γ t₀)) ∧
      (∀ t ∈ Icc (t₀ - δ) (t₀ + δ),
        substitutingHamiltonian H calF (γ t₀).1 (γ t) = H (γ t) -
          ∫ τ in t₀..t, ⟪F ((γ τ).1, deriv (Prod.fst ∘ γ) τ), deriv (Prod.fst ∘ γ) τ⟫_ℝ) := by
  have hex_open : ∀ i : Fin n, ∃ U : Set ℝ, IsOpen U ∧ t₀ ∈ U ∧ InjOn (fun t ↦ (γ t).1 i) U :=
    fun i ↦ by
      have hqi_cd : ContDiff ℝ 1 (fun t ↦ (γ t).1 i) :=
        (EuclideanSpace.proj i : ConfigSpace n →L[ℝ] ℝ).contDiff.comp (contDiff_fst.comp hγ)
      have hqi_deriv : HasDerivAt (fun t ↦ (γ t).1 i) (momGrad H (γ t₀) i) t₀ := by
        simpa [Function.comp_def] using (EuclideanSpace.proj i : ConfigSpace n →L[ℝ] ℝ
          ).hasFDerivAt.comp_hasDerivAt t₀ (hDiss t₀).1
      have hstrict := (hqi_cd.contDiffAt.hasStrictDerivAt hqi_deriv
        one_ne_zero).hasStrictFDerivAt_equiv (hvel i)
      let R := hstrict.toOpenPartialHomeomorph (fun t ↦ (γ t).1 i)
      exact ⟨R.source, R.open_source, hstrict.mem_toOpenPartialHomeomorph_source,
        hstrict.toOpenPartialHomeomorph_coe ▸ R.injOn⟩
  choose U hU_open ht₀_U hU_inj using hex_open
  obtain ⟨r, hr_pos, hr_sub⟩ :=
    Metric.isOpen_iff.mp (isOpen_iInter_of_finite hU_open) t₀ (mem_iInter.2 ht₀_U)
  refine ⟨r / 2, half_pos hr_pos, ?_⟩
  have hIcc_sub : ∀ i, Icc (t₀ - r / 2) (t₀ + r / 2) ⊆ U i := fun i t ht ↦ by
    refine mem_iInter.mp (hr_sub ?_) i; rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  exact exists_substitutingHamiltonian_on_Icc_of_injOn
    ⟨by linarith, by linarith⟩ hH hF
    (fun t _ ↦ ⟨(hDiss t).1.hasDerivWithinAt, (hDiss t).2.hasDerivWithinAt⟩)
    (fun i ↦ (hU_inj i).mono (hIcc_sub i))

/-- An underdamped harmonic oscillator trajectory `x(t) = exp(-η t) sin(ω₁ t)` (`0 < η < ω`)
crosses `x = 0` at `t = 0` and `t = π / ω₁` with nonzero velocities of opposite sign, so no single
global position-only force `ℱ(x)` can match `F(x, x') = -2 η x'` on all of `ℝ`. -/
theorem underdamped_oscillation_no_global_positionOnly_force {η ω : ℝ}
    (hη : 0 < η) (hω : η < ω) :
    let ω₁ := rajeevFreq η ω
    let x : ℝ → ℝ := fun t ↦ Real.exp (-η * t) * Real.sin (ω₁ * t)
    let v : ℝ → ℝ := fun t ↦ Real.exp (-η * t) * (-η * Real.sin (ω₁ * t) + ω₁ * Real.cos (ω₁ * t))
    let a : ℝ → ℝ := fun t ↦
      Real.exp (-η * t) * ((η ^ 2 - ω₁ ^ 2) * Real.sin (ω₁ * t) - 2 * η * ω₁ * Real.cos (ω₁ * t))
    (∀ t, HasDerivAt x (v t) t) ∧ (∀ t, HasDerivAt v (a t) t) ∧
      (∀ t, a t + 2 * η * v t + ω ^ 2 * x t = 0) ∧
      ¬ ∃ calF : ℝ → ℝ, ∀ t : ℝ, calF (x t) = -2 * η * v t := by
  dsimp only; set ω₁ := rajeevFreq η ω
  have hω₁_pos : 0 < ω₁ := rajeevFreq_pos hη.le hω
  have hsq : ω₁ ^ 2 = ω ^ 2 - η ^ 2 := rajeevFreq_sq hη.le hω.le
  have hexp : ∀ t, HasDerivAt (fun τ ↦ Real.exp (-η * τ)) (-η * Real.exp (-η * t)) t := fun t ↦ by
    simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-η)).exp
  have hsin : ∀ t, HasDerivAt (fun τ ↦ Real.sin (ω₁ * τ)) (ω₁ * Real.cos (ω₁ * t)) t := fun t ↦ by
    simpa [mul_comm] using ((hasDerivAt_id t).const_mul ω₁).sin
  have hcos : ∀ t, HasDerivAt (fun τ ↦ Real.cos (ω₁ * τ)) (-ω₁ * Real.sin (ω₁ * t)) t := fun t ↦ by
    simpa [mul_comm] using ((hasDerivAt_id t).const_mul ω₁).cos
  refine ⟨fun t ↦ ((hexp t).mul (hsin t)).congr_deriv (by ring), fun t ↦ ?_,
    fun t ↦ by linear_combination (Real.exp (-η * t) * Real.sin (ω₁ * t)) * (-hsq), ?_⟩
  · have hsum : HasDerivAt (fun τ ↦ -η * Real.sin (ω₁ * τ) + ω₁ * Real.cos (ω₁ * τ))
        (-η * (ω₁ * Real.cos (ω₁ * t)) + ω₁ * (-ω₁ * Real.sin (ω₁ * t))) t :=
      (((hsin t).const_mul (-η)).add ((hcos t).const_mul ω₁)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)
    exact ((hexp t).mul hsum).congr_deriv (by ring)
  · rintro ⟨calF, hcalF⟩
    have h0 := hcalF 0; have hT := hcalF (Real.pi / ω₁)
    simp only [mul_zero, Real.exp_zero, Real.sin_zero, Real.cos_zero, one_mul, mul_one,
      zero_add] at h0
    rw [mul_div_cancel₀ Real.pi hω₁_pos.ne', Real.sin_pi, Real.cos_pi, mul_zero] at hT
    have heq := h0.symm.trans hT
    have hlt1 : -2 * η * ω₁ < 0 := by nlinarith
    have hgt2 : 0 < -2 * η * (Real.exp (-η * (Real.pi / ω₁)) * (-η * 0 + ω₁ * -1)) := by
      have hprod : -2 * η * (Real.exp (-η * (Real.pi / ω₁)) * (-η * 0 + ω₁ * -1)) =
          2 * η * ω₁ * Real.exp (-η * (Real.pi / ω₁)) := by ring
      rw [hprod]; positivity
    linarith

/-- Standard basis vector `e₀` of `ConfigSpace 1 = EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def stdUnitConfig1D : ConfigSpace 1 := EuclideanSpace.single 0 1

private theorem hasGradientAt_half_norm_sq {n : ℕ} (v : ConfigSpace n) :
    HasGradientAt (fun x : ConfigSpace n ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) v v := by
  rw [hasGradientAt_iff_hasFDerivAt]
  exact (((hasFDerivAt_id v).norm_sq).const_mul (1 / 2 : ℝ)).congr_fderiv
    (ContinuousLinearMap.ext fun _ ↦ by
      simp [InnerProductSpace.toDual_apply_apply, innerSL_apply_apply])

private theorem hasGradientAt_const_config {n : ℕ} (c : ℝ) (x : ConfigSpace n) :
    HasGradientAt (fun _ : ConfigSpace n ↦ c) 0 x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_zero]; exact hasFDerivAt_const c x

/-- For the underdamped harmonic oscillator `(H, F)` with `H(q, p) = (1 / 2) ‖p‖² + (ω² / 2) ‖q‖²`
and `F(q, v) = -2 η v` (`0 < η < ω`), the oscillating trajectory `γ` is a global dissipative
phase curve, yet no globally differentiable conservative Hamiltonian `Hhat` preserving the
canonical momentum relation `∇_p Hhat = ∇_p H` can admit `γ` as a conservative phase curve. -/
theorem no_momentumPreserving_conservative_on_underdamped_oscillation {η ω : ℝ}
    (hη : 0 < η) (hω : η < ω) :
    let ω₁ := rajeevFreq η ω
    let H : PhaseSpace 1 → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖z.2‖ ^ 2 + (ω ^ 2 / 2 : ℝ) * ‖z.1‖ ^ 2
    let F : ConfigSpace 1 × ConfigSpace 1 → ConfigSpace 1 := fun qv ↦ (-2 * η) • qv.2
    let x : ℝ → ℝ := fun t ↦ Real.exp (-η * t) * Real.sin (ω₁ * t)
    let v : ℝ → ℝ := fun t ↦
      Real.exp (-η * t) * (-η * Real.sin (ω₁ * t) + ω₁ * Real.cos (ω₁ * t))
    let γ : ℝ → PhaseSpace 1 := fun t ↦ (x t • stdUnitConfig1D, v t • stdUnitConfig1D)
    IsGlobalDissipativePhaseCurve H F γ ∧
      ¬ ∃ Hhat : PhaseSpace 1 → ℝ, Differentiable ℝ Hhat ∧
        (∀ z, momGrad Hhat z = momGrad H z) ∧ IsGlobalConservativePhaseCurve Hhat γ := by
  dsimp only
  set ω₁ := rajeevFreq η ω
  set H : PhaseSpace 1 → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖z.2‖ ^ 2 + (ω ^ 2 / 2 : ℝ) * ‖z.1‖ ^ 2
  set F : ConfigSpace 1 × ConfigSpace 1 → ConfigSpace 1 := fun qv ↦ (-2 * η) • qv.2
  set x : ℝ → ℝ := fun t ↦ Real.exp (-η * t) * Real.sin (ω₁ * t)
  set v : ℝ → ℝ := fun t ↦
    Real.exp (-η * t) * (-η * Real.sin (ω₁ * t) + ω₁ * Real.cos (ω₁ * t))
  set γ : ℝ → PhaseSpace 1 := fun t ↦ (x t • stdUnitConfig1D, v t • stdUnitConfig1D)
  have hω₁_pos : 0 < ω₁ := rajeevFreq_pos hη.le hω
  have hpos_grad : ∀ z : PhaseSpace 1, posGrad H z = (ω ^ 2) • z.1 := fun z ↦ by
    have hgrad_q : HasGradientAt (fun q : ConfigSpace 1 ↦
        (1 / 2 : ℝ) * ‖z.2‖ ^ 2 + (ω ^ 2 / 2 : ℝ) * ‖q‖ ^ 2) (ω ^ 2 • z.1) z.1 := by
      rw [hasGradientAt_iff_hasFDerivAt]
      exact ((((hasFDerivAt_id z.1).norm_sq).const_mul (ω ^ 2 / 2 : ℝ)).const_add _).congr_fderiv
        (ContinuousLinearMap.ext fun u ↦ by
          simp [InnerProductSpace.toDual_apply_apply, innerSL_apply_apply]; ring)
    exact hgrad_q.gradient
  have hmom_grad : ∀ z : PhaseSpace 1, momGrad H z = z.2 := fun z ↦
    (hasGradientAt_iff_hasFDerivAt.2
      ((hasGradientAt_half_norm_sq z.2).hasFDerivAt.add_const
        ((ω ^ 2 / 2 : ℝ) * ‖z.1‖ ^ 2))).gradient
  obtain ⟨hx, hv, hosc, _⟩ := underdamped_oscillation_no_global_positionOnly_force hη hω
  have hDiss : IsGlobalDissipativePhaseCurve H F γ := fun t ↦
    ⟨by rw [hmom_grad]; exact ((hx t).smul_const stdUnitConfig1D).congr_deriv (by dsimp [v]),
      by have hvec : ((-ω ^ 2 * x t + (-2 * η) * v t) • stdUnitConfig1D) =
            -posGrad H (γ t) + F ((γ t).1, momGrad H (γ t)) := by
          simp only [γ, F, hpos_grad, hmom_grad, smul_smul, add_smul]; module
         rw [← hvec]
         exact ((hv t).smul_const stdUnitConfig1D).congr_deriv
           (congrArg (· • stdUnitConfig1D) (by linarith [hosc t]))⟩
  refine ⟨hDiss, ?_⟩
  rintro ⟨Hhat, hHhat, hmom_eq, hCons⟩
  let g : ConfigSpace 1 → ℝ := fun p ↦ Hhat (0, p) - (1 / 2 : ℝ) * ‖p‖ ^ 2
  have hg_diff : Differentiable ℝ g :=
    (hHhat.comp ((differentiable_const (0 : ConfigSpace 1)).prodMk differentiable_id)).sub
      fun p ↦ (hasGradientAt_half_norm_sq p).differentiableAt
  have hg_fderiv : ∀ p : ConfigSpace 1, fderiv ℝ g p = 0 := fun p ↦ by
    have hslice : HasGradientAt (fun p' : ConfigSpace 1 ↦ Hhat ((0 : ConfigSpace 1), p'))
        (momGrad Hhat (0, p)) p :=
      ((hHhat ((0 : ConfigSpace 1), p)).comp p
        ((differentiableAt_const (0 : ConfigSpace 1)).prodMk differentiableAt_id)).hasGradientAt
    rw [(hmom_eq (0, p)).trans (hmom_grad (0, p)), hasGradientAt_iff_hasFDerivAt] at hslice
    exact ((hslice.sub (hasGradientAt_half_norm_sq p).hasFDerivAt).congr_fderiv (by simp)).fderiv
  have hg_const : ∀ p : ConfigSpace 1, Hhat (0, p) = Hhat (0, 0) + (1 / 2 : ℝ) * ‖p‖ ^ 2 :=
    fun p ↦ by
      have h0 : g p = g 0 := is_const_of_fderiv_eq_zero hg_diff hg_fderiv p 0
      dsimp only [g] at h0; simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, mul_zero, sub_zero] at h0; linarith
  have hconserved := conservative_hamiltonian_conserved_on_curve hCons
    (fun t ↦ hHhat (γ t)) 0 (Real.pi / ω₁)
  have hx0 : (γ 0).1 = 0 := by simp [γ, x]
  have hxT : (γ (Real.pi / ω₁)).1 = 0 := by simp [γ, x, mul_div_cancel₀ Real.pi hω₁_pos.ne']
  have hnorm_sq_eq : ‖(γ (Real.pi / ω₁)).2‖ ^ 2 = ‖(γ 0).2‖ ^ 2 := by
    have h0_eq : Hhat (γ 0) = Hhat (0, 0) + (1 / 2 : ℝ) * ‖(γ 0).2‖ ^ 2 := by
      rw [← hg_const (γ 0).2, ← hx0]
    have hT_eq : Hhat (γ (Real.pi / ω₁)) = Hhat (0, 0) + (1 / 2 : ℝ) * ‖(γ (Real.pi / ω₁)).2‖ ^ 2 :=
      by rw [← hg_const (γ (Real.pi / ω₁)).2, ← hxT]
    linarith
  have hunit_norm : ‖stdUnitConfig1D‖ = 1 := by simp [stdUnitConfig1D]
  have hn0 : ‖(γ 0).2‖ ^ 2 = ω₁ ^ 2 := by
    simp only [γ, v, mul_zero, Real.exp_zero, Real.sin_zero, Real.cos_zero, neg_mul,
      neg_zero, zero_add, one_mul, mul_one, norm_smul, hunit_norm, Real.norm_eq_abs, sq_abs]
  have hnT : ‖(γ (Real.pi / ω₁)).2‖ ^ 2 = (ω₁ * Real.exp (-η * (Real.pi / ω₁))) ^ 2 := by
    simp only [γ, v, mul_div_cancel₀ Real.pi hω₁_pos.ne', Real.sin_pi, Real.cos_pi, mul_zero,
      zero_add, norm_smul, hunit_norm, Real.norm_eq_abs, mul_one]
    rw [sq_abs]; ring
  rw [hnT, hn0] at hnorm_sq_eq
  have hexp_lt : Real.exp (-η * (Real.pi / ω₁)) < 1 :=
    Real.exp_lt_one_iff.2 (mul_neg_of_neg_of_pos (neg_lt_zero.2 hη) (div_pos Real.pi_pos hω₁_pos))
  have hexp_pos : 0 < Real.exp (-η * (Real.pi / ω₁)) := Real.exp_pos _
  have hlt : (ω₁ * Real.exp (-η * (Real.pi / ω₁))) ^ 2 < ω₁ ^ 2 := by
    rw [mul_pow]; exact mul_lt_of_lt_one_right (sq_pos_of_pos hω₁_pos) (by nlinarith)
  linarith

/-! ### Liouville's theorem on canonical phase space -/

/-- Every time-`t` map of the Hamiltonian flow of a `C²` globally Lipschitz Hamiltonian on
`PhaseSpace n` has Jacobian determinant `1` at every point. -/
theorem liouville_det_fderiv_hamiltonianFlow {n : ℕ} {Hhat : PhaseSpace n → ℝ} {K : ℝ≥0}
    (hLip : LipschitzWith K
      ((TauCeti.stdSymplecticForm (V := ConfigSpace n)).hamiltonianVectorField Hhat))
    (hH : ContDiff ℝ 2 Hhat) (t : ℝ) (z : PhaseSpace n) :
    LinearMap.det
      (fderiv ℝ ((TauCeti.stdSymplecticForm (V := ConfigSpace n)).hamiltonianFlow Hhat hLip t) z :
        PhaseSpace n →ₗ[ℝ] PhaseSpace n) = 1 := by
  set ω₀ := TauCeti.stdSymplecticForm (V := ConfigSpace n); set ϕ := ω₀.hamiltonianFlow Hhat hLip
  have hdiff : ∀ s : ℝ, Differentiable ℝ (ϕ s) := fun s ↦
    (ω₀.contDiff_hamiltonianFlow_apply Hhat 0 hLip (by simpa using hH) s).differentiable one_ne_zero
  have ht := hdiff t z; have hs := hdiff (-t) (ϕ t z)
  let e : PhaseSpace n ≃ₗ[ℝ] PhaseSpace n := LinearEquiv.ofLinearMap
    (fderiv ℝ (ϕ t) z).toLinearMap (fderiv ℝ (ϕ (-t)) (ϕ t z)).toLinearMap
    (LinearMap.ext fun v ↦ ContinuousLinearMap.ext_iff.mp (Flow.fderiv_comp_neg hs ht) v)
    (LinearMap.ext fun v ↦ ContinuousLinearMap.ext_iff.mp (Flow.fderiv_neg_comp hs ht) v)
  have hsymp : ω₀.IsSymplectomorphism ω₀ e := by
    rw [TauCeti.SymplecticForm.isSymplectomorphism_iff]
    exact fun u v ↦ ω₀.apply_fderiv_hamiltonianFlow Hhat hLip hH t z u v
  exact hsymp.det_eq_one

/-- **Liouville's theorem (image volume form).** Every time-`t` map `g_t` of the Hamiltonian flow
of a `C²` globally Lipschitz Hamiltonian preserves Lebesgue phase volume:
`volume (g_t '' D) = volume D`. -/
theorem liouville_volume_image_hamiltonianFlow {n : ℕ} {Hhat : PhaseSpace n → ℝ} {K : ℝ≥0}
    (hLip : LipschitzWith K
      ((TauCeti.stdSymplecticForm (V := ConfigSpace n)).hamiltonianVectorField Hhat))
    (hH : ContDiff ℝ 2 Hhat) (t : ℝ) {D : Set (PhaseSpace n)} (hD : MeasurableSet D) :
    volume (((TauCeti.stdSymplecticForm (V := ConfigSpace n)).hamiltonianFlow Hhat hLip t) '' D) =
      volume D := by
  let _ : Measure.IsAddHaarMeasure (volume : Measure (PhaseSpace n)) :=
    Measure.prod.instIsAddHaarMeasure _ _
  set ω₀ := TauCeti.stdSymplecticForm (V := ConfigSpace n); set ϕ := ω₀.hamiltonianFlow Hhat hLip
  have hdiff : Differentiable ℝ (ϕ t) :=
    (ω₀.contDiff_hamiltonianFlow_apply Hhat 0 hLip (by simpa using hH) t).differentiable one_ne_zero
  have hinj : Function.Injective (ϕ t) := fun x y hxy ↦ by
    simpa [ϕ.map_neg_apply_map] using congrArg (ϕ (-t)) hxy
  rw [← MeasureTheory.lintegral_abs_det_fderiv_eq_addHaar_image volume hD
    (fun z _ ↦ (hdiff z).hasFDerivAt.hasFDerivWithinAt) hinj.injOn]
  have hdet1 : ∀ z : PhaseSpace n, ENNReal.ofReal |(fderiv ℝ (ϕ t) z).det| = 1 := fun z ↦ by
    change ENNReal.ofReal |LinearMap.det (fderiv ℝ (ϕ t) z : PhaseSpace n →ₗ[ℝ] PhaseSpace n)| = 1
    rw [liouville_det_fderiv_hamiltonianFlow hLip hH t z]; simp
  simp [hdet1]

/-- **Liouville's theorem (`MeasurePreserving` form).** Every time-`t` map of the Hamiltonian flow
of a `C²` globally Lipschitz Hamiltonian on `PhaseSpace n` preserves `volume`. -/
theorem liouville_measurePreserving_hamiltonianFlow {n : ℕ} {Hhat : PhaseSpace n → ℝ} {K : ℝ≥0}
    (hLip : LipschitzWith K
      ((TauCeti.stdSymplecticForm (V := ConfigSpace n)).hamiltonianVectorField Hhat))
    (hH : ContDiff ℝ 2 Hhat) (t : ℝ) :
    MeasurePreserving
      ((TauCeti.stdSymplecticForm (V := ConfigSpace n)).hamiltonianFlow Hhat hLip t)
      volume volume := by
  set ϕ := (TauCeti.stdSymplecticForm (V := ConfigSpace n)).hamiltonianFlow Hhat hLip
  have hmeas : Measurable (ϕ t) := (ϕ.continuous continuous_const continuous_id).measurable
  refine ⟨hmeas, Measure.ext fun D hD ↦ ?_⟩
  rw [Measure.map_apply hmeas hD]
  have hpre : ϕ t ⁻¹' D = ϕ (-t) '' D := Set.ext fun x ↦
    ⟨fun hx ↦ ⟨ϕ t x, hx, ϕ.map_neg_apply_map t x⟩,
      by rintro ⟨y, hy, rfl⟩; simpa [ϕ.map_apply_map_neg] using hy⟩
  rw [hpre]; exact liouville_volume_image_hamiltonianFlow hLip hH (-t) hD

/-! ### Uniqueness analysis of Proposition 1: counterexample and sharp repaired theorems -/

/-- Free-particle kinetic Hamiltonian `H(q, p) = (1 / 2) ‖p‖²` on `PhaseSpace 1`. -/
noncomputable def freeKineticHamiltonian1D (z : PhaseSpace 1) : ℝ := (1 / 2) * ‖z.2‖ ^ 2

/-- Unit linear damping force `F(q, v) = -v` (`c = 1` in `x'' + c x' = 0`) on `ConfigSpace 1`. -/
def unitDampingForce1D (qv : ConfigSpace 1 × ConfigSpace 1) : ConfigSpace 1 := -qv.2

/-- Substituting conservative Hamiltonian `Hhat(q, p) = (1 / 2) ‖p‖² - (1 / 2) ‖q‖²` on
`PhaseSpace 1` corresponding to asymptotic position `A₁ = 0`. -/
noncomputable def invertedOscillatorHamiltonian1D (z : PhaseSpace 1) : ℝ :=
  (1 / 2) * ‖z.2‖ ^ 2 - (1 / 2) * ‖z.1‖ ^ 2

/-- `invertedOscillatorHamiltonian1D` equals `substitutingHamiltonian` applied to
`freeKineticHamiltonian1D` and conservative force `ℱ(u) = u` at basepoint `0`. -/
theorem invertedOscillatorHamiltonian1D_eq_substitutingHamiltonian :
    invertedOscillatorHamiltonian1D =
      substitutingHamiltonian freeKineticHamiltonian1D (fun _ u ↦ u) 0 := by
  ext z
  simp only [invertedOscillatorHamiltonian1D, substitutingHamiltonian, freeKineticHamiltonian1D,
    coordWorkPotential, Fin.sum_univ_one, PiLp.zero_apply, integral_id, zero_pow two_ne_zero,
    sub_zero]
  rw [show ‖z.1‖ ^ 2 = (z.1 0) ^ 2 by rw [EuclideanSpace.norm_sq_eq]; simp]; ring

/-- Coordinate partial gradient of `freeKineticHamiltonian1D` vanishes identically. -/
@[simp] theorem posGrad_freeKineticHamiltonian1D (z : PhaseSpace 1) :
    posGrad freeKineticHamiltonian1D z = 0 :=
  (hasGradientAt_const_config ((1 / 2 : ℝ) * ‖z.2‖ ^ 2) z.1).gradient

/-- Momentum partial gradient of `freeKineticHamiltonian1D` equals canonical momentum `p`. -/
@[simp] theorem momGrad_freeKineticHamiltonian1D (z : PhaseSpace 1) :
    momGrad freeKineticHamiltonian1D z = z.2 := (hasGradientAt_half_norm_sq z.2).gradient

/-- Coordinate partial gradient of `invertedOscillatorHamiltonian1D` equals `-q`. -/
@[simp] theorem posGrad_invertedOscillatorHamiltonian1D (z : PhaseSpace 1) :
    posGrad invertedOscillatorHamiltonian1D z = -z.1 := by
  unfold posGrad invertedOscillatorHamiltonian1D
  simpa using (hasGradientAt_sub_apply (hasGradientAt_const_config ((1 / 2 : ℝ) * ‖z.2‖ ^ 2) z.1)
    (hasGradientAt_half_norm_sq z.1)).gradient

/-- Momentum partial gradient of `invertedOscillatorHamiltonian1D` equals `p`. -/
@[simp] theorem momGrad_invertedOscillatorHamiltonian1D (z : PhaseSpace 1) :
    momGrad invertedOscillatorHamiltonian1D z = z.2 := by
  unfold momGrad invertedOscillatorHamiltonian1D
  simpa using (hasGradientAt_sub_apply (hasGradientAt_half_norm_sq z.2)
    (hasGradientAt_const_config ((1 / 2 : ℝ) * ‖z.1‖ ^ 2) z.2)).gradient

/-- Linear phase-space flow `φ_t(q, p) = (q + (1 - e^{-t}) p, e^{-t} p)` of the strictly
dissipative system `(freeKineticHamiltonian1D, unitDampingForce1D)`. -/
noncomputable def unitDampedLinearFlow (t : ℝ) : PhaseSpace 1 →ₗ[ℝ] PhaseSpace 1 where
  toFun z := (z.1 + (1 - Real.exp (-t)) • z.2, Real.exp (-t) • z.2)
  map_add' x y := by ext i <;> first | (simp; done) | (simp; ring)
  map_smul' r x := by ext i <;> first | (simp; done) | (simp; ring)

/-- Every orbit `t ↦ unitDampedLinearFlow t z₀` solves the dissipative phase-space equations of
`(freeKineticHamiltonian1D, unitDampingForce1D)` with initial state `z₀`. -/
theorem isGlobalDissipativePhaseCurve_unitDampedLinearFlow (z₀ : PhaseSpace 1) :
    unitDampedLinearFlow 0 z₀ = z₀ ∧
      IsGlobalDissipativePhaseCurve freeKineticHamiltonian1D unitDampingForce1D
        (fun t ↦ unitDampedLinearFlow t z₀) := by
  refine ⟨by ext i <;> simp [unitDampedLinearFlow], fun t ↦ ?_⟩
  have hexp : HasDerivAt (fun τ : ℝ ↦ Real.exp (-τ)) (-Real.exp (-t)) t := by
    simpa using (hasDerivAt_id t).neg.exp
  have h1mexp : HasDerivAt (fun τ : ℝ ↦ 1 - Real.exp (-τ)) (Real.exp (-t)) t :=
    ((hasDerivAt_const t (1 : ℝ)).sub hexp).congr_deriv (by ring)
  exact ⟨by simpa [unitDampedLinearFlow] using h1mexp.smul_const z₀.2,
    by simpa [unitDampedLinearFlow, unitDampingForce1D] using
      (hexp.smul_const z₀.2).congr_deriv (neg_smul _ _)⟩

/-- The Jacobian determinant of `unitDampedLinearFlow t` is `exp(-t)`. -/
theorem det_unitDampedLinearFlow (t : ℝ) :
    LinearMap.det (unitDampedLinearFlow t) = Real.exp (-t) := by
  let bq := (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis
  let b2 : Module.Basis (Fin 2) ℝ (PhaseSpace 1) :=
    (bq.prod bq).reindex (finSumFinEquiv (m := 1) (n := 1))
  rw [← LinearMap.det_toMatrix b2, Matrix.det_fin_two]
  have hb0 : b2 0 = (stdUnitConfig1D, 0) := by
    simp only [b2, Module.Basis.reindex_apply,
      show (finSumFinEquiv (m := 1) (n := 1)).symm 0 = Sum.inl 0 by decide]
    ext i <;> fin_cases i <;> simp [bq, stdUnitConfig1D]
  have hb1 : b2 1 = (0, stdUnitConfig1D) := by
    simp only [b2, Module.Basis.reindex_apply,
      show (finSumFinEquiv (m := 1) (n := 1)).symm 1 = Sum.inr 0 by decide]
    ext i <;> fin_cases i <;> simp [bq, stdUnitConfig1D]
  have hact0 : unitDampedLinearFlow t (b2 0) = b2 0 := by
    rw [hb0]; ext i <;> simp [unitDampedLinearFlow]
  have hact1 : unitDampedLinearFlow t (b2 1) =
      (1 - Real.exp (-t)) • b2 0 + Real.exp (-t) • b2 1 := by
    rw [hb0, hb1]; ext i <;> simp [unitDampedLinearFlow]
  rw [show LinearMap.toMatrix b2 b2 (unitDampedLinearFlow t) 0 0 = 1 by
      simp [LinearMap.toMatrix_apply, hact0],
    show LinearMap.toMatrix b2 b2 (unitDampedLinearFlow t) 1 0 = 0 by
      simp [LinearMap.toMatrix_apply, hact0],
    show LinearMap.toMatrix b2 b2 (unitDampedLinearFlow t) 1 1 = Real.exp (-t) by
      simp [LinearMap.toMatrix_apply, hact1]]; ring

/-- Exact exponential contraction of Lebesgue phase-space volume under `unitDampedLinearFlow`:
`volume (unitDampedLinearFlow t '' D) = exp(-t) * volume D`. -/
theorem volume_image_unitDampedLinearFlow (t : ℝ) (D : Set (PhaseSpace 1)) :
    volume (unitDampedLinearFlow t '' D) = ENNReal.ofReal (Real.exp (-t)) * volume D := by
  let _ : Measure.IsAddHaarMeasure (volume : Measure (PhaseSpace 1)) :=
    Measure.prod.instIsAddHaarMeasure _ _
  rw [Measure.addHaar_image_linearMap, det_unitDampedLinearFlow, abs_of_pos (Real.exp_pos (-t))]

/-- Strict phase-volume contraction under `unitDampedLinearFlow t` (`t > 0`) for every nonempty
bounded open subset of `PhaseSpace 1`. -/
theorem volume_image_unitDampedLinearFlow_lt {t : ℝ} (ht : 0 < t)
    {D : Set (PhaseSpace 1)} (hOpen : IsOpen D) (hBdd : Bornology.IsBounded D)
    (hNe : D.Nonempty) : volume (unitDampedLinearFlow t '' D) < volume D := by
  let _ : Measure.IsAddHaarMeasure (volume : Measure (PhaseSpace 1)) :=
    Measure.prod.instIsAddHaarMeasure _ _
  rw [volume_image_unitDampedLinearFlow, mul_comm]
  have hexp_lt : ENNReal.ofReal (Real.exp (-t)) < 1 := ENNReal.ofReal_one ▸
    (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).2 (Real.exp_lt_one_iff.2 (by linarith))
  simpa using
    ENNReal.mul_lt_mul_right (hOpen.measure_pos volume hNe).ne' hBdd.measure_lt_top.ne hexp_lt

/-- Smoothness and global `1`-Lipschitz property of the Hamiltonian vector field of
`invertedOscillatorHamiltonian1D`. -/
theorem contDiff_and_lipschitz_invertedOscillatorHamiltonian1D :
    ContDiff ℝ 2 invertedOscillatorHamiltonian1D ∧
      LipschitzWith 1 ((TauCeti.stdSymplecticForm (V := ConfigSpace 1)).hamiltonianVectorField
        invertedOscillatorHamiltonian1D) := by
  have hcd : ContDiff ℝ 2 invertedOscillatorHamiltonian1D := by
    have hp0 := (EuclideanSpace.proj 0 : ConfigSpace 1 →L[ℝ] ℝ).contDiff.comp
      (contDiff_snd (n := 2) (E := ConfigSpace 1) (F := ConfigSpace 1))
    have hq0 := (EuclideanSpace.proj 0 : ConfigSpace 1 →L[ℝ] ℝ).contDiff.comp
      (contDiff_fst (n := 2) (E := ConfigSpace 1) (F := ConfigSpace 1))
    have heq : invertedOscillatorHamiltonian1D = fun z : PhaseSpace 1 ↦
        (1 / 2 : ℝ) * (z.2 0) ^ 2 - (1 / 2 : ℝ) * (z.1 0) ^ 2 := by
      ext z; simp [invertedOscillatorHamiltonian1D, EuclideanSpace.norm_sq_eq]
    exact heq ▸ (contDiff_const.mul (hp0.pow 2)).sub (contDiff_const.mul (hq0.pow 2))
  refine ⟨hcd, ?_⟩
  have hvf : (TauCeti.stdSymplecticForm (V := ConfigSpace 1)).hamiltonianVectorField
      invertedOscillatorHamiltonian1D = fun z ↦ (z.2, z.1) := by
    ext z : 1
    rw [stdSymplecticForm_hamiltonianVectorField_eq (hcd.differentiable (by norm_num) z)]; simp
  rw [hvf]; exact LipschitzWith.of_dist_le_mul fun x y ↦ by simp [Prod.dist_eq, max_comm]

/-- **Counterexample to global uniqueness of a shared phase curve.**
For `(freeKineticHamiltonian1D, unitDampingForce1D)` and its `C²`, `1`-Lipschitz volume-preserving
substituting Hamiltonian `invertedOscillatorHamiltonian1D`, `γ₁(t) = (e^{-t} e₀, -e^{-t} e₀)` and
`γ₂(t) = (-e^{-t} e₀, e^{-t} e₀)` are non-equilibrium trajectories of **both** systems with
disjoint orbit images and a zero-volume two-point cross-section. -/
theorem two_distinct_common_phaseCurves_counterexample :
    let γ₁ : ℝ → PhaseSpace 1 := fun t ↦
      (Real.exp (-t) • stdUnitConfig1D, (-Real.exp (-t)) • stdUnitConfig1D)
    let γ₂ : ℝ → PhaseSpace 1 := fun t ↦
      ((-Real.exp (-t)) • stdUnitConfig1D, Real.exp (-t) • stdUnitConfig1D)
    IsGlobalDissipativePhaseCurve freeKineticHamiltonian1D unitDampingForce1D γ₁ ∧
      IsGlobalConservativePhaseCurve invertedOscillatorHamiltonian1D γ₁ ∧
      IsGlobalDissipativePhaseCurve freeKineticHamiltonian1D unitDampingForce1D γ₂ ∧
      IsGlobalConservativePhaseCurve invertedOscillatorHamiltonian1D γ₂ ∧
      (∀ t, deriv γ₁ t ≠ 0 ∧ deriv γ₂ t ≠ 0) ∧ Disjoint (range γ₁) (range γ₂) ∧
      (∀ t s, volume ({γ₁ t, γ₂ t} : Set (PhaseSpace 1)) = 0 ∧
        volume (unitDampedLinearFlow s '' ({γ₁ t, γ₂ t} : Set (PhaseSpace 1))) = 0) := by
  dsimp only
  let _ : Measure.IsAddHaarMeasure (volume : Measure (PhaseSpace 1)) :=
    Measure.prod.instIsAddHaarMeasure _ _
  have hexp : ∀ t : ℝ, HasDerivAt (fun τ ↦ Real.exp (-τ)) (-Real.exp (-t)) t := fun t ↦ by
    simpa using (hasDerivAt_id t).neg.exp
  have hneg_exp : ∀ t : ℝ, HasDerivAt (fun τ ↦ -Real.exp (-τ)) (Real.exp (-t)) t := fun t ↦
    ((hexp t).neg).congr_deriv (neg_neg _)
  refine ⟨fun t ↦ ⟨by simpa using (hexp t).smul_const stdUnitConfig1D,
      by simpa [unitDampingForce1D] using (hneg_exp t).smul_const stdUnitConfig1D⟩,
    fun t ↦ ⟨by simpa using (hexp t).smul_const stdUnitConfig1D,
      by simpa using (hneg_exp t).smul_const stdUnitConfig1D⟩,
    fun t ↦ ⟨by simpa using (hneg_exp t).smul_const stdUnitConfig1D,
      by simpa [unitDampingForce1D, neg_smul] using (hexp t).smul_const stdUnitConfig1D⟩,
    fun t ↦ ⟨by simpa using (hneg_exp t).smul_const stdUnitConfig1D,
      by simpa [neg_smul] using (hexp t).smul_const stdUnitConfig1D⟩,
    fun t ↦ ⟨?_, ?_⟩, ?_, fun t s ↦ ?_⟩
  · rw [(((hexp t).smul_const stdUnitConfig1D).prodMk
      ((hneg_exp t).smul_const stdUnitConfig1D)).deriv]
    intro h0; have hsnd := congrArg (fun z : PhaseSpace 1 ↦ z.2 0) h0
    simp [stdUnitConfig1D, Real.exp_ne_zero] at hsnd
  · rw [(((hneg_exp t).smul_const stdUnitConfig1D).prodMk
      ((hexp t).smul_const stdUnitConfig1D)).deriv]
    intro h0; have hfst := congrArg (fun z : PhaseSpace 1 ↦ z.1 0) h0
    simp [stdUnitConfig1D, Real.exp_ne_zero] at hfst
  · rw [Set.disjoint_left]; rintro z ⟨t₁, rfl⟩ ⟨t₂, heq⟩
    have hfst := congrArg (fun w : PhaseSpace 1 ↦ w.1 0) heq
    simp only [PiLp.smul_apply, stdUnitConfig1D, PiLp.single_apply, ↓reduceIte,
      smul_eq_mul, mul_one] at hfst
    linarith [Real.exp_pos (-t₁), Real.exp_pos (-t₂)]
  · have hvol0 : volume ({(Real.exp (-t) • stdUnitConfig1D, (-Real.exp (-t)) • stdUnitConfig1D),
        ((-Real.exp (-t)) • stdUnitConfig1D, Real.exp (-t) • stdUnitConfig1D)} :
        Set (PhaseSpace 1)) = 0 := ((Set.finite_singleton _).insert _).measure_zero volume
    exact ⟨hvol0, by rw [volume_image_unitDampedLinearFlow, hvol0, mul_zero]⟩

/-- **Unconditional `C¹` obstruction to global uniqueness of the shared phase curve.**
For `(freeKineticHamiltonian1D, unitDampingForce1D)` and its non-equilibrium decaying orbit
`γ₁(t) = (e^{-t} e₀, -e^{-t} e₀)`, **every** `C¹` conservative Hamiltonian `Hhat` that admits
`γ₁` as a conservative phase curve must satisfy `∇_q Hhat 0 = 0` and `∇_p Hhat 0 = 0`, and
therefore also shares the disjoint equilibrium curve `γ₀(t) = 0` with the dissipative system. -/
theorem not_exists_contDiff_conservative_unique_common_phaseCurve :
    let γ₁ : ℝ → PhaseSpace 1 := fun t ↦
      (Real.exp (-t) • stdUnitConfig1D, (-Real.exp (-t)) • stdUnitConfig1D)
    let γ₀ : ℝ → PhaseSpace 1 := fun _ ↦ 0
    IsGlobalDissipativePhaseCurve freeKineticHamiltonian1D unitDampingForce1D γ₁ ∧
      Disjoint (range γ₁) (range γ₀) ∧
      ∀ Hhat : PhaseSpace 1 → ℝ, ContDiff ℝ 1 Hhat →
        IsGlobalConservativePhaseCurve Hhat γ₁ →
          IsGlobalDissipativePhaseCurve freeKineticHamiltonian1D unitDampingForce1D γ₀ ∧
            IsGlobalConservativePhaseCurve Hhat γ₀ := by
  dsimp only
  let γ₁ : ℝ → PhaseSpace 1 := fun t ↦
    (Real.exp (-t) • stdUnitConfig1D, (-Real.exp (-t)) • stdUnitConfig1D)
  have hexp : ∀ t : ℝ, HasDerivAt (fun τ ↦ Real.exp (-τ)) (-Real.exp (-t)) t := fun t ↦ by
    simpa using (hasDerivAt_id t).neg.exp
  have hneg_exp : ∀ t : ℝ, HasDerivAt (fun τ ↦ -Real.exp (-τ)) (Real.exp (-t)) t := fun t ↦
    ((hexp t).neg).congr_deriv (neg_neg _)
  refine ⟨fun t ↦ ⟨by simpa using (hexp t).smul_const stdUnitConfig1D,
      by simpa [unitDampingForce1D] using (hneg_exp t).smul_const stdUnitConfig1D⟩, ?_,
    fun Hhat hHhat hCons₁ ↦ ?_⟩
  · rw [Set.disjoint_left]; rintro z ⟨t, rfl⟩ ⟨_, heq⟩
    have hfst := congrArg (fun w : PhaseSpace 1 ↦ w.1 0) heq.symm
    simp [stdUnitConfig1D, Real.exp_ne_zero] at hfst
  · have hExp_lim : Filter.Tendsto (fun t : ℝ ↦ Real.exp (-t)) Filter.atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp Filter.tendsto_neg_atTop_atBot
    have hγ₁_lim : Filter.Tendsto γ₁ Filter.atTop (𝓝 0) :=
      (by simpa using hExp_lim.smul_const stdUnitConfig1D :
        Filter.Tendsto (fun t ↦ Real.exp (-t) • stdUnitConfig1D) Filter.atTop (𝓝 0)).prodMk_nhds
        (by simpa using hExp_lim.neg.smul_const stdUnitConfig1D)
    have hzero_lim : Filter.Tendsto (fun t : ℝ ↦ (-Real.exp (-t)) • stdUnitConfig1D)
        Filter.atTop (𝓝 (0 : ConfigSpace 1)) := by
      simpa using hExp_lim.neg.smul_const stdUnitConfig1D
    have hmom_lim : Filter.Tendsto (fun t : ℝ ↦ (-Real.exp (-t)) • stdUnitConfig1D)
        Filter.atTop (𝓝 (momGrad Hhat 0)) :=
      ((continuous_momGrad_of_contDiff hHhat).continuousAt.tendsto.comp hγ₁_lim).congr fun t ↦
        (hCons₁ t).1.unique ((hexp t).smul_const stdUnitConfig1D)
    have hpos_lim : Filter.Tendsto (fun t : ℝ ↦ (-Real.exp (-t)) • stdUnitConfig1D)
        Filter.atTop (𝓝 (posGrad Hhat 0)) :=
      ((continuous_posGrad_of_contDiff hHhat).continuousAt.tendsto.comp hγ₁_lim).congr fun t ↦ by
        have hneg := (hCons₁ t).2.unique ((hneg_exp t).smul_const stdUnitConfig1D)
        change posGrad Hhat (γ₁ t) = _
        rw [← neg_neg (posGrad Hhat (γ₁ t)), hneg, neg_smul]
    have hmom0 : momGrad Hhat 0 = 0 := tendsto_nhds_unique hmom_lim hzero_lim
    have hpos0 : posGrad Hhat 0 = 0 := tendsto_nhds_unique hpos_lim hzero_lim
    exact ⟨fun t ↦ ⟨by simpa using hasDerivAt_const t (0 : ConfigSpace 1),
        by simpa [unitDampingForce1D] using hasDerivAt_const t (0 : ConfigSpace 1)⟩,
      fun t ↦ ⟨by simpa [hmom0] using hasDerivAt_const t (0 : ConfigSpace 1),
        by simpa [hpos0] using hasDerivAt_const t (0 : ConfigSpace 1)⟩⟩

/-- **Sharp uniqueness for a prescribed initial state.** Any differentiable Hamiltonian `Hhat` on
`PhaseSpace n` whose Hamiltonian vector field is globally Lipschitz admits at most one global
conservative phase curve passing through a given state `z₀` at time `t₀`. -/
theorem unique_common_phaseCurve_of_eq_init {n : ℕ} {Hhat : PhaseSpace n → ℝ} {K : ℝ≥0}
    (hHhat : ∀ z, DifferentiableAt ℝ Hhat z)
    (hLip : LipschitzWith K
      ((TauCeti.stdSymplecticForm (V := ConfigSpace n)).hamiltonianVectorField Hhat))
    {γ₁ γ₂ : ℝ → PhaseSpace n} (hCons₁ : IsGlobalConservativePhaseCurve Hhat γ₁)
    (hCons₂ : IsGlobalConservativePhaseCurve Hhat γ₂) {t₀ : ℝ} (hinit : γ₁ t₀ = γ₂ t₀) :
    γ₁ = γ₂ := by
  set v := (TauCeti.stdSymplecticForm (V := ConfigSpace n)).hamiltonianVectorField Hhat
  have hv₁ := (isGlobalConservativePhaseCurve_iff_hamiltonianVectorField
    (fun t ↦ hHhat (γ₁ t))).mp hCons₁
  have hv₂ := (isGlobalConservativePhaseCurve_iff_hamiltonianVectorField
    (fun t ↦ hHhat (γ₂ t))).mp hCons₂
  have htr : ∀ τ : ℝ, HasDerivAt (fun s : ℝ ↦ s + t₀) 1 τ := fun τ ↦
    ((hasDerivAt_id τ).add_const t₀).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
  funext t
  have heq₁ := TauCeti.eq_flowOfLipschitz hLip (γ := fun s ↦ γ₁ (s + t₀))
    (fun τ ↦ ((hv₁ (τ + t₀)).scomp τ (htr τ)).congr_deriv (one_smul ℝ _)) (t - t₀)
  have heq₂ := TauCeti.eq_flowOfLipschitz hLip (γ := fun s ↦ γ₂ (s + t₀))
    (fun τ ↦ ((hv₂ (τ + t₀)).scomp τ (htr τ)).congr_deriv (one_smul ℝ _)) (t - t₀)
  simp only [sub_add_cancel, zero_add] at heq₁ heq₂; rw [heq₁, hinit, ← heq₂]

/-- **Sharp Liouville obstruction to sharing an open phase-flow region.** If `φ_t` alters Lebesgue
phase volume on every nonempty bounded open subset of a nonempty open region `U ⊆ PhaseSpace n`,
then `φ_t` cannot agree on `U` with the time-`t` Hamiltonian flow of any `C²` globally Lipschitz
conservative Hamiltonian `Hhat`. -/
theorem no_common_flow_on_nonempty_open_of_volume_ne {n : ℕ} {Hhat : PhaseSpace n → ℝ} {K : ℝ≥0}
    (hLip : LipschitzWith K
      ((TauCeti.stdSymplecticForm (V := ConfigSpace n)).hamiltonianVectorField Hhat))
    (hH : ContDiff ℝ 2 Hhat) {φ_t : PhaseSpace n → PhaseSpace n} {t : ℝ}
    {U : Set (PhaseSpace n)} (hU_open : IsOpen U) (hU_ne : U.Nonempty)
    (hvol : ∀ U₀ ⊆ U, IsOpen U₀ → Bornology.IsBounded U₀ → U₀.Nonempty →
      volume (φ_t '' U₀) ≠ volume U₀) :
    ¬ EqOn φ_t
      ((TauCeti.stdSymplecticForm (V := ConfigSpace n)).hamiltonianFlow Hhat hLip t) U := by
  intro hEq; obtain ⟨z, hz⟩ := hU_ne
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hU_open z hz
  exact hvol (Metric.ball z r) hr_sub Metric.isOpen_ball Metric.isBounded_ball
    ⟨z, Metric.mem_ball_self hr_pos⟩ ((hEq.mono hr_sub).image_eq.symm ▸
      liouville_volume_image_hamiltonianFlow hLip hH t Metric.isOpen_ball.measurableSet)

/-- Concrete instantiation of the Liouville open-region obstruction for `unitDampedLinearFlow`. -/
theorem unitDampedLinearFlow_not_eqOn_hamiltonianFlow_on_nonempty_open
    {Hhat : PhaseSpace 1 → ℝ} {K : ℝ≥0}
    (hLip : LipschitzWith K
      ((TauCeti.stdSymplecticForm (V := ConfigSpace 1)).hamiltonianVectorField Hhat))
    (hH : ContDiff ℝ 2 Hhat) {t : ℝ} (ht : 0 < t)
    {U : Set (PhaseSpace 1)} (hU_open : IsOpen U) (hU_ne : U.Nonempty) :
    ¬ EqOn (unitDampedLinearFlow t)
      ((TauCeti.stdSymplecticForm (V := ConfigSpace 1)).hamiltonianFlow Hhat hLip t) U :=
  no_common_flow_on_nonempty_open_of_volume_ne hLip hH hU_open hU_ne
    fun _ _ hOpen hBdd hNe ↦ (volume_image_unitDampedLinearFlow_lt ht hOpen hBdd hNe).ne

/-! ### Initial-condition-indexed family of substituting conservative systems (Figure 1) -/

/-- The initial-condition-indexed family of substituting conservative Hamiltonians mapping each
initial phase-space state `z₀ = (q₀, p₀)` to `H(q, p) - W_{z₀}(q)`. -/
noncomputable def substitutingFamily {n : ℕ} (H : PhaseSpace n → ℝ)
    (calF : PhaseSpace n → Fin n → ℝ → ℝ) (z₀ : PhaseSpace n) : PhaseSpace n → ℝ :=
  substitutingHamiltonian H (calF z₀) z₀.1

/-- Definitional unfolding of `substitutingFamily`. -/
theorem substitutingFamily_def {n : ℕ} (H : PhaseSpace n → ℝ)
    (calF : PhaseSpace n → Fin n → ℝ → ℝ) (z₀ : PhaseSpace n) :
    substitutingFamily H calF z₀ = substitutingHamiltonian H (calF z₀) z₀.1 := (rfl)

/-- Every member of `substitutingFamily` preserves `q' = ∇_p Hhat_{z₀}(q, p) = ∇_p H(q, p)`. -/
@[simp] theorem momGrad_substitutingFamily {n : ℕ} (H : PhaseSpace n → ℝ)
    (calF : PhaseSpace n → Fin n → ℝ → ℝ) (z₀ z : PhaseSpace n) :
    momGrad (substitutingFamily H calF z₀) z = momGrad H z :=
  momGrad_substitutingHamiltonian H (calF z₀) z₀.1 z

/-- Analytical coordinate-force assignment `ℱ_{z₀}(u) = c² (u - (q₀ + p₀ / c))` for `q'' + c q' = 0`
indexed by `z₀ = (q₀, p₀)`. -/
noncomputable def dampedFreeFamilyForce (c : ℝ) (z₀ : PhaseSpace 1) : Fin 1 → ℝ → ℝ :=
  fun _ u ↦ c ^ 2 * (u - (z₀.1 0 + z₀.2 0 / c))

/-- Linearly damped phase-space force `F_c(q, v) = -c • v` on `ConfigSpace 1`. -/
def linearDampingForce1D (c : ℝ) (qv : ConfigSpace 1 × ConfigSpace 1) : ConfigSpace 1 := (-c) • qv.2

/-- Exact dissipative trajectory starting at `z₀ = (q₀, p₀)` for `q'' + c q' = 0` (`c ≠ 0`). -/
noncomputable def dampedFreeOrbit (c : ℝ) (z₀ : PhaseSpace 1) (t : ℝ) : PhaseSpace 1 :=
  ((z₀.1 0 + z₀.2 0 / c - (z₀.2 0 / c) * Real.exp (-c * t)) • stdUnitConfig1D,
    (z₀.2 0 * Real.exp (-c * t)) • stdUnitConfig1D)

/-- For every initial condition `z₀ : PhaseSpace 1` and damping rate `c ≠ 0`, the member
`substitutingFamily freeKineticHamiltonian1D (dampedFreeFamilyForce c) z₀` reproduces the exact
dissipative orbit starting from `z₀` and conserves `H(z₀)` along it. -/
theorem dampedFreeSubstitutingFamily_reproduces_orbit {c : ℝ} (hc : c ≠ 0) (z₀ : PhaseSpace 1) :
    dampedFreeOrbit c z₀ 0 = z₀ ∧
      IsGlobalDissipativePhaseCurve freeKineticHamiltonian1D (linearDampingForce1D c)
        (dampedFreeOrbit c z₀) ∧
      IsGlobalConservativePhaseCurve
        (substitutingFamily freeKineticHamiltonian1D (dampedFreeFamilyForce c) z₀)
        (dampedFreeOrbit c z₀) ∧
      ∀ t, substitutingFamily freeKineticHamiltonian1D (dampedFreeFamilyForce c) z₀
        (dampedFreeOrbit c z₀ t) = freeKineticHamiltonian1D z₀ := by
  have hexp : ∀ t : ℝ, HasDerivAt (fun τ ↦ Real.exp (-c * τ)) (-c * Real.exp (-c * t)) t :=
    fun t ↦ by simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-c)).exp
  have hinit : dampedFreeOrbit c z₀ 0 = z₀ := by
    ext i <;> fin_cases i <;> simp [dampedFreeOrbit, stdUnitConfig1D]
  have hDiss : IsGlobalDissipativePhaseCurve freeKineticHamiltonian1D (linearDampingForce1D c)
      (dampedFreeOrbit c z₀) := fun t ↦
    ⟨by simpa [dampedFreeOrbit, momGrad_freeKineticHamiltonian1D] using
        (((hasDerivAt_const t (z₀.1 0 + z₀.2 0 / c)).sub ((hexp t).const_mul (z₀.2 0 / c))
          ).congr_deriv (by field_simp; ring)).smul_const stdUnitConfig1D,
      by simpa [dampedFreeOrbit, posGrad_freeKineticHamiltonian1D, linearDampingForce1D,
          momGrad_freeKineticHamiltonian1D, smul_smul] using
        (((hexp t).const_mul (z₀.2 0)).congr_deriv
          (show z₀.2 0 * (-c * Real.exp (-c * t)) = (-c) * (z₀.2 0 * Real.exp (-c * t)) by ring)
          ).smul_const stdUnitConfig1D⟩
  have hcont : ∀ i, Continuous (dampedFreeFamilyForce c z₀ i) := fun _ ↦
    continuous_const.mul (continuous_id.sub continuous_const)
  have hHdiff : ∀ t, DifferentiableAt ℝ freeKineticHamiltonian1D (dampedFreeOrbit c z₀ t) :=
    fun t ↦ ((hasGradientAt_half_norm_sq (dampedFreeOrbit c z₀ t).2).differentiableAt.comp
      (dampedFreeOrbit c z₀ t) differentiableAt_snd)
  have hmatch : ∀ t i, dampedFreeFamilyForce c z₀ i ((dampedFreeOrbit c z₀ t).1 i) =
      linearDampingForce1D c
        ((dampedFreeOrbit c z₀ t).1, momGrad freeKineticHamiltonian1D (dampedFreeOrbit c z₀ t)) i :=
    fun t i ↦ by
      fin_cases i; simp only [Fin.zero_eta, dampedFreeFamilyForce, dampedFreeOrbit,
        linearDampingForce1D, momGrad_freeKineticHamiltonian1D, PiLp.smul_apply, stdUnitConfig1D,
        PiLp.single_apply, ↓reduceIte, smul_eq_mul, mul_one]
      field_simp; ring
  obtain ⟨hCons, hval⟩ := isGlobalConservativePhaseCurve_substitutingHamiltonian hcont z₀.1
    hHdiff hDiss hmatch
  exact ⟨hinit, hDiss, hCons, fun t ↦ by simpa [substitutingFamily, hinit] using hval 0 t⟩

/-- Distinct asymptotic initial-condition invariants `q₀ + p₀ / c ≠ q₁ + p₁ / c` (`c ≠ 0`) yield
distinct conservative Hamiltonian systems in `substitutingFamily`: at `z₁`, `-∇_q Hhat_{z₀}(z₁)`
differs from `-∇_q Hhat_{z₁}(z₁)`, so `Hhat_{z₀}` cannot share the orbit starting from `z₁`. -/
theorem dampedFreeSubstitutingFamily_accel_ne_of_asymptotic_ne {c : ℝ} (hc : c ≠ 0)
    {z₀ z₁ : PhaseSpace 1} (hne : z₀.1 0 + z₀.2 0 / c ≠ z₁.1 0 + z₁.2 0 / c) :
    -posGrad (substitutingFamily freeKineticHamiltonian1D (dampedFreeFamilyForce c) z₀) z₁ ≠
      -posGrad (substitutingFamily freeKineticHamiltonian1D (dampedFreeFamilyForce c) z₁) z₁ ∧
    ¬ IsGlobalConservativePhaseCurve
        (substitutingFamily freeKineticHamiltonian1D (dampedFreeFamilyForce c) z₀)
        (dampedFreeOrbit c z₁) := by
  have hslice : DifferentiableAt ℝ (fun q ↦ freeKineticHamiltonian1D (q, z₁.2)) z₁.1 :=
    differentiableAt_const ((1 / 2 : ℝ) * ‖z₁.2‖ ^ 2)
  have hg₀ := posGrad_substitutingHamiltonian (calF := dampedFreeFamilyForce c z₀)
    (fun _ ↦ continuous_const.mul (continuous_id.sub continuous_const)) z₀.1 hslice
  have hg₁ := posGrad_substitutingHamiltonian (calF := dampedFreeFamilyForce c z₁)
    (fun _ ↦ continuous_const.mul (continuous_id.sub continuous_const)) z₁.1 hslice
  have hgrad_ne :
      -posGrad (substitutingFamily freeKineticHamiltonian1D (dampedFreeFamilyForce c) z₀) z₁ ≠
        -posGrad (substitutingFamily freeKineticHamiltonian1D (dampedFreeFamilyForce c) z₁) z₁ := by
    intro heq; have h0 := congrArg (fun v : ConfigSpace 1 ↦ v 0) heq
    simp only [substitutingFamily, hg₀, hg₁, posGrad_freeKineticHamiltonian1D, zero_sub, neg_neg,
      dampedFreeFamilyForce] at h0
    exact hne (by linarith [mul_left_cancel₀ (pow_ne_zero 2 hc) h0])
  refine ⟨hgrad_ne, fun hCons₀ ↦ ?_⟩
  obtain ⟨hinit₁, _, hCons₁, _⟩ := dampedFreeSubstitutingFamily_reproduces_orbit hc z₁
  have hp₀ := (hCons₀ 0).2; have hp₁ := (hCons₁ 0).2; rw [hinit₁] at hp₀ hp₁
  exact hgrad_ne (hp₀.unique hp₁)

end Papers.arxiv_0803_2330
