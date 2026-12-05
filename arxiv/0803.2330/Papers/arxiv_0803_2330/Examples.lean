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

public import TauCeti.Geometry.Symplectic.Hamiltonian.Standard
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Analytical and $n$-Dimensional Oscillator Examples for Dissipative-to-Conservative Substitution

This module formalizes under standard Lean axioms the three mechanical examples, constructing
substituting conservative and Hamiltonian systems along phase curves of dissipative systems:

1. **One-dimensional damped particle**: exact general and initial-value solutions, global ODE
   uniqueness, inverse time map along non-stationary orbits, velocity--position relation,
   substituting conservative force with negative stiffness, Hamiltonian formulation on
   $\mathbb{R} \times \mathbb{R}$, divergence under perturbed initial conditions, potential
   integral, and asymptotic energy identities together with the exact initial-position condition
   under which the asymptotic conservative energy equals the kinetic energy dissipated by the
   original system.
2. **Two-dimensional coupled dissipative system**: exact general initial-value solution, global
   ODE uniqueness, zero-total-velocity specialization, coordinate inverse time maps, all four
   velocity--position relations, curl-free conservative substituting force, gradient potential and
   Hamiltonian system on $\mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,2)$, and trajectory
   satisfaction of the substituting conservative system.
3. **$n$-dimensional damped linear oscillator in vibration mechanics**: governing matrix equation
   on $\mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,n)$, diagonal substituting stiffness
   matrix $\tilde{K}_{ii}(q) = \sum_{l=1}^n \kappa_{il}(q_i)$, conservative second-order system and
   path-independent Hamiltonian for symmetric Hookean elastic stiffness $K^T = K$ (`Matrix.IsSymm`),
   conservation of mechanical energy along shared trajectories, a concrete coupled
   two-degree-of-freedom witness with nonzero elastic and damping matrices, and a concrete
   two-degree-of-freedom counterexample showing why evaluating $\kappa_{il}$ at $q_l$ rather than
   $q_i$ breaks both trajectory agreement and curl-freeness.

## Main declarations

- `Papers.«arxiv-0803.2330».oneDimSol`, `Papers.«arxiv-0803.2330».oneDimSol_ivp_unique`,
  `Papers.«arxiv-0803.2330».oneDimInvTime`, `Papers.«arxiv-0803.2330».oneDimConsForce`,
  `Papers.«arxiv-0803.2330».oneDimConsHamiltonian`, `Papers.«arxiv-0803.2330».oneDimPotential`:
  one-dimensional dissipative-to-conservative correspondence, Hamiltonian vector field and orbit,
  dependence on initial data, and asymptotic energy analysis.
- `Papers.«arxiv-0803.2330».twoDimSolX`, `Papers.«arxiv-0803.2330».twoDimSolY`,
  `Papers.«arxiv-0803.2330».twoDimSol_ivp_unique`, `Papers.«arxiv-0803.2330».twoDimConsForceVec`,
  `Papers.«arxiv-0803.2330».twoDimPotential`, `Papers.«arxiv-0803.2330».twoDimConsHamiltonian`:
  two-dimensional coupled dissipative system, global uniqueness, inverse time maps, curl-free
  gradient force, and Hamiltonian trajectory correspondence.
- `Papers.«arxiv-0803.2330».IsDampedOscillatorSol`,
  `Papers.«arxiv-0803.2330».equivDiagStiffness`, `Papers.«arxiv-0803.2330».oscillatorPotential`,
  `Papers.«arxiv-0803.2330».oscillatorConsHamiltonian`,
  `Papers.«arxiv-0803.2330».dampedOscillator_shares_hamiltonian_orbit`,
  `Papers.«arxiv-0803.2330».coupledTwoDimOscillator_witness`,
  `Papers.«arxiv-0803.2330».unindexedStiffness_counterexample`: $n$-dimensional damped oscillator
  correspondence, concrete $n = 2$ coupled witness, and counterexample to the unindexed
  $\kappa_{il}(q_l)$ sum.

## Source correspondence

From `rldc.tex` (`arXiv:0803.2330v4`, Section 3):
- Subsection 3.1, Eqs. (25)--(32) and asymptotic potential/energy discussion (lines 377--430):
  Part 1 (`oneDimSol` through `oneDim_energyLoss_counterexample`).
- Subsection 3.2, Eqs. (33)--(48) (lines 432--503): Part 2 (`twoDimSolX` through
  `twoDimSimp_solves_hamiltonian`).
- Subsection 3.3, Eqs. (49)--(56) (lines 504--584): Part 3 (`IsDampedOscillatorSol` through
  `unindexedStiffness_counterexample`).

## Formalization notes

- Subsection 3.1 (lines 426--429): For $c > 0$, the conservative potential tends to
  $c^2 A_1^2 / 2$ as $t \to \infty$, and the conservative mechanical energy equals $c^2 A_1^2 / 2$
  for all $t$ (in particular at $t = 0$ and as $t \to \infty$). However, the kinetic energy lost by
  the original dissipative system $\ddot{x} + c \dot{x} = 0$ is $\frac{1}{2} v_0^2 = c^2 A_2^2 / 2$,
  which equals $c^2 A_1^2 / 2$ when $x_0 = 0$ (or $x_0 = -2 v_0 / c$). On the non-stationary orbit
  $(c, x_0, v_0) = (1, 1, 1)$ ($A_1 = 2$, $A_2 = -1 \ne 0$) we get $c^2 A_1^2 / 2 = 2 \ne 1 / 2$
  (`oneDim_energyLoss_iff`, `oneDim_energyLoss_counterexample`).
- Subsection 3.3, Eq. (54) (line 565): Eq. (53) defines $\kappa_{il}$ as a function of $q_i$
  satisfying $C_{il} \dot{q}_l = \kappa_{il}(q_i) q_i$ along the orbit, so factoring $q_i$ from
  $\sum_{l=1}^n C_{il} \dot{q}_l$ yields $\tilde{K}_{ii}(q) = \sum_{l=1}^n \kappa_{il}(q_i)$ rather
  than the printed $\sum_{l=1}^n \kappa_{il}(q_l)$. Evaluating $\kappa_{il}$ at $q_l$ breaks both
  agreement with $C \dot{q}$ along orbits with $q_1 \ne q_2$ and curl-freeness / path-independence
  of $\int_0^q (\tilde{K} q)^T \, dq$ (`unindexedStiffness_counterexample`).
-/

public section

namespace Papers.arxiv_0803_2330

open Filter Matrix MeasureTheory Topology
open scoped InnerProductSpace Gradient

/-! ### Part 1 — One-dimensional analytical example -/

section OneDim

/-- First integration constant $A_1 = x_0 + v_0 / c$ for $\ddot{x} + c \dot{x} = 0$. -/
noncomputable def oneDimA1 (c x₀ v₀ : ℝ) : ℝ := x₀ + v₀ / c

/-- Definitional unfolding for `oneDimA1`. -/
lemma oneDimA1_def (c x₀ v₀ : ℝ) : oneDimA1 c x₀ v₀ = x₀ + v₀ / c := by rfl

/-- Evaluation of `oneDimA1` at $x_0 = 0$. -/
@[simp, grind =]
lemma oneDimA1_zero_left (c v₀ : ℝ) : oneDimA1 c 0 v₀ = v₀ / c := by simp [oneDimA1]

/-- Evaluation of `oneDimA1` at $v_0 = 0$. -/
@[simp, grind =]
lemma oneDimA1_zero_right (c x₀ : ℝ) : oneDimA1 c x₀ 0 = x₀ := by simp [oneDimA1]

/-- Second integration constant $A_2 = -v_0 / c$ for $\ddot{x} + c \dot{x} = 0$. -/
noncomputable def oneDimA2 (c v₀ : ℝ) : ℝ := -v₀ / c

/-- Definitional unfolding for `oneDimA2`. -/
lemma oneDimA2_def (c v₀ : ℝ) : oneDimA2 c v₀ = -v₀ / c := by rfl

/-- Evaluation of `oneDimA2` at $v_0 = 0$. -/
@[simp, grind =]
lemma oneDimA2_zero_right (c : ℝ) : oneDimA2 c 0 = 0 := by simp [oneDimA2]

/-- General position trajectory $x(t) = A_1 + A_2 e^{-c t}$ of $\ddot{x} + c \dot{x} = 0$. -/
noncomputable def oneDimSol (c A₁ A₂ t : ℝ) : ℝ := A₁ + A₂ * Real.exp (-c * t)

/-- Definitional unfolding for `oneDimSol`. -/
lemma oneDimSol_def (c A₁ A₂ t : ℝ) :
    oneDimSol c A₁ A₂ t = A₁ + A₂ * Real.exp (-c * t) := by rfl

/-- Initial value of `oneDimSol` at $t = 0$. -/
@[simp, grind =]
lemma oneDimSol_zero (c A₁ A₂ : ℝ) : oneDimSol c A₁ A₂ 0 = A₁ + A₂ := by simp [oneDimSol]

/-- General velocity trajectory $\dot{x}(t) = -c A_2 e^{-c t}$ of $\ddot{x} + c \dot{x} = 0$. -/
noncomputable def oneDimVel (c A₂ t : ℝ) : ℝ := -c * A₂ * Real.exp (-c * t)

/-- Definitional unfolding for `oneDimVel`. -/
lemma oneDimVel_def (c A₂ t : ℝ) : oneDimVel c A₂ t = -c * A₂ * Real.exp (-c * t) := by rfl

/-- Initial value of `oneDimVel` at $t = 0$. -/
@[simp, grind =]
lemma oneDimVel_zero (c A₂ : ℝ) : oneDimVel c A₂ 0 = -c * A₂ := by simp [oneDimVel]

private lemma hasDerivAt_exp_const_mul (a t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.exp (a * s)) (a * Real.exp (a * t)) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ a * s) a t := by
    simpa only [mul_one] using (hasDerivAt_id' t).const_mul a
  have hexp : HasDerivAt (Real.exp ∘ fun s : ℝ ↦ a * s) (Real.exp (a * t) * a) t :=
    HasDerivAt.comp t (Real.hasDerivAt_exp (a * t)) hlin
  exact (mul_comm (Real.exp (a * t)) a) ▸ hexp

/-- Time derivative of `oneDimSol` is `oneDimVel`. -/
theorem hasDerivAt_oneDimSol (c A₁ A₂ t : ℝ) :
    HasDerivAt (oneDimSol c A₁ A₂) (oneDimVel c A₂ t) t := by
  have hsum := (hasDerivAt_const t A₁).fun_add ((hasDerivAt_exp_const_mul (-c) t).const_mul A₂)
  rwa [show 0 + A₂ * (-c * Real.exp (-c * t)) = oneDimVel c A₂ t by rw [oneDimVel_def]; ring]
    at hsum

/-- Time derivative of `oneDimVel` is $c^2 A_2 e^{-c t}$. -/
theorem hasDerivAt_oneDimVel (c A₂ t : ℝ) :
    HasDerivAt (oneDimVel c A₂) (c ^ 2 * A₂ * Real.exp (-c * t)) t := by
  have hmul := (hasDerivAt_exp_const_mul (-c) t).const_mul (-c * A₂)
  rwa [show (-c * A₂) * (-c * Real.exp (-c * t)) = c ^ 2 * A₂ * Real.exp (-c * t) by ring] at hmul

/-- `deriv` form of `hasDerivAt_oneDimSol`. -/
@[simp, grind =]
theorem deriv_oneDimSol (c A₁ A₂ t : ℝ) :
    deriv (oneDimSol c A₁ A₂) t = oneDimVel c A₂ t := (hasDerivAt_oneDimSol c A₁ A₂ t).deriv

/-- `deriv` form of `hasDerivAt_oneDimVel`. -/
@[simp, grind =]
theorem deriv_oneDimVel (c A₂ t : ℝ) :
    deriv (oneDimVel c A₂) t = c ^ 2 * A₂ * Real.exp (-c * t) := (hasDerivAt_oneDimVel c A₂ t).deriv

/-- Every trajectory `oneDimSol c A₁ A₂` satisfies $\ddot{x} + c \dot{x} = 0$. -/
theorem oneDimSol_solves_ode (c A₁ A₂ t : ℝ) :
    deriv (deriv (oneDimSol c A₁ A₂)) t + c * deriv (oneDimSol c A₁ A₂) t = 0 := by
  rw [funext (deriv_oneDimSol c A₁ A₂), deriv_oneDimVel, oneDimVel_def]; ring

/-- With $A_1 = x_0 + v_0 / c$ and $A_2 = -v_0 / c$ ($c \ne 0$), `oneDimSol` solves the initial
value problem $\ddot{x} + c \dot{x} = 0$, $x(0) = x_0$, $\dot{x}(0) = v_0$. -/
theorem oneDimSol_solves_ivp {c : ℝ} (hc : c ≠ 0) (x₀ v₀ : ℝ) :
    oneDimSol c (oneDimA1 c x₀ v₀) (oneDimA2 c v₀) 0 = x₀ ∧
      deriv (oneDimSol c (oneDimA1 c x₀ v₀) (oneDimA2 c v₀)) 0 = v₀ ∧
      ∀ t : ℝ, deriv (deriv (oneDimSol c (oneDimA1 c x₀ v₀) (oneDimA2 c v₀))) t +
        c * deriv (oneDimSol c (oneDimA1 c x₀ v₀) (oneDimA2 c v₀)) t = 0 := by
  refine ⟨by rw [oneDimSol_zero, oneDimA1_def, oneDimA2_def]; ring, ?_, oneDimSol_solves_ode c _ _⟩
  rw [deriv_oneDimSol, oneDimVel_zero, oneDimA2_def]; field_simp [hc]

private lemma eq_mul_exp_of_deriv_add_mul_eq_zero {u : ℝ → ℝ} {c : ℝ}
    (hu : Differentiable ℝ u) (hode : ∀ t : ℝ, deriv u t + c * u t = 0) (t : ℝ) :
    u t = u 0 * Real.exp (-c * t) := by
  have hg : ∀ s : ℝ, HasDerivAt (fun r ↦ u r * Real.exp (c * r)) 0 s := fun s ↦ by
    have hprod := (hu s).hasDerivAt.mul (hasDerivAt_exp_const_mul c s)
    have h0 : deriv u s * Real.exp (c * s) + u s * (c * Real.exp (c * s)) = 0 := by
      linarith [show deriv u s * Real.exp (c * s) + u s * (c * Real.exp (c * s)) =
        (deriv u s + c * u s) * Real.exp (c * s) by ring,
        show (deriv u s + c * u s) * Real.exp (c * s) = 0 by rw [hode s, zero_mul]]
    rwa [h0] at hprod
  have hconst := is_const_of_deriv_eq_zero (fun s ↦ (hg s).differentiableAt)
    (fun s ↦ (hg s).deriv) t 0
  simp only [mul_zero, Real.exp_zero, mul_one] at hconst
  calc u t = (u t * Real.exp (c * t)) * Real.exp (-c * t) := by rw [mul_assoc, ← Real.exp_add]; simp
    _ = u 0 * Real.exp (-c * t) := by rw [hconst]

/-- Global uniqueness for the one-dimensional dissipative initial value problem: every
twice-differentiable solution $x : \mathbb{R} \to \mathbb{R}$ of $\ddot{x} + c \dot{x} = 0$
($c \ne 0$) with $x(0) = x_0$ and $\dot{x}(0) = v_0$ equals
`oneDimSol c (oneDimA1 c x₀ v₀) (oneDimA2 c v₀)` everywhere on $\mathbb{R}$. -/
theorem oneDimSol_ivp_unique {x : ℝ → ℝ} {c x₀ v₀ : ℝ} (hc : c ≠ 0)
    (hx₁ : Differentiable ℝ x) (hx₂ : Differentiable ℝ (deriv x))
    (hode : ∀ t : ℝ, deriv (deriv x) t + c * deriv x t = 0)
    (hx0 : x 0 = x₀) (hv0 : deriv x 0 = v₀) (t : ℝ) :
    x t = oneDimSol c (oneDimA1 c x₀ v₀) (oneDimA2 c v₀) t := by
  have hv : ∀ s : ℝ, deriv x s = v₀ * Real.exp (-c * s) := fun s ↦ by
    rw [eq_mul_exp_of_deriv_add_mul_eq_zero hx₂ hode s, hv0]
  have hdiff_zero : ∀ s : ℝ,
      HasDerivAt (fun r : ℝ ↦ x r - oneDimSol c (oneDimA1 c x₀ v₀) (oneDimA2 c v₀) r) 0 s :=
    fun s ↦ by
      have hd1 : HasDerivAt x (v₀ * Real.exp (-c * s)) s := hv s ▸ (hx₁ s).hasDerivAt
      have hsub := hd1.fun_sub (hasDerivAt_oneDimSol c (oneDimA1 c x₀ v₀) (oneDimA2 c v₀) s)
      rwa [show v₀ * Real.exp (-c * s) - oneDimVel c (oneDimA2 c v₀) s = 0 by
        rw [oneDimVel_def, oneDimA2_def]; field_simp [hc]; ring] at hsub
  have hconst := is_const_of_deriv_eq_zero (fun s ↦ (hdiff_zero s).differentiableAt)
    (fun s ↦ (hdiff_zero s).deriv) t 0
  have h0 : x 0 - oneDimSol c (oneDimA1 c x₀ v₀) (oneDimA2 c v₀) 0 = 0 := by
    rw [hx0, (oneDimSol_solves_ivp hc x₀ v₀).1, sub_self]
  linarith

/-- Inverse time function $t(x) = -\frac{1}{c} \ln\left(\frac{x - A_1}{A_2}\right)$ along a
non-stationary one-dimensional dissipative orbit. -/
noncomputable def oneDimInvTime (c A₁ A₂ x : ℝ) : ℝ := -(1 / c) * Real.log ((x - A₁) / A₂)

/-- Definitional unfolding for `oneDimInvTime`. -/
lemma oneDimInvTime_def (c A₁ A₂ x : ℝ) :
    oneDimInvTime c A₁ A₂ x = -(1 / c) * Real.log ((x - A₁) / A₂) := by rfl

/-- Along `oneDimSol c A₁ A₂` with $A_2 \ne 0$, the normalized displacement $(x(t) - A_1) / A_2$
equals $e^{-c t}$ and is strictly positive, guarding the domain of `Real.log`. -/
theorem oneDimSol_ratio_eq_exp_and_pos {A₂ : ℝ} (hA₂ : A₂ ≠ 0) (c A₁ t : ℝ) :
    (oneDimSol c A₁ A₂ t - A₁) / A₂ = Real.exp (-c * t) ∧
      0 < (oneDimSol c A₁ A₂ t - A₁) / A₂ := by
  have heq : (oneDimSol c A₁ A₂ t - A₁) / A₂ = Real.exp (-c * t) := by
    rw [oneDimSol_def, add_sub_cancel_left, mul_div_cancel_left₀ _ hA₂]
  exact ⟨heq, heq ▸ Real.exp_pos (-c * t)⟩

/-- Left-inverse property: for $c \ne 0$ and $A_2 \ne 0$, `oneDimInvTime` recovers the time $t$
from `oneDimSol c A₁ A₂ t`. -/
@[simp, grind =]
theorem oneDimInvTime_oneDimSol {c A₂ : ℝ} (hc : c ≠ 0) (hA₂ : A₂ ≠ 0) (A₁ t : ℝ) :
    oneDimInvTime c A₁ A₂ (oneDimSol c A₁ A₂ t) = t := by
  rw [oneDimInvTime_def, (oneDimSol_ratio_eq_exp_and_pos hA₂ c A₁ t).1, Real.log_exp]
  field_simp [hc]

/-- Right-inverse property: for $c \ne 0$ and any position $x$ in the orbit half-line
$(x - A_1) / A_2 > 0$, evaluating `oneDimSol` at `oneDimInvTime c A₁ A₂ x` returns $x$. -/
theorem oneDimSol_oneDimInvTime {c A₁ A₂ x : ℝ} (hc : c ≠ 0) (hx : 0 < (x - A₁) / A₂) :
    oneDimSol c A₁ A₂ (oneDimInvTime c A₁ A₂ x) = x := by
  have hA₂ : A₂ ≠ 0 := by intro h0; rw [h0, div_zero] at hx; exact lt_irrefl (0 : ℝ) hx
  rw [oneDimSol_def, oneDimInvTime_def,
    show -c * (-(1 / c) * Real.log ((x - A₁) / A₂)) = Real.log ((x - A₁) / A₂) by field_simp [hc],
    Real.exp_log hx]
  field_simp [hA₂]; ring

/-- Velocity--position relation $\dot{x}(t) = -c (x(t) - A_1)$ along `oneDimSol`. -/
theorem oneDimVel_eq_neg_mul_sub (c A₁ A₂ t : ℝ) :
    oneDimVel c A₂ t = -c * (oneDimSol c A₁ A₂ t - A₁) := by
  rw [oneDimVel_def, oneDimSol_def]; ring

/-- Dissipative resistance term $F(v) = c v$ in $\ddot{x} + F(\dot{x}) = 0$. -/
def oneDimResistance (c v : ℝ) : ℝ := c * v

/-- Definitional unfolding for `oneDimResistance`. -/
lemma oneDimResistance_def (c v : ℝ) : oneDimResistance c v = c * v := by rfl

/-- Evaluation of `oneDimResistance` at zero velocity. -/
@[simp, grind =]
lemma oneDimResistance_zero (c : ℝ) : oneDimResistance c 0 = 0 := by simp [oneDimResistance]

/-- Conservative substituting force term $\mathcal{F}(x) = -c^2 (x - A_1)$ in
$\ddot{x} + \mathcal{F}(x) = 0$. -/
def oneDimConsForce (c A₁ x : ℝ) : ℝ := -c ^ 2 * (x - A₁)

/-- Definitional unfolding for `oneDimConsForce`. -/
lemma oneDimConsForce_def (c A₁ x : ℝ) : oneDimConsForce c A₁ x = -c ^ 2 * (x - A₁) := by rfl

/-- Evaluation of `oneDimConsForce` at the asymptotic equilibrium $x = A_1$. -/
@[simp, grind =]
lemma oneDimConsForce_self (c A₁ : ℝ) : oneDimConsForce c A₁ A₁ = 0 := by simp [oneDimConsForce]

/-- Along `oneDimSol`, the dissipative resistance $c \dot{x}(t)$ coincides identically with the
substituting conservative force $-c^2 (x(t) - A_1)$. -/
theorem oneDimResistance_eq_oneDimConsForce (c A₁ A₂ t : ℝ) :
    oneDimResistance c (oneDimVel c A₂ t) = oneDimConsForce c A₁ (oneDimSol c A₁ A₂ t) := by
  rw [oneDimResistance_def, oneDimVel_eq_neg_mul_sub c A₁ A₂ t, oneDimConsForce_def]; ring

/-- For $c \ne 0$, the stiffness coefficient $-c^2$ of $\ddot{x} - c^2 (x - A_1) = 0$ is negative.
-/
theorem oneDim_stiffness_neg {c : ℝ} (hc : c ≠ 0) : -c ^ 2 < 0 :=
  neg_lt_zero.mpr (sq_pos_of_ne_zero hc)

/-- `oneDimSol c A₁ A₂` satisfies the substituting conservative second-order equation
$\ddot{x} + \mathcal{F}(x) = \ddot{x} - c^2 (x - A_1) = 0$. -/
theorem oneDimSol_solves_conservative (c A₁ A₂ t : ℝ) :
    deriv (deriv (oneDimSol c A₁ A₂)) t + oneDimConsForce c A₁ (oneDimSol c A₁ A₂ t) = 0 ∧
      deriv (deriv (oneDimSol c A₁ A₂)) t - c ^ 2 * (oneDimSol c A₁ A₂ t - A₁) = 0 := by
  rw [funext (deriv_oneDimSol c A₁ A₂), deriv_oneDimVel, oneDimConsForce_def, oneDimSol_def]
  exact ⟨by ring, by ring⟩

/-- Conservative potential $V(x) = \int_0^x (-c^2 (u - A_1)) \, du$ of the 1D substituting system.
-/
noncomputable def oneDimPotential (c A₁ x : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..x, (-c ^ 2 * (u - A₁))

/-- Definitional unfolding for `oneDimPotential`. -/
lemma oneDimPotential_def (c A₁ x : ℝ) :
    oneDimPotential c A₁ x = ∫ u in (0 : ℝ)..x, (-c ^ 2 * (u - A₁)) := by rfl

private lemma hasDerivAt_quad_lin (a b u : ℝ) :
    HasDerivAt (fun v : ℝ ↦ a * v ^ 2 + b * v) (2 * a * u + b) u := by
  have h1 := (hasDerivAt_pow 2 u).const_mul a
  have h2 : HasDerivAt (fun v : ℝ ↦ b * v) b u := by
    simpa only [mul_one] using (hasDerivAt_id' u).const_mul b
  have hsum := h1.fun_add h2
  exact (show a * ((2 : ℕ) * u ^ (2 - 1)) + b = 2 * a * u + b by norm_num; ring) ▸ hsum

/-- Closed-form polynomial evaluation of `oneDimPotential`:
$\int_0^x (-c^2 (u - A_1)) \, du = -\frac{c^2}{2} x^2 + c^2 A_1 x$. -/
@[simp, grind =]
theorem oneDimPotential_eq (c A₁ x : ℝ) :
    oneDimPotential c A₁ x = -(c ^ 2 / 2) * x ^ 2 + c ^ 2 * A₁ * x := by
  rw [oneDimPotential_def]
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) x,
      HasDerivAt (fun v : ℝ ↦ -(c ^ 2 / 2) * v ^ 2 + c ^ 2 * A₁ * v)
        (-c ^ 2 * (u - A₁)) u := fun u _ ↦ by
    have h := hasDerivAt_quad_lin (-(c ^ 2 / 2)) (c ^ 2 * A₁) u
    rwa [show 2 * -(c ^ 2 / 2) * u + c ^ 2 * A₁ = -c ^ 2 * (u - A₁) by ring] at h
  have hint : IntervalIntegrable (fun u : ℝ ↦ -c ^ 2 * (u - A₁)) volume 0 x :=
    (continuous_const.mul (continuous_id.sub continuous_const)).intervalIntegrable 0 x
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]; simp

/-- Derivative of `oneDimPotential` is `oneDimConsForce`. -/
theorem hasDerivAt_oneDimPotential (c A₁ x : ℝ) :
    HasDerivAt (oneDimPotential c A₁) (oneDimConsForce c A₁ x) x := by
  rw [funext (oneDimPotential_eq c A₁), oneDimConsForce_def]
  have h := hasDerivAt_quad_lin (-(c ^ 2 / 2)) (c ^ 2 * A₁) x
  rwa [show 2 * -(c ^ 2 / 2) * x + c ^ 2 * A₁ = -c ^ 2 * (x - A₁) by ring] at h

/-- Conservative Hamiltonian $\hat{H}(q, p) = \frac{1}{2} p^2 - \frac{c^2}{2} q^2 + c^2 A_1 q$
on $\mathbb{R} \times \mathbb{R}$. -/
noncomputable def oneDimConsHamiltonian (c A₁ : ℝ) (z : ℝ × ℝ) : ℝ :=
  (1 / 2) * z.2 ^ 2 - (c ^ 2 / 2) * z.1 ^ 2 + c ^ 2 * A₁ * z.1

/-- Definitional unfolding for `oneDimConsHamiltonian`. -/
lemma oneDimConsHamiltonian_def (c A₁ : ℝ) (z : ℝ × ℝ) :
    oneDimConsHamiltonian c A₁ z =
      (1 / 2) * z.2 ^ 2 - (c ^ 2 / 2) * z.1 ^ 2 + c ^ 2 * A₁ * z.1 := by rfl

/-- `oneDimConsHamiltonian` equals kinetic energy $\frac{1}{2} p^2$ plus `oneDimPotential c A₁ q`.
-/
theorem oneDimConsHamiltonian_eq_kinetic_add_potential (c A₁ q p : ℝ) :
    oneDimConsHamiltonian c A₁ (q, p) = (1 / 2) * p ^ 2 + oneDimPotential c A₁ q := by
  rw [oneDimConsHamiltonian_def, oneDimPotential_eq]; ring

/-- Canonical Hamiltonian vector field of `oneDimConsHamiltonian` with respect to
`TauCeti.stdSymplecticForm (V := ℝ)` is $(p, c^2 (q - A_1)) = (p, -\mathcal{F}(q))$. -/
theorem hamiltonianVectorField_oneDimConsHamiltonian (c A₁ : ℝ) (z : ℝ × ℝ) :
    (TauCeti.stdSymplecticForm (V := ℝ)).hamiltonianVectorField
      (oneDimConsHamiltonian c A₁) z = (z.2, c ^ 2 * (z.1 - A₁)) := by
  have hq : HasFDerivAt (fun w : ℝ × ℝ ↦ oneDimPotential c A₁ w.1)
      ((oneDimConsForce c A₁ z.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) z :=
    (hasDerivAt_oneDimPotential c A₁ z.1).comp_hasFDerivAt z (hasFDerivAt_fst (p := z))
  have hp : HasFDerivAt (fun w : ℝ × ℝ ↦ (1 / 2 : ℝ) * w.2 ^ 2)
      (z.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) z := by
    have h2 : HasDerivAt (fun p : ℝ ↦ (1 / 2 : ℝ) * p ^ 2) z.2 z.2 := by
      have h := hasDerivAt_quad_lin (1 / 2 : ℝ) 0 z.2
      simpa [show 2 * (1 / 2 : ℝ) * z.2 + 0 = z.2 by ring] using h
    exact h2.comp_hasFDerivAt z (hasFDerivAt_snd (p := z))
  have htot : HasFDerivAt (oneDimConsHamiltonian c A₁)
      ((innerSL ℝ (oneDimConsForce c A₁ z.1)).coprod (innerSL ℝ z.2)) z := by
    have hfun : oneDimConsHamiltonian c A₁ =
        fun w : ℝ × ℝ ↦ (1 / 2 : ℝ) * w.2 ^ 2 + oneDimPotential c A₁ w.1 :=
      funext fun w ↦ oneDimConsHamiltonian_eq_kinetic_add_potential c A₁ w.1 w.2
    rw [hfun]
    have hsum := hp.fun_add hq
    have hclm : z.2 • ContinuousLinearMap.snd ℝ ℝ ℝ +
        (oneDimConsForce c A₁ z.1) • ContinuousLinearMap.fst ℝ ℝ ℝ =
        (innerSL ℝ (oneDimConsForce c A₁ z.1)).coprod (innerSL ℝ z.2) := by
      refine ContinuousLinearMap.ext fun v ↦ ?_
      simp only [ContinuousLinearMap.coprod_apply, ContinuousLinearMap.coe_snd',
        ContinuousLinearMap.coe_fst', innerSL_apply_apply, RCLike.inner_apply, conj_trivial,
        add_apply, smul_apply, smul_eq_mul]
      ring
    exact hclm ▸ hsum
  rw [TauCeti.stdSymplecticForm_hamiltonianVectorField htot, oneDimConsForce_def]
  exact Prod.ext rfl (by ring)

/-- The phase curve $t \mapsto (x(t), \dot{x}(t))$ of `oneDimSol` solves Hamilton's equations on
$(\mathbb{R} \times \mathbb{R}, \omega_0)$ for `oneDimConsHamiltonian c A₁`. -/
theorem oneDimSol_solves_hamiltonian (c A₁ A₂ t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (oneDimSol c A₁ A₂ s, oneDimVel c A₂ s))
      ((TauCeti.stdSymplecticForm (V := ℝ)).hamiltonianVectorField
        (oneDimConsHamiltonian c A₁) (oneDimSol c A₁ A₂ t, oneDimVel c A₂ t)) t := by
  rw [hamiltonianVectorField_oneDimConsHamiltonian]
  have heq : ((oneDimSol c A₁ A₂ t, oneDimVel c A₂ t).2,
      c ^ 2 * ((oneDimSol c A₁ A₂ t, oneDimVel c A₂ t).1 - A₁)) =
      (oneDimVel c A₂ t, c ^ 2 * A₂ * Real.exp (-c * t)) :=
    Prod.ext rfl (by simp only [oneDimSol_def]; ring)
  rw [heq]
  exact (hasDerivAt_oneDimSol c A₁ A₂ t).prodMk (hasDerivAt_oneDimVel c A₂ t)

/-- Varying the initial state from $(x_0, v_0)$ to $(x_0', v_0')$ with
$A_1(c, x_0, v_0) \ne A_1(c, x_0', v_0')$ ($c \ne 0$) yields a distinct conservative force, and any
solution of the $(x_0, v_0)$-conservative system starting at $(x_0', v_0')$ diverges from the
dissipative trajectory starting at $(x_0', v_0')$. -/
theorem oneDimConsForce_depends_on_initial {c x₀ v₀ x₀' v₀' : ℝ} (hc : c ≠ 0)
    (hA₁ : oneDimA1 c x₀ v₀ ≠ oneDimA1 c x₀' v₀') :
    oneDimConsForce c (oneDimA1 c x₀ v₀) ≠ oneDimConsForce c (oneDimA1 c x₀' v₀') ∧
      ∀ y : ℝ → ℝ, Differentiable ℝ y → Differentiable ℝ (deriv y) →
        y 0 = x₀' → deriv y 0 = v₀' →
        (∀ t : ℝ, deriv (deriv y) t + oneDimConsForce c (oneDimA1 c x₀ v₀) (y t) = 0) →
        y ≠ oneDimSol c (oneDimA1 c x₀' v₀') (oneDimA2 c v₀') := by
  refine ⟨fun heq ↦ ?_, fun y _ _ _ _ hy_cons hy_eq ↦ ?_⟩
  · have h0 := congr_fun heq (oneDimA1 c x₀' v₀')
    rw [oneDimConsForce_self, oneDimConsForce_def, mul_eq_zero] at h0
    rcases h0 with hc2 | hsub
    · exact (ne_of_lt (oneDim_stiffness_neg hc)) hc2
    · exact hA₁ (sub_eq_zero.mp hsub).symm
  · have h0 := hy_cons 0
    rw [hy_eq] at h0
    have hcons' := (oneDimSol_solves_conservative c (oneDimA1 c x₀' v₀') (oneDimA2 c v₀') 0).1
    have hx0' : oneDimSol c (oneDimA1 c x₀' v₀') (oneDimA2 c v₀') 0 = x₀' :=
      (oneDimSol_solves_ivp hc x₀' v₀').1
    rw [hx0'] at h0 hcons'
    have hforce_eq : oneDimConsForce c (oneDimA1 c x₀ v₀) x₀' =
        oneDimConsForce c (oneDimA1 c x₀' v₀') x₀' := by linarith
    rw [oneDimConsForce_def, oneDimConsForce_def] at hforce_eq
    have hsub_eq := mul_left_cancel₀ (ne_of_lt (oneDim_stiffness_neg hc)) hforce_eq
    exact hA₁ (by linarith)

/-- Asymptotic limits of the one-dimensional trajectory for $c > 0$: as $t \to \infty$,
$x(t) \to A_1$, $\dot{x}(t) \to 0$, kinetic energy $\frac{1}{2} \dot{x}(t)^2 \to 0$, and the
conservative potential $V(x(t)) \to \frac{1}{2} c^2 A_1^2$. -/
theorem oneDim_tendsto_atTop {c : ℝ} (hc : 0 < c) (A₁ A₂ : ℝ) :
    Tendsto (oneDimSol c A₁ A₂) atTop (𝓝 A₁) ∧
      Tendsto (oneDimVel c A₂) atTop (𝓝 0) ∧
      Tendsto (fun t : ℝ ↦ (1 / 2) * (oneDimVel c A₂ t) ^ 2) atTop (𝓝 0) ∧
      Tendsto (fun t : ℝ ↦ oneDimPotential c A₁ (oneDimSol c A₁ A₂ t))
        atTop (𝓝 (c ^ 2 * A₁ ^ 2 / 2)) := by
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-c * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (Filter.tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hc))
  have hx : Tendsto (oneDimSol c A₁ A₂) atTop (𝓝 A₁) := by
    have h1 : Tendsto (fun t : ℝ ↦ A₁ + A₂ * Real.exp (-c * t)) atTop (𝓝 (A₁ + A₂ * 0)) :=
      tendsto_const_nhds.add (hexp.const_mul A₂)
    rwa [mul_zero, add_zero] at h1
  have hv : Tendsto (oneDimVel c A₂) atTop (𝓝 0) := by
    have h2 : Tendsto (fun t : ℝ ↦ (-c * A₂) * Real.exp (-c * t)) atTop (𝓝 ((-c * A₂) * 0)) :=
      hexp.const_mul (-c * A₂)
    rwa [mul_zero] at h2
  have hke : Tendsto (fun t : ℝ ↦ (1 / 2 : ℝ) * (oneDimVel c A₂ t) ^ 2) atTop (𝓝 0) := by
    simpa using (hv.pow 2).const_mul (1 / 2 : ℝ)
  have hpot : Tendsto (fun t : ℝ ↦ oneDimPotential c A₁ (oneDimSol c A₁ A₂ t))
      atTop (𝓝 (c ^ 2 * A₁ ^ 2 / 2)) := by
    have hcont : Continuous (oneDimPotential c A₁) := by
      rw [funext (oneDimPotential_eq c A₁)]; fun_prop
    have hlim := hcont.continuousAt.tendsto.comp hx
    rwa [show oneDimPotential c A₁ A₁ = c ^ 2 * A₁ ^ 2 / 2 by rw [oneDimPotential_eq]; ring] at hlim
  exact ⟨hx, hv, hke, hpot⟩

/-- Along the shared trajectory ($c \ne 0$), the conservative Hamiltonian is constantly
$\frac{1}{2} c^2 A_1^2$ (in particular at $t = 0$ and in the $t \to \infty$ limit). -/
theorem oneDimConsHamiltonian_along_sol {c : ℝ} (hc : c ≠ 0) (x₀ v₀ t : ℝ) :
    oneDimConsHamiltonian c (oneDimA1 c x₀ v₀)
        (oneDimSol c (oneDimA1 c x₀ v₀) (oneDimA2 c v₀) t,
          oneDimVel c (oneDimA2 c v₀) t) =
      c ^ 2 * (oneDimA1 c x₀ v₀) ^ 2 / 2 ∧
    (1 / 2) * v₀ ^ 2 + oneDimPotential c (oneDimA1 c x₀ v₀) x₀ =
      c ^ 2 * (oneDimA1 c x₀ v₀) ^ 2 / 2 :=
  ⟨by rw [oneDimConsHamiltonian_def, oneDimSol_def, oneDimVel_def]; ring,
    by rw [oneDimPotential_eq, oneDimA1_def]; field_simp [hc]; ring⟩

/-- Exact comparison between the conservative energy $\frac{1}{2} c^2 A_1^2$ and the kinetic energy
loss $\frac{1}{2} v_0^2$ of the original dissipative system ($c \ne 0$): equality holds iff
$x_0 = 0$ or $x_0 = -2 v_0 / c$. -/
theorem oneDim_energyLoss_iff {c : ℝ} (hc : c ≠ 0) (x₀ v₀ : ℝ) :
    (c ^ 2 * (oneDimA1 c x₀ v₀) ^ 2 / 2 = (1 / 2) * v₀ ^ 2 ↔
      x₀ = 0 ∨ x₀ = -2 * v₀ / c) ∧
    c ^ 2 * (oneDimA1 c 0 v₀) ^ 2 / 2 = (1 / 2) * v₀ ^ 2 := by
  refine ⟨?_, by rw [oneDimA1_zero_left]; field_simp [hc]⟩
  rw [oneDimA1_def]
  have hcalc : c ^ 2 * (x₀ + v₀ / c) ^ 2 / 2 - (1 / 2) * v₀ ^ 2 =
      (c ^ 2 / 2) * x₀ * (x₀ - (-2 * v₀ / c)) := by field_simp [hc]; ring
  constructor
  · intro heq
    have h0 : (c ^ 2 / 2) * x₀ * (x₀ - (-2 * v₀ / c)) = 0 := by linarith
    rcases mul_eq_zero.mp h0 with hleft | hright
    · rcases mul_eq_zero.mp hleft with hc2 | hx0
      · exact False.elim ((ne_of_gt (div_pos (sq_pos_of_ne_zero hc) zero_lt_two)) hc2)
      · exact Or.inl hx0
    · exact Or.inr (sub_eq_zero.mp hright)
  · rintro (rfl | rfl)
    · linarith [show (c ^ 2 / 2) * 0 * (0 - (-2 * v₀ / c)) = 0 by ring]
    · linarith [show (c ^ 2 / 2) * (-2 * v₀ / c) * ((-2 * v₀ / c) - (-2 * v₀ / c)) = 0 by ring]

/-- Concrete non-stationary counterexample for nonzero initial displacement: at
$(c, x_0, v_0) = (1, 1, 1)$, we have $c > 0$ and $A_2 = -1 \ne 0$ (so `oneDimInvTime` inverts the
orbit everywhere), velocity decays to $0$ with kinetic energy loss $1 / 2$, and the conservative
potential limit is $c^2 A_1^2 / 2 = 2 \ne 1 / 2$. -/
theorem oneDim_energyLoss_counterexample :
    let A₁ := oneDimA1 1 1 1; let A₂ := oneDimA2 1 1
    (0 : ℝ) < 1 ∧ A₂ ≠ 0 ∧ (∀ t : ℝ, oneDimInvTime 1 A₁ A₂ (oneDimSol 1 A₁ A₂ t) = t) ∧
      Tendsto (oneDimVel 1 A₂) atTop (𝓝 0) ∧
      Tendsto (fun t : ℝ ↦ oneDimPotential 1 A₁ (oneDimSol 1 A₁ A₂ t)) atTop (𝓝 2) ∧
      (1 / 2 : ℝ) * (oneDimVel 1 A₂ 0) ^ 2 - 0 = 1 / 2 ∧
      (1 : ℝ) ^ 2 * A₁ ^ 2 / 2 = 2 ∧
      (1 : ℝ) ^ 2 * A₁ ^ 2 / 2 ≠ (1 / 2 : ℝ) * (oneDimVel 1 A₂ 0) ^ 2 - 0 := by
  intro A₁ A₂; have hA2 : A₂ ≠ 0 := by simp [A₂, oneDimA2]
  have hpot : (1 : ℝ) ^ 2 * A₁ ^ 2 / 2 = 2 := by simp [A₁, oneDimA1]; norm_num
  have hlim := oneDim_tendsto_atTop zero_lt_one A₁ A₂
  exact ⟨zero_lt_one, hA2, fun t ↦ oneDimInvTime_oneDimSol one_ne_zero hA2 _ t,
    hlim.2.1, hpot ▸ hlim.2.2.2, by simp [A₂, oneDimVel, oneDimA2], hpot,
    by simp [A₁, A₂, oneDimVel, oneDimA1, oneDimA2]; norm_num⟩

end OneDim

/-! ### Part 2 — Two-dimensional analytical example -/

section TwoDim

/-- Exact $x$-component solution of the coupled 2D dissipative system. -/
noncomputable def twoDimSolX (x₀ vx₀ vy₀ t : ℝ) : ℝ :=
  -(vy₀ - vx₀ - 4 * x₀) / 4 + Real.exp (-2 * t) * (vy₀ - vx₀) / 4 + t * vy₀ / 2 + t * vx₀ / 2

/-- Definitional unfolding for `twoDimSolX`. -/
lemma twoDimSolX_def (x₀ vx₀ vy₀ t : ℝ) :
    twoDimSolX x₀ vx₀ vy₀ t = -(vy₀ - vx₀ - 4 * x₀) / 4 + Real.exp (-2 * t) * (vy₀ - vx₀) / 4 +
      t * vy₀ / 2 + t * vx₀ / 2 := by rfl

/-- Initial value of `twoDimSolX` at $t = 0$. -/
@[simp, grind =]
lemma twoDimSolX_zero (x₀ vx₀ vy₀ : ℝ) : twoDimSolX x₀ vx₀ vy₀ 0 = x₀ := by
  rw [twoDimSolX_def]; simp; ring

/-- Exact $y$-component solution of the coupled 2D dissipative system. -/
noncomputable def twoDimSolY (y₀ vx₀ vy₀ t : ℝ) : ℝ :=
  (vy₀ - vx₀ + 4 * y₀) / 4 - Real.exp (-2 * t) * (vy₀ - vx₀) / 4 + t * vy₀ / 2 + t * vx₀ / 2

/-- Definitional unfolding for `twoDimSolY`. -/
lemma twoDimSolY_def (y₀ vx₀ vy₀ t : ℝ) :
    twoDimSolY y₀ vx₀ vy₀ t = (vy₀ - vx₀ + 4 * y₀) / 4 - Real.exp (-2 * t) * (vy₀ - vx₀) / 4 +
      t * vy₀ / 2 + t * vx₀ / 2 := by rfl

/-- Initial value of `twoDimSolY` at $t = 0$. -/
@[simp, grind =]
lemma twoDimSolY_zero (y₀ vx₀ vy₀ : ℝ) : twoDimSolY y₀ vx₀ vy₀ 0 = y₀ := by
  rw [twoDimSolY_def]; simp; ring

/-- Exact $x$-velocity of `twoDimSolX`. -/
noncomputable def twoDimVelX (vx₀ vy₀ t : ℝ) : ℝ :=
  -Real.exp (-2 * t) * (vy₀ - vx₀) / 2 + (vy₀ + vx₀) / 2

/-- Definitional unfolding for `twoDimVelX`. -/
lemma twoDimVelX_def (vx₀ vy₀ t : ℝ) :
    twoDimVelX vx₀ vy₀ t = -Real.exp (-2 * t) * (vy₀ - vx₀) / 2 + (vy₀ + vx₀) / 2 := by rfl

/-- Initial value of `twoDimVelX` at $t = 0$. -/
@[simp, grind =]
lemma twoDimVelX_zero (vx₀ vy₀ : ℝ) : twoDimVelX vx₀ vy₀ 0 = vx₀ := by
  rw [twoDimVelX_def]; simp; ring

/-- Exact $y$-velocity of `twoDimSolY`. -/
noncomputable def twoDimVelY (vx₀ vy₀ t : ℝ) : ℝ :=
  Real.exp (-2 * t) * (vy₀ - vx₀) / 2 + (vy₀ + vx₀) / 2

/-- Definitional unfolding for `twoDimVelY`. -/
lemma twoDimVelY_def (vx₀ vy₀ t : ℝ) :
    twoDimVelY vx₀ vy₀ t = Real.exp (-2 * t) * (vy₀ - vx₀) / 2 + (vy₀ + vx₀) / 2 := by rfl

/-- Initial value of `twoDimVelY` at $t = 0$. -/
@[simp, grind =]
lemma twoDimVelY_zero (vx₀ vy₀ : ℝ) : twoDimVelY vx₀ vy₀ 0 = vy₀ := by
  rw [twoDimVelY_def]; simp; ring

/-- Derivative of `twoDimSolX` is `twoDimVelX`. -/
theorem hasDerivAt_twoDimSolX (x₀ vx₀ vy₀ t : ℝ) :
    HasDerivAt (twoDimSolX x₀ vx₀ vy₀) (twoDimVelX vx₀ vy₀ t) t := by
  have h1 := ((hasDerivAt_exp_const_mul (-2) t).mul_const (vy₀ - vx₀)).div_const 4
  have h2 : HasDerivAt (fun s : ℝ ↦ s * vy₀ / 2) (vy₀ / 2) t := by
    simpa only [one_mul] using ((hasDerivAt_id' t).mul_const vy₀).div_const 2
  have h3 : HasDerivAt (fun s : ℝ ↦ s * vx₀ / 2) (vx₀ / 2) t := by
    simpa only [one_mul] using ((hasDerivAt_id' t).mul_const vx₀).div_const 2
  have hsum :=
    (((hasDerivAt_const t (-(vy₀ - vx₀ - 4 * x₀) / 4)).fun_add h1).fun_add h2).fun_add h3
  rwa [show 0 + (-2 * Real.exp (-2 * t)) * (vy₀ - vx₀) / 4 + vy₀ / 2 + vx₀ / 2 =
      twoDimVelX vx₀ vy₀ t by rw [twoDimVelX_def]; ring] at hsum

/-- Derivative of `twoDimSolY` is `twoDimVelY`. -/
theorem hasDerivAt_twoDimSolY (y₀ vx₀ vy₀ t : ℝ) :
    HasDerivAt (twoDimSolY y₀ vx₀ vy₀) (twoDimVelY vx₀ vy₀ t) t := by
  have h1 := ((hasDerivAt_exp_const_mul (-2) t).mul_const (vy₀ - vx₀)).div_const 4
  have h2 : HasDerivAt (fun s : ℝ ↦ s * vy₀ / 2) (vy₀ / 2) t := by
    simpa only [one_mul] using ((hasDerivAt_id' t).mul_const vy₀).div_const 2
  have h3 : HasDerivAt (fun s : ℝ ↦ s * vx₀ / 2) (vx₀ / 2) t := by
    simpa only [one_mul] using ((hasDerivAt_id' t).mul_const vx₀).div_const 2
  have hsum :=
    (((hasDerivAt_const t ((vy₀ - vx₀ + 4 * y₀) / 4)).fun_sub h1).fun_add h2).fun_add h3
  rwa [show 0 - (-2 * Real.exp (-2 * t)) * (vy₀ - vx₀) / 4 + vy₀ / 2 + vx₀ / 2 =
      twoDimVelY vx₀ vy₀ t by rw [twoDimVelY_def]; ring] at hsum

/-- Derivative of `twoDimVelX`. -/
theorem hasDerivAt_twoDimVelX (vx₀ vy₀ t : ℝ) :
    HasDerivAt (twoDimVelX vx₀ vy₀) (Real.exp (-2 * t) * (vy₀ - vx₀)) t := by
  have hsum := ((((hasDerivAt_exp_const_mul (-2) t).neg).mul_const (vy₀ - vx₀)).div_const 2).fun_add
    (hasDerivAt_const t ((vy₀ + vx₀) / 2))
  rwa [show -(-2 * Real.exp (-2 * t)) * (vy₀ - vx₀) / 2 + 0 =
      Real.exp (-2 * t) * (vy₀ - vx₀) by ring] at hsum

/-- Derivative of `twoDimVelY`. -/
theorem hasDerivAt_twoDimVelY (vx₀ vy₀ t : ℝ) :
    HasDerivAt (twoDimVelY vx₀ vy₀) (-Real.exp (-2 * t) * (vy₀ - vx₀)) t := by
  have hsum := (((hasDerivAt_exp_const_mul (-2) t).mul_const (vy₀ - vx₀)).div_const 2).fun_add
    (hasDerivAt_const t ((vy₀ + vx₀) / 2))
  rwa [show (-2 * Real.exp (-2 * t)) * (vy₀ - vx₀) / 2 + 0 =
      -Real.exp (-2 * t) * (vy₀ - vx₀) by ring] at hsum

/-- `(twoDimSolX, twoDimSolY)` solves the coupled 2D dissipative initial value problem. -/
theorem twoDimSol_solves_ivp (x₀ y₀ vx₀ vy₀ : ℝ) :
    twoDimSolX x₀ vx₀ vy₀ 0 = x₀ ∧ twoDimSolY y₀ vx₀ vy₀ 0 = y₀ ∧
      deriv (twoDimSolX x₀ vx₀ vy₀) 0 = vx₀ ∧ deriv (twoDimSolY y₀ vx₀ vy₀) 0 = vy₀ ∧
      (∀ t : ℝ, deriv (deriv (twoDimSolX x₀ vx₀ vy₀)) t +
          deriv (twoDimSolX x₀ vx₀ vy₀) t - deriv (twoDimSolY y₀ vx₀ vy₀) t = 0 ∧
        deriv (deriv (twoDimSolY y₀ vx₀ vy₀)) t -
          deriv (twoDimSolX x₀ vx₀ vy₀) t + deriv (twoDimSolY y₀ vx₀ vy₀) t = 0) := by
  have hdx : deriv (twoDimSolX x₀ vx₀ vy₀) = twoDimVelX vx₀ vy₀ :=
    funext fun t ↦ (hasDerivAt_twoDimSolX x₀ vx₀ vy₀ t).deriv
  have hdy : deriv (twoDimSolY y₀ vx₀ vy₀) = twoDimVelY vx₀ vy₀ :=
    funext fun t ↦ (hasDerivAt_twoDimSolY y₀ vx₀ vy₀ t).deriv
  refine ⟨twoDimSolX_zero x₀ vx₀ vy₀, twoDimSolY_zero y₀ vx₀ vy₀,
    by rw [hdx, twoDimVelX_zero], by rw [hdy, twoDimVelY_zero], fun t ↦ ?_⟩
  rw [hdx, hdy, (hasDerivAt_twoDimVelX vx₀ vy₀ t).deriv,
    (hasDerivAt_twoDimVelY vx₀ vy₀ t).deriv, twoDimVelX_def, twoDimVelY_def]
  exact ⟨by ring, by ring⟩

/-- Global uniqueness for the two-dimensional coupled dissipative initial value problem. -/
theorem twoDimSol_ivp_unique {x y : ℝ → ℝ} {x₀ y₀ vx₀ vy₀ : ℝ}
    (hx₁ : Differentiable ℝ x) (hx₂ : Differentiable ℝ (deriv x))
    (hy₁ : Differentiable ℝ y) (hy₂ : Differentiable ℝ (deriv y))
    (hode1 : ∀ t : ℝ, deriv (deriv x) t + deriv x t - deriv y t = 0)
    (hode2 : ∀ t : ℝ, deriv (deriv y) t - deriv x t + deriv y t = 0)
    (hx0 : x 0 = x₀) (hy0 : y 0 = y₀) (hvx0 : deriv x 0 = vx₀) (hvy0 : deriv y 0 = vy₀)
    (t : ℝ) :
    x t = twoDimSolX x₀ vx₀ vy₀ t ∧ y t = twoDimSolY y₀ vx₀ vy₀ t := by
  let sfun : ℝ → ℝ := fun s ↦ deriv x s + deriv y s
  let dfun : ℝ → ℝ := fun s ↦ deriv x s - deriv y s
  have hs_deriv : ∀ s : ℝ, HasDerivAt sfun 0 s := fun s ↦ by
    have hsum := (hx₂ s).hasDerivAt.fun_add (hy₂ s).hasDerivAt
    rwa [show deriv (deriv x) s + deriv (deriv y) s = 0 by linarith [hode1 s, hode2 s]] at hsum
  have hs_const : ∀ s : ℝ, sfun s = vx₀ + vy₀ := fun s ↦ by
    simpa [sfun, hvx0, hvy0] using is_const_of_deriv_eq_zero
      (fun r ↦ (hs_deriv r).differentiableAt) (fun r ↦ (hs_deriv r).deriv) s 0
  have hd_ode : ∀ s : ℝ, deriv dfun s + 2 * dfun s = 0 := fun s ↦ by
    rw [((hx₂ s).hasDerivAt.fun_sub (hy₂ s).hasDerivAt).deriv]
    dsimp only [dfun]; linarith [hode1 s, hode2 s]
  have hd_val : ∀ s : ℝ, dfun s = (vx₀ - vy₀) * Real.exp (-2 * s) := fun s ↦ by
    simpa [dfun, hvx0, hvy0] using eq_mul_exp_of_deriv_add_mul_eq_zero (hx₂.sub hy₂) hd_ode s
  have hvx_eq : ∀ s : ℝ, deriv x s = twoDimVelX vx₀ vy₀ s := fun s ↦ by
    have h1 := hs_const s; have h2 := hd_val s
    dsimp only [sfun, dfun] at h1 h2; rw [twoDimVelX_def]; linarith
  have hvy_eq : ∀ s : ℝ, deriv y s = twoDimVelY vx₀ vy₀ s := fun s ↦ by
    have h1 := hs_const s; have h2 := hd_val s
    dsimp only [sfun, dfun] at h1 h2; rw [twoDimVelY_def]; linarith
  have hx_zero : ∀ s : ℝ, HasDerivAt (fun r : ℝ ↦ x r - twoDimSolX x₀ vx₀ vy₀ r) 0 s := fun s ↦ by
    have h1 : HasDerivAt x (twoDimVelX vx₀ vy₀ s) s := hvx_eq s ▸ (hx₁ s).hasDerivAt
    exact (sub_self (twoDimVelX vx₀ vy₀ s)) ▸ h1.fun_sub (hasDerivAt_twoDimSolX x₀ vx₀ vy₀ s)
  have hy_zero : ∀ s : ℝ, HasDerivAt (fun r : ℝ ↦ y r - twoDimSolY y₀ vx₀ vy₀ r) 0 s := fun s ↦ by
    have h1 : HasDerivAt y (twoDimVelY vx₀ vy₀ s) s := hvy_eq s ▸ (hy₁ s).hasDerivAt
    exact (sub_self (twoDimVelY vx₀ vy₀ s)) ▸ h1.fun_sub (hasDerivAt_twoDimSolY y₀ vx₀ vy₀ s)
  have hx_const := is_const_of_deriv_eq_zero (fun r ↦ (hx_zero r).differentiableAt)
    (fun r ↦ (hx_zero r).deriv) t 0
  have hy_const := is_const_of_deriv_eq_zero (fun r ↦ (hy_zero r).differentiableAt)
    (fun r ↦ (hy_zero r).deriv) t 0
  rw [hx0, twoDimSolX_zero, sub_self] at hx_const
  rw [hy0, twoDimSolY_zero, sub_self] at hy_const
  exact ⟨by linarith, by linarith⟩

/-- Simplified $x$-trajectory under zero total initial velocity $v_{x0} + v_{y0} = 0$. -/
noncomputable def twoDimSimpX (x₀ vx₀ vy₀ t : ℝ) : ℝ :=
  -(vy₀ - vx₀ - 4 * x₀) / 4 + Real.exp (-2 * t) * (vy₀ - vx₀) / 4

/-- Definitional unfolding for `twoDimSimpX`. -/
lemma twoDimSimpX_def (x₀ vx₀ vy₀ t : ℝ) :
    twoDimSimpX x₀ vx₀ vy₀ t = -(vy₀ - vx₀ - 4 * x₀) / 4 + Real.exp (-2 * t) * (vy₀ - vx₀) / 4 := by
  rfl

/-- Simplified $y$-trajectory under zero total initial velocity $v_{x0} + v_{y0} = 0$. -/
noncomputable def twoDimSimpY (y₀ vx₀ vy₀ t : ℝ) : ℝ :=
  (vy₀ - vx₀ + 4 * y₀) / 4 - Real.exp (-2 * t) * (vy₀ - vx₀) / 4

/-- Definitional unfolding for `twoDimSimpY`. -/
lemma twoDimSimpY_def (y₀ vx₀ vy₀ t : ℝ) :
    twoDimSimpY y₀ vx₀ vy₀ t = (vy₀ - vx₀ + 4 * y₀) / 4 - Real.exp (-2 * t) * (vy₀ - vx₀) / 4 := by
  rfl

/-- Simplified $x$-velocity under $v_{x0} + v_{y0} = 0$. -/
noncomputable def twoDimSimpVX (vx₀ vy₀ t : ℝ) : ℝ := -Real.exp (-2 * t) * (vy₀ - vx₀) / 2

/-- Definitional unfolding for `twoDimSimpVX`. -/
lemma twoDimSimpVX_def (vx₀ vy₀ t : ℝ) :
    twoDimSimpVX vx₀ vy₀ t = -Real.exp (-2 * t) * (vy₀ - vx₀) / 2 := by rfl

/-- Simplified $y$-velocity under $v_{x0} + v_{y0} = 0$. -/
noncomputable def twoDimSimpVY (vx₀ vy₀ t : ℝ) : ℝ := Real.exp (-2 * t) * (vy₀ - vx₀) / 2

/-- Definitional unfolding for `twoDimSimpVY`. -/
lemma twoDimSimpVY_def (vx₀ vy₀ t : ℝ) :
    twoDimSimpVY vx₀ vy₀ t = Real.exp (-2 * t) * (vy₀ - vx₀) / 2 := by rfl

/-- Under $v_{x0} + v_{y0} = 0$, `(twoDimSolX, twoDimSolY)` and `(twoDimVelX, twoDimVelY)` reduce to
`(twoDimSimpX, twoDimSimpY)` and `(twoDimSimpVX, twoDimSimpVY)`. -/
theorem twoDimSimp_eq_twoDimSol {vx₀ vy₀ : ℝ} (hsum : vx₀ + vy₀ = 0) (x₀ y₀ t : ℝ) :
    twoDimSolX x₀ vx₀ vy₀ t = twoDimSimpX x₀ vx₀ vy₀ t ∧
      twoDimSolY y₀ vx₀ vy₀ t = twoDimSimpY y₀ vx₀ vy₀ t ∧
      twoDimVelX vx₀ vy₀ t = twoDimSimpVX vx₀ vy₀ t ∧
      twoDimVelY vx₀ vy₀ t = twoDimSimpVY vx₀ vy₀ t := by
  have hvy : vy₀ = -vx₀ := by linarith
  exact ⟨by rw [twoDimSolX_def, twoDimSimpX_def, hvy]; ring,
    by rw [twoDimSolY_def, twoDimSimpY_def, hvy]; ring,
    by rw [twoDimVelX_def, twoDimSimpVX_def, hvy]; ring,
    by rw [twoDimVelY_def, twoDimSimpVY_def, hvy]; ring⟩

/-- Derivative of `twoDimSimpX` is `twoDimSimpVX`. -/
theorem hasDerivAt_twoDimSimpX (x₀ vx₀ vy₀ t : ℝ) :
    HasDerivAt (twoDimSimpX x₀ vx₀ vy₀) (twoDimSimpVX vx₀ vy₀ t) t := by
  have hsum := (hasDerivAt_const t (-(vy₀ - vx₀ - 4 * x₀) / 4)).fun_add
    (((hasDerivAt_exp_const_mul (-2) t).mul_const (vy₀ - vx₀)).div_const 4)
  rwa [show 0 + (-2 * Real.exp (-2 * t)) * (vy₀ - vx₀) / 4 =
      twoDimSimpVX vx₀ vy₀ t by rw [twoDimSimpVX_def]; ring] at hsum

/-- Derivative of `twoDimSimpY` is `twoDimSimpVY`. -/
theorem hasDerivAt_twoDimSimpY (y₀ vx₀ vy₀ t : ℝ) :
    HasDerivAt (twoDimSimpY y₀ vx₀ vy₀) (twoDimSimpVY vx₀ vy₀ t) t := by
  have hsum := (hasDerivAt_const t ((vy₀ - vx₀ + 4 * y₀) / 4)).fun_sub
    (((hasDerivAt_exp_const_mul (-2) t).mul_const (vy₀ - vx₀)).div_const 4)
  rwa [show 0 - (-2 * Real.exp (-2 * t)) * (vy₀ - vx₀) / 4 =
      twoDimSimpVY vx₀ vy₀ t by rw [twoDimSimpVY_def]; ring] at hsum

/-- Derivative of `twoDimSimpVX`. -/
theorem hasDerivAt_twoDimSimpVX (vx₀ vy₀ t : ℝ) :
    HasDerivAt (twoDimSimpVX vx₀ vy₀) (Real.exp (-2 * t) * (vy₀ - vx₀)) t := by
  have h1 := (((hasDerivAt_exp_const_mul (-2) t).neg).mul_const (vy₀ - vx₀)).div_const 2
  rwa [show -(-2 * Real.exp (-2 * t)) * (vy₀ - vx₀) / 2 =
      Real.exp (-2 * t) * (vy₀ - vx₀) by ring] at h1

/-- Derivative of `twoDimSimpVY`. -/
theorem hasDerivAt_twoDimSimpVY (vx₀ vy₀ t : ℝ) :
    HasDerivAt (twoDimSimpVY vx₀ vy₀) (-Real.exp (-2 * t) * (vy₀ - vx₀)) t := by
  have h1 := ((hasDerivAt_exp_const_mul (-2) t).mul_const (vy₀ - vx₀)).div_const 2
  rwa [show (-2 * Real.exp (-2 * t)) * (vy₀ - vx₀) / 2 =
      -Real.exp (-2 * t) * (vy₀ - vx₀) by ring] at h1

/-- Inverse time function $t(x)$ along the zero-total-velocity 2D orbit. -/
noncomputable def twoDimInvTimeX (x₀ vx₀ vy₀ x : ℝ) : ℝ :=
  -(1 / 2) * Real.log ((4 / (vy₀ - vx₀)) * (x - x₀) + 1)

/-- Definitional unfolding for `twoDimInvTimeX`. -/
lemma twoDimInvTimeX_def (x₀ vx₀ vy₀ x : ℝ) :
    twoDimInvTimeX x₀ vx₀ vy₀ x = -(1 / 2) * Real.log ((4 / (vy₀ - vx₀)) * (x - x₀) + 1) := by rfl

/-- Inverse time function $t(y)$ along the zero-total-velocity 2D orbit. -/
noncomputable def twoDimInvTimeY (y₀ vx₀ vy₀ y : ℝ) : ℝ :=
  -(1 / 2) * Real.log (-(4 / (vy₀ - vx₀)) * (y - y₀) + 1)

/-- Definitional unfolding for `twoDimInvTimeY`. -/
lemma twoDimInvTimeY_def (y₀ vx₀ vy₀ y : ℝ) :
    twoDimInvTimeY y₀ vx₀ vy₀ y = -(1 / 2) * Real.log (-(4 / (vy₀ - vx₀)) * (y - y₀) + 1) := by
  rfl

/-- Along `(twoDimSimpX, twoDimSimpY)` with $v_{y0} - v_{x0} \ne 0$, both logarithm arguments equal
$e^{-2 t} > 0$, guarding `Real.log`, and `twoDimInvTimeX`, `twoDimInvTimeY` invert the position
components. -/
theorem twoDimInvTime_along_simp {vx₀ vy₀ : ℝ} (hdiff : vy₀ - vx₀ ≠ 0) (x₀ y₀ t : ℝ) :
    (4 / (vy₀ - vx₀)) * (twoDimSimpX x₀ vx₀ vy₀ t - x₀) + 1 = Real.exp (-2 * t) ∧
      0 < (4 / (vy₀ - vx₀)) * (twoDimSimpX x₀ vx₀ vy₀ t - x₀) + 1 ∧
      -(4 / (vy₀ - vx₀)) * (twoDimSimpY y₀ vx₀ vy₀ t - y₀) + 1 = Real.exp (-2 * t) ∧
      0 < -(4 / (vy₀ - vx₀)) * (twoDimSimpY y₀ vx₀ vy₀ t - y₀) + 1 ∧
      twoDimInvTimeX x₀ vx₀ vy₀ (twoDimSimpX x₀ vx₀ vy₀ t) = t ∧
      twoDimInvTimeY y₀ vx₀ vy₀ (twoDimSimpY y₀ vx₀ vy₀ t) = t := by
  have hx_exp : (4 / (vy₀ - vx₀)) * (twoDimSimpX x₀ vx₀ vy₀ t - x₀) + 1 = Real.exp (-2 * t) := by
    rw [twoDimSimpX_def]; field_simp [hdiff]; ring
  have hy_exp : -(4 / (vy₀ - vx₀)) * (twoDimSimpY y₀ vx₀ vy₀ t - y₀) + 1 = Real.exp (-2 * t) := by
    rw [twoDimSimpY_def]; field_simp [hdiff]; ring
  exact ⟨hx_exp, hx_exp ▸ Real.exp_pos (-2 * t), hy_exp, hy_exp ▸ Real.exp_pos (-2 * t),
    by rw [twoDimInvTimeX_def, hx_exp, Real.log_exp]; ring,
    by rw [twoDimInvTimeY_def, hy_exp, Real.log_exp]; ring⟩

/-- Right-inverse identities for `twoDimInvTimeX` and `twoDimInvTimeY` on their positive logarithm
domains when $v_{y0} - v_{x0} \ne 0$. -/
theorem twoDimSimp_twoDimInvTime {vx₀ vy₀ x₀ y₀ x y : ℝ} (hdiff : vy₀ - vx₀ ≠ 0)
    (hx : 0 < (4 / (vy₀ - vx₀)) * (x - x₀) + 1)
    (hy : 0 < -(4 / (vy₀ - vx₀)) * (y - y₀) + 1) :
    twoDimSimpX x₀ vx₀ vy₀ (twoDimInvTimeX x₀ vx₀ vy₀ x) = x ∧
      twoDimSimpY y₀ vx₀ vy₀ (twoDimInvTimeY y₀ vx₀ vy₀ y) = y := by
  constructor
  · rw [twoDimSimpX_def, twoDimInvTimeX_def,
      show -2 * (-(1 / 2) * Real.log ((4 / (vy₀ - vx₀)) * (x - x₀) + 1)) =
        Real.log ((4 / (vy₀ - vx₀)) * (x - x₀) + 1) by ring, Real.exp_log hx]
    field_simp [hdiff]; ring
  · rw [twoDimSimpY_def, twoDimInvTimeY_def,
      show -2 * (-(1 / 2) * Real.log (-(4 / (vy₀ - vx₀)) * (y - y₀) + 1)) =
        Real.log (-(4 / (vy₀ - vx₀)) * (y - y₀) + 1) by ring, Real.exp_log hy]
    field_simp [hdiff]; ring

/-- All four velocity--position relations along the zero-total-velocity 2D trajectory $\gamma$. -/
theorem twoDimSimp_vel_pos_relations (x₀ y₀ vx₀ vy₀ t : ℝ) :
    twoDimSimpVX vx₀ vy₀ t = -2 * twoDimSimpX x₀ vx₀ vy₀ t - (vy₀ - vx₀) / 2 + 2 * x₀ ∧
      twoDimSimpVX vx₀ vy₀ t = 2 * twoDimSimpY y₀ vx₀ vy₀ t - (vy₀ - vx₀) / 2 - 2 * y₀ ∧
      twoDimSimpVY vx₀ vy₀ t = -2 * twoDimSimpY y₀ vx₀ vy₀ t + (vy₀ - vx₀) / 2 + 2 * y₀ ∧
      twoDimSimpVY vx₀ vy₀ t = 2 * twoDimSimpX x₀ vx₀ vy₀ t + (vy₀ - vx₀) / 2 - 2 * x₀ := by
  rw [twoDimSimpVX_def, twoDimSimpVY_def, twoDimSimpX_def, twoDimSimpY_def]
  exact ⟨by ring, by ring, by ring, by ring⟩

/-- First conservative force component $\mathcal{F}_1(x) = -4 x - (v_{y0} - v_{x0}) + 4 x_0$. -/
def twoDimConsForce1 (x₀ vx₀ vy₀ x : ℝ) : ℝ := -4 * x - (vy₀ - vx₀) + 4 * x₀

/-- Definitional unfolding for `twoDimConsForce1`. -/
lemma twoDimConsForce1_def (x₀ vx₀ vy₀ x : ℝ) :
    twoDimConsForce1 x₀ vx₀ vy₀ x = -4 * x - (vy₀ - vx₀) + 4 * x₀ := by rfl

/-- Second conservative force component $\mathcal{F}_2(y) = -4 y + (v_{y0} - v_{x0}) + 4 y_0$. -/
def twoDimConsForce2 (y₀ vx₀ vy₀ y : ℝ) : ℝ := -4 * y + (vy₀ - vx₀) + 4 * y₀

/-- Definitional unfolding for `twoDimConsForce2`. -/
lemma twoDimConsForce2_def (y₀ vx₀ vy₀ y : ℝ) :
    twoDimConsForce2 y₀ vx₀ vy₀ y = -4 * y + (vy₀ - vx₀) + 4 * y₀ := by rfl

/-- Along the zero-total-velocity 2D trajectory $\gamma$, the dissipative coupling terms
$F_1 = \dot{x} - \dot{y}$ and $F_2 = -\dot{x} + \dot{y}$ agree identically with
`twoDimConsForce1` and `twoDimConsForce2`. -/
theorem twoDimDissipative_eq_twoDimConsForce (x₀ y₀ vx₀ vy₀ t : ℝ) :
    twoDimSimpVX vx₀ vy₀ t - twoDimSimpVY vx₀ vy₀ t =
        twoDimConsForce1 x₀ vx₀ vy₀ (twoDimSimpX x₀ vx₀ vy₀ t) ∧
      -twoDimSimpVX vx₀ vy₀ t + twoDimSimpVY vx₀ vy₀ t =
        twoDimConsForce2 y₀ vx₀ vy₀ (twoDimSimpY y₀ vx₀ vy₀ t) := by
  rw [twoDimSimpVX_def, twoDimSimpVY_def, twoDimConsForce1_def, twoDimConsForce2_def,
    twoDimSimpX_def, twoDimSimpY_def]
  exact ⟨by ring, by ring⟩

/-- Curl-free condition $\partial \mathcal{F}_1 / \partial y = 0 = \partial \mathcal{F}_2 /
\partial x$ on $\mathbb{R}^2$. -/
theorem twoDimConsForce_mixed_partials_zero (x₀ y₀ vx₀ vy₀ x y : ℝ) :
    deriv (fun _ : ℝ ↦ twoDimConsForce1 x₀ vx₀ vy₀ x) y = 0 ∧
      deriv (fun _ : ℝ ↦ twoDimConsForce2 y₀ vx₀ vy₀ y) x = 0 :=
  ⟨deriv_const y _, deriv_const x _⟩

/-- `(twoDimSimpX, twoDimSimpY)` satisfies the substituting two-dimensional conservative system
$\ddot{x} = -\mathcal{F}_1(x) = 4 x + (v_{y0} - v_{x0}) - 4 x_0$,
$\ddot{y} = -\mathcal{F}_2(y) = 4 y - (v_{y0} - v_{x0}) - 4 y_0$. -/
theorem twoDimSimp_solves_conservative (x₀ y₀ vx₀ vy₀ t : ℝ) :
    -twoDimConsForce1 x₀ vx₀ vy₀ (twoDimSimpX x₀ vx₀ vy₀ t) =
        4 * twoDimSimpX x₀ vx₀ vy₀ t + (vy₀ - vx₀) - 4 * x₀ ∧
      -twoDimConsForce2 y₀ vx₀ vy₀ (twoDimSimpY y₀ vx₀ vy₀ t) =
        4 * twoDimSimpY y₀ vx₀ vy₀ t - (vy₀ - vx₀) - 4 * y₀ ∧
      deriv (deriv (twoDimSimpX x₀ vx₀ vy₀)) t =
        -twoDimConsForce1 x₀ vx₀ vy₀ (twoDimSimpX x₀ vx₀ vy₀ t) ∧
      deriv (deriv (twoDimSimpY y₀ vx₀ vy₀)) t =
        -twoDimConsForce2 y₀ vx₀ vy₀ (twoDimSimpY y₀ vx₀ vy₀ t) := by
  have hdx : deriv (twoDimSimpX x₀ vx₀ vy₀) = twoDimSimpVX vx₀ vy₀ :=
    funext fun s ↦ (hasDerivAt_twoDimSimpX x₀ vx₀ vy₀ s).deriv
  have hdy : deriv (twoDimSimpY y₀ vx₀ vy₀) = twoDimSimpVY vx₀ vy₀ :=
    funext fun s ↦ (hasDerivAt_twoDimSimpY y₀ vx₀ vy₀ s).deriv
  rw [hdx, hdy, (hasDerivAt_twoDimSimpVX vx₀ vy₀ t).deriv,
    (hasDerivAt_twoDimSimpVY vx₀ vy₀ t).deriv, twoDimConsForce1_def, twoDimConsForce2_def,
    twoDimSimpX_def, twoDimSimpY_def]
  exact ⟨by ring, by ring, by ring, by ring⟩

/-- Conservative substituting force vector field on
$\mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,2)$. -/
noncomputable def twoDimConsForceVec (x₀ y₀ vx₀ vy₀ : ℝ)
    (q : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![twoDimConsForce1 x₀ vx₀ vy₀ (q.ofLp 0),
    twoDimConsForce2 y₀ vx₀ vy₀ (q.ofLp 1)]

/-- Definitional unfolding for `twoDimConsForceVec`. -/
lemma twoDimConsForceVec_def (x₀ y₀ vx₀ vy₀ : ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    twoDimConsForceVec x₀ y₀ vx₀ vy₀ q =
      WithLp.toLp 2 ![twoDimConsForce1 x₀ vx₀ vy₀ (q.ofLp 0),
        twoDimConsForce2 y₀ vx₀ vy₀ (q.ofLp 1)] := by rfl

/-- Scalar potential $V(x, y)$ on $\mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,2)$ whose
Euclidean gradient is `twoDimConsForceVec`. -/
noncomputable def twoDimPotential (x₀ y₀ vx₀ vy₀ : ℝ) (q : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (-2 * (q.ofLp 0) ^ 2 + (-(vy₀ - vx₀) + 4 * x₀) * q.ofLp 0) +
    (-2 * (q.ofLp 1) ^ 2 + ((vy₀ - vx₀) + 4 * y₀) * q.ofLp 1)

/-- Definitional unfolding for `twoDimPotential`. -/
lemma twoDimPotential_def (x₀ y₀ vx₀ vy₀ : ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    twoDimPotential x₀ y₀ vx₀ vy₀ q =
      (-2 * (q.ofLp 0) ^ 2 + (-(vy₀ - vx₀) + 4 * x₀) * q.ofLp 0) +
        (-2 * (q.ofLp 1) ^ 2 + ((vy₀ - vx₀) + 4 * y₀) * q.ofLp 1) := by rfl

/-- `twoDimPotential` has Fréchet derivative $\langle \mathcal{F}(q), \cdot \rangle$ and Euclidean
gradient `twoDimConsForceVec` everywhere on
$\mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,2)$. -/
theorem hasGradientAt_twoDimPotential (x₀ y₀ vx₀ vy₀ : ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (twoDimPotential x₀ y₀ vx₀ vy₀)
        (innerSL ℝ (twoDimConsForceVec x₀ y₀ vx₀ vy₀ q)) q ∧
      ∇ (twoDimPotential x₀ y₀ vx₀ vy₀) q = twoDimConsForceVec x₀ y₀ vx₀ vy₀ q := by
  have hd0 : HasDerivAt (fun u : ℝ ↦ -2 * u ^ 2 + (-(vy₀ - vx₀) + 4 * x₀) * u)
      (twoDimConsForce1 x₀ vx₀ vy₀ (q.ofLp 0)) (q.ofLp 0) := by
    have h := hasDerivAt_quad_lin (-2) (-(vy₀ - vx₀) + 4 * x₀) (q.ofLp 0)
    rwa [show 2 * (-2 : ℝ) * q.ofLp 0 + (-(vy₀ - vx₀) + 4 * x₀) =
      twoDimConsForce1 x₀ vx₀ vy₀ (q.ofLp 0) by rw [twoDimConsForce1_def]; ring] at h
  have hd1 : HasDerivAt (fun u : ℝ ↦ -2 * u ^ 2 + ((vy₀ - vx₀) + 4 * y₀) * u)
      (twoDimConsForce2 y₀ vx₀ vy₀ (q.ofLp 1)) (q.ofLp 1) := by
    have h := hasDerivAt_quad_lin (-2) ((vy₀ - vx₀) + 4 * y₀) (q.ofLp 1)
    rwa [show 2 * (-2 : ℝ) * q.ofLp 1 + ((vy₀ - vx₀) + 4 * y₀) =
      twoDimConsForce2 y₀ vx₀ vy₀ (q.ofLp 1) by rw [twoDimConsForce2_def]; ring] at h
  have hf0 := hd0.comp_hasFDerivAt q (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
  have hf1 := hd1.comp_hasFDerivAt q (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
  have hsum := hf0.fun_add hf1
  have hclm : (twoDimConsForce1 x₀ vx₀ vy₀ (q.ofLp 0)) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
      (twoDimConsForce2 y₀ vx₀ vy₀ (q.ofLp 1)) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) =
      innerSL ℝ (twoDimConsForceVec x₀ y₀ vx₀ vy₀ q) := by
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp only [twoDimConsForceVec_def, add_apply, smul_apply, EuclideanSpace.proj,
      PiLp.proj_apply, innerSL_apply_apply, PiLp.inner_apply, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, RCLike.inner_apply,
      conj_trivial, smul_eq_mul]
    ring
  have hfd : HasFDerivAt (twoDimPotential x₀ y₀ vx₀ vy₀)
      (innerSL ℝ (twoDimConsForceVec x₀ y₀ vx₀ vy₀ q)) q := hclm ▸ hsum
  exact ⟨hfd, (hasGradientAt_iff_hasFDerivAt.mpr hfd).gradient⟩

/-- Conservative Hamiltonian $\hat{H}(q, p) = \frac{1}{2} \|p\|^2 + V(q)$ on the two-dimensional
cotangent phase space. -/
noncomputable def twoDimConsHamiltonian (x₀ y₀ vx₀ vy₀ : ℝ)
    (z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 2) * ⟪z.2, z.2⟫_ℝ + twoDimPotential x₀ y₀ vx₀ vy₀ z.1

/-- Definitional unfolding for `twoDimConsHamiltonian`. -/
lemma twoDimConsHamiltonian_def (x₀ y₀ vx₀ vy₀ : ℝ)
    (z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    twoDimConsHamiltonian x₀ y₀ vx₀ vy₀ z =
      (1 / 2) * ⟪z.2, z.2⟫_ℝ + twoDimPotential x₀ y₀ vx₀ vy₀ z.1 := by rfl

private lemma hasFDerivAt_half_inner_self {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (p : V) :
    HasFDerivAt (fun u : V ↦ (1 / 2 : ℝ) * ⟪u, u⟫_ℝ) (innerSL ℝ p) p := by
  have hid : HasFDerivAt (fun u : V ↦ u) (ContinuousLinearMap.id ℝ V) p := hasFDerivAt_id p
  have hmul := (hid.inner ℝ hid).const_mul (1 / 2 : ℝ)
  have hclm : (1 / 2 : ℝ) • ((fderivInnerCLM ℝ (p, p)).comp
      ((ContinuousLinearMap.id ℝ V).prod (ContinuousLinearMap.id ℝ V))) = innerSL ℝ p := by
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.coe_id', id_eq, fderivInnerCLM_apply, innerSL_apply_apply, smul_eq_mul,
      real_inner_comm v p]
    ring
  exact hclm ▸ hmul

private lemma hasDerivAt_euclideanSpace {n : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin n)} {v : EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (h : ∀ i : Fin n, HasDerivAt (fun s : ℝ ↦ (f s).ofLp i) (v.ofLp i) t) :
    HasDerivAt f v t := by
  have hpi : HasDerivAt (fun s : ℝ ↦ (f s).ofLp) v.ofLp t := hasDerivAt_pi.mpr h
  have hcomp : HasDerivAt ((WithLp.toLp 2) ∘ fun s : ℝ ↦ (f s).ofLp)
      ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).symm v.ofLp) t :=
    (PiLp.hasFDerivAt_toLp (𝕜 := ℝ) 2 (f t).ofLp).comp_hasDerivAt t hpi
  exact hcomp

/-- Canonical Hamiltonian vector field of `twoDimConsHamiltonian` is $(p, -\mathcal{F}(q))$, and
the zero-total-velocity trajectory $t \mapsto ((x(t), y(t)), (\dot{x}(t), \dot{y}(t)))$ solves
Hamilton's equations on $\mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,2) \times
\mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,2)$. -/
theorem twoDimSimp_solves_hamiltonian (x₀ y₀ vx₀ vy₀ : ℝ) :
    (∀ z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
      (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 2))).hamiltonianVectorField
        (twoDimConsHamiltonian x₀ y₀ vx₀ vy₀) z = (z.2, -twoDimConsForceVec x₀ y₀ vx₀ vy₀ z.1)) ∧
    (∀ t : ℝ, HasDerivAt
      (fun s : ℝ ↦ (WithLp.toLp 2 ![twoDimSimpX x₀ vx₀ vy₀ s, twoDimSimpY y₀ vx₀ vy₀ s],
        WithLp.toLp 2 ![twoDimSimpVX vx₀ vy₀ s, twoDimSimpVY vx₀ vy₀ s]))
      ((TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 2))).hamiltonianVectorField
        (twoDimConsHamiltonian x₀ y₀ vx₀ vy₀)
        (WithLp.toLp 2 ![twoDimSimpX x₀ vx₀ vy₀ t, twoDimSimpY y₀ vx₀ vy₀ t],
          WithLp.toLp 2 ![twoDimSimpVX vx₀ vy₀ t, twoDimSimpVY vx₀ vy₀ t])) t) := by
  have hvf : ∀ z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
      (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 2))).hamiltonianVectorField
        (twoDimConsHamiltonian x₀ y₀ vx₀ vy₀) z =
        (z.2, -twoDimConsForceVec x₀ y₀ vx₀ vy₀ z.1) := fun z ↦ by
    have hsum := ((hasFDerivAt_half_inner_self z.2).comp z (hasFDerivAt_snd (p := z))).fun_add
      ((hasGradientAt_twoDimPotential x₀ y₀ vx₀ vy₀ z.1).1.comp z (hasFDerivAt_fst (p := z)))
    have hclm : (innerSL ℝ z.2).comp (ContinuousLinearMap.snd ℝ _ _) +
        (innerSL ℝ (twoDimConsForceVec x₀ y₀ vx₀ vy₀ z.1)).comp (ContinuousLinearMap.fst ℝ _ _) =
        (innerSL ℝ (twoDimConsForceVec x₀ y₀ vx₀ vy₀ z.1)).coprod (innerSL ℝ z.2) := by
      refine ContinuousLinearMap.ext fun v ↦ ?_
      simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd',
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coprod_apply]; ring
    exact TauCeti.stdSymplecticForm_hamiltonianVectorField (hclm ▸ hsum)
  refine ⟨hvf, fun t ↦ ?_⟩
  rw [hvf]
  refine (hasDerivAt_euclideanSpace fun i ↦ ?_).prodMk (hasDerivAt_euclideanSpace fun i ↦ ?_)
  · fin_cases i
    · simpa using hasDerivAt_twoDimSimpX x₀ vx₀ vy₀ t
    · simpa using hasDerivAt_twoDimSimpY y₀ vx₀ vy₀ t
  · fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, PiLp.neg_apply,
        twoDimConsForceVec_def]
      exact (show Real.exp (-2 * t) * (vy₀ - vx₀) =
        -twoDimConsForce1 x₀ vx₀ vy₀ (twoDimSimpX x₀ vx₀ vy₀ t) by
        rw [twoDimConsForce1_def, twoDimSimpX_def]; ring) ▸ hasDerivAt_twoDimSimpVX vx₀ vy₀ t
    · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        PiLp.neg_apply, twoDimConsForceVec_def]
      exact (show -Real.exp (-2 * t) * (vy₀ - vx₀) =
        -twoDimConsForce2 y₀ vx₀ vy₀ (twoDimSimpY y₀ vx₀ vy₀ t) by
        rw [twoDimConsForce2_def, twoDimSimpY_def]; ring) ▸ hasDerivAt_twoDimSimpVY vx₀ vy₀ t

end TwoDim

/-! ### Part 3 — $n$-dimensional damped oscillator in vibration mechanics -/

section NDimOscillator

/-- Predicate stating that $(q, v, a)$ solves $\ddot{q}(t) + C \dot{q}(t) + K q(t) = 0$ on
$\mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,n)$. -/
def IsDampedOscillatorSol {n : ℕ} (C K : Matrix (Fin n) (Fin n) ℝ)
    (q v a : ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  (∀ t : ℝ, HasDerivAt q (v t) t) ∧
    (∀ t : ℝ, HasDerivAt v (a t) t) ∧
    (∀ t : ℝ, a t + C.toEuclideanLin (v t) + K.toEuclideanLin (q t) = 0)

/-- Definitional unfolding for `IsDampedOscillatorSol`. -/
lemma isDampedOscillatorSol_def {n : ℕ} (C K : Matrix (Fin n) (Fin n) ℝ)
    (q v a : ℝ → EuclideanSpace ℝ (Fin n)) :
    IsDampedOscillatorSol C K q v a ↔
      (∀ t : ℝ, HasDerivAt q (v t) t) ∧
        (∀ t : ℝ, HasDerivAt v (a t) t) ∧
        (∀ t : ℝ, a t + C.toEuclideanLin (v t) + K.toEuclideanLin (q t) = 0) := by rfl

/-- Equivalent diagonal substituting stiffness matrix
$\tilde{K}(q) = \mathrm{diagonal}\left(i \mapsto \sum_{l=1}^n \kappa_{il}(q_i)\right)$. -/
noncomputable def equivDiagStiffness {n : ℕ} (κ : Fin n → Fin n → ℝ → ℝ)
    (q : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun i ↦ ∑ l : Fin n, κ i l (q.ofLp i)

/-- Definitional unfolding for `equivDiagStiffness`. -/
lemma equivDiagStiffness_def {n : ℕ} (κ : Fin n → Fin n → ℝ → ℝ)
    (q : EuclideanSpace ℝ (Fin n)) :
    equivDiagStiffness κ q = Matrix.diagonal fun i ↦ ∑ l : Fin n, κ i l (q.ofLp i) := by rfl

/-- Diagonal entry of `equivDiagStiffness`. -/
@[simp, grind =]
lemma equivDiagStiffness_apply_same {n : ℕ} (κ : Fin n → Fin n → ℝ → ℝ)
    (q : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    equivDiagStiffness κ q i i = ∑ l : Fin n, κ i l (q.ofLp i) := by simp [equivDiagStiffness]

/-- Coordinate evaluation of `(equivDiagStiffness κ q).toEuclideanLin q`. -/
@[simp, grind =]
theorem equivDiagStiffness_toEuclideanLin_apply {n : ℕ} (κ : Fin n → Fin n → ℝ → ℝ)
    (q : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    ((equivDiagStiffness κ q).toEuclideanLin q).ofLp i =
      (∑ l : Fin n, κ i l (q.ofLp i)) * q.ofLp i := by
  simp [equivDiagStiffness, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]

/-- Along any curve $(q(t), v(t))$ satisfying $C_{il} v_l(t) = \kappa_{il}(q_i(t)) q_i(t)$, the
damping force $C v(t)$ equals $\tilde{K}(q(t)) q(t)$. -/
theorem damping_eq_equivDiagStiffness_along_orbit {n : ℕ}
    (C : Matrix (Fin n) (Fin n) ℝ) (κ : Fin n → Fin n → ℝ → ℝ)
    (q v : ℝ → EuclideanSpace ℝ (Fin n))
    (hκ : ∀ t : ℝ, ∀ i l : Fin n, C i l * (v t).ofLp l = κ i l ((q t).ofLp i) * (q t).ofLp i)
    (t : ℝ) :
    C.toEuclideanLin (v t) = (equivDiagStiffness κ (q t)).toEuclideanLin (q t) := by
  ext i
  rw [equivDiagStiffness_toEuclideanLin_apply, Finset.sum_mul]
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  exact Finset.sum_congr rfl fun l _ ↦ hκ t i l

/-- Path-independent substituting potential
$W_{\tilde{K}}(q) = \sum_{i=1}^n \int_0^{q_i} \left(\sum_{l=1}^n \kappa_{il}(u)\right) u \, du$. -/
noncomputable def oscillatorPotential {n : ℕ} (κ : Fin n → Fin n → ℝ → ℝ)
    (q : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin n, ∫ u in (0 : ℝ)..(q.ofLp i), (∑ l : Fin n, κ i l u) * u

/-- Definitional unfolding for `oscillatorPotential`. -/
lemma oscillatorPotential_def {n : ℕ} (κ : Fin n → Fin n → ℝ → ℝ)
    (q : EuclideanSpace ℝ (Fin n)) :
    oscillatorPotential κ q =
      ∑ i : Fin n, ∫ u in (0 : ℝ)..(q.ofLp i), (∑ l : Fin n, κ i l u) * u := by rfl

/-- Evaluation of `oscillatorPotential` at the origin $q = 0$. -/
@[simp, grind =]
lemma oscillatorPotential_zero {n : ℕ} (κ : Fin n → Fin n → ℝ → ℝ) :
    oscillatorPotential κ 0 = 0 := by simp [oscillatorPotential]

private lemma hasFDerivAt_oscillatorPotential_aux {n : ℕ} {κ : Fin n → Fin n → ℝ → ℝ}
    (hcont : ∀ i l : Fin n, Continuous (κ i l)) (q : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (oscillatorPotential κ)
      (innerSL ℝ ((equivDiagStiffness κ q).toEuclideanLin q)) q := by
  have hcoord : ∀ i : Fin n,
      HasFDerivAt (fun x : EuclideanSpace ℝ (Fin n) ↦
          ∫ u in (0 : ℝ)..(x.ofLp i), (∑ l : Fin n, κ i l u) * u)
        (((∑ l : Fin n, κ i l (q.ofLp i)) * q.ofLp i) •
          EuclideanSpace.proj (𝕜 := ℝ) i) q := fun i ↦ by
    have hci : Continuous (fun u : ℝ ↦ (∑ l : Fin n, κ i l u) * u) := by
      have hcsum : Continuous (fun u : ℝ ↦ ∑ l : Fin n, κ i l u) := by fun_prop
      exact hcsum.mul continuous_id
    have hftc := intervalIntegral.integral_hasDerivAt_right
      (hci.intervalIntegrable 0 (q.ofLp i))
      (hci.stronglyMeasurableAtFilter volume (𝓝 (q.ofLp i))) hci.continuousAt
    exact hftc.comp_hasFDerivAt q (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
  have hsum := HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦ hcoord i
  have hclm : (∑ i ∈ Finset.univ, ((∑ l : Fin n, κ i l (q.ofLp i)) * q.ofLp i) •
        EuclideanSpace.proj (𝕜 := ℝ) i) =
      innerSL ℝ ((equivDiagStiffness κ q).toEuclideanLin q) := by
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp only [innerSL_apply_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      equivDiagStiffness_toEuclideanLin_apply, sum_apply, smul_apply,
      EuclideanSpace.proj, PiLp.proj_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  exact hclm ▸ hsum

/-- When every $\kappa_{il}$ is continuous on $\mathbb{R}$, `oscillatorPotential κ` has Euclidean
gradient `(equivDiagStiffness κ q).toEuclideanLin q` and equals the path-independent work integral
$\int_0^q (\tilde{K}(u) u)^T \, du$ along every $C^1$ curve from $0$ to $q$. -/
theorem hasGradientAt_oscillatorPotential {n : ℕ} {κ : Fin n → Fin n → ℝ → ℝ}
    (hcont : ∀ i l : Fin n, Continuous (κ i l)) (q : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (oscillatorPotential κ)
        (innerSL ℝ ((equivDiagStiffness κ q).toEuclideanLin q)) q ∧
      ∇ (oscillatorPotential κ) q = (equivDiagStiffness κ q).toEuclideanLin q ∧
      ∀ (γ γ' : ℝ → EuclideanSpace ℝ (Fin n)),
        γ 0 = 0 → γ 1 = q →
        (∀ s : ℝ, HasDerivAt γ (γ' s) s) → Continuous γ' →
        (∫ s in (0 : ℝ)..1, ⟪(equivDiagStiffness κ (γ s)).toEuclideanLin (γ s), γ' s⟫_ℝ) =
          oscillatorPotential κ q := by
  have hfd := hasFDerivAt_oscillatorPotential_aux hcont q
  refine ⟨hfd, (hasGradientAt_iff_hasFDerivAt.mpr hfd).gradient, ?_⟩
  intro γ γ' hγ0 hγ1 hγd hγc
  have hcomp_deriv : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (oscillatorPotential κ ∘ γ)
        ⟪(equivDiagStiffness κ (γ s)).toEuclideanLin (γ s), γ' s⟫_ℝ s := fun s _ ↦
    (hasFDerivAt_oscillatorPotential_aux hcont (γ s)).comp_hasDerivAt s (hγd s)
  have hγ_diff : Differentiable ℝ γ := fun s ↦ (hγd s).differentiableAt
  have hγ_cont : Continuous γ := hγ_diff.continuous
  have hvec_cont : Continuous (fun s : ℝ ↦
      (equivDiagStiffness κ (γ s)).toEuclideanLin (γ s)) := by
    have hpi : Continuous (fun s : ℝ ↦
        ((equivDiagStiffness κ (γ s)).toEuclideanLin (γ s)).ofLp) := by
      refine continuous_pi fun i ↦ ?_
      have hci : Continuous (fun s : ℝ ↦ (γ s).ofLp i) :=
        (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hγ_cont
      have hsum_cont : Continuous (fun s : ℝ ↦ ∑ l : Fin n, κ i l ((γ s).ofLp i)) := by
        have hcomp_l : ∀ l : Fin n, Continuous (fun s : ℝ ↦ κ i l ((γ s).ofLp i)) :=
          fun l ↦ (hcont i l).comp hci
        fun_prop
      have hfun : (fun s : ℝ ↦ ((equivDiagStiffness κ (γ s)).toEuclideanLin (γ s)).ofLp i) =
          fun s : ℝ ↦ (∑ l : Fin n, κ i l ((γ s).ofLp i)) * (γ s).ofLp i :=
        funext fun s ↦ equivDiagStiffness_toEuclideanLin_apply κ (γ s) i
      rw [hfun]
      exact hsum_cont.mul hci
    exact (PiLp.continuous_toLp 2 _).comp hpi
  have hint : IntervalIntegrable
      (fun s : ℝ ↦ ⟪(equivDiagStiffness κ (γ s)).toEuclideanLin (γ s), γ' s⟫_ℝ) volume 0 1 :=
    (hvec_cont.inner hγc).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hcomp_deriv hint]
  simp [Function.comp_apply, hγ0, hγ1]

/-- Conservative Hamiltonian
$\hat{H}(q, p) = \frac{1}{2} \|p\|^2 + \frac{1}{2} \langle q, K q \rangle + W_{\tilde{K}}(q)$
on $\mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,n) \times
\mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,n)$. -/
noncomputable def oscillatorConsHamiltonian {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ)
    (κ : Fin n → Fin n → ℝ → ℝ)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / 2) * ⟪z.2, z.2⟫_ℝ + (1 / 2) * ⟪z.1, K.toEuclideanLin z.1⟫_ℝ +
    oscillatorPotential κ z.1

/-- Definitional unfolding for `oscillatorConsHamiltonian`. -/
lemma oscillatorConsHamiltonian_def {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ)
    (κ : Fin n → Fin n → ℝ → ℝ)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    oscillatorConsHamiltonian K κ z =
      (1 / 2) * ⟪z.2, z.2⟫_ℝ + (1 / 2) * ⟪z.1, K.toEuclideanLin z.1⟫_ℝ +
        oscillatorPotential κ z.1 := by rfl

private lemma inner_toEuclideanLin_symm {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ}
    (hK : K.IsSymm) (u v : EuclideanSpace ℝ (Fin n)) :
    ⟪u, K.toEuclideanLin v⟫_ℝ = ⟪K.toEuclideanLin u, v⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toEuclideanLin,
    Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  have h1 : (∑ i : Fin n, (∑ j : Fin n, K i j * v.ofLp j) * u.ofLp i) =
      ∑ i : Fin n, ∑ j : Fin n, K i j * v.ofLp j * u.ofLp i :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_mul Finset.univ _ _
  have h2 : (∑ j : Fin n, v.ofLp j * ∑ i : Fin n, K j i * u.ofLp i) =
      ∑ j : Fin n, ∑ i : Fin n, v.ofLp j * (K j i * u.ofLp i) :=
    Finset.sum_congr rfl fun j _ ↦ Finset.mul_sum Finset.univ _ _
  rw [h1, h2, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  have hij : K i j = K j i := by
    simpa [Matrix.transpose_apply] using congr_fun (congr_fun hK j) i
  rw [hij]; ring

private lemma hasFDerivAt_half_quad_symm {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ}
    (hK : K.IsSymm) (q : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun x : EuclideanSpace ℝ (Fin n) ↦ (1 / 2 : ℝ) * ⟪x, K.toEuclideanLin x⟫_ℝ)
      (innerSL ℝ (K.toEuclideanLin q)) q := by
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    K.toEuclideanLin.toContinuousLinearMap
  have hid : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin n) ↦ x)
    (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) q := hasFDerivAt_id q
  have hquad := (hid.inner ℝ L.hasFDerivAt).const_mul (1 / 2 : ℝ)
  have hclm : (1 / 2 : ℝ) • ((fderivInnerCLM ℝ (q, L q)).comp
      ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))).prod L)) =
      innerSL ℝ (K.toEuclideanLin q) := by
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.coe_id', id_eq, fderivInnerCLM_apply, innerSL_apply_apply, L, smul_eq_mul]
    change (1 / 2 : ℝ) * (⟪q, K.toEuclideanLin v⟫_ℝ + ⟪v, K.toEuclideanLin q⟫_ℝ) =
      ⟪K.toEuclideanLin q, v⟫_ℝ
    rw [inner_toEuclideanLin_symm hK q v, real_inner_comm v (K.toEuclideanLin q)]
    ring
  exact hclm ▸ hquad

private lemma hasFDerivAt_oscillatorConsHamiltonian {n : ℕ}
    {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.IsSymm)
    {κ : Fin n → Fin n → ℝ → ℝ} (hcont : ∀ i l : Fin n, Continuous (κ i l))
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (oscillatorConsHamiltonian K κ)
      ((innerSL ℝ ((K + equivDiagStiffness κ z.1).toEuclideanLin z.1)).coprod
        (innerSL ℝ z.2)) z := by
  have hp := (hasFDerivAt_half_inner_self z.2).comp z (hasFDerivAt_snd (p := z))
  have hqK := (hasFDerivAt_half_quad_symm hK z.1).comp z (hasFDerivAt_fst (p := z))
  have hqW := (hasFDerivAt_oscillatorPotential_aux hcont z.1).comp z (hasFDerivAt_fst (p := z))
  have hsum := (hp.fun_add hqK).fun_add hqW
  have hclm : ((innerSL ℝ z.2).comp
          (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))) +
        (innerSL ℝ (K.toEuclideanLin z.1)).comp
          (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))) +
      (innerSL ℝ ((equivDiagStiffness κ z.1).toEuclideanLin z.1)).comp
        (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))) =
      (innerSL ℝ ((K + equivDiagStiffness κ z.1).toEuclideanLin z.1)).coprod
        (innerSL ℝ z.2) := by
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp only [ContinuousLinearMap.coprod_apply, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', innerSL_apply_apply,
      LinearEquiv.map_add, LinearMap.add_apply, inner_add_left]
    ring
  exact hclm ▸ hsum

/-- Canonical Hamiltonian vector field of `oscillatorConsHamiltonian` when $K$ is symmetric and
every $\kappa_{il}$ is continuous: $X_{\hat{H}}(q, p) = (p, -(K + \tilde{K}(q)) q)$. -/
theorem hamiltonianVectorField_oscillatorConsHamiltonian {n : ℕ}
    {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.IsSymm)
    {κ : Fin n → Fin n → ℝ → ℝ} (hcont : ∀ i l : Fin n, Continuous (κ i l))
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))).hamiltonianVectorField
      (oscillatorConsHamiltonian K κ) z =
      (z.2, -((K + equivDiagStiffness κ z.1).toEuclideanLin z.1)) :=
  TauCeti.stdSymplecticForm_hamiltonianVectorField
    (hasFDerivAt_oscillatorConsHamiltonian hK hcont z)

/-- Main $n$-dimensional damped-to-conservative oscillator theorem: for any symmetric stiffness $K$,
damping $C$, continuous $\kappa_{il}$, and trajectory $(q, v, a)$ of $\ddot{q} + C \dot{q} + K q =
0$ satisfying $C_{il} v_l(t) = \kappa_{il}(q_i(t)) q_i(t)$ along the orbit, $q$ solves
$\ddot{q} + (K + \tilde{K}(q)) q = 0$, $(q, v)$ solves Hamilton's equations for
`oscillatorConsHamiltonian K κ`, and `oscillatorConsHamiltonian K κ (q t, v t)` is conserved. -/
theorem dampedOscillator_shares_hamiltonian_orbit {n : ℕ}
    {C K : Matrix (Fin n) (Fin n) ℝ} (hK : K.IsSymm)
    {κ : Fin n → Fin n → ℝ → ℝ} (hcont : ∀ i l : Fin n, Continuous (κ i l))
    {q v a : ℝ → EuclideanSpace ℝ (Fin n)}
    (hsol : IsDampedOscillatorSol C K q v a)
    (hκ : ∀ t : ℝ, ∀ i l : Fin n, C i l * (v t).ofLp l = κ i l ((q t).ofLp i) * (q t).ofLp i) :
    (∀ t : ℝ, a t + (K + equivDiagStiffness κ (q t)).toEuclideanLin (q t) = 0) ∧
      (∀ t : ℝ,
        HasDerivAt (fun s : ℝ ↦ (q s, v s))
          ((TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))).hamiltonianVectorField
            (oscillatorConsHamiltonian K κ) (q t, v t)) t) ∧
      (∀ t : ℝ, oscillatorConsHamiltonian K κ (q t, v t) =
        oscillatorConsHamiltonian K κ (q 0, v 0)) := by
  rcases hsol with ⟨hqd, hvd, hode⟩
  have hcons : ∀ t : ℝ, a t + (K + equivDiagStiffness κ (q t)).toEuclideanLin (q t) = 0 :=
    fun t ↦ by
      have hdamp := damping_eq_equivDiagStiffness_along_orbit C κ q v hκ t
      have h0 := hode t
      rw [hdamp] at h0
      rw [LinearEquiv.map_add, LinearMap.add_apply]
      abel_nf at h0 ⊢
      exact h0
  have hham : ∀ t : ℝ,
      HasDerivAt (fun s : ℝ ↦ (q s, v s))
        ((TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))).hamiltonianVectorField
          (oscillatorConsHamiltonian K κ) (q t, v t)) t := fun t ↦ by
    rw [hamiltonianVectorField_oscillatorConsHamiltonian hK hcont (q t, v t)]
    exact (hqd t).prodMk ((eq_neg_of_add_eq_zero_left (hcons t)) ▸ hvd t)
  refine ⟨hcons, hham, fun t ↦ ?_⟩
  exact (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin n)))
    |>.apply_eq_of_hasDerivWithinAt_hamiltonianVectorField
      isPreconnected_univ (fun s _ ↦ (hham s).hasDerivWithinAt)
      (fun s _ ↦ (hasFDerivAt_oscillatorConsHamiltonian hK hcont (q s, v s)).differentiableAt)
      (Set.mem_univ 0) (Set.mem_univ t)

/-- Concrete coupled two-degree-of-freedom witness ($n = 2$) with nonzero symmetric stiffness
$K = \begin{bmatrix} 2 & -1 \\ -1 & 2 \end{bmatrix}$ and nonzero coupled damping
$C = \begin{bmatrix} 3 & -1 \\ -1 & 3 \end{bmatrix}$ along $q(t) = (e^{-t}, 2 e^{-t})$. -/
theorem coupledTwoDimOscillator_witness :
    let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![3, -1], ![-1, 3]]
    let K : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, -1], ![-1, 2]]
    let κ : Fin 2 → Fin 2 → ℝ → ℝ := fun i l _ ↦
      if i = 0 then (if l = 0 then -3 else 2) else (if l = 0 then 1 / 2 else -3)
    let q : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦
      WithLp.toLp 2 ![Real.exp (-1 * t), 2 * Real.exp (-1 * t)]
    let v : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦
      WithLp.toLp 2 ![-Real.exp (-1 * t), -2 * Real.exp (-1 * t)]
    let a : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦
      WithLp.toLp 2 ![Real.exp (-1 * t), 2 * Real.exp (-1 * t)]
    C ≠ 0 ∧ K ≠ 0 ∧ K.IsSymm ∧ q 0 ≠ 0 ∧
      IsDampedOscillatorSol C K q v a ∧
      (∀ t : ℝ, ∀ i l : Fin 2, C i l * (v t).ofLp l = κ i l ((q t).ofLp i) * (q t).ofLp i) ∧
      (∀ t : ℝ,
        HasDerivAt (fun s : ℝ ↦ (q s, v s))
          ((TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 2))).hamiltonianVectorField
            (oscillatorConsHamiltonian K κ) (q t, v t)) t) ∧
      (∀ t : ℝ, oscillatorConsHamiltonian K κ (q t, v t) =
        oscillatorConsHamiltonian K κ (q 0, v 0)) := by
  intro C K κ q v a
  have hC_ne : C ≠ 0 := fun h0 ↦ by have h := congr_fun (congr_fun h0 0) 0; norm_num [C] at h
  have hK_ne : K ≠ 0 := fun h0 ↦ by have h := congr_fun (congr_fun h0 0) 0; norm_num [K] at h
  have hK_symm : K.IsSymm := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [K, Matrix.transpose_apply]
  have hq0_ne : q 0 ≠ 0 := fun h0 ↦ by
    have h00 : (q 0).ofLp 0 = 0 := by rw [h0]; rfl
    simp [q] at h00
  have hqd : ∀ t : ℝ, HasDerivAt q (v t) t := fun t ↦ by
    refine hasDerivAt_euclideanSpace fun i ↦ ?_
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, q, v, Matrix.cons_val_zero]
      exact (show (-1 : ℝ) * Real.exp (-1 * t) = -Real.exp (-1 * t) by ring) ▸
        hasDerivAt_exp_const_mul (-1) t
    · simp only [Fin.mk_one, Fin.isValue, q, v, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      exact (show (2 : ℝ) * (-1 * Real.exp (-1 * t)) = -2 * Real.exp (-1 * t) by ring) ▸
        (hasDerivAt_exp_const_mul (-1) t).const_mul 2
  have hvd : ∀ t : ℝ, HasDerivAt v (a t) t := fun t ↦ by
    refine hasDerivAt_euclideanSpace fun i ↦ ?_
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, v, a, Matrix.cons_val_zero]
      have h := (hasDerivAt_exp_const_mul (-1) t).fun_neg
      exact (show -((-1 : ℝ) * Real.exp (-1 * t)) = Real.exp (-1 * t) by ring) ▸ h
    · simp only [Fin.mk_one, Fin.isValue, v, a, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      exact (show (-2 : ℝ) * (-1 * Real.exp (-1 * t)) = 2 * Real.exp (-1 * t) by ring) ▸
        (hasDerivAt_exp_const_mul (-1) t).const_mul (-2)
  have hsol : IsDampedOscillatorSol C K q v a := by
    refine ⟨hqd, hvd, fun t ↦ ?_⟩
    ext i; fin_cases i <;>
      · simp only [PiLp.add_apply, PiLp.zero_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
          Matrix.mulVec, dotProduct, Fin.sum_univ_two, C, K, q, v, a, Fin.zero_eta, Fin.mk_one,
          Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one]
        ring
  have hκ : ∀ t : ℝ, ∀ i l : Fin 2, C i l * (v t).ofLp l = κ i l ((q t).ofLp i) * (q t).ofLp i :=
    fun t i l ↦ by
      fin_cases i <;> fin_cases l <;>
        · simp only [C, κ, q, v, Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.of_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, reduceIte,
            one_ne_zero]
          ring
  have hmain := dampedOscillator_shares_hamiltonian_orbit hK_symm (fun _ _ ↦ continuous_const)
    hsol hκ
  exact ⟨hC_ne, hK_ne, hK_symm, hq0_ne, hsol, hκ, hmain.2.1, hmain.2.2⟩

/-- Concrete two-degree-of-freedom counterexample ($n = 2$) demonstrating why the diagonal
stiffness formula must evaluate $\kappa_{il}$ at $q_i$ (`equivDiagStiffness`) rather than at $q_l$
as printed in $\sum_{l=1}^n \kappa_{il}(q_l)$: along $q(t) = (1 + e^{-2 t}, 2 + e^{-2 t})$,
evaluating $\kappa_{il}(q_l)$ fails both trajectory agreement with $C \dot{q}$ at $t = 0$ and the
curl-free symmetry condition at $(2, 3) \in (0, \infty)^2$. -/
theorem unindexedStiffness_counterexample :
    let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![1, 1]]
    let K : Matrix (Fin 2) (Fin 2) ℝ := 0
    let q : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦
      WithLp.toLp 2 ![1 + Real.exp (-2 * t), 2 + Real.exp (-2 * t)]
    let v : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦
      WithLp.toLp 2 ![-2 * Real.exp (-2 * t), -2 * Real.exp (-2 * t)]
    let a : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦
      WithLp.toLp 2 ![4 * Real.exp (-2 * t), 4 * Real.exp (-2 * t)]
    let κ : Fin 2 → Fin 2 → ℝ → ℝ := fun i _ u ↦
      if i = 0 then -2 * (u - 1) / u else -2 * (u - 2) / u
    let F_printed : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦
      WithLp.toLp 2 ![(∑ l : Fin 2, κ 0 l (x.ofLp l)) * x.ofLp 0,
        (∑ l : Fin 2, κ 1 l (x.ofLp l)) * x.ofLp 1]
    IsDampedOscillatorSol C K q v a ∧
      (∀ t : ℝ, 0 ≤ t → ∀ i l : Fin 2,
        0 < (q t).ofLp i ∧ C i l * (v t).ofLp l = κ i l ((q t).ofLp i) * (q t).ofLp i) ∧
      F_printed (q 0) ≠ C.toEuclideanLin (v 0) ∧
      deriv (fun x₂ : ℝ ↦ (F_printed (WithLp.toLp 2 ![2, x₂])).ofLp 0) 3 ≠
        deriv (fun x₁ : ℝ ↦ (F_printed (WithLp.toLp 2 ![x₁, 3])).ofLp 1) 2 := by
  intro C K q v a κ F_printed
  have hqd : ∀ t : ℝ, HasDerivAt q (v t) t := fun t ↦ by
    refine hasDerivAt_euclideanSpace fun i ↦ ?_
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, q, v, Matrix.cons_val_zero]
      exact (zero_add (-2 * Real.exp (-2 * t))) ▸
        (hasDerivAt_const t (1 : ℝ)).fun_add (hasDerivAt_exp_const_mul (-2) t)
    · simp only [Fin.mk_one, Fin.isValue, q, v, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      exact (zero_add (-2 * Real.exp (-2 * t))) ▸
        (hasDerivAt_const t (2 : ℝ)).fun_add (hasDerivAt_exp_const_mul (-2) t)
  have hvd : ∀ t : ℝ, HasDerivAt v (a t) t := fun t ↦ by
    refine hasDerivAt_euclideanSpace fun i ↦ ?_
    fin_cases i <;>
      · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, v, a, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one]
        exact (show (-2 : ℝ) * (-2 * Real.exp (-2 * t)) = 4 * Real.exp (-2 * t) by ring) ▸
          (hasDerivAt_exp_const_mul (-2) t).const_mul (-2)
  have hsol : IsDampedOscillatorSol C K q v a := by
    refine ⟨hqd, hvd, fun t ↦ ?_⟩
    ext i; fin_cases i <;>
      · simp only [PiLp.add_apply, PiLp.zero_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
          Matrix.mulVec, dotProduct, Fin.sum_univ_two, C, K, q, v, a, Fin.zero_eta, Fin.mk_one,
          Fin.isValue, Matrix.of_apply, Matrix.zero_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one]
        ring
  have hκ_orbit : ∀ t : ℝ, 0 ≤ t → ∀ i l : Fin 2,
      0 < (q t).ofLp i ∧ C i l * (v t).ofLp l = κ i l ((q t).ofLp i) * (q t).ofLp i := by
    intro t _ i l
    fin_cases i
    · have hpos : 0 < 1 + Real.exp (-2 * t) := by linarith [Real.exp_pos (-2 * t)]
      refine ⟨hpos, ?_⟩
      fin_cases l <;>
        · simp only [C, q, v, κ, Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.of_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, reduceIte]
          field_simp [ne_of_gt hpos]; ring
    · have hpos : 0 < 2 + Real.exp (-2 * t) := by linarith [Real.exp_pos (-2 * t)]
      refine ⟨hpos, ?_⟩
      fin_cases l <;>
        · simp only [C, q, v, κ, Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.of_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_ne_zero,
            reduceIte]
          field_simp [ne_of_gt hpos]; ring
  have htraj_ne : F_printed (q 0) ≠ C.toEuclideanLin (v 0) := by
    intro heq
    have h0 := congr_arg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u.ofLp 0) heq
    simp only [F_printed, C, q, v, κ, Fin.sum_univ_two, Fin.isValue, reduceIte, mul_zero,
      Real.exp_zero, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h0
    norm_num at h0
  have hd1 : deriv (fun x₂ : ℝ ↦ (F_printed (WithLp.toLp 2 ![2, x₂])).ofLp 0) 3 = -4 / 9 := by
    have hfun : (fun x₂ : ℝ ↦ (F_printed (WithLp.toLp 2 ![2, x₂])).ofLp 0) =
        fun x₂ : ℝ ↦ (-1 + (-2 * (x₂ - 1)) / x₂) * 2 := by
      ext x₂
      simp only [F_printed, κ, Fin.sum_univ_two, Fin.isValue, reduceIte, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      ring
    rw [hfun]
    have hquot : HasDerivAt (fun x₂ : ℝ ↦ (-2 * (x₂ - 1)) / x₂)
        (((-2 : ℝ) * 3 - (-2 * ((3 : ℝ) - 1)) * 1) / (3 : ℝ) ^ 2) 3 := by
      have hn : HasDerivAt (fun x₂ : ℝ ↦ -2 * (x₂ - 1)) (-2) 3 := by
        simpa only [mul_one] using ((hasDerivAt_id' (3 : ℝ)).sub_const 1).const_mul (-2)
      exact hn.div (hasDerivAt_id' 3) (by norm_num)
    rw [(((hasDerivAt_const (3 : ℝ) (-1 : ℝ)).fun_add hquot).mul_const 2).deriv]
    norm_num
  have hd2 : deriv (fun x₁ : ℝ ↦ (F_printed (WithLp.toLp 2 ![x₁, 3])).ofLp 1) 2 = -3 := by
    have hfun : (fun x₁ : ℝ ↦ (F_printed (WithLp.toLp 2 ![x₁, 3])).ofLp 1) =
        fun x₁ : ℝ ↦ ((-2 * (x₁ - 2)) / x₁ + (-2 / 3)) * 3 := by
      ext x₁
      simp only [F_printed, κ, Fin.sum_univ_two, Fin.isValue, one_ne_zero, reduceIte,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      ring
    rw [hfun]
    have hquot : HasDerivAt (fun x₁ : ℝ ↦ (-2 * (x₁ - 2)) / x₁)
        (((-2 : ℝ) * 2 - (-2 * ((2 : ℝ) - 2)) * 1) / (2 : ℝ) ^ 2) 2 := by
      have hn : HasDerivAt (fun x₁ : ℝ ↦ -2 * (x₁ - 2)) (-2) 2 := by
        simpa only [mul_one] using ((hasDerivAt_id' (2 : ℝ)).sub_const 2).const_mul (-2)
      exact hn.div (hasDerivAt_id' 2) (by norm_num)
    rw [((hquot.fun_add (hasDerivAt_const (2 : ℝ) (-2 / 3 : ℝ))).mul_const 3).deriv]
    norm_num
  exact ⟨hsol, hκ_orbit, htraj_ne, by rw [hd1, hd2]; norm_num⟩

end NDimOscillator

end Papers.arxiv_0803_2330
