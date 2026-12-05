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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Real.Sqrt
public import TauCeti.Analysis.Complex.Wirtinger.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Classical Hamiltonian, Mirror-Image, and Complex Formulations of Damped Oscillators

This module formalizes under standard Lean axioms the classical damped-oscillator
formulations reviewed in Section 1 of Tianshu Luo and Yimu Guo, *A Sort of Relation Between a
Dissipative Mechanical System and Conservative Ones* (`arXiv:0803.2330v4`), together with exact
Wirtinger bracket calculations and counterexamples resolving the discrepancies in Section 1.

## Main declarations

* `caldirolaKanaiHamiltonian`, `caldirolaKanaiMomentum`, `caldirolaKanai_hamilton_iff`,
  `caldirolaKanai_printed_nonlinear_counterexample`: the time-dependent Caldirola–Kanai
  Hamiltonian, canonical momentum `exp(2 η t) v`, equivalence with the damped harmonic oscillator,
  and refutation of the misprinted `ω² x²` nonlinearity.
* `batemanLagrangian`, `batemanHamiltonian`, `bateman_eulerLagrange_iff`,
  `batemanHamiltonian_eq_legendre`, `batemanHamiltonian_unbounded_below`,
  `bateman_timeReversal_mirror`, `bateman_printed_mirror_counterexample`: the
  Bateman–Morse–Feshbach mirror-image system, its Legendre transform, unboundedness from below,
  time-reversal symmetry, and refutation of the misprinted mirror equation.
* `rajeevFreq`, `rajeevNormConst`, `rajeevComplexCoord`, `rajeevComplexHamiltonian`,
  `hasDerivAt_rajeevComplexCoord`, `wirtingerBracket`, `wirtingerBracket_id_star`,
  `wirtingerBracket_rajeevComplexHamiltonian_id`,
  `wirtingerBracket_star_rajeevComplexHamiltonian_star`,
  `wirtingerBracket_rajeevComplexHamiltonian_star`,
  `wirtingerBracket_rajeevComplexHamiltonian_star_ne`, `wirtinger_rajeevComplexHamiltonian_star_ne`:
  Rajeev's complex normal-mode transformation in the underdamped regime `0 ≤ η < ω` and exact
  Wirtinger bracket evaluation `{F, G} = i (∂_{z*} F ∂_z G - ∂_z F ∂_{z*} G)`.

## Source correspondence

* Section 1, Eq. (1) and Eq. (2): `caldirolaKanaiHamiltonian`, `caldirolaKanaiMomentum`,
  `caldirolaKanai_hamilton_iff`, `caldirolaKanai_printed_nonlinear_counterexample`.
* Section 1, Eqs. (3)–(5): `batemanLagrangian`, `batemanHamiltonian`, `bateman_eulerLagrange_iff`,
  `batemanHamiltonian_eq_legendre`, `batemanHamiltonian_unbounded_below`,
  `bateman_timeReversal_mirror`, `bateman_printed_mirror_counterexample`.
* Section 1, Eqs. (6)–(8) and unnumbered follow-up displays: `rajeevFreq`, `rajeevNormConst`,
  `rajeevComplexCoord`, `rajeevComplexHamiltonian`, `rajeevComplexCoord_re_recover`,
  `hasDerivAt_rajeevComplexCoord`, `wirtingerBracket`, `wirtingerBracket_id_star`,
  `wirtingerBracket_rajeevComplexHamiltonian_id`,
  `wirtingerBracket_star_rajeevComplexHamiltonian_star`,
  `wirtingerBracket_rajeevComplexHamiltonian_star`,
  `wirtingerBracket_rajeevComplexHamiltonian_star_ne`, `wirtinger_rajeevComplexHamiltonian_star_ne`.

## Formalization notes

* Section 1, Eq. (2) prints `\ddot{x} + 2\eta\dot{x} + \omega^2 x^2 = 0` instead of
  `\ddot{x} + 2\eta\dot{x} + \omega^2 x = 0` (`caldirolaKanai_hamilton_iff`,
  `caldirolaKanai_printed_nonlinear_counterexample`).
* Section 1, Eq. (4) prints `\ddot{y} - 2\eta\dot{x} + \omega^2 x^2 = 0` instead of
  `\ddot{y} - 2\eta\dot{y} + m\omega^2 y = 0` (`bateman_eulerLagrange_iff`,
  `bateman_printed_mirror_counterexample`).
* Section 1, Eqs. (6)–(8) mix `\gamma` with `\eta`, write `\omega_2` for `\omega^2`, and write
  `dz^*/dt = \{\mathcal{H}, z^*\}` where conjugation flips the sign of `i\eta`: under
  `{z, z*} = -i`, `{ℋ, z} = (-η + i ω₁) z` matches `dz/dt`, and `{star ℋ, z*} = (-η - i ω₁) z*`
  matches `d(z*)/dt`, whereas `{ℋ, z*} = (η - i ω₁) z*` does not (`hasDerivAt_rajeevComplexCoord`,
  `wirtingerBracket_rajeevComplexHamiltonian_star_ne`,
  `wirtinger_rajeevComplexHamiltonian_star_ne`).
-/

public section

namespace Papers.arxiv_0803_2330

/-! ### Caldirola–Kanai time-dependent Hamiltonian -/

/-- The Caldirola–Kanai time-dependent Hamiltonian
`H_ck(t, q, p) = (1 / 2) * (exp(-2 η t) p² + exp(2 η t) ω² q²)`. -/
noncomputable def caldirolaKanaiHamiltonian (η ω t q p : ℝ) : ℝ :=
  (1 / 2) * (Real.exp (-2 * η * t) * p ^ 2 + Real.exp (2 * η * t) * ω ^ 2 * q ^ 2)

/-- Definitional unfolding of `caldirolaKanaiHamiltonian`. -/
theorem caldirolaKanaiHamiltonian_def (η ω t q p : ℝ) :
    caldirolaKanaiHamiltonian η ω t q p =
      (1 / 2) * (Real.exp (-2 * η * t) * p ^ 2 + Real.exp (2 * η * t) * ω ^ 2 * q ^ 2) := (rfl)

/-- The Caldirola–Kanai canonical momentum `p_ck = exp(2 η t) v` associated to velocity `v`. -/
noncomputable def caldirolaKanaiMomentum (η t v : ℝ) : ℝ := Real.exp (2 * η * t) * v

/-- Definitional unfolding of `caldirolaKanaiMomentum`. -/
theorem caldirolaKanaiMomentum_def (η t v : ℝ) :
    caldirolaKanaiMomentum η t v = Real.exp (2 * η * t) * v := (rfl)

/-- Position partial derivative of the Caldirola–Kanai Hamiltonian. -/
theorem hasDerivAt_caldirolaKanaiHamiltonian_q (η ω t q p : ℝ) :
    HasDerivAt (fun q' ↦ caldirolaKanaiHamiltonian η ω t q' p)
      (Real.exp (2 * η * t) * ω ^ 2 * q) q := by
  unfold caldirolaKanaiHamiltonian
  have hpow : HasDerivAt (fun q' : ℝ ↦ q' ^ 2) (2 * q) q := by simpa using hasDerivAt_pow 2 q
  exact (((hasDerivAt_const q (Real.exp (-2 * η * t) * p ^ 2)).add
    (hpow.const_mul (Real.exp (2 * η * t) * ω ^ 2))).const_mul (1 / 2 : ℝ)).congr_deriv (by ring)

/-- Momentum partial derivative of the Caldirola–Kanai Hamiltonian. -/
theorem hasDerivAt_caldirolaKanaiHamiltonian_p (η ω t q p : ℝ) :
    HasDerivAt (fun p' ↦ caldirolaKanaiHamiltonian η ω t q p')
      (Real.exp (-2 * η * t) * p) p := by
  unfold caldirolaKanaiHamiltonian
  have hpow : HasDerivAt (fun p' : ℝ ↦ p' ^ 2) (2 * p) p := by simpa using hasDerivAt_pow 2 p
  exact (((hpow.const_mul (Real.exp (-2 * η * t))).add
    (hasDerivAt_const p (Real.exp (2 * η * t) * ω ^ 2 * q ^ 2))).const_mul
    (1 / 2 : ℝ)).congr_deriv (by ring)

/-- Closed-form position derivative of `caldirolaKanaiHamiltonian`. -/
@[simp] theorem deriv_caldirolaKanaiHamiltonian_q (η ω t q p : ℝ) :
    deriv (fun q' ↦ caldirolaKanaiHamiltonian η ω t q' p) q = Real.exp (2 * η * t) * ω ^ 2 * q :=
  (hasDerivAt_caldirolaKanaiHamiltonian_q η ω t q p).deriv

/-- Closed-form momentum derivative of `caldirolaKanaiHamiltonian`. -/
@[simp] theorem deriv_caldirolaKanaiHamiltonian_p (η ω t q p : ℝ) :
    deriv (fun p' ↦ caldirolaKanaiHamiltonian η ω t q p') p = Real.exp (-2 * η * t) * p :=
  (hasDerivAt_caldirolaKanaiHamiltonian_p η ω t q p).deriv

/-- Hamilton's equations for the Caldirola–Kanai Hamiltonian along `(x, p)` hold if and only if
`p(t) = exp(2 η t) x'(t)` and `x` satisfies `x''(t) + 2 η x'(t) + ω² x(t) = 0`. -/
theorem caldirolaKanai_hamilton_iff {η ω : ℝ} {x v a p : ℝ → ℝ}
    (hx : ∀ t, HasDerivAt x (v t) t) (hv : ∀ t, HasDerivAt v (a t) t) :
    (∀ t, HasDerivAt x (deriv (fun p' ↦ caldirolaKanaiHamiltonian η ω t (x t) p') (p t)) t ∧
      HasDerivAt p (-deriv (fun q' ↦ caldirolaKanaiHamiltonian η ω t q' (p t)) (x t)) t) ↔
    (∀ t, p t = caldirolaKanaiMomentum η t (v t) ∧ a t + 2 * η * v t + ω ^ 2 * x t = 0) := by
  have hexp_deriv : ∀ t, HasDerivAt (fun τ ↦ Real.exp (2 * η * τ))
      (2 * η * Real.exp (2 * η * t)) t := fun t ↦ by
    simpa [mul_comm] using ((hasDerivAt_id t).const_mul (2 * η)).exp
  have hexp_cancel : ∀ t, Real.exp (2 * η * t) * Real.exp (-2 * η * t) = 1 := fun t ↦ by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  constructor
  · intro hH t
    have hp_eq : ∀ τ, p τ = Real.exp (2 * η * τ) * v τ := fun τ ↦ by
      have hvτ : v τ = Real.exp (-2 * η * τ) * p τ := by
        simpa [deriv_caldirolaKanaiHamiltonian_p] using (hx τ).unique (hH τ).1
      rw [hvτ, ← mul_assoc, hexp_cancel τ, one_mul]
    have hp_deriv1 :=
      ((hexp_deriv t).mul (hv t)).congr_of_eventuallyEq (Filter.Eventually.of_forall hp_eq)
    have hp_deriv2 : HasDerivAt p (-(Real.exp (2 * η * t) * ω ^ 2 * x t)) t := by
      simpa [deriv_caldirolaKanaiHamiltonian_q] using (hH t).2
    have heq := hp_deriv1.unique hp_deriv2
    exact ⟨hp_eq t, (mul_eq_zero.mp (show Real.exp (2 * η * t) *
      (a t + 2 * η * v t + ω ^ 2 * x t) = 0 by linarith)).resolve_left (Real.exp_ne_zero _)⟩
  · intro hOsc t
    have hp_eq : ∀ τ, p τ = Real.exp (2 * η * τ) * v τ := fun τ ↦ (hOsc τ).1
    refine ⟨?_, ?_⟩
    · rw [deriv_caldirolaKanaiHamiltonian_p, hp_eq t]
      exact (hx t).congr_deriv (by rw [← mul_assoc, mul_comm (Real.exp (-2 * η * t)),
        hexp_cancel t, one_mul])
    · rw [deriv_caldirolaKanaiHamiltonian_q]
      refine (((hexp_deriv t).mul (hv t)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall hp_eq)).congr_deriv ?_
      rw [show a t = -2 * η * v t - ω ^ 2 * x t by linarith [(hOsc t).2]]; ring

/-- Concrete counterexample showing that Hamilton's equations for `caldirolaKanaiHamiltonian`
with `η = 1, ω = 1` satisfy `x'' + 2 η x' + ω² x = 0` rather than `x'' + 2 η x' + ω² x² = 0`. -/
theorem caldirolaKanai_printed_nonlinear_counterexample :
    let η : ℝ := 1; let ω : ℝ := 1
    let x : ℝ → ℝ := fun t ↦ 2 * Real.exp (-t); let v : ℝ → ℝ := fun t ↦ -2 * Real.exp (-t)
    let a : ℝ → ℝ := fun t ↦ 2 * Real.exp (-t)
    let p : ℝ → ℝ := fun t ↦ caldirolaKanaiMomentum η t (v t)
    0 < η ∧ 0 < ω ∧ (∀ t, HasDerivAt x (v t) t) ∧ (∀ t, HasDerivAt v (a t) t) ∧
      (∀ t, HasDerivAt x (deriv (fun p' ↦ caldirolaKanaiHamiltonian η ω t (x t) p') (p t)) t ∧
        HasDerivAt p (-deriv (fun q' ↦ caldirolaKanaiHamiltonian η ω t q' (p t)) (x t)) t) ∧
      a 0 + 2 * η * v 0 + ω ^ 2 * (x 0) ^ 2 ≠ 0 := by
  dsimp only
  have hexp : ∀ t, HasDerivAt (fun τ : ℝ ↦ Real.exp (-τ)) (-Real.exp (-t)) t := fun t ↦ by
    simpa using (hasDerivAt_id t).neg.exp
  have hx : ∀ t, HasDerivAt (fun τ ↦ 2 * Real.exp (-τ)) (-2 * Real.exp (-t)) t := fun t ↦
    ((hexp t).const_mul 2).congr_deriv (by ring)
  have hv : ∀ t, HasDerivAt (fun τ ↦ -2 * Real.exp (-τ)) (2 * Real.exp (-t)) t := fun t ↦
    ((hexp t).const_mul (-2)).congr_deriv (by ring)
  exact ⟨zero_lt_one, zero_lt_one, hx, hv,
    (caldirolaKanai_hamilton_iff hx hv).2 fun _ ↦ ⟨rfl, by ring⟩, by norm_num⟩

/-! ### Bateman–Morse–Feshbach mirror-image Lagrangian and Hamiltonian -/

/-- The Bateman–Morse–Feshbach mirror-image Lagrangian
`L_B(x, x', y, y') = x' y' + η (x y' - x' y) - m ω² x y`. -/
def batemanLagrangian (η m ω x vx y vy : ℝ) : ℝ :=
  vx * vy + η * (x * vy - vx * y) - m * ω ^ 2 * x * y

/-- Definitional unfolding of `batemanLagrangian`. -/
theorem batemanLagrangian_def (η m ω x vx y vy : ℝ) :
    batemanLagrangian η m ω x vx y vy =
      vx * vy + η * (x * vy - vx * y) - m * ω ^ 2 * x * y := (rfl)

/-- The Bateman–Morse–Feshbach Legendre Hamiltonian
`H_B(x, y, p_x, p_y) = (p_x + η y)(p_y - η x) + m ω² x y`. -/
def batemanHamiltonian (η m ω x y px py : ℝ) : ℝ :=
  (px + η * y) * (py - η * x) + m * ω ^ 2 * x * y

/-- Definitional unfolding of `batemanHamiltonian`. -/
theorem batemanHamiltonian_def (η m ω x y px py : ℝ) :
    batemanHamiltonian η m ω x y px py = (px + η * y) * (py - η * x) + m * ω ^ 2 * x * y := (rfl)

/-- Partial derivative of `batemanLagrangian` with respect to `x'`. -/
@[simp] theorem deriv_batemanLagrangian_vx (η m ω x vx y vy : ℝ) :
    deriv (fun vx' ↦ batemanLagrangian η m ω x vx' y vy) vx = vy - η * y := by
  have h : HasDerivAt (fun vx' : ℝ ↦ batemanLagrangian η m ω x vx' y vy) (vy - η * y) vx := by
    unfold batemanLagrangian
    exact ((((hasDerivAt_id vx).mul_const vy).add
      (((hasDerivAt_const vx (x * vy)).sub ((hasDerivAt_id vx).mul_const y)).const_mul η)).sub
      (hasDerivAt_const vx (m * ω ^ 2 * x * y))).congr_deriv (by ring)
  exact h.deriv

/-- Partial derivative of `batemanLagrangian` with respect to `y'`. -/
@[simp] theorem deriv_batemanLagrangian_vy (η m ω x vx y vy : ℝ) :
    deriv (fun vy' ↦ batemanLagrangian η m ω x vx y vy') vy = vx + η * x := by
  have h : HasDerivAt (fun vy' : ℝ ↦ batemanLagrangian η m ω x vx y vy') (vx + η * x) vy := by
    unfold batemanLagrangian
    exact ((((hasDerivAt_id vy).const_mul vx).add
      ((((hasDerivAt_id vy).const_mul x).sub (hasDerivAt_const vy (vx * y))).const_mul η)).sub
      (hasDerivAt_const vy (m * ω ^ 2 * x * y))).congr_deriv (by ring)
  exact h.deriv

/-- Partial derivative of `batemanLagrangian` with respect to `x`. -/
@[simp] theorem deriv_batemanLagrangian_x (η m ω x vx y vy : ℝ) :
    deriv (fun x' ↦ batemanLagrangian η m ω x' vx y vy) x = η * vy - m * ω ^ 2 * y := by
  have heq : (fun x' : ℝ ↦ batemanLagrangian η m ω x' vx y vy) =
      fun x' : ℝ ↦ vx * vy + η * (x' * vy - vx * y) - (m * ω ^ 2 * y) * x' := by
    ext x'; unfold batemanLagrangian; ring
  have h : HasDerivAt (fun x' : ℝ ↦ vx * vy + η * (x' * vy - vx * y) - (m * ω ^ 2 * y) * x')
      (η * vy - m * ω ^ 2 * y) x :=
    ((((hasDerivAt_const x (vx * vy)).add
      ((((hasDerivAt_id x).mul_const vy).sub (hasDerivAt_const x (vx * y))).const_mul η)).sub
      ((hasDerivAt_id x).const_mul (m * ω ^ 2 * y)))).congr_deriv (by ring)
  rw [heq, h.deriv]

/-- Partial derivative of `batemanLagrangian` with respect to `y`. -/
@[simp] theorem deriv_batemanLagrangian_y (η m ω x vx y vy : ℝ) :
    deriv (fun y' ↦ batemanLagrangian η m ω x vx y' vy) y = -η * vx - m * ω ^ 2 * x := by
  have h : HasDerivAt (fun y' : ℝ ↦ batemanLagrangian η m ω x vx y' vy)
      (-η * vx - m * ω ^ 2 * x) y := by
    unfold batemanLagrangian
    exact ((((hasDerivAt_const y (vx * vy)).add
      (((hasDerivAt_const y (x * vy)).sub ((hasDerivAt_id y).const_mul vx)).const_mul η)).sub
      ((hasDerivAt_id y).const_mul (m * ω ^ 2 * x)))).congr_deriv (by ring)
  exact h.deriv

/-- The Euler–Lagrange equations of `batemanLagrangian` decouple into `x'' + 2 η x' + m ω² x = 0`
(from variation in `y`) and `y'' - 2 η y' + m ω² y = 0` (from variation in `x`). -/
theorem bateman_eulerLagrange_iff {η m ω : ℝ} {x vx ax y vy ay : ℝ → ℝ}
    (hx : ∀ t, HasDerivAt x (vx t) t) (hvx : ∀ t, HasDerivAt vx (ax t) t)
    (hy : ∀ t, HasDerivAt y (vy t) t) (hvy : ∀ t, HasDerivAt vy (ay t) t) :
    (∀ t,
      deriv (fun τ ↦ deriv (fun vy' ↦ batemanLagrangian η m ω (x τ) (vx τ) (y τ) vy') (vy τ)) t =
        deriv (fun y' ↦ batemanLagrangian η m ω (x t) (vx t) y' (vy t)) (y t) ∧
      deriv (fun τ ↦ deriv (fun vx' ↦ batemanLagrangian η m ω (x τ) vx' (y τ) (vy τ)) (vx τ)) t =
        deriv (fun x' ↦ batemanLagrangian η m ω x' (vx t) (y t) (vy t)) (x t)) ↔
    (∀ t, ax t + 2 * η * vx t + m * ω ^ 2 * x t = 0 ∧
      ay t - 2 * η * vy t + m * ω ^ 2 * y t = 0) := by
  have hpy : ∀ t, HasDerivAt (fun τ ↦ vx τ + η * x τ) (ax t + η * vx t) t := fun t ↦
    (hvx t).add ((hx t).const_mul η)
  have hpx : ∀ t, HasDerivAt (fun τ ↦ vy τ - η * y τ) (ay t - η * vy t) t := fun t ↦
    (hvy t).sub ((hy t).const_mul η)
  constructor
  · intro hEL t
    have h1 := (hEL t).1; have h2 := (hEL t).2
    simp only [deriv_batemanLagrangian_vy, deriv_batemanLagrangian_y,
      deriv_batemanLagrangian_vx, deriv_batemanLagrangian_x, (hpy t).deriv, (hpx t).deriv] at h1 h2
    exact ⟨by linarith, by linarith⟩
  · intro hOsc t
    simp only [deriv_batemanLagrangian_vy, deriv_batemanLagrangian_y,
      deriv_batemanLagrangian_vx, deriv_batemanLagrangian_x, (hpy t).deriv, (hpx t).deriv]
    exact ⟨by linarith [(hOsc t).1], by linarith [(hOsc t).2]⟩

/-- Legendre transformation from `batemanLagrangian` to `batemanHamiltonian`. -/
theorem batemanHamiltonian_eq_legendre (η m ω x vx y vy : ℝ) :
    let px := deriv (fun vx' ↦ batemanLagrangian η m ω x vx' y vy) vx
    let py := deriv (fun vy' ↦ batemanLagrangian η m ω x vx y vy') vy
    px * vx + py * vy - batemanLagrangian η m ω x vx y vy =
      batemanHamiltonian η m ω x y px py := by
  dsimp only; rw [deriv_batemanLagrangian_vx, deriv_batemanLagrangian_vy]
  unfold batemanLagrangian batemanHamiltonian; ring

/-- The Bateman–Morse–Feshbach Hamiltonian is unbounded from below for all parameter values. -/
theorem batemanHamiltonian_unbounded_below (η m ω B : ℝ) :
    ∃ x y px py : ℝ, batemanHamiltonian η m ω x y px py < B :=
  ⟨0, 0, 1, B - 1, by simp [batemanHamiltonian]⟩

/-- Under time reversal `y(t) = x(-t)`, any solution of `x'' + 2 η x' + m ω² x = 0` transforms
into a solution of the mirror-image oscillator `y'' - 2 η y' + m ω² y = 0`. -/
theorem bateman_timeReversal_mirror {η m ω : ℝ} {x vx ax : ℝ → ℝ}
    (hx : ∀ t, HasDerivAt x (vx t) t) (hvx : ∀ t, HasDerivAt vx (ax t) t)
    (hosc : ∀ t, ax t + 2 * η * vx t + m * ω ^ 2 * x t = 0) :
    let y : ℝ → ℝ := fun t ↦ x (-t); let vy : ℝ → ℝ := fun t ↦ -vx (-t)
    let ay : ℝ → ℝ := fun t ↦ ax (-t)
    (∀ t, HasDerivAt y (vy t) t) ∧ (∀ t, HasDerivAt vy (ay t) t) ∧
      (∀ t, ay t - 2 * η * vy t + m * ω ^ 2 * y t = 0) := by
  dsimp only
  have hneg_id : ∀ t : ℝ, HasDerivAt (fun τ : ℝ ↦ -τ) (-1) t := fun t ↦ (hasDerivAt_id t).neg
  refine ⟨fun t ↦ ((hx (-t)).comp t (hneg_id t)).congr_deriv (by ring), fun t ↦ ?_,
    fun t ↦ by linarith [hosc (-t)]⟩
  have hcomp : HasDerivAt (fun τ ↦ vx (-τ)) (ax (-t) * -1) t := (hvx (-t)).comp t (hneg_id t)
  exact ((hcomp.const_mul (-1)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ by ring)).congr_deriv (by ring)

/-- Concrete counterexample showing that `x(t) = 0, y(t) = exp(t)` for `η = 1, m = 1, ω = 1`
satisfies the Euler–Lagrange equations of `batemanLagrangian` while violating
`y'' - 2 η x' + ω² x² = 0`. -/
theorem bateman_printed_mirror_counterexample :
    let η : ℝ := 1; let m : ℝ := 1; let ω : ℝ := 1
    let x : ℝ → ℝ := fun _ ↦ 0; let y : ℝ → ℝ := Real.exp
    (∀ t, HasDerivAt x 0 t) ∧ (∀ t, HasDerivAt y (y t) t) ∧
      (∀ t,
        deriv (fun τ ↦ deriv (fun vy' ↦ batemanLagrangian η m ω (x τ) 0 (y τ) vy') (y τ)) t =
          deriv (fun y' ↦ batemanLagrangian η m ω (x t) 0 y' (y t)) (y t) ∧
        deriv (fun τ ↦ deriv (fun vx' ↦ batemanLagrangian η m ω (x τ) vx' (y τ) (y τ)) 0) t =
          deriv (fun x' ↦ batemanLagrangian η m ω x' 0 (y t) (y t)) (x t)) ∧
      y 0 - 2 * η * (0 : ℝ) + ω ^ 2 * (x 0) ^ 2 ≠ 0 := by
  dsimp only
  have hx : ∀ t, HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) 0 t := fun t ↦ hasDerivAt_const t 0
  have hy : ∀ t, HasDerivAt Real.exp (Real.exp t) t := Real.hasDerivAt_exp
  exact ⟨hx, hy, (bateman_eulerLagrange_iff hx hx hy hy).2 fun _ ↦ ⟨by ring, by ring⟩, by norm_num⟩

/-! ### Rajeev complex coordinate transformation and Wirtinger bracket analysis -/

/-- Underdamped angular frequency `ω₁ = √(ω² - η²)`. -/
noncomputable def rajeevFreq (η ω : ℝ) : ℝ := Real.sqrt (ω ^ 2 - η ^ 2)

/-- Definitional unfolding of `rajeevFreq`. -/
theorem rajeevFreq_def (η ω : ℝ) : rajeevFreq η ω = Real.sqrt (ω ^ 2 - η ^ 2) := (rfl)

/-- Normalization constant `A = 1 / √(2 ω₁)` in Rajeev's complex coordinate transformation. -/
noncomputable def rajeevNormConst (η ω : ℝ) : ℝ := 1 / Real.sqrt (2 * rajeevFreq η ω)

/-- Rajeev's complex normal-mode coordinate `z = A (-i (v + η x) + ω₁ x)`. -/
noncomputable def rajeevComplexCoord (η ω x v : ℝ) : ℂ :=
  (rajeevNormConst η ω : ℂ) *
    (-Complex.I * ((v + η * x : ℝ) : ℂ) + ((rajeevFreq η ω * x : ℝ) : ℂ))

/-- Rajeev's complex-valued Hamiltonian `ℋ(z) = (ω₁ + i η) z z*`. -/
noncomputable def rajeevComplexHamiltonian (η ω₁ : ℝ) (z : ℂ) : ℂ :=
  ((ω₁ : ℂ) + Complex.I * (η : ℂ)) * z * star z

/-- Positivity of `rajeevFreq` in the underdamped regime `0 ≤ η < ω`. -/
theorem rajeevFreq_pos {η ω : ℝ} (hη : 0 ≤ η) (hω : η < ω) : 0 < rajeevFreq η ω :=
  Real.sqrt_pos.2 (by nlinarith)

/-- Squared underdamped angular frequency `ω₁² = ω² - η²` for `0 ≤ η ≤ ω`. -/
theorem rajeevFreq_sq {η ω : ℝ} (hη : 0 ≤ η) (hω : η ≤ ω) :
    rajeevFreq η ω ^ 2 = ω ^ 2 - η ^ 2 :=
  Real.sq_sqrt (by nlinarith)

/-- Positivity of `rajeevNormConst` in the underdamped regime `0 ≤ η < ω`. -/
theorem rajeevNormConst_pos {η ω : ℝ} (hη : 0 ≤ η) (hω : η < ω) : 0 < rajeevNormConst η ω := by
  unfold rajeevNormConst; have := rajeevFreq_pos hη hω; positivity

/-- Rajeev's complex coordinate map is non-degenerate in the underdamped regime `0 ≤ η < ω`:
position `x` is recovered linearly from `Re(z)`. -/
theorem rajeevComplexCoord_re_recover {η ω : ℝ} (hη : 0 ≤ η) (hω : η < ω) (x v : ℝ) :
    (rajeevComplexCoord η ω x v).re / (rajeevNormConst η ω * rajeevFreq η ω) = x := by
  have hfreq : rajeevFreq η ω ≠ 0 := (rajeevFreq_pos hη hω).ne'
  have hnorm : rajeevNormConst η ω ≠ 0 := (rajeevNormConst_pos hη hω).ne'
  have hre : (rajeevComplexCoord η ω x v).re = rajeevNormConst η ω * (rajeevFreq η ω * x) := by
    simp [rajeevComplexCoord]
  rw [hre]; field_simp

/-- Along any solution of the underdamped harmonic oscillator `x'' + 2 η x' + ω² x = 0` with
`0 ≤ η < ω`, Rajeev's complex coordinate satisfies `dz/dt = (-η + i ω₁) z`. -/
theorem hasDerivAt_rajeevComplexCoord {η ω : ℝ} (hη : 0 ≤ η) (hω : η < ω)
    {x v a : ℝ → ℝ} (hx : ∀ t, HasDerivAt x (v t) t) (hv : ∀ t, HasDerivAt v (a t) t)
    (hosc : ∀ t, a t + 2 * η * v t + ω ^ 2 * x t = 0) (t : ℝ) :
    HasDerivAt (fun τ ↦ rajeevComplexCoord η ω (x τ) (v τ))
      ((-(η : ℂ) + Complex.I * (rajeevFreq η ω : ℂ)) * rajeevComplexCoord η ω (x t) (v t)) t := by
  have hsq : (rajeevFreq η ω) ^ 2 = ω ^ 2 - η ^ 2 := Real.sq_sqrt (by nlinarith)
  have h1 := ((hv t).add ((hx t).const_mul η)).ofReal_comp
  have h2 := ((hx t).const_mul (rajeevFreq η ω)).ofReal_comp
  have hcomb : HasDerivAt (fun τ ↦ rajeevComplexCoord η ω (x τ) (v τ))
      ((rajeevNormConst η ω : ℂ) *
        (-Complex.I * ((a t + η * v t : ℝ) : ℂ) + ((rajeevFreq η ω * v t : ℝ) : ℂ))) t := by
    unfold rajeevComplexCoord
    exact ((h1.const_mul (-Complex.I)).add h2).const_mul (rajeevNormConst η ω : ℂ)
  refine hcomb.congr_deriv ?_
  have ha : a t = -2 * η * v t - ω ^ 2 * x t := by linarith [hosc t]
  apply Complex.ext
  · simp [rajeevComplexCoord, ha, pow_two]; ring
  · simp [rajeevComplexCoord, ha, pow_two]; linear_combination -(rajeevNormConst η ω * x t) * hsq

/-- Canonical Wirtinger Poisson bracket `{F, G} = i (∂_{z*} F ∂_z G - ∂_z F ∂_{z*} G)` on
`ℂ → ℂ`, defined via `TauCeti.wirtingerDeriv` (`∂/∂z`) and `TauCeti.conjWirtingerDeriv`
(`∂/∂z*`). -/
noncomputable def wirtingerBracket (F G : ℂ → ℂ) (z : ℂ) : ℂ :=
  Complex.I *
    (TauCeti.conjWirtingerDeriv F z 1 * TauCeti.wirtingerDeriv G z 1 -
      TauCeti.wirtingerDeriv F z 1 * TauCeti.conjWirtingerDeriv G z 1)

/-- Definitional unfolding of `wirtingerBracket`. -/
theorem wirtingerBracket_def (F G : ℂ → ℂ) (z : ℂ) :
    wirtingerBracket F G z =
      Complex.I *
        (TauCeti.conjWirtingerDeriv F z 1 * TauCeti.wirtingerDeriv G z 1 -
          TauCeti.wirtingerDeriv F z 1 * TauCeti.conjWirtingerDeriv G z 1) := (rfl)

private theorem wirtingerDeriv_star (z : ℂ) :
    TauCeti.wirtingerDeriv (star : ℂ → ℂ) z 1 = 0 := by
  have hfd : fderiv ℝ (star : ℂ → ℂ) z = (Complex.conjCLE : ℂ →L[ℝ] ℂ) :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.fderiv
  rw [TauCeti.wirtingerDeriv_apply, hfd]
  simp

private theorem conjWirtingerDeriv_star (z : ℂ) :
    TauCeti.conjWirtingerDeriv (star : ℂ → ℂ) z 1 = 1 := by
  have hfd : fderiv ℝ (star : ℂ → ℂ) z = (Complex.conjCLE : ℂ →L[ℝ] ℂ) :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.fderiv
  rw [TauCeti.conjWirtingerDeriv_apply, hfd]
  apply Complex.ext <;> simp; norm_num

private theorem fderiv_const_mul_mul_star (c z v : ℂ) :
    fderiv ℝ (fun w : ℂ ↦ c * w * star w) z v = c * (v * star z + z * star v) := by
  have hmul : HasFDerivAt (fun w : ℂ ↦ c * (w * star w))
      (c • ((z • (Complex.conjCLE : ℂ →L[ℝ] ℂ)) +
        ((star z) • ContinuousLinearMap.id ℝ ℂ))) z :=
    ((hasFDerivAt_id z).mul (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt).const_mul c
  have heq : (fun w : ℂ ↦ c * w * star w) = fun w ↦ c * (w * star w) := by ext w; ring
  rw [heq, hmul.fderiv]
  simp; ring

private theorem wirtingerDeriv_const_mul_mul_star (c z : ℂ) :
    TauCeti.wirtingerDeriv (fun w : ℂ ↦ c * w * star w) z 1 = c * star z := by
  rw [TauCeti.wirtingerDeriv_apply, fderiv_const_mul_mul_star, fderiv_const_mul_mul_star]
  apply Complex.ext <;> simp <;> ring

private theorem conjWirtingerDeriv_const_mul_mul_star (c z : ℂ) :
    TauCeti.conjWirtingerDeriv (fun w : ℂ ↦ c * w * star w) z 1 = c * z := by
  rw [TauCeti.conjWirtingerDeriv_apply, fderiv_const_mul_mul_star, fderiv_const_mul_mul_star]
  apply Complex.ext <;> simp <;> ring

/-- Canonical fundamental Wirtinger Poisson bracket `{z, z*} = -i`. -/
theorem wirtingerBracket_id_star (z : ℂ) :
    wirtingerBracket id star z = -Complex.I := by
  rw [wirtingerBracket, TauCeti.wirtingerDeriv_id, TauCeti.conjWirtingerDeriv_id,
    wirtingerDeriv_star, conjWirtingerDeriv_star]
  simp

/-- Simp-normal form of the canonical Wirtinger Poisson bracket `{z, conj z} = -i`. -/
@[simp] theorem wirtingerBracket_id_starRingEnd (z : ℂ) :
    wirtingerBracket id (starRingEnd ℂ) z = -Complex.I :=
  wirtingerBracket_id_star z

/-- Wirtinger bracket of Rajeev's Hamiltonian with `z`: `{ℋ, z} = (-η + i ω₁) z`. -/
theorem wirtingerBracket_rajeevComplexHamiltonian_id (η ω₁ : ℝ) (z : ℂ) :
    wirtingerBracket (rajeevComplexHamiltonian η ω₁) id z =
      (-(η : ℂ) + Complex.I * (ω₁ : ℂ)) * z := by
  have hfun : rajeevComplexHamiltonian η ω₁ =
      fun w ↦ ((ω₁ : ℂ) + Complex.I * (η : ℂ)) * w * star w := rfl
  rw [wirtingerBracket, hfun, conjWirtingerDeriv_const_mul_mul_star, TauCeti.wirtingerDeriv_id,
    TauCeti.conjWirtingerDeriv_id]
  apply Complex.ext <;> simp <;> ring

/-- Wirtinger bracket of the conjugate Hamiltonian `star ℋ` with `z*`:
`{star ℋ, z*} = (-η - i ω₁) z*`. -/
theorem wirtingerBracket_star_rajeevComplexHamiltonian_star (η ω₁ : ℝ) (z : ℂ) :
    wirtingerBracket (fun w ↦ star (rajeevComplexHamiltonian η ω₁ w)) star z =
      (-(η : ℂ) - Complex.I * (ω₁ : ℂ)) * star z := by
  have hfun : (fun w ↦ star (rajeevComplexHamiltonian η ω₁ w)) =
      fun w ↦ ((ω₁ : ℂ) - Complex.I * (η : ℂ)) * w * star w := by
    ext w; unfold rajeevComplexHamiltonian; apply Complex.ext <;> simp <;> ring
  rw [wirtingerBracket, hfun, wirtingerDeriv_const_mul_mul_star, wirtingerDeriv_star,
    conjWirtingerDeriv_star]
  apply Complex.ext <;> simp <;> ring

/-- Wirtinger bracket of Rajeev's Hamiltonian `ℋ` with `z*`:
`{ℋ, z*} = (η - i ω₁) z*`. -/
theorem wirtingerBracket_rajeevComplexHamiltonian_star (η ω₁ : ℝ) (z : ℂ) :
    wirtingerBracket (rajeevComplexHamiltonian η ω₁) star z =
      ((η : ℂ) - Complex.I * (ω₁ : ℂ)) * star z := by
  have hfun : rajeevComplexHamiltonian η ω₁ =
      fun w ↦ ((ω₁ : ℂ) + Complex.I * (η : ℂ)) * w * star w := rfl
  rw [wirtingerBracket, hfun, wirtingerDeriv_const_mul_mul_star, wirtingerDeriv_star,
    conjWirtingerDeriv_star]
  apply Complex.ext <;> simp; ring

/-- Along any solution of the underdamped harmonic oscillator `x'' + 2 η x' + ω² x = 0` with
`0 ≤ η < ω`, `dz/dt = {ℋ, z}` and `d(z*)/dt = {star ℋ, z*}` under `wirtingerBracket`. -/
theorem hasDerivAt_rajeevComplexCoord_eq_wirtingerBracket {η ω : ℝ} (hη : 0 ≤ η) (hω : η < ω)
    {x v a : ℝ → ℝ} (hx : ∀ t, HasDerivAt x (v t) t) (hv : ∀ t, HasDerivAt v (a t) t)
    (hosc : ∀ t, a t + 2 * η * v t + ω ^ 2 * x t = 0) (t : ℝ) :
    HasDerivAt (fun τ ↦ rajeevComplexCoord η ω (x τ) (v τ))
      (wirtingerBracket (rajeevComplexHamiltonian η (rajeevFreq η ω)) id
        (rajeevComplexCoord η ω (x t) (v t))) t ∧
    HasDerivAt (fun τ ↦ star (rajeevComplexCoord η ω (x τ) (v τ)))
      (wirtingerBracket (fun w ↦ star (rajeevComplexHamiltonian η (rajeevFreq η ω) w)) star
        (rajeevComplexCoord η ω (x t) (v t))) t := by
  have hz := hasDerivAt_rajeevComplexCoord hη hω hx hv hosc t
  refine ⟨?_, ?_⟩
  · simpa [wirtingerBracket_rajeevComplexHamiltonian_id] using hz
  · have hstar := (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp_hasDerivAt t hz
    refine hstar.congr_deriv ?_
    rw [wirtingerBracket_star_rajeevComplexHamiltonian_star]
    apply Complex.ext <;> simp

/-- Under the Wirtinger bracket `{F, G} = i (∂_{z*} F ∂_z G - ∂_z F ∂_{z*} G)` (so `{z, z*} = -i`),
`{ℋ, z} = (-η + i ω₁) z` and `{star ℋ, z*} = (-η - i ω₁) z*` match `dz/dt` and `d(z*)/dt`, whereas
for `η ≠ 0` and `z ≠ 0`, `{ℋ, z*} = (η - i ω₁) z* ≠ (-η - i ω₁) z*`. -/
theorem wirtingerBracket_rajeevComplexHamiltonian_star_ne {η ω₁ : ℝ} (hη : η ≠ 0) {z : ℂ}
    (hz : z ≠ 0) :
    wirtingerBracket (rajeevComplexHamiltonian η ω₁) id z =
      (-(η : ℂ) + Complex.I * (ω₁ : ℂ)) * z ∧
    wirtingerBracket (fun w ↦ star (rajeevComplexHamiltonian η ω₁ w)) star z =
      (-(η : ℂ) - Complex.I * (ω₁ : ℂ)) * star z ∧
    wirtingerBracket (rajeevComplexHamiltonian η ω₁) star z =
      ((η : ℂ) - Complex.I * (ω₁ : ℂ)) * star z ∧
    wirtingerBracket (rajeevComplexHamiltonian η ω₁) star z ≠
      (-(η : ℂ) - Complex.I * (ω₁ : ℂ)) * star z := by
  refine ⟨wirtingerBracket_rajeevComplexHamiltonian_id η ω₁ z,
    wirtingerBracket_star_rajeevComplexHamiltonian_star η ω₁ z,
    wirtingerBracket_rajeevComplexHamiltonian_star η ω₁ z, fun heq ↦ ?_⟩
  rw [wirtingerBracket_rajeevComplexHamiltonian_star] at heq
  have hcoeff : ((η : ℂ) - Complex.I * (ω₁ : ℂ)) = -(η : ℂ) - Complex.I * (ω₁ : ℂ) :=
    mul_right_cancel₀ (star_ne_zero.2 hz) heq
  have hre := congrArg Complex.re hcoeff; simp at hre; exact hη (by linarith)

/-- Under the Wirtinger bracket `{F, z} = i ∂F/∂z*`, `ℋ = (ω₁ + i η) z z*` generates
`dz/dt = (-η + i ω₁) z`, whereas for `η ≠ 0` and `z ≠ 0` the conjugate expression
`{ℋ, z*} = -i ∂ℋ/∂z = (η - i ω₁) z*` differs in the sign of `η` from `d(z*)/dt = (-η - i ω₁) z*`. -/
theorem wirtinger_rajeevComplexHamiltonian_star_ne {η ω₁ : ℝ} (hη : η ≠ 0) {z : ℂ} (hz : z ≠ 0) :
    Complex.I * (((ω₁ : ℂ) + Complex.I * (η : ℂ)) * z) =
      (-(η : ℂ) + Complex.I * (ω₁ : ℂ)) * z ∧
    -Complex.I * (((ω₁ : ℂ) + Complex.I * (η : ℂ)) * star z) ≠
      (-(η : ℂ) - Complex.I * (ω₁ : ℂ)) * star z := by
  obtain ⟨h1, _, _, hne⟩ := wirtingerBracket_rajeevComplexHamiltonian_star_ne hη hz
  refine ⟨?_, ?_⟩
  · have hmul : Complex.I * (((ω₁ : ℂ) + Complex.I * (η : ℂ)) * z) =
        wirtingerBracket (rajeevComplexHamiltonian η ω₁) id z := by
      rw [wirtingerBracket_rajeevComplexHamiltonian_id]
      apply Complex.ext <;> simp <;> ring
    exact hmul.trans h1
  · have hmul : -Complex.I * (((ω₁ : ℂ) + Complex.I * (η : ℂ)) * star z) =
        wirtingerBracket (rajeevComplexHamiltonian η ω₁) star z := by
      rw [wirtingerBracket_rajeevComplexHamiltonian_star]
      apply Complex.ext <;> simp; ring
    rw [hmul]; exact hne

end Papers.arxiv_0803_2330
