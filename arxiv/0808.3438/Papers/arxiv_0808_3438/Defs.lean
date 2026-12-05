/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Definitions for BCS-Bogoliubov Superconducting Phase Transition

This module provides the core mathematical definitions for the formalization of Shuji Watanabe's
paper *A mathematical proof that the transition to a superconducting state is a second-order
phase transition* (`arXiv:0808.3438v1`, `main.tex`).

## Main declarations

* `Papers.«arxiv-0808.3438».hbar`: reduced Planck constant `\hbar = h / (2 * \pi)`.
* `Papers.«arxiv-0808.3438».IsTransitionTemperature`: Definition 1.1 of `T_c > 0`.
* `Papers.«arxiv-0808.3438».IsSmallCutoff`: smallness assumption on `\varepsilon > 0` ensuring
  the zero-temperature gap `\Delta` in Eq. (2.2) has positive radicand.
* `Papers.«arxiv-0808.3438».bcsIntegrand`, `Papers.«arxiv-0808.3438».gapF`:
  the integrand `h(T, Y, \xi)` and function `F(T, Y)` in Eq. (2.1).
* `Papers.«arxiv-0808.3438».deltaZero`, `Papers.«arxiv-0808.3438».deltaGap`:
  `\Delta_0` and `\Delta` in Eq. (2.2).
* `Papers.«arxiv-0808.3438».domainW₁`, `domainW₂`, `domainW₃`, `domainW₄`, `domainW`:
  the domain `W = W_1 \cup W_2 \cup W_3 \cup W_4 \subset \mathbb{R}^2`.
* `Papers.«arxiv-0808.3438».auxG`, `Papers.«arxiv-0808.3438».auxBigG`:
  the auxiliary hyperbolic functions `g(\eta)` in Eq. (2.3) and `G(\eta)` in
  Eq. (4.1).
* `Papers.«arxiv-0808.3438».potentialV`, `normalPotential`, `gapPotentialDiff`,
  `superPotential`, `thermodynamicalPotential`: `V(T)`, `\Omega_N(T)`, `\delta(T)`, `\Omega_S(T)`,
  and `\Omega(T)` in Eqs. (1.2)–(1.4) and Definition 1.4.
* `Papers.«arxiv-0808.3438».IsSecondOrderPhaseTransition`:
  Definition 1.7 (`\Omega` is `C^1` on `(0, \infty)` and `\partial^2\Omega/\partial T^2` is
  continuous on `(0, \infty) \setminus \{T_c\}` and discontinuous at `T = T_c`).
* `Papers.«arxiv-0808.3438».partialFst`, `Papers.«arxiv-0808.3438».partialSnd`:
  first-order planar partial derivatives on `\mathbb{R} \times \mathbb{R}` and `C^1` helpers.

## Source correspondence

* `main.tex` §1–§2, §4 (Definition 1.1, Eq. (1.1),
  Eq. (1.2), Eq. (1.3), Eq. (1.4), Definition 1.4, Eq. (2.1), Eq. (2.2), Eq. (2.3), Eq. (4.1)).
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff Real

namespace Papers.arxiv_0808_3438

/-! ### 1. Physical constants and transition temperature -/

/-- Reduced Planck constant `\hbar = h / (2 * \pi)`. -/
@[expose] noncomputable def hbar (hPlanck : ℝ) : ℝ :=
  hPlanck / (2 * Real.pi)

/-- Definitional unfolding of `hbar`. -/
theorem hbar_def (hPlanck : ℝ) : hbar hPlanck = hPlanck / (2 * Real.pi) := rfl

/-- Positivity of `hbar` when Planck's constant `hPlanck > 0`. -/
theorem hbar_pos {hPlanck : ℝ} (hh : 0 < hPlanck) : 0 < hbar hPlanck :=
  div_pos hh (mul_pos zero_lt_two Real.pi_pos)

/-- Definition 1.1: `T_c > 0` satisfies
`1 / (U_0 * N_0) = \int_\varepsilon^{\hbar \omega_D / (2 k_B T_c)} (\tanh \eta / \eta) d\eta`. -/
@[expose] def IsTransitionTemperature (ε kB ωD hPlanck N₀ U₀ Tc : ℝ) : Prop :=
  0 < Tc ∧
    1 / (U₀ * N₀) =
      ∫ η in ε..(hbar hPlanck * ωD / (2 * kB * Tc)), Real.tanh η / η

/-- Definitional unfolding of `IsTransitionTemperature`. -/
theorem isTransitionTemperature_def (ε kB ωD hPlanck N₀ U₀ Tc : ℝ) :
    IsTransitionTemperature ε kB ωD hPlanck N₀ U₀ Tc ↔
      0 < Tc ∧
        1 / (U₀ * N₀) =
          ∫ η in ε..(hbar hPlanck * ωD / (2 * kB * Tc)), Real.tanh η / η :=
  Iff.rfl

/-- Smallness condition on the cutoff `\varepsilon > 0`:
`2 * k_B * T_c * \varepsilon * \exp(1 / (U_0 * N_0)) < \hbar \omega_D`.
This ensures both factors inside the square root defining `\Delta` in Eq. (2.2)
are strictly positive, and in particular `2 * k_B * T_c * \varepsilon < \hbar \omega_D`. -/
@[expose] def IsSmallCutoff (ε kB ωD hPlanck N₀ U₀ Tc : ℝ) : Prop :=
  2 * kB * Tc * ε * Real.exp (1 / (U₀ * N₀)) < hbar hPlanck * ωD

/-- Definitional unfolding of `IsSmallCutoff`. -/
theorem isSmallCutoff_def (ε kB ωD hPlanck N₀ U₀ Tc : ℝ) :
    IsSmallCutoff ε kB ωD hPlanck N₀ U₀ Tc ↔
      2 * kB * Tc * ε * Real.exp (1 / (U₀ * N₀)) < hbar hPlanck * ωD :=
  Iff.rfl

/-- Density-of-states regularity needed for `V(T)` in Eq. (1.4) and Remark 1.3:
`N` is nonnegative on `[-\mu, \infty)`, `N(0) > 0`, `N` is interval-integrable on
`[-\mu, -\hbar \omega_D]`, locally integrable on `[\hbar \omega_D, \infty)`, and
`N(\xi) = O(\sqrt{\xi})` as `\xi \to \infty`. -/
@[expose] def IsAdmissibleDOS (ωD hPlanck μ : ℝ) (N : ℝ → ℝ) : Prop :=
  (∀ ξ, -μ ≤ ξ → 0 ≤ N ξ) ∧
    0 < N 0 ∧
    IntervalIntegrable N volume (-μ) (-(hbar hPlanck * ωD)) ∧
    LocallyIntegrableOn N (Ici (hbar hPlanck * ωD)) volume ∧
    N =O[atTop] Real.sqrt

/-- Definitional unfolding of `IsAdmissibleDOS`. -/
theorem isAdmissibleDOS_def (ωD hPlanck μ : ℝ) (N : ℝ → ℝ) :
    IsAdmissibleDOS ωD hPlanck μ N ↔
      (∀ ξ, -μ ≤ ξ → 0 ≤ N ξ) ∧
        0 < N 0 ∧
        IntervalIntegrable N volume (-μ) (-(hbar hPlanck * ωD)) ∧
        LocallyIntegrableOn N (Ici (hbar hPlanck * ωD)) volume ∧
        N =O[atTop] Real.sqrt :=
  Iff.rfl

/-! ### 2. Gap equation kernel `h`, function `F`, zero-temperature gaps, and domain `W` -/

/-- Integrand `h(T, Y, \xi)` of the gap function `F` in Section 2:
`\tanh(\sqrt{\xi^2 + Y} / (2 k_B T)) / \sqrt{\xi^2 + Y}` for `0 < T`, and
`1 / \sqrt{\xi^2 + Y}` for `T = 0`. -/
@[expose] noncomputable def bcsIntegrand (kB T Y ξ : ℝ) : ℝ :=
  if T = 0 then 1 / Real.sqrt (ξ ^ 2 + Y)
  else (1 / Real.sqrt (ξ ^ 2 + Y)) * Real.tanh (Real.sqrt (ξ ^ 2 + Y) / (2 * kB * T))

/-- Definitional unfolding of `bcsIntegrand`. -/
theorem bcsIntegrand_def (kB T Y ξ : ℝ) :
    bcsIntegrand kB T Y ξ =
      if T = 0 then 1 / Real.sqrt (ξ ^ 2 + Y)
      else (1 / Real.sqrt (ξ ^ 2 + Y)) * Real.tanh (Real.sqrt (ξ ^ 2 + Y) / (2 * kB * T)) :=
  rfl

/-- Evaluation of `bcsIntegrand` at `T = 0`. -/
@[simp, grind =]
theorem bcsIntegrand_zero (kB Y ξ : ℝ) :
    bcsIntegrand kB 0 Y ξ = 1 / Real.sqrt (ξ ^ 2 + Y) := by
  simp [bcsIntegrand_def]

/-- Evaluation of `bcsIntegrand` for `T \neq 0`. -/
theorem bcsIntegrand_of_ne_zero (kB : ℝ) {T : ℝ} (hT : T ≠ 0) (Y ξ : ℝ) :
    bcsIntegrand kB T Y ξ =
      (1 / Real.sqrt (ξ ^ 2 + Y)) * Real.tanh (Real.sqrt (ξ ^ 2 + Y) / (2 * kB * T)) := by
  simp [bcsIntegrand_def, hT]

/-- The gap function `F(T, Y)` defined in Eq. (2.1):
`F(T, Y) = \int_{2 k_B T_c \varepsilon}^{\hbar \omega_D} h(T, Y, \xi) d\xi - 1 / (U_0 N_0)`. -/
@[expose] noncomputable def gapF (ε kB ωD hPlanck N₀ U₀ Tc T Y : ℝ) : ℝ :=
  (∫ ξ in (2 * kB * Tc * ε)..(hbar hPlanck * ωD), bcsIntegrand kB T Y ξ) - 1 / (U₀ * N₀)

/-- Definitional unfolding of `gapF`. -/
theorem gapF_def (ε kB ωD hPlanck N₀ U₀ Tc T Y : ℝ) :
    gapF ε kB ωD hPlanck N₀ U₀ Tc T Y =
      (∫ ξ in (2 * kB * Tc * ε)..(hbar hPlanck * ωD), bcsIntegrand kB T Y ξ) - 1 / (U₀ * N₀) :=
  rfl

/-- The `\varepsilon = 0` BCS gap `\Delta_0 = \hbar \omega_D / \sinh(1 / (U_0 N_0))`
from Eq. (2.2). -/
@[expose] noncomputable def deltaZero (ωD hPlanck N₀ U₀ : ℝ) : ℝ :=
  hbar hPlanck * ωD / Real.sinh (1 / (U₀ * N₀))

/-- Definitional unfolding of `deltaZero`. -/
theorem deltaZero_def (ωD hPlanck N₀ U₀ : ℝ) :
    deltaZero ωD hPlanck N₀ U₀ = hbar hPlanck * ωD / Real.sinh (1 / (U₀ * N₀)) :=
  rfl

/-- The cutoff zero-temperature gap `\Delta` from Eq. (2.2). -/
@[expose] noncomputable def deltaGap (ε kB ωD hPlanck N₀ U₀ Tc : ℝ) : ℝ :=
  Real.sqrt
      ((hbar hPlanck * ωD - 2 * kB * Tc * ε * Real.exp (1 / (U₀ * N₀))) *
        (hbar hPlanck * ωD - 2 * kB * Tc * ε * Real.exp (-(1 / (U₀ * N₀))))) /
    Real.sinh (1 / (U₀ * N₀))

/-- Definitional unfolding of `deltaGap`. -/
theorem deltaGap_def (ε kB ωD hPlanck N₀ U₀ Tc : ℝ) :
    deltaGap ε kB ωD hPlanck N₀ U₀ Tc =
      Real.sqrt
          ((hbar hPlanck * ωD - 2 * kB * Tc * ε * Real.exp (1 / (U₀ * N₀))) *
            (hbar hPlanck * ωD - 2 * kB * Tc * ε * Real.exp (-(1 / (U₀ * N₀))))) /
        Real.sinh (1 / (U₀ * N₀)) :=
  rfl

/-- Domain component `W_1 = \{ (T, Y) \in \mathbb{R}^2 : 0 < T < T_c,\ 0 < Y < 2\Delta_0^2 \}`. -/
@[expose] def domainW₁ (ωD hPlanck N₀ U₀ Tc : ℝ) : Set (ℝ × ℝ) :=
  { p | 0 < p.1 ∧ p.1 < Tc ∧ 0 < p.2 ∧ p.2 < 2 * deltaZero ωD hPlanck N₀ U₀ ^ 2 }

/-- Domain component `W_2 = \{ (0, Y) \in \mathbb{R}^2 : 0 < Y < 2\Delta_0^2 \}`. -/
@[expose] def domainW₂ (ωD hPlanck N₀ U₀ : ℝ) : Set (ℝ × ℝ) :=
  { p | p.1 = 0 ∧ 0 < p.2 ∧ p.2 < 2 * deltaZero ωD hPlanck N₀ U₀ ^ 2 }

/-- Domain component `W_3 = \{ (T, 0) \in \mathbb{R}^2 : 0 < T \leq T_c \}`. -/
@[expose] def domainW₃ (Tc : ℝ) : Set (ℝ × ℝ) :=
  { p | 0 < p.1 ∧ p.1 ≤ Tc ∧ p.2 = 0 }

/-- Domain component `W_4 = \{ (T_c, Y) \in \mathbb{R}^2 : 0 < Y < 2\Delta_0^2 \}`. -/
@[expose] def domainW₄ (ωD hPlanck N₀ U₀ Tc : ℝ) : Set (ℝ × ℝ) :=
  { p | p.1 = Tc ∧ 0 < p.2 ∧ p.2 < 2 * deltaZero ωD hPlanck N₀ U₀ ^ 2 }

/-- Full domain `W = W_1 \cup W_2 \cup W_3 \cup W_4 \subset \mathbb{R}^2`. -/
@[expose] def domainW (ωD hPlanck N₀ U₀ Tc : ℝ) : Set (ℝ × ℝ) :=
  domainW₁ ωD hPlanck N₀ U₀ Tc ∪ domainW₂ ωD hPlanck N₀ U₀ ∪
    domainW₃ Tc ∪ domainW₄ ωD hPlanck N₀ U₀ Tc

@[simp, grind =]
theorem mem_domainW₁ {ωD hPlanck N₀ U₀ Tc : ℝ} {p : ℝ × ℝ} :
    p ∈ domainW₁ ωD hPlanck N₀ U₀ Tc ↔
      0 < p.1 ∧ p.1 < Tc ∧ 0 < p.2 ∧ p.2 < 2 * deltaZero ωD hPlanck N₀ U₀ ^ 2 :=
  Iff.rfl

@[simp, grind =]
theorem mem_domainW₂ {ωD hPlanck N₀ U₀ : ℝ} {p : ℝ × ℝ} :
    p ∈ domainW₂ ωD hPlanck N₀ U₀ ↔
      p.1 = 0 ∧ 0 < p.2 ∧ p.2 < 2 * deltaZero ωD hPlanck N₀ U₀ ^ 2 :=
  Iff.rfl

@[simp, grind =]
theorem mem_domainW₃ {Tc : ℝ} {p : ℝ × ℝ} :
    p ∈ domainW₃ Tc ↔ 0 < p.1 ∧ p.1 ≤ Tc ∧ p.2 = 0 :=
  Iff.rfl

@[simp, grind =]
theorem mem_domainW₄ {ωD hPlanck N₀ U₀ Tc : ℝ} {p : ℝ × ℝ} :
    p ∈ domainW₄ ωD hPlanck N₀ U₀ Tc ↔
      p.1 = Tc ∧ 0 < p.2 ∧ p.2 < 2 * deltaZero ωD hPlanck N₀ U₀ ^ 2 :=
  Iff.rfl

/-- Membership characterization of `W`. -/
theorem mem_domainW_iff {ωD hPlanck N₀ U₀ Tc : ℝ} (hTc : 0 < Tc)
    (hΔ₀ : 0 < deltaZero ωD hPlanck N₀ U₀) {p : ℝ × ℝ} :
    p ∈ domainW ωD hPlanck N₀ U₀ Tc ↔
      (0 < p.1 ∧ p.1 ≤ Tc ∧ 0 ≤ p.2 ∧ p.2 < 2 * deltaZero ωD hPlanck N₀ U₀ ^ 2) ∨
      (p.1 = 0 ∧ 0 < p.2 ∧ p.2 < 2 * deltaZero ωD hPlanck N₀ U₀ ^ 2) := by
  have h2Δ : 0 < 2 * deltaZero ωD hPlanck N₀ U₀ ^ 2 := by positivity
  simp only [domainW, mem_union, mem_domainW₁, mem_domainW₂, mem_domainW₃, mem_domainW₄]
  constructor
  · rintro (((⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3⟩) | ⟨h1, h2, h3⟩) | ⟨h1, h2, h3⟩)
    · exact Or.inl ⟨h1, h2.le, h3.le, h4⟩
    · exact Or.inr ⟨h1, h2, h3⟩
    · refine Or.inl ⟨h1, h2, h3.symm.le, ?_⟩
      rw [h3]; exact h2Δ
    · exact Or.inl ⟨h1 ▸ hTc, h1.le, h2.le, h3⟩
  · rintro (⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3⟩)
    · rcases eq_or_lt_of_le h2 with rfl | hlt
      · rcases eq_or_lt_of_le h3 with h0 | hpos
        · exact Or.inl (Or.inr ⟨h1, le_rfl, h0.symm⟩)
        · exact Or.inr ⟨rfl, hpos, h4⟩
      · rcases eq_or_lt_of_le h3 with h0 | hpos
        · exact Or.inl (Or.inr ⟨h1, hlt.le, h0.symm⟩)
        · exact Or.inl (Or.inl (Or.inl ⟨h1, hlt, hpos, h4⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨h1, h2, h3⟩))

/-! ### 3. Auxiliary hyperbolic functions `g` and `G` -/

/-- Auxiliary function `g(\eta)` defined in Eq. (2.3):
`g(\eta) = (\mathrm{sech}^2 \eta - \tanh \eta / \eta) / \eta^2` for `\eta \neq 0`,
and `g(0) = -2/3`. -/
@[expose] noncomputable def auxG (η : ℝ) : ℝ :=
  if η = 0 then -(2 / 3 : ℝ)
  else (1 / Real.cosh η ^ 2 - Real.tanh η / η) / η ^ 2

/-- Definitional unfolding of `auxG`. -/
theorem auxG_def (η : ℝ) :
    auxG η =
      if η = 0 then -(2 / 3 : ℝ)
      else (1 / Real.cosh η ^ 2 - Real.tanh η / η) / η ^ 2 :=
  rfl

@[simp, grind =]
theorem auxG_zero : auxG 0 = -(2 / 3 : ℝ) := by
  simp [auxG_def]

theorem auxG_of_ne_zero {η : ℝ} (hη : η ≠ 0) :
    auxG η = (1 / Real.cosh η ^ 2 - Real.tanh η / η) / η ^ 2 := by
  simp [auxG_def, hη]

/-- Auxiliary function `G(\eta)` defined in Eq. (4.1):
`G(\eta) = (3 g(\eta) + 2 \tanh \eta / (\eta \cosh^2 \eta)) / \eta^2` for `\eta \neq 0`,
and `G(0) = -16/15`. -/
@[expose] noncomputable def auxBigG (η : ℝ) : ℝ :=
  if η = 0 then -(16 / 15 : ℝ)
  else (3 * auxG η + 2 * (Real.tanh η / (η * Real.cosh η ^ 2))) / η ^ 2

/-- Definitional unfolding of `auxBigG`. -/
theorem auxBigG_def (η : ℝ) :
    auxBigG η =
      if η = 0 then -(16 / 15 : ℝ)
      else (3 * auxG η + 2 * (Real.tanh η / (η * Real.cosh η ^ 2))) / η ^ 2 :=
  rfl

@[simp, grind =]
theorem auxBigG_zero : auxBigG 0 = -(16 / 15 : ℝ) := by
  simp [auxBigG_def]

theorem auxBigG_of_ne_zero {η : ℝ} (hη : η ≠ 0) :
    auxBigG η = (3 * auxG η + 2 * (Real.tanh η / (η * Real.cosh η ^ 2))) / η ^ 2 := by
  simp [auxBigG_def, hη]

/-! ### 4. Thermodynamical potential and second-order phase transition -/

/-- The high- and low-energy term `V(T)` in Eq. (1.4):
`V(T) = 2 \int_{-\mu}^{-\hbar\omega_D} \xi N(\xi)\,d\xi`
`  - 2 k_B T \int_{-\mu}^{-\hbar\omega_D} N(\xi) \ln(1 + e^{\xi/(k_B T)})\,d\xi`
`  - 2 k_B T \int_{\hbar\omega_D}^{\infty} N(\xi) \ln(1 + e^{-\xi/(k_B T)})\,d\xi`. -/
@[expose] noncomputable def potentialV (kB ωD hPlanck μ : ℝ) (N : ℝ → ℝ) (T : ℝ) : ℝ :=
  2 * (∫ ξ in (-μ)..(-(hbar hPlanck * ωD)), ξ * N ξ) -
    2 * kB * T *
      (∫ ξ in (-μ)..(-(hbar hPlanck * ωD)), N ξ * Real.log (1 + Real.exp (ξ / (kB * T)))) -
    2 * kB * T *
      (∫ ξ in Ici (hbar hPlanck * ωD), N ξ * Real.log (1 + Real.exp (-ξ / (kB * T))))

/-- Definitional unfolding of `potentialV`. -/
theorem potentialV_def (kB ωD hPlanck μ : ℝ) (N : ℝ → ℝ) (T : ℝ) :
    potentialV kB ωD hPlanck μ N T =
      2 * (∫ ξ in (-μ)..(-(hbar hPlanck * ωD)), ξ * N ξ) -
        2 * kB * T *
          (∫ ξ in (-μ)..(-(hbar hPlanck * ωD)), N ξ * Real.log (1 + Real.exp (ξ / (kB * T)))) -
        2 * kB * T *
          (∫ ξ in Ici (hbar hPlanck * ωD), N ξ * Real.log (1 + Real.exp (-ξ / (kB * T)))) :=
  rfl

/-- The normal-state thermodynamical potential `\Omega_N(T)` in Eq. (1.2). -/
@[expose] noncomputable def normalPotential
    (ε kB ωD hPlanck μ : ℝ) (N : ℝ → ℝ) (Tc T : ℝ) : ℝ :=
  -2 * N 0 * (∫ ξ in (2 * kB * Tc * ε)..(hbar hPlanck * ωD), ξ) -
    4 * N 0 * kB * T *
      (∫ ξ in (2 * kB * Tc * ε)..(hbar hPlanck * ωD), Real.log (1 + Real.exp (-ξ / (kB * T)))) +
    potentialV kB ωD hPlanck μ N T

/-- Definitional unfolding of `normalPotential`. -/
theorem normalPotential_def (ε kB ωD hPlanck μ : ℝ) (N : ℝ → ℝ) (Tc T : ℝ) :
    normalPotential ε kB ωD hPlanck μ N Tc T =
      -2 * N 0 * (∫ ξ in (2 * kB * Tc * ε)..(hbar hPlanck * ωD), ξ) -
        4 * N 0 * kB * T *
          (∫ ξ in (2 * kB * Tc * ε)..(hbar hPlanck * ωD), Real.log (1 + Real.exp (-ξ / (kB * T)))) +
        potentialV kB ωD hPlanck μ N T :=
  rfl

/-- The superconducting condensation difference `\delta(T)` in Eq. (1.3) for a squared
gap function `f : \mathbb{R} \to \mathbb{R}`. -/
@[expose] noncomputable def gapPotentialDiff
    (ε kB ωD hPlanck N₀ U₀ Tc : ℝ) (f : ℝ → ℝ) (T : ℝ) : ℝ :=
  f T / U₀ -
    2 * N₀ *
      (∫ ξ in (2 * kB * Tc * ε)..(hbar hPlanck * ωD), Real.sqrt (ξ ^ 2 + f T) - ξ) -
    4 * N₀ * kB * T *
      (∫ ξ in (2 * kB * Tc * ε)..(hbar hPlanck * ωD),
        Real.log
          ((1 + Real.exp (-Real.sqrt (ξ ^ 2 + f T) / (kB * T))) /
            (1 + Real.exp (-ξ / (kB * T)))))

/-- Definitional unfolding of `gapPotentialDiff`. -/
theorem gapPotentialDiff_def (ε kB ωD hPlanck N₀ U₀ Tc : ℝ) (f : ℝ → ℝ) (T : ℝ) :
    gapPotentialDiff ε kB ωD hPlanck N₀ U₀ Tc f T =
      f T / U₀ -
        2 * N₀ *
          (∫ ξ in (2 * kB * Tc * ε)..(hbar hPlanck * ωD), Real.sqrt (ξ ^ 2 + f T) - ξ) -
        4 * N₀ * kB * T *
          (∫ ξ in (2 * kB * Tc * ε)..(hbar hPlanck * ωD),
            Real.log
              ((1 + Real.exp (-Real.sqrt (ξ ^ 2 + f T) / (kB * T))) /
                (1 + Real.exp (-ξ / (kB * T))))) :=
  rfl

/-- The superconducting-state thermodynamical potential `\Omega_S(T) = \Omega_N(T) + \delta(T)`. -/
@[expose] noncomputable def superPotential
    (ε kB ωD hPlanck μ : ℝ) (N : ℝ → ℝ) (U₀ Tc : ℝ) (f : ℝ → ℝ) (T : ℝ) : ℝ :=
  normalPotential ε kB ωD hPlanck μ N Tc T + gapPotentialDiff ε kB ωD hPlanck (N 0) U₀ Tc f T

/-- Definitional unfolding of `superPotential`. -/
theorem superPotential_def
    (ε kB ωD hPlanck μ : ℝ) (N : ℝ → ℝ) (U₀ Tc : ℝ) (f : ℝ → ℝ) (T : ℝ) :
    superPotential ε kB ωD hPlanck μ N U₀ Tc f T =
      normalPotential ε kB ωD hPlanck μ N Tc T + gapPotentialDiff ε kB ωD hPlanck (N 0) U₀ Tc f T :=
  rfl

/-- The thermodynamical potential `\Omega(T)` in Definition 1.4:
`\Omega_S(T)` for `T \leq T_c` (in particular `0 < T \leq T_c`), and `\Omega_N(T)` for `T > T_c`. -/
@[expose] noncomputable def thermodynamicalPotential
    (ε kB ωD hPlanck μ : ℝ) (N : ℝ → ℝ) (U₀ Tc : ℝ) (f : ℝ → ℝ) (T : ℝ) : ℝ :=
  if T ≤ Tc then superPotential ε kB ωD hPlanck μ N U₀ Tc f T
  else normalPotential ε kB ωD hPlanck μ N Tc T

/-- Definitional unfolding of `thermodynamicalPotential`. -/
theorem thermodynamicalPotential_def
    (ε kB ωD hPlanck μ : ℝ) (N : ℝ → ℝ) (U₀ Tc : ℝ) (f : ℝ → ℝ) (T : ℝ) :
    thermodynamicalPotential ε kB ωD hPlanck μ N U₀ Tc f T =
      if T ≤ Tc then superPotential ε kB ωD hPlanck μ N U₀ Tc f T
      else normalPotential ε kB ωD hPlanck μ N Tc T :=
  rfl

@[simp, grind =]
theorem thermodynamicalPotential_of_le
    {ε kB ωD hPlanck μ : ℝ} {N : ℝ → ℝ} {U₀ Tc T : ℝ} {f : ℝ → ℝ} (hT : T ≤ Tc) :
    thermodynamicalPotential ε kB ωD hPlanck μ N U₀ Tc f T =
      superPotential ε kB ωD hPlanck μ N U₀ Tc f T := by
  simp [thermodynamicalPotential_def, hT]

@[simp, grind =]
theorem thermodynamicalPotential_of_gt
    {ε kB ωD hPlanck μ : ℝ} {N : ℝ → ℝ} {U₀ Tc T : ℝ} {f : ℝ → ℝ} (hT : Tc < T) :
    thermodynamicalPotential ε kB ωD hPlanck μ N U₀ Tc f T =
      normalPotential ε kB ωD hPlanck μ N Tc T := by
  simp [thermodynamicalPotential_def, hT.not_ge]

/-- Definition 1.7: The transition at `T_c` is a second-order phase transition if:
(a) `\Omega` is of class `C^1` on `(0, \infty)`;
(b) `\partial^2\Omega/\partial T^2` (i.e. `iteratedDeriv 2 \Omega`) is continuous on
`(0, \infty) \setminus \{T_c\}` and discontinuous at `T = T_c`. -/
@[expose] def IsSecondOrderPhaseTransition (Tc : ℝ) (Ω : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 1 Ω (Ioi 0) ∧
    ContinuousOn (iteratedDeriv 2 Ω) (Ioi 0 \ {Tc}) ∧
    ¬ ContinuousAt (iteratedDeriv 2 Ω) Tc

/-- Definitional unfolding of `IsSecondOrderPhaseTransition`. -/
theorem isSecondOrderPhaseTransition_def (Tc : ℝ) (Ω : ℝ → ℝ) :
    IsSecondOrderPhaseTransition Tc Ω ↔
      ContDiffOn ℝ 1 Ω (Ioi 0) ∧
        ContinuousOn (iteratedDeriv 2 Ω) (Ioi 0 \ {Tc}) ∧
        ¬ ContinuousAt (iteratedDeriv 2 Ω) Tc :=
  Iff.rfl

/-! ### 5. Planar partial derivatives and `C^1` regularity helpers -/

/-- First-order partial derivative of `F : ℝ × ℝ → ℝ` in the first coordinate at `p = (x, y)`. -/
@[expose] noncomputable def partialFst (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  deriv (fun x ↦ F (x, p.2)) p.1

/-- First-order partial derivative of `F : ℝ × ℝ → ℝ` in the second coordinate at `p = (x, y)`. -/
@[expose] noncomputable def partialSnd (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  deriv (fun y ↦ F (p.1, y)) p.2

/-- On an open set `Ω`, a `C¹` map `F : ℝ × ℝ → ℝ` has Fréchet derivative at `p ∈ Ω` given by
`partialFst F p • fst + partialSnd F p • snd`. -/
theorem hasFDerivAt_of_partial_real {Ω : Set (ℝ × ℝ)} {F : ℝ × ℝ → ℝ}
    (hF : ContDiffOn ℝ 1 F Ω) (hΩ : IsOpen Ω) {p : ℝ × ℝ} (hp : p ∈ Ω) :
    HasFDerivAt F
      (partialFst F p • ContinuousLinearMap.fst ℝ ℝ ℝ +
        partialSnd F p • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  have hfd := ((hF.contDiffAt (hΩ.mem_nhds hp)).differentiableAt one_ne_zero).hasFDerivAt
  have h1 : partialFst F p = fderiv ℝ F p (1, 0) :=
    (hfd.comp_hasDerivAt p.1 ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))).deriv
  have h2 : partialSnd F p = fderiv ℝ F p (0, 1) :=
    (hfd.comp_hasDerivAt p.2 ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))).deriv
  convert hfd using 1
  ext <;> simp [h1, h2]

/-- If `F : ℝ × ℝ → ℝ` is `C^(n + 1)` on an open set `Ω`, then `partialFst F` is `C^n` on `Ω`. -/
theorem contDiffOn_partialFst {n : WithTop ℕ∞} {Ω : Set (ℝ × ℝ)} {F : ℝ × ℝ → ℝ}
    (hF : ContDiffOn ℝ (n + 1) F Ω) (hΩ : IsOpen Ω) :
    ContDiffOn ℝ n (partialFst F) Ω := by
  have h1 : (1 : WithTop ℕ∞) ≤ n + 1 := le_add_of_nonneg_left zero_le
  refine ((hF.fderiv_of_isOpen hΩ le_rfl).clm_apply
    (contDiffOn_const (c := ((1 : ℝ), (0 : ℝ))))).congr fun p hp ↦ ?_
  have hfd := ((hF.contDiffAt (hΩ.mem_nhds hp)).differentiableAt
    (ne_of_gt (lt_of_lt_of_le zero_lt_one h1))).hasFDerivAt
  exact (hfd.comp_hasDerivAt p.1 ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))).deriv

/-- If `F : ℝ × ℝ → ℝ` is `C^(n + 1)` on an open set `Ω`, then `partialSnd F` is `C^n` on `Ω`. -/
theorem contDiffOn_partialSnd {n : WithTop ℕ∞} {Ω : Set (ℝ × ℝ)} {F : ℝ × ℝ → ℝ}
    (hF : ContDiffOn ℝ (n + 1) F Ω) (hΩ : IsOpen Ω) :
    ContDiffOn ℝ n (partialSnd F) Ω := by
  have h1 : (1 : WithTop ℕ∞) ≤ n + 1 := le_add_of_nonneg_left zero_le
  refine ((hF.fderiv_of_isOpen hΩ le_rfl).clm_apply
    (contDiffOn_const (c := ((0 : ℝ), (1 : ℝ))))).congr fun p hp ↦ ?_
  have hfd := ((hF.contDiffAt (hΩ.mem_nhds hp)).differentiableAt
    (ne_of_gt (lt_of_lt_of_le zero_lt_one h1))).hasFDerivAt
  exact (hfd.comp_hasDerivAt p.2 ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))).deriv

/-- Scalar chain rule along a graph `t ↦ (t, y t)` for a `C¹` function `F : ℝ × ℝ → ℝ` on an
open set `Ω`. -/
theorem hasDerivAt_comp_graph_real {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {F : ℝ × ℝ → ℝ}
    (hF : ContDiffOn ℝ 1 F Ω) {y : ℝ → ℝ} {y' z : ℝ}
    (hp : (z, y z) ∈ Ω) (hy : HasDerivAt y y' z) :
    HasDerivAt (fun t ↦ F (t, y t))
      (partialFst F (z, y z) + partialSnd F (z, y z) * y') z := by
  simpa [Function.comp_def, smul_eq_mul, mul_comm] using
    (hasFDerivAt_of_partial_real hF hΩ hp).comp_hasDerivAt z ((hasDerivAt_id z).prodMk hy)

/-- If `g : ℝ × ℝ → ℝ` has continuous coordinate partial derivatives `g₁, g₂` on an open set `U`,
then `g` has Fréchet derivative `g₁ p • fst + g₂ p • snd` at every `p ∈ U`. -/
theorem hasFDerivAt_of_continuous_partials {g g₁ g₂ : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hg₁_cont : ContinuousOn g₁ U) (hg₂_cont : ContinuousOn g₂ U)
    (hg₁ : ∀ p ∈ U, HasDerivAt (fun x ↦ g (x, p.2)) (g₁ p) p.1)
    (hg₂ : ∀ p ∈ U, HasDerivAt (fun y ↦ g (p.1, y)) (g₂ p) p.2)
    {p : ℝ × ℝ} (hp : p ∈ U) :
    HasFDerivAt g
      (g₁ p • ContinuousLinearMap.fst ℝ ℝ ℝ + g₂ p • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨δ₀, hδ₀, hball⟩ := Metric.isOpen_iff.mp hU p hp
  have hg₁_at : ContinuousAt g₁ p := hg₁_cont.continuousAt (hU.mem_nhds hp)
  have hg₂_at : ContinuousAt g₂ p := hg₂_cont.continuousAt (hU.mem_nhds hp)
  obtain ⟨δ₁, hδ₁, h1⟩ := Metric.continuousAt_iff.mp hg₁_at (c / 2) (half_pos hc)
  obtain ⟨δ₂, hδ₂, h2⟩ := Metric.continuousAt_iff.mp hg₂_at (c / 2) (half_pos hc)
  let δ : ℝ := min δ₀ (min δ₁ δ₂)
  have hδ : 0 < δ := lt_min hδ₀ (lt_min hδ₁ hδ₂)
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ × ℝ) hδ] with h hh
  rw [Metric.mem_ball, dist_zero_right] at hh
  have hh₁ : |h.1| < δ := (norm_fst_le h).trans_lt hh
  have hh₂ : |h.2| < δ := (norm_snd_le h).trans_lt hh
  have hmem_x : ∀ t ∈ uIcc p.1 (p.1 + h.1),
      (t, p.2 + h.2) ∈ U ∧ dist (t, p.2 + h.2) p < δ₁ := by
    intro t ht
    have hdt : |t - p.1| ≤ |h.1| := by
      rw [Set.mem_uIcc] at ht
      rcases ht with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rw [abs_le] <;> constructor <;>
        linarith [neg_abs_le h.1, le_abs_self h.1]
    have hdp : dist (t, p.2 + h.2) p < δ := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, add_sub_cancel_left]
      exact max_lt (hdt.trans_lt hh₁) hh₂
    exact ⟨hball (hdp.trans_le (min_le_left _ _)),
      hdp.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩
  have hmem_y : ∀ s ∈ uIcc p.2 (p.2 + h.2), (p.1, s) ∈ U ∧ dist (p.1, s) p < δ₂ := by
    intro s hs
    have hds : |s - p.2| ≤ |h.2| := by
      rw [Set.mem_uIcc] at hs
      rcases hs with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rw [abs_le] <;> constructor <;>
        linarith [neg_abs_le h.2, le_abs_self h.2]
    have hdp : dist (p.1, s) p < δ := by
      rw [Prod.dist_eq, dist_self, Real.dist_eq, max_eq_right (abs_nonneg _)]
      exact hds.trans_lt hh₂
    exact ⟨hball (hdp.trans_le (min_le_left _ _)),
      hdp.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩
  have hest1 :
      |g (p.1 + h.1, p.2 + h.2) - g (p.1, p.2 + h.2) - g₁ p * h.1| ≤ (c / 2) * |h.1| := by
    have hconv : Convex ℝ (uIcc p.1 (p.1 + h.1)) := convex_uIcc _ _
    have hd : ∀ t ∈ uIcc p.1 (p.1 + h.1),
        HasDerivWithinAt (fun x ↦ g (x, p.2 + h.2) - g₁ p * x) (g₁ (t, p.2 + h.2) - g₁ p)
          (uIcc p.1 (p.1 + h.1)) t := fun t ht ↦
      ((hg₁ (t, p.2 + h.2) (hmem_x t ht).1).sub
        ((hasDerivAt_id t).const_mul (g₁ p) |>.congr_deriv (mul_one _))).hasDerivWithinAt
    have hbd : ∀ t ∈ uIcc p.1 (p.1 + h.1), ‖g₁ (t, p.2 + h.2) - g₁ p‖ ≤ c / 2 := fun t ht ↦ by
      rw [Real.norm_eq_abs, ← Real.dist_eq]; exact (h1 (hmem_x t ht).2).le
    have hm := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le hd hbd
      left_mem_uIcc right_mem_uIcc
    simp only [Real.norm_eq_abs, add_sub_cancel_left] at hm
    convert hm using 1
    congr 1; ring
  have hest2 : |g (p.1, p.2 + h.2) - g p - g₂ p * h.2| ≤ (c / 2) * |h.2| := by
    have hconv : Convex ℝ (uIcc p.2 (p.2 + h.2)) := convex_uIcc _ _
    have hd : ∀ s ∈ uIcc p.2 (p.2 + h.2),
        HasDerivWithinAt (fun y ↦ g (p.1, y) - g₂ p * y) (g₂ (p.1, s) - g₂ p)
          (uIcc p.2 (p.2 + h.2)) s := fun s hs ↦
      ((hg₂ (p.1, s) (hmem_y s hs).1).sub
        ((hasDerivAt_id s).const_mul (g₂ p) |>.congr_deriv (mul_one _))).hasDerivWithinAt
    have hbd : ∀ s ∈ uIcc p.2 (p.2 + h.2), ‖g₂ (p.1, s) - g₂ p‖ ≤ c / 2 := fun s hs ↦ by
      rw [Real.norm_eq_abs, ← Real.dist_eq]; exact (h2 (hmem_y s hs).2).le
    have hm := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le hd hbd
      left_mem_uIcc right_mem_uIcc
    simp only [Real.norm_eq_abs, add_sub_cancel_left] at hm
    convert hm using 1
    congr 1; ring
  have hcomb : g (p + h) - g p -
      ((g₁ p • ContinuousLinearMap.fst ℝ ℝ ℝ + g₂ p • ContinuousLinearMap.snd ℝ ℝ ℝ) h) =
      (g (p.1 + h.1, p.2 + h.2) - g (p.1, p.2 + h.2) - g₁ p * h.1) +
        (g (p.1, p.2 + h.2) - g p - g₂ p * h.2) := by
    simp only [ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      add_apply, smul_apply, smul_eq_mul]
    change g (p.1 + h.1, p.2 + h.2) - g p - (g₁ p * h.1 + g₂ p * h.2) = _
    ring
  rw [Real.norm_eq_abs, hcomb]
  calc |((g (p.1 + h.1, p.2 + h.2) - g (p.1, p.2 + h.2) - g₁ p * h.1) +
          (g (p.1, p.2 + h.2) - g p - g₂ p * h.2))|
      ≤ |g (p.1 + h.1, p.2 + h.2) - g (p.1, p.2 + h.2) - g₁ p * h.1| +
          |g (p.1, p.2 + h.2) - g p - g₂ p * h.2| := abs_add_le _ _
    _ ≤ (c / 2) * |h.1| + (c / 2) * |h.2| := add_le_add hest1 hest2
    _ ≤ (c / 2) * ‖h‖ + (c / 2) * ‖h‖ := by
        gcongr
        · exact norm_fst_le h
        · exact norm_snd_le h
    _ = c * ‖h‖ := by ring

/-- If `g : ℝ × ℝ → ℝ` has continuous coordinate partial derivatives `g₁, g₂` on an open set `U`,
then `g` is `C¹` on `U`. -/
theorem contDiffOn_one_of_continuous_partials {g g₁ g₂ : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hg₁_cont : ContinuousOn g₁ U) (hg₂_cont : ContinuousOn g₂ U)
    (hg₁ : ∀ p ∈ U, HasDerivAt (fun x ↦ g (x, p.2)) (g₁ p) p.1)
    (hg₂ : ∀ p ∈ U, HasDerivAt (fun y ↦ g (p.1, y)) (g₂ p) p.2) :
    ContDiffOn ℝ 1 g U := by
  rw [show (1 : WithTop ℕ∞) = (0 : ℕ) + 1 by rfl,
    contDiffOn_succ_iff_fderivWithin hU.uniqueDiffOn]
  refine ⟨fun p hp ↦ (hasFDerivAt_of_continuous_partials hU hg₁_cont hg₂_cont hg₁ hg₂ hp
    ).differentiableAt.differentiableWithinAt, fun h0 ↦ by simp at h0, ?_⟩
  rw [Nat.cast_zero, contDiffOn_zero]
  have hcont : ContinuousOn (fun p ↦ g₁ p • ContinuousLinearMap.fst ℝ ℝ ℝ +
      g₂ p • ContinuousLinearMap.snd ℝ ℝ ℝ) U :=
    (hg₁_cont.smul continuousOn_const).add (hg₂_cont.smul continuousOn_const)
  refine hcont.congr fun p hp ↦ ?_
  rw [(hasFDerivAt_of_continuous_partials hU hg₁_cont hg₂_cont hg₁ hg₂ hp
    ).hasFDerivWithinAt.fderivWithin (hU.uniqueDiffWithinAt hp)]

end Papers.arxiv_0808_3438
