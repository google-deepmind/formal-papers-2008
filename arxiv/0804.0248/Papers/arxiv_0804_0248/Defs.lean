module

public import PaperLib.Analysis.ODE.PlanarEquilibrium
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Topology.EMetricSpace.Lipschitz

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.ExistUnique

/-!
# Preliminaries and First Observations for Transient Competition (`arXiv:0804.0248v1`, Section 2)

Formalization of Section 2 (`\label{Section: def}`, `\label{Section: First Observations}`) and the
orbit-shift exclusion proposition (`\label{Prop: Psi on Neg phi}`, Section 3.1) of Judy Day,
Jonathan Rubin, and Carson C. Chow, *Competition between transients in the rate of approach to a
fixed point* (`arXiv:0804.0248v1`, DOI `10.1137/080718929`,
`Day_Article.tex`):

1. **Planar autonomous ODEs, nonnegative quadrant, and standing assumptions**:
   - `nonnegQuad` ($\mathbb{R}^{2+} = [0, \infty) \times [0, \infty)$), `planarField`
     ($(x, y) \mapsto (f(x, y), g(x, y))$), `IsSolOn`, `IsForwardSol`.
   - `IsStableRealNodeAtZero` (`(A1)`: `(0, 0)` is a Lyapunov-stable fixed point whose
     linearization has real negative eigenvalues).
   - `basinPos` ($\Gamma^+_{(0,0)}$) and `basinPosRight` ($\Gamma^{x_r}_{(0,0)}$).
   - `StandingAssumptions` (`(A1)`, `(A2)`, `(A3)` for reference $\phi$ and perturbed $\psi$).
2. **Tolerance definitions and preconditioning curve**:
   - `ExhibitsTolerance` (Definition 2.3, `\label{Definition 1}`) and `NotExhibitsTolerance`
     (Definition 2.4, `\label{Definition 2}`), together with `notExhibitsTolerance_iff_not`.
   - `preconditioningInit` (Equation (2.4), `\label{eq:psi0_s}`).
3. **First observations and basic trajectory exclusion**:
   - `exists_Ioo_crossing_of_exhibitsTolerance` (Proposition 2.5, `\label{Theorem 0}`): crossing
     interval $(t_1, t_2) \ni \tau$ with $\psi_1(t_1) = \phi_1(t_1)$ and
     $f(\psi(t_1)) \le f(\phi(t_1))$.
   - `eqOn_Ici_of_locallyLipschitzOn_nonnegQuad` and `continuous_dependence_nonnegQuad`:
     uniqueness and continuous dependence on compact intervals for solutions in $\mathbb{R}^{2+}$.
   - `exists_ball_exhibitsTolerance_left` (Proposition 2.6, `\label{THM: 1}`) and
     `exists_ball_exhibitsTolerance_right` (Proposition 2.7, `\label{THM: 2}`).
   - `notExhibitsTolerance_of_eq_neg` (Proposition 3.1, `\label{Prop: Psi on Neg phi}`): monotone
     trajectories sharing an orbit via $\phi(-\hat{t}) = (x_p, y_p)$ ($\hat{t} > 0$) cannot
     exhibit tolerance.

## Main declarations

- `Papers.«arxiv-0804.0248».nonnegQuad`, `Papers.«arxiv-0804.0248».planarField`
- `Papers.«arxiv-0804.0248».IsSolOn`, `Papers.«arxiv-0804.0248».IsForwardSol`
- `Papers.«arxiv-0804.0248».IsStableRealNodeAtZero`, `Papers.«arxiv-0804.0248».basinPos`,
  `Papers.«arxiv-0804.0248».basinPosRight`, `Papers.«arxiv-0804.0248».StandingAssumptions`
- `Papers.«arxiv-0804.0248».ExhibitsTolerance`, `Papers.«arxiv-0804.0248».NotExhibitsTolerance`,
  `Papers.«arxiv-0804.0248».preconditioningInit`,
  `Papers.«arxiv-0804.0248».preconditioningInit_fst_ge`
- `Papers.«arxiv-0804.0248».exists_Ioo_crossing_of_exhibitsTolerance`
- `Papers.«arxiv-0804.0248».exists_ball_exhibitsTolerance_left`,
  `Papers.«arxiv-0804.0248».exists_ball_exhibitsTolerance_right`
- `Papers.«arxiv-0804.0248».notExhibitsTolerance_of_eq_neg`

## Source correspondence

- `Day_Article.tex`:
  - Section 2.1 (`\label{Section: def}`, lines 102–214): Equation (2.1) (`\label{system}`),
    `(A1)`–`(A3)`, Definition 2.3 (`\label{Definition 1}`), Definition 2.4
    (`\label{Definition 2}`), Equation (2.4) (`\label{eq:psi0_s}`).
  - Section 2.2 (`\label{Section: First Observations}`, lines 215–247):
    Proposition 2.5 (`\label{Theorem 0}`), Proposition 2.6 (`\label{THM: 1}`),
    Proposition 2.7 (`\label{THM: 2}`).
  - Section 3.1 (`\label{sub: basic}`, lines 267–271):
    Proposition 3.1 (`\label{Prop: Psi on Neg phi}`).

## Formalization notes

None for the declarations in this module.
-/

public section

open Filter Metric Set Topology
open scoped NNReal

namespace Papers.arxiv_0804_0248

/-! ### 1. Planar System, Nonnegative Quadrant, and Standing Assumptions -/

section Definitions

/-- The nonnegative first quadrant $\mathbb{R}^{2+} = [0, \infty) \times [0, \infty)$. -/
def nonnegQuad : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ 0 ≤ p.2}

/-- Explicit defining formula for `nonnegQuad`. -/
theorem nonnegQuad_def : nonnegQuad = {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2} := by rfl

/-- Membership characterization for `nonnegQuad`. -/
@[simp, grind =]
theorem mem_nonnegQuad_iff {p : ℝ × ℝ} : p ∈ nonnegQuad ↔ 0 ≤ p.1 ∧ 0 ≤ p.2 := by rfl

/-- `nonnegQuad` is closed in `ℝ × ℝ`. -/
theorem isClosed_nonnegQuad : IsClosed nonnegQuad :=
  (isClosed_le continuous_const continuous_fst).inter
    (isClosed_le continuous_const continuous_snd)

/-- Planar autonomous vector field `(x, y) ↦ (f x y, g x y)` associated to `f, g : ℝ → ℝ → ℝ`. -/
def planarField (f g : ℝ → ℝ → ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (f p.1 p.2, g p.1 p.2)

/-- Explicit defining formula for `planarField`. -/
theorem planarField_def (f g : ℝ → ℝ → ℝ) :
    planarField f g = fun p ↦ (f p.1 p.2, g p.1 p.2) := by rfl

/-- Evaluation of `planarField`. -/
@[simp, grind =]
theorem planarField_apply (f g : ℝ → ℝ → ℝ) (p : ℝ × ℝ) :
    planarField f g p = (f p.1 p.2, g p.1 p.2) := by rfl

/-- A curve `φ : ℝ → ℝ × ℝ` solves the planar ODE `(f, g)` on a time domain `s : Set ℝ`. -/
def IsSolOn (f g : ℝ → ℝ → ℝ) (s : Set ℝ) (φ : ℝ → ℝ × ℝ) : Prop :=
  ∀ t ∈ s, HasDerivWithinAt φ (planarField f g (φ t)) s t

/-- Definitional unfolding of `IsSolOn`. -/
theorem isSolOn_def (f g : ℝ → ℝ → ℝ) (s : Set ℝ) (φ : ℝ → ℝ × ℝ) :
    IsSolOn f g s φ = ∀ t ∈ s, HasDerivWithinAt φ (planarField f g (φ t)) s t := by rfl

/-- Characterization of `IsSolOn`. -/
@[grind =]
theorem isSolOn_iff {f g : ℝ → ℝ → ℝ} {s : Set ℝ} {φ : ℝ → ℝ × ℝ} :
    IsSolOn f g s φ ↔ ∀ t ∈ s, HasDerivWithinAt φ (planarField f g (φ t)) s t := by rfl

/-- A forward solution on `[0, ∞)` of the planar ODE `(f, g)`. -/
def IsForwardSol (f g : ℝ → ℝ → ℝ) (φ : ℝ → ℝ × ℝ) : Prop :=
  IsSolOn f g (Ici 0) φ

/-- Definitional unfolding of `IsForwardSol`. -/
theorem isForwardSol_def (f g : ℝ → ℝ → ℝ) (φ : ℝ → ℝ × ℝ) :
    IsForwardSol f g φ = IsSolOn f g (Ici 0) φ := by rfl

/-- Characterization of `IsForwardSol`. -/
@[grind =]
theorem isForwardSol_iff {f g : ℝ → ℝ → ℝ} {φ : ℝ → ℝ × ℝ} :
    IsForwardSol f g φ ↔ ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt φ (planarField f g (φ t)) (Ici 0) t :=
  by rfl

/-- Constructor for `IsSolOn` from pointwise `HasDerivWithinAt`. -/
theorem IsSolOn.of_forall {f g : ℝ → ℝ → ℝ} {s : Set ℝ} {φ : ℝ → ℝ × ℝ}
    (h : ∀ t ∈ s, HasDerivWithinAt φ (planarField f g (φ t)) s t) : IsSolOn f g s φ := h

/-- Derivative within `s` at `t ∈ s` along a solution on `s`. -/
theorem IsSolOn.hasDerivWithinAt {f g : ℝ → ℝ → ℝ} {s : Set ℝ} {φ : ℝ → ℝ × ℝ}
    (hφ : IsSolOn f g s φ) {t : ℝ} (ht : t ∈ s) :
    HasDerivWithinAt φ (planarField f g (φ t)) s t := hφ t ht

/-- Constructor for `IsForwardSol` from pointwise `HasDerivWithinAt` on `[0, ∞)`. -/
theorem IsForwardSol.of_forall {f g : ℝ → ℝ → ℝ} {φ : ℝ → ℝ × ℝ}
    (h : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt φ (planarField f g (φ t)) (Ici 0) t) :
    IsForwardSol f g φ := h

/-- Bridge from `IsForwardSol` to `ODE.IsGlobalForwardODESol (planarField f g) univ (φ 0)`. -/
theorem IsForwardSol.to_isGlobalForwardODESol {f g : ℝ → ℝ → ℝ} {φ : ℝ → ℝ × ℝ}
    (hφ : IsForwardSol f g φ) :
    ODE.IsGlobalForwardODESol (planarField f g) univ (φ 0) φ :=
  ⟨rfl, fun _ _ ↦ mem_univ _, hφ⟩

/-- Characterization of `IsForwardSol` in terms of `ODE.IsGlobalForwardODESol`. -/
theorem isForwardSol_iff_isGlobalForwardODESol {f g : ℝ → ℝ → ℝ} {φ : ℝ → ℝ × ℝ} :
    IsForwardSol f g φ ↔ ODE.IsGlobalForwardODESol (planarField f g) univ (φ 0) φ :=
  ⟨IsForwardSol.to_isGlobalForwardODESol, fun h ↦ h.2.2⟩

/-- Restricting a solution to a subset `s' ⊆ s`. -/
theorem IsSolOn.mono {f g : ℝ → ℝ → ℝ} {s s' : Set ℝ} {φ : ℝ → ℝ × ℝ}
    (hφ : IsSolOn f g s φ) (hs : s' ⊆ s) : IsSolOn f g s' φ :=
  fun t ht ↦ (hφ t (hs ht)).mono hs

/-- Restricting a forward solution to a subset `s' ⊆ [0, ∞)`. -/
theorem IsForwardSol.mono {f g : ℝ → ℝ → ℝ} {s' : Set ℝ} {φ : ℝ → ℝ × ℝ}
    (hφ : IsForwardSol f g φ) (hs : s' ⊆ Ici 0) : IsSolOn f g s' φ :=
  IsSolOn.mono hφ hs

/-- Continuity on `s` of a solution on `s`. -/
theorem IsSolOn.continuousOn {f g : ℝ → ℝ → ℝ} {s : Set ℝ} {φ : ℝ → ℝ × ℝ}
    (hφ : IsSolOn f g s φ) : ContinuousOn φ s :=
  fun t ht ↦ (hφ t ht).continuousWithinAt

/-- Continuity on `[0, ∞)` of a forward solution. -/
theorem IsForwardSol.continuousOn {f g : ℝ → ℝ → ℝ} {φ : ℝ → ℝ × ℝ}
    (hφ : IsForwardSol f g φ) : ContinuousOn φ (Ici 0) :=
  IsSolOn.continuousOn hφ

/-- Continuity of the first coordinate on `s`. -/
theorem IsSolOn.continuousOn_fst {f g : ℝ → ℝ → ℝ} {s : Set ℝ} {φ : ℝ → ℝ × ℝ}
    (hφ : IsSolOn f g s φ) : ContinuousOn (fun t ↦ (φ t).1) s :=
  continuous_fst.comp_continuousOn hφ.continuousOn

/-- Continuity of the first coordinate on `[0, ∞)` of a forward solution. -/
theorem IsForwardSol.continuousOn_fst {f g : ℝ → ℝ → ℝ} {φ : ℝ → ℝ × ℝ}
    (hφ : IsForwardSol f g φ) : ContinuousOn (fun t ↦ (φ t).1) (Ici 0) :=
  IsSolOn.continuousOn_fst hφ

/-- Continuity of the second coordinate on `s`. -/
theorem IsSolOn.continuousOn_snd {f g : ℝ → ℝ → ℝ} {s : Set ℝ} {φ : ℝ → ℝ × ℝ}
    (hφ : IsSolOn f g s φ) : ContinuousOn (fun t ↦ (φ t).2) s :=
  continuous_snd.comp_continuousOn hφ.continuousOn

/-- Continuity of the second coordinate on `[0, ∞)` of a forward solution. -/
theorem IsForwardSol.continuousOn_snd {f g : ℝ → ℝ → ℝ} {φ : ℝ → ℝ × ℝ}
    (hφ : IsForwardSol f g φ) : ContinuousOn (fun t ↦ (φ t).2) (Ici 0) :=
  IsSolOn.continuousOn_snd hφ

/-- First-coordinate derivative along a solution on `s`. -/
theorem IsSolOn.hasDerivWithinAt_fst {f g : ℝ → ℝ → ℝ} {s : Set ℝ} {φ : ℝ → ℝ × ℝ}
    (hφ : IsSolOn f g s φ) {t : ℝ} (ht : t ∈ s) :
    HasDerivWithinAt (fun r ↦ (φ r).1) (f (φ t).1 (φ t).2) s t :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t (hφ t ht)

/-- First-coordinate derivative on `[0, ∞)` along a forward solution. -/
theorem IsForwardSol.hasDerivWithinAt_fst {f g : ℝ → ℝ → ℝ} {φ : ℝ → ℝ × ℝ}
    (hφ : IsForwardSol f g φ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun r ↦ (φ r).1) (f (φ t).1 (φ t).2) (Ici 0) t :=
  IsSolOn.hasDerivWithinAt_fst hφ ht

/-- Second-coordinate derivative along a solution on `s`. -/
theorem IsSolOn.hasDerivWithinAt_snd {f g : ℝ → ℝ → ℝ} {s : Set ℝ} {φ : ℝ → ℝ × ℝ}
    (hφ : IsSolOn f g s φ) {t : ℝ} (ht : t ∈ s) :
    HasDerivWithinAt (fun r ↦ (φ r).2) (g (φ t).1 (φ t).2) s t :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t (hφ t ht)

/-- Second-coordinate derivative on `[0, ∞)` along a forward solution. -/
theorem IsForwardSol.hasDerivWithinAt_snd {f g : ℝ → ℝ → ℝ} {φ : ℝ → ℝ × ℝ}
    (hφ : IsForwardSol f g φ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun r ↦ (φ r).2) (g (φ t).1 (φ t).2) (Ici 0) t :=
  IsSolOn.hasDerivWithinAt_snd hφ ht

/-- Interior `HasDerivAt` for a forward solution at any strictly positive time `t > 0`. -/
theorem IsForwardSol.hasDerivAt_of_pos {f g : ℝ → ℝ → ℝ} {φ : ℝ → ℝ × ℝ}
    (hφ : IsForwardSol f g φ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt φ (planarField f g (φ t)) t :=
  (hφ t ht.le).hasDerivAt (Ici_mem_nhds ht)

/-- First-coordinate `HasDerivAt` for a forward solution at `t > 0`. -/
theorem IsForwardSol.hasDerivAt_fst_of_pos {f g : ℝ → ℝ → ℝ} {φ : ℝ → ℝ × ℝ}
    (hφ : IsForwardSol f g φ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun r ↦ (φ r).1) (f (φ t).1 (φ t).2) t :=
  ((hφ.hasDerivWithinAt_fst ht.le).hasDerivAt (Ici_mem_nhds ht))

/-- Second-coordinate `HasDerivAt` for a forward solution at `t > 0`. -/
theorem IsForwardSol.hasDerivAt_snd_of_pos {f g : ℝ → ℝ → ℝ} {φ : ℝ → ℝ × ℝ}
    (hφ : IsForwardSol f g φ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun r ↦ (φ r).2) (g (φ t).1 (φ t).2) t :=
  ((hφ.hasDerivWithinAt_snd ht.le).hasDerivAt (Ici_mem_nhds ht))

/-- Time-shifted forward solution `t ↦ φ (t + τ)` of a solution on `Ici a` for `a ≤ τ`. -/
theorem IsSolOn.shift_forward {f g : ℝ → ℝ → ℝ} {φ : ℝ → ℝ × ℝ} {a : ℝ}
    (hφ : IsSolOn f g (Ici a) φ) {τ : ℝ} (hτ : a ≤ τ) :
    IsForwardSol f g (fun t ↦ φ (t + τ)) := by
  intro t ht
  have ht' : a ≤ t + τ := by linarith [mem_Ici.mp ht]
  have hmap : MapsTo (fun r ↦ r + τ) (Ici (0 : ℝ)) (Ici a) := fun r hr ↦
    show a ≤ r + τ by linarith [mem_Ici.mp hr]
  have hd : HasDerivWithinAt (fun r ↦ r + τ) 1 (Ici (0 : ℝ)) t :=
    ((hasDerivAt_id t).add_const τ).hasDerivWithinAt
  simpa only [Function.comp_def, one_smul] using (hφ (t + τ) ht').scomp t hd hmap

/-- Time-shifted forward solution `t ↦ φ (t + τ)` of a forward solution for `0 ≤ τ`. -/
theorem IsForwardSol.shift_forward {f g : ℝ → ℝ → ℝ} {φ : ℝ → ℝ × ℝ}
    (hφ : IsForwardSol f g φ) {τ : ℝ} (hτ : 0 ≤ τ) :
    IsForwardSol f g (fun t ↦ φ (t + τ)) :=
  IsSolOn.shift_forward hφ hτ

/-- Standing assumption `(A1)`: `(0, 0)` is a Lyapunov-stable fixed point of `(f, g)` whose
linearization has real, strictly negative eigenvalues. -/
def IsStableRealNodeAtZero (f g : ℝ → ℝ → ℝ) : Prop :=
  ODE.IsLyapunovStable (planarField f g) (0, 0) ∧
    ∃ J : Matrix (Fin 2) (Fin 2) ℝ,
      HasFDerivAt (planarField f g) (ODE.prodMatrixCLM J) (0, 0) ∧
      ∀ μ : ℂ, (J.map Complex.ofReal).charpoly.eval μ = 0 → μ.im = 0 ∧ μ.re < 0

/-- Definitional unfolding of `IsStableRealNodeAtZero`. -/
theorem isStableRealNodeAtZero_def (f g : ℝ → ℝ → ℝ) :
    IsStableRealNodeAtZero f g =
      (ODE.IsLyapunovStable (planarField f g) (0, 0) ∧
        ∃ J : Matrix (Fin 2) (Fin 2) ℝ,
          HasFDerivAt (planarField f g) (ODE.prodMatrixCLM J) (0, 0) ∧
          ∀ μ : ℂ, (J.map Complex.ofReal).charpoly.eval μ = 0 → μ.im = 0 ∧ μ.re < 0) := by rfl

/-- Characterization of `IsStableRealNodeAtZero`. -/
@[grind =]
theorem isStableRealNodeAtZero_iff {f g : ℝ → ℝ → ℝ} :
    IsStableRealNodeAtZero f g ↔
      ODE.IsLyapunovStable (planarField f g) (0, 0) ∧
        ∃ J : Matrix (Fin 2) (Fin 2) ℝ,
          HasFDerivAt (planarField f g) (ODE.prodMatrixCLM J) (0, 0) ∧
          ∀ μ : ℂ, (J.map Complex.ofReal).charpoly.eval μ = 0 → μ.im = 0 ∧ μ.re < 0 := by rfl

/-- An initial point `p₀` belongs to the nonnegative basin of attraction `Γ⁺_{(0,0)}` if there
exists a forward solution from `p₀` staying in `nonnegQuad` for all `t ≥ 0` and converging to
`(0, 0)` as `t → +∞`. -/
def basinPos (f g : ℝ → ℝ → ℝ) : Set (ℝ × ℝ) :=
  {p₀ | ∃ φ : ℝ → ℝ × ℝ, φ 0 = p₀ ∧ IsForwardSol f g φ ∧
    (∀ t ≥ 0, φ t ∈ nonnegQuad) ∧ Tendsto φ atTop (𝓝 (0, 0))}

/-- Membership characterization for `basinPos`. -/
@[simp, grind =]
theorem mem_basinPos_iff {f g : ℝ → ℝ → ℝ} {p₀ : ℝ × ℝ} :
    p₀ ∈ basinPos f g ↔ ∃ φ : ℝ → ℝ × ℝ, φ 0 = p₀ ∧ IsForwardSol f g φ ∧
      (∀ t ≥ 0, φ t ∈ nonnegQuad) ∧ Tendsto φ atTop (𝓝 (0, 0)) := by rfl

/-- Every point of `basinPos f g` lies in `nonnegQuad`. -/
theorem basinPos_subset_nonnegQuad (f g : ℝ → ℝ → ℝ) : basinPos f g ⊆ nonnegQuad := by
  rintro p₀ ⟨φ, rfl, _, hnonneg, _⟩
  exact hnonneg 0 le_rfl

/-- The restricted nonnegative basin `Γ^{x_r}_{(0,0)} = Γ⁺_{(0,0)} ∩ ([x_r, ∞) × [0, ∞))`. -/
def basinPosRight (f g : ℝ → ℝ → ℝ) (x_r : ℝ) : Set (ℝ × ℝ) :=
  basinPos f g ∩ {p | x_r ≤ p.1 ∧ 0 ≤ p.2}

/-- Membership characterization for `basinPosRight`. -/
@[simp, grind =]
theorem mem_basinPosRight_iff {f g : ℝ → ℝ → ℝ} {x_r : ℝ} {p : ℝ × ℝ} :
    p ∈ basinPosRight f g x_r ↔ p ∈ basinPos f g ∧ x_r ≤ p.1 ∧ 0 ≤ p.2 := by rfl

/-- Bundled standing assumptions `(A1)`, `(A2)`, `(A3)` for a reference trajectory `φ` starting at
`(x_r, y_r)` and a perturbed trajectory `ψ` starting at `(x_p, y_p)` under a locally Lipschitz
planar vector field on `nonnegQuad`. -/
structure StandingAssumptions (f g : ℝ → ℝ → ℝ) (φ ψ : ℝ → ℝ × ℝ) : Prop where
  locLip : LocallyLipschitzOn nonnegQuad (planarField f g)
  a1 : IsStableRealNodeAtZero f g
  phi_sol : IsForwardSol f g φ
  psi_sol : IsForwardSol f g ψ
  phi_init_pos : 0 < (φ 0).1
  psi_init_pos : 0 < (ψ 0).1
  phi_nonneg : ∀ t ≥ 0, φ t ∈ nonnegQuad
  psi_nonneg : ∀ t ≥ 0, ψ t ∈ nonnegQuad
  phi_tendsto : Tendsto φ atTop (𝓝 (0, 0))
  psi_tendsto : Tendsto ψ atTop (𝓝 (0, 0))
  a3 : (φ 0).1 ≤ (ψ 0).1

/-- Under `StandingAssumptions`, the initial value `φ 0` lies in `basinPos`. -/
theorem StandingAssumptions.phi_init_mem_basinPos {f g : ℝ → ℝ → ℝ} {φ ψ : ℝ → ℝ × ℝ}
    (h : StandingAssumptions f g φ ψ) : φ 0 ∈ basinPos f g :=
  ⟨φ, rfl, h.phi_sol, h.phi_nonneg, h.phi_tendsto⟩

/-- Under `StandingAssumptions`, the initial value `ψ 0` lies in `basinPosRight f g (φ 0).1`. -/
theorem StandingAssumptions.psi_init_mem_basinPosRight {f g : ℝ → ℝ → ℝ} {φ ψ : ℝ → ℝ × ℝ}
    (h : StandingAssumptions f g φ ψ) : ψ 0 ∈ basinPosRight f g (φ 0).1 :=
  ⟨⟨ψ, rfl, h.psi_sol, h.psi_nonneg, h.psi_tendsto⟩, h.a3, (h.psi_nonneg 0 le_rfl).2⟩

/-- Definition 2.3 (`\label{Definition 1}`): `ψ` exhibits tolerance with respect to `φ` if there
exists `τ > 0` such that `ψ₁(τ) < φ₁(τ)`. -/
def ExhibitsTolerance (φ ψ : ℝ → ℝ × ℝ) : Prop :=
  ∃ τ > 0, (ψ τ).1 < (φ τ).1

/-- Definitional unfolding of `ExhibitsTolerance`. -/
theorem exhibitsTolerance_def (φ ψ : ℝ → ℝ × ℝ) :
    ExhibitsTolerance φ ψ = (∃ τ > 0, (ψ τ).1 < (φ τ).1) := by rfl

/-- Characterization of `ExhibitsTolerance`. -/
@[simp, grind =]
theorem exhibitsTolerance_iff {φ ψ : ℝ → ℝ × ℝ} :
    ExhibitsTolerance φ ψ ↔ ∃ τ > 0, (ψ τ).1 < (φ τ).1 := by rfl

/-- Definition 2.4 (`\label{Definition 2}`): `ψ` does not exhibit tolerance with respect to `φ`
if `φ₁(t) ≤ ψ₁(t)` for all `t ≥ 0`. -/
def NotExhibitsTolerance (φ ψ : ℝ → ℝ × ℝ) : Prop :=
  ∀ t ≥ 0, (φ t).1 ≤ (ψ t).1

/-- Definitional unfolding of `NotExhibitsTolerance`. -/
theorem notExhibitsTolerance_def (φ ψ : ℝ → ℝ × ℝ) :
    NotExhibitsTolerance φ ψ = (∀ t ≥ 0, (φ t).1 ≤ (ψ t).1) := by rfl

/-- Characterization of `NotExhibitsTolerance`. -/
@[simp, grind =]
theorem notExhibitsTolerance_iff {φ ψ : ℝ → ℝ × ℝ} :
    NotExhibitsTolerance φ ψ ↔ ∀ t ≥ 0, (φ t).1 ≤ (ψ t).1 := by rfl

/-- Under `(A3)` (`φ₁(0) ≤ ψ₁(0)`), `NotExhibitsTolerance φ ψ` is equivalent to
`¬ ExhibitsTolerance φ ψ`. -/
theorem notExhibitsTolerance_iff_not {φ ψ : ℝ → ℝ × ℝ} (ha3 : (φ 0).1 ≤ (ψ 0).1) :
    NotExhibitsTolerance φ ψ ↔ ¬ ExhibitsTolerance φ ψ := by
  constructor
  · rintro h ⟨τ, hτ, hlt⟩
    exact absurd hlt (not_lt.mpr (h τ hτ.le))
  · intro h t ht
    rcases ht.eq_or_lt with rfl | hpos
    · exact ha3
    · by_contra hlt
      exact h ⟨t, hpos, not_le.mp hlt⟩

/-- Biological preconditioning initial condition curve `\label{eq:psi0_s}`:
`ρ(s) + (x_h, y_h)` for `s ≥ 0`. -/
def preconditioningInit (ρ : ℝ → ℝ × ℝ) (x_h y_h s : ℝ) : ℝ × ℝ :=
  ((ρ s).1 + x_h, (ρ s).2 + y_h)

/-- Explicit defining formula for `preconditioningInit`. -/
theorem preconditioningInit_def :
    preconditioningInit = fun ρ x_h y_h s ↦ ((ρ s).1 + x_h, (ρ s).2 + y_h) := by rfl

/-- Evaluation of `preconditioningInit`. -/
@[simp, grind =]
theorem preconditioningInit_apply (ρ : ℝ → ℝ × ℝ) (x_h y_h s : ℝ) :
    preconditioningInit ρ x_h y_h s = ((ρ s).1 + x_h, (ρ s).2 + y_h) := by rfl

/-- If `ρ s ∈ nonnegQuad` and `(x_h, y_h) ∈ nonnegQuad`, then `preconditioningInit ρ x_h y_h s`
lies in `nonnegQuad`. -/
theorem preconditioningInit_mem_nonnegQuad {ρ : ℝ → ℝ × ℝ} {x_h y_h s : ℝ}
    (hρ : ρ s ∈ nonnegQuad) (hx : 0 ≤ x_h) (hy : 0 ≤ y_h) :
    preconditioningInit ρ x_h y_h s ∈ nonnegQuad :=
  ⟨add_nonneg hρ.1 hx, add_nonneg hρ.2 hy⟩

/-- If `ρ s ∈ nonnegQuad` and `x_r ≤ x_h` (e.g. `x_h = x_r`), then
`preconditioningInit ρ x_h y_h s` satisfies `(A3)` with respect to `x_r`. -/
theorem preconditioningInit_fst_ge {ρ : ℝ → ℝ × ℝ} {x_r x_h y_h s : ℝ}
    (hρ : ρ s ∈ nonnegQuad) (hx : x_r ≤ x_h) :
    x_r ≤ (preconditioningInit ρ x_h y_h s).1 := by
  simp only [preconditioningInit_apply]
  linarith [hρ.1]

end Definitions

/-! ### 2. Uniqueness and Continuous Dependence on `nonnegQuad` -/

section LocallyLipschitzODE

/-- On a compact subset `K ⊆ nonnegQuad`, a function `v : ℝ × ℝ → ℝ × ℝ` that is locally Lipschitz
on `nonnegQuad` is Lipschitz on `nonnegQuad ∩ (⋃ z ∈ K, ball z 1)`. -/
theorem exists_thickening_lipschitzOnWith_nonnegQuad {v : ℝ × ℝ → ℝ × ℝ}
    (hv : LocallyLipschitzOn nonnegQuad v) {K : Set (ℝ × ℝ)} (hK : IsCompact K)
    (hK_sub : K ⊆ nonnegQuad) :
    ∃ δ > 0, ∃ L : ℝ≥0, LipschitzOnWith L v (nonnegQuad ∩ ⋃ z ∈ K, ball z δ) := by
  rcases K.eq_empty_or_nonempty with rfl | hK_ne
  · exact ⟨1, zero_lt_one, 0, by simp⟩
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℝ × ℝ)
  let C : Set (ℝ × ℝ) := nonnegQuad ∩ closedBall (0 : ℝ × ℝ) (R + 1)
  have hC_comp : IsCompact C := (isCompact_closedBall 0 (R + 1)).inter_left isClosed_nonnegQuad
  obtain ⟨L, hL⟩ := (hv.mono (inter_subset_left : C ⊆ nonnegQuad)).exists_lipschitzOnWith_of_compact
    hC_comp
  refine ⟨1, zero_lt_one, L, hL.mono fun x ⟨hx_nn, hx_th⟩ ↦ ?_⟩
  obtain ⟨z, hzK, hxz⟩ := mem_iUnion₂.mp hx_th
  have hz_ball : dist z 0 ≤ R := mem_closedBall.mp (hR hzK)
  have hx_ball : dist x 0 ≤ R + 1 := by
    calc dist x 0 ≤ dist x z + dist z 0 := dist_triangle x z 0
      _ ≤ 1 + R := add_le_add (mem_ball.mp hxz).le hz_ball
      _ = R + 1 := add_comm 1 R
  exact ⟨hx_nn, mem_closedBall.mpr hx_ball⟩

/-- Forward uniqueness on `[a, b]` for two solutions remaining in `nonnegQuad` of a locally
Lipschitz planar vector field on `nonnegQuad`. -/
theorem eqOn_Icc_of_locallyLipschitzOn_nonnegQuad {f g : ℝ → ℝ → ℝ}
    (hv : LocallyLipschitzOn nonnegQuad (planarField f g))
    {a b : ℝ} {φ ψ : ℝ → ℝ × ℝ}
    (hφ_sol : IsSolOn f g (Icc a b) φ) (hψ_sol : IsSolOn f g (Icc a b) ψ)
    (hφ_nn : ∀ t ∈ Icc a b, φ t ∈ nonnegQuad) (hψ_nn : ∀ t ∈ Icc a b, ψ t ∈ nonnegQuad)
    (ha : φ a = ψ a) :
    EqOn φ ψ (Icc a b) := by
  let K : Set (ℝ × ℝ) := φ '' Icc a b ∪ ψ '' Icc a b
  have hK_c : IsCompact K :=
    (isCompact_Icc.image_of_continuousOn hφ_sol.continuousOn).union
      (isCompact_Icc.image_of_continuousOn hψ_sol.continuousOn)
  have hK_sub : K ⊆ nonnegQuad := by
    rintro z (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
    · exact hφ_nn t ht
    · exact hψ_nn t ht
  obtain ⟨L, hL⟩ := (hv.mono hK_sub).exists_lipschitzOnWith_of_compact hK_c
  refine ODE_solution_unique_of_mem_Icc_right (v := fun _ y ↦ planarField f g y)
    (s := fun _ ↦ K) (K := L) (fun _ _ ↦ hL) hφ_sol.continuousOn ?_
    (fun t ht ↦ Or.inl ⟨t, Ico_subset_Icc_self ht, rfl⟩)
    hψ_sol.continuousOn ?_
    (fun t ht ↦ Or.inr ⟨t, Ico_subset_Icc_self ht, rfl⟩) ha
  · intro t ht
    have hmem : Icc a b ∈ 𝓝[Ici t] t := mem_of_superset
      (inter_mem_nhdsWithin (Ici t) (Iio_mem_nhds ht.2)) fun _ hs ↦ ⟨ht.1.trans hs.1, hs.2.le⟩
    exact (hφ_sol t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin hmem
  · intro t ht
    have hmem : Icc a b ∈ 𝓝[Ici t] t := mem_of_superset
      (inter_mem_nhdsWithin (Ici t) (Iio_mem_nhds ht.2)) fun _ hs ↦ ⟨ht.1.trans hs.1, hs.2.le⟩
    exact (hψ_sol t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin hmem

/-- Forward uniqueness on `[a, ∞)` for solutions in `nonnegQuad`. -/
theorem eqOn_Ici_of_locallyLipschitzOn_nonnegQuad {f g : ℝ → ℝ → ℝ}
    (hv : LocallyLipschitzOn nonnegQuad (planarField f g))
    {a : ℝ} {φ ψ : ℝ → ℝ × ℝ}
    (hφ_sol : IsSolOn f g (Ici a) φ) (hψ_sol : IsSolOn f g (Ici a) ψ)
    (hφ_nn : ∀ t ≥ a, φ t ∈ nonnegQuad) (hψ_nn : ∀ t ≥ a, ψ t ∈ nonnegQuad)
    (ha : φ a = ψ a) :
    EqOn φ ψ (Ici a) := by
  intro t ht
  exact eqOn_Icc_of_locallyLipschitzOn_nonnegQuad hv
    (hφ_sol.mono Icc_subset_Ici_self) (hψ_sol.mono Icc_subset_Ici_self)
    (fun s hs ↦ hφ_nn s hs.1) (fun s hs ↦ hψ_nn s hs.1) ha ⟨ht, le_rfl⟩

/-- Continuous dependence on initial conditions over a compact interval `[0, τ]` for forward
solutions remaining in `nonnegQuad` under a locally Lipschitz planar vector field. -/
theorem continuous_dependence_nonnegQuad {f g : ℝ → ℝ → ℝ}
    (hv : LocallyLipschitzOn nonnegQuad (planarField f g))
    {φ : ℝ → ℝ × ℝ} (hφ_sol : IsForwardSol f g φ) (hφ_nn : ∀ t ≥ 0, φ t ∈ nonnegQuad)
    {τ ε : ℝ} (hτ : 0 ≤ τ) (hε : 0 < ε) :
    ∃ r > 0, ∀ {ψ : ℝ → ℝ × ℝ}, IsForwardSol f g ψ → (∀ t ≥ 0, ψ t ∈ nonnegQuad) →
      dist (ψ 0) (φ 0) < r → ∀ t ∈ Icc 0 τ, dist (ψ t) (φ t) < ε := by
  let K : Set (ℝ × ℝ) := φ '' Icc 0 τ
  have hK_c : IsCompact K := isCompact_Icc.image_of_continuousOn
    (hφ_sol.continuousOn.mono Icc_subset_Ici_self)
  have hK_sub : K ⊆ nonnegQuad := by
    rintro z ⟨t, ht, rfl⟩; exact hφ_nn t ht.1
  obtain ⟨δ, hδ, L, hL⟩ := exists_thickening_lipschitzOnWith_nonnegQuad hv hK_c hK_sub
  let η : ℝ := min ε (δ / 2)
  have hη : 0 < η := lt_min hε (half_pos hδ)
  let r : ℝ := η * Real.exp (-L * τ)
  have hr : 0 < r := by positivity
  refine ⟨r, hr, fun {ψ} hψ_sol hψ_nn hdist0 t ht ↦ ?_⟩
  by_contra hnot
  push Not at hnot
  have hnotη : η ≤ dist (ψ t) (φ t) := (min_le_left _ _).trans hnot
  let S : Set ℝ := {s ∈ Icc 0 τ | η ≤ dist (ψ s) (φ s)}
  have hdist_cont : ContinuousOn (fun s ↦ dist (ψ s) (φ s)) (Icc 0 τ) :=
    continuous_dist.comp_continuousOn
      ((hψ_sol.continuousOn.mono Icc_subset_Ici_self).prodMk
        (hφ_sol.continuousOn.mono Icc_subset_Ici_self))
  have hS_closed : IsClosed S :=
    hdist_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hS_ne : S.Nonempty := ⟨t, ht, hnotη⟩
  have hS_bdd : BddBelow S := ⟨0, fun _ hs ↦ hs.1.1⟩
  let t₀ : ℝ := sInf S
  have ht₀_mem : t₀ ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
  have ht₀_pos : 0 < t₀ := by
    by_contra hle
    have h0 : t₀ = 0 := le_antisymm (not_lt.mp hle) ht₀_mem.1.1
    have hr_le : r ≤ η := by
      have hexp : Real.exp (-(L : ℝ) * τ) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [show (0 : ℝ) ≤ L from L.coe_nonneg])
      simpa [r] using mul_le_of_le_one_right hη.le hexp
    linarith [ht₀_mem.2, h0 ▸ hdist0]
  let U : Set (ℝ × ℝ) := nonnegQuad ∩ ⋃ z ∈ K, ball z δ
  have hgron : ∀ s ∈ Icc 0 t₀, dist (ψ s) (φ s) ≤ dist (ψ 0) (φ 0) * Real.exp (L * (s - 0)) := by
    refine dist_le_of_trajectories_ODE_of_mem (v := fun _ y ↦ planarField f g y)
      (s := fun _ ↦ U) (K := L) (fun _ _ ↦ hL)
      (hψ_sol.continuousOn.mono (Icc_subset_Ici_self.trans fun _ _ ↦ by assumption))
      ?_ ?_
      (hφ_sol.continuousOn.mono Icc_subset_Ici_self)
      ?_ ?_ le_rfl
    · intro s hs
      have hmem : Ici 0 ∈ 𝓝[Ici s] s :=
        mem_of_superset self_mem_nhdsWithin fun _ hu ↦ hs.1.trans hu
      exact (hψ_sol s hs.1).mono_of_mem_nhdsWithin hmem
    · intro s hs
      have hs_le_τ : s ∈ Icc 0 τ := ⟨hs.1, hs.2.le.trans ht₀_mem.1.2⟩
      have hds_lt : dist (ψ s) (φ s) < η := by
        by_contra hge
        exact not_lt_of_ge (csInf_le hS_bdd ⟨hs_le_τ, not_lt.mp hge⟩) hs.2
      exact ⟨hψ_nn s hs.1,
        mem_biUnion ⟨s, hs_le_τ, rfl⟩ (mem_ball.mpr (hds_lt.trans_le ((min_le_right _ _).trans
          (half_le_self hδ.le))))⟩
    · intro s hs
      have hmem : Ici 0 ∈ 𝓝[Ici s] s :=
        mem_of_superset self_mem_nhdsWithin fun _ hu ↦ hs.1.trans hu
      exact (hφ_sol s hs.1).mono_of_mem_nhdsWithin hmem
    · intro s hs
      exact ⟨hφ_nn s hs.1,
        mem_biUnion ⟨s, ⟨hs.1, hs.2.le.trans ht₀_mem.1.2⟩, rfl⟩ (mem_ball_self hδ)⟩
  have hlt_η : dist (ψ t₀) (φ t₀) < η := by
    have h1 := hgron t₀ ⟨ht₀_mem.1.1, le_rfl⟩
    have hexp_le : Real.exp ((L : ℝ) * (t₀ - 0)) ≤ Real.exp ((L : ℝ) * τ) := by
      refine Real.exp_le_exp.mpr ?_
      rw [sub_zero]
      exact mul_le_mul_of_nonneg_left ht₀_mem.1.2 L.coe_nonneg
    calc dist (ψ t₀) (φ t₀)
        ≤ dist (ψ 0) (φ 0) * Real.exp ((L : ℝ) * (t₀ - 0)) := h1
      _ ≤ dist (ψ 0) (φ 0) * Real.exp ((L : ℝ) * τ) :=
          mul_le_mul_of_nonneg_left hexp_le dist_nonneg
      _ < r * Real.exp ((L : ℝ) * τ) :=
          mul_lt_mul_of_pos_right hdist0 (Real.exp_pos _)
      _ = η := by
          dsimp [r]
          rw [mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, mul_one]
  exact absurd ht₀_mem.2 (not_le.mpr hlt_η)

end LocallyLipschitzODE

/-! ### 3. First Observations (Propositions 2.5–2.7) -/

section FirstObservations

/-- Proposition 2.5 (`\label{Theorem 0}`): if `ψ` exhibits tolerance with respect to `φ` at
`τ > 0` under `StandingAssumptions`, then there exists an open interval `(t₁, t₂)` containing `τ`
with `0 ≤ t₁`, `ψ₁(t₁) = φ₁(t₁)`, `ψ₁(t) < φ₁(t)` for all `t ∈ (t₁, t₂)`, and
`f(ψ(t₁)) ≤ f(φ(t₁))`. -/
theorem exists_Ioo_crossing_of_exhibitsTolerance {f g : ℝ → ℝ → ℝ} {φ ψ : ℝ → ℝ × ℝ}
    (h : StandingAssumptions f g φ ψ) {τ : ℝ} (hτ : 0 < τ) (htol : (ψ τ).1 < (φ τ).1) :
    ∃ t₁ t₂ : ℝ, τ ∈ Ioo t₁ t₂ ∧ 0 ≤ t₁ ∧ (ψ t₁).1 = (φ t₁).1 ∧
      (∀ t ∈ Ioo t₁ t₂, (ψ t).1 < (φ t).1) ∧ f (ψ t₁).1 (ψ t₁).2 ≤ f (φ t₁).1 (φ t₁).2 := by
  let S : Set ℝ := {t ∈ Icc 0 τ | (φ t).1 ≤ (ψ t).1}
  have hS_ne : S.Nonempty := ⟨0, ⟨le_rfl, hτ.le⟩, h.a3⟩
  have hS_bdd : BddAbove S := ⟨τ, fun _ hs ↦ hs.1.2⟩
  have hS_closed : IsClosed S := by
    have : S = {t ∈ Icc 0 τ | 0 ≤ (ψ t).1 - (φ t).1} := by
      ext t; simp [S, sub_nonneg]
    rw [this]
    exact ((h.psi_sol.continuousOn_fst.mono Icc_subset_Ici_self).sub
      (h.phi_sol.continuousOn_fst.mono Icc_subset_Ici_self)).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_Ici
  let t₁ : ℝ := sSup S
  have ht₁_mem : t₁ ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
  have ht₁_lt_τ : t₁ < τ := lt_of_le_of_ne ht₁_mem.1.2 fun heq ↦ by
    linarith [heq ▸ ht₁_mem.2, htol]
  have hlt_left : ∀ t ∈ Ioc t₁ τ, (ψ t).1 < (φ t).1 := fun t ht ↦ by
    by_contra hge
    exact not_lt_of_ge (le_csSup hS_bdd ⟨⟨ht₁_mem.1.1.trans ht.1.le, ht.2⟩, not_lt.mp hge⟩) ht.1
  have ht₁_eq : (ψ t₁).1 = (φ t₁).1 := by
    refine le_antisymm ?_ ht₁_mem.2
    by_contra hgt
    push Not at hgt
    have hcont_t₁ : ContinuousWithinAt (fun t ↦ (ψ t).1 - (φ t).1) (Ici t₁) t₁ :=
      ((h.psi_sol.continuousOn_fst.sub h.phi_sol.continuousOn_fst).continuousWithinAt
        ht₁_mem.1.1).mono (Ici_subset_Ici.mpr ht₁_mem.1.1)
    have hev : ∀ᶠ t in 𝓝[Ici t₁] t₁, 0 < (ψ t).1 - (φ t).1 :=
      hcont_t₁.eventually (lt_mem_nhds (sub_pos.mpr hgt))
    have hev_ioo : ∀ᶠ t in 𝓝[>] t₁, 0 < (ψ t).1 - (φ t).1 :=
      hev.filter_mono (nhdsWithin_mono t₁ Ioi_subset_Ici_self)
    obtain ⟨t, hpos, ht_ioo⟩ := (hev_ioo.and (Ioo_mem_nhdsGT ht₁_lt_τ)).exists
    exact absurd (hlt_left t ⟨ht_ioo.1, ht_ioo.2.le⟩) (not_lt.mpr (sub_pos.mp hpos).le)
  have hopen_right : ∃ t₂ > τ, ∀ t ∈ Ico τ t₂, (ψ t).1 < (φ t).1 := by
    have hcont_τ : ContinuousWithinAt (fun t ↦ (φ t).1 - (ψ t).1) (Ici τ) τ :=
      ((h.phi_sol.continuousOn_fst.sub h.psi_sol.continuousOn_fst).continuousWithinAt hτ.le).mono
        (Ici_subset_Ici.mpr hτ.le)
    have hev : ∀ᶠ t in 𝓝[Ici τ] τ, 0 < (φ t).1 - (ψ t).1 :=
      hcont_τ.eventually (lt_mem_nhds (sub_pos.mpr htol))
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp hev
    refine ⟨τ + δ, by linarith, fun t ht ↦ sub_pos.mp (hball ⟨?_, ht.1⟩)⟩
    rw [mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
    linarith [ht.2]
  obtain ⟨t₂, ht₂, hlt_right⟩ := hopen_right
  have hlt_Ioo : ∀ t ∈ Ioo t₁ t₂, (ψ t).1 < (φ t).1 := fun t ht ↦ by
    rcases le_or_gt t τ with hle | hgt
    · exact hlt_left t ⟨ht.1, hle⟩
    · exact hlt_right t ⟨hgt.le, ht.2⟩
  have hderiv_le : f (ψ t₁).1 (ψ t₁).2 ≤ f (φ t₁).1 (φ t₁).2 := by
    have hd_psi := (h.psi_sol.hasDerivWithinAt_fst ht₁_mem.1.1).mono
      (Ici_subset_Ici.mpr ht₁_mem.1.1)
    have hd_phi := (h.phi_sol.hasDerivWithinAt_fst ht₁_mem.1.1).mono
      (Ici_subset_Ici.mpr ht₁_mem.1.1)
    have hd_sub : HasDerivWithinAt (fun t ↦ (ψ t).1 - (φ t).1)
        (f (ψ t₁).1 (ψ t₁).2 - f (φ t₁).1 (φ t₁).2) (Ici t₁) t₁ := hd_psi.sub hd_phi
    have hslope : Tendsto (slope (fun t ↦ (ψ t).1 - (φ t).1) t₁) (𝓝[>] t₁)
        (𝓝 (f (ψ t₁).1 (ψ t₁).2 - f (φ t₁).1 (φ t₁).2)) := by
      have hd_ioi := hd_sub.mono (Ioi_subset_Ici_self : Ioi t₁ ⊆ Ici t₁)
      have hts := hasDerivWithinAt_iff_tendsto_slope.mp hd_ioi
      rwa [sdiff_singleton_eq_self (lt_irrefl t₁)] at hts
    have hev_nonpos : ∀ᶠ t in 𝓝[>] t₁, slope (fun t ↦ (ψ t).1 - (φ t).1) t₁ t ≤ 0 := by
      filter_upwards [Ioo_mem_nhdsGT (ht₁_lt_τ.trans ht₂)] with t ht
      rw [slope_def_field, ht₁_eq, sub_self, sub_zero]
      exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hlt_Ioo t ht).le)
        (sub_nonneg.mpr ht.1.le)
    exact sub_nonpos.mp (le_of_tendsto hslope hev_nonpos)
  exact ⟨t₁, t₂, ⟨ht₁_lt_τ, ht₂⟩, ht₁_mem.1.1, ht₁_eq, hlt_Ioo, hderiv_le⟩

/-- Proposition 2.6 (`\label{THM: 1}`): if `StandingAssumptions f g φ ψ` holds and `ψ` exhibits
tolerance with respect to `φ`, then there exists an open ball `B_r(φ 0)` such that every initial
condition `p_k ∈ B_r(φ 0) ∩ Γ⁺_{(0,0)}` defines a forward solution exhibiting tolerance against
`ψ`. -/
theorem exists_ball_exhibitsTolerance_left {f g : ℝ → ℝ → ℝ} {φ ψ : ℝ → ℝ × ℝ}
    (h : StandingAssumptions f g φ ψ) (htol : ExhibitsTolerance φ ψ) :
    ∃ r > 0, ∀ p_k ∈ Metric.ball (φ 0) r ∩ basinPos f g,
      ∃ φ_k : ℝ → ℝ × ℝ, φ_k 0 = p_k ∧ IsForwardSol f g φ_k ∧
        (∀ t ≥ 0, φ_k t ∈ nonnegQuad) ∧ Tendsto φ_k atTop (𝓝 (0, 0)) ∧
        ExhibitsTolerance φ_k ψ := by
  obtain ⟨τ, hτ, hlt⟩ := htol
  let ε : ℝ := ((φ τ).1 - (ψ τ).1) / 2
  have hε : 0 < ε := half_pos (sub_pos.mpr hlt)
  obtain ⟨r, hr, hdep⟩ := continuous_dependence_nonnegQuad h.locLip h.phi_sol h.phi_nonneg hτ.le hε
  refine ⟨r, hr, fun p_k ⟨hp_ball, hp_basin⟩ ↦ ?_⟩
  obtain ⟨φ_k, hφk0, hφk_sol, hφk_nn, hφk_lim⟩ := hp_basin
  have hdist_τ := hdep hφk_sol hφk_nn (hφk0.symm ▸ mem_ball.mp hp_ball) τ ⟨hτ.le, le_rfl⟩
  have hfst_le : |(φ_k τ).1 - (φ τ).1| < ε := by
    have h1 : |(φ_k τ).1 - (φ τ).1| ≤ dist (φ_k τ) (φ τ) :=
      (le_max_left _ _ : |(φ_k τ).1 - (φ τ).1| ≤ max |(φ_k τ).1 - (φ τ).1| |(φ_k τ).2 - (φ τ).2|)
    exact h1.trans_lt hdist_τ
  refine ⟨φ_k, hφk0, hφk_sol, hφk_nn, hφk_lim, τ, hτ, ?_⟩
  dsimp [ε] at hfst_le
  linarith [(abs_lt.mp hfst_le).1]

/-- Proposition 2.7 (`\label{THM: 2}`): if `StandingAssumptions f g φ ψ` holds and `ψ` exhibits
tolerance with respect to `φ`, then there exists an open ball `B_{\tilde r}(ψ 0)` such that every
initial condition `p_k ∈ B_{\tilde r}(ψ 0) ∩ Γ^{x_r}_{(0,0)}` defines a forward solution
exhibiting tolerance against `φ`. -/
theorem exists_ball_exhibitsTolerance_right {f g : ℝ → ℝ → ℝ} {φ ψ : ℝ → ℝ × ℝ}
    (h : StandingAssumptions f g φ ψ) (htol : ExhibitsTolerance φ ψ) :
    ∃ r > 0, ∀ p_k ∈ Metric.ball (ψ 0) r ∩ basinPosRight f g (φ 0).1,
      ∃ ψ_k : ℝ → ℝ × ℝ, ψ_k 0 = p_k ∧ IsForwardSol f g ψ_k ∧
        (∀ t ≥ 0, ψ_k t ∈ nonnegQuad) ∧ Tendsto ψ_k atTop (𝓝 (0, 0)) ∧
        ExhibitsTolerance φ ψ_k := by
  obtain ⟨τ, hτ, hlt⟩ := htol
  let ε : ℝ := ((φ τ).1 - (ψ τ).1) / 2
  have hε : 0 < ε := half_pos (sub_pos.mpr hlt)
  obtain ⟨r, hr, hdep⟩ := continuous_dependence_nonnegQuad h.locLip h.psi_sol h.psi_nonneg hτ.le hε
  refine ⟨r, hr, fun p_k ⟨hp_ball, hp_basin, _⟩ ↦ ?_⟩
  obtain ⟨ψ_k, hψk0, hψk_sol, hψk_nn, hψk_lim⟩ := hp_basin
  have hdist_τ := hdep hψk_sol hψk_nn (hψk0.symm ▸ mem_ball.mp hp_ball) τ ⟨hτ.le, le_rfl⟩
  have hfst_le : |(ψ_k τ).1 - (ψ τ).1| < ε := by
    have h1 : |(ψ_k τ).1 - (ψ τ).1| ≤ dist (ψ_k τ) (ψ τ) :=
      (le_max_left _ _ : |(ψ_k τ).1 - (ψ τ).1| ≤ max |(ψ_k τ).1 - (ψ τ).1| |(ψ_k τ).2 - (ψ τ).2|)
    exact h1.trans_lt hdist_τ
  refine ⟨ψ_k, hψk0, hψk_sol, hψk_nn, hψk_lim, τ, hτ, ?_⟩
  dsimp [ε] at hfst_le
  linarith [(abs_lt.mp hfst_le).2]

end FirstObservations

/-! ### 4. Orbit-Shift Exclusion (Proposition 3.1) -/

section OrbitShift

/-- Proposition 3.1 (`\label{Prop: Psi on Neg phi}`): if `φ` extends to a solution in `nonnegQuad`
on `[-t̂, ∞)` (`t̂ > 0`) with `φ (-t̂) = ψ 0`, and both `φ₁` and `ψ₁` are antitone on `[0, ∞)`, then
`ψ` does not exhibit tolerance with respect to `φ`. -/
theorem notExhibitsTolerance_of_eq_neg {f g : ℝ → ℝ → ℝ} {φ ψ : ℝ → ℝ × ℝ}
    (h : StandingAssumptions f g φ ψ) {tHat : ℝ} (htHat : 0 < tHat)
    (hφ_ext : IsSolOn f g (Ici (-tHat)) φ) (hφ_ext_nn : ∀ t ≥ -tHat, φ t ∈ nonnegQuad)
    (hφ_neg : φ (-tHat) = ψ 0)
    (hφ_mono : AntitoneOn (fun t ↦ (φ t).1) (Ici 0))
    (hψ_mono : AntitoneOn (fun t ↦ (ψ t).1) (Ici 0)) :
    NotExhibitsTolerance φ ψ := by
  let φ_shift : ℝ → ℝ × ℝ := fun t ↦ φ (t - tHat)
  have hshift_sol : IsForwardSol f g φ_shift := by
    have := hφ_ext.shift_forward (τ := -tHat) le_rfl
    simpa only [φ_shift, sub_eq_add_neg] using this
  have hshift_nn : ∀ t ≥ 0, φ_shift t ∈ nonnegQuad := fun t ht ↦
    hφ_ext_nn (t - tHat) (by linarith)
  have heq : EqOn φ_shift ψ (Ici 0) :=
    eqOn_Ici_of_locallyLipschitzOn_nonnegQuad h.locLip hshift_sol h.psi_sol hshift_nn h.psi_nonneg
      (by simp [φ_shift, hφ_neg])
  intro t ht
  rcases le_or_gt t tHat with hle | hgt
  · have h1 : (φ t).1 ≤ (φ 0).1 := hφ_mono (le_refl 0) ht ht
    have h2 : (ψ tHat).1 ≤ (ψ t).1 := hψ_mono ht htHat.le hle
    have h3 : (ψ tHat).1 = (φ 0).1 := by
      have := heq htHat.le
      simpa [φ_shift] using congrArg Prod.fst this.symm
    linarith
  · have hsub_nn : 0 ≤ t - tHat := sub_nonneg.mpr hgt.le
    have h1 : (φ t).1 ≤ (φ (t - tHat)).1 := hφ_mono hsub_nn ht (by linarith)
    have h2 : (φ (t - tHat)).1 = (ψ t).1 := congrArg Prod.fst (heq ht)
    linarith

end OrbitShift

end Papers.arxiv_0804_0248
