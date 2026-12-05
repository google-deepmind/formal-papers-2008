module

public import Papers.arxiv_0804_0248.ExcitableTolerance

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Isoclines, Inhibition, and Time Interval Estimates (`arXiv:0804.0248v1`, Sections 3.2–3.3)

Formalization of Sections 3.2 (`\label{sub: isoclines}`) and 3.3
(`\label{Subsection: TimeEstimates}`) of Judy Day, Jonathan Rubin, and Carson C. Chow,
*Competition between transients in the rate of approach to a fixed point* (`arXiv:0804.0248v1`,
DOI `10.1137/080718929`, `Day_Article.tex`):

1. **Isoclines and Regions of Inhibition (Section 3.2)**:
   - `xIsocline`: $x$-isocline level curves $\{(x, y) \mid f(x, y) = C\}$ (Definition 3.11).
   - `IsRegionOfInhibition` and `IsStrictRegionOfInhibition`
     (Definition 3.12, `\label{Definition_Inhibition}`): regions $\Omega \subseteq \mathbb{R}^{2+}$
     on which $y \mapsto f(x, y)$ is monotone (resp. strictly) decreasing, with derivative criteria
     `isRegionOfInhibition_of_deriv_snd_nonpos` and `isStrictRegionOfInhibition_of_deriv_snd_neg`.
   - `IsBoundedBelow` (Definition 3.13), `IsBoundedBelowNonneg`, and `IsBoundedAbove`
     (Definition 3.15): trajectory graph ordering.
   - `inhibition1_boundary_counterexample`, `exists_regionOfInhibition_of_strict_a3`, and
     `exists_regionOfInhibition_of_nonneg_times` (Proposition 3.14, `\label{THM: Inhibition_1}`):
     boundary counterexample at $x_p = x_r$ ($t^* = 0$) and sharp repaired necessity of a region
     of inhibition when $\psi$ is bounded below by $\phi$.
   - `exists_regionOfInhibition_of_excitable` (Remark 7, following Proposition 3.14): every
     $n$-excitable trajectory satisfying `(A1)`–`(A2)` possesses a strict region of inhibition
     containing two points of $\phi$ with the same $x$-coordinate and distinct $y$-coordinates.
   - `notExhibitsTolerance_of_isBoundedAbove` (Proposition 3.16, `\label{THM: Inhibition_2}`):
     exclusion of tolerance when $x_p > M$, $\psi$ is bounded above by $\phi$, and both
     trajectories lie in a region of inhibition $\Omega$ open in $\mathbb{R}^{2+}$ along $\psi$
     (with `notExhibitsTolerance_of_isBoundedAbove_nonnegQuad` for $\Omega = \mathbb{R}^{2+}$ and
     `notExhibitsTolerance_of_isBoundedAbove_strict` for arbitrary subsets under strict
     inhibition).

2. **Passage-Time Integrals and Isocline Speed Estimates (Section 3.3)**:
   - `segment_passageTime_eq_integral` and `passageTime_eq_sum_integral`
     (Equation (3.5), `\label{tphi1}`): exact passage-time formula
     $t_\phi = \sum_{i=1}^n \int_{x_i}^{x_{i+1}} \frac{du}{f(u, v_i(u))}$ along monotone graph
     segments.
   - `sum_div_le_of_norm_f_le`, `le_sum_div_of_norm_f_ge`, and
     `exhibitsTolerance_of_isocline_timeCond` (Equation (3.6), `\label{timecond}`): isocline speed
     bounds and tolerance from shorter passage time $t_\psi < t_\phi$.
   - `xHatM`, `timeregion_iff_regionexpand`, `xM_lt_xHatM`, and
     `exhibitsTolerance_of_excitable_timeEstimate` (Equations (3.7)–(3.8), `\label{timeregion}`,
     `\label{regionexpand}`): expansion $\hat{x}_M > x_M$ of the guaranteed tolerance threshold
     for excitable reference trajectories.

## Main declarations

- `Papers.«arxiv-0804.0248».xIsocline`
- `Papers.«arxiv-0804.0248».IsRegionOfInhibition`,
  `Papers.«arxiv-0804.0248».IsStrictRegionOfInhibition`
- `Papers.«arxiv-0804.0248».IsBoundedBelow`, `Papers.«arxiv-0804.0248».IsBoundedAbove`
- `Papers.«arxiv-0804.0248».inhibition1_boundary_counterexample`,
  `Papers.«arxiv-0804.0248».exists_regionOfInhibition_of_strict_a3`,
  `Papers.«arxiv-0804.0248».exists_regionOfInhibition_of_nonneg_times`
- `Papers.«arxiv-0804.0248».exists_regionOfInhibition_of_excitable`
- `Papers.«arxiv-0804.0248».notExhibitsTolerance_of_isBoundedAbove`,
  `Papers.«arxiv-0804.0248».notExhibitsTolerance_of_isBoundedAbove_nonnegQuad`,
  `Papers.«arxiv-0804.0248».notExhibitsTolerance_of_isBoundedAbove_strict`
- `Papers.«arxiv-0804.0248».passageTime_eq_sum_integral`,
  `Papers.«arxiv-0804.0248».exhibitsTolerance_of_isocline_timeCond`
- `Papers.«arxiv-0804.0248».xHatM`, `Papers.«arxiv-0804.0248».timeregion_iff_regionexpand`,
  `Papers.«arxiv-0804.0248».xM_lt_xHatM`,
  `Papers.«arxiv-0804.0248».exhibitsTolerance_of_excitable_timeEstimate`

## Source correspondence

- `Day_Article.tex`:
  - Section 3.2 (`\label{sub: isoclines}`, lines 391–473): Definition 3.11 ($x$-isoclines),
    Definition 3.12 (`\label{Definition_Inhibition}`), Definitions 3.13 and 3.15
    (bounded-below/above), Proposition 3.14 (`\label{THM: Inhibition_1}`), Remark 7
    (lines 449–451), Proposition 3.16 (`\label{THM: Inhibition_2}`).
  - Section 3.3 (`\label{Subsection: TimeEstimates}`, lines 475–533): Equations (3.5)–(3.8)
    (`\label{tphi1}`, `\label{timecond}`, `\label{timeregion}`, `\label{regionexpand}`).

## Formalization notes

- Proposition 3.14 (`\label{THM: Inhibition_1}`, `arXiv:0804.0248v1`, lines 433–447): when `(A3)`
  holds with equality $x_p = x_r$, the crossing time $t^*$ from Proposition 2.5 can equal $0$,
  whereas the bounded-below condition constrains only $s_1, s_2 > 0$. Formalized via
  `inhibition1_boundary_counterexample` and repaired in `exists_regionOfInhibition_of_strict_a3`
  ($x_r < x_p$) and `exists_regionOfInhibition_of_nonneg_times` ($s_1, s_2 \ge 0$).
-/

public section

open Filter MeasureTheory Metric Set Topology intervalIntegral
open scoped NNReal

namespace Papers.arxiv_0804_0248

/-! ### 1. Planar Stable Real Node Helper -/

section PlanarNodeHelper

/-- Sufficient Jacobian criterion for `(A1)` (`IsStableRealNodeAtZero`): if
`planarField f g (0, 0) = 0` and `planarField f g` has Fréchet derivative `ODE.prodMatrixCLM J` at
`(0, 0)` with `J.trace < 0`, `0 < J.det`, and `4 * J.det ≤ J.trace ^ 2`, then
`IsStableRealNodeAtZero f g` holds. -/
theorem isStableRealNodeAtZero_of_hasFDerivAt {f g : ℝ → ℝ → ℝ} {J : Matrix (Fin 2) (Fin 2) ℝ}
    (h0 : planarField f g (0, 0) = 0)
    (hfderiv : HasFDerivAt (planarField f g) (ODE.prodMatrixCLM J) (0, 0))
    (htr : J.trace < 0) (hdet : 0 < J.det) (hdisc : 4 * J.det ≤ J.trace ^ 2) :
    IsStableRealNodeAtZero f g := by
  rw [isStableRealNodeAtZero_iff]
  refine ⟨(ODE.isLocallyAsymptoticallyStable_of_hasFDerivAt_hurwitz h0 hfderiv htr hdet).1,
    J, hfderiv, fun μ hμ ↦ ?_⟩
  rcases lt_or_eq_of_le hdisc with hlt | heq
  · have hnode := ODE.charpoly_finTwo_stableNode htr hdet hlt
    dsimp only at hnode
    rcases (hnode.2.2.2 μ).mp hμ with rfl | rfl
    · exact ⟨Complex.ofReal_im _, by simpa using hnode.2.1⟩
    · exact ⟨Complex.ofReal_im _, by simpa using hnode.2.2.1⟩
  · have hdeg := ODE.charpoly_finTwo_degenerateStableNode htr heq.symm
    rw [(hdeg.2 μ).mp hμ]
    exact ⟨Complex.ofReal_im _, by simpa using hdeg.1⟩

end PlanarNodeHelper

/-! ### 2. Isoclines and Regions of Inhibition (Section 3.2) -/

section IsoclinesAndInhibition

/-- The `x`-isocline of `(f, g)` at level `C ∈ ℝ`: the curve `{(x, y) | f x y = C}`.
For `C = 0`, this is the `x`-nullcline. -/
def xIsocline (f : ℝ → ℝ → ℝ) (C : ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | f p.1 p.2 = C}

/-- Explicit defining formula for `xIsocline`. -/
theorem xIsocline_def (f : ℝ → ℝ → ℝ) (C : ℝ) :
    xIsocline f C = {p : ℝ × ℝ | f p.1 p.2 = C} := by rfl

/-- Membership characterization for `xIsocline`. -/
@[simp, grind =]
theorem mem_xIsocline_iff {f : ℝ → ℝ → ℝ} {C : ℝ} {p : ℝ × ℝ} :
    p ∈ xIsocline f C ↔ f p.1 p.2 = C := by rfl

/-- Definition 3.12 (`\label{Definition_Inhibition}`): `y` inhibits `x` in `Ω` (and `Ω` is a
*region of inhibition*) if `Ω ⊆ nonnegQuad` and `y ↦ f x y` is monotone decreasing on vertical
slices of `Ω`. -/
def IsRegionOfInhibition (f : ℝ → ℝ → ℝ) (Ω : Set (ℝ × ℝ)) : Prop :=
  Ω ⊆ nonnegQuad ∧
    ∀ ⦃x y₁ y₂ : ℝ⦄, (x, y₁) ∈ Ω → (x, y₂) ∈ Ω → y₁ ≤ y₂ → f x y₂ ≤ f x y₁

/-- Definitional unfolding of `IsRegionOfInhibition`. -/
theorem isRegionOfInhibition_def (f : ℝ → ℝ → ℝ) (Ω : Set (ℝ × ℝ)) :
    IsRegionOfInhibition f Ω =
      (Ω ⊆ nonnegQuad ∧
        ∀ ⦃x y₁ y₂ : ℝ⦄, (x, y₁) ∈ Ω → (x, y₂) ∈ Ω → y₁ ≤ y₂ → f x y₂ ≤ f x y₁) := by rfl

/-- Characterization of `IsRegionOfInhibition`. -/
@[grind =]
theorem isRegionOfInhibition_iff {f : ℝ → ℝ → ℝ} {Ω : Set (ℝ × ℝ)} :
    IsRegionOfInhibition f Ω ↔
      Ω ⊆ nonnegQuad ∧
        ∀ ⦃x y₁ y₂ : ℝ⦄, (x, y₁) ∈ Ω → (x, y₂) ∈ Ω → y₁ ≤ y₂ → f x y₂ ≤ f x y₁ := by rfl

/-- Strict version of Definition 3.12 (`\label{Definition_Inhibition}`): `y ↦ f x y` is strictly
decreasing on vertical slices of `Ω ⊆ nonnegQuad` (corresponding to `∂_y f < 0`). -/
def IsStrictRegionOfInhibition (f : ℝ → ℝ → ℝ) (Ω : Set (ℝ × ℝ)) : Prop :=
  Ω ⊆ nonnegQuad ∧
    ∀ ⦃x y₁ y₂ : ℝ⦄, (x, y₁) ∈ Ω → (x, y₂) ∈ Ω → y₁ < y₂ → f x y₂ < f x y₁

/-- Characterization of `IsStrictRegionOfInhibition`. -/
@[grind =]
theorem isStrictRegionOfInhibition_iff {f : ℝ → ℝ → ℝ} {Ω : Set (ℝ × ℝ)} :
    IsStrictRegionOfInhibition f Ω ↔
      Ω ⊆ nonnegQuad ∧
        ∀ ⦃x y₁ y₂ : ℝ⦄, (x, y₁) ∈ Ω → (x, y₂) ∈ Ω → y₁ < y₂ → f x y₂ < f x y₁ := by rfl

/-- Every strict region of inhibition is a region of inhibition. -/
theorem IsStrictRegionOfInhibition.to_isRegionOfInhibition {f : ℝ → ℝ → ℝ} {Ω : Set (ℝ × ℝ)}
    (h : IsStrictRegionOfInhibition f Ω) : IsRegionOfInhibition f Ω := by
  refine ⟨h.1, fun x y₁ y₂ hp₁ hp₂ hy ↦ ?_⟩
  rcases hy.eq_or_lt with rfl | hlt
  · exact le_rfl
  · exact (h.2 hp₁ hp₂ hlt).le

/-- Restricting a region of inhibition to a subset `Ω' ⊆ Ω` yields a region of inhibition. -/
theorem IsRegionOfInhibition.mono {f : ℝ → ℝ → ℝ} {Ω Ω' : Set (ℝ × ℝ)}
    (h : IsRegionOfInhibition f Ω) (hsub : Ω' ⊆ Ω) : IsRegionOfInhibition f Ω' :=
  ⟨hsub.trans h.1, fun _ _ _ hp₁ hp₂ hy ↦ h.2 (hsub hp₁) (hsub hp₂) hy⟩

/-- Restricting a strict region of inhibition to a subset `Ω' ⊆ Ω` yields a strict region of
inhibition. -/
theorem IsStrictRegionOfInhibition.mono {f : ℝ → ℝ → ℝ} {Ω Ω' : Set (ℝ × ℝ)}
    (h : IsStrictRegionOfInhibition f Ω) (hsub : Ω' ⊆ Ω) : IsStrictRegionOfInhibition f Ω' :=
  ⟨hsub.trans h.1, fun _ _ _ hp₁ hp₂ hy ↦ h.2 (hsub hp₁) (hsub hp₂) hy⟩

/-- Derivative criterion for `IsRegionOfInhibition`: if `Ω ⊆ nonnegQuad` has convex vertical
fibers and `∂_y f(x, y) ≤ 0` on `Ω`, then `Ω` is a region of inhibition. -/
theorem isRegionOfInhibition_of_deriv_snd_nonpos {f fy : ℝ → ℝ → ℝ} {Ω : Set (ℝ × ℝ)}
    (hsub : Ω ⊆ nonnegQuad)
    (hconv : ∀ x : ℝ, Convex ℝ {y : ℝ | (x, y) ∈ Ω})
    (hderiv : ∀ ⦃x y : ℝ⦄, (x, y) ∈ Ω → HasDerivAt (fun z ↦ f x z) (fy x y) y)
    (hnonpos : ∀ ⦃x y : ℝ⦄, (x, y) ∈ Ω → fy x y ≤ 0) :
    IsRegionOfInhibition f Ω := by
  refine ⟨hsub, fun x y₁ y₂ hp₁ hp₂ hy ↦ ?_⟩
  have hanti : AntitoneOn (fun z ↦ f x z) {y : ℝ | (x, y) ∈ Ω} :=
    antitoneOn_of_deriv_nonpos (hconv x)
      (fun z hz ↦ (hderiv hz).continuousAt.continuousWithinAt)
      (fun z hz ↦
        (hderiv (interior_subset (s := {y : ℝ | (x, y) ∈ Ω})
          hz)).differentiableAt.differentiableWithinAt)
      (fun z hz ↦ by
        have hz' : (x, z) ∈ Ω := interior_subset (s := {y : ℝ | (x, y) ∈ Ω}) hz
        rw [(hderiv hz').deriv]
        exact hnonpos hz')
  exact hanti hp₁ hp₂ hy

/-- Derivative criterion for `IsStrictRegionOfInhibition`: if `Ω ⊆ nonnegQuad` has convex
vertical fibers and `∂_y f(x, y) < 0` on `Ω`, then `Ω` is a strict region of inhibition. -/
theorem isStrictRegionOfInhibition_of_deriv_snd_neg {f fy : ℝ → ℝ → ℝ} {Ω : Set (ℝ × ℝ)}
    (hsub : Ω ⊆ nonnegQuad)
    (hconv : ∀ x : ℝ, Convex ℝ {y : ℝ | (x, y) ∈ Ω})
    (hderiv : ∀ ⦃x y : ℝ⦄, (x, y) ∈ Ω → HasDerivAt (fun z ↦ f x z) (fy x y) y)
    (hneg : ∀ ⦃x y : ℝ⦄, (x, y) ∈ Ω → fy x y < 0) :
    IsStrictRegionOfInhibition f Ω := by
  refine ⟨hsub, fun x y₁ y₂ hp₁ hp₂ hy ↦ ?_⟩
  have hanti : StrictAntiOn (fun z ↦ f x z) {y : ℝ | (x, y) ∈ Ω} :=
    strictAntiOn_of_deriv_neg (hconv x)
      (fun z hz ↦ (hderiv hz).continuousAt.continuousWithinAt)
      (fun z hz ↦ by
        have hz' : (x, z) ∈ Ω := interior_subset (s := {y : ℝ | (x, y) ∈ Ω}) hz
        rw [(hderiv hz').deriv]
        exact hneg hz')
  exact hanti hp₁ hp₂ hy

/-- Section 3.2 Definition: the graph of `ψ` is *bounded below* by the graph of `φ` if
`φ₂(s₁) < ψ₂(s₂)` whenever `φ₁(s₁) = ψ₁(s₂)` for any `s₁, s₂ > 0`. -/
def IsBoundedBelow (φ ψ : ℝ → ℝ × ℝ) : Prop :=
  ∀ s₁ s₂ : ℝ, 0 < s₁ → 0 < s₂ → (φ s₁).1 = (ψ s₂).1 → (φ s₁).2 < (ψ s₂).2

/-- Characterization of `IsBoundedBelow`. -/
@[grind =]
theorem isBoundedBelow_iff {φ ψ : ℝ → ℝ × ℝ} :
    IsBoundedBelow φ ψ ↔
      ∀ s₁ s₂ : ℝ, 0 < s₁ → 0 < s₂ → (φ s₁).1 = (ψ s₂).1 → (φ s₁).2 < (ψ s₂).2 := by rfl

/-- Variant of `IsBoundedBelow` including `t = 0` (`s₁, s₂ ≥ 0`), needed when `x_p = x_r`. -/
def IsBoundedBelowNonneg (φ ψ : ℝ → ℝ × ℝ) : Prop :=
  ∀ s₁ s₂ : ℝ, 0 ≤ s₁ → 0 ≤ s₂ → (φ s₁).1 = (ψ s₂).1 → (φ s₁).2 < (ψ s₂).2

/-- Characterization of `IsBoundedBelowNonneg`. -/
@[grind =]
theorem isBoundedBelowNonneg_iff {φ ψ : ℝ → ℝ × ℝ} :
    IsBoundedBelowNonneg φ ψ ↔
      ∀ s₁ s₂ : ℝ, 0 ≤ s₁ → 0 ≤ s₂ → (φ s₁).1 = (ψ s₂).1 → (φ s₁).2 < (ψ s₂).2 := by rfl

/-- Section 3.2 Definition: the graph of `ψ` is *bounded above* by the graph of `φ` if
`ψ₂(s₂) < φ₂(s₁)` whenever `φ₁(s₁) = ψ₁(s₂)` for any `s₁, s₂ > 0`. -/
def IsBoundedAbove (φ ψ : ℝ → ℝ × ℝ) : Prop :=
  ∀ s₁ s₂ : ℝ, 0 < s₁ → 0 < s₂ → (φ s₁).1 = (ψ s₂).1 → (ψ s₂).2 < (φ s₁).2

/-- Characterization of `IsBoundedAbove`. -/
@[grind =]
theorem isBoundedAbove_iff {φ ψ : ℝ → ℝ × ℝ} :
    IsBoundedAbove φ ψ ↔
      ∀ s₁ s₂ : ℝ, 0 < s₁ → 0 < s₂ → (φ s₁).1 = (ψ s₂).1 → (ψ s₂).2 < (φ s₁).2 := by rfl

/-- **Boundary counterexample to Proposition 3.14 (`\label{THM: Inhibition_1}`) at `x_p = x_r`**:
for the planar ODE `ẋ = x(-1 + 2y)`, `ẏ = -2y` (`f_y = 2x > 0` on `(0, ∞) × [0, ∞)`), the
trajectories `φ(t) = (exp(-t + 2(1 - exp(-2t))), 2 exp(-2t))` from `(1, 2)` and
`ψ(t) = (exp(-t + (1 / 4)(1 - exp(-2t))), (1 / 4) exp(-2t))` from `(1, 1/4)` satisfy
`StandingAssumptions`, `IsBoundedBelow φ ψ` (for all `s₁, s₂ > 0`), and `ExhibitsTolerance φ ψ`,
yet no region of inhibition `Ω` contains `ψ(s₁)` and `φ(s₂)` for any `s₁, s₂ > 0` with
`ψ₁(s₁) = φ₁(s₂)`. -/
theorem inhibition1_boundary_counterexample :
    let f : ℝ → ℝ → ℝ := fun x y ↦ x * (-1 + 2 * y)
    let g : ℝ → ℝ → ℝ := fun _ y ↦ -2 * y
    let φ : ℝ → ℝ × ℝ := fun t ↦
      (Real.exp (-t + 2 * (1 - Real.exp (-2 * t))), 2 * Real.exp (-2 * t))
    let ψ : ℝ → ℝ × ℝ := fun t ↦
      (Real.exp (-t + (1 / 4) * (1 - Real.exp (-2 * t))), (1 / 4) * Real.exp (-2 * t))
    StandingAssumptions f g φ ψ ∧
      IsBoundedBelow φ ψ ∧
      ExhibitsTolerance φ ψ ∧
      ¬ ∃ Ω : Set (ℝ × ℝ), IsRegionOfInhibition f Ω ∧
        ∃ s₁ s₂ : ℝ, 0 < s₁ ∧ 0 < s₂ ∧ (ψ s₁).1 = (φ s₂).1 ∧ ψ s₁ ∈ Ω ∧ φ s₂ ∈ Ω := by
  intro f g φ ψ
  have hloc : LocallyLipschitzOn nonnegQuad (planarField f g) := by
    rw [planarField_def]
    have hcont : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ (f p.1 p.2, g p.1 p.2)) := by
      dsimp [f, g]
      fun_prop
    exact hcont.locallyLipschitz.locallyLipschitzOn (s := nonnegQuad)
  have ha1 : IsStableRealNodeAtZero f g := by
    let J : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then (-1 : ℝ) else 0) else (if j = 0 then 0 else -2)
    have hfderiv : HasFDerivAt (planarField f g) (ODE.prodMatrixCLM J) (0, 0) := by
      rw [planarField_def]
      have h1 : HasFDerivAt (fun p : ℝ × ℝ ↦ f p.1 p.2)
          ((-1 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ) (0, 0) := by
        have hm := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := (0, 0)) |>.mul
          ((((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := (0, 0))).const_mul
            (2 : ℝ)).const_add (-1 : ℝ))
        refine hm.congr_fderiv (ContinuousLinearMap.ext fun p ↦ ?_)
        simp
      have h2 : HasFDerivAt (fun p : ℝ × ℝ ↦ g p.1 p.2)
          ((-2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) (0, 0) := by
        simpa [g] using (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.const_mul (-2 : ℝ)
      refine (h1.prodMk h2).congr_fderiv (ContinuousLinearMap.ext fun p ↦ Prod.ext ?_ ?_)
      · simp [J, ODE.prodMatrixCLM_apply]
      · simp [J, ODE.prodMatrixCLM_apply]
    exact isStableRealNodeAtZero_of_hasFDerivAt (by simp [planarField_apply, f, g]) hfderiv
      (by simp [J, Matrix.trace_fin_two]; norm_num) (by simp [J, Matrix.det_fin_two])
      (by simp [J, Matrix.trace_fin_two, Matrix.det_fin_two]; norm_num)
  have hφ_sol : IsForwardSol f g φ := by
    refine IsForwardSol.of_forall fun t _ ↦ ?_
    have hexp2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-2 * s)) (-2 * Real.exp (-2 * t)) t :=
      (((hasDerivAt_id t).const_mul (-2 : ℝ)).exp).congr_deriv (by simp [mul_comm])
    have hd1 : HasDerivAt (fun s ↦ (φ s).1) (f (φ t).1 (φ t).2) t := by
      have hexp : HasDerivAt (fun s ↦ -s + 2 * (1 - Real.exp (-2 * s)))
          (-1 + 2 * (2 * Real.exp (-2 * t))) t :=
        ((hasDerivAt_id t).neg.add
          (((hasDerivAt_const t (1 : ℝ)).sub hexp2).const_mul (2 : ℝ))).congr_deriv (by ring)
      exact hexp.exp.congr_deriv (by dsimp [φ, f])
    have hd2 : HasDerivAt (fun s ↦ (φ s).2) (g (φ t).1 (φ t).2) t :=
      (hexp2.const_mul (2 : ℝ)).congr_deriv (by dsimp [φ, g]; ring)
    rw [planarField_apply]
    exact hd1.hasDerivWithinAt.prodMk hd2.hasDerivWithinAt
  have hψ_sol : IsForwardSol f g ψ := by
    refine IsForwardSol.of_forall fun t _ ↦ ?_
    have hexp2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-2 * s)) (-2 * Real.exp (-2 * t)) t :=
      (((hasDerivAt_id t).const_mul (-2 : ℝ)).exp).congr_deriv (by simp [mul_comm])
    have hd1 : HasDerivAt (fun s ↦ (ψ s).1) (f (ψ t).1 (ψ t).2) t := by
      have hexp : HasDerivAt (fun s ↦ -s + (1 / 4) * (1 - Real.exp (-2 * s)))
          (-1 + 2 * ((1 / 4) * Real.exp (-2 * t))) t :=
        ((hasDerivAt_id t).neg.add
          (((hasDerivAt_const t (1 : ℝ)).sub hexp2).const_mul (1 / 4 : ℝ))).congr_deriv (by ring)
      exact hexp.exp.congr_deriv (by dsimp [ψ, f])
    have hd2 : HasDerivAt (fun s ↦ (ψ s).2) (g (ψ t).1 (ψ t).2) t :=
      (hexp2.const_mul (1 / 4 : ℝ)).congr_deriv (by dsimp [ψ, g]; ring)
    rw [planarField_apply]
    exact hd1.hasDerivWithinAt.prodMk hd2.hasDerivWithinAt
  have hφ_nn : ∀ t ≥ 0, φ t ∈ nonnegQuad := fun t _ ↦
    mem_nonnegQuad_iff.mpr ⟨(Real.exp_pos _).le, by positivity⟩
  have hψ_nn : ∀ t ≥ 0, ψ t ∈ nonnegQuad := fun t _ ↦
    mem_nonnegQuad_iff.mpr ⟨(Real.exp_pos _).le, by positivity⟩
  have hφ_lim : Tendsto φ atTop (𝓝 (0, 0)) := by
    have hexp2 : Tendsto (fun t : ℝ ↦ Real.exp (-2 * t)) atTop (𝓝 0) := by
      have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
      simpa only [Function.comp_def, id_eq, neg_mul] using h
    have hexp1 : Tendsto (fun t : ℝ ↦ -t + 2 * (1 - Real.exp (-2 * t))) atTop atBot :=
      Tendsto.atBot_add tendsto_neg_atTop_atBot
        ((tendsto_const_nhds (x := (2 : ℝ))).mul (tendsto_const_nhds.sub hexp2))
    have h2 : Tendsto (fun t : ℝ ↦ 2 * Real.exp (-2 * t)) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_const_nhds (x := (2 : ℝ))).mul hexp2
    exact (Real.tendsto_exp_atBot.comp hexp1).prodMk_nhds h2
  have hψ_lim : Tendsto ψ atTop (𝓝 (0, 0)) := by
    have hexp2 : Tendsto (fun t : ℝ ↦ Real.exp (-2 * t)) atTop (𝓝 0) := by
      have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
      simpa only [Function.comp_def, id_eq, neg_mul] using h
    have hexp1 : Tendsto (fun t : ℝ ↦ -t + (1 / 4) * (1 - Real.exp (-2 * t))) atTop atBot :=
      Tendsto.atBot_add tendsto_neg_atTop_atBot
        ((tendsto_const_nhds (x := (1 / 4 : ℝ))).mul (tendsto_const_nhds.sub hexp2))
    have h2 : Tendsto (fun t : ℝ ↦ (1 / 4 : ℝ) * Real.exp (-2 * t)) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_const_nhds (x := (1 / 4 : ℝ))).mul hexp2
    exact (Real.tendsto_exp_atBot.comp hexp1).prodMk_nhds h2
  have hst : StandingAssumptions f g φ ψ :=
    ⟨hloc, ha1, hφ_sol, hψ_sol, by simp [φ], by simp [ψ], hφ_nn, hψ_nn,
      hφ_lim, hψ_lim, by simp [φ, ψ]⟩
  have hbb : IsBoundedBelow φ ψ := by
    intro s₁ s₂ hs₁ hs₂ heq
    have hexp_eq : -s₁ + 2 * (1 - Real.exp (-2 * s₁)) = -s₂ + (1 / 4) * (1 - Real.exp (-2 * s₂)) :=
      Real.exp_injective heq
    have hψ_neg : -s₂ + (1 / 4) * (1 - Real.exp (-2 * s₂)) < 0 := by
      have hlin := Real.add_one_le_exp (-2 * s₂)
      linarith
    have hs₁_gt : 1 < s₁ := by
      by_contra hle
      push Not at hle
      rcases le_or_gt s₁ (1 / 2) with hs1_half | hs1_gt_half
      · have h_e2s : 1 + 2 * s₁ ≤ Real.exp (2 * s₁) := by
          have := Real.add_one_le_exp (2 * s₁)
          linarith
        have h_prod : Real.exp (-2 * s₁) * Real.exp (2 * s₁) = 1 := by
          rw [← Real.exp_add]; simp
        have h_bound : Real.exp (-2 * s₁) * (1 + 2 * s₁) ≤ 1 := by
          nlinarith [Real.exp_pos (-2 * s₁)]
        nlinarith [Real.exp_pos (-2 * s₁)]
      · have hexp_le : Real.exp (-2 * s₁) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
        have h_e1 : (2 : ℝ) ≤ Real.exp 1 := by
          have := Real.add_one_le_exp (1 : ℝ)
          linarith
        have h_prod : Real.exp (-1) * Real.exp 1 = 1 := by rw [← Real.exp_add]; simp
        have h_em1 : Real.exp (-1) ≤ 1 / 2 := by nlinarith [Real.exp_pos (-1)]
        linarith
    have h_e2s1 : Real.exp (-2 * s₁) < 1 / 5 := by
      have hlt : Real.exp (-2 * s₁) < Real.exp (-2) := Real.exp_lt_exp.mpr (by linarith)
      have h_half : (3 : ℝ) / 2 ≤ Real.exp (1 / 2) := by
        have := Real.add_one_le_exp (1 / 2 : ℝ)
        linarith
      have h_e2_pos : (5 : ℝ) < Real.exp 2 := by
        have heq4 : Real.exp 2 = Real.exp (1 / 2) ^ 4 := by
          rw [← Real.exp_nat_mul]; norm_num
        rw [heq4]
        have hsq : (9 : ℝ) / 4 ≤ Real.exp (1 / 2) ^ 2 := by nlinarith
        nlinarith [sq_nonneg (Real.exp (1 / 2) ^ 2)]
      have hprod : Real.exp (-2) * Real.exp 2 = 1 := by rw [← Real.exp_add]; simp
      have h_em2 : Real.exp (-2) < 1 / 5 := by nlinarith [Real.exp_pos (-2)]
      linarith
    have hdiff : (27 : ℝ) / 20 < s₁ - s₂ := by
      have := Real.exp_pos (-2 * s₂)
      linarith
    have h_ratio : Real.exp (-2 * (s₁ - s₂)) < 1 / 8 := by
      have hlt : Real.exp (-2 * (s₁ - s₂)) < Real.exp (-27 / 10) :=
        Real.exp_lt_exp.mpr (by linarith)
      have h_310 : (13 : ℝ) / 10 ≤ Real.exp (3 / 10) := by
        have := Real.add_one_le_exp (3 / 10 : ℝ)
        linarith
      have h_e27_pos : (8 : ℝ) < Real.exp (27 / 10) := by
        have heq9 : Real.exp (27 / 10) = Real.exp (3 / 10) ^ 9 := by
          rw [← Real.exp_nat_mul]; norm_num
        rw [heq9]
        have h2 : (169 : ℝ) / 100 ≤ Real.exp (3 / 10) ^ 2 := by nlinarith
        have h4 : (28561 : ℝ) / 10000 ≤ Real.exp (3 / 10) ^ 4 := by
          have : Real.exp (3 / 10) ^ 4 = (Real.exp (3 / 10) ^ 2) ^ 2 := by ring
          rw [this]; nlinarith
        have h8 : (8 : ℝ) < Real.exp (3 / 10) ^ 8 := by
          have : Real.exp (3 / 10) ^ 8 = (Real.exp (3 / 10) ^ 4) ^ 2 := by ring
          rw [this]; nlinarith
        have : Real.exp (3 / 10) ^ 9 = Real.exp (3 / 10) ^ 8 * Real.exp (3 / 10) := by ring
        rw [this]; nlinarith
      have hprod : Real.exp (-27 / 10) * Real.exp (27 / 10) = 1 := by
        rw [← Real.exp_add]; norm_num
      have h_em27 : Real.exp (-27 / 10) < 1 / 8 := by nlinarith [Real.exp_pos (-27 / 10)]
      linarith
    have hexp_rel : Real.exp (-2 * s₁) = Real.exp (-2 * (s₁ - s₂)) * Real.exp (-2 * s₂) := by
      rw [← Real.exp_add]; congr 1; ring
    dsimp [φ, ψ]
    rw [hexp_rel]
    nlinarith [Real.exp_pos (-2 * s₂)]
  have htol : ExhibitsTolerance φ ψ := by
    rw [exhibitsTolerance_iff]
    refine ⟨1, zero_lt_one, ?_⟩
    dsimp [φ, ψ]
    rw [Real.exp_lt_exp]
    have hlt : Real.exp (-2) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    linarith
  refine ⟨hst, hbb, htol, ?_⟩
  rintro ⟨Ω, ⟨_, hanti⟩, s₁, s₂, hs₁, hs₂, heq, hψΩ, hφΩ⟩
  have hy_lt : (φ s₂).2 < (ψ s₁).2 := hbb s₂ s₁ hs₂ hs₁ heq.symm
  have hle : f (ψ s₁).1 (ψ s₁).2 ≤ f (φ s₂).1 (φ s₂).2 := by
    have hφΩ' : ((ψ s₁).1, (φ s₂).2) ∈ Ω := by
      rw [heq]; exact hφΩ
    have h1 : f (ψ s₁).1 (ψ s₁).2 ≤ f (ψ s₁).1 (φ s₂).2 := hanti hφΩ' hψΩ hy_lt.le
    calc f (ψ s₁).1 (ψ s₁).2 ≤ f (ψ s₁).1 (φ s₂).2 := h1
      _ = f (φ s₂).1 (φ s₂).2 := by rw [heq]
  have hgt : f (φ s₂).1 (φ s₂).2 < f (ψ s₁).1 (ψ s₁).2 := by
    rw [← heq]
    dsimp [f]
    have hx_pos : 0 < (ψ s₁).1 := Real.exp_pos _
    nlinarith
  linarith

/-- **Sharp repair 1 of Proposition 3.14 (`\label{THM: Inhibition_1}`)**: under strict `(A3)`
(`x_r < x_p`, i.e., `(φ 0).1 < (ψ 0).1`), if `ψ` is bounded below by `φ` and exhibits tolerance,
then there exist a region of inhibition `Ω` and `s₁, s₂ > 0` with `ψ₁(s₁) = φ₁(s₂)` and
`ψ(s₁), φ(s₂) ∈ Ω`. -/
theorem exists_regionOfInhibition_of_strict_a3 {f g : ℝ → ℝ → ℝ} {φ ψ : ℝ → ℝ × ℝ}
    (h : StandingAssumptions f g φ ψ) (ha3_strict : (φ 0).1 < (ψ 0).1)
    (hbb : IsBoundedBelow φ ψ) (htol : ExhibitsTolerance φ ψ) :
    ∃ Ω : Set (ℝ × ℝ), IsRegionOfInhibition f Ω ∧
      ∃ s₁ s₂ : ℝ, 0 < s₁ ∧ 0 < s₂ ∧ (ψ s₁).1 = (φ s₂).1 ∧ ψ s₁ ∈ Ω ∧ φ s₂ ∈ Ω := by
  rw [exhibitsTolerance_iff] at htol
  obtain ⟨τ, hτ, hlt⟩ := htol
  obtain ⟨t₁, t₂, _, ht₁_nn, ht₁_eq, _, hf_le⟩ :=
    exists_Ioo_crossing_of_exhibitsTolerance h hτ hlt
  have ht₁_pos : 0 < t₁ := lt_of_le_of_ne ht₁_nn fun h0 ↦ by
    linarith [h0 ▸ ht₁_eq, ha3_strict]
  have hy_lt : (φ t₁).2 < (ψ t₁).2 := hbb t₁ t₁ ht₁_pos ht₁_pos ht₁_eq.symm
  refine ⟨{ψ t₁, φ t₁}, ⟨?_, ?_⟩, t₁, t₁, ht₁_pos, ht₁_pos, ht₁_eq,
    mem_insert _ _, mem_insert_of_mem _ (mem_singleton _)⟩
  · rintro p (rfl | rfl)
    · exact h.psi_nonneg t₁ ht₁_nn
    · exact h.phi_nonneg t₁ ht₁_nn
  · intro x y₁ y₂ hp₁ hp₂ hy
    simp only [mem_insert_iff, mem_singleton_iff] at hp₁ hp₂
    rcases hp₁ with h1 | h1 <;> rcases hp₂ with h2 | h2
    · have hy_eq : y₁ = y₂ := (congrArg Prod.snd h1).trans (congrArg Prod.snd h2).symm
      rw [hy_eq]
    · exfalso
      linarith [congrArg Prod.snd h1, congrArg Prod.snd h2, hy_lt]
    · have hx1 : x = (φ t₁).1 := congrArg Prod.fst h1
      have hy1 : y₁ = (φ t₁).2 := congrArg Prod.snd h1
      have hy2 : y₂ = (ψ t₁).2 := congrArg Prod.snd h2
      have hf1 : f (φ t₁).1 (ψ t₁).2 ≤ f (φ t₁).1 (φ t₁).2 := by
        calc f (φ t₁).1 (ψ t₁).2 = f (ψ t₁).1 (ψ t₁).2 := by rw [ht₁_eq]
          _ ≤ f (φ t₁).1 (φ t₁).2 := hf_le
      rw [hx1, hy1, hy2]
      exact hf1
    · have hy_eq : y₁ = y₂ := (congrArg Prod.snd h1).trans (congrArg Prod.snd h2).symm
      rw [hy_eq]

/-- **Sharp repair 2 of Proposition 3.14 (`\label{THM: Inhibition_1}`)**: if `ψ` is bounded below
by `φ` on all `s₁, s₂ ≥ 0` (`IsBoundedBelowNonneg φ ψ`) and exhibits tolerance under
`StandingAssumptions`, then there exist a region of inhibition `Ω` and `s₁, s₂ ≥ 0` with
`ψ₁(s₁) = φ₁(s₂)` and `ψ(s₁), φ(s₂) ∈ Ω`. -/
theorem exists_regionOfInhibition_of_nonneg_times {f g : ℝ → ℝ → ℝ} {φ ψ : ℝ → ℝ × ℝ}
    (h : StandingAssumptions f g φ ψ) (hbb : IsBoundedBelowNonneg φ ψ)
    (htol : ExhibitsTolerance φ ψ) :
    ∃ Ω : Set (ℝ × ℝ), IsRegionOfInhibition f Ω ∧
      ∃ s₁ s₂ : ℝ, 0 ≤ s₁ ∧ 0 ≤ s₂ ∧ (ψ s₁).1 = (φ s₂).1 ∧ ψ s₁ ∈ Ω ∧ φ s₂ ∈ Ω := by
  rw [exhibitsTolerance_iff] at htol
  obtain ⟨τ, hτ, hlt⟩ := htol
  obtain ⟨t₁, t₂, _, ht₁_nn, ht₁_eq, _, hf_le⟩ :=
    exists_Ioo_crossing_of_exhibitsTolerance h hτ hlt
  have hy_lt : (φ t₁).2 < (ψ t₁).2 := hbb t₁ t₁ ht₁_nn ht₁_nn ht₁_eq.symm
  refine ⟨{ψ t₁, φ t₁}, ⟨?_, ?_⟩, t₁, t₁, ht₁_nn, ht₁_nn, ht₁_eq,
    mem_insert _ _, mem_insert_of_mem _ (mem_singleton _)⟩
  · rintro p (rfl | rfl)
    · exact h.psi_nonneg t₁ ht₁_nn
    · exact h.phi_nonneg t₁ ht₁_nn
  · intro x y₁ y₂ hp₁ hp₂ hy
    simp only [mem_insert_iff, mem_singleton_iff] at hp₁ hp₂
    rcases hp₁ with h1 | h1 <;> rcases hp₂ with h2 | h2
    · have hy_eq : y₁ = y₂ := (congrArg Prod.snd h1).trans (congrArg Prod.snd h2).symm
      rw [hy_eq]
    · exfalso
      linarith [congrArg Prod.snd h1, congrArg Prod.snd h2, hy_lt]
    · have hx1 : x = (φ t₁).1 := congrArg Prod.fst h1
      have hy1 : y₁ = (φ t₁).2 := congrArg Prod.snd h1
      have hy2 : y₂ = (ψ t₁).2 := congrArg Prod.snd h2
      have hf1 : f (φ t₁).1 (ψ t₁).2 ≤ f (φ t₁).1 (φ t₁).2 := by
        calc f (φ t₁).1 (ψ t₁).2 = f (ψ t₁).1 (ψ t₁).2 := by rw [ht₁_eq]
          _ ≤ f (φ t₁).1 (φ t₁).2 := hf_le
      rw [hx1, hy1, hy2]
      exact hf1
    · have hy_eq : y₁ = y₂ := (congrArg Prod.snd h1).trans (congrArg Prod.snd h2).symm
      rw [hy_eq]

/-- **Remark 7 (following Proposition 3.14, lines 449–451)**: if `(f, g)`
possesses an `n`-excitable forward trajectory `φ` in `nonnegQuad` satisfying `(A1)`–`(A2)`, then
there exists a strict region of inhibition `Ω ⊆ nonnegQuad` containing two points `φ s₁, φ s₂`
with `0 < s₁ < s₂`, `(φ s₁).1 = (φ s₂).1`, `(φ s₁).2 < (φ s₂).2`, and
`f (φ s₂).1 (φ s₂).2 < f (φ s₁).1 (φ s₁).2` (so in particular `Ω.Nonempty` and
`IsRegionOfInhibition f Ω`). -/
theorem exists_regionOfInhibition_of_excitable {n : ℕ} {f g : ℝ → ℝ → ℝ} {φ : ℝ → ℝ × ℝ}
    (hex : IsExcitable n f g φ) (hφ : IsForwardSol f g φ)
    (hφ_nn : ∀ t ≥ 0, φ t ∈ nonnegQuad) :
    ∃ Ω : Set (ℝ × ℝ), IsStrictRegionOfInhibition f Ω ∧ IsRegionOfInhibition f Ω ∧ Ω.Nonempty ∧
      ∃ s₁ s₂ : ℝ, 0 < s₁ ∧ s₁ < s₂ ∧ (φ s₁).1 = (φ s₂).1 ∧ (φ s₁).2 < (φ s₂).2 ∧
        φ s₁ ∈ Ω ∧ φ s₂ ∈ Ω := by
  rw [isExcitable_iff] at hex
  obtain ⟨te, hte⟩ := hex
  obtain ⟨hn, hte0, hte_mono, _, hg_pos, hf_pos0, hf_pos_even, _, hf_neg_tail⟩ :=
    isExcitableAt_iff.mp hte
  let t_prev : ℝ := te ⟨2 * (n - 1), by omega⟩
  let t_last : ℝ := te ⟨2 * n - 1, by omega⟩
  have hprev_nn : 0 ≤ t_prev := by
    have h0 : te ⟨0, by omega⟩ ≤ t_prev := hte_mono.monotone (Fin.mk_le_mk.mpr (by omega))
    linarith
  have hprev_lt : t_prev < t_last := hte_mono (Fin.mk_lt_mk.mpr (by omega))
  have hlast_pos : 0 < t_last := hprev_nn.trans_lt hprev_lt
  have hf_pos_left : ∀ t ∈ Ioo t_prev t_last, 0 < f (φ t).1 (φ t).2 := by
    intro t ht
    by_cases hn1 : n = 1
    · subst hn1
      have h0 : t_prev = 0 := by simpa [t_prev] using hte0
      exact hf_pos0 t ⟨h0 ▸ ht.1.le, ht.2⟩
    · have hne : (⟨n - 1, by omega⟩ : Fin n).1 ≠ 0 := by dsimp; omega
      have hidx : (⟨2 * (n - 1) + 1, by omega⟩ : Fin (2 * n)) = ⟨2 * n - 1, by omega⟩ := by
        ext; dsimp; omega
      have ht2 : t < te ⟨2 * (n - 1) + 1, by omega⟩ := by rw [hidx]; exact ht.2
      exact hf_pos_even ⟨n - 1, by omega⟩ hne t ⟨ht.1, ht2⟩
  have hmono_left : StrictMonoOn (fun t ↦ (φ t).1) (Icc t_prev t_last) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc t_prev t_last)
      (hφ.continuousOn_fst.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hprev_nn)))
      fun t ht ↦ ?_
    rw [interior_Icc] at ht
    rw [(hφ.hasDerivAt_fst_of_pos (hprev_nn.trans_lt ht.1)).deriv]
    exact hf_pos_left t ht
  have hanti_right : StrictAntiOn (fun t ↦ (φ t).1) (Ici t_last) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici t_last)
      (hφ.continuousOn_fst.mono (Ici_subset_Ici.mpr hlast_pos.le)) fun t ht ↦ ?_
    rw [interior_Ici] at ht
    rw [(hφ.hasDerivAt_fst_of_pos (hlast_pos.trans ht)).deriv]
    exact hf_neg_tail t ht
  have hg_last : 0 < g (φ t_last).1 (φ t_last).2 := hg_pos t_last ⟨hlast_pos.le, le_rfl⟩
  have hslope_pos : ∀ᶠ t in 𝓝[>] t_last, (φ t_last).2 < (φ t).2 := by
    have hd := (hφ.hasDerivAt_snd_of_pos hlast_pos).hasDerivWithinAt (s := Ioi t_last)
    have hts := hasDerivWithinAt_iff_tendsto_slope.mp hd
    rw [sdiff_singleton_eq_self (lt_irrefl t_last)] at hts
    filter_upwards [hts.eventually (lt_mem_nhds hg_last), self_mem_nhdsWithin] with t hpos ht
    rw [slope_def_field] at hpos
    have hnum : 0 < (φ t).2 - (φ t_last).2 := by
      have := mul_pos hpos (sub_pos.mpr ht)
      rwa [div_mul_cancel₀ _ (sub_pos.mpr ht).ne'] at this
    linarith
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp hslope_pos
  have hmono_y_left : StrictMonoOn (fun t ↦ (φ t).2) (Icc 0 t_last) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 t_last)
      (hφ.continuousOn_snd.mono Icc_subset_Ici_self) fun t ht ↦ ?_
    rw [interior_Icc] at ht
    rw [(hφ.hasDerivAt_snd_of_pos ht.1).deriv]
    exact hg_pos t ⟨ht.1.le, ht.2.le⟩
  let t_mid : ℝ := (t_prev + t_last) / 2
  have ht_mid_gt : t_prev < t_mid := by dsimp [t_mid]; linarith
  have ht_mid_lt : t_mid < t_last := by dsimp [t_mid]; linarith
  have ht_mid_pos : 0 < t_mid := hprev_nn.trans_lt ht_mid_gt
  have hx_mid_lt : (φ t_mid).1 < (φ t_last).1 :=
    hmono_left ⟨ht_mid_gt.le, ht_mid_lt.le⟩ ⟨hprev_lt.le, le_rfl⟩ ht_mid_lt
  let s₂_cand : ℝ := t_last + δ / 2
  have hs₂_cand_gt : t_last < s₂_cand := by dsimp [s₂_cand]; linarith
  have hx_cand_lt : (φ s₂_cand).1 < (φ t_last).1 :=
    hanti_right le_rfl hs₂_cand_gt.le hs₂_cand_gt
  let x_val : ℝ := max (φ t_mid).1 (φ s₂_cand).1
  have hx_val_lt : x_val < (φ t_last).1 := max_lt hx_mid_lt hx_cand_lt
  obtain ⟨s₁, hs₁_mem, hs₁_eq⟩ := intermediate_value_Icc ht_mid_lt.le
    (hφ.continuousOn_fst.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr ht_mid_pos.le)))
    ⟨le_max_left _ _, hx_val_lt.le⟩
  obtain ⟨s₂, hs₂_mem, hs₂_eq⟩ := intermediate_value_Icc' hs₂_cand_gt.le
    (hφ.continuousOn_fst.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hlast_pos.le)))
    ⟨le_max_right _ _, hx_val_lt.le⟩
  have hs₁_lt : s₁ < t_last := lt_of_le_of_ne hs₁_mem.2 fun h0 ↦
    hx_val_lt.ne (hs₁_eq.symm.trans (h0 ▸ rfl))
  have hs₂_gt : t_last < s₂ := lt_of_le_of_ne hs₂_mem.1 fun h0 ↦
    hx_val_lt.ne (hs₂_eq.symm.trans (h0 ▸ rfl))
  have hs₁_pos : 0 < s₁ := ht_mid_pos.trans_le hs₁_mem.1
  have hy_s₁_lt : (φ s₁).2 < (φ t_last).2 :=
    hmono_y_left ⟨hs₁_pos.le, hs₁_lt.le⟩ ⟨hlast_pos.le, le_rfl⟩ hs₁_lt
  have hs₂_dist : dist s₂ t_last < δ := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hs₂_gt)]
    have : s₂ ≤ t_last + δ / 2 := hs₂_mem.2
    linarith
  have hy_s₂_gt : (φ t_last).2 < (φ s₂).2 := hball ⟨hs₂_dist, hs₂_gt⟩
  have hy_lt : (φ s₁).2 < (φ s₂).2 := hy_s₁_lt.trans hy_s₂_gt
  have hf_s₁ : 0 < f (φ s₁).1 (φ s₁).2 := hf_pos_left s₁ ⟨ht_mid_gt.trans_le hs₁_mem.1, hs₁_lt⟩
  have hf_s₂ : f (φ s₂).1 (φ s₂).2 < 0 := hf_neg_tail s₂ hs₂_gt
  have hstrict : IsStrictRegionOfInhibition f {φ s₁, φ s₂} := by
    refine ⟨?_, ?_⟩
    · rintro p (rfl | rfl)
      · exact hφ_nn s₁ hs₁_pos.le
      · exact hφ_nn s₂ (hlast_pos.trans hs₂_gt).le
    · intro x y₁ y₂ hp₁ hp₂ hy
      simp only [mem_insert_iff, mem_singleton_iff] at hp₁ hp₂
      rcases hp₁ with h1 | h1 <;> rcases hp₂ with h2 | h2
      · exfalso; linarith [congrArg Prod.snd h1, congrArg Prod.snd h2]
      · have hx1 : x = (φ s₁).1 := congrArg Prod.fst h1
        have hy1 : y₁ = (φ s₁).2 := congrArg Prod.snd h1
        have hy2 : y₂ = (φ s₂).2 := congrArg Prod.snd h2
        have hx_eq : (φ s₁).1 = (φ s₂).1 := hs₁_eq.trans hs₂_eq.symm
        rw [hx1, hy1, hy2]
        have hf_s₂' : f (φ s₁).1 (φ s₂).2 < 0 := by rwa [hx_eq]
        linarith [hf_s₁, hf_s₂']
      · exfalso; linarith [congrArg Prod.snd h1, congrArg Prod.snd h2, hy_lt]
      · exfalso; linarith [congrArg Prod.snd h1, congrArg Prod.snd h2]
  exact ⟨{φ s₁, φ s₂}, hstrict, hstrict.to_isRegionOfInhibition, ⟨φ s₁, mem_insert _ _⟩,
    s₁, s₂, hs₁_pos, hs₁_lt.trans hs₂_gt, hs₁_eq.trans hs₂_eq.symm, hy_lt,
    mem_insert _ _, mem_insert_of_mem _ (mem_singleton _)⟩

private lemma le_excitableMaxX_zero {f g : ℝ → ℝ → ℝ} {φ ψ : ℝ → ℝ × ℝ}
    (h : StandingAssumptions f g φ ψ) : (φ 0).1 ≤ excitableMaxX φ := by
  have hbdd : BddAbove ((fun t ↦ (φ t).1) '' Ici 0) := by
    obtain ⟨T, hT⟩ := eventually_atTop.mp
      ((continuous_fst.continuousAt.tendsto.comp h.phi_tendsto).eventually (gt_mem_nhds one_pos))
    let K : Set ℝ := (fun t ↦ (φ t).1) '' Icc 0 (max 0 T)
    have hKc : IsCompact K := isCompact_Icc.image_of_continuousOn
      (h.phi_sol.continuousOn_fst.mono Icc_subset_Ici_self)
    obtain ⟨B, hB⟩ := hKc.bddAbove
    refine ⟨max B 1, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    rcases le_or_gt t (max 0 T) with hle | hgt
    · exact (hB ⟨t, ⟨ht, hle⟩, rfl⟩).trans (le_max_left _ _)
    · exact (hT t ((le_max_right 0 T).trans hgt.le)).le.trans (le_max_right _ _)
  rw [excitableMaxX_def]
  exact le_csSup hbdd ⟨0, le_rfl, rfl⟩

/-- Proposition 3.16 (`\label{THM: Inhibition_2}`): if `StandingAssumptions f g φ ψ` holds,
`x_p > M = excitableMaxX φ`, `ψ` is bounded above by `φ`, and `y` inhibits `x`
(`IsRegionOfInhibition f Ω`) in a region `Ω ⊆ nonnegQuad` containing `φ(t)` and `ψ(t)` for all
`t ≥ 0` and open in `nonnegQuad` along `ψ` (`∀ t > 0, Ω ∈ 𝓝[nonnegQuad] (ψ t)`), then `ψ` does not
exhibit tolerance with respect to `φ`. -/
theorem notExhibitsTolerance_of_isBoundedAbove {f g : ℝ → ℝ → ℝ} {φ ψ : ℝ → ℝ × ℝ}
    (h : StandingAssumptions f g φ ψ) (hxp : excitableMaxX φ < (ψ 0).1)
    (hba : IsBoundedAbove φ ψ) {Ω : Set (ℝ × ℝ)}
    (hΩ : IsRegionOfInhibition f Ω)
    (hφΩ : ∀ t ≥ 0, φ t ∈ Ω) (hψΩ : ∀ t ≥ 0, ψ t ∈ Ω)
    (hΩ_nhds : ∀ t > 0, Ω ∈ 𝓝[nonnegQuad] (ψ t)) :
    NotExhibitsTolerance φ ψ := by
  rw [notExhibitsTolerance_iff_not h.a3, exhibitsTolerance_iff]
  rintro ⟨τ, hτ, hlt⟩
  obtain ⟨t₁, t₂, hτ_mem, ht₁_nn, ht₁_eq, hlt_ioo, _⟩ :=
    exists_Ioo_crossing_of_exhibitsTolerance h hτ hlt
  have hM_ge := le_excitableMaxX_zero h
  have ht₁_pos : 0 < t₁ := lt_of_le_of_ne ht₁_nn fun h0 ↦ by
    linarith [h0 ▸ ht₁_eq, hM_ge, hxp]
  have hy_lt : (ψ t₁).2 < (φ t₁).2 := hba t₁ t₁ ht₁_pos ht₁_pos ht₁_eq.symm
  obtain ⟨K_lip, V_lip, hV_nhds, hlip⟩ := h.locLip (hψΩ t₁ ht₁_nn |> hΩ.1)
  obtain ⟨r_lip, hr_lip, hball_lip⟩ := Metric.mem_nhdsWithin_iff.mp hV_nhds
  obtain ⟨r_Ω, hr_Ω, hball_Ω⟩ := Metric.mem_nhdsWithin_iff.mp (hΩ_nhds t₁ ht₁_pos)
  let r : ℝ := min r_lip r_Ω
  have hr : 0 < r := lt_min hr_lip hr_Ω
  have hcont_y : ContinuousWithinAt (fun t ↦ (φ t).2 - (ψ t).2) (Ici t₁) t₁ :=
    ((h.phi_sol.continuousOn_snd.sub h.psi_sol.continuousOn_snd).continuousWithinAt
      ht₁_nn).mono (Ici_subset_Ici.mpr ht₁_nn)
  have hcont_ψ : ContinuousWithinAt ψ (Ici t₁) t₁ :=
    (h.psi_sol.continuousOn.continuousWithinAt ht₁_nn).mono (Ici_subset_Ici.mpr ht₁_nn)
  have hcont_mix : ContinuousWithinAt (fun t ↦ ((φ t).1, (ψ t).2)) (Ici t₁) t₁ :=
    ((h.phi_sol.continuousOn_fst.continuousWithinAt ht₁_nn).mono
      (Ici_subset_Ici.mpr ht₁_nn)).prodMk
      ((h.psi_sol.continuousOn_snd.continuousWithinAt ht₁_nn).mono (Ici_subset_Ici.mpr ht₁_nn))
  have hmix_eq : ((φ t₁).1, (ψ t₁).2) = ψ t₁ := Prod.ext ht₁_eq.symm rfl
  have hev : ∀ᶠ t in 𝓝[Ici t₁] t₁,
      0 < (φ t).2 - (ψ t).2 ∧ ψ t ∈ ball (ψ t₁) r ∧ ((φ t).1, (ψ t).2) ∈ ball (ψ t₁) r := by
    refine ((hcont_y.eventually (lt_mem_nhds (sub_pos.mpr hy_lt))).and
      ((hcont_ψ.eventually (Metric.ball_mem_nhds _ hr)).and ?_))
    exact hcont_mix.eventually (hmix_eq ▸ Metric.ball_mem_nhds (ψ t₁) hr)
  obtain ⟨δ_t, hδ_t, ht_ball⟩ := Metric.mem_nhdsWithin_iff.mp hev
  let b : ℝ := min τ (t₁ + δ_t / 2)
  have hb_gt : t₁ < b := lt_min hτ_mem.1 (by linarith)
  have hb_mem_ioo : b ∈ Ioo t₁ t₂ := ⟨hb_gt, (min_le_left _ _).trans_lt hτ_mem.2⟩
  let u : ℝ → ℝ := fun t ↦ (φ t).1 - (ψ t).1
  have hu_cont : ContinuousOn u (Icc t₁ b) :=
    (h.phi_sol.continuousOn_fst.sub h.psi_sol.continuousOn_fst).mono
      (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr ht₁_nn))
  have hu_t₁ : u t₁ = 0 := sub_eq_zero.mpr ht₁_eq.symm
  have hu_pos : 0 < u b := sub_pos.mpr (hlt_ioo b hb_mem_ioo)
  have hgron := le_gronwallBound_of_liminf_deriv_right_le
    (f := u) (f' := fun t ↦ f (φ t).1 (φ t).2 - f (ψ t).1 (ψ t).2)
    (δ := 0) (K := (K_lip : ℝ)) (ε := 0) hu_cont
    (fun t ht r_sl hr_sl ↦ by
      have hd_u : HasDerivWithinAt u (f (φ t).1 (φ t).2 - f (ψ t).1 (ψ t).2) (Ici t) t :=
        ((h.phi_sol.hasDerivWithinAt_fst (ht₁_nn.trans ht.1)).sub
          (h.psi_sol.hasDerivWithinAt_fst (ht₁_nn.trans ht.1))).mono
          (Ici_subset_Ici.mpr (ht₁_nn.trans ht.1))
      have hd_ioi := hd_u.mono (Ioi_subset_Ici_self : Ioi t ⊆ Ici t)
      have hts := hasDerivWithinAt_iff_tendsto_slope.mp hd_ioi
      rw [sdiff_singleton_eq_self (lt_irrefl t)] at hts
      exact (hts.eventually (gt_mem_nhds hr_sl)).frequently)
    hu_t₁.le
    (fun t ht ↦ by
      have ht_dist : dist t t₁ < δ_t := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
        have : b ≤ t₁ + δ_t / 2 := min_le_right _ _
        linarith [ht.2]
      obtain ⟨hy_diff, hψ_b, hmix_b⟩ := ht_ball ⟨ht_dist, ht.1⟩
      have ht_nn : 0 ≤ t := ht₁_nn.trans ht.1
      have hmix_nn : ((φ t).1, (ψ t).2) ∈ nonnegQuad :=
        mem_nonnegQuad_iff.mpr
          ⟨(mem_nonnegQuad_iff.mp (h.phi_nonneg t ht_nn)).1,
           (mem_nonnegQuad_iff.mp (h.psi_nonneg t ht_nn)).2⟩
      have hmix_Ω : ((φ t).1, (ψ t).2) ∈ Ω :=
        hball_Ω ⟨ball_subset_ball (min_le_right _ _) hmix_b, hmix_nn⟩
      have h_inhib : f (φ t).1 (φ t).2 ≤ f (φ t).1 (ψ t).2 :=
        hΩ.2 hmix_Ω (hφΩ t ht_nn) (sub_pos.mp hy_diff).le
      have hmix_V : ((φ t).1, (ψ t).2) ∈ V_lip :=
        hball_lip ⟨ball_subset_ball (min_le_left _ _) hmix_b, hmix_nn⟩
      have hψ_V : ψ t ∈ V_lip :=
        hball_lip ⟨ball_subset_ball (min_le_left _ _) hψ_b, h.psi_nonneg t ht_nn⟩
      have h_lip : f (φ t).1 (ψ t).2 - f (ψ t).1 (ψ t).2 ≤ (K_lip : ℝ) * u t := by
        rcases ht.1.eq_or_lt with rfl | ht_gt
        · simp [u, ht₁_eq]
        · have hu_t_pos : 0 < u t :=
            sub_pos.mpr (hlt_ioo t ⟨ht_gt, ht.2.trans hb_mem_ioo.2⟩)
          calc f (φ t).1 (ψ t).2 - f (ψ t).1 (ψ t).2
              ≤ |f (φ t).1 (ψ t).2 - f (ψ t).1 (ψ t).2| := le_abs_self _
            _ = dist (f (φ t).1 (ψ t).2) (f (ψ t).1 (ψ t).2) := (Real.dist_eq _ _).symm
            _ ≤ dist (planarField f g ((φ t).1, (ψ t).2)) (planarField f g (ψ t)) := by
                rw [Prod.dist_eq]
                simp [planarField_apply]
            _ ≤ K_lip * dist ((φ t).1, (ψ t).2) (ψ t) := hlip.dist_le_mul _ hmix_V _ hψ_V
            _ = K_lip * u t := by
                have hdist_eq : dist ((φ t).1, (ψ t).2) (ψ t) = u t := by
                  rw [Prod.dist_eq, Real.dist_eq, abs_of_pos hu_t_pos, dist_self, max_eq_left
                    hu_t_pos.le]
                rw [hdist_eq]
      linarith)
    b ⟨hb_gt.le, le_rfl⟩
  rw [gronwallBound_ε0_δ0] at hgron
  linarith

/-- Specialization of `notExhibitsTolerance_of_isBoundedAbove` when the entire nonnegative quadrant
`nonnegQuad` is a region of inhibition (Proposition 3.16). -/
theorem notExhibitsTolerance_of_isBoundedAbove_nonnegQuad {f g : ℝ → ℝ → ℝ} {φ ψ : ℝ → ℝ × ℝ}
    (h : StandingAssumptions f g φ ψ) (hxp : excitableMaxX φ < (ψ 0).1)
    (hba : IsBoundedAbove φ ψ) (hΩ : IsRegionOfInhibition f nonnegQuad) :
    NotExhibitsTolerance φ ψ :=
  notExhibitsTolerance_of_isBoundedAbove h hxp hba hΩ h.phi_nonneg h.psi_nonneg
    fun _ _ ↦ self_mem_nhdsWithin

/-- Strict-inhibition variant of Proposition 3.16 (`\label{THM: Inhibition_2}`) for arbitrary (not
necessarily relatively open) subsets `Ω ⊆ nonnegQuad`. -/
theorem notExhibitsTolerance_of_isBoundedAbove_strict {f g : ℝ → ℝ → ℝ} {φ ψ : ℝ → ℝ × ℝ}
    (h : StandingAssumptions f g φ ψ) (hxp : excitableMaxX φ < (ψ 0).1)
    (hba : IsBoundedAbove φ ψ) {Ω : Set (ℝ × ℝ)}
    (hΩ : IsStrictRegionOfInhibition f Ω)
    (hφΩ : ∀ t ≥ 0, φ t ∈ Ω) (hψΩ : ∀ t ≥ 0, ψ t ∈ Ω) :
    NotExhibitsTolerance φ ψ := by
  rw [notExhibitsTolerance_iff_not h.a3, exhibitsTolerance_iff]
  rintro ⟨τ, hτ, hlt⟩
  obtain ⟨t₁, _, _, ht₁_nn, ht₁_eq, _, hf_le⟩ :=
    exists_Ioo_crossing_of_exhibitsTolerance h hτ hlt
  have hM_ge := le_excitableMaxX_zero h
  have ht₁_pos : 0 < t₁ := lt_of_le_of_ne ht₁_nn fun h0 ↦ by
    linarith [h0 ▸ ht₁_eq, hM_ge, hxp]
  have hy_lt : (ψ t₁).2 < (φ t₁).2 := hba t₁ t₁ ht₁_pos ht₁_pos ht₁_eq.symm
  have hψΩ' : ((φ t₁).1, (ψ t₁).2) ∈ Ω := by
    rw [← ht₁_eq]; exact hψΩ t₁ ht₁_nn
  have hf_gt : f (φ t₁).1 (φ t₁).2 < f (ψ t₁).1 (ψ t₁).2 := by
    have h1 := hΩ.2 hψΩ' (hφΩ t₁ ht₁_nn) hy_lt
    rw [ht₁_eq]
    exact h1
  linarith

end IsoclinesAndInhibition

/-! ### 3. Time Interval Estimates and Isocline Bounds (Section 3.3) -/

section TimeIntervalEstimates

private lemma sum_fin_succ_sub {n : ℕ} (t : Fin (n + 1) → ℝ) :
    (∑ i : Fin n, (t i.succ - t i.castSucc)) = t (Fin.last n) - t 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    have hih := ih (fun i : Fin (n + 1) ↦ t i.castSucc)
    simp only [Fin.castSucc_succ, Fin.castSucc_zero] at hih
    rw [hih, Fin.succ_last]
    ring

/-- Passage-time integral identity `\label{tphi1}` on a single monotone graph segment: if `φ`
solves `ẋ = f(x, y)` on `[a, b]` with `φ(t) = (φ₁(t), v(φ₁(t)))`, `φ₁` monotone or antitone on
`[a, b]`, and `u ↦ f(u, v(u))` continuous and nonvanishing on `uIcc (φ₁(a)) (φ₁(b))`, then
`∫ u in (φ a).1..(φ b).1, (f u (v u))⁻¹ = b - a`. -/
theorem segment_passageTime_eq_integral {f g : ℝ → ℝ → ℝ} {φ : ℝ → ℝ × ℝ} {v : ℝ → ℝ}
    {a b : ℝ} (hab : a ≤ b) (hφ : IsSolOn f g (Icc a b) φ)
    (hgraph : ∀ t ∈ Icc a b, (φ t).2 = v (φ t).1)
    (hmono : MonotoneOn (fun t ↦ (φ t).1) (Icc a b) ∨
      AntitoneOn (fun t ↦ (φ t).1) (Icc a b))
    (hcont : ContinuousOn (fun u ↦ f u (v u)) (uIcc (φ a).1 (φ b).1))
    (hne : ∀ u ∈ uIcc (φ a).1 (φ b).1, f u (v u) ≠ 0) :
    (∫ u in (φ a).1..(φ b).1, (f u (v u))⁻¹) = b - a := by
  let x₀ := (φ a).1
  let x₁ := (φ b).1
  have hmaps : MapsTo (fun t ↦ (φ t).1) (Icc a b) (uIcc x₀ x₁) := by
    intro t ht
    rcases hmono with hm | ha
    · exact mem_uIcc_of_le (hm ⟨le_rfl, hab⟩ ht ht.1) (hm ht ⟨hab, le_rfl⟩ ht.2)
    · exact mem_uIcc_of_ge (ha ht ⟨hab, le_rfl⟩ ht.2) (ha ⟨le_rfl, hab⟩ ht ht.1)
  let clamp : ℝ → ℝ := fun u ↦ max (min x₀ x₁) (min (max x₀ x₁) u)
  have hclamp_mem : ∀ u : ℝ, clamp u ∈ uIcc x₀ x₁ := fun u ↦ by
    change clamp u ∈ Icc (min x₀ x₁) (max x₀ x₁)
    exact ⟨le_max_left _ _, max_le inf_le_sup (min_le_left _ _)⟩
  have hclamp_eq : ∀ u ∈ uIcc x₀ x₁, clamp u = u := fun u hu ↦ by
    change u ∈ Icc (min x₀ x₁) (max x₀ x₁) at hu
    dsimp [clamp]
    rw [min_eq_right hu.2, max_eq_right hu.1]
  have hclamp_cont : Continuous clamp :=
    continuous_const.max (continuous_const.min continuous_id)
  let gExt : ℝ → ℝ := fun u ↦ (f (clamp u) (v (clamp u)))⁻¹
  have hgExt_cont : Continuous gExt :=
    (hcont.inv₀ hne).comp_continuous hclamp_cont hclamp_mem
  let F : ℝ → ℝ := fun x ↦ ∫ u in x₀..x, gExt u
  have hF_deriv : ∀ x : ℝ, HasDerivAt F (gExt x) x := fun x ↦
    integral_hasDerivAt_right (hgExt_cont.intervalIntegrable _ _)
      (hgExt_cont.stronglyMeasurableAtFilter volume (𝓝 x)) hgExt_cont.continuousAt
  have hcomp : ∀ t ∈ Icc a b, HasDerivWithinAt (fun s ↦ F (φ s).1 - s) 0 (Icc a b) t := by
    intro t ht
    have hd1 := (hF_deriv (φ t).1).comp_hasDerivWithinAt t (hφ.hasDerivWithinAt_fst ht)
    have hg_val : gExt (φ t).1 = (f (φ t).1 (v (φ t).1))⁻¹ := by
      dsimp [gExt]; rw [hclamp_eq (φ t).1 (hmaps ht)]
    have hcancel : gExt (φ t).1 * f (φ t).1 (φ t).2 = 1 := by
      rw [hg_val, hgraph t ht]
      exact inv_mul_cancel₀ (hne (φ t).1 (hmaps ht))
    rw [hcancel] at hd1
    have hd2 : HasDerivWithinAt (fun s : ℝ ↦ s) 1 (Icc a b) t := hasDerivWithinAt_id t (Icc a b)
    exact (hd1.sub hd2).congr_deriv (sub_self 1)
  have hcomp_cont : ContinuousOn (fun s ↦ F (φ s).1 - s) (Icc a b) :=
    fun t ht ↦ (hcomp t ht).continuousWithinAt
  have hmono_le : MonotoneOn (fun s ↦ F (φ s).1 - s) (Icc a b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc a b) hcomp_cont
      (fun t ht ↦ (hcomp t (interior_subset ht)).differentiableWithinAt.mono interior_subset)
      fun t ht ↦ ?_
    have hd := ((hcomp t (interior_subset ht)).mono interior_subset).hasDerivAt
      (isOpen_interior.mem_nhds ht)
    rw [hd.deriv]
  have hanti_ge : AntitoneOn (fun s ↦ F (φ s).1 - s) (Icc a b) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc a b) hcomp_cont
      (fun t ht ↦ (hcomp t (interior_subset ht)).differentiableWithinAt.mono interior_subset)
      fun t ht ↦ ?_
    have hd := ((hcomp t (interior_subset ht)).mono interior_subset).hasDerivAt
      (isOpen_interior.mem_nhds ht)
    rw [hd.deriv]
  have hconst : F (φ b).1 - b = F (φ a).1 - a :=
    le_antisymm (hanti_ge ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab)
      (hmono_le ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab)
  have hF0 : F (φ a).1 = 0 := integral_same
  have hF1 : F (φ b).1 = ∫ u in (φ a).1..(φ b).1, (f u (v u))⁻¹ := by
    refine integral_congr fun u hu ↦ ?_
    dsimp [gExt]
    rw [hclamp_eq u hu]
  rw [hF0, hF1] at hconst
  linarith

/-- Total passage-time identity `\label{tphi1}` across `n` monotone graph segments:
`t_{n} - t_{0} = ∑ i : Fin n, ∫ u in x_i..x_{i+1}, (f u (v_i u))⁻¹`. -/
theorem passageTime_eq_sum_integral {n : ℕ} {f g : ℝ → ℝ → ℝ} {φ : ℝ → ℝ × ℝ}
    {t : Fin (n + 1) → ℝ} {v : Fin n → ℝ → ℝ}
    (ht_mono : Monotone t) (hφ : IsSolOn f g (Icc (t 0) (t (Fin.last n))) φ)
    (hgraph : ∀ i : Fin n, ∀ s ∈ Icc (t i.castSucc) (t i.succ), (φ s).2 = v i (φ s).1)
    (hmono : ∀ i : Fin n, MonotoneOn (fun s ↦ (φ s).1) (Icc (t i.castSucc) (t i.succ)) ∨
      AntitoneOn (fun s ↦ (φ s).1) (Icc (t i.castSucc) (t i.succ)))
    (hcont : ∀ i : Fin n,
      ContinuousOn (fun u ↦ f u (v i u)) (uIcc (φ (t i.castSucc)).1 (φ (t i.succ)).1))
    (hne : ∀ i : Fin n,
      ∀ u ∈ uIcc (φ (t i.castSucc)).1 (φ (t i.succ)).1, f u (v i u) ≠ 0) :
    t (Fin.last n) - t 0 =
      ∑ i : Fin n, ∫ u in (φ (t i.castSucc)).1..(φ (t i.succ)).1, (f u (v i u))⁻¹ := by
  have hseg : ∀ i : Fin n,
      (∫ u in (φ (t i.castSucc)).1..(φ (t i.succ)).1, (f u (v i u))⁻¹) =
        t i.succ - t i.castSucc := fun i ↦ by
    have hab : t i.castSucc ≤ t i.succ := ht_mono (Fin.castSucc_le_succ i)
    have hsub : Icc (t i.castSucc) (t i.succ) ⊆ Icc (t 0) (t (Fin.last n)) :=
      Icc_subset_Icc (ht_mono (Fin.zero_le _)) (ht_mono (Fin.le_last _))
    exact segment_passageTime_eq_integral hab (hφ.mono hsub) (hgraph i) (hmono i)
      (hcont i) (hne i)
  simp_rw [hseg]
  exact (sum_fin_succ_sub t).symm

/-- Lower bound on passage time across `n` segments from an upper isocline speed bound
`|f(φ(s))| ≤ c_φ^i`:
`∑ i : Fin n, |(φ (t i.succ)).1 - (φ (t i.castSucc)).1| / c_φ i ≤ t_n - t_0`. -/
theorem sum_div_le_of_norm_f_le {n : ℕ} {f g : ℝ → ℝ → ℝ} {φ : ℝ → ℝ × ℝ}
    {t : Fin (n + 1) → ℝ} {c : Fin n → ℝ}
    (ht_mono : Monotone t) (hφ : IsSolOn f g (Icc (t 0) (t (Fin.last n))) φ)
    (hc_pos : ∀ i : Fin n, 0 < c i)
    (hbound : ∀ i : Fin n, ∀ s ∈ Icc (t i.castSucc) (t i.succ), |f (φ s).1 (φ s).2| ≤ c i) :
    ∑ i : Fin n, |(φ (t i.succ)).1 - (φ (t i.castSucc)).1| / c i ≤ t (Fin.last n) - t 0 := by
  have hseg : ∀ i : Fin n,
      |(φ (t i.succ)).1 - (φ (t i.castSucc)).1| / c i ≤ t i.succ - t i.castSucc := by
    intro i
    have hab : t i.castSucc ≤ t i.succ := ht_mono (Fin.castSucc_le_succ i)
    have hsub : Icc (t i.castSucc) (t i.succ) ⊆ Icc (t 0) (t (Fin.last n)) :=
      Icc_subset_Icc (ht_mono (Fin.zero_le _)) (ht_mono (Fin.le_last _))
    have hdiff : |(φ (t i.succ)).1 - (φ (t i.castSucc)).1| ≤ c i * (t i.succ - t i.castSucc) := by
      have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun s ↦ (φ s).1) (f' := fun s ↦ f (φ s).1 (φ s).2) (C := c i)
        (fun s hs ↦ (hφ.mono hsub).hasDerivWithinAt_fst hs)
        (fun s hs ↦ hbound i s hs) (convex_Icc _ _) ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)] at hmv
      exact hmv
    exact (div_le_iff₀ (hc_pos i)).mpr (by linarith)
  calc ∑ i : Fin n, |(φ (t i.succ)).1 - (φ (t i.castSucc)).1| / c i
      ≤ ∑ i : Fin n, (t i.succ - t i.castSucc) := Finset.sum_le_sum fun i _ ↦ hseg i
    _ = t (Fin.last n) - t 0 := sum_fin_succ_sub t

/-- Upper bound on passage time across `n` segments from a lower isocline speed bound
`c_ψ^i ≤ |f(ψ(s))|` on constant-sign segments:
`t_n - t_0 ≤ ∑ i : Fin n, |(ψ (t i.succ)).1 - (ψ (t i.castSucc)).1| / c_ψ i`. -/
theorem le_sum_div_of_norm_f_ge {n : ℕ} {f g : ℝ → ℝ → ℝ} {ψ : ℝ → ℝ × ℝ}
    {t : Fin (n + 1) → ℝ} {c : Fin n → ℝ}
    (ht_mono : Monotone t) (hψ : IsSolOn f g (Icc (t 0) (t (Fin.last n))) ψ)
    (hc_pos : ∀ i : Fin n, 0 < c i)
    (hsign : ∀ i : Fin n,
      (∀ s ∈ Icc (t i.castSucc) (t i.succ), c i ≤ f (ψ s).1 (ψ s).2) ∨
      (∀ s ∈ Icc (t i.castSucc) (t i.succ), f (ψ s).1 (ψ s).2 ≤ -c i)) :
    t (Fin.last n) - t 0 ≤ ∑ i : Fin n, |(ψ (t i.succ)).1 - (ψ (t i.castSucc)).1| / c i := by
  have hseg : ∀ i : Fin n,
      t i.succ - t i.castSucc ≤ |(ψ (t i.succ)).1 - (ψ (t i.castSucc)).1| / c i := by
    intro i
    have hab : t i.castSucc ≤ t i.succ := ht_mono (Fin.castSucc_le_succ i)
    have hsub : Icc (t i.castSucc) (t i.succ) ⊆ Icc (t 0) (t (Fin.last n)) :=
      Icc_subset_Icc (ht_mono (Fin.zero_le _)) (ht_mono (Fin.le_last _))
    rw [le_div_iff₀ (hc_pos i)]
    rcases hsign i with hpos | hneg
    · have hmono : MonotoneOn (fun s ↦ (ψ s).1 - c i * s) (Icc (t i.castSucc) (t i.succ)) := by
        refine monotoneOn_of_deriv_nonneg (f := fun s ↦ (ψ s).1 - c i * s) (convex_Icc _ _)
          ((hψ.mono hsub).continuousOn_fst.sub (continuousOn_const.mul continuousOn_id))
          (fun s hs ↦ ((hψ.mono hsub).hasDerivWithinAt_fst (interior_subset hs) |>.sub
            ((hasDerivWithinAt_id s _).const_mul (c i))).differentiableWithinAt.mono
              interior_subset)
          fun s hs ↦ ?_
        have hd1 := ((hψ.mono hsub).hasDerivWithinAt_fst (interior_subset hs)).mono interior_subset
        have hd2 : HasDerivWithinAt (fun r : ℝ ↦ c i * r) (c i)
            (interior (Icc (t i.castSucc) (t i.succ))) s := by
          simpa using (hasDerivWithinAt_id s _).const_mul (c i)
        have hd := (hd1.sub hd2).hasDerivAt (isOpen_interior.mem_nhds hs)
        have hdv : deriv (fun r ↦ (ψ r).1 - c i * r) s = f (ψ s).1 (ψ s).2 - c i := hd.deriv
        rw [hdv]
        linarith [hpos s (interior_subset hs)]
      have hdiff := hmono ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
      have habs : (t i.succ - t i.castSucc) * c i ≤ (ψ (t i.succ)).1 - (ψ (t i.castSucc)).1 := by
        linarith
      exact habs.trans (le_abs_self _)
    · have hanti : AntitoneOn (fun s ↦ (ψ s).1 + c i * s) (Icc (t i.castSucc) (t i.succ)) := by
        refine antitoneOn_of_deriv_nonpos (f := fun s ↦ (ψ s).1 + c i * s) (convex_Icc _ _)
          ((hψ.mono hsub).continuousOn_fst.add (continuousOn_const.mul continuousOn_id))
          (fun s hs ↦ ((hψ.mono hsub).hasDerivWithinAt_fst (interior_subset hs) |>.add
            ((hasDerivWithinAt_id s _).const_mul (c i))).differentiableWithinAt.mono
              interior_subset)
          fun s hs ↦ ?_
        have hd1 := ((hψ.mono hsub).hasDerivWithinAt_fst (interior_subset hs)).mono interior_subset
        have hd2 : HasDerivWithinAt (fun r : ℝ ↦ c i * r) (c i)
            (interior (Icc (t i.castSucc) (t i.succ))) s := by
          simpa using (hasDerivWithinAt_id s _).const_mul (c i)
        have hd := (hd1.add hd2).hasDerivAt (isOpen_interior.mem_nhds hs)
        have hdv : deriv (fun r ↦ (ψ r).1 + c i * r) s = f (ψ s).1 (ψ s).2 + c i := hd.deriv
        rw [hdv]
        linarith [hneg s (interior_subset hs)]
      have hdiff := hanti ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
      have habs :
          (t i.succ - t i.castSucc) * c i ≤ -((ψ (t i.succ)).1 - (ψ (t i.castSucc)).1) := by
        linarith
      exact habs.trans (neg_le_abs _)
  calc t (Fin.last n) - t 0
      = ∑ i : Fin n, (t i.succ - t i.castSucc) := (sum_fin_succ_sub t).symm
    _ ≤ ∑ i : Fin n, |(ψ (t i.succ)).1 - (ψ (t i.castSucc)).1| / c i :=
          Finset.sum_le_sum fun i _ ↦ hseg i

/-- **Section 3.3 Isocline Time-Estimate Criterion (Equation (3.6), `\label{timecond}`)**: if `ψ`
reaches `x_f` at time `t_ψ > 0` in at most `∑ i, |x_ψ^{i+1} - x_ψ^i| / c_ψ^i`, `φ` takes at least
`∑ i, |x_φ^{i+1} - x_φ^i| / c_φ^i` to first reach `x_f` at `t_φ` (with `φ₁(t) > x_f` on `[0, t_φ)`),
and Equation (3.6) holds (`∑ |Δx_ψ|/c_ψ < ∑ |Δx_φ|/c_φ`), then `t_ψ < t_φ` and
`ExhibitsTolerance φ ψ`. -/
theorem exhibitsTolerance_of_isocline_timeCond {n m : ℕ} {f g : ℝ → ℝ → ℝ}
    {φ ψ : ℝ → ℝ × ℝ} {t_φ : Fin (n + 1) → ℝ} {t_ψ : Fin (m + 1) → ℝ}
    {c_φ : Fin n → ℝ} {c_ψ : Fin m → ℝ} {x_f : ℝ}
    (hφ : IsForwardSol f g φ) (hψ : IsForwardSol f g ψ)
    (htφ0 : t_φ 0 = 0) (htψ0 : t_ψ 0 = 0)
    (htφ_mono : Monotone t_φ) (htψ_mono : Monotone t_ψ)
    (htψ_pos : 0 < t_ψ (Fin.last m))
    (hcφ_pos : ∀ i : Fin n, 0 < c_φ i) (hcψ_pos : ∀ i : Fin m, 0 < c_ψ i)
    (hφ_bound : ∀ i : Fin n, ∀ s ∈ Icc (t_φ i.castSucc) (t_φ i.succ), |f (φ s).1 (φ s).2| ≤ c_φ i)
    (hψ_sign : ∀ i : Fin m,
      (∀ s ∈ Icc (t_ψ i.castSucc) (t_ψ i.succ), c_ψ i ≤ f (ψ s).1 (ψ s).2) ∨
      (∀ s ∈ Icc (t_ψ i.castSucc) (t_ψ i.succ), f (ψ s).1 (ψ s).2 ≤ -c_ψ i))
    (hψ_end : (ψ (t_ψ (Fin.last m))).1 = x_f)
    (hφ_before : ∀ t ∈ Ico (0 : ℝ) (t_φ (Fin.last n)), x_f < (φ t).1)
    (htimecond :
      (∑ i : Fin m, |(ψ (t_ψ i.succ)).1 - (ψ (t_ψ i.castSucc)).1| / c_ψ i) <
        ∑ i : Fin n, |(φ (t_φ i.succ)).1 - (φ (t_φ i.castSucc)).1| / c_φ i) :
    ExhibitsTolerance φ ψ := by
  have hsub_φ : Icc (t_φ 0) (t_φ (Fin.last n)) ⊆ Ici 0 := by
    rw [htφ0]; exact Icc_subset_Ici_self
  have hsub_ψ : Icc (t_ψ 0) (t_ψ (Fin.last m)) ⊆ Ici 0 := by
    rw [htψ0]; exact Icc_subset_Ici_self
  have h_lb := sum_div_le_of_norm_f_le htφ_mono (hφ.mono hsub_φ) hcφ_pos hφ_bound
  have h_ub := le_sum_div_of_norm_f_ge htψ_mono (hψ.mono hsub_ψ) hcψ_pos hψ_sign
  rw [htφ0, sub_zero] at h_lb
  rw [htψ0, sub_zero] at h_ub
  have ht_lt : t_ψ (Fin.last m) < t_φ (Fin.last n) :=
    h_ub.trans_lt (htimecond.trans_le h_lb)
  rw [exhibitsTolerance_iff]
  refine ⟨t_ψ (Fin.last m), htψ_pos, ?_⟩
  rw [hψ_end]
  exact hφ_before (t_ψ (Fin.last m)) ⟨htψ_pos.le, ht_lt⟩

/-- Expanded threshold `\hat{x}_M` (`\label{regionexpand}`, line 529) for an excitable reference
trajectory:
`\hat{x}_M = x_M + \frac{C_\psi - C_f}{C_f}(x_M - x_f) + \frac{C_\psi}{C_r}(x_M - x_r)`. -/
noncomputable def xHatM (x_r x_M x_f C_r C_f C_ψ : ℝ) : ℝ :=
  x_M + ((C_ψ - C_f) / C_f) * (x_M - x_f) + (C_ψ / C_r) * (x_M - x_r)

/-- Explicit defining formula for `xHatM`. -/
theorem xHatM_def (x_r x_M x_f C_r C_f C_ψ : ℝ) :
    xHatM x_r x_M x_f C_r C_f C_ψ =
      x_M + ((C_ψ - C_f) / C_f) * (x_M - x_f) + (C_ψ / C_r) * (x_M - x_r) := by rfl

/-- Equivalence between the two-segment time-interval inequality (Equation (3.7)) and the
threshold bound `x_p < \hat{x}_M` (Equation (3.8)) when `x_p > x_f`, `x_M > x_r`,
`x_M > x_f`, and `C_r, C_f, C_ψ > 0`. -/
theorem timeregion_iff_regionexpand {x_r x_M x_f x_p C_r C_f C_ψ : ℝ}
    (hxp : x_f < x_p) (hxMr : x_r < x_M) (hxMf : x_f < x_M)
    (hCr : 0 < C_r) (hCf : 0 < C_f) (hCψ : 0 < C_ψ) :
    |x_f - x_p| / C_ψ < |x_M - x_r| / C_r + |x_f - x_M| / C_f ↔
      x_p < xHatM x_r x_M x_f C_r C_f C_ψ := by
  rw [abs_of_neg (sub_neg.mpr hxp), abs_of_pos (sub_pos.mpr hxMr),
    abs_of_neg (sub_neg.mpr hxMf), div_lt_iff₀ hCψ]
  have heq :
      xHatM x_r x_M x_f C_r C_f C_ψ - x_f =
        ((x_M - x_r) / C_r + -(x_f - x_M) / C_f) * C_ψ := by
    dsimp [xHatM]
    field_simp [hCr.ne', hCf.ne']
    ring
  constructor
  · intro hlt
    have h1 : x_p - x_f < xHatM x_r x_M x_f C_r C_f C_ψ - x_f := by linarith
    linarith
  · intro hlt
    have h1 : x_p - x_f < xHatM x_r x_M x_f C_r C_f C_ψ - x_f := by linarith
    linarith

/-- Whenever `C_ψ > C_f > 0`, `C_r > 0`, `x_M > x_r`, and `x_M > x_f`, the expanded threshold
`\hat{x}_M` strictly exceeds `x_M` (line 532). -/
theorem xM_lt_xHatM {x_r x_M x_f C_r C_f C_ψ : ℝ}
    (hxMr : x_r < x_M) (hxMf : x_f < x_M) (hCr : 0 < C_r) (hCf : 0 < C_f) (hC : C_f < C_ψ) :
    x_M < xHatM x_r x_M x_f C_r C_f C_ψ := by
  rw [xHatM_def]
  have h1 : 0 < ((C_ψ - C_f) / C_f) * (x_M - x_f) :=
    mul_pos (div_pos (sub_pos.mpr hC) hCf) (sub_pos.mpr hxMf)
  have h2 : 0 < (C_ψ / C_r) * (x_M - x_r) :=
    mul_pos (div_pos (hCf.trans hC) hCr) (sub_pos.mpr hxMr)
  linarith

/-- **Section 3.3 Two-Segment Excitable Expansion (Equations (3.7)–(3.8))**:
if `φ` passes from `x_r = φ₁(0)` to `x_M = φ₁(t_M)` with `|f(φ)| ≤ C_r` and from `x_M` to
`x_f = φ₁(t_f)` with `|f(φ)| ≤ C_f` (with `φ₁(t) > x_f` on `[0, t_f)`), while `ψ` passes from
`x_p = ψ₁(0) > x_f` to `x_f = ψ₁(t_ψ)` (`t_ψ > 0`) with `f(ψ) ≤ -C_ψ < 0`, and
`x_p < xHatM x_r x_M x_f C_r C_f C_ψ`, then `ExhibitsTolerance φ ψ`. -/
theorem exhibitsTolerance_of_excitable_timeEstimate {f g : ℝ → ℝ → ℝ} {φ ψ : ℝ → ℝ × ℝ}
    {t_M t_f t_ψ C_r C_f C_ψ : ℝ}
    (hφ : IsForwardSol f g φ) (hψ : IsForwardSol f g ψ)
    (htM : 0 ≤ t_M) (htMf : t_M ≤ t_f) (htψ : 0 < t_ψ)
    (hxMr : (φ 0).1 < (φ t_M).1) (hxMf : (φ t_f).1 < (φ t_M).1)
    (hxp : (φ t_f).1 < (ψ 0).1)
    (hCr : 0 < C_r) (hCf : 0 < C_f) (hCψ : 0 < C_ψ)
    (hφ_seg1 : ∀ s ∈ Icc 0 t_M, |f (φ s).1 (φ s).2| ≤ C_r)
    (hφ_seg2 : ∀ s ∈ Icc t_M t_f, |f (φ s).1 (φ s).2| ≤ C_f)
    (hψ_seg : ∀ s ∈ Icc 0 t_ψ, f (ψ s).1 (ψ s).2 ≤ -C_ψ)
    (hψ_end : (ψ t_ψ).1 = (φ t_f).1)
    (hφ_before : ∀ t ∈ Ico (0 : ℝ) t_f, (φ t_f).1 < (φ t).1)
    (h_expand : (ψ 0).1 < xHatM (φ 0).1 (φ t_M).1 (φ t_f).1 C_r C_f C_ψ) :
    ExhibitsTolerance φ ψ := by
  let tφ : Fin 3 → ℝ := ![0, t_M, t_f]
  let tψ : Fin 2 → ℝ := ![0, t_ψ]
  let cφ : Fin 2 → ℝ := ![C_r, C_f]
  let cψ : Fin 1 → ℝ := ![C_ψ]
  have htφ_mono : Monotone tφ := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [tφ]
    linarith
  have htψ_mono : Monotone tψ := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact le_rfl
    · exact htψ.le
    · exact absurd hij (by decide)
    · exact le_rfl
  have htc :
      (∑ i : Fin 1, |(ψ (tψ i.succ)).1 - (ψ (tψ i.castSucc)).1| / cψ i) <
        ∑ i : Fin 2, |(φ (tφ i.succ)).1 - (φ (tφ i.castSucc)).1| / cφ i := by
    simp only [Fin.sum_univ_one, Fin.sum_univ_two, tψ, tφ, cψ, cφ, Fin.castSucc_zero,
      Fin.castSucc_one]
    change |(ψ t_ψ).1 - (ψ 0).1| / C_ψ <
      |(φ t_M).1 - (φ 0).1| / C_r + |(φ t_f).1 - (φ t_M).1| / C_f
    rw [hψ_end]
    exact (timeregion_iff_regionexpand hxp hxMr hxMf hCr hCf hCψ).mpr h_expand
  refine exhibitsTolerance_of_isocline_timeCond hφ hψ rfl rfl htφ_mono htψ_mono htψ
    (fun i ↦ by fin_cases i <;> simp [cφ, hCr, hCf])
    (fun i ↦ by fin_cases i; simp [cψ, hCψ])
    (fun i s hs ↦ by
      fin_cases i
      · exact hφ_seg1 s hs
      · exact hφ_seg2 s hs)
    (fun i ↦ Or.inr fun s hs ↦ by fin_cases i; exact hψ_seg s hs)
    hψ_end hφ_before htc

end TimeIntervalEstimates

end Papers.arxiv_0804_0248
