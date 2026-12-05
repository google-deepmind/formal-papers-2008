module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: N. A. Aliev, A. M. Aliev, "Investigation of
   solutions of boundary value problems for a composite type equation with non-local boundary
   conditions", arXiv:0807.1697 (v1), https://arxiv.org/abs/0807.1697. Original paper copyright
   (c) 2008 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.KelloggWarschawski.Basic
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import TauCeti.Analysis.Green.Cell

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Problem Statement and Domain Geometry for `arXiv:0807.1697v1`

Canonical definitions for the second-order composite-type boundary value problem on a planar
`x₂`-convex Lyapunov domain `D ⊂ ℂ`:

* PDE operator `(1)`: `ℓ u := ∂_{x₂}² u + i ∂_{x₁} ∂_{x₂} u` on `D`.
* Non-local boundary conditions `(2)`: `ℓ_k u(x₁) := ∂_{x₂} u(x₁, γ_k(x₁)) + α_k u(x₁, γ_k(x₁))`
  for `x₁ ∈ [a₁, b₁]` (`k = 1, 2`).
* Unsolved inverse problems §§1–2 (Tikhonov–Lavrent'ev and Stephan).
* Non-degenerate intended-domain instantiation on the open unit disc `Metric.ball 0 1` together
  with non-trivial solutions `u(x₁, x₂) = x₂` and `u(x₁, x₂) = (x₁ - i x₂)²`.

## Main declarations

* `Papers.«arxiv-0807.1697».VerticalConvexDomain`,
  `Papers.«arxiv-0807.1697».IsLyapunovVerticalDomain`
* `Papers.«arxiv-0807.1697».derivX1`, `Papers.«arxiv-0807.1697».derivX2`,
  `Papers.«arxiv-0807.1697».compositeOp`, `Papers.«arxiv-0807.1697».IsCompositeSolution`
* `Papers.«arxiv-0807.1697».lowerBoundaryOp`, `Papers.«arxiv-0807.1697».upperBoundaryOp`,
  `Papers.«arxiv-0807.1697».SatisfiesBVP`
* `Papers.«arxiv-0807.1697».TikhonovLavrentievInverseProblem`,
  `Papers.«arxiv-0807.1697».StephanInverseProblem`
* `Papers.«arxiv-0807.1697».unitDiscDomain`

## Source correspondence

* `arXiv:0807.1697v1`, Problem statement (equations `(1)`, `(2)`) and Unsolved problems §§1–2.

## Formalization notes

See `Papers/arxiv-0807.1697/README.md` (`## Formalization Notes`).
-/

@[expose] public section

noncomputable section

open Complex MeasureTheory Metric Set Topology
open scoped Real

namespace Papers.arxiv_0807_1697

/-! ### Vertical-convex Lyapunov domains -/

/-- A bounded planar domain `D ⊂ ℂ` convex in the vertical direction `x₂ = Im z`, bounded by two
continuous graphs `γ₁ ≤ γ₂` over `[a₁, b₁]` meeting at the endpoints `a₁, b₁` and differentiable
on `(a₁, b₁)` with integrable derivatives on `[a₁, b₁]`. -/
@[ext]
structure VerticalConvexDomain where
  /-- Left endpoint `a₁` of the horizontal projection interval `[a₁, b₁]`. -/
  a₁ : ℝ
  /-- Right endpoint `b₁` of the horizontal projection interval `[a₁, b₁]`. -/
  b₁ : ℝ
  /-- Lower boundary graph `γ₁ : ℝ → ℝ` over `[a₁, b₁]`. -/
  γ₁ : ℝ → ℝ
  /-- Upper boundary graph `γ₂ : ℝ → ℝ` over `[a₁, b₁]`. -/
  γ₂ : ℝ → ℝ
  hab : a₁ < b₁
  continuous_lower : ContinuousOn γ₁ (Set.Icc a₁ b₁)
  continuous_upper : ContinuousOn γ₂ (Set.Icc a₁ b₁)
  lower_eq_upper_left : γ₁ a₁ = γ₂ a₁
  lower_eq_upper_right : γ₁ b₁ = γ₂ b₁
  lower_lt_upper : ∀ x ∈ Set.Ioo a₁ b₁, γ₁ x < γ₂ x
  differentiable_lower : ∀ x ∈ Set.Ioo a₁ b₁, DifferentiableAt ℝ γ₁ x
  differentiable_upper : ∀ x ∈ Set.Ioo a₁ b₁, DifferentiableAt ℝ γ₂ x
  integrable_deriv_lower : MeasureTheory.IntegrableOn (deriv γ₁) (Set.Icc a₁ b₁)
  integrable_deriv_upper : MeasureTheory.IntegrableOn (deriv γ₂) (Set.Icc a₁ b₁)

namespace VerticalConvexDomain

/-- The closed region `D̄ = verticalRegion a₁ b₁ γ₁ γ₂ ⊂ ℂ`. -/
def region (D : VerticalConvexDomain) : Set ℂ :=
  TauCeti.Green.verticalRegion D.a₁ D.b₁ D.γ₁ D.γ₂

/-- Definitional formula for `VerticalConvexDomain.region`. -/
theorem region_def (D : VerticalConvexDomain) :
    D.region = TauCeti.Green.verticalRegion D.a₁ D.b₁ D.γ₁ D.γ₂ := rfl

/-- The open interior domain `D = interior (verticalRegion a₁ b₁ γ₁ γ₂) ⊂ ℂ`. -/
def interiorRegion (D : VerticalConvexDomain) : Set ℂ :=
  interior D.region

/-- Definitional formula for `VerticalConvexDomain.interiorRegion`. -/
theorem interiorRegion_def (D : VerticalConvexDomain) :
    D.interiorRegion = interior D.region := rfl

/-- Lower boundary point `x₁ ↦ ⟨x₁, γ₁ x₁⟩` on `ℂ`. -/
def lowerGraph (D : VerticalConvexDomain) (x₁ : ℝ) : ℂ := ⟨x₁, D.γ₁ x₁⟩

/-- Upper boundary point `x₁ ↦ ⟨x₁, γ₂ x₁⟩` on `ℂ`. -/
def upperGraph (D : VerticalConvexDomain) (x₁ : ℝ) : ℂ := ⟨x₁, D.γ₂ x₁⟩

@[simp, grind =]
theorem lowerGraph_apply (D : VerticalConvexDomain) (x₁ : ℝ) :
    D.lowerGraph x₁ = ⟨x₁, D.γ₁ x₁⟩ := rfl

@[simp, grind =]
theorem upperGraph_apply (D : VerticalConvexDomain) (x₁ : ℝ) :
    D.upperGraph x₁ = ⟨x₁, D.γ₂ x₁⟩ := rfl

theorem lower_le_upper (D : VerticalConvexDomain) {x : ℝ} (hx : x ∈ Set.Icc D.a₁ D.b₁) :
    D.γ₁ x ≤ D.γ₂ x := by
  rcases eq_or_lt_of_le hx.1 with rfl | hlt1
  · exact D.lower_eq_upper_left.le
  rcases eq_or_lt_of_le hx.2 with rfl | hlt2
  · exact D.lower_eq_upper_right.le
  exact (D.lower_lt_upper x ⟨hlt1, hlt2⟩).le

theorem lowerGraph_mem_region (D : VerticalConvexDomain) {x : ℝ}
    (hx : x ∈ Set.Icc D.a₁ D.b₁) : D.lowerGraph x ∈ D.region := by
  rw [region_def, TauCeti.Green.mem_verticalRegion]
  exact ⟨hx, le_rfl, D.lower_le_upper hx⟩

theorem upperGraph_mem_region (D : VerticalConvexDomain) {x : ℝ}
    (hx : x ∈ Set.Icc D.a₁ D.b₁) : D.upperGraph x ∈ D.region := by
  rw [region_def, TauCeti.Green.mem_verticalRegion]
  exact ⟨hx, D.lower_le_upper hx, le_rfl⟩

theorem mem_interiorRegion_iff (D : VerticalConvexDomain) {z : ℂ} :
    z ∈ D.interiorRegion ↔ z.re ∈ Set.Ioo D.a₁ D.b₁ ∧
      z.im ∈ Set.Ioo (D.γ₁ z.re) (D.γ₂ z.re) := by
  constructor
  · intro hz
    have hmem' : z ∈ D.region := interior_subset hz
    have hmem := hmem'
    rw [region_def, TauCeti.Green.mem_verticalRegion] at hmem
    have hfront : z ∉ frontier D.region := fun hf ↦ hf.2 hz
    have ha : z.re ≠ D.a₁ := by
      intro heq
      apply hfront
      refine ⟨subset_closure hmem', ?_⟩
      intro hint
      obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hint)
      have hdist : (⟨D.a₁ - r / 2, z.im⟩ : ℂ) - z = ((-r / 2 : ℝ) : ℂ) := by
        apply Complex.ext <;> simp [heq]; ring
      have hpt : (⟨D.a₁ - r / 2, z.im⟩ : ℂ) ∈ D.region :=
        interior_subset (hball (by
          rw [Metric.mem_ball, dist_eq_norm, hdist, Complex.norm_real, Real.norm_eq_abs,
            abs_div, abs_neg, abs_of_pos hr, abs_of_pos two_pos]
          linarith))
      rw [region_def, TauCeti.Green.mem_verticalRegion] at hpt
      linarith [hpt.1.1]
    have hb : z.re ≠ D.b₁ := by
      intro heq
      apply hfront
      refine ⟨subset_closure hmem', ?_⟩
      intro hint
      obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hint)
      have hdist : (⟨D.b₁ + r / 2, z.im⟩ : ℂ) - z = ((r / 2 : ℝ) : ℂ) := by
        apply Complex.ext <;> simp [heq]
      have hpt : (⟨D.b₁ + r / 2, z.im⟩ : ℂ) ∈ D.region :=
        interior_subset (hball (by
          rw [Metric.mem_ball, dist_eq_norm, hdist, Complex.norm_real, Real.norm_eq_abs,
            abs_div, abs_of_pos hr, abs_of_pos two_pos]
          linarith))
      rw [region_def, TauCeti.Green.mem_verticalRegion] at hpt
      linarith [hpt.1.2]
    have hxoo : z.re ∈ Set.Ioo D.a₁ D.b₁ :=
      ⟨lt_of_le_of_ne hmem.1.1 (Ne.symm ha), lt_of_le_of_ne hmem.1.2 hb⟩
    have hL : z.im ≠ D.γ₁ z.re := by
      intro heq
      apply hfront
      refine ⟨subset_closure hmem', ?_⟩
      intro hint
      obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hint)
      have hdist : (⟨z.re, D.γ₁ z.re - r / 2⟩ : ℂ) - z = ((-r / 2 : ℝ) : ℂ) * Complex.I := by
        apply Complex.ext <;> simp [heq]; ring
      have hpt : (⟨z.re, D.γ₁ z.re - r / 2⟩ : ℂ) ∈ D.region :=
        interior_subset (hball (by
          rw [Metric.mem_ball, dist_eq_norm, hdist, norm_mul, Complex.norm_I, mul_one,
            Complex.norm_real, Real.norm_eq_abs, abs_div, abs_neg, abs_of_pos hr,
            abs_of_pos two_pos]
          linarith))
      rw [region_def, TauCeti.Green.mem_verticalRegion] at hpt
      linarith [hpt.2.1]
    have hU : z.im ≠ D.γ₂ z.re := by
      intro heq
      apply hfront
      refine ⟨subset_closure hmem', ?_⟩
      intro hint
      obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hint)
      have hdist : (⟨z.re, D.γ₂ z.re + r / 2⟩ : ℂ) - z = ((r / 2 : ℝ) : ℂ) * Complex.I := by
        apply Complex.ext <;> simp [heq]
      have hpt : (⟨z.re, D.γ₂ z.re + r / 2⟩ : ℂ) ∈ D.region :=
        interior_subset (hball (by
          rw [Metric.mem_ball, dist_eq_norm, hdist, norm_mul, Complex.norm_I, mul_one,
            Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hr, abs_of_pos two_pos]
          linarith))
      rw [region_def, TauCeti.Green.mem_verticalRegion] at hpt
      linarith [hpt.2.2]
    exact ⟨hxoo, lt_of_le_of_ne hmem.2.1 (Ne.symm hL), lt_of_le_of_ne hmem.2.2 hU⟩
  · rintro ⟨hx, hy⟩
    exact TauCeti.Green.mem_interior_verticalRegion D.continuous_lower D.continuous_upper hx hy

theorem isCompact_region (D : VerticalConvexDomain) : IsCompact D.region :=
  TauCeti.Green.isCompact_verticalRegion D.continuous_lower D.continuous_upper

theorem isClosed_region (D : VerticalConvexDomain) : IsClosed D.region :=
  TauCeti.Green.isClosed_verticalRegion D.continuous_lower D.continuous_upper

theorem isOpen_interiorRegion (D : VerticalConvexDomain) : IsOpen D.interiorRegion :=
  isOpen_interior

end VerticalConvexDomain

/-- A `VerticalConvexDomain` is a **Lyapunov vertical domain** of exponent `α ∈ (0, 1]` when its
interior is a `C^{1, α}`-smooth Jordan domain (`Complex.IsCkHolderJordanDomain 1 α`) and both
graph derivatives `deriv γ₁, deriv γ₂` are locally `α`-Hölder continuous on `(a₁, b₁)`. -/
def IsLyapunovVerticalDomain (D : VerticalConvexDomain) (α : ℝ) : Prop :=
  0 < α ∧ α ≤ 1 ∧
    Complex.IsCkHolderJordanDomain 1 α D.interiorRegion ∧
    ∀ c d : ℝ, D.a₁ < c → d < D.b₁ →
      ∃ C ≥ (0 : ℝ),
        (∀ x ∈ Set.Icc c d, ∀ y ∈ Set.Icc c d,
          |deriv D.γ₁ x - deriv D.γ₁ y| ≤ C * |x - y| ^ α) ∧
        (∀ x ∈ Set.Icc c d, ∀ y ∈ Set.Icc c d,
          |deriv D.γ₂ x - deriv D.γ₂ y| ≤ C * |x - y| ^ α)

/-- Definitional characterization of `IsLyapunovVerticalDomain`. -/
theorem isLyapunovVerticalDomain_def (D : VerticalConvexDomain) (α : ℝ) :
    IsLyapunovVerticalDomain D α ↔
      0 < α ∧ α ≤ 1 ∧
      Complex.IsCkHolderJordanDomain 1 α D.interiorRegion ∧
      ∀ c d : ℝ, D.a₁ < c → d < D.b₁ →
        ∃ C ≥ (0 : ℝ),
          (∀ x ∈ Set.Icc c d, ∀ y ∈ Set.Icc c d,
            |deriv D.γ₁ x - deriv D.γ₁ y| ≤ C * |x - y| ^ α) ∧
          (∀ x ∈ Set.Icc c d, ∀ y ∈ Set.Icc c d,
            |deriv D.γ₂ x - deriv D.γ₂ y| ≤ C * |x - y| ^ α) :=
  Iff.rfl

/-! ### Differential and boundary operators `(1)`–`(2)` -/

/-- Partial derivative `∂u / ∂x₁` in the horizontal real direction `1 : ℂ`. -/
def derivX1 (u : ℂ → ℂ) (z : ℂ) : ℂ := fderiv ℝ u z 1

/-- Partial derivative `∂u / ∂x₂` in the vertical real direction `Complex.I : ℂ`. -/
def derivX2 (u : ℂ → ℂ) (z : ℂ) : ℂ := fderiv ℝ u z Complex.I

@[simp, grind =]
theorem derivX1_apply (u : ℂ → ℂ) (z : ℂ) : derivX1 u z = fderiv ℝ u z 1 := rfl

@[simp, grind =]
theorem derivX2_apply (u : ℂ → ℂ) (z : ℂ) : derivX2 u z = fderiv ℝ u z Complex.I := rfl

/-- Second-order composite-type differential operator `(1)`:
`ℓ u = ∂²u / ∂x₂² + i ∂²u / (∂x₁ ∂x₂)`. -/
def compositeOp (u : ℂ → ℂ) (z : ℂ) : ℂ :=
  derivX2 (derivX2 u) z + Complex.I * derivX1 (derivX2 u) z

/-- Definitional formula for `compositeOp`. -/
theorem compositeOp_def (u : ℂ → ℂ) (z : ℂ) :
    compositeOp u z = derivX2 (derivX2 u) z + Complex.I * derivX1 (derivX2 u) z := rfl

/-- Regularity and PDE condition for a classical solution `u : ℂ → ℂ` of `(1)` on `D`:
`u` is `C²` on `D.interiorRegion`, `u` and its first partial derivatives `derivX1 u, derivX2 u` are
continuous on the closed region `D.region`, and `ℓ u = 0` on `D.interiorRegion`. -/
def IsCompositeSolution (D : VerticalConvexDomain) (u : ℂ → ℂ) : Prop :=
  ContDiffOn ℝ 2 u D.interiorRegion ∧
    ContinuousOn u D.region ∧
    ContinuousOn (derivX1 u) D.region ∧
    ContinuousOn (derivX2 u) D.region ∧
    ∀ z ∈ D.interiorRegion, compositeOp u z = 0

/-- Definitional characterization of `IsCompositeSolution`. -/
theorem isCompositeSolution_def (D : VerticalConvexDomain) (u : ℂ → ℂ) :
    IsCompositeSolution D u ↔
      ContDiffOn ℝ 2 u D.interiorRegion ∧
      ContinuousOn u D.region ∧
      ContinuousOn (derivX1 u) D.region ∧
      ContinuousOn (derivX2 u) D.region ∧
      ∀ z ∈ D.interiorRegion, compositeOp u z = 0 :=
  Iff.rfl

/-- Lower boundary operator `(2)` (`k = 1`):
`ℓ₁ u(x₁) = (∂u/∂x₂)(x₁, γ₁(x₁)) + α₁ u(x₁, γ₁(x₁))`. -/
def lowerBoundaryOp (D : VerticalConvexDomain) (α₁ : ℂ) (u : ℂ → ℂ) (x₁ : ℝ) : ℂ :=
  derivX2 u (D.lowerGraph x₁) + α₁ * u (D.lowerGraph x₁)

/-- Upper boundary operator `(2)` (`k = 2`):
`ℓ₂ u(x₁) = (∂u/∂x₂)(x₁, γ₂(x₁)) + α₂ u(x₁, γ₂(x₁))`. -/
def upperBoundaryOp (D : VerticalConvexDomain) (α₂ : ℂ) (u : ℂ → ℂ) (x₁ : ℝ) : ℂ :=
  derivX2 u (D.upperGraph x₁) + α₂ * u (D.upperGraph x₁)

@[simp, grind =]
theorem lowerBoundaryOp_apply (D : VerticalConvexDomain) (α₁ : ℂ) (u : ℂ → ℂ) (x₁ : ℝ) :
    lowerBoundaryOp D α₁ u x₁ = derivX2 u (D.lowerGraph x₁) + α₁ * u (D.lowerGraph x₁) := rfl

@[simp, grind =]
theorem upperBoundaryOp_apply (D : VerticalConvexDomain) (α₂ : ℂ) (u : ℂ → ℂ) (x₁ : ℝ) :
    upperBoundaryOp D α₂ u x₁ = derivX2 u (D.upperGraph x₁) + α₂ * u (D.upperGraph x₁) := rfl

/-- Boundary value problem `(1)`–`(2)`: `u` solves `(1)` on `D` and satisfies `ℓ₁ u = φ₁` and
`ℓ₂ u = φ₂` on `[a₁, b₁]`. -/
def SatisfiesBVP (D : VerticalConvexDomain) (α₁ α₂ : ℂ) (φ₁ φ₂ : ℝ → ℂ)
    (u : ℂ → ℂ) : Prop :=
  IsCompositeSolution D u ∧
    (∀ x₁ ∈ Set.Icc D.a₁ D.b₁, lowerBoundaryOp D α₁ u x₁ = φ₁ x₁) ∧
    (∀ x₁ ∈ Set.Icc D.a₁ D.b₁, upperBoundaryOp D α₂ u x₁ = φ₂ x₁)

/-- Definitional characterization of `SatisfiesBVP`. -/
theorem satisfiesBVP_def (D : VerticalConvexDomain) (α₁ α₂ : ℂ) (φ₁ φ₂ : ℝ → ℂ)
    (u : ℂ → ℂ) :
    SatisfiesBVP D α₁ α₂ φ₁ φ₂ u ↔
      IsCompositeSolution D u ∧
      (∀ x₁ ∈ Set.Icc D.a₁ D.b₁, lowerBoundaryOp D α₁ u x₁ = φ₁ x₁) ∧
      (∀ x₁ ∈ Set.Icc D.a₁ D.b₁, upperBoundaryOp D α₂ u x₁ = φ₂ x₁) :=
  Iff.rfl

/-! ### Unsolved inverse problems §§1–2 -/

/-- **Unsolved problem §1 (Tikhonov–Lavrent'ev inverse problem)**: given domain `D`, constants
`α₁, α₂`, boundary datum `φ₁`, variable coefficients `β₁, β₃, β₄`, and complementary datum `φ₃`,
find `(u, φ₂, β₂)` solving `(1)`–`(2)` together with the complementary non-local boundary relation
`β₁ ∂_{x₂} u|_{γ₁} + β₂ ∂_{x₂} u|_{γ₂} + β₃ u|_{γ₁} + β₄ u|_{γ₂} = φ₃` on `[a₁, b₁]`
with `φ₂ = β₂`. -/
def TikhonovLavrentievInverseProblem (D : VerticalConvexDomain) (α₁ α₂ : ℂ)
    (φ₁ β₁ β₃ β₄ φ₃ : ℝ → ℂ) (u : ℂ → ℂ) (φ₂ β₂ : ℝ → ℂ) : Prop :=
  SatisfiesBVP D α₁ α₂ φ₁ φ₂ u ∧
    (∀ x₁ ∈ Set.Icc D.a₁ D.b₁, φ₂ x₁ = β₂ x₁) ∧
    ∀ x₁ ∈ Set.Icc D.a₁ D.b₁,
      β₁ x₁ * derivX2 u (D.lowerGraph x₁) + β₂ x₁ * derivX2 u (D.upperGraph x₁) +
        β₃ x₁ * u (D.lowerGraph x₁) + β₄ x₁ * u (D.upperGraph x₁) = φ₃ x₁

/-- **Unsolved problem §2 (Stephan's inverse problem)**: given `a₁ < b₁`, lower boundary graph `γ₁`,
constants `α₁, α₂`, boundary data `φ₁, φ₂`, variable coefficients `β₁, β₂, β₃, β₄`, and `φ₃`, find
a `VerticalConvexDomain` `D` extending `(a₁, b₁, γ₁)` (with unknown upper graph `γ₂`) and a
solution `u` of `(1)`–`(2)` on `D` satisfying the complementary boundary relation on `[a₁, b₁]`. -/
def StephanInverseProblem (a₁ b₁ : ℝ) (γ₁ : ℝ → ℝ) (α₁ α₂ : ℂ)
    (φ₁ φ₂ β₁ β₂ β₃ β₄ φ₃ : ℝ → ℂ) (D : VerticalConvexDomain) (u : ℂ → ℂ) : Prop :=
  D.a₁ = a₁ ∧ D.b₁ = b₁ ∧ D.γ₁ = γ₁ ∧
    SatisfiesBVP D α₁ α₂ φ₁ φ₂ u ∧
    ∀ x₁ ∈ Set.Icc a₁ b₁,
      β₁ x₁ * derivX2 u (D.lowerGraph x₁) + β₂ x₁ * derivX2 u (D.upperGraph x₁) +
        β₃ x₁ * u (D.lowerGraph x₁) + β₄ x₁ * u (D.upperGraph x₁) = φ₃ x₁

/-! ### Unit-disc instantiation and non-vacuity witnesses -/

end Papers.arxiv_0807_1697

namespace Papers.arxiv_0807_1697

/-- Integrability of `x ↦ deriv (√(1 - x²))` on `[-1, 1]` (needed for `unitDiscDomain`). -/
theorem integrableOn_deriv_sqrt_one_sub_sq :
    MeasureTheory.IntegrableOn (deriv (fun t : ℝ ↦ Real.sqrt (1 - t ^ 2))) (Set.Icc (-1) 1) := by
  have hderiv_sqrt : ∀ x ∈ Set.Ioo (-1 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ Real.sqrt (1 - t ^ 2)) (-x / Real.sqrt (1 - x ^ 2)) x := by
    intro x hx
    have hpos : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2) (-2 * x) x := by
      refine ((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_id x).pow 2)).congr_deriv ?_
      simp [mul_comm]
    refine (h1.sqrt hpos.ne').congr_deriv ?_
    have hsq : Real.sqrt (1 - x ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    field_simp [hsq]
  have hf : ∀ t ∈ Set.Ioo (-1 : ℝ) 1,
      deriv (fun s : ℝ ↦ Real.sqrt (1 - s ^ 2)) t = -t / Real.sqrt (1 - t ^ 2) :=
    fun t ht ↦ (hderiv_sqrt t ht).deriv
  have hint_pos :
      MeasureTheory.IntegrableOn (fun t : ℝ ↦ t / Real.sqrt (1 - t ^ 2)) (Set.Icc (0 : ℝ) 1) := by
    have hm : AEStronglyMeasurable (fun t : ℝ ↦ t / Real.sqrt (1 - t ^ 2))
        (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
      (Measurable.aestronglyMeasurable (by fun_prop))
    have hsup : ∀ r ∈ Set.Ioo (0 : ℝ) 1,
        ∫⁻ t in Set.Ioc 0 r, ‖t / Real.sqrt (1 - t ^ 2)‖ₑ ≤ ENNReal.ofReal 1 := by
      intro r hr
      have hc : ContinuousOn (fun t : ℝ ↦ t / Real.sqrt (1 - t ^ 2)) (Set.Icc 0 r) := by
        refine continuousOn_id.div (ContinuousOn.sqrt (by fun_prop)) fun t ht ↦ ?_
        exact (Real.sqrt_pos.mpr (by nlinarith [ht.1, ht.2, hr.2])).ne'
      have hii : IntervalIntegrable (fun t : ℝ ↦ t / Real.sqrt (1 - t ^ 2)) volume 0 r :=
        hc.intervalIntegrable_of_Icc hr.1.le
      have hval : ∫ t in (0 : ℝ)..r, t / Real.sqrt (1 - t ^ 2) = 1 - Real.sqrt (1 - r ^ 2) := by
        have hd : ∀ t ∈ Set.uIcc (0 : ℝ) r,
            HasDerivAt (fun s : ℝ ↦ -Real.sqrt (1 - s ^ 2)) (t / Real.sqrt (1 - t ^ 2)) t := by
          intro t ht
          rw [Set.uIcc_of_le hr.1.le] at ht
          have hp : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2, hr.2]
          have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s ^ 2) (-2 * t) t := by
            refine ((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id t).pow 2)).congr_deriv ?_
            simp [mul_comm]
          refine (h1.sqrt hp.ne').neg.congr_deriv ?_
          have hsq : Real.sqrt (1 - t ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
          field_simp [hsq]
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hii]
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero,
          Real.sqrt_one]
        ring
      have hnn : ∀ t ∈ Set.Ioc 0 r, 0 ≤ t / Real.sqrt (1 - t ^ 2) := fun t ht ↦
        div_nonneg ht.1.le (Real.sqrt_nonneg _)
      have hle : ∫⁻ t in Set.Ioc 0 r, ‖t / Real.sqrt (1 - t ^ 2)‖ₑ =
          ENNReal.ofReal (∫ t in (0 : ℝ)..r, t / Real.sqrt (1 - t ^ 2)) := by
        rw [intervalIntegral.integral_of_le hr.1.le]
        rw [MeasureTheory.ofReal_integral_eq_lintegral_ofReal hii.1
          (MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioc hnn)]
        refine MeasureTheory.lintegral_congr_ae ?_
        filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with t ht
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hnn t ht)]
      rw [hle, hval]
      exact ENNReal.ofReal_le_ofReal (by linarith [Real.sqrt_nonneg (1 - r ^ 2)])
    have hmon : (∫⁻ t in Set.Ioo (0 : ℝ) 1, ‖t / Real.sqrt (1 - t ^ 2)‖ₑ) ≤
        ENNReal.ofReal 1 := by
      have hseq : (⨆ n : ℕ, ∫⁻ t in Set.Ioc (0 : ℝ) (1 - 1 / ((n : ℝ) + 2)),
          ‖t / Real.sqrt (1 - t ^ 2)‖ₑ) ≤ ENNReal.ofReal 1 := by
        refine iSup_le fun n ↦ hsup _ ⟨?_, ?_⟩
        · have hlt : (1 : ℝ) / ((n : ℝ) + 2) < 1 :=
            div_lt_one (by positivity) |>.mpr (by linarith)
          linarith
        · have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
          linarith
      have hunion : (⋃ n : ℕ, Set.Ioc (0 : ℝ) (1 - 1 / ((n : ℝ) + 2))) = Set.Ioo (0 : ℝ) 1 := by
        ext t
        simp only [Set.mem_iUnion, Set.mem_Ioc, Set.mem_Ioo]
        constructor
        · rintro ⟨n, ht0, htn⟩
          have : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
          exact ⟨ht0, by linarith⟩
        · rintro ⟨ht0, ht1⟩
          obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr ht1)
          refine ⟨n, ht0, ?_⟩
          have h1 : 1 / ((n : ℝ) + 2) ≤ 1 / ((n : ℝ) + 1) :=
            one_div_le_one_div_of_le (by positivity) (by linarith)
          linarith
      have hmono : Monotone fun n : ℕ ↦ Set.Ioc (0 : ℝ) (1 - 1 / ((n : ℝ) + 2)) := by
        intro m n hmn
        refine Set.Ioc_subset_Ioc_right ?_
        have hm' : (m : ℝ) + 2 ≤ (n : ℝ) + 2 := by exact_mod_cast Nat.add_le_add_right hmn 2
        have hpos : (0 : ℝ) < (m : ℝ) + 2 := by positivity
        linarith [one_div_le_one_div_of_le hpos hm']
      rw [← hunion, MeasureTheory.setLIntegral_iUnion_of_directed _ hmono.directed_le]
      exact hseq
    have hIoo : Set.Ioo (0 : ℝ) 1 =ᵐ[volume] Set.Icc (0 : ℝ) 1 := Ioo_ae_eq_Icc
    rw [MeasureTheory.IntegrableOn, MeasureTheory.Measure.restrict_congr_set hIoo.symm]
    refine ⟨hm.mono_measure (Measure.restrict_mono_set volume Ioo_subset_Icc_self), ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    exact lt_of_le_of_lt hmon ENNReal.ofReal_lt_top
  have hint_neg :
      MeasureTheory.IntegrableOn (fun t : ℝ ↦ t / Real.sqrt (1 - t ^ 2))
        (Set.Icc (-1 : ℝ) 0) := by
    have hsub : MeasureTheory.IntegrableOn (fun t : ℝ ↦ (-t) / Real.sqrt (1 - (-t) ^ 2))
        (Set.Icc (-1 : ℝ) 0) := by
      have hmap : MeasureTheory.MeasurePreserving (fun t : ℝ ↦ -t) volume volume :=
        Measure.measurePreserving_neg volume
      have himg : (fun t : ℝ ↦ -t) ⁻¹' Set.Icc (0 : ℝ) 1 = Set.Icc (-1 : ℝ) 0 := by
        ext t; simp only [Set.mem_preimage, Set.mem_Icc]
        constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
      have hint_comp :=
        (hmap.integrableOn_comp_preimage (Homeomorph.neg ℝ).measurableEmbedding).2 hint_pos
      rw [himg] at hint_comp
      exact hint_comp
    refine hsub.neg.congr_fun ?_ measurableSet_Icc
    intro t _
    simp [neg_div]
  have hint_all :
      MeasureTheory.IntegrableOn (fun t : ℝ ↦ -t / Real.sqrt (1 - t ^ 2))
        (Set.Icc (-1 : ℝ) 1) := by
    have hU : Set.Icc (-1 : ℝ) 1 = Set.Icc (-1 : ℝ) 0 ∪ Set.Icc (0 : ℝ) 1 := by
      ext t; simp only [Set.mem_Icc, Set.mem_union]; constructor
      · intro h; rcases le_or_gt t 0 with ht | ht <;> [left; right] <;> constructor <;> linarith
      · rintro (h | h) <;> constructor <;> linarith
    rw [hU]
    exact (hint_neg.union hint_pos).neg.congr_fun (fun t _ ↦ by simp [neg_div])
      (measurableSet_Icc.union measurableSet_Icc)
  have hae : Set.Ioo (-1 : ℝ) 1 =ᵐ[volume] Set.Icc (-1 : ℝ) 1 := Ioo_ae_eq_Icc
  rw [MeasureTheory.IntegrableOn, MeasureTheory.Measure.restrict_congr_set hae.symm]
  refine (hint_all.mono_set Ioo_subset_Icc_self).congr_fun ?_ measurableSet_Ioo
  intro t ht
  exact (hf t ht).symm

/-- The open unit disc `Metric.ball 0 1` as a canonical `VerticalConvexDomain` with
`a₁ = -1`, `b₁ = 1`, `γ₁(x) = -√(1 - x²)`, and `γ₂(x) = √(1 - x²)`. -/
def unitDiscDomain : VerticalConvexDomain where
  a₁ := -1
  b₁ := 1
  γ₁ x := -Real.sqrt (1 - x ^ 2)
  γ₂ x := Real.sqrt (1 - x ^ 2)
  hab := by norm_num
  continuous_lower := (ContinuousOn.sqrt (by fun_prop)).neg
  continuous_upper := ContinuousOn.sqrt (by fun_prop)
  lower_eq_upper_left := by norm_num
  lower_eq_upper_right := by norm_num
  lower_lt_upper x hx := by
    have hpos : 0 < Real.sqrt (1 - x ^ 2) := Real.sqrt_pos.mpr (by nlinarith [hx.1, hx.2])
    linarith
  differentiable_lower x hx :=
    ((Real.hasDerivAt_sqrt (by nlinarith [hx.1, hx.2])).comp x
      ((hasDerivAt_pow 2 x).const_sub (1 : ℝ))).neg.differentiableAt
  differentiable_upper x hx :=
    ((Real.hasDerivAt_sqrt (by nlinarith [hx.1, hx.2])).comp x
      ((hasDerivAt_pow 2 x).const_sub (1 : ℝ))).differentiableAt
  integrable_deriv_lower := by
    have hfun : deriv (fun x : ℝ ↦ -Real.sqrt (1 - x ^ 2)) =
        fun x ↦ -deriv (fun t : ℝ ↦ Real.sqrt (1 - t ^ 2)) x := by
      ext x; exact deriv.neg
    rw [hfun]
    exact integrableOn_deriv_sqrt_one_sub_sq.neg
  integrable_deriv_upper := integrableOn_deriv_sqrt_one_sub_sq

@[simp, grind =]
theorem unitDiscDomain_a₁ : unitDiscDomain.a₁ = -1 := rfl

@[simp, grind =]
theorem unitDiscDomain_b₁ : unitDiscDomain.b₁ = 1 := rfl

@[simp, grind =]
theorem unitDiscDomain_γ₁ (x : ℝ) : unitDiscDomain.γ₁ x = -Real.sqrt (1 - x ^ 2) := rfl

@[simp, grind =]
theorem unitDiscDomain_γ₂ (x : ℝ) : unitDiscDomain.γ₂ x = Real.sqrt (1 - x ^ 2) := rfl

theorem unitDiscDomain_region_eq_closedBall :
    unitDiscDomain.region = Metric.closedBall (0 : ℂ) 1 := by
  ext z
  rw [VerticalConvexDomain.region_def, TauCeti.Green.mem_verticalRegion, Metric.mem_closedBall,
    dist_zero_right, Complex.norm_def, Real.sqrt_le_one]
  change (z.re ∈ Set.Icc (-1 : ℝ) 1 ∧
      z.im ∈ Set.Icc (-Real.sqrt (1 - z.re ^ 2)) (Real.sqrt (1 - z.re ^ 2))) ↔
    z.re * z.re + z.im * z.im ≤ 1
  constructor
  · rintro ⟨hre_mem, hy⟩
    have hsq : z.im ^ 2 ≤ (Real.sqrt (1 - z.re ^ 2)) ^ 2 :=
      sq_le_sq.mpr (by rw [abs_of_nonneg (Real.sqrt_nonneg _)]; exact abs_le.mpr hy)
    have hle : z.re ^ 2 ≤ 1 := by nlinarith [hre_mem.1, hre_mem.2]
    rw [Real.sq_sqrt (by linarith)] at hsq
    nlinarith [sq z.re, sq z.im]
  · intro h
    have hre : z.re ^ 2 ≤ 1 := by nlinarith [sq_nonneg z.im]
    have him : z.im ^ 2 ≤ 1 - z.re ^ 2 := by nlinarith [sq z.re, sq z.im]
    have hle : |z.im| ≤ Real.sqrt (1 - z.re ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt him
    exact ⟨⟨by nlinarith, by nlinarith⟩, abs_le.mp hle⟩

theorem unitDiscDomain_interiorRegion_eq_ball :
    unitDiscDomain.interiorRegion = Metric.ball (0 : ℂ) 1 := by
  rw [VerticalConvexDomain.interiorRegion_def, unitDiscDomain_region_eq_closedBall,
    interior_closedBall (0 : ℂ) one_ne_zero]

theorem isLyapunovVerticalDomain_unitDiscDomain :
    IsLyapunovVerticalDomain unitDiscDomain (1 / 2) := by
  refine ⟨by norm_num, by norm_num, ?_, fun c d hc hd ↦ ?_⟩
  · rw [unitDiscDomain_interiorRegion_eq_ball]
    exact Complex.isCkHolderJordanDomain_ball 1 (by norm_num) (by norm_num)
  · rcases lt_or_ge d c with hlt | hle
    · refine ⟨0, le_rfl, fun x hx ↦ False.elim (by linarith [hx.1, hx.2]),
        fun x hx ↦ False.elim (by linarith [hx.1, hx.2])⟩
    · have hc' : (-1 : ℝ) < c := hc
      have hd' : d < 1 := hd
      have hsub : Set.Icc c d ⊆ Set.Ioo (-1 : ℝ) 1 :=
        fun x hx ↦ ⟨hc'.trans_le hx.1, hx.2.trans_lt hd'⟩
      have hcd : ContDiffOn ℝ 2 (fun x : ℝ ↦ Real.sqrt (1 - x ^ 2)) (Set.Ioo (-1) 1) := by
        refine (contDiffOn_const.sub (contDiffOn_id.pow 2)).sqrt fun x hx ↦ ?_
        exact (by nlinarith [hx.1, hx.2] : 1 - x ^ 2 ≠ 0)
      have h1 : ContDiffOn ℝ 1 (deriv (fun t : ℝ ↦ Real.sqrt (1 - t ^ 2))) (Set.Ioo (-1) 1) :=
        hcd.deriv_of_isOpen isOpen_Ioo (by norm_num)
      have hderiv_cont : ContinuousOn
          (fun x : ℝ ↦ deriv (deriv (fun t : ℝ ↦ Real.sqrt (1 - t ^ 2))) x) (Set.Icc c d) :=
        (h1.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl).mono hsub
      obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image hderiv_cont.norm
      let C := max M 0
      have hC : 0 ≤ C := le_max_right M 0
      have hlip : ∀ x ∈ Set.Icc c d, ∀ y ∈ Set.Icc c d,
          |deriv (fun t : ℝ ↦ Real.sqrt (1 - t ^ 2)) x -
            deriv (fun t : ℝ ↦ Real.sqrt (1 - t ^ 2)) y| ≤ C * |x - y| := by
        have hdiff_on : DifferentiableOn ℝ (deriv (fun t : ℝ ↦ Real.sqrt (1 - t ^ 2)))
            (Set.Icc c d) := fun z hz ↦
          (((h1 z (hsub hz)).contDiffAt (isOpen_Ioo.mem_nhds (hsub hz))).differentiableAt
            one_ne_zero).differentiableWithinAt
        have hseg : ∀ a b, a ≤ b → a ∈ Set.Icc c d → b ∈ Set.Icc c d →
            |deriv (fun t : ℝ ↦ Real.sqrt (1 - t ^ 2)) b -
              deriv (fun t : ℝ ↦ Real.sqrt (1 - t ^ 2)) a| ≤ C * (b - a) := by
          intro a b hab ha hb
          have hsub_ab : Set.Icc a b ⊆ Set.Icc c d := Set.Icc_subset_Icc ha.1 hb.2
          refine norm_image_sub_le_of_norm_deriv_le_segment (hdiff_on.mono hsub_ab)
            (fun z hz ↦ ?_) b (Set.right_mem_Icc.mpr hab)
          have hz_cd : z ∈ Set.Icc c d := hsub_ab (Set.Ico_subset_Icc_self hz)
          have hda : DifferentiableAt ℝ (deriv (fun t : ℝ ↦ Real.sqrt (1 - t ^ 2))) z :=
            ((h1 z (hsub hz_cd)).contDiffAt (isOpen_Ioo.mem_nhds (hsub hz_cd))).differentiableAt
              one_ne_zero
          rw [hda.derivWithin (uniqueDiffOn_Icc (lt_of_le_of_lt hz.1 hz.2) _
            (Set.Ico_subset_Icc_self hz))]
          exact (hM ⟨z, hz_cd, rfl⟩).trans (le_max_left M 0)
        intro x hx y hy
        rcases le_total x y with hxy | hyx
        · rw [abs_sub_comm (deriv (fun t : ℝ ↦ Real.sqrt (1 - t ^ 2)) x),
            abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr hxy)]
          exact hseg x y hxy hx hy
        · rw [abs_of_nonneg (sub_nonneg.mpr hyx)]
          exact hseg y x hyx hy hx
      have hlip_half : ∀ x ∈ Set.Icc c d, ∀ y ∈ Set.Icc c d,
          |deriv (fun t : ℝ ↦ Real.sqrt (1 - t ^ 2)) x -
            deriv (fun t : ℝ ↦ Real.sqrt (1 - t ^ 2)) y| ≤
            (C * Real.sqrt (max (d - c) 1)) * |x - y| ^ (1 / 2 : ℝ) := by
        intro x hx y hy
        have hxy : |x - y| ≤ max (d - c) 1 :=
          (abs_sub_le_iff.mpr ⟨by linarith [hx.2, hy.1], by linarith [hx.1, hy.2]⟩).trans
            (le_max_left _ _)
        have hrhs : |x - y| ≤ Real.sqrt (max (d - c) 1) * |x - y| ^ (1 / 2 : ℝ) := by
          rw [← Real.sqrt_eq_rpow]
          calc |x - y| = Real.sqrt |x - y| * Real.sqrt |x - y| :=
                (Real.mul_self_sqrt (abs_nonneg _)).symm
            _ ≤ Real.sqrt (max (d - c) 1) * Real.sqrt |x - y| :=
                mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hxy) (Real.sqrt_nonneg _)
        calc |deriv (fun t : ℝ ↦ Real.sqrt (1 - t ^ 2)) x -
              deriv (fun t : ℝ ↦ Real.sqrt (1 - t ^ 2)) y|
            ≤ C * |x - y| := hlip x hx y hy
          _ ≤ C * (Real.sqrt (max (d - c) 1) * |x - y| ^ (1 / 2 : ℝ)) :=
              mul_le_mul_of_nonneg_left hrhs hC
          _ = (C * Real.sqrt (max (d - c) 1)) * |x - y| ^ (1 / 2 : ℝ) := by ring
      refine ⟨C * Real.sqrt (max (d - c) 1), mul_nonneg hC (Real.sqrt_nonneg _),
        fun x hx y hy ↦ ?_, hlip_half⟩
      have hneg : ∀ t, deriv unitDiscDomain.γ₁ t =
          -deriv (fun s : ℝ ↦ Real.sqrt (1 - s ^ 2)) t := fun t ↦ deriv.neg
      simp only [hneg, sub_neg_eq_add, neg_add_eq_sub]
      simpa only [abs_sub_comm] using hlip_half y hy x hx

/-- The linear function `u(x₁, x₂) = x₂` is a non-constant classical solution of `(1)` on
`unitDiscDomain`. -/
theorem isCompositeSolution_im_unitDiscDomain :
    IsCompositeSolution unitDiscDomain (fun z : ℂ ↦ (z.im : ℂ)) := by
  have him_cont : ContDiff ℝ 2 (fun z : ℂ ↦ (z.im : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp Complex.imCLM.contDiff
  have hd2 : derivX2 (fun z : ℂ ↦ (z.im : ℂ)) = fun _ ↦ 1 := by
    ext z
    have hfd : HasFDerivAt (fun w : ℂ ↦ (w.im : ℂ))
        (Complex.ofRealCLM.comp Complex.imCLM) z :=
      (Complex.ofRealCLM.comp Complex.imCLM).hasFDerivAt
    simp [derivX2, hfd.fderiv]
  have hd1 : derivX1 (fun z : ℂ ↦ (z.im : ℂ)) = fun _ ↦ 0 := by
    ext z
    have hfd : HasFDerivAt (fun w : ℂ ↦ (w.im : ℂ))
        (Complex.ofRealCLM.comp Complex.imCLM) z :=
      (Complex.ofRealCLM.comp Complex.imCLM).hasFDerivAt
    simp [derivX1, hfd.fderiv]
  refine ⟨him_cont.contDiffOn, him_cont.continuous.continuousOn, ?_, ?_, fun z _ ↦ ?_⟩
  · rw [hd1]; exact continuousOn_const
  · rw [hd2]; exact continuousOn_const
  · simp [compositeOp, hd2, derivX1, derivX2]

/-- The anti-holomorphic quadratic `u(x₁, x₂) = (x₁ - i x₂)²` is a non-trivial classical solution
of `(1)` on `unitDiscDomain`. -/
theorem isCompositeSolution_star_sq_unitDiscDomain :
    IsCompositeSolution unitDiscDomain (fun z : ℂ ↦ (star z) ^ 2) := by
  let f : ℂ → ℂ := fun z ↦ (star z) ^ 2
  have hf_cont : ContDiff ℝ 2 f :=
    (Complex.conjCLE.toContinuousLinearMap.contDiff).pow 2
  have hfd (z : ℂ) : HasFDerivAt f
      ((2 * star z) • Complex.conjCLE.toContinuousLinearMap) z := by
    have h := (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt (x := z)).pow 2
    simpa [f, smul_eq_mul] using h
  have hd1 : derivX1 f = fun z ↦ 2 * star z := by
    ext z
    simp [derivX1, (hfd z).fderiv]
  have hd2 : derivX2 f = fun z ↦ -2 * Complex.I * star z := by
    ext z
    rw [derivX2_apply, (hfd z).fderiv, smul_apply, smul_eq_mul]
    have hI : (Complex.conjCLE : ℂ →L[ℝ] ℂ) Complex.I = -Complex.I := Complex.conj_I
    rw [hI]
    ring
  refine ⟨hf_cont.contDiffOn, hf_cont.continuous.continuousOn, ?_, ?_, fun z _ ↦ ?_⟩
  · rw [hd1]; exact (continuous_const.mul continuous_star).continuousOn
  · rw [hd2]; exact (continuous_const.mul continuous_star).continuousOn
  · have hd2' : HasFDerivAt (derivX2 f)
        ((-2 * Complex.I) • Complex.conjCLE.toContinuousLinearMap) z := by
      rw [hd2]
      exact (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt (x := z)).const_smul
        (-2 * Complex.I)
    rw [compositeOp_def, derivX1_apply, derivX2_apply, hd2'.fderiv, smul_apply, smul_apply,
      smul_eq_mul, smul_eq_mul]
    have hI : (Complex.conjCLE : ℂ →L[ℝ] ℂ) Complex.I = -Complex.I := Complex.conj_I
    have h1 : (Complex.conjCLE : ℂ →L[ℝ] ℂ) 1 = 1 := by simp
    rw [hI, h1]
    ring_nf

end Papers.arxiv_0807_1697

end
