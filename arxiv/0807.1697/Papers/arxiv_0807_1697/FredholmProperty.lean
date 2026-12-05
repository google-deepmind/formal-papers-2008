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

public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
public import Papers.arxiv_0807_1697.CompactKernelOps
public import Papers.arxiv_0807_1697.Defs
public import Papers.arxiv_0807_1697.GraphKernelBounds
public import Papers.arxiv_0807_1697.Regularization
public import Papers.arxiv_0807_1697.RegularizedKernels
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Index

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.ContinuousMap.Algebra
import TauCeti.Analysis.Distribution.TestFunction.Prod

/-!
# Theorem 4: Fredholm Property on Interior Intervals, Endpoint Singularity, and Joint Witness

Formalizes the Fredholm reduction of the regularized boundary integral system `(14)`–`(15)` in
`arXiv:0807.1697v1` (Theorem 4), together with the boundary endpoint non-integrability witness
and a non-trivial joint witness on `unitDiscDomain`:

* `fredholmK₁₁`–`fredholmK₂₂`, `fredholmRHS₁`, `fredholmRHS₂`, and `fredholm_system_of_bvp`:
  equivalent `2 × 2` system of second-kind integral equations over `[D.a₁, D.b₁]`.
* `IsL1ContinuousOnIcc.to_isComplexL1ContinuousKernel`: bridges interior `L¹`-continuity to
  `IsComplexL1ContinuousKernel` on `(Set.Icc c d, (volume : Measure ℝ).comap Subtype.val)`.
* `interiorFredholmKernelOp`, `interiorFredholmOp`, `isCompactOperator_interiorFredholmKernelOp`,
  `isFredholm_interiorFredholmOp`, `index_interiorFredholmOp_eq_zero`,
  `fredholm_interior_system_of_bvp`, and `theorem_four_fredholm_property` (Theorem 4 on every
  compact interior subinterval `[c, d] ⊂ (D.a₁, D.b₁)` when `α₁, α₂ ≠ 0`).
* `not_integrableOn_graphK2Ker_unitDisc_neg_one`: shows `graphK2Ker` fails to be globally
  integrable on `[-1, 1]` at the corner endpoint `ξ₁ = -1` of `unitDiscDomain`.
* `unitDiscJointWitness`: non-degenerate non-zero classical solution `u(z) = (star z ^ 2 - 1) ^ 3`
  on `unitDiscDomain` jointly satisfying all hypotheses of Theorems 3 and 4 (`α₁ = 1`, `α₂ = 2`,
  `φ₁, φ₂ ∈ C¹([-1, 1])` vanishing at `±1`, `c = -1/2`, `d = 1/2`).
* `literalEq4_fails_fundamentalDist`: counterexample refuting the literal equation `(4)`
  printing formula `∂_{x₂} U + i ∂_{x₂} U = e(x₂ - ξ₂) δ(x₁ - ξ₁)` for `fundamentalDist`.

## Main declarations

* `Papers.«arxiv-0807.1697».fredholmK₁₁`, `...fredholmK₁₂`, `...fredholmK₂₁`, `...fredholmK₂₂`
* `Papers.«arxiv-0807.1697».fredholmRHS₁`, `Papers.«arxiv-0807.1697».fredholmRHS₂`
* `Papers.«arxiv-0807.1697».bvp_traces_continuousOn`,
  `Papers.«arxiv-0807.1697».fredholm_system_of_bvp`
* `Papers.«arxiv-0807.1697».IsL1ContinuousOnIcc.to_isComplexL1ContinuousKernel`
* `Papers.«arxiv-0807.1697».interiorFredholmKernelOp`, `Papers.«arxiv-0807.1697».interiorFredholmOp`
* `Papers.«arxiv-0807.1697».isFredholm_interiorFredholmOp`,
  `Papers.«arxiv-0807.1697».index_interiorFredholmOp_eq_zero`
* `Papers.«arxiv-0807.1697».fredholm_interior_system_of_bvp`
* `Papers.«arxiv-0807.1697».theorem_four_fredholm_property`
* `Papers.«arxiv-0807.1697».not_integrableOn_graphK2Ker_unitDisc_neg_one`
* `Papers.«arxiv-0807.1697».unitDiscJointWitness`
* `Papers.«arxiv-0807.1697».literalEq4_fails_fundamentalDist`

## Source correspondence

* `arXiv:0807.1697v1`, Fredholm property (Theorem 4).

## Formalization notes

See `Papers/arxiv-0807.1697/README.md` (`## Formalization Notes`) and
`AlphaZeroCounterexample.lean` for the missing hypotheses `α₁, α₂ ≠ 0` and endpoint
boundary-singularity restriction to `[c, d] ⊂ (a₁, b₁)`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped Real

namespace Papers.arxiv_0807_1697

/-! ### `2 × 2` Fredholm kernels, forcing terms, and BVP equivalence on `(a₁, b₁)` -/

/-- `(1, 1)` Fredholm kernel `(1 / 2) * (kernel14₁ + kernel15₁)` for `α₁, α₂ ≠ 0`. -/
def fredholmK₁₁ (D : VerticalConvexDomain) (α₁ α₂ : ℂ) (ξ₁ η₁ : ℝ) : ℂ :=
  (1 / 2 : ℂ) * (kernel14₁ D α₁ ξ₁ η₁ + kernel15₁ D α₁ α₂ ξ₁ η₁)

/-- Definitional formula for `fredholmK₁₁`. -/
theorem fredholmK₁₁_def (D : VerticalConvexDomain) (α₁ α₂ : ℂ) (ξ₁ η₁ : ℝ) :
    fredholmK₁₁ D α₁ α₂ ξ₁ η₁ =
      (1 / 2 : ℂ) * (kernel14₁ D α₁ ξ₁ η₁ + kernel15₁ D α₁ α₂ ξ₁ η₁) := by rfl

@[simp]
theorem fredholmK₁₁_apply (D : VerticalConvexDomain) (α₁ α₂ : ℂ) (ξ₁ η₁ : ℝ) :
    fredholmK₁₁ D α₁ α₂ ξ₁ η₁ =
      (1 / 2 : ℂ) * (kernel14₁ D α₁ ξ₁ η₁ + kernel15₁ D α₁ α₂ ξ₁ η₁) := by rfl

/-- `(1, 2)` Fredholm kernel `(1 / 2) * (kernel14₂ + kernel15₂)` for `α₁, α₂ ≠ 0`. -/
def fredholmK₁₂ (D : VerticalConvexDomain) (α₁ α₂ : ℂ) (ξ₁ η₁ : ℝ) : ℂ :=
  (1 / 2 : ℂ) * (kernel14₂ D α₂ ξ₁ η₁ + kernel15₂ D α₁ α₂ ξ₁ η₁)

/-- Definitional formula for `fredholmK₁₂`. -/
theorem fredholmK₁₂_def (D : VerticalConvexDomain) (α₁ α₂ : ℂ) (ξ₁ η₁ : ℝ) :
    fredholmK₁₂ D α₁ α₂ ξ₁ η₁ =
      (1 / 2 : ℂ) * (kernel14₂ D α₂ ξ₁ η₁ + kernel15₂ D α₁ α₂ ξ₁ η₁) := by rfl

@[simp]
theorem fredholmK₁₂_apply (D : VerticalConvexDomain) (α₁ α₂ : ℂ) (ξ₁ η₁ : ℝ) :
    fredholmK₁₂ D α₁ α₂ ξ₁ η₁ =
      (1 / 2 : ℂ) * (kernel14₂ D α₂ ξ₁ η₁ + kernel15₂ D α₁ α₂ ξ₁ η₁) := by rfl

/-- `(2, 1)` Fredholm kernel `(1 / 2) * (kernel15₁ - kernel14₁)` for `α₁, α₂ ≠ 0`. -/
def fredholmK₂₁ (D : VerticalConvexDomain) (α₁ α₂ : ℂ) (ξ₁ η₁ : ℝ) : ℂ :=
  (1 / 2 : ℂ) * (kernel15₁ D α₁ α₂ ξ₁ η₁ - kernel14₁ D α₁ ξ₁ η₁)

/-- Definitional formula for `fredholmK₂₁`. -/
theorem fredholmK₂₁_def (D : VerticalConvexDomain) (α₁ α₂ : ℂ) (ξ₁ η₁ : ℝ) :
    fredholmK₂₁ D α₁ α₂ ξ₁ η₁ =
      (1 / 2 : ℂ) * (kernel15₁ D α₁ α₂ ξ₁ η₁ - kernel14₁ D α₁ ξ₁ η₁) := by rfl

@[simp]
theorem fredholmK₂₁_apply (D : VerticalConvexDomain) (α₁ α₂ : ℂ) (ξ₁ η₁ : ℝ) :
    fredholmK₂₁ D α₁ α₂ ξ₁ η₁ =
      (1 / 2 : ℂ) * (kernel15₁ D α₁ α₂ ξ₁ η₁ - kernel14₁ D α₁ ξ₁ η₁) := by rfl

/-- `(2, 2)` Fredholm kernel `(1 / 2) * (kernel15₂ - kernel14₂)` for `α₁, α₂ ≠ 0`. -/
def fredholmK₂₂ (D : VerticalConvexDomain) (α₁ α₂ : ℂ) (ξ₁ η₁ : ℝ) : ℂ :=
  (1 / 2 : ℂ) * (kernel15₂ D α₁ α₂ ξ₁ η₁ - kernel14₂ D α₂ ξ₁ η₁)

/-- Definitional formula for `fredholmK₂₂`. -/
theorem fredholmK₂₂_def (D : VerticalConvexDomain) (α₁ α₂ : ℂ) (ξ₁ η₁ : ℝ) :
    fredholmK₂₂ D α₁ α₂ ξ₁ η₁ =
      (1 / 2 : ℂ) * (kernel15₂ D α₁ α₂ ξ₁ η₁ - kernel14₂ D α₂ ξ₁ η₁) := by rfl

@[simp]
theorem fredholmK₂₂_apply (D : VerticalConvexDomain) (α₁ α₂ : ℂ) (ξ₁ η₁ : ℝ) :
    fredholmK₂₂ D α₁ α₂ ξ₁ η₁ =
      (1 / 2 : ℂ) * (kernel15₂ D α₁ α₂ ξ₁ η₁ - kernel14₂ D α₂ ξ₁ η₁) := by rfl

/-- First Fredholm right-hand side `(1 / 2) * (rhs14 + rhs15)`. -/
def fredholmRHS₁ (D : VerticalConvexDomain) (α₁ α₂ : ℂ) (φ₁ φ₂ : ℝ → ℂ) (ξ₁ : ℝ) : ℂ :=
  (1 / 2 : ℂ) * (rhs14 D φ₁ φ₂ ξ₁ + rhs15 D α₁ α₂ φ₁ φ₂ ξ₁)

/-- Definitional formula for `fredholmRHS₁`. -/
theorem fredholmRHS₁_def (D : VerticalConvexDomain) (α₁ α₂ : ℂ) (φ₁ φ₂ : ℝ → ℂ) (ξ₁ : ℝ) :
    fredholmRHS₁ D α₁ α₂ φ₁ φ₂ ξ₁ =
      (1 / 2 : ℂ) * (rhs14 D φ₁ φ₂ ξ₁ + rhs15 D α₁ α₂ φ₁ φ₂ ξ₁) := by rfl

@[simp]
theorem fredholmRHS₁_apply (D : VerticalConvexDomain) (α₁ α₂ : ℂ) (φ₁ φ₂ : ℝ → ℂ) (ξ₁ : ℝ) :
    fredholmRHS₁ D α₁ α₂ φ₁ φ₂ ξ₁ =
      (1 / 2 : ℂ) * (rhs14 D φ₁ φ₂ ξ₁ + rhs15 D α₁ α₂ φ₁ φ₂ ξ₁) := by rfl

/-- Second Fredholm right-hand side `(1 / 2) * (rhs15 - rhs14)`. -/
def fredholmRHS₂ (D : VerticalConvexDomain) (α₁ α₂ : ℂ) (φ₁ φ₂ : ℝ → ℂ) (ξ₁ : ℝ) : ℂ :=
  (1 / 2 : ℂ) * (rhs15 D α₁ α₂ φ₁ φ₂ ξ₁ - rhs14 D φ₁ φ₂ ξ₁)

/-- Definitional formula for `fredholmRHS₂`. -/
theorem fredholmRHS₂_def (D : VerticalConvexDomain) (α₁ α₂ : ℂ) (φ₁ φ₂ : ℝ → ℂ) (ξ₁ : ℝ) :
    fredholmRHS₂ D α₁ α₂ φ₁ φ₂ ξ₁ =
      (1 / 2 : ℂ) * (rhs15 D α₁ α₂ φ₁ φ₂ ξ₁ - rhs14 D φ₁ φ₂ ξ₁) := by rfl

@[simp]
theorem fredholmRHS₂_apply (D : VerticalConvexDomain) (α₁ α₂ : ℂ) (φ₁ φ₂ : ℝ → ℂ) (ξ₁ : ℝ) :
    fredholmRHS₂ D α₁ α₂ φ₁ φ₂ ξ₁ =
      (1 / 2 : ℂ) * (rhs15 D α₁ α₂ φ₁ φ₂ ξ₁ - rhs14 D φ₁ φ₂ ξ₁) := by rfl

theorem l1_continuousOn_fredholmK₁₁ {D : VerticalConvexDomain} {α : ℝ}
    (hD : IsLyapunovVerticalDomain D α) (α₁ α₂ : ℂ) {c d : ℝ} (hac : D.a₁ < c) (hdb : d < D.b₁) :
    IsL1ContinuousOnIcc D.a₁ D.b₁ c d (fredholmK₁₁ D α₁ α₂) := by
  have heq : fredholmK₁₁ D α₁ α₂ = fun ξ₁ η₁ ↦
      (1 / 2 : ℂ) * (kernel14₁ D α₁ ξ₁ η₁ + kernel15₁ D α₁ α₂ ξ₁ η₁) := rfl
  rw [heq]
  exact ((l1_continuousOn_kernel14₁ hD α₁ hac hdb).add
    (l1_continuousOn_kernel15₁ hD α₁ α₂ hac hdb)).const_mul (1 / 2 : ℂ)

theorem l1_continuousOn_fredholmK₁₂ {D : VerticalConvexDomain} {α : ℝ}
    (hD : IsLyapunovVerticalDomain D α) (α₁ α₂ : ℂ) {c d : ℝ} (hac : D.a₁ < c) (hdb : d < D.b₁) :
    IsL1ContinuousOnIcc D.a₁ D.b₁ c d (fredholmK₁₂ D α₁ α₂) := by
  have heq : fredholmK₁₂ D α₁ α₂ = fun ξ₁ η₁ ↦
      (1 / 2 : ℂ) * (kernel14₂ D α₂ ξ₁ η₁ + kernel15₂ D α₁ α₂ ξ₁ η₁) := rfl
  rw [heq]
  exact ((l1_continuousOn_kernel14₂ hD α₂ hac hdb).add
    (l1_continuousOn_kernel15₂ hD α₁ α₂ hac hdb)).const_mul (1 / 2 : ℂ)

theorem l1_continuousOn_fredholmK₂₁ {D : VerticalConvexDomain} {α : ℝ}
    (hD : IsLyapunovVerticalDomain D α) (α₁ α₂ : ℂ) {c d : ℝ} (hac : D.a₁ < c) (hdb : d < D.b₁) :
    IsL1ContinuousOnIcc D.a₁ D.b₁ c d (fredholmK₂₁ D α₁ α₂) := by
  have heq : fredholmK₂₁ D α₁ α₂ = fun ξ₁ η₁ ↦
      (1 / 2 : ℂ) * (kernel15₁ D α₁ α₂ ξ₁ η₁ - kernel14₁ D α₁ ξ₁ η₁) := rfl
  rw [heq]
  exact ((l1_continuousOn_kernel15₁ hD α₁ α₂ hac hdb).sub
    (l1_continuousOn_kernel14₁ hD α₁ hac hdb)).const_mul (1 / 2 : ℂ)

theorem l1_continuousOn_fredholmK₂₂ {D : VerticalConvexDomain} {α : ℝ}
    (hD : IsLyapunovVerticalDomain D α) (α₁ α₂ : ℂ) {c d : ℝ} (hac : D.a₁ < c) (hdb : d < D.b₁) :
    IsL1ContinuousOnIcc D.a₁ D.b₁ c d (fredholmK₂₂ D α₁ α₂) := by
  have heq : fredholmK₂₂ D α₁ α₂ = fun ξ₁ η₁ ↦
      (1 / 2 : ℂ) * (kernel15₂ D α₁ α₂ ξ₁ η₁ - kernel14₂ D α₂ ξ₁ η₁) := rfl
  rw [heq]
  exact ((l1_continuousOn_kernel15₂ hD α₁ α₂ hac hdb).sub
    (l1_continuousOn_kernel14₂ hD α₂ hac hdb)).const_mul (1 / 2 : ℂ)

theorem continuousOn_fredholmRHS₁ {D : VerticalConvexDomain} {α : ℝ}
    (hD : IsLyapunovVerticalDomain D α) (α₁ α₂ : ℂ) {φ₁ φ₂ : ℝ → ℂ}
    (hφ₁ : ContDiffOn ℝ 1 φ₁ (Set.Icc D.a₁ D.b₁))
    (hφ₂ : ContDiffOn ℝ 1 φ₂ (Set.Icc D.a₁ D.b₁))
    (hφ₁_end : φ₁ D.a₁ = 0 ∧ φ₁ D.b₁ = 0) (hφ₂_end : φ₂ D.a₁ = 0 ∧ φ₂ D.b₁ = 0)
    {c d : ℝ} (hac : D.a₁ < c) (hdb : d < D.b₁) :
    ContinuousOn (fredholmRHS₁ D α₁ α₂ φ₁ φ₂) (Set.Icc c d) := by
  have hc14 := continuousOn_rhs14 hD hφ₁.continuousOn hφ₂.continuousOn hac hdb
  have hc15 := continuousOn_rhs15 hD α₁ α₂ hφ₁ hφ₂ hφ₁_end hφ₂_end hac hdb
  exact ((hc14.add hc15).const_mul (1 / 2 : ℂ)).congr fun ξ₁ _ ↦ by
    simp only [fredholmRHS₁_apply, Pi.add_apply]

theorem continuousOn_fredholmRHS₂ {D : VerticalConvexDomain} {α : ℝ}
    (hD : IsLyapunovVerticalDomain D α) (α₁ α₂ : ℂ) {φ₁ φ₂ : ℝ → ℂ}
    (hφ₁ : ContDiffOn ℝ 1 φ₁ (Set.Icc D.a₁ D.b₁))
    (hφ₂ : ContDiffOn ℝ 1 φ₂ (Set.Icc D.a₁ D.b₁))
    (hφ₁_end : φ₁ D.a₁ = 0 ∧ φ₁ D.b₁ = 0) (hφ₂_end : φ₂ D.a₁ = 0 ∧ φ₂ D.b₁ = 0)
    {c d : ℝ} (hac : D.a₁ < c) (hdb : d < D.b₁) :
    ContinuousOn (fredholmRHS₂ D α₁ α₂ φ₁ φ₂) (Set.Icc c d) := by
  have hc14 := continuousOn_rhs14 hD hφ₁.continuousOn hφ₂.continuousOn hac hdb
  have hc15 := continuousOn_rhs15 hD α₁ α₂ hφ₁ hφ₂ hφ₁_end hφ₂_end hac hdb
  exact ((hc15.sub hc14).const_mul (1 / 2 : ℂ)).congr fun ξ₁ _ ↦ by
    simp only [fredholmRHS₂_apply, Pi.sub_apply]

private lemma intervalIntegrable_mul_of_l1 {a₁ b₁ p q : ℝ} {K : ℝ → ℝ → ℂ} {g : ℝ → ℂ}
    (hap : a₁ ≤ p) (hpq : p ≤ q) (hqb : q ≤ b₁) {ξ₁ : ℝ}
    (hK_int : IntegrableOn (K ξ₁) (Set.Icc a₁ b₁)) (hg_cont : ContinuousOn g (Set.Icc a₁ b₁)) :
    IntervalIntegrable (fun η₁ : ℝ ↦ K ξ₁ η₁ * g η₁) volume p q := by
  have hsub : Set.Icc p q ⊆ Set.Icc a₁ b₁ := Set.Icc_subset_Icc hap hqb
  have hint : IntegrableOn (fun η₁ : ℝ ↦ K ξ₁ η₁ * g η₁) (Set.Icc p q) :=
    (hK_int.mono_set hsub).mul_continuousOn (hg_cont.mono hsub) isCompact_Icc
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le hpq).2 hint

/-- Traces of a classical solution `u` of `(1)` on the lower and upper boundary graphs are
continuous on `[D.a₁, D.b₁]`. -/
theorem bvp_traces_continuousOn {D : VerticalConvexDomain} {u : ℂ → ℂ}
    (hu : IsCompositeSolution D u) :
    ContinuousOn (fun η₁ : ℝ ↦ u (D.lowerGraph η₁)) (Set.Icc D.a₁ D.b₁) ∧
      ContinuousOn (fun η₁ : ℝ ↦ u (D.upperGraph η₁)) (Set.Icc D.a₁ D.b₁) := by
  have hmap1 : ContinuousOn D.lowerGraph (Set.Icc D.a₁ D.b₁) :=
    Complex.equivRealProdCLM.symm.continuous.comp_continuousOn
      (continuousOn_id.prodMk D.continuous_lower)
  have hmap2 : ContinuousOn D.upperGraph (Set.Icc D.a₁ D.b₁) :=
    Complex.equivRealProdCLM.symm.continuous.comp_continuousOn
      (continuousOn_id.prodMk D.continuous_upper)
  exact ⟨hu.2.1.comp hmap1 fun η₁ hη₁ ↦ D.lowerGraph_mem_region hη₁,
    hu.2.1.comp hmap2 fun η₁ hη₁ ↦ D.upperGraph_mem_region hη₁⟩

/-- Every classical solution `u` of `(1)–(2)` (with `α₁, α₂ ≠ 0` and `C¹` data) satisfies the
`2 × 2` system of second-kind integral equations over `[D.a₁, D.b₁]` at every `ξ₁ ∈ (D.a₁, D.b₁)`.
-/
theorem fredholm_system_of_bvp {D : VerticalConvexDomain} {α : ℝ}
    (hD : IsLyapunovVerticalDomain D α) {α₁ α₂ : ℂ} (hα₁ : α₁ ≠ 0) (hα₂ : α₂ ≠ 0)
    {φ₁ φ₂ : ℝ → ℂ} (hφ₁ : ContDiffOn ℝ 1 φ₁ (Set.Icc D.a₁ D.b₁))
    (hφ₂ : ContDiffOn ℝ 1 φ₂ (Set.Icc D.a₁ D.b₁))
    {u : ℂ → ℂ} (hbvp : SatisfiesBVP D α₁ α₂ φ₁ φ₂ u) {ξ₁ : ℝ} (hξ₁ : ξ₁ ∈ Set.Ioo D.a₁ D.b₁) :
    (u (D.lowerGraph ξ₁) + ∫ η₁ in D.a₁..D.b₁,
        (fredholmK₁₁ D α₁ α₂ ξ₁ η₁ * u (D.lowerGraph η₁) +
          fredholmK₁₂ D α₁ α₂ ξ₁ η₁ * u (D.upperGraph η₁)) =
        fredholmRHS₁ D α₁ α₂ φ₁ φ₂ ξ₁) ∧
      (u (D.upperGraph ξ₁) + ∫ η₁ in D.a₁..D.b₁,
        (fredholmK₂₁ D α₁ α₂ ξ₁ η₁ * u (D.lowerGraph η₁) +
          fredholmK₂₂ D α₁ α₂ ξ₁ η₁ * u (D.upperGraph η₁)) =
        fredholmRHS₂ D α₁ α₂ φ₁ φ₂ ξ₁) := by
  have h14 := regularization_eq14 hD hbvp hξ₁
  have h15 := regularization_eq15 hD hα₁ hα₂ hφ₁ hφ₂ hbvp hξ₁
  obtain ⟨hu₁_cont, hu₂_cont⟩ := bvp_traces_continuousOn hbvp.1
  set c := ξ₁
  set d := ξ₁
  have hac : D.a₁ < c := hξ₁.1
  have hdb : d < D.b₁ := hξ₁.2
  have hξ_cd : ξ₁ ∈ Set.Icc c d := ⟨le_rfl, le_rfl⟩
  have hi14_1 := intervalIntegrable_mul_of_l1 le_rfl D.hab.le le_rfl
    ((l1_continuousOn_kernel14₁ hD α₁ hac hdb).integrableOn hξ_cd) hu₁_cont
  have hi14_2 := intervalIntegrable_mul_of_l1 le_rfl D.hab.le le_rfl
    ((l1_continuousOn_kernel14₂ hD α₂ hac hdb).integrableOn hξ_cd) hu₂_cont
  have hi15_1 := intervalIntegrable_mul_of_l1 le_rfl D.hab.le le_rfl
    ((l1_continuousOn_kernel15₁ hD α₁ α₂ hac hdb).integrableOn hξ_cd) hu₁_cont
  have hi15_2 := intervalIntegrable_mul_of_l1 le_rfl D.hab.le le_rfl
    ((l1_continuousOn_kernel15₂ hD α₁ α₂ hac hdb).integrableOn hξ_cd) hu₂_cont
  have hi14 := hi14_1.add hi14_2
  have hi15 := hi15_1.add hi15_2
  have hrow1 : (∫ η₁ in D.a₁..D.b₁, (fredholmK₁₁ D α₁ α₂ ξ₁ η₁ * u (D.lowerGraph η₁) +
      fredholmK₁₂ D α₁ α₂ ξ₁ η₁ * u (D.upperGraph η₁))) =
      (1 / 2 : ℂ) * ((∫ η₁ in D.a₁..D.b₁, (kernel14₁ D α₁ ξ₁ η₁ * u (D.lowerGraph η₁) +
          kernel14₂ D α₂ ξ₁ η₁ * u (D.upperGraph η₁))) +
        (∫ η₁ in D.a₁..D.b₁, (kernel15₁ D α₁ α₂ ξ₁ η₁ * u (D.lowerGraph η₁) +
          kernel15₂ D α₁ α₂ ξ₁ η₁ * u (D.upperGraph η₁)))) := by
    rw [← intervalIntegral.integral_add hi14 hi15, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun η₁ _ ↦ ?_
    simp only [fredholmK₁₁_apply, fredholmK₁₂_apply]; ring
  have hrow2 : (∫ η₁ in D.a₁..D.b₁, (fredholmK₂₁ D α₁ α₂ ξ₁ η₁ * u (D.lowerGraph η₁) +
      fredholmK₂₂ D α₁ α₂ ξ₁ η₁ * u (D.upperGraph η₁))) =
      (1 / 2 : ℂ) * ((∫ η₁ in D.a₁..D.b₁, (kernel15₁ D α₁ α₂ ξ₁ η₁ * u (D.lowerGraph η₁) +
          kernel15₂ D α₁ α₂ ξ₁ η₁ * u (D.upperGraph η₁))) -
        (∫ η₁ in D.a₁..D.b₁, (kernel14₁ D α₁ ξ₁ η₁ * u (D.lowerGraph η₁) +
          kernel14₂ D α₂ ξ₁ η₁ * u (D.upperGraph η₁)))) := by
    rw [← intervalIntegral.integral_sub hi15 hi14, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun η₁ _ ↦ ?_
    simp only [fredholmK₂₁_apply, fredholmK₂₂_apply]; ring
  refine ⟨?_, ?_⟩
  · rw [hrow1, fredholmRHS₁_apply]
    linear_combination (1 / 2 : ℂ) * h14 + (1 / 2 : ℂ) * h15
  · rw [hrow2, fredholmRHS₂_apply]
    linear_combination (1 / 2 : ℂ) * h15 - (1 / 2 : ℂ) * h14

/-! ### Bridge from `IsL1ContinuousOnIcc` to `IsComplexL1ContinuousKernel` on `[c, d]` -/

/-- Bridging `IsL1ContinuousOnIcc a₁ b₁ c d K` on an interior subinterval `[c, d] ⊂ (a₁, b₁)` to
`IsComplexL1ContinuousKernel ((volume : Measure ℝ).comap Subtype.val)` on `Set.Icc c d`, and
continuity of collar integrals over arbitrary `[p, q] ⊆ [a₁, b₁]`. -/
theorem IsL1ContinuousOnIcc.to_isComplexL1ContinuousKernel {a₁ b₁ c d : ℝ}
    (hac : a₁ < c) (hdb : d < b₁) {K : ℝ → ℝ → ℂ} (hK : IsL1ContinuousOnIcc a₁ b₁ c d K) :
    IsComplexL1ContinuousKernel
      ((volume : Measure ℝ).comap (Subtype.val : Set.Icc c d → ℝ))
      (fun x y : Set.Icc c d ↦ K x.1 y.1) := by
  have hsub : Set.Icc c d ⊆ Set.Icc a₁ b₁ := Set.Icc_subset_Icc hac.le hdb.le
  obtain ⟨hK_int, hK_cont⟩ := (isL1ContinuousOnIcc_iff a₁ b₁ c d K).mp hK
  refine isComplexL1ContinuousKernel_of_dom_ae (fun x ↦ ?_) (fun x₀ ε hε ↦ ?_)
  · exact (integrableOn_iff_comap_subtypeVal measurableSet_Icc).mp
      ((hK_int x.1 x.2).mono_set hsub)
  · obtain ⟨δ, hδ, hlt⟩ := hK_cont x₀.1 x₀.2 ε hε
    refine ⟨δ, hδ, fun x hx ↦ ?_⟩
    have hdist : |x.1 - x₀.1| < δ := by simpa [Subtype.dist_eq, Real.dist_eq] using hx
    have heq : (∫ y : Set.Icc c d, ‖K x.1 y.1 - K x₀.1 y.1‖
          ∂((volume : Measure ℝ).comap (Subtype.val : Set.Icc c d → ℝ))) =
        ∫ η₁ in Set.Icc c d, ‖K x.1 η₁ - K x₀.1 η₁‖ :=
      MeasureTheory.integral_subtype_comap measurableSet_Icc
        (fun η₁ : ℝ ↦ ‖K x.1 η₁ - K x₀.1 η₁‖)
    rw [heq]
    have hi : IntegrableOn (fun η₁ : ℝ ↦ ‖K x.1 η₁ - K x₀.1 η₁‖) (Set.Icc a₁ b₁) :=
      ((hK_int x.1 x.2).sub (hK_int x₀.1 x₀.2)).norm
    have hle : ∫ η₁ in Set.Icc c d, ‖K x.1 η₁ - K x₀.1 η₁‖ ≤
        ∫ η₁ in Set.Icc a₁ b₁, ‖K x.1 η₁ - K x₀.1 η₁‖ :=
      setIntegral_mono_set hi (.of_forall fun _ ↦ norm_nonneg _) hsub.eventuallySubset
    exact hle.trans_lt (hlt x.1 x.2 hdist)

/-- Continuity on `[c, d]` of any partial integral `ξ₁ ↦ ∫ η₁ in p..q, K ξ₁ η₁ * g η₁` for
`[p, q] ⊆ [a₁, b₁]`, `ContinuousOn g [a₁, b₁]`, and `IsL1ContinuousOnIcc a₁ b₁ c d K`. -/
theorem IsL1ContinuousOnIcc.continuousOn_intervalIntegral_mul {a₁ b₁ c d p q : ℝ}
    (hap : a₁ ≤ p) (hpq : p ≤ q) (hqb : q ≤ b₁) {K : ℝ → ℝ → ℂ} {g : ℝ → ℂ}
    (hK : IsL1ContinuousOnIcc a₁ b₁ c d K) (hg_cont : ContinuousOn g (Set.Icc a₁ b₁)) :
    ContinuousOn (fun ξ₁ : ℝ ↦ ∫ η₁ in p..q, K ξ₁ η₁ * g η₁) (Set.Icc c d) := by
  rcases lt_or_ge d c with hdc | _
  · intro ξ₁ hξ₁; exact False.elim (by linarith [hξ₁.1, hξ₁.2, hdc])
  have hab : a₁ ≤ b₁ := hap.trans (hpq.trans hqb)
  obtain ⟨zg, _, hzg⟩ := isCompact_Icc.exists_isMaxOn ⟨a₁, Set.left_mem_Icc.mpr hab⟩ hg_cont.norm
  set Mg := max ‖g zg‖ 0
  have hMg_pos : 0 < Mg + 1 := by positivity
  have hMg : ∀ η₁ ∈ Set.Icc a₁ b₁, ‖g η₁‖ ≤ Mg := fun η₁ hη₁ ↦
    (isMaxOn_iff.mp hzg η₁ hη₁).trans (le_max_left _ _)
  have hsub : Set.Icc p q ⊆ Set.Icc a₁ b₁ := Set.Icc_subset_Icc hap hqb
  obtain ⟨hK_int, hK_cont⟩ := (isL1ContinuousOnIcc_iff a₁ b₁ c d K).mp hK
  rw [Metric.continuousOn_iff]
  intro ξ₀ hξ₀ ε hε
  obtain ⟨δ, hδ, hlt⟩ := hK_cont ξ₀ hξ₀ (ε / (Mg + 1)) (div_pos hε hMg_pos)
  refine ⟨δ, hδ, fun ξ₁ hξ₁ hdist ↦ ?_⟩
  have hi₁ : IntegrableOn (fun η₁ : ℝ ↦ K ξ₁ η₁ * g η₁) (Set.Icc p q) :=
    ((hK_int ξ₁ hξ₁).mono_set hsub).mul_continuousOn (hg_cont.mono hsub) isCompact_Icc
  have hi₀ : IntegrableOn (fun η₁ : ℝ ↦ K ξ₀ η₁ * g η₁) (Set.Icc p q) :=
    ((hK_int ξ₀ hξ₀).mono_set hsub).mul_continuousOn (hg_cont.mono hsub) isCompact_Icc
  have hdiff_int : IntegrableOn (fun η₁ : ℝ ↦ ‖(K ξ₁ η₁ - K ξ₀ η₁) * g η₁‖) (Set.Icc p q) :=
    IntegrableOn.congr_fun (hi₁.sub hi₀).norm (fun η₁ _ ↦ by simp [sub_mul]) measurableSet_Icc
  have hdom_int : IntegrableOn (fun η₁ : ℝ ↦ (Mg + 1) * ‖K ξ₁ η₁ - K ξ₀ η₁‖) (Set.Icc p q) :=
    (((hK_int ξ₁ hξ₁).sub (hK_int ξ₀ hξ₀)).mono_set hsub).norm.const_mul (Mg + 1)
  have hdom_full : IntegrableOn (fun η₁ : ℝ ↦ (Mg + 1) * ‖K ξ₁ η₁ - K ξ₀ η₁‖) (Set.Icc a₁ b₁) :=
    ((hK_int ξ₁ hξ₁).sub (hK_int ξ₀ hξ₀)).norm.const_mul (Mg + 1)
  rw [dist_eq_norm, intervalIntegral.integral_of_le hpq, intervalIntegral.integral_of_le hpq,
    ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc, ← integral_sub hi₁ hi₀]
  calc ‖∫ η₁ in Set.Icc p q, (K ξ₁ η₁ * g η₁ - K ξ₀ η₁ * g η₁)‖
      ≤ ∫ η₁ in Set.Icc p q, ‖(K ξ₁ η₁ - K ξ₀ η₁) * g η₁‖ := by
        simpa [sub_mul] using norm_integral_le_integral_norm
          (fun η₁ : ℝ ↦ K ξ₁ η₁ * g η₁ - K ξ₀ η₁ * g η₁)
    _ ≤ ∫ η₁ in Set.Icc p q, (Mg + 1) * ‖K ξ₁ η₁ - K ξ₀ η₁‖ := by
        refine setIntegral_mono_on hdiff_int hdom_int measurableSet_Icc fun η₁ hη₁ ↦ ?_
        rw [norm_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right
          ((hMg η₁ (hsub hη₁)).trans (le_add_of_nonneg_right zero_le_one)) (norm_nonneg _)
    _ ≤ ∫ η₁ in Set.Icc a₁ b₁, (Mg + 1) * ‖K ξ₁ η₁ - K ξ₀ η₁‖ :=
        setIntegral_mono_set hdom_full (.of_forall fun _ ↦ by positivity) hsub.eventuallySubset
    _ = (Mg + 1) * ∫ η₁ in Set.Icc a₁ b₁, ‖K ξ₁ η₁ - K ξ₀ η₁‖ := integral_const_mul _ _
    _ < (Mg + 1) * (ε / (Mg + 1)) :=
        mul_lt_mul_of_pos_left (hlt ξ₁ hξ₁ (by simpa [Real.dist_eq] using hdist)) hMg_pos
    _ = ε := mul_div_cancel₀ ε hMg_pos.ne'

/-! ### Interior `[c, d] ⊂ (D.a₁, D.b₁)` Fredholm operator and Theorem 4 -/

/-- Canonical restriction of a function continuous on `[c, d]` to `C(Set.Icc c d, ℂ)`. -/
def restrictIccContinuousMap {c d : ℝ} {f : ℝ → ℂ} (hf : ContinuousOn f (Set.Icc c d)) :
    C(Set.Icc c d, ℂ) :=
  ⟨Set.domRestrict (Set.Icc c d) f, continuousOn_iff_continuous_domRestrict.mp hf⟩

/-- Definitional formula for `restrictIccContinuousMap`. -/
theorem restrictIccContinuousMap_def {c d : ℝ} {f : ℝ → ℂ} (hf : ContinuousOn f (Set.Icc c d)) :
    (restrictIccContinuousMap hf : Set.Icc c d → ℂ) = Set.domRestrict (Set.Icc c d) f := by rfl

@[simp]
theorem restrictIccContinuousMap_apply {c d : ℝ} {f : ℝ → ℂ} (hf : ContinuousOn f (Set.Icc c d))
    (x : Set.Icc c d) : restrictIccContinuousMap hf x = f x.1 := by rfl

/-- Compact `2 × 2` block integral operator on `C(Set.Icc c d, ℂ) × C(Set.Icc c d, ℂ)` with
Lebesgue subtype measure for an interior subinterval `[c, d] ⊂ (D.a₁, D.b₁)`. -/
def interiorFredholmKernelOp (D : VerticalConvexDomain) {α : ℝ}
    (hD : IsLyapunovVerticalDomain D α) (α₁ α₂ : ℂ) (c d : ℝ) (hac : D.a₁ < c) (hdb : d < D.b₁) :
    (C(Set.Icc c d, ℂ) × C(Set.Icc c d, ℂ)) →L[ℂ] (C(Set.Icc c d, ℂ) × C(Set.Icc c d, ℂ)) :=
  block2ComplexKernelCLM ((volume : Measure ℝ).comap (Subtype.val : Set.Icc c d → ℝ))
    (fun x y : Set.Icc c d ↦ fredholmK₁₁ D α₁ α₂ x.1 y.1)
    (fun x y : Set.Icc c d ↦ fredholmK₁₂ D α₁ α₂ x.1 y.1)
    (fun x y : Set.Icc c d ↦ fredholmK₂₁ D α₁ α₂ x.1 y.1)
    (fun x y : Set.Icc c d ↦ fredholmK₂₂ D α₁ α₂ x.1 y.1)
    ((l1_continuousOn_fredholmK₁₁ hD α₁ α₂ hac hdb).to_isComplexL1ContinuousKernel hac hdb)
    ((l1_continuousOn_fredholmK₁₂ hD α₁ α₂ hac hdb).to_isComplexL1ContinuousKernel hac hdb)
    ((l1_continuousOn_fredholmK₂₁ hD α₁ α₂ hac hdb).to_isComplexL1ContinuousKernel hac hdb)
    ((l1_continuousOn_fredholmK₂₂ hD α₁ α₂ hac hdb).to_isComplexL1ContinuousKernel hac hdb)

/-- Fredholm operator `1 + interiorFredholmKernelOp ...` on `C(Set.Icc c d, ℂ) × C(Set.Icc c d, ℂ)`
for `(14)`–`(15)`. -/
def interiorFredholmOp (D : VerticalConvexDomain) {α : ℝ}
    (hD : IsLyapunovVerticalDomain D α) (α₁ α₂ : ℂ) (c d : ℝ) (hac : D.a₁ < c) (hdb : d < D.b₁) :
    (C(Set.Icc c d, ℂ) × C(Set.Icc c d, ℂ)) →L[ℂ] (C(Set.Icc c d, ℂ) × C(Set.Icc c d, ℂ)) :=
  1 + interiorFredholmKernelOp D hD α₁ α₂ c d hac hdb

/-- Definitional formula for `interiorFredholmOp`. -/
theorem interiorFredholmOp_def (D : VerticalConvexDomain) {α : ℝ}
    (hD : IsLyapunovVerticalDomain D α) (α₁ α₂ : ℂ) (c d : ℝ) (hac : D.a₁ < c) (hdb : d < D.b₁) :
    interiorFredholmOp D hD α₁ α₂ c d hac hdb =
      1 + interiorFredholmKernelOp D hD α₁ α₂ c d hac hdb := by rfl

@[simp]
theorem interiorFredholmOp_apply_fst (D : VerticalConvexDomain) {α : ℝ}
    (hD : IsLyapunovVerticalDomain D α) (α₁ α₂ : ℂ) (c d : ℝ) (hac : D.a₁ < c) (hdb : d < D.b₁)
    (u : C(Set.Icc c d, ℂ) × C(Set.Icc c d, ℂ)) (x : Set.Icc c d) :
    (interiorFredholmOp D hD α₁ α₂ c d hac hdb u).1 x = u.1 x +
      (∫ y : Set.Icc c d, fredholmK₁₁ D α₁ α₂ x.1 y.1 * u.1 y
          ∂((volume : Measure ℝ).comap (Subtype.val : Set.Icc c d → ℝ))) +
      (∫ y : Set.Icc c d, fredholmK₁₂ D α₁ α₂ x.1 y.1 * u.2 y
          ∂((volume : Measure ℝ).comap (Subtype.val : Set.Icc c d → ℝ))) := by
  simp only [interiorFredholmOp, interiorFredholmKernelOp, add_apply,
    one_apply_eq_self, Prod.fst_add, ContinuousMap.add_apply,
    block2ComplexKernelCLM_apply_fst, complexKernelCLM_apply, add_assoc]

@[simp]
theorem interiorFredholmOp_apply_snd (D : VerticalConvexDomain) {α : ℝ}
    (hD : IsLyapunovVerticalDomain D α) (α₁ α₂ : ℂ) (c d : ℝ) (hac : D.a₁ < c) (hdb : d < D.b₁)
    (u : C(Set.Icc c d, ℂ) × C(Set.Icc c d, ℂ)) (x : Set.Icc c d) :
    (interiorFredholmOp D hD α₁ α₂ c d hac hdb u).2 x = u.2 x +
      (∫ y : Set.Icc c d, fredholmK₂₁ D α₁ α₂ x.1 y.1 * u.1 y
          ∂((volume : Measure ℝ).comap (Subtype.val : Set.Icc c d → ℝ))) +
      (∫ y : Set.Icc c d, fredholmK₂₂ D α₁ α₂ x.1 y.1 * u.2 y
          ∂((volume : Measure ℝ).comap (Subtype.val : Set.Icc c d → ℝ))) := by
  simp only [interiorFredholmOp, interiorFredholmKernelOp, add_apply,
    one_apply_eq_self, Prod.snd_add, ContinuousMap.add_apply,
    block2ComplexKernelCLM_apply_snd, complexKernelCLM_apply, add_assoc]

/-- Compactness of `interiorFredholmKernelOp` on `C(Set.Icc c d, ℂ) × C(Set.Icc c d, ℂ)`. -/
theorem isCompactOperator_interiorFredholmKernelOp (D : VerticalConvexDomain) {α : ℝ}
    (hD : IsLyapunovVerticalDomain D α) (α₁ α₂ : ℂ) (c d : ℝ) (hac : D.a₁ < c) (hdb : d < D.b₁) :
    IsCompactOperator (interiorFredholmKernelOp D hD α₁ α₂ c d hac hdb) :=
  isCompactOperator_block2ComplexKernelCLM _ _ _ _ _ _ _ _ _

/-- Fredholm property of `interiorFredholmOp` on `C(Set.Icc c d, ℂ) × C(Set.Icc c d, ℂ)`. -/
theorem isFredholm_interiorFredholmOp (D : VerticalConvexDomain) {α : ℝ}
    (hD : IsLyapunovVerticalDomain D α) (α₁ α₂ : ℂ) (c d : ℝ) (hac : D.a₁ < c) (hdb : d < D.b₁) :
    ContinuousLinearMap.IsFredholm (interiorFredholmOp D hD α₁ α₂ c d hac hdb) :=
  isFredholm_one_add_block2ComplexKernelCLM _ _ _ _ _ _ _ _ _

/-- Zero Fredholm index of `interiorFredholmOp` on `C(Set.Icc c d, ℂ) × C(Set.Icc c d, ℂ)`. -/
theorem index_interiorFredholmOp_eq_zero (D : VerticalConvexDomain) {α : ℝ}
    (hD : IsLyapunovVerticalDomain D α) (α₁ α₂ : ℂ) (c d : ℝ) (hac : D.a₁ < c) (hdb : d < D.b₁) :
    (interiorFredholmOp D hD α₁ α₂ c d hac hdb).index = 0 :=
  index_one_add_block2ComplexKernelCLM _ _ _ _ _ _ _ _ _

/-- First-row outer-collar integral on `[D.a₁, c] ∪ [d, D.b₁]`. -/
def interiorFredholmCollar₁ (D : VerticalConvexDomain) (α₁ α₂ : ℂ) (c d : ℝ)
    (u₁ u₂ : ℝ → ℂ) (ξ₁ : ℝ) : ℂ :=
  (∫ η₁ in D.a₁..c, (fredholmK₁₁ D α₁ α₂ ξ₁ η₁ * u₁ η₁ +
      fredholmK₁₂ D α₁ α₂ ξ₁ η₁ * u₂ η₁)) +
    ∫ η₁ in d..D.b₁, (fredholmK₁₁ D α₁ α₂ ξ₁ η₁ * u₁ η₁ +
      fredholmK₁₂ D α₁ α₂ ξ₁ η₁ * u₂ η₁)

/-- Second-row outer-collar integral on `[D.a₁, c] ∪ [d, D.b₁]`. -/
def interiorFredholmCollar₂ (D : VerticalConvexDomain) (α₁ α₂ : ℂ) (c d : ℝ)
    (u₁ u₂ : ℝ → ℂ) (ξ₁ : ℝ) : ℂ :=
  (∫ η₁ in D.a₁..c, (fredholmK₂₁ D α₁ α₂ ξ₁ η₁ * u₁ η₁ +
      fredholmK₂₂ D α₁ α₂ ξ₁ η₁ * u₂ η₁)) +
    ∫ η₁ in d..D.b₁, (fredholmK₂₁ D α₁ α₂ ξ₁ η₁ * u₁ η₁ +
      fredholmK₂₂ D α₁ α₂ ξ₁ η₁ * u₂ η₁)

@[simp]
theorem interiorFredholmCollar₁_apply (D : VerticalConvexDomain) (α₁ α₂ : ℂ) (c d : ℝ)
    (u₁ u₂ : ℝ → ℂ) (ξ₁ : ℝ) :
    interiorFredholmCollar₁ D α₁ α₂ c d u₁ u₂ ξ₁ =
      (∫ η₁ in D.a₁..c, (fredholmK₁₁ D α₁ α₂ ξ₁ η₁ * u₁ η₁ +
          fredholmK₁₂ D α₁ α₂ ξ₁ η₁ * u₂ η₁)) +
        ∫ η₁ in d..D.b₁, (fredholmK₁₁ D α₁ α₂ ξ₁ η₁ * u₁ η₁ +
          fredholmK₁₂ D α₁ α₂ ξ₁ η₁ * u₂ η₁) := by rfl

@[simp]
theorem interiorFredholmCollar₂_apply (D : VerticalConvexDomain) (α₁ α₂ : ℂ) (c d : ℝ)
    (u₁ u₂ : ℝ → ℂ) (ξ₁ : ℝ) :
    interiorFredholmCollar₂ D α₁ α₂ c d u₁ u₂ ξ₁ =
      (∫ η₁ in D.a₁..c, (fredholmK₂₁ D α₁ α₂ ξ₁ η₁ * u₁ η₁ +
          fredholmK₂₂ D α₁ α₂ ξ₁ η₁ * u₂ η₁)) +
        ∫ η₁ in d..D.b₁, (fredholmK₂₁ D α₁ α₂ ξ₁ η₁ * u₁ η₁ +
          fredholmK₂₂ D α₁ α₂ ξ₁ η₁ * u₂ η₁) := by rfl

private lemma continuousOn_collar_row {a₁ b₁ c d : ℝ} {K₁ K₂ : ℝ → ℝ → ℂ} {u₁ u₂ : ℝ → ℂ}
    (hac : a₁ < c) (hdb : d < b₁) (hK₁ : IsL1ContinuousOnIcc a₁ b₁ c d K₁)
    (hK₂ : IsL1ContinuousOnIcc a₁ b₁ c d K₂)
    (hu₁ : ContinuousOn u₁ (Set.Icc a₁ b₁)) (hu₂ : ContinuousOn u₂ (Set.Icc a₁ b₁)) :
    ContinuousOn (fun ξ₁ : ℝ ↦
      (∫ η₁ in a₁..c, (K₁ ξ₁ η₁ * u₁ η₁ + K₂ ξ₁ η₁ * u₂ η₁)) +
        ∫ η₁ in d..b₁, (K₁ ξ₁ η₁ * u₁ η₁ + K₂ ξ₁ η₁ * u₂ η₁)) (Set.Icc c d) := by
  rcases lt_or_ge d c with hdc | hcd
  · intro ξ₁ hξ₁; exact False.elim (by linarith [hξ₁.1, hξ₁.2, hdc])
  have hcL1 := hK₁.continuousOn_intervalIntegral_mul le_rfl hac.le (hcd.trans hdb.le) hu₁
  have hcL2 := hK₂.continuousOn_intervalIntegral_mul le_rfl hac.le (hcd.trans hdb.le) hu₂
  have hcR1 := hK₁.continuousOn_intervalIntegral_mul (hac.le.trans hcd) hdb.le le_rfl hu₁
  have hcR2 := hK₂.continuousOn_intervalIntegral_mul (hac.le.trans hcd) hdb.le le_rfl hu₂
  refine ((hcL1.add hcL2).add (hcR1.add hcR2)).congr fun ξ₁ hξ₁ ↦ ?_
  have h1 := intervalIntegrable_mul_of_l1 le_rfl hac.le (hcd.trans hdb.le)
    (hK₁.integrableOn hξ₁) hu₁
  have h2 := intervalIntegrable_mul_of_l1 le_rfl hac.le (hcd.trans hdb.le)
    (hK₂.integrableOn hξ₁) hu₂
  have h3 := intervalIntegrable_mul_of_l1 (hac.le.trans hcd) hdb.le le_rfl
    (hK₁.integrableOn hξ₁) hu₁
  have h4 := intervalIntegrable_mul_of_l1 (hac.le.trans hcd) hdb.le le_rfl
    (hK₂.integrableOn hξ₁) hu₂
  simp only [Pi.add_apply]
  rw [intervalIntegral.integral_add h1 h2, intervalIntegral.integral_add h3 h4]

private lemma comap_subtype_integral_mul_eq_interval {c d : ℝ} (hcd : c ≤ d)
    (K : ℝ → ℝ → ℂ) (g : ℝ → ℂ) (x : Set.Icc c d) :
    (∫ y : Set.Icc c d, K x.1 y.1 * g y.1
        ∂((volume : Measure ℝ).comap (Subtype.val : Set.Icc c d → ℝ))) =
      ∫ η₁ in c..d, K x.1 η₁ * g η₁ := by
  have heq : (∫ y : Set.Icc c d, K x.1 y.1 * g y.1
        ∂((volume : Measure ℝ).comap (Subtype.val : Set.Icc c d → ℝ))) =
      ∫ η₁ in Set.Icc c d, K x.1 η₁ * g η₁ :=
    MeasureTheory.integral_subtype_comap measurableSet_Icc (fun η₁ : ℝ ↦ K x.1 η₁ * g η₁)
  rw [heq, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hcd]

/-- On every compact interior subinterval `[c, d] ⊂ (D.a₁, D.b₁)`, any classical BVP solution
`u` satisfies the `2 × 2` operator equation `interiorFredholmOp ... (u₁|_{[c,d]}, u₂|_{[c,d]}) =`
`(fredholmRHS₁ - collar₁, fredholmRHS₂ - collar₂)` with continuous right-hand sides on `[c, d]`. -/
theorem fredholm_interior_system_of_bvp {D : VerticalConvexDomain} {α : ℝ}
    (hD : IsLyapunovVerticalDomain D α) {α₁ α₂ : ℂ} (hα₁ : α₁ ≠ 0) (hα₂ : α₂ ≠ 0)
    {φ₁ φ₂ : ℝ → ℂ} (hφ₁ : ContDiffOn ℝ 1 φ₁ (Set.Icc D.a₁ D.b₁))
    (hφ₂ : ContDiffOn ℝ 1 φ₂ (Set.Icc D.a₁ D.b₁))
    (hφ₁_end : φ₁ D.a₁ = 0 ∧ φ₁ D.b₁ = 0) (hφ₂_end : φ₂ D.a₁ = 0 ∧ φ₂ D.b₁ = 0)
    {u : ℂ → ℂ} (hbvp : SatisfiesBVP D α₁ α₂ φ₁ φ₂ u)
    {c d : ℝ} (hac : D.a₁ < c) (hdb : d < D.b₁) :
    let u₁ : ℝ → ℂ := fun x ↦ u (D.lowerGraph x)
    let u₂ : ℝ → ℂ := fun x ↦ u (D.upperGraph x)
    let u₁_cd : C(Set.Icc c d, ℂ) := restrictIccContinuousMap
      ((bvp_traces_continuousOn hbvp.1).1.mono (Set.Icc_subset_Icc hac.le hdb.le))
    let u₂_cd : C(Set.Icc c d, ℂ) := restrictIccContinuousMap
      ((bvp_traces_continuousOn hbvp.1).2.mono (Set.Icc_subset_Icc hac.le hdb.le))
    let T := interiorFredholmOp D hD α₁ α₂ c d hac hdb
    ContinuousOn (fun ξ₁ : ℝ ↦
        fredholmRHS₁ D α₁ α₂ φ₁ φ₂ ξ₁ - interiorFredholmCollar₁ D α₁ α₂ c d u₁ u₂ ξ₁)
        (Set.Icc c d) ∧
      ContinuousOn (fun ξ₁ : ℝ ↦
        fredholmRHS₂ D α₁ α₂ φ₁ φ₂ ξ₁ - interiorFredholmCollar₂ D α₁ α₂ c d u₁ u₂ ξ₁)
        (Set.Icc c d) ∧
      ∀ ξ₁ : Set.Icc c d,
        (T (u₁_cd, u₂_cd)).1 ξ₁ = fredholmRHS₁ D α₁ α₂ φ₁ φ₂ ξ₁.1 -
            interiorFredholmCollar₁ D α₁ α₂ c d u₁ u₂ ξ₁.1 ∧
          (T (u₁_cd, u₂_cd)).2 ξ₁ = fredholmRHS₂ D α₁ α₂ φ₁ φ₂ ξ₁.1 -
            interiorFredholmCollar₂ D α₁ α₂ c d u₁ u₂ ξ₁.1 := by
  intro u₁ u₂ u₁_cd u₂_cd T
  obtain ⟨hu₁_cont, hu₂_cont⟩ := bvp_traces_continuousOn hbvp.1
  have hk11 := l1_continuousOn_fredholmK₁₁ hD α₁ α₂ hac hdb
  have hk12 := l1_continuousOn_fredholmK₁₂ hD α₁ α₂ hac hdb
  have hk21 := l1_continuousOn_fredholmK₂₁ hD α₁ α₂ hac hdb
  have hk22 := l1_continuousOn_fredholmK₂₂ hD α₁ α₂ hac hdb
  have hc_r1 := continuousOn_fredholmRHS₁ hD α₁ α₂ hφ₁ hφ₂ hφ₁_end hφ₂_end hac hdb
  have hc_r2 := continuousOn_fredholmRHS₂ hD α₁ α₂ hφ₁ hφ₂ hφ₁_end hφ₂_end hac hdb
  have hc_col1 : ContinuousOn (interiorFredholmCollar₁ D α₁ α₂ c d u₁ u₂) (Set.Icc c d) :=
    continuousOn_collar_row hac hdb hk11 hk12 hu₁_cont hu₂_cont
  have hc_col2 : ContinuousOn (interiorFredholmCollar₂ D α₁ α₂ c d u₁ u₂) (Set.Icc c d) :=
    continuousOn_collar_row hac hdb hk21 hk22 hu₁_cont hu₂_cont
  refine ⟨hc_r1.sub hc_col1, hc_r2.sub hc_col2, fun ξ₁ ↦ ?_⟩
  have hcd : c ≤ d := ξ₁.2.1.trans ξ₁.2.2
  have hξ_oo : ξ₁.1 ∈ Set.Ioo D.a₁ D.b₁ := ⟨hac.trans_le ξ₁.2.1, ξ₁.2.2.trans_lt hdb⟩
  obtain ⟨hs1, hs2⟩ := fredholm_system_of_bvp hD hα₁ hα₂ hφ₁ hφ₂ hbvp hξ_oo
  have hsplit : ∀ {K₁ K₂ : ℝ → ℝ → ℂ},
      IntegrableOn (K₁ ξ₁.1) (Set.Icc D.a₁ D.b₁) →
      IntegrableOn (K₂ ξ₁.1) (Set.Icc D.a₁ D.b₁) →
      (∫ η₁ in D.a₁..D.b₁, (K₁ ξ₁.1 η₁ * u₁ η₁ + K₂ ξ₁.1 η₁ * u₂ η₁)) =
        (∫ η₁ in c..d, K₁ ξ₁.1 η₁ * u₁ η₁) + (∫ η₁ in c..d, K₂ ξ₁.1 η₁ * u₂ η₁) +
          ((∫ η₁ in D.a₁..c, (K₁ ξ₁.1 η₁ * u₁ η₁ + K₂ ξ₁.1 η₁ * u₂ η₁)) +
            ∫ η₁ in d..D.b₁, (K₁ ξ₁.1 η₁ * u₁ η₁ + K₂ ξ₁.1 η₁ * u₂ η₁)) := by
    intro K₁ K₂ hK1 hK2
    have hL1 := intervalIntegrable_mul_of_l1 le_rfl hac.le (hcd.trans hdb.le) hK1 hu₁_cont
    have hL2 := intervalIntegrable_mul_of_l1 le_rfl hac.le (hcd.trans hdb.le) hK2 hu₂_cont
    have hM1 := intervalIntegrable_mul_of_l1 hac.le hcd hdb.le hK1 hu₁_cont
    have hM2 := intervalIntegrable_mul_of_l1 hac.le hcd hdb.le hK2 hu₂_cont
    have hR1 := intervalIntegrable_mul_of_l1 (hac.le.trans hcd) hdb.le le_rfl hK1 hu₁_cont
    have hR2 := intervalIntegrable_mul_of_l1 (hac.le.trans hcd) hdb.le le_rfl hK2 hu₂_cont
    have h1 := intervalIntegral.integral_add_adjacent_intervals (hL1.add hL2) (hM1.add hM2)
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      ((hL1.add hL2).trans (hM1.add hM2)) (hR1.add hR2)
    rw [← h1] at h2
    rw [← h2, intervalIntegral.integral_add hM1 hM2]
    ring
  have hcom11 := comap_subtype_integral_mul_eq_interval hcd (fredholmK₁₁ D α₁ α₂) u₁ ξ₁
  have hcom12 := comap_subtype_integral_mul_eq_interval hcd (fredholmK₁₂ D α₁ α₂) u₂ ξ₁
  have hcom21 := comap_subtype_integral_mul_eq_interval hcd (fredholmK₂₁ D α₁ α₂) u₁ ξ₁
  have hcom22 := comap_subtype_integral_mul_eq_interval hcd (fredholmK₂₂ D α₁ α₂) u₂ ξ₁
  refine ⟨?_, ?_⟩
  · dsimp only [T]
    rw [interiorFredholmOp_apply_fst]
    simp only [u₁_cd, u₂_cd, restrictIccContinuousMap_apply]
    rw [hcom11, hcom12]
    have hs1' := hsplit (hk11.integrableOn ξ₁.2) (hk12.integrableOn ξ₁.2)
    dsimp only [u₁, u₂] at hs1' ⊢
    rw [hs1'] at hs1
    rw [interiorFredholmCollar₁_apply]
    linear_combination hs1
  · dsimp only [T]
    rw [interiorFredholmOp_apply_snd]
    simp only [u₁_cd, u₂_cd, restrictIccContinuousMap_apply]
    rw [hcom21, hcom22]
    have hs2' := hsplit (hk21.integrableOn ξ₁.2) (hk22.integrableOn ξ₁.2)
    dsimp only [u₁, u₂] at hs2' ⊢
    rw [hs2'] at hs2
    rw [interiorFredholmCollar₂_apply]
    linear_combination hs2

/-- **Theorem 4** of `arXiv:0807.1697v1`: on a Lyapunov vertical domain `D`, whenever `α₁, α₂ ≠ 0`
and `φ₁, φ₂` are `C¹` on `[D.a₁, D.b₁]` vanishing at the endpoints `D.a₁, D.b₁`, on every compact
interior subinterval `[c, d] ⊂ (D.a₁, D.b₁)`:
1. The `2 × 2` interior integral operator `interiorFredholmKernelOp` is compact on
   `C(Set.Icc c d, ℂ) × C(Set.Icc c d, ℂ)`.
2. `interiorFredholmOp = 1 + interiorFredholmKernelOp` is a Fredholm operator of index `0`
   (with Fredholm alternative `Bijective ↔ Injective` and `Bijective ↔ Surjective`).
3. Every classical solution `u` of `(1)–(2)` reduces to the Fredholm equation for `(u₁, u₂)`
   with continuous collar-adjusted right-hand sides on `[c, d]`. -/
theorem theorem_four_fredholm_property {D : VerticalConvexDomain} {α : ℝ}
    (hD : IsLyapunovVerticalDomain D α) {α₁ α₂ : ℂ} (hα₁ : α₁ ≠ 0) (hα₂ : α₂ ≠ 0)
    {φ₁ φ₂ : ℝ → ℂ} (hφ₁ : ContDiffOn ℝ 1 φ₁ (Set.Icc D.a₁ D.b₁))
    (hφ₂ : ContDiffOn ℝ 1 φ₂ (Set.Icc D.a₁ D.b₁))
    (hφ₁_end : φ₁ D.a₁ = 0 ∧ φ₁ D.b₁ = 0) (hφ₂_end : φ₂ D.a₁ = 0 ∧ φ₂ D.b₁ = 0)
    {c d : ℝ} (hac : D.a₁ < c) (hdb : d < D.b₁) :
    let T := interiorFredholmOp D hD α₁ α₂ c d hac hdb
    IsCompactOperator (interiorFredholmKernelOp D hD α₁ α₂ c d hac hdb) ∧
      ContinuousLinearMap.IsFredholm T ∧
      T.index = 0 ∧
      (Function.Bijective T ↔ Function.Injective T) ∧
      (Function.Bijective T ↔ Function.Surjective T) ∧
      IsL1ContinuousOnIcc D.a₁ D.b₁ c d (fredholmK₁₁ D α₁ α₂) ∧
      IsL1ContinuousOnIcc D.a₁ D.b₁ c d (fredholmK₁₂ D α₁ α₂) ∧
      IsL1ContinuousOnIcc D.a₁ D.b₁ c d (fredholmK₂₁ D α₁ α₂) ∧
      IsL1ContinuousOnIcc D.a₁ D.b₁ c d (fredholmK₂₂ D α₁ α₂) ∧
      ContinuousOn (fredholmRHS₁ D α₁ α₂ φ₁ φ₂) (Set.Icc c d) ∧
      ContinuousOn (fredholmRHS₂ D α₁ α₂ φ₁ φ₂) (Set.Icc c d) ∧
      ∀ {u : ℂ → ℂ} (hbvp : SatisfiesBVP D α₁ α₂ φ₁ φ₂ u),
        let u₁ : ℝ → ℂ := fun x ↦ u (D.lowerGraph x)
        let u₂ : ℝ → ℂ := fun x ↦ u (D.upperGraph x)
        let u₁_cd : C(Set.Icc c d, ℂ) := restrictIccContinuousMap
          ((bvp_traces_continuousOn hbvp.1).1.mono (Set.Icc_subset_Icc hac.le hdb.le))
        let u₂_cd : C(Set.Icc c d, ℂ) := restrictIccContinuousMap
          ((bvp_traces_continuousOn hbvp.1).2.mono (Set.Icc_subset_Icc hac.le hdb.le))
        ContinuousOn (fun ξ₁ : ℝ ↦
            fredholmRHS₁ D α₁ α₂ φ₁ φ₂ ξ₁ - interiorFredholmCollar₁ D α₁ α₂ c d u₁ u₂ ξ₁)
            (Set.Icc c d) ∧
          ContinuousOn (fun ξ₁ : ℝ ↦
            fredholmRHS₂ D α₁ α₂ φ₁ φ₂ ξ₁ - interiorFredholmCollar₂ D α₁ α₂ c d u₁ u₂ ξ₁)
            (Set.Icc c d) ∧
          ∀ ξ₁ : Set.Icc c d,
            (T (u₁_cd, u₂_cd)).1 ξ₁ = fredholmRHS₁ D α₁ α₂ φ₁ φ₂ ξ₁.1 -
                interiorFredholmCollar₁ D α₁ α₂ c d u₁ u₂ ξ₁.1 ∧
              (T (u₁_cd, u₂_cd)).2 ξ₁ = fredholmRHS₂ D α₁ α₂ φ₁ φ₂ ξ₁.1 -
                interiorFredholmCollar₂ D α₁ α₂ c d u₁ u₂ ξ₁.1 := by
  intro T
  have hfred : ContinuousLinearMap.IsFredholm T :=
    isFredholm_interiorFredholmOp D hD α₁ α₂ c d hac hdb
  have hidx : T.index = 0 := index_interiorFredholmOp_eq_zero D hD α₁ α₂ c d hac hdb
  have : T.range.CoFG := hfred.finite_coker
  refine ⟨isCompactOperator_interiorFredholmKernelOp D hD α₁ α₂ c d hac hdb,
    hfred, hidx,
    ⟨fun h ↦ h.1, fun hinj ↦
      ContinuousLinearMap.bijective_of_injective_of_index_eq_zero T hinj hidx⟩,
    ⟨fun h ↦ h.2, fun hsurj ↦ ContinuousLinearMap.bijective_of_surjective_of_index_eq_zero
      T hfred.finite_ker hsurj hidx⟩,
    l1_continuousOn_fredholmK₁₁ hD α₁ α₂ hac hdb,
    l1_continuousOn_fredholmK₁₂ hD α₁ α₂ hac hdb,
    l1_continuousOn_fredholmK₂₁ hD α₁ α₂ hac hdb,
    l1_continuousOn_fredholmK₂₂ hD α₁ α₂ hac hdb,
    continuousOn_fredholmRHS₁ hD α₁ α₂ hφ₁ hφ₂ hφ₁_end hφ₂_end hac hdb,
    continuousOn_fredholmRHS₂ hD α₁ α₂ hφ₁ hφ₂ hφ₁_end hφ₂_end hac hdb,
    fun {u} hbvp ↦ fredholm_interior_system_of_bvp hD hα₁ hα₂ hφ₁ hφ₂ hφ₁_end hφ₂_end hbvp hac
      hdb⟩

/-! ### Corner-endpoint non-integrability witness on `unitDiscDomain` -/

/-- On `unitDiscDomain`, the off-diagonal boundary kernel at the corner endpoint `ξ₁ = -1` fails
to be integrable on `[-1, 1]`, because `graphK2Ker γ₂ (lowerGraph (-1)) η₁` behaves like
`c (η₁ + 1)⁻¹` as `η₁ → -1⁺` (explaining why Theorem 4 holds on interior `[c, d] ⊂ (-1, 1)`
rather than on the closed endpoint interval `[-1, 1]`). -/
theorem not_integrableOn_graphK2Ker_unitDisc_neg_one :
    ¬ IntegrableOn (fun η₁ : ℝ ↦ graphK2Ker unitDiscDomain.γ₂ (unitDiscDomain.lowerGraph (-1)) η₁)
      (Set.Icc (-1 : ℝ) 1) := by
  intro hint
  have hint_ioc : IntegrableOn
      (fun η₁ : ℝ ↦ ‖graphK2Ker unitDiscDomain.γ₂ (unitDiscDomain.lowerGraph (-1)) η₁‖)
      (Set.Ioc (-1 : ℝ) 0) :=
    IntegrableOn.mono_set hint.norm
      (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc le_rfl (by norm_num)))
  have hbd : ∀ η₁ ∈ Set.Ioc (-1 : ℝ) 0,
      (4 * Real.pi)⁻¹ * (η₁ + 1)⁻¹ ≤
        ‖graphK2Ker unitDiscDomain.γ₂ (unitDiscDomain.lowerGraph (-1)) η₁‖ := by
    intro η₁ hη₁
    have hη_gt : -1 < η₁ := hη₁.1
    have hη_le : η₁ ≤ 0 := hη₁.2
    have hp1 : 0 < η₁ + 1 := by linarith
    have hm1 : 0 < 1 - η₁ := by linarith
    have h1_sq : 0 < 1 - η₁ ^ 2 := by nlinarith
    have hderiv_γ₂ : deriv unitDiscDomain.γ₂ η₁ = -η₁ / Real.sqrt (1 - η₁ ^ 2) := by
      have h1 : HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2) (-2 * η₁) η₁ := by
        refine ((hasDerivAt_const η₁ (1 : ℝ)).sub ((hasDerivAt_id η₁).pow 2)).congr_deriv ?_
        simp [mul_comm]
      have h2 := (h1.sqrt h1_sq.ne').deriv
      have hsq_ne : Real.sqrt (1 - η₁ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h1_sq).ne'
      change deriv (fun t : ℝ ↦ Real.sqrt (1 - t ^ 2)) η₁ = _
      rw [h2]; field_simp [hsq_ne]
    have hnorm_diff : ‖((⟨η₁, unitDiscDomain.γ₂ η₁⟩ - unitDiscDomain.lowerGraph (-1) : ℂ).im : ℂ) +
        Complex.I * ((⟨η₁, unitDiscDomain.γ₂ η₁⟩ - unitDiscDomain.lowerGraph (-1) : ℂ).re : ℂ)‖ =
        Real.sqrt (2 * (η₁ + 1)) := by
      have hre : (⟨η₁, unitDiscDomain.γ₂ η₁⟩ - unitDiscDomain.lowerGraph (-1) : ℂ).re =
          η₁ + 1 := by simp
      have him : (⟨η₁, unitDiscDomain.γ₂ η₁⟩ - unitDiscDomain.lowerGraph (-1) : ℂ).im =
          Real.sqrt (1 - η₁ ^ 2) := by simp
      rw [hre, him, Complex.norm_def, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        zero_mul, Complex.ofReal_im, sub_zero, mul_zero, add_zero, Complex.add_im, Complex.mul_im,
        one_mul, zero_add]
      congr 1
      rw [← sq, ← sq, Real.sq_sqrt h1_sq.le]
      ring
    have hnorm_jac : ‖1 - Complex.I * ((deriv unitDiscDomain.γ₂ η₁ : ℝ) : ℂ)‖ =
        (Real.sqrt (1 - η₁ ^ 2))⁻¹ := by
      rw [hderiv_γ₂, Complex.norm_def, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.I_re, Complex.ofReal_re,
        zero_mul, Complex.I_im, Complex.ofReal_im, one_mul, mul_zero, sub_self, sub_zero,
        Complex.sub_im, Complex.one_im, Complex.mul_im, zero_add]
      rw [← Real.sqrt_inv]
      congr 1
      have hsq_ne : 1 - η₁ ^ 2 ≠ 0 := h1_sq.ne'
      have hsqrt_sq : Real.sqrt (1 - η₁ ^ 2) ^ 2 = 1 - η₁ ^ 2 := Real.sq_sqrt h1_sq.le
      field_simp [hsq_ne]
      rw [hsqrt_sq]
      ring
    have hnorm_ker : ‖graphK2Ker unitDiscDomain.γ₂ (unitDiscDomain.lowerGraph (-1)) η₁‖ =
        (2 * Real.pi)⁻¹ * (Real.sqrt (2 * (1 - η₁)) * (η₁ + 1))⁻¹ := by
      rw [graphK2Ker_apply, norm_mul, fundamentalKernelDeriv2C_apply, norm_mul, norm_inv, norm_inv,
        show ‖(2 * Real.pi : ℂ)‖ = 2 * Real.pi by
          rw [show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
            Complex.norm_real, Real.norm_of_nonneg (by positivity)],
        hnorm_diff, hnorm_jac, mul_assoc, ← mul_inv, ← Real.sqrt_mul (by positivity)]
      congr 2
      have heq : 2 * (η₁ + 1) * (1 - η₁ ^ 2) = 2 * (1 - η₁) * (η₁ + 1) ^ 2 := by ring
      rw [heq, Real.sqrt_mul (by positivity), Real.sqrt_sq hp1.le]
    have hsqrt_lt : Real.sqrt (2 * (1 - η₁)) ≤ 2 := by
      have hlt : 2 * (1 - η₁) ≤ 4 := by linarith
      calc Real.sqrt (2 * (1 - η₁)) ≤ Real.sqrt 4 := Real.sqrt_le_sqrt hlt
        _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    have hprod_le : Real.sqrt (2 * (1 - η₁)) * (η₁ + 1) ≤ 2 * (η₁ + 1) :=
      mul_le_mul_of_nonneg_right hsqrt_lt hp1.le
    have hpos_prod : 0 < Real.sqrt (2 * (1 - η₁)) * (η₁ + 1) :=
      mul_pos (Real.sqrt_pos.mpr (by positivity)) hp1
    have hinv_ge : (2 * (η₁ + 1))⁻¹ ≤ (Real.sqrt (2 * (1 - η₁)) * (η₁ + 1))⁻¹ :=
      inv_anti₀ hpos_prod hprod_le
    rw [hnorm_ker]
    calc (4 * Real.pi)⁻¹ * (η₁ + 1)⁻¹
        = (2 * Real.pi)⁻¹ * (2 * (η₁ + 1))⁻¹ := by field_simp; ring
      _ ≤ (2 * Real.pi)⁻¹ * (Real.sqrt (2 * (1 - η₁)) * (η₁ + 1))⁻¹ :=
          mul_le_mul_of_nonneg_left hinv_ge (by positivity)
  have hint_inv_shift : IntegrableOn (fun η₁ : ℝ ↦ (η₁ + 1)⁻¹) (Set.Ioc (-1 : ℝ) 0) := by
    have hint_scaled : IntegrableOn (fun η₁ : ℝ ↦ (4 * Real.pi)⁻¹ * (η₁ + 1)⁻¹)
        (Set.Ioc (-1 : ℝ) 0) := by
      refine hint_ioc.mono'
        ((measurable_const.mul ((measurable_id.add_const 1).inv)).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with η₁ hη₁
      have hpos : 0 ≤ (4 * Real.pi)⁻¹ * (η₁ + 1)⁻¹ :=
        mul_nonneg (by positivity) (inv_nonneg.mpr (by linarith [hη₁.1]))
      rw [Real.norm_of_nonneg hpos]
      exact hbd η₁ hη₁
    refine IntegrableOn.congr_fun (hint_scaled.const_mul (4 * Real.pi)) (fun η₁ _ ↦ ?_)
      measurableSet_Ioc
    rw [← mul_assoc, mul_inv_cancel₀ (by positivity : 4 * Real.pi ≠ 0), one_mul]
  have hint_inv_01 : IntegrableOn (fun t : ℝ ↦ t⁻¹) (Set.Ioc (0 : ℝ) 1) := by
    have hmap : MeasurePreserving (fun t : ℝ ↦ t - 1) volume volume :=
      measurePreserving_sub_right volume 1
    have himg : (fun t : ℝ ↦ t - 1) ⁻¹' Set.Ioc (-1 : ℝ) 0 = Set.Ioc (0 : ℝ) 1 := by
      ext t; simp only [Set.mem_preimage, Set.mem_Ioc]
      constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
    have hc := (hmap.integrableOn_comp_preimage (Homeomorph.subRight 1).measurableEmbedding
      (s := Set.Ioc (-1 : ℝ) 0)).2 hint_inv_shift
    rw [himg] at hc
    exact hc.congr_fun (fun t _ ↦ by simp) measurableSet_Ioc
  have hii : IntervalIntegrable (fun t : ℝ ↦ t⁻¹) volume (0 : ℝ) 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2 hint_inv_01
  rw [intervalIntegrable_inv_iff] at hii
  rcases hii with h0 | hmem
  · norm_num at h0
  · exact hmem (by simp)

/-! ### Joint non-vacuity witness on `unitDiscDomain` -/

/-- Non-trivial polynomial classical solution `u(z) = (star z ^ 2 - 1) ^ 3` on `unitDiscDomain`. -/
def uWitness (z : ℂ) : ℂ := (star z ^ 2 - 1) ^ 3

/-- Definitional formula for `uWitness`. -/
theorem uWitness_def (z : ℂ) : uWitness z = (star z ^ 2 - 1) ^ 3 := by rfl

@[simp]
theorem uWitness_apply (z : ℂ) : uWitness z = (star z ^ 2 - 1) ^ 3 := by rfl

private lemma hasFDerivAt_uWitness (z : ℂ) :
    HasFDerivAt uWitness
      ((6 * star z * (star z ^ 2 - 1) ^ 2) • Complex.conjCLE.toContinuousLinearMap) z := by
  let g : ℂ → ℂ := fun w ↦ (w ^ 2 - 1) ^ 3
  have hg : HasDerivAt g (3 * (star z ^ 2 - 1) ^ 2 * (2 * star z)) (star z) := by
    have h1 : HasDerivAt (fun w : ℂ ↦ w ^ 2 - 1) (2 * star z) (star z) := by
      simpa using ((hasDerivAt_pow 2 (star z)).sub_const (1 : ℂ))
    exact (h1.pow 3).congr_deriv (by ring)
  have hcomp := (hg.hasFDerivAt.restrictScalars ℝ).comp z
    Complex.conjCLE.toContinuousLinearMap.hasFDerivAt
  refine hcomp.congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearMap.toSpanSingleton_apply, ContinuousLinearEquiv.coe_coe, smul_apply,
    smul_eq_mul]
  ring

private lemma derivX2_uWitness (z : ℂ) :
    derivX2 uWitness z = -6 * Complex.I * star z * (star z ^ 2 - 1) ^ 2 := by
  rw [derivX2_apply, (hasFDerivAt_uWitness z).fderiv, smul_apply,
    smul_eq_mul, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, Complex.conj_I]
  ring

private lemma isCompositeSolution_uWitness : IsCompositeSolution unitDiscDomain uWitness := by
  have hu_cont : ContDiff ℝ 2 uWitness :=
    ((Complex.conjCLE.toContinuousLinearMap.contDiff.pow 2).sub contDiff_const).pow 3
  have hd1_cont : Continuous (derivX1 uWitness) := by
    have heq : derivX1 uWitness = fun z : ℂ ↦ 6 * star z * (star z ^ 2 - 1) ^ 2 := by
      ext z
      rw [derivX1_apply, (hasFDerivAt_uWitness z).fderiv, smul_apply,
        smul_eq_mul, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, map_one, mul_one]
    rw [heq]; fun_prop
  have hd2_cont : Continuous (derivX2 uWitness) := by
    rw [show derivX2 uWitness = fun z : ℂ ↦ -6 * Complex.I * star z * (star z ^ 2 - 1) ^ 2 from
      funext derivX2_uWitness]
    fun_prop
  refine ⟨hu_cont.contDiffOn, hu_cont.continuous.continuousOn, hd1_cont.continuousOn,
    hd2_cont.continuousOn, fun z _ ↦ ?_⟩
  let g : ℂ → ℂ := fun w ↦ -6 * Complex.I * w * (w ^ 2 - 1) ^ 2
  have hg : DifferentiableAt ℂ g (star z) := by fun_prop
  have hcomp : HasFDerivAt (fun w : ℂ ↦ g (star w))
      (((fderiv ℂ g (star z)).restrictScalars ℝ).comp
        Complex.conjCLE.toContinuousLinearMap) z :=
    (hg.hasFDerivAt.restrictScalars ℝ).comp z Complex.conjCLE.toContinuousLinearMap.hasFDerivAt
  have hfn : derivX2 uWitness = fun w : ℂ ↦ g (star w) := funext derivX2_uWitness
  rw [compositeOp_def, hfn, derivX2_apply, derivX1_apply, hcomp.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, Complex.conj_I, map_one]
  rw [show (-Complex.I : ℂ) = (-Complex.I : ℂ) • (1 : ℂ) by simp, map_smul, smul_eq_mul]
  ring

private lemma contDiff_one_sub_sq_mul_sqrt :
    ContDiff ℝ 1 (fun x : ℝ ↦ (1 - x ^ 2) * Real.sqrt (1 - x ^ 2)) := by
  let f : ℝ → ℝ := fun x ↦ (1 - x ^ 2) * Real.sqrt (1 - x ^ 2)
  let d : ℝ → ℝ := fun x ↦ -3 * x * Real.sqrt (1 - x ^ 2)
  have hd_cont : Continuous d := by fun_prop
  have hd_at : ∀ x : ℝ, HasDerivAt f (d x) x := fun x ↦ by
    rcases lt_trichotomy (1 - x ^ 2) 0 with hneg | hzero | hpos
    · have hev : f =ᶠ[𝓝 x] 0 := by
        filter_upwards [(continuous_const.sub (continuous_pow 2)).tendsto x
          (Iio_mem_nhds hneg)] with t ht
        have hsq0 : Real.sqrt (1 - t ^ 2) = 0 := Real.sqrt_eq_zero_of_nonpos ht.le
        simp [f, hsq0]
      have hdz : d x = 0 := by simp [d, Real.sqrt_eq_zero_of_nonpos hneg.le]
      rw [hdz]
      exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev
    · have hdz : d x = 0 := by simp [d, hzero]
      have hfz : f x = 0 := by simp [f, hzero]
      rw [hdz, hasDerivAt_iff_tendsto, hfz]
      have hlim : Tendsto (fun t : ℝ ↦ 2 * Real.sqrt (1 - t ^ 2)) (𝓝 x) (𝓝 0) := by
        have hc : Continuous (fun t : ℝ ↦ 2 * Real.sqrt (1 - t ^ 2)) := by fun_prop
        simpa [hzero] using (hc.continuousAt (x := x)).tendsto
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
        (fun t ↦ by positivity) fun t ↦ ?_
      simp only [sub_zero, smul_zero, Real.norm_eq_abs, f]
      by_cases ht_eq : t = x
      · subst ht_eq; simp
      by_cases hnonpos : 1 - t ^ 2 ≤ 0
      · simp [Real.sqrt_eq_zero_of_nonpos hnonpos]
      · have ht_pos : 0 < 1 - t ^ 2 := lt_of_not_ge hnonpos
        have htx_pos : 0 < |t - x| := abs_pos.mpr (sub_ne_zero.mpr ht_eq)
        have htx_abs : |t| < 1 :=
          abs_lt.mpr ⟨by nlinarith, by nlinarith⟩
        have hx_abs : |x| = 1 := abs_eq zero_le_one |>.mpr (sq_eq_one_iff.mp (by linarith))
        have hfact : |1 - t ^ 2| = |t - x| * |t + x| := by
          have h1 : 1 - t ^ 2 = x ^ 2 - t ^ 2 := by linarith
          rw [h1, show x ^ 2 - t ^ 2 = -(t - x) * (t + x) by ring, abs_mul, abs_neg]
        have hsum_le : |t + x| ≤ 2 :=
          (abs_add_le t x).trans (by linarith [htx_abs, hx_abs])
        have hsimp : |t - x|⁻¹ * (|1 - t ^ 2| * Real.sqrt (1 - t ^ 2)) =
            |t + x| * Real.sqrt (1 - t ^ 2) := by
          rw [hfact]
          field_simp [htx_pos.ne']
        rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), hsimp]
        exact mul_le_mul_of_nonneg_right hsum_le (Real.sqrt_nonneg _)
    · have hpoly : HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2) (-2 * x) x :=
        (((hasDerivAt_id x).pow 2).const_sub (1 : ℝ)).congr_deriv (by simp)
      have hsqrt := hpoly.sqrt hpos.ne'
      refine (hpoly.mul hsqrt).congr_deriv ?_
      have hsq : Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - x ^ 2) = 1 - x ^ 2 :=
        Real.mul_self_sqrt hpos.le
      have hne : Real.sqrt (1 - x ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
      dsimp only [d]
      field_simp [hne]
      rw [show Real.sqrt (1 - x ^ 2) ^ 2 = Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - x ^ 2) by ring,
        hsq]
      ring
  exact contDiff_one_iff_deriv.mpr ⟨fun x ↦ (hd_at x).differentiableAt,
    (funext fun x ↦ (hd_at x).deriv) ▸ hd_cont⟩

private lemma lowerUpper_poly_id (x s : ℂ) (hs2 : s ^ 2 = 1 - x ^ 2) :
    let s3 : ℂ := (1 - x ^ 2) * s
    let w : ℂ := x + Complex.I * s
    (-6 * Complex.I * w * (w ^ 2 - 1) ^ 2 =
        (-6 * Complex.I) * (4 * x * (1 - x ^ 2) * (1 - 2 * x ^ 2) +
          4 * Complex.I * (1 - 2 * x ^ 2) * s3 - 8 * Complex.I * x ^ 2 * s3 +
          8 * x * (1 - x ^ 2) ^ 2)) ∧
      ((w ^ 2 - 1) ^ 3 =
        -8 * (1 - x ^ 2) ^ 2 * (1 - 2 * x ^ 2) + 16 * Complex.I * x * (1 - x ^ 2) * s3 +
          8 * Complex.I * x * (1 - 2 * x ^ 2) * s3 + 16 * x ^ 2 * (1 - x ^ 2) ^ 2) := by
  intro s3 w
  have hw1 : w ^ 2 - 1 = -2 * (1 - x ^ 2) + 2 * Complex.I * x * s := by
    dsimp only [w]
    rw [add_sq, mul_pow, Complex.I_sq, hs2]
    ring
  have hw2 : (w ^ 2 - 1) ^ 2 =
      4 * (1 - x ^ 2) * (1 - 2 * x ^ 2) - 8 * Complex.I * x * s3 := by
    rw [hw1]
    calc (-2 * (1 - x ^ 2) + 2 * Complex.I * x * s) ^ 2
        = 4 * (1 - x ^ 2) ^ 2 - 8 * Complex.I * x * ((1 - x ^ 2) * s) +
            4 * Complex.I ^ 2 * x ^ 2 * s ^ 2 := by ring
      _ = 4 * (1 - x ^ 2) * (1 - 2 * x ^ 2) - 8 * Complex.I * x * s3 := by
            rw [Complex.I_sq, hs2]; dsimp only [s3]; ring
  constructor
  · rw [hw2]
    calc -6 * Complex.I * (x + Complex.I * s) *
          (4 * (1 - x ^ 2) * (1 - 2 * x ^ 2) - 8 * Complex.I * x * s3)
        = (-6 * Complex.I) * (4 * x * (1 - x ^ 2) * (1 - 2 * x ^ 2) +
            4 * Complex.I * (1 - 2 * x ^ 2) * ((1 - x ^ 2) * s) -
            8 * Complex.I * x ^ 2 * s3 -
            8 * Complex.I ^ 2 * x * (1 - x ^ 2) * s ^ 2) := by dsimp only [s3]; ring
      _ = (-6 * Complex.I) * (4 * x * (1 - x ^ 2) * (1 - 2 * x ^ 2) +
            4 * Complex.I * (1 - 2 * x ^ 2) * s3 - 8 * Complex.I * x ^ 2 * s3 +
            8 * x * (1 - x ^ 2) ^ 2) := by rw [Complex.I_sq, hs2]; dsimp only [s3]; ring
  · calc (w ^ 2 - 1) ^ 3 = (w ^ 2 - 1) * (w ^ 2 - 1) ^ 2 := by ring
      _ = (-2 * (1 - x ^ 2) + 2 * Complex.I * x * s) *
            (4 * (1 - x ^ 2) * (1 - 2 * x ^ 2) - 8 * Complex.I * x * s3) := by rw [hw2, hw1]
      _ = -8 * (1 - x ^ 2) ^ 2 * (1 - 2 * x ^ 2) +
            16 * Complex.I * x * (1 - x ^ 2) * s3 +
            8 * Complex.I * x * (1 - 2 * x ^ 2) * ((1 - x ^ 2) * s) -
            16 * Complex.I ^ 2 * x ^ 2 * (1 - x ^ 2) * s ^ 2 := by dsimp only [s3]; ring
      _ = -8 * (1 - x ^ 2) ^ 2 * (1 - 2 * x ^ 2) + 16 * Complex.I * x * (1 - x ^ 2) * s3 +
            8 * Complex.I * x * (1 - 2 * x ^ 2) * s3 + 16 * x ^ 2 * (1 - x ^ 2) ^ 2 := by
            rw [Complex.I_sq, hs2]; dsimp only [s3]; ring

private lemma contDiffOn_boundaryOp_uWitness (α₁ α₂ : ℂ) :
    ContDiffOn ℝ 1 (lowerBoundaryOp unitDiscDomain α₁ uWitness) (Set.Icc (-1 : ℝ) 1) ∧
      ContDiffOn ℝ 1 (upperBoundaryOp unitDiscDomain α₂ uWitness) (Set.Icc (-1 : ℝ) 1) := by
  let s3 : ℝ → ℂ := fun x ↦ Complex.ofRealCLM ((1 - x ^ 2) * Real.sqrt (1 - x ^ 2))
  have hs3_cd : ContDiff ℝ 1 s3 :=
    Complex.ofRealCLM.contDiff.comp contDiff_one_sub_sq_mul_sqrt
  let cr : ℝ → ℂ := fun x ↦ Complex.ofRealCLM x
  have hcr_cd : ContDiff ℝ 1 cr := Complex.ofRealCLM.contDiff
  let mkLower : ℝ → ℂ := fun x ↦
    (-6 * Complex.I) * (4 * cr x * (1 - cr x ^ 2) * (1 - 2 * cr x ^ 2) +
        4 * Complex.I * (1 - 2 * cr x ^ 2) * s3 x -
        8 * Complex.I * cr x ^ 2 * s3 x + 8 * cr x * (1 - cr x ^ 2) ^ 2) +
      α₁ * (-8 * (1 - cr x ^ 2) ^ 2 * (1 - 2 * cr x ^ 2) +
        16 * Complex.I * cr x * (1 - cr x ^ 2) * s3 x +
        8 * Complex.I * cr x * (1 - 2 * cr x ^ 2) * s3 x +
        16 * cr x ^ 2 * (1 - cr x ^ 2) ^ 2)
  let mkUpper : ℝ → ℂ := fun x ↦
    (-6 * Complex.I) * (4 * cr x * (1 - cr x ^ 2) * (1 - 2 * cr x ^ 2) -
        4 * Complex.I * (1 - 2 * cr x ^ 2) * s3 x +
        8 * Complex.I * cr x ^ 2 * s3 x + 8 * cr x * (1 - cr x ^ 2) ^ 2) +
      α₂ * (-8 * (1 - cr x ^ 2) ^ 2 * (1 - 2 * cr x ^ 2) -
        16 * Complex.I * cr x * (1 - cr x ^ 2) * s3 x -
        8 * Complex.I * cr x * (1 - 2 * cr x ^ 2) * s3 x +
        16 * cr x ^ 2 * (1 - cr x ^ 2) ^ 2)
  have hmk1 : ContDiff ℝ 1 mkLower := by fun_prop
  have hmk2 : ContDiff ℝ 1 mkUpper := by fun_prop
  refine ⟨hmk1.contDiffOn.congr fun x hx ↦ ?_, hmk2.contDiffOn.congr fun x hx ↦ ?_⟩
  · have hnn : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    have hs2 : ((Real.sqrt (1 - x ^ 2) : ℝ) : ℂ) ^ 2 = 1 - (x : ℂ) ^ 2 := by
      exact_mod_cast Real.sq_sqrt hnn
    obtain ⟨h1, h2⟩ := lowerUpper_poly_id (x : ℂ) (Real.sqrt (1 - x ^ 2) : ℂ) hs2
    rw [lowerBoundaryOp_apply, derivX2_uWitness, uWitness_apply]
    simp only [unitDiscDomain_γ₁, VerticalConvexDomain.lowerGraph_apply,
      show star ({ re := x, im := -Real.sqrt (1 - x ^ 2) } : ℂ) =
        (x : ℂ) + Complex.I * (Real.sqrt (1 - x ^ 2) : ℂ) by apply Complex.ext <;> simp,
      mkLower, s3, cr, Complex.ofRealCLM_apply]
    rw [h1, h2]
    push_cast
    ring
  · have hnn : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    have hs2 : ((-Real.sqrt (1 - x ^ 2) : ℝ) : ℂ) ^ 2 = 1 - (x : ℂ) ^ 2 := by
      rw [Complex.ofReal_neg, neg_sq]
      exact_mod_cast Real.sq_sqrt hnn
    obtain ⟨h1, h2⟩ := lowerUpper_poly_id (x : ℂ) ((-Real.sqrt (1 - x ^ 2) : ℝ) : ℂ) hs2
    rw [upperBoundaryOp_apply, derivX2_uWitness, uWitness_apply]
    simp only [unitDiscDomain_γ₂, VerticalConvexDomain.upperGraph_apply,
      show star ({ re := x, im := Real.sqrt (1 - x ^ 2) } : ℂ) =
        (x : ℂ) + Complex.I * ((-Real.sqrt (1 - x ^ 2) : ℝ) : ℂ) by apply Complex.ext <;> simp,
      mkUpper, s3, cr, Complex.ofRealCLM_apply]
    rw [h1, h2]
    push_cast
    ring

/-- **Joint non-vacuity witness** for Theorems 3 and 4 on `unitDiscDomain` with `α₁ = 1`, `α₂ = 2`,
`c = -1/2`, `d = 1/2`, and non-zero classical solution `uWitness z = (star z ^ 2 - 1) ^ 3`. -/
theorem unitDiscJointWitness :
    let α₁ : ℂ := 1
    let α₂ : ℂ := 2
    let φ₁ : ℝ → ℂ := lowerBoundaryOp unitDiscDomain α₁ uWitness
    let φ₂ : ℝ → ℂ := upperBoundaryOp unitDiscDomain α₂ uWitness
    let c : ℝ := -(1 / 2)
    let d : ℝ := 1 / 2
    uWitness 0 ≠ 0 ∧
      SatisfiesBVP unitDiscDomain α₁ α₂ φ₁ φ₂ uWitness ∧
      ContDiffOn ℝ 1 φ₁ (Set.Icc unitDiscDomain.a₁ unitDiscDomain.b₁) ∧
      ContDiffOn ℝ 1 φ₂ (Set.Icc unitDiscDomain.a₁ unitDiscDomain.b₁) ∧
      (φ₁ unitDiscDomain.a₁ = 0 ∧ φ₁ unitDiscDomain.b₁ = 0) ∧
      (φ₂ unitDiscDomain.a₁ = 0 ∧ φ₂ unitDiscDomain.b₁ = 0) ∧
      ContinuousLinearMap.IsFredholm
        (interiorFredholmOp unitDiscDomain isLyapunovVerticalDomain_unitDiscDomain α₁ α₂ c d
          (by norm_num) (by norm_num)) ∧
      (interiorFredholmOp unitDiscDomain isLyapunovVerticalDomain_unitDiscDomain α₁ α₂ c d
        (by norm_num) (by norm_num)).index = 0 := by
  intro α₁ α₂ φ₁ φ₂ c d
  obtain ⟨hφ₁_cd, hφ₂_cd⟩ := contDiffOn_boundaryOp_uWitness α₁ α₂
  have hl_neg : unitDiscDomain.lowerGraph (-1) = (-1 : ℂ) := by apply Complex.ext <;> simp
  have hl_pos : unitDiscDomain.lowerGraph 1 = (1 : ℂ) := by apply Complex.ext <;> simp
  have hu_neg : unitDiscDomain.upperGraph (-1) = (-1 : ℂ) := by apply Complex.ext <;> simp
  have hu_pos : unitDiscDomain.upperGraph 1 = (1 : ℂ) := by apply Complex.ext <;> simp
  have h1_end : φ₁ (-1) = 0 ∧ φ₁ 1 = 0 := by
    refine ⟨?_, ?_⟩
    · dsimp only [φ₁]; rw [lowerBoundaryOp_apply, derivX2_uWitness, uWitness_apply, hl_neg]; simp
    · dsimp only [φ₁]; rw [lowerBoundaryOp_apply, derivX2_uWitness, uWitness_apply, hl_pos]; simp
  have h2_end : φ₂ (-1) = 0 ∧ φ₂ 1 = 0 := by
    refine ⟨?_, ?_⟩
    · dsimp only [φ₂]; rw [upperBoundaryOp_apply, derivX2_uWitness, uWitness_apply, hu_neg]; simp
    · dsimp only [φ₂]; rw [upperBoundaryOp_apply, derivX2_uWitness, uWitness_apply, hu_pos]; simp
  exact ⟨by norm_num [uWitness_apply],
    ⟨isCompositeSolution_uWitness, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩,
    by simpa [unitDiscDomain_a₁, unitDiscDomain_b₁] using hφ₁_cd,
    by simpa [unitDiscDomain_a₁, unitDiscDomain_b₁] using hφ₂_cd,
    by simpa [unitDiscDomain_a₁, unitDiscDomain_b₁] using h1_end,
    by simpa [unitDiscDomain_a₁, unitDiscDomain_b₁] using h2_end,
    isFredholm_interiorFredholmOp unitDiscDomain isLyapunovVerticalDomain_unitDiscDomain
      α₁ α₂ c d (by norm_num) (by norm_num),
    index_interiorFredholmOp_eq_zero unitDiscDomain isLyapunovVerticalDomain_unitDiscDomain
      α₁ α₂ c d (by norm_num) (by norm_num)⟩

section Eq4Counterexample

open Distribution LineDeriv TopologicalSpace
open scoped Distributions

/-- Counterexample refuting the literal equation `(4)` print formula
`∂_{x₂} U + i ∂_{x₂} U = e(x₂ - ξ₂) δ(x₁ - ξ₁)` (`main.tex:149`) for `fundamentalDist`. -/
theorem literalEq4_fails_fundamentalDist :
    ∂_{((0, 1) : ℝ × ℝ)} fundamentalDist + Complex.I • ∂_{((0, 1) : ℝ × ℝ)} fundamentalDist ≠
      (Distribution.mapCLM Complex.ofRealCLM
          (Distribution.delta (Ω := (⊤ : Opens ℝ)) (0 : ℝ))).tensorProduct
        signDist (by simp) := by
  intro heq
  let b₁ : ContDiffBump (1 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  let b₂ : ContDiffBump (0 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  let φ : 𝓓((⊤ : Opens ℝ), ℝ) :=
    ⟨b₁, b₁.contDiff, b₁.hasCompactSupport, by simp⟩
  let ψ : 𝓓((⊤ : Opens ℝ), ℝ) :=
    ⟨b₂, b₂.contDiff, b₂.hasCompactSupport, by simp⟩
  have hV : ((⊤ : Opens ℝ) : Set ℝ) ×ˢ ((⊤ : Opens ℝ) : Set ℝ) ⊆
      ((⊤ : Opens (ℝ × ℝ)) : Set (ℝ × ℝ)) := by simp
  let χ : 𝓓((⊤ : Opens (ℝ × ℝ)), ℝ) := TestFunction.prodSMulCLM ψ hV φ
  have hval := congrArg (fun T : 𝓓'((⊤ : Opens (ℝ × ℝ)), ℂ) ↦ T χ) heq
  have hb1_0 : b₁ 0 = 0 := by
    by_contra hne
    have hmem : (0 : ℝ) ∈ tsupport b₁ := subset_tsupport _ (Function.mem_support.mpr hne)
    rw [b₁.tsupport_eq, Metric.mem_closedBall, Real.dist_eq] at hmem
    norm_num [b₁] at hmem
  have hχ_rhs : ((Distribution.mapCLM Complex.ofRealCLM
      (Distribution.delta (Ω := (⊤ : Opens ℝ)) (0 : ℝ))).tensorProduct
      signDist (by simp)) χ = 0 := by
    rw [show χ = TestFunction.prodSMulCLM ψ hV φ from rfl, tensorProduct_prodSMulCLM,
      mapCLM_apply, delta_apply, Complex.ofRealCLM_apply]
    have hφ0 : φ 0 = 0 := hb1_0
    rw [hφ0, Complex.ofReal_zero, zero_mul]
  have hχ_lhs : (∂_{((0, 1) : ℝ × ℝ)} fundamentalDist +
      Complex.I • ∂_{((0, 1) : ℝ × ℝ)} fundamentalDist) χ =
      (1 + Complex.I) * ∫ y : ℝ × ℝ, χ y • fundamentalKernelDeriv2 y := by
    rw [add_apply, smul_apply, lineDerivOp_fundamentalDist_e2,
      ofFun_apply (locallyIntegrable_fundamentalKernelDeriv2.locallyIntegrableOn _), smul_eq_mul]
    ring
  rw [hχ_lhs, hχ_rhs, mul_eq_zero] at hval
  have h1i : (1 + Complex.I : ℂ) ≠ 0 := fun h ↦ by
    have hr := congrArg Complex.re h
    simp at hr
  have hint0 : ∫ y : ℝ × ℝ, χ y • fundamentalKernelDeriv2 y = 0 := hval.resolve_left h1i
  have hint_c : Integrable (fun y : ℝ × ℝ ↦ χ y • fundamentalKernelDeriv2 y) volume :=
    locallyIntegrable_fundamentalKernelDeriv2.integrable_smul_left_of_hasCompactSupport
      χ.continuous χ.hasCompactSupport
  let g : ℝ × ℝ → ℝ := fun y ↦ -(χ y • fundamentalKernelDeriv2 y).im
  have hint_g : Integrable g volume := (Complex.imCLM.integrable_comp hint_c).neg
  have hint_g0 : ∫ y : ℝ × ℝ, g y = 0 := by
    have him : ∫ y : ℝ × ℝ, (χ y • fundamentalKernelDeriv2 y).im = 0 := by
      have hcomm := Complex.imCLM.integral_comp_comm hint_c
      simp only [Complex.imCLM_apply] at hcomm
      rw [hcomm, hint0, Complex.zero_im]
    simp only [g, integral_neg, him, neg_zero]
  have hg_im_eq : ∀ y : ℝ × ℝ, -(fundamentalKernelDeriv2 y).im =
      (2 * Real.pi)⁻¹ * (y.1 / (y.2 ^ 2 + y.1 ^ 2)) := fun y ↦ by
    rw [fundamentalKernelDeriv2_def,
      show (2 * Real.pi : ℂ)⁻¹ = (((2 * Real.pi)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      Complex.inv_im, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      zero_mul, Complex.ofReal_im, mul_zero, sub_zero, add_zero, Complex.add_im, Complex.mul_im,
      one_mul, zero_add]
    ring
  have hg_nn : 0 ≤ g := fun y ↦ by
    dsimp only [g]
    by_cases hy1 : y.1 ≤ 0
    · have hb0 : b₁ y.1 = 0 := by
        by_contra hne
        have hmem : y.1 ∈ tsupport b₁ := subset_tsupport _ (Function.mem_support.mpr hne)
        rw [b₁.tsupport_eq, Metric.mem_closedBall, Real.dist_eq] at hmem
        have : |y.1 - 1| ≤ 1 / 2 := hmem
        linarith [(abs_sub_le_iff.mp this).2]
      have hχ0 : χ y = 0 := by simp [χ, TestFunction.prodSMulCLM_apply, φ, hb0]
      simp [hχ0]
    · push Not at hy1
      rw [Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        add_zero, neg_mul_eq_mul_neg, hg_im_eq]
      refine mul_nonneg ?_ (by positivity)
      simp only [χ, TestFunction.prodSMulCLM_apply, smul_eq_mul, φ, ψ, TestFunction.coe_mk]
      exact mul_nonneg b₂.nonneg b₁.nonneg
  have hsupp_sub : Metric.ball ((1, 0) : ℝ × ℝ) (1 / 4) ⊆ Function.support g := by
    intro y hy
    have hball := Metric.mem_ball.mp hy
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at hball
    have hdist1 : |y.1 - 1| ≤ 1 / 4 := hball.1.le
    have hdist2 : |y.2 - 0| ≤ 1 / 4 := hball.2.le
    have hb1_one : b₁ y.1 = 1 :=
      b₁.one_of_mem_closedBall (by simpa [Metric.mem_closedBall, Real.dist_eq, b₁] using hdist1)
    have hb2_one : b₂ y.2 = 1 :=
      b₂.one_of_mem_closedBall (by simpa [Metric.mem_closedBall, Real.dist_eq, b₂] using hdist2)
    have hχ_one : χ y = 1 := by
      simp [χ, TestFunction.prodSMulCLM_apply, φ, ψ, hb1_one, hb2_one]
    have hy1_pos : 0 < y.1 := by linarith [(abs_sub_le_iff.mp hdist1).2]
    have hg_pos : 0 < g y := by
      dsimp only [g]
      rw [hχ_one, one_smul, hg_im_eq]
      positivity
    exact Function.mem_support.mpr hg_pos.ne'
  have hpos_meas : 0 < volume (Function.support g) :=
    (Metric.isOpen_ball.measure_pos volume ⟨(1, 0), Metric.mem_ball_self (by norm_num)⟩).trans_le
      (measure_mono hsupp_sub)
  have hpos_int : 0 < ∫ y : ℝ × ℝ, g y :=
    (MeasureTheory.integral_pos_iff_support_of_nonneg hg_nn hint_g).mpr hpos_meas
  linarith

end Eq4Counterexample

end Papers.arxiv_0807_1697

end
