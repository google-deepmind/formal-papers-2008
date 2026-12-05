module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nguyen Van Minh, "Asymptotic Behavior of
   Individual Orbits of Discrete Systems", arXiv:0811.0544 (v1),
   https://arxiv.org/abs/0811.0544. Original paper copyright (c) 2008 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Papers.arxiv_0811_0544.QuotientShift

import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.UniformSpace.Cauchy

/-!
# Almost Periodic and Asymptotically Almost Periodic Sequences

Formalization of Section 3 of Nguyen Van Minh, *Asymptotic Behavior of Individual Orbits of
Discrete Systems* (`arXiv:0811.0544v1`, lines 604–625).

We define the bilateral almost periodic sequence space `AP(ℤ, X)` (`apSubmoduleZ X`) as the norm
closure in `ℓ^∞(ℤ, X)` of the linear span of unit-circle harmonic modes `(ξ ^ n • y₀)_{n ∈ ℤ}`
(`|ξ| = 1`, `y₀ ∈ X`), prove that the restriction map `restrictZToNat : ℓ^∞(ℤ, X) →L[ℂ] ℓ^∞(ℕ, X)`
is an isometry on `AP(ℤ, X)` via compact-torus recurrence, deduce closedness of `AP(ℕ, X)`
(`apSubmoduleNat X`) and the quantitative projection inequality `‖z‖ ≤ ‖y + z‖` for
`y ∈ c₀(X)` and `z ∈ AP(ℕ, X)`, prove that `AAP(ℕ, X) = c₀(X) ⊔ AP(ℕ, X)` (`aapSubmodule X`) is
norm-closed in `ℓ^∞(ℕ, X)` when `X` is a complex Banach space, and construct the global
`ConditionH (aapSubmodule X)` instance.

## Main declarations

* `Papers.arxiv_0811_0544.harmonicSeqZ`: bilateral harmonic sequence `n ↦ ξ ^ n • y₀` on `ℤ`
  for `ξ ∈ Metric.sphere (0 : ℂ) 1`.
* `Papers.arxiv_0811_0544.apTrigGeneratorsZ`, `Papers.arxiv_0811_0544.apSpanZ`,
  `Papers.arxiv_0811_0544.apSubmoduleZ`: trigonometric generators, their linear span, and the
  closed bilateral almost periodic submodule `AP(ℤ, X)` in `ℓ^∞(ℤ, X)`.
* `Papers.arxiv_0811_0544.shiftZ`, `Papers.arxiv_0811_0544.mapSeqZCLM`: bilateral translation
  isometry and termwise operator map on `ℓ^∞(ℤ, X)`, preserving `apSubmoduleZ X`.
* `Papers.arxiv_0811_0544.restrictZToNat`, `Papers.arxiv_0811_0544.apSubmoduleNat`:
  restriction to `ℕ` and the unilateral almost periodic submodule `AP(ℕ, X)`.
* `Papers.arxiv_0811_0544.norm_restrictZToNat_eq`: restriction isometry
  `‖restrictZToNat X f‖ = ‖f‖` for `f ∈ apSubmoduleZ X`.
* `Papers.arxiv_0811_0544.aapSubmodule`, `Papers.arxiv_0811_0544.isClosed_aapSubmodule`,
  `Papers.arxiv_0811_0544.conditionH_aapSubmodule`: the asymptotically almost periodic submodule
  `AAP(ℕ, X) = c₀(X) ⊔ AP(ℕ, X)` and its `ConditionH` instance.

## Source correspondence

Corresponds to `main.tex`, Section 3 (lines 598–625):
- `AP(ℤ, X) = \overline{\mathrm{span}\{(\lambda^n y_0)_{n \in \mathbb{Z}} : \lambda \in \Gamma,
  y_0 \in \mathbb{X}\}}` (lines 618–621).
- `AP(ℕ, X)` as the restriction of `AP(ℤ, X)` to `ℕ` (lines 616–618).
- `AAP(ℕ, X) = c_0(X) + AP(ℕ, X)` and verification of Condition H (lines 604–616).
-/

public section

noncomputable section

open Filter Metric Set Topology
open scoped ENNReal Topology

namespace Papers.arxiv_0811_0544

section BilateralHarmonic

/-- Bilateral harmonic sequence `(ξ ^ n • y₀)_{n ∈ ℤ}` in `ℓ^∞(ℤ, X)` for `ξ` on the unit
circle `Γ = Metric.sphere (0 : ℂ) 1`. -/
def harmonicSeqZ {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (ξ : ℂ) (hξ : ξ ∈ Metric.sphere (0 : ℂ) 1) (y₀ : X) :
    lp (fun _ : ℤ ↦ X) ∞ :=
  ⟨fun n : ℤ ↦ ξ ^ n • y₀, by
    have hnorm : ‖ξ‖ = 1 := mem_sphere_zero_iff_norm.mp hξ
    refine memℓp_infty ⟨‖y₀‖, ?_⟩
    rintro _ ⟨n, rfl⟩
    simp [norm_smul, norm_zpow, hnorm]⟩

@[simp]
theorem harmonicSeqZ_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (ξ : ℂ) (hξ : ξ ∈ Metric.sphere (0 : ℂ) 1) (y₀ : X) (n : ℤ) :
    harmonicSeqZ ξ hξ y₀ n = ξ ^ n • y₀ := by
  rw [harmonicSeqZ]

theorem norm_harmonicSeqZ {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (ξ : ℂ) (hξ : ξ ∈ Metric.sphere (0 : ℂ) 1) (y₀ : X) :
    ‖harmonicSeqZ ξ hξ y₀‖ = ‖y₀‖ := by
  have hnorm : ‖ξ‖ = 1 := mem_sphere_zero_iff_norm.mp hξ
  refine le_antisymm ?_ ?_
  · refine lp.norm_le_of_forall_le (norm_nonneg y₀) fun n ↦ ?_
    simp [norm_smul, norm_zpow, hnorm]
  · have h0 := lp.norm_apply_le_norm ENNReal.top_ne_zero (harmonicSeqZ ξ hξ y₀) (0 : ℤ)
    simpa using h0

/-- The set of bilateral unit-circle harmonic sequences `(ξ ^ n • y₀)_{n ∈ ℤ}` in `ℓ^∞(ℤ, X)`. -/
def apTrigGeneratorsZ (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] :
    Set (lp (fun _ : ℤ ↦ X) ∞) :=
  {f | ∃ (ξ : ℂ) (hξ : ξ ∈ Metric.sphere (0 : ℂ) 1) (y₀ : X), f = harmonicSeqZ ξ hξ y₀}

theorem mem_apTrigGeneratorsZ_iff {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {f : lp (fun _ : ℤ ↦ X) ∞} :
    f ∈ apTrigGeneratorsZ X ↔
      ∃ (ξ : ℂ) (hξ : ξ ∈ Metric.sphere (0 : ℂ) 1) (y₀ : X), f = harmonicSeqZ ξ hξ y₀ := by
  rw [apTrigGeneratorsZ]
  rfl

/-- The `ℂ`-linear span of bilateral harmonic sequences in `ℓ^∞(ℤ, X)` (trigonometric
polynomials on `ℤ` with values in `X`). -/
def apSpanZ (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] :
    Submodule ℂ (lp (fun _ : ℤ ↦ X) ∞) :=
  Submodule.span ℂ (apTrigGeneratorsZ X)

theorem mem_apSpanZ_iff {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {f : lp (fun _ : ℤ ↦ X) ∞} :
    f ∈ apSpanZ X ↔ f ∈ Submodule.span ℂ (apTrigGeneratorsZ X) := by
  rw [apSpanZ]

/-- The closed `ℂ`-submodule `AP(ℤ, X)` of bilateral almost periodic sequences in `ℓ^∞(ℤ, X)`. -/
def apSubmoduleZ (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] :
    Submodule ℂ (lp (fun _ : ℤ ↦ X) ∞) :=
  (apSpanZ X).topologicalClosure

theorem mem_apSubmoduleZ_iff {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {f : lp (fun _ : ℤ ↦ X) ∞} :
    f ∈ apSubmoduleZ X ↔ f ∈ closure (apSpanZ X : Set (lp (fun _ : ℤ ↦ X) ∞)) := by
  rw [apSubmoduleZ, ← SetLike.mem_coe, Submodule.topologicalClosure_coe]

/-- `AP(ℤ, X)` is norm-closed in `ℓ^∞(ℤ, X)`. -/
theorem isClosed_apSubmoduleZ (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] :
    IsClosed (apSubmoduleZ X : Set (lp (fun _ : ℤ ↦ X) ∞)) := by
  rw [apSubmoduleZ]
  exact (apSpanZ X).isClosed_topologicalClosure

theorem apSpanZ_le_apSubmoduleZ (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] :
    apSpanZ X ≤ apSubmoduleZ X := by
  rw [apSubmoduleZ]
  exact Submodule.le_topologicalClosure (apSpanZ X)

theorem harmonicSeqZ_mem_apTrigGeneratorsZ {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (ξ : ℂ) (hξ : ξ ∈ Metric.sphere (0 : ℂ) 1) (y₀ : X) :
    harmonicSeqZ ξ hξ y₀ ∈ apTrigGeneratorsZ X :=
  mem_apTrigGeneratorsZ_iff.mpr ⟨ξ, hξ, y₀, rfl⟩

theorem harmonicSeqZ_mem_apSpanZ {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (ξ : ℂ) (hξ : ξ ∈ Metric.sphere (0 : ℂ) 1) (y₀ : X) :
    harmonicSeqZ ξ hξ y₀ ∈ apSpanZ X :=
  mem_apSpanZ_iff.mpr (Submodule.subset_span (harmonicSeqZ_mem_apTrigGeneratorsZ ξ hξ y₀))

theorem harmonicSeqZ_mem_apSubmoduleZ {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (ξ : ℂ) (hξ : ξ ∈ Metric.sphere (0 : ℂ) 1) (y₀ : X) :
    harmonicSeqZ ξ hξ y₀ ∈ apSubmoduleZ X :=
  apSpanZ_le_apSubmoduleZ X (harmonicSeqZ_mem_apSpanZ ξ hξ y₀)

/-- Bilateral translation `(shiftZ X k f) n = f (n + k)` on `ℓ^∞(ℤ, X)`. -/
def shiftZ (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] (k : ℤ) :
    lp (fun _ : ℤ ↦ X) ∞ →L[ℂ] lp (fun _ : ℤ ↦ X) ∞ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨fun n : ℤ ↦ f (n + k), by
        obtain ⟨C, hC⟩ := (lp.memℓp f).bddAbove
        refine memℓp_infty ⟨C, ?_⟩
        rintro _ ⟨n, rfl⟩
        exact hC ⟨n + k, rfl⟩⟩
      map_add' := fun f g ↦ by ext n; rfl
      map_smul' := fun c f ↦ by ext n; rfl }
    1
    (fun f ↦ by
      rw [one_mul]
      refine lp.norm_le_of_forall_le (norm_nonneg f) fun n ↦ ?_
      exact lp.norm_apply_le_norm ENNReal.top_ne_zero f (n + k))

@[simp]
theorem shiftZ_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (k : ℤ) (f : lp (fun _ : ℤ ↦ X) ∞) (n : ℤ) :
    shiftZ X k f n = f (n + k) := by
  rw [shiftZ, LinearMap.mkContinuous_apply]
  rfl

theorem norm_shiftZ_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] (k : ℤ) :
    ‖shiftZ X k‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

@[simp]
theorem shiftZ_zero {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] :
    shiftZ X 0 = ContinuousLinearMap.id ℂ (lp (fun _ : ℤ ↦ X) ∞) := by
  ext f n
  simp

theorem shiftZ_add {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] (k l : ℤ) :
    shiftZ X (k + l) = shiftZ X k ∘L shiftZ X l := by
  ext f n
  simp [add_assoc]

theorem norm_shiftZ {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (k : ℤ) (f : lp (fun _ : ℤ ↦ X) ∞) :
    ‖shiftZ X k f‖ = ‖f‖ := by
  refine le_antisymm ?_ ?_
  · exact ((shiftZ X k).le_opNorm f).trans
      (mul_le_of_le_one_left (norm_nonneg f) (norm_shiftZ_le k))
  · have hback : shiftZ X (-k) (shiftZ X k f) = f := by
      ext n
      simp
    calc
      ‖f‖ = ‖shiftZ X (-k) (shiftZ X k f)‖ := congrArg norm hback.symm
      _ ≤ ‖shiftZ X (-k)‖ * ‖shiftZ X k f‖ := (shiftZ X (-k)).le_opNorm _
      _ ≤ 1 * ‖shiftZ X k f‖ :=
        mul_le_mul_of_nonneg_right (norm_shiftZ_le (-k)) (norm_nonneg _)
      _ = ‖shiftZ X k f‖ := one_mul _

theorem isometry_shiftZ {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] (k : ℤ) :
    Isometry (shiftZ X k) :=
  AddMonoidHomClass.isometry_of_norm (shiftZ X k) (norm_shiftZ k)

theorem shiftZ_harmonicSeqZ {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (k : ℤ) (ξ : ℂ) (hξ : ξ ∈ Metric.sphere (0 : ℂ) 1) (y₀ : X) :
    shiftZ X k (harmonicSeqZ ξ hξ y₀) = harmonicSeqZ ξ hξ (ξ ^ k • y₀) := by
  have hξ0 : ξ ≠ 0 := by
    intro h0
    simp [h0] at hξ
  ext n
  simp [zpow_add₀ hξ0, mul_smul]

theorem shiftZ_mem_apSpanZ {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (k : ℤ) {f : lp (fun _ : ℤ ↦ X) ∞} (hf : f ∈ apSpanZ X) :
    shiftZ X k f ∈ apSpanZ X := by
  rw [mem_apSpanZ_iff] at hf ⊢
  have hle : Submodule.span ℂ (apTrigGeneratorsZ X) ≤
      (Submodule.span ℂ (apTrigGeneratorsZ X)).comap (shiftZ X k).toLinearMap := by
    refine Submodule.span_le.mpr ?_
    intro g hg
    obtain ⟨ξ, hξ, y₀, rfl⟩ := mem_apTrigGeneratorsZ_iff.mp hg
    change shiftZ X k (harmonicSeqZ ξ hξ y₀) ∈ Submodule.span ℂ (apTrigGeneratorsZ X)
    rw [shiftZ_harmonicSeqZ]
    exact mem_apSpanZ_iff.mp (harmonicSeqZ_mem_apSpanZ ξ hξ (ξ ^ k • y₀))
  exact hle hf

theorem shiftZ_mem_apSubmoduleZ {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (k : ℤ) {f : lp (fun _ : ℤ ↦ X) ∞} (hf : f ∈ apSubmoduleZ X) :
    shiftZ X k f ∈ apSubmoduleZ X := by
  have hmem : f ∈ closure (apSpanZ X : Set (lp (fun _ : ℤ ↦ X) ∞)) :=
    mem_apSubmoduleZ_iff.mp hf
  have himg : shiftZ X k f ∈ closure ((shiftZ X k) '' (apSpanZ X : Set (lp (fun _ : ℤ ↦ X) ∞))) :=
    image_closure_subset_closure_image (shiftZ X k).continuous ⟨f, hmem, rfl⟩
  have hsub : (shiftZ X k) '' (apSpanZ X : Set (lp (fun _ : ℤ ↦ X) ∞)) ⊆
      (apSubmoduleZ X : Set (lp (fun _ : ℤ ↦ X) ∞)) := by
    rintro _ ⟨g, hg, rfl⟩
    exact apSpanZ_le_apSubmoduleZ X (shiftZ_mem_apSpanZ k hg)
  exact (isClosed_apSubmoduleZ X).closure_subset_iff.mpr hsub himg

theorem shiftZ_mem_apSubmoduleZ_iff {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (k : ℤ) (f : lp (fun _ : ℤ ↦ X) ∞) :
    shiftZ X k f ∈ apSubmoduleZ X ↔ f ∈ apSubmoduleZ X := by
  refine ⟨fun h ↦ ?_, shiftZ_mem_apSubmoduleZ k⟩
  have hback : shiftZ X (-k) (shiftZ X k f) = f := by
    ext n
    simp
  rw [← hback]
  exact shiftZ_mem_apSubmoduleZ (-k) h

/-- Termwise application of a bounded linear operator `A : X →L[ℂ] X` on `ℓ^∞(ℤ, X)`. -/
def mapSeqZCLM {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] (A : X →L[ℂ] X) :
    lp (fun _ : ℤ ↦ X) ∞ →L[ℂ] lp (fun _ : ℤ ↦ X) ∞ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨fun n : ℤ ↦ A (f n), by
        refine memℓp_infty ⟨‖A‖ * ‖f‖, ?_⟩
        rintro _ ⟨n, rfl⟩
        exact (A.le_opNorm (f n)).trans <|
          mul_le_mul_of_nonneg_left (lp.norm_apply_le_norm ENNReal.top_ne_zero f n) (norm_nonneg A)⟩
      map_add' := fun f g ↦ by ext n; exact A.map_add (f n) (g n)
      map_smul' := fun c f ↦ by ext n; exact A.map_smul c (f n) }
    ‖A‖
    (fun f ↦ by
      refine lp.norm_le_of_forall_le (mul_nonneg (norm_nonneg A) (norm_nonneg f)) fun n ↦ ?_
      exact (A.le_opNorm (f n)).trans <|
        mul_le_mul_of_nonneg_left (lp.norm_apply_le_norm ENNReal.top_ne_zero f n) (norm_nonneg A))

@[simp]
theorem mapSeqZCLM_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (A : X →L[ℂ] X) (f : lp (fun _ : ℤ ↦ X) ∞) (n : ℤ) :
    mapSeqZCLM A f n = A (f n) := by
  rw [mapSeqZCLM, LinearMap.mkContinuous_apply]
  rfl

theorem mapSeqZCLM_harmonicSeqZ {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (A : X →L[ℂ] X) (ξ : ℂ) (hξ : ξ ∈ Metric.sphere (0 : ℂ) 1) (y₀ : X) :
    mapSeqZCLM A (harmonicSeqZ ξ hξ y₀) = harmonicSeqZ ξ hξ (A y₀) := by
  ext n
  simp [map_smul]

theorem mapSeqZCLM_mem_apSpanZ {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (A : X →L[ℂ] X) {f : lp (fun _ : ℤ ↦ X) ∞} (hf : f ∈ apSpanZ X) :
    mapSeqZCLM A f ∈ apSpanZ X := by
  rw [mem_apSpanZ_iff] at hf ⊢
  have hle : Submodule.span ℂ (apTrigGeneratorsZ X) ≤
      (Submodule.span ℂ (apTrigGeneratorsZ X)).comap (mapSeqZCLM A).toLinearMap := by
    refine Submodule.span_le.mpr ?_
    intro g hg
    obtain ⟨ξ, hξ, y₀, rfl⟩ := mem_apTrigGeneratorsZ_iff.mp hg
    change mapSeqZCLM A (harmonicSeqZ ξ hξ y₀) ∈ Submodule.span ℂ (apTrigGeneratorsZ X)
    rw [mapSeqZCLM_harmonicSeqZ]
    exact mem_apSpanZ_iff.mp (harmonicSeqZ_mem_apSpanZ ξ hξ (A y₀))
  exact hle hf

theorem mapSeqZCLM_mem_apSubmoduleZ {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (A : X →L[ℂ] X) {f : lp (fun _ : ℤ ↦ X) ∞} (hf : f ∈ apSubmoduleZ X) :
    mapSeqZCLM A f ∈ apSubmoduleZ X := by
  have hmem : f ∈ closure (apSpanZ X : Set (lp (fun _ : ℤ ↦ X) ∞)) :=
    mem_apSubmoduleZ_iff.mp hf
  have himg :
      mapSeqZCLM A f ∈ closure ((mapSeqZCLM A) '' (apSpanZ X : Set (lp (fun _ : ℤ ↦ X) ∞))) :=
    image_closure_subset_closure_image (mapSeqZCLM A).continuous ⟨f, hmem, rfl⟩
  have hsub : (mapSeqZCLM A) '' (apSpanZ X : Set (lp (fun _ : ℤ ↦ X) ∞)) ⊆
      (apSubmoduleZ X : Set (lp (fun _ : ℤ ↦ X) ∞)) := by
    rintro _ ⟨g, hg, rfl⟩
    exact apSpanZ_le_apSubmoduleZ X (mapSeqZCLM_mem_apSpanZ A hg)
  exact (isClosed_apSubmoduleZ X).closure_subset_iff.mpr hsub himg

end BilateralHarmonic

section RestrictionAndIsometry

/-- Continuous linear restriction `ℓ^∞(ℤ, X) →L[ℂ] ℓ^∞(ℕ, X)` sending `f` to `(f n)_{n ∈ ℕ}`. -/
def restrictZToNat (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] :
    lp (fun _ : ℤ ↦ X) ∞ →L[ℂ] lp (fun _ : ℕ ↦ X) ∞ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨fun n : ℕ ↦ f (n : ℤ), by
        obtain ⟨C, hC⟩ := (lp.memℓp f).bddAbove
        refine memℓp_infty ⟨C, ?_⟩
        rintro _ ⟨n, rfl⟩
        exact hC ⟨(n : ℤ), rfl⟩⟩
      map_add' := fun f g ↦ by ext n; rfl
      map_smul' := fun c f ↦ by ext n; rfl }
    1
    (fun f ↦ by
      rw [one_mul]
      refine lp.norm_le_of_forall_le (norm_nonneg f) fun n ↦ ?_
      exact lp.norm_apply_le_norm ENNReal.top_ne_zero f (n : ℤ))

@[simp]
theorem restrictZToNat_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (f : lp (fun _ : ℤ ↦ X) ∞) (n : ℕ) :
    restrictZToNat X f n = f (n : ℤ) := by
  rw [restrictZToNat, LinearMap.mkContinuous_apply]
  rfl

theorem norm_restrictZToNat_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (f : lp (fun _ : ℤ ↦ X) ∞) :
    ‖restrictZToNat X f‖ ≤ ‖f‖ :=
  ((restrictZToNat X).le_opNorm f).trans
    (mul_le_of_le_one_left (norm_nonneg f) (LinearMap.mkContinuous_norm_le _ zero_le_one _))

theorem shiftOp_restrictZToNat {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (f : lp (fun _ : ℤ ↦ X) ∞) :
    shiftOp X (restrictZToNat X f) = restrictZToNat X (shiftZ X 1 f) := by
  ext n
  simp

theorem shiftOp_pow_restrictZToNat {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (k : ℕ) (f : lp (fun _ : ℤ ↦ X) ∞) :
    (shiftOp X ^ k) (restrictZToNat X f) = restrictZToNat X (shiftZ X (k : ℤ) f) := by
  ext n
  simp [shiftOp_pow_apply]

theorem mapSeqCLM_restrictZToNat {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (A : X →L[ℂ] X) (f : lp (fun _ : ℤ ↦ X) ∞) :
    mapSeqCLM A (restrictZToNat X f) = restrictZToNat X (mapSeqZCLM A f) := by
  ext n
  simp

/-- The `ℂ`-submodule `AP(ℕ, X)` of almost periodic sequences on `ℕ`, defined as the restriction to
`ℕ` of `AP(ℤ, X)` (`main.tex` lines 616–618). -/
def apSubmoduleNat (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] :
    Submodule ℂ (lp (fun _ : ℕ ↦ X) ∞) :=
  (apSubmoduleZ X).map (restrictZToNat X).toLinearMap

@[simp]
theorem mem_apSubmoduleNat_iff {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {g : lp (fun _ : ℕ ↦ X) ∞} :
    g ∈ apSubmoduleNat X ↔ ∃ f ∈ apSubmoduleZ X, restrictZToNat X f = g := by
  rw [apSubmoduleNat]
  exact Submodule.mem_map

private lemma exists_trig_rep_of_mem_apSpanZ {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {f : lp (fun _ : ℤ ↦ X) ∞} (hf : f ∈ apSpanZ X) :
    ∃ (m : ℕ) (ξ : Fin m → Metric.sphere (0 : ℂ) 1) (v : Fin m → X),
      ∀ n : ℤ, f n = ∑ i : Fin m, (ξ i : ℂ) ^ n • v i := by
  rw [mem_apSpanZ_iff] at hf
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
  · intro g hg
    obtain ⟨ξ, hξ, y₀, rfl⟩ := mem_apTrigGeneratorsZ_iff.mp hg
    refine ⟨1, fun _ ↦ ⟨ξ, hξ⟩, fun _ ↦ y₀, fun n ↦ ?_⟩
    simp
  · refine ⟨0, Fin.elim0, Fin.elim0, fun n ↦ ?_⟩
    simp
  · rintro f₁ f₂ _ _ ⟨m₁, ξ₁, v₁, h₁⟩ ⟨m₂, ξ₂, v₂, h₂⟩
    refine ⟨m₁ + m₂, Fin.append ξ₁ ξ₂, Fin.append v₁ v₂, fun n ↦ ?_⟩
    rw [lp.coeFn_add, Pi.add_apply, h₁ n, h₂ n, Fin.sum_univ_add]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp
  · rintro c f _ ⟨m, ξ, v, h⟩
    refine ⟨m, ξ, fun i ↦ c • v i, fun n ↦ ?_⟩
    rw [lp.coeFn_smul, Pi.smul_apply, h n, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_comm]

private lemma exists_recurrence_period {m : ℕ} (ξ : Fin m → Metric.sphere (0 : ℂ) 1)
    (N : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ p : ℕ, N + 1 ≤ p ∧ ∀ i : Fin m, ‖(ξ i : ℂ) ^ p - 1‖ < δ := by
  let T := Fin m → Metric.sphere (0 : ℂ) 1
  have : CompactSpace (Metric.sphere (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : ℂ) 1)
  let u : ℕ → T := fun k i ↦
    ⟨(ξ i : ℂ) ^ ((N + 1) * k), by
      rw [mem_sphere_zero_iff_norm, norm_pow, mem_sphere_zero_iff_norm.mp (ξ i).2, one_pow]⟩
  obtain ⟨x, _, φ, hφ_mono, hφ_tend⟩ := isCompact_univ.tendsto_subseq fun k ↦ Set.mem_univ (u k)
  obtain ⟨K, hK⟩ := Metric.cauchySeq_iff.mp hφ_tend.cauchySeq δ hδ
  have hab : φ K < φ (K + 1) := hφ_mono (Nat.lt_succ_self K)
  let p := (N + 1) * (φ (K + 1) - φ K)
  refine ⟨p, ?_, fun i ↦ ?_⟩
  · have hpos : 1 ≤ φ (K + 1) - φ K := Nat.sub_pos_of_lt hab
    simpa [p] using Nat.mul_le_mul_left (N + 1) hpos
  · have hdist_pi : dist (u (φ (K + 1)) i) (u (φ K) i) ≤ dist (u (φ (K + 1))) (u (φ K)) :=
      dist_le_pi_dist (u (φ (K + 1))) (u (φ K)) i
    have hdist_lt : dist (u (φ (K + 1))) (u (φ K)) < δ :=
      hK (K + 1) (Nat.le_succ K) K le_rfl
    have hexp : (N + 1) * φ (K + 1) = (N + 1) * φ K + p := by
      dsimp [p]
      rw [← Nat.mul_add, Nat.add_sub_of_le hab.le]
    have hnorm_z : ‖(ξ i : ℂ)‖ = 1 := mem_sphere_zero_iff_norm.mp (ξ i).2
    have hfactor :
        (ξ i : ℂ) ^ ((N + 1) * φ (K + 1)) - (ξ i : ℂ) ^ ((N + 1) * φ K) =
          (ξ i : ℂ) ^ ((N + 1) * φ K) * ((ξ i : ℂ) ^ p - 1) := by
      rw [hexp, pow_add, mul_sub, mul_one]
    have hdist_eq : dist (u (φ (K + 1)) i) (u (φ K) i) = ‖(ξ i : ℂ) ^ p - 1‖ := by
      rw [Subtype.dist_eq, dist_eq_norm]
      change ‖(ξ i : ℂ) ^ ((N + 1) * φ (K + 1)) - (ξ i : ℂ) ^ ((N + 1) * φ K)‖ = _
      rw [hfactor, norm_mul, norm_pow, hnorm_z, one_pow, one_mul]
    rw [← hdist_eq]
    exact lt_of_le_of_lt hdist_pi hdist_lt

private lemma norm_restrictZToNat_eq_of_mem_apSpanZ {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] {f : lp (fun _ : ℤ ↦ X) ∞} (hf : f ∈ apSpanZ X) :
    ‖restrictZToNat X f‖ = ‖f‖ := by
  refine le_antisymm (norm_restrictZToNat_le f) ?_
  refine lp.norm_le_of_forall_le (norm_nonneg _) fun n₀ ↦ ?_
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨m, ξ, v, hf_rep⟩ := exists_trig_rep_of_mem_apSpanZ hf
  let C : ℝ := (∑ i : Fin m, ‖v i‖) + 1
  have hCpos : 0 < C := by
    have hsum_nn : 0 ≤ ∑ i : Fin m, ‖v i‖ := Finset.sum_nonneg fun i _ ↦ norm_nonneg _
    linarith
  let N : ℕ := Int.natAbs n₀
  obtain ⟨p, hp_ge, hp_close⟩ := exists_recurrence_period ξ N (div_pos hε hCpos)
  have hnonneg : 0 ≤ n₀ + (p : ℤ) := by
    dsimp [N] at hp_ge
    omega
  let m₀ : ℕ := (n₀ + (p : ℤ)).toNat
  have hm₀ : (m₀ : ℤ) = n₀ + (p : ℤ) := Int.toNat_of_nonneg hnonneg
  have hdiff : ‖f (m₀ : ℤ) - f n₀‖ ≤ ε := by
    have hsub_eq :
        f (m₀ : ℤ) - f n₀ =
          ∑ i : Fin m, ((ξ i : ℂ) ^ n₀ * ((ξ i : ℂ) ^ p - 1)) • v i := by
      rw [hf_rep (m₀ : ℤ), hf_rep n₀, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hξ0 : (ξ i : ℂ) ≠ 0 := by
        intro h0
        have := (ξ i).2
        simp [h0] at this
      rw [← sub_smul, hm₀, zpow_add₀ hξ0, zpow_natCast, mul_sub, mul_one]
    rw [hsub_eq]
    calc
      ‖∑ i : Fin m, ((ξ i : ℂ) ^ n₀ * ((ξ i : ℂ) ^ p - 1)) • v i‖
        ≤ ∑ i : Fin m, ‖((ξ i : ℂ) ^ n₀ * ((ξ i : ℂ) ^ p - 1)) • v i‖ := norm_sum_le _ _
      _ = ∑ i : Fin m, ‖(ξ i : ℂ) ^ p - 1‖ * ‖v i‖ := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hnorm_z : ‖(ξ i : ℂ)‖ = 1 := mem_sphere_zero_iff_norm.mp (ξ i).2
        rw [norm_smul, norm_mul, norm_zpow, hnorm_z, one_zpow, one_mul]
      _ ≤ ∑ i : Fin m, (ε / C) * ‖v i‖ := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        exact mul_le_mul_of_nonneg_right (hp_close i).le (norm_nonneg _)
      _ = (ε / C) * ∑ i : Fin m, ‖v i‖ := by rw [← Finset.mul_sum]
      _ ≤ (ε / C) * C := by
        refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hε.le hCpos.le)
        dsimp [C]
        linarith
      _ = ε := div_mul_cancel₀ ε hCpos.ne'
  calc
    ‖f n₀‖ ≤ ‖f (m₀ : ℤ)‖ + ‖f (m₀ : ℤ) - f n₀‖ := by
      simpa [sub_add_cancel] using norm_add_le (f n₀ - f (m₀ : ℤ)) (f (m₀ : ℤ)) |>.trans_eq
        (by rw [norm_sub_rev, add_comm])
    _ ≤ ‖restrictZToNat X f m₀‖ + ε := add_le_add_right hdiff _
    _ ≤ ‖restrictZToNat X f‖ + ε :=
      add_le_add_left (lp.norm_apply_le_norm ENNReal.top_ne_zero (restrictZToNat X f) m₀) ε

/-- **Restriction Isometry Theorem**: restricting a bilateral almost periodic sequence
`f ∈ AP(ℤ, X)` to `ℕ` preserves its supremum norm (`‖restrictZToNat X f‖ = ‖f‖`). -/
theorem norm_restrictZToNat_eq {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {f : lp (fun _ : ℤ ↦ X) ∞} (hf : f ∈ apSubmoduleZ X) :
    ‖restrictZToNat X f‖ = ‖f‖ := by
  have hmem : f ∈ closure (apSpanZ X : Set (lp (fun _ : ℤ ↦ X) ∞)) :=
    mem_apSubmoduleZ_iff.mp hf
  have heqOn : Set.EqOn (fun g : lp (fun _ : ℤ ↦ X) ∞ ↦ ‖restrictZToNat X g‖)
      (fun g : lp (fun _ : ℤ ↦ X) ∞ ↦ ‖g‖) (apSpanZ X : Set (lp (fun _ : ℤ ↦ X) ∞)) :=
    fun _ hg ↦ norm_restrictZToNat_eq_of_mem_apSpanZ hg
  exact heqOn.closure ((restrictZToNat X).continuous.norm) continuous_norm hmem

theorem norm_restrictZToNat_sub_eq {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {f₁ f₂ : lp (fun _ : ℤ ↦ X) ∞} (hf₁ : f₁ ∈ apSubmoduleZ X) (hf₂ : f₂ ∈ apSubmoduleZ X) :
    ‖restrictZToNat X f₁ - restrictZToNat X f₂‖ = ‖f₁ - f₂‖ := by
  rw [← map_sub]
  exact norm_restrictZToNat_eq ((apSubmoduleZ X).sub_mem hf₁ hf₂)

theorem restrictZToNat_injOn_apSubmoduleZ (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] :
    Set.InjOn (restrictZToNat X) (apSubmoduleZ X : Set (lp (fun _ : ℤ ↦ X) ∞)) := by
  intro f₁ hf₁ f₂ hf₂ heq
  rw [← sub_eq_zero, ← norm_eq_zero, ← norm_restrictZToNat_sub_eq hf₁ hf₂, heq, sub_self, norm_zero]

/-- When `X` is a complex Banach space, `AP(ℕ, X)` is norm-closed in `ℓ^∞(ℕ, X)`. -/
theorem isClosed_apSubmoduleNat (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] :
    IsClosed (apSubmoduleNat X : Set (lp (fun _ : ℕ ↦ X) ∞)) := by
  refine isSeqClosed_iff_isClosed.mp fun u g hu htend ↦ ?_
  choose f hf_mem hf_eq using fun k ↦ (mem_apSubmoduleNat_iff.mp (hu k))
  have hcauchy_f : CauchySeq f := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp htend.cauchySeq ε hε
    refine ⟨N, fun k hk j hj ↦ ?_⟩
    rw [dist_eq_norm, ← norm_restrictZToNat_sub_eq (hf_mem k) (hf_mem j), hf_eq k, hf_eq j,
      ← dist_eq_norm]
    exact hN k hk j hj
  obtain ⟨f₀, hf₀_mem, hf₀_tend⟩ :=
    cauchySeq_tendsto_of_isComplete (isClosed_apSubmoduleZ X).isComplete hf_mem hcauchy_f
  have htend' : Tendsto u atTop (𝓝 (restrictZToNat X f₀)) := by
    have hcomp := ((restrictZToNat X).continuous.tendsto f₀).comp hf₀_tend
    simpa [Function.comp_def, hf_eq] using hcomp
  rw [tendsto_nhds_unique htend htend']
  exact mem_apSubmoduleNat_iff.mpr ⟨f₀, hf₀_mem, rfl⟩

end RestrictionAndIsometry

section AsymptoticallyAlmostPeriodic

/-- The `ℂ`-submodule `AAP(ℕ, X) = c₀(X) ⊔ AP(ℕ, X)` of asymptotically almost periodic sequences
in `ℓ^∞(ℕ, X)` (`main.tex` lines 614–616). -/
def aapSubmodule (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] :
    Submodule ℂ (lp (fun _ : ℕ ↦ X) ∞) :=
  c0Submodule X ⊔ apSubmoduleNat X

/-- Characterization matching `main.tex` lines 614–616: `x ∈ AAP(ℕ, X)` iff `x = y + z` with
`y ∈ c₀(X)` and `z ∈ AP(ℕ, X)`. -/
theorem mem_aapSubmodule_iff {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {x : lp (fun _ : ℕ ↦ X) ∞} :
    x ∈ aapSubmodule X ↔ ∃ y ∈ c0Submodule X, ∃ z ∈ apSubmoduleNat X, x = y + z := by
  rw [aapSubmodule, Submodule.mem_sup]
  constructor
  · rintro ⟨y, hy, z, hz, rfl⟩
    exact ⟨y, hy, z, hz, rfl⟩
  · rintro ⟨y, hy, z, hz, rfl⟩
    exact ⟨y, hy, z, hz, rfl⟩

/-- Quantitative projection bound: for any null sequence `y ∈ c₀(X)` and any almost periodic
sequence `z ∈ AP(ℕ, X)`, `‖z‖ ≤ ‖y + z‖`. -/
theorem norm_le_norm_add_of_mem_c0_of_mem_apSubmoduleNat {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] {y z : lp (fun _ : ℕ ↦ X) ∞}
    (hy : y ∈ c0Submodule X) (hz : z ∈ apSubmoduleNat X) :
    ‖z‖ ≤ ‖y + z‖ := by
  obtain ⟨f, hf_mem, rfl⟩ := mem_apSubmoduleNat_iff.mp hz
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp (mem_c0Submodule_iff.mp hy) ε hε
  simp only [dist_zero_right] at hK
  have hfK_mem : shiftZ X (K : ℤ) f ∈ apSubmoduleZ X := shiftZ_mem_apSubmoduleZ (K : ℤ) hf_mem
  have hnorm_eq : ‖restrictZToNat X f‖ = ‖restrictZToNat X (shiftZ X (K : ℤ) f)‖ := by
    rw [norm_restrictZToNat_eq hf_mem, norm_restrictZToNat_eq hfK_mem, norm_shiftZ]
  rw [hnorm_eq]
  refine lp.norm_le_of_forall_le (add_nonneg (norm_nonneg _) hε.le) fun n ↦ ?_
  have hval : restrictZToNat X (shiftZ X (K : ℤ) f) n = restrictZToNat X f (n + K) := by
    simp
  rw [hval]
  have htri : ‖restrictZToNat X f (n + K)‖ ≤
      ‖(y + restrictZToNat X f) (n + K)‖ + ‖y (n + K)‖ := by
    have heq : restrictZToNat X f (n + K) =
        (y + restrictZToNat X f) (n + K) - y (n + K) := by
      simp
    rw [heq]
    exact norm_sub_le _ _
  calc
    ‖restrictZToNat X f (n + K)‖
      ≤ ‖(y + restrictZToNat X f) (n + K)‖ + ‖y (n + K)‖ := htri
    _ ≤ ‖y + restrictZToNat X f‖ + ε :=
      add_le_add (lp.norm_apply_le_norm ENNReal.top_ne_zero _ (n + K))
        (hK (n + K) (Nat.le_add_left K n)).le

/-- `c₀(X)` and `AP(ℕ, X)` intersect trivially (`c₀(X) ⊓ AP(ℕ, X) = ⊥`). -/
theorem disjoint_c0Submodule_apSubmoduleNat (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] :
    Disjoint (c0Submodule X) (apSubmoduleNat X) := by
  rw [Submodule.disjoint_def]
  intro z hz_c0 hz_ap
  have hneg : -z ∈ c0Submodule X := (c0Submodule X).neg_mem hz_c0
  have hbound := norm_le_norm_add_of_mem_c0_of_mem_apSubmoduleNat hneg hz_ap
  rw [neg_add_cancel, norm_zero] at hbound
  exact norm_eq_zero.mp (le_antisymm hbound (norm_nonneg z))

/-- Uniqueness of the decomposition `x = y + z` with `y ∈ c₀(X)` and `z ∈ AP(ℕ, X)`. -/
theorem unique_decomp_aapSubmodule {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {y₁ y₂ z₁ z₂ : lp (fun _ : ℕ ↦ X) ∞}
    (hy₁ : y₁ ∈ c0Submodule X) (hz₁ : z₁ ∈ apSubmoduleNat X)
    (hy₂ : y₂ ∈ c0Submodule X) (hz₂ : z₂ ∈ apSubmoduleNat X)
    (heq : y₁ + z₁ = y₂ + z₂) :
    y₁ = y₂ ∧ z₁ = z₂ := by
  have hz_eq : z₁ = z₂ := by
    have hdiff : y₁ - y₂ = z₂ - z₁ := by
      calc
        y₁ - y₂ = (y₁ + z₁) - (y₂ + z₁) := by abel
        _ = (y₂ + z₂) - (y₂ + z₁) := by rw [heq]
        _ = z₂ - z₁ := by abel
    have hmem_c0 : z₂ - z₁ ∈ c0Submodule X := by
      rw [← hdiff]
      exact (c0Submodule X).sub_mem hy₁ hy₂
    have hmem_ap : z₂ - z₁ ∈ apSubmoduleNat X := (apSubmoduleNat X).sub_mem hz₂ hz₁
    have hzero : z₂ - z₁ = 0 :=
      (Submodule.disjoint_def.mp (disjoint_c0Submodule_apSubmoduleNat X)) (z₂ - z₁) hmem_c0 hmem_ap
    exact (sub_eq_zero.mp hzero).symm
  refine ⟨?_, hz_eq⟩
  rw [hz_eq] at heq
  exact add_right_cancel heq

/-- When `X` is a complex Banach space, `AAP(ℕ, X)` is norm-closed in `ℓ^∞(ℕ, X)`. -/
theorem isClosed_aapSubmodule (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] :
    IsClosed (aapSubmodule X : Set (lp (fun _ : ℕ ↦ X) ∞)) := by
  refine isSeqClosed_iff_isClosed.mp fun x x₀ hx htend ↦ ?_
  choose y hy z hz hx_eq using fun k ↦ (mem_aapSubmodule_iff.mp (hx k))
  have hcauchy_z : CauchySeq z := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp htend.cauchySeq ε hε
    refine ⟨N, fun k hk j hj ↦ ?_⟩
    have hy_diff : y k - y j ∈ c0Submodule X := (c0Submodule X).sub_mem (hy k) (hy j)
    have hz_diff : z k - z j ∈ apSubmoduleNat X := (apSubmoduleNat X).sub_mem (hz k) (hz j)
    have hsum_eq : (y k - y j) + (z k - z j) = x k - x j := by
      rw [hx_eq k, hx_eq j]
      abel
    rw [dist_eq_norm]
    calc
      ‖z k - z j‖ ≤ ‖(y k - y j) + (z k - z j)‖ :=
        norm_le_norm_add_of_mem_c0_of_mem_apSubmoduleNat hy_diff hz_diff
      _ = ‖x k - x j‖ := congrArg norm hsum_eq
      _ = dist (x k) (x j) := (dist_eq_norm _ _).symm
      _ < ε := hN k hk j hj
  obtain ⟨z₀, hz₀_mem, hz₀_tend⟩ :=
    cauchySeq_tendsto_of_isComplete (isClosed_apSubmoduleNat X).isComplete hz hcauchy_z
  have hy_eq : ∀ k, y k = x k - z k := fun k ↦ eq_sub_of_add_eq (hx_eq k).symm
  have hy_tend : Tendsto y atTop (𝓝 (x₀ - z₀)) := by
    have hsub : Tendsto (fun k ↦ x k - z k) atTop (𝓝 (x₀ - z₀)) := htend.sub hz₀_tend
    rwa [← funext hy_eq] at hsub
  have hy₀_mem : x₀ - z₀ ∈ c0Submodule X :=
    (isClosed_c0Submodule X).mem_of_tendsto hy_tend (Eventually.of_forall hy)
  refine mem_aapSubmodule_iff.mpr ⟨x₀ - z₀, hy₀_mem, z₀, hz₀_mem, ?_⟩
  abel

/-- **Main theorem of Section 3**: over any complex Banach space `X`, the asymptotically almost
periodic sequence space `AAP(ℕ, X)` satisfies Condition H (`main.tex` lines 604–616). -/
instance conditionH_aapSubmodule (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] :
    ConditionH (aapSubmodule X) where
  isClosed := isClosed_aapSubmodule X
  biInvariant_shift x := by
    refine ⟨fun hx ↦ ?_, fun hsx ↦ ?_⟩
    · obtain ⟨y, hy, z, hz, rfl⟩ := mem_aapSubmodule_iff.mp hx
      obtain ⟨f, hf, rfl⟩ := mem_apSubmoduleNat_iff.mp hz
      refine mem_aapSubmodule_iff.mpr ⟨shiftOp X y,
        ((conditionH_c0Submodule X).biInvariant_shift y).mp hy,
        restrictZToNat X (shiftZ X 1 f),
        mem_apSubmoduleNat_iff.mpr ⟨shiftZ X 1 f, shiftZ_mem_apSubmoduleZ 1 hf, rfl⟩, ?_⟩
      rw [map_add, shiftOp_restrictZToNat]
    · obtain ⟨y, hy, z, hz, hs_eq⟩ := mem_aapSubmodule_iff.mp hsx
      obtain ⟨f, hf, rfl⟩ := mem_apSubmoduleNat_iff.mp hz
      let w : lp (fun _ : ℕ ↦ X) ∞ :=
        x - (rightShiftOp X y + restrictZToNat X (shiftZ X (-1) f))
      have hw_c0 : w ∈ c0Submodule X := by
        rw [mem_c0Submodule_iff]
        refine tendsto_atTop_of_eventually_const (i₀ := 1) fun n hn ↦ ?_
        cases n with
        | zero => omega
        | succ k =>
          have hxk : x (k + 1) = y k + f (k : ℤ) := by
            have := congrArg (fun s : lp (fun _ : ℕ ↦ X) ∞ ↦ s k) hs_eq
            simpa [shiftOp_apply, lp.coeFn_add, Pi.add_apply] using this
          simp [w, hxk]
      have hry_c0 : rightShiftOp X y ∈ c0Submodule X := by
        rw [(conditionH_c0Submodule X).biInvariant_shift]
        have hcomp : shiftOp X (rightShiftOp X y) = y :=
          DFunLike.congr_fun (shiftOp_comp_rightShiftOp (X := X)) y
        rwa [hcomp]
      refine mem_aapSubmodule_iff.mpr ⟨w + rightShiftOp X y, (c0Submodule X).add_mem hw_c0 hry_c0,
        restrictZToNat X (shiftZ X (-1) f),
        mem_apSubmoduleNat_iff.mpr ⟨shiftZ X (-1) f, shiftZ_mem_apSubmoduleZ (-1) hf, rfl⟩, ?_⟩
      dsimp [w]
      abel
  mapCLM_mem A x hx := by
    obtain ⟨y, hy, z, hz, rfl⟩ := mem_aapSubmodule_iff.mp hx
    obtain ⟨f, hf, rfl⟩ := mem_apSubmoduleNat_iff.mp hz
    refine mem_aapSubmodule_iff.mpr ⟨mapSeqCLM A y, mapSeqCLM_mem_c0 hy,
      restrictZToNat X (mapSeqZCLM A f),
      mem_apSubmoduleNat_iff.mpr ⟨mapSeqZCLM A f, mapSeqZCLM_mem_apSubmoduleZ A hf, rfl⟩, ?_⟩
    rw [map_add, mapSeqCLM_restrictZToNat]
  c0_le := le_sup_left

end AsymptoticallyAlmostPeriodic

section ConcreteAlmostPeriodicSequences

/-- Unilateral harmonic sequence `(ξ ^ n • y₀)_{n ∈ ℕ}` in `ℓ^∞(ℕ, X)` for `ξ` on the unit
circle `Γ = Metric.sphere (0 : ℂ) 1`. -/
def harmonicSeqNat {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (ξ : ℂ) (hξ : ξ ∈ Metric.sphere (0 : ℂ) 1) (y₀ : X) :
    lp (fun _ : ℕ ↦ X) ∞ :=
  restrictZToNat X (harmonicSeqZ ξ hξ y₀)

@[simp]
theorem harmonicSeqNat_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (ξ : ℂ) (hξ : ξ ∈ Metric.sphere (0 : ℂ) 1) (y₀ : X) (n : ℕ) :
    harmonicSeqNat ξ hξ y₀ n = ξ ^ n • y₀ := by
  simp [harmonicSeqNat]

theorem harmonicSeqNat_mem_apSubmoduleNat {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (ξ : ℂ) (hξ : ξ ∈ Metric.sphere (0 : ℂ) 1) (y₀ : X) :
    harmonicSeqNat ξ hξ y₀ ∈ apSubmoduleNat X :=
  mem_apSubmoduleNat_iff.mpr ⟨harmonicSeqZ ξ hξ y₀, harmonicSeqZ_mem_apSubmoduleZ ξ hξ y₀, rfl⟩

theorem harmonicSeqNat_mem_aapSubmodule {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (ξ : ℂ) (hξ : ξ ∈ Metric.sphere (0 : ℂ) 1) (y₀ : X) :
    harmonicSeqNat ξ hξ y₀ ∈ aapSubmodule X :=
  Submodule.mem_sup_right (harmonicSeqNat_mem_apSubmoduleNat ξ hξ y₀)

/-- Constant sequence `n ↦ y₀` in `ℓ^∞(ℕ, X)`. -/
def constSeqNat {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] (y₀ : X) :
    lp (fun _ : ℕ ↦ X) ∞ :=
  harmonicSeqNat 1 (by simp) y₀

@[simp]
theorem constSeqNat_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] (y₀ : X) (n : ℕ) :
    constSeqNat y₀ n = y₀ := by
  simp [constSeqNat]

theorem constSeqNat_mem_apSubmoduleNat {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (y₀ : X) :
    constSeqNat y₀ ∈ apSubmoduleNat X :=
  harmonicSeqNat_mem_apSubmoduleNat 1 (by simp) y₀

theorem constSeqNat_mem_aapSubmodule {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (y₀ : X) :
    constSeqNat y₀ ∈ aapSubmodule X :=
  harmonicSeqNat_mem_aapSubmodule 1 (by simp) y₀

/-- Alternating sequence `n ↦ (-1 : ℂ) ^ n • y₀` in `ℓ^∞(ℕ, X)`. -/
def altSeqNat {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] (y₀ : X) :
    lp (fun _ : ℕ ↦ X) ∞ :=
  harmonicSeqNat (-1) (by simp) y₀

@[simp]
theorem altSeqNat_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] (y₀ : X) (n : ℕ) :
    altSeqNat y₀ n = (-1 : ℂ) ^ n • y₀ := by
  simp [altSeqNat]

theorem altSeqNat_mem_apSubmoduleNat {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (y₀ : X) :
    altSeqNat y₀ ∈ apSubmoduleNat X :=
  harmonicSeqNat_mem_apSubmoduleNat (-1) (by simp) y₀

theorem altSeqNat_mem_aapSubmodule {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (y₀ : X) :
    altSeqNat y₀ ∈ aapSubmodule X :=
  harmonicSeqNat_mem_aapSubmodule (-1) (by simp) y₀

end ConcreteAlmostPeriodicSequences

end Papers.arxiv_0811_0544
