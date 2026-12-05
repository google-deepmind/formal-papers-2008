module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Jun Tanaka, "An isomorphism between the completion of an
algebra and its Caratheodory Extension", arXiv:0803.1749v1 (2008-03-12),
https://arxiv.org/abs/0803.1749. Original paper copyright (c) 2008 the author,
licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
provided without warranties (see
https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See
README.md. -/

public import Mathlib.MeasureTheory.OuterMeasure.OfAddContent
public import Mathlib.MeasureTheory.SetAlgebra
public import Mathlib.Topology.MetricSpace.Completion

/-!
# Completion of an Algebra of Sets and Carathéodory Outer Measure

This file develops the foundational constructions from Section 1 and Definition 1 of Jun Tanaka,
*An isomorphism between the completion of an algebra and its Caratheodory Extension*
(`arXiv:0803.1749v1`, `2008-03-12`), for an algebra of sets `Ω` on `X` equipped with an additive
content `μ : AddContent ℝ≥0∞ Ω`.

## Main declarations

* `Papers.«arxiv-0803.1749».caratheodoryOuterMeasure`: the Carathéodory outer measure
  induced by `μ` on `Ω`, with its infimum characterization and equality on `Ω` under
  `μ.IsSigmaSubadditive`.
* `Papers.«arxiv-0803.1749».SymmDiffNull`: the symmetric-difference null equivalence
  `caratheodoryOuterMeasure hΩ μ (A ∆ B) = 0`, with equivalence and Boolean congruence laws.
* `Papers.«arxiv-0803.1749».IsMuCauchy`: the `μ`-Cauchy condition on sequences of sets in
  `Ω`, closure under Boolean set operations, and subsequence equivalence.
* `Papers.«arxiv-0803.1749».setAlgebraSetoid` and
  `Papers.«arxiv-0803.1749».SetAlgebraQuotient`: the quotient Boolean algebra `Ω / ~` with
  its extended Fréchet–Nikodym metric (and finite `MetricSpace` when `μ Set.univ ≠ ∞`).
* `Papers.«arxiv-0803.1749».SetAlgebraCompletion`: the completion of
  `SetAlgebraQuotient hΩ μ` with lifted `BooleanAlgebra`, `CompleteSpace`, `MetricSpace`,
  sequence constructor `completionMk`, and `exists_rep_of_mem_completion`.
* `Papers.«arxiv-0803.1749».completionMeasure`: the lifted valuation `dist E ⊥` on
  `SetAlgebraCompletion hΩ μ`, with monotonicity, modularity, disjointness equivalences, and
  finite additivity.
* `Papers.«arxiv-0803.1749».completionSigmaUnion`: the countable union in
  `SetAlgebraCompletion hΩ μ` as the Cauchy limit of finite partial unions, with its defining
  properties, uniqueness, and least-upper-bound characterization.

## Source correspondence

* `main.tex` (`arXiv:0803.1749v1`), Section 1 (Introduction, lines
  54–82): `caratheodoryOuterMeasure`, `IsMuCauchy`, `SetAlgebraQuotient`, `SetAlgebraCompletion`,
  `completionMk`, `completionMeasure`, and `completionSigmaUnion`.
* `main.tex`, Section 2, Definition 1 (`A = B a.e.`, lines
  117–120): `SymmDiffNull`.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal symmDiff Topology Uniformity

namespace Papers.arxiv_0803_1749

variable {X : Type*} {Ω : Set (Set X)}

/-! ### Private Set-Algebra and Content Helpers -/

private lemma symmDiff_mem_algebra (hΩ : IsSetAlgebra Ω) {A B : Set X}
    (hA : A ∈ Ω) (hB : B ∈ Ω) : A ∆ B ∈ Ω :=
  hΩ.union_mem (hΩ.sdiff_mem hA hB) (hΩ.sdiff_mem hB hA)

private lemma addContent_le_add_of_subset_union (hΩ : IsSetAlgebra Ω) (μ : AddContent ℝ≥0∞ Ω)
    {s u v : Set X} (hs : s ∈ Ω) (hu : u ∈ Ω) (hv : v ∈ Ω) (hsub : s ⊆ u ∪ v) :
    μ s ≤ μ u + μ v :=
  (addContent_mono hΩ.isSetRing.isSetSemiring hs (hΩ.union_mem hu hv) hsub).trans
    (addContent_union_le hΩ.isSetRing hu hv)

private lemma addContent_le_univ (hΩ : IsSetAlgebra Ω) (μ : AddContent ℝ≥0∞ Ω) {s : Set X}
    (hs : s ∈ Ω) : μ s ≤ μ Set.univ :=
  addContent_mono hΩ.isSetRing.isSetSemiring hs hΩ.univ_mem (subset_univ s)

private lemma addContent_ne_top (hΩ : IsSetAlgebra Ω) {μ : AddContent ℝ≥0∞ Ω}
    (hμ : μ Set.univ ≠ ∞) {s : Set X} (hs : s ∈ Ω) : μ s ≠ ∞ :=
  ne_top_of_le_ne_top hμ (addContent_le_univ hΩ μ hs)

private lemma inter_symmDiff_inter_subset {A₁ A₂ B₁ B₂ : Set X} :
    (A₁ ∩ A₂) ∆ (B₁ ∩ B₂) ⊆ A₁ ∆ B₁ ∪ A₂ ∆ B₂ := fun _ hx ↦ by
  simp only [mem_symmDiff, mem_union, mem_inter_iff] at hx ⊢; tauto

private lemma sdiff_symmDiff_sdiff_subset {A₁ A₂ B₁ B₂ : Set X} :
    (A₁ \ A₂) ∆ (B₁ \ B₂) ⊆ A₁ ∆ B₁ ∪ A₂ ∆ B₂ := fun _ hx ↦ by
  simp only [mem_symmDiff, mem_union, Set.mem_sdiff] at hx ⊢; tauto

private lemma symmDiff_symmDiff_symmDiff_subset {A₁ A₂ B₁ B₂ : Set X} :
    (A₁ ∆ A₂) ∆ (B₁ ∆ B₂) ⊆ A₁ ∆ B₁ ∪ A₂ ∆ B₂ := fun _ hx ↦ by
  simp only [mem_symmDiff, mem_union] at hx ⊢; tauto

private lemma union_symmDiff_union_le {B : Type*} [BooleanAlgebra B] (a₁ a₂ b₁ b₂ : B) :
    (a₁ ⊔ a₂) ∆ (b₁ ⊔ b₂) ≤ a₁ ∆ b₁ ⊔ a₂ ∆ b₂ := by
  rw [symmDiff_le_iff]
  refine ⟨sup_le ?_ ?_, sup_le ?_ ?_⟩
  · exact (le_symmDiff_sup_right a₁ b₁).trans
      (sup_le (le_sup_left.trans le_sup_right) (le_sup_left.trans le_sup_left))
  · exact (le_symmDiff_sup_right a₂ b₂).trans
      (sup_le (le_sup_right.trans le_sup_right) (le_sup_right.trans le_sup_left))
  · exact (le_symmDiff_sup_left a₁ b₁).trans
      (sup_le (le_sup_left.trans le_sup_right) (le_sup_left.trans le_sup_left))
  · exact (le_symmDiff_sup_left a₂ b₂).trans
      (sup_le (le_sup_right.trans le_sup_right) (le_sup_right.trans le_sup_left))

/-! ### 1. Carathéodory Outer Measure and Symmetric-Difference Null Equivalence -/

/-- The Carathéodory outer measure on `X` induced by an additive content `μ` on an algebra of
sets `Ω`. -/
@[expose] noncomputable def caratheodoryOuterMeasure (hΩ : IsSetAlgebra Ω) (μ : AddContent ℝ≥0∞ Ω) :
    OuterMeasure X :=
  inducedOuterMeasure (fun x _ ↦ μ x) hΩ.empty_mem addContent_empty

/-- Definitional unfolding of `Papers.«arxiv-0803.1749».caratheodoryOuterMeasure`. -/
theorem caratheodoryOuterMeasure_def (hΩ : IsSetAlgebra Ω) (μ : AddContent ℝ≥0∞ Ω) :
    caratheodoryOuterMeasure hΩ μ =
      inducedOuterMeasure (fun x _ ↦ μ x) hΩ.empty_mem addContent_empty := rfl

/-- Explicit countable-cover infimum formula for `caratheodoryOuterMeasure`: the infimum of
`∑' i, μ (t i)` over sequences `t : ℕ → Set X` in `Ω` covering `A`. -/
theorem caratheodoryOuterMeasure_eq_iInf (hΩ : IsSetAlgebra Ω) (μ : AddContent ℝ≥0∞ Ω)
    (A : Set X) :
    caratheodoryOuterMeasure hΩ μ A =
      ⨅ (t : ℕ → Set X) (_ : ∀ i, t i ∈ Ω) (_ : A ⊆ ⋃ i, t i), ∑' i, μ (t i) := by
  rw [caratheodoryOuterMeasure_def, inducedOuterMeasure,
    OuterMeasure.ofFunction_eq_iInf_mem _ _ (fun _ hs ↦ extend_eq_top _ hs)]
  refine iInf_congr fun t ↦ iInf_congr fun ht ↦ iInf_congr fun _ ↦ ?_
  exact tsum_congr fun i ↦ extend_eq _ (ht i)

/-- On sets `s ∈ Ω`, the Carathéodory outer measure is bounded above by `μ s`. -/
theorem caratheodoryOuterMeasure_le_of_mem (hΩ : IsSetAlgebra Ω) (μ : AddContent ℝ≥0∞ Ω)
    {s : Set X} (hs : s ∈ Ω) : caratheodoryOuterMeasure hΩ μ s ≤ μ s :=
  le_inducedOuterMeasure.mp le_rfl s hs

/-- When `μ` is σ-subadditive on `Ω`, `caratheodoryOuterMeasure` coincides with `μ` on `Ω`. -/
theorem caratheodoryOuterMeasure_eq (hΩ : IsSetAlgebra Ω) {μ : AddContent ℝ≥0∞ Ω}
    (hσ : μ.IsSigmaSubadditive) {s : Set X} (hs : s ∈ Ω) :
    caratheodoryOuterMeasure hΩ μ s = μ s :=
  μ.inducedOuterMeasure_eq hΩ.isSetRing.isSetSemiring hσ hs

/-- For every subset `A : Set X`, `caratheodoryOuterMeasure hΩ μ A ≤ μ Set.univ`. -/
theorem caratheodoryOuterMeasure_le_univ (hΩ : IsSetAlgebra Ω) (μ : AddContent ℝ≥0∞ Ω)
    (A : Set X) : caratheodoryOuterMeasure hΩ μ A ≤ μ Set.univ :=
  (measure_mono (subset_univ A)).trans (caratheodoryOuterMeasure_le_of_mem hΩ μ hΩ.univ_mem)

/-- If `μ Set.univ ≠ ∞`, then `caratheodoryOuterMeasure` is everywhere finite (`< ∞`). -/
theorem caratheodoryOuterMeasure_lt_top (hΩ : IsSetAlgebra Ω) {μ : AddContent ℝ≥0∞ Ω}
    (hμ : μ Set.univ ≠ ∞) (A : Set X) : caratheodoryOuterMeasure hΩ μ A < ∞ :=
  (caratheodoryOuterMeasure_le_univ hΩ μ A).trans_lt (lt_top_iff_ne_top.mpr hμ)

/-- If `μ Set.univ ≠ ∞`, then `caratheodoryOuterMeasure hΩ μ A ≠ ∞` for every `A : Set X`. -/
theorem caratheodoryOuterMeasure_ne_top (hΩ : IsSetAlgebra Ω) {μ : AddContent ℝ≥0∞ Ω}
    (hμ : μ Set.univ ≠ ∞) (A : Set X) : caratheodoryOuterMeasure hΩ μ A ≠ ∞ :=
  (caratheodoryOuterMeasure_lt_top hΩ hμ A).ne

/-- Almost-everywhere equality of sets with respect to `caratheodoryOuterMeasure hΩ μ`:
`SymmDiffNull hΩ μ A B` holds iff `caratheodoryOuterMeasure hΩ μ (A ∆ B) = 0`. -/
@[expose] def SymmDiffNull (hΩ : IsSetAlgebra Ω) (μ : AddContent ℝ≥0∞ Ω) (A B : Set X) : Prop :=
  caratheodoryOuterMeasure hΩ μ (A ∆ B) = 0

/-- Definitional unfolding of `Papers.«arxiv-0803.1749».SymmDiffNull`. -/
theorem symmDiffNull_def (hΩ : IsSetAlgebra Ω) (μ : AddContent ℝ≥0∞ Ω) (A B : Set X) :
    SymmDiffNull hΩ μ A B = (caratheodoryOuterMeasure hΩ μ (A ∆ B) = 0) := rfl

/-- Characterization of `SymmDiffNull` as vanishing outer measure of the symmetric difference. -/
@[simp, grind =] theorem symmDiffNull_iff (hΩ : IsSetAlgebra Ω) (μ : AddContent ℝ≥0∞ Ω)
    (A B : Set X) : SymmDiffNull hΩ μ A B ↔ caratheodoryOuterMeasure hΩ μ (A ∆ B) = 0 := Iff.rfl

/-- Characterization of `SymmDiffNull` as `a.e.` set equality for `caratheodoryOuterMeasure`. -/
theorem symmDiffNull_iff_ae_eq (hΩ : IsSetAlgebra Ω) (μ : AddContent ℝ≥0∞ Ω) (A B : Set X) :
    SymmDiffNull hΩ μ A B ↔ A =ᵐ[caratheodoryOuterMeasure hΩ μ] B :=
  (symmDiffNull_iff hΩ μ A B).trans measure_symmDiff_eq_zero_iff

namespace SymmDiffNull

/-- Reflexivity of `SymmDiffNull`. -/
theorem refl (hΩ : IsSetAlgebra Ω) (μ : AddContent ℝ≥0∞ Ω) (A : Set X) :
    SymmDiffNull hΩ μ A A := by simp

/-- Symmetry of `SymmDiffNull`. -/
theorem symm {hΩ : IsSetAlgebra Ω} {μ : AddContent ℝ≥0∞ Ω} {A B : Set X}
    (h : SymmDiffNull hΩ μ A B) : SymmDiffNull hΩ μ B A := by
  rwa [symmDiffNull_iff, symmDiff_comm, ← symmDiffNull_iff]

/-- Transitivity of `SymmDiffNull`. -/
theorem trans {hΩ : IsSetAlgebra Ω} {μ : AddContent ℝ≥0∞ Ω} {A B C : Set X}
    (hAB : SymmDiffNull hΩ μ A B) (hBC : SymmDiffNull hΩ μ B C) : SymmDiffNull hΩ μ A C := by
  rw [symmDiffNull_iff_ae_eq] at hAB hBC ⊢; exact hAB.trans hBC

/-- Congruence of `SymmDiffNull` under complementation. -/
theorem compl {hΩ : IsSetAlgebra Ω} {μ : AddContent ℝ≥0∞ Ω} {A B : Set X}
    (h : SymmDiffNull hΩ μ A B) : SymmDiffNull hΩ μ Aᶜ Bᶜ := by simpa [symmDiffNull_iff] using h

/-- Congruence of `SymmDiffNull` under binary union. -/
theorem union {hΩ : IsSetAlgebra Ω} {μ : AddContent ℝ≥0∞ Ω} {A₁ A₂ B₁ B₂ : Set X}
    (h₁ : SymmDiffNull hΩ μ A₁ B₁) (h₂ : SymmDiffNull hΩ μ A₂ B₂) :
    SymmDiffNull hΩ μ (A₁ ∪ A₂) (B₁ ∪ B₂) := by
  rw [symmDiffNull_iff_ae_eq] at h₁ h₂ ⊢; exact ae_eq_set_union h₁ h₂

/-- Congruence of `SymmDiffNull` under binary intersection. -/
theorem inter {hΩ : IsSetAlgebra Ω} {μ : AddContent ℝ≥0∞ Ω} {A₁ A₂ B₁ B₂ : Set X}
    (h₁ : SymmDiffNull hΩ μ A₁ B₁) (h₂ : SymmDiffNull hΩ μ A₂ B₂) :
    SymmDiffNull hΩ μ (A₁ ∩ A₂) (B₁ ∩ B₂) := by
  rw [symmDiffNull_iff_ae_eq] at h₁ h₂ ⊢; exact ae_eq_set_inter h₁ h₂

/-- Congruence of `SymmDiffNull` under set difference. -/
theorem sdiff {hΩ : IsSetAlgebra Ω} {μ : AddContent ℝ≥0∞ Ω} {A₁ A₂ B₁ B₂ : Set X}
    (h₁ : SymmDiffNull hΩ μ A₁ B₁) (h₂ : SymmDiffNull hΩ μ A₂ B₂) :
    SymmDiffNull hΩ μ (A₁ \ A₂) (B₁ \ B₂) := by
  rw [symmDiffNull_iff_ae_eq] at h₁ h₂ ⊢; exact ae_eq_set_sdiff h₁ h₂

/-- Congruence of `SymmDiffNull` under symmetric difference. -/
theorem symmDiff {hΩ : IsSetAlgebra Ω} {μ : AddContent ℝ≥0∞ Ω} {A₁ A₂ B₁ B₂ : Set X}
    (h₁ : SymmDiffNull hΩ μ A₁ B₁) (h₂ : SymmDiffNull hΩ μ A₂ B₂) :
    SymmDiffNull hΩ μ (A₁ ∆ A₂) (B₁ ∆ B₂) := by
  rw [symmDiffNull_iff_ae_eq] at h₁ h₂ ⊢; exact ae_eq_set_symmDiff h₁ h₂

/-- Congruence of `SymmDiffNull` under countable indexed unions. -/
theorem iUnion {hΩ : IsSetAlgebra Ω} {μ : AddContent ℝ≥0∞ Ω} {ι : Sort*} [Countable ι]
    {A B : ι → Set X} (h : ∀ i, SymmDiffNull hΩ μ (A i) (B i)) :
    SymmDiffNull hΩ μ (⋃ i, A i) (⋃ i, B i) :=
  measure_mono_null Set.iUnion_symmDiff_iUnion_subset (measure_iUnion_null h)

end SymmDiffNull

/-- Sets that agree modulo `caratheodoryOuterMeasure` null symmetric difference have equal
outer measure. -/
theorem caratheodoryOuterMeasure_eq_of_symmDiffNull {hΩ : IsSetAlgebra Ω}
    {μ : AddContent ℝ≥0∞ Ω} {A B : Set X} (h : SymmDiffNull hΩ μ A B) :
    caratheodoryOuterMeasure hΩ μ A = caratheodoryOuterMeasure hΩ μ B :=
  measure_congr ((symmDiffNull_iff_ae_eq hΩ μ A B).mp h)

/-! ### 2. `μ`-Cauchy Sequences -/

/-- A sequence of sets `B : ℕ → Set X` is `μ`-Cauchy if `μ (B m ∆ B n) → 0` as `m, n → ∞`. -/
@[expose] def IsMuCauchy (μ : AddContent ℝ≥0∞ Ω) (B : ℕ → Set X) : Prop :=
  Tendsto (fun p : ℕ × ℕ ↦ μ (B p.1 ∆ B p.2)) atTop (𝓝 0)

/-- Definitional unfolding of `Papers.«arxiv-0803.1749».IsMuCauchy`. -/
theorem isMuCauchy_def (μ : AddContent ℝ≥0∞ Ω) (B : ℕ → Set X) :
    IsMuCauchy μ B = Tendsto (fun p : ℕ × ℕ ↦ μ (B p.1 ∆ B p.2)) atTop (𝓝 0) := rfl

/-- Defining characterization of `Papers.«arxiv-0803.1749».IsMuCauchy`. -/
@[simp, grind =] theorem isMuCauchy_iff (μ : AddContent ℝ≥0∞ Ω) (B : ℕ → Set X) :
    IsMuCauchy μ B ↔ Tendsto (fun p : ℕ × ℕ ↦ μ (B p.1 ∆ B p.2)) atTop (𝓝 0) := Iff.rfl

/-- Real-valued characterization of `IsMuCauchy` for sequences in `Ω` when `μ Set.univ ≠ ∞`. -/
theorem isMuCauchy_iff_toReal (hΩ : IsSetAlgebra Ω) {μ : AddContent ℝ≥0∞ Ω}
    (hμ : μ Set.univ ≠ ∞) {B : ℕ → Set X} (hB : ∀ n, B n ∈ Ω) :
    IsMuCauchy μ B ↔ Tendsto (fun p : ℕ × ℕ ↦ (μ (B p.1 ∆ B p.2)).toReal) atTop (𝓝 0) :=
  (ENNReal.tendsto_toReal_zero_iff fun p : ℕ × ℕ ↦
    addContent_ne_top hΩ hμ (symmDiff_mem_algebra hΩ (hB p.1) (hB p.2))).symm

/-- Every constant sequence of sets is `μ`-Cauchy. -/
theorem isMuCauchy_const (μ : AddContent ℝ≥0∞ Ω) (A : Set X) : IsMuCauchy μ (fun _ ↦ A) := by
  simp [IsMuCauchy, addContent_empty]

private lemma isMuCauchy_of_le_add {μ : AddContent ℝ≥0∞ Ω} {A B C : ℕ → Set X}
    (hA : IsMuCauchy μ A) (hB : IsMuCauchy μ B)
    (hle : ∀ m n, μ (C m ∆ C n) ≤ μ (A m ∆ A n) + μ (B m ∆ B n)) : IsMuCauchy μ C := by
  have hsum : Tendsto (fun p : ℕ × ℕ ↦ μ (A p.1 ∆ A p.2) + μ (B p.1 ∆ B p.2)) atTop (𝓝 0) := by
    simpa only [add_zero] using hA.add hB
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ ↦ zero_le) (fun p ↦ hle p.1 p.2)

namespace IsMuCauchy

/-- The pointwise complement of a `μ`-Cauchy sequence is `μ`-Cauchy. -/
theorem compl {μ : AddContent ℝ≥0∞ Ω} {B : ℕ → Set X} (hB : IsMuCauchy μ B) :
    IsMuCauchy μ (fun n ↦ (B n)ᶜ) := by
  simpa [IsMuCauchy] using hB

/-- The pointwise union of two `μ`-Cauchy sequences in `Ω` is `μ`-Cauchy. -/
theorem union {μ : AddContent ℝ≥0∞ Ω} (hΩ : IsSetAlgebra Ω) {A B : ℕ → Set X}
    (hAm : ∀ n, A n ∈ Ω) (hBm : ∀ n, B n ∈ Ω) (hA : IsMuCauchy μ A) (hB : IsMuCauchy μ B) :
    IsMuCauchy μ (fun n ↦ A n ∪ B n) :=
  isMuCauchy_of_le_add hA hB fun m n ↦ addContent_le_add_of_subset_union hΩ μ
    (symmDiff_mem_algebra hΩ (hΩ.union_mem (hAm m) (hBm m)) (hΩ.union_mem (hAm n) (hBm n)))
    (symmDiff_mem_algebra hΩ (hAm m) (hAm n)) (symmDiff_mem_algebra hΩ (hBm m) (hBm n))
    Set.union_symmDiff_union_subset

/-- The pointwise intersection of two `μ`-Cauchy sequences in `Ω` is `μ`-Cauchy. -/
theorem inter {μ : AddContent ℝ≥0∞ Ω} (hΩ : IsSetAlgebra Ω) {A B : ℕ → Set X}
    (hAm : ∀ n, A n ∈ Ω) (hBm : ∀ n, B n ∈ Ω) (hA : IsMuCauchy μ A) (hB : IsMuCauchy μ B) :
    IsMuCauchy μ (fun n ↦ A n ∩ B n) :=
  isMuCauchy_of_le_add hA hB fun m n ↦ addContent_le_add_of_subset_union hΩ μ
    (symmDiff_mem_algebra hΩ (hΩ.inter_mem (hAm m) (hBm m)) (hΩ.inter_mem (hAm n) (hBm n)))
    (symmDiff_mem_algebra hΩ (hAm m) (hAm n)) (symmDiff_mem_algebra hΩ (hBm m) (hBm n))
    inter_symmDiff_inter_subset

/-- The pointwise set difference of two `μ`-Cauchy sequences in `Ω` is `μ`-Cauchy. -/
theorem sdiff {μ : AddContent ℝ≥0∞ Ω} (hΩ : IsSetAlgebra Ω) {A B : ℕ → Set X}
    (hAm : ∀ n, A n ∈ Ω) (hBm : ∀ n, B n ∈ Ω) (hA : IsMuCauchy μ A) (hB : IsMuCauchy μ B) :
    IsMuCauchy μ (fun n ↦ A n \ B n) :=
  isMuCauchy_of_le_add hA hB fun m n ↦ addContent_le_add_of_subset_union hΩ μ
    (symmDiff_mem_algebra hΩ (hΩ.sdiff_mem (hAm m) (hBm m)) (hΩ.sdiff_mem (hAm n) (hBm n)))
    (symmDiff_mem_algebra hΩ (hAm m) (hAm n)) (symmDiff_mem_algebra hΩ (hBm m) (hBm n))
    sdiff_symmDiff_sdiff_subset

/-- The pointwise symmetric difference of two `μ`-Cauchy sequences in `Ω` is `μ`-Cauchy. -/
theorem symmDiff {μ : AddContent ℝ≥0∞ Ω} (hΩ : IsSetAlgebra Ω) {A B : ℕ → Set X}
    (hAm : ∀ n, A n ∈ Ω) (hBm : ∀ n, B n ∈ Ω) (hA : IsMuCauchy μ A) (hB : IsMuCauchy μ B) :
    IsMuCauchy μ (fun n ↦ A n ∆ B n) :=
  isMuCauchy_of_le_add hA hB fun m n ↦ addContent_le_add_of_subset_union hΩ μ
    (symmDiff_mem_algebra hΩ (symmDiff_mem_algebra hΩ (hAm m) (hBm m))
      (symmDiff_mem_algebra hΩ (hAm n) (hBm n)))
    (symmDiff_mem_algebra hΩ (hAm m) (hAm n)) (symmDiff_mem_algebra hΩ (hBm m) (hBm n))
    symmDiff_symmDiff_symmDiff_subset

/-- Reindexing a `μ`-Cauchy sequence by any `f : ℕ → ℕ` tending to `atTop` produces a `μ`-Cauchy
sequence. -/
theorem comp_tendsto {μ : AddContent ℝ≥0∞ Ω} {B : ℕ → Set X} (hB : IsMuCauchy μ B)
    {f : ℕ → ℕ} (hf : Tendsto f atTop atTop) : IsMuCauchy μ (B ∘ f) := by
  rw [isMuCauchy_iff]
  have hf2 : Tendsto (Prod.map f f) atTop atTop := by
    rw [← prod_atTop_atTop_eq]; exact hf.prodMap hf
  exact hB.comp hf2

/-- Reindexing a `μ`-Cauchy sequence by `f : ℕ → ℕ` tending to `atTop` preserves equivalence to
`B`, i.e., `μ (B (f n) ∆ B n) → 0`. -/
theorem tendsto_subseq {μ : AddContent ℝ≥0∞ Ω} {B : ℕ → Set X} (hB : IsMuCauchy μ B)
    {f : ℕ → ℕ} (hf : Tendsto f atTop atTop) :
    Tendsto (fun n ↦ μ (B (f n) ∆ B n)) atTop (𝓝 0) :=
  hB.comp (by rw [← prod_atTop_atTop_eq]; exact hf.prodMk tendsto_id)

end IsMuCauchy

/-! ### 3. Quotient Boolean Algebra and Metric Structure -/

/-- Null symmetric-difference equivalence relation `A ~ B ↔ μ (A ∆ B) = 0` on
`{s : Set X // s ∈ Ω}`. -/
@[expose] def setAlgebraSetoid (hΩ : IsSetAlgebra Ω) (μ : AddContent ℝ≥0∞ Ω) :
    Setoid {s : Set X // s ∈ Ω} where
  r A B := μ (A.1 ∆ B.1) = 0
  iseqv :=
    { refl := fun _ ↦ by simp [addContent_empty]
      symm := fun h ↦ by rwa [symmDiff_comm]
      trans := fun {A B C} hAB hBC ↦ by
        have h1 := hΩ.union_mem (hΩ.sdiff_mem A.2 B.2) (hΩ.sdiff_mem B.2 A.2)
        have h2 := hΩ.union_mem (hΩ.sdiff_mem B.2 C.2) (hΩ.sdiff_mem C.2 B.2)
        have h3 := hΩ.union_mem (hΩ.sdiff_mem A.2 C.2) (hΩ.sdiff_mem C.2 A.2)
        have hle := (addContent_mono hΩ.isSetRing.isSetSemiring h3 (hΩ.union_mem h1 h2)
          (symmDiff_triangle A.1 B.1 C.1)).trans (addContent_union_le (m := μ) hΩ.isSetRing h1 h2)
        exact nonpos_iff_eq_zero.mp (hle.trans_eq (by
          change μ (A.1 ∆ B.1) + μ (B.1 ∆ C.1) = 0; rw [hAB, hBC, add_zero])) }

/-- Equivalence relation characterization for `Papers.«arxiv-0803.1749».setAlgebraSetoid`. -/
@[simp] theorem setAlgebraSetoid_rel_iff (hΩ : IsSetAlgebra Ω) (μ : AddContent ℝ≥0∞ Ω)
    {A B : {s : Set X // s ∈ Ω}} :
    setAlgebraSetoid hΩ μ A B ↔ μ (A.1 ∆ B.1) = 0 := Iff.rfl

/-- Quotient of an algebra of sets `Ω` modulo `μ`-null symmetric difference. -/
@[expose] def SetAlgebraQuotient (hΩ : IsSetAlgebra Ω) (μ : AddContent ℝ≥0∞ Ω) : Type _ :=
  Quotient (setAlgebraSetoid hΩ μ)

/-- Definitional unfolding of `Papers.«arxiv-0803.1749».SetAlgebraQuotient`. -/
theorem SetAlgebraQuotient_def (hΩ : IsSetAlgebra Ω) (μ : AddContent ℝ≥0∞ Ω) :
    SetAlgebraQuotient hΩ μ = Quotient (setAlgebraSetoid hΩ μ) := rfl

namespace SetAlgebraQuotient

/-- Equivalence class in `SetAlgebraQuotient hΩ μ` of a set `A ∈ Ω`. -/
@[expose] def mk (hΩ : IsSetAlgebra Ω) (μ : AddContent ℝ≥0∞ Ω) (A : Set X) (hA : A ∈ Ω) :
    SetAlgebraQuotient hΩ μ :=
  Quotient.mk (setAlgebraSetoid hΩ μ) ⟨A, hA⟩

/-- Definitional unfolding of `Papers.«arxiv-0803.1749».SetAlgebraQuotient.mk`. -/
theorem mk_def (hΩ : IsSetAlgebra Ω) (μ : AddContent ℝ≥0∞ Ω) (A : Set X) (hA : A ∈ Ω) :
    mk hΩ μ A hA = Quotient.mk (setAlgebraSetoid hΩ μ) ⟨A, hA⟩ := rfl

/-- Induction principle for `SetAlgebraQuotient hΩ μ` along `SetAlgebraQuotient.mk`. -/
@[elab_as_elim] theorem ind {hΩ : IsSetAlgebra Ω} {μ : AddContent ℝ≥0∞ Ω}
    {motive : SetAlgebraQuotient hΩ μ → Prop}
    (h : ∀ (A : Set X) (hA : A ∈ Ω), motive (mk hΩ μ A hA))
    (a : SetAlgebraQuotient hΩ μ) : motive a :=
  Quotient.ind (fun A ↦ h A.1 A.2) a

private lemma ind₂ {hΩ : IsSetAlgebra Ω} {μ : AddContent ℝ≥0∞ Ω}
    {motive : SetAlgebraQuotient hΩ μ → SetAlgebraQuotient hΩ μ → Prop}
    (h : ∀ (A : Set X) (hA : A ∈ Ω) (B : Set X) (hB : B ∈ Ω),
      motive (mk hΩ μ A hA) (mk hΩ μ B hB))
    (a b : SetAlgebraQuotient hΩ μ) : motive a b :=
  Quotient.ind₂ (fun A B ↦ h A.1 A.2 B.1 B.2) a b

/-- Constructive `BooleanAlgebra` instance on `SetAlgebraQuotient hΩ μ`, ordered by
`[A] ≤ [B] ↔ μ (A \ B) = 0`. -/
instance instBooleanAlgebra (hΩ : IsSetAlgebra Ω) (μ : AddContent ℝ≥0∞ Ω) :
    BooleanAlgebra (SetAlgebraQuotient hΩ μ) :=
  let relZero : ∀ {C₁ C₂ A₁ A₂ B₁ B₂ : Set X}, C₁ ∈ Ω → C₂ ∈ Ω → A₁ ∈ Ω → A₂ ∈ Ω →
      B₁ ∈ Ω → B₂ ∈ Ω → μ (A₁ ∆ A₂) = 0 → μ (B₁ ∆ B₂) = 0 →
      C₁ ∆ C₂ ⊆ A₁ ∆ A₂ ∪ B₁ ∆ B₂ → μ (C₁ ∆ C₂) = 0 :=
    fun {C₁ C₂ A₁ A₂ B₁ B₂} hC₁ hC₂ hA₁ hA₂ hB₁ hB₂ hA hB hsub ↦ by
      have hC := hΩ.union_mem (hΩ.sdiff_mem hC₁ hC₂) (hΩ.sdiff_mem hC₂ hC₁)
      have hA_mem := hΩ.union_mem (hΩ.sdiff_mem hA₁ hA₂) (hΩ.sdiff_mem hA₂ hA₁)
      have hB_mem := hΩ.union_mem (hΩ.sdiff_mem hB₁ hB₂) (hΩ.sdiff_mem hB₂ hB₁)
      have hle := (addContent_mono hΩ.isSetRing.isSetSemiring hC (hΩ.union_mem hA_mem hB_mem)
        hsub).trans (addContent_union_le (m := μ) hΩ.isSetRing hA_mem hB_mem)
      exact nonpos_iff_eq_zero.mp (hle.trans_eq (by
        have hA' : μ (A₁ \ A₂ ∪ A₂ \ A₁) = 0 := hA
        have hB' : μ (B₁ \ B₂ ∪ B₂ \ B₁) = 0 := hB
        rw [hA', hB', add_zero]))
  let leZeroOfUnion : ∀ {C A B : Set X}, C ∈ Ω → A ∈ Ω → B ∈ Ω →
      μ A = 0 → μ B = 0 → C ⊆ A ∪ B → μ C = 0 :=
    fun hC hA hB hAz hBz hsub ↦
      nonpos_iff_eq_zero.mp <| ((addContent_mono hΩ.isSetRing.isSetSemiring hC
        (hΩ.union_mem hA hB) hsub).trans (addContent_union_le (m := μ) hΩ.isSetRing hA hB)).trans_eq
        (by rw [hAz, hBz, add_zero])
  { sup := Quotient.map₂ (fun A B ↦ ⟨A.1 ∪ B.1, hΩ.union_mem A.2 B.2⟩) fun A₁ A₂ hA B₁ B₂ hB ↦
      relZero (hΩ.union_mem A₁.2 B₁.2) (hΩ.union_mem A₂.2 B₂.2) A₁.2 A₂.2 B₁.2 B₂.2 hA hB
        Set.union_symmDiff_union_subset
    inf := Quotient.map₂ (fun A B ↦ ⟨A.1 ∩ B.1, hΩ.inter_mem A.2 B.2⟩) fun A₁ A₂ hA B₁ B₂ hB ↦
      relZero (hΩ.inter_mem A₁.2 B₁.2) (hΩ.inter_mem A₂.2 B₂.2) A₁.2 A₂.2 B₁.2 B₂.2 hA hB
        fun _ hx ↦ by simp only [mem_symmDiff, mem_union, mem_inter_iff] at hx ⊢; tauto
    compl := Quotient.map (fun A ↦ ⟨A.1ᶜ, hΩ.compl_mem A.2⟩) fun _ _ hA ↦ by
      change μ (_ᶜ ∆ _ᶜ) = 0; rwa [compl_symmDiff_compl]
    sdiff := Quotient.map₂ (fun A B ↦ ⟨A.1 \ B.1, hΩ.sdiff_mem A.2 B.2⟩) fun A₁ A₂ hA B₁ B₂ hB ↦
      relZero (hΩ.sdiff_mem A₁.2 B₁.2) (hΩ.sdiff_mem A₂.2 B₂.2) A₁.2 A₂.2 B₁.2 B₂.2 hA hB
        fun _ hx ↦ by simp only [mem_symmDiff, mem_union, Set.mem_sdiff] at hx ⊢; tauto
    himp := Quotient.map₂ (fun A B ↦ ⟨B.1 ∪ A.1ᶜ, hΩ.union_mem B.2 (hΩ.compl_mem A.2)⟩)
      fun A₁ A₂ hA B₁ B₂ hB ↦ relZero (hΩ.union_mem B₁.2 (hΩ.compl_mem A₁.2))
        (hΩ.union_mem B₂.2 (hΩ.compl_mem A₂.2)) B₁.2 B₂.2 (hΩ.compl_mem A₁.2)
        (hΩ.compl_mem A₂.2) hB (by simpa using hA) Set.union_symmDiff_union_subset
    top := Quotient.mk (setAlgebraSetoid hΩ μ) ⟨univ, hΩ.univ_mem⟩
    bot := Quotient.mk (setAlgebraSetoid hΩ μ) ⟨∅, hΩ.empty_mem⟩
    le := Quotient.lift₂ (fun A B ↦ μ (A.1 \ B.1) = 0) fun A₁ B₁ A₂ B₂ hA hB ↦ by
      have hs : μ ((A₁.1 \ B₁.1) ∆ (A₂.1 \ B₂.1)) = 0 :=
        relZero (hΩ.sdiff_mem A₁.2 B₁.2) (hΩ.sdiff_mem A₂.2 B₂.2) A₁.2 A₂.2 B₁.2 B₂.2 hA hB
          fun _ hx ↦ by simp only [mem_symmDiff, mem_union, Set.mem_sdiff] at hx ⊢; tauto
      have hsd := hΩ.union_mem (hΩ.sdiff_mem (hΩ.sdiff_mem A₁.2 B₁.2) (hΩ.sdiff_mem A₂.2 B₂.2))
        (hΩ.sdiff_mem (hΩ.sdiff_mem A₂.2 B₂.2) (hΩ.sdiff_mem A₁.2 B₁.2))
      have hs' : μ ((A₁.1 \ B₁.1) \ (A₂.1 \ B₂.1) ∪ (A₂.1 \ B₂.1) \ (A₁.1 \ B₁.1)) = 0 := hs
      refine congrArg (· = 0) (le_antisymm ?_ ?_)
      · exact ((addContent_mono hΩ.isSetRing.isSetSemiring (hΩ.sdiff_mem A₁.2 B₁.2)
          (hΩ.union_mem (hΩ.sdiff_mem A₂.2 B₂.2) hsd)
          (fun _ hx ↦ by simp only [mem_union, Set.mem_sdiff] at hx ⊢; tauto)).trans
          (addContent_union_le (m := μ) hΩ.isSetRing (hΩ.sdiff_mem A₂.2 B₂.2) hsd)).trans_eq
          (by rw [hs', add_zero])
      · exact ((addContent_mono hΩ.isSetRing.isSetSemiring (hΩ.sdiff_mem A₂.2 B₂.2)
          (hΩ.union_mem (hΩ.sdiff_mem A₁.2 B₁.2) hsd)
          (fun _ hx ↦ by simp only [mem_union, Set.mem_sdiff] at hx ⊢; tauto)).trans
          (addContent_union_le (m := μ) hΩ.isSetRing (hΩ.sdiff_mem A₁.2 B₁.2) hsd)).trans_eq
          (by rw [hs', add_zero])
    le_refl := Quotient.ind fun A ↦ by change μ (A.1 \ A.1) = 0; simp [addContent_empty]
    le_trans := fun q₁ q₂ q₃ ↦ by
      induction q₁, q₂ using Quotient.ind₂ with | _ A B =>
      induction q₃ using Quotient.ind with | _ C =>
      intro (hAB : μ (A.1 \ B.1) = 0) (hBC : μ (B.1 \ C.1) = 0)
      exact leZeroOfUnion (hΩ.sdiff_mem A.2 C.2) (hΩ.sdiff_mem A.2 B.2)
        (hΩ.sdiff_mem B.2 C.2) hAB hBC (sdiff_triangle A.1 B.1 C.1)
    le_antisymm := Quotient.ind₂ fun A B (hAB : μ (A.1 \ B.1) = 0)
        (hBA : μ (B.1 \ A.1) = 0) ↦ Quotient.sound <| by
      change μ (A.1 \ B.1 ∪ B.1 \ A.1) = 0
      exact leZeroOfUnion (hΩ.union_mem (hΩ.sdiff_mem A.2 B.2) (hΩ.sdiff_mem B.2 A.2))
        (hΩ.sdiff_mem A.2 B.2) (hΩ.sdiff_mem B.2 A.2) hAB hBA Subset.rfl
    le_sup_left := Quotient.ind₂ fun A B ↦ by
      change μ (A.1 \ (A.1 ∪ B.1)) = 0; rw [sdiff_eq_empty.mpr subset_union_left, addContent_empty]
    le_sup_right := Quotient.ind₂ fun A B ↦ by
      change μ (B.1 \ (A.1 ∪ B.1)) = 0; rw [sdiff_eq_empty.mpr subset_union_right, addContent_empty]
    sup_le := fun q₁ q₂ q₃ ↦ by
      induction q₁, q₂ using Quotient.ind₂ with | _ A B =>
      induction q₃ using Quotient.ind with | _ C =>
      intro (hAC : μ (A.1 \ C.1) = 0) (hBC : μ (B.1 \ C.1) = 0)
      change μ ((A.1 ∪ B.1) \ C.1) = 0; rw [union_sdiff_distrib]
      exact leZeroOfUnion (hΩ.union_mem (hΩ.sdiff_mem A.2 C.2) (hΩ.sdiff_mem B.2 C.2))
        (hΩ.sdiff_mem A.2 C.2) (hΩ.sdiff_mem B.2 C.2) hAC hBC Subset.rfl
    inf_le_left := Quotient.ind₂ fun A B ↦ by
      change μ ((A.1 ∩ B.1) \ A.1) = 0; rw [sdiff_eq_empty.mpr inter_subset_left, addContent_empty]
    inf_le_right := Quotient.ind₂ fun A B ↦ by
      change μ ((A.1 ∩ B.1) \ B.1) = 0; rw [sdiff_eq_empty.mpr inter_subset_right, addContent_empty]
    le_inf := fun q₁ q₂ q₃ ↦ by
      induction q₁, q₂ using Quotient.ind₂ with | _ A B =>
      induction q₃ using Quotient.ind with | _ C =>
      intro (hAB : μ (A.1 \ B.1) = 0) (hAC : μ (A.1 \ C.1) = 0)
      change μ (A.1 \ (B.1 ∩ C.1)) = 0; rw [sdiff_inter]
      exact leZeroOfUnion (hΩ.union_mem (hΩ.sdiff_mem A.2 B.2) (hΩ.sdiff_mem A.2 C.2))
        (hΩ.sdiff_mem A.2 B.2) (hΩ.sdiff_mem A.2 C.2) hAB hAC Subset.rfl
    le_sup_inf := fun q₁ q₂ q₃ ↦ by
      induction q₁, q₂ using Quotient.ind₂ with | _ A B =>
      induction q₃ using Quotient.ind with | _ C =>
      change μ (((A.1 ∪ B.1) ∩ (A.1 ∪ C.1)) \ (A.1 ∪ (B.1 ∩ C.1))) = 0
      rw [← union_inter_distrib_left, Set.sdiff_self, addContent_empty]
    inf_compl_le_bot := Quotient.ind fun A ↦ by
      change μ ((A.1 ∩ A.1ᶜ) \ ∅) = 0; simp [addContent_empty]
    top_le_sup_compl := Quotient.ind fun A ↦ by
      change μ (univ \ (A.1 ∪ A.1ᶜ)) = 0; simp [addContent_empty]
    le_top := Quotient.ind fun A ↦ by change μ (A.1 \ univ) = 0; simp [addContent_empty]
    bot_le := Quotient.ind fun A ↦ by change μ (∅ \ A.1) = 0; simp [addContent_empty]
    sdiff_eq := Quotient.ind₂ fun A B ↦
      congrArg (Quotient.mk (setAlgebraSetoid hΩ μ))
        (Subtype.ext (Set.sdiff_eq (s := A.1) (t := B.1)))
    himp_eq := Quotient.ind₂ fun _ _ ↦ rfl }

/-- `SetAlgebraQuotient hΩ μ` is inhabited by `⊥ = [∅]`. -/
instance instInhabited (hΩ : IsSetAlgebra Ω) (μ : AddContent ℝ≥0∞ Ω) :
    Inhabited (SetAlgebraQuotient hΩ μ) := ⟨⊥⟩

/-- The class of `∅` in `SetAlgebraQuotient hΩ μ` is `⊥`. -/
@[simp, grind =] theorem mk_empty (hΩ : IsSetAlgebra Ω) (μ : AddContent ℝ≥0∞ Ω) :
    mk hΩ μ ∅ hΩ.empty_mem = ⊥ := rfl

/-- The class of `Set.univ` in `SetAlgebraQuotient hΩ μ` is `⊤`. -/
@[simp, grind =] theorem mk_univ (hΩ : IsSetAlgebra Ω) (μ : AddContent ℝ≥0∞ Ω) :
    mk hΩ μ univ hΩ.univ_mem = ⊤ := rfl

/-- `SetAlgebraQuotient.mk` maps set complements to Boolean complements. -/
@[simp, grind =] theorem mk_compl (hΩ : IsSetAlgebra Ω) (μ : AddContent ℝ≥0∞ Ω)
    {A : Set X} (hA : A ∈ Ω) :
    mk hΩ μ Aᶜ (hΩ.compl_mem hA) = (mk hΩ μ A hA)ᶜ := rfl

/-- `SetAlgebraQuotient.mk` maps binary unions to Boolean joins. -/
@[simp, grind =] theorem mk_union (hΩ : IsSetAlgebra Ω) (μ : AddContent ℝ≥0∞ Ω)
    {A B : Set X} (hA : A ∈ Ω) (hB : B ∈ Ω) :
    mk hΩ μ (A ∪ B) (hΩ.union_mem hA hB) = mk hΩ μ A hA ⊔ mk hΩ μ B hB := rfl

/-- `SetAlgebraQuotient.mk` maps binary intersections to Boolean meets. -/
@[simp, grind =] theorem mk_inter (hΩ : IsSetAlgebra Ω) (μ : AddContent ℝ≥0∞ Ω)
    {A B : Set X} (hA : A ∈ Ω) (hB : B ∈ Ω) :
    mk hΩ μ (A ∩ B) (hΩ.inter_mem hA hB) = mk hΩ μ A hA ⊓ mk hΩ μ B hB := rfl

/-- `SetAlgebraQuotient.mk` maps set differences to Boolean differences. -/
@[simp, grind =] theorem mk_sdiff (hΩ : IsSetAlgebra Ω) (μ : AddContent ℝ≥0∞ Ω)
    {A B : Set X} (hA : A ∈ Ω) (hB : B ∈ Ω) :
    mk hΩ μ (A \ B) (hΩ.sdiff_mem hA hB) = mk hΩ μ A hA \ mk hΩ μ B hB := rfl

/-- `SetAlgebraQuotient.mk` maps symmetric differences to Boolean symmetric differences. -/
@[simp, grind =] theorem mk_symmDiff (hΩ : IsSetAlgebra Ω) (μ : AddContent ℝ≥0∞ Ω)
    {A B : Set X} (hA : A ∈ Ω) (hB : B ∈ Ω) :
    mk hΩ μ (A ∆ B) (hΩ.union_mem (hΩ.sdiff_mem hA hB) (hΩ.sdiff_mem hB hA)) =
      mk hΩ μ A hA ∆ mk hΩ μ B hB := rfl

/-- Two sets in `Ω` represent the same element of `SetAlgebraQuotient hΩ μ` iff their symmetric
difference has `μ`-content zero. -/
@[simp, grind =] theorem mk_eq_mk_iff (hΩ : IsSetAlgebra Ω) (μ : AddContent ℝ≥0∞ Ω)
    {A B : Set X} {hA : A ∈ Ω} {hB : B ∈ Ω} :
    mk hΩ μ A hA = mk hΩ μ B hB ↔ μ (A ∆ B) = 0 := Quotient.eq

/-- Order characterization in `SetAlgebraQuotient hΩ μ`: `[A] ≤ [B]` iff `μ (A \ B) = 0`. -/
@[simp, grind =] theorem mk_le_mk_iff (hΩ : IsSetAlgebra Ω) (μ : AddContent ℝ≥0∞ Ω)
    {A B : Set X} {hA : A ∈ Ω} {hB : B ∈ Ω} :
    mk hΩ μ A hA ≤ mk hΩ μ B hB ↔ μ (A \ B) = 0 := Iff.rfl

/-- A set `A ∈ Ω` represents `⊥` in `SetAlgebraQuotient hΩ μ` iff `μ A = 0`. -/
@[simp, grind =] theorem mk_eq_bot_iff (hΩ : IsSetAlgebra Ω) (μ : AddContent ℝ≥0∞ Ω)
    {A : Set X} {hA : A ∈ Ω} : mk hΩ μ A hA = ⊥ ↔ μ A = 0 := by
  rw [← mk_empty hΩ μ, mk_eq_mk_iff, ← Set.bot_eq_empty, symmDiff_bot]

/-- A set `A ∈ Ω` represents `⊤` in `SetAlgebraQuotient hΩ μ` iff `μ Aᶜ = 0`. -/
@[simp, grind =] theorem mk_eq_top_iff (hΩ : IsSetAlgebra Ω) (μ : AddContent ℝ≥0∞ Ω)
    {A : Set X} {hA : A ∈ Ω} : mk hΩ μ A hA = ⊤ ↔ μ Aᶜ = 0 := by
  rw [← mk_univ hΩ μ, mk_eq_mk_iff, show A ∆ univ = Aᶜ by ext; simp [mem_symmDiff]]

/-- Induced valuation `a.measure` on `SetAlgebraQuotient hΩ μ` sending `[A]` to `μ A`. -/
@[expose] noncomputable def measure {hΩ : IsSetAlgebra Ω} {μ : AddContent ℝ≥0∞ Ω} :
    SetAlgebraQuotient hΩ μ → ℝ≥0∞ :=
  Quotient.lift (fun A ↦ μ A.1) fun A B h ↦ by
    have hAB := hΩ.union_mem (hΩ.sdiff_mem A.2 B.2) (hΩ.sdiff_mem B.2 A.2)
    have h' : μ (A.1 \ B.1 ∪ B.1 \ A.1) = 0 := h
    exact le_antisymm
      (((addContent_mono hΩ.isSetRing.isSetSemiring A.2 (hΩ.union_mem B.2 hAB)
          (fun _ hx ↦ by simp only [mem_union, Set.mem_sdiff]; tauto)).trans
        (addContent_union_le (m := μ) hΩ.isSetRing B.2 hAB)).trans_eq (by rw [h', add_zero]))
      (((addContent_mono hΩ.isSetRing.isSetSemiring B.2 (hΩ.union_mem A.2 hAB)
          (fun _ hx ↦ by simp only [mem_union, Set.mem_sdiff]; tauto)).trans
        (addContent_union_le (m := μ) hΩ.isSetRing A.2 hAB)).trans_eq (by rw [h', add_zero]))

/-- Definitional unfolding of `Papers.«arxiv-0803.1749».SetAlgebraQuotient.measure`. -/
theorem measure_def {hΩ : IsSetAlgebra Ω} {μ : AddContent ℝ≥0∞ Ω} (a : SetAlgebraQuotient hΩ μ) :
    a.measure = Quotient.lift (fun A ↦ μ A.1) (fun A B h ↦ by
      have hAB := hΩ.union_mem (hΩ.sdiff_mem A.2 B.2) (hΩ.sdiff_mem B.2 A.2)
      have h' : μ (A.1 \ B.1 ∪ B.1 \ A.1) = 0 := h
      exact le_antisymm
        (((addContent_mono hΩ.isSetRing.isSetSemiring A.2 (hΩ.union_mem B.2 hAB)
            (fun _ hx ↦ by simp only [mem_union, Set.mem_sdiff]; tauto)).trans
          (addContent_union_le (m := μ) hΩ.isSetRing B.2 hAB)).trans_eq (by rw [h', add_zero]))
        (((addContent_mono hΩ.isSetRing.isSetSemiring B.2 (hΩ.union_mem A.2 hAB)
            (fun _ hx ↦ by simp only [mem_union, Set.mem_sdiff]; tauto)).trans
          (addContent_union_le (m := μ) hΩ.isSetRing A.2 hAB)).trans_eq (by rw [h', add_zero])))
      a := rfl

/-- Evaluating `SetAlgebraQuotient.measure` on `mk hΩ μ A hA` returns `μ A`. -/
@[simp, grind =] theorem measure_mk (hΩ : IsSetAlgebra Ω) (μ : AddContent ℝ≥0∞ Ω)
    (A : Set X) (hA : A ∈ Ω) : (mk hΩ μ A hA).measure = μ A := rfl

/-- The valuation of `⊥` in `SetAlgebraQuotient hΩ μ` is `0`. -/
@[simp, grind =] theorem measure_bot (hΩ : IsSetAlgebra Ω) (μ : AddContent ℝ≥0∞ Ω) :
    (⊥ : SetAlgebraQuotient hΩ μ).measure = 0 := by
  rw [← mk_empty hΩ μ, measure_mk, addContent_empty]

/-- The valuation of `⊤` in `SetAlgebraQuotient hΩ μ` is `μ Set.univ`. -/
@[simp, grind =] theorem measure_top (hΩ : IsSetAlgebra Ω) (μ : AddContent ℝ≥0∞ Ω) :
    (⊤ : SetAlgebraQuotient hΩ μ).measure = μ Set.univ := by rw [← mk_univ hΩ μ, measure_mk]

/-- Positivity of `SetAlgebraQuotient.measure`: `a.measure = 0 ↔ a = ⊥`. -/
@[simp, grind =] theorem measure_eq_zero_iff {hΩ : IsSetAlgebra Ω} {μ : AddContent ℝ≥0∞ Ω}
    {a : SetAlgebraQuotient hΩ μ} : a.measure = 0 ↔ a = ⊥ := by
  induction a using SetAlgebraQuotient.ind with | _ A hA => rw [measure_mk, mk_eq_bot_iff]

/-- Monotonicity of `SetAlgebraQuotient.measure`. -/
theorem measure_mono {hΩ : IsSetAlgebra Ω} {μ : AddContent ℝ≥0∞ Ω}
    {a b : SetAlgebraQuotient hΩ μ} (h : a ≤ b) : a.measure ≤ b.measure := by
  induction a, b using ind₂ with | _ A hA B hB =>
  rw [mk_le_mk_iff] at h; rw [measure_mk, measure_mk]
  have hsub : A ⊆ B ∪ A \ B := fun _ hx ↦ by simp only [mem_union, Set.mem_sdiff]; tauto
  simpa [h] using addContent_le_add_of_subset_union hΩ μ hA hB (hΩ.sdiff_mem hA hB) hsub

/-- Subadditivity of `SetAlgebraQuotient.measure` for joins. -/
theorem measure_sup_le {hΩ : IsSetAlgebra Ω} {μ : AddContent ℝ≥0∞ Ω}
    (a b : SetAlgebraQuotient hΩ μ) : (a ⊔ b).measure ≤ a.measure + b.measure := by
  induction a, b using ind₂ with | _ A hA B hB =>
  rw [← mk_union, measure_mk, measure_mk, measure_mk]
  exact addContent_union_le hΩ.isSetRing hA hB

/-- Modularity of `SetAlgebraQuotient.measure`: `(a ⊔ b).measure + (a ⊓ b).measure =
a.measure + b.measure`. -/
theorem measure_sup_add_measure_inf {hΩ : IsSetAlgebra Ω} {μ : AddContent ℝ≥0∞ Ω}
    (a b : SetAlgebraQuotient hΩ μ) :
    (a ⊔ b).measure + (a ⊓ b).measure = a.measure + b.measure := by
  induction a, b using ind₂ with | _ A hA B hB =>
  rw [← mk_union, ← mk_inter, measure_mk, measure_mk, measure_mk, measure_mk]
  have h1 : μ (A ∪ B) = μ (A \ B) + μ B := by
    conv_lhs => rw [← sdiff_union_self]
    exact addContent_union hΩ.isSetRing (hΩ.sdiff_mem hA hB) hB disjoint_sdiff_self_left
  have h2 : μ A = μ (A ∩ B) + μ (A \ B) := by
    conv_lhs => rw [← inter_union_sdiff A B]
    exact addContent_union hΩ.isSetRing (hΩ.inter_mem hA hB) (hΩ.sdiff_mem hA hB) disjoint_inf_sdiff
  rw [h1, h2]; ac_rfl

/-- Every element `a : SetAlgebraQuotient hΩ μ` satisfies `a.measure ≤ μ Set.univ`. -/
theorem measure_le_univ {hΩ : IsSetAlgebra Ω} {μ : AddContent ℝ≥0∞ Ω}
    (a : SetAlgebraQuotient hΩ μ) : a.measure ≤ μ Set.univ := by
  rw [← measure_top hΩ μ]; exact measure_mono le_top

/-- If `μ Set.univ ≠ ∞`, then `a.measure < ∞` for every `a : SetAlgebraQuotient hΩ μ`. -/
theorem measure_lt_top {hΩ : IsSetAlgebra Ω} {μ : AddContent ℝ≥0∞ Ω}
    (hμ : μ Set.univ ≠ ∞) (a : SetAlgebraQuotient hΩ μ) : a.measure < ∞ :=
  (measure_le_univ a).trans_lt (lt_top_iff_ne_top.mpr hμ)

/-- If `μ Set.univ ≠ ∞`, then `a.measure ≠ ∞` for every `a : SetAlgebraQuotient hΩ μ`. -/
theorem measure_ne_top {hΩ : IsSetAlgebra Ω} {μ : AddContent ℝ≥0∞ Ω}
    (hμ : μ Set.univ ≠ ∞) (a : SetAlgebraQuotient hΩ μ) : a.measure ≠ ∞ :=
  (measure_lt_top hμ a).ne

/-- Extended Fréchet–Nikodym metric `edist a b = (a ∆ b).measure` on `SetAlgebraQuotient hΩ μ`. -/
noncomputable instance instEMetricSpace (hΩ : IsSetAlgebra Ω) (μ : AddContent ℝ≥0∞ Ω) :
    EMetricSpace (SetAlgebraQuotient hΩ μ) where
  edist a b := (a ∆ b).measure
  edist_self a := by simp
  edist_comm a b := by rw [symmDiff_comm]
  edist_triangle a b c :=
    (measure_mono (symmDiff_triangle a b c)).trans (measure_sup_le (a ∆ b) (b ∆ c))
  eq_of_edist_eq_zero h := symmDiff_eq_bot.mp (measure_eq_zero_iff.mp h)

/-- Definitional formula for `edist` on `SetAlgebraQuotient hΩ μ`. -/
theorem edist_eq {hΩ : IsSetAlgebra Ω} {μ : AddContent ℝ≥0∞ Ω}
    (a b : SetAlgebraQuotient hΩ μ) : edist a b = (a ∆ b).measure := rfl

/-- The extended distance between classes `[A]` and `[B]` equals `μ (A ∆ B)`. -/
@[simp, grind =] theorem edist_mk_mk (hΩ : IsSetAlgebra Ω) (μ : AddContent ℝ≥0∞ Ω)
    {A B : Set X} (hA : A ∈ Ω) (hB : B ∈ Ω) :
    edist (mk hΩ μ A hA) (mk hΩ μ B hB) = μ (A ∆ B) := rfl

/-- Complementation on `SetAlgebraQuotient hΩ μ` is an isometry. -/
theorem isometry_compl (hΩ : IsSetAlgebra Ω) (μ : AddContent ℝ≥0∞ Ω) :
    Isometry (Compl.compl : SetAlgebraQuotient hΩ μ → SetAlgebraQuotient hΩ μ) := by
  intro a b; simp [edist_eq]

/-- Complementation on `SetAlgebraQuotient hΩ μ` is uniformly continuous. -/
@[fun_prop] theorem uniformContinuous_compl (hΩ : IsSetAlgebra Ω) (μ : AddContent ℝ≥0∞ Ω) :
    UniformContinuous (Compl.compl : SetAlgebraQuotient hΩ μ → SetAlgebraQuotient hΩ μ) :=
  (isometry_compl hΩ μ).uniformContinuous

private theorem lipschitzWith_of_symmDiff_le {hΩ : IsSetAlgebra Ω} {μ : AddContent ℝ≥0∞ Ω}
    {op : SetAlgebraQuotient hΩ μ → SetAlgebraQuotient hΩ μ → SetAlgebraQuotient hΩ μ}
    (hle : ∀ a₁ a₂ b₁ b₂, op a₁ a₂ ∆ op b₁ b₂ ≤ a₁ ∆ b₁ ⊔ a₂ ∆ b₂) :
    LipschitzWith 2 (Function.uncurry op) := by
  intro p q
  calc
    edist (op p.1 p.2) (op q.1 q.2)
      = (op p.1 p.2 ∆ op q.1 q.2).measure := rfl
    _ ≤ (p.1 ∆ q.1 ⊔ p.2 ∆ q.2).measure := measure_mono (hle p.1 p.2 q.1 q.2)
    _ ≤ edist p.1 q.1 + edist p.2 q.2 := measure_sup_le _ _
    _ ≤ max (edist p.1 q.1) (edist p.2 q.2) + max (edist p.1 q.1) (edist p.2 q.2) :=
        add_le_add (le_max_left _ _) (le_max_right _ _)
    _ = ((2 : ℝ≥0) : ℝ≥0∞) * edist p q := by
        rw [Prod.edist_eq, ← two_mul, ENNReal.coe_ofNat]

/-- Binary join on `SetAlgebraQuotient hΩ μ` is 2-Lipschitz. -/
theorem lipschitzWith_sup (hΩ : IsSetAlgebra Ω) (μ : AddContent ℝ≥0∞ Ω) :
    LipschitzWith 2 (Function.uncurry (· ⊔ · : SetAlgebraQuotient hΩ μ →
      SetAlgebraQuotient hΩ μ → SetAlgebraQuotient hΩ μ)) :=
  lipschitzWith_of_symmDiff_le union_symmDiff_union_le

/-- Binary join on `SetAlgebraQuotient hΩ μ` is uniformly continuous in both arguments. -/
theorem uniformContinuous₂_sup (hΩ : IsSetAlgebra Ω) (μ : AddContent ℝ≥0∞ Ω) :
    UniformContinuous₂ (· ⊔ · : SetAlgebraQuotient hΩ μ →
      SetAlgebraQuotient hΩ μ → SetAlgebraQuotient hΩ μ) :=
  (lipschitzWith_sup hΩ μ).uniformContinuous

/-- Binary meet on `SetAlgebraQuotient hΩ μ` is 2-Lipschitz. -/
theorem lipschitzWith_inf (hΩ : IsSetAlgebra Ω) (μ : AddContent ℝ≥0∞ Ω) :
    LipschitzWith 2 (Function.uncurry (· ⊓ · : SetAlgebraQuotient hΩ μ →
      SetAlgebraQuotient hΩ μ → SetAlgebraQuotient hΩ μ)) :=
  lipschitzWith_of_symmDiff_le fun a₁ a₂ b₁ b₂ ↦ by
    have h : (a₁ ⊓ a₂) ∆ (b₁ ⊓ b₂) = (a₁ᶜ ⊔ a₂ᶜ) ∆ (b₁ᶜ ⊔ b₂ᶜ) := by
      rw [← compl_symmDiff_compl, compl_inf, compl_inf]
    rw [h]; simpa only [compl_symmDiff_compl] using union_symmDiff_union_le a₁ᶜ a₂ᶜ b₁ᶜ b₂ᶜ

/-- Binary meet on `SetAlgebraQuotient hΩ μ` is uniformly continuous in both arguments. -/
theorem uniformContinuous₂_inf (hΩ : IsSetAlgebra Ω) (μ : AddContent ℝ≥0∞ Ω) :
    UniformContinuous₂ (· ⊓ · : SetAlgebraQuotient hΩ μ →
      SetAlgebraQuotient hΩ μ → SetAlgebraQuotient hΩ μ) :=
  (lipschitzWith_inf hΩ μ).uniformContinuous

/-- Boolean difference on `SetAlgebraQuotient hΩ μ` is 2-Lipschitz. -/
theorem lipschitzWith_sdiff (hΩ : IsSetAlgebra Ω) (μ : AddContent ℝ≥0∞ Ω) :
    LipschitzWith 2 (Function.uncurry (· \ · : SetAlgebraQuotient hΩ μ →
      SetAlgebraQuotient hΩ μ → SetAlgebraQuotient hΩ μ)) :=
  lipschitzWith_of_symmDiff_le fun a₁ a₂ b₁ b₂ ↦ by
    rw [_root_.sdiff_eq, _root_.sdiff_eq]
    have h : (a₁ ⊓ a₂ᶜ) ∆ (b₁ ⊓ b₂ᶜ) = (a₁ᶜ ⊔ a₂) ∆ (b₁ᶜ ⊔ b₂) := by
      rw [← compl_symmDiff_compl, compl_inf, compl_inf, compl_compl, compl_compl]
    rw [h]; simpa only [compl_symmDiff_compl] using union_symmDiff_union_le a₁ᶜ a₂ b₁ᶜ b₂

/-- Boolean difference on `SetAlgebraQuotient hΩ μ` is uniformly continuous in both arguments. -/
theorem uniformContinuous₂_sdiff (hΩ : IsSetAlgebra Ω) (μ : AddContent ℝ≥0∞ Ω) :
    UniformContinuous₂ (· \ · : SetAlgebraQuotient hΩ μ →
      SetAlgebraQuotient hΩ μ → SetAlgebraQuotient hΩ μ) :=
  (lipschitzWith_sdiff hΩ μ).uniformContinuous

/-- Heyting implication on `SetAlgebraQuotient hΩ μ` is 2-Lipschitz. -/
theorem lipschitzWith_himp (hΩ : IsSetAlgebra Ω) (μ : AddContent ℝ≥0∞ Ω) :
    LipschitzWith 2 (Function.uncurry (· ⇨ · : SetAlgebraQuotient hΩ μ →
      SetAlgebraQuotient hΩ μ → SetAlgebraQuotient hΩ μ)) :=
  lipschitzWith_of_symmDiff_le fun a₁ a₂ b₁ b₂ ↦ by
    rw [_root_.himp_eq, _root_.himp_eq]
    simpa only [compl_symmDiff_compl, sup_comm] using union_symmDiff_union_le a₂ a₁ᶜ b₂ b₁ᶜ

/-- Heyting implication on `SetAlgebraQuotient hΩ μ` is uniformly continuous in both arguments. -/
theorem uniformContinuous₂_himp (hΩ : IsSetAlgebra Ω) (μ : AddContent ℝ≥0∞ Ω) :
    UniformContinuous₂ (· ⇨ · : SetAlgebraQuotient hΩ μ →
      SetAlgebraQuotient hΩ μ → SetAlgebraQuotient hΩ μ) :=
  (lipschitzWith_himp hΩ μ).uniformContinuous

/-- When `μ Set.univ ≠ ∞`, `SetAlgebraQuotient hΩ μ` carries the Fréchet–Nikodym metric
`dist a b = (a ∆ b).measure.toReal`, with `toUniformSpace` definitionally equal to that of
`instEMetricSpace`. -/
noncomputable instance instMetricSpace (hΩ : IsSetAlgebra Ω) (μ : AddContent ℝ≥0∞ Ω)
    [Fact (μ Set.univ ≠ ∞)] : MetricSpace (SetAlgebraQuotient hΩ μ) :=
  EMetricSpace.toMetricSpace fun a b ↦ measure_ne_top Fact.out (a ∆ b)

/-- Definitional formula for `dist` on `SetAlgebraQuotient hΩ μ` when `μ Set.univ ≠ ∞`. -/
theorem dist_eq {hΩ : IsSetAlgebra Ω} {μ : AddContent ℝ≥0∞ Ω} [Fact (μ Set.univ ≠ ∞)]
    (a b : SetAlgebraQuotient hΩ μ) : dist a b = (a ∆ b).measure.toReal := rfl

/-- The distance between classes `[A]` and `[B]` equals `(μ (A ∆ B)).toReal`. -/
@[simp, grind =] theorem dist_mk_mk (hΩ : IsSetAlgebra Ω) (μ : AddContent ℝ≥0∞ Ω)
    [Fact (μ Set.univ ≠ ∞)] {A B : Set X} (hA : A ∈ Ω) (hB : B ∈ Ω) :
    dist (mk hΩ μ A hA) (mk hΩ μ B hB) = (μ (A ∆ B)).toReal := rfl

/-- Distance in `SetAlgebraQuotient hΩ μ` satisfies `dist (a ∆ b) ⊥ = dist a b`. -/
@[simp, grind =] theorem dist_symmDiff {hΩ : IsSetAlgebra Ω} {μ : AddContent ℝ≥0∞ Ω}
    [Fact (μ Set.univ ≠ ∞)] (a b : SetAlgebraQuotient hΩ μ) :
    dist (a ∆ b) ⊥ = dist a b := by simp [dist_eq]

end SetAlgebraQuotient

/-! ### 4. Completion, Lifted Boolean Algebra, and Completion Measure -/

/-- The Hausdorff uniform completion of the quotient algebra `SetAlgebraQuotient hΩ μ`. -/
abbrev SetAlgebraCompletion (hΩ : IsSetAlgebra Ω) (μ : AddContent ℝ≥0∞ Ω) : Type _ :=
  UniformSpace.Completion (SetAlgebraQuotient hΩ μ)

/-- Definitional unfolding of `Papers.«arxiv-0803.1749».SetAlgebraCompletion`. -/
theorem SetAlgebraCompletion_def (hΩ : IsSetAlgebra Ω) (μ : AddContent ℝ≥0∞ Ω) :
    SetAlgebraCompletion hΩ μ = UniformSpace.Completion (SetAlgebraQuotient hΩ μ) := rfl

namespace SetAlgebraCompletion

open UniformSpace in
/-- Lifted `BooleanAlgebra` structure on `SetAlgebraCompletion hΩ μ` obtained by extending the
uniformly continuous Boolean operations from `SetAlgebraQuotient hΩ μ`. -/
noncomputable instance instBooleanAlgebra (hΩ : IsSetAlgebra Ω) (μ : AddContent ℝ≥0∞ Ω) :
    BooleanAlgebra (SetAlgebraCompletion hΩ μ) :=
  let supOp : SetAlgebraCompletion hΩ μ → SetAlgebraCompletion hΩ μ → SetAlgebraCompletion hΩ μ :=
    Completion.map₂ (· ⊔ ·)
  let infOp : SetAlgebraCompletion hΩ μ → SetAlgebraCompletion hΩ μ → SetAlgebraCompletion hΩ μ :=
    Completion.map₂ (· ⊓ ·)
  let complOp : SetAlgebraCompletion hΩ μ → SetAlgebraCompletion hΩ μ := Completion.map Compl.compl
  let inf_coe : ∀ a b : SetAlgebraQuotient hΩ μ, infOp a b = ↑(a ⊓ b) := fun a b ↦
    Completion.map₂_coe_coe a b _ (SetAlgebraQuotient.uniformContinuous₂_inf hΩ μ)
  let sup_coe : ∀ a b : SetAlgebraQuotient hΩ μ, supOp a b = ↑(a ⊔ b) := fun a b ↦
    Completion.map₂_coe_coe a b _ (SetAlgebraQuotient.uniformContinuous₂_sup hΩ μ)
  let compl_coe : ∀ a : SetAlgebraQuotient hΩ μ, complOp a = ↑(aᶜ) := fun a ↦
    Completion.map_coe (SetAlgebraQuotient.uniformContinuous_compl hΩ μ) a
  let inf_assoc_aux : ∀ u v w : SetAlgebraCompletion hΩ μ,
      infOp (infOp u v) w = infOp u (infOp v w) := fun u v w ↦
    Completion.induction_on₃ u v w (isClosed_eq
      (Completion.continuous_map₂ (Completion.continuous_map₂ continuous_fst
        (continuous_fst.comp continuous_snd)) (continuous_snd.comp continuous_snd))
      (Completion.continuous_map₂ continuous_fst (Completion.continuous_map₂
        (continuous_fst.comp continuous_snd) (continuous_snd.comp continuous_snd))))
      fun _ _ _ ↦ by rw [inf_coe, inf_coe, inf_coe, inf_coe, inf_assoc]
  { sup := supOp
    inf := infOp
    compl := complOp
    sdiff := Completion.map₂ (· \ ·)
    himp := Completion.map₂ (· ⇨ ·)
    top := ((⊤ : SetAlgebraQuotient hΩ μ) : SetAlgebraCompletion hΩ μ)
    bot := ((⊥ : SetAlgebraQuotient hΩ μ) : SetAlgebraCompletion hΩ μ)
    le x y := infOp x y = x
    le_refl x := Completion.induction_on x (isClosed_eq (Completion.continuous_map₂ continuous_id
      continuous_id) continuous_id) fun _ ↦ by rw [inf_coe, inf_idem]
    le_trans x y z hxy hyz := by
      calc infOp x z = infOp (infOp x y) z := by rw [hxy]
        _ = infOp x (infOp y z) := inf_assoc_aux x y z
        _ = infOp x y := by rw [hyz]
        _ = x := hxy
    le_antisymm x y hxy hyx := by
      have hcomm : infOp x y = infOp y x := Completion.induction_on₂ x y (isClosed_eq
        (Completion.continuous_map₂ continuous_fst continuous_snd)
        (Completion.continuous_map₂ continuous_snd continuous_fst))
        fun _ _ ↦ by rw [inf_coe, inf_coe, inf_comm]
      exact hxy.symm.trans (hcomm.trans hyx)
    le_sup_left x y := Completion.induction_on₂ x y (isClosed_eq (Completion.continuous_map₂
      continuous_fst (Completion.continuous_map₂ continuous_fst continuous_snd)) continuous_fst)
      fun _ _ ↦ by rw [sup_coe, inf_coe, inf_of_le_left le_sup_left]
    le_sup_right x y := Completion.induction_on₂ x y (isClosed_eq (Completion.continuous_map₂
      continuous_snd (Completion.continuous_map₂ continuous_fst continuous_snd)) continuous_snd)
      fun _ _ ↦ by rw [sup_coe, inf_coe, inf_of_le_left le_sup_right]
    sup_le x y z hxz hyz := by
      have hdistrib : infOp (supOp x y) z = supOp (infOp x z) (infOp y z) :=
        Completion.induction_on₃ x y z (isClosed_eq
          (Completion.continuous_map₂ (Completion.continuous_map₂ continuous_fst
            (continuous_fst.comp continuous_snd)) (continuous_snd.comp continuous_snd))
          (Completion.continuous_map₂ (Completion.continuous_map₂ continuous_fst
            (continuous_snd.comp continuous_snd)) (Completion.continuous_map₂
              (continuous_fst.comp continuous_snd) (continuous_snd.comp continuous_snd))))
          fun _ _ _ ↦ by rw [sup_coe, inf_coe, inf_coe, inf_coe, sup_coe, inf_sup_right]
      rw [hdistrib, hxz, hyz]
    inf_le_left x y := Completion.induction_on₂ x y (isClosed_eq (Completion.continuous_map₂
      (Completion.continuous_map₂ continuous_fst continuous_snd) continuous_fst)
      (Completion.continuous_map₂ continuous_fst continuous_snd))
      fun _ _ ↦ by rw [inf_coe, inf_coe, inf_of_le_left inf_le_left]
    inf_le_right x y := Completion.induction_on₂ x y (isClosed_eq (Completion.continuous_map₂
      (Completion.continuous_map₂ continuous_fst continuous_snd) continuous_snd)
      (Completion.continuous_map₂ continuous_fst continuous_snd))
      fun _ _ ↦ by rw [inf_coe, inf_coe, inf_of_le_left inf_le_right]
    le_inf x y z hxy hxz := by rw [← inf_assoc_aux x y z, hxy, hxz]
    le_sup_inf x y z := Completion.induction_on₃ x y z (isClosed_eq
      (Completion.continuous_map₂ (Completion.continuous_map₂
        (Completion.continuous_map₂ continuous_fst (continuous_fst.comp continuous_snd))
        (Completion.continuous_map₂ continuous_fst (continuous_snd.comp continuous_snd)))
        (Completion.continuous_map₂ continuous_fst (Completion.continuous_map₂
          (continuous_fst.comp continuous_snd) (continuous_snd.comp continuous_snd))))
      (Completion.continuous_map₂ (Completion.continuous_map₂ continuous_fst
        (continuous_fst.comp continuous_snd)) (Completion.continuous_map₂ continuous_fst
        (continuous_snd.comp continuous_snd))))
      fun a b c ↦ by
        change infOp (infOp (supOp ↑a ↑b) (supOp ↑a ↑c)) (supOp ↑a (infOp ↑b ↑c)) =
          infOp (supOp ↑a ↑b) (supOp ↑a ↑c)
        rw [sup_coe, sup_coe, inf_coe, inf_coe, sup_coe, inf_coe, inf_of_le_left le_sup_inf]
    inf_compl_le_bot x := Completion.induction_on x (isClosed_eq (Completion.continuous_map₂
      (Completion.continuous_map₂ continuous_id Completion.continuous_map) continuous_const)
      (Completion.continuous_map₂ continuous_id Completion.continuous_map)) fun a ↦ by
        change infOp (infOp ↑a (complOp ↑a)) ((⊥ : SetAlgebraQuotient hΩ μ) :
          SetAlgebraCompletion hΩ μ) = infOp ↑a (complOp ↑a)
        rw [compl_coe, inf_coe, inf_coe, inf_compl_eq_bot, inf_idem]
    top_le_sup_compl x := Completion.induction_on x (isClosed_eq (Completion.continuous_map₂
      continuous_const (Completion.continuous_map₂ continuous_id Completion.continuous_map))
      continuous_const) fun a ↦ by
        change infOp ((⊤ : SetAlgebraQuotient hΩ μ) : SetAlgebraCompletion hΩ μ)
          (supOp ↑a (complOp ↑a)) = ((⊤ : SetAlgebraQuotient hΩ μ) : SetAlgebraCompletion hΩ μ)
        rw [compl_coe, sup_coe, inf_coe, sup_compl_eq_top, inf_idem]
    le_top x := Completion.induction_on x (isClosed_eq (Completion.continuous_map₂ continuous_id
      continuous_const) continuous_id) fun _ ↦ by rw [inf_coe, inf_top_eq]
    bot_le x := Completion.induction_on x (isClosed_eq (Completion.continuous_map₂ continuous_const
      continuous_id) continuous_const) fun _ ↦ by rw [inf_coe, bot_inf_eq]
    sdiff_eq x y := Completion.induction_on₂ x y (isClosed_eq (Completion.continuous_map₂
      continuous_fst continuous_snd) (Completion.continuous_map₂ continuous_fst
      (Completion.continuous_map.comp continuous_snd))) fun a b ↦ by
        rw [Completion.map₂_coe_coe a b _ (SetAlgebraQuotient.uniformContinuous₂_sdiff hΩ μ),
          compl_coe]; change ↑(a \ b) = infOp ↑a ↑(bᶜ); rw [inf_coe, _root_.sdiff_eq]
    himp_eq x y := Completion.induction_on₂ x y (isClosed_eq (Completion.continuous_map₂
      continuous_fst continuous_snd) (Completion.continuous_map₂ continuous_snd
      (Completion.continuous_map.comp continuous_fst))) fun a b ↦ by
        rw [Completion.map₂_coe_coe a b _ (SetAlgebraQuotient.uniformContinuous₂_himp hΩ μ),
          compl_coe]; change ↑(a ⇨ b) = supOp ↑b ↑(aᶜ); rw [sup_coe, _root_.himp_eq] }

/-- Coercion preserves `⊥`. -/
@[simp] theorem coe_bot (hΩ : IsSetAlgebra Ω) (μ : AddContent ℝ≥0∞ Ω) :
    ((⊥ : SetAlgebraQuotient hΩ μ) : SetAlgebraCompletion hΩ μ) = ⊥ := rfl

/-- Coercion preserves `⊤`. -/
@[simp] theorem coe_top (hΩ : IsSetAlgebra Ω) (μ : AddContent ℝ≥0∞ Ω) :
    ((⊤ : SetAlgebraQuotient hΩ μ) : SetAlgebraCompletion hΩ μ) = ⊤ := rfl

/-- Coercion preserves Boolean complements. -/
@[simp, grind =] theorem coe_compl {hΩ : IsSetAlgebra Ω} {μ : AddContent ℝ≥0∞ Ω}
    (a : SetAlgebraQuotient hΩ μ) :
    ((aᶜ : SetAlgebraQuotient hΩ μ) : SetAlgebraCompletion hΩ μ) =
      (a : SetAlgebraCompletion hΩ μ)ᶜ :=
  (UniformSpace.Completion.map_coe (SetAlgebraQuotient.uniformContinuous_compl hΩ μ) a).symm

/-- Coercion preserves binary joins. -/
@[simp, grind =] theorem coe_sup {hΩ : IsSetAlgebra Ω} {μ : AddContent ℝ≥0∞ Ω}
    (a b : SetAlgebraQuotient hΩ μ) :
    ((a ⊔ b : SetAlgebraQuotient hΩ μ) : SetAlgebraCompletion hΩ μ) =
      (a : SetAlgebraCompletion hΩ μ) ⊔ b :=
  (UniformSpace.Completion.map₂_coe_coe a b _ (SetAlgebraQuotient.uniformContinuous₂_sup hΩ μ)).symm

/-- Coercion preserves binary meets. -/
@[simp, grind =] theorem coe_inf {hΩ : IsSetAlgebra Ω} {μ : AddContent ℝ≥0∞ Ω}
    (a b : SetAlgebraQuotient hΩ μ) :
    ((a ⊓ b : SetAlgebraQuotient hΩ μ) : SetAlgebraCompletion hΩ μ) =
      (a : SetAlgebraCompletion hΩ μ) ⊓ b :=
  (UniformSpace.Completion.map₂_coe_coe a b _ (SetAlgebraQuotient.uniformContinuous₂_inf hΩ μ)).symm

/-- Coercion preserves Boolean differences. -/
@[simp, grind =] theorem coe_sdiff {hΩ : IsSetAlgebra Ω} {μ : AddContent ℝ≥0∞ Ω}
    (a b : SetAlgebraQuotient hΩ μ) :
    ((a \ b : SetAlgebraQuotient hΩ μ) : SetAlgebraCompletion hΩ μ) =
      (a : SetAlgebraCompletion hΩ μ) \ b :=
  (UniformSpace.Completion.map₂_coe_coe a b _
    (SetAlgebraQuotient.uniformContinuous₂_sdiff hΩ μ)).symm

/-- Coercion preserves Heyting implication. -/
@[simp, grind =] theorem coe_himp {hΩ : IsSetAlgebra Ω} {μ : AddContent ℝ≥0∞ Ω}
    (a b : SetAlgebraQuotient hΩ μ) :
    ((a ⇨ b : SetAlgebraQuotient hΩ μ) : SetAlgebraCompletion hΩ μ) =
      (a : SetAlgebraCompletion hΩ μ) ⇨ b :=
  (UniformSpace.Completion.map₂_coe_coe a b _
    (SetAlgebraQuotient.uniformContinuous₂_himp hΩ μ)).symm

/-- Coercion preserves symmetric differences. -/
@[simp, grind =] theorem coe_symmDiff {hΩ : IsSetAlgebra Ω} {μ : AddContent ℝ≥0∞ Ω}
    (a b : SetAlgebraQuotient hΩ μ) :
    ((a ∆ b : SetAlgebraQuotient hΩ μ) : SetAlgebraCompletion hΩ μ) =
      (a : SetAlgebraCompletion hΩ μ) ∆ b := by
  rw [symmDiff_def, coe_sup, coe_sdiff, coe_sdiff, symmDiff_def]

/-- Order embedding of `SetAlgebraQuotient hΩ μ` into `SetAlgebraCompletion hΩ μ`. -/
@[simp, grind =] theorem coe_le_coe_iff {hΩ : IsSetAlgebra Ω} {μ : AddContent ℝ≥0∞ Ω}
    (a b : SetAlgebraQuotient hΩ μ) : (a : SetAlgebraCompletion hΩ μ) ≤ b ↔ a ≤ b := by
  have hdef : ((a : SetAlgebraCompletion hΩ μ) ≤ b) ↔
      ((a : SetAlgebraCompletion hΩ μ) ⊓ b = a) := Iff.rfl
  rw [hdef, ← coe_inf, UniformSpace.Completion.coe_inj, inf_eq_left]

/-- Boolean complementation on `SetAlgebraCompletion hΩ μ` is continuous. -/
@[continuity, fun_prop] theorem continuous_compl (hΩ : IsSetAlgebra Ω) (μ : AddContent ℝ≥0∞ Ω) :
    Continuous (Compl.compl : SetAlgebraCompletion hΩ μ → SetAlgebraCompletion hΩ μ) :=
  UniformSpace.Completion.continuous_map

/-- Binary join on `SetAlgebraCompletion hΩ μ` is continuous. -/
@[continuity, fun_prop] theorem continuous_sup (hΩ : IsSetAlgebra Ω) (μ : AddContent ℝ≥0∞ Ω) :
    Continuous (fun p : SetAlgebraCompletion hΩ μ × SetAlgebraCompletion hΩ μ ↦ p.1 ⊔ p.2) :=
  UniformSpace.Completion.continuous_map₂ continuous_fst continuous_snd

/-- Binary meet on `SetAlgebraCompletion hΩ μ` is continuous. -/
@[continuity, fun_prop] theorem continuous_inf (hΩ : IsSetAlgebra Ω) (μ : AddContent ℝ≥0∞ Ω) :
    Continuous (fun p : SetAlgebraCompletion hΩ μ × SetAlgebraCompletion hΩ μ ↦ p.1 ⊓ p.2) :=
  UniformSpace.Completion.continuous_map₂ continuous_fst continuous_snd

/-- Boolean difference on `SetAlgebraCompletion hΩ μ` is continuous. -/
@[continuity, fun_prop] theorem continuous_sdiff (hΩ : IsSetAlgebra Ω) (μ : AddContent ℝ≥0∞ Ω) :
    Continuous (fun p : SetAlgebraCompletion hΩ μ × SetAlgebraCompletion hΩ μ ↦ p.1 \ p.2) :=
  UniformSpace.Completion.continuous_map₂ continuous_fst continuous_snd

/-- Symmetric difference on `SetAlgebraCompletion hΩ μ` is continuous. -/
@[continuity, fun_prop] theorem continuous_symmDiff (hΩ : IsSetAlgebra Ω)
    (μ : AddContent ℝ≥0∞ Ω) :
    Continuous (fun p : SetAlgebraCompletion hΩ μ × SetAlgebraCompletion hΩ μ ↦ p.1 ∆ p.2) := by
  simp_rw [symmDiff_def]
  exact (continuous_sup hΩ μ).comp ((continuous_sdiff hΩ μ).prodMk
    ((continuous_sdiff hΩ μ).comp (continuous_snd.prodMk continuous_fst)))

/-- When `μ Set.univ ≠ ∞`, complementation on `SetAlgebraCompletion hΩ μ` is an isometry. -/
theorem isometry_compl (hΩ : IsSetAlgebra Ω) (μ : AddContent ℝ≥0∞ Ω) [Fact (μ Set.univ ≠ ∞)] :
    Isometry (Compl.compl : SetAlgebraCompletion hΩ μ → SetAlgebraCompletion hΩ μ) :=
  (SetAlgebraQuotient.isometry_compl hΩ μ).completion_map

/-- When `μ Set.univ ≠ ∞`, complementation on `SetAlgebraCompletion hΩ μ` preserves distances. -/
theorem dist_compl_compl {hΩ : IsSetAlgebra Ω} {μ : AddContent ℝ≥0∞ Ω} [Fact (μ Set.univ ≠ ∞)]
    (E₁ E₂ : SetAlgebraCompletion hΩ μ) : dist E₁ᶜ E₂ᶜ = dist E₁ E₂ :=
  (isometry_compl hΩ μ).dist_eq E₁ E₂

/-- In `SetAlgebraCompletion hΩ μ`, `dist (E₁ ∆ E₂) ⊥ = dist E₁ E₂`. -/
@[simp, grind =] theorem dist_symmDiff_eq_dist_bot {hΩ : IsSetAlgebra Ω} {μ : AddContent ℝ≥0∞ Ω}
    [Fact (μ Set.univ ≠ ∞)] (E₁ E₂ : SetAlgebraCompletion hΩ μ) :
    dist (E₁ ∆ E₂) ⊥ = dist E₁ E₂ := by
  refine UniformSpace.Completion.induction_on₂ E₁ E₂ (isClosed_eq
    ((continuous_symmDiff hΩ μ).dist continuous_const)
    (UniformSpace.Completion.continuous_dist continuous_fst continuous_snd)) fun _ _ ↦ ?_
  rw [← coe_symmDiff, ← coe_bot, UniformSpace.Completion.dist_eq,
    UniformSpace.Completion.dist_eq, SetAlgebraQuotient.dist_symmDiff]

end SetAlgebraCompletion

/-- Every `μ`-Cauchy sequence `B` in `Ω` induces a Cauchy sequence in `SetAlgebraCompletion hΩ μ`.
-/
theorem cauchySeq_coe_mk_of_isMuCauchy (hΩ : IsSetAlgebra Ω) (μ : AddContent ℝ≥0∞ Ω)
    {B : ℕ → Set X} (hB : ∀ n, B n ∈ Ω) (hBc : IsMuCauchy μ B) :
    CauchySeq (fun n ↦ (SetAlgebraQuotient.mk hΩ μ (B n) (hB n) : SetAlgebraCompletion hΩ μ)) := by
  refine (UniformSpace.Completion.uniformContinuous_coe _).comp_cauchySeq ?_
  rw [EMetric.cauchySeq_iff]; intro ε hε
  obtain ⟨⟨M, N⟩, hMN⟩ := Filter.eventually_atTop.mp (hBc (Iio_mem_nhds hε))
  refine ⟨max M N, fun m hm n hn ↦ ?_⟩
  rw [SetAlgebraQuotient.edist_mk_mk]
  exact hMN (m, n) ⟨(le_max_left M N).trans hm, (le_max_right M N).trans hn⟩

/-- Canonical completion element `completionMk hΩ μ hB hBc` represented by a `μ`-Cauchy sequence
`B : ℕ → Set X` in `Ω`. -/
@[expose] noncomputable def completionMk (hΩ : IsSetAlgebra Ω) (μ : AddContent ℝ≥0∞ Ω)
    {B : ℕ → Set X} (hB : ∀ n, B n ∈ Ω) (hBc : IsMuCauchy μ B) : SetAlgebraCompletion hΩ μ :=
  Classical.choose (cauchySeq_tendsto_of_complete (cauchySeq_coe_mk_of_isMuCauchy hΩ μ hB hBc))

/-- Definitional unfolding of `Papers.«arxiv-0803.1749».completionMk`. -/
theorem completionMk_def (hΩ : IsSetAlgebra Ω) (μ : AddContent ℝ≥0∞ Ω)
    {B : ℕ → Set X} (hB : ∀ n, B n ∈ Ω) (hBc : IsMuCauchy μ B) :
    completionMk hΩ μ hB hBc = Classical.choose
      (cauchySeq_tendsto_of_complete (cauchySeq_coe_mk_of_isMuCauchy hΩ μ hB hBc)) := rfl

/-- The embedded classes `SetAlgebraQuotient.mk hΩ μ (B n) (hB n)` converge to
`completionMk hΩ μ hB hBc` in `SetAlgebraCompletion hΩ μ`. -/
theorem tendsto_completionMk (hΩ : IsSetAlgebra Ω) (μ : AddContent ℝ≥0∞ Ω)
    {B : ℕ → Set X} (hB : ∀ n, B n ∈ Ω) (hBc : IsMuCauchy μ B) :
    Tendsto (fun n ↦ (SetAlgebraQuotient.mk hΩ μ (B n) (hB n) : SetAlgebraCompletion hΩ μ))
      atTop (𝓝 (completionMk hΩ μ hB hBc)) :=
  Classical.choose_spec (cauchySeq_tendsto_of_complete (cauchySeq_coe_mk_of_isMuCauchy hΩ μ hB hBc))

/-- `completionMk` coincides with the `limUnder atTop` limit of the embedded sequence. -/
theorem completionMk_eq_limUnder (hΩ : IsSetAlgebra Ω) (μ : AddContent ℝ≥0∞ Ω)
    {B : ℕ → Set X} (hB : ∀ n, B n ∈ Ω) (hBc : IsMuCauchy μ B) :
    completionMk hΩ μ hB hBc = limUnder atTop
      (fun n ↦ (SetAlgebraQuotient.mk hΩ μ (B n) (hB n) : SetAlgebraCompletion hΩ μ)) :=
  tendsto_nhds_unique (tendsto_completionMk hΩ μ hB hBc)
    (cauchySeq_coe_mk_of_isMuCauchy hΩ μ hB hBc).tendsto_limUnder

/-- Uniqueness of the limit defining `completionMk`: any limit of the embedded classes
`SetAlgebraQuotient.mk hΩ μ (B n) (hB n)` equals `completionMk hΩ μ hB hBc`. -/
theorem eq_completionMk_of_tendsto (hΩ : IsSetAlgebra Ω) (μ : AddContent ℝ≥0∞ Ω)
    {B : ℕ → Set X} (hB : ∀ n, B n ∈ Ω) (hBc : IsMuCauchy μ B) {E : SetAlgebraCompletion hΩ μ}
    (hE : Tendsto (fun n ↦ (SetAlgebraQuotient.mk hΩ μ (B n) (hB n) : SetAlgebraCompletion hΩ μ))
      atTop (𝓝 E)) : completionMk hΩ μ hB hBc = E :=
  tendsto_nhds_unique (tendsto_completionMk hΩ μ hB hBc) hE

/-- Every element of `SetAlgebraCompletion hΩ μ` is represented by a `μ`-Cauchy sequence in `Ω`
when `μ Set.univ ≠ ∞`. -/
theorem exists_rep_of_mem_completion (hΩ : IsSetAlgebra Ω) (μ : AddContent ℝ≥0∞ Ω)
    [Fact (μ Set.univ ≠ ∞)] (E : SetAlgebraCompletion hΩ μ) :
    ∃ B : ℕ → Set X, ∃ hB : ∀ n, B n ∈ Ω, ∃ hBc : IsMuCauchy μ B,
      completionMk hΩ μ hB hBc = E := by
  have hdense : ∀ n : ℕ, ∃ q : SetAlgebraQuotient hΩ μ,
      dist E (q : SetAlgebraCompletion hΩ μ) < 1 / ((n : ℝ) + 1) :=
    fun n ↦ Metric.denseRange_iff.mp UniformSpace.Completion.denseRange_coe E
      (1 / ((n : ℝ) + 1)) (by positivity)
  choose q hq using hdense
  let B : ℕ → Set X := fun n ↦ (Quotient.out (q n)).1
  have hB : ∀ n, B n ∈ Ω := fun n ↦ (Quotient.out (q n)).2
  have hmk : ∀ n, SetAlgebraQuotient.mk hΩ μ (B n) (hB n) = q n := fun n ↦ Quotient.out_eq (q n)
  have hdist_tend : Tendsto
      (fun n ↦ dist (SetAlgebraQuotient.mk hΩ μ (B n) (hB n) : SetAlgebraCompletion hΩ μ) E)
      atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun _ ↦ dist_nonneg)
      fun n ↦ by rw [hmk n, dist_comm]; exact (hq n).le
  have htend : Tendsto (fun n ↦ (SetAlgebraQuotient.mk hΩ μ (B n) (hB n) :
      SetAlgebraCompletion hΩ μ)) atTop (𝓝 E) := tendsto_iff_dist_tendsto_zero.mpr hdist_tend
  have hBc_real : Tendsto (fun p : ℕ × ℕ ↦ (μ (B p.1 ∆ B p.2)).toReal) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp htend.cauchySeq ε hε
    refine ⟨(N, N), fun p hp ↦ ?_⟩
    rw [Real.dist_0_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg,
      ← SetAlgebraQuotient.dist_mk_mk hΩ μ (hB p.1) (hB p.2), ← UniformSpace.Completion.dist_eq]
    exact hN p.1 hp.1 p.2 hp.2
  have hBc : IsMuCauchy μ B := (isMuCauchy_iff_toReal hΩ Fact.out hB).mpr hBc_real
  exact ⟨B, hB, hBc, eq_completionMk_of_tendsto hΩ μ hB hBc htend⟩

/-- Two `μ`-Cauchy sequences in `Ω` define the same element of `SetAlgebraCompletion hΩ μ` iff
`μ (A n ∆ B n) → 0`. -/
theorem completionMk_eq_iff (hΩ : IsSetAlgebra Ω) (μ : AddContent ℝ≥0∞ Ω)
    {A B : ℕ → Set X} (hA : ∀ n, A n ∈ Ω) (hAc : IsMuCauchy μ A)
    (hB : ∀ n, B n ∈ Ω) (hBc : IsMuCauchy μ B) :
    completionMk hΩ μ hA hAc = completionMk hΩ μ hB hBc ↔
      Tendsto (fun n ↦ μ (A n ∆ B n)) atTop (𝓝 0) := by
  let u : ℕ → SetAlgebraQuotient hΩ μ := fun n ↦ SetAlgebraQuotient.mk hΩ μ (A n) (hA n)
  let v : ℕ → SetAlgebraQuotient hΩ μ := fun n ↦ SetAlgebraQuotient.mk hΩ μ (B n) (hB n)
  have hu : Tendsto (fun n ↦ (u n : SetAlgebraCompletion hΩ μ)) atTop
      (𝓝 (completionMk hΩ μ hA hAc)) := tendsto_completionMk hΩ μ hA hAc
  have hv : Tendsto (fun n ↦ (v n : SetAlgebraCompletion hΩ μ)) atTop
      (𝓝 (completionMk hΩ μ hB hBc)) := tendsto_completionMk hΩ μ hB hBc
  have hud : Tendsto (fun n ↦ μ (A n ∆ B n)) atTop (𝓝 0) ↔
      Tendsto (fun n ↦ (u n, v n)) atTop (𝓤 (SetAlgebraQuotient hΩ μ)) := by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rw [uniformity_edist, tendsto_iInf]; intro ε; rw [tendsto_iInf]; intro hε
      simpa [u, v, SetAlgebraQuotient.edist_mk_mk] using h (Iio_mem_nhds hε)
    · rw [uniformity_edist, tendsto_iInf] at h; rw [ENNReal.tendsto_nhds_zero]; intro ε hε
      have h' := Filter.tendsto_principal.mp ((tendsto_iInf.mp (h ε)) hε)
      simpa [u, v, SetAlgebraQuotient.edist_mk_mk] using
        h'.mono fun _ hn ↦ le_of_lt (Set.mem_ofPred_eq.mp hn)
  have huc : Tendsto (fun n ↦ ((u n : SetAlgebraCompletion hΩ μ),
      (v n : SetAlgebraCompletion hΩ μ))) atTop (𝓤 (SetAlgebraCompletion hΩ μ)) ↔
      Tendsto (fun n ↦ (u n, v n)) atTop (𝓤 (SetAlgebraQuotient hΩ μ)) := by
    rw [← (UniformSpace.Completion.isUniformInducing_coe
      (SetAlgebraQuotient hΩ μ)).comap_uniformity, tendsto_comap_iff]; rfl
  rw [hud, ← huc, ← hu.inseparable_iff_uniformity hv, inseparable_iff_eq]

/-- Real-valued equivalence criterion for `completionMk` when `μ Set.univ ≠ ∞`. -/
theorem completionMk_eq_iff_toReal (hΩ : IsSetAlgebra Ω) (μ : AddContent ℝ≥0∞ Ω)
    [Fact (μ Set.univ ≠ ∞)] {A B : ℕ → Set X} (hA : ∀ n, A n ∈ Ω) (hAc : IsMuCauchy μ A)
    (hB : ∀ n, B n ∈ Ω) (hBc : IsMuCauchy μ B) :
    completionMk hΩ μ hA hAc = completionMk hΩ μ hB hBc ↔
      Tendsto (fun n ↦ (μ (A n ∆ B n)).toReal) atTop (𝓝 0) := by
  rw [completionMk_eq_iff, ENNReal.tendsto_toReal_zero_iff fun n ↦
    addContent_ne_top hΩ Fact.out (symmDiff_mem_algebra hΩ (hA n) (hB n))]

/-- Distance between two elements of `SetAlgebraCompletion hΩ μ` as the limit of
`(μ (A n ∆ B n)).toReal`. -/
theorem dist_completionMk (hΩ : IsSetAlgebra Ω) (μ : AddContent ℝ≥0∞ Ω)
    [Fact (μ Set.univ ≠ ∞)] {A B : ℕ → Set X} (hA : ∀ n, A n ∈ Ω) (hAc : IsMuCauchy μ A)
    (hB : ∀ n, B n ∈ Ω) (hBc : IsMuCauchy μ B) :
    Tendsto (fun n ↦ (μ (A n ∆ B n)).toReal) atTop
      (𝓝 (dist (completionMk hΩ μ hA hAc) (completionMk hΩ μ hB hBc))) := by
  have hA' := tendsto_completionMk hΩ μ hA hAc
  have hB' := tendsto_completionMk hΩ μ hB hBc
  simpa [UniformSpace.Completion.dist_eq, SetAlgebraQuotient.dist_mk_mk] using hA'.dist hB'

/-- A constant sequence in `Ω` represents its quotient image in `SetAlgebraCompletion hΩ μ`. -/
@[simp] theorem completionMk_const (hΩ : IsSetAlgebra Ω) (μ : AddContent ℝ≥0∞ Ω)
    {A : Set X} (hA : A ∈ Ω) :
    completionMk hΩ μ (fun _ ↦ hA) (isMuCauchy_const μ A) =
      (SetAlgebraQuotient.mk hΩ μ A hA : SetAlgebraCompletion hΩ μ) :=
  eq_completionMk_of_tendsto hΩ μ (fun _ ↦ hA) (isMuCauchy_const μ A) tendsto_const_nhds

/-- Complementation commutes with `completionMk`. -/
theorem completionMk_compl (hΩ : IsSetAlgebra Ω) (μ : AddContent ℝ≥0∞ Ω)
    {B : ℕ → Set X} (hB : ∀ n, B n ∈ Ω) (hBc : IsMuCauchy μ B) :
    completionMk hΩ μ (fun n ↦ hΩ.compl_mem (hB n)) hBc.compl = (completionMk hΩ μ hB hBc)ᶜ := by
  refine eq_completionMk_of_tendsto hΩ μ _ _ ?_
  have ht := (SetAlgebraCompletion.continuous_compl hΩ μ).continuousAt.tendsto.comp
    (tendsto_completionMk hΩ μ hB hBc)
  simpa only [Function.comp_def, ← SetAlgebraCompletion.coe_compl,
    ← SetAlgebraQuotient.mk_compl] using ht

/-- Binary union commutes with `completionMk` as Boolean join. -/
theorem completionMk_sup (hΩ : IsSetAlgebra Ω) (μ : AddContent ℝ≥0∞ Ω)
    {A B : ℕ → Set X} (hA : ∀ n, A n ∈ Ω) (hAc : IsMuCauchy μ A)
    (hB : ∀ n, B n ∈ Ω) (hBc : IsMuCauchy μ B) :
    completionMk hΩ μ (fun n ↦ hΩ.union_mem (hA n) (hB n)) (hAc.union hΩ hA hB hBc) =
      completionMk hΩ μ hA hAc ⊔ completionMk hΩ μ hB hBc := by
  refine eq_completionMk_of_tendsto hΩ μ _ _ ?_
  have ht := ((SetAlgebraCompletion.continuous_sup hΩ μ).tendsto _).comp
    ((tendsto_completionMk hΩ μ hA hAc).prodMk_nhds (tendsto_completionMk hΩ μ hB hBc))
  simpa only [Function.comp_def, ← SetAlgebraCompletion.coe_sup,
    ← SetAlgebraQuotient.mk_union] using ht

/-- Binary intersection commutes with `completionMk` as Boolean meet. -/
theorem completionMk_inf (hΩ : IsSetAlgebra Ω) (μ : AddContent ℝ≥0∞ Ω)
    {A B : ℕ → Set X} (hA : ∀ n, A n ∈ Ω) (hAc : IsMuCauchy μ A)
    (hB : ∀ n, B n ∈ Ω) (hBc : IsMuCauchy μ B) :
    completionMk hΩ μ (fun n ↦ hΩ.inter_mem (hA n) (hB n)) (hAc.inter hΩ hA hB hBc) =
      completionMk hΩ μ hA hAc ⊓ completionMk hΩ μ hB hBc := by
  refine eq_completionMk_of_tendsto hΩ μ _ _ ?_
  have ht := ((SetAlgebraCompletion.continuous_inf hΩ μ).tendsto _).comp
    ((tendsto_completionMk hΩ μ hA hAc).prodMk_nhds (tendsto_completionMk hΩ μ hB hBc))
  simpa only [Function.comp_def, ← SetAlgebraCompletion.coe_inf,
    ← SetAlgebraQuotient.mk_inter] using ht

/-- Set difference commutes with `completionMk` as Boolean difference. -/
theorem completionMk_sdiff (hΩ : IsSetAlgebra Ω) (μ : AddContent ℝ≥0∞ Ω)
    {A B : ℕ → Set X} (hA : ∀ n, A n ∈ Ω) (hAc : IsMuCauchy μ A)
    (hB : ∀ n, B n ∈ Ω) (hBc : IsMuCauchy μ B) :
    completionMk hΩ μ (fun n ↦ hΩ.sdiff_mem (hA n) (hB n)) (hAc.sdiff hΩ hA hB hBc) =
      completionMk hΩ μ hA hAc \ completionMk hΩ μ hB hBc := by
  refine eq_completionMk_of_tendsto hΩ μ _ _ ?_
  have ht := ((SetAlgebraCompletion.continuous_sdiff hΩ μ).tendsto _).comp
    ((tendsto_completionMk hΩ μ hA hAc).prodMk_nhds (tendsto_completionMk hΩ μ hB hBc))
  simpa only [Function.comp_def, ← SetAlgebraCompletion.coe_sdiff,
    ← SetAlgebraQuotient.mk_sdiff] using ht

/-- Symmetric difference commutes with `completionMk` as Boolean symmetric difference. -/
theorem completionMk_symmDiff (hΩ : IsSetAlgebra Ω) (μ : AddContent ℝ≥0∞ Ω)
    {A B : ℕ → Set X} (hA : ∀ n, A n ∈ Ω) (hAc : IsMuCauchy μ A)
    (hB : ∀ n, B n ∈ Ω) (hBc : IsMuCauchy μ B) :
    completionMk hΩ μ (fun n ↦ hΩ.union_mem (hΩ.sdiff_mem (hA n) (hB n))
        (hΩ.sdiff_mem (hB n) (hA n))) (hAc.symmDiff hΩ hA hB hBc) =
      completionMk hΩ μ hA hAc ∆ completionMk hΩ μ hB hBc := by
  refine eq_completionMk_of_tendsto hΩ μ _ _ ?_
  have ht := ((SetAlgebraCompletion.continuous_symmDiff hΩ μ).tendsto _).comp
    ((tendsto_completionMk hΩ μ hA hAc).prodMk_nhds (tendsto_completionMk hΩ μ hB hBc))
  simpa only [Function.comp_def, ← SetAlgebraCompletion.coe_symmDiff,
    ← SetAlgebraQuotient.mk_symmDiff, ← Set.symmDiff_def] using ht

/-- The lifted valuation `completionMeasure E = dist E ⊥` on `SetAlgebraCompletion hΩ μ`. -/
@[expose] noncomputable def completionMeasure {hΩ : IsSetAlgebra Ω} {μ : AddContent ℝ≥0∞ Ω}
    [Fact (μ Set.univ ≠ ∞)] (E : SetAlgebraCompletion hΩ μ) : ℝ := dist E ⊥

/-- Definitional unfolding of `Papers.«arxiv-0803.1749».completionMeasure`. -/
theorem completionMeasure_def {hΩ : IsSetAlgebra Ω} {μ : AddContent ℝ≥0∞ Ω}
    [Fact (μ Set.univ ≠ ∞)] (E : SetAlgebraCompletion hΩ μ) :
    completionMeasure E = dist E ⊥ := rfl

/-- `completionMeasure` is always nonnegative. -/
theorem completionMeasure_nonneg {hΩ : IsSetAlgebra Ω} {μ : AddContent ℝ≥0∞ Ω}
    [Fact (μ Set.univ ≠ ∞)] (E : SetAlgebraCompletion hΩ μ) :
    0 ≤ completionMeasure E := dist_nonneg

/-- `completionMeasure ⊥ = 0`. -/
@[simp, grind =] theorem completionMeasure_bot (hΩ : IsSetAlgebra Ω) (μ : AddContent ℝ≥0∞ Ω)
    [Fact (μ Set.univ ≠ ∞)] : completionMeasure (⊥ : SetAlgebraCompletion hΩ μ) = 0 := dist_self _

/-- `completionMeasure ⊤ = (μ Set.univ).toReal`. -/
@[simp, grind =] theorem completionMeasure_top (hΩ : IsSetAlgebra Ω) (μ : AddContent ℝ≥0∞ Ω)
    [Fact (μ Set.univ ≠ ∞)] :
    completionMeasure (⊤ : SetAlgebraCompletion hΩ μ) = (μ Set.univ).toReal := by
  rw [completionMeasure_def, ← SetAlgebraCompletion.coe_top, ← SetAlgebraCompletion.coe_bot,
    UniformSpace.Completion.dist_eq, SetAlgebraQuotient.dist_eq, symmDiff_bot,
    SetAlgebraQuotient.measure_top]

/-- `completionMeasure` agrees with `a.measure.toReal` on embedded quotient elements. -/
@[simp, grind =] theorem completionMeasure_coe {hΩ : IsSetAlgebra Ω} {μ : AddContent ℝ≥0∞ Ω}
    [Fact (μ Set.univ ≠ ∞)] (a : SetAlgebraQuotient hΩ μ) :
    completionMeasure (a : SetAlgebraCompletion hΩ μ) = a.measure.toReal := by
  rw [completionMeasure_def, ← SetAlgebraCompletion.coe_bot, UniformSpace.Completion.dist_eq,
    SetAlgebraQuotient.dist_eq, symmDiff_bot]

/-- `completionMeasure` of an embedded set `A ∈ Ω` equals `(μ A).toReal`. -/
theorem completionMeasure_mk (hΩ : IsSetAlgebra Ω) (μ : AddContent ℝ≥0∞ Ω)
    [Fact (μ Set.univ ≠ ∞)] (A : Set X) (hA : A ∈ Ω) :
    completionMeasure (SetAlgebraQuotient.mk hΩ μ A hA : SetAlgebraCompletion hΩ μ) =
      (μ A).toReal := by simp

/-- For any `μ`-Cauchy sequence `B` in `Ω`, `(μ (B n)).toReal` converges to
`completionMeasure (completionMk hΩ μ hB hBc)`. -/
theorem tendsto_completionMeasure_completionMk (hΩ : IsSetAlgebra Ω) (μ : AddContent ℝ≥0∞ Ω)
    [Fact (μ Set.univ ≠ ∞)] {B : ℕ → Set X} (hB : ∀ n, B n ∈ Ω) (hBc : IsMuCauchy μ B) :
    Tendsto (fun n ↦ (μ (B n)).toReal) atTop
      (𝓝 (completionMeasure (completionMk hΩ μ hB hBc))) := by
  have hB' : Tendsto (fun n ↦ (SetAlgebraQuotient.mk hΩ μ (B n) (hB n) :
      SetAlgebraCompletion hΩ μ)) atTop (𝓝 (completionMk hΩ μ hB hBc)) :=
    tendsto_completionMk hΩ μ hB hBc
  have heq : (fun n ↦ dist (SetAlgebraQuotient.mk hΩ μ (B n) (hB n) :
      SetAlgebraCompletion hΩ μ) ⊥) = fun n ↦ (μ (B n)).toReal := by
    ext n; rw [← SetAlgebraCompletion.coe_bot, UniformSpace.Completion.dist_eq,
      SetAlgebraQuotient.dist_eq, symmDiff_bot, SetAlgebraQuotient.measure_mk]
  rw [completionMeasure_def, ← heq]
  exact hB'.dist tendsto_const_nhds

/-- Strict positivity of `completionMeasure`: `completionMeasure E = 0 ↔ E = ⊥`. -/
@[simp, grind =] theorem completionMeasure_eq_zero_iff {hΩ : IsSetAlgebra Ω}
    {μ : AddContent ℝ≥0∞ Ω} [Fact (μ Set.univ ≠ ∞)] {E : SetAlgebraCompletion hΩ μ} :
    completionMeasure E = 0 ↔ E = ⊥ := dist_eq_zero

/-- Strict positivity of `completionMeasure`: `0 < completionMeasure E ↔ E ≠ ⊥`. -/
theorem completionMeasure_pos_iff {hΩ : IsSetAlgebra Ω} {μ : AddContent ℝ≥0∞ Ω}
    [Fact (μ Set.univ ≠ ∞)] {E : SetAlgebraCompletion hΩ μ} :
    0 < completionMeasure E ↔ E ≠ ⊥ := dist_pos

private lemma continuous_completionMeasure (hΩ : IsSetAlgebra Ω) (μ : AddContent ℝ≥0∞ Ω)
    [Fact (μ Set.univ ≠ ∞)] : Continuous (completionMeasure : SetAlgebraCompletion hΩ μ → ℝ) :=
  continuous_id.dist continuous_const

/-- `completionMeasure (E₁ ⊓ E₂) ≤ completionMeasure E₁`. -/
theorem completionMeasure_inf_le_left {hΩ : IsSetAlgebra Ω} {μ : AddContent ℝ≥0∞ Ω}
    [Fact (μ Set.univ ≠ ∞)] (E₁ E₂ : SetAlgebraCompletion hΩ μ) :
    completionMeasure (E₁ ⊓ E₂) ≤ completionMeasure E₁ := by
  have hc : Continuous (fun p : SetAlgebraCompletion hΩ μ × SetAlgebraCompletion hΩ μ ↦
      p.1 ⊓ p.2) := SetAlgebraCompletion.continuous_inf hΩ μ
  refine UniformSpace.Completion.induction_on₂ E₁ E₂ (isClosed_le
    ((continuous_completionMeasure hΩ μ).comp hc)
    ((continuous_completionMeasure hΩ μ).comp continuous_fst)) fun a b ↦ ?_
  rw [← SetAlgebraCompletion.coe_inf, completionMeasure_coe, completionMeasure_coe]
  exact ENNReal.toReal_mono (SetAlgebraQuotient.measure_ne_top Fact.out a)
    (SetAlgebraQuotient.measure_mono inf_le_left)

/-- `completionMeasure (E₁ ⊓ E₂) ≤ completionMeasure E₂`. -/
theorem completionMeasure_inf_le_right {hΩ : IsSetAlgebra Ω} {μ : AddContent ℝ≥0∞ Ω}
    [Fact (μ Set.univ ≠ ∞)] (E₁ E₂ : SetAlgebraCompletion hΩ μ) :
    completionMeasure (E₁ ⊓ E₂) ≤ completionMeasure E₂ := by
  rw [inf_comm]; exact completionMeasure_inf_le_left E₂ E₁

/-- Monotonicity of `completionMeasure`. -/
theorem completionMeasure_mono {hΩ : IsSetAlgebra Ω} {μ : AddContent ℝ≥0∞ Ω}
    [Fact (μ Set.univ ≠ ∞)] {E₁ E₂ : SetAlgebraCompletion hΩ μ} (h : E₁ ≤ E₂) :
    completionMeasure E₁ ≤ completionMeasure E₂ := by
  rw [← inf_of_le_left h]; exact completionMeasure_inf_le_right E₁ E₂

/-- Modularity of `completionMeasure`: `completionMeasure (E₁ ⊔ E₂) + completionMeasure (E₁ ⊓ E₂)
= completionMeasure E₁ + completionMeasure E₂`. -/
theorem completionMeasure_sup_add_completionMeasure_inf {hΩ : IsSetAlgebra Ω}
    {μ : AddContent ℝ≥0∞ Ω} [Fact (μ Set.univ ≠ ∞)] (E₁ E₂ : SetAlgebraCompletion hΩ μ) :
    completionMeasure (E₁ ⊔ E₂) + completionMeasure (E₁ ⊓ E₂) =
      completionMeasure E₁ + completionMeasure E₂ := by
  have hc_sup : Continuous (fun p : SetAlgebraCompletion hΩ μ × SetAlgebraCompletion hΩ μ ↦
      p.1 ⊔ p.2) := SetAlgebraCompletion.continuous_sup hΩ μ
  have hc_inf : Continuous (fun p : SetAlgebraCompletion hΩ μ × SetAlgebraCompletion hΩ μ ↦
      p.1 ⊓ p.2) := SetAlgebraCompletion.continuous_inf hΩ μ
  refine UniformSpace.Completion.induction_on₂ E₁ E₂ (isClosed_eq
    (((continuous_completionMeasure hΩ μ).comp hc_sup).add
      ((continuous_completionMeasure hΩ μ).comp hc_inf))
    (((continuous_completionMeasure hΩ μ).comp continuous_fst).add
      ((continuous_completionMeasure hΩ μ).comp continuous_snd))) fun a b ↦ ?_
  rw [← SetAlgebraCompletion.coe_sup, ← SetAlgebraCompletion.coe_inf,
    completionMeasure_coe, completionMeasure_coe, completionMeasure_coe, completionMeasure_coe,
    ← ENNReal.toReal_add (SetAlgebraQuotient.measure_ne_top Fact.out _)
      (SetAlgebraQuotient.measure_ne_top Fact.out _),
    ← ENNReal.toReal_add (SetAlgebraQuotient.measure_ne_top Fact.out _)
      (SetAlgebraQuotient.measure_ne_top Fact.out _),
    SetAlgebraQuotient.measure_sup_add_measure_inf]

/-- `completionMeasure (E₁ ∆ E₂) = dist E₁ E₂`. -/
theorem completionMeasure_symmDiff {hΩ : IsSetAlgebra Ω} {μ : AddContent ℝ≥0∞ Ω}
    [Fact (μ Set.univ ≠ ∞)] (E₁ E₂ : SetAlgebraCompletion hΩ μ) :
    completionMeasure (E₁ ∆ E₂) = dist E₁ E₂ := SetAlgebraCompletion.dist_symmDiff_eq_dist_bot E₁ E₂

/-- Disjointness equivalence with vanishing `completionMeasure (E₁ ⊓ E₂)`. -/
theorem disjoint_iff_completionMeasure_inf_eq_zero {hΩ : IsSetAlgebra Ω}
    {μ : AddContent ℝ≥0∞ Ω} [Fact (μ Set.univ ≠ ∞)] {E₁ E₂ : SetAlgebraCompletion hΩ μ} :
    Disjoint E₁ E₂ ↔ completionMeasure (E₁ ⊓ E₂) = 0 := by
  rw [disjoint_iff, completionMeasure_eq_zero_iff]

/-- Equivalence `E₁ ⊓ E₂ = ⊥ ↔ completionMeasure (E₁ ⊓ E₂) = 0`. -/
theorem inf_eq_bot_iff_completionMeasure_inf_eq_zero {hΩ : IsSetAlgebra Ω}
    {μ : AddContent ℝ≥0∞ Ω} [Fact (μ Set.univ ≠ ∞)] {E₁ E₂ : SetAlgebraCompletion hΩ μ} :
    E₁ ⊓ E₂ = ⊥ ↔ completionMeasure (E₁ ⊓ E₂) = 0 := completionMeasure_eq_zero_iff.symm

/-- Disjointness of `completionMk` elements is equivalent to `(μ (B₁ n ∩ B₂ n)).toReal → 0`. -/
theorem inf_eq_bot_iff_tendsto_inter (hΩ : IsSetAlgebra Ω) (μ : AddContent ℝ≥0∞ Ω)
    [Fact (μ Set.univ ≠ ∞)] {B₁ B₂ : ℕ → Set X} (hB₁ : ∀ n, B₁ n ∈ Ω) (hBc₁ : IsMuCauchy μ B₁)
    (hB₂ : ∀ n, B₂ n ∈ Ω) (hBc₂ : IsMuCauchy μ B₂) :
    completionMk hΩ μ hB₁ hBc₁ ⊓ completionMk hΩ μ hB₂ hBc₂ = ⊥ ↔
      Tendsto (fun n ↦ (μ (B₁ n ∩ B₂ n)).toReal) atTop (𝓝 0) := by
  rw [← completionMk_inf hΩ μ hB₁ hBc₁ hB₂ hBc₂, ← completionMeasure_eq_zero_iff]
  have ht := tendsto_completionMeasure_completionMk hΩ μ
    (fun n ↦ hΩ.inter_mem (hB₁ n) (hB₂ n)) (hBc₁.inter hΩ hB₁ hB₂ hBc₂)
  exact ⟨fun h0 ↦ h0 ▸ ht, fun h0 ↦ tendsto_nhds_unique ht h0⟩

/-- Vanishing of `completionMeasure (E₁ ⊓ E₂)` for `completionMk` elements is equivalent to
`(μ (B₁ n ∩ B₂ n)).toReal → 0`. -/
theorem completionMeasure_inf_eq_zero_iff_tendsto_inter (hΩ : IsSetAlgebra Ω)
    (μ : AddContent ℝ≥0∞ Ω) [Fact (μ Set.univ ≠ ∞)] {B₁ B₂ : ℕ → Set X}
    (hB₁ : ∀ n, B₁ n ∈ Ω) (hBc₁ : IsMuCauchy μ B₁)
    (hB₂ : ∀ n, B₂ n ∈ Ω) (hBc₂ : IsMuCauchy μ B₂) :
    completionMeasure (completionMk hΩ μ hB₁ hBc₁ ⊓ completionMk hΩ μ hB₂ hBc₂) = 0 ↔
      Tendsto (fun n ↦ (μ (B₁ n ∩ B₂ n)).toReal) atTop (𝓝 0) :=
  completionMeasure_eq_zero_iff.trans (inf_eq_bot_iff_tendsto_inter hΩ μ hB₁ hBc₁ hB₂ hBc₂)

/-- Finite additivity of `completionMeasure` on disjoint elements. -/
theorem completionMeasure_sup_of_disjoint {hΩ : IsSetAlgebra Ω} {μ : AddContent ℝ≥0∞ Ω}
    [Fact (μ Set.univ ≠ ∞)] {E₁ E₂ : SetAlgebraCompletion hΩ μ} (hd : Disjoint E₁ E₂) :
    completionMeasure (E₁ ⊔ E₂) = completionMeasure E₁ + completionMeasure E₂ := by
  have hm := completionMeasure_sup_add_completionMeasure_inf E₁ E₂
  rwa [hd.eq_bot, completionMeasure_bot, add_zero] at hm

/-- For `E₁ ≤ E₂`, `completionMeasure (E₂ \ E₁) = completionMeasure E₂ - completionMeasure E₁`. -/
theorem completionMeasure_sdiff_eq_sub {hΩ : IsSetAlgebra Ω} {μ : AddContent ℝ≥0∞ Ω}
    [Fact (μ Set.univ ≠ ∞)] {E₁ E₂ : SetAlgebraCompletion hΩ μ} (h : E₁ ≤ E₂) :
    completionMeasure (E₂ \ E₁) = completionMeasure E₂ - completionMeasure E₁ := by
  have hadd := completionMeasure_sup_of_disjoint (disjoint_sdiff_self_left : Disjoint (E₂ \ E₁) E₁)
  rw [sdiff_sup_cancel h] at hadd; linarith

/-- For `E₁ ≤ E₂`, `dist E₁ E₂ = completionMeasure (E₂ \ E₁)`. -/
theorem dist_eq_completionMeasure_sdiff_of_le {hΩ : IsSetAlgebra Ω} {μ : AddContent ℝ≥0∞ Ω}
    [Fact (μ Set.univ ≠ ∞)] {E₁ E₂ : SetAlgebraCompletion hΩ μ} (h : E₁ ≤ E₂) :
    dist E₁ E₂ = completionMeasure (E₂ \ E₁) := by
  rw [← completionMeasure_symmDiff, symmDiff_of_le h]

/-! ### 5. Countable Unions in the Completion -/

/-- The finite partial unions `n ↦ (Finset.range n).sup seq` form a Cauchy sequence in
`SetAlgebraCompletion hΩ μ`. -/
theorem cauchySeq_finset_sup {hΩ : IsSetAlgebra Ω} {μ : AddContent ℝ≥0∞ Ω}
    [Fact (μ Set.univ ≠ ∞)] (seq : ℕ → SetAlgebraCompletion hΩ μ) :
    CauchySeq (fun n ↦ (Finset.range n).sup seq) := by
  let U : ℕ → SetAlgebraCompletion hΩ μ := fun n ↦ (Finset.range n).sup seq
  have hU_mono : Monotone U := fun m n hmn ↦ Finset.sup_mono (Finset.range_mono hmn)
  let a : ℕ → ℝ := fun n ↦ completionMeasure (U n)
  have ha_mono : Monotone a := fun m n hmn ↦ completionMeasure_mono (hU_mono hmn)
  have ha_bdd : BddAbove (Set.range a) := ⟨completionMeasure (⊤ : SetAlgebraCompletion hΩ μ), by
    rintro _ ⟨n, rfl⟩; exact completionMeasure_mono le_top⟩
  have ha_cauchy : CauchySeq a := (tendsto_atTop_ciSup ha_mono ha_bdd).cauchySeq
  rw [Metric.cauchySeq_iff] at ha_cauchy ⊢
  intro ε hε; obtain ⟨N, hN⟩ := ha_cauchy ε hε; refine ⟨N, fun m hm n hn ↦ ?_⟩
  have hdist : dist (U m) (U n) = dist (a m) (a n) := by
    rcases le_total m n with hmn | hnm
    · rw [dist_eq_completionMeasure_sdiff_of_le (hU_mono hmn),
        completionMeasure_sdiff_eq_sub (hU_mono hmn), Real.dist_eq, abs_sub_comm,
        abs_of_nonneg (sub_nonneg.mpr (ha_mono hmn))]
    · rw [dist_comm, dist_eq_completionMeasure_sdiff_of_le (hU_mono hnm),
        completionMeasure_sdiff_eq_sub (hU_mono hnm), Real.dist_eq,
        abs_of_nonneg (sub_nonneg.mpr (ha_mono hnm))]
  exact hdist ▸ hN m hm n hn

/-- The countable union `⋃_{i=0}^∞ seq i` in `SetAlgebraCompletion hΩ μ`, defined as the Cauchy
limit of the finite partial unions `(Finset.range n).sup seq`. -/
@[expose] noncomputable def completionSigmaUnion {hΩ : IsSetAlgebra Ω} {μ : AddContent ℝ≥0∞ Ω}
    (seq : ℕ → SetAlgebraCompletion hΩ μ) :
    SetAlgebraCompletion hΩ μ := limUnder atTop (fun n ↦ (Finset.range n).sup seq)

/-- Definitional unfolding of `Papers.«arxiv-0803.1749».completionSigmaUnion`. -/
theorem completionSigmaUnion_def {hΩ : IsSetAlgebra Ω} {μ : AddContent ℝ≥0∞ Ω}
    (seq : ℕ → SetAlgebraCompletion hΩ μ) :
    completionSigmaUnion seq = limUnder atTop (fun n ↦ (Finset.range n).sup seq) := rfl

/-- The finite partial unions `(Finset.range n).sup seq` converge to `completionSigmaUnion seq`. -/
theorem tendsto_completionSigmaUnion {hΩ : IsSetAlgebra Ω} {μ : AddContent ℝ≥0∞ Ω}
    [Fact (μ Set.univ ≠ ∞)] (seq : ℕ → SetAlgebraCompletion hΩ μ) :
    Tendsto (fun n ↦ (Finset.range n).sup seq) atTop (𝓝 (completionSigmaUnion seq)) :=
  (cauchySeq_finset_sup seq).tendsto_limUnder

/-- Every finite partial union `(Finset.range n).sup seq` lies below `completionSigmaUnion seq`. -/
theorem finset_sup_le_completionSigmaUnion {hΩ : IsSetAlgebra Ω} {μ : AddContent ℝ≥0∞ Ω}
    [Fact (μ Set.univ ≠ ∞)] (seq : ℕ → SetAlgebraCompletion hΩ μ) (n : ℕ) :
    (Finset.range n).sup seq ≤ completionSigmaUnion seq := by
  let U : ℕ → SetAlgebraCompletion hΩ μ := fun m ↦ (Finset.range m).sup seq
  have hc : Continuous (fun p : SetAlgebraCompletion hΩ μ × SetAlgebraCompletion hΩ μ ↦
      p.1 ⊓ p.2) := SetAlgebraCompletion.continuous_inf hΩ μ
  have h1 : Tendsto (fun m ↦ U n ⊓ U m) atTop (𝓝 (U n ⊓ completionSigmaUnion seq)) :=
    (hc.tendsto _).comp (tendsto_const_nhds.prodMk_nhds (tendsto_completionSigmaUnion seq))
  have h2 : Tendsto (fun m ↦ U n ⊓ U m) atTop (𝓝 (U n)) := tendsto_const_nhds.congr' <|
    Filter.eventually_atTop.mpr ⟨n, fun _ hm ↦
      (inf_of_le_left (Finset.sup_mono (Finset.range_mono hm))).symm⟩
  have heq : U n ⊓ completionSigmaUnion seq = U n := tendsto_nhds_unique h1 h2
  exact le_of_inf_eq heq

/-- Every term `seq i` lies below `completionSigmaUnion seq`. -/
theorem le_completionSigmaUnion {hΩ : IsSetAlgebra Ω} {μ : AddContent ℝ≥0∞ Ω}
    [Fact (μ Set.univ ≠ ∞)] (seq : ℕ → SetAlgebraCompletion hΩ μ) (i : ℕ) :
    seq i ≤ completionSigmaUnion seq :=
  (Finset.le_sup (f := seq) (Finset.mem_range.mpr (Nat.lt_succ_self i))).trans
    (finset_sup_le_completionSigmaUnion seq (i + 1))

/-- The residual completion measure `completionMeasure (completionSigmaUnion seq \
(Finset.range n).sup seq)` tends to `0` as `n → ∞`. -/
theorem tendsto_completionMeasure_completionSigmaUnion_sdiff {hΩ : IsSetAlgebra Ω}
    {μ : AddContent ℝ≥0∞ Ω} [Fact (μ Set.univ ≠ ∞)] (seq : ℕ → SetAlgebraCompletion hΩ μ) :
    Tendsto (fun n ↦ completionMeasure (completionSigmaUnion seq \ (Finset.range n).sup seq))
      atTop (𝓝 0) := by
  have heq : ∀ n, completionMeasure (completionSigmaUnion seq \ (Finset.range n).sup seq) =
      dist ((Finset.range n).sup seq) (completionSigmaUnion seq) := fun n ↦
    (dist_eq_completionMeasure_sdiff_of_le (finset_sup_le_completionSigmaUnion seq n)).symm
  simp_rw [heq]; exact tendsto_iff_dist_tendsto_zero.mp (tendsto_completionSigmaUnion seq)

/-- Uniqueness of `completionSigmaUnion`: any `E` dominating every finite partial union
`(Finset.range n).sup seq` with `completionMeasure (E \ (Finset.range n).sup seq) → 0` equals
`completionSigmaUnion seq`. -/
theorem eq_completionSigmaUnion_of_spec {hΩ : IsSetAlgebra Ω} {μ : AddContent ℝ≥0∞ Ω}
    [Fact (μ Set.univ ≠ ∞)] (seq : ℕ → SetAlgebraCompletion hΩ μ) (E : SetAlgebraCompletion hΩ μ)
    (hspec : (∀ n, (Finset.range n).sup seq ≤ E) ∧
      Tendsto (fun n ↦ completionMeasure (E \ (Finset.range n).sup seq)) atTop (𝓝 0)) :
    E = completionSigmaUnion seq := by
  have hdist : Tendsto (fun n ↦ dist ((Finset.range n).sup seq) E) atTop (𝓝 0) :=
    hspec.2.congr fun n ↦ (dist_eq_completionMeasure_sdiff_of_le (hspec.1 n)).symm
  exact tendsto_nhds_unique (tendsto_iff_dist_tendsto_zero.mpr hdist)
    (tendsto_completionSigmaUnion seq)

/-- `completionSigmaUnion seq` is the least upper bound of `Set.range seq` in
`SetAlgebraCompletion hΩ μ`. -/
theorem isLUB_range_completionSigmaUnion {hΩ : IsSetAlgebra Ω} {μ : AddContent ℝ≥0∞ Ω}
    [Fact (μ Set.univ ≠ ∞)] (seq : ℕ → SetAlgebraCompletion hΩ μ) :
    IsLUB (Set.range seq) (completionSigmaUnion seq) := by
  refine ⟨?_, fun b hb ↦ ?_⟩
  · rintro _ ⟨i, rfl⟩; exact le_completionSigmaUnion seq i
  · have hU : ∀ n, (Finset.range n).sup seq ≤ b := fun n ↦ Finset.sup_le fun i _ ↦ hb ⟨i, rfl⟩
    have hc : Continuous (fun p : SetAlgebraCompletion hΩ μ × SetAlgebraCompletion hΩ μ ↦
        p.1 ⊓ p.2) := SetAlgebraCompletion.continuous_inf hΩ μ
    have h1 : Tendsto (fun n ↦ (Finset.range n).sup seq ⊓ b) atTop
        (𝓝 (completionSigmaUnion seq ⊓ b)) :=
      (hc.tendsto _).comp ((tendsto_completionSigmaUnion seq).prodMk_nhds tendsto_const_nhds)
    have h2 : Tendsto (fun n ↦ (Finset.range n).sup seq ⊓ b) atTop
        (𝓝 (completionSigmaUnion seq)) :=
      (tendsto_completionSigmaUnion seq).congr fun n ↦ (inf_of_le_left (hU n)).symm
    exact le_of_inf_eq (tendsto_nhds_unique h1 h2)

end Papers.arxiv_0803_1749
