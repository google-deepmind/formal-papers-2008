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

public import Papers.arxiv_0803_1749.CauchyLimitSets

/-!
# Isomorphism Between Algebra Completion and Carathéodory Extension

This file formalizes Sections 2 and 3 of Jun Tanaka, *An isomorphism between the completion of an
algebra and its Caratheodory Extension* (`arXiv:0803.1749v1`, `2008-03-12`), constructing the
canonical map from the uniform completion `SetAlgebraCompletion hΩ μ` to `CauchyLimitQuotient hΩ μ`
and proving that it is both an isometry and a σ-algebra isomorphism onto the measure algebra of the
Carathéodory extension under finite total measure (`μ Set.univ ≠ ∞`).

## Main declarations

* `Papers.«arxiv-0803.1749».completionToSet`,
  `Papers.«arxiv-0803.1749».isCauchyLimitSet_completionToSet`: selection of a fast
  `limsup` representative set for each element of `SetAlgebraCompletion hΩ μ`, which lies in
  `IsCauchyLimitSet hΩ μ`.
* `Papers.«arxiv-0803.1749».symmDiffNull_limsup_of_completionMk_eq`,
  `Papers.«arxiv-0803.1749».completionToSet_symmDiffNull_limsup`,
  `Papers.«arxiv-0803.1749».completionToQuotient`,
  `Papers.«arxiv-0803.1749».completionToQuotient_completionMk`: well-definedness up to
  `SymmDiffNull` and the induced quotient map
  `SetAlgebraCompletion hΩ μ → CauchyLimitQuotient hΩ μ`.
* `Papers.«arxiv-0803.1749».surjective_completionToQuotient`,
  `Papers.«arxiv-0803.1749».dist_completionToQuotient`,
  `Papers.«arxiv-0803.1749».isometry_completionToQuotient`,
  `Papers.«arxiv-0803.1749».injective_completionToQuotient`,
  `Papers.«arxiv-0803.1749».bijective_completionToQuotient`,
  `Papers.«arxiv-0803.1749».completionIsometricCauchyLimit`: surjectivity (without
  σ-subadditivity) and the isometric equivalence `≃ᵢ` under `μ.IsSigmaSubadditive`.
* `Papers.«arxiv-0803.1749».IsSigmaAlgebraIso`: σ-algebra isomorphism predicate between
  Boolean algebras equipped with countable union operations.
* `Papers.«arxiv-0803.1749».exists_finUnion_approx_of_tendsto`,
  `Papers.«arxiv-0803.1749».isMuCauchy_finUnion_approx`,
  `Papers.«arxiv-0803.1749».completionMk_finUnion_approx_eq_sigmaUnion`: diagonal finite
  union approximation of countable unions of Cauchy limit-point sets in `SetAlgebraCompletion hΩ μ`.
* `Papers.«arxiv-0803.1749».completionToQuotient_sup`,
  `Papers.«arxiv-0803.1749».completionToQuotient_compl`,
  `Papers.«arxiv-0803.1749».completionToQuotient_inf`,
  `Papers.«arxiv-0803.1749».completionToQuotient_sigmaUnion`,
  `Papers.«arxiv-0803.1749».isSigmaAlgebraIso_completionToQuotient`,
  `Papers.«arxiv-0803.1749».completionOrderIsoCauchyLimit`: preservation of Boolean and
  countable-union operations and the resulting order isomorphism `≃o`.
* `Papers.«arxiv-0803.1749».completionOrderIsoMeasureAlgebra`,
  `Papers.«arxiv-0803.1749».completionIsometricMeasureAlgebra`,
  `Papers.«arxiv-0803.1749».isSigmaAlgebraIso_completionToMeasureAlgebra`: the resulting
  order isomorphism, isometry, and σ-algebra isomorphism onto `MeasureAlgebra` of
  `caratheodoryExtensionMeasure hΩ μ hσ`.

## Source correspondence

* `main.tex` (`arXiv:0803.1749v1`), Section 2, Definition 2
  and Remark 1 (lines 122–129): `completionToSet`, `isCauchyLimitSet_completionToSet`.
* `main.tex`, Section 2, Lemma 1 (lines 133–150):
  `symmDiffNull_limsup_of_completionMk_eq`, `completionToSet_symmDiffNull_limsup`,
  `completionToQuotient`, `completionToQuotient_completionMk`.
* `main.tex`, Section 2, Theorem 1 (lines 156–200):
  `surjective_completionToQuotient`, `dist_completionToQuotient`, `isometry_completionToQuotient`,
  `injective_completionToQuotient`, `bijective_completionToQuotient`,
  `completionIsometricCauchyLimit`.
* `main.tex`, Section 2, Definition 3 (lines 203–212):
  `IsSigmaAlgebraIso`.
* `main.tex`, Section 2, Lemma 2 (lines 215–246):
  `exists_finUnion_approx_of_tendsto`, `isMuCauchy_finUnion_approx`,
  `completionMk_finUnion_approx_eq_sigmaUnion`.
* `main.tex`, Section 2, Theorem 2 (lines 249–288):
  `completionToQuotient_sup`, `completionToQuotient_compl`, `completionToQuotient_inf`,
  `completionToQuotient_sigmaUnion`, `isSigmaAlgebraIso_completionToQuotient`,
  `completionOrderIsoCauchyLimit`.
* `main.tex`, Section 3 (Conclusion, lines 293–295):
  `completionOrderIsoMeasureAlgebra`, `completionIsometricMeasureAlgebra`,
  `isSigmaAlgebraIso_completionToMeasureAlgebra`.

## Formalization notes

* In Lemma 2 (lines 215–221 of `main.tex`), the stated
  intermediate bound writes the tail term `μ^*(⋃_{i = N_L + 1}^∞ S_i)`, which need not tend to `0`
  as `N_L → ∞` when the sets `S_i` are not disjoint (for example, if `S_i = Set.univ` for every
  `i` and `0 < μ Set.univ < ∞`). Formalizing Lemma 2 replaces the tail term
  `⋃ i ≥ N + 1, S i` with the monotone residual `(⋃ i, S i) \ (⋃ i < N, S i)` (in Lean,
  `(⋃ i, S i) \ (⋃ i ∈ Finset.range N, S i)`), whose outer measure converges to `0` as `N → ∞`
  when `μ Set.univ ≠ ∞`.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal symmDiff Topology

namespace Papers.arxiv_0803_1749

variable {X : Type*} {Ω : Set (Set X)}

/-! ### Private Outer-Measure and `completionMk` Helpers -/

private lemma symmDiff_mem_algebra (hΩ : IsSetAlgebra Ω) {A B : Set X}
    (hA : A ∈ Ω) (hB : B ∈ Ω) : A ∆ B ∈ Ω :=
  hΩ.union_mem (hΩ.sdiff_mem hA hB) (hΩ.sdiff_mem hB hA)

private lemma biUnion_symmDiff_biUnion_subset {ι : Type*} (s : Finset ι)
    (A B : ι → Set X) :
    (⋃ i ∈ s, A i) ∆ (⋃ i ∈ s, B i) ⊆ ⋃ i ∈ s, (A i ∆ B i) := by
  intro x hx
  simp only [mem_symmDiff, mem_iUnion, exists_prop] at hx ⊢
  rcases hx with ⟨⟨i, hi, hAi⟩, hnot⟩ | ⟨⟨i, hi, hBi⟩, hnot⟩
  · exact ⟨i, hi, Or.inl ⟨hAi, fun hBi ↦ hnot ⟨i, hi, hBi⟩⟩⟩
  · exact ⟨i, hi, Or.inr ⟨hBi, fun hAi ↦ hnot ⟨i, hi, hAi⟩⟩⟩

private lemma symmDiff_symmDiff_symmDiff_subset {A₁ A₂ B₁ B₂ : Set X} :
    (A₁ ∆ A₂) ∆ (B₁ ∆ B₂) ⊆ A₁ ∆ B₁ ∪ A₂ ∆ B₂ := fun _ hx ↦ by
  simp only [mem_symmDiff, mem_union] at hx ⊢; tauto

private lemma tendsto_outerMeasure_symmDiff_triangle {hΩ : IsSetAlgebra Ω}
    {μ : AddContent ℝ≥0∞ Ω} {A B : ℕ → Set X} {S : Set X}
    (h1 : Tendsto (fun n ↦ caratheodoryOuterMeasure hΩ μ (A n ∆ B n)) atTop (𝓝 0))
    (h2 : Tendsto (fun n ↦ caratheodoryOuterMeasure hΩ μ (B n ∆ S)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ caratheodoryOuterMeasure hΩ μ (A n ∆ S)) atTop (𝓝 0) := by
  have hsum : Tendsto (fun n ↦ caratheodoryOuterMeasure hΩ μ (A n ∆ B n) +
      caratheodoryOuterMeasure hΩ μ (B n ∆ S)) atTop (𝓝 0) := by
    simpa only [add_zero] using h1.add h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ ↦ zero_le) fun n ↦ ?_
  exact (measure_mono (symmDiff_triangle (A n) (B n) S)).trans (measure_union_le _ _)

private lemma symmDiffNull_of_tendsto_of_completionMk_eq (hΩ : IsSetAlgebra Ω)
    (μ : AddContent ℝ≥0∞ Ω) {A B : ℕ → Set X} (hA : ∀ n, A n ∈ Ω) (hAc : IsMuCauchy μ A)
    (hB : ∀ n, B n ∈ Ω) (hBc : IsMuCauchy μ B)
    (hmk : completionMk hΩ μ hA hAc = completionMk hΩ μ hB hBc) {S₁ S₂ : Set X}
    (htA : Tendsto (fun n ↦ caratheodoryOuterMeasure hΩ μ (A n ∆ S₁)) atTop (𝓝 0))
    (htB : Tendsto (fun n ↦ caratheodoryOuterMeasure hΩ μ (B n ∆ S₂)) atTop (𝓝 0)) :
    SymmDiffNull hΩ μ S₁ S₂ := by
  have hAB : Tendsto (fun n ↦ caratheodoryOuterMeasure hΩ μ (A n ∆ B n)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ((completionMk_eq_iff hΩ μ hA hAc hB hBc).mp hmk) (fun _ ↦ zero_le)
      fun n ↦ caratheodoryOuterMeasure_le_of_mem hΩ μ (symmDiff_mem_algebra hΩ (hA n) (hB n))
  have hsum : Tendsto (fun n ↦ caratheodoryOuterMeasure hΩ μ (A n ∆ S₁) +
      caratheodoryOuterMeasure hΩ μ (A n ∆ B n) +
      caratheodoryOuterMeasure hΩ μ (B n ∆ S₂)) atTop (𝓝 0) := by
    simpa only [add_zero] using (htA.add hAB).add htB
  rw [symmDiffNull_iff]
  refine nonpos_iff_eq_zero.mp (ge_of_tendsto hsum (Eventually.of_forall fun n ↦ ?_))
  have hsub : S₁ ∆ S₂ ⊆ (S₁ ∆ A n ∪ A n ∆ B n) ∪ B n ∆ S₂ :=
    (symmDiff_triangle S₁ (B n) S₂).trans
      (union_subset_union_left _ (symmDiff_triangle S₁ (A n) (B n)))
  calc caratheodoryOuterMeasure hΩ μ (S₁ ∆ S₂)
      ≤ caratheodoryOuterMeasure hΩ μ ((S₁ ∆ A n ∪ A n ∆ B n) ∪ B n ∆ S₂) :=
        measure_mono hsub
    _ ≤ caratheodoryOuterMeasure hΩ μ (A n ∆ S₁) +
          caratheodoryOuterMeasure hΩ μ (A n ∆ B n) +
          caratheodoryOuterMeasure hΩ μ (B n ∆ S₂) := by
        rw [symmDiff_comm (A n) S₁]
        exact (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)

private lemma tendsto_caratheodory_sdiff_finset_iUnion (hΩ : IsSetAlgebra Ω)
    (μ : AddContent ℝ≥0∞ Ω) (hσ : μ.IsSigmaSubadditive) [Fact (μ Set.univ ≠ ∞)]
    {S : ℕ → Set X} (hS : ∀ i, IsCauchyLimitSet hΩ μ (S i)) :
    Tendsto (fun N ↦ caratheodoryOuterMeasure hΩ μ
      ((⋃ i, S i) \ (⋃ i ∈ Finset.range N, S i))) atTop (𝓝 0) := by
  let ν := caratheodoryExtensionMeasure hΩ μ hσ
  let U : Set X := ⋃ i, S i
  let T : ℕ → Set X := fun N ↦ ⋃ i ∈ Finset.range N, S i
  have hSm : ∀ i, MeasurableSet[(caratheodoryOuterMeasure hΩ μ).caratheodory] (S i) :=
    fun i ↦ measurableSet_caratheodory_of_isCauchyLimitSet (hS i)
  have hUm : MeasurableSet[(caratheodoryOuterMeasure hΩ μ).caratheodory] U :=
    MeasurableSet.iUnion hSm
  have hTm : ∀ N, MeasurableSet[(caratheodoryOuterMeasure hΩ μ).caratheodory] (T N) := fun N ↦
    MeasurableSet.biUnion (Finset.range N).countable_toSet fun i _ ↦ hSm i
  have hanti : Antitone (fun N ↦ U \ T N) := fun m n hmn ↦
    sdiff_subset_sdiff_right (biUnion_subset_biUnion_left (Finset.range_mono hmn))
  have hinter : (⋂ N, (U \ T N)) = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro x hx
    simp only [mem_iInter, Set.mem_sdiff, mem_iUnion, exists_prop, Finset.mem_range, U, T] at hx
    obtain ⟨i, hxi⟩ := (hx 0).1
    exact (hx (i + 1)).2 ⟨i, Nat.lt_succ_self i, hxi⟩
  have ht_ν := tendsto_measure_iInter_atTop (μ := ν)
    (fun N ↦ (hUm.diff (hTm N)).nullMeasurableSet) hanti ⟨0, measure_ne_top ν _⟩
  rw [hinter, measure_empty] at ht_ν
  exact ht_ν.congr fun N ↦ caratheodoryExtensionMeasure_apply hΩ μ hσ (U \ T N)

private lemma tendsto_caratheodory_biUnion_symmDiff {hΩ : IsSetAlgebra Ω}
    {μ : AddContent ℝ≥0∞ Ω} {B : ℕ → ℕ → Set X} {S : ℕ → Set X}
    (ht : ∀ i, Tendsto (fun n ↦ caratheodoryOuterMeasure hΩ μ (B i n ∆ S i)) atTop (𝓝 0))
    (n : ℕ) :
    Tendsto (fun k ↦ caratheodoryOuterMeasure hΩ μ
      ((⋃ i ∈ Finset.range n, S i) ∆ (⋃ i ∈ Finset.range n, B i k))) atTop (𝓝 0) := by
  have ht_sum : Tendsto (fun k ↦ ∑ i ∈ Finset.range n,
      caratheodoryOuterMeasure hΩ μ (B i k ∆ S i)) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using
      tendsto_finsetSum (Finset.range n) fun i _ ↦ ht i
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht_sum
    (fun _ ↦ zero_le) fun k ↦ ?_
  refine (measure_mono (biUnion_symmDiff_biUnion_subset (Finset.range n) S
    (fun i ↦ B i k))).trans ?_
  refine (measure_biUnion_finset_le _ _).trans_eq ?_
  exact Finset.sum_congr rfl fun i _ ↦ by rw [symmDiff_comm]

private lemma biUnion_range_succ (B : ℕ → Set X) (n : ℕ) :
    (⋃ i ∈ Finset.range (n + 1), B i) = (⋃ i ∈ Finset.range n, B i) ∪ B n := by
  ext x
  simp only [mem_iUnion, exists_prop, Finset.mem_range, mem_union, Nat.lt_succ_iff_lt_or_eq]
  constructor
  · rintro ⟨i, hi | rfl, hxi⟩
    · exact Or.inl ⟨i, hi, hxi⟩
    · exact Or.inr hxi
  · rintro (⟨i, hi, hxi⟩ | hxn)
    · exact ⟨i, Or.inl hi, hxi⟩
    · exact ⟨n, Or.inr rfl, hxn⟩

private lemma completionMk_congr (hΩ : IsSetAlgebra Ω) (μ : AddContent ℝ≥0∞ Ω)
    {A B : ℕ → Set X} (hA : ∀ n, A n ∈ Ω) (hAc : IsMuCauchy μ A)
    (hB : ∀ n, B n ∈ Ω) (hBc : IsMuCauchy μ B) (hAB : ∀ n, A n = B n) :
    completionMk hΩ μ hA hAc = completionMk hΩ μ hB hBc := by
  rw [completionMk_eq_iff]
  simp [hAB, addContent_empty]

private lemma isMuCauchy_finset_biUnion (hΩ : IsSetAlgebra Ω) (μ : AddContent ℝ≥0∞ Ω)
    {B : ℕ → ℕ → Set X} (hB : ∀ i k, B i k ∈ Ω) (hBc : ∀ i, IsMuCauchy μ (B i)) (n : ℕ) :
    IsMuCauchy μ (fun k ↦ ⋃ i ∈ Finset.range n, B i k) := by
  induction n with
  | zero =>
    simpa only [Finset.range_zero, Finset.notMem_empty, iUnion_false, iUnion_empty] using
      isMuCauchy_const μ (∅ : Set X)
  | succ n ih =>
    have hmem : ∀ k, (⋃ i ∈ Finset.range n, B i k) ∈ Ω := fun k ↦
      hΩ.biUnion_mem (Finset.range n) fun i _ ↦ hB i k
    have heq : (fun k ↦ ⋃ i ∈ Finset.range (n + 1), B i k) =
        fun k ↦ (⋃ i ∈ Finset.range n, B i k) ∪ B n k :=
      funext fun k ↦ biUnion_range_succ (fun i ↦ B i k) n
    rw [heq]
    exact ih.union hΩ hmem (hB n) (hBc n)

private lemma completionMk_finset_biUnion (hΩ : IsSetAlgebra Ω) (μ : AddContent ℝ≥0∞ Ω)
    (E : ℕ → SetAlgebraCompletion hΩ μ) {B : ℕ → ℕ → Set X}
    (hB : ∀ i k, B i k ∈ Ω) (hBc : ∀ i, IsMuCauchy μ (B i))
    (hE : ∀ i, completionMk hΩ μ (hB i) (hBc i) = E i) (n : ℕ) :
    completionMk hΩ μ (fun k ↦ hΩ.biUnion_mem (Finset.range n) fun i _ ↦ hB i k)
      (isMuCauchy_finset_biUnion hΩ μ hB hBc n) = (Finset.range n).sup E := by
  induction n with
  | zero =>
    conv_rhs => rw [Finset.range_zero, Finset.sup_empty]
    refine (completionMk_congr hΩ μ _ _ (fun _ ↦ hΩ.empty_mem) (isMuCauchy_const μ ∅)
      fun k ↦ by simp).trans ?_
    rw [completionMk_const, SetAlgebraQuotient.mk_empty, SetAlgebraCompletion.coe_bot]
  | succ n ih =>
    have hmem : ∀ k, (⋃ i ∈ Finset.range n, B i k) ∈ Ω := fun k ↦
      hΩ.biUnion_mem (Finset.range n) fun i _ ↦ hB i k
    have hc := isMuCauchy_finset_biUnion hΩ μ hB hBc n
    have hcongr := completionMk_congr hΩ μ
      (fun k ↦ hΩ.biUnion_mem (Finset.range (n + 1)) fun i _ ↦ hB i k)
      (isMuCauchy_finset_biUnion hΩ μ hB hBc (n + 1))
      (fun k ↦ hΩ.union_mem (hmem k) (hB n k))
      (hc.union hΩ hmem (hB n) (hBc n))
      fun k ↦ biUnion_range_succ (fun i ↦ B i k) n
    rw [hcongr, completionMk_sup hΩ μ hmem hc (hB n) (hBc n), ih, hE n,
      Finset.range_add_one, Finset.sup_insert, sup_comm]

/-! ### 1. Representative Map `completionToSet` and Well-Definedness -/

/-- Canonical choice of a `limsup` representative set `completionToSet hΩ μ E : Set X` for an
element `E : SetAlgebraCompletion hΩ μ`, built from a `μ`-Cauchy representative sequence and a
strictly increasing fast subsequence. -/
@[expose] noncomputable def completionToSet (hΩ : IsSetAlgebra Ω) (μ : AddContent ℝ≥0∞ Ω)
    [Fact (μ Set.univ ≠ ∞)] (E : SetAlgebraCompletion hΩ μ) : Set X :=
  let hrep := exists_rep_of_mem_completion hΩ μ E
  let B := Classical.choose hrep
  let hB := Classical.choose (Classical.choose_spec hrep)
  let hBc := Classical.choose (Classical.choose_spec (Classical.choose_spec hrep))
  let f := Classical.choose (exists_strictMono_tendsto_limsup hΩ μ hB hBc)
  Filter.limsup (fun k ↦ B (f k)) atTop

/-- Definitional unfolding of `Papers.«arxiv-0803.1749».completionToSet`. -/
theorem completionToSet_def (hΩ : IsSetAlgebra Ω) (μ : AddContent ℝ≥0∞ Ω)
    [Fact (μ Set.univ ≠ ∞)] (E : SetAlgebraCompletion hΩ μ) :
    completionToSet hΩ μ E =
      let hrep := exists_rep_of_mem_completion hΩ μ E
      let B := Classical.choose hrep
      let hB := Classical.choose (Classical.choose_spec hrep)
      let hBc := Classical.choose (Classical.choose_spec (Classical.choose_spec hrep))
      let f := Classical.choose (exists_strictMono_tendsto_limsup hΩ μ hB hBc)
      Filter.limsup (fun k ↦ B (f k)) atTop := rfl

/-- For every `E : SetAlgebraCompletion hΩ μ`, `completionToSet hΩ μ E` is a Cauchy limit-point
set in `IsCauchyLimitSet hΩ μ`. -/
theorem isCauchyLimitSet_completionToSet (hΩ : IsSetAlgebra Ω) (μ : AddContent ℝ≥0∞ Ω)
    [Fact (μ Set.univ ≠ ∞)] (E : SetAlgebraCompletion hΩ μ) :
    IsCauchyLimitSet hΩ μ (completionToSet hΩ μ E) := by
  let hrep := exists_rep_of_mem_completion hΩ μ E
  let B := Classical.choose hrep
  have hB : ∀ n, B n ∈ Ω := Classical.choose (Classical.choose_spec hrep)
  have hBc : IsMuCauchy μ B :=
    Classical.choose (Classical.choose_spec (Classical.choose_spec hrep))
  have hf := Classical.choose_spec (exists_strictMono_tendsto_limsup hΩ μ hB hBc)
  rw [completionToSet_def]
  exact isCauchyLimitSet_limsup hΩ μ hB hBc hf.2.2.1

/-- If two `μ`-Cauchy sequences in `Ω` represent the same element of `SetAlgebraCompletion hΩ μ`,
any `limsup` limits along subsequences satisfying outer-measure convergence are `SymmDiffNull`
equivalent. -/
theorem symmDiffNull_limsup_of_completionMk_eq (hΩ : IsSetAlgebra Ω) (μ : AddContent ℝ≥0∞ Ω)
    {A B : ℕ → Set X} {hA : ∀ n, A n ∈ Ω} {hAc : IsMuCauchy μ A}
    {hB : ∀ n, B n ∈ Ω} {hBc : IsMuCauchy μ B}
    (hmk : completionMk hΩ μ hA hAc = completionMk hΩ μ hB hBc) {f g : ℕ → ℕ}
    (htA : Tendsto (fun n ↦ caratheodoryOuterMeasure hΩ μ
      (A n ∆ Filter.limsup (fun k ↦ A (f k)) atTop)) atTop (𝓝 0))
    (htB : Tendsto (fun n ↦ caratheodoryOuterMeasure hΩ μ
      (B n ∆ Filter.limsup (fun k ↦ B (g k)) atTop)) atTop (𝓝 0)) :
    SymmDiffNull hΩ μ (Filter.limsup (fun k ↦ A (f k)) atTop)
      (Filter.limsup (fun k ↦ B (g k)) atTop) :=
  symmDiffNull_of_tendsto_of_completionMk_eq hΩ μ hA hAc hB hBc hmk htA htB

/-- For any representative `μ`-Cauchy sequence `B` of `E` and any index sequence `f` whose
`limsup` approximates `B` in `caratheodoryOuterMeasure`, `completionToSet hΩ μ E` is
`SymmDiffNull`-equivalent to `Filter.limsup (fun k ↦ B (f k)) atTop`. -/
theorem completionToSet_symmDiffNull_limsup (hΩ : IsSetAlgebra Ω) (μ : AddContent ℝ≥0∞ Ω)
    [Fact (μ Set.univ ≠ ∞)] {E : SetAlgebraCompletion hΩ μ} {B : ℕ → Set X}
    {hB : ∀ n, B n ∈ Ω} {hBc : IsMuCauchy μ B} (hE : completionMk hΩ μ hB hBc = E)
    {f : ℕ → ℕ}
    (ht : Tendsto (fun n ↦ caratheodoryOuterMeasure hΩ μ
      (B n ∆ Filter.limsup (fun k ↦ B (f k)) atTop)) atTop (𝓝 0)) :
    SymmDiffNull hΩ μ (completionToSet hΩ μ E) (Filter.limsup (fun k ↦ B (f k)) atTop) := by
  let hrep := exists_rep_of_mem_completion hΩ μ E
  let A := Classical.choose hrep
  have hA : ∀ n, A n ∈ Ω := Classical.choose (Classical.choose_spec hrep)
  have hAc : IsMuCauchy μ A :=
    Classical.choose (Classical.choose_spec (Classical.choose_spec hrep))
  have hAE : completionMk hΩ μ hA hAc = E :=
    Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hrep))
  have hg := Classical.choose_spec (exists_strictMono_tendsto_limsup hΩ μ hA hAc)
  rw [completionToSet_def]
  exact symmDiffNull_limsup_of_completionMk_eq hΩ μ (hAE.trans hE.symm) hg.2.2.1 ht

private lemma tendsto_symmDiff_completionToSet_of_completionMk_eq (hΩ : IsSetAlgebra Ω)
    (μ : AddContent ℝ≥0∞ Ω) [Fact (μ Set.univ ≠ ∞)] {E : SetAlgebraCompletion hΩ μ}
    {B : ℕ → Set X} {hB : ∀ n, B n ∈ Ω} {hBc : IsMuCauchy μ B}
    (hE : completionMk hΩ μ hB hBc = E) :
    Tendsto (fun n ↦ caratheodoryOuterMeasure hΩ μ (B n ∆ completionToSet hΩ μ E))
      atTop (𝓝 0) := by
  let hrep := exists_rep_of_mem_completion hΩ μ E
  let A := Classical.choose hrep
  have hA : ∀ n, A n ∈ Ω := Classical.choose (Classical.choose_spec hrep)
  have hAc : IsMuCauchy μ A :=
    Classical.choose (Classical.choose_spec (Classical.choose_spec hrep))
  have hAE : completionMk hΩ μ hA hAc = E :=
    Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hrep))
  have hg := Classical.choose_spec (exists_strictMono_tendsto_limsup hΩ μ hA hAc)
  have hBA : Tendsto (fun n ↦ caratheodoryOuterMeasure hΩ μ (B n ∆ A n)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ((completionMk_eq_iff hΩ μ hB hBc hA hAc).mp (hE.trans hAE.symm)) (fun _ ↦ zero_le)
      fun n ↦ caratheodoryOuterMeasure_le_of_mem hΩ μ (symmDiff_mem_algebra hΩ (hB n) (hA n))
  rw [completionToSet_def]
  exact tendsto_outerMeasure_symmDiff_triangle hBA hg.2.2.1

/-- Canonical map `completionToQuotient hΩ μ : SetAlgebraCompletion hΩ μ → CauchyLimitQuotient hΩ μ`
sending each completion element `E` to the equivalence class of `completionToSet hΩ μ E`. -/
@[expose] noncomputable def completionToQuotient (hΩ : IsSetAlgebra Ω) (μ : AddContent ℝ≥0∞ Ω)
    [Fact (μ Set.univ ≠ ∞)] : SetAlgebraCompletion hΩ μ → CauchyLimitQuotient hΩ μ :=
  fun E ↦ CauchyLimitQuotient.mk hΩ μ (completionToSet hΩ μ E)
    (isCauchyLimitSet_completionToSet hΩ μ E)

/-- Definitional unfolding of `Papers.«arxiv-0803.1749».completionToQuotient`. -/
theorem completionToQuotient_def (hΩ : IsSetAlgebra Ω) (μ : AddContent ℝ≥0∞ Ω)
    [Fact (μ Set.univ ≠ ∞)] (E : SetAlgebraCompletion hΩ μ) :
    completionToQuotient hΩ μ E = CauchyLimitQuotient.mk hΩ μ (completionToSet hΩ μ E)
      (isCauchyLimitSet_completionToSet hΩ μ E) := rfl

private theorem completionToQuotient_eq_mk_of_tendsto (hΩ : IsSetAlgebra Ω)
    (μ : AddContent ℝ≥0∞ Ω) [Fact (μ Set.univ ≠ ∞)] {E : SetAlgebraCompletion hΩ μ}
    {B : ℕ → Set X} {hB : ∀ n, B n ∈ Ω} {hBc : IsMuCauchy μ B}
    (hE : completionMk hΩ μ hB hBc = E) {S : Set X}
    (ht : Tendsto (fun n ↦ caratheodoryOuterMeasure hΩ μ (B n ∆ S)) atTop (𝓝 0)) :
    completionToQuotient hΩ μ E =
      CauchyLimitQuotient.mk hΩ μ S ((isCauchyLimitSet_iff hΩ μ S).mpr ⟨B, hB, hBc, ht⟩) := by
  rw [completionToQuotient_def, CauchyLimitQuotient.mk_eq_mk_iff, ← symmDiffNull_iff]
  exact symmDiffNull_of_tendsto_of_completionMk_eq hΩ μ hB hBc hB hBc rfl
    (tendsto_symmDiff_completionToSet_of_completionMk_eq hΩ μ hE) ht

/-- Evaluating `completionToQuotient` on `completionMk hΩ μ hB hBc` returns the equivalence class
of `Filter.limsup (fun k ↦ B (f k)) atTop` for any convergent subsequence `f`. -/
theorem completionToQuotient_completionMk (hΩ : IsSetAlgebra Ω) (μ : AddContent ℝ≥0∞ Ω)
    [Fact (μ Set.univ ≠ ∞)] {B : ℕ → Set X} (hB : ∀ n, B n ∈ Ω) (hBc : IsMuCauchy μ B)
    {f : ℕ → ℕ}
    (ht : Tendsto (fun n ↦ caratheodoryOuterMeasure hΩ μ
      (B n ∆ Filter.limsup (fun k ↦ B (f k)) atTop)) atTop (𝓝 0)) :
    completionToQuotient hΩ μ (completionMk hΩ μ hB hBc) =
      CauchyLimitQuotient.mk hΩ μ (Filter.limsup (fun k ↦ B (f k)) atTop)
        (isCauchyLimitSet_limsup hΩ μ hB hBc ht) := by
  rw [completionToQuotient_def, CauchyLimitQuotient.mk_eq_mk_iff, ← symmDiffNull_iff]
  exact completionToSet_symmDiffNull_limsup hΩ μ rfl ht

/-! ### 2. Isometry Between `SetAlgebraCompletion` and `CauchyLimitQuotient` -/

/-- `completionToQuotient hΩ μ` is surjective onto `CauchyLimitQuotient hΩ μ` when
`μ Set.univ ≠ ∞` (without requiring `μ.IsSigmaSubadditive`). -/
theorem surjective_completionToQuotient (hΩ : IsSetAlgebra Ω) (μ : AddContent ℝ≥0∞ Ω)
    [Fact (μ Set.univ ≠ ∞)] : Function.Surjective (completionToQuotient hΩ μ) := by
  intro q
  induction q using CauchyLimitQuotient.ind with | _ S hS =>
  obtain ⟨B, hB, hBc, ht⟩ := (isCauchyLimitSet_iff hΩ μ S).mp hS
  exact ⟨completionMk hΩ μ hB hBc, completionToQuotient_eq_mk_of_tendsto hΩ μ rfl ht⟩

/-- Under σ-subadditivity and `μ Set.univ ≠ ∞`, `completionToQuotient hΩ μ` preserves the
Fréchet–Nikodym metric. -/
theorem dist_completionToQuotient (hΩ : IsSetAlgebra Ω) (μ : AddContent ℝ≥0∞ Ω)
    (hσ : μ.IsSigmaSubadditive) [Fact (μ Set.univ ≠ ∞)]
    (E₁ E₂ : SetAlgebraCompletion hΩ μ) :
    dist (completionToQuotient hΩ μ E₁) (completionToQuotient hΩ μ E₂) = dist E₁ E₂ := by
  obtain ⟨A, hA, hAc, hmkA⟩ := exists_rep_of_mem_completion hΩ μ E₁
  obtain ⟨B, hB, hBc, hmkB⟩ := exists_rep_of_mem_completion hΩ μ E₂
  have htA := tendsto_symmDiff_completionToSet_of_completionMk_eq hΩ μ hmkA
  have htB := tendsto_symmDiff_completionToSet_of_completionMk_eq hΩ μ hmkB
  have hsum : Tendsto (fun n ↦ caratheodoryOuterMeasure hΩ μ (A n ∆ completionToSet hΩ μ E₁) +
      caratheodoryOuterMeasure hΩ μ (B n ∆ completionToSet hΩ μ E₂)) atTop (𝓝 0) := by
    simpa only [add_zero] using htA.add htB
  have ht_diff : Tendsto (fun n ↦ caratheodoryOuterMeasure hΩ μ
      ((A n ∆ B n) ∆ (completionToSet hΩ μ E₁ ∆ completionToSet hΩ μ E₂))) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
      (fun _ ↦ zero_le) fun n ↦
      (measure_mono symmDiff_symmDiff_symmDiff_subset).trans (measure_union_le _ _)
  have ht_meas := tendsto_measure_of_isCauchyLimitSet hΩ hσ Fact.out
    (fun n ↦ symmDiff_mem_algebra hΩ (hA n) (hB n)) ht_diff
  have ht_dist := dist_completionMk hΩ μ hA hAc hB hBc
  rw [hmkA, hmkB] at ht_dist
  rw [completionToQuotient_def, completionToQuotient_def, CauchyLimitQuotient.dist_mk_mk]
  exact tendsto_nhds_unique ht_meas ht_dist

/-- Under σ-subadditivity and `μ Set.univ ≠ ∞`, `completionToQuotient hΩ μ` is an isometry. -/
theorem isometry_completionToQuotient (hΩ : IsSetAlgebra Ω) (μ : AddContent ℝ≥0∞ Ω)
    (hσ : μ.IsSigmaSubadditive) [Fact (μ Set.univ ≠ ∞)] :
    Isometry (completionToQuotient hΩ μ) :=
  Isometry.of_dist_eq (dist_completionToQuotient hΩ μ hσ)

/-- Under σ-subadditivity and `μ Set.univ ≠ ∞`, `completionToQuotient hΩ μ` is injective. -/
theorem injective_completionToQuotient (hΩ : IsSetAlgebra Ω) (μ : AddContent ℝ≥0∞ Ω)
    (hσ : μ.IsSigmaSubadditive) [Fact (μ Set.univ ≠ ∞)] :
    Function.Injective (completionToQuotient hΩ μ) :=
  (isometry_completionToQuotient hΩ μ hσ).injective

/-- Under σ-subadditivity and `μ Set.univ ≠ ∞`, `completionToQuotient hΩ μ` is bijective. -/
theorem bijective_completionToQuotient (hΩ : IsSetAlgebra Ω) (μ : AddContent ℝ≥0∞ Ω)
    (hσ : μ.IsSigmaSubadditive) [Fact (μ Set.univ ≠ ∞)] :
    Function.Bijective (completionToQuotient hΩ μ) :=
  ⟨injective_completionToQuotient hΩ μ hσ, surjective_completionToQuotient hΩ μ⟩

/-- Isometric equivalence `SetAlgebraCompletion hΩ μ ≃ᵢ CauchyLimitQuotient hΩ μ` induced by
`completionToQuotient hΩ μ` under σ-subadditivity and `μ Set.univ ≠ ∞`. -/
@[expose]
noncomputable def completionIsometricCauchyLimit (hΩ : IsSetAlgebra Ω) (μ : AddContent ℝ≥0∞ Ω)
    (hσ : μ.IsSigmaSubadditive) [Fact (μ Set.univ ≠ ∞)] :
    SetAlgebraCompletion hΩ μ ≃ᵢ CauchyLimitQuotient hΩ μ where
  toEquiv := Equiv.ofBijective (completionToQuotient hΩ μ)
    (bijective_completionToQuotient hΩ μ hσ)
  isometry_toFun := isometry_completionToQuotient hΩ μ hσ

/-- Definitional unfolding of `Papers.«arxiv-0803.1749».completionIsometricCauchyLimit`. -/
theorem completionIsometricCauchyLimit_def (hΩ : IsSetAlgebra Ω) (μ : AddContent ℝ≥0∞ Ω)
    (hσ : μ.IsSigmaSubadditive) [Fact (μ Set.univ ≠ ∞)] :
    (completionIsometricCauchyLimit hΩ μ hσ :
      SetAlgebraCompletion hΩ μ → CauchyLimitQuotient hΩ μ) =
      completionToQuotient hΩ μ := rfl

/-- Applying `completionIsometricCauchyLimit` returns `completionToQuotient hΩ μ`. -/
@[simp, grind =] theorem completionIsometricCauchyLimit_apply (hΩ : IsSetAlgebra Ω)
    (μ : AddContent ℝ≥0∞ Ω) (hσ : μ.IsSigmaSubadditive) [Fact (μ Set.univ ≠ ∞)]
    (E : SetAlgebraCompletion hΩ μ) :
    completionIsometricCauchyLimit hΩ μ hσ E = completionToQuotient hΩ μ E := rfl

/-! ### 3. σ-Algebra Isomorphism and Diagonal Finite-Union Approximation -/

/-- A bijection `f : A → B` between Boolean algebras equipped with countable union operations
`uA : (ℕ → A) → A` and `uB : (ℕ → B) → B` is a σ-algebra isomorphism if it preserves binary
joins, binary meets, complements, and countable unions. -/
@[expose] def IsSigmaAlgebraIso {A B : Type*} [BooleanAlgebra A] [BooleanAlgebra B]
    (uA : (ℕ → A) → A) (uB : (ℕ → B) → B) (f : A → B) : Prop :=
  Function.Bijective f ∧ (∀ a₁ a₂, f (a₁ ⊔ a₂) = f a₁ ⊔ f a₂) ∧
    (∀ a₁ a₂, f (a₁ ⊓ a₂) = f a₁ ⊓ f a₂) ∧ (∀ a, f aᶜ = (f a)ᶜ) ∧
    (∀ seq : ℕ → A, f (uA seq) = uB (fun i ↦ f (seq i)))

/-- Definitional unfolding of `Papers.«arxiv-0803.1749».IsSigmaAlgebraIso`. -/
theorem isSigmaAlgebraIso_def {A B : Type*} [BooleanAlgebra A] [BooleanAlgebra B]
    (uA : (ℕ → A) → A) (uB : (ℕ → B) → B) (f : A → B) :
    IsSigmaAlgebraIso uA uB f =
      (Function.Bijective f ∧ (∀ a₁ a₂, f (a₁ ⊔ a₂) = f a₁ ⊔ f a₂) ∧
        (∀ a₁ a₂, f (a₁ ⊓ a₂) = f a₁ ⊓ f a₂) ∧ (∀ a, f aᶜ = (f a)ᶜ) ∧
        (∀ seq : ℕ → A, f (uA seq) = uB (fun i ↦ f (seq i)))) := rfl

/-- Defining characterization of `Papers.«arxiv-0803.1749».IsSigmaAlgebraIso`. -/
@[grind =] theorem isSigmaAlgebraIso_iff {A B : Type*} [BooleanAlgebra A] [BooleanAlgebra B]
    (uA : (ℕ → A) → A) (uB : (ℕ → B) → B) (f : A → B) :
    IsSigmaAlgebraIso uA uB f ↔
      Function.Bijective f ∧ (∀ a₁ a₂, f (a₁ ⊔ a₂) = f a₁ ⊔ f a₂) ∧
        (∀ a₁ a₂, f (a₁ ⊓ a₂) = f a₁ ⊓ f a₂) ∧ (∀ a, f aᶜ = (f a)ᶜ) ∧
        (∀ seq : ℕ → A, f (uA seq) = uB (fun i ↦ f (seq i))) := Iff.rfl

private lemma isSigmaAlgebraIso_comp {A B C : Type*} [BooleanAlgebra A] [BooleanAlgebra B]
    [BooleanAlgebra C] {uA : (ℕ → A) → A} {uB : (ℕ → B) → B} {uC : (ℕ → C) → C}
    {f : A → B} {g : B → C}
    (hf : IsSigmaAlgebraIso uA uB f) (hg : IsSigmaAlgebraIso uB uC g) :
    IsSigmaAlgebraIso uA uC (g ∘ f) := by
  rw [isSigmaAlgebraIso_iff] at hf hg ⊢
  refine ⟨hg.1.comp hf.1, fun a₁ a₂ ↦ ?_, fun a₁ a₂ ↦ ?_, fun a ↦ ?_, fun seq ↦ ?_⟩
  · simp only [Function.comp_apply, hf.2.1, hg.2.1]
  · simp only [Function.comp_apply, hf.2.2.1, hg.2.2.1]
  · simp only [Function.comp_apply, hf.2.2.2.1, hg.2.2.2.1]
  · simp only [Function.comp_apply, hf.2.2.2.2, hg.2.2.2.2]

/-- Given sequences `B i` in `Ω` converging in `caratheodoryOuterMeasure` to Cauchy limit-point
sets `S i`, for every `L : ℕ` there exist `N, K ≥ L` such that `⋃ i ∈ Finset.range N, B i K ∈ Ω`,
the monotone tail residual `(⋃ i, S i) \ (⋃ i ∈ Finset.range N, S i)` and the finite-union
approximation error `(⋃ i ∈ Finset.range N, S i) ∆ (⋃ i ∈ Finset.range N, B i K)` have sum
`< (L + 1)⁻¹`, and hence `(⋃ i, S i) ∆ (⋃ i ∈ Finset.range N, B i K)` has outer measure
`< (L + 1)⁻¹`. -/
theorem exists_finUnion_approx_of_tendsto (hΩ : IsSetAlgebra Ω) (μ : AddContent ℝ≥0∞ Ω)
    (hσ : μ.IsSigmaSubadditive) [Fact (μ Set.univ ≠ ∞)] {B : ℕ → ℕ → Set X}
    (hB : ∀ i n, B i n ∈ Ω) {S : ℕ → Set X} (hS : ∀ i, IsCauchyLimitSet hΩ μ (S i))
    (ht : ∀ i, Tendsto (fun n ↦ caratheodoryOuterMeasure hΩ μ (B i n ∆ S i)) atTop (𝓝 0))
    (L : ℕ) :
    ∃ N K : ℕ, L ≤ N ∧ L ≤ K ∧ (⋃ i ∈ Finset.range N, B i K) ∈ Ω ∧
      caratheodoryOuterMeasure hΩ μ ((⋃ i, S i) \ (⋃ i ∈ Finset.range N, S i)) +
        caratheodoryOuterMeasure hΩ μ
          ((⋃ i ∈ Finset.range N, S i) ∆ (⋃ i ∈ Finset.range N, B i K)) <
          ((L + 1 : ℕ) : ℝ≥0∞)⁻¹ ∧
      caratheodoryOuterMeasure hΩ μ ((⋃ i, S i) ∆ (⋃ i ∈ Finset.range N, B i K)) <
        ((L + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
  let ε : ℝ≥0∞ := ((L + 1 : ℕ) : ℝ≥0∞)⁻¹
  have hε_pos : 0 < ε := ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _)
  have hhalf_pos : 0 < ε / 2 := ENNReal.half_pos hε_pos.ne'
  have ht_tail := tendsto_caratheodory_sdiff_finset_iUnion hΩ μ hσ hS
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (ht_tail (Iio_mem_nhds hhalf_pos))
  let N := max L N₀
  have hN_bound : caratheodoryOuterMeasure hΩ μ
      ((⋃ i, S i) \ (⋃ i ∈ Finset.range N, S i)) < ε / 2 :=
    hN₀ N (le_max_right L N₀)
  have ht_fin := tendsto_caratheodory_biUnion_symmDiff ht N
  obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp (ht_fin (Iio_mem_nhds hhalf_pos))
  let K := max L K₀
  have hK_bound : caratheodoryOuterMeasure hΩ μ
      ((⋃ i ∈ Finset.range N, S i) ∆ (⋃ i ∈ Finset.range N, B i K)) < ε / 2 :=
    hK₀ K (le_max_right L K₀)
  have hadd : caratheodoryOuterMeasure hΩ μ ((⋃ i, S i) \ (⋃ i ∈ Finset.range N, S i)) +
      caratheodoryOuterMeasure hΩ μ
        ((⋃ i ∈ Finset.range N, S i) ∆ (⋃ i ∈ Finset.range N, B i K)) < ε := by
    simpa only [ENNReal.add_halves] using ENNReal.add_lt_add hN_bound hK_bound
  have hmem : (⋃ i ∈ Finset.range N, B i K) ∈ Ω :=
    hΩ.biUnion_mem (Finset.range N) fun i _ ↦ hB i K
  refine ⟨N, K, le_max_left L N₀, le_max_left L K₀, hmem, hadd, lt_of_le_of_lt ?_ hadd⟩
  have hsub_sdiff : (⋃ i, S i) ∆ (⋃ i ∈ Finset.range N, S i) =
      (⋃ i, S i) \ (⋃ i ∈ Finset.range N, S i) :=
    symmDiff_of_ge (iUnion₂_subset fun i _ ↦ subset_iUnion S i)
  calc caratheodoryOuterMeasure hΩ μ ((⋃ i, S i) ∆ (⋃ i ∈ Finset.range N, B i K))
      ≤ caratheodoryOuterMeasure hΩ μ
          (((⋃ i, S i) ∆ (⋃ i ∈ Finset.range N, S i)) ∪
            ((⋃ i ∈ Finset.range N, S i) ∆ (⋃ i ∈ Finset.range N, B i K))) :=
        measure_mono (symmDiff_triangle _ _ _)
    _ ≤ caratheodoryOuterMeasure hΩ μ ((⋃ i, S i) \ (⋃ i ∈ Finset.range N, S i)) +
          caratheodoryOuterMeasure hΩ μ
            ((⋃ i ∈ Finset.range N, S i) ∆ (⋃ i ∈ Finset.range N, B i K)) := by
        rw [← hsub_sdiff]; exact measure_union_le _ _

/-- Any diagonal finite-union sequence `L ↦ ⋃ i ∈ Finset.range (N L), B i (K L)` in `Ω` that
converges in `caratheodoryOuterMeasure` to `⋃ i, S i` is `μ`-Cauchy under `μ.IsSigmaSubadditive`.
-/
theorem isMuCauchy_finUnion_approx (hΩ : IsSetAlgebra Ω) (μ : AddContent ℝ≥0∞ Ω)
    (hσ : μ.IsSigmaSubadditive) {B : ℕ → ℕ → Set X} (hB : ∀ i n, B i n ∈ Ω)
    (S : ℕ → Set X) (N K : ℕ → ℕ)
    (hY : Tendsto (fun L ↦ caratheodoryOuterMeasure hΩ μ
      ((⋃ i, S i) ∆ (⋃ i ∈ Finset.range (N L), B i (K L)))) atTop (𝓝 0)) :
    IsMuCauchy μ (fun L ↦ ⋃ i ∈ Finset.range (N L), B i (K L)) := by
  let Y : ℕ → Set X := fun L ↦ ⋃ i ∈ Finset.range (N L), B i (K L)
  have hYm : ∀ L, Y L ∈ Ω := fun L ↦ hΩ.biUnion_mem (Finset.range (N L)) fun i _ ↦ hB i (K L)
  rw [isMuCauchy_iff]
  have hsum : Tendsto (fun p : ℕ × ℕ ↦
      caratheodoryOuterMeasure hΩ μ ((⋃ i, S i) ∆ Y p.1) +
        caratheodoryOuterMeasure hΩ μ ((⋃ i, S i) ∆ Y p.2)) atTop (𝓝 0) := by
    rw [← prod_atTop_atTop_eq]
    simpa only [Function.comp_def, add_zero] using
      (hY.comp tendsto_fst).add (hY.comp tendsto_snd)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ ↦ zero_le) fun p ↦ ?_
  rw [← caratheodoryOuterMeasure_eq hΩ hσ (symmDiff_mem_algebra hΩ (hYm p.1) (hYm p.2))]
  refine (measure_mono (symmDiff_triangle (Y p.1) (⋃ i, S i) (Y p.2))).trans ?_
  rw [symmDiff_comm (Y p.1) (⋃ i, S i)]
  exact measure_union_le _ _

/-- Any `μ`-Cauchy diagonal finite-union sequence `Y L = ⋃ i ∈ Finset.range (N L), B i (K L)`
converging in `caratheodoryOuterMeasure` to `⋃ i, S i` represents `completionSigmaUnion E` in
`SetAlgebraCompletion hΩ μ`. -/
theorem completionMk_finUnion_approx_eq_sigmaUnion (hΩ : IsSetAlgebra Ω) (μ : AddContent ℝ≥0∞ Ω)
    (hσ : μ.IsSigmaSubadditive) [Fact (μ Set.univ ≠ ∞)]
    (E : ℕ → SetAlgebraCompletion hΩ μ) {B : ℕ → ℕ → Set X}
    (hB : ∀ i n, B i n ∈ Ω) (hBc : ∀ i, IsMuCauchy μ (B i))
    (hE : ∀ i, completionMk hΩ μ (hB i) (hBc i) = E i)
    {S : ℕ → Set X}
    (ht : ∀ i, Tendsto (fun n ↦ caratheodoryOuterMeasure hΩ μ (B i n ∆ S i)) atTop (𝓝 0))
    (N K : ℕ → ℕ)
    (hY_tend : Tendsto (fun L ↦ caratheodoryOuterMeasure hΩ μ
      ((⋃ i, S i) ∆ (⋃ i ∈ Finset.range (N L), B i (K L)))) atTop (𝓝 0))
    (hY : ∀ L, (⋃ i ∈ Finset.range (N L), B i (K L)) ∈ Ω)
    (hYc : IsMuCauchy μ (fun L ↦ ⋃ i ∈ Finset.range (N L), B i (K L))) :
    completionMk hΩ μ hY hYc = completionSigmaUnion E := by
  let Y : ℕ → Set X := fun L ↦ ⋃ i ∈ Finset.range (N L), B i (K L)
  let U : Set X := ⋃ i, S i
  let E_Y : SetAlgebraCompletion hΩ μ := completionMk hΩ μ hY hYc
  have hS : ∀ i, IsCauchyLimitSet hΩ μ (S i) := fun i ↦ ⟨B i, hB i, hBc i, ht i⟩
  have hE_le : ∀ i, E i ≤ E_Y := by
    intro i
    have hsub_sdiff : ∀ k, B i k \ Y k ⊆ (B i k ∆ S i) ∪ (U ∆ Y k) := fun k x hx ↦ by
      simp only [Set.mem_sdiff, mem_union, mem_symmDiff] at hx ⊢
      by_cases hxS : x ∈ S i
      · exact Or.inr (Or.inl ⟨mem_iUnion.mpr ⟨i, hxS⟩, hx.2⟩)
      · exact Or.inl (Or.inl ⟨hx.1, hxS⟩)
    have ht_zero : Tendsto (fun k ↦ (μ (B i k \ Y k)).toReal) atTop (𝓝 0) := by
      have ht_enn : Tendsto (fun k ↦ μ (B i k \ Y k)) atTop (𝓝 0) := by
        have hsum : Tendsto (fun k ↦ caratheodoryOuterMeasure hΩ μ (B i k ∆ S i) +
            caratheodoryOuterMeasure hΩ μ (U ∆ Y k)) atTop (𝓝 0) := by
          simpa only [add_zero] using (ht i).add hY_tend
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
          (fun _ ↦ zero_le) fun k ↦ ?_
        rw [← caratheodoryOuterMeasure_eq hΩ hσ (hΩ.sdiff_mem (hB i k) (hY k))]
        exact (measure_mono (hsub_sdiff k)).trans (measure_union_le _ _)
      simpa only [Function.comp_def, ENNReal.toReal_zero] using
        (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht_enn
    have ht_meas := tendsto_completionMeasure_completionMk hΩ μ
      (fun k ↦ hΩ.sdiff_mem (hB i k) (hY k)) ((hBc i).sdiff hΩ (hB i) hY hYc)
    rw [completionMk_sdiff hΩ μ (hB i) (hBc i) hY hYc, hE i] at ht_meas
    exact sdiff_eq_bot_iff.mp
      (completionMeasure_eq_zero_iff.mp (tendsto_nhds_unique ht_meas ht_zero))
  refine eq_completionSigmaUnion_of_spec E E_Y ⟨fun n ↦ Finset.sup_le fun i _ ↦ hE_le i, ?_⟩
  have hres_le : ∀ n, completionMeasure (E_Y \ (Finset.range n).sup E) ≤
      (caratheodoryOuterMeasure hΩ μ (U \ (⋃ i ∈ Finset.range n, S i))).toReal := by
    intro n
    let T_n : Set X := ⋃ i ∈ Finset.range n, S i
    let U_n : ℕ → Set X := fun k ↦ ⋃ i ∈ Finset.range n, B i k
    have hU_n_mem : ∀ k, U_n k ∈ Ω := fun k ↦ hΩ.biUnion_mem (Finset.range n) fun i _ ↦ hB i k
    have hU_nc : IsMuCauchy μ U_n := isMuCauchy_finset_biUnion hΩ μ hB hBc n
    have hU_n_tend : Tendsto (fun k ↦ caratheodoryOuterMeasure hΩ μ (T_n ∆ U_n k)) atTop (𝓝 0) :=
      tendsto_caratheodory_biUnion_symmDiff ht n
    have ht_lhs := tendsto_completionMeasure_completionMk hΩ μ
      (fun k ↦ hΩ.sdiff_mem (hY k) (hU_n_mem k)) (hYc.sdiff hΩ hY hU_n_mem hU_nc)
    rw [completionMk_sdiff hΩ μ hY hYc hU_n_mem hU_nc,
      completionMk_finset_biUnion hΩ μ E hB hBc hE n] at ht_lhs
    have ht_rhs_0 : Tendsto (fun k ↦
        (caratheodoryOuterMeasure hΩ μ (U ∆ Y k)).toReal +
          (caratheodoryOuterMeasure hΩ μ (U \ T_n)).toReal +
          (caratheodoryOuterMeasure hΩ μ (T_n ∆ U_n k)).toReal)
        atTop (𝓝 ((caratheodoryOuterMeasure hΩ μ (U \ T_n)).toReal)) := by
      have h1 : Tendsto (fun k ↦ (caratheodoryOuterMeasure hΩ μ (U ∆ Y k)).toReal)
          atTop (𝓝 0) := by
        simpa only [Function.comp_def, ENNReal.toReal_zero] using
          (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hY_tend
      have h2 : Tendsto (fun k ↦ (caratheodoryOuterMeasure hΩ μ (T_n ∆ U_n k)).toReal)
          atTop (𝓝 0) := by
        simpa only [Function.comp_def, ENNReal.toReal_zero] using
          (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hU_n_tend
      simpa only [zero_add, add_zero] using (h1.add tendsto_const_nhds).add h2
    refine le_of_tendsto_of_tendsto ht_lhs ht_rhs_0 (Eventually.of_forall fun k ↦ ?_)
    have hsub : Y k \ U_n k ⊆ (U ∆ Y k) ∪ (U \ T_n) ∪ (T_n ∆ U_n k) := fun x hx ↦ by
      simp only [Set.mem_sdiff, mem_union, mem_symmDiff] at hx ⊢
      tauto
    have hbound_enn : μ (Y k \ U_n k) ≤
        caratheodoryOuterMeasure hΩ μ (U ∆ Y k) +
          caratheodoryOuterMeasure hΩ μ (U \ T_n) +
          caratheodoryOuterMeasure hΩ μ (T_n ∆ U_n k) := by
      rw [← caratheodoryOuterMeasure_eq hΩ hσ (hΩ.sdiff_mem (hY k) (hU_n_mem k))]
      exact (measure_mono hsub).trans ((measure_union_le _ _).trans
        (add_le_add (measure_union_le _ _) le_rfl))
    have hμ : μ Set.univ ≠ ∞ := Fact.out
    have hne1 := caratheodoryOuterMeasure_ne_top hΩ hμ (U ∆ Y k)
    have hne2 := caratheodoryOuterMeasure_ne_top hΩ hμ (U \ T_n)
    have hne3 := caratheodoryOuterMeasure_ne_top hΩ hμ (T_n ∆ U_n k)
    have hfin12 : caratheodoryOuterMeasure hΩ μ (U ∆ Y k) +
        caratheodoryOuterMeasure hΩ μ (U \ T_n) ≠ ∞ := ENNReal.add_ne_top.mpr ⟨hne1, hne2⟩
    have hfin123 : caratheodoryOuterMeasure hΩ μ (U ∆ Y k) +
        caratheodoryOuterMeasure hΩ μ (U \ T_n) +
        caratheodoryOuterMeasure hΩ μ (T_n ∆ U_n k) ≠ ∞ :=
      ENNReal.add_ne_top.mpr ⟨hfin12, hne3⟩
    calc (μ (Y k \ U_n k)).toReal
        ≤ (caratheodoryOuterMeasure hΩ μ (U ∆ Y k) +
            caratheodoryOuterMeasure hΩ μ (U \ T_n) +
            caratheodoryOuterMeasure hΩ μ (T_n ∆ U_n k)).toReal :=
          ENNReal.toReal_mono hfin123 hbound_enn
      _ = (caratheodoryOuterMeasure hΩ μ (U ∆ Y k)).toReal +
            (caratheodoryOuterMeasure hΩ μ (U \ T_n)).toReal +
            (caratheodoryOuterMeasure hΩ μ (T_n ∆ U_n k)).toReal := by
          rw [ENNReal.toReal_add hfin12 hne3, ENNReal.toReal_add hne1 hne2]
  have ht_res_enn := tendsto_caratheodory_sdiff_finset_iUnion hΩ μ hσ hS
  have ht_res_real : Tendsto (fun n ↦
      (caratheodoryOuterMeasure hΩ μ (U \ (⋃ i ∈ Finset.range n, S i))).toReal)
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht_res_enn
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht_res_real
    (fun n ↦ completionMeasure_nonneg _) hres_le

/-! ### 4. σ-Algebra Isomorphism Between `SetAlgebraCompletion` and `CauchyLimitQuotient` -/

/-- `completionToQuotient hΩ μ` preserves binary joins. -/
theorem completionToQuotient_sup (hΩ : IsSetAlgebra Ω) (μ : AddContent ℝ≥0∞ Ω)
    [Fact (μ Set.univ ≠ ∞)] (E₁ E₂ : SetAlgebraCompletion hΩ μ) :
    completionToQuotient hΩ μ (E₁ ⊔ E₂) =
      completionToQuotient hΩ μ E₁ ⊔ completionToQuotient hΩ μ E₂ := by
  obtain ⟨A, hA, hAc, hmkA⟩ := exists_rep_of_mem_completion hΩ μ E₁
  obtain ⟨B, hB, hBc, hmkB⟩ := exists_rep_of_mem_completion hΩ μ E₂
  have htA := tendsto_symmDiff_completionToSet_of_completionMk_eq hΩ μ hmkA
  have htB := tendsto_symmDiff_completionToSet_of_completionMk_eq hΩ μ hmkB
  have hsum : Tendsto (fun n ↦ caratheodoryOuterMeasure hΩ μ (A n ∆ completionToSet hΩ μ E₁) +
      caratheodoryOuterMeasure hΩ μ (B n ∆ completionToSet hΩ μ E₂)) atTop (𝓝 0) := by
    simpa only [add_zero] using htA.add htB
  have ht_sup : Tendsto (fun n ↦ caratheodoryOuterMeasure hΩ μ
      ((A n ∪ B n) ∆ (completionToSet hΩ μ E₁ ∪ completionToSet hΩ μ E₂)))
      atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ ↦ zero_le)
      fun n ↦ (measure_mono (Set.union_symmDiff_union_subset)).trans (measure_union_le _ _)
  have hmk_sup : completionMk hΩ μ (fun n ↦ hΩ.union_mem (hA n) (hB n))
      (hAc.union hΩ hA hB hBc) = E₁ ⊔ E₂ := by
    rw [completionMk_sup hΩ μ hA hAc hB hBc, hmkA, hmkB]
  rw [completionToQuotient_eq_mk_of_tendsto hΩ μ hmk_sup ht_sup,
    completionToQuotient_def, completionToQuotient_def, ← CauchyLimitQuotient.mk_union]

/-- `completionToQuotient hΩ μ` preserves Boolean complements. -/
theorem completionToQuotient_compl (hΩ : IsSetAlgebra Ω) (μ : AddContent ℝ≥0∞ Ω)
    [Fact (μ Set.univ ≠ ∞)] (E : SetAlgebraCompletion hΩ μ) :
    completionToQuotient hΩ μ Eᶜ = (completionToQuotient hΩ μ E)ᶜ := by
  obtain ⟨B, hB, hBc, hmkB⟩ := exists_rep_of_mem_completion hΩ μ E
  have htB := tendsto_symmDiff_completionToSet_of_completionMk_eq hΩ μ hmkB
  have ht_compl : Tendsto (fun n ↦ caratheodoryOuterMeasure hΩ μ
      ((B n)ᶜ ∆ (completionToSet hΩ μ E)ᶜ)) atTop (𝓝 0) := by
    simpa only [compl_symmDiff_compl] using htB
  have hmk_compl : completionMk hΩ μ (fun n ↦ hΩ.compl_mem (hB n)) hBc.compl = Eᶜ := by
    rw [completionMk_compl hΩ μ hB hBc, hmkB]
  rw [completionToQuotient_eq_mk_of_tendsto hΩ μ hmk_compl ht_compl,
    completionToQuotient_def, ← CauchyLimitQuotient.mk_compl]

/-- `completionToQuotient hΩ μ` preserves binary meets. -/
theorem completionToQuotient_inf (hΩ : IsSetAlgebra Ω) (μ : AddContent ℝ≥0∞ Ω)
    [Fact (μ Set.univ ≠ ∞)] (E₁ E₂ : SetAlgebraCompletion hΩ μ) :
    completionToQuotient hΩ μ (E₁ ⊓ E₂) =
      completionToQuotient hΩ μ E₁ ⊓ completionToQuotient hΩ μ E₂ := by
  have heq : E₁ ⊓ E₂ = (E₁ᶜ ⊔ E₂ᶜ)ᶜ := by simp
  rw [heq, completionToQuotient_compl, completionToQuotient_sup,
    completionToQuotient_compl, completionToQuotient_compl, compl_sup, compl_compl, compl_compl]

/-- Under σ-subadditivity and `μ Set.univ ≠ ∞`, `completionToQuotient hΩ μ` preserves countable
unions, sending `completionSigmaUnion` to `cauchyLimitSigmaUnion hΩ μ hσ`. -/
theorem completionToQuotient_sigmaUnion (hΩ : IsSetAlgebra Ω) (μ : AddContent ℝ≥0∞ Ω)
    (hσ : μ.IsSigmaSubadditive) [Fact (μ Set.univ ≠ ∞)]
    (seq : ℕ → SetAlgebraCompletion hΩ μ) :
    completionToQuotient hΩ μ (completionSigmaUnion seq) =
      cauchyLimitSigmaUnion hΩ μ hσ (fun i ↦ completionToQuotient hΩ μ (seq i)) := by
  let S : ℕ → Set X := fun i ↦ completionToSet hΩ μ (seq i)
  have hS : ∀ i, IsCauchyLimitSet hΩ μ (S i) :=
    fun i ↦ isCauchyLimitSet_completionToSet hΩ μ (seq i)
  have hrep : ∀ i, ∃ B : ℕ → Set X, ∃ hB : ∀ n, B n ∈ Ω, ∃ hBc : IsMuCauchy μ B,
      completionMk hΩ μ hB hBc = seq i := fun i ↦ exists_rep_of_mem_completion hΩ μ (seq i)
  let B : ℕ → ℕ → Set X := fun i ↦ Classical.choose (hrep i)
  have hB : ∀ i n, B i n ∈ Ω := fun i ↦ Classical.choose (Classical.choose_spec (hrep i))
  have hBc : ∀ i, IsMuCauchy μ (B i) :=
    fun i ↦ Classical.choose (Classical.choose_spec (Classical.choose_spec (hrep i)))
  have hE : ∀ i, completionMk hΩ μ (hB i) (hBc i) = seq i :=
    fun i ↦ Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hrep i)))
  have ht : ∀ i, Tendsto (fun n ↦ caratheodoryOuterMeasure hΩ μ (B i n ∆ S i)) atTop (𝓝 0) :=
    fun i ↦ tendsto_symmDiff_completionToSet_of_completionMk_eq hΩ μ (hE i)
  have happrox : ∀ L : ℕ, ∃ N K : ℕ, L ≤ N ∧ L ≤ K ∧ (⋃ i ∈ Finset.range N, B i K) ∈ Ω ∧
      caratheodoryOuterMeasure hΩ μ ((⋃ i, S i) \ (⋃ i ∈ Finset.range N, S i)) +
        caratheodoryOuterMeasure hΩ μ
          ((⋃ i ∈ Finset.range N, S i) ∆ (⋃ i ∈ Finset.range N, B i K)) <
          ((L + 1 : ℕ) : ℝ≥0∞)⁻¹ ∧
      caratheodoryOuterMeasure hΩ μ ((⋃ i, S i) ∆ (⋃ i ∈ Finset.range N, B i K)) <
        ((L + 1 : ℕ) : ℝ≥0∞)⁻¹ :=
    fun L ↦ exists_finUnion_approx_of_tendsto hΩ μ hσ hB hS ht L
  let N : ℕ → ℕ := fun L ↦ Classical.choose (happrox L)
  let K : ℕ → ℕ := fun L ↦ Classical.choose (Classical.choose_spec (happrox L))
  have hY : ∀ L, (⋃ i ∈ Finset.range (N L), B i (K L)) ∈ Ω :=
    fun L ↦ (Classical.choose_spec (Classical.choose_spec (happrox L))).2.2.1
  have hNK : ∀ L, caratheodoryOuterMeasure hΩ μ
      ((⋃ i, S i) ∆ (⋃ i ∈ Finset.range (N L), B i (K L))) < ((L + 1 : ℕ) : ℝ≥0∞)⁻¹ :=
    fun L ↦ (Classical.choose_spec (Classical.choose_spec (happrox L))).2.2.2.2
  have ht_inv : Tendsto (fun L : ℕ ↦ ((L + 1 : ℕ) : ℝ≥0∞)⁻¹) atTop (𝓝 0) :=
    ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
  have hY_tend : Tendsto (fun L ↦ caratheodoryOuterMeasure hΩ μ
      ((⋃ i, S i) ∆ (⋃ i ∈ Finset.range (N L), B i (K L)))) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht_inv (fun _ ↦ zero_le)
      fun L ↦ (hNK L).le
  have hYc := isMuCauchy_finUnion_approx hΩ μ hσ hB S N K hY_tend
  have hmk_eq := completionMk_finUnion_approx_eq_sigmaUnion hΩ μ hσ seq hB hBc hE ht N K hY_tend
    hY hYc
  have hS_union : Tendsto (fun L ↦ caratheodoryOuterMeasure hΩ μ
      ((⋃ i ∈ Finset.range (N L), B i (K L)) ∆ (⋃ i, S i))) atTop (𝓝 0) := by
    simpa only [symmDiff_comm] using hY_tend
  rw [completionToQuotient_eq_mk_of_tendsto hΩ μ hmk_eq hS_union]
  have hfun : (fun i ↦ completionToQuotient hΩ μ (seq i)) =
      fun i ↦ CauchyLimitQuotient.mk hΩ μ (S i) (hS i) := by
    ext i; rfl
  rw [hfun, cauchyLimitSigmaUnion_mk]

/-- Under σ-subadditivity and `μ Set.univ ≠ ∞`, `completionToQuotient hΩ μ` is a σ-algebra
isomorphism between `(SetAlgebraCompletion hΩ μ, completionSigmaUnion)` and
`(CauchyLimitQuotient hΩ μ, cauchyLimitSigmaUnion hΩ μ hσ)`. -/
theorem isSigmaAlgebraIso_completionToQuotient (hΩ : IsSetAlgebra Ω) (μ : AddContent ℝ≥0∞ Ω)
    (hσ : μ.IsSigmaSubadditive) [Fact (μ Set.univ ≠ ∞)] :
    IsSigmaAlgebraIso completionSigmaUnion (cauchyLimitSigmaUnion hΩ μ hσ)
      (completionToQuotient hΩ μ) :=
  ⟨bijective_completionToQuotient hΩ μ hσ,
    completionToQuotient_sup hΩ μ,
    completionToQuotient_inf hΩ μ,
    completionToQuotient_compl hΩ μ,
    completionToQuotient_sigmaUnion hΩ μ hσ⟩

/-- Boolean order isomorphism `SetAlgebraCompletion hΩ μ ≃o CauchyLimitQuotient hΩ μ` induced by
`completionToQuotient hΩ μ` under σ-subadditivity and `μ Set.univ ≠ ∞`. -/
@[expose]
noncomputable def completionOrderIsoCauchyLimit (hΩ : IsSetAlgebra Ω) (μ : AddContent ℝ≥0∞ Ω)
    (hσ : μ.IsSigmaSubadditive) [Fact (μ Set.univ ≠ ∞)] :
    SetAlgebraCompletion hΩ μ ≃o CauchyLimitQuotient hΩ μ where
  toEquiv := Equiv.ofBijective (completionToQuotient hΩ μ)
    (bijective_completionToQuotient hΩ μ hσ)
  map_rel_iff' {E₁ E₂} := by
    change completionToQuotient hΩ μ E₁ ≤ completionToQuotient hΩ μ E₂ ↔ E₁ ≤ E₂
    rw [← sup_eq_right, ← completionToQuotient_sup hΩ μ,
      (injective_completionToQuotient hΩ μ hσ).eq_iff, sup_eq_right]

/-- Definitional unfolding of `Papers.«arxiv-0803.1749».completionOrderIsoCauchyLimit`. -/
theorem completionOrderIsoCauchyLimit_def (hΩ : IsSetAlgebra Ω) (μ : AddContent ℝ≥0∞ Ω)
    (hσ : μ.IsSigmaSubadditive) [Fact (μ Set.univ ≠ ∞)] :
    (completionOrderIsoCauchyLimit hΩ μ hσ :
      SetAlgebraCompletion hΩ μ → CauchyLimitQuotient hΩ μ) =
      completionToQuotient hΩ μ := rfl

/-- Applying `completionOrderIsoCauchyLimit` returns `completionToQuotient hΩ μ`. -/
@[simp, grind =] theorem completionOrderIsoCauchyLimit_apply (hΩ : IsSetAlgebra Ω)
    (μ : AddContent ℝ≥0∞ Ω) (hσ : μ.IsSigmaSubadditive) [Fact (μ Set.univ ≠ ∞)]
    (E : SetAlgebraCompletion hΩ μ) :
    completionOrderIsoCauchyLimit hΩ μ hσ E = completionToQuotient hΩ μ E := rfl

/-! ### 5. Isomorphism and Isometry with the Carathéodory Extension Measure Algebra -/

/-- Canonical Boolean order isomorphism between `SetAlgebraCompletion hΩ μ` and
`MeasureAlgebra (caratheodoryExtensionMeasure hΩ μ hσ)` under σ-subadditivity and
`μ Set.univ ≠ ∞`. -/
@[expose] noncomputable def completionOrderIsoMeasureAlgebra
    (hΩ : IsSetAlgebra Ω) (μ : AddContent ℝ≥0∞ Ω) (hσ : μ.IsSigmaSubadditive)
    [Fact (μ Set.univ ≠ ∞)] :
    SetAlgebraCompletion hΩ μ ≃o
      @MeasureAlgebra X (caratheodoryOuterMeasure hΩ μ).caratheodory
        (caratheodoryExtensionMeasure hΩ μ hσ) :=
  (completionOrderIsoCauchyLimit hΩ μ hσ).trans
    (cauchyLimitQuotientOrderIsoMeasureAlgebra hΩ μ hσ)

/-- Definitional unfolding of
`Papers.«arxiv-0803.1749».completionOrderIsoMeasureAlgebra`. -/
theorem completionOrderIsoMeasureAlgebra_def
    (hΩ : IsSetAlgebra Ω) (μ : AddContent ℝ≥0∞ Ω) (hσ : μ.IsSigmaSubadditive)
    [Fact (μ Set.univ ≠ ∞)] :
    (completionOrderIsoMeasureAlgebra hΩ μ hσ :
      SetAlgebraCompletion hΩ μ →
        @MeasureAlgebra X (caratheodoryOuterMeasure hΩ μ).caratheodory
          (caratheodoryExtensionMeasure hΩ μ hσ)) =
      cauchyLimitQuotientOrderIsoMeasureAlgebra hΩ μ hσ ∘ completionToQuotient hΩ μ := rfl

/-- Evaluating `completionOrderIsoMeasureAlgebra` on `E` applies
`cauchyLimitQuotientOrderIsoMeasureAlgebra` to `completionToQuotient hΩ μ E`. -/
@[simp, grind =] theorem completionOrderIsoMeasureAlgebra_apply
    (hΩ : IsSetAlgebra Ω) (μ : AddContent ℝ≥0∞ Ω) (hσ : μ.IsSigmaSubadditive)
    [Fact (μ Set.univ ≠ ∞)] (E : SetAlgebraCompletion hΩ μ) :
    completionOrderIsoMeasureAlgebra hΩ μ hσ E =
      cauchyLimitQuotientOrderIsoMeasureAlgebra hΩ μ hσ (completionToQuotient hΩ μ E) := rfl

/-- Canonical isometric equivalence `≃ᵢ` between `SetAlgebraCompletion hΩ μ` and
`MeasureAlgebra (caratheodoryExtensionMeasure hΩ μ hσ)` under σ-subadditivity and
`μ Set.univ ≠ ∞`. -/
@[expose] noncomputable def completionIsometricMeasureAlgebra
    (hΩ : IsSetAlgebra Ω) (μ : AddContent ℝ≥0∞ Ω) (hσ : μ.IsSigmaSubadditive)
    [Fact (μ Set.univ ≠ ∞)] :
    SetAlgebraCompletion hΩ μ ≃ᵢ
      @MeasureAlgebra X (caratheodoryOuterMeasure hΩ μ).caratheodory
        (caratheodoryExtensionMeasure hΩ μ hσ) :=
  (completionIsometricCauchyLimit hΩ μ hσ).trans
    (cauchyLimitQuotientIsometricMeasureAlgebra hΩ μ hσ)

/-- Definitional unfolding of
`Papers.«arxiv-0803.1749».completionIsometricMeasureAlgebra`. -/
theorem completionIsometricMeasureAlgebra_def
    (hΩ : IsSetAlgebra Ω) (μ : AddContent ℝ≥0∞ Ω) (hσ : μ.IsSigmaSubadditive)
    [Fact (μ Set.univ ≠ ∞)] :
    (completionIsometricMeasureAlgebra hΩ μ hσ :
      SetAlgebraCompletion hΩ μ →
        @MeasureAlgebra X (caratheodoryOuterMeasure hΩ μ).caratheodory
          (caratheodoryExtensionMeasure hΩ μ hσ)) =
      cauchyLimitQuotientOrderIsoMeasureAlgebra hΩ μ hσ ∘ completionToQuotient hΩ μ := rfl

/-- Evaluating `completionIsometricMeasureAlgebra` on `E` applies
`cauchyLimitQuotientOrderIsoMeasureAlgebra` to `completionToQuotient hΩ μ E`. -/
@[simp, grind =] theorem completionIsometricMeasureAlgebra_apply
    (hΩ : IsSetAlgebra Ω) (μ : AddContent ℝ≥0∞ Ω) (hσ : μ.IsSigmaSubadditive)
    [Fact (μ Set.univ ≠ ∞)] (E : SetAlgebraCompletion hΩ μ) :
    completionIsometricMeasureAlgebra hΩ μ hσ E =
      cauchyLimitQuotientOrderIsoMeasureAlgebra hΩ μ hσ (completionToQuotient hΩ μ E) := rfl

/-- Under σ-subadditivity and `μ Set.univ ≠ ∞`, `completionOrderIsoMeasureAlgebra hΩ μ hσ` is a
σ-algebra isomorphism from `(SetAlgebraCompletion hΩ μ, completionSigmaUnion)` onto
`(MeasureAlgebra (caratheodoryExtensionMeasure hΩ μ hσ), MeasureAlgebra.cSup)`. -/
theorem isSigmaAlgebraIso_completionToMeasureAlgebra
    (hΩ : IsSetAlgebra Ω) (μ : AddContent ℝ≥0∞ Ω) (hσ : μ.IsSigmaSubadditive)
    [Fact (μ Set.univ ≠ ∞)] :
    IsSigmaAlgebraIso completionSigmaUnion
      (@MeasureAlgebra.cSup X (caratheodoryOuterMeasure hΩ μ).caratheodory
        (caratheodoryExtensionMeasure hΩ μ hσ) ℕ _)
      (completionOrderIsoMeasureAlgebra hΩ μ hσ) := by
  let e₂ := cauchyLimitQuotientOrderIsoMeasureAlgebra hΩ μ hσ
  have he₂ : IsSigmaAlgebraIso (cauchyLimitSigmaUnion hΩ μ hσ)
      (@MeasureAlgebra.cSup X (caratheodoryOuterMeasure hΩ μ).caratheodory
        (caratheodoryExtensionMeasure hΩ μ hσ) ℕ _) e₂ :=
    ⟨e₂.bijective, fun a₁ a₂ ↦ e₂.map_sup a₁ a₂, fun a₁ a₂ ↦ e₂.map_inf a₁ a₂,
      fun a ↦ map_compl e₂ a,
      fun seq ↦ cauchyLimitQuotientOrderIsoMeasureAlgebra_sigmaUnion hΩ μ hσ seq⟩
  simpa only [completionOrderIsoMeasureAlgebra_def] using
    isSigmaAlgebraIso_comp (isSigmaAlgebraIso_completionToQuotient hΩ μ hσ) he₂

end Papers.arxiv_0803_1749
