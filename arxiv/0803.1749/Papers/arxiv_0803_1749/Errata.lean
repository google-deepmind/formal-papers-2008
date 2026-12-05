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

public import Papers.arxiv_0803_1749.Witnesses

/-!
# Formalization-Note Counterexamples for Algebra Completion and Carathéodory Extension

This file formalizes explicit counterexamples on genuine measure spaces for two statement
discrepancies in `main.tex` (`arXiv:0803.1749v1`), together with the
supporting σ-finite and probability content instances.

## Main declarations

* `Papers.«arxiv-0803.1749».countContent`,
  `Papers.«arxiv-0803.1749».countContent_isSigmaSubadditive`,
  `Papers.«arxiv-0803.1749».countContent_sigmaFinite`: the σ-finite counting content on
  `(ℕ, finiteOrCofinite ℕ)`.
* `Papers.«arxiv-0803.1749».erratum_sigmaFinite_counterexample`: counterexample showing that
  on the σ-finite measure space `(ℕ, finiteOrCofinite ℕ, countContent)`, `countContent Set.univ =
  ∞`, Carathéodory measurability strictly exceeds `IsCauchyLimitSet`, `IsCauchyLimitSet` is not
  closed under countable unions, and no bijection exists between `SetAlgebraCompletion` and the
  Carathéodory `MeasureAlgebra`.
* `Papers.«arxiv-0803.1749».isSetAlgebra_univ`,
  `Papers.«arxiv-0803.1749».unitProbContent`,
  `Papers.«arxiv-0803.1749».unitProbContent_isSigmaSubadditive`,
  `Papers.«arxiv-0803.1749».unitProbContent_univ`: the Dirac probability
  content on `(Unit, Set.univ)`.
* `Papers.«arxiv-0803.1749».erratum_lemma_le1_tail_bound_counterexample`: counterexample on
  `(Unit, Set.univ, unitProbContent)` showing that the literal non-residual tail bound
  `μ^*(⋃ i ≥ N + 1, S i) + μ^*((⋃ i < N, S i) ∆ (⋃ i < N, B i K)) < 1 / L` fails for every
  `L ≥ 1` and every `N, K` when `S i = B i n = Set.univ`.

## Source correspondence

* `main.tex` (`arXiv:0803.1749v1`), Abstract (line 39), Section 1
  (lines 54 and 62), and Section 3 (line 294): `countContent`, `countContent_sigmaFinite`, and
  `erratum_sigmaFinite_counterexample`.
* `main.tex`, Section 2, Lemma 2 (lines 215–221):
  `unitProbContent` and `erratum_lemma_le1_tail_bound_counterexample`.

## Formalization notes

* **Note 1 (σ-finite vs. finite total measure)**: Section 1 (line 54) states that a σ-finite
  measure `μ` has `μ(X) < ∞`, and Abstract (line 39), Section 1 (line 62), and Section 3
  (line 294) extend the finite-measure `IsCauchyLimitSet` and completion isomorphism theorems to
  arbitrary σ-finite measures. On `(ℕ, finiteOrCofinite ℕ, countContent)`, all four claims fail
  (`erratum_sigmaFinite_counterexample`). The repaired statements in
  `Papers/arxiv-0803.1749/CauchyLimitSets.lean` and `Papers/arxiv-0803.1749/MainResult.lean`
  require `[Fact (μ Set.univ ≠ ∞)]`.
* **Note 2 (tail term in Lemma 2)**: Lines 215–221 state the intermediate bound with
  `μ^*(⋃_{i = N_L + 1}^∞ S_i)`, which remains equal to `1` for every `N_L` when `S_i = Set.univ`
  under a probability measure (`erratum_lemma_le1_tail_bound_counterexample`). Replacing it with the
  monotone residual `(⋃ i, S i) \ (⋃ i ∈ Finset.range N, S i)` yields the valid bound proved in
  `exists_finUnion_approx_of_tendsto`.
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal symmDiff Topology Uniformity

namespace Papers.arxiv_0803_1749

/-! ### 1. Note 1: Counting Content on `(ℕ, finiteOrCofinite ℕ)` -/

/-- The counting additive content on `(ℕ, finiteOrCofinite ℕ)` induced by `Measure.count`. -/
@[expose] noncomputable def countContent : AddContent ℝ≥0∞ (finiteOrCofinite ℕ) where
  toFun := (@Measure.count ℕ ⊤)
  empty' := measure_empty
  sUnion' I _ hdis _ := by
    rw [Set.sUnion_eq_biUnion]
    exact measure_biUnion_finset hdis fun _ _ ↦ MeasurableSet.of_discrete

/-- Definitional unfolding of `Papers.«arxiv-0803.1749».countContent`. -/
theorem countContent_def :
    (countContent : Set ℕ → ℝ≥0∞) = (@Measure.count ℕ ⊤) := rfl

/-- Evaluating `countContent` on any set `s : Set ℕ` returns `Measure.count s`. -/
@[simp, grind =] theorem countContent_apply (s : Set ℕ) :
    countContent s = (@Measure.count ℕ ⊤) s := rfl

/-- `countContent` is σ-subadditive on `finiteOrCofinite ℕ`. -/
theorem countContent_isSigmaSubadditive : countContent.IsSigmaSubadditive :=
  fun f _ _ ↦ by simpa only [countContent_apply] using measure_iUnion_le f

/-- `countContent` is σ-finite on `(ℕ, finiteOrCofinite ℕ)`: the singletons `{n}` lie in
`finiteOrCofinite ℕ`, have finite content `1 < ∞`, and cover `Set.univ`. -/
theorem countContent_sigmaFinite :
    ∃ E : ℕ → Set ℕ, (∀ n, E n ∈ finiteOrCofinite ℕ ∧ countContent (E n) < ∞) ∧
      (⋃ n, E n) = Set.univ := by
  refine ⟨fun n ↦ ({n} : Set ℕ), fun n ↦ ⟨?_, ?_⟩, by ext n; simp⟩
  · rw [mem_finiteOrCofinite_iff]
    exact Or.inl (Set.finite_singleton n)
  · rw [countContent_apply, Measure.count_singleton]
    exact ENNReal.one_lt_top

private lemma count_le_caratheodoryOuterMeasure (S : Set ℕ) :
    Measure.count S ≤
      caratheodoryOuterMeasure (isSetAlgebra_finiteOrCofinite ℕ) countContent S := by
  rw [caratheodoryOuterMeasure_eq_iInf]
  refine le_iInf fun t ↦ le_iInf fun _ ↦ le_iInf fun hSt ↦ ?_
  simpa only [countContent_apply] using (measure_mono hSt).trans (measure_iUnion_le t)

private lemma eq_empty_of_count_lt_one {s : Set ℕ} (hs : Measure.count s < 1) : s = ∅ := by
  by_contra hne
  obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hne
  have hle : (1 : ℝ≥0∞) ≤ Measure.count s := by
    calc (1 : ℝ≥0∞) = Measure.count ({x} : Set ℕ) := (Measure.count_singleton x).symm
      _ ≤ Measure.count s := measure_mono (Set.singleton_subset_iff.mpr hx)
  exact not_lt_of_ge hle hs

private lemma isCaratheodory_countContent (S : Set ℕ) :
    (caratheodoryOuterMeasure (isSetAlgebra_finiteOrCofinite ℕ) countContent).IsCaratheodory S := by
  classical
  have hEq : (⋃ n : ℕ, if n ∈ S then ({n} : Set ℕ) else ∅) = S := by
    ext n
    simp only [mem_iUnion]
    constructor
    · rintro ⟨m, hm⟩
      by_cases hms : m ∈ S
      · simp only [hms, ↓reduceIte, mem_singleton_iff] at hm
        rwa [hm]
      · simp [hms] at hm
    · intro hn
      exact ⟨n, by simp [hn]⟩
  have hS_meas : MeasurableSet[MeasurableSpace.generateFrom (finiteOrCofinite ℕ)] S := by
    rw [← hEq]
    exact MeasurableSet.iUnion fun n ↦ MeasurableSpace.measurableSet_generateFrom (by
      rw [mem_finiteOrCofinite_iff]
      by_cases hn : n ∈ S <;> simp [hn])
  rw [caratheodoryOuterMeasure_def]
  exact AddContent.isCaratheodory_inducedOuterMeasure
    (isSetAlgebra_finiteOrCofinite ℕ).isSetRing.isSetSemiring countContent S hS_meas

private lemma countable_setAlgebraCompletion_countContent :
    Countable (SetAlgebraCompletion (isSetAlgebra_finiteOrCofinite ℕ) countContent) := by
  let hΩ := isSetAlgebra_finiteOrCofinite ℕ
  have hSubCount : Countable {s : Set ℕ // s ∈ finiteOrCofinite ℕ} :=
    Set.countable_coe_iff.mpr (countable_finiteOrCofinite ℕ)
  have hSurj : Function.Surjective (fun s : {s : Set ℕ // s ∈ finiteOrCofinite ℕ} ↦
      SetAlgebraQuotient.mk hΩ countContent s.1 s.2) := by
    intro q
    induction q using SetAlgebraQuotient.ind with | _ A hA =>
    exact ⟨⟨A, hA⟩, rfl⟩
  have hQuotCount : Countable (SetAlgebraQuotient hΩ countContent) := hSurj.countable
  have hDisc : DiscreteUniformity (SetAlgebraQuotient hΩ countContent) := by
    rw [discreteUniformity_iff_setRelId_mem_uniformity, mem_uniformity_edist]
    refine ⟨1, one_pos, fun {a b} hab ↦ ?_⟩
    induction a using SetAlgebraQuotient.ind with | _ A hA =>
    induction b using SetAlgebraQuotient.ind with | _ B hB =>
    rw [SetAlgebraQuotient.edist_mk_mk hΩ countContent hA hB, countContent_apply] at hab
    have hEmpty : A ∆ B = ∅ := eq_empty_of_count_lt_one hab
    change (SetAlgebraQuotient.mk hΩ countContent A hA,
      SetAlgebraQuotient.mk hΩ countContent B hB) ∈ SetRel.id
    rw [SetRel.mem_id, SetAlgebraQuotient.mk_eq_mk_iff, hEmpty, addContent_empty]
  have hComp : CompleteSpace (SetAlgebraQuotient hΩ countContent) :=
    @DiscreteUniformity.instCompleteSpace _ _ hDisc
  let e : SetAlgebraCompletion hΩ countContent ≃ SetAlgebraQuotient hΩ countContent :=
    (@UniformSpace.Completion.UniformCompletion.completeEquivSelf _ _ hComp inferInstance).toEquiv
  exact Countable.of_equiv _ e.symm

/-- Counterexample showing that on the genuine σ-finite measure space
`(ℕ, finiteOrCofinite ℕ, countContent)`:
1. `countContent Set.univ = ∞` (total measure is infinite);
2. `evenNaturals` is Carathéodory-measurable yet is not a Cauchy limit-point set;
3. `IsCauchyLimitSet` contains every singleton `{2 * k}` yet fails to contain their union
   `⋃ k, {2 * k}`;
4. no bijection exists between `SetAlgebraCompletion` and the Carathéodory `MeasureAlgebra`. -/
theorem erratum_sigmaFinite_counterexample :
    let hΩ := isSetAlgebra_finiteOrCofinite ℕ
    let hσ := countContent_isSigmaSubadditive
    countContent Set.univ = ∞ ∧
      ((caratheodoryOuterMeasure hΩ countContent).IsCaratheodory evenNaturals ∧
        ¬ IsCauchyLimitSet hΩ countContent evenNaturals) ∧
      ((∀ k : ℕ, IsCauchyLimitSet hΩ countContent ({2 * k} : Set ℕ)) ∧
        ¬ IsCauchyLimitSet hΩ countContent (⋃ k : ℕ, ({2 * k} : Set ℕ))) ∧
      ¬ Nonempty (SetAlgebraCompletion hΩ countContent ≃
        @MeasureAlgebra ℕ (caratheodoryOuterMeasure hΩ countContent).caratheodory
          (caratheodoryExtensionMeasure hΩ countContent hσ)) := by
  intro hΩ hσ
  have h1 : countContent Set.univ = ∞ := by
    rw [countContent_apply, Measure.count_apply_infinite Set.infinite_univ]
  have hNotCauchyEven : ¬ IsCauchyLimitSet hΩ countContent evenNaturals := by
    intro hC
    rw [isCauchyLimitSet_iff] at hC
    obtain ⟨B, hB, _, ht⟩ := hC
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (ht (Iio_mem_nhds zero_lt_one))
    have hlt : Measure.count (B N ∆ evenNaturals) < 1 :=
      lt_of_le_of_lt (count_le_caratheodoryOuterMeasure (B N ∆ evenNaturals)) (hN N le_rfl)
    have heq : B N = evenNaturals := symmDiff_eq_empty.mp (eq_empty_of_count_lt_one hlt)
    exact not_mem_finiteOrCofinite_evenNaturals (heq ▸ hB N)
  have hUnionEven : (⋃ k : ℕ, ({2 * k} : Set ℕ)) = evenNaturals := by
    ext n
    simp only [mem_iUnion, mem_singleton_iff, mem_evenNaturals_iff]
    exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, by omega⟩, fun ⟨k, hk⟩ ↦ ⟨k, by omega⟩⟩
  have h3a : ∀ k : ℕ, IsCauchyLimitSet hΩ countContent ({2 * k} : Set ℕ) := fun k ↦
    isCauchyLimitSet_of_mem hΩ countContent
      ((mem_finiteOrCofinite_iff _).mpr (Or.inl (Set.finite_singleton (2 * k))))
  have h4 : ¬ Nonempty (SetAlgebraCompletion hΩ countContent ≃
      @MeasureAlgebra ℕ (caratheodoryOuterMeasure hΩ countContent).caratheodory
        (caratheodoryExtensionMeasure hΩ countContent hσ)) := by
    rintro ⟨e⟩
    let ν := caratheodoryExtensionMeasure hΩ countContent hσ
    let ι : Set ℕ → @MeasureAlgebra ℕ (caratheodoryOuterMeasure hΩ countContent).caratheodory ν :=
      fun S ↦ @MeasureAlgebra.mk ℕ (caratheodoryOuterMeasure hΩ countContent).caratheodory ν S
        (isCaratheodory_countContent S)
    have hι_inj : Function.Injective ι := by
      intro S T hST
      have hnull : ν (S ∆ T) = 0 :=
        (@MeasureAlgebra.mk_eq_mk_iff ℕ (caratheodoryOuterMeasure hΩ countContent).caratheodory
          ν S T _ _).mp hST
      rw [caratheodoryExtensionMeasure_apply] at hnull
      have hcnt : Measure.count (S ∆ T) = 0 :=
        nonpos_iff_eq_zero.mp ((count_le_caratheodoryOuterMeasure (S ∆ T)).trans_eq hnull)
      exact symmDiff_eq_empty.mp (Measure.count_eq_zero_iff.mp hcnt)
    have hCountSet : Countable (Set ℕ) :=
      @Function.Injective.countable (Set ℕ) (SetAlgebraCompletion hΩ countContent)
        countable_setAlgebraCompletion_countContent (e.symm ∘ ι)
        (e.symm.injective.comp hι_inj)
    obtain ⟨g, hg⟩ := @exists_surjective_nat (Set ℕ) _ hCountSet
    obtain ⟨n, hn⟩ := hg {k : ℕ | k ∉ g k}
    have hmem : n ∈ g n ↔ n ∉ g n := by
      have heq : n ∈ g n ↔ n ∈ ({k : ℕ | k ∉ g k} : Set ℕ) := by rw [hn]
      simpa only [Set.mem_ofPred_eq] using heq
    exact absurd hmem (by tauto)
  exact ⟨h1, ⟨isCaratheodory_countContent evenNaturals, hNotCauchyEven⟩,
    ⟨h3a, hUnionEven ▸ hNotCauchyEven⟩, h4⟩

/-! ### 2. Note 2: Tail-Bound Counterexample on `(Unit, Set.univ)` -/

/-- The full power set `Set.univ : Set (Set Unit)` is an algebra of sets on `Unit`. -/
theorem isSetAlgebra_univ : IsSetAlgebra (Set.univ : Set (Set Unit)) where
  empty_mem := trivial
  compl_mem _ _ := trivial
  union_mem _ _ _ _ := trivial

/-- The Dirac probability additive content on `(Unit, Set.univ)` induced by `Measure.dirac ()`. -/
@[expose] noncomputable def unitProbContent : AddContent ℝ≥0∞ (Set.univ : Set (Set Unit)) where
  toFun := (@Measure.dirac Unit ⊤ ())
  empty' := measure_empty
  sUnion' I _ hdis _ := by
    rw [Set.sUnion_eq_biUnion]
    exact measure_biUnion_finset hdis fun _ _ ↦ MeasurableSet.of_discrete

/-- Definitional unfolding of `Papers.«arxiv-0803.1749».unitProbContent`. -/
theorem unitProbContent_def :
    (unitProbContent : Set Unit → ℝ≥0∞) = (@Measure.dirac Unit ⊤ ()) := rfl

/-- Evaluating `unitProbContent` on any set `s : Set Unit` returns `Measure.dirac () s`. -/
@[simp, grind =] theorem unitProbContent_apply (s : Set Unit) :
    unitProbContent s = (@Measure.dirac Unit ⊤ ()) s := rfl

/-- `unitProbContent` is σ-subadditive on `Set.univ`. -/
theorem unitProbContent_isSigmaSubadditive : unitProbContent.IsSigmaSubadditive :=
  fun f _ _ ↦ by simpa only [unitProbContent_apply] using measure_iUnion_le f

/-- `unitProbContent Set.univ = 1`. -/
theorem unitProbContent_univ : unitProbContent Set.univ = 1 := by
  rw [unitProbContent_apply, Measure.dirac_apply_of_mem (mem_univ ())]

/-- Finiteness fact `unitProbContent Set.univ ≠ ∞`. -/
local instance instFactUnitProbContentUnivNeTop : Fact (unitProbContent Set.univ ≠ ∞) :=
  ⟨by rw [unitProbContent_univ]; exact ENNReal.one_ne_top⟩

/-- Counterexample on `(Unit, Set.univ, unitProbContent)` showing that when `S i = Set.univ` and
`B i n = Set.univ`, all preconditions of the countable-union approximation lemma hold, yet the
literal tail-union bound `μ^*(⋃ i ≥ N + 1, S i) + μ^*((⋃ i < N, S i) ∆ (⋃ i < N, B i K)) < L⁻¹`
fails for every `L ≥ 1` and every `N, K : ℕ`. -/
theorem erratum_lemma_le1_tail_bound_counterexample :
    let B : ℕ → ℕ → Set Unit := fun _ _ ↦ Set.univ
    let S : ℕ → Set Unit := fun _ ↦ Set.univ
    let E : ℕ → SetAlgebraCompletion isSetAlgebra_univ unitProbContent := fun _ ↦ ⊤
    have hB : ∀ i n, B i n ∈ (Set.univ : Set (Set Unit)) := fun _ _ ↦ mem_univ _
    have hBc : ∀ i, IsMuCauchy unitProbContent (B i) := fun _ ↦ isMuCauchy_const _ _
    (∀ i n, B i n ∈ (Set.univ : Set (Set Unit))) ∧
      (∀ i, IsMuCauchy unitProbContent (B i)) ∧
      (∀ i, completionMk isSetAlgebra_univ unitProbContent (hB i) (hBc i) = E i) ∧
      (∀ i, IsCauchyLimitSet isSetAlgebra_univ unitProbContent (S i)) ∧
      (∀ i, Tendsto (fun n ↦ caratheodoryOuterMeasure isSetAlgebra_univ unitProbContent
        (B i n ∆ S i)) atTop (𝓝 0)) ∧
      (∀ L : ℕ, 1 ≤ L → ∀ N K : ℕ,
        ¬ (caratheodoryOuterMeasure isSetAlgebra_univ unitProbContent (⋃ i ≥ N + 1, S i) +
            caratheodoryOuterMeasure isSetAlgebra_univ unitProbContent
              ((⋃ i ∈ Finset.range N, S i) ∆ (⋃ i ∈ Finset.range N, B i K)) <
            ((L : ℝ≥0∞)⁻¹))) := by
  intro B S E hB hBc
  have hMk : ∀ i, completionMk isSetAlgebra_univ unitProbContent (hB i) (hBc i) = E i := by
    intro i
    rw [completionMk_const isSetAlgebra_univ unitProbContent (mem_univ (Set.univ : Set Unit)),
      SetAlgebraQuotient.mk_univ, SetAlgebraCompletion.coe_top]
  have hS : ∀ i, IsCauchyLimitSet isSetAlgebra_univ unitProbContent (S i) := fun i ↦
    isCauchyLimitSet_univ isSetAlgebra_univ unitProbContent
  have ht : ∀ i, Tendsto (fun n ↦ caratheodoryOuterMeasure isSetAlgebra_univ unitProbContent
      (B i n ∆ S i)) atTop (𝓝 0) := by
    intro i
    simp [B, S]
  refine ⟨hB, hBc, hMk, hS, ht, fun L hL N K hlt ↦ ?_⟩
  have htail_univ : (⋃ i ≥ N + 1, S i) = Set.univ := by
    ext x
    simp only [mem_iUnion, exists_prop, mem_univ, iff_true, S]
    exact ⟨N + 1, le_rfl, trivial⟩
  have htail_one : caratheodoryOuterMeasure isSetAlgebra_univ unitProbContent
      (⋃ i ≥ N + 1, S i) = 1 := by
    rw [htail_univ, caratheodoryOuterMeasure_eq isSetAlgebra_univ unitProbContent_isSigmaSubadditive
      (mem_univ _), unitProbContent_univ]
  have hle_lhs : (1 : ℝ≥0∞) ≤
      caratheodoryOuterMeasure isSetAlgebra_univ unitProbContent (⋃ i ≥ N + 1, S i) +
        caratheodoryOuterMeasure isSetAlgebra_univ unitProbContent
          ((⋃ i ∈ Finset.range N, S i) ∆ (⋃ i ∈ Finset.range N, B i K)) := by
    rw [htail_one]
    exact le_self_add
  have hinv_le : ((L : ℝ≥0∞)⁻¹) ≤ 1 := by
    rw [ENNReal.inv_le_one]
    exact_mod_cast hL
  exact not_lt_of_ge (hinv_le.trans hle_lhs) hlt

end Papers.arxiv_0803_1749
