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

public import Papers.arxiv_0803_1749.MainResult

/-!
# Concrete Witnesses for Algebra Completion and Carathéodory Extension

This file constructs concrete non-degenerate witnesses on `(ℕ, finiteOrCofinite ℕ)` equipped with a
geometric probability content `geomContent` for the algebra-completion and Carathéodory-extension
theory formalized in `Papers/arxiv-0803.1749/MainResult.lean`.

## Main declarations

* `Papers.«arxiv-0803.1749».finiteOrCofinite`,
  `Papers.«arxiv-0803.1749».isSetAlgebra_finiteOrCofinite`,
  `Papers.«arxiv-0803.1749».countable_finiteOrCofinite`: the proper set algebra of finite
  and cofinite subsets of a type, together with its countability on countable base types.
* `Papers.«arxiv-0803.1749».evenNaturals`,
  `Papers.«arxiv-0803.1749».not_mem_finiteOrCofinite_evenNaturals`: the set of even natural
  numbers, witnessing that `finiteOrCofinite ℕ` is a proper algebra of sets and not a σ-algebra.
* `Papers.«arxiv-0803.1749».geomSeriesMeasure`,
  `Papers.«arxiv-0803.1749».geomContent`,
  `Papers.«arxiv-0803.1749».geomContent_isSigmaSubadditive`,
  `Papers.«arxiv-0803.1749».geomContent_univ`: the geometric probability measure on `ℕ` and
  its restriction as a σ-subadditive probability content on `finiteOrCofinite ℕ`.
* `Papers.«arxiv-0803.1749».evenPrefix`,
  `Papers.«arxiv-0803.1749».isMuCauchy_evenPrefix`,
  `Papers.«arxiv-0803.1749».tendsto_evenPrefix_symmDiff`,
  `Papers.«arxiv-0803.1749».geom_intended_domain_witness`: finite-prefix approximation of
  `evenNaturals` showing strict enlargement beyond `finiteOrCofinite ℕ` and jointly instantiating
  `completionIsometricCauchyLimit`, `completionOrderIsoCauchyLimit`,
  `completionIsometricMeasureAlgebra`, `completionOrderIsoMeasureAlgebra`, and
  `isSigmaAlgebraIso_completionToMeasureAlgebra`.
* `Papers.«arxiv-0803.1749».not_symmDiffNull_singleton_zero_empty`,
  `Papers.«arxiv-0803.1749».not_isMuCauchy_altSingleton`,
  `Papers.«arxiv-0803.1749».completionMk_evenPrefix_shift`: positive and negative sanity
  checks on `SymmDiffNull`, `IsMuCauchy`, and `completionMk`.

## Source correspondence

* `main.tex` (`arXiv:0803.1749v1`), Section 1 (lines 54–82),
  Section 2 (Theorem 1, Theorem 2), and Section 3 (lines 293–295): concrete intended-domain
  inhabitation and strict enlargement witness `geom_intended_domain_witness`.
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal symmDiff Topology

namespace Papers.arxiv_0803_1749

/-! ### 1. Finite-or-Cofinite Set Algebra and `evenNaturals` -/

/-- The family of subsets of `X` that are either finite or have finite complement. -/
@[expose] def finiteOrCofinite (X : Type*) : Set (Set X) :=
  {s : Set X | s.Finite ∨ sᶜ.Finite}

/-- Definitional unfolding of `Papers.«arxiv-0803.1749».finiteOrCofinite`. -/
theorem finiteOrCofinite_def (X : Type*) :
    finiteOrCofinite X = {s : Set X | s.Finite ∨ sᶜ.Finite} := rfl

/-- Membership characterization for `Papers.«arxiv-0803.1749».finiteOrCofinite`. -/
@[simp, grind =] theorem mem_finiteOrCofinite_iff {X : Type*} (s : Set X) :
    s ∈ finiteOrCofinite X ↔ s.Finite ∨ sᶜ.Finite := Iff.rfl

/-- `finiteOrCofinite X` is an algebra of sets on any type `X`. -/
theorem isSetAlgebra_finiteOrCofinite (X : Type*) : IsSetAlgebra (finiteOrCofinite X) where
  empty_mem := (mem_finiteOrCofinite_iff ∅).mpr (Or.inl Set.finite_empty)
  compl_mem s hs := by
    rw [mem_finiteOrCofinite_iff] at hs ⊢
    rcases hs with hs | hs
    · exact Or.inr (by simpa only [compl_compl] using hs)
    · exact Or.inl hs
  union_mem s t hs ht := by
    rw [mem_finiteOrCofinite_iff] at hs ht ⊢
    rcases hs with hs | hsc
    · rcases ht with ht | htc
      · exact Or.inl (hs.union ht)
      · exact Or.inr (htc.subset (by rw [compl_union]; exact inter_subset_right))
    · exact Or.inr (hsc.subset (by rw [compl_union]; exact inter_subset_left))

/-- When `X` is countable, `finiteOrCofinite X` is countable. -/
theorem countable_finiteOrCofinite (X : Type*) [Countable X] :
    (finiteOrCofinite X).Countable := by
  have hfin : {s : Set X | s.Finite}.Countable := Set.Countable.ofPred_finite
  have hcofin : {s : Set X | sᶜ.Finite}.Countable := by
    have himg : compl '' {s : Set X | s.Finite} = {s : Set X | sᶜ.Finite} := by
      ext s
      simp only [mem_image, Set.mem_ofPred_eq]
      exact ⟨fun ⟨t, ht, htc⟩ ↦ by rw [← htc, compl_compl]; exact ht,
        fun hsc ↦ ⟨sᶜ, hsc, compl_compl s⟩⟩
    rw [← himg]
    exact hfin.image compl
  have hunion : {s : Set X | s.Finite} ∪ {s : Set X | sᶜ.Finite} = finiteOrCofinite X := by
    ext s
    simp only [mem_union, Set.mem_ofPred_eq, mem_finiteOrCofinite_iff]
  rw [← hunion]
  exact hfin.union hcofin

/-- The set of even natural numbers `{n : ℕ | Even n}`. -/
@[expose] def evenNaturals : Set ℕ := {n : ℕ | Even n}

/-- Definitional unfolding of `Papers.«arxiv-0803.1749».evenNaturals`. -/
theorem evenNaturals_def : evenNaturals = {n : ℕ | Even n} := rfl

/-- Membership characterization for `Papers.«arxiv-0803.1749».evenNaturals`. -/
@[simp, grind =] theorem mem_evenNaturals_iff (n : ℕ) : n ∈ evenNaturals ↔ Even n := Iff.rfl

/-- `evenNaturals` does not belong to `finiteOrCofinite ℕ`, showing `finiteOrCofinite ℕ` is a
proper algebra of sets (not closed under countable unions). -/
theorem not_mem_finiteOrCofinite_evenNaturals : evenNaturals ∉ finiteOrCofinite ℕ := by
  rw [mem_finiteOrCofinite_iff]
  rintro (hfin | hcofin)
  · have hinf : evenNaturals.Infinite := Set.infinite_of_forall_exists_gt fun n ↦
      ⟨2 * n + 2, (mem_evenNaturals_iff _).mpr ⟨n + 1, by ring⟩, by omega⟩
    exact hinf hfin
  · have hcinf : evenNaturalsᶜ.Infinite := Set.infinite_of_forall_exists_gt fun n ↦
      ⟨2 * n + 1, fun hmem ↦ by
        obtain ⟨k, hk⟩ := (mem_evenNaturals_iff _).mp hmem
        omega, by omega⟩
    exact hcinf hcofin

/-! ### 2. Geometric Probability Measure and Content on `(ℕ, finiteOrCofinite ℕ)` -/

/-- Geometric series probability measure `∑ n, 2 ^ (-(n + 1)) • dirac n` on `ℕ`. -/
@[expose] noncomputable def geomSeriesMeasure : Measure ℕ :=
  Measure.sum fun n : ℕ ↦ ((2 : ℝ≥0∞)⁻¹ ^ (n + 1)) • Measure.dirac n

/-- Definitional unfolding of `Papers.«arxiv-0803.1749».geomSeriesMeasure`. -/
theorem geomSeriesMeasure_def :
    geomSeriesMeasure = Measure.sum fun n : ℕ ↦ ((2 : ℝ≥0∞)⁻¹ ^ (n + 1)) • Measure.dirac n :=
  rfl

/-- Explicit series formula for `geomSeriesMeasure s`. -/
@[simp, grind =] theorem geomSeriesMeasure_apply (s : Set ℕ) :
    geomSeriesMeasure s = ∑' n : ℕ, s.indicator (fun k ↦ (2 : ℝ≥0∞)⁻¹ ^ (k + 1)) n := by
  classical
  rw [geomSeriesMeasure_def, Measure.sum_apply_of_countable]
  refine tsum_congr fun n ↦ ?_
  rw [smul_apply, smul_eq_mul, Measure.dirac_apply]
  by_cases hn : n ∈ s <;> simp [hn]

/-- Evaluating `geomSeriesMeasure` on a singleton `{k}` yields `(2 : ℝ≥0∞)⁻¹ ^ (k + 1)`. -/
theorem geomSeriesMeasure_singleton (k : ℕ) :
    geomSeriesMeasure ({k} : Set ℕ) = (2 : ℝ≥0∞)⁻¹ ^ (k + 1) := by
  rw [geomSeriesMeasure_apply]
  simp [Set.indicator_singleton]

/-- `geomSeriesMeasure` is a probability measure: `geomSeriesMeasure Set.univ = 1`. -/
theorem geomSeriesMeasure_univ : geomSeriesMeasure Set.univ = 1 := by
  rw [geomSeriesMeasure_apply]
  simp only [Set.indicator_univ, pow_succ', ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two]
  exact ENNReal.inv_mul_cancel (by simp) (by simp)

/-- Additive content on `(ℕ, finiteOrCofinite ℕ)` induced by `geomSeriesMeasure`. -/
@[expose] noncomputable def geomContent : AddContent ℝ≥0∞ (finiteOrCofinite ℕ) where
  toFun := geomSeriesMeasure
  empty' := measure_empty
  sUnion' I _ hdis _ := by
    rw [Set.sUnion_eq_biUnion]
    exact measure_biUnion_finset hdis fun _ _ ↦ MeasurableSet.of_discrete

/-- Definitional unfolding of `Papers.«arxiv-0803.1749».geomContent`. -/
theorem geomContent_def : (geomContent : Set ℕ → ℝ≥0∞) = geomSeriesMeasure := rfl

/-- Evaluating `geomContent` on any set `s : Set ℕ` returns `geomSeriesMeasure s`. -/
@[simp, grind =] theorem geomContent_apply (s : Set ℕ) :
    geomContent s = geomSeriesMeasure s := rfl

/-- `geomContent` is σ-subadditive on `finiteOrCofinite ℕ`. -/
theorem geomContent_isSigmaSubadditive : geomContent.IsSigmaSubadditive :=
  fun f _ _ ↦ by simpa only [geomContent_apply] using measure_iUnion_le f

/-- `geomContent Set.univ = 1`. -/
theorem geomContent_univ : geomContent Set.univ = 1 := by
  rw [geomContent_apply, geomSeriesMeasure_univ]

/-- Finiteness fact `geomContent Set.univ ≠ ∞` enabling the Fréchet–Nikodym metric. -/
local instance instFactGeomContentUnivNeTop : Fact (geomContent Set.univ ≠ ∞) :=
  ⟨by rw [geomContent_univ]; exact ENNReal.one_ne_top⟩

/-- `caratheodoryOuterMeasure (isSetAlgebra_finiteOrCofinite ℕ) geomContent` agrees with
`geomSeriesMeasure` on every subset `S : Set ℕ`. -/
theorem caratheodoryOuterMeasure_geomContent_eq (S : Set ℕ) :
    caratheodoryOuterMeasure (isSetAlgebra_finiteOrCofinite ℕ) geomContent S =
      geomSeriesMeasure S := by
  classical
  refine le_antisymm ?_ ?_
  · rw [caratheodoryOuterMeasure_eq_iInf]
    let t : ℕ → Set ℕ := fun n ↦ if n ∈ S then {n} else ∅
    have ht_mem : ∀ n, t n ∈ finiteOrCofinite ℕ := fun n ↦ by
      rw [mem_finiteOrCofinite_iff]
      by_cases hn : n ∈ S
      · simp [t, hn]
      · simp [t, hn]
    have hSt : S ⊆ ⋃ n, t n := fun n hn ↦ mem_iUnion.mpr ⟨n, by simp [t, hn]⟩
    refine iInf_le_of_le t <| iInf_le_of_le ht_mem <| iInf_le_of_le hSt ?_
    have hdisj : Pairwise (Disjoint on t) := fun m n hmn ↦
      Set.disjoint_left.mpr fun x hxm hxn ↦ by
        by_cases hm : m ∈ S <;> by_cases hn : n ∈ S
        · simp only [t, hm, hn, ↓reduceIte, mem_singleton_iff] at hxm hxn
          exact hmn (hxm.symm.trans hxn)
        · simp [t, hn] at hxn
        · simp [t, hm] at hxm
        · simp [t, hm] at hxm
    have hUnion : (⋃ n, t n) = S := by
      ext n
      simp only [mem_iUnion, t]
      constructor
      · rintro ⟨m, hm⟩
        by_cases hms : m ∈ S
        · simp only [hms, ↓reduceIte, mem_singleton_iff] at hm
          rwa [hm]
        · simp [hms] at hm
      · intro hn
        exact ⟨n, by simp [hn]⟩
    have hsum : (∑' n, geomContent (t n)) = geomSeriesMeasure S := by
      simp only [geomContent_apply]
      rw [← measure_iUnion hdisj fun _ ↦ MeasurableSet.of_discrete, hUnion]
    exact hsum.le
  · rw [caratheodoryOuterMeasure_eq_iInf]
    refine le_iInf fun t ↦ le_iInf fun _ ↦ le_iInf fun hSt ↦ ?_
    simpa only [geomContent_apply] using (measure_mono hSt).trans (measure_iUnion_le t)

/-! ### 3. Finite-Prefix Approximation and Intended-Domain Witness -/

/-- The finite prefix `{n : ℕ | n < k ∧ Even n}` of `evenNaturals`. -/
@[expose] def evenPrefix (k : ℕ) : Set ℕ := {n : ℕ | n < k ∧ Even n}

/-- Definitional unfolding of `Papers.«arxiv-0803.1749».evenPrefix`. -/
theorem evenPrefix_def (k : ℕ) : evenPrefix k = {n : ℕ | n < k ∧ Even n} := rfl

/-- Membership characterization for `Papers.«arxiv-0803.1749».evenPrefix`. -/
@[simp, grind =] theorem mem_evenPrefix_iff (k n : ℕ) : n ∈ evenPrefix k ↔ n < k ∧ Even n := Iff.rfl

/-- Every `evenPrefix k` is finite and hence lies in `finiteOrCofinite ℕ`. -/
theorem evenPrefix_mem (k : ℕ) : evenPrefix k ∈ finiteOrCofinite ℕ := by
  rw [mem_finiteOrCofinite_iff]
  exact Or.inl ((Set.finite_lt_nat k).subset fun _ hn ↦ ((mem_evenPrefix_iff k _).mp hn).1)

/-- The symmetric difference `evenPrefix k ∆ evenNaturals` shrinks to `0` in outer measure. -/
theorem tendsto_evenPrefix_symmDiff :
    Tendsto (fun k ↦ caratheodoryOuterMeasure (isSetAlgebra_finiteOrCofinite ℕ) geomContent
      (evenPrefix k ∆ evenNaturals)) atTop (𝓝 0) := by
  simp_rw [caratheodoryOuterMeasure_geomContent_eq]
  have hsum_ne_top : (∑' m : ℕ, (2 : ℝ≥0∞)⁻¹ ^ (m + 1)) ≠ ∞ := by
    have hsum : (∑' m : ℕ, (2 : ℝ≥0∞)⁻¹ ^ (m + 1)) = 1 := by
      simpa only [geomSeriesMeasure_apply, Set.indicator_univ] using geomSeriesMeasure_univ
    rw [hsum]
    exact ENNReal.one_ne_top
  have htail : Tendsto (fun k ↦ ∑' m : ℕ, (2 : ℝ≥0∞)⁻¹ ^ (m + k + 1)) atTop (𝓝 0) := by
    simpa only [Nat.add_right_comm] using
      ENNReal.tendsto_sum_nat_add (fun m : ℕ ↦ (2 : ℝ≥0∞)⁻¹ ^ (m + 1)) hsum_ne_top
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htail
    (fun _ ↦ zero_le) fun k ↦ ?_
  have hsub : evenPrefix k ∆ evenNaturals ⊆ Set.Ici k := by
    intro n hn
    rw [mem_symmDiff, mem_evenPrefix_iff, mem_evenNaturals_iff] at hn
    rcases hn with ⟨⟨_, hne⟩, hnot⟩ | ⟨hne, hnot⟩
    · exact absurd hne hnot
    · exact le_of_not_gt fun hlt ↦ hnot ⟨hlt, hne⟩
  have hIci_eq : Set.Ici k = ⋃ m : ℕ, ({m + k} : Set ℕ) := by
    ext n
    simp only [Set.mem_Ici, mem_iUnion, mem_singleton_iff]
    exact ⟨fun hkn ↦ ⟨n - k, (Nat.sub_add_cancel hkn).symm⟩,
      fun ⟨m, hm⟩ ↦ hm ▸ Nat.le_add_left k m⟩
  have hdisj : Pairwise (Disjoint on fun m : ℕ ↦ ({m + k} : Set ℕ)) := fun a b hab ↦
    Set.disjoint_singleton.mpr (by omega)
  calc geomSeriesMeasure (evenPrefix k ∆ evenNaturals)
      ≤ geomSeriesMeasure (Set.Ici k) := measure_mono hsub
    _ = ∑' m : ℕ, geomSeriesMeasure ({m + k} : Set ℕ) := by
        rw [hIci_eq, measure_iUnion hdisj fun _ ↦ MeasurableSet.of_discrete]
    _ = ∑' m : ℕ, (2 : ℝ≥0∞)⁻¹ ^ (m + k + 1) := by
        refine tsum_congr fun m ↦ geomSeriesMeasure_singleton (m + k)

/-- The finite-prefix sequence `evenPrefix` is `geomContent`-Cauchy. -/
theorem isMuCauchy_evenPrefix : IsMuCauchy geomContent evenPrefix := by
  rw [isMuCauchy_iff]
  let hΩ := isSetAlgebra_finiteOrCofinite ℕ
  have hsum : Tendsto (fun p : ℕ × ℕ ↦
      caratheodoryOuterMeasure hΩ geomContent (evenPrefix p.1 ∆ evenNaturals) +
        caratheodoryOuterMeasure hΩ geomContent (evenPrefix p.2 ∆ evenNaturals)) atTop (𝓝 0) := by
    rw [← prod_atTop_atTop_eq]
    simpa only [Function.comp_def, add_zero] using
      (tendsto_evenPrefix_symmDiff.comp tendsto_fst).add
        (tendsto_evenPrefix_symmDiff.comp tendsto_snd)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ ↦ zero_le) fun p ↦ ?_
  have hmem : evenPrefix p.1 ∆ evenPrefix p.2 ∈ finiteOrCofinite ℕ :=
    hΩ.union_mem (hΩ.sdiff_mem (evenPrefix_mem p.1) (evenPrefix_mem p.2))
      (hΩ.sdiff_mem (evenPrefix_mem p.2) (evenPrefix_mem p.1))
  rw [← caratheodoryOuterMeasure_eq hΩ geomContent_isSigmaSubadditive hmem]
  refine (measure_mono (symmDiff_triangle (evenPrefix p.1) evenNaturals (evenPrefix p.2))).trans ?_
  rw [symmDiff_comm evenNaturals (evenPrefix p.2)]
  exact measure_union_le _ _

/-- `evenNaturals` is a Cauchy limit-point set for `(finiteOrCofinite ℕ, geomContent)`. -/
theorem isCauchyLimitSet_evenNaturals :
    IsCauchyLimitSet (isSetAlgebra_finiteOrCofinite ℕ) geomContent evenNaturals :=
  (isCauchyLimitSet_iff _ _ _).mpr
    ⟨evenPrefix, evenPrefix_mem, isMuCauchy_evenPrefix, tendsto_evenPrefix_symmDiff⟩

/-- `evenNaturals` has strictly positive outer measure `(2 : ℝ≥0∞)⁻¹ ≤ ...` under `geomContent`. -/
theorem caratheodoryOuterMeasure_geomContent_evenNaturals_pos :
    0 < caratheodoryOuterMeasure (isSetAlgebra_finiteOrCofinite ℕ) geomContent evenNaturals := by
  rw [caratheodoryOuterMeasure_geomContent_eq]
  have hsub : ({0} : Set ℕ) ⊆ evenNaturals := by
    intro n hn
    rw [mem_singleton_iff] at hn
    rw [hn, mem_evenNaturals_iff]
    exact ⟨0, rfl⟩
  have hpos : (0 : ℝ≥0∞) < geomSeriesMeasure ({0} : Set ℕ) := by
    rw [geomSeriesMeasure_singleton]
    exact ENNReal.pow_pos (ENNReal.inv_pos.mpr (by simp)) _
  exact lt_of_lt_of_le hpos (measure_mono hsub)

/-- The `Filter.limsup` of `evenPrefix` is `evenNaturals`. -/
theorem limsup_evenPrefix_eq_evenNaturals :
    Filter.limsup (fun k ↦ evenPrefix k) atTop = evenNaturals := by
  ext n
  rw [Filter.mem_limsup_iff_frequently_mem, Filter.frequently_atTop, mem_evenNaturals_iff]
  refine ⟨fun h ↦ ?_, fun hn N ↦ ⟨max N (n + 1), le_max_left _ _, ?_⟩⟩
  · obtain ⟨k, _, hk⟩ := h 0
    exact ((mem_evenPrefix_iff k n).mp hk).2
  · exact (mem_evenPrefix_iff _ n).mpr ⟨lt_of_lt_of_le (Nat.lt_succ_self n) (le_max_right _ _), hn⟩

/-- Joint intended-domain non-vacuity and strict-enlargement witness for the main isomorphism and
isometry theorems on `(ℕ, finiteOrCofinite ℕ, geomContent)`. -/
theorem geom_intended_domain_witness :
    let hΩ := isSetAlgebra_finiteOrCofinite ℕ
    let hσ := geomContent_isSigmaSubadditive
    let E : SetAlgebraCompletion hΩ geomContent :=
      completionMk hΩ geomContent evenPrefix_mem isMuCauchy_evenPrefix
    let hCara : (caratheodoryOuterMeasure hΩ geomContent).IsCaratheodory evenNaturals :=
      isCaratheodory_of_isCauchyLimitSet isCauchyLimitSet_evenNaturals
    evenNaturals ∉ finiteOrCofinite ℕ ∧
      IsCauchyLimitSet hΩ geomContent evenNaturals ∧
      (caratheodoryOuterMeasure hΩ geomContent).IsCaratheodory evenNaturals ∧
      0 < caratheodoryOuterMeasure hΩ geomContent evenNaturals ∧
      completionIsometricCauchyLimit hΩ geomContent hσ E =
        CauchyLimitQuotient.mk hΩ geomContent evenNaturals isCauchyLimitSet_evenNaturals ∧
      completionOrderIsoCauchyLimit hΩ geomContent hσ E =
        CauchyLimitQuotient.mk hΩ geomContent evenNaturals isCauchyLimitSet_evenNaturals ∧
      completionOrderIsoMeasureAlgebra hΩ geomContent hσ E =
        @MeasureAlgebra.mk ℕ (caratheodoryOuterMeasure hΩ geomContent).caratheodory
          (caratheodoryExtensionMeasure hΩ geomContent hσ) evenNaturals hCara ∧
      completionIsometricMeasureAlgebra hΩ geomContent hσ E =
        @MeasureAlgebra.mk ℕ (caratheodoryOuterMeasure hΩ geomContent).caratheodory
          (caratheodoryExtensionMeasure hΩ geomContent hσ) evenNaturals hCara ∧
      IsSigmaAlgebraIso completionSigmaUnion
        (@MeasureAlgebra.cSup ℕ (caratheodoryOuterMeasure hΩ geomContent).caratheodory
          (caratheodoryExtensionMeasure hΩ geomContent hσ) ℕ _)
        (completionOrderIsoMeasureAlgebra hΩ geomContent hσ) := by
  intro hΩ hσ E hCara
  have hlim : Filter.limsup (fun k ↦ evenPrefix (id k)) atTop = evenNaturals :=
    limsup_evenPrefix_eq_evenNaturals
  have ht_lim : Tendsto (fun n ↦ caratheodoryOuterMeasure hΩ geomContent
      (evenPrefix n ∆ Filter.limsup (fun k ↦ evenPrefix (id k)) atTop))
      atTop (𝓝 0) := by
    simpa only [hlim] using tendsto_evenPrefix_symmDiff
  have hq : completionToQuotient hΩ geomContent E =
      CauchyLimitQuotient.mk hΩ geomContent evenNaturals isCauchyLimitSet_evenNaturals := by
    dsimp [E]
    rw [completionToQuotient_completionMk hΩ geomContent evenPrefix_mem
      isMuCauchy_evenPrefix ht_lim, CauchyLimitQuotient.mk_eq_mk_iff, hlim]
    simp
  refine ⟨not_mem_finiteOrCofinite_evenNaturals, isCauchyLimitSet_evenNaturals, hCara,
    caratheodoryOuterMeasure_geomContent_evenNaturals_pos, ?_, ?_, ?_, ?_, ?_⟩
  · rw [completionIsometricCauchyLimit_apply, hq]
  · rw [completionOrderIsoCauchyLimit_apply, hq]
  · rw [completionOrderIsoMeasureAlgebra_apply, hq,
      cauchyLimitQuotientOrderIsoMeasureAlgebra_apply_mk]
  · rw [completionIsometricMeasureAlgebra_apply, hq,
      cauchyLimitQuotientOrderIsoMeasureAlgebra_apply_mk]
  · exact isSigmaAlgebraIso_completionToMeasureAlgebra hΩ geomContent hσ

/-! ### 4. Positive and Negative Sanity Checks -/

/-- Negative sanity check for `SymmDiffNull`: `{0}` and `∅` are not `SymmDiffNull`-equivalent
under `geomContent`. -/
theorem not_symmDiffNull_singleton_zero_empty :
    ¬ SymmDiffNull (isSetAlgebra_finiteOrCofinite ℕ) geomContent ({0} : Set ℕ) ∅ := by
  rw [symmDiffNull_iff, ← Set.bot_eq_empty, symmDiff_bot, caratheodoryOuterMeasure_geomContent_eq,
    geomSeriesMeasure_singleton]
  exact (ENNReal.pow_pos (ENNReal.inv_pos.mpr (by simp)) _).ne'

/-- Negative sanity check for `IsMuCauchy`: the alternating sequence `n ↦ if Even n then {0} else ∅`
lies in `finiteOrCofinite ℕ` at every index but is not `geomContent`-Cauchy. -/
theorem not_isMuCauchy_altSingleton :
    let B : ℕ → Set ℕ := fun n ↦ if Even n then ({0} : Set ℕ) else ∅
    (∀ n, B n ∈ finiteOrCofinite ℕ) ∧ ¬ IsMuCauchy geomContent B := by
  intro B
  refine ⟨fun n ↦ ?_, fun hBc ↦ ?_⟩
  · rw [mem_finiteOrCofinite_iff]
    by_cases hn : Even n <;> simp [B, hn]
  · rw [isMuCauchy_iff] at hBc
    have hmem : Iio ((2 : ℝ≥0∞)⁻¹) ∈ 𝓝 (0 : ℝ≥0∞) :=
      Iio_mem_nhds (ENNReal.inv_pos.mpr (by simp))
    obtain ⟨⟨M, K⟩, hMK⟩ := Filter.eventually_atTop.mp (hBc hmem)
    let m : ℕ := 2 * max M K
    let k : ℕ := 2 * max M K + 1
    have hm_even : Even m := ⟨max M K, by ring⟩
    have hk_odd : ¬ Even k := fun ⟨r, hr⟩ ↦ by omega
    have hlt := hMK (m, k) ⟨le_trans (le_max_left M K) (by omega),
      le_trans (le_max_right M K) (by omega)⟩
    change geomContent (B m ∆ B k) < (2 : ℝ≥0∞)⁻¹ at hlt
    have hBm : B m = ({0} : Set ℕ) := by simp [B, hm_even]
    have hBk : B k = ∅ := by simp [B, hk_odd]
    rw [hBm, hBk, ← Set.bot_eq_empty, symmDiff_bot, geomContent_apply,
      geomSeriesMeasure_singleton, pow_one] at hlt
    exact lt_irrefl _ hlt

/-- Positive sanity check for `completionMk`: shifting `evenPrefix` by `1` represents the same
element of `SetAlgebraCompletion` as `evenPrefix`. -/
theorem completionMk_evenPrefix_shift :
    let hΩ := isSetAlgebra_finiteOrCofinite ℕ
    completionMk hΩ geomContent evenPrefix_mem isMuCauchy_evenPrefix =
      completionMk hΩ geomContent (fun k ↦ evenPrefix_mem (k + 1))
        (isMuCauchy_evenPrefix.comp_tendsto (tendsto_add_atTop_nat 1)) := by
  intro hΩ
  rw [completionMk_eq_iff]
  exact (isMuCauchy_evenPrefix.tendsto_subseq (tendsto_add_atTop_nat 1)).congr fun k ↦ by
    rw [symmDiff_comm]

end Papers.arxiv_0803_1749
