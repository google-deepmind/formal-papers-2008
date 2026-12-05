module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guy Berger, "Non-Standard Analysis,
   Multiplication of Schwartz Distributions and Delta-Like Solution of Hopf's Equation",
   arXiv:0809.4322, https://arxiv.org/abs/0809.4322. Original paper copyright (c) 2008 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.ModelTheory.Saturation.CountablyIncomplete
public import PaperLib.Order.Filter.Stationary
public import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Finset.Basic
import Mathlib.Order.Zorn

/-!
# Filters and Ultrafilters

Formalization of Section 3 ("Filters and Ultrafilters") of Guy Berger,
"Non-Standard Analysis, Multiplication of Schwartz Distributions and Delta-Like Solution of Hopf's
Equation" (`arXiv:0809.4322v1`). We relate the set-family presentation of filters, free filters,
countably incomplete filters, and maximal filters (ultrafilters) to Mathlib's `Filter` and
`Ultrafilter` and PaperLib's `Filter.IsFree` and `Filter.IsCountablyIncomplete`, formalize the
fixed and Fréchet filter examples on `ℕ`, and prove existence of free ultrafilters extending free
filters via Zorn's Lemma.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_0809_4322

open Filter Set

/-! ## Set-Family Filters and Equivalence with Proper Mathlib Filters -/

/-- A nonempty family `ℱ : Set (Set I)` of subsets of `I` is a filter on `I` if it is upward
closed (`F1`), closed under binary intersections (`F2`), and does not contain `∅` (`F3`). -/
@[expose] def IsSetFilter {I : Type*} (ℱ : Set (Set I)) : Prop :=
  ℱ.Nonempty ∧
    (∀ {A B : Set I}, A ∈ ℱ → A ⊆ B → B ∈ ℱ) ∧
    (∀ {A B : Set I}, A ∈ ℱ → B ∈ ℱ → A ∩ B ∈ ℱ) ∧
    ∅ ∉ ℱ

lemma isSetFilter_def {I : Type*} (ℱ : Set (Set I)) :
    IsSetFilter ℱ = (ℱ.Nonempty ∧
      (∀ {A B : Set I}, A ∈ ℱ → A ⊆ B → B ∈ ℱ) ∧
      (∀ {A B : Set I}, A ∈ ℱ → B ∈ ℱ → A ∩ B ∈ ℱ) ∧
      ∅ ∉ ℱ) :=
  rfl

lemma isSetFilter_iff {I : Type*} {ℱ : Set (Set I)} :
    IsSetFilter ℱ ↔ ℱ.Nonempty ∧
      (∀ {A B : Set I}, A ∈ ℱ → A ⊆ B → B ∈ ℱ) ∧
      (∀ {A B : Set I}, A ∈ ℱ → B ∈ ℱ → A ∩ B ∈ ℱ) ∧
      ∅ ∉ ℱ :=
  Iff.rfl

lemma IsSetFilter.nonempty {I : Type*} {ℱ : Set (Set I)} (hℱ : IsSetFilter ℱ) :
    ℱ.Nonempty :=
  hℱ.1

lemma IsSetFilter.mem_of_subset {I : Type*} {ℱ : Set (Set I)} (hℱ : IsSetFilter ℱ)
    {A B : Set I} (hA : A ∈ ℱ) (hAB : A ⊆ B) :
    B ∈ ℱ :=
  hℱ.2.1 hA hAB

lemma IsSetFilter.inter_mem {I : Type*} {ℱ : Set (Set I)} (hℱ : IsSetFilter ℱ)
    {A B : Set I} (hA : A ∈ ℱ) (hB : B ∈ ℱ) :
    A ∩ B ∈ ℱ :=
  hℱ.2.2.1 hA hB

lemma IsSetFilter.empty_notMem {I : Type*} {ℱ : Set (Set I)} (hℱ : IsSetFilter ℱ) :
    ∅ ∉ ℱ :=
  hℱ.2.2.2

/-- Immediate consequence `(i)`: the whole index set `Set.univ` belongs to every filter `ℱ`. -/
theorem IsSetFilter.univ_mem {I : Type*} {ℱ : Set (Set I)} (hℱ : IsSetFilter ℱ) :
    Set.univ ∈ ℱ := by
  obtain ⟨A, hA⟩ := hℱ.nonempty
  exact hℱ.mem_of_subset hA (Set.subset_univ A)

/-- Immediate consequence `(ii)` (indexed `Finset` form): any finite intersection of members of a
filter `ℱ` belongs to `ℱ`. -/
theorem IsSetFilter.biInter_finset_mem {I : Type*} {ℱ : Set (Set I)} (hℱ : IsSetFilter ℱ)
    (s : Finset (Set I)) (hs : ∀ A ∈ s, A ∈ ℱ) :
    (⋂ A ∈ s, A) ∈ ℱ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using hℱ.univ_mem
  | @insert A s _ ih =>
    rw [Finset.set_biInter_insert]
    exact hℱ.inter_mem (hs A (Finset.mem_insert_self A s))
      (ih fun B hB ↦ hs B (Finset.mem_insert_of_mem hB))

/-- Immediate consequence `(ii)` (finite subfamily form): `⋂₀ S ∈ ℱ` for every finite `S ⊆ ℱ`. -/
theorem IsSetFilter.sInter_mem_of_finite {I : Type*} {ℱ : Set (Set I)} (hℱ : IsSetFilter ℱ)
    {S : Set (Set I)} (hS : S.Finite) (hSℱ : S ⊆ ℱ) :
    ⋂₀ S ∈ ℱ := by
  have hEq : ⋂₀ S = ⋂ A ∈ hS.toFinset, A := by
    ext x
    simp
  rw [hEq]
  exact hℱ.biInter_finset_mem hS.toFinset fun A hA ↦ hSℱ (hS.mem_toFinset.mp hA)

/-- Immediate consequence `(iii)`: if `A ∈ ℱ`, then `Aᶜ ∉ ℱ`. -/
theorem IsSetFilter.compl_notMem {I : Type*} {ℱ : Set (Set I)} (hℱ : IsSetFilter ℱ)
    {A : Set I} (hA : A ∈ ℱ) :
    Aᶜ ∉ ℱ := by
  intro hAc
  have h := hℱ.inter_mem hA hAc
  rw [Set.inter_compl_self] at h
  exact hℱ.empty_notMem h

/-- View a set-theoretic filter `ℱ` on `I` as a Mathlib `Filter I`. -/
@[expose] def IsSetFilter.toFilter {I : Type*} {ℱ : Set (Set I)} (hℱ : IsSetFilter ℱ) :
    Filter I where
  sets := ℱ
  univ_sets := hℱ.univ_mem
  sets_of_superset hA hAB := hℱ.mem_of_subset hA hAB
  inter_sets hA hB := hℱ.inter_mem hA hB

@[simp]
lemma IsSetFilter.mem_toFilter_iff {I : Type*} {ℱ : Set (Set I)} (hℱ : IsSetFilter ℱ)
    {A : Set I} :
    A ∈ hℱ.toFilter ↔ A ∈ ℱ :=
  Iff.rfl

theorem IsSetFilter.toFilter_neBot {I : Type*} {ℱ : Set (Set I)} (hℱ : IsSetFilter ℱ) :
    hℱ.toFilter.NeBot :=
  Filter.neBot_iff.mpr fun hBot ↦
    hℱ.empty_notMem (show ∅ ∈ hℱ.toFilter from hBot ▸ Filter.mem_bot)

theorem isSetFilter_sets {I : Type*} {F : Filter I} (hF : F.NeBot) :
    IsSetFilter F.sets :=
  ⟨⟨Set.univ, F.univ_sets⟩, F.sets_of_superset, F.inter_sets, F.empty_notMem⟩

/-- Canonical equivalence between set-theoretic filters on `I` and proper Mathlib filters
`{F : Filter I // F.NeBot}`. -/
@[expose] def setFilterEquivProperFilter (I : Type*) :
    {ℱ : Set (Set I) // IsSetFilter ℱ} ≃ {F : Filter I // F.NeBot} where
  toFun ℱ := ⟨ℱ.2.toFilter, ℱ.2.toFilter_neBot⟩
  invFun F := ⟨F.1.sets, isSetFilter_sets F.2⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext (Filter.ext fun _ ↦ Iff.rfl)

@[simp]
lemma setFilterEquivProperFilter_apply {I : Type*} (ℱ : {ℱ : Set (Set I) // IsSetFilter ℱ}) :
    (setFilterEquivProperFilter I ℱ : Filter I) = ℱ.2.toFilter :=
  rfl

@[simp]
lemma setFilterEquivProperFilter_symm_apply {I : Type*} (F : {F : Filter I // F.NeBot}) :
    ((setFilterEquivProperFilter I).symm F : Set (Set I)) = F.1.sets :=
  rfl

/-! ## Free Filters and Countably Incomplete Filters -/

/-- A set family `ℱ : Set (Set I)` is a free filter (`F4`) when `⋂₀ ℱ = ∅`. -/
@[expose] def IsFreeSetFilter {I : Type*} (ℱ : Set (Set I)) : Prop :=
  ⋂₀ ℱ = ∅

lemma isFreeSetFilter_def {I : Type*} (ℱ : Set (Set I)) :
    IsFreeSetFilter ℱ = (⋂₀ ℱ = ∅) :=
  rfl

lemma isFreeSetFilter_iff {I : Type*} {ℱ : Set (Set I)} :
    IsFreeSetFilter ℱ ↔ ⋂₀ ℱ = ∅ :=
  Iff.rfl

/-- For any `F : Filter I`, `⋂₀ F.sets = ∅` holds if and only if `F ≤ Filter.cofinite`. -/
theorem sInter_sets_eq_empty_iff_le_cofinite {I : Type*} (F : Filter I) :
    ⋂₀ F.sets = ∅ ↔ F ≤ Filter.cofinite := by
  constructor
  · intro hEmpty A hA
    have hAc : Aᶜ.Finite := hA
    have hChoice : ∀ x : I, ∃ S : Set I, x ∈ Aᶜ → S ∈ F ∧ x ∉ S := by
      intro x
      by_cases hx : x ∈ Aᶜ
      · by_contra! hall
        have hxMem : x ∈ ⋂₀ F.sets := Set.mem_sInter.mpr fun S hSF ↦ (hall S).2 hSF
        rw [hEmpty] at hxMem
        exact hxMem
      · exact ⟨Set.univ, fun h ↦ absurd h hx⟩
    choose S hS using hChoice
    classical
    have hbiInter : ∀ s : Finset I, (∀ y ∈ s, S y ∈ F) → (⋂ y ∈ s, S y) ∈ F := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        intro _
        simp
      | @insert x s _ ih =>
        intro hs
        rw [Finset.set_biInter_insert]
        exact F.inter_sets (hs x (Finset.mem_insert_self x s))
          (ih fun y hy ↦ hs y (Finset.mem_insert_of_mem hy))
    have hTF : (⋂ x ∈ hAc.toFinset, S x) ∈ F :=
      hbiInter hAc.toFinset fun y hy ↦ (hS y (hAc.mem_toFinset.mp hy)).1
    refine F.sets_of_superset hTF fun y hy ↦ ?_
    by_contra hyA
    have hyAc : y ∈ Aᶜ := hyA
    have hySy : y ∈ S y :=
      (Set.mem_iInter₂.mp hy) y (hAc.mem_toFinset.mpr hyAc)
    exact (hS y hyAc).2 hySy
  · intro hle
    rw [Set.eq_empty_iff_forall_notMem]
    intro x hx
    have hComp : ({x} : Set I)ᶜ ∈ Filter.cofinite := by
      simp [Filter.mem_cofinite]
    have hxMem : x ∈ ({x} : Set I)ᶜ := Set.mem_sInter.mp hx ({x} : Set I)ᶜ (hle hComp)
    exact hxMem (Set.mem_singleton x)

/-- A proper filter `F : Filter I` satisfies `IsFreeSetFilter F.sets` if and only if
`F.IsFree`. -/
theorem isFreeSetFilter_sets_iff_isFree {I : Type*} {F : Filter I} [F.NeBot] :
    IsFreeSetFilter F.sets ↔ F.IsFree := by
  rw [isFreeSetFilter_iff, sInter_sets_eq_empty_iff_le_cofinite, Filter.isFree_iff]
  exact ⟨fun h ↦ ⟨inferInstance, h⟩, fun h ↦ h.2⟩

theorem isFreeSetFilter_iff_toFilter_isFree {I : Type*} {ℱ : Set (Set I)}
    (hℱ : IsSetFilter ℱ) :
    IsFreeSetFilter ℱ ↔ hℱ.toFilter.IsFree :=
  @isFreeSetFilter_sets_iff_isFree I hℱ.toFilter hℱ.toFilter_neBot

/-- Any index type carrying a free set-theoretic filter is necessarily infinite. -/
theorem IsFreeSetFilter.infinite {I : Type*} {ℱ : Set (Set I)}
    (hℱ : IsSetFilter ℱ) (hfree : IsFreeSetFilter ℱ) :
    Infinite I :=
  ((isFreeSetFilter_iff_toFilter_isFree hℱ).mp hfree).infinite

/-- A set family `ℱ : Set (Set I)` satisfies `(F5)` (countably incomplete via a decreasing chain)
if there exists an antitone sequence `S : ℕ → Set I` with `S 0 = Set.univ`, `∀ n, S n ∈ ℱ`, and
`⋂ n, S n = ∅`. -/
@[expose] def IsCountablyIncompleteSeq {I : Type*} (ℱ : Set (Set I)) : Prop :=
  ∃ S : ℕ → Set I, S 0 = Set.univ ∧ Antitone S ∧ (∀ n : ℕ, S n ∈ ℱ) ∧ ⋂ n : ℕ, S n = ∅

lemma isCountablyIncompleteSeq_def {I : Type*} (ℱ : Set (Set I)) :
    IsCountablyIncompleteSeq ℱ =
      (∃ S : ℕ → Set I, S 0 = Set.univ ∧ Antitone S ∧ (∀ n : ℕ, S n ∈ ℱ) ∧ ⋂ n : ℕ, S n = ∅) :=
  rfl

lemma isCountablyIncompleteSeq_iff {I : Type*} {ℱ : Set (Set I)} :
    IsCountablyIncompleteSeq ℱ ↔
      ∃ S : ℕ → Set I, S 0 = Set.univ ∧ Antitone S ∧ (∀ n : ℕ, S n ∈ ℱ) ∧ ⋂ n : ℕ, S n = ∅ :=
  Iff.rfl

/-- Immediate consequence `(iv)`: every countably incomplete set filter is free. -/
theorem IsCountablyIncompleteSeq.isFreeSetFilter {I : Type*} {ℱ : Set (Set I)}
    (h : IsCountablyIncompleteSeq ℱ) :
    IsFreeSetFilter ℱ := by
  obtain ⟨S, -, -, hSℱ, hInter⟩ := h
  rw [isFreeSetFilter_iff, Set.eq_empty_iff_forall_notMem]
  intro x hx
  have hx' : x ∈ ⋂ n : ℕ, S n := Set.mem_iInter.mpr fun n ↦ Set.mem_sInter.mp hx (S n) (hSℱ n)
  rw [hInter] at hx'
  exact hx'

theorem IsCountablyIncompleteSeq.toFilter_isCountablyIncomplete {I : Type*} {ℱ : Set (Set I)}
    (hℱ : IsSetFilter ℱ) (h : IsCountablyIncompleteSeq ℱ) :
    hℱ.toFilter.IsCountablyIncomplete := by
  obtain ⟨S, -, -, hSℱ, hInter⟩ := h
  rw [Filter.isCountablyIncomplete_iff]
  refine ⟨Set.range S, Set.countable_range S, ?_, ?_⟩
  · rintro _ ⟨n, rfl⟩
    exact hSℱ n
  · rw [Set.sInter_range, hInter]
    exact hℱ.empty_notMem

/-- For an ultrafilter `U : Ultrafilter I`, `(F5)` on `(U : Filter I).sets` is equivalent to
`U.toFilter.IsCountablyIncomplete`. -/
theorem Ultrafilter.isCountablyIncompleteSeq_iff_isCountablyIncomplete {I : Type*}
    (U : Ultrafilter I) :
    IsCountablyIncompleteSeq (U : Filter I).sets ↔ U.toFilter.IsCountablyIncomplete := by
  constructor
  · intro h
    obtain ⟨S, -, -, hSU, hInter⟩ := h
    rw [Filter.isCountablyIncomplete_iff]
    refine ⟨Set.range S, Set.countable_range S, ?_, ?_⟩
    · rintro _ ⟨n, rfl⟩
      exact hSU n
    · rw [Set.sInter_range, hInter]
      exact U.empty_notMem
  · intro h
    obtain ⟨S, hAnti, hSU, hInter⟩ :=
      Ultrafilter.isCountablyIncomplete_iff_exists_antitone_seq.mp h
    let S' : ℕ → Set I := Nat.rec Set.univ (fun n _ ↦ S n)
    refine ⟨S', rfl, ?_, ?_, ?_⟩
    · intro m n hmn
      cases m with
      | zero =>
        simp [S']
      | succ m =>
        cases n with
        | zero =>
          omega
        | succ n =>
          exact hAnti (Nat.succ_le_succ_iff.mp hmn)
    · intro n
      cases n with
      | zero =>
        exact U.univ_sets
      | succ n =>
        exact hSU n
    · rw [Set.eq_empty_iff_forall_notMem]
      intro x hx
      have hx' : x ∈ ⋂ n : ℕ, S n := by
        refine Set.mem_iInter.mpr fun n ↦ ?_
        have h1 : x ∈ S' (n + 1) := Set.mem_iInter.mp hx (n + 1)
        simpa [S'] using h1
      rw [hInter] at hx'
      exact hx'

/-! ## Ultrafilters and Characterization Theorem -/

/-- A set family `𝒰 : Set (Set I)` is an ultrafilter (maximal filter) on `I` if it is a filter
on `I` and no filter `ℱ` on `I` properly contains `𝒰`. -/
@[expose] def IsMaximalSetFilter {I : Type*} (𝒰 : Set (Set I)) : Prop :=
  IsSetFilter 𝒰 ∧ ∀ ℱ : Set (Set I), IsSetFilter ℱ → 𝒰 ⊆ ℱ → ℱ = 𝒰

lemma isMaximalSetFilter_def {I : Type*} (𝒰 : Set (Set I)) :
    IsMaximalSetFilter 𝒰 =
      (IsSetFilter 𝒰 ∧ ∀ ℱ : Set (Set I), IsSetFilter ℱ → 𝒰 ⊆ ℱ → ℱ = 𝒰) :=
  rfl

lemma isMaximalSetFilter_iff {I : Type*} {𝒰 : Set (Set I)} :
    IsMaximalSetFilter 𝒰 ↔
      IsSetFilter 𝒰 ∧ ∀ ℱ : Set (Set I), IsSetFilter ℱ → 𝒰 ⊆ ℱ → ℱ = 𝒰 :=
  Iff.rfl

lemma IsMaximalSetFilter.isSetFilter {I : Type*} {𝒰 : Set (Set I)}
    (h𝒰 : IsMaximalSetFilter 𝒰) :
    IsSetFilter 𝒰 :=
  h𝒰.1

lemma IsMaximalSetFilter.eq_of_subset {I : Type*} {𝒰 ℱ : Set (Set I)}
    (h𝒰 : IsMaximalSetFilter 𝒰) (hℱ : IsSetFilter ℱ) (hsub : 𝒰 ⊆ ℱ) :
    ℱ = 𝒰 :=
  h𝒰.2 ℱ hℱ hsub

/-- Characterization of ultrafilters (`Theorem T: Ultrafilter characterization`): a filter `𝒰` on
`I` is an ultrafilter if and only if for every `A : Set I`, either `A ∈ 𝒰` or `Aᶜ ∈ 𝒰`. -/
theorem isMaximalSetFilter_iff_mem_or_compl_mem {I : Type*} {𝒰 : Set (Set I)}
    (h𝒰 : IsSetFilter 𝒰) :
    IsMaximalSetFilter 𝒰 ↔ ∀ A : Set I, A ∈ 𝒰 ∨ Aᶜ ∈ 𝒰 := by
  constructor
  · intro hMax A
    by_cases hA : A ∈ 𝒰
    · exact Or.inl hA
    · right
      by_contra hAc
      let 𝒰Hat : Set (Set I) := {X : Set I | A ∪ X ∈ 𝒰}
      have h𝒰Hat : IsSetFilter 𝒰Hat := by
        refine ⟨⟨Set.univ, ?_⟩, ?_, ?_, ?_⟩
        · change A ∪ Set.univ ∈ 𝒰
          rw [Set.union_univ]
          exact h𝒰.univ_mem
        · intro X Y hX hXY
          exact h𝒰.mem_of_subset hX (Set.union_subset_union_right A hXY)
        · intro X Y hX hY
          change A ∪ (X ∩ Y) ∈ 𝒰
          rw [Set.union_inter_distrib_left]
          exact h𝒰.inter_mem hX hY
        · intro hEmpty
          change A ∪ ∅ ∈ 𝒰 at hEmpty
          rw [Set.union_empty] at hEmpty
          exact hA hEmpty
      have hSub : 𝒰 ⊆ 𝒰Hat := fun X hX ↦ h𝒰.mem_of_subset hX Set.subset_union_right
      have hEq : 𝒰Hat = 𝒰 := hMax.eq_of_subset h𝒰Hat hSub
      have hAcHat : Aᶜ ∈ 𝒰Hat := by
        change A ∪ Aᶜ ∈ 𝒰
        rw [Set.union_compl_self]
        exact h𝒰.univ_mem
      rw [hEq] at hAcHat
      exact hAc hAcHat
  · intro hDichotomy
    refine ⟨h𝒰, fun 𝒱 h𝒱 h𝒰𝒱 ↦ Set.Subset.antisymm (fun A hA𝒱 ↦ ?_) h𝒰𝒱⟩
    by_contra hA𝒰
    rcases hDichotomy A with hA | hAc
    · exact hA𝒰 hA
    · exact h𝒱.compl_notMem hA𝒱 (h𝒰𝒱 hAc)

/-- Canonical equivalence between maximal set-theoretic filters on `I` and `Ultrafilter I`. -/
@[expose] def maximalSetFilterEquivUltrafilter (I : Type*) :
    {𝒰 : Set (Set I) // IsMaximalSetFilter 𝒰} ≃ Ultrafilter I where
  toFun 𝒰 :=
    Ultrafilter.ofComplNotMemIff 𝒰.2.isSetFilter.toFilter fun A ↦ by
      constructor
      · intro hNotAc
        by_contra hNotA
        rcases (isMaximalSetFilter_iff_mem_or_compl_mem 𝒰.2.isSetFilter).mp 𝒰.2 A with
          hA | hAc
        · exact hNotA hA
        · exact hNotAc hAc
      · intro hA hAc
        exact 𝒰.2.isSetFilter.compl_notMem hA hAc
  invFun U :=
    ⟨(U : Filter I).sets,
      (isMaximalSetFilter_iff_mem_or_compl_mem (isSetFilter_sets U.neBot)).mpr
        fun A ↦ U.mem_or_compl_mem A⟩
  left_inv _ := Subtype.ext rfl
  right_inv U := by
    apply Ultrafilter.coe_inj.mp
    ext A
    exact Iff.rfl

@[simp]
lemma maximalSetFilterEquivUltrafilter_apply_coe {I : Type*}
    (𝒰 : {𝒰 : Set (Set I) // IsMaximalSetFilter 𝒰}) :
    ((maximalSetFilterEquivUltrafilter I 𝒰 : Ultrafilter I) : Filter I) =
      𝒰.2.isSetFilter.toFilter :=
  rfl

@[simp]
lemma maximalSetFilterEquivUltrafilter_symm_apply {I : Type*} (U : Ultrafilter I) :
    ((maximalSetFilterEquivUltrafilter I).symm U : Set (Set I)) = (U : Filter I).sets :=
  rfl

/-! ## Examples: Fixed Filter and Fréchet Filter on `ℕ` -/

/-- The fixed (principal) filter on `ℕ` at `n : ℕ` (`Example E: Fixed filter`). -/
@[expose] def fixedSetFilter (n : ℕ) : Set (Set ℕ) :=
  {X : Set ℕ | n ∈ X}

lemma fixedSetFilter_def (n : ℕ) :
    fixedSetFilter n = {X : Set ℕ | n ∈ X} :=
  rfl

@[simp]
lemma mem_fixedSetFilter_iff {n : ℕ} {X : Set ℕ} :
    X ∈ fixedSetFilter n ↔ n ∈ X :=
  Iff.rfl

theorem fixedSetFilter_eq_pure_sets (n : ℕ) :
    fixedSetFilter n = (pure n : Filter ℕ).sets := by
  ext X
  simp

theorem isMaximalSetFilter_fixedSetFilter (n : ℕ) :
    IsMaximalSetFilter (fixedSetFilter n) := by
  rw [fixedSetFilter_eq_pure_sets]
  exact ((maximalSetFilterEquivUltrafilter ℕ).symm (pure n)).2

theorem maximalSetFilterEquivUltrafilter_fixedSetFilter (n : ℕ) :
    maximalSetFilterEquivUltrafilter ℕ ⟨fixedSetFilter n, isMaximalSetFilter_fixedSetFilter n⟩ =
      pure n := by
  apply Ultrafilter.coe_inj.mp
  ext X
  simp

theorem sInter_fixedSetFilter (n : ℕ) :
    ⋂₀ fixedSetFilter n = {n} := by
  ext m
  simp only [Set.mem_sInter, mem_fixedSetFilter_iff, Set.mem_singleton_iff]
  constructor
  · intro h
    exact h {n} rfl
  · rintro rfl X hX
    exact hX

theorem not_isFreeSetFilter_fixedSetFilter (n : ℕ) :
    ¬ IsFreeSetFilter (fixedSetFilter n) := by
  rw [isFreeSetFilter_iff, sInter_fixedSetFilter]
  exact Set.singleton_ne_empty n

theorem not_isFree_pure_nat (n : ℕ) :
    ¬ (pure n : Filter ℕ).IsFree :=
  Filter.not_isFree_pure n

/-- The Fréchet filter of cofinite subsets of `ℕ` (`Example E: Frechet filter`). -/
@[expose] def frechetSetFilter : Set (Set ℕ) :=
  (Filter.cofinite : Filter ℕ).sets

lemma frechetSetFilter_def :
    frechetSetFilter = (Filter.cofinite : Filter ℕ).sets :=
  rfl

@[simp]
lemma mem_frechetSetFilter_iff {A : Set ℕ} :
    A ∈ frechetSetFilter ↔ Aᶜ.Finite :=
  Iff.rfl

theorem isSetFilter_frechetSetFilter :
    IsSetFilter frechetSetFilter :=
  isSetFilter_sets (inferInstance : (Filter.cofinite : Filter ℕ).NeBot)

theorem isFree_frechetFilter :
    (Filter.cofinite : Filter ℕ).IsFree :=
  Filter.isFree_cofinite_nat

theorem isFreeSetFilter_frechetSetFilter :
    IsFreeSetFilter frechetSetFilter :=
  isFreeSetFilter_sets_iff_isFree.mpr isFree_frechetFilter

theorem iInter_compl_singleton_eq_empty :
    (⋂ n : ℕ, ({n} : Set ℕ)ᶜ) = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro k hk
  exact (Set.mem_iInter.mp hk k) (Set.mem_singleton k)

theorem isCountablyIncompleteSeq_frechetSetFilter :
    IsCountablyIncompleteSeq frechetSetFilter := by
  refine ⟨fun n ↦ (Finset.range n : Set ℕ)ᶜ, ?_, ?_, ?_, ?_⟩
  · simp
  · intro m n hmn
    exact Set.compl_subset_compl.mpr (Finset.coe_subset.mpr (Finset.range_mono hmn))
  · intro n
    rw [mem_frechetSetFilter_iff, compl_compl]
    exact Finset.finite_toSet (Finset.range n)
  · rw [Set.eq_empty_iff_forall_notMem]
    intro k hk
    have hk' := Set.mem_iInter.mp hk (k + 1)
    simp at hk'

theorem even_notMem_frechetSetFilter :
    {k : ℕ | Even k} ∉ frechetSetFilter := by
  rw [mem_frechetSetFilter_iff]
  intro hFin
  have hInf : ({k : ℕ | Even k}ᶜ).Infinite :=
    Set.infinite_of_injective_forall_mem
      (fun a b hab ↦ by omega)
      (fun n (hEven : Even (2 * n + 1)) ↦ by obtain ⟨r, hr⟩ := hEven; omega)
  exact hInf hFin

theorem compl_even_notMem_frechetSetFilter :
    ({k : ℕ | Even k})ᶜ ∉ frechetSetFilter := by
  rw [mem_frechetSetFilter_iff, compl_compl]
  intro hFin
  have hInf : ({k : ℕ | Even k}).Infinite :=
    Set.infinite_of_injective_forall_mem
      (fun a b hab ↦ by omega)
      (fun n ↦ ⟨n, two_mul n⟩)
  exact hInf hFin

theorem not_isMaximalSetFilter_frechetSetFilter :
    ¬ IsMaximalSetFilter frechetSetFilter := by
  rw [isMaximalSetFilter_iff_mem_or_compl_mem isSetFilter_frechetSetFilter]
  push Not
  exact ⟨{k : ℕ | Even k}, even_notMem_frechetSetFilter, compl_even_notMem_frechetSetFilter⟩

/-! ## Existence of Free Ultrafilters -/

/-- Existence of a free ultrafilter extending any free filter
(`Theorem T: Ultrafilter existence`), proved directly via Zorn's Lemma on the family of filters
containing `ℱ`. -/
theorem exists_free_maximalSetFilter_of_free {I : Type*} {ℱ : Set (Set I)}
    (hℱ : IsSetFilter ℱ) (hfree : IsFreeSetFilter ℱ) :
    ∃ 𝒰 : Set (Set I), IsMaximalSetFilter 𝒰 ∧ ℱ ⊆ 𝒰 ∧ IsFreeSetFilter 𝒰 := by
  let 𝒮 : Set (Set (Set I)) := {𝒢 : Set (Set I) | IsSetFilter 𝒢 ∧ ℱ ⊆ 𝒢}
  have hChain : ∀ ℳ ⊆ 𝒮, IsChain (· ⊆ ·) ℳ → ℳ.Nonempty → ∃ ub ∈ 𝒮, ∀ M ∈ ℳ, M ⊆ ub := by
    intro ℳ hℳ𝒮 hChain ⟨M₀, hM₀⟩
    refine ⟨⋃₀ ℳ, ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩, fun M hM ↦ Set.subset_sUnion_of_mem hM⟩
    · obtain ⟨A, hA⟩ := (hℳ𝒮 hM₀).1.nonempty
      exact ⟨A, Set.mem_sUnion_of_mem hA hM₀⟩
    · intro A B hA hAB
      obtain ⟨M, hM, hAM⟩ := Set.mem_sUnion.mp hA
      exact Set.mem_sUnion_of_mem ((hℳ𝒮 hM).1.mem_of_subset hAM hAB) hM
    · intro A B hA hB
      obtain ⟨M₁, hM₁, hAM₁⟩ := Set.mem_sUnion.mp hA
      obtain ⟨M₂, hM₂, hBM₂⟩ := Set.mem_sUnion.mp hB
      rcases hChain.total hM₁ hM₂ with h12 | h21
      · exact Set.mem_sUnion_of_mem ((hℳ𝒮 hM₂).1.inter_mem (h12 hAM₁) hBM₂) hM₂
      · exact Set.mem_sUnion_of_mem ((hℳ𝒮 hM₁).1.inter_mem hAM₁ (h21 hBM₂)) hM₁
    · intro hEmpty
      obtain ⟨M, hM, hEmptyM⟩ := Set.mem_sUnion.mp hEmpty
      exact (hℳ𝒮 hM).1.empty_notMem hEmptyM
    · exact (hℳ𝒮 hM₀).2.trans (Set.subset_sUnion_of_mem hM₀)
  obtain ⟨𝒰, hℱ𝒰, hMax⟩ := zorn_subset_nonempty 𝒮 hChain ℱ ⟨hℱ, Subset.rfl⟩
  have h𝒰𝒮 : 𝒰 ∈ 𝒮 := hMax.prop
  refine ⟨𝒰, ⟨h𝒰𝒮.1, fun 𝒢 h𝒢 h𝒰𝒢 ↦ ?_⟩, hℱ𝒰, ?_⟩
  · exact (hMax.eq_of_le ⟨h𝒢, hℱ𝒰.trans h𝒰𝒢⟩ h𝒰𝒢).symm
  · rw [isFreeSetFilter_iff, Set.eq_empty_iff_forall_notMem]
    intro x hx
    have hx' : x ∈ ⋂₀ ℱ := Set.sInter_subset_sInter hℱ𝒰 hx
    rw [isFreeSetFilter_iff.mp hfree] at hx'
    exact hx'

/-- Canonical `Filter` / `Ultrafilter` form of `Theorem T: Ultrafilter existence`: every free
filter `F : Filter I` refines to a free ultrafilter `U : Ultrafilter I`. -/
theorem exists_free_ultrafilter_of_free {I : Type*} {F : Filter I} (hF : F.IsFree) :
    ∃ U : Ultrafilter I, (U : Filter I) ≤ F ∧ U.IsFree := by
  have : F.NeBot := hF.neBot
  obtain ⟨U, hUF⟩ := Ultrafilter.exists_le F
  exact ⟨U, hUF, (Ultrafilter.isFree_iff_coe_isFree U).mpr (hF.of_le hUF)⟩

end Papers.arxiv_0809_4322
