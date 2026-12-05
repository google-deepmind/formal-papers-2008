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

public import PaperLib.MeasureTheory.Measure.MeasureAlgebra
public import Papers.arxiv_0803_1749.Defs

import TauCeti.MeasureTheory.OuterMeasure.BorelCantelli
import TauCeti.MeasureTheory.OuterMeasure.SymmDiff

/-!
# Cauchy Limit-Point Sets, Carathéodory Extension, and Quotient Measure Algebra

This file develops the Cauchy limit-point characterization of Carathéodory-measurable sets from
Jun Tanaka, *An isomorphism between the completion of an algebra and its Caratheodory Extension*
(`arXiv:0803.1749v1`, `2008-03-12`), together with the Boolean, metric, and countable-join
identification between the quotient of Cauchy limit sets and the measure algebra of the
Carathéodory extension.

## Main declarations

* `Papers.«arxiv-0803.1749».exists_strictMono_tendsto_limsup`: every `μ`-Cauchy sequence in
  `Ω` has a strictly increasing fast subsequence `B ∘ f` (`n < f n`) whose `limsup` is both a
  `caratheodoryOuterMeasure`-limit of `B` and `SymmDiffNull`-equivalent to its `liminf`.
* `Papers.«arxiv-0803.1749».IsCauchyLimitSet`: the class of subsets `S : Set X` obtained as
  `caratheodoryOuterMeasure`-limits of `μ`-Cauchy sequences in `Ω`, with closure under Boolean
  operations, `SymmDiffNull`, `limsup` limits, and convergence of `(μ (B n)).toReal`.
* `Papers.«arxiv-0803.1749».isCaratheodory_of_isCauchyLimitSet`,
  `Papers.«arxiv-0803.1749».isCauchyLimitSet_of_isCaratheodory`,
  `Papers.«arxiv-0803.1749».isCauchyLimitSet_iff_isCaratheodory`: equivalence between
  `IsCauchyLimitSet` and Carathéodory measurability for `caratheodoryOuterMeasure` (unconditional
  in the forward direction, and under `μ.IsSigmaSubadditive` and `μ Set.univ ≠ ∞` in the reverse
  direction).
* `Papers.«arxiv-0803.1749».cauchyLimitMeasurableSpace`,
  `Papers.«arxiv-0803.1749».cauchyLimitMeasurableSpace_eq_caratheodory`,
  `Papers.«arxiv-0803.1749».caratheodoryExtensionMeasure`: the σ-algebra of Cauchy limit
  sets and the Carathéodory extension measure `μ.measureCaratheodory`.
* `Papers.«arxiv-0803.1749».CauchyLimitQuotient`,
  `Papers.«arxiv-0803.1749».cauchyLimitSigmaUnion`,
  `Papers.«arxiv-0803.1749».cauchyLimitQuotientOrderIsoMeasureAlgebra`,
  `Papers.«arxiv-0803.1749».cauchyLimitQuotientIsometricMeasureAlgebra`: the quotient
  Boolean algebra and metric space of `IsCauchyLimitSet` modulo null symmetric difference, its
  countable union operation, and its order isomorphism and isometry equivalence with
  `MeasureTheory.MeasureAlgebra` of the Carathéodory extension.

## Source correspondence

* `main.tex` (`arXiv:0803.1749v1`), Section 1 (Introduction, lines
  56, 62, 80): `IsCauchyLimitSet`, `exists_strictMono_tendsto_limsup`,
  `tendsto_measure_of_isCauchyLimitSet`, `isCaratheodory_of_isCauchyLimitSet`,
  `isCauchyLimitSet_of_isCaratheodory`, `isCauchyLimitSet_iff_isCaratheodory`,
  `cauchyLimitMeasurableSpace`, and `caratheodoryExtensionMeasure`.
* `main.tex`, Section 1 (line 82), Section 2 (lines 123–129,
  156–200, 249–288), and Section 3 (line 294): `CauchyLimitQuotient`, `cauchyLimitSigmaUnion`,
  `cauchyLimitQuotientOrderIsoMeasureAlgebra`, `cauchyLimitQuotientIsometricMeasureAlgebra`, and
  `cauchyLimitQuotientOrderIsoMeasureAlgebra_sigmaUnion`.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal symmDiff Topology

namespace Papers.arxiv_0803_1749

variable {X : Type*} {Ω : Set (Set X)}

/-! ### Private Set and Outer-Measure Helpers -/

private lemma symmDiff_mem_algebra (hΩ : IsSetAlgebra Ω) {A B : Set X}
    (hA : A ∈ Ω) (hB : B ∈ Ω) : A ∆ B ∈ Ω :=
  hΩ.union_mem (hΩ.sdiff_mem hA hB) (hΩ.sdiff_mem hB hA)

private lemma inter_symmDiff_inter_subset {A₁ A₂ B₁ B₂ : Set X} :
    (A₁ ∩ A₂) ∆ (B₁ ∩ B₂) ⊆ A₁ ∆ B₁ ∪ A₂ ∆ B₂ := fun _ hx ↦ by
  simp only [mem_symmDiff, mem_union, mem_inter_iff] at hx ⊢; tauto

private lemma sdiff_symmDiff_sdiff_subset {A₁ A₂ B₁ B₂ : Set X} :
    (A₁ \ A₂) ∆ (B₁ \ B₂) ⊆ A₁ ∆ B₁ ∪ A₂ ∆ B₂ := fun _ hx ↦ by
  simp only [mem_symmDiff, mem_union, Set.mem_sdiff] at hx ⊢; tauto

private lemma symmDiff_symmDiff_symmDiff_subset {A₁ A₂ B₁ B₂ : Set X} :
    (A₁ ∆ A₂) ∆ (B₁ ∆ B₂) ⊆ A₁ ∆ B₁ ∪ A₂ ∆ B₂ := fun _ hx ↦ by
  simp only [mem_symmDiff, mem_union] at hx ⊢; tauto

private lemma isCaratheodory_of_symmDiff_null {m : OuterMeasure X} {L S : Set X}
    (hL : m.IsCaratheodory L) (hLS : m (L ∆ S) = 0) : m.IsCaratheodory S := by
  have h1 : m.IsCaratheodory (L \ S) :=
    OuterMeasure.isCaratheodory_of_measure_eq_zero m (measure_mono_null subset_union_left hLS)
  have h2 : m.IsCaratheodory (S \ L) :=
    OuterMeasure.isCaratheodory_of_measure_eq_zero m (measure_mono_null subset_union_right hLS)
  have hS : S = (L \ (L \ S)) ∪ (S \ L) := by
    ext x
    simp only [mem_union, Set.mem_sdiff]
    tauto
  rw [hS]
  exact OuterMeasure.isCaratheodory_union _ (OuterMeasure.isCaratheodory_sdiff _ hL h1) h2

/-! ### 1. Fast-Subsequence `limsup` Convergence -/

/-- Every `μ`-Cauchy sequence `B : ℕ → Set X` in `Ω` admits a strictly increasing subsequence
`B ∘ f` with `n < f n` such that `caratheodoryOuterMeasure hΩ μ (B n ∆ limsup (B ∘ f) atTop) → 0`
and `limsup (B ∘ f) atTop` is `SymmDiffNull`-equivalent to `liminf (B ∘ f) atTop`. -/
theorem exists_strictMono_tendsto_limsup (hΩ : IsSetAlgebra Ω) (μ : AddContent ℝ≥0∞ Ω)
    {B : ℕ → Set X} (hB : ∀ n, B n ∈ Ω) (hBc : IsMuCauchy μ B) :
    ∃ f : ℕ → ℕ, StrictMono f ∧ (∀ n, n < f n) ∧
      Tendsto (fun n ↦ caratheodoryOuterMeasure hΩ μ
        (B n ∆ Filter.limsup (fun k ↦ B (f k)) atTop)) atTop (𝓝 0) ∧
      SymmDiffNull hΩ μ (Filter.limsup (fun k ↦ B (f k)) atTop)
        (Filter.liminf (fun k ↦ B (f k)) atTop) := by
  have hN_ex : ∀ k : ℕ, ∃ N : ℕ, ∀ m n, N ≤ m → N ≤ n →
      μ (B m ∆ B n) ≤ (2 : ℝ≥0∞)⁻¹ ^ (k + 1) := by
    intro k
    have hmem : Iio ((2 : ℝ≥0∞)⁻¹ ^ (k + 1)) ∈ 𝓝 (0 : ℝ≥0∞) :=
      Iio_mem_nhds (ENNReal.pow_pos (ENNReal.inv_pos.mpr (by simp)) _)
    obtain ⟨⟨M, K⟩, hMK⟩ := Filter.eventually_atTop.mp ((isMuCauchy_iff μ B).mp hBc hmem)
    exact ⟨max M K, fun m n hm hn ↦
      (hMK (m, n) ⟨(le_max_left M K).trans hm, (le_max_right M K).trans hn⟩).le⟩
  choose N hN using hN_ex
  let f : ℕ → ℕ := Nat.rec (max 1 (N 0)) fun k prev ↦ max (prev + 1) (N (k + 1))
  have hf_succ : ∀ k, f k < f (k + 1) := fun k ↦
    Nat.lt_of_lt_of_le (Nat.lt_succ_self (f k)) (le_max_left _ _)
  have hf_mono : StrictMono f := strictMono_nat_of_lt_succ hf_succ
  have hf_gt : ∀ n, n < f n := by
    intro n
    induction n with
    | zero => exact Nat.lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    | succ n ih => exact Nat.lt_of_le_of_lt ih (hf_succ n)
  have hN_le : ∀ k, N k ≤ f k := fun k ↦ by
    cases k with
    | zero => exact le_max_right _ _
    | succ k => exact le_max_right _ _
  have hstep : ∀ k, caratheodoryOuterMeasure hΩ μ (B (f (k + 1)) ∆ B (f k)) ≤
      (2 : ℝ≥0∞)⁻¹ ^ (k + 1) := fun k ↦
    (caratheodoryOuterMeasure_le_of_mem hΩ μ (symmDiff_mem_algebra hΩ (hB _) (hB _))).trans
      (hN k (f (k + 1)) (f k) ((hN_le k).trans (hf_succ k).le) (hN_le k))
  have hsum_geom : ∑' k : ℕ, (2 : ℝ≥0∞)⁻¹ ^ (k + 1) = 1 := by
    simp_rw [pow_succ', ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two]
    exact ENNReal.inv_mul_cancel (by simp) (by simp)
  have hsum_ne_top : ∑' k, caratheodoryOuterMeasure hΩ μ (B (f (k + 1)) ∆ B (f k)) ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top ((tsum_le_tsum hstep).trans_eq hsum_geom)
  let L : Set X := Filter.limsup (fun k ↦ B (f k)) atTop
  let I : Set X := Filter.liminf (fun k ↦ B (f k)) atTop
  have hLI : SymmDiffNull hΩ μ L I := by
    rw [symmDiffNull_iff_ae_eq]
    have hae := TauCeti.MeasureTheory.ae_eventually_mem_iff_mem_liminf
      (μ := caratheodoryOuterMeasure hΩ μ) (s := fun k ↦ B (f k)) hsum_ne_top
    filter_upwards [hae] with x hx
    refine ⟨fun hL ↦ ?_, fun hI ↦ ?_⟩
    · obtain ⟨k, hk, hiff⟩ := ((mem_limsup_iff_frequently_mem.mp hL).and_eventually hx).exists
      exact hiff.mp hk
    · exact mem_limsup_iff_frequently_mem.mpr (hx.mono fun k hk ↦ hk.mpr hI).frequently
  have hsub_tail : ∀ n, B (f n) ∆ L ⊆ ⋃ k : ℕ, B (f (k + n + 1)) ∆ B (f (k + n)) := by
    intro n x hx
    by_contra hnot
    have hstep_x : ∀ k : ℕ, x ∈ B (f (k + n)) ↔ x ∈ B (f n) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have hnotk : x ∉ B (f (k + n + 1)) ∆ B (f (k + n)) := fun hmem ↦
          hnot (mem_iUnion.mpr ⟨k, hmem⟩)
        rw [mem_symmDiff, Nat.add_right_comm k n 1] at hnotk
        exact ⟨fun h ↦ ih.mp (by tauto), fun h ↦ by have := ih.mpr h; tauto⟩
    have hiff_L : x ∈ L ↔ x ∈ B (f n) := by
      rw [mem_limsup_iff_frequently_mem, frequently_atTop]
      refine ⟨fun h ↦ ?_, fun h a ↦ ⟨max a n, le_max_left _ _, ?_⟩⟩
      · obtain ⟨m, hm, hxm⟩ := h n
        have hmn : (m - n) + n = m := Nat.sub_add_cancel hm
        exact (hstep_x (m - n)).mp (by rwa [hmn])
      · have han : (max a n - n) + n = max a n := Nat.sub_add_cancel (le_max_right _ _)
        have hmem : x ∈ B (f ((max a n - n) + n)) := (hstep_x (max a n - n)).mpr h
        rwa [han] at hmem
    rw [mem_symmDiff] at hx
    tauto
  have htail_bound : ∀ n, caratheodoryOuterMeasure hΩ μ (B (f n) ∆ L) ≤
      ∑' k : ℕ, (2 : ℝ≥0∞)⁻¹ ^ ((k + n) + 1) := fun n ↦
    (measure_mono (hsub_tail n)).trans <|
      (measure_iUnion_le _).trans <| tsum_le_tsum fun k ↦ hstep (k + n)
  have hbound : ∀ n, caratheodoryOuterMeasure hΩ μ (B n ∆ L) ≤
      μ (B (f n) ∆ B n) + ∑' k : ℕ, (2 : ℝ≥0∞)⁻¹ ^ ((k + n) + 1) := fun n ↦ by
    have htri : B n ∆ L ⊆ B n ∆ B (f n) ∪ B (f n) ∆ L := symmDiff_triangle _ _ _
    refine (measure_mono htri).trans <| (measure_union_le _ _).trans ?_
    refine add_le_add ?_ (htail_bound n)
    rw [symmDiff_comm (B n) (B (f n))]
    exact caratheodoryOuterMeasure_le_of_mem hΩ μ (symmDiff_mem_algebra hΩ (hB _) (hB _))
  have htend_sub : Tendsto (fun n ↦ μ (B (f n) ∆ B n)) atTop (𝓝 0) :=
    hBc.tendsto_subseq hf_mono.tendsto_atTop
  have htend_tail : Tendsto (fun n ↦ ∑' k : ℕ, (2 : ℝ≥0∞)⁻¹ ^ ((k + n) + 1)) atTop (𝓝 0) := by
    have hne : ∑' k : ℕ, (2 : ℝ≥0∞)⁻¹ ^ (k + 1) ≠ ∞ := hsum_geom ▸ ENNReal.one_ne_top
    simpa only [Nat.add_right_comm] using ENNReal.tendsto_sum_nat_add
      (fun k : ℕ ↦ (2 : ℝ≥0∞)⁻¹ ^ (k + 1)) hne
  have htend_sum : Tendsto (fun n ↦ μ (B (f n) ∆ B n) +
      ∑' k : ℕ, (2 : ℝ≥0∞)⁻¹ ^ ((k + n) + 1)) atTop (𝓝 0) := by
    simpa only [add_zero] using htend_sub.add htend_tail
  exact ⟨f, hf_mono, hf_gt,
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend_sum
      (fun _ ↦ zero_le) hbound, hLI⟩

/-! ### 2. Cauchy Limit-Point Sets `IsCauchyLimitSet` -/

/-- A subset `S : Set X` is a Cauchy limit-point set (`IsCauchyLimitSet hΩ μ S`) if there exists a
`μ`-Cauchy sequence `B : ℕ → Set X` in `Ω` such that
`caratheodoryOuterMeasure hΩ μ (B n ∆ S) → 0`. -/
@[expose] def IsCauchyLimitSet (hΩ : IsSetAlgebra Ω) (μ : AddContent ℝ≥0∞ Ω) (S : Set X) : Prop :=
  ∃ B : ℕ → Set X, (∀ n, B n ∈ Ω) ∧ IsMuCauchy μ B ∧
    Tendsto (fun n ↦ caratheodoryOuterMeasure hΩ μ (B n ∆ S)) atTop (𝓝 0)

/-- Definitional unfolding of `Papers.«arxiv-0803.1749».IsCauchyLimitSet`. -/
theorem isCauchyLimitSet_def (hΩ : IsSetAlgebra Ω) (μ : AddContent ℝ≥0∞ Ω) (S : Set X) :
    IsCauchyLimitSet hΩ μ S =
      (∃ B : ℕ → Set X, (∀ n, B n ∈ Ω) ∧ IsMuCauchy μ B ∧
        Tendsto (fun n ↦ caratheodoryOuterMeasure hΩ μ (B n ∆ S)) atTop (𝓝 0)) := rfl

/-- Defining characterization of `Papers.«arxiv-0803.1749».IsCauchyLimitSet`. -/
@[grind =] theorem isCauchyLimitSet_iff (hΩ : IsSetAlgebra Ω) (μ : AddContent ℝ≥0∞ Ω)
    (S : Set X) :
    IsCauchyLimitSet hΩ μ S ↔
      ∃ B : ℕ → Set X, (∀ n, B n ∈ Ω) ∧ IsMuCauchy μ B ∧
        Tendsto (fun n ↦ caratheodoryOuterMeasure hΩ μ (B n ∆ S)) atTop (𝓝 0) := Iff.rfl

/-- Every set `S ∈ Ω` is a Cauchy limit-point set. -/
theorem isCauchyLimitSet_of_mem (hΩ : IsSetAlgebra Ω) (μ : AddContent ℝ≥0∞ Ω)
    {S : Set X} (hS : S ∈ Ω) : IsCauchyLimitSet hΩ μ S :=
  ⟨fun _ ↦ S, fun _ ↦ hS, isMuCauchy_const μ S, by simp⟩

/-- The empty set is a Cauchy limit-point set. -/
theorem isCauchyLimitSet_empty (hΩ : IsSetAlgebra Ω) (μ : AddContent ℝ≥0∞ Ω) :
    IsCauchyLimitSet hΩ μ ∅ :=
  isCauchyLimitSet_of_mem hΩ μ hΩ.empty_mem

/-- The ambient space `Set.univ` is a Cauchy limit-point set. -/
theorem isCauchyLimitSet_univ (hΩ : IsSetAlgebra Ω) (μ : AddContent ℝ≥0∞ Ω) :
    IsCauchyLimitSet hΩ μ Set.univ :=
  isCauchyLimitSet_of_mem hΩ μ hΩ.univ_mem

private lemma isCauchyLimitSet_binop {hΩ : IsSetAlgebra Ω} {μ : AddContent ℝ≥0∞ Ω}
    {S T : Set X} {op : Set X → Set X → Set X}
    (hop_mem : ∀ {A B}, A ∈ Ω → B ∈ Ω → op A B ∈ Ω)
    (hop_cauchy : ∀ {A B : ℕ → Set X},
      (∀ n, A n ∈ Ω) → IsMuCauchy μ A → (∀ n, B n ∈ Ω) → IsMuCauchy μ B →
      IsMuCauchy μ (fun n ↦ op (A n) (B n)))
    (hop_sub : ∀ A₁ A₂ B₁ B₂ : Set X, op A₁ B₁ ∆ op A₂ B₂ ⊆ A₁ ∆ A₂ ∪ B₁ ∆ B₂)
    (hS : IsCauchyLimitSet hΩ μ S) (hT : IsCauchyLimitSet hΩ μ T) :
    IsCauchyLimitSet hΩ μ (op S T) := by
  obtain ⟨A, hA, hAc, htA⟩ := (isCauchyLimitSet_iff hΩ μ S).mp hS
  obtain ⟨B, hB, hBc, htB⟩ := (isCauchyLimitSet_iff hΩ μ T).mp hT
  refine ⟨fun n ↦ op (A n) (B n), fun n ↦ hop_mem (hA n) (hB n),
    hop_cauchy hA hAc hB hBc, ?_⟩
  have hsum : Tendsto (fun n ↦ caratheodoryOuterMeasure hΩ μ (A n ∆ S) +
      caratheodoryOuterMeasure hΩ μ (B n ∆ T)) atTop (𝓝 0) := by
    simpa only [add_zero] using htA.add htB
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ ↦ zero_le) fun n ↦ (measure_mono (hop_sub (A n) S (B n) T)).trans (measure_union_le _ _)

namespace IsCauchyLimitSet

/-- `IsCauchyLimitSet` is closed under complementation. -/
theorem compl {hΩ : IsSetAlgebra Ω} {μ : AddContent ℝ≥0∞ Ω} {S : Set X}
    (hS : IsCauchyLimitSet hΩ μ S) : IsCauchyLimitSet hΩ μ Sᶜ := by
  obtain ⟨B, hB, hBc, ht⟩ := (isCauchyLimitSet_iff hΩ μ S).mp hS
  refine ⟨fun n ↦ (B n)ᶜ, fun n ↦ hΩ.compl_mem (hB n), hBc.compl, ?_⟩
  simpa only [compl_symmDiff_compl] using ht

/-- `IsCauchyLimitSet` is closed under binary union. -/
theorem union {hΩ : IsSetAlgebra Ω} {μ : AddContent ℝ≥0∞ Ω} {S T : Set X}
    (hS : IsCauchyLimitSet hΩ μ S) (hT : IsCauchyLimitSet hΩ μ T) :
    IsCauchyLimitSet hΩ μ (S ∪ T) :=
  isCauchyLimitSet_binop (fun hA hB ↦ hΩ.union_mem hA hB)
    (fun hA hAc hB hBc ↦ hAc.union hΩ hA hB hBc)
    (fun _ _ _ _ ↦ Set.union_symmDiff_union_subset) hS hT

/-- `IsCauchyLimitSet` is closed under binary intersection. -/
theorem inter {hΩ : IsSetAlgebra Ω} {μ : AddContent ℝ≥0∞ Ω} {S T : Set X}
    (hS : IsCauchyLimitSet hΩ μ S) (hT : IsCauchyLimitSet hΩ μ T) :
    IsCauchyLimitSet hΩ μ (S ∩ T) :=
  isCauchyLimitSet_binop (fun hA hB ↦ hΩ.inter_mem hA hB)
    (fun hA hAc hB hBc ↦ hAc.inter hΩ hA hB hBc)
    (fun _ _ _ _ ↦ inter_symmDiff_inter_subset) hS hT

/-- `IsCauchyLimitSet` is closed under set difference. -/
theorem sdiff {hΩ : IsSetAlgebra Ω} {μ : AddContent ℝ≥0∞ Ω} {S T : Set X}
    (hS : IsCauchyLimitSet hΩ μ S) (hT : IsCauchyLimitSet hΩ μ T) :
    IsCauchyLimitSet hΩ μ (S \ T) :=
  isCauchyLimitSet_binop (fun hA hB ↦ hΩ.sdiff_mem hA hB)
    (fun hA hAc hB hBc ↦ hAc.sdiff hΩ hA hB hBc)
    (fun _ _ _ _ ↦ sdiff_symmDiff_sdiff_subset) hS hT

/-- `IsCauchyLimitSet` is closed under symmetric difference. -/
theorem symmDiff {hΩ : IsSetAlgebra Ω} {μ : AddContent ℝ≥0∞ Ω} {S T : Set X}
    (hS : IsCauchyLimitSet hΩ μ S) (hT : IsCauchyLimitSet hΩ μ T) :
    IsCauchyLimitSet hΩ μ (S ∆ T) :=
  isCauchyLimitSet_binop (fun hA hB ↦ symmDiff_mem_algebra hΩ hA hB)
    (fun hA hAc hB hBc ↦ hAc.symmDiff hΩ hA hB hBc)
    (fun _ _ _ _ ↦ symmDiff_symmDiff_symmDiff_subset) hS hT

/-- `IsCauchyLimitSet` is invariant under `SymmDiffNull` equivalence. -/
theorem of_symmDiffNull {hΩ : IsSetAlgebra Ω} {μ : AddContent ℝ≥0∞ Ω} {S T : Set X}
    (hS : IsCauchyLimitSet hΩ μ S) (hST : SymmDiffNull hΩ μ S T) :
    IsCauchyLimitSet hΩ μ T := by
  obtain ⟨B, hB, hBc, ht⟩ := (isCauchyLimitSet_iff hΩ μ S).mp hS
  refine ⟨B, hB, hBc, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ ↦ zero_le) fun n ↦ ?_⟩
  calc caratheodoryOuterMeasure hΩ μ (B n ∆ T)
      ≤ caratheodoryOuterMeasure hΩ μ (B n ∆ S ∪ S ∆ T) := measure_mono (symmDiff_triangle _ _ _)
    _ ≤ caratheodoryOuterMeasure hΩ μ (B n ∆ S) + caratheodoryOuterMeasure hΩ μ (S ∆ T) :=
        measure_union_le _ _
    _ = caratheodoryOuterMeasure hΩ μ (B n ∆ S) := by
        rw [(symmDiffNull_iff hΩ μ S T).mp hST, add_zero]

end IsCauchyLimitSet

/-- If `B : ℕ → Set X` is a `μ`-Cauchy sequence in `Ω` and `B n ∆ limsup (B ∘ f) atTop` tends to
`0` in `caratheodoryOuterMeasure`, then `limsup (B ∘ f) atTop` lies in `IsCauchyLimitSet hΩ μ`. -/
theorem isCauchyLimitSet_limsup (hΩ : IsSetAlgebra Ω) (μ : AddContent ℝ≥0∞ Ω)
    {B : ℕ → Set X} (hB : ∀ n, B n ∈ Ω) (hBc : IsMuCauchy μ B) {f : ℕ → ℕ}
    (ht : Tendsto (fun n ↦ caratheodoryOuterMeasure hΩ μ
      (B n ∆ Filter.limsup (fun k ↦ B (f k)) atTop)) atTop (𝓝 0)) :
    IsCauchyLimitSet hΩ μ (Filter.limsup (fun k ↦ B (f k)) atTop) :=
  ⟨B, hB, hBc, ht⟩

/-- When `μ` is σ-subadditive and finite on `Set.univ`, any sequence `B` in `Ω` converging to `S`
in `caratheodoryOuterMeasure hΩ μ (B n ∆ S)` satisfies
`(μ (B n)).toReal → (caratheodoryOuterMeasure hΩ μ S).toReal`. -/
theorem tendsto_measure_of_isCauchyLimitSet (hΩ : IsSetAlgebra Ω) {μ : AddContent ℝ≥0∞ Ω}
    (hσ : μ.IsSigmaSubadditive) (hμ : μ Set.univ ≠ ∞) {S : Set X} {B : ℕ → Set X}
    (hB : ∀ n, B n ∈ Ω)
    (ht : Tendsto (fun n ↦ caratheodoryOuterMeasure hΩ μ (B n ∆ S)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (μ (B n)).toReal) atTop
      (𝓝 (caratheodoryOuterMeasure hΩ μ S).toReal) := by
  have ht_real : Tendsto (fun n ↦ (caratheodoryOuterMeasure hΩ μ (B n ∆ S)).toReal)
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht
  refine tendsto_iff_dist_tendsto_zero.mpr <|
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht_real (fun _ ↦ dist_nonneg)
      fun n ↦ ?_
  rw [Real.dist_eq, ← caratheodoryOuterMeasure_eq hΩ hσ (hB n)]
  exact TauCeti.MeasureTheory.abs_toReal_sub_le_toReal_symmDiff
    (caratheodoryOuterMeasure_ne_top hΩ hμ _) (caratheodoryOuterMeasure_ne_top hΩ hμ _)

/-! ### 3. Carathéodory Extension Equivalence -/

/-- Unconditional forward direction: every Cauchy limit-point set is Carathéodory-measurable with
respect to `caratheodoryOuterMeasure hΩ μ`. -/
theorem isCaratheodory_of_isCauchyLimitSet {hΩ : IsSetAlgebra Ω} {μ : AddContent ℝ≥0∞ Ω}
    {S : Set X} (hS : IsCauchyLimitSet hΩ μ S) :
    (caratheodoryOuterMeasure hΩ μ).IsCaratheodory S := by
  obtain ⟨B, hB, hBc, htS⟩ := (isCauchyLimitSet_iff hΩ μ S).mp hS
  obtain ⟨f, _, _, htL, _⟩ := exists_strictMono_tendsto_limsup hΩ μ hB hBc
  let L : Set X := Filter.limsup (fun k ↦ B (f k)) atTop
  have hLS : caratheodoryOuterMeasure hΩ μ (L ∆ S) = 0 := by
    have ht_sum : Tendsto (fun n ↦ caratheodoryOuterMeasure hΩ μ (B n ∆ L) +
        caratheodoryOuterMeasure hΩ μ (B n ∆ S)) atTop (𝓝 0) := by
      simpa only [add_zero] using htL.add htS
    refine nonpos_iff_eq_zero.mp (ge_of_tendsto ht_sum (Eventually.of_forall fun n ↦ ?_))
    calc caratheodoryOuterMeasure hΩ μ (L ∆ S)
        ≤ caratheodoryOuterMeasure hΩ μ (L ∆ B n ∪ B n ∆ S) :=
          measure_mono (symmDiff_triangle _ _ _)
      _ ≤ caratheodoryOuterMeasure hΩ μ (L ∆ B n) + caratheodoryOuterMeasure hΩ μ (B n ∆ S) :=
          measure_union_le _ _
      _ = caratheodoryOuterMeasure hΩ μ (B n ∆ L) + caratheodoryOuterMeasure hΩ μ (B n ∆ S) := by
          rw [symmDiff_comm]
  have hL_meas : MeasurableSet[MeasurableSpace.generateFrom Ω] L := by
    change MeasurableSet[MeasurableSpace.generateFrom Ω] (Filter.limsup (fun k ↦ B (f k)) atTop)
    rw [Filter.limsup_eq_iInf_iSup_of_nat']
    exact MeasurableSet.iInter fun n ↦ MeasurableSet.iUnion fun k ↦
      MeasurableSpace.measurableSet_generateFrom (hB _)
  have hL_cara : (caratheodoryOuterMeasure hΩ μ).IsCaratheodory L := by
    rw [caratheodoryOuterMeasure_def]
    exact AddContent.isCaratheodory_inducedOuterMeasure hΩ.isSetRing.isSetSemiring μ L hL_meas
  exact isCaratheodory_of_symmDiff_null hL_cara hLS

/-- Reverse direction under σ-subadditivity and `μ Set.univ ≠ ∞`: every Carathéodory-measurable
set for `caratheodoryOuterMeasure hΩ μ` is a Cauchy limit-point set. -/
theorem isCauchyLimitSet_of_isCaratheodory (hΩ : IsSetAlgebra Ω) (μ : AddContent ℝ≥0∞ Ω)
    (hσ : μ.IsSigmaSubadditive) (hμ : μ Set.univ ≠ ∞) {S : Set X}
    (hS : (caratheodoryOuterMeasure hΩ μ).IsCaratheodory S) :
    IsCauchyLimitSet hΩ μ S := by
  have hmS_ne : caratheodoryOuterMeasure hΩ μ S ≠ ∞ := caratheodoryOuterMeasure_ne_top hΩ hμ S
  have happrox : ∀ n : ℕ, ∃ Bn : Set X, Bn ∈ Ω ∧
      caratheodoryOuterMeasure hΩ μ (Bn ∆ S) ≤
        ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ + ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
    intro n
    have hε : ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)
    have hlt : caratheodoryOuterMeasure hΩ μ S <
        caratheodoryOuterMeasure hΩ μ S + ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ :=
      ENNReal.lt_add_right hmS_ne hε
    nth_rw 1 [caratheodoryOuterMeasure_eq_iInf] at hlt
    simp only [iInf_lt_iff] at hlt
    obtain ⟨t, ht, hSt, htsum⟩ := hlt
    have htsum_lt_top : ∑' i, μ (t i) < ∞ :=
      lt_trans htsum (ENNReal.add_lt_top.mpr ⟨hmS_ne.lt_top, by simp⟩)
    have htail : Tendsto (fun k ↦ ∑' i, μ (t (i + k))) atTop (𝓝 0) :=
      ENNReal.tendsto_sum_nat_add (fun i ↦ μ (t i)) htsum_lt_top.ne
    have hmem_nhds : Iio (((n + 1 : ℕ) : ℝ≥0∞)⁻¹) ∈ 𝓝 (0 : ℝ≥0∞) :=
      Iio_mem_nhds (ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _))
    obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (htail hmem_nhds)
    let Bn : Set X := ⋃ i ∈ Finset.range K, t i
    have hBn_mem : Bn ∈ Ω := hΩ.biUnion_mem (Finset.range K) fun i _ ↦ ht i
    let T : Set X := ⋃ i, t i
    have hBnT : Bn ⊆ T := iUnion₂_subset fun i _ ↦ subset_iUnion t i
    have hT_split : caratheodoryOuterMeasure hΩ μ S + caratheodoryOuterMeasure hΩ μ (T \ S) =
        caratheodoryOuterMeasure hΩ μ T := by
      have hsplit := (hS T).symm
      rwa [inter_eq_self_of_subset_right hSt] at hsplit
    have hT_le : caratheodoryOuterMeasure hΩ μ T ≤ ∑' i, μ (t i) :=
      (measure_iUnion_le _).trans <| tsum_le_tsum fun i ↦
        caratheodoryOuterMeasure_le_of_mem hΩ μ (ht i)
    have hTS_lt : caratheodoryOuterMeasure hΩ μ (T \ S) < ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
      have hadd_lt : caratheodoryOuterMeasure hΩ μ S + caratheodoryOuterMeasure hΩ μ (T \ S) <
          caratheodoryOuterMeasure hΩ μ S + ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ :=
        hT_split.symm ▸ hT_le.trans_lt htsum
      exact (ENNReal.add_lt_add_iff_left hmS_ne).mp hadd_lt
    have hBnS : caratheodoryOuterMeasure hΩ μ (Bn \ S) ≤ ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ :=
      (measure_mono (sdiff_subset_sdiff_left hBnT)).trans hTS_lt.le
    have hSBn_sub : S \ Bn ⊆ ⋃ i : ℕ, t (i + K) := by
      intro x hx
      obtain ⟨i, hxi⟩ := mem_iUnion.mp (hSt hx.1)
      have hik : K ≤ i := by
        by_contra hlt_i
        exact hx.2 (mem_biUnion (Finset.mem_range.mpr (Nat.lt_of_not_le hlt_i)) hxi)
      have hsub_add : (i - K) + K = i := Nat.sub_add_cancel hik
      exact mem_iUnion.mpr ⟨i - K, by rwa [hsub_add]⟩
    have hSBn : caratheodoryOuterMeasure hΩ μ (S \ Bn) ≤ ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
      refine (measure_mono hSBn_sub).trans ?_
      refine (measure_iUnion_le _).trans ?_
      refine (tsum_le_tsum fun i ↦
        caratheodoryOuterMeasure_le_of_mem hΩ μ (ht (i + K))).trans ?_
      exact (hK K le_rfl).le
    refine ⟨Bn, hBn_mem, ?_⟩
    exact (measure_union_le (Bn \ S) (S \ Bn)).trans (add_le_add hBnS hSBn)
  choose B hB hB_bound using happrox
  have ht_inv : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ≥0∞)⁻¹) atTop (𝓝 0) :=
    ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
  have ht_two : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ + ((n + 1 : ℕ) : ℝ≥0∞)⁻¹)
      atTop (𝓝 0) := by
    simpa only [add_zero] using ht_inv.add ht_inv
  have htS : Tendsto (fun n ↦ caratheodoryOuterMeasure hΩ μ (B n ∆ S)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht_two
      (fun _ ↦ zero_le) hB_bound
  have hBc : IsMuCauchy μ B := by
    rw [isMuCauchy_iff]
    have ht_prod : Tendsto (fun p : ℕ × ℕ ↦ caratheodoryOuterMeasure hΩ μ (B p.1 ∆ S) +
        caratheodoryOuterMeasure hΩ μ (B p.2 ∆ S)) atTop (𝓝 0) := by
      rw [← prod_atTop_atTop_eq]
      simpa only [Function.comp_def, add_zero] using
        (htS.comp tendsto_fst).add (htS.comp tendsto_snd)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht_prod
      (fun _ ↦ zero_le) fun p ↦ ?_
    rw [← caratheodoryOuterMeasure_eq hΩ hσ (symmDiff_mem_algebra hΩ (hB p.1) (hB p.2))]
    refine (measure_mono (symmDiff_triangle (B p.1) S (B p.2))).trans <|
      (measure_union_le _ _).trans ?_
    rw [symmDiff_comm S (B p.2)]
  exact ⟨B, hB, hBc, htS⟩

/-- Under σ-subadditivity and `μ Set.univ ≠ ∞`, `IsCauchyLimitSet hΩ μ S` holds if and only if
`S` is Carathéodory-measurable with respect to `caratheodoryOuterMeasure hΩ μ`. -/
theorem isCauchyLimitSet_iff_isCaratheodory (hΩ : IsSetAlgebra Ω) (μ : AddContent ℝ≥0∞ Ω)
    (hσ : μ.IsSigmaSubadditive) (hμ : μ Set.univ ≠ ∞) {S : Set X} :
    IsCauchyLimitSet hΩ μ S ↔ (caratheodoryOuterMeasure hΩ μ).IsCaratheodory S :=
  ⟨isCaratheodory_of_isCauchyLimitSet, isCauchyLimitSet_of_isCaratheodory hΩ μ hσ hμ⟩

/-- Under σ-subadditivity and `μ Set.univ ≠ ∞`, `IsCauchyLimitSet` is closed under countable
indexed unions. -/
theorem IsCauchyLimitSet.iUnion {hΩ : IsSetAlgebra Ω} {μ : AddContent ℝ≥0∞ Ω}
    (hσ : μ.IsSigmaSubadditive) (hμ : μ Set.univ ≠ ∞) {ι : Sort*} [Countable ι]
    {S : ι → Set X} (hS : ∀ i, IsCauchyLimitSet hΩ μ (S i)) :
    IsCauchyLimitSet hΩ μ (⋃ i, S i) := by
  rw [isCauchyLimitSet_iff_isCaratheodory hΩ μ hσ hμ]
  change MeasurableSet[(caratheodoryOuterMeasure hΩ μ).caratheodory] (⋃ i, S i)
  exact MeasurableSet.iUnion fun i ↦ isCaratheodory_of_isCauchyLimitSet (hS i)

/-- The σ-algebra on `X` whose measurable sets are the Cauchy limit-point sets
`IsCauchyLimitSet hΩ μ`. -/
@[expose, instance_reducible]
def cauchyLimitMeasurableSpace (hΩ : IsSetAlgebra Ω) (μ : AddContent ℝ≥0∞ Ω)
    (hσ : μ.IsSigmaSubadditive) (hμ : μ Set.univ ≠ ∞) : MeasurableSpace X where
  MeasurableSet' := IsCauchyLimitSet hΩ μ
  measurableSet_empty := isCauchyLimitSet_empty hΩ μ
  measurableSet_compl _ h := h.compl
  measurableSet_iUnion _ h := IsCauchyLimitSet.iUnion hσ hμ h

/-- Definitional unfolding of `Papers.«arxiv-0803.1749».cauchyLimitMeasurableSpace`. -/
theorem cauchyLimitMeasurableSpace_def (hΩ : IsSetAlgebra Ω) (μ : AddContent ℝ≥0∞ Ω)
    (hσ : μ.IsSigmaSubadditive) (hμ : μ Set.univ ≠ ∞) :
    (cauchyLimitMeasurableSpace hΩ μ hσ hμ).MeasurableSet' = IsCauchyLimitSet hΩ μ := rfl

/-- Measurability in `cauchyLimitMeasurableSpace` is `IsCauchyLimitSet`. -/
@[simp] theorem measurableSet_cauchyLimitMeasurableSpace_iff
    (hΩ : IsSetAlgebra Ω) (μ : AddContent ℝ≥0∞ Ω) (hσ : μ.IsSigmaSubadditive)
    (hμ : μ Set.univ ≠ ∞) (S : Set X) :
    MeasurableSet[cauchyLimitMeasurableSpace hΩ μ hσ hμ] S ↔ IsCauchyLimitSet hΩ μ S := Iff.rfl

/-- `cauchyLimitMeasurableSpace` coincides with the Carathéodory σ-algebra of
`caratheodoryOuterMeasure hΩ μ`. -/
theorem cauchyLimitMeasurableSpace_eq_caratheodory (hΩ : IsSetAlgebra Ω)
    (μ : AddContent ℝ≥0∞ Ω) (hσ : μ.IsSigmaSubadditive) (hμ : μ Set.univ ≠ ∞) :
    cauchyLimitMeasurableSpace hΩ μ hσ hμ = (caratheodoryOuterMeasure hΩ μ).caratheodory := by
  ext S
  exact isCauchyLimitSet_iff_isCaratheodory hΩ μ hσ hμ

/-- The Carathéodory extension measure on `(caratheodoryOuterMeasure hΩ μ).caratheodory` induced
by a σ-subadditive additive content `μ` on an algebra of sets `Ω`. -/
@[expose]
noncomputable def caratheodoryExtensionMeasure (hΩ : IsSetAlgebra Ω) (μ : AddContent ℝ≥0∞ Ω)
    (hσ : μ.IsSigmaSubadditive) :
    @Measure X (caratheodoryOuterMeasure hΩ μ).caratheodory :=
  μ.measureCaratheodory hΩ.isSetRing.isSetSemiring hσ

/-- Definitional unfolding of `Papers.«arxiv-0803.1749».caratheodoryExtensionMeasure`. -/
theorem caratheodoryExtensionMeasure_def (hΩ : IsSetAlgebra Ω) (μ : AddContent ℝ≥0∞ Ω)
    (hσ : μ.IsSigmaSubadditive) :
    caratheodoryExtensionMeasure hΩ μ hσ =
      μ.measureCaratheodory hΩ.isSetRing.isSetSemiring hσ := rfl

/-- Evaluating `caratheodoryExtensionMeasure` on any set `S : Set X` agrees with
`caratheodoryOuterMeasure hΩ μ S`. -/
@[simp, grind =] theorem caratheodoryExtensionMeasure_apply (hΩ : IsSetAlgebra Ω)
    (μ : AddContent ℝ≥0∞ Ω) (hσ : μ.IsSigmaSubadditive) (S : Set X) :
    caratheodoryExtensionMeasure hΩ μ hσ S = caratheodoryOuterMeasure hΩ μ S :=
  (AddContent.measureCaratheodory_eq_inducedOuterMeasure hΩ.isSetRing.isSetSemiring μ hσ).trans
    (congrArg (fun m : OuterMeasure X ↦ m S) (caratheodoryOuterMeasure_def hΩ μ).symm)

/-- On sets `s ∈ Ω`, `caratheodoryExtensionMeasure` coincides with `μ s`. -/
theorem caratheodoryExtensionMeasure_eq (hΩ : IsSetAlgebra Ω) (μ : AddContent ℝ≥0∞ Ω)
    (hσ : μ.IsSigmaSubadditive) {s : Set X} (hs : s ∈ Ω) :
    caratheodoryExtensionMeasure hΩ μ hσ s = μ s := by
  rw [caratheodoryExtensionMeasure_apply, caratheodoryOuterMeasure_eq hΩ hσ hs]

/-- When `μ Set.univ ≠ ∞`, `caratheodoryExtensionMeasure hΩ μ hσ` is a finite measure. -/
instance instIsFiniteMeasureCaratheodoryExtensionMeasure (hΩ : IsSetAlgebra Ω)
    (μ : AddContent ℝ≥0∞ Ω) (hσ : μ.IsSigmaSubadditive) [Fact (μ Set.univ ≠ ∞)] :
    @IsFiniteMeasure X (caratheodoryOuterMeasure hΩ μ).caratheodory
      (caratheodoryExtensionMeasure hΩ μ hσ) :=
  @IsFiniteMeasure.mk X (caratheodoryOuterMeasure hΩ μ).caratheodory
    (caratheodoryExtensionMeasure hΩ μ hσ) <| by
      rw [caratheodoryExtensionMeasure_apply]
      exact caratheodoryOuterMeasure_lt_top hΩ Fact.out Set.univ

/-! ### 4. Quotient `CauchyLimitQuotient` and Isomorphism with `MeasureAlgebra` -/

/-- Null symmetric-difference equivalence relation on Cauchy limit-point sets
`{S : Set X // IsCauchyLimitSet hΩ μ S}`. -/
@[expose] def cauchyLimitSetoid (hΩ : IsSetAlgebra Ω) (μ : AddContent ℝ≥0∞ Ω) :
    Setoid {S : Set X // IsCauchyLimitSet hΩ μ S} where
  r A B := SymmDiffNull hΩ μ A.1 B.1
  iseqv :=
    { refl := fun A ↦ SymmDiffNull.refl hΩ μ A.1
      symm := fun h ↦ h.symm
      trans := fun h1 h2 ↦ h1.trans h2 }

/-- Equivalence relation characterization for
`Papers.«arxiv-0803.1749».cauchyLimitSetoid`. -/
@[simp] theorem cauchyLimitSetoid_rel_iff (hΩ : IsSetAlgebra Ω) (μ : AddContent ℝ≥0∞ Ω)
    {A B : {S : Set X // IsCauchyLimitSet hΩ μ S}} :
    cauchyLimitSetoid hΩ μ A B ↔ SymmDiffNull hΩ μ A.1 B.1 := Iff.rfl

/-- Quotient of the Cauchy limit-point sets `IsCauchyLimitSet hΩ μ` modulo null symmetric
difference (`SymmDiffNull`). -/
@[expose] def CauchyLimitQuotient (hΩ : IsSetAlgebra Ω) (μ : AddContent ℝ≥0∞ Ω) : Type _ :=
  Quotient (cauchyLimitSetoid hΩ μ)

/-- Definitional unfolding of `Papers.«arxiv-0803.1749».CauchyLimitQuotient`. -/
theorem CauchyLimitQuotient_def (hΩ : IsSetAlgebra Ω) (μ : AddContent ℝ≥0∞ Ω) :
    CauchyLimitQuotient hΩ μ = Quotient (cauchyLimitSetoid hΩ μ) := rfl

namespace CauchyLimitQuotient

/-- Equivalence class in `CauchyLimitQuotient hΩ μ` of a Cauchy limit-point set `S`. -/
@[expose] def mk (hΩ : IsSetAlgebra Ω) (μ : AddContent ℝ≥0∞ Ω) (S : Set X)
    (hS : IsCauchyLimitSet hΩ μ S) : CauchyLimitQuotient hΩ μ :=
  Quotient.mk (cauchyLimitSetoid hΩ μ) ⟨S, hS⟩

/-- Definitional unfolding of `Papers.«arxiv-0803.1749».CauchyLimitQuotient.mk`. -/
theorem mk_def (hΩ : IsSetAlgebra Ω) (μ : AddContent ℝ≥0∞ Ω) (S : Set X)
    (hS : IsCauchyLimitSet hΩ μ S) :
    mk hΩ μ S hS = Quotient.mk (cauchyLimitSetoid hΩ μ) ⟨S, hS⟩ := rfl

/-- Induction principle for `CauchyLimitQuotient hΩ μ` along `CauchyLimitQuotient.mk`. -/
@[elab_as_elim] theorem ind {hΩ : IsSetAlgebra Ω} {μ : AddContent ℝ≥0∞ Ω}
    {motive : CauchyLimitQuotient hΩ μ → Prop}
    (h : ∀ (S : Set X) (hS : IsCauchyLimitSet hΩ μ S), motive (mk hΩ μ S hS))
    (a : CauchyLimitQuotient hΩ μ) : motive a :=
  Quotient.ind (fun S ↦ h S.1 S.2) a

private lemma ind₂ {hΩ : IsSetAlgebra Ω} {μ : AddContent ℝ≥0∞ Ω}
    {motive : CauchyLimitQuotient hΩ μ → CauchyLimitQuotient hΩ μ → Prop}
    (h : ∀ (S : Set X) (hS : IsCauchyLimitSet hΩ μ S) (T : Set X)
      (hT : IsCauchyLimitSet hΩ μ T), motive (mk hΩ μ S hS) (mk hΩ μ T hT))
    (a b : CauchyLimitQuotient hΩ μ) : motive a b :=
  Quotient.ind₂ (fun S T ↦ h S.1 S.2 T.1 T.2) a b

/-- Constructive `BooleanAlgebra` instance on `CauchyLimitQuotient hΩ μ` ordered by
`[A] ≤ [B] ↔ caratheodoryOuterMeasure hΩ μ (A \ B) = 0`. -/
instance instBooleanAlgebra (hΩ : IsSetAlgebra Ω) (μ : AddContent ℝ≥0∞ Ω) :
    BooleanAlgebra (CauchyLimitQuotient hΩ μ) where
  sup := Quotient.map₂ (fun A B ↦ ⟨A.1 ∪ B.1, A.2.union B.2⟩) fun _ _ hA _ _ hB ↦ hA.union hB
  inf := Quotient.map₂ (fun A B ↦ ⟨A.1 ∩ B.1, A.2.inter B.2⟩) fun _ _ hA _ _ hB ↦ hA.inter hB
  compl := Quotient.map (fun A ↦ ⟨A.1ᶜ, A.2.compl⟩) fun _ _ hA ↦ hA.compl
  sdiff := Quotient.map₂ (fun A B ↦ ⟨A.1 \ B.1, A.2.sdiff B.2⟩) fun _ _ hA _ _ hB ↦ hA.sdiff hB
  himp := Quotient.map₂ (fun A B ↦ ⟨B.1 ∪ A.1ᶜ, B.2.union A.2.compl⟩)
    fun _ _ hA _ _ hB ↦ hB.union hA.compl
  top := Quotient.mk (cauchyLimitSetoid hΩ μ) ⟨Set.univ, isCauchyLimitSet_univ hΩ μ⟩
  bot := Quotient.mk (cauchyLimitSetoid hΩ μ) ⟨∅, isCauchyLimitSet_empty hΩ μ⟩
  le := Quotient.lift₂ (fun A B ↦ caratheodoryOuterMeasure hΩ μ (A.1 \ B.1) = 0)
    fun _ _ _ _ hA hB ↦ congrArg (· = 0) <| measure_congr <|
      EventuallyEqSet.diff ((symmDiffNull_iff_ae_eq hΩ μ _ _).mp hA)
        ((symmDiffNull_iff_ae_eq hΩ μ _ _).mp hB)
  le_refl := Quotient.ind fun A ↦ by
    change caratheodoryOuterMeasure hΩ μ (A.1 \ A.1) = 0; simp
  le_trans q₁ q₂ q₃ := by
    induction q₁ using Quotient.ind; induction q₂ using Quotient.ind
    induction q₃ using Quotient.ind
    exact fun hAB hBC ↦ measure_mono_null (sdiff_triangle _ _ _) (measure_union_null hAB hBC)
  le_antisymm := Quotient.ind₂ fun _ _ hAB hBA ↦
    Quotient.sound ((symmDiffNull_iff hΩ μ _ _).mpr (measure_union_null hAB hBA))
  le_sup_left := Quotient.ind₂ fun A B ↦ by
    change caratheodoryOuterMeasure hΩ μ (A.1 \ (A.1 ∪ B.1)) = 0
    rw [sdiff_eq_empty.mpr subset_union_left, measure_empty]
  le_sup_right := Quotient.ind₂ fun A B ↦ by
    change caratheodoryOuterMeasure hΩ μ (B.1 \ (A.1 ∪ B.1)) = 0
    rw [sdiff_eq_empty.mpr subset_union_right, measure_empty]
  sup_le q₁ q₂ q₃ := by
    induction q₁ using Quotient.ind; induction q₂ using Quotient.ind
    induction q₃ using Quotient.ind; intro hAC hBC
    change caratheodoryOuterMeasure hΩ μ ((_ ∪ _) \ _) = 0
    rw [union_sdiff_distrib]; exact measure_union_null hAC hBC
  inf_le_left := Quotient.ind₂ fun A B ↦ by
    change caratheodoryOuterMeasure hΩ μ ((A.1 ∩ B.1) \ A.1) = 0
    rw [sdiff_eq_empty.mpr inter_subset_left, measure_empty]
  inf_le_right := Quotient.ind₂ fun A B ↦ by
    change caratheodoryOuterMeasure hΩ μ ((A.1 ∩ B.1) \ B.1) = 0
    rw [sdiff_eq_empty.mpr inter_subset_right, measure_empty]
  le_inf q₁ q₂ q₃ := by
    induction q₁ using Quotient.ind; induction q₂ using Quotient.ind
    induction q₃ using Quotient.ind; intro hAB hAC
    change caratheodoryOuterMeasure hΩ μ (_ \ (_ ∩ _)) = 0
    rw [sdiff_inter]; exact measure_union_null hAB hAC
  le_sup_inf q₁ q₂ q₃ := by
    induction q₁ using Quotient.ind; induction q₂ using Quotient.ind
    induction q₃ using Quotient.ind
    change caratheodoryOuterMeasure hΩ μ (((_ ∪ _) ∩ (_ ∪ _)) \ (_ ∪ (_ ∩ _))) = 0
    rw [← union_inter_distrib_left, Set.sdiff_self, measure_empty]
  inf_compl_le_bot := Quotient.ind fun A ↦ by
    change caratheodoryOuterMeasure hΩ μ ((A.1 ∩ A.1ᶜ) \ ∅) = 0; simp
  top_le_sup_compl := Quotient.ind fun A ↦ by
    change caratheodoryOuterMeasure hΩ μ (Set.univ \ (A.1 ∪ A.1ᶜ)) = 0; simp
  le_top := Quotient.ind fun A ↦ by
    change caratheodoryOuterMeasure hΩ μ (A.1 \ Set.univ) = 0; simp
  bot_le := Quotient.ind fun A ↦ by
    change caratheodoryOuterMeasure hΩ μ (∅ \ A.1) = 0; simp
  sdiff_eq := Quotient.ind₂ fun A B ↦
    congrArg (Quotient.mk (cauchyLimitSetoid hΩ μ))
      (Subtype.ext (Set.sdiff_eq (s := A.1) (t := B.1)))
  himp_eq := Quotient.ind₂ fun _ _ ↦ rfl

/-- `CauchyLimitQuotient hΩ μ` is inhabited by `⊥ = [∅]`. -/
instance instInhabited (hΩ : IsSetAlgebra Ω) (μ : AddContent ℝ≥0∞ Ω) :
    Inhabited (CauchyLimitQuotient hΩ μ) := ⟨⊥⟩

/-- The class of `∅` in `CauchyLimitQuotient hΩ μ` is `⊥`. -/
@[simp, grind =] theorem mk_empty (hΩ : IsSetAlgebra Ω) (μ : AddContent ℝ≥0∞ Ω) :
    mk hΩ μ ∅ (isCauchyLimitSet_empty hΩ μ) = ⊥ := rfl

/-- The class of `Set.univ` in `CauchyLimitQuotient hΩ μ` is `⊤`. -/
@[simp, grind =] theorem mk_univ (hΩ : IsSetAlgebra Ω) (μ : AddContent ℝ≥0∞ Ω) :
    mk hΩ μ Set.univ (isCauchyLimitSet_univ hΩ μ) = ⊤ := rfl

/-- `CauchyLimitQuotient.mk` maps set complements to Boolean complements. -/
@[simp, grind =] theorem mk_compl (hΩ : IsSetAlgebra Ω) (μ : AddContent ℝ≥0∞ Ω)
    {S : Set X} (hS : IsCauchyLimitSet hΩ μ S) :
    mk hΩ μ Sᶜ hS.compl = (mk hΩ μ S hS)ᶜ := rfl

/-- `CauchyLimitQuotient.mk` maps binary unions to Boolean joins. -/
@[simp, grind =] theorem mk_union (hΩ : IsSetAlgebra Ω) (μ : AddContent ℝ≥0∞ Ω)
    {S T : Set X} (hS : IsCauchyLimitSet hΩ μ S) (hT : IsCauchyLimitSet hΩ μ T) :
    mk hΩ μ (S ∪ T) (hS.union hT) = mk hΩ μ S hS ⊔ mk hΩ μ T hT := rfl

/-- `CauchyLimitQuotient.mk` maps binary intersections to Boolean meets. -/
@[simp, grind =] theorem mk_inter (hΩ : IsSetAlgebra Ω) (μ : AddContent ℝ≥0∞ Ω)
    {S T : Set X} (hS : IsCauchyLimitSet hΩ μ S) (hT : IsCauchyLimitSet hΩ μ T) :
    mk hΩ μ (S ∩ T) (hS.inter hT) = mk hΩ μ S hS ⊓ mk hΩ μ T hT := rfl

/-- `CauchyLimitQuotient.mk` maps set differences to Boolean differences. -/
@[simp, grind =] theorem mk_sdiff (hΩ : IsSetAlgebra Ω) (μ : AddContent ℝ≥0∞ Ω)
    {S T : Set X} (hS : IsCauchyLimitSet hΩ μ S) (hT : IsCauchyLimitSet hΩ μ T) :
    mk hΩ μ (S \ T) (hS.sdiff hT) = mk hΩ μ S hS \ mk hΩ μ T hT := rfl

/-- `CauchyLimitQuotient.mk` maps symmetric differences to Boolean symmetric differences. -/
@[simp, grind =] theorem mk_symmDiff (hΩ : IsSetAlgebra Ω) (μ : AddContent ℝ≥0∞ Ω)
    {S T : Set X} (hS : IsCauchyLimitSet hΩ μ S) (hT : IsCauchyLimitSet hΩ μ T) :
    mk hΩ μ (S ∆ T) (hS.symmDiff hT) = mk hΩ μ S hS ∆ mk hΩ μ T hT := by
  change mk hΩ μ ((S \ T) ∪ (T \ S)) _ =
    (mk hΩ μ S hS \ mk hΩ μ T hT) ⊔ (mk hΩ μ T hT \ mk hΩ μ S hS)
  rw [← mk_sdiff, ← mk_sdiff, ← mk_union]

/-- Two Cauchy limit-point sets represent the same element of `CauchyLimitQuotient hΩ μ` iff
`caratheodoryOuterMeasure hΩ μ (S ∆ T) = 0`. -/
@[simp, grind =] theorem mk_eq_mk_iff (hΩ : IsSetAlgebra Ω) (μ : AddContent ℝ≥0∞ Ω)
    {S T : Set X} {hS : IsCauchyLimitSet hΩ μ S} {hT : IsCauchyLimitSet hΩ μ T} :
    mk hΩ μ S hS = mk hΩ μ T hT ↔ caratheodoryOuterMeasure hΩ μ (S ∆ T) = 0 :=
  Quotient.eq

/-- Order characterization in `CauchyLimitQuotient hΩ μ`: `[S] ≤ [T]` iff
`caratheodoryOuterMeasure hΩ μ (S \ T) = 0`. -/
@[simp, grind =] theorem mk_le_mk_iff (hΩ : IsSetAlgebra Ω) (μ : AddContent ℝ≥0∞ Ω)
    {S T : Set X} {hS : IsCauchyLimitSet hΩ μ S} {hT : IsCauchyLimitSet hΩ μ T} :
    mk hΩ μ S hS ≤ mk hΩ μ T hT ↔ caratheodoryOuterMeasure hΩ μ (S \ T) = 0 := Iff.rfl

/-- A Cauchy limit-point set `S` represents `⊥` in `CauchyLimitQuotient hΩ μ` iff
`caratheodoryOuterMeasure hΩ μ S = 0`. -/
@[simp, grind =] theorem mk_eq_bot_iff (hΩ : IsSetAlgebra Ω) (μ : AddContent ℝ≥0∞ Ω)
    {S : Set X} {hS : IsCauchyLimitSet hΩ μ S} :
    mk hΩ μ S hS = ⊥ ↔ caratheodoryOuterMeasure hΩ μ S = 0 := by
  rw [← mk_empty hΩ μ, mk_eq_mk_iff, ← Set.bot_eq_empty, symmDiff_bot]

/-- A Cauchy limit-point set `S` represents `⊤` in `CauchyLimitQuotient hΩ μ` iff
`caratheodoryOuterMeasure hΩ μ Sᶜ = 0`. -/
@[simp, grind =] theorem mk_eq_top_iff (hΩ : IsSetAlgebra Ω) (μ : AddContent ℝ≥0∞ Ω)
    {S : Set X} {hS : IsCauchyLimitSet hΩ μ S} :
    mk hΩ μ S hS = ⊤ ↔ caratheodoryOuterMeasure hΩ μ Sᶜ = 0 := by
  rw [← mk_univ hΩ μ, mk_eq_mk_iff, show S ∆ Set.univ = Sᶜ by ext; simp [mem_symmDiff]]

/-- Induced valuation `a.measure` on `CauchyLimitQuotient hΩ μ` sending `[S]` to
`caratheodoryOuterMeasure hΩ μ S`. -/
@[expose] noncomputable def measure {hΩ : IsSetAlgebra Ω} {μ : AddContent ℝ≥0∞ Ω} :
    CauchyLimitQuotient hΩ μ → ℝ≥0∞ :=
  Quotient.lift (fun S ↦ caratheodoryOuterMeasure hΩ μ S.1) fun _ _ h ↦
    caratheodoryOuterMeasure_eq_of_symmDiffNull h

/-- Definitional unfolding of `Papers.«arxiv-0803.1749».CauchyLimitQuotient.measure`. -/
theorem measure_def {hΩ : IsSetAlgebra Ω} {μ : AddContent ℝ≥0∞ Ω}
    (a : CauchyLimitQuotient hΩ μ) :
    a.measure = Quotient.lift (fun S ↦ caratheodoryOuterMeasure hΩ μ S.1)
      (fun _ _ h ↦ caratheodoryOuterMeasure_eq_of_symmDiffNull h) a := rfl

/-- Evaluating `CauchyLimitQuotient.measure` on `mk hΩ μ S hS` returns
`caratheodoryOuterMeasure hΩ μ S`. -/
@[simp, grind =] theorem measure_mk (hΩ : IsSetAlgebra Ω) (μ : AddContent ℝ≥0∞ Ω)
    (S : Set X) (hS : IsCauchyLimitSet hΩ μ S) :
    (mk hΩ μ S hS).measure = caratheodoryOuterMeasure hΩ μ S := rfl

/-- The valuation of `⊥` in `CauchyLimitQuotient hΩ μ` is `0`. -/
@[simp, grind =] theorem measure_bot (hΩ : IsSetAlgebra Ω) (μ : AddContent ℝ≥0∞ Ω) :
    (⊥ : CauchyLimitQuotient hΩ μ).measure = 0 := by
  rw [← mk_empty hΩ μ, measure_mk, measure_empty]

/-- The valuation of `⊤` in `CauchyLimitQuotient hΩ μ` is
`caratheodoryOuterMeasure hΩ μ Set.univ`. -/
@[simp, grind =] theorem measure_top (hΩ : IsSetAlgebra Ω) (μ : AddContent ℝ≥0∞ Ω) :
    (⊤ : CauchyLimitQuotient hΩ μ).measure = caratheodoryOuterMeasure hΩ μ Set.univ := by
  rw [← mk_univ hΩ μ, measure_mk]

/-- Positivity of `CauchyLimitQuotient.measure`: `a.measure = 0 ↔ a = ⊥`. -/
@[simp, grind =] theorem measure_eq_zero_iff {hΩ : IsSetAlgebra Ω} {μ : AddContent ℝ≥0∞ Ω}
    {a : CauchyLimitQuotient hΩ μ} : a.measure = 0 ↔ a = ⊥ := by
  induction a using CauchyLimitQuotient.ind with | _ S hS => rw [measure_mk, mk_eq_bot_iff]

/-- Monotonicity of `CauchyLimitQuotient.measure`. -/
theorem measure_mono {hΩ : IsSetAlgebra Ω} {μ : AddContent ℝ≥0∞ Ω}
    {a b : CauchyLimitQuotient hΩ μ} (h : a ≤ b) : a.measure ≤ b.measure := by
  induction a, b using ind₂ with | _ S hS T hT =>
  rw [mk_le_mk_iff] at h; rw [measure_mk, measure_mk]
  exact measure_mono_ae (ae_subset.mpr h)

/-- Subadditivity of `CauchyLimitQuotient.measure` for joins. -/
theorem measure_sup_le {hΩ : IsSetAlgebra Ω} {μ : AddContent ℝ≥0∞ Ω}
    (a b : CauchyLimitQuotient hΩ μ) : (a ⊔ b).measure ≤ a.measure + b.measure := by
  induction a, b using ind₂ with | _ S hS T hT =>
  rw [← mk_union, measure_mk, measure_mk, measure_mk]
  exact measure_union_le S T

/-- Modularity of `CauchyLimitQuotient.measure`: `(a ⊔ b).measure + (a ⊓ b).measure =
a.measure + b.measure`. -/
theorem measure_sup_add_measure_inf {hΩ : IsSetAlgebra Ω} {μ : AddContent ℝ≥0∞ Ω}
    (a b : CauchyLimitQuotient hΩ μ) :
    (a ⊔ b).measure + (a ⊓ b).measure = a.measure + b.measure := by
  induction a, b using ind₂ with | _ S hS T hT =>
  rw [← mk_union, ← mk_inter, measure_mk, measure_mk, measure_mk, measure_mk]
  have hTc := isCaratheodory_of_isCauchyLimitSet hT
  have h1 : caratheodoryOuterMeasure hΩ μ (S ∪ T) =
      caratheodoryOuterMeasure hΩ μ T + caratheodoryOuterMeasure hΩ μ (S \ T) := by
    have h := hTc (S ∪ T)
    rwa [Set.union_inter_cancel_right, Set.union_sdiff_right] at h
  have h2 : caratheodoryOuterMeasure hΩ μ S =
      caratheodoryOuterMeasure hΩ μ (S ∩ T) + caratheodoryOuterMeasure hΩ μ (S \ T) := hTc S
  rw [h1, h2]; ac_rfl

/-- Every element `a : CauchyLimitQuotient hΩ μ` satisfies `a.measure ≤ μ Set.univ`. -/
theorem measure_le_univ {hΩ : IsSetAlgebra Ω} {μ : AddContent ℝ≥0∞ Ω}
    (a : CauchyLimitQuotient hΩ μ) : a.measure ≤ μ Set.univ := by
  induction a using CauchyLimitQuotient.ind with | _ S hS =>
  rw [measure_mk]
  exact caratheodoryOuterMeasure_le_univ hΩ μ S

/-- If `μ Set.univ ≠ ∞`, then `a.measure < ∞` for every `a : CauchyLimitQuotient hΩ μ`. -/
theorem measure_lt_top {hΩ : IsSetAlgebra Ω} {μ : AddContent ℝ≥0∞ Ω}
    (hμ : μ Set.univ ≠ ∞) (a : CauchyLimitQuotient hΩ μ) : a.measure < ∞ :=
  (measure_le_univ a).trans_lt (lt_top_iff_ne_top.mpr hμ)

/-- If `μ Set.univ ≠ ∞`, then `a.measure ≠ ∞` for every `a : CauchyLimitQuotient hΩ μ`. -/
theorem measure_ne_top {hΩ : IsSetAlgebra Ω} {μ : AddContent ℝ≥0∞ Ω}
    (hμ : μ Set.univ ≠ ∞) (a : CauchyLimitQuotient hΩ μ) : a.measure ≠ ∞ :=
  (measure_lt_top hμ a).ne

/-- Extended Fréchet–Nikodym metric `edist a b = (a ∆ b).measure` on
`CauchyLimitQuotient hΩ μ`. -/
noncomputable instance instEMetricSpace (hΩ : IsSetAlgebra Ω) (μ : AddContent ℝ≥0∞ Ω) :
    EMetricSpace (CauchyLimitQuotient hΩ μ) where
  edist a b := (a ∆ b).measure
  edist_self a := by simp
  edist_comm a b := by rw [symmDiff_comm]
  edist_triangle a b c :=
    (measure_mono (symmDiff_triangle a b c)).trans (measure_sup_le (a ∆ b) (b ∆ c))
  eq_of_edist_eq_zero h := symmDiff_eq_bot.mp (measure_eq_zero_iff.mp h)

/-- Definitional formula for `edist` on `CauchyLimitQuotient hΩ μ`. -/
theorem edist_eq {hΩ : IsSetAlgebra Ω} {μ : AddContent ℝ≥0∞ Ω}
    (a b : CauchyLimitQuotient hΩ μ) : edist a b = (a ∆ b).measure := rfl

/-- The extended distance between classes `[S]` and `[T]` in `CauchyLimitQuotient hΩ μ` equals
`caratheodoryOuterMeasure hΩ μ (S ∆ T)`. -/
@[simp, grind =] theorem edist_mk_mk (hΩ : IsSetAlgebra Ω) (μ : AddContent ℝ≥0∞ Ω)
    {S T : Set X} (hS : IsCauchyLimitSet hΩ μ S) (hT : IsCauchyLimitSet hΩ μ T) :
    edist (mk hΩ μ S hS) (mk hΩ μ T hT) = caratheodoryOuterMeasure hΩ μ (S ∆ T) := rfl

/-- When `μ Set.univ ≠ ∞`, `CauchyLimitQuotient hΩ μ` carries the Fréchet–Nikodym metric
`dist a b = (a ∆ b).measure.toReal`, with `toUniformSpace` definitionally equal to that of
`instEMetricSpace`. -/
noncomputable instance instMetricSpace (hΩ : IsSetAlgebra Ω) (μ : AddContent ℝ≥0∞ Ω)
    [Fact (μ Set.univ ≠ ∞)] : MetricSpace (CauchyLimitQuotient hΩ μ) :=
  EMetricSpace.toMetricSpace fun a b ↦ measure_ne_top Fact.out (a ∆ b)

/-- Definitional formula for `dist` on `CauchyLimitQuotient hΩ μ` when `μ Set.univ ≠ ∞`. -/
theorem dist_eq {hΩ : IsSetAlgebra Ω} {μ : AddContent ℝ≥0∞ Ω} [Fact (μ Set.univ ≠ ∞)]
    (a b : CauchyLimitQuotient hΩ μ) : dist a b = (a ∆ b).measure.toReal := rfl

/-- The distance between classes `[S]` and `[T]` in `CauchyLimitQuotient hΩ μ` equals
`(caratheodoryOuterMeasure hΩ μ (S ∆ T)).toReal`. -/
@[simp, grind =] theorem dist_mk_mk (hΩ : IsSetAlgebra Ω) (μ : AddContent ℝ≥0∞ Ω)
    [Fact (μ Set.univ ≠ ∞)] {S T : Set X} (hS : IsCauchyLimitSet hΩ μ S)
    (hT : IsCauchyLimitSet hΩ μ T) :
    dist (mk hΩ μ S hS) (mk hΩ μ T hT) =
      (caratheodoryOuterMeasure hΩ μ (S ∆ T)).toReal := rfl

/-- Distance in `CauchyLimitQuotient hΩ μ` satisfies `dist (a ∆ b) ⊥ = dist a b`. -/
@[simp, grind =] theorem dist_symmDiff {hΩ : IsSetAlgebra Ω} {μ : AddContent ℝ≥0∞ Ω}
    [Fact (μ Set.univ ≠ ∞)] (a b : CauchyLimitQuotient hΩ μ) :
    dist (a ∆ b) ⊥ = dist a b := by simp [dist_eq]

end CauchyLimitQuotient

private lemma cauchyLimitQuotient_mk_out_eq {hΩ : IsSetAlgebra Ω} {μ : AddContent ℝ≥0∞ Ω}
    (a : CauchyLimitQuotient hΩ μ) :
    CauchyLimitQuotient.mk hΩ μ (Quotient.out a).1 (Quotient.out a).2 = a :=
  Quotient.out_eq a

/-- Countable union `⋃_{i=0}^∞ seq i` in `CauchyLimitQuotient hΩ μ` when `μ` is σ-subadditive
and `μ Set.univ ≠ ∞`. -/
@[expose] noncomputable def cauchyLimitSigmaUnion (hΩ : IsSetAlgebra Ω) (μ : AddContent ℝ≥0∞ Ω)
    (hσ : μ.IsSigmaSubadditive) [Fact (μ Set.univ ≠ ∞)]
    (seq : ℕ → CauchyLimitQuotient hΩ μ) : CauchyLimitQuotient hΩ μ :=
  CauchyLimitQuotient.mk hΩ μ (⋃ i, (Quotient.out (seq i)).1)
    (IsCauchyLimitSet.iUnion hσ Fact.out fun i ↦ (Quotient.out (seq i)).2)

/-- Definitional unfolding of `Papers.«arxiv-0803.1749».cauchyLimitSigmaUnion`. -/
theorem cauchyLimitSigmaUnion_def (hΩ : IsSetAlgebra Ω) (μ : AddContent ℝ≥0∞ Ω)
    (hσ : μ.IsSigmaSubadditive) [Fact (μ Set.univ ≠ ∞)]
    (seq : ℕ → CauchyLimitQuotient hΩ μ) :
    cauchyLimitSigmaUnion hΩ μ hσ seq =
      CauchyLimitQuotient.mk hΩ μ (⋃ i, (Quotient.out (seq i)).1)
        (IsCauchyLimitSet.iUnion hσ Fact.out fun i ↦ (Quotient.out (seq i)).2) := rfl

/-- The countable union of classes `[S i]` in `CauchyLimitQuotient hΩ μ` is represented by
`⋃ i, S i`. -/
@[simp] theorem cauchyLimitSigmaUnion_mk (hΩ : IsSetAlgebra Ω) (μ : AddContent ℝ≥0∞ Ω)
    (hσ : μ.IsSigmaSubadditive) [Fact (μ Set.univ ≠ ∞)] (S : ℕ → Set X)
    (hS : ∀ i, IsCauchyLimitSet hΩ μ (S i)) :
    cauchyLimitSigmaUnion hΩ μ hσ (fun i ↦ CauchyLimitQuotient.mk hΩ μ (S i) (hS i)) =
      CauchyLimitQuotient.mk hΩ μ (⋃ i, S i) (IsCauchyLimitSet.iUnion hσ Fact.out hS) := by
  rw [cauchyLimitSigmaUnion_def, CauchyLimitQuotient.mk_eq_mk_iff]
  refine measure_mono_null Set.iUnion_symmDiff_iUnion_subset (measure_iUnion_null fun i ↦ ?_)
  exact (CauchyLimitQuotient.mk_eq_mk_iff hΩ μ).mp
    (cauchyLimitQuotient_mk_out_eq (CauchyLimitQuotient.mk hΩ μ (S i) (hS i)))

/-- Every term `seq i` lies below `cauchyLimitSigmaUnion hΩ μ hσ seq`. -/
theorem le_cauchyLimitSigmaUnion (hΩ : IsSetAlgebra Ω) (μ : AddContent ℝ≥0∞ Ω)
    (hσ : μ.IsSigmaSubadditive) [Fact (μ Set.univ ≠ ∞)]
    (seq : ℕ → CauchyLimitQuotient hΩ μ) (i : ℕ) :
    seq i ≤ cauchyLimitSigmaUnion hΩ μ hσ seq := by
  rw [← cauchyLimitQuotient_mk_out_eq (seq i), cauchyLimitSigmaUnion_def,
    CauchyLimitQuotient.mk_le_mk_iff,
    sdiff_eq_empty.mpr (subset_iUnion (fun j ↦ (Quotient.out (seq j)).1) i), measure_empty]

/-- `cauchyLimitSigmaUnion hΩ μ hσ seq` is the least upper bound of `Set.range seq` in
`CauchyLimitQuotient hΩ μ`. -/
theorem isLUB_range_cauchyLimitSigmaUnion (hΩ : IsSetAlgebra Ω) (μ : AddContent ℝ≥0∞ Ω)
    (hσ : μ.IsSigmaSubadditive) [Fact (μ Set.univ ≠ ∞)]
    (seq : ℕ → CauchyLimitQuotient hΩ μ) :
    IsLUB (Set.range seq) (cauchyLimitSigmaUnion hΩ μ hσ seq) := by
  refine ⟨?_, fun b hb ↦ ?_⟩
  · rintro _ ⟨i, rfl⟩; exact le_cauchyLimitSigmaUnion hΩ μ hσ seq i
  · induction b using CauchyLimitQuotient.ind with | _ B hB =>
    rw [cauchyLimitSigmaUnion_def, CauchyLimitQuotient.mk_le_mk_iff, iUnion_sdiff]
    refine measure_iUnion_null fun i ↦ ?_
    have hi := hb ⟨i, rfl⟩
    rwa [← cauchyLimitQuotient_mk_out_eq (seq i), CauchyLimitQuotient.mk_le_mk_iff] at hi

/-- Every Cauchy limit-point set is measurable in the Carathéodory σ-algebra of
`caratheodoryOuterMeasure hΩ μ`. -/
theorem measurableSet_caratheodory_of_isCauchyLimitSet
    {hΩ : IsSetAlgebra Ω} {μ : AddContent ℝ≥0∞ Ω} {S : Set X}
    (hS : IsCauchyLimitSet hΩ μ S) :
    MeasurableSet[(caratheodoryOuterMeasure hΩ μ).caratheodory] S :=
  isCaratheodory_of_isCauchyLimitSet hS

/-- Canonical Boolean order isomorphism between `CauchyLimitQuotient hΩ μ` and
`MeasureAlgebra (caratheodoryExtensionMeasure hΩ μ hσ)` when `μ` is σ-subadditive and
`μ Set.univ ≠ ∞`. -/
@[expose] noncomputable def cauchyLimitQuotientOrderIsoMeasureAlgebra
    (hΩ : IsSetAlgebra Ω) (μ : AddContent ℝ≥0∞ Ω) (hσ : μ.IsSigmaSubadditive)
    [Fact (μ Set.univ ≠ ∞)] :
    CauchyLimitQuotient hΩ μ ≃o
      @MeasureAlgebra X (caratheodoryOuterMeasure hΩ μ).caratheodory
        (caratheodoryExtensionMeasure hΩ μ hσ) where
  toFun := Quotient.lift
    (fun S ↦ @MeasureAlgebra.mk X (caratheodoryOuterMeasure hΩ μ).caratheodory
      (caratheodoryExtensionMeasure hΩ μ hσ) S.1
      (measurableSet_caratheodory_of_isCauchyLimitSet S.2))
    fun S T h ↦ (@MeasureAlgebra.mk_eq_mk_iff X (caratheodoryOuterMeasure hΩ μ).caratheodory
      (caratheodoryExtensionMeasure hΩ μ hσ) S.1 T.1 _ _).mpr <| by
        rw [caratheodoryExtensionMeasure_apply]
        exact (symmDiffNull_iff hΩ μ S.1 T.1).mp h
  invFun := @Quotient.lift _ _
    (@MeasureAlgebra.setoid X (caratheodoryOuterMeasure hΩ μ).caratheodory
      (caratheodoryExtensionMeasure hΩ μ hσ))
    (fun S ↦ CauchyLimitQuotient.mk hΩ μ S.1
      (isCauchyLimitSet_of_isCaratheodory hΩ μ hσ Fact.out S.2))
    fun S T h ↦ (CauchyLimitQuotient.mk_eq_mk_iff hΩ μ).mpr <| by
      rw [← caratheodoryExtensionMeasure_apply hΩ μ hσ]
      exact h
  left_inv := CauchyLimitQuotient.ind fun _ _ ↦ rfl
  right_inv := @MeasureAlgebra.ind X (caratheodoryOuterMeasure hΩ μ).caratheodory
    (caratheodoryExtensionMeasure hΩ μ hσ) _ fun _ _ ↦ rfl
  map_rel_iff' {a b} := by
    induction a using CauchyLimitQuotient.ind with | _ S hS =>
    induction b using CauchyLimitQuotient.ind with | _ T hT =>
    change @MeasureAlgebra.mk X (caratheodoryOuterMeasure hΩ μ).caratheodory
        (caratheodoryExtensionMeasure hΩ μ hσ) S
          (measurableSet_caratheodory_of_isCauchyLimitSet hS) ≤
        @MeasureAlgebra.mk X (caratheodoryOuterMeasure hΩ μ).caratheodory
          (caratheodoryExtensionMeasure hΩ μ hσ) T
          (measurableSet_caratheodory_of_isCauchyLimitSet hT) ↔
      CauchyLimitQuotient.mk hΩ μ S hS ≤ CauchyLimitQuotient.mk hΩ μ T hT
    rw [@MeasureAlgebra.mk_le_mk_iff X (caratheodoryOuterMeasure hΩ μ).caratheodory
        (caratheodoryExtensionMeasure hΩ μ hσ),
      caratheodoryExtensionMeasure_apply, CauchyLimitQuotient.mk_le_mk_iff]

/-- Definitional unfolding of
`Papers.«arxiv-0803.1749».cauchyLimitQuotientOrderIsoMeasureAlgebra`. -/
theorem cauchyLimitQuotientOrderIsoMeasureAlgebra_def
    (hΩ : IsSetAlgebra Ω) (μ : AddContent ℝ≥0∞ Ω) (hσ : μ.IsSigmaSubadditive)
    [Fact (μ Set.univ ≠ ∞)] :
    (cauchyLimitQuotientOrderIsoMeasureAlgebra hΩ μ hσ :
      CauchyLimitQuotient hΩ μ →
        @MeasureAlgebra X (caratheodoryOuterMeasure hΩ μ).caratheodory
          (caratheodoryExtensionMeasure hΩ μ hσ)) =
      Quotient.lift
        (fun S ↦ @MeasureAlgebra.mk X (caratheodoryOuterMeasure hΩ μ).caratheodory
          (caratheodoryExtensionMeasure hΩ μ hσ) S.1
          (measurableSet_caratheodory_of_isCauchyLimitSet S.2))
        (fun S T h ↦ (@MeasureAlgebra.mk_eq_mk_iff X (caratheodoryOuterMeasure hΩ μ).caratheodory
          (caratheodoryExtensionMeasure hΩ μ hσ) S.1 T.1 _ _).mpr <| by
            rw [caratheodoryExtensionMeasure_apply]
            exact (symmDiffNull_iff hΩ μ S.1 T.1).mp h) := rfl

/-- Applying `cauchyLimitQuotientOrderIsoMeasureAlgebra` to `[S]` returns the class of `S` in
`MeasureAlgebra`. -/
@[simp, grind =] theorem cauchyLimitQuotientOrderIsoMeasureAlgebra_apply_mk
    (hΩ : IsSetAlgebra Ω) (μ : AddContent ℝ≥0∞ Ω) (hσ : μ.IsSigmaSubadditive)
    [Fact (μ Set.univ ≠ ∞)] {S : Set X} (hS : IsCauchyLimitSet hΩ μ S) :
    cauchyLimitQuotientOrderIsoMeasureAlgebra hΩ μ hσ (CauchyLimitQuotient.mk hΩ μ S hS) =
      @MeasureAlgebra.mk X (caratheodoryOuterMeasure hΩ μ).caratheodory
        (caratheodoryExtensionMeasure hΩ μ hσ) S
        (measurableSet_caratheodory_of_isCauchyLimitSet hS) := rfl

/-- Applying the inverse of `cauchyLimitQuotientOrderIsoMeasureAlgebra` to `[S]` returns the
class of `S` in `CauchyLimitQuotient`. -/
@[simp, grind =] theorem cauchyLimitQuotientOrderIsoMeasureAlgebra_symm_apply_mk
    (hΩ : IsSetAlgebra Ω) (μ : AddContent ℝ≥0∞ Ω) (hσ : μ.IsSigmaSubadditive)
    [Fact (μ Set.univ ≠ ∞)] {S : Set X}
    (hS : MeasurableSet[(caratheodoryOuterMeasure hΩ μ).caratheodory] S) :
    (cauchyLimitQuotientOrderIsoMeasureAlgebra hΩ μ hσ).symm
      (@MeasureAlgebra.mk X (caratheodoryOuterMeasure hΩ μ).caratheodory
        (caratheodoryExtensionMeasure hΩ μ hσ) S hS) =
      CauchyLimitQuotient.mk hΩ μ S
        (isCauchyLimitSet_of_isCaratheodory hΩ μ hσ Fact.out hS) := rfl

/-- `cauchyLimitQuotientOrderIsoMeasureAlgebra` preserves the induced valuation `.measure`. -/
theorem cauchyLimitQuotientOrderIsoMeasureAlgebra_measure
    (hΩ : IsSetAlgebra Ω) (μ : AddContent ℝ≥0∞ Ω) (hσ : μ.IsSigmaSubadditive)
    [Fact (μ Set.univ ≠ ∞)] (a : CauchyLimitQuotient hΩ μ) :
    @MeasureAlgebra.measure X (caratheodoryOuterMeasure hΩ μ).caratheodory
        (caratheodoryExtensionMeasure hΩ μ hσ)
        (cauchyLimitQuotientOrderIsoMeasureAlgebra hΩ μ hσ a) =
      a.measure := by
  induction a using CauchyLimitQuotient.ind with | _ S hS =>
  rw [cauchyLimitQuotientOrderIsoMeasureAlgebra_apply_mk,
    @MeasureAlgebra.measure_mk X (caratheodoryOuterMeasure hΩ μ).caratheodory
      (caratheodoryExtensionMeasure hΩ μ hσ),
    caratheodoryExtensionMeasure_apply, CauchyLimitQuotient.measure_mk]

/-- `cauchyLimitQuotientOrderIsoMeasureAlgebra` upgraded to an isometric equivalence `≃ᵢ` between
`CauchyLimitQuotient hΩ μ` and `MeasureAlgebra (caratheodoryExtensionMeasure hΩ μ hσ)`. -/
@[expose] noncomputable def cauchyLimitQuotientIsometricMeasureAlgebra
    (hΩ : IsSetAlgebra Ω) (μ : AddContent ℝ≥0∞ Ω) (hσ : μ.IsSigmaSubadditive)
    [Fact (μ Set.univ ≠ ∞)] :
    CauchyLimitQuotient hΩ μ ≃ᵢ
      @MeasureAlgebra X (caratheodoryOuterMeasure hΩ μ).caratheodory
        (caratheodoryExtensionMeasure hΩ μ hσ) where
  toEquiv := (cauchyLimitQuotientOrderIsoMeasureAlgebra hΩ μ hσ).toEquiv
  isometry_toFun := fun a b ↦ by
    induction a using CauchyLimitQuotient.ind with | _ S hS =>
    induction b using CauchyLimitQuotient.ind with | _ T hT =>
    change edist (cauchyLimitQuotientOrderIsoMeasureAlgebra hΩ μ hσ
        (CauchyLimitQuotient.mk hΩ μ S hS))
      (cauchyLimitQuotientOrderIsoMeasureAlgebra hΩ μ hσ
        (CauchyLimitQuotient.mk hΩ μ T hT)) =
      edist (CauchyLimitQuotient.mk hΩ μ S hS) (CauchyLimitQuotient.mk hΩ μ T hT)
    rw [cauchyLimitQuotientOrderIsoMeasureAlgebra_apply_mk,
      cauchyLimitQuotientOrderIsoMeasureAlgebra_apply_mk,
      @MeasureAlgebra.edist_mk_mk X (caratheodoryOuterMeasure hΩ μ).caratheodory
        (caratheodoryExtensionMeasure hΩ μ hσ),
      caratheodoryExtensionMeasure_apply, CauchyLimitQuotient.edist_mk_mk]

/-- Definitional unfolding of
`Papers.«arxiv-0803.1749».cauchyLimitQuotientIsometricMeasureAlgebra`. -/
theorem cauchyLimitQuotientIsometricMeasureAlgebra_def
    (hΩ : IsSetAlgebra Ω) (μ : AddContent ℝ≥0∞ Ω) (hσ : μ.IsSigmaSubadditive)
    [Fact (μ Set.univ ≠ ∞)] :
    (cauchyLimitQuotientIsometricMeasureAlgebra hΩ μ hσ).toEquiv =
      (cauchyLimitQuotientOrderIsoMeasureAlgebra hΩ μ hσ).toEquiv := rfl

/-- Applying `cauchyLimitQuotientIsometricMeasureAlgebra` coincides with
`cauchyLimitQuotientOrderIsoMeasureAlgebra`. -/
@[simp, grind =] theorem cauchyLimitQuotientIsometricMeasureAlgebra_apply
    (hΩ : IsSetAlgebra Ω) (μ : AddContent ℝ≥0∞ Ω) (hσ : μ.IsSigmaSubadditive)
    [Fact (μ Set.univ ≠ ∞)] (a : CauchyLimitQuotient hΩ μ) :
    cauchyLimitQuotientIsometricMeasureAlgebra hΩ μ hσ a =
      cauchyLimitQuotientOrderIsoMeasureAlgebra hΩ μ hσ a := rfl

/-- Applying the inverse of `cauchyLimitQuotientIsometricMeasureAlgebra` coincides with the
inverse of `cauchyLimitQuotientOrderIsoMeasureAlgebra`. -/
@[simp, grind =] theorem cauchyLimitQuotientIsometricMeasureAlgebra_symm_apply
    (hΩ : IsSetAlgebra Ω) (μ : AddContent ℝ≥0∞ Ω) (hσ : μ.IsSigmaSubadditive)
    [Fact (μ Set.univ ≠ ∞)]
    (b : @MeasureAlgebra X (caratheodoryOuterMeasure hΩ μ).caratheodory
      (caratheodoryExtensionMeasure hΩ μ hσ)) :
    (cauchyLimitQuotientIsometricMeasureAlgebra hΩ μ hσ).symm b =
      (cauchyLimitQuotientOrderIsoMeasureAlgebra hΩ μ hσ).symm b := rfl

/-- `cauchyLimitQuotientOrderIsoMeasureAlgebra` preserves countable unions, mapping
`cauchyLimitSigmaUnion` to `MeasureAlgebra.cSup`. -/
theorem cauchyLimitQuotientOrderIsoMeasureAlgebra_sigmaUnion
    (hΩ : IsSetAlgebra Ω) (μ : AddContent ℝ≥0∞ Ω) (hσ : μ.IsSigmaSubadditive)
    [Fact (μ Set.univ ≠ ∞)] (seq : ℕ → CauchyLimitQuotient hΩ μ) :
    cauchyLimitQuotientOrderIsoMeasureAlgebra hΩ μ hσ (cauchyLimitSigmaUnion hΩ μ hσ seq) =
      @MeasureAlgebra.cSup X (caratheodoryOuterMeasure hΩ μ).caratheodory
        (caratheodoryExtensionMeasure hΩ μ hσ) ℕ _
        (fun i ↦ cauchyLimitQuotientOrderIsoMeasureAlgebra hΩ μ hσ (seq i)) := by
  let e := cauchyLimitQuotientOrderIsoMeasureAlgebra hΩ μ hσ
  have hlub : IsLUB (Set.range fun i ↦ e (seq i)) (e (cauchyLimitSigmaUnion hΩ μ hσ seq)) := by
    refine ⟨?_, fun b hb ↦ ?_⟩
    · rintro _ ⟨i, rfl⟩
      exact e.monotone (le_cauchyLimitSigmaUnion hΩ μ hσ seq i)
    · rw [← e.apply_symm_apply b, e.le_iff_le]
      refine (isLUB_range_cauchyLimitSigmaUnion hΩ μ hσ seq).2 ?_
      rintro _ ⟨i, rfl⟩
      rw [← e.le_iff_le, e.apply_symm_apply]
      exact hb ⟨i, rfl⟩
  exact hlub.unique (@MeasureAlgebra.isLUB_range_cSup X
    (caratheodoryOuterMeasure hΩ μ).caratheodory
    (caratheodoryExtensionMeasure hΩ μ hσ) ℕ _ fun i ↦ e (seq i))

end Papers.arxiv_0803_1749
