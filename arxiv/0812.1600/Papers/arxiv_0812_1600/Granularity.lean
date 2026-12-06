module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Montalban, Theodore A. Slaman,
   "K-trivials are NCR", arXiv:0812.1600v1, https://arxiv.org/abs/0812.1600v1. Public domain
   dedication under CC Public Domain (https://creativecommons.org/licenses/publicdomain/),
   provided without warranties. Modifications: formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_0812_1600.Defs

import PaperLib.Computability.AlgorithmicRandomness.UniversalTest
import Mathlib.MeasureTheory.Measure.Continuity
import TauCeti.Computability.RecursiveIn
import TauCeti.Computability.SingleOracle.Evaln
import TauCeti.Computability.SingleOracle.Primrec
import TauCeti.Computability.SingleOracle.Relative

/-!
# Measure Granularity, Reimann–Slaman Modulus Domination, and C.E. Oracle Modulus

This module formalizes the granularity and convergence-modulus machinery from Antonio Montalbán
and Theodore A. Slaman, *K-trivials are NCR* (`arXiv:0812.1600v1`, lines 184–207 and 300–315),
under standard Lean axioms:

- Compactness well-definedness `exists_length_forall_measure_real_lt`, pure measure-theoretic
  granularity `pureGranularity`, and effective representation granularity `granularity` (`s_m`),
  together with `repSeq m`-computability `computableIn_granularity` (`main.tex`, lines 192–196).
- Both the literal convergence modulus `rawConvergenceModulus` / `rawIteratedModulus` and the
  strictly inflationary convergence modulus `convergenceModulus` / `iteratedModulus` (`g_X`,
  `f_X`), and the proof of Reimann and Slaman's Theorem 1.7
  (`granularity_eventually_le_iteratedModulus`, `main.tex`, lines 184–202).
- A genuine Cantor-space counterexample
  `exists_delta02_oneRandom_not_eventually_le_rawIteratedModulus` showing that the literal
  unshifted convergence modulus can collapse to `0` at `n = 0` on a $\Delta^0_2$ Martin-Löf
  random sequence, justifying `convergenceModulus_eq_max`.
- Computability relative to a c.e. oracle `X` of the convergence modulus and iterated modulus for
  any `Y ≤_T X`, together with the doubly monotone computable stage approximation `f_approx`
  dominating `granularity hm` everywhere (`exists_ce_dominated_modulus_package`, `main.tex`,
  lines 300–315).
-/

public section

namespace Papers.arxiv_0812_1600

open scoped ENNReal
open PaperLib.Computability

/-! ### Private Bounded-Quantifier and Minimizer Helpers -/

private lemma coe_indicator_eq_oracle' (A : Set ℕ) :
    ((A.indicator 1 : ℕ → ℕ) : ℕ →. ℕ) = A.oracle :=
  funext fun n ↦ (A.oracle_apply n).symm

private lemma computableIn_bool_of_pred {α : Type*} [Primcodable α] {G : Set (ℕ →. ℕ)}
    {b : α → Bool} (hb : ComputablePredIn G (fun a ↦ b a = true)) :
    ComputableIn G b := by
  obtain ⟨f, hf, hfeq⟩ := computablePredIn_iff.mp hb
  refine RecursiveIn.of_eq_tot hf fun a ↦ Part.mem_some_iff.mpr ?_
  have h := hfeq a
  cases h₁ : f a <;> cases h₂ : b a <;> simp_all

private lemma computablePredIn_forall_lt {α : Type*} [Primcodable α] {G : Set (ℕ →. ℕ)}
    {P : α × ℕ → Prop} (hP : ComputablePredIn G P) {B : α → ℕ} (hB : ComputableIn G B) :
    ComputablePredIn G (fun a : α ↦ ∀ i < B a, P (a, i)) := by
  obtain ⟨b, hb, hbIff⟩ := computablePredIn_iff.mp hP
  have hb₂ : ComputableIn₂ G (fun (a : α) (i : ℕ) ↦ b (a, i)) := hb
  have hmap : ComputableIn G (fun ak : α × ℕ ↦ (List.range ak.2).map (fun i ↦ b (ak.1, i))) :=
    ComputableIn₂.list_range_map hb₂
  have hallTrue : PrimrecPred (fun L : List Bool ↦ ∀ x ∈ L, x = true) :=
    (PrimrecRel.forall_mem_list (Primrec.eq (α := Bool))).comp Primrec.id (Primrec.const true)
  refine ((ComputablePred.computablePredIn (G := G) hallTrue.computablePred).preimage
    (hmap.comp (ComputableIn.id.pair hB))).of_eq fun a ↦ ?_
  simp [← hbIff]

private lemma computablePredIn_exists_lt {α : Type*} [Primcodable α] {G : Set (ℕ →. ℕ)}
    {P : α × ℕ → Prop} (hP : ComputablePredIn G P) {B : α → ℕ} (hB : ComputableIn G B) :
    ComputablePredIn G (fun a : α ↦ ∃ i < B a, P (a, i)) := by
  refine (computablePredIn_forall_lt hP.not hB).not.of_eq fun a ↦ ?_
  push Not
  rfl

private lemma computableIn_nat_find_pred {α : Type*} [Primcodable α] {O : ℕ → ℕ}
    {P : α × ℕ → Prop} [∀ a : α, DecidablePred (fun k : ℕ ↦ P (a, k))]
    (hP : ComputablePredIn {(O : ℕ →. ℕ)} P)
    (hex : ∀ a : α, ∃ k : ℕ, P (a, k)) :
    ComputableIn {(O : ℕ →. ℕ)} (fun a : α ↦ Nat.find (hex a)) := by
  have hprev : ComputablePredIn {(O : ℕ →. ℕ)}
      (fun ak : α × ℕ ↦ ∀ j < ak.2, ¬ P (ak.1, j)) := by
    have hsub : ComputablePredIn {(O : ℕ →. ℕ)}
        (fun q : (α × ℕ) × ℕ ↦ ¬ P (q.1.1, q.2)) :=
      hP.not.preimage (((Primrec.fst (α := α) (β := ℕ)).comp
        (Primrec.fst (α := α × ℕ) (β := ℕ))).pair
        (Primrec.snd (α := α × ℕ) (β := ℕ))).computableIn
    exact computablePredIn_forall_lt hsub (ComputableIn.snd (α := α) (β := ℕ))
  have hgraph : ComputablePredIn {(O : ℕ →. ℕ)}
      (fun ak : α × ℕ ↦ Nat.find (hex ak.1) = ak.2) :=
    (hP.and hprev).of_eq fun ⟨a, k⟩ ↦ (Nat.find_eq_iff (hex a)).symm
  exact computableIn_iff_rePredIn_graph.mpr hgraph.rePredIn

private lemma computable_nat_find_pred {α : Type*} [Primcodable α]
    {P : α × ℕ → Prop} [∀ a : α, DecidablePred (fun k : ℕ ↦ P (a, k))]
    (hP : ComputablePred P) (hex : ∀ a : α, ∃ k : ℕ, P (a, k)) :
    Computable (fun a : α ↦ Nat.find (hex a)) := by
  let zeroO : ℕ → ℕ := fun _ ↦ 0
  have hPZ := ComputablePred.computablePredIn (G := {(zeroO : ℕ →. ℕ)}) hP
  exact RecursiveIn.partrec_of_oracle
    (fun g hg ↦ Set.mem_singleton_iff.mp hg ▸ (Computable.const 0).partrec)
    (computableIn_nat_find_pred hPZ hex)

/-! ### Measure Granularity (`s_m`) and Compactness Well-Definedness -/

private lemma iInter_wordCylinder_prefixWord' (X : ℕ → Bool) :
    (⋂ ℓ : ℕ, PiNat.wordCylinder (Computability.prefixWord X ℓ)) = {X} := by
  ext Y
  simp only [Set.mem_iInter, Set.mem_singleton_iff]
  refine ⟨fun h ↦ funext fun i ↦ ?_,
    fun h ℓ ↦ h ▸ Computability.prefixWord_self_mem_wordCylinder X ℓ⟩
  have hi : i < (Computability.prefixWord X (i + 1)).length := by
    rw [Computability.length_prefixWord]; exact Nat.lt_succ_self i
  have hY := (PiNat.mem_wordCylinder_iff.mp (h (i + 1))) i hi
  rw [Computability.getElem_prefixWord] at hY
  exact hY

private lemma tendsto_measure_real_prefixWord
    (μ : MeasureTheory.Measure (ℕ → Bool)) [MeasureTheory.IsFiniteMeasure μ]
    [MeasureTheory.NullSingletonClass μ] (X : ℕ → Bool) :
    Filter.Tendsto (fun ℓ : ℕ ↦ μ.real (PiNat.wordCylinder (Computability.prefixWord X ℓ)))
      Filter.atTop (nhds 0) := by
  have hanti : Antitone (fun ℓ : ℕ ↦ PiNat.wordCylinder (Computability.prefixWord X ℓ)) :=
    fun _ _ hle ↦ (Computability.prefixWord_isPrefix_iff.mpr hle).wordCylinder_subset
  have htend := MeasureTheory.tendsto_measure_iInter_atTop
    (fun ℓ ↦ (PiNat.measurableSet_wordCylinder (Computability.prefixWord X ℓ)).nullMeasurableSet)
    hanti ⟨0, MeasureTheory.measure_ne_top μ _⟩
  rw [iInter_wordCylinder_prefixWord', MeasureTheory.measure_singleton] at htend
  have hreal := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp htend
  simpa only [Function.comp_def, MeasureTheory.measureReal_def, ENNReal.toReal_zero] using hreal

/-- By compactness of Cantor space `ℕ → Bool`, for every continuous finite measure `μ` and every
`n : ℕ`, there exists a length `ℓ` such that all cylinders `[σ]` of length `ℓ` have
`μ.real ([σ]) < 2^{-n}`. -/
theorem exists_length_forall_measure_real_lt
    (μ : MeasureTheory.Measure (ℕ → Bool)) [MeasureTheory.IsFiniteMeasure μ]
    [MeasureTheory.NullSingletonClass μ] (n : ℕ) :
    ∃ ℓ : ℕ, ∀ σ : List Bool, σ.length = ℓ →
      μ.real (PiNat.wordCylinder σ) < (2 : ℝ)⁻¹ ^ n := by
  classical
  have hex : ∀ X : ℕ → Bool,
      ∃ ℓ : ℕ, μ.real (PiNat.wordCylinder (Computability.prefixWord X ℓ)) < (2 : ℝ)⁻¹ ^ n :=
    fun X ↦
      ((tendsto_measure_real_prefixWord μ X).eventually (Iio_mem_nhds (by positivity))).exists
  let ℓX : (ℕ → Bool) → ℕ := fun X ↦ (hex X).choose
  have hcov : (Set.univ : Set (ℕ → Bool)) ⊆
      ⋃ X : ℕ → Bool, PiNat.wordCylinder (Computability.prefixWord X (ℓX X)) := fun X _ ↦
    Set.mem_iUnion.mpr ⟨X, Computability.prefixWord_self_mem_wordCylinder X (ℓX X)⟩
  obtain ⟨F, hFcov⟩ := isCompact_univ.elim_finite_subcover
    (fun X : ℕ → Bool ↦ PiNat.wordCylinder (Computability.prefixWord X (ℓX X)))
    (fun _ ↦ PiNat.isOpen_wordCylinder _) hcov
  refine ⟨F.sup ℓX, fun σ hσ ↦ ?_⟩
  let Y : ℕ → Bool := PiNat.prependWord σ (fun _ ↦ false)
  have hYσ : Y ∈ PiNat.wordCylinder σ := PiNat.prependWord_mem_wordCylinder σ _
  obtain ⟨X, hXF, hYX⟩ := Set.mem_iUnion₂.mp (hFcov (Set.mem_univ Y))
  have hnotDisj :
      ¬ Disjoint (PiNat.wordCylinder (Computability.prefixWord X (ℓX X)))
        (PiNat.wordCylinder σ) :=
    Set.not_disjoint_iff.mpr ⟨Y, hYX, hYσ⟩
  have hlenle : (Computability.prefixWord X (ℓX X)).length ≤ σ.length := by
    rw [Computability.length_prefixWord, hσ]; exact Finset.le_sup hXF
  have hpref : Computability.prefixWord X (ℓX X) <+: σ := by
    rcases not_not.mp (mt PiNat.disjoint_wordCylinder_iff.mpr hnotDisj) with h₁ | ⟨t, ht⟩
    · exact h₁
    · have hlen := congrArg List.length ht
      simp only [List.length_append] at hlen
      have ht0 : t = [] := List.length_eq_zero_iff.mp (by omega)
      subst ht0; rw [List.append_nil] at ht; exact ht ▸ List.prefix_refl _
  exact (MeasureTheory.measureReal_mono hpref.wordCylinder_subset
    (MeasureTheory.measure_ne_top μ _)).trans_lt (hex X).choose_spec

/-- Pure measure-theoretic granularity of a continuous probability measure `μ`: the least `ℓ : ℕ`
such that every word `σ` of length `ℓ` satisfies `μ.real ([σ]) < 2^{-n}`. -/
noncomputable def pureGranularity (μ : MeasureTheory.Measure (ℕ → Bool))
    [MeasureTheory.IsProbabilityMeasure μ] [MeasureTheory.NullSingletonClass μ] (n : ℕ) : ℕ := by
  classical exact Nat.find (exists_length_forall_measure_real_lt μ n)

/-- Explicit equation for `pureGranularity`. -/
theorem pureGranularity_def (μ : MeasureTheory.Measure (ℕ → Bool))
    [MeasureTheory.IsProbabilityMeasure μ] [MeasureTheory.NullSingletonClass μ] (n : ℕ) :
    pureGranularity μ n =
      @Nat.find _ (Classical.decPred _) (exists_length_forall_measure_real_lt μ n) := by
  rfl

/-- Every cylinder of length `pureGranularity μ n` has real measure strictly below `2^{-n}`. -/
theorem measure_real_wordCylinder_lt_of_length_eq_pureGranularity
    (μ : MeasureTheory.Measure (ℕ → Bool)) [MeasureTheory.IsProbabilityMeasure μ]
    [MeasureTheory.NullSingletonClass μ] {n : ℕ} {σ : List Bool}
    (hσ : σ.length = pureGranularity μ n) :
    μ.real (PiNat.wordCylinder σ) < (2 : ℝ)⁻¹ ^ n := by
  classical
  exact Nat.find_spec (exists_length_forall_measure_real_lt μ n) σ hσ

/-- Boolean representation-stage witness predicate checking `ℓ ≤ k` and `(m σ k).2 < 2^{-n}` for
all binary words `σ` of length `ℓ`. -/
def granularityStagePred (m : List Bool → ℕ → ℚ × ℚ) (n k ℓ : ℕ) : Bool :=
  decide (ℓ ≤ k) &&
    (Computability.allBinaryWords ℓ).all fun σ ↦ decide ((m σ k).2 < (2 : ℚ)⁻¹ ^ n)

/-- Unapplied equation for `granularityStagePred`. -/
theorem granularityStagePred_def (m : List Bool → ℕ → ℚ × ℚ) :
    granularityStagePred m = fun n k ℓ ↦
      decide (ℓ ≤ k) &&
        (Computability.allBinaryWords ℓ).all fun σ ↦ decide ((m σ k).2 < (2 : ℚ)⁻¹ ^ n) := by
  rfl

/-- Pointwise evaluation of `granularityStagePred`. -/
@[simp, grind =]
theorem granularityStagePred_apply (m : List Bool → ℕ → ℚ × ℚ) (n k ℓ : ℕ) :
    granularityStagePred m n k ℓ =
      (decide (ℓ ≤ k) &&
        (Computability.allBinaryWords ℓ).all fun σ ↦ decide ((m σ k).2 < (2 : ℚ)⁻¹ ^ n)) := by
  rfl

/-- Logical characterization of `granularityStagePred m n k ℓ = true`. -/
theorem granularityStagePred_eq_true_iff {m : List Bool → ℕ → ℚ × ℚ} {n k ℓ : ℕ} :
    granularityStagePred m n k ℓ = true ↔
      ℓ ≤ k ∧ ∀ σ : List Bool, σ.length = ℓ → (m σ k).2 < (2 : ℚ)⁻¹ ^ n := by
  simp [granularityStagePred_apply, Computability.mem_allBinaryWords_iff]

/-- Existence of a representation stage `k` witnessing granularity at level `n` for any
representation `m` of a continuous probability measure `μ`. -/
theorem exists_granularity_stage {m : List Bool → ℕ → ℚ × ℚ}
    {μ : MeasureTheory.Measure (ℕ → Bool)} (hm : IsMeasureRepresentation m μ)
    [MeasureTheory.NullSingletonClass μ] (n : ℕ) :
    ∃ k : ℕ, (List.range (k + 1)).any (fun ℓ ↦ granularityStagePred m n k ℓ) = true := by
  have : MeasureTheory.IsProbabilityMeasure μ := hm.isProbabilityMeasure
  obtain ⟨ℓ, hℓ⟩ := exists_length_forall_measure_real_lt μ n
  have hall : ∀ L : List (List Bool),
      (∀ σ ∈ L, μ.real (PiNat.wordCylinder σ) < (2 : ℝ)⁻¹ ^ n) →
      ∀ᶠ k in Filter.atTop, ∀ σ ∈ L, (m σ k).2 < (2 : ℚ)⁻¹ ^ n := by
    intro L hL
    induction L with
    | nil => exact Filter.Eventually.of_forall fun _ _ h ↦ nomatch h
    | cons σ L ih =>
      have hσlt : μ.real (PiNat.wordCylinder σ) < (((2 : ℚ)⁻¹ ^ n : ℚ) : ℝ) := by
        simpa using hL σ List.mem_cons_self
      have hevσ := ((hm.tendsto_snd σ).eventually (Iio_mem_nhds hσlt)).mono fun k hk ↦
        (by exact_mod_cast hk : (m σ k).2 < (2 : ℚ)⁻¹ ^ n)
      exact (hevσ.and (ih fun τ hτ ↦ hL τ (List.mem_cons_of_mem σ hτ))).mono fun k hk τ hτ ↦ by
        rcases List.mem_cons.mp hτ with rfl | hτL
        · exact hk.1
        · exact hk.2 τ hτL
  have hev := (Filter.eventually_ge_atTop ℓ).and
    (hall (Computability.allBinaryWords ℓ) fun σ hσ ↦
      hℓ σ (Computability.mem_allBinaryWords_iff.mp hσ))
  obtain ⟨k, hℓk, hk⟩ := hev.exists
  refine ⟨k, List.any_eq_true.mpr ⟨ℓ, List.mem_range.mpr (Nat.lt_succ_of_le hℓk), ?_⟩⟩
  exact granularityStagePred_eq_true_iff.mpr
    ⟨hℓk, fun σ hσ ↦ hk σ (Computability.mem_allBinaryWords_iff.mpr hσ)⟩

/-- Least representation stage `k` at which some length `ℓ ≤ k` satisfies
`granularityStagePred m n k ℓ = true`. -/
noncomputable def granularityStage {m : List Bool → ℕ → ℚ × ℚ}
    {μ : MeasureTheory.Measure (ℕ → Bool)} (hm : IsMeasureRepresentation m μ)
    [MeasureTheory.NullSingletonClass μ] (n : ℕ) : ℕ :=
  Nat.find (exists_granularity_stage hm n)

/-- Explicit equation for `granularityStage`. -/
theorem granularityStage_def {m : List Bool → ℕ → ℚ × ℚ}
    {μ : MeasureTheory.Measure (ℕ → Bool)} (hm : IsMeasureRepresentation m μ)
    [MeasureTheory.NullSingletonClass μ] (n : ℕ) :
    granularityStage hm n = Nat.find (exists_granularity_stage hm n) := by
  rfl

/-- At `granularityStage hm n`, there exists a length `ℓ` satisfying `granularityStagePred`. -/
theorem exists_ell_granularityStagePred {m : List Bool → ℕ → ℚ × ℚ}
    {μ : MeasureTheory.Measure (ℕ → Bool)} (hm : IsMeasureRepresentation m μ)
    [MeasureTheory.NullSingletonClass μ] (n : ℕ) :
    ∃ ℓ : ℕ, granularityStagePred m n (granularityStage hm n) ℓ = true := by
  obtain ⟨ℓ, _, hℓ⟩ := List.any_eq_true.mp (Nat.find_spec (exists_granularity_stage hm n))
  exact ⟨ℓ, hℓ⟩

/-- Effective granularity function `s_m(n)` of a representation `m` of a continuous probability
measure `μ`: the least length `ℓ` found at the first valid stage `granularityStage hm n` such
that all binary words `σ` of length `ℓ` satisfy `(m σ k).2 < 2^{-n}`. -/
noncomputable def granularity {m : List Bool → ℕ → ℚ × ℚ}
    {μ : MeasureTheory.Measure (ℕ → Bool)} (hm : IsMeasureRepresentation m μ)
    [MeasureTheory.NullSingletonClass μ] (n : ℕ) : ℕ :=
  Nat.find (exists_ell_granularityStagePred hm n)

/-- Explicit equation for `granularity`. -/
theorem granularity_def {m : List Bool → ℕ → ℚ × ℚ}
    {μ : MeasureTheory.Measure (ℕ → Bool)} (hm : IsMeasureRepresentation m μ)
    [MeasureTheory.NullSingletonClass μ] (n : ℕ) :
    granularity hm n = Nat.find (exists_ell_granularityStagePred hm n) := by
  rfl

/-- `granularity hm n` satisfies `granularityStagePred` at stage `granularityStage hm n`. -/
theorem granularityStagePred_granularity {m : List Bool → ℕ → ℚ × ℚ}
    {μ : MeasureTheory.Measure (ℕ → Bool)} (hm : IsMeasureRepresentation m μ)
    [MeasureTheory.NullSingletonClass μ] (n : ℕ) :
    granularityStagePred m n (granularityStage hm n) (granularity hm n) = true :=
  Nat.find_spec (exists_ell_granularityStagePred hm n)

private lemma computablePredIn_granularityStagePred (m : List Bool → ℕ → ℚ × ℚ) :
    ComputablePredIn {{j : ℕ | repSeq m j = true}.oracle}
      (fun nkℓ : ℕ × ℕ × ℕ ↦ granularityStagePred m nkℓ.1 nkℓ.2.1 nkℓ.2.2 = true) := by
  let A : Set ℕ := {j : ℕ | repSeq m j = true}
  have hmA : ComputableIn {A.oracle} (fun p : List Bool × ℕ ↦ m p.1 p.2) :=
    computableIn_measureRep_of_repSeq m
  let wordAt : (ℕ × ℕ × ℕ) × ℕ → List Bool :=
    fun q ↦ ((Computability.allBinaryWords q.1.2.2)[q.2]?).getD []
  have hwordAt : Primrec wordAt :=
    Primrec.option_getD.comp
      (Primrec.list_getElem?.comp
        (Computability.primrec_allBinaryWords.comp
          ((Primrec.snd (α := ℕ) (β := ℕ)).comp
            ((Primrec.snd (α := ℕ) (β := ℕ × ℕ)).comp
              (Primrec.fst (α := ℕ × ℕ × ℕ) (β := ℕ)))))
        (Primrec.snd (α := ℕ × ℕ × ℕ) (β := ℕ)))
      (Primrec.const [])
  have harg := hwordAt.pair
    ((Primrec.fst (α := ℕ) (β := ℕ)).comp
      ((Primrec.snd (α := ℕ) (β := ℕ × ℕ)).comp
        (Primrec.fst (α := ℕ × ℕ × ℕ) (β := ℕ))))
  have hmArg := @ComputableIn.comp ((ℕ × ℕ × ℕ) × ℕ) (List Bool × ℕ) (ℚ × ℚ) _ _ _
    {A.oracle} _ _ hmA (harg.computableIn (O := {A.oracle}))
  have hlhs := @ComputableIn.comp ((ℕ × ℕ × ℕ) × ℕ) (ℚ × ℚ) ℚ _ _ _
    {A.oracle} _ _ (ComputableIn.snd (α := ℚ) (β := ℚ)) hmArg
  have hnOf := (Primrec.fst (α := ℕ) (β := ℕ × ℕ)).comp
    (Primrec.fst (α := ℕ × ℕ × ℕ) (β := ℕ))
  have hrhs := (Computability.computable_rat_pow.comp
    (Computable.const (2 : ℚ)⁻¹) hnOf.to_comp).computableIn (O := {A.oracle})
  have hlt := ComputablePred.computablePredIn (G := {A.oracle}) Computability.computablePred_rat_lt
  have hitem : ComputablePredIn {A.oracle}
      (fun q : (ℕ × ℕ × ℕ) × ℕ ↦ (m (wordAt q) q.1.2.1).2 < (2 : ℚ)⁻¹ ^ q.1.1) :=
    (hlt.preimage (hlhs.pair hrhs)).of_eq fun _ ↦ Iff.rfl
  have hB : Primrec (fun nkℓ : ℕ × ℕ × ℕ ↦ (Computability.allBinaryWords nkℓ.2.2).length) :=
    Primrec.list_length.comp (Computability.primrec_allBinaryWords.comp
      ((Primrec.snd (α := ℕ) (β := ℕ)).comp (Primrec.snd (α := ℕ) (β := ℕ × ℕ))))
  have hall := computablePredIn_forall_lt hitem (hB.computableIn (O := {A.oracle}))
  have hlePred : PrimrecPred (fun nkℓ : ℕ × ℕ × ℕ ↦ nkℓ.2.2 ≤ nkℓ.2.1) :=
    Primrec.nat_le.comp
      ((Primrec.snd (α := ℕ) (β := ℕ)).comp (Primrec.snd (α := ℕ) (β := ℕ × ℕ)))
      ((Primrec.fst (α := ℕ) (β := ℕ)).comp (Primrec.snd (α := ℕ) (β := ℕ × ℕ)))
  refine ((ComputablePred.computablePredIn (G := {A.oracle}) hlePred.computablePred).and hall).of_eq
    fun ⟨n, k, ℓ⟩ ↦ ?_
  rw [granularityStagePred_eq_true_iff]
  refine and_congr Iff.rfl ⟨fun h σ hσ ↦ ?_, fun h i hi ↦ ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (Computability.mem_allBinaryWords_iff.mpr hσ)
    simpa [wordAt, hi] using h i hi
  · exact h _ (Computability.mem_allBinaryWords_iff.mp (by simp [wordAt, hi]))

/-- The effective granularity function `granularity hm` (`s_m`) is computable relative to the
binary representation oracle `repSeq m`. -/
theorem computableIn_granularity {m : List Bool → ℕ → ℚ × ℚ}
    {μ : MeasureTheory.Measure (ℕ → Bool)} (hm : IsMeasureRepresentation m μ)
    [MeasureTheory.NullSingletonClass μ] :
    ComputableIn {{j : ℕ | repSeq m j = true}.oracle} (granularity hm) := by
  let A : Set ℕ := {j : ℕ | repSeq m j = true}
  let O : ℕ → ℕ := A.indicator 1
  have hOA : (O : ℕ →. ℕ) = A.oracle := coe_indicator_eq_oracle' A
  have hpred : ComputablePredIn {(O : ℕ →. ℕ)}
      (fun nkℓ : ℕ × ℕ × ℕ ↦ granularityStagePred m nkℓ.1 nkℓ.2.1 nkℓ.2.2 = true) := by
    rw [hOA]; exact computablePredIn_granularityStagePred m
  have hpred₂ : ComputablePredIn {(O : ℕ →. ℕ)}
      (fun q : (ℕ × ℕ) × ℕ ↦ granularityStagePred m q.1.1 q.1.2 q.2 = true) :=
    hpred.preimage (((Primrec.fst (α := ℕ) (β := ℕ)).comp
      (Primrec.fst (α := ℕ × ℕ) (β := ℕ))).pair
      (((Primrec.snd (α := ℕ) (β := ℕ)).comp
        (Primrec.fst (α := ℕ × ℕ) (β := ℕ))).pair
        (Primrec.snd (α := ℕ × ℕ) (β := ℕ)))).computableIn
  have hB : Primrec (fun nk : ℕ × ℕ ↦ nk.2 + 1) :=
    Primrec.succ.comp (Primrec.snd (α := ℕ) (β := ℕ))
  have hstagePred : ComputablePredIn {(O : ℕ →. ℕ)}
      (fun nk : ℕ × ℕ ↦
        (List.range (nk.2 + 1)).any (fun ℓ ↦ granularityStagePred m nk.1 nk.2 ℓ) = true) := by
    refine (computablePredIn_exists_lt hpred₂ (hB.computableIn (O := {(O : ℕ →. ℕ)}))).of_eq
      fun ⟨n, k⟩ ↦ ?_
    simp [List.any_eq_true]
  have hstageFn : ComputableIn {(O : ℕ →. ℕ)} (granularityStage hm) :=
    computableIn_nat_find_pred hstagePred (exists_granularity_stage hm)
  have hgranPred : ComputablePredIn {(O : ℕ →. ℕ)}
      (fun nℓ : ℕ × ℕ ↦ granularityStagePred m nℓ.1 (granularityStage hm nℓ.1) nℓ.2 = true) :=
    hpred.preimage ((ComputableIn.fst (α := ℕ) (β := ℕ)).pair
      ((hstageFn.comp (ComputableIn.fst (α := ℕ) (β := ℕ))).pair
        (ComputableIn.snd (α := ℕ) (β := ℕ))))
  rw [← hOA]
  exact computableIn_nat_find_pred hgranPred (exists_ell_granularityStagePred hm)

/-- Every word `σ` of length `granularity hm n` has real cylinder measure
`μ.real ([σ]) < 2^{-n}`. -/
theorem measure_real_wordCylinder_lt_of_length_eq_granularity
    {m : List Bool → ℕ → ℚ × ℚ} {μ : MeasureTheory.Measure (ℕ → Bool)}
    (hm : IsMeasureRepresentation m μ) [MeasureTheory.NullSingletonClass μ]
    {n : ℕ} {σ : List Bool} (hσ : σ.length = granularity hm n) :
    μ.real (PiNat.wordCylinder σ) < (2 : ℝ)⁻¹ ^ n := by
  have hq := (granularityStagePred_eq_true_iff.mp (granularityStagePred_granularity hm n)).2 σ hσ
  calc μ.real (PiNat.wordCylinder σ)
      ≤ ((m σ (granularityStage hm n)).2 : ℝ) := hm.le_right σ _
    _ < (((2 : ℚ)⁻¹ ^ n : ℚ) : ℝ) := by exact_mod_cast hq
    _ = (2 : ℝ)⁻¹ ^ n := by push_cast; rfl

/-- Every word `σ` of length `granularity hm n` has `ℝ≥0∞` cylinder measure `μ ([σ]) < 2^{-n}`. -/
theorem measure_wordCylinder_lt_of_length_eq_granularity
    {m : List Bool → ℕ → ℚ × ℚ} {μ : MeasureTheory.Measure (ℕ → Bool)}
    (hm : IsMeasureRepresentation m μ) [MeasureTheory.NullSingletonClass μ]
    {n : ℕ} {σ : List Bool} (hσ : σ.length = granularity hm n) :
    μ (PiNat.wordCylinder σ) < (2 : ℝ≥0∞)⁻¹ ^ n := by
  have : MeasureTheory.IsProbabilityMeasure μ := hm.isProbabilityMeasure
  have hreal := measure_real_wordCylinder_lt_of_length_eq_granularity hm hσ
  have hne : μ (PiNat.wordCylinder σ) ≠ ⊤ := MeasureTheory.measure_ne_top μ _
  rw [← ENNReal.ofReal_toReal hne, ← MeasureTheory.measureReal_def]
  calc ENNReal.ofReal (μ.real (PiNat.wordCylinder σ))
      < ENNReal.ofReal ((2 : ℝ)⁻¹ ^ n) :=
        ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.mpr hreal
    _ = (2 : ℝ≥0∞)⁻¹ ^ n := by
        rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos (by norm_num),
          ENNReal.ofReal_ofNat]

/-- For any sequence `Y : ℕ → Bool` and `ℓ ≥ granularity hm n`, `μ ([Y ↾ ℓ]) < 2^{-n}`. -/
theorem measure_wordCylinder_prefixWord_lt_of_granularity_le
    {m : List Bool → ℕ → ℚ × ℚ} {μ : MeasureTheory.Measure (ℕ → Bool)}
    (hm : IsMeasureRepresentation m μ) [MeasureTheory.NullSingletonClass μ]
    {n ℓ : ℕ} (Y : ℕ → Bool) (hℓ : granularity hm n ≤ ℓ) :
    μ (PiNat.wordCylinder (Computability.prefixWord Y ℓ)) < (2 : ℝ≥0∞)⁻¹ ^ n := by
  have hpref : Computability.prefixWord Y (granularity hm n) <+: Computability.prefixWord Y ℓ :=
    Computability.prefixWord_isPrefix_iff.mpr hℓ
  exact (MeasureTheory.measure_mono hpref.wordCylinder_subset).trans_lt
    (measure_wordCylinder_lt_of_length_eq_granularity hm
      (Computability.length_prefixWord Y (granularity hm n)))

/-- Effective granularity is always positive (`1 ≤ granularity hm n`) because the empty word `[]`
has measure `1 ≥ 2^{-n}`. -/
theorem one_le_granularity {m : List Bool → ℕ → ℚ × ℚ}
    {μ : MeasureTheory.Measure (ℕ → Bool)} (hm : IsMeasureRepresentation m μ)
    [MeasureTheory.NullSingletonClass μ] (n : ℕ) :
    1 ≤ granularity hm n := by
  have : MeasureTheory.IsProbabilityMeasure μ := hm.isProbabilityMeasure
  by_contra hlt
  have h0 : granularity hm n = 0 := by omega
  have hnil := measure_real_wordCylinder_lt_of_length_eq_granularity hm (n := n) (σ := [])
    (by rw [List.length_nil, h0])
  rw [PiNat.wordCylinder_nil, MeasureTheory.probReal_univ] at hnil
  have hle : (2 : ℝ)⁻¹ ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  linarith

/-- Pure measure-theoretic granularity is bounded above by effective representation
granularity. -/
theorem pureGranularity_le_granularity {m : List Bool → ℕ → ℚ × ℚ}
    {μ : MeasureTheory.Measure (ℕ → Bool)} [MeasureTheory.IsProbabilityMeasure μ]
    [MeasureTheory.NullSingletonClass μ] (hm : IsMeasureRepresentation m μ) (n : ℕ) :
    pureGranularity μ n ≤ granularity hm n := by
  classical
  exact Nat.find_min' (exists_length_forall_measure_real_lt μ n) fun σ hσ ↦
    measure_real_wordCylinder_lt_of_length_eq_granularity hm hσ

/-! ### Convergence Moduli (`g_X`, `f_X`) and Reimann–Slaman Theorem -/

/-- Existence of a convergence stage for `X_approx` on indices `k ≤ n`. -/
theorem exists_raw_convergence_stage {X_approx : ℕ → ℕ → Bool} {X : ℕ → Bool}
    (hlim : ∀ k : ℕ, ∀ᶠ t in Filter.atTop, X_approx t k = X k) (n : ℕ) :
    ∃ s : ℕ, ∀ t ≥ s, ∀ k ≤ n, X_approx t k = X k := by
  induction n with
  | zero =>
    obtain ⟨s, hs⟩ := Filter.eventually_atTop.mp (hlim 0)
    exact ⟨s, fun t ht k hk ↦ Nat.le_zero.mp hk ▸ hs t ht⟩
  | succ n ih =>
    obtain ⟨s₁, hs₁⟩ := ih
    obtain ⟨s₂, hs₂⟩ := Filter.eventually_atTop.mp (hlim (n + 1))
    refine ⟨max s₁ s₂, fun t ht k hk ↦ ?_⟩
    rcases Nat.of_le_succ hk with hle | rfl
    · exact hs₁ t ((le_max_left s₁ s₂).trans ht) k hle
    · exact hs₂ t ((le_max_right s₁ s₂).trans ht)

/-- Existence of a strictly inflationary convergence stage `s > n` for `X_approx` on `k ≤ n`. -/
theorem exists_strict_convergence_stage {X_approx : ℕ → ℕ → Bool} {X : ℕ → Bool}
    (hlim : ∀ k : ℕ, ∀ᶠ t in Filter.atTop, X_approx t k = X k) (n : ℕ) :
    ∃ s : ℕ, n < s ∧ ∀ t ≥ s, ∀ k ≤ n, X_approx t k = X k := by
  obtain ⟨s₀, hs₀⟩ := exists_raw_convergence_stage hlim n
  exact ⟨max s₀ (n + 1), Nat.lt_of_succ_le (le_max_right _ _),
    fun t ht ↦ hs₀ t ((le_max_left _ _).trans ht)⟩

/-- Literal (unshifted) convergence modulus: the least stage `s : ℕ` such that
`X_approx t k = X k` for all `t ≥ s` and `k ≤ n`. -/
noncomputable def rawConvergenceModulus {X_approx : ℕ → ℕ → Bool} {X : ℕ → Bool}
    (hlim : ∀ k : ℕ, ∀ᶠ t in Filter.atTop, X_approx t k = X k) (n : ℕ) : ℕ := by
  classical exact Nat.find (exists_raw_convergence_stage hlim n)

/-- Explicit equation for `rawConvergenceModulus`. -/
theorem rawConvergenceModulus_def {X_approx : ℕ → ℕ → Bool} {X : ℕ → Bool}
    (hlim : ∀ k : ℕ, ∀ᶠ t in Filter.atTop, X_approx t k = X k) (n : ℕ) :
    rawConvergenceModulus hlim n =
      @Nat.find _ (Classical.decPred _) (exists_raw_convergence_stage hlim n) := by
  rfl

/-- Iterates of `rawConvergenceModulus` starting at `rawConvergenceModulus hlim 0`. -/
noncomputable def rawIteratedModulus {X_approx : ℕ → ℕ → Bool} {X : ℕ → Bool}
    (hlim : ∀ k : ℕ, ∀ᶠ t in Filter.atTop, X_approx t k = X k) : ℕ → ℕ
  | 0 => rawConvergenceModulus hlim 0
  | n + 1 => rawConvergenceModulus hlim (rawIteratedModulus hlim n)

/-- Zero-step equation for `rawIteratedModulus`. -/
@[simp, grind =]
theorem rawIteratedModulus_zero {X_approx : ℕ → ℕ → Bool} {X : ℕ → Bool}
    (hlim : ∀ k : ℕ, ∀ᶠ t in Filter.atTop, X_approx t k = X k) :
    rawIteratedModulus hlim 0 = rawConvergenceModulus hlim 0 := by
  rfl

/-- Successor-step equation for `rawIteratedModulus`. -/
@[simp, grind =]
theorem rawIteratedModulus_succ {X_approx : ℕ → ℕ → Bool} {X : ℕ → Bool}
    (hlim : ∀ k : ℕ, ∀ᶠ t in Filter.atTop, X_approx t k = X k) (n : ℕ) :
    rawIteratedModulus hlim (n + 1) = rawConvergenceModulus hlim (rawIteratedModulus hlim n) := by
  rfl

/-- Strictly inflationary convergence modulus `g_X(n)`: the least stage `s > n` such that
`X_approx t k = X k` for all `t ≥ s` and `k ≤ n`. -/
noncomputable def convergenceModulus {X_approx : ℕ → ℕ → Bool} {X : ℕ → Bool}
    (hlim : ∀ k : ℕ, ∀ᶠ t in Filter.atTop, X_approx t k = X k) (n : ℕ) : ℕ :=
  @Nat.find _ (Classical.decPred _) (exists_strict_convergence_stage hlim n)

/-- Explicit equation for `convergenceModulus`. -/
theorem convergenceModulus_def {X_approx : ℕ → ℕ → Bool} {X : ℕ → Bool}
    (hlim : ∀ k : ℕ, ∀ᶠ t in Filter.atTop, X_approx t k = X k) (n : ℕ) :
    convergenceModulus hlim n =
      @Nat.find _ (Classical.decPred _) (exists_strict_convergence_stage hlim n) := by
  rfl

/-- `convergenceModulus hlim` is strictly inflationary (`n < convergenceModulus hlim n`). -/
theorem lt_convergenceModulus {X_approx : ℕ → ℕ → Bool} {X : ℕ → Bool}
    (hlim : ∀ k : ℕ, ∀ᶠ t in Filter.atTop, X_approx t k = X k) (n : ℕ) :
    n < convergenceModulus hlim n :=
  (@Nat.find_spec _ (Classical.decPred _) (exists_strict_convergence_stage hlim n)).1

/-- Stabilization property of `convergenceModulus`. -/
theorem approx_eq_of_convergenceModulus_le {X_approx : ℕ → ℕ → Bool} {X : ℕ → Bool}
    (hlim : ∀ k : ℕ, ∀ᶠ t in Filter.atTop, X_approx t k = X k)
    {n t k : ℕ} (ht : convergenceModulus hlim n ≤ t) (hk : k ≤ n) :
    X_approx t k = X k :=
  (@Nat.find_spec _ (Classical.decPred _) (exists_strict_convergence_stage hlim n)).2 t ht k hk

/-- `convergenceModulus hlim n` equals `max (rawConvergenceModulus hlim n) (n + 1)`. -/
theorem convergenceModulus_eq_max {X_approx : ℕ → ℕ → Bool} {X : ℕ → Bool}
    (hlim : ∀ k : ℕ, ∀ᶠ t in Filter.atTop, X_approx t k = X k) (n : ℕ) :
    convergenceModulus hlim n = max (rawConvergenceModulus hlim n) (n + 1) := by
  classical
  apply le_antisymm
  · refine @Nat.find_min' _ (Classical.decPred _) (exists_strict_convergence_stage hlim n) _
      ⟨by omega, fun t ht k hk ↦ ?_⟩
    exact Nat.find_spec (exists_raw_convergence_stage hlim n) t
      ((le_max_left _ _).trans ht) k hk
  · have hlt := lt_convergenceModulus hlim n
    have hraw : rawConvergenceModulus hlim n ≤ convergenceModulus hlim n :=
      Nat.find_min' (exists_raw_convergence_stage hlim n) fun t ht k hk ↦
        approx_eq_of_convergenceModulus_le hlim ht hk
    omega

/-- `convergenceModulus hlim` is monotone. -/
theorem monotone_convergenceModulus {X_approx : ℕ → ℕ → Bool} {X : ℕ → Bool}
    (hlim : ∀ k : ℕ, ∀ᶠ t in Filter.atTop, X_approx t k = X k) :
    Monotone (convergenceModulus hlim) := by
  intro n₁ n₂ hle
  refine @Nat.find_min' _ (Classical.decPred _) (exists_strict_convergence_stage hlim n₁) _
    ⟨lt_of_le_of_lt hle (lt_convergenceModulus hlim n₂),
      fun t ht k hk ↦ approx_eq_of_convergenceModulus_le hlim ht (hk.trans hle)⟩

/-- Prefix-word stabilization once `t ≥ convergenceModulus hlim n`. -/
theorem prefixWord_approx_eq_of_convergenceModulus_le {X_approx : ℕ → ℕ → Bool} {X : ℕ → Bool}
    (hlim : ∀ k : ℕ, ∀ᶠ t in Filter.atTop, X_approx t k = X k)
    {n t : ℕ} (ht : convergenceModulus hlim n ≤ t) :
    Computability.prefixWord (X_approx t) n = Computability.prefixWord X n := by
  refine List.ext_getElem (by simp) fun i h₁ _ ↦ ?_
  rw [Computability.getElem_prefixWord, Computability.getElem_prefixWord]
  rw [Computability.length_prefixWord] at h₁
  exact approx_eq_of_convergenceModulus_le hlim ht (Nat.le_of_lt h₁)

/-- Iterated convergence modulus `f_X`: `f_X(0) = g_X(0)` and `f_X(n + 1) = g_X(f_X(n))`. -/
noncomputable def iteratedModulus {X_approx : ℕ → ℕ → Bool} {X : ℕ → Bool}
    (hlim : ∀ k : ℕ, ∀ᶠ t in Filter.atTop, X_approx t k = X k) : ℕ → ℕ
  | 0 => convergenceModulus hlim 0
  | n + 1 => convergenceModulus hlim (iteratedModulus hlim n)

/-- Zero-step equation for `iteratedModulus`. -/
@[simp, grind =]
theorem iteratedModulus_zero {X_approx : ℕ → ℕ → Bool} {X : ℕ → Bool}
    (hlim : ∀ k : ℕ, ∀ᶠ t in Filter.atTop, X_approx t k = X k) :
    iteratedModulus hlim 0 = convergenceModulus hlim 0 := by
  rfl

/-- Successor-step equation for `iteratedModulus`. -/
@[simp, grind =]
theorem iteratedModulus_succ {X_approx : ℕ → ℕ → Bool} {X : ℕ → Bool}
    (hlim : ∀ k : ℕ, ∀ᶠ t in Filter.atTop, X_approx t k = X k) (n : ℕ) :
    iteratedModulus hlim (n + 1) = convergenceModulus hlim (iteratedModulus hlim n) := by
  rfl

/-- Addition law for iterates: `f_X(a + k) = g_X^[k](f_X(a))`. -/
theorem iteratedModulus_add {X_approx : ℕ → ℕ → Bool} {X : ℕ → Bool}
    (hlim : ∀ k : ℕ, ∀ᶠ t in Filter.atTop, X_approx t k = X k) (a k : ℕ) :
    iteratedModulus hlim (a + k) =
      ((convergenceModulus hlim)^[k]) (iteratedModulus hlim a) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.add_succ, iteratedModulus_succ, ih, Function.iterate_succ_apply']

/-- `iteratedModulus hlim` is strictly increasing. -/
theorem strictMono_iteratedModulus {X_approx : ℕ → ℕ → Bool} {X : ℕ → Bool}
    (hlim : ∀ k : ℕ, ∀ᶠ t in Filter.atTop, X_approx t k = X k) :
    StrictMono (iteratedModulus hlim) :=
  strictMono_nat_of_lt_succ fun n ↦ lt_convergenceModulus hlim (iteratedModulus hlim n)

/-- Every `n : ℕ` satisfies `n < iteratedModulus hlim n`. -/
theorem lt_iteratedModulus {X_approx : ℕ → ℕ → Bool} {X : ℕ → Bool}
    (hlim : ∀ k : ℕ, ∀ᶠ t in Filter.atTop, X_approx t k = X k) (n : ℕ) :
    n < iteratedModulus hlim n := by
  induction n with
  | zero => exact lt_convergenceModulus hlim 0
  | succ n ih =>
    exact (Nat.succ_le_of_lt ih).trans_lt (lt_convergenceModulus hlim (iteratedModulus hlim n))

/-- Every `n : ℕ` satisfies `n ≤ iteratedModulus hlim n`. -/
theorem le_iteratedModulus {X_approx : ℕ → ℕ → Bool} {X : ℕ → Bool}
    (hlim : ∀ k : ℕ, ∀ᶠ t in Filter.atTop, X_approx t k = X k) (n : ℕ) :
    n ≤ iteratedModulus hlim n :=
  (lt_iteratedModulus hlim n).le

private lemma computable_prefixWord_approx {X_approx : ℕ → ℕ → Bool}
    (hcomp : Computable₂ X_approx) :
    Computable₂ (fun t ℓ : ℕ ↦ Computability.prefixWord (X_approx t) ℓ) := by
  have hmap : Computable (fun p : ℕ × ℕ ↦ (List.range p.2).map (X_approx p.1)) :=
    recursiveIn_empty_iff.mp (ComputableIn₂.list_range_map hcomp.computableIn)
  exact hmap.of_eq fun ⟨t, ℓ⟩ ↦ (Computability.prefixWord_eq_iff.mpr (by simp)).symm

/-- **Reimann–Slaman Granularity Domination Theorem**: if `X` is a $\Delta^0_2$ sequence with
computable approximation `X_approx` and `X` is $1$-random relative to a representation `m` of a
continuous probability measure `μ`, then `granularity hm` is eventually bounded by
`iteratedModulus hlim`. -/
theorem granularity_eventually_le_iteratedModulus
    {μ : MeasureTheory.Measure (ℕ → Bool)} [MeasureTheory.NullSingletonClass μ]
    {m : List Bool → ℕ → ℚ × ℚ} (hm : IsMeasureRepresentation m μ)
    {X : ℕ → Bool} {X_approx : ℕ → ℕ → Bool} (hcomp : Computable₂ X_approx)
    (hlim : ∀ k : ℕ, ∀ᶠ t in Filter.atTop, X_approx t k = X k)
    (hrand : IsOneRandomRel m μ X) :
    ∀ᶠ n in Filter.atTop, granularity hm n ≤ iteratedModulus hlim n := by
  let sm : ℕ → ℕ := granularity hm
  let g : ℕ → ℕ := convergenceModulus hlim
  let f : ℕ → ℕ := iteratedModulus hlim
  let A : Set ℕ := {j : ℕ | repSeq m j = true}
  have hsmComp : ComputableIn {A.oracle} sm := computableIn_granularity hm
  let σn : ℕ → List Bool := fun n ↦ Computability.prefixWord (X_approx (sm (n + 2))) (sm n)
  have hσnComp : ComputableIn {A.oracle} σn := by
    have hadd2 : Primrec (fun n : ℕ ↦ n + 2) := Primrec.succ.comp Primrec.succ
    have hpair : ComputableIn {A.oracle} (fun n : ℕ ↦ (sm (n + 2), sm n)) :=
      (hsmComp.comp hadd2.computableIn).pair hsmComp
    exact (computable_prefixWord_approx hcomp).computableIn.comp hpair
  let W : Set (ℕ × List Bool) := {p | p.2 = σn p.1}
  have hWrel : IsRelTest (repSeq m) W := by
    rw [isRelTest_iff]
    have heqPred : PrimrecPred (fun q : List Bool × List Bool ↦ q.1 = q.2) :=
      Primrec.eq.comp Primrec.fst Primrec.snd
    exact ((ComputablePred.computablePredIn (G := {A.oracle}) heqPred.computablePred).preimage
      (ComputableIn.snd.pair (hσnComp.comp ComputableIn.fst))).rePredIn
  have hWcorr : IsMeasureCorrect μ W := by
    rw [isMeasureCorrect_iff]
    intro n
    have hmemW : σn n ∈ testSlice W n := mem_testSlice_iff.mpr rfl
    have huniq : ∀ τ : testSlice W n, τ = ⟨σn n, hmemW⟩ :=
      fun τ ↦ Subtype.ext (mem_testSlice_iff.mp τ.2)
    rw [tsum_eq_single ⟨σn n, hmemW⟩ fun τ hτ ↦ False.elim (hτ (huniq τ))]
    exact (measure_wordCylinder_lt_of_length_eq_granularity hm
      (Computability.length_prefixWord _ (sm n))).le
  have hevNotMem := isOneRandomRel_iff_forall_solovay_eventually_notMem.mp
    hrand W hWrel hWcorr.isSolovayCorrect
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hevNotMem
  have hstep : ∀ n ≥ N₀, sm (n + 2) ≤ g (sm n) := by
    intro n hn
    by_contra hnotle
    have hle : g (sm n) ≤ sm (n + 2) := by omega
    have hprefEq : σn n = Computability.prefixWord X (sm n) :=
      prefixWord_approx_eq_of_convergenceModulus_le hlim hle
    refine hN₀ n hn (mem_cylinderOpenSet_iff.mpr ⟨σn n, mem_testSlice_iff.mpr rfl, ?_⟩)
    rw [hprefEq]
    exact Computability.prefixWord_self_mem_wordCylinder X (sm n)
  have hgMono : ∀ k : ℕ, Monotone (g^[k]) := fun k ↦ (monotone_convergenceModulus hlim).iterate k
  have hpar : ∀ r k : ℕ, sm (N₀ + r + 2 * k) ≤ (g^[k]) (sm (N₀ + r)) := by
    intro r k
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 : N₀ + r + 2 * (k + 1) = N₀ + r + 2 * k + 2 := by omega
      rw [h1, Function.iterate_succ_apply']
      exact (hstep (N₀ + r + 2 * k) (by omega)).trans (monotone_convergenceModulus hlim ih)
  let K : ℕ := max (sm N₀) (sm (N₀ + 1))
  refine Filter.eventually_atTop.mpr ⟨N₀ + 2 * K, fun n hn ↦ ?_⟩
  let r : ℕ := (n - N₀) % 2
  let k : ℕ := (n - N₀) / 2
  have hneq : n = N₀ + r + 2 * k := by omega
  have hsmK : sm (N₀ + r) ≤ K := by
    rcases Nat.mod_two_eq_zero_or_one (n - N₀) with hr | hr <;> simp [r, hr, K]
  have hbase : sm (N₀ + r) ≤ f (N₀ + r + k) :=
    hsmK.trans ((by omega : K ≤ N₀ + r + k).trans (le_iteratedModulus hlim _))
  calc sm n
      = sm (N₀ + r + 2 * k) := by rw [hneq]
    _ ≤ (g^[k]) (sm (N₀ + r)) := hpar r k
    _ ≤ (g^[k]) (f (N₀ + r + k)) := hgMono k hbase
    _ = f (N₀ + r + k + k) := (iteratedModulus_add hlim (N₀ + r + k) k).symm
    _ = f n := by congr 1; omega

/-- Pure measure-theoretic granularity is also eventually bounded by `iteratedModulus hlim`. -/
theorem pureGranularity_eventually_le_iteratedModulus
    {μ : MeasureTheory.Measure (ℕ → Bool)} [MeasureTheory.IsProbabilityMeasure μ]
    [MeasureTheory.NullSingletonClass μ] {m : List Bool → ℕ → ℚ × ℚ}
    (hm : IsMeasureRepresentation m μ) {X : ℕ → Bool} {X_approx : ℕ → ℕ → Bool}
    (hcomp : Computable₂ X_approx) (hlim : ∀ k : ℕ, ∀ᶠ t in Filter.atTop, X_approx t k = X k)
    (hrand : IsOneRandomRel m μ X) :
    ∀ᶠ n in Filter.atTop, pureGranularity μ n ≤ iteratedModulus hlim n :=
  (granularity_eventually_le_iteratedModulus hm hcomp hlim hrand).mono fun n hn ↦
    (pureGranularity_le_granularity hm n).trans hn

/-! ### Genuine-Carrier Errata Counterexample for Unshifted Modulus -/

private def stageListW1 (s : ℕ) : List (List Bool) :=
  ((List.range s).map fun e ↦ Computability.trimmedStageList e (1 + e + 1) s).flatten

private lemma computable_stageListW1 : Computable stageListW1 := by
  have hinner : Primrec (fun p : ℕ × ℕ ↦ Computability.trimmedStageList p.2 (1 + p.2 + 1) p.1) :=
    Computability.primrec_trimmedStageList.comp
      ((Primrec.snd.pair
        (Primrec.succ.comp (Primrec.nat_add.comp (Primrec.const 1) Primrec.snd))).pair
        Primrec.fst)
  have hmap : Computable (fun s : ℕ ↦
      (List.range s).map fun e ↦ Computability.trimmedStageList e (1 + e + 1) s) :=
    Computable.list_map Primrec.list_range.to_comp hinner.to_comp
  have happ₂ : Primrec₂ (fun (_ : List (List (List Bool)))
      (bs : List (List Bool) × List (List Bool)) ↦ bs.1 ++ bs.2) :=
    Primrec.list_append.comp
      ((Primrec.fst (α := List (List Bool)) (β := List (List Bool))).comp Primrec.snd)
      ((Primrec.snd (α := List (List Bool)) (β := List (List Bool))).comp Primrec.snd)
  have hflat : Primrec (List.flatten (α := List Bool)) :=
    (Primrec.list_foldr Primrec.id (Primrec.const []) happ₂).of_eq fun L ↦ by
      induction L with
      | nil => rfl
      | cons hd tl ih => exact congrArg (hd ++ ·) ih
  exact (hflat.to_comp.comp hmap).of_eq fun _ ↦ rfl

private lemma mem_stageListW1_of_le {s₁ s₂ : ℕ} (h : s₁ ≤ s₂) {σ : List Bool}
    (hσ : σ ∈ stageListW1 s₁) : σ ∈ stageListW1 s₂ := by
  simp only [stageListW1, List.mem_flatten, List.mem_map, List.mem_range] at hσ ⊢
  obtain ⟨_, ⟨e, he, rfl⟩, hmem⟩ := hσ
  exact ⟨_, ⟨e, lt_of_lt_of_le he h, rfl⟩, Computability.mem_trimmedStageList_of_le h hmem⟩

private lemma universalMLTest_one_eq_iUnion_stageListW1 :
    Computability.universalMLTest 1 =
      ⋃ s : ℕ, ⋃ σ ∈ stageListW1 s, PiNat.wordCylinder σ := by
  ext Y
  simp only [Computability.universalMLTest_def, Computability.trimmedOpenSet_def,
    stageListW1, List.mem_flatten, List.mem_map, List.mem_range, Set.mem_iUnion, exists_prop]
  refine ⟨fun ⟨e, s, σ, hσ, hYσ⟩ ↦ ⟨max (e + 1) s, σ,
    ⟨_, ⟨e, Nat.lt_of_succ_le (le_max_left _ _), rfl⟩,
      Computability.mem_trimmedStageList_of_le (le_max_right _ _) hσ⟩, hYσ⟩, ?_⟩
  rintro ⟨s, σ, ⟨_, ⟨e, _, rfl⟩, hσ⟩, hYσ⟩
  exact ⟨e, s, σ, hσ, hYσ⟩

private def deadAtStage (τ : List Bool) (s : ℕ) : Bool :=
  (Computability.cylinderDiffList τ (stageListW1 s)).isEmpty

private lemma computable_deadAtStage : Computable₂ deadAtStage := by
  have hdiff : Computable (fun p : List Bool × ℕ ↦
      Computability.cylinderDiffList p.1 (stageListW1 p.2)) :=
    Computability.primrec_cylinderDiffList.to_comp.comp
      Computable.fst (computable_stageListW1.comp Computable.snd)
  obtain ⟨_, hp⟩ := (Primrec.eq.comp Primrec.id (Primrec.const []) :
    PrimrecPred fun L : List (List Bool) ↦ L = [])
  have hisEmpty : Primrec (List.isEmpty (α := List Bool)) :=
    hp.of_eq fun L ↦ by cases L <;> simp
  exact hisEmpty.to_comp.comp hdiff

private lemma deadAtStage_eq_true_iff (τ : List Bool) (s : ℕ) :
    deadAtStage τ s = true ↔
      PiNat.wordCylinder τ ⊆ ⋃ σ ∈ stageListW1 s, PiNat.wordCylinder σ := by
  rw [deadAtStage, List.isEmpty_iff, ← Set.sdiff_eq_empty,
    Computability.wordCylinder_diff_biUnion_eq_cylinderDiffList]
  refine ⟨fun hEmpty ↦ by simp [hEmpty], fun hUnionEmpty ↦ ?_⟩
  by_contra hne
  rcases List.exists_mem_of_ne_nil _ hne with ⟨ρ, hρ⟩
  obtain ⟨Y, hY⟩ := PiNat.wordCylinder_nonempty ρ
  have hmem : Y ∈ ⋃ u ∈ Computability.cylinderDiffList τ (stageListW1 s),
      PiNat.wordCylinder u := Set.mem_iUnion₂.mpr ⟨ρ, hρ, hY⟩
  rw [hUnionEmpty] at hmem
  exact hmem

private lemma deadAtStage_mono {τ : List Bool} {s₁ s₂ : ℕ} (h : s₁ ≤ s₂)
    (hd : deadAtStage τ s₁ = true) : deadAtStage τ s₂ = true := by
  rw [deadAtStage_eq_true_iff] at hd ⊢
  refine hd.trans fun Y hY ↦ ?_
  obtain ⟨σ, hσ, hYσ⟩ := Set.mem_iUnion₂.mp hY
  exact Set.mem_iUnion₂.mpr ⟨σ, mem_stageListW1_of_le h hσ, hYσ⟩

private lemma compl_inter_eq_empty_iff {α : Type*} {A B : Set α} :
    Aᶜ ∩ B = ∅ ↔ B ⊆ A :=
  ⟨fun h x hxB ↦ by_contra fun hxA ↦ Set.notMem_empty x (h ▸ ⟨hxA, hxB⟩),
   fun h ↦ Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨hxA, hxB⟩ ↦ hxA (h hxB)⟩

private lemma exists_deadAtStage_iff (τ : List Bool) :
    (∃ s : ℕ, deadAtStage τ s = true) ↔
      (Computability.universalMLTest 1)ᶜ ∩ PiNat.wordCylinder τ = ∅ := by
  rw [compl_inter_eq_empty_iff, universalMLTest_one_eq_iUnion_stageListW1]
  refine ⟨fun ⟨s, hs⟩ Y hY ↦ Set.mem_iUnion.mpr ⟨s, (deadAtStage_eq_true_iff τ s).mp hs hY⟩,
    fun hsub ↦ ?_⟩
  obtain ⟨F, hFcov⟩ := (Computability.isCompact_wordCylinder τ).elim_finite_subcover
    (fun s : ℕ ↦ ⋃ σ ∈ stageListW1 s, PiNat.wordCylinder σ)
    (fun _ ↦ isOpen_iUnion fun σ ↦ isOpen_iUnion fun _ ↦ PiNat.isOpen_wordCylinder σ) hsub
  refine ⟨F.sup id, (deadAtStage_eq_true_iff τ (F.sup id)).mpr fun Y hY ↦ ?_⟩
  obtain ⟨s, hsF, hYs⟩ := Set.mem_iUnion₂.mp (hFcov hY)
  obtain ⟨σ, hσ, hYσ⟩ := Set.mem_iUnion₂.mp hYs
  exact Set.mem_iUnion₂.mpr ⟨σ, mem_stageListW1_of_le (Finset.le_sup (f := id) hsF) hσ, hYσ⟩

private def leftPrefix (t : ℕ) : ℕ → List Bool
  | 0 => []
  | ℓ + 1 =>
    let τ := leftPrefix t ℓ
    if deadAtStage (τ ++ [false]) t then τ ++ [true] else τ ++ [false]

private lemma computable_leftPrefix : Computable₂ leftPrefix := by
  have hstep : ComputableIn₂ ∅
      (fun (tℓ : ℕ × ℕ) (nacc : ℕ × List Bool) ↦
        if deadAtStage (nacc.2 ++ [false]) tℓ.1 then
          nacc.2 ++ [true] else nacc.2 ++ [false]) := by
    have happF : Primrec (fun p : (ℕ × ℕ) × (ℕ × List Bool) ↦ p.2.2 ++ [false]) :=
      Primrec.list_append.comp (Primrec.snd.comp Primrec.snd) (Primrec.const [false])
    have happT : Primrec (fun p : (ℕ × ℕ) × (ℕ × List Bool) ↦ p.2.2 ++ [true]) :=
      Primrec.list_append.comp (Primrec.snd.comp Primrec.snd) (Primrec.const [true])
    have hdead : Computable (fun p : (ℕ × ℕ) × (ℕ × List Bool) ↦
        deadAtStage (p.2.2 ++ [false]) p.1.1) :=
      computable_deadAtStage.comp happF.to_comp (Primrec.fst.comp Primrec.fst).to_comp
    have hcond : Primrec (fun q : Bool × List Bool × List Bool ↦
        if q.1 = true then q.2.1 else q.2.2) :=
      (Primrec.cond Primrec.fst (Primrec.fst.comp Primrec.snd)
        (Primrec.snd.comp Primrec.snd)).of_eq fun ⟨b, _, _⟩ ↦ by cases b <;> rfl
    exact (hcond.to_comp.comp (hdead.pair (happT.to_comp.pair happF.to_comp))).computableIn
  have hrec := ComputableIn.nat_rec (O := ∅)
    (f := fun tℓ : ℕ × ℕ ↦ tℓ.2) (g := fun _ : ℕ × ℕ ↦ ([] : List Bool))
    ComputableIn.snd (ComputableIn.const []) hstep
  have hcomp : Computable (fun tℓ : ℕ × ℕ ↦
      Nat.rec (motive := fun _ ↦ List Bool) []
        (fun _ acc ↦ if deadAtStage (acc ++ [false]) tℓ.1 then acc ++ [true] else acc ++ [false])
        tℓ.2) :=
    recursiveIn_empty_iff.mp hrec
  refine hcomp.of_eq fun ⟨t, ℓ⟩ ↦ ?_
  dsimp only
  induction ℓ with
  | zero => rfl
  | succ ℓ ih =>
    exact congrArg
      (fun τ ↦ if deadAtStage (τ ++ [false]) t = true then τ ++ [true] else τ ++ [false]) ih

private noncomputable def trueLeftPrefix : ℕ → List Bool
  | 0 => []
  | ℓ + 1 => by
    classical
    let τ := trueLeftPrefix ℓ
    exact if (Computability.universalMLTest 1)ᶜ ∩ PiNat.wordCylinder (τ ++ [false]) = ∅ then
      τ ++ [true]
    else
      τ ++ [false]

private lemma nonempty_compl_universalMLTest_one_inter_trueLeftPrefix (ℓ : ℕ) :
    ((Computability.universalMLTest 1)ᶜ ∩ PiNat.wordCylinder (trueLeftPrefix ℓ)).Nonempty := by
  induction ℓ with
  | zero =>
    change ((Computability.universalMLTest 1)ᶜ ∩ PiNat.wordCylinder []).Nonempty
    rw [PiNat.wordCylinder_nil, Set.inter_univ, Set.nonempty_compl]
    intro huniv
    have hle := Computability.isMartinLofTest_universalMLTest.measure_le 1
    rw [huniv, Computability.fairCoinMeasure_univ, pow_one] at hle
    norm_num at hle
  | succ ℓ ih =>
    classical
    let τ := trueLeftPrefix ℓ
    change ((Computability.universalMLTest 1)ᶜ ∩
      PiNat.wordCylinder (if (Computability.universalMLTest 1)ᶜ ∩
        PiNat.wordCylinder (τ ++ [false]) = ∅ then τ ++ [true] else τ ++ [false])).Nonempty
    split_ifs with hempty
    · obtain ⟨Y, hYP, hYτ⟩ := ih
      rw [Computability.wordCylinder_eq_union_children τ] at hYτ
      rcases hYτ with hYf | hYt
      · exfalso
        have hmem : Y ∈ (Computability.universalMLTest 1)ᶜ ∩
            PiNat.wordCylinder (τ ++ [false]) := ⟨hYP, hYf⟩
        rw [hempty] at hmem; exact hmem
      · exact ⟨Y, hYP, hYt⟩
    · exact Set.nonempty_iff_ne_empty.mpr hempty

private lemma eventually_leftPrefix_eq_trueLeftPrefix (ℓ : ℕ) :
    ∀ᶠ t in Filter.atTop, leftPrefix t ℓ = trueLeftPrefix ℓ := by
  induction ℓ with
  | zero => exact Filter.Eventually.of_forall fun _ ↦ rfl
  | succ ℓ ih =>
    classical
    by_cases hempty :
        (Computability.universalMLTest 1)ᶜ ∩
          PiNat.wordCylinder (trueLeftPrefix ℓ ++ [false]) = ∅
    · obtain ⟨s₀, hs₀⟩ := (exists_deadAtStage_iff (trueLeftPrefix ℓ ++ [false])).mpr hempty
      refine (ih.and (Filter.eventually_ge_atTop s₀)).mono fun t ⟨hteq, hts₀⟩ ↦ ?_
      have hdead : deadAtStage (trueLeftPrefix ℓ ++ [false]) t = true := deadAtStage_mono hts₀ hs₀
      change (if deadAtStage (leftPrefix t ℓ ++ [false]) t then _ else _) =
        (if (Computability.universalMLTest 1)ᶜ ∩
            PiNat.wordCylinder (trueLeftPrefix ℓ ++ [false]) = ∅ then
          trueLeftPrefix ℓ ++ [true] else trueLeftPrefix ℓ ++ [false])
      rw [hteq, hdead]
      simp [hempty]
    · have hnotDead : ∀ t : ℕ, deadAtStage (trueLeftPrefix ℓ ++ [false]) t = false := fun t ↦ by
        cases hd : deadAtStage (trueLeftPrefix ℓ ++ [false]) t
        · rfl
        · exact False.elim (hempty ((exists_deadAtStage_iff _).mp ⟨t, hd⟩))
      refine ih.mono fun t hteq ↦ ?_
      change (if deadAtStage (leftPrefix t ℓ ++ [false]) t then _ else _) =
        (if (Computability.universalMLTest 1)ᶜ ∩
            PiNat.wordCylinder (trueLeftPrefix ℓ ++ [false]) = ∅ then
          trueLeftPrefix ℓ ++ [true] else trueLeftPrefix ℓ ++ [false])
      rw [hteq, hnotDead t]
      simp [hempty]

/-- **Genuine-Carrier Errata Counterexample**: there exists a $\Delta^0_2$ sequence `X : ℕ → Bool`
with computable approximation `X_approx` that is $1$-random relative to
`(fairCoinRepresentation, Computability.fairCoinMeasure)`, yet `rawIteratedModulus hlim n = 0` for
every `n : ℕ`, so `granularity` is never bounded by `rawIteratedModulus`. -/
theorem exists_delta02_oneRandom_not_eventually_le_rawIteratedModulus :
    ∃ (X : ℕ → Bool) (X_approx : ℕ → ℕ → Bool)
      (hlim : ∀ k : ℕ, ∀ᶠ t in Filter.atTop, X_approx t k = X k),
      Computable₂ X_approx ∧
      IsOneRandomRel fairCoinRepresentation Computability.fairCoinMeasure X ∧
      (∀ n : ℕ, rawIteratedModulus hlim n = 0) ∧
      ¬ (∀ᶠ n in Filter.atTop,
          granularity isMeasureRepresentation_fairCoinRepresentation n ≤
            rawIteratedModulus hlim n) := by
  let X : ℕ → Bool := fun k ↦ (trueLeftPrefix (k + 1)).getLastD false
  let X_approx : ℕ → ℕ → Bool := fun t k ↦
    if k = 0 then X 0 else (leftPrefix t (k + 1)).getLastD false
  have hlim : ∀ k : ℕ, ∀ᶠ t in Filter.atTop, X_approx t k = X k := fun k ↦ by
    by_cases hk0 : k = 0
    · subst hk0; exact Filter.Eventually.of_forall fun _ ↦ rfl
    · exact (eventually_leftPrefix_eq_trueLeftPrefix (k + 1)).mono fun t ht ↦ by
        simp [X_approx, X, hk0, ht]
  have hcomp : Computable₂ X_approx := by
    obtain ⟨_, hp⟩ := (Primrec.eq.comp Primrec.snd (Primrec.const 0) :
      PrimrecPred fun p : ℕ × ℕ ↦ p.2 = 0)
    have hk0 : Primrec (fun p : ℕ × ℕ ↦ decide (p.2 = 0)) := hp.of_eq fun _ ↦ by simp
    have hlast : Primrec (fun L : List Bool ↦ L.getLastD false) :=
      (Primrec.option_getD.comp (Primrec.list_head?.comp (Primrec.list_reverse (α := Bool)))
        (Primrec.const false)).of_eq fun L ↦ by
        induction L using List.reverseRecOn <;> simp
    have helse : Computable (fun p : ℕ × ℕ ↦ (leftPrefix p.1 (p.2 + 1)).getLastD false) :=
      hlast.to_comp.comp (computable_leftPrefix.comp Computable.fst
        (Primrec.succ.comp Primrec.snd).to_comp)
    refine (Computable.cond hk0.to_comp (Computable.const (X 0)) helse).of_eq fun ⟨t, k⟩ ↦ ?_
    by_cases h : k = 0 <;> simp [X_approx, h]
  have hprefX : ∀ ℓ : ℕ, Computability.prefixWord X ℓ = trueLeftPrefix ℓ := by
    intro ℓ
    induction ℓ with
    | zero => simp [Computability.prefixWord_zero, trueLeftPrefix]
    | succ ℓ ih =>
      classical
      rw [Computability.prefixWord_succ, ih]
      change trueLeftPrefix ℓ ++
          [(if (Computability.universalMLTest 1)ᶜ ∩
              PiNat.wordCylinder (trueLeftPrefix ℓ ++ [false]) = ∅ then
            trueLeftPrefix ℓ ++ [true] else trueLeftPrefix ℓ ++ [false]).getLastD false] =
        if (Computability.universalMLTest 1)ᶜ ∩
            PiNat.wordCylinder (trueLeftPrefix ℓ ++ [false]) = ∅ then
          trueLeftPrefix ℓ ++ [true] else trueLeftPrefix ℓ ++ [false]
      split_ifs <;> simp
  have hnotW1 : X ∉ Computability.universalMLTest 1 := by
    intro hmem
    rw [universalMLTest_one_eq_iUnion_stageListW1] at hmem
    obtain ⟨s, σ, hσs, hXσ⟩ := by simpa only [Set.mem_iUnion, exists_prop] using hmem
    rcases Computability.mem_wordCylinder_iff_isPrefix_prefixWord.mp hXσ with ⟨t, ht⟩
    have hl := congrArg List.length ht
    simp only [List.length_append, Computability.length_prefixWord] at hl
    obtain rfl : t = [] := List.length_eq_zero_iff.mp (by omega)
    rw [List.append_nil, hprefX] at ht
    obtain ⟨Y, hYP, hYτ⟩ := nonempty_compl_universalMLTest_one_inter_trueLeftPrefix σ.length
    rw [← ht] at hYτ
    exact hYP (universalMLTest_one_eq_iUnion_stageListW1 ▸
      Set.mem_iUnion.mpr ⟨s, Set.mem_iUnion₂.mpr ⟨σ, hσs, hYτ⟩⟩)
  have hMLR : Computability.IsMartinLofRandom X :=
    Computability.isMartinLofRandom_iff_not_mem_universalMLTest.mpr fun hmem ↦
      hnotW1 (Set.mem_iInter.mp hmem 1)
  have hrand : IsOneRandomRel fairCoinRepresentation Computability.fairCoinMeasure X :=
    isOneRandomRel_fairCoinRepresentation_iff.mpr hMLR
  have hraw0 : rawConvergenceModulus hlim 0 = 0 := by
    classical
    exact Nat.eq_zero_of_le_zero (Nat.find_min' (exists_raw_convergence_stage hlim 0)
      fun _ _ k hk ↦ Nat.le_zero.mp hk ▸ rfl)
  have hrawAll : ∀ n : ℕ, rawIteratedModulus hlim n = 0 := fun n ↦ by
    induction n with
    | zero => exact hraw0
    | succ n ih => rw [rawIteratedModulus_succ, ih, hraw0]
  refine ⟨X, X_approx, hlim, hcomp, hrand, hrawAll, fun hev ↦ ?_⟩
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
  have hle0 := hrawAll N ▸ hN N le_rfl
  have h1le := one_le_granularity isMeasureRepresentation_fairCoinRepresentation N
  omega

/-! ### C.E. Oracle Modulus Computability & Monotone Stage Approximation -/

private def localStageModulusPred (Y_stage : ℕ → ℕ → Bool) (n s r : ℕ) : Bool :=
  decide (n < r) &&
    ((List.range (s + 1 - r)).map (· + r)).all fun t ↦
      (List.range (n + 1)).all fun k ↦ decide (Y_stage t k = Y_stage s k)

private lemma localStageModulusPred_eq_true_iff (Y_stage : ℕ → ℕ → Bool) (n s r : ℕ) :
    localStageModulusPred Y_stage n s r = true ↔
      n < r ∧ ∀ t : ℕ, r ≤ t → t ≤ s → ∀ k ≤ n, Y_stage t k = Y_stage s k := by
  simp only [localStageModulusPred, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_map, List.mem_range, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  refine and_congr Iff.rfl ⟨fun h t hrt hts k hkn ↦ ?_, fun h i hi k hk ↦ ?_⟩
  · simpa [Nat.sub_add_cancel hrt] using h (t - r) (by omega) k (by omega)
  · exact h (i + r) (by omega) (by omega) k (by omega)

private lemma exists_localStageModulusPred (Y_stage : ℕ → ℕ → Bool) (n s : ℕ) :
    ∃ r : ℕ, localStageModulusPred Y_stage n s r = true := by
  refine ⟨max (n + 1) s, (localStageModulusPred_eq_true_iff Y_stage n s _).mpr ⟨by omega, ?_⟩⟩
  intro t hrt hts _ _
  obtain rfl : t = s := by omega
  rfl

private def localStageModulus (Y_stage : ℕ → ℕ → Bool) (n s : ℕ) : ℕ :=
  Nat.find (exists_localStageModulusPred Y_stage n s)

private lemma lt_localStageModulus (Y_stage : ℕ → ℕ → Bool) (n s : ℕ) :
    n < localStageModulus Y_stage n s :=
  ((localStageModulusPred_eq_true_iff Y_stage n s _).mp
    (Nat.find_spec (exists_localStageModulusPred Y_stage n s))).1

private lemma localStageModulus_mono_left (Y_stage : ℕ → ℕ → Bool) {n₁ n₂ : ℕ} (hn : n₁ ≤ n₂)
    (s : ℕ) :
    localStageModulus Y_stage n₁ s ≤ localStageModulus Y_stage n₂ s := by
  obtain ⟨hlt, hstab⟩ := (localStageModulusPred_eq_true_iff Y_stage n₂ s _).mp
    (Nat.find_spec (exists_localStageModulusPred Y_stage n₂ s))
  exact Nat.find_min' (exists_localStageModulusPred Y_stage n₁ s)
    ((localStageModulusPred_eq_true_iff Y_stage n₁ s _).mpr
      ⟨lt_of_le_of_lt hn hlt, fun t hrt hts k hk ↦ hstab t hrt hts k (hk.trans hn)⟩)

private lemma localStageModulus_le_succ_right (Y_stage : ℕ → ℕ → Bool) (n s : ℕ) :
    localStageModulus Y_stage n s ≤ localStageModulus Y_stage n (s + 1) := by
  obtain ⟨hlt, hstab⟩ := (localStageModulusPred_eq_true_iff Y_stage n (s + 1) _).mp
    (Nat.find_spec (exists_localStageModulusPred Y_stage n (s + 1)))
  refine Nat.find_min' (exists_localStageModulusPred Y_stage n s)
    ((localStageModulusPred_eq_true_iff Y_stage n s _).mpr ⟨hlt, fun t hrt hts k hk ↦ ?_⟩)
  exact (hstab t hrt (by omega) k hk).trans (hstab s (hrt.trans hts) (by omega) k hk).symm

private lemma computable_localStageModulus {Y_stage : ℕ → ℕ → Bool}
    (hYcomp : Computable₂ Y_stage) :
    Computable₂ (localStageModulus Y_stage) := by
  have heqB : PrimrecPred (fun b : Bool × Bool ↦ b.1 = b.2) :=
    Primrec.eq.comp Primrec.fst Primrec.snd
  have hYtk : Computable (fun q : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ ↦ Y_stage q.1.2 q.2) :=
    hYcomp.comp (Primrec.snd.comp Primrec.fst).to_comp Primrec.snd.to_comp
  have hYsk : Computable (fun q : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ ↦ Y_stage q.1.1.1.2 q.2) :=
    hYcomp.comp
      (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))).to_comp
      Primrec.snd.to_comp
  have hkPred : ComputablePredIn ∅
      (fun q : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ ↦ Y_stage q.1.2 q.2 = Y_stage q.1.1.1.2 q.2) :=
    (ComputablePred.computablePredIn (G := ∅) heqB.computablePred).preimage
      (hYtk.pair hYsk).computableIn
  have hkBound : Primrec (fun p : ((ℕ × ℕ) × ℕ) × ℕ ↦ p.1.1.1 + 1) :=
    Primrec.succ.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
  have hallk := computablePredIn_forall_lt hkPred (hkBound.computableIn (O := ∅))
  have hrtPred : PrimrecPred (fun p : ((ℕ × ℕ) × ℕ) × ℕ ↦ p.1.2 ≤ p.2) :=
    Primrec.nat_le.comp (Primrec.snd.comp Primrec.fst) Primrec.snd
  have htBody : ComputablePredIn ∅
      (fun p : ((ℕ × ℕ) × ℕ) × ℕ ↦ p.1.2 ≤ p.2 →
        ∀ k < p.1.1.1 + 1, Y_stage p.2 k = Y_stage p.1.1.2 k) :=
    ((ComputablePred.computablePredIn (G := ∅) hrtPred.computablePred).not.or hallk).of_eq fun _ ↦
      (imp_iff_not_or).symm
  have htBound : Primrec (fun nsr : (ℕ × ℕ) × ℕ ↦ nsr.1.2 + 1) :=
    Primrec.succ.comp (Primrec.snd.comp Primrec.fst)
  have hallt := computablePredIn_forall_lt htBody (htBound.computableIn (O := ∅))
  have hnrPred : PrimrecPred (fun nsr : (ℕ × ℕ) × ℕ ↦ nsr.1.1 < nsr.2) :=
    Primrec.nat_lt.comp (Primrec.fst.comp Primrec.fst) Primrec.snd
  have hpred : ComputablePred
      (fun nsr : (ℕ × ℕ) × ℕ ↦ localStageModulusPred Y_stage nsr.1.1 nsr.1.2 nsr.2 = true) := by
    rw [← computablePredIn_empty_iff]
    refine ((ComputablePred.computablePredIn (G := ∅) hnrPred.computablePred).and hallt).of_eq
      fun ⟨⟨n, s⟩, r⟩ ↦ ?_
    rw [localStageModulusPred_eq_true_iff]
    refine and_congr Iff.rfl ⟨fun h t hrt hts k hk ↦ ?_, fun h t hts hrt k hk ↦ ?_⟩
    · exact h t (Nat.lt_succ_of_le hts) hrt k (Nat.lt_succ_of_le hk)
    · exact h t hrt (Nat.le_of_lt_succ hts) k (Nat.le_of_lt_succ hk)
  exact computable_nat_find_pred hpred fun ⟨n, s⟩ ↦ exists_localStageModulusPred Y_stage n s

private lemma eventually_localStageModulus_eq {Y_stage : ℕ → ℕ → Bool} {Y : ℕ → Bool}
    (hY_lim : ∀ k : ℕ, ∀ᶠ t in Filter.atTop, Y_stage t k = Y k) (n : ℕ) :
    ∀ᶠ s in Filter.atTop, localStageModulus Y_stage n s = convergenceModulus hY_lim n := by
  let gn := convergenceModulus hY_lim n
  have hle : ∀ s ≥ gn, localStageModulus Y_stage n s ≤ gn := fun s hs ↦
    Nat.find_min' (exists_localStageModulusPred Y_stage n s)
      ((localStageModulusPred_eq_true_iff Y_stage n s gn).mpr
        ⟨lt_convergenceModulus hY_lim n, fun t hrt _ k hk ↦ by
          rw [approx_eq_of_convergenceModulus_le hY_lim hrt hk,
            approx_eq_of_convergenceModulus_le hY_lim hs hk]⟩)
  have hge_each : ∀ r < gn, ∀ᶠ s in Filter.atTop,
      localStageModulusPred Y_stage n s r = false := by
    intro r hr
    have hnot := @Nat.find_min _ (Classical.decPred _) (exists_strict_convergence_stage hY_lim n)
      (m := r) hr
    by_cases hnr : n < r
    · push Not at hnot
      obtain ⟨t₀, hrt₀, k₀, hk₀, hneq⟩ := hnot hnr
      refine (Filter.eventually_ge_atTop (max gn t₀)).mono fun s hs ↦
        Bool.eq_false_iff.mpr fun htrue ↦ ?_
      have hstab := ((localStageModulusPred_eq_true_iff Y_stage n s r).mp htrue).2
        t₀ hrt₀ ((le_max_right _ _).trans hs) k₀ hk₀
      exact hneq (hstab.trans
        (approx_eq_of_convergenceModulus_le hY_lim ((le_max_left _ _).trans hs) hk₀))
    · exact Filter.Eventually.of_forall fun s ↦ Bool.eq_false_iff.mpr fun htrue ↦
        hnr ((localStageModulusPred_eq_true_iff Y_stage n s r).mp htrue).1
  have hall_below : ∀ m ≤ gn,
      ∀ᶠ s in Filter.atTop, ∀ r < m, localStageModulusPred Y_stage n s r = false := by
    intro m hm
    induction m with
    | zero => exact Filter.Eventually.of_forall fun _ _ h ↦ nomatch h
    | succ m ih =>
      exact ((ih (Nat.le_of_succ_le hm)).and (hge_each m hm)).mono fun s ⟨h₁, h₂⟩ r hr ↦ by
        rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | rfl
        · exact h₁ r hlt
        · exact h₂
  refine ((Filter.eventually_ge_atTop gn).and (hall_below gn le_rfl)).mono
    fun s ⟨hsgn, hfalse⟩ ↦ ?_
  apply le_antisymm (hle s hsgn)
  by_contra hlt
  have hspec : localStageModulusPred Y_stage n s (localStageModulus Y_stage n s) = true :=
    Nat.find_spec (exists_localStageModulusPred Y_stage n s)
  have hf := hfalse (localStageModulus Y_stage n s) (Nat.lt_of_not_ge hlt)
  rw [hspec] at hf
  exact Bool.noConfusion hf

private def iterStageModulus (Y_stage : ℕ → ℕ → Bool) : ℕ → ℕ → ℕ
  | 0, s => localStageModulus Y_stage 0 s
  | n + 1, s => localStageModulus Y_stage (iterStageModulus Y_stage n s) s

private lemma iterStageModulus_mono_pred (Y_stage : ℕ → ℕ → Bool) (n s : ℕ) :
    iterStageModulus Y_stage (n - 1) s ≤ iterStageModulus Y_stage n s := by
  cases n with
  | zero => rfl
  | succ n =>
    simp only [Nat.add_sub_cancel]
    exact (lt_localStageModulus Y_stage (iterStageModulus Y_stage n s) s).le

private lemma iterStageModulus_le_succ_right (Y_stage : ℕ → ℕ → Bool) (n s : ℕ) :
    iterStageModulus Y_stage n s ≤ iterStageModulus Y_stage n (s + 1) := by
  induction n with
  | zero => exact localStageModulus_le_succ_right Y_stage 0 s
  | succ n ih =>
    exact (localStageModulus_mono_left Y_stage ih s).trans
      (localStageModulus_le_succ_right Y_stage _ s)

private lemma eventually_iterStageModulus_eq {Y_stage : ℕ → ℕ → Bool} {Y : ℕ → Bool}
    (hY_lim : ∀ k : ℕ, ∀ᶠ t in Filter.atTop, Y_stage t k = Y k) (n : ℕ) :
    ∀ᶠ s in Filter.atTop, iterStageModulus Y_stage n s = iteratedModulus hY_lim n := by
  induction n with
  | zero => exact eventually_localStageModulus_eq hY_lim 0
  | succ n ih =>
    exact (ih.and (eventually_localStageModulus_eq hY_lim (iteratedModulus hY_lim n))).mono
      fun s ⟨h₁, h₂⟩ ↦ by
        change localStageModulus Y_stage (iterStageModulus Y_stage n s) s =
          convergenceModulus hY_lim (iteratedModulus hY_lim n)
        rw [h₁, h₂]

private lemma computable_iterStageModulus {Y_stage : ℕ → ℕ → Bool}
    (hYcomp : Computable₂ Y_stage) :
    Computable₂ (iterStageModulus Y_stage) := by
  have hg := computable_localStageModulus hYcomp
  have hstep : ComputableIn₂ ∅
      (fun (ns : ℕ × ℕ) (kacc : ℕ × ℕ) ↦ localStageModulus Y_stage kacc.2 ns.2) :=
    (hg.comp (Computable.snd.comp Computable.snd)
      (Computable.snd.comp Computable.fst)).computableIn
  have hg0 : ComputableIn ∅ (fun ns : ℕ × ℕ ↦ localStageModulus Y_stage 0 ns.2) :=
    (hg.comp (Computable.const 0) Computable.snd).computableIn
  have hrec := ComputableIn.nat_rec (O := ∅)
    (f := fun ns : ℕ × ℕ ↦ ns.1)
    (g := fun ns : ℕ × ℕ ↦ localStageModulus Y_stage 0 ns.2)
    ComputableIn.fst hg0 hstep
  have hcomp : Computable (fun ns : ℕ × ℕ ↦
      Nat.rec (motive := fun _ ↦ ℕ) (localStageModulus Y_stage 0 ns.2)
        (fun _ ih ↦ localStageModulus Y_stage ih ns.2) ns.1) :=
    recursiveIn_empty_iff.mp hrec
  refine hcomp.of_eq fun ⟨n, s⟩ ↦ ?_
  dsimp only
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (fun u ↦ localStageModulus Y_stage u s) ih

/-- **C.E. Oracle Modulus and Monotone Approximation Package**: if `X : ℕ → Bool` is c.e.
(`REPred (fun k ↦ X k = true)`), `Y` is Turing-reducible to `X`, and `Y` is $1$-random relative
to a representation `m` of a continuous probability measure `μ`, then there exist an
`X`-computable function `f : ℕ → ℕ` and a computable stage approximation `f_approx : ℕ → ℕ → ℕ`
such that `f` dominates `granularity hm` everywhere (hence `μ([Y ↾ f(n)]) < 2^{-n}` for all `n`),
`f_approx (n - 1) s ≤ f_approx n s ≤ f_approx n (s + 1)` for all `n, s`, and
`lim_{s → ∞} f_approx n s = f n` for all `n`. -/
theorem exists_ce_dominated_modulus_package
    {X Y : ℕ → Bool} (hX_ce : REPred (fun k : ℕ ↦ X k = true))
    (hYX : TuringReducible {k : ℕ | Y k = true}.oracle {k : ℕ | X k = true}.oracle)
    {μ : MeasureTheory.Measure (ℕ → Bool)} [MeasureTheory.NullSingletonClass μ]
    {m : List Bool → ℕ → ℚ × ℚ} (hm : IsMeasureRepresentation m μ)
    (hY_rand : IsOneRandomRel m μ Y) :
    ∃ (f : ℕ → ℕ) (f_approx : ℕ → ℕ → ℕ),
      ComputableIn {{k : ℕ | X k = true}.oracle} f ∧
      (∀ n : ℕ, granularity hm n ≤ f n) ∧
      (∀ n : ℕ, μ (PiNat.wordCylinder (Computability.prefixWord Y (f n))) < (2 : ℝ≥0∞)⁻¹ ^ n) ∧
      Computable₂ f_approx ∧
      (∀ n s : ℕ, f_approx (n - 1) s ≤ f_approx n s) ∧
      (∀ n s : ℕ, f_approx n s ≤ f_approx n (s + 1)) ∧
      ∀ n : ℕ, ∀ᶠ s in Filter.atTop, f_approx n s = f n := by
  let AX : Set ℕ := {k : ℕ | X k = true}
  let AY : Set ℕ := {k : ℕ | Y k = true}
  let OX : ℕ → ℕ := AX.indicator 1
  have hOX : (OX : ℕ →. ℕ) = AX.oracle := coe_indicator_eq_oracle' AX
  have hanswersX : ∀ z y, some (OX z) = some y ↔ y ∈ (OX : ℕ →. ℕ) z := by simp [eq_comm]
  -- Step 1: C.e. stage enumeration `X_stage` of `X` and `X`-computable modulus `mX`.
  obtain ⟨cX, hcX⟩ := Nat.Partrec.Code.exists_code.mp hX_ce
  have hcX_dom : ∀ k : ℕ, X k = true ↔ (cX.eval k).Dom := fun k ↦ by
    have hk := congr_fun hcX (Encodable.encode k)
    simp only [Encodable.encodek] at hk
    rw [Encodable.encode_nat] at hk
    rw [hk, Part.dom_iff_mem]
    simp
  let X_stage : ℕ → ℕ → Bool := fun s k ↦ (cX.evaln s k).isSome
  have hX_stage_prim : Primrec₂ X_stage :=
    Primrec.option_isSome.comp
      (Nat.Partrec.Code.primrec_evaln.comp
        ((Primrec.fst.pair (Primrec.const cX)).pair Primrec.snd))
  have hX_stage_mono : ∀ {s₁ s₂ k : ℕ}, s₁ ≤ s₂ → X_stage s₁ k = true → X_stage s₂ k = true := by
    intro s₁ s₂ k hle hs₁
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hs₁
    exact Option.isSome_iff_exists.mpr ⟨v, Nat.Partrec.Code.evaln_mono hle hv⟩
  have hX_stage_true_iff : ∀ k : ℕ, X k = true ↔ ∃ s : ℕ, X_stage s k = true := fun k ↦ by
    rw [hcX_dom k, Part.dom_iff_mem]
    simp only [X_stage, Option.isSome_iff_exists, Nat.Partrec.Code.evaln_complete]
    exact ⟨fun ⟨v, s, hs⟩ ↦ ⟨s, v, hs⟩, fun ⟨s, v, hs⟩ ↦ ⟨v, s, hs⟩⟩
  have hX_stage_stab : ∀ (s₀ k : ℕ), X_stage s₀ k = X k → ∀ s ≥ s₀, X_stage s k = X k := by
    intro s₀ k heq s hs
    cases hXk : X k
    · cases hxs : X_stage s k
      · rfl
      · exact Bool.noConfusion (hXk ▸ (hX_stage_true_iff k).mpr ⟨s, hxs⟩)
    · exact hX_stage_mono hs (hXk ▸ heq)
  have hex_mX : ∀ u : ℕ, ∃ s : ℕ, ∀ k < u, X_stage s k = X k := by
    intro u
    induction u with
    | zero => exact ⟨0, fun _ h ↦ nomatch h⟩
    | succ u ih =>
      obtain ⟨s₁, hs₁⟩ := ih
      have hs₂ : ∃ s₂ : ℕ, X_stage s₂ u = X u := by
        cases hXu : X u
        · refine ⟨0, ?_⟩
          cases hx0 : X_stage 0 u
          · rfl
          · exact Bool.noConfusion (hXu ▸ (hX_stage_true_iff u).mpr ⟨0, hx0⟩)
        · exact (hX_stage_true_iff u).mp hXu
      obtain ⟨s₂, hs₂⟩ := hs₂
      refine ⟨max s₁ s₂, fun k hk ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | heq
      · exact hX_stage_stab s₁ k (hs₁ k hlt) _ (le_max_left _ _)
      · subst heq; exact hX_stage_stab s₂ k hs₂ _ (le_max_right _ _)
  have hX_in : ComputableIn {(OX : ℕ →. ℕ)} X := by
    have hmemAX : ComputablePredIn {AX.oracle} (· ∈ AX) := computablePredIn_mem_self AX
    rw [← hOX] at hmemAX
    exact computableIn_bool_of_pred hmemAX
  have hmX_pred : ComputablePredIn {(OX : ℕ →. ℕ)}
      (fun us : ℕ × ℕ ↦ ∀ k < us.1, X_stage us.2 k = X k) := by
    have heqB : PrimrecPred (fun b : Bool × Bool ↦ b.1 = b.2) :=
      Primrec.eq.comp Primrec.fst Primrec.snd
    have hst : Primrec (fun p : (ℕ × ℕ) × ℕ ↦ X_stage p.1.2 p.2) :=
      hX_stage_prim.comp (Primrec.snd.comp Primrec.fst) Primrec.snd
    have hitem : ComputablePredIn {(OX : ℕ →. ℕ)}
        (fun p : (ℕ × ℕ) × ℕ ↦ X_stage p.1.2 p.2 = X p.2) :=
      (ComputablePred.computablePredIn (G := {(OX : ℕ →. ℕ)}) heqB.computablePred).preimage
        ((hst.computableIn (O := {(OX : ℕ →. ℕ)})).pair
          (hX_in.comp (ComputableIn.snd (α := ℕ × ℕ) (β := ℕ))))
    exact computablePredIn_forall_lt hitem (ComputableIn.fst (α := ℕ) (β := ℕ))
  let mX : ℕ → ℕ := fun u ↦ Nat.find (hex_mX u)
  have hmX_comp : ComputableIn {(OX : ℕ →. ℕ)} mX := computableIn_nat_find_pred hmX_pred hex_mX
  have hmX_spec : ∀ (u s : ℕ), mX u ≤ s → ∀ k < u, X_stage s k = X k := fun u s hus k hku ↦
    hX_stage_stab (mX u) k (Nat.find_spec (hex_mX u) k hku) s hus
  -- Step 2: Approximate `Y ≤_T X` via `cY` and `Y_stage`, and compute `convergenceModulus`.
  obtain ⟨cY, hcY⟩ := TauCeti.Oracle.Single.Code.turingReducible_iff_exists_code.mp hYX
  have hcY_mem :
      ∀ k : ℕ, AY.indicator 1 k ∈ TauCeti.Oracle.Single.Code.eval (OX : ℕ →. ℕ) cY k := by
    intro k; rw [hOX, hcY, AY.oracle_apply]; exact Part.mem_some _
  let OX_stage : ℕ → ℕ → ℕ := fun t z ↦ if X_stage t z then 1 else 0
  let Y_stage : ℕ → ℕ → Bool := fun t k ↦
    match TauCeti.Oracle.Single.Code.evaln (fun z ↦ some (OX_stage t z)) t cY k with
    | some d => decide (d.output = 1)
    | none => false
  have hY_stage_comp : Computable₂ Y_stage := by
    have hOXs : Primrec₂ OX_stage := by
      have hcond : Primrec (fun b : Bool ↦ bif b then (1 : ℕ) else 0) :=
        Primrec.cond Primrec.id (Primrec.const 1) (Primrec.const 0)
      exact (hcond.comp hX_stage_prim).of_eq fun ⟨t, z⟩ ↦ by
        dsimp only [OX_stage]; cases X_stage t z <;> rfl
    have hmapL : Computable (fun tk : ℕ × ℕ ↦ (List.range tk.1).map (OX_stage tk.1)) :=
      Computable.list_map (Primrec.list_range.comp Primrec.fst).to_comp
        (hOXs.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to_comp
    have hevalL : Computable (fun tk : ℕ × ℕ ↦
        TauCeti.Oracle.Single.Code.evaln
          (fun z ↦ ((List.range tk.1).map (OX_stage tk.1))[z]?) tk.1 cY tk.2) :=
      TauCeti.Oracle.Single.Code.primrec_evaln_list.to_comp.comp
        (hmapL.pair (Computable.fst.pair ((Computable.const cY).pair Computable.snd)))
    let hdflt : TauCeti.Oracle.Single.Code.Halt := ⟨0, 0⟩
    have hout : Primrec (fun opt : Option TauCeti.Oracle.Single.Code.Halt ↦
        (opt.getD hdflt).output) :=
      TauCeti.Oracle.Single.Code.Halt.primrec_output.comp
        (Primrec.option_getD.comp Primrec.id (Primrec.const hdflt))
    obtain ⟨_, hp1⟩ := (Primrec.eq.comp hout (Primrec.const 1) :
      PrimrecPred fun opt : Option TauCeti.Oracle.Single.Code.Halt ↦ (opt.getD hdflt).output = 1)
    have houtBool : Primrec (fun opt : Option TauCeti.Oracle.Single.Code.Halt ↦
        match opt with | some d => decide (d.output = 1) | none => false) :=
      (Primrec.and.comp Primrec.option_isSome hp1).of_eq fun opt ↦ by cases opt <;> simp [hdflt]
    refine (houtBool.to_comp.comp hevalL).of_eq fun ⟨t, k⟩ ↦ ?_
    simp only [Y_stage, TauCeti.Oracle.Single.Code.evaln_range_map]
  have hex_sY : ∀ k : ℕ, ∃ s : ℕ,
      (TauCeti.Oracle.Single.Code.evaln (fun z ↦ some (OX z)) s cY k).isSome = true := by
    intro k
    obtain ⟨s, d, hd, -⟩ :=
      (TauCeti.Oracle.Single.Code.mem_eval_iff_exists_evaln hanswersX).mp (hcY_mem k)
    exact ⟨s, Option.isSome_iff_exists.mpr ⟨d, hd⟩⟩
  have hsY_pred : ComputablePredIn {(OX : ℕ →. ℕ)}
      (fun ks : ℕ × ℕ ↦
        (TauCeti.Oracle.Single.Code.evaln (fun z ↦ some (OX z)) ks.2 cY ks.1).isSome = true) := by
    have hO : ComputableIn {(OX : ℕ →. ℕ)} OX := RecursiveIn.oracle (OX : ℕ →. ℕ) rfl
    have hσ : ComputableIn₂ {(OX : ℕ →. ℕ)} (fun (_ : ℕ) (z : ℕ) ↦ OX z) :=
      hO.comp (ComputableIn.snd (α := ℕ) (β := ℕ))
    have hargs : ComputableIn {(OX : ℕ →. ℕ)} (fun ks : ℕ × ℕ ↦ (0, ks.2, cY, ks.1)) :=
      (ComputableIn.const 0).pair
        (ComputableIn.snd.pair ((ComputableIn.const cY).pair ComputableIn.fst))
    exact computablePredIn_iff.mpr ⟨_, Primrec.option_isSome.computableIn.comp
      ((TauCeti.Oracle.Single.Code.computableIn_evaln hσ).comp hargs), fun _ ↦ Iff.rfl⟩
  let sY : ℕ → ℕ := fun k ↦ Nat.find (hex_sY k)
  have hsY_comp : ComputableIn {(OX : ℕ →. ℕ)} sY := computableIn_nat_find_pred hsY_pred hex_sY
  let TY : ℕ → ℕ := fun k ↦ max (sY k) (mX (sY k))
  have hTY_comp : ComputableIn {(OX : ℕ →. ℕ)} TY :=
    Primrec.nat_max.computableIn.comp (hsY_comp.pair (hmX_comp.comp hsY_comp))
  have hTY_spec : ∀ (k t : ℕ), TY k ≤ t → Y_stage t k = Y k := by
    intro k t ht
    obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp (Nat.find_spec (hex_sY k))
    obtain ⟨_, d₁, hd₁, hout₁⟩ :=
      (TauCeti.Oracle.Single.Code.mem_eval_iff_exists_evaln hanswersX).mp (hcY_mem k)
    have hd_eq : d = d₁ := TauCeti.Oracle.Single.Code.evaln_unique hd hd₁
    have huse : d.use ≤ sY k := TauCeti.Oracle.Single.Code.evaln_use_le hd
    have heqOn :
        Set.EqOn (fun z ↦ some (OX z)) (fun z ↦ some (OX_stage t z)) (Set.Iio d.use) := by
      intro z hz
      have hzt := hmX_spec (sY k) t ((le_max_right _ _).trans ht) z (lt_of_lt_of_le hz huse)
      by_cases hXz : X z = true <;> simp [OX, AX, OX_stage, hzt, hXz]
    have hd_stage := TauCeti.Oracle.Single.Code.evaln_eq_some_of_eqOn hd heqOn
    have hd_t := TauCeti.Oracle.Single.Code.evaln_mono ((le_max_left _ _).trans ht) hd_stage
    simp only [Y_stage, hd_t, hd_eq, hout₁]
    by_cases hYk : Y k = true <;> simp [AY, hYk]
  have hY_lim : ∀ k : ℕ, ∀ᶠ t in Filter.atTop, Y_stage t k = Y k := fun k ↦
    (Filter.eventually_ge_atTop (TY k)).mono (hTY_spec k)
  -- Step 3: Compute `convergenceModulus hY_lim` and `iteratedModulus hY_lim` relative to `X`.
  let Smax : ℕ → ℕ := fun n ↦ ((List.range (n + 1)).map TY).foldr max (n + 1)
  have hSmax_comp : ComputableIn {(OX : ℕ →. ℕ)} Smax := by
    have hTY2 : ComputableIn₂ {(OX : ℕ →. ℕ)} (fun (_ : ℕ) (k : ℕ) ↦ TY k) :=
      hTY_comp.comp (ComputableIn.snd (α := ℕ) (β := ℕ))
    have hmapTY : ComputableIn {(OX : ℕ →. ℕ)} (fun p : ℕ × ℕ ↦ (List.range p.2).map TY) :=
      ComputableIn₂.list_range_map hTY2
    have hlistTY : ComputableIn {(OX : ℕ →. ℕ)} (fun n : ℕ ↦ (List.range (n + 1)).map TY) :=
      hmapTY.comp ((ComputableIn.const 0).pair Primrec.succ.computableIn)
    have hmaxStep : Primrec₂ (fun (_ : ℕ × List ℕ) (bs : ℕ × ℕ) ↦ max bs.1 bs.2) :=
      Primrec.nat_max.comp ((Primrec.fst (α := ℕ) (β := ℕ)).comp Primrec.snd)
        ((Primrec.snd (α := ℕ) (β := ℕ)).comp Primrec.snd)
    have hfoldMax : Primrec (fun p : ℕ × List ℕ ↦ p.2.foldr max (p.1 + 1)) :=
      Primrec.list_foldr Primrec.snd (Primrec.succ.comp Primrec.fst) hmaxStep
    exact hfoldMax.computableIn.comp (ComputableIn.id.pair hlistTY)
  have hlt_Smax : ∀ n : ℕ, n < Smax n := by
    intro n
    have hle : ∀ L : List ℕ, n + 1 ≤ L.foldr max (n + 1) := by
      intro L; induction L with
      | nil => exact le_rfl
      | cons x _ ih => exact ih.trans (le_max_right x _)
    exact Nat.lt_of_succ_le (hle _)
  have hTY_le_Smax : ∀ {n k : ℕ}, k ≤ n → TY k ≤ Smax n := by
    intro n k hkn
    have hmem : TY k ∈ (List.range (n + 1)).map TY :=
      List.mem_map.mpr ⟨k, List.mem_range.mpr (Nat.lt_succ_of_le hkn), rfl⟩
    have hle : ∀ {L : List ℕ} {x : ℕ}, x ∈ L → x ≤ L.foldr max (n + 1) := by
      intro L x hx; induction L with
      | nil => nomatch hx
      | cons y _ ih =>
        rcases List.mem_cons.mp hx with rfl | hys
        · exact le_max_left _ _
        · exact (ih hys).trans (le_max_right _ _)
    exact hle hmem
  have hSmax_stab : ∀ (n t : ℕ), Smax n ≤ t → ∀ k ≤ n, Y_stage t k = Y k := fun n t ht k hk ↦
    hTY_spec k t ((hTY_le_Smax hk).trans ht)
  have hgY_eq : ∀ n : ℕ, convergenceModulus hY_lim n = localStageModulus Y_stage n (Smax n) := by
    intro n
    apply le_antisymm
    · obtain ⟨hlt, hstab⟩ := (localStageModulusPred_eq_true_iff Y_stage n (Smax n) _).mp
        (Nat.find_spec (exists_localStageModulusPred Y_stage n (Smax n)))
      refine @Nat.find_min' _ (Classical.decPred _) (exists_strict_convergence_stage hY_lim n) _
        ⟨hlt, fun t ht k hk ↦ ?_⟩
      by_cases htS : t ≤ Smax n
      · exact (hstab t ht htS k hk).trans (hSmax_stab n (Smax n) le_rfl k hk)
      · exact hSmax_stab n t (by omega) k hk
    · have hgn_le : convergenceModulus hY_lim n ≤ Smax n :=
        @Nat.find_min' _ (Classical.decPred _) (exists_strict_convergence_stage hY_lim n) _
          ⟨hlt_Smax n, hSmax_stab n⟩
      refine Nat.find_min' (exists_localStageModulusPred Y_stage n (Smax n))
        ((localStageModulusPred_eq_true_iff Y_stage n (Smax n) _).mpr
          ⟨lt_convergenceModulus hY_lim n, fun t hrt _ k hk ↦ ?_⟩)
      rw [approx_eq_of_convergenceModulus_le hY_lim hrt hk,
        approx_eq_of_convergenceModulus_le hY_lim hgn_le hk]
  have hgY_comp : ComputableIn {(OX : ℕ →. ℕ)} (convergenceModulus hY_lim) := by
    have hloc := (computable_localStageModulus hY_stage_comp).computableIn (O := {(OX : ℕ →. ℕ)})
    refine RecursiveIn.of_eq_tot (hloc.comp (ComputableIn.id.pair hSmax_comp)) fun n ↦
      Part.mem_some_iff.mpr (hgY_eq n)
  have hfY_comp : ComputableIn {(OX : ℕ →. ℕ)} (iteratedModulus hY_lim) := by
    have hstep : ComputableIn₂ {(OX : ℕ →. ℕ)}
        (fun (_ : ℕ) (kacc : ℕ × ℕ) ↦ convergenceModulus hY_lim kacc.2) :=
      hgY_comp.comp (ComputableIn.snd.comp (ComputableIn.snd (α := ℕ) (β := ℕ × ℕ)))
    have hrec := ComputableIn.nat_rec (O := {(OX : ℕ →. ℕ)})
      (f := id) (g := fun _ : ℕ ↦ convergenceModulus hY_lim 0)
      ComputableIn.id (ComputableIn.const _) hstep
    refine RecursiveIn.of_eq_tot hrec fun n ↦ Part.mem_some_iff.mpr ?_
    induction n with
    | zero => rfl
    | succ n ih => exact (congrArg (convergenceModulus hY_lim) ih.symm).symm
  -- Step 4: Apply Reimann–Slaman and shift by a constant `C` for global domination.
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp
    (granularity_eventually_le_iteratedModulus hm hY_stage_comp hY_lim hY_rand)
  let C : ℕ := (Finset.range N₀).sup (granularity hm)
  let f : ℕ → ℕ := fun n ↦ iteratedModulus hY_lim n + C
  let f_approx : ℕ → ℕ → ℕ := fun n s ↦ iterStageModulus Y_stage n s + C
  have hf_comp : ComputableIn {{k : ℕ | X k = true}.oracle} f := by
    rw [← hOX]
    exact Primrec.nat_add.computableIn.comp (hfY_comp.pair (ComputableIn.const C))
  have hf_dom : ∀ n : ℕ, granularity hm n ≤ f n := by
    intro n
    by_cases hn : n < N₀
    · exact (Finset.le_sup (Finset.mem_range.mpr hn)).trans (Nat.le_add_left C _)
    · exact (hN₀ n (by omega)).trans (Nat.le_add_right _ C)
  have hf_meas : ∀ n : ℕ,
      μ (PiNat.wordCylinder (Computability.prefixWord Y (f n))) < (2 : ℝ≥0∞)⁻¹ ^ n :=
    fun n ↦ measure_wordCylinder_prefixWord_lt_of_granularity_le hm Y (hf_dom n)
  have hf_approx_comp : Computable₂ f_approx :=
    Primrec.nat_add.to_comp.comp (computable_iterStageModulus hY_stage_comp) (Computable.const C)
  refine ⟨f, f_approx, hf_comp, hf_dom, hf_meas, hf_approx_comp,
    fun n s ↦ Nat.add_le_add_right (iterStageModulus_mono_pred Y_stage n s) C,
    fun n s ↦ Nat.add_le_add_right (iterStageModulus_le_succ_right Y_stage n s) C,
    fun n ↦ (eventually_iterStageModulus_eq hY_lim n).mono fun s hs ↦ congrArg (· + C) hs⟩

end Papers.arxiv_0812_1600

end
