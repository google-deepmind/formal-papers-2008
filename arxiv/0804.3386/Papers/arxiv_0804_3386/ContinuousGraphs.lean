module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. V. Petrov, A. M. Vershik, "Uncountable
   Graphs and Invariant Measures on the Set of Universal Countable Graphs", arXiv:0804.3386v3,
   https://arxiv.org/abs/0804.3386. Original paper copyright (c) 2008 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Topology.Algebra.Group.Defs
public import Papers.arxiv_0804_3386.Defs
public import TauCeti.Combinatorics.SimpleGraph.Maps

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.SimpleGraph
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Algebra.Group.Basic
import TauCeti.Combinatorics.SimpleGraph.Measurable
import TauCeti.MeasureTheory.Measure.ProductKernel
import TauCeti.Probability.Independence.InfinitePi

/-!
# Continuous, Measurable, and Topologically Universal Graphs (§2)

Formalization of Section 2 of F. V. Petrov and A. M. Vershik, *Uncountable Graphs and Invariant
Measures on the Set of Universal Countable Graphs* (`arXiv:0804.3386v3`, `30.06.09`):
- **§2.1 Countable universality**: extension criteria (`countable_universal_iff_extension`,
  `theorem1_triangle_free`, `theorem1_clique_free`) and Borel measurability on `SimpleGraph ℕ`.
- **§2.2 Measurable universality**: witness criteria (`theorem2_*`), permutation invariance,
  ergodicity, and concentration of `M.vertexMeasure` (`theorem3_*`), and `cylinder_formula`.
- **§2.3 Topological universality & group invariance**: repaired Theorem 4 and Corollary 1 with
  `[NullSingletonClass m]`, the atomic-mixed Gaussian counterexample (`atomicMixedMeasure`,
  `counterexample_theorem4_corollary1_atomic`), and left `G`-invariant Cayley graphs.

## Source correspondence
- `main.tex:294-332` (Theorem 1): `countable_universal_iff_extension`, `theorem1_triangle_free`,
  `theorem1_clique_free`
- `main.tex:392-413` (Theorem 2): `theorem2_universal_iff`, `theorem2_universal_iff_pos`,
  `theorem2_clique_free_iff`, `theorem2_clique_free_iff_pos`
- `main.tex:421-447` (Theorem 3, cylinders): `theorem3_universal`, `theorem3_clique_free`,
  `cylinder_formula`
- `main.tex:505-536` (Theorem 4 & Corollary 1, repaired): `theorem4_universal`,
  `theorem4_clique_free`, `corollary1_universal`, `corollary1_clique_free`,
  `corollary1_triangle_free`, `counterexample_theorem4_corollary1_atomic`
- `main.tex:549-559` (Remark 1): `leftGroupTopologicalGraph`, `remark1_leftGroupInvariant`

## Formalization notes
In `main.tex:505-536` (`arXiv:0804.3386v3`, `30.06.09`), Theorem 4 and Corollary 1 omit
`[NullSingletonClass m]` from Definition 2 (`main.tex:364`), assuming only `IsOpenPosMeasure m`.
`counterexample_theorem4_corollary1_atomic` shows they fail for `atomicMixedMeasure =
(1/2) N(0,1) + (1/2) δ₀`: every nondegenerate measure with an atom gives probability `0` to
universal and `K_s`-free universal graphs (`s ≥ 3`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_0804_3386

open TauCeti.DenseGraphLimits DenseGraphLimits

/-! ### 1. Countable Graphs: Extension Criteria and Measurability (§2.1) -/

section CountableCriteria

/-- A countable simple graph is countably universal iff it satisfies the finite extension property
(`(iii)` of §2.1). -/
theorem countable_universal_iff_extension {V : Type*} [Countable V] (G : SimpleGraph V) :
    G.IsCountablyUniversal ↔
      ∀ A B : Finset V, Disjoint A B →
        ∃ z, z ∉ B ∧ (∀ u ∈ A, G.Adj z u) ∧ ∀ w ∈ B, ¬ G.Adj z w :=
  SimpleGraph.isCountablyUniversal_iff_hasExtensionProperty.trans
    SimpleGraph.hasExtensionProperty_def

/-- **Theorem 1.1 (§2.1).** A countable triangle-free graph is countably triangle-free universal
iff it satisfies the independent-set extension property `(iii_3)`. -/
theorem theorem1_triangle_free {V : Type*} [Countable V] (G : SimpleGraph V)
    (hcf : G.CliqueFree 3) :
    G.IsCountablyUniversalCliqueFree 3 ↔
      ∀ A B : Finset V, Disjoint A B → (∀ u ∈ A, ∀ v ∈ A, ¬ G.Adj u v) →
        ∃ z, z ∉ B ∧ (∀ u ∈ A, G.Adj z u) ∧ ∀ w ∈ B, ¬ G.Adj z w :=
  (SimpleGraph.isCountablyUniversalCliqueFree_iff_hasCliqueFreeExtensionProperty
    (by decide : 3 ≤ 3) hcf).trans SimpleGraph.hasCliqueFreeExtensionProperty_three_iff

/-- **Theorem 1.2 (§2.1).** For `s ≥ 3`, a countable `K_s`-free graph is countably `K_s`-free
universal iff it has the `s`-clique-free extension property `(iii_m)`. -/
theorem theorem1_clique_free {V : Type*} [Countable V] {s : ℕ} (hs : 3 ≤ s)
    (G : SimpleGraph V) (hcf : G.CliqueFree s) :
    G.IsCountablyUniversalCliqueFree s ↔ G.HasCliqueFreeExtensionProperty s :=
  SimpleGraph.isCountablyUniversalCliqueFree_iff_hasCliqueFreeExtensionProperty hs hcf

private lemma measurableSet_adj_at (u v : ℕ) :
    MeasurableSet {G : SimpleGraph ℕ | G.Adj u v} :=
  measurableSet_setOfPred.mpr ((SimpleGraph.measurable_iff_adj.mp measurable_id) u v)

private lemma measurableSet_extensionAt (A B : Finset ℕ) :
    MeasurableSet {G : SimpleGraph ℕ |
      ∃ z, z ∉ B ∧ (∀ u ∈ A, G.Adj z u) ∧ ∀ w ∈ B, ¬ G.Adj z w} := by
  rw [show {G : SimpleGraph ℕ | ∃ z, z ∉ B ∧ (∀ u ∈ A, G.Adj z u) ∧ ∀ w ∈ B, ¬ G.Adj z w} =
      ⋃ z : ℕ, {G : SimpleGraph ℕ | z ∉ B} ∩ (⋂ u ∈ A, {G : SimpleGraph ℕ | G.Adj z u}) ∩
        (⋂ w ∈ B, {G : SimpleGraph ℕ | ¬ G.Adj z w}) by ext G; simp [and_assoc]]
  exact MeasurableSet.iUnion fun z ↦ ((by by_cases hz : z ∈ B <;> simp [hz] :
      MeasurableSet {G : SimpleGraph ℕ | z ∉ B}).inter
    (Finset.measurableSet_biInter A fun u _ ↦ measurableSet_adj_at z u)).inter
    (Finset.measurableSet_biInter B fun w _ ↦ (measurableSet_adj_at z w).compl)

/-- The set of countable graphs on `ℕ` satisfying the extension property is Borel measurable. -/
theorem measurableSet_hasExtensionProperty :
    MeasurableSet {G : SimpleGraph ℕ | G.HasExtensionProperty} := by
  rw [show {G : SimpleGraph ℕ | G.HasExtensionProperty} = ⋂ A : Finset ℕ, ⋂ B : Finset ℕ,
      ⋂ (_ : Disjoint A B), {G : SimpleGraph ℕ |
        ∃ z, z ∉ B ∧ (∀ u ∈ A, G.Adj z u) ∧ ∀ w ∈ B, ¬ G.Adj z w} by
    ext G; simp only [Set.mem_ofPred_eq, SimpleGraph.hasExtensionProperty_def, Set.mem_iInter]]
  exact MeasurableSet.iInter fun A ↦ MeasurableSet.iInter fun B ↦
    MeasurableSet.iInter fun _ ↦ measurableSet_extensionAt A B

/-- The set of countably universal graphs on `ℕ` is Borel measurable. -/
theorem measurableSet_isCountablyUniversal :
    MeasurableSet {G : SimpleGraph ℕ | G.IsCountablyUniversal} := by
  simpa only [SimpleGraph.isCountablyUniversal_iff_hasExtensionProperty] using
    measurableSet_hasExtensionProperty

private lemma measurableSet_cliqueFree_comap {ι : Type*} [Countable ι] (f : ι → ℕ) (r : ℕ) :
    MeasurableSet {G : SimpleGraph ℕ | (G.comap f).CliqueFree r} := by
  rw [show {G : SimpleGraph ℕ | (G.comap f).CliqueFree r} = ⋂ t : Finset ι, ⋂ (_ : t.card = r),
      ⋃ u ∈ t, ⋃ v ∈ t, ⋃ (_ : u ≠ v), {G : SimpleGraph ℕ | ¬ G.Adj (f u) (f v)} by
    ext G; simp only [Set.mem_ofPred_eq, SimpleGraph.CliqueFree, SimpleGraph.isNClique_iff,
      SimpleGraph.isClique_iff, Finset.mem_coe, Set.Pairwise, SimpleGraph.comap_adj,
      Set.mem_iInter, Set.mem_iUnion, exists_prop]
    refine ⟨fun h t ht ↦ by_contra fun hc ↦ ?_, fun h t ⟨hcl, ht⟩ ↦ ?_⟩
    · push Not at hc; exact h t ⟨fun u hu v hv huv ↦ hc u hu v hv huv, ht⟩
    · obtain ⟨u, hu, v, hv, huv, hn⟩ := h t ht; exact hn (hcl hu hv huv)]
  exact MeasurableSet.iInter fun t ↦ MeasurableSet.iInter fun _ ↦
    Finset.measurableSet_biUnion t fun u _ ↦ Finset.measurableSet_biUnion t fun v _ ↦
      MeasurableSet.iUnion fun _ ↦ (measurableSet_adj_at (f u) (f v)).compl

/-- For every `s : ℕ`, the set of `K_s`-free graphs on `ℕ` is Borel measurable. -/
theorem measurableSet_cliqueFree (s : ℕ) :
    MeasurableSet {G : SimpleGraph ℕ | G.CliqueFree s} := by
  simpa only [SimpleGraph.comap_id] using measurableSet_cliqueFree_comap id s

/-- For every `s : ℕ`, the set of graphs on `ℕ` having the `s`-clique-free extension property is
Borel measurable. -/
theorem measurableSet_hasCliqueFreeExtensionProperty (s : ℕ) :
    MeasurableSet {G : SimpleGraph ℕ | G.HasCliqueFreeExtensionProperty s} := by
  rw [show {G : SimpleGraph ℕ | G.HasCliqueFreeExtensionProperty s} = ⋂ A : Finset ℕ,
      ⋂ B : Finset ℕ, ⋂ (_ : Disjoint A B), ({G | ¬ (G.induce A).CliqueFree (s - 1)} ∪
        {G : SimpleGraph ℕ | ∃ z, z ∉ B ∧ (∀ u ∈ A, G.Adj z u) ∧ ∀ w ∈ B, ¬ G.Adj z w}) by
    ext G; simp only [Set.mem_ofPred_eq, SimpleGraph.hasCliqueFreeExtensionProperty_def,
      Set.mem_iInter, Set.mem_union]
    exact forall₂_congr fun _ _ ↦ forall_congr' fun _ ↦ imp_iff_not_or]
  exact MeasurableSet.iInter fun A ↦ MeasurableSet.iInter fun B ↦ MeasurableSet.iInter fun _ ↦
    (measurableSet_cliqueFree_comap (Subtype.val : A → ℕ) (s - 1)).compl.union
      (measurableSet_extensionAt A B)

private lemma measurableSet_isCountablyUniversalCliqueFree_all (s : ℕ) :
    MeasurableSet {G : SimpleGraph ℕ | G.IsCountablyUniversalCliqueFree s} := by
  by_cases hs : 3 ≤ s
  · have h (G : SimpleGraph ℕ) :=
      SimpleGraph.isCountablyUniversalCliqueFree_iff_hasCliqueFreeExtensionProperty (G := G) hs
    rw [show {G : SimpleGraph ℕ | G.IsCountablyUniversalCliqueFree s} =
        {G | G.CliqueFree s} ∩ {G | G.HasCliqueFreeExtensionProperty s} by
      ext G; exact ⟨fun hU ↦ let hc := (SimpleGraph.isCountablyUniversalCliqueFree_iff.1 hU).1
          ⟨hc, (h G hc).1 hU⟩, fun ⟨hc, he⟩ ↦ (h G hc).2 he⟩]
    exact (measurableSet_cliqueFree s).inter (measurableSet_hasCliqueFreeExtensionProperty s)
  · have hemp : ∀ (P : SimpleGraph ℕ → Prop), (∀ G, ¬ P G) → MeasurableSet {G | P G} :=
      fun P h ↦ by rw [show {G | P G} = ∅ by ext G; simp [h]]; exact MeasurableSet.empty
    rcases (by omega : s = 0 ∨ s = 1 ∨ s = 2) with rfl | rfl | rfl
    · exact hemp _ fun _ hU ↦
        SimpleGraph.not_cliqueFree_zero (SimpleGraph.isCountablyUniversalCliqueFree_iff.1 hU).1
    · exact hemp _ fun _ hU ↦ (SimpleGraph.isCountablyUniversalCliqueFree_iff.1 hU).1 {0}
        (by simp [SimpleGraph.isNClique_iff])
    · exact Set.Subsingleton.measurableSet fun G₁ hG₁ G₂ hG₂ ↦
        (SimpleGraph.cliqueFree_two.1 (SimpleGraph.isCountablyUniversalCliqueFree_iff.1 hG₁).1
          ).trans (SimpleGraph.cliqueFree_two.1
            (SimpleGraph.isCountablyUniversalCliqueFree_iff.1 hG₂).1).symm

/-- For `s ≥ 3`, the set of countably `K_s`-free universal graphs on `ℕ` is Borel measurable. -/
theorem measurableSet_isCountablyUniversalCliqueFree {s : ℕ} (_hs : 3 ≤ s) :
    MeasurableSet {G : SimpleGraph ℕ | G.IsCountablyUniversalCliqueFree s} :=
  measurableSet_isCountablyUniversalCliqueFree_all s

end CountableCriteria

/-! ### 2. Measurable Universal Graphs and Vertex Randomization (§2.2) -/

section MeasurableCriteria

private def witnessSet {X : Type*} (E : Set (X × X)) (k t : ℕ) :
    Set (((Fin k → X) × (Fin t → X)) × X) :=
  {q | (∀ i : Fin k, (q.1.1 i, q.2) ∈ E) ∧ ∀ j : Fin t, (q.1.2 j, q.2) ∉ E}

private lemma measurableSet_witnessProd {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    {m : Measure X} [IsProbabilityMeasure m] [NullSingletonClass m]
    (M : MeasurableGraph X m) (k t : ℕ) : MeasurableSet (witnessSet M.edgeSet k t) := by
  rw [show witnessSet M.edgeSet k t = (⋂ i : Fin k, (fun q : ((Fin k → X) × (Fin t → X)) × X ↦
      (q.1.1 i, q.2)) ⁻¹' M.edgeSet) ∩ (⋂ j : Fin t, ((fun q : ((Fin k → X) × (Fin t → X)) × X ↦
        (q.1.2 j, q.2)) ⁻¹' M.edgeSet)ᶜ) by ext q; simp [witnessSet]]
  exact (MeasurableSet.iInter fun i ↦ M.measurable_edgeSet.preimage (((measurable_pi_apply i).comp
    (measurable_fst.comp measurable_fst)).prodMk measurable_snd)).inter
    (MeasurableSet.iInter fun j ↦ (M.measurable_edgeSet.preimage (((measurable_pi_apply j).comp
      (measurable_snd.comp measurable_fst)).prodMk measurable_snd)).compl)

private lemma measurable_witnessMeasure {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    {m : Measure X} [IsProbabilityMeasure m] [NullSingletonClass m]
    (M : MeasurableGraph X m) (k t : ℕ) :
    Measurable fun p : (Fin k → X) × (Fin t → X) ↦
      m (Prod.mk p ⁻¹' witnessSet M.edgeSet k t) :=
  measurable_measure_prodMk_left (ν := m) (measurableSet_witnessProd M k t)

private def witnessMiss {X : Type*} (E : Set (X × X)) (k t : ℕ)
    (Gset : Set ((Fin k → X) × (Fin t → X))) :
    Set (((Fin k → X) × (Fin t → X)) × (ℕ → X)) :=
  {q | q.1 ∈ Gset ∧ ∀ n : ℕ, q.2 n ∉ Prod.mk q.1 ⁻¹' witnessSet E k t}

private lemma measurableSet_witnessMiss {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    {m : Measure X} [IsProbabilityMeasure m] [NullSingletonClass m] (M : MeasurableGraph X m)
    {k t : ℕ} {Gset : Set ((Fin k → X) × (Fin t → X))} (hGm : MeasurableSet Gset) :
    MeasurableSet (witnessMiss M.edgeSet k t Gset) := by
  rw [show witnessMiss M.edgeSet k t Gset = (Prod.fst ⁻¹' Gset) ∩ ⋂ n : ℕ, {q :
      ((Fin k → X) × (Fin t → X)) × (ℕ → X) | (q.1, q.2 n) ∈ witnessSet M.edgeSet k t}ᶜ by
    ext q; simp [witnessMiss]]
  exact (hGm.preimage measurable_fst).inter (MeasurableSet.iInter fun n ↦
    ((measurableSet_witnessProd M k t).preimage
      (measurable_fst.prodMk ((measurable_pi_apply n).comp measurable_snd))).compl)

private lemma measurableSet_distinctCoords {X : Type*} [MeasurableSpace X] [MeasurableEq X]
    (k t : ℕ) :
    MeasurableSet {p : (Fin k → X) × (Fin t → X) | ∀ i : Fin k, ∀ j : Fin t, p.1 i ≠ p.2 j} := by
  rw [show {p : (Fin k → X) × (Fin t → X) | ∀ i : Fin k, ∀ j : Fin t, p.1 i ≠ p.2 j} =
      ⋂ i : Fin k, ⋂ j : Fin t, {p : (Fin k → X) × (Fin t → X) | p.1 i = p.2 j}ᶜ by ext p; simp]
  exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦
    (measurableSet_eq_fun ((measurable_pi_apply i).comp measurable_fst)
      ((measurable_pi_apply j).comp measurable_snd)).compl

private lemma measurableSet_injective_fin {X : Type*} [MeasurableSpace X] [MeasurableEq X]
    (k : ℕ) : MeasurableSet {u : Fin k → X | Function.Injective u} := by
  rw [show {u : Fin k → X | Function.Injective u} =
      ⋂ i : Fin k, ⋂ j : Fin k, ⋂ (_ : i ≠ j), {u : Fin k → X | u i = u j}ᶜ by
    ext u; simp only [Function.Injective, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_compl_iff]
    exact ⟨fun h i j hij hu ↦ hij (h hu), fun h i j hu ↦ by_contra fun hij ↦ h i j hij hu⟩]
  exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
    (measurableSet_eq_fun (measurable_pi_apply i) (measurable_pi_apply j)).compl

private lemma measurableSet_fromRel_cliqueFree {X : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] {m : Measure X} [IsProbabilityMeasure m] [NullSingletonClass m]
    (M : MeasurableGraph X m) (k r : ℕ) :
    MeasurableSet {x : Fin k → X |
      (SimpleGraph.fromRel fun i j ↦ (x i, x j) ∈ M.edgeSet).CliqueFree r} := by
  rw [show {x : Fin k → X |
        (SimpleGraph.fromRel fun i j ↦ (x i, x j) ∈ M.edgeSet).CliqueFree r} =
      ⋂ T : Finset (Fin k), ⋂ (_ : T.card = r), ⋃ i ∈ T, ⋃ j ∈ T, ⋃ (_ : i ≠ j),
        ((fun x : Fin k → X ↦ (x i, x j)) ⁻¹' M.edgeSet)ᶜ by
    ext x; simp only [Set.mem_ofPred_eq, SimpleGraph.CliqueFree, SimpleGraph.isNClique_iff,
      SimpleGraph.isClique_iff, Finset.mem_coe, Set.Pairwise, SimpleGraph.fromRel_adj,
      Set.mem_iInter, Set.mem_iUnion, Set.mem_compl_iff, Set.mem_preimage, exists_prop]
    refine ⟨fun h T hT ↦ by_contra fun hc ↦ ?_, fun h T ⟨hcl, hT⟩ ↦ ?_⟩
    · push Not at hc; exact h T ⟨fun i hi j hj hij ↦ ⟨hij, Or.inl (hc i hi j hj hij)⟩, hT⟩
    · obtain ⟨i, hi, j, hj, hij, hn⟩ := h T hT; exact (hcl hi hj hij).2.elim hn (M.symm · |> hn)]
  exact MeasurableSet.iInter fun T ↦ MeasurableSet.iInter fun _ ↦
    Finset.measurableSet_biUnion T fun i _ ↦ Finset.measurableSet_biUnion T fun j _ ↦
      MeasurableSet.iUnion fun _ ↦ (M.measurable_edgeSet.preimage
        ((measurable_pi_apply i).prodMk (measurable_pi_apply j))).compl

private lemma measurableSet_fromRel_isCliqueUniv {X : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] {m : Measure X} [IsProbabilityMeasure m] [NullSingletonClass m]
    (M : MeasurableGraph X m) (s : ℕ) :
    MeasurableSet {x : Fin s → X |
      (SimpleGraph.fromRel fun i j ↦ (x i, x j) ∈ M.edgeSet).IsClique Set.univ} := by
  rw [show {x : Fin s → X | (SimpleGraph.fromRel fun i j ↦
        (x i, x j) ∈ M.edgeSet).IsClique Set.univ} = ⋂ i : Fin s, ⋂ j : Fin s, ⋂ (_ : i ≠ j),
      (fun x : Fin s → X ↦ (x i, x j)) ⁻¹' M.edgeSet by
    ext x; simp only [Set.mem_ofPred_eq, SimpleGraph.isClique_iff, Set.Pairwise, Set.mem_univ,
      forall_true_left, SimpleGraph.fromRel_adj, Set.mem_iInter, Set.mem_preimage]
    exact ⟨fun h i j hij ↦ (h hij).2.elim id (M.symm ·),
      fun h i j hij ↦ ⟨hij, Or.inl (h i j hij)⟩⟩]
  exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
    M.measurable_edgeSet.preimage ((measurable_pi_apply i).prodMk (measurable_pi_apply j))

private lemma disjoint_range_of {α β : Type*} {f : α → ℕ} {g : β → ℕ}
    (h : ∀ a b, f a ≠ g b) : Disjoint (Set.range f) (Set.range g) := by
  rw [Set.disjoint_left]; rintro _ ⟨a, rfl⟩ ⟨b, hb⟩; exact h a b hb.symm

private lemma disjoint_range_lt_add (k t : ℕ) :
    Disjoint (Finset.range k) ((Finset.range t).image (k + ·)) := by
  rw [Finset.disjoint_left]; intro u hu huB
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 huB; rw [Finset.mem_range] at hu; omega

private def splitSeq {X : Type*} {k t : ℕ} (aIdx : Fin k → ℕ) (bIdx : Fin t → ℕ)
    (tailIdx : ℕ → ℕ) (x : ℕ → X) : ((Fin k → X) × (Fin t → X)) × (ℕ → X) :=
  ((fun i ↦ x (aIdx i), fun j ↦ x (bIdx j)), fun n ↦ x (tailIdx n))

private lemma measurable_splitSeq {X : Type*} [MeasurableSpace X] {k t : ℕ}
    (aIdx : Fin k → ℕ) (bIdx : Fin t → ℕ) (tailIdx : ℕ → ℕ) :
    Measurable (splitSeq (X := X) aIdx bIdx tailIdx) :=
  ((measurable_pi_iff.2 fun i ↦ measurable_pi_apply (aIdx i)).prodMk
    (measurable_pi_iff.2 fun j ↦ measurable_pi_apply (bIdx j))).prodMk
    (measurable_pi_iff.2 fun n ↦ measurable_pi_apply (tailIdx n))

private lemma infinitePi_map_pair_fin {X : Type*} [MeasurableSpace X] (m : Measure X)
    [IsProbabilityMeasure m] {k t : ℕ} {aIdx : Fin k → ℕ} {bIdx : Fin t → ℕ}
    (ha : Function.Injective aIdx) (hb : Function.Injective bIdx)
    (hab : Disjoint (Set.range aIdx) (Set.range bIdx)) :
    (Measure.infinitePi fun _ : ℕ ↦ m).map
        (fun x : ℕ → X ↦ (fun i ↦ x (aIdx i), fun j ↦ x (bIdx j))) =
      (Measure.pi fun _ : Fin k ↦ m).prod (Measure.pi fun _ : Fin t ↦ m) := by
  rw [TauCeti.Probability.infinitePi_map_pair_comp (fun _ : ℕ ↦ m) hb hab,
    Measure.map_infinitePi_infinitePi_of_inj ha, Measure.infinitePi_eq_pi,
    Measure.infinitePi_eq_pi]

private lemma infinitePi_map_pair_split_tail {X : Type*} [MeasurableSpace X] (m : Measure X)
    [IsProbabilityMeasure m] {k t : ℕ} {aIdx : Fin k → ℕ} {bIdx : Fin t → ℕ}
    {tailIdx : ℕ → ℕ} (ha : Function.Injective aIdx) (hb : Function.Injective bIdx)
    (htail : Function.Injective tailIdx) (hab : Disjoint (Set.range aIdx) (Set.range bIdx))
    (hatail : Disjoint (Set.range aIdx) (Set.range tailIdx))
    (hbtail : Disjoint (Set.range bIdx) (Set.range tailIdx)) :
    (Measure.infinitePi fun _ : ℕ ↦ m).map (splitSeq aIdx bIdx tailIdx) =
      ((Measure.pi fun _ : Fin k ↦ m).prod (Measure.pi fun _ : Fin t ↦ m)).prod
        (Measure.infinitePi fun _ : ℕ ↦ m) := by
  let e : Fin k ⊕ Fin t → ℕ := Sum.elim aIdx bIdx
  have hetail : Disjoint (Set.range e) (Set.range tailIdx) := by
    rw [Set.disjoint_left]; rintro _ ⟨c | d, rfl⟩ hn
    exacts [Set.disjoint_left.1 hatail ⟨c, rfl⟩ hn, Set.disjoint_left.1 hbtail ⟨d, rfl⟩ hn]
  let split : (Fin k ⊕ Fin t → X) → (Fin k → X) × (Fin t → X) :=
    fun w ↦ (fun i ↦ w (Sum.inl i), fun j ↦ w (Sum.inr j))
  have hs_m : Measurable split :=
    (measurable_pi_iff.2 fun i ↦ measurable_pi_apply (Sum.inl i)).prodMk
      (measurable_pi_iff.2 fun j ↦ measurable_pi_apply (Sum.inr j))
  have hs_map : ((Measure.infinitePi fun _ : ℕ ↦ m).map (fun x c ↦ x (e c))).map split =
      (Measure.pi fun _ : Fin k ↦ m).prod (Measure.pi fun _ : Fin t ↦ m) := by
    rw [Measure.map_map hs_m (measurable_pi_iff.2 fun c ↦ measurable_pi_apply (e c))]
    exact infinitePi_map_pair_fin m ha hb hab
  rw [show splitSeq (X := X) aIdx bIdx tailIdx = (Prod.map split id) ∘
      (fun x : ℕ → X ↦ (fun c ↦ x (e c), fun n ↦ x (tailIdx n))) from rfl,
    ← Measure.map_map (hs_m.prodMap measurable_id)
      ((measurable_pi_iff.2 fun c ↦ measurable_pi_apply (e c)).prodMk
        (measurable_pi_iff.2 fun n ↦ measurable_pi_apply (tailIdx n))),
    TauCeti.Probability.infinitePi_map_pair_comp (fun _ : ℕ ↦ m) htail hetail,
    ← Measure.map_prod_map _ _ hs_m measurable_id, Measure.map_id, hs_map]

private lemma ae_distinctCoords_prod {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    (m : Measure X) [IsProbabilityMeasure m] [NullSingletonClass m] (k t : ℕ) :
    ∀ᵐ p ∂((Measure.pi fun _ : Fin k ↦ m).prod (Measure.pi fun _ : Fin t ↦ m)),
      ∀ i : Fin k, ∀ j : Fin t, p.1 i ≠ p.2 j := by
  let aIdx : Fin k → ℕ := Fin.val; let bIdx : Fin t → ℕ := fun j ↦ k + j.1
  have hab : Disjoint (Set.range aIdx) (Set.range bIdx) :=
    disjoint_range_of fun i j h ↦ by dsimp [aIdx, bIdx] at h; omega
  have hφm : Measurable fun x : ℕ → X ↦ (fun i ↦ x (aIdx i), fun j ↦ x (bIdx j)) :=
    (measurable_pi_iff.2 fun i ↦ measurable_pi_apply (aIdx i)).prodMk
      (measurable_pi_iff.2 fun j ↦ measurable_pi_apply (bIdx j))
  rw [← infinitePi_map_pair_fin (X := X) m Fin.val_injective
      (fun _ _ h ↦ Fin.ext (Nat.add_left_cancel h)) hab,
    ae_map_iff hφm.aemeasurable (measurableSet_distinctCoords (X := X) k t), ae_all_iff]
  intro i; rw [ae_all_iff]; intro j
  exact TauCeti.Probability.ae_eval_ne_eval_infinitePi (fun _ : ℕ ↦ m)
    (by dsimp [aIdx, bIdx]; omega)

private lemma ae_injective_pi {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    (m : Measure X) [IsProbabilityMeasure m] [NullSingletonClass m] (k : ℕ) :
    ∀ᵐ x ∂(Measure.pi fun _ : Fin k ↦ m), Function.Injective x := by
  have hmap : (Measure.infinitePi fun _ : ℕ ↦ m).map (fun x (i : Fin k) ↦ x i.1) =
      Measure.pi fun _ : Fin k ↦ m := by
    rw [Measure.map_infinitePi_infinitePi_of_inj Fin.val_injective, Measure.infinitePi_eq_pi]
  rw [← hmap, ae_map_iff (measurable_pi_iff.2 fun i ↦ measurable_pi_apply i.1).aemeasurable
    (measurableSet_injective_fin (X := X) k)]
  have hall : ∀ p : {q : Fin k × Fin k // q.1 ≠ q.2},
      ∀ᵐ x ∂(Measure.infinitePi fun _ : ℕ ↦ m), x p.1.1.1 ≠ x p.1.2.1 := fun p ↦
    TauCeti.Probability.ae_eval_ne_eval_infinitePi (fun _ : ℕ ↦ m) (Fin.val_ne_of_ne p.2)
  exact (ae_all_iff.2 hall).mono fun x hx i j hij ↦ by by_contra hne; exact hx ⟨(i, j), hne⟩ hij

private lemma prod_measure_miss_eq_zero {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    {m : Measure X} [IsProbabilityMeasure m] [NullSingletonClass m]
    (M : MeasurableGraph X m) (k t : ℕ)
    (Gset : Set ((Fin k → X) × (Fin t → X))) (hGm : MeasurableSet Gset)
    (hGpos : ∀ p ∈ Gset, 0 < m (Prod.mk p ⁻¹' witnessSet M.edgeSet k t)) :
    let P := (Measure.pi fun _ : Fin k ↦ m).prod (Measure.pi fun _ : Fin t ↦ m)
    let μInf := Measure.infinitePi fun _ : ℕ ↦ m
    (P.prod μInf) (witnessMiss M.edgeSet k t Gset) = 0 := by
  intro P μInf
  let W := witnessSet M.edgeSet k t; have hWm : MeasurableSet W := measurableSet_witnessProd M k t
  let FailR (R : ℕ) : Set (((Fin k → X) × (Fin t → X)) × (ℕ → X)) :=
    {q | q.1 ∈ Gset ∧ ∀ n : Fin R, q.2 n.1 ∉ Prod.mk q.1 ⁻¹' W}
  have hFailRm (R : ℕ) : MeasurableSet (FailR R) := by
    rw [show FailR R = (Prod.fst ⁻¹' Gset) ∩ ⋂ n : Fin R,
        {q : ((Fin k → X) × (Fin t → X)) × (ℕ → X) | (q.1, q.2 n.1) ∈ W}ᶜ by ext q; simp [FailR]]
    exact (hGm.preimage measurable_fst).inter (MeasurableSet.iInter fun n ↦ (hWm.preimage
      (measurable_fst.prodMk ((measurable_pi_apply n.1).comp measurable_snd))).compl)
  classical
  let F (R : ℕ) (p : (Fin k → X) × (Fin t → X)) : ℝ≥0∞ :=
    if p ∈ Gset then (1 - m (Prod.mk p ⁻¹' W)) ^ R else 0
  have hmeas_FailR (R : ℕ) : (P.prod μInf) (FailR R) = ∫⁻ p, F R p ∂P := by
    rw [Measure.prod_apply (hFailRm R)]; refine lintegral_congr fun p ↦ ?_
    by_cases hp : p ∈ Gset
    · have hWpm : MeasurableSet (Prod.mk p ⁻¹' W) := hWm.preimage measurable_prodMk_left
      rw [show Prod.mk p ⁻¹' FailR R = Set.pi (Finset.range R) (fun _ ↦ (Prod.mk p ⁻¹' W)ᶜ) by
          ext y; exact ⟨fun ⟨_, h⟩ n hn ↦ h ⟨n, Finset.mem_range.1 hn⟩,
            fun h ↦ ⟨hp, fun n ↦ h n.1 (Finset.mem_range.2 n.isLt)⟩⟩,
        Measure.infinitePi_pi _ (fun _ _ ↦ hWpm.compl), Finset.prod_const, Finset.card_range,
        measure_compl hWpm (measure_ne_top m _), measure_univ]
      simp only [F, ite_eq_left_iff.mpr (fun h ↦ (h hp).elim)]
    · simp only [F, ite_eq_right_iff.mpr (fun h ↦ (hp h).elim),
        show Prod.mk p ⁻¹' FailR R = ∅ by ext y; simp [FailR, hp], measure_empty]
  have htend : Tendsto (fun R : ℕ ↦ ∫⁻ p, F R p ∂P) atTop (𝓝 0) := by
    rw [← lintegral_zero (μ := P)]
    refine tendsto_lintegral_of_dominated_convergence (fun _ ↦ (1 : ℝ≥0∞))
      (fun R ↦ Measurable.ite hGm ((measurable_const.sub
        (measurable_witnessMeasure M k t)).pow_const R) measurable_const)
      (fun _ ↦ Filter.Eventually.of_forall fun p ↦ by
        dsimp only [F]; split_ifs; exacts [pow_le_one₀ bot_le tsub_le_self, bot_le])
      (by rw [lintegral_const, measure_univ, one_mul]; exact ENNReal.one_ne_top)
      (Filter.Eventually.of_forall fun p ↦ by
        dsimp only [F]; split_ifs with hp
        · exact ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
            (ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero (hGpos p hp).ne')
        · exact tendsto_const_nhds)
  simp_rw [← hmeas_FailR] at htend
  exact le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds htend fun R ↦
    measure_mono fun q ⟨hq1, hq2⟩ ↦ ⟨hq1, fun n ↦ hq2 n.1⟩) bot_le

private lemma hasExtension_ae_of_witnessPos {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    {m : Measure X} [IsProbabilityMeasure m] [NullSingletonClass m]
    (M : MeasurableGraph X m) (Q : ∀ k : ℕ, (Fin k → X) → Prop)
    (hQm : ∀ k, MeasurableSet {u : Fin k → X | Q k u})
    (hpos : ∀ k t : ℕ, 1 ≤ k → 1 ≤ t →
      ∀ᵐ p ∂((Measure.pi fun _ : Fin k ↦ m).prod (Measure.pi fun _ : Fin t ↦ m)),
        (∀ i j, p.1 i ≠ p.2 j) → Q k p.1 →
          0 < m {z : X | (∀ i, (p.1 i, z) ∈ M.edgeSet) ∧ ∀ j, (p.2 j, z) ∉ M.edgeSet})
    (A B : Finset ℕ) (hAB : Disjoint A B) (hA : 1 ≤ A.card) (hB : 1 ≤ B.card) :
    ∀ᵐ x ∂(Measure.infinitePi fun _ : ℕ ↦ m),
      Q A.card (fun i ↦ x ((A.equivFin.symm i).1)) →
        ∃ z, z ∉ B ∧ (∀ u ∈ A, (vertexMap M.edgeSet x).Adj z u) ∧
          ∀ w ∈ B, ¬ (vertexMap M.edgeSet x).Adj z w := by
  let eA := A.equivFin.symm; let eB := B.equivFin.symm
  let aIdx : Fin A.card → ℕ := fun i ↦ (eA i).1; let bIdx : Fin B.card → ℕ := fun j ↦ (eB j).1
  let M₀ : ℕ := (A ∪ B).sup id + 1; let tailIdx : ℕ → ℕ := fun n ↦ M₀ + n
  have ha : Function.Injective aIdx := fun _ _ h ↦ eA.injective (Subtype.ext h)
  have hb : Function.Injective bIdx := fun _ _ h ↦ eB.injective (Subtype.ext h)
  have hlt_M₀ : ∀ u ∈ A ∪ B, u < M₀ := fun _ hu ↦ Nat.lt_succ_of_le (Finset.le_sup (f := id) hu)
  have hab : Disjoint (Set.range aIdx) (Set.range bIdx) := disjoint_range_of fun i j h ↦ by
    dsimp [aIdx, bIdx] at h; exact Finset.disjoint_left.1 hAB (eA i).2 (h ▸ (eB j).2)
  have hatail : Disjoint (Set.range aIdx) (Set.range tailIdx) := disjoint_range_of fun i n h ↦ by
    have := hlt_M₀ _ (Finset.mem_union_left B (eA i).2); dsimp [aIdx, tailIdx] at *; omega
  have hbtail : Disjoint (Set.range bIdx) (Set.range tailIdx) := disjoint_range_of fun j n h ↦ by
    have := hlt_M₀ _ (Finset.mem_union_right A (eB j).2); dsimp [bIdx, tailIdx] at *; omega
  let μInf := Measure.infinitePi fun _ : ℕ ↦ m
  let φ : (ℕ → X) → (Fin A.card → X) × (Fin B.card → X) :=
    fun x ↦ (fun i ↦ x (aIdx i), fun j ↦ x (bIdx j))
  have hφm : Measurable φ := (measurable_pi_iff.2 fun i ↦ measurable_pi_apply (aIdx i)).prodMk
    (measurable_pi_iff.2 fun j ↦ measurable_pi_apply (bIdx j))
  let W := witnessSet M.edgeSet A.card B.card
  let Bad : Set ((Fin A.card → X) × (Fin B.card → X)) :=
    {p | Q A.card p.1 ∧ m (Prod.mk p ⁻¹' W) = 0}
  have hBadm : MeasurableSet Bad := ((hQm A.card).preimage measurable_fst).inter
    ((measurable_witnessMeasure M A.card B.card) (measurableSet_singleton 0))
  have hφ_ae : ∀ᵐ x ∂μInf, φ x ∉ Bad := (ae_map_iff hφm.aemeasurable hBadm.compl).1 (by
    rw [infinitePi_map_pair_fin m ha hb hab]
    exact ((ae_distinctCoords_prod m A.card B.card).and (hpos A.card B.card hA hB)).mono
      fun p ⟨hd, hp⟩ ⟨hQ, h0⟩ ↦ (hp hd hQ).ne' h0)
  let Gset : Set ((Fin A.card → X) × (Fin B.card → X)) :=
    {p | Q A.card p.1 ∧ 0 < m (Prod.mk p ⁻¹' W)}
  have hGm : MeasurableSet Gset := ((hQm A.card).preimage measurable_fst).inter
    ((measurable_witnessMeasure M A.card B.card) measurableSet_Ioi)
  have hae_not_fail : ∀ᵐ x ∂μInf,
      splitSeq aIdx bIdx tailIdx x ∉ witnessMiss M.edgeSet A.card B.card Gset :=
    (ae_map_iff (measurable_splitSeq aIdx bIdx tailIdx).aemeasurable
      (measurableSet_witnessMiss M hGm).compl).1 (by
      rw [infinitePi_map_pair_split_tail m ha hb
          (fun _ _ h ↦ Nat.add_left_cancel h) hab hatail hbtail, ae_iff]
      simpa only [Set.mem_compl_iff, not_not, Set.ofPred_mem_eq] using
        prod_measure_miss_eq_zero M A.card B.card Gset hGm fun _ hp ↦ hp.2)
  refine (hφ_ae.and hae_not_fail).mono fun x ⟨hnb, hxf⟩ hQx ↦ ?_
  have hnot_all : ¬ ∀ n : ℕ, x (tailIdx n) ∉ Prod.mk (φ x) ⁻¹' W :=
    fun hall ↦ hxf ⟨⟨hQx, pos_iff_ne_zero.2 fun h0 ↦ hnb ⟨hQx, h0⟩⟩, hall⟩
  push Not at hnot_all; obtain ⟨n, hn1, hn2⟩ := hnot_all
  refine ⟨tailIdx n, fun hz ↦ by
      have := hlt_M₀ _ (Finset.mem_union_right A hz); dsimp [tailIdx] at *; omega,
    fun u hu ↦ (vertexMap_adj M.symm x _ u).2 ⟨fun hzu ↦ by
        have := hlt_M₀ _ (Finset.mem_union_left B (hzu ▸ hu)); dsimp [tailIdx] at *; omega,
      M.symm (by simpa [φ, aIdx] using hn1 (eA.symm ⟨u, hu⟩))⟩,
    fun w hw hzw ↦ (by simpa [φ, bIdx] using hn2 (eB.symm ⟨w, hw⟩) :
      (x w, x (tailIdx n)) ∉ M.edgeSet) (M.symm ((vertexMap_adj M.symm x _ w).1 hzw).2)⟩

private lemma hasExtension_ae_all_of_pos {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    {m : Measure X} [IsProbabilityMeasure m] [NullSingletonClass m]
    (M : MeasurableGraph X m) (Q : ∀ k : ℕ, (Fin k → X) → Prop)
    (hQm : ∀ k, MeasurableSet {u : Fin k → X | Q k u})
    (hQ1 : ∀ a : ℕ, ∀ u : Fin ({a} : Finset ℕ).card → X, Q ({a} : Finset ℕ).card u)
    (hpos : ∀ k t : ℕ, 1 ≤ k → 1 ≤ t →
      ∀ᵐ p ∂((Measure.pi fun _ : Fin k ↦ m).prod (Measure.pi fun _ : Fin t ↦ m)),
        (∀ i j, p.1 i ≠ p.2 j) → Q k p.1 →
          0 < m {z : X | (∀ i, (p.1 i, z) ∈ M.edgeSet) ∧ ∀ j, (p.2 j, z) ∉ M.edgeSet})
    (A B : Finset ℕ) (hAB : Disjoint A B) :
    ∀ᵐ x ∂(Measure.infinitePi fun _ : ℕ ↦ m),
      Q A.card (fun i ↦ x ((A.equivFin.symm i).1)) →
        ∃ z, z ∉ B ∧ (∀ u ∈ A, (vertexMap M.edgeSet x).Adj z u) ∧
          ∀ w ∈ B, ¬ (vertexMap M.edgeSet x).Adj z w := by
  rcases Finset.eq_empty_or_nonempty A with rfl | hAne <;>
    rcases Finset.eq_empty_or_nonempty B with rfl | hBne
  · exact Filter.Eventually.of_forall fun _ _ ↦ ⟨0, by simp, by simp, by simp⟩
  · refine (hasExtension_ae_of_witnessPos M Q hQm hpos {B.sup id + 1} B
      (Finset.disjoint_singleton_left.2 fun h ↦
        (Nat.lt_succ_of_le (Finset.le_sup (f := id) h)).ne rfl)
      (by simp) (Finset.card_pos.2 hBne)).mono fun x hx _ ↦
        let ⟨z, hzB, _, hzw⟩ := hx (hQ1 _ _); ⟨z, hzB, by simp, hzw⟩
  · refine (hasExtension_ae_of_witnessPos M Q hQm hpos A {A.sup id + 1}
      (Finset.disjoint_singleton_right.2 fun h ↦
        (Nat.lt_succ_of_le (Finset.le_sup (f := id) h)).ne rfl)
      (Finset.card_pos.2 hAne) (by simp)).mono fun x hx hQ ↦
        let ⟨z, _, hzu, _⟩ := hx hQ; ⟨z, by simp, hzu, by simp⟩
  · exact hasExtension_ae_of_witnessPos M Q hQm hpos A B hAB
      (Finset.card_pos.2 hAne) (Finset.card_pos.2 hBne)

private lemma witnessPos_mp_of_ae_range_ext {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    {m : Measure X} [IsProbabilityMeasure m] [NullSingletonClass m]
    (M : MeasurableGraph X m) (k t : ℕ) (Q : (Fin k → X) → Prop)
    (hQm : MeasurableSet {u : Fin k → X | Q u})
    (hEx : ∀ᵐ x ∂(Measure.infinitePi fun _ : ℕ ↦ m),
      Q (fun i : Fin k ↦ x i.1) →
        ∃ z, z ∉ (Finset.range t).image (k + ·) ∧
          (∀ u ∈ Finset.range k, (vertexMap M.edgeSet x).Adj z u) ∧
          ∀ w ∈ (Finset.range t).image (k + ·), ¬ (vertexMap M.edgeSet x).Adj z w) :
    ∀ᵐ p ∂((Measure.pi fun _ : Fin k ↦ m).prod (Measure.pi fun _ : Fin t ↦ m)),
      (∀ i j, p.1 i ≠ p.2 j) → Q p.1 →
        0 < m {z : X | (∀ i, (p.1 i, z) ∈ M.edgeSet) ∧ ∀ j, (p.2 j, z) ∉ M.edgeSet} := by
  let P := (Measure.pi fun _ : Fin k ↦ m).prod (Measure.pi fun _ : Fin t ↦ m)
  let μInf := Measure.infinitePi fun _ : ℕ ↦ m; let W := witnessSet M.edgeSet k t
  let Bad : Set ((Fin k → X) × (Fin t → X)) := {p | Q p.1 ∧ m (Prod.mk p ⁻¹' W) = 0}
  have hBadm : MeasurableSet Bad := (hQm.preimage measurable_fst).inter
    ((measurable_witnessMeasure M k t) (measurableSet_singleton 0))
  let aIdx : Fin k → ℕ := Fin.val; let bIdx : Fin t → ℕ := fun j ↦ k + j.1
  let tailIdx : ℕ → ℕ := fun n ↦ k + t + n; let Φ := splitSeq (X := X) aIdx bIdx tailIdx
  have hmap : μInf.map Φ = P.prod μInf := infinitePi_map_pair_split_tail m Fin.val_injective
    (fun _ _ h ↦ Fin.ext (Nat.add_left_cancel h)) (fun _ _ h ↦ Nat.add_left_cancel h)
    (disjoint_range_of fun i j h ↦ by dsimp [aIdx, bIdx] at h; omega)
    (disjoint_range_of fun i n h ↦ by dsimp [aIdx, tailIdx] at h; omega)
    (disjoint_range_of fun j n h ↦ by dsimp [bIdx, tailIdx] at h; omega)
  let Miss := witnessMiss M.edgeSet k t Bad
  have hMissm : MeasurableSet Miss := measurableSet_witnessMiss M hBadm
  have hMiss_eq : (P.prod μInf) Miss = P Bad := by
    rw [Measure.prod_apply hMissm, ← lintegral_indicator_one hBadm]
    refine lintegral_congr fun p ↦ ?_
    by_cases hp : p ∈ Bad
    · have hc : μInf (Prod.mk p ⁻¹' Miss)ᶜ = 0 := by
        rw [show (Prod.mk p ⁻¹' Miss)ᶜ = ⋃ n : ℕ, (fun y : ℕ → X ↦ y n) ⁻¹' (Prod.mk p ⁻¹' W) by
          ext y; simp [Miss, witnessMiss, W, hp]]
        exact measure_iUnion_null fun n ↦ by
          rw [← Measure.map_apply (measurable_pi_apply n)
              ((measurableSet_witnessProd M k t).preimage measurable_prodMk_left),
            Measure.infinitePi_map_eval]; exact hp.2
      rw [Set.indicator_of_mem hp, Pi.one_apply, ← measure_univ (μ := μInf),
        ← measure_add_measure_compl (hMissm.preimage measurable_prodMk_left), hc, add_zero]
    · rw [Set.indicator_of_notMem hp,
        show Prod.mk p ⁻¹' Miss = ∅ by ext y; simp [Miss, witnessMiss, hp], measure_empty]
  have hsub_zero : μInf (Φ ⁻¹' Miss) = 0 := by
    refine measure_mono_null (fun x hx ↦ ?_) (ae_iff.1 hEx)
    intro hExx; obtain ⟨z, hzB, hzA, hznB⟩ := hExx hx.1.1
    have hge : k + t ≤ z := by_contra fun hlt ↦ by
      rcases lt_or_ge z k with hzk | _
      · exact (vertexMap M.edgeSet x).loopless.irrefl z (hzA z (Finset.mem_range.2 hzk))
      · exact hzB (Finset.mem_image.2 ⟨z - k, Finset.mem_range.2 (by omega), by omega⟩)
    refine hx.2 (z - (k + t)) ⟨fun i ↦ ?_, fun j ↦ ?_⟩
    · have hadj := (vertexMap_adj M.symm x z (aIdx i)).1 (hzA _ (Finset.mem_range.2 i.isLt))
      dsimp only [W, witnessSet, Φ, splitSeq, Set.mem_ofPred_eq]
      rw [show tailIdx (z - (k + t)) = z by dsimp [tailIdx]; omega]; exact M.symm hadj.2
    · have hjB : bIdx j ∈ (Finset.range t).image (k + ·) :=
        Finset.mem_image.2 ⟨j.1, Finset.mem_range.2 j.isLt, rfl⟩
      intro hmem; dsimp only [W, witnessSet, Φ, splitSeq, Set.mem_ofPred_eq] at hmem
      rw [show tailIdx (z - (k + t)) = z by dsimp [tailIdx]; omega] at hmem
      exact hznB _ hjB ((vertexMap_adj M.symm x z (bIdx j)).2
        ⟨fun h ↦ hzB (h ▸ hjB), M.symm hmem⟩)
  have hae_not_bad : ∀ᵐ p ∂P, p ∉ Bad := ae_iff.2 (by
    simpa only [not_not, Set.ofPred_mem_eq] using show P Bad = 0 by
      rw [← hMiss_eq, ← hmap, Measure.map_apply (measurable_splitSeq aIdx bIdx tailIdx) hMissm]
      exact hsub_zero)
  exact hae_not_bad.mono fun p hp _ hQp ↦ by_contra fun hle ↦
    hp ⟨hQp, le_antisymm (not_lt.1 hle) bot_le⟩

private lemma ae_forall_disjoint_finset {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (P : Finset ℕ → Finset ℕ → α → Prop)
    (h : ∀ A B : Finset ℕ, Disjoint A B → ∀ᵐ x ∂μ, P A B x) :
    ∀ᵐ x ∂μ, ∀ A B : Finset ℕ, Disjoint A B → P A B x :=
  (ae_all_iff.2 fun p : {q : Finset ℕ × Finset ℕ // Disjoint q.1 q.2} ↦
    h p.1.1 p.1.2 p.2).mono fun _ hx A B hAB ↦ hx ⟨(A, B), hAB⟩

private lemma isUniversal_of_witnessPos_pos {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    {m : Measure X} [IsProbabilityMeasure m] [NullSingletonClass m] {M : MeasurableGraph X m}
    (hpure : M.IsPure)
    (hpos : ∀ k t : ℕ, 1 ≤ k → 1 ≤ t →
      ∀ᵐ p ∂((Measure.pi fun _ : Fin k ↦ m).prod (Measure.pi fun _ : Fin t ↦ m)),
        (∀ i j, p.1 i ≠ p.2 j) →
          0 < m {z : X | (∀ i, (p.1 i, z) ∈ M.edgeSet) ∧ ∀ j, (p.2 j, z) ∉ M.edgeSet}) :
    M.IsUniversal := by
  refine (MeasurableGraph.isUniversal_iff M).2 ⟨hpure, ?_⟩
  refine (ae_forall_disjoint_finset _ _ fun A B hAB ↦
    (hasExtension_ae_all_of_pos M (fun _ _ ↦ True) (fun _ ↦ MeasurableSet.univ)
      (fun _ _ ↦ trivial) (fun k t hk ht ↦ (hpos k t hk ht).mono fun p hp hd _ ↦ hp hd)
      A B hAB).mono fun x hx ↦ hx trivial).mono fun x hx ↦
    SimpleGraph.isCountablyUniversal_iff_hasExtensionProperty.2
      (SimpleGraph.hasExtensionProperty_def.2 hx)

/-- **Theorem 2.1 (§2.2).** A pure measurable graph `(X, m, E)` is universal iff for all
`k, t : ℕ` and `(m^k × m^t)`-almost all disjoint tuples `x : Fin k → X`, `y : Fin t → X`,
the common witness set `(⋂ i, E_{x_i}) ∩ (⋂ j, E'_{y_j})` has positive `m`-measure. -/
theorem theorem2_universal_iff {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    {m : Measure X} [IsProbabilityMeasure m] [NullSingletonClass m]
    {M : MeasurableGraph X m} (hpure : M.IsPure) :
    M.IsUniversal ↔
      ∀ k t : ℕ,
        ∀ᵐ p ∂((Measure.pi fun _ : Fin k ↦ m).prod (Measure.pi fun _ : Fin t ↦ m)),
          (∀ i j, p.1 i ≠ p.2 j) →
            0 < m {z : X | (∀ i, (p.1 i, z) ∈ M.edgeSet) ∧ ∀ j, (p.2 j, z) ∉ M.edgeSet} := by
  refine ⟨fun hU k t ↦ ?_, fun hpos ↦ isUniversal_of_witnessPos_pos hpure fun k t _ _ ↦ hpos k t⟩
  exact (witnessPos_mp_of_ae_range_ext M k t (fun _ ↦ True) MeasurableSet.univ
    (((MeasurableGraph.isUniversal_iff M).1 hU).2.mono fun x hx _ ↦
      SimpleGraph.hasExtensionProperty_def.1
        (SimpleGraph.isCountablyUniversal_iff_hasExtensionProperty.1 hx)
        _ _ (disjoint_range_lt_add k t))).mono fun p hp hd ↦ hp hd trivial

/-- **Theorem 2.1 (positive-cardinality form, §2.2).** Same characterization restricting to
`1 ≤ k` and `1 ≤ t`. -/
theorem theorem2_universal_iff_pos {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    {m : Measure X} [IsProbabilityMeasure m] [NullSingletonClass m]
    {M : MeasurableGraph X m} (hpure : M.IsPure) :
    M.IsUniversal ↔
      ∀ k t : ℕ, 1 ≤ k → 1 ≤ t →
        ∀ᵐ p ∂((Measure.pi fun _ : Fin k ↦ m).prod (Measure.pi fun _ : Fin t ↦ m)),
          (∀ i j, p.1 i ≠ p.2 j) →
            0 < m {z : X | (∀ i, (p.1 i, z) ∈ M.edgeSet) ∧ ∀ j, (p.2 j, z) ∉ M.edgeSet} :=
  ⟨fun h k t _ _ ↦ (theorem2_universal_iff hpure).1 h k t, isUniversal_of_witnessPos_pos hpure⟩

private lemma cliqueFree_ae_iff_fromRel {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    {m : Measure X} [IsProbabilityMeasure m] [NullSingletonClass m]
    (M : MeasurableGraph X m) (s : ℕ) :
    (∀ᵐ x ∂(Measure.infinitePi fun _ : ℕ ↦ m), (vertexMap M.edgeSet x).CliqueFree s) ↔
      ∀ᵐ y ∂(Measure.pi fun _ : Fin s ↦ m),
        ¬ (SimpleGraph.fromRel fun i j ↦ (y i, y j) ∈ M.edgeSet).IsClique Set.univ := by
  let μInf := Measure.infinitePi fun _ : ℕ ↦ m
  have hm_set : MeasurableSet {y : Fin s → X |
      ¬ (SimpleGraph.fromRel fun i j ↦ (y i, y j) ∈ M.edgeSet).IsClique Set.univ} :=
    (measurableSet_fromRel_isCliqueUniv M s).compl
  constructor
  · intro hcf
    have hmap : μInf.map (fun x (i : Fin s) ↦ x i.1) = Measure.pi fun _ : Fin s ↦ m := by
      rw [Measure.map_infinitePi_infinitePi_of_inj Fin.val_injective, Measure.infinitePi_eq_pi]
    rw [← hmap, ae_map_iff (measurable_pi_iff.2 fun i ↦ measurable_pi_apply i.1).aemeasurable
      hm_set]
    refine hcf.mono fun x hx hcl ↦ hx (Finset.univ.image (Fin.val : Fin s → ℕ))
      ⟨fun u hu v hv huv ↦ ?_,
        by rw [Finset.card_image_of_injective _ Fin.val_injective, Finset.card_fin]⟩
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hu)
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hv)
    rw [vertexMap_adj M.symm]
    exact ⟨huv, (hcl (Set.mem_univ i) (Set.mem_univ j) (fun h ↦ huv (congrArg Fin.val h))).2.elim
      id (fun h ↦ M.symm h)⟩
  · intro hno
    have hcl_ae : ∀ t : {T : Finset ℕ // T.card = s},
        ∀ᵐ x ∂μInf, ¬ (vertexMap M.edgeSet x).IsNClique s t.1 := by
      rintro ⟨t, ht⟩; let e : Fin s ≃ t := (t.equivFinOfCardEq ht).symm
      let idx : Fin s → ℕ := fun i ↦ (e i).1
      have hidx : Function.Injective idx := fun _ _ h ↦ e.injective (Subtype.ext h)
      have hmap : μInf.map (fun x i ↦ x (idx i)) = Measure.pi fun _ : Fin s ↦ m := by
        rw [Measure.map_infinitePi_infinitePi_of_inj hidx, Measure.infinitePi_eq_pi]
      refine ((ae_map_iff (measurable_pi_iff.2 fun i : Fin s ↦
          measurable_pi_apply (X := fun _ : ℕ ↦ X) (idx i)).aemeasurable hm_set).1
          (hmap.symm ▸ hno)).mono fun x hx hnt ↦ hx fun i _ j _ hij ↦ ?_
      have hadj := hnt.isClique (e i).2 (e j).2 (fun h ↦ hij (hidx h))
      rw [vertexMap_adj M.symm] at hadj; exact ⟨hij, Or.inl hadj.2⟩
    exact (ae_all_iff.2 hcl_ae).mono fun x hx t hnt ↦ hx ⟨t, hnt.card_eq⟩ hnt

private lemma induce_cliqueFree_iff_fromRel {X : Type*} {E : Set (X × X)}
    (hEs : ∀ ⦃a b : X⦄, (a, b) ∈ E → (b, a) ∈ E) (x : ℕ → X) (A : Finset ℕ) (r : ℕ) :
    ((vertexMap E x).induce A).CliqueFree r ↔
      (SimpleGraph.fromRel fun i j : Fin A.card ↦
        (x (A.equivFin.symm i).1, x (A.equivFin.symm j).1) ∈ E).CliqueFree r := by
  let e := A.equivFin
  let hiso : (vertexMap E x).induce A ≃g SimpleGraph.fromRel fun i j : Fin A.card ↦
      (x (A.equivFin.symm i).1, x (A.equivFin.symm j).1) ∈ E :=
    ⟨e, fun {u v} ↦ by
      rw [SimpleGraph.fromRel_adj, SimpleGraph.induce_adj, vertexMap_adj hEs,
        e.symm_apply_apply, e.symm_apply_apply]
      exact ⟨fun ⟨hne, hm⟩ ↦ ⟨fun h ↦ hne (congrArg e (Subtype.ext h)), hm.elim id (hEs ·)⟩,
        fun ⟨hne, hm⟩ ↦ ⟨fun h ↦ hne (congrArg Subtype.val (e.injective h)), Or.inl hm⟩⟩⟩
  exact ⟨fun h ↦ h.comap hiso.symm.toEmbedding.isContained,
    fun h ↦ h.comap hiso.toEmbedding.isContained⟩

private lemma induce_range_cliqueFree_of_fromRel {X : Type*} {E : Set (X × X)}
    (hEs : ∀ ⦃a b : X⦄, (a, b) ∈ E → (b, a) ∈ E) (x : ℕ → X) (k r : ℕ)
    (hcf : (SimpleGraph.fromRel fun i j : Fin k ↦ (x i.1, x j.1) ∈ E).CliqueFree r) :
    ((vertexMap E x).induce (Finset.range k)).CliqueFree r := by
  let hiso : (vertexMap E x).induce (Finset.range k) ↪g
      SimpleGraph.fromRel fun i j : Fin k ↦ (x i.1, x j.1) ∈ E :=
    ⟨⟨fun u ↦ ⟨u.1, Finset.mem_range.1 u.2⟩,
        fun {u v} h ↦ Subtype.ext (congrArg Fin.val h)⟩,
      fun {u v} ↦ by
        rw [SimpleGraph.fromRel_adj, SimpleGraph.induce_adj, vertexMap_adj hEs]
        exact ⟨fun ⟨hne, hm⟩ ↦ ⟨fun h ↦ hne (Fin.ext h), hm.elim id (hEs ·)⟩,
          fun ⟨hne, hm⟩ ↦ ⟨fun h ↦ hne (congrArg Fin.val h), Or.inl hm⟩⟩⟩
  exact hcf.comap hiso.isContained

private lemma isCliqueFreeUniversal_of_pos {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    {m : Measure X} [IsProbabilityMeasure m] [NullSingletonClass m] {M : MeasurableGraph X m}
    (hpure : M.IsPure) {s : ℕ} (hs : 3 ≤ s)
    (hno : ∀ᵐ x ∂(Measure.pi fun _ : Fin s ↦ m),
      ¬ (SimpleGraph.fromRel fun i j ↦ (x i, x j) ∈ M.edgeSet).IsClique Set.univ)
    (hpos : ∀ k t : ℕ, 1 ≤ k → 1 ≤ t →
      ∀ᵐ p ∂((Measure.pi fun _ : Fin k ↦ m).prod (Measure.pi fun _ : Fin t ↦ m)),
        (∀ i j, p.1 i ≠ p.2 j) →
        (SimpleGraph.fromRel fun i j ↦ (p.1 i, p.1 j) ∈ M.edgeSet).CliqueFree (s - 1) →
          0 < m {z : X | (∀ i, (p.1 i, z) ∈ M.edgeSet) ∧ ∀ j, (p.2 j, z) ∉ M.edgeSet}) :
    M.IsCliqueFreeUniversal s := by
  refine (MeasurableGraph.isCliqueFreeUniversal_iff M s).2 ⟨hpure, ?_⟩
  have hext_ae : ∀ᵐ x ∂(Measure.infinitePi fun _ : ℕ ↦ m),
      (vertexMap M.edgeSet x).HasCliqueFreeExtensionProperty s :=
    (ae_forall_disjoint_finset _ _ fun A B hAB ↦
      (hasExtension_ae_all_of_pos M
        (fun _ u ↦ (SimpleGraph.fromRel fun i j ↦ (u i, u j) ∈ M.edgeSet).CliqueFree (s - 1))
        (fun k ↦ measurableSet_fromRel_cliqueFree M k (s - 1))
        (fun _ _ ↦ SimpleGraph.cliqueFree_of_card_lt (by simp; omega)) hpos A B hAB).mono
        fun x hx hAcf ↦ hx ((induce_cliqueFree_iff_fromRel M.symm x A (s - 1)).1 hAcf)).mono
      fun x hx ↦ SimpleGraph.hasCliqueFreeExtensionProperty_def.2 hx
  exact ((cliqueFree_ae_iff_fromRel M s).2 hno |>.and hext_ae).mono fun x ⟨hcf, hext⟩ ↦
    (SimpleGraph.isCountablyUniversalCliqueFree_iff_hasCliqueFreeExtensionProperty hs hcf).2 hext

/-- **Theorem 2.2 (§2.2).** For `s ≥ 3`, a pure measurable graph `(X, m, E)` is `K_s`-free
universal iff almost no `s`-tuple forms a `K_s` and for all `k, t : ℕ` and `(m^k × m^t)`-almost
all disjoint tuples `(x, y)` with `K_{s-1}`-free induced subgraph on `x`, the common witness set
`(⋂ i, E_{x_i}) ∩ (⋂ j, E'_{y_j})` has positive `m`-measure. -/
theorem theorem2_clique_free_iff {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    {m : Measure X} [IsProbabilityMeasure m] [NullSingletonClass m]
    {M : MeasurableGraph X m} (hpure : M.IsPure) {s : ℕ} (hs : 3 ≤ s) :
    M.IsCliqueFreeUniversal s ↔
      (∀ᵐ x ∂(Measure.pi fun _ : Fin s ↦ m),
        ¬ (SimpleGraph.fromRel fun i j ↦ (x i, x j) ∈ M.edgeSet).IsClique Set.univ) ∧
      ∀ k t : ℕ,
        ∀ᵐ p ∂((Measure.pi fun _ : Fin k ↦ m).prod (Measure.pi fun _ : Fin t ↦ m)),
          (∀ i j, p.1 i ≠ p.2 j) →
          (SimpleGraph.fromRel fun i j ↦ (p.1 i, p.1 j) ∈ M.edgeSet).CliqueFree (s - 1) →
            0 < m {z : X | (∀ i, (p.1 i, z) ∈ M.edgeSet) ∧ ∀ j, (p.2 j, z) ∉ M.edgeSet} := by
  refine ⟨fun hU ↦ ?_, fun ⟨hno, hpos⟩ ↦ isCliqueFreeUniversal_of_pos hpure hs hno fun k t _ _ ↦
    hpos k t⟩
  have hU' := ((MeasurableGraph.isCliqueFreeUniversal_iff M s).1 hU).2
  refine ⟨(cliqueFree_ae_iff_fromRel M s).1
    (hU'.mono fun x hx ↦ (SimpleGraph.isCountablyUniversalCliqueFree_iff.1 hx).1), fun k t ↦ ?_⟩
  exact witnessPos_mp_of_ae_range_ext M k t
    (fun u ↦ (SimpleGraph.fromRel fun i j ↦ (u i, u j) ∈ M.edgeSet).CliqueFree (s - 1))
    (measurableSet_fromRel_cliqueFree M k (s - 1))
    (hU'.mono fun x hx hcfx ↦ SimpleGraph.hasCliqueFreeExtensionProperty_def.1
      ((SimpleGraph.isCountablyUniversalCliqueFree_iff_hasCliqueFreeExtensionProperty hs
        (SimpleGraph.isCountablyUniversalCliqueFree_iff.1 hx).1).1 hx)
      _ _ (disjoint_range_lt_add k t)
      (induce_range_cliqueFree_of_fromRel M.symm x k (s - 1) hcfx))

/-- **Theorem 2.2 (positive-cardinality form, §2.2).** Same characterization restricting to
`1 ≤ k` and `1 ≤ t`. -/
theorem theorem2_clique_free_iff_pos {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    {m : Measure X} [IsProbabilityMeasure m] [NullSingletonClass m]
    {M : MeasurableGraph X m} (hpure : M.IsPure) {s : ℕ} (hs : 3 ≤ s) :
    M.IsCliqueFreeUniversal s ↔
      (∀ᵐ x ∂(Measure.pi fun _ : Fin s ↦ m),
        ¬ (SimpleGraph.fromRel fun i j ↦ (x i, x j) ∈ M.edgeSet).IsClique Set.univ) ∧
      ∀ k t : ℕ, 1 ≤ k → 1 ≤ t →
        ∀ᵐ p ∂((Measure.pi fun _ : Fin k ↦ m).prod (Measure.pi fun _ : Fin t ↦ m)),
          (∀ i j, p.1 i ≠ p.2 j) →
          (SimpleGraph.fromRel fun i j ↦ (p.1 i, p.1 j) ∈ M.edgeSet).CliqueFree (s - 1) →
            0 < m {z : X | (∀ i, (p.1 i, z) ∈ M.edgeSet) ∧ ∀ j, (p.2 j, z) ∉ M.edgeSet} :=
  ⟨fun h ↦ let h' := (theorem2_clique_free_iff hpure hs).1 h; ⟨h'.1, fun k t _ _ ↦ h'.2 k t⟩,
    fun ⟨hno, hpos⟩ ↦ isCliqueFreeUniversal_of_pos hpure hs hno hpos⟩

private lemma vertexMeasure_eq_one_of_ae {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    {m : Measure X} [IsProbabilityMeasure m] [NullSingletonClass m] (M : MeasurableGraph X m)
    {S : Set (SimpleGraph ℕ)} (hSm : MeasurableSet S)
    (hae : ∀ᵐ x ∂(Measure.infinitePi fun _ : ℕ ↦ m), vertexMap M.edgeSet x ∈ S) :
    IsPermInvariant M.vertexMeasure ∧ IsPermErgodic M.vertexMeasure ∧ M.vertexMeasure S = 1 := by
  have herg : IsPermErgodic M.vertexMeasure :=
    MeasurableGraph.vertexMeasure_def M ▸ isPermErgodic_infiniteSampleLaw M.toGraphon
  refine ⟨(isPermErgodic_iff M.vertexMeasure).1 herg |>.1, herg, ?_⟩
  rw [MeasurableGraph.vertexMeasure_eq_map_infinitePi,
    Measure.map_apply (measurable_vertexMap M.measurable_edgeSet) hSm,
    ← measure_univ (μ := Measure.infinitePi fun _ : ℕ ↦ m),
    ← measure_add_measure_compl (hSm.preimage (measurable_vertexMap M.measurable_edgeSet)),
    show (vertexMap M.edgeSet ⁻¹' S)ᶜ = {x | ¬ vertexMap M.edgeSet x ∈ S} by ext x; simp,
    ae_iff.1 hae, add_zero]

/-- **Theorem 3.1 (§2.2).** The vertex randomization law `M.vertexMeasure` of a universal
measurable graph `(X, m, E)` is a permutation-invariant, permutation-ergodic probability measure
concentrated on the set of countably universal graphs on `ℕ`. -/
theorem theorem3_universal {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    {m : Measure X} [IsProbabilityMeasure m] [NullSingletonClass m]
    {M : MeasurableGraph X m} (hM : M.IsUniversal) :
    IsPermInvariant M.vertexMeasure ∧
      IsPermErgodic M.vertexMeasure ∧
      M.vertexMeasure {G : SimpleGraph ℕ | G.IsCountablyUniversal} = 1 :=
  vertexMeasure_eq_one_of_ae M measurableSet_isCountablyUniversal
    ((MeasurableGraph.isUniversal_iff M).1 hM).2

/-- **Theorem 3.2 (§2.2).** The vertex randomization law `M.vertexMeasure` of a `K_s`-free
universal measurable graph `(X, m, E)` is a permutation-invariant, permutation-ergodic probability
measure concentrated on the set of countably `K_s`-free universal graphs on `ℕ`. -/
theorem theorem3_clique_free {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    {m : Measure X} [IsProbabilityMeasure m] [NullSingletonClass m]
    {M : MeasurableGraph X m} {s : ℕ} (hM : M.IsCliqueFreeUniversal s) :
    IsPermInvariant M.vertexMeasure ∧
      IsPermErgodic M.vertexMeasure ∧
      M.vertexMeasure {G : SimpleGraph ℕ | G.IsCountablyUniversalCliqueFree s} = 1 :=
  vertexMeasure_eq_one_of_ae M (measurableSet_isCountablyUniversalCliqueFree_all s)
    ((MeasurableGraph.isCliqueFreeUniversal_iff M s).1 hM).2

/-- **Cylinder probability formula (§2.2, `main.tex:445`).** For any measurable graph `(X, m, E)`,
the probability that `G.restrictFin n = A` under `M.vertexMeasure` equals the `m^n`-measure of
tuples `(x_1, …, x_n)` realizing `A` along `E`. -/
theorem cylinder_formula {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    {m : Measure X} [IsProbabilityMeasure m] [NullSingletonClass m]
    (M : MeasurableGraph X m) (n : ℕ) (A : SimpleGraph (Fin n)) :
    M.vertexMeasure {G : SimpleGraph ℕ | G.restrictFin n = A} =
      (Measure.pi fun _ : Fin n ↦ m)
        {x : Fin n → X | ∀ i j : Fin n, i ≠ j → (A.Adj i j ↔ (x i, x j) ∈ M.edgeSet)} := by
  rw [MeasurableGraph.vertexMeasure_def, MeasurableGraph.toGraphon_def,
    infiniteSampleLaw_ofRel_restrictFin_eq]

end MeasurableCriteria

/-! ### 3. Topologically Universal Graphs, Atomic Counterexample, and Group Invariance (§2.3) -/

section TopologicalCriteria

private lemma toMeasurableGraph_isPure_of_window {X : Type*} [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] {T : TopologicalGraph X}
    (m : Measure X) [IsProbabilityMeasure m] [NullSingletonClass m] [Measure.IsOpenPosMeasure m]
    (hwin : ∀ x y : X, x ≠ y → (interior (T.commonWindow {x} {y})).Nonempty) :
    (T.toMeasurableGraph m).IsPure := by
  rw [MeasurableGraph.isPure_iff_ae_nbrs]
  refine ⟨∅, MeasurableSet.empty, measure_empty, fun x _ y _ hxy ↦ by_contra fun hne ↦ ?_⟩
  have hae : ∀ᵐ z ∂m, z ∉ T.commonWindow {x} {y} := hxy.mono fun z hz hmem ↦ by
    rw [TopologicalGraph.mem_commonWindow] at hmem
    simp only [MeasurableGraph.mem_nbrs, TopologicalGraph.toMeasurableGraph_edgeSet] at hz
    exact hmem.2 y (Finset.mem_singleton_self y) (hz.mp (hmem.1 x (Finset.mem_singleton_self x)))
  exact (Measure.measure_pos_of_nonempty_interior m (hwin x y hne)).ne'
    (by simpa only [not_not, Set.ofPred_mem_eq] using ae_iff.1 hae)

private lemma disjoint_image_of_distinct {X : Type*} [DecidableEq X] {k t : ℕ}
    {p : (Fin k → X) × (Fin t → X)} (hp : ∀ i j, p.1 i ≠ p.2 j) :
    Disjoint (Finset.univ.image p.1) (Finset.univ.image p.2) :=
  Finset.disjoint_left.2 fun _ hA hB ↦ let ⟨i, _, hi⟩ := Finset.mem_image.1 hA
    let ⟨j, _, hj⟩ := Finset.mem_image.1 hB; hp i j (hi.trans hj.symm)

private lemma measure_commonWindow_pos {X : Type*} [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] [DecidableEq X] (T : TopologicalGraph X) (m : Measure X)
    [IsProbabilityMeasure m] [NullSingletonClass m] [Measure.IsOpenPosMeasure m] {k t : ℕ}
    (p : (Fin k → X) × (Fin t → X))
    (hint : (interior (T.commonWindow (Finset.univ.image p.1)
      (Finset.univ.image p.2))).Nonempty) :
    0 < m {z : X | (∀ i, (p.1 i, z) ∈ (T.toMeasurableGraph m).edgeSet) ∧
      ∀ j, (p.2 j, z) ∉ (T.toMeasurableGraph m).edgeSet} := by
  rw [show {z : X | (∀ i, (p.1 i, z) ∈ (T.toMeasurableGraph m).edgeSet) ∧ ∀ j,
        (p.2 j, z) ∉ (T.toMeasurableGraph m).edgeSet} =
      T.commonWindow (Finset.univ.image p.1) (Finset.univ.image p.2) by
    ext z; simp [TopologicalGraph.mem_commonWindow]]
  exact Measure.measure_pos_of_nonempty_interior m hint

/-- **Theorem 4.1 (§2.3, repaired with `[NullSingletonClass m]`).** Every topologically universal
graph `(X, E)` equipped with an atomless nondegenerate Borel probability measure `m` is a
universal measurable graph. -/
theorem theorem4_universal {X : Type*} [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] {T : TopologicalGraph X}
    (m : Measure X) [IsProbabilityMeasure m] [NullSingletonClass m]
    [Measure.IsOpenPosMeasure m] (hT : T.IsTopologicallyUniversal) :
    (T.toMeasurableGraph m).IsUniversal := by
  classical
  rw [TopologicalGraph.isTopologicallyUniversal_iff] at hT
  have hpure : (T.toMeasurableGraph m).IsPure :=
    toMeasurableGraph_isPure_of_window m fun x y hxy ↦
      hT.2 {x} {y} (Finset.disjoint_singleton.2 hxy)
  rw [theorem2_universal_iff hpure]
  exact fun _ _ ↦ Filter.Eventually.of_forall fun p hp ↦
    measure_commonWindow_pos T m p (hT.2 _ _ (disjoint_image_of_distinct hp))

/-- **Theorem 4.2 (§2.3, repaired with `[NullSingletonClass m]`).** For `s ≥ 3`, every
topologically `K_s`-free universal graph `(X, E)` equipped with an atomless nondegenerate Borel
probability measure `m` is a `K_s`-free universal measurable graph. -/
theorem theorem4_clique_free {X : Type*} [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] {T : TopologicalGraph X} {s : ℕ} (hs : 3 ≤ s)
    (m : Measure X) [IsProbabilityMeasure m] [NullSingletonClass m]
    [Measure.IsOpenPosMeasure m] (hT : T.IsTopologicallyCliqueFreeUniversal s) :
    (T.toMeasurableGraph m).IsCliqueFreeUniversal s := by
  classical
  rw [TopologicalGraph.isTopologicallyCliqueFreeUniversal_iff] at hT
  have hpure : (T.toMeasurableGraph m).IsPure :=
    toMeasurableGraph_isPure_of_window m fun x y hxy ↦ hT.2 {x} {y}
      (Finset.disjoint_singleton.2 hxy) (SimpleGraph.cliqueFree_of_card_lt (by simp; omega))
  rw [theorem2_clique_free_iff hpure hs]
  refine ⟨(ae_injective_pi m s).mono fun x hx hcl ↦ hT.1 (Finset.univ.image x)
      ⟨fun u hu v hv huv ↦ ?_,
        by rw [Finset.card_image_of_injective _ hx, Finset.card_fin]⟩, fun k t ↦ ?_⟩
  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hu)
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hv)
    rw [TopologicalGraph.toSimpleGraph_adj]
    simp only [TopologicalGraph.toMeasurableGraph_edgeSet] at hcl
    exact (hcl (Set.mem_univ i) (Set.mem_univ j) (fun h ↦ huv (congrArg x h))).2.elim
      id (fun h ↦ T.symm h)
  · refine Filter.Eventually.of_forall fun p hdist hcf ↦ ?_
    let f : (Finset.univ.image p.1) → Fin k := fun u ↦ (Finset.mem_image.1 u.2).choose
    have hf : ∀ u, p.1 (f u) = u.1 := fun u ↦ (Finset.mem_image.1 u.2).choose_spec.2
    let emb : (Finset.univ.image p.1) ↪ Fin k :=
      ⟨f, fun {u v} h ↦ Subtype.ext (by rw [← hf u, ← hf v, h])⟩
    have hemb : ∀ u, emb u = f u := fun _ ↦ rfl
    let hiso : (T.toSimpleGraph.induce (Finset.univ.image p.1)) ↪g
        SimpleGraph.fromRel fun i j ↦ (p.1 i, p.1 j) ∈ (T.toMeasurableGraph m).edgeSet :=
      ⟨emb, fun {u v} ↦ by
        rw [SimpleGraph.fromRel_adj, SimpleGraph.induce_adj, TopologicalGraph.toSimpleGraph_adj,
          TopologicalGraph.toMeasurableGraph_edgeSet, hemb, hemb, hf, hf]
        exact ⟨fun ⟨_, hm⟩ ↦ hm.elim id (fun h ↦ T.symm h), fun h ↦ ⟨fun h' ↦
          T.loopless _ (by rw [← hf u, h', hf v] at h; exact h), Or.inl h⟩⟩⟩
    exact measure_commonWindow_pos T m p
      (hT.2 _ _ (disjoint_image_of_distinct hdist) (hcf.comap hiso.isContained))

/-- **Corollary 1.1 (§2.3, repaired with `[NullSingletonClass m]`).** -/
theorem corollary1_universal {X : Type*} [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] {T : TopologicalGraph X}
    (m : Measure X) [IsProbabilityMeasure m] [NullSingletonClass m]
    [Measure.IsOpenPosMeasure m] (hT : T.IsTopologicallyUniversal) :
    IsPermInvariant (T.toMeasurableGraph m).vertexMeasure ∧
      IsPermErgodic (T.toMeasurableGraph m).vertexMeasure ∧
      (T.toMeasurableGraph m).vertexMeasure
        {G : SimpleGraph ℕ | G.IsCountablyUniversal} = 1 :=
  theorem3_universal (theorem4_universal m hT)

/-- **Corollary 1.2 (§2.3, repaired with `[NullSingletonClass m]`).** -/
theorem corollary1_clique_free {X : Type*} [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] {T : TopologicalGraph X} {s : ℕ} (hs : 3 ≤ s)
    (m : Measure X) [IsProbabilityMeasure m] [NullSingletonClass m]
    [Measure.IsOpenPosMeasure m] (hT : T.IsTopologicallyCliqueFreeUniversal s) :
    IsPermInvariant (T.toMeasurableGraph m).vertexMeasure ∧
      IsPermErgodic (T.toMeasurableGraph m).vertexMeasure ∧
      (T.toMeasurableGraph m).vertexMeasure
        {G : SimpleGraph ℕ | G.IsCountablyUniversalCliqueFree s} = 1 :=
  theorem3_clique_free (theorem4_clique_free hs m hT)

/-- **Corollary 1.3 (triangle-free case, §2.3, repaired with `[NullSingletonClass m]`).** -/
theorem corollary1_triangle_free {X : Type*} [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] {T : TopologicalGraph X}
    (m : Measure X) [IsProbabilityMeasure m] [NullSingletonClass m]
    [Measure.IsOpenPosMeasure m] (hT : T.IsTopologicallyCliqueFreeUniversal 3) :
    IsPermInvariant (T.toMeasurableGraph m).vertexMeasure ∧
      IsPermErgodic (T.toMeasurableGraph m).vertexMeasure ∧
      (T.toMeasurableGraph m).vertexMeasure
        {G : SimpleGraph ℕ | G.IsCountablyUniversalCliqueFree 3} = 1 :=
  corollary1_clique_free (by decide : 3 ≤ 3) m hT

/-- The mixed Gaussian-Dirac Borel probability measure `(1/2) N(0,1) + (1/2) δ₀` on `ℝ`,
which is nondegenerate (`IsOpenPosMeasure`) yet has an atom at `0`. -/
def atomicMixedMeasure : Measure ℝ :=
  (1 / 2 : ℝ≥0∞) • gaussianReal 0 1 + (1 / 2 : ℝ≥0∞) • Measure.dirac 0

/-- Definitional formula for `atomicMixedMeasure`. -/
theorem atomicMixedMeasure_def :
    atomicMixedMeasure =
      (1 / 2 : ℝ≥0∞) • gaussianReal 0 1 + (1 / 2 : ℝ≥0∞) • Measure.dirac 0 := by rfl

/-- `atomicMixedMeasure` is a probability measure. -/
theorem isProbabilityMeasure_atomicMixedMeasure : IsProbabilityMeasure atomicMixedMeasure :=
  ⟨by rw [atomicMixedMeasure_def]; simp only [add_apply, smul_apply, smul_eq_mul,
    measure_univ, mul_one]; exact ENNReal.add_halves 1⟩

/-- `atomicMixedMeasure` assigns positive measure to every nonempty open set. -/
theorem isOpenPosMeasure_atomicMixedMeasure : Measure.IsOpenPosMeasure atomicMixedMeasure := by
  refine ⟨fun U hUo hUne ↦ ?_⟩
  have hgauss :=
    (ProbabilityTheory.gaussianReal_absolutelyContinuous' 0 one_ne_zero).isOpenPosMeasure
  rw [atomicMixedMeasure_def, add_apply, smul_apply, smul_eq_mul]
  exact ne_of_gt (lt_of_lt_of_le (pos_iff_ne_zero.2
    (mul_ne_zero (by norm_num) (hgauss.open_pos U hUo hUne))) le_self_add)

private lemma half_le_atomicMixedMeasure_zero :
    (1 / 2 : ℝ≥0∞) ≤ atomicMixedMeasure ({0} : Set ℝ) := by
  rw [atomicMixedMeasure_def, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    Measure.dirac_apply_of_mem (Set.mem_singleton 0), mul_one]; exact le_add_self

/-- `atomicMixedMeasure` has an atom at `0`, violating `NullSingletonClass`. -/
theorem not_nullSingletonClass_atomicMixedMeasure : ¬ NullSingletonClass atomicMixedMeasure :=
  fun _ ↦ by
    have h := half_le_atomicMixedMeasure_zero; rw [measure_singleton 0] at h; norm_num at h

/-- **Atomic counterexample for Theorem 4 and Corollary 1 (`main.tex:505-536`).** For ANY
topological graph `T` on `ℝ`, `atomicMixedMeasure` is a nondegenerate (`IsOpenPosMeasure`) Borel
probability measure without `NullSingletonClass`, and its infinite-product vertex-randomization
law assigns probability `0` to both countably universal graphs and countably `K_s`-free universal
graphs (`s ≥ 3`). -/
theorem counterexample_theorem4_corollary1_atomic (T : TopologicalGraph ℝ) :
    IsProbabilityMeasure atomicMixedMeasure ∧
      Measure.IsOpenPosMeasure atomicMixedMeasure ∧
      ¬ NullSingletonClass atomicMixedMeasure ∧
      ((Measure.infinitePi fun _ : ℕ ↦ atomicMixedMeasure).map (vertexMap T.edgeSet))
        {G : SimpleGraph ℕ | G.IsCountablyUniversal} = 0 ∧
      ∀ s : ℕ, 3 ≤ s →
        ((Measure.infinitePi fun _ : ℕ ↦ atomicMixedMeasure).map (vertexMap T.edgeSet))
          {G : SimpleGraph ℕ | G.IsCountablyUniversalCliqueFree s} = 0 := by
  let _ : IsProbabilityMeasure atomicMixedMeasure := isProbabilityMeasure_atomicMixedMeasure
  let μInf := Measure.infinitePi fun _ : ℕ ↦ atomicMixedMeasure
  have hcomp_le : atomicMixedMeasure ({0} : Set ℝ)ᶜ ≤ 1 / 2 := by
    rw [measure_compl (measurableSet_singleton 0) (measure_ne_top _ _), measure_univ]
    exact (tsub_le_tsub_left half_le_atomicMixedMeasure_zero 1).trans_eq
      (ENNReal.sub_eq_of_eq_add (by norm_num) (by rw [ENNReal.add_halves]))
  have hae_two_zeros : ∀ᵐ x ∂μInf, ∃ i j : ℕ, i ≠ j ∧ x i = 0 ∧ x j = 0 := by
    have htail : ∀ M : ℕ, μInf {x : ℕ → ℝ | ∀ n : ℕ, x (M + n) ≠ 0} = 0 := fun M ↦
      le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds
        (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (hcomp_le.trans_lt (by norm_num)))
        fun R ↦ (measure_mono (t := Set.pi ((Finset.range R).image (M + ·))
            (fun _ ↦ ({0} : Set ℝ)ᶜ)) fun x hx k hk ↦ by
          obtain ⟨n, _, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hk); exact hx n).trans_eq
          (by rw [Measure.infinitePi_pi _ (fun _ _ ↦ (measurableSet_singleton 0).compl),
            Finset.prod_const, Finset.card_image_of_injective _
              (fun _ _ h ↦ Nat.add_left_cancel h), Finset.card_range])) bot_le
    rw [ae_iff]; refine measure_mono_null (fun x hx ↦ ?_) (measure_iUnion_null htail)
    rw [Set.mem_iUnion]; push Not at hx
    by_cases hex : ∃ i : ℕ, x i = 0
    · obtain ⟨i, hi⟩ := hex; exact ⟨i + 1, fun n h0 ↦ hx i (i + 1 + n) (by omega) hi h0⟩
    · push Not at hex; exact ⟨0, fun n ↦ hex (0 + n)⟩
  have hno_twin_ext : ∀ {x : ℕ → ℝ} {i j : ℕ}, i ≠ j → x i = 0 → x j = 0 →
      ¬ ∃ z, z ∉ ({j} : Finset ℕ) ∧ (∀ u ∈ ({i} : Finset ℕ), (vertexMap T.edgeSet x).Adj z u) ∧
        ∀ w ∈ ({j} : Finset ℕ), ¬ (vertexMap T.edgeSet x).Adj z w := by
    rintro x i j _ hxi hxj ⟨z, hzB, hzA, hzB'⟩
    have hzi := (vertexMap_adj T.symm x z i).1 (hzA i (Finset.mem_singleton_self i))
    exact hzB' j (Finset.mem_singleton_self j) ((vertexMap_adj T.symm x z j).2
      ⟨Finset.notMem_singleton.1 hzB, by rw [hxj, ← hxi]; exact hzi.2⟩)
  have hnull : ∀ {S : Set (SimpleGraph ℕ)}, MeasurableSet S →
      (∀ x : ℕ → ℝ, vertexMap T.edgeSet x ∈ S → ¬ ∃ i j : ℕ, i ≠ j ∧ x i = 0 ∧ x j = 0) →
      (μInf.map (vertexMap T.edgeSet)) S = 0 := fun hSm hno ↦ by
    rw [Measure.map_apply (measurable_vertexMap T.isClosed_edgeSet.measurableSet) hSm]
    refine measure_mono_null (fun x hx ↦ ?_) (ae_iff.1 hae_two_zeros)
    intro htw; exact hno x hx htw
  refine ⟨isProbabilityMeasure_atomicMixedMeasure, isOpenPosMeasure_atomicMixedMeasure,
    not_nullSingletonClass_atomicMixedMeasure, ?_, fun s hs ↦ ?_⟩
  · exact hnull measurableSet_isCountablyUniversal fun x hx ⟨i, j, hij, hxi, hxj⟩ ↦
      hno_twin_ext hij hxi hxj (SimpleGraph.hasExtensionProperty_def.1
        (SimpleGraph.isCountablyUniversal_iff_hasExtensionProperty.1 hx) {i} {j}
        (Finset.disjoint_singleton.2 hij))
  · exact hnull (measurableSet_isCountablyUniversalCliqueFree hs)
      fun x hx ⟨i, j, hij, hxi, hxj⟩ ↦ hno_twin_ext hij hxi hxj
        (SimpleGraph.hasCliqueFreeExtensionProperty_def.1
          ((SimpleGraph.isCountablyUniversalCliqueFree_iff_hasCliqueFreeExtensionProperty hs
            (SimpleGraph.isCountablyUniversalCliqueFree_iff.1 hx).1).1 hx)
          {i} {j} (Finset.disjoint_singleton.2 hij)
          (SimpleGraph.cliqueFree_of_card_lt (by simp; omega)))

/-- The left `G`-invariant topological Cayley graph on a Polish topological group `G` determined
by a symmetric closed subset `Z ⊆ G` with `1 ∉ Z` and nonempty interior (`Remark 1`, §2.3). -/
def leftGroupTopologicalGraph {G : Type*} [TopologicalSpace G] [PolishSpace G] [Group G]
    [IsTopologicalGroup G] (Z : Set G) (hZ_symm : ∀ z ∈ Z, z⁻¹ ∈ Z)
    (hZ_one : (1 : G) ∉ Z) (hZ_closed : IsClosed Z) (hZ_int : (interior Z).Nonempty) :
    TopologicalGraph G where
  edgeSet := {p : G × G | p.1⁻¹ * p.2 ∈ Z}
  isClosed_edgeSet := hZ_closed.preimage (continuous_fst.inv.mul continuous_snd)
  nonempty_interior := let ⟨z₀, hz₀⟩ := hZ_int
    ⟨(1, z₀), interior_maximal (Set.preimage_mono interior_subset)
      (isOpen_interior.preimage (continuous_fst.inv.mul continuous_snd)) (by simpa using hz₀)⟩
  symm := fun _ _ hgh ↦ by simpa [mul_inv_rev] using hZ_symm _ hgh
  loopless := fun _ hg ↦ hZ_one (by simpa using hg)

/-- Edge set of `leftGroupTopologicalGraph`. -/
@[simp]
theorem leftGroupTopologicalGraph_edgeSet {G : Type*} [TopologicalSpace G] [PolishSpace G]
    [Group G] [IsTopologicalGroup G] (Z : Set G) (hZ_symm : ∀ z ∈ Z, z⁻¹ ∈ Z)
    (hZ_one : (1 : G) ∉ Z) (hZ_closed : IsClosed Z) (hZ_int : (interior Z).Nonempty) :
    (leftGroupTopologicalGraph Z hZ_symm hZ_one hZ_closed hZ_int).edgeSet =
      {p : G × G | p.1⁻¹ * p.2 ∈ Z} := by rfl

/-- **Remark 1 (§2.3).** On a Polish topological group `G`, any symmetric closed subset `Z ⊆ G`
avoiding `1` with nonempty interior yields a left `G`-invariant topological graph (and induced
left `G`-invariant Borel graph) with edges `{(g, h) | g⁻¹ * h ∈ Z}`. -/
theorem remark1_leftGroupInvariant {G : Type*} [TopologicalSpace G] [PolishSpace G] [Group G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] {Z : Set G}
    (hZ_symm : ∀ z ∈ Z, z⁻¹ ∈ Z) (hZ_one : (1 : G) ∉ Z)
    (hZ_closed : IsClosed Z) (hZ_int : (interior Z).Nonempty) :
    ∃ T : TopologicalGraph G,
      T.edgeSet = {p : G × G | p.1⁻¹ * p.2 ∈ Z} ∧
      T.IsLeftGroupInvariant (G := G) ∧
      T.toBorelGraph.IsLeftGroupInvariant (G := G) :=
  ⟨leftGroupTopologicalGraph Z hZ_symm hZ_one hZ_closed hZ_int, rfl,
    (TopologicalGraph.isLeftGroupInvariant_iff _).2 fun _ _ _ ↦ by
      simp [smul_eq_mul, mul_inv_rev, mul_assoc],
    (BorelGraph.isLeftGroupInvariant_iff _).2 fun _ _ _ ↦ by
      simp [smul_eq_mul, mul_inv_rev, mul_assoc]⟩

end TopologicalCriteria

end Papers.arxiv_0804_3386

end
end
