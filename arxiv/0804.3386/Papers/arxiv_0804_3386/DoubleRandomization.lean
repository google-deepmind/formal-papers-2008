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

public import Papers.arxiv_0804_3386.ContinuousGraphs
public import Papers.arxiv_0804_3386.Defs

import PaperLib.Combinatorics.DenseGraphLimits.Quasirandom
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import TauCeti.Combinatorics.DenseGraphLimits.CutMetric.Distance
import TauCeti.Combinatorics.DenseGraphLimits.Sampling.Finite
import TauCeti.Combinatorics.DenseGraphLimits.Sampling.Infinite
import TauCeti.Combinatorics.SimpleGraph.Maps
import TauCeti.Combinatorics.SimpleGraph.Measurable
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Measure.AtomlessStandardBorel
import TauCeti.Probability.Independence.InfinitePi

/-!
# Double Randomization, Aldous Representation, and Universal Generalized Graphs (§4.2.1)

Formalization of Section 4.2.1 of F. V. Petrov and A. M. Vershik, *Uncountable Graphs and Invariant
Measures on the Set of Universal Countable Graphs* (`arXiv:0804.3386v3`, `30.06.09`):
- Cylinder probability formula for `doubleRandomization ω` (`M(X, m, ω)`).
- Theorem 7: `doubleRandomization ω` is permutation-invariant and permutation-ergodic.
- Theorem 8: Aldous representation of every permutation-ergodic graph measure as
  `doubleRandomization ω` for a graphon `ω` on `([0, 1], volume)`.
- Non-reducibility of edge randomization: `doubleRandomization ω = M.vertexMeasure` implies `ω` is
  deterministic; in particular Erdős–Rényi measures (`0 < p < 1`) are never vertex randomizations.
- Theorem 9: characterization of universal double randomizations via `IsUniversalGeneralizedGraph`
  and complete list of permutation-ergodic invariant measures on countably universal graphs.

## Main declarations

- `doubleRandomization_cylinder_formula`
- `theorem7_doubleRandomization_isPermErgodic`
- `theorem8_aldous_representation`
- `doubleRandomization_eq_vertexMeasure_imp_isDeterministic`
- `erdosRenyi_not_vertexMeasure`
- `theorem9_iff`
- `theorem9_ergodic_universal_complete_list`

## Source correspondence

- `main.tex:924-993`: `doubleRandomization_cylinder_formula`,
  `theorem7_doubleRandomization_isPermErgodic`, `theorem8_aldous_representation`,
  `doubleRandomization_eq_vertexMeasure_imp_isDeterministic`, `erdosRenyi_not_vertexMeasure`,
  `theorem9_iff`, `theorem9_ergodic_universal_complete_list`.

## Formalization notes

None in this module.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology unitInterval

namespace Papers.arxiv_0804_3386

open TauCeti.DenseGraphLimits DenseGraphLimits

section DoubleRandomizationTheorems

/-- **Cylinder probability formula for double randomization (§4.2.1, `main.tex:924-929`).**
For any generalized measurable graph `ω : Graphon X m` and finite graph `A` on `Fin n`, the
measure `doubleRandomization ω` of the cylinder `{G | G.restrictFin n = A}` equals
`∫ x, (∏ e ∈ A.edgeFinset, ω (x e)) * ∏ e ∉ A.edgeFinset, (1 - ω (x e)) dm^n`. -/
theorem doubleRandomization_cylinder_formula
    {X : Type*} [MeasurableSpace X] {m : Measure X} [IsProbabilityMeasure m]
    (ω : Graphon X m) (n : ℕ) (A : SimpleGraph (Fin n)) [DecidableRel A.Adj] :
    doubleRandomization ω {G : SimpleGraph ℕ | G.restrictFin n = A} =
      ENNReal.ofReal (∫ x : Fin n → X,
        (∏ e ∈ A.edgeFinset, edgeFactor ω x e) *
          ∏ e ∈ (⊤ : SimpleGraph (Fin n)).edgeFinset \ A.edgeFinset,
            (1 - edgeFactor ω x e) ∂Measure.pi fun _ ↦ m) := by
  classical
  have hpre : {G : SimpleGraph ℕ | G.restrictFin n = A} =
      (fun G : SimpleGraph ℕ ↦ G.restrictFin n) ⁻¹' {A} := rfl
  rw [doubleRandomization_eq_infiniteSampleLaw, hpre,
    ← Measure.map_apply (SimpleGraph.measurable_restrictFin n) (measurableSet_singleton A),
    infiniteSampleLaw_map_restrictFin, sampleGraph_singleton, sampleMass_def]
  congr 2
  ext x
  rw [sampleIntegrand_def]
  congr <;> exact Subsingleton.elim _ _

/-- **Theorem 7 (§4.2.1).** Every double randomization measure `M(X, m, ω)` is
permutation-invariant and permutation-ergodic. -/
theorem theorem7_doubleRandomization_isPermErgodic
    {X : Type*} [MeasurableSpace X] {m : Measure X} [IsProbabilityMeasure m]
    (ω : Graphon X m) :
    IsPermInvariant (doubleRandomization ω) ∧ IsPermErgodic (doubleRandomization ω) := by
  have herg : IsPermErgodic (doubleRandomization ω) := by
    rw [doubleRandomization_eq_infiniteSampleLaw]
    exact isPermErgodic_infiniteSampleLaw ω
  exact ⟨((isPermErgodic_iff _).1 herg).1, herg⟩

/-- **Theorem 8 (Aldous representation, §4.2.1).** Every permutation-ergodic probability
measure on `SimpleGraph ℕ` is generated by double randomization from a generalized measurable
graph `ω` on `([0, 1], volume)`. -/
theorem theorem8_aldous_representation {ν : Measure (SimpleGraph ℕ)} (hν : IsPermErgodic ν) :
    ∃ ω : Graphon I (volume : Measure I), doubleRandomization ω = ν := by
  obtain ⟨ω, hω⟩ := exists_graphon_of_isPermErgodic hν
  exact ⟨ω, by rw [doubleRandomization_eq_infiniteSampleLaw, hω]⟩

/-- If a double randomization measure `M(X₁, m₁, ω)` coincides with the vertex-randomization
measure `M.vertexMeasure` of some measurable graph `(X₂, m₂, E)`, then `ω` must be
deterministic (`{0, 1}`-valued `(m₁ × m₁)`-almost everywhere). -/
theorem doubleRandomization_eq_vertexMeasure_imp_isDeterministic
    {X₁ X₂ : Type*} [MeasurableSpace X₁] [StandardBorelSpace X₁]
    [MeasurableSpace X₂] [StandardBorelSpace X₂]
    {m₁ : Measure X₁} [IsProbabilityMeasure m₁] [NullSingletonClass m₁]
    {m₂ : Measure X₂} [IsProbabilityMeasure m₂] [NullSingletonClass m₂]
    (ω : Graphon X₁ m₁) (M : MeasurableGraph X₂ m₂)
    (h : doubleRandomization ω = M.vertexMeasure) :
    ω.IsDeterministic := by
  rw [doubleRandomization_eq_infiniteSampleLaw, MeasurableGraph.vertexMeasure_def] at h
  have hdist : cutDist ω M.toGraphon = 0 := cutDist_eq_zero_of_infiniteSampleLaw_eq h
  obtain ⟨f₁, g₁, hf₁, hg₁, hgf₁, -⟩ := Measure.exists_mpModNull_equiv_unitInterval m₁
  obtain ⟨-, g₂, -, hg₂, -, -⟩ := Measure.exists_mpModNull_equiv_unitInterval m₂
  let U : Graphon I (volume : Measure I) := ω.comap g₁ hg₁.measurable volume
  let W : Graphon I (volume : Measure I) := M.toGraphon.comap g₂ hg₂.measurable volume
  have hUW : cutDist U W = 0 := by
    rw [cutDist_comap_right U M.toGraphon hg₂, cutDist_comm,
      cutDist_comap_right M.toGraphon ω hg₁, cutDist_comm, hdist]
  obtain ⟨π, hcn⟩ := exists_coupling_cutNorm_overlayDiff_eq_zero_of_cutDist_eq_zero hUW
  have hπ : TauCeti.IsCoupling π.1.toMeasure volume volume := by
    simpa [Measure.coe_toProbabilityMeasure] using π.2
  have hae : ∀ᵐ q ∂(π.1.toMeasure.prod π.1.toMeasure), U q.1.1 q.2.1 = W q.1.2 q.2.2 :=
    ((cutNorm_eq_zero_iff (μ := π.1.toMeasure) (overlayDiff U W π.1.toMeasure)).1 hcn).mono
      fun q hq ↦ by rwa [overlayDiff_apply, sub_eq_zero] at hq
  have hdetW : ∀ a b : I, W a b = 0 ∨ W a b = 1 := fun a b ↦ by
    classical
    simp only [W, Graphon.comap_apply, MeasurableGraph.toGraphon_apply]
    by_cases hmem : (g₂ a, g₂ b) ∈ M.edgeSet <;> simp [hmem]
  have haeU_pi : ∀ᵐ q ∂(π.1.toMeasure.prod π.1.toMeasure),
      U q.1.1 q.2.1 = 0 ∨ U q.1.1 q.2.1 = 1 :=
    hae.mono fun q hq ↦ hq ▸ hdetW q.1.2 q.2.2
  have hmp : MeasurePreserving (Prod.map (Prod.fst : I × I → I) (Prod.fst : I × I → I))
      (π.1.toMeasure.prod π.1.toMeasure) ((volume : Measure I).prod volume) :=
    hπ.measurePreserving_fst.prod hπ.measurePreserving_fst
  have hU_m : MeasurableSet {p : I × I | U p.1 p.2 = 0 ∨ U p.1 p.2 = 1} :=
    ((measurableSet_singleton (0 : ℝ)).preimage U.measurable).union
      ((measurableSet_singleton (1 : ℝ)).preimage U.measurable)
  have haeU : U.IsDeterministic := (Graphon.isDeterministic_iff U).2 <| by
    rw [← hmp.map_eq]
    exact (ae_map_iff hmp.measurable.aemeasurable hU_m).2 haeU_pi
  rw [Graphon.isDeterministic_iff]
  have hpull := (hf₁.prod hf₁).quasiMeasurePreserving.ae ((Graphon.isDeterministic_iff U).1 haeU)
  filter_upwards [hpull, measurePreserving_fst.quasiMeasurePreserving.ae hgf₁,
    measurePreserving_snd.quasiMeasurePreserving.ae hgf₁] with p hp h1 h2
  dsimp only [Prod.map] at hp
  simp only [U, Graphon.comap_apply] at hp
  rwa [h1, h2] at hp

/-- **Non-reducibility of edge randomization (`main.tex:819-820, 952-955`).** For `0 < p < 1`,
the Erdős–Rényi random graph measure `doubleRandomization (Graphon.const (volume : Measure I) p)`
never coincides with `M.vertexMeasure` for any measurable graph `(X, m, E)`. -/
theorem erdosRenyi_not_vertexMeasure
    {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    {m : Measure X} [IsProbabilityMeasure m] [NullSingletonClass m]
    (M : MeasurableGraph X m) (p : I) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    doubleRandomization (Graphon.const (volume : Measure I) p) ≠ M.vertexMeasure := by
  intro heq
  have hdet := doubleRandomization_eq_vertexMeasure_imp_isDeterministic
    (Graphon.const (volume : Measure I) p) M heq
  rw [Graphon.isDeterministic_const_iff] at hdet
  rcases hdet with h0 | h1 <;> linarith

private lemma measurePreserving_prod4 {α β γ δ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]
    (μ₁ : Measure α) (μ₂ : Measure β) (μ₃ : Measure γ) (μ₄ : Measure δ)
    [SFinite μ₁] [SFinite μ₂] [SFinite μ₃] [SFinite μ₄] :
    MeasurePreserving (fun p : (α × β) × (γ × δ) ↦ ((p.1.1, p.2.1), (p.1.2, p.2.2)))
      ((μ₁.prod μ₂).prod (μ₃.prod μ₄)) ((μ₁.prod μ₃).prod (μ₂.prod μ₄)) :=
  (((measurePreserving_prodAssoc μ₁ μ₃ (μ₂.prod μ₄)).symm.comp
    ((MeasurePreserving.id (μ := μ₁)).prod
      (((measurePreserving_prodAssoc μ₃ μ₂ μ₄).comp
        ((Measure.measurePreserving_swap (μ := μ₂) (ν := μ₃)).prod
          (MeasurePreserving.id (μ := μ₄)))).comp
        (measurePreserving_prodAssoc μ₂ μ₃ μ₄).symm))).comp
    (measurePreserving_prodAssoc μ₁ μ₂ (μ₃.prod μ₄)))

private lemma pi_prod_pi_all_mem {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (E : Set (α × β)) (hEm : MeasurableSet E) :
    ∀ k : ℕ, ((Measure.pi fun _ : Fin k ↦ μ).prod (Measure.pi fun _ : Fin k ↦ ν))
        {p : (Fin k → α) × (Fin k → β) | ∀ i : Fin k, (p.1 i, p.2 i) ∈ E} =
      ((μ.prod ν) E) ^ k := by
  intro k
  induction k with
  | zero =>
    rw [pow_zero, show {p : (Fin 0 → α) × (Fin 0 → β) | ∀ i : Fin 0, (p.1 i, p.2 i) ∈ E} =
      Set.univ by ext p; simp, measure_univ]
  | succ k ih =>
    let eα := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ α) 0).symm
    let eβ := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ β) 0).symm
    let f : (α × β) × ((Fin k → α) × (Fin k → β)) → (Fin (k + 1) → α) × (Fin (k + 1) → β) :=
      fun p ↦ (eα (p.1.1, p.2.1), eβ (p.1.2, p.2.2))
    have hmp : MeasurePreserving f
        ((μ.prod ν).prod ((Measure.pi fun _ : Fin k ↦ μ).prod (Measure.pi fun _ : Fin k ↦ ν)))
        ((Measure.pi fun _ : Fin (k + 1) ↦ μ).prod (Measure.pi fun _ : Fin (k + 1) ↦ ν)) :=
      (((measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ μ) 0).symm).prod
        ((measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ ν) 0).symm)).comp
        (measurePreserving_prod4 μ ν (Measure.pi fun _ : Fin k ↦ μ)
          (Measure.pi fun _ : Fin k ↦ ν))
    let S := {p : (Fin (k + 1) → α) × (Fin (k + 1) → β) | ∀ i, (p.1 i, p.2 i) ∈ E}
    have hSm : MeasurableSet S := by
      rw [show S = ⋂ i : Fin (k + 1), (fun p : (Fin (k + 1) → α) × (Fin (k + 1) → β) ↦
          (p.1 i, p.2 i)) ⁻¹' E by ext p; simp [S]]
      exact MeasurableSet.iInter fun i ↦ hEm.preimage
        (((measurable_pi_apply (X := fun _ ↦ α) i).comp measurable_fst).prodMk
          ((measurable_pi_apply (X := fun _ ↦ β) i).comp measurable_snd))
    have hpre : f ⁻¹' S =
        E ×ˢ {q : (Fin k → α) × (Fin k → β) | ∀ i : Fin k, (q.1 i, q.2 i) ∈ E} := by
      ext ⟨⟨a, b⟩, ⟨w, v⟩⟩
      simp only [Set.mem_preimage, Set.mem_prod, Set.mem_ofPred_eq, S]
      change (∀ i : Fin (k + 1), (eα (a, w) i, eβ (b, v) i) ∈ E) ↔ _
      simp_rw [eα, eβ, MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons]
      exact Fin.forall_fin_succ
    rw [← hmp.measure_preimage hSm.nullMeasurableSet]
    exact (congrArg _ hpre).trans (by rw [Measure.prod_prod, ih, pow_succ'])

private noncomputable def witnessIntegrand {X : Type*} [MeasurableSpace X]
    {m : Measure X} [IsProbabilityMeasure m] (ω : Graphon X m) (A B : Finset ℕ)
    (x_S : ↥(A ∪ B) → X) (z : X) : ℝ :=
  (∏ u : A, ω (x_S ⟨u.1, Finset.mem_union_left B u.2⟩) z) *
    (∏ w : B, (1 - ω (x_S ⟨w.1, Finset.mem_union_right A w.2⟩) z))

private lemma measurable_witnessIntegrand_pair {X : Type*} [MeasurableSpace X]
    {m : Measure X} [IsProbabilityMeasure m] (ω : Graphon X m) (A B : Finset ℕ) :
    Measurable fun p : (↥(A ∪ B) → X) × X ↦ witnessIntegrand ω A B p.1 p.2 :=
  (Finset.measurable_prod Finset.univ fun (u : A) _ ↦ ω.measurable.comp
    (((measurable_pi_apply (X := fun _ : ↥(A ∪ B) ↦ X)
      ⟨u.1, Finset.mem_union_left B u.2⟩).comp measurable_fst).prodMk measurable_snd)).mul
    (Finset.measurable_prod Finset.univ fun (w : B) _ ↦ measurable_const.sub (ω.measurable.comp
      (((measurable_pi_apply (X := fun _ : ↥(A ∪ B) ↦ X)
        ⟨w.1, Finset.mem_union_right A w.2⟩).comp measurable_fst).prodMk measurable_snd)))

private lemma witnessIntegrand_bounds {X : Type*} [MeasurableSpace X]
    {m : Measure X} [IsProbabilityMeasure m] (ω : Graphon X m) (A B : Finset ℕ)
    (x_S : ↥(A ∪ B) → X) (z : X) :
    0 ≤ witnessIntegrand ω A B x_S z ∧ witnessIntegrand ω A B x_S z ≤ 1 :=
  ⟨mul_nonneg (Finset.prod_nonneg fun _ _ ↦ ω.nonneg _ _)
     (Finset.prod_nonneg fun _ _ ↦ sub_nonneg.2 (ω.le_one _ _)),
   (mul_le_mul (Finset.prod_le_one₀ (fun _ _ ↦ ω.nonneg _ _) fun _ _ ↦ ω.le_one _ _)
     (Finset.prod_le_one₀ (fun _ _ ↦ sub_nonneg.2 (ω.le_one _ _))
       fun _ _ ↦ sub_le_self _ (ω.nonneg _ _))
     (Finset.prod_nonneg fun _ _ ↦ sub_nonneg.2 (ω.le_one _ _)) zero_le_one).trans_eq
     (one_mul 1)⟩

private lemma integrable_witnessIntegrand {X : Type*} [MeasurableSpace X]
    (m : Measure X) [IsProbabilityMeasure m] (ω : Graphon X m) (A B : Finset ℕ)
    (x_S : ↥(A ∪ B) → X) : Integrable (witnessIntegrand ω A B x_S) m :=
  (integrable_const (1 : ℝ)).mono'
    ((measurable_witnessIntegrand_pair ω A B).comp measurable_prodMk_left).aestronglyMeasurable
    (ae_of_all _ fun z ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (witnessIntegrand_bounds ω A B x_S z).1]
      exact (witnessIntegrand_bounds ω A B x_S z).2)

private noncomputable def commonWitnessProb {X : Type*} [MeasurableSpace X] (m : Measure X)
    [IsProbabilityMeasure m] (ω : Graphon X m) (A B : Finset ℕ) (x_S : ↥(A ∪ B) → X) : ℝ :=
  ∫ z : X, witnessIntegrand ω A B x_S z ∂m

private lemma commonWitnessProb_bounds {X : Type*} [MeasurableSpace X] (m : Measure X)
    [IsProbabilityMeasure m] (ω : Graphon X m) (A B : Finset ℕ) (x_S : ↥(A ∪ B) → X) :
    0 ≤ commonWitnessProb m ω A B x_S ∧ commonWitnessProb m ω A B x_S ≤ 1 :=
  ⟨integral_nonneg fun z ↦ (witnessIntegrand_bounds ω A B x_S z).1,
   (integral_mono (integrable_witnessIntegrand m ω A B x_S) (integrable_const (1 : ℝ))
     fun z ↦ (witnessIntegrand_bounds ω A B x_S z).2).trans_eq (by simp)⟩

private lemma measurableSet_miss (A B S : Finset ℕ) :
    MeasurableSet {G : SimpleGraph ℕ |
      ∀ z ∈ S, ¬ ((∀ u ∈ A, G.Adj z u) ∧ (∀ w ∈ B, ¬ G.Adj z w))} := by
  rw [show {G : SimpleGraph ℕ | ∀ z ∈ S, ¬ ((∀ u ∈ A, G.Adj z u) ∧ (∀ w ∈ B, ¬ G.Adj z w))} =
      ⋂ z ∈ S, ((⋂ u ∈ A, {G : SimpleGraph ℕ | G.Adj z u}) ∩
        ⋂ w ∈ B, {G : SimpleGraph ℕ | G.Adj z w}ᶜ)ᶜ by
    ext G; simp only [Set.mem_iInter, Set.mem_compl_iff, Set.mem_inter_iff, Set.mem_ofPred_eq]]
  exact Finset.measurableSet_biInter S fun z _ ↦
    ((Finset.measurableSet_biInter A fun u _ ↦
      measurableSet_setOfPred.mpr ((SimpleGraph.measurable_iff_adj.mp measurable_id) z u)).inter
      (Finset.measurableSet_biInter B fun w _ ↦
        (measurableSet_setOfPred.mpr
          ((SimpleGraph.measurable_iff_adj.mp measurable_id) z w)).compl)).compl

private lemma prod_pi_univ_split_measure {X : Type*} [MeasurableSpace X]
    (m : Measure X) [IsProbabilityMeasure m] (ω : Graphon X m) (A B : Finset ℕ)
    (hAB : Disjoint A B) (N M : ℕ) (hNM : N ≤ M) (hN : ∀ v ∈ A ∪ B, v < N) :
    let S := ↥(A ∪ B)
    doubleRandomization (X := X) (m := m) ω
        {G : SimpleGraph ℕ | ∀ z ∈ Finset.Ico N M,
          ¬ ((∀ u ∈ A, G.Adj z u) ∧ (∀ w ∈ B, ¬ G.Adj z w))} =
      ENNReal.ofReal (∫ x_S : S → X,
        (1 - commonWitnessProb m ω A B x_S) ^ (M - N) ∂(Measure.pi fun _ : S ↦ m)) := by
  classical
  intro S
  let k : ℕ := M - N
  let μX := Measure.infinitePi fun _ : ℕ ↦ m
  let μU := Measure.infinitePi fun _ : Sym2 ℕ ↦ TauCeti.Probability.uniformMeasure 0 1
  let μS : Measure (S → ℝ) := Measure.pi fun _ : S ↦ TauCeti.Probability.uniformMeasure 0 1
  let eK : Fin k → ℕ := fun i ↦ N + i.1
  have heK : Function.Injective eK := fun _ _ h ↦ Fin.ext (Nat.add_left_cancel h)
  have hdisj : Disjoint (Set.range (Subtype.val : S → ℕ)) (Set.range eK) := by
    rw [Set.disjoint_left]; rintro _ ⟨v, rfl⟩ ⟨i, hi⟩
    have hv := hN v.1 v.2; dsimp [eK] at hi; omega
  let φX : (ℕ → X) → (S → X) × (Fin k → X) := fun x ↦ (fun v ↦ x v.1, fun i ↦ x (eK i))
  have hmpX : MeasurePreserving φX μX
      ((Measure.pi fun _ : S ↦ m).prod (Measure.pi fun _ : Fin k ↦ m)) :=
    ⟨(measurable_pi_iff.2 fun v ↦ measurable_pi_apply v.1).prodMk
        (measurable_pi_iff.2 fun i ↦ measurable_pi_apply (eK i)), by
      rw [TauCeti.Probability.infinitePi_map_pair_comp (fun _ : ℕ ↦ m) heK hdisj,
        Measure.map_infinitePi_infinitePi_of_inj Subtype.val_injective,
        Measure.infinitePi_eq_pi, Measure.infinitePi_eq_pi]⟩
  let idxU : (_ : Fin k) × S → Sym2 ℕ := fun q ↦ s(eK q.1, q.2.1)
  have hidxU : Function.Injective idxU := by
    rintro ⟨i₁, v₁⟩ ⟨i₂, v₂⟩ h; rw [Sym2.eq_iff] at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Sigma.ext (heK h1) (heq_of_eq (Subtype.val_injective h2))
    · have hv1 := hN v₁.1 v₁.2; have hv2 := hN v₂.1 v₂.2; dsimp [eK] at h1 h2; omega
  let curryU := MeasurableEquiv.piCurry (fun _ : Fin k ↦ fun _ : S ↦ ℝ)
  let φU : (Sym2 ℕ → ℝ) → (Fin k → S → ℝ) := curryU ∘ fun u q ↦ u (idxU q)
  have hmpU : MeasurePreserving φU μU (Measure.pi fun _ : Fin k ↦ μS) :=
    ⟨curryU.measurable.comp (measurable_pi_iff.2 fun q ↦ measurable_pi_apply (idxU q)), by
      rw [← Measure.map_map curryU.measurable (measurable_pi_iff.2 fun q ↦ measurable_pi_apply _),
        Measure.map_infinitePi_infinitePi_of_inj hidxU, Measure.infinitePi_eq_pi,
        (TauCeti.measurePreserving_piCurry
          (fun (_ : Fin k) (_ : S) ↦ TauCeti.Probability.uniformMeasure 0 1)).map_eq]⟩
  let Ψ := MeasurableEquiv.prodAssoc ∘ Prod.map φX φU
  have hmpΨ : MeasurePreserving Ψ (doubleRandomizationSource m)
      ((Measure.pi fun _ : S ↦ m).prod
        ((Measure.pi fun _ : Fin k ↦ m).prod (Measure.pi fun _ : Fin k ↦ μS))) := by
    rw [doubleRandomizationSource_def]
    exact (measurePreserving_prodAssoc _ _ _).comp (hmpX.prod hmpU)
  let GoodPair : Set ((S → X) × (X × (S → ℝ))) :=
    {q | (∀ u : A, q.2.2 ⟨u.1, Finset.mem_union_left B u.2⟩ <
        ω (q.1 ⟨u.1, Finset.mem_union_left B u.2⟩) q.2.1) ∧
      ∀ w : B, ¬ (q.2.2 ⟨w.1, Finset.mem_union_right A w.2⟩ <
        ω (q.1 ⟨w.1, Finset.mem_union_right A w.2⟩) q.2.1)}
  have hGoodPair_m : MeasurableSet GoodPair := by
    rw [show GoodPair =
        (⋂ u : A, {q : (S → X) × (X × (S → ℝ)) |
          q.2.2 ⟨u.1, Finset.mem_union_left B u.2⟩ <
            ω (q.1 ⟨u.1, Finset.mem_union_left B u.2⟩) q.2.1}) ∩
        ⋂ w : B, {q : (S → X) × (X × (S → ℝ)) |
          q.2.2 ⟨w.1, Finset.mem_union_right A w.2⟩ <
            ω (q.1 ⟨w.1, Finset.mem_union_right A w.2⟩) q.2.1}ᶜ by ext q; simp [GoodPair]]
    exact (MeasurableSet.iInter fun u ↦ measurableSet_lt
      ((measurable_pi_apply (X := fun _ : S ↦ ℝ) _).comp (measurable_snd.comp measurable_snd))
      (ω.measurable.comp (((measurable_pi_apply (X := fun _ : S ↦ X) _).comp measurable_fst).prodMk
        (measurable_fst.comp measurable_snd)))).inter
      (MeasurableSet.iInter fun w ↦ (measurableSet_lt
        ((measurable_pi_apply (X := fun _ : S ↦ ℝ) _).comp (measurable_snd.comp measurable_snd))
        (ω.measurable.comp
          (((measurable_pi_apply (X := fun _ : S ↦ X) _).comp measurable_fst).prodMk
            (measurable_fst.comp measurable_snd)))).compl)
  let Good (x_S : S → X) : Set (X × (S → ℝ)) := Prod.mk x_S ⁻¹' GoodPair
  have hGoodm (x_S : S → X) : MeasurableSet (Good x_S) :=
    hGoodPair_m.preimage measurable_prodMk_left
  let Target : Set ((S → X) × ((Fin k → X) × (Fin k → S → ℝ))) :=
    {q | ∀ i : Fin k, (q.2.1 i, q.2.2 i) ∉ Good q.1}
  have hTargetm : MeasurableSet Target := by
    rw [show Target = ⋂ i : Fin k, (fun q : (S → X) × ((Fin k → X) × (Fin k → S → ℝ)) ↦
        (q.1, (q.2.1 i, q.2.2 i))) ⁻¹' GoodPairᶜ by ext q; simp [Target, Good]]
    exact MeasurableSet.iInter fun i ↦ hGoodPair_m.compl.preimage
      (measurable_fst.prodMk (((measurable_pi_apply (X := fun _ ↦ X) i).comp
        (measurable_fst.comp measurable_snd)).prodMk
        ((measurable_pi_apply (X := fun _ ↦ S → ℝ) i).comp
          (measurable_snd.comp measurable_snd))))
  let Evt : Set (SimpleGraph ℕ) :=
    {G | ∀ z ∈ Finset.Ico N M, ¬ ((∀ u ∈ A, G.Adj z u) ∧ (∀ w ∈ B, ¬ G.Adj z w))}
  have hpre : (fun p : (ℕ → X) × (Sym2 ℕ → ℝ) ↦ doubleRandomizationGraph ω p.1 p.2) ⁻¹' Evt =
      Ψ ⁻¹' Target := by
    ext ⟨x, u⟩
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Evt, Target, Good, GoodPair, Ψ,
      MeasurableEquiv.prodAssoc, φX, φU, curryU, eK]
    change (∀ z ∈ Finset.Ico N M, ¬ ((∀ a ∈ A, (doubleRandomizationGraph ω x u).Adj z a) ∧
        ∀ b ∈ B, ¬ (doubleRandomizationGraph ω x u).Adj z b)) ↔
      ∀ i : Fin k, ¬ ((∀ a : A, u s(N + i.1, a.1) < ω (x a.1) (x (N + i.1))) ∧
        ∀ b : B, ¬ (u s(N + i.1, b.1) < ω (x b.1) (x (N + i.1))))
    refine ⟨fun h i hbad ↦ h (N + i.1) (Finset.mem_Ico.2 ⟨Nat.le_add_right N i.1, by omega⟩)
        ⟨fun a ha ↦ ?_, fun b hb hadj ↦ ?_⟩,
      fun h z hz hbad ↦ ?_⟩
    · have hne : N + i.1 ≠ a := by have := hN a (Finset.mem_union_left B ha); omega
      rw [doubleRandomizationGraph_adj, ω.symm]; exact ⟨hne, hbad.1 ⟨a, ha⟩⟩
    · rw [doubleRandomizationGraph_adj, ω.symm] at hadj; exact hbad.2 ⟨b, hb⟩ hadj.2
    · rw [Finset.mem_Ico] at hz
      refine h ⟨z - N, by omega⟩ ⟨fun a ↦ ?_, fun b hnb ↦ ?_⟩
      · have hadj := (doubleRandomizationGraph_adj ω x u z a.1).1 (hbad.1 a.1 a.2)
        rw [show N + (z - N) = z by omega, ω.symm]; exact hadj.2
      · have hne : z ≠ b.1 := by have := hN b.1 (Finset.mem_union_right A b.2); omega
        have hnb' : u s(z, b.1) < ω (x z) (x b.1) := by
          simpa only [show N + (z - N) = z by omega, ω.symm] using hnb
        exact hbad.2 b.1 b.2 ((doubleRandomizationGraph_adj ω x u z b.1).2 ⟨hne, hnb'⟩)
  have hGood_meas (x_S : S → X) :
      (m.prod μS) (Good x_S) = ENNReal.ofReal (commonWitnessProb m ω A B x_S) := by
    rw [Measure.prod_apply (hGoodm x_S)]
    have hslice (y : X) : μS (Prod.mk y ⁻¹' Good x_S) =
        ENNReal.ofReal (witnessIntegrand ω A B x_S y) := by
      let targ (v : S) : Set ℝ :=
        if v.1 ∈ A then Set.Iio (ω (x_S v) y) else Set.Ici (ω (x_S v) y)
      have hset : Prod.mk y ⁻¹' Good x_S = Set.univ.pi targ := by
        ext w; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Good, GoodPair,
          Set.mem_univ_pi, targ]
        refine ⟨fun ⟨hA, hB⟩ v ↦ ?_, fun hw ↦ ⟨fun u ↦ ?_, fun b ↦ ?_⟩⟩
        · split_ifs with hvA
          · exact hA ⟨v.1, hvA⟩
          · exact not_lt.1 (hB ⟨v.1, (Finset.mem_union.1 v.2).resolve_left hvA⟩)
        · simpa [u.2] using hw ⟨u.1, Finset.mem_union_left B u.2⟩
        · simpa [Finset.disjoint_right.1 hAB b.2] using hw ⟨b.1, Finset.mem_union_right A b.2⟩
      rw [hset, Measure.pi_pi]
      have hfac (v : S) : TauCeti.Probability.uniformMeasure 0 1 (targ v) =
          ENNReal.ofReal (if v.1 ∈ A then ω (x_S v) y else 1 - ω (x_S v) y) := by
        dsimp [targ]; split_ifs
        · simpa only [sub_zero, div_one] using
            TauCeti.Probability.uniformMeasure_Iio zero_lt_one (ω.le_one _ _)
        · simpa only [sub_zero, div_one] using
            TauCeti.Probability.uniformMeasure_Ici zero_lt_one (ω.nonneg _ _)
      simp_rw [hfac]
      rw [← ENNReal.ofReal_prod_of_nonneg fun v _ ↦ by
        split_ifs; exacts [ω.nonneg _ _, sub_nonneg.2 (ω.le_one _ _)]]
      congr 1
      let g (v : ℕ) : ℝ := if hv : v ∈ A ∪ B then
        (if v ∈ A then ω (x_S ⟨v, hv⟩) y else 1 - ω (x_S ⟨v, hv⟩) y) else 1
      have hP : (∏ v : S, if v.1 ∈ A then ω (x_S v) y else 1 - ω (x_S v) y) = ∏ v ∈ A ∪ B, g v :=
        (Finset.prod_congr rfl fun v _ ↦ by
          simp only [g, v.2, ↓reduceDIte, Subtype.coe_eta]).trans (Finset.prod_coe_sort (A ∪ B) g)
      rw [hP, Finset.prod_union hAB, witnessIntegrand,
        ← Finset.prod_coe_sort A, ← Finset.prod_coe_sort B]
      refine congrArg₂ (· * ·)
        (Finset.prod_congr rfl fun u _ ↦ by
          simp only [g, Finset.mem_union_left B u.2, ↓reduceDIte, u.2, ↓reduceIte])
        (Finset.prod_congr rfl fun w _ ↦ by
          simp only [g, Finset.mem_union_right A w.2, ↓reduceDIte,
            Finset.disjoint_right.1 hAB w.2, ↓reduceIte])
    simp_rw [hslice]
    exact (ofReal_integral_eq_lintegral_ofReal (integrable_witnessIntegrand m ω A B x_S)
      (ae_of_all _ fun z ↦ (witnessIntegrand_bounds ω A B x_S z).1)).symm
  rw [doubleRandomization_def,
    Measure.map_apply (measurable_doubleRandomizationGraph ω) (measurableSet_miss A B _),
    hpre, ← Measure.map_apply hmpΨ.measurable hTargetm, hmpΨ.map_eq, Measure.prod_apply hTargetm]
  have hTarget_slice (x_S : S → X) :
      ((Measure.pi fun _ : Fin k ↦ m).prod (Measure.pi fun _ : Fin k ↦ μS))
          (Prod.mk x_S ⁻¹' Target) =
        ENNReal.ofReal ((1 - commonWitnessProb m ω A B x_S) ^ k) := by
    rw [show Prod.mk x_S ⁻¹' Target =
        {p : (Fin k → X) × (Fin k → S → ℝ) | ∀ i : Fin k, (p.1 i, p.2 i) ∈ (Good x_S)ᶜ} from rfl,
      pi_prod_pi_all_mem m μS (Good x_S)ᶜ (hGoodm x_S).compl k,
      measure_compl (hGoodm x_S) (measure_ne_top _ _), measure_univ, hGood_meas x_S,
      ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (commonWitnessProb_bounds m ω A B x_S).1,
      ← ENNReal.ofReal_pow (sub_nonneg.2 (commonWitnessProb_bounds m ω A B x_S).2)]
  simp_rw [hTarget_slice]
  have hint_S : Integrable (fun x_S : S → X ↦ (1 - commonWitnessProb m ω A B x_S) ^ k)
      (Measure.pi fun _ : S ↦ m) :=
    (integrable_const (1 : ℝ)).mono'
      (((measurable_const.sub (measurable_witnessIntegrand_pair ω A
        B).stronglyMeasurable.integral_prod_right'.measurable).pow_const k).aestronglyMeasurable)
      (ae_of_all _ fun x_S ↦ by
        have hb := commonWitnessProb_bounds m ω A B x_S
        rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (sub_nonneg.2 hb.2) k)]
        exact pow_le_one₀ (sub_nonneg.2 hb.2) (sub_le_self _ hb.1))
  exact (ofReal_integral_eq_lintegral_ofReal hint_S (ae_of_all _ fun x_S ↦
    pow_nonneg (sub_nonneg.2 (commonWitnessProb_bounds m ω A B x_S).2) k)).symm

private lemma commonWitnessProb_eq_zero_iff {X : Type*} [MeasurableSpace X] (m : Measure X)
    [IsProbabilityMeasure m] (ω : Graphon X m) (A B : Finset ℕ) (x_S : ↥(A ∪ B) → X) :
    commonWitnessProb m ω A B x_S = 0 ↔
      m {z : X | (∀ u : A, 0 < ω (x_S ⟨u.1, Finset.mem_union_left B u.2⟩) z) ∧
        ∀ w : B, ω (x_S ⟨w.1, Finset.mem_union_right A w.2⟩) z < 1} = 0 := by
  have hset : {z : X | (∀ u : A, 0 < ω (x_S ⟨u.1, Finset.mem_union_left B u.2⟩) z) ∧
      ∀ w : B, ω (x_S ⟨w.1, Finset.mem_union_right A w.2⟩) z < 1} =
      {z : X | witnessIntegrand ω A B x_S z ≠ 0} := by
    ext z; simp only [Set.mem_ofPred_eq, witnessIntegrand, mul_ne_zero_iff,
      Finset.prod_ne_zero_iff, Finset.mem_univ, true_implies, ne_eq, sub_eq_zero]
    exact and_congr
      (forall_congr' fun u ↦ ⟨fun h ↦ h.ne', fun h ↦ lt_of_le_of_ne (ω.nonneg _ _) (Ne.symm h)⟩)
      (forall_congr' fun w ↦ ⟨fun h ↦ h.ne', fun h ↦ lt_of_le_of_ne (ω.le_one _ _) (Ne.symm h)⟩)
  rw [hset, commonWitnessProb, integral_eq_zero_iff_of_nonneg
    (fun z ↦ (witnessIntegrand_bounds ω A B x_S z).1) (integrable_witnessIntegrand m ω A B x_S)]
  change (∀ᵐ z ∂m, witnessIntegrand ω A B x_S z = 0) ↔ _
  rw [ae_iff]

private lemma doubleRandomization_miss_tail_eq {X : Type*} [MeasurableSpace X]
    (m : Measure X) [IsProbabilityMeasure m] (ω : Graphon X m) (A B : Finset ℕ)
    (hAB : Disjoint A B) (N : ℕ) (hN : ∀ v ∈ A ∪ B, v < N) :
    doubleRandomization ω
        {G : SimpleGraph ℕ | ∀ z ≥ N, ¬ ((∀ u ∈ A, G.Adj z u) ∧ (∀ w ∈ B, ¬ G.Adj z w))} =
      (Measure.pi fun _ : ↥(A ∪ B) ↦ m) {x_S | commonWitnessProb m ω A B x_S = 0} := by
  let S := ↥(A ∪ B)
  let Miss (k : ℕ) : Set (SimpleGraph ℕ) :=
    {G | ∀ z ∈ Finset.Ico N (N + k), ¬ ((∀ u ∈ A, G.Adj z u) ∧ (∀ w ∈ B, ¬ G.Adj z w))}
  have hinter : ⋂ k : ℕ, Miss k =
      {G : SimpleGraph ℕ | ∀ z ≥ N, ¬ ((∀ u ∈ A, G.Adj z u) ∧ (∀ w ∈ B, ¬ G.Adj z w))} := by
    ext G; simp only [Set.mem_iInter, Set.mem_ofPred_eq, Miss, Finset.mem_Ico]
    exact ⟨fun h z hz ↦ h (z - N + 1) z ⟨hz, by omega⟩, fun h k z ⟨hz, _⟩ ↦ h z hz⟩
  have htend_m : Tendsto (fun k ↦ doubleRandomization ω (Miss k)) atTop
      (𝓝 (doubleRandomization ω
        {G : SimpleGraph ℕ | ∀ z ≥ N, ¬ ((∀ u ∈ A, G.Adj z u) ∧ (∀ w ∈ B, ¬ G.Adj z w))})) := by
    rw [← hinter]
    exact tendsto_measure_iInter_atTop
      (fun k ↦ (measurableSet_miss A B (Finset.Ico N (N + k))).nullMeasurableSet)
      (fun _ _ hle G hG z hz ↦ hG z (Finset.Ico_subset_Ico_right (Nat.add_le_add_left hle N) hz))
      ⟨0, measure_ne_top _ _⟩
  let q := commonWitnessProb m ω A B
  have hqm : Measurable q :=
    (measurable_witnessIntegrand_pair ω A B).stronglyMeasurable.integral_prod_right'.measurable
  have htend_int : Tendsto
      (fun k : ℕ ↦ ∫ x_S : S → X, (1 - q x_S) ^ k ∂(Measure.pi fun _ : S ↦ m)) atTop
      (𝓝 (∫ x_S : S → X, {x_S : S → X | q x_S = 0}.indicator 1 x_S
        ∂(Measure.pi fun _ : S ↦ m))) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun k ↦ ((measurable_const.sub hqm).pow_const k).aestronglyMeasurable)
      (integrable_const (1 : ℝ)) (fun k ↦ ae_of_all _ fun x_S ↦ ?_) (ae_of_all _ fun x_S ↦ ?_)
    · have hb := commonWitnessProb_bounds m ω A B x_S
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (sub_nonneg.2 hb.2) k)]
      exact pow_le_one₀ (sub_nonneg.2 hb.2) (sub_le_self _ hb.1)
    · have hb := commonWitnessProb_bounds m ω A B x_S
      by_cases h0 : q x_S = 0
      · simp only [h0, sub_zero, one_pow]
        rw [Set.indicator_of_mem (show x_S ∈ {x_S : S → X | q x_S = 0} from h0), Pi.one_apply]
        exact tendsto_const_nhds
      · rw [Set.indicator_of_notMem (by simpa using h0)]
        exact tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.2 hb.2)
          (sub_lt_self 1 (lt_of_le_of_ne hb.1 (Ne.symm h0)))
  have hlim_eq : ENNReal.ofReal (∫ x_S : S → X, {x_S : S → X | q x_S = 0}.indicator 1 x_S
      ∂(Measure.pi fun _ : S ↦ m)) = (Measure.pi fun _ : S ↦ m) {x_S : S → X | q x_S = 0} := by
    rw [show {x_S : S → X | q x_S = 0} = q ⁻¹' {0} from rfl,
      integral_indicator_one (hqm (measurableSet_singleton 0)), MeasureTheory.ofReal_measureReal]
  have htend_e : Tendsto (fun k ↦ doubleRandomization ω (Miss k)) atTop
      (𝓝 ((Measure.pi fun _ : S ↦ m) {x_S : S → X | q x_S = 0})) := by
    rw [show (fun k ↦ doubleRandomization ω (Miss k)) =
        fun k ↦ ENNReal.ofReal (∫ x_S : S → X, (1 - q x_S) ^ k ∂(Measure.pi fun _ : S ↦ m))
      from funext fun k ↦ by simpa only [Nat.add_sub_cancel_left] using
        prod_pi_univ_split_measure m ω A B hAB N (N + k) (Nat.le_add_right N k) hN, ← hlim_eq]
    exact ENNReal.tendsto_ofReal htend_int
  exact tendsto_nhds_unique htend_m htend_e

private lemma pi_equiv_sum_prod_equiv {X : Type*} [MeasurableSpace X] (m : Measure X)
    [IsProbabilityMeasure m] (A B : Finset ℕ) (hAB : Disjoint A B) :
    ∃ e : (↥(A ∪ B) → X) ≃ᵐ ((Fin A.card → X) × (Fin B.card → X)),
      MeasurePreserving e (Measure.pi fun _ : ↥(A ∪ B) ↦ m)
        ((Measure.pi fun _ : Fin A.card ↦ m).prod (Measure.pi fun _ : Fin B.card ↦ m)) ∧
      (∀ (x_S : ↥(A ∪ B) → X) (u : A),
        (e x_S).1 (A.equivFin u) = x_S ⟨u.1, Finset.mem_union_left B u.2⟩) ∧
      ∀ (x_S : ↥(A ∪ B) → X) (w : B),
        (e x_S).2 (B.equivFin w) = x_S ⟨w.1, Finset.mem_union_right A w.2⟩ := by
  let e₁ := (MeasurableEquiv.piFinsetUnion (fun _ : ℕ ↦ X) hAB).symm
  let eA := MeasurableEquiv.piCongrLeft (fun _ ↦ X) A.equivFin
  let eB := MeasurableEquiv.piCongrLeft (fun _ ↦ X) B.equivFin
  refine ⟨e₁.trans (eA.prodCongr eB),
    ((MeasureTheory.measurePreserving_piCongrLeft (fun _ : Fin A.card ↦ m) A.equivFin).prod
      (MeasureTheory.measurePreserving_piCongrLeft (fun _ : Fin B.card ↦ m) B.equivFin)).comp
      (measurePreserving_piFinsetUnion hAB (fun _ : ℕ ↦ m)).symm, fun x_S u ↦ ?_, fun x_S w ↦ ?_⟩
  · have h := congrFun ((MeasurableEquiv.piFinsetUnion (fun _ : ℕ ↦ X) hAB).apply_symm_apply x_S)
      ⟨u.1, Finset.mem_union_left B u.2⟩
    change Equiv.piFinsetUnion (fun _ : ℕ ↦ X) hAB (e₁ x_S) ⟨u.1, _⟩ = _ at h
    rw [Equiv.piFinsetUnion_left _ hAB u.2] at h
    change eA (e₁ x_S).1 (A.equivFin u) = _
    rwa [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
  · have h := congrFun ((MeasurableEquiv.piFinsetUnion (fun _ : ℕ ↦ X) hAB).apply_symm_apply x_S)
      ⟨w.1, Finset.mem_union_right A w.2⟩
    change Equiv.piFinsetUnion (fun _ : ℕ ↦ X) hAB (e₁ x_S) ⟨w.1, _⟩ = _ at h
    rw [Equiv.piFinsetUnion_right _ hAB w.2] at h
    change eB (e₁ x_S).2 (B.equivFin w) = _
    rwa [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]

/-- **Theorem 9 (double randomization universality criterion, §4.2.1, `main.tex:963-993`).**
For any generalized measurable graph `(X, m, ω)`, `doubleRandomization ω` is concentrated on
countably universal graphs if and only if `IsUniversalGeneralizedGraph ω`. -/
theorem theorem9_iff {X : Type*} [MeasurableSpace X] (m : Measure X) [IsProbabilityMeasure m]
    (ω : Graphon X m) :
    doubleRandomization ω {G : SimpleGraph ℕ | G.IsCountablyUniversal} = 1 ↔
      IsUniversalGeneralizedGraph ω := by
  let BadTail (A B : Finset ℕ) : Set (SimpleGraph ℕ) :=
    {G : SimpleGraph ℕ | ∀ z ≥ (A ∪ B).sup id + 1,
      ¬ ((∀ u ∈ A, G.Adj z u) ∧ (∀ w ∈ B, ¬ G.Adj z w))}
  let USet (r s : ℕ) : Set ((Fin r → X) × (Fin s → X)) :=
    {q | 0 < m {z : X | (∀ i : Fin r, 0 < ω (q.1 i) z) ∧ ∀ j : Fin s, ω (q.2 j) z < 1}}
  have huniv_compl :
      {G : SimpleGraph ℕ | G.IsCountablyUniversal}ᶜ =
        ⋃ (p : {p : Finset ℕ × Finset ℕ // Disjoint p.1 p.2}), BadTail p.1.1 p.1.2 := by
    ext G
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_iUnion, Subtype.exists,
      Prod.exists, countable_universal_iff_extension, BadTail]
    push Not
    constructor
    · rintro ⟨A, B, hAB, hno⟩
      refine ⟨A, B, hAB, fun z hz hA ↦ hno z (fun hzB ↦ ?_) hA⟩
      have hlt := Nat.lt_succ_of_le (Finset.le_sup (f := id) (Finset.mem_union_right A hzB))
      dsimp at hlt; omega
    · rintro ⟨A, B, hAB, htail⟩
      let N := (A ∪ B).sup id + 1
      refine ⟨A, Finset.range N \ A ∪ B,
        Finset.disjoint_union_right.2 ⟨disjoint_sdiff_self_right, hAB⟩, fun z hzB hA ↦ ?_⟩
      have hge : N ≤ z := by_contra fun hlt ↦ hzB <| Finset.mem_union_left B <|
        Finset.mem_sdiff.2 ⟨Finset.mem_range.2 (not_le.1 hlt), fun hzA ↦
          G.ne_of_adj (hA z hzA) rfl⟩
      obtain ⟨w, hwB, hw_adj⟩ := htail z hge hA
      exact ⟨w, Finset.mem_union_right _ hwB, hw_adj⟩
  have hmiss_zero (A B : Finset ℕ) (hAB : Disjoint A B) :
      doubleRandomization ω (BadTail A B) = 0 ↔
        ∀ᵐ p ∂((Measure.pi fun _ : Fin A.card ↦ m).prod (Measure.pi fun _ : Fin B.card ↦ m)),
          p ∈ USet A.card B.card := by
    let N := (A ∪ B).sup id + 1
    have hN : ∀ v ∈ A ∪ B, v < N := fun v hv ↦ Nat.lt_succ_of_le (Finset.le_sup (f := id) hv)
    obtain ⟨e, hmp, hleft, hright⟩ := pi_equiv_sum_prod_equiv m A B hAB
    have hpre : {x_S : ↥(A ∪ B) → X | commonWitnessProb m ω A B x_S = 0} =
        e ⁻¹' (USet A.card B.card)ᶜ := by
      ext x_S
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_compl_iff, USet,
        commonWitnessProb_eq_zero_iff, not_lt, nonpos_iff_eq_zero]
      have hset :
          {z : X | (∀ u : A, 0 < ω (x_S ⟨u.1, Finset.mem_union_left B u.2⟩) z) ∧
            ∀ w : B, ω (x_S ⟨w.1, Finset.mem_union_right A w.2⟩) z < 1} =
          {z : X | (∀ i : Fin A.card, 0 < ω ((e x_S).1 i) z) ∧
            ∀ j : Fin B.card, ω ((e x_S).2 j) z < 1} := by
        ext z; simp only [Set.mem_ofPred_eq]
        refine and_congr ?_ ?_
        · exact ⟨fun h i ↦ by simpa only [← hleft x_S (A.equivFin.symm i),
              Equiv.apply_symm_apply] using h (A.equivFin.symm i),
            fun h u ↦ by simpa only [← hleft x_S u] using h (A.equivFin u)⟩
        · exact ⟨fun h j ↦ by simpa only [← hright x_S (B.equivFin.symm j),
              Equiv.apply_symm_apply] using h (B.equivFin.symm j),
            fun h w ↦ by simpa only [← hright x_S w] using h (B.equivFin w)⟩
      rw [hset]
    rw [doubleRandomization_miss_tail_eq m ω A B hAB N hN, hpre, ← MeasurableEquiv.map_apply e,
      hmp.map_eq, ae_iff]
    rfl
  rw [← prob_compl_eq_zero_iff measurableSet_isCountablyUniversal, huniv_compl,
    measure_iUnion_null_iff, isUniversalGeneralizedGraph_iff]
  constructor
  · intro h n k
    let A := Finset.range n; let B := Finset.Ico n (n + k)
    have hAB : Disjoint A B := Finset.disjoint_iff_ne.2 fun a ha b hb ↦ by
      rw [Finset.mem_range] at ha; rw [Finset.mem_Ico] at hb; omega
    have hAB_miss := (hmiss_zero A B hAB).1 (h ⟨(A, B), hAB⟩)
    have hBk : B.card = k := by simp [B, Nat.card_Ico]
    let eA := MeasurableEquiv.piCongrLeft (fun _ ↦ X) (finCongr (Finset.card_range n))
    let eB := MeasurableEquiv.piCongrLeft (fun _ ↦ X) (finCongr hBk)
    have hmp : MeasurePreserving (eA.prodCongr eB)
        ((Measure.pi fun _ : Fin A.card ↦ m).prod (Measure.pi fun _ : Fin B.card ↦ m))
        ((Measure.pi fun _ : Fin n ↦ m).prod (Measure.pi fun _ : Fin k ↦ m)) :=
      (MeasureTheory.measurePreserving_piCongrLeft (fun _ : Fin n ↦ m) _).prod
        (MeasureTheory.measurePreserving_piCongrLeft (fun _ : Fin k ↦ m) _)
    have hpre : USet A.card B.card = (eA.prodCongr eB) ⁻¹' USet n k := by
      ext ⟨x, y⟩; simp only [USet, Set.mem_ofPred_eq, Set.mem_preimage]
      rw [show (eA.prodCongr eB) (x, y) = (eA x, eB y) from rfl,
        show {z : X | (∀ i : Fin A.card, 0 < ω (x i) z) ∧ ∀ j : Fin B.card, ω (y j) z < 1} =
          {z : X | (∀ i : Fin n, 0 < ω (eA x i) z) ∧ ∀ j : Fin k, ω (eB y j) z < 1} by
        ext z; simp only [Set.mem_ofPred_eq, eA, eB, MeasurableEquiv.coe_piCongrLeft,
          Equiv.piCongrLeft_apply]
        exact and_congr ((finCongr (Finset.card_range n)).forall_congr_left)
          ((finCongr hBk).forall_congr_left)]
    have hzero := ae_iff.1 hAB_miss
    rw [show {p : (Fin A.card → X) × (Fin B.card → X) | ¬ p ∈ USet A.card B.card} =
        (USet A.card B.card)ᶜ from rfl, hpre, ← Set.preimage_compl,
      ← MeasurableEquiv.map_apply (eA.prodCongr eB), hmp.map_eq] at hzero
    exact ae_iff.2 hzero
  · intro h ⟨⟨A, B⟩, hAB⟩; exact (hmiss_zero A B hAB).2 (h A.card B.card)

/-- **Theorem 9 (complete list of ergodic invariant measures on universal countable graphs,
§4.2.1, `main.tex:989-993`).** Every permutation-ergodic probability measure concentrated on
countably universal graphs is generated by double randomization from a universal generalized
measurable graph `ω` on `([0, 1], volume)`. -/
theorem theorem9_ergodic_universal_complete_list {ν : Measure (SimpleGraph ℕ)}
    (hν_erg : IsPermErgodic ν)
    (hν_univ : ν {G : SimpleGraph ℕ | G.IsCountablyUniversal} = 1) :
    ∃ ω : Graphon I (volume : Measure I),
      IsUniversalGeneralizedGraph ω ∧ doubleRandomization ω = ν := by
  obtain ⟨ω, hω⟩ := theorem8_aldous_representation hν_erg
  exact ⟨ω, (theorem9_iff volume ω).1 (by rwa [hω]), hω⟩

end DoubleRandomizationTheorems

end Papers.arxiv_0804_3386

end
end
