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

public import Papers.arxiv_0804_3386.CliqueFreeUniversal
public import Papers.arxiv_0804_3386.ContinuousGraphs
public import Papers.arxiv_0804_3386.Defs
public import Papers.arxiv_0804_3386.ShiftInvariantUniversal
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Analysis.Real.Cardinality
import TauCeti.Combinatorics.DenseGraphLimits.CutMetric.Distance
import TauCeti.Combinatorics.DenseGraphLimits.Sampling.Infinite
import TauCeti.Combinatorics.SimpleGraph.Measurable
import TauCeti.Probability.Independence.InfinitePi

/-!
# Classification and Uncountable Families of Vertex-Randomization Measures (§4.1)

Formalization of Section 4.1 of F. V. Petrov and A. M. Vershik, *Uncountable Graphs and Invariant
Measures on the Set of Universal Countable Graphs* (`arXiv:0804.3386v3`, `30.06.09`), together
with concrete instantiations of Theorem 4, Corollary 1, and the atomic-measure counterexample on
the shift-invariant and `K_s`-free universal topological graphs constructed in Section 3.

## Main declarations

- **Concrete Theorem 4 / Corollary 1 / atomic-counterexample instantiations**:
  `gaussianUniversalMeasurableGraph_isUniversal`,
  `gaussianTriangleFreeMeasurableGraph_isCliqueFreeUniversal`,
  `counterexample_shiftUniversal_atomic`, `counterexample_shiftTriangleFree_atomic`,
  `counterexample_cliqueFreeTopGraph_atomic`.
- **Vertex-randomization classification and uncountably many singular ergodic measures (§4.1)**:
  `theorem6_pure_vertexMeasure_eq_iff_isIso`, `theorem6_universal_vertexMeasure_eq_iff_isIso`,
  `theorem6_cliqueFree_vertexMeasure_eq_iff_isIso`, `degreeFn`, `degreeDist`,
  `degreeDist_eq_of_isIso`, `mFamily`, `strictMono_vertexMeasure_adj_mFamily`,
  `exists_uncountably_many_ergodic_universal_measures`,
  `exists_uncountably_many_ergodic_cliqueFree_measures`.

## Source correspondence

- `main.tex:505-536, 785-804` (concrete Gaussian and atomic-counterexample instantiations):
  `gaussianUniversalMeasurableGraph_isUniversal`,
  `gaussianTriangleFreeMeasurableGraph_isCliqueFreeUniversal`,
  `counterexample_shiftUniversal_atomic`, `counterexample_shiftTriangleFree_atomic`,
  `counterexample_cliqueFreeTopGraph_atomic`.
- `main.tex:157-164, 844-863` (Theorem 6, degree distribution invariant, uncountably many
  mutually singular ergodic measures): `theorem6_pure_vertexMeasure_eq_iff_isIso`,
  `theorem6_universal_vertexMeasure_eq_iff_isIso`,
  `theorem6_cliqueFree_vertexMeasure_eq_iff_isIso`, `degreeFn`, `degreeDist`,
  `degreeDist_eq_of_isIso`, `exists_uncountably_many_ergodic_universal_measures`,
  `exists_uncountably_many_ergodic_cliqueFree_measures`.

## Formalization notes

None in this module beyond the Section 2.3 atomlessness requirement instantiated in
`counterexample_shiftUniversal_atomic`, `counterexample_shiftTriangleFree_atomic`, and
`counterexample_cliqueFreeTopGraph_atomic` (see `ContinuousGraphs.lean` and `README.md`,
`## Formalization Notes`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology unitInterval

namespace Papers.arxiv_0804_3386

open TauCeti.DenseGraphLimits DenseGraphLimits

/-! ### 0. Concrete Theorem 4 / Corollary 1 / Atomic-Counterexample Instantiations -/

section ConcreteInstantiations

/-- The standard Gaussian measurable graph built on `shiftUniversalGraph` is a universal
measurable graph, and its vertex-randomization law is permutation-ergodic and concentrated on
countably universal graphs. -/
theorem gaussianUniversalMeasurableGraph_isUniversal :
    gaussianUniversalMeasurableGraph.IsUniversal ∧
      IsPermErgodic gaussianUniversalMeasurableGraph.vertexMeasure ∧
      gaussianUniversalMeasurableGraph.vertexMeasure
        {G : SimpleGraph ℕ | G.IsCountablyUniversal} = 1 := by
  let _ := nullSingletonClass_gaussianReal_zero_one
  let _ := isOpenPosMeasure_gaussianReal_zero_one
  have hM : gaussianUniversalMeasurableGraph.IsUniversal := by
    rw [gaussianUniversalMeasurableGraph_def]
    exact theorem4_universal (gaussianReal 0 1) shiftUniversalGraph_isTopologicallyUniversal
  exact ⟨hM, (theorem3_universal hM).2.1, (theorem3_universal hM).2.2⟩

/-- The standard Gaussian measurable graph built on `shiftTriangleFreeGraph` is a
`3`-clique-free universal measurable graph, and its vertex-randomization law is
permutation-ergodic and concentrated on countably triangle-free universal graphs. -/
theorem gaussianTriangleFreeMeasurableGraph_isCliqueFreeUniversal :
    gaussianTriangleFreeMeasurableGraph.IsCliqueFreeUniversal 3 ∧
      IsPermErgodic gaussianTriangleFreeMeasurableGraph.vertexMeasure ∧
      gaussianTriangleFreeMeasurableGraph.vertexMeasure
        {G : SimpleGraph ℕ | G.IsCountablyUniversalCliqueFree 3} = 1 := by
  let _ := nullSingletonClass_gaussianReal_zero_one
  let _ := isOpenPosMeasure_gaussianReal_zero_one
  have hM : gaussianTriangleFreeMeasurableGraph.IsCliqueFreeUniversal 3 := by
    rw [gaussianTriangleFreeMeasurableGraph_def]
    exact theorem4_clique_free (by decide : 3 ≤ 3) (gaussianReal 0 1)
      shiftTriangleFreeGraph_isTopologicallyCliqueFreeUniversal
  exact ⟨hM, (theorem3_clique_free hM).2.1, (theorem3_clique_free hM).2.2⟩

/-- Instantiation of the Section 2.3 atomic-measure counterexample on `shiftUniversalGraph`:
although `shiftUniversalGraph` is topologically universal and `atomicMixedMeasure` is an
`IsOpenPosMeasure` probability measure, it has an atom and yields probability `0` for countable
universality. -/
theorem counterexample_shiftUniversal_atomic :
    shiftUniversalGraph.IsTopologicallyUniversal ∧
      IsProbabilityMeasure atomicMixedMeasure ∧
      Measure.IsOpenPosMeasure atomicMixedMeasure ∧
      ¬ NullSingletonClass atomicMixedMeasure ∧
      ((Measure.infinitePi fun _ : ℕ ↦ atomicMixedMeasure).map
        (vertexMap shiftUniversalGraph.edgeSet))
        {G : SimpleGraph ℕ | G.IsCountablyUniversal} = 0 := by
  obtain ⟨h1, h2, h3, h4, _⟩ := counterexample_theorem4_corollary1_atomic shiftUniversalGraph
  exact ⟨shiftUniversalGraph_isTopologicallyUniversal, h1, h2, h3, h4⟩

/-- Instantiation of the Section 2.3 atomic-measure counterexample on
`shiftTriangleFreeGraph`. -/
theorem counterexample_shiftTriangleFree_atomic :
    shiftTriangleFreeGraph.IsTopologicallyCliqueFreeUniversal 3 ∧
      IsProbabilityMeasure atomicMixedMeasure ∧
      Measure.IsOpenPosMeasure atomicMixedMeasure ∧
      ¬ NullSingletonClass atomicMixedMeasure ∧
      ((Measure.infinitePi fun _ : ℕ ↦ atomicMixedMeasure).map
        (vertexMap shiftTriangleFreeGraph.edgeSet))
        {G : SimpleGraph ℕ | G.IsCountablyUniversalCliqueFree 3} = 0 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := counterexample_theorem4_corollary1_atomic shiftTriangleFreeGraph
  exact ⟨shiftTriangleFreeGraph_isTopologicallyCliqueFreeUniversal, h1, h2, h3,
    h5 3 (by decide)⟩

/-- Instantiation of the Section 2.3 atomic-measure counterexample on `cliqueFreeTopGraph s hs`
for every `s ≥ 3`. -/
theorem counterexample_cliqueFreeTopGraph_atomic (s : ℕ) (hs : 3 ≤ s) :
    (cliqueFreeTopGraph s hs).IsTopologicallyCliqueFreeUniversal s ∧
      IsProbabilityMeasure atomicMixedMeasure ∧
      Measure.IsOpenPosMeasure atomicMixedMeasure ∧
      ¬ NullSingletonClass atomicMixedMeasure ∧
      ((Measure.infinitePi fun _ : ℕ ↦ atomicMixedMeasure).map
        (vertexMap (cliqueFreeTopGraph s hs).edgeSet))
        {G : SimpleGraph ℕ | G.IsCountablyUniversalCliqueFree s} = 0 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ :=
    counterexample_theorem4_corollary1_atomic (cliqueFreeTopGraph s hs)
  exact ⟨cliqueFreeTopGraph_isTopologicallyCliqueFreeUniversal s hs, h1, h2, h3, h5 s hs⟩

end ConcreteInstantiations

/-! ### 1. Classification of Vertex Randomizations & Uncountably Many Ergodic Measures (§4.1) -/

section ClassificationAndDegree

/-- **Theorem 6 (pure measurable graphs, §4.1).** Two pure measurable graphs `(X₁, m₁, E₁)` and
`(X₂, m₂, E₂)` produce the same vertex-randomization measure if and only if they are
isomorphic modulo null sets. -/
theorem theorem6_pure_vertexMeasure_eq_iff_isIso
    {X₁ X₂ : Type*} [MeasurableSpace X₁] [StandardBorelSpace X₁]
    [MeasurableSpace X₂] [StandardBorelSpace X₂]
    {m₁ : Measure X₁} [IsProbabilityMeasure m₁] [NullSingletonClass m₁]
    {m₂ : Measure X₂} [IsProbabilityMeasure m₂] [NullSingletonClass m₂]
    {M₁ : MeasurableGraph X₁ m₁} {M₂ : MeasurableGraph X₂ m₂}
    (hp₁ : M₁.IsPure) (hp₂ : M₂.IsPure) :
    M₁.vertexMeasure = M₂.vertexMeasure ↔ M₁.IsIso M₂ := by
  constructor
  · intro h
    rw [MeasurableGraph.vertexMeasure_def, MeasurableGraph.vertexMeasure_def] at h
    rw [MeasurableGraph.isPure_def] at hp₁ hp₂
    obtain ⟨T, hT⟩ := Graphon.IsPure.exists_mod0MeasureIso_of_infiniteSampleLaw_eq hp₁ hp₂ h
    rw [MeasurableGraph.isIso_iff]
    refine ⟨T, hT.mono fun p hp ↦ ?_⟩
    simp only [MeasurableGraph.toGraphon_apply] at hp
    classical
    by_cases h1 : (p.1, p.2) ∈ M₁.edgeSet <;>
      by_cases h2 : (T.toFun p.1, T.toFun p.2) ∈ M₂.edgeSet <;> simp_all
  · intro h
    obtain ⟨T, hT⟩ := (MeasurableGraph.isIso_iff M₁ M₂).1 h
    rw [MeasurableGraph.vertexMeasure_def, MeasurableGraph.vertexMeasure_def]
    have hae : ∀ᵐ p ∂(m₁.prod m₁),
        M₁.toGraphon p.1 p.2 =
          (M₂.toGraphon.comap T.toFun T.measurable_toFun m₁) p.1 p.2 :=
      hT.mono fun p hp ↦ by
        simp only [MeasurableGraph.toGraphon_apply, Graphon.comap_apply]
        classical
        by_cases h1 : (p.1, p.2) ∈ M₁.edgeSet <;>
          by_cases h2 : (T.toFun p.1, T.toFun p.2) ∈ M₂.edgeSet <;> simp_all
    have hcd : cutDist M₂.toGraphon (M₂.toGraphon.comap T.toFun T.measurable_toFun m₁) = 0 := by
      rw [cutDist_comap_right M₂.toGraphon M₂.toGraphon T.measurePreserving, cutDist_self]
    exact (infiniteSampleLaw_eq_of_ae_eq hae).trans
      (infiniteSampleLaw_eq_of_cutDist_eq_zero M₂.toGraphon _ hcd).symm

/-- **Theorem 6 (universal measurable graphs, §4.1).** Two universal measurable graphs produce
the same vertex-randomization measure if and only if they are isomorphic modulo null sets. -/
theorem theorem6_universal_vertexMeasure_eq_iff_isIso
    {X₁ X₂ : Type*} [MeasurableSpace X₁] [StandardBorelSpace X₁]
    [MeasurableSpace X₂] [StandardBorelSpace X₂]
    {m₁ : Measure X₁} [IsProbabilityMeasure m₁] [NullSingletonClass m₁]
    {m₂ : Measure X₂} [IsProbabilityMeasure m₂] [NullSingletonClass m₂]
    {M₁ : MeasurableGraph X₁ m₁} {M₂ : MeasurableGraph X₂ m₂}
    (h₁ : M₁.IsUniversal) (h₂ : M₂.IsUniversal) :
    M₁.vertexMeasure = M₂.vertexMeasure ↔ M₁.IsIso M₂ :=
  theorem6_pure_vertexMeasure_eq_iff_isIso
    ((MeasurableGraph.isUniversal_iff M₁).1 h₁).1
    ((MeasurableGraph.isUniversal_iff M₂).1 h₂).1

/-- **Theorem 6 (`K_s`-free universal measurable graphs, §4.1).** Two `K_s`-free universal
measurable graphs produce the same vertex-randomization measure if and only if they are
isomorphic modulo null sets. -/
theorem theorem6_cliqueFree_vertexMeasure_eq_iff_isIso
    {X₁ X₂ : Type*} [MeasurableSpace X₁] [StandardBorelSpace X₁]
    [MeasurableSpace X₂] [StandardBorelSpace X₂]
    {m₁ : Measure X₁} [IsProbabilityMeasure m₁] [NullSingletonClass m₁]
    {m₂ : Measure X₂} [IsProbabilityMeasure m₂] [NullSingletonClass m₂]
    {M₁ : MeasurableGraph X₁ m₁} {M₂ : MeasurableGraph X₂ m₂} {s : ℕ}
    (h₁ : M₁.IsCliqueFreeUniversal s) (h₂ : M₂.IsCliqueFreeUniversal s) :
    M₁.vertexMeasure = M₂.vertexMeasure ↔ M₁.IsIso M₂ :=
  theorem6_pure_vertexMeasure_eq_iff_isIso
    ((MeasurableGraph.isCliqueFreeUniversal_iff M₁ s).1 h₁).1
    ((MeasurableGraph.isCliqueFreeUniversal_iff M₂ s).1 h₂).1

/-- The normalized degree function `x ↦ m(E_x)` of a measurable graph `(X, m, E)` (§4.1). -/
def degreeFn {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    {m : Measure X} [IsProbabilityMeasure m] [NullSingletonClass m]
    (M : MeasurableGraph X m) (x : X) : ℝ :=
  (m (M.nbrs x)).toReal

/-- Definitional formula for `degreeFn`. -/
theorem degreeFn_def {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    {m : Measure X} [IsProbabilityMeasure m] [NullSingletonClass m]
    (M : MeasurableGraph X m) :
    degreeFn M = fun x ↦ (m (M.nbrs x)).toReal := by rfl

/-- Evaluation of `degreeFn`. -/
@[simp]
theorem degreeFn_apply {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    {m : Measure X} [IsProbabilityMeasure m] [NullSingletonClass m]
    (M : MeasurableGraph X m) (x : X) :
    degreeFn M x = (m (M.nbrs x)).toReal := by rfl

/-- Measurability of `degreeFn M`. -/
theorem measurable_degreeFn {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    {m : Measure X} [IsProbabilityMeasure m] [NullSingletonClass m]
    (M : MeasurableGraph X m) :
    Measurable (degreeFn M) := by
  rw [show degreeFn M = fun x ↦ (m (Prod.mk x ⁻¹' M.edgeSet)).toReal from
    funext fun x ↦ by rw [degreeFn_apply, MeasurableGraph.nbrs_def]; rfl]
  exact (measurable_measure_prodMk_left M.measurable_edgeSet).ennreal_toReal

/-- The degree distribution `m.map (degreeFn M)` on `ℝ` of a measurable graph `(X, m, E)`
(§4.1, `main.tex:860-863`). -/
def degreeDist {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    {m : Measure X} [IsProbabilityMeasure m] [NullSingletonClass m]
    (M : MeasurableGraph X m) : Measure ℝ :=
  m.map (degreeFn M)

/-- Definitional formula for `degreeDist`. -/
theorem degreeDist_def {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    {m : Measure X} [IsProbabilityMeasure m] [NullSingletonClass m]
    (M : MeasurableGraph X m) :
    degreeDist M = m.map (degreeFn M) := by rfl

/-- The degree distribution `degreeDist M` is an isomorphism invariant of measurable graphs
(`main.tex:860-863`). -/
theorem degreeDist_eq_of_isIso
    {X₁ X₂ : Type*} [MeasurableSpace X₁] [StandardBorelSpace X₁]
    [MeasurableSpace X₂] [StandardBorelSpace X₂]
    {m₁ : Measure X₁} [IsProbabilityMeasure m₁] [NullSingletonClass m₁]
    {m₂ : Measure X₂} [IsProbabilityMeasure m₂] [NullSingletonClass m₂]
    {M₁ : MeasurableGraph X₁ m₁} {M₂ : MeasurableGraph X₂ m₂}
    (h : M₁.IsIso M₂) :
    degreeDist M₁ = degreeDist M₂ := by
  obtain ⟨T, hT⟩ := (MeasurableGraph.isIso_iff M₁ M₂).1 h
  have hae : degreeFn M₁ =ᵐ[m₁] degreeFn M₂ ∘ T.toFun := by
    filter_upwards [Measure.ae_ae_of_ae_prod hT] with x hx
    have hmeas : m₁ (M₁.nbrs x) = m₁ (T.toFun ⁻¹' M₂.nbrs (T.toFun x)) :=
      measure_congr (hx.mono fun y hy ↦ by simpa [MeasurableGraph.mem_nbrs] using hy)
    rw [degreeFn_apply, Function.comp_apply, degreeFn_apply, hmeas,
      T.measurePreserving.measure_preimage (M₂.measurableSet_nbrs (T.toFun x)).nullMeasurableSet]
  rw [degreeDist_def, degreeDist_def, Measure.map_congr hae,
    ← Measure.map_map (measurable_degreeFn M₂) T.measurable_toFun, T.map_toFun]

end ClassificationAndDegree

section UncountablyManyMeasures

/-- One-parameter continuous family of atomless nondegenerate Borel probability measures on `ℝ`
combining two uniform components on `(a, b)` and `(c, d)` with a small standard Gaussian
component (`t ∈ (0, 1/2)`). -/
def mFamily (a b c d : ℝ) (t : Set.Ioo (0 : ℝ) (1 / 2)) : Measure ℝ :=
  ENNReal.ofReal (1 - (t : ℝ)) • TauCeti.Probability.uniformMeasure a b +
    ENNReal.ofReal ((t : ℝ) / 2) • TauCeti.Probability.uniformMeasure c d +
    ENNReal.ofReal ((t : ℝ) / 2) • gaussianReal 0 1

/-- Definitional formula for `mFamily`. -/
theorem mFamily_def (a b c d : ℝ) (t : Set.Ioo (0 : ℝ) (1 / 2)) :
    mFamily a b c d t =
      ENNReal.ofReal (1 - (t : ℝ)) • TauCeti.Probability.uniformMeasure a b +
        ENNReal.ofReal ((t : ℝ) / 2) • TauCeti.Probability.uniformMeasure c d +
        ENNReal.ofReal ((t : ℝ) / 2) • gaussianReal 0 1 := by rfl

/-- When `a < b` and `c < d`, every `mFamily a b c d t` is a probability measure. -/
theorem isProbabilityMeasure_mFamily {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    (t : Set.Ioo (0 : ℝ) (1 / 2)) :
    IsProbabilityMeasure (mFamily a b c d t) := by
  let _ := TauCeti.Probability.isProbabilityMeasure_uniformMeasure hab
  let _ := TauCeti.Probability.isProbabilityMeasure_uniformMeasure hcd
  refine ⟨?_⟩
  rw [mFamily_def]
  simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    measure_univ, mul_one]
  have ht0 : 0 < (t : ℝ) := t.2.1
  have ht1 : (t : ℝ) < 1 / 2 := t.2.2
  rw [← ENNReal.ofReal_add (by linarith) (by linarith),
    ← ENNReal.ofReal_add (by linarith) (by linarith),
    show 1 - (t : ℝ) + (t : ℝ) / 2 + (t : ℝ) / 2 = 1 by ring, ENNReal.ofReal_one]

private lemma nullSingletonClass_uniformMeasure (a b : ℝ) :
    NullSingletonClass (TauCeti.Probability.uniformMeasure a b) :=
  ⟨fun x ↦ by
    rw [TauCeti.Probability.uniformMeasure_apply,
      measure_mono_null Set.inter_subset_left (measure_singleton x), mul_zero]⟩

/-- Every `mFamily a b c d t` is atomless (`NullSingletonClass`). -/
theorem nullSingletonClass_mFamily (a b c d : ℝ) (t : Set.Ioo (0 : ℝ) (1 / 2)) :
    NullSingletonClass (mFamily a b c d t) := by
  let _ := nullSingletonClass_uniformMeasure a b
  let _ := nullSingletonClass_uniformMeasure c d
  let _ := nullSingletonClass_gaussianReal_zero_one
  refine ⟨fun x ↦ ?_⟩
  rw [mFamily_def]
  simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    measure_singleton, mul_zero, add_zero]

/-- Every `mFamily a b c d t` assigns positive measure to every nonempty open set. -/
theorem isOpenPosMeasure_mFamily (a b c d : ℝ) (t : Set.Ioo (0 : ℝ) (1 / 2)) :
    Measure.IsOpenPosMeasure (mFamily a b c d t) := by
  refine ⟨fun U hUo hUne ↦ ?_⟩
  have hg := isOpenPosMeasure_gaussianReal_zero_one.open_pos U hUo hUne
  have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal ((t : ℝ) / 2) :=
    ENNReal.ofReal_pos.2 (div_pos t.2.1 zero_lt_two)
  have hle : ENNReal.ofReal ((t : ℝ) / 2) * gaussianReal 0 1 U ≤ mFamily a b c d t U := by
    rw [mFamily_def, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    exact le_add_self
  exact (lt_of_lt_of_le (ENNReal.mul_pos hpos.ne' hg) hle).ne'

private lemma uniformMeasure_Ioo_eq_one {a b : ℝ} (hab : a < b) :
    TauCeti.Probability.uniformMeasure a b (Set.Ioo a b) = 1 := by
  rw [TauCeti.Probability.uniformMeasure_apply,
    Set.inter_eq_left.2 Set.Ioo_subset_Ioc_self, Real.volume_Ioo]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 (sub_pos.2 hab)).ne' ENNReal.ofReal_ne_top

private lemma prod_uniformMeasure_disjoint {a b : ℝ} (hab : a < b)
    (E : Set (ℝ × ℝ)) (hdisj : (Set.Ioo a b ×ˢ Set.Ioo a b) ∩ E = ∅) :
    ((TauCeti.Probability.uniformMeasure a b).prod
      (TauCeti.Probability.uniformMeasure a b)) E = 0 := by
  let _ := TauCeti.Probability.isProbabilityMeasure_uniformMeasure hab
  have hc : ((TauCeti.Probability.uniformMeasure a b).prod
      (TauCeti.Probability.uniformMeasure a b)) (Set.Ioo a b ×ˢ Set.Ioo a b)ᶜ = 0 := by
    rw [measure_compl (isOpen_Ioo.prod isOpen_Ioo).measurableSet (measure_ne_top _ _),
      measure_univ, Measure.prod_prod, uniformMeasure_Ioo_eq_one hab, mul_one, tsub_self]
  exact measure_mono_null
    (show E ⊆ (Set.Ioo a b ×ˢ Set.Ioo a b)ᶜ from fun p hp hmem ↦
      Set.eq_empty_iff_forall_notMem.1 hdisj p ⟨hmem, hp⟩) hc

private lemma prod_uniformMeasure_subset {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    (E : Set (ℝ × ℝ)) (hsub : Set.Ioo a b ×ˢ Set.Ioo c d ⊆ E) :
    ((TauCeti.Probability.uniformMeasure a b).prod
      (TauCeti.Probability.uniformMeasure c d)) E = 1 := by
  let _ := TauCeti.Probability.isProbabilityMeasure_uniformMeasure hab
  let _ := TauCeti.Probability.isProbabilityMeasure_uniformMeasure hcd
  refine le_antisymm prob_le_one (le_trans ?_ (measure_mono hsub))
  rw [Measure.prod_prod, uniformMeasure_Ioo_eq_one hab, uniformMeasure_Ioo_eq_one hcd, mul_one]

private lemma prod_swap_eq_of_symm {μ₁ μ₂ : Measure ℝ} [SFinite μ₁] [SFinite μ₂]
    {E : Set (ℝ × ℝ)} (hEm : MeasurableSet E)
    (hEs : ∀ ⦃x y : ℝ⦄, (x, y) ∈ E → (y, x) ∈ E) :
    (μ₁.prod μ₂) E = (μ₂.prod μ₁) E := by
  have hpre : Prod.swap ⁻¹' E = E := by ext ⟨x, y⟩; exact ⟨fun h ↦ hEs h, fun h ↦ hEs h⟩
  rw [← Measure.prod_swap (μ := μ₁) (ν := μ₂), Measure.map_apply measurable_swap hEm, hpre]

private lemma vertexMeasure_adj_zero_one_eq {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    {m : Measure X} [IsProbabilityMeasure m] [NullSingletonClass m] (M : MeasurableGraph X m) :
    M.vertexMeasure {G : SimpleGraph ℕ | G.Adj 0 1} = (m.prod m) M.edgeSet := by
  have hadjm : MeasurableSet {G : SimpleGraph ℕ | G.Adj 0 1} :=
    measurableSet_setOfPred.mpr ((SimpleGraph.measurable_iff_adj.mp measurable_id) 0 1)
  have hpre : vertexMap M.edgeSet ⁻¹' {G : SimpleGraph ℕ | G.Adj 0 1} =
      (fun x : ℕ → X ↦ (x 0, x 1)) ⁻¹' M.edgeSet := by
    ext x; simp [vertexMap_adj M.symm]
  rw [MeasurableGraph.vertexMeasure_eq_map_infinitePi,
    Measure.map_apply (measurable_vertexMap M.measurable_edgeSet) hadjm, hpre,
    ← Measure.map_apply ((measurable_pi_apply 0).prodMk (measurable_pi_apply 1))
      M.measurable_edgeSet,
    show (Measure.infinitePi fun _ : ℕ ↦ m).map (fun x : ℕ → X ↦ (x 0, x 1)) = m.prod m from by
      simpa using Measure.infinitePi_map_eval_prod (P := fun _ : ℕ ↦ m) (by decide : (0 : ℕ) ≠ 1)]

private def mFamilyVertexMeasure (T : TopologicalGraph ℝ) {a b c d : ℝ} (hab : a < b)
    (hcd : c < d) (t : Set.Ioo (0 : ℝ) (1 / 2)) : Measure (SimpleGraph ℕ) :=
  let _ := isProbabilityMeasure_mFamily hab hcd t
  let _ := nullSingletonClass_mFamily a b c d t
  let _ := isOpenPosMeasure_mFamily a b c d t
  (T.toMeasurableGraph (mFamily a b c d t)).vertexMeasure

private lemma strictMono_mFamilyVertexMeasure (T : TopologicalGraph ℝ)
    {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    (h12 : Set.Ioo a b ×ˢ Set.Ioo c d ⊆ T.edgeSet)
    (h11 : (Set.Ioo a b ×ˢ Set.Ioo a b) ∩ T.edgeSet = ∅)
    (h22 : (Set.Ioo c d ×ˢ Set.Ioo c d) ∩ T.edgeSet = ∅) :
    StrictMono fun t : Set.Ioo (0 : ℝ) (1 / 2) ↦
      (mFamilyVertexMeasure T hab hcd t {G : SimpleGraph ℕ | G.Adj 0 1}).toReal := by
  let μ₁ := TauCeti.Probability.uniformMeasure a b
  let μ₂ := TauCeti.Probability.uniformMeasure c d
  let γ : Measure ℝ := gaussianReal 0 1
  let _ := TauCeti.Probability.isProbabilityMeasure_uniformMeasure hab
  let _ := TauCeti.Probability.isProbabilityMeasure_uniformMeasure hcd
  have hEm : MeasurableSet T.edgeSet := T.isClosed_edgeSet.measurableSet
  have h11_m : (μ₁.prod μ₁) T.edgeSet = 0 := prod_uniformMeasure_disjoint hab _ h11
  have h22_m : (μ₂.prod μ₂) T.edgeSet = 0 := prod_uniformMeasure_disjoint hcd _ h22
  have h12_m : (μ₁.prod μ₂) T.edgeSet = 1 := prod_uniformMeasure_subset hab hcd _ h12
  have h21_m : (μ₂.prod μ₁) T.edgeSet = 1 := by rw [prod_swap_eq_of_symm hEm T.symm, h12_m]
  have hg1_m : (γ.prod μ₁) T.edgeSet = (μ₁.prod γ) T.edgeSet := prod_swap_eq_of_symm hEm T.symm
  have hg2_m : (γ.prod μ₂) T.edgeSet = (μ₂.prod γ) T.edgeSet := prod_swap_eq_of_symm hEm T.symm
  let p₁ : ℝ := ((μ₁.prod γ) T.edgeSet).toReal
  let p₂ : ℝ := ((μ₂.prod γ) T.edgeSet).toReal
  let p₃ : ℝ := ((γ.prod γ) T.edgeSet).toReal
  have hval (t : Set.Ioo (0 : ℝ) (1 / 2)) :
      (mFamilyVertexMeasure T hab hcd t {G : SimpleGraph ℕ | G.Adj 0 1}).toReal =
        (t : ℝ) * (1 - (t : ℝ)) * (1 + p₁) + (t : ℝ) ^ 2 * (p₂ / 2 + p₃ / 4) := by
    let _ := isProbabilityMeasure_mFamily hab hcd t
    let _ := nullSingletonClass_mFamily a b c d t
    let _ := isOpenPosMeasure_mFamily a b c d t
    dsimp only [mFamilyVertexMeasure]
    rw [vertexMeasure_adj_zero_one_eq, TopologicalGraph.toMeasurableGraph_edgeSet, mFamily_def]
    let c₁ : ℝ≥0∞ := ENNReal.ofReal (1 - (t : ℝ))
    let c₂ : ℝ≥0∞ := ENNReal.ofReal ((t : ℝ) / 2)
    have _ : IsFiniteMeasure (c₁ • μ₁) := ⟨by simp [c₁]⟩
    have _ : IsFiniteMeasure (c₂ • μ₂) := ⟨by simp [c₂]⟩
    have _ : IsFiniteMeasure (c₂ • γ) := ⟨by simp [c₂]⟩
    change ((c₁ • μ₁ + c₂ • μ₂ + c₂ • γ).prod
      (c₁ • μ₁ + c₂ • μ₂ + c₂ • γ) T.edgeSet).toReal = _
    rw [Measure.add_prod, Measure.add_prod, Measure.prod_add, Measure.prod_add,
      Measure.prod_add, Measure.prod_add, Measure.prod_add, Measure.prod_add]
    simp only [Measure.prod_smul_left, Measure.prod_smul_right, FunLike.coe_add, Pi.add_apply,
      FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, h11_m, h22_m, h12_m, h21_m, hg1_m, hg2_m,
      mul_zero, mul_one, zero_add, add_zero]
    have hc₁ : c₁ ≠ ⊤ := ENNReal.ofReal_ne_top
    have hc₂ : c₂ ≠ ⊤ := ENNReal.ofReal_ne_top
    have hfin₁ : (μ₁.prod γ) T.edgeSet ≠ ⊤ := measure_ne_top _ _
    have hfin₂ : (μ₂.prod γ) T.edgeSet ≠ ⊤ := measure_ne_top _ _
    have hfin₃ : (γ.prod γ) T.edgeSet ≠ ⊤ := measure_ne_top _ _
    repeat (first | rw [ENNReal.toReal_add (by finiteness) (by finiteness)] |
      rw [ENNReal.toReal_mul])
    have hcr1 : c₁.toReal = 1 - (t : ℝ) := ENNReal.toReal_ofReal (by linarith [t.2.2])
    have hcr2 : c₂.toReal = (t : ℝ) / 2 := ENNReal.toReal_ofReal (by linarith [t.2.1])
    dsimp only [p₁, p₂, p₃]; rw [hcr1, hcr2]; ring
  intro t₁ t₂ hlt; dsimp only; rw [hval t₁, hval t₂]
  have ht₁0 : 0 < (t₁ : ℝ) := t₁.2.1; have ht₁1 : (t₁ : ℝ) < 1 / 2 := t₁.2.2
  have ht₂0 : 0 < (t₂ : ℝ) := t₂.2.1; have ht₂1 : (t₂ : ℝ) < 1 / 2 := t₂.2.2
  have h12_lt : (t₁ : ℝ) < (t₂ : ℝ) := hlt
  have hquad : (t₁ : ℝ) * (1 - (t₁ : ℝ)) < (t₂ : ℝ) * (1 - (t₂ : ℝ)) := by nlinarith
  have hsq : (t₁ : ℝ) ^ 2 < (t₂ : ℝ) ^ 2 := by nlinarith
  have hp₁ : 0 ≤ p₁ := ENNReal.toReal_nonneg; have hp₂ : 0 ≤ p₂ := ENNReal.toReal_nonneg
  have hp₃ : 0 ≤ p₃ := ENNReal.toReal_nonneg
  nlinarith

/-- For a topological graph `T` on `ℝ` satisfying the open-rectangle separation hypothesis
`h12`, `h11`, `h22`, the edge probability
`t ↦ ((T.toMeasurableGraph (mFamily a b c d t)).vertexMeasure {G | G.Adj 0 1}).toReal` is
strictly increasing on `(0, 1 / 2)`. -/
theorem strictMono_vertexMeasure_adj_mFamily (T : TopologicalGraph ℝ)
    {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    (h12 : Set.Ioo a b ×ˢ Set.Ioo c d ⊆ T.edgeSet)
    (h11 : (Set.Ioo a b ×ˢ Set.Ioo a b) ∩ T.edgeSet = ∅)
    (h22 : (Set.Ioo c d ×ˢ Set.Ioo c d) ∩ T.edgeSet = ∅) :
    StrictMono (fun t : Set.Ioo (0 : ℝ) (1 / 2) ↦
      (@MeasurableGraph.vertexMeasure ℝ _ _ (mFamily a b c d t)
        (isProbabilityMeasure_mFamily hab hcd t) (nullSingletonClass_mFamily a b c d t)
        (@TopologicalGraph.toMeasurableGraph ℝ _ _ T _ _ (mFamily a b c d t)
          (isProbabilityMeasure_mFamily hab hcd t) (nullSingletonClass_mFamily a b c d t)
          (isOpenPosMeasure_mFamily a b c d t))
        {G : SimpleGraph ℕ | G.Adj 0 1}).toReal) :=
  strictMono_mFamilyVertexMeasure T hab hcd h12 h11 h22

private lemma uncountable_Ioo_zero_half : Uncountable (Set.Ioo (0 : ℝ) (1 / 2)) :=
  Cardinal.aleph0_lt_mk_iff.1
    ((Cardinal.mk_Ioo_real (by norm_num : (0 : ℝ) < 1 / 2)).symm ▸ Cardinal.aleph0_lt_continuum)

/-- **Existence of uncountably many mutually singular ergodic measures on universal countable
graphs (§4.1, `main.tex:157-164, 854-858`).** Varying the measure `m` on `shiftUniversalGraph`
yields an uncountable family of pairwise mutually singular permutation-ergodic probability
measures concentrated on countably universal graphs. -/
theorem exists_uncountably_many_ergodic_universal_measures :
    Uncountable (Set.Ioo (0 : ℝ) (1 / 2)) ∧
      ∃ μ : Set.Ioo (0 : ℝ) (1 / 2) → Measure (SimpleGraph ℕ),
        (∀ t, IsPermErgodic (μ t) ∧ μ t {G : SimpleGraph ℕ | G.IsCountablyUniversal} = 1) ∧
        ∀ t₁ t₂, t₁ ≠ t₂ → μ t₁ ⟂ₘ μ t₂ := by
  have hab : (0 : ℝ) < 1 / 2 := by norm_num
  have hcd : (5 / 2 : ℝ) < 11 / 4 := by norm_num
  let μ := mFamilyVertexMeasure shiftUniversalGraph hab hcd
  have hcor (t : Set.Ioo (0 : ℝ) (1 / 2)) :
      IsPermErgodic (μ t) ∧ μ t {G : SimpleGraph ℕ | G.IsCountablyUniversal} = 1 := by
    let _ := isProbabilityMeasure_mFamily hab hcd t
    let _ := nullSingletonClass_mFamily 0 (1 / 2) (5 / 2) (11 / 4) t
    let _ := isOpenPosMeasure_mFamily 0 (1 / 2) (5 / 2) (11 / 4) t
    have hc := corollary1_universal (mFamily 0 (1 / 2) (5 / 2) (11 / 4) t)
      shiftUniversalGraph_isTopologicallyUniversal
    exact ⟨hc.2.1, hc.2.2⟩
  have hmono := strictMono_mFamilyVertexMeasure shiftUniversalGraph hab hcd
    shiftUniversalGraph_rect.1 shiftUniversalGraph_rect.2.1 shiftUniversalGraph_rect.2.2
  exact ⟨uncountable_Ioo_zero_half, μ, hcor, fun t₁ t₂ hne ↦ mutuallySingular_of_isPermErgodic_ne
    (hcor t₁).1 (hcor t₂).1 fun heq ↦ hne (hmono.injective (by simp only [μ, heq]))⟩

/-- **Existence of uncountably many mutually singular ergodic measures on `K_s`-free universal
countable graphs (`s ≥ 3`, §4.1, `main.tex:157-164, 854-858`).** Varying the measure `m` on
`cliqueFreeTopGraph s hs` yields an uncountable family of pairwise mutually singular
permutation-ergodic probability measures concentrated on countably `s`-clique-free universal
graphs. -/
theorem exists_uncountably_many_ergodic_cliqueFree_measures (s : ℕ) (hs : 3 ≤ s) :
    Uncountable (Set.Ioo (0 : ℝ) (1 / 2)) ∧
      ∃ μ : Set.Ioo (0 : ℝ) (1 / 2) → Measure (SimpleGraph ℕ),
        (∀ t, IsPermErgodic (μ t) ∧
          μ t {G : SimpleGraph ℕ | G.IsCountablyUniversalCliqueFree s} = 1) ∧
        ∀ t₁ t₂, t₁ ≠ t₂ → μ t₁ ⟂ₘ μ t₂ := by
  have hab : (5 / 4 : ℝ) < 7 / 4 := by norm_num
  have hcd : (13 / 4 : ℝ) < 15 / 4 := by norm_num
  let μ := mFamilyVertexMeasure (cliqueFreeTopGraph s hs) hab hcd
  have hcor (t : Set.Ioo (0 : ℝ) (1 / 2)) :
      IsPermErgodic (μ t) ∧
        μ t {G : SimpleGraph ℕ | G.IsCountablyUniversalCliqueFree s} = 1 := by
    let _ := isProbabilityMeasure_mFamily hab hcd t
    let _ := nullSingletonClass_mFamily (5 / 4) (7 / 4) (13 / 4) (15 / 4) t
    let _ := isOpenPosMeasure_mFamily (5 / 4) (7 / 4) (13 / 4) (15 / 4) t
    have hc := corollary1_clique_free hs (mFamily (5 / 4) (7 / 4) (13 / 4) (15 / 4) t)
      (cliqueFreeTopGraph_isTopologicallyCliqueFreeUniversal s hs)
    exact ⟨hc.2.1, hc.2.2⟩
  have hrect := cliqueFreeTopGraph_rect s hs
  have hmono := strictMono_mFamilyVertexMeasure (cliqueFreeTopGraph s hs) hab hcd
    hrect.1 hrect.2.1 hrect.2.2
  exact ⟨uncountable_Ioo_zero_half, μ, hcor, fun t₁ t₂ hne ↦ mutuallySingular_of_isPermErgodic_ne
    (hcor t₁).1 (hcor t₂).1 fun heq ↦ hne (hmono.injective (by simp only [μ, heq]))⟩

end UncountablyManyMeasures

end Papers.arxiv_0804_3386

end
end
