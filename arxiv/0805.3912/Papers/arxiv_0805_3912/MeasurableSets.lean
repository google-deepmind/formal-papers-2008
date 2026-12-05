module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giacomo Aletti, Enea G. Bongiorno, Vincenzo
   Capasso, "A set-valued framework for birth-and-growth process", arXiv:0805.3912 (v1),
   https://arxiv.org/abs/0805.3912, DOI: https://doi.org/10.1051/ps/2010009. Original paper
   copyright (c) 2008 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.Hyperspace.NonemptyCloseds
public import PaperLib.Geometry.Convex.MinkowskiSubtraction
public import PaperLib.MeasureTheory.Constructions.MeasurableSelection
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite

import TauCeti.MeasureTheory.Constructions.Polish.Analytic
import TauCeti.MeasureTheory.MeasurableSpace.Analytic
import TauCeti.MeasureTheory.MeasurableSpace.CountablyGenerated

/-!
# Effros Measurability, Castaing Representation, and RaCS Operations

Measurability theory of set-valued maps and random closed sets (RaCS) underlying Aletti,
Bongiorno, and Capasso (`arXiv:0805.3912v1`), stated on the canonical `SetValuedMap.dom` and
`MeasureTheory.IsEffrosMeasurable` predicates from
`PaperLib.MeasureTheory.Constructions.MeasurableSelection` and proved under standard Lean
axioms.

## Main declarations

- **Effros weak measurability & $\sigma$-algebras**: `IsWeaklyMeasurable`,
  `IsWeaklyMeasurableCloseds`, `effrosMeasurableSpace`, `effrosClosedsMeasurableSpace`,
  `isWeaklyMeasurable_iff_measurable_effros`, `isWeaklyMeasurableCloseds_iff_measurable_effros`.
- **Himmelberg characterization**: `isEffrosMeasurable_imp_measurable_dom`,
  `isEffrosMeasurable_imp_measurable_infDist`,
  `isEffrosMeasurable_imp_measurable_infDist_dom`,
  `isEffrosMeasurable_of_measurable_infDist`, `isEffrosMeasurable_iff_dom_and_infDist`,
  `isWeaklyMeasurable_iff_forall_infDist`, `IsWeaklyMeasurable.of_tendsto_hausdorffEDist`.
- **Castaing, Carathéodory & projection**: `exists_castaing_of_isWeaklyMeasurable`,
  `measurable_uncurry_of_continuous`, `measurableSet_fst_image_of_isComplete`,
  `isEffrosMeasurable_measurableSet_graph`, `isEffrosMeasurable_iff_measurableSet_graph`,
  `isWeaklyMeasurable_iff_measurableSet_graph`.
- **RaCS closure operations**: `isWeaklyMeasurable_closure_add`, `isWeaklyMeasurable_smul_closure`,
  `isWeaklyMeasurable_closure_iUnion`, `isEffrosMeasurable_compl_interior`,
  `isEffrosMeasurable_inter`, `isEffrosMeasurable_minkowskiSub`, and `Set`/`Closeds` forms.
-/

@[expose] public section

namespace Papers.arxiv_0805_3912

open Filter MeasureTheory Metric Set Topology TopologicalSpace
open scoped ENNReal Pointwise

/-! ### Effros weak measurability and Effros $\sigma$-algebra -/

section EffrosMeasurability

/-- Effros weak measurability for maps valued in nonempty closed subsets `NonemptyCloseds E`. -/
def IsWeaklyMeasurable {Ω E : Type*} [MeasurableSpace Ω] [TopologicalSpace E]
    (X : Ω → NonemptyCloseds E) : Prop :=
  IsEffrosMeasurable (fun ω ↦ (X ω : Set E))

/-- Definitional unfolding of `IsWeaklyMeasurable`. -/
theorem isWeaklyMeasurable_def {Ω E : Type*} [MeasurableSpace Ω] [TopologicalSpace E]
    (X : Ω → NonemptyCloseds E) :
    IsWeaklyMeasurable X ↔ IsEffrosMeasurable (fun ω ↦ (X ω : Set E)) := Iff.rfl

@[simp, grind =]
theorem isWeaklyMeasurable_iff {Ω E : Type*} [MeasurableSpace Ω] [TopologicalSpace E]
    (X : Ω → NonemptyCloseds E) :
    IsWeaklyMeasurable X ↔
      ∀ U : Set E, IsOpen U → MeasurableSet {ω | ((X ω : Set E) ∩ U).Nonempty} := Iff.rfl

/-- Effros weak measurability for maps valued in closed subsets `Closeds E`. -/
def IsWeaklyMeasurableCloseds {Ω E : Type*} [MeasurableSpace Ω] [TopologicalSpace E]
    (X : Ω → Closeds E) : Prop :=
  IsEffrosMeasurable (fun ω ↦ (X ω : Set E))

/-- Definitional unfolding of `IsWeaklyMeasurableCloseds`. -/
theorem isWeaklyMeasurableCloseds_def {Ω E : Type*} [MeasurableSpace Ω] [TopologicalSpace E]
    (X : Ω → Closeds E) :
    IsWeaklyMeasurableCloseds X ↔ IsEffrosMeasurable (fun ω ↦ (X ω : Set E)) := Iff.rfl

@[simp, grind =]
theorem isWeaklyMeasurableCloseds_iff {Ω E : Type*} [MeasurableSpace Ω] [TopologicalSpace E]
    (X : Ω → Closeds E) :
    IsWeaklyMeasurableCloseds X ↔
      ∀ U : Set E, IsOpen U → MeasurableSet {ω | ((X ω : Set E) ∩ U).Nonempty} := Iff.rfl

/-- Effros measurability of set-valued maps is invariant under pointwise set equality. -/
theorem isEffrosMeasurable_congr {Ω E : Type*} [MeasurableSpace Ω] [TopologicalSpace E]
    {X Y : Ω → Set E} (hX : IsEffrosMeasurable X) (hXY : ∀ ω, X ω = Y ω) :
    IsEffrosMeasurable Y := fun U hU ↦ by
  simpa only [show SetValuedMap.preimage Y U = SetValuedMap.preimage X U by
    ext ω; simp [SetValuedMap.preimage_def, hXY ω]] using hX U hU

/-- Weak measurability on `NonemptyCloseds E` is invariant under pointwise carrier equality. -/
theorem IsWeaklyMeasurable.congr {Ω E : Type*} [MeasurableSpace Ω] [TopologicalSpace E]
    {X Y : Ω → NonemptyCloseds E} (hX : IsWeaklyMeasurable X)
    (hXY : ∀ ω, (X ω : Set E) = (Y ω : Set E)) : IsWeaklyMeasurable Y :=
  isEffrosMeasurable_congr hX hXY

/-- The Effros $\sigma$-algebra on `NonemptyCloseds E`, generated by `NonemptyCloseds.lower U`. -/
@[instance_reducible]
def effrosMeasurableSpace (E : Type*) [TopologicalSpace E] :
    MeasurableSpace (NonemptyCloseds E) :=
  MeasurableSpace.generateFrom {S | ∃ U : Set E, IsOpen U ∧ S = NonemptyCloseds.lower U}

/-- Definitional unfolding of `effrosMeasurableSpace`. -/
theorem effrosMeasurableSpace_def (E : Type*) [TopologicalSpace E] :
    effrosMeasurableSpace E =
      MeasurableSpace.generateFrom {S | ∃ U : Set E, IsOpen U ∧ S = NonemptyCloseds.lower U} :=
  rfl

/-- Weak measurability into `NonemptyCloseds E` equals measurability for `effrosMeasurableSpace`. -/
theorem isWeaklyMeasurable_iff_measurable_effros {Ω E : Type*} [mΩ : MeasurableSpace Ω]
    [TopologicalSpace E] (X : Ω → NonemptyCloseds E) :
    IsWeaklyMeasurable X ↔ @Measurable Ω (NonemptyCloseds E) mΩ (effrosMeasurableSpace E) X :=
  ⟨fun hX ↦ measurable_generateFrom fun _ ⟨U, hU, hS⟩ ↦ hS ▸ hX U hU,
    fun hX U hU ↦ hX (MeasurableSpace.measurableSet_generateFrom ⟨U, hU, rfl⟩)⟩

/-- The Effros $\sigma$-algebra on `Closeds E`, generated by open hitting sets. -/
@[instance_reducible]
def effrosClosedsMeasurableSpace (E : Type*) [TopologicalSpace E] : MeasurableSpace (Closeds E) :=
  MeasurableSpace.generateFrom
    {S | ∃ U : Set E, IsOpen U ∧ S = {A : Closeds E | ((A : Set E) ∩ U).Nonempty}}

/-- Definitional unfolding of `effrosClosedsMeasurableSpace`. -/
theorem effrosClosedsMeasurableSpace_def (E : Type*) [TopologicalSpace E] :
    effrosClosedsMeasurableSpace E =
      MeasurableSpace.generateFrom
        {S | ∃ U : Set E, IsOpen U ∧ S = {A : Closeds E | ((A : Set E) ∩ U).Nonempty}} :=
  rfl

/-- Weak measurability into `Closeds E` equals measurability for `effrosClosedsMeasurableSpace`.
-/
theorem isWeaklyMeasurableCloseds_iff_measurable_effros {Ω E : Type*} [mΩ : MeasurableSpace Ω]
    [TopologicalSpace E] (X : Ω → Closeds E) :
    IsWeaklyMeasurableCloseds X ↔
      @Measurable Ω (Closeds E) mΩ (effrosClosedsMeasurableSpace E) X :=
  ⟨fun hX ↦ measurable_generateFrom fun _ ⟨U, hU, hS⟩ ↦ hS ▸ hX U hU,
    fun hX U hU ↦ hX (MeasurableSpace.measurableSet_generateFrom ⟨U, hU, rfl⟩)⟩

end EffrosMeasurability

/-! ### Himmelberg characterization and Hausdorff limits -/

section HimmelbergCharacterization

/-- Effros measurability of $X$ implies measurability of its effective domain
`SetValuedMap.dom X`. -/
theorem isEffrosMeasurable_imp_measurable_dom {Ω E : Type*} [MeasurableSpace Ω]
    [TopologicalSpace E] {X : Ω → Set E} (hX : IsEffrosMeasurable X) :
    MeasurableSet (SetValuedMap.dom X) := by
  rw [show SetValuedMap.dom X = SetValuedMap.preimage X Set.univ by
    ext ω; simp [SetValuedMap.preimage_def]]
  exact hX Set.univ isOpen_univ

/-- Effros measurability of $X$ into a pseudometric space implies measurability of
$\omega \mapsto d(x, X(\omega))$ on $\Omega$ for every $x \in E$. -/
theorem isEffrosMeasurable_imp_measurable_infDist {Ω E : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace E] {X : Ω → Set E} (hX : IsEffrosMeasurable X) (x : E) :
    Measurable (fun ω ↦ Metric.infDist x (X ω)) := by
  have hdom := isEffrosMeasurable_imp_measurable_dom hX
  refine measurable_of_Iio fun r ↦ ?_
  rcases le_or_gt r 0 with hr | hr
  · have hEmpty : (fun ω ↦ Metric.infDist x (X ω)) ⁻¹' Set.Iio r = ∅ := by
      ext ω; simp [not_lt.mpr (hr.trans Metric.infDist_nonneg)]
    exact hEmpty ▸ MeasurableSet.empty
  · have hEq : (fun ω ↦ Metric.infDist x (X ω)) ⁻¹' Set.Iio r =
        (SetValuedMap.dom X)ᶜ ∪ SetValuedMap.preimage X (Metric.ball x r) := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_union, Set.mem_compl_iff,
        SetValuedMap.mem_dom_iff, SetValuedMap.mem_preimage_iff]
      by_cases hne : (X ω).Nonempty
      · simp only [hne, not_true_eq_false, false_or, Metric.infDist_lt_iff hne]
        exact exists_congr fun y ↦ and_congr_right fun _ ↦ by rw [Metric.mem_ball, dist_comm]
      · simp [Set.not_nonempty_iff_eq_empty.mp hne, hr]
    exact hEq ▸ hdom.compl.union (hX (Metric.ball x r) Metric.isOpen_ball)

/-- Effros measurability of $X$ into a pseudometric space implies measurability of
$\omega \mapsto d(x, X(\omega))$ restricted to `SetValuedMap.dom X` for every $x \in E$. -/
theorem isEffrosMeasurable_imp_measurable_infDist_dom {Ω E : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace E] {X : Ω → Set E} (hX : IsEffrosMeasurable X) (x : E) :
    Measurable (fun ω : SetValuedMap.dom X ↦ Metric.infDist x (X ω.1)) :=
  (isEffrosMeasurable_imp_measurable_infDist hX x).comp measurable_subtype_coe

/-- Himmelberg sufficiency criterion: in a separable pseudometric space, measurability of
`SetValuedMap.dom X` and $\omega \mapsto d(x, X(\omega))$ on `SetValuedMap.dom X` implies Effros
measurability. -/
theorem isEffrosMeasurable_of_measurable_infDist {Ω E : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace E] [TopologicalSpace.SeparableSpace E] {X : Ω → Set E}
    (hdom : MeasurableSet (SetValuedMap.dom X))
    (hdist : ∀ x : E, Measurable (fun ω : SetValuedMap.dom X ↦ Metric.infDist x (X ω.1))) :
    IsEffrosMeasurable X := by
  intro U hU
  rcases isEmpty_or_nonempty E with _ | _
  · rw [show SetValuedMap.preimage X U = ∅ by
      ext ω; simp [SetValuedMap.preimage_def, Set.eq_empty_of_isEmpty (X ω)]]
    exact MeasurableSet.empty
  · obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq E
    let I : Set (ℕ × ℚ) := {p | 0 < p.2 ∧ Metric.ball (d p.1) (p.2 : ℝ) ⊆ U}
    have hU_eq : U = ⋃ p ∈ I, Metric.ball (d p.1) (p.2 : ℝ) := by
      refine Set.Subset.antisymm (fun y hy ↦ ?_) (Set.iUnion₂_subset fun _ hp ↦ hp.2)
      obtain ⟨r, hr0, hr⟩ := Metric.isOpen_iff.mp hU y hy
      obtain ⟨q, hq0, hqr⟩ := exists_rat_btwn (half_pos hr0)
      have hq_pos : (0 : ℝ) < (q : ℝ) := hq0
      obtain ⟨n, hn⟩ := hd.exists_dist_lt y hq_pos
      refine Set.mem_iUnion₂.mpr ⟨(n, q), ⟨Rat.cast_pos.mp hq_pos, fun z hz ↦ hr ?_⟩,
        Metric.mem_ball.mpr (by simpa [dist_comm] using hn)⟩
      rw [Metric.mem_ball] at hz ⊢
      calc dist z y ≤ dist z (d n) + dist (d n) y := dist_triangle _ _ _
        _ < (q : ℝ) + (q : ℝ) := add_lt_add hz (by rw [dist_comm]; exact hn)
        _ < r / 2 + r / 2 := add_lt_add hqr hqr
        _ = r := add_halves r
    have hHit_eq : SetValuedMap.preimage X U =
        Subtype.val '' (⋃ p ∈ I,
          {ω : SetValuedMap.dom X | Metric.infDist (d p.1) (X ω.1) < (p.2 : ℝ)}) := by
      ext ω
      simp only [SetValuedMap.mem_preimage_iff, Set.mem_image, Set.mem_iUnion, exists_prop,
        Subtype.exists, SetValuedMap.mem_dom_iff]
      constructor
      · rintro ⟨y, hyX, hyU⟩
        obtain ⟨p, hpI, hyB⟩ := Set.mem_iUnion₂.mp (hU_eq ▸ hyU)
        exact ⟨ω, ⟨y, hyX⟩, ⟨p, hpI, (Metric.infDist_lt_iff ⟨y, hyX⟩).mpr
          ⟨y, hyX, by simpa [dist_comm] using Metric.mem_ball.mp hyB⟩⟩, rfl⟩
      · rintro ⟨_, hω', ⟨p, hpI, hinf⟩, rfl⟩
        obtain ⟨y, hyX, hyB⟩ := (Metric.infDist_lt_iff hω').mp hinf
        exact ⟨y, hyX, hU_eq ▸ Set.mem_iUnion₂.mpr
          ⟨p, hpI, Metric.mem_ball.mpr (by simpa [dist_comm] using hyB)⟩⟩
    rw [hHit_eq]
    exact (MeasurableEmbedding.subtype_coe hdom).measurableSet_image.mpr
      (MeasurableSet.biUnion (Set.to_countable I) fun p _ ↦ hdist (d p.1) measurableSet_Iio)

/-- Variant of `isEffrosMeasurable_of_measurable_infDist` using global measurability on
$\Omega$. -/
theorem isEffrosMeasurable_of_measurable_infDist' {Ω E : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace E] [TopologicalSpace.SeparableSpace E] {X : Ω → Set E}
    (hdom : MeasurableSet (SetValuedMap.dom X))
    (hdist : ∀ x : E, Measurable (fun ω ↦ Metric.infDist x (X ω))) :
    IsEffrosMeasurable X :=
  isEffrosMeasurable_of_measurable_infDist hdom fun x ↦
    (hdist x).comp measurable_subtype_coe

/-- Himmelberg's characterization of Effros measurability for set-valued maps into a separable
pseudometric space. -/
theorem isEffrosMeasurable_iff_dom_and_infDist {Ω E : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace E] [TopologicalSpace.SeparableSpace E] (X : Ω → Set E) :
    IsEffrosMeasurable X ↔
      MeasurableSet (SetValuedMap.dom X) ∧
        ∀ x : E, Measurable (fun ω : SetValuedMap.dom X ↦ Metric.infDist x (X ω.1)) :=
  ⟨fun hX ↦ ⟨isEffrosMeasurable_imp_measurable_dom hX,
      isEffrosMeasurable_imp_measurable_infDist_dom hX⟩,
    fun ⟨hdom, hdist⟩ ↦ isEffrosMeasurable_of_measurable_infDist hdom hdist⟩

/-- Global-function variant of Himmelberg's characterization. -/
theorem isEffrosMeasurable_iff_dom_and_infDist' {Ω E : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace E] [TopologicalSpace.SeparableSpace E] (X : Ω → Set E) :
    IsEffrosMeasurable X ↔
      MeasurableSet (SetValuedMap.dom X) ∧ ∀ x : E, Measurable (fun ω ↦ Metric.infDist x (X ω)) :=
  ⟨fun hX ↦ ⟨isEffrosMeasurable_imp_measurable_dom hX,
      isEffrosMeasurable_imp_measurable_infDist hX⟩,
    fun ⟨hdom, hdist⟩ ↦ isEffrosMeasurable_of_measurable_infDist' hdom hdist⟩

/-- Himmelberg's characterization for nonempty closed-valued maps into a separable pseudometric
space. -/
theorem isWeaklyMeasurable_iff_forall_infDist {Ω E : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace E] [TopologicalSpace.SeparableSpace E] (X : Ω → NonemptyCloseds E) :
    IsWeaklyMeasurable X ↔ ∀ x : E, Measurable (fun ω ↦ Metric.infDist x (X ω : Set E)) := by
  rw [isWeaklyMeasurable_def, isEffrosMeasurable_iff_dom_and_infDist',
    SetValuedMap.dom_eq_univ_of_nonempty fun ω ↦ (X ω).nonempty]
  simp [MeasurableSet.univ]

/-- Pointwise limits in extended Hausdorff distance of weakly measurable `NonemptyCloseds E`-valued
maps into a separable pseudometric space remain weakly measurable. -/
theorem IsWeaklyMeasurable.of_tendsto_hausdorffEDist {Ω E : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace E] [TopologicalSpace.SeparableSpace E]
    {Xₙ : ℕ → Ω → NonemptyCloseds E} {X : Ω → NonemptyCloseds E}
    (hXₙ : ∀ n, IsWeaklyMeasurable (Xₙ n))
    (htend : ∀ ω, Filter.Tendsto
      (fun n ↦ Metric.hausdorffEDist (Xₙ n ω : Set E) (X ω : Set E)) Filter.atTop (𝓝 0)) :
    IsWeaklyMeasurable X := by
  rw [isWeaklyMeasurable_iff_forall_infDist]
  refine fun x ↦ measurable_of_tendsto_metrizable
    (fun n ↦ (isWeaklyMeasurable_iff_forall_infDist (Xₙ n)).mp (hXₙ n) x)
    (tendsto_pi_nhds.mpr fun ω ↦ ?_)
  have hdist0 : Filter.Tendsto
      (fun n ↦ Metric.hausdorffDist (Xₙ n ω : Set E) (X ω : Set E)) Filter.atTop (𝓝 0) :=
    ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (htend ω)).trans (by simp)
  have hev : ∀ᶠ n in Filter.atTop,
      dist (Metric.infDist x (Xₙ n ω : Set E)) (Metric.infDist x (X ω : Set E)) ≤
        Metric.hausdorffDist (Xₙ n ω : Set E) (X ω : Set E) := by
    filter_upwards [(htend ω).eventually (eventually_lt_nhds ENNReal.zero_lt_top)] with n hn
    have h1 : Metric.infDist x (X ω : Set E) ≤
        Metric.infDist x (Xₙ n ω : Set E) + Metric.hausdorffDist (Xₙ n ω : Set E) (X ω : Set E) :=
      Metric.infDist_le_infDist_add_hausdorffDist hn.ne
    have h2 : Metric.infDist x (Xₙ n ω : Set E) ≤
        Metric.infDist x (X ω : Set E) + Metric.hausdorffDist (X ω : Set E) (Xₙ n ω : Set E) :=
      Metric.infDist_le_infDist_add_hausdorffDist
        (by simpa only [Metric.hausdorffEDist_comm] using hn.ne)
    rw [Metric.hausdorffDist_comm (s := (X ω : Set E))] at h2
    rw [Real.dist_eq, abs_le]
    exact ⟨by linarith, by linarith⟩
  rw [tendsto_iff_dist_tendsto_zero]
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg) hev hdist0

end HimmelbergCharacterization

/-! ### Castaing representation -/

section CastaingRepresentation

/-- **Castaing representation theorem**: every weakly measurable map $X : \Omega \to
\mathrm{CL}(E)$ into a Polish space admits a sequence of measurable selectors
$g_n : \Omega \to E$ whose values at each $\omega$ are dense in $X(\omega)$, derived directly
from `MeasureTheory.exists_castaing_seq`. -/
theorem exists_castaing_of_isWeaklyMeasurable {Ω E : Type*} [MeasurableSpace Ω]
    [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
    {X : Ω → NonemptyCloseds E} (hX : IsWeaklyMeasurable X) :
    ∃ g : ℕ → Ω → E,
      (∀ n, Measurable (g n)) ∧
      (∀ n ω, g n ω ∈ (X ω : Set E)) ∧
      (∀ ω, closure (Set.range (fun n ↦ g n ω)) = (X ω : Set E)) := by
  obtain ⟨g, hg_meas, hg_mem, hg_dense⟩ :=
    MeasureTheory.exists_castaing_seq (fun ω ↦ (X ω).nonempty) (fun ω ↦ (X ω).isClosed) hX
  exact ⟨g, hg_meas, hg_mem, fun ω ↦ (hg_dense ω).symm⟩

end CastaingRepresentation

/-! ### Carathéodory joint measurability and Measurable Projection Theorem -/

section CaratheodoryAndProjection

/-- **Carathéodory joint measurability**: if $f : \Omega \to E \to Y$ is measurable in $\omega$
for each $x \in E$ and continuous in $x$ for each $\omega \in \Omega$, then `Function.uncurry f`
is jointly measurable on $\Omega \times E$. -/
theorem measurable_uncurry_of_continuous {Ω E Y : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace E] [TopologicalSpace.SeparableSpace E] [MeasurableSpace E] [BorelSpace E]
    [TopologicalSpace Y] [PseudoMetrizableSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {f : Ω → E → Y} (hf : ∀ x, Measurable (fun ω ↦ f ω x)) (hcont : ∀ ω, Continuous (f ω)) :
    Measurable (Function.uncurry f) := by
  classical
  rcases isEmpty_or_nonempty E with _ | _
  · exact measurable_of_empty _
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq E
  have hex : ∀ (m : ℕ) (x : E), ∃ n : ℕ, dist x (d n) < 1 / ((m : ℝ) + 1) := fun m x ↦ by
    obtain ⟨n, hn⟩ := hd.exists_dist_lt x (by positivity : (0 : ℝ) < 1 / ((m : ℝ) + 1))
    exact ⟨n, by simpa [dist_comm] using hn⟩
  let N : ℕ → E → ℕ := fun m x ↦ Nat.find (hex m x)
  have hN_meas : ∀ m, Measurable (N m) := fun m ↦ measurable_find (hex m) fun n ↦ by
    rw [show {x : E | dist x (d n) < 1 / ((m : ℝ) + 1)} = Metric.ball (d n) (1 / ((m : ℝ) + 1)) by
      ext x; simp [Metric.mem_ball]]
    exact Metric.isOpen_ball.measurableSet
  let fₘ : ℕ → Ω × E → Y := fun m p ↦ f p.1 (d (N m p.2))
  have hfₘ_meas : ∀ m, Measurable (fₘ m) := fun m s hs ↦ by
    have hPre : fₘ m ⁻¹' s = ⋃ n : ℕ, ((fun ω ↦ f ω (d n)) ⁻¹' s) ×ˢ (N m ⁻¹' {n}) := by
      ext ⟨ω, x⟩
      simp only [fₘ, Set.mem_preimage, Set.mem_iUnion, Set.mem_prod, Set.mem_singleton_iff]
      exact ⟨fun h ↦ ⟨N m x, h, rfl⟩, fun ⟨n, hmem, hn⟩ ↦ hn ▸ hmem⟩
    exact hPre ▸ MeasurableSet.iUnion fun n ↦
      ((hf (d n)) hs).prod ((hN_meas m) (measurableSet_singleton n))
  refine measurable_of_tendsto_metrizable hfₘ_meas (tendsto_pi_nhds.mpr fun ⟨ω, x⟩ ↦ ?_)
  refine (hcont ω).continuousAt.tendsto.comp ?_
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ ↦ dist_nonneg) (fun m ↦ ?_) tendsto_one_div_add_atTop_nhds_zero_nat
  rw [dist_comm]
  exact (Nat.find_spec (hex m x)).le

/-- **Measurable Projection Theorem**: if $P$ is a complete finite measure on $\Omega$ and $E$ is
Polish Borel, then the first projection of every measurable $S \subseteq \Omega \times E$ is
measurable in $\Omega$. -/
theorem measurableSet_fst_image_of_isComplete {Ω E : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] [P.IsComplete]
    [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
    {S : Set (Ω × E)} (hS : MeasurableSet S) :
    MeasurableSet (Prod.fst '' S) := by
  classical
  have : IsCompletelyMetrizableSpace (ℕ → Bool) :=
    @MetricSpace.toIsCompletelyMetrizableSpace (ℕ → Bool)
      (PiNat.metricSpace (E := fun _ ↦ Bool)) (@PiNat.completeSpace (fun _ ↦ Bool) _ _)
  let χ : Ω × E → Bool := fun p ↦ if p ∈ S then true else false
  have hχ_meas : Measurable χ := Measurable.ite hS measurable_const measurable_const
  obtain ⟨q, r, g, hq, hr, hg, hχ⟩ := hχ_meas.exists_eq_measurable_comp_prodMap
  let B₀ : Set ((ℕ → Bool) × (ℕ → Bool)) := g ⁻¹' {true}
  have hrange : AnalyticSet (Set.range r) :=
    Set.image_univ (f := r) ▸ MeasurableSet.univ.analyticSet_image hr
  have hA : AnalyticSet (Prod.fst '' ((Set.univ ×ˢ Set.range r) ∩ B₀)) :=
    ((isClosed_univ.analyticSet.prod hrange).inter_measurableSet
      (hg (measurableSet_singleton true))).image_fst
  have hPre : q ⁻¹' (Prod.fst '' ((Set.univ ×ˢ Set.range r) ∩ B₀)) = Prod.fst '' S := by
    ext ω
    constructor
    · rintro ⟨⟨a, b⟩, ⟨⟨-, ⟨x, rfl⟩⟩, hx⟩, ha⟩
      obtain rfl : a = q ω := ha
      change (g ∘ Prod.map q r) (ω, x) = true at hx
      rw [← hχ] at hx
      refine ⟨(ω, x), ?_, rfl⟩
      dsimp only [χ] at hx; by_contra hnot; simp [hnot] at hx
    · rintro ⟨⟨ω', x⟩, hxS, rfl⟩
      refine ⟨(q ω', r x), ⟨⟨Set.mem_univ _, x, rfl⟩, ?_⟩, rfl⟩
      change (g ∘ Prod.map q r) (ω', x) = true
      rw [← hχ]; dsimp only [χ]; simp [hxS]
  rw [← hPre]
  exact ((hA.nullMeasurableSet (P.map q)).preimage
    (hq.quasiMeasurePreserving P)).measurable_of_complete

/-- Every Effros-measurable closed-valued map into a Polish Borel space has a jointly measurable
graph $\{(\omega, x) \mid x \in X(\omega)\}$. -/
theorem isEffrosMeasurable_measurableSet_graph {Ω E : Type*} [MeasurableSpace Ω]
    [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
    {X : Ω → Set E} (hclosed : ∀ ω, IsClosed (X ω)) (hX : IsEffrosMeasurable X) :
    MeasurableSet {p : Ω × E | p.2 ∈ X p.1} := by
  let := TopologicalSpace.upgradeIsCompletelyMetrizable E
  have hdom := isEffrosMeasurable_imp_measurable_dom hX
  have hmeas : Measurable (fun p : Ω × E ↦ Metric.infDist p.2 (X p.1)) :=
    measurable_uncurry_of_continuous (f := fun ω x ↦ Metric.infDist x (X ω))
      (fun x ↦ isEffrosMeasurable_imp_measurable_infDist hX x)
      (fun ω ↦ Metric.continuous_infDist_pt (X ω))
  have hEq : {p : Ω × E | p.2 ∈ X p.1} =
      (Prod.fst ⁻¹' SetValuedMap.dom X) ∩ {p : Ω × E | Metric.infDist p.2 (X p.1) = 0} := by
    ext ⟨ω, x⟩
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, SetValuedMap.mem_dom_iff]
    exact ⟨fun hx ↦ ⟨⟨x, hx⟩, Metric.infDist_zero_of_mem hx⟩,
      fun ⟨hω, h0⟩ ↦ ((hclosed ω).mem_iff_infDist_zero hω).mpr h0⟩
  exact hEq ▸ (measurable_fst hdom).inter (hmeas (measurableSet_singleton 0))

/-- Every weakly measurable `NonemptyCloseds E`-valued map into a Polish Borel space has a
jointly measurable graph. -/
theorem IsWeaklyMeasurable.measurableSet_graph {Ω E : Type*} [MeasurableSpace Ω]
    [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
    {X : Ω → NonemptyCloseds E} (hX : IsWeaklyMeasurable X) :
    MeasurableSet {p : Ω × E | p.2 ∈ (X p.1 : Set E)} :=
  isEffrosMeasurable_measurableSet_graph (fun ω ↦ (X ω).isClosed) hX

/-- Over a complete finite measure space, measurability of the graph of a set-valued map into a
Polish Borel space implies Effros measurability. -/
theorem isEffrosMeasurable_of_measurableSet_graph {Ω E : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] [P.IsComplete]
    [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
    {X : Ω → Set E} (hS : MeasurableSet {p : Ω × E | p.2 ∈ X p.1}) :
    IsEffrosMeasurable X := fun U hU ↦ by
  have hHit : SetValuedMap.preimage X U =
      Prod.fst '' ({p : Ω × E | p.2 ∈ X p.1} ∩ (Set.univ ×ˢ U)) := by
    ext ω
    simp only [SetValuedMap.mem_preimage_iff, Set.Nonempty, Set.mem_image, Set.mem_inter_iff,
      Set.mem_prod, Set.mem_univ, true_and, Prod.exists, exists_and_right, exists_eq_right,
      Set.mem_ofPred_eq]
  exact hHit ▸ measurableSet_fst_image_of_isComplete P
    (hS.inter (MeasurableSet.univ.prod hU.measurableSet))

/-- Over a complete finite measure space, Effros measurability of a closed-valued map into a
Polish Borel space is equivalent to joint measurability of its graph. -/
theorem isEffrosMeasurable_iff_measurableSet_graph {Ω E : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] [P.IsComplete]
    [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
    {X : Ω → Set E} (hclosed : ∀ ω, IsClosed (X ω)) :
    IsEffrosMeasurable X ↔ MeasurableSet {p : Ω × E | p.2 ∈ X p.1} :=
  ⟨isEffrosMeasurable_measurableSet_graph hclosed,
    isEffrosMeasurable_of_measurableSet_graph P⟩

/-- Over a complete finite measure space, weak measurability of a `NonemptyCloseds E`-valued
map into a Polish Borel space is equivalent to joint measurability of its graph. -/
theorem isWeaklyMeasurable_iff_measurableSet_graph {Ω E : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] [P.IsComplete]
    [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
    (X : Ω → NonemptyCloseds E) :
    IsWeaklyMeasurable X ↔ MeasurableSet {p : Ω × E | p.2 ∈ (X p.1 : Set E)} :=
  isEffrosMeasurable_iff_measurableSet_graph P fun ω ↦ (X ω).isClosed

end CaratheodoryAndProjection

/-! ### Closure of RaCS under set operations -/

section RaCSClosureOperations

private lemma isEffrosMeasurable_image2 {Ω E₁ E₂ E : Type*} [MeasurableSpace Ω]
    [TopologicalSpace E₁] [SecondCountableTopology E₁]
    [TopologicalSpace E₂] [SecondCountableTopology E₂]
    [TopologicalSpace E] {op : E₁ → E₂ → E} (hop : Continuous (Function.uncurry op))
    {A : Ω → Set E₁} {B : Ω → Set E₂}
    (hA : IsEffrosMeasurable A) (hB : IsEffrosMeasurable B) :
    IsEffrosMeasurable (fun ω ↦ Set.image2 op (A ω) (B ω)) := by
  intro U hU
  obtain ⟨ℬ₁, hℬ₁_count, -, hℬ₁⟩ := TopologicalSpace.exists_countable_basis E₁
  obtain ⟨ℬ₂, hℬ₂_count, -, hℬ₂⟩ := TopologicalSpace.exists_countable_basis E₂
  let I : Set (Set E₁ × Set E₂) :=
    {p | p.1 ∈ ℬ₁ ∧ p.2 ∈ ℬ₂ ∧ Set.image2 op p.1 p.2 ⊆ U}
  have hI_count : I.Countable := by
    refine (hℬ₁_count.prod hℬ₂_count).mono ?_
    rintro p ⟨hp1, hp2, -⟩; exact ⟨hp1, hp2⟩
  have hEq : SetValuedMap.preimage (fun ω ↦ Set.image2 op (A ω) (B ω)) U =
      ⋃ p ∈ I, SetValuedMap.preimage A p.1 ∩ SetValuedMap.preimage B p.2 := by
    ext ω
    simp only [SetValuedMap.mem_preimage_iff, Set.mem_iUnion, Set.mem_inter_iff, exists_prop]
    constructor
    · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, hopab⟩
      obtain ⟨W₁, W₂, hW₁, hW₂, haW₁, hbW₂, hWsub⟩ :=
        isOpen_prod_iff.mp (hU.preimage hop) a b hopab
      obtain ⟨V₁, hV₁ℬ, haV₁, hV₁W₁⟩ := hℬ₁.exists_subset_of_mem_open haW₁ hW₁
      obtain ⟨V₂, hV₂ℬ, hbV₂, hV₂W₂⟩ := hℬ₂.exists_subset_of_mem_open hbW₂ hW₂
      refine ⟨(V₁, V₂), ⟨hV₁ℬ, hV₂ℬ, ?_⟩, ⟨a, ha, haV₁⟩, ⟨b, hb, hbV₂⟩⟩
      rintro _ ⟨x, hx, y, hy, rfl⟩
      exact hWsub (Set.mk_mem_prod (hV₁W₁ hx) (hV₂W₂ hy))
    · rintro ⟨⟨V₁, V₂⟩, ⟨_, _, hsub⟩, ⟨a, ha, haV₁⟩, ⟨b, hb, hbV₂⟩⟩
      exact ⟨op a b, Set.mem_image2_of_mem ha hb, hsub (Set.mem_image2_of_mem haV₁ hbV₂)⟩
  exact hEq ▸ MeasurableSet.biUnion hI_count fun p hp ↦
    (hA p.1 (hℬ₁.isOpen hp.1)).inter (hB p.2 (hℬ₂.isOpen hp.2.1))

/-- Effros measurability is preserved under closed Minkowski addition of set-valued maps. -/
theorem isEffrosMeasurable_closure_add {Ω E : Type*} [MeasurableSpace Ω]
    [TopologicalSpace E] [Add E] [ContinuousAdd E] [SecondCountableTopology E]
    {X₁ X₂ : Ω → Set E} (hX₁ : IsEffrosMeasurable X₁) (hX₂ : IsEffrosMeasurable X₂) :
    IsEffrosMeasurable (fun ω ↦ closure (X₁ ω + X₂ ω)) := fun U hU ↦ by
  rw [show SetValuedMap.preimage (fun ω ↦ closure (X₁ ω + X₂ ω)) U =
      SetValuedMap.preimage (fun ω ↦ Set.image2 (· + ·) (X₁ ω) (X₂ ω)) U by
    ext ω; simp only [SetValuedMap.mem_preimage_iff, Set.image2_add]
    exact closure_inter_open_nonempty_iff hU]
  exact isEffrosMeasurable_image2 continuous_add hX₁ hX₂ U hU

/-- Weak measurability on `NonemptyCloseds E` is preserved under closed Minkowski addition. -/
theorem isWeaklyMeasurable_closure_add {Ω E : Type*} [MeasurableSpace Ω]
    [TopologicalSpace E] [Add E] [ContinuousAdd E] [SecondCountableTopology E]
    {X₁ X₂ : Ω → NonemptyCloseds E}
    (hX₁ : IsWeaklyMeasurable X₁) (hX₂ : IsWeaklyMeasurable X₂) :
    IsWeaklyMeasurable (fun ω ↦
      (⟨⟨closure ((X₁ ω : Set E) + (X₂ ω : Set E)), isClosed_closure⟩,
        ((X₁ ω).nonempty.add (X₂ ω).nonempty).closure⟩ : NonemptyCloseds E)) :=
  isEffrosMeasurable_closure_add hX₁ hX₂

/-- Effros measurability of set-valued maps is preserved under measurable real scalar scaling. -/
theorem isEffrosMeasurable_smul {Ω E : Type*} [MeasurableSpace Ω]
    [TopologicalSpace E] [SecondCountableTopology E] [SMul ℝ E] [ContinuousSMul ℝ E]
    {ξ : Ω → ℝ} (hξ : Measurable ξ) {X : Ω → Set E} (hX : IsEffrosMeasurable X) :
    IsEffrosMeasurable (fun ω ↦ ξ ω • X ω) := by
  have hSing : IsEffrosMeasurable (fun ω ↦ ({ξ ω} : Set ℝ)) := fun U hU ↦ by
    rw [show SetValuedMap.preimage (fun ω ↦ ({ξ ω} : Set ℝ)) U = ξ ⁻¹' U by
      ext ω; simp [SetValuedMap.preimage_def]]
    exact hξ hU.measurableSet
  refine isEffrosMeasurable_congr (isEffrosMeasurable_image2 continuous_smul hSing hX) fun ω ↦ ?_
  ext y; simp [Set.mem_smul_set]

/-- Effros measurability of set-valued maps is preserved under closed measurable scalar scaling.
-/
theorem isEffrosMeasurable_smul_closure {Ω E : Type*} [MeasurableSpace Ω]
    [TopologicalSpace E] [SecondCountableTopology E] [SMul ℝ E] [ContinuousSMul ℝ E]
    {ξ : Ω → ℝ} (hξ : Measurable ξ) {X : Ω → Set E} (hX : IsEffrosMeasurable X) :
    IsEffrosMeasurable (fun ω ↦ closure (ξ ω • X ω)) := fun U hU ↦ by
  rw [show SetValuedMap.preimage (fun ω ↦ closure (ξ ω • X ω)) U =
      SetValuedMap.preimage (fun ω ↦ ξ ω • X ω) U by
    ext ω; simp only [SetValuedMap.mem_preimage_iff]
    exact closure_inter_open_nonempty_iff hU]
  exact isEffrosMeasurable_smul hξ hX U hU

/-- Weak measurability on `NonemptyCloseds E` is preserved under closed measurable scalar scaling.
-/
theorem isWeaklyMeasurable_smul_closure {Ω E : Type*} [MeasurableSpace Ω]
    [TopologicalSpace E] [SecondCountableTopology E] [SMul ℝ E] [ContinuousSMul ℝ E]
    {ξ : Ω → ℝ} (hξ : Measurable ξ) {X : Ω → NonemptyCloseds E} (hX : IsWeaklyMeasurable X) :
    IsWeaklyMeasurable (fun ω ↦
      (⟨⟨closure (ξ ω • (X ω : Set E)), isClosed_closure⟩,
        (Set.smul_set_nonempty.mpr (X ω).nonempty).closure⟩ : NonemptyCloseds E)) :=
  isEffrosMeasurable_smul_closure hξ hX

/-- Effros measurability of set-valued maps is preserved under countable unions. -/
theorem isEffrosMeasurable_iUnion {Ω E : Type*} [MeasurableSpace Ω] [TopologicalSpace E]
    {X : ℕ → Ω → Set E} (hX : ∀ n, IsEffrosMeasurable (X n)) :
    IsEffrosMeasurable (fun ω ↦ ⋃ n : ℕ, X n ω) := fun U hU ↦ by
  rw [show SetValuedMap.preimage (fun ω ↦ ⋃ n : ℕ, X n ω) U =
      ⋃ n : ℕ, SetValuedMap.preimage (X n) U by
    ext ω; simp [SetValuedMap.preimage_def, Set.iUnion_inter, Set.nonempty_iUnion]]
  exact MeasurableSet.iUnion fun n ↦ hX n U hU

/-- Effros measurability of set-valued maps is preserved under closures of countable unions. -/
theorem isEffrosMeasurable_closure_iUnion {Ω E : Type*} [MeasurableSpace Ω] [TopologicalSpace E]
    {X : ℕ → Ω → Set E} (hX : ∀ n, IsEffrosMeasurable (X n)) :
    IsEffrosMeasurable (fun ω ↦ closure (⋃ n : ℕ, X n ω)) := fun U hU ↦ by
  rw [show SetValuedMap.preimage (fun ω ↦ closure (⋃ n : ℕ, X n ω)) U =
      SetValuedMap.preimage (fun ω ↦ ⋃ n : ℕ, X n ω) U by
    ext ω; simp only [SetValuedMap.mem_preimage_iff]
    exact closure_inter_open_nonempty_iff hU]
  exact isEffrosMeasurable_iUnion hX U hU

/-- Weak measurability on `NonemptyCloseds E` is preserved under closures of countable unions. -/
theorem isWeaklyMeasurable_closure_iUnion {Ω E : Type*} [MeasurableSpace Ω] [TopologicalSpace E]
    {X : ℕ → Ω → NonemptyCloseds E} (hX : ∀ n, IsWeaklyMeasurable (X n)) :
    IsWeaklyMeasurable (fun ω ↦
      (⟨⟨closure (⋃ n : ℕ, (X n ω : Set E)), isClosed_closure⟩,
        (Set.nonempty_iUnion.mpr ⟨0, (X 0 ω).nonempty⟩).closure⟩ : NonemptyCloseds E)) :=
  isEffrosMeasurable_closure_iUnion hX

/-- For a closed-valued Effros-measurable map into a separable pseudometric space,
$\omega \mapsto (\mathrm{Int}\, X(\omega))^c$ is Effros measurable. -/
theorem isEffrosMeasurable_compl_interior_of_isClosed {Ω E : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace E] [TopologicalSpace.SeparableSpace E]
    {X : Ω → Set E} (hclosed : ∀ ω, IsClosed (X ω)) (hX : IsEffrosMeasurable X) :
    IsEffrosMeasurable (fun ω ↦ (interior (X ω))ᶜ) := by
  intro U hU
  rcases isEmpty_or_nonempty E with _ | _
  · rw [show SetValuedMap.preimage (fun ω ↦ (interior (X ω))ᶜ) U = ∅ by
      ext ω; simp [SetValuedMap.preimage_def, Set.eq_empty_of_isEmpty (interior (X ω))ᶜ]]
    exact MeasurableSet.empty
  · obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq E
    have hmem_meas : ∀ y : E, MeasurableSet {ω | y ∈ X ω} := fun y ↦ by
      have hEq : {ω | y ∈ X ω} =
          ⋂ k : ℕ, SetValuedMap.preimage X (Metric.ball y (1 / ((k : ℝ) + 1))) := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_iInter, SetValuedMap.mem_preimage_iff]
        refine ⟨fun hy k ↦ ⟨y, hy, Metric.mem_ball_self (by positivity)⟩, fun h ↦ ?_⟩
        choose z hzX hzb using h
        have hlim : Filter.Tendsto z Filter.atTop (𝓝 y) := by
          rw [tendsto_iff_dist_tendsto_zero]
          exact squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ (Metric.mem_ball.mp (hzb k)).le)
            tendsto_one_div_add_atTop_nhds_zero_nat
        exact (hclosed ω).mem_of_tendsto hlim (Eventually.of_forall hzX)
      exact hEq ▸ MeasurableSet.iInter fun k ↦ hX _ Metric.isOpen_ball
    have hEq : SetValuedMap.preimage (fun ω ↦ (interior (X ω))ᶜ) U =
        ⋃ (n : ℕ) (_ : d n ∈ U), {ω | d n ∈ X ω}ᶜ := by
      ext ω
      simp only [SetValuedMap.mem_preimage_iff, Set.mem_iUnion, Set.mem_compl_iff, exists_prop]
      have hSub : ((interior (X ω))ᶜ ∩ U).Nonempty ↔ (U ∩ (X ω)ᶜ).Nonempty := by
        have h1 : ((interior (X ω))ᶜ ∩ U).Nonempty ↔ ¬ U ⊆ interior (X ω) := by
          simp [Set.not_subset, Set.Nonempty, and_comm]
        have h2 : (U ∩ (X ω)ᶜ).Nonempty ↔ ¬ U ⊆ X ω := by simp [Set.not_subset, Set.Nonempty]
        rw [h1, h2]
        exact not_congr ⟨fun h ↦ h.trans interior_subset, fun h ↦ interior_maximal h hU⟩
      rw [hSub]
      exact ⟨fun hne ↦ let ⟨n, hn⟩ := hd.exists_mem_open (hU.inter (hclosed ω).isOpen_compl) hne
          ⟨n, hn.1, hn.2⟩,
        fun ⟨n, hnU, hnd⟩ ↦ ⟨d n, hnU, hnd⟩⟩
    exact hEq ▸ MeasurableSet.iUnion fun n ↦
      MeasurableSet.iUnion fun _ ↦ (hmem_meas (d n)).compl

/-- For a weakly measurable `NonemptyCloseds E`-valued map into a separable pseudometric space,
$\omega \mapsto (\mathrm{Int}\, X(\omega))^c$ is Effros measurable. -/
theorem isEffrosMeasurable_compl_interior {Ω E : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace E] [TopologicalSpace.SeparableSpace E]
    {X : Ω → NonemptyCloseds E} (hX : IsWeaklyMeasurable X) :
    IsEffrosMeasurable (fun ω ↦ (interior (X ω : Set E))ᶜ) :=
  isEffrosMeasurable_compl_interior_of_isClosed (fun ω ↦ (X ω).isClosed) hX

/-- Weak measurability on `Closeds E` is preserved under taking the complement of the interior.
-/
theorem isWeaklyMeasurableCloseds_compl_interior {Ω E : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace E] [TopologicalSpace.SeparableSpace E]
    {X : Ω → Closeds E} (hX : IsWeaklyMeasurableCloseds X) :
    IsWeaklyMeasurableCloseds
      (fun ω ↦ ⟨(interior (X ω : Set E))ᶜ, isOpen_interior.isClosed_compl⟩) :=
  isEffrosMeasurable_compl_interior_of_isClosed (fun ω ↦ (X ω).isClosed) hX

/-- Over a complete finite measure space, the pointwise intersection of two Effros-measurable
closed-valued maps into a Polish Borel space is Effros measurable. -/
theorem isEffrosMeasurable_inter_of_isClosed {Ω E : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] [P.IsComplete]
    [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
    {X₁ X₂ : Ω → Set E} (hclosed₁ : ∀ ω, IsClosed (X₁ ω)) (hclosed₂ : ∀ ω, IsClosed (X₂ ω))
    (hX₁ : IsEffrosMeasurable X₁) (hX₂ : IsEffrosMeasurable X₂) :
    IsEffrosMeasurable (fun ω ↦ X₁ ω ∩ X₂ ω) :=
  isEffrosMeasurable_of_measurableSet_graph P
    ((isEffrosMeasurable_measurableSet_graph hclosed₁ hX₁).inter
      (isEffrosMeasurable_measurableSet_graph hclosed₂ hX₂))

/-- Over a complete finite measure space, the pointwise intersection of two weakly measurable
`NonemptyCloseds E`-valued maps into a Polish Borel space is Effros measurable. -/
theorem isEffrosMeasurable_inter {Ω E : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] [P.IsComplete]
    [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
    {X₁ X₂ : Ω → NonemptyCloseds E}
    (hX₁ : IsWeaklyMeasurable X₁) (hX₂ : IsWeaklyMeasurable X₂) :
    IsEffrosMeasurable (fun ω ↦ (X₁ ω : Set E) ∩ (X₂ ω : Set E)) :=
  isEffrosMeasurable_inter_of_isClosed P (fun ω ↦ (X₁ ω).isClosed) (fun ω ↦ (X₂ ω).isClosed)
    hX₁ hX₂

/-- Over a complete finite measure space, weak measurability on `Closeds E` is preserved under
binary intersection. -/
theorem isWeaklyMeasurableCloseds_inter {Ω E : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] [P.IsComplete]
    [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
    {X₁ X₂ : Ω → Closeds E}
    (hX₁ : IsWeaklyMeasurableCloseds X₁) (hX₂ : IsWeaklyMeasurableCloseds X₂) :
    IsWeaklyMeasurableCloseds (fun ω ↦ X₁ ω ⊓ X₂ ω) :=
  isEffrosMeasurable_inter_of_isClosed P (fun ω ↦ (X₁ ω).isClosed) (fun ω ↦ (X₂ ω).isClosed)
    hX₁ hX₂

/-- Over a complete finite measure space, the pointwise Minkowski difference
$\omega \mapsto X_1(\omega) \ominus X_2(\omega)$ of two weakly measurable `NonemptyCloseds E`-
valued maps into a Polish Borel topological additive group is Effros measurable. -/
theorem isEffrosMeasurable_minkowskiSub {Ω E : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] [P.IsComplete]
    [AddCommGroup E] [TopologicalSpace E] [ContinuousAdd E]
    [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
    {X₁ X₂ : Ω → NonemptyCloseds E}
    (hX₁ : IsWeaklyMeasurable X₁) (hX₂ : IsWeaklyMeasurable X₂) :
    IsEffrosMeasurable (fun ω ↦ Set.minkowskiSub (X₁ ω : Set E) (X₂ ω : Set E)) := by
  let := TopologicalSpace.upgradeIsCompletelyMetrizable E
  obtain ⟨g, hg_meas, hg_mem, hg_dense⟩ := exists_castaing_of_isWeaklyMeasurable hX₂
  have hF_meas : Measurable (fun p : Ω × E ↦ Metric.infDist p.2 (X₁ p.1 : Set E)) :=
    measurable_uncurry_of_continuous (f := fun ω x ↦ Metric.infDist x (X₁ ω : Set E))
      (fun x ↦ (isWeaklyMeasurable_iff_forall_infDist X₁).mp hX₁ x)
      (fun ω ↦ Metric.continuous_infDist_pt (X₁ ω : Set E))
  have hGn_meas : ∀ n : ℕ,
      MeasurableSet {p : Ω × E | Metric.infDist (p.2 + g n p.1) (X₁ p.1 : Set E) = 0} := fun n ↦
    (hF_meas.comp (measurable_fst.prodMk (continuous_add.measurable.comp
      (measurable_snd.prodMk ((hg_meas n).comp measurable_fst))))) (measurableSet_singleton 0)
  have hGraph : {p : Ω × E | p.2 ∈ Set.minkowskiSub (X₁ p.1 : Set E) (X₂ p.1 : Set E)} =
      ⋂ n : ℕ, {p : Ω × E | Metric.infDist (p.2 + g n p.1) (X₁ p.1 : Set E) = 0} := by
    ext ⟨ω, x⟩
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_minkowskiSub]
    refine ⟨fun hx n ↦ Metric.infDist_zero_of_mem (hx (g n ω) (hg_mem n ω)), fun h0 y hy ↦ ?_⟩
    have hpre_closed : IsClosed ((fun z : E ↦ x + z) ⁻¹' (X₁ ω : Set E)) :=
      (X₁ ω).isClosed.preimage (continuous_const.add continuous_id)
    have hrange_sub : Set.range (fun n ↦ g n ω) ⊆ (fun z : E ↦ x + z) ⁻¹' (X₁ ω : Set E) := by
      rintro _ ⟨n, rfl⟩
      exact ((X₁ ω).isClosed.mem_iff_infDist_zero (X₁ ω).nonempty).mpr (h0 n)
    exact (hg_dense ω ▸ hpre_closed.closure_subset_iff.mpr hrange_sub) hy
  exact isEffrosMeasurable_of_measurableSet_graph P
    (hGraph ▸ MeasurableSet.iInter hGn_meas)

/-- Over a complete finite measure space, Minkowski subtraction of weakly measurable
`NonemptyCloseds E`-valued maps into a Polish Borel topological additive group is weakly
measurable as a `Closeds E`-valued map. -/
theorem isWeaklyMeasurableCloseds_minkowskiSub {Ω E : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] [P.IsComplete]
    [AddCommGroup E] [TopologicalSpace E] [ContinuousAdd E]
    [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
    {X₁ X₂ : Ω → NonemptyCloseds E}
    (hX₁ : IsWeaklyMeasurable X₁) (hX₂ : IsWeaklyMeasurable X₂) :
    IsWeaklyMeasurableCloseds (fun ω ↦
      (⟨Set.minkowskiSub (X₁ ω : Set E) (X₂ ω : Set E),
        (X₁ ω).isClosed.minkowskiSub⟩ : Closeds E)) :=
  isEffrosMeasurable_minkowskiSub P hX₁ hX₂

end RaCSClosureOperations

end Papers.arxiv_0805_3912
