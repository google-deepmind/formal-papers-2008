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

public import Papers.arxiv_0805_3912.Model
public import PaperLib.MeasureTheory.Integral.Aumann

/-!
# History $\sigma$-Algebra, Growth Integrability, and Support-Function Commutation

Formalizes Proposition 3.1, Lemma 3.4, and the support-function integral identity in Section 3
of Aletti, Bongiorno, and Capasso (`arXiv:0805.3912v1`), proved under standard Lean axioms:

- **History $\sigma$-algebra & slice measurability**: `historySigmaAlgebra`,
  `historySigmaAlgebra_initial`, `measurable_prod_mk_right_historySigmaAlgebra`,
  `measurable_prod_mk_right_filtration`, `measurable_prod_mk_left_previsibleRect`.
- **Lemma 3.4 & Pettis measurability**: `measurable_supportFun_of_isWeaklyMeasurable`,
  `IsPredictableReal.of_supportFun_previsible`, `stronglyMeasurable_of_forall_strongDual`.
- **Proposition 3.1, initial-endpoint counterexample & real-line extension of $G$**:
  `BirthGrowthModel.isWeaklyMeasurable_G_trajectory`,
  `BirthGrowthModel.isWeaklyMeasurable_G_history`,
  `BirthGrowthModel.isWeaklyMeasurable_G_adapted`,
  `exists_birthGrowthModel_not_isWeaklyMeasurable_G_history_initial`,
  `not_forall_isWeaklyMeasurable_G_history`,
  `BirthGrowthModel.growthSetReal`, `BirthGrowthModel.integrableOn_hausdorffNorm_G`,
  `BirthGrowthModel.integrable_hausdorffNorm_G`.
- **Support-function commutation**: `BirthGrowthModel.supportFun_intervalAumannIntegral_G`.

## Main declarations

- `Papers.«arxiv-0805.3912».historySigmaAlgebra`,
  `Papers.«arxiv-0805.3912».historySigmaAlgebra_initial`.
- `Papers.«arxiv-0805.3912».measurable_supportFun_of_isWeaklyMeasurable`,
  `Papers.«arxiv-0805.3912».IsPredictableReal.of_supportFun_previsible`,
  `Papers.«arxiv-0805.3912».stronglyMeasurable_of_forall_strongDual`.
- `Papers.«arxiv-0805.3912».BirthGrowthModel.isWeaklyMeasurable_G_trajectory`,
  `Papers.«arxiv-0805.3912».BirthGrowthModel.isWeaklyMeasurable_G_history`,
  `Papers.«arxiv-0805.3912».BirthGrowthModel.isWeaklyMeasurable_G_adapted`,
  `Papers.«arxiv-0805.3912».exists_birthGrowthModel_not_isWeaklyMeasurable_G_history_initial`,
  `Papers.«arxiv-0805.3912».not_forall_isWeaklyMeasurable_G_history`,
  `Papers.«arxiv-0805.3912».BirthGrowthModel.integrableOn_hausdorffNorm_G`,
  `Papers.«arxiv-0805.3912».BirthGrowthModel.integrable_hausdorffNorm_G`,
  `Papers.«arxiv-0805.3912».BirthGrowthModel.supportFun_intervalAumannIntegral_G`.

## Source correspondence

- Source paper: `main.tex` (`arXiv:0805.3912v1`), Section 3
  (`\label{sec:growth_propert}`): Proposition 3.1 (`\label{pro: G(w,t) integrably bounded}`) and
  Lemma 3.4 (`\label{lem: support function measurable}`).

## Formalization notes

- In Proposition 3.1 bullet 2 (`main.tex:578-584`), the source states
  that $G(\cdot, t)$ is measurable with respect to the history $\sigma$-algebra
  $\widetilde{\mathcal{F}}_{t^-} = \sigma(\mathcal{F}_s : 0 \le s < t)$ (writing $0 \le s < t$ for
  $t_0 \le s < t$) for every $t \in [t_0, T]$. At the initial endpoint $t = t_0$, the strict-past
  index set $\{s \in [t_0, T] : s < t_0\}$ is empty so $\widetilde{\mathcal{F}}_{t_0^-} = \bot$
  (`historySigmaAlgebra_initial`), whereas `(A-6)` permits any $\mathcal{F}_{t_0}$-measurable
  bounded convex closed random set containing $0$ at $t = t_0$. We formalize the sharp $t_0 < t$
  statement (`BirthGrowthModel.isWeaklyMeasurable_G_history`), full-interval $\mathcal{F}_t$
  adaptedness (`BirthGrowthModel.isWeaklyMeasurable_G_adapted`), and the premise-faithful $t = t_0$
  counterexamples (`exists_birthGrowthModel_not_isWeaklyMeasurable_G_history_initial` and
  `not_forall_isWeaklyMeasurable_G_history`); see `Papers/arxiv-0805.3912/README.md`.
-/

@[expose] public section

namespace Papers.arxiv_0805_3912

open Filter MeasureTheory Metric Set Topology TopologicalSpace
open scoped ENNReal Pointwise

/-! ### History $\sigma$-algebra and measurability of slices of predictable maps -/

section HistoryAndSlices

/-- The history $\sigma$-algebra $\widetilde{\mathcal{F}}_{t^-} = \sigma(\mathcal{F}_s :
t_0 \le s < t)$ strictly preceding time $t \in [t_0, T]$. -/
@[instance_reducible]
def historySigmaAlgebra {Ω : Type*} {t₀ T : ℝ}
    (ℱ : Icc t₀ T → MeasurableSpace Ω) (t : Icc t₀ T) : MeasurableSpace Ω :=
  ⨆ (s : Icc t₀ T) (_ : s < t), ℱ s

/-- Definitional unfolding of `historySigmaAlgebra`. -/
theorem historySigmaAlgebra_def {Ω : Type*} {t₀ T : ℝ}
    (ℱ : Icc t₀ T → MeasurableSpace Ω) (t : Icc t₀ T) :
    historySigmaAlgebra ℱ t = ⨆ (s : Icc t₀ T) (_ : s < t), ℱ s := rfl

/-- When the filtration is monotone, `historySigmaAlgebra ℱ t ≤ ℱ t`. -/
theorem historySigmaAlgebra_le {Ω : Type*} {t₀ T : ℝ}
    {ℱ : Icc t₀ T → MeasurableSpace Ω}
    (hmono : ∀ {s u : Icc t₀ T}, s ≤ u → ℱ s ≤ ℱ u) (t : Icc t₀ T) :
    historySigmaAlgebra ℱ t ≤ ℱ t :=
  iSup₂_le fun _ hst ↦ hmono hst.le

/-- At the initial endpoint $t = t_0$, the strict-past index set $\{s \in [t_0, T] : s < t_0\}$ is
empty, so $\widetilde{\mathcal{F}}_{t_0^-} = \bot$. -/
@[simp]
theorem historySigmaAlgebra_initial {Ω : Type*} {t₀ T : ℝ} (ht₀T : t₀ ≤ T)
    (ℱ : Icc t₀ T → MeasurableSpace Ω) :
    historySigmaAlgebra ℱ ⟨t₀, left_mem_Icc.mpr ht₀T⟩ = ⊥ :=
  eq_bot_iff.mpr (iSup₂_le fun s hs ↦ absurd (Subtype.mk_lt_mk.mp hs) (not_lt_of_ge s.2.1))

/-- For $t_0 < t$ and a monotone filtration, the slice map $\omega \mapsto (\omega, t)$ is
measurable from $(\Omega, \widetilde{\mathcal{F}}_{t^-})$ to
$(\Omega \times [t_0, T], \mathcal{P}')$. -/
theorem measurable_prod_mk_right_historySigmaAlgebra {Ω : Type*} {t₀ T : ℝ}
    {ℱ : Icc t₀ T → MeasurableSpace Ω}
    {t : Icc t₀ T} (ht : t₀ < (t : ℝ)) :
    @Measurable Ω (Ω × Icc t₀ T) (historySigmaAlgebra ℱ t) (previsibleRectMeasurableSpace ℱ)
      (fun ω ↦ (ω, t)) := by
  let _ : MeasurableSpace Ω := historySigmaAlgebra ℱ t
  rw [previsibleRectMeasurableSpace_def]
  refine measurable_generateFrom fun S hS ↦ ?_
  rcases hS with ⟨ht₀, A, _, rfl⟩ | ⟨s, u, A, _, hA, rfl⟩
  · have hpre : (fun ω : Ω ↦ (ω, t)) ⁻¹' (A ×ˢ ({⟨t₀, ht₀⟩} : Set (Icc t₀ T))) = ∅ := by
      ext ω
      simp only [mem_preimage, mem_prod, mem_singleton_iff, Subtype.ext_iff, mem_empty_iff_false,
        iff_false, not_and]
      intro _ ht0
      linarith
    rw [hpre]
    exact MeasurableSet.empty
  · by_cases htu : t ∈ (Subtype.val ⁻¹' Ioc (s : ℝ) (u : ℝ) : Set (Icc t₀ T))
    · have hst : s < t := Subtype.mk_lt_mk.mpr (mem_Ioc.mp htu).1
      have hpre : (fun ω : Ω ↦ (ω, t)) ⁻¹'
          (A ×ˢ (Subtype.val ⁻¹' Ioc (s : ℝ) (u : ℝ) : Set (Icc t₀ T))) = A := by
        ext ω; simp only [mem_preimage, mem_prod, htu, and_true]
      rw [hpre]
      exact le_iSup₂ (f := fun (r : Icc t₀ T) (_ : r < t) ↦ ℱ r) s hst A hA
    · have hpre : (fun ω : Ω ↦ (ω, t)) ⁻¹'
          (A ×ˢ (Subtype.val ⁻¹' Ioc (s : ℝ) (u : ℝ) : Set (Icc t₀ T))) = ∅ := by
        ext ω; simp only [mem_preimage, mem_prod, htu, and_false, mem_empty_iff_false]
      rw [hpre]
      exact MeasurableSet.empty

/-- For every $t \in [t_0, T]$ and a monotone filtration, the slice map $\omega \mapsto (\omega, t)$
is measurable from $(\Omega, \mathcal{F}_t)$ to $(\Omega \times [t_0, T], \mathcal{P}')$. -/
theorem measurable_prod_mk_right_filtration {Ω : Type*} {t₀ T : ℝ}
    {ℱ : Icc t₀ T → MeasurableSpace Ω}
    (hmono : ∀ {s u : Icc t₀ T}, s ≤ u → ℱ s ≤ ℱ u) (t : Icc t₀ T) :
    @Measurable Ω (Ω × Icc t₀ T) (ℱ t) (previsibleRectMeasurableSpace ℱ)
      (fun ω ↦ (ω, t)) := by
  rcases eq_or_lt_of_le t.2.1 with ht0 | htgt
  · let _ : MeasurableSpace Ω := ℱ t
    rw [previsibleRectMeasurableSpace_def]
    refine measurable_generateFrom fun S hS ↦ ?_
    rcases hS with ⟨ht₀, A, hA, rfl⟩ | ⟨s, u, A, _, _, rfl⟩
    · have hteq : (⟨t₀, ht₀⟩ : Icc t₀ T) = t := Subtype.ext ht0
      have hpre : (fun ω : Ω ↦ (ω, t)) ⁻¹' (A ×ˢ ({⟨t₀, ht₀⟩} : Set (Icc t₀ T))) = A := by
        ext ω; simp [hteq]
      rw [hpre]
      exact hteq ▸ hA
    · have hpre : (fun ω : Ω ↦ (ω, t)) ⁻¹'
          (A ×ˢ (Subtype.val ⁻¹' Ioc (s : ℝ) (u : ℝ) : Set (Icc t₀ T))) = ∅ := by
        ext ω
        simp only [mem_preimage, mem_prod, mem_Ioc, mem_empty_iff_false, iff_false, not_and]
        intro _ hst
        linarith [s.2.1]
      rw [hpre]
      exact MeasurableSet.empty
  · exact (measurable_prod_mk_right_historySigmaAlgebra (t := t) htgt).mono
      (historySigmaAlgebra_le hmono t) le_rfl

/-- For every $\omega \in \Omega$, the time slice $t \mapsto (\omega, t)$ is measurable from
$([t_0, T], \mathcal{B}_{[t_0, T]})$ to $(\Omega \times [t_0, T], \mathcal{P}')$ whenever
$\mathcal{F}_t \le \mathcal{F}$. -/
theorem measurable_prod_mk_left_previsibleRect {Ω : Type*} {mΩ : MeasurableSpace Ω} {t₀ T : ℝ}
    {ℱ : Icc t₀ T → MeasurableSpace Ω} (hle : ∀ t : Icc t₀ T, ℱ t ≤ mΩ) (ω : Ω) :
    @Measurable (Icc t₀ T) (Ω × Icc t₀ T) inferInstance (previsibleRectMeasurableSpace ℱ)
      (fun t ↦ (ω, t)) :=
  (measurable_const.prodMk measurable_id).mono le_rfl (previsibleRectMeasurableSpace_le_prod hle)

end HistoryAndSlices

/-! ### Support-function measurability (Lemma 3.4) and Pettis measurability -/

section SupportFunctionMeasurability

/-- **Lemma 3.4**: If $X : \Omega' \to \mathrm{CL}(E)$ is weakly measurable into a Polish Borel
space $E$, then for every continuous linear functional $x^* \in E^*$, the support-function map
$\omega' \mapsto s(x^*, X(\omega'))$ is Borel measurable. -/
theorem measurable_supportFun_of_isWeaklyMeasurable {Ω' E : Type*} [MeasurableSpace Ω']
    [NormedAddCommGroup E] [NormedSpace ℝ E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
    {X : Ω' → NonemptyCloseds E} (hX : IsWeaklyMeasurable X) (φ : StrongDual ℝ E) :
    Measurable (fun ω ↦ supportFun φ (X ω : Set E)) := by
  classical
  obtain ⟨g, hg_meas, hg_mem, hg_dense⟩ := exists_castaing_of_isWeaklyMeasurable hX
  let u : Ω' → EReal := fun ω ↦ ⨆ n : ℕ, ((φ (g n ω) : ℝ) : EReal)
  have hu_meas : Measurable u :=
    Measurable.iSup fun n ↦
      measurable_coe_real_ereal.comp (φ.continuous.measurable.comp (hg_meas n))
  have hEq : (fun ω ↦ supportFun φ (X ω : Set E)) = fun ω ↦ (u ω).toReal := by
    ext ω
    by_cases hbdd : BddAbove (φ '' (X ω : Set E))
    · obtain ⟨M, hM⟩ := hbdd
      have hle_M : ∀ n : ℕ, ((φ (g n ω) : ℝ) : EReal) ≤ (M : EReal) := fun n ↦
        EReal.coe_le_coe_iff.mpr (hM ⟨g n ω, hg_mem n ω, rfl⟩)
      have hu_lt_top : u ω < ⊤ := (iSup_le hle_M).trans_lt (EReal.coe_lt_top M)
      have hu_gt_bot : ⊥ < u ω :=
        (EReal.bot_lt_coe (φ (g 0 ω))).trans_le
          (le_iSup (fun n ↦ ((φ (g n ω) : ℝ) : EReal)) 0)
      have hu_coe : ((u ω).toReal : EReal) = u ω :=
        EReal.coe_toReal hu_lt_top.ne hu_gt_bot.ne'
      rw [supportFun_def]
      refine le_antisymm ?_ ?_
      · refine csSup_le ((X ω).nonempty.image φ) (forall_mem_image.2 fun x hx ↦ ?_)
        rw [← EReal.coe_le_coe_iff, hu_coe]
        refine EReal.le_of_forall_lt_iff_le.mp fun r hr ↦ EReal.coe_le_coe_iff.mpr ?_
        have hpre : (X ω : Set E) ⊆ φ ⁻¹' Set.Iic r := by
          rw [← hg_dense ω]
          refine closure_minimal (Set.range_subset_iff.mpr fun n ↦ ?_)
            (isClosed_Iic.preimage φ.continuous)
          have hlt : ((φ (g n ω) : ℝ) : EReal) < (r : EReal) :=
            (le_iSup (fun m ↦ ((φ (g m ω) : ℝ) : EReal)) n).trans_lt hr
          exact (EReal.coe_lt_coe_iff.mp hlt).le
        exact hpre hx
      · rw [← EReal.coe_le_coe_iff, hu_coe]
        refine iSup_le fun n ↦ EReal.coe_le_coe_iff.mpr ?_
        exact le_csSup ⟨M, hM⟩ ⟨g n ω, hg_mem n ω, rfl⟩
    · have hnbdd_range : ¬ BddAbove (Set.range fun n : ℕ ↦ φ (g n ω)) := by
        rintro ⟨M, hM⟩
        refine hbdd ⟨M, forall_mem_image.2 fun x hx ↦ ?_⟩
        have hpre : (X ω : Set E) ⊆ φ ⁻¹' Set.Iic M := by
          rw [← hg_dense ω]
          exact closure_minimal (Set.range_subset_iff.mpr fun n ↦ hM ⟨n, rfl⟩)
            (isClosed_Iic.preimage φ.continuous)
        exact hpre hx
      have hu_top : u ω = ⊤ := by
        rw [eq_top_iff]
        refine EReal.le_of_forall_lt_iff_le.mp fun r hr ↦ ?_
        rw [not_bddAbove_iff] at hnbdd_range
        obtain ⟨_, ⟨n, rfl⟩, hn⟩ := hnbdd_range r
        have hlt : ((φ (g n ω) : ℝ) : EReal) < (r : EReal) :=
          (le_iSup (fun m ↦ ((φ (g m ω) : ℝ) : EReal)) n).trans_lt hr
        exact absurd (EReal.coe_lt_coe_iff.mp hlt) (not_lt_of_ge hn.le)
      have hnbdd_img : ¬ BddAbove (φ '' (X ω : Set E)) := by
        rintro ⟨M, hM⟩
        refine hnbdd_range ⟨M, forall_mem_range.2 fun n ↦ hM ⟨g n ω, hg_mem n ω, rfl⟩⟩
      rw [supportFun_def, Real.sSup_of_not_bddAbove hnbdd_img, hu_top, EReal.toReal_top]
  rw [hEq]
  exact hu_meas.ereal_toReal

/-- Composition of a $\mathcal{P}'$-measurable set-valued process with `supportFun φ` yields a
predictable real-valued process (`IsPredictableReal`). -/
theorem IsPredictableReal.of_supportFun_previsible {Ω E : Type*} {t₀ T : ℝ}
    {ℱ : Icc t₀ T → MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
    {X : Ω → Icc t₀ T → NonemptyCloseds E}
    (hX : @Measurable (Ω × Icc t₀ T) (NonemptyCloseds E)
      (previsibleRectMeasurableSpace ℱ) (effrosMeasurableSpace E) (Function.uncurry X))
    (φ : StrongDual ℝ E) :
    IsPredictableReal ℱ (fun ω t ↦ supportFun φ (X ω t : Set E)) := by
  let _ : MeasurableSpace (Ω × Icc t₀ T) := previsibleRectMeasurableSpace ℱ
  have hweak : IsWeaklyMeasurable (Function.uncurry X) :=
    (isWeaklyMeasurable_iff_measurable_effros (Function.uncurry X)).mpr hX
  exact measurable_supportFun_of_isWeaklyMeasurable hweak φ

/-- In a separable real normed space with separable dual, every map $g : \alpha \to E$ whose
composition $\varphi \circ g$ is measurable for every $\varphi \in E^*$ is strongly measurable. -/
theorem stronglyMeasurable_of_forall_strongDual {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace.SeparableSpace E]
    [TopologicalSpace.SeparableSpace (StrongDual ℝ E)] [MeasurableSpace E] [BorelSpace E]
    {g : α → E} (hg : ∀ φ : StrongDual ℝ E, Measurable (fun a ↦ φ (g a))) :
    StronglyMeasurable g := by
  classical
  have : SecondCountableTopology E := UniformSpace.secondCountable_of_separable E
  rcases isEmpty_or_nonempty E with _ | _
  · exact (measurable_of_isOpen fun U _ ↦ by
      rw [Set.eq_empty_of_isEmpty U, preimage_empty]; exact MeasurableSet.empty).stronglyMeasurable
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq E
  obtain ⟨ψ, hψ_dense⟩ := TopologicalSpace.exists_dense_seq (StrongDual ℝ E)
  have hclosedBall_eq : ∀ (x₀ : E) (r : ℝ), 0 < r →
      Metric.closedBall x₀ r = ⋂ m : ℕ, {x : E | ψ m (x - x₀) ≤ ‖ψ m‖ * r} := by
    intro x₀ r hr
    ext x
    simp only [Metric.mem_closedBall, dist_eq_norm, mem_iInter, mem_ofPred_eq]
    refine ⟨fun hx m ↦ (le_abs_self _).trans (((ψ m).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left hx (norm_nonneg _))), fun hall ↦ ?_⟩
    by_contra hnot
    rw [not_le] at hnot
    obtain ⟨φ, u, hφB, hφx⟩ := geometric_hahn_banach_closed_point
      (convex_closedBall x₀ r) Metric.isClosed_closedBall
      (by simpa [Metric.mem_closedBall, dist_eq_norm] using hnot.not_ge)
    have hφx₀ : φ x₀ < u := hφB x₀ (Metric.mem_closedBall_self hr.le)
    have hφ_ne : φ ≠ 0 := by rintro rfl; simp at hφx₀ hφx; linarith
    have hφ_pos : 0 < ‖φ‖ := norm_pos_iff.mpr hφ_ne
    have hφ_bound : ‖φ‖ * r ≤ u - φ x₀ := by
      have hsup : sSup (φ '' Metric.closedBall (0 : E) 1) ≤ r⁻¹ * (u - φ x₀) := by
        refine csSup_le ((Metric.nonempty_closedBall.mpr zero_le_one).image φ)
          (forall_mem_image.2 fun z hz ↦ ?_)
        have hmem : x₀ + r • z ∈ Metric.closedBall x₀ r := by
          rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
            Real.norm_of_nonneg hr.le]
          nlinarith [mem_closedBall_zero_iff.mp hz]
        have hlt := hφB (x₀ + r • z) hmem
        rw [map_add, map_smul, smul_eq_mul] at hlt
        rw [le_inv_mul_iff₀ hr, mul_comm r]; linarith
      have hsSup1 : sSup (φ '' Metric.closedBall (0 : E) 1) = ‖φ‖ := by
        refine le_antisymm (csSup_le ((Metric.nonempty_closedBall.mpr zero_le_one).image φ)
          (forall_mem_image.2 fun z hz ↦ (le_abs_self _).trans
            (φ.unit_le_opNorm z (mem_closedBall_zero_iff.mp hz)))) ?_
        rw [← φ.sSup_unitClosedBall_eq_norm]
        refine csSup_le ((Metric.nonempty_closedBall.mpr zero_le_one).image _)
          (forall_mem_image.2 fun z hz ↦ ?_)
        have hneg : -z ∈ Metric.closedBall (0 : E) 1 := by
          simpa [mem_closedBall_zero_iff] using mem_closedBall_zero_iff.mp hz
        rw [Real.norm_eq_abs, abs_le]
        have h1 : φ (-z) ≤ sSup (φ '' Metric.closedBall (0 : E) 1) :=
          le_csSup ⟨‖φ‖, forall_mem_image.2 fun w hw ↦ (le_abs_self _).trans
            (φ.unit_le_opNorm w (mem_closedBall_zero_iff.mp hw))⟩ ⟨-z, hneg, rfl⟩
        exact ⟨by linarith [map_neg φ z],
          le_csSup ⟨‖φ‖, forall_mem_image.2 fun w hw ↦ (le_abs_self _).trans
            (φ.unit_le_opNorm w (mem_closedBall_zero_iff.mp hw))⟩ ⟨z, hz, rfl⟩⟩
      rw [hsSup1, le_inv_mul_iff₀ hr, mul_comm r] at hsup
      linarith
    have hgap : 0 < φ (x - x₀) - ‖φ‖ * r := by
      rw [map_sub]; linarith
    let δ : ℝ := (φ (x - x₀) - ‖φ‖ * r) / (2 * (‖x - x₀‖ + r + 1))
    have hδ : 0 < δ := by positivity
    obtain ⟨m, hm⟩ := hψ_dense.exists_dist_lt φ hδ
    rw [dist_eq_norm] at hm
    have hnorm_diff : ‖ψ m‖ - ‖φ‖ ≤ δ := by
      calc ‖ψ m‖ - ‖φ‖ ≤ ‖ψ m - φ‖ := norm_sub_norm_le (ψ m) φ
        _ = ‖φ - ψ m‖ := norm_sub_rev _ _
        _ ≤ δ := hm.le
    have hval_diff : φ (x - x₀) - ψ m (x - x₀) ≤ δ * ‖x - x₀‖ := by
      calc φ (x - x₀) - ψ m (x - x₀) = (φ - ψ m) (x - x₀) := rfl
        _ ≤ ‖(φ - ψ m) (x - x₀)‖ := le_abs_self _
        _ ≤ ‖φ - ψ m‖ * ‖x - x₀‖ := (φ - ψ m).le_opNorm _
        _ ≤ δ * ‖x - x₀‖ := mul_le_mul_of_nonneg_right hm.le (norm_nonneg _)
    have hcontra : ‖ψ m‖ * r < ψ m (x - x₀) := by
      have h1 : φ (x - x₀) - ‖φ‖ * r = 2 * (δ * ‖x - x₀‖) + 2 * (δ * r) + 2 * δ := by
        have hmul : δ * (2 * (‖x - x₀‖ + r + 1)) = φ (x - x₀) - ‖φ‖ * r :=
          div_mul_cancel₀ _ (by positivity)
        linarith [show δ * (2 * (‖x - x₀‖ + r + 1)) =
          2 * (δ * ‖x - x₀‖) + 2 * (δ * r) + 2 * δ by ring]
      have hnorm_r : ‖ψ m‖ * r - ‖φ‖ * r ≤ δ * r := by
        rw [← sub_mul]
        exact mul_le_mul_of_nonneg_right hnorm_diff hr.le
      have hdx : 0 ≤ δ * ‖x - x₀‖ := mul_nonneg hδ.le (norm_nonneg _)
      have hdr : 0 ≤ δ * r := mul_nonneg hδ.le hr.le
      linarith [hδ]
    linarith [hall m, hcontra]
  have hmeas : Measurable g := by
    refine measurable_of_isOpen fun U hU ↦ ?_
    let I : Set (ℕ × ℚ) := {p | 0 < p.2 ∧ Metric.closedBall (d p.1) (p.2 : ℝ) ⊆ U}
    have hU_eq : U = ⋃ p ∈ I, Metric.closedBall (d p.1) (p.2 : ℝ) := by
      refine Set.Subset.antisymm (fun y hy ↦ ?_) (Set.iUnion₂_subset fun _ hp ↦ hp.2)
      obtain ⟨r, hr0, hr⟩ := Metric.isOpen_iff.mp hU y hy
      obtain ⟨q, hq0, hqr⟩ := exists_rat_btwn (half_pos hr0)
      have hq_pos : (0 : ℝ) < (q : ℝ) := hq0
      obtain ⟨n, hn⟩ := hd.exists_dist_lt y hq_pos
      refine Set.mem_iUnion₂.mpr ⟨(n, q), ⟨Rat.cast_pos.mp hq_pos, fun z hz ↦ hr ?_⟩,
        Metric.mem_closedBall.mpr (by simpa [dist_comm] using hn.le)⟩
      rw [Metric.mem_ball]
      rw [Metric.mem_closedBall] at hz
      calc dist z y ≤ dist z (d n) + dist (d n) y := dist_triangle _ _ _
        _ < (q : ℝ) + (q : ℝ) := add_lt_add_of_le_of_lt hz (by rw [dist_comm]; exact hn)
        _ < r / 2 + r / 2 := add_lt_add hqr hqr
        _ = r := add_halves r
    have hpre : g ⁻¹' U = ⋃ p ∈ I, g ⁻¹' Metric.closedBall (d p.1) (p.2 : ℝ) := by
      rw [hU_eq, preimage_iUnion₂]
    rw [hpre]
    refine MeasurableSet.biUnion (Set.to_countable I) fun p hp ↦ ?_
    rw [hclosedBall_eq (d p.1) (p.2 : ℝ) (Rat.cast_pos.mpr hp.1), preimage_iInter]
    refine MeasurableSet.iInter fun m ↦ ?_
    have hmeas_m : Measurable (fun a : α ↦ ψ m (g a - d p.1)) := by
      have heq : (fun a : α ↦ ψ m (g a - d p.1)) = fun a ↦ ψ m (g a) - ψ m (d p.1) := by
        ext a; exact map_sub (ψ m) (g a) (d p.1)
      rw [heq]
      exact (hg (ψ m)).sub measurable_const
    exact hmeas_m measurableSet_Iic
  exact hmeas.stronglyMeasurable

end SupportFunctionMeasurability

/-! ### Proposition 3.1 and support-function commutation -/

section GrowthSupportAndIntegrability

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {Ω : Type*} {t₀ T : ℝ}

/-- **Proposition 3.1 (part 1)**: For every $\omega \in \Omega$, the trajectory
$t \mapsto G(\omega, t)$ is Borel-weakly measurable on $[t_0, T]$. -/
theorem BirthGrowthModel.isWeaklyMeasurable_G_trajectory (M : BirthGrowthModel E Ω t₀ T) (ω : Ω) :
    IsWeaklyMeasurable (fun t : Icc t₀ T ↦ M.G ω t) := by
  let _ : MeasurableSpace Ω := M.mΩ
  have hcomp : @Measurable (Icc t₀ T) (NonemptyCloseds E) inferInstance (effrosMeasurableSpace E)
      (fun t : Icc t₀ T ↦ M.G ω t) :=
    M.G_previsible.comp (measurable_prod_mk_left_previsibleRect M.ℱ.le ω)
  exact (isWeaklyMeasurable_iff_measurable_effros (fun t : Icc t₀ T ↦ M.G ω t)).mpr hcomp

/-- Every value $G(\omega, t)$ belongs to `boundedConvexCloseds E`. -/
theorem BirthGrowthModel.G_mem_boundedConvexCloseds (M : BirthGrowthModel E Ω t₀ T)
    (ω : Ω) (t : Icc t₀ T) : M.G ω t ∈ boundedConvexCloseds E :=
  ⟨M.isBounded_G ω t, M.G_convex ω t⟩

/-- **Proposition 3.1 (part 2, history $\sigma$-algebra)**: For every $t \in (t_0, T]$, the
set-valued random variable $\omega \mapsto G(\omega, t)$ is $\widetilde{\mathcal{F}}_{t^-}$-weakly
measurable. -/
theorem BirthGrowthModel.isWeaklyMeasurable_G_history (M : BirthGrowthModel E Ω t₀ T)
    {t : Icc t₀ T} (ht : t₀ < (t : ℝ)) :
    @IsWeaklyMeasurable Ω E (historySigmaAlgebra M.ℱ t) _ (fun ω ↦ M.G ω t) := by
  have hcomp : @Measurable Ω (NonemptyCloseds E) (historySigmaAlgebra M.ℱ t)
      (effrosMeasurableSpace E) (fun ω ↦ M.G ω t) :=
    M.G_previsible.comp (measurable_prod_mk_right_historySigmaAlgebra (t := t) ht)
  exact (@isWeaklyMeasurable_iff_measurable_effros Ω E (historySigmaAlgebra M.ℱ t) _
    (fun ω ↦ M.G ω t)).mpr hcomp

/-- **Proposition 3.1 (part 2, adaptedness)**: For every $t \in [t_0, T]$,
$\omega \mapsto G(\omega, t)$ is $\mathcal{F}_t$-weakly measurable. -/
theorem BirthGrowthModel.isWeaklyMeasurable_G_adapted (M : BirthGrowthModel E Ω t₀ T)
    (t : Icc t₀ T) :
    @IsWeaklyMeasurable Ω E (M.ℱ t) _ (fun ω ↦ M.G ω t) := by
  have hcomp : @Measurable Ω (NonemptyCloseds E) (M.ℱ t)
      (effrosMeasurableSpace E) (fun ω ↦ M.G ω t) :=
    M.G_previsible.comp (measurable_prod_mk_right_filtration M.ℱ.mono t)
  exact (@isWeaklyMeasurable_iff_measurable_effros Ω E (M.ℱ t) _ (fun ω ↦ M.G ω t)).mpr hcomp

/-- Extension of $G(\omega, \cdot)$ from $[t_0, T]$ to all of $\mathbb{R}$ by $\{0\}$ outside
$[t_0, T]$. -/
noncomputable def BirthGrowthModel.growthSetReal (M : BirthGrowthModel E Ω t₀ T)
    (ω : Ω) (τ : ℝ) : Set E := by
  classical
  exact if h : τ ∈ Icc t₀ T then (M.G ω ⟨τ, h⟩ : Set E) else {0}

/-- For $\tau \in [t_0, T]$, `M.growthSetReal ω τ = (M.G ω ⟨τ, hτ⟩ : Set E)`. -/
@[simp]
theorem BirthGrowthModel.growthSetReal_of_mem_Icc (M : BirthGrowthModel E Ω t₀ T)
    (ω : Ω) {τ : ℝ} (hτ : τ ∈ Icc t₀ T) :
    M.growthSetReal ω τ = (M.G ω ⟨τ, hτ⟩ : Set E) := by
  classical simp [growthSetReal, hτ]

/-- For every $\omega \in \Omega$ and $\tau \in \mathbb{R}$,
$0 \in \mathrm{growthSetReal}\ M\ \omega\ \tau$. -/
theorem BirthGrowthModel.zero_mem_growthSetReal (M : BirthGrowthModel E Ω t₀ T)
    (ω : Ω) (τ : ℝ) : (0 : E) ∈ M.growthSetReal ω τ := by
  classical
  by_cases hτ : τ ∈ Icc t₀ T
  · simpa [hτ] using M.zero_mem_G ω ⟨τ, hτ⟩
  · simp [growthSetReal, hτ]

/-- For every $\omega \in \Omega$ and $\tau \in \mathbb{R}$, `M.growthSetReal ω τ` is closed. -/
theorem BirthGrowthModel.isClosed_growthSetReal (M : BirthGrowthModel E Ω t₀ T)
    (ω : Ω) (τ : ℝ) : IsClosed (M.growthSetReal ω τ) := by
  classical
  by_cases hτ : τ ∈ Icc t₀ T
  · simpa [hτ] using (M.G ω ⟨τ, hτ⟩).isClosed
  · simp [growthSetReal, hτ]

/-- For every $\omega \in \Omega$ and $\tau \in \mathbb{R}$, `M.growthSetReal ω τ` is nonempty. -/
theorem BirthGrowthModel.nonempty_growthSetReal (M : BirthGrowthModel E Ω t₀ T)
    (ω : Ω) (τ : ℝ) : (M.growthSetReal ω τ).Nonempty :=
  ⟨0, M.zero_mem_growthSetReal ω τ⟩

/-- For every $\omega \in \Omega$ and $\tau \in \mathbb{R}$, `M.growthSetReal ω τ` is convex. -/
theorem BirthGrowthModel.convex_growthSetReal (M : BirthGrowthModel E Ω t₀ T)
    (ω : Ω) (τ : ℝ) : Convex ℝ (M.growthSetReal ω τ) := by
  classical
  by_cases hτ : τ ∈ Icc t₀ T
  · simpa [hτ] using M.G_convex ω ⟨τ, hτ⟩
  · simp [growthSetReal, hτ, convex_singleton]

/-- Boundedness of `M.growthSetReal ω τ`. -/
theorem BirthGrowthModel.isBounded_growthSetReal (M : BirthGrowthModel E Ω t₀ T)
    (ω : Ω) (τ : ℝ) : Bornology.IsBounded (M.growthSetReal ω τ) := by
  classical
  by_cases hτ : τ ∈ Icc t₀ T
  · simpa [hτ] using M.isBounded_G ω ⟨τ, hτ⟩
  · simp [growthSetReal, hτ, Bornology.isBounded_singleton]

/-- For every $\omega \in \Omega$ and $\tau \in \mathbb{R}$,
`hausdorffNorm (M.growthSetReal ω τ) ≤ hausdorffNorm (M.boundSet : Set E)`. -/
theorem BirthGrowthModel.hausdorffNorm_growthSetReal_le (M : BirthGrowthModel E Ω t₀ T)
    (ω : Ω) (τ : ℝ) :
    hausdorffNorm (M.growthSetReal ω τ) ≤ hausdorffNorm (M.boundSet : Set E) := by
  classical
  by_cases hτ : τ ∈ Icc t₀ T
  · simpa [hτ] using M.hausdorffNorm_G_le ω ⟨τ, hτ⟩
  · have hzero : hausdorffNorm ({(0 : E)} : Set E) = 0 := by
      rw [hausdorffNorm_def]
      exact Metric.hausdorffDist_self_zero (s := ({(0 : E)} : Set E))
    simp only [growthSetReal, hτ, ↓reduceDIte, hzero]
    exact hausdorffNorm_nonneg _

/-- For every $\omega \in \Omega$, `M.growthSetReal ω` is Borel-weakly measurable on $\mathbb{R}$.
-/
theorem BirthGrowthModel.isEffrosMeasurable_growthSetReal (M : BirthGrowthModel E Ω t₀ T)
    (ω : Ω) : IsEffrosMeasurable (M.growthSetReal ω) := by
  classical
  intro U hU
  have hsub : IsEffrosMeasurable (fun t : Icc t₀ T ↦ (M.G ω t : Set E)) :=
    M.isWeaklyMeasurable_G_trajectory ω
  have h1 : MeasurableSet (Subtype.val '' {t : Icc t₀ T | ((M.G ω t : Set E) ∩ U).Nonempty}) :=
    (MeasurableEmbedding.subtype_coe measurableSet_Icc).measurableSet_image.mpr (hsub U hU)
  have h2 : MeasurableSet ((Icc t₀ T)ᶜ ∩ {τ : ℝ | (({(0 : E)} : Set E) ∩ U).Nonempty}) :=
    measurableSet_Icc.compl.inter (MeasurableSet.const _)
  have hEq : {τ : ℝ | (M.growthSetReal ω τ ∩ U).Nonempty} =
      (Subtype.val '' {t : Icc t₀ T | ((M.G ω t : Set E) ∩ U).Nonempty}) ∪
        ((Icc t₀ T)ᶜ ∩ {τ : ℝ | (({(0 : E)} : Set E) ∩ U).Nonempty}) := by
    ext τ
    by_cases hτ : τ ∈ Icc t₀ T
    · simp only [mem_Icc] at hτ
      simp [growthSetReal, hτ]
    · simp only [mem_Icc] at hτ
      simp [growthSetReal, hτ]
  rw [SetValuedMap.preimage_def]
  exact hEq ▸ h1.union h2

/-- Packaged `NonemptyCloseds E`-valued version of `growthSetReal` on $\mathbb{R}$. -/
noncomputable def BirthGrowthModel.growthClosedsReal (M : BirthGrowthModel E Ω t₀ T)
    (ω : Ω) (τ : ℝ) : NonemptyCloseds E :=
  ⟨⟨M.growthSetReal ω τ, M.isClosed_growthSetReal ω τ⟩, M.nonempty_growthSetReal ω τ⟩

/-- For every $\omega \in \Omega$, `M.growthClosedsReal ω` is Borel-weakly measurable on
$\mathbb{R}$. -/
theorem BirthGrowthModel.isWeaklyMeasurable_growthClosedsReal (M : BirthGrowthModel E Ω t₀ T)
    (ω : Ω) : IsWeaklyMeasurable (M.growthClosedsReal ω) :=
  M.isEffrosMeasurable_growthSetReal ω

/-- For every $\omega \in \Omega$ and $\varphi \in E^*$,
$\tau \mapsto s(\varphi, G_{\mathbb{R}}(\omega, \tau))$ is Borel measurable on $\mathbb{R}$. -/
theorem BirthGrowthModel.measurable_supportFun_growthSetReal (M : BirthGrowthModel E Ω t₀ T)
    (ω : Ω) (φ : StrongDual ℝ E) :
    Measurable (fun τ : ℝ ↦ supportFun φ (M.growthSetReal ω τ)) := by
  have : SeparableSpace E := M.separableSpace_E
  have : SecondCountableTopology E := UniformSpace.secondCountable_of_separable E
  let _ : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  exact measurable_supportFun_of_isWeaklyMeasurable (M.isWeaklyMeasurable_growthClosedsReal ω) φ

/-- Pointwise bound $|s(\varphi, G_{\mathbb{R}}(\omega, \tau))| \le \|\varphi\| \|K\|_h$. -/
theorem BirthGrowthModel.abs_supportFun_growthSetReal_le (M : BirthGrowthModel E Ω t₀ T)
    (ω : Ω) (φ : StrongDual ℝ E) (τ : ℝ) :
    |supportFun φ (M.growthSetReal ω τ)| ≤ ‖φ‖ * hausdorffNorm (M.boundSet : Set E) := by
  have hbdd := M.isBounded_growthSetReal ω τ
  rw [abs_le]
  refine ⟨?_, supportFun_le φ (M.nonempty_growthSetReal ω τ) fun x hx ↦ ?_⟩
  · have h0 : (0 : ℝ) ≤ supportFun φ (M.growthSetReal ω τ) := by
      simpa using le_supportFun φ hbdd (M.zero_mem_growthSetReal ω τ)
    have hnonneg : 0 ≤ ‖φ‖ * hausdorffNorm (M.boundSet : Set E) :=
      mul_nonneg (norm_nonneg _) (hausdorffNorm_nonneg _)
    linarith
  · exact (le_abs_self _).trans ((φ.le_opNorm x).trans
      (mul_le_mul_of_nonneg_left ((norm_le_hausdorffNorm hbdd hx).trans
        (M.hausdorffNorm_growthSetReal_le ω τ)) (norm_nonneg _)))

omit [CompleteSpace E] in
/-- Helper: given a dense sequence `ψ` in `StrongDual ℝ E`, the normalized sequence
`b n = if ‖ψ n‖ ≤ 1 then ψ n else ‖ψ n‖⁻¹ • ψ n` is dense in `Metric.closedBall 0 1`. -/
private lemma exists_normalized_dense_dual
    [TopologicalSpace.SeparableSpace (StrongDual ℝ E)] :
    ∃ b : ℕ → StrongDual ℝ E, (∀ n, ‖b n‖ ≤ 1) ∧
      ∀ φ ∈ Metric.closedBall (0 : StrongDual ℝ E) 1, ∀ ε > 0, ∃ n : ℕ, ‖φ - b n‖ < ε := by
  obtain ⟨ψ, hψ_dense⟩ := TopologicalSpace.exists_dense_seq (StrongDual ℝ E)
  let b : ℕ → StrongDual ℝ E := fun n ↦ if ‖ψ n‖ ≤ 1 then ψ n else ‖ψ n‖⁻¹ • ψ n
  refine ⟨b, fun n ↦ ?_, fun φ hφ ε hε ↦ ?_⟩
  · dsimp only [b]; split_ifs with h
    · exact h
    · push Not at h
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ (zero_lt_one.trans h).ne']
  · rw [mem_closedBall_zero_iff] at hφ
    obtain ⟨n, hn⟩ := hψ_dense.exists_dist_lt φ (half_pos hε)
    rw [dist_eq_norm] at hn
    refine ⟨n, ?_⟩
    dsimp only [b]; split_ifs with h
    · exact hn.trans (half_lt_self hε)
    · push Not at h
      have hψ_pos : 0 < ‖ψ n‖ := zero_lt_one.trans h
      have hsub_le : ‖ψ n - ‖ψ n‖⁻¹ • ψ n‖ ≤ ‖ψ n‖ - 1 := by
        have heq : ψ n - ‖ψ n‖⁻¹ • ψ n = (1 - ‖ψ n‖⁻¹) • ψ n := by rw [sub_smul, one_smul]
        rw [heq, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr
          (inv_le_one_of_one_le₀ h.le)), sub_mul, one_mul, inv_mul_cancel₀ hψ_pos.ne']
      have hnorm_le : ‖ψ n‖ - 1 ≤ ‖φ - ψ n‖ := by
        have htri : ‖ψ n‖ ≤ ‖φ - ψ n‖ + ‖φ‖ := by
          calc ‖ψ n‖ = ‖φ - (φ - ψ n)‖ := by rw [sub_sub_cancel]
            _ ≤ ‖φ‖ + ‖φ - ψ n‖ := norm_sub_le _ _
            _ = ‖φ - ψ n‖ + ‖φ‖ := add_comm _ _
        linarith
      calc ‖φ - ‖ψ n‖⁻¹ • ψ n‖
          ≤ ‖φ - ψ n‖ + ‖ψ n - ‖ψ n‖⁻¹ • ψ n‖ := by
            simpa [sub_add_sub_cancel] using norm_add_le (φ - ψ n) (ψ n - ‖ψ n‖⁻¹ • ψ n)
        _ ≤ ‖φ - ψ n‖ + (‖ψ n‖ - 1) := add_le_add_right hsub_le ‖φ - ψ n‖
        _ ≤ ‖φ - ψ n‖ + ‖φ - ψ n‖ := add_le_add_right hnorm_le ‖φ - ψ n‖
        _ < ε / 2 + ε / 2 := add_lt_add hn hn
        _ = ε := add_halves ε

omit [CompleteSpace E] in
/-- Helper: `hausdorffNorm A` of a nonempty bounded set bounded by `R` equals the countable
supremum over a dense sequence `b` in the dual unit ball. -/
private lemma hausdorffNorm_eq_iSup_dense_dual
    {A : Set E} (hAne : A.Nonempty) (hAbdd : Bornology.IsBounded A)
    {R : ℝ} (hAR : hausdorffNorm A ≤ R) {b : ℕ → StrongDual ℝ E}
    (hb_norm : ∀ n, ‖b n‖ ≤ 1)
    (hb_dense : ∀ φ ∈ Metric.closedBall (0 : StrongDual ℝ E) 1,
      ∀ ε > 0, ∃ n : ℕ, ‖φ - b n‖ < ε) :
    hausdorffNorm A = (⨆ n : ℕ, ((|supportFun (b n) A| : ℝ) : EReal)).toReal := by
  rw [hausdorffNorm_eq_sSup_supportFun hAne hAbdd]
  set S := sSup ((fun φ : StrongDual ℝ E ↦ |supportFun φ A|) '' Metric.closedBall 0 1)
  have hSbdd' : BddAbove ((fun φ : StrongDual ℝ E ↦ |supportFun φ A|) ''
      Metric.closedBall 0 1) := by
    simpa [supportFun_def] using
      bddAbove_abs_supportFun_sub hAbdd (Bornology.isBounded_singleton (x := (0 : E)))
  set U := ⨆ n : ℕ, ((|supportFun (b n) A| : ℝ) : EReal)
  have hU_le : U ≤ (S : EReal) := iSup_le fun n ↦ EReal.coe_le_coe_iff.mpr
    (le_csSup hSbdd' ⟨b n, mem_closedBall_zero_iff.mpr (hb_norm n), rfl⟩)
  have hU_ge0 : (0 : EReal) ≤ U :=
    (EReal.coe_le_coe_iff.mpr (abs_nonneg _)).trans
      (le_iSup (fun n ↦ ((|supportFun (b n) A| : ℝ) : EReal)) 0)
  have hU_coe : (U.toReal : EReal) = U :=
    EReal.coe_toReal (hU_le.trans_lt (EReal.coe_lt_top S)).ne
      ((EReal.bot_lt_coe 0).trans_le hU_ge0).ne'
  refine le_antisymm ?_ (EReal.coe_le_coe_iff.mp (hU_coe.symm ▸ hU_le))
  refine csSup_le ((Metric.nonempty_closedBall.mpr zero_le_one).image _)
    (forall_mem_image.2 fun φ hφ ↦ le_of_forall_pos_le_add fun ε hε ↦ ?_)
  have hR0 : 0 ≤ R := (hausdorffNorm_nonneg A).trans hAR
  have hRpos : 0 < R + 1 := by linarith
  obtain ⟨n, hn⟩ := hb_dense φ hφ (ε / (R + 1)) (div_pos hε hRpos)
  have hdiff : |supportFun φ A| - |supportFun (b n) A| ≤ ε := by
    have h1 : supportFun φ A ≤ supportFun (b n) A + ‖φ - b n‖ * R := by
      refine supportFun_le φ hAne fun x hx ↦ ?_
      have hbnx : b n x ≤ supportFun (b n) A := le_supportFun (b n) hAbdd hx
      have hsubx : (φ - b n) x ≤ ‖φ - b n‖ * R :=
        (le_abs_self _).trans (((φ - b n).le_opNorm x).trans
          (mul_le_mul_of_nonneg_left ((norm_le_hausdorffNorm hAbdd hx).trans hAR) (norm_nonneg _)))
      have hlin : φ x = b n x + (φ - b n) x := by simp [sub_eq_add_neg]
      linarith
    have h2 : supportFun (b n) A ≤ supportFun φ A + ‖φ - b n‖ * R := by
      refine supportFun_le (b n) hAne fun x hx ↦ ?_
      have hφx : φ x ≤ supportFun φ A := le_supportFun φ hAbdd hx
      have hsubx : (b n - φ) x ≤ ‖φ - b n‖ * R := by
        rw [norm_sub_rev]
        exact (le_abs_self _).trans (((b n - φ).le_opNorm x).trans
          (mul_le_mul_of_nonneg_left ((norm_le_hausdorffNorm hAbdd hx).trans hAR) (norm_nonneg _)))
      have hlin : b n x = φ x + (b n - φ) x := by simp [sub_eq_add_neg]
      linarith
    have habs : |supportFun φ A - supportFun (b n) A| ≤ ‖φ - b n‖ * R :=
      abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    calc |supportFun φ A| - |supportFun (b n) A|
        ≤ |supportFun φ A - supportFun (b n) A| := abs_sub_abs_le_abs_sub _ _
      _ ≤ ‖φ - b n‖ * R := habs
      _ ≤ (ε / (R + 1)) * (R + 1) :=
          mul_le_mul hn.le (by linarith) hR0 (div_pos hε hRpos).le
      _ = ε := div_mul_cancel₀ _ hRpos.ne'
  have hbn_le : |supportFun (b n) A| ≤ U.toReal := by
    rw [← EReal.coe_le_coe_iff, hU_coe]
    exact le_iSup (fun m ↦ ((|supportFun (b m) A| : ℝ) : EReal)) n
  linarith

/-- **Proposition 3.1 (part 3a)**: For every $\omega \in \Omega$, $t \mapsto \|G(\omega, t)\|_h$ is
integrable on $[t_0, T]$ with respect to Lebesgue measure. -/
theorem BirthGrowthModel.integrableOn_hausdorffNorm_G (M : BirthGrowthModel E Ω t₀ T) (ω : Ω) :
    IntegrableOn (fun τ : ℝ ↦ hausdorffNorm (M.growthSetReal ω τ)) (Icc t₀ T) volume := by
  have : SeparableSpace (StrongDual ℝ E) := M.sep_dual
  obtain ⟨b, hb_norm, hb_dense⟩ := exists_normalized_dense_dual (E := E)
  have hnorm_eq : ∀ τ : ℝ, hausdorffNorm (M.growthSetReal ω τ) =
      (⨆ n : ℕ, ((|supportFun (b n) (M.growthSetReal ω τ)| : ℝ) : EReal)).toReal := fun τ ↦
    hausdorffNorm_eq_iSup_dense_dual (M.nonempty_growthSetReal ω τ)
      (M.isBounded_growthSetReal ω τ) (M.hausdorffNorm_growthSetReal_le ω τ) hb_norm hb_dense
  have hmeas : Measurable (fun τ : ℝ ↦ hausdorffNorm (M.growthSetReal ω τ)) := by
    rw [funext hnorm_eq]
    exact (Measurable.iSup fun n ↦
      measurable_coe_real_ereal.comp
        (M.measurable_supportFun_growthSetReal ω (b n)).norm).ereal_toReal
  refine Integrable.mono' (integrableOn_const (hs := measure_Icc_lt_top.ne)
    (C := hausdorffNorm (M.boundSet : Set E))) hmeas.aestronglyMeasurable
    (Eventually.of_forall fun τ ↦ ?_)
  rw [Real.norm_of_nonneg (hausdorffNorm_nonneg _)]
  exact M.hausdorffNorm_growthSetReal_le ω τ

/-- **Proposition 3.1 (part 3b)**: For every $t \in [t_0, T]$, $\omega \mapsto \|G(\omega, t)\|_h$
is $\mathbb{P}$-integrable on $\Omega$. -/
theorem BirthGrowthModel.integrable_hausdorffNorm_G (M : BirthGrowthModel E Ω t₀ T)
    (t : Icc t₀ T) :
    let _ := M.mΩ
    Integrable (fun ω ↦ hausdorffNorm (M.G ω t : Set E)) M.P := by
  let _ : MeasurableSpace Ω := M.mΩ
  have : IsProbabilityMeasure M.P := M.isProbabilityMeasure
  have : SeparableSpace E := M.separableSpace_E
  have : SecondCountableTopology E := UniformSpace.secondCountable_of_separable E
  let _ : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  have : SeparableSpace (StrongDual ℝ E) := M.sep_dual
  have hG_meas : IsWeaklyMeasurable (fun ω ↦ M.G ω t) := fun U hU ↦
    M.ℱ.le t _ (M.isWeaklyMeasurable_G_adapted t U hU)
  obtain ⟨b, hb_norm, hb_dense⟩ := exists_normalized_dense_dual (E := E)
  have hnorm_eq : ∀ ω : Ω, hausdorffNorm (M.G ω t : Set E) =
      (⨆ n : ℕ, ((|supportFun (b n) (M.G ω t : Set E)| : ℝ) : EReal)).toReal := fun ω ↦
    hausdorffNorm_eq_iSup_dense_dual (M.G ω t).nonempty (M.isBounded_G ω t)
      (M.hausdorffNorm_G_le ω t) hb_norm hb_dense
  have hmeas : Measurable (fun ω : Ω ↦ hausdorffNorm (M.G ω t : Set E)) := by
    rw [funext hnorm_eq]
    exact (Measurable.iSup fun n ↦
      measurable_coe_real_ereal.comp
        (measurable_supportFun_of_isWeaklyMeasurable hG_meas (b n)).norm).ereal_toReal
  refine Integrable.mono' (integrable_const (hausdorffNorm (M.boundSet : Set E)))
    hmeas.aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (hausdorffNorm_nonneg _)]
  exact M.hausdorffNorm_G_le ω t

/-- **Support-function commutation with interval Aumann integral** (Theorem 3.2 proof):
for $a \le b$, $\omega \in \Omega$, and $\varphi \in E^*$,
$$s\!\left(\varphi, \int_a^b G(\omega, \tau)\,d\tau\right)
  = \int_a^b s(\varphi, G(\omega, \tau))\,d\tau.$$ -/
theorem BirthGrowthModel.supportFun_intervalAumannIntegral_G (M : BirthGrowthModel E Ω t₀ T)
    (ω : Ω) {a b : ℝ} (hab : a ≤ b) (φ : StrongDual ℝ E) :
    supportFun φ (intervalAumannIntegral (M.growthSetReal ω) a b) =
      ∫ τ in a..b, supportFun φ (M.growthSetReal ω τ) := by
  have : SeparableSpace E := M.separableSpace_E
  have : SecondCountableTopology E := UniformSpace.secondCountable_of_separable E
  let _ : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  have hs_meas : Measurable (fun τ : ℝ ↦ supportFun φ (M.growthSetReal ω τ)) :=
    M.measurable_supportFun_growthSetReal ω φ
  have hs_int : IntervalIntegrable (fun τ : ℝ ↦ supportFun φ (M.growthSetReal ω τ)) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
      (Integrable.mono' (integrableOn_const (hs := measure_Icc_lt_top.ne)
        (C := ‖φ‖ * hausdorffNorm (M.boundSet : Set E)))
        hs_meas.aestronglyMeasurable
        (Eventually.of_forall fun τ ↦ M.abs_supportFun_growthSetReal_le ω φ τ))
  have h0_mem : (0 : E) ∈ intervalAumannIntegral (M.growthSetReal ω) a b := by
    rw [mem_intervalAumannIntegral_iff_intervalIntegral hab]
    exact ⟨0, IntervalIntegrable.zero, fun τ _ ↦ M.zero_mem_growthSetReal ω τ,
      intervalIntegral.integral_zero⟩
  refine le_antisymm ?_ ?_
  · refine supportFun_le φ ⟨0, h0_mem⟩ fun y hy ↦ ?_
    rw [mem_intervalAumannIntegral_iff_intervalIntegral hab] at hy
    obtain ⟨g, hg_int, hg_mem, rfl⟩ := hy
    have hφg_int : IntervalIntegrable (fun τ : ℝ ↦ φ (g τ)) volume a b :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
        (φ.integrable_comp ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp hg_int))
    rw [← φ.intervalIntegral_comp_comm hg_int]
    refine intervalIntegral.integral_mono_on hab hφg_int hs_int fun τ hτ ↦ ?_
    exact le_supportFun φ (M.isBounded_growthSetReal ω τ) (hg_mem τ hτ)
  · rcases eq_or_lt_of_le hab with rfl | hab_lt
    · simp only [intervalIntegral.integral_same]
      have h0le : φ 0 ≤ supportFun φ (intervalAumannIntegral (M.growthSetReal ω) a a) := by
        refine le_csSup ?_ ⟨0, h0_mem, rfl⟩
        refine ⟨0, forall_mem_image.2 fun y hy ↦ ?_⟩
        rw [mem_intervalAumannIntegral_iff_intervalIntegral le_rfl] at hy
        obtain ⟨_, _, _, rfl⟩ := hy
        simp
      simpa using h0le
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨c, hc_meas, hc_mem, hc_dense⟩ :=
        exists_castaing_of_isWeaklyMeasurable (M.isWeaklyMeasurable_growthClosedsReal ω)
      have hba : 0 < b - a := sub_pos.mpr hab_lt
      let δ : ℝ := ε / (b - a)
      have hδ : 0 < δ := div_pos hε hba
      have hex : ∀ τ : ℝ, ∃ n : ℕ,
          supportFun φ (M.growthSetReal ω τ) - δ < φ (c n τ) := fun τ ↦ by
        have hopen : IsOpen {x : E | supportFun φ (M.growthSetReal ω τ) - δ < φ x} :=
          isOpen_lt continuous_const φ.continuous
        have hne : (M.growthSetReal ω τ ∩
            {x : E | supportFun φ (M.growthSetReal ω τ) - δ < φ x}).Nonempty := by
          have hlt : supportFun φ (M.growthSetReal ω τ) - δ <
              sSup (φ '' M.growthSetReal ω τ) := by
            rw [← supportFun_def]; linarith
          obtain ⟨_, ⟨x, hx, rfl⟩, hxlt⟩ := exists_lt_of_lt_csSup
            ((M.nonempty_growthSetReal ω τ).image φ) hlt
          exact ⟨x, hx, hxlt⟩
        have hne' : (closure (Set.range fun n ↦ c n τ) ∩
            {x : E | supportFun φ (M.growthSetReal ω τ) - δ < φ x}).Nonempty := by
          convert hne using 2
          exact hc_dense τ
        rw [closure_inter_open_nonempty_iff hopen] at hne'
        obtain ⟨_, ⟨n, rfl⟩, hn⟩ := hne'
        exact ⟨n, hn⟩
      let N : ℝ → ℕ := fun τ ↦ Nat.find (hex τ)
      have hN_meas : Measurable N := by
        refine measurable_find hex fun n ↦ ?_
        have hmeas_diff : Measurable (fun τ : ℝ ↦
            supportFun φ (M.growthSetReal ω τ) - δ - φ (c n τ)) :=
          (hs_meas.sub measurable_const).sub (φ.continuous.measurable.comp (hc_meas n))
        have hEq : {τ : ℝ | supportFun φ (M.growthSetReal ω τ) - δ < φ (c n τ)} =
            (fun τ : ℝ ↦ supportFun φ (M.growthSetReal ω τ) - δ - φ (c n τ)) ⁻¹' Set.Iio 0 := by
          ext τ; simp
        rw [hEq]
        exact hmeas_diff measurableSet_Iio
      let g : ℝ → E := fun τ ↦ c (N τ) τ
      have hg_meas : Measurable g := by
        refine measurable_of_isOpen fun U hU ↦ ?_
        have hEq : g ⁻¹' U = ⋃ n : ℕ, (N ⁻¹' {n}) ∩ (c n ⁻¹' U) := by
          ext τ
          simp only [g, mem_preimage, mem_iUnion, mem_inter_iff, mem_singleton_iff]
          exact ⟨fun h ↦ ⟨N τ, rfl, h⟩, fun ⟨n, hn, h⟩ ↦ hn ▸ h⟩
        rw [hEq]
        exact MeasurableSet.iUnion fun n ↦
          (hN_meas (measurableSet_singleton n)).inter (hc_meas n hU.measurableSet)
      have hg_mem : ∀ τ : ℝ, g τ ∈ M.growthSetReal ω τ := fun τ ↦ hc_mem (N τ) τ
      have hg_norm_le : ∀ τ : ℝ, ‖g τ‖ ≤ hausdorffNorm (M.boundSet : Set E) := fun τ ↦
        (norm_le_hausdorffNorm (M.isBounded_growthSetReal ω τ) (hg_mem τ)).trans
          (M.hausdorffNorm_growthSetReal_le ω τ)
      have hg_int : IntervalIntegrable g volume a b :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
          (Integrable.mono' (integrableOn_const (hs := measure_Icc_lt_top.ne)
            (C := hausdorffNorm (M.boundSet : Set E))) hg_meas.aestronglyMeasurable
            (Eventually.of_forall fun τ ↦ hg_norm_le τ))
      have hint_mem : (∫ τ in a..b, g τ) ∈ intervalAumannIntegral (M.growthSetReal ω) a b := by
        rw [mem_intervalAumannIntegral_iff_intervalIntegral hab]
        exact ⟨g, hg_int, fun τ _ ↦ hg_mem τ, rfl⟩
      have hφg_int : IntervalIntegrable (fun τ : ℝ ↦ φ (g τ)) volume a b :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
          (φ.integrable_comp ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp hg_int))
      have hmono := intervalIntegral.integral_mono_on hab (hs_int.sub intervalIntegrable_const)
        hφg_int fun τ _ ↦ (Nat.find_spec (hex τ)).le
      rw [intervalIntegral.integral_sub hs_int intervalIntegrable_const,
        intervalIntegral.integral_const, smul_eq_mul,
        show (b - a) * δ = ε by dsimp only [δ]; exact mul_div_cancel₀ ε hba.ne',
        φ.intervalIntegral_comp_comm hg_int] at hmono
      have hbdd_int : BddAbove (φ '' intervalAumannIntegral (M.growthSetReal ω) a b) := by
        refine ⟨‖φ‖ * ((b - a) * hausdorffNorm (M.boundSet : Set E)),
          forall_mem_image.2 fun y hy ↦ ?_⟩
        rw [mem_intervalAumannIntegral_iff_intervalIntegral hab] at hy
        obtain ⟨f, _, hf_mem, rfl⟩ := hy
        have hf_norm : ‖∫ τ in a..b, f τ‖ ≤ (b - a) * hausdorffNorm (M.boundSet : Set E) := by
          refine (intervalIntegral.norm_integral_le_of_norm_le_const
            (C := hausdorffNorm (M.boundSet : Set E)) fun τ hτ ↦ ?_).trans
            (by rw [abs_of_nonneg (sub_nonneg.mpr hab), mul_comm])
          have hτ_Icc : τ ∈ Icc a b := by
            rw [uIoc_of_le hab] at hτ; exact Ioc_subset_Icc_self hτ
          exact (norm_le_hausdorffNorm (M.isBounded_growthSetReal ω τ) (hf_mem τ hτ_Icc)).trans
            (M.hausdorffNorm_growthSetReal_le ω τ)
        exact (le_abs_self _).trans ((φ.le_opNorm _).trans
          (mul_le_mul_of_nonneg_left hf_norm (norm_nonneg _)))
      have hle_sup : φ (∫ τ in a..b, g τ) ≤
          supportFun φ (intervalAumannIntegral (M.growthSetReal ω) a b) := by
        rw [supportFun_def]
        exact le_csSup hbdd_int ⟨∫ τ in a..b, g τ, hint_mem, rfl⟩
      linarith

end GrowthSupportAndIntegrability

/-! ### Initial-endpoint counterexample for history-$\sigma$-algebra measurability -/

section InitialHistoryCounterexample

/-- Premise-faithful counterexample at the initial endpoint $t = t_0$ on $[t_0, T] = [0, 1]$:
there exists a `BirthGrowthModel ℝ Bool 0 1` satisfying all standing assumptions `(A-0)`–`(A-6)`
(with non-degenerate uniform probability $\mathbb{P}(\{\mathrm{true}\}) =
\mathbb{P}(\{\mathrm{false}\}) = 1/2$, strictly expanding nucleation $B_t = [0, t]$, and an
adapted left-continuous growth process $G$) such that at $t = t_0 = 0$,
$\omega \mapsto G(\omega, 0)$ is neither $\widetilde{\mathcal{F}}_{0^-}$-weakly measurable nor
$\mathbb{P}$-almost everywhere equal to any $\widetilde{\mathcal{F}}_{0^-}$-weakly measurable
random closed set. -/
theorem exists_birthGrowthModel_not_isWeaklyMeasurable_G_history_initial :
    ∃ M : BirthGrowthModel ℝ Bool 0 1,
      HasLeftContinuousTrajectories M.G ∧
      @HasLeftContinuousTrajectoriesAE Bool ℝ M.mΩ _ M.P 0 1 M.G ∧
      IsAdaptedSetProcess M.ℱ M.G ∧
      ¬ @IsWeaklyMeasurable Bool ℝ
          (historySigmaAlgebra M.ℱ ⟨0, left_mem_Icc.mpr zero_le_one⟩) _
          (fun ω ↦ M.G ω ⟨0, left_mem_Icc.mpr zero_le_one⟩) ∧
      ¬ ∃ X : Bool → NonemptyCloseds ℝ,
          @IsWeaklyMeasurable Bool ℝ
            (historySigmaAlgebra M.ℱ ⟨0, left_mem_Icc.mpr zero_le_one⟩) _ X ∧
          (∀ᵐ ω ∂M.P, X ω = M.G ω ⟨0, left_mem_Icc.mpr zero_le_one⟩) := by
  let t_init : Icc (0 : ℝ) 1 := ⟨0, left_mem_Icc.mpr zero_le_one⟩
  let t_end : Icc (0 : ℝ) 1 := ⟨1, right_mem_Icc.mpr zero_le_one⟩
  let B₀ : Bool → Icc (0 : ℝ) 1 → NonemptyCloseds ℝ :=
    fun _ t ↦ ⟨⟨Icc (0 : ℝ) t.1, isClosed_Icc⟩, ⟨0, left_mem_Icc.mpr t.2.1⟩⟩
  let I₀ : NonemptyCloseds ℝ := ⟨⟨Icc (0 : ℝ) 1, isClosed_Icc⟩, ⟨0, left_mem_Icc.mpr zero_le_one⟩⟩
  let Z₀ : NonemptyCloseds ℝ := NonemptyCloseds.singleton 0
  let G₀ : Bool → Icc (0 : ℝ) 1 → NonemptyCloseds ℝ := fun ω _ ↦ if ω then I₀ else Z₀
  let ℱ₀ : MeasureTheory.Filtration (Icc (0 : ℝ) 1) (inferInstance : MeasurableSpace Bool) :=
    MeasureTheory.Filtration.const _ (inferInstance : MeasurableSpace Bool) le_rfl
  let P₀ : Measure Bool :=
    (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false
  have hP₀_prob : IsProbabilityMeasure P₀ := by
    refine ⟨?_⟩
    simp [P₀, ENNReal.inv_two_add_inv_two]
  have hP₀_atom : ∀ b : Bool, P₀ {b} ≠ 0 := by
    intro b
    cases b <;> simp [P₀]
  have hG₀_prev : @Measurable (Bool × Icc (0 : ℝ) 1) (NonemptyCloseds ℝ)
      (previsibleRectMeasurableSpace ℱ₀) (effrosMeasurableSpace ℝ) (Function.uncurry G₀) := by
    intro S _
    let A : Set Bool := (fun ω : Bool ↦ if ω then I₀ else Z₀) ⁻¹' S
    have hEq : (Function.uncurry G₀) ⁻¹' S =
        (A ×ˢ ({t_init} : Set (Icc (0 : ℝ) 1))) ∪
          (A ×ˢ (Subtype.val ⁻¹' Ioc (0 : ℝ) 1 : Set (Icc (0 : ℝ) 1))) := by
      ext ⟨ω, t⟩
      simp only [Function.uncurry, G₀, A, mem_preimage, mem_union, mem_prod, mem_singleton_iff,
        mem_Ioc]
      refine ⟨fun hω ↦ ?_, fun h ↦ h.elim And.left And.left⟩
      rcases eq_or_lt_of_le t.2.1 with ht0 | htpos
      · exact Or.inl ⟨hω, Subtype.ext ht0.symm⟩
      · exact Or.inr ⟨hω, htpos, t.2.2⟩
    rw [hEq]
    exact MeasurableSet.union
      (MeasurableSpace.measurableSet_generateFrom
        (Or.inl ⟨left_mem_Icc.mpr zero_le_one, A, trivial, rfl⟩))
      (MeasurableSpace.measurableSet_generateFrom
        (Or.inr ⟨t_init, t_end, A, Subtype.mk_le_mk.mpr zero_le_one, trivial, rfl⟩))
  let M : BirthGrowthModel ℝ Bool 0 1 :=
    { mΩ := inferInstance
      ℱ := ℱ₀
      P := P₀
      t₀_le_T := zero_le_one
      refl_E := fun Φ ↦ ⟨Φ 1, by
        ext ψ
        change ψ (Φ 1) = Φ ψ
        have h1 : ψ (Φ 1) = Φ 1 * ψ 1 := by
          simpa [smul_eq_mul] using map_smul ψ (Φ 1) (1 : ℝ)
        have hψ : ψ = ψ 1 • (1 : StrongDual ℝ ℝ) := by
          refine ContinuousLinearMap.ext fun y ↦ ?_
          have hy := map_smul ψ y (1 : ℝ)
          simp only [smul_eq_mul, mul_one] at hy
          simp only [smul_apply, one_apply_eq_self, smul_eq_mul]
          linarith
        have h2 : Φ ψ = ψ 1 * Φ 1 := by
          conv_lhs => rw [hψ]
          rw [map_smul, smul_eq_mul]
        linarith⟩
      sep_dual := inferInstance
      isProbabilityMeasure := hP₀_prob
      isComplete := ⟨fun _ _ ↦ trivial⟩
      usual := ⟨⟨fun _ _ _ ↦ trivial⟩, fun _ _ ↦ trivial⟩
      B := B₀
      B_adapted := fun _ _ _ ↦ trivial
      B_mono := fun _ {_ _} hst ↦ Icc_subset_Icc_right (Subtype.mk_le_mk.mp hst)
      G := G₀
      zero_mem_G := fun ω _ ↦ by
        cases ω
        · exact mem_singleton 0
        · exact ⟨le_rfl, zero_le_one⟩
      G_convex := fun ω _ ↦ by
        cases ω
        · exact convex_singleton 0
        · exact convex_Icc 0 1
      boundSet := I₀
      isBounded_boundSet := Metric.isBounded_Icc 0 1
      G_le_boundSet := fun ω _ ↦ by
        cases ω
        · exact singleton_subset_iff.mpr ⟨le_rfl, zero_le_one⟩
        · exact Subset.rfl
      G_previsible := hG₀_prev }
  have hnot_meas :
      ¬ @IsWeaklyMeasurable Bool ℝ (historySigmaAlgebra M.ℱ t_init) _
          (fun ω ↦ M.G ω t_init) := by
    intro hmeas
    have hhit : MeasurableSet[historySigmaAlgebra M.ℱ t_init]
        {ω : Bool | ((M.G ω t_init : Set ℝ) ∩ Ioi (0 : ℝ)).Nonempty} :=
      hmeas (Ioi (0 : ℝ)) isOpen_Ioi
    rw [show t_init = ⟨0, left_mem_Icc.mpr zero_le_one⟩ from rfl,
      historySigmaAlgebra_initial zero_le_one M.ℱ] at hhit
    have hset :
        {ω : Bool | ((M.G ω t_init : Set ℝ) ∩ Ioi (0 : ℝ)).Nonempty} = ({true} : Set Bool) := by
      ext ω
      cases ω
      · simp [M, G₀, Z₀]
      · simp only [M, G₀, I₀, ↓reduceIte, mem_ofPred_eq, mem_singleton_iff, iff_true]
        exact ⟨1, ⟨zero_le_one, le_rfl⟩, zero_lt_one⟩
    rw [hset, MeasurableSpace.measurableSet_bot_iff] at hhit
    rcases hhit with hempty | huniv
    · exact notMem_empty true (hempty ▸ mem_singleton true)
    · have hfalse : false ∈ ({true} : Set Bool) := huniv.symm ▸ mem_univ false
      simp at hfalse
  have hcont : HasLeftContinuousTrajectories M.G := by
    intro ω tbar
    have hconst : (fun t : Icc (0 : ℝ) 1 ↦
        Metric.hausdorffEDist (M.G ω t : Set ℝ) (M.G ω tbar : Set ℝ)) = fun _ ↦ 0 := by
      ext t
      exact Metric.hausdorffEDist_self
    rw [hconst]
    exact tendsto_const_nhds
  refine ⟨M, hcont, Eventually.of_forall hcont, fun _ _ _ ↦ trivial, hnot_meas, ?_⟩
  rintro ⟨X, hX_meas, hX_ae⟩
  have hX_eq : X = fun ω ↦ M.G ω t_init := by
    funext ω
    by_contra hne
    have hsub : ({ω} : Set Bool) ⊆ {b : Bool | X b ≠ M.G b t_init} :=
      singleton_subset_iff.mpr hne
    have hzero : M.P {b : Bool | X b ≠ M.G b t_init} = 0 := ae_iff.mp hX_ae
    exact hP₀_atom ω (measure_mono_null hsub hzero)
  exact hnot_meas (hX_eq ▸ hX_meas)

/-- Negation of the unguarded endpoint case $t = t_0$ in the history-$\sigma$-algebra slice claim:
it does not hold for every `BirthGrowthModel ℝ Bool 0 1` and every $t \in [0, 1]$ that
$\omega \mapsto G(\omega, t)$ is $\widetilde{\mathcal{F}}_{t^-}$-weakly measurable (showing that the
strict inequality $t_0 < t$ in `BirthGrowthModel.isWeaklyMeasurable_G_history` is sharp). -/
theorem not_forall_isWeaklyMeasurable_G_history :
    ¬ ∀ (M : BirthGrowthModel ℝ Bool 0 1) (t : Icc (0 : ℝ) 1),
        @IsWeaklyMeasurable Bool ℝ (historySigmaAlgebra M.ℱ t) _ (fun ω ↦ M.G ω t) := by
  intro hall
  obtain ⟨M, -, -, -, hnot, -⟩ := exists_birthGrowthModel_not_isWeaklyMeasurable_G_history_initial
  exact hnot (hall M ⟨0, left_mem_Icc.mpr zero_le_one⟩)

end InitialHistoryCounterexample

end Papers.arxiv_0805_3912
