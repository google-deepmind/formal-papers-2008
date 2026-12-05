module

/- Source paper attribution (adapted work):
Authors: Jun Tanaka, Peter F. McLoughlin.
Title: Construction of A Lattice on the completion space of an algebra and an isomorphism to its
Caratheodory Extension.
Source: arXiv:0806.2940 (https://arxiv.org/abs/0806.2940).
Copyright © 2008 Jun Tanaka and Peter F. McLoughlin.
License: Creative Commons Attribution 3.0 Unported (CC BY 3.0),
https://creativecommons.org/licenses/by/3.0/ (legalcode:
https://creativecommons.org/licenses/by/3.0/legalcode).
Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
Provided "AS IS" without warranties (see CC BY 3.0 Sections 5–6).
No endorsement by the authors or licensor is implied.
See README.md. -/

public import Papers.arxiv_0806_2940.CompletionSpace

/-!
# Isomorphism to the Carathéodory Extension and Complete Heyting Algebra Structure

Formalization of Sections 5–6 (together with the Cauchy-closure measure space $(\widetilde{\mu},
\widetilde{\mathbf{S}})$ cited in Section 1 and the $\sigma$-finite reduction remark) of Jun
Tanaka and Peter F. McLoughlin, *Construction of A Lattice on the completion space of an algebra and
an isomorphism to its Caratheodory Extension* (`arXiv:0806.2940`,
`main.tex`).

## Main declarations (`namespace Papers.arxiv_0806_2940`)

- **Cauchy-closure measure space $(\widetilde{\mu}, \widetilde{\mathbf{S}})$ (Section 1)**:
  `cauchyClosure_isSigmaAlgebra`, `mem_cauchyClosure_iff_caratheodoryMeasurable`, `tildeMu`,
  `tildeMu_eq_tendsto_of_mem`, `tildeMu_isCountablyAdditive`, `tildeMuQuot`, `tildeMuQuot_mk`.
- **Well-definedness of $F$ and isometric isomorphism (Section 5, Lemma 5.1 & Theorem 5.2)**:
  `aeEqByOuterMeasure_of_eq_elementOfSeq`, `limitPointQuotientF`,
  `limitPointQuotientF_eq_orderIsoCauchyClosureQuotient`,
  `limitPointQuotientF_eq_isometryEquivCauchyClosureQuotient`, `surjective_limitPointQuotientF`,
  `exists_limitPointF_aeEq`, `tendsto_measureReal_symmDiff_eq_outerMeasure`,
  `dist_limitPointQuotientF`, `injective_limitPointQuotientF`, `bijective_limitPointQuotientF`,
  `aeEqByOuterMeasure_limitPointF_iff`, `limitPointQuotientF_isometry`, `limitPointIsometryEquiv`.
- **$\sigma$-algebra lattice isomorphism and complete Heyting algebra of countable type (Section 5,
  Theorems 5.3–5.4)**:
  `limitPointF_sup_aeEq`, `limitPointF_compl_aeEq`, `limitPointF_inf_aeEq`,
  `limitPointF_countableJoin_aeEq`, `limitPointQuotientF_sup`, `limitPointQuotientF_compl`,
  `limitPointQuotientF_inf`, `limitPointQuotientF_iSup`,
  `limitPointQuotientF_isSigmaAlgebraLatticeIso`, `limitPointOrderIso`,
  `isCountableTypeCompleteHeytingAlgebra_of_isSigmaAlgebraLatticeIso`,
  `cauchyClosureQuotient_isCompleteHeytingAlgebra`,
  `cauchyClosureQuotient_isCountableTypeCompleteHeytingAlgebra`,
  `completion_isCompleteHeytingAlgebra`, `completion_isCountableTypeCompleteHeytingAlgebra`.
- **Carathéodory extension synthesis and $\sigma$-finite reduction (Section 6)**:
  `toCaratheodoryMeasureAlgebra`, `toCaratheodoryMeasureAlgebra_isometry`,
  `toCaratheodoryMeasureAlgebra_bijective`, `toCaratheodoryMeasureAlgebra_isSigmaAlgebraLatticeIso`,
  `toCaratheodoryMeasureAlgebra_measure_eq`, `completion_isomorphism_caratheodory_conclusion`,
  `IsSigmaFinitePremeasure`, `restrictSetContent`, `outerMeasure_restrictSetContent_eq`,
  `iSup_outerMeasure_restrictSetContent_eq`, `isCaratheodory_iff_forall_restrictSetContent`,
  `mem_cauchyClosure_iff_forall_restrictSetContent`.
- **Joint intended-domain non-vacuity witnesses**:
  `exists_arxiv_0806_2940_witness_real_lebesgue`,
  `exists_arxiv_0806_2940_witness_sigma_finite_nat`.

## Source correspondence

- `main.tex` (`arXiv:0806.2940`, Sections 1, 5, and 6,
  lines 144–146 and 503–613):
  - Section 1 (L144–146): `cauchyClosure_isSigmaAlgebra`,
    `mem_cauchyClosure_iff_caratheodoryMeasurable`, `tildeMu`, `tildeMu_eq_tendsto_of_mem`,
    `tildeMu_isCountablyAdditive`.
  - Lemma 5.1 (L508–525): `aeEqByOuterMeasure_of_eq_elementOfSeq`, `limitPointQuotientF`,
    `limitPointQuotientF_eq_orderIsoCauchyClosureQuotient`.
  - Theorem 5.2 (L532–553): `surjective_limitPointQuotientF`, `exists_limitPointF_aeEq`,
    `tendsto_measureReal_symmDiff_eq_outerMeasure`, `dist_limitPointQuotientF`,
    `injective_limitPointQuotientF`, `bijective_limitPointQuotientF`,
    `aeEqByOuterMeasure_limitPointF_iff`, `limitPointQuotientF_isometry`,
    `limitPointIsometryEquiv`.
  - Theorem 5.3 (L561–599): `limitPointF_sup_aeEq`, `limitPointF_compl_aeEq`,
    `limitPointF_inf_aeEq`, `limitPointF_countableJoin_aeEq`, `limitPointQuotientF_sup`,
    `limitPointQuotientF_compl`, `limitPointQuotientF_inf`, `limitPointQuotientF_iSup`,
    `limitPointQuotientF_isSigmaAlgebraLatticeIso`, `limitPointOrderIso`.
  - Theorem 5.4 (L602–608):
    `isCountableTypeCompleteHeytingAlgebra_of_isSigmaAlgebraLatticeIso`,
    `cauchyClosureQuotient_isCompleteHeytingAlgebra`,
    `cauchyClosureQuotient_isCountableTypeCompleteHeytingAlgebra`,
    `completion_isCompleteHeytingAlgebra`, `completion_isCountableTypeCompleteHeytingAlgebra`.
  - Section 6 (L611–612): `toCaratheodoryMeasureAlgebra`,
    `completion_isomorphism_caratheodory_conclusion`, `IsSigmaFinitePremeasure`,
    `restrictSetContent`, `iSup_outerMeasure_restrictSetContent_eq`,
    `isCaratheodory_iff_forall_restrictSetContent`,
    `mem_cauchyClosure_iff_forall_restrictSetContent`.

## Formalization Notes

See `Papers/arxiv_0806_2940/README.md` (`## Formalization Notes`). In Theorem 5.4 (line 607),
"$\widetilde{\mathbf{S}}$ is a complete Heyting algebra of countable type" refers to the quotient
$\widetilde{\mathbf{S}}/{\sim}$ established in
`cauchyClosureQuotient_isCountableTypeCompleteHeytingAlgebra` (whereas the unquotiented set algebra
$\widetilde{\mathbf{S}}$ need not be closed under uncountable unions).
-/

public section

namespace Papers.arxiv_0806_2940

open scoped ENNReal symmDiff Topology Function
open MeasureTheory Set Filter UniformSpace
open PaperLib PaperLib.MeasureTheory

/-! ### 1. The Cauchy-Closure Measure Space $(\widetilde{\mu}, \widetilde{\mathbf{S}})$ -/

section CauchyClosureMeasureBase

variable {X : Type*} {Ω : Set (Set X)} (hΩ : IsSetAlgebra Ω) (m : AddContent ℝ≥0∞ Ω)

/-- The extended measure $\widetilde{\mu}$ on $\widetilde{\mathbf{S}}$ defined as the restriction of
`m.caratheodoryMeasure` (equivalently `m.outerMeasure hΩ`). -/
@[expose] noncomputable def tildeMu (hm : m.IsCountablyAdditive) : Set X → ℝ≥0∞ :=
  m.caratheodoryMeasure hΩ (hm.isSigmaSubadditive hΩ)

/-- Definitional unfolding of `tildeMu`. -/
lemma tildeMu_def (hm : m.IsCountablyAdditive) :
    (tildeMu hΩ m hm : Set X → ℝ≥0∞) = m.caratheodoryMeasure hΩ (hm.isSigmaSubadditive hΩ) := rfl

end CauchyClosureMeasureBase

section CauchyClosureMeasure

variable {X : Type*} {Ω : Set (Set X)} (hΩ : IsSetAlgebra Ω) (m : AddContent ℝ≥0∞ Ω) [m.IsFinite]

/-- Under countable additivity of $m$, `m.cauchyClosure hΩ` ($\widetilde{\mathbf{S}}$) contains
$\emptyset$ and is closed under complementation and countable unions, hence forms a $\sigma$-algebra
containing $\Omega$. -/
theorem cauchyClosure_isSigmaAlgebra (hm : m.IsCountablyAdditive) :
    Ω ⊆ m.cauchyClosure hΩ ∧ ∅ ∈ m.cauchyClosure hΩ ∧
      (∀ S ∈ m.cauchyClosure hΩ, Sᶜ ∈ m.cauchyClosure hΩ) ∧
      (∀ S : ℕ → Set X, (∀ i, S i ∈ m.cauchyClosure hΩ) →
        (⋃ i, S i) ∈ m.cauchyClosure hΩ) := by
  have hmσ : m.IsSigmaSubadditive := hm.isSigmaSubadditive hΩ
  have halg := AddContent.isSetAlgebra_cauchyClosure hΩ m
  refine ⟨AddContent.subset_cauchyClosure hΩ m, halg.empty_mem, fun _ hS ↦ halg.compl_mem hS,
    fun S hS ↦ ?_⟩
  rw [AddContent.mem_cauchyClosure_iff_isCaratheodory hΩ m hmσ]
  change MeasurableSet[(m.outerMeasure hΩ).caratheodory] (⋃ i, S i)
  refine MeasurableSet.iUnion fun i ↦ ?_
  exact (AddContent.measurableSet_caratheodory_iff_mem_cauchyClosure hΩ m hmσ).mpr (hS i)

/-- Equivalence between membership in $\widetilde{\mathbf{S}}$ and Carathéodory measurability
with respect to `m.outerMeasure hΩ`. -/
theorem mem_cauchyClosure_iff_caratheodoryMeasurable (hm : m.IsCountablyAdditive) {S : Set X} :
    S ∈ m.cauchyClosure hΩ ↔ MeasurableSet[(m.outerMeasure hΩ).caratheodory] S :=
  (AddContent.measurableSet_caratheodory_iff_mem_cauchyClosure hΩ m
    (hm.isSigmaSubadditive hΩ)).symm

/-- On every set $S \in \widetilde{\mathbf{S}}$, $\widetilde{\mu}(S)$ equals `m.outerMeasure hΩ S`
and is the limit of $m(B_n)$ along any approximating $\mu$-Cauchy sequence $(B_n)$. -/
theorem tildeMu_eq_tendsto_of_mem (hm : m.IsCountablyAdditive) {S : Set X}
    (B : ℕ → PremeasureSet hΩ m)
    (hBS : Tendsto (fun n ↦ (m.outerMeasure hΩ ((B n).set ∆ S)).toReal) atTop (𝓝 0)) :
    tildeMu hΩ m hm S = m.outerMeasure hΩ S ∧
      Tendsto (fun n ↦ (m (B n).set).toReal) atTop (𝓝 (tildeMu hΩ m hm S).toReal) := by
  have hmσ := hm.isSigmaSubadditive hΩ
  have h1 : tildeMu hΩ m hm S = m.outerMeasure hΩ S :=
    AddContent.caratheodoryMeasure_apply_eq_outerMeasure hΩ m hmσ S
  refine ⟨h1, h1 ▸ AddContent.tendsto_measure_of_mem_cauchyClosure hΩ m hmσ hBS⟩

/-- $\widetilde{\mu}$ is a finite countably additive measure on the $\sigma$-algebra
$\widetilde{\mathbf{S}}$ extending $m$ on $\Omega$. -/
theorem tildeMu_isCountablyAdditive (hm : m.IsCountablyAdditive) :
    tildeMu hΩ m hm ∅ = 0 ∧ (∀ A ∈ Ω, tildeMu hΩ m hm A = m A) ∧
      (∀ S : ℕ → Set X, (∀ i, S i ∈ m.cauchyClosure hΩ) → Pairwise (Disjoint on S) →
        tildeMu hΩ m hm (⋃ i, S i) = ∑' i, tildeMu hΩ m hm (S i)) ∧
      tildeMu hΩ m hm Set.univ ≠ ∞ := by
  have hmσ := hm.isSigmaSubadditive hΩ
  refine ⟨by simp [tildeMu_def], fun A hA ↦ ?_, fun S hS hd ↦ ?_, fun htop ↦ ?_⟩
  · rw [tildeMu_def, AddContent.caratheodoryMeasure_apply_of_mem hΩ hmσ hA]
  · simp_rw [mem_cauchyClosure_iff_caratheodoryMeasurable hΩ m hm] at hS
    rw [tildeMu_def]
    exact measure_iUnion hd hS
  · rw [tildeMu_def, AddContent.caratheodoryMeasure_apply_of_mem hΩ hmσ hΩ.univ_mem] at htop
    exact AddContent.IsFinite.univ_ne_top htop

/-- Induced real-valued valuation $\widetilde{\mu}_{\sim}$ on the quotient
`m.CauchyClosureQuotient hΩ` ($\widetilde{\mathbf{S}}/{\sim}$). -/
@[expose] noncomputable def tildeMuQuot (_hm : m.IsCountablyAdditive)
    (q : m.CauchyClosureQuotient hΩ) : ℝ :=
  @dist (m.CauchyClosureQuotient hΩ)
    (AddContent.CauchyClosureQuotient.instMetricSpace hΩ m).toDist q ⊥

/-- Definitional unfolding of `tildeMuQuot`. -/
lemma tildeMuQuot_def (hm : m.IsCountablyAdditive) (q : m.CauchyClosureQuotient hΩ) :
    tildeMuQuot hΩ m hm q =
      @dist (m.CauchyClosureQuotient hΩ)
        (AddContent.CauchyClosureQuotient.instMetricSpace hΩ m).toDist q ⊥ := rfl

/-- Evaluating `tildeMuQuot` on a quotient class $[S]$ recovers
$(\widetilde{\mu}(S)).\mathrm{toReal}$. -/
@[simp, grind =]
theorem tildeMuQuot_mk (hm : m.IsCountablyAdditive) {S : Set X} (hS : S ∈ m.cauchyClosure hΩ) :
    tildeMuQuot hΩ m hm (AddContent.CauchyClosureQuotient.mk hΩ m S hS) =
      (tildeMu hΩ m hm S).toReal := by
  rw [tildeMuQuot_def, show (⊥ : m.CauchyClosureQuotient hΩ) =
    AddContent.CauchyClosureQuotient.mk hΩ m ∅ (AddContent.subset_cauchyClosure hΩ m hΩ.empty_mem)
      from rfl,
    AddContent.CauchyClosureQuotient.dist_mk_mk, ← Set.bot_eq_empty, symmDiff_bot]
  simp only [tildeMu_def, AddContent.caratheodoryMeasure_apply_eq_outerMeasure]

end CauchyClosureMeasure

/-! ### 2. Well-Definedness of $F$ and Isometry Theorem -/

section WellDefinedAndIsometry

variable {X : Type*} {Ω : Set (Set X)} (hΩ : IsSetAlgebra Ω) (m : AddContent ℝ≥0∞ Ω) [m.IsFinite]

/-- Well-definedness of the limit-point map: if $\overline{\{A_n\}} = \overline{\{B_n\}}$ in
`MeasureTheory.PremeasureCompletion hΩ m` and $m^*(A_n \triangle A) \to 0$,
$m^*(B_n \triangle B) \to 0$, then $A = B\text{ a.e.}$ (`AeEqByOuterMeasure`). -/
theorem aeEqByOuterMeasure_of_eq_elementOfSeq (hm : m.IsCountablyAdditive)
    {A_seq B_seq : ℕ → PremeasureSet hΩ m} (hAc : CauchySeq A_seq) (hBc : CauchySeq B_seq)
    (h_eq : elementOfSeq hΩ m A_seq hAc = elementOfSeq hΩ m B_seq hBc) {A B : Set X}
    (hAA : Tendsto (fun n ↦ (m.outerMeasure hΩ ((A_seq n).set ∆ A)).toReal) atTop (𝓝 0))
    (hBB : Tendsto (fun n ↦ (m.outerMeasure hΩ ((B_seq n).set ∆ B)).toReal) atTop (𝓝 0)) :
    AeEqByOuterMeasure hΩ m A B := by
  have hmσ := hm.isSigmaSubadditive hΩ
  have hAB_seq : Tendsto (fun n ↦ dist (A_seq n) (B_seq n)) atTop (𝓝 0) :=
    (UniformSpace.Completion.ofCauchySeq_eq_iff A_seq hAc B_seq hBc).mp h_eq
  have h_tri_lim : Tendsto (fun n ↦
      ((m.outerMeasure hΩ (A ∆ (A_seq n).set)).toReal + dist (A_seq n) (B_seq n)) +
        (m.outerMeasure hΩ ((B_seq n).set ∆ B)).toReal) atTop (𝓝 0) := by
    have hAA' :
        Tendsto (fun n ↦ (m.outerMeasure hΩ (A ∆ (A_seq n).set)).toReal) atTop (𝓝 0) := by
      simpa only [symmDiff_comm] using hAA
    simpa using (hAA'.add hAB_seq).add hBB
  have h_zero : (m.outerMeasure hΩ (A ∆ B)).toReal = 0 := by
    refine le_antisymm (ge_of_tendsto h_tri_lim (Eventually.of_forall fun n ↦ ?_))
      ENNReal.toReal_nonneg
    have hsub : A ∆ B ⊆ (A ∆ (A_seq n).set) ∪ (((A_seq n).set ∆ (B_seq n).set) ∪
        ((B_seq n).set ∆ B)) := fun x hx ↦
      (symmDiff_triangle A (A_seq n).set B hx).elim Or.inl fun h ↦
        Or.inr (symmDiff_triangle (A_seq n).set (B_seq n).set B h)
    have houter : m.outerMeasure hΩ (A ∆ B) ≤ m.outerMeasure hΩ (A ∆ (A_seq n).set) +
        (m.outerMeasure hΩ ((A_seq n).set ∆ (B_seq n).set) +
          m.outerMeasure hΩ ((B_seq n).set ∆ B)) :=
      ((m.outerMeasure hΩ).mono hsub).trans
        ((measure_union_le (μ := m.outerMeasure hΩ) _ _).trans
          (add_le_add le_rfl (measure_union_le (μ := m.outerMeasure hΩ) _ _)))
    have hne : m.outerMeasure hΩ ((A_seq n).set ∆ (B_seq n).set) +
        m.outerMeasure hΩ ((B_seq n).set ∆ B) ≠ ∞ :=
      ENNReal.add_ne_top.mpr ⟨AddContent.outerMeasure_ne_top hΩ m _,
        AddContent.outerMeasure_ne_top hΩ m _⟩
    have h1 := ENNReal.toReal_le_add houter (AddContent.outerMeasure_ne_top hΩ m _) hne
    have h2 := ENNReal.toReal_add
      (AddContent.outerMeasure_ne_top hΩ m ((A_seq n).set ∆ (B_seq n).set))
      (AddContent.outerMeasure_ne_top hΩ m ((B_seq n).set ∆ B))
    rw [h2, ← PremeasureSet.dist_eq_outerMeasure_symmDiff hmσ] at h1
    linarith
  rw [aeEqByOuterMeasure_iff, ← ENNReal.ofReal_toReal (AddContent.outerMeasure_ne_top hΩ m _),
    h_zero, ENNReal.ofReal_zero]

/-- The induced quotient map $F_{\sim} : \overline{\Omega} \to \widetilde{\mathbf{S}}/{\sim}$
sending $E$ to the null-equivalence class of `limitPointF hΩ m hm E`. -/
@[expose] noncomputable def limitPointQuotientF (hm : m.IsCountablyAdditive)
    (E : PremeasureCompletion hΩ m) : m.CauchyClosureQuotient hΩ :=
  AddContent.CauchyClosureQuotient.mk hΩ m (limitPointF hΩ m hm E)
    (limitPointF_mem_cauchyClosure hΩ m hm E)

/-- Definitional unfolding of `limitPointQuotientF`. -/
lemma limitPointQuotientF_def (hm : m.IsCountablyAdditive) (E : PremeasureCompletion hΩ m) :
    limitPointQuotientF hΩ m hm E =
      AddContent.CauchyClosureQuotient.mk hΩ m (limitPointF hΩ m hm E)
        (limitPointF_mem_cauchyClosure hΩ m hm E) := rfl

/-- `limitPointQuotientF` agrees pointwise with
`MeasureTheory.PremeasureCompletion.orderIsoCauchyClosureQuotient`. -/
theorem limitPointQuotientF_eq_orderIsoCauchyClosureQuotient (hm : m.IsCountablyAdditive)
    (E : PremeasureCompletion hΩ m) :
    limitPointQuotientF hΩ m hm E =
      PremeasureCompletion.orderIsoCauchyClosureQuotient hΩ m (hm.isSigmaSubadditive hΩ) E :=
  cauchyClosureQuotient_mk_limitPointF hΩ m hm E

/-- `limitPointQuotientF` agrees pointwise with
`MeasureTheory.PremeasureCompletion.isometryEquivCauchyClosureQuotient`. -/
theorem limitPointQuotientF_eq_isometryEquivCauchyClosureQuotient (hm : m.IsCountablyAdditive)
    (E : PremeasureCompletion hΩ m) :
    limitPointQuotientF hΩ m hm E =
      PremeasureCompletion.isometryEquivCauchyClosureQuotient hΩ m
        (hm.isSigmaSubadditive hΩ) E := by
  rw [limitPointQuotientF_eq_orderIsoCauchyClosureQuotient]
  rfl

/-- Evaluating `limitPointQuotientF` on an embedded element $A \in \Omega$ yields $[A]$. -/
@[simp, grind =]
theorem limitPointQuotientF_coe (hm : m.IsCountablyAdditive) (A : PremeasureSet hΩ m) :
    limitPointQuotientF hΩ m hm (A : PremeasureCompletion hΩ m) =
      AddContent.CauchyClosureQuotient.mk hΩ m A.set
        (AddContent.subset_cauchyClosure hΩ m A.mem) := by
  rw [limitPointQuotientF_eq_orderIsoCauchyClosureQuotient,
    PremeasureCompletion.orderIsoCauchyClosureQuotient_apply_coe]

/-- Evaluating `limitPointQuotientF` on `elementOfSet hΩ m A` yields $[A]$. -/
@[simp, grind =]
theorem limitPointQuotientF_elementOfSet (hm : m.IsCountablyAdditive) (A : PremeasureSet hΩ m) :
    limitPointQuotientF hΩ m hm (elementOfSet hΩ m A) =
      AddContent.CauchyClosureQuotient.mk hΩ m A.set
        (AddContent.subset_cauchyClosure hΩ m A.mem) := by
  rw [elementOfSet_def, limitPointQuotientF_coe]

/-- Every set $S \in \widetilde{\mathbf{S}}$ is approximated by a Cauchy sequence representing an
element $E \in \overline{\Omega}$ such that $F(E) = S$ a.e. -/
theorem exists_limitPointF_aeEq (hm : m.IsCountablyAdditive) {S : Set X}
    (hS : S ∈ m.cauchyClosure hΩ) :
    ∃ E : PremeasureCompletion hΩ m, AeEqByOuterMeasure hΩ m (limitPointF hΩ m hm E) S := by
  obtain ⟨B, hBc, hBS⟩ := (AddContent.mem_cauchyClosure_iff hΩ m).mp hS
  refine ⟨elementOfSeq hΩ m B hBc, ?_⟩
  exact aeEqByOuterMeasure_limitPointF_of_tendsto hΩ m hm hBc rfl hBS

/-- Surjectivity of `limitPointQuotientF` onto $\widetilde{\mathbf{S}}/{\sim}$. -/
theorem surjective_limitPointQuotientF (hm : m.IsCountablyAdditive) :
    Function.Surjective (limitPointQuotientF hΩ m hm) := by
  intro q
  induction q using AddContent.CauchyClosureQuotient.ind with | _ S hS =>
  obtain ⟨E, hES⟩ := exists_limitPointF_aeEq hΩ m hm hS
  refine ⟨E, ?_⟩
  rw [limitPointQuotientF_def, AddContent.CauchyClosureQuotient.mk_eq_mk_iff]
  exact hES

/-- If $(A_n)$ and $(B_n)$ represent $E_1$ and $E_2$ with outer-measure limits $A$ and $B$, then
$\lim_{n \to \infty} m(A_n \triangle B_n).\mathrm{toReal} = m^*(A \triangle B).\mathrm{toReal}$. -/
theorem tendsto_measureReal_symmDiff_eq_outerMeasure (hm : m.IsCountablyAdditive)
    {A_seq B_seq : ℕ → PremeasureSet hΩ m} (_hAc : CauchySeq A_seq) (_hBc : CauchySeq B_seq)
    {A B : Set X}
    (hAA : Tendsto (fun n ↦ (m.outerMeasure hΩ ((A_seq n).set ∆ A)).toReal) atTop (𝓝 0))
    (hBB : Tendsto (fun n ↦ (m.outerMeasure hΩ ((B_seq n).set ∆ B)).toReal) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (m ((A_seq n).set ∆ (B_seq n).set)).toReal) atTop
      (𝓝 (m.outerMeasure hΩ (A ∆ B)).toReal) := by
  have hmσ := hm.isSigmaSubadditive hΩ
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_) (by simpa using hAA.add hBB)
  have hAB_mem : (A_seq n).set ∆ (B_seq n).set ∈ Ω :=
    hΩ.union_mem (hΩ.sdiff_mem (A_seq n).mem (B_seq n).mem)
      (hΩ.sdiff_mem (B_seq n).mem (A_seq n).mem)
  rw [Real.dist_eq]
  have h1 : (m ((A_seq n).set ∆ (B_seq n).set)).toReal - (m.outerMeasure hΩ (A ∆ B)).toReal ≤
      (m.outerMeasure hΩ ((A_seq n).set ∆ A)).toReal +
        (m.outerMeasure hΩ ((B_seq n).set ∆ B)).toReal := by
    have hsub : (A_seq n).set ∆ (B_seq n).set ⊆
        ((A_seq n).set ∆ A) ∪ ((A ∆ B) ∪ ((B_seq n).set ∆ B)) := by
      intro x hx
      rcases symmDiff_triangle (A_seq n).set A (B_seq n).set hx with h | h
      · exact Or.inl h
      · rcases symmDiff_triangle A B (B_seq n).set h with h' | h'
        · exact Or.inr (Or.inl h')
        · rw [symmDiff_comm] at h'; exact Or.inr (Or.inr h')
    have houter : m ((A_seq n).set ∆ (B_seq n).set) ≤ m.outerMeasure hΩ ((A_seq n).set ∆ A) +
        (m.outerMeasure hΩ (A ∆ B) + m.outerMeasure hΩ ((B_seq n).set ∆ B)) := by
      rw [← AddContent.outerMeasure_apply_of_mem hΩ hmσ hAB_mem]
      exact ((m.outerMeasure hΩ).mono hsub).trans
        ((measure_union_le (μ := m.outerMeasure hΩ) _ _).trans
          (add_le_add le_rfl (measure_union_le (μ := m.outerMeasure hΩ) _ _)))
    have hne : m.outerMeasure hΩ (A ∆ B) + m.outerMeasure hΩ ((B_seq n).set ∆ B) ≠ ∞ :=
      ENNReal.add_ne_top.mpr ⟨AddContent.outerMeasure_ne_top hΩ m _,
        AddContent.outerMeasure_ne_top hΩ m _⟩
    have hle := ENNReal.toReal_le_add houter (AddContent.outerMeasure_ne_top hΩ m _) hne
    rw [ENNReal.toReal_add (AddContent.outerMeasure_ne_top hΩ m _)
      (AddContent.outerMeasure_ne_top hΩ m _)] at hle
    linarith
  have h2 : (m.outerMeasure hΩ (A ∆ B)).toReal - (m ((A_seq n).set ∆ (B_seq n).set)).toReal ≤
      (m.outerMeasure hΩ ((A_seq n).set ∆ A)).toReal +
        (m.outerMeasure hΩ ((B_seq n).set ∆ B)).toReal := by
    have hsub : A ∆ B ⊆
        ((A_seq n).set ∆ A) ∪ (((A_seq n).set ∆ (B_seq n).set) ∪ ((B_seq n).set ∆ B)) := by
      intro x hx
      rcases symmDiff_triangle A (A_seq n).set B hx with h | h
      · rw [symmDiff_comm] at h; exact Or.inl h
      · rcases symmDiff_triangle (A_seq n).set (B_seq n).set B h with h' | h'
        · exact Or.inr (Or.inl h')
        · exact Or.inr (Or.inr h')
    have houter : m.outerMeasure hΩ (A ∆ B) ≤ m.outerMeasure hΩ ((A_seq n).set ∆ A) +
        (m ((A_seq n).set ∆ (B_seq n).set) + m.outerMeasure hΩ ((B_seq n).set ∆ B)) := by
      rw [← AddContent.outerMeasure_apply_of_mem hΩ hmσ hAB_mem]
      exact ((m.outerMeasure hΩ).mono hsub).trans
        ((measure_union_le (μ := m.outerMeasure hΩ) _ _).trans
          (add_le_add le_rfl (measure_union_le (μ := m.outerMeasure hΩ) _ _)))
    have hne : m ((A_seq n).set ∆ (B_seq n).set) + m.outerMeasure hΩ ((B_seq n).set ∆ B) ≠ ∞ :=
      ENNReal.add_ne_top.mpr ⟨AddContent.IsFinite.ne_top_of_mem hΩ hAB_mem,
        AddContent.outerMeasure_ne_top hΩ m _⟩
    have hle := ENNReal.toReal_le_add houter (AddContent.outerMeasure_ne_top hΩ m _) hne
    rw [ENNReal.toReal_add (AddContent.IsFinite.ne_top_of_mem hΩ hAB_mem)
      (AddContent.outerMeasure_ne_top hΩ m _)] at hle
    linarith
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Distance preservation for `limitPointQuotientF` between
`MeasureTheory.PremeasureCompletion hΩ m` and `m.CauchyClosureQuotient hΩ`. -/
theorem dist_limitPointQuotientF (hm : m.IsCountablyAdditive)
    (E₁ E₂ : PremeasureCompletion hΩ m) :
    @dist (m.CauchyClosureQuotient hΩ)
        (AddContent.CauchyClosureQuotient.instMetricSpace hΩ m).toDist
        (limitPointQuotientF hΩ m hm E₁) (limitPointQuotientF hΩ m hm E₂) = dist E₁ E₂ ∧
      (m.outerMeasure hΩ (limitPointF hΩ m hm E₁ ∆ limitPointF hΩ m hm E₂)).toReal =
        dist E₁ E₂ := by
  have hiso : @dist (m.CauchyClosureQuotient hΩ)
        (AddContent.CauchyClosureQuotient.instMetricSpace hΩ m).toDist
        (limitPointQuotientF hΩ m hm E₁) (limitPointQuotientF hΩ m hm E₂) = dist E₁ E₂ := by
    rw [limitPointQuotientF_eq_isometryEquivCauchyClosureQuotient,
      limitPointQuotientF_eq_isometryEquivCauchyClosureQuotient]
    exact (PremeasureCompletion.isometryEquivCauchyClosureQuotient hΩ m
      (hm.isSigmaSubadditive hΩ)).dist_eq E₁ E₂
  refine ⟨hiso, ?_⟩
  rw [← hiso, limitPointQuotientF_def, limitPointQuotientF_def,
    AddContent.CauchyClosureQuotient.dist_mk_mk]

/-- `limitPointQuotientF` is an isometry $\overline{\Omega} \to
\widetilde{\mathbf{S}}/{\sim}$. -/
theorem limitPointQuotientF_isometry (hm : m.IsCountablyAdditive) :
    @Isometry (PremeasureCompletion hΩ m) (m.CauchyClosureQuotient hΩ) _
      (AddContent.CauchyClosureQuotient.instEMetricSpace hΩ m).toPseudoEMetricSpace
      (limitPointQuotientF hΩ m hm) :=
  Isometry.of_dist_eq fun E₁ E₂ ↦ (dist_limitPointQuotientF hΩ m hm E₁ E₂).1

/-- Injectivity of `limitPointQuotientF` (and equivalence of $F(E_1) = F(E_2)$ a.e.
with $E_1 = E_2$). -/
theorem injective_limitPointQuotientF (hm : m.IsCountablyAdditive) :
    Function.Injective (limitPointQuotientF hΩ m hm) :=
  (limitPointQuotientF_isometry hΩ m hm).injective

/-- Characterization of $F(E_1) = F(E_2)\text{ a.e.}$ (`AeEqByOuterMeasure`): $E_1 = E_2$ in
`MeasureTheory.PremeasureCompletion hΩ m`. -/
theorem aeEqByOuterMeasure_limitPointF_iff (hm : m.IsCountablyAdditive)
    {E₁ E₂ : PremeasureCompletion hΩ m} :
    AeEqByOuterMeasure hΩ m (limitPointF hΩ m hm E₁) (limitPointF hΩ m hm E₂) ↔ E₁ = E₂ := by
  have hq : limitPointQuotientF hΩ m hm E₁ = limitPointQuotientF hΩ m hm E₂ ↔
      AeEqByOuterMeasure hΩ m (limitPointF hΩ m hm E₁) (limitPointF hΩ m hm E₂) := by
    rw [limitPointQuotientF_def, limitPointQuotientF_def,
      AddContent.CauchyClosureQuotient.mk_eq_mk_iff, aeEqByOuterMeasure_iff]
  rw [← hq]
  exact (injective_limitPointQuotientF hΩ m hm).eq_iff

/-- Bijectivity of `limitPointQuotientF`. -/
theorem bijective_limitPointQuotientF (hm : m.IsCountablyAdditive) :
    Function.Bijective (limitPointQuotientF hΩ m hm) :=
  ⟨injective_limitPointQuotientF hΩ m hm, surjective_limitPointQuotientF hΩ m hm⟩

/-- Bundled isometric equivalence $F_{\sim} : \overline{\Omega} \simeq_i
\widetilde{\mathbf{S}}/{\sim}$. -/
@[expose] noncomputable def limitPointIsometryEquiv (hm : m.IsCountablyAdditive) :
    PremeasureCompletion hΩ m ≃ᵢ m.CauchyClosureQuotient hΩ where
  toEquiv := Equiv.ofBijective (limitPointQuotientF hΩ m hm)
    (bijective_limitPointQuotientF hΩ m hm)
  isometry_toFun := limitPointQuotientF_isometry hΩ m hm

/-- Definitional unfolding of `limitPointIsometryEquiv`. -/
lemma limitPointIsometryEquiv_def (hm : m.IsCountablyAdditive) :
    (limitPointIsometryEquiv hΩ m hm :
      PremeasureCompletion hΩ m → m.CauchyClosureQuotient hΩ) =
      limitPointQuotientF hΩ m hm := rfl

/-- Evaluating `limitPointIsometryEquiv` returns `limitPointQuotientF`. -/
@[simp, grind =]
lemma limitPointIsometryEquiv_apply (hm : m.IsCountablyAdditive) (E : PremeasureCompletion hΩ m) :
    limitPointIsometryEquiv hΩ m hm E = limitPointQuotientF hΩ m hm E := rfl

end WellDefinedAndIsometry

/-! ### 3. $\sigma$-Algebra Lattice Isomorphism and Complete Heyting Algebra of Countable Type -/

section LatticeIsoAndCHA

variable {X : Type*} {Ω : Set (Set X)} (hΩ : IsSetAlgebra Ω) (m : AddContent ℝ≥0∞ Ω) [m.IsFinite]

/-- Preservation of binary joins up to outer-measure null equivalence:
$F(E_1 \sqcup E_2) = F(E_1) \cup F(E_2)\text{ a.e.}$ -/
theorem limitPointF_sup_aeEq (hm : m.IsCountablyAdditive) (E₁ E₂ : PremeasureCompletion hΩ m) :
    AeEqByOuterMeasure hΩ m (limitPointF hΩ m hm (E₁ ⊔ E₂))
      (limitPointF hΩ m hm E₁ ∪ limitPointF hΩ m hm E₂) := by
  have hmσ := hm.isSigmaSubadditive hΩ
  let e := PremeasureCompletion.orderIsoCauchyClosureQuotient hΩ m hmσ
  have hsup : e (E₁ ⊔ E₂) = e E₁ ⊔ e E₂ := OrderIso.map_sup e E₁ E₂
  rw [← limitPointQuotientF_eq_orderIsoCauchyClosureQuotient,
    ← limitPointQuotientF_eq_orderIsoCauchyClosureQuotient,
    ← limitPointQuotientF_eq_orderIsoCauchyClosureQuotient,
    limitPointQuotientF_def, limitPointQuotientF_def, limitPointQuotientF_def,
    ← AddContent.CauchyClosureQuotient.mk_union,
    AddContent.CauchyClosureQuotient.mk_eq_mk_iff] at hsup
  exact hsup

/-- Preservation of complements up to outer-measure null equivalence:
$F(E^c) = F(E)^c\text{ a.e.}$ -/
theorem limitPointF_compl_aeEq (hm : m.IsCountablyAdditive) (E : PremeasureCompletion hΩ m) :
    AeEqByOuterMeasure hΩ m (limitPointF hΩ m hm Eᶜ) (limitPointF hΩ m hm E)ᶜ := by
  have hmσ := hm.isSigmaSubadditive hΩ
  let e := PremeasureCompletion.orderIsoCauchyClosureQuotient hΩ m hmσ
  have hcompl : e Eᶜ = (e E)ᶜ := map_compl' e E
  rw [← limitPointQuotientF_eq_orderIsoCauchyClosureQuotient,
    ← limitPointQuotientF_eq_orderIsoCauchyClosureQuotient,
    limitPointQuotientF_def, limitPointQuotientF_def,
    ← AddContent.CauchyClosureQuotient.mk_compl,
    AddContent.CauchyClosureQuotient.mk_eq_mk_iff] at hcompl
  exact hcompl

/-- Preservation of binary meets up to outer-measure null equivalence:
$F(E_1 \sqcap E_2) = F(E_1) \cap F(E_2)\text{ a.e.}$ -/
theorem limitPointF_inf_aeEq (hm : m.IsCountablyAdditive) (E₁ E₂ : PremeasureCompletion hΩ m) :
    AeEqByOuterMeasure hΩ m (limitPointF hΩ m hm (E₁ ⊓ E₂))
      (limitPointF hΩ m hm E₁ ∩ limitPointF hΩ m hm E₂) := by
  have hmσ := hm.isSigmaSubadditive hΩ
  let e := PremeasureCompletion.orderIsoCauchyClosureQuotient hΩ m hmσ
  have hinf : e (E₁ ⊓ E₂) = e E₁ ⊓ e E₂ := OrderIso.map_inf e E₁ E₂
  rw [← limitPointQuotientF_eq_orderIsoCauchyClosureQuotient,
    ← limitPointQuotientF_eq_orderIsoCauchyClosureQuotient,
    ← limitPointQuotientF_eq_orderIsoCauchyClosureQuotient,
    limitPointQuotientF_def, limitPointQuotientF_def, limitPointQuotientF_def,
    ← AddContent.CauchyClosureQuotient.mk_inter,
    AddContent.CauchyClosureQuotient.mk_eq_mk_iff] at hinf
  exact hinf

/-- Preservation of countable joins up to outer-measure null equivalence:
$F\bigl(\bigvee_{i=0}^\infty E_i\bigr) = \bigcup_{i=0}^\infty F(E_i)\text{ a.e.}$ -/
theorem limitPointF_countableJoin_aeEq (hm : m.IsCountablyAdditive)
    (E : ℕ → PremeasureCompletion hΩ m) :
    AeEqByOuterMeasure hΩ m (limitPointF hΩ m hm (countableJoin hΩ m hm E))
      (⋃ i, limitPointF hΩ m hm (E i)) := by
  have hB : ∀ i, ∃ B : ℕ → PremeasureSet hΩ m,
      ∃ hBc : CauchySeq B, elementOfSeq hΩ m B hBc = E i ∧
        Tendsto (fun n ↦ (m.outerMeasure hΩ ((B n).set ∆ limitPointF hΩ m hm (E i))).toReal)
          atTop (𝓝 0) := fun i ↦ by
    obtain ⟨B, hBc, hBE⟩ := UniformSpace.Completion.exists_cauchySeq (E i)
    refine ⟨B, hBc, hBE.symm, ?_⟩
    exact tendsto_outerMeasure_limitPointF hΩ m hm hBc hBE.symm
  choose B hBc hBE hBS using hB
  obtain ⟨N, K, _, _, _, hU_symm, hYc, _, _, _, _, h_iSup⟩ :=
    existsUnique_countableJoin_approx hΩ m hm E B hBc hBE (fun i ↦ limitPointF hΩ m hm (E i)) hBS
  have hY_lim : Tendsto (fun L ↦ (m.outerMeasure hΩ
      (((Finset.range (N L)).sup (fun i ↦ B i (K L))).set ∆
        (⋃ i, limitPointF hΩ m hm (E i)))).toReal) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg)
      (fun L ↦ by rw [symmDiff_comm]; exact (hU_symm L).le) tendsto_one_div_add_atTop_nhds_zero_nat
  have hE_eq : elementOfSeq hΩ m (fun L ↦ (Finset.range (N L)).sup (fun i ↦ B i (K L))) hYc =
      countableJoin hΩ m hm E := by
    rw [countableJoin_def]; exact h_iSup
  exact aeEqByOuterMeasure_limitPointF_of_tendsto hΩ m hm hYc hE_eq hY_lim

/-- `limitPointQuotientF` preserves binary joins. -/
@[simp, grind =]
theorem limitPointQuotientF_sup (hm : m.IsCountablyAdditive)
    (E₁ E₂ : PremeasureCompletion hΩ m) :
    limitPointQuotientF hΩ m hm (E₁ ⊔ E₂) =
      limitPointQuotientF hΩ m hm E₁ ⊔ limitPointQuotientF hΩ m hm E₂ := by
  rw [limitPointQuotientF_eq_orderIsoCauchyClosureQuotient,
    limitPointQuotientF_eq_orderIsoCauchyClosureQuotient,
    limitPointQuotientF_eq_orderIsoCauchyClosureQuotient]
  exact OrderIso.map_sup (PremeasureCompletion.orderIsoCauchyClosureQuotient hΩ m _) E₁ E₂

/-- `limitPointQuotientF` preserves binary meets. -/
@[simp, grind =]
theorem limitPointQuotientF_inf (hm : m.IsCountablyAdditive)
    (E₁ E₂ : PremeasureCompletion hΩ m) :
    limitPointQuotientF hΩ m hm (E₁ ⊓ E₂) =
      limitPointQuotientF hΩ m hm E₁ ⊓ limitPointQuotientF hΩ m hm E₂ := by
  rw [limitPointQuotientF_eq_orderIsoCauchyClosureQuotient,
    limitPointQuotientF_eq_orderIsoCauchyClosureQuotient,
    limitPointQuotientF_eq_orderIsoCauchyClosureQuotient]
  exact OrderIso.map_inf (PremeasureCompletion.orderIsoCauchyClosureQuotient hΩ m _) E₁ E₂

/-- `limitPointQuotientF` preserves complementation. -/
@[simp, grind =]
theorem limitPointQuotientF_compl (hm : m.IsCountablyAdditive) (E : PremeasureCompletion hΩ m) :
    limitPointQuotientF hΩ m hm Eᶜ = (limitPointQuotientF hΩ m hm E)ᶜ := by
  rw [limitPointQuotientF_eq_orderIsoCauchyClosureQuotient,
    limitPointQuotientF_eq_orderIsoCauchyClosureQuotient, map_compl']

private lemma cba_iSup_empty {B : Type*} (cba : CompleteBooleanAlgebra B) (f : Empty → B) :
    @iSup _ _ cba.toSupSet f = @Bot.bot _ cba.toBoundedOrder.toBot := by
  let _ := cba; exact iSup_of_empty f

private lemma cba_le_iSup {B : Type*} {ι : Type} (cba : CompleteBooleanAlgebra B)
    (f : ι → B) (i : ι) :
    @LE.le _ cba.toLE (f i) (@iSup _ _ cba.toSupSet f) := by
  let _ := cba; exact le_iSup f i

private lemma cba_iSup_bool_eq {B : Type*} (cba : CompleteBooleanAlgebra B) (u v : B)
    (huv : @LE.le _ cba.toLE u v) :
    @iSup _ _ cba.toSupSet (fun cond : Bool ↦ if cond then u else v) = v := by
  let _ := cba
  rw [iSup_bool_eq]
  simp only [↓reduceIte, Bool.false_eq_true]
  exact sup_eq_right.mpr huv

private lemma cba_le_bot_eq {B : Type*} (cba : CompleteBooleanAlgebra B) (u : B)
    (h : @LE.le _ cba.toLE u (@Bot.bot _ cba.toBoundedOrder.toBot)) :
    u = @Bot.bot _ cba.toBoundedOrder.toBot := by
  let _ := cba; exact le_bot_iff.mp h

private lemma ba_bot_inf {B : Type*} (ba : BooleanAlgebra B) (x : B) :
    @Min.min _ ba.toLattice.toSemilatticeInf.toMin (@Bot.bot _ ba.toBoundedOrder.toBot) x =
      @Bot.bot _ ba.toBoundedOrder.toBot := by
  let _ := ba; exact bot_inf_eq x

private lemma ba_sdiff_inf_self {B : Type*} (ba : BooleanAlgebra B) (u v : B) :
    @Min.min _ ba.toLattice.toSemilatticeInf.toMin (@sdiff _ ba.toSDiff u v) v =
      @Bot.bot _ ba.toBoundedOrder.toBot := by
  let _ := ba; rw [inf_comm]; exact inf_sdiff_self_right

private lemma ba_sdiff_inf_left {B : Type*} (ba : BooleanAlgebra B) (u v : B) :
    @Min.min _ ba.toLattice.toSemilatticeInf.toMin (@sdiff _ ba.toSDiff u v) u =
      @sdiff _ ba.toSDiff u v := by
  let _ := ba; exact inf_eq_left.mpr sdiff_le

private lemma ba_inf_eq_right {B : Type*} (ba : BooleanAlgebra B) {u v : B}
    (h : @LE.le _ ba.toLE u v) :
    @Min.min _ ba.toLattice.toSemilatticeInf.toMin v u = u := by
  let _ := ba; exact inf_eq_right.mpr h

private lemma ba_inf_self {B : Type*} (ba : BooleanAlgebra B) (v : B) :
    @Min.min _ ba.toLattice.toSemilatticeInf.toMin v v = v := by
  let _ := ba; exact inf_idem v

private lemma ba_le_of_inf_eq_right {B : Type*} (ba : BooleanAlgebra B) {v S : B}
    (h : @Min.min _ ba.toLattice.toSemilatticeInf.toMin v S = S) :
    @LE.le _ ba.toLE S v := by
  let _ := ba; exact inf_eq_right.mp h

private lemma ba_le_of_sdiff_eq_bot {B : Type*} (ba : BooleanAlgebra B) {u v : B}
    (h : @sdiff _ ba.toSDiff u v = @Bot.bot _ ba.toBoundedOrder.toBot) :
    @LE.le _ ba.toLE u v := by
  let _ := ba; exact sdiff_eq_bot_iff.mp h

private lemma ba_eq_compl_of_inf_sup {B : Type*} (ba : BooleanAlgebra B) (x u : B)
    (hc1 : @Min.min _ ba.toLattice.toSemilatticeInf.toMin x u = @Bot.bot _ ba.toBoundedOrder.toBot)
    (hc2 : @Max.max _ ba.toLattice.toSemilatticeSup.toMax x u =
      @Top.top _ ba.toBoundedOrder.toTop) :
    u = @compl _ ba.toCompl x := by
  let _ := ba
  exact (IsCompl.compl_eq ⟨disjoint_iff.mpr hc1, codisjoint_iff.mpr hc2⟩).symm

private lemma cba_le_iff_of_inf_iSup {B : Type*} (ba : BooleanAlgebra B)
    (cba : CompleteBooleanAlgebra B)
    (hdist : ∀ (b : B) (f : Bool → B),
      @Min.min _ ba.toLattice.toSemilatticeInf.toMin b (@iSup _ _ cba.toSupSet f) =
        @iSup _ _ cba.toSupSet (fun i ↦
          @Min.min _ ba.toLattice.toSemilatticeInf.toMin b (f i)))
    (hdist0 : ∀ (b : B) (f : Empty → B),
      @Min.min _ ba.toLattice.toSemilatticeInf.toMin b (@iSup _ _ cba.toSupSet f) =
        @iSup _ _ cba.toSupSet (fun i ↦
          @Min.min _ ba.toLattice.toSemilatticeInf.toMin b (f i)))
    (a b : B) :
    @LE.le _ cba.toLE a b ↔ @LE.le _ ba.toLE a b := by
  have hbot : @Bot.bot _ cba.toBoundedOrder.toBot = @Bot.bot _ ba.toBoundedOrder.toBot := by
    have he := hdist0 (@Bot.bot _ ba.toBoundedOrder.toBot) (fun e : Empty ↦ e.elim)
    rw [cba_iSup_empty cba, cba_iSup_empty cba, ba_bot_inf] at he
    exact he.symm
  have h_imp (u v : B) (huv : @LE.le _ cba.toLE u v) : @LE.le _ ba.toLE u v := by
    have he := hdist (@sdiff _ ba.toSDiff u v) (fun cond : Bool ↦ if cond then u else v)
    rw [cba_iSup_bool_eq cba u v huv, ba_sdiff_inf_self] at he
    have hfun : (fun cond : Bool ↦ @Min.min _ ba.toLattice.toSemilatticeInf.toMin
        (@sdiff _ ba.toSDiff u v) (if cond then u else v)) =
        (fun cond : Bool ↦ if cond then @sdiff _ ba.toSDiff u v else
          @Bot.bot _ ba.toBoundedOrder.toBot) := by
      funext cond; cases cond
      · exact ba_sdiff_inf_self ba u v
      · exact ba_sdiff_inf_left ba u v
    have hle_cba := cba_le_iSup cba
      (fun cond : Bool ↦ if cond then @sdiff _ ba.toSDiff u v else
        @Bot.bot _ ba.toBoundedOrder.toBot) true
    simp only [↓reduceIte] at hle_cba
    rw [← congrArg (@iSup _ _ cba.toSupSet) hfun, ← he, ← hbot] at hle_cba
    exact ba_le_of_sdiff_eq_bot ba (hbot ▸ cba_le_bot_eq cba (@sdiff _ ba.toSDiff u v) hle_cba)
  have h_con (u v : B) (huv : @LE.le _ ba.toLE u v) : @LE.le _ cba.toLE u v := by
    let S := @iSup _ _ cba.toSupSet (fun cond : Bool ↦ if cond then u else v)
    have hle2 : @LE.le _ cba.toLE v S := by
      simpa using cba_le_iSup cba (fun cond : Bool ↦ if cond then u else v) false
    have he := hdist v (fun cond : Bool ↦ if cond then u else v)
    have hr : (fun cond : Bool ↦ @Min.min _ ba.toLattice.toSemilatticeInf.toMin v
        (if cond then u else v)) = (fun cond : Bool ↦ if cond then u else v) := by
      funext cond; cases cond
      · exact ba_inf_self ba v
      · exact ba_inf_eq_right ba huv
    have he' : @Min.min _ ba.toLattice.toSemilatticeInf.toMin v S = S :=
      he.trans (congrArg (@iSup _ _ cba.toSupSet) hr)
    have hSv : S = v := ba.le_antisymm _ _ (ba_le_of_inf_eq_right ba he') (h_imp v S hle2)
    have hle1 : @LE.le _ cba.toLE u S := by
      simpa using cba_le_iSup cba (fun cond : Bool ↦ if cond then u else v) true
    rwa [← hSv]
  exact ⟨h_imp a b, h_con a b⟩

private lemma cba_sup_eq_of_le_iff {B : Type*} (ba : BooleanAlgebra B)
    (cba : CompleteBooleanAlgebra B)
    (hle : ∀ x y : B, @LE.le _ cba.toLE x y ↔ @LE.le _ ba.toLE x y) (x y : B) :
    @Max.max _
        cba.toCompleteLattice.toConditionallyCompleteLattice.toLattice.toSemilatticeSup.toMax
        x y =
      @Max.max _ ba.toLattice.toSemilatticeSup.toMax x y := by
  let S₁ := @Max.max _
    cba.toCompleteLattice.toConditionallyCompleteLattice.toLattice.toSemilatticeSup.toMax x y
  let S₂ := @Max.max _ ba.toLattice.toSemilatticeSup.toMax x y
  have hx1 : @LE.le _ ba.toLE x S₁ := (hle x S₁).mp (cba.le_sup_left x y)
  have hy1 : @LE.le _ ba.toLE y S₁ := (hle y S₁).mp (cba.le_sup_right x y)
  have hx2 : @LE.le _ cba.toLE x S₂ := (hle x S₂).mpr (ba.le_sup_left x y)
  have hy2 : @LE.le _ cba.toLE y S₂ := (hle y S₂).mpr (ba.le_sup_right x y)
  exact ba.le_antisymm _ _ ((hle S₁ S₂).mp (cba.sup_le x y S₂ hx2 hy2)) (ba.sup_le x y S₁ hx1 hy1)

private lemma cba_inf_eq_of_le_iff {B : Type*} (ba : BooleanAlgebra B)
    (cba : CompleteBooleanAlgebra B)
    (hle : ∀ x y : B, @LE.le _ cba.toLE x y ↔ @LE.le _ ba.toLE x y) (x y : B) :
    @Min.min _
        cba.toCompleteLattice.toConditionallyCompleteLattice.toLattice.toSemilatticeInf.toMin
        x y =
      @Min.min _ ba.toLattice.toSemilatticeInf.toMin x y := by
  let I₁ := @Min.min _
    cba.toCompleteLattice.toConditionallyCompleteLattice.toLattice.toSemilatticeInf.toMin x y
  let I₂ := @Min.min _ ba.toLattice.toSemilatticeInf.toMin x y
  have hx1 : @LE.le _ ba.toLE I₁ x := (hle I₁ x).mp (cba.inf_le_left x y)
  have hy1 : @LE.le _ ba.toLE I₁ y := (hle I₁ y).mp (cba.inf_le_right x y)
  have hx2 : @LE.le _ cba.toLE I₂ x := (hle I₂ x).mpr (ba.inf_le_left x y)
  have hy2 : @LE.le _ cba.toLE I₂ y := (hle I₂ y).mpr (ba.inf_le_right x y)
  exact ba.le_antisymm _ _ (ba.le_inf I₁ x y hx1 hy1) ((hle I₂ I₁).mp (cba.le_inf I₂ x y hx2 hy2))

private lemma cba_compl_eq_of_le_iff {B : Type*} (ba : BooleanAlgebra B)
    (cba : CompleteBooleanAlgebra B)
    (hle : ∀ x y : B, @LE.le _ cba.toLE x y ↔ @LE.le _ ba.toLE x y) (x : B) :
    @compl _ cba.toBooleanAlgebra.toCompl x = @compl _ ba.toCompl x := by
  have hbot : @Bot.bot _ cba.toBoundedOrder.toBot = @Bot.bot _ ba.toBoundedOrder.toBot :=
    ba.le_antisymm _ _ ((hle _ _).mp (cba.bot_le _)) (ba.bot_le _)
  have htop : @Top.top _ cba.toBoundedOrder.toTop = @Top.top _ ba.toBoundedOrder.toTop :=
    ba.le_antisymm _ _ (ba.le_top _) ((hle _ _).mp (cba.le_top _))
  have hc1_cba :
      @Min.min _
          cba.toCompleteLattice.toConditionallyCompleteLattice.toLattice.toSemilatticeInf.toMin
          x (@compl _ cba.toBooleanAlgebra.toCompl x) = @Bot.bot _ cba.toBoundedOrder.toBot :=
    cba.le_antisymm _ _ (cba.inf_compl_le_bot x) (cba.bot_le _)
  have hc2_cba :
      @Max.max _
          cba.toCompleteLattice.toConditionallyCompleteLattice.toLattice.toSemilatticeSup.toMax
          x (@compl _ cba.toBooleanAlgebra.toCompl x) = @Top.top _ cba.toBoundedOrder.toTop :=
    cba.le_antisymm _ _ (cba.le_top _) (cba.top_le_sup_compl x)
  have hc1 : @Min.min _ ba.toLattice.toSemilatticeInf.toMin
      x (@compl _ cba.toBooleanAlgebra.toCompl x) = @Bot.bot _ ba.toBoundedOrder.toBot := by
    rw [← cba_inf_eq_of_le_iff ba cba hle, ← hbot]; exact hc1_cba
  have hc2 : @Max.max _ ba.toLattice.toSemilatticeSup.toMax
      x (@compl _ cba.toBooleanAlgebra.toCompl x) = @Top.top _ ba.toBoundedOrder.toTop := by
    rw [← cba_sup_eq_of_le_iff ba cba hle, ← htop]; exact hc2_cba
  exact ba_eq_compl_of_inf_sup ba x (@compl _ cba.toBooleanAlgebra.toCompl x) hc1 hc2

private lemma premeasureCompletion_cba_le_iff
    {X : Type*} {Ω : Set (Set X)} (hΩ : IsSetAlgebra Ω) (m : AddContent ℝ≥0∞ Ω) [m.IsFinite]
    (hmσ : m.IsSigmaSubadditive) (a b : PremeasureCompletion hΩ m) :
    @LE.le _ (PremeasureCompletion.completeBooleanAlgebra hΩ m hmσ).toLE a b ↔ a ≤ b :=
  cba_le_iff_of_inf_iSup PremeasureCompletion.instBooleanAlgebra
    (PremeasureCompletion.completeBooleanAlgebra hΩ m hmσ)
    (fun z f ↦ PremeasureCompletion.inf_iSup_eq_iSup_inf hΩ m hmσ z f)
    (fun z f ↦ PremeasureCompletion.inf_iSup_eq_iSup_inf hΩ m hmσ z f) a b

private lemma cauchyClosureQuotient_cba_le_iff
    {X : Type*} {Ω : Set (Set X)} (hΩ : IsSetAlgebra Ω) (m : AddContent ℝ≥0∞ Ω) [m.IsFinite]
    (hmσ : m.IsSigmaSubadditive) (a b : m.CauchyClosureQuotient hΩ) :
    @LE.le _ (AddContent.CauchyClosureQuotient.completeBooleanAlgebra hΩ m hmσ).toLE a b ↔
      a ≤ b :=
  cba_le_iff_of_inf_iSup (AddContent.CauchyClosureQuotient.instBooleanAlgebra hΩ m)
    (AddContent.CauchyClosureQuotient.completeBooleanAlgebra hΩ m hmσ)
    (fun z f ↦ AddContent.cauchyClosureQuotient_inf_iSup_eq_iSup_inf hΩ m hmσ z f)
    (fun z f ↦ AddContent.cauchyClosureQuotient_inf_iSup_eq_iSup_inf hΩ m hmσ z f) a b

/-- `limitPointQuotientF` preserves arbitrary indexed suprema (in particular
countable joins). -/
theorem limitPointQuotientF_iSup (hm : m.IsCountablyAdditive) {ι : Sort*}
    (E : ι → PremeasureCompletion hΩ m) :
    let hmσ := hm.isSigmaSubadditive hΩ
    limitPointQuotientF hΩ m hm
        (@iSup _ _ (PremeasureCompletion.completeBooleanAlgebra hΩ m hmσ).toSupSet E) =
      @iSup _ _ (AddContent.CauchyClosureQuotient.completeBooleanAlgebra hΩ m hmσ).toSupSet
        (fun i ↦ limitPointQuotientF hΩ m hm (E i)) := by
  intro hmσ
  let cba₁ := PremeasureCompletion.completeBooleanAlgebra hΩ m hmσ
  let cba₂ := AddContent.CauchyClosureQuotient.completeBooleanAlgebra hΩ m hmσ
  let e : PremeasureCompletion hΩ m ≃o m.CauchyClosureQuotient hΩ :=
    { toEquiv := (PremeasureCompletion.orderIsoCauchyClosureQuotient hΩ m hmσ).toEquiv
      map_rel_iff' := fun {a b} ↦ by
        rw [premeasureCompletion_cba_le_iff hΩ m hmσ, cauchyClosureQuotient_cba_le_iff hΩ m hmσ]
        exact (PremeasureCompletion.orderIsoCauchyClosureQuotient hΩ m hmσ).map_rel_iff }
  change limitPointQuotientF hΩ m hm (@iSup _ _ cba₁.toSupSet E) =
    @iSup _ _ cba₂.toSupSet (fun i ↦ limitPointQuotientF hΩ m hm (E i))
  simp_rw [limitPointQuotientF_eq_orderIsoCauchyClosureQuotient]
  exact @OrderIso.map_iSup _ _ _ cba₁.toCompleteLattice cba₂.toCompleteLattice e E

/-- `limitPointQuotientF` preserves countable joins in
$\widetilde{\mathbf{S}}/{\sim}$, agreeing with the class of the countable union
$\bigcup_{i=0}^\infty F(E_i)$. -/
theorem limitPointQuotientF_countableJoin_eq_mk_iUnion (hm : m.IsCountablyAdditive)
    (E : ℕ → PremeasureCompletion hΩ m) :
    limitPointQuotientF hΩ m hm (countableJoin hΩ m hm E) =
      AddContent.CauchyClosureQuotient.mk hΩ m (⋃ i, limitPointF hΩ m hm (E i))
        ((cauchyClosure_isSigmaAlgebra hΩ m hm).2.2.2 _ fun i ↦
          limitPointF_mem_cauchyClosure hΩ m hm (E i)) := by
  rw [limitPointQuotientF_def, AddContent.CauchyClosureQuotient.mk_eq_mk_iff]
  exact limitPointF_countableJoin_aeEq hΩ m hm E

/-- `m.CauchyClosureQuotient hΩ` ($\widetilde{\mathbf{S}}/{\sim}$) is a lattice $\sigma$-algebra
under `AddContent.CauchyClosureQuotient.completeBooleanAlgebra`. -/
theorem cauchyClosureQuotient_isLatticeSigmaAlgebra (hm : m.IsCountablyAdditive) :
    let hmσ := hm.isSigmaSubadditive hΩ
    let cba := AddContent.CauchyClosureQuotient.completeBooleanAlgebra hΩ m hmσ
    @IsLatticeSigmaAlgebra (m.CauchyClosureQuotient hΩ) cba.toCompleteLattice
      (@compl (m.CauchyClosureQuotient hΩ) cba.toBooleanAlgebra.toCompl) := by
  intro hmσ cba
  exact @isLatticeSigmaAlgebra_compl (m.CauchyClosureQuotient hΩ) cba

/-- `limitPointQuotientF` is a $\sigma$-algebra lattice isomorphism between
`MeasureTheory.PremeasureCompletion hΩ m` ($\overline{\Omega}$) and
`m.CauchyClosureQuotient hΩ` ($\widetilde{\mathbf{S}}/{\sim}$). -/
theorem limitPointQuotientF_isSigmaAlgebraLatticeIso (hm : m.IsCountablyAdditive) :
    let hmσ := hm.isSigmaSubadditive hΩ
    let cba₁ := PremeasureCompletion.completeBooleanAlgebra hΩ m hmσ
    let cba₂ := AddContent.CauchyClosureQuotient.completeBooleanAlgebra hΩ m hmσ
    @IsSigmaAlgebraLatticeIso (PremeasureCompletion hΩ m) (m.CauchyClosureQuotient hΩ)
      cba₁.toCompleteLattice cba₂.toCompleteLattice
      (@compl (PremeasureCompletion hΩ m) cba₁.toBooleanAlgebra.toCompl)
      (@compl (m.CauchyClosureQuotient hΩ) cba₂.toBooleanAlgebra.toCompl)
      (limitPointQuotientF hΩ m hm) := by
  intro hmσ cba₁ cba₂
  have hle₁ := premeasureCompletion_cba_le_iff hΩ m hmσ
  have hle₂ := cauchyClosureQuotient_cba_le_iff hΩ m hmσ
  have hsup₁ (a b : PremeasureCompletion hΩ m) :
      @Max.max _
          cba₁.toCompleteLattice.toConditionallyCompleteLattice.toLattice.toSemilatticeSup.toMax
          a b =
        @Max.max _ PremeasureCompletion.instBooleanAlgebra.toLattice.toSemilatticeSup.toMax a b :=
    cba_sup_eq_of_le_iff PremeasureCompletion.instBooleanAlgebra cba₁ hle₁ a b
  have hsup₂ (a b : m.CauchyClosureQuotient hΩ) :
      @Max.max _
          cba₂.toCompleteLattice.toConditionallyCompleteLattice.toLattice.toSemilatticeSup.toMax
          a b =
        @Max.max _ (AddContent.CauchyClosureQuotient.instBooleanAlgebra hΩ m
          ).toLattice.toSemilatticeSup.toMax a b :=
    cba_sup_eq_of_le_iff (AddContent.CauchyClosureQuotient.instBooleanAlgebra hΩ m) cba₂ hle₂ a b
  have hinf₁ (a b : PremeasureCompletion hΩ m) :
      @Min.min _
          cba₁.toCompleteLattice.toConditionallyCompleteLattice.toLattice.toSemilatticeInf.toMin
          a b =
        @Min.min _ PremeasureCompletion.instBooleanAlgebra.toLattice.toSemilatticeInf.toMin a b :=
    cba_inf_eq_of_le_iff PremeasureCompletion.instBooleanAlgebra cba₁ hle₁ a b
  have hinf₂ (a b : m.CauchyClosureQuotient hΩ) :
      @Min.min _
          cba₂.toCompleteLattice.toConditionallyCompleteLattice.toLattice.toSemilatticeInf.toMin
          a b =
        @Min.min _ (AddContent.CauchyClosureQuotient.instBooleanAlgebra hΩ m
          ).toLattice.toSemilatticeInf.toMin a b :=
    cba_inf_eq_of_le_iff (AddContent.CauchyClosureQuotient.instBooleanAlgebra hΩ m) cba₂ hle₂ a b
  have hcompl₁ (a : PremeasureCompletion hΩ m) :
      @compl _ cba₁.toBooleanAlgebra.toCompl a =
        @compl _ PremeasureCompletion.instBooleanAlgebra.toCompl a :=
    cba_compl_eq_of_le_iff PremeasureCompletion.instBooleanAlgebra cba₁ hle₁ a
  have hcompl₂ (a : m.CauchyClosureQuotient hΩ) :
      @compl _ cba₂.toBooleanAlgebra.toCompl a =
        @compl _ (AddContent.CauchyClosureQuotient.instBooleanAlgebra hΩ m).toCompl a :=
    cba_compl_eq_of_le_iff (AddContent.CauchyClosureQuotient.instBooleanAlgebra hΩ m) cba₂ hle₂ a
  refine ⟨@isLatticeSigmaAlgebra_compl _ cba₁, @isLatticeSigmaAlgebra_compl _ cba₂,
    bijective_limitPointQuotientF hΩ m hm,
    fun a b ↦ by rw [hsup₁, hsup₂]; exact limitPointQuotientF_sup hΩ m hm a b,
    fun a ↦ limitPointQuotientF_iSup hΩ m hm a,
    fun a b ↦ by rw [hinf₁, hinf₂]; exact limitPointQuotientF_inf hΩ m hm a b,
    fun a ↦ by rw [hcompl₁, hcompl₂]; exact limitPointQuotientF_compl hΩ m hm a⟩

/-- Bundled order isomorphism $F_{\sim} : \overline{\Omega} \simeq_o \widetilde{\mathbf{S}}/{\sim}$.
-/
@[expose] noncomputable def limitPointOrderIso (hm : m.IsCountablyAdditive) :
    PremeasureCompletion hΩ m ≃o m.CauchyClosureQuotient hΩ :=
  PremeasureCompletion.orderIsoCauchyClosureQuotient hΩ m (hm.isSigmaSubadditive hΩ)

/-- Definitional unfolding of `limitPointOrderIso`. -/
lemma limitPointOrderIso_def (hm : m.IsCountablyAdditive) :
    limitPointOrderIso hΩ m hm =
      PremeasureCompletion.orderIsoCauchyClosureQuotient hΩ m (hm.isSigmaSubadditive hΩ) := rfl

/-- Evaluating `limitPointOrderIso` returns `limitPointQuotientF`. -/
@[simp, grind =]
lemma limitPointOrderIso_apply (hm : m.IsCountablyAdditive) (E : PremeasureCompletion hΩ m) :
    limitPointOrderIso hΩ m hm E = limitPointQuotientF hΩ m hm E :=
  (limitPointQuotientF_eq_orderIsoCauchyClosureQuotient hΩ m hm E).symm

/-- Transport of `IsCountableTypeCompleteHeytingAlgebra` backwards along a
$\sigma$-algebra lattice isomorphism $H : L_1 \to L_2$. -/
theorem isCountableTypeCompleteHeytingAlgebra_of_isSigmaAlgebraLatticeIso
    {L₁ L₂ : Type*} [CompleteLattice L₁] [CompleteLattice L₂]
    {c₁ : L₁ → L₁} {c₂ : L₂ → L₂} {H : L₁ → L₂}
    (hH : IsSigmaAlgebraLatticeIso c₁ c₂ H)
    (hL₂ : IsCountableTypeCompleteHeytingAlgebra L₂) :
    IsCountableTypeCompleteHeytingAlgebra L₁ := by
  rw [isCountableTypeCompleteHeytingAlgebra_iff_nat]
  intro x y
  rcases hH with ⟨_, _, hbij, _, hiSup_nat, hinf, _⟩
  apply hbij.injective
  have h1 : H (⨆ i, x i ⊓ y) = ⨆ i, H (x i) ⊓ H y := by
    rw [hiSup_nat]; exact iSup_congr fun i ↦ hinf (x i) y
  have h2 : H ((⨆ i, x i) ⊓ y) = (⨆ i, H (x i)) ⊓ H y := by
    rw [hinf, hiSup_nat]
  rw [h1, h2]
  exact hL₂ (fun i ↦ H (x i)) (H y)

/-- `m.CauchyClosureQuotient hΩ` ($\widetilde{\mathbf{S}}/{\sim}$) is a complete Heyting algebra. -/
theorem cauchyClosureQuotient_isCompleteHeytingAlgebra (hm : m.IsCountablyAdditive) :
    let hmσ := hm.isSigmaSubadditive hΩ
    let cba := AddContent.CauchyClosureQuotient.completeBooleanAlgebra hΩ m hmσ
    @IsCompleteHeytingAlgebra (m.CauchyClosureQuotient hΩ) cba.toCompleteLattice := by
  intro hmσ cba
  let _ := cba
  exact isCompleteHeytingAlgebra_of_frame

/-- `m.CauchyClosureQuotient hΩ` ($\widetilde{\mathbf{S}}/{\sim}$) is a complete Heyting algebra of
countable type. -/
theorem cauchyClosureQuotient_isCountableTypeCompleteHeytingAlgebra
    (hm : m.IsCountablyAdditive) :
    let hmσ := hm.isSigmaSubadditive hΩ
    let cba := AddContent.CauchyClosureQuotient.completeBooleanAlgebra hΩ m hmσ
    @IsCountableTypeCompleteHeytingAlgebra (m.CauchyClosureQuotient hΩ) cba.toCompleteLattice :=
  @IsCompleteHeytingAlgebra.toIsCountableType (m.CauchyClosureQuotient hΩ)
    (AddContent.CauchyClosureQuotient.completeBooleanAlgebra hΩ m
      (hm.isSigmaSubadditive hΩ)).toCompleteLattice
    (cauchyClosureQuotient_isCompleteHeytingAlgebra hΩ m hm)

/-- `MeasureTheory.PremeasureCompletion hΩ m` ($\overline{\Omega}$) is a complete Heyting algebra
for any finite countably additive content $m$ on $\Omega$. -/
theorem completion_isCompleteHeytingAlgebra (hm : m.IsCountablyAdditive) :
    let hmσ := hm.isSigmaSubadditive hΩ
    let cba := PremeasureCompletion.completeBooleanAlgebra hΩ m hmσ
    @IsCompleteHeytingAlgebra (PremeasureCompletion hΩ m) cba.toCompleteLattice := by
  intro hmσ cba
  let _ := cba
  exact isCompleteHeytingAlgebra_of_frame

/-- `MeasureTheory.PremeasureCompletion hΩ m` ($\overline{\Omega}$) is a complete Heyting algebra
of countable type, transferred from $\widetilde{\mathbf{S}}/{\sim}$ via
`limitPointQuotientF_isSigmaAlgebraLatticeIso`. -/
theorem completion_isCountableTypeCompleteHeytingAlgebra (hm : m.IsCountablyAdditive) :
    let hmσ := hm.isSigmaSubadditive hΩ
    let cba := PremeasureCompletion.completeBooleanAlgebra hΩ m hmσ
    @IsCountableTypeCompleteHeytingAlgebra (PremeasureCompletion hΩ m) cba.toCompleteLattice := by
  let hmσ := hm.isSigmaSubadditive hΩ
  let cba₁ := PremeasureCompletion.completeBooleanAlgebra hΩ m hmσ
  let cba₂ := AddContent.CauchyClosureQuotient.completeBooleanAlgebra hΩ m hmσ
  exact @isCountableTypeCompleteHeytingAlgebra_of_isSigmaAlgebraLatticeIso
    (PremeasureCompletion hΩ m) (m.CauchyClosureQuotient hΩ)
    cba₁.toCompleteLattice cba₂.toCompleteLattice
    (@compl (PremeasureCompletion hΩ m) cba₁.toBooleanAlgebra.toCompl)
    (@compl (m.CauchyClosureQuotient hΩ) cba₂.toBooleanAlgebra.toCompl)
    (limitPointQuotientF hΩ m hm)
    (limitPointQuotientF_isSigmaAlgebraLatticeIso hΩ m hm)
    (cauchyClosureQuotient_isCountableTypeCompleteHeytingAlgebra hΩ m hm)

end LatticeIsoAndCHA

/-! ### 4. Carathéodory Extension Synthesis and $\sigma$-Finite Reduction -/

section ConclusionAndSigmaFinite

variable {X : Type*} {Ω : Set (Set X)} (hΩ : IsSetAlgebra Ω) (m : AddContent ℝ≥0∞ Ω) [m.IsFinite]

/-- Canonical map $\Phi : \overline{\Omega} \to \mathcal{M}(\hat{m})$ into the Carathéodory
measure algebra of $m$, coinciding with `PremeasureCompletion.toMeasureAlgebra`. -/
@[expose] noncomputable def toCaratheodoryMeasureAlgebra (hm : m.IsCountablyAdditive)
    (E : PremeasureCompletion hΩ m) :
    @MeasureAlgebra X (m.outerMeasure hΩ).caratheodory
      (m.caratheodoryMeasure hΩ (hm.isSigmaSubadditive hΩ)) :=
  PremeasureCompletion.toMeasureAlgebra hΩ m (hm.isSigmaSubadditive hΩ) E

/-- Definitional unfolding of `toCaratheodoryMeasureAlgebra`. -/
lemma toCaratheodoryMeasureAlgebra_def (hm : m.IsCountablyAdditive) :
    toCaratheodoryMeasureAlgebra hΩ m hm =
      PremeasureCompletion.toMeasureAlgebra hΩ m (hm.isSigmaSubadditive hΩ) := rfl

/-- `toCaratheodoryMeasureAlgebra` factors as
`cauchyClosureQuotientOrderIsoMeasureAlgebra ∘ limitPointQuotientF`. -/
theorem toCaratheodoryMeasureAlgebra_eq_comp_limitPointQuotientF (hm : m.IsCountablyAdditive)
    (E : PremeasureCompletion hΩ m) :
    toCaratheodoryMeasureAlgebra hΩ m hm E =
      AddContent.cauchyClosureQuotientOrderIsoMeasureAlgebra hΩ m (hm.isSigmaSubadditive hΩ)
        (limitPointQuotientF hΩ m hm E) := by
  rw [limitPointQuotientF_eq_orderIsoCauchyClosureQuotient,
    PremeasureCompletion.orderIsoCauchyClosureQuotient_def]
  simp only [OrderIso.trans_apply, OrderIso.apply_symm_apply,
    PremeasureCompletion.orderIsoMeasureAlgebra_apply, toCaratheodoryMeasureAlgebra_def]

/-- `toCaratheodoryMeasureAlgebra` is an isometry. -/
theorem toCaratheodoryMeasureAlgebra_isometry (hm : m.IsCountablyAdditive) :
    @Isometry (PremeasureCompletion hΩ m)
      (@MeasureAlgebra X (m.outerMeasure hΩ).caratheodory
        (m.caratheodoryMeasure hΩ (hm.isSigmaSubadditive hΩ)))
      _ (@MeasureAlgebra.instMetricSpace X (m.outerMeasure hΩ).caratheodory
        (m.caratheodoryMeasure hΩ (hm.isSigmaSubadditive hΩ)) _).toPseudoEMetricSpace
      (toCaratheodoryMeasureAlgebra hΩ m hm) :=
  PremeasureCompletion.isometry_toMeasureAlgebra hΩ m (hm.isSigmaSubadditive hΩ)

/-- `toCaratheodoryMeasureAlgebra` is bijective. -/
theorem toCaratheodoryMeasureAlgebra_bijective (hm : m.IsCountablyAdditive) :
    Function.Bijective (toCaratheodoryMeasureAlgebra hΩ m hm) :=
  PremeasureCompletion.bijective_toMeasureAlgebra hΩ m (hm.isSigmaSubadditive hΩ)

/-- `toCaratheodoryMeasureAlgebra` preserves the measure valuation:
$\hat{m}(\Phi(E)) = \bar{\mu}(E)$. -/
theorem toCaratheodoryMeasureAlgebra_measure_eq (hm : m.IsCountablyAdditive)
    (E : PremeasureCompletion hΩ m) :
    (@MeasureAlgebra.measure X (m.outerMeasure hΩ).caratheodory
      (m.caratheodoryMeasure hΩ (hm.isSigmaSubadditive hΩ))
      (toCaratheodoryMeasureAlgebra hΩ m hm E)) = barMu E := by
  rw [toCaratheodoryMeasureAlgebra_def, PremeasureCompletion.measure_toMeasureAlgebra, barMu_def]

/-- `toCaratheodoryMeasureAlgebra` is a $\sigma$-algebra lattice isomorphism between
`MeasureTheory.PremeasureCompletion hΩ m` and the Carathéodory measure algebra. -/
theorem toCaratheodoryMeasureAlgebra_isSigmaAlgebraLatticeIso (hm : m.IsCountablyAdditive) :
    let hmσ := hm.isSigmaSubadditive hΩ
    let _ : MeasurableSpace X := (m.outerMeasure hΩ).caratheodory
    let cba₁ := PremeasureCompletion.completeBooleanAlgebra hΩ m hmσ
    let cba₂ := MeasureAlgebra.completeBooleanAlgebraOfSFinite
      (μ := m.caratheodoryMeasure hΩ hmσ)
    @IsSigmaAlgebraLatticeIso (PremeasureCompletion hΩ m)
      (MeasureAlgebra (m.caratheodoryMeasure hΩ hmσ))
      cba₁.toCompleteLattice cba₂.toCompleteLattice
      (@compl (PremeasureCompletion hΩ m) cba₁.toBooleanAlgebra.toCompl)
      (@compl (MeasureAlgebra (m.caratheodoryMeasure hΩ hmσ)) cba₂.toBooleanAlgebra.toCompl)
      (toCaratheodoryMeasureAlgebra hΩ m hm) := by
  intro hmσ _ cba₁ cba₂
  have hle₁ := premeasureCompletion_cba_le_iff hΩ m hmσ
  have hle₂ (a b : MeasureAlgebra (m.caratheodoryMeasure hΩ hmσ)) :
      @LE.le _ cba₂.toCompleteLattice.toLE a b ↔ a ≤ b := Iff.rfl
  have hsup₁ (a b : PremeasureCompletion hΩ m) :
      @Max.max _
          cba₁.toCompleteLattice.toConditionallyCompleteLattice.toLattice.toSemilatticeSup.toMax
          a b =
        @Max.max _ PremeasureCompletion.instBooleanAlgebra.toLattice.toSemilatticeSup.toMax a b :=
    cba_sup_eq_of_le_iff PremeasureCompletion.instBooleanAlgebra cba₁ hle₁ a b
  have hinf₁ (a b : PremeasureCompletion hΩ m) :
      @Min.min _
          cba₁.toCompleteLattice.toConditionallyCompleteLattice.toLattice.toSemilatticeInf.toMin
          a b =
        @Min.min _ PremeasureCompletion.instBooleanAlgebra.toLattice.toSemilatticeInf.toMin a b :=
    cba_inf_eq_of_le_iff PremeasureCompletion.instBooleanAlgebra cba₁ hle₁ a b
  have hcompl₁ (a : PremeasureCompletion hΩ m) :
      @compl _ cba₁.toBooleanAlgebra.toCompl a =
        @compl _ PremeasureCompletion.instBooleanAlgebra.toCompl a :=
    cba_compl_eq_of_le_iff PremeasureCompletion.instBooleanAlgebra cba₁ hle₁ a
  have hcompl₂ (a : MeasureAlgebra (m.caratheodoryMeasure hΩ hmσ)) :
      @compl _ cba₂.toBooleanAlgebra.toCompl a = aᶜ := rfl
  refine ⟨@isLatticeSigmaAlgebra_compl _ cba₁, @isLatticeSigmaAlgebra_compl _ cba₂,
    toCaratheodoryMeasureAlgebra_bijective hΩ m hm,
    fun a b ↦ by
      rw [hsup₁, toCaratheodoryMeasureAlgebra_def]
      exact PremeasureCompletion.toMeasureAlgebra_sup hΩ m hmσ a b,
    fun a ↦ by
      let e : PremeasureCompletion hΩ m ≃o MeasureAlgebra (m.caratheodoryMeasure hΩ hmσ) :=
        { toEquiv := (PremeasureCompletion.orderIsoMeasureAlgebra hΩ m hmσ).toEquiv
          map_rel_iff' := fun {x y} ↦ by
            rw [hle₁, hle₂]
            exact (PremeasureCompletion.orderIsoMeasureAlgebra hΩ m hmσ).map_rel_iff }
      exact @OrderIso.map_iSup _ _ _ cba₁.toCompleteLattice cba₂.toCompleteLattice e a,
    fun a b ↦ by
      rw [hinf₁, toCaratheodoryMeasureAlgebra_def]
      exact PremeasureCompletion.toMeasureAlgebra_inf hΩ m hmσ a b,
    fun a ↦ by
      rw [hcompl₁, hcompl₂, toCaratheodoryMeasureAlgebra_def]
      exact PremeasureCompletion.toMeasureAlgebra_compl hΩ m hmσ a⟩

/-- For any finite countably additive content $m$ on a set algebra
$\Omega \subseteq \mathcal{P}(X)$, the completion $\overline{\Omega}$ is simultaneously isometric
and $\sigma$-algebra lattice isomorphic to both $\widetilde{\mathbf{S}}/{\sim}$ and the
Carathéodory measure algebra $\mathcal{M}(\hat{m})$, preserves valuations, and forms a complete
Heyting algebra (in particular of countable type). -/
theorem completion_isomorphism_caratheodory_conclusion (hm : m.IsCountablyAdditive) :
    let hmσ := hm.isSigmaSubadditive hΩ
    let _ : MeasurableSpace X := (m.outerMeasure hΩ).caratheodory
    let cba₁ := PremeasureCompletion.completeBooleanAlgebra hΩ m hmσ
    let cba₂ := AddContent.CauchyClosureQuotient.completeBooleanAlgebra hΩ m hmσ
    let cba₃ := MeasureAlgebra.completeBooleanAlgebraOfSFinite
      (μ := m.caratheodoryMeasure hΩ hmσ)
    (@Isometry (PremeasureCompletion hΩ m) (m.CauchyClosureQuotient hΩ) _
        (AddContent.CauchyClosureQuotient.instEMetricSpace hΩ m).toPseudoEMetricSpace
        (limitPointQuotientF hΩ m hm)) ∧
      (@IsSigmaAlgebraLatticeIso (PremeasureCompletion hΩ m) (m.CauchyClosureQuotient hΩ)
        cba₁.toCompleteLattice cba₂.toCompleteLattice
        (@compl (PremeasureCompletion hΩ m) cba₁.toBooleanAlgebra.toCompl)
        (@compl (m.CauchyClosureQuotient hΩ) cba₂.toBooleanAlgebra.toCompl)
        (limitPointQuotientF hΩ m hm)) ∧
      (@Isometry (PremeasureCompletion hΩ m) (MeasureAlgebra (m.caratheodoryMeasure hΩ hmσ)) _
        (@MeasureAlgebra.instMetricSpace X (m.outerMeasure hΩ).caratheodory
          (m.caratheodoryMeasure hΩ hmσ) _).toPseudoEMetricSpace
        (toCaratheodoryMeasureAlgebra hΩ m hm)) ∧
      (@IsSigmaAlgebraLatticeIso (PremeasureCompletion hΩ m)
        (MeasureAlgebra (m.caratheodoryMeasure hΩ hmσ))
        cba₁.toCompleteLattice cba₃.toCompleteLattice
        (@compl (PremeasureCompletion hΩ m) cba₁.toBooleanAlgebra.toCompl)
        (@compl (MeasureAlgebra (m.caratheodoryMeasure hΩ hmσ)) cba₃.toBooleanAlgebra.toCompl)
        (toCaratheodoryMeasureAlgebra hΩ m hm)) ∧
      (∀ E, (@MeasureAlgebra.measure X (m.outerMeasure hΩ).caratheodory
        (m.caratheodoryMeasure hΩ hmσ) (toCaratheodoryMeasureAlgebra hΩ m hm E)) = barMu E) ∧
      @IsCountableTypeCompleteHeytingAlgebra (PremeasureCompletion hΩ m) cba₁.toCompleteLattice :=
  ⟨limitPointQuotientF_isometry hΩ m hm,
    limitPointQuotientF_isSigmaAlgebraLatticeIso hΩ m hm,
    toCaratheodoryMeasureAlgebra_isometry hΩ m hm,
    toCaratheodoryMeasureAlgebra_isSigmaAlgebraLatticeIso hΩ m hm,
    toCaratheodoryMeasureAlgebra_measure_eq hΩ m hm,
    completion_isCountableTypeCompleteHeytingAlgebra hΩ m hm⟩

end ConclusionAndSigmaFinite

section SigmaFiniteReduction

variable {X : Type*} {Ω : Set (Set X)}

/-- A content $m$ on a set algebra $\Omega \subseteq \mathcal{P}(X)$ is *$\sigma$-finite* if
$X$ is covered by a monotone exhausting sequence $(X_k)_{k \in \mathbb{N}}$ of sets in $\Omega$
having finite content $m(X_k) \ne \infty$. -/
@[expose] def IsSigmaFinitePremeasure (Ω : Set (Set X)) (m : AddContent ℝ≥0∞ Ω) : Prop :=
  ∃ X_seq : ℕ → Set X, (∀ k, X_seq k ∈ Ω) ∧ Monotone X_seq ∧
    (⋃ k, X_seq k) = Set.univ ∧ ∀ k, m (X_seq k) ≠ ∞

/-- Definitional unfolding of `IsSigmaFinitePremeasure`. -/
lemma isSigmaFinitePremeasure_def (Ω : Set (Set X)) (m : AddContent ℝ≥0∞ Ω) :
    IsSigmaFinitePremeasure Ω m =
      (∃ X_seq : ℕ → Set X, (∀ k, X_seq k ∈ Ω) ∧ Monotone X_seq ∧
        (⋃ k, X_seq k) = Set.univ ∧ ∀ k, m (X_seq k) ≠ ∞) := rfl

/-- Characterization of `IsSigmaFinitePremeasure`. -/
@[simp, grind =]
lemma isSigmaFinitePremeasure_iff (Ω : Set (Set X)) (m : AddContent ℝ≥0∞ Ω) :
    IsSigmaFinitePremeasure Ω m ↔
      ∃ X_seq : ℕ → Set X, (∀ k, X_seq k ∈ Ω) ∧ Monotone X_seq ∧
        (⋃ k, X_seq k) = Set.univ ∧ ∀ k, m (X_seq k) ≠ ∞ := Iff.rfl

/-- Restriction $m_E(A) := m(A \cap E)$ of an additive content $m$ on a set algebra $\Omega$ to a
set $E \in \Omega$. -/
@[expose] noncomputable def restrictSetContent (hΩ : IsSetAlgebra Ω) (m : AddContent ℝ≥0∞ Ω)
    {E : Set X} (hE : E ∈ Ω) : AddContent ℝ≥0∞ Ω where
  toFun A := m (A ∩ E)
  empty' := by simp
  sUnion' I hI hd hmem := by
    classical
    have hI' : ↑(I.image (fun A ↦ A ∩ E)) ⊆ Ω := fun s hs ↦ by
      rw [Finset.mem_coe, Finset.mem_image] at hs
      rcases hs with ⟨A, hA, rfl⟩; exact hΩ.inter_mem (hI hA) hE
    have hdis' : PairwiseDisjoint (I.image (fun A ↦ A ∩ E) : Set (Set X)) id := by
      intro s hs t ht hst
      rw [Finset.mem_coe, Finset.mem_image] at hs ht
      rcases hs with ⟨A, hA, rfl⟩; rcases ht with ⟨B, hB, rfl⟩
      exact (hd hA hB fun h ↦ hst (by subst h; rfl)).mono inter_subset_left inter_subset_left
    have hun : (⋃₀ ↑I) ∩ E = ⋃₀ ↑(I.image (fun A ↦ A ∩ E)) := by ext x; simp [and_comm]
    have hmem' : (⋃₀ ↑(I.image (fun A ↦ A ∩ E))) ∈ Ω := by rw [← hun]; exact hΩ.inter_mem hmem hE
    rw [hun, addContent_sUnion hI' hdis' hmem', Finset.sum_image_of_pairwise_eq_zero]
    intro A hA B hB hAB hEq
    have hdisj : Disjoint (A ∩ E) (B ∩ E) := (hd hA hB hAB).mono inter_subset_left inter_subset_left
    rw [← hEq, disjoint_self] at hdisj
    change m (A ∩ E) = 0; rw [hdisj, Set.bot_eq_empty, addContent_empty]

/-- Definitional unfolding of `restrictSetContent`. -/
lemma restrictSetContent_def (hΩ : IsSetAlgebra Ω) (m : AddContent ℝ≥0∞ Ω)
    {E : Set X} (hE : E ∈ Ω) :
    (restrictSetContent hΩ m hE : Set X → ℝ≥0∞) = fun A ↦ m (A ∩ E) := rfl

/-- Evaluating `restrictSetContent` yields $m(A \cap E)$. -/
@[simp, grind =]
lemma restrictSetContent_apply (hΩ : IsSetAlgebra Ω) (m : AddContent ℝ≥0∞ Ω)
    {E : Set X} (hE : E ∈ Ω) (A : Set X) :
    restrictSetContent hΩ m hE A = m (A ∩ E) := rfl

/-- When $E \in \Omega$ has finite content $m(E) \ne \infty$, `restrictSetContent hΩ m hE` is a
finite content. -/
theorem isFinite_restrictSetContent (hΩ : IsSetAlgebra Ω) (m : AddContent ℝ≥0∞ Ω)
    {E : Set X} (hE : E ∈ Ω) (hmE : m E ≠ ∞) :
    (restrictSetContent hΩ m hE).IsFinite := by
  rw [AddContent.isFinite_iff, restrictSetContent_apply, univ_inter]; exact hmE

/-- If $m$ is countably additive, then `restrictSetContent hΩ m hE` is countably additive. -/
theorem isCountablyAdditive_restrictSetContent (hΩ : IsSetAlgebra Ω) (m : AddContent ℝ≥0∞ Ω)
    (hm : m.IsCountablyAdditive) {E : Set X} (hE : E ∈ Ω) :
    (restrictSetContent hΩ m hE).IsCountablyAdditive := by
  intro f hf hd hUf
  have hfE : ∀ n, f n ∩ E ∈ Ω := fun n ↦ hΩ.inter_mem (hf n) hE
  have hdE : Pairwise (Disjoint on fun n ↦ f n ∩ E) := fun i j hij ↦
    (hd hij).mono inter_subset_left inter_subset_left
  have hUfE : (⋃ n, f n ∩ E) ∈ Ω := by rw [← iUnion_inter]; exact hΩ.inter_mem hUf hE
  simp only [restrictSetContent_apply, iUnion_inter]
  exact hm (fun n ↦ f n ∩ E) hfE hdE hUfE

/-- For any set $E \in \Omega$, the outer measure induced by `restrictSetContent hΩ m hE` equals
$m^*(T \cap E)$. -/
theorem outerMeasure_restrictSetContent_eq (hΩ : IsSetAlgebra Ω) (m : AddContent ℝ≥0∞ Ω)
    {E : Set X} (hE : E ∈ Ω) (T : Set X) :
    (restrictSetContent hΩ m hE).outerMeasure hΩ T = m.outerMeasure hΩ (T ∩ E) := by
  have hm_eq (m₀ : AddContent ℝ≥0∞ Ω) (S : Set X) : m₀.outerMeasure hΩ S =
      ⨅ (t : ℕ → Set X) (_ : ∀ i, t i ∈ Ω) (_ : S ⊆ ⋃ i, t i), ∑' i, m₀ (t i) := by
    rw [AddContent.outerMeasure_def]
    change (OuterMeasure.ofFunction (extend (fun x (_ : x ∈ Ω) ↦ m₀ x))
      (extend_empty hΩ.empty_mem addContent_empty)) S = _
    rw [OuterMeasure.ofFunction_eq_iInf_mem _ _ (P := (· ∈ Ω)) (fun _ ↦ extend_eq_top _)]
    refine iInf_congr fun t ↦ iInf_congr fun ht ↦ iInf_congr fun _ ↦ ?_
    exact tsum_congr fun i ↦ extend_eq _ (ht i)
  rw [hm_eq, hm_eq]
  refine le_antisymm ?_ ?_
  · refine le_iInf fun t ↦ le_iInf fun ht ↦ le_iInf fun hsub ↦ ?_
    let t' : ℕ → Set X := fun i ↦ (t i ∩ E) ∪ Eᶜ
    have ht' : ∀ i, t' i ∈ Ω := fun i ↦
      hΩ.union_mem (hΩ.inter_mem (ht i) hE) (hΩ.compl_mem hE)
    have hsub' : T ⊆ ⋃ i, t' i := fun x hx ↦ by
      by_cases hxE : x ∈ E
      · obtain ⟨i, hi⟩ := mem_iUnion.mp (hsub ⟨hx, hxE⟩); exact mem_iUnion.mpr ⟨i, Or.inl ⟨hi, hxE⟩⟩
      · exact mem_iUnion.mpr ⟨0, Or.inr hxE⟩
    refine (iInf_le _ t').trans ((iInf_le _ ht').trans ((iInf_le _ hsub').trans ?_))
    refine tsum_le_tsum fun i ↦ ?_
    rw [restrictSetContent_apply]
    have hinter : ((t i ∩ E) ∪ Eᶜ) ∩ E = t i ∩ E := by ext x; simp; tauto
    rw [hinter]
    exact addContent_mono hΩ.isSetRing.isSetSemiring (hΩ.inter_mem (ht i) hE) (ht i)
      inter_subset_left
  · refine le_iInf fun t ↦ le_iInf fun ht ↦ le_iInf fun hsub ↦ ?_
    let t' : ℕ → Set X := fun i ↦ t i ∩ E
    have ht' : ∀ i, t' i ∈ Ω := fun i ↦ hΩ.inter_mem (ht i) hE
    have hsub' : T ∩ E ⊆ ⋃ i, t' i := fun x ⟨hxT, hxE⟩ ↦ by
      obtain ⟨i, hi⟩ := mem_iUnion.mp (hsub hxT); exact mem_iUnion.mpr ⟨i, ⟨hi, hxE⟩⟩
    refine (iInf_le _ t').trans ((iInf_le _ ht').trans ((iInf_le _ hsub').trans ?_))
    exact tsum_le_tsum fun i ↦ le_rfl

/-- For an exhausting sequence $(X_k)_{k \in \mathbb{N}}$ in $\Omega$, the outer measure
`m.outerMeasure hΩ T` is the supremum of `(restrictSetContent hΩ m (hX k)).outerMeasure hΩ T`. -/
theorem iSup_outerMeasure_restrictSetContent_eq (hΩ : IsSetAlgebra Ω) (m : AddContent ℝ≥0∞ Ω)
    {X_seq : ℕ → Set X} (hX : ∀ k, X_seq k ∈ Ω) (hmono : Monotone X_seq)
    (huniv : (⋃ k, X_seq k) = Set.univ) (T : Set X) :
    (⨆ k, (restrictSetContent hΩ m (hX k)).outerMeasure hΩ T) = m.outerMeasure hΩ T := by
  let μ := m.outerMeasure hΩ
  let D : ℕ → Set X := fun k ↦ Nat.casesOn k (X_seq 0) (fun j ↦ X_seq (j + 1) \ X_seq j)
  have hD_biUnion (N : ℕ) : (⋃ k ∈ Finset.range (N + 1), D k) = X_seq N := by
    induction N with
    | zero => simp [D]
    | succ n ih =>
      rw [Finset.range_add_one, Finset.set_biUnion_insert, ih, union_comm]
      ext x; simp only [mem_union, D]
      refine ⟨fun h ↦ h.elim (fun hx ↦ hmono (Nat.le_succ n) hx) fun hx ↦ hx.1, fun hx ↦ ?_⟩
      by_cases hxn : x ∈ X_seq n
      · exact Or.inl hxn
      · exact Or.inr ⟨hx, hxn⟩
  have hD_iUnion : (⋃ k, D k) = Set.univ := by
    ext x; simp only [mem_iUnion, mem_univ, iff_true]
    obtain ⟨N, hN⟩ := mem_iUnion.mp (huniv ▸ mem_univ x)
    obtain ⟨k, _, hk⟩ := mem_iUnion₂.mp ((hD_biUnion N).symm ▸ hN)
    exact ⟨k, hk⟩
  have h_sum_eq (N : ℕ) : μ (T ∩ X_seq N) = ∑ k ∈ Finset.range (N + 1), μ (T ∩ D k) := by
    induction N with
    | zero => simp [D]
    | succ n ih =>
      have hcar : μ (T ∩ X_seq (n + 1)) =
          μ ((T ∩ X_seq (n + 1)) ∩ X_seq n) + μ ((T ∩ X_seq (n + 1)) \ X_seq n) :=
        (AddContent.isCaratheodory_outerMeasure_of_mem hΩ m (hX n)) (T ∩ X_seq (n + 1))
      have h1 : (T ∩ X_seq (n + 1)) ∩ X_seq n = T ∩ X_seq n := by
        ext x; simp only [mem_inter_iff]
        exact ⟨fun ⟨⟨hxT, _⟩, hxn⟩ ↦ ⟨hxT, hxn⟩,
          fun ⟨hxT, hxn⟩ ↦ ⟨⟨hxT, hmono (Nat.le_succ n) hxn⟩, hxn⟩⟩
      have h2 : (T ∩ X_seq (n + 1)) \ X_seq n = T ∩ D (n + 1) := by
        ext x; simp only [Set.mem_sdiff, mem_inter_iff, D]; tauto
      rw [h1, h2, ih] at hcar; rw [Finset.sum_range_succ, hcar]
  have hm_def (k : ℕ) : (restrictSetContent hΩ m (hX k)).outerMeasure hΩ T = μ (T ∩ X_seq k) :=
    outerMeasure_restrictSetContent_eq hΩ m (hX k) T
  simp_rw [hm_def]
  have h_le_iSup : μ T ≤ ⨆ k, μ (T ∩ X_seq k) := by
    have hT_sub : T ⊆ ⋃ k, T ∩ D k := fun x hx ↦ by
      obtain ⟨k, hk⟩ := mem_iUnion.mp (hD_iUnion ▸ mem_univ x); exact mem_iUnion.mpr ⟨k, hx, hk⟩
    have h1 : μ T ≤ ∑' k, μ (T ∩ D k) :=
      (μ.mono hT_sub).trans (measure_iUnion_le (μ := μ) (fun k ↦ T ∩ D k))
    have h2 : ∑' k, μ (T ∩ D k) = ⨆ N, ∑ k ∈ Finset.range N, μ (T ∩ D k) :=
      ENNReal.tsum_eq_iSup_nat
    have h3 : (⨆ N, ∑ k ∈ Finset.range N, μ (T ∩ D k)) ≤ ⨆ k, μ (T ∩ X_seq k) := by
      refine iSup_le fun N ↦ ?_
      cases N with
      | zero => simp
      | succ n => rw [← h_sum_eq n]; exact le_iSup (fun k ↦ μ (T ∩ X_seq k)) n
    exact h1.trans (h2 ▸ h3)
  exact le_antisymm (iSup_le fun k ↦ μ.mono inter_subset_left) h_le_iSup

/-- Carathéodory measurability for the restricted outer measure `(restrictSetContent hΩ m hE)` is
equivalent to Carathéodory measurability of `S ∩ E` under `m.outerMeasure hΩ`. -/
theorem isCaratheodory_restrictSetContent_iff (hΩ : IsSetAlgebra Ω) (m : AddContent ℝ≥0∞ Ω)
    {E : Set X} (hE : E ∈ Ω) (S : Set X) :
    ((restrictSetContent hΩ m hE).outerMeasure hΩ).IsCaratheodory S ↔
      (m.outerMeasure hΩ).IsCaratheodory (S ∩ E) := by
  let μ := m.outerMeasure hΩ
  have heq : (restrictSetContent hΩ m hE).outerMeasure hΩ = μ.restrict E := by
    ext T; rw [outerMeasure_restrictSetContent_eq hΩ m hE T, OuterMeasure.restrict_apply]
  rw [heq]
  refine ⟨fun hS ↦ ?_, fun hSE T ↦ ?_⟩
  · rw [OuterMeasure.isCaratheodory_iff_le']; intro T
    have hcarE := AddContent.isCaratheodory_outerMeasure_of_mem hΩ m hE T
    have h1 : T ∩ (S ∩ E) = (T ∩ S) ∩ E := by ext x; simp only [mem_inter_iff]; tauto
    have h2 : T \ (S ∩ E) = ((T \ S) ∩ E) ∪ (T \ E) := by
      ext x; simp only [Set.mem_sdiff, mem_inter_iff, mem_union]; tauto
    have hS_TE := hS T
    simp only [OuterMeasure.restrict_apply] at hS_TE
    have hsub : μ (T \ (S ∩ E)) ≤ μ ((T \ S) ∩ E) + μ (T \ E) := by
      rw [h2]; exact measure_union_le (μ := μ) _ _
    calc μ (T ∩ (S ∩ E)) + μ (T \ (S ∩ E))
      _ ≤ μ ((T ∩ S) ∩ E) + (μ ((T \ S) ∩ E) + μ (T \ E)) := by
          rw [h1]; exact add_le_add le_rfl hsub
      _ = (μ ((T ∩ S) ∩ E) + μ ((T \ S) ∩ E)) + μ (T \ E) := by ac_rfl
      _ = μ (T ∩ E) + μ (T \ E) := by rw [← hS_TE]
      _ = μ T := hcarE.symm
  · simp only [OuterMeasure.restrict_apply]
    have h := hSE (T ∩ E)
    have h1 : (T ∩ E) ∩ (S ∩ E) = (T ∩ S) ∩ E := by ext x; simp only [mem_inter_iff]; tauto
    have h2 : (T ∩ E) \ (S ∩ E) = (T \ S) ∩ E := by
      ext x; simp only [Set.mem_sdiff, mem_inter_iff]; tauto
    rwa [h1, h2] at h

/-- For any exhausting sequence $(X_k)_{k \in \mathbb{N}}$ in $\Omega$, a subset $S \subseteq X$
is Carathéodory measurable for $m$ if and only if $S$ is Carathéodory measurable for every
restriction `restrictSetContent hΩ m (hX k)`. -/
theorem isCaratheodory_iff_forall_restrictSetContent (hΩ : IsSetAlgebra Ω) (m : AddContent ℝ≥0∞ Ω)
    {X_seq : ℕ → Set X} (hX : ∀ k, X_seq k ∈ Ω) (huniv : (⋃ k, X_seq k) = Set.univ)
    (S : Set X) :
    (m.outerMeasure hΩ).IsCaratheodory S ↔
      ∀ k, ((restrictSetContent hΩ m (hX k)).outerMeasure hΩ).IsCaratheodory S := by
  let μ := m.outerMeasure hΩ
  let _ : MeasurableSpace X := μ.caratheodory
  simp_rw [isCaratheodory_restrictSetContent_iff hΩ m]
  refine ⟨fun hS k ↦ ?_, fun hSk ↦ ?_⟩
  · have hS' : MeasurableSet S := hS
    have hX' : MeasurableSet (X_seq k) := AddContent.isCaratheodory_outerMeasure_of_mem hΩ m (hX k)
    exact hS'.inter hX'
  · have hSk' : ∀ k, MeasurableSet (S ∩ X_seq k) := hSk
    have hU : (⋃ k, S ∩ X_seq k) = S := by rw [← inter_iUnion, huniv, inter_univ]
    rw [← hU]; exact MeasurableSet.iUnion hSk'

/-- For a $\sigma$-finite countably additive content $m$ on $\Omega$ with exhausting finite-mass
sequence $(X_k)_{k \in \mathbb{N}}$ in $\Omega$, a set $S \subseteq X$ is Carathéodory
measurable for $m$ if and only if for every $k$, $S$ belongs to the Cauchy-approximation closure of
the finite restricted content `restrictSetContent hΩ m (hX k)`. -/
theorem mem_cauchyClosure_iff_forall_restrictSetContent (hΩ : IsSetAlgebra Ω)
    (m : AddContent ℝ≥0∞ Ω) (hm : m.IsCountablyAdditive)
    {X_seq : ℕ → Set X} (hX : ∀ k, X_seq k ∈ Ω) (hmX : ∀ k, m (X_seq k) ≠ ∞)
    (huniv : (⋃ k, X_seq k) = Set.univ) (S : Set X) :
    (m.outerMeasure hΩ).IsCaratheodory S ↔
      ∀ k, S ∈ @AddContent.cauchyClosure _ _ hΩ (restrictSetContent hΩ m (hX k))
          (isFinite_restrictSetContent hΩ m (hX k) (hmX k)) := by
  rw [isCaratheodory_iff_forall_restrictSetContent hΩ m hX huniv S]
  refine forall_congr' fun k ↦ ?_
  have hm_k : (restrictSetContent hΩ m (hX k)).IsSigmaSubadditive :=
    (isCountablyAdditive_restrictSetContent hΩ m hm (hX k)).isSigmaSubadditive hΩ
  exact (@AddContent.mem_cauchyClosure_iff_isCaratheodory _ _ hΩ (restrictSetContent hΩ m (hX k))
    (isFinite_restrictSetContent hΩ m (hX k) (hmX k)) hm_k S).symm

end SigmaFiniteReduction

/-! ### 5. Joint Intended-Domain Non-Vacuity Witnesses -/

section IntendedDomainWitnesses

/-- Joint non-vacuity witness on `ℝ`: Lebesgue measure restricted to $[0, 1]$ on the Borel set
algebra simultaneously inhabits every hypothesis of the paper's finite main synthesis
(`completion_isomorphism_caratheodory_conclusion`), yielding nontrivial
isometries and $\sigma$-algebra lattice isomorphisms onto both $\widetilde{\mathbf{S}}/{\sim}$ and
$\mathcal{M}(\hat{m})$, and a nontrivial countable-type complete Heyting algebra. -/
theorem exists_arxiv_0806_2940_witness_real_lebesgue :
    let Ω : Set (Set ℝ) := {s : Set ℝ | MeasurableSet s}
    let hΩ : IsSetAlgebra Ω := isSetAlgebra_measurableSet (α := ℝ)
    let μ₀ : Measure ℝ := (volume : Measure ℝ).restrict (Icc (0 : ℝ) 1)
    let m : AddContent ℝ≥0∞ Ω := μ₀.toAddContent
    have hm : m.IsCountablyAdditive := isCountablyAdditive_toAddContent μ₀
    let hmσ := hm.isSigmaSubadditive hΩ
    let _ : MeasurableSpace ℝ := (m.outerMeasure hΩ).caratheodory
    let cba₁ := PremeasureCompletion.completeBooleanAlgebra hΩ m hmσ
    let cba₂ := AddContent.CauchyClosureQuotient.completeBooleanAlgebra hΩ m hmσ
    let cba₃ := MeasureAlgebra.completeBooleanAlgebraOfSFinite
      (μ := m.caratheodoryMeasure hΩ hmσ)
    m.IsFinite ∧ m.IsCountablyAdditive ∧ Nontrivial (PremeasureCompletion hΩ m) ∧
      (@Isometry (PremeasureCompletion hΩ m) (m.CauchyClosureQuotient hΩ) _
          (AddContent.CauchyClosureQuotient.instEMetricSpace hΩ m).toPseudoEMetricSpace
          (limitPointQuotientF hΩ m hm)) ∧
      (@IsSigmaAlgebraLatticeIso (PremeasureCompletion hΩ m) (m.CauchyClosureQuotient hΩ)
        cba₁.toCompleteLattice cba₂.toCompleteLattice
        (@compl (PremeasureCompletion hΩ m) cba₁.toBooleanAlgebra.toCompl)
        (@compl (m.CauchyClosureQuotient hΩ) cba₂.toBooleanAlgebra.toCompl)
        (limitPointQuotientF hΩ m hm)) ∧
      (@Isometry (PremeasureCompletion hΩ m) (MeasureAlgebra (m.caratheodoryMeasure hΩ hmσ)) _
        (@MeasureAlgebra.instMetricSpace ℝ (m.outerMeasure hΩ).caratheodory
          (m.caratheodoryMeasure hΩ hmσ) _).toPseudoEMetricSpace
        (toCaratheodoryMeasureAlgebra hΩ m hm)) ∧
      (@IsSigmaAlgebraLatticeIso (PremeasureCompletion hΩ m)
        (MeasureAlgebra (m.caratheodoryMeasure hΩ hmσ))
        cba₁.toCompleteLattice cba₃.toCompleteLattice
        (@compl (PremeasureCompletion hΩ m) cba₁.toBooleanAlgebra.toCompl)
        (@compl (MeasureAlgebra (m.caratheodoryMeasure hΩ hmσ)) cba₃.toBooleanAlgebra.toCompl)
        (toCaratheodoryMeasureAlgebra hΩ m hm)) ∧
      (∀ E, (@MeasureAlgebra.measure ℝ (m.outerMeasure hΩ).caratheodory
        (m.caratheodoryMeasure hΩ hmσ) (toCaratheodoryMeasureAlgebra hΩ m hm E)) = barMu E) ∧
      @IsCountableTypeCompleteHeytingAlgebra (PremeasureCompletion hΩ m) cba₁.toCompleteLattice ∧
      barMu (⊤ : PremeasureCompletion hΩ m) = 1 := by
  let Ω : Set (Set ℝ) := {s : Set ℝ | MeasurableSet s}
  let hΩ : IsSetAlgebra Ω := isSetAlgebra_measurableSet (α := ℝ)
  let μ₀ : Measure ℝ := (volume : Measure ℝ).restrict (Icc (0 : ℝ) 1)
  let m : AddContent ℝ≥0∞ Ω := μ₀.toAddContent
  have hm_fin : m.IsFinite := inferInstance
  have hm : m.IsCountablyAdditive := isCountablyAdditive_toAddContent μ₀
  have hnt : Nontrivial (PremeasureCompletion hΩ m) := by
    rw [PremeasureCompletion.nontrivial_iff]
    change μ₀ Set.univ ≠ 0
    rw [Measure.restrict_apply .univ, univ_inter, Real.volume_Icc]
    norm_num
  have htop : barMu (⊤ : PremeasureCompletion hΩ m) = 1 := by
    rw [barMu_top]
    change μ₀ Set.univ = 1
    rw [Measure.restrict_apply .univ, univ_inter, Real.volume_Icc]
    norm_num
  rcases completion_isomorphism_caratheodory_conclusion hΩ m hm with
    ⟨h1, h2, h3, h4, h5, h6⟩
  exact ⟨hm_fin, hm, hnt, h1, h2, h3, h4, h5, h6, htop⟩

/-- Joint non-vacuity witness for the $\sigma$-finite reduction on `ℕ`: counting measure on `ℕ` is
infinite, countably additive, and $\sigma$-finite (`IsSigmaFinitePremeasure`), and reduces
Carathéodory measurability to the Cauchy-approximation closures of finite restrictions on
`Finset.range k`. -/
theorem exists_arxiv_0806_2940_witness_sigma_finite_nat :
    let Ω : Set (Set ℕ) := Set.univ
    let hΩ : IsSetAlgebra Ω :=
      { empty_mem := mem_univ _
        compl_mem := fun _ _ ↦ mem_univ _
        union_mem := fun _ _ _ _ ↦ mem_univ _ }
    let m : AddContent ℝ≥0∞ Ω := Measure.count.toAddContent
    let X_seq : ℕ → Set ℕ := fun k ↦ ↑(Finset.range k)
    ¬ m.IsFinite ∧ m.IsCountablyAdditive ∧ IsSigmaFinitePremeasure Ω m ∧
      (∀ S : Set ℕ, (m.outerMeasure hΩ).IsCaratheodory S) ∧
      (∀ k, X_seq k ∈ Ω) ∧ (∀ k, m (X_seq k) ≠ ∞) ∧ (⋃ k, X_seq k) = Set.univ ∧
      ∀ (k : ℕ) (S : Set ℕ),
        (m.outerMeasure hΩ).IsCaratheodory S →
          S ∈ @AddContent.cauchyClosure _ _ hΩ (restrictSetContent hΩ m (mem_univ (X_seq k)))
            (isFinite_restrictSetContent hΩ m (mem_univ _) (by
              change Measure.count (↑(Finset.range k) : Set ℕ) ≠ ∞
              simp)) := by
  let Ω : Set (Set ℕ) := Set.univ
  let hΩ : IsSetAlgebra Ω :=
    { empty_mem := mem_univ _
      compl_mem := fun _ _ ↦ mem_univ _
      union_mem := fun _ _ _ _ ↦ mem_univ _ }
  let m : AddContent ℝ≥0∞ Ω := Measure.count.toAddContent
  have hm_not_fin : ¬ m.IsFinite := by
    intro hfin
    have htop : (Measure.count : Measure ℕ) Set.univ ≠ ∞ := hfin.univ_ne_top
    simp at htop
  have hm_ca : m.IsCountablyAdditive := by
    intro f _ hd _
    exact measure_iUnion hd fun n ↦ MeasurableSet.of_discrete
  let X₀ : ℕ → Set ℕ := fun k ↦ ↑(Finset.range k)
  have hX₀_mem : ∀ k, X₀ k ∈ Ω := fun _ ↦ mem_univ _
  have hX₀_mono : Monotone X₀ := fun i j hij ↦ Finset.coe_subset.mpr (Finset.range_mono hij)
  have hX₀_univ : (⋃ k, X₀ k) = Set.univ := by
    ext n; simp [X₀]
  have hX₀_fin : ∀ k, m (X₀ k) ≠ ∞ := fun k ↦ by
    change Measure.count (↑(Finset.range k) : Set ℕ) ≠ ∞
    simp
  have hsf : IsSigmaFinitePremeasure Ω m :=
    ⟨X₀, hX₀_mem, hX₀_mono, hX₀_univ, hX₀_fin⟩
  have hcar_all : ∀ S : Set ℕ, (m.outerMeasure hΩ).IsCaratheodory S := fun S ↦
    AddContent.isCaratheodory_outerMeasure_of_mem hΩ m (mem_univ S)
  refine ⟨hm_not_fin, hm_ca, hsf, hcar_all, hX₀_mem, hX₀_fin, hX₀_univ, fun k S hS ↦ ?_⟩
  exact (mem_cauchyClosure_iff_forall_restrictSetContent hΩ m hm_ca hX₀_mem hX₀_fin hX₀_univ S).mp
    hS k

end IntendedDomainWitnesses

end Papers.arxiv_0806_2940
