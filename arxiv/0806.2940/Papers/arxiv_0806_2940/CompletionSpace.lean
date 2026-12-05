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

public import Mathlib.MeasureTheory.Measure.AddContent
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import PaperLib.MeasureTheory.Measure.PremeasureCompletion.Basic
public import PaperLib.MeasureTheory.Measure.PremeasureCompletion.Completion
public import PaperLib.MeasureTheory.Measure.PremeasureCompletion.Isomorphism

/-!
# Completion Space of a Set Algebra and Its Measure Lattice

Formalization of Sections 1–4 of Jun Tanaka and Peter F. McLoughlin, *Construction of A Lattice on
the completion space of an algebra and an isomorphism to its Caratheodory Extension*
(`arXiv:0806.2940`, `main.tex`), built over the canonical
Fréchet–Nikodym completion `MeasureTheory.PremeasureCompletion` and its valuation and isomorphism
APIs.

## Main declarations (`namespace Papers.arxiv_0806_2940`)

- **Sections 1–2 (Completion valuation, $\mu$-Cauchy sequences, null equivalence, and limit
  points)**:
  `barMu`, `barMuReal`, `barMu_eq_barDist_bot_and_tendsto`,
  `barMuReal_eq_dist_bot_and_tendsto`, `IsMuCauchySeq`, `isMuCauchySeq_iff_cauchySeq`,
  `AeEqByOuterMeasure`, `aeEqByOuterMeasure_equivalence`, `limitPointF`,
  `limitPointF_mem_cauchyClosure`, `tendsto_outerMeasure_limitPointF`.
- **Section 3 (Lattice $\sigma$-algebras, complete Heyting algebras, and preliminary lemmas)**:
  `IsLatticeComplement`, `isLatticeComplement_compl`, `IsLatticeSigmaAlgebra`,
  `isLatticeSigmaAlgebra_compl`, `IsCompleteHeytingAlgebra`, `isCompleteHeytingAlgebra_iff_iSup`,
  `IsCompleteHeytingAlgebra.toFrameMinimalAxioms`,
  `isCompleteHeytingAlgebra_iff_nonempty_frameMinimalAxioms`,
  `IsCountableTypeCompleteHeytingAlgebra`, `IsCompleteHeytingAlgebra.toIsCountableType`,
  `isCountableTypeCompleteHeytingAlgebra_iff_nat`, `IsSigmaAlgebraLatticeIso`,
  `abs_measureReal_sub_le_measureReal_symmDiff_of_mem`,
  `cauchySeq_measureReal_of_isMuCauchySeq`, `outerMeasure_union_symmDiff_union_le`,
  `isMuCauchySeq_union_and_compl`.
- **Section 4 (Boolean and $\sigma$-algebra lattice structure on $\overline{\Omega}$ and
  countable additivity of $\bar{\mu}$)**:
  `elementOfSeq`, `elementOfSet`, `elementOfSeq_sup`, `elementOfSeq_inf`, `elementOfSeq_compl`,
  `inf_eq_bot_iff_barMu_eq_zero`, `le_iff_barMu_inf_compl_eq_zero`, `le_iff_inf_eq_left`,
  `elementOfSeq_sup_congr`, `elementOfSeq_compl_congr`, `elementOfSeq_inf_congr`,
  `isLatticeComplement_premeasureCompletion`, `barMu_sup_le`, `barMu_sup_of_disjoint`,
  `completion_booleanAlgebra_and_finitelyAdditive`, `barDist_eq_barMu_symmDiff`,
  `dist_eq_barMuReal_symmDiff`, `countableJoin`, `existsUnique_countableJoin_approx`,
  `erratum_le1_tail_counterexample_real`, `barMu_countableJoin_of_pairwise_disjoint`,
  `completion_isLatticeSigmaAlgebra_and_countablyAdditive`.

## Source correspondence

- `main.tex` (`arXiv:0806.2940`, Sections 1–4, lines 61–505):
  - Definition 1.1 (L120): `barMu`, `barMuReal`, `barMu_eq_barDist_bot_and_tendsto`,
    `barMuReal_eq_dist_bot_and_tendsto`.
  - Definition 1.2 (L130): `IsMuCauchySeq`, `isMuCauchySeq_iff`,
    `isMuCauchySeq_iff_forall_lt`, `isMuCauchySeq_iff_cauchySeq`.
  - Definition 1.3 (L137): `AeEqByOuterMeasure`, `aeEqByOuterMeasure_equivalence`.
  - Definition 2.1 (L164): `limitPointF`, `limitPointF_mem_cauchyClosure`,
    `tendsto_outerMeasure_limitPointF`.
  - Definition 2.2 (L173): `IsSigmaAlgebraLatticeIso`.
  - Section 3 lattice complement & Definition 3.1 (L195–213): `IsLatticeComplement`,
    `IsLatticeSigmaAlgebra`.
  - Definition 3.2 (L217): `IsCompleteHeytingAlgebra`, `IsCountableTypeCompleteHeytingAlgebra`.
  - Lemma 3.3 (L237): `cauchySeq_measureReal_of_isMuCauchySeq`,
    `abs_measureReal_sub_le_measureReal_symmDiff_of_mem`.
  - Lemma 3.4 (L253): `outerMeasure_union_symmDiff_union_le`.
  - Lemma 3.5 (L266): `isMuCauchySeq_union_and_compl`.
  - Definitions 4.1–4.2 (L290–300): `elementOfSeq`, `elementOfSet`, `elementOfSeq_sup`,
    `elementOfSeq_inf`, `elementOfSeq_compl`.
  - Remark 4.3 (L302): `inf_eq_bot_iff_barMu_eq_zero`, `le_iff_barMu_inf_compl_eq_zero`,
    `le_iff_inf_eq_left`.
  - Lemmas 4.4–4.6 (L310, L331, L345): `elementOfSeq_sup_congr`, `elementOfSeq_compl_congr`,
    `elementOfSeq_inf_congr`.
  - Lemma 4.7 (L358): `isLatticeComplement_premeasureCompletion`.
  - Lemma 4.8 (L368): `barMu_sup_le`.
  - Lemma 4.9 (L381): `barMu_sup_of_disjoint`.
  - Theorem 4.10 (L403): `completion_booleanAlgebra_and_finitelyAdditive`.
  - Remark 4.11 (L411): `barDist_eq_barMu_symmDiff`, `dist_eq_barMuReal_symmDiff`.
  - Lemma 4.12 (L415, repaired) and Definition 4.14 (L487): `countableJoin`,
    `existsUnique_countableJoin_approx`, `erratum_le1_tail_counterexample_real`.
  - Lemma 4.13 (L460): `barMu_countableJoin_of_pairwise_disjoint`.
  - Theorem 4.15 (L490): `completion_isLatticeSigmaAlgebra_and_countablyAdditive`.

## Formalization Notes

See `Papers/arxiv_0806_2940/README.md` (`## Formalization Notes`) for details:

- **Lemma 4.12 (`main.tex`, line 420)**: The displayed inequality
  bounds $\mu^*\bigl(\bigcup_{i=1}^\infty S_i \triangle \bigcup_{i=1}^{N_L} B^i_{K_L}\bigr)$ by
  $\mu^*\bigl(\bigcup_{i=N_L+1}^\infty S_i\bigr) +
  \mu^*\bigl(\bigcup_{i=1}^{N_L} S_i \triangle \bigcup_{i=1}^{N_L} B^i_{K_L}\bigr) < 1/L$.
  When the sets $S_i$ overlap with positive measure (e.g., $S_i = [0, 1]$ under restricted Lebesgue
  measure, see `erratum_le1_tail_counterexample_real`), the tail
  $\mu^*\bigl(\bigcup_{i=N_L+1}^\infty S_i\bigr)$ remains $1$ rather than tending to $0$. The
  sharp repaired bound in `existsUnique_countableJoin_approx` replaces
  $\bigcup_{i=N_L+1}^\infty S_i$ with the set difference
  $\bigl(\bigcup_{i=1}^\infty S_i\bigr) \setminus \bigl(\bigcup_{i=1}^{N_L} S_i\bigr)$, matching
  the subsequent completion limit proof.
- **Duplicate source labels in Lemmas 4.4 and 4.6 (lines 310 and 345)**: The source assigns the
  same LaTeX label key (`le:4`) to the well-definedness lemmas for $\vee$ and $\wedge$; both are
  formalized distinctly here as `elementOfSeq_sup_congr` and `elementOfSeq_inf_congr`.
-/

public section

namespace Papers.arxiv_0806_2940

open scoped ENNReal symmDiff Topology Function
open MeasureTheory Set Filter UniformSpace
open PaperLib PaperLib.MeasureTheory

/-! ### 1. Sections 1–2: Completion Measure, $\mu$-Cauchy Sequences, Null Equivalence, and $F$ -/

section SectionsOneTwo
variable {X : Type*} {Ω : Set (Set X)}
variable {hΩ : IsSetAlgebra Ω}
variable {m : AddContent ℝ≥0∞ Ω}
variable [m.IsFinite]
/-- The extended `ℝ≥0∞`-valued valuation $\bar{\mu}$ on `MeasureTheory.PremeasureCompletion hΩ m`,
agreeing with the distance to $\bot = E_\emptyset$ and the limit of $\mu(B_n)$ along any
representing Cauchy sequence. -/
@[expose] noncomputable def barMu (E : PremeasureCompletion hΩ m) : ℝ≥0∞ :=
  E.barMeasure
/-- Definitional unfolding of `barMu`. -/
lemma barMu_def (E : PremeasureCompletion hΩ m) : barMu E = E.barMeasure := rfl
/-- The extended real-valued valuation $\bar{\mu}_{\mathbb{R}}$ on
`MeasureTheory.PremeasureCompletion hΩ m`. -/
@[expose] noncomputable def barMuReal (E : PremeasureCompletion hΩ m) : ℝ :=
  E.barMeasureReal
/-- Definitional unfolding of `barMuReal`. -/
lemma barMuReal_def (E : PremeasureCompletion hΩ m) : barMuReal E = E.barMeasureReal := rfl
/-- `barMu` vanishes at $\bot = E_\emptyset$. -/
@[simp, grind =]
lemma barMu_bot : barMu (⊥ : PremeasureCompletion hΩ m) = 0 := by
  rw [barMu_def, PremeasureCompletion.barMeasure_bot]
/-- `barMu` at $\top = E_X$ equals $m(X)$. -/
@[simp, grind =]
lemma barMu_top : barMu (⊤ : PremeasureCompletion hΩ m) = m Set.univ := by
  rw [barMu_def, PremeasureCompletion.barMeasure_top]
/-- Strict positivity of `barMu`: $\bar{\mu}(E) = 0 \iff E = \bot$. -/
@[simp, grind =]
lemma barMu_eq_zero_iff {E : PremeasureCompletion hΩ m} : barMu E = 0 ↔ E = ⊥ := by
  rw [barMu_def, PremeasureCompletion.barMeasure_eq_zero_iff]
/-- Converting `barMu` via `ENNReal.toReal` yields `barMuReal`. -/
@[simp, grind =]
lemma toReal_barMu (E : PremeasureCompletion hΩ m) : (barMu E).toReal = barMuReal E := by
  rw [barMu_def, barMuReal_def, PremeasureCompletion.toReal_barMeasure]
/-- `barMu` is everywhere finite. -/
lemma barMu_ne_top (E : PremeasureCompletion hΩ m) : barMu E ≠ ∞ :=
  PremeasureCompletion.barMeasure_ne_top E
/-- `barMu` equals the extended distance to $\bot$. -/
lemma barMu_eq_edist_bot (E : PremeasureCompletion hΩ m) : barMu E = edist E ⊥ := by
  rw [barMu_def, PremeasureCompletion.edist_eq_barMeasure_symmDiff, symmDiff_bot]
/-- `barMuReal` equals the distance to $\bot$. -/
lemma barMuReal_eq_dist_bot (E : PremeasureCompletion hΩ m) : barMuReal E = dist E ⊥ := by
  rw [barMuReal_def, PremeasureCompletion.barMeasureReal_eq_dist_bot]
/-- Sequential characterization of $\bar{\mu}$: for any Cauchy sequence $(B_n)$ in
`MeasureTheory.PremeasureSet hΩ m` representing $E = \overline{\{B_n\}}$, $\bar{\mu}(E)$ equals
$\bar{d}^*(E, \bot)$, equals $\lim_{n \to \infty} m(B_n)$, and $m(B_n) \to \bar{\mu}(E)$. -/
theorem barMu_eq_barDist_bot_and_tendsto (B : ℕ → PremeasureSet hΩ m) (hBc : CauchySeq B) :
    barMu (UniformSpace.Completion.ofCauchySeq B hBc) =
        edist (UniformSpace.Completion.ofCauchySeq B hBc) ⊥ ∧
      barMu (UniformSpace.Completion.ofCauchySeq B hBc) =
        limUnder atTop (fun n ↦ m (B n).set) ∧
      Tendsto (fun n ↦ m (B n).set) atTop
        (𝓝 (barMu (UniformSpace.Completion.ofCauchySeq B hBc))) :=
  ⟨barMu_eq_edist_bot _,
    by rw [barMu_def, PremeasureCompletion.barMeasure_ofCauchySeq],
    by rw [barMu_def]; exact PremeasureCompletion.tendsto_barMeasure_ofCauchySeq B hBc⟩
/-- Real-valued sequential characterization of $\bar{\mu}_{\mathbb{R}}$: for any Cauchy sequence
$(B_n)$ in `MeasureTheory.PremeasureSet hΩ m` representing $E = \overline{\{B_n\}}$,
$\bar{\mu}_{\mathbb{R}}(E) = \bar{d}(E, \bot) = \lim_{n \to \infty} m(B_n).\mathrm{toReal}$. -/
theorem barMuReal_eq_dist_bot_and_tendsto (B : ℕ → PremeasureSet hΩ m) (hBc : CauchySeq B) :
    barMuReal (UniformSpace.Completion.ofCauchySeq B hBc) =
        dist (UniformSpace.Completion.ofCauchySeq B hBc) ⊥ ∧
      barMuReal (UniformSpace.Completion.ofCauchySeq B hBc) =
        limUnder atTop (fun n ↦ (m (B n).set).toReal) ∧
      Tendsto (fun n ↦ (m (B n).set).toReal) atTop
        (𝓝 (barMuReal (UniformSpace.Completion.ofCauchySeq B hBc))) :=
  ⟨barMuReal_eq_dist_bot _,
    by rw [barMuReal_def, PremeasureCompletion.barMeasureReal_ofCauchySeq],
    by rw [barMuReal_def]; exact PremeasureCompletion.tendsto_barMeasureReal_ofCauchySeq B hBc⟩
/-- A sequence $B : \mathbb{N} \to \mathcal{P}(X)$ is a $\mu$-Cauchy sequence if every $B_n$ lies
in $\Omega$ and the induced sequence in `MeasureTheory.PremeasureSet hΩ m` is Cauchy under the
Fréchet–Nikodym pseudometric $d(A, C) = m(A \triangle C).\mathrm{toReal}$. -/
@[expose] def IsMuCauchySeq {X : Type*} {Ω : Set (Set X)} (hΩ : IsSetAlgebra Ω)
    (m : AddContent ℝ≥0∞ Ω) [m.IsFinite] (B : ℕ → Set X) : Prop :=
  ∃ hB : ∀ n, B n ∈ Ω, CauchySeq (fun n ↦ (⟨B n, hB n⟩ : PremeasureSet hΩ m))
/-- Definitional unfolding of `IsMuCauchySeq`. -/
lemma isMuCauchySeq_def (hΩ : IsSetAlgebra Ω) (m : AddContent ℝ≥0∞ Ω) [m.IsFinite]
    (B : ℕ → Set X) :
    IsMuCauchySeq hΩ m B =
      ∃ hB : ∀ n, B n ∈ Ω, CauchySeq (fun n ↦ (⟨B n, hB n⟩ : PremeasureSet hΩ m)) := rfl
/-- Characterization of `IsMuCauchySeq` via joint convergence
$m(B_n \triangle B_k).\mathrm{toReal} \to 0$ as $n, k \to \infty$. -/
@[simp, grind =]
theorem isMuCauchySeq_iff (hΩ : IsSetAlgebra Ω) (m : AddContent ℝ≥0∞ Ω) [m.IsFinite]
    {B : ℕ → Set X} :
    IsMuCauchySeq hΩ m B ↔
      (∀ n, B n ∈ Ω) ∧ Tendsto (fun p : ℕ × ℕ ↦ (m (B p.1 ∆ B p.2)).toReal) atTop (𝓝 0) := by
  refine ⟨fun ⟨hB, hBc⟩ ↦ ⟨hB, ?_⟩, fun ⟨hB, ht⟩ ↦ ⟨hB, ?_⟩⟩
  · rw [cauchySeq_iff_tendsto_dist_atTop_0] at hBc; simpa only [PremeasureSet.dist_eq] using hBc
  · rw [cauchySeq_iff_tendsto_dist_atTop_0]; simpa only [PremeasureSet.dist_eq] using ht
/-- $\varepsilon$-$N$ characterization of `IsMuCauchySeq`. -/
theorem isMuCauchySeq_iff_forall_lt (hΩ : IsSetAlgebra Ω) (m : AddContent ℝ≥0∞ Ω) [m.IsFinite]
    {B : ℕ → Set X} :
    IsMuCauchySeq hΩ m B ↔
      (∀ n, B n ∈ Ω) ∧
        ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ k ≥ N, (m (B n ∆ B k)).toReal < ε := by
  refine ⟨fun ⟨hB, hBc⟩ ↦ ⟨hB, ?_⟩, fun ⟨hB, hε⟩ ↦ ⟨hB, ?_⟩⟩
  · simpa only [Metric.cauchySeq_iff, PremeasureSet.dist_eq] using hBc
  · simpa only [Metric.cauchySeq_iff, PremeasureSet.dist_eq] using hε
/-- Given termwise membership $B_n \in \Omega$, `IsMuCauchySeq hΩ m B` holds if and
only if the lifted sequence in `MeasureTheory.PremeasureSet hΩ m` is Cauchy. -/
theorem isMuCauchySeq_iff_cauchySeq (hΩ : IsSetAlgebra Ω) (m : AddContent ℝ≥0∞ Ω) [m.IsFinite]
    {B : ℕ → Set X} (hB : ∀ n, B n ∈ Ω) :
    IsMuCauchySeq hΩ m B ↔ CauchySeq (fun n ↦ (⟨B n, hB n⟩ : PremeasureSet hΩ m)) :=
  ⟨fun ⟨_, hc⟩ ↦ hc, fun hc ↦ ⟨hB, hc⟩⟩
/-- A sequence in `MeasureTheory.PremeasureSet hΩ m` is Cauchy if and only if its underlying sets
form a `IsMuCauchySeq`. -/
theorem isMuCauchySeq_premeasureSet_iff (B : ℕ → PremeasureSet hΩ m) :
    IsMuCauchySeq hΩ m (fun n ↦ (B n).set) ↔ CauchySeq B :=
  isMuCauchySeq_iff_cauchySeq hΩ m (fun n ↦ (B n).mem)
/-- Every term of a $\mu$-Cauchy sequence belongs to $\Omega$. -/
lemma IsMuCauchySeq.mem {B : ℕ → Set X} (hB : IsMuCauchySeq hΩ m B) (n : ℕ) : B n ∈ Ω :=
  hB.choose n
/-- The lifted sequence in `MeasureTheory.PremeasureSet hΩ m` associated with a $\mu$-Cauchy
sequence is Cauchy. -/
lemma IsMuCauchySeq.cauchySeq {B : ℕ → Set X} (hB : IsMuCauchySeq hΩ m B) :
    CauchySeq (fun n ↦ (⟨B n, hB.mem n⟩ : PremeasureSet hΩ m)) :=
  hB.choose_spec
end SectionsOneTwo
section NullEquiv
variable {X : Type*} {Ω : Set (Set X)}
/-- Outer-measure almost-everywhere equality $A = B\text{ a.e.}$ defined by
$m^*(A \triangle B) = 0$. -/
@[expose] def AeEqByOuterMeasure (hΩ : IsSetAlgebra Ω) (m : AddContent ℝ≥0∞ Ω)
    (A B : Set X) : Prop :=
  m.outerMeasure hΩ (A ∆ B) = 0
/-- Definitional unfolding of `AeEqByOuterMeasure`. -/
lemma aeEqByOuterMeasure_def (hΩ : IsSetAlgebra Ω) (m : AddContent ℝ≥0∞ Ω) (A B : Set X) :
    AeEqByOuterMeasure hΩ m A B = (m.outerMeasure hΩ (A ∆ B) = 0) := rfl
/-- Characterization of `AeEqByOuterMeasure`. -/
@[simp, grind =]
lemma aeEqByOuterMeasure_iff (hΩ : IsSetAlgebra Ω) (m : AddContent ℝ≥0∞ Ω) (A B : Set X) :
    AeEqByOuterMeasure hΩ m A B ↔ m.outerMeasure hΩ (A ∆ B) = 0 := Iff.rfl
/-- Reflexivity of `AeEqByOuterMeasure`. -/
@[refl]
lemma AeEqByOuterMeasure.refl (hΩ : IsSetAlgebra Ω) (m : AddContent ℝ≥0∞ Ω) (A : Set X) :
    AeEqByOuterMeasure hΩ m A A := by
  rw [aeEqByOuterMeasure_iff, symmDiff_self, Set.bot_eq_empty, measure_empty]
/-- Symmetry of `AeEqByOuterMeasure`. -/
@[symm]
lemma AeEqByOuterMeasure.symm {hΩ : IsSetAlgebra Ω} {m : AddContent ℝ≥0∞ Ω} {A B : Set X}
    (h : AeEqByOuterMeasure hΩ m A B) : AeEqByOuterMeasure hΩ m B A := by
  rw [aeEqByOuterMeasure_iff] at h ⊢; rwa [symmDiff_comm]
/-- Transitivity of `AeEqByOuterMeasure`. -/
@[trans]
lemma AeEqByOuterMeasure.trans {hΩ : IsSetAlgebra Ω} {m : AddContent ℝ≥0∞ Ω} {A B C : Set X}
    (hAB : AeEqByOuterMeasure hΩ m A B) (hBC : AeEqByOuterMeasure hΩ m B C) :
    AeEqByOuterMeasure hΩ m A C := by
  rw [aeEqByOuterMeasure_iff] at hAB hBC ⊢
  exact measure_mono_null (symmDiff_triangle A B C) (measure_union_null hAB hBC)
/-- `AeEqByOuterMeasure hΩ m` is an equivalence relation on `Set X`. -/
theorem aeEqByOuterMeasure_equivalence (hΩ : IsSetAlgebra Ω) (m : AddContent ℝ≥0∞ Ω) :
    Equivalence (AeEqByOuterMeasure hΩ m) :=
  ⟨AeEqByOuterMeasure.refl hΩ m, AeEqByOuterMeasure.symm, AeEqByOuterMeasure.trans⟩
/-- Outer-measure null equivalence agrees with `MeasureTheory.AddContent.aeSetoid` on
`m.cauchyClosure hΩ`. -/
lemma aeEqByOuterMeasure_iff_aeSetoid (hΩ : IsSetAlgebra Ω) (m : AddContent ℝ≥0∞ Ω) [m.IsFinite]
    (S₁ S₂ : {S : Set X // S ∈ m.cauchyClosure hΩ}) :
    AeEqByOuterMeasure hΩ m S₁.1 S₂.1 ↔ m.aeSetoid hΩ S₁ S₂ := by
  rw [aeEqByOuterMeasure_iff, AddContent.aeSetoid_rel_iff]
end NullEquiv
section LimitPointMap
variable {X : Type*} {Ω : Set (Set X)}
/-- Canonical limit-point map $F : \overline{\Omega} \to \mathcal{P}(X)$ assigning to each
element $E \in \overline{\Omega}$ a representative `Quotient.out` of its equivalence class in
$\widetilde{\mathbf{S}}/{\sim}$ under
`MeasureTheory.PremeasureCompletion.orderIsoCauchyClosureQuotient`. -/
@[expose] noncomputable def limitPointF (hΩ : IsSetAlgebra Ω) (m : AddContent ℝ≥0∞ Ω)
    [m.IsFinite] (hm : m.IsCountablyAdditive) (E : PremeasureCompletion hΩ m) : Set X :=
  (Quotient.out (PremeasureCompletion.orderIsoCauchyClosureQuotient hΩ m
    (hm.isSigmaSubadditive hΩ) E)).1
/-- Definitional unfolding of `limitPointF`. -/
lemma limitPointF_def (hΩ : IsSetAlgebra Ω) (m : AddContent ℝ≥0∞ Ω) [m.IsFinite]
    (hm : m.IsCountablyAdditive) (E : PremeasureCompletion hΩ m) :
    limitPointF hΩ m hm E =
      (Quotient.out (PremeasureCompletion.orderIsoCauchyClosureQuotient hΩ m
        (hm.isSigmaSubadditive hΩ) E)).1 := rfl
/-- The canonical limit set `limitPointF hΩ m hm E` belongs to the Cauchy-approximation closure
$\widetilde{\mathbf{S}}$. -/
theorem limitPointF_mem_cauchyClosure (hΩ : IsSetAlgebra Ω) (m : AddContent ℝ≥0∞ Ω)
    [m.IsFinite] (hm : m.IsCountablyAdditive) (E : PremeasureCompletion hΩ m) :
    limitPointF hΩ m hm E ∈ m.cauchyClosure hΩ := by
  rw [limitPointF_def]
  exact (Quotient.out (PremeasureCompletion.orderIsoCauchyClosureQuotient hΩ m
    (hm.isSigmaSubadditive hΩ) E)).2
/-- The quotient class of `limitPointF hΩ m hm E` in $\widetilde{\mathbf{S}}/{\sim}$ equals
`PremeasureCompletion.orderIsoCauchyClosureQuotient hΩ m (hm.isSigmaSubadditive hΩ) E`. -/
@[simp, grind =]
theorem cauchyClosureQuotient_mk_limitPointF (hΩ : IsSetAlgebra Ω) (m : AddContent ℝ≥0∞ Ω)
    [m.IsFinite] (hm : m.IsCountablyAdditive) (E : PremeasureCompletion hΩ m) :
    AddContent.CauchyClosureQuotient.mk hΩ m (limitPointF hΩ m hm E)
        (limitPointF_mem_cauchyClosure hΩ m hm E) =
      PremeasureCompletion.orderIsoCauchyClosureQuotient hΩ m (hm.isSigmaSubadditive hΩ) E := by
  rw [AddContent.CauchyClosureQuotient.mk_def]; exact Quotient.out_eq _
/-- Any Cauchy sequence $(B_n)$ in `MeasureTheory.PremeasureSet hΩ m` representing $E$
converges in outer measure to `limitPointF hΩ m hm E`:
$m^*(B_n \triangle F(E)).\mathrm{toReal} \to 0$. -/
theorem tendsto_outerMeasure_limitPointF (hΩ : IsSetAlgebra Ω) (m : AddContent ℝ≥0∞ Ω)
    [m.IsFinite] (hm : m.IsCountablyAdditive) {E : PremeasureCompletion hΩ m}
    {B : ℕ → PremeasureSet hΩ m} (hBc : CauchySeq B)
    (hBE : UniformSpace.Completion.ofCauchySeq B hBc = E) :
    Tendsto (fun n ↦ (m.outerMeasure hΩ ((B n).set ∆ limitPointF hΩ m hm E)).toReal)
      atTop (𝓝 0) := by
  have hmσ : m.IsSigmaSubadditive := hm.isSigmaSubadditive hΩ
  let S : Set X := limitPointF hΩ m hm E
  have hS_cl : S ∈ m.cauchyClosure hΩ := limitPointF_mem_cauchyClosure hΩ m hm E
  obtain ⟨A, hAc, hAS⟩ := (AddContent.mem_cauchyClosure_iff hΩ m).mp hS_cl
  have hS_meas : MeasurableSet[(m.outerMeasure hΩ).caratheodory] S :=
    (AddContent.measurableSet_caratheodory_iff_mem_cauchyClosure hΩ m hmσ).mpr hS_cl
  have hΦ_A : PremeasureCompletion.toMeasureAlgebra hΩ m hmσ
      (UniformSpace.Completion.ofCauchySeq A hAc) =
      @MeasureAlgebra.mk X (m.outerMeasure hΩ).caratheodory (m.caratheodoryMeasure hΩ hmσ)
        S hS_meas :=
    PremeasureCompletion.toMeasureAlgebra_ofCauchySeq_eq_mk hΩ m hmσ hAc hS_meas hAS
  have hΦ_E : PremeasureCompletion.toMeasureAlgebra hΩ m hmσ E =
      @MeasureAlgebra.mk X (m.outerMeasure hΩ).caratheodory (m.caratheodoryMeasure hΩ hmσ)
        S hS_meas := by
    have hq := congrArg (AddContent.cauchyClosureQuotientOrderIsoMeasureAlgebra hΩ m hmσ)
      (cauchyClosureQuotient_mk_limitPointF hΩ m hm E)
    rw [AddContent.cauchyClosureQuotientOrderIsoMeasureAlgebra_apply_mk,
      PremeasureCompletion.orderIsoCauchyClosureQuotient_def, OrderIso.trans_apply,
      OrderIso.apply_symm_apply, PremeasureCompletion.orderIsoMeasureAlgebra_apply] at hq
    exact hq.symm
  have hEA : UniformSpace.Completion.ofCauchySeq B hBc =
      UniformSpace.Completion.ofCauchySeq A hAc := by
    rw [hBE]; exact PremeasureCompletion.injective_toMeasureAlgebra hΩ m hmσ (hΦ_E.trans hΦ_A.symm)
  have hBA : Tendsto (fun n ↦ dist (B n) (A n)) atTop (𝓝 0) :=
    (UniformSpace.Completion.ofCauchySeq_eq_iff B hBc A hAc).mp hEA
  refine squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg) (fun n ↦ ?_)
    (by simpa using hBA.add hAS)
  have htri : m.outerMeasure hΩ ((B n).set ∆ S) ≤
      m.outerMeasure hΩ ((B n).set ∆ (A n).set) + m.outerMeasure hΩ ((A n).set ∆ S) :=
    ((m.outerMeasure hΩ).mono (symmDiff_triangle (B n).set (A n).set S)).trans
      (measure_union_le (μ := m.outerMeasure hΩ) _ _)
  have hle := ENNReal.toReal_le_add htri
    (AddContent.outerMeasure_ne_top hΩ m _) (AddContent.outerMeasure_ne_top hΩ m _)
  rwa [← PremeasureSet.dist_eq_outerMeasure_symmDiff hmσ] at hle
/-- Uniqueness of the limit point up to `AeEqByOuterMeasure`: if $(B_n)$ represents
$E$ and $m^*(B_n \triangle S).\mathrm{toReal} \to 0$, then $F(E) = S$ a.e. -/
theorem aeEqByOuterMeasure_limitPointF_of_tendsto (hΩ : IsSetAlgebra Ω) (m : AddContent ℝ≥0∞ Ω)
    [m.IsFinite] (hm : m.IsCountablyAdditive) {E : PremeasureCompletion hΩ m}
    {B : ℕ → PremeasureSet hΩ m} (hBc : CauchySeq B)
    (hBE : UniformSpace.Completion.ofCauchySeq B hBc = E) {S : Set X}
    (hBS : Tendsto (fun n ↦ (m.outerMeasure hΩ ((B n).set ∆ S)).toReal) atTop (𝓝 0)) :
    AeEqByOuterMeasure hΩ m (limitPointF hΩ m hm E) S := by
  have hBF := tendsto_outerMeasure_limitPointF hΩ m hm hBc hBE
  have h0 : (m.outerMeasure hΩ (limitPointF hΩ m hm E ∆ S)).toReal = 0 := by
    refine le_antisymm ?_ ENNReal.toReal_nonneg
    refine ge_of_tendsto (by simpa using hBF.add hBS) (Eventually.of_forall fun n ↦ ?_)
    have hsub : limitPointF hΩ m hm E ∆ S ⊆
        (limitPointF hΩ m hm E ∆ (B n).set) ∪ ((B n).set ∆ S) :=
      symmDiff_triangle _ (B n).set _
    have htri := ((m.outerMeasure hΩ).mono hsub).trans
      (measure_union_le (μ := m.outerMeasure hΩ) _ _)
    have hle := ENNReal.toReal_le_add htri
      (AddContent.outerMeasure_ne_top hΩ m _) (AddContent.outerMeasure_ne_top hΩ m _)
    rwa [symmDiff_comm (limitPointF hΩ m hm E) (B n).set] at hle
  rw [aeEqByOuterMeasure_iff, ← ENNReal.ofReal_toReal (AddContent.outerMeasure_ne_top hΩ m _),
    h0, ENNReal.ofReal_zero]
end LimitPointMap

/-! ### 2. Section 3: Lattice $\sigma$-Algebras, Complete Heyting Algebras, and Lemmas -/

section LatticeDefinitions
universe u
/-- A unary operator $c : L \to L$ on a bounded lattice is a *lattice complement* if it satisfies
complementation ($c(x) \sqcap x = \bot$, $c(x) \sqcup x = \top$), antitonicity, and
involutivity. -/
@[expose] def IsLatticeComplement {L : Type*} [Lattice L] [BoundedOrder L] (c : L → L) : Prop :=
  (∀ x, c x ⊓ x = ⊥ ∧ c x ⊔ x = ⊤) ∧ (∀ x y, x ≤ y → c y ≤ c x) ∧ (∀ x, c (c x) = x)
/-- Definitional unfolding of `IsLatticeComplement`. -/
lemma isLatticeComplement_def {L : Type*} [Lattice L] [BoundedOrder L] (c : L → L) :
    IsLatticeComplement c =
      ((∀ x, c x ⊓ x = ⊥ ∧ c x ⊔ x = ⊤) ∧ (∀ x y, x ≤ y → c y ≤ c x) ∧ (∀ x, c (c x) = x)) :=
  rfl
/-- Characterization of `IsLatticeComplement`. -/
@[simp, grind =]
lemma isLatticeComplement_iff {L : Type*} [Lattice L] [BoundedOrder L] (c : L → L) :
    IsLatticeComplement c ↔
      (∀ x, c x ⊓ x = ⊥ ∧ c x ⊔ x = ⊤) ∧ (∀ x y, x ≤ y → c y ≤ c x) ∧ (∀ x, c (c x) = x) :=
  Iff.rfl
/-- Boolean complementation on any `BooleanAlgebra` is a lattice complement. -/
theorem isLatticeComplement_compl {L : Type*} [BooleanAlgebra L] :
    IsLatticeComplement (Compl.compl : L → L) :=
  ⟨fun x ↦ ⟨compl_inf_self x, compl_sup_eq_top⟩, fun _ _ h ↦ compl_le_compl h, compl_compl⟩
/-- A complete lattice $L$ equipped with an operator $c : L \to L$ is a *lattice $\sigma$-algebra*
if $c$ is a lattice complement and $L$ contains the supremum of every countable sequence. -/
@[expose] def IsLatticeSigmaAlgebra (L : Type*) [CompleteLattice L] (c : L → L) : Prop :=
  IsLatticeComplement c ∧ ∀ f : ℕ → L, ∃ s : L, IsLUB (Set.range f) s
/-- Definitional unfolding of `IsLatticeSigmaAlgebra`. -/
lemma isLatticeSigmaAlgebra_def (L : Type*) [CompleteLattice L] (c : L → L) :
    IsLatticeSigmaAlgebra L c =
      (IsLatticeComplement c ∧ ∀ f : ℕ → L, ∃ s : L, IsLUB (Set.range f) s) := rfl
/-- Characterization of `IsLatticeSigmaAlgebra`. -/
@[simp, grind =]
lemma isLatticeSigmaAlgebra_iff (L : Type*) [CompleteLattice L] (c : L → L) :
    IsLatticeSigmaAlgebra L c ↔
      IsLatticeComplement c ∧ ∀ f : ℕ → L, ∃ s : L, IsLUB (Set.range f) s := Iff.rfl
/-- Every lattice complement on a `CompleteLattice` makes it a lattice $\sigma$-algebra. -/
theorem isLatticeSigmaAlgebra_of_isLatticeComplement {L : Type*} [CompleteLattice L] {c : L → L}
    (hc : IsLatticeComplement c) : IsLatticeSigmaAlgebra L c :=
  ⟨hc, fun f ↦ ⟨⨆ i, f i, isLUB_iSup⟩⟩
/-- Every `CompleteBooleanAlgebra` is a lattice $\sigma$-algebra under `Compl.compl`. -/
theorem isLatticeSigmaAlgebra_compl {L : Type*} [CompleteBooleanAlgebra L] :
    IsLatticeSigmaAlgebra L Compl.compl :=
  isLatticeSigmaAlgebra_of_isLatticeComplement isLatticeComplement_compl
/-- A complete lattice $L$ is a *complete Heyting algebra* (cHa) if binary meets distribute over
arbitrary suprema: $\bigsqcup_{x \in S} (x \sqcap y) = (\bigsqcup S) \sqcap y$. -/
@[expose] def IsCompleteHeytingAlgebra (L : Type*) [CompleteLattice L] : Prop :=
  ∀ (S : Set L) (y : L), (⨆ x ∈ S, x ⊓ y) = sSup S ⊓ y
/-- Definitional unfolding of `IsCompleteHeytingAlgebra`. -/
lemma isCompleteHeytingAlgebra_def (L : Type*) [CompleteLattice L] :
    IsCompleteHeytingAlgebra L = (∀ (S : Set L) (y : L), (⨆ x ∈ S, x ⊓ y) = sSup S ⊓ y) := rfl
/-- Characterization of `IsCompleteHeytingAlgebra`. -/
@[simp, grind =]
lemma isCompleteHeytingAlgebra_iff (L : Type*) [CompleteLattice L] :
    IsCompleteHeytingAlgebra L ↔ ∀ (S : Set L) (y : L), (⨆ x ∈ S, x ⊓ y) = sSup S ⊓ y := Iff.rfl
/-- Distributivity of meet over indexed suprema for arbitrary index types in a complete Heyting
algebra. -/
theorem IsCompleteHeytingAlgebra.iSup_inf_eq {L : Type*} [CompleteLattice L]
    (hL : IsCompleteHeytingAlgebra L) {ι : Sort*} (x : ι → L) (y : L) :
    (⨆ i, x i ⊓ y) = (⨆ i, x i) ⊓ y := by
  calc
    (⨆ i, x i ⊓ y) = ⨆ z ∈ Set.range x, z ⊓ y := (iSup_range (f := x) (g := fun z ↦ z ⊓ y)).symm
    _ = sSup (Set.range x) ⊓ y := hL (Set.range x) y
    _ = (⨆ i, x i) ⊓ y := rfl
/-- Equivalence of `IsCompleteHeytingAlgebra` with indexed supremum
distributivity. -/
theorem isCompleteHeytingAlgebra_iff_iSup {L : Type u} [CompleteLattice L] :
    IsCompleteHeytingAlgebra L ↔
      ∀ {ι : Type u} (x : ι → L) (y : L), (⨆ i, x i ⊓ y) = (⨆ i, x i) ⊓ y := by
  refine ⟨fun h _ x y ↦ h.iSup_inf_eq x y, fun h S y ↦ ?_⟩
  rw [← iSup_subtype'' S (fun x ↦ x ⊓ y), h Subtype.val y, sSup_eq_iSup']
/-- Construct `Order.Frame.MinimalAxioms L` from `IsCompleteHeytingAlgebra L`. -/
theorem IsCompleteHeytingAlgebra.toFrameMinimalAxioms {L : Type*} [CompleteLattice L]
    (hL : IsCompleteHeytingAlgebra L) : Order.Frame.MinimalAxioms L where
  inf_sSup_le_iSup_inf a s := by
    rw [inf_comm, ← hL s a]; exact iSup₂_mono fun b _ ↦ le_of_eq (inf_comm (a := b) (b := a))
/-- Construct `IsCompleteHeytingAlgebra L` from `Order.Frame.MinimalAxioms L`. -/
theorem isCompleteHeytingAlgebra_of_frameMinimalAxioms {L : Type*} [CompleteLattice L]
    (h : Order.Frame.MinimalAxioms L) : IsCompleteHeytingAlgebra L := fun S y ↦ by
  refine le_antisymm (iSup₂_le fun x hx ↦ inf_le_inf_right y (le_sSup hx)) ?_
  rw [inf_comm]
  exact (h.inf_sSup_le_iSup_inf y S).trans
    (iSup₂_mono fun x _ ↦ le_of_eq (inf_comm (a := y) (b := x)))
/-- Equivalence between `IsCompleteHeytingAlgebra L` and
`Nonempty (Order.Frame.MinimalAxioms L)`. -/
theorem isCompleteHeytingAlgebra_iff_nonempty_frameMinimalAxioms {L : Type*} [CompleteLattice L] :
    IsCompleteHeytingAlgebra L ↔ Nonempty (Order.Frame.MinimalAxioms L) :=
  ⟨fun h ↦ ⟨h.toFrameMinimalAxioms⟩, fun ⟨h⟩ ↦ isCompleteHeytingAlgebra_of_frameMinimalAxioms h⟩
/-- Every `Order.Frame` is a `IsCompleteHeytingAlgebra`. -/
theorem isCompleteHeytingAlgebra_of_frame {L : Type*} [Order.Frame L] :
    IsCompleteHeytingAlgebra L :=
  isCompleteHeytingAlgebra_of_frameMinimalAxioms Order.Frame.MinimalAxioms.of
/-- A complete lattice $L$ is a *complete Heyting algebra of countable type* if binary meets
distribute over countable suprema. -/
@[expose] def IsCountableTypeCompleteHeytingAlgebra (L : Type*) [CompleteLattice L] : Prop :=
  ∀ {ι : Type} [Countable ι] (x : ι → L) (y : L), (⨆ i, x i ⊓ y) = (⨆ i, x i) ⊓ y
/-- Definitional unfolding of `IsCountableTypeCompleteHeytingAlgebra`. -/
lemma isCountableTypeCompleteHeytingAlgebra_def (L : Type*) [CompleteLattice L] :
    IsCountableTypeCompleteHeytingAlgebra L =
      (∀ {ι : Type} [Countable ι] (x : ι → L) (y : L), (⨆ i, x i ⊓ y) = (⨆ i, x i) ⊓ y) := rfl
/-- Characterization of `IsCountableTypeCompleteHeytingAlgebra`. -/
@[simp, grind =]
lemma isCountableTypeCompleteHeytingAlgebra_iff (L : Type*) [CompleteLattice L] :
    IsCountableTypeCompleteHeytingAlgebra L ↔
      ∀ {ι : Type} [Countable ι] (x : ι → L) (y : L), (⨆ i, x i ⊓ y) = (⨆ i, x i) ⊓ y := Iff.rfl
/-- Every complete Heyting algebra is in particular of countable type. -/
theorem IsCompleteHeytingAlgebra.toIsCountableType {L : Type*} [CompleteLattice L]
    (hL : IsCompleteHeytingAlgebra L) : IsCountableTypeCompleteHeytingAlgebra L :=
  fun {_} _ x y ↦ hL.iSup_inf_eq x y
/-- Distributivity over countable suprema in any universe for a countable-type complete Heyting
algebra. -/
theorem IsCountableTypeCompleteHeytingAlgebra.iSup_inf_eq {L : Type*} [CompleteLattice L]
    (hL : IsCountableTypeCompleteHeytingAlgebra L) {ι : Sort*} [Countable ι]
    (x : ι → L) (y : L) : (⨆ i, x i ⊓ y) = (⨆ i, x i) ⊓ y := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp
  · obtain ⟨f, hf⟩ := exists_surjective_nat ι
    rw [← hf.iSup_comp (fun i ↦ x i ⊓ y), ← hf.iSup_comp x]; exact hL (fun n ↦ x (f n)) y
/-- Equivalence of `IsCountableTypeCompleteHeytingAlgebra` with $\mathbb{N}$-indexed
supremum distributivity. -/
theorem isCountableTypeCompleteHeytingAlgebra_iff_nat {L : Type*} [CompleteLattice L] :
    IsCountableTypeCompleteHeytingAlgebra L ↔
      ∀ (x : ℕ → L) (y : L), (⨆ i, x i ⊓ y) = (⨆ i, x i) ⊓ y := by
  refine ⟨fun h x y ↦ h x y, fun h ι _ x y ↦ ?_⟩
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp
  · obtain ⟨f, hf⟩ := exists_surjective_nat ι
    rw [← hf.iSup_comp (fun i ↦ x i ⊓ y), ← hf.iSup_comp x]; exact h (fun n ↦ x (f n)) y
/-- A map $H : L_1 \to L_2$ between lattice $\sigma$-algebras is a *$\sigma$-algebra lattice
isomorphism* if it is bijective and preserves binary joins, countable joins, binary meets, and
lattice complements. -/
@[expose] def IsSigmaAlgebraLatticeIso {L₁ L₂ : Type*} [CompleteLattice L₁] [CompleteLattice L₂]
    (c₁ : L₁ → L₁) (c₂ : L₂ → L₂) (H : L₁ → L₂) : Prop :=
  IsLatticeSigmaAlgebra L₁ c₁ ∧ IsLatticeSigmaAlgebra L₂ c₂ ∧ Function.Bijective H ∧
    (∀ a b, H (a ⊔ b) = H a ⊔ H b) ∧ (∀ a : ℕ → L₁, H (⨆ i, a i) = ⨆ i, H (a i)) ∧
    (∀ a b, H (a ⊓ b) = H a ⊓ H b) ∧ (∀ a, H (c₁ a) = c₂ (H a))
/-- Definitional unfolding of `IsSigmaAlgebraLatticeIso`. -/
lemma isSigmaAlgebraLatticeIso_def {L₁ L₂ : Type*} [CompleteLattice L₁] [CompleteLattice L₂]
    (c₁ : L₁ → L₁) (c₂ : L₂ → L₂) (H : L₁ → L₂) :
    IsSigmaAlgebraLatticeIso c₁ c₂ H =
      (IsLatticeSigmaAlgebra L₁ c₁ ∧ IsLatticeSigmaAlgebra L₂ c₂ ∧ Function.Bijective H ∧
        (∀ a b, H (a ⊔ b) = H a ⊔ H b) ∧ (∀ a : ℕ → L₁, H (⨆ i, a i) = ⨆ i, H (a i)) ∧
        (∀ a b, H (a ⊓ b) = H a ⊓ H b) ∧ (∀ a, H (c₁ a) = c₂ (H a))) := rfl
/-- Characterization of `IsSigmaAlgebraLatticeIso`. -/
@[simp, grind =]
lemma isSigmaAlgebraLatticeIso_iff {L₁ L₂ : Type*} [CompleteLattice L₁] [CompleteLattice L₂]
    (c₁ : L₁ → L₁) (c₂ : L₂ → L₂) (H : L₁ → L₂) :
    IsSigmaAlgebraLatticeIso c₁ c₂ H ↔
      IsLatticeSigmaAlgebra L₁ c₁ ∧ IsLatticeSigmaAlgebra L₂ c₂ ∧ Function.Bijective H ∧
        (∀ a b, H (a ⊔ b) = H a ⊔ H b) ∧ (∀ a : ℕ → L₁, H (⨆ i, a i) = ⨆ i, H (a i)) ∧
        (∀ a b, H (a ⊓ b) = H a ⊓ H b) ∧ (∀ a, H (c₁ a) = c₂ (H a)) := Iff.rfl
/-- Every order isomorphism between complete Boolean algebras is a $\sigma$-algebra lattice
isomorphism. -/
theorem isSigmaAlgebraLatticeIso_of_orderIso {L₁ L₂ : Type*} [CompleteBooleanAlgebra L₁]
    [CompleteBooleanAlgebra L₂] (e : L₁ ≃o L₂) :
    IsSigmaAlgebraLatticeIso (Compl.compl : L₁ → L₁) (Compl.compl : L₂ → L₂) e := by
  refine ⟨isLatticeSigmaAlgebra_compl, isLatticeSigmaAlgebra_compl, e.bijective,
    fun a b ↦ map_sup e a b, fun a ↦ map_iSup e a, fun a b ↦ map_inf e a b, fun a ↦ ?_⟩
  refine IsCompl.eq_compl ⟨?_, ?_⟩
  · rw [disjoint_iff, ← map_inf e, compl_inf_self, BotHomClass.map_bot]
  · rw [codisjoint_iff, ← map_sup e, compl_sup_eq_top, TopHomClass.map_top]
end LatticeDefinitions
section PreliminaryLemmas
variable {X : Type*} {Ω : Set (Set X)}
variable (hΩ : IsSetAlgebra Ω)
variable (m : AddContent ℝ≥0∞ Ω)
variable [m.IsFinite]
include hΩ in
/-- For sets $A, B \in \Omega$, $|\mu(A).\mathrm{toReal} - \mu(B).\mathrm{toReal}| \le
\mu(A \triangle B).\mathrm{toReal}$. -/
theorem abs_measureReal_sub_le_measureReal_symmDiff_of_mem {A B : Set X} (hA : A ∈ Ω)
    (hB : B ∈ Ω) :
    |(m A).toReal - (m B).toReal| ≤ (m (A ∆ B)).toReal := by
  simpa only [Real.dist_eq, PremeasureSet.dist_eq, NNReal.coe_one, one_mul] using
    (PremeasureSet.lipschitzWith_measureReal (hΩ := hΩ) (m := m)).dist_le_mul ⟨A, hA⟩ ⟨B, hB⟩
/-- If $(B_n)$ is a $\mu$-Cauchy sequence, then $(\mu(B_n).\mathrm{toReal})$ is a Cauchy sequence
of real numbers. -/
theorem cauchySeq_measureReal_of_isMuCauchySeq {B : ℕ → Set X} (hB : IsMuCauchySeq hΩ m B) :
    CauchySeq (fun n ↦ (m (B n)).toReal) :=
  PremeasureSet.lipschitzWith_measureReal.uniformContinuous.comp_cauchySeq hB.cauchySeq
/-- Joint union distance bound in outer measure: for $A_1, A_2, A_3, A_4 \in \Omega$,
$\mu^*((A_1 \cup A_2) \triangle (A_3 \cup A_4)).\mathrm{toReal} \le
\mu^*(A_1 \triangle A_3).\mathrm{toReal} + \mu^*(A_2 \triangle A_4).\mathrm{toReal}$. -/
theorem outerMeasure_union_symmDiff_union_le (hm : m.IsCountablyAdditive)
    {A₁ A₂ A₃ A₄ : Set X} (h₁ : A₁ ∈ Ω) (h₂ : A₂ ∈ Ω) (h₃ : A₃ ∈ Ω) (h₄ : A₄ ∈ Ω) :
    (m.outerMeasure hΩ ((A₁ ∪ A₂) ∆ (A₃ ∪ A₄))).toReal ≤
      (m.outerMeasure hΩ (A₁ ∆ A₃)).toReal + (m.outerMeasure hΩ (A₂ ∆ A₄)).toReal := by
  have hmσ := hm.isSigmaSubadditive hΩ
  have hdist := PremeasureSet.dist_sup_sup_le (hΩ := hΩ) (m := m)
    ⟨A₁, h₁⟩ ⟨A₂, h₂⟩ ⟨A₃, h₃⟩ ⟨A₄, h₄⟩
  simpa only [PremeasureSet.sup_set, PremeasureSet.dist_eq_outerMeasure_symmDiff hmσ] using hdist
/-- Termwise union of two $\mu$-Cauchy sequences is $\mu$-Cauchy. -/
theorem IsMuCauchySeq.union {Bα Bγ : ℕ → Set X}
    (hα : IsMuCauchySeq hΩ m Bα) (hγ : IsMuCauchySeq hΩ m Bγ) :
    IsMuCauchySeq hΩ m (fun n ↦ Bα n ∪ Bγ n) := by
  refine (isMuCauchySeq_iff_cauchySeq hΩ m fun n ↦
    hΩ.union_mem (hα.mem n) (hγ.mem n)).mpr ?_
  exact PremeasureSet.lipschitzWith_sup.uniformContinuous.comp_cauchySeq
    (hα.cauchySeq.prodMk hγ.cauchySeq)
/-- Termwise intersection of two $\mu$-Cauchy sequences is $\mu$-Cauchy. -/
theorem IsMuCauchySeq.inter {Bα Bγ : ℕ → Set X}
    (hα : IsMuCauchySeq hΩ m Bα) (hγ : IsMuCauchySeq hΩ m Bγ) :
    IsMuCauchySeq hΩ m (fun n ↦ Bα n ∩ Bγ n) := by
  refine (isMuCauchySeq_iff_cauchySeq hΩ m fun n ↦
    hΩ.inter_mem (hα.mem n) (hγ.mem n)).mpr ?_
  exact PremeasureSet.lipschitzWith_inf.uniformContinuous.comp_cauchySeq
    (hα.cauchySeq.prodMk hγ.cauchySeq)
/-- Termwise complement of a $\mu$-Cauchy sequence is $\mu$-Cauchy. -/
theorem IsMuCauchySeq.compl {Bα : ℕ → Set X} (hα : IsMuCauchySeq hΩ m Bα) :
    IsMuCauchySeq hΩ m (fun n ↦ (Bα n)ᶜ) := by
  refine (isMuCauchySeq_iff_cauchySeq hΩ m fun n ↦ hΩ.compl_mem (hα.mem n)).mpr ?_
  exact PremeasureSet.isometry_compl.uniformContinuous.comp_cauchySeq hα.cauchySeq
/-- Closure of $\mu$-Cauchy sequences under termwise union, intersection, and complementation. -/
theorem isMuCauchySeq_union_and_compl {Bα Bγ : ℕ → Set X}
    (hα : IsMuCauchySeq hΩ m Bα) (hγ : IsMuCauchySeq hΩ m Bγ) :
    IsMuCauchySeq hΩ m (fun n ↦ Bα n ∪ Bγ n) ∧
      IsMuCauchySeq hΩ m (fun n ↦ Bα n ∩ Bγ n) ∧
      IsMuCauchySeq hΩ m (fun n ↦ (Bα n)ᶜ) :=
  ⟨hα.union hΩ m hγ, hα.inter hΩ m hγ, hα.compl hΩ m⟩
end PreliminaryLemmas

/-! ### 3. Section 4: Completion Lattice, Valuation Properties, and Countable Additivity -/

section CompletionLattice

variable {X : Type*} {Ω : Set (Set X)}
variable (hΩ : IsSetAlgebra Ω)
variable (m : AddContent ℝ≥0∞ Ω)
variable [m.IsFinite]

/-- Element $E_\alpha = \overline{\{B_n\}} \in \overline{\Omega}$ represented by a Cauchy sequence
$(B_n)$ in `MeasureTheory.PremeasureSet hΩ m`. -/
@[expose] noncomputable def elementOfSeq (B : ℕ → PremeasureSet hΩ m) (hBc : CauchySeq B) :
    PremeasureCompletion hΩ m :=
  UniformSpace.Completion.ofCauchySeq B hBc
/-- Definitional unfolding of `elementOfSeq`. -/
lemma elementOfSeq_def (B : ℕ → PremeasureSet hΩ m) (hBc : CauchySeq B) :
    elementOfSeq hΩ m B hBc = UniformSpace.Completion.ofCauchySeq B hBc := rfl
/-- Canonical element $E_A = \overline{\{A\}} \in \overline{\Omega}$ associated with
$A \in \Omega$. -/
@[expose] noncomputable def elementOfSet (A : PremeasureSet hΩ m) : PremeasureCompletion hΩ m :=
  (A : PremeasureCompletion hΩ m)
/-- Definitional unfolding of `elementOfSet`. -/
lemma elementOfSet_def (A : PremeasureSet hΩ m) :
    elementOfSet hΩ m A = (A : PremeasureCompletion hΩ m) := rfl
/-- Constant sequence representation $E_A = \overline{\{A\}}$ for $A \in \Omega$. -/
lemma elementOfSet_eq_elementOfSeq_const (A : PremeasureSet hΩ m) :
    elementOfSet hΩ m A = elementOfSeq hΩ m (fun _ ↦ A) (cauchySeq_const A) := by
  rw [elementOfSet_def, elementOfSeq_def, UniformSpace.Completion.ofCauchySeq_const]
/-- `elementOfSet hΩ m ⊥` equals $\bot = E_\emptyset$. -/
@[simp, grind =]
lemma elementOfSet_bot : elementOfSet hΩ m ⊥ = ⊥ := by
  rw [elementOfSet_def, PremeasureCompletion.coe_bot]
/-- `elementOfSet hΩ m ⊤` equals $\top = E_X$. -/
@[simp, grind =]
lemma elementOfSet_top : elementOfSet hΩ m ⊤ = ⊤ := by
  rw [elementOfSet_def, PremeasureCompletion.coe_top]
/-- Sequential formula for binary join on `MeasureTheory.PremeasureCompletion hΩ m`:
$E_\alpha \vee E_\gamma = \overline{\{B^\alpha_n \cup B^\gamma_n\}}$. -/
theorem elementOfSeq_sup (Bα Bγ : ℕ → PremeasureSet hΩ m) (hα : CauchySeq Bα)
    (hγ : CauchySeq Bγ) :
    elementOfSeq hΩ m Bα hα ⊔ elementOfSeq hΩ m Bγ hγ =
      elementOfSeq hΩ m (fun n ↦ Bα n ⊔ Bγ n)
        (PremeasureSet.lipschitzWith_sup.uniformContinuous.comp_cauchySeq (hα.prodMk hγ)) := by
  rw [elementOfSeq_def, elementOfSeq_def, elementOfSeq_def, PremeasureCompletion.ofCauchySeq_sup]
/-- Sequential formula for binary meet on `MeasureTheory.PremeasureCompletion hΩ m`:
$E_\alpha \wedge E_\gamma = \overline{\{B^\alpha_n \cap B^\gamma_n\}}$. -/
theorem elementOfSeq_inf (Bα Bγ : ℕ → PremeasureSet hΩ m) (hα : CauchySeq Bα)
    (hγ : CauchySeq Bγ) :
    elementOfSeq hΩ m Bα hα ⊓ elementOfSeq hΩ m Bγ hγ =
      elementOfSeq hΩ m (fun n ↦ Bα n ⊓ Bγ n)
        (PremeasureSet.lipschitzWith_inf.uniformContinuous.comp_cauchySeq (hα.prodMk hγ)) := by
  rw [elementOfSeq_def, elementOfSeq_def, elementOfSeq_def, PremeasureCompletion.ofCauchySeq_inf]
/-- Sequential formula for complementation on `MeasureTheory.PremeasureCompletion hΩ m`:
$E_\alpha^c = \overline{\{(B^\alpha_n)^c\}}$. -/
theorem elementOfSeq_compl (Bα : ℕ → PremeasureSet hΩ m) (hα : CauchySeq Bα) :
    (elementOfSeq hΩ m Bα hα)ᶜ =
      elementOfSeq hΩ m (fun n ↦ (Bα n)ᶜ)
        (PremeasureSet.isometry_compl.uniformContinuous.comp_cauchySeq hα) := by
  rw [elementOfSeq_def, elementOfSeq_def, PremeasureCompletion.ofCauchySeq_compl]
/-- Meet equals $\bot = E_\emptyset$ iff $\bar{\mu}$ of the meet vanishes. -/
theorem inf_eq_bot_iff_barMu_eq_zero (Eα Eγ : PremeasureCompletion hΩ m) :
    Eα ⊓ Eγ = ⊥ ↔ barMu (Eα ⊓ Eγ) = 0 :=
  barMu_eq_zero_iff.symm
/-- Sequential criterion for disjointness:
$\overline{\{B^\alpha_n\}} \sqcap \overline{\{B^\gamma_n\}} = \bot$ if and only if
$\mu(B^\alpha_n \cap B^\gamma_n) \to 0$. -/
theorem inf_elementOfSeq_eq_bot_iff_tendsto (Bα Bγ : ℕ → PremeasureSet hΩ m)
    (hα : CauchySeq Bα) (hγ : CauchySeq Bγ) :
    elementOfSeq hΩ m Bα hα ⊓ elementOfSeq hΩ m Bγ hγ = ⊥ ↔
      Tendsto (fun n ↦ m (Bα n ⊓ Bγ n).set) atTop (𝓝 0) := by
  rw [inf_eq_bot_iff_barMu_eq_zero, elementOfSeq_inf, barMu_def]
  have hlim := PremeasureCompletion.tendsto_barMeasure_ofCauchySeq
    (fun n ↦ Bα n ⊓ Bγ n)
    (PremeasureSet.lipschitzWith_inf.uniformContinuous.comp_cauchySeq (hα.prodMk hγ))
  refine ⟨fun h ↦ by rwa [← h], fun h ↦ ?_⟩
  have h' : Tendsto (fun n ↦ m (Bα n ⊓ Bγ n).set) atTop
      (𝓝 (PremeasureCompletion.barMeasure (UniformSpace.Completion.ofCauchySeq
        (fun n ↦ Bα n ⊓ Bγ n) _))) := hlim
  exact tendsto_nhds_unique h' h
/-- Order characterization via $\bar{\mu}$:
$E_\alpha \le E_\gamma \iff \bar{\mu}(E_\alpha \sqcap E_\gamma^c) = 0$. -/
theorem le_iff_barMu_inf_compl_eq_zero (Eα Eγ : PremeasureCompletion hΩ m) :
    Eα ≤ Eγ ↔ barMu (Eα ⊓ Eγᶜ) = 0 := by
  rw [PremeasureCompletion.le_iff_barMeasure_sdiff, _root_.sdiff_eq, barMu_def]
/-- Lattice-order characterization:
$E_\alpha \le E_\gamma \iff E_\alpha \sqcap E_\gamma = E_\alpha$. -/
theorem le_iff_inf_eq_left (Eα Eγ : PremeasureCompletion hΩ m) :
    Eα ≤ Eγ ↔ Eα ⊓ Eγ = Eα :=
  PremeasureCompletion.le_iff_inf_eq
/-- Well-definedness of binary join $\vee$ on `MeasureTheory.PremeasureCompletion hΩ m` across
equivalent Cauchy sequences. -/
theorem elementOfSeq_sup_congr {B₁ A₁ B₂ A₂ : ℕ → PremeasureSet hΩ m}
    (hB₁ : CauchySeq B₁) (hA₁ : CauchySeq A₁) (hB₂ : CauchySeq B₂) (hA₂ : CauchySeq A₂)
    (h₁ : elementOfSeq hΩ m B₁ hB₁ = elementOfSeq hΩ m A₁ hA₁)
    (h₂ : elementOfSeq hΩ m B₂ hB₂ = elementOfSeq hΩ m A₂ hA₂) :
    elementOfSeq hΩ m (fun n ↦ B₁ n ⊔ B₂ n)
        (PremeasureSet.lipschitzWith_sup.uniformContinuous.comp_cauchySeq (hB₁.prodMk hB₂)) =
      elementOfSeq hΩ m (fun n ↦ A₁ n ⊔ A₂ n)
        (PremeasureSet.lipschitzWith_sup.uniformContinuous.comp_cauchySeq (hA₁.prodMk hA₂)) := by
  rw [← elementOfSeq_sup hΩ m B₁ B₂ hB₁ hB₂, ← elementOfSeq_sup hΩ m A₁ A₂ hA₁ hA₂, h₁, h₂]
/-- Well-definedness of complementation $\cdot^c$ on `MeasureTheory.PremeasureCompletion hΩ m`
across equivalent Cauchy sequences. -/
theorem elementOfSeq_compl_congr {B₁ A₁ : ℕ → PremeasureSet hΩ m}
    (hB₁ : CauchySeq B₁) (hA₁ : CauchySeq A₁)
    (h₁ : elementOfSeq hΩ m B₁ hB₁ = elementOfSeq hΩ m A₁ hA₁) :
    elementOfSeq hΩ m (fun n ↦ (B₁ n)ᶜ)
        (PremeasureSet.isometry_compl.uniformContinuous.comp_cauchySeq hB₁) =
      elementOfSeq hΩ m (fun n ↦ (A₁ n)ᶜ)
        (PremeasureSet.isometry_compl.uniformContinuous.comp_cauchySeq hA₁) := by
  rw [← elementOfSeq_compl hΩ m B₁ hB₁, ← elementOfSeq_compl hΩ m A₁ hA₁, h₁]
/-- Well-definedness of binary meet $\wedge$ on `MeasureTheory.PremeasureCompletion hΩ m` across
equivalent Cauchy sequences. -/
theorem elementOfSeq_inf_congr {B₁ A₁ B₂ A₂ : ℕ → PremeasureSet hΩ m}
    (hB₁ : CauchySeq B₁) (hA₁ : CauchySeq A₁) (hB₂ : CauchySeq B₂) (hA₂ : CauchySeq A₂)
    (h₁ : elementOfSeq hΩ m B₁ hB₁ = elementOfSeq hΩ m A₁ hA₁)
    (h₂ : elementOfSeq hΩ m B₂ hB₂ = elementOfSeq hΩ m A₂ hA₂) :
    elementOfSeq hΩ m (fun n ↦ B₁ n ⊓ B₂ n)
        (PremeasureSet.lipschitzWith_inf.uniformContinuous.comp_cauchySeq (hB₁.prodMk hB₂)) =
      elementOfSeq hΩ m (fun n ↦ A₁ n ⊓ A₂ n)
        (PremeasureSet.lipschitzWith_inf.uniformContinuous.comp_cauchySeq (hA₁.prodMk hA₂)) := by
  rw [← elementOfSeq_inf hΩ m B₁ B₂ hB₁ hB₂, ← elementOfSeq_inf hΩ m A₁ A₂ hA₁ hA₂, h₁, h₂]
/-- Complementation on `MeasureTheory.PremeasureCompletion hΩ m` is a lattice complement. -/
theorem isLatticeComplement_premeasureCompletion :
    IsLatticeComplement (Compl.compl : PremeasureCompletion hΩ m → PremeasureCompletion hΩ m) :=
  isLatticeComplement_compl
/-- Finite subadditivity of $\bar{\mu}$ on `MeasureTheory.PremeasureCompletion hΩ m`:
$\bar{\mu}(E_\alpha \sqcup E_\gamma) \le \bar{\mu}(E_\alpha) + \bar{\mu}(E_\gamma)$. -/
theorem barMu_sup_le (Eα Eγ : PremeasureCompletion hΩ m) :
    barMu (Eα ⊔ Eγ) ≤ barMu Eα + barMu Eγ := by
  rw [barMu_def, barMu_def, barMu_def]; exact PremeasureCompletion.barMeasure_sup_le Eα Eγ
/-- Finite additivity of $\bar{\mu}$ on disjoint elements of
`MeasureTheory.PremeasureCompletion hΩ m`. -/
theorem barMu_sup_of_disjoint {E₁ E₂ : PremeasureCompletion hΩ m} (h : Disjoint E₁ E₂) :
    barMu (E₁ ⊔ E₂) = barMu E₁ + barMu E₂ := by
  rw [barMu_def, barMu_def, barMu_def]; exact PremeasureCompletion.barMeasure_sup_of_disjoint h
/-- Finite additivity of $\bar{\mu}$ over finite disjoint suprema. -/
theorem barMu_finsetSup_of_disjoint {ι : Type*} (s : Finset ι)
    (f : ι → PremeasureCompletion hΩ m) (hf : (s : Set ι).PairwiseDisjoint f) :
    barMu (s.sup f) = ∑ i ∈ s, barMu (f i) := by
  simp only [barMu_def]; exact PremeasureCompletion.barMeasure_finsetSup_of_disjoint s f hf
/-- `MeasureTheory.PremeasureCompletion hΩ m` is a Boolean algebra with lattice complement
`Compl.compl`, and `barMu` is a finite finitely additive measure on it. -/
theorem completion_booleanAlgebra_and_finitelyAdditive :
    Nonempty (BooleanAlgebra (PremeasureCompletion hΩ m)) ∧
      IsLatticeComplement (Compl.compl : PremeasureCompletion hΩ m → PremeasureCompletion hΩ m) ∧
      barMu (⊥ : PremeasureCompletion hΩ m) = 0 ∧
      (∀ E : PremeasureCompletion hΩ m, barMu E ≠ ∞) ∧
      (∀ E F : PremeasureCompletion hΩ m, Disjoint E F → barMu (E ⊔ F) = barMu E + barMu F) ∧
      (∀ (s : Finset ℕ) (f : ℕ → PremeasureCompletion hΩ m),
        (s : Set ℕ).PairwiseDisjoint f → barMu (s.sup f) = ∑ i ∈ s, barMu (f i)) :=
  ⟨⟨PremeasureCompletion.instBooleanAlgebra⟩, isLatticeComplement_premeasureCompletion hΩ m,
    barMu_bot, fun E ↦ barMu_ne_top E, fun _ _ h ↦ barMu_sup_of_disjoint hΩ m h,
    fun s f hf ↦ barMu_finsetSup_of_disjoint hΩ m s f hf⟩
/-- Extended distance–valuation identities on `MeasureTheory.PremeasureCompletion hΩ m`:
$\bar{d}^*(E_\alpha, E_\gamma) = \bar{\mu}(E_\alpha \sqcap E_\gamma^c) +
\bar{\mu}(E_\gamma \sqcap E_\alpha^c) = \bar{\mu}(E_\alpha \triangle E_\gamma)$. -/
theorem barDist_eq_barMu_symmDiff (Eα Eγ : PremeasureCompletion hΩ m) :
    edist Eα Eγ = barMu (Eα ⊓ Eγᶜ) + barMu (Eγ ⊓ Eαᶜ) ∧
      edist Eα Eγ = barMu (Eα ∆ Eγ) := by
  have h1 : edist Eα Eγ = barMu (Eα ∆ Eγ) := by
    rw [barMu_def, PremeasureCompletion.edist_eq_barMeasure_symmDiff]
  have h2 : edist Eα Eγ = barMu (Eα ⊓ Eγᶜ) + barMu (Eγ ⊓ Eαᶜ) := by
    rw [h1, barMu_def, barMu_def, barMu_def, PremeasureCompletion.barMeasure_symmDiff_eq,
      _root_.sdiff_eq, _root_.sdiff_eq]
  exact ⟨h2, h1⟩
/-- Real-valued distance–valuation identities on `MeasureTheory.PremeasureCompletion hΩ m`:
$\bar{d}(E_\alpha, E_\gamma) = \bar{\mu}_{\mathbb{R}}(E_\alpha \sqcap E_\gamma^c) +
\bar{\mu}_{\mathbb{R}}(E_\gamma \sqcap E_\alpha^c) = \bar{\mu}_{\mathbb{R}}(E_\alpha \triangle
E_\gamma)$. -/
theorem dist_eq_barMuReal_symmDiff (Eα Eγ : PremeasureCompletion hΩ m) :
    dist Eα Eγ = barMuReal (Eα ⊓ Eγᶜ) + barMuReal (Eγ ⊓ Eαᶜ) ∧
      dist Eα Eγ = barMuReal (Eα ∆ Eγ) := by
  have h1 : dist Eα Eγ = barMuReal (Eα ∆ Eγ) := by
    rw [barMuReal_def, PremeasureCompletion.dist_eq_barMeasureReal_symmDiff]
  have h2 : dist Eα Eγ = barMuReal (Eα ⊓ Eγᶜ) + barMuReal (Eγ ⊓ Eαᶜ) := by
    rw [barMuReal_def, barMuReal_def, PremeasureCompletion.dist_eq_barMeasureReal_sdiff_add,
      _root_.sdiff_eq, _root_.sdiff_eq]
  exact ⟨h2, h1⟩
end CompletionLattice
section CountableJoinAndAdditivity
variable {X : Type*} {Ω : Set (Set X)}
variable (hΩ : IsSetAlgebra Ω)
variable (m : AddContent ℝ≥0∞ Ω)
variable [m.IsFinite]
/-- Countable join $\bigvee_{i=0}^\infty E_i$ in `MeasureTheory.PremeasureCompletion hΩ m`,
defined via `MeasureTheory.PremeasureCompletion.completeBooleanAlgebra` for a countably additive
finite content $m$. -/
@[expose] noncomputable def countableJoin (hm : m.IsCountablyAdditive)
    (E : ℕ → PremeasureCompletion hΩ m) : PremeasureCompletion hΩ m :=
  @iSup _ _
    (PremeasureCompletion.completeBooleanAlgebra hΩ m (hm.isSigmaSubadditive hΩ)).toSupSet E
/-- Definitional unfolding of `countableJoin`. -/
lemma countableJoin_def (hm : m.IsCountablyAdditive) (E : ℕ → PremeasureCompletion hΩ m) :
    countableJoin hΩ m hm E =
      @iSup _ _
        (PremeasureCompletion.completeBooleanAlgebra hΩ m (hm.isSigmaSubadditive hΩ)).toSupSet
        E := rfl

/-- Diagonal Cauchy-sequence approximation and unique characterization of countable joins on
`MeasureTheory.PremeasureCompletion hΩ m`, with the repaired set-difference tail bound. -/
theorem existsUnique_countableJoin_approx (hm : m.IsCountablyAdditive)
    (E : ℕ → PremeasureCompletion hΩ m) (B : ℕ → ℕ → PremeasureSet hΩ m)
    (hBc : ∀ i, CauchySeq (B i)) (hBE : ∀ i, elementOfSeq hΩ m (B i) (hBc i) = E i)
    (S : ℕ → Set X)
    (hBS : ∀ i, Tendsto (fun n ↦ (m.outerMeasure hΩ ((B i n).set ∆ S i)).toReal) atTop (𝓝 0)) :
    ∃ (N K : ℕ → ℕ), (∀ L, L + 1 ≤ N L) ∧ (∀ L, L ≤ K L) ∧
      let Y : ℕ → PremeasureSet hΩ m := fun L ↦ (Finset.range (N L)).sup (fun i ↦ B i (K L))
      (∀ L,
        (m.outerMeasure hΩ ((⋃ i, S i) \ (⋃ i ∈ Finset.range (N L), S i))).toReal +
          (m.outerMeasure hΩ ((⋃ i ∈ Finset.range (N L), S i) ∆ (Y L).set)).toReal <
        1 / ((L : ℝ) + 1)) ∧
      (∀ L, (m.outerMeasure hΩ ((⋃ i, S i) ∆ (Y L).set)).toReal < 1 / ((L : ℝ) + 1)) ∧
      ∃ hYc : CauchySeq Y,
        let E_sup : PremeasureCompletion hΩ m := elementOfSeq hΩ m Y hYc
        (∀ n, (Finset.range n).sup E ≤ E_sup) ∧
        (∀ i, E i ≤ E_sup) ∧
        Tendsto (fun n ↦ (E_sup \ (Finset.range n).sup E).barMeasureReal) atTop (𝓝 0) ∧
        (∀ E' : PremeasureCompletion hΩ m,
          (∀ n, (Finset.range n).sup E ≤ E') →
          Tendsto (fun n ↦ (E' \ (Finset.range n).sup E).barMeasureReal) atTop (𝓝 0) →
          E' = E_sup) ∧
        E_sup = @iSup _ _
          (PremeasureCompletion.completeBooleanAlgebra hΩ m
            (hm.isSigmaSubadditive hΩ)).toSupSet E := by
  have hBE' : ∀ i, UniformSpace.Completion.ofCauchySeq (B i) (hBc i) = E i := fun i ↦ by
    rw [← elementOfSeq_def hΩ m (B i) (hBc i), hBE i]
  exact PremeasureCompletion.exists_cauchySeq_iSup_approx hΩ m (hm.isSigmaSubadditive hΩ)
    E B hBc hBE' S hBS

/-- Counterexample on $\mathbb{R}$ showing that replacing the set-difference tail
$\bigl(\bigcup_{i=0}^\infty S_i\bigr) \setminus \bigl(\bigcup_{i < N_L} S_i\bigr)$ by the literal
tail union $\bigcup_{i \ge N_L} S_i$ makes the bound `< 1 / (L + 1)` false even for Lebesgue
measure restricted to $[0, 1]$ with constant sequences $S_i = B^i_n = [0, 1]$. -/
theorem erratum_le1_tail_counterexample_real :
    let Ω : Set (Set ℝ) := {s : Set ℝ | MeasurableSet s}
    let hΩ : IsSetAlgebra Ω := isSetAlgebra_measurableSet (α := ℝ)
    let μ₀ : Measure ℝ := (volume : Measure ℝ).restrict (Icc (0 : ℝ) 1)
    let m : AddContent ℝ≥0∞ Ω := μ₀.toAddContent
    let S : ℕ → Set ℝ := fun _ ↦ Icc (0 : ℝ) 1
    let A : PremeasureSet hΩ m := ⟨Icc (0 : ℝ) 1, by simp [Ω]⟩
    let B : ℕ → ℕ → PremeasureSet hΩ m := fun _ _ ↦ A
    let E : ℕ → PremeasureCompletion hΩ m := fun i ↦ elementOfSeq hΩ m (B i) (cauchySeq_const A)
    m.IsFinite ∧ m.IsCountablyAdditive ∧
      (∀ i, elementOfSeq hΩ m (B i) (cauchySeq_const A) = E i) ∧
      (∀ i, Tendsto (fun n ↦ (m.outerMeasure hΩ ((B i n).set ∆ S i)).toReal) atTop (𝓝 0)) ∧
      ∀ (N K : ℕ → ℕ) (L : ℕ),
        ¬ ((m.outerMeasure hΩ (⋃ i, S (i + N L))).toReal +
            (m.outerMeasure hΩ ((⋃ i ∈ Finset.range (N L), S i) ∆
              ((Finset.range (N L)).sup (fun i ↦ B i (K L))).set)).toReal <
          1 / ((L : ℝ) + 1)) := by
  let Ω : Set (Set ℝ) := {s : Set ℝ | MeasurableSet s}
  let hΩ : IsSetAlgebra Ω := isSetAlgebra_measurableSet (α := ℝ)
  let μ₀ : Measure ℝ := (volume : Measure ℝ).restrict (Icc (0 : ℝ) 1)
  let m : AddContent ℝ≥0∞ Ω := μ₀.toAddContent
  have hm_fin : m.IsFinite := inferInstance
  have hm_ca : m.IsCountablyAdditive := isCountablyAdditive_toAddContent μ₀
  have hmσ : m.IsSigmaSubadditive := hm_ca.isSigmaSubadditive hΩ
  let S : ℕ → Set ℝ := fun _ ↦ Icc (0 : ℝ) 1
  let A : PremeasureSet hΩ m := ⟨Icc (0 : ℝ) 1, by simp [Ω]⟩
  let B : ℕ → ℕ → PremeasureSet hΩ m := fun _ _ ↦ A
  refine ⟨hm_fin, hm_ca, fun _ ↦ rfl, fun _ ↦ by simp [symmDiff_self], fun N K L hlt ↦ ?_⟩
  have hU : (⋃ i, S (i + N L)) = Icc (0 : ℝ) 1 := by ext x; simp [S]
  have hm1 : (m.outerMeasure hΩ (⋃ i, S (i + N L))).toReal = 1 := by
    rw [hU, AddContent.outerMeasure_apply_of_mem hΩ hmσ A.mem]
    dsimp only [m, μ₀, A]
    rw [Measure.toAddContent_apply, Measure.restrict_apply measurableSet_Icc, inter_self,
      Real.volume_Icc]
    norm_num
  have hnonneg : 0 ≤ (m.outerMeasure hΩ ((⋃ i ∈ Finset.range (N L), S i) ∆
      ((Finset.range (N L)).sup (fun i ↦ B i (K L))).set)).toReal := ENNReal.toReal_nonneg
  have hdiv_le : 1 / ((L : ℝ) + 1) ≤ 1 := div_le_self zero_le_one (by linarith)
  linarith

/-- Countable additivity of $\bar{\mu}$ on `MeasureTheory.PremeasureCompletion hΩ m`: for any
pairwise disjoint sequence $(E_i)_{i \in \mathbb{N}}$,
$\bar{\mu}\bigl(\bigvee_{i=0}^\infty E_i\bigr) = \sum_{i=0}^\infty \bar{\mu}(E_i)$. -/
theorem barMu_countableJoin_of_pairwise_disjoint (hm : m.IsCountablyAdditive)
    (E : ℕ → PremeasureCompletion hΩ m) (hd : Pairwise (Disjoint on E)) :
    barMu (@iSup _ _
      (PremeasureCompletion.completeBooleanAlgebra hΩ m (hm.isSigmaSubadditive hΩ)).toSupSet E) =
      ∑' i, barMu (E i) := by
  simp only [barMu_def]
  exact PremeasureCompletion.barMeasure_iSup_of_pairwise_disjoint hΩ m
    (hm.isSigmaSubadditive hΩ) E hd

/-- Countable additivity of $\bar{\mu}$ stated directly for `countableJoin`. -/
theorem barMu_countableJoin_eq_tsum (hm : m.IsCountablyAdditive)
    (E : ℕ → PremeasureCompletion hΩ m) (hd : Pairwise (Disjoint on E)) :
    barMu (countableJoin hΩ m hm E) = ∑' i, barMu (E i) := by
  rw [countableJoin_def]
  exact barMu_countableJoin_of_pairwise_disjoint hΩ m hm E hd

private lemma isLatticeSigmaAlgebra_premeasureCompletion (hm : m.IsCountablyAdditive) :
    let hmσ := hm.isSigmaSubadditive hΩ
    let cba := PremeasureCompletion.completeBooleanAlgebra hΩ m hmσ
    @IsLatticeSigmaAlgebra (PremeasureCompletion hΩ m) cba.toCompleteLattice
      (@compl (PremeasureCompletion hΩ m) cba.toBooleanAlgebra.toCompl) := by
  intro hmσ cba
  exact @isLatticeSigmaAlgebra_compl (PremeasureCompletion hΩ m) cba

/-- Under `MeasureTheory.PremeasureCompletion.completeBooleanAlgebra`,
`MeasureTheory.PremeasureCompletion hΩ m` is a lattice $\sigma$-algebra with complement, and
`barMu` is a countably additive finite measure on it. -/
theorem completion_isLatticeSigmaAlgebra_and_countablyAdditive (hm : m.IsCountablyAdditive) :
    (let hmσ := hm.isSigmaSubadditive hΩ
    let cba := PremeasureCompletion.completeBooleanAlgebra hΩ m hmσ
    @IsLatticeSigmaAlgebra (PremeasureCompletion hΩ m) cba.toCompleteLattice
      (@compl (PremeasureCompletion hΩ m) cba.toBooleanAlgebra.toCompl)) ∧
      barMu (⊥ : PremeasureCompletion hΩ m) = 0 ∧
      ∀ E : ℕ → PremeasureCompletion hΩ m, Pairwise (Disjoint on E) →
        barMu (@iSup _ _
          (PremeasureCompletion.completeBooleanAlgebra hΩ m
            (hm.isSigmaSubadditive hΩ)).toSupSet E) =
          ∑' i, barMu (E i) :=
  ⟨isLatticeSigmaAlgebra_premeasureCompletion hΩ m hm,
    barMu_bot, fun E hd ↦ barMu_countableJoin_of_pairwise_disjoint hΩ m hm E hd⟩

end CountableJoinAndAdditivity

end Papers.arxiv_0806_2940
