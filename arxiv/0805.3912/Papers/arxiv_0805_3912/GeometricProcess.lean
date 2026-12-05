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

public import Papers.arxiv_0805_3912.TimePartition

import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Geometric Random Process (G-RaP) and Well-Posedness Theorems

Formalizes Propositions 4.3–4.6, Corollary 4.7, Equation (7), Definition 4.8, Theorem 4.9, and
Lemma 4.11 in Section 4 (`\label{sec: Geometric Random Process}`) and Section 4.1
(`\label{sec: proofs of well-position}`) of Aletti, Bongiorno, and Capasso (`arXiv:0805.3912v1`),
proved under standard Lean axioms:

- **Order and refinement monotonicity (Propositions 4.3–4.4)**:
  `BirthGrowthModel.lowerRiemannAumannSum_le_upper`,
  `BirthGrowthModel.lowerRiemannAumannSum_mono_of_isRefinement`, and
  `BirthGrowthModel.upperRiemannAumannSum_anti_of_isRefinement`.
- **Mesh convergence and partition independence (Propositions 4.5–4.6, Corollary 4.7)**:
  `BirthGrowthModel.hausdorffEDist_lower_upper_le`,
  `BirthGrowthModel.hausdorffDist_lower_upper_le`,
  `BirthGrowthModel.tendsto_hausdorffDist_lower_upper`,
  `BirthGrowthModel.lowerRiemannAumannSum_le_upper_of_any`, and
  `BirthGrowthModel.tendsto_hausdorffDist_two_refinement_seqs`.
- **Geometric Random Process $\Theta_t$ (Equation (7), Definition 4.8, Lemma 4.11, Theorem 4.9)**:
  `BirthGrowthModel.geometricProcess`, `BirthGrowthModel.geometricProcess_initial`,
  `BirthGrowthModel.geometricProcess_eq_iInter_and_closure_iUnion`,
  `BirthGrowthModel.riemannAumannSum_le_of_extendRight`,
  `BirthGrowthModel.riemannAumannSum_le_of_prefix_range`,
  `BirthGrowthModel.geometricProcess_mono`, `BirthGrowthModel.geometricProcess_mono_ae`,
  `BirthGrowthModel.isAdaptedSetProcess_geometricProcess`, and
  `BirthGrowthModel.isWeaklyMeasurable_geometricProcess`.

## Source correspondence

- Source paper: `main.tex` (`arXiv:0805.3912v1`), Section 4 and
  Section 4.1: Propositions 4.3–4.6, Corollary 4.7, Equation (7) (`\label{eq: limits sn Sn}`),
  Definition 4.8, Theorem 4.9, and Lemma 4.11 (`\label{lem: s and S increasing}`).
-/

@[expose] public section

namespace Papers.arxiv_0805_3912

open Filter MeasureTheory Metric Set Topology TopologicalSpace
open scoped ENNReal Pointwise

/-! ### Order and refinement monotonicity of $s_P(t)$ and $S_P(t)$ (Propositions 4.3–4.4) -/

section SumMonotonicity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {Ω : Type*} {t₀ T : ℝ}

omit [NormedSpace ℝ E] [CompleteSpace E] in
private lemma closedAddSet_mono {A₁ A₂ B₁ B₂ : Set E} (hA : A₁ ⊆ A₂) (hB : B₁ ⊆ B₂) :
    closedAddSet A₁ B₁ ⊆ closedAddSet A₂ B₂ :=
  closure_mono (Set.add_subset_add hA hB)

omit [NormedSpace ℝ E] [CompleteSpace E] in
private lemma closedAddSet_union_left (A B C : Set E) :
    closedAddSet (A ∪ B) C = closedAddSet A C ∪ closedAddSet B C := by
  simp only [closedAddSet_def, Set.union_add, closure_union]

/-- **Proposition 4.3**: For every partition $P$ of $[t_0, t]$ and every $\omega \in \Omega$,
$s_P(t)(\omega) \subseteq S_P(t)(\omega)$. -/
theorem BirthGrowthModel.lowerRiemannAumannSum_le_upper (M : BirthGrowthModel E Ω t₀ T)
    {t : ℝ} (ht : t ∈ Icc t₀ T) (part : TimePartition t₀ t) (ω : Ω) :
    M.lowerRiemannAumannSum ht part ω ≤ M.upperRiemannAumannSum ht part ω := by
  intro x hx
  rcases hx with hx0 | hxU
  · exact Or.inl hx0
  · refine Or.inr ?_
    rw [Set.mem_iUnion] at hxU ⊢
    obtain ⟨i, hi⟩ := hxU
    have hG_sub : (M.growthIntegral ((part.mem_Icc i.succ).2) ω : Set E) ⊆
        (M.growthIntegral ((part.mem_Icc i.castSucc).2) ω : Set E) :=
      M.growthIntegral_le_of_subinterval ω
        (part.strictMono (Fin.castSucc_lt_succ (i := i))).le (part.mem_Icc i.succ).2 le_rfl
    exact ⟨i, closedAddSet_mono Subset.rfl hG_sub hi⟩

/-- Helper for Proposition 4.4: one-point insertion increases `lowerRiemannAumannSum` and decreases
`upperRiemannAumannSum`. -/
private lemma BirthGrowthModel.riemannAumannSum_insertPoint (M : BirthGrowthModel E Ω t₀ T)
    {t : ℝ} (ht : t ∈ Icc t₀ T) (part : TimePartition t₀ t)
    {tbar : ℝ} (htbar_mem : tbar ∈ Icc t₀ t) (htbar_notMem : tbar ∉ Set.range part.pts) (ω : Ω) :
    let ins := part.insertPoint htbar_mem htbar_notMem
    M.lowerRiemannAumannSum ht part ω ≤ M.lowerRiemannAumannSum ht ins.2.1 ω ∧
      M.upperRiemannAumannSum ht ins.2.1 ω ≤ M.upperRiemannAumannSum ht part ω := by
  dsimp only
  set ins := part.insertPoint htbar_mem htbar_notMem
  let k : Fin part.n := ins.1
  let part' : TimePartition t₀ t := ins.2.1
  have hn : part'.n = part.n + 1 := ins.2.2.1
  have hk_lt : part.pts k.castSucc < tbar := ins.2.2.2.1
  have hk_gt : tbar < part.pts k.succ := ins.2.2.2.2.1
  have hpts_le : ∀ j : Fin (part.n + 1), j.1 ≤ k.1 →
      part'.pts ⟨j.1, by rw [hn]; exact Nat.lt_succ_of_lt j.2⟩ = part.pts j :=
    ins.2.2.2.2.2.2.1
  have hpts_mid :
      part'.pts ⟨k.1 + 1, by rw [hn]; exact Nat.succ_lt_succ (Nat.lt_succ_of_lt k.2)⟩ = tbar :=
    ins.2.2.2.2.2.2.2.1
  have hpts_gt : ∀ j : Fin (part.n + 1), k.1 < j.1 →
      part'.pts ⟨j.1 + 1, by rw [hn]; exact Nat.succ_lt_succ j.2⟩ = part.pts j :=
    ins.2.2.2.2.2.2.2.2
  have htbar_T : tbar ∈ Icc t₀ T := ⟨htbar_mem.1, htbar_mem.2.trans ht.2⟩
  let tk : Icc t₀ T := ⟨part.pts k.castSucc, (part.mem_Icc k.castSucc).1,
    (part.mem_Icc k.castSucc).2.trans ht.2⟩
  let tk1 : Icc t₀ T := ⟨part.pts k.succ, (part.mem_Icc k.succ).1,
    (part.mem_Icc k.succ).2.trans ht.2⟩
  let tbar_sub : Icc t₀ T := ⟨tbar, htbar_T⟩
  have hΔ_left : (M.B ω tk1 : Set E) \ interior (M.B ω tk : Set E) ⊆
      ((M.B ω tbar_sub : Set E) \ interior (M.B ω tk : Set E)) ∪
        ((M.B ω tk1 : Set E) \ interior (M.B ω tbar_sub : Set E)) := by
    intro x hx
    by_cases hx_int : x ∈ interior (M.B ω tbar_sub : Set E)
    · exact Or.inl ⟨interior_subset hx_int, hx.2⟩
    · exact Or.inr ⟨hx.1, hx_int⟩
  have hΔ_right : ((M.B ω tbar_sub : Set E) \ interior (M.B ω tk : Set E)) ∪
      ((M.B ω tk1 : Set E) \ interior (M.B ω tbar_sub : Set E)) ⊆
      (M.B ω tk1 : Set E) \ interior (M.B ω tk : Set E) := by
    rintro x (hx | hx)
    · exact ⟨M.B_mono ω (Subtype.mk_le_mk.mpr hk_gt.le) hx.1, hx.2⟩
    · refine ⟨hx.1, fun hx_int ↦ hx.2 ?_⟩
      exact interior_mono (M.B_mono ω (Subtype.mk_le_mk.mpr hk_lt.le)) hx_int
  have hG_tbar : (M.growthIntegral (part.mem_Icc k.succ).2 ω : Set E) ⊆
      (M.growthIntegral htbar_mem.2 ω : Set E) :=
    M.growthIntegral_le_of_subinterval ω hk_gt.le (part.mem_Icc k.succ).2 le_rfl
  have hG_tk : (M.growthIntegral htbar_mem.2 ω : Set E) ⊆
      (M.growthIntegral (part.mem_Icc k.castSucc).2 ω : Set E) :=
    M.growthIntegral_le_of_subinterval ω hk_lt.le htbar_mem.2 le_rfl
  constructor
  · intro x hx
    rcases hx with hx0 | hxU
    · exact Or.inl hx0
    · refine Or.inr ?_
      rw [Set.mem_iUnion] at hxU ⊢
      obtain ⟨i, hi⟩ := hxU
      by_cases hik : i.1 < k.1
      · let i' : Fin part'.n := ⟨i.1, by rw [hn]; exact Nat.lt_succ_of_lt i.2⟩
        have heq_prev : part'.pts i'.castSucc = part.pts i.castSucc :=
          hpts_le i.castSucc (Nat.le_of_lt hik)
        have heq_succ : part'.pts i'.succ = part.pts i.succ := hpts_le i.succ hik
        have hΔeq : (M.nucleationIncrement ht ω part' i' : Set E) =
            (M.nucleationIncrement ht ω part i : Set E) := by
          simp only [coe_nucleationIncrement, heq_prev, heq_succ]
        have hGeq : (M.growthIntegral (part'.mem_Icc i'.succ).2 ω : Set E) =
            (M.growthIntegral (part.mem_Icc i.succ).2 ω : Set E) := by
          simp only [coe_growthIntegral, heq_succ]
        exact ⟨i', by rw [hΔeq, hGeq]; exact hi⟩
      · by_cases hik_eq : i = k
        · subst hik_eq
          let i₁ : Fin part'.n := ⟨k.1, by rw [hn]; exact Nat.lt_succ_of_lt k.2⟩
          let i₂ : Fin part'.n := ⟨k.1 + 1, by rw [hn]; exact Nat.succ_lt_succ k.2⟩
          have h1_prev : part'.pts i₁.castSucc = part.pts k.castSucc := hpts_le k.castSucc le_rfl
          have h1_succ : part'.pts i₁.succ = tbar := hpts_mid
          have h2_prev : part'.pts i₂.castSucc = tbar := hpts_mid
          have h2_succ : part'.pts i₂.succ = part.pts k.succ :=
            hpts_gt k.succ (Nat.lt_succ_self k.1)
          have hsub1 : closedAddSet (M.nucleationIncrement ht ω part k : Set E)
              (M.growthIntegral (part.mem_Icc k.succ).2 ω : Set E) ⊆
              closedAddSet (M.nucleationIncrement ht ω part' i₁ : Set E)
                (M.growthIntegral (part'.mem_Icc i₁.succ).2 ω : Set E) ∪
              closedAddSet (M.nucleationIncrement ht ω part' i₂ : Set E)
                (M.growthIntegral (part'.mem_Icc i₂.succ).2 ω : Set E) := by
            have hΔ1 : (M.nucleationIncrement ht ω part' i₁ : Set E) =
                (M.B ω tbar_sub : Set E) \ interior (M.B ω tk : Set E) := by
              simp only [coe_nucleationIncrement, h1_prev, h1_succ, tk, tbar_sub]
            have hΔ2 : (M.nucleationIncrement ht ω part' i₂ : Set E) =
                (M.B ω tk1 : Set E) \ interior (M.B ω tbar_sub : Set E) := by
              simp only [coe_nucleationIncrement, h2_prev, h2_succ, tk1, tbar_sub]
            have hG1 : (M.growthIntegral (part'.mem_Icc i₁.succ).2 ω : Set E) =
                (M.growthIntegral htbar_mem.2 ω : Set E) := by
              simp only [coe_growthIntegral, h1_succ]
            have hG2 : (M.growthIntegral (part'.mem_Icc i₂.succ).2 ω : Set E) =
                (M.growthIntegral (part.mem_Icc k.succ).2 ω : Set E) := by
              simp only [coe_growthIntegral, h2_succ]
            rw [hΔ1, hΔ2, hG1, hG2]
            calc closedAddSet (M.nucleationIncrement ht ω part k : Set E)
                    (M.growthIntegral (part.mem_Icc k.succ).2 ω : Set E)
                ⊆ closedAddSet (((M.B ω tbar_sub : Set E) \ interior (M.B ω tk : Set E)) ∪
                    ((M.B ω tk1 : Set E) \ interior (M.B ω tbar_sub : Set E)))
                    (M.growthIntegral (part.mem_Icc k.succ).2 ω : Set E) :=
                  closedAddSet_mono hΔ_left Subset.rfl
              _ = closedAddSet ((M.B ω tbar_sub : Set E) \ interior (M.B ω tk : Set E))
                    (M.growthIntegral (part.mem_Icc k.succ).2 ω : Set E) ∪
                  closedAddSet ((M.B ω tk1 : Set E) \ interior (M.B ω tbar_sub : Set E))
                    (M.growthIntegral (part.mem_Icc k.succ).2 ω : Set E) :=
                  closedAddSet_union_left _ _ _
              _ ⊆ closedAddSet ((M.B ω tbar_sub : Set E) \ interior (M.B ω tk : Set E))
                    (M.growthIntegral htbar_mem.2 ω : Set E) ∪
                  closedAddSet ((M.B ω tk1 : Set E) \ interior (M.B ω tbar_sub : Set E))
                    (M.growthIntegral (part.mem_Icc k.succ).2 ω : Set E) :=
                  Set.union_subset_union_left _ (closedAddSet_mono Subset.rfl hG_tbar)
          rcases hsub1 hi with h1 | h2
          · exact ⟨i₁, h1⟩
          · exact ⟨i₂, h2⟩
        · have hik_gt : k.1 < i.1 := by
            have hne : i.1 ≠ k.1 := fun h ↦ hik_eq (Fin.ext h)
            omega
          let i' : Fin part'.n := ⟨i.1 + 1, by rw [hn]; exact Nat.succ_lt_succ i.2⟩
          have heq_prev : part'.pts i'.castSucc = part.pts i.castSucc := hpts_gt i.castSucc hik_gt
          have heq_succ : part'.pts i'.succ = part.pts i.succ :=
            hpts_gt i.succ (Nat.lt_succ_of_lt hik_gt)
          have hΔeq : (M.nucleationIncrement ht ω part' i' : Set E) =
              (M.nucleationIncrement ht ω part i : Set E) := by
            simp only [coe_nucleationIncrement, heq_prev, heq_succ]
          have hGeq : (M.growthIntegral (part'.mem_Icc i'.succ).2 ω : Set E) =
              (M.growthIntegral (part.mem_Icc i.succ).2 ω : Set E) := by
            simp only [coe_growthIntegral, heq_succ]
          exact ⟨i', by rw [hΔeq, hGeq]; exact hi⟩
  · intro x hx
    rcases hx with hx0 | hxU
    · exact Or.inl hx0
    · refine Or.inr ?_
      rw [Set.mem_iUnion] at hxU ⊢
      obtain ⟨i', hi'⟩ := hxU
      have hi'_n : i'.1 < part.n + 1 := Nat.lt_of_lt_of_eq i'.2 hn
      by_cases hik : i'.1 < k.1
      · let i : Fin part.n := ⟨i'.1, Nat.lt_trans hik k.2⟩
        have heq_prev : part'.pts i'.castSucc = part.pts i.castSucc :=
          hpts_le i.castSucc (Nat.le_of_lt hik)
        have heq_succ : part'.pts i'.succ = part.pts i.succ := hpts_le i.succ hik
        have hΔeq : (M.nucleationIncrement ht ω part' i' : Set E) =
            (M.nucleationIncrement ht ω part i : Set E) := by
          simp only [coe_nucleationIncrement, heq_prev, heq_succ]
        have hGeq : (M.growthIntegral (part'.mem_Icc i'.castSucc).2 ω : Set E) =
            (M.growthIntegral (part.mem_Icc i.castSucc).2 ω : Set E) := by
          simp only [coe_growthIntegral, heq_prev]
        exact ⟨i, by rw [← hΔeq, ← hGeq]; exact hi'⟩
      · by_cases hik_eq : i'.1 = k.1
        · have h1_prev : part'.pts i'.castSucc = part.pts k.castSucc := by
            have hidx : i'.castSucc =
                ⟨(k.castSucc : Fin (part.n + 1)).1,
                  by rw [hn]; exact Nat.lt_succ_of_lt k.castSucc.2⟩ := by
              ext; simp [hik_eq]
            rw [hidx]
            exact hpts_le k.castSucc le_rfl
          have h1_succ : part'.pts i'.succ = tbar := by
            have hidx : i'.succ =
                ⟨k.1 + 1, by rw [hn]; exact Nat.succ_lt_succ (Nat.lt_succ_of_lt k.2)⟩ := by
              ext; simp [hik_eq]
            rw [hidx, hpts_mid]
          have hΔ1 : (M.nucleationIncrement ht ω part' i' : Set E) =
              (M.B ω tbar_sub : Set E) \ interior (M.B ω tk : Set E) := by
            simp only [coe_nucleationIncrement, h1_prev, h1_succ, tk, tbar_sub]
          have hG1 : (M.growthIntegral (part'.mem_Icc i'.castSucc).2 ω : Set E) =
              (M.growthIntegral (part.mem_Icc k.castSucc).2 ω : Set E) := by
            simp only [coe_growthIntegral, h1_prev]
          rw [hΔ1, hG1] at hi'
          exact ⟨k, closedAddSet_mono (Subset.trans Set.subset_union_left hΔ_right) Subset.rfl hi'⟩
        · by_cases hik_eq1 : i'.1 = k.1 + 1
          · have h2_prev : part'.pts i'.castSucc = tbar := by
              have hidx : i'.castSucc =
                  ⟨k.1 + 1, by rw [hn]; exact Nat.succ_lt_succ (Nat.lt_succ_of_lt k.2)⟩ := by
                ext; simp [hik_eq1]
              rw [hidx, hpts_mid]
            have h2_succ : part'.pts i'.succ = part.pts k.succ := by
              have hidx : i'.succ =
                  ⟨k.succ.1 + 1, by rw [hn]; exact Nat.succ_lt_succ k.succ.2⟩ := by
                ext; simp [hik_eq1]
              rw [hidx, hpts_gt k.succ (Nat.lt_succ_self k.1)]
            have hΔ2 : (M.nucleationIncrement ht ω part' i' : Set E) =
                (M.B ω tk1 : Set E) \ interior (M.B ω tbar_sub : Set E) := by
              simp only [coe_nucleationIncrement, h2_prev, h2_succ, tk1, tbar_sub]
            have hG2 : (M.growthIntegral (part'.mem_Icc i'.castSucc).2 ω : Set E) =
                (M.growthIntegral htbar_mem.2 ω : Set E) := by
              simp only [coe_growthIntegral, h2_prev]
            rw [hΔ2, hG2] at hi'
            exact ⟨k, closedAddSet_mono (Subset.trans Set.subset_union_right hΔ_right) hG_tk hi'⟩
          · let i : Fin part.n := ⟨i'.1 - 1, by omega⟩
            have heq_prev : part'.pts i'.castSucc = part.pts i.castSucc := by
              have hidx : i'.castSucc =
                  ⟨(i.castSucc : Fin (part.n + 1)).1 + 1,
                    by rw [hn]; exact Nat.succ_lt_succ i.castSucc.2⟩ := by
                ext; dsimp [i]; omega
              rw [hidx]
              exact hpts_gt i.castSucc (by dsimp [i]; omega)
            have heq_succ : part'.pts i'.succ = part.pts i.succ := by
              have hidx : i'.succ =
                  ⟨(i.succ : Fin (part.n + 1)).1 + 1,
                    by rw [hn]; exact Nat.succ_lt_succ i.succ.2⟩ := by
                ext; dsimp [i]; omega
              rw [hidx]
              exact hpts_gt i.succ (by dsimp [i]; omega)
            have hΔeq : (M.nucleationIncrement ht ω part' i' : Set E) =
                (M.nucleationIncrement ht ω part i : Set E) := by
              simp only [coe_nucleationIncrement, heq_prev, heq_succ]
            have hGeq : (M.growthIntegral (part'.mem_Icc i'.castSucc).2 ω : Set E) =
                (M.growthIntegral (part.mem_Icc i.castSucc).2 ω : Set E) := by
              simp only [coe_growthIntegral, heq_prev]
            exact ⟨i, by rw [← hΔeq, ← hGeq]; exact hi'⟩

/-- **Proposition 4.4**: If $P'$ is a refinement of $P$, then for every $\omega \in \Omega$,
$s_P(t)(\omega) \subseteq s_{P'}(t)(\omega)$ and
$S_{P'}(t)(\omega) \subseteq S_P(t)(\omega)$. -/
theorem BirthGrowthModel.riemannAumannSum_mono_of_isRefinement (M : BirthGrowthModel E Ω t₀ T)
    {t : ℝ} (ht : t ∈ Icc t₀ T) {part part' : TimePartition t₀ t}
    (href : part.IsRefinement part') (ω : Ω) :
    M.lowerRiemannAumannSum ht part ω ≤ M.lowerRiemannAumannSum ht part' ω ∧
      M.upperRiemannAumannSum ht part' ω ≤ M.upperRiemannAumannSum ht part ω := by
  classical
  suffices h : ∀ (m : ℕ) (part₁ : TimePartition t₀ t), part₁.IsRefinement part' →
      (Finset.univ.filter fun j : Fin (part'.n + 1) ↦ part'.pts j ∉ Set.range part₁.pts).card ≤ m →
      M.lowerRiemannAumannSum ht part₁ ω ≤ M.lowerRiemannAumannSum ht part' ω ∧
        M.upperRiemannAumannSum ht part' ω ≤ M.upperRiemannAumannSum ht part₁ ω by
    exact h _ part href le_rfl
  intro m
  induction m with
  | zero =>
    intro part₁ h1 hm
    rw [Nat.le_zero, Finset.card_eq_zero] at hm
    have heq_range : Set.range part₁.pts = Set.range part'.pts := by
      refine Subset.antisymm h1 ?_
      rintro _ ⟨j, rfl⟩
      by_contra hnot
      have hmem :
          j ∈ Finset.univ.filter fun i : Fin (part'.n + 1) ↦ part'.pts i ∉ Set.range part₁.pts := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact hnot
      rw [hm] at hmem
      exact Finset.notMem_empty j hmem
    have heq_part : part₁ = part' := TimePartition.ext_range heq_range
    subst heq_part
    exact ⟨le_rfl, le_rfl⟩
  | succ m ih =>
    intro part₁ h1 hm
    by_cases hempty :
        (Finset.univ.filter fun j : Fin (part'.n + 1) ↦ part'.pts j ∉ Set.range part₁.pts) = ∅
    · have heq_range : Set.range part₁.pts = Set.range part'.pts := by
        refine Subset.antisymm h1 ?_
        rintro _ ⟨j, rfl⟩
        by_contra hnot
        have hmem :
            j ∈ Finset.univ.filter fun i : Fin (part'.n + 1) ↦
              part'.pts i ∉ Set.range part₁.pts := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact hnot
        rw [hempty] at hmem
        exact Finset.notMem_empty j hmem
      have heq_part : part₁ = part' := TimePartition.ext_range heq_range
      subst heq_part
      exact ⟨le_rfl, le_rfl⟩
    · obtain ⟨j₀, hj₀⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
      have hj₀_not : part'.pts j₀ ∉ Set.range part₁.pts := (Finset.mem_filter.mp hj₀).2
      obtain ⟨hstep_l, hstep_u⟩ :=
        M.riemannAumannSum_insertPoint ht part₁ (part'.mem_Icc j₀) hj₀_not ω
      set ins := part₁.insertPoint (part'.mem_Icc j₀) hj₀_not
      let part₁' := ins.2.1
      have hrange₁' : Set.range part₁'.pts = insert (part'.pts j₀) (Set.range part₁.pts) :=
        ins.2.2.2.2.2.1
      have h1' : part₁'.IsRefinement part' := by
        rw [TimePartition.IsRefinement_def, hrange₁']
        exact Set.insert_subset (Set.mem_range_self j₀) h1
      have hsub_fin :
          (Finset.univ.filter fun j : Fin (part'.n + 1) ↦ part'.pts j ∉ Set.range part₁'.pts) ⊆
          (Finset.univ.filter fun j : Fin (part'.n + 1) ↦
            part'.pts j ∉ Set.range part₁.pts).erase j₀ := by
        intro j hj
        have hj_not : part'.pts j ∉ Set.range part₁'.pts := (Finset.mem_filter.mp hj).2
        rw [hrange₁', Set.mem_insert_iff, not_or] at hj_not
        refine Finset.mem_erase.mpr ⟨fun heq ↦ hj_not.1 (heq ▸ rfl), ?_⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact hj_not.2
      have hcard_lt :
          (Finset.univ.filter fun j : Fin (part'.n + 1) ↦
            part'.pts j ∉ Set.range part₁'.pts).card ≤ m := by
        have hc := Finset.card_le_card hsub_fin
        rw [Finset.card_erase_of_mem hj₀] at hc
        omega
      obtain ⟨hrest_l, hrest_u⟩ := ih part₁' h1' hcard_lt
      exact ⟨hstep_l.trans hrest_l, hrest_u.trans hstep_u⟩

theorem BirthGrowthModel.lowerRiemannAumannSum_mono_of_isRefinement
    (M : BirthGrowthModel E Ω t₀ T) {t : ℝ} (ht : t ∈ Icc t₀ T)
    {part part' : TimePartition t₀ t} (href : part.IsRefinement part') (ω : Ω) :
    M.lowerRiemannAumannSum ht part ω ≤ M.lowerRiemannAumannSum ht part' ω :=
  (M.riemannAumannSum_mono_of_isRefinement ht href ω).1

theorem BirthGrowthModel.upperRiemannAumannSum_anti_of_isRefinement
    (M : BirthGrowthModel E Ω t₀ T) {t : ℝ} (ht : t ∈ Icc t₀ T)
    {part part' : TimePartition t₀ t} (href : part.IsRefinement part') (ω : Ω) :
    M.upperRiemannAumannSum ht part' ω ≤ M.upperRiemannAumannSum ht part ω :=
  (M.riemannAumannSum_mono_of_isRefinement ht href ω).2

end SumMonotonicity

/-! ### Mesh convergence of $s_P(t)$ and $S_P(t)$ (Proposition 4.5) -/

section MeshConvergence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {Ω : Type*} {t₀ T : ℝ}

/-- Quantitative bound for **Proposition 4.5** in extended Hausdorff distance:
$$\delta_H^e(s_P(t)(\omega), S_P(t)(\omega)) \le \mathrm{ofReal}(|P| \cdot \|K\|_h).$$ -/
theorem BirthGrowthModel.hausdorffEDist_lower_upper_le (M : BirthGrowthModel E Ω t₀ T)
    {t : ℝ} (ht : t ∈ Icc t₀ T) (part : TimePartition t₀ t) (ω : Ω) :
    Metric.hausdorffEDist (M.lowerRiemannAumannSum ht part ω : Set E)
        (M.upperRiemannAumannSum ht part ω : Set E) ≤
      ENNReal.ofReal (part.mesh * hausdorffNorm (M.boundSet : Set E)) := by
  rw [Metric.hausdorffEDist_def]
  refine max_le (iSup₂_le fun x hx ↦ ?_) (iSup₂_le fun y hy ↦ ?_)
  · have hxU : x ∈ (M.upperRiemannAumannSum ht part ω : Set E) :=
      M.lowerRiemannAumannSum_le_upper ht part ω hx
    rw [Metric.infEDist_zero_of_mem hxU]
    exact zero_le
  · rcases hy with hy0 | hyU
    · have hyL : y ∈ (M.lowerRiemannAumannSum ht part ω : Set E) := Or.inl hy0
      rw [Metric.infEDist_zero_of_mem hyL]
      exact zero_le
    · rw [Set.mem_iUnion] at hyU
      obtain ⟨i, hi⟩ := hyU
      refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
      have hε_pos : (0 : ℝ) < ε := NNReal.coe_pos.mpr hε
      have hne_ball : (Metric.ball y (ε : ℝ) ∩
          ((M.nucleationIncrement ht ω part i : Set E) +
            (M.growthIntegral ((part.mem_Icc i.castSucc).2) ω : Set E))).Nonempty :=
        (Metric.mem_closure_iff.mp hi (ε : ℝ) hε_pos).imp fun z hz ↦
          ⟨Metric.mem_ball.mpr (dist_comm y z ▸ hz.2), hz.1⟩
      obtain ⟨z, hz_ball, hz_add⟩ := hne_ball
      rw [Set.mem_add] at hz_add
      obtain ⟨h, hh, g_val, hg_mem_int, rfl⟩ := hz_add
      rw [coe_growthIntegral, mem_intervalAumannIntegral_iff_intervalIntegral
        ((part.mem_Icc i.castSucc).2)] at hg_mem_int
      obtain ⟨ghat, hghat_int, hghat_mem, rfl⟩ := hg_mem_int
      have hstep_le : part.pts i.castSucc ≤ part.pts i.succ :=
        (part.strictMono (Fin.castSucc_lt_succ (i := i))).le
      have hghat_step : IntervalIntegrable ghat volume (part.pts i.castSucc) (part.pts i.succ) :=
        hghat_int.mono_set (by
          rw [uIcc_of_le (part.mem_Icc i.castSucc).2, uIcc_of_le hstep_le]
          exact Icc_subset_Icc_right (part.mem_Icc i.succ).2)
      have hghat_tail : IntervalIntegrable ghat volume (part.pts i.succ) t :=
        hghat_int.mono_set (by
          rw [uIcc_of_le (part.mem_Icc i.castSucc).2, uIcc_of_le (part.mem_Icc i.succ).2]
          exact Icc_subset_Icc_left hstep_le)
      let x_cand : E := h + ∫ τ in (part.pts i.succ)..t, ghat τ
      have hx_cand_mem : x_cand ∈ (M.lowerRiemannAumannSum ht part ω : Set E) := by
        refine Or.inr (Set.mem_iUnion.mpr ⟨i, subset_closure (Set.mem_add.mpr ?_)⟩)
        refine ⟨h, hh, ∫ τ in (part.pts i.succ)..t, ghat τ, ?_, rfl⟩
        rw [coe_growthIntegral,
          mem_intervalAumannIntegral_iff_intervalIntegral (part.mem_Icc i.succ).2]
        exact ⟨ghat, hghat_tail, fun τ hτ ↦ hghat_mem τ ⟨hstep_le.trans hτ.1, hτ.2⟩, rfl⟩
      have hdiff_norm : dist (h + ∫ τ in (part.pts i.castSucc)..t, ghat τ) x_cand ≤
          part.mesh * hausdorffNorm (M.boundSet : Set E) := by
        dsimp only [x_cand]
        rw [dist_eq_norm, add_sub_add_left_eq_sub,
          ← intervalIntegral.integral_add_adjacent_intervals hghat_step hghat_tail,
          add_sub_cancel_right]
        have hint_le : ‖∫ τ in (part.pts i.castSucc)..(part.pts i.succ), ghat τ‖ ≤
            hausdorffNorm (M.boundSet : Set E) * |part.pts i.succ - part.pts i.castSucc| := by
          refine intervalIntegral.norm_integral_le_of_norm_le_const fun τ hτ ↦ ?_
          rw [uIoc_of_le hstep_le] at hτ
          have hτ_Icc : τ ∈ Icc (part.pts i.castSucc) t :=
            ⟨hτ.1.le, hτ.2.trans (part.mem_Icc i.succ).2⟩
          exact (norm_le_hausdorffNorm (M.isBounded_growthSetReal ω τ)
            (hghat_mem τ hτ_Icc)).trans (M.hausdorffNorm_growthSetReal_le ω τ)
        rw [abs_of_nonneg (sub_nonneg.mpr hstep_le), mul_comm] at hint_le
        exact hint_le.trans (mul_le_mul_of_nonneg_right (part.step_le_mesh i)
          (hausdorffNorm_nonneg _))
      have hydist : edist y x_cand ≤
          ENNReal.ofReal (part.mesh * hausdorffNorm (M.boundSet : Set E)) + (ε : ℝ≥0∞) := by
        calc edist y x_cand
            ≤ edist y (h + ∫ τ in (part.pts i.castSucc)..t, ghat τ) +
                edist (h + ∫ τ in (part.pts i.castSucc)..t, ghat τ) x_cand :=
              edist_triangle _ _ _
          _ ≤ (ε : ℝ≥0∞) + ENNReal.ofReal (part.mesh * hausdorffNorm (M.boundSet : Set E)) := by
              refine add_le_add ?_ ?_
              · rw [edist_dist, dist_comm]
                exact (ENNReal.ofReal_le_ofReal (Metric.mem_ball.mp hz_ball).le).trans
                  (by simp)
              · rw [edist_dist]
                exact ENNReal.ofReal_le_ofReal hdiff_norm
          _ = ENNReal.ofReal (part.mesh * hausdorffNorm (M.boundSet : Set E)) + (ε : ℝ≥0∞) :=
              add_comm _ _
      exact (Metric.infEDist_le_edist_of_mem hx_cand_mem).trans hydist

/-- Quantitative bound for **Proposition 4.5** in real Hausdorff distance. -/
theorem BirthGrowthModel.hausdorffDist_lower_upper_le (M : BirthGrowthModel E Ω t₀ T)
    {t : ℝ} (ht : t ∈ Icc t₀ T) (part : TimePartition t₀ t) (ω : Ω) :
    Metric.hausdorffDist (M.lowerRiemannAumannSum ht part ω : Set E)
        (M.upperRiemannAumannSum ht part ω : Set E) ≤
      part.mesh * hausdorffNorm (M.boundSet : Set E) := by
  rw [Metric.hausdorffDist]
  have hnonneg : 0 ≤ part.mesh * hausdorffNorm (M.boundSet : Set E) :=
    mul_nonneg part.mesh_nonneg (hausdorffNorm_nonneg _)
  calc (Metric.hausdorffEDist (M.lowerRiemannAumannSum ht part ω : Set E)
          (M.upperRiemannAumannSum ht part ω : Set E)).toReal
      ≤ (ENNReal.ofReal (part.mesh * hausdorffNorm (M.boundSet : Set E))).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top (M.hausdorffEDist_lower_upper_le ht part ω)
    _ = part.mesh * hausdorffNorm (M.boundSet : Set E) := ENNReal.toReal_ofReal hnonneg

/-- **Proposition 4.5**: Along any refinement sequence $\{P_j\}_{j \in \mathbb{N}}$ of $[t_0, t]$
with $|P_j| \to 0$, $\delta_H(s_{P_j}(t)(\omega), S_{P_j}(t)(\omega)) \to 0$ for every
$\omega \in \Omega$ (and hence almost surely). -/
theorem BirthGrowthModel.tendsto_hausdorffDist_lower_upper (M : BirthGrowthModel E Ω t₀ T)
    {t : ℝ} (ht : t ∈ Icc t₀ T) (partSeq : ℕ → TimePartition t₀ t)
    (hmesh : Tendsto (fun j ↦ (partSeq j).mesh) atTop (𝓝 0)) (ω : Ω) :
    Tendsto (fun j ↦ Metric.hausdorffDist (M.lowerRiemannAumannSum ht (partSeq j) ω : Set E)
      (M.upperRiemannAumannSum ht (partSeq j) ω : Set E)) atTop (𝓝 0) := by
  refine squeeze_zero (fun _ ↦ Metric.hausdorffDist_nonneg)
    (fun j ↦ M.hausdorffDist_lower_upper_le ht (partSeq j) ω) ?_
  simpa using hmesh.mul_const (hausdorffNorm (M.boundSet : Set E))

end MeshConvergence

/-! ### Partition independence and definition of the Geometric Random Process (Def. 4.8) -/

section GeometricRandomProcess

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {Ω : Type*} {t₀ T : ℝ}

/-- Every lower Riemann–Aumann sum $s_{P_1}(t)(\omega)$ is contained in every upper
Riemann–Aumann sum $S_{P_2}(t)(\omega)$ for arbitrary partitions $P_1, P_2$ of $[t_0, t]$. -/
theorem BirthGrowthModel.lowerRiemannAumannSum_le_upper_of_any (M : BirthGrowthModel E Ω t₀ T)
    {t : ℝ} (ht : t ∈ Icc t₀ T) (part₁ part₂ : TimePartition t₀ t) (ω : Ω) :
    M.lowerRiemannAumannSum ht part₁ ω ≤ M.upperRiemannAumannSum ht part₂ ω := by
  obtain ⟨part, h₁, h₂⟩ := part₁.exists_commonRefinement part₂
  exact (M.lowerRiemannAumannSum_mono_of_isRefinement ht h₁ ω).trans
    ((M.lowerRiemannAumannSum_le_upper ht part ω).trans
      (M.upperRiemannAumannSum_anti_of_isRefinement ht h₂ ω))

/-- **Definition 4.8 (Geometric Random Process $\Theta_t$)**: For $t \in [t_0, T]$ and
$\omega \in \Omega$, $\Theta_t(\omega)$ is the canonical common limit of all lower and upper
Riemann–Aumann approximations on $[t_0, t]$, realized canonically as the intersection
$\bigcap_{P} S_P(t)(\omega)$ over all partitions of $[t_0, t]$. -/
noncomputable def BirthGrowthModel.geometricProcess (M : BirthGrowthModel E Ω t₀ T)
    (ω : Ω) (t : Icc t₀ T) : NonemptyCloseds E :=
  ⟨⟨⋂ part : TimePartition t₀ (t : ℝ), (M.upperRiemannAumannSum t.2 part ω : Set E),
      isClosed_iInter fun part ↦ (M.upperRiemannAumannSum t.2 part ω).isClosed⟩,
    by
      obtain ⟨x₀, hx₀⟩ :=
        (closedAdd (M.B ω ⟨t₀, left_mem_Icc.mpr M.t₀_le_T⟩) (M.growthIntegral t.2.1 ω)).nonempty
      exact ⟨x₀, Set.mem_iInter.mpr fun _ ↦ Or.inl hx₀⟩⟩

/-- Definitional carrier identity $\Theta_t(\omega) = \bigcap_{P} S_P(t)(\omega)$. -/
theorem BirthGrowthModel.coe_geometricProcess (M : BirthGrowthModel E Ω t₀ T)
    (ω : Ω) (t : Icc t₀ T) :
    (M.geometricProcess ω t : Set E) =
      ⋂ part : TimePartition t₀ (t : ℝ), (M.upperRiemannAumannSum t.2 part ω : Set E) := rfl

/-- At the initial time $t = t_0$, $\Theta_{t_0}(\omega) = B_{t_0}(\omega)$. -/
@[simp]
theorem BirthGrowthModel.geometricProcess_initial (M : BirthGrowthModel E Ω t₀ T) (ω : Ω) :
    M.geometricProcess ω ⟨t₀, left_mem_Icc.mpr M.t₀_le_T⟩ =
      M.B ω ⟨t₀, left_mem_Icc.mpr M.t₀_le_T⟩ := by
  apply NonemptyCloseds.ext
  refine Subset.antisymm ?_ ?_
  · intro x hx
    have htriv := Set.mem_iInter.mp hx (TimePartition.trivial t₀)
    rcases htriv with hx0 | hxU
    · rw [M.growthIntegral_same t₀ ω, closedAdd_singleton_zero] at hx0
      exact hx0
    · rw [Set.mem_iUnion] at hxU
      obtain ⟨i, _⟩ := hxU
      exact Fin.elim0 i
  · intro x hx
    refine Set.mem_iInter.mpr fun _ ↦ Or.inl ?_
    rw [M.growthIntegral_same t₀ ω, closedAdd_singleton_zero]
    exact hx

/-- **Corollary 4.7 & Definition 4.8**: Along any refinement sequence $\{P_j\}_{j \in \mathbb{N}}$
of $[t_0, t]$ with $|P_j| \to 0$,
$$\overline{\bigcup_{j \in \mathbb{N}} s_{P_j}(t)(\omega)} = \Theta_t(\omega) =
  \bigcap_{j \in \mathbb{N}} S_{P_j}(t)(\omega).$$ -/
theorem BirthGrowthModel.geometricProcess_eq_iInter_and_closure_iUnion
    (M : BirthGrowthModel E Ω t₀ T) (t : Icc t₀ T) (partSeq : ℕ → TimePartition t₀ (t : ℝ))
    (hmesh : Tendsto (fun j ↦ (partSeq j).mesh) atTop (𝓝 0)) (ω : Ω) :
    closure (⋃ j : ℕ, (M.lowerRiemannAumannSum t.2 (partSeq j) ω : Set E)) =
        (M.geometricProcess ω t : Set E) ∧
      (M.geometricProcess ω t : Set E) =
        ⋂ j : ℕ, (M.upperRiemannAumannSum t.2 (partSeq j) ω : Set E) := by
  have hsub1 : closure (⋃ j : ℕ, (M.lowerRiemannAumannSum t.2 (partSeq j) ω : Set E)) ⊆
      (M.geometricProcess ω t : Set E) := by
    refine (M.geometricProcess ω t).isClosed.closure_subset_iff.mpr ?_
    refine Set.iUnion_subset fun j ↦ Set.subset_iInter fun part' ↦ ?_
    exact M.lowerRiemannAumannSum_le_upper_of_any t.2 (partSeq j) part' ω
  have hsub2 : (M.geometricProcess ω t : Set E) ⊆
      ⋂ j : ℕ, (M.upperRiemannAumannSum t.2 (partSeq j) ω : Set E) :=
    Set.subset_iInter fun j ↦ Set.iInter_subset _ (partSeq j)
  have hsub3 : (⋂ j : ℕ, (M.upperRiemannAumannSum t.2 (partSeq j) ω : Set E)) ⊆
      closure (⋃ j : ℕ, (M.lowerRiemannAumannSum t.2 (partSeq j) ω : Set E)) := by
    intro y hy
    rw [Metric.mem_closure_iff]
    intro ε hε
    have ht0 : Tendsto (fun j ↦ (partSeq j).mesh * hausdorffNorm (M.boundSet : Set E))
        atTop (𝓝 0) := by
      simpa using hmesh.mul_const (hausdorffNorm (M.boundSet : Set E))
    obtain ⟨j, hj⟩ :=
      (tendsto_order.mp ht0).2 (ε / 2) (half_pos hε) |>.exists
    have hyj : y ∈ (M.upperRiemannAumannSum t.2 (partSeq j) ω : Set E) := Set.mem_iInter.mp hy j
    have hinf_lt : Metric.infEDist y (M.lowerRiemannAumannSum t.2 (partSeq j) ω : Set E) <
        ENNReal.ofReal (ε / 2) := by
      calc Metric.infEDist y (M.lowerRiemannAumannSum t.2 (partSeq j) ω : Set E)
          ≤ Metric.hausdorffEDist (M.upperRiemannAumannSum t.2 (partSeq j) ω : Set E)
              (M.lowerRiemannAumannSum t.2 (partSeq j) ω : Set E) :=
            Metric.infEDist_le_hausdorffEDist_of_mem hyj
        _ = Metric.hausdorffEDist (M.lowerRiemannAumannSum t.2 (partSeq j) ω : Set E)
              (M.upperRiemannAumannSum t.2 (partSeq j) ω : Set E) := Metric.hausdorffEDist_comm
        _ ≤ ENNReal.ofReal ((partSeq j).mesh * hausdorffNorm (M.boundSet : Set E)) :=
            M.hausdorffEDist_lower_upper_le t.2 (partSeq j) ω
        _ < ENNReal.ofReal (ε / 2) := ENNReal.ofReal_lt_ofReal_iff (half_pos hε) |>.mpr hj
    obtain ⟨x, hxL, hx_edist⟩ := Metric.infEDist_lt_iff.mp hinf_lt
    refine ⟨x, Set.mem_iUnion.mpr ⟨j, hxL⟩, ?_⟩
    rw [edist_dist] at hx_edist
    have hx_dist : dist y x < ε / 2 :=
      (ENNReal.ofReal_lt_ofReal_iff (half_pos hε)).mp hx_edist
    linarith
  exact ⟨Subset.antisymm hsub1 (hsub2.trans hsub3), Subset.antisymm hsub2 (hsub3.trans hsub1)⟩

/-- Quantitative extended-Hausdorff bound from $s_P(t)(\omega)$ and $S_P(t)(\omega)$ to
$\Theta_t(\omega)$. -/
theorem BirthGrowthModel.hausdorffEDist_riemannAumannSum_geometricProcess_le
    (M : BirthGrowthModel E Ω t₀ T) (t : Icc t₀ T) (part : TimePartition t₀ (t : ℝ)) (ω : Ω) :
    Metric.hausdorffEDist (M.lowerRiemannAumannSum t.2 part ω : Set E)
        (M.geometricProcess ω t : Set E) ≤
      ENNReal.ofReal (part.mesh * hausdorffNorm (M.boundSet : Set E)) ∧
      Metric.hausdorffEDist (M.upperRiemannAumannSum t.2 part ω : Set E)
        (M.geometricProcess ω t : Set E) ≤
      ENNReal.ofReal (part.mesh * hausdorffNorm (M.boundSet : Set E)) := by
  have hL_Θ : (M.lowerRiemannAumannSum t.2 part ω : Set E) ⊆
      (M.geometricProcess ω t : Set E) :=
    Set.subset_iInter fun part' ↦ M.lowerRiemannAumannSum_le_upper_of_any t.2 part part' ω
  have hΘ_U : (M.geometricProcess ω t : Set E) ⊆
      (M.upperRiemannAumannSum t.2 part ω : Set E) :=
    Set.iInter_subset _ part
  constructor
  · rw [Metric.hausdorffEDist_def]
    refine max_le (iSup₂_le fun x hx ↦ ?_) (iSup₂_le fun y hy ↦ ?_)
    · rw [Metric.infEDist_zero_of_mem (hL_Θ hx)]
      exact zero_le
    · exact (Metric.infEDist_le_hausdorffEDist_of_mem (hΘ_U hy)).trans
        (Metric.hausdorffEDist_comm.trans_le (M.hausdorffEDist_lower_upper_le t.2 part ω))
  · rw [Metric.hausdorffEDist_def]
    refine max_le (iSup₂_le fun y hy ↦ ?_) (iSup₂_le fun x hx ↦ ?_)
    · exact (Metric.infEDist_anti hL_Θ).trans
        ((Metric.infEDist_le_hausdorffEDist_of_mem hy).trans
          (Metric.hausdorffEDist_comm.trans_le (M.hausdorffEDist_lower_upper_le t.2 part ω)))
    · rw [Metric.infEDist_zero_of_mem (hΘ_U hx)]
      exact zero_le

/-- Along any refinement sequence $\{P_j\}$ with $|P_j| \to 0$, both $s_{P_j}(t)(\omega)$ and
$S_{P_j}(t)(\omega)$ converge to $\Theta_t(\omega)$ in extended Hausdorff distance. -/
theorem BirthGrowthModel.tendsto_hausdorffEDist_geometricProcess
    (M : BirthGrowthModel E Ω t₀ T) (t : Icc t₀ T) (partSeq : ℕ → TimePartition t₀ (t : ℝ))
    (hmesh : Tendsto (fun j ↦ (partSeq j).mesh) atTop (𝓝 0)) (ω : Ω) :
    Tendsto (fun j ↦ Metric.hausdorffEDist (M.lowerRiemannAumannSum t.2 (partSeq j) ω : Set E)
        (M.geometricProcess ω t : Set E)) atTop (𝓝 0) ∧
      Tendsto (fun j ↦ Metric.hausdorffEDist (M.upperRiemannAumannSum t.2 (partSeq j) ω : Set E)
        (M.geometricProcess ω t : Set E)) atTop (𝓝 0) := by
  have hRHS : Tendsto (fun j ↦ ENNReal.ofReal
      ((partSeq j).mesh * hausdorffNorm (M.boundSet : Set E))) atTop (𝓝 0) := by
    have h0 : Tendsto (fun j ↦ (partSeq j).mesh * hausdorffNorm (M.boundSet : Set E))
        atTop (𝓝 0) := by
      simpa using hmesh.mul_const (hausdorffNorm (M.boundSet : Set E))
    have h1 := (ENNReal.continuous_ofReal.tendsto 0).comp h0
    rw [ENNReal.ofReal_zero] at h1
    exact h1
  exact ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hRHS (fun _ ↦ zero_le)
      (fun j ↦ (M.hausdorffEDist_riemannAumannSum_geometricProcess_le t (partSeq j) ω).1),
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hRHS (fun _ ↦ zero_le)
      (fun j ↦ (M.hausdorffEDist_riemannAumannSum_geometricProcess_le t (partSeq j) ω).2)⟩

/-- **Proposition 4.6**: For any two refinement sequences $\{P_j\}_{j \in \mathbb{N}}$ and
$\{P'_l\}_{l \in \mathbb{N}}$ of $[t_0, t]$ with $|P_j| \to 0$ and $|P'_l| \to 0$,
$\lim_{(j, l) \to (\infty, \infty)} \delta_H(s_{P_j}, s_{P'_l}) = 0$ and
$\lim_{(j, l) \to (\infty, \infty)} \delta_H(S_{P_j}, S_{P'_l}) = 0$. -/
theorem BirthGrowthModel.tendsto_hausdorffDist_two_refinement_seqs
    (M : BirthGrowthModel E Ω t₀ T) (t : Icc t₀ T)
    (partSeq₁ partSeq₂ : ℕ → TimePartition t₀ (t : ℝ))
    (hmesh₁ : Tendsto (fun j ↦ (partSeq₁ j).mesh) atTop (𝓝 0))
    (hmesh₂ : Tendsto (fun l ↦ (partSeq₂ l).mesh) atTop (𝓝 0)) (ω : Ω) :
    Tendsto (fun p : ℕ × ℕ ↦ Metric.hausdorffDist
        (M.lowerRiemannAumannSum t.2 (partSeq₁ p.1) ω : Set E)
        (M.lowerRiemannAumannSum t.2 (partSeq₂ p.2) ω : Set E)) (atTop ×ˢ atTop) (𝓝 0) ∧
      Tendsto (fun p : ℕ × ℕ ↦ Metric.hausdorffDist
        (M.upperRiemannAumannSum t.2 (partSeq₁ p.1) ω : Set E)
        (M.upperRiemannAumannSum t.2 (partSeq₂ p.2) ω : Set E)) (atTop ×ˢ atTop) (𝓝 0) := by
  obtain ⟨hL₁, hU₁⟩ := M.tendsto_hausdorffEDist_geometricProcess t partSeq₁ hmesh₁ ω
  obtain ⟨hL₂, hU₂⟩ := M.tendsto_hausdorffEDist_geometricProcess t partSeq₂ hmesh₂ ω
  have hdL₁ : Tendsto (fun j ↦ Metric.hausdorffDist
      (M.lowerRiemannAumannSum t.2 (partSeq₁ j) ω : Set E) (M.geometricProcess ω t : Set E))
      atTop (𝓝 0) := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hL₁).trans (by simp)
  have hdL₂ : Tendsto (fun l ↦ Metric.hausdorffDist
      (M.lowerRiemannAumannSum t.2 (partSeq₂ l) ω : Set E) (M.geometricProcess ω t : Set E))
      atTop (𝓝 0) := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hL₂).trans (by simp)
  have hdU₁ : Tendsto (fun j ↦ Metric.hausdorffDist
      (M.upperRiemannAumannSum t.2 (partSeq₁ j) ω : Set E) (M.geometricProcess ω t : Set E))
      atTop (𝓝 0) := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hU₁).trans (by simp)
  have hdU₂ : Tendsto (fun l ↦ Metric.hausdorffDist
      (M.upperRiemannAumannSum t.2 (partSeq₂ l) ω : Set E) (M.geometricProcess ω t : Set E))
      atTop (𝓝 0) := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hU₂).trans (by simp)
  have hfinL : ∀ part₀ : TimePartition t₀ (t : ℝ),
      Metric.hausdorffEDist (M.lowerRiemannAumannSum t.2 part₀ ω : Set E)
        (M.geometricProcess ω t : Set E) ≠ ⊤ := fun part₀ ↦
    ne_of_lt (lt_of_le_of_lt
      (M.hausdorffEDist_riemannAumannSum_geometricProcess_le t part₀ ω).1 ENNReal.ofReal_lt_top)
  have hfinU : ∀ part₀ : TimePartition t₀ (t : ℝ),
      Metric.hausdorffEDist (M.upperRiemannAumannSum t.2 part₀ ω : Set E)
        (M.geometricProcess ω t : Set E) ≠ ⊤ := fun part₀ ↦
    ne_of_lt (lt_of_le_of_lt
      (M.hausdorffEDist_riemannAumannSum_geometricProcess_le t part₀ ω).2 ENNReal.ofReal_lt_top)
  constructor
  · refine squeeze_zero (g := fun p : ℕ × ℕ ↦
        Metric.hausdorffDist (M.lowerRiemannAumannSum t.2 (partSeq₁ p.1) ω : Set E)
          (M.geometricProcess ω t : Set E) +
        Metric.hausdorffDist (M.lowerRiemannAumannSum t.2 (partSeq₂ p.2) ω : Set E)
          (M.geometricProcess ω t : Set E))
      (fun _ ↦ Metric.hausdorffDist_nonneg) (fun p ↦ ?_) ?_
    · calc Metric.hausdorffDist (M.lowerRiemannAumannSum t.2 (partSeq₁ p.1) ω : Set E)
              (M.lowerRiemannAumannSum t.2 (partSeq₂ p.2) ω : Set E)
          ≤ Metric.hausdorffDist (M.lowerRiemannAumannSum t.2 (partSeq₁ p.1) ω : Set E)
              (M.geometricProcess ω t : Set E) +
            Metric.hausdorffDist (M.geometricProcess ω t : Set E)
              (M.lowerRiemannAumannSum t.2 (partSeq₂ p.2) ω : Set E) :=
            Metric.hausdorffDist_triangle (hfinL (partSeq₁ p.1))
          _ = Metric.hausdorffDist (M.lowerRiemannAumannSum t.2 (partSeq₁ p.1) ω : Set E)
              (M.geometricProcess ω t : Set E) +
            Metric.hausdorffDist (M.lowerRiemannAumannSum t.2 (partSeq₂ p.2) ω : Set E)
              (M.geometricProcess ω t : Set E) :=
            congrArg _ Metric.hausdorffDist_comm
    · simpa using (hdL₁.comp tendsto_fst).add (hdL₂.comp tendsto_snd)
  · refine squeeze_zero (g := fun p : ℕ × ℕ ↦
        Metric.hausdorffDist (M.upperRiemannAumannSum t.2 (partSeq₁ p.1) ω : Set E)
          (M.geometricProcess ω t : Set E) +
        Metric.hausdorffDist (M.upperRiemannAumannSum t.2 (partSeq₂ p.2) ω : Set E)
          (M.geometricProcess ω t : Set E))
      (fun _ ↦ Metric.hausdorffDist_nonneg) (fun p ↦ ?_) ?_
    · calc Metric.hausdorffDist (M.upperRiemannAumannSum t.2 (partSeq₁ p.1) ω : Set E)
              (M.upperRiemannAumannSum t.2 (partSeq₂ p.2) ω : Set E)
          ≤ Metric.hausdorffDist (M.upperRiemannAumannSum t.2 (partSeq₁ p.1) ω : Set E)
              (M.geometricProcess ω t : Set E) +
            Metric.hausdorffDist (M.geometricProcess ω t : Set E)
              (M.upperRiemannAumannSum t.2 (partSeq₂ p.2) ω : Set E) :=
            Metric.hausdorffDist_triangle (hfinU (partSeq₁ p.1))
        _ = Metric.hausdorffDist (M.upperRiemannAumannSum t.2 (partSeq₁ p.1) ω : Set E)
              (M.geometricProcess ω t : Set E) +
            Metric.hausdorffDist (M.upperRiemannAumannSum t.2 (partSeq₂ p.2) ω : Set E)
              (M.geometricProcess ω t : Set E) :=
            congrArg _ Metric.hausdorffDist_comm
    · simpa using (hdU₁.comp tendsto_fst).add (hdU₂.comp tendsto_snd)

end GeometricRandomProcess

/-! ### Monotonicity and adaptedness of the Geometric Random Process (Lemma 4.11 & Theorem 4.9) -/

section MonotonicityAndAdaptedness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {Ω : Type*} {t₀ T : ℝ}

/-- **Lemma 4.11 (right-extension case)**: If $t_0 \le s < t \le T$ and $P^s$ is a partition of
$[t_0, s]$, then for $P^t = P^s \cup \{t\}$,
$$s_{P^s}(s)(\omega) \subseteq s_{P^t}(t)(\omega) \qquad\text{and}\qquad
  S_{P^s}(s)(\omega) \subseteq S_{P^t}(t)(\omega).$$ -/
theorem BirthGrowthModel.riemannAumannSum_le_of_extendRight
    (M : BirthGrowthModel E Ω t₀ T)
    {s t : ℝ} (hs : s ∈ Icc t₀ T) (ht : t ∈ Icc t₀ T) (hst : s < t)
    (partS : TimePartition t₀ s) (ω : Ω) :
    M.lowerRiemannAumannSum hs partS ω ≤
        M.lowerRiemannAumannSum ht (partS.extendRight hst) ω ∧
      M.upperRiemannAumannSum hs partS ω ≤
        M.upperRiemannAumannSum ht (partS.extendRight hst) ω := by
  let partT := partS.extendRight hst
  have hpts_eq : ∀ j : Fin (partS.n + 1), partT.pts j.castSucc = partS.pts j :=
    fun j ↦ Fin.snoc_castSucc (α := fun _ : Fin (partS.n + 2) ↦ ℝ) t partS.pts j
  have hG_head : (M.growthIntegral hs.1 ω : Set E) ⊆ (M.growthIntegral ht.1 ω : Set E) :=
    M.growthIntegral_le_of_subinterval ω le_rfl hs.1 hst.le
  constructor
  · intro x hx
    rcases hx with hx0 | hxU
    · exact Or.inl (closedAddSet_mono Subset.rfl hG_head hx0)
    · refine Or.inr ?_
      rw [Set.mem_iUnion] at hxU ⊢
      obtain ⟨i, hi⟩ := hxU
      let i' : Fin partT.n := i.castSucc
      have heq_prev : partT.pts i'.castSucc = partS.pts i.castSucc := hpts_eq i.castSucc
      have heq_succ : partT.pts i'.succ = partS.pts i.succ := hpts_eq i.succ
      have hΔeq : (M.nucleationIncrement ht ω partT i' : Set E) =
          (M.nucleationIncrement hs ω partS i : Set E) := by
        simp only [coe_nucleationIncrement, heq_prev, heq_succ]
      have hG_sub : (M.growthIntegral (partS.mem_Icc i.succ).2 ω : Set E) ⊆
          (M.growthIntegral (partT.mem_Icc i'.succ).2 ω : Set E) := by
        have hG' : (M.growthIntegral (partS.mem_Icc i.succ).2 ω : Set E) ⊆
            (M.growthIntegral ((partS.mem_Icc i.succ).2.trans hst.le) ω : Set E) :=
          M.growthIntegral_le_of_subinterval ω le_rfl (partS.mem_Icc i.succ).2 hst.le
        simpa only [coe_growthIntegral, heq_succ] using hG'
      exact ⟨i', by rw [hΔeq]; exact closedAddSet_mono Subset.rfl hG_sub hi⟩
  · intro x hx
    rcases hx with hx0 | hxU
    · exact Or.inl (closedAddSet_mono Subset.rfl hG_head hx0)
    · refine Or.inr ?_
      rw [Set.mem_iUnion] at hxU ⊢
      obtain ⟨i, hi⟩ := hxU
      let i' : Fin partT.n := i.castSucc
      have heq_prev : partT.pts i'.castSucc = partS.pts i.castSucc := hpts_eq i.castSucc
      have heq_succ : partT.pts i'.succ = partS.pts i.succ := hpts_eq i.succ
      have hΔeq : (M.nucleationIncrement ht ω partT i' : Set E) =
          (M.nucleationIncrement hs ω partS i : Set E) := by
        simp only [coe_nucleationIncrement, heq_prev, heq_succ]
      have hG_sub : (M.growthIntegral (partS.mem_Icc i.castSucc).2 ω : Set E) ⊆
          (M.growthIntegral (partT.mem_Icc i'.castSucc).2 ω : Set E) := by
        have hG' : (M.growthIntegral (partS.mem_Icc i.castSucc).2 ω : Set E) ⊆
            (M.growthIntegral ((partS.mem_Icc i.castSucc).2.trans hst.le) ω : Set E) :=
          M.growthIntegral_le_of_subinterval ω le_rfl (partS.mem_Icc i.castSucc).2 hst.le
        simpa only [coe_growthIntegral, heq_prev] using hG'
      exact ⟨i', by rw [hΔeq]; exact closedAddSet_mono Subset.rfl hG_sub hi⟩

/-- Helper for Lemma 4.11: if `partT` agrees with `partS` on `[t₀, s]` (i.e., `partT` is an
end-extension of `partS` to `[t₀, t]`), then `partT.pts` matches `partS.pts` on the first
`partS.n + 1` nodes. -/
private lemma TimePartition.prefix_pts_eq {t₀ s t : ℝ}
    {partS : TimePartition t₀ s} {partT : TimePartition t₀ t}
    (hprefix : Set.range partS.pts = Set.range partT.pts ∩ Icc t₀ s) :
    ∀ j : Fin (partS.n + 1), ∃ hk : j.1 < partT.n + 1, partT.pts ⟨j.1, hk⟩ = partS.pts j := by
  intro ⟨j, hj⟩
  induction j with
  | zero =>
    exact ⟨Nat.zero_lt_succ _, partT.start_eq.trans partS.start_eq.symm⟩
  | succ j ih =>
    obtain ⟨hk_j, hpts_j⟩ := ih (Nat.lt_of_succ_lt hj)
    have hmem_T : partS.pts ⟨j + 1, hj⟩ ∈ Set.range partT.pts := by
      have h := Set.mem_range_self (f := partS.pts) ⟨j + 1, hj⟩
      rw [hprefix] at h
      exact h.1
    obtain ⟨m, hm⟩ := hmem_T
    have hjm : j < m.1 := by
      have hlt_val : partT.pts ⟨j, hk_j⟩ < partT.pts m := by
        rw [hpts_j, hm]
        exact partS.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self j))
      have hlt_fin : (⟨j, hk_j⟩ : Fin (partT.n + 1)) < m :=
        partT.strictMono.lt_iff_lt.mp hlt_val
      exact hlt_fin
    have hmj : m.1 ≤ j + 1 := by
      by_contra hnot
      have hj1_lt : j + 1 < m.1 := by omega
      have hlt_val : partT.pts ⟨j + 1, hj1_lt.trans m.2⟩ < partS.pts ⟨j + 1, hj⟩ := by
        rw [← hm]
        exact partT.strictMono (Fin.mk_lt_mk.mpr hj1_lt)
      have hmem_Icc : partT.pts ⟨j + 1, hj1_lt.trans m.2⟩ ∈ Set.range partT.pts ∩ Icc t₀ s := by
        refine ⟨Set.mem_range_self _, (partT.mem_Icc _).1, ?_⟩
        exact hlt_val.le.trans (partS.mem_Icc ⟨j + 1, hj⟩).2
      rw [← hprefix] at hmem_Icc
      obtain ⟨r, hr⟩ := hmem_Icc
      have hjr : j < r.1 := by
        have : partS.pts ⟨j, Nat.lt_of_succ_lt hj⟩ < partS.pts r := by
          rw [← hpts_j, hr]
          exact partT.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self j))
        exact Fin.mk_lt_mk.mp (partS.strictMono.lt_iff_lt.mp this)
      have hrj1 : r.1 < j + 1 := by
        have : partS.pts r < partS.pts ⟨j + 1, hj⟩ := by
          rw [hr]
          exact hlt_val
        exact Fin.mk_lt_mk.mp (partS.strictMono.lt_iff_lt.mp this)
      omega
    have hm_eq : m.1 = j + 1 := by omega
    have hk_j1 : j + 1 < partT.n + 1 := by omega
    have hfin : (⟨j + 1, hk_j1⟩ : Fin (partT.n + 1)) = m := Fin.ext hm_eq.symm
    exact ⟨hk_j1, by rw [hfin, hm]⟩

/-- Helper for Theorem 4.9: every partition `partT` of `[t₀, t]` admits a refinement `partT'`
and a prefix partition `partS` of `[t₀, s]` with
`Set.range partS.pts = Set.range partT'.pts ∩ Icc t₀ s`. -/
private lemma TimePartition.exists_prefix_subPartition_of_lt {t₀ s t : ℝ} (hs : t₀ ≤ s)
    (hst : s < t) (partT : TimePartition t₀ t) :
    ∃ (partT' : TimePartition t₀ t) (partS : TimePartition t₀ s),
      partT.IsRefinement partT' ∧ Set.range partS.pts = Set.range partT'.pts ∩ Icc t₀ s := by
  by_cases hs_mem : s ∈ Set.range partT.pts
  · obtain ⟨k, hk⟩ := hs_mem
    let partS : TimePartition t₀ s :=
      { n := k.1
        pts := fun j ↦ partT.pts ⟨j.1, Nat.lt_of_le_of_lt (Nat.le_of_lt_succ j.2) k.2⟩
        strictMono := fun i j hij ↦ partT.strictMono (Fin.mk_lt_mk.mpr hij)
        start_eq := partT.start_eq
        end_eq := hk }
    refine ⟨partT, partS, TimePartition.IsRefinement.refl partT, ?_⟩
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨j, rfl⟩
      exact ⟨⟨_, rfl⟩, partS.mem_Icc j⟩
    · rintro _ ⟨⟨j, rfl⟩, hy_Icc⟩
      have hjk : j.1 ≤ k.1 := by
        have : partT.pts j ≤ partT.pts k := hk ▸ hy_Icc.2
        exact Fin.mk_le_mk.mp (partT.strictMono.le_iff_le.mp this)
      exact ⟨⟨j.1, Nat.lt_succ_of_le hjk⟩, rfl⟩
  · set ins := partT.insertPoint ⟨hs, hst.le⟩ hs_mem
    let partT' := ins.2.1
    have hrange' : Set.range partT'.pts = insert s (Set.range partT.pts) := ins.2.2.2.2.2.1
    have hs_mem' : s ∈ Set.range partT'.pts := by
      rw [hrange']
      exact Set.mem_insert s _
    obtain ⟨k, hk⟩ := hs_mem'
    let partS : TimePartition t₀ s :=
      { n := k.1
        pts := fun j ↦ partT'.pts ⟨j.1, Nat.lt_of_le_of_lt (Nat.le_of_lt_succ j.2) k.2⟩
        strictMono := fun i j hij ↦ partT'.strictMono (Fin.mk_lt_mk.mpr hij)
        start_eq := partT'.start_eq
        end_eq := hk }
    refine ⟨partT', partS, ?_, ?_⟩
    · rw [TimePartition.IsRefinement_def, hrange']
      exact Set.subset_insert _ _
    · refine Subset.antisymm ?_ ?_
      · rintro _ ⟨j, rfl⟩
        exact ⟨⟨_, rfl⟩, partS.mem_Icc j⟩
      · rintro _ ⟨⟨j, rfl⟩, hy_Icc⟩
        have hjk : j.1 ≤ k.1 := by
          have : partT'.pts j ≤ partT'.pts k := hk ▸ hy_Icc.2
          exact Fin.mk_le_mk.mp (partT'.strictMono.le_iff_le.mp this)
        exact ⟨⟨j.1, Nat.lt_succ_of_le hjk⟩, rfl⟩

/-- **Lemma 4.11**: If $t_0 \le s < t \le T$ and $P^s, P^t$ are partitions of $[t_0, s]$ and
$[t_0, t]$ with $P^t$ extending $P^s$ to the right of $s$ ($P^s = P^t \cap [t_0, s]$), then
$s_{P^s}(s)(\omega) \subseteq s_{P^t}(t)(\omega)$ and
$S_{P^s}(s)(\omega) \subseteq S_{P^t}(t)(\omega)$. -/
theorem BirthGrowthModel.riemannAumannSum_le_of_prefix_range (M : BirthGrowthModel E Ω t₀ T)
    {s t : ℝ} (hs : s ∈ Icc t₀ T) (ht : t ∈ Icc t₀ T) (hst : s < t)
    {partS : TimePartition t₀ s} {partT : TimePartition t₀ t}
    (hprefix : Set.range partS.pts = Set.range partT.pts ∩ Icc t₀ s) (ω : Ω) :
    M.lowerRiemannAumannSum hs partS ω ≤ M.lowerRiemannAumannSum ht partT ω ∧
      M.upperRiemannAumannSum hs partS ω ≤ M.upperRiemannAumannSum ht partT ω := by
  have hpts := TimePartition.prefix_pts_eq hprefix
  have hG_head : (M.growthIntegral hs.1 ω : Set E) ⊆ (M.growthIntegral ht.1 ω : Set E) :=
    M.growthIntegral_le_of_subinterval ω le_rfl hs.1 hst.le
  constructor
  · intro x hx
    rcases hx with hx0 | hxU
    · exact Or.inl (closedAddSet_mono Subset.rfl hG_head hx0)
    · refine Or.inr ?_
      rw [Set.mem_iUnion] at hxU ⊢
      obtain ⟨i, hi⟩ := hxU
      obtain ⟨hk_prev, heq_prev⟩ := hpts i.castSucc
      obtain ⟨hk_succ, heq_succ⟩ := hpts i.succ
      let i' : Fin partT.n := ⟨i.1, Nat.lt_of_succ_lt_succ hk_succ⟩
      have hprev : partT.pts i'.castSucc = partS.pts i.castSucc := heq_prev
      have hsucc : partT.pts i'.succ = partS.pts i.succ := heq_succ
      have hΔeq : (M.nucleationIncrement ht ω partT i' : Set E) =
          (M.nucleationIncrement hs ω partS i : Set E) := by
        simp only [coe_nucleationIncrement, hprev, hsucc]
      have hG_sub : (M.growthIntegral (partS.mem_Icc i.succ).2 ω : Set E) ⊆
          (M.growthIntegral (partT.mem_Icc i'.succ).2 ω : Set E) := by
        have hG' : (M.growthIntegral (partS.mem_Icc i.succ).2 ω : Set E) ⊆
            (M.growthIntegral ((partS.mem_Icc i.succ).2.trans hst.le) ω : Set E) :=
          M.growthIntegral_le_of_subinterval ω le_rfl (partS.mem_Icc i.succ).2 hst.le
        simpa only [coe_growthIntegral, hsucc] using hG'
      exact ⟨i', by rw [hΔeq]; exact closedAddSet_mono Subset.rfl hG_sub hi⟩
  · intro x hx
    rcases hx with hx0 | hxU
    · exact Or.inl (closedAddSet_mono Subset.rfl hG_head hx0)
    · refine Or.inr ?_
      rw [Set.mem_iUnion] at hxU ⊢
      obtain ⟨i, hi⟩ := hxU
      obtain ⟨hk_prev, heq_prev⟩ := hpts i.castSucc
      obtain ⟨hk_succ, heq_succ⟩ := hpts i.succ
      let i' : Fin partT.n := ⟨i.1, Nat.lt_of_succ_lt_succ hk_succ⟩
      have hprev : partT.pts i'.castSucc = partS.pts i.castSucc := heq_prev
      have hsucc : partT.pts i'.succ = partS.pts i.succ := heq_succ
      have hΔeq : (M.nucleationIncrement ht ω partT i' : Set E) =
          (M.nucleationIncrement hs ω partS i : Set E) := by
        simp only [coe_nucleationIncrement, hprev, hsucc]
      have hG_sub : (M.growthIntegral (partS.mem_Icc i.castSucc).2 ω : Set E) ⊆
          (M.growthIntegral (partT.mem_Icc i'.castSucc).2 ω : Set E) := by
        have hG' : (M.growthIntegral (partS.mem_Icc i.castSucc).2 ω : Set E) ⊆
            (M.growthIntegral ((partS.mem_Icc i.castSucc).2.trans hst.le) ω : Set E) :=
          M.growthIntegral_le_of_subinterval ω le_rfl (partS.mem_Icc i.castSucc).2 hst.le
        simpa only [coe_growthIntegral, hprev] using hG'
      exact ⟨i', by rw [hΔeq]; exact closedAddSet_mono Subset.rfl hG_sub hi⟩

/-- **Theorem 4.9 (part 1 — pathwise monotonicity)**: The geometric random process $\Theta$ is
non-decreasing with respect to set inclusion: $\Theta_s(\omega) \subseteq \Theta_t(\omega)$ for all
$t_0 \le s \le t \le T$ and all $\omega \in \Omega$. -/
theorem BirthGrowthModel.geometricProcess_mono (M : BirthGrowthModel E Ω t₀ T)
    (ω : Ω) {s t : Icc t₀ T} (hst : s ≤ t) :
    M.geometricProcess ω s ≤ M.geometricProcess ω t := by
  rcases eq_or_lt_of_le hst with rfl | hlt
  · exact le_rfl
  · have hlt' : (s : ℝ) < (t : ℝ) := Subtype.mk_lt_mk.mp hlt
    intro x hx
    refine Set.mem_iInter.mpr fun partT ↦ ?_
    obtain ⟨partT', partS, href, hprefix⟩ := partT.exists_prefix_subPartition_of_lt s.2.1 hlt'
    have hx_s : x ∈ (M.upperRiemannAumannSum s.2 partS ω : Set E) := Set.mem_iInter.mp hx partS
    have hx_t' : x ∈ (M.upperRiemannAumannSum t.2 partT' ω : Set E) :=
      (M.riemannAumannSum_le_of_prefix_range s.2 t.2 hlt' hprefix ω).2 hx_s
    exact M.upperRiemannAumannSum_anti_of_isRefinement t.2 href ω hx_t'

/-- **Theorem 4.9 (part 1 — almost-sure monotonicity)**:
$\mathbb{P}(\Theta_s \subseteq \Theta_t,\ \forall t_0 \le s < t \le T) = 1$. -/
theorem BirthGrowthModel.geometricProcess_mono_ae (M : BirthGrowthModel E Ω t₀ T) :
    ∀ᵐ ω ∂M.P, ∀ {s t : Icc t₀ T}, s ≤ t → M.geometricProcess ω s ≤ M.geometricProcess ω t :=
  Eventually.of_forall fun ω _ _ hst ↦ M.geometricProcess_mono ω hst

/-- **Theorem 4.9 (part 2 — adaptedness)**: The geometric random process
$\Theta = \{\Theta_t : t \in [t_0, T]\}$ is adapted to the filtration
$\{\mathcal{F}_t\}_{t \in [t_0, T]}$. -/
theorem BirthGrowthModel.isAdaptedSetProcess_geometricProcess
    (M : BirthGrowthModel E Ω t₀ T) :
    IsAdaptedSetProcess M.ℱ M.geometricProcess := by
  intro t
  have : SeparableSpace E := M.separableSpace_E
  let _ : MeasurableSpace Ω := M.ℱ t
  rcases eq_or_lt_of_le t.2.1 with ht0 | htgt
  · have heq : (fun ω ↦ M.geometricProcess ω t) =
        fun ω ↦ M.B ω ⟨t₀, left_mem_Icc.mpr M.t₀_le_T⟩ := by
      ext ω
      have htsub : t = ⟨t₀, left_mem_Icc.mpr M.t₀_le_T⟩ := Subtype.ext ht0.symm
      rw [htsub, M.geometricProcess_initial ω]
    rw [heq]
    intro U hU
    exact M.ℱ.mono (Subtype.mk_le_mk.mpr t.2.1) _
      (M.B_adapted ⟨t₀, left_mem_Icc.mpr M.t₀_le_T⟩ U hU)
  · let partSeq : ℕ → TimePartition t₀ (t : ℝ) := fun j ↦ TimePartition.uniform htgt j
    refine IsWeaklyMeasurable.of_tendsto_hausdorffEDist
      (Xₙ := fun j ω ↦ M.upperRiemannAumannSum t.2 (partSeq j) ω)
      (fun j ↦ M.isWeaklyMeasurable_upperRiemannAumannSum_adapted t.2 (partSeq j))
      (fun ω ↦ (M.tendsto_hausdorffEDist_geometricProcess t partSeq
        (TimePartition.tendsto_mesh_uniform htgt) ω).2)

/-- Ambient $\mathcal{F}$-weak measurability of $\Theta_t$ for every $t \in [t_0, T]$. -/
theorem BirthGrowthModel.isWeaklyMeasurable_geometricProcess
    (M : BirthGrowthModel E Ω t₀ T) (t : Icc t₀ T) :
    @IsWeaklyMeasurable Ω E M.mΩ _ (fun ω ↦ M.geometricProcess ω t) := fun U hU ↦
  M.ℱ.le t _ (M.isAdaptedSetProcess_geometricProcess t U hU)

end MonotonicityAndAdaptedness

end Papers.arxiv_0805_3912
