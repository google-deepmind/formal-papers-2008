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

public import Papers.arxiv_0805_3912.GeometricProcess

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Partition Concatenation and Tail Nucleation-Growth Sums

Formalizes the partition concatenation algebra, tail Riemann-Aumann nucleation-growth sums,
mesh-controlled Hausdorff error bounds, and partition decomposition identity underlying Section 5
(`\label{sec:discrete_time_case}`) of Aletti, Bongiorno, and Capasso (`arXiv:0805.3912v1`):

- `TimePartition.concat`, `TimePartition.concat_n`, `TimePartition.concat_pts_left`,
  `TimePartition.concat_pts_right`, and `TimePartition.mesh_concat_le`.
- `BirthGrowthModel.lowerTailRiemannAumannSum`, `BirthGrowthModel.upperTailRiemannAumannSum`,
  `BirthGrowthModel.lowerTailRiemannAumannSum_le_upper`,
  `BirthGrowthModel.tailRiemannAumannSum_mono_of_isRefinement`, and
  `BirthGrowthModel.hausdorffEDist_lowerTail_upperTail_le`.
- `BirthGrowthModel.lowerRiemannAumannSum_concat`: exact partition decomposition
  $s_{P^s \cup P^{\mathrm{tail}}}(t) = (s_{P^s}(s) \oplus \int_s^t G(\tau)\,d\tau) \cup
  N_{P^{\mathrm{tail}}}^{\mathrm{lower}}(s, t)$.

## Source correspondence

- Source paper: `main.tex` (`arXiv:0805.3912v1`), Section 5
  (`\label{sec:discrete_time_case}`).
-/

@[expose] public section

namespace Papers.arxiv_0805_3912

open Filter MeasureTheory Metric Set Topology TopologicalSpace
open scoped ENNReal Pointwise

/-! ### Algebraic properties of `closedAddSet` -/

section ClosedAddSetAlgebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
private lemma closedAddSet_mono' {A₁ A₂ B₁ B₂ : Set E} (hA : A₁ ⊆ A₂) (hB : B₁ ⊆ B₂) :
    closedAddSet A₁ B₁ ⊆ closedAddSet A₂ B₂ :=
  closure_mono (Set.add_subset_add hA hB)

omit [NormedSpace ℝ E] in
/-- Closed Minkowski sum absorbs closure on the left: `(closure A) ⊕̄ B = A ⊕̄ B`. -/
theorem closedAddSet_closure_left (A B : Set E) :
    closedAddSet (closure A) B = closedAddSet A B := by
  refine Subset.antisymm ?_ (closedAddSet_mono' subset_closure Subset.rfl)
  have hsub : closure A + B ⊆ closure (A + B) := by
    rintro _ ⟨x, hx, y, hy, rfl⟩
    exact map_mem_closure₂ continuous_add hx (subset_closure hy) fun _ ha _ hb ↦
      Set.add_mem_add ha hb
  exact isClosed_closure.closure_subset_iff.mpr hsub

omit [NormedSpace ℝ E] in
private lemma closedAddSet_closure_right (A B : Set E) :
    closedAddSet A (closure B) = closedAddSet A B := by
  refine Subset.antisymm ?_ (closedAddSet_mono' Subset.rfl subset_closure)
  have hsub : A + closure B ⊆ closure (A + B) := by
    rintro _ ⟨x, hx, y, hy, rfl⟩
    exact map_mem_closure₂ continuous_add (subset_closure hx) hy fun _ ha _ hb ↦
      Set.add_mem_add ha hb
  exact isClosed_closure.closure_subset_iff.mpr hsub

omit [NormedSpace ℝ E] in
private lemma closedAddSet_assoc' (A B C : Set E) :
    closedAddSet (closedAddSet A B) C = closedAddSet A (closedAddSet B C) := by
  simp only [closedAddSet_def]
  change closedAddSet (closure (A + B)) C = closedAddSet A (closure (B + C))
  rw [closedAddSet_closure_left, closedAddSet_closure_right, closedAddSet_def,
    closedAddSet_def]
  congr 1
  ext x
  simp only [Set.mem_add]
  constructor
  · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, c, hc, rfl⟩
    exact ⟨a, ha, b + c, ⟨b, hb, c, hc, rfl⟩, (add_assoc a b c).symm⟩
  · rintro ⟨a, ha, _, ⟨b, hb, c, hc, rfl⟩, rfl⟩
    exact ⟨a + b, ⟨a, ha, b, hb, rfl⟩, c, hc, add_assoc a b c⟩

omit [NormedSpace ℝ E] in
private lemma closedAddSet_union_left' (A B C : Set E) :
    closedAddSet (A ∪ B) C = closedAddSet A C ∪ closedAddSet B C := by
  simp only [closedAddSet_def, Set.union_add, closure_union]

omit [NormedSpace ℝ E] in
/-- Closed Minkowski sum distributes over arbitrary unions on the left up to closure. -/
theorem closedAddSet_iUnion_left {ι : Sort*} (F : ι → Set E) (B : Set E) :
    closedAddSet (⋃ i, F i) B = closure (⋃ i, closedAddSet (F i) B) := by
  refine Subset.antisymm ?_ ?_
  · refine closure_mono ?_
    rw [Set.iUnion_add]
    exact Set.iUnion_mono fun i ↦ subset_closure
  · refine isClosed_closure.closure_subset_iff.mpr ?_
    refine Set.iUnion_subset fun i ↦ ?_
    exact closedAddSet_mono' (Set.subset_iUnion F i) Subset.rfl

private lemma growthIntegral_congr_left [CompleteSpace E]
    {Ω : Type*} {t₀ T : ℝ} (M : BirthGrowthModel E Ω t₀ T) (ω : Ω) {a₁ a₂ b : ℝ}
    (ha : a₁ = a₂) (h₁ : a₁ ≤ b) (h₂ : a₂ ≤ b) :
    M.growthIntegral h₁ ω = M.growthIntegral h₂ ω := by
  subst ha; rfl

private lemma tailTerm_congr [CompleteSpace E]
    {Ω : Type*} {t₀ T : ℝ} (M : BirthGrowthModel E Ω t₀ T) (ω : Ω)
    {a₁ a₂ b₁ b₂ c : ℝ} (ha : a₁ = a₂) (hb : b₁ = b₂)
    (ha₁ : a₁ ∈ Icc t₀ T) (hb₁ : b₁ ∈ Icc t₀ T) (hbc₁ : b₁ ≤ c)
    (ha₂ : a₂ ∈ Icc t₀ T) (hb₂ : b₂ ∈ Icc t₀ T) (hbc₂ : b₂ ≤ c) :
    closedAddSet ((M.B ω ⟨b₁, hb₁⟩ : Set E) \ interior (M.B ω ⟨a₁, ha₁⟩ : Set E))
      (M.growthIntegral hbc₁ ω : Set E) =
    closedAddSet ((M.B ω ⟨b₂, hb₂⟩ : Set E) \ interior (M.B ω ⟨a₂, ha₂⟩ : Set E))
      (M.growthIntegral hbc₂ ω : Set E) := by
  subst ha; subst hb; rfl

private lemma tailTerm_subset_of_eq [CompleteSpace E]
    {Ω : Type*} {t₀ T : ℝ} (M : BirthGrowthModel E Ω t₀ T) (ω : Ω)
    {a₁ a₂ b₁ b₂ c : ℝ} (ha : a₁ = a₂) (hb : b₁ = b₂)
    {ha₁ : a₁ ∈ Icc t₀ T} {hb₁ : b₁ ∈ Icc t₀ T} {hbc₁ : b₁ ≤ c}
    {ha₂ : a₂ ∈ Icc t₀ T} {hb₂ : b₂ ∈ Icc t₀ T} {hbc₂ : b₂ ≤ c} :
    closedAddSet ((M.B ω ⟨b₁, hb₁⟩ : Set E) \ interior (M.B ω ⟨a₁, ha₁⟩ : Set E))
      (M.growthIntegral hbc₁ ω : Set E) ⊆
    closedAddSet ((M.B ω ⟨b₂, hb₂⟩ : Set E) \ interior (M.B ω ⟨a₂, ha₂⟩ : Set E))
      (M.growthIntegral hbc₂ ω : Set E) := by
  subst ha; subst hb; exact Subset.rfl

private lemma upperTailTerm_subset_of_eq [CompleteSpace E]
    {Ω : Type*} {t₀ T : ℝ} (M : BirthGrowthModel E Ω t₀ T) (ω : Ω)
    {a₁ a₂ b₁ b₂ c : ℝ} (ha : a₁ = a₂) (hb : b₁ = b₂)
    {ha₁ : a₁ ∈ Icc t₀ T} {hb₁ : b₁ ∈ Icc t₀ T} {hac₁ : a₁ ≤ c}
    {ha₂ : a₂ ∈ Icc t₀ T} {hb₂ : b₂ ∈ Icc t₀ T} {hac₂ : a₂ ≤ c} :
    closedAddSet ((M.B ω ⟨b₁, hb₁⟩ : Set E) \ interior (M.B ω ⟨a₁, ha₁⟩ : Set E))
      (M.growthIntegral hac₁ ω : Set E) ⊆
    closedAddSet ((M.B ω ⟨b₂, hb₂⟩ : Set E) \ interior (M.B ω ⟨a₂, ha₂⟩ : Set E))
      (M.growthIntegral hac₂ ω : Set E) := by
  subst ha; subst hb; exact Subset.rfl

private lemma tailTerm_mem_of_eq [CompleteSpace E]
    {Ω : Type*} {t₀ T : ℝ} (M : BirthGrowthModel E Ω t₀ T) (ω : Ω)
    {ta₁ tb₁ ta₂ tb₂ : Icc t₀ T} {c : ℝ} {hbc₁ : tb₁.1 ≤ c} {hbc₂ : tb₂.1 ≤ c} {x : E}
    (hx : x ∈ closedAddSet ((M.B ω tb₁ : Set E) \ interior (M.B ω ta₁ : Set E))
      (M.growthIntegral hbc₁ ω : Set E))
    (ha : ta₁.1 = ta₂.1) (hb : tb₁.1 = tb₂.1) :
    x ∈ closedAddSet ((M.B ω tb₂ : Set E) \ interior (M.B ω ta₂ : Set E))
      (M.growthIntegral hbc₂ ω : Set E) := by
  have hta : ta₁ = ta₂ := Subtype.ext ha
  have htb : tb₁ = tb₂ := Subtype.ext hb
  subst hta; subst htb; exact hx

end ClosedAddSetAlgebra

/-! ### Partition concatenation and tail nucleation-growth sums -/

section PartitionConcatAndTail

/-- Concatenation $P^s \cup P^{\mathrm{tail}}$ of a partition `partS` of $[t_0, s]$ and a
partition `partTail` of $[s, t]$ into a partition of $[t_0, t]$. -/
def TimePartition.concat {t₀ s t : ℝ} (partS : TimePartition t₀ s)
    (partTail : TimePartition s t) : TimePartition t₀ t where
  n := partS.n + partTail.n
  pts j :=
    if hj : j.1 ≤ partS.n then partS.pts ⟨j.1, Nat.lt_succ_of_le hj⟩
    else partTail.pts ⟨j.1 - partS.n, by omega⟩
  strictMono := by
    intro i j hij
    dsimp only
    split_ifs with hi hj hj
    · exact partS.strictMono (Fin.mk_lt_mk.mpr hij)
    · have hi_le_s : partS.pts ⟨i.1, Nat.lt_succ_of_le hi⟩ ≤ s := (partS.mem_Icc _).2
      have h0 : s = partTail.pts ⟨0, Nat.zero_lt_succ _⟩ := partTail.start_eq.symm
      have hs_lt_j : s < partTail.pts ⟨j.1 - partS.n, by omega⟩ := by
        calc s = partTail.pts ⟨0, Nat.zero_lt_succ _⟩ := h0
          _ < partTail.pts ⟨j.1 - partS.n, by omega⟩ :=
              partTail.strictMono (Fin.mk_lt_mk.mpr (by omega))
      exact hi_le_s.trans_lt hs_lt_j
    · omega
    · exact partTail.strictMono (Fin.mk_lt_mk.mpr (by omega))
  start_eq := by
    simp [partS.start_eq]
  end_eq := by
    split_ifs with h0
    · simp only [Fin.val_last] at h0
      have hn0 : partTail.n = 0 := by omega
      have hlast0 : Fin.last partTail.n = 0 := Fin.ext (by simp [hn0])
      have hst : s = t :=
        partTail.start_eq.symm.trans ((congrArg partTail.pts hlast0.symm).trans partTail.end_eq)
      have hlastS : (⟨(Fin.last (partS.n + partTail.n)).1, Nat.lt_succ_of_le h0⟩ :
          Fin (partS.n + 1)) = Fin.last partS.n := by
        ext; simp [hn0]
      rw [hlastS]
      exact partS.end_eq.trans hst
    · have hlast : (⟨(Fin.last (partS.n + partTail.n)).1 - partS.n, by omega⟩ :
          Fin (partTail.n + 1)) = Fin.last partTail.n := by
        ext; simp
      rw [hlast, partTail.end_eq]

@[simp]
theorem TimePartition.concat_n {t₀ s t : ℝ} (partS : TimePartition t₀ s)
    (partTail : TimePartition s t) :
    (partS.concat partTail).n = partS.n + partTail.n := rfl

theorem TimePartition.concat_pts_left {t₀ s t : ℝ} (partS : TimePartition t₀ s)
    (partTail : TimePartition s t) (j : Fin (partS.n + 1)) :
    (partS.concat partTail).pts ⟨j.1, by simp; omega⟩ =
      partS.pts j := by
  dsimp [TimePartition.concat]
  rw [dite_eq_left (Nat.le_of_lt_succ j.2)]

theorem TimePartition.concat_pts_right {t₀ s t : ℝ} (partS : TimePartition t₀ s)
    (partTail : TimePartition s t) (j : Fin (partTail.n + 1)) :
    (partS.concat partTail).pts ⟨partS.n + j.1, by simp; omega⟩ =
      partTail.pts j := by
  dsimp [TimePartition.concat]
  by_cases hj0 : j.1 = 0
  · rw [dite_eq_left (by omega)]
    have hidx : (⟨partS.n + j.1, Nat.lt_succ_of_le (by omega)⟩ : Fin (partS.n + 1)) =
        Fin.last partS.n := by
      ext; simp [hj0]
    have hj_eq : j = 0 := Fin.ext hj0
    rw [hidx, hj_eq]
    exact partS.end_eq.trans partTail.start_eq.symm
  · rw [dite_eq_right (by omega)]
    have hidx : (⟨partS.n + j.1 - partS.n, by omega⟩ : Fin (partTail.n + 1)) = j := by
      ext; simp
    rw [hidx]

theorem TimePartition.mesh_concat_le {t₀ s t : ℝ} (partS : TimePartition t₀ s)
    (partTail : TimePartition s t) :
    (partS.concat partTail).mesh ≤ max partS.mesh partTail.mesh := by
  by_cases hn : 0 < (partS.concat partTail).n
  · rw [TimePartition.mesh_def, dite_eq_left hn]
    refine Finset.sup'_le _ _ fun i _ ↦ ?_
    by_cases hi : i.1 < partS.n
    · have hprev : (partS.concat partTail).pts i.castSucc =
          partS.pts ⟨i.1, by omega⟩ := partS.concat_pts_left partTail ⟨i.1, by omega⟩
      have hsucc : (partS.concat partTail).pts i.succ =
          partS.pts ⟨i.1 + 1, by omega⟩ := partS.concat_pts_left partTail ⟨i.1 + 1, by omega⟩
      rw [hprev, hsucc]
      exact (partS.step_le_mesh ⟨i.1, hi⟩).trans (le_max_left _ _)
    · have hn_concat : (partS.concat partTail).n = partS.n + partTail.n := rfl
      have hi_lt := i.2
      let k : Fin partTail.n := ⟨i.1 - partS.n, by omega⟩
      have hk_lt := k.2
      have hprev : (partS.concat partTail).pts i.castSucc = partTail.pts k.castSucc := by
        have hidx : i.castSucc = ⟨partS.n + k.castSucc.1, by
            simp only [Fin.val_castSucc, k]; omega⟩ := by
          ext; simp only [Fin.val_castSucc, k]; omega
        rw [hidx]
        exact partS.concat_pts_right partTail k.castSucc
      have hsucc : (partS.concat partTail).pts i.succ = partTail.pts k.succ := by
        have hidx : i.succ = ⟨partS.n + k.succ.1, by
            simp only [Fin.val_succ, k]; omega⟩ := by
          ext; simp only [Fin.val_succ, k]; omega
        rw [hidx]
        exact partS.concat_pts_right partTail k.succ
      rw [hprev, hsucc]
      exact (partTail.step_le_mesh k).trans (le_max_right _ _)
  · rw [TimePartition.mesh_def, dite_eq_right hn]
    exact le_max_of_le_left (TimePartition.mesh_nonneg partS)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {Ω : Type*} {t₀ T : ℝ}

/-- Lower tail nucleation-growth sum $\overline{\bigcup_{i=1}^m (\Delta B_{\tau_i} \oplus
\int_{\tau_i}^t G(\tau)\,d\tau)}$ on $[s, t]$ along a partition `partTail` of $[s, t]$. -/
noncomputable def BirthGrowthModel.lowerTailRiemannAumannSum
    (M : BirthGrowthModel E Ω t₀ T) {s t : ℝ} (hs : s ∈ Icc t₀ T) (ht : t ∈ Icc t₀ T)
    (partTail : TimePartition s t) (ω : Ω) : Closeds E :=
  ⟨closure (⋃ i : Fin partTail.n,
    closedAddSet
      ((M.B ω ⟨partTail.pts i.succ, (partTail.mem_Icc i.succ).1.trans' hs.1,
         (partTail.mem_Icc i.succ).2.trans ht.2⟩ : Set E) \
       interior (M.B ω ⟨partTail.pts i.castSucc, (partTail.mem_Icc i.castSucc).1.trans' hs.1,
         (partTail.mem_Icc i.castSucc).2.trans ht.2⟩ : Set E))
      (M.growthIntegral ((partTail.mem_Icc i.succ).2) ω : Set E)),
    isClosed_closure⟩

/-- Upper tail nucleation-growth sum $\overline{\bigcup_{i=1}^m (\Delta B_{\tau_i} \oplus
\int_{\tau_{i-1}}^t G(\tau)\,d\tau)}$ on $[s, t]$ along a partition `partTail` of $[s, t]$. -/
noncomputable def BirthGrowthModel.upperTailRiemannAumannSum
    (M : BirthGrowthModel E Ω t₀ T) {s t : ℝ} (hs : s ∈ Icc t₀ T) (ht : t ∈ Icc t₀ T)
    (partTail : TimePartition s t) (ω : Ω) : Closeds E :=
  ⟨closure (⋃ i : Fin partTail.n,
    closedAddSet
      ((M.B ω ⟨partTail.pts i.succ, (partTail.mem_Icc i.succ).1.trans' hs.1,
         (partTail.mem_Icc i.succ).2.trans ht.2⟩ : Set E) \
       interior (M.B ω ⟨partTail.pts i.castSucc, (partTail.mem_Icc i.castSucc).1.trans' hs.1,
         (partTail.mem_Icc i.castSucc).2.trans ht.2⟩ : Set E))
      (M.growthIntegral ((partTail.mem_Icc i.castSucc).2) ω : Set E)),
    isClosed_closure⟩

theorem BirthGrowthModel.lowerTailRiemannAumannSum_le_upper
    (M : BirthGrowthModel E Ω t₀ T) {s t : ℝ} (hs : s ∈ Icc t₀ T) (ht : t ∈ Icc t₀ T)
    (partTail : TimePartition s t) (ω : Ω) :
    M.lowerTailRiemannAumannSum hs ht partTail ω ≤
      M.upperTailRiemannAumannSum hs ht partTail ω := by
  refine closure_mono (Set.iUnion_mono fun i ↦ closedAddSet_mono' Subset.rfl ?_)
  exact M.growthIntegral_le_of_subinterval ω
    (partTail.strictMono (Fin.castSucc_lt_succ (i := i))).le
    ((partTail.mem_Icc i.succ).2) le_rfl

private lemma BirthGrowthModel.lowerTailRiemannAumannSum_insertPoint
    (M : BirthGrowthModel E Ω t₀ T) {s t : ℝ} (hs : s ∈ Icc t₀ T) (ht : t ∈ Icc t₀ T)
    (part : TimePartition s t) {tbar : ℝ} (htbar_mem : tbar ∈ Icc s t)
    (htbar_notMem : tbar ∉ Set.range part.pts) (ω : Ω) :
    M.lowerTailRiemannAumannSum hs ht part ω ≤
      M.lowerTailRiemannAumannSum hs ht (part.insertPoint htbar_mem htbar_notMem).2.1 ω := by
  rcases part.insertPoint htbar_mem htbar_notMem with
    ⟨k, part', hn, hk_lt, hk_gt, -, hpts_le, hpts_mid, hpts_gt⟩
  dsimp only
  let tk : Icc t₀ T := ⟨part.pts k.castSucc, (part.mem_Icc k.castSucc).1.trans' hs.1,
    (part.mem_Icc k.castSucc).2.trans ht.2⟩
  let tk1 : Icc t₀ T := ⟨part.pts k.succ, (part.mem_Icc k.succ).1.trans' hs.1,
    (part.mem_Icc k.succ).2.trans ht.2⟩
  let tbar_sub : Icc t₀ T := ⟨tbar, htbar_mem.1.trans' hs.1, htbar_mem.2.trans ht.2⟩
  have hΔ_left : (M.B ω tk1 : Set E) \ interior (M.B ω tk : Set E) ⊆
      ((M.B ω tbar_sub : Set E) \ interior (M.B ω tk : Set E)) ∪
        ((M.B ω tk1 : Set E) \ interior (M.B ω tbar_sub : Set E)) := by
    intro x hx
    by_cases hx_int : x ∈ interior (M.B ω tbar_sub : Set E)
    · exact Or.inl ⟨interior_subset hx_int, hx.2⟩
    · exact Or.inr ⟨hx.1, hx_int⟩
  have hG_tbar : (M.growthIntegral ((part.mem_Icc k.succ).2) ω : Set E) ⊆
      (M.growthIntegral htbar_mem.2 ω : Set E) :=
    M.growthIntegral_le_of_subinterval ω hk_gt.le ((part.mem_Icc k.succ).2) le_rfl
  refine closure_mono (Set.iUnion_subset fun i ↦ ?_)
  by_cases hik : i.1 < k.1
  · let i' : Fin part'.n := ⟨i.1, Nat.lt_of_lt_of_eq (Nat.lt_succ_of_lt i.2) hn.symm⟩
    have heq_prev : part'.pts i'.castSucc = part.pts i.castSucc :=
      hpts_le i.castSucc (Nat.le_of_lt hik)
    have heq_succ : part'.pts i'.succ = part.pts i.succ := hpts_le i.succ hik
    refine Subset.trans ?_ (Set.subset_iUnion _ i')
    exact tailTerm_subset_of_eq M ω heq_prev.symm heq_succ.symm
  · by_cases hik_eq : i = k
    · cases hik_eq
      let i₁ : Fin part'.n := ⟨k.1, Nat.lt_of_lt_of_eq (Nat.lt_succ_of_lt k.2) hn.symm⟩
      let i₂ : Fin part'.n := ⟨k.1 + 1, Nat.lt_of_lt_of_eq (Nat.succ_lt_succ k.2) hn.symm⟩
      have h1_prev : part'.pts i₁.castSucc = part.pts k.castSucc := hpts_le k.castSucc le_rfl
      have h1_succ : part'.pts i₁.succ = tbar := hpts_mid
      have h2_prev : part'.pts i₂.castSucc = tbar := hpts_mid
      have h2_succ : part'.pts i₂.succ = part.pts k.succ :=
        hpts_gt k.succ (Nat.lt_succ_self k.1)
      intro x hx
      have hsub1 : closedAddSet
          ((M.B ω tk1 : Set E) \ interior (M.B ω tk : Set E))
          (M.growthIntegral ((part.mem_Icc k.succ).2) ω : Set E) ⊆
          closedAddSet ((M.B ω tbar_sub : Set E) \ interior (M.B ω tk : Set E))
            (M.growthIntegral htbar_mem.2 ω : Set E) ∪
          closedAddSet ((M.B ω tk1 : Set E) \ interior (M.B ω tbar_sub : Set E))
            (M.growthIntegral ((part.mem_Icc k.succ).2) ω : Set E) := by
        calc closedAddSet ((M.B ω tk1 : Set E) \ interior (M.B ω tk : Set E))
                (M.growthIntegral ((part.mem_Icc k.succ).2) ω : Set E)
            ⊆ closedAddSet (((M.B ω tbar_sub : Set E) \ interior (M.B ω tk : Set E)) ∪
                ((M.B ω tk1 : Set E) \ interior (M.B ω tbar_sub : Set E)))
                (M.growthIntegral ((part.mem_Icc k.succ).2) ω : Set E) :=
              closedAddSet_mono' hΔ_left Subset.rfl
          _ = closedAddSet ((M.B ω tbar_sub : Set E) \ interior (M.B ω tk : Set E))
                (M.growthIntegral ((part.mem_Icc k.succ).2) ω : Set E) ∪
              closedAddSet ((M.B ω tk1 : Set E) \ interior (M.B ω tbar_sub : Set E))
                (M.growthIntegral ((part.mem_Icc k.succ).2) ω : Set E) :=
              closedAddSet_union_left' _ _ _
          _ ⊆ closedAddSet ((M.B ω tbar_sub : Set E) \ interior (M.B ω tk : Set E))
                (M.growthIntegral htbar_mem.2 ω : Set E) ∪
              closedAddSet ((M.B ω tk1 : Set E) \ interior (M.B ω tbar_sub : Set E))
                (M.growthIntegral ((part.mem_Icc k.succ).2) ω : Set E) :=
              Set.union_subset_union_left _ (closedAddSet_mono' Subset.rfl hG_tbar)
      rcases hsub1 hx with h1 | h2
      · refine Set.mem_iUnion.mpr ⟨i₁, ?_⟩
        exact (tailTerm_subset_of_eq M ω h1_prev.symm h1_succ.symm) h1
      · refine Set.mem_iUnion.mpr ⟨i₂, ?_⟩
        exact (tailTerm_subset_of_eq M ω h2_prev.symm h2_succ.symm) h2
    · have hik_gt : k.1 < i.1 := by
        have hne : i.1 ≠ k.1 := fun h ↦ hik_eq (Fin.ext h)
        omega
      let i' : Fin part'.n := ⟨i.1 + 1, Nat.lt_of_lt_of_eq (Nat.succ_lt_succ i.2) hn.symm⟩
      have heq_prev : part'.pts i'.castSucc = part.pts i.castSucc := hpts_gt i.castSucc hik_gt
      have heq_succ : part'.pts i'.succ = part.pts i.succ :=
        hpts_gt i.succ (Nat.lt_succ_of_lt hik_gt)
      refine Subset.trans ?_ (Set.subset_iUnion _ i')
      exact tailTerm_subset_of_eq M ω heq_prev.symm heq_succ.symm

private lemma BirthGrowthModel.upperTailRiemannAumannSum_insertPoint
    (M : BirthGrowthModel E Ω t₀ T) {s t : ℝ} (hs : s ∈ Icc t₀ T) (ht : t ∈ Icc t₀ T)
    (part : TimePartition s t) {tbar : ℝ} (htbar_mem : tbar ∈ Icc s t)
    (htbar_notMem : tbar ∉ Set.range part.pts) (ω : Ω) :
    M.upperTailRiemannAumannSum hs ht (part.insertPoint htbar_mem htbar_notMem).2.1 ω ≤
      M.upperTailRiemannAumannSum hs ht part ω := by
  rcases part.insertPoint htbar_mem htbar_notMem with
    ⟨k, part', hn, hk_lt, hk_gt, -, hpts_le, hpts_mid, hpts_gt⟩
  dsimp only
  let tk : Icc t₀ T := ⟨part.pts k.castSucc, (part.mem_Icc k.castSucc).1.trans' hs.1,
    (part.mem_Icc k.castSucc).2.trans ht.2⟩
  let tk1 : Icc t₀ T := ⟨part.pts k.succ, (part.mem_Icc k.succ).1.trans' hs.1,
    (part.mem_Icc k.succ).2.trans ht.2⟩
  let tbar_sub : Icc t₀ T := ⟨tbar, htbar_mem.1.trans' hs.1, htbar_mem.2.trans ht.2⟩
  have hΔ_right : ((M.B ω tbar_sub : Set E) \ interior (M.B ω tk : Set E)) ∪
      ((M.B ω tk1 : Set E) \ interior (M.B ω tbar_sub : Set E)) ⊆
      (M.B ω tk1 : Set E) \ interior (M.B ω tk : Set E) := by
    rintro x (hx | hx)
    · exact ⟨M.B_mono ω (Subtype.mk_le_mk.mpr hk_gt.le) hx.1, hx.2⟩
    · refine ⟨hx.1, fun hx_int ↦ hx.2 ?_⟩
      exact interior_mono (M.B_mono ω (Subtype.mk_le_mk.mpr hk_lt.le)) hx_int
  have hG_tk : (M.growthIntegral htbar_mem.2 ω : Set E) ⊆
      (M.growthIntegral ((part.mem_Icc k.castSucc).2) ω : Set E) :=
    M.growthIntegral_le_of_subinterval ω hk_lt.le htbar_mem.2 le_rfl
  refine closure_mono (Set.iUnion_subset fun i' ↦ ?_)
  have hi'_n : i'.1 < part.n + 1 := Nat.lt_of_lt_of_eq (i'.2 : i'.1 < part'.n) hn
  by_cases hik : i'.1 < k.1
  · let i : Fin part.n := ⟨i'.1, Nat.lt_trans hik k.2⟩
    have heq_prev : part'.pts i'.castSucc = part.pts i.castSucc := by
      have hidx : i'.castSucc =
          ⟨(i.castSucc : Fin (part.n + 1)).1, by
            have := i.2; simp only [Fin.val_castSucc]; omega⟩ := by
        ext; simp [i]
      rw [hidx]; exact hpts_le i.castSucc (Nat.le_of_lt hik)
    have heq_succ : part'.pts i'.succ = part.pts i.succ := by
      have hidx : i'.succ =
          ⟨(i.succ : Fin (part.n + 1)).1, by
            have := i.2; simp only [Fin.val_succ]; omega⟩ := by
        ext; simp [i]
      rw [hidx]; exact hpts_le i.succ hik
    refine Subset.trans ?_ (Set.subset_iUnion _ i)
    exact upperTailTerm_subset_of_eq M ω heq_prev heq_succ
  · by_cases hik_eq : i'.1 = k.1
    · have h1_prev : part'.pts i'.castSucc = part.pts k.castSucc := by
        have hidx : i'.castSucc =
            ⟨(k.castSucc : Fin (part.n + 1)).1, by
              have := k.2; simp only [Fin.val_castSucc]; omega⟩ := by
          ext; simp [hik_eq]
        rw [hidx]; exact hpts_le k.castSucc le_rfl
      have h1_succ : part'.pts i'.succ = tbar := by
        have hidx : i'.succ = ⟨k.1 + 1, by have := k.2; omega⟩ := by
          ext; simp [hik_eq]
        rw [hidx, hpts_mid]
      refine Set.subset_iUnion_of_subset k fun x hx ↦ ?_
      have hx1 : x ∈ closedAddSet ((M.B ω tbar_sub : Set E) \ interior (M.B ω tk : Set E))
          (M.growthIntegral ((part.mem_Icc k.castSucc).2) ω : Set E) :=
        upperTailTerm_subset_of_eq M ω h1_prev h1_succ hx
      exact closedAddSet_mono' (Subset.trans Set.subset_union_left hΔ_right) Subset.rfl hx1
    · by_cases hik_eq1 : i'.1 = k.1 + 1
      · have h2_prev : part'.pts i'.castSucc = tbar := by
          have hidx : i'.castSucc = ⟨k.1 + 1, by have := k.2; omega⟩ := by
            ext; simp [hik_eq1]
          rw [hidx, hpts_mid]
        have h2_succ : part'.pts i'.succ = part.pts k.succ := by
          have hidx : i'.succ = ⟨k.succ.1 + 1, by
              have := k.2; simp only [Fin.val_succ]; omega⟩ := by
            ext; simp [hik_eq1]
          rw [hidx, hpts_gt k.succ (Nat.lt_succ_self k.1)]
        refine Set.subset_iUnion_of_subset k fun x hx ↦ ?_
        have hx2 : x ∈ closedAddSet ((M.B ω tk1 : Set E) \ interior (M.B ω tbar_sub : Set E))
            (M.growthIntegral htbar_mem.2 ω : Set E) :=
          upperTailTerm_subset_of_eq M ω h2_prev h2_succ hx
        exact closedAddSet_mono' (Subset.trans Set.subset_union_right hΔ_right) hG_tk hx2
      · let i : Fin part.n := ⟨i'.1 - 1, by omega⟩
        have heq_prev : part'.pts i'.castSucc = part.pts i.castSucc := by
          have hidx : i'.castSucc = ⟨(i.castSucc : Fin (part.n + 1)).1 + 1, by
              have := i.2; simp only [Fin.val_castSucc]; omega⟩ := by
            ext; dsimp [i]; omega
          rw [hidx]; exact hpts_gt i.castSucc (by dsimp [i]; omega)
        have heq_succ : part'.pts i'.succ = part.pts i.succ := by
          have hidx : i'.succ = ⟨(i.succ : Fin (part.n + 1)).1 + 1, by
              have := i.2; simp only [Fin.val_succ]; omega⟩ := by
            ext; dsimp [i]; omega
          rw [hidx]; exact hpts_gt i.succ (by dsimp [i]; omega)
        refine Subset.trans ?_ (Set.subset_iUnion _ i)
        exact upperTailTerm_subset_of_eq M ω heq_prev heq_succ

private lemma BirthGrowthModel.tailRiemannAumannSum_insertPoint
    (M : BirthGrowthModel E Ω t₀ T) {s t : ℝ} (hs : s ∈ Icc t₀ T) (ht : t ∈ Icc t₀ T)
    (part : TimePartition s t) {tbar : ℝ} (htbar_mem : tbar ∈ Icc s t)
    (htbar_notMem : tbar ∉ Set.range part.pts) (ω : Ω) :
    let ins := part.insertPoint htbar_mem htbar_notMem
    M.lowerTailRiemannAumannSum hs ht part ω ≤
        M.lowerTailRiemannAumannSum hs ht ins.2.1 ω ∧
      M.upperTailRiemannAumannSum hs ht ins.2.1 ω ≤
        M.upperTailRiemannAumannSum hs ht part ω :=
  ⟨M.lowerTailRiemannAumannSum_insertPoint hs ht part htbar_mem htbar_notMem ω,
   M.upperTailRiemannAumannSum_insertPoint hs ht part htbar_mem htbar_notMem ω⟩

theorem BirthGrowthModel.tailRiemannAumannSum_mono_of_isRefinement
    (M : BirthGrowthModel E Ω t₀ T) {s t : ℝ} (hs : s ∈ Icc t₀ T) (ht : t ∈ Icc t₀ T)
    {part part' : TimePartition s t} (href : part.IsRefinement part') (ω : Ω) :
    M.lowerTailRiemannAumannSum hs ht part ω ≤ M.lowerTailRiemannAumannSum hs ht part' ω ∧
      M.upperTailRiemannAumannSum hs ht part' ω ≤
        M.upperTailRiemannAumannSum hs ht part ω := by
  classical
  suffices h : ∀ (m : ℕ) (part₁ : TimePartition s t), part₁.IsRefinement part' →
      (Finset.univ.filter fun j : Fin (part'.n + 1) ↦ part'.pts j ∉ Set.range part₁.pts).card ≤ m →
      M.lowerTailRiemannAumannSum hs ht part₁ ω ≤ M.lowerTailRiemannAumannSum hs ht part' ω ∧
        M.upperTailRiemannAumannSum hs ht part' ω ≤
          M.upperTailRiemannAumannSum hs ht part₁ ω by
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
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hnot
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
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hnot
        rw [hempty] at hmem
        exact Finset.notMem_empty j hmem
      have heq_part : part₁ = part' := TimePartition.ext_range heq_range
      subst heq_part
      exact ⟨le_rfl, le_rfl⟩
    · obtain ⟨j₀, hj₀⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
      have hj₀_not : part'.pts j₀ ∉ Set.range part₁.pts := (Finset.mem_filter.mp hj₀).2
      obtain ⟨hstep_l, hstep_u⟩ :=
        M.tailRiemannAumannSum_insertPoint hs ht part₁ (part'.mem_Icc j₀) hj₀_not ω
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
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hj_not.2
      have hcard_lt :
          (Finset.univ.filter fun j : Fin (part'.n + 1) ↦
            part'.pts j ∉ Set.range part₁'.pts).card ≤ m := by
        have hc := Finset.card_le_card hsub_fin
        rw [Finset.card_erase_of_mem hj₀] at hc
        omega
      obtain ⟨hrest_l, hrest_u⟩ := ih part₁' h1' hcard_lt
      exact ⟨hstep_l.trans hrest_l, hrest_u.trans hstep_u⟩

theorem BirthGrowthModel.hausdorffEDist_lowerTail_upperTail_le
    (M : BirthGrowthModel E Ω t₀ T) {s t : ℝ} (hs : s ∈ Icc t₀ T) (ht : t ∈ Icc t₀ T)
    (part : TimePartition s t) (ω : Ω) :
    Metric.hausdorffEDist (M.lowerTailRiemannAumannSum hs ht part ω : Set E)
        (M.upperTailRiemannAumannSum hs ht part ω : Set E) ≤
      ENNReal.ofReal (part.mesh * hausdorffNorm (M.boundSet : Set E)) := by
  rw [Metric.hausdorffEDist_def]
  refine max_le (iSup₂_le fun x hx ↦ ?_) (iSup₂_le fun y hy ↦ ?_)
  · rw [Metric.infEDist_zero_of_mem (M.lowerTailRiemannAumannSum_le_upper hs ht part ω hx)]
    exact zero_le
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    have hε_pos : (0 : ℝ) < ε := NNReal.coe_pos.mpr hε
    obtain ⟨z, hz_mem, hz_dist⟩ := Metric.mem_closure_iff.mp hy ((ε : ℝ) / 2) (half_pos hε_pos)
    rw [Set.mem_iUnion] at hz_mem
    obtain ⟨i, hi⟩ := hz_mem
    obtain ⟨w, hw_mem, hw_dist⟩ := Metric.mem_closure_iff.mp hi ((ε : ℝ) / 2) (half_pos hε_pos)
    rw [Set.mem_add] at hw_mem
    obtain ⟨h, hh, g_val, hg_mem_int, rfl⟩ := hw_mem
    rw [coe_growthIntegral, mem_intervalAumannIntegral_iff_intervalIntegral
      ((part.mem_Icc i.castSucc).2)] at hg_mem_int
    obtain ⟨ghat, hghat_int, hghat_mem, rfl⟩ := hg_mem_int
    have hstep_le : part.pts i.castSucc ≤ part.pts i.succ :=
      (part.strictMono (Fin.castSucc_lt_succ (i := i))).le
    have hghat_step : IntervalIntegrable ghat volume (part.pts i.castSucc) (part.pts i.succ) :=
      hghat_int.mono_set (by
        rw [uIcc_of_le ((part.mem_Icc i.castSucc).2), uIcc_of_le hstep_le]
        exact Icc_subset_Icc_right ((part.mem_Icc i.succ).2))
    have hghat_tail_t : IntervalIntegrable ghat volume (part.pts i.succ) t :=
      hghat_int.mono_set (by
        rw [uIcc_of_le ((part.mem_Icc i.castSucc).2),
          uIcc_of_le ((part.mem_Icc i.succ).2)]
        exact Icc_subset_Icc_left hstep_le)
    let x_cand : E := h + ∫ τ in (part.pts i.succ)..t, ghat τ
    have hx_cand_mem : x_cand ∈ (M.lowerTailRiemannAumannSum hs ht part ω : Set E) := by
      refine subset_closure (Set.mem_iUnion.mpr ⟨i, subset_closure (Set.mem_add.mpr ?_)⟩)
      refine ⟨h, hh, ∫ τ in (part.pts i.succ)..t, ghat τ, ?_, rfl⟩
      rw [coe_growthIntegral,
        mem_intervalAumannIntegral_iff_intervalIntegral ((part.mem_Icc i.succ).2)]
      exact ⟨ghat, hghat_tail_t, fun τ hτ ↦ hghat_mem τ ⟨hstep_le.trans hτ.1, hτ.2⟩, rfl⟩
    have hdiff_norm : dist (h + ∫ τ in (part.pts i.castSucc)..t, ghat τ) x_cand ≤
        part.mesh * hausdorffNorm (M.boundSet : Set E) := by
      dsimp only [x_cand]
      rw [dist_eq_norm, add_sub_add_left_eq_sub,
        ← intervalIntegral.integral_add_adjacent_intervals hghat_step hghat_tail_t,
        add_sub_cancel_right]
      have hint_le : ‖∫ τ in (part.pts i.castSucc)..(part.pts i.succ), ghat τ‖ ≤
          hausdorffNorm (M.boundSet : Set E) * |part.pts i.succ - part.pts i.castSucc| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun τ hτ ↦ ?_
        rw [uIoc_of_le hstep_le] at hτ
        have hτ_Icc : τ ∈ Icc (part.pts i.castSucc) t :=
          ⟨hτ.1.le, hτ.2.trans ((part.mem_Icc i.succ).2)⟩
        exact (norm_le_hausdorffNorm (M.isBounded_growthSetReal ω τ)
          (hghat_mem τ hτ_Icc)).trans (M.hausdorffNorm_growthSetReal_le ω τ)
      rw [abs_of_nonneg (sub_nonneg.mpr hstep_le), mul_comm] at hint_le
      exact hint_le.trans (mul_le_mul_of_nonneg_right (part.step_le_mesh i)
        (hausdorffNorm_nonneg _))
    let mid : E := h + ∫ τ in (part.pts i.castSucc)..t, ghat τ
    change dist z mid < (ε : ℝ) / 2 at hw_dist
    change dist mid x_cand ≤ part.mesh * hausdorffNorm (M.boundSet : Set E) at hdiff_norm
    have htotal : dist y x_cand ≤
        part.mesh * hausdorffNorm (M.boundSet : Set E) + (ε : ℝ) := by
      calc dist y x_cand ≤ dist y z + dist z mid + dist mid x_cand := by
            linarith [dist_triangle y mid x_cand, dist_triangle y z mid]
        _ ≤ (ε : ℝ) / 2 + (ε : ℝ) / 2 + part.mesh * hausdorffNorm (M.boundSet : Set E) := by
            linarith [hw_dist, hz_dist, hdiff_norm]
        _ = part.mesh * hausdorffNorm (M.boundSet : Set E) + (ε : ℝ) := by ring
    have hydist : edist y x_cand ≤
        ENNReal.ofReal (part.mesh * hausdorffNorm (M.boundSet : Set E)) + (ε : ℝ≥0∞) := by
      rw [edist_dist]
      calc ENNReal.ofReal (dist y x_cand)
          ≤ ENNReal.ofReal (part.mesh * hausdorffNorm (M.boundSet : Set E) + (ε : ℝ)) :=
            ENNReal.ofReal_le_ofReal htotal
        _ ≤ ENNReal.ofReal (part.mesh * hausdorffNorm (M.boundSet : Set E)) +
              ENNReal.ofReal (ε : ℝ) := ENNReal.ofReal_add_le
        _ = ENNReal.ofReal (part.mesh * hausdorffNorm (M.boundSet : Set E)) + (ε : ℝ≥0∞) := by
            simp
    exact (Metric.infEDist_le_edist_of_mem hx_cand_mem).trans hydist

/-- **Section 5 partition decomposition identity**: For $t_0 \le s < t \le T$ and any partitions
`partS` of $[t_0, s]$ and `partTail` of $[s, t]$,
$$s_{P^s \cup P^{\mathrm{tail}}}(t)(\omega) =
  \left(s_{P^s}(s)(\omega) \oplus \int_s^t G(\omega, \tau)\,d\tau\right) \cup
  N_{P^{\mathrm{tail}}}^{\mathrm{lower}}(s, t)(\omega).$$ -/
theorem BirthGrowthModel.lowerRiemannAumannSum_concat
    (M : BirthGrowthModel E Ω t₀ T) {s t : ℝ} (hs : s ∈ Icc t₀ T) (ht : t ∈ Icc t₀ T)
    (hst : s < t) (partS : TimePartition t₀ s) (partTail : TimePartition s t) (ω : Ω) :
    (M.lowerRiemannAumannSum ht (partS.concat partTail) ω : Set E) =
      closedAddSet (M.lowerRiemannAumannSum hs partS ω : Set E)
          (M.growthIntegral hst.le ω : Set E) ∪
        (M.lowerTailRiemannAumannSum hs ht partTail ω : Set E) := by
  let Gst : Set E := (M.growthIntegral hst.le ω : Set E)
  have hhead : (closedAdd (M.B ω ⟨t₀, left_mem_Icc.mpr M.t₀_le_T⟩)
      (M.growthIntegral ht.1 ω) : Set E) =
      closedAddSet (closedAdd (M.B ω ⟨t₀, left_mem_Icc.mpr M.t₀_le_T⟩)
        (M.growthIntegral hs.1 ω) : Set E) Gst := by
    rw [← M.closedAdd_growthIntegral ω hs.1 hst.le, ← closedAdd_assoc]
    rfl
  have hsplit_iUnion :
      (⋃ i : Fin (partS.concat partTail).n,
        closedAddSet (M.nucleationIncrement ht ω (partS.concat partTail) i : Set E)
          (M.growthIntegral (((partS.concat partTail).mem_Icc i.succ).2) ω : Set E)) =
      (⋃ i : Fin partS.n,
        closedAddSet (closedAddSet (M.nucleationIncrement hs ω partS i : Set E)
          (M.growthIntegral ((partS.mem_Icc i.succ).2) ω : Set E)) Gst) ∪
      (⋃ k : Fin partTail.n,
        closedAddSet
          ((M.B ω ⟨partTail.pts k.succ, (partTail.mem_Icc k.succ).1.trans' hs.1,
             (partTail.mem_Icc k.succ).2.trans ht.2⟩ : Set E) \
           interior (M.B ω ⟨partTail.pts k.castSucc, (partTail.mem_Icc k.castSucc).1.trans' hs.1,
             (partTail.mem_Icc k.castSucc).2.trans ht.2⟩ : Set E))
          (M.growthIntegral ((partTail.mem_Icc k.succ).2) ω : Set E)) := by
    ext x
    simp only [Set.mem_union, Set.mem_iUnion]
    constructor
    · rintro ⟨i, hi⟩
      by_cases hil : i.1 < partS.n
      · left
        let j : Fin partS.n := ⟨i.1, hil⟩
        have hprev : (partS.concat partTail).pts i.castSucc = partS.pts j.castSucc :=
          partS.concat_pts_left partTail j.castSucc
        have hsucc : (partS.concat partTail).pts i.succ = partS.pts j.succ :=
          partS.concat_pts_left partTail j.succ
        have hΔeq : (M.nucleationIncrement ht ω (partS.concat partTail) i : Set E) =
            (M.nucleationIncrement hs ω partS j : Set E) := by
          simp only [coe_nucleationIncrement, hprev, hsucc]
        have hGeq : (M.growthIntegral (((partS.concat partTail).mem_Icc i.succ).2) ω : Set E) =
            closedAddSet (M.growthIntegral ((partS.mem_Icc j.succ).2) ω : Set E) Gst := by
          have hG1 : M.growthIntegral (((partS.concat partTail).mem_Icc i.succ).2) ω =
              M.growthIntegral ((partS.mem_Icc j.succ).2.trans hst.le) ω :=
            growthIntegral_congr_left M ω hsucc _ _
          rw [hG1, ← M.closedAdd_growthIntegral ω (partS.mem_Icc j.succ).2 hst.le]
          rfl
        rw [hΔeq, hGeq, ← closedAddSet_assoc'] at hi
        exact ⟨j, hi⟩
      · right
        have hn_concat : (partS.concat partTail).n = partS.n + partTail.n := rfl
        have hi_lt := i.2
        let k : Fin partTail.n := ⟨i.1 - partS.n, by omega⟩
        have hk_lt := k.2
        have hprev : (partS.concat partTail).pts i.castSucc = partTail.pts k.castSucc := by
          have hidx : i.castSucc = ⟨partS.n + k.castSucc.1, by
              simp only [Fin.val_castSucc, k]; omega⟩ := by
            ext; simp only [Fin.val_castSucc, k]; omega
          rw [hidx]; exact partS.concat_pts_right partTail k.castSucc
        have hsucc : (partS.concat partTail).pts i.succ = partTail.pts k.succ := by
          have hidx : i.succ = ⟨partS.n + k.succ.1, by
              simp only [Fin.val_succ, k]; omega⟩ := by
            ext; simp only [Fin.val_succ, k]; omega
          rw [hidx]; exact partS.concat_pts_right partTail k.succ
        refine ⟨k, ?_⟩
        have hta : (⟨(partS.concat partTail).pts i.castSucc,
              ((partS.concat partTail).mem_Icc i.castSucc).1,
              ((partS.concat partTail).mem_Icc i.castSucc).2.trans ht.2⟩ : Icc t₀ T) =
            ⟨partTail.pts k.castSucc, (partTail.mem_Icc k.castSucc).1.trans' hs.1,
              (partTail.mem_Icc k.castSucc).2.trans ht.2⟩ := Subtype.ext hprev
        have htb : (⟨(partS.concat partTail).pts i.succ,
              ((partS.concat partTail).mem_Icc i.succ).1,
              ((partS.concat partTail).mem_Icc i.succ).2.trans ht.2⟩ : Icc t₀ T) =
            ⟨partTail.pts k.succ, (partTail.mem_Icc k.succ).1.trans' hs.1,
              (partTail.mem_Icc k.succ).2.trans ht.2⟩ := Subtype.ext hsucc
        have hG : M.growthIntegral (((partS.concat partTail).mem_Icc i.succ).2) ω =
            M.growthIntegral ((partTail.mem_Icc k.succ).2) ω :=
          growthIntegral_congr_left M ω hsucc _ _
        rw [coe_nucleationIncrement, hG, hta, htb] at hi
        exact hi
    · rintro (⟨j, hj⟩ | ⟨k, hk⟩)
      · have hn_concat : (partS.concat partTail).n = partS.n + partTail.n := rfl
        let i : Fin (partS.concat partTail).n := ⟨j.1, by omega⟩
        have hprev : (partS.concat partTail).pts i.castSucc = partS.pts j.castSucc :=
          partS.concat_pts_left partTail j.castSucc
        have hsucc : (partS.concat partTail).pts i.succ = partS.pts j.succ :=
          partS.concat_pts_left partTail j.succ
        have hΔeq : (M.nucleationIncrement ht ω (partS.concat partTail) i : Set E) =
            (M.nucleationIncrement hs ω partS j : Set E) := by
          simp only [coe_nucleationIncrement, hprev, hsucc]
        have hGeq : (M.growthIntegral (((partS.concat partTail).mem_Icc i.succ).2) ω : Set E) =
            closedAddSet (M.growthIntegral ((partS.mem_Icc j.succ).2) ω : Set E) Gst := by
          have hG1 : M.growthIntegral (((partS.concat partTail).mem_Icc i.succ).2) ω =
              M.growthIntegral ((partS.mem_Icc j.succ).2.trans hst.le) ω :=
            growthIntegral_congr_left M ω hsucc _ _
          rw [hG1, ← M.closedAdd_growthIntegral ω (partS.mem_Icc j.succ).2 hst.le]
          rfl
        refine ⟨i, ?_⟩
        rw [hΔeq, hGeq, ← closedAddSet_assoc']
        exact hj
      · have hn_concat : (partS.concat partTail).n = partS.n + partTail.n := rfl
        have hk_lt := k.2
        let i : Fin (partS.concat partTail).n := ⟨partS.n + k.1, by omega⟩
        have hprev : (partS.concat partTail).pts i.castSucc = partTail.pts k.castSucc := by
          have hidx : i.castSucc = ⟨partS.n + k.castSucc.1, by
              simp only [Fin.val_castSucc]; dsimp [i]; omega⟩ := by
            ext; simp only [Fin.val_castSucc]; dsimp [i]
          rw [hidx]; exact partS.concat_pts_right partTail k.castSucc
        have hsucc : (partS.concat partTail).pts i.succ = partTail.pts k.succ := by
          have hidx : i.succ = ⟨partS.n + k.succ.1, by
              simp only [Fin.val_succ]; dsimp [i]; omega⟩ := by
            ext; simp only [Fin.val_succ]; dsimp [i]; omega
          rw [hidx]; exact partS.concat_pts_right partTail k.succ
        refine ⟨i, ?_⟩
        have hta : (⟨(partS.concat partTail).pts i.castSucc,
              ((partS.concat partTail).mem_Icc i.castSucc).1,
              ((partS.concat partTail).mem_Icc i.castSucc).2.trans ht.2⟩ : Icc t₀ T) =
            ⟨partTail.pts k.castSucc, (partTail.mem_Icc k.castSucc).1.trans' hs.1,
              (partTail.mem_Icc k.castSucc).2.trans ht.2⟩ := Subtype.ext hprev
        have htb : (⟨(partS.concat partTail).pts i.succ,
              ((partS.concat partTail).mem_Icc i.succ).1,
              ((partS.concat partTail).mem_Icc i.succ).2.trans ht.2⟩ : Icc t₀ T) =
            ⟨partTail.pts k.succ, (partTail.mem_Icc k.succ).1.trans' hs.1,
              (partTail.mem_Icc k.succ).2.trans ht.2⟩ := Subtype.ext hsucc
        have hG : M.growthIntegral (((partS.concat partTail).mem_Icc i.succ).2) ω =
            M.growthIntegral ((partTail.mem_Icc k.succ).2) ω :=
          growthIntegral_congr_left M ω hsucc _ _
        rw [coe_nucleationIncrement, hG, hta, htb]
        exact hk
  calc (M.lowerRiemannAumannSum ht (partS.concat partTail) ω : Set E)
      = (closedAdd (M.B ω ⟨t₀, left_mem_Icc.mpr M.t₀_le_T⟩)
          (M.growthIntegral ht.1 ω) : Set E) ∪
        (⋃ i : Fin (partS.concat partTail).n,
          closedAddSet (M.nucleationIncrement ht ω (partS.concat partTail) i : Set E)
            (M.growthIntegral (((partS.concat partTail).mem_Icc i.succ).2) ω : Set E)) := rfl
    _ = closedAddSet (closedAdd (M.B ω ⟨t₀, left_mem_Icc.mpr M.t₀_le_T⟩)
          (M.growthIntegral hs.1 ω) : Set E) Gst ∪
        (⋃ i : Fin partS.n,
          closedAddSet (closedAddSet (M.nucleationIncrement hs ω partS i : Set E)
            (M.growthIntegral ((partS.mem_Icc i.succ).2) ω : Set E)) Gst) ∪
        (⋃ k : Fin partTail.n,
          closedAddSet
            ((M.B ω ⟨partTail.pts k.succ, (partTail.mem_Icc k.succ).1.trans' hs.1,
               (partTail.mem_Icc k.succ).2.trans ht.2⟩ : Set E) \
             interior (M.B ω ⟨partTail.pts k.castSucc, (partTail.mem_Icc k.castSucc).1.trans' hs.1,
               (partTail.mem_Icc k.castSucc).2.trans ht.2⟩ : Set E))
            (M.growthIntegral ((partTail.mem_Icc k.succ).2) ω : Set E)) := by
        rw [hhead, hsplit_iUnion, ← Set.union_assoc]
    _ = closedAddSet (M.lowerRiemannAumannSum hs partS ω : Set E) Gst ∪
        (M.lowerTailRiemannAumannSum hs ht partTail ω : Set E) := by
        have hleft :
            closedAddSet (closedAdd (M.B ω ⟨t₀, left_mem_Icc.mpr M.t₀_le_T⟩)
              (M.growthIntegral hs.1 ω) : Set E) Gst ∪
            (⋃ i : Fin partS.n,
              closedAddSet (closedAddSet (M.nucleationIncrement hs ω partS i : Set E)
                (M.growthIntegral ((partS.mem_Icc i.succ).2) ω : Set E)) Gst) =
            closedAddSet (M.lowerRiemannAumannSum hs partS ω : Set E) Gst := by
          rw [coe_lowerRiemannAumannSum, closedAddSet_union_left', closedAddSet_iUnion_left,
            (isClosed_iUnion_of_finite fun i ↦ isClosed_closedAddSet _ _).closure_eq]
        have hright :
            (⋃ k : Fin partTail.n,
              closedAddSet
                ((M.B ω ⟨partTail.pts k.succ, (partTail.mem_Icc k.succ).1.trans' hs.1,
                   (partTail.mem_Icc k.succ).2.trans ht.2⟩ : Set E) \
                 interior (M.B ω ⟨partTail.pts k.castSucc,
                   (partTail.mem_Icc k.castSucc).1.trans' hs.1,
                   (partTail.mem_Icc k.castSucc).2.trans ht.2⟩ : Set E))
                (M.growthIntegral ((partTail.mem_Icc k.succ).2) ω : Set E)) =
            (M.lowerTailRiemannAumannSum hs ht partTail ω : Set E) :=
          ((isClosed_iUnion_of_finite fun k ↦ isClosed_closedAddSet _ _).closure_eq).symm
        rw [hleft, hright]

end PartitionConcatAndTail


end Papers.arxiv_0805_3912
