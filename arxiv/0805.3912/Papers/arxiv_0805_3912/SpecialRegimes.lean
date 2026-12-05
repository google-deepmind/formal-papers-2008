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

public import Papers.arxiv_0805_3912.DiscreteEvolution

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Discrete-Time Evolution, Special Regimes, and Intended-Domain Consistency

Formalizes the canonical tail nucleation-growth operator $N_{s, t}$, Equation `(8)`
(`\label{eq: continuous like discrete}`), the discrete-time set-valued recursion of Section 5
(`\label{sec:discrete_time_case}`), and the special regimes of Remark 4.10 in Aletti, Bongiorno,
and Capasso (`arXiv:0805.3912v1`), together with a non-degenerate intended-domain witness:

- **Canonical tail nucleation-growth operator $N_{s, t}$ & Equation `(8)`**:
  `BirthGrowthModel.tailNucleationGrowth`, `BirthGrowthModel.coe_tailNucleationGrowth`,
  `BirthGrowthModel.tailNucleationGrowth_eq_closure_iUnion`, and
  `BirthGrowthModel.geometricProcess_eq_closedAdd_union_tail`.
- **Discrete-time set-valued recursion & global representation (Section 5)**:
  `BirthGrowthModel.discreteGrowth`, `BirthGrowthModel.discreteNucleation`,
  `BirthGrowthModel.discreteProcess`,
  `BirthGrowthModel.discreteProcess_eq_geometricProcess`, and
  `BirthGrowthModel.geometricProcess_eq_initial_closedAdd_union_tail`.
- **Special regimes (Remark 4.10)**:
  `BirthGrowthModel.geometricProcess_eq_B_of_nullGrowth` (Boolean / pure-nucleation regime
  $G \equiv \{0\}$) and
  `BirthGrowthModel.geometricProcess_eq_initial_closedAdd_of_constNucleation` (pure-growth regime
  $B_t \equiv B_{t_0}$).
- **Joint intended-domain non-vacuity witness**:
  `exists_nondegenerate_birthGrowthModel` on $E = \mathbb{R}$, $\Omega = \mathrm{Unit}$, $[0, 1]$
  with $B_t(()) = [0, t]$ and $G((), \tau) = [0, 2]$, proving $\Theta_t(()) = [0, 2t]$.

## Source correspondence

- Source paper: `main.tex` (`arXiv:0805.3912v1`), Remark 4.10 and
  Section 5 (`\label{sec:discrete_time_case}`), Equation (8)
  (`\label{eq: continuous like discrete}`) and the discrete-time recursion
  $\Theta_k = (\Theta_{k-1} \oplus G_k) \cup B_k$.
-/

@[expose] public section

namespace Papers.arxiv_0805_3912

open Filter MeasureTheory Metric Set Topology TopologicalSpace
open scoped ENNReal Pointwise
/-! ### Tail nucleation-growth operator $N_{s, t}$, Equation (8), and discrete-time recursion -/

section DiscreteTimeEvolution

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {Ω : Type*} {t₀ T : ℝ}

/-- **Tail nucleation-growth operator $N_{s, t}(\omega)$ (Section 5)**: For $t_0 \le s < t \le T$,
$$N_{s, t}(\omega) = \overline{\bigcup_{P^{\mathrm{tail}}}
  N_{P^{\mathrm{tail}}}^{\mathrm{lower}}(s, t)(\omega)},$$
capturing the closed cumulative contribution of new nuclei born in $(s, t]$ evolved under the
growth field up to time $t$. -/
noncomputable def BirthGrowthModel.tailNucleationGrowth
    (M : BirthGrowthModel E Ω t₀ T) (ω : Ω) {s t : ℝ}
    (hs : s ∈ Icc t₀ T) (ht : t ∈ Icc t₀ T) : Closeds E :=
  ⟨closure (⋃ partTail : TimePartition s t,
    (M.lowerTailRiemannAumannSum hs ht partTail ω : Set E)), isClosed_closure⟩

theorem BirthGrowthModel.coe_tailNucleationGrowth
    (M : BirthGrowthModel E Ω t₀ T) (ω : Ω) {s t : ℝ}
    (hs : s ∈ Icc t₀ T) (ht : t ∈ Icc t₀ T) :
    (M.tailNucleationGrowth ω hs ht : Set E) =
      closure (⋃ partTail : TimePartition s t,
        (M.lowerTailRiemannAumannSum hs ht partTail ω : Set E)) := rfl

/-- Along any refinement sequence $\{P^{\mathrm{tail}}_j\}_{j \in \mathbb{N}}$ of $[s, t]$ with
$|P^{\mathrm{tail}}_j| \to 0$, $N_{s, t}(\omega) = \overline{\bigcup_{j \in \mathbb{N}}
N_{P^{\mathrm{tail}}_j}^{\mathrm{lower}}(s, t)(\omega)}$. -/
theorem BirthGrowthModel.tailNucleationGrowth_eq_closure_iUnion
    (M : BirthGrowthModel E Ω t₀ T) (ω : Ω) {s t : ℝ}
    (hs : s ∈ Icc t₀ T) (ht : t ∈ Icc t₀ T)
    (partTailSeq : ℕ → TimePartition s t)
    (hmesh : Tendsto (fun j ↦ (partTailSeq j).mesh) atTop (𝓝 0)) :
    closure (⋃ j : ℕ, (M.lowerTailRiemannAumannSum hs ht (partTailSeq j) ω : Set E)) =
      (M.tailNucleationGrowth ω hs ht : Set E) := by
  refine Subset.antisymm ?_ ?_
  · refine closure_mono (Set.iUnion_subset fun j ↦ ?_)
    exact Set.subset_iUnion (fun p : TimePartition s t ↦
      (M.lowerTailRiemannAumannSum hs ht p ω : Set E)) (partTailSeq j)
  · refine isClosed_closure.closure_subset_iff.mpr (Set.iUnion_subset fun partTail y hy ↦ ?_)
    rw [Metric.mem_closure_iff]
    intro ε hε
    have ht0 : Tendsto (fun j ↦ (partTailSeq j).mesh * hausdorffNorm (M.boundSet : Set E))
        atTop (𝓝 0) := by
      simpa using hmesh.mul_const (hausdorffNorm (M.boundSet : Set E))
    obtain ⟨j, hj⟩ := ((tendsto_order.mp ht0).2 (ε / 2) (half_pos hε)).exists
    obtain ⟨partR, h1, h2⟩ := partTail.exists_commonRefinement (partTailSeq j)
    have hyR : y ∈ (M.lowerTailRiemannAumannSum hs ht partR ω : Set E) :=
      (M.tailRiemannAumannSum_mono_of_isRefinement hs ht h1 ω).1 hy
    have hyUj : y ∈ (M.upperTailRiemannAumannSum hs ht (partTailSeq j) ω : Set E) :=
      (M.tailRiemannAumannSum_mono_of_isRefinement hs ht h2 ω).2
        (M.lowerTailRiemannAumannSum_le_upper hs ht partR ω hyR)
    have hinf_lt : Metric.infEDist y
        (M.lowerTailRiemannAumannSum hs ht (partTailSeq j) ω : Set E) < ENNReal.ofReal (ε / 2) := by
      calc Metric.infEDist y (M.lowerTailRiemannAumannSum hs ht (partTailSeq j) ω : Set E)
          ≤ Metric.hausdorffEDist (M.upperTailRiemannAumannSum hs ht (partTailSeq j) ω : Set E)
              (M.lowerTailRiemannAumannSum hs ht (partTailSeq j) ω : Set E) :=
            Metric.infEDist_le_hausdorffEDist_of_mem hyUj
        _ = Metric.hausdorffEDist (M.lowerTailRiemannAumannSum hs ht (partTailSeq j) ω : Set E)
              (M.upperTailRiemannAumannSum hs ht (partTailSeq j) ω : Set E) :=
            Metric.hausdorffEDist_comm
        _ ≤ ENNReal.ofReal ((partTailSeq j).mesh * hausdorffNorm (M.boundSet : Set E)) :=
            M.hausdorffEDist_lowerTail_upperTail_le hs ht (partTailSeq j) ω
        _ < ENNReal.ofReal (ε / 2) := (ENNReal.ofReal_lt_ofReal_iff (half_pos hε)).mpr hj
    obtain ⟨x, hxL, hx_edist⟩ := Metric.infEDist_lt_iff.mp hinf_lt
    refine ⟨x, Set.mem_iUnion.mpr ⟨j, hxL⟩, ?_⟩
    rw [edist_dist] at hx_edist
    have hx_dist : dist y x < ε / 2 := (ENNReal.ofReal_lt_ofReal_iff (half_pos hε)).mp hx_edist
    linarith

/-- **Section 5, Equation `(8)` (`\label{eq: continuous like discrete}`)**: For every
$t_0 \le s < t \le T$ and every $\omega \in \Omega$,
$$\Theta_t(\omega) = \left(\Theta_s(\omega) \oplus \int_s^t G(\omega, \tau)\,d\tau\right) \cup
  N_{s, t}(\omega).$$ -/
theorem BirthGrowthModel.geometricProcess_eq_closedAdd_union_tail
    (M : BirthGrowthModel E Ω t₀ T) (ω : Ω) {s t : ℝ}
    (hs : s ∈ Icc t₀ T) (ht : t ∈ Icc t₀ T) (hst : s < t) :
    (M.geometricProcess ω ⟨t, ht⟩).toCloseds =
      closedAddCloseds (M.geometricProcess ω ⟨s, hs⟩).toCloseds
          (M.growthIntegral hst.le ω).toCloseds ⊔
        M.tailNucleationGrowth ω hs ht := by
  apply Closeds.ext
  let partTailSeq : ℕ → TimePartition s t := fun j ↦ TimePartition.uniform hst j
  have hmesh_tail : Tendsto (fun j ↦ (partTailSeq j).mesh) atTop (𝓝 0) :=
    TimePartition.tendsto_mesh_uniform hst
  have htail_eq := M.tailNucleationGrowth_eq_closure_iUnion ω hs ht partTailSeq hmesh_tail
  rcases eq_or_lt_of_le hs.1 with hs0 | hs_gt
  · have hst0 : s = t₀ := hs0.symm
    subst hst0
    let partTSeq : ℕ → TimePartition s t := partTailSeq
    have hconcat_eq : ∀ j : ℕ, (TimePartition.trivial s).concat (partTailSeq j) = partTSeq j := by
      intro j
      apply TimePartition.ext_range
      ext x
      simp only [Set.mem_range]
      constructor
      · rintro ⟨i, rfl⟩
        by_cases hi : i.1 ≤ (TimePartition.trivial s).n
        · have hi0 : i.1 = 0 := Nat.le_zero.mp hi
          refine ⟨0, ?_⟩
          have hi_eq : i = 0 := Fin.ext hi0
          subst hi_eq
          rw [(partTailSeq j).start_eq, ((TimePartition.trivial s).concat (partTailSeq j)).start_eq]
        · have hn_concat : ((TimePartition.trivial s).concat (partTailSeq j)).n =
              (TimePartition.trivial s).n + (partTailSeq j).n := rfl
          have hi_lt := i.2
          let k : Fin ((partTailSeq j).n + 1) := ⟨i.1 - (TimePartition.trivial s).n, by omega⟩
          refine ⟨k, ?_⟩
          have hidx : i = ⟨(TimePartition.trivial s).n + k.1, by
              simp only [k]; omega⟩ := by
            ext; simp only [k]; omega
          rw [hidx]
          exact ((TimePartition.trivial s).concat_pts_right (partTailSeq j) k).symm
      · rintro ⟨k, rfl⟩
        by_cases hk0 : k.1 = 0
        · refine ⟨0, ?_⟩
          have hk_eq : k = 0 := Fin.ext hk0
          subst hk_eq
          rw [(partTailSeq j).start_eq, ((TimePartition.trivial s).concat (partTailSeq j)).start_eq]
        · have hn_concat : ((TimePartition.trivial s).concat (partTailSeq j)).n =
              (TimePartition.trivial s).n + (partTailSeq j).n := rfl
          have hk_lt : k.1 < (partTailSeq j).n + 1 := k.2
          refine ⟨⟨(TimePartition.trivial s).n + k.1, by rw [hn_concat]; omega⟩, ?_⟩
          exact (TimePartition.trivial s).concat_pts_right (partTailSeq j) k
    have hΘt := (M.geometricProcess_eq_iInter_and_closure_iUnion ⟨t, ht⟩ partTSeq
      hmesh_tail ω).1
    have hΘs : (M.geometricProcess ω ⟨s, hs⟩ : Set E) =
        (M.lowerRiemannAumannSum hs (TimePartition.trivial s) ω : Set E) := by
      have hinit := congrArg (fun A : NonemptyCloseds E ↦ (A : Set E))
        (M.geometricProcess_initial ω)
      rw [hinit]
      ext x
      simp only [coe_lowerRiemannAumannSum, Set.mem_union, Set.mem_iUnion,
        M.growthIntegral_same s ω, closedAdd_singleton_zero]
      constructor
      · intro hx; exact Or.inl hx
      · rintro (hx | ⟨i, _⟩)
        · exact hx
        · exact Fin.elim0 i
    simp only [Closeds.coe_sup, NonemptyCloseds.coe_toCloseds, coe_closedAddCloseds]
    rw [← hΘt, ← htail_eq, hΘs]
    calc closure (⋃ j : ℕ, (M.lowerRiemannAumannSum ht (partTSeq j) ω : Set E))
        = closure (⋃ j : ℕ,
            (M.lowerRiemannAumannSum ht ((TimePartition.trivial s).concat (partTailSeq j)) ω :
              Set E)) := by
          simp only [hconcat_eq]
      _ = closure (⋃ j : ℕ,
            (closedAddSet (M.lowerRiemannAumannSum hs (TimePartition.trivial s) ω : Set E)
                (M.growthIntegral hst.le ω : Set E) ∪
              (M.lowerTailRiemannAumannSum hs ht (partTailSeq j) ω : Set E))) := by
          simp only [M.lowerRiemannAumannSum_concat hs ht hst (TimePartition.trivial s)
            (partTailSeq _) ω]
      _ = closure (closedAddSet (M.lowerRiemannAumannSum hs (TimePartition.trivial s) ω : Set E)
              (M.growthIntegral hst.le ω : Set E) ∪
            (⋃ j : ℕ, (M.lowerTailRiemannAumannSum hs ht (partTailSeq j) ω : Set E))) := by
          rw [Set.iUnion_union_distrib, Set.iUnion_const]
      _ = closedAddSet (M.lowerRiemannAumannSum hs (TimePartition.trivial s) ω : Set E)
              (M.growthIntegral hst.le ω : Set E) ∪
            closure (⋃ j : ℕ, (M.lowerTailRiemannAumannSum hs ht (partTailSeq j) ω : Set E)) := by
          rw [closure_union, (isClosed_closedAddSet _ _).closure_eq]
  · let partSSeq : ℕ → TimePartition t₀ s := fun j ↦ TimePartition.uniform hs_gt j
    have hmesh_s : Tendsto (fun j ↦ (partSSeq j).mesh) atTop (𝓝 0) :=
      TimePartition.tendsto_mesh_uniform hs_gt
    let partTSeq : ℕ → TimePartition t₀ t := fun j ↦ (partSSeq j).concat (partTailSeq j)
    have hmesh_t : Tendsto (fun j ↦ (partTSeq j).mesh) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ ↦ TimePartition.mesh_nonneg _)
        (fun j ↦ (partSSeq j).mesh_concat_le (partTailSeq j)) ?_
      simpa using hmesh_s.max hmesh_tail
    have hΘt := (M.geometricProcess_eq_iInter_and_closure_iUnion ⟨t, ht⟩ partTSeq hmesh_t ω).1
    have hΘs := (M.geometricProcess_eq_iInter_and_closure_iUnion ⟨s, hs⟩ partSSeq hmesh_s ω).1
    simp only [Closeds.coe_sup, NonemptyCloseds.coe_toCloseds, coe_closedAddCloseds]
    rw [← hΘt, ← hΘs, ← htail_eq]
    calc closure (⋃ j : ℕ, (M.lowerRiemannAumannSum ht (partTSeq j) ω : Set E))
        = closure (⋃ j : ℕ,
            (closedAddSet (M.lowerRiemannAumannSum hs (partSSeq j) ω : Set E)
                (M.growthIntegral hst.le ω : Set E) ∪
              (M.lowerTailRiemannAumannSum hs ht (partTailSeq j) ω : Set E))) := by
          simp only [partTSeq, M.lowerRiemannAumannSum_concat hs ht hst (partSSeq _)
            (partTailSeq _) ω]
      _ = closure ((⋃ j : ℕ,
              closedAddSet (M.lowerRiemannAumannSum hs (partSSeq j) ω : Set E)
                (M.growthIntegral hst.le ω : Set E)) ∪
            (⋃ j : ℕ, (M.lowerTailRiemannAumannSum hs ht (partTailSeq j) ω : Set E))) := by
          rw [Set.iUnion_union_distrib]
      _ = closure (⋃ j : ℕ,
              closedAddSet (M.lowerRiemannAumannSum hs (partSSeq j) ω : Set E)
                (M.growthIntegral hst.le ω : Set E)) ∪
            closure (⋃ j : ℕ, (M.lowerTailRiemannAumannSum hs ht (partTailSeq j) ω : Set E)) :=
          closure_union
      _ = closedAddSet (closure (⋃ j : ℕ, (M.lowerRiemannAumannSum hs (partSSeq j) ω : Set E)))
              (M.growthIntegral hst.le ω : Set E) ∪
            closure (⋃ j : ℕ, (M.lowerTailRiemannAumannSum hs ht (partTailSeq j) ω : Set E)) := by
          rw [← closedAddSet_iUnion_left, closedAddSet_closure_left]

/-- **Section 5 global representation**: For every $t \in (t_0, T]$ and $\omega \in \Omega$,
$$\Theta_t(\omega) = \left(B_{t_0}(\omega) \oplus \int_{t_0}^t G(\omega, \tau)\,d\tau\right)
  \cup N_{t_0, t}(\omega).$$ -/
theorem BirthGrowthModel.geometricProcess_eq_initial_closedAdd_union_tail
    (M : BirthGrowthModel E Ω t₀ T) (ω : Ω) {t : ℝ} (ht : t ∈ Icc t₀ T) (ht0 : t₀ < t) :
    (M.geometricProcess ω ⟨t, ht⟩).toCloseds =
      closedAddCloseds (M.B ω ⟨t₀, left_mem_Icc.mpr M.t₀_le_T⟩).toCloseds
          (M.growthIntegral ht.1 ω).toCloseds ⊔
        M.tailNucleationGrowth ω (left_mem_Icc.mpr M.t₀_le_T) ht := by
  have h := M.geometricProcess_eq_closedAdd_union_tail ω (left_mem_Icc.mpr M.t₀_le_T) ht ht0
  rwa [M.geometricProcess_initial ω] at h

/-- **Section 5 discrete-time growth increment** $G_{k+1}(\omega) := \int_{t_k}^{t_{k+1}}
G(\omega, \tau)\,d\tau$ along an increasing sequence of observation times $\{t_k\}_{k \in
\mathbb{N}}$. -/
noncomputable def BirthGrowthModel.discreteGrowth
    (M : BirthGrowthModel E Ω t₀ T) {grid : ℕ → Icc t₀ T} (hgrid : StrictMono grid)
    (ω : Ω) (k : ℕ) : NonemptyCloseds E :=
  M.growthIntegral (Subtype.mk_lt_mk.mp (hgrid (Nat.lt_succ_self k))).le ω

/-- **Section 5 discrete-time nucleation increment** $B_{k+1}(\omega) := N_{t_k, t_{k+1}}(\omega)$
along an increasing sequence of observation times $\{t_k\}_{k \in \mathbb{N}}$. -/
noncomputable def BirthGrowthModel.discreteNucleation
    (M : BirthGrowthModel E Ω t₀ T) (grid : ℕ → Icc t₀ T) (ω : Ω) (k : ℕ) : Closeds E :=
  M.tailNucleationGrowth ω (grid k).2 (grid (k + 1)).2

/-- **Section 5 discrete-time set-valued stochastic process**:
$$\Theta_0 = B_{t_0}, \qquad \Theta_{k+1} = (\Theta_k \oplus G_{k+1}) \cup B_{k+1}.$$ -/
noncomputable def BirthGrowthModel.discreteProcess
    (M : BirthGrowthModel E Ω t₀ T) {grid : ℕ → Icc t₀ T} (hgrid : StrictMono grid)
    (ω : Ω) : ℕ → Closeds E
  | 0 => (M.B ω ⟨t₀, left_mem_Icc.mpr M.t₀_le_T⟩).toCloseds
  | k + 1 =>
      closedAddCloseds (M.discreteProcess hgrid ω k) (M.discreteGrowth hgrid ω k).toCloseds ⊔
        M.discreteNucleation grid ω k

/-- **Section 5 discrete-time exactness theorem**: Along any strictly increasing observation
schedule $t_0 < t_1 < t_2 < \cdots \le T$, the discrete-time recursion $\Theta_k =
(\Theta_{k-1} \oplus G_k) \cup B_k$ reproduces the continuous-time geometric process
$\Theta_{t_k}(\omega)$ identically at every step $k \in \mathbb{N}$. -/
theorem BirthGrowthModel.discreteProcess_eq_geometricProcess
    (M : BirthGrowthModel E Ω t₀ T) {grid : ℕ → Icc t₀ T} (hgrid : StrictMono grid)
    (hgrid0 : grid 0 = ⟨t₀, left_mem_Icc.mpr M.t₀_le_T⟩) (ω : Ω) (k : ℕ) :
    M.discreteProcess hgrid ω k = (M.geometricProcess ω (grid k)).toCloseds := by
  induction k with
  | zero =>
    simp only [discreteProcess, hgrid0, geometricProcess_initial]
  | succ k ih =>
    simp only [discreteProcess, ih, discreteGrowth, discreteNucleation]
    exact (M.geometricProcess_eq_closedAdd_union_tail ω (grid k).2 (grid (k + 1)).2
      (Subtype.mk_lt_mk.mp (hgrid (Nat.lt_succ_self k)))).symm

end DiscreteTimeEvolution

/-! ### Special regimes: Boolean null-growth model and pure-growth model (Remark 4.10) -/

section SpecialRegimes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {Ω : Type*} {t₀ T : ℝ}

/-- **Remark 4.10 (Boolean / pure-nucleation regime)**: When the growth field vanishes
($G(\omega, \tau) = \{0\}$ for all $\tau \in [t_0, T]$), the geometric random process coincides
with the nucleation process $\Theta_t(\omega) = B_t(\omega)$ for every $t \in [t_0, T]$. -/
theorem BirthGrowthModel.geometricProcess_eq_B_of_nullGrowth
    (M : BirthGrowthModel E Ω t₀ T) (ω : Ω)
    (hnull : ∀ τ : Icc t₀ T, (M.G ω τ : Set E) = {0}) (t : Icc t₀ T) :
    M.geometricProcess ω t = M.B ω t := by
  have hG_zero : ∀ {a b : ℝ}, a ∈ Icc t₀ T → b ∈ Icc t₀ T → (hab : a ≤ b) →
      (M.growthIntegral hab ω : Set E) = {0} := by
    intro a b ha hb hab
    refine Subset.antisymm ?_ ?_
    · intro y hy
      rw [coe_growthIntegral, mem_intervalAumannIntegral_iff_intervalIntegral hab] at hy
      obtain ⟨g, _, hg_mem, rfl⟩ := hy
      have hg0 : EqOn g (fun _ ↦ (0 : E)) (uIcc a b) := fun τ hτ ↦ by
        rw [uIcc_of_le hab] at hτ
        have hτ_T : τ ∈ Icc t₀ T := ⟨ha.1.trans hτ.1, hτ.2.trans hb.2⟩
        have hmem : g τ ∈ M.growthSetReal ω τ := hg_mem τ hτ
        rw [BirthGrowthModel.growthSetReal_of_mem_Icc M ω hτ_T, hnull] at hmem
        exact Set.mem_singleton_iff.mp hmem
      rw [intervalIntegral.integral_congr hg0, intervalIntegral.integral_zero]
      exact Set.mem_singleton 0
    · rintro y rfl
      rw [coe_growthIntegral, mem_intervalAumannIntegral_iff_intervalIntegral hab]
      refine ⟨fun _ ↦ (0 : E), intervalIntegrable_const, fun τ hτ ↦ ?_,
        intervalIntegral.integral_zero⟩
      have hτ_T : τ ∈ Icc t₀ T := ⟨ha.1.trans hτ.1, hτ.2.trans hb.2⟩
      rw [BirthGrowthModel.growthSetReal_of_mem_Icc M ω hτ_T]
      exact M.zero_mem_G ω ⟨τ, hτ_T⟩
  have hS_eq : ∀ part : TimePartition t₀ (t : ℝ),
      (M.upperRiemannAumannSum t.2 part ω : Set E) = (M.B ω t : Set E) := by
    intro part
    have hstep : ∀ (k : ℕ) (hk : k < part.n + 1),
        (M.B ω ⟨t₀, left_mem_Icc.mpr M.t₀_le_T⟩ : Set E) ∪
          (⋃ (i : Fin part.n) (_ : i.1 < k),
            ((M.B ω ⟨part.pts i.succ, (part.mem_Icc i.succ).1,
                (part.mem_Icc i.succ).2.trans t.2.2⟩ : Set E) \
              interior (M.B ω ⟨part.pts i.castSucc, (part.mem_Icc i.castSucc).1,
                (part.mem_Icc i.castSucc).2.trans t.2.2⟩ : Set E))) =
        (M.B ω ⟨part.pts ⟨k, hk⟩, (part.mem_Icc ⟨k, hk⟩).1,
          (part.mem_Icc ⟨k, hk⟩).2.trans t.2.2⟩ : Set E) := by
      intro k
      induction k with
      | zero =>
        intro hk
        have h0 : (⟨part.pts ⟨0, hk⟩, (part.mem_Icc ⟨0, hk⟩).1,
            (part.mem_Icc ⟨0, hk⟩).2.trans t.2.2⟩ : Icc t₀ T) =
            ⟨t₀, left_mem_Icc.mpr M.t₀_le_T⟩ := Subtype.ext part.start_eq
        rw [h0]
        ext x
        simp only [Set.mem_union, Set.mem_iUnion, not_lt_zero]
        constructor
        · rintro (hx | ⟨_, h, _⟩)
          · exact hx
          · exact False.elim h
        · exact Or.inl
      | succ k ih =>
        intro hk
        have ihk := ih (Nat.lt_of_succ_lt hk)
        let ik : Fin part.n := ⟨k, Nat.lt_of_succ_lt_succ hk⟩
        have hsplit : (⋃ (i : Fin part.n) (_ : i.1 < k + 1),
            ((M.B ω ⟨part.pts i.succ, (part.mem_Icc i.succ).1,
                (part.mem_Icc i.succ).2.trans t.2.2⟩ : Set E) \
              interior (M.B ω ⟨part.pts i.castSucc, (part.mem_Icc i.castSucc).1,
                (part.mem_Icc i.castSucc).2.trans t.2.2⟩ : Set E))) =
            (⋃ (i : Fin part.n) (_ : i.1 < k),
              ((M.B ω ⟨part.pts i.succ, (part.mem_Icc i.succ).1,
                  (part.mem_Icc i.succ).2.trans t.2.2⟩ : Set E) \
                interior (M.B ω ⟨part.pts i.castSucc, (part.mem_Icc i.castSucc).1,
                  (part.mem_Icc i.castSucc).2.trans t.2.2⟩ : Set E))) ∪
            ((M.B ω ⟨part.pts ik.succ, (part.mem_Icc ik.succ).1,
                (part.mem_Icc ik.succ).2.trans t.2.2⟩ : Set E) \
              interior (M.B ω ⟨part.pts ik.castSucc, (part.mem_Icc ik.castSucc).1,
                (part.mem_Icc ik.castSucc).2.trans t.2.2⟩ : Set E)) := by
          ext x
          simp only [Set.mem_union, Set.mem_iUnion, Nat.lt_succ_iff_lt_or_eq]
          constructor
          · rintro ⟨i, hik | rfl, hx⟩
            · exact Or.inl ⟨i, hik, hx⟩
            · exact Or.inr hx
          · rintro (⟨i, hik, hx⟩ | hx)
            · exact ⟨i, Or.inl hik, hx⟩
            · exact ⟨ik, Or.inr rfl, hx⟩
        rw [hsplit, ← Set.union_assoc, ihk]
        have hmono_k : (M.B ω ⟨part.pts ⟨k, Nat.lt_of_succ_lt hk⟩,
            (part.mem_Icc ⟨k, Nat.lt_of_succ_lt hk⟩).1,
            (part.mem_Icc ⟨k, Nat.lt_of_succ_lt hk⟩).2.trans t.2.2⟩ : Set E) ⊆
            (M.B ω ⟨part.pts ⟨k + 1, hk⟩, (part.mem_Icc ⟨k + 1, hk⟩).1,
              (part.mem_Icc ⟨k + 1, hk⟩).2.trans t.2.2⟩ : Set E) :=
          M.B_mono ω (Subtype.mk_le_mk.mpr
            (part.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k))).le)
        ext x
        simp only [Set.mem_union, Set.mem_sdiff]
        constructor
        · rintro (hx | ⟨hx, _⟩)
          · exact hmono_k hx
          · exact hx
        · intro hx
          by_cases hx_int : x ∈ interior (M.B ω ⟨part.pts ik.castSucc,
              (part.mem_Icc ik.castSucc).1,
              (part.mem_Icc ik.castSucc).2.trans t.2.2⟩ : Set E)
          · exact Or.inl (interior_subset hx_int)
          · exact Or.inr ⟨hx, hx_int⟩
    have hlast := hstep part.n (Nat.lt_succ_self part.n)
    have ht_eq : (⟨part.pts ⟨part.n, Nat.lt_succ_self part.n⟩,
        (part.mem_Icc ⟨part.n, Nat.lt_succ_self part.n⟩).1,
        (part.mem_Icc ⟨part.n, Nat.lt_succ_self part.n⟩).2.trans t.2.2⟩ : Icc t₀ T) = t :=
      Subtype.ext part.end_eq
    rw [ht_eq] at hlast
    rw [coe_upperRiemannAumannSum, coe_closedAdd,
      hG_zero (left_mem_Icc.mpr M.t₀_le_T) t.2 t.2.1]
    simp only [Set.add_singleton, add_zero, Set.image_id', (M.B ω _).isClosed.closure_eq]
    rw [← hlast]
    congr 1
    ext x
    simp only [Set.mem_iUnion, coe_nucleationIncrement]
    constructor
    · rintro ⟨i, hi⟩
      have hi_mem : part.pts i.castSucc ∈ Icc t₀ T :=
        ⟨(part.mem_Icc i.castSucc).1, (part.mem_Icc i.castSucc).2.trans t.2.2⟩
      rw [closedAddSet_def, hG_zero hi_mem t.2 (part.mem_Icc i.castSucc).2] at hi
      simp only [Set.add_singleton, add_zero, Set.image_id'] at hi
      have hcl : IsClosed ((M.B ω ⟨part.pts i.succ, (part.mem_Icc i.succ).1,
          (part.mem_Icc i.succ).2.trans t.2.2⟩ : Set E) \
        interior (M.B ω ⟨part.pts i.castSucc, (part.mem_Icc i.castSucc).1,
          (part.mem_Icc i.castSucc).2.trans t.2.2⟩ : Set E)) :=
        (M.B ω _).isClosed.sdiff isOpen_interior
      rw [hcl.closure_eq] at hi
      exact ⟨i, i.2, hi⟩
    · rintro ⟨i, _, hi⟩
      refine ⟨i, ?_⟩
      have hi_mem : part.pts i.castSucc ∈ Icc t₀ T :=
        ⟨(part.mem_Icc i.castSucc).1, (part.mem_Icc i.castSucc).2.trans t.2.2⟩
      rw [closedAddSet_def, hG_zero hi_mem t.2 (part.mem_Icc i.castSucc).2]
      simp only [Set.add_singleton, add_zero, Set.image_id']
      exact subset_closure hi
  have hpart_ne : Nonempty (TimePartition t₀ (t : ℝ)) := by
    rcases eq_or_lt_of_le t.2.1 with ht0 | htgt
    · exact ⟨⟨0, fun _ ↦ t₀, fun i j hij ↦ absurd hij (by omega), rfl, ht0⟩⟩
    · exact ⟨TimePartition.uniform htgt 0⟩
  obtain ⟨part₀⟩ := hpart_ne
  apply NonemptyCloseds.ext
  rw [coe_geometricProcess]
  ext x
  simp only [Set.mem_iInter, hS_eq]
  exact ⟨fun h ↦ h part₀, fun hx _ ↦ hx⟩

/-- **Remark 4.10 (pure-growth regime)**: When no new nuclei appear after $t_0$
($B_t(\omega) = B_{t_0}(\omega)$ for all $t \in [t_0, T]$), the geometric random process evolves
purely by closed Minkowski addition with the Aumann integral of the growth field:
$$\Theta_t(\omega) = B_{t_0}(\omega) \oplus \int_{t_0}^t G(\omega, \tau)\,d\tau.$$ -/
theorem BirthGrowthModel.geometricProcess_eq_initial_closedAdd_of_constNucleation
    (M : BirthGrowthModel E Ω t₀ T) (ω : Ω)
    (hconst : ∀ t : Icc t₀ T, M.B ω t = M.B ω ⟨t₀, left_mem_Icc.mpr M.t₀_le_T⟩) (t : Icc t₀ T) :
    M.geometricProcess ω t =
      closedAdd (M.B ω ⟨t₀, left_mem_Icc.mpr M.t₀_le_T⟩) (M.growthIntegral t.2.1 ω) := by
  have hpart_ne : Nonempty (TimePartition t₀ (t : ℝ)) := by
    rcases eq_or_lt_of_le t.2.1 with ht0 | htgt
    · exact ⟨⟨0, fun _ ↦ t₀, fun i j hij ↦ absurd hij (by omega), rfl, ht0⟩⟩
    · exact ⟨TimePartition.uniform htgt 0⟩
  obtain ⟨part₀⟩ := hpart_ne
  apply NonemptyCloseds.ext
  rw [coe_geometricProcess]
  refine Subset.antisymm ?_ ?_
  · intro x hx
    rcases Set.mem_iInter.mp hx part₀ with hx0 | hxU
    · exact hx0
    · rw [Set.mem_iUnion] at hxU
      obtain ⟨i, hi⟩ := hxU
      have hΔ_sub : (M.nucleationIncrement t.2 ω part₀ i : Set E) ⊆
          (M.B ω ⟨t₀, left_mem_Icc.mpr M.t₀_le_T⟩ : Set E) := by
        rw [coe_nucleationIncrement, hconst]
        exact Set.sdiff_subset
      have hG_sub : (M.growthIntegral (part₀.mem_Icc i.castSucc).2 ω : Set E) ⊆
          (M.growthIntegral t.2.1 ω : Set E) :=
        M.growthIntegral_le_of_subinterval ω (part₀.mem_Icc i.castSucc).1
          (part₀.mem_Icc i.castSucc).2 le_rfl
      rw [coe_closedAdd]
      rw [closedAddSet_def] at hi
      refine closure_mono ?_ hi
      rintro _ ⟨u, hu, v, hv, rfl⟩
      exact ⟨u, hΔ_sub hu, v, hG_sub hv, rfl⟩
  · intro x hx
    exact Set.mem_iInter.mpr fun _ ↦ Or.inl hx

end SpecialRegimes

/-! ### Joint intended-domain non-vacuity witness on $\mathbb{R}$ -/

section IntendedDomainWitness

/-- Concrete non-degenerate `BirthGrowthModel ℝ Unit 0 1` with strictly growing nucleation
$B_t(()) = [0, t]$ and non-trivial interval growth $G((), \tau) = [0, 2]$, verifying that the
standing assumptions `(A-0)`–`(A-6)` are jointly consistent on a genuinely expanding
birth-and-growth process whose geometric process evaluates explicitly to
$\Theta_t(()) = [0, 2t]$. -/
theorem exists_nondegenerate_birthGrowthModel :
    ∃ M : BirthGrowthModel ℝ Unit 0 1,
      ∀ t : Icc (0 : ℝ) 1, (M.geometricProcess () t : Set ℝ) = Icc (0 : ℝ) (2 * t.1) := by
  let B₀ : Icc (0 : ℝ) 1 → NonemptyCloseds ℝ :=
    fun t ↦ ⟨⟨Icc (0 : ℝ) t.1, isClosed_Icc⟩, ⟨0, left_mem_Icc.mpr t.2.1⟩⟩
  let G₀ : Unit → Icc (0 : ℝ) 1 → NonemptyCloseds ℝ :=
    fun _ _ ↦ ⟨⟨Icc (0 : ℝ) 2, isClosed_Icc⟩, ⟨0, by norm_num⟩⟩
  let K₀ : NonemptyCloseds ℝ := ⟨⟨Icc (0 : ℝ) 2, isClosed_Icc⟩, ⟨0, by norm_num⟩⟩
  have hB_hdist : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      Metric.hausdorffDist (Icc (0 : ℝ) a) (Icc (0 : ℝ) b) ≤ |b - a| := by
    intro a b ha hb
    have hE : Metric.hausdorffEDist (Icc (0 : ℝ) a) (Icc (0 : ℝ) b) ≤
        ENNReal.ofReal |b - a| := by
      rw [Metric.hausdorffEDist_def]
      refine max_le (iSup₂_le fun x hx ↦ ?_) (iSup₂_le fun y hy ↦ ?_)
      · by_cases hxb : x ≤ b
        · rw [Metric.infEDist_zero_of_mem (⟨hx.1, hxb⟩ : x ∈ Icc (0 : ℝ) b)]
          exact zero_le
        · push Not at hxb
          have hb_mem : b ∈ Icc (0 : ℝ) b := right_mem_Icc.mpr hb
          refine (Metric.infEDist_le_edist_of_mem hb_mem).trans ?_
          rw [edist_dist, Real.dist_eq, abs_of_pos (sub_pos.mpr hxb)]
          refine ENNReal.ofReal_le_ofReal ?_
          have hxa := hx.2
          rw [abs_sub_comm]
          linarith [le_abs_self (a - b)]
      · by_cases hya : y ≤ a
        · rw [Metric.infEDist_zero_of_mem (⟨hy.1, hya⟩ : y ∈ Icc (0 : ℝ) a)]
          exact zero_le
        · push Not at hya
          have ha_mem : a ∈ Icc (0 : ℝ) a := right_mem_Icc.mpr ha
          refine (Metric.infEDist_le_edist_of_mem ha_mem).trans ?_
          rw [edist_dist, Real.dist_eq, abs_of_pos (sub_pos.mpr hya)]
          refine ENNReal.ofReal_le_ofReal ?_
          have hyb := hy.2
          linarith [le_abs_self (b - a)]
    rw [Metric.hausdorffDist]
    calc (Metric.hausdorffEDist (Icc (0 : ℝ) a) (Icc (0 : ℝ) b)).toReal
        ≤ (ENNReal.ofReal |b - a|).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hE
      _ = |b - a| := ENNReal.toReal_ofReal (abs_nonneg _)
  let M : BirthGrowthModel ℝ Unit 0 1 :=
    { mΩ := inferInstance
      ℱ := MeasureTheory.Filtration.const _ ⊤ le_top
      P := Measure.dirac ()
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
      isProbabilityMeasure := inferInstance
      isComplete := ⟨fun _ _ ↦ trivial⟩
      usual := ⟨⟨fun _ _ _ ↦ trivial⟩, fun _ _ ↦ trivial⟩
      B := fun _ t ↦ B₀ t
      B_adapted := fun _ _ _ ↦ trivial
      B_mono := fun _ {s t} hst ↦ Icc_subset_Icc_right (Subtype.mk_le_mk.mp hst)
      G := G₀
      zero_mem_G := fun _ _ ↦ ⟨le_rfl, by norm_num⟩
      G_convex := fun _ _ ↦ convex_Icc 0 2
      boundSet := K₀
      isBounded_boundSet := Metric.isBounded_Icc 0 2
      G_le_boundSet := fun _ _ ↦ Subset.rfl
      G_previsible := by
        have hconst : (Function.uncurry G₀) = fun _ : Unit × Icc (0 : ℝ) 1 ↦ K₀ := rfl
        rw [hconst]
        exact @measurable_const (NonemptyCloseds ℝ) (Unit × Icc (0 : ℝ) 1)
          (effrosMeasurableSpace ℝ) (previsibleRectMeasurableSpace _) K₀ }
  have hG_int : ∀ {a b : ℝ}, 0 ≤ a → b ≤ 1 → (hab : a ≤ b) →
      (M.growthIntegral hab () : Set ℝ) = Icc (0 : ℝ) (2 * (b - a)) := by
    intro a b ha hb hab
    refine Subset.antisymm ?_ ?_
    · intro y hy
      rw [BirthGrowthModel.coe_growthIntegral,
        mem_intervalAumannIntegral_iff_intervalIntegral hab] at hy
      obtain ⟨g, hg_int, hg_mem, rfl⟩ := hy
      refine ⟨?_, ?_⟩
      · have h0 : (∫ τ in a..b, (0 : ℝ)) ≤ ∫ τ in a..b, g τ :=
          intervalIntegral.integral_mono_on hab intervalIntegrable_const hg_int fun τ hτ ↦ by
            have hτ01 : τ ∈ Icc (0 : ℝ) 1 := ⟨ha.trans hτ.1, hτ.2.trans hb⟩
            have hmem := hg_mem τ hτ
            rw [BirthGrowthModel.growthSetReal_of_mem_Icc M () hτ01] at hmem
            exact (mem_Icc.mp hmem).1
        simpa using h0
      · have h2 : (∫ τ in a..b, g τ) ≤ ∫ τ in a..b, (2 : ℝ) :=
          intervalIntegral.integral_mono_on hab hg_int intervalIntegrable_const fun τ hτ ↦ by
            have hτ01 : τ ∈ Icc (0 : ℝ) 1 := ⟨ha.trans hτ.1, hτ.2.trans hb⟩
            have hmem := hg_mem τ hτ
            rw [BirthGrowthModel.growthSetReal_of_mem_Icc M () hτ01] at hmem
            exact (mem_Icc.mp hmem).2
        rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at h2
        exact h2
    · intro y hy
      rw [BirthGrowthModel.coe_growthIntegral,
        mem_intervalAumannIntegral_iff_intervalIntegral hab]
      rcases eq_or_lt_of_le hab with rfl | hlt
      · rw [sub_self, mul_zero, Icc_self, mem_singleton_iff] at hy
        subst hy
        refine ⟨0, intervalIntegrable_const, fun τ hτ ↦ ?_, intervalIntegral.integral_zero⟩
        have hτ01 : τ ∈ Icc (0 : ℝ) 1 := ⟨ha.trans hτ.1, hτ.2.trans hb⟩
        rw [BirthGrowthModel.growthSetReal_of_mem_Icc M () hτ01]
        exact ⟨le_rfl, by norm_num⟩
      · have hba_pos : 0 < b - a := sub_pos.mpr hlt
        refine ⟨fun _ ↦ y / (b - a), intervalIntegrable_const, fun τ hτ ↦ ?_, ?_⟩
        · have hτ01 : τ ∈ Icc (0 : ℝ) 1 := ⟨ha.trans hτ.1, hτ.2.trans hb⟩
          rw [BirthGrowthModel.growthSetReal_of_mem_Icc M () hτ01]
          exact ⟨div_nonneg hy.1 hba_pos.le, (div_le_iff₀ hba_pos).mpr hy.2⟩
        · rw [intervalIntegral.integral_const, smul_eq_mul,
            mul_div_cancel₀ _ hba_pos.ne']
  refine ⟨M, fun t ↦ ?_⟩
  have hinit_set : (closedAdd (M.B () ⟨0, left_mem_Icc.mpr zero_le_one⟩)
      (M.growthIntegral t.2.1 ()) : Set ℝ) = Icc (0 : ℝ) (2 * t.1) := by
    rw [coe_closedAdd, hG_int le_rfl t.2.2 t.2.1]
    have hB0 : (M.B () ⟨0, left_mem_Icc.mpr zero_le_one⟩ : Set ℝ) = {0} := by
      ext z; simp [M, B₀]
    rw [hB0, Set.singleton_add]
    simp [isClosed_Icc.closure_eq]
  refine Subset.antisymm ?_ ?_
  · rcases eq_or_lt_of_le t.2.1 with ht0 | htgt
    · have ht_eq : t = ⟨0, left_mem_Icc.mpr zero_le_one⟩ := Subtype.ext ht0.symm
      rw [ht_eq, M.geometricProcess_initial ()]
      simp [M, B₀]
    · intro x hx
      refine mem_Icc.mpr ⟨?_, ?_⟩
      · have htriv := Set.mem_iInter.mp hx (TimePartition.uniform htgt 0)
        rcases htriv with hx0 | hxU
        · rw [hinit_set] at hx0
          exact hx0.1
        · rw [Set.mem_iUnion] at hxU
          obtain ⟨i, hi⟩ := hxU
          let part0 := TimePartition.uniform htgt 0
          rw [closedAddSet_def, hG_int (part0.mem_Icc i.castSucc).1 t.2.2
            (part0.mem_Icc i.castSucc).2] at hi
          have hsub : ((M.nucleationIncrement t.2 () part0 i : Set ℝ) +
              Icc (0 : ℝ) (2 * (t.1 - part0.pts i.castSucc))) ⊆ Ici (0 : ℝ) := by
            rintro _ ⟨u, hu, v, hv, rfl⟩
            exact add_nonneg hu.1.1 hv.1
          exact (isClosed_Ici.closure_subset_iff.mpr hsub) hi
      · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        obtain ⟨j, hj⟩ :=
          ((tendsto_order.mp (TimePartition.tendsto_mesh_uniform htgt)).2 ε hε).exists
        have hUj := Set.mem_iInter.mp hx (TimePartition.uniform htgt j)
        rcases hUj with hx0 | hxU
        · rw [hinit_set] at hx0
          linarith [hx0.2]
        · rw [Set.mem_iUnion] at hxU
          obtain ⟨i, hi⟩ := hxU
          let part := TimePartition.uniform htgt j
          have hstep : part.pts i.succ - part.pts i.castSucc ≤ ε :=
            (part.step_le_mesh i).trans hj.le
          have hsub : ((M.nucleationIncrement t.2 () part i : Set ℝ) +
              (M.growthIntegral (part.mem_Icc i.castSucc).2 () : Set ℝ)) ⊆
              Iic (2 * t.1 + ε) := by
            rintro _ ⟨u, hu, v, hv, rfl⟩
            rw [hG_int (part.mem_Icc i.castSucc).1 t.2.2 (part.mem_Icc i.castSucc).2] at hv
            have hu_le : u ≤ (TimePartition.uniform htgt j).pts i.succ := hu.1.2
            have ha_nonneg : 0 ≤ (TimePartition.uniform htgt j).pts i.castSucc :=
              ((TimePartition.uniform htgt j).mem_Icc i.castSucc).1
            have hv2 : v ≤ 2 * (t.1 - (TimePartition.uniform htgt j).pts i.castSucc) :=
              (mem_Icc.mp hv).2
            have hstep' : (TimePartition.uniform htgt j).pts i.succ -
                (TimePartition.uniform htgt j).pts i.castSucc ≤ ε :=
              ((TimePartition.uniform htgt j).step_le_mesh i).trans hj.le
            calc u + v
                ≤ (TimePartition.uniform htgt j).pts i.succ +
                    2 * (t.1 - (TimePartition.uniform htgt j).pts i.castSucc) :=
                  add_le_add hu_le hv2
              _ = 2 * t.1 + ((TimePartition.uniform htgt j).pts i.succ -
                    (TimePartition.uniform htgt j).pts i.castSucc) -
                    (TimePartition.uniform htgt j).pts i.castSucc := by ring
              _ ≤ 2 * t.1 + ε := by linarith [hstep', ha_nonneg]
          exact (isClosed_Iic.closure_subset_iff.mpr hsub) hi
  · intro x hx
    rw [BirthGrowthModel.coe_geometricProcess]
    refine Set.mem_iInter.mpr fun part ↦ Or.inl ?_
    rw [hinit_set]
    exact hx

end IntendedDomainWitness

end Papers.arxiv_0805_3912

