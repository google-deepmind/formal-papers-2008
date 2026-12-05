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

public import Papers.arxiv_0805_3912.GrowthIntegral

/-!
# Time Partitions, Interval Monotonicity, and Riemann–Aumann Sums

Formalizes time-grid partitions, Lemma 4.2 (`\label{lem: int_i G < int_I G}`),
Equations (5)–(6) (`\label{eq: lower union}`, `\label{eq: upper union}`), and Proposition 4.1
(`\label{pro: sn and Sn are RACS}`) of Aletti, Bongiorno, and Capasso (`arXiv:0805.3912v1`),
proved under standard Lean axioms:

- **Time partitions & refinements**: `TimePartition`, `TimePartition.mesh`, `TimePartition.trivial`,
  `TimePartition.uniform`, `TimePartition.IsRefinement`, `TimePartition.ext_range`,
  `TimePartition.insertPoint`, `TimePartition.exists_commonRefinement`,
  `TimePartition.extendRight`, `TimePartition.exists_subPartition_of_lt`.
- **Interval monotonicity (Lemma 4.2)**: `setAumannIntegral_mono_of_zero_mem_ae`,
  `setAumannIntegral_nonemptyCloseds_mono_of_zero_mem_ae`,
  `intervalAumannIntegral_mono_of_zero_mem_ae`, `intervalAumannIntegral_mono_of_zero_mem`, and
  `BirthGrowthModel.growthIntegral_le_of_subinterval`.
- **Riemann–Aumann sums & RaCS measurability (Equations (5)–(6), Proposition 4.1)**:
  `BirthGrowthModel.nucleationIncrement`, `BirthGrowthModel.lowerRiemannAumannSum`,
  `BirthGrowthModel.upperRiemannAumannSum`, and their $\mathcal{F}_t$-adapted weak
  measurability.

## Source correspondence

- Source paper: `main.tex` (`arXiv:0805.3912v1`), Section 4 and
  Section 4.1: Equations (5)–(6), Proposition 4.1, and Lemma 4.2.
-/

@[expose] public section

namespace Papers.arxiv_0805_3912

open Filter MeasureTheory Metric Set Topology TopologicalSpace
open scoped ENNReal Pointwise

/-! ### Partitions of $[t_0, t]$ and mesh refinements -/

section TimePartitions

/-- A finite partition $P = (t_0 = \tau_0 < \tau_1 < \dots < \tau_n = t)$ of a compact interval
$[t_0, t] \subset \mathbb{R}$. -/
structure TimePartition (t₀ t : ℝ) where
  /-- Number of subintervals $n \ge 0$. -/
  n : ℕ
  /-- Strictly increasing grid nodes $\tau_0 < \dots < \tau_n$. -/
  pts : Fin (n + 1) → ℝ
  /-- Strict monotonicity of the grid nodes. -/
  strictMono : StrictMono pts
  /-- Left endpoint $\tau_0 = t_0$. -/
  start_eq : pts 0 = t₀
  /-- Right endpoint $\tau_n = t$. -/
  end_eq : pts (Fin.last n) = t

/-- Every partition of $[t_0, t]$ witnesses $t_0 \le t$. -/
theorem TimePartition.le_end {t₀ t : ℝ} (part : TimePartition t₀ t) : t₀ ≤ t :=
  calc t₀ = part.pts 0 := part.start_eq.symm
    _ ≤ part.pts (Fin.last part.n) := part.strictMono.monotone (Fin.zero_le _)
    _ = t := part.end_eq

/-- Every grid node of `part : TimePartition t₀ t` lies in $[t_0, t]$. -/
theorem TimePartition.mem_Icc {t₀ t : ℝ} (part : TimePartition t₀ t) (i : Fin (part.n + 1)) :
    part.pts i ∈ Icc t₀ t :=
  ⟨part.start_eq.symm.trans_le (part.strictMono.monotone (Fin.zero_le i)),
    (part.strictMono.monotone (Fin.le_last i)).trans_eq part.end_eq⟩

/-- Mesh $|P| = \max_{0 \le i < n} (\tau_{i+1} - \tau_i)$ of a partition (and $0$ when $n = 0$).
-/
def TimePartition.mesh {t₀ t : ℝ} (part : TimePartition t₀ t) : ℝ :=
  if h : 0 < part.n then
    Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, h⟩⟩)
      fun i : Fin part.n ↦ part.pts i.succ - part.pts i.castSucc
  else 0

/-- Definitional unfolding of `TimePartition.mesh`. -/
theorem TimePartition.mesh_def {t₀ t : ℝ} (part : TimePartition t₀ t) :
    part.mesh =
      if h : 0 < part.n then
        Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, h⟩⟩)
          fun i : Fin part.n ↦ part.pts i.succ - part.pts i.castSucc
      else 0 := rfl

/-- The mesh of any partition is nonnegative. -/
theorem TimePartition.mesh_nonneg {t₀ t : ℝ} (part : TimePartition t₀ t) : 0 ≤ part.mesh := by
  dsimp only [TimePartition.mesh]
  split_ifs with h
  · let i₀ : Fin part.n := ⟨0, h⟩
    have hstep : 0 ≤ part.pts i₀.succ - part.pts i₀.castSucc :=
      sub_nonneg.mpr (part.strictMono (Fin.castSucc_lt_succ (i := i₀))).le
    exact hstep.trans (Finset.le_sup' (fun i : Fin part.n ↦ part.pts i.succ - part.pts i.castSucc)
      (Finset.mem_univ i₀))
  · exact le_rfl

/-- Every subinterval length $\tau_{i+1} - \tau_i$ is bounded by `part.mesh`. -/
theorem TimePartition.step_le_mesh {t₀ t : ℝ} (part : TimePartition t₀ t) (i : Fin part.n) :
    part.pts i.succ - part.pts i.castSucc ≤ part.mesh := by
  simp only [TimePartition.mesh, i.pos, ↓reduceDIte]
  exact Finset.le_sup' (fun j : Fin part.n ↦ part.pts j.succ - part.pts j.castSucc)
    (Finset.mem_univ i)

/-- The trivial $0$-step partition of the degenerate interval $[t_0, t_0]$. -/
def TimePartition.trivial (t₀ : ℝ) : TimePartition t₀ t₀ where
  n := 0
  pts _ := t₀
  strictMono i j hij := absurd hij (not_lt.mpr (by omega))
  start_eq := rfl
  end_eq := rfl

@[simp]
theorem TimePartition.mesh_trivial (t₀ : ℝ) : (TimePartition.trivial t₀).mesh = 0 := rfl

/-- Uniform partition of $[t_0, t]$ ($t_0 < t$) into $m + 1$ equal subintervals. -/
noncomputable def TimePartition.uniform {t₀ t : ℝ} (ht₀t : t₀ < t) (m : ℕ) :
    TimePartition t₀ t where
  n := m + 1
  pts i := t₀ + (i : ℝ) / ((m : ℝ) + 1) * (t - t₀)
  strictMono i j hij := by
    have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hlen : 0 < t - t₀ := sub_pos.mpr ht₀t
    have hij' : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hij
    exact add_lt_add_right (mul_lt_mul_of_pos_right (div_lt_div_of_pos_right hij' hm) hlen) t₀
  start_eq := by simp
  end_eq := by
    have hm : ((m : ℝ) + 1) ≠ 0 := by positivity
    simp [div_self hm]

/-- The mesh of the uniform partition `TimePartition.uniform ht₀t m` is $(t - t_0)/(m + 1)$. -/
theorem TimePartition.mesh_uniform {t₀ t : ℝ} (ht₀t : t₀ < t) (m : ℕ) :
    (TimePartition.uniform ht₀t m).mesh = (t - t₀) / ((m : ℝ) + 1) := by
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  simp only [TimePartition.mesh, TimePartition.uniform, Nat.succ_pos, ↓reduceDIte]
  let f : Fin (m + 1) → ℝ := fun i ↦
    (t₀ + ((i.succ : ℕ) : ℝ) / ((m : ℝ) + 1) * (t - t₀)) -
      (t₀ + ((i.castSucc : ℕ) : ℝ) / ((m : ℝ) + 1) * (t - t₀))
  have hstep : ∀ i : Fin (m + 1), f i = (t - t₀) / ((m : ℝ) + 1) := by
    intro i
    dsimp only [f]
    simp only [Fin.val_succ, Fin.val_castSucc]
    push_cast
    ring
  change Finset.univ.sup' _ f = _
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le _ _ fun i _ ↦ (hstep i).le
  · exact (hstep ⟨0, Nat.succ_pos m⟩).ge.trans
      (Finset.le_sup' f (Finset.mem_univ (⟨0, Nat.succ_pos m⟩ : Fin (m + 1))))

/-- The uniform partitions form a refinement sequence with mesh tending to $0$. -/
theorem TimePartition.tendsto_mesh_uniform {t₀ t : ℝ} (ht₀t : t₀ < t) :
    Tendsto (fun m ↦ (TimePartition.uniform ht₀t m).mesh) atTop (𝓝 0) := by
  simp_rw [TimePartition.mesh_uniform]
  exact tendsto_const_nhds.div_atTop
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

/-- Partition $P'$ refines $P$ when every node of $P$ is a node of $P'$. -/
def TimePartition.IsRefinement {t₀ t : ℝ} (part part' : TimePartition t₀ t) : Prop :=
  Set.range part.pts ⊆ Set.range part'.pts

/-- Definitional unfolding of `TimePartition.IsRefinement`. -/
theorem TimePartition.IsRefinement_def {t₀ t : ℝ} (part part' : TimePartition t₀ t) :
    part.IsRefinement part' ↔ Set.range part.pts ⊆ Set.range part'.pts := Iff.rfl

theorem TimePartition.IsRefinement.refl {t₀ t : ℝ} (part : TimePartition t₀ t) :
    part.IsRefinement part := Subset.rfl

theorem TimePartition.IsRefinement.trans {t₀ t : ℝ} {part₁ part₂ part₃ : TimePartition t₀ t}
    (h₁₂ : part₁.IsRefinement part₂) (h₂₃ : part₂.IsRefinement part₃) :
    part₁.IsRefinement part₃ := Subset.trans h₁₂ h₂₃

/-- Two partitions with the same node set are equal. -/
theorem TimePartition.ext_range {t₀ t : ℝ} {part₁ part₂ : TimePartition t₀ t}
    (hrange : Set.range part₁.pts = Set.range part₂.pts) : part₁ = part₂ := by
  have hcard : part₁.n = part₂.n := by
    have h1 : (Finset.univ.image part₁.pts).card = part₁.n + 1 := by
      rw [Finset.card_image_of_injective _ part₁.strictMono.injective, Finset.card_fin]
    have h2 : (Finset.univ.image part₂.pts).card = part₂.n + 1 := by
      rw [Finset.card_image_of_injective _ part₂.strictMono.injective, Finset.card_fin]
    have heq_fin : Finset.univ.image part₁.pts = Finset.univ.image part₂.pts := by
      ext x; simpa using congr_arg (x ∈ ·) hrange
    have hcard_eq := congr_arg Finset.card heq_fin
    rw [h1, h2] at hcard_eq
    exact Nat.succ.inj hcard_eq
  rcases part₁ with ⟨n₁, pts₁, mono₁, s₁, e₁⟩
  rcases part₂ with ⟨n₂, pts₂, mono₂, s₂, e₂⟩
  dsimp only at hcard hrange
  subst hcard
  have hpts : pts₁ = pts₂ := by
    ext i
    have h1_le : ∀ j : Fin (n₁ + 1), pts₁ j ≤ pts₂ j := by
      intro j
      induction j using Fin.inductionOn with
      | zero => rw [s₁, s₂]
      | succ j ih =>
        have hmem : pts₂ j.succ ∈ Set.range pts₁ := hrange ▸ Set.mem_range_self j.succ
        obtain ⟨m, hm⟩ := hmem
        have hjm : j.castSucc < m := by
          rw [← mono₁.lt_iff_lt, hm]
          exact ih.trans_lt (mono₂ (Fin.castSucc_lt_succ (i := j)))
        have hjsucc : j.succ ≤ m := Fin.le_iff_val_le_val.mpr hjm
        rw [← hm]
        exact mono₁.monotone hjsucc
    have h2_le : ∀ j : Fin (n₁ + 1), pts₂ j ≤ pts₁ j := by
      intro j
      induction j using Fin.inductionOn with
      | zero => rw [s₁, s₂]
      | succ j ih =>
        have hmem : pts₁ j.succ ∈ Set.range pts₂ := hrange.symm ▸ Set.mem_range_self j.succ
        obtain ⟨m, hm⟩ := hmem
        have hjm : j.castSucc < m := by
          rw [← mono₂.lt_iff_lt, hm]
          exact ih.trans_lt (mono₁ (Fin.castSucc_lt_succ (i := j)))
        have hjsucc : j.succ ≤ m := Fin.le_iff_val_le_val.mpr hjm
        rw [← hm]
        exact mono₂.monotone hjsucc
    exact le_antisymm (h1_le i) (h2_le i)
  subst hpts
  rfl

/-- Inserting a single interior point `tbar ∈ Icc t₀ t \ Set.range part.pts` into `part`. -/
noncomputable def TimePartition.insertPoint {t₀ t : ℝ} (part : TimePartition t₀ t)
    {tbar : ℝ} (htbar_mem : tbar ∈ Icc t₀ t) (htbar_notMem : tbar ∉ Set.range part.pts) :
    Σ' (k : Fin part.n) (part' : TimePartition t₀ t) (hn : part'.n = part.n + 1),
      part.pts k.castSucc < tbar ∧ tbar < part.pts k.succ ∧
      Set.range part'.pts = insert tbar (Set.range part.pts) ∧
      (∀ j : Fin (part.n + 1), j.1 ≤ k.1 →
        part'.pts ⟨j.1, by rw [hn]; exact Nat.lt_succ_of_lt j.2⟩ = part.pts j) ∧
      part'.pts ⟨k.1 + 1, by rw [hn]; exact Nat.succ_lt_succ (Nat.lt_succ_of_lt k.2)⟩ = tbar ∧
      (∀ j : Fin (part.n + 1), k.1 < j.1 →
        part'.pts ⟨j.1 + 1, by rw [hn]; exact Nat.succ_lt_succ j.2⟩ = part.pts j) := by
  classical
  let S : Finset (Fin (part.n + 1)) := Finset.univ.filter fun j ↦ part.pts j < tbar
  have h0_mem : (0 : Fin (part.n + 1)) ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, part.start_eq]
    refine lt_of_le_of_ne htbar_mem.1 ?_
    intro heq
    exact htbar_notMem ⟨0, part.start_eq.trans heq⟩
  have hlast_notMem : Fin.last part.n ∉ S := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, part.end_eq, not_lt]
    exact htbar_mem.2
  have hS_pos : 0 < S.card := Finset.card_pos.mpr ⟨0, h0_mem⟩
  have hS_le : S.card ≤ part.n := by
    have hsub : S ⊆ Finset.univ.erase (Fin.last part.n) := fun j hj ↦
      Finset.mem_erase.mpr ⟨fun hlast ↦ hlast_notMem (hlast ▸ hj), Finset.mem_univ j⟩
    exact (Finset.card_le_card hsub).trans (by simp)
  let k : Fin part.n := ⟨S.card - 1, by omega⟩
  have hk_val : k.1 = S.card - 1 := rfl
  have hS_eq : S = Finset.univ.filter (fun j : Fin (part.n + 1) ↦ j.1 ≤ k.1) := by
    refine Finset.eq_of_subset_of_card_le (fun j hj ↦ ?_) ?_
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_contra hgt
      push Not at hgt
      have hsub_le : Finset.univ.filter (fun m : Fin (part.n + 1) ↦ m ≤ j) ⊆ S := by
        intro m hm
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
        exact (part.strictMono.monotone hm).trans_lt (Finset.mem_filter.mp hj).2
      have hcard_le : (Finset.univ.filter (fun m : Fin (part.n + 1) ↦ m ≤ j)).card ≤ S.card :=
        Finset.card_le_card hsub_le
      have hcard_eq : (Finset.univ.filter (fun m : Fin (part.n + 1) ↦ m ≤ j)).card = j.1 + 1 := by
        have himg : Finset.univ.filter (fun m : Fin (part.n + 1) ↦ m ≤ j) =
            (Finset.range (j.1 + 1)).attach.image
              (fun x ↦ (⟨x.1, by have := Finset.mem_range.mp x.2; omega⟩ : Fin (part.n + 1))) := by
          ext m
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, Finset.mem_image,
            Finset.mem_attach, Subtype.exists, Finset.mem_range]
          constructor
          · intro hm; exact ⟨m.1, Nat.lt_succ_of_le hm, Fin.ext rfl⟩
          · rintro ⟨a, ha, rfl⟩; exact Nat.lt_succ_iff.mp ha
        rw [himg, Finset.card_image_of_injective _ (fun a b h ↦ Subtype.ext (Fin.mk.inj h)),
          Finset.card_attach, Finset.card_range]
      omega
    · have hcard_rhs :
          (Finset.univ.filter (fun j : Fin (part.n + 1) ↦ j.1 ≤ k.1)).card = k.1 + 1 := by
        have himg : Finset.univ.filter (fun j : Fin (part.n + 1) ↦ j.1 ≤ k.1) =
            (Finset.range (k.1 + 1)).attach.image
              (fun x ↦ (⟨x.1, by have := Finset.mem_range.mp x.2; omega⟩ : Fin (part.n + 1))) := by
          ext m
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_attach, Subtype.exists, Finset.mem_range]
          constructor
          · intro hm; exact ⟨m.1, Nat.lt_succ_of_le hm, Fin.ext rfl⟩
          · rintro ⟨a, ha, rfl⟩; exact Nat.lt_succ_iff.mp ha
        rw [himg, Finset.card_image_of_injective _ (fun a b h ↦ Subtype.ext (Fin.mk.inj h)),
          Finset.card_attach, Finset.card_range]
      omega
  have hk_lt : part.pts k.castSucc < tbar := by
    have hk_mem : k.castSucc ∈ S := by rw [hS_eq]; simp
    exact (Finset.mem_filter.mp hk_mem).2
  have hk_gt : tbar < part.pts k.succ := by
    have hk_not : k.succ ∉ S := by rw [hS_eq]; simp
    have hle : tbar ≤ part.pts k.succ := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hk_not
      exact hk_not
    refine lt_of_le_of_ne hle ?_
    intro heq
    exact htbar_notMem ⟨k.succ, heq.symm⟩
  let pts' : Fin (part.n + 2) → ℝ := fun j ↦
    if h : j.1 ≤ k.1 then part.pts ⟨j.1, Nat.lt_succ_of_le (h.trans (Nat.le_of_lt k.2))⟩
    else if j.1 = k.1 + 1 then tbar
    else part.pts ⟨j.1 - 1, by omega⟩
  have hmono' : StrictMono pts' := by
    intro j₁ j₂ hlt
    have hlt' : j₁.1 < j₂.1 := hlt
    set kv : ℕ := k.1
    dsimp only [pts']
    split_ifs with h1 h2 h3 h4 h5
    · exact part.strictMono (Fin.mk_lt_mk.mpr hlt')
    · exact (part.strictMono.monotone (Fin.mk_le_mk.mpr h1)).trans_lt hk_lt
    · exact ((part.strictMono.monotone (Fin.mk_le_mk.mpr h1)).trans_lt hk_lt).trans
        (hk_gt.trans_le (part.strictMono.monotone (Fin.mk_le_mk.mpr (by omega))))
    · omega
    · omega
    · exact hk_gt.trans_le (part.strictMono.monotone (Fin.mk_le_mk.mpr (by omega)))
    · omega
    · omega
    · exact part.strictMono (Fin.mk_lt_mk.mpr (by omega))
  let part' : TimePartition t₀ t :=
    { n := part.n + 1
      pts := pts'
      strictMono := hmono'
      start_eq := by
        dsimp only [pts']
        simp only [Fin.val_zero, Nat.zero_le, ↓reduceDIte]
        exact part.start_eq
      end_eq := by
        dsimp only [pts', Fin.last]
        have hnot1 : ¬ (part.n + 1 ≤ k.1) := by omega
        have hnot2 : ¬ (part.n + 1 = k.1 + 1) := by omega
        simp only [hnot1, hnot2, ↓reduceDIte, ↓reduceIte, Nat.add_sub_cancel]
        exact part.end_eq }
  have hrange' : Set.range part'.pts = insert tbar (Set.range part.pts) := by
    ext x
    simp only [Set.mem_range, Set.mem_insert_iff]
    constructor
    · rintro ⟨j, rfl⟩
      dsimp only [part', pts']
      split_ifs with h1 h2
      · exact Or.inr ⟨_, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨_, rfl⟩
    · rintro (rfl | ⟨i, rfl⟩)
      · refine ⟨⟨k.1 + 1, Nat.succ_lt_succ (Nat.lt_succ_of_lt k.2)⟩, ?_⟩
        change pts' ⟨k.1 + 1, _⟩ = x
        dsimp only [pts']
        have hnot1 : ¬ (k.1 + 1 ≤ k.1) := by omega
        simp only [hnot1, ↓reduceDIte, ↓reduceIte]
      · by_cases hik : i.1 ≤ k.1
        · refine ⟨⟨i.1, Nat.lt_succ_of_lt i.2⟩, ?_⟩
          change pts' ⟨i.1, _⟩ = part.pts i
          dsimp only [pts']
          simp only [hik, ↓reduceDIte]
        · refine ⟨⟨i.1 + 1, Nat.succ_lt_succ i.2⟩, ?_⟩
          change pts' ⟨i.1 + 1, _⟩ = part.pts i
          dsimp only [pts']
          have hnot1 : ¬ (i.1 + 1 ≤ k.1) := by omega
          have hnot2 : ¬ (i.1 + 1 = k.1 + 1) := by omega
          simp only [hnot1, hnot2, ↓reduceDIte, ↓reduceIte, Nat.add_sub_cancel]
  refine ⟨k, part', rfl, hk_lt, hk_gt, hrange', ?_, ?_, ?_⟩
  · intro j hj
    change pts' ⟨j.1, _⟩ = part.pts j
    dsimp only [pts']
    simp only [hj, ↓reduceDIte]
  · change pts' ⟨k.1 + 1, _⟩ = tbar
    dsimp only [pts']
    have hnot1 : ¬ (k.1 + 1 ≤ k.1) := by omega
    simp only [hnot1, ↓reduceDIte, ↓reduceIte]
  · intro j hj
    change pts' ⟨j.1 + 1, _⟩ = part.pts j
    dsimp only [pts']
    have hnot1 : ¬ (j.1 + 1 ≤ k.1) := by omega
    have hnot2 : ¬ (j.1 + 1 = k.1 + 1) := by omega
    simp only [hnot1, hnot2, ↓reduceDIte, ↓reduceIte, Nat.add_sub_cancel]

/-- Any two partitions of $[t_0, t]$ admit a common refinement. -/
theorem TimePartition.exists_commonRefinement {t₀ t : ℝ} (part₁ part₂ : TimePartition t₀ t) :
    ∃ part : TimePartition t₀ t, part₁.IsRefinement part ∧ part₂.IsRefinement part := by
  classical
  suffices h : ∀ (m : ℕ) (part : TimePartition t₀ t),
      (Finset.univ.filter fun j : Fin (part₂.n + 1) ↦ part₂.pts j ∉ Set.range part.pts).card ≤ m →
      ∃ part' : TimePartition t₀ t, part.IsRefinement part' ∧ part₂.IsRefinement part' by
    exact h _ part₁ le_rfl
  intro m
  induction m with
  | zero =>
    intro part hm
    rw [Nat.le_zero, Finset.card_eq_zero] at hm
    refine ⟨part, TimePartition.IsRefinement.refl part, ?_⟩
    rintro _ ⟨j, rfl⟩
    by_contra hnot
    have hmem :
        j ∈ Finset.univ.filter fun i : Fin (part₂.n + 1) ↦ part₂.pts i ∉ Set.range part.pts := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hnot
    rw [hm] at hmem
    exact Finset.notMem_empty j hmem
  | succ m ih =>
    intro part hm
    by_cases hempty :
        (Finset.univ.filter fun j : Fin (part₂.n + 1) ↦ part₂.pts j ∉ Set.range part.pts) = ∅
    · refine ⟨part, TimePartition.IsRefinement.refl part, ?_⟩
      rintro _ ⟨j, rfl⟩
      by_contra hnot
      have hmem :
          j ∈ Finset.univ.filter fun i : Fin (part₂.n + 1) ↦ part₂.pts i ∉ Set.range part.pts := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact hnot
      rw [hempty] at hmem
      exact Finset.notMem_empty j hmem
    · obtain ⟨j₀, hj₀⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
      have hj₀_not : part₂.pts j₀ ∉ Set.range part.pts := (Finset.mem_filter.mp hj₀).2
      obtain ⟨_, part₁', _, _, _, hrange₁', _⟩ := part.insertPoint (part₂.mem_Icc j₀) hj₀_not
      have hsub_fin :
          (Finset.univ.filter fun j : Fin (part₂.n + 1) ↦ part₂.pts j ∉ Set.range part₁'.pts) ⊆
          (Finset.univ.filter fun j : Fin (part₂.n + 1) ↦
            part₂.pts j ∉ Set.range part.pts).erase j₀ := by
        intro j hj
        have hj_not : part₂.pts j ∉ Set.range part₁'.pts := (Finset.mem_filter.mp hj).2
        rw [hrange₁', Set.mem_insert_iff, not_or] at hj_not
        refine Finset.mem_erase.mpr ⟨fun heq ↦ hj_not.1 (heq ▸ rfl), ?_⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact hj_not.2
      have hcard_lt :
          (Finset.univ.filter fun j : Fin (part₂.n + 1) ↦
            part₂.pts j ∉ Set.range part₁'.pts).card ≤ m := by
        have h1 := Finset.card_le_card hsub_fin
        rw [Finset.card_erase_of_mem hj₀] at h1
        omega
      obtain ⟨part', hpart₁'_part', hpart₂_part'⟩ := ih part₁' hcard_lt
      refine ⟨part', ?_, hpart₂_part'⟩
      intro x hx
      exact hpart₁'_part' (hrange₁' ▸ Set.mem_insert_of_mem _ hx)

/-- Right-extending a partition `partS : TimePartition t₀ s` to $[t_0, t]$ ($s < t$) by appending
node $t$. -/
def TimePartition.extendRight {t₀ s t : ℝ} (partS : TimePartition t₀ s) (hst : s < t) :
    TimePartition t₀ t where
  n := partS.n + 1
  pts := Fin.snoc partS.pts t
  strictMono := by
    intro i j hij
    cases i using Fin.lastCases with
    | last => exact absurd hij (not_lt.mpr (Fin.le_last j))
    | cast i' =>
      cases j using Fin.lastCases with
      | last =>
        simp only [Fin.snoc_castSucc, Fin.snoc_last]
        exact (partS.end_eq ▸ partS.strictMono.monotone (Fin.le_last i')).trans_lt hst
      | cast j' =>
        simp only [Fin.snoc_castSucc]
        exact partS.strictMono (Fin.castSucc_lt_castSucc_iff.mp hij)
  start_eq := by
    have h0 : (0 : Fin (partS.n + 2)) = (0 : Fin (partS.n + 1)).castSucc := rfl
    rw [h0, Fin.snoc_castSucc, partS.start_eq]
  end_eq := Fin.snoc_last _ _

theorem TimePartition.range_extendRight {t₀ s t : ℝ} (partS : TimePartition t₀ s) (hst : s < t) :
    Set.range (partS.extendRight hst).pts = insert t (Set.range partS.pts) := by
  ext x
  simp only [Set.mem_range, Set.mem_insert_iff]
  constructor
  · rintro ⟨j, rfl⟩
    have hj_eq : (partS.extendRight hst).pts j =
        (Fin.snoc partS.pts t : Fin (partS.n + 2) → ℝ) ⟨j.1, j.2⟩ := rfl
    rw [hj_eq]
    set j0 : Fin (partS.n + 2) := ⟨j.1, j.2⟩
    cases j0 using Fin.lastCases with
    | last =>
      exact Or.inl (Fin.snoc_last (α := fun _ : Fin (partS.n + 2) ↦ ℝ) t partS.pts)
    | cast j' =>
      exact Or.inr ⟨j',
        (Fin.snoc_castSucc (α := fun _ : Fin (partS.n + 2) ↦ ℝ) t partS.pts j').symm⟩
  · rintro (rfl | ⟨j', rfl⟩)
    · exact ⟨Fin.last (partS.n + 1), by simp [TimePartition.extendRight, Fin.snoc_last]⟩
    · exact ⟨j'.castSucc, by simp [TimePartition.extendRight, Fin.snoc_castSucc]⟩

/-- Given any partition `partT : TimePartition t₀ t` and $t_0 \le s < t$, there exist a refinement
`partT'` of `partT` and a partition `partS : TimePartition t₀ s` with
`Set.range partS.pts ⊆ Set.range partT'.pts`. -/
theorem TimePartition.exists_subPartition_of_lt {t₀ s t : ℝ} (hs : t₀ ≤ s) (hst : s < t)
    (partT : TimePartition t₀ t) :
    ∃ (partT' : TimePartition t₀ t) (partS : TimePartition t₀ s),
      partT.IsRefinement partT' ∧ Set.range partS.pts ⊆ Set.range partT'.pts := by
  by_cases hs_mem : s ∈ Set.range partT.pts
  · obtain ⟨k, hk⟩ := hs_mem
    let partS : TimePartition t₀ s :=
      { n := k.1
        pts := fun j ↦ partT.pts ⟨j.1, Nat.lt_of_le_of_lt (Nat.le_of_lt_succ j.2) k.2⟩
        strictMono := fun i j hij ↦ partT.strictMono (Fin.mk_lt_mk.mpr hij)
        start_eq := partT.start_eq
        end_eq := hk }
    refine ⟨partT, partS, TimePartition.IsRefinement.refl partT, ?_⟩
    rintro _ ⟨j, rfl⟩
    exact ⟨⟨j.1, Nat.lt_of_le_of_lt (Nat.le_of_lt_succ j.2) k.2⟩, rfl⟩
  · set ins := partT.insertPoint ⟨hs, hst.le⟩ hs_mem
    let partT' := ins.2.1
    have hrange' : Set.range partT'.pts = insert s (Set.range partT.pts) := ins.2.2.2.2.2.1
    have hs_mem' : s ∈ Set.range partT'.pts := hrange' ▸ Set.mem_insert s _
    obtain ⟨k, hk⟩ := hs_mem'
    let partS : TimePartition t₀ s :=
      { n := k.1
        pts := fun j ↦ partT'.pts ⟨j.1, Nat.lt_of_le_of_lt (Nat.le_of_lt_succ j.2) k.2⟩
        strictMono := fun i j hij ↦ partT'.strictMono (Fin.mk_lt_mk.mpr hij)
        start_eq := partT'.start_eq
        end_eq := hk }
    refine ⟨partT', partS, ?_, ?_⟩
    · rw [TimePartition.IsRefinement, hrange']
      exact Set.subset_insert _ _
    · rintro _ ⟨j, rfl⟩
      exact ⟨⟨j.1, Nat.lt_of_le_of_lt (Nat.le_of_lt_succ j.2) k.2⟩, rfl⟩

end TimePartitions

/-! ### Monotonicity of the Aumann integral with respect to the time interval (Lemma 4.2) -/

section IntervalMonotonicity

/-- **Lemma 4.2 (general measurable-domain $\mu$-a.e. form)**: If $s_1 \subseteq s_2$, $s_1$ is
measurable, $X(\omega)$ is nonempty for all $\omega \in s_2$, and $0 \in X(\omega)$ for
$\mu$-almost every $\omega \in s_2$, then
$\int_{s_1} X\,d\mu \subseteq \int_{s_2} X\,d\mu$. -/
theorem setAumannIntegral_mono_of_zero_mem_ae {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure Ω} {X : Ω → Set E}
    {s₁ s₂ : Set Ω} (hs₁ : MeasurableSet s₁) (hsub : s₁ ⊆ s₂)
    (hne : ∀ ω ∈ s₂, (X ω).Nonempty)
    (hzero : ∀ᵐ ω ∂μ.restrict s₂, (0 : E) ∈ X ω) :
    setAumannIntegral X s₁ μ ⊆ setAumannIntegral X s₂ μ := by
  classical
  rintro y ⟨f, ⟨hf_int, hf_mem⟩, rfl⟩
  let g' : Ω → E := fun ω ↦
    if ω ∈ s₁ then f ω
    else if (0 : E) ∈ X ω then 0
    else if h : (X ω).Nonempty then h.some else 0
  have hcongr : g' =ᵐ[μ.restrict s₂] s₁.indicator f := by
    filter_upwards [hzero] with ω h0
    by_cases hω : ω ∈ s₁
    · simp [g', hω]
    · simp [g', hω, h0]
  have hind_int : IntegrableOn (s₁.indicator f) s₂ μ := by
    rw [integrableOn_indicator_iff hs₁.nullMeasurableSet, Set.inter_eq_left.mpr hsub]
    exact hf_int
  refine ⟨g', ⟨hind_int.congr hcongr.symm, fun ω hω ↦ ?_⟩, ?_⟩
  · dsimp only [g']
    split_ifs with h₁ h₀ hne'
    · exact hf_mem ω h₁
    · exact h₀
    · exact hne'.some_mem
    · exact absurd (hne ω hω) hne'
  · rw [integral_congr_ae hcongr, setIntegral_indicator hs₁, Set.inter_eq_right.mpr hsub]

/-- **Lemma 4.2 ($\mu_\lambda$-a.e. form for `NonemptyCloseds E` on arbitrary measurable
subdomains)**: If $X : \mathbb{R} \to \mathbb{F}(E)$ satisfies $0 \in X(\tau)$ for
$\mu_\lambda$-almost every $\tau \in I$ and $I_1 \subseteq I_2 \subseteq I$ with $I_1$ measurable
(in particular for any intervals $I_1 \subseteq I_2 \subseteq I$ in $\mathbb{R}$), then
$\int_{I_1} X(\tau)\,d\tau \subseteq \int_{I_2} X(\tau)\,d\tau$. -/
theorem setAumannIntegral_nonemptyCloseds_mono_of_zero_mem_ae {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {X : ℝ → NonemptyCloseds E} {I₁ I₂ I : Set ℝ}
    (hI₁ : MeasurableSet I₁) (h₁₂ : I₁ ⊆ I₂) (h₂ : I₂ ⊆ I)
    (hzero : ∀ᵐ τ ∂volume.restrict I, (0 : E) ∈ (X τ : Set E)) :
    setAumannIntegral (fun τ ↦ (X τ : Set E)) I₁ volume ⊆
      setAumannIntegral (fun τ ↦ (X τ : Set E)) I₂ volume :=
  setAumannIntegral_mono_of_zero_mem_ae hI₁ h₁₂ (fun τ _ ↦ (X τ).nonempty)
    (ae_restrict_of_ae_restrict_of_subset h₂ hzero)

/-- **Lemma 4.2 ($\mu_\lambda$-a.e. interval form for `NonemptyCloseds E`)**: If
$X : \mathbb{R} \to \mathbb{F}(E)$ satisfies $0 \in X(\tau)$ for $\mu_\lambda$-almost every
$\tau \in [a_2, b_2]$ and $[a_1, b_1] \subseteq [a_2, b_2]$, then
$\int_{a_1}^{b_1} X(\tau)\,d\tau \subseteq \int_{a_2}^{b_2} X(\tau)\,d\tau$. -/
theorem intervalAumannIntegral_mono_of_zero_mem_ae {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {X : ℝ → NonemptyCloseds E} {a₁ b₁ a₂ b₂ : ℝ}
    (ha : a₂ ≤ a₁) (hb : b₁ ≤ b₂)
    (hzero : ∀ᵐ τ ∂volume.restrict (Icc a₂ b₂), (0 : E) ∈ (X τ : Set E)) :
    intervalAumannIntegral (fun τ ↦ (X τ : Set E)) a₁ b₁ ⊆
      intervalAumannIntegral (fun τ ↦ (X τ : Set E)) a₂ b₂ :=
  setAumannIntegral_mono_of_zero_mem_ae measurableSet_Icc (Icc_subset_Icc ha hb)
    (fun τ _ ↦ (X τ).nonempty) hzero

/-- **Lemma 4.2 (pointwise form for general `Set E`-valued maps)**: If $0 \in X(\tau)$ for all
$\tau \in [a_2, b_2]$ and $[a_1, b_1] \subseteq [a_2, b_2]$, then
$\int_{a_1}^{b_1} X(\tau)\,d\tau \subseteq \int_{a_2}^{b_2} X(\tau)\,d\tau$. -/
theorem intervalAumannIntegral_mono_of_zero_mem {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {X : ℝ → Set E} {a₁ b₁ a₂ b₂ : ℝ}
    (ha : a₂ ≤ a₁) (hab₁ : a₁ ≤ b₁) (hb : b₁ ≤ b₂)
    (hzero : ∀ τ ∈ Icc a₂ b₂, (0 : E) ∈ X τ) :
    intervalAumannIntegral X a₁ b₁ ⊆ intervalAumannIntegral X a₂ b₂ := by
  classical
  have hab₂ : a₂ ≤ b₂ := ha.trans (hab₁.trans hb)
  intro y hy
  rw [mem_intervalAumannIntegral_iff_intervalIntegral hab₁] at hy
  rw [mem_intervalAumannIntegral_iff_intervalIntegral hab₂]
  obtain ⟨g, hg_int, hg_mem, rfl⟩ := hy
  let g' : ℝ → E := fun τ ↦ if τ ∈ Icc a₁ b₁ then g τ else 0
  have hae_a₁ : ∀ᵐ τ ∂volume, τ ≠ a₁ := ae_iff.mpr (by simp)
  have hg'_a₂a₁ : IntervalIntegrable g' volume a₂ a₁ := by
    refine IntervalIntegrable.zero.congr_ae ?_
    rw [uIoc_of_le ha]
    filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_le hae_a₁] with τ hτ hne
    have hlt : τ < a₁ := lt_of_le_of_ne hτ.2 hne
    simp [g', not_le.mpr hlt]
  have hg'_a₁b₁ : IntervalIntegrable g' volume a₁ b₁ := by
    refine hg_int.congr_ae ?_
    rw [uIoc_of_le hab₁]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
    simp [g', hτ.1.le, hτ.2]
  have hg'_b₁b₂ : IntervalIntegrable g' volume b₁ b₂ := by
    refine IntervalIntegrable.zero.congr_ae ?_
    rw [uIoc_of_le hb]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
    simp [g', not_le.mpr hτ.1]
  refine ⟨g', (hg'_a₂a₁.trans hg'_a₁b₁).trans hg'_b₁b₂, fun τ hτ ↦ ?_, ?_⟩
  · dsimp only [g']; split_ifs with hτ₁
    · exact hg_mem τ hτ₁
    · exact hzero τ hτ
  · rw [← intervalIntegral.integral_add_adjacent_intervals (hg'_a₂a₁.trans hg'_a₁b₁) hg'_b₁b₂,
      ← intervalIntegral.integral_add_adjacent_intervals hg'_a₂a₁ hg'_a₁b₁]
    have h1 : ∫ τ in a₂..a₁, g' τ = 0 := by
      rw [← intervalIntegral.integral_zero (a := a₂) (b := a₁) (μ := volume)]
      refine intervalIntegral.integral_congr_ae ?_
      rw [uIoc_of_le ha]
      filter_upwards [hae_a₁] with τ hne hτ
      have hlt : τ < a₁ := lt_of_le_of_ne hτ.2 hne
      simp [g', not_le.mpr hlt]
    have h2 : ∫ τ in a₁..b₁, g' τ = ∫ τ in a₁..b₁, g τ := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards with τ hτ
      rw [uIoc_of_le hab₁] at hτ
      simp [g', hτ.1.le, hτ.2]
    have h3 : ∫ τ in b₁..b₂, g' τ = 0 := by
      rw [← intervalIntegral.integral_zero (a := b₁) (b := b₂) (μ := volume)]
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards with τ hτ
      rw [uIoc_of_le hb] at hτ
      simp [g', not_le.mpr hτ.1]
    rw [h1, h2, h3, zero_add, add_zero]

/-- Specialization of Lemma 4.2 to `M.growthIntegral`: subinterval inclusion implies set
inclusion. -/
theorem BirthGrowthModel.growthIntegral_le_of_subinterval {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {Ω : Type*} {t₀ T : ℝ} (M : BirthGrowthModel E Ω t₀ T)
    (ω : Ω) {a₁ b₁ a₂ b₂ : ℝ} (ha : a₂ ≤ a₁) (hab₁ : a₁ ≤ b₁) (hb : b₁ ≤ b₂) :
    M.growthIntegral hab₁ ω ≤ M.growthIntegral (ha.trans (hab₁.trans hb)) ω :=
  intervalAumannIntegral_mono_of_zero_mem ha hab₁ hb fun τ _ ↦ M.zero_mem_growthSetReal ω τ

end IntervalMonotonicity

/-! ### Lower and upper Riemann–Aumann sums and RaCS measurability (Proposition 4.1) -/

section RiemannAumannSums

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {Ω : Type*} {t₀ T : ℝ}

/-- Nucleation increment $\Delta B_{t_{i+1}}(\omega) = B_{t_{i+1}}(\omega) \setminus
\mathrm{Int}(B_{t_i}(\omega))$ on the $i$-th subinterval $[\tau_i, \tau_{i+1}]$ of a partition
$P$ of $[t_0, t]$, valued in `Closeds E`. -/
def BirthGrowthModel.nucleationIncrement (M : BirthGrowthModel E Ω t₀ T)
    {t : ℝ} (ht : t ∈ Icc t₀ T) (ω : Ω) (part : TimePartition t₀ t) (i : Fin part.n) : Closeds E :=
  ⟨(M.B ω ⟨part.pts i.succ, (part.mem_Icc i.succ).1, (part.mem_Icc i.succ).2.trans ht.2⟩ : Set E) \
      interior (M.B ω ⟨part.pts i.castSucc, (part.mem_Icc i.castSucc).1,
        (part.mem_Icc i.castSucc).2.trans ht.2⟩ : Set E),
    (M.B ω _).isClosed.inter isOpen_interior.isClosed_compl⟩

@[simp]
theorem BirthGrowthModel.coe_nucleationIncrement (M : BirthGrowthModel E Ω t₀ T)
    {t : ℝ} (ht : t ∈ Icc t₀ T) (ω : Ω) (part : TimePartition t₀ t) (i : Fin part.n) :
    (M.nucleationIncrement ht ω part i : Set E) =
      (M.B ω ⟨part.pts i.succ, (part.mem_Icc i.succ).1,
        (part.mem_Icc i.succ).2.trans ht.2⟩ : Set E) \
        interior (M.B ω ⟨part.pts i.castSucc, (part.mem_Icc i.castSucc).1,
          (part.mem_Icc i.castSucc).2.trans ht.2⟩ : Set E) := rfl

/-- **Lower Riemann–Aumann sum** $s_P(t)(\omega)$ (Equation `(5)`):
$$s_P(t)(\omega) = \left(B_{t_0}(\omega) \oplus \int_{t_0}^t G(\omega, \tau)\,d\tau\right)
  \cup \bigcup_{i=0}^{n-1} \left(\Delta B_{t_{i+1}}(\omega) \oplus
  \int_{t_{i+1}}^t G(\omega, \tau)\,d\tau\right).$$ -/
noncomputable def BirthGrowthModel.lowerRiemannAumannSum (M : BirthGrowthModel E Ω t₀ T)
    {t : ℝ} (ht : t ∈ Icc t₀ T) (part : TimePartition t₀ t) (ω : Ω) : NonemptyCloseds E :=
  ⟨⟨(closedAdd (M.B ω ⟨t₀, left_mem_Icc.mpr M.t₀_le_T⟩) (M.growthIntegral ht.1 ω) : Set E) ∪
      ⋃ i : Fin part.n, closedAddSet (M.nucleationIncrement ht ω part i : Set E)
        (M.growthIntegral ((part.mem_Icc i.succ).2) ω : Set E),
    (closedAdd (M.B ω ⟨t₀, left_mem_Icc.mpr M.t₀_le_T⟩) (M.growthIntegral ht.1 ω)).isClosed.union
      (isClosed_iUnion_of_finite fun _ ↦ isClosed_closedAddSet _ _)⟩,
    (closedAdd (M.B ω ⟨t₀, left_mem_Icc.mpr M.t₀_le_T⟩) (M.growthIntegral ht.1 ω)).nonempty.inl⟩

@[simp]
theorem BirthGrowthModel.coe_lowerRiemannAumannSum (M : BirthGrowthModel E Ω t₀ T)
    {t : ℝ} (ht : t ∈ Icc t₀ T) (part : TimePartition t₀ t) (ω : Ω) :
    (M.lowerRiemannAumannSum ht part ω : Set E) =
      (closedAdd (M.B ω ⟨t₀, left_mem_Icc.mpr M.t₀_le_T⟩) (M.growthIntegral ht.1 ω) : Set E) ∪
        ⋃ i : Fin part.n, closedAddSet (M.nucleationIncrement ht ω part i : Set E)
          (M.growthIntegral ((part.mem_Icc i.succ).2) ω : Set E) := rfl

/-- **Upper Riemann–Aumann sum** $S_P(t)(\omega)$ (Equation `(6)`):
$$S_P(t)(\omega) = \left(B_{t_0}(\omega) \oplus \int_{t_0}^t G(\omega, \tau)\,d\tau\right)
  \cup \bigcup_{i=0}^{n-1} \left(\Delta B_{t_{i+1}}(\omega) \oplus
  \int_{t_i}^t G(\omega, \tau)\,d\tau\right).$$ -/
noncomputable def BirthGrowthModel.upperRiemannAumannSum (M : BirthGrowthModel E Ω t₀ T)
    {t : ℝ} (ht : t ∈ Icc t₀ T) (part : TimePartition t₀ t) (ω : Ω) : NonemptyCloseds E :=
  ⟨⟨(closedAdd (M.B ω ⟨t₀, left_mem_Icc.mpr M.t₀_le_T⟩) (M.growthIntegral ht.1 ω) : Set E) ∪
      ⋃ i : Fin part.n, closedAddSet (M.nucleationIncrement ht ω part i : Set E)
        (M.growthIntegral ((part.mem_Icc i.castSucc).2) ω : Set E),
    (closedAdd (M.B ω ⟨t₀, left_mem_Icc.mpr M.t₀_le_T⟩) (M.growthIntegral ht.1 ω)).isClosed.union
      (isClosed_iUnion_of_finite fun _ ↦ isClosed_closedAddSet _ _)⟩,
    (closedAdd (M.B ω ⟨t₀, left_mem_Icc.mpr M.t₀_le_T⟩) (M.growthIntegral ht.1 ω)).nonempty.inl⟩

@[simp]
theorem BirthGrowthModel.coe_upperRiemannAumannSum (M : BirthGrowthModel E Ω t₀ T)
    {t : ℝ} (ht : t ∈ Icc t₀ T) (part : TimePartition t₀ t) (ω : Ω) :
    (M.upperRiemannAumannSum ht part ω : Set E) =
      (closedAdd (M.B ω ⟨t₀, left_mem_Icc.mpr M.t₀_le_T⟩) (M.growthIntegral ht.1 ω) : Set E) ∪
        ⋃ i : Fin part.n, closedAddSet (M.nucleationIncrement ht ω part i : Set E)
          (M.growthIntegral ((part.mem_Icc i.castSucc).2) ω : Set E) := rfl

/-- Helper: under `SatisfiesUsualConditions`, the restriction of `M.P` to any filtration
$\sigma$-algebra `M.ℱ s` is a complete probability measure. -/
private lemma BirthGrowthModel.isComplete_trim_filtration (M : BirthGrowthModel E Ω t₀ T)
    (s : Icc t₀ T) :
    let _ : MeasurableSpace Ω := M.ℱ s
    (M.P.trim (M.ℱ.le s)).IsComplete := by
  let _ : MeasurableSpace Ω := M.ℱ s
  let _ : OrderBot (Icc t₀ T) := iccOrderBot M.t₀_le_T
  refine ⟨fun S hS ↦ ?_⟩
  have hPS : M.P S = 0 :=
    nonpos_iff_eq_zero.mp ((le_trim (M.ℱ.le s)).trans hS.le)
  exact M.usual.measurableSet_of_null_at s hPS

/-- **Proposition 4.1 (nucleation increments are adapted RaCS)**: For $t \in [t_0, T]$ and any
partition $P$ of $[t_0, t]$, each increment $\Delta B_{t_{i+1}}$ is $\mathcal{F}_t$-weakly
measurable. -/
theorem BirthGrowthModel.isWeaklyMeasurable_nucleationIncrement_adapted
    (M : BirthGrowthModel E Ω t₀ T) {t : ℝ} (ht : t ∈ Icc t₀ T)
    (part : TimePartition t₀ t) (i : Fin part.n) :
    @IsWeaklyMeasurableCloseds Ω E (M.ℱ ⟨t, ht⟩) _ (fun ω ↦ M.nucleationIncrement ht ω part i) := by
  have : SeparableSpace E := M.separableSpace_E
  have : PolishSpace E := inferInstance
  let _ : MeasurableSpace Ω := M.ℱ ⟨t, ht⟩
  let _ : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  let Pt : Measure Ω := M.P.trim (M.ℱ.le ⟨t, ht⟩)
  have : IsProbabilityMeasure Pt := by
    refine ⟨?_⟩
    rw [trim_measurableSet_eq (M.ℱ.le ⟨t, ht⟩) MeasurableSet.univ]
    exact M.isProbabilityMeasure.measure_univ
  have : Pt.IsComplete := M.isComplete_trim_filtration ⟨t, ht⟩
  let t_prev : Icc t₀ T := ⟨part.pts i.castSucc, (part.mem_Icc i.castSucc).1,
    (part.mem_Icc i.castSucc).2.trans ht.2⟩
  let t_curr : Icc t₀ T := ⟨part.pts i.succ, (part.mem_Icc i.succ).1,
    (part.mem_Icc i.succ).2.trans ht.2⟩
  have hB_curr : @IsWeaklyMeasurable Ω E (M.ℱ ⟨t, ht⟩) _ (fun ω ↦ M.B ω t_curr) := fun U hU ↦
    M.ℱ.mono (Subtype.mk_le_mk.mpr (part.mem_Icc i.succ).2) _ (M.B_adapted t_curr U hU)
  have hB_prev : @IsWeaklyMeasurable Ω E (M.ℱ ⟨t, ht⟩) _ (fun ω ↦ M.B ω t_prev) := fun U hU ↦
    M.ℱ.mono (Subtype.mk_le_mk.mpr (part.mem_Icc i.castSucc).2) _ (M.B_adapted t_prev U hU)
  have hcompl : @IsEffrosMeasurable Ω E (M.ℱ ⟨t, ht⟩) _
      (fun ω ↦ (interior (M.B ω t_prev : Set E))ᶜ) :=
    isEffrosMeasurable_compl_interior hB_prev
  exact isEffrosMeasurable_inter_of_isClosed Pt
    (fun ω ↦ (M.B ω t_curr).isClosed)
    (fun _ ↦ isOpen_interior.isClosed_compl)
    hB_curr hcompl

/-- **Proposition 4.1 (lower Riemann–Aumann sum is an adapted RaCS)**. -/
theorem BirthGrowthModel.isWeaklyMeasurable_lowerRiemannAumannSum_adapted
    (M : BirthGrowthModel E Ω t₀ T) {t : ℝ} (ht : t ∈ Icc t₀ T) (part : TimePartition t₀ t) :
    @IsWeaklyMeasurable Ω E (M.ℱ ⟨t, ht⟩) _ (M.lowerRiemannAumannSum ht part) := by
  have : SeparableSpace E := M.separableSpace_E
  let _ : MeasurableSpace Ω := M.ℱ ⟨t, ht⟩
  have hB0 : @IsWeaklyMeasurable Ω E (M.ℱ ⟨t, ht⟩) _
      (fun ω ↦ M.B ω ⟨t₀, left_mem_Icc.mpr M.t₀_le_T⟩) := fun U hU ↦
    M.ℱ.mono (Subtype.mk_le_mk.mpr ht.1) _
      (M.B_adapted ⟨t₀, left_mem_Icc.mpr M.t₀_le_T⟩ U hU)
  have hG0 : @IsWeaklyMeasurable Ω E (M.ℱ ⟨t, ht⟩) _ (M.growthIntegral ht.1) :=
    M.isWeaklyMeasurable_growthIntegral_adapted le_rfl ht.1 ht.2
  have hhead : @IsEffrosMeasurable Ω E (M.ℱ ⟨t, ht⟩) _
      (fun ω ↦ (closedAdd (M.B ω ⟨t₀, left_mem_Icc.mpr M.t₀_le_T⟩)
        (M.growthIntegral ht.1 ω) : Set E)) :=
    isEffrosMeasurable_closure_add hB0 hG0
  have htail : ∀ i : Fin part.n, @IsEffrosMeasurable Ω E (M.ℱ ⟨t, ht⟩) _
      (fun ω ↦ closedAddSet (M.nucleationIncrement ht ω part i : Set E)
        (M.growthIntegral ((part.mem_Icc i.succ).2) ω : Set E)) := by
    intro i
    exact isEffrosMeasurable_closure_add
      (M.isWeaklyMeasurable_nucleationIncrement_adapted ht part i)
      (M.isWeaklyMeasurable_growthIntegral_adapted (part.mem_Icc i.succ).1
        (part.mem_Icc i.succ).2 ht.2)
  intro U hU
  have heq : {ω | ((M.lowerRiemannAumannSum ht part ω : Set E) ∩ U).Nonempty} =
      {ω | ((closedAdd (M.B ω ⟨t₀, left_mem_Icc.mpr M.t₀_le_T⟩)
        (M.growthIntegral ht.1 ω) : Set E) ∩ U).Nonempty} ∪
        ⋃ i : Fin part.n, {ω | (closedAddSet (M.nucleationIncrement ht ω part i : Set E)
          (M.growthIntegral ((part.mem_Icc i.succ).2) ω : Set E) ∩ U).Nonempty} := by
    ext ω
    simp [coe_lowerRiemannAumannSum, Set.union_inter_distrib_right, Set.iUnion_inter]
  rw [SetValuedMap.preimage_def, heq]
  exact (hhead U hU).union (MeasurableSet.iUnion fun i ↦ htail i U hU)

/-- **Proposition 4.1 (lower Riemann–Aumann sum is an ambient RaCS)**. -/
theorem BirthGrowthModel.isWeaklyMeasurable_lowerRiemannAumannSum
    (M : BirthGrowthModel E Ω t₀ T) {t : ℝ} (ht : t ∈ Icc t₀ T) (part : TimePartition t₀ t) :
    @IsWeaklyMeasurable Ω E M.mΩ _ (M.lowerRiemannAumannSum ht part) := fun U hU ↦
  M.ℱ.le ⟨t, ht⟩ _ (M.isWeaklyMeasurable_lowerRiemannAumannSum_adapted ht part U hU)

/-- **Proposition 4.1 (upper Riemann–Aumann sum is an adapted RaCS)**. -/
theorem BirthGrowthModel.isWeaklyMeasurable_upperRiemannAumannSum_adapted
    (M : BirthGrowthModel E Ω t₀ T) {t : ℝ} (ht : t ∈ Icc t₀ T) (part : TimePartition t₀ t) :
    @IsWeaklyMeasurable Ω E (M.ℱ ⟨t, ht⟩) _ (M.upperRiemannAumannSum ht part) := by
  have : SeparableSpace E := M.separableSpace_E
  let _ : MeasurableSpace Ω := M.ℱ ⟨t, ht⟩
  have hB0 : @IsWeaklyMeasurable Ω E (M.ℱ ⟨t, ht⟩) _
      (fun ω ↦ M.B ω ⟨t₀, left_mem_Icc.mpr M.t₀_le_T⟩) := fun U hU ↦
    M.ℱ.mono (Subtype.mk_le_mk.mpr ht.1) _
      (M.B_adapted ⟨t₀, left_mem_Icc.mpr M.t₀_le_T⟩ U hU)
  have hG0 : @IsWeaklyMeasurable Ω E (M.ℱ ⟨t, ht⟩) _ (M.growthIntegral ht.1) :=
    M.isWeaklyMeasurable_growthIntegral_adapted le_rfl ht.1 ht.2
  have hhead : @IsEffrosMeasurable Ω E (M.ℱ ⟨t, ht⟩) _
      (fun ω ↦ (closedAdd (M.B ω ⟨t₀, left_mem_Icc.mpr M.t₀_le_T⟩)
        (M.growthIntegral ht.1 ω) : Set E)) :=
    isEffrosMeasurable_closure_add hB0 hG0
  have htail : ∀ i : Fin part.n, @IsEffrosMeasurable Ω E (M.ℱ ⟨t, ht⟩) _
      (fun ω ↦ closedAddSet (M.nucleationIncrement ht ω part i : Set E)
        (M.growthIntegral ((part.mem_Icc i.castSucc).2) ω : Set E)) := by
    intro i
    exact isEffrosMeasurable_closure_add
      (M.isWeaklyMeasurable_nucleationIncrement_adapted ht part i)
      (M.isWeaklyMeasurable_growthIntegral_adapted (part.mem_Icc i.castSucc).1
        (part.mem_Icc i.castSucc).2 ht.2)
  intro U hU
  have heq : {ω | ((M.upperRiemannAumannSum ht part ω : Set E) ∩ U).Nonempty} =
      {ω | ((closedAdd (M.B ω ⟨t₀, left_mem_Icc.mpr M.t₀_le_T⟩)
        (M.growthIntegral ht.1 ω) : Set E) ∩ U).Nonempty} ∪
        ⋃ i : Fin part.n, {ω | (closedAddSet (M.nucleationIncrement ht ω part i : Set E)
          (M.growthIntegral ((part.mem_Icc i.castSucc).2) ω : Set E) ∩ U).Nonempty} := by
    ext ω
    simp [coe_upperRiemannAumannSum, Set.union_inter_distrib_right, Set.iUnion_inter]
  rw [SetValuedMap.preimage_def, heq]
  exact (hhead U hU).union (MeasurableSet.iUnion fun i ↦ htail i U hU)

/-- **Proposition 4.1 (upper Riemann–Aumann sum is an ambient RaCS)**. -/
theorem BirthGrowthModel.isWeaklyMeasurable_upperRiemannAumannSum
    (M : BirthGrowthModel E Ω t₀ T) {t : ℝ} (ht : t ∈ Icc t₀ T) (part : TimePartition t₀ t) :
    @IsWeaklyMeasurable Ω E M.mΩ _ (M.upperRiemannAumannSum ht part) := fun U hU ↦
  M.ℱ.le ⟨t, ht⟩ _ (M.isWeaklyMeasurable_upperRiemannAumannSum_adapted ht part U hU)

end RiemannAumannSums

end Papers.arxiv_0805_3912
