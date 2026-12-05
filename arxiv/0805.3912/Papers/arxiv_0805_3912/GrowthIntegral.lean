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

public import Papers.arxiv_0805_3912.SupportIntegral

import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.LocallyConvex.Mazur
import TauCeti.Analysis.Normed.Module.WeakSpace.EberleinSmulian
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.Lp.UniformConvex
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Closedness, Measurability, and Additivity of the Growth Aumann Integral

Formalizes Theorem 3.2 and the interval additivity of the set-valued growth integral in Section 3
of Aletti, Bongiorno, and Capasso (`arXiv:0805.3912v1`), proved under standard Lean axioms:

- **Closedness in reflexive Banach spaces**:
  `BirthGrowthModel.isClosed_intervalAumannIntegral_G` (via weak compactness in $L^2([a, b])$,
  Mazur's lemma, and Eberlein–Šmulian in the reflexive space $E$).
- **Theorem 3.2**: `BirthGrowthModel.growthIntegral`,
  `BirthGrowthModel.growthIntegral_mem_boundedConvexCloseds`,
  `BirthGrowthModel.hausdorffNorm_growthIntegral_le`,
  `BirthGrowthModel.isWeaklyMeasurable_growthIntegral_adapted`, and
  `BirthGrowthModel.isWeaklyMeasurable_growthIntegral`.
- **Interval additivity**: `BirthGrowthModel.closedAdd_growthIntegral`.

## Main declarations

- `Papers.«arxiv-0805.3912».BirthGrowthModel.isClosed_intervalAumannIntegral_G`.
- `Papers.«arxiv-0805.3912».BirthGrowthModel.growthIntegral`,
  `Papers.«arxiv-0805.3912».BirthGrowthModel.growthIntegral_mem_boundedConvexCloseds`,
  `Papers.«arxiv-0805.3912».BirthGrowthModel.hausdorffNorm_growthIntegral_le`,
  `Papers.«arxiv-0805.3912».BirthGrowthModel.isWeaklyMeasurable_growthIntegral_adapted`,
  `Papers.«arxiv-0805.3912».BirthGrowthModel.isWeaklyMeasurable_growthIntegral`,
  `Papers.«arxiv-0805.3912».BirthGrowthModel.closedAdd_growthIntegral`.

## Source correspondence

- Source paper: `main.tex` (`arXiv:0805.3912v1`), Section 3
  (`\label{sec:growth_propert}`): Theorem 3.2 (`\label{teo: any lebesg-integral of G is RACS}`).
-/

@[expose] public section

namespace Papers.arxiv_0805_3912

open Filter MeasureTheory Metric Set Topology TopologicalSpace
open scoped ENNReal Pointwise

section GrowthIntegralProperties

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {Ω : Type*} {t₀ T : ℝ}

private theorem exists_lp_weak_diag_and_mazur {μ : Measure ℝ}
    (fLp : ℕ → ℕ → Lp ℝ 2 μ) (C_Lp : ℕ → ℝ) (hfLp_bound : ∀ m n, ‖fLp m n‖ ≤ C_Lp m) :
    ∃ (σ : ℕ → ℕ) (φ : ℕ → Lp ℝ 2 μ) (S : ℕ → Finset ℕ) (W : ℕ → ℕ → ℝ),
      StrictMono σ ∧
      (∀ k, ∀ i ∈ S k, k ≤ i ∧ 0 ≤ W k i) ∧
      (∀ k, ∑ i ∈ S k, W k i = 1) ∧
      (∀ k m, m ≤ k → ‖(∑ i ∈ S k, W k i • fLp m (σ i)) - φ m‖ < 1 / ((k : ℝ) + 1)) := by
  classical
  have hweak_seq : ∀ (m : ℕ) (u : ℕ → ℕ), StrictMono u →
      ∃ (φm : Lp ℝ 2 μ) (σ : ℕ → ℕ), StrictMono σ ∧
        Tendsto (fun k ↦ toWeakSpace ℝ (Lp ℝ 2 μ) (fLp m (u (σ k)))) atTop
          (𝓝 (toWeakSpace ℝ (Lp ℝ 2 μ) φm)) := by
    intro m u _
    have hrefl_H : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (Lp ℝ 2 μ)) :=
      MeasureTheory.Lp.surjective_inclusionInDoubleDual (𝕜 := ℝ) (E := ℝ) (p := 2) (μ := μ)
        (by norm_num) (by norm_num)
    have hcomp := TauCeti.isCompact_closure_toWeakSpace_iff.mp
      (TauCeti.isCompact_closure_toWeakSpace_of_isBounded hrefl_H
        (isBounded_iff_forall_norm_le.mpr
          ⟨C_Lp m, forall_mem_range.2 fun k ↦ hfLp_bound m (u k)⟩))
    exact hcomp (fun k ↦ fLp m (u k)) (fun k ↦ mem_range_self k)
  let diagStep : ℕ → Σ' (σ : ℕ → ℕ) (_ : StrictMono σ), Lp ℝ 2 μ :=
    Nat.rec
      (let h0 := hweak_seq 0 id strictMono_id
       ⟨Classical.choose (Classical.choose_spec h0),
        (Classical.choose_spec (Classical.choose_spec h0)).1,
        Classical.choose h0⟩)
      (fun m prev ↦
        let hm := hweak_seq (m + 1) prev.1 prev.2.1
        ⟨prev.1 ∘ Classical.choose (Classical.choose_spec hm),
         prev.2.1.comp (Classical.choose_spec (Classical.choose_spec hm)).1,
         Classical.choose hm⟩)
  have hdiag_sub : ∀ m k, ∃ j ≥ k, (diagStep (m + 1)).1 k = (diagStep m).1 j := by
    intro m k
    let hm := hweak_seq (m + 1) (diagStep m).1 (diagStep m).2.1
    let σm := Classical.choose (Classical.choose_spec hm)
    have hσm : StrictMono σm := (Classical.choose_spec (Classical.choose_spec hm)).1
    exact ⟨σm k, hσm.id_le k, rfl⟩
  have hdiag_le : ∀ {m₁ m₂ : ℕ}, m₁ ≤ m₂ → ∀ k, ∃ j ≥ k, (diagStep m₂).1 k = (diagStep m₁).1 j := by
    intro m₁ m₂ hm
    induction hm with
    | refl => intro k; exact ⟨k, le_rfl, rfl⟩
    | step _ ih =>
      intro k
      obtain ⟨j₁, hj₁, heq₁⟩ := hdiag_sub _ k
      obtain ⟨j₂, hj₂, heq₂⟩ := ih j₁
      exact ⟨j₂, hj₁.trans hj₂, heq₁.trans heq₂⟩
  let σ : ℕ → ℕ := fun k ↦ (diagStep k).1 k
  have hσ_mono : StrictMono σ := by
    refine strictMono_nat_of_lt_succ fun k ↦ ?_
    obtain ⟨j, hj, heq⟩ := hdiag_sub k (k + 1)
    dsimp only [σ]
    rw [heq]
    exact (diagStep k).2.1 (Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hj)
  have hσ_weak : ∀ m : ℕ, Tendsto (fun k ↦ toWeakSpace ℝ (Lp ℝ 2 μ) (fLp m (σ k))) atTop
      (𝓝 (toWeakSpace ℝ (Lp ℝ 2 μ) (diagStep m).2.2)) := by
    intro m
    have htend_m : Tendsto (fun k ↦ toWeakSpace ℝ (Lp ℝ 2 μ) (fLp m ((diagStep m).1 k))) atTop
        (𝓝 (toWeakSpace ℝ (Lp ℝ 2 μ) (diagStep m).2.2)) := by
      cases m with
      | zero =>
        exact (Classical.choose_spec (Classical.choose_spec (hweak_seq 0 id strictMono_id))).2
      | succ m' =>
        exact (Classical.choose_spec (Classical.choose_spec
          (hweak_seq (m' + 1) (diagStep m').1 (diagStep m').2.1))).2
    have htail : ∀ k ≥ m, ∃ j ≥ k, σ k = (diagStep m).1 j := fun k hk ↦ hdiag_le hk k
    choose j hj_ge hj_eq using fun k : {k : ℕ // m ≤ k} ↦ htail k.1 k.2
    rw [_root_.tendsto_nhds] at htend_m ⊢
    intro U hU hmem
    obtain ⟨N, hN⟩ := Filter.mem_atTop_sets.mp (htend_m U hU hmem)
    rw [Filter.mem_atTop_sets]
    refine ⟨max m N, fun k hk ↦ ?_⟩
    have hmk : m ≤ k := (le_max_left m N).trans hk
    have hjk : N ≤ j ⟨k, hmk⟩ := (le_max_right m N).trans (hk.trans (hj_ge ⟨k, hmk⟩))
    change toWeakSpace ℝ (Lp ℝ 2 μ) (fLp m (σ k)) ∈ U
    rw [hj_eq ⟨k, hmk⟩]
    exact hN (j ⟨k, hmk⟩) hjk
  have hmazur : ∀ k : ℕ, ∃ (s : Finset ℕ) (w : ℕ → ℝ),
      (∀ i ∈ s, k ≤ i ∧ 0 ≤ w i) ∧ (∑ i ∈ s, w i) = 1 ∧
      ∀ m ≤ k, ‖(∑ i ∈ s, w i • fLp m (σ i)) - (diagStep m).2.2‖ < 1 / ((k : ℝ) + 1) := by
    intro k
    let Hk := Fin (k + 1) → Lp ℝ 2 μ
    let u : ℕ → Hk := fun n m ↦ fLp m.1 (σ (k + n))
    let target : Hk := fun m ↦ (diagStep m.1).2.2
    have hu_weak :
        Tendsto (fun n ↦ toWeakSpace ℝ Hk (u n)) atTop (𝓝 (toWeakSpace ℝ Hk target)) := by
      rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
      intro Λ
      have hΛ_eq : ∀ x : Hk, Λ x = ∑ m : Fin (k + 1),
          (Λ.comp (ContinuousLinearMap.single ℝ (fun _ : Fin (k + 1) ↦ Lp ℝ 2 μ) m)) (x m) := by
        intro x
        simp only [ContinuousLinearMap.comp_apply, ← map_sum]
        congr 1
        exact (Finset.univ_sum_single x).symm
      simp only [hΛ_eq]
      have hsum_tendsto : ∀ s : Finset (Fin (k + 1)),
          Tendsto (fun n ↦ ∑ m ∈ s, (Λ.comp
            (ContinuousLinearMap.single ℝ (fun _ : Fin (k + 1) ↦ Lp ℝ 2 μ) m)) (u n m))
            atTop (𝓝 (∑ m ∈ s, (Λ.comp
              (ContinuousLinearMap.single ℝ (fun _ : Fin (k + 1) ↦ Lp ℝ 2 μ) m)) (target m))) := by
        intro s; induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          simp only [Finset.sum_insert ha]
          let Λa : StrongDual ℝ (Lp ℝ 2 μ) :=
            Λ.comp (ContinuousLinearMap.single ℝ (fun _ : Fin (k + 1) ↦ Lp ℝ 2 μ) a)
          have ha_tendsto : Tendsto (fun n ↦ Λa (u n a)) atTop (𝓝 (Λa (target a))) :=
            (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp (hσ_weak a.1) Λa).comp
              ((tendsto_add_atTop_nat k).congr fun n ↦ Nat.add_comm n k)
          exact ha_tendsto.add ih
      exact hsum_tendsto Finset.univ
    obtain ⟨s₀, w₀, hw₀_nn, hw₀_sum, hw₀_norm⟩ :=
      TauCeti.exists_sum_smul_mem_of_tendsto_weak hu_weak 0
        (Metric.ball_mem_nhds target (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1)))
    refine ⟨s₀.image (fun n ↦ k + n), fun i ↦ if k ≤ i then w₀ (i - k) else 0, ?_, ?_, ?_⟩
    · intro i hi
      rcases Finset.mem_image.mp hi with ⟨n, _, rfl⟩
      simp [hw₀_nn n ‹_›]
    · rw [Finset.sum_image (fun a _ b _ hab ↦ Nat.add_left_cancel hab)]
      simpa [Nat.add_sub_cancel_left] using hw₀_sum
    · intro m hm
      rw [Finset.sum_image (fun a _ b _ hab ↦ Nat.add_left_cancel hab)]
      have hcoord : (∑ x ∈ s₀, (if k ≤ k + x then w₀ (k + x - k) else 0) • fLp m (σ (k + x))) -
          (diagStep m).2.2 =
          ((∑ x ∈ s₀, w₀ x • u x) - target) ⟨m, Nat.lt_succ_of_le hm⟩ := by
        rw [Pi.sub_apply, Finset.sum_apply]
        congr 1
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Pi.smul_apply, ite_eq_left_iff.mpr (fun h ↦ absurd (Nat.le_add_right k x) h),
          Nat.add_sub_cancel_left]
      have hw₀_norm' : ‖(∑ x ∈ s₀, w₀ x • u x) - target‖ < 1 / ((k : ℝ) + 1) := by
        simpa only [zero_add, Metric.mem_ball, dist_eq_norm] using hw₀_norm
      have hpi : ‖((∑ x ∈ s₀, w₀ x • u x) - target) ⟨m, Nat.lt_succ_of_le hm⟩‖ ≤
          ‖(∑ x ∈ s₀, w₀ x • u x) - target‖ :=
        norm_le_pi_norm ((∑ x ∈ s₀, w₀ x • u x) - target) ⟨m, Nat.lt_succ_of_le hm⟩
      rw [hcoord]
      exact hpi.trans_lt hw₀_norm'
  choose S W hW_prop hW_sum hW_norm using hmazur
  exact ⟨σ, fun m ↦ (diagStep m).2.2, S, W, hσ_mono, hW_prop, hW_sum, hW_norm⟩

/-- **Closedness of the interval Aumann integral in a reflexive Banach space** (Theorem 3.2):
for $a \le b$ and $\omega \in \Omega$, `intervalAumannIntegral (M.growthSetReal ω) a b` is closed in
$E$. -/
theorem BirthGrowthModel.isClosed_intervalAumannIntegral_G (M : BirthGrowthModel E Ω t₀ T)
    (ω : Ω) {a b : ℝ} (hab : a ≤ b) :
    IsClosed (intervalAumannIntegral (M.growthSetReal ω) a b) := by
  classical
  have : SeparableSpace E := M.separableSpace_E
  have : SecondCountableTopology E := UniformSpace.secondCountable_of_separable E
  have : SeparableSpace (StrongDual ℝ E) := M.sep_dual
  rw [← isSeqClosed_iff_isClosed]
  intro y_seq y hy_mem hy_lim
  have hy_sel : ∀ n : ℕ, ∃ g : ℝ → E,
      IntervalIntegrable g volume a b ∧ (∀ τ ∈ Icc a b, g τ ∈ M.growthSetReal ω τ) ∧
        (∫ τ in a..b, g τ) = y_seq n := fun n ↦
    (mem_intervalAumannIntegral_iff_intervalIntegral hab).mp (hy_mem n)
  choose g hg_int hg_mem hg_eq using hy_sel
  let R : ℝ := hausdorffNorm (M.boundSet : Set E)
  have hR0 : 0 ≤ R := hausdorffNorm_nonneg _
  have hg_norm : ∀ n τ, τ ∈ Icc a b → ‖g n τ‖ ≤ R := fun n τ hτ ↦
    (norm_le_hausdorffNorm (M.isBounded_growthSetReal ω τ) (hg_mem n τ hτ)).trans
      (M.hausdorffNorm_growthSetReal_le ω τ)
  let μ : Measure ℝ := volume.restrict (Icc a b)
  have : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  obtain ⟨ψ, hψ_dense⟩ := TopologicalSpace.exists_dense_seq (StrongDual ℝ E)
  have hf_memLp : ∀ (m n : ℕ), MemLp (fun τ : ℝ ↦ ψ m (g n τ)) 2 μ := fun m n ↦ by
    have hg_on : IntegrableOn (g n) (Icc a b) volume :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp (hg_int n)
    refine MemLp.of_bound ((ψ m).continuous.comp_aestronglyMeasurable hg_on.aestronglyMeasurable)
      (‖ψ m‖ * R) (ae_restrict_of_forall_mem measurableSet_Icc fun τ hτ ↦ ?_)
    rw [Real.norm_eq_abs]
    exact ((ψ m).le_opNorm (g n τ)).trans
      (mul_le_mul_of_nonneg_left (hg_norm n τ hτ) (norm_nonneg _))
  let fLp : ℕ → ℕ → Lp ℝ 2 μ := fun m n ↦ (hf_memLp m n).toLp (fun τ ↦ ψ m (g n τ))
  let C_Lp : ℕ → ℝ := fun m ↦ volume.real (Icc a b) ^ (2 : ℝ)⁻¹ * (‖ψ m‖ * R)
  have hfLp_bound : ∀ (m n : ℕ), ‖fLp m n‖ ≤ C_Lp m := fun m n ↦ by
    refine (hf_memLp m n).norm_toLp_le_measureReal_rpow_mul (by norm_num) measure_Icc_lt_top.ne
      (ae_restrict_of_forall_mem measurableSet_Icc fun τ hτ ↦ ?_)
    rw [Real.norm_eq_abs]
    exact ((ψ m).le_opNorm (g n τ)).trans
      (mul_le_mul_of_nonneg_left (hg_norm n τ hτ) (norm_nonneg _))
  obtain ⟨σ, φ_lim, S, W, hσ_mono, hW_prop, hW_sum, hW_norm⟩ :=
    exists_lp_weak_diag_and_mazur fLp C_Lp hfLp_bound
  let gtilde : ℕ → ℝ → E := fun k τ ↦ ∑ i ∈ S k, W k i • g (σ i) τ
  have hgtilde_mem : ∀ k τ, τ ∈ Icc a b → gtilde k τ ∈ M.growthSetReal ω τ := by
    intro k τ hτ
    exact (M.convex_growthSetReal ω τ).sum_mem (fun i hi ↦ (hW_prop k i hi).2) (hW_sum k)
      (fun i _ ↦ hg_mem (σ i) τ hτ)
  have hgtilde_int : ∀ k, IntervalIntegrable (gtilde k) volume a b := by
    intro k
    have hsum_fn : (∑ i ∈ S k, fun τ ↦ W k i • g (σ i) τ) = gtilde k :=
      funext fun τ ↦ Finset.sum_apply τ (S k) _
    rw [← hsum_fn]
    exact IntervalIntegrable.sum (S k) fun i _ ↦ (hg_int (σ i)).smul (W k i)
  have hgtilde_lim : Tendsto (fun k ↦ ∫ τ in a..b, gtilde k τ) atTop (𝓝 y) := by
    rw [Metric.tendsto_atTop] at hy_lim ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hy_lim ε hε
    refine ⟨N, fun k hk ↦ ?_⟩
    have hint_eq : (∫ τ in a..b, gtilde k τ) = ∑ i ∈ S k, W k i • y_seq (σ i) := by
      dsimp only [gtilde]
      have hsum_int : ∀ s : Finset ℕ,
          (∫ τ in a..b, ∑ i ∈ s, W k i • g (σ i) τ) = ∑ i ∈ s, W k i • y_seq (σ i) := by
        intro s; induction s using Finset.induction_on with
        | empty => simp
        | insert a' s ha' ih =>
          have hfn : (fun τ ↦ ∑ i ∈ insert a' s, W k i • g (σ i) τ) =
              fun τ ↦ W k a' • g (σ a') τ + (∑ i ∈ s, fun τ ↦ W k i • g (σ i) τ) τ :=
            funext fun τ ↦ by rw [Finset.sum_insert ha', Finset.sum_apply]
          rw [hfn, Finset.sum_insert ha',
            intervalIntegral.integral_add
              (f := fun τ ↦ W k a' • g (σ a') τ) (g := ∑ i ∈ s, fun τ ↦ W k i • g (σ i) τ)
              ((hg_int (σ a')).smul (W k a'))
              (IntervalIntegrable.sum s fun i _ ↦ (hg_int (σ i)).smul (W k i)),
            intervalIntegral.integral_smul, hg_eq]
          congr 1
          simpa only [Finset.sum_apply] using ih
      exact hsum_int (S k)
    have hdiff_eq : (∑ i ∈ S k, W k i • y_seq (σ i)) - y =
        ∑ i ∈ S k, W k i • (y_seq (σ i) - y) := by
      calc (∑ i ∈ S k, W k i • y_seq (σ i)) - y
          = (∑ i ∈ S k, W k i • y_seq (σ i)) - ∑ i ∈ S k, W k i • y := by
              rw [← Finset.sum_smul, hW_sum k, one_smul]
        _ = ∑ i ∈ S k, (W k i • y_seq (σ i) - W k i • y) := (Finset.sum_sub_distrib _ _).symm
        _ = ∑ i ∈ S k, W k i • (y_seq (σ i) - y) :=
              Finset.sum_congr rfl fun i _ ↦ (smul_sub _ _ _).symm
    rw [hint_eq, dist_eq_norm, hdiff_eq]
    refine (norm_sum_le (S k) _).trans_lt ?_
    calc ∑ i ∈ S k, ‖W k i • (y_seq (σ i) - y)‖
        = ∑ i ∈ S k, W k i * dist (y_seq (σ i)) y := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [norm_smul, Real.norm_of_nonneg (hW_prop k i hi).2, dist_eq_norm]
      _ < ∑ i ∈ S k, W k i * ε := by
          by_cases hSne : (S k).Nonempty
          · have hle_all : ∀ i ∈ S k, W k i * dist (y_seq (σ i)) y ≤ W k i * ε := fun i hi ↦
              mul_le_mul_of_nonneg_left (hN (σ i) (hk.trans ((hW_prop k i hi).1.trans
                (hσ_mono.id_le i)))).le (hW_prop k i hi).2
            have hlt_some : ∃ i ∈ S k, W k i * dist (y_seq (σ i)) y < W k i * ε := by
              have hnotall : ¬ ∀ i ∈ S k, W k i = 0 := fun hall ↦ by
                have : (∑ i ∈ S k, W k i) = 0 := Finset.sum_eq_zero hall
                linarith [hW_sum k]
              push Not at hnotall
              obtain ⟨i₁, hi₁, hwi₁⟩ := hnotall
              have hw_pos : 0 < W k i₁ := lt_of_le_of_ne (hW_prop k i₁ hi₁).2 (Ne.symm hwi₁)
              exact ⟨i₁, hi₁, mul_lt_mul_of_pos_left
                (hN (σ i₁) (hk.trans ((hW_prop k i₁ hi₁).1.trans (hσ_mono.id_le i₁)))) hw_pos⟩
            exact Finset.sum_lt_sum hle_all hlt_some
          · rw [Finset.not_nonempty_iff_eq_empty] at hSne
            have := hW_sum k
            simp [hSne] at this
      _ = (∑ i ∈ S k, W k i) * ε := (Finset.sum_mul _ _ _).symm
      _ = ε := by rw [hW_sum k, one_mul]
  -- L² convergence of ψ m (gtilde k τ) to (diagStep m).2.2
  have hgtilde_memLp : ∀ (m k : ℕ), MemLp (fun τ ↦ ψ m (gtilde k τ)) 2 μ := fun m k ↦
    MemLp.of_bound
      ((ψ m).continuous.comp_aestronglyMeasurable
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp
          (hgtilde_int k)).aestronglyMeasurable)
      (‖ψ m‖ * R) (ae_restrict_of_forall_mem measurableSet_Icc fun τ hτ ↦ by
        rw [Real.norm_eq_abs]
        exact ((ψ m).le_opNorm _).trans (mul_le_mul_of_nonneg_left
          ((norm_le_hausdorffNorm (M.isBounded_growthSetReal ω τ) (hgtilde_mem k τ hτ)).trans
            (M.hausdorffNorm_growthSetReal_le ω τ))
          (norm_nonneg _)))
  have hψ_lp_tendsto : ∀ m : ℕ,
      Tendsto (fun k ↦ (hgtilde_memLp m k).toLp (fun τ ↦ ψ m (gtilde k τ)))
        atTop (𝓝 (φ_lim m)) := by
    intro m
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (max (m : ℝ) ε⁻¹)
    refine ⟨N, fun k hk ↦ ?_⟩
    have hmk : m ≤ k := (Nat.le_of_lt (by exact_mod_cast (le_max_left _ _).trans_lt hN)).trans hk
    have hLp_eq : (hgtilde_memLp m k).toLp (fun τ ↦ ψ m (gtilde k τ)) =
        ∑ i ∈ S k, W k i • fLp m (σ i) := by
      ext1
      refine Filter.EventuallyEq.trans (MemLp.coeFn_toLp (hgtilde_memLp m k)) ?_
      have hsum_ae : (⇑(∑ i ∈ S k, W k i • fLp m (σ i)) : ℝ → ℝ) =ᵐ[μ]
          fun τ ↦ ∑ i ∈ S k, W k i * (fLp m (σ i) : ℝ → ℝ) τ := by
        induction (S k) using Finset.induction_on with
        | empty =>
          exact (Lp.coeFn_zero ℝ 2 μ).trans (Eventually.of_forall fun τ ↦ by simp)
        | insert a s ha ih =>
          rw [Finset.sum_insert ha]
          refine (Lp.coeFn_add (W k a • fLp m (σ a)) (∑ i ∈ s, W k i • fLp m (σ i))).trans ?_
          filter_upwards [Lp.coeFn_smul (W k a) (fLp m (σ a)), ih] with τ hsmul hrest
          rw [Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul, hrest, Finset.sum_insert ha]
      have hpoint : (fun τ ↦ ψ m (gtilde k τ)) =ᵐ[μ]
          fun τ ↦ ∑ i ∈ S k, W k i * (fLp m (σ i) : ℝ → ℝ) τ := by
        simp only [gtilde, map_sum, map_smul, smul_eq_mul]
        induction (S k) using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          filter_upwards [MemLp.coeFn_toLp (hf_memLp m (σ a)), ih] with τ ha_ae ih_ae
          rw [Finset.sum_insert ha, Finset.sum_insert ha]
          dsimp only [fLp]
          rw [ha_ae, ih_ae]
      exact hpoint.trans hsum_ae.symm
    rw [dist_eq_norm, hLp_eq]
    calc ‖(∑ i ∈ S k, W k i • fLp m (σ i)) - φ_lim m‖
        < 1 / ((k : ℝ) + 1) := hW_norm k m hmk
      _ ≤ 1 / ((N : ℝ) + 1) := by gcongr
      _ < ε := by
        have hNpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
        rw [div_lt_iff₀ hNpos]
        have hεinv : ε⁻¹ < (N : ℝ) := (le_max_right _ _).trans_lt hN
        have h1 : 1 < ε * (N : ℝ) := (inv_lt_iff_one_lt_mul₀' hε).mp hεinv
        linarith
  -- Diagonalize a.e. convergence across all m : ℕ
  have hae_sub : ∀ (m : ℕ) (u : ℕ → ℕ), StrictMono u →
      ∃ ρ : ℕ → ℕ, StrictMono ρ ∧
        ∀ᵐ τ ∂μ, Tendsto (fun k ↦ ψ m (gtilde (u (ρ k)) τ)) atTop
          (𝓝 ((φ_lim m : ℝ → ℝ) τ)) := by
    intro m u hu
    have hcomp := (hψ_lp_tendsto m).comp hu.tendsto_atTop
    obtain ⟨ρ, hρ_mono, hae⟩ :=
      (MeasureTheory.tendstoInMeasure_of_tendsto_Lp hcomp).exists_seq_tendsto_ae
    refine ⟨ρ, hρ_mono, ?_⟩
    have hall_ae : ∀ k : ℕ,
        (((hgtilde_memLp m (u (ρ k))).toLp (fun t ↦ ψ m (gtilde (u (ρ k)) t))) : ℝ → ℝ) =ᵐ[μ]
          fun t ↦ ψ m (gtilde (u (ρ k)) t) :=
      fun k ↦ MemLp.coeFn_toLp (hgtilde_memLp m (u (ρ k)))
    filter_upwards [hae, ae_all_iff.mpr hall_ae] with τ hτ hcoek
    exact hτ.congr hcoek
  let diagAE : ℕ → Σ' (ρ : ℕ → ℕ), StrictMono ρ :=
    Nat.rec
      (let h0 := hae_sub 0 id strictMono_id
       ⟨Classical.choose h0, (Classical.choose_spec h0).1⟩)
      (fun m prev ↦
        let hm := hae_sub (m + 1) prev.1 prev.2
        ⟨prev.1 ∘ Classical.choose hm, prev.2.comp (Classical.choose_spec hm).1⟩)
  have hdiagAE_sub : ∀ m k, ∃ j ≥ k, (diagAE (m + 1)).1 k = (diagAE m).1 j := by
    intro m k
    let hm := hae_sub (m + 1) (diagAE m).1 (diagAE m).2
    exact ⟨Classical.choose hm k, (Classical.choose_spec hm).1.id_le k, rfl⟩
  have hdiagAE_le : ∀ {m₁ m₂ : ℕ}, m₁ ≤ m₂ → ∀ k, ∃ j ≥ k, (diagAE m₂).1 k = (diagAE m₁).1 j := by
    intro m₁ m₂ hm
    induction hm with
    | refl => intro k; exact ⟨k, le_rfl, rfl⟩
    | step _ ih =>
      intro k
      obtain ⟨j₁, hj₁, heq₁⟩ := hdiagAE_sub _ k
      obtain ⟨j₂, hj₂, heq₂⟩ := ih j₁
      exact ⟨j₂, hj₁.trans hj₂, heq₁.trans heq₂⟩
  let ρ : ℕ → ℕ := fun k ↦ (diagAE k).1 k
  have hρ_mono : StrictMono ρ := by
    refine strictMono_nat_of_lt_succ fun k ↦ ?_
    obtain ⟨j, hj, heq⟩ := hdiagAE_sub k (k + 1)
    dsimp only [ρ]
    rw [heq]
    exact (diagAE k).2 (Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hj)
  have hρ_ae : ∀ m : ℕ, ∀ᵐ τ ∂μ,
      Tendsto (fun k ↦ ψ m (gtilde (ρ k) τ)) atTop (𝓝 ((φ_lim m : ℝ → ℝ) τ)) := by
    intro m
    have hae_m : ∀ᵐ τ ∂μ, Tendsto (fun k ↦ ψ m (gtilde ((diagAE m).1 k) τ)) atTop
        (𝓝 ((φ_lim m : ℝ → ℝ) τ)) := by
      cases m with
      | zero => exact (Classical.choose_spec (hae_sub 0 id strictMono_id)).2
      | succ m' => exact (Classical.choose_spec (hae_sub (m' + 1) (diagAE m').1 (diagAE m').2)).2
    have htail : ∀ k ≥ m, ∃ j ≥ k, ρ k = (diagAE m).1 j := fun k hk ↦ hdiagAE_le hk k
    choose j hj_ge hj_eq using fun k : {k : ℕ // m ≤ k} ↦ htail k.1 k.2
    filter_upwards [hae_m] with τ hτ
    rw [_root_.tendsto_nhds] at hτ ⊢
    intro U hU hmem
    obtain ⟨N, hN⟩ := Filter.mem_atTop_sets.mp (hτ U hU hmem)
    rw [Filter.mem_atTop_sets]
    refine ⟨max m N, fun k hk ↦ ?_⟩
    have hmk : m ≤ k := (le_max_left m N).trans hk
    have hjk : N ≤ j ⟨k, hmk⟩ := (le_max_right m N).trans (hk.trans (hj_ge ⟨k, hmk⟩))
    change ψ m (gtilde (ρ k) τ) ∈ U
    rw [hj_eq ⟨k, hmk⟩]
    exact hN (j ⟨k, hmk⟩) hjk
  -- Extract pointwise weak limit selector in reflexive E via Eberlein–Šmulian + Mazur
  have hgood_ae : ∀ᵐ τ ∂μ, τ ∈ Icc a b ∧
      ∃ x ∈ M.growthSetReal ω τ, ∀ m : ℕ, ψ m x = (φ_lim m : ℝ → ℝ) τ := by
    have hIcc_ae : ∀ᵐ τ ∂μ, τ ∈ Icc a b := ae_restrict_mem measurableSet_Icc
    filter_upwards [hIcc_ae, ae_all_iff.mpr hρ_ae] with τ hτ hconv
    have hbdd_set := M.isBounded_growthSetReal ω τ
    obtain ⟨x, η, hη_mono, hx_weak⟩ :=
      (TauCeti.isCompact_closure_toWeakSpace_iff.mp
        (TauCeti.isCompact_closure_toWeakSpace_of_isBounded M.refl_E hbdd_set))
        (fun k ↦ gtilde (ρ k) τ) (fun k ↦ hgtilde_mem (ρ k) τ hτ)
    refine ⟨hτ, x, (M.convex_growthSetReal ω τ).mem_of_tendsto_weak (M.isClosed_growthSetReal ω τ)
      (fun k ↦ hgtilde_mem (ρ (η k)) τ hτ) hx_weak, fun m ↦ ?_⟩
    have hψ_weak : Tendsto (fun k ↦ ψ m (gtilde (ρ (η k)) τ)) atTop (𝓝 (ψ m x)) :=
      (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hx_weak) (ψ m)
    exact tendsto_nhds_unique hψ_weak ((hconv m).comp hη_mono.tendsto_atTop)
  let P_good : ℝ → Prop := fun τ ↦ τ ∈ Icc a b ∧
    ∃ x ∈ M.growthSetReal ω τ, ∀ m : ℕ, ψ m x = (φ_lim m : ℝ → ℝ) τ
  let g_lim : ℝ → E := fun τ ↦ if h : P_good τ then h.2.choose else 0
  have hg_lim_mem : ∀ τ ∈ Icc a b, g_lim τ ∈ M.growthSetReal ω τ := by
    intro τ _
    dsimp only [g_lim]; split_ifs with h
    · exact h.2.choose_spec.1
    · exact M.zero_mem_growthSetReal ω τ
  have hg_lim_psi : ∀ m : ℕ, (fun τ ↦ ψ m (g_lim τ)) =ᵐ[μ] (φ_lim m : ℝ → ℝ) := by
    intro m
    filter_upwards [hgood_ae] with τ hτ
    have hPg : P_good τ := hτ
    simp only [g_lim, hPg, ↓reduceDIte]
    exact hPg.2.choose_spec.2 m
  have hg_lim_ae_meas : AEStronglyMeasurable g_lim μ := by
    have : SecondCountableTopology E := UniformSpace.secondCountable_of_separable E
    let _ : MeasurableSpace E := borel E
    have : BorelSpace E := ⟨rfl⟩
    let S_null : Set ℝ := ⋃ m : ℕ, {τ | ψ m (g_lim τ) ≠ (φ_lim m : ℝ → ℝ) τ}
    have hS_null : μ S_null = 0 :=
      measure_iUnion_null fun m ↦ ae_iff.mp (hg_lim_psi m)
    obtain ⟨N₀, hN₀_sub, hN₀_meas, hN₀_vol⟩ := exists_measurable_superset_of_null hS_null
    let g₀ : ℝ → E := fun τ ↦ if τ ∈ N₀ then 0 else g_lim τ
    have hg₀_ae : g_lim =ᵐ[μ] g₀ := by
      filter_upwards [compl_mem_ae_iff.mpr hN₀_vol] with τ hτ
      have hτ' : τ ∉ N₀ := hτ
      simp only [g₀, hτ', ↓reduceIte]
    have hg₀_dual : ∀ φ : StrongDual ℝ E, Measurable (fun τ ↦ φ (g₀ τ)) := by
      intro φ
      have h_eq_on : ∀ m : ℕ, (fun τ ↦ ψ m (g₀ τ)) =
          fun τ ↦ if τ ∈ N₀ then 0 else (φ_lim m : ℝ → ℝ) τ := by
        intro m; ext τ; dsimp only [g₀]; split_ifs with h
        · simp
        · by_contra hne
          exact h (hN₀_sub (mem_iUnion.mpr ⟨m, hne⟩))
      have hψm_meas : ∀ m : ℕ, Measurable (fun τ ↦ ψ m (g₀ τ)) := fun m ↦ by
        rw [h_eq_on m]
        exact Measurable.ite hN₀_meas measurable_const
          (MeasureTheory.Lp.stronglyMeasurable (φ_lim m)).measurable
      have hex_n : ∀ k : ℕ, ∃ n : ℕ, dist φ (ψ n) < 1 / ((k : ℝ) + 1) := fun k ↦
        hψ_dense.exists_dist_lt φ
          (div_pos zero_lt_one (add_pos_of_nonneg_of_pos (Nat.cast_nonneg k) zero_lt_one))
      choose n hn using hex_n
      refine measurable_of_tendsto_metrizable (fun k ↦ hψm_meas (n k))
        (tendsto_pi_nhds.mpr fun τ ↦ ?_)
      rw [tendsto_iff_dist_tendsto_zero]
      have hbd : ∀ k : ℕ, dist (ψ (n k) (g₀ τ)) (φ (g₀ τ)) ≤
          (1 / ((k : ℝ) + 1)) * ‖g₀ τ‖ := fun k ↦ by
        rw [Real.dist_eq]
        calc |ψ (n k) (g₀ τ) - φ (g₀ τ)| = |(ψ (n k) - φ) (g₀ τ)| := rfl
          _ ≤ ‖ψ (n k) - φ‖ * ‖g₀ τ‖ := (ψ (n k) - φ).le_opNorm _
          _ ≤ (1 / ((k : ℝ) + 1)) * ‖g₀ τ‖ :=
            mul_le_mul_of_nonneg_right
              (by rw [norm_sub_rev, ← dist_eq_norm]; exact (hn k).le) (norm_nonneg _)
      exact squeeze_zero (fun _ ↦ dist_nonneg) hbd
        (by simpa using tendsto_one_div_add_atTop_nhds_zero_nat.mul_const ‖g₀ τ‖)
    exact (stronglyMeasurable_of_forall_strongDual hg₀_dual).aestronglyMeasurable.congr hg₀_ae.symm
  have hg_lim_int : IntervalIntegrable g_lim volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    refine Integrable.mono' (integrableOn_const (hs := measure_Icc_lt_top.ne) (C := R))
      hg_lim_ae_meas (ae_restrict_of_forall_mem measurableSet_Icc fun τ hτ ↦ ?_)
    exact (norm_le_hausdorffNorm (M.isBounded_growthSetReal ω τ) (hg_lim_mem τ hτ)).trans
      (M.hausdorffNorm_growthSetReal_le ω τ)
  have hint_eq_y : (∫ τ in a..b, g_lim τ) = y := by
    rw [SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)]
    intro φ
    have hlim1 : Tendsto (fun k ↦ φ (∫ τ in a..b, gtilde (ρ k) τ)) atTop (𝓝 (φ y)) :=
      (φ.continuous.tendsto y).comp (hgtilde_lim.comp hρ_mono.tendsto_atTop)
    have hlim2 : Tendsto (fun k ↦ φ (∫ τ in a..b, gtilde (ρ k) τ)) atTop
        (𝓝 (φ (∫ τ in a..b, g_lim τ))) := by
      have hconv_seq : ∀ m : ℕ,
          Tendsto (fun k ↦ ψ m (∫ τ in a..b, gtilde (ρ k) τ)) atTop
            (𝓝 (ψ m (∫ τ in a..b, g_lim τ))) := by
        intro m
        have hdom : Tendsto (fun k ↦ ∫ τ in Icc a b, ψ m (gtilde (ρ k) τ)) atTop
            (𝓝 (∫ τ in Icc a b, ψ m (g_lim τ))) := by
          refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ ↦ ‖ψ m‖ * R)
            (fun k ↦ (ψ m).continuous.comp_aestronglyMeasurable
              ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp
                (hgtilde_int (ρ k))).aestronglyMeasurable)
            (integrableOn_const (hs := measure_Icc_lt_top.ne))
            (fun k ↦ ae_restrict_of_forall_mem measurableSet_Icc fun τ hτ ↦ ?_)
            (?_)
          · rw [Real.norm_eq_abs]
            exact ((ψ m).le_opNorm _).trans (mul_le_mul_of_nonneg_left
              ((norm_le_hausdorffNorm (M.isBounded_growthSetReal ω τ)
                (hgtilde_mem (ρ k) τ hτ)).trans
                (M.hausdorffNorm_growthSetReal_le ω τ)) (norm_nonneg _))
          · filter_upwards [hρ_ae m, hg_lim_psi m] with τ hτ1 hτ2
            rw [hτ2]
            exact hτ1
        have h_rewrite1 : ∀ k, ψ m (∫ τ in a..b, gtilde (ρ k) τ) =
            ∫ τ in Icc a b, ψ m (gtilde (ρ k) τ) := fun k ↦ by
          rw [← ContinuousLinearMap.intervalIntegral_comp_comm (ψ m) (hgtilde_int (ρ k))
            (f := gtilde (ρ k)), intervalIntegral.integral_of_le hab, integral_Icc_eq_integral_Ioc]
        have hrewrite2 : ψ m (∫ τ in a..b, g_lim τ) =
            ∫ τ in Icc a b, ψ m (g_lim τ) := by
          rw [← ContinuousLinearMap.intervalIntegral_comp_comm (ψ m) hg_lim_int (f := g_lim),
            intervalIntegral.integral_of_le hab, integral_Icc_eq_integral_Ioc]
        simpa only [h_rewrite1, hrewrite2] using hdom
      rw [Metric.tendsto_atTop]
      intro ε hε
      let B : ℝ := 2 * (b - a) * R + 1
      have hB : 0 < B := by
        have : 0 ≤ (b - a) * R := mul_nonneg (sub_nonneg.mpr hab) hR0
        linarith
      obtain ⟨m, hm⟩ := hψ_dense.exists_dist_lt φ (div_pos (half_pos hε) hB)
      rw [dist_eq_norm] at hm
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hconv_seq m) (ε / 2) (half_pos hε)
      refine ⟨N, fun k hk ↦ ?_⟩
      have hnorm_k : ‖(∫ τ in a..b, gtilde (ρ k) τ) - (∫ τ in a..b, g_lim τ)‖ ≤ B := by
        have h1 : ‖∫ τ in a..b, gtilde (ρ k) τ‖ ≤ (b - a) * R := by
          refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := R) fun τ hτ ↦ ?_).trans
            (by rw [abs_of_nonneg (sub_nonneg.mpr hab), mul_comm])
          have hτ_Icc : τ ∈ Icc a b := by
            rw [uIoc_of_le hab] at hτ; exact Ioc_subset_Icc_self hτ
          exact (norm_le_hausdorffNorm (M.isBounded_growthSetReal ω τ)
            (hgtilde_mem (ρ k) τ hτ_Icc)).trans
            (M.hausdorffNorm_growthSetReal_le ω τ)
        have h2 : ‖∫ τ in a..b, g_lim τ‖ ≤ (b - a) * R := by
          refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := R) fun τ hτ ↦ ?_).trans
            (by rw [abs_of_nonneg (sub_nonneg.mpr hab), mul_comm])
          have hτ_Icc : τ ∈ Icc a b := by
            rw [uIoc_of_le hab] at hτ; exact Ioc_subset_Icc_self hτ
          exact (norm_le_hausdorffNorm (M.isBounded_growthSetReal ω τ) (hg_lim_mem τ hτ_Icc)).trans
            (M.hausdorffNorm_growthSetReal_le ω τ)
        calc ‖(∫ τ in a..b, gtilde (ρ k) τ) - (∫ τ in a..b, g_lim τ)‖
            ≤ ‖∫ τ in a..b, gtilde (ρ k) τ‖ + ‖∫ τ in a..b, g_lim τ‖ := norm_sub_le _ _
          _ ≤ (b - a) * R + (b - a) * R := add_le_add h1 h2
          _ ≤ B := by dsimp only [B]; linarith
      let d_vec := (∫ τ in a..b, gtilde (ρ k) τ) - (∫ τ in a..b, g_lim τ)
      rw [Real.dist_eq]
      have hdecomp : φ (∫ τ in a..b, gtilde (ρ k) τ) - φ (∫ τ in a..b, g_lim τ) =
          (φ - ψ m) d_vec +
            (ψ m (∫ τ in a..b, gtilde (ρ k) τ) - ψ m (∫ τ in a..b, g_lim τ)) := by
        simp [d_vec, map_sub]; ring
      calc |φ (∫ τ in a..b, gtilde (ρ k) τ) - φ (∫ τ in a..b, g_lim τ)|
          ≤ |(φ - ψ m) d_vec| +
              |ψ m (∫ τ in a..b, gtilde (ρ k) τ) - ψ m (∫ τ in a..b, g_lim τ)| := by
            rw [hdecomp]; exact abs_add_le _ _
        _ ≤ ‖φ - ψ m‖ * ‖d_vec‖ +
              |ψ m (∫ τ in a..b, gtilde (ρ k) τ) - ψ m (∫ τ in a..b, g_lim τ)| :=
            add_le_add_left ((φ - ψ m).le_opNorm _) _
        _ ≤ (ε / 2 / B) * B +
              |ψ m (∫ τ in a..b, gtilde (ρ k) τ) - ψ m (∫ τ in a..b, g_lim τ)| := by
            refine add_le_add_left
              (mul_le_mul ?_ hnorm_k (norm_nonneg _) (div_nonneg (half_pos hε).le hB.le)) _
            exact hm.le
        _ < ε / 2 + ε / 2 := by
            rw [div_mul_cancel₀ _ hB.ne']
            exact add_lt_add_right (by simpa [Real.dist_eq] using hN k hk) _
        _ = ε := add_halves ε
    exact tendsto_nhds_unique hlim2 hlim1
  rw [mem_intervalAumannIntegral_iff_intervalIntegral hab]
  exact ⟨g_lim, hg_lim_int, hg_lim_mem, hint_eq_y⟩

/-- For $a \le b$, `intervalAumannIntegral (M.growthSetReal ω) a b` is nonempty. -/
theorem BirthGrowthModel.nonempty_intervalAumannIntegral_G (M : BirthGrowthModel E Ω t₀ T)
    (ω : Ω) {a b : ℝ} (hab : a ≤ b) :
    (intervalAumannIntegral (M.growthSetReal ω) a b).Nonempty := by
  refine ⟨0, ?_⟩
  rw [mem_intervalAumannIntegral_iff_intervalIntegral hab]
  exact ⟨0, IntervalIntegrable.zero, fun τ _ ↦ M.zero_mem_growthSetReal ω τ,
    intervalIntegral.integral_zero⟩

/-- Norm bound `‖y‖ ≤ (b - a) * hausdorffNorm M.boundSet` for every element `y` of the interval
Aumann integral of `G`. -/
theorem BirthGrowthModel.norm_le_of_mem_intervalAumannIntegral_G (M : BirthGrowthModel E Ω t₀ T)
    (ω : Ω) {a b : ℝ} (hab : a ≤ b) {y : E}
    (hy : y ∈ intervalAumannIntegral (M.growthSetReal ω) a b) :
    ‖y‖ ≤ (b - a) * hausdorffNorm (M.boundSet : Set E) := by
  rw [mem_intervalAumannIntegral_iff_intervalIntegral hab] at hy
  obtain ⟨g, _, hg_mem, rfl⟩ := hy
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := hausdorffNorm (M.boundSet : Set E)) fun τ hτ ↦ ?_).trans
    (by rw [abs_of_nonneg (sub_nonneg.mpr hab), mul_comm])
  have hτ_Icc : τ ∈ Icc a b := by rw [uIoc_of_le hab] at hτ; exact Ioc_subset_Icc_self hτ
  exact (norm_le_hausdorffNorm (M.isBounded_growthSetReal ω τ) (hg_mem τ hτ_Icc)).trans
    (M.hausdorffNorm_growthSetReal_le ω τ)

/-- The Aumann integral $G_{a, b}(\omega) = \int_a^b G(\omega, \tau)\,d\tau$ packaged as a
`NonemptyCloseds E`-valued random closed set for $a \le b$. -/
noncomputable def BirthGrowthModel.growthIntegral (M : BirthGrowthModel E Ω t₀ T)
    {a b : ℝ} (hab : a ≤ b) (ω : Ω) : NonemptyCloseds E :=
  ⟨⟨intervalAumannIntegral (M.growthSetReal ω) a b,
      M.isClosed_intervalAumannIntegral_G ω hab⟩,
    M.nonempty_intervalAumannIntegral_G ω hab⟩

/-- Definitional unfolding of `(M.growthIntegral hab ω : Set E)`. -/
@[simp]
theorem BirthGrowthModel.coe_growthIntegral (M : BirthGrowthModel E Ω t₀ T)
    {a b : ℝ} (hab : a ≤ b) (ω : Ω) :
    (M.growthIntegral hab ω : Set E) = intervalAumannIntegral (M.growthSetReal ω) a b := rfl

/-- **Theorem 3.2 (convexity & boundedness)**: For every $a \le b$ and $\omega \in \Omega$,
$G_{a, b}(\omega) \in \mathbb{F}_{bc}(E)$ with $\|G_{a, b}(\omega)\|_h \le (b - a) \|K\|_h$. -/
theorem BirthGrowthModel.growthIntegral_mem_boundedConvexCloseds (M : BirthGrowthModel E Ω t₀ T)
    {a b : ℝ} (hab : a ≤ b) (ω : Ω) :
    M.growthIntegral hab ω ∈ boundedConvexCloseds E := by
  refine ⟨isBounded_iff_forall_norm_le.mpr
      ⟨(b - a) * hausdorffNorm (M.boundSet : Set E), fun y hy ↦
        M.norm_le_of_mem_intervalAumannIntegral_G ω hab hy⟩,
    convex_intervalAumannIntegral fun τ _ ↦ M.convex_growthSetReal ω τ⟩

/-- Hausdorff norm bound on `M.growthIntegral hab ω`. -/
theorem BirthGrowthModel.hausdorffNorm_growthIntegral_le (M : BirthGrowthModel E Ω t₀ T)
    {a b : ℝ} (hab : a ≤ b) (ω : Ω) :
    hausdorffNorm (M.growthIntegral hab ω : Set E) ≤
      (b - a) * hausdorffNorm (M.boundSet : Set E) :=
  hausdorffNorm_le_of_forall_norm_le
    (mul_nonneg (sub_nonneg.mpr hab) (hausdorffNorm_nonneg _))
    fun _ hy ↦ M.norm_le_of_mem_intervalAumannIntegral_G ω hab hy

/-- On a degenerate interval $[a, a]$, `M.growthIntegral le_rfl ω` is the singleton `{0}`. -/
@[simp]
theorem BirthGrowthModel.growthIntegral_same (M : BirthGrowthModel E Ω t₀ T)
    (a : ℝ) (ω : Ω) :
    M.growthIntegral (le_refl a) ω = NonemptyCloseds.singleton 0 := by
  apply NonemptyCloseds.ext
  rw [coe_growthIntegral, intervalAumannIntegral_same (M.nonempty_growthSetReal ω a),
    NonemptyCloseds.coe_singleton]

omit [CompleteSpace E] in
private lemma infDist_eq_sSup_supportFun {A : Set E} (hAne : A.Nonempty) (hA_closed : IsClosed A)
    (hbdd : Bornology.IsBounded A) (hconv : Convex ℝ A) (x : E) :
    Metric.infDist x A =
      sSup ((fun φ : StrongDual ℝ E ↦ max 0 (φ x - supportFun φ A)) '' Metric.closedBall 0 1) := by
  have hSbdd : BddAbove ((fun φ : StrongDual ℝ E ↦
      max 0 (φ x - supportFun φ A)) '' Metric.closedBall 0 1) := by
    obtain ⟨M₀, hM₀⟩ := bddAbove_abs_supportFun_sub (A := ({x} : Set E)) (B := A)
      Bornology.isBounded_singleton hbdd
    refine ⟨max 0 M₀, forall_mem_image.2 fun φ hφ ↦ max_le (le_max_left _ _) ?_⟩
    have hφ_le : |φ x - supportFun φ A| ≤ M₀ := by
      simpa [supportFun_singleton] using hM₀ ⟨φ, hφ, rfl⟩
    exact (le_abs_self _).trans (hφ_le.trans (le_max_right _ _))
  refine le_antisymm ?_ (csSup_le ((Metric.nonempty_closedBall.mpr zero_le_one).image _)
    (forall_mem_image.2 fun φ hφ ↦ max_le Metric.infDist_nonneg ?_))
  · by_cases hx : x ∈ A
    · rw [Metric.infDist_zero_of_mem hx]
      have h0 : max 0 ((0 : StrongDual ℝ E) x - supportFun 0 A) = 0 := by
        have hs0 : supportFun (0 : StrongDual ℝ E) A = 0 := by
          simp [supportFun_def, hAne.image_const]
        simp [hs0]
      calc (0 : ℝ) = max 0 ((0 : StrongDual ℝ E) x - supportFun 0 A) := h0.symm
        _ ≤ sSup ((fun φ : StrongDual ℝ E ↦
              max 0 (φ x - supportFun φ A)) '' Metric.closedBall 0 1) :=
            le_csSup hSbdd ⟨0, Metric.mem_closedBall_self zero_le_one, rfl⟩
    · set r : ℝ := Metric.infDist x A
      have hr : 0 < r := (hA_closed.notMem_iff_infDist_pos hAne).mp hx
      obtain ⟨f, u, hfu_ball, hfu_A⟩ := geometric_hahn_banach_open
        (convex_ball x r) Metric.isOpen_ball hconv Metric.disjoint_ball_infDist
      have hfx_lt : f x < u := hfu_ball x (Metric.mem_ball_self hr)
      have hf0 : f ≠ 0 := by
        rintro rfl
        obtain ⟨y₀, hy₀⟩ := hAne
        have := hfu_A y₀ hy₀
        simp at hfx_lt this
        linarith
      have hf_pos : 0 < ‖f‖ := norm_pos_iff.mpr hf0
      have hfnorm_le : ‖f‖ * r ≤ u - f x := by
        rw [← le_div_iff₀ hr]
        by_contra hnot
        have hnot' : ¬ ∀ v : E, ‖f v‖ ≤ ((u - f x) / r) * ‖v‖ := fun hall ↦
          hnot (ContinuousLinearMap.opNorm_le_bound f
            (div_nonneg (sub_pos.mpr hfx_lt).le hr.le) hall)
        push Not at hnot'
        obtain ⟨v, hv⟩ := hnot'
        let w : E := if 0 ≤ f v then v else -v
        have hw_norm : ‖w‖ = ‖v‖ := by dsimp only [w]; split_ifs <;> simp
        have hfw_eq : f w = |f v| := by
          dsimp only [w]; split_ifs with h
          · exact (abs_of_nonneg h).symm
          · rw [map_neg, abs_of_neg (not_le.mp h)]
        have hfw_gt : ((u - f x) / r) * ‖w‖ < f w := by
          rw [hw_norm, hfw_eq]; exact hv
        have hfw_pos : 0 < f w :=
          (mul_nonneg (div_nonneg (sub_pos.mpr hfx_lt).le hr.le) (norm_nonneg _)).trans_lt hfw_gt
        let c : ℝ := (u - f x) / f w
        have hc_pos : 0 < c := div_pos (sub_pos.mpr hfx_lt) hfw_pos
        have hc_norm : c * ‖w‖ < r := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ hfw_pos]
          have h1 : (u - f x) * ‖w‖ < f w * r :=
            (div_lt_iff₀ hr).mp ((div_mul_eq_mul_div (u - f x) r ‖w‖).symm ▸ hfw_gt)
          rwa [mul_comm r (f w)]
        have hz_mem : x + c • w ∈ Metric.ball x r := by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
            Real.norm_of_nonneg hc_pos.le]
          exact hc_norm
        have hfz := hfu_ball (x + c • w) hz_mem
        have hfz_eq : f (x + c • w) = u := by
          rw [map_add, map_smul, smul_eq_mul]
          dsimp only [c]
          rw [div_mul_cancel₀ _ hfw_pos.ne']
          ring
        exact absurd hfz_eq (ne_of_lt hfz)
      let φ : StrongDual ℝ E := -(‖f‖⁻¹ • f)
      have hφ_mem : φ ∈ Metric.closedBall (0 : StrongDual ℝ E) 1 := by
        rw [mem_closedBall_zero_iff]
        dsimp only [φ]
        rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
          inv_mul_cancel₀ hf_pos.ne']
      have hsup_le : supportFun φ A ≤ -(‖f‖⁻¹ * u) := by
        refine supportFun_le φ hAne fun y hy ↦ ?_
        dsimp only [φ]
        simp only [neg_apply, smul_apply, smul_eq_mul]
        exact neg_le_neg (mul_le_mul_of_nonneg_left (hfu_A y hy) (inv_nonneg.mpr hf_pos.le))
      have hr_le : r ≤ max 0 (φ x - supportFun φ A) := by
        refine le_max_of_le_right ?_
        have hφx : φ x = -(‖f‖⁻¹ * f x) := by
          dsimp only [φ]
          simp [smul_eq_mul]
        calc r = ‖f‖⁻¹ * (‖f‖ * r) := by rw [← mul_assoc, inv_mul_cancel₀ hf_pos.ne', one_mul]
          _ ≤ ‖f‖⁻¹ * (u - f x) := mul_le_mul_of_nonneg_left hfnorm_le (inv_nonneg.mpr hf_pos.le)
          _ = -(‖f‖⁻¹ * f x) - -(‖f‖⁻¹ * u) := by ring
          _ ≤ φ x - supportFun φ A := by rw [hφx]; exact sub_le_sub_left hsup_le _
      exact hr_le.trans (le_csSup hSbdd ⟨φ, hφ_mem, rfl⟩)
  · have : Nonempty A := hAne.to_subtype
    rw [Metric.infDist_eq_iInf]
    refine le_ciInf fun y ↦ ?_
    have hy_sup : φ y.1 ≤ supportFun φ A := le_supportFun φ hbdd y.2
    have hdiff : φ x - φ y.1 ≤ dist x y.1 := by
      rw [← map_sub, dist_eq_norm]
      exact (le_abs_self _).trans ((φ.le_opNorm (x - y.1)).trans
        (mul_le_of_le_one_left (norm_nonneg _) (mem_closedBall_zero_iff.mp hφ)))
    linarith

/-- **Theorem 3.2 (adapted RaCS measurability)**: For $t_0 \le a \le b \le T$, the Aumann integral
$\omega \mapsto \int_a^b G(\omega, \tau)\,d\tau$ is $\mathcal{F}_b$-weakly measurable. -/
theorem BirthGrowthModel.isWeaklyMeasurable_growthIntegral_adapted (M : BirthGrowthModel E Ω t₀ T)
    {a b : ℝ} (ha : t₀ ≤ a) (hab : a ≤ b) (hb : b ≤ T) :
    @IsWeaklyMeasurable Ω E (M.ℱ ⟨b, ha.trans hab, hb⟩) _ (M.growthIntegral hab) := by
  classical
  let b_sub : Icc t₀ T := ⟨b, ha.trans hab, hb⟩
  let _ : MeasurableSpace Ω := M.ℱ b_sub
  have : SeparableSpace E := M.separableSpace_E
  have : SecondCountableTopology E := UniformSpace.secondCountable_of_separable E
  let _ : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  have : SeparableSpace (StrongDual ℝ E) := M.sep_dual
  obtain ⟨ψ, hψ_dense⟩ := TopologicalSpace.exists_dense_seq (StrongDual ℝ E)
  let d : ℕ → StrongDual ℝ E := fun n ↦ if ‖ψ n‖ ≤ 1 then ψ n else ‖ψ n‖⁻¹ • ψ n
  have hd_norm : ∀ n, ‖d n‖ ≤ 1 := fun n ↦ by
    dsimp only [d]; split_ifs with h
    · exact h
    · push Not at h
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ (zero_lt_one.trans h).ne']
  have hd_dense : ∀ φ ∈ Metric.closedBall (0 : StrongDual ℝ E) 1,
      ∀ ε > 0, ∃ n : ℕ, ‖φ - d n‖ < ε := by
    intro φ hφ ε hε
    rw [mem_closedBall_zero_iff] at hφ
    obtain ⟨n, hn⟩ := hψ_dense.exists_dist_lt φ (half_pos hε)
    rw [dist_eq_norm] at hn
    refine ⟨n, ?_⟩
    dsimp only [d]; split_ifs with h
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
  have hsup_meas : ∀ n : ℕ,
      Measurable (fun ω : Ω ↦ supportFun (d n) (M.growthIntegral hab ω : Set E)) := by
    intro n
    let F_n : Ω → ℝ → ℝ := fun ω τ ↦
      if h : τ ∈ Icc a b then supportFun (d n) (M.G ω ⟨τ, h.1.trans' ha, h.2.trans hb⟩ : Set E)
      else 0
    have hEq : (fun ω : Ω ↦ supportFun (d n) (M.growthIntegral hab ω : Set E)) =
        fun ω : Ω ↦ ∫ τ : ℝ, F_n ω τ := by
      ext ω
      rw [coe_growthIntegral, M.supportFun_intervalAumannIntegral_G ω hab (d n),
        intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc,
        ← integral_indicator measurableSet_Icc]
      refine integral_congr_ae (Eventually.of_forall fun τ ↦ ?_)
      simp only [F_n, indicator]
      by_cases hτ : τ ∈ Icc a b
      · have hτT : τ ∈ Icc t₀ T := ⟨ha.trans hτ.1, hτ.2.trans hb⟩
        simp [hτ, hτT]
      · simp [hτ]
    rw [hEq]
    have hpred : IsPredictableReal M.ℱ (fun ω t ↦ supportFun (d n) (M.G ω t : Set E)) :=
      IsPredictableReal.of_supportFun_previsible M.G_previsible (d n)
    have hjoint_sub : @Measurable (Ω × Icc t₀ b) ℝ ((M.ℱ b_sub).prod inferInstance) inferInstance
        (fun p : Ω × Icc t₀ b ↦
          supportFun (d n) (M.G p.1 ⟨p.2.1, p.2.2.1, p.2.2.2.trans hb⟩ : Set E)) :=
      hpred.comp (measurable_restrict_time_previsibleRect M.ℱ.mono b_sub)
    have hjoint_real : @Measurable (Ω × ℝ) ℝ ((M.ℱ b_sub).prod inferInstance) inferInstance
        (Function.uncurry F_n) := by
      let g_sub : Ω × Icc t₀ b → ℝ := fun p ↦
        supportFun (d n) (M.G p.1 ⟨p.2.1, p.2.2.1, p.2.2.2.trans hb⟩ : Set E)
      let g_ext : Ω × ℝ → ℝ := fun p ↦
        if h : p.2 ∈ Icc t₀ b then g_sub (p.1, ⟨p.2, h⟩) else 0
      have hg_ext_meas : @Measurable (Ω × ℝ) ℝ ((M.ℱ b_sub).prod inferInstance) inferInstance
          g_ext := by
        let _ : MeasurableSpace (Ω × ℝ) := (M.ℱ b_sub).prod inferInstance
        let s_t0b : Set (Ω × ℝ) := Set.univ ×ˢ Icc t₀ b
        have hs_t0b : MeasurableSet s_t0b := MeasurableSet.univ.prod measurableSet_Icc
        have hsub_meas : Measurable (fun q : s_t0b ↦ (q.1.1, (⟨q.1.2, q.2.2⟩ : Icc t₀ b))) :=
          (measurable_fst.comp measurable_subtype_coe).prodMk
            ((measurable_snd.comp measurable_subtype_coe).subtype_mk)
        have heq_dite : g_ext = fun p : Ω × ℝ ↦
            if h : p ∈ s_t0b then g_sub (p.1, ⟨p.2, h.2⟩) else 0 := by
          ext ⟨ω, τ⟩
          simp only [g_ext, s_t0b, mem_prod, mem_univ, true_and]
        rw [heq_dite]
        exact Measurable.dite (hjoint_sub.comp hsub_meas) measurable_const hs_t0b
      have hFn_eq : Function.uncurry F_n = (Set.univ ×ˢ Icc a b).indicator g_ext := by
        ext ⟨ω, τ⟩
        simp only [Function.uncurry, F_n, g_ext, g_sub, indicator, mem_prod, mem_univ, true_and]
        by_cases hτ : τ ∈ Icc a b
        · have hτ' : τ ∈ Icc t₀ b := ⟨ha.trans hτ.1, hτ.2⟩
          simp [hτ, hτ']
        · simp [hτ]
      rw [hFn_eq]
      exact hg_ext_meas.indicator (MeasurableSet.univ.prod measurableSet_Icc)
    let _ : MeasurableSpace (Ω × ℝ) := (M.ℱ b_sub).prod inferInstance
    exact ((Measurable.stronglyMeasurable hjoint_real).integral_prod_right'
      (ν := volume)).measurable
  rw [isWeaklyMeasurable_iff_forall_infDist]
  intro x
  let C_bound : ℝ := (b - a) * hausdorffNorm (M.boundSet : Set E) + ‖x‖ + 1
  have hC_pos : 0 < C_bound := by
    have : 0 ≤ (b - a) * hausdorffNorm (M.boundSet : Set E) :=
      mul_nonneg (sub_nonneg.mpr hab) (hausdorffNorm_nonneg _)
    linarith [norm_nonneg x]
  have hdist_eq : ∀ ω : Ω, Metric.infDist x (M.growthIntegral hab ω : Set E) =
      (⨆ n : ℕ, ((max 0 (d n x -
        supportFun (d n) (M.growthIntegral hab ω : Set E)) : ℝ) : EReal)).toReal := by
    intro ω
    have hbdd := (M.growthIntegral_mem_boundedConvexCloseds hab ω).1
    have hconv := (M.growthIntegral_mem_boundedConvexCloseds hab ω).2
    rw [infDist_eq_sSup_supportFun (M.growthIntegral hab ω).nonempty
      (M.growthIntegral hab ω).isClosed hbdd hconv x]
    set S := sSup ((fun φ : StrongDual ℝ E ↦
      max 0 (φ x - supportFun φ (M.growthIntegral hab ω : Set E))) '' Metric.closedBall 0 1)
    have hSbdd : BddAbove ((fun φ : StrongDual ℝ E ↦
        max 0 (φ x - supportFun φ (M.growthIntegral hab ω : Set E))) '' Metric.closedBall 0 1) := by
      obtain ⟨M₀, hM₀⟩ := bddAbove_abs_supportFun_sub (A := ({x} : Set E))
        (B := (M.growthIntegral hab ω : Set E)) Bornology.isBounded_singleton hbdd
      refine ⟨max 0 M₀, forall_mem_image.2 fun φ hφ ↦ max_le (le_max_left _ _) ?_⟩
      have hφ_le : |φ x - supportFun φ (M.growthIntegral hab ω : Set E)| ≤ M₀ := by
        simpa [supportFun_singleton] using hM₀ ⟨φ, hφ, rfl⟩
      exact (le_abs_self _).trans (hφ_le.trans (le_max_right _ _))
    set U := ⨆ n : ℕ,
      ((max 0 (d n x - supportFun (d n) (M.growthIntegral hab ω : Set E)) : ℝ) : EReal)
    have hU_le : U ≤ (S : EReal) := iSup_le fun n ↦ EReal.coe_le_coe_iff.mpr
      (le_csSup hSbdd ⟨d n, mem_closedBall_zero_iff.mpr (hd_norm n), rfl⟩)
    have hU_ge0 : (0 : EReal) ≤ U :=
      (EReal.coe_le_coe_iff.mpr (le_max_left _ _)).trans
        (le_iSup (fun n ↦
          ((max 0 (d n x - supportFun (d n) (M.growthIntegral hab ω : Set E)) : ℝ) : EReal)) 0)
    have hU_coe : (U.toReal : EReal) = U :=
      EReal.coe_toReal (hU_le.trans_lt (EReal.coe_lt_top S)).ne
        ((EReal.bot_lt_coe 0).trans_le hU_ge0).ne'
    refine le_antisymm ?_ (EReal.coe_le_coe_iff.mp (hU_coe.symm ▸ hU_le))
    refine csSup_le ((Metric.nonempty_closedBall.mpr zero_le_one).image _)
      (forall_mem_image.2 fun φ hφ ↦ le_of_forall_pos_le_add fun ε hε ↦ ?_)
    obtain ⟨n, hn⟩ := hd_dense φ hφ (ε / C_bound) (div_pos hε hC_pos)
    have hsup_diff : |supportFun φ (M.growthIntegral hab ω : Set E) -
        supportFun (d n) (M.growthIntegral hab ω : Set E)| ≤
        ‖φ - d n‖ * ((b - a) * hausdorffNorm (M.boundSet : Set E)) := by
      have h1 : supportFun φ (M.growthIntegral hab ω : Set E) ≤
          supportFun (d n) (M.growthIntegral hab ω : Set E) +
            ‖φ - d n‖ * ((b - a) * hausdorffNorm (M.boundSet : Set E)) := by
        refine supportFun_le φ (M.growthIntegral hab ω).nonempty fun y hy ↦ ?_
        have hdn_y : d n y ≤ supportFun (d n) (M.growthIntegral hab ω : Set E) :=
          le_supportFun (d n) hbdd hy
        have hsub_y : (φ - d n) y ≤ ‖φ - d n‖ * ((b - a) * hausdorffNorm (M.boundSet : Set E)) :=
          (le_abs_self _).trans (((φ - d n).le_opNorm y).trans
            (mul_le_mul_of_nonneg_left (M.norm_le_of_mem_intervalAumannIntegral_G ω hab hy)
              (norm_nonneg _)))
        have hlin : φ y = d n y + (φ - d n) y := by simp [sub_eq_add_neg]
        linarith
      have h2 : supportFun (d n) (M.growthIntegral hab ω : Set E) ≤
          supportFun φ (M.growthIntegral hab ω : Set E) +
            ‖φ - d n‖ * ((b - a) * hausdorffNorm (M.boundSet : Set E)) := by
        refine supportFun_le (d n) (M.growthIntegral hab ω).nonempty fun y hy ↦ ?_
        have hφ_y : φ y ≤ supportFun φ (M.growthIntegral hab ω : Set E) :=
          le_supportFun φ hbdd hy
        have hsub_y : (d n - φ) y ≤ ‖φ - d n‖ * ((b - a) * hausdorffNorm (M.boundSet : Set E)) := by
          rw [norm_sub_rev]
          exact (le_abs_self _).trans (((d n - φ).le_opNorm y).trans
            (mul_le_mul_of_nonneg_left (M.norm_le_of_mem_intervalAumannIntegral_G ω hab hy)
              (norm_nonneg _)))
        have hlin : d n y = φ y + (d n - φ) y := by simp [sub_eq_add_neg]
        linarith
      exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    have hx_diff : |φ x - d n x| ≤ ‖φ - d n‖ * ‖x‖ := (φ - d n).le_opNorm x
    have hdiff_tot : max 0 (φ x - supportFun φ (M.growthIntegral hab ω : Set E)) -
        max 0 (d n x - supportFun (d n) (M.growthIntegral hab ω : Set E)) ≤ ε := by
      have htri : (φ x - supportFun φ (M.growthIntegral hab ω : Set E)) -
          (d n x - supportFun (d n) (M.growthIntegral hab ω : Set E)) ≤
          |φ x - d n x| + |supportFun φ (M.growthIntegral hab ω : Set E) -
            supportFun (d n) (M.growthIntegral hab ω : Set E)| := by
        have hdecomp : (φ x - supportFun φ (M.growthIntegral hab ω : Set E)) -
            (d n x - supportFun (d n) (M.growthIntegral hab ω : Set E)) =
            (φ x - d n x) - (supportFun φ (M.growthIntegral hab ω : Set E) -
              supportFun (d n) (M.growthIntegral hab ω : Set E)) := by ring
        calc (φ x - supportFun φ (M.growthIntegral hab ω : Set E)) -
              (d n x - supportFun (d n) (M.growthIntegral hab ω : Set E))
            ≤ |(φ x - supportFun φ (M.growthIntegral hab ω : Set E)) -
                (d n x - supportFun (d n) (M.growthIntegral hab ω : Set E))| := le_abs_self _
          _ = |(φ x - d n x) - (supportFun φ (M.growthIntegral hab ω : Set E) -
                supportFun (d n) (M.growthIntegral hab ω : Set E))| := by rw [hdecomp]
          _ ≤ |φ x - d n x| + |supportFun φ (M.growthIntegral hab ω : Set E) -
                supportFun (d n) (M.growthIntegral hab ω : Set E)| := abs_sub _ _
      have hval_le : (φ x - supportFun φ (M.growthIntegral hab ω : Set E)) -
          (d n x - supportFun (d n) (M.growthIntegral hab ω : Set E)) ≤ ε := by
        calc (φ x - supportFun φ (M.growthIntegral hab ω : Set E)) -
              (d n x - supportFun (d n) (M.growthIntegral hab ω : Set E))
            ≤ ‖φ - d n‖ * ‖x‖ + ‖φ - d n‖ * ((b - a) * hausdorffNorm (M.boundSet : Set E)) :=
              htri.trans (add_le_add hx_diff hsup_diff)
          _ ≤ ‖φ - d n‖ * C_bound := by
              dsimp only [C_bound]
              nlinarith [norm_nonneg (φ - d n)]
          _ ≤ (ε / C_bound) * C_bound :=
              mul_le_mul_of_nonneg_right hn.le hC_pos.le
          _ = ε := div_mul_cancel₀ _ hC_pos.ne'
      refine sub_le_iff_le_add.mpr (max_le ?_ ?_)
      · linarith [le_max_left (0 : ℝ) (d n x - supportFun (d n) (M.growthIntegral hab ω : Set E))]
      · linarith [le_max_right (0 : ℝ) (d n x - supportFun (d n) (M.growthIntegral hab ω : Set E))]
    have hdn_le : max 0 (d n x - supportFun (d n) (M.growthIntegral hab ω : Set E)) ≤ U.toReal := by
      rw [← EReal.coe_le_coe_iff, hU_coe]
      exact le_iSup (fun m ↦
        ((max 0 (d m x - supportFun (d m) (M.growthIntegral hab ω : Set E)) : ℝ) : EReal)) n
    linarith
  rw [funext hdist_eq]
  exact (Measurable.iSup fun n ↦
    measurable_coe_real_ereal.comp
      (measurable_const.max (measurable_const.sub (hsup_meas n)))).ereal_toReal

/-- **Theorem 3.2 (ambient RaCS measurability)**: For $t_0 \le a \le b \le T$,
`M.growthIntegral hab` is $\mathcal{F}$-weakly measurable. -/
theorem BirthGrowthModel.isWeaklyMeasurable_growthIntegral (M : BirthGrowthModel E Ω t₀ T)
    {a b : ℝ} (ha : t₀ ≤ a) (hab : a ≤ b) (hb : b ≤ T) :
    @IsWeaklyMeasurable Ω E M.mΩ _ (M.growthIntegral hab) := fun U hU ↦
  M.ℱ.le ⟨b, ha.trans hab, hb⟩ _
    (M.isWeaklyMeasurable_growthIntegral_adapted ha hab hb U hU)

/-- **Interval additivity of the growth Aumann integral**: for $a \le s \le b$,
$$\left(\int_a^s G(\omega, \tau)\,d\tau\right) \oplus \left(\int_s^b G(\omega, \tau)\,d\tau\right)
  = \int_a^b G(\omega, \tau)\,d\tau.$$ -/
theorem BirthGrowthModel.closedAdd_growthIntegral (M : BirthGrowthModel E Ω t₀ T)
    (ω : Ω) {a s b : ℝ} (has : a ≤ s) (hsb : s ≤ b) :
    closedAdd (M.growthIntegral has ω) (M.growthIntegral hsb ω) =
      M.growthIntegral (has.trans hsb) ω := by
  classical
  apply NonemptyCloseds.ext
  rw [coe_closedAdd, coe_growthIntegral, coe_growthIntegral, coe_growthIntegral]
  have hae_s : ∀ᵐ τ ∂volume, τ ≠ s := ae_iff.mpr (by simp)
  have hsum_eq : intervalAumannIntegral (M.growthSetReal ω) a s +
      intervalAumannIntegral (M.growthSetReal ω) s b =
      intervalAumannIntegral (M.growthSetReal ω) a b := by
    ext y
    simp only [Set.mem_add, mem_intervalAumannIntegral_iff_intervalIntegral has,
      mem_intervalAumannIntegral_iff_intervalIntegral hsb,
      mem_intervalAumannIntegral_iff_intervalIntegral (has.trans hsb)]
    constructor
    · rintro ⟨_, ⟨g₁, hg₁_int, hg₁_mem, rfl⟩, _, ⟨g₂, hg₂_int, hg₂_mem, rfl⟩, rfl⟩
      let g : ℝ → E := fun τ ↦ if τ ≤ s then g₁ τ else g₂ τ
      have hg_as : IntervalIntegrable g volume a s := by
        refine hg₁_int.congr_ae ?_
        rw [uIoc_of_le has]
        filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_le hae_s] with τ hτ hne
        have hlt : τ < s := lt_of_le_of_ne hτ.2 hne
        simp [g, hlt.le]
      have hg_sb : IntervalIntegrable g volume s b := by
        refine hg₂_int.congr_ae ?_
        rw [uIoc_of_le hsb]
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
        simp [g, not_le.mpr hτ.1]
      refine ⟨g, hg_as.trans hg_sb, fun τ hτ ↦ ?_, ?_⟩
      · dsimp only [g]; split_ifs with hτs
        · exact hg₁_mem τ ⟨hτ.1, hτs⟩
        · exact hg₂_mem τ ⟨le_of_not_ge hτs, hτ.2⟩
      · rw [← intervalIntegral.integral_add_adjacent_intervals hg_as hg_sb]
        congr 1
        · refine intervalIntegral.integral_congr_ae ?_
          rw [uIoc_of_le has]
          filter_upwards [hae_s] with τ hne hτ
          have hlt : τ < s := lt_of_le_of_ne hτ.2 hne
          simp [g, hlt.le]
        · refine intervalIntegral.integral_congr_ae ?_
          rw [uIoc_of_le hsb]
          filter_upwards with τ hτ
          simp [g, not_le.mpr hτ.1]
    · rintro ⟨g, hg_int, hg_mem, rfl⟩
      have hs_mem : s ∈ uIcc a b := by
        rw [uIcc_of_le (has.trans hsb)]; exact ⟨has, hsb⟩
      have hg_as : IntervalIntegrable g volume a s :=
        hg_int.mono_set (uIcc_subset_uIcc_left hs_mem)
      have hg_sb : IntervalIntegrable g volume s b :=
        hg_int.mono_set (uIcc_subset_uIcc_right hs_mem)
      exact ⟨∫ τ in a..s, g τ, ⟨g, hg_as, fun τ hτ ↦ hg_mem τ ⟨hτ.1, hτ.2.trans hsb⟩, rfl⟩,
        ∫ τ in s..b, g τ, ⟨g, hg_sb, fun τ hτ ↦ hg_mem τ ⟨has.trans hτ.1, hτ.2⟩, rfl⟩,
        intervalIntegral.integral_add_adjacent_intervals hg_as hg_sb⟩
  rw [hsum_eq, (M.isClosed_intervalAumannIntegral_G ω (has.trans hsb)).closure_eq]

end GrowthIntegralProperties

end Papers.arxiv_0805_3912
