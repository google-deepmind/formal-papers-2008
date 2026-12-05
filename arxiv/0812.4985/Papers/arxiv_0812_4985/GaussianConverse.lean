module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. Chung, S. Sridharan, S. Vishwanath, C.
   S. Hwang, "On the Capacity of Partially Cognitive Radios", arXiv:0812.4985 (v1),
   https://arxiv.org/abs/0812.4985. Original paper copyright (c) 2008 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_0812_4985.GaussianConverseSteps

import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Topology.MetricSpace.Sequences

/-!
# Operational Weak-Interference Converse for the Gaussian Channel (Theorem 2)

Formalizes the finite-blocklength Fano / entropy-power converse bound (`gaussCode_fano_outer_bound`)
and the operational capacity outer bound (`theorem2_gaussian_outer_bound_abs`,
`theorem2_gaussian_outer_bound`, `theorem2_gaussian_outer_bound_literal`, and
`theorem2_nonvacuous_witness`) for the Gaussian weak partially cognitive radio channel (`|b| < 1`,
`arXiv:0812.4985v1`, Section III.B, Theorem 2) under standard Lean axioms.
-/

public section

noncomputable section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_0812_4985

/-! ### 1. Finite-Blocklength Entropy and Power-Split Helpers -/

section FiniteBlocklengthHelpers

private def h₂Step {M₀ M₁ M₂ n : ℕ} [NeZero M₂]
    (C : PartiallyCognitiveCode M₀ M₁ M₂ n ℝ ℝ ℝ ℝ) (w₀ : Fin M₀) (i : Fin n) : ℝ :=
  let μ₂ := (PMF.uniformFintype (Fin M₂)).toMeasure
  let g₂ : Fin M₂ → (Fin n → ℝ) := fun w₂ j ↦ C.enc₂ (w₀, w₂) j
  condDiffEntropyReal volume (finGaussPrefixMix μ₂ g₂ i.1 i.2.le)
    (kernelConv (finGaussStepXKernel μ₂ g₂ i) (gaussianReal 0 1))

private def h₂Avg {M₀ M₁ M₂ n : ℕ} [NeZero M₂]
    (C : PartiallyCognitiveCode M₀ M₁ M₂ n ℝ ℝ ℝ ℝ) : ℝ :=
  ((n : ℝ) * (M₀ : ℝ))⁻¹ * ∑ i : Fin n, ∑ w₀ : Fin M₀, h₂Step C w₀ i

private lemma gaussCode_r2_fano_le
    {M₀ M₁ M₂ n : ℕ} [NeZero M₀] [NeZero M₁] [NeZero M₂] (hn : 1 ≤ n) (a : ℝ)
    (C : PartiallyCognitiveCode M₀ M₁ M₂ n ℝ ℝ ℝ ℝ) (hdec₂ : Measurable C.dec₂) :
    (1 - gaussErrProb₂ a C) * blockRate M₂ n -
        (n : ℝ)⁻¹ * Real.binEntropy (gaussErrProb₂ a C) ≤
      h₂Avg C - 2⁻¹ * Real.log (2 * Real.pi * Real.exp 1) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hM₀_pos : (0 : ℝ) < (M₀ : ℝ) := Nat.cast_pos.mpr (NeZero.pos M₀)
  have hM₁_pos : (0 : ℝ) < (M₁ : ℝ) := Nat.cast_pos.mpr (NeZero.pos M₁)
  have hM₂_pos : (0 : ℝ) < (M₂ : ℝ) := Nat.cast_pos.mpr (NeZero.pos M₂)
  set μ₂ := (PMF.uniformFintype (Fin M₂)).toMeasure
  let g₂ : Fin M₀ → Fin M₂ → (Fin n → ℝ) := fun w₀ w₂ j ↦ C.enc₂ (w₀, w₂) j
  let κ₂ : Fin M₀ → Kernel (Fin M₂) (EuclideanSpace ℝ (Fin n)) := fun w₀ ↦
    gaussianMeanKernel (fun w₂ ↦ WithLp.toLp 2 (g₂ w₀ w₂)) (measurable_of_finite _) 1
  let dec₂' : Fin M₀ → Fin M₁ → EuclideanSpace ℝ (Fin n) → Fin M₂ := fun w₀ w₁ y ↦
    C.dec₂ (fun i ↦ a * C.enc₁ (w₀, w₁) i + y i)
  have hdec₂' : ∀ w₀ w₁, Measurable (dec₂' w₀ w₁) := fun w₀ w₁ ↦
    hdec₂.comp (Measurable.of_eval fun i ↦
      measurable_const.add (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable)
  let e₂ : Fin M₀ × Fin M₁ → ℝ := fun p ↦
    (μ₂ ⊗ₘ κ₂ p.1).real {q : Fin M₂ × EuclideanSpace ℝ (Fin n) | dec₂' p.1 p.2 q.2 ≠ q.1}
  have he₂_eval : ∀ p : Fin M₀ × Fin M₁, e₂ p = (M₂ : ℝ)⁻¹ * ∑ w₂ : Fin M₂,
      (gaussNoiseMeasure n).real {z₂ : Fin n → ℝ | C.dec₂ (fun i ↦
        gaussianChannelY₂ a (C.enc₁ (p.1, p.2) i) (C.enc₂ (p.1, w₂) i) (z₂ i)) ≠ w₂} := by
    intro ⟨w₀, w₁⟩
    let φ : Fin M₂ × (Fin n → ℝ) → Fin M₂ × EuclideanSpace ℝ (Fin n) :=
      fun q ↦ (q.1, WithLp.toLp 2 fun i ↦ g₂ w₀ q.1 i + q.2 i)
    have hφ : Measurable φ := measurable_fst.prodMk
      ((WithLp.measurable_toLp 2 (Fin n → ℝ)).comp (Measurable.of_eval fun i ↦
        ((measurable_of_finite fun w₂ ↦ g₂ w₀ w₂ i).comp measurable_fst).add
          ((measurable_pi_apply i).comp measurable_snd)))
    let E : Set (Fin M₂ × EuclideanSpace ℝ (Fin n)) := {q | dec₂' w₀ w₁ q.2 ≠ q.1}
    have hE : MeasurableSet E :=
      ((hdec₂' w₀ w₁).comp measurable_snd).prodMk measurable_fst
        (Set.to_countable {p : Fin M₂ × Fin M₂ | p.1 ≠ p.2}).measurableSet
    have hcomp : (μ₂.prod (gaussNoiseMeasure n)).map φ = μ₂ ⊗ₘ κ₂ w₀ :=
      map_prod_add_gaussNoiseMeasure_eq_compProd μ₂ (g₂ w₀)
    rw [show e₂ (w₀, w₁) = (μ₂ ⊗ₘ κ₂ w₀).real E from rfl, ← hcomp, Measure.real,
      Measure.map_apply hφ hE, Measure.prod_apply (hφ hE), lintegral_fintype]
    have hmeas : ∀ w₂ : Fin M₂, μ₂ {w₂} = ((M₂ : ℕ) : ℝ≥0∞)⁻¹ := fun w₂ ↦ by
      rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton w₂), PMF.uniformFintype_apply,
        Fintype.card_fin]
    simp_rw [hmeas, ← Finset.sum_mul, mul_comm _ (((M₂ : ℕ) : ℝ≥0∞)⁻¹), ENNReal.toReal_mul,
      ENNReal.toReal_inv, ENNReal.toReal_natCast,
      ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]
    congr 1
    refine Finset.sum_congr rfl fun w₂ _ ↦ ?_
    have hpre : Prod.mk w₂ ⁻¹' (φ ⁻¹' E) = {z₂ : Fin n → ℝ | C.dec₂ (fun i ↦
        gaussianChannelY₂ a (C.enc₁ (w₀, w₁) i) (C.enc₂ (w₀, w₂) i) (z₂ i)) ≠ w₂} := by
      ext z₂
      simp [E, φ, dec₂', g₂, gaussianChannelY₂_apply, add_assoc]
    rw [hpre, Measure.real]
  have he₂_avg : ((Fintype.card (Fin M₀ × Fin M₁) : ℝ)⁻¹ * ∑ p : Fin M₀ × Fin M₁, e₂ p) =
      gaussErrProb₂ a C := by
    simp_rw [he₂_eval, ← Finset.mul_sum]
    rw [gaussErrProb₂_eq_avg a C hdec₂]
    simp_rw [Fintype.sum_prod_type]
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.cast_mul]
    field_simp [hM₀_pos.ne', hM₁_pos.ne', hM₂_pos.ne']
  have hmi_eval : ∀ w₀ : Fin M₀, mutualInfo (μ₂ ⊗ₘ κ₂ w₀) ≠ ∞ ∧
      (mutualInfo (μ₂ ⊗ₘ κ₂ w₀)).toReal =
        (∑ i : Fin n, h₂Step C w₀ i) - (n : ℝ) * (2⁻¹ * Real.log (2 * Real.pi * Real.exp 1)) := by
    intro w₀
    have hcomp_eq : κ₂ w₀ ∘ₘ μ₂ = finGaussMix μ₂ (fun w₂ ↦ WithLp.toLp 2 (g₂ w₀ w₂)) :=
      (finGaussMix_def μ₂ _).symm
    have h2 : MemLp id 2 (κ₂ w₀ ∘ₘ μ₂) := by
      rw [hcomp_eq]
      exact finGaussMix_memLp_two μ₂ _
    have hae : ∀ᵐ w₂ ∂μ₂, relDiffEntropy volume (κ₂ w₀ w₂) ≠ ⊥ := ae_of_all _ fun w₂ ↦ by
      rw [gaussianMeanKernel_apply, relDiffEntropy_multivariateGaussian_one]
      exact EReal.coe_ne_bot _
    have hint : Integrable (fun w₂ ↦ (relDiffEntropy volume (κ₂ w₀ w₂)).toReal) μ₂ :=
      Integrable.of_finite
    refine ⟨(mutualInfo_compProd_ne_top_and_relDiffEntropy_ne_bot h2 hae hint).1, ?_⟩
    rw [toReal_mutualInfo_compProd_eq_sub_condDiffEntropyReal h2 hae hint,
      condDiffEntropyReal_gaussianMeanKernel_one, Fintype.card_fin]
    have hch := relDiffEntropy_finGaussMix_chainRule μ₂ (g₂ w₀)
    rw [hcomp_eq, hch]
    simp_rw [h₂Step]
    ring
  have hfano_pt : ∀ p : Fin M₀ × Fin M₁,
      (1 - e₂ p) * Real.log (M₂ : ℝ) - Real.binEntropy (e₂ p) ≤
        (∑ i : Fin n, h₂Step C p.1 i) - (n : ℝ) * (2⁻¹ * Real.log (2 * Real.pi * Real.exp 1)) := by
    intro ⟨w₀, w₁⟩
    have hf := shannonEntropyReal_sub_fano_le_toReal_mutualInfo μ₂ (κ₂ w₀) (hdec₂' w₀ w₁)
      (hmi_eval w₀).1
    rw [shannonEntropyReal_uniformFintype, Fintype.card_fin, (hmi_eval w₀).2] at hf
    change Real.log (M₂ : ℝ) - (Real.binEntropy (e₂ (w₀, w₁)) +
      e₂ (w₀, w₁) * Real.log (M₂ : ℝ)) ≤ _ at hf
    linarith
  have hsum_fano : (1 - gaussErrProb₂ a C) * Real.log (M₂ : ℝ) -
      Real.binEntropy (gaussErrProb₂ a C) ≤
      (M₀ : ℝ)⁻¹ * ∑ w₀ : Fin M₀,
        ((∑ i : Fin n, h₂Step C w₀ i) - (n : ℝ) * (2⁻¹ * Real.log (2 * Real.pi * Real.exp 1))) := by
    have hj := avg_binEntropy_le e₂ fun p ↦
      ⟨measureReal_nonneg, (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ⟩
    rw [he₂_avg] at hj
    have hs1 : ((Fintype.card (Fin M₀ × Fin M₁) : ℝ)⁻¹ *
        ∑ p : Fin M₀ × Fin M₁, ((1 - e₂ p) * Real.log (M₂ : ℝ) - Real.binEntropy (e₂ p))) ≤
        ((Fintype.card (Fin M₀ × Fin M₁) : ℝ)⁻¹ * ∑ p : Fin M₀ × Fin M₁,
          ((∑ i : Fin n, h₂Step C p.1 i) -
            (n : ℝ) * (2⁻¹ * Real.log (2 * Real.pi * Real.exp 1)))) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ ↦ hfano_pt p) (by positivity)
    have hlhs : ((Fintype.card (Fin M₀ × Fin M₁) : ℝ)⁻¹ *
        ∑ p : Fin M₀ × Fin M₁, ((1 - e₂ p) * Real.log (M₂ : ℝ) - Real.binEntropy (e₂ p))) =
        (1 - gaussErrProb₂ a C) * Real.log (M₂ : ℝ) -
          ((Fintype.card (Fin M₀ × Fin M₁) : ℝ)⁻¹ *
            ∑ p : Fin M₀ × Fin M₁, Real.binEntropy (e₂ p)) := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, ← he₂_avg]
      field_simp [Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := Fin M₀ × Fin M₁))]
    have hrhs : ((Fintype.card (Fin M₀ × Fin M₁) : ℝ)⁻¹ * ∑ p : Fin M₀ × Fin M₁,
        ((∑ i : Fin n, h₂Step C p.1 i) -
          (n : ℝ) * (2⁻¹ * Real.log (2 * Real.pi * Real.exp 1)))) =
        (M₀ : ℝ)⁻¹ * ∑ w₀ : Fin M₀,
          ((∑ i : Fin n, h₂Step C w₀ i) -
            (n : ℝ) * (2⁻¹ * Real.log (2 * Real.pi * Real.exp 1))) := by
      rw [Fintype.sum_prod_type]
      simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← Finset.mul_sum]
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.cast_mul]
      field_simp [hM₀_pos.ne', hM₁_pos.ne']
      refine Finset.sum_congr rfl fun _ _ ↦ by ring
    linarith
  have havg_rhs : (n : ℝ)⁻¹ * ((M₀ : ℝ)⁻¹ * ∑ w₀ : Fin M₀,
      ((∑ i : Fin n, h₂Step C w₀ i) - (n : ℝ) * (2⁻¹ * Real.log (2 * Real.pi * Real.exp 1)))) =
      h₂Avg C - 2⁻¹ * Real.log (2 * Real.pi * Real.exp 1) := by
    simp_rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    rw [Finset.sum_comm]
    dsimp only [h₂Avg]
    field_simp [hn_pos.ne', hM₀_pos.ne']
  have hdiv := mul_le_mul_of_nonneg_left hsum_fano (inv_nonneg.mpr hn_pos.le)
  rw [havg_rhs] at hdiv
  rw [blockRate_def]
  calc (1 - gaussErrProb₂ a C) * (Real.log (M₂ : ℝ) / (n : ℝ)) -
        (n : ℝ)⁻¹ * Real.binEntropy (gaussErrProb₂ a C)
      = (n : ℝ)⁻¹ * ((1 - gaussErrProb₂ a C) * Real.log (M₂ : ℝ) -
          Real.binEntropy (gaussErrProb₂ a C)) := by ring
    _ ≤ h₂Avg C - 2⁻¹ * Real.log (2 * Real.pi * Real.exp 1) := hdiv

private def codeAlpha {M₀ M₁ M₂ n : ℕ} [NeZero M₂]
    (P₂ : ℝ) (C : PartiallyCognitiveCode M₀ M₁ M₂ n ℝ ℝ ℝ ℝ) : ℝ :=
  if P₂ = 0 then 0 else ((Real.exp (2 * h₂Avg C) / (2 * Real.pi * Real.exp 1)) - 1) / P₂

private def codeMeanX₁ {M₀ M₁ M₂ n : ℕ}
    (C : PartiallyCognitiveCode M₀ M₁ M₂ n ℝ ℝ ℝ ℝ) (i : Fin n) : ℝ :=
  ((M₀ * M₁ : ℕ) : ℝ)⁻¹ * ∑ w₀ : Fin M₀, ∑ w₁ : Fin M₁, C.enc₁ (w₀, w₁) i

private def codeMeanX₂ {M₀ M₁ M₂ n : ℕ}
    (C : PartiallyCognitiveCode M₀ M₁ M₂ n ℝ ℝ ℝ ℝ) (i : Fin n) : ℝ :=
  ((M₀ * M₂ : ℕ) : ℝ)⁻¹ * ∑ w₀ : Fin M₀, ∑ w₂ : Fin M₂, C.enc₂ (w₀, w₂) i

private def codeMeanX₁GivenW₁ {M₀ M₁ M₂ n : ℕ}
    (C : PartiallyCognitiveCode M₀ M₁ M₂ n ℝ ℝ ℝ ℝ) (w₁ : Fin M₁) (i : Fin n) : ℝ :=
  (M₀ : ℝ)⁻¹ * ∑ w₀ : Fin M₀, C.enc₁ (w₀, w₁) i

private def codeMeanX₂GivenW₀ {M₀ M₁ M₂ n : ℕ}
    (C : PartiallyCognitiveCode M₀ M₁ M₂ n ℝ ℝ ℝ ℝ) (w₀ : Fin M₀) (i : Fin n) : ℝ :=
  (M₂ : ℝ)⁻¹ * ∑ w₂ : Fin M₂, C.enc₂ (w₀, w₂) i

private def codeVarX₁Cond {M₀ M₁ M₂ n : ℕ}
    (C : PartiallyCognitiveCode M₀ M₁ M₂ n ℝ ℝ ℝ ℝ) : ℝ :=
  ((n * M₀ * M₁ : ℕ) : ℝ)⁻¹ * ∑ i : Fin n, ∑ w₀ : Fin M₀, ∑ w₁ : Fin M₁,
    (C.enc₁ (w₀, w₁) i - codeMeanX₁GivenW₁ C w₁ i) ^ 2

private def codeBeta {M₀ M₁ M₂ n : ℕ}
    (P₁ : ℝ) (C : PartiallyCognitiveCode M₀ M₁ M₂ n ℝ ℝ ℝ ℝ) : ℝ :=
  if P₁ = 0 then 0 else codeVarX₁Cond C / P₁

private def codeVarX₂Tot {M₀ M₁ M₂ n : ℕ}
    (C : PartiallyCognitiveCode M₀ M₁ M₂ n ℝ ℝ ℝ ℝ) : ℝ :=
  ((n * M₀ * M₂ : ℕ) : ℝ)⁻¹ * ∑ i : Fin n, ∑ w₀ : Fin M₀, ∑ w₂ : Fin M₂,
    (C.enc₂ (w₀, w₂) i - codeMeanX₂ C i) ^ 2

private def codeVarX₂Mean {M₀ M₁ M₂ n : ℕ}
    (C : PartiallyCognitiveCode M₀ M₁ M₂ n ℝ ℝ ℝ ℝ) : ℝ :=
  ((n * M₀ : ℕ) : ℝ)⁻¹ * ∑ i : Fin n, ∑ w₀ : Fin M₀,
    (codeMeanX₂GivenW₀ C w₀ i - codeMeanX₂ C i) ^ 2

private lemma gaussCode_alpha_bounds
    {M₀ M₁ M₂ n : ℕ} [NeZero M₀] [NeZero M₁] [NeZero M₂] (hn : 1 ≤ n)
    {P₂ : ℝ} (hP₂ : 0 ≤ P₂) (C : PartiallyCognitiveCode M₀ M₁ M₂ n ℝ ℝ ℝ ℝ)
    (hpow₂ : HasBoundedBlockPower (gaussCodeMeasure M₀ M₁ M₂ n) n (gaussTxX₂ C) P₂) :
    codeAlpha P₂ C ∈ Set.Icc (0 : ℝ) 1 ∧
      h₂Avg C = 2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * (1 + codeAlpha P₂ C * P₂)) ∧
      codeVarX₂Tot C ≤ P₂ ∧
      codeVarX₂Mean C ≤ (1 - codeAlpha P₂ C) * P₂ := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have : Nonempty (Fin M₀) := Fin.pos_iff_nonempty.mp (NeZero.pos M₀)
  have : Nonempty (Fin M₂) := Fin.pos_iff_nonempty.mp (NeZero.pos M₂)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hM₀_pos : (0 : ℝ) < (M₀ : ℝ) := Nat.cast_pos.mpr (NeZero.pos M₀)
  have hM₂_pos : (0 : ℝ) < (M₂ : ℝ) := Nat.cast_pos.mpr (NeZero.pos M₂)
  set μ₂ := (PMF.uniformFintype (Fin M₂)).toMeasure
  let g₂ : Fin M₀ → Fin M₂ → (Fin n → ℝ) := fun w₀ w₂ j ↦ C.enc₂ (w₀, w₂) j
  have hstep_low : ∀ (w₀ : Fin M₀) (i : Fin n),
      2⁻¹ * Real.log (2 * Real.pi * Real.exp 1) ≤ h₂Step C w₀ i := by
    intro w₀ i
    dsimp only [h₂Step]
    rw [condDiffEntropyReal_def]
    have hint := integrable_toReal_diffEntropy_conv_gaussianReal
      (ae_of_all _ (memLp_id_two_finGaussStepXKernel μ₂ (g₂ w₀) i))
      (integrable_sq_finGaussStepXKernel μ₂ (g₂ w₀) i) zero_lt_one
    rw [Real.toNNReal_one] at hint
    have hm := integral_mono_ae (integrable_const _) hint (ae_of_all _ fun y ↦
      half_log_two_pi_exp_le_diffEntropy_conv_gaussianReal
        (memLp_id_two_finGaussStepXKernel μ₂ (g₂ w₀) i y))
    rw [integral_const, probReal_univ, smul_eq_mul, one_mul] at hm
    simpa only [kernelConv_apply, ← diffEntropy_def] using hm
  have havg_low : 2⁻¹ * Real.log (2 * Real.pi * Real.exp 1) ≤ h₂Avg C := by
    dsimp only [h₂Avg]
    have hs : ∑ i : Fin n, ∑ w₀ : Fin M₀, (2⁻¹ * Real.log (2 * Real.pi * Real.exp 1)) ≤
        ∑ i : Fin n, ∑ w₀ : Fin M₀, h₂Step C w₀ i :=
      Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun w₀ _ ↦ hstep_low w₀ i
    simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
    have hs2 := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ ((n : ℝ) * (M₀ : ℝ))⁻¹)
    have h1 : ((n : ℝ) * (M₀ : ℝ))⁻¹ *
        ((n : ℝ) * ((M₀ : ℝ) * (2⁻¹ * Real.log (2 * Real.pi * Real.exp 1)))) =
        2⁻¹ * Real.log (2 * Real.pi * Real.exp 1) := by
      field_simp [hn_pos.ne', hM₀_pos.ne']
    linarith
  let v₂Cond : Fin M₀ → Fin n → ℝ := fun w₀ i ↦
    (M₂ : ℝ)⁻¹ * ∑ w₂ : Fin M₂, (C.enc₂ (w₀, w₂) i - codeMeanX₂GivenW₀ C w₀ i) ^ 2
  have hw₀_up : ∀ w₀ : Fin M₀, (n : ℝ)⁻¹ * ∑ i : Fin n, h₂Step C w₀ i ≤
      2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * (1 + (n : ℝ)⁻¹ * ∑ i : Fin n, v₂Cond w₀ i)) := by
    intro w₀
    have hch := relDiffEntropy_finGaussMix_chainRule μ₂ (g₂ w₀)
    have hint_eq : ∀ i : Fin n,
        ∫ w₂ : Fin M₂, (g₂ w₀ w₂ i - codeMeanX₂GivenW₀ C w₀ i) ^ 2 ∂μ₂ ≤ v₂Cond w₀ i := by
      intro i
      rw [integral_fintype Integrable.of_finite]
      have hmeas : ∀ w₂ : Fin M₂, μ₂.real {w₂} = (M₂ : ℝ)⁻¹ := fun w₂ ↦ by
        rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton w₂),
          PMF.uniformFintype_apply, Fintype.card_fin, ENNReal.toReal_inv, ENNReal.toReal_natCast]
      simp_rw [smul_eq_mul, hmeas, ← Finset.mul_sum]
      exact le_rfl
    have hmix := inv_nat_mul_relDiffEntropy_finGaussMix_le μ₂ hn (g₂ w₀)
      (codeMeanX₂GivenW₀ C w₀) (v₂Cond w₀) hint_eq
    rw [hch] at hmix
    exact hmix
  let v₂CondAvg : ℝ := ((n * M₀ : ℕ) : ℝ)⁻¹ * ∑ i : Fin n, ∑ w₀ : Fin M₀, v₂Cond w₀ i
  have havg_up : h₂Avg C ≤ 2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * (1 + v₂CondAvg)) := by
    have hv_pos : ∀ w₀ : Fin M₀, 0 < 2 * Real.pi * Real.exp 1 *
        (1 + (n : ℝ)⁻¹ * ∑ i : Fin n, v₂Cond w₀ i) := fun w₀ ↦ by
      have h0 : 0 ≤ ∑ i : Fin n, v₂Cond w₀ i :=
        Finset.sum_nonneg fun i _ ↦ mul_nonneg (by positivity)
          (Finset.sum_nonneg fun w₂ _ ↦ sq_nonneg _)
      positivity
    have hj := avg_log_le (fun w₀ : Fin M₀ ↦
      2 * Real.pi * Real.exp 1 * (1 + (n : ℝ)⁻¹ * ∑ i : Fin n, v₂Cond w₀ i)) hv_pos
    rw [Fintype.card_fin] at hj
    have hs1 : (M₀ : ℝ)⁻¹ * ∑ w₀ : Fin M₀, ((n : ℝ)⁻¹ * ∑ i : Fin n, h₂Step C w₀ i) ≤
        2⁻¹ * ((M₀ : ℝ)⁻¹ * ∑ w₀ : Fin M₀, Real.log (2 * Real.pi * Real.exp 1 *
          (1 + (n : ℝ)⁻¹ * ∑ i : Fin n, v₂Cond w₀ i))) := by
      have hsum : ∑ w₀ : Fin M₀, ((n : ℝ)⁻¹ * ∑ i : Fin n, h₂Step C w₀ i) ≤
          2⁻¹ * ∑ w₀ : Fin M₀, Real.log (2 * Real.pi * Real.exp 1 *
            (1 + (n : ℝ)⁻¹ * ∑ i : Fin n, v₂Cond w₀ i)) :=
        (Finset.sum_le_sum fun w₀ _ ↦ hw₀_up w₀).trans_eq (Finset.mul_sum _ _ _).symm
      have hm := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hM₀_pos.le)
      linarith
    have hlhs : (M₀ : ℝ)⁻¹ * ∑ w₀ : Fin M₀, ((n : ℝ)⁻¹ * ∑ i : Fin n, h₂Step C w₀ i) =
        h₂Avg C := by
      simp_rw [← Finset.mul_sum]
      dsimp only [h₂Avg]
      rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin n))), ← mul_assoc,
        mul_comm (M₀ : ℝ)⁻¹ (n : ℝ)⁻¹, mul_inv]
    have hrhs : (M₀ : ℝ)⁻¹ * ∑ w₀ : Fin M₀, (2 * Real.pi * Real.exp 1 *
        (1 + (n : ℝ)⁻¹ * ∑ i : Fin n, v₂Cond w₀ i)) =
        2 * Real.pi * Real.exp 1 * (1 + v₂CondAvg) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      simp_rw [← Finset.mul_sum]
      rw [Finset.sum_comm]
      dsimp only [v₂CondAvg]
      simp_rw [Nat.cast_mul]
      field_simp [hn_pos.ne', hM₀_pos.ne']
    rw [hrhs] at hj
    linarith
  have hanova_i : ∀ i : Fin n,
      (((M₀ * M₂ : ℕ) : ℝ)⁻¹ * ∑ w₀ : Fin M₀, ∑ w₂ : Fin M₂,
        (C.enc₂ (w₀, w₂) i - codeMeanX₂ C i) ^ 2) =
      (M₀ : ℝ)⁻¹ * ∑ w₀ : Fin M₀, v₂Cond w₀ i +
        (M₀ : ℝ)⁻¹ * ∑ w₀ : Fin M₀, (codeMeanX₂GivenW₀ C w₀ i - codeMeanX₂ C i) ^ 2 := by
    intro i
    have ha := anova_prod_avg_sq (fun p : Fin M₀ × Fin M₂ ↦ C.enc₂ p i)
    simp_rw [Fintype.sum_prod_type, Fintype.card_prod, Fintype.card_fin] at ha
    dsimp only [codeMeanX₂GivenW₀, codeMeanX₂, v₂Cond]
    rw [← Finset.mul_sum, ← mul_assoc, ← mul_inv, ← Nat.cast_mul]
    exact ha
  have htot_le_sq_i : ∀ i : Fin n,
      (((M₀ * M₂ : ℕ) : ℝ)⁻¹ * ∑ w₀ : Fin M₀, ∑ w₂ : Fin M₂,
        (C.enc₂ (w₀, w₂) i - codeMeanX₂ C i) ^ 2) ≤
      ((M₀ * M₂ : ℕ) : ℝ)⁻¹ * ∑ w₀ : Fin M₀, ∑ w₂ : Fin M₂, (C.enc₂ (w₀, w₂) i) ^ 2 := by
    intro i
    have hc := sum_sub_sq_eq_sum_sub_mean_sq_add (fun p : Fin M₀ × Fin M₂ ↦ C.enc₂ p i) 0
    simp_rw [sub_zero, Fintype.sum_prod_type, Fintype.card_prod, Fintype.card_fin] at hc
    have hsq : 0 ≤ ((M₀ * M₂ : ℕ) : ℝ) * (codeMeanX₂ C i - 0) ^ 2 := by positivity
    have hsum_le : ∑ w₀ : Fin M₀, ∑ w₂ : Fin M₂, (C.enc₂ (w₀, w₂) i - codeMeanX₂ C i) ^ 2 ≤
        ∑ w₀ : Fin M₀, ∑ w₂ : Fin M₂, (C.enc₂ (w₀, w₂) i) ^ 2 := by
      have hm : ((M₀ * M₂ : ℕ) : ℝ)⁻¹ * ∑ x : Fin M₀, ∑ y : Fin M₂, C.enc₂ (x, y) i =
          codeMeanX₂ C i := rfl
      rw [hm] at hc
      linarith
    exact mul_le_mul_of_nonneg_left hsum_le (by positivity)
  have hpow_sum : (n : ℝ)⁻¹ * ∑ i : Fin n,
      (((M₀ * M₂ : ℕ) : ℝ)⁻¹ * ∑ w₀ : Fin M₀, ∑ w₂ : Fin M₂, (C.enc₂ (w₀, w₂) i) ^ 2) ≤ P₂ := by
    rw [hasBoundedBlockPower_gaussTxX₂_iff, Fintype.sum_prod_type] at hpow₂
    have heq : (n : ℝ)⁻¹ * ∑ i : Fin n, (((M₀ * M₂ : ℕ) : ℝ)⁻¹ *
        ∑ w₀ : Fin M₀, ∑ w₂ : Fin M₂, (C.enc₂ (w₀, w₂) i) ^ 2) =
        (∑ x : Fin M₀, ∑ x_1 : Fin M₂, ∑ i : Fin n, (C.enc₂ (x, x_1) i) ^ 2) /
          (((M₀ * M₂ : ℕ) : ℝ) * (n : ℝ)) := by
      rw [← Finset.mul_sum]
      simp_rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
        (f := fun (i : Fin n) (w₀ : Fin M₀) ↦ _)]
      simp_rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
        (f := fun (i : Fin n) (w₂ : Fin M₂) ↦ _)]
      ring
    linarith
  have hanova_avg : v₂CondAvg + codeVarX₂Mean C = codeVarX₂Tot C := by
    have hsum := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl fun i _ ↦ hanova_i i
    rw [Finset.sum_add_distrib] at hsum
    have hm := congrArg (fun x ↦ (n : ℝ)⁻¹ * x) hsum
    rw [mul_add] at hm
    have h1 : (n : ℝ)⁻¹ * ∑ i : Fin n, (M₀ : ℝ)⁻¹ * ∑ w₀ : Fin M₀, v₂Cond w₀ i = v₂CondAvg := by
      dsimp only [v₂CondAvg]
      simp_rw [Nat.cast_mul, mul_inv]
      rw [← Finset.mul_sum]
      ring
    have h2 : (n : ℝ)⁻¹ * ∑ i : Fin n, (M₀ : ℝ)⁻¹ * ∑ w₀ : Fin M₀,
        (codeMeanX₂GivenW₀ C w₀ i - codeMeanX₂ C i) ^ 2 = codeVarX₂Mean C := by
      dsimp only [codeVarX₂Mean]
      simp_rw [Nat.cast_mul, mul_inv]
      rw [← Finset.mul_sum]
      ring
    have h3 : (n : ℝ)⁻¹ * ∑ i : Fin n, ((M₀ * M₂ : ℕ) : ℝ)⁻¹ * ∑ w₀ : Fin M₀, ∑ w₂ : Fin M₂,
        (C.enc₂ (w₀, w₂) i - codeMeanX₂ C i) ^ 2 = codeVarX₂Tot C := by
      dsimp only [codeVarX₂Tot]
      simp_rw [Nat.cast_mul, mul_inv]
      rw [← Finset.mul_sum]
      ring
    linarith
  have htot_le : codeVarX₂Tot C ≤ P₂ := by
    have hs := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ htot_le_sq_i i)
      (inv_nonneg.mpr hn_pos.le)
    have h3 : (n : ℝ)⁻¹ * ∑ i : Fin n, ((M₀ * M₂ : ℕ) : ℝ)⁻¹ * ∑ w₀ : Fin M₀, ∑ w₂ : Fin M₂,
        (C.enc₂ (w₀, w₂) i - codeMeanX₂ C i) ^ 2 = codeVarX₂Tot C := by
      dsimp only [codeVarX₂Tot]
      simp_rw [Nat.cast_mul, mul_inv]
      rw [← Finset.mul_sum]
      ring
    linarith
  have h2pi_pos : 0 < 2 * Real.pi * Real.exp 1 := by positivity
  have hexp_low : 0 ≤ (Real.exp (2 * h₂Avg C) / (2 * Real.pi * Real.exp 1)) - 1 := by
    have hle : Real.log (2 * Real.pi * Real.exp 1) ≤ 2 * h₂Avg C := by linarith
    have hexp := Real.exp_le_exp.mpr hle
    rw [Real.exp_log h2pi_pos] at hexp
    rw [sub_nonneg, one_le_div h2pi_pos]
    exact hexp
  have hexp_up : (Real.exp (2 * h₂Avg C) / (2 * Real.pi * Real.exp 1)) - 1 ≤ v₂CondAvg := by
    have hv_nn : 0 ≤ v₂CondAvg := by
      dsimp only [v₂CondAvg, v₂Cond]
      positivity
    have hle : 2 * h₂Avg C ≤ Real.log (2 * Real.pi * Real.exp 1 * (1 + v₂CondAvg)) := by linarith
    have hexp := Real.exp_le_exp.mpr hle
    rw [Real.exp_log (by positivity)] at hexp
    rw [sub_le_iff_le_add', div_le_iff₀ h2pi_pos]
    linarith
  have hv₂Mean_nn : 0 ≤ codeVarX₂Mean C := by
    dsimp only [codeVarX₂Mean]
    positivity
  have hα_mem : codeAlpha P₂ C ∈ Set.Icc (0 : ℝ) 1 := by
    dsimp only [codeAlpha]
    split_ifs with hP₂0
    · exact ⟨le_rfl, zero_le_one⟩
    · have hP₂_pos : 0 < P₂ := lt_of_le_of_ne hP₂ (Ne.symm hP₂0)
      refine ⟨div_nonneg hexp_low hP₂_pos.le, (div_le_one hP₂_pos).mpr (by linarith)⟩
  have hα_prod : codeAlpha P₂ C * P₂ =
      (Real.exp (2 * h₂Avg C) / (2 * Real.pi * Real.exp 1)) - 1 := by
    dsimp only [codeAlpha]
    split_ifs with hP₂0
    · subst hP₂0
      have hv_nn : 0 ≤ v₂CondAvg := by dsimp only [v₂CondAvg, v₂Cond]; positivity
      have hv0 : v₂CondAvg = 0 := by linarith
      rw [hv0] at hexp_up
      linarith
    · exact div_mul_cancel₀ _ hP₂0
  have hh₂_eq : h₂Avg C =
    2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * (1 + codeAlpha P₂ C * P₂)) := by
    have harg : 2 * Real.pi * Real.exp 1 * (1 + codeAlpha P₂ C * P₂) = Real.exp (2 * h₂Avg C) := by
      rw [hα_prod]
      field_simp [h2pi_pos.ne']
      ring
    rw [harg, Real.log_exp]
    ring
  refine ⟨hα_mem, hh₂_eq, htot_le, ?_⟩
  linarith

private lemma gaussCode_y1_cond_entropy_lower
    {M₀ M₁ M₂ n : ℕ} [NeZero M₀] [NeZero M₁] [NeZero M₂] (hn : 1 ≤ n)
    {P₂ b : ℝ} (hP₂ : 0 ≤ P₂) (hb : |b| < 1)
    (C : PartiallyCognitiveCode M₀ M₁ M₂ n ℝ ℝ ℝ ℝ)
    (hh₂_eq : h₂Avg C = 2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * (1 + codeAlpha P₂ C * P₂)))
    (hα_nn : 0 ≤ codeAlpha P₂ C) :
    2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * (1 + |b| ^ 2 * codeAlpha P₂ C * P₂)) ≤
      ((n * M₀ * M₁ : ℕ) : ℝ)⁻¹ * ∑ w₀ : Fin M₀, ∑ w₁ : Fin M₁,
        (relDiffEntropy volume (finGaussMix (PMF.uniformFintype (Fin M₂)).toMeasure
          (fun w₂ ↦ WithLp.toLp 2 fun i ↦ C.enc₁ (w₀, w₁) i + b * C.enc₂ (w₀, w₂) i))).toReal := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have : Nonempty (Fin M₀) := Fin.pos_iff_nonempty.mp (NeZero.pos M₀)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hM₀_pos : (0 : ℝ) < (M₀ : ℝ) := Nat.cast_pos.mpr (NeZero.pos M₀)
  have hM₁_pos : (0 : ℝ) < (M₁ : ℝ) := Nat.cast_pos.mpr (NeZero.pos M₁)
  set μ₂ := (PMF.uniformFintype (Fin M₂)).toMeasure
  let g₂ : Fin M₀ → Fin M₂ → (Fin n → ℝ) := fun w₀ w₂ j ↦ C.enc₂ (w₀, w₂) j
  have hb2_lt : b ^ 2 < 1 := by
    rw [← sq_abs]
    exact (sq_lt_one_iff₀ (abs_nonneg b)).mpr hb
  set c : ℝ := 2 * Real.pi * Real.exp 1 * (1 - b ^ 2)
  have hc_pos : 0 < c := by dsimp only [c]; positivity
  have hw₀_step : ∀ (w₀ : Fin M₀) (i : Fin n),
      2⁻¹ * Real.log (b ^ 2 * Real.exp (2 * h₂Step C w₀ i) + c) ≤
        condDiffEntropyReal volume (finGaussPrefixMix μ₂ (g₂ w₀) i.1 i.2.le)
          (kernelConv ((finGaussStepXKernel μ₂ (g₂ w₀) i).map (b * ·)) (gaussianReal 0 1)) := by
    intro w₀ i
    have hepi := condDiffEntropyReal_gaussianSmoothed_epi
      (ae_of_all _ (memLp_id_two_finGaussStepXKernel μ₂ (g₂ w₀) i))
      (integrable_sq_finGaussStepXKernel μ₂ (g₂ w₀) i) hb
    simpa only [h₂Step, condDiffEntropyReal_def, kernelConv_apply,
      Kernel.map_apply _ (measurable_const_mul b), ← diffEntropy_def, c, μ₂, g₂] using hepi
  have hw₀_sum : ∀ w₀ : Fin M₀,
      ∑ i : Fin n, 2⁻¹ * Real.log (b ^ 2 * Real.exp (2 * h₂Step C w₀ i) + c) ≤
        (relDiffEntropy volume (finGaussMix μ₂
          (fun w₂ ↦ WithLp.toLp 2 fun i ↦ b * C.enc₂ (w₀, w₂) i))).toReal := by
    intro w₀
    exact (Finset.sum_le_sum fun i _ ↦ hw₀_step w₀ i).trans
      (sum_condDiffEntropyReal_degraded_le μ₂ (g₂ w₀) hb)
  have hshift_eq : ∀ (w₀ : Fin M₀) (w₁ : Fin M₁),
      (relDiffEntropy volume (finGaussMix μ₂
        (fun w₂ ↦ WithLp.toLp 2 fun i ↦ C.enc₁ (w₀, w₁) i + b * C.enc₂ (w₀, w₂) i))).toReal =
      (relDiffEntropy volume (finGaussMix μ₂
        (fun w₂ ↦ WithLp.toLp 2 fun i ↦ b * C.enc₂ (w₀, w₂) i))).toReal := by
    intro w₀ w₁
    have hfun : (fun w₂ : Fin M₂ ↦
        WithLp.toLp 2 fun i ↦ C.enc₁ (w₀, w₁) i + b * C.enc₂ (w₀, w₂) i) =
        fun w₂ ↦ (WithLp.toLp 2 fun i ↦ b * C.enc₂ (w₀, w₂) i) +
          WithLp.toLp 2 (C.enc₁ (w₀, w₁)) := by
      funext w₂; ext i; simp [add_comm]
    rw [hfun, relDiffEntropy_finGaussMix_add_const]
  have hconv := (convexOn_half_log_sq_mul_exp_add b hc_pos).map_sum_le
    (t := Finset.univ)
    (w := fun _ : Fin n × Fin M₀ ↦ ((n : ℝ) * (M₀ : ℝ))⁻¹)
    (p := fun q : Fin n × Fin M₀ ↦ h₂Step C q.2 q.1)
    (fun _ _ ↦ by positivity)
    (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul,
      mul_inv_cancel₀ (mul_ne_zero hn_pos.ne' hM₀_pos.ne')])
    (fun _ _ ↦ mem_univ _)
  have hp_avg : (∑ q : Fin n × Fin M₀, ((n : ℝ) * (M₀ : ℝ))⁻¹ • h₂Step C q.2 q.1) =
      h₂Avg C := by
    rw [Fintype.sum_prod_type]
    simp_rw [smul_eq_mul, ← Finset.mul_sum]
    rfl
  rw [hp_avg, Fintype.sum_prod_type] at hconv
  simp_rw [smul_eq_mul, ← Finset.mul_sum] at hconv
  have hsum_le : ((n : ℝ) * (M₀ : ℝ))⁻¹ *
      ∑ i : Fin n, ∑ w₀ : Fin M₀, 2⁻¹ * Real.log (b ^ 2 * Real.exp (2 * h₂Step C w₀ i) + c) ≤
      ((n * M₀ * M₁ : ℕ) : ℝ)⁻¹ * ∑ w₀ : Fin M₀, ∑ w₁ : Fin M₁,
        (relDiffEntropy volume (finGaussMix μ₂ (fun w₂ ↦
          WithLp.toLp 2 fun i ↦ C.enc₁ (w₀, w₁) i + b * C.enc₂ (w₀, w₂) i))).toReal := by
    rw [Finset.sum_comm]
    have hs1 : ∑ w₀ : Fin M₀, ∑ i : Fin n,
        2⁻¹ * Real.log (b ^ 2 * Real.exp (2 * h₂Step C w₀ i) + c) ≤
        ∑ w₀ : Fin M₀, (relDiffEntropy volume (finGaussMix μ₂
          (fun w₂ ↦ WithLp.toLp 2 fun i ↦ b * C.enc₂ (w₀, w₂) i))).toReal :=
      Finset.sum_le_sum fun w₀ _ ↦ hw₀_sum w₀
    have hs2 := mul_le_mul_of_nonneg_left hs1 (by positivity : 0 ≤ ((n : ℝ) * (M₀ : ℝ))⁻¹)
    have hrhs_eq : ((n : ℝ) * (M₀ : ℝ))⁻¹ * ∑ w₀ : Fin M₀, (relDiffEntropy volume (finGaussMix μ₂
        (fun w₂ ↦ WithLp.toLp 2 fun i ↦ b * C.enc₂ (w₀, w₂) i))).toReal =
        ((n * M₀ * M₁ : ℕ) : ℝ)⁻¹ * ∑ w₀ : Fin M₀, ∑ w₁ : Fin M₁,
          (relDiffEntropy volume (finGaussMix μ₂ (fun w₂ ↦
            WithLp.toLp 2 fun i ↦ C.enc₁ (w₀, w₁) i + b * C.enc₂ (w₀, w₂) i))).toReal := by
      simp_rw [hshift_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← Finset.mul_sum]
      simp_rw [Nat.cast_mul]
      field_simp [hn_pos.ne', hM₀_pos.ne', hM₁_pos.ne']
    linarith
  have hexp_h₂ : Real.exp (2 * h₂Avg C) =
      2 * Real.pi * Real.exp 1 * (1 + codeAlpha P₂ C * P₂) := by
    rw [hh₂_eq, show 2 * (2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * (1 + codeAlpha P₂ C * P₂))) =
      Real.log (2 * Real.pi * Real.exp 1 * (1 + codeAlpha P₂ C * P₂)) by ring,
      Real.exp_log (by positivity)]
  have halg : b ^ 2 * Real.exp (2 * h₂Avg C) + c =
      2 * Real.pi * Real.exp 1 * (1 + |b| ^ 2 * codeAlpha P₂ C * P₂) := by
    rw [hexp_h₂, sq_abs]
    dsimp only [c]
    ring
  rw [halg] at hconv
  simp_rw [← Finset.mul_sum] at hsum_le
  exact hconv.trans hsum_le

end FiniteBlocklengthHelpers

/-! ### 2. Operational Fano Outer Bound and Theorem 2 -/

section MainTheorems

/-- **Finite-blocklength operational single-letter outer bound (`ISIT_ver.tex:268-348`)**:
for any Gaussian partially cognitive block code `C` of block length `n ≥ 1` satisfying average block
power constraints `(P₁, P₂)` under weak interference `|b| < 1`, there exist power-split
parameters `(α, β) ∈ [0, 1]^2` such that the Fano-adjusted rates satisfy the outer-region bounds
`gaussianOuterR0Bound P₁ P₂ |b| α β`, `gaussianOuterSumBound P₁ P₂ |b| α β`, and
`gaussianOuterR2Bound P₂ α`. -/
theorem gaussCode_fano_outer_bound
    {M₀ M₁ M₂ n : ℕ} [NeZero M₀] [NeZero M₁] [NeZero M₂] (hn : 1 ≤ n)
    {P₁ P₂ a b : ℝ} (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) (hb : |b| < 1)
    (C : PartiallyCognitiveCode M₀ M₁ M₂ n ℝ ℝ ℝ ℝ)
    (hdec₁ : Measurable C.dec₁) (hdec₂ : Measurable C.dec₂)
    (hpow : HasGaussianCodePower C P₁ P₂) :
    ∃ α ∈ Set.Icc (0 : ℝ) 1, ∃ β ∈ Set.Icc (0 : ℝ) 1,
      (1 - gaussErrProb₀ b C) * blockRate M₀ n -
          (n : ℝ)⁻¹ * Real.binEntropy (gaussErrProb₀ b C) ≤
        gaussianOuterR0Bound P₁ P₂ |b| α β ∧
      (1 - gaussErrProb₀ b C) * blockRate M₀ n +
          (1 - gaussErrProb₁ b C) * blockRate M₁ n -
          (n : ℝ)⁻¹ * (Real.binEntropy (gaussErrProb₀ b C) +
            Real.binEntropy (gaussErrProb₁ b C)) ≤
        gaussianOuterSumBound P₁ P₂ |b| α β ∧
      (1 - gaussErrProb₂ a C) * blockRate M₂ n -
          (n : ℝ)⁻¹ * Real.binEntropy (gaussErrProb₂ a C) ≤
        gaussianOuterR2Bound P₂ α := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have : Nonempty (Fin M₀) := Fin.pos_iff_nonempty.mp (NeZero.pos M₀)
  have : Nonempty (Fin M₁) := Fin.pos_iff_nonempty.mp (NeZero.pos M₁)
  have : Nonempty (Fin M₂) := Fin.pos_iff_nonempty.mp (NeZero.pos M₂)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hM₀_pos : (0 : ℝ) < (M₀ : ℝ) := Nat.cast_pos.mpr (NeZero.pos M₀)
  have hM₁_pos : (0 : ℝ) < (M₁ : ℝ) := Nat.cast_pos.mpr (NeZero.pos M₁)
  have hM₂_pos : (0 : ℝ) < (M₂ : ℝ) := Nat.cast_pos.mpr (NeZero.pos M₂)
  rw [hasGaussianCodePower_iff] at hpow
  obtain ⟨hpow₁, hpow₂⟩ := hpow
  obtain ⟨hα_mem, hh₂_eq, hv₂Tot_le, hv₂Mean_le⟩ :=
    gaussCode_alpha_bounds hn hP₂ C hpow₂
  set α := codeAlpha P₂ C
  set β := codeBeta P₁ C
  have hanova₁_i : ∀ i : Fin n,
      (((M₀ * M₁ : ℕ) : ℝ)⁻¹ * ∑ w₀ : Fin M₀, ∑ w₁ : Fin M₁,
        (C.enc₁ (w₀, w₁) i - codeMeanX₁ C i) ^ 2) =
      (((M₀ * M₁ : ℕ) : ℝ)⁻¹ * ∑ w₁ : Fin M₁, ∑ w₀ : Fin M₀,
        (C.enc₁ (w₀, w₁) i - codeMeanX₁GivenW₁ C w₁ i) ^ 2) +
      (M₁ : ℝ)⁻¹ * ∑ w₁ : Fin M₁, (codeMeanX₁GivenW₁ C w₁ i - codeMeanX₁ C i) ^ 2 := by
    intro i
    have ha := anova_prod_avg_sq (fun p : Fin M₁ × Fin M₀ ↦ C.enc₁ (p.2, p.1) i)
    simp_rw [Fintype.sum_prod_type, Fintype.card_prod, Fintype.card_fin] at ha
    dsimp only [codeMeanX₁GivenW₁, codeMeanX₁]
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin M₀))), mul_comm M₀ M₁]
    exact ha
  have hv₁Tot_le_sq_i : ∀ i : Fin n,
      (((M₀ * M₁ : ℕ) : ℝ)⁻¹ * ∑ w₀ : Fin M₀, ∑ w₁ : Fin M₁,
        (C.enc₁ (w₀, w₁) i - codeMeanX₁ C i) ^ 2) ≤
      ((M₀ * M₁ : ℕ) : ℝ)⁻¹ * ∑ w₀ : Fin M₀, ∑ w₁ : Fin M₁, (C.enc₁ (w₀, w₁) i) ^ 2 := by
    intro i
    have hc := sum_sub_sq_eq_sum_sub_mean_sq_add (fun p : Fin M₀ × Fin M₁ ↦ C.enc₁ p i) 0
    simp_rw [sub_zero, Fintype.sum_prod_type, Fintype.card_prod, Fintype.card_fin] at hc
    have hsq : 0 ≤ ((M₀ * M₁ : ℕ) : ℝ) * (codeMeanX₁ C i - 0) ^ 2 := by positivity
    have hsum_le : ∑ w₀ : Fin M₀, ∑ w₁ : Fin M₁, (C.enc₁ (w₀, w₁) i - codeMeanX₁ C i) ^ 2 ≤
        ∑ w₀ : Fin M₀, ∑ w₁ : Fin M₁, (C.enc₁ (w₀, w₁) i) ^ 2 := by
      have hm : ((M₀ * M₁ : ℕ) : ℝ)⁻¹ * ∑ x : Fin M₀, ∑ y : Fin M₁, C.enc₁ (x, y) i =
          codeMeanX₁ C i := rfl
      rw [hm] at hc
      linarith
    exact mul_le_mul_of_nonneg_left hsum_le (by positivity)
  let v₁TotAvg : ℝ := ((n * M₀ * M₁ : ℕ) : ℝ)⁻¹ * ∑ i : Fin n, ∑ w₀ : Fin M₀, ∑ w₁ : Fin M₁,
    (C.enc₁ (w₀, w₁) i - codeMeanX₁ C i) ^ 2
  have hv₁Tot_le : v₁TotAvg ≤ P₁ := by
    rw [hasBoundedBlockPower_gaussTxX₁_iff, Fintype.sum_prod_type] at hpow₁
    have hs := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hv₁Tot_le_sq_i i)
      (inv_nonneg.mpr hn_pos.le)
    have h1 : (n : ℝ)⁻¹ * ∑ i : Fin n, ((M₀ * M₁ : ℕ) : ℝ)⁻¹ * ∑ w₀ : Fin M₀, ∑ w₁ : Fin M₁,
        (C.enc₁ (w₀, w₁) i - codeMeanX₁ C i) ^ 2 = v₁TotAvg := by
      dsimp only [v₁TotAvg]
      simp_rw [Nat.cast_mul, mul_inv]
      rw [← Finset.mul_sum]
      ring
    have h2 : (n : ℝ)⁻¹ * ∑ i : Fin n, ((M₀ * M₁ : ℕ) : ℝ)⁻¹ * ∑ w₀ : Fin M₀, ∑ w₁ : Fin M₁,
        (C.enc₁ (w₀, w₁) i) ^ 2 =
        (∑ x : Fin M₀, ∑ x_1 : Fin M₁, ∑ i : Fin n, (C.enc₁ (x, x_1) i) ^ 2) /
          (((M₀ * M₁ : ℕ) : ℝ) * (n : ℝ)) := by
      rw [← Finset.mul_sum]
      simp_rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
        (f := fun (i : Fin n) (w₀ : Fin M₀) ↦ _)]
      simp_rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
        (f := fun (i : Fin n) (w₁ : Fin M₁) ↦ _)]
      ring
    linarith
  have hv₁Cond_le_Tot : codeVarX₁Cond C ≤ v₁TotAvg := by
    have hpt : ∀ i : Fin n,
        (((M₀ * M₁ : ℕ) : ℝ)⁻¹ * ∑ w₁ : Fin M₁, ∑ w₀ : Fin M₀,
          (C.enc₁ (w₀, w₁) i - codeMeanX₁GivenW₁ C w₁ i) ^ 2) ≤
        (((M₀ * M₁ : ℕ) : ℝ)⁻¹ * ∑ w₀ : Fin M₀, ∑ w₁ : Fin M₁,
          (C.enc₁ (w₀, w₁) i - codeMeanX₁ C i) ^ 2) := by
      intro i
      have h0 : 0 ≤ (M₁ : ℝ)⁻¹ * ∑ w₁ : Fin M₁, (codeMeanX₁GivenW₁ C w₁ i - codeMeanX₁ C i) ^ 2 :=
        by positivity
      linarith [hanova₁_i i]
    have hs := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hpt i)
      (inv_nonneg.mpr hn_pos.le)
    have h1 : (n : ℝ)⁻¹ * ∑ i : Fin n, ((M₀ * M₁ : ℕ) : ℝ)⁻¹ * ∑ w₁ : Fin M₁, ∑ w₀ : Fin M₀,
        (C.enc₁ (w₀, w₁) i - codeMeanX₁GivenW₁ C w₁ i) ^ 2 = codeVarX₁Cond C := by
      dsimp only [codeVarX₁Cond]
      simp_rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
        (f := fun (w₁ : Fin M₁) (w₀ : Fin M₀) ↦ _)]
      simp_rw [Nat.cast_mul, mul_inv]
      rw [← Finset.mul_sum]
      ring
    have h2 : (n : ℝ)⁻¹ * ∑ i : Fin n, ((M₀ * M₁ : ℕ) : ℝ)⁻¹ * ∑ w₀ : Fin M₀, ∑ w₁ : Fin M₁,
        (C.enc₁ (w₀, w₁) i - codeMeanX₁ C i) ^ 2 = v₁TotAvg := by
      dsimp only [v₁TotAvg]
      simp_rw [Nat.cast_mul, mul_inv]
      rw [← Finset.mul_sum]
      ring
    linarith
  have hv₁Cond_nn : 0 ≤ codeVarX₁Cond C := by dsimp only [codeVarX₁Cond]; positivity
  have hβ_mem : β ∈ Set.Icc (0 : ℝ) 1 := by
    dsimp only [β, codeBeta]
    split_ifs with hP₁0
    · exact ⟨le_rfl, zero_le_one⟩
    · have hP₁_pos : 0 < P₁ := lt_of_le_of_ne hP₁ (Ne.symm hP₁0)
      refine ⟨div_nonneg hv₁Cond_nn hP₁_pos.le, (div_le_one hP₁_pos).mpr (by linarith)⟩
  have hβ_prod : codeVarX₁Cond C = β * P₁ := by
    dsimp only [β, codeBeta]
    split_ifs with hP₁0
    · subst hP₁0
      have hv0 : codeVarX₁Cond C = 0 := by linarith
      rw [hv0, zero_mul]
    · exact (div_mul_cancel₀ _ hP₁0).symm
  let c₁₂Avg : ℝ := ((n * M₀ * M₁ : ℕ) : ℝ)⁻¹ * ∑ i : Fin n, ∑ w₀ : Fin M₀, ∑ w₁ : Fin M₁,
    (C.enc₁ (w₀, w₁) i - codeMeanX₁GivenW₁ C w₁ i) * (codeMeanX₂GivenW₀ C w₀ i - codeMeanX₂ C i)
  have hc₁₂_cs : 2 * b * c₁₂Avg ≤ 2 * |b| * Real.sqrt (β * (1 - α) * P₁ * P₂) := by
    let I := Fin n × Fin M₀ × Fin M₁
    let f : I → ℝ := fun q ↦ C.enc₁ (q.2.1, q.2.2) q.1 - codeMeanX₁GivenW₁ C q.2.2 q.1
    let g : I → ℝ := fun q ↦ codeMeanX₂GivenW₀ C q.2.1 q.1 - codeMeanX₂ C q.1
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f g
    have hsum_fg : ∑ q : I, f q * g q = ((n * M₀ * M₁ : ℕ) : ℝ) * c₁₂Avg := by
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      dsimp only [c₁₂Avg, f, g]
      rw [Nat.cast_mul, Nat.cast_mul]
      field_simp [hn_pos.ne', hM₀_pos.ne', hM₁_pos.ne']
    have hsum_ff : ∑ q : I, f q ^ 2 = ((n * M₀ * M₁ : ℕ) : ℝ) * codeVarX₁Cond C := by
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      dsimp only [codeVarX₁Cond, f]
      rw [Nat.cast_mul, Nat.cast_mul]
      field_simp [hn_pos.ne', hM₀_pos.ne', hM₁_pos.ne']
    have hsum_gg : ∑ q : I, g q ^ 2 = ((n * M₀ * M₁ : ℕ) : ℝ) * codeVarX₂Mean C := by
      dsimp only [codeVarX₂Mean, g]
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← Finset.mul_sum]
      simp_rw [Nat.cast_mul]
      field_simp [hn_pos.ne', hM₀_pos.ne', hM₁_pos.ne']
    rw [hsum_fg, hsum_ff, hsum_gg] at hcs
    have hN_pos : 0 < ((n * M₀ * M₁ : ℕ) : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_mul]
      exact mul_pos (mul_pos hn_pos hM₀_pos) hM₁_pos
    have hc_sq : c₁₂Avg ^ 2 ≤ codeVarX₁Cond C * codeVarX₂Mean C := by
      have h1 : ((n * M₀ * M₁ : ℕ) : ℝ) ^ 2 * c₁₂Avg ^ 2 ≤
          ((n * M₀ * M₁ : ℕ) : ℝ) ^ 2 * (codeVarX₁Cond C * codeVarX₂Mean C) := by
        linarith
      exact le_of_mul_le_mul_left h1 (sq_pos_of_pos hN_pos)
    have hprod_le : codeVarX₁Cond C * codeVarX₂Mean C ≤ β * (1 - α) * P₁ * P₂ := by
      have hv2_nn : 0 ≤ codeVarX₂Mean C := by dsimp only [codeVarX₂Mean]; positivity
      calc codeVarX₁Cond C * codeVarX₂Mean C
          ≤ (β * P₁) * ((1 - α) * P₂) := by
            rw [hβ_prod]
            exact mul_le_mul_of_nonneg_left hv₂Mean_le (mul_nonneg hβ_mem.1 hP₁)
        _ = β * (1 - α) * P₁ * P₂ := by ring
    have habs_le : |c₁₂Avg| ≤ Real.sqrt (β * (1 - α) * P₁ * P₂) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (hc_sq.trans hprod_le)
    have h1 : b * c₁₂Avg ≤ |b| * |c₁₂Avg| := (le_abs_self _).trans_eq (abs_mul b c₁₂Avg)
    have h2 : |b| * |c₁₂Avg| ≤ |b| * Real.sqrt (β * (1 - α) * P₁ * P₂) :=
      mul_le_mul_of_nonneg_left habs_le (abs_nonneg b)
    linarith
  set μ₂ := (PMF.uniformFintype (Fin M₂)).toMeasure
  set μ₀₂ := (PMF.uniformFintype (Fin M₀ × Fin M₂)).toMeasure
  set μ₀₁₂ := (PMF.uniformFintype (Fin M₀ × Fin M₁ × Fin M₂)).toMeasure
  let g₁ : Fin M₀ → Fin M₁ → Fin M₂ → (Fin n → ℝ) :=
    fun w₀ w₁ w₂ i ↦ C.enc₁ (w₀, w₁) i + b * C.enc₂ (w₀, w₂) i
  obtain ⟨hfano₀, hfanoSum⟩ := gaussCode_r0_sum_fano_entropies hn b C hdec₁
  have hcond_low := gaussCode_y1_cond_entropy_lower hn hP₂ hb C hh₂_eq hα_mem.1
  have hy₁_sum_up : (n : ℝ)⁻¹ * (relDiffEntropy volume (finGaussMix μ₀₁₂
      (fun w ↦ WithLp.toLp 2 (g₁ w.1 w.2.1 w.2.2)))).toReal ≤
      2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 *
        (1 + P₁ + |b| ^ 2 * P₂ + 2 * |b| * Real.sqrt (β * (1 - α) * P₁ * P₂))) := by
    let v : Fin n → ℝ := fun i ↦
      ((M₀ * M₁ * M₂ : ℕ) : ℝ)⁻¹ * ∑ w₀ : Fin M₀, ∑ w₁ : Fin M₁, ∑ w₂ : Fin M₂,
        ((C.enc₁ (w₀, w₁) i - codeMeanX₁ C i) + b * (C.enc₂ (w₀, w₂) i - codeMeanX₂ C i)) ^ 2
    have hv_eq : ∀ i : Fin n, ∫ w : Fin M₀ × Fin M₁ × Fin M₂,
        (g₁ w.1 w.2.1 w.2.2 i - (codeMeanX₁ C i + b * codeMeanX₂ C i)) ^ 2 ∂μ₀₁₂ ≤ v i := by
      intro i
      rw [integral_fintype Integrable.of_finite]
      have hmeas : ∀ w : Fin M₀ × Fin M₁ × Fin M₂,
          μ₀₁₂.real {w} = ((M₀ * M₁ * M₂ : ℕ) : ℝ)⁻¹ := fun w ↦ by
        rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton w),
          PMF.uniformFintype_apply, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin,
          Fintype.card_fin, Fintype.card_fin, mul_assoc, ENNReal.toReal_inv, ENNReal.toReal_natCast]
      simp_rw [smul_eq_mul, hmeas, ← Finset.mul_sum]
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      have hid : ∀ (w₀ : Fin M₀) (w₁ : Fin M₁) (w₂ : Fin M₂),
          (g₁ w₀ w₁ w₂ i - (codeMeanX₁ C i + b * codeMeanX₂ C i)) ^ 2 =
          ((C.enc₁ (w₀, w₁) i - codeMeanX₁ C i) + b * (C.enc₂ (w₀, w₂) i - codeMeanX₂ C i)) ^ 2 :=
        fun w₀ w₁ w₂ ↦ by dsimp only [g₁]; ring
      simp_rw [hid]
      exact le_rfl
    have hmix := inv_nat_mul_relDiffEntropy_finGaussMix_le μ₀₁₂ hn
      (fun w ↦ g₁ w.1 w.2.1 w.2.2) (fun i ↦ codeMeanX₁ C i + b * codeMeanX₂ C i) v hv_eq
    have hv_avg : (n : ℝ)⁻¹ * ∑ i : Fin n, v i =
        v₁TotAvg + b ^ 2 * codeVarX₂Tot C + 2 * b * c₁₂Avg := by
      have hexp : ∀ (i : Fin n) (w₀ : Fin M₀) (w₁ : Fin M₁) (w₂ : Fin M₂),
          ((C.enc₁ (w₀, w₁) i - codeMeanX₁ C i) + b * (C.enc₂ (w₀, w₂) i - codeMeanX₂ C i)) ^ 2 =
          (C.enc₁ (w₀, w₁) i - codeMeanX₁ C i) ^ 2 +
            b ^ 2 * (C.enc₂ (w₀, w₂) i - codeMeanX₂ C i) ^ 2 +
            2 * b * ((C.enc₁ (w₀, w₁) i - codeMeanX₁ C i) *
              (C.enc₂ (w₀, w₂) i - codeMeanX₂ C i)) := fun i w₀ w₁ w₂ ↦ by ring
      have hc_eq : c₁₂Avg = ((n * M₀ * M₁ * M₂ : ℕ) : ℝ)⁻¹ *
          ∑ i : Fin n, ∑ w₀ : Fin M₀, ∑ w₁ : Fin M₁, ∑ w₂ : Fin M₂,
            (C.enc₁ (w₀, w₁) i - codeMeanX₁ C i) * (C.enc₂ (w₀, w₂) i - codeMeanX₂ C i) := by
        have hinner : ∀ (i : Fin n) (w₀ : Fin M₀) (w₁ : Fin M₁),
            ∑ w₂ : Fin M₂, (C.enc₁ (w₀, w₁) i - codeMeanX₁ C i) *
              (C.enc₂ (w₀, w₂) i - codeMeanX₂ C i) =
            (M₂ : ℝ) * ((C.enc₁ (w₀, w₁) i - codeMeanX₁ C i) *
              (codeMeanX₂GivenW₀ C w₀ i - codeMeanX₂ C i)) := by
          intro i w₀ w₁
          rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
          have hm : ∑ w₂ : Fin M₂, C.enc₂ (w₀, w₂) i = (M₂ : ℝ) * codeMeanX₂GivenW₀ C w₀ i := by
            dsimp only [codeMeanX₂GivenW₀]
            rw [mul_inv_cancel_left₀ hM₂_pos.ne']
          rw [hm]
          ring
        have hzero : ∀ i : Fin n, ∑ w₀ : Fin M₀, ∑ w₁ : Fin M₁,
            (codeMeanX₁GivenW₁ C w₁ i - codeMeanX₁ C i) *
              (codeMeanX₂GivenW₀ C w₀ i - codeMeanX₂ C i) = 0 := by
          intro i
          rw [Finset.sum_comm]
          simp_rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
          have hm : ∑ w₀ : Fin M₀, codeMeanX₂GivenW₀ C w₀ i = (M₀ : ℝ) * codeMeanX₂ C i := by
            dsimp only [codeMeanX₂GivenW₀, codeMeanX₂]
            rw [← Finset.mul_sum, Nat.cast_mul]
            field_simp [hM₀_pos.ne', hM₂_pos.ne']
          simp [hm]
        simp_rw [hinner, ← Finset.mul_sum]
        have hdiff : ∑ i : Fin n, ∑ w₀ : Fin M₀, ∑ w₁ : Fin M₁,
            (C.enc₁ (w₀, w₁) i - codeMeanX₁ C i) * (codeMeanX₂GivenW₀ C w₀ i - codeMeanX₂ C i) =
            ∑ i : Fin n, ∑ w₀ : Fin M₀, ∑ w₁ : Fin M₁,
              (C.enc₁ (w₀, w₁) i - codeMeanX₁GivenW₁ C w₁ i) *
                (codeMeanX₂GivenW₀ C w₀ i - codeMeanX₂ C i) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hsub0 := hzero i
          have hsplit : ∀ (w₀ : Fin M₀) (w₁ : Fin M₁),
              (C.enc₁ (w₀, w₁) i - codeMeanX₁ C i) * (codeMeanX₂GivenW₀ C w₀ i - codeMeanX₂ C i) =
              (C.enc₁ (w₀, w₁) i - codeMeanX₁GivenW₁ C w₁ i) *
                (codeMeanX₂GivenW₀ C w₀ i - codeMeanX₂ C i) +
              (codeMeanX₁GivenW₁ C w₁ i - codeMeanX₁ C i) *
                (codeMeanX₂GivenW₀ C w₀ i - codeMeanX₂ C i) := fun w₀ w₁ ↦ by ring
          simp_rw [hsplit, Finset.sum_add_distrib, hsub0, add_zero]
        rw [hdiff]
        dsimp only [c₁₂Avg]
        simp_rw [Nat.cast_mul]
        field_simp [hn_pos.ne', hM₀_pos.ne', hM₁_pos.ne', hM₂_pos.ne']
      have ht1 : (n : ℝ)⁻¹ * ∑ i : Fin n, ((M₀ * M₁ * M₂ : ℕ) : ℝ)⁻¹ *
          ∑ w₀ : Fin M₀, ∑ w₁ : Fin M₁, ∑ w₂ : Fin M₂, (C.enc₁ (w₀, w₁) i - codeMeanX₁ C i) ^ 2 =
          v₁TotAvg := by
        simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← Finset.mul_sum]
        dsimp only [v₁TotAvg]
        simp_rw [Nat.cast_mul]
        field_simp [hn_pos.ne', hM₀_pos.ne', hM₁_pos.ne', hM₂_pos.ne']
      have ht2 : (n : ℝ)⁻¹ * ∑ i : Fin n, ((M₀ * M₁ * M₂ : ℕ) : ℝ)⁻¹ *
          ∑ w₀ : Fin M₀, ∑ w₁ : Fin M₁, ∑ w₂ : Fin M₂,
            b ^ 2 * (C.enc₂ (w₀, w₂) i - codeMeanX₂ C i) ^ 2 = b ^ 2 * codeVarX₂Tot C := by
        simp_rw [← Finset.mul_sum, Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
          (f := fun (w₁ : Fin M₁) (w₂ : Fin M₂) ↦ _), Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
        dsimp only [codeVarX₂Tot]
        simp_rw [Nat.cast_mul]
        field_simp [hn_pos.ne', hM₀_pos.ne', hM₁_pos.ne', hM₂_pos.ne']
      have ht3 : (n : ℝ)⁻¹ * ∑ i : Fin n, ((M₀ * M₁ * M₂ : ℕ) : ℝ)⁻¹ *
          ∑ w₀ : Fin M₀, ∑ w₁ : Fin M₁, ∑ w₂ : Fin M₂, 2 * b *
            ((C.enc₁ (w₀, w₁) i - codeMeanX₁ C i) *
              (C.enc₂ (w₀, w₂) i - codeMeanX₂ C i)) = 2 * b * c₁₂Avg := by
        rw [hc_eq]
        simp_rw [← Finset.mul_sum, Nat.cast_mul]
        field_simp [hn_pos.ne', hM₀_pos.ne', hM₁_pos.ne', hM₂_pos.ne']
      simp only [v, hexp, Finset.sum_add_distrib, mul_add]
      rw [ht1, ht2, ht3]
    have hvar_bound : 1 + (n : ℝ)⁻¹ * ∑ i : Fin n, v i ≤
        1 + P₁ + |b| ^ 2 * P₂ + 2 * |b| * Real.sqrt (β * (1 - α) * P₁ * P₂) := by
      rw [hv_avg, sq_abs]
      have hb2_le : b ^ 2 * codeVarX₂Tot C ≤ b ^ 2 * P₂ :=
        mul_le_mul_of_nonneg_left hv₂Tot_le (sq_nonneg b)
      linarith
    have h1_pos : 0 < 1 + (n : ℝ)⁻¹ * ∑ i : Fin n, v i := by
      have h0 : 0 ≤ ∑ i : Fin n, v i := Finset.sum_nonneg fun i _ ↦ by
        dsimp only [v]
        positivity
      positivity
    have hlog := Real.log_le_log (by positivity)
      (mul_le_mul_of_nonneg_left hvar_bound (by positivity : 0 ≤ 2 * Real.pi * Real.exp 1))
    linarith
  have hy₁_cond_up : ((n * M₁ : ℕ) : ℝ)⁻¹ * ∑ w₁ : Fin M₁, (relDiffEntropy volume
      (finGaussMix μ₀₂ (fun p ↦ WithLp.toLp 2 (g₁ p.1 w₁ p.2)))).toReal ≤
      2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 *
        (1 + β * P₁ + |b| ^ 2 * P₂ + 2 * |b| * Real.sqrt (β * (1 - α) * P₁ * P₂))) := by
    let vW₁ : Fin M₁ → Fin n → ℝ := fun w₁ i ↦
      ((M₀ * M₂ : ℕ) : ℝ)⁻¹ * ∑ w₀ : Fin M₀, ∑ w₂ : Fin M₂,
        ((C.enc₁ (w₀, w₁) i - codeMeanX₁GivenW₁ C w₁ i) +
          b * (C.enc₂ (w₀, w₂) i - codeMeanX₂ C i)) ^ 2
    have hw₁_up : ∀ w₁ : Fin M₁, (n : ℝ)⁻¹ * (relDiffEntropy volume (finGaussMix μ₀₂
        (fun p ↦ WithLp.toLp 2 (g₁ p.1 w₁ p.2)))).toReal ≤
        2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * (1 + (n : ℝ)⁻¹ * ∑ i : Fin n, vW₁ w₁ i)) := by
      intro w₁
      have hint_eq : ∀ i : Fin n, ∫ p : Fin M₀ × Fin M₂,
          (g₁ p.1 w₁ p.2 i - (codeMeanX₁GivenW₁ C w₁ i + b * codeMeanX₂ C i)) ^ 2 ∂μ₀₂ ≤
          vW₁ w₁ i := by
        intro i
        rw [integral_fintype Integrable.of_finite]
        have hmeas : ∀ p : Fin M₀ × Fin M₂, μ₀₂.real {p} = ((M₀ * M₂ : ℕ) : ℝ)⁻¹ := fun p ↦ by
          rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton p),
            PMF.uniformFintype_apply, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
            ENNReal.toReal_inv, ENNReal.toReal_natCast]
        simp_rw [smul_eq_mul, hmeas, ← Finset.mul_sum]
        rw [Fintype.sum_prod_type]
        have hid : ∀ (w₀ : Fin M₀) (w₂ : Fin M₂),
            (g₁ w₀ w₁ w₂ i - (codeMeanX₁GivenW₁ C w₁ i + b * codeMeanX₂ C i)) ^ 2 =
            ((C.enc₁ (w₀, w₁) i - codeMeanX₁GivenW₁ C w₁ i) +
              b * (C.enc₂ (w₀, w₂) i - codeMeanX₂ C i)) ^ 2 :=
          fun w₀ w₂ ↦ by dsimp only [g₁]; ring
        simp_rw [hid]
        exact le_rfl
      exact inv_nat_mul_relDiffEntropy_finGaussMix_le μ₀₂ hn (fun p ↦ g₁ p.1 w₁ p.2)
        (fun i ↦ codeMeanX₁GivenW₁ C w₁ i + b * codeMeanX₂ C i) (vW₁ w₁) hint_eq
    have hv_pos : ∀ w₁ : Fin M₁, 0 < 2 * Real.pi * Real.exp 1 *
        (1 + (n : ℝ)⁻¹ * ∑ i : Fin n, vW₁ w₁ i) := fun w₁ ↦ by
      have h0 : 0 ≤ ∑ i : Fin n, vW₁ w₁ i := Finset.sum_nonneg fun i _ ↦ by
        dsimp only [vW₁]
        positivity
      positivity
    have hj := avg_log_le (fun w₁ : Fin M₁ ↦
      2 * Real.pi * Real.exp 1 * (1 + (n : ℝ)⁻¹ * ∑ i : Fin n, vW₁ w₁ i)) hv_pos
    rw [Fintype.card_fin] at hj
    have hs1 : ((n * M₁ : ℕ) : ℝ)⁻¹ * ∑ w₁ : Fin M₁, (relDiffEntropy volume (finGaussMix μ₀₂
        (fun p ↦ WithLp.toLp 2 (g₁ p.1 w₁ p.2)))).toReal ≤
        2⁻¹ * ((M₁ : ℝ)⁻¹ * ∑ w₁ : Fin M₁, Real.log (2 * Real.pi * Real.exp 1 *
          (1 + (n : ℝ)⁻¹ * ∑ i : Fin n, vW₁ w₁ i))) := by
      have hsum : ∑ w₁ : Fin M₁, (n : ℝ)⁻¹ * (relDiffEntropy volume (finGaussMix μ₀₂
          (fun p ↦ WithLp.toLp 2 (g₁ p.1 w₁ p.2)))).toReal ≤
          2⁻¹ * ∑ w₁ : Fin M₁, Real.log (2 * Real.pi * Real.exp 1 *
            (1 + (n : ℝ)⁻¹ * ∑ i : Fin n, vW₁ w₁ i)) :=
        (Finset.sum_le_sum (s := Finset.univ) fun w₁ _ ↦ hw₁_up w₁).trans_eq
          (Finset.mul_sum _ _ _).symm
      have hm := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hM₁_pos.le)
      have heq : (M₁ : ℝ)⁻¹ * ∑ w₁ : Fin M₁, (n : ℝ)⁻¹ * (relDiffEntropy volume (finGaussMix μ₀₂
          (fun p ↦ WithLp.toLp 2 (g₁ p.1 w₁ p.2)))).toReal =
          ((n * M₁ : ℕ) : ℝ)⁻¹ * ∑ w₁ : Fin M₁, (relDiffEntropy volume (finGaussMix μ₀₂
            (fun p ↦ WithLp.toLp 2 (g₁ p.1 w₁ p.2)))).toReal := by
        simp_rw [Nat.cast_mul, mul_inv]
        rw [← Finset.mul_sum]
        ring
      linarith
    have havg_v : (M₁ : ℝ)⁻¹ * ∑ w₁ : Fin M₁, ((n : ℝ)⁻¹ * ∑ i : Fin n, vW₁ w₁ i) =
        codeVarX₁Cond C + b ^ 2 * codeVarX₂Tot C + 2 * b * c₁₂Avg := by
      have hexp : ∀ (w₁ : Fin M₁) (i : Fin n) (w₀ : Fin M₀) (w₂ : Fin M₂),
          ((C.enc₁ (w₀, w₁) i - codeMeanX₁GivenW₁ C w₁ i) +
            b * (C.enc₂ (w₀, w₂) i - codeMeanX₂ C i)) ^ 2 =
          (C.enc₁ (w₀, w₁) i - codeMeanX₁GivenW₁ C w₁ i) ^ 2 +
            b ^ 2 * (C.enc₂ (w₀, w₂) i - codeMeanX₂ C i) ^ 2 +
            2 * b * ((C.enc₁ (w₀, w₁) i - codeMeanX₁GivenW₁ C w₁ i) *
              (C.enc₂ (w₀, w₂) i - codeMeanX₂ C i)) := fun w₁ i w₀ w₂ ↦ by ring
      have hc_eq : c₁₂Avg = ((n * M₀ * M₁ * M₂ : ℕ) : ℝ)⁻¹ *
          ∑ w₁ : Fin M₁, ∑ i : Fin n, ∑ w₀ : Fin M₀, ∑ w₂ : Fin M₂,
            (C.enc₁ (w₀, w₁) i - codeMeanX₁GivenW₁ C w₁ i) *
              (C.enc₂ (w₀, w₂) i - codeMeanX₂ C i) := by
        have hinner : ∀ (w₁ : Fin M₁) (i : Fin n) (w₀ : Fin M₀),
            ∑ w₂ : Fin M₂, (C.enc₁ (w₀, w₁) i - codeMeanX₁GivenW₁ C w₁ i) *
              (C.enc₂ (w₀, w₂) i - codeMeanX₂ C i) =
            (M₂ : ℝ) * ((C.enc₁ (w₀, w₁) i - codeMeanX₁GivenW₁ C w₁ i) *
              (codeMeanX₂GivenW₀ C w₀ i - codeMeanX₂ C i)) := by
          intro w₁ i w₀
          rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
          have hm : ∑ w₂ : Fin M₂, C.enc₂ (w₀, w₂) i = (M₂ : ℝ) * codeMeanX₂GivenW₀ C w₀ i := by
            dsimp only [codeMeanX₂GivenW₀]
            rw [mul_inv_cancel_left₀ hM₂_pos.ne']
          rw [hm]
          ring
        simp_rw [hinner, ← Finset.mul_sum]
        rw [Finset.sum_comm]
        simp_rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
          (f := fun (w₁ : Fin M₁) (w₀ : Fin M₀) ↦ _)]
        dsimp only [c₁₂Avg]
        simp_rw [Nat.cast_mul]
        field_simp [hn_pos.ne', hM₀_pos.ne', hM₁_pos.ne', hM₂_pos.ne']
      have ht1 : (M₁ : ℝ)⁻¹ * ∑ w₁ : Fin M₁, (n : ℝ)⁻¹ * ∑ i : Fin n, ((M₀ * M₂ : ℕ) : ℝ)⁻¹ *
          ∑ w₀ : Fin M₀, ∑ w₂ : Fin M₂, (C.enc₁ (w₀, w₁) i - codeMeanX₁GivenW₁ C w₁ i) ^ 2 =
          codeVarX₁Cond C := by
        simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← Finset.mul_sum]
        dsimp only [codeVarX₁Cond]
        rw [Finset.sum_comm]
        simp_rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
          (f := fun (w₁ : Fin M₁) (w₀ : Fin M₀) ↦ _), Nat.cast_mul]
        field_simp [hn_pos.ne', hM₀_pos.ne', hM₁_pos.ne', hM₂_pos.ne']
      have ht2 : (M₁ : ℝ)⁻¹ * ∑ w₁ : Fin M₁, (n : ℝ)⁻¹ * ∑ i : Fin n, ((M₀ * M₂ : ℕ) : ℝ)⁻¹ *
          ∑ w₀ : Fin M₀, ∑ w₂ : Fin M₂, b ^ 2 * (C.enc₂ (w₀, w₂) i - codeMeanX₂ C i) ^ 2 =
          b ^ 2 * codeVarX₂Tot C := by
        simp_rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        dsimp only [codeVarX₂Tot]
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul]
        field_simp [hn_pos.ne', hM₀_pos.ne', hM₁_pos.ne', hM₂_pos.ne']
      have ht3 : (M₁ : ℝ)⁻¹ * ∑ w₁ : Fin M₁, (n : ℝ)⁻¹ * ∑ i : Fin n, ((M₀ * M₂ : ℕ) : ℝ)⁻¹ *
          ∑ w₀ : Fin M₀, ∑ w₂ : Fin M₂, 2 * b *
            ((C.enc₁ (w₀, w₁) i - codeMeanX₁GivenW₁ C w₁ i) *
              (C.enc₂ (w₀, w₂) i - codeMeanX₂ C i)) = 2 * b * c₁₂Avg := by
        rw [hc_eq]
        simp_rw [← Finset.mul_sum, Nat.cast_mul]
        field_simp [hn_pos.ne', hM₀_pos.ne', hM₁_pos.ne', hM₂_pos.ne']
      simp only [vW₁, hexp, Finset.sum_add_distrib, mul_add]
      rw [ht1, ht2, ht3]
    have h1 : (M₁ : ℝ)⁻¹ * ((M₁ : ℝ) * 1 + ∑ w₁ : Fin M₁, ((n : ℝ)⁻¹ * ∑ i : Fin n, vW₁ w₁ i)) =
        1 + (codeVarX₁Cond C + b ^ 2 * codeVarX₂Tot C + 2 * b * c₁₂Avg) := by
      rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hM₁_pos.ne', one_mul, havg_v]
    have hrhs : (M₁ : ℝ)⁻¹ * ∑ w₁ : Fin M₁, (2 * Real.pi * Real.exp 1 *
        (1 + (n : ℝ)⁻¹ * ∑ i : Fin n, vW₁ w₁ i)) =
        2 * Real.pi * Real.exp 1 *
          (1 + (codeVarX₁Cond C + b ^ 2 * codeVarX₂Tot C + 2 * b * c₁₂Avg)) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_left_comm (M₁ : ℝ)⁻¹, h1]
    have hvar_bound : 1 + (codeVarX₁Cond C + b ^ 2 * codeVarX₂Tot C + 2 * b * c₁₂Avg) ≤
        1 + β * P₁ + |b| ^ 2 * P₂ + 2 * |b| * Real.sqrt (β * (1 - α) * P₁ * P₂) := by
      rw [hβ_prod, sq_abs]
      have hb2_le : b ^ 2 * codeVarX₂Tot C ≤ b ^ 2 * P₂ :=
        mul_le_mul_of_nonneg_left hv₂Tot_le (sq_nonneg b)
      linarith
    have hpos_lhs : 0 < 2 * Real.pi * Real.exp 1 *
        (1 + (codeVarX₁Cond C + b ^ 2 * codeVarX₂Tot C + 2 * b * c₁₂Avg)) := by
      rw [← h1]
      have hv_nn : ∀ w₁ i, 0 ≤ vW₁ w₁ i := fun w₁ i ↦ by dsimp only [vW₁]; positivity
      have hs_nn : 0 ≤ ∑ w₁ : Fin M₁, ((n : ℝ)⁻¹ * ∑ i : Fin n, vW₁ w₁ i) :=
        Finset.sum_nonneg fun w₁ _ ↦ mul_nonneg (by positivity)
          (Finset.sum_nonneg fun i _ ↦ hv_nn w₁ i)
      positivity
    have hlog := Real.log_le_log hpos_lhs
      (mul_le_mul_of_nonneg_left hvar_bound (by positivity : 0 ≤ 2 * Real.pi * Real.exp 1))
    rw [hrhs] at hj
    linarith
  refine ⟨α, hα_mem, β, hβ_mem, ?_, ?_, ?_⟩
  · exact theorem2_r0_bound_from_entropies hP₁ hP₂ (abs_nonneg b) hα_mem.1 hα_mem.2 hβ_mem.1
      hfano₀ hy₁_cond_up hcond_low
  · exact theorem2_sum_bound_from_entropies hP₁ hP₂ (abs_nonneg b) hα_mem.1 hα_mem.2
      hfanoSum hy₁_sum_up hcond_low
  · have hr2 := gaussCode_r2_fano_le hn a C hdec₂
    have hbot : h₂Avg C - (diffEntropy (gaussianReal 0 1)).toReal =
        gaussianOuterR2Bound P₂ α :=
      theorem2_r2_bound_from_entropies hP₂ hα_mem.1 hh₂_eq
    have hgauss : (diffEntropy (gaussianReal 0 1)).toReal =
        2⁻¹ * Real.log (2 * Real.pi * Real.exp 1) := by
      rw [diffEntropy_gaussianReal 0 (one_ne_zero : (1 : ℝ≥0) ≠ 0), EReal.toReal_coe,
        NNReal.coe_one, mul_one]
    rw [hgauss] at hbot
    exact hr2.trans hbot.le

/-- **Theorem 2 (`ISIT_ver.tex:261-348`, signed interference parameter `|b| < 1`)**:
for any $P_1, P_2 \ge 0$, $|b| < 1$, and $\mu \in \mathbb{R}$, the operational capacity region
$\mathcal{C}(P_1, P_2, a, b, \mu)$ is contained in $\mathcal{R}_{out}(P_1, P_2, |b|, \mu)$. -/
theorem theorem2_gaussian_outer_bound_abs {P₁ P₂ a b : ℝ} (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂)
    (hb : |b| < 1) (μ : ℝ) :
    gaussianCapacityRegion P₁ P₂ a b μ ⊆ gaussianOuterRegion P₁ P₂ |b| μ := by
  rw [gaussianCapacityRegion_def]
  refine closure_minimal ?_ (gaussianOuterRegion_isClosed hP₁ hP₂ (abs_nonneg b) μ)
  intro R hR
  change IsAchievableGaussianRate P₁ P₂ a b μ R at hR
  rw [isAchievableGaussianRate_iff, isAchievableGaussianBaseRate_iff] at hR
  obtain ⟨⟨hR0_nn, hR1_nn, hR2_nn, hAchiev⟩, hμ⟩ := hR
  let ε : ℕ → ℝ := fun k ↦ ((k : ℝ) + 2)⁻¹
  have hε_pos : ∀ k : ℕ, 0 < ε k := fun k ↦ by dsimp only [ε]; positivity
  have hε_le : ∀ k : ℕ, ε k ≤ 2⁻¹ := fun k ↦ by
    dsimp only [ε]
    exact inv_anti₀ (by norm_num) (by linarith)
  have hex : ∀ k : ℕ, ∃ (p : ℝ × ℝ) (n : ℕ) (e₀ e₁ e₂ : ℝ),
      p ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 ∧
      k + 1 ≤ n ∧
      0 ≤ e₀ ∧ e₀ ≤ ε k ∧
      0 ≤ e₁ ∧ e₁ ≤ ε k ∧
      0 ≤ e₂ ∧ e₂ ≤ ε k ∧
      (1 - e₀) * (R.1 - ε k) - (n : ℝ)⁻¹ * Real.binEntropy e₀ ≤
        gaussianOuterR0Bound P₁ P₂ |b| p.1 p.2 ∧
      (1 - e₀) * (R.1 - ε k) + (1 - e₁) * (R.2.1 - ε k) -
          (n : ℝ)⁻¹ * (Real.binEntropy e₀ + Real.binEntropy e₁) ≤
        gaussianOuterSumBound P₁ P₂ |b| p.1 p.2 ∧
      (1 - e₂) * (R.2.2 - ε k) - (n : ℝ)⁻¹ * Real.binEntropy e₂ ≤
        gaussianOuterR2Bound P₂ p.1 := by
    intro k
    obtain ⟨N₀, hN₀⟩ := hAchiev (ε k) (hε_pos k)
    let n : ℕ := max N₀ (k + 1)
    obtain ⟨M₀, M₁, M₂, _, _, _, C, hdec₁, hdec₂, hpow₁, hpow₂, hr₀, hr₁, hr₂, he₀, he₁, he₂⟩ :=
      hN₀ n (le_max_left _ _) (by omega)
    obtain ⟨α, hα, β, hβ, fb₀, fbs, fb₂⟩ :=
      gaussCode_fano_outer_bound (by omega) hP₁ hP₂ hb C hdec₁ hdec₂
        (hasGaussianCodePower_iff.mpr ⟨hpow₁, hpow₂⟩)
    have h1e₀ : 0 ≤ 1 - gaussErrProb₀ b C := by linarith [hε_le k]
    have h1e₁ : 0 ≤ 1 - gaussErrProb₁ b C := by linarith [hε_le k]
    have h1e₂ : 0 ≤ 1 - gaussErrProb₂ a C := by linarith [hε_le k]
    have hm₀ : (1 - gaussErrProb₀ b C) * (R.1 - ε k) ≤
        (1 - gaussErrProb₀ b C) * blockRate M₀ n :=
      mul_le_mul_of_nonneg_left hr₀ h1e₀
    have hm₁ : (1 - gaussErrProb₁ b C) * (R.2.1 - ε k) ≤
        (1 - gaussErrProb₁ b C) * blockRate M₁ n :=
      mul_le_mul_of_nonneg_left hr₁ h1e₁
    have hm₂ : (1 - gaussErrProb₂ a C) * (R.2.2 - ε k) ≤
        (1 - gaussErrProb₂ a C) * blockRate M₂ n :=
      mul_le_mul_of_nonneg_left hr₂ h1e₂
    exact ⟨(α, β), n, gaussErrProb₀ b C, gaussErrProb₁ b C, gaussErrProb₂ a C,
      ⟨hα, hβ⟩, le_max_right _ _, (by rw [gaussErrProb₀_def]; exact measureReal_nonneg), he₀,
      (by rw [gaussErrProb₁_def]; exact measureReal_nonneg), he₁,
      (by rw [gaussErrProb₂_def]; exact measureReal_nonneg), he₂,
      by linarith, by linarith, by linarith⟩
  choose p n e₀ e₁ e₂ hp hn_le he₀_nn he₀_le he₁_nn he₁_le he₂_nn he₂_le hb₀ hbs hb₂ using hex
  obtain ⟨p_lim, hp_lim, φ, hφ_mono, hp_tend⟩ :=
    (isCompact_Icc.prod isCompact_Icc).tendsto_subseq hp
  have hε_tend : Tendsto (fun k ↦ ε (φ k)) atTop (𝓝 0) := by
    have hbase : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbase
      (fun k ↦ (hε_pos (φ k)).le)
      (fun k ↦ inv_anti₀ (by positivity) (by
        have hle : (k : ℝ) ≤ (φ k : ℝ) := Nat.cast_le.mpr (hφ_mono.id_le k)
        linarith))
  have he₀_tend : Tendsto (fun k ↦ e₀ (φ k)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hε_tend
      (fun k ↦ he₀_nn (φ k)) (fun k ↦ he₀_le (φ k))
  have he₁_tend : Tendsto (fun k ↦ e₁ (φ k)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hε_tend
      (fun k ↦ he₁_nn (φ k)) (fun k ↦ he₁_le (φ k))
  have he₂_tend : Tendsto (fun k ↦ e₂ (φ k)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hε_tend
      (fun k ↦ he₂_nn (φ k)) (fun k ↦ he₂_le (φ k))
  have hn_tend : Tendsto (fun k ↦ (n (φ k) : ℝ)⁻¹) atTop (𝓝 0) := by
    have hbase : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbase
      (fun k ↦ by positivity)
      (fun k ↦ inv_anti₀ (by positivity) (by
        have h1 : k + 1 ≤ n (φ k) := (Nat.le_trans (Nat.add_le_add_right (hφ_mono.id_le k) 1)
          (hn_le (φ k)))
        exact_mod_cast h1))
  have hbin₀ : Tendsto (fun k ↦ Real.binEntropy (e₀ (φ k))) atTop (𝓝 0) := by
    rw [← Real.binEntropy_zero]
    exact Real.binEntropy_continuous.continuousAt.tendsto.comp he₀_tend
  have hbin₁ : Tendsto (fun k ↦ Real.binEntropy (e₁ (φ k))) atTop (𝓝 0) := by
    rw [← Real.binEntropy_zero]
    exact Real.binEntropy_continuous.continuousAt.tendsto.comp he₁_tend
  have hbin₂ : Tendsto (fun k ↦ Real.binEntropy (e₂ (φ k))) atTop (𝓝 0) := by
    rw [← Real.binEntropy_zero]
    exact Real.binEntropy_continuous.continuousAt.tendsto.comp he₂_tend
  have hp_within : Tendsto (fun k ↦ p (φ k)) atTop (𝓝[Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1]
      p_lim) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hp_tend
      (Eventually.of_forall fun k ↦ hp (φ k))
  have hr₀_rhs : Tendsto (fun k ↦ gaussianOuterR0Bound P₁ P₂ |b| (p (φ k)).1 (p (φ k)).2)
      atTop (𝓝 (gaussianOuterR0Bound P₁ P₂ |b| p_lim.1 p_lim.2)) :=
    (continuousOn_gaussianOuterR0Bound P₁ P₂ |b| hP₁ hP₂ (abs_nonneg b) p_lim hp_lim).tendsto.comp
      hp_within
  have hrs_rhs : Tendsto (fun k ↦ gaussianOuterSumBound P₁ P₂ |b| (p (φ k)).1 (p (φ k)).2)
      atTop (𝓝 (gaussianOuterSumBound P₁ P₂ |b| p_lim.1 p_lim.2)) :=
    (continuousOn_gaussianOuterSumBound P₁ P₂ |b| hP₁ hP₂ (abs_nonneg b) p_lim hp_lim).tendsto.comp
      hp_within
  have hr₂_rhs : Tendsto (fun k ↦ gaussianOuterR2Bound P₂ (p (φ k)).1)
      atTop (𝓝 (gaussianOuterR2Bound P₂ p_lim.1)) :=
    (continuousOn_gaussianOuterR2Bound P₂ hP₂ p_lim hp_lim).tendsto.comp hp_within
  have hr₀_lhs : Tendsto (fun k ↦
      (1 - e₀ (φ k)) * (R.1 - ε (φ k)) - (n (φ k) : ℝ)⁻¹ * Real.binEntropy (e₀ (φ k)))
      atTop (𝓝 R.1) := by
    have h : Tendsto (fun k ↦
        (1 - e₀ (φ k)) * (R.1 - ε (φ k)) - (n (φ k) : ℝ)⁻¹ * Real.binEntropy (e₀ (φ k)))
        atTop (𝓝 ((1 - 0) * (R.1 - 0) - 0 * 0)) :=
      ((tendsto_const_nhds.sub he₀_tend).mul (tendsto_const_nhds.sub hε_tend)).sub
        (hn_tend.mul hbin₀)
    simpa using h
  have hrs_lhs : Tendsto (fun k ↦
      (1 - e₀ (φ k)) * (R.1 - ε (φ k)) + (1 - e₁ (φ k)) * (R.2.1 - ε (φ k)) -
        (n (φ k) : ℝ)⁻¹ * (Real.binEntropy (e₀ (φ k)) + Real.binEntropy (e₁ (φ k))))
      atTop (𝓝 (R.1 + R.2.1)) := by
    have h : Tendsto (fun k ↦
        (1 - e₀ (φ k)) * (R.1 - ε (φ k)) + (1 - e₁ (φ k)) * (R.2.1 - ε (φ k)) -
          (n (φ k) : ℝ)⁻¹ * (Real.binEntropy (e₀ (φ k)) + Real.binEntropy (e₁ (φ k))))
        atTop (𝓝 ((1 - 0) * (R.1 - 0) + (1 - 0) * (R.2.1 - 0) - 0 * (0 + 0))) :=
      (((tendsto_const_nhds.sub he₀_tend).mul (tendsto_const_nhds.sub hε_tend)).add
        ((tendsto_const_nhds.sub he₁_tend).mul (tendsto_const_nhds.sub hε_tend))).sub
        (hn_tend.mul (hbin₀.add hbin₁))
    simpa using h
  have hr₂_lhs : Tendsto (fun k ↦
      (1 - e₂ (φ k)) * (R.2.2 - ε (φ k)) - (n (φ k) : ℝ)⁻¹ * Real.binEntropy (e₂ (φ k)))
      atTop (𝓝 R.2.2) := by
    have h : Tendsto (fun k ↦
        (1 - e₂ (φ k)) * (R.2.2 - ε (φ k)) - (n (φ k) : ℝ)⁻¹ * Real.binEntropy (e₂ (φ k)))
        atTop (𝓝 ((1 - 0) * (R.2.2 - 0) - 0 * 0)) :=
      ((tendsto_const_nhds.sub he₂_tend).mul (tendsto_const_nhds.sub hε_tend)).sub
        (hn_tend.mul hbin₂)
    simpa using h
  have hR₀_le : R.1 ≤ gaussianOuterR0Bound P₁ P₂ |b| p_lim.1 p_lim.2 :=
    le_of_tendsto_of_tendsto hr₀_lhs hr₀_rhs (Eventually.of_forall fun k ↦ hb₀ (φ k))
  have hRs_le : R.1 + R.2.1 ≤ gaussianOuterSumBound P₁ P₂ |b| p_lim.1 p_lim.2 :=
    le_of_tendsto_of_tendsto hrs_lhs hrs_rhs (Eventually.of_forall fun k ↦ hbs (φ k))
  have hR₂_le : R.2.2 ≤ gaussianOuterR2Bound P₂ p_lim.1 :=
    le_of_tendsto_of_tendsto hr₂_lhs hr₂_rhs (Eventually.of_forall fun k ↦ hb₂ (φ k))
  have hmem_slice : R ∈ gaussianOuterSlice P₁ P₂ |b| μ p_lim.1 p_lim.2 :=
    mem_gaussianOuterSlice_iff.mpr ⟨hR0_nn, hR1_nn, hR2_nn, hR₀_le, hRs_le, hR₂_le, hμ⟩
  rw [gaussianOuterRegion_def]
  exact subset_convexHull ℝ _ ((subset_iUnion₂
    (s := fun β _ ↦ gaussianOuterSlice P₁ P₂ |b| μ p_lim.1 β) p_lim.2 hp_lim.2).trans
    (subset_iUnion₂
      (s := fun α _ ↦ ⋃ β ∈ Set.Icc (0 : ℝ) 1, gaussianOuterSlice P₁ P₂ |b| μ α β)
      p_lim.1 hp_lim.1) hmem_slice)

/-- **Theorem 2 (`ISIT_ver.tex:261-348`, Operational Outer Bound for the Gaussian Weak Partially
Cognitive Radio Channel)**: for $P_1, P_2 \ge 0$, $0 \le b < 1$, and $\mu \in \mathbb{R}$,
$\mathcal{C}(P_1, P_2, a, b, \mu) \subseteq \mathcal{R}_{out}(P_1, P_2, b, \mu)$. -/
theorem theorem2_gaussian_outer_bound {P₁ P₂ a b : ℝ} (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂)
    (hb0 : 0 ≤ b) (hb1 : b < 1) (μ : ℝ) :
    gaussianCapacityRegion P₁ P₂ a b μ ⊆ gaussianOuterRegion P₁ P₂ b μ := by
  have hb : |b| < 1 := abs_lt.mpr ⟨by linarith, hb1⟩
  simpa only [abs_of_nonneg hb0] using theorem2_gaussian_outer_bound_abs hP₁ hP₂ hb μ

/-- **Theorem 2 (Literal Definition 1 outer region variant, `ISIT_ver.tex:245, 261-348`)**:
$\mathcal{C}(P_1, P_2, a, b, \mu) \subseteq \mathcal{R}_{out}^{\mathrm{lit}}(P_1, P_2, b, \mu)$. -/
theorem theorem2_gaussian_outer_bound_literal {P₁ P₂ a b : ℝ} (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂)
    (hb0 : 0 ≤ b) (hb1 : b < 1) (μ : ℝ) :
    gaussianCapacityRegion P₁ P₂ a b μ ⊆ gaussianOuterRegionLiteral P₁ P₂ b μ :=
  (theorem2_gaussian_outer_bound hP₁ hP₂ hb0 hb1 μ).trans
    (gaussianOuterRegion_subset_literal hP₂)

/-- **Non-vacuity witness for Theorem 2**: exhibits concrete positive powers $(P_1, P_2) = (1, 1)$,
weak interference $b = 1/2 \in (0, 1)$, rate ratio $\mu = 1/2$, an inhabited capacity-region
point $(0, 0, 0) \in \mathcal{C} \cap \mathcal{R}_{out}$, and the operational outer bound. -/
theorem theorem2_nonvacuous_witness :
    (0 : ℝ) ≤ 1 ∧ (0 : ℝ) ≤ 1 ∧ (0 : ℝ) ≤ 1 / 2 ∧ (1 / 2 : ℝ) < 1 ∧ (0 : ℝ) < 1 / 2 ∧
      (0, 0, 0) ∈ gaussianCapacityRegion 1 1 2 (1 / 2) (1 / 2) ∧
      (0, 0, 0) ∈ gaussianOuterRegion 1 1 (1 / 2) (1 / 2) ∧
      gaussianCapacityRegion 1 1 2 (1 / 2) (1 / 2) ⊆
        gaussianOuterRegion 1 1 (1 / 2) (1 / 2) := by
  have hsub := theorem2_gaussian_outer_bound (P₁ := 1) (P₂ := 1) (a := 2) (b := 1 / 2)
    zero_le_one zero_le_one (by norm_num) (by norm_num) (1 / 2)
  have hmem := zero_mem_gaussianCapacityRegion (P₁ := 1) (P₂ := 1) (a := 2) (b := 1 / 2)
    (μ := 1 / 2) zero_le_one zero_le_one
  exact ⟨zero_le_one, zero_le_one, by norm_num, by norm_num, by norm_num, hmem, hsub hmem, hsub⟩

end MainTheorems

end Papers.arxiv_0812_4985

end
