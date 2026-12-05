module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaojun Tang, Ruoheng Liu, Predrag
   Spasojevic, H. Vincent Poor, "Interference-Assisted Secret Communication", arXiv:0804.1382
   (v1), https://arxiv.org/abs/0804.1382, DOI: https://doi.org/10.1109/TIT.2011.2121450.
   Original paper copyright (c) 2008 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_0804_1382.GaussianCode

import Papers.arxiv_0804_1382.GaussianEnsemble
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.Composition.CompMap
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.Composition.Prod
import Mathlib.Probability.Moments.Variance
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Operational Gaussian WT-HI Achievability (Theorem 2)

Operational achievability proof of Section V-A Theorem 2 of
`arXiv:0804.1382v1` under standard Lean axioms, combining eavesdropper soft covering over
ball-truncated Gaussian ensembles with TIN/MAC threshold decoding from `GaussianEnsemble`.

## Main declarations & source correspondence (`IASC_v10.tex`)

- Section V-A Theorem 2 (lines 508–539):
  `isAchievableGaussianSecrecyRate_of_lt_gaussianSecrecyRate`,
  `gaussianSecrecyRate_le_operationalGaussianCapacity`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Papers.arxiv_0804_1382
open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set

namespace Papers.arxiv_0804_1382

/-! ### Soft-covering bound for the eavesdropper mutual information over ball ensembles -/

section EavesdropperSoftCovering

private lemma btG_zero_ae (n : ℕ) {P : ℝ} (hB : (2 : ℝ≥0∞)⁻¹ ≤ piG n 0 (gBall n P)) :
    ∀ᵐ x ∂(btG n 0 P), x = 0 := by
  rw [ae_iff]; have hle := Measure.le_iff.mp (btG_le_two_smul hB)
    {x : Fin n → ℝ | x ≠ 0} (measurableSet_singleton 0).compl
  rw [smul_apply, smul_eq_mul, ae_iff.mp (piG_zero_ae n), mul_zero] at hle
  exact le_antisymm hle bot_le

private lemma integral_comp_le_of_lintegral {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {P : Measure α} {μ ν : Measure β} {C : ℝ≥0∞} (hμ : μ ≤ C • ν) {φ : α → β}
    (hφ : MeasurePreserving φ P μ) {h : β → ℝ} (hm : Measurable h) (hnn : ∀ b, 0 ≤ h b) {B : ℝ}
    (hB : 0 ≤ B) (hlin : ∫⁻ b, ENNReal.ofReal (h b) ∂(C • ν) ≤ ENNReal.ofReal B) :
    Integrable (h ∘ φ) P ∧ ∫ a, (h ∘ φ) a ∂P ≤ B := by
  have hi : Integrable h (C • ν) := ⟨hm.aestronglyMeasurable, by
    simpa only [hasFiniteIntegral_iff_eNorm, Real.eNorm_eq_ofReal_abs,
      fun b ↦ abs_of_nonneg (hnn b)] using hlin.trans_lt ENNReal.ofReal_lt_top⟩
  exact ⟨hφ.integrable_comp_of_integrable (hi.mono_measure hμ),
    (integral_map hφ.measurable.aemeasurable (hφ.map_eq ▸ hm.aestronglyMeasurable)).symm.trans_le
      (hφ.map_eq.symm ▸ (integral_mono_measure hμ (ae_of_all _ hnn) hi).trans
        ((integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hnn) hm.aestronglyMeasurable).symm ▸
          ENNReal.toReal_le_of_le_ofReal hB hlin))⟩

private abbrev scQSp (n : ℕ) := ((Fin n → ℝ) × (Fin n → ℝ)) × (Fin n → ℝ)
private abbrev scR (n : ℕ) (a Q₁ Q₂ : ℝ) (q : scQSp n) : ℝ :=
  gRatN (fun i ↦ √a * q.1.1 i + q.1.2 i) 0 1 (1 + a * Q₁ + Q₂) q.2
private abbrev scR₁ (n : ℕ) (a Q₁ Q₂ : ℝ) (q : scQSp n) : ℝ :=
  gRatN (fun i ↦ √a * q.1.1 i) 0 (1 + Q₂) (1 + a * Q₁ + Q₂) q.2
private abbrev scR₂ (n : ℕ) (a Q₁ Q₂ : ℝ) (q : scQSp n) : ℝ :=
  gRatN q.1.2 0 (1 + a * Q₁) (1 + a * Q₁ + Q₂) q.2
private def scG (n M₂ : ℕ) (a Q₁ Q₂ θ₀ θ₁ θ₂ : ℝ) : Set (scQSp n) :=
  {q | Real.log (scR n a Q₁ Q₂ q) ≤ (n : ℝ) * θ₀ ∧
    Real.log (scR₁ n a Q₁ Q₂ q) ≤ (n : ℝ) * θ₁ ∧
    (¬(Q₂ = 0 ∧ M₂ = 1) → Real.log (scR₂ n a Q₁ Q₂ q) ≤ (n : ℝ) * θ₂)}
private def scU (n : ℕ) (v₂ : ℝ) (q : scQSp n) : ℝ :=
  Real.log 11 + (n : ℝ) / 2 * Real.log v₂ + (2 * v₂)⁻¹ * ∑ i : Fin n, (q.2 i) ^ 2
private def scQIdeal (n : ℕ) (a Q₁ Q₂ : ℝ) : Measure (scQSp n) :=
  ((piG n Q₁).prod (piG n Q₂)) ⊗ₘ gaussianEavesdropperKernelN n a
private def scQBall (n : ℕ) (a Q₁ Pbar₁ Q₂ Pbar₂ : ℝ) : Measure (scQSp n) :=
  ((btG n Q₁ Pbar₁).prod (btG n Q₂ Pbar₂)) ⊗ₘ gaussianEavesdropperKernelN n a
private abbrev scF₀ (a v₂ : ℝ) (t : ℝ × ℝ × ℝ) : ℝ :=
  Real.log (gRat1 (√a * t.1 + t.2.1) 1 0 v₂ (√a * t.1 + t.2.1 + t.2.2))
private abbrev scF₁ (a Q₂ v₂ : ℝ) (t : ℝ × ℝ × ℝ) : ℝ :=
  Real.log (gRat1 (√a * t.1) (1 + Q₂) 0 v₂ (√a * t.1 + t.2.1 + t.2.2))
private abbrev scF₂ (a Q₁ v₂ : ℝ) (t : ℝ × ℝ × ℝ) : ℝ :=
  Real.log (gRat1 t.2.1 (1 + a * Q₁) 0 v₂ (√a * t.1 + t.2.1 + t.2.2))

private lemma scQIdeal_eq_map (n : ℕ) (a Q₁ Q₂ : ℝ) :
    scQIdeal n a Q₁ Q₂ = (Measure.pi fun _ : Fin n ↦ γ₃ Q₁ Q₂).map
      (fun ω : Fin n → ℝ × ℝ × ℝ ↦ ((fun i ↦ (ω i).1, fun i ↦ (ω i).2.1),
        fun i ↦ √a * (ω i).1 + 1 * (ω i).2.1 + (ω i).2.2)) := by
  have hκ : gaussianEavesdropperKernelN n a =
      ⟨fun z ↦ Measure.pi fun i ↦ gaussianReal (√a * z.1 i + 1 * z.2 i) 1,
        measurable_pi_gaussianReal n _ (mPiLin (√a) 1 measurable_fst measurable_snd)⟩ := by
    ext z : 1; simp [one_mul]
  rw [scQIdeal, hκ]; exact channel_prod_eq_map_pi_γ₃ n Q₁ Q₂ (√a) 1

private lemma sc_ideal_integrals (n : ℕ) {a Q₁ Pbar₁ Q₂ Pbar₂ : ℝ}
    (hB₁ : (2 : ℝ≥0∞)⁻¹ ≤ piG n Q₁ (gBall n Pbar₁))
    (hB₂ : (2 : ℝ≥0∞)⁻¹ ≤ piG n Q₂ (gBall n Pbar₂)) :
    let Q_ideal := scQIdeal n a Q₁ Q₂; let Q_ball := scQBall n a Q₁ Pbar₁ Q₂ Pbar₂
    let M₄ := ∫ t : ℝ × ℝ × ℝ, (√a * t.1 + t.2.1 + t.2.2) ^ 4 ∂(γ₃ Q₁ Q₂)
    Q_ball ≤ (4 : ℝ≥0∞) • Q_ideal ∧
    Integrable (fun q : scQSp n ↦ ∑ i : Fin n, (q.2 i) ^ 2) Q_ideal ∧
    Integrable (fun q : scQSp n ↦ ∑ i : Fin n, (q.2 i - (√a * q.1.1 i + q.1.2 i)) ^ 2) Q_ideal ∧
    Integrable (fun q : scQSp n ↦ (∑ i : Fin n, (q.2 i) ^ 2) ^ 2) Q_ideal ∧
    ∫ q : scQSp n, (∑ i : Fin n, (q.2 i) ^ 2) ^ 2 ∂Q_ideal ≤ (n : ℝ) ^ 2 * M₄ ∧
    (Q₂ = 0 → ∀ᵐ q ∂Q_ball, q.1.2 = 0) := by
  intro Q_ideal Q_ball M₄; have := isProb_btG hB₁; have := isProb_btG hB₂
  have hQ_le : Q_ball ≤ (4 : ℝ≥0∞) • Q_ideal := Measure.le_iff.mpr fun s hs ↦ by
    simp only [Q_ball, Q_ideal, scQBall, scQIdeal, Measure.compProd_apply hs, smul_apply,
      smul_eq_mul, ← lintegral_const_mul _ (Kernel.measurable_kernel_prodMk_left hs)]
    exact (lintegral_mono' (prod_two_smul_le_four_smul (btG_le_two_smul hB₁)
      (btG_le_two_smul hB₂)) fun _ ↦ le_rfl).trans_eq (by
        rw [lintegral_smul_measure, smul_eq_mul,
          lintegral_const_mul _ (Kernel.measurable_kernel_prodMk_left hs)])
  let P_γ := Measure.pi fun _ : Fin n ↦ γ₃ Q₁ Q₂
  let g_map : (Fin n → ℝ × ℝ × ℝ) → scQSp n := fun ω ↦
    ((fun i ↦ (ω i).1, fun i ↦ (ω i).2.1), fun i ↦ √a * (ω i).1 + 1 * (ω i).2.1 + (ω i).2.2)
  have hmap : Q_ideal = P_γ.map g_map := scQIdeal_eq_map n a Q₁ Q₂
  have hg_meas : Measurable g_map := by fun_prop
  let L_y2 (t : ℝ × ℝ × ℝ) := √a * t.1 + t.2.1 + t.2.2
  have hL_sq : MemLp (fun t ↦ L_y2 t ^ 2) 2 (γ₃ Q₁ Q₂) :=
    memLp_sq_of_four (by simpa [L_y2] using memLp_four_lin_γ₃ Q₁ Q₂ (√a) 1)
  have hZ_sq : MemLp (fun t : ℝ × ℝ × ℝ ↦ t.2.2 ^ 2) 2 (γ₃ Q₁ Q₂) :=
    memLp_sq_of_four (by simpa using memLp_four_lin_γ₃ Q₁ Q₂ 0 0)
  have h_int {f : scQSp n → ℝ} (hf : Measurable f) {u : ℝ × ℝ × ℝ → ℝ}
      (hu : MemLp u 2 (γ₃ Q₁ Q₂)) (heq : ∀ ω, f (g_map ω) = ∑ i : Fin n, u (ω i)) :
      Integrable f Q_ideal := (hmap ▸ integrable_map_measure hf.aestronglyMeasurable
    hg_meas.aemeasurable).mpr ((integrable_finsetSum Finset.univ fun i _ ↦
      (hu.comp_measurePreserving (measurePreserving_eval _ i)).integrable one_le_two).congr
        (ae_of_all _ fun ω ↦ (heq ω).symm))
  have hL2_sum : MemLp (fun ω : Fin n → ℝ × ℝ × ℝ ↦ ∑ i : Fin n, L_y2 (ω i) ^ 2) 2 P_γ :=
    (show (∑ i : Fin n, fun ω : Fin n → ℝ × ℝ × ℝ ↦ L_y2 (ω i) ^ 2) =
        fun ω ↦ ∑ i : Fin n, L_y2 (ω i) ^ 2 by ext; simp) ▸
      memLp_finsetSum' Finset.univ fun i _ ↦
        hL_sq.comp_measurePreserving (measurePreserving_eval _ i)
  have hS_meas : Measurable fun q : scQSp n ↦ (∑ i : Fin n, (q.2 i) ^ 2) ^ 2 := by fun_prop
  have hS_int : Integrable (fun q : scQSp n ↦ (∑ i : Fin n, (q.2 i) ^ 2) ^ 2) Q_ideal :=
    (hmap ▸ integrable_map_measure hS_meas.aestronglyMeasurable hg_meas.aemeasurable).mpr
      (by simpa [Function.comp_def, g_map] using hL2_sum.integrable_sq)
  have hS_le : ∫ q, (∑ i : Fin n, (q.2 i) ^ 2) ^ 2 ∂Q_ideal ≤ (n : ℝ) ^ 2 * M₄ := by
    rw [hmap, integral_map hg_meas.aemeasurable hS_meas.aestronglyMeasurable]
    have h4 (i : Fin n) : Integrable (fun ω : Fin n → ℝ × ℝ × ℝ ↦ L_y2 (ω i) ^ 4) P_γ :=
      (measurePreserving_eval (fun _ : Fin n ↦ γ₃ Q₁ Q₂) i).integrable_comp_of_integrable
        (hL_sq.integrable_sq.congr (ae_of_all _ fun t ↦ show (L_y2 t ^ 2) ^ 2 = L_y2 t ^ 4 by ring))
    refine (integral_mono (by simpa [Function.comp_def, g_map] using hL2_sum.integrable_sq)
      ((integrable_finsetSum Finset.univ fun i _ ↦ h4 i).const_mul (n : ℝ)) fun ω ↦ by
        dsimp [Function.comp_def, g_map]; simp only [one_mul]
        exact (fin_sq_sum_le fun i ↦ L_y2 (ω i) ^ 2).trans_eq
          (by congr 2; ext i; dsimp [L_y2]; ring)).trans_eq ?_
    rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ h4 i]; dsimp only [P_γ]
    simp_rw [fun i ↦ integral_pi_eval (γ₃ Q₁ Q₂) i (by fun_prop : Measurable fun t :
      ℝ × ℝ × ℝ ↦ L_y2 t ^ 4).aestronglyMeasurable, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]; ring
  have hx₂_ae (hQ2_z : Q₂ = 0) : ∀ᵐ q ∂Q_ball, q.1.2 = 0 := by
    subst hQ2_z; rw [ae_iff]
    change Q_ball ((Prod.snd ∘ Prod.fst) ⁻¹' ({0} : Set (Fin n → ℝ))ᶜ) = 0
    rw [← Measure.map_apply (by fun_prop) (measurableSet_singleton 0).compl,
      ← Measure.map_map measurable_snd measurable_fst, show Q_ball.map Prod.fst =
        (btG n Q₁ Pbar₁).prod (btG n 0 Pbar₂) from Measure.fst_compProd _ _,
      ← Measure.snd, Measure.snd_prod]
    exact ae_iff.mp (btG_zero_ae n hB₂)
  exact ⟨hQ_le, h_int (by fun_prop) hL_sq fun ω ↦ by simp [g_map, L_y2], h_int (by fun_prop)
    hZ_sq fun ω ↦ Finset.sum_congr rfl fun i _ ↦ by dsimp [g_map]; ring, hS_int, hS_le, hx₂_ae⟩

private lemma sc_tail_prob_le {n M₂ : ℕ} (hn : 0 < n) {a Q₁ Q₂ : ℝ} (ha : 0 ≤ a)
    (hQ₁ : 0 ≤ Q₁) (hQ₂ : 0 ≤ Q₂) {θ₀ θ₁ θ₂ : ℝ}
    (hθ₀ : 2⁻¹ * Real.log (1 + a * Q₁ + Q₂) < θ₀)
    (hθ₁ : 2⁻¹ * Real.log (1 + a * Q₁ / (1 + Q₂)) < θ₁)
    (hθ₂ : (Q₂ = 0 ∧ M₂ = 1) ∨ 2⁻¹ * Real.log (1 + Q₂ / (1 + a * Q₁)) < θ₂) :
    let v₂ := 1 + a * Q₁ + Q₂
    let V₀ := variance (scF₀ a v₂) (γ₃ Q₁ Q₂) / (θ₀ - 2⁻¹ * Real.log v₂) ^ 2
    let V₁ :=
      variance (scF₁ a Q₂ v₂) (γ₃ Q₁ Q₂) / (θ₁ - 2⁻¹ * Real.log (1 + a * Q₁ / (1 + Q₂))) ^ 2
    let V₂ := if 2⁻¹ * Real.log (1 + Q₂ / (1 + a * Q₁)) < θ₂ then
      variance (scF₂ a Q₁ v₂) (γ₃ Q₁ Q₂) / (θ₂ - 2⁻¹ * Real.log (1 + Q₂ / (1 + a * Q₁))) ^ 2 else 0
    MeasurableSet (scG n M₂ a Q₁ Q₂ θ₀ θ₁ θ₂) ∧
    scQIdeal n a Q₁ Q₂ (scG n M₂ a Q₁ Q₂ θ₀ θ₁ θ₂)ᶜ ≤
      ENNReal.ofReal ((V₀ + V₁ + V₂) / (n : ℝ)) := by
  intro v₂ V₀ V₁ V₂
  have hv₂_pos : 0 < v₂ := by dsimp [v₂]; linarith [mul_nonneg ha hQ₁]
  have hv₁ : 0 < 1 + Q₂ := by linarith
  have hv₁' : 0 < 1 + a * Q₁ := by positivity
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hq1 : Measurable fun q : scQSp n ↦ q.1.1 := measurable_fst.comp measurable_fst
  have hq2 : Measurable fun q : scQSp n ↦ q.1.2 := measurable_snd.comp measurable_fst
  have hm0 : MeasurableSet {q : scQSp n | Real.log (scR n a Q₁ Q₂ q) ≤ (n : ℝ) * θ₀} :=
    measurableSet_le (mLogRatN 1 v₂ (measurable_pi_iff.mpr fun _ ↦ by fun_prop)
      measurable_const measurable_snd) measurable_const
  have hm1 : MeasurableSet {q : scQSp n | Real.log (scR₁ n a Q₁ Q₂ q) ≤ (n : ℝ) * θ₁} :=
    measurableSet_le (mLogRatN (1 + Q₂) v₂ (mPiSmul (√a) hq1) measurable_const measurable_snd)
      measurable_const
  have hm2 : MeasurableSet {q : scQSp n |
      ¬(Q₂ = 0 ∧ M₂ = 1) → Real.log (scR₂ n a Q₁ Q₂ q) ≤ (n : ℝ) * θ₂} := by
    by_cases h : Q₂ = 0 ∧ M₂ = 1; · simp [h]
    simpa [h, scR₂] using measurableSet_le
      (mLogRatN (1 + a * Q₁) v₂ hq2 measurable_const measurable_snd)
      (measurable_const : Measurable fun _ : scQSp n ↦ _)
  have htail {v_s : ℝ} (hv_s : 0 < v_s) (α₁ α₂ μ θ : ℝ) (f : ℝ × ℝ × ℝ → ℝ)
      (hf_def : ∀ t, f t = Real.log (gRat1 (α₁ * t.1 + α₂ * t.2.1) v_s 0 v₂
        (√a * t.1 + t.2.1 + t.2.2)))
      (hμ : 2⁻¹ * Real.log (v₂ / v_s) - ((√a - α₁) ^ 2 * Q₁ + (1 - α₂) ^ 2 * Q₂ + 1) / (2 * v_s) +
        ((√a - 0) ^ 2 * Q₁ + (1 - 0) ^ 2 * Q₂ + 1) / (2 * v₂) = μ) (hδ : μ < θ) :
      scQIdeal n a Q₁ Q₂ {q | (n : ℝ) * θ < Real.log (gRatN (fun i ↦
        α₁ * q.1.1 i + α₂ * q.1.2 i) 0 v_s v₂ q.2)} ≤
        ENNReal.ofReal (variance f (γ₃ Q₁ Q₂) / ((n : ℝ) * (θ - μ) ^ 2)) := by
    have hint := integral_log_gRat1_γ₃ hQ₁ hQ₂ hv_s hv₂_pos (√a) 1 α₁ α₂ 0 0
    have hf_eq : f = fun t ↦ Real.log (gRat1 (α₁ * t.1 + α₂ * t.2.1) v_s (0 * t.1 + 0 * t.2.1)
        v₂ (√a * t.1 + 1 * t.2.1 + t.2.2)) := funext fun t ↦ by simp [hf_def]
    rw [scQIdeal_eq_map, Measure.map_apply (by fun_prop : Measurable fun ω : Fin n → ℝ × ℝ × ℝ ↦
      ((fun i ↦ (ω i).1, fun i ↦ (ω i).2.1), fun i ↦ √a * (ω i).1 + 1 * (ω i).2.1 + (ω i).2.2))
      (measurableSet_lt
      measurable_const (mLogRatN v_s v₂ (mPiLin α₁ α₂ hq1 hq2) measurable_const measurable_snd))]
    refine (measure_mono fun ω hω ↦ ?_).trans (pi_quad_tail_le hn (γ₃ Q₁ Q₂) f (hf_eq ▸ hint.1)
      (μ := μ) (by rw [← hμ, ← hint.2, hf_eq]) (sub_pos.mpr hδ))
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Pi.zero_apply, log_gRatN hv_s hv₂_pos,
      one_mul] at hω
    simp_rw [← hf_def (ω _)] at hω
    exact Set.mem_ofPred_eq.mpr (le_abs.mpr (Or.inl (by nlinarith)))
  have hp0 : scQIdeal n a Q₁ Q₂ {q | (n : ℝ) * θ₀ < Real.log (scR n a Q₁ Q₂ q)} ≤
      ENNReal.ofReal (V₀ / n) := (measure_mono fun q hq ↦ by simpa [scR, one_mul, v₂] using hq
    ).trans ((htail one_pos (√a) 1 _ θ₀ (scF₀ a v₂) (fun _ ↦ by simp [scF₀]) (by
      simp only [sub_self, zero_pow two_ne_zero, zero_mul, zero_add, sub_zero, one_pow, one_mul,
        div_one, Real.sq_sqrt ha]; dsimp [v₂]; field_simp [hv₂_pos.ne']; ring) hθ₀).trans_eq
      (congrArg ENNReal.ofReal (by dsimp [V₀, v₂]; rw [div_div, mul_comm (n : ℝ)])))
  have hp1 : scQIdeal n a Q₁ Q₂ {q | (n : ℝ) * θ₁ < Real.log (scR₁ n a Q₁ Q₂ q)} ≤
      ENNReal.ofReal (V₁ / n) := (measure_mono fun q hq ↦ by
        simpa [scR₁, zero_mul, add_zero, v₂] using hq).trans
      ((htail hv₁ (√a) 0 _ θ₁ (scF₁ a Q₂ v₂) (fun _ ↦ by simp [scF₁]) (by
        simp only [sub_self, zero_pow two_ne_zero, zero_mul, zero_add, sub_zero, one_pow, one_mul,
          Real.sq_sqrt ha, show v₂ / (1 + Q₂) = 1 + a * Q₁ / (1 + Q₂) by
            dsimp [v₂]; field_simp [hv₁.ne']; ring]
        dsimp [v₂]; field_simp [hv₁.ne', hv₂_pos.ne']; ring) hθ₁).trans_eq
        (congrArg ENNReal.ofReal (by dsimp [V₁]; rw [div_div, mul_comm (n : ℝ)])))
  have hp2 : scQIdeal n a Q₁ Q₂ {q | ¬(Q₂ = 0 ∧ M₂ = 1) ∧
      (n : ℝ) * θ₂ < Real.log (scR₂ n a Q₁ Q₂ q)} ≤ ENNReal.ofReal (V₂ / n) := by
    by_cases h2 : Q₂ = 0 ∧ M₂ = 1; · simp [h2]
    rcases hθ₂ with h2' | h2'; · exact absurd h2' h2
    refine (measure_mono fun q hq ↦ by simpa [scR₂, zero_mul, zero_add, one_mul, v₂] using hq.2
      ).trans ((htail hv₁' 0 1 _ θ₂ (scF₂ a Q₁ v₂) (fun _ ↦ by simp [scF₂]) (by
        simp only [sub_self, zero_pow two_ne_zero, zero_mul, add_zero, sub_zero, one_pow, one_mul,
          Real.sq_sqrt ha, show v₂ / (1 + a * Q₁) = 1 + Q₂ / (1 + a * Q₁) by
            dsimp [v₂]; field_simp [hv₁'.ne']]
        dsimp [v₂]; field_simp [hv₁'.ne', hv₂_pos.ne']; ring) h2').trans_eq
        (congrArg ENNReal.ofReal (by dsimp [V₂]; split_ifs; rw [div_div, mul_comm])))
  have hsub : (scG n M₂ a Q₁ Q₂ θ₀ θ₁ θ₂)ᶜ ⊆ {q | (n : ℝ) * θ₀ < Real.log (scR n a Q₁ Q₂ q)} ∪
      ({q | (n : ℝ) * θ₁ < Real.log (scR₁ n a Q₁ Q₂ q)} ∪
        {q | ¬(Q₂ = 0 ∧ M₂ = 1) ∧ (n : ℝ) * θ₂ < Real.log (scR₂ n a Q₁ Q₂ q)}) := fun q hq ↦ by
    simp only [scG, Set.mem_compl_iff, Set.mem_ofPred_eq, not_and] at hq
    by_cases h0 : (n : ℝ) * θ₀ < Real.log (scR n a Q₁ Q₂ q); · exact Or.inl h0
    by_cases h1 : (n : ℝ) * θ₁ < Real.log (scR₁ n a Q₁ Q₂ q); · exact Or.inr (Or.inl h1)
    have h2 := not_imp.mp (hq (not_lt.mp h0) (not_lt.mp h1))
    exact Or.inr (Or.inr ⟨fun hq2 ↦ h2.1 hq2.1 hq2.2, not_le.mp h2.2⟩)
  have hV_nn : 0 ≤ V₀ ∧ 0 ≤ V₁ ∧ 0 ≤ V₂ := ⟨div_nonneg (variance_nonneg _ _) (sq_nonneg _),
    div_nonneg (variance_nonneg _ _) (sq_nonneg _), by
      dsimp [V₂]; split_ifs; exacts [div_nonneg (variance_nonneg _ _) (sq_nonneg _), le_rfl]⟩
  refine ⟨hm0.inter (hm1.inter hm2), (measure_mono hsub).trans ((measure_union_le _ _).trans
    ((add_le_add hp0 ((measure_union_le _ _).trans (add_le_add hp1 hp2))).trans_eq ?_))⟩
  rw [← ENNReal.ofReal_add (div_nonneg hV_nn.2.1 hn_pos.le) (div_nonneg hV_nn.2.2 hn_pos.le),
    ← ENNReal.ofReal_add (div_nonneg hV_nn.1 hn_pos.le)
      (add_nonneg (div_nonneg hV_nn.2.1 hn_pos.le) (div_nonneg hV_nn.2.2 hn_pos.le))]
  congr 1; ring

private lemma sc_ind_U_le {n : ℕ} (hn : 0 < n) {v₂ M₄ C_tail : ℝ} (hv₂ : 1 ≤ v₂)
    (hC_tail : 0 ≤ C_tail) {Q_ideal Q_ball : Measure (scQSp n)} [IsProbabilityMeasure Q_ideal]
    (hQ_le : Q_ball ≤ (4 : ℝ≥0∞) • Q_ideal)
    (hS_sq_int : Integrable (fun q : scQSp n ↦ (∑ i : Fin n, (q.2 i) ^ 2) ^ 2) Q_ideal)
    (hS_sq_le : ∫ q : scQSp n, (∑ i : Fin n, (q.2 i) ^ 2) ^ 2 ∂Q_ideal ≤ (n : ℝ) ^ 2 * M₄)
    {G : Set (scQSp n)} (hG_meas : MeasurableSet G)
    (hGc : Q_ideal Gᶜ ≤ ENNReal.ofReal (C_tail / (n : ℝ))) :
    let K_U := 3 * ((Real.log 11) ^ 2 + (Real.log v₂) ^ 2 / 4 + (2 * v₂)⁻¹ ^ 2 * M₄)
    Integrable (Gᶜ.indicator (scU n v₂)) Q_ball ∧
    ∫ q, Gᶜ.indicator (scU n v₂) q ∂Q_ball ≤ 2 * (C_tail + K_U) * Real.sqrt n := by
  intro K_U; have hv₂_pos : 0 < v₂ := by linarith
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hU_nn (q) : 0 ≤ scU n v₂ q := add_nonneg (add_nonneg (Real.log_nonneg (by norm_num))
    (mul_nonneg (by positivity) (Real.log_nonneg hv₂)))
    (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  have hU_meas : Measurable (scU n v₂) := by unfold scU; fun_prop
  let A := ((Real.log 11) ^ 2 + (Real.log v₂) ^ 2 / 4) * (n : ℝ) ^ 2
  let B_sq (q : scQSp n) := 3 * (A + (2 * v₂)⁻¹ ^ 2 * (∑ i : Fin n, (q.2 i) ^ 2) ^ 2)
  have hB_int : Integrable B_sq Q_ideal :=
    ((integrable_const A).add (hS_sq_int.const_mul _)).const_mul 3
  have hU_pt (q : scQSp n) : scU n v₂ q ^ 2 ≤ B_sq q := by
    have h1 : (Real.log 11) ^ 2 ≤ (Real.log 11) ^ 2 * (n : ℝ) ^ 2 :=
      le_mul_of_one_le_right (sq_nonneg _) (by nlinarith)
    have h2 : ((n : ℝ) / 2 * Real.log v₂) ^ 2 = ((Real.log v₂) ^ 2 / 4) * (n : ℝ) ^ 2 := by ring
    have h4 : ((2 * v₂)⁻¹ * ∑ i : Fin n, (q.2 i) ^ 2) ^ 2 =
        (2 * v₂)⁻¹ ^ 2 * (∑ i : Fin n, (q.2 i) ^ 2) ^ 2 := mul_pow _ _ _
    dsimp [scU, B_sq, A]; nlinarith [sq_nonneg (Real.log 11 - (n : ℝ) / 2 * Real.log v₂),
      sq_nonneg ((n : ℝ) / 2 * Real.log v₂ - (2 * v₂)⁻¹ * ∑ i : Fin n, (q.2 i) ^ 2),
      sq_nonneg ((2 * v₂)⁻¹ * ∑ i : Fin n, (q.2 i) ^ 2 - Real.log 11)]
  have hU_sq_int : Integrable (fun q ↦ scU n v₂ q ^ 2) Q_ideal := hB_int.mono'
    (hU_meas.pow_const 2).aestronglyMeasurable
    (ae_of_all _ fun q ↦ (Real.norm_of_nonneg (sq_nonneg _)).trans_le (hU_pt q))
  have hU_sq_le : ∫ q, scU n v₂ q ^ 2 ∂Q_ideal ≤ K_U * (n : ℝ) ^ 2 := by
    refine (integral_mono hU_sq_int hB_int hU_pt).trans ?_
    rw [integral_const_mul, integral_add (integrable_const A) (hS_sq_int.const_mul _),
      integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul]
    dsimp [K_U, A]; nlinarith
  let t := (n : ℝ) * Real.sqrt n; have ht : 0 < t := mul_pos hn_pos (Real.sqrt_pos.mpr hn_pos)
  have hpt (q : scQSp n) : Gᶜ.indicator (scU n v₂) q ≤
      2⁻¹ * (t * Gᶜ.indicator (fun _ ↦ (1 : ℝ)) q + t⁻¹ * scU n v₂ q ^ 2) := by
    by_cases hq : q ∈ Gᶜ
    · simp only [Set.indicator_of_mem hq]; rw [← sub_nonneg]
      calc 0 ≤ (t - scU n v₂ q) ^ 2 / (2 * t) := div_nonneg (sq_nonneg _) (by positivity)
        _ = _ := by field_simp [ht.ne']; ring
    · simp only [Set.indicator_of_notMem hq]; positivity
  have h1_int : Integrable (Gᶜ.indicator (fun _ ↦ (1 : ℝ))) Q_ideal :=
    (integrable_const (1 : ℝ)).indicator hG_meas.compl
  have hrhs_int : Integrable (fun q ↦ 2⁻¹ * (t * Gᶜ.indicator (fun _ ↦ (1 : ℝ)) q +
      t⁻¹ * scU n v₂ q ^ 2)) Q_ideal :=
    ((h1_int.const_mul t).add (hU_sq_int.const_mul t⁻¹)).const_mul 2⁻¹
  have hrhs_qb := (hrhs_int.smul_measure (by norm_num : (4 : ℝ≥0∞) ≠ ⊤)).mono_measure hQ_le
  have hlhs_int := hrhs_qb.mono' (hU_meas.indicator hG_meas.compl).aestronglyMeasurable
    (ae_of_all _ fun q ↦ (Real.norm_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ hU_nn _)
      _)).trans_le (hpt q))
  refine ⟨hlhs_int, (integral_mono hlhs_int hrhs_qb hpt).trans ((integral_mono_measure hQ_le
    (ae_of_all _ fun q ↦ mul_nonneg (by norm_num) (add_nonneg (mul_nonneg ht.le
      (Set.indicator_nonneg (fun _ _ ↦ by norm_num) _)) (mul_nonneg (by positivity)
        (sq_nonneg _)))) (hrhs_int.smul_measure (by norm_num : (4 : ℝ≥0∞) ≠ ⊤))).trans ?_)⟩
  rw [integral_smul_measure, ENNReal.toReal_ofNat, smul_eq_mul, integral_const_mul,
    integral_add (h1_int.const_mul t) (hU_sq_int.const_mul t⁻¹), integral_const_mul,
    integral_const_mul, integral_indicator hG_meas.compl, setIntegral_const, smul_eq_mul, mul_one]
  have h_t1 : t * Q_ideal.real Gᶜ ≤ C_tail * Real.sqrt n :=
    (mul_le_mul_of_nonneg_left (ENNReal.toReal_le_of_le_ofReal (by positivity) hGc) ht.le
      ).trans_eq (by dsimp [t]; field_simp [hn_pos.ne'])
  have h_t2 : t⁻¹ * ∫ q, scU n v₂ q ^ 2 ∂Q_ideal ≤ K_U * Real.sqrt n := by
    refine (mul_le_mul_of_nonneg_left hU_sq_le (by positivity)).trans_eq ?_
    have hsq : Real.sqrt n * ((n : ℝ) * Real.sqrt n) = (n : ℝ) ^ 2 := by
      rw [mul_left_comm, Real.mul_self_sqrt hn_pos.le, sq]
    dsimp [t]; rw [inv_mul_eq_div, div_eq_iff (mul_ne_zero hn_pos.ne' (Real.sqrt_pos.mpr
      hn_pos).ne'), mul_assoc _ (Real.sqrt n), hsq]
  linarith

private lemma inv_nat_mul_exp_le_one {K : ℕ} [NeZero K] {x θ : ℝ} (hx : x ≤ θ)
    (hθ : θ ≤ Real.log (K : ℝ)) : (K : ℝ)⁻¹ * Real.exp x ≤ 1 := by
  have hK : (0 : ℝ) < K := Nat.cast_pos.mpr (NeZero.pos K)
  have hexp := Real.exp_le_exp.mpr (hx.trans hθ)
  rw [Real.exp_log hK] at hexp; exact (inv_mul_le_one₀ hK).mpr hexp

private lemma two_inv_nat_mul_gRat_le {n K : ℕ} [NeZero K] {v₁ v₂ : ℝ} (hv₁ : 1 ≤ v₁)
    (hv₂ : 1 ≤ v₂) (m y : Fin n → ℝ) : 2 * (K : ℝ)⁻¹ * gRatN m 0 v₁ v₂ y ≤
      2 * (v₂ ^ ((n : ℝ) / 2) * Real.exp ((2 * v₂)⁻¹ * ∑ i : Fin n, (y i) ^ 2)) := by
  have hK : (K : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (NeZero.pos K))
  have hpow := Real.rpow_le_rpow (by positivity) (div_le_self (by linarith : 0 ≤ v₂) hv₁)
    (by positivity : 0 ≤ (n : ℝ) / 2)
  have hle := (gRatN_zero_le (by linarith) (by linarith) m y).trans
    (mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le)
  have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hK
    (gRatN_pos (by linarith : 0 < v₁) (by linarith : 0 < v₂) m 0 y).le) (by norm_num : (0 : ℝ) ≤ 2)
  linarith

private lemma sc_B_log_le {n M₂ M_d : ℕ} [NeZero M_d] [NeZero M₂] {a Q₁ Q₂ θ₀ θ₁ θ₂ : ℝ}
    (ha : 0 ≤ a) (hQ₁ : 0 ≤ Q₁) (hQ₂ : 0 ≤ Q₂) (hθ₀ : (n : ℝ) * θ₀ ≤ Real.log ((M_d : ℝ) * M₂))
    (hθ₁ : (n : ℝ) * θ₁ ≤ Real.log (M_d : ℝ))
    (hθ₂ : (Q₂ = 0 ∧ M₂ = 1) ∨ (n : ℝ) * θ₂ ≤ Real.log (M₂ : ℝ)) {q : scQSp n} {avg : ℝ}
    (havg_ge0 : 0 < avg) (havg_le : avg ≤
      6 + (M_d * M₂ : ℝ)⁻¹ * scR n a Q₁ Q₂ q + 2 * (M_d : ℝ)⁻¹ * scR₁ n a Q₁ Q₂ q +
        if Q₂ = 0 ∧ M₂ = 1 then 0 else 2 * (M₂ : ℝ)⁻¹ * scR₂ n a Q₁ Q₂ q) :
    Real.log avg ≤
      Real.log 11 + (scG n M₂ a Q₁ Q₂ θ₀ θ₁ θ₂)ᶜ.indicator (scU n (1 + a * Q₁ + Q₂)) q := by
  let v₂ := 1 + a * Q₁ + Q₂; have hv₂ : 1 ≤ v₂ := by dsimp [v₂]; linarith [mul_nonneg ha hQ₁]
  have hv₂_pos : 0 < v₂ := by linarith
  have hv₁ : 1 ≤ 1 + Q₂ := by linarith
  have hv₁' : 1 ≤ 1 + a * Q₁ := by linarith [mul_nonneg ha hQ₁]
  have hR_pos := gRatN_pos one_pos hv₂_pos (fun i ↦ √a * q.1.1 i + q.1.2 i) 0 q.2
  have hR₁_pos := gRatN_pos (by linarith : 0 < 1 + Q₂) hv₂_pos (fun i ↦ √a * q.1.1 i) 0 q.2
  have hR₂_pos := gRatN_pos (by linarith : 0 < 1 + a * Q₁) hv₂_pos q.1.2 0 q.2
  by_cases hG : q ∈ scG n M₂ a Q₁ Q₂ θ₀ θ₁ θ₂
  · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hG), add_zero]
    refine Real.log_le_log havg_ge0 (havg_le.trans ?_)
    have hR0 : (M_d * M₂ : ℝ)⁻¹ * scR n a Q₁ Q₂ q ≤ 1 := by
      have hMd : (0 : ℝ) < M_d := Nat.cast_pos.mpr (NeZero.pos M_d)
      have hM₂ : (0 : ℝ) < M₂ := Nat.cast_pos.mpr (NeZero.pos M₂)
      have hexp := Real.exp_le_exp.mpr (hG.1.trans hθ₀)
      rw [Real.exp_log hR_pos, Real.exp_log (mul_pos hMd hM₂)] at hexp
      exact (inv_mul_le_one₀ (mul_pos hMd hM₂)).mpr hexp
    have hR1 : 2 * (M_d : ℝ)⁻¹ * scR₁ n a Q₁ Q₂ q ≤ 2 := by
      dsimp only [scR₁]; rw [mul_assoc, ← Real.exp_log hR₁_pos]
      nlinarith [inv_nat_mul_exp_le_one hG.2.1 hθ₁]
    have hR2 : (if Q₂ = 0 ∧ M₂ = 1 then 0 else 2 * (M₂ : ℝ)⁻¹ * scR₂ n a Q₁ Q₂ q) ≤ 2 := by
      by_cases h2 : Q₂ = 0 ∧ M₂ = 1; · simp [h2]
      simp only [h2, ↓reduceIte]; rcases hθ₂ with h2' | h2'; · exact absurd h2' h2
      dsimp only [scR₂]; rw [mul_assoc, ← Real.exp_log hR₂_pos]
      nlinarith [inv_nat_mul_exp_le_one (hG.2.2 h2) h2']
    linarith
  · rw [Set.indicator_of_mem hG]
    set E_bd := v₂ ^ ((n : ℝ) / 2) * Real.exp ((2 * v₂)⁻¹ * ∑ i : Fin n, (q.2 i) ^ 2)
    have hR0 : (M_d * M₂ : ℝ)⁻¹ * scR n a Q₁ Q₂ q ≤ E_bd :=
      (mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ (one_le_mul_of_one_le_of_one_le
        (by exact_mod_cast NeZero.pos M_d) (by exact_mod_cast NeZero.pos M₂))) hR_pos.le).trans
        (by simpa [scR, E_bd, one_mul] using gRatN_zero_le one_pos hv₂_pos _ q.2)
    have hR1 : 2 * (M_d : ℝ)⁻¹ * scR₁ n a Q₁ Q₂ q ≤ 2 * E_bd :=
      two_inv_nat_mul_gRat_le (K := M_d) hv₁ hv₂ (fun i ↦ √a * q.1.1 i) q.2
    have hR2 : (if Q₂ = 0 ∧ M₂ = 1 then 0 else 2 * (M₂ : ℝ)⁻¹ * scR₂ n a Q₁ Q₂ q) ≤ 2 * E_bd := by
      split_ifs; · positivity
      · exact two_inv_nat_mul_gRat_le hv₁' hv₂ q.1.2 q.2
    have hE_ge1 : 1 ≤ E_bd :=
      one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hv₂ (by positivity))
        (Real.one_le_exp (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)))
    have hlog_le : Real.log avg ≤ scU n (1 + a * Q₁ + Q₂) q :=
      (Real.log_le_log havg_ge0 (by linarith : avg ≤ 11 * E_bd)).trans_eq (by
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_mul (by positivity)
          (Real.exp_pos _).ne', Real.log_rpow hv₂_pos, Real.log_exp]; dsimp [scU, v₂]; ring)
    linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 11)]

private abbrev scRestSp (n M_s M_d M₂ : ℕ) (wd : Fin M_s × Fin M_d) (k : Fin M₂) :=
  ({j // j ≠ wd} → Fin n → ℝ) × ({j // j ≠ k} → Fin n → ℝ)
private def scSplitEquiv {n M_s M_d M₂ : ℕ} (wd : Fin M_s × Fin M_d) (k : Fin M₂) :
    CodeSp n M_s M_d M₂ ≃ᵐ ((Fin n → ℝ) × (Fin n → ℝ)) × scRestSp n M_s M_d M₂ wd k :=
  ((splitPiAt (β := Fin n → ℝ) wd).prodCongr (splitPiAt (β := Fin n → ℝ) k)).trans splitEnsEquiv
private lemma sum_erase_le_real {K : ℕ} (x : Fin K) {f : Fin K → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ y, y ≠ x → f y ≤ C) : ∑ y ∈ Finset.univ.erase x, f y ≤ (K : ℝ) * C :=
  (Finset.sum_le_card_nsmul _ _ C fun y hy ↦ h y (Finset.mem_erase.mp hy).1).trans (by
    rw [nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr ((Finset.card_le_univ _).trans_eq (Fintype.card_fin K))) hC)

private lemma sc_rhoE_rest_integral_le {n M_s M_d M₂ : ℕ} [NeZero M_d] [NeZero M₂]
    {a Q₁ Pbar₁ Q₂ Pbar₂ θ₀ θ₁ θ₂ : ℝ} (ha : 0 ≤ a) (hQ₁ : 0 ≤ Q₁) (hQ₂ : 0 ≤ Q₂)
    (hB₁ : (2 : ℝ≥0∞)⁻¹ ≤ piG n Q₁ (gBall n Pbar₁))
    (hB₂ : (2 : ℝ≥0∞)⁻¹ ≤ piG n Q₂ (gBall n Pbar₂))
    (hθ₀ : (n : ℝ) * θ₀ ≤ Real.log ((M_d : ℝ) * M₂)) (hθ₁ : (n : ℝ) * θ₁ ≤ Real.log (M_d : ℝ))
    (hθ₂ : (Q₂ = 0 ∧ M₂ = 1) ∨ (n : ℝ) * θ₂ ≤ Real.log (M₂ : ℝ)) (w : Fin M_s) (d : Fin M_d)
    (k : Fin M₂) (q : scQSp n) (hq2_z : Q₂ = 0 ∧ M₂ = 1 → q.1.2 = 0)
    (hf_r_int : Integrable (fun r ↦ Real.log (rhoE a (1 + a * Q₁ + Q₂)
      ((scSplitEquiv (w, d) k).symm (q.1, r)).1 ((scSplitEquiv (w, d) k).symm (q.1, r)).2 w q.2))
      ((Measure.pi fun _ : {j // j ≠ (w, d)} ↦ btG n Q₁ Pbar₁).prod
        (Measure.pi fun _ : {j // j ≠ k} ↦ btG n Q₂ Pbar₂))) :
    ∫ r, Real.log (rhoE a (1 + a * Q₁ + Q₂) ((scSplitEquiv (w, d) k).symm (q.1, r)).1
      ((scSplitEquiv (w, d) k).symm (q.1, r)).2 w q.2)
      ∂((Measure.pi fun _ : {j // j ≠ (w, d)} ↦ btG n Q₁ Pbar₁).prod
        (Measure.pi fun _ : {j // j ≠ k} ↦ btG n Q₂ Pbar₂)) ≤
      Real.log 11 + (scG n M₂ a Q₁ Q₂ θ₀ θ₁ θ₂)ᶜ.indicator (scU n (1 + a * Q₁ + Q₂)) q := by
  let v₂ := 1 + a * Q₁ + Q₂; have hv₂_pos : 0 < v₂ := by dsimp [v₂]; linarith [mul_nonneg ha hQ₁]
  have hv₁ : 0 < 1 + Q₂ := by linarith
  have hv₁' : 0 < 1 + a * Q₁ := by positivity
  have := isProb_btG hB₁; have := isProb_btG hB₂
  let μ₁ := btG n Q₁ Pbar₁; let μ₂ := btG n Q₂ Pbar₂; let e := scSplitEquiv (n := n) (w, d) k
  let P_rest := (Measure.pi fun _ : {j // j ≠ (w, d)} ↦ μ₁).prod
    (Measure.pi fun _ : {j // j ≠ k} ↦ μ₂)
  have he_symm (z : (Fin n → ℝ) × (Fin n → ℝ)) (r : scRestSp n M_s M_d M₂ (w, d) k) :
      e.symm (z, r) = ((splitPiAt (w, d)).symm (z.1, r.1), (splitPiAt k).symm (z.2, r.2)) := rfl
  let g_dk (d' : Fin M_d) (k' : Fin M₂) (r : scRestSp n M_s M_d M₂ (w, d) k) : ℝ :=
    gRatN (fun i ↦ √a * (e.symm (q.1, r)).1 (w, d') i + (e.symm (q.1, r)).2 k' i) 0 1 v₂ q.2
  have h_dd_kk : Integrable (g_dk d k) P_rest ∧ ∫ r, g_dk d k r ∂P_rest = scR n a Q₁ Q₂ q := by
    rw [show g_dk d k = fun _ ↦ scR n a Q₁ Q₂ q from funext fun _ ↦ by
      simp only [g_dk, scR, he_symm, splitPiAt_symm_self, v₂]]
    exact ⟨integrable_const _, by rw [integral_const, probReal_univ, smul_eq_mul, one_mul]⟩
  have h_dd_ne {k' : Fin M₂} (hk' : k' ≠ k) :
      Integrable (g_dk d k') P_rest ∧ ∫ r, g_dk d k' r ∂P_rest ≤ 2 * scR₁ n a Q₁ Q₂ q := by
    rw [show g_dk d k' = (fun x₂ ↦ gRatN (fun i ↦ √a * q.1.1 i + 1 * x₂ i) 0 1 v₂ q.2) ∘
      fun r : scRestSp n M_s M_d M₂ (w, d) k ↦ r.2 ⟨k', hk'⟩ from funext fun r ↦ by
        simp [g_dk, he_symm, splitPiAt_symm_self, splitPiAt_symm_of_ne k _ _ hk']]
    refine integral_comp_le_of_lintegral (btG_le_two_smul hB₂)
      ((measurePreserving_eval (fun _ : {j // j ≠ k} ↦ μ₂) ⟨k', hk'⟩).comp measurePreserving_snd)
      (mRatN 1 v₂ (measurable_pi_iff.mpr fun _ ↦ by fun_prop) measurable_const measurable_const)
      (fun _ ↦ (gRatN_pos one_pos hv₂_pos _ _ _).le)
      (mul_nonneg (by norm_num) (gRatN_pos hv₁ hv₂_pos _ _ _).le) (by
        rw [lintegral_smul_measure, smul_eq_mul]
        change 2 * ∫⁻ x₂, ENNReal.ofReal (gRatN (fun i ↦ √a * q.1.1 i + 1 * x₂ i) 0 1 v₂ q.2)
          ∂piG n Q₂ ≤ _
        rw [lintegral_gRatN_affine one_pos hv₂_pos hQ₂ (fun i ↦ √a * q.1.1 i) 0 q.2 1,
          one_pow, one_mul, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)])
  have h_ne_kk {d' : Fin M_d} (hd' : d' ≠ d) :
      Integrable (g_dk d' k) P_rest ∧ ∫ r, g_dk d' k r ∂P_rest ≤ 2 * scR₂ n a Q₁ Q₂ q := by
    have hne : (w, d') ≠ (w, d) := fun h ↦ hd' (congr_arg Prod.snd h)
    rw [show g_dk d' k = (fun x₁ ↦ gRatN (fun i ↦ q.1.2 i + √a * x₁ i) 0 1 v₂ q.2) ∘
      fun r : scRestSp n M_s M_d M₂ (w, d) k ↦ r.1 ⟨(w, d'), hne⟩ from funext fun r ↦ by
        simp [g_dk, he_symm, splitPiAt_symm_self, splitPiAt_symm_of_ne (w, d) _ _ hne,
          add_comm (q.1.2 _)]]
    refine integral_comp_le_of_lintegral (btG_le_two_smul hB₁)
      ((measurePreserving_eval (fun _ : {j // j ≠ (w, d)} ↦ μ₁) ⟨(w, d'), hne⟩).comp
        measurePreserving_fst)
      (mRatN 1 v₂ (measurable_pi_iff.mpr fun _ ↦ by fun_prop) measurable_const measurable_const)
      (fun _ ↦ (gRatN_pos one_pos hv₂_pos _ _ _).le)
      (mul_nonneg (by norm_num) (gRatN_pos hv₁' hv₂_pos _ _ _).le) (by
        rw [lintegral_smul_measure, smul_eq_mul]
        change 2 * ∫⁻ x₁, ENNReal.ofReal (gRatN (fun i ↦ q.1.2 i + √a * x₁ i) 0 1 v₂ q.2)
          ∂piG n Q₁ ≤ _
        rw [lintegral_gRatN_affine one_pos hv₂_pos hQ₁ q.1.2 0 q.2 (√a), Real.sq_sqrt ha,
          ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)])
  have h_ne_ne {d' : Fin M_d} (hd' : d' ≠ d) {k' : Fin M₂} (hk' : k' ≠ k) :
      Integrable (g_dk d' k') P_rest ∧ ∫ r, g_dk d' k' r ∂P_rest ≤ 4 := by
    have hne : (w, d') ≠ (w, d) := fun h ↦ hd' (congr_arg Prod.snd h)
    rw [show g_dk d' k' = (fun z : (Fin n → ℝ) × (Fin n → ℝ) ↦ gRatN (fun i ↦ √a * z.1 i + z.2 i)
        0 1 v₂ q.2) ∘ fun r : scRestSp n M_s M_d M₂ (w, d) k ↦ (r.1 ⟨(w, d'), hne⟩,
        r.2 ⟨k', hk'⟩) from funext fun r ↦ by
      simp [g_dk, he_symm, splitPiAt_symm_of_ne (w, d) _ _ hne, splitPiAt_symm_of_ne k _ _ hk']]
    refine integral_comp_le_of_lintegral (prod_two_smul_le_four_smul (btG_le_two_smul hB₁)
        (btG_le_two_smul hB₂))
      ((measurePreserving_eval (fun _ : {j // j ≠ (w, d)} ↦ μ₁) ⟨(w, d'), hne⟩).prod
        (measurePreserving_eval (fun _ : {j // j ≠ k} ↦ μ₂) ⟨k', hk'⟩))
      (mRatN 1 v₂ (measurable_pi_iff.mpr fun _ ↦ by fun_prop) measurable_const measurable_const)
      (fun _ ↦ (gRatN_pos one_pos hv₂_pos _ _ _).le) (by norm_num) (by
        rw [lintegral_smul_measure, smul_eq_mul]
        have heq := lintegral_gRatN_prod_eq_one one_pos hQ₁ hQ₂ (√a) 1 q.2
        simp only [Real.sq_sqrt ha, one_pow, one_mul] at heq
        change 4 * ∫⁻ z, ENNReal.ofReal (gRatN (fun i ↦ √a * z.1 i + z.2 i) 0 1 v₂ q.2)
          ∂((piG n Q₁).prod (piG n Q₂)) ≤ ENNReal.ofReal 4
        rw [show (1 : ℝ) + a * Q₁ + Q₂ = v₂ from rfl] at heq; rw [heq, mul_one]; simp)
  have hg_int (d' k') : Integrable (g_dk d' k') P_rest := by
    by_cases hd' : d' = d <;> by_cases hk' : k' = k
    · subst hd' hk'; exact h_dd_kk.1
    · subst hd'; exact (h_dd_ne hk').1
    · subst hk'; exact (h_ne_kk hd').1
    · exact (h_ne_ne hd' hk').1
  have hrho_int : Integrable (fun r ↦ rhoE a v₂ (e.symm (q.1, r)).1
      (e.symm (q.1, r)).2 w q.2) P_rest :=
    (integrable_finsetSum Finset.univ fun d' _ ↦
      integrable_finsetSum Finset.univ fun k' _ ↦ hg_int d' k').const_mul _
  let B_fn := 6 + (M_d * M₂ : ℝ)⁻¹ * scR n a Q₁ Q₂ q + 2 * (M_d : ℝ)⁻¹ * scR₁ n a Q₁ Q₂ q +
    if Q₂ = 0 ∧ M₂ = 1 then 0 else 2 * (M₂ : ℝ)⁻¹ * scR₂ n a Q₁ Q₂ q
  have hB_ge : 6 ≤ B_fn := by
    have h0 : 0 ≤ (M_d * M₂ : ℝ)⁻¹ * scR n a Q₁ Q₂ q :=
      mul_nonneg (by positivity) (gRatN_pos one_pos hv₂_pos _ _ _).le
    have h1 : 0 ≤ 2 * (M_d : ℝ)⁻¹ * scR₁ n a Q₁ Q₂ q :=
      mul_nonneg (by positivity) (gRatN_pos hv₁ hv₂_pos _ _ _).le
    have h2 : 0 ≤ if Q₂ = 0 ∧ M₂ = 1 then 0 else 2 * (M₂ : ℝ)⁻¹ * scR₂ n a Q₁ Q₂ q := by
      split_ifs; · exact le_rfl
      exact mul_nonneg (by positivity) (gRatN_pos hv₁' hv₂_pos _ _ _).le
    dsimp [B_fn]; linarith
  have hrho_le : ∫ r, rhoE a v₂ (e.symm (q.1, r)).1 (e.symm (q.1, r)).2 w q.2 ∂P_rest ≤ B_fn := by
    have hsplit : ∑ d' : Fin M_d, ∑ k' : Fin M₂, ∫ r, g_dk d' k' r ∂P_rest =
        (∫ r, g_dk d k r ∂P_rest) + (∑ k' ∈ Finset.univ.erase k, ∫ r, g_dk d k' r ∂P_rest) +
        (∑ d' ∈ Finset.univ.erase d, ∫ r, g_dk d' k r ∂P_rest) +
        ∑ d' ∈ Finset.univ.erase d, ∑ k' ∈ Finset.univ.erase k, ∫ r, g_dk d' k' r ∂P_rest := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ d)]
      simp_rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), Finset.sum_add_distrib]; ring
    have hMd : (0 : ℝ) < M_d := Nat.cast_pos.mpr (NeZero.pos M_d)
    have hM₂ : (0 : ℝ) < M₂ := Nat.cast_pos.mpr (NeZero.pos M₂)
    have h1 := sum_erase_le_real (C := 2 * scR₁ n a Q₁ Q₂ q) k
      (mul_nonneg (by norm_num) (gRatN_pos hv₁ hv₂_pos _ _ _).le) fun _ hk' ↦ (h_dd_ne hk').2
    have h2 := sum_erase_le_real (C := 2 * scR₂ n a Q₁ Q₂ q) d
      (mul_nonneg (by norm_num) (gRatN_pos hv₁' hv₂_pos _ _ _).le) fun _ hd' ↦ (h_ne_kk hd').2
    have h3 := sum_erase_le_real d (by positivity) fun d' hd' ↦
      sum_erase_le_real k (by norm_num) fun k' hk' ↦ (h_ne_ne hd' hk').2
    have hsum_int : ∫ r, rhoE a v₂ (e.symm (q.1, r)).1 (e.symm (q.1, r)).2 w q.2 ∂P_rest =
        (M_d : ℝ)⁻¹ * (M₂ : ℝ)⁻¹ * ∑ d' : Fin M_d, ∑ k' : Fin M₂, ∫ r, g_dk d' k' r ∂P_rest := by
      simp only [rhoE_def, integral_const_mul]
      rw [integral_finsetSum Finset.univ fun d' _ ↦ integrable_finsetSum Finset.univ fun k' _ ↦
        hg_int d' k']
      exact congrArg _ (Finset.sum_congr rfl fun d' _ ↦
        integral_finsetSum Finset.univ fun k' _ ↦ hg_int d' k')
    have h_term3 : (M_d : ℝ)⁻¹ * (M₂ : ℝ)⁻¹ * ((M_d : ℝ) * (2 * scR₂ n a Q₁ Q₂ q)) ≤
        2 + if Q₂ = 0 ∧ M₂ = 1 then 0 else 2 * (M₂ : ℝ)⁻¹ * scR₂ n a Q₁ Q₂ q := by
      by_cases h2z : Q₂ = 0 ∧ M₂ = 1
      · have hR2_one : scR₂ n a Q₁ Q₂ q = 1 := by
          simp [scR₂, hq2_z h2z, h2z.1, gRatN_def, gRat1_def, div_self
            (gaussianPDFReal_pos _ _ _ (toNNPos hv₁')).ne']
        rw [hR2_one]; simp [h2z, hMd.ne']
      · simp only [h2z, ↓reduceIte]
        rw [show (M_d : ℝ)⁻¹ * (M₂ : ℝ)⁻¹ * ((M_d : ℝ) * (2 * scR₂ n a Q₁ Q₂ q)) =
          2 * (M₂ : ℝ)⁻¹ * scR₂ n a Q₁ Q₂ q by field_simp [hMd.ne', hM₂.ne']]; linarith
    rw [hsum_int, hsplit]
    calc _ ≤ (M_d : ℝ)⁻¹ * (M₂ : ℝ)⁻¹ * (scR n a Q₁ Q₂ q + (M₂ : ℝ) * (2 * scR₁ n a Q₁ Q₂ q) +
          (M_d : ℝ) * (2 * scR₂ n a Q₁ Q₂ q) + (M_d : ℝ) * ((M₂ : ℝ) * 4)) := by
          gcongr; exact h_dd_kk.2.le
      _ = (M_d * M₂ : ℝ)⁻¹ * scR n a Q₁ Q₂ q + 2 * (M_d : ℝ)⁻¹ * scR₁ n a Q₁ Q₂ q +
            ((M_d : ℝ)⁻¹ * (M₂ : ℝ)⁻¹ * ((M_d : ℝ) * (2 * scR₂ n a Q₁ Q₂ q))) + 4 := by
          field_simp [hMd.ne', hM₂.ne']
      _ ≤ B_fn := by dsimp [B_fn]; linarith
  have hjen : ∫ r, Real.log (rhoE a v₂ (e.symm (q.1, r)).1 (e.symm (q.1, r)).2 w q.2) ∂P_rest ≤
      Real.log B_fn := by
    have hq1 := hrho_int.div_const B_fn
    have hsub := integral_mono (hf_r_int.sub (integrable_const (Real.log B_fn)))
      (hq1.sub (integrable_const 1)) fun r ↦ by
        have hp := rhoE_pos (a := a) hv₂_pos (e.symm (q.1, r)).1 (e.symm (q.1, r)).2 w q.2
        have hl := Real.log_le_sub_one_of_pos (div_pos hp (by linarith : 0 < B_fn))
        rwa [Real.log_div hp.ne' (by linarith : B_fn ≠ 0)] at hl
    simp only [Pi.sub_apply] at hsub
    rw [integral_sub hf_r_int (integrable_const _), integral_sub hq1 (integrable_const _)] at hsub
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul, integral_div] at hsub
    have := (div_le_one (by linarith : 0 < B_fn)).mpr hrho_le; linarith
  exact hjen.trans (sc_B_log_le ha hQ₁ hQ₂ hθ₀ hθ₁ hθ₂ (by linarith) le_rfl)

private lemma eavesdropper_softCovering_expectation_le {n M_s M_d M₂ : ℕ} (hn : 0 < n)
    [NeZero M_s] [NeZero M_d] [NeZero M₂] {a Q₁ Pbar₁ Q₂ Pbar₂ : ℝ} (ha : 0 ≤ a) (hQ₁ : 0 ≤ Q₁)
    (hQ₂ : 0 ≤ Q₂) (hB₁ : (2 : ℝ≥0∞)⁻¹ ≤ piG n Q₁ (gBall n Pbar₁))
    (hB₂ : (2 : ℝ≥0∞)⁻¹ ≤ piG n Q₂ (gBall n Pbar₂)) {θ₀ θ₁ θ₂ : ℝ}
    (hθ₀ : 2⁻¹ * Real.log (1 + a * Q₁ + Q₂) < θ₀ ∧ (n : ℝ) * θ₀ ≤ Real.log ((M_d : ℝ) * M₂))
    (hθ₁ : 2⁻¹ * Real.log (1 + a * Q₁ / (1 + Q₂)) < θ₁ ∧ (n : ℝ) * θ₁ ≤ Real.log (M_d : ℝ))
    (hθ₂ : (Q₂ = 0 ∧ M₂ = 1) ∨
      (2⁻¹ * Real.log (1 + Q₂ / (1 + a * Q₁)) < θ₂ ∧ (n : ℝ) * θ₂ ≤ Real.log (M₂ : ℝ))) :
    let v₂ := 1 + a * Q₁ + Q₂
    let V₀ := variance (scF₀ a v₂) (γ₃ Q₁ Q₂) / (θ₀ - 2⁻¹ * Real.log v₂) ^ 2
    let V₁ :=
      variance (scF₁ a Q₂ v₂) (γ₃ Q₁ Q₂) / (θ₁ - 2⁻¹ * Real.log (1 + a * Q₁ / (1 + Q₂))) ^ 2
    let V₂ := if 2⁻¹ * Real.log (1 + Q₂ / (1 + a * Q₁)) < θ₂ then
      variance (scF₂ a Q₁ v₂) (γ₃ Q₁ Q₂) / (θ₂ - 2⁻¹ * Real.log (1 + Q₂ / (1 + a * Q₁))) ^ 2 else 0
    let M₄ := ∫ t : ℝ × ℝ × ℝ, (√a * t.1 + t.2.1 + t.2.2) ^ 4 ∂(γ₃ Q₁ Q₂)
    let K_U := 3 * ((Real.log 11) ^ 2 + (Real.log v₂) ^ 2 / 4 + (2 * v₂)⁻¹ ^ 2 * M₄)
    let C := max (Real.log 11) (2 * (V₀ + V₁ + V₂ + K_U))
    let P_ens := ensM n M_s M_d M₂ Q₁ Pbar₁ Q₂ Pbar₂
    let I_ub : CodeSp n M_s M_d M₂ → ℝ := fun p ↦ (M_s : ℝ)⁻¹ * (M_d : ℝ)⁻¹ * (M₂ : ℝ)⁻¹ *
      ∑ w : Fin M_s, ∑ d : Fin M_d, ∑ k : Fin M₂,
        ∫ y₂, Real.log (rhoE a v₂ p.1 p.2 w y₂) ∂(chE a (p.1 (w, d)) (p.2 k))
    Integrable I_ub P_ens ∧ ∫ p, I_ub p ∂P_ens ≤ C * (1 + Real.sqrt n) := by
  intro v₂ V₀ V₁ V₂ M₄ K_U C P_ens I_ub
  have hv₂ : 1 ≤ v₂ := by dsimp [v₂]; linarith [mul_nonneg ha hQ₁]
  have := isProb_btG hB₁; have := isProb_btG hB₂
  let μ₁ := btG n Q₁ Pbar₁; let μ₂ := btG n Q₂ Pbar₂; let μ₁₂ := μ₁.prod μ₂
  let κE := gaussianEavesdropperKernelN n a
  let Q_ideal := scQIdeal n a Q₁ Q₂; let Q_ball := scQBall n a Q₁ Pbar₁ Q₂ Pbar₂
  have : IsProbabilityMeasure Q_ideal := by dsimp [Q_ideal, scQIdeal]; infer_instance
  have : IsProbabilityMeasure Q_ball := by dsimp [Q_ball, scQBall]; infer_instance
  obtain ⟨hQ_le, hS_y2_int, hS_noise_int, hS_sq_int, hS_sq_le, hx₂_ae⟩ :=
    sc_ideal_integrals n hB₁ hB₂
  obtain ⟨hG_meas, hGc_le⟩ :=
    sc_tail_prob_le (M₂ := M₂) hn ha hQ₁ hQ₂ hθ₀.1 hθ₁.1 (hθ₂.imp id And.left)
  have hC_tail : 0 ≤ V₀ + V₁ + V₂ := add_nonneg (add_nonneg (div_nonneg (variance_nonneg _ _)
    (sq_nonneg _)) (div_nonneg (variance_nonneg _ _) (sq_nonneg _))) (by
      dsimp [V₂]; split_ifs; exacts [div_nonneg (variance_nonneg _ _) (sq_nonneg _), le_rfl])
  obtain ⟨hU_qb, hGc_U_le⟩ := sc_ind_U_le hn hv₂ hC_tail hQ_le hS_sq_int hS_sq_le hG_meas hGc_le
  have hwdk (w : Fin M_s) (d : Fin M_d) (k : Fin M₂) :
      Integrable (fun p : CodeSp n M_s M_d M₂ ↦
        ∫ y₂, Real.log (rhoE a v₂ p.1 p.2 w y₂) ∂(chE a (p.1 (w, d)) (p.2 k))) P_ens ∧
      ∫ p, (∫ y₂, Real.log (rhoE a v₂ p.1 p.2 w y₂) ∂(chE a (p.1 (w, d)) (p.2 k))) ∂P_ens ≤
        C * (1 + Real.sqrt n) := by
    let e := scSplitEquiv (n := n) (w, d) k
    let P_rest := (Measure.pi fun _ : {j // j ≠ (w, d)} ↦ μ₁).prod
      (Measure.pi fun _ : {j // j ≠ k} ↦ μ₂)
    have : IsProbabilityMeasure P_rest := by dsimp [P_rest]; infer_instance
    have he : MeasurePreserving e P_ens (μ₁₂.prod P_rest) :=
      (mp_splitEnsEquiv μ₁ _ μ₂ _).comp ((mp_splitPiAt (w, d) μ₁).prod (mp_splitPiAt k μ₂))
    have hch_symm (z : (Fin n → ℝ) × (Fin n → ℝ)) (r) :
        chE a ((e.symm (z, r)).1 (w, d)) ((e.symm (z, r)).2 k) = κE z := by
      change chE a ((splitPiAt (w, d)).symm (z.1, r.1) (w, d))
        ((splitPiAt k).symm (z.2, r.2) k) = κE z
      rw [splitPiAt_symm_self, splitPiAt_symm_self, gaussianEavesdropperKernelN_apply]
    let κ_u : Kernel (((Fin n → ℝ) × (Fin n → ℝ)) × scRestSp n M_s M_d M₂ (w, d) k)
        (Fin n → ℝ) := κE.comap Prod.fst measurable_fst
    have : IsMarkovKernel κ_u := ⟨fun u ↦ by rw [Kernel.comap_apply]; infer_instance⟩
    let f_code (p : CodeSp n M_s M_d M₂) (y₂ : Fin n → ℝ) : ℝ := Real.log (rhoE a v₂ p.1 p.2 w y₂)
    have hf_meas : Measurable (Function.uncurry f_code) := Real.measurable_log.comp
      (measurable_const.mul (Finset.measurable_sum _ fun d' _ ↦ Finset.measurable_sum _ fun k' _ ↦
        mRatN 1 v₂ (measurable_pi_iff.mpr fun _ ↦ by fun_prop) measurable_const measurable_snd))
    let M_bd (q : scQSp n) : ℝ := (|Real.log (M_d * M₂ : ℝ)| + (n : ℝ) / 2 * Real.log v₂) +
      (2 * v₂)⁻¹ * ∑ i : Fin n, (q.2 i) ^ 2 +
      2⁻¹ * ∑ i : Fin n, (q.2 i - (√a * q.1.1 i + q.1.2 i)) ^ 2
    have hM_nn (q : scQSp n) : 0 ≤ M_bd q := add_nonneg (add_nonneg (add_nonneg (abs_nonneg _)
      (mul_nonneg (by positivity) (Real.log_nonneg hv₂))) (mul_nonneg (by positivity)
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)))
      (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    have hM_int : Integrable M_bd Q_ball := (((integrable_const _).add (hS_y2_int.const_mul _)).add
      (hS_noise_int.const_mul _)).smul_measure ENNReal.ofNat_ne_top |>.mono_measure hQ_le
    have hM_fib (z : (Fin n → ℝ) × (Fin n → ℝ)) : Integrable (fun y₂ ↦ M_bd (z, y₂)) (κE z) := by
      rw [gaussianEavesdropperKernelN_apply]
      exact gaussianEavesdropper_log_integrable (fun i ↦ √a * z.1 i + z.2 i)
        (by dsimp [M_bd]; fun_prop) fun y₂ ↦ (abs_of_nonneg (hM_nn (z, y₂))).le
    have hbd_e (q : scQSp n) (r) : |f_code (e.symm (q.1, r)) q.2| ≤ M_bd q := by
      simpa only [show (e.symm (q.1, r)).1 (w, d) = q.1.1 from splitPiAt_symm_self _ _ _,
        show (e.symm (q.1, r)).2 k = q.1.2 from splitPiAt_symm_self _ _ _, M_bd] using
        eavesdropper_rho_log_abs_le (a := a) hv₂ (e.symm (q.1, r)).1 (e.symm (q.1, r)).2 w d k q.2
    have hf_pull_int : Integrable (fun u : scQSp n × scRestSp n M_s M_d M₂ (w, d) k ↦
        f_code (e.symm (u.1.1, u.2)) u.1.2) (Q_ball.prod P_rest) :=
      (hM_int.comp_fst P_rest).mono' (hf_meas.comp ((e.symm.measurable.comp
        ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).prodMk
        (measurable_snd.comp measurable_fst))).aestronglyMeasurable
        (ae_of_all _ fun ⟨q, r⟩ ↦ (Real.norm_eq_abs _).trans_le (hbd_e q r))
    have hF_pull_int : Integrable (fun u : ((Fin n → ℝ) × (Fin n → ℝ)) × _ ↦
        ∫ y₂, f_code (e.symm u) y₂ ∂(κE u.1)) (μ₁₂.prod P_rest) := by
      refine ((hM_int.integral_compProd).comp_fst P_rest).mono'
        (((show StronglyMeasurable (Function.uncurry fun u y₂ ↦ f_code (e.symm u) y₂) from
          (hf_meas.comp ((e.symm.measurable.comp measurable_fst).prodMk
            measurable_snd)).stronglyMeasurable).integral_kernel_prod_right
          (κ := κ_u)).aestronglyMeasurable.congr (ae_of_all _ fun ⟨z, r⟩ ↦ by simp [κ_u]))
        (ae_of_all _ fun ⟨z, r⟩ ↦ ?_)
      have hf_fib : Integrable (fun y₂ ↦ f_code (e.symm (z, r)) y₂) (κE z) := by
        rw [← hch_symm z r]
        exact gaussianEavesdropper_log_integrable _ (Real.measurable_log.comp (measurable_const.mul
          (Finset.measurable_sum _ fun d' _ ↦ Finset.measurable_sum _ fun k' _ ↦
            mRatN 1 v₂ measurable_const measurable_const measurable_id)))
          (eavesdropper_rho_log_abs_le hv₂ _ _ w d k)
      exact (norm_integral_le_integral_norm _).trans ((integral_mono hf_fib.norm (hM_fib z)
        fun y₂ ↦ (Real.norm_eq_abs _).trans_le (hbd_e (z, y₂) r)).trans_eq
        (by simp [Kernel.prodMkLeft_apply, κE]))
    have h_eq : ∫ p, (∫ y₂, f_code p y₂ ∂(chE a (p.1 (w, d)) (p.2 k))) ∂P_ens =
        ∫ q, (∫ r, f_code (e.symm (q.1, r)) q.2 ∂P_rest) ∂Q_ball := by
      have hswap (z : (Fin n → ℝ) × (Fin n → ℝ)) :
          ∫ r, ∫ y₂, f_code (e.symm (z, r)) y₂ ∂(κE z) ∂P_rest =
          ∫ y₂, ∫ r, f_code (e.symm (z, r)) y₂ ∂P_rest ∂(κE z) :=
        integral_integral_swap (f := fun r y₂ ↦ f_code (e.symm (z, r)) y₂)
          (((hM_fib z).comp_snd P_rest).mono' (hf_meas.comp ((e.symm.measurable.comp
            (measurable_const.prodMk measurable_fst)).prodMk measurable_snd)).aestronglyMeasurable
            (ae_of_all _ fun ⟨r, y₂⟩ ↦ (Real.norm_eq_abs _).trans_le (hbd_e (z, y₂) r)))
      calc ∫ p, (∫ y₂, f_code p y₂ ∂(chE a (p.1 (w, d)) (p.2 k))) ∂P_ens
          = ∫ u, (∫ y₂, f_code (e.symm u) y₂ ∂(κE u.1)) ∂(μ₁₂.prod P_rest) := by
            rw [← he.symm.integral_comp']
            exact integral_congr_ae (ae_of_all _ fun ⟨z, r⟩ ↦ by dsimp; rw [hch_symm])
        _ = ∫ z, ∫ y₂, (∫ r, f_code (e.symm (z, r)) y₂ ∂P_rest) ∂(κE z) ∂μ₁₂ := by
            rw [integral_prod _ hF_pull_int]; exact integral_congr_ae (ae_of_all _ hswap)
        _ = _ := (Measure.integral_compProd hf_pull_int.integral_prod_left).symm
    have hpt_ae : ∀ᵐ q ∂Q_ball, ∫ r, f_code (e.symm (q.1, r)) q.2 ∂P_rest ≤
        Real.log 11 + (scG n M₂ a Q₁ Q₂ θ₀ θ₁ θ₂)ᶜ.indicator (scU n v₂) q := by
      have hx2 : ∀ᵐ q ∂Q_ball, Q₂ = 0 ∧ M₂ = 1 → q.1.2 = 0 := by
        by_cases h2 : Q₂ = 0
        · filter_upwards [hx₂_ae h2] with q hq _ using hq
        · exact ae_of_all _ fun q h ↦ absurd h.1 h2
      filter_upwards [hx2] with q hq2_z
      refine sc_rhoE_rest_integral_le ha hQ₁ hQ₂ hB₁ hB₂ hθ₀.2 hθ₁.2 (hθ₂.imp id And.right)
        w d k q hq2_z ((integrable_const (M_bd q)).mono' ((hf_meas.comp ((e.symm.measurable.comp
          (measurable_const.prodMk measurable_id)).prodMk measurable_const)).aestronglyMeasurable)
          (ae_of_all _ fun r ↦ (Real.norm_eq_abs _).trans_le (hbd_e q r)))
    have h_int_le : ∫ q, (∫ r, f_code (e.symm (q.1, r)) q.2 ∂P_rest) ∂Q_ball ≤
        Real.log 11 + 2 * (V₀ + V₁ + V₂ + K_U) * Real.sqrt n := by
      have hadd := integral_add (integrable_const (Real.log 11)) hU_qb
      rw [integral_const, probReal_univ, smul_eq_mul, one_mul] at hadd
      have hmono := integral_mono_ae hf_pull_int.integral_prod_left
        ((integrable_const (Real.log 11)).add hU_qb) hpt_ae
      simp only [Pi.add_apply] at hmono
      change ∫ q, ∫ r, f_code (e.symm (q.1, r)) q.2 ∂P_rest ∂Q_ball ≤ _ at hmono
      dsimp [V₀, V₁, V₂, K_U] at hGc_U_le ⊢; linarith
    exact ⟨(he.symm.integrable_comp_emb e.symm.measurableEmbedding).mp
        (hF_pull_int.congr (ae_of_all _ fun ⟨z, r⟩ ↦ by dsimp; rw [hch_symm])),
      h_eq.symm ▸ h_int_le.trans (by
        nlinarith [le_max_left (Real.log 11) (2 * (V₀ + V₁ + V₂ + K_U)),
          le_max_right (Real.log 11) (2 * (V₀ + V₁ + V₂ + K_U)), Real.sqrt_nonneg n])⟩
  exact avg3_integral_le hwdk

end EavesdropperSoftCovering

/-! ### Operational Gaussian achievability (Theorem 2) -/

section GaussianAchievabilityTheorem

private lemma codebookSize_props (n : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    let M := Nat.ceil (Real.exp ((n : ℝ) * r))
    0 < M ∧ Real.exp ((n : ℝ) * r) ≤ (M : ℝ) ∧ (n : ℝ) * r ≤ Real.log (M : ℝ) ∧
      (M : ℝ) ≤ 2 * Real.exp ((n : ℝ) * r) := by
  intro M; have hp := Real.exp_pos ((n : ℝ) * r); have hle : Real.exp ((n : ℝ) * r) ≤ M :=
    Nat.le_ceil _
  have := Real.one_le_exp (mul_nonneg (Nat.cast_nonneg n) hr)
  exact ⟨Nat.ceil_pos.mpr hp, hle, by simpa using Real.log_le_log hp hle,
    (Nat.ceil_lt_add_one hp.le).le.trans (by linarith)⟩

private def ballThresholdN (Q P : ℝ) : ℕ :=
  Nat.ceil (2 * variance (fun t : ℝ ↦ t ^ 2) (gaussianReal 0 Q.toNNReal) / (P - Q) ^ 2) + 1
private lemma ball_ge_half_of_le {n : ℕ} {Q P : ℝ} (hQ : 0 ≤ Q) (hP : 0 ≤ P)
    (hQP : Q = 0 ∨ Q < P) (hn : (if Q < P then ballThresholdN Q P else 1) ≤ n) :
    (2 : ℝ≥0∞)⁻¹ ≤ piG n Q (gBall n P) := by
  split_ifs at hn with hlt
  · exact ball_measure_ge_half n hQ hlt hn
  · rcases hQP with rfl | h'; · rw [ball_measure_ge_half_of_zero n hP]; norm_num
    · exact absurd h' hlt

private lemma err_le_half_eps {n : ℕ} (hn : 0 < n) {C_var C_exp δ ε : ℝ} (hC : 0 ≤ C_exp)
    (hδ : 0 < δ) (hε : 0 < ε) (hc : Nat.ceil (2 * (C_var + C_exp / δ) / ε) + 1 ≤ n) :
    C_var / (n : ℝ) + C_exp * Real.exp (-((n : ℝ) * δ)) ≤ ε / 2 := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hexp : Real.exp (-((n : ℝ) * δ)) ≤ ((n : ℝ) * δ)⁻¹ := by
    rw [Real.exp_neg]; exact inv_anti₀ (mul_pos hn' hδ) (by linarith [Real.add_one_le_exp (n * δ)])
  have hk := (add_le_add le_rfl (mul_le_mul_of_nonneg_left hexp hC)).trans_eq
    (by field_simp [hn'.ne', hδ.ne'] :
      C_var / n + C_exp * ((n : ℝ) * δ)⁻¹ = (C_var + C_exp / δ) / n)
  have hceil : (Nat.ceil (2 * (C_var + C_exp / δ) / ε) : ℝ) ≤ n := by
    exact_mod_cast Nat.le_of_succ_le hc
  exact hk.trans ((div_le_iff₀ hn').mpr (by linarith [(div_le_iff₀ hε).mp ((Nat.le_ceil _).trans
    hceil)]))

private lemma mi_le_half_eps {n : ℕ} (hn : 0 < n) {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 < ε)
    (hc : Nat.ceil ((4 * C / (Real.log 2 * ε)) ^ 2) + 1 ≤ n) :
    C * (1 + Real.sqrt n) ≤ (n : ℝ) * Real.log 2 * ε / 2 := by
  have hlog2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h1 : (1 : ℝ) ≤ Real.sqrt n := Real.le_sqrt_of_sq_le (by exact_mod_cast hn)
  have hceil : (Nat.ceil ((4 * C / (Real.log 2 * ε)) ^ 2) : ℝ) ≤ n := by
    exact_mod_cast Nat.le_of_succ_le hc
  have h4 := mul_le_mul_of_nonneg_right ((div_le_iff₀ (mul_pos hlog2 hε)).mp
    (Real.le_sqrt_of_sq_le ((Nat.le_ceil _).trans hceil))) (Real.sqrt_nonneg n)
  rw [mul_right_comm (Real.sqrt n) _ (Real.sqrt n), Real.mul_self_sqrt hn'.le] at h4; nlinarith

private lemma achievable_of_ensemble_bounds {a Pbar₁ Pbar₂ R_s Q₁ Q₂ r_d r₂ : ℝ}
    (ha : 0 ≤ a) (hPbar₁ : 0 ≤ Pbar₁) (hPbar₂ : 0 ≤ Pbar₂) (hRs0 : 0 ≤ R_s) (hQ₁ : 0 ≤ Q₁)
    (hQ₁_lt : Q₁ < Pbar₁) (hQ₂ : 0 ≤ Q₂) (hQ₂_ball : Q₂ = 0 ∨ Q₂ < Pbar₂) (hr_d : 0 ≤ r_d)
    (hr₂ : 0 ≤ r₂) (hθ₀ : 2⁻¹ * Real.log (1 + a * Q₁ + Q₂) < r_d + r₂)
    (hθ₁ : 2⁻¹ * Real.log (1 + a * Q₁ / (1 + Q₂)) < r_d)
    (hθ₂ : 2⁻¹ * Real.log (1 + Q₂ / (1 + a * Q₁)) < r₂) {C_var C_exp δ_err : ℝ}
    (hC_exp : 0 ≤ C_exp) (hδ_err : 0 < δ_err)
    (herr_ens : ∀ (n M_s M_d M₂ : ℕ) [NeZero M_s] [NeZero M_d] [NeZero M₂], 0 < n →
      (2 : ℝ≥0∞)⁻¹ ≤ piG n Q₁ (gBall n Pbar₁) →
      (2 : ℝ≥0∞)⁻¹ ≤ piG n Q₂ (gBall n Pbar₂) →
      (M_s : ℝ) ≤ 2 * Real.exp ((n : ℝ) * (R_s * Real.log 2)) →
      (M_d : ℝ) ≤ 2 * Real.exp ((n : ℝ) * r_d) → (M₂ : ℝ) ≤ 2 * Real.exp ((n : ℝ) * r₂) →
      ∃ (dec : CodeSp n M_s M_d M₂ → (Fin n → ℝ) → Fin M_s) (hdec : ∀ p, Measurable (dec p)),
        Integrable (fun p ↦ avgBlockErrorGaussianWTHI a (gCode p.1 p.2 (dec p) (hdec p)))
          (ensM n M_s M_d M₂ Q₁ Pbar₁ Q₂ Pbar₂) ∧
        ∫ p, avgBlockErrorGaussianWTHI a (gCode p.1 p.2 (dec p) (hdec p))
          ∂(ensM n M_s M_d M₂ Q₁ Pbar₁ Q₂ Pbar₂) ≤
          C_var / (n : ℝ) + C_exp * Real.exp (-((n : ℝ) * δ_err))) :
    IsAchievableGaussianSecrecyRate a Pbar₁ Pbar₂ R_s := by
  let v₂ := 1 + a * Q₁ + Q₂
  let C_mi := max (Real.log 11) (2 * (variance (scF₀ a v₂) (γ₃ Q₁ Q₂) /
    (r_d + r₂ - 2⁻¹ * Real.log v₂) ^ 2 + variance (scF₁ a Q₂ v₂) (γ₃ Q₁ Q₂) /
    (r_d - 2⁻¹ * Real.log (1 + a * Q₁ / (1 + Q₂))) ^ 2 + (if 2⁻¹ * Real.log
    (1 + Q₂ / (1 + a * Q₁)) < r₂ then variance (scF₂ a Q₁ v₂) (γ₃ Q₁ Q₂) / (r₂ - 2⁻¹ * Real.log
    (1 + Q₂ / (1 + a * Q₁))) ^ 2 else 0) + 3 * ((Real.log 11) ^ 2 + (Real.log v₂) ^ 2 / 4 +
    (2 * v₂)⁻¹ ^ 2 * ∫ t : ℝ × ℝ × ℝ, (√a * t.1 + t.2.1 + t.2.2) ^ 4 ∂(γ₃ Q₁ Q₂))))
  have hC_mi : 0 ≤ C_mi := (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 11)).trans (le_max_left _ _)
  rw [isAchievableGaussianSecrecyRate_def]
  refine ⟨hRs0, fun ε hε ↦ ?_⟩; have hlog2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  refine ⟨max (ballThresholdN Q₁ Pbar₁) (max (if Q₂ < Pbar₂ then ballThresholdN Q₂ Pbar₂ else 1)
    (max (Nat.ceil (2 * (C_var + C_exp / δ_err) / ε) + 1)
      (Nat.ceil ((4 * C_mi / (Real.log 2 * ε)) ^ 2) + 1))), fun n hnN₀ ↦ ?_⟩
  simp only [max_le_iff] at hnN₀; obtain ⟨hQ₁_n, hQ₂_n, hErr_n, hMi_n⟩ := hnN₀
  have hn_ge1 : 1 ≤ n := (Nat.le_add_left 1 _).trans hQ₁_n
  have hn_real : (0 : ℝ) < n := Nat.cast_pos.mpr hn_ge1
  have hB₁ := ball_measure_ge_half n hQ₁ hQ₁_lt hQ₁_n
  have hB₂ := ball_ge_half_of_le hQ₂ hPbar₂ hQ₂_ball hQ₂_n
  have := isProb_btG hB₁; have := isProb_btG hB₂
  let r_s := R_s * Real.log 2; let M_s := Nat.ceil (Real.exp ((n : ℝ) * r_s))
  let M_d := Nat.ceil (Real.exp ((n : ℝ) * r_d)); let M₂ := Nat.ceil (Real.exp ((n : ℝ) * r₂))
  obtain ⟨hMs_pos, hMs_exp, _, hMs_ub⟩ := codebookSize_props n (mul_nonneg hRs0 hlog2.le)
  obtain ⟨hMd_pos, _, hMd_log, hMd_ub⟩ := codebookSize_props n hr_d
  obtain ⟨hM2_pos, _, hM2_log, hM2_ub⟩ := codebookSize_props n hr₂
  have : NeZero M_s := ⟨hMs_pos.ne'⟩; have : NeZero M_d := ⟨hMd_pos.ne'⟩
  have : NeZero M₂ := ⟨hM2_pos.ne'⟩
  have hM_rpow : (2 : ℝ) ^ ((n : ℝ) * R_s) ≤ (M_s : ℝ) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
      show Real.log 2 * ((n : ℝ) * R_s) = (n : ℝ) * r_s by dsimp [r_s]; ring]; exact hMs_exp
  have hlog_md2 : (n : ℝ) * (r_d + r₂) ≤ Real.log ((M_d : ℝ) * M₂) := by
    rw [Real.log_mul (Nat.cast_pos.mpr hMd_pos).ne' (Nat.cast_pos.mpr hM2_pos).ne']; linarith
  obtain ⟨dec, hdec, herr_int, herr_bd⟩ := herr_ens n M_s M_d M₂ hn_ge1 hB₁ hB₂ hMs_ub hMd_ub hM2_ub
  obtain ⟨hmi_int, hmi_bd⟩ := eavesdropper_softCovering_expectation_le (M_s := M_s) (M_d := M_d)
    (M₂ := M₂) hn_ge1 ha hQ₁ hQ₂ hB₁ hB₂ ⟨hθ₀, hlog_md2⟩ ⟨hθ₁, hMd_log⟩ (Or.inr ⟨hθ₂, hM2_log⟩)
  let P_ens := ensM n M_s M_d M₂ Q₁ Pbar₁ Q₂ Pbar₂
  let I_ub (p : CodeSp n M_s M_d M₂) := (M_s : ℝ)⁻¹ * (M_d : ℝ)⁻¹ * (M₂ : ℝ)⁻¹ *
    ∑ w, ∑ d, ∑ k, ∫ y₂, Real.log (rhoE a v₂ p.1 p.2 w y₂) ∂(chE a (p.1 (w, d)) (p.2 k))
  let err_p (p : CodeSp n M_s M_d M₂) :=
    avgBlockErrorGaussianWTHI a (gCode p.1 p.2 (dec p) (hdec p))
  have hφ_le : ∫ p, ε⁻¹ * err_p p + ((n : ℝ) * Real.log 2 * ε)⁻¹ * I_ub p ∂P_ens ≤ 1 := by
    rw [integral_add (herr_int.const_mul _) (hmi_int.const_mul _),
      integral_const_mul, integral_const_mul]
    have hw1 : ε⁻¹ * ∫ p, err_p p ∂P_ens ≤ 1 / 2 := (inv_mul_le_iff₀ hε).mpr
      ((herr_bd.trans (err_le_half_eps hn_ge1 hC_exp hδ_err hε hErr_n)).trans_eq (by ring))
    have hw2 : ((n : ℝ) * Real.log 2 * ε)⁻¹ * ∫ p, I_ub p ∂P_ens ≤ 1 / 2 :=
      (inv_mul_le_iff₀ (by positivity : 0 < (n : ℝ) * Real.log 2 * ε)).mpr
        ((hmi_bd.trans (mi_le_half_eps hn_ge1 hC_mi hε hMi_n)).trans_eq (by ring))
    linarith
  obtain ⟨p, hp_ball, hp_le⟩ := exists_notMem_null_le_integral
    ((herr_int.const_mul ε⁻¹).add (hmi_int.const_mul ((n : ℝ) * Real.log 2 * ε)⁻¹))
    (ae_iff.mp (ensM_ae_ball n M_s M_d M₂ hB₁ hB₂))
  simp only [Set.mem_ofPred_eq, not_not] at hp_ball
  let C_p := gCode p.1 p.2 (dec p) (hdec p)
  obtain ⟨hmi_p, hI_nn⟩ := mutualInfo_codeMessageEavesdropper_gCode_le (a := a) (v₂ := v₂)
    (by dsimp [v₂]; linarith [mul_nonneg ha hQ₁]) p.1 p.2 (dec p) (hdec p)
  have hφ_p1 : ε⁻¹ * err_p p + ((n : ℝ) * Real.log 2 * ε)⁻¹ * I_ub p ≤ 1 := hp_le.trans hφ_le
  have herr_le : avgBlockErrorGaussianWTHI a C_p ≤ ε := ((inv_mul_le_iff₀ hε).mp (by
    have := mul_nonneg (by positivity : 0 ≤ ((n : ℝ) * Real.log 2 * ε)⁻¹) hI_nn
    change ε⁻¹ * avgBlockErrorGaussianWTHI a C_p ≤ 1; dsimp [err_p, C_p] at hφ_p1 ⊢; linarith
    )).trans_eq (mul_one _)
  have hI_le : I_ub p ≤ (n : ℝ) * Real.log 2 * ε := ((inv_mul_le_iff₀ (by positivity :
      0 < (n : ℝ) * Real.log 2 * ε)).mp (by
    have := mul_nonneg (by positivity : 0 ≤ ε⁻¹) (avgBlockErrorGaussianWTHI_nonneg a C_p)
    change ((n : ℝ) * Real.log 2 * ε)⁻¹ * I_ub p ≤ 1; dsimp [err_p, C_p] at hφ_p1; linarith
    )).trans_eq (mul_one _)
  have heq_le : R_s - equivocationRateGaussianWTHI a C_p ≤ ε := by
    have hlogM : (n : ℝ) * R_s * Real.log 2 ≤ Real.log (M_s : ℝ) := by
      simpa [Real.log_rpow (by norm_num : (0 : ℝ) < 2)] using
        Real.log_le_log (Real.rpow_pos_of_pos (by norm_num) _) hM_rpow
    have hmi_ub := hmi_p.trans hI_le; rw [equivocationRateGaussianWTHI_def, Real.logb]
    have hdiv : (n : ℝ) * Real.log 2 * (R_s - (Real.log (M_s : ℝ) / Real.log 2 - (mutualInfo
        (codeMessageEavesdropperGaussianMeasure a C_p)).toReal / Real.log 2) / n) =
        (n : ℝ) * R_s * Real.log 2 - Real.log (M_s : ℝ) +
          (mutualInfo (codeMessageEavesdropperGaussianMeasure a C_p)).toReal := by
      field_simp [hn_real.ne', hlog2.ne']; ring
    exact le_of_mul_le_mul_left (hdiv ▸ by linarith) (mul_pos hn_real hlog2)
  exact ⟨M_s, inferInstance, C_p, satisfiesPowerConstraint_gCode hPbar₁ hPbar₂ p.1 p.2
    (fun w d ↦ hp_ball.1 (w, d)) hp_ball.2 (dec p) (hdec p), hM_rpow, herr_le, heq_le⟩

private lemma mul_log2_lt_of_lt_gain_sub {R_s x y : ℝ}
    (h : R_s < gaussianRateGain x - gaussianRateGain y) :
    R_s * Real.log 2 < 2⁻¹ * Real.log (1 + x) - 2⁻¹ * Real.log (1 + y) := by
  have hlog2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  rwa [gaussianRateGain_eq_div_log_two, gaussianRateGain_eq_div_log_two, ← sub_div,
    lt_div_iff₀ hlog2] at h
private lemma sc_rate_margins {a Q₁ Q₂ δ : ℝ} (ha : 0 ≤ a) (hQ₁ : 0 ≤ Q₁) (hQ₂ : 0 ≤ Q₂)
    (hδ : 0 < δ) : let r_d := 2⁻¹ * Real.log (1 + a * Q₁ / (1 + Q₂)) + δ
    let r₂ := 2⁻¹ * Real.log (1 + Q₂) + δ
    0 ≤ r_d ∧ 0 ≤ r₂ ∧ 2⁻¹ * Real.log (1 + a * Q₁ / (1 + Q₂)) + 2⁻¹ * Real.log (1 + Q₂) =
      2⁻¹ * Real.log (1 + a * Q₁ + Q₂) ∧ 2⁻¹ * Real.log (1 + a * Q₁ + Q₂) < r_d + r₂ ∧
      2⁻¹ * Real.log (1 + a * Q₁ / (1 + Q₂)) < r_d ∧
      2⁻¹ * Real.log (1 + Q₂ / (1 + a * Q₁)) < r₂ := by
  intro r_d r₂; have h1 : 0 < 1 + Q₂ := by linarith
  have hchain : 2⁻¹ * Real.log (1 + a * Q₁ / (1 + Q₂)) + 2⁻¹ * Real.log (1 + Q₂) =
      2⁻¹ * Real.log (1 + a * Q₁ + Q₂) := by
    rw [← mul_add, ← Real.log_mul (by positivity) h1.ne']; congr 2; field_simp [h1.ne']; ring
  have hlg := mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity : 0 < 1 + Q₂ /
    (1 + a * Q₁)) (add_le_add le_rfl (div_le_self hQ₂ (by linarith [mul_nonneg ha hQ₁]))))
    (by positivity : (0 : ℝ) ≤ 2⁻¹)
  exact ⟨add_nonneg (mul_nonneg (by positivity) (Real.log_nonneg (by
    linarith [div_nonneg (mul_nonneg ha hQ₁) h1.le]))) hδ.le,
    add_nonneg (mul_nonneg (by positivity) (Real.log_nonneg (by linarith))) hδ.le,
    hchain, by dsimp [r_d, r₂]; linarith, by dsimp [r_d]; linarith, by dsimp [r₂]; linarith⟩
private lemma exp_margin_two (n M_s M_d : ℕ) {r_s r_d δ θ : ℝ} (hθ : θ = r_s + r_d + δ)
    (hMs : (M_s : ℝ) ≤ 2 * Real.exp ((n : ℝ) * r_s))
    (hMd : (M_d : ℝ) ≤ 2 * Real.exp ((n : ℝ) * r_d)) :
    (M_s : ℝ) * (M_d : ℝ) * 2 * Real.exp (-((n : ℝ) * θ)) ≤ 8 * Real.exp (-((n : ℝ) * δ)) := by
  calc _ ≤ (2 * Real.exp ((n : ℝ) * r_s)) * (2 * Real.exp ((n : ℝ) * r_d)) * 2 *
        Real.exp (-((n : ℝ) * θ)) := by gcongr
    _ = 8 * (Real.exp ((n : ℝ) * r_s) * Real.exp ((n : ℝ) * r_d) *
        Real.exp (-((n : ℝ) * θ))) := by ring
    _ = _ := by simp only [← Real.exp_add]; congr 2; rw [hθ]; ring

private lemma achievable_of_tin_params {a Pbar₁ Pbar₂ R_s Q₁ Q₂ : ℝ} (ha : 0 ≤ a)
    (hPbar₁ : 0 ≤ Pbar₁) (hPbar₂ : 0 ≤ Pbar₂) (hRs0 : 0 ≤ R_s) (hQ₁ : 0 ≤ Q₁)
    (hQ₁_lt : Q₁ < Pbar₁) (hQ₂ : 0 ≤ Q₂) (hQ₂_ball : Q₂ = 0 ∨ Q₂ < Pbar₂)
    (h_tin : R_s < gaussianRateGain (Q₁ / (1 + a * Q₂)) - gaussianRateGain (a * Q₁ / (1 + Q₂))) :
    IsAchievableGaussianSecrecyRate a Pbar₁ Pbar₂ R_s := by
  let r_s := R_s * Real.log 2; let L_d := 2⁻¹ * Real.log (1 + a * Q₁ / (1 + Q₂))
  have hr_lt := mul_log2_lt_of_lt_gain_sub h_tin
  let δ := (2⁻¹ * Real.log (1 + Q₁ / (1 + a * Q₂)) - L_d - r_s) / 3
  have hδ : 0 < δ := by dsimp [δ, L_d, r_s]; linarith
  obtain ⟨hr_d, hr₂, _, hθ₀, hθ₁, hθ₂⟩ := sc_rate_margins ha hQ₁ hQ₂ hδ
  let r_d := L_d + δ; let r₂ := 2⁻¹ * Real.log (1 + Q₂) + δ; let θ := r_s + r_d + δ
  have hθ_lt : θ < 2⁻¹ * Real.log (1 + Q₁ / (1 + a * Q₂)) := by
    dsimp [θ, r_d, L_d, r_s, δ]; linarith
  let f : ℝ × ℝ × ℝ → ℝ :=
    fun t ↦ Real.log (gRat1 t.1 (1 + a * Q₂) 0 (1 + Q₁ + a * Q₂) (t.1 + √a * t.2.1 + t.2.2))
  let C_var := 4 * variance f (γ₃ Q₁ Q₂) / (2⁻¹ * Real.log (1 + Q₁ / (1 + a * Q₂)) - θ) ^ 2
  refine achievable_of_ensemble_bounds (C_var := C_var) ha hPbar₁ hPbar₂ hRs0 hQ₁ hQ₁_lt hQ₂
    hQ₂_ball hr_d hr₂ hθ₀ hθ₁ hθ₂ (by norm_num : (0 : ℝ) ≤ 8) hδ
    fun n M_s M_d M₂ _ _ _ hn hB₁ hB₂ hMs_ub hMd_ub _ ↦ ?_
  obtain ⟨dec, hdec, hint, hbd⟩ := avgBlockError_tin_expectation_le (M_s := M_s) (M_d := M_d)
    (M₂ := M₂) hn ha hQ₁ hQ₂ hB₁ hB₂ θ hθ_lt
  exact ⟨dec, hdec, hint, hbd.trans (add_le_add (le_of_eq (by
    dsimp [C_var, f]; rw [div_mul_eq_div_div, div_right_comm]))
    (exp_margin_two n M_s M_d rfl hMs_ub hMd_ub))⟩

private lemma achievable_of_mac_params {a Pbar₁ Pbar₂ R_s Q₁ Q₂ : ℝ} (ha : 0 ≤ a)
    (hPbar₁ : 0 ≤ Pbar₁) (hPbar₂ : 0 ≤ Pbar₂) (hRs0 : 0 ≤ R_s) (hQ₁ : 0 ≤ Q₁)
    (hQ₁_lt : Q₁ < Pbar₁) (hQ₂ : 0 ≤ Q₂) (hQ₂_ball : Q₂ = 0 ∨ Q₂ < Pbar₂)
    (h_mac1 : R_s < gaussianRateGain Q₁ - gaussianRateGain (a * Q₁ / (1 + Q₂)))
    (h_mac2 : R_s < gaussianRateGain (Q₁ + a * Q₂) - gaussianRateGain (a * Q₁ + Q₂)) :
    IsAchievableGaussianSecrecyRate a Pbar₁ Pbar₂ R_s := by
  let r_s := R_s * Real.log 2; let L_d := 2⁻¹ * Real.log (1 + a * Q₁ / (1 + Q₂))
  have h1 := mul_log2_lt_of_lt_gain_sub h_mac1; have h2 := mul_log2_lt_of_lt_gain_sub h_mac2
  rw [← add_assoc (1 : ℝ) Q₁, ← add_assoc (1 : ℝ) (a * Q₁)] at h2
  let δ := min (2⁻¹ * Real.log (1 + Q₁) - L_d - r_s)
    (2⁻¹ * Real.log (1 + Q₁ + a * Q₂) - 2⁻¹ * Real.log (1 + a * Q₁ + Q₂) - r_s) / 4
  have hδ : 0 < δ :=
    div_pos (lt_min (by dsimp [L_d, r_s]; linarith) (by dsimp [r_s]; linarith)) (by norm_num)
  obtain ⟨hr_d, hr₂, hchain, hθ₀, hθ₁_m, hθ₂⟩ := sc_rate_margins ha hQ₁ hQ₂ hδ
  let r_d := L_d + δ; let r₂ := 2⁻¹ * Real.log (1 + Q₂) + δ
  let θ₁ := r_s + r_d + δ; let θ₁₂ := r_s + r_d + r₂ + δ
  have hθ₁ : θ₁ < 2⁻¹ * Real.log (1 + Q₁) := by
    have := le_of_eq_of_le (by ring : 4 * δ = _) (min_le_left _ _); dsimp [θ₁, r_d] at *; linarith
  have hθ₁₂ : θ₁₂ < 2⁻¹ * Real.log (1 + Q₁ + a * Q₂) := by
    have := le_of_eq_of_le (by ring : 4 * δ = _) (min_le_right _ _)
    dsimp [θ₁₂, r_d, r₂, L_d] at *; linarith
  let f₁ : ℝ × ℝ × ℝ → ℝ :=
    fun t ↦ Real.log (gRat1 (t.1 + √a * t.2.1) 1 (√a * t.2.1) (1 + Q₁) (t.1 + √a * t.2.1 + t.2.2))
  let f₁₂ : ℝ × ℝ × ℝ → ℝ :=
    fun t ↦ Real.log (gRat1 (t.1 + √a * t.2.1) 1 0 (1 + Q₁ + a * Q₂) (t.1 + √a * t.2.1 + t.2.2))
  let C_var := 4 * variance f₁ (γ₃ Q₁ Q₂) / (2⁻¹ * Real.log (1 + Q₁) - θ₁) ^ 2 +
    4 * variance f₁₂ (γ₃ Q₁ Q₂) / (2⁻¹ * Real.log (1 + Q₁ + a * Q₂) - θ₁₂) ^ 2
  refine achievable_of_ensemble_bounds (C_var := C_var) ha hPbar₁ hPbar₂ hRs0 hQ₁ hQ₁_lt hQ₂
    hQ₂_ball hr_d hr₂ hθ₀ hθ₁_m hθ₂ (by norm_num : (0 : ℝ) ≤ 40) hδ
    fun n M_s M_d M₂ _ _ _ hn hB₁ hB₂ hMs_ub hMd_ub hM2_ub ↦ ?_
  obtain ⟨dec, hdec, hint, hbd⟩ := avgBlockError_mac_expectation_le (M_s := M_s) (M_d := M_d)
    (M₂ := M₂) hn ha hQ₁ hQ₂ hB₁ hB₂ θ₁ θ₁₂ hθ₁ hθ₁₂
  have he1 := exp_margin_two n M_s M_d (θ := θ₁) rfl hMs_ub hMd_ub
  have he2 : (M_s : ℝ) * (M_d : ℝ) * (M₂ : ℝ) * 4 * Real.exp (-((n : ℝ) * θ₁₂)) ≤
      32 * Real.exp (-((n : ℝ) * δ)) := by
    calc _ ≤ (2 * Real.exp ((n : ℝ) * r_s)) * (2 * Real.exp ((n : ℝ) * r_d)) *
          (2 * Real.exp ((n : ℝ) * r₂)) * 4 * Real.exp (-((n : ℝ) * θ₁₂)) := by gcongr
      _ = 32 * (Real.exp ((n : ℝ) * r_s) * Real.exp ((n : ℝ) * r_d) *
          Real.exp ((n : ℝ) * r₂) * Real.exp (-((n : ℝ) * θ₁₂))) := by ring
      _ = _ := by simp only [← Real.exp_add]; congr 2; dsimp [θ₁₂]; ring
  have hdiv : 4 * variance f₁ (γ₃ Q₁ Q₂) / ((n : ℝ) * (2⁻¹ * Real.log (1 + Q₁) - θ₁) ^ 2) +
      4 * variance f₁₂ (γ₃ Q₁ Q₂) /
        ((n : ℝ) * (2⁻¹ * Real.log (1 + Q₁ + a * Q₂) - θ₁₂) ^ 2) = C_var / n := by
    dsimp [C_var]; simp_rw [div_mul_eq_div_div, div_right_comm _ (n : ℝ), add_div]
  refine ⟨dec, hdec, hint, hbd.trans ?_⟩; dsimp [f₁, f₁₂] at hdiv
  calc _ ≤ C_var / n + 8 * Real.exp (-((n : ℝ) * δ)) + 32 * Real.exp (-((n : ℝ) * δ)) := by
        gcongr; exact hdiv.le
    _ = _ := by ring

private lemma exists_scale_diff {x₁ y₁ x₂ y₂ R_s B : ℝ} (hx₁ : 0 ≤ x₁) (hy₁ : 0 ≤ y₁)
    (hx₂ : 0 ≤ x₂) (hy₂ : 0 ≤ y₂) (hB : 0 < B)
    (hlt : R_s < gaussianRateGain (x₁ / (1 + y₁)) - gaussianRateGain (x₂ / (1 + y₂))) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ 1 - B ≤ t ∧
      R_s < gaussianRateGain (t * x₁ / (1 + t * y₁)) -
        gaussianRateGain (t * x₂ / (1 + t * y₂)) := by
  have cGain {x y : ℝ} (hy : 0 ≤ y) (hx : 0 ≤ x) :
      ContinuousAt (fun t : ℝ ↦ gaussianRateGain (t * x / (1 + t * y))) 1 := by
    simp_rw [gaussianRateGain_eq_div_log_two]
    exact (((continuousAt_const.add ((by fun_prop : Continuous fun t : ℝ ↦ t * x).continuousAt.div
      (by fun_prop : Continuous fun t : ℝ ↦ 1 + t * y).continuousAt (by linarith))).log
      (by simpa using (add_pos_of_pos_of_nonneg one_pos
        (div_nonneg hx (by linarith))).ne')).const_mul _).div_const _
  let f t := gaussianRateGain (t * x₁ / (1 + t * y₁)) - gaussianRateGain (t * x₂ / (1 + t * y₂))
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp ((cGain hy₁ hx₁).sub (cGain hy₂ hx₂))
    (f 1 - R_s) (sub_pos.mpr (by simpa [f] using hlt))
  let δ' := min (1 / 2 : ℝ) (min (δ / 2) B); have hδ' : 0 < δ' := by positivity
  refine ⟨1 - δ', by linarith [min_le_left (1 / 2 : ℝ) (min (δ / 2) B)], by linarith,
    by linarith [min_le_right (δ / 2) B, min_le_right (1 / 2 : ℝ) (min (δ / 2) B)], ?_⟩
  have hdist : |1 - δ' - 1| < δ := by
    rw [show 1 - δ' - 1 = -δ' by ring, abs_neg, abs_of_pos hδ']
    exact (min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ))
  dsimp only [Pi.sub_apply, f] at hball; linarith [(abs_lt.mp (hball hdist)).1]

private lemma strong_branch_cmp {a P₁ P₂ : ℝ} (ha : 0 ≤ a) (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) :
    (1 + P₁ ≤ a → gaussianRateGain P₁ - gaussianRateGain (a * P₁ / (1 + P₂)) ≤
      gaussianRateGain (P₁ + a * P₂) - gaussianRateGain (a * P₁ + P₂)) ∧
    (a ≤ 1 + P₁ → gaussianRateGain (P₁ + a * P₂) - gaussianRateGain (a * P₁ + P₂) ≤
      gaussianRateGain P₁ - gaussianRateGain (a * P₁ / (1 + P₂))) := by
  have diff_le {x y z w : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hw : 0 ≤ w)
      (h : (1 + x) * (1 + w) ≤ (1 + z) * (1 + y)) :
      gaussianRateGain x - gaussianRateGain y ≤ gaussianRateGain z - gaussianRateGain w := by
    rw [gaussianRateGain_sub_eq (by linarith) (by linarith),
      gaussianRateGain_sub_eq (by linarith) (by linarith)]
    exact mul_le_mul_of_nonneg_left ((Real.logb_le_logb (by norm_num)
      (div_pos (by linarith) (by linarith)) (div_pos (by linarith) (by linarith))).mpr
      ((div_le_div_iff₀ (by linarith) (by linarith)).mpr h)) (by norm_num)
  have hden : 0 < 1 + P₂ := by linarith
  have hpoly : (1 + P₁) * (1 + (a * P₁ + P₂)) * (1 + P₂) -
      (1 + (P₁ + a * P₂)) * (1 + P₂ + a * P₁) = (1 + a * P₁ + P₂) * P₂ * (1 + P₁ - a) := by ring
  have hdiv : 1 + a * P₁ / (1 + P₂) = (1 + P₂ + a * P₁) / (1 + P₂) := by field_simp [hden.ne']
  refine ⟨fun h1a ↦ diff_le hP₁ (by positivity) (by positivity) (by positivity) ?_,
    fun h1a ↦ diff_le (by positivity) (by positivity) hP₁ (by positivity) ?_⟩
  · have := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ (1 + a * P₁ + P₂) * P₂)
      (by linarith : 1 + P₁ - a ≤ 0)
    rw [hdiv, mul_div_assoc']; exact (le_div_iff₀ hden).mpr (by linarith only [hpoly, this])
  · have := mul_nonneg (by positivity : 0 ≤ (1 + a * P₁ + P₂) * P₂) (by linarith : 0 ≤ 1 + P₁ - a)
    rw [hdiv, mul_div_assoc']; exact (div_le_iff₀ hden).mpr (by linarith only [hpoly, this])

/-- **Theorem 2 (`IASC_v10.tex:508-539`)**: every secrecy rate
`0 ≤ R_s < gaussianSecrecyRate P₁ P₂ a` is operationally achievable under average block power
constraints `(Pbar₁, Pbar₂)` with `0 ≤ P₁ ≤ Pbar₁`, `0 ≤ P₂ ≤ Pbar₂`, and `0 ≤ a`. -/
theorem isAchievableGaussianSecrecyRate_of_lt_gaussianSecrecyRate
    {a P₁ Pbar₁ P₂ Pbar₂ R_s : ℝ} (ha : 0 ≤ a) (hP₁ : 0 ≤ P₁) (hP₁_le : P₁ ≤ Pbar₁)
    (hP₂ : 0 ≤ P₂) (hP₂_le : P₂ ≤ Pbar₂) (hRs0 : 0 ≤ R_s)
    (hRs : R_s < gaussianSecrecyRate P₁ P₂ a) :
    IsAchievableGaussianSecrecyRate a Pbar₁ Pbar₂ R_s := by
  have hPbar₁ := hP₁.trans hP₁_le; have hPbar₂ := hP₂.trans hP₂_le
  have hP₁_pos : 0 < P₁ := lt_of_le_of_ne hP₁ fun h0 ↦ by
    subst h0; have : gaussianSecrecyRate 0 P₂ a = 0 := by
      rw [gaussianSecrecyRate_def]
      split_ifs <;> first | (simp; done) | simp [show a = 1 by linarith]
    linarith
  have hsc1 {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) : 0 ≤ t * P₁ ∧ t * P₁ < Pbar₁ :=
    ⟨mul_nonneg ht0.le hP₁, lt_of_lt_of_le (mul_lt_of_lt_one_left hP₁_pos ht1) hP₁_le⟩
  rcases (gaussianSecrecyRate_pos_iff hP₁_pos hP₂ ha).mp (hRs0.trans_lt hRs) with
    ha_lt | ⟨ha_gt, _, h12⟩
  · by_cases h21 : P₂ < P₁
    · have hr : gaussianSecrecyRate P₁ P₂ a =
          gaussianRateGain (P₁ / (1 + a * P₂)) - gaussianRateGain (a * P₁ / (1 + P₂)) := by
        rw [gaussianSecrecyRate_def]; split_ifs <;> first | rfl | (exfalso; linarith)
      obtain ⟨t, ht0, ht1, _, hft⟩ := exists_scale_diff hP₁ (mul_nonneg ha hP₂)
        (mul_nonneg ha hP₁) hP₂ one_pos (hr ▸ hRs)
      exact achievable_of_tin_params ha hPbar₁ hPbar₂ hRs0 (hsc1 ht0 ht1).1 (hsc1 ht0 ht1).2
        (mul_nonneg ht0.le hP₂) (hP₂.eq_or_lt.elim (fun h ↦ Or.inl (by simp [← h])) fun h ↦
          Or.inr (lt_of_lt_of_le (mul_lt_of_lt_one_left h ht1) hP₂_le))
        (by simpa [mul_left_comm] using hft)
    · have hr : gaussianSecrecyRate P₁ P₂ a =
          gaussianRateGain (P₁ / (1 + 0)) - gaussianRateGain (a * P₁ / (1 + 0)) := by
        rw [gaussianSecrecyRate_def]; split_ifs <;> first | (simp; done) | (exfalso; linarith)
      obtain ⟨t, ht0, ht1, _, hft⟩ :=
        exists_scale_diff hP₁ le_rfl (mul_nonneg ha hP₁) le_rfl one_pos (hr ▸ hRs)
      exact achievable_of_tin_params ha hPbar₁ hPbar₂ hRs0 (hsc1 ht0 ht1).1 (hsc1 ht0 ht1).2
        le_rfl (Or.inl rfl) (by simpa [mul_left_comm] using hft)
  · have hP₂_pos := hP₁_pos.trans h12
    have hsc2 {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) : 0 ≤ t * P₂ ∧ t * P₂ < Pbar₂ :=
      ⟨mul_nonneg ht0.le hP₂, lt_of_lt_of_le (mul_lt_of_lt_one_left hP₂_pos ht1) hP₂_le⟩
    by_cases h1a : 1 + P₁ ≤ a
    · have hr : gaussianSecrecyRate P₁ P₂ a =
          gaussianRateGain (P₁ / (1 + 0)) - gaussianRateGain (a * P₁ / (1 + P₂)) := by
        rcases h1a.lt_or_eq with hlt | heq
        · rw [gaussianSecrecyRate_def]; split_ifs <;> first | (simp; done) | (exfalso; linarith)
        · have heq' := le_antisymm ((strong_branch_cmp ha hP₁ hP₂).1 h1a)
            ((strong_branch_cmp ha hP₁ hP₂).2 heq.symm.le)
          rw [gaussianSecrecyRate_def]
          split_ifs <;> first | (simp [heq']; done) | (exfalso; linarith)
      obtain ⟨t, ht0, ht1, _, hft⟩ :=
        exists_scale_diff hP₁ le_rfl (mul_nonneg ha hP₁) hP₂ one_pos (hr ▸ hRs)
      have hft' : R_s < gaussianRateGain (t * P₁) -
          gaussianRateGain (a * (t * P₁) / (1 + t * P₂)) := by simpa [mul_left_comm] using hft
      exact achievable_of_mac_params ha hPbar₁ hPbar₂ hRs0 (hsc1 ht0 ht1).1 (hsc1 ht0 ht1).2
        (hsc2 ht0 ht1).1 (Or.inr (hsc2 ht0 ht1).2) hft' (lt_of_lt_of_le hft'
          ((strong_branch_cmp ha (hsc1 ht0 ht1).1 (hsc2 ht0 ht1).1).1
            ((by linarith [mul_lt_of_lt_one_left hP₁_pos ht1] : 1 + t * P₁ ≤ 1 + P₁).trans h1a)))
    · have hr : gaussianSecrecyRate P₁ P₂ a =
          gaussianRateGain ((P₁ + a * P₂) / (1 + 0)) -
            gaussianRateGain ((a * P₁ + P₂) / (1 + 0)) := by
        rw [gaussianSecrecyRate_def]; split_ifs <;> first | (simp; done) | (exfalso; linarith)
      obtain ⟨t, ht0, ht1, htb, hft⟩ := exists_scale_diff (by positivity) le_rfl (by positivity)
        le_rfl (div_pos (by linarith [not_le.mp h1a] : 0 < 1 + P₁ - a) hP₁_pos) (hr ▸ hRs)
      have hQ₁_ge : a ≤ 1 + t * P₁ := by
        have h4 := mul_le_mul_of_nonneg_right htb hP₁_pos.le
        rw [sub_mul, one_mul, div_mul_cancel₀ _ hP₁_pos.ne'] at h4; linarith
      have hft' : R_s < gaussianRateGain (t * P₁ + a * (t * P₂)) -
          gaussianRateGain (a * (t * P₁) + t * P₂) := by simpa [mul_add, mul_left_comm] using hft
      exact achievable_of_mac_params ha hPbar₁ hPbar₂ hRs0 (hsc1 ht0 ht1).1 (hsc1 ht0 ht1).2
        (hsc2 ht0 ht1).1 (Or.inr (hsc2 ht0 ht1).2) (lt_of_lt_of_le hft'
          ((strong_branch_cmp ha (hsc1 ht0 ht1).1 (hsc2 ht0 ht1).1).2 hQ₁_ge)) hft'

/-- **Theorem 2 lower bound**: `gaussianSecrecyRate P₁ P₂ a` is at most the operational
Gaussian WT-HI secrecy capacity under average block power constraints `(Pbar₁, Pbar₂)`. -/
theorem gaussianSecrecyRate_le_operationalGaussianCapacity
    {a P₁ Pbar₁ P₂ Pbar₂ : ℝ} (ha : 0 ≤ a) (hP₁ : 0 ≤ P₁) (hP₁_le : P₁ ≤ Pbar₁)
    (hP₂ : 0 ≤ P₂) (hP₂_le : P₂ ≤ Pbar₂) :
    gaussianSecrecyRate P₁ P₂ a ≤
      sSup {R : ℝ | IsAchievableGaussianSecrecyRate a Pbar₁ Pbar₂ R} := by
  have hPbar₁ := hP₁.trans hP₁_le; have hPbar₂ := hP₂.trans hP₂_le
  have hbdd := bddAbove_isAchievableGaussianSecrecyRate ha hPbar₁ hPbar₂
  have h0_le : 0 ≤ sSup {R : ℝ | IsAchievableGaussianSecrecyRate a Pbar₁ Pbar₂ R} :=
    le_csSup hbdd (isAchievableGaussianSecrecyRate_zero hPbar₁ hPbar₂)
  by_contra! hlt
  have hle_sup := le_csSup hbdd (isAchievableGaussianSecrecyRate_of_lt_gaussianSecrecyRate
    (R_s := (sSup {R : ℝ | IsAchievableGaussianSecrecyRate a Pbar₁ Pbar₂ R} +
      gaussianSecrecyRate P₁ P₂ a) / 2) ha hP₁ hP₁_le hP₂ hP₂_le (by linarith) (by linarith))
  linarith

end GaussianAchievabilityTheorem

end Papers.arxiv_0804_1382

end
