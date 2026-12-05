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

public import Papers.arxiv_0804_1382.Defs

import Papers.arxiv_0804_1382.Achievability
import PaperLib.InformationTheory.ChannelCapacity.CodingTheorem
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Base
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Exact-Capacity BSC(1/4) Dispersion Obstruction

Concrete WT-HI channel `bscQuarterWTHI` whose receiver channel is `BSC(1/4)` and whose
eavesdropper output is deterministic (`PMF.pure true`), proving under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) that:
- `singleLetterSecrecyRate bscQuarterWTHI = 1 - Real.qaryEntropyBase 2 (1 / 4)`,
- `not_isAchievableSecrecyRate_bsc_quarter_capacity`: the capacity rate itself is not strictly
  achievable under `IsAchievableSecrecyRate` (`M ≥ 2^{n R_s}` and `P_e → 0`), explaining why
  Theorem 1 requires strict rate backoff `R_s < singleLetterSecrecyRate W`.

## Source correspondence
In `IASC_v10.tex` (`arXiv:0804.1382v1`):
- Section II–III (Eq. (2), Theorem 1, lines 233–319): `bscQuarterWTHI`,
  `singleLetterSecrecyRate_bscQuarterWTHI`, `not_isAchievableSecrecyRate_bsc_quarter_capacity`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open InformationTheory ProbabilityTheory Set

namespace Papers.arxiv_0804_1382

/-! ### BSC(1/4) wiretap-helper channel and single-letter capacity -/

section BSCQuarterDispersion

/-- Discrete WT-HI whose intended receiver observes `BSC(1/4)` on `X₁` and whose eavesdropper
receives the constant symbol `true` independent of `(X₁, X₂)`. -/
@[expose] def bscQuarterWTHI : DiscreteWTHI Bool Bool Bool Bool :=
  fun x₁ _ ↦ (binarySymmetricChannel (1 / 4) (by norm_num) (by norm_num) x₁).map
    fun y₁ ↦ (y₁, true)

/-- Pointwise unfolding of `bscQuarterWTHI`. -/
lemma bscQuarterWTHI_apply (x₁ x₂ : Bool) :
    bscQuarterWTHI x₁ x₂ =
      (binarySymmetricChannel (1 / 4) (by norm_num) (by norm_num) x₁).map
        fun y₁ ↦ (y₁, true) := rfl

private lemma receiverChannel_bscQuarterWTHI (x₁ x₂ : Bool) :
    receiverChannel bscQuarterWTHI x₁ x₂ =
      binarySymmetricChannel (1 / 4) (by norm_num) (by norm_num) x₁ := by
  rw [receiverChannel_def, bscQuarterWTHI_apply, PMF.map_comp]
  exact PMF.map_id _

private lemma eavesdropperChannel_bscQuarterWTHI (x₁ x₂ : Bool) :
    eavesdropperChannel bscQuarterWTHI x₁ x₂ = PMF.pure true := by
  rw [eavesdropperChannel_def, bscQuarterWTHI_apply, PMF.map_comp]
  exact PMF.map_const _ true

private lemma channelMutualInfo_pure_const (q : PMF Bool) :
    channelMutualInfo q (fun _ : Bool ↦ PMF.pure true) = 0 := by
  have hout : channelOutputPMF q (fun _ : Bool ↦ PMF.pure true) = PMF.pure true := by
    rw [channelOutputPMF_def, PMF.bind_const]
  rw [channelMutualInfo_def, hout, pmfShannonEntropyReal_pure,
    Finset.sum_eq_zero fun _ _ ↦ by simp, sub_zero, zero_div]

private lemma bsc_quarter_productSecrecyRate (p₁ p₂ : PMF Bool) :
    productSecrecyRate bscQuarterWTHI p₁ p₂ =
      channelMutualInfo p₁ (binarySymmetricChannel (1 / 4) (by norm_num) (by norm_num)) := by
  have hcond1 : condMutualInfo₁Receiver bscQuarterWTHI p₁ p₂ =
      channelMutualInfo p₁ (binarySymmetricChannel (1 / 4) (by norm_num) (by norm_num)) := by
    rw [condMutualInfo₁Receiver_def]
    simp_rw [receiverChannel_bscQuarterWTHI, ← Finset.sum_mul, p₂.sum_toReal_eq_one, one_mul]
  have hmarg1 : marginalMutualInfoReceiver bscQuarterWTHI p₁ p₂ =
      channelMutualInfo p₁ (binarySymmetricChannel (1 / 4) (by norm_num) (by norm_num)) := by
    rw [marginalMutualInfoReceiver_def]
    simp_rw [receiverChannel_bscQuarterWTHI, PMF.bind_const]
  have hcond2 : condMutualInfo₂Receiver bscQuarterWTHI p₁ p₂ = 0 := by
    rw [condMutualInfo₂Receiver_def]
    refine Finset.sum_eq_zero fun x₁ _ ↦ mul_eq_zero_of_right _ ?_
    have hout : channelOutputPMF p₂ (fun x₂ ↦ receiverChannel bscQuarterWTHI x₁ x₂) =
        binarySymmetricChannel (1 / 4) (by norm_num) (by norm_num) x₁ := by
      simp_rw [channelOutputPMF_def, receiverChannel_bscQuarterWTHI, PMF.bind_const]
    rw [channelMutualInfo_def, hout]
    simp_rw [receiverChannel_bscQuarterWTHI, ← Finset.sum_mul, p₂.sum_toReal_eq_one, one_mul,
      sub_self, zero_div]
  have hjoint : jointMutualInfoReceiver bscQuarterWTHI p₁ p₂ =
      channelMutualInfo p₁ (binarySymmetricChannel (1 / 4) (by norm_num) (by norm_num)) := by
    rw [jointMutualInfoReceiver_eq_marginal_add_cond₂, hmarg1, hcond2, add_zero]
  have he1 : condMutualInfo₁Eavesdropper bscQuarterWTHI p₁ p₂ = 0 := by
    rw [condMutualInfo₁Eavesdropper_def]
    simp_rw [eavesdropperChannel_bscQuarterWTHI, channelMutualInfo_pure_const, mul_zero,
      Finset.sum_const_zero]
  have hem : marginalMutualInfoEavesdropper bscQuarterWTHI p₁ p₂ = 0 := by
    rw [marginalMutualInfoEavesdropper_def]
    simp_rw [eavesdropperChannel_bscQuarterWTHI, PMF.bind_const, channelMutualInfo_pure_const]
  rw [productSecrecyRate_def, regionSecrecyRate_def, hcond1, hcond2, hjoint, hmarg1, he1, hem]
  refine le_antisymm ?_ ?_
  · refine Real.sSup_le ?_ (channelMutualInfo_nonneg p₁ _)
    rintro rs ⟨r1, r2, r1d, _, hr1d, hrs, hr1_mem, _⟩
    rcases hr1_mem with hmac | hsing
    · rw [mem_closedMacRegion_iff] at hmac; linarith
    · rw [mem_closedSingleRegion_iff] at hsing; linarith
  · let bsc := binarySymmetricChannel (1 / 4) (by norm_num) (by norm_num)
    refine le_csSup ⟨channelMutualInfo p₁ bsc, ?_⟩
      ⟨channelMutualInfo p₁ bsc, 0, 0, channelMutualInfo_nonneg p₁ _, le_rfl, add_zero _, ?_, ?_⟩
    · rintro rs ⟨r1, r2, r1d, _, hr1d, hrs, hr1_mem, _⟩
      rcases hr1_mem with hmac | hsing
      · rw [mem_closedMacRegion_iff] at hmac; linarith
      · rw [mem_closedSingleRegion_iff] at hsing; linarith
    · exact Or.inl (mem_closedMacRegion_iff.mpr
        ⟨channelMutualInfo_nonneg p₁ _, le_rfl, le_rfl, le_rfl, by linarith⟩)
    · rintro (hmac | hsing)
      · rw [mem_openMacRegion_iff] at hmac; linarith
      · rw [mem_openSingleRegion_iff] at hsing; linarith

/-- Exact single-letter secrecy rate of `bscQuarterWTHI`: `1 - H₂(1/4)`. -/
theorem singleLetterSecrecyRate_bscQuarterWTHI :
    singleLetterSecrecyRate bscQuarterWTHI = 1 - Real.qaryEntropyBase 2 (1 / 4) := by
  have h0_le : 0 ≤ 1 - Real.qaryEntropyBase 2 (1 / 4) := by
    rw [← channelMutualInfo_uniformFintype_binarySymmetricChannel (1 / 4) (by norm_num)
      (by norm_num)]
    exact channelMutualInfo_nonneg _ _
  rw [singleLetterSecrecyRate_def]
  simp_rw [bsc_quarter_productSecrecyRate]
  refine le_antisymm (Real.sSup_le (by rintro _ ⟨⟨p₁, _⟩, rfl⟩; exact
      channelMutualInfo_binarySymmetricChannel_le (1 / 4) (by norm_num) (by norm_num) p₁) h0_le) ?_
  refine le_csSup ⟨1 - Real.qaryEntropyBase 2 (1 / 4), by
      rintro _ ⟨⟨p₁, _⟩, rfl⟩
      exact channelMutualInfo_binarySymmetricChannel_le (1 / 4) (by norm_num) (by norm_num) p₁⟩ ?_
  refine ⟨(PMF.uniformFintype Bool, PMF.uniformFintype Bool), ?_⟩
  exact channelMutualInfo_uniformFintype_binarySymmetricChannel (1 / 4) (by norm_num) (by norm_num)

private def stepDev (b : Bool) : ℝ := if b then 3 / 4 else -(1 / 4)

private def sumDev (n : ℕ) (e : Fin n → Bool) : ℝ := ∑ i : Fin n, stepDev (e i)

private def finConsBool (n : ℕ) : Bool × (Fin n → Bool) ≃ (Fin (n + 1) → Bool) where
  toFun p := Fin.cons p.1 p.2
  invFun f := (f 0, Fin.tail f)
  left_inv p := Prod.ext (by simp) (funext fun i ↦ by simp)
  right_inv f := Fin.cons_self_tail f

private lemma bsc_err_moments (n : ℕ) :
    let errPMF : PMF Bool := binarySymmetricChannel (1 / 4) (by norm_num) (by norm_num) false
    let pₙ := PMF.pi fun _ : Fin n ↦ errPMF
    (∑ e : Fin n → Bool, (pₙ e).toReal * sumDev n e = 0) ∧
    (∑ e : Fin n → Bool, (pₙ e).toReal * (sumDev n e) ^ 2 = (3 / 16 : ℝ) * n) ∧
    (∑ e : Fin n → Bool, (pₙ e).toReal * (sumDev n e) ^ 4 ≤ 3 * ((3 / 16 : ℝ) * n) ^ 2) := by
  intro errPMF
  have herr_t : (errPMF true).toReal = 1 / 4 := by simp [errPMF]
  have herr_f : (errPMF false).toReal = 3 / 4 := by simp [errPMF]; norm_num
  have hb0 : (∑ b : Bool, (errPMF b).toReal) = 1 := by
    rw [Fintype.sum_bool, herr_t, herr_f]; norm_num
  have hb1 : (∑ b : Bool, (errPMF b).toReal * stepDev b) = 0 := by
    rw [Fintype.sum_bool, herr_t, herr_f]; simp [stepDev]; norm_num
  have hb2 : (∑ b : Bool, (errPMF b).toReal * (stepDev b) ^ 2) = 3 / 16 := by
    rw [Fintype.sum_bool, herr_t, herr_f]; simp [stepDev]; norm_num
  have hb4 : (∑ b : Bool, (errPMF b).toReal * (stepDev b) ^ 4) = 21 / 256 := by
    rw [Fintype.sum_bool, herr_t, herr_f]; simp [stepDev]; norm_num
  induction n with
  | zero =>
    have h0 : ∀ e : Fin 0 → Bool, sumDev 0 e = 0 := fun e ↦ by simp [sumDev]
    simp [h0]
  | succ n ih =>
    obtain ⟨ih1, ih2, ih4⟩ := ih
    let pₙ := PMF.pi fun _ : Fin n ↦ errPMF
    let pₙ₁ := PMF.pi fun _ : Fin (n + 1) ↦ errPMF
    change (∑ e, (pₙ e).toReal * sumDev n e = 0) at ih1
    change (∑ e, (pₙ e).toReal * (sumDev n e) ^ 2 = (3 / 16 : ℝ) * n) at ih2
    change (∑ e, (pₙ e).toReal * (sumDev n e) ^ 4 ≤ 3 * ((3 / 16 : ℝ) * n) ^ 2) at ih4
    have hsum1 : (∑ t : Fin n → Bool, (pₙ t).toReal) = 1 := pₙ.sum_toReal_eq_one
    have hsplit (F : ℝ → ℝ) :
        (∑ e : Fin (n + 1) → Bool, (pₙ₁ e).toReal * F (sumDev (n + 1) e)) =
          ∑ b : Bool, (errPMF b).toReal *
            ∑ t : Fin n → Bool, (pₙ t).toReal * F (stepDev b + sumDev n t) := by
      rw [← (finConsBool n).sum_comp, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ ↦ ?_
      have hp : (pₙ₁ (finConsBool n (b, t))).toReal = (errPMF b).toReal * (pₙ t).toReal := by
        dsimp only [pₙ₁, pₙ, finConsBool]
        rw [PMF.pi_apply, PMF.pi_apply, ENNReal.toReal_prod, ENNReal.toReal_prod,
          Fin.prod_univ_succ]; simp
      have hs : sumDev (n + 1) (finConsBool n (b, t)) = stepDev b + sumDev n t := by
        dsimp only [sumDev, finConsBool]; rw [Fin.sum_univ_succ]; simp
      rw [hp, hs, mul_assoc]
    have hm1 : (∑ e, (pₙ₁ e).toReal * sumDev (n + 1) e) = 0 := by
      rw [hsplit (fun x ↦ x)]
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
        hsum1, one_mul, ih1, add_zero, hb1]
    have hm2 : (∑ e, (pₙ₁ e).toReal * (sumDev (n + 1) e) ^ 2) = (3 / 16 : ℝ) * (n + 1) := by
      rw [hsplit (· ^ 2)]
      have hrow (b : Bool) : (∑ t : Fin n → Bool, (pₙ t).toReal * (stepDev b + sumDev n t) ^ 2) =
          (stepDev b) ^ 2 + (3 / 16 : ℝ) * n := by
        simp_rw [show ∀ t, (pₙ t).toReal * (stepDev b + sumDev n t) ^ 2 =
          (stepDev b) ^ 2 * (pₙ t).toReal + 2 * stepDev b * ((pₙ t).toReal * sumDev n t) +
          (pₙ t).toReal * (sumDev n t) ^ 2 from fun _ ↦ by ring]
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
        simp_rw [← Finset.mul_sum, hsum1, ih1, ih2]; ring
      simp_rw [hrow, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hb0, hb2]; ring
    have hm4 : (∑ e, (pₙ₁ e).toReal * (sumDev (n + 1) e) ^ 4) ≤
        3 * ((3 / 16 : ℝ) * (n + 1)) ^ 2 := by
      rw [hsplit (· ^ 4)]
      have hterm :
          (∑ b : Bool, (errPMF b).toReal *
            ∑ t : Fin n → Bool, (pₙ t).toReal * (stepDev b + sumDev n t) ^ 4) =
          21 / 256 + 6 * (3 / 16) * ((3 / 16 : ℝ) * n) +
            ∑ t : Fin n → Bool, (pₙ t).toReal * (sumDev n t) ^ 4 := by
        have hrow (b : Bool) :
            (∑ t : Fin n → Bool, (pₙ t).toReal * (stepDev b + sumDev n t) ^ 4) =
              (stepDev b) ^ 4 + (6 * ((3 / 16 : ℝ) * n)) * (stepDev b) ^ 2 +
                (4 * ∑ t, (pₙ t).toReal * (sumDev n t) ^ 3) * stepDev b +
                ∑ t, (pₙ t).toReal * (sumDev n t) ^ 4 := by
          simp_rw [show ∀ t, (pₙ t).toReal * (stepDev b + sumDev n t) ^ 4 =
            (stepDev b) ^ 4 * (pₙ t).toReal + 4 * (stepDev b) ^ 3 * ((pₙ t).toReal * sumDev n t) +
            6 * (stepDev b) ^ 2 * ((pₙ t).toReal * (sumDev n t) ^ 2) +
            4 * stepDev b * ((pₙ t).toReal * (sumDev n t) ^ 3) +
            (pₙ t).toReal * (sumDev n t) ^ 4 from fun _ ↦ by ring]
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hsum1, ih1, ih2]; ring
        simp_rw [hrow, mul_add, Finset.sum_add_distrib,
          show ∀ c : ℝ, (∑ b : Bool, (errPMF b).toReal * (c * stepDev b)) =
            c * ∑ b : Bool, (errPMF b).toReal * stepDev b from fun c ↦ by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
          show ∀ c : ℝ, (∑ b : Bool, (errPMF b).toReal * (c * (stepDev b) ^ 2)) =
            c * ∑ b : Bool, (errPMF b).toReal * (stepDev b) ^ 2 from fun c ↦ by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
          ← Finset.sum_mul, hb0, hb1, hb2, hb4]
        ring
      rw [hterm]; linarith
    refine ⟨hm1, ?_, ?_⟩
    · push_cast; exact hm2
    · push_cast; exact hm4

private lemma bsc_err_tail_ge {n : ℕ} (hn : 6_000_000 ≤ n) :
    let errPMF : PMF Bool := binarySymmetricChannel (1 / 4) (by norm_num) (by norm_num) false
    let pₙ := PMF.pi fun _ : Fin n ↦ errPMF
    (1 / 25 : ℝ) ≤ ∑ e : Fin n → Bool, if 10 ≤ sumDev n e then (pₙ e).toReal else 0 := by
  intro errPMF pₙ
  obtain ⟨hm1, hm2, hm4⟩ := bsc_err_moments n
  let μ₂ : ℝ := (3 / 16 : ℝ) * n
  have hμ₂ : 0 < μ₂ := by positivity
  change (∑ e, (pₙ e).toReal * sumDev n e = 0) at hm1
  change (∑ e, (pₙ e).toReal * (sumDev n e) ^ 2 = μ₂) at hm2
  change (∑ e, (pₙ e).toReal * (sumDev n e) ^ 4 ≤ 3 * μ₂ ^ 2) at hm4
  let X (e : Fin n → Bool) : ℝ := |sumDev n e|
  have hX2 (e : Fin n → Bool) : (X e) ^ 2 = (sumDev n e) ^ 2 := sq_abs _
  have hX4 (e : Fin n → Bool) : (X e) ^ 4 = (sumDev n e) ^ 4 := by
    calc (X e) ^ 4 = ((X e) ^ 2) ^ 2 := by ring
      _ = ((sumDev n e) ^ 2) ^ 2 := by rw [hX2]
      _ = (sumDev n e) ^ 4 := by ring
  have hcs1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n → Bool))
    (fun e ↦ √(pₙ e).toReal * X e) (fun e ↦ √(pₙ e).toReal * (X e) ^ 2)
  have hcs1_l : (∑ e : Fin n → Bool, (√(pₙ e).toReal * X e) * (√(pₙ e).toReal * (X e) ^ 2)) =
      ∑ e : Fin n → Bool, (pₙ e).toReal * (X e) ^ 3 :=
    Finset.sum_congr rfl fun e _ ↦ by
      calc (√(pₙ e).toReal * X e) * (√(pₙ e).toReal * (X e) ^ 2)
          = (√(pₙ e).toReal * √(pₙ e).toReal) * (X e) ^ 3 := by ring
        _ = (pₙ e).toReal * (X e) ^ 3 := by
            rw [Real.mul_self_sqrt ENNReal.toReal_nonneg]
  have hcs1_r1 : (∑ e : Fin n → Bool, (√(pₙ e).toReal * X e) ^ 2) = μ₂ := by
    rw [← hm2]; exact Finset.sum_congr rfl fun e _ ↦ by
      rw [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg, hX2]
  have hcs1_r2 : (∑ e : Fin n → Bool, (√(pₙ e).toReal * (X e) ^ 2) ^ 2) ≤ 3 * μ₂ ^ 2 := by
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun e _ ↦ ?_)) hm4
    rw [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg, show ((X e) ^ 2) ^ 2 = (X e) ^ 4 by ring, hX4]
  rw [hcs1_l, hcs1_r1] at hcs1
  have hE3_sq : (∑ e : Fin n → Bool, (pₙ e).toReal * (X e) ^ 3) ^ 2 ≤ 3 * μ₂ ^ 3 :=
    hcs1.trans ((mul_le_mul_of_nonneg_left hcs1_r2 hμ₂.le).trans_eq (by ring))
  have hcs2 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n → Bool))
    (fun e ↦ √((pₙ e).toReal * X e)) (fun e ↦ √((pₙ e).toReal * (X e) ^ 3))
  have hcs2_l : (∑ e : Fin n → Bool, √((pₙ e).toReal * X e) * √((pₙ e).toReal * (X e) ^ 3)) =
      μ₂ := by
    rw [← hm2]; refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [← Real.sqrt_mul (mul_nonneg ENNReal.toReal_nonneg (abs_nonneg _)),
      show (pₙ e).toReal * X e * ((pₙ e).toReal * (X e) ^ 3) =
        ((pₙ e).toReal * (X e) ^ 2) ^ 2 by ring,
      Real.sqrt_sq (mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)), hX2]
  have hcs2_r1 : (∑ e : Fin n → Bool, (√((pₙ e).toReal * X e)) ^ 2) =
      ∑ e : Fin n → Bool, (pₙ e).toReal * X e := Finset.sum_congr rfl fun e _ ↦
    Real.sq_sqrt (mul_nonneg ENNReal.toReal_nonneg (abs_nonneg _))
  have hcs2_r2 : (∑ e : Fin n → Bool, (√((pₙ e).toReal * (X e) ^ 3)) ^ 2) =
      ∑ e : Fin n → Bool, (pₙ e).toReal * (X e) ^ 3 := Finset.sum_congr rfl fun e _ ↦
    Real.sq_sqrt (mul_nonneg ENNReal.toReal_nonneg (pow_nonneg (abs_nonneg _) 3))
  rw [hcs2_l, hcs2_r1, hcs2_r2] at hcs2
  have hEX_nn : 0 ≤ ∑ e : Fin n → Bool, (pₙ e).toReal * X e :=
    Finset.sum_nonneg fun e _ ↦ mul_nonneg ENNReal.toReal_nonneg (abs_nonneg _)
  have hEX_sq : μ₂ / 3 ≤ (∑ e : Fin n → Bool, (pₙ e).toReal * X e) ^ 2 := by
    have h4 : μ₂ ^ 4 ≤ (∑ e : Fin n → Bool, (pₙ e).toReal * X e) ^ 2 * (3 * μ₂ ^ 3) := by
      calc μ₂ ^ 4 = (μ₂ ^ 2) ^ 2 := by ring
        _ ≤ ((∑ e, (pₙ e).toReal * X e) * (∑ e, (pₙ e).toReal * (X e) ^ 3)) ^ 2 :=
            pow_le_pow_left₀ (sq_nonneg _) hcs2 2
        _ = (∑ e, (pₙ e).toReal * X e) ^ 2 * (∑ e, (pₙ e).toReal * (X e) ^ 3) ^ 2 := by ring
        _ ≤ (∑ e, (pₙ e).toReal * X e) ^ 2 * (3 * μ₂ ^ 3) :=
            mul_le_mul_of_nonneg_left hE3_sq (sq_nonneg _)
    nlinarith [pow_pos hμ₂ 3]
  have hEX_lb : √(μ₂ / 3) ≤ ∑ e : Fin n → Bool, (pₙ e).toReal * X e :=
    Real.sqrt_le_iff.mpr ⟨hEX_nn, hEX_sq⟩
  let Sp (e : Fin n → Bool) : ℝ := max (sumDev n e) 0
  have hSp_eq : (∑ e : Fin n → Bool, (pₙ e).toReal * Sp e) =
      (∑ e : Fin n → Bool, (pₙ e).toReal * X e) / 2 := by
    have hpt (e : Fin n → Bool) : Sp e = (sumDev n e + X e) / 2 := by
      dsimp only [Sp, X]
      cases le_total 0 (sumDev n e) with
      | inl h => rw [max_eq_left h, abs_of_nonneg h]; ring
      | inr h => rw [max_eq_right h, abs_of_nonpos h]; ring
    simp_rw [hpt, mul_div_assoc', ← Finset.sum_div, mul_add, Finset.sum_add_distrib, hm1, zero_add]
  have hSp_lb : √μ₂ / 4 ≤ ∑ e : Fin n → Bool, (pₙ e).toReal * Sp e := by
    have hsqrt3 : √3 < 2 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
    have hsqrt_div : √(μ₂ / 3) = √μ₂ / √3 := Real.sqrt_div hμ₂.le 3
    have hinv : (2 : ℝ)⁻¹ < (√3)⁻¹ := inv_strictAnti₀ (Real.sqrt_pos.mpr (by norm_num)) hsqrt3
    rw [hSp_eq]
    calc √μ₂ / 4 = √μ₂ * (2 : ℝ)⁻¹ / 2 := by ring
      _ ≤ √μ₂ * (√3)⁻¹ / 2 := by gcongr
      _ = √(μ₂ / 3) / 2 := by rw [hsqrt_div]; ring
      _ ≤ (∑ e, (pₙ e).toReal * X e) / 2 := by gcongr
  have h10_le : 10 ≤ √μ₂ / 100 := by
    have hsq : (1000 : ℝ) ^ 2 ≤ μ₂ := by
      have hn' : (6_000_000 : ℝ) ≤ n := by exact_mod_cast hn
      dsimp only [μ₂]; linarith
    have := Real.le_sqrt_of_sq_le hsq
    linarith
  have hSp_split (e : Fin n → Bool) :
      Sp e ≤ 10 + (if 10 ≤ sumDev n e then Sp e else 0) := by
    split_ifs with hs
    · linarith
    · have : Sp e ≤ 10 := by
        dsimp only [Sp]; exact max_le (by linarith) (by norm_num)
      linarith
  have htail_pos : √μ₂ / 5 ≤
      ∑ e : Fin n → Bool, (pₙ e).toReal * (if 10 ≤ sumDev n e then Sp e else 0) := by
    have hsum_le : (∑ e : Fin n → Bool, (pₙ e).toReal * Sp e) ≤
        10 + ∑ e : Fin n → Bool, (pₙ e).toReal * (if 10 ≤ sumDev n e then Sp e else 0) := by
      calc (∑ e, (pₙ e).toReal * Sp e)
          ≤ ∑ e, ((pₙ e).toReal * 10 + (pₙ e).toReal * (if 10 ≤ sumDev n e then Sp e else 0)) :=
            Finset.sum_le_sum fun e _ ↦ by
              rw [← mul_add]; exact mul_le_mul_of_nonneg_left (hSp_split e) ENNReal.toReal_nonneg
        _ = 10 + ∑ e, (pₙ e).toReal * (if 10 ≤ sumDev n e then Sp e else 0) := by
            rw [Finset.sum_add_distrib, ← Finset.sum_mul, pₙ.sum_toReal_eq_one, one_mul]
    linarith
  have hcs3 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n → Bool))
    (fun e ↦ √(pₙ e).toReal * Sp e) (fun e ↦ if 10 ≤ sumDev n e then √(pₙ e).toReal else 0)
  have hcs3_l : (∑ e : Fin n → Bool, (√(pₙ e).toReal * Sp e) *
      (if 10 ≤ sumDev n e then √(pₙ e).toReal else 0)) =
      ∑ e : Fin n → Bool, (pₙ e).toReal * (if 10 ≤ sumDev n e then Sp e else 0) :=
    Finset.sum_congr rfl fun e _ ↦ by
      split_ifs
      · calc (√(pₙ e).toReal * Sp e) * √(pₙ e).toReal
            = (√(pₙ e).toReal * √(pₙ e).toReal) * Sp e := by ring
          _ = (pₙ e).toReal * Sp e := by rw [Real.mul_self_sqrt ENNReal.toReal_nonneg]
      · simp
  have hcs3_r1 : (∑ e : Fin n → Bool, (√(pₙ e).toReal * Sp e) ^ 2) ≤ μ₂ := by
    calc (∑ e : Fin n → Bool, (√(pₙ e).toReal * Sp e) ^ 2)
        = ∑ e : Fin n → Bool, (pₙ e).toReal * (Sp e) ^ 2 := Finset.sum_congr rfl fun e _ ↦ by
            rw [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg]
      _ ≤ ∑ e : Fin n → Bool, (pₙ e).toReal * (sumDev n e) ^ 2 :=
          Finset.sum_le_sum fun e _ ↦ mul_le_mul_of_nonneg_left (by
            dsimp only [Sp]
            cases le_total 0 (sumDev n e) with
            | inl h => rw [max_eq_left h]
            | inr h => rw [max_eq_right h, zero_pow two_ne_zero]; exact sq_nonneg _)
            ENNReal.toReal_nonneg
      _ = μ₂ := hm2
  have hcs3_r2 : (∑ e : Fin n → Bool, (if 10 ≤ sumDev n e then √(pₙ e).toReal else 0) ^ 2) =
      ∑ e : Fin n → Bool, if 10 ≤ sumDev n e then (pₙ e).toReal else 0 :=
    Finset.sum_congr rfl fun e _ ↦ by
      split_ifs <;> [exact Real.sq_sqrt ENNReal.toReal_nonneg; norm_num]
  rw [hcs3_l, hcs3_r2] at hcs3
  have hsq_lb : μ₂ / 25 ≤ (√μ₂ / 5) ^ 2 := by
    rw [div_pow, Real.sq_sqrt hμ₂.le]; norm_num
  have hprod_lb : μ₂ / 25 ≤ μ₂ * ∑ e : Fin n → Bool,
      if 10 ≤ sumDev n e then (pₙ e).toReal else 0 := by
    calc μ₂ / 25 ≤ (√μ₂ / 5) ^ 2 := hsq_lb
      _ ≤ (∑ e, (pₙ e).toReal * (if 10 ≤ sumDev n e then Sp e else 0)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) htail_pos 2
      _ ≤ (∑ e, (√(pₙ e).toReal * Sp e) ^ 2) *
            ∑ e, (if 10 ≤ sumDev n e then (pₙ e).toReal else 0) := hcs3
      _ ≤ μ₂ * ∑ e, (if 10 ≤ sumDev n e then (pₙ e).toReal else 0) :=
          mul_le_mul_of_nonneg_right hcs3_r1 (Finset.sum_nonneg fun _ _ ↦ by
            split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl])
  exact (mul_le_mul_iff_right₀ hμ₂).mp (by linarith)

private lemma bsc_pi_prob_le_of_tail {n M : ℕ}
    (M_lb : (2 : ℝ) ^ ((n : ℝ) * (1 - Real.qaryEntropyBase 2 (1 / 4))) ≤ (M : ℝ))
    (x₁ y₁ : Fin n → Bool) (htail : 10 ≤ sumDev n fun i ↦ xor (x₁ i) (y₁ i)) :
    let bsc := binarySymmetricChannel (1 / 4) (by norm_num) (by norm_num)
    (PMF.pi (fun i ↦ bsc (x₁ i)) y₁).toReal ≤
      (2 : ℝ) ^ (-(n : ℝ)) * (M : ℝ) * ((3 : ℝ) ^ 10)⁻¹ := by
  intro bsc
  let e : Fin n → Bool := fun i ↦ xor (x₁ i) (y₁ i)
  let k : ℕ := (Finset.univ.filter fun i : Fin n ↦ e i = true).card
  have hk_le : k ≤ n := (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin n)
  have hsum_k : sumDev n e = (k : ℝ) - (n : ℝ) / 4 := by
    have hpt (i : Fin n) : stepDev (e i) = (if e i = true then (1 : ℝ) else 0) - 1 / 4 := by
      cases e i
      · simp [stepDev]
      · simp [stepDev]; norm_num
    rw [sumDev]; simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hprob_eq : (PMF.pi (fun i ↦ bsc (x₁ i)) y₁).toReal = (3 : ℝ) ^ (n - k) / (4 : ℝ) ^ n := by
    have hpt (i : Fin n) : (bsc (x₁ i) (y₁ i)).toReal =
        if e i = true then (1 / 4 : ℝ) else 3 / 4 := by
      cases hx : x₁ i <;> cases hy : y₁ i
      · simp only [e, hx, hy, bsc, Bool.xor_false, Bool.false_eq_true, ↓reduceIte,
          binarySymmetricChannel_apply]
        rw [ENNReal.toReal_ofReal (by norm_num)]; norm_num
      · simp [e, hx, hy, bsc]
      · simp [e, hx, hy, bsc]
      · simp only [e, hx, hy, bsc, Bool.xor_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          binarySymmetricChannel_apply]
        rw [ENNReal.toReal_ofReal (by norm_num)]; norm_num
    rw [PMF.pi_apply, ENNReal.toReal_prod]; simp_rw [hpt, Finset.prod_ite]
    have hnc : (Finset.univ.filter fun i : Fin n ↦ ¬ e i = true).card = n - k := by
      have hadd := Finset.card_filter_add_card_filter_not (s := Finset.univ)
        (fun i : Fin n ↦ e i = true)
      rw [Finset.card_univ, Fintype.card_fin] at hadd
      change k + (Finset.univ.filter fun i : Fin n ↦ ¬ e i = true).card = n at hadd
      omega
    rw [Finset.prod_const, Finset.prod_const, hnc]
    change (1 / 4 : ℝ) ^ k * (3 / 4 : ℝ) ^ (n - k) = _
    rw [div_pow, one_pow, div_pow, div_mul_div_comm, one_mul, ← pow_add,
      Nat.add_sub_of_le hk_le]
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hlog3 : 0 < Real.log (3 : ℝ) := Real.log_pos (by norm_num)
  have hq : Real.qaryEntropyBase 2 (1 / 4) = 2 - (3 / 4 : ℝ) * (Real.log 3 / Real.log 2) := by
    rw [Real.qaryEntropyBase_eq_logb]
    simp only [Nat.cast_ofNat, Real.logb, show (2 : ℝ) - 1 = 1 by norm_num, Real.log_one,
      show 1 - (1 / 4 : ℝ) = 3 / 4 by norm_num]
    have hl4 : Real.log (1 / 4 : ℝ) = -(2 * Real.log 2) := by
      rw [show (1 / 4 : ℝ) = ((2 : ℝ) ^ 2)⁻¹ by norm_num, Real.log_inv, Real.log_pow]; ring
    have hl34 : Real.log (3 / 4 : ℝ) = Real.log 3 - 2 * Real.log 2 := by
      rw [div_eq_mul_inv, Real.log_mul (by norm_num) (by norm_num),
        show (4 : ℝ)⁻¹ = ((2 : ℝ) ^ 2)⁻¹ by norm_num, Real.log_inv, Real.log_pow]; ring
    rw [hl4, hl34]; field_simp [hlog2.ne']; ring
  let rhs := (2 : ℝ) ^ (-(n : ℝ)) * (2 : ℝ) ^ ((n : ℝ) * (1 - Real.qaryEntropyBase 2 (1 / 4))) *
    ((3 : ℝ) ^ 10)⁻¹
  have hlog_le : Real.log ((3 : ℝ) ^ (n - k) / (4 : ℝ) ^ n) ≤ Real.log rhs := by
    have h1 : Real.log ((3 : ℝ) ^ (n - k) / (4 : ℝ) ^ n) =
        ((n : ℝ) - (k : ℝ)) * Real.log 3 - 2 * (n : ℝ) * Real.log 2 := by
      rw [Real.log_div (by positivity) (by positivity), Real.log_pow,
        show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul, Real.log_pow, Nat.cast_sub hk_le]
      push_cast; ring
    have h2 : Real.log rhs = ((3 / 4 : ℝ) * (n : ℝ) - 10) * Real.log 3 -
        2 * (n : ℝ) * Real.log 2 := by
      dsimp only [rhs]
      rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity), Real.log_inv, Real.log_pow,
        Real.log_rpow (by norm_num), Real.log_rpow (by norm_num), hq]
      push_cast; field_simp [hlog2.ne']; ring
    rw [h1, h2]
    have hnk : (n : ℝ) - (k : ℝ) ≤ (3 / 4 : ℝ) * (n : ℝ) - 10 := by
      change 10 ≤ sumDev n e at htail; linarith
    nlinarith
  have hpow_le : (3 : ℝ) ^ (n - k) / (4 : ℝ) ^ n ≤ rhs :=
    (Real.log_le_log_iff (by positivity) (by dsimp [rhs]; positivity)).mp hlog_le
  rw [hprob_eq]; exact hpow_le.trans (by dsimp [rhs]; gcongr)

/-- **Dispersion obstruction at exact capacity (Theorem 1, Eq. (2))**: for `bscQuarterWTHI`,
the single-letter secrecy capacity `1 - H₂(1/4)` is not strictly achievable under
`IsAchievableSecrecyRate` (`M ≥ 2^{n R_s}` and `P_e → 0`). -/
theorem not_isAchievableSecrecyRate_bsc_quarter_capacity :
    ¬ IsAchievableSecrecyRate bscQuarterWTHI (singleLetterSecrecyRate bscQuarterWTHI) := by
  intro hach
  rw [singleLetterSecrecyRate_bscQuarterWTHI] at hach
  obtain ⟨N₀, hN₀⟩ := hach.2 (1 / 4000) (by norm_num)
  set n := max N₀ 6_000_000
  have hn : 6_000_000 ≤ n := le_max_right _ _
  obtain ⟨M, _, C, hMpow, herr, _⟩ := hN₀ n (le_max_left _ _)
  let bsc := binarySymmetricChannel (1 / 4) (by norm_num) (by norm_num)
  let errPMF := bsc false
  let pₙ := PMF.pi fun _ : Fin n ↦ errPMF
  have herr_eq : avgBlockErrorWTHI bscQuarterWTHI C = (M : ℝ)⁻¹ * ∑ w : Fin M,
      ∑ x₁ : Fin n → Bool, (C.encoder₁ w x₁).toReal * ∑ y₁ : Fin n → Bool,
        if C.decoder y₁ ≠ w then (PMF.pi (fun i ↦ bsc (x₁ i)) y₁).toReal else 0 := by
    rw [avgBlockErrorWTHI_def, div_eq_inv_mul]; congr 1
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [codeMessageError_def]; refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
    rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl fun y₁ _ ↦ ?_
    split_ifs with hy
    · simp_rw [receiverChannel_bscQuarterWTHI, mul_assoc]
      rw [← Finset.mul_sum, ← Finset.sum_mul, C.encoder₂.sum_toReal_eq_one, one_mul]
    · simp
  have htail_x (x₁ : Fin n → Bool) :
      (1 / 25 : ℝ) ≤ ∑ y₁ : Fin n → Bool, if 10 ≤ sumDev n fun i ↦ xor (x₁ i) (y₁ i) then
        (PMF.pi (fun i ↦ bsc (x₁ i)) y₁).toReal else 0 := by
    let eqv : (Fin n → Bool) ≃ (Fin n → Bool) :=
      { toFun := fun e i ↦ xor (x₁ i) (e i)
        invFun := fun y₁ i ↦ xor (x₁ i) (y₁ i)
        left_inv := fun e ↦ funext fun i ↦ by simp
        right_inv := fun y₁ ↦ funext fun i ↦ by simp }
    rw [← eqv.sum_comp (fun y₁ ↦ if 10 ≤ sumDev n fun i ↦ xor (x₁ i) (y₁ i) then
      (PMF.pi (fun i ↦ bsc (x₁ i)) y₁).toReal else 0)]
    have hterm (e : Fin n → Bool) :
        (if 10 ≤ sumDev n fun i ↦ xor (x₁ i) (eqv e i) then
          (PMF.pi (fun i ↦ bsc (x₁ i)) (eqv e)).toReal else 0) =
        if 10 ≤ sumDev n e then (pₙ e).toReal else 0 := by
      have hxor : (fun i ↦ xor (x₁ i) (eqv e i)) = e := eqv.left_inv e
      have hpi : PMF.pi (fun i ↦ bsc (x₁ i)) (eqv e) = pₙ e := by
        rw [PMF.pi_apply, PMF.pi_apply]; refine Finset.prod_congr rfl fun i _ ↦ ?_
        dsimp only [errPMF, eqv]
        cases hx : x₁ i <;> cases he : e i <;> simp [bsc, hx, he]
      rw [hxor, hpi]
    simp_rw [hterm]
    exact bsc_err_tail_ge hn
  have hfa : (M : ℝ)⁻¹ * ∑ w : Fin M, ∑ x₁ : Fin n → Bool, (C.encoder₁ w x₁).toReal *
      ∑ y₁ : Fin n → Bool, (if C.decoder y₁ = w ∧ 10 ≤ sumDev n fun i ↦ xor (x₁ i) (y₁ i) then
        (PMF.pi (fun i ↦ bsc (x₁ i)) y₁).toReal else 0) ≤ ((3 : ℝ) ^ 10)⁻¹ := by
    have hpt (w : Fin M) (x₁ y₁ : Fin n → Bool) :
        (if C.decoder y₁ = w ∧ 10 ≤ sumDev n fun i ↦ xor (x₁ i) (y₁ i) then
          (PMF.pi (fun i ↦ bsc (x₁ i)) y₁).toReal else 0) ≤
        if C.decoder y₁ = w then (2 : ℝ) ^ (-(n : ℝ)) * (M : ℝ) * ((3 : ℝ) ^ 10)⁻¹ else 0 := by
      split_ifs with h1 h2
      · exact bsc_pi_prob_le_of_tail hMpow x₁ y₁ h1.2
      · exact False.elim (h2 h1.1)
      · positivity
      · positivity
    have hsum1 : (M : ℝ)⁻¹ * ∑ w : Fin M, ∑ x₁ : Fin n → Bool, (C.encoder₁ w x₁).toReal *
        ∑ y₁ : Fin n → Bool, (if C.decoder y₁ = w ∧ 10 ≤ sumDev n fun i ↦ xor (x₁ i) (y₁ i) then
          (PMF.pi (fun i ↦ bsc (x₁ i)) y₁).toReal else 0) ≤
        (M : ℝ)⁻¹ * ∑ w : Fin M, ∑ y₁ : Fin n → Bool,
          (if C.decoder y₁ = w then (2 : ℝ) ^ (-(n : ℝ)) * (M : ℝ) * ((3 : ℝ) ^ 10)⁻¹ else 0) := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w _ ↦ ?_) (by positivity)
      calc ∑ x₁, (C.encoder₁ w x₁).toReal * ∑ y₁,
            (if C.decoder y₁ = w ∧ 10 ≤ sumDev n fun i ↦ xor (x₁ i) (y₁ i) then
              (PMF.pi (fun i ↦ bsc (x₁ i)) y₁).toReal else 0)
          ≤ ∑ x₁, (C.encoder₁ w x₁).toReal * ∑ y₁,
              (if C.decoder y₁ = w then
                (2 : ℝ) ^ (-(n : ℝ)) * (M : ℝ) * ((3 : ℝ) ^ 10)⁻¹ else 0) :=
            Finset.sum_le_sum fun x₁ _ ↦ mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun y₁ _ ↦ hpt w x₁ y₁) ENNReal.toReal_nonneg
        _ = ∑ y₁, if C.decoder y₁ = w then
              (2 : ℝ) ^ (-(n : ℝ)) * (M : ℝ) * ((3 : ℝ) ^ 10)⁻¹ else 0 := by
            rw [← Finset.sum_mul, (C.encoder₁ w).sum_toReal_eq_one, one_mul]
    refine hsum1.trans_eq ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
    calc ∑ y₁ : Fin n → Bool, (M : ℝ)⁻¹ * ∑ w : Fin M,
          (if C.decoder y₁ = w then (2 : ℝ) ^ (-(n : ℝ)) * (M : ℝ) * ((3 : ℝ) ^ 10)⁻¹ else 0)
        = ∑ _y₁ : Fin n → Bool, (2 : ℝ) ^ (-(n : ℝ)) * ((3 : ℝ) ^ 10)⁻¹ :=
          Finset.sum_congr rfl fun y₁ _ ↦ by
            simp [Finset.mem_univ]; field_simp [hM_ne]
      _ = (2 : ℝ) ^ (n : ℝ) * (2 : ℝ) ^ (-(n : ℝ)) * ((3 : ℝ) ^ 10)⁻¹ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            Fintype.card_bool, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, Real.rpow_natCast,
            mul_assoc]
      _ = ((3 : ℝ) ^ 10)⁻¹ := by
          rw [← Real.rpow_add (by norm_num), add_neg_cancel, Real.rpow_zero, one_mul]
  have hsplit_err : (1 / 25 : ℝ) ≤ avgBlockErrorWTHI bscQuarterWTHI C + ((3 : ℝ) ^ 10)⁻¹ := by
    have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
    have hpt (w : Fin M) (x₁ y₁ : Fin n → Bool) :
        (if 10 ≤ sumDev n fun i ↦ xor (x₁ i) (y₁ i) then
          (PMF.pi (fun i ↦ bsc (x₁ i)) y₁).toReal else 0) ≤
        (if C.decoder y₁ ≠ w then (PMF.pi (fun i ↦ bsc (x₁ i)) y₁).toReal else 0) +
        (if C.decoder y₁ = w ∧ 10 ≤ sumDev n fun i ↦ xor (x₁ i) (y₁ i) then
          (PMF.pi (fun i ↦ bsc (x₁ i)) y₁).toReal else 0) := by
      by_cases hd : C.decoder y₁ = w <;> by_cases ht : 10 ≤ sumDev n fun i ↦ xor (x₁ i) (y₁ i)
      · simp only [ht, ↓reduceIte, hd, ne_eq, not_true_eq_false, and_self, zero_add, le_refl]
      · simp only [ht, ↓reduceIte, hd, ne_eq, not_true_eq_false, and_false, add_zero, le_refl]
      · simp only [ht, ↓reduceIte, ne_eq, hd, not_false_eq_true, false_and, add_zero, le_refl]
      · simp only [ht, ↓reduceIte, ne_eq, hd, not_false_eq_true, false_and, add_zero]
        exact ENNReal.toReal_nonneg
    have hsum : (1 / 25 : ℝ) ≤ (M : ℝ)⁻¹ * ∑ w : Fin M, ∑ x₁ : Fin n → Bool,
        (C.encoder₁ w x₁).toReal * ∑ y₁ : Fin n → Bool,
          ((if C.decoder y₁ ≠ w then (PMF.pi (fun i ↦ bsc (x₁ i)) y₁).toReal else 0) +
            (if C.decoder y₁ = w ∧ 10 ≤ sumDev n fun i ↦ xor (x₁ i) (y₁ i) then
              (PMF.pi (fun i ↦ bsc (x₁ i)) y₁).toReal else 0)) := by
      have hrow (w : Fin M) :
          (∑ x₁ : Fin n → Bool, (C.encoder₁ w x₁).toReal * (1 / 25 : ℝ)) = 1 / 25 := by
        rw [← Finset.sum_mul, (C.encoder₁ w).sum_toReal_eq_one, one_mul]
      have h1 : (1 / 25 : ℝ) = (M : ℝ)⁻¹ * ∑ w : Fin M, ∑ x₁ : Fin n → Bool,
          (C.encoder₁ w x₁).toReal * (1 / 25 : ℝ) := by
        simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hM_pos.ne']
      rw [h1]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w _ ↦ Finset.sum_le_sum fun x₁ _ ↦
        mul_le_mul_of_nonneg_left ((htail_x x₁).trans (Finset.sum_le_sum fun y₁ _ ↦ hpt w x₁ y₁))
          ENNReal.toReal_nonneg) (by positivity)
    simp_rw [Finset.sum_add_distrib, mul_add, Finset.sum_add_distrib, mul_add] at hsum
    rw [← herr_eq] at hsum; linarith
  norm_num at herr hsplit_err; linarith

end BSCQuarterDispersion

end Papers.arxiv_0804_1382

end
