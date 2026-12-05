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
public import Papers.arxiv_0804_1382.GeometricInterpretations
public import PaperLib.InformationTheory.ChannelCapacity.CodingTheorem

import PaperLib.InformationTheory.ChannelCapacity.Converse
import PaperLib.InformationTheory.Entropy.Conditional
import PaperLib.InformationTheory.Entropy.Shannon
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Weak Secrecy Infrastructure, Remark 1 Rate Splitting, and Eavesdropper Soft Covering

Weak secrecy achievability, Fano upper bound, Remark 1 rate splitting, and eavesdropper
soft-covering and threshold-Chebyshev infrastructure for Theorem 1 (Eqs. (4)–(9)) of
`arXiv:0804.1382v1` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
- `IsAchievableSecrecyRateApprox`, `isAchievableSecrecyRate_zero`,
  `bddAbove_isAchievableSecrecyRate`, `equivocationRateWTHI_eq_logb_sub_mutualInfo`,
- `binningCode`, `binningJointPMF`, `rateSplit_add_cancel`, `rateSplit_secrecy_bound` (Remark 1),
- Ensemble expectation helpers: `min_support_pos`, `toReal_bind_fintype`, `sum_pi_mul_pi_channel`,
  `prodChannel_outputPMF_left`, `prodChannel_outputPMF_right`, `sum_pi_eval_mul'`,
  `sum_pi_pair_mul'`, `condChannel_lower_threshold_prob`, `prodInput_lower_threshold_prob`,
  `softCovering_single_expectation_bound`, `softCovering_joint_expectation_bound`.

## Source correspondence
In `IASC_v10.tex` (`arXiv:0804.1382v1`):
- Section II (Eqs. (2)–(3), lines 233–245): `IsAchievableSecrecyRateApprox`,
  `isAchievableSecrecyRate_zero`, `bddAbove_isAchievableSecrecyRate`.
- Section III Remark 1 (lines 321–328): `binningCode`, `binningJointPMF`, `rateSplit_add_cancel`,
  `rateSplit_secrecy_bound`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open Filter InformationTheory MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_0804_1382

/-! ### Weak rate achievability, zero-rate base case, Fano upper bound, and Remark 1 -/

section WeakRateAndRemark1

section Operational

variable {𝒳₁ 𝒳₂ 𝒴₁ 𝒴₂ : Type*} [Fintype 𝒳₁] [Fintype 𝒳₂] [Fintype 𝒴₁] [Fintype 𝒴₂]

/-- Weak operational achievability of a secrecy rate `R_s ≥ 0`: for every `ε > 0` and all
sufficiently large blocklengths `n`, there exists an `(M, n)` code with
`(1 / n) log₂ M ≥ R_s - ε`, `avgBlockErrorWTHI W C ≤ ε`, and
`R_s - equivocationRateWTHI W C ≤ ε`. -/
def IsAchievableSecrecyRateApprox (W : DiscreteWTHI 𝒳₁ 𝒳₂ 𝒴₁ 𝒴₂) (R_s : ℝ) : Prop :=
  0 ≤ R_s ∧ ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
    ∃ (M : ℕ) (_ : NeZero M) (C : WiretapHelperCode 𝒳₁ 𝒳₂ 𝒴₁ n M),
      R_s - ε ≤ Real.logb 2 (M : ℝ) / (n : ℝ) ∧
        avgBlockErrorWTHI W C ≤ ε ∧ R_s - equivocationRateWTHI W C ≤ ε

/-- Definitional unfolding of `IsAchievableSecrecyRateApprox`. -/
theorem isAchievableSecrecyRateApprox_def (W : DiscreteWTHI 𝒳₁ 𝒳₂ 𝒴₁ 𝒴₂) (R_s : ℝ) :
    IsAchievableSecrecyRateApprox W R_s =
      (0 ≤ R_s ∧ ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
        ∃ (M : ℕ) (_ : NeZero M) (C : WiretapHelperCode 𝒳₁ 𝒳₂ 𝒴₁ n M),
          R_s - ε ≤ Real.logb 2 (M : ℝ) / (n : ℝ) ∧
            avgBlockErrorWTHI W C ≤ ε ∧ R_s - equivocationRateWTHI W C ≤ ε) := by rfl

/-- Equivalence characterization of `IsAchievableSecrecyRateApprox`. -/
@[simp, grind =]
theorem isAchievableSecrecyRateApprox_iff {W : DiscreteWTHI 𝒳₁ 𝒳₂ 𝒴₁ 𝒴₂} {R_s : ℝ} :
    IsAchievableSecrecyRateApprox W R_s ↔
      0 ≤ R_s ∧ ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
        ∃ (M : ℕ) (_ : NeZero M) (C : WiretapHelperCode 𝒳₁ 𝒳₂ 𝒴₁ n M),
          R_s - ε ≤ Real.logb 2 (M : ℝ) / (n : ℝ) ∧
            avgBlockErrorWTHI W C ≤ ε ∧ R_s - equivocationRateWTHI W C ≤ ε := Iff.rfl

/-- Zero secrecy rate `R_s = 0` is achievable whenever `𝒳₁` and `𝒳₂` are nonempty. -/
theorem isAchievableSecrecyRate_zero [Nonempty 𝒳₁] [Nonempty 𝒳₂]
    (W : DiscreteWTHI 𝒳₁ 𝒳₂ 𝒴₁ 𝒴₂) : IsAchievableSecrecyRate W 0 := by
  obtain ⟨x₁₀⟩ := ‹Nonempty 𝒳₁›; obtain ⟨x₂₀⟩ := ‹Nonempty 𝒳₂›
  refine ⟨le_rfl, fun ε hε ↦ ⟨1, fun n _ ↦ ?_⟩⟩
  let C : WiretapHelperCode 𝒳₁ 𝒳₂ 𝒴₁ n 1 :=
    ⟨fun _ ↦ PMF.pure (fun _ ↦ x₁₀), PMF.pure (fun _ ↦ x₂₀), fun _ ↦ 0⟩
  have herr0 : avgBlockErrorWTHI W C = 0 := by
    rw [avgBlockErrorWTHI_def]; simp [C, codeMessageError_def, Subsingleton.elim _ (0 : Fin 1)]
  refine ⟨1, inferInstance, C, by simp, herr0 ▸ hε.le, ?_⟩
  rw [equivocationRateWTHI_def]
  let _ : MeasurableSpace (Fin 1) := ⊤; let _ : MeasurableSpace (Fin n → 𝒴₂) := ⊤
  linarith [div_nonneg (condEntropyReal_nonneg (codeMessageEavesdropperPMF W C).toMeasure)
    (mul_nonneg (Nat.cast_nonneg n) (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le)]

omit [Fintype 𝒳₁] [Fintype 𝒳₂] [Fintype 𝒴₁] [Fintype 𝒴₂] in
private lemma map_fst_codeMessageEavesdropperPMF {n M : ℕ} [NeZero M]
    (W : DiscreteWTHI 𝒳₁ 𝒳₂ 𝒴₁ 𝒴₂) (C : WiretapHelperCode 𝒳₁ 𝒳₂ 𝒴₁ n M) :
    (codeMessageEavesdropperPMF W C).map Prod.fst = PMF.uniformFintype (Fin M) := by
  rw [codeMessageEavesdropperPMF_def, PMF.map_bind]
  conv_rhs => rw [← PMF.bind_pure (PMF.uniformFintype (Fin M))]
  refine congrArg (PMF.bind _) (funext fun w ↦ ?_)
  rw [PMF.map_bind]; conv_rhs => rw [← PMF.bind_const (C.encoder₁ w) (PMF.pure w)]
  refine congrArg (PMF.bind _) (funext fun _ ↦ ?_); rw [PMF.map_bind]
  conv_rhs => rw [← PMF.bind_const C.encoder₂ (PMF.pure w)]
  exact congrArg (PMF.bind _) (funext fun _ ↦ (PMF.map_comp _ _ _).trans (PMF.map_const _ w))

omit [Fintype 𝒳₁] [Fintype 𝒳₂] [Fintype 𝒴₁] in
/-- Exact equivocation-rate decomposition for any wiretap-helper code:
`equivocationRateWTHI W C = Real.logb 2 M / n - I(W; Y₂^n) / (n * log 2)`. -/
theorem equivocationRateWTHI_eq_logb_sub_mutualInfo {n M : ℕ} [NeZero M]
    (W : DiscreteWTHI 𝒳₁ 𝒳₂ 𝒴₁ 𝒴₂) (C : WiretapHelperCode 𝒳₁ 𝒳₂ 𝒴₁ n M) :
    equivocationRateWTHI W C =
      let _ : MeasurableSpace (Fin M) := ⊤; let _ : MeasurableSpace (Fin n → 𝒴₂) := ⊤
      Real.logb 2 (M : ℝ) / (n : ℝ) -
        (mutualInfo (codeMessageEavesdropperPMF W C).toMeasure).toReal /
          ((n : ℝ) * Real.log 2) := by
  rcases Nat.eq_zero_or_pos n with rfl | _
  · simp [equivocationRateWTHI_def]
  · let _ : MeasurableSpace (Fin M) := ⊤; let _ : MeasurableSpace (Fin n → 𝒴₂) := ⊤
    have _ : MeasurableSingletonClass (Fin M) := ⟨fun _ ↦ trivial⟩
    have _ : MeasurableSingletonClass (Fin n → 𝒴₂) := ⟨fun _ ↦ trivial⟩
    have _ : Nonempty (Fin M) := ⟨0⟩; let ρ := codeMessageEavesdropperPMF W C
    have hent : shannonEntropyRVReal Prod.fst ρ.toMeasure = Real.log (M : ℝ) := by
      rw [shannonEntropyRVReal_def, PMF.toMeasure_map _ _ measurable_fst,
        map_fst_codeMessageEavesdropperPMF, shannonEntropyReal_toMeasure,
        (pmfShannonEntropyReal_eq_log_card_iff _).mpr rfl, Fintype.card_fin]
    have hsub := toReal_mutualInfoRV_eq_sub_condEntropyRVReal
      (P := ρ.toMeasure) measurable_fst.aemeasurable measurable_snd.aemeasurable
    rw [mutualInfoRV_def, condEntropyRVReal_def,
      show ρ.toMeasure.map (fun ω ↦ (ω.1, ω.2)) = ρ.toMeasure from Measure.map_id, hent] at hsub
    rw [equivocationRateWTHI_def]; dsimp only
    rw [show condEntropyReal ρ.toMeasure = Real.log (M : ℝ) - (mutualInfo ρ.toMeasure).toReal by
      linarith, sub_div, Real.logb, div_div, mul_comm (Real.log 2) (n : ℝ)]

/-- Every operationally achievable secrecy rate satisfies `IsAchievableSecrecyRateApprox`. -/
theorem IsAchievableSecrecyRate.isAchievableSecrecyRateApprox
    {W : DiscreteWTHI 𝒳₁ 𝒳₂ 𝒴₁ 𝒴₂} {R_s : ℝ} (h : IsAchievableSecrecyRate W R_s) :
    IsAchievableSecrecyRateApprox W R_s := by
  refine ⟨h.1, fun ε hε ↦ ?_⟩; obtain ⟨N₀, hN₀⟩ := h.2 ε hε
  refine ⟨max N₀ 1, fun n hn ↦ ?_⟩
  obtain ⟨M, hMnz, C, hMpow, herr, hequiv⟩ := hN₀ n (le_trans (le_max_left _ _) hn)
  have hlog := Real.log_le_log (Real.rpow_pos_of_pos (by norm_num) _) hMpow
  rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2)] at hlog
  have hden := mul_pos (Nat.cast_pos.mpr (le_trans (le_max_right _ _) hn))
    (Real.log_pos (by norm_num : (1 : ℝ) < 2))
  exact ⟨M, hMnz, C,
    by rw [Real.logb, div_div, mul_comm (Real.log 2), le_div_iff₀ hden]; nlinarith, herr, hequiv⟩

/-- Real-valued sum expansion of `PMF.bind` over a finite domain. -/
lemma toReal_bind_fintype {α β : Type*} [Fintype α] (p : PMF α) (K : α → PMF β)
    (b : β) : (p.bind K b).toReal = ∑ a : α, (p a).toReal * (K a b).toReal := by
  rw [PMF.bind_apply, tsum_fintype,
    ENNReal.toReal_sum fun a _ ↦ ENNReal.mul_ne_top (p.apply_ne_top a) ((K a).apply_ne_top b)]
  exact Finset.sum_congr rfl fun _ _ ↦ ENNReal.toReal_mul

/-- The set of achievable secrecy rates for any discrete WT-HI is bounded above. -/
theorem bddAbove_isAchievableSecrecyRate (W : DiscreteWTHI 𝒳₁ 𝒳₂ 𝒴₁ 𝒴₂) :
    BddAbove {R : ℝ | IsAchievableSecrecyRate W R} := by
  classical
  refine ⟨max 0 ((4 / 3 : ℝ) * Real.logb 2 (Fintype.card 𝒴₁ : ℝ) + 4 / 3), fun R hR ↦ ?_⟩
  rcases le_or_gt R 0 with hR0 | hR_pos
  · exact hR0.trans (le_max_left _ _)
  · refine le_trans ?_ (le_max_right _ _)
    rw [Set.mem_ofPred_eq, isAchievableSecrecyRate_iff] at hR
    have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
    obtain ⟨N₀, hN₀⟩ := hR.2 (1 / 4) (by norm_num)
    set n : ℕ := max N₀ ⌈1 / R + 1⌉₊ + 1
    have hn_real : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    obtain ⟨M, _, C, hMpow, herr, _⟩ := hN₀ n (by omega)
    have hM_gt1 : (2 : ℝ) < M := by
      have : 1 / R + 1 ≤ n := (Nat.le_ceil _).trans (Nat.cast_le.mpr (by omega))
      have h1 : 1 < (n : ℝ) * R := by nlinarith [mul_div_cancel₀ (1 : ℝ) hR_pos.ne']
      simpa using (Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) h1).trans_le hMpow
    have _ : Nonempty (Fin M) := ⟨0⟩
    let _ : MeasurableSpace (Fin M) := ⊤; let _ : MeasurableSpace (Fin n → 𝒴₁) := ⊤
    have _ : MeasurableSingletonClass (Fin M) := ⟨fun _ ↦ trivial⟩
    have _ : MeasurableSingletonClass (Fin n → 𝒴₁) := ⟨fun _ ↦ trivial⟩
    let Q : Fin M → PMF (Fin n → 𝒴₁) := fun w ↦ (C.encoder₁ w).bind fun x₁ ↦
      C.encoder₂.bind fun x₂ ↦ PMF.pi fun i ↦ receiverChannel W (x₁ i) (x₂ i)
    let ρ₁ := channelJointPMF (PMF.uniformFintype (Fin M)) Q
    have herr_eq : ρ₁.toMeasure.real {ω | C.decoder ω.2 ≠ ω.1} = avgBlockErrorWTHI W C := by
      rw [Measure.real, ρ₁.toMeasure_apply MeasurableSet.of_discrete, tsum_fintype,
        ENNReal.toReal_sum fun a _ ↦ ne_top_of_le_ne_top (ρ₁.apply_ne_top a)
          (Set.indicator_le_self _ _ a), Fintype.sum_prod_type, avgBlockErrorWTHI_def,
        div_eq_inv_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      have hterm : ∀ y₁, ({ω : Fin M × (Fin n → 𝒴₁) | C.decoder ω.2 ≠ ω.1}.indicator
          (fun a ↦ ρ₁ a) (w, y₁)).toReal = (M : ℝ)⁻¹ *
            if C.decoder y₁ ≠ w then (Q w y₁).toReal else 0 := fun y₁ ↦ by
        by_cases h : C.decoder y₁ ≠ w
        · rw [Set.indicator_of_mem (show (w, y₁) ∈ {ω | C.decoder ω.2 ≠ ω.1} from h)]
          simp [h, ρ₁, channelJointPMF_apply, PMF.uniformFintype_apply]
        · rw [Set.indicator_of_notMem (show (w, y₁) ∉ {ω | C.decoder ω.2 ≠ ω.1} from h)]
          simp [h]
      simp_rw [hterm, ← Finset.mul_sum, codeMessageError_def]; congr 1
      conv_rhs => enter [2, x₁]; rw [Finset.sum_comm]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y₁ _ ↦ ?_
      split_ifs <;> [simp_rw [Q, toReal_bind_fintype, Finset.mul_sum, mul_assoc]; simp]
    have hfano := condEntropyRVReal_sub_log_two_le_mul_error (X := Fin M) (Y := Fin n → 𝒴₁)
      (P := ρ₁.toMeasure) (by rw [Fintype.card_fin]; exact Nat.le_of_lt (mod_cast hM_gt1))
      measurable_fst.aemeasurable measurable_snd.aemeasurable (gHat := C.decoder)
      Measurable.of_discrete
    rw [condEntropyRVReal_def, show ρ₁.toMeasure.map (fun ω ↦ (ω.1, ω.2)) = ρ₁.toMeasure
      from Measure.map_id, Fintype.card_fin, herr_eq] at hfano
    have hr1 : avgBlockErrorWTHI W C * Real.log (M - 1) ≤ (1 / 4 : ℝ) * Real.log M :=
      (mul_le_mul_of_nonneg_right herr (Real.log_nonneg (by linarith))).trans
        (mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) (by linarith)) (by norm_num))
    have hfst_ent : shannonEntropyReal ρ₁.toMeasure.fst = Real.log M := by
      rw [Measure.fst, PMF.toMeasure_map _ _ measurable_fst, map_fst_channelJointPMF,
        shannonEntropyReal_toMeasure, (pmfShannonEntropyReal_eq_log_card_iff _).mpr rfl,
        Fintype.card_fin]
    have hsnd_le : shannonEntropyReal ρ₁.toMeasure.snd ≤ n * Real.log (Fintype.card 𝒴₁) :=
      (shannonEntropyReal_le_log_card _).trans_eq <| by
        rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow]
    have hlogM_lb : (n : ℝ) * R * Real.log 2 ≤ Real.log M := by
      simpa [Real.log_rpow (by norm_num : (0 : ℝ) < 2)] using
        Real.log_le_log (Real.rpow_pos_of_pos (by norm_num) _) hMpow
    have hdiv : (3 / 4 : ℝ) * R ≤ 1 / n + Real.logb 2 (Fintype.card 𝒴₁ : ℝ) := by
      rw [Real.logb, ← mul_le_mul_iff_left₀ (mul_pos hn_real hlog2)]
      exact (show ((3 / 4 : ℝ) * R) * ((n : ℝ) * Real.log 2) ≤ Real.log 2 +
          n * Real.log (Fintype.card 𝒴₁ : ℝ) by
        linarith [condEntropyReal_nonneg (ρ₁.toMeasure.map Prod.swap),
          shannonEntropyReal_eq_fst_add_condEntropyReal_swap ρ₁.toMeasure,
          shannonEntropyReal_eq_snd_add_condEntropyReal ρ₁.toMeasure]).trans_eq
        (by field_simp [hn_real.ne', hlog2.ne'])
    have hn_ge1 : (1 : ℝ) / n ≤ 1 := div_le_one_of_le₀ (mod_cast (by omega : 1 ≤ n)) hn_real.le
    linarith [mul_le_mul_of_nonneg_left hdiv (by norm_num : (0 : ℝ) ≤ 4 / 3),
      show (4 / 3 : ℝ) * (1 / n) ≤ 4 / 3 by nlinarith]

end Operational

section BinningAndRateSplit

variable {𝒳₁ 𝒳₂ 𝒴₁ 𝒴₂ : Type*} {n M_s M_d M₂ : ℕ}

/-- Random-binning wiretap-helper code constructed from a transmitter codebook
`c₁ : Fin M_s × Fin M_d → (Fin n → 𝒳₁)`, a helper codebook `c₂ : Fin M₂ → (Fin n → 𝒳₂)`, and
a deterministic receiver decoder `g : (Fin n → 𝒴₁) → Fin M_s`. -/
@[expose] def binningCode [NeZero M_d] [NeZero M₂]
    (c₁ : Fin M_s × Fin M_d → (Fin n → 𝒳₁)) (c₂ : Fin M₂ → (Fin n → 𝒳₂))
    (g : (Fin n → 𝒴₁) → Fin M_s) : WiretapHelperCode 𝒳₁ 𝒳₂ 𝒴₁ n M_s where
  encoder₁ w := (PMF.uniformFintype (Fin M_d)).map fun d ↦ c₁ (w, d)
  encoder₂ := (PMF.uniformFintype (Fin M₂)).map c₂
  decoder := g

/-- Encoder 1 distribution of `binningCode`. -/
@[simp, grind =] theorem binningCode_encoder₁ [NeZero M_d] [NeZero M₂]
    (c₁ : Fin M_s × Fin M_d → (Fin n → 𝒳₁)) (c₂ : Fin M₂ → (Fin n → 𝒳₂))
    (g : (Fin n → 𝒴₁) → Fin M_s) (w : Fin M_s) : (binningCode c₁ c₂ g).encoder₁ w =
      (PMF.uniformFintype (Fin M_d)).map fun d ↦ c₁ (w, d) := rfl

/-- Encoder 2 distribution of `binningCode`. -/
@[simp, grind =] theorem binningCode_encoder₂ [NeZero M_d] [NeZero M₂]
    (c₁ : Fin M_s × Fin M_d → (Fin n → 𝒳₁)) (c₂ : Fin M₂ → (Fin n → 𝒳₂))
    (g : (Fin n → 𝒴₁) → Fin M_s) :
    (binningCode c₁ c₂ g).encoder₂ = (PMF.uniformFintype (Fin M₂)).map c₂ := rfl

/-- Decoder of `binningCode`. -/
@[simp, grind =] theorem binningCode_decoder [NeZero M_d] [NeZero M₂]
    (c₁ : Fin M_s × Fin M_d → (Fin n → 𝒳₁)) (c₂ : Fin M₂ → (Fin n → 𝒳₂))
    (g : (Fin n → 𝒴₁) → Fin M_s) : (binningCode c₁ c₂ g).decoder = g := rfl

/-- Joint distribution of `((W, (D, K)), Y₂^n)` induced by the binning codebooks `(c₁, c₂)`
and uniform independent indices `(W, D, K)`. -/
def binningJointPMF [NeZero M_s] [NeZero M_d] [NeZero M₂]
    (W : DiscreteWTHI 𝒳₁ 𝒳₂ 𝒴₁ 𝒴₂) (c₁ : Fin M_s × Fin M_d → (Fin n → 𝒳₁))
    (c₂ : Fin M₂ → (Fin n → 𝒳₂)) : PMF ((Fin M_s × (Fin M_d × Fin M₂)) × (Fin n → 𝒴₂)) :=
  (PMF.uniformFintype (Fin M_s)).bind fun w ↦ (PMF.uniformFintype (Fin M_d)).bind fun d ↦
    (PMF.uniformFintype (Fin M₂)).bind fun k ↦
      (PMF.pi fun i ↦ eavesdropperChannel W (c₁ (w, d) i) (c₂ k i)).map fun y₂ ↦
        ((w, (d, k)), y₂)

/-- Definitional unfolding of `binningJointPMF`. -/
theorem binningJointPMF_def [NeZero M_s] [NeZero M_d] [NeZero M₂]
    (W : DiscreteWTHI 𝒳₁ 𝒳₂ 𝒴₁ 𝒴₂) (c₁ : Fin M_s × Fin M_d → (Fin n → 𝒳₁))
    (c₂ : Fin M₂ → (Fin n → 𝒳₂)) :
    binningJointPMF W c₁ c₂ = (PMF.uniformFintype (Fin M_s)).bind fun w ↦
      (PMF.uniformFintype (Fin M_d)).bind fun d ↦ (PMF.uniformFintype (Fin M₂)).bind fun k ↦
        (PMF.pi fun i ↦ eavesdropperChannel W (c₁ (w, d) i) (c₂ k i)).map fun y₂ ↦
          ((w, (d, k)), y₂) := by rfl

private lemma map_binningJointPMF_eq [NeZero M_s] [NeZero M_d] [NeZero M₂]
    (W : DiscreteWTHI 𝒳₁ 𝒳₂ 𝒴₁ 𝒴₂) (c₁ : Fin M_s × Fin M_d → (Fin n → 𝒳₁))
    (c₂ : Fin M₂ → (Fin n → 𝒳₂)) (g : (Fin n → 𝒴₁) → Fin M_s) :
    (binningJointPMF W c₁ c₂).map (fun z ↦ (z.1.1, z.2)) =
      codeMessageEavesdropperPMF W (binningCode c₁ c₂ g) := by
  rw [binningJointPMF_def, codeMessageEavesdropperPMF_def, PMF.map_bind]; congr 1; funext w
  rw [binningCode_encoder₁, binningCode_encoder₂, PMF.bind_map, PMF.map_bind]; congr 1; funext d
  dsimp only [Function.comp_apply]; rw [PMF.bind_map, PMF.map_bind]; congr 1; funext k
  rw [PMF.map_comp]; rfl

private lemma map_fst_binningJointPMF [NeZero M_s] [NeZero M_d] [NeZero M₂]
    (W : DiscreteWTHI 𝒳₁ 𝒳₂ 𝒴₁ 𝒴₂) (c₁ : Fin M_s × Fin M_d → (Fin n → 𝒳₁))
    (c₂ : Fin M₂ → (Fin n → 𝒳₂)) :
    (binningJointPMF W c₁ c₂).map Prod.fst =
      PMF.uniformFintype (Fin M_s × (Fin M_d × Fin M₂)) := by
  rw [binningJointPMF_def, PMF.map_bind]; ext ⟨w, d, k⟩
  simp_rw [PMF.map_bind, PMF.map_comp,
    show ∀ w' d' k', (PMF.pi fun i ↦ eavesdropperChannel W (c₁ (w', d') i) (c₂ k' i)).map
      (Prod.fst ∘ fun y₂ ↦ ((w', (d', k')), y₂)) = PMF.pure (w', (d', k')) from fun _ _ _ ↦
        PMF.map_const _ _, PMF.bind_apply]
  rw [tsum_eq_single w fun w' hw ↦ by simp [PMF.pure_apply, Prod.ext_iff, hw.symm],
    tsum_eq_single d fun d' hd ↦ by simp [PMF.pure_apply, Prod.ext_iff, hd.symm],
    tsum_eq_single k fun k' hk ↦ by simp [PMF.pure_apply, Prod.ext_iff, hk.symm]]
  simp [PMF.uniformFintype_apply, ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr (NeZero.ne _)))
    (Or.inl (ENNReal.natCast_ne_top _))]

/-- **Remark 1 (`IASC_v10.tex:321-328`) rate-splitting identity**: splitting total codebook size
`M₁ = M_s * M_d` into confidential message size `M_s` (`R_{1,s}`) and confusion redundancy
`M_d` (`R_{1,d}`) gives `R₁ - R_{1,d} = R_{1,s}` and decomposes the eavesdropper equivocation rate
of `binningCode c₁ c₂ g` as `R₁ - R_{1,d} - I(W; Y₂^n) / (n log 2)`. -/
theorem rateSplit_add_cancel [Fintype 𝒴₂] [NeZero M_s] [NeZero M_d] [NeZero M₂]
    (W : DiscreteWTHI 𝒳₁ 𝒳₂ 𝒴₁ 𝒴₂) (c₁ : Fin M_s × Fin M_d → (Fin n → 𝒳₁))
    (c₂ : Fin M₂ → (Fin n → 𝒳₂)) (g : (Fin n → 𝒴₁) → Fin M_s) :
    Real.logb 2 ((M_s * M_d : ℕ) : ℝ) / (n : ℝ) - Real.logb 2 (M_d : ℝ) / (n : ℝ) =
        Real.logb 2 (M_s : ℝ) / (n : ℝ) ∧
      equivocationRateWTHI W (binningCode c₁ c₂ g) =
        let _ : MeasurableSpace (Fin M_s) := ⊤; let _ : MeasurableSpace (Fin n → 𝒴₂) := ⊤
        Real.logb 2 ((M_s * M_d : ℕ) : ℝ) / (n : ℝ) - Real.logb 2 (M_d : ℝ) / (n : ℝ) -
          (mutualInfo (codeMessageEavesdropperPMF W (binningCode c₁ c₂ g)).toMeasure).toReal /
            ((n : ℝ) * Real.log 2) := by
  have hsplit : Real.logb 2 ((M_s * M_d : ℕ) : ℝ) / (n : ℝ) - Real.logb 2 (M_d : ℝ) / (n : ℝ) =
      Real.logb 2 (M_s : ℝ) / (n : ℝ) := by
    rw [Nat.cast_mul, Real.logb_mul (Nat.cast_pos.mpr (NeZero.pos M_s)).ne'
      (Nat.cast_pos.mpr (NeZero.pos M_d)).ne', add_div, add_sub_cancel_right]
  exact ⟨hsplit, hsplit ▸ equivocationRateWTHI_eq_logb_sub_mutualInfo W _⟩

private lemma rateSplit_chain_aux {Ω A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    [MeasurableSingletonClass A] [MeasurableSingletonClass B] [MeasurableSingletonClass C]
    (P : Measure Ω) [IsProbabilityMeasure P] (U : Ω → A) (V : Ω → B) (Y : Ω → C)
    (hU : Measurable U) (hV : Measurable V) (hY : Measurable Y) :
    (mutualInfoRV U Y P).toReal =
        (mutualInfoRV (fun z ↦ (U z, V z)) Y P).toReal - condMutualInfoRVReal V Y U P ∧
      condEntropyRVReal U Y P = shannonEntropyRVReal (fun z ↦ (U z, V z)) P -
        ((mutualInfoRV (fun z ↦ (U z, V z)) Y P).toReal +
          condEntropyRVReal V (fun z ↦ (U z, Y z)) P) := by
  have hswap : condEntropyRVReal V (fun z ↦ (Y z, U z)) P =
      condEntropyRVReal V (fun z ↦ (U z, Y z)) P := by
    change condEntropyRVReal V (MeasurableEquiv.prodComm ∘ fun z ↦ (U z, Y z)) P = _
    exact condEntropyRVReal_comp_equiv_right MeasurableEquiv.prodComm
      hV.aemeasurable (hU.prodMk hY).aemeasurable
  have hcomm : condEntropyRVReal (fun z ↦ (U z, V z)) Y P =
      condEntropyRVReal (fun z ↦ (V z, U z)) Y P := by
    change _ = condEntropyRVReal (MeasurableEquiv.prodComm ∘ fun z ↦ (U z, V z)) Y P
    exact (condEntropyRVReal_comp_equiv_left MeasurableEquiv.prodComm
      (hU.prodMk hV).aemeasurable hY.aemeasurable).symm
  have hmiU :=
    toReal_mutualInfoRV_eq_sub_condEntropyRVReal hU.aemeasurable hY.aemeasurable (P := P)
  have hmiUV := toReal_mutualInfoRV_eq_sub_condEntropyRVReal
    (hU.prodMk hV).aemeasurable hY.aemeasurable (P := P)
  have htop := shannonEntropyRVReal_prod_eq_left hU.aemeasurable hV.aemeasurable (P := P)
  have hcond :=
    condEntropyRVReal_prod_left hV.aemeasurable hU.aemeasurable hY.aemeasurable (P := P)
  have hcmi :=
    condMutualInfoRVReal_eq_cond_sub hV.aemeasurable hY.aemeasurable hU.aemeasurable (P := P)
  exact ⟨by rw [hmiU, hmiUV, hcomm, hcond, htop, hcmi, hswap]; ring,
    by rw [hmiUV, hcomm, hcond]; ring⟩

/-- **Remark 1 (`IASC_v10.tex:321-328`) information-theoretic equivocation decomposition**:
under the joint law `P = (binningJointPMF W c₁ c₂).toMeasure` of `(W, (D, K), Y₂^n)`,
`I(W; Y₂^n) = I(W, D, K; Y₂^n) - I(D, K; Y₂^n | W)` and
`equivocationRateWTHI W (binningCode c₁ c₂ g) =`
`R₁ + R₂ - (I(W, D, K; Y₂^n) + H(D, K | W, Y₂^n)) / (n log 2) ≤ R_{1,s}`. -/
theorem rateSplit_secrecy_bound [Fintype 𝒴₂] [NeZero M_s] [NeZero M_d] [NeZero M₂]
    (hn : 1 ≤ n) (W : DiscreteWTHI 𝒳₁ 𝒳₂ 𝒴₁ 𝒴₂)
    (c₁ : Fin M_s × Fin M_d → (Fin n → 𝒳₁)) (c₂ : Fin M₂ → (Fin n → 𝒳₂))
    (g : (Fin n → 𝒴₁) → Fin M_s) :
    let _ : MeasurableSpace (Fin M_s) := ⊤; let _ : MeasurableSpace (Fin M_d × Fin M₂) := ⊤
    let _ : MeasurableSpace (Fin n → 𝒴₂) := ⊤
    let P : Measure ((Fin M_s × (Fin M_d × Fin M₂)) × (Fin n → 𝒴₂)) :=
      (binningJointPMF W c₁ c₂).toMeasure
    let Wrv : (Fin M_s × (Fin M_d × Fin M₂)) × (Fin n → 𝒴₂) → Fin M_s := fun z ↦ z.1.1
    let DKrv : (Fin M_s × (Fin M_d × Fin M₂)) × (Fin n → 𝒴₂) → Fin M_d × Fin M₂ := fun z ↦ z.1.2
    let Y₂rv : (Fin M_s × (Fin M_d × Fin M₂)) × (Fin n → 𝒴₂) → (Fin n → 𝒴₂) := fun z ↦ z.2
    (mutualInfoRV Wrv Y₂rv P).toReal =
        (mutualInfoRV (fun z ↦ (Wrv z, DKrv z)) Y₂rv P).toReal -
          condMutualInfoRVReal DKrv Y₂rv Wrv P ∧
      equivocationRateWTHI W (binningCode c₁ c₂ g) =
        Real.logb 2 ((M_s * M_d : ℕ) : ℝ) / (n : ℝ) + Real.logb 2 (M₂ : ℝ) / (n : ℝ) -
          ((mutualInfoRV (fun z ↦ (Wrv z, DKrv z)) Y₂rv P).toReal +
            condEntropyRVReal DKrv (fun z ↦ (Wrv z, Y₂rv z)) P) / ((n : ℝ) * Real.log 2) ∧
      equivocationRateWTHI W (binningCode c₁ c₂ g) ≤ Real.logb 2 (M_s : ℝ) / (n : ℝ) := by
  intro _ _ _ P Wrv DKrv Y₂rv
  have _ : MeasurableSingletonClass (Fin M_s) := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass (Fin M_d × Fin M₂) := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass (Fin n → 𝒴₂) := ⟨fun _ ↦ trivial⟩
  have _ : Nonempty (Fin M_s) := ⟨0⟩; have _ : Nonempty (Fin M_d) := ⟨0⟩
  have _ : Nonempty (Fin M₂) := ⟨0⟩
  have _ : IsProbabilityMeasure P := PMF.toMeasure.isProbabilityMeasure _
  obtain ⟨hmi_id, hcond_id⟩ := rateSplit_chain_aux P Wrv DKrv Y₂rv
    Measurable.of_discrete Measurable.of_discrete Measurable.of_discrete
  have hH_WDK : shannonEntropyRVReal (fun z ↦ (Wrv z, DKrv z)) P =
      Real.log ((M_s * M_d : ℕ) : ℝ) + Real.log (M₂ : ℝ) := by
    rw [shannonEntropyRVReal_def, PMF.toMeasure_map _ _ measurable_fst, map_fst_binningJointPMF,
      shannonEntropyReal_toMeasure, (pmfShannonEntropyReal_eq_log_card_iff _).mpr rfl,
      Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
    push_cast; rw [← mul_assoc, Real.log_mul (mul_pos (Nat.cast_pos.mpr (NeZero.pos M_s))
      (Nat.cast_pos.mpr (NeZero.pos M_d))).ne' (Nat.cast_pos.mpr (NeZero.pos M₂)).ne']
  have hcond_eq : condEntropyRVReal Wrv Y₂rv P =
      let _ : MeasurableSpace (Fin M_s) := ⊤; let _ : MeasurableSpace (Fin n → 𝒴₂) := ⊤
      condEntropyReal (codeMessageEavesdropperPMF W (binningCode c₁ c₂ g)).toMeasure := by
    rw [condEntropyRVReal_def, show P.map (fun ω ↦ (Wrv ω, Y₂rv ω)) =
        (binningJointPMF W c₁ c₂).toMeasure.map (fun z ↦ (z.1.1, z.2)) from rfl,
      PMF.toMeasure_map _ _ Measurable.of_discrete, map_binningJointPMF_eq]
  refine ⟨hmi_id, ?_, ?_⟩
  · rw [equivocationRateWTHI_def]; dsimp only
    rw [← hcond_eq, hcond_id, hH_WDK, sub_div, add_div, Real.logb, Real.logb, div_div, div_div,
      mul_comm (Real.log 2) (n : ℝ)]
  · rw [equivocationRateWTHI_eq_logb_sub_mutualInfo]
    exact sub_le_self _ (div_nonneg ENNReal.toReal_nonneg
      (mul_pos (Nat.cast_pos.mpr hn) (Real.log_pos (by norm_num))).le)

end BinningAndRateSplit

end WeakRateAndRemark1

/-! ### Product-law moments, threshold Chebyshev bounds, and Jensen soft covering -/

section ProductMomentsAndSoftCovering

/-- Product-input averaging of a product channel equals the product of averaged single-letter
channels. -/
lemma sum_pi_mul_pi_channel {α β : Type*} [Fintype α] {n : ℕ}
    (p : PMF α) (K : Fin n → α → PMF β) (y : Fin n → β) :
    (∑ x : Fin n → α, (PMF.pi (fun _ : Fin n ↦ p) x).toReal *
      (PMF.pi (fun i ↦ K i (x i)) y).toReal) =
      (PMF.pi (fun i ↦ p.bind fun a ↦ K i a) y).toReal := by
  simp_rw [PMF.pi_apply, ENNReal.toReal_prod, ← Finset.prod_mul_distrib,
    ← Fintype.prod_sum fun (i : Fin n) (a : α) ↦ (p a).toReal * (K i a (y i)).toReal]
  exact Finset.prod_congr rfl fun i _ ↦ (toReal_bind_fintype p (K i) (y i)).symm

/-- Output distribution of the marginalized channel from `𝒳₁` under `(pA, pB)` equals the
product-input channel output distribution. -/
lemma prodChannel_outputPMF_left {A B C : Type*} [Finite A] [Finite B]
    (pA : PMF A) (pB : PMF B) (K : A → B → PMF C) :
    channelOutputPMF pA (fun a ↦ pB.bind fun b ↦ K a b) =
      channelOutputPMF (prodInputPMF pA pB) (fun z ↦ K z.1 z.2) := by
  let _ := Fintype.ofFinite A; let _ := Fintype.ofFinite B; ext c
  simp only [channelOutputPMF_apply_fintype, Fintype.sum_prod_type, prodInputPMF_apply,
    PMF.bind_apply, tsum_fintype, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ (mul_assoc _ _ _).symm

/-- Output distribution of the marginalized channel from `𝒳₂` under `(pA, pB)` equals the
product-input channel output distribution. -/
lemma prodChannel_outputPMF_right {A B C : Type*} [Finite A] [Finite B]
    (pA : PMF A) (pB : PMF B) (K : A → B → PMF C) :
    channelOutputPMF pB (fun b ↦ pA.bind fun a ↦ K a b) =
      channelOutputPMF (prodInputPMF pA pB) (fun z ↦ K z.1 z.2) := by
  let _ := Fintype.ofFinite A; let _ := Fintype.ofFinite B; ext c
  simp only [channelOutputPMF_apply_fintype, Fintype.sum_prod_type, prodInputPMF_apply,
    PMF.bind_apply, tsum_fintype, Finset.mul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
    rw [mul_left_comm, mul_assoc]

private lemma pos_of_prod_pos' {ι : Type*} [Fintype ι] {u : ι → ℝ} (hu : ∀ j, 0 ≤ u j)
    (hprod : 0 < ∏ j : ι, u j) (i : ι) : 0 < u i :=
  lt_of_le_of_ne (hu i) (Ne.symm fun h0 ↦ hprod.ne' (Finset.prod_eq_zero (Finset.mem_univ i) h0))

private lemma pi_channel_pos_and_ratio_le {α β : Type*} [Finite α] {n : ℕ}
    {p : PMF α} {p_min : ℝ} (hp_pos : 0 < p_min)
    (hp_min : ∀ a, 0 < (p a).toReal → p_min ≤ (p a).toReal) (K : Fin n → α → PMF β)
    (x : Fin n → α) (y : Fin n → β)
    (hpos : 0 < (PMF.pi (fun _ : Fin n ↦ p) x).toReal *
      (PMF.pi (fun i ↦ K i (x i)) y).toReal) :
    0 < (PMF.pi (fun i ↦ p.bind fun a ↦ K i a) y).toReal ∧
      (PMF.pi (fun i ↦ K i (x i)) y).toReal /
        (PMF.pi (fun i ↦ p.bind fun a ↦ K i a) y).toReal ≤ (p_min⁻¹) ^ n := by
  classical
  let _ := Fintype.ofFinite α
  have hQ : 0 < (PMF.pi (fun i ↦ p.bind fun a ↦ K i a) y).toReal :=
    (sum_pi_mul_pi_channel p K y) ▸ lt_of_lt_of_le hpos (Finset.single_le_sum (f := fun x' ↦
      (PMF.pi (fun _ : Fin n ↦ p) x').toReal * (PMF.pi (fun i ↦ K i (x' i)) y).toReal)
      (fun _ _ ↦ by positivity) (Finset.mem_univ x))
  have hx := pos_of_mul_pos_left hpos ENNReal.toReal_nonneg
  rw [PMF.pi_apply, ENNReal.toReal_prod] at hx
  refine ⟨hQ, (div_le_iff₀ hQ).mpr ?_⟩
  rw [PMF.pi_apply, PMF.pi_apply, ENNReal.toReal_prod, ENNReal.toReal_prod]
  refine (Finset.prod_le_prod₀ (fun _ _ ↦ ENNReal.toReal_nonneg) fun i _ ↦
    (le_inv_mul_iff₀ hp_pos).mpr <| (mul_le_mul_of_nonneg_right
      (hp_min (x i) (pos_of_prod_pos' (fun _ ↦ ENNReal.toReal_nonneg) hx i))
      ENNReal.toReal_nonneg).trans <| (toReal_bind_fintype p (K i) (y i)) ▸
        Finset.single_le_sum (f := fun a ↦ (p a).toReal * (K i a (y i)).toReal)
          (fun _ _ ↦ by positivity) (Finset.mem_univ (x i))).trans_eq ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private lemma piSplit_toReal' {ι α : Type*} [Fintype ι] [DecidableEq ι] (μ : PMF α) (i : ι)
    (a : α) (rest : {k // k ≠ i} → α) :
    (PMF.pi (fun _ : ι ↦ μ) ((Equiv.piSplitAt i (fun _ ↦ α)).symm (a, rest))).toReal =
      (μ a).toReal * (PMF.pi (fun _ : {k // k ≠ i} ↦ μ) rest).toReal := by
  let eqv := (Equiv.piSplitAt i (fun _ ↦ α)).symm
  rw [PMF.pi_apply, PMF.pi_apply, ENNReal.toReal_prod, ENNReal.toReal_prod,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    show eqv (a, rest) i = a by simp [eqv], ← Finset.prod_coe_sort (Finset.univ.erase i)]
  let esub : ↥(Finset.univ.erase i) ≃ {k : ι // k ≠ i} :=
    ⟨fun k ↦ ⟨k.1, (Finset.mem_erase.mp k.2).1⟩,
      fun k ↦ ⟨k.1, Finset.mem_erase.mpr ⟨k.2, Finset.mem_univ _⟩⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [← esub.symm.prod_comp]; exact congrArg _ (Finset.prod_congr rfl fun k _ ↦ by
    change (μ (eqv (a, rest) k.1)).toReal = (μ (rest k)).toReal; simp [eqv, k.2])

/-- Marginal evaluation expectation over an i.i.d. product PMF. -/
lemma sum_pi_eval_mul' {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    (μ : PMF α) (g : α → ℝ) (i : ι) :
    (∑ w : ι → α, (PMF.pi (fun _ : ι ↦ μ) w).toReal * g (w i)) = ∑ a : α, (μ a).toReal * g a := by
  let eqv := (Equiv.piSplitAt i (fun _ ↦ α)).symm; rw [← eqv.sum_comp, Fintype.sum_prod_type]
  simp_rw [show ∀ a r, (PMF.pi (fun _ : ι ↦ μ) (eqv (a, r))).toReal * g (eqv (a, r) i) =
      ((μ a).toReal * g a) * (PMF.pi (fun _ : {k : ι // k ≠ i} ↦ μ) r).toReal from fun a r ↦ by
    rw [show eqv (a, r) i = a by simp [eqv], piSplit_toReal' μ i a r]; ring,
    ← Finset.mul_sum, (PMF.pi (fun _ : {k : ι // k ≠ i} ↦ μ)).sum_toReal_eq_one, mul_one]

/-- Pairwise evaluation expectation at two distinct coordinates of an i.i.d. product PMF. -/
lemma sum_pi_pair_mul' {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    (μ : PMF α) {m m' : ι} (hne : m' ≠ m) (G : α → α → ℝ) :
    (∑ c : ι → α, (PMF.pi (fun _ : ι ↦ μ) c).toReal * G (c m) (c m')) =
      ∑ a : α, ∑ b : α, (μ a).toReal * (μ b).toReal * G a b := by
  let eqv1 := (Equiv.piSplitAt m (fun _ : ι ↦ α)).symm; let j₀ : {j : ι // j ≠ m} := ⟨m', hne⟩
  rw [← eqv1.sum_comp, Fintype.sum_prod_type]
  simp_rw [show ∀ a r, (PMF.pi (fun _ : ι ↦ μ) (eqv1 (a, r))).toReal *
      G (eqv1 (a, r) m) (eqv1 (a, r) m') =
      (μ a).toReal * ((PMF.pi (fun _ : {j // j ≠ m} ↦ μ) r).toReal * G a (r j₀)) from fun a r ↦ by
    rw [show eqv1 (a, r) m = a by simp [eqv1],
      show eqv1 (a, r) m' = r j₀ by simp [eqv1, j₀, hne], piSplit_toReal' μ m a r]; ring,
    ← Finset.mul_sum, sum_pi_eval_mul' μ _ j₀, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma channelUpperThresholdSet_prob_le_chebyshev {X Y : Type*} [Fintype X] [Fintype Y]
    {n : ℕ} (hn : 1 ≤ n) (p : PMF X) (W : DiscreteChannel X Y) {δ : ℝ} (hδ : 0 < δ) :
    (∑ z : (Fin n → X) × (Fin n → Y),
      (channelThresholdSet n p W ((n : ℝ) * (channelMutualInfo p W + δ))).indicator
        (fun z ↦ (channelJointPMF (PMF.pi fun _ : Fin n ↦ p) (dmcExtend n W) z).toReal) z) ≤
      channelInfoVariance p W / ((n : ℝ) * δ ^ 2) := by
  set τ := (n : ℝ) * (channelMutualInfo p W + δ)
  set J := channelJointPMF (PMF.pi fun _ : Fin n ↦ p) (dmcExtend n W)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpt : ∀ z : (Fin n → X) × (Fin n → Y),
      (channelThresholdSet n p W τ).indicator (fun z ↦ (J z).toReal) z * ((n : ℝ) * δ) ^ 2 ≤
        (J z).toReal * (blockInfoDensity n p W z.1 z.2 - (n : ℝ) * channelMutualInfo p W) ^ 2 := by
    rintro ⟨x, y⟩; by_cases hm : (x, y) ∈ channelThresholdSet n p W τ
    · rw [Set.indicator_of_mem hm]
      rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := J (x, y))) with hJ0 | hJ_pos
      · simp [← hJ0]
      · have hprod :
            0 < (∏ j : Fin n, (p (x j)).toReal) * (∏ j : Fin n, (W (x j) (y j)).toReal) := by
          simpa [J, channelJointPMF_apply, PMF.pi_apply, dmcExtend_apply, ENNReal.toReal_mul,
            ENNReal.toReal_prod] using hJ_pos
        have hp := pos_of_prod_pos' (fun _ ↦ ENNReal.toReal_nonneg) (pos_of_mul_pos_left hprod
          (Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg))
        have hw := pos_of_prod_pos' (fun _ ↦ ENNReal.toReal_nonneg) (pos_of_mul_pos_right hprod
          (Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg))
        have hq : ∀ i, 0 < (channelOutputPMF p W (y i)).toReal := fun i ↦
          (toReal_channelOutputPMF_apply p W (y i)) ▸ lt_of_lt_of_le (mul_pos (hp i) (hw i))
            (Finset.single_le_sum (f := fun x' ↦ (p x').toReal * (W x' (y i)).toReal)
              (fun _ _ ↦ by positivity) (Finset.mem_univ (x i)))
        have hqn : 0 < (PMF.pi (fun _ : Fin n ↦ channelOutputPMF p W) y).toReal := by
          rw [PMF.pi_apply, ENNReal.toReal_prod]; exact Finset.prod_pos fun i _ ↦ hq i
        have hbid : blockInfoDensity n p W x y = Real.logb 2 ((dmcExtend n W x y).toReal /
            (PMF.pi (fun _ : Fin n ↦ channelOutputPMF p W) y).toReal) := by
          rw [dmcExtend_apply, PMF.pi_apply, PMF.pi_apply, ENNReal.toReal_prod,
            ENNReal.toReal_prod, ← Finset.prod_div_distrib, Real.logb,
            Real.log_prod fun i _ ↦ (div_pos (hw i) (hq i)).ne', Finset.sum_div,
            blockInfoDensity_def]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [channelInfoDensity_def, Real.logb]
        have hlog := Real.log_lt_log (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) τ)
          ((lt_div_iff₀ hqn).mpr (mem_channelThresholdSet_iff.mp hm))
        rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2)] at hlog
        have hgt : τ < blockInfoDensity n p W x y := by
          rw [hbid, Real.logb]; exact (lt_div_iff₀ hlog2).mpr hlog
        have hdiff :
            (n : ℝ) * δ ≤ blockInfoDensity n p W x y - (n : ℝ) * channelMutualInfo p W := by
          dsimp [τ] at hgt; linarith
        exact mul_le_mul_of_nonneg_left
          (by nlinarith [mul_self_le_mul_self (mul_pos hn_pos hδ).le hdiff]) hJ_pos.le
    · rw [Set.indicator_of_notMem hm, zero_mul]; positivity
  have hsum := (Finset.sum_le_sum fun z _ ↦ hpt z).trans_eq
    (sum_channelJointPMF_pi_mul_blockInfoDensity_sub_sq n p W)
  rw [← Finset.sum_mul] at hsum; rw [le_div_iff₀ (mul_pos hn_pos (sq_pos_of_pos hδ))]; nlinarith

private lemma condChannel_output_and_mutualInfo {𝒳₁ 𝒳₂ 𝒴 : Type*}
    [Fintype 𝒳₁] [Fintype 𝒳₂] [Fintype 𝒴] (p₁ : PMF 𝒳₁) (p₂ : PMF 𝒳₂)
    (Wxy : 𝒳₁ → 𝒳₂ → PMF 𝒴) :
    let Wt : DiscreteChannel 𝒳₁ (𝒳₂ × 𝒴) :=
      fun x₁ ↦ p₂.bind fun x₂ ↦ (Wxy x₁ x₂).map (Prod.mk x₂)
    (∀ x₁ x₂ y, Wt x₁ (x₂, y) = p₂ x₂ * Wxy x₁ x₂ y) ∧
    (∀ x₂ y, channelOutputPMF p₁ Wt (x₂, y) =
      p₂ x₂ * channelOutputPMF p₁ (fun x₁ ↦ Wxy x₁ x₂) y) ∧
    channelMutualInfo p₁ Wt =
      ∑ x₂ : 𝒳₂, (p₂ x₂).toReal * channelMutualInfo p₁ (fun x₁ ↦ Wxy x₁ x₂) := by
  classical
  intro Wt
  have h1 : ∀ x₁ x₂ y, Wt x₁ (x₂, y) = p₂ x₂ * Wxy x₁ x₂ y := fun x₁ x₂ y ↦ by
    dsimp [Wt]; rw [tsum_eq_single x₂]
    · rw [PMF.map_apply, tsum_eq_single y] <;> simp +contextual [Prod.ext_iff, eq_comm]
    · exact fun _ hx ↦ by simp [PMF.map_apply, Prod.ext_iff, hx.symm]
  have h2 : ∀ x₂ y, channelOutputPMF p₁ Wt (x₂, y) =
      p₂ x₂ * channelOutputPMF p₁ (fun x₁ ↦ Wxy x₁ x₂) y := fun x₂ y ↦ by
    simp only [channelOutputPMF_apply_fintype, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x₁ _ ↦ by rw [h1 x₁ x₂ y]; ring
  refine ⟨h1, h2, ?_⟩; rw [channelMutualInfo_eq_sum]; simp_rw [Fintype.sum_prod_type]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x₂ _ ↦ ?_
  rw [channelMutualInfo_eq_sum, Finset.mul_sum]; simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x₁ _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  rw [h1 x₁ x₂ y, h2 x₂ y, ENNReal.toReal_mul, ENNReal.toReal_mul]
  rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := p₂ x₂)) with hp2 | hp2_pos
  · simp [← hp2]
  · rw [mul_div_mul_left _ _ hp2_pos.ne']; ring

private lemma golden_formula_discreteKLDiv {β : Type*} [Fintype β] {M_s : ℕ} (hMs : 0 < M_s)
    (Q : Fin M_s → β → ℝ) (R : β → ℝ) (hQ0 : ∀ w y, 0 ≤ Q w y) (hQ1 : ∀ w, ∑ y, Q w y = 1)
    (hR0 : ∀ y, 0 ≤ R y) (hR1 : ∑ y, R y = 1) (hsupp : ∀ w y, R y = 0 → Q w y = 0) :
    let Q_bar : β → ℝ := fun y ↦ (M_s : ℝ)⁻¹ * ∑ w : Fin M_s, Q w y
    (M_s : ℝ)⁻¹ * ∑ w : Fin M_s, discreteKLDiv (Q w) Q_bar ≤
      (M_s : ℝ)⁻¹ * ∑ w : Fin M_s, discreteKLDiv (Q w) R := by
  intro Q_bar; have hMs_pos : (0 : ℝ) < M_s := Nat.cast_pos.mpr hMs
  have hQb1 : ∑ y, Q_bar y = 1 := by
    dsimp [Q_bar]; rw [← Finset.mul_sum, Finset.sum_comm]
    simp_rw [hQ1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    exact inv_mul_cancel₀ hMs_pos.ne'
  have hkl_nn := discreteKLDiv_nonneg (fun y ↦ mul_nonneg (inv_nonneg.mpr hMs_pos.le)
    (Finset.sum_nonneg fun w _ ↦ hQ0 w y)) hR0 hQb1 hR1 fun y hy ↦ by
      change (M_s : ℝ)⁻¹ * ∑ w : Fin M_s, Q w y = 0
      rw [Finset.sum_eq_zero fun w _ ↦ hsupp w y hy, mul_zero]
  have hdiff : (M_s : ℝ)⁻¹ * ∑ w : Fin M_s, discreteKLDiv (Q w) R -
      (M_s : ℝ)⁻¹ * ∑ w : Fin M_s, discreteKLDiv (Q w) Q_bar = discreteKLDiv Q_bar R := by
    simp_rw [discreteKLDiv_eq_sum]; rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
    simp_rw [← Finset.sum_sub_distrib, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ ?_; rw [← Finset.mul_sum]
    have hy : (∑ w : Fin M_s, (Q w y * Real.log (Q w y / R y) -
          Q w y * Real.log (Q w y / Q_bar y))) =
        (∑ w : Fin M_s, Q w y) * Real.log (Q_bar y / R y) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun w _ ↦ ?_
      rcases eq_or_lt_of_le (hQ0 w y) with h0 | hpos
      · simp [← h0]
      · have hR_pos := lt_of_le_of_ne (hR0 y) (Ne.symm fun h ↦ hpos.ne' (hsupp w y h))
        have hQb_pos : 0 < Q_bar y := mul_pos (inv_pos.mpr hMs_pos) (lt_of_lt_of_le hpos
          (Finset.single_le_sum (fun w' _ ↦ hQ0 w' y) (Finset.mem_univ w)))
        rw [Real.log_div hpos.ne' hR_pos.ne', Real.log_div hpos.ne' hQb_pos.ne',
          Real.log_div hQb_pos.ne' hR_pos.ne']; ring
    rw [hy, ← mul_assoc]
  linarith

/-- Positive minimum probability mass on the support of a `PMF` over a finite type. -/
lemma min_support_pos {α : Type*} [Finite α] (p : PMF α) :
    ∃ m : ℝ, 0 < m ∧ m ≤ 1 ∧ ∀ x : α, 0 < (p x).toReal → m ≤ (p x).toReal := by
  classical
  let _ := Fintype.ofFinite α; obtain ⟨x₀, hx₀⟩ := p.support_nonempty
  let S : Finset α := Finset.univ.filter fun x : α ↦ 0 < (p x).toReal
  have hx₀_mem : x₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ x₀,
    ENNReal.toReal_pos ((p.mem_support_iff x₀).mp hx₀) (p.apply_ne_top x₀)⟩
  exact ⟨S.inf' ⟨x₀, hx₀_mem⟩ (fun x ↦ (p x).toReal),
    (Finset.lt_inf'_iff ⟨x₀, hx₀_mem⟩).mpr fun _ hx ↦ (Finset.mem_filter.mp hx).2,
    (Finset.inf'_le _ hx₀_mem).trans (ENNReal.toReal_mono ENNReal.one_ne_top (p.coe_le_one x₀)),
    fun x hx ↦ Finset.inf'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩)⟩

private lemma mutualInfo_binningCode_le_klDiv {𝒳₁ 𝒳₂ 𝒴₁ 𝒴₂ : Type*} [Fintype 𝒴₂]
    (W : DiscreteWTHI 𝒳₁ 𝒳₂ 𝒴₁ 𝒴₂) {n M_s M_d M₂ : ℕ}
    (hMs : 0 < M_s) (hMd : 0 < M_d) (hM2 : 0 < M₂)
    (c₁ : Fin M_s × Fin M_d → (Fin n → 𝒳₁)) (c₂ : Fin M₂ → (Fin n → 𝒳₂))
    (g : (Fin n → 𝒴₁) → Fin M_s) (R : (Fin n → 𝒴₂) → ℝ)
    (hR0 : ∀ y₂, 0 ≤ R y₂) (hR1 : ∑ y₂, R y₂ = 1) (hsupp : ∀ w d k y₂, R y₂ = 0 →
      (PMF.pi (fun i ↦ eavesdropperChannel W (c₁ (w, d) i) (c₂ k i)) y₂).toReal = 0) :
    let _ : NeZero M_s := ⟨hMs.ne'⟩; let _ : NeZero M_d := ⟨hMd.ne'⟩
    let _ : NeZero M₂ := ⟨hM2.ne'⟩
    let _ : MeasurableSpace (Fin M_s) := ⊤; let _ : MeasurableSpace (Fin n → 𝒴₂) := ⊤
    (mutualInfo (codeMessageEavesdropperPMF W (binningCode c₁ c₂ g)).toMeasure).toReal ≤
      (M_s : ℝ)⁻¹ * ∑ w : Fin M_s, discreteKLDiv (fun y₂ ↦ (M_d : ℝ)⁻¹ * (M₂ : ℝ)⁻¹ *
        ∑ d : Fin M_d, ∑ k : Fin M₂,
          (PMF.pi (fun i ↦ eavesdropperChannel W (c₁ (w, d) i) (c₂ k i)) y₂).toReal) R := by
  classical
  intro _ _ _ _ _; have _ : MeasurableSingletonClass (Fin M_s) := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass (Fin n → 𝒴₂) := ⟨fun _ ↦ trivial⟩
  have _ : Nonempty (Fin M_s) := ⟨0⟩
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  let Q : Fin M_s → (Fin n → 𝒴₂) → ℝ := fun w y₂ ↦ (M_d : ℝ)⁻¹ * (M₂ : ℝ)⁻¹ *
    ∑ d, ∑ k, (PMF.pi (fun i ↦ eavesdropperChannel W (c₁ (w, d) i) (c₂ k i)) y₂).toReal
  let Qpmf : Fin M_s → PMF (Fin n → 𝒴₂) := fun w ↦ (PMF.uniformFintype (Fin M_d)).bind fun d ↦
    (PMF.uniformFintype (Fin M₂)).bind fun k ↦
      PMF.pi fun i ↦ eavesdropperChannel W (c₁ (w, d) i) (c₂ k i)
  have hQpmf_eval : ∀ w y₂, (Qpmf w y₂).toReal = Q w y₂ := fun w y₂ ↦ by
    simp only [Qpmf, Q, toReal_bind_fintype, PMF.uniformFintype_apply, Fintype.card_fin,
      ENNReal.toReal_inv, ENNReal.toReal_natCast, ← Finset.mul_sum, mul_assoc]
  have hrho_eq : codeMessageEavesdropperPMF W (binningCode c₁ c₂ g) =
      channelJointPMF (PMF.uniformFintype (Fin M_s)) Qpmf := by
    rw [codeMessageEavesdropperPMF_def, channelJointPMF_def]; congr 1; funext w
    rw [binningCode_encoder₁, binningCode_encoder₂, PMF.bind_map, PMF.map_bind]
    congr 1; funext d; dsimp only [Function.comp_apply]; rw [PMF.bind_map, PMF.map_bind]; rfl
  have hmi_nat :
      (mutualInfo (channelJointPMF (PMF.uniformFintype (Fin M_s)) Qpmf).toMeasure).toReal =
        Real.log 2 * channelMutualInfo (PMF.uniformFintype (Fin M_s)) Qpmf := by
    have := toReal_mutualInfo_channelJointPMF (PMF.uniformFintype (Fin M_s)) Qpmf
    linarith [(div_eq_iff hlog2.ne').mp this]
  have hout_eq : (fun y₂ ↦ (channelOutputPMF (PMF.uniformFintype (Fin M_s)) Qpmf y₂).toReal) =
      fun y₂ ↦ (M_s : ℝ)⁻¹ * ∑ w' : Fin M_s, Q w' y₂ := funext fun y₂ ↦ by
    simp [toReal_channelOutputPMF_apply, Finset.mul_sum, PMF.uniformFintype_apply, hQpmf_eval]
  have hQ1 : ∀ w, ∑ y₂, Q w y₂ = 1 := fun w ↦ by
    dsimp only [Q]; rw [← Finset.mul_sum, Finset.sum_comm]
    rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm]
    simp_rw [PMF.sum_toReal_eq_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]; field_simp [(Nat.cast_pos.mpr hMd).ne', (Nat.cast_pos.mpr hM2).ne']
  rw [hrho_eq, hmi_nat, channelMutualInfo_eq_sum_discreteKLDiv]
  have hrew : (∑ w : Fin M_s, (PMF.uniformFintype (Fin M_s) w).toReal * (discreteKLDiv (fun y ↦
      (Qpmf w y).toReal) (fun y ↦ (channelOutputPMF (PMF.uniformFintype (Fin M_s)) Qpmf y).toReal)
      / Real.log 2)) * Real.log 2 = (M_s : ℝ)⁻¹ * ∑ w, discreteKLDiv (Q w)
        (fun y₂ ↦ (M_s : ℝ)⁻¹ * ∑ w', Q w' y₂) := by
    simp_rw [Finset.sum_mul, mul_assoc, div_mul_cancel₀ _ hlog2.ne', PMF.uniformFintype_apply,
      Fintype.card_fin, ENNReal.toReal_inv, ENNReal.toReal_natCast, ← Finset.mul_sum,
      show ∀ w, (fun y₂ ↦ (Qpmf w y₂).toReal) = Q w from fun w ↦ funext (hQpmf_eval w), hout_eq]
  rw [mul_comm (Real.log 2), hrew]
  refine golden_formula_discreteKLDiv hMs Q R (fun _ _ ↦ by positivity) hQ1 hR0 hR1 ?_
  intro w y₂ hR; dsimp only [Q]
  rw [Finset.sum_eq_zero fun d _ ↦ Finset.sum_eq_zero fun k _ ↦ hsupp w d k y₂ hR, mul_zero]

private lemma condChannel_pi_evals {𝒳₁ 𝒳₂ 𝒴 : Type*} [Finite 𝒳₁] [Finite 𝒳₂] [Finite 𝒴]
    (p₁ : PMF 𝒳₁) (p₂ : PMF 𝒳₂) (Wxy : 𝒳₁ → 𝒳₂ → PMF 𝒴) (n : ℕ)
    (a : Fin n → 𝒳₁) (x₂ : Fin n → 𝒳₂) (y : Fin n → 𝒴) :
    let Wt : DiscreteChannel 𝒳₁ (𝒳₂ × 𝒴) :=
      fun x₁ ↦ p₂.bind fun x₂ ↦ (Wxy x₁ x₂).map (Prod.mk x₂)
    (PMF.pi (fun _ : Fin n ↦ channelOutputPMF p₁ Wt) (fun i ↦ (x₂ i, y i))).toReal =
      (PMF.pi (fun _ : Fin n ↦ p₂) x₂).toReal *
        (PMF.pi (fun i ↦ p₁.bind fun x₁ ↦ Wxy x₁ (x₂ i)) y).toReal ∧
    (dmcExtend n Wt a (fun i ↦ (x₂ i, y i))).toReal =
      (PMF.pi (fun _ : Fin n ↦ p₂) x₂).toReal *
        (PMF.pi (fun i ↦ Wxy (a i) (x₂ i)) y).toReal := by
  classical
  let _ := Fintype.ofFinite 𝒳₁; let _ := Fintype.ofFinite 𝒳₂; let _ := Fintype.ofFinite 𝒴
  intro Wt; obtain ⟨h1, h2, _⟩ := condChannel_output_and_mutualInfo p₁ p₂ Wxy
  refine ⟨?_, ?_⟩ <;> simp only [dmcExtend_apply, PMF.pi_apply, ENNReal.toReal_prod,
    ← Finset.prod_mul_distrib]
  · exact Finset.prod_congr rfl fun i _ ↦ by rw [h2 (x₂ i) (y i), ENNReal.toReal_mul]; rfl
  · exact Finset.prod_congr rfl fun i _ ↦ by rw [h1 (a i) (x₂ i) (y i), ENNReal.toReal_mul]

private lemma condChannel_threshold_prob {𝒳₁ 𝒳₂ 𝒴 : Type*} [Fintype 𝒳₁] [Fintype 𝒳₂] [Fintype 𝒴]
    (p₁ : PMF 𝒳₁) (p₂ : PMF 𝒳₂) (Wxy : 𝒳₁ → 𝒳₂ → PMF 𝒴) {n : ℕ}
    (S : Set ((Fin n → 𝒳₁) × (Fin n → 𝒳₂ × 𝒴)))
    (P : (Fin n → 𝒳₁) → (Fin n → 𝒳₂) → (Fin n → 𝒴) → Prop) [∀ x₁ x₂ y, Decidable (P x₁ x₂ y)]
    (hsub : ∀ a x₂ y, 0 < (PMF.pi (fun _ : Fin n ↦ p₂) x₂).toReal → P a x₂ y →
      (a, fun i ↦ (x₂ i, y i)) ∈ S) {B : ℝ}
    (hB : ∑ z : (Fin n → 𝒳₁) × (Fin n → 𝒳₂ × 𝒴), S.indicator (fun z ↦ (channelJointPMF
      (PMF.pi fun _ : Fin n ↦ p₁)
      (dmcExtend n fun x₁ ↦ p₂.bind fun x₂ ↦ (Wxy x₁ x₂).map (Prod.mk x₂)) z).toReal) z ≤ B) :
    (∑ x₂ : Fin n → 𝒳₂, ∑ x₁ : Fin n → 𝒳₁, ∑ y : Fin n → 𝒴, if P x₁ x₂ y then
      (PMF.pi (fun _ : Fin n ↦ p₂) x₂).toReal * (PMF.pi (fun _ : Fin n ↦ p₁) x₁).toReal *
        (PMF.pi (fun i ↦ Wxy (x₁ i) (x₂ i)) y).toReal else 0) ≤ B := by
  classical
  let eqv : (Fin n → 𝒳₂ × 𝒴) ≃ (Fin n → 𝒳₂) × (Fin n → 𝒴) :=
    ⟨fun z ↦ (fun i ↦ (z i).1, fun i ↦ (z i).2), fun p i ↦ (p.1 i, p.2 i), fun _ ↦ rfl, fun _ ↦ rfl⟩
  refine le_trans ?_ hB; rw [Fintype.sum_prod_type]
  simp_rw [← eqv.symm.sum_comp, Fintype.sum_prod_type]; rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun x₂ _ ↦ Finset.sum_le_sum fun y _ ↦ ?_
  have hJ : (channelJointPMF (PMF.pi fun _ : Fin n ↦ p₁) (dmcExtend n fun x₁ ↦ p₂.bind fun x₂ ↦
      (Wxy x₁ x₂).map (Prod.mk x₂)) (a, fun i ↦ (x₂ i, y i))).toReal =
      (PMF.pi (fun _ : Fin n ↦ p₂) x₂).toReal * (PMF.pi (fun _ : Fin n ↦ p₁) a).toReal *
        (PMF.pi (fun i ↦ Wxy (a i) (x₂ i)) y).toReal := by
    rw [channelJointPMF_apply, ENNReal.toReal_mul,
      (condChannel_pi_evals p₁ p₂ Wxy n a x₂ y).2]; ring
  change _ ≤ S.indicator _ (a, fun i ↦ (x₂ i, y i)); split_ifs with hP
  · by_cases hp2 : (PMF.pi (fun _ : Fin n ↦ p₂) x₂).toReal = 0
    · rw [hp2, zero_mul, zero_mul]; exact Set.indicator_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg) _
    · have hmem := hsub a x₂ y (lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hp2)) hP
      rw [Set.indicator_of_mem hmem, hJ]
  · exact Set.indicator_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg) _

private lemma condChannel_upper_threshold_prob {𝒳₁ 𝒳₂ 𝒴 : Type*}
    [Fintype 𝒳₁] [Fintype 𝒳₂] [Fintype 𝒴] (p₁ : PMF 𝒳₁) (p₂ : PMF 𝒳₂)
    (Wxy : 𝒳₁ → 𝒳₂ → PMF 𝒴) {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ : 0 < δ) :
    let Wt : DiscreteChannel 𝒳₁ (𝒳₂ × 𝒴) := fun x₁ ↦ p₂.bind fun x₂ ↦ (Wxy x₁ x₂).map (Prod.mk x₂)
    let γ := (∑ x₂ : 𝒳₂, (p₂ x₂).toReal * channelMutualInfo p₁ (fun x₁ ↦ Wxy x₁ x₂)) + δ
    (∑ x₂ : Fin n → 𝒳₂, ∑ x₁ : Fin n → 𝒳₁, ∑ y : Fin n → 𝒴,
      if (2 : ℝ) ^ ((n : ℝ) * γ) * (PMF.pi (fun i ↦ p₁.bind fun a ↦ Wxy a (x₂ i)) y).toReal <
          (PMF.pi (fun i ↦ Wxy (x₁ i) (x₂ i)) y).toReal then
        (PMF.pi (fun _ : Fin n ↦ p₂) x₂).toReal * (PMF.pi (fun _ : Fin n ↦ p₁) x₁).toReal *
          (PMF.pi (fun i ↦ Wxy (x₁ i) (x₂ i)) y).toReal else 0) ≤
      channelInfoVariance p₁ Wt / ((n : ℝ) * δ ^ 2) := by
  classical
  intro Wt γ; obtain ⟨_, _, hWt⟩ := condChannel_output_and_mutualInfo p₁ p₂ Wxy
  have h0 := channelUpperThresholdSet_prob_le_chebyshev hn p₁ Wt hδ
  rw [show channelMutualInfo p₁ Wt + δ = γ from by dsimp only [γ]; rw [hWt]] at h0
  refine condChannel_threshold_prob p₁ p₂ Wxy _ _ (fun a x₂ y _ hlt ↦ ?_) h0
  obtain ⟨hOut, hDmc⟩ := condChannel_pi_evals p₁ p₂ Wxy n a x₂ y
  rw [mem_channelThresholdSet_iff, hOut, hDmc]; nlinarith

/-- Conditional-channel lower-threshold error tail bound via Chebyshev concentration. -/
lemma condChannel_lower_threshold_prob {𝒳₁ 𝒳₂ 𝒴 : Type*}
    [Fintype 𝒳₁] [Fintype 𝒳₂] [Fintype 𝒴] (p₁ : PMF 𝒳₁) (p₂ : PMF 𝒳₂)
    (Wxy : 𝒳₁ → 𝒳₂ → PMF 𝒴) {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ : 0 < δ) :
    let Wt : DiscreteChannel 𝒳₁ (𝒳₂ × 𝒴) := fun x₁ ↦ p₂.bind fun x₂ ↦ (Wxy x₁ x₂).map (Prod.mk x₂)
    let γ := (∑ x₂ : 𝒳₂, (p₂ x₂).toReal * channelMutualInfo p₁ (fun x₁ ↦ Wxy x₁ x₂)) - δ
    (∑ x₂ : Fin n → 𝒳₂, ∑ x₁ : Fin n → 𝒳₁, ∑ y : Fin n → 𝒴,
      if ¬ ((2 : ℝ) ^ ((n : ℝ) * γ) * (PMF.pi (fun i ↦ p₁.bind fun a ↦ Wxy a (x₂ i)) y).toReal <
          (PMF.pi (fun i ↦ Wxy (x₁ i) (x₂ i)) y).toReal) then
        (PMF.pi (fun _ : Fin n ↦ p₂) x₂).toReal * (PMF.pi (fun _ : Fin n ↦ p₁) x₁).toReal *
          (PMF.pi (fun i ↦ Wxy (x₁ i) (x₂ i)) y).toReal else 0) ≤
      channelInfoVariance p₁ Wt / ((n : ℝ) * δ ^ 2) := by
  classical
  intro Wt γ; obtain ⟨_, _, hWt⟩ := condChannel_output_and_mutualInfo p₁ p₂ Wxy
  have h0 := channelThresholdSet_compl_prob_le_chebyshev hn p₁ Wt hδ
  rw [show channelMutualInfo p₁ Wt - δ = γ from by dsimp only [γ]; rw [hWt]] at h0
  refine condChannel_threshold_prob p₁ p₂ Wxy _ _ (fun a x₂ y hp2 hnot ↦ ?_) h0
  obtain ⟨hOut, hDmc⟩ := condChannel_pi_evals p₁ p₂ Wxy n a x₂ y
  rw [Set.mem_compl_iff, mem_channelThresholdSet_iff, hOut, hDmc]
  exact fun h ↦ hnot ((mul_lt_mul_iff_right₀ hp2).mp (by nlinarith))

private lemma log_jensen_le_of_expectation {Ω : Type*} [Fintype Ω] (μ : Ω → ℝ)
    (hμ0 : ∀ ω, 0 ≤ μ ω) (hμ1 : ∑ ω, μ ω = 1) (f : Ω → ℝ) {L U : ℝ} (hL : 0 < L)
    (hfL : ∀ ω, L ≤ f ω) (havg : ∑ ω, μ ω * f ω ≤ U) :
    ∑ ω, μ ω * Real.log (f ω) ≤ Real.log U := by
  have hj := strictConcaveOn_log_Ioi.concaveOn.le_map_sum (t := Finset.univ)
    (fun ω _ ↦ hμ0 ω) hμ1 fun ω _ ↦ hL.trans_le (hfL ω)
  simp only [smul_eq_mul] at hj
  refine hj.trans (Real.log_le_log ?_ havg)
  exact lt_of_lt_of_le (by rw [← Finset.sum_mul, hμ1, one_mul]; exact hL)
    (Finset.sum_le_sum fun ω _ ↦ mul_le_mul_of_nonneg_left (hfL ω) (hμ0 ω))

private lemma sum_mul_log_one_add_le {α : Type*} [Fintype α] (μ : α → ℝ)
    (hμ0 : ∀ u, 0 ≤ μ u) (hμ1 : ∑ u, μ u = 1) (A : α → ℝ) (good : α → Prop)
    [DecidablePred good] {η K : ℝ} (hη : 0 ≤ η) (hA0 : ∀ u, 0 < μ u → 0 ≤ A u)
    (hAK : ∀ u, 0 < μ u → 1 + A u ≤ K) (hgood : ∀ u, 0 < μ u → good u → A u ≤ η) :
    ∑ u : α, μ u * Real.log (1 + A u) ≤
      η + Real.log K * ∑ u : α, (if ¬ good u then μ u else 0) := by
  have h1 : (∑ u : α, μ u * Real.log (1 + A u)) ≤
      ∑ u : α, (μ u * η + (if ¬ good u then μ u else 0) * Real.log K) := by
    refine Finset.sum_le_sum fun u _ ↦ ?_
    rcases eq_or_lt_of_le (hμ0 u) with hu0 | hu_pos
    · simp [← hu0]
    · have h1pos : 0 < 1 + A u := by linarith [hA0 u hu_pos]
      by_cases hg : good u
      · simp only [hg, not_true_eq_false, ↓reduceIte, zero_mul, add_zero]
        exact mul_le_mul_of_nonneg_left
          ((Real.log_le_sub_one_of_pos h1pos).trans (by linarith [hgood u hu_pos hg])) hu_pos.le
      · simp only [hg, not_false_eq_true, ↓reduceIte]
        exact le_add_of_nonneg_of_le (mul_nonneg hu_pos.le hη)
          (mul_le_mul_of_nonneg_left (Real.log_le_log h1pos (hAK u hu_pos)) hu_pos.le)
  exact h1.trans_eq (by
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, hμ1, one_mul, ← Finset.sum_mul,
      mul_comm _ (Real.log K)])

private lemma sum_mul_klDiv_grid {C₁ C₂ β : Type*} [Fintype C₁] [Fintype C₂] [Fintype β]
    {M_s M_d M₂ : ℕ} (hMs : 0 < M_s) (hMd : 0 < M_d) (hM2 : 0 < M₂)
    (μ₁ : C₁ → ℝ) (μ₂ : C₂ → ℝ) (f : C₁ → C₂ → Fin M_s → Fin M_d → Fin M₂ → β → ℝ) (R g : β → ℝ)
    (hpt : ∀ w d₀ k₀ y, (∑ c₁, ∑ c₂, μ₁ c₁ * μ₂ c₂ * f c₁ c₂ w d₀ k₀ y *
        Real.log (((M_d : ℝ)⁻¹ * (M₂ : ℝ)⁻¹ * ∑ d, ∑ k, f c₁ c₂ w d k y) / R y)) ≤ g y) :
    (∑ c₁, ∑ c₂, μ₁ c₁ * μ₂ c₂ * ((M_s : ℝ)⁻¹ * ∑ w, discreteKLDiv
        (fun y ↦ (M_d : ℝ)⁻¹ * (M₂ : ℝ)⁻¹ * ∑ d, ∑ k, f c₁ c₂ w d k y) R)) ≤ ∑ y : β, g y := by
  set Q : C₁ → C₂ → Fin M_s → β → ℝ := fun c₁ c₂ w y ↦
    (M_d : ℝ)⁻¹ * (M₂ : ℝ)⁻¹ * ∑ d, ∑ k, f c₁ c₂ w d k y
  set c : ℝ := (M_s : ℝ)⁻¹ * (M_d : ℝ)⁻¹ * (M₂ : ℝ)⁻¹
  have hrow : ∀ c₁ c₂ w, discreteKLDiv (Q c₁ c₂ w) R = (M_d : ℝ)⁻¹ * (M₂ : ℝ)⁻¹ *
      ∑ d₀, ∑ k₀, ∑ y, f c₁ c₂ w d₀ k₀ y * Real.log (Q c₁ c₂ w y / R y) := fun c₁ c₂ w ↦ by
    rw [discreteKLDiv_eq_sum]
    simp_rw [show ∀ y, Q c₁ c₂ w y * Real.log (Q c₁ c₂ w y / R y) = (M_d : ℝ)⁻¹ * (M₂ : ℝ)⁻¹ *
      ∑ d, ∑ k, f c₁ c₂ w d k y * Real.log (Q c₁ c₂ w y / R y) from fun y ↦ by
        dsimp [Q]; simp_rw [mul_assoc, Finset.sum_mul], ← Finset.mul_sum]
    congr 1; exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm)
  have hlhs : ∀ c₁ c₂, μ₁ c₁ * μ₂ c₂ * ((M_s : ℝ)⁻¹ * ∑ w, discreteKLDiv (Q c₁ c₂ w) R) =
      c * ∑ w, ∑ d₀, ∑ k₀, ∑ y,
        μ₁ c₁ * μ₂ c₂ * f c₁ c₂ w d₀ k₀ y * Real.log (Q c₁ c₂ w y / R y) := fun c₁ c₂ ↦ by
    simp_rw [hrow, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by dsimp [c]; ring
  change (∑ c₁, ∑ c₂, μ₁ c₁ * μ₂ c₂ * ((M_s : ℝ)⁻¹ * ∑ w, discreteKLDiv (Q c₁ c₂ w) R)) ≤ _
  simp_rw [hlhs, ← Finset.mul_sum]
  have hswap := (Equiv.prodComm (C₁ × C₂) (Fin M_s × Fin M_d × Fin M₂ × β)).sum_comp fun q ↦
    μ₁ q.2.1 * μ₂ q.2.2 * f q.2.1 q.2.2 q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 *
      Real.log (Q q.2.1 q.2.2 q.1.1 q.1.2.2.2 / R q.1.2.2.2)
  simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, Fintype.sum_prod_type] at hswap
  rw [hswap]; refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w _ ↦
    Finset.sum_le_sum fun d₀ _ ↦ Finset.sum_le_sum fun k₀ _ ↦ Finset.sum_le_sum fun y _ ↦
      hpt w d₀ k₀ y) (by positivity)).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, c]
  field_simp [(Nat.cast_pos.mpr hMs).ne', (Nat.cast_pos.mpr hMd).ne', (Nat.cast_pos.mpr hM2).ne']

private lemma sum_three_channel_eq_one {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (pA : PMF A) (pB : PMF B) (K : A → B → PMF C) :
    (∑ a, ∑ b, ∑ c, (pA a).toReal * (pB b).toReal * (K a b c).toReal) = 1 := by
  simp_rw [← Finset.mul_sum, PMF.sum_toReal_eq_one, mul_one]
  simp_rw [← Finset.mul_sum, PMF.sum_toReal_eq_one, mul_one]; exact PMF.sum_toReal_eq_one pA

private lemma piSplitAt_ne_sum_eval' {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    (μ : PMF α) (i₀ : ι) (a : α) {i : ι} (hne : i ≠ i₀) (g : α → ℝ) :
    (∑ r : {j : ι // j ≠ i₀} → α, (PMF.pi (fun _ ↦ μ) r).toReal *
      g ((Equiv.piSplitAt i₀ (fun _ : ι ↦ α)).symm (a, r) i)) =
      ∑ x : α, (μ x).toReal * g x := by
  simp_rw [show ∀ r : {j : ι // j ≠ i₀} → α,
    (Equiv.piSplitAt i₀ (fun _ : ι ↦ α)).symm (a, r) i = r ⟨i, hne⟩ from
      fun r ↦ by simp [hne]]
  exact sum_pi_eval_mul' μ g (⟨i, hne⟩ : {j : ι // j ≠ i₀})

private lemma softCovering_single_row {R A : Type*} [Fintype R] {M_d : ℕ} (hMd : 0 < M_d)
    (P : R → ℝ) (hP0 : ∀ r, 0 ≤ P r) (hP1 : ∑ r, P r = 1) (X : R → Fin M_d → A) (d₀ : Fin M_d)
    (a : A) (f : A → ℝ) (r₀ : ℝ) (hX0 : ∀ r, X r d₀ = a)
    (hXne : ∀ d ≠ d₀, ∑ r, P r * f (X r d) = r₀) (hf0 : ∀ x, 0 ≤ f x) (hr0_pos : 0 < r₀)
    (hf_pos : 0 < f a) :
    (∑ r, P r * Real.log (((M_d : ℝ)⁻¹ * ∑ d, f (X r d)) / r₀)) ≤
      Real.log (1 + (M_d : ℝ)⁻¹ * (f a / r₀)) := by
  have hMd_pos : (0 : ℝ) < M_d := Nat.cast_pos.mpr hMd
  let F := fun r ↦ ((M_d : ℝ)⁻¹ * ∑ d, f (X r d)) / r₀
  refine log_jensen_le_of_expectation P hP0 hP1 F
    (mul_pos (inv_pos.mpr hMd_pos) (div_pos hf_pos hr0_pos)) (fun r ↦ by
      dsimp only [F]; rw [mul_div_assoc]
      have hle : f a ≤ ∑ d, f (X r d) := (Finset.single_le_sum (fun _ _ ↦ hf0 _)
        (Finset.mem_univ d₀)).trans_eq' (by rw [hX0 r])
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right hle hr0_pos.le) (by positivity)) ?_
  have hd_le : ∀ d : Fin M_d,
      (∑ r, P r * f (X r d)) ≤ (if d = d₀ then f a else 0) + r₀ := fun d ↦ by
    by_cases hd : d = d₀
    · simp only [hd, ↓reduceIte, hX0, ← Finset.sum_mul, hP1, one_mul]; linarith [hr0_pos.le]
    · simp only [hd, ↓reduceIte, hXne d hd, zero_add, le_rfl]
  have hsum : (∑ r, P r * F r) = (M_d : ℝ)⁻¹ * r₀⁻¹ * ∑ d, ∑ r, P r * f (X r d) := by
    simp only [F, div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  refine hsum.symm ▸ (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun d _ ↦ hd_le d)
    (by positivity)).trans_eq ?_
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hMd_pos.ne', hr0_pos.ne']; ring

/-- Single-helper (`M₂ = 1`) soft-covering bound on expected eavesdropper mutual information. -/
lemma softCovering_single_expectation_bound {𝒳₁ 𝒳₂ 𝒴₁ 𝒴₂ : Type*}
    [Fintype 𝒳₁] [Fintype 𝒳₂] [Fintype 𝒴₂] (W : DiscreteWTHI 𝒳₁ 𝒳₂ 𝒴₁ 𝒴₂)
    (p₁ : PMF 𝒳₁) (p₂ : PMF 𝒳₂) {n M_s M_d : ℕ} (hn : 1 ≤ n) (hMs : 0 < M_s) (hMd : 0 < M_d)
    (g : (Fin n → 𝒴₁) → Fin M_s) {δ γ p₁_min : ℝ} (hδ : 0 < δ)
    (hγ : γ = condMutualInfo₁Eavesdropper W p₁ p₂ + δ) (hp1_pos : 0 < p₁_min)
    (hp1_le1 : p₁_min ≤ 1) (hp1_min : ∀ a, 0 < (p₁ a).toReal → p₁_min ≤ (p₁ a).toReal) :
    let _ : NeZero M_s := ⟨hMs.ne'⟩; let _ : NeZero M_d := ⟨hMd.ne'⟩
    let _ : MeasurableSpace (Fin M_s) := ⊤; let _ : MeasurableSpace (Fin n → 𝒴₂) := ⊤
    (∑ c₁ : Fin M_s × Fin M_d → Fin n → 𝒳₁, ∑ c₂ : Fin 1 → Fin n → 𝒳₂,
      (PMF.pi (fun _ ↦ PMF.pi fun _ ↦ p₁) c₁).toReal *
        (PMF.pi (fun _ ↦ PMF.pi fun _ ↦ p₂) c₂).toReal *
        (mutualInfo (codeMessageEavesdropperPMF W (binningCode c₁ c₂ g)).toMeasure).toReal) ≤
      (M_d : ℝ)⁻¹ * (2 : ℝ) ^ ((n : ℝ) * γ) + (Real.log 2 + (n : ℝ) * Real.log (p₁_min⁻¹)) *
        (channelInfoVariance p₁ (fun x₁ ↦ p₂.bind fun x₂ ↦
          (eavesdropperChannel W x₁ x₂).map (Prod.mk x₂)) / ((n : ℝ) * δ ^ 2)) := by
  classical
  intro _ _ _ _
  let p₁ₙ := PMF.pi fun _ : Fin n ↦ p₁; let p₂ₙ := PMF.pi fun _ : Fin n ↦ p₂
  let P_c₁ := PMF.pi fun _ : Fin M_s × Fin M_d ↦ p₁ₙ; let P_c₂ := PMF.pi fun _ : Fin 1 ↦ p₂ₙ
  let Wt : DiscreteChannel 𝒳₁ (𝒳₂ × 𝒴₂) :=
    fun x₁ ↦ p₂.bind fun x₂ ↦ (eavesdropperChannel W x₁ x₂).map (Prod.mk x₂)
  let W₂₂ : DiscreteChannel 𝒳₂ 𝒴₂ := fun x₂ ↦ p₁.bind fun x₁ ↦ eavesdropperChannel W x₁ x₂
  let W₂ₙ (x₁ : Fin n → 𝒳₁) (x₂ : Fin n → 𝒳₂) (y₂ : Fin n → 𝒴₂) :=
    (PMF.pi (fun i ↦ eavesdropperChannel W (x₁ i) (x₂ i)) y₂).toReal
  let W₂₂ₙ (x₂ : Fin n → 𝒳₂) (y₂ : Fin n → 𝒴₂) := (PMF.pi (fun i ↦ W₂₂ (x₂ i)) y₂).toReal
  let Q (c₁ : Fin M_s × Fin M_d → Fin n → 𝒳₁) x₂ w y₂ :=
    (M_d : ℝ)⁻¹ * ∑ d, W₂ₙ (c₁ (w, d)) x₂ y₂
  let F (c₁ : Fin M_s × Fin M_d → Fin n → 𝒳₁) x₂ :=
    (M_s : ℝ)⁻¹ * ∑ w, discreteKLDiv (Q c₁ x₂ w) (W₂₂ₙ x₂)
  have hstep1 : (∑ c₁, ∑ c₂, (P_c₁ c₁).toReal * (P_c₂ c₂).toReal *
        (mutualInfo (codeMessageEavesdropperPMF W (binningCode c₁ c₂ g)).toMeasure).toReal) ≤
      ∑ x₂, (p₂ₙ x₂).toReal * ∑ c₁, (P_c₁ c₁).toReal * F c₁ x₂ := by
    refine ((Finset.sum_le_sum fun c₁ _ ↦ ?_) : _ ≤
        ∑ c₁, (P_c₁ c₁).toReal * ∑ x₂, (p₂ₙ x₂).toReal * F c₁ x₂).trans_eq ?_
    · simp_rw [mul_assoc]
      rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := P_c₁ c₁)) with hc0 | hc_pos
      · simp [← hc0]
      · rw [← Finset.mul_sum]; refine mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun c₂ _ ↦
          mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg).trans_eq
            (sum_pi_eval_mul' p₂ₙ (F c₁) 0)) hc_pos.le
        rw [show P_c₁ = PMF.pi fun _ ↦ p₁ₙ from rfl, PMF.pi_apply, ENNReal.toReal_prod] at hc_pos
        refine (mutualInfo_binningCode_le_klDiv W hMs hMd Nat.one_pos c₁ c₂ g (W₂₂ₙ (c₂ 0))
          (fun _ ↦ ENNReal.toReal_nonneg) (PMF.sum_toReal_eq_one _) fun w d k y₂ hW0 ↦
            ?_).trans_eq (by simp [F, Q, W₂ₙ])
        rw [Subsingleton.elim k 0]; by_contra hne
        exact absurd hW0 (pi_channel_pos_and_ratio_le hp1_pos hp1_min
          (fun i x₁ ↦ eavesdropperChannel W x₁ (c₂ 0 i)) (c₁ (w, d)) y₂ (mul_pos (pos_of_prod_pos'
            (fun _ ↦ ENNReal.toReal_nonneg) hc_pos (w, d)) (lt_of_le_of_ne ENNReal.toReal_nonneg
              (Ne.symm hne)))).1.ne'
    · simp_rw [Finset.mul_sum]; exact Finset.sum_comm.trans
        (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring)
  let G x₂ a y₂ := (p₁ₙ a).toReal * W₂ₙ a x₂ y₂ *
    Real.log (1 + (M_d : ℝ)⁻¹ * (W₂ₙ a x₂ y₂ / W₂₂ₙ x₂ y₂))
  have hstep2 : (∑ x₂, (p₂ₙ x₂).toReal * ∑ c₁, (P_c₁ c₁).toReal * F c₁ x₂) ≤
      ∑ x₂, ∑ a, ∑ y₂, (p₂ₙ x₂).toReal * G x₂ a y₂ :=
    (Finset.sum_le_sum fun x₂ _ ↦ mul_le_mul_of_nonneg_left ((by simp [F, Q] : _ ≤ _).trans <|
      sum_mul_klDiv_grid hMs hMd Nat.one_pos (fun c₁ ↦ (P_c₁ c₁).toReal) (fun (_ : Fin 1) ↦ 1)
        (fun c₁ _ w d _ y₂ ↦ W₂ₙ (c₁ (w, d)) x₂ y₂) (W₂₂ₙ x₂) (fun y₂ ↦ ∑ a, G x₂ a y₂)
        fun w d₀ _ y₂ ↦ by
          simp only [Nat.cast_one, inv_one, mul_one, Fin.sum_univ_one]
          let eqv := (Equiv.piSplitAt (w, d₀) (fun _ : Fin M_s × Fin M_d ↦ (Fin n → 𝒳₁))).symm
          let P_r : PMF ({j // j ≠ (w, d₀)} → Fin n → 𝒳₁) := PMF.pi fun _ ↦ p₁ₙ
          rw [← eqv.sum_comp, Fintype.sum_prod_type]; refine Finset.sum_le_sum fun a _ ↦ ?_
          have hrw r : (P_c₁ (eqv (a, r))).toReal * W₂ₙ (eqv (a, r) (w, d₀)) x₂ y₂ *
              Real.log (((M_d : ℝ)⁻¹ * ∑ d, W₂ₙ (eqv (a, r) (w, d)) x₂ y₂) / W₂₂ₙ x₂ y₂) =
            ((p₁ₙ a).toReal * W₂ₙ a x₂ y₂) * ((P_r r).toReal * Real.log
              (((M_d : ℝ)⁻¹ * ∑ d, W₂ₙ (eqv (a, r) (w, d)) x₂ y₂) / W₂₂ₙ x₂ y₂)) := by
            dsimp only [P_c₁, P_r]
            rw [show eqv (a, r) (w, d₀) = a by simp [eqv], piSplit_toReal' p₁ₙ (w, d₀) a r]; ring
          simp_rw [hrw, ← Finset.mul_sum]
          rcases eq_or_lt_of_le (show 0 ≤ (p₁ₙ a).toReal * W₂ₙ a x₂ y₂ by positivity) with h0 | hp
          · simp [G, ← h0]
          · exact mul_le_mul_of_nonneg_left (softCovering_single_row hMd (fun r ↦ (P_r r).toReal)
              (fun _ ↦ ENNReal.toReal_nonneg) (PMF.sum_toReal_eq_one P_r)
              (fun r d ↦ eqv (a, r) (w, d)) d₀ a (fun z ↦ W₂ₙ z x₂ y₂) (W₂₂ₙ x₂ y₂)
              (fun _ ↦ by simp [eqv]) (fun d hd ↦ (piSplitAt_ne_sum_eval' p₁ₙ (w, d₀) a
                (by simp [hd]) (fun z ↦ W₂ₙ z x₂ y₂)).trans (sum_pi_mul_pi_channel p₁
                  (fun i x₁ ↦ eavesdropperChannel W x₁ (x₂ i)) y₂))
              (fun _ ↦ ENNReal.toReal_nonneg) (pi_channel_pos_and_ratio_le hp1_pos hp1_min
                (fun i x₁ ↦ eavesdropperChannel W x₁ (x₂ i)) a y₂ hp).1
              (pos_of_mul_pos_right hp ENNReal.toReal_nonneg)) hp.le)
      ENNReal.toReal_nonneg).trans_eq <| Finset.sum_congr rfl fun _ _ ↦ by
        simp_rw [Finset.mul_sum]; exact Finset.sum_comm
  let α := (Fin n → 𝒳₂) × (Fin n → 𝒳₁) × (Fin n → 𝒴₂)
  let μ (u : α) := (p₂ₙ u.1).toReal * (p₁ₙ u.2.1).toReal * W₂ₙ u.2.1 u.1 u.2.2
  let A (u : α) := (M_d : ℝ)⁻¹ * (W₂ₙ u.2.1 u.1 u.2.2 / W₂₂ₙ u.1 u.2.2)
  let good (u : α) := W₂ₙ u.2.1 u.1 u.2.2 ≤ (2 : ℝ) ^ ((n : ℝ) * γ) * W₂₂ₙ u.1 u.2.2
  have hsup (u : α) (hu : 0 < μ u) : 0 < W₂₂ₙ u.1 u.2.2 ∧
      W₂ₙ u.2.1 u.1 u.2.2 / W₂₂ₙ u.1 u.2.2 ≤ (p₁_min⁻¹) ^ n :=
    pi_channel_pos_and_ratio_le hp1_pos hp1_min (fun i a ↦ eavesdropperChannel W a (u.1 i))
      u.2.1 u.2.2 (mul_pos (pos_of_mul_pos_right (pos_of_mul_pos_left hu ENNReal.toReal_nonneg)
        ENNReal.toReal_nonneg) (pos_of_mul_pos_right hu (by positivity)))
  have htyp := sum_mul_log_one_add_le μ (fun _ ↦ by positivity) (by
    rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
    exact sum_three_channel_eq_one p₂ₙ p₁ₙ fun x₂ x₁ ↦
      PMF.pi fun i ↦ eavesdropperChannel W (x₁ i) (x₂ i)) A good
    (η := (M_d : ℝ)⁻¹ * (2 : ℝ) ^ ((n : ℝ) * γ)) (K := 2 * (p₁_min⁻¹) ^ n) (by positivity)
    (fun _ _ ↦ by positivity) (fun u hu ↦ by
      have hm : A u ≤ (p₁_min⁻¹) ^ n := (mul_le_mul_of_nonneg_left (hsup u hu).2
        (by positivity)).trans (mul_le_of_le_one_left (by positivity)
          (inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr hMd)))
      linarith [one_le_pow₀ ((one_le_inv₀ hp1_pos).mpr hp1_le1) (n := n)])
    fun u hu hg ↦ mul_le_mul_of_nonneg_left ((div_le_iff₀ (hsup u hu).1).mpr hg) (by positivity)
  dsimp only [α, μ, A] at htyp; simp_rw [Fintype.sum_prod_type] at htyp
  have hcheb : (∑ x₂, ∑ a, ∑ y₂, if ¬ good (x₂, a, y₂) then μ (x₂, a, y₂) else 0) ≤
      channelInfoVariance p₁ Wt / ((n : ℝ) * δ ^ 2) := by
    have h0 := condChannel_upper_threshold_prob p₁ p₂ (eavesdropperChannel W) hn hδ
    dsimp only at h0; rw [← condMutualInfo₁Eavesdropper_def W p₁ p₂, ← hγ] at h0
    exact (Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦
      by dsimp only [good, μ, p₁ₙ, p₂ₙ, W₂ₙ, W₂₂ₙ, W₂₂]; simp [not_le]).trans h0
  rw [Real.log_mul (by norm_num) (pow_ne_zero n (inv_ne_zero hp1_pos.ne')), Real.log_pow] at htyp
  exact (hstep1.trans hstep2).trans ((Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ by dsimp [G]; ring).trans_le <| htyp.trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left hcheb (add_nonneg (Real.log_pos (by norm_num)).le
        (mul_nonneg (Nat.cast_nonneg n) (Real.log_nonneg ((one_le_inv₀ hp1_pos).mpr hp1_le1)))))))

private lemma softCovering_joint_row {R₁ R₂ A B : Type*} [Fintype R₁] [Fintype R₂]
    {M_d M₂ : ℕ} (hMd : 0 < M_d) (hM2 : 0 < M₂) (P₁ : R₁ → ℝ) (P₂ : R₂ → ℝ)
    (hP10 : ∀ r, 0 ≤ P₁ r) (hP11 : ∑ r, P₁ r = 1) (hP20 : ∀ r, 0 ≤ P₂ r) (hP21 : ∑ r, P₂ r = 1)
    (X₁ : R₁ → Fin M_d → A) (X₂ : R₂ → Fin M₂ → B) (d₀ : Fin M_d) (k₀ : Fin M₂) (a : A) (b : B)
    (f : A → B → ℝ) (f₁ : A → ℝ) (f₂ : B → ℝ) (r₀ : ℝ) (hX10 : ∀ r₁, X₁ r₁ d₀ = a)
    (hX20 : ∀ r₂, X₂ r₂ k₀ = b) (hX1f : ∀ d ≠ d₀, ∑ r₁, P₁ r₁ * f (X₁ r₁ d) b = f₂ b)
    (hX1f1 : ∀ d ≠ d₀, ∑ r₁, P₁ r₁ * f₁ (X₁ r₁ d) = r₀)
    (hX2ne : ∀ x (k : Fin M₂), k ≠ k₀ → ∑ r₂, P₂ r₂ * f x (X₂ r₂ k) = f₁ x)
    (hf0 : ∀ x y, 0 ≤ f x y) (hf1_nn : 0 ≤ f₁ a) (hf2_nn : 0 ≤ f₂ b)
    (hr0_pos : 0 < r₀) (hf_pos : 0 < f a b) :
    (∑ r₁, ∑ r₂, P₁ r₁ * P₂ r₂ *
        Real.log (((M_d : ℝ)⁻¹ * (M₂ : ℝ)⁻¹ * ∑ d, ∑ k, f (X₁ r₁ d) (X₂ r₂ k)) / r₀)) ≤
      Real.log (1 + (M_d * M₂ : ℝ)⁻¹ * (f a b / r₀) +
        (M_d : ℝ)⁻¹ * (f₁ a / r₀) + (M₂ : ℝ)⁻¹ * (f₂ b / r₀)) := by
  have hMd_pos : (0 : ℝ) < M_d := Nat.cast_pos.mpr hMd
  have hM2_pos : (0 : ℝ) < M₂ := Nat.cast_pos.mpr hM2
  let F (r : R₁ × R₂) :=
    ((M_d : ℝ)⁻¹ * (M₂ : ℝ)⁻¹ * ∑ d, ∑ k, f (X₁ r.1 d) (X₂ r.2 k)) / r₀
  rw [show (∑ r₁, ∑ r₂, P₁ r₁ * P₂ r₂ * Real.log (F (r₁, r₂))) =
    ∑ r, (P₁ r.1 * P₂ r.2) * Real.log (F r) from
      (Fintype.sum_prod_type fun r : R₁ × R₂ ↦ P₁ r.1 * P₂ r.2 * Real.log (F r)).symm]
  refine log_jensen_le_of_expectation (fun r ↦ P₁ r.1 * P₂ r.2)
    (fun r ↦ mul_nonneg (hP10 r.1) (hP20 r.2))
    (by rw [Fintype.sum_prod_type]; simp_rw [← Finset.mul_sum, hP21, mul_one, hP11]) F
    (mul_pos (inv_pos.mpr (mul_pos hMd_pos hM2_pos)) (div_pos hf_pos hr0_pos)) (fun r ↦ by
      dsimp only [F]; rw [← mul_inv, mul_div_assoc]
      have hle : f a b ≤ ∑ d, ∑ k, f (X₁ r.1 d) (X₂ r.2 k) := by
        rw [← hX10 r.1, ← hX20 r.2]; exact (Finset.single_le_sum (fun _ _ ↦ hf0 _ _)
          (Finset.mem_univ k₀)).trans (Finset.single_le_sum (fun d _ ↦ Finset.sum_nonneg
            fun k _ ↦ hf0 (X₁ r.1 d) (X₂ r.2 k)) (Finset.mem_univ d₀))
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right hle hr0_pos.le) (by positivity)) ?_
  have hterm d k : (∑ r₁, ∑ r₂, P₁ r₁ * P₂ r₂ * f (X₁ r₁ d) (X₂ r₂ k)) ≤
      (if d = d₀ ∧ k = k₀ then f a b else 0) + (if d = d₀ then f₁ a else 0) +
        (if k = k₀ then f₂ b else 0) + r₀ := by
    have hr2 x : (∑ r₂, P₂ r₂ * f x (X₂ r₂ k)) = if k = k₀ then f x b else f₁ x := by
      by_cases hk : k = k₀ <;> simp [hk, hX20, ← Finset.sum_mul, hP21, hX2ne]
    simp_rw [mul_assoc, ← Finset.mul_sum, hr2]
    have hlhs : (∑ r₁, P₁ r₁ * if k = k₀ then f (X₁ r₁ d) b else f₁ (X₁ r₁ d)) =
        if d = d₀ then (if k = k₀ then f a b else f₁ a) else (if k = k₀ then f₂ b else r₀) := by
      by_cases hd : d = d₀
      · simp [hd, hX10, ← Finset.sum_mul, hP11]
      · simp only [hd, ↓reduceIte]; split_ifs <;> [exact hX1f d hd; exact hX1f1 d hd]
    rw [hlhs]; by_cases hd : d = d₀ <;> by_cases hk : k = k₀ <;> simp [hd, hk] <;> linarith
  have hsum_F : (∑ r, (P₁ r.1 * P₂ r.2) * F r) = (M_d : ℝ)⁻¹ * (M₂ : ℝ)⁻¹ * r₀⁻¹ *
      ∑ d, ∑ k, ∑ r₁, ∑ r₂, P₁ r₁ * P₂ r₂ * f (X₁ r₁ d) (X₂ r₂ k) := by
    have hsw := (Equiv.prodComm (R₁ × R₂) (Fin M_d × Fin M₂)).sum_comp
      fun p ↦ P₁ p.2.1 * P₂ p.2.2 * f (X₁ p.2.1 p.1.1) (X₂ p.2.2 p.1.2)
    simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, Fintype.sum_prod_type] at hsw
    rw [← hsw, Fintype.sum_prod_type, Finset.mul_sum]; refine Finset.sum_congr rfl fun r₁ _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r₂ _ ↦ ?_
    simp only [F, div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  refine hsum_F.symm ▸ (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun d _ ↦ Finset.sum_le_sum
    fun k _ ↦ hterm d k) (by positivity)).trans_eq ?_
  simp_rw [Finset.sum_add_distrib, show (∑ d : Fin M_d, ∑ k : Fin M₂,
      if d = d₀ ∧ k = k₀ then f a b else 0) = f a b by simp [ite_and],
    show (∑ d : Fin M_d, ∑ _k : Fin M₂, if d = d₀ then f₁ a else 0) = M₂ * f₁ a by
      simp [Finset.sum_const, nsmul_eq_mul, mul_comm],
    show (∑ _d : Fin M_d, ∑ k : Fin M₂, if k = k₀ then f₂ b else 0) = M_d * f₂ b by
      simp [Finset.sum_const, nsmul_eq_mul, mul_comm],
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hMd_pos.ne', hM2_pos.ne', hr0_pos.ne']; ring

private lemma prodInput_threshold_prob {𝒳₁ 𝒳₂ 𝒴 : Type*} [Fintype 𝒳₁] [Fintype 𝒳₂] [Fintype 𝒴]
    (p₁ : PMF 𝒳₁) (p₂ : PMF 𝒳₂) (Wxy : 𝒳₁ → 𝒳₂ → PMF 𝒴) {n : ℕ}
    (S : Set ((Fin n → 𝒳₁ × 𝒳₂) × (Fin n → 𝒴)))
    (P : (Fin n → 𝒳₁) → (Fin n → 𝒳₂) → (Fin n → 𝒴) → Prop) [∀ x₁ x₂ y, Decidable (P x₁ x₂ y)]
    (hsub : ∀ x₁ x₂ y, P x₁ x₂ y → (fun i ↦ (x₁ i, x₂ i), y) ∈ S) {B : ℝ}
    (hB : ∑ z : (Fin n → 𝒳₁ × 𝒳₂) × (Fin n → 𝒴), S.indicator (fun z ↦
      (channelJointPMF (PMF.pi fun _ : Fin n ↦ prodInputPMF p₁ p₂)
        (dmcExtend n fun u ↦ Wxy u.1 u.2) z).toReal) z ≤ B) :
    (∑ x₂ : Fin n → 𝒳₂, ∑ x₁ : Fin n → 𝒳₁, ∑ y : Fin n → 𝒴, if P x₁ x₂ y then
        (PMF.pi (fun _ : Fin n ↦ p₂) x₂).toReal * (PMF.pi (fun _ : Fin n ↦ p₁) x₁).toReal *
          (PMF.pi (fun i ↦ Wxy (x₁ i) (x₂ i)) y).toReal else 0) ≤ B := by
  classical
  let eqv : (Fin n → 𝒳₁ × 𝒳₂) ≃ (Fin n → 𝒳₁) × (Fin n → 𝒳₂) :=
    ⟨fun z ↦ (fun i ↦ (z i).1, fun i ↦ (z i).2), fun p i ↦ (p.1 i, p.2 i),
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [Fintype.sum_prod_type, ← eqv.symm.sum_comp, Fintype.sum_prod_type] at hB
  rw [Finset.sum_comm]; refine (Finset.sum_le_sum fun x₁ _ ↦ Finset.sum_le_sum fun x₂ _ ↦
    Finset.sum_le_sum fun y _ ↦ ?_).trans hB
  split_ifs with hP
  · have hmem : (eqv.symm (x₁, x₂), y) ∈ S := hsub x₁ x₂ y hP
    rw [Set.indicator_of_mem hmem, channelJointPMF_apply, ENNReal.toReal_mul, dmcExtend_apply]
    simp [eqv, PMF.pi_apply, prodInputPMF_apply, ENNReal.toReal_prod, ENNReal.toReal_mul,
      Finset.prod_mul_distrib, mul_comm]
  · exact Set.indicator_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg) _

private lemma prodInput_upper_threshold_prob {𝒳₁ 𝒳₂ 𝒴 : Type*} [Fintype 𝒳₁] [Fintype 𝒳₂]
    [Fintype 𝒴] (p₁ : PMF 𝒳₁) (p₂ : PMF 𝒳₂) (Wxy : 𝒳₁ → 𝒳₂ → PMF 𝒴) {n : ℕ} (hn : 1 ≤ n)
    {δ : ℝ} (hδ : 0 < δ) :
    let Wj : DiscreteChannel (𝒳₁ × 𝒳₂) 𝒴 := fun z ↦ Wxy z.1 z.2
    let Q := channelOutputPMF (prodInputPMF p₁ p₂) Wj
    (∑ x₂ : Fin n → 𝒳₂, ∑ x₁ : Fin n → 𝒳₁, ∑ y : Fin n → 𝒴,
      if (2 : ℝ) ^ ((n : ℝ) * (channelMutualInfo (prodInputPMF p₁ p₂) Wj + δ)) *
          (PMF.pi (fun _ : Fin n ↦ Q) y).toReal <
          (PMF.pi (fun i ↦ Wxy (x₁ i) (x₂ i)) y).toReal then
        (PMF.pi (fun _ : Fin n ↦ p₂) x₂).toReal * (PMF.pi (fun _ : Fin n ↦ p₁) x₁).toReal *
          (PMF.pi (fun i ↦ Wxy (x₁ i) (x₂ i)) y).toReal else 0) ≤
      channelInfoVariance (prodInputPMF p₁ p₂) Wj / ((n : ℝ) * δ ^ 2) :=
  prodInput_threshold_prob p₁ p₂ Wxy _ _ (fun _ _ _ h ↦ by
    simpa [mem_channelThresholdSet_iff, dmcExtend_apply] using h)
    (channelUpperThresholdSet_prob_le_chebyshev hn (prodInputPMF p₁ p₂) (fun z ↦ Wxy z.1 z.2) hδ)

/-- Joint-input lower-threshold error tail bound via Chebyshev concentration. -/
lemma prodInput_lower_threshold_prob {𝒳₁ 𝒳₂ 𝒴 : Type*} [Fintype 𝒳₁] [Fintype 𝒳₂]
    [Fintype 𝒴] (p₁ : PMF 𝒳₁) (p₂ : PMF 𝒳₂) (Wxy : 𝒳₁ → 𝒳₂ → PMF 𝒴) {n : ℕ} (hn : 1 ≤ n)
    {δ : ℝ} (hδ : 0 < δ) :
    let Wj : DiscreteChannel (𝒳₁ × 𝒳₂) 𝒴 := fun z ↦ Wxy z.1 z.2
    let Q := channelOutputPMF (prodInputPMF p₁ p₂) Wj
    (∑ x₂ : Fin n → 𝒳₂, ∑ x₁ : Fin n → 𝒳₁, ∑ y : Fin n → 𝒴,
      if ¬ ((2 : ℝ) ^ ((n : ℝ) * (channelMutualInfo (prodInputPMF p₁ p₂) Wj - δ)) *
          (PMF.pi (fun _ : Fin n ↦ Q) y).toReal <
          (PMF.pi (fun i ↦ Wxy (x₁ i) (x₂ i)) y).toReal) then
        (PMF.pi (fun _ : Fin n ↦ p₂) x₂).toReal * (PMF.pi (fun _ : Fin n ↦ p₁) x₁).toReal *
          (PMF.pi (fun i ↦ Wxy (x₁ i) (x₂ i)) y).toReal else 0) ≤
      channelInfoVariance (prodInputPMF p₁ p₂) Wj / ((n : ℝ) * δ ^ 2) :=
  prodInput_threshold_prob p₁ p₂ Wxy _ _ (fun _ _ _ h ↦ by
    simpa [Set.mem_compl_iff, mem_channelThresholdSet_iff, dmcExtend_apply] using h)
    (channelThresholdSet_compl_prob_le_chebyshev hn (prodInputPMF p₁ p₂) (fun z ↦ Wxy z.1 z.2) hδ)

private lemma ite_not_and₃_le (p q r : Prop) [Decidable p] [Decidable q] [Decidable r]
    [Decidable (p ∧ q ∧ r)] {x : ℝ} (hx : 0 ≤ x) : (if ¬ (p ∧ q ∧ r) then x else 0) ≤
      (if ¬ p then x else 0) + (if ¬ q then x else 0) + (if ¬ r then x else 0) := by
  by_cases hp : p <;> by_cases hq : q <;> by_cases hr : r <;> simp [hp, hq, hr] <;> linarith

private lemma marginal_upper_threshold_prob {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (pA : PMF A) (pB : PMF B) (K : A → B → PMF C) {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ : 0 < δ) :
    let WA : DiscreteChannel A C := fun a ↦ pB.bind fun b ↦ K a b
    let Q := channelOutputPMF (prodInputPMF pA pB) (fun z ↦ K z.1 z.2)
    (∑ a : Fin n → A, ∑ b : Fin n → B, ∑ c : Fin n → C,
      if (2 : ℝ) ^ ((n : ℝ) * (channelMutualInfo pA WA + δ)) *
          (PMF.pi (fun _ : Fin n ↦ Q) c).toReal < (PMF.pi (fun i ↦ WA (a i)) c).toReal then
        (PMF.pi (fun _ : Fin n ↦ pA) a).toReal * (PMF.pi (fun _ : Fin n ↦ pB) b).toReal *
          (PMF.pi (fun i ↦ K (a i) (b i)) c).toReal else 0) ≤
      channelInfoVariance pA WA / ((n : ℝ) * δ ^ 2) := by
  classical
  intro WA Q; have h0 := channelUpperThresholdSet_prob_le_chebyshev hn pA WA hδ
  rw [Fintype.sum_prod_type] at h0; refine (Finset.sum_le_sum fun a _ ↦ ?_).trans h0
  rw [Finset.sum_comm]; refine Finset.sum_le_sum fun c _ ↦ ?_
  dsimp only [Q]; simp_rw [(prodChannel_outputPMF_left pA pB K).symm]
  rw [Set.indicator_apply, mem_channelThresholdSet_iff, dmcExtend_apply, channelJointPMF_apply,
    ENNReal.toReal_mul, dmcExtend_apply]
  split_ifs with h
  · rw [← sum_pi_mul_pi_channel pB (fun i b ↦ K (a i) b) c, Finset.mul_sum]
    exact (Finset.sum_congr rfl fun _ _ ↦ by ring).le
  · simp

private lemma prodInput_pi_ratio_le {𝒳₁ 𝒳₂ 𝒴 : Type*} [Finite 𝒳₁] [Finite 𝒳₂]
    (p₁ : PMF 𝒳₁) (p₂ : PMF 𝒳₂) (K : 𝒳₁ → 𝒳₂ → PMF 𝒴) {n : ℕ} {p₁_min p₂_min : ℝ}
    (hp1_pos : 0 < p₁_min) (hp1_min : ∀ a, 0 < (p₁ a).toReal → p₁_min ≤ (p₁ a).toReal)
    (hp2_pos : 0 < p₂_min) (hp2_min : ∀ b, 0 < (p₂ b).toReal → p₂_min ≤ (p₂ b).toReal)
    (x₁ : Fin n → 𝒳₁) (x₂ : Fin n → 𝒳₂) (y : Fin n → 𝒴)
    (hp : 0 < (PMF.pi (fun _ ↦ p₁) x₁).toReal * (PMF.pi (fun _ ↦ p₂) x₂).toReal *
      (PMF.pi (fun i ↦ K (x₁ i) (x₂ i)) y).toReal) :
    let Q := channelOutputPMF (prodInputPMF p₁ p₂) (fun z ↦ K z.1 z.2)
    0 < (PMF.pi (fun _ : Fin n ↦ Q) y).toReal ∧
      (PMF.pi (fun i ↦ K (x₁ i) (x₂ i)) y).toReal / (PMF.pi (fun _ : Fin n ↦ Q) y).toReal ≤
        (p₁_min⁻¹) ^ n * (p₂_min⁻¹) ^ n := by
  intro Q
  have heq : (PMF.pi (fun _ : Fin n ↦ prodInputPMF p₁ p₂) fun i ↦ (x₁ i, x₂ i)).toReal =
      (PMF.pi (fun _ ↦ p₁) x₁).toReal * (PMF.pi (fun _ ↦ p₂) x₂).toReal := by
    simp [PMF.pi_apply, prodInputPMF_apply, ENNReal.toReal_prod, ENNReal.toReal_mul,
      Finset.prod_mul_distrib]
  have h := pi_channel_pos_and_ratio_le (mul_pos hp1_pos hp2_pos) (fun ⟨a, b⟩ h ↦ by
    rw [prodInputPMF_apply, ENNReal.toReal_mul] at h ⊢
    exact mul_le_mul (hp1_min a (pos_of_mul_pos_left h (by positivity)))
      (hp2_min b (pos_of_mul_pos_right h (by positivity))) hp2_pos.le (by positivity))
    (fun _ z ↦ K z.1 z.2) (fun i ↦ (x₁ i, x₂ i)) y (heq ▸ hp)
  dsimp only [Q]; rw [channelOutputPMF_def]
  exact ⟨h.1, h.2.trans_eq (by rw [mul_inv_rev, mul_pow, mul_comm])⟩

private lemma marginal_pi_ratio_le {A B C : Type*} [Finite A] [Finite B]
    (pA : PMF A) (pB : PMF B) (K : A → B → PMF C) {n : ℕ} {pA_min : ℝ} (hpA_pos : 0 < pA_min)
    (hpA_min : ∀ a, 0 < (pA a).toReal → pA_min ≤ (pA a).toReal)
    (a : Fin n → A) (b : Fin n → B) (c : Fin n → C)
    (hp : 0 < (PMF.pi (fun _ ↦ pA) a).toReal * (PMF.pi (fun _ ↦ pB) b).toReal *
      (PMF.pi (fun i ↦ K (a i) (b i)) c).toReal) :
    let WA : DiscreteChannel A C := fun x ↦ pB.bind fun y ↦ K x y
    let Q := channelOutputPMF (prodInputPMF pA pB) (fun z ↦ K z.1 z.2)
    (PMF.pi (fun i ↦ WA (a i)) c).toReal / (PMF.pi (fun _ : Fin n ↦ Q) c).toReal ≤
      (pA_min⁻¹) ^ n := by
  classical
  let _ := Fintype.ofFinite A; let _ := Fintype.ofFinite B
  intro WA Q; have hp12 := pos_of_mul_pos_left hp ENNReal.toReal_nonneg
  have hw : 0 < (PMF.pi (fun _ ↦ pA) a).toReal * (PMF.pi (fun i ↦ WA (a i)) c).toReal :=
    mul_pos (pos_of_mul_pos_left hp12 ENNReal.toReal_nonneg) (lt_of_lt_of_le (mul_pos
      (pos_of_mul_pos_right hp12 ENNReal.toReal_nonneg) (pos_of_mul_pos_right hp (by positivity)))
      ((sum_pi_mul_pi_channel pB (fun i x ↦ K (a i) x) c) ▸ Finset.single_le_sum (f := fun x ↦
        (PMF.pi (fun _ ↦ pB) x).toReal * (PMF.pi (fun i ↦ K (a i) (x i)) c).toReal)
          (fun _ _ ↦ by positivity) (Finset.mem_univ b)))
  dsimp only [Q]; rw [← prodChannel_outputPMF_left pA pB K, channelOutputPMF_def]
  exact (pi_channel_pos_and_ratio_le hpA_pos hpA_min (fun _ ↦ WA) a c hw).2

private lemma softCovering_joint_kl_le {𝒳₁ 𝒳₂ 𝒴₁ 𝒴₂ : Type*} [Fintype 𝒳₁] [Fintype 𝒳₂]
    [Fintype 𝒴₂] (W : DiscreteWTHI 𝒳₁ 𝒳₂ 𝒴₁ 𝒴₂) (p₁ : PMF 𝒳₁) (p₂ : PMF 𝒳₂)
    {n M_s M_d M₂ : ℕ} (hMs : 0 < M_s) (hMd : 0 < M_d) (hM2 : 0 < M₂)
    (g : (Fin n → 𝒴₁) → Fin M_s) {p₁_min p₂_min : ℝ} (hp1_pos : 0 < p₁_min)
    (hp1_min : ∀ a, 0 < (p₁ a).toReal → p₁_min ≤ (p₁ a).toReal) (hp2_pos : 0 < p₂_min)
    (hp2_min : ∀ b, 0 < (p₂ b).toReal → p₂_min ≤ (p₂ b).toReal) :
    let _ : NeZero M_s := ⟨hMs.ne'⟩; let _ : NeZero M_d := ⟨hMd.ne'⟩
    let _ : NeZero M₂ := ⟨hM2.ne'⟩
    let _ : MeasurableSpace (Fin M_s) := ⊤; let _ : MeasurableSpace (Fin n → 𝒴₂) := ⊤
    let Q₀ := channelOutputPMF (prodInputPMF p₁ p₂) (fun z ↦ eavesdropperChannel W z.1 z.2)
    let W₂₁ : DiscreteChannel 𝒳₁ 𝒴₂ := fun x₁ ↦ p₂.bind fun x₂ ↦ eavesdropperChannel W x₁ x₂
    let W₂₂ : DiscreteChannel 𝒳₂ 𝒴₂ := fun x₂ ↦ p₁.bind fun x₁ ↦ eavesdropperChannel W x₁ x₂
    (∑ c₁ : Fin M_s × Fin M_d → Fin n → 𝒳₁, ∑ c₂ : Fin M₂ → Fin n → 𝒳₂,
      (PMF.pi (fun _ ↦ PMF.pi fun _ ↦ p₁) c₁).toReal *
        (PMF.pi (fun _ ↦ PMF.pi fun _ ↦ p₂) c₂).toReal *
        (mutualInfo (codeMessageEavesdropperPMF W (binningCode c₁ c₂ g)).toMeasure).toReal) ≤
      ∑ x₁ : Fin n → 𝒳₁, ∑ x₂ : Fin n → 𝒳₂, ∑ y₂ : Fin n → 𝒴₂,
        (PMF.pi (fun _ ↦ p₁) x₁).toReal * (PMF.pi (fun _ ↦ p₂) x₂).toReal *
        (PMF.pi (fun i ↦ eavesdropperChannel W (x₁ i) (x₂ i)) y₂).toReal *
        Real.log (1 + (M_d * M₂ : ℝ)⁻¹ *
          ((PMF.pi (fun i ↦ eavesdropperChannel W (x₁ i) (x₂ i)) y₂).toReal /
            (PMF.pi (fun _ ↦ Q₀) y₂).toReal) +
          (M_d : ℝ)⁻¹ * ((PMF.pi (fun i ↦ W₂₁ (x₁ i)) y₂).toReal /
            (PMF.pi (fun _ ↦ Q₀) y₂).toReal) +
          (M₂ : ℝ)⁻¹ * ((PMF.pi (fun i ↦ W₂₂ (x₂ i)) y₂).toReal /
            (PMF.pi (fun _ ↦ Q₀) y₂).toReal)) := by
  classical
  intro _ _ _ _ _ Q₀ W₂₁ W₂₂
  let p₁ₙ := PMF.pi fun _ : Fin n ↦ p₁; let p₂ₙ := PMF.pi fun _ : Fin n ↦ p₂
  let P₁ := PMF.pi fun _ : Fin M_s × Fin M_d ↦ p₁ₙ; let P₂ := PMF.pi fun _ : Fin M₂ ↦ p₂ₙ
  let W₂ₙ (x₁ : Fin n → 𝒳₁) (x₂ : Fin n → 𝒳₂) (y₂ : Fin n → 𝒴₂) :=
    (PMF.pi (fun i ↦ eavesdropperChannel W (x₁ i) (x₂ i)) y₂).toReal
  let W₂₁ₙ (x₁ : Fin n → 𝒳₁) (y₂ : Fin n → 𝒴₂) := (PMF.pi (fun i ↦ W₂₁ (x₁ i)) y₂).toReal
  let W₂₂ₙ (x₂ : Fin n → 𝒳₂) (y₂ : Fin n → 𝒴₂) := (PMF.pi (fun i ↦ W₂₂ (x₂ i)) y₂).toReal
  let Qₙ (y₂ : Fin n → 𝒴₂) := (PMF.pi (fun _ : Fin n ↦ Q₀) y₂).toReal
  have hQ_exp y₂ : (∑ x₁, (p₁ₙ x₁).toReal * W₂₁ₙ x₁ y₂) = Qₙ y₂ := by
    dsimp only [Qₙ, Q₀]; rw [← prodChannel_outputPMF_left p₁ p₂, channelOutputPMF_def]
    exact sum_pi_mul_pi_channel p₁ _ _
  have hstep1 : (∑ c₁, ∑ c₂, (P₁ c₁).toReal * (P₂ c₂).toReal *
        (mutualInfo (codeMessageEavesdropperPMF W (binningCode c₁ c₂ g)).toMeasure).toReal) ≤
      ∑ c₁, ∑ c₂, (P₁ c₁).toReal * (P₂ c₂).toReal * ((M_s : ℝ)⁻¹ * ∑ w, discreteKLDiv
        (fun y₂ ↦ (M_d : ℝ)⁻¹ * (M₂ : ℝ)⁻¹ * ∑ d, ∑ k, W₂ₙ (c₁ (w, d)) (c₂ k) y₂) Qₙ) := by
    refine Finset.sum_le_sum fun c₁ _ ↦ Finset.sum_le_sum fun c₂ _ ↦ ?_
    rcases eq_or_lt_of_le (show 0 ≤ (P₁ c₁).toReal * (P₂ c₂).toReal by positivity) with h0 | hp
    · simp [← h0]
    · refine mul_le_mul_of_nonneg_left (mutualInfo_binningCode_le_klDiv W hMs hMd hM2 c₁ c₂ g Qₙ
        (fun _ ↦ ENNReal.toReal_nonneg) (PMF.sum_toReal_eq_one _) fun w d k y₂ hQ0 ↦ ?_) hp.le
      have hc1 := pos_of_mul_pos_left hp (by positivity)
      have hc2 := pos_of_mul_pos_right hp (by positivity)
      simp only [P₁, P₂, PMF.pi_apply, ENNReal.toReal_prod] at hc1 hc2; by_contra hne
      exact absurd hQ0 (prodInput_pi_ratio_le p₁ p₂ (eavesdropperChannel W) hp1_pos hp1_min
        hp2_pos hp2_min (c₁ (w, d)) (c₂ k) y₂ (mul_pos (mul_pos (pos_of_prod_pos' (fun _ ↦
          ENNReal.toReal_nonneg) hc1 (w, d)) (pos_of_prod_pos' (fun _ ↦ ENNReal.toReal_nonneg)
            hc2 k)) (lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hne)))).1.ne'
  let G a b y₂ := (p₁ₙ a).toReal * (p₂ₙ b).toReal * W₂ₙ a b y₂ * Real.log (1 +
    (M_d * M₂ : ℝ)⁻¹ * (W₂ₙ a b y₂ / Qₙ y₂) + (M_d : ℝ)⁻¹ * (W₂₁ₙ a y₂ / Qₙ y₂) +
    (M₂ : ℝ)⁻¹ * (W₂₂ₙ b y₂ / Qₙ y₂))
  have hrow w d₀ k₀ y₂ : (∑ c₁, ∑ c₂, (P₁ c₁).toReal * (P₂ c₂).toReal *
        W₂ₙ (c₁ (w, d₀)) (c₂ k₀) y₂ * Real.log (((M_d : ℝ)⁻¹ * (M₂ : ℝ)⁻¹ *
          ∑ d, ∑ k, W₂ₙ (c₁ (w, d)) (c₂ k) y₂) / Qₙ y₂)) ≤ ∑ a, ∑ b, G a b y₂ := by
    let e₁ := (Equiv.piSplitAt (w, d₀) (fun _ : Fin M_s × Fin M_d ↦ Fin n → 𝒳₁)).symm
    let e₂ := (Equiv.piSplitAt k₀ (fun _ : Fin M₂ ↦ Fin n → 𝒳₂)).symm
    let R₁ : PMF ({j // j ≠ (w, d₀)} → Fin n → 𝒳₁) := PMF.pi fun _ ↦ p₁ₙ
    let R₂ : PMF ({j // j ≠ k₀} → Fin n → 𝒳₂) := PMF.pi fun _ ↦ p₂ₙ
    rw [← e₁.sum_comp, Fintype.sum_prod_type]; refine Finset.sum_le_sum fun a _ ↦ ?_
    simp_rw [← e₂.sum_comp, Fintype.sum_prod_type]; rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun b _ ↦ ?_
    have hrw r₁ r₂ : (P₁ (e₁ (a, r₁))).toReal * (P₂ (e₂ (b, r₂))).toReal *
        W₂ₙ (e₁ (a, r₁) (w, d₀)) (e₂ (b, r₂) k₀) y₂ * Real.log (((M_d : ℝ)⁻¹ * (M₂ : ℝ)⁻¹ *
          ∑ d, ∑ k, W₂ₙ (e₁ (a, r₁) (w, d)) (e₂ (b, r₂) k) y₂) / Qₙ y₂) =
        ((p₁ₙ a).toReal * (p₂ₙ b).toReal * W₂ₙ a b y₂) * ((R₁ r₁).toReal * (R₂ r₂).toReal *
          Real.log (((M_d : ℝ)⁻¹ * (M₂ : ℝ)⁻¹ * ∑ d, ∑ k, W₂ₙ (e₁ (a, r₁) (w, d))
            (e₂ (b, r₂) k) y₂) / Qₙ y₂)) := by
      dsimp only [P₁, P₂]; rw [show e₁ (a, r₁) (w, d₀) = a by simp [e₁],
        show e₂ (b, r₂) k₀ = b by simp [e₂], piSplit_toReal' p₁ₙ _ a r₁,
        piSplit_toReal' p₂ₙ _ b r₂]; ring
    simp_rw [hrw, ← Finset.mul_sum]
    rcases eq_or_lt_of_le (show 0 ≤ (p₁ₙ a).toReal * (p₂ₙ b).toReal * W₂ₙ a b y₂ by positivity)
      with h0 | hp
    · dsimp only [G]; rw [← h0, zero_mul, zero_mul]
    · exact mul_le_mul_of_nonneg_left (softCovering_joint_row hMd hM2 (fun r ↦ (R₁ r).toReal)
        (fun r ↦ (R₂ r).toReal) (fun _ ↦ ENNReal.toReal_nonneg) (PMF.sum_toReal_eq_one R₁)
        (fun _ ↦ ENNReal.toReal_nonneg) (PMF.sum_toReal_eq_one R₂)
        (fun r₁ d ↦ e₁ (a, r₁) (w, d)) (fun r₂ k ↦ e₂ (b, r₂) k) d₀ k₀ a b
        (fun x₁ x₂ ↦ W₂ₙ x₁ x₂ y₂) (fun x₁ ↦ W₂₁ₙ x₁ y₂) (fun x₂ ↦ W₂₂ₙ x₂ y₂) (Qₙ y₂)
        (fun _ ↦ by simp [e₁]) (fun _ ↦ by simp [e₂])
        (fun d hd ↦ (piSplitAt_ne_sum_eval' p₁ₙ (w, d₀) a (by simp [hd])
          (fun z ↦ W₂ₙ z b y₂)).trans (sum_pi_mul_pi_channel p₁
            (fun i x₁ ↦ eavesdropperChannel W x₁ (b i)) y₂))
        (fun d hd ↦ (piSplitAt_ne_sum_eval' p₁ₙ (w, d₀) a (by simp [hd])
          (fun z ↦ W₂₁ₙ z y₂)).trans (hQ_exp y₂))
        (fun x k hk ↦ (piSplitAt_ne_sum_eval' p₂ₙ k₀ b hk (fun z ↦ W₂ₙ x z y₂)).trans
          (sum_pi_mul_pi_channel p₂ (fun i x₂ ↦ eavesdropperChannel W (x i) x₂) y₂))
        (fun _ _ ↦ ENNReal.toReal_nonneg) ENNReal.toReal_nonneg ENNReal.toReal_nonneg
        (prodInput_pi_ratio_le p₁ p₂ (eavesdropperChannel W) hp1_pos hp1_min hp2_pos hp2_min
          a b y₂ hp).1 (pos_of_mul_pos_right hp (by positivity))) hp.le
  exact (hstep1.trans (sum_mul_klDiv_grid hMs hMd hM2 (fun c₁ ↦ (P₁ c₁).toReal)
    (fun c₂ ↦ (P₂ c₂).toReal) (fun c₁ c₂ w d k y₂ ↦ W₂ₙ (c₁ (w, d)) (c₂ k) y₂) Qₙ
    (fun y₂ ↦ ∑ a, ∑ b, G a b y₂) hrow)).trans_eq
      (Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm))

/-- Joint codebook soft-covering bound on expected eavesdropper mutual information over product
random codebooks. -/
lemma softCovering_joint_expectation_bound {𝒳₁ 𝒳₂ 𝒴₁ 𝒴₂ : Type*}
    [Fintype 𝒳₁] [Fintype 𝒳₂] [Fintype 𝒴₂] (W : DiscreteWTHI 𝒳₁ 𝒳₂ 𝒴₁ 𝒴₂)
    (p₁ : PMF 𝒳₁) (p₂ : PMF 𝒳₂) {n M_s M_d M₂ : ℕ}
    (hn : 1 ≤ n) (hMs : 0 < M_s) (hMd : 0 < M_d) (hM2 : 0 < M₂)
    (g : (Fin n → 𝒴₁) → Fin M_s) {δ γ₁ γ₂ γ₁₂ p₁_min p₂_min : ℝ} (hδ : 0 < δ)
    (hγ₁ : γ₁ = marginalMutualInfoEavesdropper W p₁ p₂ + δ)
    (hγ₂ : γ₂ = channelMutualInfo p₂ (fun x₂ ↦ p₁.bind fun x₁ ↦ eavesdropperChannel W x₁ x₂) + δ)
    (hγ₁₂ : γ₁₂ = jointMutualInfoEavesdropper W p₁ p₂ + δ) (hp1_pos : 0 < p₁_min)
    (hp1_le1 : p₁_min ≤ 1) (hp1_min : ∀ a, 0 < (p₁ a).toReal → p₁_min ≤ (p₁ a).toReal)
    (hp2_pos : 0 < p₂_min) (hp2_le1 : p₂_min ≤ 1)
    (hp2_min : ∀ b, 0 < (p₂ b).toReal → p₂_min ≤ (p₂ b).toReal) :
    let _ : NeZero M_s := ⟨hMs.ne'⟩; let _ : NeZero M_d := ⟨hMd.ne'⟩
    let _ : NeZero M₂ := ⟨hM2.ne'⟩
    let _ : MeasurableSpace (Fin M_s) := ⊤; let _ : MeasurableSpace (Fin n → 𝒴₂) := ⊤
    let W₂₁ : DiscreteChannel 𝒳₁ 𝒴₂ := fun x₁ ↦ p₂.bind fun x₂ ↦ eavesdropperChannel W x₁ x₂
    let W₂₂ : DiscreteChannel 𝒳₂ 𝒴₂ := fun x₂ ↦ p₁.bind fun x₁ ↦ eavesdropperChannel W x₁ x₂
    let W₂j : DiscreteChannel (𝒳₁ × 𝒳₂) 𝒴₂ := fun z ↦ eavesdropperChannel W z.1 z.2
    let Vsum := channelInfoVariance p₁ W₂₁ + channelInfoVariance p₂ W₂₂ +
      channelInfoVariance (prodInputPMF p₁ p₂) W₂j
    (∑ c₁ : Fin M_s × Fin M_d → Fin n → 𝒳₁, ∑ c₂ : Fin M₂ → Fin n → 𝒳₂,
      (PMF.pi (fun _ ↦ PMF.pi fun _ ↦ p₁) c₁).toReal *
        (PMF.pi (fun _ ↦ PMF.pi fun _ ↦ p₂) c₂).toReal *
        (mutualInfo (codeMessageEavesdropperPMF W (binningCode c₁ c₂ g)).toMeasure).toReal) ≤
      (M_d * M₂ : ℝ)⁻¹ * (2 : ℝ) ^ ((n : ℝ) * γ₁₂) + (M_d : ℝ)⁻¹ * (2 : ℝ) ^ ((n : ℝ) * γ₁) +
        (M₂ : ℝ)⁻¹ * (2 : ℝ) ^ ((n : ℝ) * γ₂) +
        (Real.log 4 + (n : ℝ) * Real.log (p₁_min⁻¹) + (n : ℝ) * Real.log (p₂_min⁻¹)) *
          (Vsum / ((n : ℝ) * δ ^ 2)) := by
  classical
  intro _ _ _ _ _ W₂₁ W₂₂ W₂j Vsum
  let p₁ₙ := PMF.pi fun _ : Fin n ↦ p₁; let p₂ₙ := PMF.pi fun _ : Fin n ↦ p₂
  let Q₀ := channelOutputPMF (prodInputPMF p₁ p₂) W₂j
  let W₂ₙ (x₁ : Fin n → 𝒳₁) (x₂ : Fin n → 𝒳₂) (y₂ : Fin n → 𝒴₂) :=
    (PMF.pi (fun i ↦ eavesdropperChannel W (x₁ i) (x₂ i)) y₂).toReal
  let W₂₁ₙ (x₁ : Fin n → 𝒳₁) (y₂ : Fin n → 𝒴₂) := (PMF.pi (fun i ↦ W₂₁ (x₁ i)) y₂).toReal
  let W₂₂ₙ (x₂ : Fin n → 𝒳₂) (y₂ : Fin n → 𝒴₂) := (PMF.pi (fun i ↦ W₂₂ (x₂ i)) y₂).toReal
  let Qₙ (y₂ : Fin n → 𝒴₂) := (PMF.pi (fun _ : Fin n ↦ Q₀) y₂).toReal
  have hQ₀_r := prodChannel_outputPMF_right p₁ p₂ (eavesdropperChannel W)
  let α := (Fin n → 𝒳₁) × (Fin n → 𝒳₂) × (Fin n → 𝒴₂)
  let μ (u : α) := (p₁ₙ u.1).toReal * (p₂ₙ u.2.1).toReal * W₂ₙ u.1 u.2.1 u.2.2
  let A (u : α) := (M_d * M₂ : ℝ)⁻¹ * (W₂ₙ u.1 u.2.1 u.2.2 / Qₙ u.2.2) +
    (M_d : ℝ)⁻¹ * (W₂₁ₙ u.1 u.2.2 / Qₙ u.2.2) + (M₂ : ℝ)⁻¹ * (W₂₂ₙ u.2.1 u.2.2 / Qₙ u.2.2)
  let g₁₂ (u : α) := W₂ₙ u.1 u.2.1 u.2.2 ≤ (2 : ℝ) ^ ((n : ℝ) * γ₁₂) * Qₙ u.2.2
  let g₁ (u : α) := W₂₁ₙ u.1 u.2.2 ≤ (2 : ℝ) ^ ((n : ℝ) * γ₁) * Qₙ u.2.2
  let g₂ (u : α) := W₂₂ₙ u.2.1 u.2.2 ≤ (2 : ℝ) ^ ((n : ℝ) * γ₂) * Qₙ u.2.2
  have htyp := sum_mul_log_one_add_le μ (fun _ ↦ by positivity) (by
    dsimp only [α, μ, W₂ₙ]; rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
    exact sum_three_channel_eq_one p₁ₙ p₂ₙ fun x₁ x₂ ↦
      PMF.pi fun i ↦ eavesdropperChannel W (x₁ i) (x₂ i)) A (fun u ↦ g₁₂ u ∧ g₁ u ∧ g₂ u)
    (η := (M_d * M₂ : ℝ)⁻¹ * (2 : ℝ) ^ ((n : ℝ) * γ₁₂) + (M_d : ℝ)⁻¹ * (2 : ℝ) ^ ((n : ℝ) * γ₁) +
      (M₂ : ℝ)⁻¹ * (2 : ℝ) ^ ((n : ℝ) * γ₂))
    (K := 4 * ((p₁_min⁻¹) ^ n * (p₂_min⁻¹) ^ n)) (by positivity) (fun _ _ ↦ by positivity)
    (fun u hu ↦ by
      have h0 := prodInput_pi_ratio_le p₁ p₂ (eavesdropperChannel W) hp1_pos hp1_min hp2_pos
        hp2_min u.1 u.2.1 u.2.2 hu
      have h1 := marginal_pi_ratio_le p₁ p₂ (eavesdropperChannel W) hp1_pos hp1_min u.1 u.2.1
        u.2.2 hu
      have h2 : W₂₂ₙ u.2.1 u.2.2 / Qₙ u.2.2 ≤ (p₂_min⁻¹) ^ n := by
        have h' := marginal_pi_ratio_le p₂ p₁ (fun b a ↦ eavesdropperChannel W a b) hp2_pos
          hp2_min u.2.1 u.1 u.2.2 (by dsimp only [μ, p₁ₙ, p₂ₙ, W₂ₙ] at hu; linarith)
        dsimp only at h'
        rwa [(prodChannel_outputPMF_left p₂ p₁ fun b a ↦ eavesdropperChannel W a b).symm.trans
          hQ₀_r] at h'
      have hp1n : 1 ≤ (p₁_min⁻¹) ^ n := one_le_pow₀ ((one_le_inv₀ hp1_pos).mpr hp1_le1)
      have hp2n : 1 ≤ (p₂_min⁻¹) ^ n := one_le_pow₀ ((one_le_inv₀ hp2_pos).mpr hp2_le1)
      have hK1 := one_le_mul_of_one_le_of_one_le hp1n hp2n
      have ha12 := (mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀
        (one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.mpr hMd)
          (Nat.one_le_cast.mpr hM2)))).trans h0.2
      have ha1 := (mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀
        (Nat.one_le_cast.mpr hMd))).trans (h1.trans (le_mul_of_one_le_right (by positivity) hp2n))
      have ha2 := (mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀
        (Nat.one_le_cast.mpr hM2))).trans (h2.trans (le_mul_of_one_le_left (by positivity) hp1n))
      dsimp only [A]; linarith)
    fun u hu ⟨hg12, hg1, hg2⟩ ↦ by
      have hQ := (prodInput_pi_ratio_le p₁ p₂ (eavesdropperChannel W) hp1_pos hp1_min hp2_pos
        hp2_min u.1 u.2.1 u.2.2 hu).1
      exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left ((div_le_iff₀ hQ).mpr hg12)
        (by positivity)) (mul_le_mul_of_nonneg_left ((div_le_iff₀ hQ).mpr hg1) (by positivity)))
        (mul_le_mul_of_nonneg_left ((div_le_iff₀ hQ).mpr hg2) (by positivity))
  dsimp only [α, μ, A] at htyp; simp_rw [Fintype.sum_prod_type] at htyp
  have hb12 : (∑ x₁, ∑ x₂, ∑ y₂, if ¬ g₁₂ (x₁, x₂, y₂) then μ (x₁, x₂, y₂) else 0) ≤
      channelInfoVariance (prodInputPMF p₁ p₂) W₂j / ((n : ℝ) * δ ^ 2) := by
    have h0 := prodInput_upper_threshold_prob p₁ p₂ (eavesdropperChannel W) hn hδ
    dsimp only at h0; rw [show channelMutualInfo (prodInputPMF p₁ p₂)
      (fun z ↦ eavesdropperChannel W z.1 z.2) + δ = γ₁₂ from by
        rw [hγ₁₂, jointMutualInfoEavesdropper_def]; rfl] at h0
    dsimp only [g₁₂, μ, p₁ₙ, p₂ₙ, W₂ₙ, Qₙ, Q₀, W₂j]; simp_rw [not_le]; rw [Finset.sum_comm]
    exact (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ by rw [mul_comm (PMF.pi _ _).toReal]).trans_le h0
  have hb1 : (∑ x₁, ∑ x₂, ∑ y₂, if ¬ g₁ (x₁, x₂, y₂) then μ (x₁, x₂, y₂) else 0) ≤
      channelInfoVariance p₁ W₂₁ / ((n : ℝ) * δ ^ 2) := by
    have h0 := marginal_upper_threshold_prob p₁ p₂ (eavesdropperChannel W) hn hδ
    dsimp only at h0; rw [← marginalMutualInfoEavesdropper_def W p₁ p₂, ← hγ₁] at h0
    dsimp only [g₁, μ, p₁ₙ, p₂ₙ, W₂ₙ, W₂₁ₙ, W₂₁, Qₙ, Q₀, W₂j]; simp_rw [not_le]; exact h0
  have hb2 : (∑ x₁, ∑ x₂, ∑ y₂, if ¬ g₂ (x₁, x₂, y₂) then μ (x₁, x₂, y₂) else 0) ≤
      channelInfoVariance p₂ W₂₂ / ((n : ℝ) * δ ^ 2) := by
    have h0 := marginal_upper_threshold_prob p₂ p₁ (fun x₂ x₁ ↦ eavesdropperChannel W x₁ x₂) hn hδ
    dsimp only at h0; rw [← hγ₂, (prodChannel_outputPMF_left p₂ p₁ fun x₂ x₁ ↦
      eavesdropperChannel W x₁ x₂).symm.trans hQ₀_r] at h0
    dsimp only [g₂, μ, p₁ₙ, p₂ₙ, W₂ₙ, W₂₂ₙ, W₂₂, Qₙ, Q₀, W₂j]; simp_rw [not_le]
    rw [Finset.sum_comm]; exact (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ by rw [mul_comm (PMF.pi _ _).toReal]).trans_le h0
  rw [show Real.log (4 * ((p₁_min⁻¹) ^ n * (p₂_min⁻¹) ^ n)) = Real.log 4 +
    (n : ℝ) * Real.log (p₁_min⁻¹) + (n : ℝ) * Real.log (p₂_min⁻¹) by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_mul (by positivity)
        (by positivity), Real.log_pow, Real.log_pow, add_assoc]] at htyp
  have hbad : (∑ x₁, ∑ x₂, ∑ y₂, if ¬ (g₁₂ (x₁, x₂, y₂) ∧ g₁ (x₁, x₂, y₂) ∧ g₂ (x₁, x₂, y₂))
      then μ (x₁, x₂, y₂) else 0) ≤ Vsum / ((n : ℝ) * δ ^ 2) :=
    ((Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦
      ite_not_and₃_le _ _ _ (by positivity)).trans_eq (by simp only [Finset.sum_add_distrib])).trans
      ((add_le_add (add_le_add hb12 hb1) hb2).trans_eq (by dsimp [Vsum]; ring))
  refine (softCovering_joint_kl_le W p₁ p₂ hMs hMd hM2 g hp1_pos hp1_min hp2_pos hp2_min).trans
    ((Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl
      fun _ _ ↦ ?_).trans_le (htyp.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hbad
        (add_nonneg (add_nonneg (Real.log_pos (by norm_num)).le (mul_nonneg (Nat.cast_nonneg n)
          (Real.log_nonneg ((one_le_inv₀ hp1_pos).mpr hp1_le1)))) (mul_nonneg (Nat.cast_nonneg n)
            (Real.log_nonneg ((one_le_inv₀ hp2_pos).mpr hp2_le1))))))))
  dsimp only [μ, A, p₁ₙ, p₂ₙ, W₂ₙ, W₂₁ₙ, W₂₂ₙ, Qₙ, Q₀, W₂₁, W₂₂, W₂j]; simp only [add_assoc]

end ProductMomentsAndSoftCovering

end Papers.arxiv_0804_1382

end
