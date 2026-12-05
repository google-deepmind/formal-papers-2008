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

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Geometric Interpretations and Closed-Form Secrecy Rates (Section IV)

Closed-form evaluations of `productSecrecyRate` for the WT-HI rate regions (Section IV):
- product-input chain rules and conditioning-reduces-entropy (`I(X₁; Y) ≤ I(X₁; Y | X₂)`),
- closed-form expression for `regionSecrecyRate` on MAC + TIN regions,
- Section IV-A: Very strong interference (Eq. (10), `I(X₁; Y₂) ≥ I(X₁; Y₁ | X₂)`) yields `R_s = 0`,
- Section IV-B: Strong interference (Eq. (11)) yields
  `max (min (I(X₁, X₂; Y₁) - I(X₁, X₂; Y₂)) (I(X₁; Y₁ | X₂) - I(X₁; Y₂))) 0`,
- Section IV-C: Weak interference (Eqs. (12)–(14)) yields `max Δ₁ Δ₂`,
- Boundary discrepancy results on `literalOpenMacRegion`, `literalRegionSecrecyRate`, and
  `literalSingleLetterSecrecyRate`.

## Main declarations

- `Papers.«arxiv-0804.1382».prodInputPMF`,
  `Papers.«arxiv-0804.1382».jointMutualInfoReceiver_eq_marginal_add_cond₂`,
  `Papers.«arxiv-0804.1382».jointMutualInfoReceiver_eq_marginal₂_add_cond₁`,
  `Papers.«arxiv-0804.1382».jointMutualInfoEavesdropper_eq_marginal_add_cond₂`,
  `Papers.«arxiv-0804.1382».jointMutualInfoEavesdropper_eq_marginal₂_add_cond₁`,
  `Papers.«arxiv-0804.1382».marginalMutualInfoReceiver_le_condMutualInfo₁`,
  `Papers.«arxiv-0804.1382».marginalMutualInfoEavesdropper_le_condMutualInfo₁`.
- `Papers.«arxiv-0804.1382».IsVeryStrongInterference`,
  `Papers.«arxiv-0804.1382».IsStrongInterference`,
  `Papers.«arxiv-0804.1382».IsWeakInterference`,
  `Papers.«arxiv-0804.1382».strongInterferenceClosedForm`,
  `Papers.«arxiv-0804.1382».weakInterferenceClosedForm`.
- `Papers.«arxiv-0804.1382».productSecrecyRate_eq_zero_of_veryStrongInterference`,
  `Papers.«arxiv-0804.1382».singleLetterSecrecyRate_eq_zero_of_veryStrongInterference`,
  `Papers.«arxiv-0804.1382».productSecrecyRate_eq_strongInterference`,
  `Papers.«arxiv-0804.1382».productSecrecyRate_eq_weakInterference`.
- `Papers.«arxiv-0804.1382».exists_literalRegion_exceeds_capacity_disproof`,
  `Papers.«arxiv-0804.1382».literalRegionSecrecyRate_eq_top_of_mem`,
  `Papers.«arxiv-0804.1382».literalSingleLetterSecrecyRate_eq_top`.

## Source correspondence

In `IASC_v10.tex` (`arXiv:0804.1382v1`):
- Section IV (lines 330–463): `IsVeryStrongInterference` (Eq. (10)),
  `productSecrecyRate_eq_zero_of_veryStrongInterference`, `IsStrongInterference`
  (Eq. (11)), `productSecrecyRate_eq_strongInterference`, `IsWeakInterference`
  (Eq. (12)), `productSecrecyRate_eq_weakInterference`.

## Boundary discrepancy notes

- `exists_literalRegion_exceeds_capacity_disproof` proves that on the identical-output binary
  WT-HI `W x₁ _ = PMF.pure (x₁, x₁)` with uniform inputs, `productSecrecyRate W p₁ p₂ = 0`
  (matching the operational secrecy capacity), whereas under the literal strict inequality
  `R₂ < I(X₂; Y₂ | X₁)` in Theorem 1 (Eq. (5), `IASC_v10.tex:267`) the MAC + TIN region
  supremum evaluates to `1 > 0`, and omitting `R_{1,d} ≥ 0` (Eq. (8), `IASC_v10.tex:293`) makes the
  feasible `R_{1,s}` set unbounded above.
- `literalRegionSecrecyRate_eq_top_of_mem` proves that for any nonempty `r1Set` and any `r2Set`
  whose elements satisfy `0 ≤ r.1`, `literalRegionSecrecyRate r1Set r2Set = ⊤`.
- `literalSingleLetterSecrecyRate_eq_top` proves that for every discrete WT-HI `W` on nonempty
  finite input alphabets, `literalSingleLetterSecrecyRate W = ⊤`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators
open InformationTheory

namespace Papers.arxiv_0804_1382

/-! ### Mutual-information chain rules and ordering under product inputs -/

section MutualInfoIdentities

variable {𝒳₁ 𝒳₂ 𝒴₁ 𝒴₂ : Type*}

/-- Product-input distribution on `𝒳₁ × 𝒳₂` formed from `p₁ : PMF 𝒳₁` and `p₂ : PMF 𝒳₂`. -/
def prodInputPMF (p₁ : PMF 𝒳₁) (p₂ : PMF 𝒳₂) : PMF (𝒳₁ × 𝒳₂) :=
  p₁.bind fun x₁ ↦ p₂.map fun x₂ ↦ (x₁, x₂)

@[simp, grind =] lemma prodInputPMF_apply (p₁ : PMF 𝒳₁) (p₂ : PMF 𝒳₂) (z : 𝒳₁ × 𝒳₂) :
    prodInputPMF p₁ p₂ z = p₁ z.1 * p₂ z.2 := by
  classical
  rw [prodInputPMF, PMF.bind_apply, tsum_eq_single z.1]
  · rw [PMF.map_apply, tsum_eq_single z.2]
    · simp
    · intro x₂ hx₂; simp [Prod.ext_iff, hx₂.symm]
  · intro x₁ hx₁
    rw [PMF.map_apply, tsum_eq_zero_iff.mpr fun x₂ ↦ by simp [Prod.ext_iff, hx₁.symm], mul_zero]

private lemma prod_joint_channel_entropy [Fintype 𝒳₁] [Fintype 𝒳₂] {𝒴 : Type*} [Fintype 𝒴]
    (Wxy : 𝒳₁ → 𝒳₂ → PMF 𝒴) (p₁ : PMF 𝒳₁) (p₂ : PMF 𝒳₂) :
    let p₁₂ : PMF (𝒳₁ × 𝒳₂) := prodInputPMF p₁ p₂
    let marg₁ : 𝒳₁ → PMF 𝒴 := fun x₁ ↦ p₂.bind fun x₂ ↦ Wxy x₁ x₂
    let marg₂ : 𝒳₂ → PMF 𝒴 := fun x₂ ↦ p₁.bind fun x₁ ↦ Wxy x₁ x₂
    channelMutualInfo p₁₂ (fun z ↦ Wxy z.1 z.2) =
      channelMutualInfo p₁ marg₁ +
        ∑ x₁ : 𝒳₁, (p₁ x₁).toReal * channelMutualInfo p₂ (Wxy x₁) ∧
    channelMutualInfo p₁₂ (fun z ↦ Wxy z.1 z.2) =
      channelMutualInfo p₂ marg₂ +
        ∑ x₂ : 𝒳₂, (p₂ x₂).toReal * channelMutualInfo p₁ (fun x₁ ↦ Wxy x₁ x₂) := by
  classical
  dsimp only
  have hout₁ : channelOutputPMF (prodInputPMF p₁ p₂) (fun z ↦ Wxy z.1 z.2) =
      channelOutputPMF p₁ (fun x₁ ↦ p₂.bind fun x₂ ↦ Wxy x₁ x₂) := by
    ext y
    simp only [channelOutputPMF_apply_fintype, Fintype.sum_prod_type, prodInputPMF_apply,
      PMF.bind_apply, tsum_fintype, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x₁ _ ↦ Finset.sum_congr rfl fun x₂ _ ↦ by ring
  have hout₂ : channelOutputPMF (prodInputPMF p₁ p₂) (fun z ↦ Wxy z.1 z.2) =
      channelOutputPMF p₂ (fun x₂ ↦ p₁.bind fun x₁ ↦ Wxy x₁ x₂) := by
    ext y
    simp only [channelOutputPMF_apply_fintype, Fintype.sum_prod_type, prodInputPMF_apply,
      PMF.bind_apply, tsum_fintype, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x₂ _ ↦ Finset.sum_congr rfl fun x₁ _ ↦ by ring
  have hcond_eq :
      (∑ z : 𝒳₁ × 𝒳₂, (prodInputPMF p₁ p₂ z).toReal * pmfShannonEntropyReal (Wxy z.1 z.2)) =
        ∑ x₁ : 𝒳₁, (p₁ x₁).toReal *
          ∑ x₂ : 𝒳₂, (p₂ x₂).toReal * pmfShannonEntropyReal (Wxy x₁ x₂) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x₂ _ ↦ ?_
    rw [prodInputPMF_apply, ENNReal.toReal_mul, mul_assoc]
  have hcond_swap :
      (∑ z : 𝒳₁ × 𝒳₂, (prodInputPMF p₁ p₂ z).toReal * pmfShannonEntropyReal (Wxy z.1 z.2)) =
        ∑ x₂ : 𝒳₂, (p₂ x₂).toReal *
          ∑ x₁ : 𝒳₁, (p₁ x₁).toReal * pmfShannonEntropyReal (Wxy x₁ x₂) := by
    rw [hcond_eq]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x₂ _ ↦ Finset.sum_congr rfl fun x₁ _ ↦ by ring
  have hlog2 : Real.log (2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
  constructor
  · rw [channelMutualInfo_def, hout₁, hcond_eq]
    simp_rw [channelMutualInfo_def, Finset.mul_sum]
    have hdiv₁ :
        (∑ x₁ : 𝒳₁, (p₁ x₁).toReal *
          ((pmfShannonEntropyReal (channelOutputPMF p₂ (Wxy x₁)) -
            ∑ x₂ : 𝒳₂, (p₂ x₂).toReal * pmfShannonEntropyReal (Wxy x₁ x₂)) / Real.log 2)) =
        (∑ x₁ : 𝒳₁, (p₁ x₁).toReal *
          (pmfShannonEntropyReal (channelOutputPMF p₂ (Wxy x₁)) -
            ∑ x₂ : 𝒳₂, (p₂ x₂).toReal * pmfShannonEntropyReal (Wxy x₁ x₂))) / Real.log 2 := by
      simp_rw [mul_div_assoc', ← Finset.sum_div]
    rw [hdiv₁, ← add_div]
    congr 1
    simp_rw [mul_sub, Finset.sum_sub_distrib, channelOutputPMF_def, ← Finset.mul_sum]
    ring
  · rw [channelMutualInfo_def, hout₂, hcond_swap]
    simp_rw [channelMutualInfo_def, Finset.mul_sum]
    have hdiv₂ :
        (∑ x₂ : 𝒳₂, (p₂ x₂).toReal *
          ((pmfShannonEntropyReal (channelOutputPMF p₁ (fun x₁ ↦ Wxy x₁ x₂)) -
            ∑ x₁ : 𝒳₁, (p₁ x₁).toReal * pmfShannonEntropyReal (Wxy x₁ x₂)) / Real.log 2)) =
        (∑ x₂ : 𝒳₂, (p₂ x₂).toReal *
          (pmfShannonEntropyReal (channelOutputPMF p₁ (fun x₁ ↦ Wxy x₁ x₂)) -
            ∑ x₁ : 𝒳₁, (p₁ x₁).toReal * pmfShannonEntropyReal (Wxy x₁ x₂))) / Real.log 2 := by
      simp_rw [mul_div_assoc', ← Finset.sum_div]
    rw [hdiv₂, ← add_div]
    congr 1
    simp_rw [mul_sub, Finset.sum_sub_distrib, channelOutputPMF_def, ← Finset.mul_sum]
    ring

private lemma channelMutualInfo_bind_le_sum [Fintype 𝒳₁] [Fintype 𝒳₂] {𝒴 : Type*} [Fintype 𝒴]
    (Wxy : 𝒳₁ → 𝒳₂ → PMF 𝒴) (p₁ : PMF 𝒳₁) (p₂ : PMF 𝒳₂) :
    channelMutualInfo p₁ (fun x₁ ↦ p₂.bind fun x₂ ↦ Wxy x₁ x₂) ≤
      ∑ x₂ : 𝒳₂, (p₂ x₂).toReal * channelMutualInfo p₁ (fun x₁ ↦ Wxy x₁ x₂) := by
  classical
  let R : 𝒳₁ → PMF 𝒴 := fun x₁ ↦ p₂.bind fun x₂ ↦ Wxy x₁ x₂
  let Q : 𝒳₂ → PMF 𝒴 := fun x₂ ↦ channelOutputPMF p₁ (fun x₁ ↦ Wxy x₁ x₂)
  let Pout : PMF 𝒴 := channelOutputPMF p₁ R
  let M : 𝒳₁ × 𝒳₂ × 𝒴 → ℝ :=
    fun z ↦ (p₁ z.1).toReal * (p₂ z.2.1).toReal * (Wxy z.1 z.2.1 z.2.2).toReal
  let N : 𝒳₁ × 𝒳₂ × 𝒴 → ℝ :=
    fun z ↦ if (Pout z.2.2).toReal = 0 then 0 else
      (p₁ z.1).toReal * (p₂ z.2.1).toReal * (R z.1 z.2.2).toReal * (Q z.2.1 z.2.2).toReal /
        (Pout z.2.2).toReal
  have hPout_eq_R : ∀ y : 𝒴, (Pout y).toReal = ∑ x₁ : 𝒳₁, (p₁ x₁).toReal * (R x₁ y).toReal :=
    fun y ↦ toReal_channelOutputPMF_apply p₁ R y
  have hR_real : ∀ x₁ y, (R x₁ y).toReal = ∑ x₂ : 𝒳₂, (p₂ x₂).toReal * (Wxy x₁ x₂ y).toReal := by
    intro x₁ y
    change ((p₂.bind fun x₂ ↦ Wxy x₁ x₂) y).toReal = _
    rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum fun x₂ _ ↦
      ENNReal.mul_ne_top (p₂.apply_ne_top x₂) ((Wxy x₁ x₂).apply_ne_top y)]
    exact Finset.sum_congr rfl fun x₂ _ ↦ ENNReal.toReal_mul
  have hQ_real : ∀ x₂ y, (Q x₂ y).toReal = ∑ x₁ : 𝒳₁, (p₁ x₁).toReal * (Wxy x₁ x₂ y).toReal :=
    fun x₂ y ↦ toReal_channelOutputPMF_apply p₁ (fun x₁ ↦ Wxy x₁ x₂) y
  have hPout_eq_Q : ∀ y : 𝒴, (Pout y).toReal = ∑ x₂ : 𝒳₂, (p₂ x₂).toReal * (Q x₂ y).toReal := by
    intro y
    rw [hPout_eq_R y]
    simp_rw [hR_real, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x₂ _ ↦ ?_
    rw [hQ_real, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x₁ _ ↦ by ring
  have hM0 : ∀ z, 0 ≤ M z := fun z ↦
    mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) ENNReal.toReal_nonneg
  have hN0 : ∀ z, 0 ≤ N z := fun z ↦ by
    dsimp only [N]
    split_ifs
    · exact le_rfl
    · exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg ENNReal.toReal_nonneg
        ENNReal.toReal_nonneg) ENNReal.toReal_nonneg) ENNReal.toReal_nonneg) ENNReal.toReal_nonneg
  have hsumM : ∑ z : 𝒳₁ × 𝒳₂ × 𝒴, M z = 1 := by
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, M, ← Finset.mul_sum]
    have hw : ∀ x₁ x₂, ∑ y : 𝒴, (Wxy x₁ x₂ y).toReal = 1 := fun x₁ x₂ ↦
      PMF.sum_toReal_eq_one (Wxy x₁ x₂)
    simp_rw [hw, mul_one, ← Finset.mul_sum, PMF.sum_toReal_eq_one p₂, mul_one,
      PMF.sum_toReal_eq_one p₁]
  have hsumN : ∑ z : 𝒳₁ × 𝒳₂ × 𝒴, N z = 1 := by
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    have hy_sum : ∀ y : 𝒴, (∑ x₁ : 𝒳₁, ∑ x₂ : 𝒳₂, N (x₁, x₂, y)) = (Pout y).toReal := by
      intro y
      by_cases hp : (Pout y).toReal = 0
      · simp [N, hp]
      · calc (∑ x₁ : 𝒳₁, ∑ x₂ : 𝒳₂, N (x₁, x₂, y))
            = ∑ x₁ : 𝒳₁, ∑ x₂ : 𝒳₂,
                ((p₁ x₁).toReal * (R x₁ y).toReal) * ((p₂ x₂).toReal * (Q x₂ y).toReal) /
                  (Pout y).toReal := by
              refine Finset.sum_congr rfl fun x₁ _ ↦ Finset.sum_congr rfl fun x₂ _ ↦ ?_
              dsimp only [N]; simp [hp]; ring
          _ = ∑ x₁ : 𝒳₁, ((p₁ x₁).toReal * (R x₁ y).toReal) *
                (∑ x₂ : 𝒳₂, (p₂ x₂).toReal * (Q x₂ y).toReal) / (Pout y).toReal := by
              refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
              rw [← Finset.sum_div, ← Finset.mul_sum]
          _ = (∑ x₁ : 𝒳₁, (p₁ x₁).toReal * (R x₁ y).toReal) * (Pout y).toReal /
                (Pout y).toReal := by
              rw [← hPout_eq_Q y, ← Finset.sum_div, ← Finset.sum_mul]
          _ = (Pout y).toReal := by rw [← hPout_eq_R y, mul_div_cancel_right₀ _ hp]
    calc (∑ x₁ : 𝒳₁, ∑ x₂ : 𝒳₂, ∑ y : 𝒴, N (x₁, x₂, y))
        = ∑ x₁ : 𝒳₁, ∑ y : 𝒴, ∑ x₂ : 𝒳₂, N (x₁, x₂, y) :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ y : 𝒴, ∑ x₁ : 𝒳₁, ∑ x₂ : 𝒳₂, N (x₁, x₂, y) := Finset.sum_comm
      _ = ∑ y : 𝒴, (Pout y).toReal := Finset.sum_congr rfl fun y _ ↦ hy_sum y
      _ = 1 := PMF.sum_toReal_eq_one Pout
  have hsupp : ∀ z, N z = 0 → M z = 0 := by
    rintro ⟨x₁, x₂, y⟩ hNz
    dsimp only [M, N] at hNz ⊢
    by_cases hp : (Pout y).toReal = 0
    · have h0 : (p₁ x₁).toReal * (R x₁ y).toReal = 0 := by
        have hle := Finset.single_le_sum (f := fun a ↦ (p₁ a).toReal * (R a y).toReal)
          (fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (Finset.mem_univ x₁)
        linarith [hPout_eq_R y, mul_nonneg (ENNReal.toReal_nonneg (a := p₁ x₁))
          (ENNReal.toReal_nonneg (a := R x₁ y))]
      rcases mul_eq_zero.mp h0 with hp1 | hR0
      · simp [hp1]
      · have h0' : (p₂ x₂).toReal * (Wxy x₁ x₂ y).toReal = 0 := by
          have hle := Finset.single_le_sum (f := fun b ↦ (p₂ b).toReal * (Wxy x₁ b y).toReal)
            (fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
            (Finset.mem_univ x₂)
          linarith [hR_real x₁ y, mul_nonneg (ENNReal.toReal_nonneg (a := p₂ x₂))
            (ENNReal.toReal_nonneg (a := Wxy x₁ x₂ y))]
        rcases mul_eq_zero.mp h0' with hp2 | hw0
        · simp [hp2]
        · simp [hw0]
    · simp only [hp, ↓reduceIte, div_eq_zero_iff] at hNz
      rcases hNz with hnum | hden
      · rcases mul_eq_zero.mp hnum with h12R | hQ0
        · rcases mul_eq_zero.mp h12R with h12 | hR0
          · rcases mul_eq_zero.mp h12 with hp1 | hp2
            · simp [hp1]
            · simp [hp2]
          · have h0' : (p₂ x₂).toReal * (Wxy x₁ x₂ y).toReal = 0 := by
              have hle := Finset.single_le_sum (f := fun b ↦ (p₂ b).toReal * (Wxy x₁ b y).toReal)
                (fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
                (Finset.mem_univ x₂)
              linarith [hR_real x₁ y, mul_nonneg (ENNReal.toReal_nonneg (a := p₂ x₂))
                (ENNReal.toReal_nonneg (a := Wxy x₁ x₂ y))]
            rcases mul_eq_zero.mp h0' with hp2 | hw0
            · simp [hp2]
            · simp [hw0]
        · have h0' : (p₁ x₁).toReal * (Wxy x₁ x₂ y).toReal = 0 := by
            have hle := Finset.single_le_sum (f := fun a ↦ (p₁ a).toReal * (Wxy a x₂ y).toReal)
              (fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
              (Finset.mem_univ x₁)
            linarith [hQ_real x₂ y, mul_nonneg (ENNReal.toReal_nonneg (a := p₁ x₁))
              (ENNReal.toReal_nonneg (a := Wxy x₁ x₂ y))]
          rcases mul_eq_zero.mp h0' with hp1 | hw0
          · simp [hp1]
          · simp [hw0]
      · exact False.elim hden
  have hkl : 0 ≤ discreteKLDiv M N := discreteKLDiv_nonneg hM0 hN0 hsumM hsumN hsupp
  have hkl_eq :
      discreteKLDiv M N / Real.log 2 =
        (∑ x₂ : 𝒳₂, (p₂ x₂).toReal * channelMutualInfo p₁ (fun x₁ ↦ Wxy x₁ x₂)) -
          channelMutualInfo p₁ R := by
    have hlog2 : Real.log (2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
    rw [discreteKLDiv_eq_sum]
    have hterm : ∀ x₁ x₂ y,
        M (x₁, x₂, y) * Real.log (M (x₁, x₂, y) / N (x₁, x₂, y)) =
          (p₁ x₁).toReal * (p₂ x₂).toReal * (Wxy x₁ x₂ y).toReal *
            Real.log (Wxy x₁ x₂ y).toReal -
          (p₁ x₁).toReal * (p₂ x₂).toReal * (Wxy x₁ x₂ y).toReal * Real.log (Q x₂ y).toReal -
          (p₁ x₁).toReal * (p₂ x₂).toReal * (Wxy x₁ x₂ y).toReal * Real.log (R x₁ y).toReal +
          (p₁ x₁).toReal * (p₂ x₂).toReal * (Wxy x₁ x₂ y).toReal *
            Real.log (Pout y).toReal := by
      intro x₁ x₂ y
      rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := p₁ x₁)) with hp1 | hp1_pos
      · simp [M, ← hp1]
      rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := p₂ x₂)) with hp2 | hp2_pos
      · simp [M, ← hp2]
      rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := Wxy x₁ x₂ y)) with hw | hw_pos
      · simp [M, ← hw]
      have hR_pos : 0 < (R x₁ y).toReal := by
        rw [hR_real]
        exact lt_of_lt_of_le (mul_pos hp2_pos hw_pos)
          (Finset.single_le_sum (f := fun b ↦ (p₂ b).toReal * (Wxy x₁ b y).toReal)
            (fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
            (Finset.mem_univ x₂))
      have hQ_pos : 0 < (Q x₂ y).toReal := by
        rw [hQ_real]
        exact lt_of_lt_of_le (mul_pos hp1_pos hw_pos)
          (Finset.single_le_sum (f := fun a ↦ (p₁ a).toReal * (Wxy a x₂ y).toReal)
            (fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
            (Finset.mem_univ x₁))
      have hP_pos : 0 < (Pout y).toReal := by
        rw [hPout_eq_R]
        exact lt_of_lt_of_le (mul_pos hp1_pos hR_pos)
          (Finset.single_le_sum (f := fun a ↦ (p₁ a).toReal * (R a y).toReal)
            (fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
            (Finset.mem_univ x₁))
      have hN_eq : N (x₁, x₂, y) =
          (p₁ x₁).toReal * (p₂ x₂).toReal * (R x₁ y).toReal * (Q x₂ y).toReal /
            (Pout y).toReal := by
        dsimp only [N]; simp [hP_pos.ne']
      have hfrac : M (x₁, x₂, y) / N (x₁, x₂, y) =
          ((Wxy x₁ x₂ y).toReal * (Pout y).toReal) / ((R x₁ y).toReal * (Q x₂ y).toReal) := by
        rw [hN_eq]; dsimp only [M]
        field_simp [hp1_pos.ne', hp2_pos.ne', hR_pos.ne', hQ_pos.ne', hP_pos.ne']
      rw [hfrac, Real.log_div (mul_pos hw_pos hP_pos).ne' (mul_pos hR_pos hQ_pos).ne',
        Real.log_mul hw_pos.ne' hP_pos.ne', Real.log_mul hR_pos.ne' hQ_pos.ne']
      dsimp only [M]
      ring
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have h1 :
        (∑ x₁ : 𝒳₁, ∑ x₂ : 𝒳₂, ∑ y : 𝒴,
          (p₁ x₁).toReal * (p₂ x₂).toReal * (Wxy x₁ x₂ y).toReal *
            Real.log (Wxy x₁ x₂ y).toReal) =
        -∑ x₂ : 𝒳₂, (p₂ x₂).toReal *
          ∑ x₁ : 𝒳₁, (p₁ x₁).toReal * pmfShannonEntropyReal (Wxy x₁ x₂) := by
      have hmid : ∀ x₂,
          (∑ x₁ : 𝒳₁, ∑ y : 𝒴, (p₁ x₁).toReal * (p₂ x₂).toReal * (Wxy x₁ x₂ y).toReal *
            Real.log (Wxy x₁ x₂ y).toReal) =
          -(p₂ x₂).toReal * ∑ x₁ : 𝒳₁, (p₁ x₁).toReal * pmfShannonEntropyReal (Wxy x₁ x₂) := by
        intro x₂
        simp_rw [pmfShannonEntropyReal_def, Real.negMulLog_def, Finset.mul_sum]
        exact Finset.sum_congr rfl fun x₁ _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring
      calc (∑ x₁ : 𝒳₁, ∑ x₂ : 𝒳₂, ∑ y : 𝒴,
              (p₁ x₁).toReal * (p₂ x₂).toReal * (Wxy x₁ x₂ y).toReal *
                Real.log (Wxy x₁ x₂ y).toReal)
          = ∑ x₂ : 𝒳₂, ∑ x₁ : 𝒳₁, ∑ y : 𝒴,
              (p₁ x₁).toReal * (p₂ x₂).toReal * (Wxy x₁ x₂ y).toReal *
                Real.log (Wxy x₁ x₂ y).toReal := Finset.sum_comm
        _ = ∑ x₂ : 𝒳₂, -(p₂ x₂).toReal *
              ∑ x₁ : 𝒳₁, (p₁ x₁).toReal * pmfShannonEntropyReal (Wxy x₁ x₂) :=
            Finset.sum_congr rfl fun x₂ _ ↦ hmid x₂
        _ = -∑ x₂ : 𝒳₂, (p₂ x₂).toReal *
              ∑ x₁ : 𝒳₁, (p₁ x₁).toReal * pmfShannonEntropyReal (Wxy x₁ x₂) := by
            simp_rw [neg_mul, Finset.sum_neg_distrib]
    have h2 :
        (∑ x₁ : 𝒳₁, ∑ x₂ : 𝒳₂, ∑ y : 𝒴,
          (p₁ x₁).toReal * (p₂ x₂).toReal * (Wxy x₁ x₂ y).toReal * Real.log (Q x₂ y).toReal) =
        -∑ x₂ : 𝒳₂, (p₂ x₂).toReal *
          pmfShannonEntropyReal (channelOutputPMF p₁ (fun x₁ ↦ Wxy x₁ x₂)) := by
      have hmid : ∀ x₂,
          (∑ x₁ : 𝒳₁, ∑ y : 𝒴, (p₁ x₁).toReal * (p₂ x₂).toReal * (Wxy x₁ x₂ y).toReal *
            Real.log (Q x₂ y).toReal) =
          -(p₂ x₂).toReal *
            pmfShannonEntropyReal (channelOutputPMF p₁ (fun x₁ ↦ Wxy x₁ x₂)) := by
        intro x₂
        rw [Finset.sum_comm]
        have hy : ∀ y : 𝒴,
            (∑ x₁ : 𝒳₁, (p₁ x₁).toReal * (p₂ x₂).toReal * (Wxy x₁ x₂ y).toReal *
              Real.log (Q x₂ y).toReal) =
            -(p₂ x₂).toReal * Real.negMulLog (Q x₂ y).toReal := fun y ↦ by
          have hfac : ∀ x₁ : 𝒳₁,
              (p₁ x₁).toReal * (p₂ x₂).toReal * (Wxy x₁ x₂ y).toReal * Real.log (Q x₂ y).toReal =
              ((p₁ x₁).toReal * (Wxy x₁ x₂ y).toReal) *
                ((p₂ x₂).toReal * Real.log (Q x₂ y).toReal) :=
            fun _ ↦ by ring
          simp_rw [hfac, ← Finset.sum_mul, ← hQ_real x₂ y, Real.negMulLog_def]
          ring
        simp_rw [hy, ← Finset.mul_sum, pmfShannonEntropyReal_def]
        rfl
      calc (∑ x₁ : 𝒳₁, ∑ x₂ : 𝒳₂, ∑ y : 𝒴,
              (p₁ x₁).toReal * (p₂ x₂).toReal * (Wxy x₁ x₂ y).toReal * Real.log (Q x₂ y).toReal)
          = ∑ x₂ : 𝒳₂, ∑ x₁ : 𝒳₁, ∑ y : 𝒴,
              (p₁ x₁).toReal * (p₂ x₂).toReal * (Wxy x₁ x₂ y).toReal *
                Real.log (Q x₂ y).toReal := Finset.sum_comm
        _ = ∑ x₂ : 𝒳₂, -(p₂ x₂).toReal *
              pmfShannonEntropyReal (channelOutputPMF p₁ (fun x₁ ↦ Wxy x₁ x₂)) :=
            Finset.sum_congr rfl fun x₂ _ ↦ hmid x₂
        _ = -∑ x₂ : 𝒳₂, (p₂ x₂).toReal *
              pmfShannonEntropyReal (channelOutputPMF p₁ (fun x₁ ↦ Wxy x₁ x₂)) := by
            simp_rw [neg_mul, Finset.sum_neg_distrib]
    have h3 :
        (∑ x₁ : 𝒳₁, ∑ x₂ : 𝒳₂, ∑ y : 𝒴,
          (p₁ x₁).toReal * (p₂ x₂).toReal * (Wxy x₁ x₂ y).toReal * Real.log (R x₁ y).toReal) =
        -∑ x₁ : 𝒳₁, (p₁ x₁).toReal * pmfShannonEntropyReal (R x₁) := by
      have hmid : ∀ x₁,
          (∑ x₂ : 𝒳₂, ∑ y : 𝒴, (p₁ x₁).toReal * (p₂ x₂).toReal * (Wxy x₁ x₂ y).toReal *
            Real.log (R x₁ y).toReal) =
          -(p₁ x₁).toReal * pmfShannonEntropyReal (R x₁) := fun x₁ ↦ by
        rw [Finset.sum_comm]
        have hy : ∀ y : 𝒴,
            (∑ x₂ : 𝒳₂, (p₁ x₁).toReal * (p₂ x₂).toReal * (Wxy x₁ x₂ y).toReal *
              Real.log (R x₁ y).toReal) =
            -(p₁ x₁).toReal * Real.negMulLog (R x₁ y).toReal := fun y ↦ by
          have hfac : ∀ x₂ : 𝒳₂,
              (p₁ x₁).toReal * (p₂ x₂).toReal * (Wxy x₁ x₂ y).toReal * Real.log (R x₁ y).toReal =
              ((p₂ x₂).toReal * (Wxy x₁ x₂ y).toReal) *
                ((p₁ x₁).toReal * Real.log (R x₁ y).toReal) :=
            fun _ ↦ by ring
          simp_rw [hfac, ← Finset.sum_mul, ← hR_real x₁ y, Real.negMulLog_def]
          ring
        simp_rw [hy, ← Finset.mul_sum, pmfShannonEntropyReal_def]
      simp_rw [hmid, neg_mul, Finset.sum_neg_distrib]
    have h4 :
        (∑ x₁ : 𝒳₁, ∑ x₂ : 𝒳₂, ∑ y : 𝒴,
          (p₁ x₁).toReal * (p₂ x₂).toReal * (Wxy x₁ x₂ y).toReal * Real.log (Pout y).toReal) =
        -pmfShannonEntropyReal Pout := by
      have hswap :
          (∑ x₁ : 𝒳₁, ∑ x₂ : 𝒳₂, ∑ y : 𝒴,
            (p₁ x₁).toReal * (p₂ x₂).toReal * (Wxy x₁ x₂ y).toReal * Real.log (Pout y).toReal) =
          ∑ y : 𝒴, ∑ x₁ : 𝒳₁, ∑ x₂ : 𝒳₂,
            (p₁ x₁).toReal * (p₂ x₂).toReal * (Wxy x₁ x₂ y).toReal * Real.log (Pout y).toReal := by
        calc (∑ x₁ : 𝒳₁, ∑ x₂ : 𝒳₂, ∑ y : 𝒴,
                (p₁ x₁).toReal * (p₂ x₂).toReal * (Wxy x₁ x₂ y).toReal *
                  Real.log (Pout y).toReal)
            = ∑ x₁ : 𝒳₁, ∑ y : 𝒴, ∑ x₂ : 𝒳₂,
                (p₁ x₁).toReal * (p₂ x₂).toReal * (Wxy x₁ x₂ y).toReal *
                  Real.log (Pout y).toReal := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          _ = ∑ y : 𝒴, ∑ x₁ : 𝒳₁, ∑ x₂ : 𝒳₂,
                (p₁ x₁).toReal * (p₂ x₂).toReal * (Wxy x₁ x₂ y).toReal *
                  Real.log (Pout y).toReal := Finset.sum_comm
      rw [hswap, pmfShannonEntropyReal_def, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      have hfac : ∀ x₁ x₂,
          (p₁ x₁).toReal * (p₂ x₂).toReal * (Wxy x₁ x₂ y).toReal * Real.log (Pout y).toReal =
          ((p₁ x₁).toReal * ((p₂ x₂).toReal * (Wxy x₁ x₂ y).toReal)) *
            Real.log (Pout y).toReal := fun _ _ ↦ by ring
      simp_rw [hfac, ← Finset.sum_mul, ← Finset.mul_sum, ← hR_real, ← hPout_eq_R y,
        Real.negMulLog_def]
      ring
    rw [h1, h2, h3, h4]
    simp_rw [channelMutualInfo_def, Finset.mul_sum]
    have hdiv_sum :
        (∑ x₂ : 𝒳₂, (p₂ x₂).toReal *
          ((pmfShannonEntropyReal (channelOutputPMF p₁ (fun x₁ ↦ Wxy x₁ x₂)) -
            ∑ x₁ : 𝒳₁, (p₁ x₁).toReal * pmfShannonEntropyReal (Wxy x₁ x₂)) / Real.log 2)) =
        (∑ x₂ : 𝒳₂, (p₂ x₂).toReal *
          (pmfShannonEntropyReal (channelOutputPMF p₁ (fun x₁ ↦ Wxy x₁ x₂)) -
            ∑ x₁ : 𝒳₁, (p₁ x₁).toReal * pmfShannonEntropyReal (Wxy x₁ x₂))) / Real.log 2 := by
      simp_rw [mul_div_assoc', ← Finset.sum_div]
    rw [hdiv_sum]
    change _ = _ - (pmfShannonEntropyReal Pout -
      ∑ x₁ : 𝒳₁, (p₁ x₁).toReal * pmfShannonEntropyReal (R x₁)) / Real.log 2
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum]
    field_simp [hlog2]
    ring
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  linarith [div_nonneg hkl hlog2.le]

/-- Chain-rule identity at the intended receiver:
`I(X₁, X₂; Y₁) = I(X₁; Y₁) + I(X₂; Y₁ | X₁)`. -/
theorem jointMutualInfoReceiver_eq_marginal_add_cond₂ [Fintype 𝒳₁] [Fintype 𝒳₂] [Fintype 𝒴₁]
    (W : DiscreteWTHI 𝒳₁ 𝒳₂ 𝒴₁ 𝒴₂) (p₁ : PMF 𝒳₁) (p₂ : PMF 𝒳₂) :
    jointMutualInfoReceiver W p₁ p₂ =
      marginalMutualInfoReceiver W p₁ p₂ + condMutualInfo₂Receiver W p₁ p₂ := by
  rw [jointMutualInfoReceiver_def, marginalMutualInfoReceiver_def, condMutualInfo₂Receiver_def]
  exact (prod_joint_channel_entropy (receiverChannel W) p₁ p₂).1

/-- Chain-rule identity at the intended receiver:
`I(X₁, X₂; Y₁) = I(X₂; Y₁) + I(X₁; Y₁ | X₂)`. -/
theorem jointMutualInfoReceiver_eq_marginal₂_add_cond₁ [Fintype 𝒳₁] [Fintype 𝒳₂] [Fintype 𝒴₁]
    (W : DiscreteWTHI 𝒳₁ 𝒳₂ 𝒴₁ 𝒴₂) (p₁ : PMF 𝒳₁) (p₂ : PMF 𝒳₂) :
    jointMutualInfoReceiver W p₁ p₂ =
      channelMutualInfo p₂ (fun x₂ ↦ p₁.bind fun x₁ ↦ receiverChannel W x₁ x₂) +
        condMutualInfo₁Receiver W p₁ p₂ := by
  rw [jointMutualInfoReceiver_def, condMutualInfo₁Receiver_def]
  exact (prod_joint_channel_entropy (receiverChannel W) p₁ p₂).2

/-- Chain-rule identity at the eavesdropper:
`I(X₁, X₂; Y₂) = I(X₁; Y₂) + I(X₂; Y₂ | X₁)`. -/
theorem jointMutualInfoEavesdropper_eq_marginal_add_cond₂ [Fintype 𝒳₁] [Fintype 𝒳₂] [Fintype 𝒴₂]
    (W : DiscreteWTHI 𝒳₁ 𝒳₂ 𝒴₁ 𝒴₂) (p₁ : PMF 𝒳₁) (p₂ : PMF 𝒳₂) :
    jointMutualInfoEavesdropper W p₁ p₂ =
      marginalMutualInfoEavesdropper W p₁ p₂ + condMutualInfo₂Eavesdropper W p₁ p₂ := by
  rw [jointMutualInfoEavesdropper_def, marginalMutualInfoEavesdropper_def,
    condMutualInfo₂Eavesdropper_def]
  exact (prod_joint_channel_entropy (eavesdropperChannel W) p₁ p₂).1

/-- Chain-rule identity at the eavesdropper:
`I(X₁, X₂; Y₂) = I(X₂; Y₂) + I(X₁; Y₂ | X₂)`. -/
theorem jointMutualInfoEavesdropper_eq_marginal₂_add_cond₁ [Fintype 𝒳₁] [Fintype 𝒳₂] [Fintype 𝒴₂]
    (W : DiscreteWTHI 𝒳₁ 𝒳₂ 𝒴₁ 𝒴₂) (p₁ : PMF 𝒳₁) (p₂ : PMF 𝒳₂) :
    jointMutualInfoEavesdropper W p₁ p₂ =
      channelMutualInfo p₂ (fun x₂ ↦ p₁.bind fun x₁ ↦ eavesdropperChannel W x₁ x₂) +
        condMutualInfo₁Eavesdropper W p₁ p₂ := by
  rw [jointMutualInfoEavesdropper_def, condMutualInfo₁Eavesdropper_def]
  exact (prod_joint_channel_entropy (eavesdropperChannel W) p₁ p₂).2

/-- Conditioning increases mutual information under independent inputs:
`I(X₁; Y₁) ≤ I(X₁; Y₁ | X₂)`. -/
theorem marginalMutualInfoReceiver_le_condMutualInfo₁ [Fintype 𝒳₁] [Fintype 𝒳₂] [Fintype 𝒴₁]
    (W : DiscreteWTHI 𝒳₁ 𝒳₂ 𝒴₁ 𝒴₂) (p₁ : PMF 𝒳₁) (p₂ : PMF 𝒳₂) :
    marginalMutualInfoReceiver W p₁ p₂ ≤ condMutualInfo₁Receiver W p₁ p₂ := by
  rw [marginalMutualInfoReceiver_def, condMutualInfo₁Receiver_def]
  exact channelMutualInfo_bind_le_sum (receiverChannel W) p₁ p₂

/-- Conditioning increases mutual information under independent inputs at the eavesdropper:
`I(X₁; Y₂) ≤ I(X₁; Y₂ | X₂)`. -/
theorem marginalMutualInfoEavesdropper_le_condMutualInfo₁ [Fintype 𝒳₁] [Fintype 𝒳₂] [Fintype 𝒴₂]
    (W : DiscreteWTHI 𝒳₁ 𝒳₂ 𝒴₁ 𝒴₂) (p₁ : PMF 𝒳₁) (p₂ : PMF 𝒳₂) :
    marginalMutualInfoEavesdropper W p₁ p₂ ≤ condMutualInfo₁Eavesdropper W p₁ p₂ := by
  rw [marginalMutualInfoEavesdropper_def, condMutualInfo₁Eavesdropper_def]
  exact channelMutualInfo_bind_le_sum (eavesdropperChannel W) p₁ p₂

end MutualInfoIdentities

/-! ### Geometric interpretations: very strong, strong, and weak interference -/

section GeometricRegimes

/-- Closed-form strong-interference secrecy rate for fixed mutual informations (`Section IV-B`). -/
def strongInterferenceClosedForm (i1g2_1 i12_1 i1_2 i12_2 : ℝ) : ℝ :=
  max (min (i12_1 - i12_2) (i1g2_1 - i1_2)) 0

/-- Definitional unfolding of `strongInterferenceClosedForm`. -/
lemma strongInterferenceClosedForm_def (i1g2_1 i12_1 i1_2 i12_2 : ℝ) :
    strongInterferenceClosedForm i1g2_1 i12_1 i1_2 i12_2 =
      max (min (i12_1 - i12_2) (i1g2_1 - i1_2)) 0 := rfl

/-- Closed-form weak-interference secrecy rate `max Δ₁ Δ₂` (`Section IV-C`). -/
def weakInterferenceClosedForm (i1g2_1 i1_1 i1g2_2 i1_2 : ℝ) : ℝ :=
  max (i1g2_1 - i1g2_2) (i1_1 - i1_2)

/-- Definitional unfolding of `weakInterferenceClosedForm`. -/
lemma weakInterferenceClosedForm_def (i1g2_1 i1_1 i1g2_2 i1_2 : ℝ) :
    weakInterferenceClosedForm i1g2_1 i1_1 i1g2_2 i1_2 =
      max (i1g2_1 - i1g2_2) (i1_1 - i1_2) := rfl

section RegionEvaluations

private lemma regionSecrecyRate_nonneg (r1Set r2Set : Set (ℝ × ℝ)) :
    0 ≤ regionSecrecyRate r1Set r2Set := by
  rw [regionSecrecyRate_def]
  exact Real.sSup_nonneg fun rs ⟨_, _, _, hrs0, _⟩ ↦ hrs0

/-- Under very strong interference (`I(X₁; Y₂) ≥ I(X₁; Y₁ | X₂)`), `regionSecrecyRate = 0`. -/
theorem regionSecrecyRate_eq_zero_of_veryStrong (i1g2₁ i2g1₁ i12₁ i1₁ i1g2₂ i2g1₂ i12₂ i1₂ : ℝ)
    (hchain₁ : i1₁ ≤ i1g2₁)
    (hchain₂ : i1₂ ≤ i1g2₂)
    (hsum₂ : i12₂ = i1₂ + i2g1₂)
    (hvs : i1g2₁ ≤ i1₂) :
    regionSecrecyRate (closedMacRegion i1g2₁ i2g1₁ i12₁ ∪ closedSingleRegion i1₁ i2g1₁)
        (openMacRegion i1g2₂ i2g1₂ i12₂ ∪ openSingleRegion i1₂ i2g1₂) = 0 := by
  refine le_antisymm ?_ (regionSecrecyRate_nonneg _ _)
  rw [regionSecrecyRate_def]
  refine Real.sSup_le ?_ le_rfl
  rintro rs ⟨r1, r2, r1d, hrs0, hr1d0, hrs, hr1_mem, hr2_nmem⟩
  have hr1_le : r1 ≤ i1g2₁ := by
    rcases hr1_mem with hmac | hsing
    · exact (mem_closedMacRegion_iff.mp hmac).2.2.1
    · exact (mem_closedSingleRegion_iff.mp hsing).2.2.1.trans hchain₁
  have hr2_ge0 : 0 ≤ r2 := by
    rcases hr1_mem with hmac | hsing
    · exact (mem_closedMacRegion_iff.mp hmac).2.1
    · exact (mem_closedSingleRegion_iff.mp hsing).2.1
  by_contra hrs_pos
  push Not at hrs_pos
  have hr1d_lt : r1d < i1₂ := by linarith
  apply hr2_nmem
  by_cases hr2_le : r2 ≤ i2g1₂
  · exact Or.inl (mem_openMacRegion_iff.mpr
      ⟨hr1d0, hr2_ge0, hr1d_lt.trans_le hchain₂, hr2_le, by linarith⟩)
  · exact Or.inr (mem_openSingleRegion_iff.mpr ⟨hr1d0, hr2_ge0, hr1d_lt, not_le.mp hr2_le⟩)

/-- Under strong interference (`I(X₁; Y₁ | X₂) ≤ I(X₁; Y₂ | X₂)` and
`I(X₂; Y₂ | X₁) ≤ I(X₂; Y₁ | X₁)`), `regionSecrecyRate` equals `strongInterferenceClosedForm`. -/
theorem regionSecrecyRate_eq_strongInterference (i1g2₁ i2g1₁ i12₁ i1₁ i1g2₂ i2g1₂ i12₂ i1₂ : ℝ)
    (h1g2₁ : 0 ≤ i1g2₁) (h1₂ : 0 ≤ i1₂)
    (hchain₁ : i1₁ ≤ i1g2₁) (hsum₁ : i12₁ = i1₁ + i2g1₁)
    (hsum₂ : i12₂ = i1₂ + i2g1₂)
    (hs₁ : i1g2₁ ≤ i1g2₂) (hs₂ : i2g1₂ ≤ i2g1₁)
    (hcorner : i1g2₁ ≤ i12₁) :
    regionSecrecyRate (closedMacRegion i1g2₁ i2g1₁ i12₁ ∪ closedSingleRegion i1₁ i2g1₁)
        (openMacRegion i1g2₂ i2g1₂ i12₂ ∪ openSingleRegion i1₂ i2g1₂) =
      strongInterferenceClosedForm i1g2₁ i12₁ i1₂ i12₂ := by
  rw [strongInterferenceClosedForm_def]
  set R₁ : Set (ℝ × ℝ) := closedMacRegion i1g2₁ i2g1₁ i12₁ ∪ closedSingleRegion i1₁ i2g1₁
  set R₂ : Set (ℝ × ℝ) := openMacRegion i1g2₂ i2g1₂ i12₂ ∪ openSingleRegion i1₂ i2g1₂
  set T : Set ℝ := {rs : ℝ | ∃ r1 r2 r1d : ℝ, 0 ≤ rs ∧ 0 ≤ r1d ∧ rs + r1d = r1 ∧
    (r1, r2) ∈ R₁ ∧ (r1d, r2) ∉ R₂}
  have hbd : BddAbove T := by
    refine ⟨max i1g2₁ i1₁, ?_⟩
    rintro rs ⟨r1, r2, r1d, _, hr1d0, hrs, hr1_mem, _⟩
    rcases hr1_mem with hmac | hsing
    · rw [mem_closedMacRegion_iff] at hmac; linarith [le_max_left i1g2₁ i1₁]
    · rw [mem_closedSingleRegion_iff] at hsing; linarith [le_max_right i1g2₁ i1₁]
  refine le_antisymm ?_ ?_
  · rw [regionSecrecyRate_def]
    refine Real.sSup_le ?_ (le_max_right _ _)
    rintro rs ⟨r1, r2, r1d, hrs0, hr1d0, hrs, hr1_mem, hr2_nmem⟩
    rcases hr1_mem with hmac₁ | hsing₁
    · rw [mem_closedMacRegion_iff] at hmac₁
      obtain ⟨hr1_0, hr2_0, hr1_le, hr2_le, hsum_le⟩ := hmac₁
      by_cases hrs_gt : 0 < rs
      · have hcase : (r2 ≤ i2g1₂ ∧ i12₂ ≤ r1d + r2) ∨ (i2g1₂ < r2 ∧ i1₂ ≤ r1d) := by
          by_cases hr2_le2 : r2 ≤ i2g1₂
          · left; refine ⟨hr2_le2, ?_⟩
            by_contra hlt; push Not at hlt
            exact hr2_nmem (Or.inl (mem_openMacRegion_iff.mpr
              ⟨hr1d0, hr2_0, by linarith, hr2_le2, hlt⟩))
          · right; refine ⟨not_le.mp hr2_le2, ?_⟩
            by_contra hlt; push Not at hlt
            exact hr2_nmem (Or.inr (mem_openSingleRegion_iff.mpr
              ⟨hr1d0, hr2_0, hlt, not_le.mp hr2_le2⟩))
        rcases hcase with ⟨hr2_le2, hmac_bd⟩ | ⟨hr2_gt2, hsing_bd⟩
        · have h1 : rs ≤ i12₁ - i12₂ := by linarith
          have h2 : rs ≤ i1g2₁ - i1₂ := by linarith
          exact le_trans (le_min h1 h2) (le_max_left _ _)
        · have h2 : rs ≤ i1g2₁ - i1₂ := by linarith
          have h1 : rs ≤ i12₁ - i12₂ := by linarith
          exact le_trans (le_min h1 h2) (le_max_left _ _)
      · exact (not_lt.mp hrs_gt).trans (le_max_right _ _)
    · rw [mem_closedSingleRegion_iff] at hsing₁
      obtain ⟨hr1_0, hr2_0, hr1_le, hr2_gt⟩ := hsing₁
      have hr2_gt2 : i2g1₂ < r2 := hs₂.trans_lt hr2_gt
      have hr1d_ge : i1₂ ≤ r1d := by
        by_contra hlt; push Not at hlt
        exact hr2_nmem (Or.inr (mem_openSingleRegion_iff.mpr ⟨hr1d0, hr2_0, hlt, hr2_gt2⟩))
      have h1 : rs ≤ i12₁ - i12₂ := by linarith
      have h2 : rs ≤ i1g2₁ - i1₂ := by linarith
      exact le_trans (le_min h1 h2) (le_max_left _ _)
  · refine max_le ?_ (regionSecrecyRate_nonneg _ _)
    by_cases hpos : 0 ≤ min (i12₁ - i12₂) (i1g2₁ - i1₂)
    · set m : ℝ := min (i12₁ - i12₂) (i1g2₁ - i1₂)
      set r1d_opt : ℝ := i1g2₁ - m
      set r2_opt : ℝ := i12₁ - i1g2₁
      have hr1d_ge0 : 0 ≤ r1d_opt := by
        dsimp [r1d_opt, m]; linarith [min_le_right (i12₁ - i12₂) (i1g2₁ - i1₂)]
      have hr2_ge0 : 0 ≤ r2_opt := by dsimp [r2_opt]; linarith
      have hr2_le1 : r2_opt ≤ i2g1₁ := by dsimp [r2_opt]; linarith
      have hsum_eq : i1g2₁ + r2_opt = i12₁ := by dsimp [r2_opt]; ring
      have hr1_mem : (i1g2₁, r2_opt) ∈ R₁ :=
        Or.inl (mem_closedMacRegion_iff.mpr ⟨h1g2₁, hr2_ge0, le_rfl, hr2_le1, hsum_eq.le⟩)
      have hr2_nmem : (r1d_opt, r2_opt) ∉ R₂ := by
        rintro (hmac | hsing)
        · rw [mem_openMacRegion_iff] at hmac
          have : i12₂ ≤ r1d_opt + r2_opt := by
            dsimp [r1d_opt, r2_opt, m]; linarith [min_le_left (i12₁ - i12₂) (i1g2₁ - i1₂)]
          linarith
        · rw [mem_openSingleRegion_iff] at hsing
          have : i1₂ ≤ r1d_opt := by
            dsimp [r1d_opt, m]; linarith [min_le_right (i12₁ - i12₂) (i1g2₁ - i1₂)]
          linarith
      rw [regionSecrecyRate_def]
      exact le_csSup hbd ⟨i1g2₁, r2_opt, r1d_opt, hpos, hr1d_ge0, by dsimp [r1d_opt]; ring,
        hr1_mem, hr2_nmem⟩
    · exact le_trans (not_le.mp hpos).le (regionSecrecyRate_nonneg _ _)

/-- Under weak interference (`I(X₁; Y₂ | X₂) ≤ I(X₁; Y₁ | X₂)` and
`I(X₂; Y₁ | X₁) ≤ I(X₂; Y₂ | X₁)`), `regionSecrecyRate` equals `weakInterferenceClosedForm`. -/
theorem regionSecrecyRate_eq_weakInterference (i1g2₁ i2g1₁ i12₁ i1₁ i1g2₂ i2g1₂ i12₂ i1₂ : ℝ)
    (h1g2₁ : 0 ≤ i1g2₁) (h2g1₁ : 0 ≤ i2g1₁) (h1₁ : 0 ≤ i1₁)
    (h1g2₂ : 0 ≤ i1g2₂) (h1₂ : 0 ≤ i1₂)
    (hchain₁ : i1₁ ≤ i1g2₁) (hsum₁ : i12₁ = i1₁ + i2g1₁)
    (hchain₂ : i1₂ ≤ i1g2₂) (hsum₂ : i12₂ = i1₂ + i2g1₂)
    (hw₁ : i1g2₂ ≤ i1g2₁) (hw₂ : i2g1₁ ≤ i2g1₂) (hcorner : i1g2₁ ≤ i12₁) :
    regionSecrecyRate (closedMacRegion i1g2₁ i2g1₁ i12₁ ∪ closedSingleRegion i1₁ i2g1₁)
        (openMacRegion i1g2₂ i2g1₂ i12₂ ∪ openSingleRegion i1₂ i2g1₂) =
      weakInterferenceClosedForm i1g2₁ i1₁ i1g2₂ i1₂ := by
  rw [weakInterferenceClosedForm_def]
  set R₁ : Set (ℝ × ℝ) := closedMacRegion i1g2₁ i2g1₁ i12₁ ∪ closedSingleRegion i1₁ i2g1₁
  set R₂ : Set (ℝ × ℝ) := openMacRegion i1g2₂ i2g1₂ i12₂ ∪ openSingleRegion i1₂ i2g1₂
  set T : Set ℝ := {rs : ℝ | ∃ r1 r2 r1d : ℝ, 0 ≤ rs ∧ 0 ≤ r1d ∧ rs + r1d = r1 ∧
    (r1, r2) ∈ R₁ ∧ (r1d, r2) ∉ R₂}
  have hbd : BddAbove T := by
    refine ⟨max i1g2₁ i1₁, ?_⟩
    rintro rs ⟨r1, r2, r1d, _, hr1d0, hrs, hr1_mem, _⟩
    rcases hr1_mem with hmac | hsing
    · rw [mem_closedMacRegion_iff] at hmac; linarith [le_max_left i1g2₁ i1₁]
    · rw [mem_closedSingleRegion_iff] at hsing; linarith [le_max_right i1g2₁ i1₁]
  refine le_antisymm ?_ ?_
  · rw [regionSecrecyRate_def]
    refine Real.sSup_le ?_ (le_trans (sub_nonneg.mpr hw₁) (le_max_left _ _))
    rintro rs ⟨r1, r2, r1d, hrs0, hr1d0, hrs, hr1_mem, hr2_nmem⟩
    rcases hr1_mem with hmac₁ | hsing₁
    · rw [mem_closedMacRegion_iff] at hmac₁
      obtain ⟨hr1_0, hr2_0, hr1_le, hr2_le, hsum_le⟩ := hmac₁
      have hr2_le2 : r2 ≤ i2g1₂ := hr2_le.trans hw₂
      have hr1d_ge : i1g2₂ ≤ r1d ∨ i12₂ ≤ r1d + r2 := by
        by_contra hnot; push Not at hnot
        exact hr2_nmem (Or.inl (mem_openMacRegion_iff.mpr
          ⟨hr1d0, hr2_0, hnot.1, hr2_le2, hnot.2⟩))
      rcases hr1d_ge with hr1d_big | hsum_big
      · exact le_trans (by linarith) (le_max_left _ _)
      · exact le_trans (by linarith) (le_max_right _ _)
    · rw [mem_closedSingleRegion_iff] at hsing₁
      obtain ⟨hr1_0, hr2_0, hr1_le, hr2_gt⟩ := hsing₁
      by_cases hr2_le2 : r2 ≤ i2g1₂
      · have hr1d_ge : i1g2₂ ≤ r1d ∨ i12₂ ≤ r1d + r2 := by
          by_contra hnot; push Not at hnot
          exact hr2_nmem (Or.inl (mem_openMacRegion_iff.mpr
            ⟨hr1d0, hr2_0, hnot.1, hr2_le2, hnot.2⟩))
        rcases hr1d_ge with hr1d_big | hsum_big
        · exact le_trans (by linarith) (le_max_left _ _)
        · exact le_trans (by linarith) (le_max_right _ _)
      · have hr1d_ge : i1₂ ≤ r1d := by
          by_contra hlt; push Not at hlt
          exact hr2_nmem (Or.inr (mem_openSingleRegion_iff.mpr
            ⟨hr1d0, hr2_0, hlt, not_le.mp hr2_le2⟩))
        exact le_trans (by linarith) (le_max_right _ _)
  · refine max_le ?_ ?_
    · have h1 : 0 ≤ i1g2₁ - i1g2₂ := sub_nonneg.mpr hw₁
      have hr1_mem : (i1g2₁, 0) ∈ R₁ :=
        Or.inl (mem_closedMacRegion_iff.mpr ⟨h1g2₁, le_rfl, le_rfl, h2g1₁, by linarith⟩)
      have hr2_nmem : (i1g2₂, 0) ∉ R₂ := by
        rintro (hmac | hsing)
        · rw [mem_openMacRegion_iff] at hmac; exact lt_irrefl _ hmac.2.2.1
        · rw [mem_openSingleRegion_iff] at hsing; linarith
      rw [regionSecrecyRate_def]
      exact le_csSup hbd ⟨i1g2₁, 0, i1g2₂, h1, h1g2₂, by ring, hr1_mem, hr2_nmem⟩
    · by_cases h2 : 0 ≤ i1₁ - i1₂
      · have hr1_mem : (i1₁, i2g1₁ + i2g1₂ + 1) ∈ R₁ :=
          Or.inr (mem_closedSingleRegion_iff.mpr ⟨h1₁, by linarith, le_rfl, by linarith⟩)
        have hr2_nmem : (i1₂, i2g1₁ + i2g1₂ + 1) ∉ R₂ := by
          rintro (hmac | hsing)
          · rw [mem_openMacRegion_iff] at hmac; linarith
          · rw [mem_openSingleRegion_iff] at hsing; exact lt_irrefl _ hsing.2.2.1
        rw [regionSecrecyRate_def]
        exact le_csSup hbd ⟨i1₁, i2g1₁ + i2g1₂ + 1, i1₂, h2, h1₂, by ring, hr1_mem, hr2_nmem⟩
      · exact le_trans (not_le.mp h2).le (regionSecrecyRate_nonneg _ _)

end RegionEvaluations

section DiscreteWTHIRegimes

section Helpers
variable {𝒳₁ 𝒳₂ 𝒴₁ 𝒴₂ : Type*} [Fintype 𝒳₁] [Fintype 𝒳₂]

private lemma condMutualInfo₁Receiver_nonneg [Fintype 𝒴₁] (W : DiscreteWTHI 𝒳₁ 𝒳₂ 𝒴₁ 𝒴₂)
    (p₁ : PMF 𝒳₁) (p₂ : PMF 𝒳₂) : 0 ≤ condMutualInfo₁Receiver W p₁ p₂ := by
  rw [condMutualInfo₁Receiver_def]
  exact Finset.sum_nonneg fun x₂ _ ↦ mul_nonneg ENNReal.toReal_nonneg (channelMutualInfo_nonneg _ _)

private lemma condMutualInfo₂Receiver_nonneg [Fintype 𝒴₁] (W : DiscreteWTHI 𝒳₁ 𝒳₂ 𝒴₁ 𝒴₂)
    (p₁ : PMF 𝒳₁) (p₂ : PMF 𝒳₂) : 0 ≤ condMutualInfo₂Receiver W p₁ p₂ := by
  rw [condMutualInfo₂Receiver_def]
  exact Finset.sum_nonneg fun x₁ _ ↦ mul_nonneg ENNReal.toReal_nonneg (channelMutualInfo_nonneg _ _)

omit [Fintype 𝒳₂] in
private lemma marginalMutualInfoReceiver_nonneg [Fintype 𝒴₁] (W : DiscreteWTHI 𝒳₁ 𝒳₂ 𝒴₁ 𝒴₂)
    (p₁ : PMF 𝒳₁) (p₂ : PMF 𝒳₂) : 0 ≤ marginalMutualInfoReceiver W p₁ p₂ := by
  rw [marginalMutualInfoReceiver_def]; exact channelMutualInfo_nonneg _ _

private lemma condMutualInfo₁Eavesdropper_nonneg [Fintype 𝒴₂] (W : DiscreteWTHI 𝒳₁ 𝒳₂ 𝒴₁ 𝒴₂)
    (p₁ : PMF 𝒳₁) (p₂ : PMF 𝒳₂) : 0 ≤ condMutualInfo₁Eavesdropper W p₁ p₂ := by
  rw [condMutualInfo₁Eavesdropper_def]
  exact Finset.sum_nonneg fun x₂ _ ↦ mul_nonneg ENNReal.toReal_nonneg (channelMutualInfo_nonneg _ _)

omit [Fintype 𝒳₂] in
private lemma marginalMutualInfoEavesdropper_nonneg [Fintype 𝒴₂] (W : DiscreteWTHI 𝒳₁ 𝒳₂ 𝒴₁ 𝒴₂)
    (p₁ : PMF 𝒳₁) (p₂ : PMF 𝒳₂) : 0 ≤ marginalMutualInfoEavesdropper W p₁ p₂ := by
  rw [marginalMutualInfoEavesdropper_def]; exact channelMutualInfo_nonneg _ _

private lemma condMutualInfo₁Receiver_le_joint [Fintype 𝒴₁] (W : DiscreteWTHI 𝒳₁ 𝒳₂ 𝒴₁ 𝒴₂)
    (p₁ : PMF 𝒳₁) (p₂ : PMF 𝒳₂) :
    condMutualInfo₁Receiver W p₁ p₂ ≤ jointMutualInfoReceiver W p₁ p₂ := by
  rw [jointMutualInfoReceiver_eq_marginal₂_add_cond₁]
  linarith [channelMutualInfo_nonneg p₂ (fun x₂ ↦ p₁.bind fun x₁ ↦ receiverChannel W x₁ x₂)]

end Helpers

variable {𝒳₁ 𝒳₂ 𝒴₁ 𝒴₂ : Type*} [Fintype 𝒳₁] [Fintype 𝒳₂] [Fintype 𝒴₁] [Fintype 𝒴₂]

/-- Very strong interference condition (`Section IV-A`): `I(X₁; Y₁ | X₂) ≤ I(X₁; Y₂)` for all
product input distributions `(p₁, p₂)`. -/
def IsVeryStrongInterference (W : DiscreteWTHI 𝒳₁ 𝒳₂ 𝒴₁ 𝒴₂) : Prop :=
  ∀ (p₁ : PMF 𝒳₁) (p₂ : PMF 𝒳₂),
    condMutualInfo₁Receiver W p₁ p₂ ≤ marginalMutualInfoEavesdropper W p₁ p₂

lemma isVeryStrongInterference_def (W : DiscreteWTHI 𝒳₁ 𝒳₂ 𝒴₁ 𝒴₂) :
    IsVeryStrongInterference W =
      ∀ (p₁ : PMF 𝒳₁) (p₂ : PMF 𝒳₂),
        condMutualInfo₁Receiver W p₁ p₂ ≤ marginalMutualInfoEavesdropper W p₁ p₂ := rfl

@[simp, grind =] theorem isVeryStrongInterference_iff {W : DiscreteWTHI 𝒳₁ 𝒳₂ 𝒴₁ 𝒴₂} :
    IsVeryStrongInterference W ↔
      ∀ (p₁ : PMF 𝒳₁) (p₂ : PMF 𝒳₂),
        condMutualInfo₁Receiver W p₁ p₂ ≤ marginalMutualInfoEavesdropper W p₁ p₂ := Iff.rfl

/-- Strong interference condition (Eq. (11), Section IV-B):
`I(X₁; Y₁ | X₂) ≤ I(X₁; Y₂ | X₂)` and `I(X₂; Y₂ | X₁) ≤ I(X₂; Y₁ | X₁)` for all `(p₁, p₂)`. -/
def IsStrongInterference (W : DiscreteWTHI 𝒳₁ 𝒳₂ 𝒴₁ 𝒴₂) : Prop :=
  ∀ (p₁ : PMF 𝒳₁) (p₂ : PMF 𝒳₂),
    condMutualInfo₁Receiver W p₁ p₂ ≤ condMutualInfo₁Eavesdropper W p₁ p₂ ∧
      condMutualInfo₂Eavesdropper W p₁ p₂ ≤ condMutualInfo₂Receiver W p₁ p₂

lemma isStrongInterference_def (W : DiscreteWTHI 𝒳₁ 𝒳₂ 𝒴₁ 𝒴₂) :
    IsStrongInterference W =
      ∀ (p₁ : PMF 𝒳₁) (p₂ : PMF 𝒳₂),
        condMutualInfo₁Receiver W p₁ p₂ ≤ condMutualInfo₁Eavesdropper W p₁ p₂ ∧
          condMutualInfo₂Eavesdropper W p₁ p₂ ≤ condMutualInfo₂Receiver W p₁ p₂ := rfl

@[simp, grind =] theorem isStrongInterference_iff {W : DiscreteWTHI 𝒳₁ 𝒳₂ 𝒴₁ 𝒴₂} :
    IsStrongInterference W ↔
      ∀ (p₁ : PMF 𝒳₁) (p₂ : PMF 𝒳₂),
        condMutualInfo₁Receiver W p₁ p₂ ≤ condMutualInfo₁Eavesdropper W p₁ p₂ ∧
          condMutualInfo₂Eavesdropper W p₁ p₂ ≤ condMutualInfo₂Receiver W p₁ p₂ := Iff.rfl

/-- Weak interference condition (Eq. (12), Section IV-C):
`I(X₁; Y₂ | X₂) ≤ I(X₁; Y₁ | X₂)` and `I(X₂; Y₁ | X₁) ≤ I(X₂; Y₂ | X₁)` for all `(p₁, p₂)`. -/
def IsWeakInterference (W : DiscreteWTHI 𝒳₁ 𝒳₂ 𝒴₁ 𝒴₂) : Prop :=
  ∀ (p₁ : PMF 𝒳₁) (p₂ : PMF 𝒳₂),
    condMutualInfo₁Eavesdropper W p₁ p₂ ≤ condMutualInfo₁Receiver W p₁ p₂ ∧
      condMutualInfo₂Receiver W p₁ p₂ ≤ condMutualInfo₂Eavesdropper W p₁ p₂

lemma isWeakInterference_def (W : DiscreteWTHI 𝒳₁ 𝒳₂ 𝒴₁ 𝒴₂) :
    IsWeakInterference W =
      ∀ (p₁ : PMF 𝒳₁) (p₂ : PMF 𝒳₂),
        condMutualInfo₁Eavesdropper W p₁ p₂ ≤ condMutualInfo₁Receiver W p₁ p₂ ∧
          condMutualInfo₂Receiver W p₁ p₂ ≤ condMutualInfo₂Eavesdropper W p₁ p₂ := rfl

@[simp, grind =] theorem isWeakInterference_iff {W : DiscreteWTHI 𝒳₁ 𝒳₂ 𝒴₁ 𝒴₂} :
    IsWeakInterference W ↔
      ∀ (p₁ : PMF 𝒳₁) (p₂ : PMF 𝒳₂),
        condMutualInfo₁Eavesdropper W p₁ p₂ ≤ condMutualInfo₁Receiver W p₁ p₂ ∧
          condMutualInfo₂Receiver W p₁ p₂ ≤ condMutualInfo₂Eavesdropper W p₁ p₂ := Iff.rfl

/-- Section IV-A: Under very strong interference at `(p₁, p₂)`, `productSecrecyRate W p₁ p₂ = 0`.
-/
theorem productSecrecyRate_eq_zero_of_veryStrongInterference (W : DiscreteWTHI 𝒳₁ 𝒳₂ 𝒴₁ 𝒴₂)
    (p₁ : PMF 𝒳₁) (p₂ : PMF 𝒳₂)
    (hvs : condMutualInfo₁Receiver W p₁ p₂ ≤ marginalMutualInfoEavesdropper W p₁ p₂) :
    productSecrecyRate W p₁ p₂ = 0 := by
  rw [productSecrecyRate_def]
  exact regionSecrecyRate_eq_zero_of_veryStrong _ _ _ _ _ _ _ _
    (marginalMutualInfoReceiver_le_condMutualInfo₁ W p₁ p₂)
    (marginalMutualInfoEavesdropper_le_condMutualInfo₁ W p₁ p₂)
    (jointMutualInfoEavesdropper_eq_marginal_add_cond₂ W p₁ p₂) hvs

/-- Section IV-A: If `W` satisfies `IsVeryStrongInterference`, then `singleLetterSecrecyRate W = 0`.
-/
theorem singleLetterSecrecyRate_eq_zero_of_veryStrongInterference [Nonempty 𝒳₁] [Nonempty 𝒳₂]
    (W : DiscreteWTHI 𝒳₁ 𝒳₂ 𝒴₁ 𝒴₂) (hvs : IsVeryStrongInterference W) :
    singleLetterSecrecyRate W = 0 := by
  rw [singleLetterSecrecyRate_def]
  have hzero : (Set.range fun p : PMF 𝒳₁ × PMF 𝒳₂ ↦ productSecrecyRate W p.1 p.2) = {0} := by
    ext x
    simp only [Set.mem_range, Set.mem_singleton_iff]
    constructor
    · rintro ⟨p, rfl⟩
      exact productSecrecyRate_eq_zero_of_veryStrongInterference W p.1 p.2 (hvs p.1 p.2)
    · rintro rfl
      refine ⟨(PMF.uniformFintype 𝒳₁, PMF.uniformFintype 𝒳₂),
        productSecrecyRate_eq_zero_of_veryStrongInterference W _ _ (hvs _ _)⟩
  rw [hzero, csSup_singleton]

/-- Section IV-B: Under strong interference at `(p₁, p₂)`, `productSecrecyRate` equals
`max (min (I(X₁, X₂; Y₁) - I(X₁, X₂; Y₂)) (I(X₁; Y₁ | X₂) - I(X₁; Y₂))) 0`. -/
theorem productSecrecyRate_eq_strongInterference (W : DiscreteWTHI 𝒳₁ 𝒳₂ 𝒴₁ 𝒴₂)
    (p₁ : PMF 𝒳₁) (p₂ : PMF 𝒳₂)
    (hs₁ : condMutualInfo₁Receiver W p₁ p₂ ≤ condMutualInfo₁Eavesdropper W p₁ p₂)
    (hs₂ : condMutualInfo₂Eavesdropper W p₁ p₂ ≤ condMutualInfo₂Receiver W p₁ p₂) :
    productSecrecyRate W p₁ p₂ =
      strongInterferenceClosedForm (condMutualInfo₁Receiver W p₁ p₂)
        (jointMutualInfoReceiver W p₁ p₂) (marginalMutualInfoEavesdropper W p₁ p₂)
        (jointMutualInfoEavesdropper W p₁ p₂) := by
  rw [productSecrecyRate_def]
  exact regionSecrecyRate_eq_strongInterference _ _ _ _ _ _ _ _
    (condMutualInfo₁Receiver_nonneg W p₁ p₂)
    (marginalMutualInfoEavesdropper_nonneg W p₁ p₂)
    (marginalMutualInfoReceiver_le_condMutualInfo₁ W p₁ p₂)
    (jointMutualInfoReceiver_eq_marginal_add_cond₂ W p₁ p₂)
    (jointMutualInfoEavesdropper_eq_marginal_add_cond₂ W p₁ p₂)
    hs₁ hs₂ (condMutualInfo₁Receiver_le_joint W p₁ p₂)

/-- Section IV-C: Under weak interference at `(p₁, p₂)`, `productSecrecyRate` equals
`max (I(X₁; Y₁ | X₂) - I(X₁; Y₂ | X₂)) (I(X₁; Y₁) - I(X₁; Y₂))`. -/
theorem productSecrecyRate_eq_weakInterference (W : DiscreteWTHI 𝒳₁ 𝒳₂ 𝒴₁ 𝒴₂)
    (p₁ : PMF 𝒳₁) (p₂ : PMF 𝒳₂)
    (hw₁ : condMutualInfo₁Eavesdropper W p₁ p₂ ≤ condMutualInfo₁Receiver W p₁ p₂)
    (hw₂ : condMutualInfo₂Receiver W p₁ p₂ ≤ condMutualInfo₂Eavesdropper W p₁ p₂) :
    productSecrecyRate W p₁ p₂ =
      weakInterferenceClosedForm (condMutualInfo₁Receiver W p₁ p₂)
        (marginalMutualInfoReceiver W p₁ p₂) (condMutualInfo₁Eavesdropper W p₁ p₂)
        (marginalMutualInfoEavesdropper W p₁ p₂) := by
  rw [productSecrecyRate_def]
  exact regionSecrecyRate_eq_weakInterference _ _ _ _ _ _ _ _
    (condMutualInfo₁Receiver_nonneg W p₁ p₂)
    (condMutualInfo₂Receiver_nonneg W p₁ p₂)
    (marginalMutualInfoReceiver_nonneg W p₁ p₂)
    (condMutualInfo₁Eavesdropper_nonneg W p₁ p₂)
    (marginalMutualInfoEavesdropper_nonneg W p₁ p₂)
    (marginalMutualInfoReceiver_le_condMutualInfo₁ W p₁ p₂)
    (jointMutualInfoReceiver_eq_marginal_add_cond₂ W p₁ p₂)
    (marginalMutualInfoEavesdropper_le_condMutualInfo₁ W p₁ p₂)
    (jointMutualInfoEavesdropper_eq_marginal_add_cond₂ W p₁ p₂)
    hw₁ hw₂ (condMutualInfo₁Receiver_le_joint W p₁ p₂)

end DiscreteWTHIRegimes

section BoundaryDiscrepancy

open MeasureTheory ProbabilityTheory

/-- Operational Fano-converse bound for an identical-output binary WT-HI `W x₁ _ = pure (x₁, x₁)`:
for any rate `R_s > 0`, `¬ IsAchievableSecrecyRate W R_s`. -/
theorem not_isAchievableSecrecyRate_identicalBinary {R_s : ℝ} (hRs : 0 < R_s) :
    ¬ IsAchievableSecrecyRate (fun x₁ (_ : Bool) ↦ PMF.pure (x₁, x₁) :
        DiscreteWTHI Bool Bool Bool Bool) R_s := by
  intro hach
  let W : DiscreteWTHI Bool Bool Bool Bool := fun x₁ _ ↦ PMF.pure (x₁, x₁)
  rcases hach with ⟨_, h_eps⟩
  set δ : ℝ := min (R_s / 8) (1 / 4)
  have hδ_pos : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδ_le_q : δ ≤ 1 / 4 := min_le_right _ _
  have hδ_le_R : δ ≤ R_s / 8 := min_le_left _ _
  obtain ⟨N₀, hN₀⟩ := h_eps δ hδ_pos
  set n : ℕ := max N₀ ⌈4 / R_s + 2⌉₊ + 1
  have hn_ge : N₀ ≤ n := by omega
  have hn_pos : 0 < n := by omega
  obtain ⟨M, hM_nz, C, hM_pow, herr, hequiv⟩ := hN₀ n hn_ge
  have hM_pos : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  by_cases hM1 : M = 1
  · have hpow : (2 : ℝ) ^ ((n : ℝ) * R_s) ≤ 1 := by simpa [hM1] using hM_pow
    have hgt1 : 1 < (2 : ℝ) ^ ((n : ℝ) * R_s) :=
      Real.one_lt_rpow (by norm_num) (mul_pos (Nat.cast_pos.mpr hn_pos) hRs)
    linarith
  · have hM2 : 2 ≤ M := by omega
    let _ : MeasurableSpace (Fin M) := ⊤
    let _ : MeasurableSpace (Fin n → Bool) := ⊤
    have _ : MeasurableSingletonClass (Fin M) := ⟨fun _ ↦ trivial⟩
    have _ : MeasurableSingletonClass (Fin n → Bool) := ⟨fun _ ↦ trivial⟩
    let ρ : PMF (Fin M × (Fin n → Bool)) := codeMessageEavesdropperPMF W C
    have hfst : ρ.toMeasure.fst = (PMF.uniformFintype (Fin M)).toMeasure := by
      have hm : ρ.map Prod.fst = PMF.uniformFintype (Fin M) := by
        dsimp [ρ]
        rw [codeMessageEavesdropperPMF_def, PMF.map_bind]
        conv_rhs => rw [← PMF.bind_pure (PMF.uniformFintype (Fin M))]
        congr 1; funext w
        rw [PMF.map_bind]
        conv_rhs => rw [← PMF.bind_const (C.encoder₁ w) (PMF.pure w)]
        congr 1; funext x₁
        rw [PMF.map_bind]
        conv_rhs => rw [← PMF.bind_const C.encoder₂ (PMF.pure w)]
        congr 1; funext x₂
        rw [PMF.map_comp]
        exact PMF.map_const _ w
      rw [Measure.fst, PMF.toMeasure_map _ _ measurable_fst, hm]
    have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
    have hcard_eq : Fintype.card (Fin M) = M := Fintype.card_fin M
    have hfano := condEntropyRVReal_sub_log_two_le_mul_error (X := Fin M) (Y := Fin n → Bool)
      (P := ρ.toMeasure) (hcard := by omega) measurable_fst.aemeasurable
      measurable_snd.aemeasurable (gHat := C.decoder) Measurable.of_discrete
    have hcond_rv : condEntropyRVReal (Prod.fst : Fin M × (Fin n → Bool) → Fin M) Prod.snd
        ρ.toMeasure = condEntropyReal ρ.toMeasure := by
      rw [condEntropyRVReal_def,
        show (fun ω : Fin M × (Fin n → Bool) ↦ (ω.1, ω.2)) = id from funext fun ⟨_, _⟩ ↦ rfl,
        Measure.map_id]
    have hch_eq : ∀ x₁ x₂ : Bool, eavesdropperChannel W x₁ x₂ = receiverChannel W x₁ x₂ := by
      intro x₁ x₂
      have h1 : receiverChannel W x₁ x₂ = PMF.pure x₁ := by
        ext y; rw [receiverChannel_def, PMF.map_apply, tsum_eq_single (x₁, x₁)]
        · by_cases hy : y = x₁ <;> simp [W, hy]
        · rintro ⟨a, b⟩ hab; simp [W, Prod.ext_iff] at hab ⊢; tauto
      have h2 : eavesdropperChannel W x₁ x₂ = PMF.pure x₁ := by
        ext y; rw [eavesdropperChannel_def, PMF.map_apply, tsum_eq_single (x₁, x₁)]
        · by_cases hy : y = x₁ <;> simp [W, hy]
        · rintro ⟨a, b⟩ hab; simp [W, Prod.ext_iff] at hab ⊢; tauto
      exact h2.trans h1.symm
    have hρ_eval : ∀ w y, (ρ (w, y)).toReal =
        ((M : ℝ))⁻¹ * ∑ x₁ : Fin n → Bool, ∑ x₂ : Fin n → Bool,
          (C.encoder₁ w x₁).toReal * (C.encoder₂ x₂).toReal *
            (PMF.pi (fun i ↦ receiverChannel W (x₁ i) (x₂ i)) y).toReal := fun w y ↦ by
      have hmap : ∀ x₁ x₂ : Fin n → Bool,
          ((PMF.pi fun i ↦ eavesdropperChannel W (x₁ i) (x₂ i)).map fun y₂ ↦ (w, y₂)) (w, y) =
            PMF.pi (fun i ↦ receiverChannel W (x₁ i) (x₂ i)) y := fun x₁ x₂ ↦ by
        rw [PMF.map_apply, tsum_eq_single y]
        · simp [hch_eq]
        · intro y' hy'
          split_ifs with h
          · exact False.elim (hy' (congrArg Prod.snd h).symm)
          · rfl
      have hρ_enn : ρ (w, y) = (M : ENNReal)⁻¹ *
          ∑ x₁ : Fin n → Bool, C.encoder₁ w x₁ * ∑ x₂ : Fin n → Bool, C.encoder₂ x₂ *
            PMF.pi (fun i ↦ receiverChannel W (x₁ i) (x₂ i)) y := by
        dsimp [ρ]; rw [codeMessageEavesdropperPMF_def, PMF.bind_apply, tsum_eq_single w]
        · rw [PMF.uniformFintype_apply, Fintype.card_fin]
          congr 1
          rw [PMF.bind_apply, tsum_fintype]
          refine Finset.sum_congr rfl fun x₁ _ ↦ congrArg _ ?_
          rw [PMF.bind_apply, tsum_fintype]
          exact Finset.sum_congr rfl fun x₂ _ ↦ congrArg _ (hmap x₁ x₂)
        · intro w' hw'
          rw [PMF.bind_apply, tsum_fintype]
          refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun x₁ _ ↦ ?_)
          refine mul_eq_zero_of_right _ ?_
          rw [PMF.bind_apply, tsum_fintype]
          refine Finset.sum_eq_zero fun x₂ _ ↦ mul_eq_zero_of_right _ ?_
          rw [PMF.map_apply, tsum_fintype]
          refine Finset.sum_congr rfl (fun y₂ _ ↦ ?_) |>.trans Finset.sum_const_zero
          have hne : (w, y) ≠ (w', y₂) := fun h ↦ hw' (congrArg Prod.fst h).symm
          split_ifs with h
          · exact False.elim (hne h)
          · rfl
      rw [hρ_enn, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast]
      congr 1
      rw [ENNReal.toReal_sum fun a _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
        (ENNReal.sum_ne_top.mpr fun b _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
          (PMF.apply_ne_top _ _))]
      refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
      rw [ENNReal.toReal_mul, ENNReal.toReal_sum fun b _ ↦ ENNReal.mul_ne_top
        (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _), Finset.mul_sum]
      refine Finset.sum_congr rfl fun x₂ _ ↦ ?_
      rw [ENNReal.toReal_mul, mul_assoc]
    have herr_eq : ρ.toMeasure.real {ω : Fin M × (Fin n → Bool) | C.decoder ω.2 ≠ ω.1} =
        avgBlockErrorWTHI W C := by
      have hind_le : ∀ z, ({ω : Fin M × (Fin n → Bool) | C.decoder ω.2 ≠ ω.1}.indicator
          (⇑ρ) z) ≤ ρ z := fun z ↦ by
        rw [Set.indicator_apply]; split_ifs <;> simp
      have hind_ne_top : ∀ w y,
          ({ω : Fin M × (Fin n → Bool) | C.decoder ω.2 ≠ ω.1}.indicator (⇑ρ) (w, y)) ≠ ⊤ :=
        fun w y ↦ ne_top_of_le_ne_top (PMF.apply_ne_top ρ (w, y)) (hind_le (w, y))
      have hsum_err : (∑ w : Fin M, codeMessageError W C w) =
          (M : ℝ) * ρ.toMeasure.real {ω : Fin M × (Fin n → Bool) | C.decoder ω.2 ≠ ω.1} := by
        rw [Measure.real, ρ.toMeasure_apply MeasurableSet.of_discrete,
          tsum_fintype, Fintype.sum_prod_type,
          ENNReal.toReal_sum fun w _ ↦ ENNReal.sum_ne_top.mpr fun y _ ↦ hind_ne_top w y,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        rw [codeMessageError_def, ENNReal.toReal_sum fun y _ ↦ hind_ne_top w y, Finset.mul_sum]
        have hswap_sum :
            (∑ x₁ : Fin n → Bool, ∑ x₂ : Fin n → Bool, ∑ y₁ : Fin n → Bool,
              if C.decoder y₁ ≠ w then
                (C.encoder₁ w x₁).toReal * (C.encoder₂ x₂).toReal *
                  (PMF.pi (fun i ↦ receiverChannel W (x₁ i) (x₂ i)) y₁).toReal
              else 0) =
            ∑ y : Fin n → Bool, if C.decoder y ≠ w then
              ∑ x₁ : Fin n → Bool, ∑ x₂ : Fin n → Bool,
                (C.encoder₁ w x₁).toReal * (C.encoder₂ x₂).toReal *
                  (PMF.pi (fun i ↦ receiverChannel W (x₁ i) (x₂ i)) y).toReal
            else 0 := by
          trans ∑ x₁ : Fin n → Bool, ∑ y₁ : Fin n → Bool, ∑ x₂ : Fin n → Bool,
              if C.decoder y₁ ≠ w then
                (C.encoder₁ w x₁).toReal * (C.encoder₂ x₂).toReal *
                  (PMF.pi (fun i ↦ receiverChannel W (x₁ i) (x₂ i)) y₁).toReal
              else 0
          · exact Finset.sum_congr rfl fun x₁ _ ↦ Finset.sum_comm
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun y _ ↦ ?_
            by_cases hdec : C.decoder y ≠ w
            · simp [hdec]
            · simp [hdec]
        rw [hswap_sum]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        by_cases hdec : C.decoder y ≠ w
        · have hmem : (w, y) ∈ {ω : Fin M × (Fin n → Bool) | C.decoder ω.2 ≠ ω.1} := hdec
          rw [Set.indicator_of_mem hmem, ite_eq_left_iff.mpr (fun h ↦ False.elim (h hdec))]
          rw [hρ_eval w y, ← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne M)),
            one_mul]
        · have hnmem : (w, y) ∉ {ω : Fin M × (Fin n → Bool) | C.decoder ω.2 ≠ ω.1} := hdec
          rw [Set.indicator_of_notMem hnmem,
            ite_eq_right_iff.mpr (fun h ↦ False.elim (hdec h)), ENNReal.toReal_zero, mul_zero]
      rw [avgBlockErrorWTHI_def, hsum_err,
        mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne M))]
    have hpe : ρ.toMeasure.real {ω : Fin M × (Fin n → Bool) | C.decoder ω.2 ≠ ω.1} ≤ δ :=
      herr_eq ▸ herr
    have hM2_real : (2 : ℝ) ≤ M := by exact_mod_cast hM2
    have hm_nn : 0 ≤ Real.log ((M : ℝ) - 1) := Real.log_nonneg (by linarith)
    have hm_le : Real.log ((M : ℝ) - 1) ≤ Real.log (M : ℝ) :=
      Real.log_le_log (by linarith) (by linarith)
    have hr1 : ρ.toMeasure.real {ω : Fin M × (Fin n → Bool) | C.decoder ω.2 ≠ ω.1} *
        Real.log ((M : ℝ) - 1) ≤ δ * Real.log (M : ℝ) :=
      (mul_le_mul_of_nonneg_right hpe hm_nn).trans (mul_le_mul_of_nonneg_left hm_le hδ_pos.le)
    rw [hcond_rv, hcard_eq] at hfano
    have hcond_le : condEntropyReal ρ.toMeasure ≤ Real.log 2 + δ * Real.log (M : ℝ) := by
      linarith
    have hfst_ent : shannonEntropyReal ρ.toMeasure.fst = Real.log (M : ℝ) := by
      rw [hfst, shannonEntropyReal_toMeasure, (pmfShannonEntropyReal_eq_log_card_iff _).mpr rfl,
        Fintype.card_fin]
    have hsnd_le : shannonEntropyReal ρ.toMeasure.snd ≤ (n : ℝ) * Real.log 2 := by
      calc shannonEntropyReal ρ.toMeasure.snd
          ≤ Real.log (Fintype.card (Fin n → Bool)) := shannonEntropyReal_le_log_card _
        _ = (n : ℝ) * Real.log 2 := by
            rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, Nat.cast_pow,
              Nat.cast_ofNat, Real.log_pow]
    have hswap_nn : 0 ≤ condEntropyReal (ρ.toMeasure.map Prod.swap) := condEntropyReal_nonneg _
    have hchain_swap := shannonEntropyReal_eq_fst_add_condEntropyReal_swap ρ.toMeasure
    have hchain_snd := shannonEntropyReal_eq_snd_add_condEntropyReal ρ.toMeasure
    have hlogM_bd : (1 - δ) * Real.log (M : ℝ) ≤ ((n : ℝ) + 1) * Real.log 2 := by linarith
    have hM_bound : δ * Real.log (M : ℝ) ≤ (4 / 3 : ℝ) * δ * ((n : ℝ) + 1) * Real.log 2 := by
      have h1 : δ ≤ 4 / 3 * δ * (1 - δ) := by nlinarith
      nlinarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ M)]
    have hequiv_mul : (R_s - δ) * ((n : ℝ) * Real.log 2) ≤ condEntropyReal ρ.toMeasure := by
      rw [equivocationRateWTHI_def] at hequiv
      change R_s - condEntropyReal ρ.toMeasure / ((n : ℝ) * Real.log 2) ≤ δ at hequiv
      have hden_pos : 0 < (n : ℝ) * Real.log 2 := mul_pos (Nat.cast_pos.mpr hn_pos) hlog2
      rw [sub_le_iff_le_add] at hequiv
      have hsub : R_s - δ ≤ condEntropyReal ρ.toMeasure / ((n : ℝ) * Real.log 2) := by linarith
      exact (le_div_iff₀ hden_pos).mp hsub
    have hcomb : (R_s - δ) * ((n : ℝ) * Real.log 2) ≤
        (1 + (4 / 3 : ℝ) * δ * ((n : ℝ) + 1)) * Real.log 2 := by linarith
    have hn_ge_ceil : (4 / R_s + 2 : ℝ) ≤ n := by
      have hc : (4 / R_s + 2 : ℝ) ≤ (⌈4 / R_s + 2⌉₊ : ℝ) := Nat.le_ceil _
      have hm : ⌈4 / R_s + 2⌉₊ ≤ n := by omega
      linarith [show ((⌈4 / R_s + 2⌉₊ : ℝ)) ≤ n from Nat.cast_le.mpr hm]
    have h1 : (R_s - δ) * (n : ℝ) ≤ 1 + (4 / 3 : ℝ) * δ * ((n : ℝ) + 1) :=
      le_of_mul_le_mul_right (by linarith) hlog2
    have hn_gt0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
    have hRn : 4 + 2 * R_s ≤ R_s * (n : ℝ) := by
      have := mul_le_mul_of_nonneg_left hn_ge_ceil hRs.le
      nlinarith [mul_div_cancel₀ (4 : ℝ) hRs.ne']
    nlinarith

/-- **Literal Theorem 1 boundary counterexample**: On the identical-output binary WT-HI
`W x₁ _ = PMF.pure (x₁, x₁)` with uniform inputs `p₁ = p₂ = PMF.uniformFintype Bool`:
1. The true secrecy rate `productSecrecyRate W p₁ p₂ = 0` (matching the operational secrecy
   capacity `0`);
2. Under the literal strict eavesdropper MAC boundary `R₂ < I(X₂; Y₂ | X₁)` from
   `IASC_v10.tex:267`, the region supremum evaluates to `1 > 0`, exhibiting `(1, 0) ∈ ℛ₁^[MAC]`
   with `(0, 0) ∉ ℛ₂^[MAC,lit] ∪ ℛ₂^[S]`;
3. Without the omitted constraint `R_{1,d} ≥ 0` in Eq. (8) (`IASC_v10.tex:293`), the literal
   feasibility set of `literalRegionSecrecyRate` is unbounded above. -/
theorem exists_literalRegion_exceeds_capacity_disproof :
    ∃ (W : DiscreteWTHI Bool Bool Bool Bool) (p₁ : PMF Bool) (p₂ : PMF Bool),
      productSecrecyRate W p₁ p₂ = 0 ∧
      regionSecrecyRate
        (closedMacRegion (condMutualInfo₁Receiver W p₁ p₂) (condMutualInfo₂Receiver W p₁ p₂)
            (jointMutualInfoReceiver W p₁ p₂) ∪
          closedSingleRegion (marginalMutualInfoReceiver W p₁ p₂)
            (condMutualInfo₂Receiver W p₁ p₂))
        (literalOpenMacRegion (condMutualInfo₁Eavesdropper W p₁ p₂)
            (condMutualInfo₂Eavesdropper W p₁ p₂) (jointMutualInfoEavesdropper W p₁ p₂) ∪
          openSingleRegion (marginalMutualInfoEavesdropper W p₁ p₂)
            (condMutualInfo₂Eavesdropper W p₁ p₂)) = 1 ∧
      ¬ BddAbove {rs : ℝ | ∃ r1 r2 r1d : ℝ, 0 ≤ rs ∧ rs + r1d = r1 ∧
        (r1, r2) ∈ closedMacRegion (condMutualInfo₁Receiver W p₁ p₂)
          (condMutualInfo₂Receiver W p₁ p₂) (jointMutualInfoReceiver W p₁ p₂) ∪
          closedSingleRegion (marginalMutualInfoReceiver W p₁ p₂)
            (condMutualInfo₂Receiver W p₁ p₂) ∧
        (r1d, r2) ∉ openMacRegion (condMutualInfo₁Eavesdropper W p₁ p₂)
          (condMutualInfo₂Eavesdropper W p₁ p₂) (jointMutualInfoEavesdropper W p₁ p₂) ∪
          openSingleRegion (marginalMutualInfoEavesdropper W p₁ p₂)
            (condMutualInfo₂Eavesdropper W p₁ p₂)} := by
  let W : DiscreteWTHI Bool Bool Bool Bool := fun x₁ _ ↦ PMF.pure (x₁, x₁)
  let u : PMF Bool := PMF.uniformFintype Bool
  have hrec_ch : ∀ x₁ x₂ : Bool, receiverChannel W x₁ x₂ = PMF.pure x₁ := fun x₁ x₂ ↦ by
    ext y; rw [receiverChannel_def, PMF.map_apply, tsum_eq_single (x₁, x₁)]
    · by_cases hy : y = x₁ <;> simp [W, hy]
    · rintro ⟨a, b⟩ hab; simp [W, Prod.ext_iff] at hab ⊢; tauto
  have heav_ch : ∀ x₁ x₂ : Bool, eavesdropperChannel W x₁ x₂ = PMF.pure x₁ := fun x₁ x₂ ↦ by
    ext y; rw [eavesdropperChannel_def, PMF.map_apply, tsum_eq_single (x₁, x₁)]
    · by_cases hy : y = x₁ <;> simp [W, hy]
    · rintro ⟨a, b⟩ hab; simp [W, Prod.ext_iff] at hab ⊢; tauto
  have hlog2 : Real.log (2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hent_u : pmfShannonEntropyReal u = Real.log 2 := by
    simpa [Fintype.card_bool] using (pmfShannonEntropyReal_eq_log_card_iff u).mpr rfl
  have hid_chan : channelMutualInfo u (fun x₁ : Bool ↦ PMF.pure x₁) = 1 := by
    have hout : channelOutputPMF u (fun x₁ : Bool ↦ PMF.pure x₁) = u := by
      rw [channelOutputPMF_def, PMF.bind_pure]
    rw [channelMutualInfo_def, hout, hent_u]
    simp only [pmfShannonEntropyReal_pure, mul_zero, Finset.sum_const_zero, sub_zero,
      div_self hlog2]
  have hcond1_rec : condMutualInfo₁Receiver W u u = 1 := by
    rw [condMutualInfo₁Receiver_def]
    simp_rw [hrec_ch, hid_chan, mul_one, PMF.sum_toReal_eq_one u]
  have hcond2_rec : condMutualInfo₂Receiver W u u = 0 := by
    rw [condMutualInfo₂Receiver_def]
    refine Finset.sum_eq_zero fun x₁ _ ↦ mul_eq_zero_of_right _ ?_
    have hconst : channelOutputPMF u (fun _ : Bool ↦ PMF.pure x₁) = PMF.pure x₁ := by
      ext y
      rw [channelOutputPMF_apply_fintype, ← Finset.sum_mul, (tsum_fintype _).symm.trans u.tsum_coe]
      simp [PMF.pure_apply]
    simp_rw [hrec_ch x₁, channelMutualInfo_def, hconst, pmfShannonEntropyReal_pure, mul_zero,
      Finset.sum_const_zero, sub_zero, zero_div]
  have hmarg_rec : marginalMutualInfoReceiver W u u = 1 := by
    rw [marginalMutualInfoReceiver_def]
    have hrow : (fun x₁ : Bool ↦ u.bind fun x₂ ↦ receiverChannel W x₁ x₂) = PMF.pure :=
      funext fun x₁ ↦ by simp_rw [hrec_ch x₁, PMF.bind_const]
    rw [hrow, hid_chan]
  have hjoint_rec : jointMutualInfoReceiver W u u = 1 := by
    rw [jointMutualInfoReceiver_eq_marginal_add_cond₂, hmarg_rec, hcond2_rec, add_zero]
  have hcond1_ev : condMutualInfo₁Eavesdropper W u u = 1 := by
    rw [condMutualInfo₁Eavesdropper_def]
    simp_rw [heav_ch, hid_chan, mul_one, PMF.sum_toReal_eq_one u]
  have hcond2_ev : condMutualInfo₂Eavesdropper W u u = 0 := by
    rw [condMutualInfo₂Eavesdropper_def]
    refine Finset.sum_eq_zero fun x₁ _ ↦ mul_eq_zero_of_right _ ?_
    have hconst : channelOutputPMF u (fun _ : Bool ↦ PMF.pure x₁) = PMF.pure x₁ := by
      ext y
      rw [channelOutputPMF_apply_fintype, ← Finset.sum_mul, (tsum_fintype _).symm.trans u.tsum_coe]
      simp [PMF.pure_apply]
    simp_rw [heav_ch x₁, channelMutualInfo_def, hconst, pmfShannonEntropyReal_pure, mul_zero,
      Finset.sum_const_zero, sub_zero, zero_div]
  have hmarg_ev : marginalMutualInfoEavesdropper W u u = 1 := by
    rw [marginalMutualInfoEavesdropper_def]
    have hrow : (fun x₁ : Bool ↦ u.bind fun x₂ ↦ eavesdropperChannel W x₁ x₂) = PMF.pure :=
      funext fun x₁ ↦ by simp_rw [heav_ch x₁, PMF.bind_const]
    rw [hrow, hid_chan]
  have hjoint_ev : jointMutualInfoEavesdropper W u u = 1 := by
    rw [jointMutualInfoEavesdropper_eq_marginal_add_cond₂, hmarg_ev, hcond2_ev, add_zero]
  refine ⟨W, u, u, ?_, ?_, ?_⟩
  · exact productSecrecyRate_eq_zero_of_veryStrongInterference W u u
      (by rw [hcond1_rec, hmarg_ev])
  · rw [hcond1_rec, hcond2_rec, hjoint_rec, hmarg_rec, hcond1_ev, hcond2_ev, hjoint_ev, hmarg_ev,
      regionSecrecyRate_def]
    refine le_antisymm ?_ ?_
    · refine Real.sSup_le ?_ zero_le_one
      rintro rs ⟨r1, r2, r1d, hrs0, hr1d0, hrs, hr1_mem, _⟩
      rcases hr1_mem with hmac | hsing <;>
        [rw [mem_closedMacRegion_iff] at hmac; rw [mem_closedSingleRegion_iff] at hsing] <;>
        linarith
    · refine le_csSup ⟨1, ?_⟩ ⟨1, 0, 0, zero_le_one, le_rfl, add_zero 1, ?_, ?_⟩
      · rintro rs ⟨r1, r2, r1d, _, hr1d0, hrs, hr1_mem, _⟩
        rcases hr1_mem with hmac | hsing <;>
          [rw [mem_closedMacRegion_iff] at hmac; rw [mem_closedSingleRegion_iff] at hsing] <;>
          linarith
      · exact Or.inl (mem_closedMacRegion_iff.mpr
          ⟨zero_le_one, le_rfl, le_rfl, le_rfl, by norm_num⟩)
      · rintro (hmac | hsing)
        · rw [mem_literalOpenMacRegion_iff] at hmac; linarith
        · rw [mem_openSingleRegion_iff] at hsing; linarith
  · rw [hcond1_rec, hcond2_rec, hjoint_rec, hmarg_rec, hcond1_ev, hcond2_ev, hjoint_ev, hmarg_ev]
    intro ⟨B, hB⟩
    have hmem : max B 1 + 1 ∈ {rs : ℝ | ∃ r1 r2 r1d : ℝ, 0 ≤ rs ∧ rs + r1d = r1 ∧
        (r1, r2) ∈ closedMacRegion 1 0 1 ∪ closedSingleRegion 1 0 ∧
        (r1d, r2) ∉ openMacRegion 1 0 1 ∪ openSingleRegion 1 0} := by
      refine ⟨1, 0, -(max B 1), by linarith [le_max_right B 1], by ring, ?_, ?_⟩
      · exact Or.inl (mem_closedMacRegion_iff.mpr
          ⟨zero_le_one, le_rfl, le_rfl, le_rfl, by norm_num⟩)
      · rintro (hmac | hsing)
        · rw [mem_openMacRegion_iff] at hmac; linarith [le_max_right B 1]
        · rw [mem_openSingleRegion_iff] at hsing; linarith [le_max_right B 1]
    have hle := hB hmem
    linarith [le_max_left B 1]

/-- Any nonempty `r1Set` paired with an `r2Set` contained in `{r | 0 ≤ r.1}` yields
`literalRegionSecrecyRate r1Set r2Set = ⊤` (`+∞ : EReal`) when `R_{1,d} ≥ 0` is omitted. -/
theorem literalRegionSecrecyRate_eq_top_of_mem {r1Set r2Set : Set (ℝ × ℝ)} {r1 r2 : ℝ}
    (h1 : (r1, r2) ∈ r1Set) (h2 : ∀ r ∈ r2Set, 0 ≤ r.1) :
    literalRegionSecrecyRate r1Set r2Set = ⊤ := by
  rw [EReal.eq_top_iff_forall_lt, literalRegionSecrecyRate_def]
  intro b
  let rs : ℝ := max b 0 + |r1| + 2
  let r1d : ℝ := r1 - rs
  have hrs_nonneg : 0 ≤ rs := by
    have hb0 : 0 ≤ max b 0 := le_max_right b 0
    have hr1_abs : 0 ≤ |r1| := abs_nonneg r1
    linarith
  have hb_lt_rs : b < rs := by
    have hbb : b ≤ max b 0 := le_max_left b 0
    have hr1_abs : 0 ≤ |r1| := abs_nonneg r1
    linarith
  have hr1d_neg : r1d < 0 := by
    have hr1_le_abs : r1 ≤ |r1| := le_abs_self r1
    have hb0 : 0 ≤ max b 0 := le_max_right b 0
    dsimp only [r1d, rs]
    linarith
  have hr2_not_mem : (r1d, r2) ∉ r2Set := fun hr ↦ by linarith [h2 (r1d, r2) hr]
  have hmem : (rs : EReal) ∈ (fun x : ℝ ↦ (x : EReal)) '' {x : ℝ | ∃ a1 a2 a1d : ℝ,
      0 ≤ x ∧ x + a1d = a1 ∧ (a1, a2) ∈ r1Set ∧ (a1d, a2) ∉ r2Set} :=
    ⟨rs, ⟨r1, r2, r1d, hrs_nonneg, by dsimp only [r1d]; ring, h1, hr2_not_mem⟩, rfl⟩
  exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr hb_lt_rs) (le_sSup hmem)

/-- For every discrete WT-HI `W` on nonempty finite input alphabets, the literal formula
`literalSingleLetterSecrecyRate W` evaluates to `⊤` (`+∞ : EReal`). -/
theorem literalSingleLetterSecrecyRate_eq_top {𝒳₁ 𝒳₂ 𝒴₁ 𝒴₂ : Type*} [Fintype 𝒳₁] [Fintype 𝒳₂]
    [Fintype 𝒴₁] [Fintype 𝒴₂] [Nonempty 𝒳₁] [Nonempty 𝒳₂]
    (W : DiscreteWTHI 𝒳₁ 𝒳₂ 𝒴₁ 𝒴₂) :
    literalSingleLetterSecrecyRate W = ⊤ := by
  let p₁ : PMF 𝒳₁ := PMF.pure (Classical.arbitrary 𝒳₁)
  let p₂ : PMF 𝒳₂ := PMF.pure (Classical.arbitrary 𝒳₂)
  have hj_nn : 0 ≤ jointMutualInfoReceiver W p₁ p₂ := by
    rw [jointMutualInfoReceiver_def]
    exact channelMutualInfo_nonneg _ _
  have hr1 : (0, 0) ∈ closedMacRegion (condMutualInfo₁Receiver W p₁ p₂)
      (condMutualInfo₂Receiver W p₁ p₂) (jointMutualInfoReceiver W p₁ p₂) ∪
      closedSingleRegion (marginalMutualInfoReceiver W p₁ p₂)
        (condMutualInfo₂Receiver W p₁ p₂) :=
    Or.inl (mem_closedMacRegion_iff.mpr
      ⟨le_rfl, le_rfl, condMutualInfo₁Receiver_nonneg W p₁ p₂,
        condMutualInfo₂Receiver_nonneg W p₁ p₂, by linarith⟩)
  have hr2 : ∀ r ∈ literalOpenMacRegion (condMutualInfo₁Eavesdropper W p₁ p₂)
      (condMutualInfo₂Eavesdropper W p₁ p₂) (jointMutualInfoEavesdropper W p₁ p₂) ∪
      openSingleRegion (marginalMutualInfoEavesdropper W p₁ p₂)
        (condMutualInfo₂Eavesdropper W p₁ p₂), 0 ≤ r.1 := by
    rintro r (hmac | hsing)
    · exact (mem_literalOpenMacRegion_iff.mp hmac).1
    · exact (mem_openSingleRegion_iff.mp hsing).1
  have htop : literalRegionSecrecyRate
      (closedMacRegion (condMutualInfo₁Receiver W p₁ p₂) (condMutualInfo₂Receiver W p₁ p₂)
          (jointMutualInfoReceiver W p₁ p₂) ∪
        closedSingleRegion (marginalMutualInfoReceiver W p₁ p₂)
          (condMutualInfo₂Receiver W p₁ p₂))
      (literalOpenMacRegion (condMutualInfo₁Eavesdropper W p₁ p₂)
          (condMutualInfo₂Eavesdropper W p₁ p₂) (jointMutualInfoEavesdropper W p₁ p₂) ∪
        openSingleRegion (marginalMutualInfoEavesdropper W p₁ p₂)
          (condMutualInfo₂Eavesdropper W p₁ p₂)) = ⊤ :=
    literalRegionSecrecyRate_eq_top_of_mem hr1 hr2
  rw [literalSingleLetterSecrecyRate_def]
  exact le_antisymm le_top (le_sSup ⟨(p₁, p₂), htop⟩)

end BoundaryDiscrepancy

end GeometricRegimes

end Papers.arxiv_0804_1382

end
