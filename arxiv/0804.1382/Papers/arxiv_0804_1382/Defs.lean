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

public import PaperLib.InformationTheory.ChannelCapacity.Defs
public import PaperLib.InformationTheory.Entropy.Conditional

import Mathlib.Analysis.SpecialFunctions.Log.Base
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# System Model, Rate Regions, and Achievable Secrecy Rate for the WT-HI

Formalization of the discrete memoryless wiretap channel with a helping interferer (WT-HI),
stochastic encoders, average decoding error, eavesdropper equivocation rate, operational secrecy
rate achievability, single-letter mutual informations under product input distributions, and the
MAC / treating-interference-as-noise rate regions of `arXiv:0804.1382v1`.

## Main declarations

- `Papers.«arxiv-0804.1382».DiscreteWTHI`, `Papers.«arxiv-0804.1382».receiverChannel`,
  `Papers.«arxiv-0804.1382».eavesdropperChannel`, `Papers.«arxiv-0804.1382».wthiExtend`.
- `Papers.«arxiv-0804.1382».WiretapHelperCode`, `Papers.«arxiv-0804.1382».codeMessageError`,
  `Papers.«arxiv-0804.1382».avgBlockErrorWTHI`,
  `Papers.«arxiv-0804.1382».codeMessageEavesdropperPMF`,
  `Papers.«arxiv-0804.1382».equivocationRateWTHI`,
  `Papers.«arxiv-0804.1382».IsAchievableSecrecyRate`.
- `Papers.«arxiv-0804.1382».condMutualInfo₁Receiver`,
  `Papers.«arxiv-0804.1382».condMutualInfo₂Receiver`,
  `Papers.«arxiv-0804.1382».jointMutualInfoReceiver`,
  `Papers.«arxiv-0804.1382».marginalMutualInfoReceiver`,
  `Papers.«arxiv-0804.1382».condMutualInfo₁Eavesdropper`,
  `Papers.«arxiv-0804.1382».condMutualInfo₂Eavesdropper`,
  `Papers.«arxiv-0804.1382».jointMutualInfoEavesdropper`,
  `Papers.«arxiv-0804.1382».marginalMutualInfoEavesdropper`.
- `Papers.«arxiv-0804.1382».closedMacRegion`, `Papers.«arxiv-0804.1382».openMacRegion`,
  `Papers.«arxiv-0804.1382».literalOpenMacRegion`,
  `Papers.«arxiv-0804.1382».closedSingleRegion`, `Papers.«arxiv-0804.1382».openSingleRegion`,
  `Papers.«arxiv-0804.1382».regionSecrecyRate`, `Papers.«arxiv-0804.1382».productSecrecyRate`,
  `Papers.«arxiv-0804.1382».singleLetterSecrecyRate`.

## Source correspondence

In `IASC_v10.tex` (`arXiv:0804.1382v1`):
- Section II (lines 186–245): `DiscreteWTHI`, `receiverChannel`,
  `eavesdropperChannel`, `wthiExtend`, `WiretapHelperCode`, `codeMessageError`,
  `avgBlockErrorWTHI` (Eq. (1)), `codeMessageEavesdropperPMF`, `equivocationRateWTHI`,
  `IsAchievableSecrecyRate` (Eqs. (2)–(3)).
- Section III (Theorem 1, Eqs. (4)–(9), lines 248–303):
  `condMutualInfo₁Receiver`, `condMutualInfo₂Receiver`, `jointMutualInfoReceiver`,
  `marginalMutualInfoReceiver`, `condMutualInfo₁Eavesdropper`, `condMutualInfo₂Eavesdropper`,
  `jointMutualInfoEavesdropper`, `marginalMutualInfoEavesdropper`, `closedMacRegion`,
  `closedSingleRegion`, `openMacRegion`, `literalOpenMacRegion`, `openSingleRegion`,
  `regionSecrecyRate`, `productSecrecyRate`, `singleLetterSecrecyRate`,
  `literalSingleLetterSecrecyRate`.

## Boundary and side-condition notes

- In Section III (Theorem 1, Eqs. (5), (7), (8); `IASC_v10.tex:263-298`), both
  `R_2 < I(X_2; Y_2 | X_1)` (line 267) and `R_2 > I(X_2; Y_2 | X_1)` (line 285) use strict
  inequalities in `R_2`, leaving `R_2 = I(X_2; Y_2 | X_1)` outside `R_2^[MAC] ∪ R_2^[S]`, and
  Eq. (8) (line 293) omits `R_{1,d} ≥ 0`.
  `openMacRegion` closes `R_2 ≤ I(X_2; Y_2 | X_1)` and `regionSecrecyRate` enforces `R_{1,d} ≥ 0`,
  while `literalOpenMacRegion` / `literalSingleLetterSecrecyRate` preserve the literal statement.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open Filter InformationTheory MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_0804_1382

/-! ### Discrete memoryless WT-HI channel and stochastic wiretap-helper codes -/

section SystemModel

variable {𝒳₁ 𝒳₂ 𝒴₁ 𝒴₂ : Type*}

/-- Discrete memoryless wiretap channel with a helping interferer (WT-HI), specified by a
transition probability kernel `p(y₁, y₂ | x₁, x₂) : 𝒳₁ → 𝒳₂ → PMF (𝒴₁ × 𝒴₂)`. -/
abbrev DiscreteWTHI (𝒳₁ 𝒳₂ 𝒴₁ 𝒴₂ : Type*) : Type _ := 𝒳₁ → 𝒳₂ → PMF (𝒴₁ × 𝒴₂)

/-- Marginal discrete channel to the intended receiver `𝒴₁`. -/
def receiverChannel (W : DiscreteWTHI 𝒳₁ 𝒳₂ 𝒴₁ 𝒴₂) (x₁ : 𝒳₁) (x₂ : 𝒳₂) : PMF 𝒴₁ :=
  (W x₁ x₂).map Prod.fst

/-- Definitional unfolding of `receiverChannel`. -/
lemma receiverChannel_def (W : DiscreteWTHI 𝒳₁ 𝒳₂ 𝒴₁ 𝒴₂) (x₁ : 𝒳₁) (x₂ : 𝒳₂) :
    receiverChannel W x₁ x₂ = (W x₁ x₂).map Prod.fst := rfl

/-- Marginal discrete channel to the passive eavesdropper `𝒴₂`. -/
def eavesdropperChannel (W : DiscreteWTHI 𝒳₁ 𝒳₂ 𝒴₁ 𝒴₂) (x₁ : 𝒳₁) (x₂ : 𝒳₂) : PMF 𝒴₂ :=
  (W x₁ x₂).map Prod.snd

/-- Definitional unfolding of `eavesdropperChannel`. -/
lemma eavesdropperChannel_def (W : DiscreteWTHI 𝒳₁ 𝒳₂ 𝒴₁ 𝒴₂) (x₁ : 𝒳₁) (x₂ : 𝒳₂) :
    eavesdropperChannel W x₁ x₂ = (W x₁ x₂).map Prod.snd := rfl

/-- `n`-fold memoryless extension `W^n : (Fin n → 𝒳₁) → (Fin n → 𝒳₂) → PMF ((Fin n → 𝒴₁) ×
(Fin n → 𝒴₂))` of a discrete WT-HI `W`. -/
def wthiExtend (n : ℕ) (W : DiscreteWTHI 𝒳₁ 𝒳₂ 𝒴₁ 𝒴₂) (x₁ : Fin n → 𝒳₁)
    (x₂ : Fin n → 𝒳₂) : PMF ((Fin n → 𝒴₁) × (Fin n → 𝒴₂)) :=
  (PMF.pi fun i : Fin n ↦ W (x₁ i) (x₂ i)).map
    fun z ↦ (fun i ↦ (z i).1, fun i ↦ (z i).2)

/-- Definitional unfolding of `wthiExtend`. -/
lemma wthiExtend_def (n : ℕ) (W : DiscreteWTHI 𝒳₁ 𝒳₂ 𝒴₁ 𝒴₂) (x₁ : Fin n → 𝒳₁)
    (x₂ : Fin n → 𝒳₂) :
    wthiExtend n W x₁ x₂ =
      (PMF.pi fun i : Fin n ↦ W (x₁ i) (x₂ i)).map
        fun z ↦ (fun i ↦ (z i).1, fun i ↦ (z i).2) := rfl

private lemma pmf_map_pi_proj [Finite 𝒴₁] [Finite 𝒴₂] (n : ℕ)
    (W : DiscreteWTHI 𝒳₁ 𝒳₂ 𝒴₁ 𝒴₂) (x₁ : Fin n → 𝒳₁) (x₂ : Fin n → 𝒳₂) :
    (PMF.pi fun i : Fin n ↦ W (x₁ i) (x₂ i)).map (fun z i ↦ (z i).1) =
      PMF.pi fun i : Fin n ↦ receiverChannel W (x₁ i) (x₂ i) := by
  classical
  let _ : Fintype 𝒴₁ := Fintype.ofFinite 𝒴₁
  let _ : Fintype 𝒴₂ := Fintype.ofFinite 𝒴₂
  ext y₁
  rw [PMF.map_apply, PMF.pi_apply, tsum_fintype]
  have hpi_sum :
      (∑ z : Fin n → 𝒴₁ × 𝒴₂,
          if y₁ = (fun i ↦ (z i).1) then (PMF.pi fun i ↦ W (x₁ i) (x₂ i)) z else 0) =
        ∏ i : Fin n, ∑ ab : 𝒴₁ × 𝒴₂, if y₁ i = ab.1 then W (x₁ i) (x₂ i) ab else 0 := by
    rw [Fintype.prod_sum
      (fun i (ab : 𝒴₁ × 𝒴₂) ↦ if y₁ i = ab.1 then W (x₁ i) (x₂ i) ab else 0)]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    by_cases hy : y₁ = fun i ↦ (z i).1
    · subst hy; simp [PMF.pi_apply]
    · obtain ⟨j, hj⟩ := Function.ne_iff.mp hy
      rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])]
      simp [hy]
  have hrhs :
      (∏ i : Fin n, ∑ ab : 𝒴₁ × 𝒴₂, if y₁ i = ab.1 then W (x₁ i) (x₂ i) ab else 0) =
        ∏ i : Fin n, receiverChannel W (x₁ i) (x₂ i) (y₁ i) :=
    Finset.prod_congr rfl fun i _ ↦ by
      rw [receiverChannel_def, PMF.map_apply, tsum_fintype]
  convert hpi_sum.trans hrhs

private lemma pmf_map_pi_proj₂ [Finite 𝒴₁] [Finite 𝒴₂] (n : ℕ)
    (W : DiscreteWTHI 𝒳₁ 𝒳₂ 𝒴₁ 𝒴₂) (x₁ : Fin n → 𝒳₁) (x₂ : Fin n → 𝒳₂) :
    (PMF.pi fun i : Fin n ↦ W (x₁ i) (x₂ i)).map (fun z i ↦ (z i).2) =
      PMF.pi fun i : Fin n ↦ eavesdropperChannel W (x₁ i) (x₂ i) := by
  classical
  let _ : Fintype 𝒴₁ := Fintype.ofFinite 𝒴₁
  let _ : Fintype 𝒴₂ := Fintype.ofFinite 𝒴₂
  ext y₂
  rw [PMF.map_apply, PMF.pi_apply, tsum_fintype]
  have hpi_sum :
      (∑ z : Fin n → 𝒴₁ × 𝒴₂,
          if y₂ = (fun i ↦ (z i).2) then (PMF.pi fun i ↦ W (x₁ i) (x₂ i)) z else 0) =
        ∏ i : Fin n, ∑ ab : 𝒴₁ × 𝒴₂, if y₂ i = ab.2 then W (x₁ i) (x₂ i) ab else 0 := by
    rw [Fintype.prod_sum
      (fun i (ab : 𝒴₁ × 𝒴₂) ↦ if y₂ i = ab.2 then W (x₁ i) (x₂ i) ab else 0)]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    by_cases hy : y₂ = fun i ↦ (z i).2
    · subst hy; simp [PMF.pi_apply]
    · obtain ⟨j, hj⟩ := Function.ne_iff.mp hy
      rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])]
      simp [hy]
  have hrhs :
      (∏ i : Fin n, ∑ ab : 𝒴₁ × 𝒴₂, if y₂ i = ab.2 then W (x₁ i) (x₂ i) ab else 0) =
        ∏ i : Fin n, eavesdropperChannel W (x₁ i) (x₂ i) (y₂ i) :=
    Finset.prod_congr rfl fun i _ ↦ by
      rw [eavesdropperChannel_def, PMF.map_apply, tsum_fintype]
  convert hpi_sum.trans hrhs

/-- First marginal of `wthiExtend n W x₁ x₂` equals the product of single-letter receiver
marginals. -/
@[simp, grind =] theorem map_fst_wthiExtend [Finite 𝒴₁] [Finite 𝒴₂] (n : ℕ)
    (W : DiscreteWTHI 𝒳₁ 𝒳₂ 𝒴₁ 𝒴₂) (x₁ : Fin n → 𝒳₁) (x₂ : Fin n → 𝒳₂) :
    (wthiExtend n W x₁ x₂).map Prod.fst =
      PMF.pi fun i : Fin n ↦ receiverChannel W (x₁ i) (x₂ i) := by
  rw [wthiExtend_def, PMF.map_comp]
  exact pmf_map_pi_proj n W x₁ x₂

/-- Second marginal of `wthiExtend n W x₁ x₂` equals the product of single-letter eavesdropper
marginals. -/
@[simp, grind =] theorem map_snd_wthiExtend [Finite 𝒴₁] [Finite 𝒴₂] (n : ℕ)
    (W : DiscreteWTHI 𝒳₁ 𝒳₂ 𝒴₁ 𝒴₂) (x₁ : Fin n → 𝒳₁) (x₂ : Fin n → 𝒳₂) :
    (wthiExtend n W x₁ x₂).map Prod.snd =
      PMF.pi fun i : Fin n ↦ eavesdropperChannel W (x₁ i) (x₂ i) := by
  rw [wthiExtend_def, PMF.map_comp]
  exact pmf_map_pi_proj₂ n W x₁ x₂

/-- Block code of blocklength `n` and message size `M` for a WT-HI, consisting of a stochastic
encoder `encoder₁ : Fin M → PMF (Fin n → 𝒳₁)`, an independent stochastic helper
`encoder₂ : PMF (Fin n → 𝒳₂)`, and a deterministic decoder `decoder : (Fin n → 𝒴₁) → Fin M`. -/
@[ext]
structure WiretapHelperCode (𝒳₁ 𝒳₂ 𝒴₁ : Type*) (n M : ℕ) where
  /-- Stochastic encoder `f₁(x₁^n | w)` for confidential message `w : Fin M`. -/
  encoder₁ : Fin M → PMF (Fin n → 𝒳₁)
  /-- Independent stochastic encoder `f₂(x₂^n)` of the helping interferer. -/
  encoder₂ : PMF (Fin n → 𝒳₂)
  /-- Deterministic decoder `g : (Fin n → 𝒴₁) → Fin M` at the intended receiver. -/
  decoder : (Fin n → 𝒴₁) → Fin M

section ErrorProbabilities

variable [Fintype 𝒳₁] [Fintype 𝒳₂] [Fintype 𝒴₁] {n M : ℕ}

/-- Probability of decoding error `Pr{g(Y₁^n) ≠ w | w sent}` for message `w : Fin M`. -/
def codeMessageError (W : DiscreteWTHI 𝒳₁ 𝒳₂ 𝒴₁ 𝒴₂)
    (C : WiretapHelperCode 𝒳₁ 𝒳₂ 𝒴₁ n M) (w : Fin M) : ℝ :=
  ∑ x₁ : Fin n → 𝒳₁, ∑ x₂ : Fin n → 𝒳₂, ∑ y₁ : Fin n → 𝒴₁,
    if C.decoder y₁ ≠ w then
      (C.encoder₁ w x₁).toReal * (C.encoder₂ x₂).toReal *
        (PMF.pi (fun i ↦ receiverChannel W (x₁ i) (x₂ i)) y₁).toReal
    else 0

/-- Definitional unfolding of `codeMessageError`. -/
lemma codeMessageError_def (W : DiscreteWTHI 𝒳₁ 𝒳₂ 𝒴₁ 𝒴₂)
    (C : WiretapHelperCode 𝒳₁ 𝒳₂ 𝒴₁ n M) (w : Fin M) :
    codeMessageError W C w =
      ∑ x₁ : Fin n → 𝒳₁, ∑ x₂ : Fin n → 𝒳₂, ∑ y₁ : Fin n → 𝒴₁,
        if C.decoder y₁ ≠ w then
          (C.encoder₁ w x₁).toReal * (C.encoder₂ x₂).toReal *
            (PMF.pi (fun i ↦ receiverChannel W (x₁ i) (x₂ i)) y₁).toReal
        else 0 := rfl

/-- Average probability of decoding error `P_e = (1 / M) ∑_{w} Pr{g(Y₁^n) ≠ w | w sent}`. -/
def avgBlockErrorWTHI (W : DiscreteWTHI 𝒳₁ 𝒳₂ 𝒴₁ 𝒴₂)
    (C : WiretapHelperCode 𝒳₁ 𝒳₂ 𝒴₁ n M) : ℝ :=
  (∑ w : Fin M, codeMessageError W C w) / (M : ℝ)

/-- Definitional unfolding of `avgBlockErrorWTHI`. -/
lemma avgBlockErrorWTHI_def (W : DiscreteWTHI 𝒳₁ 𝒳₂ 𝒴₁ 𝒴₂)
    (C : WiretapHelperCode 𝒳₁ 𝒳₂ 𝒴₁ n M) :
    avgBlockErrorWTHI W C = (∑ w : Fin M, codeMessageError W C w) / (M : ℝ) := rfl

end ErrorProbabilities

section Equivocation

variable {n M : ℕ}

/-- Joint probability mass function of `(W, Y₂^n)` induced by a uniform message `W` on `Fin M`
(`0 < M`) and code `C` across `W`. -/
def codeMessageEavesdropperPMF [NeZero M] (W : DiscreteWTHI 𝒳₁ 𝒳₂ 𝒴₁ 𝒴₂)
    (C : WiretapHelperCode 𝒳₁ 𝒳₂ 𝒴₁ n M) : PMF (Fin M × (Fin n → 𝒴₂)) :=
  (PMF.uniformFintype (Fin M)).bind fun w ↦
    (C.encoder₁ w).bind fun x₁ ↦
      C.encoder₂.bind fun x₂ ↦
        (PMF.pi fun i ↦ eavesdropperChannel W (x₁ i) (x₂ i)).map fun y₂ ↦ (w, y₂)

/-- Definitional unfolding of `codeMessageEavesdropperPMF`. -/
lemma codeMessageEavesdropperPMF_def [NeZero M] (W : DiscreteWTHI 𝒳₁ 𝒳₂ 𝒴₁ 𝒴₂)
    (C : WiretapHelperCode 𝒳₁ 𝒳₂ 𝒴₁ n M) :
    codeMessageEavesdropperPMF W C =
      (PMF.uniformFintype (Fin M)).bind fun w ↦
        (C.encoder₁ w).bind fun x₁ ↦
          C.encoder₂.bind fun x₂ ↦
            (PMF.pi fun i ↦ eavesdropperChannel W (x₁ i) (x₂ i)).map fun y₂ ↦ (w, y₂) := rfl

/-- Base-`2` equivocation rate `(1 / n) H₂(W | Y₂^n)` (in bits per channel use) of code `C`. -/
def equivocationRateWTHI [Fintype 𝒴₂] [NeZero M] (W : DiscreteWTHI 𝒳₁ 𝒳₂ 𝒴₁ 𝒴₂)
    (C : WiretapHelperCode 𝒳₁ 𝒳₂ 𝒴₁ n M) : ℝ :=
  let _ : MeasurableSpace (Fin M) := ⊤
  let _ : MeasurableSpace (Fin n → 𝒴₂) := ⊤
  condEntropyReal (codeMessageEavesdropperPMF W C).toMeasure / ((n : ℝ) * Real.log 2)

/-- Definitional unfolding of `equivocationRateWTHI`. -/
lemma equivocationRateWTHI_def [Fintype 𝒴₂] [NeZero M] (W : DiscreteWTHI 𝒳₁ 𝒳₂ 𝒴₁ 𝒴₂)
    (C : WiretapHelperCode 𝒳₁ 𝒳₂ 𝒴₁ n M) :
    equivocationRateWTHI W C =
      let _ : MeasurableSpace (Fin M) := ⊤
      let _ : MeasurableSpace (Fin n → 𝒴₂) := ⊤
      condEntropyReal (codeMessageEavesdropperPMF W C).toMeasure / ((n : ℝ) * Real.log 2) := rfl

end Equivocation

section AchievableSecrecy

variable [Fintype 𝒳₁] [Fintype 𝒳₂] [Fintype 𝒴₁] [Fintype 𝒴₂]

/-- Operational achievability of a secrecy rate `R_s ≥ 0` (in bits per channel use) for a
discrete memoryless WT-HI `W`: for every `ε > 0` and all sufficiently large blocklengths `n`,
there exists an `(M, n)` code with `M ≥ 2^{n R_s}`, `avgBlockErrorWTHI W C ≤ ε`, and
`R_s - equivocationRateWTHI W C ≤ ε`. -/
def IsAchievableSecrecyRate (W : DiscreteWTHI 𝒳₁ 𝒳₂ 𝒴₁ 𝒴₂) (R_s : ℝ) : Prop :=
  0 ≤ R_s ∧ ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
    ∃ (M : ℕ) (_ : NeZero M) (C : WiretapHelperCode 𝒳₁ 𝒳₂ 𝒴₁ n M),
      (2 : ℝ) ^ ((n : ℝ) * R_s) ≤ (M : ℝ) ∧
        avgBlockErrorWTHI W C ≤ ε ∧
        R_s - equivocationRateWTHI W C ≤ ε

/-- Definitional unfolding of `IsAchievableSecrecyRate`. -/
lemma isAchievableSecrecyRate_def (W : DiscreteWTHI 𝒳₁ 𝒳₂ 𝒴₁ 𝒴₂) (R_s : ℝ) :
    IsAchievableSecrecyRate W R_s =
      (0 ≤ R_s ∧ ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
        ∃ (M : ℕ) (_ : NeZero M) (C : WiretapHelperCode 𝒳₁ 𝒳₂ 𝒴₁ n M),
          (2 : ℝ) ^ ((n : ℝ) * R_s) ≤ (M : ℝ) ∧
            avgBlockErrorWTHI W C ≤ ε ∧
            R_s - equivocationRateWTHI W C ≤ ε) := rfl

/-- Equivalence characterization of `IsAchievableSecrecyRate`. -/
@[simp, grind =] theorem isAchievableSecrecyRate_iff {W : DiscreteWTHI 𝒳₁ 𝒳₂ 𝒴₁ 𝒴₂} {R_s : ℝ} :
    IsAchievableSecrecyRate W R_s ↔
      0 ≤ R_s ∧ ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
        ∃ (M : ℕ) (_ : NeZero M) (C : WiretapHelperCode 𝒳₁ 𝒳₂ 𝒴₁ n M),
          (2 : ℝ) ^ ((n : ℝ) * R_s) ≤ (M : ℝ) ∧
            avgBlockErrorWTHI W C ≤ ε ∧
            R_s - equivocationRateWTHI W C ≤ ε := Iff.rfl

end AchievableSecrecy

end SystemModel

/-! ### Single-letter mutual informations and WT-HI rate regions -/

section RateRegions

section ReceiverMutualInfo

variable {𝒳₁ 𝒳₂ 𝒴₁ 𝒴₂ : Type*} [Fintype 𝒳₁] [Fintype 𝒳₂] [Fintype 𝒴₁]

/-- Base-`2` conditional mutual information `I(X₁; Y₁ | X₂)` under product input `(p₁, p₂)`. -/
def condMutualInfo₁Receiver (W : DiscreteWTHI 𝒳₁ 𝒳₂ 𝒴₁ 𝒴₂) (p₁ : PMF 𝒳₁) (p₂ : PMF 𝒳₂) : ℝ :=
  ∑ x₂ : 𝒳₂, (p₂ x₂).toReal * channelMutualInfo p₁ (fun x₁ ↦ receiverChannel W x₁ x₂)

/-- Definitional unfolding of `condMutualInfo₁Receiver`. -/
lemma condMutualInfo₁Receiver_def (W : DiscreteWTHI 𝒳₁ 𝒳₂ 𝒴₁ 𝒴₂) (p₁ : PMF 𝒳₁) (p₂ : PMF 𝒳₂) :
    condMutualInfo₁Receiver W p₁ p₂ =
      ∑ x₂ : 𝒳₂, (p₂ x₂).toReal * channelMutualInfo p₁ (fun x₁ ↦ receiverChannel W x₁ x₂) := rfl

/-- Base-`2` conditional mutual information `I(X₂; Y₁ | X₁)` under product input `(p₁, p₂)`. -/
def condMutualInfo₂Receiver (W : DiscreteWTHI 𝒳₁ 𝒳₂ 𝒴₁ 𝒴₂) (p₁ : PMF 𝒳₁) (p₂ : PMF 𝒳₂) : ℝ :=
  ∑ x₁ : 𝒳₁, (p₁ x₁).toReal * channelMutualInfo p₂ (fun x₂ ↦ receiverChannel W x₁ x₂)

/-- Definitional unfolding of `condMutualInfo₂Receiver`. -/
lemma condMutualInfo₂Receiver_def (W : DiscreteWTHI 𝒳₁ 𝒳₂ 𝒴₁ 𝒴₂) (p₁ : PMF 𝒳₁) (p₂ : PMF 𝒳₂) :
    condMutualInfo₂Receiver W p₁ p₂ =
      ∑ x₁ : 𝒳₁, (p₁ x₁).toReal * channelMutualInfo p₂ (fun x₂ ↦ receiverChannel W x₁ x₂) := rfl

/-- Base-`2` joint mutual information `I(X₁, X₂; Y₁)` under product input `(p₁, p₂)`. -/
def jointMutualInfoReceiver (W : DiscreteWTHI 𝒳₁ 𝒳₂ 𝒴₁ 𝒴₂) (p₁ : PMF 𝒳₁) (p₂ : PMF 𝒳₂) : ℝ :=
  channelMutualInfo (p₁.bind fun x₁ ↦ p₂.map fun x₂ ↦ (x₁, x₂))
    (fun z : 𝒳₁ × 𝒳₂ ↦ receiverChannel W z.1 z.2)

/-- Definitional unfolding of `jointMutualInfoReceiver`. -/
lemma jointMutualInfoReceiver_def (W : DiscreteWTHI 𝒳₁ 𝒳₂ 𝒴₁ 𝒴₂) (p₁ : PMF 𝒳₁) (p₂ : PMF 𝒳₂) :
    jointMutualInfoReceiver W p₁ p₂ =
      channelMutualInfo (p₁.bind fun x₁ ↦ p₂.map fun x₂ ↦ (x₁, x₂))
        (fun z : 𝒳₁ × 𝒳₂ ↦ receiverChannel W z.1 z.2) := rfl

/-- Base-`2` marginal mutual information `I(X₁; Y₁)` treating `X₂` as noise under `(p₁, p₂)`. -/
def marginalMutualInfoReceiver (W : DiscreteWTHI 𝒳₁ 𝒳₂ 𝒴₁ 𝒴₂) (p₁ : PMF 𝒳₁) (p₂ : PMF 𝒳₂) :
    ℝ :=
  channelMutualInfo p₁ (fun x₁ ↦ p₂.bind fun x₂ ↦ receiverChannel W x₁ x₂)

omit [Fintype 𝒳₂] in
/-- Definitional unfolding of `marginalMutualInfoReceiver`. -/
lemma marginalMutualInfoReceiver_def (W : DiscreteWTHI 𝒳₁ 𝒳₂ 𝒴₁ 𝒴₂) (p₁ : PMF 𝒳₁)
    (p₂ : PMF 𝒳₂) :
    marginalMutualInfoReceiver W p₁ p₂ =
      channelMutualInfo p₁ (fun x₁ ↦ p₂.bind fun x₂ ↦ receiverChannel W x₁ x₂) := rfl

end ReceiverMutualInfo

section EavesdropperMutualInfo

variable {𝒳₁ 𝒳₂ 𝒴₁ 𝒴₂ : Type*} [Fintype 𝒳₁] [Fintype 𝒳₂] [Fintype 𝒴₂]

/-- Base-`2` conditional mutual information `I(X₁; Y₂ | X₂)` at the eavesdropper under `(p₁, p₂)`.
-/
def condMutualInfo₁Eavesdropper (W : DiscreteWTHI 𝒳₁ 𝒳₂ 𝒴₁ 𝒴₂) (p₁ : PMF 𝒳₁) (p₂ : PMF 𝒳₂) :
    ℝ :=
  ∑ x₂ : 𝒳₂, (p₂ x₂).toReal * channelMutualInfo p₁ (fun x₁ ↦ eavesdropperChannel W x₁ x₂)

/-- Definitional unfolding of `condMutualInfo₁Eavesdropper`. -/
lemma condMutualInfo₁Eavesdropper_def (W : DiscreteWTHI 𝒳₁ 𝒳₂ 𝒴₁ 𝒴₂) (p₁ : PMF 𝒳₁)
    (p₂ : PMF 𝒳₂) :
    condMutualInfo₁Eavesdropper W p₁ p₂ =
      ∑ x₂ : 𝒳₂, (p₂ x₂).toReal * channelMutualInfo p₁ (fun x₁ ↦ eavesdropperChannel W x₁ x₂) :=
  rfl

/-- Base-`2` conditional mutual information `I(X₂; Y₂ | X₁)` at the eavesdropper under `(p₁, p₂)`.
-/
def condMutualInfo₂Eavesdropper (W : DiscreteWTHI 𝒳₁ 𝒳₂ 𝒴₁ 𝒴₂) (p₁ : PMF 𝒳₁) (p₂ : PMF 𝒳₂) :
    ℝ :=
  ∑ x₁ : 𝒳₁, (p₁ x₁).toReal * channelMutualInfo p₂ (fun x₂ ↦ eavesdropperChannel W x₁ x₂)

/-- Definitional unfolding of `condMutualInfo₂Eavesdropper`. -/
lemma condMutualInfo₂Eavesdropper_def (W : DiscreteWTHI 𝒳₁ 𝒳₂ 𝒴₁ 𝒴₂) (p₁ : PMF 𝒳₁)
    (p₂ : PMF 𝒳₂) :
    condMutualInfo₂Eavesdropper W p₁ p₂ =
      ∑ x₁ : 𝒳₁, (p₁ x₁).toReal * channelMutualInfo p₂ (fun x₂ ↦ eavesdropperChannel W x₁ x₂) :=
  rfl

/-- Base-`2` joint mutual information `I(X₁, X₂; Y₂)` at the eavesdropper under `(p₁, p₂)`. -/
def jointMutualInfoEavesdropper (W : DiscreteWTHI 𝒳₁ 𝒳₂ 𝒴₁ 𝒴₂) (p₁ : PMF 𝒳₁) (p₂ : PMF 𝒳₂) :
    ℝ :=
  channelMutualInfo (p₁.bind fun x₁ ↦ p₂.map fun x₂ ↦ (x₁, x₂))
    (fun z : 𝒳₁ × 𝒳₂ ↦ eavesdropperChannel W z.1 z.2)

/-- Definitional unfolding of `jointMutualInfoEavesdropper`. -/
lemma jointMutualInfoEavesdropper_def (W : DiscreteWTHI 𝒳₁ 𝒳₂ 𝒴₁ 𝒴₂) (p₁ : PMF 𝒳₁)
    (p₂ : PMF 𝒳₂) :
    jointMutualInfoEavesdropper W p₁ p₂ =
      channelMutualInfo (p₁.bind fun x₁ ↦ p₂.map fun x₂ ↦ (x₁, x₂))
        (fun z : 𝒳₁ × 𝒳₂ ↦ eavesdropperChannel W z.1 z.2) := rfl

/-- Base-`2` marginal mutual information `I(X₁; Y₂)` at the eavesdropper under `(p₁, p₂)`. -/
def marginalMutualInfoEavesdropper (W : DiscreteWTHI 𝒳₁ 𝒳₂ 𝒴₁ 𝒴₂) (p₁ : PMF 𝒳₁) (p₂ : PMF 𝒳₂) :
    ℝ :=
  channelMutualInfo p₁ (fun x₁ ↦ p₂.bind fun x₂ ↦ eavesdropperChannel W x₁ x₂)

omit [Fintype 𝒳₂] in
/-- Definitional unfolding of `marginalMutualInfoEavesdropper`. -/
lemma marginalMutualInfoEavesdropper_def (W : DiscreteWTHI 𝒳₁ 𝒳₂ 𝒴₁ 𝒴₂) (p₁ : PMF 𝒳₁)
    (p₂ : PMF 𝒳₂) :
    marginalMutualInfoEavesdropper W p₁ p₂ =
      channelMutualInfo p₁ (fun x₁ ↦ p₂.bind fun x₂ ↦ eavesdropperChannel W x₁ x₂) := rfl

end EavesdropperMutualInfo

end RateRegions

section AbstractRegions

/-- Closed multiple-access achievable rate region `ℛ₁^[MAC]` for the intended receiver. -/
def closedMacRegion (i1g2 i2g1 i12 : ℝ) : Set (ℝ × ℝ) :=
  {r : ℝ × ℝ | 0 ≤ r.1 ∧ 0 ≤ r.2 ∧ r.1 ≤ i1g2 ∧ r.2 ≤ i2g1 ∧ r.1 + r.2 ≤ i12}

/-- Definitional unfolding of `closedMacRegion`. -/
lemma closedMacRegion_def (i1g2 i2g1 i12 : ℝ) :
    closedMacRegion i1g2 i2g1 i12 =
      {r : ℝ × ℝ | 0 ≤ r.1 ∧ 0 ≤ r.2 ∧ r.1 ≤ i1g2 ∧ r.2 ≤ i2g1 ∧ r.1 + r.2 ≤ i12} := rfl

/-- Membership characterization for `closedMacRegion`. -/
@[simp, grind =] theorem mem_closedMacRegion_iff {i1g2 i2g1 i12 : ℝ} {r : ℝ × ℝ} :
    r ∈ closedMacRegion i1g2 i2g1 i12 ↔
      0 ≤ r.1 ∧ 0 ≤ r.2 ∧ r.1 ≤ i1g2 ∧ r.2 ≤ i2g1 ∧ r.1 + r.2 ≤ i12 := Iff.rfl

/-- Eavesdropper MAC decodability region `ℛ₂^[MAC]` with closed right boundary
`R₂ ≤ I(X₂; Y₂ | X₁)`. -/
def openMacRegion (i1g2 i2g1 i12 : ℝ) : Set (ℝ × ℝ) :=
  {r : ℝ × ℝ | 0 ≤ r.1 ∧ 0 ≤ r.2 ∧ r.1 < i1g2 ∧ r.2 ≤ i2g1 ∧ r.1 + r.2 < i12}

/-- Definitional unfolding of `openMacRegion`. -/
lemma openMacRegion_def (i1g2 i2g1 i12 : ℝ) :
    openMacRegion i1g2 i2g1 i12 =
      {r : ℝ × ℝ | 0 ≤ r.1 ∧ 0 ≤ r.2 ∧ r.1 < i1g2 ∧ r.2 ≤ i2g1 ∧ r.1 + r.2 < i12} := rfl

/-- Membership characterization for `openMacRegion`. -/
@[simp, grind =] theorem mem_openMacRegion_iff {i1g2 i2g1 i12 : ℝ} {r : ℝ × ℝ} :
    r ∈ openMacRegion i1g2 i2g1 i12 ↔
      0 ≤ r.1 ∧ 0 ≤ r.2 ∧ r.1 < i1g2 ∧ r.2 ≤ i2g1 ∧ r.1 + r.2 < i12 := Iff.rfl

/-- Literal eavesdropper MAC region from `IASC_v10.tex:263-270` with strict `R₂ < I(X₂; Y₂ | X₁)`.
-/
def literalOpenMacRegion (i1g2 i2g1 i12 : ℝ) : Set (ℝ × ℝ) :=
  {r : ℝ × ℝ | 0 ≤ r.1 ∧ 0 ≤ r.2 ∧ r.1 < i1g2 ∧ r.2 < i2g1 ∧ r.1 + r.2 < i12}

/-- Definitional unfolding of `literalOpenMacRegion`. -/
lemma literalOpenMacRegion_def (i1g2 i2g1 i12 : ℝ) :
    literalOpenMacRegion i1g2 i2g1 i12 =
      {r : ℝ × ℝ | 0 ≤ r.1 ∧ 0 ≤ r.2 ∧ r.1 < i1g2 ∧ r.2 < i2g1 ∧ r.1 + r.2 < i12} := rfl

/-- Membership characterization for `literalOpenMacRegion`. -/
@[simp, grind =] theorem mem_literalOpenMacRegion_iff {i1g2 i2g1 i12 : ℝ} {r : ℝ × ℝ} :
    r ∈ literalOpenMacRegion i1g2 i2g1 i12 ↔
      0 ≤ r.1 ∧ 0 ≤ r.2 ∧ r.1 < i1g2 ∧ r.2 < i2g1 ∧ r.1 + r.2 < i12 := Iff.rfl

/-- Treating-interference-as-noise region `ℛ₁^[S]` for the intended receiver. -/
def closedSingleRegion (i1 i2g1 : ℝ) : Set (ℝ × ℝ) :=
  {r : ℝ × ℝ | 0 ≤ r.1 ∧ 0 ≤ r.2 ∧ r.1 ≤ i1 ∧ i2g1 < r.2}

/-- Definitional unfolding of `closedSingleRegion`. -/
lemma closedSingleRegion_def (i1 i2g1 : ℝ) :
    closedSingleRegion i1 i2g1 =
      {r : ℝ × ℝ | 0 ≤ r.1 ∧ 0 ≤ r.2 ∧ r.1 ≤ i1 ∧ i2g1 < r.2} := rfl

/-- Membership characterization for `closedSingleRegion`. -/
@[simp, grind =] theorem mem_closedSingleRegion_iff {i1 i2g1 : ℝ} {r : ℝ × ℝ} :
    r ∈ closedSingleRegion i1 i2g1 ↔ 0 ≤ r.1 ∧ 0 ≤ r.2 ∧ r.1 ≤ i1 ∧ i2g1 < r.2 := Iff.rfl

/-- Treating-interference-as-noise region `ℛ₂^[S]` for the eavesdropper. -/
def openSingleRegion (i1 i2g1 : ℝ) : Set (ℝ × ℝ) :=
  {r : ℝ × ℝ | 0 ≤ r.1 ∧ 0 ≤ r.2 ∧ r.1 < i1 ∧ i2g1 < r.2}

/-- Definitional unfolding of `openSingleRegion`. -/
lemma openSingleRegion_def (i1 i2g1 : ℝ) :
    openSingleRegion i1 i2g1 =
      {r : ℝ × ℝ | 0 ≤ r.1 ∧ 0 ≤ r.2 ∧ r.1 < i1 ∧ i2g1 < r.2} := rfl

/-- Membership characterization for `openSingleRegion`. -/
@[simp, grind =] theorem mem_openSingleRegion_iff {i1 i2g1 : ℝ} {r : ℝ × ℝ} :
    r ∈ openSingleRegion i1 i2g1 ↔ 0 ≤ r.1 ∧ 0 ≤ r.2 ∧ r.1 < i1 ∧ i2g1 < r.2 := Iff.rfl

/-- Supremum of `R_{1,s} ≥ 0` over rate splits `R_{1,s} + R_{1,d} = R₁` (`R_{1,d} ≥ 0`) with
`(R₁, R₂) ∈ r1Set` and `(R_{1,d}, R₂) ∉ r2Set`. -/
def regionSecrecyRate (r1Set r2Set : Set (ℝ × ℝ)) : ℝ :=
  sSup {rs : ℝ | ∃ r1 r2 r1d : ℝ,
    0 ≤ rs ∧ 0 ≤ r1d ∧ rs + r1d = r1 ∧ (r1, r2) ∈ r1Set ∧ (r1d, r2) ∉ r2Set}

/-- Definitional unfolding of `regionSecrecyRate`. -/
lemma regionSecrecyRate_def (r1Set r2Set : Set (ℝ × ℝ)) :
    regionSecrecyRate r1Set r2Set =
      sSup {rs : ℝ | ∃ r1 r2 r1d : ℝ,
        0 ≤ rs ∧ 0 ≤ r1d ∧ rs + r1d = r1 ∧ (r1, r2) ∈ r1Set ∧ (r1d, r2) ∉ r2Set} := rfl

/-- Literal region supremum from `IASC_v10.tex:291-297` without `R_{1,d} ≥ 0`. -/
def literalRegionSecrecyRate (r1Set r2Set : Set (ℝ × ℝ)) : EReal :=
  sSup ((fun rs : ℝ ↦ (rs : EReal)) '' {rs : ℝ | ∃ r1 r2 r1d : ℝ,
    0 ≤ rs ∧ rs + r1d = r1 ∧ (r1, r2) ∈ r1Set ∧ (r1d, r2) ∉ r2Set})

/-- Definitional unfolding of `literalRegionSecrecyRate`. -/
lemma literalRegionSecrecyRate_def (r1Set r2Set : Set (ℝ × ℝ)) :
    literalRegionSecrecyRate r1Set r2Set =
      sSup ((fun rs : ℝ ↦ (rs : EReal)) '' {rs : ℝ | ∃ r1 r2 r1d : ℝ,
        0 ≤ rs ∧ rs + r1d = r1 ∧ (r1, r2) ∈ r1Set ∧ (r1d, r2) ∉ r2Set}) := rfl

section DiscreteSingleLetter

variable {𝒳₁ 𝒳₂ 𝒴₁ 𝒴₂ : Type*} [Fintype 𝒳₁] [Fintype 𝒳₂] [Fintype 𝒴₁] [Fintype 𝒴₂]

/-- Single-letter secrecy rate for a fixed product input distribution `(p₁, p₂)` on `W`. -/
def productSecrecyRate (W : DiscreteWTHI 𝒳₁ 𝒳₂ 𝒴₁ 𝒴₂) (p₁ : PMF 𝒳₁) (p₂ : PMF 𝒳₂) : ℝ :=
  regionSecrecyRate
    (closedMacRegion (condMutualInfo₁Receiver W p₁ p₂) (condMutualInfo₂Receiver W p₁ p₂)
        (jointMutualInfoReceiver W p₁ p₂) ∪
      closedSingleRegion (marginalMutualInfoReceiver W p₁ p₂) (condMutualInfo₂Receiver W p₁ p₂))
    (openMacRegion (condMutualInfo₁Eavesdropper W p₁ p₂) (condMutualInfo₂Eavesdropper W p₁ p₂)
        (jointMutualInfoEavesdropper W p₁ p₂) ∪
      openSingleRegion (marginalMutualInfoEavesdropper W p₁ p₂)
        (condMutualInfo₂Eavesdropper W p₁ p₂))

/-- Definitional unfolding of `productSecrecyRate`. -/
lemma productSecrecyRate_def (W : DiscreteWTHI 𝒳₁ 𝒳₂ 𝒴₁ 𝒴₂) (p₁ : PMF 𝒳₁) (p₂ : PMF 𝒳₂) :
    productSecrecyRate W p₁ p₂ =
      regionSecrecyRate
        (closedMacRegion (condMutualInfo₁Receiver W p₁ p₂) (condMutualInfo₂Receiver W p₁ p₂)
            (jointMutualInfoReceiver W p₁ p₂) ∪
          closedSingleRegion (marginalMutualInfoReceiver W p₁ p₂)
            (condMutualInfo₂Receiver W p₁ p₂))
        (openMacRegion (condMutualInfo₁Eavesdropper W p₁ p₂) (condMutualInfo₂Eavesdropper W p₁ p₂)
            (jointMutualInfoEavesdropper W p₁ p₂) ∪
          openSingleRegion (marginalMutualInfoEavesdropper W p₁ p₂)
            (condMutualInfo₂Eavesdropper W p₁ p₂)) := rfl

/-- Single-letter achievable secrecy rate of Theorem 1 (Eqs. (4)–(9)) maximized over all
product input distributions `(p₁, p₂)`. -/
def singleLetterSecrecyRate (W : DiscreteWTHI 𝒳₁ 𝒳₂ 𝒴₁ 𝒴₂) : ℝ :=
  sSup (Set.range fun p : PMF 𝒳₁ × PMF 𝒳₂ ↦ productSecrecyRate W p.1 p.2)

/-- Definitional unfolding of `singleLetterSecrecyRate`. -/
lemma singleLetterSecrecyRate_def (W : DiscreteWTHI 𝒳₁ 𝒳₂ 𝒴₁ 𝒴₂) :
    singleLetterSecrecyRate W =
      sSup (Set.range fun p : PMF 𝒳₁ × PMF 𝒳₂ ↦ productSecrecyRate W p.1 p.2) := rfl

/-- Literal single-letter formula of `IASC_v10.tex:291-297` in `EReal` using
`literalOpenMacRegion` and `literalRegionSecrecyRate`, formalizing the boundary discrepancy
analysis in `README.md`. -/
def literalSingleLetterSecrecyRate (W : DiscreteWTHI 𝒳₁ 𝒳₂ 𝒴₁ 𝒴₂) : EReal :=
  sSup (Set.range fun p : PMF 𝒳₁ × PMF 𝒳₂ ↦
    literalRegionSecrecyRate
      (closedMacRegion (condMutualInfo₁Receiver W p.1 p.2) (condMutualInfo₂Receiver W p.1 p.2)
          (jointMutualInfoReceiver W p.1 p.2) ∪
        closedSingleRegion (marginalMutualInfoReceiver W p.1 p.2)
          (condMutualInfo₂Receiver W p.1 p.2))
      (literalOpenMacRegion (condMutualInfo₁Eavesdropper W p.1 p.2)
          (condMutualInfo₂Eavesdropper W p.1 p.2) (jointMutualInfoEavesdropper W p.1 p.2) ∪
        openSingleRegion (marginalMutualInfoEavesdropper W p.1 p.2)
          (condMutualInfo₂Eavesdropper W p.1 p.2)))

/-- Definitional unfolding of `literalSingleLetterSecrecyRate`. -/
lemma literalSingleLetterSecrecyRate_def (W : DiscreteWTHI 𝒳₁ 𝒳₂ 𝒴₁ 𝒴₂) :
    literalSingleLetterSecrecyRate W =
      sSup (Set.range fun p : PMF 𝒳₁ × PMF 𝒳₂ ↦
        literalRegionSecrecyRate
          (closedMacRegion (condMutualInfo₁Receiver W p.1 p.2) (condMutualInfo₂Receiver W p.1 p.2)
              (jointMutualInfoReceiver W p.1 p.2) ∪
            closedSingleRegion (marginalMutualInfoReceiver W p.1 p.2)
              (condMutualInfo₂Receiver W p.1 p.2))
          (literalOpenMacRegion (condMutualInfo₁Eavesdropper W p.1 p.2)
              (condMutualInfo₂Eavesdropper W p.1 p.2) (jointMutualInfoEavesdropper W p.1 p.2) ∪
            openSingleRegion (marginalMutualInfoEavesdropper W p.1 p.2)
              (condMutualInfo₂Eavesdropper W p.1 p.2))) := rfl

end DiscreteSingleLetter

end AbstractRegions

end Papers.arxiv_0804_1382

end
