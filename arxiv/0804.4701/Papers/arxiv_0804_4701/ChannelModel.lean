module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chao Wang, Yijia Fan, Ioannis Krikidis,
   John S. Thompson, H. Vincent Poor, "Superposition-Coded Concurrent Decode-and-Forward
   Relaying", arXiv:0804.4701 (v1), https://arxiv.org/abs/0804.4701v1. Original paper copyright
   (c) 2008 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Probability.Distributions.Gamma
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic
public import PaperLib.Probability.Distributions.MonotonePushforward

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Block
import TauCeti.Analysis.Matrix.PosSemidef.Determinant
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Gamma.Basic

/-!
# Rayleigh MIMO-MAC Channel Model for Superposition-Coded Concurrent DF Relaying

This module formalizes the canonical Rayleigh fading probability space, the superposition-coded
concurrent decode-and-forward (DF) relaying schedule and uniform power allocation, the equivalent
`(M * L + 2) * N × (M * L)` multiple-input multiple-output (MIMO) channel matrix, and the
multiple-access channel (MAC) subset outage events and probabilities under standard Lean axioms.

## Main declarations

- `ChannelSpace`, `rayleighChannelMeasure`, `hasLaw_channelEval`, `iIndepFun_channelEval`,
  `hasLaw_channelEntry`: product Rayleigh fading space for `M` sources and `2` relays to an
  `N`-antenna destination.
- `nodeNormSq`, `hasLaw_nodeNormSq`, `ae_pos_nodeNormSq`: squared Euclidean norms of node fading
  vectors and their `gammaMeasure N 1` distribution.
- `slotNode`, `slotCoeff`, `channelMatrix`: time-slot node assignment, unit-slot-power
  coefficients, and equivalent `(M * L + 2) * N × (M * L)` channel matrix.
- `channelSubmatrix`, `subsetGramSum`, `det_one_add_smul_subsetGramSum_eq`: subset channel
  submatrices, rank-one Gram sums, and the Weinstein–Aronszajn determinant identity.
- `subsetOutageEvent`, `macOutageEvent`, `macOutageProb`, `macOutageProb_le_sum_subsetOutageProb`,
  `singleton_outageProb_le_macOutageProb`: MAC subset and overall outage events and bounds.
- `witnessChannel`, `witness_channelModel_nonvacuous`: active benchmark witness for `M = 2, L = 2,
  N = 2`.

## Source correspondence

- `ISIT08_Final_Submission.tex` (`arXiv:0804.4701v1`):
  - Two-source and `M`-source concurrent DF system models (Eqs. (2)–(3) and Fig. 1(e)).
  - MAC rate constraints and outage events (Eqs. (5)–(7)).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ComplexOrder ENNReal Matrix

namespace Papers.arxiv_0804_4701

/-! ### 1. Canonical Channel Probability Space and Rayleigh Fading Law -/

/-- Canonical fading realization space for `M` single-antenna sources (`Sum.inl i`), two
single-antenna relays (`Sum.inr 0`, `Sum.inr 1`), and an `N`-antenna destination. -/
abbrev ChannelSpace (M N : ℕ) : Type := (Fin M ⊕ Fin 2) → Fin N → ℂ

/-- Independent circularly symmetric standard complex Gaussian fading measure across all `M + 2`
transmitting nodes, each carrying an `N`-antenna vector with distribution `CN(0, I_N)`. -/
noncomputable def rayleighChannelMeasure (M N : ℕ) : Measure (ChannelSpace M N) :=
  Measure.pi fun _ ↦
    TauCeti.Probability.properComplexGaussianMeasure (0 : Fin N → ℂ)
      (1 : Matrix (Fin N) (Fin N) ℂ)

/-- Definitional expansion of `rayleighChannelMeasure`. -/
theorem rayleighChannelMeasure_def (M N : ℕ) :
    rayleighChannelMeasure M N =
      Measure.pi fun _ ↦
        TauCeti.Probability.properComplexGaussianMeasure (0 : Fin N → ℂ)
          (1 : Matrix (Fin N) (Fin N) ℂ) :=
  rfl

/-- `rayleighChannelMeasure M N` is a Borel probability measure. -/
instance instIsProbabilityMeasureRayleighChannelMeasure (M N : ℕ) :
    IsProbabilityMeasure (rayleighChannelMeasure M N) := by
  rw [rayleighChannelMeasure_def]
  infer_instance

/-- Coordinate evaluation of a node's channel vector is measurable. -/
theorem measurable_channelEval {M N : ℕ} (u : Fin M ⊕ Fin 2) :
    Measurable (fun ω : ChannelSpace M N ↦ ω u) :=
  measurable_pi_apply u

/-- Each node's channel fading vector is distributed as `properComplexGaussianMeasure 0 1`. -/
theorem hasLaw_channelEval {M N : ℕ} (u : Fin M ⊕ Fin 2) :
    HasLaw (fun ω : ChannelSpace M N ↦ ω u)
      (TauCeti.Probability.properComplexGaussianMeasure (0 : Fin N → ℂ)
        (1 : Matrix (Fin N) (Fin N) ℂ))
      (rayleighChannelMeasure M N) :=
  ⟨(measurable_channelEval u).aemeasurable,
    (MeasureTheory.measurePreserving_eval _ u).map_eq⟩

/-- The channel vectors of the `M + 2` transmitting nodes are mutually independent under
`rayleighChannelMeasure M N`. -/
theorem iIndepFun_channelEval (M N : ℕ) :
    iIndepFun (fun (u : Fin M ⊕ Fin 2) (ω : ChannelSpace M N) ↦ ω u)
      (rayleighChannelMeasure M N) := by
  rw [rayleighChannelMeasure_def]
  exact iIndepFun_pi (X := fun _ (z : Fin N → ℂ) ↦ z) fun _ ↦ aemeasurable_id

/-- Squared Euclidean norm `‖h_u‖^2` of the channel vector between node `u` and the destination. -/
noncomputable def nodeNormSq {M N : ℕ} (u : Fin M ⊕ Fin 2) (ω : ChannelSpace M N) : ℝ :=
  ∑ a : Fin N, ‖ω u a‖ ^ 2

/-- Definitional expansion of `nodeNormSq`. -/
theorem nodeNormSq_def {M N : ℕ} (u : Fin M ⊕ Fin 2) (ω : ChannelSpace M N) :
    nodeNormSq u ω = ∑ a : Fin N, ‖ω u a‖ ^ 2 :=
  rfl

/-- `nodeNormSq` is everywhere nonnegative. -/
@[simp]
theorem nodeNormSq_nonneg {M N : ℕ} (u : Fin M ⊕ Fin 2) (ω : ChannelSpace M N) :
    0 ≤ nodeNormSq u ω :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- `nodeNormSq u` is measurable on `ChannelSpace M N`. -/
@[fun_prop]
theorem measurable_nodeNormSq {M N : ℕ} (u : Fin M ⊕ Fin 2) :
    Measurable (nodeNormSq u : ChannelSpace M N → ℝ) := by
  unfold nodeNormSq
  fun_prop

/-- For `0 < N`, the squared norm `nodeNormSq u` has law `gammaMeasure N 1`. -/
theorem hasLaw_nodeNormSq {M N : ℕ} (hN : 0 < N) (u : Fin M ⊕ Fin 2) :
    HasLaw (nodeNormSq u : ChannelSpace M N → ℝ) (gammaMeasure (N : ℝ) 1)
      (rayleighChannelMeasure M N) := by
  have hne : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  have hmap :
      (TauCeti.Probability.properComplexGaussianMeasure (0 : Fin N → ℂ)
        (1 : Matrix (Fin N) (Fin N) ℂ)).map (fun z : Fin N → ℂ ↦ ∑ a : Fin N, ‖z a‖ ^ 2) =
        gammaMeasure (N : ℝ) 1 := by
    simpa only [Fintype.card_fin] using map_sum_norm_sq_properComplexGaussianMeasure (Fin N)
  exact (HasLaw.mk
    (Measurable.aemeasurable
      (by fun_prop : Measurable fun z : Fin N → ℂ ↦ ∑ a : Fin N, ‖z a‖ ^ 2))
    hmap).comp (hasLaw_channelEval u)

/-- For `0 < N`, `nodeNormSq u` is almost surely strictly positive. -/
theorem ae_pos_nodeNormSq {M N : ℕ} (hN : 0 < N) (u : Fin M ⊕ Fin 2) :
    ∀ᵐ ω ∂rayleighChannelMeasure M N, 0 < nodeNormSq u ω :=
  ((hasLaw_nodeNormSq hN u).ae_iff (p := (0 < ·)) <| by fun_prop).2
    (TauCeti.Probability.ae_pos_gammaMeasure (N : ℝ) 1)

/-- Each scalar fading entry `ω u a` has standard complex Gaussian distribution `CN(0, 1)`. -/
theorem hasLaw_channelEntry {M N : ℕ} (u : Fin M ⊕ Fin 2) (a : Fin N) :
    HasLaw (fun ω : ChannelSpace M N ↦ ω u a)
      ProbabilityTheory.stdComplexGaussianMeasure (rayleighChannelMeasure M N) := by
  have hmap :
      (TauCeti.Probability.properComplexGaussianMeasure (0 : Fin N → ℂ)
        (1 : Matrix (Fin N) (Fin N) ℂ)).map (fun z : Fin N → ℂ ↦ z a) =
        stdComplexGaussianMeasure := by
    rw [properComplexGaussianMeasure_zero_one_eq_pi (Fin N)]
    exact (MeasureTheory.measurePreserving_eval
      (fun _ : Fin N ↦ stdComplexGaussianMeasure) a).map_eq
  exact (HasLaw.mk (measurable_pi_apply a).aemeasurable hmap).comp (hasLaw_channelEval u)

/-! ### 2. Protocol Time-Slot Schedule, Power Allocation, and Channel Matrix -/

/-- Transmitting node carrying codeword `k` during time slot `t` in the `M`-source
superposition-coded concurrent DF relaying schedule. -/
def slotNode (M L : ℕ) (t : Fin (M * L + 2)) (k : Fin (M * L)) : Fin M ⊕ Fin 2 :=
  if t.val = k.val then
    Sum.inl ⟨k.val % M,
      Nat.mod_lt _ (Nat.pos_of_ne_zero fun h ↦ Nat.not_lt_zero k.val (by simpa [h] using k.isLt))⟩
  else if t.val = k.val + 1 then
    Sum.inr ⟨k.val % 2, Nat.mod_lt _ two_pos⟩
  else
    Sum.inr ⟨(k.val + 1) % 2, Nat.mod_lt _ two_pos⟩

/-- Definitional expansion of `slotNode`. -/
theorem slotNode_def (M L : ℕ) (t : Fin (M * L + 2)) (k : Fin (M * L)) :
    slotNode M L t k =
      if t.val = k.val then
        Sum.inl ⟨k.val % M,
          Nat.mod_lt _
            (Nat.pos_of_ne_zero fun h ↦ Nat.not_lt_zero k.val (by simpa [h] using k.isLt))⟩
      else if t.val = k.val + 1 then
        Sum.inr ⟨k.val % 2, Nat.mod_lt _ two_pos⟩
      else
        Sum.inr ⟨(k.val + 1) % 2, Nat.mod_lt _ two_pos⟩ :=
  rfl

/-- In broadcasting slot `t = k`, codeword `k` is transmitted by source `k % M`. -/
@[simp]
theorem slotNode_eq_source {M L : ℕ} {t : Fin (M * L + 2)} {k : Fin (M * L)}
    (ht : t.val = k.val) :
    slotNode M L t k =
      Sum.inl ⟨k.val % M,
        Nat.mod_lt _
          (Nat.pos_of_ne_zero fun h ↦ Nat.not_lt_zero k.val (by simpa [h] using k.isLt))⟩ := by
  rw [slotNode_def, ite_eq_left ht]

/-- In the first relaying slot `t = k + 1`, codeword `k` is forwarded by relay `(t - 1) % 2`. -/
@[simp]
theorem slotNode_eq_relay_of_eq_add_one {M L : ℕ} {t : Fin (M * L + 2)} {k : Fin (M * L)}
    (ht : t.val = k.val + 1) :
    slotNode M L t k = Sum.inr ⟨(t.val - 1) % 2, Nat.mod_lt _ two_pos⟩ := by
  rw [slotNode_def, ite_eq_right (by omega), ite_eq_left ht, ht, Nat.add_sub_cancel]

/-- In the second relaying slot `t = k + 2`, codeword `k` is forwarded by relay `(t - 1) % 2`. -/
@[simp]
theorem slotNode_eq_relay_of_eq_add_two {M L : ℕ} {t : Fin (M * L + 2)} {k : Fin (M * L)}
    (ht : t.val = k.val + 2) :
    slotNode M L t k = Sum.inr ⟨(t.val - 1) % 2, Nat.mod_lt _ two_pos⟩ := by
  rw [slotNode_def, ite_eq_right (by omega), ite_eq_right (by omega), ht,
    show k.val + 2 - 1 = k.val + 1 from rfl]

/-- Uniform-slot-power amplitude scaling coefficient for codeword `k` in time slot `t` out of
`T + 2` slots for `T = M * L` total codewords. -/
noncomputable def slotCoeff (T t k : ℕ) : ℝ :=
  if t = 0 then
    if k = 0 then 1 else 0
  else if 1 ≤ t ∧ t ≤ T - 1 then
    if k = t then 1 / Real.sqrt 2
    else if t = 1 ∧ k = 0 then 1 / Real.sqrt 2
    else if 2 ≤ t ∧ (k + 1 = t ∨ k + 2 = t) then 1 / 2
    else 0
  else if t = T ∧ 1 ≤ T then
    if T = 1 ∧ k = 0 then 1
    else if 2 ≤ T ∧ (k + 1 = T ∨ k + 2 = T) then 1 / Real.sqrt 2
    else 0
  else if t = T + 1 ∧ 1 ≤ T then
    if k + 1 = T then 1 else 0
  else 0

/-- Definitional expansion of `slotCoeff`. -/
theorem slotCoeff_def (T t k : ℕ) :
    slotCoeff T t k =
      if t = 0 then
        if k = 0 then 1 else 0
      else if 1 ≤ t ∧ t ≤ T - 1 then
        if k = t then 1 / Real.sqrt 2
        else if t = 1 ∧ k = 0 then 1 / Real.sqrt 2
        else if 2 ≤ t ∧ (k + 1 = t ∨ k + 2 = t) then 1 / 2
        else 0
      else if t = T ∧ 1 ≤ T then
        if T = 1 ∧ k = 0 then 1
        else if 2 ≤ T ∧ (k + 1 = T ∨ k + 2 = T) then 1 / Real.sqrt 2
        else 0
      else if t = T + 1 ∧ 1 ≤ T then
        if k + 1 = T then 1 else 0
      else 0 :=
  rfl

private lemma inv_sqrt_two_le_one : (Real.sqrt 2)⁻¹ ≤ 1 := by
  have h1 : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by norm_num)
  exact inv_le_one_of_one_le₀ h1

private lemma half_le_inv_sqrt_two : (2⁻¹ : ℝ) ≤ (Real.sqrt 2)⁻¹ := by
  have hle : Real.sqrt 2 ≤ 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_le_sqrt (by norm_num)
  exact inv_anti₀ (Real.sqrt_pos.mpr two_pos) hle

/-- Every protocol power-allocation amplitude is nonnegative. -/
theorem slotCoeff_nonneg (T t k : ℕ) : 0 ≤ slotCoeff T t k := by
  rw [slotCoeff_def]
  split_ifs <;> positivity

/-- Every protocol power-allocation amplitude is at most `1`. -/
theorem slotCoeff_le_one (T t k : ℕ) : slotCoeff T t k ≤ 1 := by
  rw [slotCoeff_def]
  simp only [one_div]
  split_ifs <;> solve | norm_num | exact inv_sqrt_two_le_one

/-- Outside the three active slots `{k, k + 1, k + 2}`, codeword `k` has zero amplitude. -/
theorem slotCoeff_eq_zero_of_not_mem {T t k : ℕ}
    (ht : t ≠ k ∧ t ≠ k + 1 ∧ t ≠ k + 2) :
    slotCoeff T t k = 0 := by
  rcases ht with ⟨h0, h1, h2⟩
  rw [slotCoeff_def]
  split_ifs <;> first | rfl | exact False.elim (by omega)

/-- Inside its three active slots `{k, k + 1, k + 2}`, each codeword `k < T` receives amplitude at
least `1 / 2`. -/
theorem half_le_slotCoeff_of_mem {T t k : ℕ} (hT : 1 ≤ T) (hk : k < T)
    (ht : t = k ∨ t = k + 1 ∨ t = k + 2) :
    (1 / 2 : ℝ) ≤ slotCoeff T t k := by
  rw [slotCoeff_def]
  simp only [one_div]
  split_ifs <;> solve | norm_num | exact half_le_inv_sqrt_two | exact False.elim (by omega)

private lemma sum_range_eq_single_sq {T : ℕ} {f : ℕ → ℝ} {k₀ : ℕ} (hk₀ : k₀ < T)
    (hzero : ∀ k < T, k ≠ k₀ → f k = 0) :
    ∑ k ∈ Finset.range T, (f k) ^ 2 = (f k₀) ^ 2 := by
  rw [Finset.sum_eq_single k₀]
  · intro k hk hne
    rw [hzero k (Finset.mem_range.mp hk) hne, zero_pow two_ne_zero]
  · intro hk₀'
    exact False.elim (hk₀' (Finset.mem_range.mpr hk₀))

private lemma sum_range_eq_two_sq {T : ℕ} {f : ℕ → ℝ} {k₀ k₁ : ℕ}
    (hk₀ : k₀ < T) (hk₁ : k₁ < T) (hne : k₀ ≠ k₁)
    (hzero : ∀ k < T, k ≠ k₀ → k ≠ k₁ → f k = 0) :
    ∑ k ∈ Finset.range T, (f k) ^ 2 = (f k₀) ^ 2 + (f k₁) ^ 2 := by
  have hs : ({k₀, k₁} : Finset ℕ) ⊆ Finset.range T := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl <;> exact Finset.mem_range.mpr ‹_›
  rw [← Finset.sum_subset hs]
  · simp [Finset.sum_pair hne]
  · intro k hk hnot
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    rw [hzero k (Finset.mem_range.mp hk) hnot.1 hnot.2, zero_pow two_ne_zero]

private lemma sum_range_eq_three_sq {T : ℕ} {f : ℕ → ℝ} {k₀ k₁ k₂ : ℕ}
    (hk₀ : k₀ < T) (hk₁ : k₁ < T) (hk₂ : k₂ < T)
    (h01 : k₀ ≠ k₁) (h02 : k₀ ≠ k₂) (h12 : k₁ ≠ k₂)
    (hzero : ∀ k < T, k ≠ k₀ → k ≠ k₁ → k ≠ k₂ → f k = 0) :
    ∑ k ∈ Finset.range T, (f k) ^ 2 = (f k₀) ^ 2 + (f k₁) ^ 2 + (f k₂) ^ 2 := by
  have hs : ({k₀, k₁, k₂} : Finset ℕ) ⊆ Finset.range T := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl <;> exact Finset.mem_range.mpr ‹_›
  rw [← Finset.sum_subset hs]
  · have hk₀' : k₀ ∉ ({k₁, k₂} : Finset ℕ) := by simp [h01, h02]
    rw [Finset.sum_insert hk₀', Finset.sum_pair h12]
    ring
  · intro k hk hnot
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    rw [hzero k (Finset.mem_range.mp hk) hnot.1 hnot.2.1 hnot.2.2, zero_pow two_ne_zero]

/-- In every active protocol time slot `t < T + 2` (for `1 ≤ T`), total transmit power across all
active terminals equals `1`. -/
theorem sum_sq_slotCoeff_eq_one {T t : ℕ} (hT : 1 ≤ T) (ht : t < T + 2) :
    ∑ k ∈ Finset.range T, (slotCoeff T t k) ^ 2 = 1 := by
  by_cases ht0 : t = 0
  · subst ht0
    rw [sum_range_eq_single_sq (k₀ := 0) hT (fun k _ hk ↦ by simp [slotCoeff, hk])]
    simp [slotCoeff]
  · by_cases ht1 : t = 1
    · subst ht1
      by_cases hT1 : T = 1
      · subst hT1
        rw [sum_range_eq_single_sq (k₀ := 0) one_pos (fun k hk _ ↦ by omega)]
        simp [slotCoeff]
      · have hT2 : 2 ≤ T := by omega
        rw [sum_range_eq_two_sq (k₀ := 0) (k₁ := 1) (by omega) (by omega) (by omega)
          (fun k _ hk0 hk1 ↦ by simp [slotCoeff, show 1 ≤ T - 1 by omega, hk0, hk1])]
        have h0 : slotCoeff T 1 0 = 1 / Real.sqrt 2 := by
          simp [slotCoeff, show 1 ≤ T - 1 by omega]
        have h1 : slotCoeff T 1 1 = 1 / Real.sqrt 2 := by
          simp [slotCoeff, show 1 ≤ T - 1 by omega]
        rw [h0, h1, div_pow, one_pow, Real.sq_sqrt (by norm_num)]
        norm_num
    · by_cases htmid : t ≤ T - 1
      · have h2t : 2 ≤ t := by omega
        rw [sum_range_eq_three_sq (k₀ := t - 2) (k₁ := t - 1) (k₂ := t)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (fun k _ h0 h1 h2 ↦ slotCoeff_eq_zero_of_not_mem ⟨by omega, by omega, by omega⟩)]
        have ha : slotCoeff T t (t - 2) = 1 / 2 := by
          simp [slotCoeff, ht0, show 1 ≤ t by omega, htmid, h2t, ht1,
            show t - 2 ≠ t by omega, show t - 2 + 2 = t by omega]
        have hb : slotCoeff T t (t - 1) = 1 / 2 := by
          simp [slotCoeff, ht0, show 1 ≤ t by omega, htmid, h2t, ht1,
            show t - 1 ≠ t by omega, show t - 1 + 1 = t by omega]
        have hc : slotCoeff T t t = 1 / Real.sqrt 2 := by
          simp [slotCoeff, ht0, show 1 ≤ t by omega, htmid]
        rw [ha, hb, hc]
        simp only [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
      · by_cases htT : t = T
        · have hT2 : 2 ≤ T := by omega
          rw [htT, sum_range_eq_two_sq (k₀ := T - 2) (k₁ := T - 1) (by omega) (by omega) (by omega)
            (fun k _ h0 h1 ↦ slotCoeff_eq_zero_of_not_mem ⟨by omega, by omega, by omega⟩)]
          have ha : slotCoeff T T (T - 2) = 1 / Real.sqrt 2 := by
            simp [slotCoeff, show T ≠ 0 by omega, show ¬ (T ≤ T - 1) by omega, hT, hT2,
              show T ≠ 1 by omega, show T - 2 + 2 = T by omega]
          have hb : slotCoeff T T (T - 1) = 1 / Real.sqrt 2 := by
            simp [slotCoeff, show T ≠ 0 by omega, show ¬ (T ≤ T - 1) by omega, hT, hT2,
              show T ≠ 1 by omega, show T - 1 + 1 = T by omega]
          rw [ha, hb, one_div, inv_pow, Real.sq_sqrt (by norm_num)]
          norm_num
        · have htT1 : t = T + 1 := by omega
          rw [htT1, sum_range_eq_single_sq (k₀ := T - 1) (by omega)
            (fun k _ hk ↦ slotCoeff_eq_zero_of_not_mem ⟨by omega, by omega, by omega⟩)]
          have ha : slotCoeff T (T + 1) (T - 1) = 1 := by
            simp [slotCoeff, hT, show ¬ (T + 1 ≤ T - 1) by omega, show T - 1 + 1 = T by omega]
          rw [ha, one_pow]

/-- Explicit slot-0 power coefficients for `M = 2` sources. -/
theorem slotCoeff_two_mul_zero (L k : ℕ) :
    slotCoeff (2 * L) 0 k = if k = 0 then 1 else 0 := by
  simp [slotCoeff]

/-- Explicit slot-1 power coefficients for `M = 2` sources and `1 ≤ L`. -/
theorem slotCoeff_two_mul_one {L : ℕ} (hL : 1 ≤ L) (k : ℕ) :
    slotCoeff (2 * L) 1 k = if k = 0 ∨ k = 1 then 1 / Real.sqrt 2 else 0 := by
  have h1 : 1 ≤ 2 * L - 1 := by omega
  rcases eq_or_ne k 0 with rfl | hk0
  · simp [slotCoeff, h1]
  · rcases eq_or_ne k 1 with rfl | hk1
    · simp [slotCoeff, h1]
    · simp [slotCoeff, h1, hk0, hk1]

/-- Explicit interior-slot (`2 ≤ t ≤ 2 * L - 1`) power coefficients for `M = 2` sources. -/
theorem slotCoeff_two_mul_mid {L t : ℕ} (ht1 : 2 ≤ t) (ht2 : t ≤ 2 * L - 1) (k : ℕ) :
    slotCoeff (2 * L) t k =
      if k = t then 1 / Real.sqrt 2
      else if k + 1 = t ∨ k + 2 = t then 1 / 2
      else 0 := by
  have ht0 : t ≠ 0 := by omega
  have ht1' : t ≠ 1 := by omega
  have h1t : 1 ≤ t := by omega
  simp [slotCoeff, ht0, h1t, ht2, ht1', ht1]

/-- Explicit penultimate-slot (`t = 2 * L`) power coefficients for `M = 2` sources and `1 ≤ L`. -/
theorem slotCoeff_two_mul_penult {L : ℕ} (hL : 1 ≤ L) (k : ℕ) :
    slotCoeff (2 * L) (2 * L) k =
      if k + 1 = 2 * L ∨ k + 2 = 2 * L then 1 / Real.sqrt 2 else 0 := by
  have h2L : 2 ≤ 2 * L := by omega
  have ht0 : 2 * L ≠ 0 := by omega
  have hn : ¬ (2 * L ≤ 2 * L - 1) := by omega
  have h1 : 1 ≤ 2 * L := by omega
  have hn1 : 2 * L ≠ 1 := by omega
  simp [slotCoeff, ht0, hn, h1, hn1, h2L]

/-- Explicit final-slot (`t = 2 * L + 1`) power coefficients for `M = 2` sources and `1 ≤ L`. -/
theorem slotCoeff_two_mul_last {L : ℕ} (hL : 1 ≤ L) (k : ℕ) :
    slotCoeff (2 * L) (2 * L + 1) k = if k + 1 = 2 * L then 1 else 0 := by
  have hn : ¬ (2 * L + 1 ≤ 2 * L - 1) := by omega
  have h1 : 1 ≤ 2 * L := by omega
  simp [slotCoeff, hn, h1]

/-- Equivalent `(M * L + 2) * N × (M * L)` complex channel matrix of the `M`-source
superposition-coded concurrent DF protocol at fading realization `ω`. -/
noncomputable def channelMatrix (M L N : ℕ) (ω : ChannelSpace M N) :
    Matrix (Fin ((M * L + 2) * N)) (Fin (M * L)) ℂ :=
  Matrix.of fun i k ↦
    let p := finProdFinEquiv.symm i
    (slotCoeff (M * L) p.1.val k.val : ℂ) * ω (slotNode M L p.1 k) p.2

/-- Definitional expansion of `channelMatrix`. -/
theorem channelMatrix_def (M L N : ℕ) (ω : ChannelSpace M N) :
    channelMatrix M L N ω =
      Matrix.of fun i k ↦
        let p := finProdFinEquiv.symm i
        (slotCoeff (M * L) p.1.val k.val : ℂ) * ω (slotNode M L p.1 k) p.2 :=
  rfl

/-- Entrywise formula for `channelMatrix`. -/
@[simp]
theorem channelMatrix_apply (M L N : ℕ) (ω : ChannelSpace M N)
    (i : Fin ((M * L + 2) * N)) (k : Fin (M * L)) :
    channelMatrix M L N ω i k =
      (slotCoeff (M * L) (finProdFinEquiv.symm i).1.val k.val : ℂ) *
        ω (slotNode M L (finProdFinEquiv.symm i).1 k) (finProdFinEquiv.symm i).2 :=
  rfl

/-- Explicit block-entry formula for `channelMatrix` at time slot `t` and receive antenna `a`. -/
theorem channelMatrix_finProdFinEquiv (M L N : ℕ) (ω : ChannelSpace M N)
    (t : Fin (M * L + 2)) (a : Fin N) (k : Fin (M * L)) :
    channelMatrix M L N ω (finProdFinEquiv (t, a)) k =
      (slotCoeff (M * L) t.val k.val : ℂ) * ω (slotNode M L t k) a := by
  simp

/-- `channelMatrix M L N` is Borel measurable on `ChannelSpace M N`. -/
@[fun_prop]
theorem measurable_channelMatrix (M L N : ℕ) :
    Measurable (channelMatrix M L N) := by
  refine Measurable.of_eval_matrix _ fun i k ↦ ?_
  simp only [channelMatrix_apply]
  exact measurable_const.mul ((measurable_pi_apply _).comp (measurable_channelEval _))

/-- Outside the active time slots `{k, k + 1, k + 2}`, the `(i, k)` entry of `channelMatrix`
vanishes. -/
theorem channelMatrix_apply_eq_zero_of_not_mem {M L N : ℕ} (ω : ChannelSpace M N)
    {i : Fin ((M * L + 2) * N)} {k : Fin (M * L)}
    (ht : (finProdFinEquiv.symm i).1.val ≠ k.val ∧
      (finProdFinEquiv.symm i).1.val ≠ k.val + 1 ∧
      (finProdFinEquiv.symm i).1.val ≠ k.val + 2) :
    channelMatrix M L N ω i k = 0 := by
  rw [channelMatrix_apply, slotCoeff_eq_zero_of_not_mem ht, Complex.ofReal_zero, zero_mul]

/-! ### 3. MAC Submatrices, Gram Sums, Weinstein–Aronszajn, and Outage Events -/

/-- Column submatrix of `channelMatrix` indexed by a subset `S` of active codewords. -/
noncomputable def channelSubmatrix (M L N : ℕ) (S : Finset (Fin (M * L)))
    (ω : ChannelSpace M N) : Matrix (Fin ((M * L + 2) * N)) S ℂ :=
  (channelMatrix M L N ω).submatrix id Subtype.val

/-- Definitional expansion of `channelSubmatrix`. -/
theorem channelSubmatrix_def (M L N : ℕ) (S : Finset (Fin (M * L)))
    (ω : ChannelSpace M N) :
    channelSubmatrix M L N S ω = (channelMatrix M L N ω).submatrix id Subtype.val :=
  rfl

/-- Entrywise formula for `channelSubmatrix`. -/
@[simp]
theorem channelSubmatrix_apply (M L N : ℕ) (S : Finset (Fin (M * L)))
    (ω : ChannelSpace M N) (i : Fin ((M * L + 2) * N)) (k : S) :
    channelSubmatrix M L N S ω i k = channelMatrix M L N ω i k.val :=
  rfl

/-- `channelSubmatrix M L N S` is Borel measurable on `ChannelSpace M N`. -/
@[fun_prop]
theorem measurable_channelSubmatrix (M L N : ℕ) (S : Finset (Fin (M * L))) :
    Measurable (channelSubmatrix M L N S) := by
  refine Measurable.of_eval_matrix _ fun i k ↦ ?_
  exact (measurable_channelMatrix M L N).eval_matrix

/-- Sum of rank-one outer products `∑ k ∈ S, h_k * h_kᴴ` for a subset `S` of codewords. -/
noncomputable def subsetGramSum (M L N : ℕ) (S : Finset (Fin (M * L)))
    (ω : ChannelSpace M N) :
    Matrix (Fin ((M * L + 2) * N)) (Fin ((M * L + 2) * N)) ℂ :=
  ∑ k ∈ S, Matrix.vecMulVec (fun i ↦ channelMatrix M L N ω i k)
    (fun i ↦ star (channelMatrix M L N ω i k))

/-- Definitional expansion of `subsetGramSum`. -/
theorem subsetGramSum_def (M L N : ℕ) (S : Finset (Fin (M * L)))
    (ω : ChannelSpace M N) :
    subsetGramSum M L N S ω =
      ∑ k ∈ S, Matrix.vecMulVec (fun i ↦ channelMatrix M L N ω i k)
        (fun i ↦ star (channelMatrix M L N ω i k)) :=
  rfl

/-- The rank-one Gram sum over `S` equals `H_S * H_Sᴴ`. -/
theorem subsetGramSum_eq_mul_conjTranspose (M L N : ℕ) (S : Finset (Fin (M * L)))
    (ω : ChannelSpace M N) :
    subsetGramSum M L N S ω =
      channelSubmatrix M L N S ω * (channelSubmatrix M L N S ω)ᴴ := by
  ext i₁ i₂
  simp only [subsetGramSum, Matrix.sum_apply, Matrix.vecMulVec_apply, Matrix.mul_apply,
    channelSubmatrix_apply, Matrix.conjTranspose_apply]
  exact (Finset.sum_coe_sort S
    (fun k ↦ channelMatrix M L N ω i₁ k * star (channelMatrix M L N ω i₂ k))).symm

/-- `subsetGramSum M L N S` is Borel measurable on `ChannelSpace M N`. -/
@[fun_prop]
theorem measurable_subsetGramSum (M L N : ℕ) (S : Finset (Fin (M * L))) :
    Measurable (subsetGramSum M L N S) := by
  have heq_mat : subsetGramSum M L N S =
      fun ω ↦ channelSubmatrix M L N S ω * (channelSubmatrix M L N S ω)ᴴ :=
    funext (subsetGramSum_eq_mul_conjTranspose M L N S)
  rw [heq_mat]
  refine Measurable.of_eval_matrix _ fun i₁ i₂ ↦ ?_
  have heq :
      (fun ω : ChannelSpace M N ↦
          (channelSubmatrix M L N S ω * (channelSubmatrix M L N S ω)ᴴ) i₁ i₂) =
        fun ω ↦ ∑ k : S, channelSubmatrix M L N S ω i₁ k *
          star (channelSubmatrix M L N S ω i₂ k) := by
    funext ω
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [heq]
  refine Finset.measurable_sum Finset.univ fun k _ ↦ ?_
  exact ((measurable_channelSubmatrix M L N S).eval_matrix).mul
    (continuous_star.measurable.comp ((measurable_channelSubmatrix M L N S).eval_matrix))

/-- Weinstein–Aronszajn identity relating the output-space and codeword-space Gram determinants
for any codeword subset `S`. -/
theorem det_one_add_smul_subsetGramSum_eq (M L N : ℕ) (S : Finset (Fin (M * L))) (ρ : ℝ)
    (ω : ChannelSpace M N) :
    (1 + (ρ : ℂ) • subsetGramSum M L N S ω).det =
      (1 + (ρ : ℂ) •
        ((channelSubmatrix M L N S ω)ᴴ * channelSubmatrix M L N S ω)).det := by
  rw [subsetGramSum_eq_mul_conjTranspose, ← Matrix.smul_mul, Matrix.det_one_add_mul_comm,
    Matrix.mul_smul]

/-- Outage event for codeword subset `S` at SNR `ρ` and per-source rate `R` (with effective
per-codeword rate `((M * L + 2) / L) * R`). -/
def subsetOutageEvent (M L N : ℕ) (S : Finset (Fin (M * L))) (ρ R : ℝ) :
    Set (ChannelSpace M N) :=
  {ω | Real.log ((1 + (ρ : ℂ) • subsetGramSum M L N S ω).det).re <
    (S.card : ℝ) * (((M * L + 2 : ℝ) / L) * R)}

/-- Definitional expansion of `subsetOutageEvent`. -/
theorem subsetOutageEvent_def (M L N : ℕ) (S : Finset (Fin (M * L))) (ρ R : ℝ) :
    subsetOutageEvent M L N S ρ R =
      {ω | Real.log ((1 + (ρ : ℂ) • subsetGramSum M L N S ω).det).re <
        (S.card : ℝ) * (((M * L + 2 : ℝ) / L) * R)} :=
  rfl

/-- Every subset outage event `subsetOutageEvent M L N S ρ R` is measurable. -/
theorem measurableSet_subsetOutageEvent (M L N : ℕ) (S : Finset (Fin (M * L))) (ρ R : ℝ) :
    MeasurableSet (subsetOutageEvent M L N S ρ R) := by
  have hdet : Measurable fun ω : ChannelSpace M N ↦
      (1 + (ρ : ℂ) • subsetGramSum M L N S ω).det :=
    (Continuous.matrix_det (A := fun X : Matrix _ _ ℂ ↦ 1 + (ρ : ℂ) • X)
      (by fun_prop)).measurable.comp (measurable_subsetGramSum M L N S)
  have hlog : Measurable fun ω : ChannelSpace M N ↦
      Real.log ((1 + (ρ : ℂ) • subsetGramSum M L N S ω).det).re :=
    Real.measurable_log.comp (Complex.continuous_re.measurable.comp hdet)
  exact measurableSet_Iio.preimage hlog

/-- Overall MAC outage event: union of `subsetOutageEvent M L N S ρ R` over all nonempty subsets
`S` of the `M * L` codewords. -/
def macOutageEvent (M L N : ℕ) (ρ R : ℝ) : Set (ChannelSpace M N) :=
  ⋃ (S : Finset (Fin (M * L))) (_ : S.Nonempty), subsetOutageEvent M L N S ρ R

/-- Definitional expansion of `macOutageEvent`. -/
theorem macOutageEvent_def (M L N : ℕ) (ρ R : ℝ) :
    macOutageEvent M L N ρ R =
      ⋃ (S : Finset (Fin (M * L))) (_ : S.Nonempty), subsetOutageEvent M L N S ρ R :=
  rfl

/-- The MAC outage event `macOutageEvent M L N ρ R` is measurable. -/
theorem measurableSet_macOutageEvent (M L N : ℕ) (ρ R : ℝ) :
    MeasurableSet (macOutageEvent M L N ρ R) :=
  MeasurableSet.iUnion fun S ↦ MeasurableSet.iUnion fun _ ↦
    measurableSet_subsetOutageEvent M L N S ρ R

/-- Probability of the MAC outage event under `rayleighChannelMeasure M N`. -/
noncomputable def macOutageProb (M L N : ℕ) (ρ R : ℝ) : ℝ :=
  (rayleighChannelMeasure M N).real (macOutageEvent M L N ρ R)

/-- Definitional expansion of `macOutageProb`. -/
theorem macOutageProb_def (M L N : ℕ) (ρ R : ℝ) :
    macOutageProb M L N ρ R = (rayleighChannelMeasure M N).real (macOutageEvent M L N ρ R) :=
  rfl

/-- `macOutageProb M L N ρ R` is nonnegative. -/
theorem macOutageProb_nonneg (M L N : ℕ) (ρ R : ℝ) : 0 ≤ macOutageProb M L N ρ R :=
  measureReal_nonneg

/-- `macOutageProb M L N ρ R` is at most `1`. -/
theorem macOutageProb_le_one (M L N : ℕ) (ρ R : ℝ) : macOutageProb M L N ρ R ≤ 1 :=
  measureReal_le_one

/-- Union bound for `macOutageProb` over all nonempty codeword subsets `S`. -/
theorem macOutageProb_le_sum_subsetOutageProb (M L N : ℕ) (ρ R : ℝ) :
    macOutageProb M L N ρ R ≤
      ∑ S ∈ Finset.univ.filter Finset.Nonempty,
        (rayleighChannelMeasure M N).real (subsetOutageEvent M L N S ρ R) := by
  rw [macOutageProb_def, macOutageEvent_def]
  have hunion :
      (⋃ (S : Finset (Fin (M * L))) (_ : S.Nonempty), subsetOutageEvent M L N S ρ R) =
        ⋃ S ∈ Finset.univ.filter (fun S : Finset (Fin (M * L)) ↦ S.Nonempty),
          subsetOutageEvent M L N S ρ R := by
    ext ω
    simp
  rw [hunion]
  exact measureReal_biUnion_finset_le _ _

/-- Any nonempty codeword subset outage probability lower-bounds `macOutageProb`. -/
theorem subsetOutageProb_le_macOutageProb {M L N : ℕ} {S : Finset (Fin (M * L))}
    (hS : S.Nonempty) (ρ R : ℝ) :
    (rayleighChannelMeasure M N).real (subsetOutageEvent M L N S ρ R) ≤
      macOutageProb M L N ρ R := by
  rw [macOutageProb_def]
  refine measureReal_mono ?_
  intro ω hω
  exact mem_iUnion₂.mpr ⟨S, hS, hω⟩

/-- For `0 < M * L`, the singleton outage probability for codeword `0` lower-bounds
`macOutageProb`. -/
theorem singleton_outageProb_le_macOutageProb {M L N : ℕ} (hML : 0 < M * L) (ρ R : ℝ) :
    (rayleighChannelMeasure M N).real (subsetOutageEvent M L N {⟨0, hML⟩} ρ R) ≤
      macOutageProb M L N ρ R :=
  subsetOutageProb_le_macOutageProb (Finset.singleton_nonempty _) ρ R

/-! ### 4. Active Non-Vacuity Witness (`M = 2, L = 2, N = 2`) -/

/-- Concrete non-degenerate channel realization in `ChannelSpace 2 2` with distinct nonzero
fading vectors for both sources and both relays. -/
def witnessChannel : ChannelSpace 2 2 :=
  Sum.elim (![![(6 : ℂ), 1], ![6, 2]]) (![![(1 : ℂ), 1], ![2, 3]])

private lemma witness_rayleigh_pi_box (p : Fin 2 ⊕ Fin 2 → Fin 2 → Set ℂ) :
    rayleighChannelMeasure 2 2 (Set.pi Set.univ fun u ↦ Set.pi Set.univ fun a ↦ p u a) =
      ∏ u : Fin 2 ⊕ Fin 2, ∏ a : Fin 2, stdComplexGaussianMeasure (p u a) := by
  rw [rayleighChannelMeasure_def, Measure.pi_pi]
  refine Finset.prod_congr rfl fun u _ ↦ ?_
  rw [properComplexGaussianMeasure_zero_one_eq_pi (Fin 2), Measure.pi_pi]

private lemma witness_det_ge_of_norm_ge {S : Finset (Fin 4)}
    {ω : ChannelSpace 2 2} (hω : ∀ i : Fin 2, (6 : ℝ) ≤ ‖ω (Sum.inl i) 0‖) :
    (9 : ℝ) ^ S.card ≤ ((1 + ((1 : ℝ) : ℂ) • subsetGramSum 2 2 2 S ω).det).re := by
  rw [det_one_add_smul_subsetGramSum_eq, Complex.ofReal_one, one_smul]
  let rowIdx : S → Fin ((2 * 2 + 2) * 2) := fun r ↦
    finProdFinEquiv (⟨r.val.val, by omega⟩, (0 : Fin 2))
  have hrow_inj : Function.Injective rowIdx := fun r₁ r₂ h ↦ by
    have h1 := congrArg (fun p ↦ p.1.val) (finProdFinEquiv.injective h)
    exact Subtype.ext (Fin.ext h1)
  let s0 : Finset (Fin ((2 * 2 + 2) * 2)) := Finset.univ.image rowIdx
  let A : Matrix (Fin ((2 * 2 + 2) * 2)) S ℂ := channelSubmatrix 2 2 2 S ω
  let B : Matrix S S ℂ := Matrix.of fun r k ↦ A (rowIdx r) k
  let C : Matrix {i : Fin ((2 * 2 + 2) * 2) // i ∉ s0} S ℂ := A.submatrix Subtype.val id
  have hsplit : Aᴴ * A = Bᴴ * B + Cᴴ * C := by
    ext k₁ k₂
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.add_apply, A, B, C,
      Matrix.of_apply, Matrix.submatrix_apply, id_eq]
    have hpart := Finset.sum_filter_add_sum_filter_not
      (Finset.univ : Finset (Fin ((2 * 2 + 2) * 2))) (fun i ↦ i ∈ s0)
      (fun i ↦ star (channelSubmatrix 2 2 2 S ω i k₁) * channelSubmatrix 2 2 2 S ω i k₂)
    rw [← hpart]
    congr 1
    · rw [Finset.filter_mem_eq_inter, Finset.univ_inter,
        Finset.sum_image (fun r₁ _ r₂ _ h ↦ hrow_inj h)]
    · exact Finset.sum_subtype (Finset.univ.filter (· ∉ s0)) (p := (· ∉ s0))
        (fun _ ↦ by simp)
        (fun i ↦ star (channelSubmatrix 2 2 2 S ω i k₁) * channelSubmatrix 2 2 2 S ω i k₂)
  have hloew : (Bᴴ * B).det ≤ (1 + Aᴴ * A).det := by
    have h1 : 1 + Aᴴ * A = Bᴴ * B + (1 + Cᴴ * C) := by rw [hsplit]; abel
    rw [h1]
    exact (Matrix.posSemidef_conjTranspose_mul_self B).det_le_det_add
      (Matrix.PosSemidef.one.add (Matrix.posSemidef_conjTranspose_mul_self C))
  have hre_le : ((Bᴴ * B).det).re ≤ ((1 + Aᴴ * A).det).re := hloew.1
  have htri : B.IsLowerTriangular := by
    intro r k hrk
    have hrk_val : r.val.val < k.val.val := hrk
    simp only [B, Matrix.of_apply, A, channelSubmatrix_apply, rowIdx]
    exact channelMatrix_apply_eq_zero_of_not_mem ω (by
      simp only [Equiv.symm_apply_apply]
      omega)
  have hBdet : B.det = ∏ r : S, B r r := Matrix.det_of_isLowerTriangular B htri
  have hGramDet : ((Bᴴ * B).det).re = ∏ r : S, ‖B r r‖ ^ 2 := by
    rw [Matrix.det_mul, Matrix.det_conjTranspose, Complex.star_def, Complex.conj_mul',
      ← Complex.ofReal_pow, Complex.ofReal_re, hBdet, norm_prod, Finset.prod_pow]
  have hdiag : ∀ r : S, (9 : ℝ) ≤ ‖B r r‖ ^ 2 := by
    intro r
    have hBrr : B r r = (slotCoeff 4 r.val.val r.val.val : ℂ) *
        ω (Sum.inl ⟨r.val.val % 2, Nat.mod_lt _ two_pos⟩) 0 := by
      simp only [B, Matrix.of_apply, A, channelSubmatrix_apply, rowIdx,
        channelMatrix_finProdFinEquiv]
      rw [slotNode_eq_source rfl]
    have hc : (1 / 2 : ℝ) ≤ slotCoeff 4 r.val.val r.val.val :=
      half_le_slotCoeff_of_mem (by norm_num) r.val.isLt (Or.inl rfl)
    have hnorm : (3 : ℝ) ≤ ‖B r r‖ := by
      rw [hBrr, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (slotCoeff_nonneg _ _ _)]
      nlinarith [hω ⟨r.val.val % 2, Nat.mod_lt _ two_pos⟩]
    nlinarith
  have hprod : (9 : ℝ) ^ S.card ≤ ∏ r : S, ‖B r r‖ ^ 2 := by
    calc (9 : ℝ) ^ S.card = ∏ _r : S, (9 : ℝ) := by simp
      _ ≤ ∏ r : S, ‖B r r‖ ^ 2 := by
        gcongr with r
        exact hdiag r
  exact hprod.trans (hGramDet ▸ hre_le)

private lemma witness_channelMatrix_entries :
    channelMatrix 2 2 2 witnessChannel (finProdFinEquiv (0, 0)) 0 =
      witnessChannel (Sum.inl 0) 0 ∧
    channelMatrix 2 2 2 witnessChannel (finProdFinEquiv (1, 0)) 0 =
      (1 / Real.sqrt 2 : ℂ) * witnessChannel (Sum.inr 0) 0 ∧
    channelMatrix 2 2 2 witnessChannel (finProdFinEquiv (2, 0)) 0 =
      (1 / 2 : ℂ) * witnessChannel (Sum.inr 1) 0 ∧
    channelMatrix 2 2 2 witnessChannel (finProdFinEquiv (3, 1)) 2 =
      (1 / 2 : ℂ) * witnessChannel (Sum.inr 0) 1 ∧
    channelMatrix 2 2 2 witnessChannel (finProdFinEquiv (4, 0)) 3 =
      (1 / Real.sqrt 2 : ℂ) * witnessChannel (Sum.inr 1) 0 ∧
    channelMatrix 2 2 2 witnessChannel (finProdFinEquiv (5, 0)) 3 =
      witnessChannel (Sum.inr 0) 0 ∧
    channelMatrix 2 2 2 witnessChannel (finProdFinEquiv (0, 0)) 1 = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [channelMatrix_finProdFinEquiv, slotNode_eq_source rfl]
    change (slotCoeff (2 * 2) 0 0 : ℂ) * witnessChannel (Sum.inl 0) 0 = _
    rw [slotCoeff_two_mul_zero]
    simp
  · rw [channelMatrix_finProdFinEquiv, slotNode_eq_relay_of_eq_add_one rfl]
    change (slotCoeff (2 * 2) 1 0 : ℂ) * witnessChannel (Sum.inr 0) 0 = _
    rw [slotCoeff_two_mul_one (L := 2) (by norm_num)]
    simp
  · rw [channelMatrix_finProdFinEquiv, slotNode_eq_relay_of_eq_add_two rfl]
    change (slotCoeff (2 * 2) 2 0 : ℂ) * witnessChannel (Sum.inr 1) 0 = _
    rw [slotCoeff_two_mul_mid (L := 2) (by norm_num) (by norm_num)]
    simp
  · rw [channelMatrix_finProdFinEquiv, slotNode_eq_relay_of_eq_add_one rfl]
    change (slotCoeff (2 * 2) 3 2 : ℂ) * witnessChannel (Sum.inr 0) 1 = _
    rw [slotCoeff_two_mul_mid (L := 2) (by norm_num) (by norm_num)]
    simp
  · rw [channelMatrix_finProdFinEquiv, slotNode_eq_relay_of_eq_add_one rfl]
    change (slotCoeff (2 * 2) 4 3 : ℂ) * witnessChannel (Sum.inr 1) 0 = _
    rw [slotCoeff_two_mul_penult (L := 2) (by norm_num)]
    simp
  · rw [channelMatrix_finProdFinEquiv, slotNode_eq_relay_of_eq_add_two rfl]
    change (slotCoeff (2 * 2) 5 3 : ℂ) * witnessChannel (Sum.inr 0) 0 = _
    rw [slotCoeff_two_mul_last (L := 2) (by norm_num)]
    simp
  · rw [channelMatrix_finProdFinEquiv]
    change (slotCoeff (2 * 2) 0 1 : ℂ) * _ = 0
    rw [slotCoeff_two_mul_zero]
    simp

private lemma witness_not_macOutageEvent_of_norm_ge {ω : ChannelSpace 2 2}
    (hω : ∀ i : Fin 2, (6 : ℝ) ≤ ‖ω (Sum.inl i) 0‖) :
    ω ∉ macOutageEvent 2 2 2 1 (1 / 4) := by
  have hlog9 : (1 : ℝ) < Real.log 9 := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) (Real.exp_one_lt_d9.trans (by norm_num))
  rw [macOutageEvent_def]
  simp only [mem_iUnion, subsetOutageEvent_def, mem_ofPred_eq, not_exists, not_lt]
  intro S _
  have hdet := witness_det_ge_of_norm_ge (S := S) hω
  have hpos : (0 : ℝ) < (9 : ℝ) ^ S.card := by positivity
  calc (S.card : ℝ) * (((2 * 2 + 2 : ℝ) / 2) * (1 / 4))
      = (S.card : ℝ) * (3 / 4) := by norm_num
    _ ≤ (S.card : ℝ) * Real.log 9 := by
      gcongr
      linarith
    _ = Real.log ((9 : ℝ) ^ S.card) := by rw [Real.log_pow]
    _ ≤ Real.log ((1 + ((1 : ℝ) : ℂ) • subsetGramSum 2 2 2 S ω).det).re :=
      Real.log_le_log hpos hdet

private lemma witness_not_macOutageEvent :
    witnessChannel ∉ macOutageEvent 2 2 2 1 (1 / 4) := by
  refine witness_not_macOutageEvent_of_norm_ge fun i ↦ ?_
  fin_cases i <;> simp [witnessChannel]

private lemma witness_zero_mem_subsetOutageEvent :
    (0 : ChannelSpace 2 2) ∈ subsetOutageEvent 2 2 2 {0} 1 (1 / 4) := by
  rw [subsetOutageEvent_def]
  have hsub0 : subsetGramSum 2 2 2 {0} (0 : ChannelSpace 2 2) = 0 := by
    ext i₁ i₂
    simp [subsetGramSum, Matrix.vecMulVec_apply]
  simp [hsub0]
  norm_num

private lemma witness_macOutageProb_pos :
    0 < macOutageProb 2 2 2 1 (1 / 4) := by
  let U : Set (ChannelSpace 2 2) :=
    Set.pi Set.univ fun _ ↦ Set.pi Set.univ fun _ ↦ {z : ℂ | ‖z‖ ^ 2 < (1 / 100 : ℝ)}
  have hU_sub : U ⊆ subsetOutageEvent 2 2 2 {0} 1 (1 / 4) := by
    intro ω hω
    rw [subsetOutageEvent_def, mem_ofPred_eq, det_one_add_smul_subsetGramSum_eq,
      Complex.ofReal_one, one_smul]
    let _ : Unique ({0} : Finset (Fin 4)) :=
      ⟨⟨⟨0, by simp⟩⟩, fun x ↦ Subtype.ext (Finset.mem_singleton.mp x.2)⟩
    have hdet_eq :
        (1 + (channelSubmatrix 2 2 2 {0} ω)ᴴ * channelSubmatrix 2 2 2 {0} ω).det.re =
          1 + ∑ i : Fin 12, ‖channelMatrix 2 2 2 ω i 0‖ ^ 2 := by
      rw [Matrix.det_unique, Matrix.add_apply, Matrix.one_apply_eq, Matrix.mul_apply]
      simp only [Complex.add_re, Complex.one_re, Complex.re_sum, Matrix.conjTranspose_apply,
        channelSubmatrix_apply]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hdef : (default : ({0} : Finset (Fin 4))).val = 0 := rfl
      rw [hdef]
      change (star (channelMatrix 2 2 2 ω i 0) * channelMatrix 2 2 2 ω i 0).re = _
      rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    have hbound : ∑ i : Fin 12, ‖channelMatrix 2 2 2 ω i 0‖ ^ 2 ≤ 12 / 100 := by
      calc ∑ i : Fin 12, ‖channelMatrix 2 2 2 ω i 0‖ ^ 2
          ≤ ∑ _i : Fin 12, (1 / 100 : ℝ) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [channelMatrix_apply, norm_mul, mul_pow, Complex.norm_real,
              Real.norm_of_nonneg (slotCoeff_nonneg _ _ _)]
            calc _ ≤ 1 * (1 / 100 : ℝ) := mul_le_mul
                  (pow_le_one₀ (slotCoeff_nonneg _ _ _) (slotCoeff_le_one _ _ _))
                  (hω _ (mem_univ _) _ (mem_univ _)).le (by positivity) (by norm_num)
              _ = 1 / 100 := one_mul _
        _ = 12 / 100 := by norm_num
    have hpos : (0 : ℝ) < 1 + ∑ i : Fin 12, ‖channelMatrix 2 2 2 ω i 0‖ ^ 2 := by positivity
    rw [hdet_eq]
    calc Real.log (1 + ∑ i : Fin 12, ‖channelMatrix 2 2 2 ω i 0‖ ^ 2)
        ≤ (1 + ∑ i : Fin 12, ‖channelMatrix 2 2 2 ω i 0‖ ^ 2) - 1 :=
          Real.log_le_sub_one_of_pos hpos
      _ ≤ 12 / 100 := by linarith
      _ < ({0} : Finset (Fin 4)).card * (((2 * 2 + 2 : ℝ) / 2) * (1 / 4)) := by norm_num
  have hcell : (0 : ℝ≥0∞) < stdComplexGaussianMeasure {z : ℂ | ‖z‖ ^ 2 < (1 / 100 : ℝ)} := by
    let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
    have h1 : stdComplexGaussianMeasure {z : ℂ | ‖z‖ ^ 2 < (1 / 100 : ℝ)} =
        (expMeasure 1) (Set.Iio (1 / 100)) := by
      rw [← map_norm_sq_stdComplexGaussianMeasure,
        Measure.map_apply (f := fun z : ℂ ↦ ‖z‖ ^ 2) (by fun_prop) measurableSet_Iio]
      rfl
    have h2 : (expMeasure 1) (Set.Iic (1 / 200 : ℝ)) ≤ (expMeasure 1) (Set.Iio (1 / 100 : ℝ)) :=
      measure_mono (fun x hx ↦ lt_of_le_of_lt hx (by norm_num))
    have h3 : (0 : ℝ) < 1 - Real.exp (-(1 / 200 : ℝ)) := by
      rw [sub_pos, Real.exp_lt_one_iff]
      norm_num
    have hcdf : ((expMeasure 1) (Set.Iic (1 / 200 : ℝ))).toReal =
        1 - Real.exp (-(1 / 200 : ℝ)) := by
      rw [← measureReal_def, ← cdf_eq_real, cdf_expMeasure_eq one_pos]
      simp
    rw [h1]
    refine lt_of_lt_of_le ?_ h2
    rw [← ENNReal.ofReal_toReal (measure_ne_top (expMeasure 1) (Set.Iic (1 / 200))), hcdf]
    exact ENNReal.ofReal_pos.mpr h3
  have hU_pos : (0 : ℝ≥0∞) < rayleighChannelMeasure 2 2 U := by
    rw [witness_rayleigh_pi_box, pos_iff_ne_zero, Finset.prod_ne_zero_iff]
    intro _ _
    exact Finset.prod_ne_zero_iff.mpr fun _ _ ↦ hcell.ne'
  have hU_real : 0 < (rayleighChannelMeasure 2 2).real U :=
    ENNReal.toReal_pos hU_pos.ne' (measure_ne_top _ _)
  exact hU_real.trans_le ((measureReal_mono hU_sub).trans
    (singleton_outageProb_le_macOutageProb (by norm_num) 1 (1 / 4)))

private lemma witness_macOutageProb_lt_one :
    macOutageProb 2 2 2 1 (1 / 4) < 1 := by
  let p : Fin 2 ⊕ Fin 2 → Fin 2 → Set ℂ := fun _ a ↦
    if a = 0 then {z : ℂ | (36 : ℝ) ≤ ‖z‖ ^ 2} else Set.univ
  let V : Set (ChannelSpace 2 2) :=
    Set.pi Set.univ fun u ↦ Set.pi Set.univ fun a ↦ p u a
  have hV_sub : V ⊆ (macOutageEvent 2 2 2 1 (1 / 4))ᶜ := by
    intro ω hω
    refine witness_not_macOutageEvent_of_norm_ge fun i ↦ ?_
    have hsq : (36 : ℝ) ≤ ‖ω (Sum.inl i) 0‖ ^ 2 := by
      have := hω (Sum.inl i) (mem_univ _) 0 (mem_univ _)
      simpa [p] using this
    have h6 : (6 : ℝ) ^ 2 ≤ ‖ω (Sum.inl i) 0‖ ^ 2 := by
      norm_num
      exact hsq
    exact le_of_sq_le_sq h6 (norm_nonneg _)
  have hcell0 : (0 : ℝ≥0∞) < stdComplexGaussianMeasure {z : ℂ | (36 : ℝ) ≤ ‖z‖ ^ 2} := by
    have h1 : stdComplexGaussianMeasure {z : ℂ | (36 : ℝ) ≤ ‖z‖ ^ 2} =
        (expMeasure 1) (Set.Ici 36) := by
      rw [← map_norm_sq_stdComplexGaussianMeasure,
        Measure.map_apply (f := fun z : ℂ ↦ ‖z‖ ^ 2) (by fun_prop) measurableSet_Ici]
      rfl
    have hle : (expMeasure 1) (Set.Ioi (36 : ℝ)) ≤ (expMeasure 1) (Set.Ici 36) :=
      measure_mono Ioi_subset_Ici_self
    have hpos : (0 : ℝ≥0∞) < (expMeasure 1) (Set.Ioi (36 : ℝ)) := by
      rw [TauCeti.Probability.measure_Ioi_expMeasure one_pos 36]
      simp [Real.exp_pos]
    exact h1 ▸ lt_of_lt_of_le hpos hle
  have hV_pos : (0 : ℝ≥0∞) < rayleighChannelMeasure 2 2 V := by
    rw [witness_rayleigh_pi_box, pos_iff_ne_zero, Finset.prod_ne_zero_iff]
    intro u _
    refine Finset.prod_ne_zero_iff.mpr fun a _ ↦ ?_
    by_cases ha : a = 0
    · simp [p, ha, hcell0.ne']
    · simp [p, ha, measure_univ]
  have hV_real : 0 < (rayleighChannelMeasure 2 2).real V :=
    ENNReal.toReal_pos hV_pos.ne' (measure_ne_top _ _)
  have hcompl_eq :
      1 - macOutageProb 2 2 2 1 (1 / 4) =
        (rayleighChannelMeasure 2 2).real (macOutageEvent 2 2 2 1 (1 / 4))ᶜ := by
    rw [macOutageProb_def, measureReal_compl (measurableSet_macOutageEvent 2 2 2 1 (1 / 4)),
      probReal_univ]
  have hcompl : (rayleighChannelMeasure 2 2).real V ≤ 1 - macOutageProb 2 2 2 1 (1 / 4) := by
    rw [hcompl_eq]
    exact measureReal_mono hV_sub
  linarith

/-- Active non-vacuity benchmark for `M = 2, L = 2, N = 2`: verifies unit slot transmit power,
matrix entries matching the superposition-coded MIMO channel, proper nonemptiness of
`subsetOutageEvent`, and `0 < macOutageProb < 1`. -/
theorem witness_channelModel_nonvacuous :
    (∀ t : Fin 6, ∑ k ∈ Finset.range 4, (slotCoeff 4 t.val k) ^ 2 = 1) ∧
    (channelMatrix 2 2 2 witnessChannel (finProdFinEquiv (0, 0)) 0 =
        witnessChannel (Sum.inl 0) 0 ∧
      channelMatrix 2 2 2 witnessChannel (finProdFinEquiv (1, 0)) 0 =
        (1 / Real.sqrt 2 : ℂ) * witnessChannel (Sum.inr 0) 0 ∧
      channelMatrix 2 2 2 witnessChannel (finProdFinEquiv (2, 0)) 0 =
        (1 / 2 : ℂ) * witnessChannel (Sum.inr 1) 0 ∧
      channelMatrix 2 2 2 witnessChannel (finProdFinEquiv (3, 1)) 2 =
        (1 / 2 : ℂ) * witnessChannel (Sum.inr 0) 1 ∧
      channelMatrix 2 2 2 witnessChannel (finProdFinEquiv (4, 0)) 3 =
        (1 / Real.sqrt 2 : ℂ) * witnessChannel (Sum.inr 1) 0 ∧
      channelMatrix 2 2 2 witnessChannel (finProdFinEquiv (5, 0)) 3 =
        witnessChannel (Sum.inr 0) 0 ∧
      channelMatrix 2 2 2 witnessChannel (finProdFinEquiv (0, 0)) 1 = 0) ∧
    ((0 : ChannelSpace 2 2) ∈ subsetOutageEvent 2 2 2 {0} 1 (1 / 4) ∧
      witnessChannel ∉ subsetOutageEvent 2 2 2 {0} 1 (1 / 4) ∧
      witnessChannel ∉ macOutageEvent 2 2 2 1 (1 / 4)) ∧
    (0 < macOutageProb 2 2 2 1 (1 / 4) ∧ macOutageProb 2 2 2 1 (1 / 4) < 1) := by
  have hpow : ∀ t : Fin 6, ∑ k ∈ Finset.range 4, (slotCoeff 4 t.val k) ^ 2 = 1 :=
    fun t ↦ sum_sq_slotCoeff_eq_one (by norm_num) t.isLt
  have hnot_sub : witnessChannel ∉ subsetOutageEvent 2 2 2 {0} 1 (1 / 4) :=
    fun h ↦ witness_not_macOutageEvent (mem_iUnion₂.mpr ⟨{0}, Finset.singleton_nonempty _, h⟩)
  exact ⟨hpow, witness_channelMatrix_entries,
    ⟨witness_zero_mem_subsetOutageEvent, hnot_sub, witness_not_macOutageEvent⟩,
    witness_macOutageProb_pos, witness_macOutageProb_lt_one⟩

end Papers.arxiv_0804_4701
