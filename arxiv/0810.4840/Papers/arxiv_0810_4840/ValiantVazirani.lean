module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dorit Aharonov, Michael Ben-Or, Fernando G.
   S. L. Brandao, Or Sattath, "The Pursuit of Uniqueness: Extending Valiant-Vazirani Theorem to
   the Probabilistic and Quantum Settings", arXiv:0810.4840, https://arxiv.org/abs/0810.4840,
   DOI: https://doi.org/10.22331/q-2022-03-17-668. Original paper copyright (c) 2008 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Bit
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Machine
public import CslibFrontier.Probability.BitString.AffineHash
public import Papers.arxiv_0810_4840.Defs

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.PolyTime
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Foundations.Data.BitString.List
import CslibFrontier.Foundations.Data.BitString.WordCount
import CslibFrontier.Foundations.Data.Finset.Density
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.UniformNat
import CslibFrontier.Tactic.SuppCases
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Valiant–Vazirani Isolation Lemmas and Classical `NP =_R UP`

This module formalizes Section 3 (`unique_qma.tex:508-662`) and the core combinatorial isolation
and lightweight-gap pigeonhole lemmas of Section 4 (`unique_qma.tex:730-821`) of Aharonov, Ben-Or,
Brandao, and Sattath (`arXiv:0810.4840`).

## Main definitions

- `hashZeroBits`: polynomial-time evaluator for whether an affine hash `A y + b = 0` over `𝔽₂`,
  read from a flat bitstring seed, shared across the `NP`, `MA`, and `QCMA` reductions.
- `TNPPInst`, `encTNPP`, `tnppAccepts`, `TNPP`, `UNPPP`: the Trivial NP Promise Problem and Unique
  NP Promise Problem (`unique_qma.tex:520-532`).

## Main results

- `one_sub_inv_pow_pred_ge_exp_neg_one`, `bernoulli_approx_filter_ge_exp_neg_two`,
  `bernoulli_lwgap_filter_ge`: Bernoulli filter lower bounds for Components 1–2 and **Lemma
  `le:lwgap_works`** (`unique_qma.tex:564, 591, 802-809`).
- `valiant_vazirani_hash`: **Lemma `le:vv`** (`unique_qma.tex:650-656`), `Pr[|h⁻¹(0) ∩ W| = 1] ≥
  1/8` (sharply `≥ 3/16`) for pairwise independent hash families.
- `alternative_valiant_vazirani`, `alternative_valiant_vazirani_lightweight_gap`: **Lemma
  `le:alternative_vv`** (`unique_qma.tex:812-818`), `Pr[|h⁻¹(0) ∩ S₁| = 1 ∧ h⁻¹(0) ∩ S₂ = ∅] ≥
  |S₁| / (8 |S|)` (sharply `≥ 3 |S₁| / (16 |S|)`, giving `≥ 1/24` on lightweight-gap instances).
- `lightweight_range_counterexample_l3`: explicit counterexample showing that the `l - 2` bin
  partition in Observation `ob:existence_of_lightweight_range` (`unique_qma.tex:779-799`) fails at
  `l = 3`.
- `exists_lightweight_gap_of_partition`, `exists_lightweight_gap_of_four_le`,
  `exists_lightweight_gap_uniform`: sharp pigeonhole repair of Observation
  `ob:existence_of_lightweight_range` for any `m` bins with `|W| ≤ 4 ^ m` (hence `l ≥ 4` for `l - 2`
  bins, and all `l ≥ 0` for `l + 1` bins).
- `TNPP_complete`, `UNPPP_mem_PromiseUP`, `TNPP_polyRPReducible_UNPPP`: **Lemma
  `le:completeness_and_soundness`** (`unique_qma.tex:571-574, 646-661`), `PromiseNP =_R PromiseUP`,
  and the Valiant–Vazirani theorem `PromiseUP ⊆ PromiseRP → PromiseNP ⊆ PromiseRP`
  (`unique_qma.tex:514`).
-/

public section

namespace Papers.arxiv_0810_4840

open Cslib Cslib.Complexity Cslib.Probability Cslib.BitString Turing.MultiTapeTM
  Turing.MultiTapeTM.Universal Finset
open scoped BigOperators

/-- Unpack a polynomial-time Boolean predicate into a concrete universal-TM description `dV` and
polynomial step bound `c * (n + 1) ^ d`. -/
theorem polyTime_exists_desc_bool {α : Type} {encIn : α ↪ List Bool}
    {f : α → Bool} (hf : ComputableInPolyTime f encIn encBool) :
    ∃ (dV : Desc) (c d : ℕ), ∀ a,
      decide (universal (dV, (encIn a).map eBit, c * ((encIn a).length + 1) ^ d) =
        ([eBit true], true)) = f a := by
  obtain ⟨t, _, ht, _, k, State, hfin, tm, htm⟩ := hf
  have := Fintype.ofFinite State
  obtain ⟨c, d, htc⟩ := polynomiallyBounded_iff_le.mp ht
  let eS : State ↪ ℕ := (Fintype.equivFin State).toEmbedding.trans Fin.valEmbedding
  refine ⟨desc eS eBit tm, c, d, fun a => ?_⟩
  obtain ⟨hhalt, hout⟩ := (htm a).runFrom_of_le (htc _)
  rw [universal_desc, hout, Option.isNone_iff_eq_none.mpr hhalt]
  cases f a <;> simp [encBool_apply]

attribute [local irreducible] ComputableInPolyTime

/-! ### Components 1–2 and Lemma `le:lwgap_works`: Independent Bernoulli Filters -/

section BernoulliFilters

/-- **Component 1 filter bound** (`unique_qma.tex:564`): for every `w ≥ 1`,
`(1 - 1 / w) ^ (w - 1) ≥ exp (-1)`. -/
theorem one_sub_inv_pow_pred_ge_exp_neg_one {w : ℕ} (hw : 1 ≤ w) :
    Real.exp (-1) ≤ (1 - (w : ℝ)⁻¹) ^ (w - 1) := by
  rcases eq_or_lt_of_le hw with rfl | hw2
  · simp only [Nat.cast_one, inv_one, sub_self, tsub_self, pow_zero, Real.exp_le_one_iff,
      Left.neg_nonpos_iff, zero_le_one]
  · have hwpos : (0 : ℝ) < w := by positivity
    have hwm1_pos : (0 : ℝ) < (w - 1 : ℕ) := by
      have : 0 < w - 1 := by omega
      exact_mod_cast this
    have hcast : ((w - 1 : ℕ) : ℝ) = (w : ℝ) - 1 := by
      rw [Nat.cast_sub hw, Nat.cast_one]
    have hinv : (1 - (w : ℝ)⁻¹) = (1 + ((w - 1 : ℕ) : ℝ)⁻¹)⁻¹ := by
      rw [hcast]
      field_simp [hwpos.ne', (show (w : ℝ) - 1 ≠ 0 by linarith)]
      ring
    rw [hinv, inv_pow, Real.exp_neg]
    have hle : 1 + ((w - 1 : ℕ) : ℝ)⁻¹ ≤ Real.exp (((w - 1 : ℕ) : ℝ)⁻¹) := by
      linarith [Real.add_one_le_exp (((w - 1 : ℕ) : ℝ)⁻¹)]
    have hpow : (1 + ((w - 1 : ℕ) : ℝ)⁻¹) ^ (w - 1) ≤ Real.exp 1 := by
      calc (1 + ((w - 1 : ℕ) : ℝ)⁻¹) ^ (w - 1)
          ≤ (Real.exp (((w - 1 : ℕ) : ℝ)⁻¹)) ^ (w - 1) :=
            pow_le_pow_left₀ (by positivity) hle (w - 1)
        _ = Real.exp (((w - 1 : ℕ) : ℝ) * ((w - 1 : ℕ) : ℝ)⁻¹) := by rw [← Real.exp_nat_mul]
        _ = Real.exp 1 := by congr 1; field_simp [hwm1_pos.ne']
    exact inv_anti₀ (by positivity) hpow

/-- **Component 2 approximate filter bound** (`unique_qma.tex:591`): if `2^k ≤ w < 2^(k + 1)`, then
`w * 2^(-k) * (1 - 2^(-k))^(w - 1) ≥ exp (-2)`. -/
theorem bernoulli_approx_filter_ge_exp_neg_two {k w : ℕ} (h1 : 2 ^ k ≤ w)
    (h2 : w < 2 ^ (k + 1)) :
    Real.exp (-2) ≤ (w : ℝ) * ((2 ^ k : ℕ) : ℝ)⁻¹ * (1 - ((2 ^ k : ℕ) : ℝ)⁻¹) ^ (w - 1) := by
  rcases eq_or_ne k 0 with rfl | hk
  · have hw1 : w = 1 := by omega
    subst hw1
    simp only [pow_zero, Nat.cast_one, inv_one, mul_one, sub_self, Nat.sub_self, pow_zero]
    rw [Real.exp_neg]
    have : (1 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
    exact inv_le_one_of_one_le₀ this
  · have h2k_pos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have h2k_ge2 : 2 ≤ 2 ^ k := by
      have : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (Nat.pos_of_ne_zero hk)
      simpa using this
    have hbase_nn : 0 ≤ 1 - ((2 ^ k : ℕ) : ℝ)⁻¹ := by
      have : (1 : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast h2k_pos
      linarith [inv_le_one_of_one_le₀ this]
    have hbase_le1 : 1 - ((2 ^ k : ℕ) : ℝ)⁻¹ ≤ 1 := by
      have : (0 : ℝ) ≤ ((2 ^ k : ℕ) : ℝ)⁻¹ := by positivity
      linarith
    have hexp1 : Real.exp (-1) ≤ (1 - ((2 ^ k : ℕ) : ℝ)⁻¹) ^ (2 ^ k - 1) :=
      one_sub_inv_pow_pred_ge_exp_neg_one h2k_pos
    have hexp2 : Real.exp (-2) ≤ (1 - ((2 ^ k : ℕ) : ℝ)⁻¹) ^ (2 * (2 ^ k - 1)) := by
      calc Real.exp (-2) = Real.exp (-1) * Real.exp (-1) := by
            rw [← Real.exp_add]; norm_num
        _ ≤ (1 - ((2 ^ k : ℕ) : ℝ)⁻¹) ^ (2 ^ k - 1) *
            (1 - ((2 ^ k : ℕ) : ℝ)⁻¹) ^ (2 ^ k - 1) :=
            mul_le_mul hexp1 hexp1 (Real.exp_pos _).le (pow_nonneg hbase_nn _)
        _ = (1 - ((2 ^ k : ℕ) : ℝ)⁻¹) ^ (2 * (2 ^ k - 1)) := by
            rw [← pow_add, two_mul]
    have hw_pred : w - 1 ≤ 2 * (2 ^ k - 1) := by
      rw [pow_succ'] at h2
      omega
    have hmono : (1 - ((2 ^ k : ℕ) : ℝ)⁻¹) ^ (2 * (2 ^ k - 1)) ≤
        (1 - ((2 ^ k : ℕ) : ℝ)⁻¹) ^ (w - 1) :=
      pow_le_pow_of_le_one hbase_nn hbase_le1 hw_pred
    have hratio : (1 : ℝ) ≤ (w : ℝ) * ((2 ^ k : ℕ) : ℝ)⁻¹ := by
      have h1' : ((2 ^ k : ℕ) : ℝ) ≤ (w : ℝ) := by exact_mod_cast h1
      have hpos : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := by positivity
      rw [← div_eq_mul_inv, one_le_div hpos]
      exact h1'
    calc Real.exp (-2)
        ≤ (1 - ((2 ^ k : ℕ) : ℝ)⁻¹) ^ (w - 1) := hexp2.trans hmono
      _ = 1 * (1 - ((2 ^ k : ℕ) : ℝ)⁻¹) ^ (w - 1) := (one_mul _).symm
      _ ≤ (w : ℝ) * ((2 ^ k : ℕ) : ℝ)⁻¹ * (1 - ((2 ^ k : ℕ) : ℝ)⁻¹) ^ (w - 1) :=
          mul_le_mul_of_nonneg_right hratio (pow_nonneg hbase_nn _)

/-- **Lemma `le:lwgap_works`** (`unique_qma.tex:802-809`): for a lightweight-gap instance
(`1 ≤ |Y_yes|` and `|Y_gap| ≤ 3 |Y_yes|`), independent Bernoulli filtering at probability
`p = 1 / (|Y_yes| + |Y_gap|)` isolates a unique yes-witness with zero gap-witnesses with
probability at least `exp (-1) / 4`. -/
theorem bernoulli_lwgap_filter_ge {W : Type*} [Fintype W] {f : W → ℝ} {p₁ p₂ : ℝ}
    (h : IsLightweightGap f p₁ p₂) :
    let a := (witnessYes f p₂).card
    let b := (witnessYes f p₂).card + (witnessGap f p₁ p₂).card
    Real.exp (-1) / 4 ≤ (a : ℝ) * (b : ℝ)⁻¹ * (1 - (b : ℝ)⁻¹) ^ (b - 1) := by
  obtain ⟨hne, hgap⟩ := h
  set a := (witnessYes f p₂).card
  set b := a + (witnessGap f p₁ p₂).card
  have ha_pos : 1 ≤ a := hne.card_pos
  have hb_pos : 1 ≤ b := by omega
  have hb_le : b ≤ 4 * a := by omega
  have hb_real_pos : (0 : ℝ) < b := by positivity
  have hfrac : (1 / 4 : ℝ) ≤ (a : ℝ) * (b : ℝ)⁻¹ := by
    rw [← div_eq_mul_inv, div_le_div_iff₀ (by norm_num) hb_real_pos]
    have : (b : ℝ) ≤ 4 * (a : ℝ) := by exact_mod_cast hb_le
    linarith
  have hpow : Real.exp (-1) ≤ (1 - (b : ℝ)⁻¹) ^ (b - 1) :=
    one_sub_inv_pow_pred_ge_exp_neg_one hb_pos
  have hnn : 0 ≤ 1 - (b : ℝ)⁻¹ := by
    have : (1 : ℝ) ≤ b := by exact_mod_cast hb_pos
    linarith [inv_le_one_of_one_le₀ this]
  calc Real.exp (-1) / 4
      = (1 / 4 : ℝ) * Real.exp (-1) := by ring
    _ ≤ (a : ℝ) * (b : ℝ)⁻¹ * (1 - (b : ℝ)⁻¹) ^ (b - 1) :=
        mul_le_mul hfrac hpow (Real.exp_pos _).le (by positivity)

end BernoulliFilters

/-! ### Pairwise-Independent Hash Isolation: Lemmas `le:vv` and `le:alternative_vv` -/

section HashIsolation

variable {ι X Y : Type*} [Fintype ι] [Fintype Y] [DecidableEq Y]

/-- **Lemma `le:vv`** (`unique_qma.tex:650-656`): for a pairwise independent hash family `h` with
`2^k ≤ |S| ≤ 2^(k + 1)` and `|Y| = 2^(k + 2)` (more generally `|Y| ≤ 4 |S| ≤ 2 |Y|`), a uniformly
random hash isolates a unique element of `S` at `y₀` with probability at least `3 / 16` (hence
at least `1 / 8`). -/
theorem valiant_vazirani_hash_three_sixteenths {h : ι → X → Y}
    (hh : IsPairwiseIndependentHash h) {S : Finset X} (y₀ : Y)
    (h1 : Fintype.card Y ≤ 4 * S.card) (h2 : 2 * S.card ≤ Fintype.card Y) :
    (3 / 16 : ℝ) ≤ (Finset.dens {i : ι | #{x ∈ S | h i x = y₀} = 1} : ℝ) := by
  have hq := hh.three_sixteenths_le_dens_filter_card_filter_eq_one y₀ h1 h2
  have hr : ((3 / 16 : ℚ≥0) : ℝ) ≤
      ((Finset.dens {i : ι | #{x ∈ S | h i x = y₀} = 1} : ℚ≥0) : ℝ) := by
    exact_mod_cast hq
  simpa using hr

/-- Weak `1 / 8` form of **Lemma `le:vv`** (`unique_qma.tex:650-656`). -/
theorem valiant_vazirani_hash {h : ι → X → Y} (hh : IsPairwiseIndependentHash h)
    {S : Finset X} {k : ℕ} (y₀ : Y) (hcardY : Fintype.card Y = 2 ^ (k + 2))
    (hlo : 2 ^ k ≤ S.card) (hhi : S.card ≤ 2 ^ (k + 1)) :
    (1 / 8 : ℝ) ≤ (Finset.dens {i : ι | #{x ∈ S | h i x = y₀} = 1} : ℝ) := by
  have h1 : Fintype.card Y ≤ 4 * S.card := by
    rw [hcardY, show 2 ^ (k + 2) = 4 * 2 ^ k by ring]
    exact Nat.mul_le_mul_left 4 hlo
  have h2 : 2 * S.card ≤ Fintype.card Y := by
    rw [hcardY, show 2 ^ (k + 2) = 2 * 2 ^ (k + 1) by ring]
    exact Nat.mul_le_mul_left 2 hhi
  linarith [valiant_vazirani_hash_three_sixteenths hh y₀ h1 h2]

/-- Pointwise inclusion–exclusion inequality for isolating a unique element of `S₁ ⊆ S` with no
element of `S \ S₁`. -/
private theorem indicator_unique_sub_ge (n₁ n₂ : ℕ) :
    (n₁ : ℚ) - (n₁ : ℚ) * ((n₁ + n₂ : ℚ) - 1) ≤
      if n₁ = 1 ∧ n₂ = 0 then (1 : ℚ) else 0 := by
  rcases n₁ with _ | _ | n₁
  · simp
  · rcases n₂ with _ | n₂
    · simp
    · rw [ite_eq_right (by omega)]
      push_cast
      nlinarith
  · rw [ite_eq_right (by omega)]
    push_cast
    nlinarith

/-- Cross-factorial moment for a subset `S₁ ⊆ S` under a pairwise independent hash family:
`𝔼_i [N₁(i) * (N(i) - 1)] = |S₁| * (|S| - 1) / |Y|²`. -/
private theorem expect_subset_mul_total_sub_one {h : ι → X → Y}
    (hh : IsPairwiseIndependentHash h) {S₁ S : Finset X} (hsub : S₁ ⊆ S) (y₀ : Y) :
    𝔼 i : ι, (#{x ∈ S₁ | h i x = y₀} : ℚ) * ((#{x ∈ S | h i x = y₀} : ℚ) - 1) =
      (S₁.card : ℚ) * ((S.card : ℚ) - 1) / (Fintype.card Y : ℚ) ^ 2 := by
  classical
  have hcell (i : ι) : (#{x ∈ S₁ | h i x = y₀} : ℚ) * ((#{x ∈ S | h i x = y₀} : ℚ) - 1) =
      ∑ x ∈ S₁, ∑ z ∈ S.erase x, if h i x = y₀ ∧ h i z = y₀ then (1 : ℚ) else 0 := by
    have hinner (x : X) (hx : x ∈ S₁) :
        (if h i x = y₀ then (1 : ℚ) else 0) * ((#{z ∈ S | h i z = y₀} : ℚ) - 1) =
        ∑ z ∈ S.erase x, if h i x = y₀ ∧ h i z = y₀ then (1 : ℚ) else 0 := by
      by_cases hix : h i x = y₀
      · simp only [hix, ↓reduceIte, one_mul, true_and]
        have hxS : x ∈ {z ∈ S | h i z = y₀} := Finset.mem_filter.mpr ⟨hsub hx, hix⟩
        have herase : {z ∈ S.erase x | h i z = y₀} = ({z ∈ S | h i z = y₀}).erase x := by
          ext z; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
        rw [Finset.sum_boole, herase, Finset.card_erase_of_mem hxS,
          Nat.cast_sub (Finset.card_pos.mpr ⟨x, hxS⟩), Nat.cast_one]
      · simp [hix]
    rw [Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x hx => ?_
    simpa only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero] using hinner x hx
  simp_rw [hcell]
  rw [Finset.expect_sum_comm]
  have hinner_exp (x : X) (hx : x ∈ S₁) :
      𝔼 i : ι, (∑ z ∈ S.erase x, if h i x = y₀ ∧ h i z = y₀ then (1 : ℚ) else 0) =
      ((S.card : ℚ) - 1) / (Fintype.card Y : ℚ) ^ 2 := by
    rw [Finset.expect_sum_comm]
    have hpair (z : X) (hz : z ∈ S.erase x) :
        𝔼 i : ι, (if h i x = y₀ ∧ h i z = y₀ then (1 : ℚ) else 0) =
        ((Fintype.card Y : ℚ) ^ 2)⁻¹ := by
      rw [Fintype.expect_boole,
        hh.dens_filter_apply_eq_and_apply_eq (Finset.mem_erase.mp hz).1.symm y₀ y₀,
        NNRat.cast_inv, NNRat.cast_pow, NNRat.cast_natCast]
    rw [Finset.sum_congr rfl hpair, Finset.sum_const, Finset.card_erase_of_mem (hsub hx),
      nsmul_eq_mul, Nat.cast_sub (Finset.card_pos.mpr ⟨x, hsub hx⟩), Nat.cast_one,
      div_eq_mul_inv]
  rw [Finset.sum_congr rfl hinner_exp, Finset.sum_const, nsmul_eq_mul]
  ring

/-- **Sharp form of Lemma `le:alternative_vv`** (`unique_qma.tex:812-818`): for any pairwise
independent hash family `h`, subset `S₁ ⊆ S` with `S₂ = S \ S₁`, and `|Y| ≤ 4 |S| ≤ 2 |Y|`,
`Pr[|h⁻¹(y₀) ∩ S₁| = 1 ∧ |h⁻¹(y₀) ∩ S₂| = 0] ≥ (3 / 16) * (|S₁| / |S|)`. -/
theorem alternative_valiant_vazirani_three_sixteenths [DecidableEq X] {h : ι → X → Y}
    (hh : IsPairwiseIndependentHash h) {S₁ S : Finset X} (hsub : S₁ ⊆ S) (y₀ : Y)
    (hSpos : S.Nonempty) (h1 : Fintype.card Y ≤ 4 * S.card) (h2 : 2 * S.card ≤ Fintype.card Y) :
    (3 : ℝ) * (S₁.card : ℝ) / (16 * (S.card : ℝ)) ≤
      (Finset.dens {i : ι | #{x ∈ S₁ | h i x = y₀} = 1 ∧
        #{x ∈ S \ S₁ | h i x = y₀} = 0} : ℝ) := by
  have : Nonempty Y := ⟨y₀⟩
  have hQ : (3 : ℚ) * (S₁.card : ℚ) / (16 * (S.card : ℚ)) ≤
      (Finset.dens {i : ι | #{x ∈ S₁ | h i x = y₀} = 1 ∧
        #{x ∈ S \ S₁ | h i x = y₀} = 0} : ℚ) := by
    have hsplit (i : ι) : #{x ∈ S | h i x = y₀} =
        #{x ∈ S₁ | h i x = y₀} + #{x ∈ S \ S₁ | h i x = y₀} := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1
        ext x
        simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff]
        by_cases hx : x ∈ S₁
        · exact ⟨fun ⟨_, hix⟩ => Or.inl ⟨hx, hix⟩, fun h => ⟨hsub hx, by tauto⟩⟩
        · exact ⟨fun ⟨hxS, hix⟩ => Or.inr ⟨⟨hxS, hx⟩, hix⟩, fun h => by tauto⟩
      · rw [Finset.disjoint_left]
        intro x hx1 hx2
        exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx2).1).2 (Finset.mem_filter.mp hx1).1
    have hIE : (S₁.card : ℚ) / (Fintype.card Y : ℚ) -
        (S₁.card : ℚ) * ((S.card : ℚ) - 1) / (Fintype.card Y : ℚ) ^ 2 ≤
        (Finset.dens {i : ι | #{x ∈ S₁ | h i x = y₀} = 1 ∧
          #{x ∈ S \ S₁ | h i x = y₀} = 0} : ℚ) := by
      calc (S₁.card : ℚ) / (Fintype.card Y : ℚ) -
              (S₁.card : ℚ) * ((S.card : ℚ) - 1) / (Fintype.card Y : ℚ) ^ 2
          = 𝔼 i : ι, ((#{x ∈ S₁ | h i x = y₀} : ℚ) -
              (#{x ∈ S₁ | h i x = y₀} : ℚ) * ((#{x ∈ S | h i x = y₀} : ℚ) - 1)) := by
            rw [Finset.expect_sub_distrib, hh.expect_card_filter_apply_eq S₁ y₀,
              expect_subset_mul_total_sub_one hh hsub y₀]
        _ ≤ 𝔼 i : ι, (if #{x ∈ S₁ | h i x = y₀} = 1 ∧ #{x ∈ S \ S₁ | h i x = y₀} = 0
              then (1 : ℚ) else 0) := by
            refine Finset.expect_le_expect fun i _ => ?_
            rw [hsplit i, Nat.cast_add]
            exact indicator_unique_sub_ge _ _
        _ = _ := Fintype.expect_boole _
    refine le_trans ?_ hIE
    have hqpos : (0 : ℚ) < Fintype.card Y := Nat.cast_pos.mpr Fintype.card_pos
    have hSpos' : (0 : ℚ) < S.card := Nat.cast_pos.mpr hSpos.card_pos
    have hS₁nn : (0 : ℚ) ≤ S₁.card := Nat.cast_nonneg _
    have h1' : (Fintype.card Y : ℚ) ≤ 4 * (S.card : ℚ) := by exact_mod_cast h1
    have h2' : 2 * (S.card : ℚ) ≤ (Fintype.card Y : ℚ) := by exact_mod_cast h2
    have hquad : (3 / 16 : ℚ) ≤ (S.card : ℚ) / (Fintype.card Y : ℚ) -
        (S.card : ℚ) * ((S.card : ℚ) - 1) / (Fintype.card Y : ℚ) ^ 2 := by
      rw [div_sub_div _ _ hqpos.ne' (by positivity), le_div_iff₀ (by positivity)]
      nlinarith [mul_nonneg (sub_nonneg.mpr h1') (sub_nonneg.mpr h2')]
    have hfac : (S₁.card : ℚ) / (Fintype.card Y : ℚ) -
        (S₁.card : ℚ) * ((S.card : ℚ) - 1) / (Fintype.card Y : ℚ) ^ 2 =
        ((S₁.card : ℚ) / (S.card : ℚ)) * ((S.card : ℚ) / (Fintype.card Y : ℚ) -
          (S.card : ℚ) * ((S.card : ℚ) - 1) / (Fintype.card Y : ℚ) ^ 2) := by
      field_simp [hqpos.ne', hSpos'.ne']
    rw [hfac]
    have hmul := mul_le_mul_of_nonneg_left hquad (div_nonneg hS₁nn hSpos'.le)
    have heq : (S₁.card : ℚ) / (S.card : ℚ) * (3 / 16 : ℚ) =
        (3 : ℚ) * (S₁.card : ℚ) / (16 * (S.card : ℚ)) := by ring
    rwa [heq] at hmul
  have hR : (((3 : ℚ) * (S₁.card : ℚ) / (16 * (S.card : ℚ)) : ℚ) : ℝ) ≤
      (((Finset.dens {i : ι | #{x ∈ S₁ | h i x = y₀} = 1 ∧
        #{x ∈ S \ S₁ | h i x = y₀} = 0} : ℚ≥0) : ℚ) : ℝ) := by
    exact_mod_cast hQ
  simpa using hR

/-- **Lemma `le:alternative_vv`** (`unique_qma.tex:812-818`): for `2^k ≤ |S| ≤ 2^(k + 1)`,
`S₁ ⊆ S`, `S₂ = S \ S₁`, and `|Y| = 2^(k + 2)`,
`Pr[|h⁻¹(y₀) ∩ S₁| = 1 ∧ |h⁻¹(y₀) ∩ S₂| = 0] ≥ |S₁| / (8 |S|)`. -/
theorem alternative_valiant_vazirani [DecidableEq X] {h : ι → X → Y}
    (hh : IsPairwiseIndependentHash h) {S₁ S : Finset X} {k : ℕ} (hsub : S₁ ⊆ S) (y₀ : Y)
    (hcardY : Fintype.card Y = 2 ^ (k + 2)) (hlo : 2 ^ k ≤ S.card) (hhi : S.card ≤ 2 ^ (k + 1)) :
    (S₁.card : ℝ) / (8 * (S.card : ℝ)) ≤
      (Finset.dens {i : ι | #{x ∈ S₁ | h i x = y₀} = 1 ∧
        #{x ∈ S \ S₁ | h i x = y₀} = 0} : ℝ) := by
  have hSpos : S.Nonempty := Finset.card_pos.mp (lt_of_lt_of_le (Nat.two_pow_pos k) hlo)
  have h1 : Fintype.card Y ≤ 4 * S.card := by
    rw [hcardY, show 2 ^ (k + 2) = 4 * 2 ^ k by ring]
    exact Nat.mul_le_mul_left 4 hlo
  have h2 : 2 * S.card ≤ Fintype.card Y := by
    rw [hcardY, show 2 ^ (k + 2) = 2 * 2 ^ (k + 1) by ring]
    exact Nat.mul_le_mul_left 2 hhi
  have h3 := alternative_valiant_vazirani_three_sixteenths hh hsub y₀ hSpos h1 h2
  have hcmp : (S₁.card : ℝ) / (8 * (S.card : ℝ)) ≤
      (3 : ℝ) * (S₁.card : ℝ) / (16 * (S.card : ℝ)) := by
    have : (3 : ℝ) * (S₁.card : ℝ) / (16 * (S.card : ℝ)) -
        (S₁.card : ℝ) / (8 * (S.card : ℝ)) = (S₁.card : ℝ) / (16 * (S.card : ℝ)) := by ring
    linarith [show (0 : ℝ) ≤ (S₁.card : ℝ) / (16 * (S.card : ℝ)) by positivity]
  exact hcmp.trans h3

/-- **Lightweight-gap isolation corollary** (`unique_qma.tex:851`): if `S₁` and `S₂` are disjoint,
`S₁` is nonempty, `|S₂| ≤ 3 |S₁|`, and `|Y| ≤ 4 (|S₁| + |S₂|) ≤ 2 |Y|`, then a pairwise independent
hash isolates a unique element of `S₁` and zero elements of `S₂` with probability at least
`3 / 64` (hence `≥ 1 / 24`). -/
theorem alternative_valiant_vazirani_lightweight_gap {h : ι → X → Y}
    (hh : IsPairwiseIndependentHash h) {S₁ S₂ : Finset X} (hdisj : Disjoint S₁ S₂) (y₀ : Y)
    (h1ne : S₁.Nonempty) (hlw : S₂.card ≤ 3 * S₁.card)
    (h1 : Fintype.card Y ≤ 4 * (S₁.card + S₂.card))
    (h2 : 2 * (S₁.card + S₂.card) ≤ Fintype.card Y) :
    (1 / 24 : ℝ) ≤
      (Finset.dens {i : ι | #{x ∈ S₁ | h i x = y₀} = 1 ∧
        #{x ∈ S₂ | h i x = y₀} = 0} : ℝ) := by
  classical
  have hS_card : (S₁ ∪ S₂).card = S₁.card + S₂.card := Finset.card_union_of_disjoint hdisj
  have hsdiff : (S₁ ∪ S₂) \ S₁ = S₂ := Finset.union_sdiff_cancel_left hdisj
  have hSne : (S₁ ∪ S₂).Nonempty := h1ne.mono Finset.subset_union_left
  have h3 := alternative_valiant_vazirani_three_sixteenths hh Finset.subset_union_left y₀ hSne
    (hS_card ▸ h1) (hS_card ▸ h2)
  rw [hsdiff, hS_card] at h3
  have hpos : (0 : ℝ) < ((S₁.card + S₂.card : ℕ) : ℝ) := by
    have : 0 < S₁.card + S₂.card := Nat.add_pos_left h1ne.card_pos _
    exact_mod_cast this
  have hbound : (1 / 24 : ℝ) ≤ (3 : ℝ) * (S₁.card : ℝ) / (16 * ((S₁.card + S₂.card : ℕ) : ℝ)) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    have hlw' : (S₂.card : ℝ) ≤ 3 * (S₁.card : ℝ) := by exact_mod_cast hlw
    push_cast
    linarith
  exact hbound.trans h3

end HashIsolation

/-! ### Observation `ob:existence_of_lightweight_range`: Counterexample at `l = 3` and Sharp Repair
-/

section LightweightGapPigeonhole

/-- **Counterexample to the `l - 2` bin claim at `l = 3`** (`unique_qma.tex:757, 779-799`):
for `l = 3` (`|W| = 8`), `f` mapping `0 ↦ 1` and every other string to `1/2` has a witness with
probability `≥ 1 - 1/3`, yet the unique subinterval `[1/3, 2/3]` has `|Y_gap| = 7 > 3 = 3 |Y_yes|`,
so it is NOT lightweight-gap. -/
theorem lightweight_range_counterexample_l3 :
    ∃ f : (Fin 3 → Bool) → ℝ,
      (∀ y, 0 ≤ f y ∧ f y ≤ 1) ∧
      (witnessYes f (1 - 1 / 3)).Nonempty ∧
      ¬ IsLightweightGap f (1 / 3) (2 / 3) := by
  let y₀ : Fin 3 → Bool := fun _ => false
  let f : (Fin 3 → Bool) → ℝ := fun y => if y = y₀ then 1 else 1 / 2
  refine ⟨f, fun y => by dsimp only [f]; split_ifs <;> norm_num, ?_, ?_⟩
  · refine ⟨y₀, mem_witnessYes_iff.mpr ?_⟩
    simp [f]
  · intro ⟨_, hle⟩
    have hyes : witnessYes f (2 / 3) = {y₀} := by
      ext y
      simp only [mem_witnessYes_iff, Finset.mem_singleton, f]
      split_ifs with h <;> simp [h] <;> norm_num
    have hgap : witnessGap f (1 / 3) (2 / 3) = Finset.univ.erase y₀ := by
      ext y
      simp only [mem_witnessGap_iff, Finset.mem_erase, Finset.mem_univ, and_true, f]
      split_ifs with h <;> simp [h] <;> norm_num
    rw [hyes, hgap, Finset.card_singleton, Finset.card_erase_of_mem (Finset.mem_univ y₀),
      Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hle
    norm_num at hle

/-- **Sharp pigeonhole repair of Observation `ob:existence_of_lightweight_range`**
(`unique_qma.tex:779-799`): for any finite witness space `W`, acceptance function `f : W → ℝ`, and
monotone partition `t : Fin (m + 1) → ℝ` with `m ≥ 1`, `witnessYes f (t ⟨m, _⟩)` nonempty, and
`|W| ≤ 4 ^ m`, there exists `j : Fin m` such that `(t j.castSucc, t j.succ)` is a lightweight-gap
interval (`IsLightweightGap f (t j.castSucc) (t j.succ)`). -/
theorem exists_lightweight_gap_of_partition {W : Type*} [Fintype W] (f : W → ℝ)
    {m : ℕ} (hm : 0 < m) (t : Fin (m + 1) → ℝ) (ht : Monotone t)
    (hne : (witnessYes f (t ⟨m, Nat.lt_succ_self m⟩)).Nonempty)
    (hcard : Fintype.card W ≤ 4 ^ m) :
    ∃ j : Fin m, IsLightweightGap f (t j.castSucc) (t j.succ) := by
  classical
  by_contra hnone
  push Not at hnone
  have hstep : ∀ k : ℕ, (hk : k ≤ m) →
      (if k = 0 then 1 else 4 ^ k + 1) ≤ (witnessYes f (t ⟨m - k, by omega⟩)).card := by
    intro k
    induction k with
    | zero =>
      intro _
      simpa using hne.card_pos
    | succ k ih =>
      intro hk
      have ihk := ih (by omega)
      let j : Fin m := ⟨m - (k + 1), by omega⟩
      have hj_succ : j.succ = ⟨m - k, by omega⟩ := by
        ext; simp [j]; omega
      have hne_succ : (witnessYes f (t j.succ)).Nonempty := by
        rw [hj_succ]
        exact Finset.card_pos.mp (by
          have : 0 < (if k = 0 then 1 else 4 ^ k + 1) := by split_ifs <;> positivity
          omega)
      have hbad : 3 * (witnessYes f (t j.succ)).card <
          (witnessGap f (t j.castSucc) (t j.succ)).card := by
        have hnot := hnone j
        rw [isLightweightGap_iff] at hnot
        push Not at hnot
        exact hnot hne_succ
      have hsub : witnessYes f (t j.succ) ∪ witnessGap f (t j.castSucc) (t j.succ) ⊆
          witnessYes f (t j.castSucc) := by
        intro y hy
        rw [Finset.mem_union] at hy
        rw [mem_witnessYes_iff]
        rcases hy with hy | hy
        · exact (ht (Fin.castSucc_le_succ j)).trans (mem_witnessYes_iff.mp hy)
        · exact (mem_witnessGap_iff.mp hy).1.le
      have hunion_card : (witnessYes f (t j.succ)).card +
          (witnessGap f (t j.castSucc) (t j.succ)).card ≤
          (witnessYes f (t j.castSucc)).card := by
        rw [← Finset.card_union_of_disjoint
          (disjoint_witnessYes_witnessGap f (t j.castSucc) (t j.succ))]
        exact Finset.card_le_card hsub
      have hcast_eq : (⟨m - (k + 1), by omega⟩ : Fin (m + 1)) = j.castSucc := by
        ext; simp [j]
      rw [hcast_eq]
      rw [hj_succ] at hunion_card hbad
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      by_cases hk0 : k = 0
      · subst hk0
        simp only [↓reduceIte] at ihk
        have : 4 ^ 1 + 1 = 5 := by norm_num
        omega
      · simp only [hk0, ↓reduceIte] at ihk
        have h4 : 4 ^ (k + 1) = 4 * 4 ^ k := by ring
        omega
  have hfinal := hstep m le_rfl
  have hle_univ : (witnessYes f (t ⟨m - m, by omega⟩)).card ≤ Fintype.card W :=
    Finset.card_le_univ _
  have hm0 : m ≠ 0 := by omega
  simp only [hm0, ↓reduceIte] at hfinal
  omega

/-- **Exact `l - 2` subinterval repair for `l ≥ 4`** (`unique_qma.tex:776-799`): for `l ≥ 4` and
any `f : (Fin l → Bool) → ℝ` with a witness achieving `≥ 1 - 1 / l`, there exists
`j ∈ {1, …, l - 2}` such that `(j / l, (j + 1) / l)` is a lightweight-gap interval. -/
theorem exists_lightweight_gap_of_four_le {l : ℕ} (hl : 4 ≤ l) (f : (Fin l → Bool) → ℝ)
    (hne : (witnessYes f (1 - (l : ℝ)⁻¹)).Nonempty) :
    ∃ j : Fin (l - 2),
      IsLightweightGap f (((j : ℕ) + 1 : ℝ) / (l : ℝ)) (((j : ℕ) + 2 : ℝ) / (l : ℝ)) := by
  let t : Fin (l - 2 + 1) → ℝ := fun i => (((i : ℕ) + 1 : ℝ) / (l : ℝ))
  have ht : Monotone t := fun i j hij => by
    dsimp only [t]
    have hlpos : (0 : ℝ) < l := by positivity
    exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.add_le_add_right hij 1) hlpos.le
  have htop : t ⟨l - 2, Nat.lt_succ_self _⟩ = 1 - (l : ℝ)⁻¹ := by
    dsimp only [t]
    have hlpos : (0 : ℝ) < l := by positivity
    have hcast : ((l - 2 : ℕ) : ℝ) = (l : ℝ) - 2 := by
      rw [Nat.cast_sub (by omega : 2 ≤ l)]; norm_num
    rw [hcast]
    field_simp [hlpos.ne']
    ring
  have hcard : Fintype.card (Fin l → Bool) ≤ 4 ^ (l - 2) := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    have h4 : 4 ^ (l - 2) = 2 ^ (2 * (l - 2)) := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
    rw [h4]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  obtain ⟨j, hj⟩ := exists_lightweight_gap_of_partition f (by omega) t ht (htop ▸ hne) hcard
  refine ⟨j, ?_⟩
  simpa [t, Fin.val_castSucc, Fin.val_succ, Nat.cast_add, add_assoc, one_add_one_eq_two] using hj

/-- **Uniform `l + 1` subinterval partition for all `l : ℕ`**: for any `l : ℕ` and any
`f : (Fin l → Bool) → ℝ` with a witness achieving `≥ 1 - 1 / (l + 3)`, there exists
`j : Fin (l + 1)` such that `((j + 1) / (l + 3), (j + 2) / (l + 3))` is a lightweight-gap
interval. -/
theorem exists_lightweight_gap_uniform (l : ℕ) (f : (Fin l → Bool) → ℝ)
    (hne : (witnessYes f (1 - ((l + 3 : ℕ) : ℝ)⁻¹)).Nonempty) :
    ∃ j : Fin (l + 1),
      IsLightweightGap f (((j : ℕ) + 1 : ℝ) / ((l + 3 : ℕ) : ℝ))
        (((j : ℕ) + 2 : ℝ) / ((l + 3 : ℕ) : ℝ)) := by
  let t : Fin (l + 1 + 1) → ℝ := fun i => (((i : ℕ) + 1 : ℝ) / ((l + 3 : ℕ) : ℝ))
  have ht : Monotone t := fun i j hij => by
    dsimp only [t]
    have hpos : (0 : ℝ) < (l + 3 : ℕ) := by positivity
    exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.add_le_add_right hij 1) hpos.le
  have htop : t ⟨l + 1, Nat.lt_succ_self _⟩ = 1 - ((l + 3 : ℕ) : ℝ)⁻¹ := by
    dsimp only [t]
    have hpos : (0 : ℝ) < (l + 3 : ℕ) := by positivity
    push_cast
    field_simp [hpos.ne']
    ring
  have hcard : Fintype.card (Fin l → Bool) ≤ 4 ^ (l + 1) := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    have h4 : 4 ^ (l + 1) = 2 ^ (2 * (l + 1)) := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
    rw [h4]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  obtain ⟨j, hj⟩ := exists_lightweight_gap_of_partition f (Nat.succ_pos l) t ht (htop ▸ hne) hcard
  refine ⟨j, ?_⟩
  simpa [t, Fin.val_castSucc, Fin.val_succ, Nat.cast_add, add_assoc, one_add_one_eq_two] using hj

end LightweightGapPigeonhole

/-! ### Reusable Polynomial-Time Affine Hash Evaluator & Seed Sampler -/

section AffineHashPolyTime

/-- Evaluate whether the `k` affine parity equations over `𝔽₂` specified by `seedBits` (first
`k * l` bits as matrix rows, next `k` bits as offset bits) vanish on bitstring `y` of length `l`. -/
def hashZeroBits (l k : ℕ) (seedBits y : List Bool) : Bool :=
  (List.range k).all fun i =>
    decide (((seedBits.getD (k * l + i) false).toNat +
      (List.range l).countP fun j =>
        seedBits.getD (i * l + j) false && y.getD j false) % 2 = 0)

/-- Parity equivalence between `Bool` addition over `Finset.range n` and `List.countP % 2`. -/
private theorem bool_add_sum_eq_false_iff_mod_two (n : ℕ) (init : Bool) (g : ℕ → Bool) :
    (init + ∑ j ∈ Finset.range n, g j = false) ↔
      (init.toNat + (List.range n).countP g) % 2 = 0 := by
  induction n with
  | zero =>
    cases init <;> simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ← add_assoc, List.range_succ, List.countP_append,
      List.countP_cons, List.countP_nil]
    have hstep : ∀ (a b : Bool) (c : ℕ),
        ((a = false ↔ c % 2 = 0) →
          ((a + b = false) ↔ (c + (if b then 1 else 0)) % 2 = 0)) := by
      intro a b c h
      cases a <;> cases b <;> simp [Bool.add_eq_xor] at h ⊢ <;> omega
    rw [Nat.zero_add]
    have := hstep (init + ∑ j ∈ Finset.range n, g j) (g n)
      (init.toNat + (List.range n).countP g) ih
    simpa only [Nat.add_assoc] using this

/-- Decode a flat bitstring `seedBits` into an affine-hash seed
`(Fin k → BitString l) × BitString k` matching `hashZeroBits`. -/
@[expose] def seedOfBits (l k : ℕ) (seedBits : List Bool) :
    (Fin k → BitString l) × BitString k :=
  (fun i j => seedBits.getD (i.val * l + j.val) false,
   fun i => seedBits.getD (k * l + i.val) false)

/-- `hashZeroBits l k seedBits (List.ofFn y)` is `true` iff
`LinearHash.affineHash (seedOfBits l k seedBits) y = 0`. -/
theorem hashZeroBits_ofFn_eq_decide (l k : ℕ) (seedBits : List Bool) (y : BitString l) :
    hashZeroBits l k seedBits (List.ofFn y) =
      decide (LinearHash.affineHash (seedOfBits l k seedBits) y = 0) := by
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  simp only [hashZeroBits, List.all_eq_true, List.mem_range, decide_eq_true_eq]
  constructor
  · intro h
    funext i
    have hi := (bool_add_sum_eq_false_iff_mod_two l (seedBits.getD (k * l + i.val) false)
      (fun j => seedBits.getD (i.val * l + j) false && (List.ofFn y).getD j false)).mpr
      (h i.val i.isLt)
    have hsum : ∑ j ∈ Finset.range l,
        (seedBits.getD (i.val * l + j) false && (List.ofFn y).getD j false) =
        ∑ j : Fin l, seedBits.getD (i.val * l + j.val) false * y j := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [List.getD_ofFn_of_lt _ j.isLt]
      rfl
    rw [hsum] at hi
    change (∑ j : Fin l, seedBits.getD (i.val * l + j.val) false * y j) +
      seedBits.getD (k * l + i.val) false = false
    rw [add_comm]
    exact hi
  · intro h i hi
    have h0 := congrFun h ⟨i, hi⟩
    apply (bool_add_sum_eq_false_iff_mod_two l (seedBits.getD (k * l + i) false)
      (fun j => seedBits.getD (i * l + j) false && (List.ofFn y).getD j false)).mp
    have hsum : ∑ j ∈ Finset.range l,
        (seedBits.getD (i * l + j) false && (List.ofFn y).getD j false) =
        ∑ j : Fin l, seedBits.getD (i * l + j.val) false * y j := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [List.getD_ofFn_of_lt _ j.isLt]
      rfl
    rw [hsum, add_comm]
    exact h0

/-- `seedOfBits l k ∘ List.ofFn` is a bijection between `Fin (k * l + k) → Bool` and
`(Fin k → BitString l) × BitString k`. -/
def seedEquiv (l k : ℕ) : (Fin (k * l + k) → Bool) ≃ ((Fin k → BitString l) × BitString k) where
  toFun v := seedOfBits l k (List.ofFn v)
  invFun s := fun idx =>
    if h : idx.val < k * l then
      have hk : 0 < k := by
        by_contra hk0
        simp [Nat.eq_zero_of_not_pos hk0] at h
      have hl : 0 < l := by
        by_contra hl0
        simp [Nat.eq_zero_of_not_pos hl0] at h
      s.1 ⟨idx.val / l, (Nat.div_lt_iff_lt_mul hl).mpr h⟩ ⟨idx.val % l, Nat.mod_lt _ hl⟩
    else
      s.2 ⟨idx.val - k * l, by omega⟩
  left_inv v := by
    funext idx
    dsimp only [seedOfBits]
    by_cases h : idx.val < k * l
    · rw [dite_eq_left h]
      have hl : 0 < l := by
        by_contra hl0
        simp [Nat.eq_zero_of_not_pos hl0] at h
      have hidx : idx.val / l * l + idx.val % l = idx.val := by
        rw [Nat.mul_comm, Nat.div_add_mod]
      have hlt : idx.val / l * l + idx.val % l < k * l + k := by omega
      rw [List.getD_ofFn_of_lt _ hlt]
      congr 1
      exact Fin.ext hidx
    · rw [dite_eq_right h]
      have hidx : k * l + (idx.val - k * l) = idx.val := by omega
      have hlt : k * l + (idx.val - k * l) < k * l + k := by omega
      rw [List.getD_ofFn_of_lt _ hlt]
      congr 1
      exact Fin.ext hidx
  right_inv s := by
    ext i j
    · dsimp only [seedOfBits]
      have hlt1 : i.val * l + j.val < k * l := by
        have hi : i.val + 1 ≤ k := i.isLt
        have : (i.val + 1) * l ≤ k * l := Nat.mul_le_mul_right l hi
        rw [Nat.add_mul, Nat.one_mul] at this
        omega
      have hlt : i.val * l + j.val < k * l + k := by omega
      rw [List.getD_ofFn_of_lt _ hlt, dite_eq_left hlt1]
      have hl : 0 < l := Nat.pos_of_ne_zero (by omega)
      have hdiv : (i.val * l + j.val) / l = i.val := by
        rw [Nat.mul_comm, Nat.mul_add_div hl, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
      have hmod : (i.val * l + j.val) % l = j.val := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
      have hi' : (⟨(i.val * l + j.val) / l, (Nat.div_lt_iff_lt_mul hl).mpr hlt1⟩ : Fin k) = i :=
        Fin.ext hdiv
      have hj' : (⟨(i.val * l + j.val) % l, Nat.mod_lt _ hl⟩ : Fin l) = j := Fin.ext hmod
      rw [hi', hj']
    · dsimp only [seedOfBits]
      have hlt : k * l + i.val < k * l + k := by omega
      have hnot : ¬ (k * l + i.val < k * l) := by omega
      rw [List.getD_ofFn_of_lt _ hlt, dite_eq_right hnot]
      have hi' : (⟨k * l + i.val - k * l, by omega⟩ : Fin k) = i :=
        Fin.ext (Nat.add_sub_cancel_left (k * l) i.val)
      rw [hi']

/-- Probability under `BitString.sampleList (k * l + k)` that `seedOfBits l k w` satisfies a
predicate `P` equals the `Finset.dens` of `P` over affine hash seeds. -/
theorem toOuterMeasure_sampleList_seedOfBits (l k : ℕ)
    (P : ((Fin k → BitString l) × BitString k) → Prop) [DecidablePred P] :
    ((ProbComp.eval (BitString.sampleList (k * l + k))).toOuterMeasure
      {w | P (seedOfBits l k w)}).toReal =
      (Finset.dens (Finset.univ.filter P) : ℝ) := by
  rw [BitString.eval_sampleList, BitString.uniformList, PMF.toOuterMeasure_map_apply]
  have hpre : List.ofFn ⁻¹' {w | P (seedOfBits l k w)} =
      {v : Fin (k * l + k) → Bool | P (seedEquiv l k v)} := rfl
  rw [hpre]
  have hmeas : ((PMF.uniformOfFintype (Fin (k * l + k) → Bool)).toOuterMeasure
      {v | P (seedEquiv l k v)}).toReal =
      (Finset.dens (Finset.univ.filter fun v => P (seedEquiv l k v)) : ℝ) := by
    rw [PMF.toOuterMeasure_apply, tsum_fintype]
    have hsum : (∑ v : Fin (k * l + k) → Bool,
        Set.indicator {v | P (seedEquiv l k v)}
          (PMF.uniformOfFintype (Fin (k * l + k) → Bool)) v) =
        ((Finset.univ.filter fun v => P (seedEquiv l k v)).card : ENNReal) /
          (Fintype.card (Fin (k * l + k) → Bool) : ENNReal) := by
      simp only [Set.indicator, Set.mem_ofPred_eq, PMF.uniformOfFintype_apply,
        ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
    rw [hsum, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
      Finset.dens_eq_card_div_card, NNRat.cast_div, NNRat.cast_natCast, NNRat.cast_natCast]
  rw [hmeas]
  have heq := Fintype.dens_filter_comp_equiv (seedEquiv l k) P
  exact_mod_cast heq

/-- Parity test `n % 2 == 0` on a unary natural number is computable in polynomial time. -/
theorem computableInPolyTime_isEven :
    ComputableInPolyTime (fun n : ℕ => decide (n % 2 = 0)) encUnary encBool := by
  have heq : (fun n : ℕ => Bool.not^[n] true) = fun n : ℕ => decide (n % 2 = 0) := by
    funext n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      by_cases h : n % 2 = 0 <;> simp [h] <;> omega
  have hiter : ComputableInPolyTime (fun n : ℕ => Bool.not^[n] true) encUnary encBool :=
    ComputableInPolyTime.iterate_of_bounded_growth (growth := 0)
      .id' (.const true) .bool_not (fun b => by cases b <;> simp [encBool_apply])
  rwa [heq] at hiter

/-- `hashZeroBits` is computable in polynomial time when `l` and `k` are given in unary. -/
@[fun_prop]
theorem computableInPolyTime_hashZeroBits :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × (List Bool × List Bool) =>
      hashZeroBits p.1.1 p.1.2 p.2.1 p.2.2)
      (encPair (encPair encUnary encUnary) (encPair encBits encBits)) encBool := by
  let encP := encPair (encPair encUnary encUnary) (encPair encBits encBits)
  have htest : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × (List Bool × List Bool)) × ℕ =>
        decide (((q.1.2.1.getD (q.1.1.2 * q.1.1.1 + q.2) false).toNat +
          (List.range q.1.1.1).countP fun j =>
            q.1.2.1.getD (q.2 * q.1.1.1 + j) false && q.1.2.2.getD j false) % 2 = 0))
      (encPair encP encUnary) encBool := by
    have hsum : ComputableInPolyTime
        (fun q : ((ℕ × ℕ) × (List Bool × List Bool)) × ℕ =>
          (q.1.2.1.getD (q.1.1.2 * q.1.1.1 + q.2) false).toNat +
            (List.range q.1.1.1).countP fun j =>
              q.1.2.1.getD (q.2 * q.1.1.1 + j) false && q.1.2.2.getD j false)
        (encPair encP encUnary) encUnary := by
      dsimp only [encP]
      fun_prop
    exact computableInPolyTime_isEven.comp' hsum
  have hlist : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × (List Bool × List Bool) => List.range p.1.2)
      encP (encList encUnary) := by
    dsimp only [encP]; fun_prop
  exact ComputableInPolyTime.allWith htest .id' hlist

end AffineHashPolyTime

/-! ### Section 3: `TNPP`, `UNPPP`, Lemma `le:completeness_and_soundness`, and `NP =_R UP` -/

section ClassicalValiantVazirani

/-- An instance `⟨V, x, l, t⟩` of `TNPP` / `UNPPP` (`unique_qma.tex:520-532`): machine description
`V`, input bitstring `x`, unary witness length `l`, and unary step bound `t`. -/
abbrev TNPPInst := Desc × List Bool × ℕ × ℕ

/-- Encoding of `TNPP` / `UNPPP` instances with `l` and `t` in unary. -/
def encTNPP : TNPPInst ↪ List Bool :=
  encPair eDesc (encPair encBits (encPair encUnary encUnary))

/-- Whether the universal simulation of `I = ⟨V, x, l, t⟩` accepts witness `y` within `t` steps. -/
noncomputable def tnppAccepts (I : TNPPInst) (y : List Bool) : Bool :=
  decide (universal (I.1, (encPair encBits encBits (I.2.1, y)).map eBit, I.2.2.2) =
    ([eBit true], true))

/-- `tnppAccepts` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_tnppAccepts :
    ComputableInPolyTime (fun p : TNPPInst × List Bool => tnppAccepts p.1 p.2)
      (encPair encTNPP encBits) encBool := by
  unfold tnppAccepts encTNPP
  have h1 : ComputableInPolyTime
      (fun p : TNPPInst × List Bool =>
        (p.1.1, (encPair encBits encBits (p.1.2.1, p.2)).map eBit, p.1.2.2.2))
      (encPair (encPair eDesc (encPair encBits (encPair encUnary encUnary))) encBits) eInUnary := by
    have hpair : ComputableInPolyTime
        (fun p : TNPPInst × List Bool => encPair encBits encBits (p.1.2.1, p.2))
        (encPair (encPair eDesc (encPair encBits (encPair encUnary encUnary))) encBits)
        encBits := by
      have hfst : ComputableInPolyTime (fun p : TNPPInst × List Bool => p.1.2.1)
          (encPair (encPair eDesc (encPair encBits (encPair encUnary encUnary))) encBits) encBits :=
        by fun_prop
      have hsnd : ComputableInPolyTime (fun p : TNPPInst × List Bool => p.2)
          (encPair (encPair eDesc (encPair encBits (encPair encUnary encUnary))) encBits) encBits :=
        by fun_prop
      exact (ComputableInPolyTime.bitsFrame encBits |>.comp hfst).bitsAppend hsnd
    have hmap : ComputableInPolyTime
        (fun p : TNPPInst × List Bool => (encPair encBits encBits (p.1.2.1, p.2)).map eBit)
        (encPair (encPair eDesc (encPair encBits (encPair encUnary encUnary))) encBits)
        (encList encUnary) := computableInPolyTime_map_eBit.comp hpair
    fun_prop
  have h2 : ComputableInPolyTime
      (fun r : List ℕ × Bool => decide (r = ([eBit true], true))) eOut encBool := by
    have heq : ComputableInPolyTime
        (fun r : List ℕ × Bool => decide (r.1 = [eBit true]) && r.2) eOut encBool := by
      fun_prop
    have hfun : (fun r : List ℕ × Bool => decide (r.1 = [eBit true]) && r.2) =
        fun r => decide (r = ([eBit true], true)) := by
      funext ⟨out, b⟩
      cases b <;> simp
    rwa [hfun] at heq
  exact h2.comp' (computableInPolyTime_universal.comp' h1)

attribute [local irreducible] encTNPP tnppAccepts

/-- The **Trivial NP Promise Problem** `TNPP` (`unique_qma.tex:520-526`). -/
noncomputable def TNPP : PromiseProblem TNPPInst where
  yes := {I | ∃ y : Fin I.2.2.1 → Bool, tnppAccepts I (List.ofFn y) = true}
  no := {I | ∀ y : Fin I.2.2.1 → Bool, tnppAccepts I (List.ofFn y) = false}
  disjoint := by
    rw [Set.disjoint_left]
    rintro I ⟨y, hy⟩ hno
    rw [hno y] at hy
    cases hy

/-- The **Unique NP Promise Problem** `UNPPP` (`unique_qma.tex:528-532`). -/
noncomputable def UNPPP : PromiseProblem TNPPInst where
  yes := {I | #{y : Fin I.2.2.1 → Bool | tnppAccepts I (List.ofFn y) = true} = 1}
  no := {I | ∀ y : Fin I.2.2.1 → Bool, tnppAccepts I (List.ofFn y) = false}
  disjoint := by
    rw [Set.disjoint_left]
    intro I hyes hno
    change #{y : Fin I.2.2.1 → Bool | tnppAccepts I (List.ofFn y) = true} = 1 at hyes
    have hcard : #{y : Fin I.2.2.1 → Bool | tnppAccepts I (List.ofFn y) = true} = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro y _
      simp [hno y]
    rw [hcard] at hyes
    exact Nat.zero_ne_one hyes

/-- Witness length `I.2.2.1` is at most `(encTNPP I).length`. -/
private theorem witnessLen_le_length_encTNPP (I : TNPPInst) :
    I.2.2.1 ≤ (encTNPP I).length := by
  simp only [encTNPP, length_encPair, encUnary_apply, List.length_replicate]
  omega

/-- `UNPPP ∈ PromiseUP` (`unique_qma.tex:528-532`). -/
theorem UNPPP_mem_PromiseUP : UNPPP ∈ PromiseUP encTNPP := by
  -- Use exact polynomial `p = Polynomial.X` and require trailing padding bits to be `false` so
  -- each witness `y : Fin I.2.2.1 → Bool` corresponds to a unique padded string of length
  -- `(encTNPP I).length`.
  let Vpad : TNPPInst × List Bool → Bool := fun p =>
    (p.2.drop p.1.2.2.1).all (!·) && tnppAccepts p.1 (p.2.take p.1.2.2.1)
  have hVpad : ComputableInPolyTime Vpad (encPair encTNPP encBits) encBool := by
    have hlen : ComputableInPolyTime (fun p : TNPPInst × List Bool => p.1.2.2.1)
        (encPair encTNPP encBits) encUnary := by
      unfold encTNPP; fun_prop
    have hdrop : ComputableInPolyTime (fun p : TNPPInst × List Bool => p.2.drop p.1.2.2.1)
        (encPair encTNPP encBits) encBits := by fun_prop
    have hall : ComputableInPolyTime
        (fun p : TNPPInst × List Bool => (p.2.drop p.1.2.2.1).all (!·))
        (encPair encTNPP encBits) encBool := by
      have h1 : ComputableInPolyTime (fun bs : List Bool => bs.all (!·)) encBits encBool := by
        refine ComputableInPolyTime.bitsAllWithInput (input := encBits)
          (list := fun bs : List Bool => bs) (test := fun _ b => !b)
          ComputableInPolyTime.id' (by fun_prop)
      exact h1.comp' hdrop
    have htake : ComputableInPolyTime (fun p : TNPPInst × List Bool => p.2.take p.1.2.2.1)
        (encPair encTNPP encBits) encBits := by fun_prop
    have hacc : ComputableInPolyTime
        (fun p : TNPPInst × List Bool => tnppAccepts p.1 (p.2.take p.1.2.2.1))
        (encPair encTNPP encBits) encBool :=
      computableInPolyTime_tnppAccepts.comp'
        ((ComputableInPolyTime.fst encTNPP encBits).prod htake)
    exact ComputableInPolyTime.bool_and' hall hacc
  refine ⟨Polynomial.X, Vpad, hVpad, fun I hI => ?_, fun I hI => ?_⟩
  · have hle := witnessLen_le_length_encTNPP I
    have hbij : acceptCount Vpad I ((Polynomial.X).eval (encTNPP I).length) =
        #{y : Fin I.2.2.1 → Bool | tnppAccepts I (List.ofFn y) = true} := by
      rw [Polynomial.eval_X]
      unfold acceptCount
      refine Finset.card_nbij'
        (fun w i => w ⟨i.val, lt_of_lt_of_le i.isLt hle⟩)
        (fun y i => if h : i.val < I.2.2.1 then y ⟨i.val, h⟩ else false)
        (fun w hw => ?_) (fun y hy => ?_) (fun w hw => ?_) (fun y _ => ?_)
      · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, Vpad,
          Bool.and_eq_true] at hw ⊢
        have htake : (List.ofFn w).take I.2.2.1 =
            List.ofFn (fun i : Fin I.2.2.1 => w ⟨i.val, lt_of_lt_of_le i.isLt hle⟩) := by
          refine List.ext_getElem (by simp [hle]) fun i _ _ => by simp
        rw [htake] at hw
        exact hw.2
      · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, Vpad,
          Bool.and_eq_true] at hy ⊢
        have htake : (List.ofFn fun i : Fin (encTNPP I).length =>
            if h : i.val < I.2.2.1 then y ⟨i.val, h⟩ else false).take I.2.2.1 = List.ofFn y := by
          refine List.ext_getElem (by simp [hle]) fun i _ hi' => ?_
          have hlt : i < I.2.2.1 := by simpa using hi'
          simp [hlt]
        have hdrop : ((List.ofFn fun i : Fin (encTNPP I).length =>
            if h : i.val < I.2.2.1 then y ⟨i.val, h⟩ else false).drop I.2.2.1).all (!·) = true := by
          rw [List.all_eq_true]
          intro b hb
          rw [List.mem_iff_getElem] at hb
          obtain ⟨j, hj, rfl⟩ := hb
          simp only [List.getElem_drop, List.getElem_ofFn,
            show ¬ (I.2.2.1 + j < I.2.2.1) by omega, ↓reduceDIte, Bool.not_false]
        exact ⟨hdrop, htake ▸ hy⟩
      · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, Vpad,
          Bool.and_eq_true] at hw
        funext i
        dsimp only
        split_ifs with hi
        · rfl
        · have hall := List.all_eq_true.mp hw.1
          have hmem : w i ∈ (List.ofFn w).drop I.2.2.1 := by
            rw [List.mem_iff_getElem]
            refine ⟨i.val - I.2.2.1, by simp; omega, ?_⟩
            simp [show I.2.2.1 + (i.val - I.2.2.1) = i.val by omega]
          simpa using hall (w i) hmem
      · funext i
        simp [i.isLt]
    rw [hbij]
    exact hI
  · rw [Polynomial.eval_X, acceptCount_eq_zero_iff]
    intro w
    have hle := witnessLen_le_length_encTNPP I
    have htake : (List.ofFn w).take I.2.2.1 =
        List.ofFn (fun i : Fin I.2.2.1 => w ⟨i.val, lt_of_lt_of_le i.isLt hle⟩) :=
      List.ext_getElem (by simp [hle]) fun i _ _ => by simp
    dsimp only [Vpad]
    rw [htake, hI, Bool.and_false]

/-- `TNPP` is in `PromiseNP`. -/
theorem TNPP_mem_PromiseNP : TNPP ∈ PromiseNP encTNPP := by
  let Vpad : TNPPInst × List Bool → Bool := fun p =>
    (p.2.drop p.1.2.2.1).all (!·) && tnppAccepts p.1 (p.2.take p.1.2.2.1)
  have hVpad : ComputableInPolyTime Vpad (encPair encTNPP encBits) encBool := by
    have hlen : ComputableInPolyTime (fun p : TNPPInst × List Bool => p.1.2.2.1)
        (encPair encTNPP encBits) encUnary := by unfold encTNPP; fun_prop
    have hdrop : ComputableInPolyTime (fun p : TNPPInst × List Bool => p.2.drop p.1.2.2.1)
        (encPair encTNPP encBits) encBits := by fun_prop
    have hall : ComputableInPolyTime
        (fun p : TNPPInst × List Bool => (p.2.drop p.1.2.2.1).all (!·))
        (encPair encTNPP encBits) encBool := by
      have h1 : ComputableInPolyTime (fun bs : List Bool => bs.all (!·)) encBits encBool :=
        ComputableInPolyTime.bitsAllWithInput (input := encBits)
          (list := fun bs : List Bool => bs) (test := fun _ b => !b)
          ComputableInPolyTime.id' (by fun_prop)
      exact h1.comp hdrop
    have htake : ComputableInPolyTime (fun p : TNPPInst × List Bool => p.2.take p.1.2.2.1)
        (encPair encTNPP encBits) encBits := by fun_prop
    have hacc : ComputableInPolyTime
        (fun p : TNPPInst × List Bool => tnppAccepts p.1 (p.2.take p.1.2.2.1))
        (encPair encTNPP encBits) encBool :=
      computableInPolyTime_tnppAccepts.comp'
        ((ComputableInPolyTime.fst encTNPP encBits).prod htake)
    exact ComputableInPolyTime.bool_and' hall hacc
  refine mem_PromiseNP_iff.mpr ⟨Polynomial.X, Vpad, hVpad, fun I hI => ?_, fun I hI w hw => ?_⟩
  · obtain ⟨y, hy⟩ := hI
    have hle := witnessLen_le_length_encTNPP I
    let w : List Bool := List.ofFn fun i : Fin (encTNPP I).length =>
      if h : i.val < I.2.2.1 then y ⟨i.val, h⟩ else false
    refine ⟨w, by simp [w], ?_⟩
    have htake : w.take I.2.2.1 = List.ofFn y := by
      refine List.ext_getElem (by simp [w, hle]) fun i _ hi' => ?_
      have hlt : i < I.2.2.1 := by simpa using hi'
      simp [w, hlt]
    have hdrop : (w.drop I.2.2.1).all (!·) = true := by
      rw [List.all_eq_true]
      intro b hb
      rw [List.mem_iff_getElem] at hb
      obtain ⟨j, hj, rfl⟩ := hb
      simp [w, show ¬ (I.2.2.1 + j < I.2.2.1) by omega]
    simp [Vpad, htake, hdrop, hy]
  · have hle := witnessLen_le_length_encTNPP I
    have hwlen : w.length = (encTNPP I).length := by simpa using hw
    have htake : w.take I.2.2.1 =
        List.ofFn (fun i : Fin I.2.2.1 => w[i.val]'(by omega)) :=
      List.ext_getElem (by simp [hwlen, hle]) fun i _ _ => by simp
    dsimp only [Vpad]
    rw [htake, hI, Bool.and_false]

/-- **`TNPP` is complete for `PromiseNP`** (`unique_qma.tex:527`). -/
theorem TNPP_complete : PromiseComplete PromiseNP encTNPP TNPP := by
  refine ⟨TNPP_mem_PromiseNP, fun {α} encA X hX => ?_⟩
  obtain ⟨p, V, hV, hyes, hno⟩ := mem_PromiseNP_iff.mp hX
  obtain ⟨dV, c, d, hsimV⟩ := polyTime_exists_desc_bool hV
  let f : α → TNPPInst := fun a =>
    (dV, encA a, p.eval (encA a).length,
      c * (2 * (encA a).length + 1 + p.eval (encA a).length + 1) ^ d)
  have hf : ComputableInPolyTime f encA encTNPP := by
    have henc : ComputableInPolyTime (fun a => encA a) encA encBits := .of_eq fun _ => rfl
    have hp : ComputableInPolyTime (fun a => p.eval (encA a).length) encA encUnary :=
      (ComputableInPolyTime.unary_eval p).comp (ComputableInPolyTime.encoding_length encA)
    unfold f encTNPP
    fun_prop
  have hsim (a : α) (y : Fin (p.eval (encA a).length) → Bool) :
      tnppAccepts (f a) (List.ofFn y) = V (a, List.ofFn y) := by
    have hlen : (encPair encA encBits (a, List.ofFn y)).length =
        2 * (encA a).length + 1 + p.eval (encA a).length := by
      simp
    have henc_eq : encPair encBits encBits ((f a).2.1, List.ofFn y) =
        encPair encA encBits (a, List.ofFn y) := rfl
    unfold tnppAccepts
    rw [henc_eq]
    simpa only [f, hlen] using hsimV (a, List.ofFn y)
  refine ⟨f, hf, fun a ha => ?_, fun a ha => ?_⟩
  · obtain ⟨w, hwlen, hwacc⟩ := hyes a ha
    let y : Fin (p.eval (encA a).length) → Bool := fun i => w[i.val]'(by omega)
    have hof : List.ofFn y = w := List.ext_getElem (by simp [hwlen]) fun i _ _ => by simp [y]
    exact ⟨y, by rw [hsim, hof, hwacc]⟩
  · intro y
    rw [hsim]
    exact hno a ha (List.ofFn y) (by simp [f])

/-- Combined universal-TM + affine-hash predicate used in the `R`-restriction of `TNPP`. -/
private noncomputable def tnppHashCheck (p : (TNPPInst × ℕ × List Bool) × List Bool) : Bool :=
  hashZeroBits p.1.1.2.2.1 p.1.2.1 p.1.2.2 p.2 && tnppAccepts p.1.1 p.2

private theorem computableInPolyTime_tnppHashCheck :
    ComputableInPolyTime tnppHashCheck
      (encPair (encPair encTNPP (encPair encUnary encBits)) encBits) encBool := by
  have h1 : ComputableInPolyTime
      (fun p : (TNPPInst × ℕ × List Bool) × List Bool =>
        hashZeroBits p.1.1.2.2.1 p.1.2.1 p.1.2.2 p.2)
      (encPair (encPair encTNPP (encPair encUnary encBits)) encBits) encBool := by
    have harg : ComputableInPolyTime
        (fun p : (TNPPInst × ℕ × List Bool) × List Bool =>
          ((p.1.1.2.2.1, p.1.2.1), (p.1.2.2, p.2)))
        (encPair (encPair encTNPP (encPair encUnary encBits)) encBits)
        (encPair (encPair encUnary encUnary) (encPair encBits encBits)) := by
      unfold encTNPP; fun_prop
    exact computableInPolyTime_hashZeroBits.comp' harg
  have h2 : ComputableInPolyTime
      (fun p : (TNPPInst × ℕ × List Bool) × List Bool => tnppAccepts p.1.1 p.2)
      (encPair (encPair encTNPP (encPair encUnary encBits)) encBits) encBool := by
    have harg : ComputableInPolyTime
        (fun p : (TNPPInst × ℕ × List Bool) × List Bool => (p.1.1, p.2))
        (encPair (encPair encTNPP (encPair encUnary encBits)) encBits)
        (encPair encTNPP encBits) := by fun_prop
    exact computableInPolyTime_tnppAccepts.comp' harg
  exact ComputableInPolyTime.bool_and' h1 h2

/-- **Lemma `le:completeness_and_soundness`** (`unique_qma.tex:571-574, 646-661`): `TNPP` reduces
to `UNPPP` via a one-sided randomized polynomial-time reduction (`TNPP ≤_R UNPPP`). -/
theorem TNPP_polyRPReducible_UNPPP : PolyRPReducible encTNPP encTNPP TNPP UNPPP := by
  obtain ⟨dCheck, c, d, hsimChk⟩ := polyTime_exists_desc_bool computableInPolyTime_tnppHashCheck
  let encParam : TNPPInst × ℕ × List Bool ↪ List Bool :=
    encPair encTNPP (encPair encUnary encBits)
  let mkInst (I : TNPPInst) (k : ℕ) (seedBits : List Bool) : TNPPInst :=
    let x' := encParam (I, k, seedBits)
    (dCheck, x', I.2.2.1, c * (2 * x'.length + 1 + I.2.2.1 + 1) ^ d)
  have hmk_poly : ComputableInPolyTime
      (fun p : (TNPPInst × ℕ) × List Bool => mkInst p.1.1 p.1.2 p.2)
      (encPair (encPair encTNPP encUnary) encBits) encTNPP := by
    have hx' : ComputableInPolyTime
        (fun p : (TNPPInst × ℕ) × List Bool => encParam (p.1.1, p.1.2, p.2))
        (encPair (encPair encTNPP encUnary) encBits) encBits := by
      have harg : ComputableInPolyTime
          (fun p : (TNPPInst × ℕ) × List Bool => (p.1.1, p.1.2, p.2))
          (encPair (encPair encTNPP encUnary) encBits) encParam := by
        unfold encParam; fun_prop
      exact harg.encoding_comp
    have hdConst : ComputableInPolyTime
        (fun _ : (TNPPInst × ℕ) × List Bool => dCheck)
        (encPair (encPair encTNPP encUnary) encBits) eDesc := ComputableInPolyTime.const dCheck
    have hl : ComputableInPolyTime
        (fun p : (TNPPInst × ℕ) × List Bool => p.1.1.2.2.1)
        (encPair (encPair encTNPP encUnary) encBits) encUnary := by
      unfold encTNPP; fun_prop
    have ht : ComputableInPolyTime
        (fun p : (TNPPInst × ℕ) × List Bool =>
          c * (2 * (encParam (p.1.1, p.1.2, p.2)).length + 1 + p.1.1.2.2.1 + 1) ^ d)
        (encPair (encPair encTNPP encUnary) encBits) encUnary := by
      have hxlen : ComputableInPolyTime
          (fun p : (TNPPInst × ℕ) × List Bool => (encParam (p.1.1, p.1.2, p.2)).length)
          (encPair (encPair encTNPP encUnary) encBits) encUnary :=
        (ComputableInPolyTime.encoding_length encBits).comp' hx'
      have hbase : ComputableInPolyTime
          (fun p : (TNPPInst × ℕ) × List Bool =>
            2 * (encParam (p.1.1, p.1.2, p.2)).length + 1 + p.1.1.2.2.1 + 1)
          (encPair (encPair encTNPP encUnary) encBits) encUnary :=
        (((ComputableInPolyTime.unary_mul' (.const 2) hxlen).unary_add' (.const 1)).unary_add'
          hl).unary_add' (.const 1)
      exact ComputableInPolyTime.unary_mul' (.const c)
        ((ComputableInPolyTime.unary_pow d).comp' hbase)
    conv => arg 3; unfold encTNPP
    exact hdConst.prod (hx'.prod (hl.prod ht))
  have hsim (I : TNPPInst) (k : ℕ) (seedBits : List Bool) (y : Fin I.2.2.1 → Bool) :
      tnppAccepts (mkInst I k seedBits) (List.ofFn y) =
        (decide (LinearHash.affineHash (seedOfBits I.2.2.1 k seedBits) y = 0) &&
          tnppAccepts I (List.ofFn y)) := by
    let x' := encParam (I, k, seedBits)
    have hlen : (encPair encParam encBits ((I, k, seedBits), List.ofFn y)).length =
        2 * x'.length + 1 + I.2.2.1 := by
      simp [x']
    have henc_eq : encPair encBits encBits ((mkInst I k seedBits).2.1, List.ofFn y) =
        encPair encParam encBits ((I, k, seedBits), List.ofFn y) := rfl
    conv_lhs => unfold tnppAccepts
    rw [henc_eq]
    have hval : decide (universal (dCheck,
        (encPair encParam encBits ((I, k, seedBits), List.ofFn y)).map eBit,
        (mkInst I k seedBits).2.2.2) = ([eBit true], true)) =
        tnppHashCheck ((I, k, seedBits), List.ofFn y) := by
      simpa only [mkInst, x', hlen, encParam] using hsimChk ((I, k, seedBits), List.ofFn y)
    rw [hval]
    simp only [tnppHashCheck, hashZeroBits_ofFn_eq_decide]
  let R : TNPPInst → ProbComp TNPPInst := fun I => do
    let k ← ProbComp.sampleDyadicIndex (I.2.2.1 + 2)
    let seedBits ← BitString.sampleList (k * I.2.2.1 + k)
    return mkInst I k seedBits
  have hR : IsPPTOn encTNPP encTNPP R := by
    have hk : IsPPTOn encTNPP encUnary (fun I => ProbComp.sampleDyadicIndex (I.2.2.1 + 2)) :=
      isPPTOn_sampleDyadicIndex (by unfold encTNPP; fun_prop)
    have hstep : IsPPTOn (encPair encTNPP encUnary) encTNPP
        (fun p : TNPPInst × ℕ =>
          (fun w => mkInst p.1 p.2 w) <$> BitString.sampleList (p.2 * p.1.2.2.1 + p.2)) :=
      IsPPTOn.of_seeded (by unfold encTNPP; fun_prop) hmk_poly
    simpa only [R, bind_pure_comp] using hk.bind_with hstep
  -- Success probability polynomial: `p(n) = 12 * (n + 3)`.
  let poly : Polynomial ℕ := Polynomial.C 12 * (Polynomial.X + Polynomial.C 3)
  refine polyRPReducible_iff.mpr ⟨poly, R, fun n => ?_, hR, ?_, ?_⟩
  · simp [poly]
  · intro I hIno J hJ
    simp only [R] at hJ
    supp_cases hJ with ⟨k, _, hJ⟩
    obtain ⟨seedBits, _, rfl⟩ := hJ
    intro y
    rw [hsim, hIno y, Bool.and_false]
  · intro I hIyes
    let l := I.2.2.1
    let S : Finset (BitString l) := Finset.univ.filter fun y => tnppAccepts I (List.ofFn y) = true
    have hSne : S.Nonempty := by
      obtain ⟨y, hy⟩ := hIyes
      exact ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy⟩⟩
    let k₀ : ℕ := Nat.log 2 S.card + 2
    have hS_le : S.card ≤ 2 ^ l := by
      calc S.card ≤ Fintype.card (BitString l) := Finset.card_le_univ _
        _ = 2 ^ l := by simp [BitString]
    have hk₀_le : k₀ ≤ l + 2 := by
      have hlog : Nat.log 2 S.card ≤ l := by
        calc Nat.log 2 S.card ≤ Nat.log 2 (2 ^ l) := Nat.log_mono_right hS_le
          _ = l := Nat.log_pow (by norm_num) l
      omega
    have hk₀_lt : k₀ < dyadicSize (l + 2) := lt_of_le_of_lt hk₀_le (lt_dyadicSize (l + 2))
    have hcard_lo : 2 ^ k₀ ≤ 4 * S.card := by
      have hpow := Nat.pow_log_le_self 2 hSne.card_pos.ne'
      have h4 : 2 ^ k₀ = 4 * 2 ^ Nat.log 2 S.card := by
        dsimp only [k₀]; ring
      rw [h4]
      exact Nat.mul_le_mul_left 4 hpow
    have hcard_hi : 2 * S.card ≤ 2 ^ k₀ := by
      have hlt := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) S.card
      have h2 : 2 ^ k₀ = 2 * 2 ^ (Nat.log 2 S.card + 1) := by
        dsimp only [k₀]; ring
      rw [h2]
      exact Nat.mul_le_mul_left 2 hlt.le
    have hinner : (3 / 16 : ℝ) ≤
        ((ProbComp.eval (do
          let seedBits ← BitString.sampleList (k₀ * l + k₀)
          return mkInst I k₀ seedBits)).toOuterMeasure UNPPP.yes).toReal := by
      rw [bind_pure_comp, ProbComp.eval_map, PMF.toOuterMeasure_map_apply]
      have hset : (fun seedBits => mkInst I k₀ seedBits) ⁻¹' UNPPP.yes =
          {seedBits | #{y ∈ S | LinearHash.affineHash (seedOfBits l k₀ seedBits) y = 0} = 1} := by
        ext seedBits
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, UNPPP, hsim]
        refine Eq.to_iff (congrArg (· = 1) (congrArg Finset.card ?_))
        ext y
        simp [S, and_comm, l]
      rw [hset, toOuterMeasure_sampleList_seedOfBits l k₀
        (fun s => #{y ∈ S | LinearHash.affineHash s y = 0} = 1)]
      have hcardY : Fintype.card (BitString k₀) = 2 ^ k₀ := by simp [BitString]
      exact valiant_vazirani_hash_three_sixteenths
        (LinearHash.isPairwiseIndependentHash_affineHash k₀ l) 0
        (hcardY.symm ▸ hcard_lo) (hcardY.symm ▸ hcard_hi)
    have hk₀_prob : ((dyadicSize (l + 2) : ℝ))⁻¹ ≤
        ((ProbComp.eval (ProbComp.sampleDyadicIndex (l + 2))).toOuterMeasure {k₀}).toReal := by
      rw [ProbComp.eval_sampleDyadicIndex, PMF.toOuterMeasure_map_apply]
      have hpre : Fin.val ⁻¹' ({k₀} : Set ℕ) = {⟨k₀, hk₀_lt⟩} := by
        ext x; simp [Fin.ext_iff]
      rw [hpre, PMF.toOuterMeasure_apply_singleton, PMF.uniformOfFintype_apply, Fintype.card_fin,
        ENNReal.toReal_inv, ENNReal.toReal_natCast]
    have hbind := PMF.toOuterMeasure_bind_ge_mul
      (ProbComp.eval (ProbComp.sampleDyadicIndex (l + 2)))
      (fun k => ProbComp.eval (do
        let seedBits ← BitString.sampleList (k * l + k)
        return mkInst I k seedBits))
      {k₀} UNPPP.yes (by norm_num : (0 : ℝ) ≤ 3 / 16) hk₀_prob
      (fun k _ hk => by simpa [Set.mem_singleton_iff.mp hk] using hinner)
    rw [← ProbComp.eval_bind] at hbind
    refine le_trans ?_ hbind
    have hdyad_le : dyadicSize (l + 2) ≤ 2 * (l + 3) := dyadicSize_le (l + 2)
    have hlen_le : l ≤ (encTNPP I).length := witnessLen_le_length_encTNPP I
    have hdyad_pos : (0 : ℝ) < dyadicSize (l + 2) := Nat.cast_pos.mpr (dyadicSize_pos _)
    have hpoly_eq : ((poly.eval (encTNPP I).length : ℕ) : ℝ) =
        12 * ((encTNPP I).length + 3 : ℝ) := by
      simp [poly]
    rw [hpoly_eq]
    have hle1 : (dyadicSize (l + 2) : ℝ) ≤ 2 * ((encTNPP I).length + 3 : ℝ) := by
      have : dyadicSize (l + 2) ≤ 2 * ((encTNPP I).length + 3) := by omega
      exact_mod_cast this
    have hprod : (dyadicSize (l + 2) : ℝ) * (16 / 3) ≤ 12 * ((encTNPP I).length + 3 : ℝ) := by
      linarith
    rw [inv_le_iff_one_le_mul₀ (by positivity)]
    have hpos2 : (0 : ℝ) < (dyadicSize (l + 2) : ℝ) := hdyad_pos
    calc (1 : ℝ)
        = (dyadicSize (l + 2) : ℝ)⁻¹ * (3 / 16) * ((dyadicSize (l + 2) : ℝ) * (16 / 3)) := by
          field_simp [hpos2.ne']
      _ ≤ (dyadicSize (l + 2) : ℝ)⁻¹ * (3 / 16) * (12 * ((encTNPP I).length + 3 : ℝ)) :=
          mul_le_mul_of_nonneg_left hprod (by positivity)

/-- **`PromiseNP ⊆_R PromiseUP`**: every promise problem in `PromiseNP` reduces to
`UNPPP ∈ PromiseUP` under a one-sided randomized polynomial-time reduction
(`unique_qma.tex:514, 640`). -/
theorem PromiseNP_rpReducible_PromiseUP :
    PromiseClassRPReducible PromiseNP PromiseUP := by
  intro α encA X hX
  exact ⟨TNPPInst, encTNPP, UNPPP, UNPPP_mem_PromiseUP,
    TNPP_polyRPReducible_UNPPP.comp_polyTimeReducible (TNPP_complete.2 encA X hX)⟩

/-- **`PromiseNP =_R PromiseUP`** (`unique_qma.tex:228, 514`). -/
theorem PromiseNP_rpEquiv_PromiseUP :
    PromiseClassRPEquiv PromiseNP PromiseUP :=
  ⟨PromiseNP_rpReducible_PromiseUP,
    PromiseClassRPReducible.of_subset (C₁ := PromiseUP) (C₂ := PromiseNP)
      fun _ => PromiseUP_subset_PromiseNP⟩

/-- **Valiant–Vazirani Theorem (promise form, `unique_qma.tex:514`)**: if `PromiseUP ⊆ PromiseRP`,
then `PromiseNP ⊆ PromiseRP`. -/
theorem PromiseNP_subset_PromiseRP_of_PromiseUP_subset_PromiseRP
    (h : ∀ {β : Type} (encB : β ↪ List Bool), PromiseUP encB ⊆ PromiseRP encB)
    {α : Type} (encA : α ↪ List Bool) :
    PromiseNP encA ⊆ PromiseRP encA :=
  PromiseNP_rpReducible_PromiseUP.subset_PromiseRP h encA

end ClassicalValiantVazirani

end Papers.arxiv_0810_4840

