module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Bukh, "Set families with a forbidden
   subposet", arXiv:0803.3840, https://arxiv.org/abs/0803.3840. Original paper copyright (c)
   2008 the author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SetFamily.MonotoneLevels
public import Papers.arxiv_0803_3840.TreePosetBasic
public import Papers.arxiv_0803_3840.MainLemmaCounterexample

import PaperLib.Order.Extension.LinearExtension
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_0803_3840.TreePosetSaturation
import Papers.arxiv_0803_3840.MarkedChainCount
import Papers.arxiv_0803_3840.MainLemma
import Papers.arxiv_0803_3840.MonotoneTreeLevel

/-!
# Theorem 1: Extremal Asymptotic and Monotone-Level Number for Tree-Hasse Posets

This module establishes the main theorem (Theorem 1) of Boris Bukh,
*Set families with a forbidden subposet* (`arXiv:0803.3840v2`), under standard Lean axioms:
if $P$ is a finite poset whose Hasse diagram $H(P)$ is a tree, then
$$\mathrm{ex}(P, n) = (h(P) - 1)\binom{n}{\lfloor n / 2 \rfloor}\bigl(1 + O(1 / n)\bigr)$$
and $l(P) = h(P) - 1$, confirming Bukh's middle-levels poset conjecture for all tree-Hasse posets.

## Main declarations

All declarations below reside in `namespace Papers.«arxiv-0803.3840»`:

- `isWeakSubposet_of_isChainSaturated_eventually`: quantitative upper bound for chain-saturated
  tree-Hasse posets of height $h(P) \ge 2$ via Chernoff truncation, supersaturated $k$-marked
  chain counting, and either a linear-extension chain embedding or the core marked-chain embedding
  lemma.
- `satisfiesBukhConjecture_of_hasse_isTree`: Bukh's middle-levels poset conjecture
  `Finset.SatisfiesBukhConjecture P` holds for every finite poset whose Hasse diagram is a tree.
- `treePoset_posetEx_asymptotic_and_monotoneLevelEx`: Theorem 1, combining the
  multiplicative $(1 + O(1 / n))$ asymptotic for `Finset.posetEx n P` with
  `Order.monotoneLevelEx P = Order.posetDepth P - 1`.
- `doubleFork5_mainthm_witness`: non-vacuity witness on the five-element non-chain tree-Hasse
  poset `DoubleFork5`.

## Source correspondence

From `treeposetturan.tex`:

- Theorem 1 (lines 147–154 and lines 557–585):
  `Papers.«arxiv-0803.3840».isWeakSubposet_of_isChainSaturated_eventually`,
  `Papers.«arxiv-0803.3840».satisfiesBukhConjecture_of_hasse_isTree`,
  `Papers.«arxiv-0803.3840».treePoset_posetEx_asymptotic_and_monotoneLevelEx`.

## Formalization Notes

Theorem 1 itself holds unconditionally as stated; the proof invokes the repaired spanning-chain
version of Lemma 7 from `Papers.«arxiv-0803.3840».MainLemma` (whose weak-subposet corollary is
unaffected by the literal maximal-chain discrepancy documented in `MainLemmaCounterexample.lean`).
-/

public section

namespace Papers.arxiv_0803_3840

open Finset Filter
open scoped Asymptotics

/-! ### 1. Elementary Chernoff tail bound and structural helpers -/

section Helpers

private lemma exp_neg_div_eight_le {n : ℕ} (hn : 1 ≤ n) :
    Real.exp (-(n : ℝ) / 8) ≤ 13824 / (n : ℝ) ^ 3 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h1 : (n : ℝ) / 24 ≤ Real.exp ((n : ℝ) / 24) := by
    linarith [Real.add_one_le_exp ((n : ℝ) / 24)]
  have hpow : ((n : ℝ) / 24) ^ 3 ≤ Real.exp ((n : ℝ) / 8) := by
    calc ((n : ℝ) / 24) ^ 3
        ≤ (Real.exp ((n : ℝ) / 24)) ^ 3 := pow_le_pow_left₀ (by positivity) h1 3
      _ = Real.exp ((3 : ℕ) * ((n : ℝ) / 24)) := (Real.exp_nat_mul ((n : ℝ) / 24) 3).symm
      _ = Real.exp ((n : ℝ) / 8) := by congr 1; push_cast; ring
  have hprod : ((n : ℝ) ^ 3 / 13824) * Real.exp (-(n : ℝ) / 8) ≤ 1 := by
    have hpow' : (n : ℝ) ^ 3 / 13824 ≤ Real.exp ((n : ℝ) / 8) := by
      have heq : ((n : ℝ) / 24) ^ 3 = (n : ℝ) ^ 3 / 13824 := by ring
      rwa [← heq]
    calc ((n : ℝ) ^ 3 / 13824) * Real.exp (-(n : ℝ) / 8)
        ≤ Real.exp ((n : ℝ) / 8) * Real.exp (-(n : ℝ) / 8) :=
          mul_le_mul_of_nonneg_right hpow' (Real.exp_pos _).le
      _ = Real.exp ((n : ℝ) / 8 + (-(n : ℝ) / 8)) := (Real.exp_add _ _).symm
      _ = 1 := by rw [show (n : ℝ) / 8 + -(n : ℝ) / 8 = 0 by ring, Real.exp_zero]
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) ^ 3)]
  linarith

private lemma chernoff_tail_le_eventually {C : ℝ} (hC : 0 < C) :
    ∀ᶠ n : ℕ in atTop,
      1 ≤ n ∧
      (#((univ : Finset (Finset (Fin n))).filter
          fun F ↦ (n : ℝ) / 4 < |(#F : ℝ) - (n : ℝ) / 2|) : ℝ) ≤
        (n.choose (n / 2) : ℝ) * (C / (n : ℝ)) := by
  let N : ℕ := max 1 (Nat.ceil (55296 / C))
  filter_upwards [eventually_ge_atTop N] with n hn
  have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hn_ge : 55296 / C ≤ (n : ℝ) :=
    (Nat.le_ceil (55296 / C)).trans (Nat.cast_le.mpr (le_trans (le_max_right _ _) hn))
  refine ⟨hn1, ?_⟩
  have hsub : ((univ : Finset (Finset (Fin n))).filter
      fun F ↦ (n : ℝ) / 4 < |(#F : ℝ) - (n : ℝ) / 2|) ⊆
      ((univ : Finset (Finset (Fin n))).filter
        fun F ↦ (n : ℝ) / 4 ≤ |(#F : ℝ) - (n : ℝ) / 2|) := by
    intro F hF
    rw [mem_filter] at hF ⊢
    exact ⟨hF.1, hF.2.le⟩
  have hcard_le :
      (#((univ : Finset (Finset (Fin n))).filter
          fun F ↦ (n : ℝ) / 4 < |(#F : ℝ) - (n : ℝ) / 2|) : ℝ) ≤
        2 * (2 : ℝ) ^ n * Real.exp (-(n : ℝ) / 8) := by
    have h1 :
        (#((univ : Finset (Finset (Fin n))).filter
            fun F ↦ (n : ℝ) / 4 < |(#F : ℝ) - (n : ℝ) / 2|) : ℝ) ≤
        (#((univ : Finset (Finset (Fin n))).filter
            fun F ↦ (n : ℝ) / 4 ≤ |(#F : ℝ) - (n : ℝ) / 2|) : ℝ) :=
      Nat.cast_le.mpr (card_le_card hsub)
    have h2 := Finset.card_filter_le_abs_sub_le_two_mul_pow_mul_exp hn1
      (by positivity : (0 : ℝ) ≤ (n : ℝ) / 4)
    have hexp_eq : -2 * ((n : ℝ) / 4) ^ 2 / (n : ℝ) = -(n : ℝ) / 8 := by
      field_simp
      ring
    rw [hexp_eq] at h2
    exact h1.trans h2
  have h2pow : (2 : ℝ) ^ n ≤ ((n : ℝ) + 1) * (n.choose (n / 2) : ℝ) := by
    exact_mod_cast Finset.two_pow_le_succ_mul_choose_half n
  have hexp_le : Real.exp (-(n : ℝ) / 8) ≤ 13824 / (n : ℝ) ^ 3 := exp_neg_div_eight_le hn1
  have hcoeff : 2 * ((n : ℝ) + 1) * Real.exp (-(n : ℝ) / 8) ≤ C / (n : ℝ) := by
    have hn1_le : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by
      have : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn1
      linarith
    have h55296 : 55296 / (n : ℝ) ≤ C := by
      rw [div_le_iff₀ hn_pos]
      rw [div_le_iff₀ hC] at hn_ge
      linarith
    calc 2 * ((n : ℝ) + 1) * Real.exp (-(n : ℝ) / 8)
        ≤ 2 * (2 * (n : ℝ)) * (13824 / (n : ℝ) ^ 3) := by
          refine mul_le_mul ?_ hexp_le (Real.exp_pos _).le (by positivity)
          linarith
      _ = (55296 / (n : ℝ)) / (n : ℝ) := by field_simp; ring
      _ ≤ C / (n : ℝ) := div_le_div_of_nonneg_right h55296 hn_pos.le
  calc (#((univ : Finset (Finset (Fin n))).filter
          fun F ↦ (n : ℝ) / 4 < |(#F : ℝ) - (n : ℝ) / 2|) : ℝ)
      ≤ 2 * (2 : ℝ) ^ n * Real.exp (-(n : ℝ) / 8) := hcard_le
    _ ≤ 2 * (((n : ℝ) + 1) * (n.choose (n / 2) : ℝ)) * Real.exp (-(n : ℝ) / 8) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        exact mul_le_mul_of_nonneg_left h2pow (by positivity)
    _ = (n.choose (n / 2) : ℝ) * (2 * ((n : ℝ) + 1) * Real.exp (-(n : ℝ) / 8)) := by ring
    _ ≤ (n.choose (n / 2) : ℝ) * (C / (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hcoeff (Nat.cast_nonneg _)

private lemma choose_succ_two_le_sq {m : ℕ} (hm : 1 ≤ m) :
    ((m + 1).choose 2 : ℝ) ≤ (m : ℝ) ^ 2 := by
  have hnat : (m + 1).choose 2 ≤ m ^ 2 := by
    rw [Nat.choose_two_right]
    simp only [Nat.add_sub_cancel]
    exact Nat.div_le_of_le_mul (by nlinarith)
  exact_mod_cast hnat

private lemma isWeakSubposet_of_chain_card_ge {P : Type*} [PartialOrder P] [Fintype P]
    {n : ℕ} {ℱ D : Finset (Finset (Fin n))} (hDℱ : D ⊆ ℱ)
    (hD_ch : IsChain (· ⊆ ·) (D : Set (Finset (Fin n))))
    (hcard : Fintype.card P ≤ #D) :
    Order.IsWeakSubposet P (ℱ : Set (Finset (Fin n))) := by
  obtain ⟨f, hf_strict, hf_range⟩ := exists_strictMono_range_eq_of_isChain hD_ch
  obtain ⟨e, he⟩ := Equiv.exists_isLinearExtension P
  let π : P → Finset (Fin n) := fun p ↦ f (Fin.castLE hcard (e.symm p))
  have hπ_mem : ∀ p : P, π p ∈ ℱ := fun p ↦ by
    have hpD : π p ∈ (D : Set (Finset (Fin n))) := by
      rw [← hf_range]
      exact ⟨Fin.castLE hcard (e.symm p), rfl⟩
    exact hDℱ (mem_coe.mp hpD)
  rw [Order.isWeakSubposet_iff]
  refine ⟨fun p ↦ ⟨π p, hπ_mem p⟩, ?_, ?_⟩
  · intro p q hEq
    have hval : π p = π q := congrArg Subtype.val hEq
    exact e.symm.injective (Fin.castLE_injective hcard (hf_strict.injective hval))
  · intro p q hpq
    exact hf_strict.monotone (Fin.le_def.mpr (he.symm_le_of_le hpq))

private lemma subsingleton_of_hasse_isTree_of_posetDepth_le_one {P : Type*} [PartialOrder P]
    [Fintype P] (htree : (SimpleGraph.hasse P).IsTree) (h1 : Order.posetDepth P ≤ 1) :
    Subsingleton P := by
  refine ⟨fun x y ↦ ?_⟩
  by_contra hxy
  obtain ⟨w⟩ := htree.connected x y
  cases w with
  | nil => exact hxy rfl
  | cons hadj _ =>
    rename_i z _
    have hlt : ∃ a b : P, a < b := by
      rcases SimpleGraph.hasse_adj.mp hadj with h | h
      · exact ⟨x, z, h.lt⟩
      · exact ⟨z, x, h.lt⟩
    obtain ⟨a, b, hab⟩ := hlt
    let f : Fin 2 → P := fun i ↦ if i.1 = 0 then a else b
    have hf : StrictMono f := fun i j hij ↦ by
      have hi : i.1 = 0 := by omega
      have hj : j.1 = 1 := by omega
      dsimp only [f]
      rw [hi, hj]
      simpa using hab
    have h2 : 2 ≤ Order.posetDepth P := le_posetDepth_of_strictMono hf
    omega

end Helpers

/-! ### 2. Quantitative upper bound for chain-saturated tree-Hasse posets -/

section MainResults

/-- Quantitative upper bound for chain-saturated tree-Hasse posets of height $h(P) \ge 2$: for all
sufficiently large $n$, every family $\mathcal{F} \subseteq \mathcal{P}(\mathrm{Fin}\,n)$ of size
at least $(h(P) - 1)\binom{n}{\lfloor n / 2 \rfloor}\bigl(1 + h(P)|P|^2 4^{|P| + 2} / n\bigr)$
contains $P$ as a weak subposet. -/
theorem isWeakSubposet_of_isChainSaturated_eventually {P : Type*} [PartialOrder P] [Fintype P]
    (htree : (SimpleGraph.hasse P).IsTree) (hsat : IsChainSaturated P)
    (hh : 2 ≤ Order.posetDepth P) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ∀ ℱ : Finset (Finset (Fin n)),
        ((Order.posetDepth P - 1 : ℕ) : ℝ) * (n.choose (n / 2) : ℝ) *
          (1 + ((Order.posetDepth P : ℝ) * (Fintype.card P : ℝ) ^ 2 *
            (4 : ℝ) ^ (Fintype.card P + 2)) / (n : ℝ)) ≤ (#ℱ : ℝ) →
        Order.IsWeakSubposet P (ℱ : Set (Finset (Fin n))) := by
  classical
  set h : ℕ := Order.posetDepth P
  set p : ℕ := Fintype.card P
  have hp_ge : 2 ≤ p := le_trans hh (Order.posetDepth_le_card P)
  have h1 : 1 ≤ h := by omega
  have hp1 : 1 ≤ p := by omega
  let c₁ : ℝ := (h : ℝ) * (p : ℝ) ^ 2 * (4 : ℝ) ^ (p + 1)
  let C : ℝ := ((h - 1 : ℕ) : ℝ) * (3 * c₁)
  have hC_pos : 0 < C := by
    have hsub_pos : (0 : ℝ) < ((h - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hc₁_pos : 0 < c₁ := by dsimp [c₁]; positivity
    exact mul_pos hsub_pos (by positivity)
  filter_upwards [chernoff_tail_le_eventually hC_pos] with n ⟨hn1, htail⟩ ℱ hℱ
  let ℱ' : Finset (Finset (Fin n)) :=
    ℱ.filter fun F ↦ |(#F : ℝ) - (n : ℝ) / 2| ≤ (n : ℝ) / 4
  let ℱ_bad : Finset (Finset (Fin n)) :=
    (univ : Finset (Finset (Fin n))).filter fun F ↦ (n : ℝ) / 4 < |(#F : ℝ) - (n : ℝ) / 2|
  have hℱ'_sub : ℱ' ⊆ ℱ := filter_subset _ _
  have hcov : ℱ ⊆ ℱ' ∪ ℱ_bad := by
    intro F hF
    rw [mem_union, mem_filter, mem_filter]
    rcases le_or_gt |(#F : ℝ) - (n : ℝ) / 2| ((n : ℝ) / 4) with hle | hgt
    · exact Or.inl ⟨hF, hle⟩
    · exact Or.inr ⟨mem_univ F, hgt⟩
  have hcard_split : (#ℱ : ℝ) ≤ (#ℱ' : ℝ) + (#ℱ_bad : ℝ) := by
    exact_mod_cast (card_le_card hcov).trans (card_union_le ℱ' ℱ_bad)
  have hpow4 : (4 : ℝ) ^ (p + 2) = 4 * (4 : ℝ) ^ (p + 1) := by
    rw [pow_succ']
  have hℱ'_card :
      ((h - 1 : ℕ) : ℝ) * (n.choose (n / 2) : ℝ) * (1 + c₁ / (n : ℝ)) ≤ (#ℱ' : ℝ) := by
    have hℱ' : ((h - 1 : ℕ) : ℝ) * (n.choose (n / 2) : ℝ) *
        (1 + 4 * c₁ / (n : ℝ)) ≤ (#ℱ : ℝ) := by
      have heq : (h : ℝ) * (p : ℝ) ^ 2 * (4 : ℝ) ^ (p + 2) = 4 * c₁ := by
        dsimp only [c₁]
        rw [hpow4]
        ring
      rwa [heq] at hℱ
    have htail' : (#ℱ_bad : ℝ) ≤
        ((h - 1 : ℕ) : ℝ) * (n.choose (n / 2) : ℝ) * (3 * c₁ / (n : ℝ)) := by
      calc (#ℱ_bad : ℝ)
          ≤ (n.choose (n / 2) : ℝ) * (C / (n : ℝ)) := htail
        _ = ((h - 1 : ℕ) : ℝ) * (n.choose (n / 2) : ℝ) * (3 * c₁ / (n : ℝ)) := by
            dsimp only [C]
            ring
    have hsplit : ((h - 1 : ℕ) : ℝ) * (n.choose (n / 2) : ℝ) * (1 + 4 * c₁ / (n : ℝ)) =
        ((h - 1 : ℕ) : ℝ) * (n.choose (n / 2) : ℝ) * (1 + c₁ / (n : ℝ)) +
        ((h - 1 : ℕ) : ℝ) * (n.choose (n / 2) : ℝ) * (3 * c₁ / (n : ℝ)) := by ring
    linarith
  have hsize : ∀ F ∈ ℱ', (n : ℝ) / 4 ≤ (#F : ℝ) ∧ (#F : ℝ) ≤ 3 * (n : ℝ) / 4 := by
    intro F hF
    have habs := (mem_filter.mp hF).2
    rw [abs_sub_le_iff] at habs
    constructor <;> linarith
  by_cases hchain : ∀ C : Finset (Finset (Fin n)),
      IsChain (· ⊆ ·) (C : Set (Finset (Fin n))) → #(C ∩ ℱ') ≤ p
  · let ε : ℝ := ((h - 1 : ℕ) : ℝ) * (c₁ / (n : ℝ))
    have hℱ'_eps : ((h : ℝ) - 1 + ε) * (n.choose (n / 2) : ℝ) ≤ (#ℱ' : ℝ) := by
      have hcast : ((h - 1 : ℕ) : ℝ) = (h : ℝ) - 1 := by
        rw [Nat.cast_sub h1, Nat.cast_one]
      have hlhs : ((h : ℝ) - 1 + ε) * (n.choose (n / 2) : ℝ) =
          ((h - 1 : ℕ) : ℝ) * (n.choose (n / 2) : ℝ) * (1 + c₁ / (n : ℝ)) := by
        dsimp only [ε]
        rw [hcast]
        ring
      rwa [hlhs]
    have hmarked := le_card_markedChainsIn_of_card_ge h1 hℱ'_eps
    have hcard_marked :
        (((p + 1).choose 2 : ℝ) * (4 : ℝ) ^ (p + 1) / (n : ℝ)) * (n.factorial : ℝ) ≤
          (#(markedChainsIn h ℱ') : ℝ) := by
      have hh_ne : (h : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hsub_ge : (1 : ℝ) ≤ ((h - 1 : ℕ) : ℝ) := Nat.one_le_cast.mpr (by omega)
      have hchoose_le : ((p + 1).choose 2 : ℝ) ≤ (p : ℝ) ^ 2 := choose_succ_two_le_sq hp1
      have hratio : ((p + 1).choose 2 : ℝ) * (4 : ℝ) ^ (p + 1) / (n : ℝ) ≤ ε / (h : ℝ) := by
        have heps_div : ε / (h : ℝ) =
            ((h - 1 : ℕ) : ℝ) * ((p : ℝ) ^ 2 * (4 : ℝ) ^ (p + 1) / (n : ℝ)) := by
          dsimp only [ε, c₁]
          field_simp [hh_ne]
        rw [heps_div]
        calc ((p + 1).choose 2 : ℝ) * (4 : ℝ) ^ (p + 1) / (n : ℝ)
            = 1 * (((p + 1).choose 2 : ℝ) * (4 : ℝ) ^ (p + 1) / (n : ℝ)) := (one_mul _).symm
          _ ≤ ((h - 1 : ℕ) : ℝ) * ((p : ℝ) ^ 2 * (4 : ℝ) ^ (p + 1) / (n : ℝ)) := by
              refine mul_le_mul hsub_ge ?_ (by positivity) (by positivity)
              refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
              exact mul_le_mul_of_nonneg_right hchoose_le (by positivity)
      exact (mul_le_mul_of_nonneg_right hratio (Nat.cast_nonneg _)).trans hmarked
    have hweak' : Order.IsWeakSubposet P (ℱ' : Set (Finset (Fin n))) :=
      isWeakSubposet_of_card_markedChains_ge htree hsat hh hn1
        (𝓛 := markedChainsIn h ℱ') (fun _ hL ↦ mem_markedChainsIn.mp hL)
        hchain hsize hcard_marked
    obtain ⟨g, hg_inj, hg_mono⟩ := (Order.isWeakSubposet_iff P _).mp hweak'
    exact (Order.isWeakSubposet_iff P _).mpr
      ⟨fun x ↦ ⟨(g x).1, hℱ'_sub (g x).2⟩,
        fun _ _ hEq ↦ hg_inj (Subtype.ext (Subtype.mk.inj hEq)),
        fun _ _ hxy ↦ hg_mono hxy⟩
  · push Not at hchain
    obtain ⟨C, hC_ch, hC_gt⟩ := hchain
    exact isWeakSubposet_of_chain_card_ge (inter_subset_right.trans hℱ'_sub)
      (hC_ch.mono (coe_subset.mpr inter_subset_left)) (le_of_lt hC_gt)

/-- Bukh's middle-levels poset conjecture holds unconditionally for every finite poset whose Hasse
diagram is a tree. -/
theorem satisfiesBukhConjecture_of_hasse_isTree {P : Type*} [PartialOrder P] [Finite P]
    (htree : (SimpleGraph.hasse P).IsTree) :
    Finset.SatisfiesBukhConjecture P := by
  cases nonempty_fintype P
  have _ : Nonempty P := htree.connected.nonempty
  have h1 : 1 ≤ Order.posetDepth P := one_le_posetDepth
  rcases le_or_gt (Order.posetDepth P) 1 with hle1 | hge2
  · have _ : Subsingleton P := subsingleton_of_hasse_isTree_of_posetDepth_le_one htree hle1
    let _ : Unique P := uniqueOfSubsingleton (Classical.arbitrary P)
    rw [Finset.satisfiesBukhConjecture_iff, Order.monotoneLevelEx_unique]
    simp_rw [Finset.posetEx_unique, Nat.cast_zero, zero_mul, sub_zero]
    exact Asymptotics.isBigO_zero _ _
  · have hh : 2 ≤ Order.posetDepth P := hge2
    rw [Finset.satisfiesBukhConjecture_iff, monotoneLevelEx_eq_posetDepth_sub_one htree]
    obtain ⟨Q, _, _, hsatQ, htreeQ, hdepthQ, ⟨ePQ⟩⟩ :=
      exists_saturated_tree_poset_orderEmbedding htree
    have _ : Nonempty Q := htreeQ.connected.nonempty
    have hweakPQ : Order.IsWeakSubposet P Q :=
      (Order.isWeakSubposet_iff P Q).mpr ⟨ePQ, ePQ.injective, ePQ.monotone⟩
    have hhQ : 2 ≤ Order.posetDepth Q := hdepthQ.symm ▸ hh
    have hupper_ev := isWeakSubposet_of_isChainSaturated_eventually htreeQ hsatQ hhQ
    let C_Q : ℝ := (Order.posetDepth Q : ℝ) * (Fintype.card Q : ℝ) ^ 2 *
      (4 : ℝ) ^ (Fintype.card Q + 2)
    let C_U : ℝ := ((Order.posetDepth P - 1 : ℕ) : ℝ) * C_Q
    set k : ℕ := Order.posetDepth P - 1
    have hk : k + 1 = Order.posetDepth P := by omega
    obtain ⟨f, hf⟩ := exists_strictMono_posetDepth P
    have hweak_chain : Order.IsWeakSubposet (Fin (k + 1)) P :=
      (Order.isWeakSubposet_iff (Fin (k + 1)) P).mpr
        ⟨fun i ↦ f (Fin.cast hk i),
          hf.injective.comp (Fin.castOrderIso hk).injective,
          fun _ _ hab ↦ hf.monotone (Fin.le_def.mpr hab)⟩
    have hchain_bukh := Finset.satisfiesBukhConjecture_fin_succ k
    rw [Finset.satisfiesBukhConjecture_iff, Order.monotoneLevelEx_fin_succ] at hchain_bukh
    obtain ⟨C_L, hlower_ev⟩ := hchain_bukh.bound
    let C : ℝ := max C_L C_U
    refine Asymptotics.IsBigO.of_bound C ?_
    filter_upwards [hupper_ev, hlower_ev] with n hn_up hn_low
    have hB_nonneg : 0 ≤ (n.choose (n / 2) : ℝ) / (n : ℝ) :=
      div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hex_le : (Finset.posetEx n P : ℝ) ≤ (Finset.posetEx n Q : ℝ) :=
      Nat.cast_le.mpr (Finset.posetEx_mono_poset n hweakPQ)
    have hex_ge : (Finset.posetEx n (Fin (k + 1)) : ℝ) ≤ (Finset.posetEx n P : ℝ) :=
      Nat.cast_le.mpr (Finset.posetEx_mono_poset n hweak_chain)
    have hQ_bound : (Finset.posetEx n Q : ℝ) ≤
        ((Order.posetDepth Q - 1 : ℕ) : ℝ) * (n.choose (n / 2) : ℝ) *
          (1 + C_Q / (n : ℝ)) := by
      obtain ⟨ℱ, hℱ_free, hℱ_card⟩ := Finset.exists_isPosetFree_card_eq_posetEx n Q
      rw [← hℱ_card]
      by_contra hgt
      push Not at hgt
      have hweak := hn_up ℱ hgt.le
      rw [Set.isPosetFree_def] at hℱ_free
      exact hℱ_free hweak
    have hupper : (Finset.posetEx n P : ℝ) -
        ((Order.posetDepth P - 1 : ℕ) : ℝ) * (n.choose (n / 2) : ℝ) ≤
        C * ((n.choose (n / 2) : ℝ) / (n : ℝ)) := by
      rw [hdepthQ] at hQ_bound
      have hdiff_le : (Finset.posetEx n P : ℝ) -
          ((Order.posetDepth P - 1 : ℕ) : ℝ) * (n.choose (n / 2) : ℝ) ≤
          C_U * ((n.choose (n / 2) : ℝ) / (n : ℝ)) := by
        have hrhs : ((Order.posetDepth P - 1 : ℕ) : ℝ) * (n.choose (n / 2) : ℝ) *
            (1 + C_Q / (n : ℝ)) -
            ((Order.posetDepth P - 1 : ℕ) : ℝ) * (n.choose (n / 2) : ℝ) =
            C_U * ((n.choose (n / 2) : ℝ) / (n : ℝ)) := by
          dsimp only [C_U]
          ring
        linarith
      exact hdiff_le.trans (mul_le_mul_of_nonneg_right (le_max_right C_L C_U) hB_nonneg)
    have hlower : -(C * ((n.choose (n / 2) : ℝ) / (n : ℝ))) ≤
        (Finset.posetEx n P : ℝ) -
        ((Order.posetDepth P - 1 : ℕ) : ℝ) * (n.choose (n / 2) : ℝ) := by
      rw [Real.norm_eq_abs, Real.norm_of_nonneg hB_nonneg, abs_le] at hn_low
      have hCL : -(C * ((n.choose (n / 2) : ℝ) / (n : ℝ))) ≤
          -(C_L * ((n.choose (n / 2) : ℝ) / (n : ℝ))) :=
        neg_le_neg (mul_le_mul_of_nonneg_right (le_max_left C_L C_U) hB_nonneg)
      linarith [hn_low.1]
    rw [Real.norm_eq_abs, Real.norm_of_nonneg hB_nonneg, abs_le]
    exact ⟨hlower, hupper⟩

/-- **Theorem 1**: if $P$ is a finite poset whose Hasse diagram $H(P)$ is a
tree, then $\mathrm{ex}(P, n) = (h(P) - 1)\binom{n}{\lfloor n / 2 \rfloor}(1 + O(1 / n))$ and
$l(P) = h(P) - 1$. -/
theorem treePoset_posetEx_asymptotic_and_monotoneLevelEx {P : Type*} [PartialOrder P]
    [Fintype P] (htree : (SimpleGraph.hasse P).IsTree) :
    (∃ err : ℕ → ℝ,
      err =O[Filter.atTop] (fun n : ℕ ↦ 1 / (n : ℝ)) ∧
      ∀ n : ℕ, (Finset.posetEx n P : ℝ) =
        ((Order.posetDepth P - 1 : ℕ) : ℝ) * (n.choose (n / 2) : ℝ) * (1 + err n)) ∧
    Order.monotoneLevelEx P = Order.posetDepth P - 1 := by
  have hl : Order.monotoneLevelEx P = Order.posetDepth P - 1 :=
    monotoneLevelEx_eq_posetDepth_sub_one htree
  have hbukh : Finset.SatisfiesBukhConjecture P :=
    satisfiesBukhConjecture_of_hasse_isTree htree
  refine ⟨?_, hl⟩
  rw [← hl]
  rcases le_or_gt (Order.posetDepth P) 1 with hle1 | hge2
  · have _ : Nonempty P := htree.connected.nonempty
    have _ : Subsingleton P := subsingleton_of_hasse_isTree_of_posetDepth_le_one htree hle1
    let _ : Unique P := uniqueOfSubsingleton (Classical.arbitrary P)
    exact (Finset.satisfiesBukhConjecture_iff_exists_mul_one_add_of_unique P).mp hbukh
  · have hl1 : 1 ≤ Order.monotoneLevelEx P := by omega
    exact (Finset.satisfiesBukhConjecture_iff_exists_mul_one_add hl1).mp hbukh

/-- Intended-domain non-vacuity witness for Theorem 1 on the five-element non-chain tree-Hasse
poset `DoubleFork5` ($h = 3$, $l = 2$). -/
theorem doubleFork5_mainthm_witness :
    (SimpleGraph.hasse DoubleFork5).IsTree ∧
    ¬ IsChain (· ≤ ·) (Set.univ : Set DoubleFork5) ∧
    Order.posetDepth DoubleFork5 = 3 ∧
    Order.monotoneLevelEx DoubleFork5 = 2 ∧
    Finset.SatisfiesBukhConjecture DoubleFork5 :=
  ⟨hasse_doubleFork5_isTree,
   not_isChain_doubleFork5,
   posetDepth_doubleFork5,
   (monotoneLevelEx_eq_posetDepth_sub_one hasse_doubleFork5_isTree).trans
     (by rw [posetDepth_doubleFork5]),
   satisfiesBukhConjecture_of_hasse_isTree hasse_doubleFork5_isTree⟩

end MainResults

end Papers.arxiv_0803_3840
