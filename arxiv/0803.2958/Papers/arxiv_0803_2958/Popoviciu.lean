module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Basic.Real.Basic
public import Mathlib.RingTheory.Binomial

import Papers.arxiv_0803_2958.Criterion

/-!
# Generalized and Weighted Popoviciu Inequalities

Formalization under standard Lean axioms of Sections 1 and 7 of Darij Grinberg,
*Generalizations of Popoviciu's inequality* (`arXiv:0803.2958v1`, `main.tex`, lines 134–245 and
1802–2030):

1. **Integer-upper binomial coefficients** (`binom`): standard generalized binomial coefficients
   $\binom{r}{k}$ for integers $r, k \in \mathbb{Z}$, equal to `Ring.choose r k.toNat` when
   `0 ≤ k` and `0` when `k < 0`, satisfying Pascal's identity for all `r, k : ℤ`.
2. **Weighted generalized Popoviciu inequality (Zhaobin)** (`popoviciu_generalized_weighted`):
   for nonnegative weights `w` with nonzero total and nonzero subset sums over all `m`-element
   subsets (`1 ≤ m ≤ n`), any function `f` convex on `I ⊆ ℝ` satisfies
   `∑ s, (∑ v ∈ s, w v) * f ((∑ v ∈ s, w v * x v) / ∑ v ∈ s, w v) ≤`
   `binom (n - 2) (m - 1) * ∑ i, w i * f (x i) + binom (n - 2) (m - 2) * (∑ v, w v) *`
   `f ((∑ v, w v * x v) / ∑ v, w v)`, including the cases `n = 1` and `m ≤ 0 ∨ n < m`.
3. **Unweighted generalized Popoviciu inequality (Yufei Zhao)** (`popoviciu_generalized`):
   derived by specializing all weights to `1`, including `n = 0`.
4. **Cîrtoaje's $m = 2$ and $m = n - 1$ inequalities** (`popoviciu_cirtoaje_two`,
   `popoviciu_cirtoaje_pred`): obtained from `popoviciu_generalized` at `m = 2` and `m = n - 1`.
5. **Classical weighted and unweighted 3-variable Popoviciu inequalities**
   (`popoviciu_weighted_three`, `popoviciu_three`): obtained from the general theorems at
   `n = 3, m = 2`.

## Main declarations

All declarations live in `namespace Papers.«arxiv-0803.2958»`:

* `binom`, `binom_def`, `binom_of_nonneg`, `binom_of_neg`, `binom_natCast`, `binom_add_one`
* `popoviciu_generalized_weighted`
* `popoviciu_generalized`
* `popoviciu_cirtoaje_two`
* `popoviciu_cirtoaje_pred`
* `popoviciu_weighted_three`
* `popoviciu_three`

## Source correspondence

Corresponds to `main.tex` (`arXiv:0803.2958v1`), Sections 1 and 7
(lines 134–245, 1802–2030):

* Section 1, Theorem 2a (`main.tex`, lines 134–143): `popoviciu_three`.
* Section 1, Theorem 2b (`main.tex`, lines 148–162): `popoviciu_weighted_three`.
* Section 1, Theorem 3a (`main.tex`, lines 170–177): `popoviciu_cirtoaje_pred`.
* Section 1, Theorem 4a (`main.tex`, lines 179–187): `popoviciu_cirtoaje_two`.
* Section 1, Theorem 5a (`main.tex`, lines 200–213): `popoviciu_generalized`.
* Section 1 & Section 7, Theorem 5b (`main.tex`, lines 223–241, 1806–2030):
  `popoviciu_generalized_weighted` (also handling the `n < 2` cases noted in line 1808).
-/

public section

open Finset

namespace Papers.arxiv_0803_2958

/-- Generalized integer binomial coefficient `binom r k`, equal to `Ring.choose r k.toNat` when
`0 ≤ k` and `0` when `k < 0`. -/
@[expose] def binom (r k : ℤ) : ℤ :=
  if 0 ≤ k then Ring.choose r k.toNat else 0

/-- Definitional characterization of `binom`. -/
theorem binom_def (r k : ℤ) :
    binom r k = if 0 ≤ k then Ring.choose r k.toNat else 0 :=
  rfl

/-- Evaluation of `binom r k` for `0 ≤ k`. -/
@[local simp]
theorem binom_of_nonneg (r : ℤ) {k : ℤ} (hk : 0 ≤ k) :
    binom r k = Ring.choose r k.toNat := by
  simp [binom, hk]

/-- Vanishing of `binom r k` for `k < 0`. -/
@[local simp]
theorem binom_of_neg (r : ℤ) {k : ℤ} (hk : k < 0) :
    binom r k = 0 := by
  simp [binom, not_le.mpr hk]

/-- For natural numbers `n` and `k`, `binom (n : ℤ) (k : ℤ)` agrees with `Nat.choose n k`. -/
theorem binom_natCast (n k : ℕ) :
    binom (n : ℤ) (k : ℤ) = (Nat.choose n k : ℤ) := by
  rw [binom_of_nonneg (n : ℤ) (Int.natCast_nonneg k), Int.toNat_natCast, Ring.choose_natCast]

/-- Evaluation of `binom r 0` at `1`. -/
theorem binom_zero_right (r : ℤ) : binom r 0 = 1 := by
  rw [binom_of_nonneg r le_rfl, Int.toNat_zero, Ring.choose_zero_right]

/-- Evaluation of `binom r 1` at `r`. -/
theorem binom_one_right (r : ℤ) : binom r 1 = r := by
  rw [binom_of_nonneg r zero_le_one]
  exact Ring.choose_one_right r

/-- Pascal's identity for `binom` across all integers `r` and `k`. -/
theorem binom_add_one (r k : ℤ) :
    binom (r + 1) (k + 1) = binom r k + binom r (k + 1) := by
  rcases lt_trichotomy k (-1) with hk | rfl | hk
  · rw [binom_of_neg (r + 1) (by omega), binom_of_neg r (by omega), binom_of_neg r (by omega),
      add_zero]
  · rw [neg_add_cancel, binom_zero_right, binom_zero_right, binom_of_neg r (by omega),
      zero_add]
  · have hk0 : 0 ≤ k := by omega
    have hk1 : 0 ≤ k + 1 := by omega
    have htoNat : (k + 1).toNat = k.toNat + 1 := by omega
    rw [binom_of_nonneg (r + 1) hk1, binom_of_nonneg r hk0, binom_of_nonneg r hk1, htoNat]
    exact Ring.choose_succ_succ r k.toNat

/-- Nonnegativity of `binom r k` when `0 ≤ r`. -/
theorem binom_nonneg {r : ℤ} (hr : 0 ≤ r) (k : ℤ) : 0 ≤ binom r k := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hr
  by_cases hk : 0 ≤ k
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hk
    rw [binom_natCast]
    exact Int.natCast_nonneg _
  · rw [binom_of_neg _ (not_le.mp hk)]

/-- Vanishing of `binom r k` for `0 ≤ r < k`. -/
theorem binom_eq_zero_of_lt {r : ℕ} {k : ℤ} (hk : (r : ℤ) < k) :
    binom (r : ℤ) k = 0 := by
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le (le_trans (Int.natCast_nonneg r) hk.le)
  rw [binom_natCast, Nat.choose_eq_zero_of_lt (Int.ofNat_lt.mp hk)]
  rfl

/-- Alternating consecutive-index identity `binom (-1) (k + 1) + binom (-1) k = 0` for `k : ℕ`. -/
theorem binom_neg_one_add (k : ℕ) :
    binom (-1) (k + 1 : ℤ) + binom (-1) (k : ℤ) = 0 := by
  have h := binom_add_one (-1) (k : ℤ)
  have h0 : binom (-1 + 1) ((k : ℤ) + 1) = 0 := by
    rw [neg_add_cancel]
    exact binom_eq_zero_of_lt (r := 0) (k := (k : ℤ) + 1) (by omega)
  linarith

private lemma card_powersetCard_mem {n k : ℕ} (hk : 0 < k) (i : Fin n) :
    ((Finset.powersetCard k (Finset.univ : Finset (Fin n))).filter (fun s ↦ i ∈ s)).card =
      Nat.choose (n - 1) (k - 1) := by
  have hbij :
      ((Finset.powersetCard k (Finset.univ : Finset (Fin n))).filter (fun s ↦ i ∈ s)).card =
        (Finset.powersetCard (k - 1) ((Finset.univ : Finset (Fin n)).erase i)).card := by
    refine Finset.card_bij (fun s _ ↦ s.erase i) ?_ ?_ ?_
    · intro s hs
      rw [Finset.mem_filter, Finset.mem_powersetCard] at hs
      rw [Finset.mem_powersetCard]
      refine ⟨Finset.erase_subset_erase i hs.1.1, ?_⟩
      rw [Finset.card_erase_of_mem hs.2, hs.1.2]
    · intro s₁ hs₁ s₂ hs₂ h
      rw [Finset.mem_filter] at hs₁ hs₂
      have h1 : insert i (s₁.erase i) = s₁ := Finset.insert_erase hs₁.2
      have h2 : insert i (s₂.erase i) = s₂ := Finset.insert_erase hs₂.2
      rw [← h1, ← h2, h]
    · intro t ht
      rw [Finset.mem_powersetCard] at ht
      have hi_not : i ∉ t := fun h ↦ Finset.notMem_erase i Finset.univ (ht.1 h)
      refine ⟨insert i t, ?_, Finset.erase_insert hi_not⟩
      rw [Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨Finset.subset_univ _, ?_⟩, Finset.mem_insert_self i t⟩
      rw [Finset.card_insert_of_notMem hi_not, ht.2, Nat.sub_add_cancel hk]
  rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_univ, Fintype.card_fin]

private lemma card_powersetCard_mem_notMem {n k : ℕ} (hk : 0 < k) {i j : Fin n} (hij : i ≠ j) :
    ((Finset.powersetCard k (Finset.univ : Finset (Fin n))).filter
        (fun s ↦ i ∈ s ∧ j ∉ s)).card =
      Nat.choose (n - 2) (k - 1) := by
  have hbij :
      ((Finset.powersetCard k (Finset.univ : Finset (Fin n))).filter
          (fun s ↦ i ∈ s ∧ j ∉ s)).card =
        (Finset.powersetCard (k - 1)
          (((Finset.univ : Finset (Fin n)).erase i).erase j)).card := by
    refine Finset.card_bij (fun s _ ↦ s.erase i) ?_ ?_ ?_
    · intro s hs
      rw [Finset.mem_filter, Finset.mem_powersetCard] at hs
      rw [Finset.mem_powersetCard]
      refine ⟨?_, ?_⟩
      · intro x hx
        rw [Finset.mem_erase] at hx ⊢
        refine ⟨fun hxj ↦ hs.2.2 (hxj ▸ hx.2), Finset.mem_erase.mpr ⟨hx.1, Finset.mem_univ x⟩⟩
      · rw [Finset.card_erase_of_mem hs.2.1, hs.1.2]
    · intro s₁ hs₁ s₂ hs₂ h
      rw [Finset.mem_filter] at hs₁ hs₂
      have h1 : insert i (s₁.erase i) = s₁ := Finset.insert_erase hs₁.2.1
      have h2 : insert i (s₂.erase i) = s₂ := Finset.insert_erase hs₂.2.1
      rw [← h1, ← h2, h]
    · intro t ht
      rw [Finset.mem_powersetCard] at ht
      have hi_not : i ∉ t := fun h ↦
        Finset.notMem_erase i Finset.univ (Finset.erase_subset j _ (ht.1 h))
      have hj_not : j ∉ t := fun h ↦ Finset.notMem_erase j _ (ht.1 h)
      refine ⟨insert i t, ?_, Finset.erase_insert hi_not⟩
      rw [Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨Finset.subset_univ _, ?_⟩, Finset.mem_insert_self i t, ?_⟩
      · rw [Finset.card_insert_of_notMem hi_not, ht.2, Nat.sub_add_cancel hk]
      · exact by simp [hij.symm, hj_not]
  rw [hbij, Finset.card_powersetCard,
    Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩),
    Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  rfl

/-- **Generalized weighted Popoviciu inequality (Zhaobin)**: for a function `f : ℝ → ℝ` convex on
`I ⊆ ℝ`, points `x : Fin n → ℝ` in `I`, nonnegative weights `w : Fin n → ℝ` with `∑ v, w v ≠ 0`
and nonzero `m`-subset sums `∑ v ∈ s, w v ≠ 0`, and any integer `m : ℤ`,
`∑ s ∈ S, (∑ v ∈ s, w v) * f ((∑ v ∈ s, w v * x v) / ∑ v ∈ s, w v) ≤`
`binom (n - 2) (m - 1) * ∑ i, w i * f (x i) + binom (n - 2) (m - 2) * (∑ v, w v) *`
`f ((∑ v, w v * x v) / ∑ v, w v)`, where `S` is the finset of `m`-element subsets of `Fin n`
(empty when `m ≤ 0` or `n < m`). -/
theorem popoviciu_generalized_weighted {n : ℕ} {I : Set ℝ} {f : ℝ → ℝ}
    {x w : Fin n → ℝ} (m : ℤ)
    (hf : ConvexOn ℝ I f) (hx : ∀ i, x i ∈ I) (hw : ∀ i, 0 ≤ w i)
    (hw_sum : ∑ v, w v ≠ 0)
    (hw_sub : ∀ s ∈ (if 0 < m then Finset.powersetCard m.toNat (Finset.univ : Finset (Fin n))
        else ∅), ∑ v ∈ s, w v ≠ 0) :
    ∑ s ∈ (if 0 < m then Finset.powersetCard m.toNat (Finset.univ : Finset (Fin n)) else ∅),
        (∑ v ∈ s, w v) * f ((∑ v ∈ s, w v * x v) / ∑ v ∈ s, w v) ≤
      (binom (n - 2 : ℤ) (m - 1) : ℝ) * ∑ i, w i * f (x i) +
        (binom (n - 2 : ℤ) (m - 2) : ℝ) * (∑ v, w v) *
          f ((∑ v, w v * x v) / ∑ v, w v) := by
  classical
  rcases Nat.lt_trichotomy n 1 with hn0 | rfl | hn2
  · obtain rfl : n = 0 := by omega
    simp at hw_sum
  · have hw0 : w 0 ≠ 0 := by simpa using hw_sum
    have hmean : (∑ v : Fin 1, w v) * f ((∑ v : Fin 1, w v * x v) / ∑ v : Fin 1, w v) =
        w 0 * f (x 0) := by
      simp [mul_div_cancel_left₀ _ hw0]
    have hsum_fx : ∑ i : Fin 1, w i * f (x i) = w 0 * f (x 0) := by simp
    have hsub12 : ((1 : ℕ) : ℤ) - 2 = (-1 : ℤ) := by norm_num
    rcases lt_trichotomy m 1 with hm0 | rfl | hm2
    · have hm_not_pos : ¬ 0 < m := by omega
      have h1 : binom ((1 : ℕ) - 2 : ℤ) (m - 1) = 0 := by
        rw [hsub12]
        exact binom_of_neg _ (by omega)
      have h2 : binom ((1 : ℕ) - 2 : ℤ) (m - 2) = 0 := by
        rw [hsub12]
        exact binom_of_neg _ (by omega)
      rw [ite_eq_right hm_not_pos, Finset.sum_empty, h1, h2]
      simp
    · have hpow : Finset.powersetCard (1 : ℤ).toNat (Finset.univ : Finset (Fin 1)) =
          {Finset.univ} := by
        ext s
        simp only [Int.toNat_one, Finset.mem_powersetCard, Finset.subset_univ, true_and,
          Finset.mem_singleton]
        constructor
        · intro hs
          exact Finset.eq_univ_of_card s (by simpa using hs)
        · rintro rfl
          simp
      rw [ite_eq_left zero_lt_one, hpow, Finset.sum_singleton, hmean, hsum_fx]
      have h1 : binom ((1 : ℕ) - 2 : ℤ) ((1 : ℤ) - 1) = 1 := by
        rw [hsub12, sub_self, binom_zero_right]
      have h2 : binom ((1 : ℕ) - 2 : ℤ) ((1 : ℤ) - 2) = 0 := by
        rw [hsub12]
        exact binom_of_neg _ (by omega)
      rw [h1, h2]
      simp [mul_div_cancel_left₀ _ hw0]
    · have hm_pos : 0 < m := by omega
      have hcard_lt : (Finset.univ : Finset (Fin 1)).card < m.toNat := by
        simp only [Finset.card_univ, Fintype.card_fin]
        omega
      rw [ite_eq_left hm_pos, Finset.powersetCard_eq_empty.mpr hcard_lt, Finset.sum_empty, hsum_fx,
        mul_assoc, hmean]
      obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ m - 2 by omega)
      have hk1 : m - 1 = (k + 1 : ℤ) := by omega
      have hneg := binom_neg_one_add k
      have hcast :
          ((binom ((1 : ℕ) - 2 : ℤ) (m - 1) : ℝ) +
              (binom ((1 : ℕ) - 2 : ℤ) (m - 2) : ℝ)) = 0 := by
        rw [hsub12, hk1, hk]
        exact_mod_cast hneg
      have hzero :
          (binom ((1 : ℕ) - 2 : ℤ) (m - 1) : ℝ) * (w 0 * f (x 0)) +
              (binom ((1 : ℕ) - 2 : ℤ) (m - 2) : ℝ) * (w 0 * f (x 0)) = 0 := by
        linear_combination (w 0 * f (x 0)) * hcast
      linarith
  · by_cases hm_range : 1 ≤ m ∧ m ≤ (n : ℤ)
    · have hm_pos : 0 < m := by omega
      let k : ℕ := m.toNat
      have hk_int : (k : ℤ) = m := Int.toNat_of_nonneg hm_pos.le
      have hk_pos : 1 ≤ k := by omega
      let S : Finset (Finset (Fin n)) := Finset.powersetCard k Finset.univ
      rw [ite_eq_left hm_pos]
      change ∑ s ∈ S, (∑ v ∈ s, w v) * f ((∑ v ∈ s, w v * x v) / ∑ v ∈ s, w v) ≤ _
      let a : Fin n → ℝ := fun _ ↦ (binom (n - 2 : ℤ) (m - 1) : ℝ)
      let a₀ : ℝ := (binom (n - 2 : ℤ) (m - 2) : ℝ)
      let b : Finset (Fin n) → ℝ := fun _ ↦ (1 : ℝ)
      let r : Finset (Fin n) → Fin n → ℝ := fun s i ↦ if i ∈ s then 1 else 0
      have hr : ∀ s ∈ S, ∀ i, 0 ≤ r s i := fun _ _ _ ↦ by
        dsimp only [r]
        split_ifs <;> norm_num
      have hb : ∀ s ∈ S, 0 ≤ b s := fun _ _ ↦ zero_le_one
      have heq : ∀ i : Fin n, a i + a₀ = ∑ s ∈ S, b s * r s i := by
        intro i
        have hsum_r : ∑ s ∈ S, b s * r s i =
            ((S.filter (fun s ↦ i ∈ s)).card : ℝ) := by
          simp only [b, one_mul, r, Finset.sum_boole]
        rw [hsum_r]
        have hcard : (S.filter (fun s ↦ i ∈ s)).card = Nat.choose (n - 1) (k - 1) :=
          card_powersetCard_mem hk_pos i
        rw [hcard]
        have hbinom : binom (n - 2 : ℤ) (m - 1) + binom (n - 2 : ℤ) (m - 2) =
            (Nat.choose (n - 1) (k - 1) : ℤ) := by
          have hn1 : ((n - 1 : ℕ) : ℤ) = (n - 2 : ℤ) + 1 := by omega
          have hm1 : m - 1 = (m - 2) + 1 := by ring
          have hk1 : ((k - 1 : ℕ) : ℤ) = m - 1 := by omega
          rw [hm1, add_comm (binom (n - 2 : ℤ) ((m - 2) + 1)) _,
            ← binom_add_one (n - 2 : ℤ) (m - 2), ← hn1, ← hm1, ← hk1, binom_natCast]
        have hbinomR : (a i + a₀) = ((Nat.choose (n - 1) (k - 1) : ℤ) : ℝ) := by
          dsimp only [a, a₀]
          exact_mod_cast hbinom
        simpa using hbinomR
      have hdiff : ∀ i j : Fin n, i ≠ j →
          ∑ s ∈ S, b s * |r s i - r s j| ≤ a i + a j := by
        intro i j hij
        have hterm : ∀ s ∈ S, b s * |r s i - r s j| =
            (if i ∈ s ∧ j ∉ s then (1 : ℝ) else 0) +
              (if j ∈ s ∧ i ∉ s then (1 : ℝ) else 0) := by
          intro s _
          dsimp only [b, r]
          by_cases hi : i ∈ s <;> by_cases hj : j ∈ s <;> simp [hi, hj]
        rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_boole, Finset.sum_boole]
        have hc1 : (S.filter (fun s ↦ i ∈ s ∧ j ∉ s)).card = Nat.choose (n - 2) (k - 1) :=
          card_powersetCard_mem_notMem hk_pos hij
        have hc2 : (S.filter (fun s ↦ j ∈ s ∧ i ∉ s)).card = Nat.choose (n - 2) (k - 1) :=
          card_powersetCard_mem_notMem hk_pos hij.symm
        rw [hc1, hc2]
        have hcast_binom : (Nat.choose (n - 2) (k - 1) : ℤ) =
            binom (n - 2 : ℤ) (m - 1) := by
          have hn2 : ((n - 2 : ℕ) : ℤ) = (n : ℤ) - 2 := by omega
          have hk1 : ((k - 1 : ℕ) : ℤ) = m - 1 := by omega
          rw [← binom_natCast, hn2, hk1]
        have hcast_binomR : ((Nat.choose (n - 2) (k - 1) : ℕ) : ℝ) =
            (binom (n - 2 : ℤ) (m - 1) : ℝ) := by
          exact_mod_cast hcast_binom
        rw [hcast_binomR]
      have hrw_eq : ∀ s : Finset (Fin n), ∑ v : Fin n, r s v * w v = ∑ v ∈ s, w v := by
        intro s
        simp only [r, ite_mul, one_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter]
      have hrwx_eq : ∀ s : Finset (Fin n),
          ∑ v : Fin n, r s v * w v * x v = ∑ v ∈ s, w v * x v := by
        intro s
        have hterm : ∀ v : Fin n, r s v * w v * x v = if v ∈ s then w v * x v else 0 := by
          intro v
          dsimp only [r]
          split_ifs <;> ring
        simp only [hterm, Finset.sum_ite_mem, Finset.univ_inter]
      have hrw_sum : ∀ s ∈ S, ∑ v, r s v * w v ≠ 0 := by
        intro s hs
        rw [hrw_eq s]
        exact hw_sub s (by rw [ite_eq_left hm_pos]; exact hs)
      have hcrit :=
        popoviciu_criterion S a w x a₀ r b hr hb heq hdiff hf hw hw_sum hrw_sum hx
      have hLHS_congr :
          ∑ s ∈ S, b s * (∑ v, r s v * w v) *
              f ((∑ v, r s v * w v * x v) / ∑ v, r s v * w v) =
            ∑ s ∈ S, (∑ v ∈ s, w v) * f ((∑ v ∈ s, w v * x v) / ∑ v ∈ s, w v) := by
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [hrw_eq s, hrwx_eq s]
        dsimp only [b]
        rw [one_mul]
      have hRHS1_congr :
          ∑ i, a i * w i * f (x i) =
            (binom (n - 2 : ℤ) (m - 1) : ℝ) * ∑ i, w i * f (x i) := by
        dsimp only [a]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hLHS_congr, hRHS1_congr] at hcrit
      exact hcrit
    · rcases le_or_gt m 0 with hm0 | hm_pos
      · have hm_not_pos : ¬ 0 < m := by omega
        have h1 : binom (n - 2 : ℤ) (m - 1) = 0 := binom_of_neg _ (by omega)
        have h2 : binom (n - 2 : ℤ) (m - 2) = 0 := binom_of_neg _ (by omega)
        rw [ite_eq_right hm_not_pos, Finset.sum_empty, h1, h2]
        simp
      · have hnm : (n : ℤ) < m := by omega
        have hcard_lt : (Finset.univ : Finset (Fin n)).card < m.toNat := by
          simp only [Finset.card_univ, Fintype.card_fin]
          omega
        have hn2 : (n - 2 : ℤ) = ((n - 2 : ℕ) : ℤ) := by omega
        have h1 : binom (n - 2 : ℤ) (m - 1) = 0 := by
          rw [hn2]
          exact binom_eq_zero_of_lt (by omega)
        have h2 : binom (n - 2 : ℤ) (m - 2) = 0 := by
          rw [hn2]
          exact binom_eq_zero_of_lt (by omega)
        rw [ite_eq_left hm_pos, Finset.powersetCard_eq_empty.mpr hcard_lt, Finset.sum_empty, h1, h2]
        simp

/-- **Generalized unweighted Popoviciu inequality (Yufei Zhao)**: for a function `f : ℝ → ℝ`
convex on `I ⊆ ℝ`, points `x : Fin n → ℝ` in `I`, and any integer `m : ℤ`,
`∑ s ∈ S, (m : ℝ) * f ((∑ v ∈ s, x v) / (m : ℝ)) ≤`
`binom (n - 2) (m - 1) * ∑ i, f (x i) + binom (n - 2) (m - 2) * (n : ℝ) *`
`f ((∑ v, x v) / n)`, where `S` is the finset of `m`-element subsets of `Fin n`. -/
theorem popoviciu_generalized {n : ℕ} {I : Set ℝ} {f : ℝ → ℝ}
    {x : Fin n → ℝ} (m : ℤ) (hf : ConvexOn ℝ I f) (hx : ∀ i, x i ∈ I) :
    ∑ s ∈ (if 0 < m then Finset.powersetCard m.toNat (Finset.univ : Finset (Fin n)) else ∅),
        (m : ℝ) * f ((∑ v ∈ s, x v) / (m : ℝ)) ≤
      (binom (n - 2 : ℤ) (m - 1) : ℝ) * ∑ i, f (x i) +
        (binom (n - 2 : ℤ) (m - 2) : ℝ) * (n : ℝ) * f ((∑ v, x v) / (n : ℝ)) := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · by_cases hm : 0 < m
    · have hcard : (Finset.univ : Finset (Fin 0)).card < m.toNat := by
        simp only [Finset.card_univ, Fintype.card_fin]
        omega
      rw [ite_eq_left hm, Finset.powersetCard_eq_empty.mpr hcard]
      simp
    · simp [hm]
  · have hw_sum : ∑ _v : Fin n, (1 : ℝ) ≠ 0 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
        Nat.cast_ne_zero]
      exact hn.ne'
    have hw_sub : ∀ s ∈ (if 0 < m then Finset.powersetCard m.toNat (Finset.univ : Finset (Fin n))
        else ∅), ∑ _v ∈ s, (1 : ℝ) ≠ 0 := by
      intro s hs
      split_ifs at hs with hm
      · rw [Finset.mem_powersetCard] at hs
        simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.cast_ne_zero]
        rw [hs.2]
        omega
      · simp at hs
    have hwt := popoviciu_generalized_weighted m hf hx (w := fun _ ↦ (1 : ℝ))
      (fun _ ↦ zero_le_one) hw_sum hw_sub
    have hLHS :
        ∑ s ∈ (if 0 < m then Finset.powersetCard m.toNat (Finset.univ : Finset (Fin n)) else ∅),
            (∑ _v ∈ s, (1 : ℝ)) * f ((∑ v ∈ s, (1 : ℝ) * x v) / ∑ _v ∈ s, (1 : ℝ)) =
          ∑ s ∈ (if 0 < m then Finset.powersetCard m.toNat (Finset.univ : Finset (Fin n))
              else ∅), (m : ℝ) * f ((∑ v ∈ s, x v) / (m : ℝ)) := by
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      split_ifs at hs with hm
      · rw [Finset.mem_powersetCard] at hs
        have hcard_eq : (s.card : ℝ) = (m : ℝ) := by
          have : (s.card : ℤ) = m := by rw [hs.2]; exact Int.toNat_of_nonneg hm.le
          exact_mod_cast this
        simp only [Finset.sum_const, nsmul_eq_mul, mul_one, one_mul, hcard_eq]
      · simp at hs
    rw [hLHS] at hwt
    simpa only [one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one] using hwt

/-- **Cîrtoaje's $m = 2$ Popoviciu inequality**: for `f : ℝ → ℝ` convex on `I ⊆ ℝ` and points
`x : Fin n → ℝ` in `I`,
`∑ i, ∑ j ∈ Finset.Ioi i, 2 * f ((x i + x j) / 2) ≤`
`((n : ℝ) - 2) * ∑ i, f (x i) + (n : ℝ) * f ((∑ v, x v) / n)`. -/
theorem popoviciu_cirtoaje_two {n : ℕ} {I : Set ℝ} {f : ℝ → ℝ} {x : Fin n → ℝ}
    (hf : ConvexOn ℝ I f) (hx : ∀ i, x i ∈ I) :
    ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, 2 * f ((x i + x j) / 2) ≤
      ((n : ℝ) - 2) * ∑ i, f (x i) + (n : ℝ) * f ((∑ v, x v) / (n : ℝ)) := by
  classical
  have h5a := popoviciu_generalized (x := x) 2 hf hx
  have h1 : (binom (n - 2 : ℤ) ((2 : ℤ) - 1) : ℝ) = (n : ℝ) - 2 := by
    have : ((2 : ℤ) - 1) = 1 := rfl
    rw [this, binom_one_right]
    simp
  have h2 : (binom (n - 2 : ℤ) ((2 : ℤ) - 2) : ℝ) = 1 := by
    have : ((2 : ℤ) - 2) = 0 := rfl
    rw [this, binom_zero_right]
    simp
  have htoNat2 : (2 : ℤ).toNat = 2 := rfl
  rw [ite_eq_left (by norm_num : (0 : ℤ) < 2), htoNat2, h1, h2, one_mul] at h5a
  have hLHS :
      ∑ s ∈ Finset.powersetCard 2 (Finset.univ : Finset (Fin n)),
          ((2 : ℤ) : ℝ) * f ((∑ v ∈ s, x v) / ((2 : ℤ) : ℝ)) =
        ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, 2 * f ((x i + x j) / 2) := by
    let T : Finset ((_ : Fin n) × Fin n) := Finset.univ.sigma fun i ↦ Finset.Ioi i
    have hsigma :
        ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, 2 * f ((x i + x j) / 2) =
          ∑ p ∈ T, 2 * f ((x p.1 + x p.2) / 2) := by
      rw [Finset.sum_sigma']
    rw [hsigma]
    refine (Finset.sum_bij (s := T) (t := Finset.powersetCard 2 (Finset.univ : Finset (Fin n)))
      (fun p _ ↦ ({p.1, p.2} : Finset (Fin n))) ?_ ?_ ?_ ?_).symm
    · intro p hp
      rw [Finset.mem_sigma] at hp
      have hij : p.1 ≠ p.2 := (Finset.mem_Ioi.mp hp.2).ne
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, Finset.card_pair hij⟩
    · rintro ⟨a₁, b₁⟩ hp₁ ⟨a₂, b₂⟩ hp₂ h
      rw [Finset.mem_sigma] at hp₁ hp₂
      have h1lt : a₁ < b₁ := Finset.mem_Ioi.mp hp₁.2
      have h2lt : a₂ < b₂ := Finset.mem_Ioi.mp hp₂.2
      have hp1_mem : a₁ ∈ ({a₂, b₂} : Finset (Fin n)) := h ▸ Finset.mem_insert_self _ _
      have hp2_mem : b₁ ∈ ({a₂, b₂} : Finset (Fin n)) :=
        h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      have hq1_mem : a₂ ∈ ({a₁, b₁} : Finset (Fin n)) :=
        h.symm ▸ Finset.mem_insert_self _ _
      have hq2_mem : b₂ ∈ ({a₁, b₁} : Finset (Fin n)) :=
        h.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp1_mem hp2_mem hq1_mem hq2_mem
      have ha : a₁ = a₂ := by omega
      have hb : b₁ = b₂ := by omega
      subst ha hb
      rfl
    · intro s hs
      rw [Finset.mem_powersetCard] at hs
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hs.2
      rcases lt_or_gt_of_ne hab with hlt | hlt
      · refine ⟨⟨a, b⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_Ioi.mpr hlt⟩, rfl⟩
      · refine ⟨⟨b, a⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_Ioi.mpr hlt⟩,
          Finset.pair_comm b a⟩
    · intro p hp
      rw [Finset.mem_sigma] at hp
      have hij : p.1 ≠ p.2 := (Finset.mem_Ioi.mp hp.2).ne
      simp only [Int.cast_ofNat, Finset.sum_pair hij]
  rw [← hLHS]
  exact h5a

/-- **Cîrtoaje's $m = n - 1$ Popoviciu inequality**: for `f : ℝ → ℝ` convex on `I ⊆ ℝ` and points
`x : Fin n → ℝ` in `I`,
`∑ j, ((n : ℝ) - 1) * f ((∑ i ∈ Finset.univ.erase j, x i) / ((n : ℝ) - 1)) ≤`
`∑ i, f (x i) + (n : ℝ) * ((n : ℝ) - 2) * f ((∑ v, x v) / n)`. -/
theorem popoviciu_cirtoaje_pred {n : ℕ} {I : Set ℝ} {f : ℝ → ℝ} {x : Fin n → ℝ}
    (hf : ConvexOn ℝ I f) (hx : ∀ i, x i ∈ I) :
    ∑ j : Fin n, ((n : ℝ) - 1) * f ((∑ i ∈ Finset.univ.erase j, x i) / ((n : ℝ) - 1)) ≤
      ∑ i, f (x i) + (n : ℝ) * ((n : ℝ) - 2) * f ((∑ v, x v) / (n : ℝ)) := by
  classical
  rcases Nat.lt_trichotomy n 1 with hn0 | rfl | hn2
  · obtain rfl : n = 0 := by omega
    simp
  · simp [Finset.sum_singleton]
    ring_nf
    exact le_rfl
  · have hm_pos : (0 : ℤ) < (n : ℤ) - 1 := by omega
    have h5a := popoviciu_generalized (x := x) ((n : ℤ) - 1) hf hx
    have h1 : binom ((n : ℤ) - 2) (((n : ℤ) - 1) - 1) = 1 := by
      have hn2 : ((n - 2 : ℕ) : ℤ) = (n : ℤ) - 2 := by omega
      have hk : ((n : ℤ) - 1) - 1 = ((n - 2 : ℕ) : ℤ) := by omega
      rw [← hn2, hk, binom_natCast, Nat.choose_self]
      rfl
    have h2 : binom ((n : ℤ) - 2) (((n : ℤ) - 1) - 2) = (n : ℤ) - 2 := by
      rcases eq_or_ne n 2 with rfl | hn3
      · simp
      · have hn2 : ((n - 2 : ℕ) : ℤ) = (n : ℤ) - 2 := by omega
        have hk : ((n : ℤ) - 1) - 2 = ((n - 3 : ℕ) : ℤ) := by omega
        have hsub : n - 3 = (n - 2) - 1 := by omega
        rw [← hn2, hk, binom_natCast, hsub, Nat.choose_symm (by omega), Nat.choose_one_right]
    rw [ite_eq_left hm_pos, h1, h2] at h5a
    have hLHS :
        ∑ s ∈ Finset.powersetCard ((n : ℤ) - 1).toNat (Finset.univ : Finset (Fin n)),
            (((n : ℤ) - 1 : ℤ) : ℝ) * f ((∑ v ∈ s, x v) / (((n : ℤ) - 1 : ℤ) : ℝ)) =
          ∑ j : Fin n, ((n : ℝ) - 1) * f ((∑ i ∈ Finset.univ.erase j, x i) / ((n : ℝ) - 1)) := by
      have hm_nat : ((n : ℤ) - 1).toNat = n - 1 := by omega
      rw [hm_nat]
      refine (Finset.sum_bij (s := Finset.univ)
        (t := Finset.powersetCard (n - 1) (Finset.univ : Finset (Fin n)))
        (fun j _ ↦ (Finset.univ : Finset (Fin n)).erase j) ?_ ?_ ?_ ?_).symm
      · intro j _
        rw [Finset.mem_powersetCard]
        refine ⟨Finset.subset_univ _, ?_⟩
        rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
      · intro j₁ _ j₂ _ h
        by_contra hne
        have hj1 : j₁ ∈ (Finset.univ : Finset (Fin n)).erase j₂ :=
          Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j₁⟩
        rw [← h] at hj1
        exact Finset.notMem_erase j₁ Finset.univ hj1
      · intro s hs
        rw [Finset.mem_powersetCard] at hs
        have hcomp : (Finset.univ \ s).card = 1 := by
          rw [Finset.card_sdiff_of_subset hs.1, Finset.card_univ, Fintype.card_fin, hs.2]
          omega
        obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hcomp
        refine ⟨j, Finset.mem_univ j, ?_⟩
        ext i
        simp only [Finset.mem_erase, Finset.mem_univ, and_true]
        have hi_iff : i ∉ s ↔ i = j := by
          have : i ∈ Finset.univ \ s ↔ i ∈ ({j} : Finset (Fin n)) := by rw [hj]
          simpa using this
        exact (not_iff_not.mp (by simpa [not_not] using hi_iff)).symm
      · intro j _
        simp
    rw [hLHS] at h5a
    push_cast at h5a
    linarith

/-- **Weighted Popoviciu inequality ($n = 3$)**: for `f : ℝ → ℝ` convex on `I ⊆ ℝ`,
`x₁, x₂, x₃ ∈ I`, and nonnegative reals `w₁, w₂, w₃` with `w₂ + w₃ ≠ 0`, `w₃ + w₁ ≠ 0`, and
`w₁ + w₂ ≠ 0`,
`(w₂ + w₃) * f ((w₂ * x₂ + w₃ * x₃) / (w₂ + w₃)) +`
`(w₃ + w₁) * f ((w₃ * x₃ + w₁ * x₁) / (w₃ + w₁)) +`
`(w₁ + w₂) * f ((w₁ * x₁ + w₂ * x₂) / (w₁ + w₂)) ≤`
`w₁ * f x₁ + w₂ * f x₂ + w₃ * f x₃ +`
`(w₁ + w₂ + w₃) * f ((w₁ * x₁ + w₂ * x₂ + w₃ * x₃) / (w₁ + w₂ + w₃))`. -/
theorem popoviciu_weighted_three {I : Set ℝ} {f : ℝ → ℝ}
    {x₁ x₂ x₃ w₁ w₂ w₃ : ℝ} (hf : ConvexOn ℝ I f)
    (hx₁ : x₁ ∈ I) (hx₂ : x₂ ∈ I) (hx₃ : x₃ ∈ I)
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hw₃ : 0 ≤ w₃)
    (hw₂₃ : w₂ + w₃ ≠ 0) (hw₃₁ : w₃ + w₁ ≠ 0) (hw₁₂ : w₁ + w₂ ≠ 0) :
    (w₂ + w₃) * f ((w₂ * x₂ + w₃ * x₃) / (w₂ + w₃)) +
        (w₃ + w₁) * f ((w₃ * x₃ + w₁ * x₁) / (w₃ + w₁)) +
        (w₁ + w₂) * f ((w₁ * x₁ + w₂ * x₂) / (w₁ + w₂)) ≤
      w₁ * f x₁ + w₂ * f x₂ + w₃ * f x₃ +
        (w₁ + w₂ + w₃) * f ((w₁ * x₁ + w₂ * x₂ + w₃ * x₃) / (w₁ + w₂ + w₃)) := by
  let x : Fin 3 → ℝ := ![x₁, x₂, x₃]
  let w : Fin 3 → ℝ := ![w₁, w₂, w₃]
  have hx0 : x 0 = x₁ := rfl
  have hx1 : x 1 = x₂ := rfl
  have hx2 : x 2 = x₃ := rfl
  have hw0 : w 0 = w₁ := rfl
  have hw1 : w 1 = w₂ := rfl
  have hw2 : w 2 = w₃ := rfl
  have hx : ∀ i : Fin 3, x i ∈ I := fun i ↦ by
    fin_cases i
    · exact hx₁
    · exact hx₂
    · exact hx₃
  have hw : ∀ i : Fin 3, 0 ≤ w i := fun i ↦ by
    fin_cases i
    · exact hw₁
    · exact hw₂
    · exact hw₃
  have hw_sum : ∑ v : Fin 3, w v ≠ 0 := by
    rw [Fin.sum_univ_three, hw0, hw1, hw2]
    linarith [lt_of_le_of_ne (add_nonneg hw₁ hw₂) hw₁₂.symm]
  have hS :
      (Finset.powersetCard 2 (Finset.univ : Finset (Fin 3))) =
        {({0, 1} : Finset (Fin 3)), {0, 2}, {1, 2}} := by
    decide
  have htoNat2 : (2 : ℤ).toNat = 2 := rfl
  have hw_sub :
      ∀ s ∈ (if 0 < (2 : ℤ) then Finset.powersetCard (2 : ℤ).toNat (Finset.univ : Finset (Fin 3))
          else ∅), ∑ v ∈ s, w v ≠ 0 := by
    intro s hs
    rw [ite_eq_left (by norm_num), htoNat2, hS] at hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl
    · rw [Finset.sum_pair (by decide), hw0, hw1]
      exact hw₁₂
    · rw [Finset.sum_pair (by decide), hw0, hw2, add_comm]
      exact hw₃₁
    · rw [Finset.sum_pair (by decide), hw1, hw2]
      exact hw₂₃
  have h1 : binom ((3 : ℕ) - 2 : ℤ) ((2 : ℤ) - 1) = 1 := by decide
  have h2 : binom ((3 : ℕ) - 2 : ℤ) ((2 : ℤ) - 2) = 1 := by decide
  have h01 : ({0, 1} : Finset (Fin 3)) ∉ ({({0, 2} : Finset (Fin 3)), {1, 2}} : Finset _) := by
    decide
  have h02 : ({0, 2} : Finset (Fin 3)) ≠ ({1, 2} : Finset (Fin 3)) := by decide
  have hsum_01 : ∑ v ∈ ({0, 1} : Finset (Fin 3)), w v = w₁ + w₂ := by
    rw [Finset.sum_pair (by decide), hw0, hw1]
  have hsum_02 : ∑ v ∈ ({0, 2} : Finset (Fin 3)), w v = w₃ + w₁ := by
    rw [Finset.sum_pair (by decide), hw0, hw2, add_comm]
  have hsum_12 : ∑ v ∈ ({1, 2} : Finset (Fin 3)), w v = w₂ + w₃ := by
    rw [Finset.sum_pair (by decide), hw1, hw2]
  have hsumx_01 : ∑ v ∈ ({0, 1} : Finset (Fin 3)), w v * x v = w₁ * x₁ + w₂ * x₂ := by
    rw [Finset.sum_pair (by decide), hw0, hw1, hx0, hx1]
  have hsumx_02 : ∑ v ∈ ({0, 2} : Finset (Fin 3)), w v * x v = w₃ * x₃ + w₁ * x₁ := by
    rw [Finset.sum_pair (by decide), hw0, hw2, hx0, hx2, add_comm]
  have hsumx_12 : ∑ v ∈ ({1, 2} : Finset (Fin 3)), w v * x v = w₂ * x₂ + w₃ * x₃ := by
    rw [Finset.sum_pair (by decide), hw1, hw2, hx1, hx2]
  have hRHS_eq :
      ∑ s ∈ ({({0, 1} : Finset (Fin 3)), {0, 2}, {1, 2}} : Finset (Finset (Fin 3))),
          (∑ v ∈ s, w v) * f ((∑ v ∈ s, w v * x v) / ∑ v ∈ s, w v) =
        (w₂ + w₃) * f ((w₂ * x₂ + w₃ * x₃) / (w₂ + w₃)) +
          (w₃ + w₁) * f ((w₃ * x₃ + w₁ * x₁) / (w₃ + w₁)) +
          (w₁ + w₂) * f ((w₁ * x₁ + w₂ * x₂) / (w₁ + w₂)) := by
    rw [Finset.sum_insert h01, Finset.sum_insert (Finset.notMem_singleton.mpr h02),
      Finset.sum_singleton, hsum_01, hsum_02, hsum_12, hsumx_01, hsumx_02, hsumx_12]
    ring
  have h5b := popoviciu_generalized_weighted 2 hf hx hw hw_sum hw_sub
  rw [ite_eq_left (by norm_num : (0 : ℤ) < 2), htoNat2, hS, h1, h2, hRHS_eq] at h5b
  simp only [Int.cast_one, one_mul, Fin.sum_univ_three, hw0, hw1, hw2, hx0, hx1, hx2] at h5b
  linarith

/-- **Classical Popoviciu inequality ($n = 3$)**: for `f : ℝ → ℝ` convex on `I ⊆ ℝ` and points
`x₁, x₂, x₃ ∈ I`,
`2 * f ((x₂ + x₃) / 2) + 2 * f ((x₃ + x₁) / 2) + 2 * f ((x₁ + x₂) / 2) ≤`
`f x₁ + f x₂ + f x₃ + 3 * f ((x₁ + x₂ + x₃) / 3)`. -/
theorem popoviciu_three {I : Set ℝ} {f : ℝ → ℝ} {x₁ x₂ x₃ : ℝ}
    (hf : ConvexOn ℝ I f) (hx₁ : x₁ ∈ I) (hx₂ : x₂ ∈ I) (hx₃ : x₃ ∈ I) :
    2 * f ((x₂ + x₃) / 2) + 2 * f ((x₃ + x₁) / 2) + 2 * f ((x₁ + x₂) / 2) ≤
      f x₁ + f x₂ + f x₃ + 3 * f ((x₁ + x₂ + x₃) / 3) := by
  have hw := popoviciu_weighted_three hf hx₁ hx₂ hx₃ (w₁ := 1) (w₂ := 1) (w₃ := 1)
    zero_le_one zero_le_one zero_le_one (by norm_num) (by norm_num) (by norm_num)
  norm_num only [one_mul] at hw
  exact hw

/-- Joint intended-domain non-vacuity witness for `popoviciu_generalized_weighted` on
`n = 4`, `m = 2` with non-uniform positive weights `w = ![1, 2, 3, 4]`, non-degenerate interval
`I = Set.Icc (-1 : ℝ) 5`, non-affine convex function `f = fun t ↦ t ^ 2`, and points
`x = ![0, 1, 2, 4]`, satisfying all hypotheses simultaneously and exhibiting strict inequality. -/
private lemma popoviciu_generalized_weighted_joint_witness :
    let I : Set ℝ := Set.Icc (-1 : ℝ) 5
    let f : ℝ → ℝ := fun t ↦ t ^ 2
    let x : Fin 4 → ℝ := ![0, 1, 2, 4]
    let w : Fin 4 → ℝ := ![1, 2, 3, 4]
    let S := Finset.powersetCard 2 (Finset.univ : Finset (Fin 4))
    ConvexOn ℝ I f ∧ (∀ i, x i ∈ I) ∧ (∀ i, 0 ≤ w i) ∧ (∑ v, w v ≠ 0) ∧
      (∀ s ∈ S, ∑ v ∈ s, w v ≠ 0) ∧
      (∑ s ∈ S, (∑ v ∈ s, w v) * f ((∑ v ∈ s, w v * x v) / ∑ v ∈ s, w v) <
        (binom (4 - 2 : ℤ) (2 - 1) : ℝ) * ∑ i, w i * f (x i) +
          (binom (4 - 2 : ℤ) (2 - 2) : ℝ) * (∑ v, w v) *
            f ((∑ v, w v * x v) / ∑ v, w v)) ∧
      (∑ s ∈ S, (∑ v ∈ s, w v) * f ((∑ v ∈ s, w v * x v) / ∑ v ∈ s, w v) ≤
        (binom (4 - 2 : ℤ) (2 - 1) : ℝ) * ∑ i, w i * f (x i) +
          (binom (4 - 2 : ℤ) (2 - 2) : ℝ) * (∑ v, w v) *
            f ((∑ v, w v * x v) / ∑ v, w v)) := by
  intro I f x w S
  have hx0 : x 0 = 0 := rfl
  have hx1 : x 1 = 1 := rfl
  have hx2 : x 2 = 2 := rfl
  have hx3 : x 3 = 4 := rfl
  have hw0 : w 0 = 1 := rfl
  have hw1 : w 1 = 2 := rfl
  have hw2 : w 2 = 3 := rfl
  have hw3 : w 3 = 4 := rfl
  have hf : ConvexOn ℝ I f := by
    refine ⟨convex_Icc (-1 : ℝ) 5, fun y₁ _ y₂ _ p q hp hq hpq ↦ ?_⟩
    simp only [smul_eq_mul, f]
    have hid : p * y₁ ^ 2 + q * y₂ ^ 2 - (p * y₁ + q * y₂) ^ 2 =
        p * q * (y₁ - y₂) ^ 2 + (1 - (p + q)) * (p * y₁ ^ 2 + q * y₂ ^ 2) := by ring
    have hrem : 1 - (p + q) = 0 := by linarith
    rw [hrem, zero_mul, add_zero] at hid
    have hnn : 0 ≤ p * q * (y₁ - y₂) ^ 2 := mul_nonneg (mul_nonneg hp hq) (sq_nonneg _)
    linarith
  have hx : ∀ i, x i ∈ I := fun i ↦ by
    fin_cases i <;> constructor <;> norm_num [x]
  have hw : ∀ i, 0 ≤ w i := fun i ↦ by
    fin_cases i <;> norm_num [w]
  have hw_sum : ∑ v, w v ≠ 0 := by norm_num [Fin.sum_univ_four, hw0, hw1, hw2, hw3]
  have hw_sub : ∀ s ∈ S, ∑ v ∈ s, w v ≠ 0 := by
    intro s hs
    have hS : S = {({0, 1} : Finset (Fin 4)), {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3}} := by
      decide
    rw [hS] at hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [Finset.sum_pair, hw0, hw1, hw2, hw3]
  have htoNat2 : (2 : ℤ).toNat = 2 := rfl
  have hle := popoviciu_generalized_weighted 2 hf hx hw hw_sum
    (by simpa only [ite_eq_left (by norm_num : (0 : ℤ) < 2), htoNat2] using hw_sub)
  rw [ite_eq_left (by norm_num : (0 : ℤ) < 2), htoNat2] at hle
  have h42 : ((4 : ℕ) : ℤ) - 2 = (4 - 2 : ℤ) := rfl
  rw [h42] at hle
  have hlt :
      ∑ s ∈ S, (∑ v ∈ s, w v) * f ((∑ v ∈ s, w v * x v) / ∑ v ∈ s, w v) <
        (binom (4 - 2 : ℤ) (2 - 1) : ℝ) * ∑ i, w i * f (x i) +
          (binom (4 - 2 : ℤ) (2 - 2) : ℝ) * (∑ v, w v) *
            f ((∑ v, w v * x v) / ∑ v, w v) := by
    have hS : S = {({0, 1} : Finset (Fin 4)), {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3}} := by
      decide
    have h1 : binom (4 - 2 : ℤ) (2 - 1) = 2 := by decide
    have h2 : binom (4 - 2 : ℤ) (2 - 2) = 1 := by decide
    have h01 : ({0, 1} : Finset (Fin 4)) ∉
        ({({0, 2} : Finset (Fin 4)), {0, 3}, {1, 2}, {1, 3}, {2, 3}} : Finset _) := by decide
    have h02 : ({0, 2} : Finset (Fin 4)) ∉
        ({({0, 3} : Finset (Fin 4)), {1, 2}, {1, 3}, {2, 3}} : Finset _) := by decide
    have h03 : ({0, 3} : Finset (Fin 4)) ∉
        ({({1, 2} : Finset (Fin 4)), {1, 3}, {2, 3}} : Finset _) := by decide
    have h12 : ({1, 2} : Finset (Fin 4)) ∉
        ({({1, 3} : Finset (Fin 4)), {2, 3}} : Finset _) := by decide
    have h13 : ({1, 3} : Finset (Fin 4)) ≠ ({2, 3} : Finset (Fin 4)) := by decide
    rw [hS, h1, h2, Finset.sum_insert h01, Finset.sum_insert h02, Finset.sum_insert h03,
      Finset.sum_insert h12, Finset.sum_insert (Finset.notMem_singleton.mpr h13),
      Finset.sum_singleton]
    simp only [Finset.sum_pair (by decide : (0 : Fin 4) ≠ 1),
      Finset.sum_pair (by decide : (0 : Fin 4) ≠ 2),
      Finset.sum_pair (by decide : (0 : Fin 4) ≠ 3),
      Finset.sum_pair (by decide : (1 : Fin 4) ≠ 2),
      Finset.sum_pair (by decide : (1 : Fin 4) ≠ 3),
      Finset.sum_pair (by decide : (2 : Fin 4) ≠ 3),
      Fin.sum_univ_four, f, hw0, hw1, hw2, hw3, hx0, hx1, hx2, hx3]
    norm_num
  exact ⟨hf, hx, hw, hw_sum, hw_sub, hlt, hle⟩

end Papers.arxiv_0803_2958

end
