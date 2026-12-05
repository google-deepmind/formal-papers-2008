module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Braverman, Kai-Min Chung, Zhenming
   Liu, Michael Mitzenmacher, Rafail Ostrovsky, "AMS Without 4-Wise Independence on Product
   Domains", arXiv:0806.4790, https://arxiv.org/abs/0806.4790. Original paper copyright (c) 2008
   the author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Probability.KWiseIndependent
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Finset.Density
public import Mathlib.Data.Fintype.Pi
import CslibFrontier.Foundations.Data.Finset.ExpectPi
import CslibFrontier.Probability.KWiseIndependent.TugOfWar
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions and Product Sketch Moments (`arXiv:0806.4790`, Sections 2–4)

This module defines the streaming empirical distribution model, the 4-wise independent hash family
interface, and the product-domain AMS sketch `Y = (∑ p, v p * H p)^2` from Braverman, Chung, Liu,
Mitzenmacher, and Ostrovsky, *"AMS Without 4-Wise Independence on Product Domains"*
(`arXiv:0806.4790`, `main.tex:217-262`, `504-578`).

## Main definitions

* `Papers.arxiv_0806_4790.empiricalProb`: empirical joint distribution `Pr[ω] = f(ω) / m` of a
  stream `s : List (Fin k → Fin n)`.
* `Papers.arxiv_0806_4790.marginalProb`, `Papers.arxiv_0806_4790.productMarginalProb`:
  empirical coordinate marginals `Pr_i[ω_i]` and their tensor product.
* `Papers.arxiv_0806_4790.independenceDiffVec`: the difference vector
  `v_ω = Pr[ω] - ∏ i, Pr_i[ω_i]` (`main.tex:245`).
* `Papers.arxiv_0806_4790.sqL2Norm`, `Papers.arxiv_0806_4790.l2Norm`: squared and unsquared
  `ℓ₂` norms (`main.tex:246-248`, Eq. `\ref{eqn:alpha}`).
* `Papers.arxiv_0806_4790.IsFourWiseDistinct`: literal 4-distinct-point definition of 4-wise
  independence (`main.tex:256-260`, Definition 1), proven equivalent to
  `Cslib.Probability.IsKWiseIndependentHash 4` whenever `|X| ≥ 4` and `|Y| = 2`.
* `Papers.arxiv_0806_4790.productHash`, `Papers.arxiv_0806_4790.productSketch`: the product
  sign hash `H(p) = ∏ j, sgn (h (θ j) (p j))` and squared linear sketch `Y`.
* `Papers.arxiv_0806_4790.bitSign`, `Papers.arxiv_0806_4790.bitSignReal`: canonical `±1` sign
  map on `Fin (2 ^ 1)` for instantiating `Cslib.Probability.trinomialPolyHash`.

## Main results

* `Papers.arxiv_0806_4790.isFourWiseDistinct_of_isKWiseIndependentHash`,
  `Papers.arxiv_0806_4790.isKWiseIndependentHash_four_of_isFourWiseDistinct`: exact equivalence
  between Definition 1 (`main.tex:256-260`) and `Cslib.Probability.IsKWiseIndependentHash 4`.
* `Papers.arxiv_0806_4790.sqL2Norm_independenceDiffVec_le_half_two`: for `k = 2`, `‖v‖² ≤ 1 / 2`.
* `Papers.arxiv_0806_4790.expect_productSketch`: unbiasedness `𝔼[Y] = ‖v‖²` for every `k`.
* `Papers.arxiv_0806_4790.expect_sq_productSketch_const`,
  `Papers.arxiv_0806_4790.variance_productSketch_const`: exact closed-form fourth moment and
  variance on constant vectors (`main.tex:466-478`, `515`).
-/

public section

namespace Papers.arxiv_0806_4790

open Finset Fintype Cslib.Probability
open scoped BigOperators

/-! ### Empirical joint and marginal distributions on `[n]^k` (`main.tex:220-250`) -/

/-- The empirical joint probability `Pr[ω] = f(ω) / m` of `ω : Fin k → Fin n` in a stream `s`
(`main.tex:226-230`). For non-empty streams `s ≠ []`, these probabilities sum to `1`. -/
noncomputable def empiricalProb {k n : ℕ} (s : List (Fin k → Fin n)) (ω : Fin k → Fin n) : ℝ :=
  (s.count ω : ℝ) / (s.length : ℝ)

/-- The empirical marginal probability `Pr_j[x] = f_j(x) / m` of value `x : Fin n` in coordinate
`j : Fin k` of a stream `s` (`main.tex:238-243`). -/
noncomputable def marginalProb {k n : ℕ} (s : List (Fin k → Fin n)) (j : Fin k) (x : Fin n) : ℝ :=
  ((s.map (fun a ↦ a j)).count x : ℝ) / (s.length : ℝ)

/-- The tensor product `∏ j, Pr_j[ω j]` of the empirical marginal distributions
(`main.tex:245`). -/
noncomputable def productMarginalProb {k n : ℕ} (s : List (Fin k → Fin n))
    (ω : Fin k → Fin n) : ℝ :=
  ∏ j : Fin k, marginalProb s j (ω j)

/-- The vector `v_ω = Pr[ω] - ∏ j, Pr_j[ω j]` measuring the discrepancy between the empirical
joint distribution and the product of its marginals (`main.tex:245`). -/
noncomputable def independenceDiffVec {k n : ℕ} (s : List (Fin k → Fin n))
    (ω : Fin k → Fin n) : ℝ :=
  empiricalProb s ω - productMarginalProb s ω

/-- The squared `ℓ₂` norm `‖v‖² = ∑ p, v p ^ 2` of a real vector on a finite domain
(`main.tex:246-248`, Eq. `\ref{eqn:alpha}`). -/
def sqL2Norm {α : Type*} [Fintype α] (v : α → ℝ) : ℝ :=
  ∑ p : α, v p ^ 2

/-- The `ℓ₂` norm `‖v‖ = √(∑ p, v p ^ 2)` of a real vector on a finite domain
(`main.tex:246-248`, Eq. `\ref{eqn:alpha}`). -/
noncomputable def l2Norm {α : Type*} [Fintype α] (v : α → ℝ) : ℝ :=
  Real.sqrt (sqL2Norm v)

theorem empiricalProb_nonneg {k n : ℕ} (s : List (Fin k → Fin n)) (ω : Fin k → Fin n) :
    0 ≤ empiricalProb s ω := by
  unfold empiricalProb
  positivity

theorem marginalProb_nonneg {k n : ℕ} (s : List (Fin k → Fin n)) (j : Fin k) (x : Fin n) :
    0 ≤ marginalProb s j x := by
  unfold marginalProb
  positivity

theorem productMarginalProb_nonneg {k n : ℕ} (s : List (Fin k → Fin n)) (ω : Fin k → Fin n) :
    0 ≤ productMarginalProb s ω := by
  unfold productMarginalProb
  exact Finset.prod_nonneg fun j _ ↦ marginalProb_nonneg s j (ω j)

theorem sqL2Norm_nonneg {α : Type*} [Fintype α] (v : α → ℝ) : 0 ≤ sqL2Norm v :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

theorem sqL2Norm_eq_sum {α : Type*} [Fintype α] (v : α → ℝ) :
    sqL2Norm v = ∑ p : α, v p ^ 2 := by rfl

theorem l2Norm_eq_sqrt {α : Type*} [Fintype α] (v : α → ℝ) :
    l2Norm v = Real.sqrt (sqL2Norm v) := by rfl

theorem independenceDiffVec_eq_sub {k n : ℕ} (s : List (Fin k → Fin n)) (ω : Fin k → Fin n) :
    independenceDiffVec s ω = empiricalProb s ω - productMarginalProb s ω := by rfl

theorem empiricalProb_eq_count_div_length {k n : ℕ} (s : List (Fin k → Fin n))
    (ω : Fin k → Fin n) :
    empiricalProb s ω = (s.count ω : ℝ) / (s.length : ℝ) := by rfl

theorem marginalProb_eq_count_div_length {k n : ℕ} (s : List (Fin k → Fin n)) (j : Fin k)
    (x : Fin n) :
    marginalProb s j x = ((s.map (fun a ↦ a j)).count x : ℝ) / (s.length : ℝ) := by rfl

theorem productMarginalProb_eq_prod {k n : ℕ} (s : List (Fin k → Fin n)) (ω : Fin k → Fin n) :
    productMarginalProb s ω = ∏ j : Fin k, marginalProb s j (ω j) := by rfl

theorem l2Norm_nonneg {α : Type*} [Fintype α] (v : α → ℝ) : 0 ≤ l2Norm v :=
  Real.sqrt_nonneg _

theorem l2Norm_sq {α : Type*} [Fintype α] (v : α → ℝ) : l2Norm v ^ 2 = sqL2Norm v :=
  Real.sq_sqrt (sqL2Norm_nonneg v)

theorem sqL2Norm_eq_zero_iff {α : Type*} [Fintype α] {v : α → ℝ} :
    sqL2Norm v = 0 ↔ v = 0 := by
  unfold sqL2Norm
  rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  constructor
  · intro h
    funext p
    exact sq_eq_zero_iff.mp (h p (Finset.mem_univ p))
  · rintro rfl p _
    simp

/-- Helper: counting occurrences of `a` across all `a : α` recovers `s.length`. -/
private theorem sum_count_eq_length {α : Type*} [Fintype α] [DecidableEq α] (s : List α) :
    ∑ a : α, s.count a = s.length := by
  induction s with
  | nil => simp
  | cons x xs ih =>
    simp only [List.count_cons, List.length_cons, beq_iff_eq, Finset.sum_add_distrib, ih,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- Counting occurrences of `x` in coordinate `j` equals the sum of counts of tuples with
`ω j = x`. -/
private theorem count_map_coord_eq_sum {k n : ℕ} (s : List (Fin k → Fin n)) (j : Fin k)
    (x : Fin n) :
    (s.map (fun a ↦ a j)).count x = ∑ ω ∈ Finset.univ.filter (fun ω ↦ ω j = x), s.count ω := by
  induction s with
  | nil => simp
  | cons a xs ih =>
    simp only [List.map_cons, List.count_cons, beq_iff_eq, Finset.sum_add_distrib, ih,
      Finset.sum_boole]
    have hfilt : (Finset.univ.filter (fun ω : Fin k → Fin n ↦ ω j = x)).filter (fun ω ↦ a = ω) =
        if a j = x then {a} else ∅ := by
      ext ω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      split_ifs with h
      · simp only [Finset.mem_singleton]
        constructor
        · rintro ⟨-, rfl⟩; rfl
        · rintro rfl; exact ⟨h, rfl⟩
      · simp only [Finset.notMem_empty, iff_false]
        rintro ⟨hω, rfl⟩
        exact h hω
    rw [hfilt]
    split_ifs <;> simp

/-- Empirical joint probabilities sum to `1` on any non-empty stream (`main.tex:230`). -/
theorem sum_empiricalProb {k n : ℕ} {s : List (Fin k → Fin n)} (hs : s ≠ []) :
    ∑ ω : Fin k → Fin n, empiricalProb s ω = 1 := by
  unfold empiricalProb
  rw [← Finset.sum_div, ← Nat.cast_sum, sum_count_eq_length]
  have hlen : (s.length : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (List.length_pos_of_ne_nil hs).ne'
  exact div_self hlen

/-- Empirical marginal probabilities in coordinate `j` sum to `1` on any non-empty stream
(`main.tex:243`). -/
theorem sum_marginalProb {k n : ℕ} {s : List (Fin k → Fin n)} (hs : s ≠ []) (j : Fin k) :
    ∑ x : Fin n, marginalProb s j x = 1 := by
  unfold marginalProb
  rw [← Finset.sum_div, ← Nat.cast_sum, sum_count_eq_length, List.length_map]
  have hlen : (s.length : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (List.length_pos_of_ne_nil hs).ne'
  exact div_self hlen

/-- The marginal probability in coordinate `j` is the sum of joint probabilities over tuples with
that coordinate fixed. -/
theorem marginalProb_eq_sum_empiricalProb {k n : ℕ} (s : List (Fin k → Fin n)) (j : Fin k)
    (x : Fin n) :
    marginalProb s j x = ∑ ω ∈ Finset.univ.filter (fun ω ↦ ω j = x), empiricalProb s ω := by
  unfold marginalProb empiricalProb
  rw [← Finset.sum_div, ← Nat.cast_sum, count_map_coord_eq_sum]

/-- The product of empirical marginals sums to `1` on any non-empty stream. -/
theorem sum_productMarginalProb {k n : ℕ} {s : List (Fin k → Fin n)} (hs : s ≠ []) :
    ∑ ω : Fin k → Fin n, productMarginalProb s ω = 1 := by
  unfold productMarginalProb
  rw [← Fintype.prod_sum]
  exact Finset.prod_eq_one fun j _ ↦ sum_marginalProb hs j

/-- On the empty stream with `k ≥ 1`, the independence difference vector is identically zero. -/
theorem independenceDiffVec_nil {k n : ℕ} (hk : 0 < k) :
    independenceDiffVec (k := k) (n := n) [] = 0 := by
  funext ω
  unfold independenceDiffVec empiricalProb productMarginalProb marginalProb
  simp only [List.count_nil, List.length_nil, Nat.cast_zero, div_zero, List.map_nil,
    Pi.zero_apply]
  rw [Finset.prod_eq_zero (i := ⟨0, hk⟩) (Finset.mem_univ _) rfl, sub_self]

/-- Helper: for any `a, b ∈ [0, 1]`, `min (a * b) ((1 - a) * (1 - b)) ≤ 1 / 4`. -/
private theorem min_mul_le_quarter {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    min (a * b) ((1 - a) * (1 - b)) ≤ 1 / 4 := by
  by_contra h
  push Not at h
  have h1 : 1 / 4 < a * b := (lt_min_iff.mp h).1
  have h2 : 1 / 4 < (1 - a) * (1 - b) := (lt_min_iff.mp h).2
  have ha : a * (1 - a) ≤ 1 / 4 := by nlinarith [sq_nonneg (a - 1 / 2)]
  have hb : b * (1 - b) ≤ 1 / 4 := by nlinarith [sq_nonneg (b - 1 / 2)]
  have hprod : (a * (1 - a)) * (b * (1 - b)) ≤ 1 / 16 := by
    have ha' : 0 ≤ a * (1 - a) := mul_nonneg ha0 (sub_nonneg.mpr ha1)
    have hb' : 0 ≤ b * (1 - b) := mul_nonneg hb0 (sub_nonneg.mpr hb1)
    nlinarith
  have hgt : 1 / 16 < (a * b) * ((1 - a) * (1 - b)) := by nlinarith
  linarith

/-- For `k = 2`, every entry of the independence discrepancy vector satisfies
`|Pr[i, j] - Pr₁[i] Pr₂[j]| ≤ 1 / 4`. -/
theorem abs_independenceDiffVec_two_le_quarter {n : ℕ} {s : List (Fin 2 → Fin n)} (hs : s ≠ [])
    (ω : Fin 2 → Fin n) :
    |independenceDiffVec s ω| ≤ 1 / 4 := by
  set p := empiricalProb s ω
  set a := marginalProb s 0 (ω 0)
  set b := marginalProb s 1 (ω 1)
  have hp0 : 0 ≤ p := empiricalProb_nonneg s ω
  have ha0 : 0 ≤ a := marginalProb_nonneg s 0 (ω 0)
  have hb0 : 0 ≤ b := marginalProb_nonneg s 1 (ω 1)
  have ha_eq : a = ∑ τ ∈ Finset.univ.filter (fun τ : Fin 2 → Fin n ↦ τ 0 = ω 0),
      empiricalProb s τ :=
    marginalProb_eq_sum_empiricalProb s 0 (ω 0)
  have hb_eq : b = ∑ τ ∈ Finset.univ.filter (fun τ : Fin 2 → Fin n ↦ τ 1 = ω 1),
      empiricalProb s τ :=
    marginalProb_eq_sum_empiricalProb s 1 (ω 1)
  have hpa : p ≤ a := by
    rw [ha_eq]
    exact Finset.single_le_sum (fun τ _ ↦ empiricalProb_nonneg s τ)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ ω, rfl⟩)
  have hpb : p ≤ b := by
    rw [hb_eq]
    exact Finset.single_le_sum (fun τ _ ↦ empiricalProb_nonneg s τ)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ ω, rfl⟩)
  have ha1 : a ≤ 1 := by
    rw [← sum_empiricalProb hs, ha_eq]
    exact Finset.sum_le_univ_sum_of_nonneg (empiricalProb_nonneg s)
  have hb1 : b ≤ 1 := by
    rw [← sum_empiricalProb hs, hb_eq]
    exact Finset.sum_le_univ_sum_of_nonneg (empiricalProb_nonneg s)
  have hfrechet : a + b - 1 ≤ p := by
    have hsum1 : ∑ τ : Fin 2 → Fin n, empiricalProb s τ = 1 := sum_empiricalProb hs
    set A : Finset (Fin 2 → Fin n) := Finset.univ.filter (fun τ ↦ τ 0 = ω 0)
    set B : Finset (Fin 2 → Fin n) := Finset.univ.filter (fun τ ↦ τ 1 = ω 1)
    have hinter : A ∩ B = {ω} := by
      ext τ
      simp only [A, B, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton]
      constructor
      · intro ⟨h0, h1⟩
        funext i
        fin_cases i
        · exact h0
        · exact h1
      · rintro rfl; exact ⟨rfl, rfl⟩
    have hunion : ∑ τ ∈ A ∪ B, empiricalProb s τ ≤ 1 := by
      rw [← hsum1]
      exact Finset.sum_le_univ_sum_of_nonneg (empiricalProb_nonneg s)
    have hinc := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := empiricalProb s)
    rw [hinter, Finset.sum_singleton, ← ha_eq, ← hb_eq] at hinc
    linarith
  have hdiff : independenceDiffVec s ω = p - a * b := by
    unfold independenceDiffVec productMarginalProb
    rw [Fin.prod_univ_two]
  rw [hdiff, abs_le]
  constructor
  · have hmin := min_mul_le_quarter ha0 ha1 hb0 hb1
    rcases le_total (a * b) ((1 - a) * (1 - b)) with hle | hle
    · rw [min_eq_left hle] at hmin
      linarith
    · rw [min_eq_right hle] at hmin
      nlinarith
  · have hsq : p ^ 2 ≤ a * b := by nlinarith
    nlinarith [sq_nonneg (p - 1 / 2)]

/-- For `k = 2`, the squared `ℓ₂` distance between the empirical joint distribution and the
product of its marginals is at most `1 / 2`. Consequently, every relative `ε`-approximation to
`‖v‖²` is automatically an additive `ε`-approximation as well. -/
theorem sqL2Norm_independenceDiffVec_le_half_two {n : ℕ} (s : List (Fin 2 → Fin n)) :
    sqL2Norm (independenceDiffVec s) ≤ 1 / 2 := by
  rcases eq_or_ne s [] with rfl | hs
  · rw [independenceDiffVec_nil (by norm_num : 0 < 2)]
    simp [sqL2Norm]
  · unfold sqL2Norm
    calc ∑ ω : Fin 2 → Fin n, independenceDiffVec s ω ^ 2
        = ∑ ω : Fin 2 → Fin n, |independenceDiffVec s ω| * |independenceDiffVec s ω| := by
          refine Finset.sum_congr rfl fun ω _ ↦ ?_
          rw [← sq, sq_abs]
      _ ≤ ∑ ω : Fin 2 → Fin n, (1 / 4) * (empiricalProb s ω + productMarginalProb s ω) := by
          refine Finset.sum_le_sum fun ω _ ↦ ?_
          have h1 : |independenceDiffVec s ω| ≤ 1 / 4 :=
            abs_independenceDiffVec_two_le_quarter hs ω
          have h2 : |independenceDiffVec s ω| ≤ empiricalProb s ω + productMarginalProb s ω := by
            unfold independenceDiffVec
            have hp := empiricalProb_nonneg s ω
            have hq := productMarginalProb_nonneg s ω
            rw [abs_le]
            constructor <;> linarith
          exact mul_le_mul h1 h2 (abs_nonneg _) (by norm_num)
      _ = (1 / 4) * (∑ ω, empiricalProb s ω + ∑ ω, productMarginalProb s ω) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
      _ = 1 / 2 := by
          rw [sum_empiricalProb hs, sum_productMarginalProb hs]
          norm_num

/-! ### Definition 1 (`main.tex:256-260`): 4-wise independent hash families -/

/-- The literal four-distinct-point definition of 4-wise independence for a family of binary hash
functions `h : ι → X → Y` (`main.tex:256-260`, Definition 1). -/
@[expose] def IsFourWiseDistinct {ι X Y : Type*} [Fintype ι] [DecidableEq Y]
    (h : ι → X → Y) : Prop :=
  ∀ (i₁ i₂ i₃ i₄ : X) (b₁ b₂ b₃ b₄ : Y),
    i₁ ≠ i₂ → i₁ ≠ i₃ → i₁ ≠ i₄ → i₂ ≠ i₃ → i₂ ≠ i₄ → i₃ ≠ i₄ →
    Finset.dens {θ : ι | h θ i₁ = b₁ ∧ h θ i₂ = b₂ ∧ h θ i₃ = b₃ ∧ h θ i₄ = b₄} = 1 / 16

/-- Every 4-wise independent hash family in the sense of `Cslib.Probability.IsKWiseIndependentHash`
with a 2-element codomain satisfies Definition 1 (`main.tex:256-260`). -/
theorem isFourWiseDistinct_of_isKWiseIndependentHash {ι X Y : Type*} [Fintype ι] [Fintype Y]
    [DecidableEq Y] {h : ι → X → Y} (hY : Fintype.card Y = 2) (hh : IsKWiseIndependentHash 4 h) :
    IsFourWiseDistinct h := by
  classical
  intro i₁ i₂ i₃ i₄ b₁ b₂ b₃ b₄ h12 h13 h14 h23 h24 h34
  let T : Finset X := {i₁, i₂, i₃, i₄}
  have hTcard : #T = 4 := by
    simp [T, h12, h13, h14, h23, h24, h34]
  let y : T → Y := fun x ↦
    if x.1 = i₁ then b₁ else if x.1 = i₂ then b₂ else if x.1 = i₃ then b₃ else b₄
  have hdens := hh.dens_filter_restrict_eq (T := T) (by omega) y
  rw [hTcard, hY] at hdens
  have hset : (Finset.univ.filter fun θ : ι ↦
        h θ i₁ = b₁ ∧ h θ i₂ = b₂ ∧ h θ i₃ = b₃ ∧ h θ i₄ = b₄) =
      (Finset.univ.filter fun θ : ι ↦ T.restrict (h θ) = y) := by
    ext θ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, funext_iff, Subtype.forall,
      Finset.restrict]
    constructor
    · rintro ⟨e1, e2, e3, e4⟩ x hx
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · simpa [y] using e1
      · simpa [y, h12.symm] using e2
      · simpa [y, h13.symm, h23.symm] using e3
      · simpa [y, h14.symm, h24.symm, h34.symm] using e4
    · intro hθ
      refine ⟨?_, ?_, ?_, ?_⟩
      · simpa [y] using hθ i₁ (by simp [T])
      · simpa [y, h12.symm] using hθ i₂ (by simp [T])
      · simpa [y, h13.symm, h23.symm] using hθ i₃ (by simp [T])
      · simpa [y, h14.symm, h24.symm, h34.symm] using hθ i₄ (by simp [T])
  change Finset.dens (Finset.univ.filter fun θ : ι ↦
    h θ i₁ = b₁ ∧ h θ i₂ = b₂ ∧ h θ i₃ = b₃ ∧ h θ i₄ = b₄) = 1 / 16
  rw [hset]
  change Finset.dens {i | T.restrict (h i) = y} = 1 / 16
  rw [hdens]
  norm_num

/-- Conversely, when the domain `X` has at least `4` elements and `|Y| = 2`, the literal
four-distinct-point condition of Definition 1 (`main.tex:256-260`) implies
`Cslib.Probability.IsKWiseIndependentHash 4 h`. -/
theorem isKWiseIndependentHash_four_of_isFourWiseDistinct {ι X Y : Type*} [Fintype ι] [Fintype X]
    [Fintype Y] [DecidableEq Y] {h : ι → X → Y} (hX : 4 ≤ Fintype.card X)
    (hY : Fintype.card Y = 2) (hh : IsFourWiseDistinct h) :
    IsKWiseIndependentHash 4 h := by
  classical
  refine ⟨fun {T} hT y ↦ ?_⟩
  have hcompl : 4 - #T ≤ #Tᶜ := by
    have := Finset.card_compl_add_card T
    omega
  obtain ⟨U, hUsub, hUcard⟩ := Finset.exists_subset_card_eq hcompl
  have hdisj : Disjoint T U := Finset.disjoint_left.mpr fun x hxT hxU ↦
    (Finset.mem_compl.mp (hUsub hxU)) hxT
  set T' : Finset X := T ∪ U
  have hT'card : #T' = 4 := by
    rw [Finset.card_union_of_disjoint hdisj, hUcard]
    omega
  have hsubT : T ⊆ T' := Finset.subset_union_left
  let e := T'.equivFinOfCardEq hT'card
  let i₁ : X := (e.symm 0).1
  let i₂ : X := (e.symm 1).1
  let i₃ : X := (e.symm 2).1
  let i₄ : X := (e.symm 3).1
  have hne : ∀ a b : Fin 4, a ≠ b → (e.symm a).1 ≠ (e.symm b).1 := fun a b hab heq ↦
    hab (e.symm.injective (Subtype.ext heq))
  have hT'dens : ∀ z : T' → Y, Finset.dens {θ : ι | T'.restrict (h θ) = z} = 1 / 16 := by
    intro z
    have h16 := hh i₁ i₂ i₃ i₄ (z (e.symm 0)) (z (e.symm 1)) (z (e.symm 2)) (z (e.symm 3))
      (hne 0 1 (by decide)) (hne 0 2 (by decide)) (hne 0 3 (by decide))
      (hne 1 2 (by decide)) (hne 1 3 (by decide)) (hne 2 3 (by decide))
    rw [← h16]
    congr 1
    ext θ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, funext_iff, Subtype.forall,
      Finset.restrict]
    constructor
    · intro hθ
      exact ⟨hθ i₁ (e.symm 0).2, hθ i₂ (e.symm 1).2, hθ i₃ (e.symm 2).2, hθ i₄ (e.symm 3).2⟩
    · rintro ⟨e0, e1, e2, e3⟩ x hx
      have hxe : (⟨x, hx⟩ : T') = e.symm (e ⟨x, hx⟩) := (e.symm_apply_apply ⟨x, hx⟩).symm
      generalize hk : e ⟨x, hx⟩ = j
      rw [hk] at hxe
      have hval : x = (e.symm j).1 := congrArg Subtype.val hxe
      fin_cases j
      · rw [hxe, hval]; simpa only [Fin.zero_eta, i₁] using e0
      · rw [hxe, hval]; simpa only [Fin.mk_one, i₂] using e1
      · rw [hxe, hval]; simpa only [Fin.reduceFinMk, i₃] using e2
      · rw [hxe, hval]; simpa only [Fin.reduceFinMk, i₄] using e3
  let extY : (U → Y) → (T' → Y) := fun u x ↦
    if hx : x.1 ∈ T then y ⟨x.1, hx⟩ else u ⟨x.1, by
      rcases Finset.mem_union.mp x.2 with h1 | h2
      · exact (hx h1).elim
      · exact h2⟩
  have hpart : ({θ : ι | T.restrict (h θ) = y} : Finset ι) =
      Finset.univ.biUnion (fun u : U → Y ↦ {θ : ι | T'.restrict (h θ) = extY u}) := by
    ext θ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, funext_iff,
      Subtype.forall, Finset.restrict]
    constructor
    · intro hθ
      refine ⟨fun u ↦ h θ u.1, fun x hx ↦ ?_⟩
      by_cases hxT : x ∈ T
      · simp only [extY, hxT, ↓reduceDIte]
        exact hθ x hxT
      · simp only [extY, hxT, ↓reduceDIte]
    · rintro ⟨u, hu⟩ x hx
      have hxu := hu x (hsubT hx)
      simpa only [extY, hx, ↓reduceDIte] using hxu
  have hpwd : Set.PairwiseDisjoint (Finset.univ : Finset (U → Y))
      (fun u ↦ ({θ : ι | T'.restrict (h θ) = extY u} : Finset ι)) := by
    intro u₁ _ u₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro θ h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    apply hne
    funext x
    have hxU : x.1 ∈ U := x.2
    have hxnotT : x.1 ∉ T := Finset.disjoint_right.mp hdisj hxU
    have hxT' : x.1 ∈ T' := Finset.mem_union_right T hxU
    have heq : extY u₁ ⟨x.1, hxT'⟩ = extY u₂ ⟨x.1, hxT'⟩ :=
      congrFun (h1.symm.trans h2) ⟨x.1, hxT'⟩
    simpa only [extY, hxnotT, ↓reduceDIte] using heq
  have hcard_eq : #{θ : ι | T.restrict (h θ) = y} =
      ∑ u : U → Y, #{θ : ι | T'.restrict (h θ) = extY u} := by
    rw [hpart, Finset.card_biUnion hpwd]
  have hdens_eq : Finset.dens {θ : ι | T.restrict (h θ) = y} =
      ∑ u : U → Y, Finset.dens {θ : ι | T'.restrict (h θ) = extY u} := by
    simp only [Finset.dens_eq_card_div_card, hcard_eq, Nat.cast_sum, Finset.sum_div]
  rw [hdens_eq]
  simp only [hT'dens, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_coe,
    hY, hUcard, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hpow : (2 : ℚ≥0) ^ (4 - #T) * (2 : ℚ≥0) ^ #T = 16 := by
    rw [← pow_add, Nat.sub_add_cancel hT]
    norm_num
  have h2ne : ((2 : ℚ≥0) ^ #T) ≠ 0 := pow_ne_zero _ (by norm_num)
  apply mul_right_cancel₀ h2ne
  rw [inv_mul_cancel₀ h2ne, mul_right_comm, hpow]
  norm_num

/-! ### Canonical binary sign map on `Fin (2 ^ 1)` -/

/-- Canonical integer sign map `Fin (2 ^ 1) → {-1, 1}` for instantiating 1-bit hash families
such as `Cslib.Probability.trinomialPolyHash`. -/
@[expose] def bitSign (b : Fin (2 ^ 1)) : ℤ :=
  if b.val = 0 then 1 else -1

/-- Real-valued version of `bitSign`. -/
@[expose] def bitSignReal (b : Fin (2 ^ 1)) : ℝ :=
  (bitSign b : ℝ)

theorem bitSign_zero : bitSign 0 = 1 := by decide

theorem bitSign_one : bitSign 1 = -1 := by decide

theorem bitSign_add (a b : Fin (2 ^ 1)) : bitSign (a + b) = bitSign a * bitSign b := by
  fin_cases a <;> fin_cases b <;> decide

theorem bitSignReal_eq_cast (b : Fin (2 ^ 1)) : bitSignReal b = (bitSign b : ℝ) := by rfl

theorem bitSignReal_zero : bitSignReal 0 = 1 := by
  rw [bitSignReal_eq_cast, bitSign_zero, Int.cast_one]

theorem bitSignReal_one : bitSignReal 1 = -1 := by
  rw [bitSignReal_eq_cast, bitSign_one, Int.cast_neg, Int.cast_one]

theorem bitSign_sq (b : Fin (2 ^ 1)) : bitSign b ^ 2 = 1 := by
  fin_cases b <;> decide

theorem bitSign_abs_le_one (b : Fin (2 ^ 1)) : |bitSign b| ≤ 1 := by
  fin_cases b <;> decide

theorem sum_bitSign : ∑ b : Fin (2 ^ 1), bitSign b = 0 := by
  decide

theorem bitSignReal_sq (b : Fin (2 ^ 1)) : bitSignReal b ^ 2 = 1 := by
  unfold bitSignReal
  exact_mod_cast bitSign_sq b

theorem expect_bitSignReal : 𝔼 b : Fin (2 ^ 1), bitSignReal b = 0 := by
  rw [Fintype.expect_eq_sum_div_card]
  have h : ∑ b : Fin (2 ^ 1), bitSignReal b = 0 := by
    unfold bitSignReal
    rw [← Int.cast_sum, sum_bitSign, Int.cast_zero]
  rw [h, zero_div]

/-! ### Product hash `H` and product AMS sketch `Y` (`main.tex:185-186, 506-513`) -/

section ProductSketch

variable {ι Y : Type*} {k n : ℕ}

/-- The product sign hash `H(p) = ∏ j : Fin k, sgn (h (θ j) (p j))` formed from `k` independent
copies of a sign hash family (`main.tex:186, 506`). -/
def productHash (h : ι → Fin n → Y) (sgn : Y → ℝ) (θ : Fin k → ι) (p : Fin k → Fin n) : ℝ :=
  ∏ j : Fin k, sgn (h (θ j) (p j))

/-- The product AMS sketch `Y = (∑ p : Fin k → Fin n, v p * H(p)) ^ 2`
(`main.tex:324, 506, 512`). -/
def productSketch (h : ι → Fin n → Y) (sgn : Y → ℝ) (θ : Fin k → ι)
    (v : (Fin k → Fin n) → ℝ) : ℝ :=
  (∑ p : Fin k → Fin n, v p * productHash h sgn θ p) ^ 2

theorem productHash_eq_prod (h : ι → Fin n → Y) (sgn : Y → ℝ) (θ : Fin k → ι)
    (p : Fin k → Fin n) :
    productHash h sgn θ p = ∏ j : Fin k, sgn (h (θ j) (p j)) := by rfl

theorem productSketch_eq_sq_sum (h : ι → Fin n → Y) (sgn : Y → ℝ) (θ : Fin k → ι)
    (v : (Fin k → Fin n) → ℝ) :
    productSketch h sgn θ v = (∑ p : Fin k → Fin n, v p * productHash h sgn θ p) ^ 2 := by rfl

/-- Helper: summing `f a` over a list `s` equals summing `s.count a * f a` over `Finset.univ`. -/
private theorem sum_list_map_eq_sum_count {α : Type*} [Fintype α] [DecidableEq α]
    (s : List α) (f : α → ℝ) :
    (s.map f).sum = ∑ a : α, (s.count a : ℝ) * f a := by
  induction s with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih, List.count_cons, beq_iff_eq, Nat.cast_add,
      Nat.cast_ite, Nat.cast_one, Nat.cast_zero, add_mul, Finset.sum_add_distrib, ite_mul,
      one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    ring

/-- **Streaming linear sketch identity for the empirical independence vector**
(`main.tex:319-321, 508`): for any stream `s` of `k`-tuples and any product sign hash
`H(p) = ∏ j, sgn (h (θ j) (p j))`,
`∑ p, v_p H(p) = (∑_{a ∈ s} H(a)) / |s| - ∏ j, ((∑_{a ∈ s} sgn (h (θ j) (a j))) / |s|)`. -/
theorem sum_independenceDiffVec_mul_productHash (h : ι → Fin n → Y) (sgn : Y → ℝ)
    (θ : Fin k → ι) (s : List (Fin k → Fin n)) :
    ∑ p : Fin k → Fin n, independenceDiffVec s p * productHash h sgn θ p =
      (s.map fun a ↦ productHash h sgn θ a).sum / (s.length : ℝ) -
        ∏ j : Fin k, ((s.map fun a ↦ sgn (h (θ j) (a j))).sum / (s.length : ℝ)) := by
  have h1 : ∑ p : Fin k → Fin n, empiricalProb s p * productHash h sgn θ p =
      (s.map fun a ↦ productHash h sgn θ a).sum / (s.length : ℝ) := by
    unfold empiricalProb
    rw [sum_list_map_eq_sum_count, Finset.sum_div]
    refine Finset.sum_congr rfl fun p _ ↦ by ring
  have h2 : ∑ p : Fin k → Fin n, productMarginalProb s p * productHash h sgn θ p =
      ∏ j : Fin k, ((s.map fun a ↦ sgn (h (θ j) (a j))).sum / (s.length : ℝ)) := by
    unfold productMarginalProb productHash
    simp_rw [← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (fun j x ↦ marginalProb s j x * sgn (h (θ j) x))]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hmap : (s.map fun a ↦ sgn (h (θ j) (a j))).sum =
        ((s.map fun a ↦ a j).map fun x ↦ sgn (h (θ j) x)).sum := by
      rw [List.map_map]
      rfl
    rw [hmap, sum_list_map_eq_sum_count, Finset.sum_div]
    unfold marginalProb
    refine Finset.sum_congr rfl fun x _ ↦ by ring
  unfold independenceDiffVec
  simp_rw [sub_mul, Finset.sum_sub_distrib, h1, h2]

theorem productHash_sq (h : ι → Fin n → Y) {sgn : Y → ℝ} (hsgn : ∀ y, sgn y ^ 2 = 1)
    (θ : Fin k → ι) (p : Fin k → Fin n) :
    productHash h sgn θ p ^ 2 = 1 := by
  unfold productHash
  rw [← Finset.prod_pow]
  exact Finset.prod_eq_one fun j _ ↦ hsgn _

theorem productSketch_nonneg (h : ι → Fin n → Y) (sgn : Y → ℝ) (θ : Fin k → ι)
    (v : (Fin k → Fin n) → ℝ) :
    0 ≤ productSketch h sgn θ v :=
  sq_nonneg _

theorem productSketch_zero (h : ι → Fin n → Y) (sgn : Y → ℝ) (θ : Fin k → ι) :
    productSketch (k := k) (n := n) h sgn θ 0 = 0 := by
  simp [productSketch]

variable [Fintype ι] [Fintype Y] [DecidableEq Y]

/-- For pairwise independent (in particular, 4-wise independent) copies `h₁, …, h_k`, distinct
tuples `p ≠ q` have uncorrelated product hashes: `𝔼[H(p) H(q)] = 0` (`main.tex:334-341, 577`). -/
theorem expect_productHash_mul {h : ι → Fin n → Y} {sgn : Y → ℝ}
    (hh : IsKWiseIndependentHash 2 h) (hsgn₀ : 𝔼 y, sgn y = 0)
    {p q : Fin k → Fin n} (hpq : p ≠ q) :
    𝔼 θ : Fin k → ι, productHash h sgn θ p * productHash h sgn θ q = 0 := by
  have hι := hh.nonempty
  have hprod : ∀ θ : Fin k → ι,
      productHash h sgn θ p * productHash h sgn θ q =
        ∏ j : Fin k, (sgn (h (θ j) (p j)) * sgn (h (θ j) (q j))) := fun θ ↦ by
    unfold productHash
    rw [Finset.prod_mul_distrib]
  simp only [hprod]
  rw [← Fintype.prod_expect (g := fun j i ↦ sgn (h i (p j)) * sgn (h i (q j)))]
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin k, p j₀ ≠ q j₀ := by
    by_contra! hall
    exact hpq (funext hall)
  refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
  exact hh.expect_sign_mul_sign hsgn₀ hj₀

/-- **Unbiasedness of the product AMS sketch** (`main.tex:325, 571-577`): for any `k, n : ℕ`,
any vector `v : (Fin k → Fin n) → ℝ`, and `k` independent pairwise-independent (hence also 4-wise
independent) sign hash functions, `𝔼[Y] = ‖v‖² = ∑ p, v p ^ 2`. -/
theorem expect_productSketch {h : ι → Fin n → Y} {sgn : Y → ℝ}
    (hh : IsKWiseIndependentHash 2 h) (hsgn : ∀ y, sgn y ^ 2 = 1) (hsgn₀ : 𝔼 y, sgn y = 0)
    (v : (Fin k → Fin n) → ℝ) :
    𝔼 θ : Fin k → ι, productSketch h sgn θ v = sqL2Norm v := by
  have hι := hh.nonempty
  have hexpand : ∀ θ : Fin k → ι, productSketch h sgn θ v =
      ∑ p : Fin k → Fin n, ∑ q : Fin k → Fin n,
        v p * v q * (productHash h sgn θ p * productHash h sgn θ q) := fun θ ↦ by
    unfold productSketch
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring
  simp only [hexpand, Finset.expect_sum_comm, ← Finset.mul_expect]
  unfold sqL2Norm
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finset.sum_eq_single p]
  · have hsq : ∀ θ : Fin k → ι, productHash h sgn θ p * productHash h sgn θ p = 1 := fun θ ↦ by
      rw [← sq, productHash_sq h hsgn]
    simp only [hsq, Fintype.expect_const, mul_one, sq]
  · intro q _ hqp
    rw [expect_productHash_mul hh hsgn₀ hqp.symm, mul_zero]
  · intro hp
    exact (hp (Finset.mem_univ p)).elim

/-- Exact closed-form fourth moment of the product sketch on a constant vector `v ≡ c`:
`𝔼[Y²] = c⁴ * (3 n² - 2 n)^k` (`main.tex:469-478, 515`). -/
theorem expect_sq_productSketch_const {h : ι → Fin n → Y} {sgn : Y → ℝ}
    (hh : IsKWiseIndependentHash 4 h) (hsgn : ∀ y, sgn y ^ 2 = 1) (hsgn₀ : 𝔼 y, sgn y = 0)
    (c : ℝ) :
    𝔼 θ : Fin k → ι, productSketch (k := k) (n := n) h sgn θ (fun _ ↦ c) ^ 2 =
      c ^ 4 * (3 * (n : ℝ) ^ 2 - 2 * (n : ℝ)) ^ k := by
  have hι := hh.nonempty
  have hfact : ∀ θ : Fin k → ι,
      productSketch (k := k) (n := n) h sgn θ (fun _ ↦ c) ^ 2 =
        c ^ 4 * ∏ j : Fin k, (∑ x : Fin n, 1 * sgn (h (θ j) x)) ^ 4 := fun θ ↦ by
    unfold productSketch productHash
    have hsum : ∑ p : Fin k → Fin n, c * ∏ j : Fin k, sgn (h (θ j) (p j)) =
        c * ∏ j : Fin k, ∑ x : Fin n, 1 * sgn (h (θ j) x) := by
      rw [← Finset.mul_sum, Fintype.prod_sum]
      simp only [one_mul]
    rw [hsum, mul_pow, mul_pow, ← pow_mul, ← Finset.prod_pow, ← Finset.prod_pow]
    have h4 : ∀ j : Fin k, ((∑ x : Fin n, 1 * sgn (h (θ j) x)) ^ 2) ^ 2 =
        (∑ x : Fin n, 1 * sgn (h (θ j) x)) ^ 4 := fun _ ↦ by ring
    simp only [h4]
  simp only [hfact, ← Finset.mul_expect]
  rw [← Fintype.prod_expect (g := fun _ i ↦ (∑ x : Fin n, (1 : ℝ) * sgn (h i x)) ^ 4)]
  congr 1
  have h1 : 𝔼 i : ι, (∑ x : Fin n, (1 : ℝ) * sgn (h i x)) ^ 4 =
      3 * (n : ℝ) ^ 2 - 2 * (n : ℝ) := by
    rw [hh.expect_sum_mul_sign_pow_four hsgn hsgn₀ Finset.univ (fun _ ↦ (1 : ℝ))]
    simp [Finset.sum_const, Fintype.card_fin]
  simp only [h1, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Exact closed-form variance of the product sketch on a constant vector `v ≡ c`:
`Var[Y] = c⁴ * ((3 n² - 2 n)^k - n^(2 k))`, confirming tightness of the `3^k` factor
(`main.tex:469-478, 515`). -/
theorem variance_productSketch_const {h : ι → Fin n → Y} {sgn : Y → ℝ}
    (hh : IsKWiseIndependentHash 4 h) (hsgn : ∀ y, sgn y ^ 2 = 1) (hsgn₀ : 𝔼 y, sgn y = 0)
    (c : ℝ) :
    𝔼 θ : Fin k → ι,
        (productSketch (k := k) (n := n) h sgn θ (fun _ ↦ c) -
          sqL2Norm (fun _ : Fin k → Fin n ↦ c)) ^ 2 =
      c ^ 4 * ((3 * (n : ℝ) ^ 2 - 2 * (n : ℝ)) ^ k - (n : ℝ) ^ (2 * k)) := by
  have hι := hh.nonempty
  set μ := sqL2Norm (fun _ : Fin k → Fin n ↦ c)
  have hμ : μ = c ^ 2 * (n : ℝ) ^ k := by
    simp [μ, sqL2Norm, Fintype.card_pi, Fintype.card_fin, mul_comm]
  have hmean : 𝔼 θ : Fin k → ι, productSketch (k := k) (n := n) h sgn θ (fun _ ↦ c) = μ :=
    expect_productSketch (hh.mono (by norm_num)) hsgn hsgn₀ _
  have hexp : ∀ θ : Fin k → ι,
      (productSketch (k := k) (n := n) h sgn θ (fun _ ↦ c) - μ) ^ 2 =
        productSketch (k := k) (n := n) h sgn θ (fun _ ↦ c) ^ 2 -
          2 * μ * productSketch (k := k) (n := n) h sgn θ (fun _ ↦ c) + μ ^ 2 := fun _ ↦ by ring
  simp only [hexp, Finset.expect_add_distrib, Finset.expect_sub_distrib, ← Finset.mul_expect,
    Fintype.expect_const, hmean, expect_sq_productSketch_const hh hsgn hsgn₀ c]
  rw [hμ, mul_pow, ← pow_mul, ← pow_mul, mul_comm k 2]
  ring

end ProductSketch

end Papers.arxiv_0806_4790
