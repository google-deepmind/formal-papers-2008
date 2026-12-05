module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Basic.Real.Basic

import Mathlib.Analysis.Convex.Combination
import Papers.arxiv_0803_2958.Interpolation
import Papers.arxiv_0803_2958.ZeroSumCones

/-!
# General Criterion for Popoviciu-Type Convex Inequalities

Formalization under standard Lean axioms of Section 6 of Darij Grinberg,
*Generalizations of Popoviciu's inequality* (`arXiv:0803.2958v1`, `main.tex`, lines 1506–1801):

1. **Sufficient Popoviciu-type criterion** (`popoviciu_criterion`): for nonnegative weights `w`,
   nonnegative weights `r s i ≥ 0` and `b s ≥ 0` (`s ∈ S`) satisfying
   `a i + a₀ = ∑ s ∈ S, b s * r s i` and `∑ s ∈ S, b s * |r s i - r s j| ≤ a i + a j` (`i ≠ j`),
   and nonzero weighted sums `∑ v, w v ≠ 0` and `∑ v, r s v * w v ≠ 0`, every function `f` convex
   on `I ⊆ ℝ` satisfies
   `∑ s ∈ S, b s * (∑ v, r s v * w v) * f ((∑ v, r s v * w v * x v) / ∑ v, r s v * w v) ≤`
   `∑ i, a i * w i * f (x i) + a₀ * (∑ v, w v) * f ((∑ v, w v * x v) / ∑ v, w v)`.
   The proof packs the `n + 1 + S.card` weighted means into a single zero-sum signed weight family
   and applies `sum_abs_weighted_nonneg` together with `weighted_karamata_symm`.
2. **Necessity of the criterion** (`popoviciu_criterion_necessary`): conversely, on any nontrivial
   convex set `I ⊆ ℝ` and positive weights `w i > 0`, validity of the inequality for all functions
   `f` convex on `I` and all `x : Fin n → ℝ` in `I` implies both
   `a i + a₀ = ∑ s ∈ S, b s * r s i` and `∑ s ∈ S, b s * |r s i - r s j| ≤ a i + a j` (`i ≠ j`),
   proved via linear functions and weight-rescaled absolute-value perturbations.
3. **Unscaled proof-sketch counterexample** (`popoviciu_criterion_unscaled_sketch_counterexample`):
   a concrete `Fin 2` counterexample showing that the unscaled `x = (1, -1)` test with `f = abs`
   need not detect a failure of `∑ s ∈ S, b s * |r s 0 - r s 1| ≤ a 0 + a 1` when weights are
   unequal.

## Main declarations

All declarations live in `namespace Papers.«arxiv-0803.2958»`:

* `popoviciu_criterion`
* `popoviciu_criterion_necessary`
* `popoviciu_criterion_unscaled_sketch_counterexample`

## Source correspondence

Corresponds to `main.tex` (`arXiv:0803.2958v1`), Section 6
(lines 1506–1801):

* Section 6, Theorem 14 (`main.tex`, lines 1512–1734): `popoviciu_criterion` (the unused
  nonnegativity assumptions `0 ≤ a i` and `0 ≤ a₀` are omitted, strictly generalizing the
  statement).
* Section 6, Theorem 14b (`main.tex`, lines 1753–1800): `popoviciu_criterion_necessary` (the
  non-degenerate interval assumption `I.Nontrivial` is made explicit, and the unused nonnegativity
  assumptions `0 ≤ a i`, `0 ≤ a₀`, and `0 ≤ b s` are omitted).
* Section 6, proof sketch of Theorem 14b (`main.tex`, lines 1791–1800):
  `popoviciu_criterion_unscaled_sketch_counterexample`.

## Formalization notes

* In the proof sketch of Theorem 14b (`main.tex`, lines 1791–1800, `arXiv:0803.2958v1`), the
  unscaled test tuple `x_i = 1`, `x_j = -1`, `x_k = 0` (`k ≠ i, j`) with `f(t) = |t|` is stated
  to yield `a_i + a_j ≥ ∑_{s ∈ S} b_s |r_{s,i} - r_{s,j}|`. For unequal weights `w`, the
  weighted mean `(∑_v w_v x_v) / (∑_v w_v)` need not vanish and the `s`-terms depend on
  `|r_{s,i} w_i - r_{s,j} w_j|` rather than `|r_{s,i} - r_{s,j}|`:
  `popoviciu_criterion_unscaled_sketch_counterexample` exhibits a concrete `n = 2` tuple with
  `w = ![3, 1]`, `a = ![2, 0]`, `a₀ = 2` where all equality hypotheses and the inequality at
  `f(t) = |t|`, `x = ![1, -1]` hold (`10 ≤ 10`), while
  `a 0 + a 1 = 2 < 4 = ∑ s ∈ S, b s * |r s 0 - r s 1|`. Weight-rescaled perturbations
  `x_i = m + δ / w_i`, `x_j = m - δ / w_j` repair the argument in `popoviciu_criterion_necessary`.
-/

public section

open Finset

namespace Papers.arxiv_0803_2958

private lemma sum_addCases_snoc_equiv {n : ℕ} {ι : Type*} (S : Finset ι)
    (u₁ : Fin n → ℝ) (u₀ : ℝ) (uS : ι → ℝ)
    (z₁ : Fin n → ℝ) (z₀ : ℝ) (zS : ι → ℝ) (g : ℝ → ℝ) :
    ∑ k : Fin (n + 1 + S.card),
        Fin.addCases (Fin.snoc u₁ u₀) (fun j ↦ uS (S.equivFin.symm j).1) k *
          g (Fin.addCases (Fin.snoc z₁ z₀) (fun j ↦ zS (S.equivFin.symm j).1) k) =
      (∑ i : Fin n, u₁ i * g (z₁ i)) + u₀ * g z₀ + ∑ s ∈ S, uS s * g (zS s) := by
  rw [Fin.sum_univ_add, Fin.sum_univ_castSucc]
  simp only [Fin.addCases_left, Fin.addCases_right, Fin.snoc_castSucc, Fin.snoc_last]
  congr 1
  rw [← Finset.sum_coe_sort S (fun s ↦ uS s * g (zS s))]
  exact Equiv.sum_comp S.equivFin.symm (fun s : S ↦ uS s.1 * g (zS s.1))

private lemma centerMass_univ_eq_div {n : ℕ} (w x : Fin n → ℝ) :
    (Finset.univ : Finset (Fin n)).centerMass w x = (∑ v, w v * x v) / ∑ v, w v := by
  simp only [Finset.centerMass, smul_eq_mul, div_eq_inv_mul]

/-- **Popoviciu-type criterion for convex functions (sufficiency)**: given nonnegative weights `w`
with nonzero total, nonnegative coefficients `r s i ≥ 0` and `b s ≥ 0` (`s ∈ S`) with nonzero
`w`-weighted sums `∑ v, r s v * w v ≠ 0`, and real coefficients `a`, `a₀` satisfying
`a i + a₀ = ∑ s ∈ S, b s * r s i` for all `i` and `∑ s ∈ S, b s * |r s i - r s j| ≤ a i + a j`
for all `i ≠ j`, any function `f` convex on `I ⊆ ℝ` and points `x : Fin n → ℝ` in `I` satisfy
`∑ s ∈ S, b s * (∑ v, r s v * w v) * f ((∑ v, r s v * w v * x v) / ∑ v, r s v * w v) ≤`
`∑ i, a i * w i * f (x i) + a₀ * (∑ v, w v) * f ((∑ v, w v * x v) / ∑ v, w v)`. -/
theorem popoviciu_criterion {n : ℕ} {ι : Type*} (S : Finset ι) {I : Set ℝ}
    {f : ℝ → ℝ} (a w x : Fin n → ℝ) (a₀ : ℝ) (r : ι → Fin n → ℝ) (b : ι → ℝ)
    (hr : ∀ s ∈ S, ∀ i, 0 ≤ r s i) (hb : ∀ s ∈ S, 0 ≤ b s)
    (heq : ∀ i, a i + a₀ = ∑ s ∈ S, b s * r s i)
    (hdiff : ∀ i j : Fin n, i ≠ j → ∑ s ∈ S, b s * |r s i - r s j| ≤ a i + a j)
    (hf : ConvexOn ℝ I f) (hw : ∀ i, 0 ≤ w i) (hw_sum : ∑ v, w v ≠ 0)
    (hrw_sum : ∀ s ∈ S, ∑ v, r s v * w v ≠ 0) (hx : ∀ i, x i ∈ I) :
    ∑ s ∈ S, b s * (∑ v, r s v * w v) *
        f ((∑ v, r s v * w v * x v) / ∑ v, r s v * w v) ≤
      ∑ i, a i * w i * f (x i) +
        a₀ * (∑ v, w v) * f ((∑ v, w v * x v) / ∑ v, w v) := by
  have hw_pos : 0 < ∑ v, w v :=
    lt_of_le_of_ne (sum_nonneg fun v _ ↦ hw v) hw_sum.symm
  have hrw_nonneg : ∀ s ∈ S, ∀ v, 0 ≤ r s v * w v :=
    fun s hs v ↦ mul_nonneg (hr s hs v) (hw v)
  have hrw_pos : ∀ s ∈ S, 0 < ∑ v, r s v * w v := fun s hs ↦
    lt_of_le_of_ne (sum_nonneg fun v _ ↦ hrw_nonneg s hs v) (hrw_sum s hs).symm
  let z₀ : ℝ := (∑ v, w v * x v) / ∑ v, w v
  let zS : ι → ℝ := fun s ↦ (∑ v, r s v * w v * x v) / ∑ v, r s v * w v
  let u₁ : Fin n → ℝ := fun i ↦ a i * w i
  let u₀ : ℝ := a₀ * ∑ v, w v
  let uS : ι → ℝ := fun s ↦ -b s * ∑ v, r s v * w v
  let z : Fin (n + 1 + S.card) → ℝ :=
    Fin.addCases (Fin.snoc x z₀) (fun j ↦ zS (S.equivFin.symm j).1)
  let u : Fin (n + 1 + S.card) → ℝ :=
    Fin.addCases (Fin.snoc u₁ u₀) (fun j ↦ uS (S.equivFin.symm j).1)
  have hz_mem : ∀ k : Fin (n + 1 + S.card), z k ∈ I := by
    intro k
    induction k using Fin.addCases with
    | left i =>
      induction i using Fin.lastCases with
      | last =>
        simpa only [z, Fin.addCases_left, Fin.snoc_last, z₀, centerMass_univ_eq_div] using
          hf.1.centerMass_mem (fun v _ ↦ hw v) hw_pos (fun v _ ↦ hx v)
      | cast i =>
        simpa only [z, Fin.addCases_left, Fin.snoc_castSucc] using hx i
    | right j =>
      have hj : (S.equivFin.symm j).1 ∈ S := (S.equivFin.symm j).2
      simpa only [z, Fin.addCases_right, zS, centerMass_univ_eq_div] using
        hf.1.centerMass_mem (fun v _ ↦ hrw_nonneg _ hj v) (hrw_pos _ hj) (fun v _ ↦ hx v)
  have hu_sum : ∑ k : Fin (n + 1 + S.card), u k = 0 := by
    have h1 := sum_addCases_snoc_equiv S u₁ u₀ uS x z₀ zS (fun _ ↦ (1 : ℝ))
    simp only [mul_one] at h1
    change ∑ k : Fin (n + 1 + S.card), u k =
      (∑ i, u₁ i) + u₀ + ∑ s ∈ S, uS s at h1
    rw [h1]
    have hsplit : ∑ s ∈ S, uS s = -∑ i : Fin n, (∑ s ∈ S, b s * r s i) * w i := by
      have hterm : ∀ s ∈ S, uS s = -∑ i : Fin n, b s * r s i * w i := fun s _ ↦ by
        simp only [uS, neg_mul, mul_sum, sum_neg_distrib, mul_assoc]
      rw [sum_congr rfl hterm, sum_neg_distrib, sum_comm]
      congr 1
      refine sum_congr rfl fun i _ ↦ ?_
      rw [sum_mul]
    rw [hsplit]
    have ha₀_sum : u₀ = ∑ i : Fin n, a₀ * w i := by simp only [u₀, mul_sum]
    rw [ha₀_sum]
    have hzero : (∑ i : Fin n, u₁ i) + ∑ i : Fin n, a₀ * w i +
        (-∑ i : Fin n, (∑ s ∈ S, b s * r s i) * w i) =
        ∑ i : Fin n, (a i + a₀ - ∑ s ∈ S, b s * r s i) * w i := by
      simp only [u₁, ← sum_add_distrib, ← sub_eq_add_neg, ← sum_sub_distrib]
      refine sum_congr rfl fun i _ ↦ ?_
      ring
    rw [hzero]
    refine sum_eq_zero fun i _ ↦ ?_
    rw [heq i, sub_self, zero_mul]
  have hu_abs : ∀ t ∈ Set.range z, 0 ≤ ∑ k : Fin (n + 1 + S.card), u k * |z k - t| := by
    intro t _
    let y : Fin n → ℝ := fun v ↦ w v * (x v - t)
    have hexpand := sum_addCases_snoc_equiv S u₁ u₀ uS x z₀ zS (fun s ↦ |s - t|)
    change ∑ k : Fin (n + 1 + S.card), u k * |z k - t| =
      (∑ i, u₁ i * |x i - t|) + u₀ * |z₀ - t| + ∑ s ∈ S, uS s * |zS s - t| at hexpand
    rw [hexpand]
    have h1 : ∑ i : Fin n, u₁ i * |x i - t| = ∑ i : Fin n, a i * |y i| := by
      refine sum_congr rfl fun i _ ↦ ?_
      have habs_w : w i * |x i - t| = |y i| := by
        dsimp only [y]
        rw [abs_mul, abs_of_nonneg (hw i)]
      dsimp only [u₁]
      rw [mul_assoc, habs_w]
    have h2 : u₀ * |z₀ - t| = a₀ * |∑ v, y v| := by
      have hz0_sub : z₀ - t = (∑ v, y v) / ∑ v, w v := by
        dsimp only [z₀, y]
        rw [div_sub' hw_sum, sum_mul]
        congr 1
        rw [← sum_sub_distrib]
        refine sum_congr rfl fun v _ ↦ ?_
        ring
      dsimp only [u₀]
      rw [hz0_sub, abs_div, abs_of_pos hw_pos, mul_assoc, mul_div_cancel₀ _ hw_pos.ne']
    have h3 : ∑ s ∈ S, uS s * |zS s - t| = -∑ s ∈ S, b s * |∑ v, r s v * y v| := by
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun s hs ↦ ?_
      have hsw_ne : ∑ v, r s v * w v ≠ 0 := hrw_sum s hs
      have hsw_pos : 0 < ∑ v, r s v * w v := hrw_pos s hs
      have hzs_sub : zS s - t = (∑ v, r s v * y v) / ∑ v, r s v * w v := by
        dsimp only [zS, y]
        rw [div_sub' hsw_ne, sum_mul]
        congr 1
        rw [← sum_sub_distrib]
        refine sum_congr rfl fun v _ ↦ ?_
        ring
      dsimp only [uS]
      rw [hzs_sub, abs_div, abs_of_pos hsw_pos]
      field_simp [hsw_ne]
    rw [h1, h2, h3, ← sub_eq_add_neg]
    exact sum_abs_weighted_nonneg S a a₀ r b hr hb (fun i ↦ (heq i).ge) hdiff y
  have hkar := weighted_karamata_symm (Nat.add_pos_left (Nat.succ_pos n) S.card) hf
    hz_mem hu_sum hu_abs
  have hexpand := sum_addCases_snoc_equiv S u₁ u₀ uS x z₀ zS f
  change ∑ k : Fin (n + 1 + S.card), u k * f (z k) =
    (∑ i, u₁ i * f (x i)) + u₀ * f z₀ + ∑ s ∈ S, uS s * f (zS s) at hexpand
  rw [hexpand] at hkar
  have hnegS : ∑ s ∈ S, uS s * f (zS s) = -∑ s ∈ S, b s * (∑ v, r s v * w v) * f (zS s) := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun s _ ↦ ?_
    dsimp only [uS]
    ring
  rw [hnegS] at hkar
  dsimp only [u₁, u₀, z₀, zS] at hkar
  linarith

private lemma convexOn_smul_sub {I : Set ℝ} (hI : Convex ℝ I) (σ c : ℝ) :
    ConvexOn ℝ I (fun t ↦ σ * (t - c)) := by
  refine ⟨hI, fun x _ y _ p q _ _ hpq ↦ le_of_eq ?_⟩
  simp only [smul_eq_mul]
  linear_combination σ * c * hpq

private lemma convexOn_abs_sub {I : Set ℝ} (hI : Convex ℝ I) (c : ℝ) :
    ConvexOn ℝ I (fun t ↦ |t - c|) := by
  refine ⟨hI, fun x _ y _ p q hp hq hpq ↦ ?_⟩
  simp only [smul_eq_mul]
  have hlin : p * x + q * y - c = p * (x - c) + q * (y - c) := by
    linear_combination c * hpq
  rw [hlin]
  exact (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_nonneg hp, abs_of_nonneg hq])

private lemma eq_zero_of_sum_mul_eq_zero {n : ℕ} {w c : Fin n → ℝ}
    (hw : ∀ i, 0 < w i) (hc : ∀ i, 0 ≤ c i) (hsum : ∑ i, c i * w i = 0) :
    ∀ i, c i = 0 := by
  intro i
  have h0 : c i * w i = 0 :=
    (sum_eq_zero_iff_of_nonneg fun k _ ↦ mul_nonneg (hc k) (hw k).le).mp hsum i (mem_univ i)
  exact (mul_eq_zero.mp h0).resolve_right (hw i).ne'

private lemma necessary_eq_of_popoviciu {n : ℕ} {ι : Type*} (S : Finset ι)
    {I : Set ℝ} (hI : Convex ℝ I) (a w : Fin n → ℝ) (a₀ : ℝ)
    (r : ι → Fin n → ℝ) (b : ι → ℝ)
    (hw : ∀ i, 0 < w i) (hr : ∀ s ∈ S, ∀ i, 0 ≤ r s i)
    (hineq : ∀ (f : ℝ → ℝ) (x : Fin n → ℝ), ConvexOn ℝ I f → (∀ i, x i ∈ I) →
      ∑ s ∈ S, b s * (∑ v, r s v * w v) *
          f ((∑ v, r s v * w v * x v) / ∑ v, r s v * w v) ≤
        ∑ i, a i * w i * f (x i) +
          a₀ * (∑ v, w v) * f ((∑ v, w v * x v) / ∑ v, w v))
    {u v : ℝ} (hu : u ∈ I) (hv : v ∈ I) (huv : u < v) (i : Fin n) :
    a i + a₀ = ∑ s ∈ S, b s * r s i := by
  let x : Fin n → ℝ := fun k ↦ if k = i then v else u
  have hx : ∀ k, x k ∈ I := fun k ↦ by
    dsimp only [x]
    split_ifs
    · exact hv
    · exact hu
  have hw_pos : 0 < ∑ k, w k :=
    sum_pos (fun k _ ↦ hw k) ⟨i, mem_univ i⟩
  have htest : ∀ σ : ℝ,
      σ * (∑ s ∈ S, b s * r s i) * w i * (v - u) ≤ σ * (a i + a₀) * w i * (v - u) := by
    intro σ
    have hineq_σ := hineq (fun t ↦ σ * (t - u)) x (convexOn_smul_sub hI σ u) hx
    have hLHS :
        ∑ s ∈ S, b s * (∑ k, r s k * w k) *
            (σ * ((∑ k, r s k * w k * x k) / ∑ k, r s k * w k - u)) =
          σ * (∑ s ∈ S, b s * r s i) * w i * (v - u) := by
      rw [mul_sum, sum_mul, sum_mul]
      refine sum_congr rfl fun s hs ↦ ?_
      by_cases hsw : ∑ k, r s k * w k = 0
      · have hrs_zero := eq_zero_of_sum_mul_eq_zero hw (hr s hs) hsw i
        rw [hsw, hrs_zero]
        ring
      · have hsub : (∑ k, r s k * w k * x k) / ∑ k, r s k * w k - u =
            r s i * w i * (v - u) / ∑ k, r s k * w k := by
          rw [div_sub' hsw, sum_mul]
          congr 1
          rw [← sum_sub_distrib, sum_eq_single i]
          · simp only [x, ↓reduceIte]
            ring
          · intro k _ hki
            simp only [x, hki, ↓reduceIte]
            ring
          · intro hi
            exact absurd (mem_univ i) hi
        rw [hsub]
        have hmul : b s * (∑ k, r s k * w k) *
            (σ * (r s i * w i * (v - u) / ∑ k, r s k * w k)) =
            σ * (b s * r s i) * w i * (v - u) *
              ((∑ k, r s k * w k) / ∑ k, r s k * w k) := by ring
        rw [hmul, div_self hsw, mul_one]
    have hRHS :
        ∑ k, a k * w k * (σ * (x k - u)) +
            a₀ * (∑ k, w k) * (σ * ((∑ k, w k * x k) / ∑ k, w k - u)) =
          σ * (a i + a₀) * w i * (v - u) := by
      have hsum1 : ∑ k, a k * w k * (σ * (x k - u)) = σ * a i * w i * (v - u) := by
        rw [sum_eq_single i]
        · simp only [x, ↓reduceIte]
          ring
        · intro k _ hki
          simp only [x, hki, ↓reduceIte, sub_self, mul_zero]
        · intro hi
          exact absurd (mem_univ i) hi
      have hsub : (∑ k, w k * x k) / ∑ k, w k - u =
          w i * (v - u) / ∑ k, w k := by
        rw [div_sub' hw_pos.ne', sum_mul]
        congr 1
        rw [← sum_sub_distrib, sum_eq_single i]
        · simp only [x, ↓reduceIte]
          ring
        · intro k _ hki
          simp only [x, hki, ↓reduceIte]
          ring
        · intro hi
          exact absurd (mem_univ i) hi
      rw [hsum1, hsub]
      have hmul : a₀ * (∑ k, w k) * (σ * (w i * (v - u) / ∑ k, w k)) =
          σ * a₀ * w i * (v - u) * ((∑ k, w k) / ∑ k, w k) := by ring
      rw [hmul, div_self hw_pos.ne', mul_one]
      ring
    rw [hLHS, hRHS] at hineq_σ
    exact hineq_σ
  have hpos := htest 1
  have hneg := htest (-1)
  have heq_mul : (a i + a₀) * (w i * (v - u)) =
      (∑ s ∈ S, b s * r s i) * (w i * (v - u)) := by linarith
  have hfac_ne : w i * (v - u) ≠ 0 := (mul_pos (hw i) (sub_pos.mpr huv)).ne'
  exact mul_right_cancel₀ hfac_ne heq_mul

private lemma necessary_abs_diff_of_popoviciu {n : ℕ} {ι : Type*} (S : Finset ι)
    {I : Set ℝ} (hI : Convex ℝ I) (a w : Fin n → ℝ) (a₀ : ℝ)
    (r : ι → Fin n → ℝ) (b : ι → ℝ)
    (hw : ∀ i, 0 < w i) (hr : ∀ s ∈ S, ∀ i, 0 ≤ r s i)
    (hineq : ∀ (f : ℝ → ℝ) (x : Fin n → ℝ), ConvexOn ℝ I f → (∀ i, x i ∈ I) →
      ∑ s ∈ S, b s * (∑ v, r s v * w v) *
          f ((∑ v, r s v * w v * x v) / ∑ v, r s v * w v) ≤
        ∑ i, a i * w i * f (x i) +
          a₀ * (∑ v, w v) * f ((∑ v, w v * x v) / ∑ v, w v))
    {u v : ℝ} (hu : u ∈ I) (hv : v ∈ I) (huv : u < v)
    {i j : Fin n} (hij : i ≠ j) :
    ∑ s ∈ S, b s * |r s i - r s j| ≤ a i + a j := by
  have hIcc_sub : Set.Icc u v ⊆ I := hI.ordConnected.out hu hv
  let m : ℝ := (u + v) / 2
  let δ : ℝ := ((v - u) / 2) * min (w i) (w j)
  have hδ_pos : 0 < δ :=
    mul_pos (div_pos (sub_pos.mpr huv) zero_lt_two) (lt_min (hw i) (hw j))
  let x : Fin n → ℝ := fun k ↦ if k = i then m + δ / w i else if k = j then m - δ / w j else m
  have hδi_le : δ / w i ≤ (v - u) / 2 := by
    rw [div_le_iff₀ (hw i)]
    exact mul_le_mul_of_nonneg_left (min_le_left _ _)
      (div_nonneg (sub_pos.mpr huv).le zero_le_two)
  have hδj_le : δ / w j ≤ (v - u) / 2 := by
    rw [div_le_iff₀ (hw j)]
    exact mul_le_mul_of_nonneg_left (min_le_right _ _)
      (div_nonneg (sub_pos.mpr huv).le zero_le_two)
  have hx : ∀ k, x k ∈ I := fun k ↦ by
    apply hIcc_sub
    dsimp only [x]
    split_ifs
    · constructor
      · have h1 : u ≤ m := by dsimp only [m]; linarith
        have h2 : 0 ≤ δ / w i := div_nonneg hδ_pos.le (hw i).le
        linarith
      · dsimp only [m] at *
        linarith
    · constructor
      · dsimp only [m] at *
        linarith
      · have h1 : m ≤ v := by dsimp only [m]; linarith
        have h2 : 0 ≤ δ / w j := div_nonneg hδ_pos.le (hw j).le
        linarith
    · constructor <;> (dsimp only [m]; linarith)
  have hwx_term : ∀ k : Fin n, w k * (x k - m) =
      (if k = i then δ else 0) + (if k = j then -δ else 0) := by
    intro k
    dsimp only [x]
    by_cases hki : k = i <;> by_cases hkj : k = j
    · exact absurd (hki.symm.trans hkj) hij
    · subst hki
      simp only [hij, ↓reduceIte, add_zero]
      field_simp [(hw k).ne']
      ring
    · subst hkj
      simp only [hij.symm, ↓reduceIte, zero_add]
      field_simp [(hw k).ne']
      ring
    · simp only [hki, hkj, ↓reduceIte, sub_self, mul_zero, add_zero]
  have hw_pos : 0 < ∑ k, w k :=
    sum_pos (fun k _ ↦ hw k) ⟨i, mem_univ i⟩
  have hineq_abs := hineq (fun t ↦ |t - m|) x (convexOn_abs_sub hI m) hx
  have hLHS :
      ∑ s ∈ S, b s * (∑ k, r s k * w k) *
          |(∑ k, r s k * w k * x k) / ∑ k, r s k * w k - m| =
        (∑ s ∈ S, b s * |r s i - r s j|) * δ := by
    rw [sum_mul]
    refine sum_congr rfl fun s hs ↦ ?_
    by_cases hsw : ∑ k, r s k * w k = 0
    · have hri := eq_zero_of_sum_mul_eq_zero hw (hr s hs) hsw i
      have hrj := eq_zero_of_sum_mul_eq_zero hw (hr s hs) hsw j
      rw [hsw, hri, hrj]
      simp
    · have hsw_pos : 0 < ∑ k, r s k * w k :=
        lt_of_le_of_ne (sum_nonneg fun k _ ↦ mul_nonneg (hr s hs k) (hw k).le)
          (Ne.symm hsw)
      have hnum : ∑ k, r s k * (w k * (x k - m)) = (r s i - r s j) * δ := by
        simp_rw [hwx_term, mul_add, sum_add_distrib]
        simp only [mul_ite, mul_zero, mul_neg, sum_ite_eq', mem_univ, ↓reduceIte]
        ring
      have hsub : (∑ k, r s k * w k * x k) / ∑ k, r s k * w k - m =
          (r s i - r s j) * δ / ∑ k, r s k * w k := by
        rw [div_sub' hsw, sum_mul, ← hnum, ← sum_sub_distrib]
        congr 1
        refine sum_congr rfl fun k _ ↦ ?_
        ring
      rw [hsub, abs_div, abs_of_pos hsw_pos, abs_mul, abs_of_pos hδ_pos]
      have hmul : b s * (∑ k, r s k * w k) *
          (|r s i - r s j| * δ / ∑ k, r s k * w k) =
          b s * |r s i - r s j| * δ * ((∑ k, r s k * w k) / ∑ k, r s k * w k) := by ring
      rw [hmul, div_self hsw, mul_one]
  have hRHS1 : ∑ k, a k * w k * |x k - m| = (a i + a j) * δ := by
    have hterm : ∀ k : Fin n, a k * w k * |x k - m| =
        (if k = i then a i * δ else 0) + (if k = j then a j * δ else 0) := by
      intro k
      dsimp only [x]
      by_cases hki : k = i <;> by_cases hkj : k = j
      · exact absurd (hki.symm.trans hkj) hij
      · subst hki
        simp only [hkj, ↓reduceIte, add_sub_cancel_left, add_zero,
          abs_of_pos (div_pos hδ_pos (hw k))]
        rw [mul_assoc, mul_div_cancel₀ δ (hw k).ne']
      · subst hkj
        simp only [hki, ↓reduceIte, sub_sub_cancel_left, zero_add, abs_neg,
          abs_of_pos (div_pos hδ_pos (hw k))]
        rw [mul_assoc, mul_div_cancel₀ δ (hw k).ne']
      · simp only [hki, hkj, ↓reduceIte, sub_self, abs_zero, mul_zero, add_zero]
    simp_rw [hterm, sum_add_distrib]
    simp only [sum_ite_eq', mem_univ, ↓reduceIte]
    ring
  have hRHS2 : (∑ k, w k * x k) / ∑ k, w k = m := by
    have hnum : ∑ k, w k * (x k - m) = 0 := by
      simp_rw [hwx_term, sum_add_distrib]
      simp only [sum_ite_eq', mem_univ, ↓reduceIte, add_neg_cancel]
    rw [← sub_eq_zero, div_sub' hw_pos.ne', sum_mul]
    have hzero : ∑ k, w k * x k - ∑ k, w k * m = ∑ k, w k * (x k - m) := by
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun k _ ↦ ?_
      ring
    rw [hzero, hnum, zero_div]
  rw [hLHS, hRHS1, hRHS2, sub_self, abs_zero, mul_zero, add_zero] at hineq_abs
  exact le_of_mul_le_mul_right hineq_abs hδ_pos

/-- **Popoviciu-type criterion for convex functions (necessity)**: on any nontrivial convex set
`I ⊆ ℝ` with positive weights `w i > 0` and nonnegative coefficients `r s i ≥ 0` (`s ∈ S`), if the
Popoviciu-type inequality holds for every function `f : ℝ → ℝ` convex on `I` and every tuple
`x : Fin n → ℝ` in `I`, then `a i + a₀ = ∑ s ∈ S, b s * r s i` for all `i` and
`∑ s ∈ S, b s * |r s i - r s j| ≤ a i + a j` for all `i ≠ j`. -/
theorem popoviciu_criterion_necessary {n : ℕ} {ι : Type*} (S : Finset ι)
    {I : Set ℝ} (hI : Convex ℝ I) (hIn : I.Nontrivial)
    (a w : Fin n → ℝ) (a₀ : ℝ) (r : ι → Fin n → ℝ) (b : ι → ℝ)
    (hw : ∀ i, 0 < w i) (hr : ∀ s ∈ S, ∀ i, 0 ≤ r s i)
    (hineq : ∀ (f : ℝ → ℝ) (x : Fin n → ℝ), ConvexOn ℝ I f → (∀ i, x i ∈ I) →
      ∑ s ∈ S, b s * (∑ v, r s v * w v) *
          f ((∑ v, r s v * w v * x v) / ∑ v, r s v * w v) ≤
        ∑ i, a i * w i * f (x i) +
          a₀ * (∑ v, w v) * f ((∑ v, w v * x v) / ∑ v, w v)) :
    (∀ i, a i + a₀ = ∑ s ∈ S, b s * r s i) ∧
      (∀ i j : Fin n, i ≠ j → ∑ s ∈ S, b s * |r s i - r s j| ≤ a i + a j) := by
  obtain ⟨p₁, hp₁, p₂, hp₂, hpne⟩ := hIn
  obtain ⟨u, hu, v, hv, huv⟩ : ∃ u ∈ I, ∃ v ∈ I, u < v := by
    rcases lt_or_gt_of_ne hpne with h | h
    · exact ⟨p₁, hp₁, p₂, hp₂, h⟩
    · exact ⟨p₂, hp₂, p₁, hp₁, h⟩
  refine ⟨fun i ↦ necessary_eq_of_popoviciu S hI a w a₀ r b hw hr hineq hu hv huv i,
    fun i j hij ↦ necessary_abs_diff_of_popoviciu S hI a w a₀ r b hw hr hineq hu hv huv hij⟩

/-- Counterexample showing that testing the Popoviciu-type inequality at `f = abs` and the
unscaled tuple `x = (1, -1)` can satisfy every weight, nonnegativity, nonzero-sum, and linear
equality condition together with the inequality itself (`10 ≤ 10`) while violating the pairwise
condition `∑ s ∈ S, b s * |r s 0 - r s 1| ≤ a 0 + a 1` (`2 < 4`) when the weights `w` are
unequal. -/
theorem popoviciu_criterion_unscaled_sketch_counterexample :
    let S : Finset (Fin 2) := Finset.univ
    let I : Set ℝ := Set.Icc (-1 : ℝ) 1
    let w : Fin 2 → ℝ := ![3, 1]
    let a : Fin 2 → ℝ := ![2, 0]
    let a₀ : ℝ := 2
    let b : Fin 2 → ℝ := ![1, 1]
    let r : Fin 2 → Fin 2 → ℝ := ![ ![3, 0], ![1, 2] ]
    let x : Fin 2 → ℝ := ![1, -1]
    ConvexOn ℝ I abs ∧ (∀ i, x i ∈ I) ∧ (∀ i, 0 < w i) ∧ (∑ v, w v ≠ 0) ∧
      (∀ i, 0 ≤ a i) ∧ 0 ≤ a₀ ∧ (∀ s ∈ S, 0 ≤ b s) ∧
      (∀ s ∈ S, ∀ i, 0 ≤ r s i) ∧ (∀ s ∈ S, ∑ v, r s v * w v ≠ 0) ∧
      (∀ i, a i + a₀ = ∑ s ∈ S, b s * r s i) ∧
      (∑ s ∈ S, b s * (∑ v, r s v * w v) *
          |(∑ v, r s v * w v * x v) / ∑ v, r s v * w v| ≤
        ∑ i, a i * w i * |x i| +
          a₀ * (∑ v, w v) * |(∑ v, w v * x v) / ∑ v, w v|) ∧
      a 0 + a 1 < ∑ s ∈ S, b s * |r s 0 - r s 1| := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using convexOn_abs_sub (convex_Icc (-1 : ℝ) 1) 0
  · intro i
    fin_cases i <;> constructor <;> norm_num
  · intro i
    fin_cases i <;> norm_num
  · norm_num [Fin.sum_univ_two]
  · intro i
    fin_cases i <;> norm_num
  · norm_num
  · intro s _
    fin_cases s <;> norm_num
  · intro s _ i
    fin_cases s <;> fin_cases i <;> norm_num
  · intro s _
    fin_cases s <;> norm_num [Fin.sum_univ_two]
  · intro i
    fin_cases i <;> norm_num [Fin.sum_univ_two]
  · norm_num [Fin.sum_univ_two]
  · norm_num [Fin.sum_univ_two]

/-- Joint intended-domain non-vacuity witness for `popoviciu_criterion` on `n = 3` with
non-uniform positive weights `w = ![1, 2, 3]`, non-degenerate interval `I = Set.Icc (-1 : ℝ) 5`,
non-affine convex function `f = fun t ↦ t ^ 2`, and points `x = ![0, 1, 4]`, satisfying all
hypotheses simultaneously and exhibiting strict inequality (`1148 / 15 < 248 / 3`). -/
private lemma popoviciu_criterion_joint_witness :
    let S : Finset (Fin 3) := Finset.univ
    let I : Set ℝ := Set.Icc (-1 : ℝ) 5
    let f : ℝ → ℝ := fun t ↦ t ^ 2
    let a : Fin 3 → ℝ := ![1, 1, 1]
    let w : Fin 3 → ℝ := ![1, 2, 3]
    let x : Fin 3 → ℝ := ![0, 1, 4]
    let a₀ : ℝ := 1
    let r : Fin 3 → Fin 3 → ℝ := ![ ![0, 1, 1], ![1, 0, 1], ![1, 1, 0] ]
    let b : Fin 3 → ℝ := ![1, 1, 1]
    (∀ i, 0 ≤ a i) ∧ 0 ≤ a₀ ∧ (∀ s ∈ S, ∀ i, 0 ≤ r s i) ∧ (∀ s ∈ S, 0 ≤ b s) ∧
      (∀ i, a i + a₀ = ∑ s ∈ S, b s * r s i) ∧
      (∀ i j : Fin 3, i ≠ j → ∑ s ∈ S, b s * |r s i - r s j| ≤ a i + a j) ∧
      ConvexOn ℝ I f ∧ (∀ i, 0 ≤ w i) ∧ (∑ v, w v ≠ 0) ∧
      (∀ s ∈ S, ∑ v, r s v * w v ≠ 0) ∧ (∀ i, x i ∈ I) ∧
      (∑ s ∈ S, b s * (∑ v, r s v * w v) *
          f ((∑ v, r s v * w v * x v) / ∑ v, r s v * w v) <
        ∑ i, a i * w i * f (x i) +
          a₀ * (∑ v, w v) * f ((∑ v, w v * x v) / ∑ v, w v)) ∧
      (∑ s ∈ S, b s * (∑ v, r s v * w v) *
          f ((∑ v, r s v * w v * x v) / ∑ v, r s v * w v) ≤
        ∑ i, a i * w i * f (x i) +
          a₀ * (∑ v, w v) * f ((∑ v, w v * x v) / ∑ v, w v)) := by
  intro S I f a w x a₀ r b
  have ha : ∀ i, 0 ≤ a i := fun i ↦ by fin_cases i <;> norm_num [a]
  have ha₀ : 0 ≤ a₀ := by norm_num [a₀]
  have hr : ∀ s ∈ S, ∀ i, 0 ≤ r s i := fun s _ i ↦ by
    fin_cases s <;> fin_cases i <;> norm_num [r]
  have hb : ∀ s ∈ S, 0 ≤ b s := fun s _ ↦ by fin_cases s <;> norm_num [b]
  have heq : ∀ i, a i + a₀ = ∑ s ∈ S, b s * r s i := fun i ↦ by
    fin_cases i <;> norm_num [Fin.sum_univ_three, S, a, a₀, b, r]
  have hdiff : ∀ i j : Fin 3, i ≠ j → ∑ s ∈ S, b s * |r s i - r s j| ≤ a i + a j := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · norm_num [Fin.sum_univ_three, S, a, b, r]
    · norm_num [Fin.sum_univ_three, S, a, b, r]
    · norm_num [Fin.sum_univ_three, S, a, b, r]
    · exact absurd rfl hij
    · norm_num [Fin.sum_univ_three, S, a, b, r]
    · norm_num [Fin.sum_univ_three, S, a, b, r]
    · norm_num [Fin.sum_univ_three, S, a, b, r]
    · exact absurd rfl hij
  have hf : ConvexOn ℝ I f := by
    refine ⟨convex_Icc (-1 : ℝ) 5, fun y₁ _ y₂ _ p q hp hq hpq ↦ ?_⟩
    simp only [smul_eq_mul, f]
    have hid : p * y₁ ^ 2 + q * y₂ ^ 2 - (p * y₁ + q * y₂) ^ 2 =
        p * q * (y₁ - y₂) ^ 2 + (1 - (p + q)) * (p * y₁ ^ 2 + q * y₂ ^ 2) := by ring
    have hrem : 1 - (p + q) = 0 := by linarith
    rw [hrem, zero_mul, add_zero] at hid
    have hnn : 0 ≤ p * q * (y₁ - y₂) ^ 2 := mul_nonneg (mul_nonneg hp hq) (sq_nonneg _)
    linarith
  have hw : ∀ i, 0 ≤ w i := fun i ↦ by fin_cases i <;> norm_num [w]
  have hw_sum : ∑ v, w v ≠ 0 := by norm_num [Fin.sum_univ_three, w]
  have hrw_sum : ∀ s ∈ S, ∑ v, r s v * w v ≠ 0 := fun s _ ↦ by
    fin_cases s <;> norm_num [Fin.sum_univ_three, r, w]
  have hx : ∀ i, x i ∈ I := fun i ↦ by
    fin_cases i <;> constructor <;> norm_num [x]
  have hlt :
      ∑ s ∈ S, b s * (∑ v, r s v * w v) *
          f ((∑ v, r s v * w v * x v) / ∑ v, r s v * w v) <
        ∑ i, a i * w i * f (x i) +
          a₀ * (∑ v, w v) * f ((∑ v, w v * x v) / ∑ v, w v) := by
    norm_num [Fin.sum_univ_three, S, f, a, w, x, a₀, r, b]
  have hle := popoviciu_criterion S a w x a₀ r b hr hb heq hdiff hf hw hw_sum hrw_sum hx
  exact ⟨ha, ha₀, hr, hb, heq, hdiff, hf, hw, hw_sum, hrw_sum, hx, hlt, hle⟩

end Papers.arxiv_0803_2958

end
