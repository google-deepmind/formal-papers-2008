module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Basic.Real.Basic

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Papers.arxiv_0803_2958.Criterion

/-!
# Cyclic Convex Inequalities and Rozenberg's Four-Variable Inequality

Formalization under standard Lean axioms of Section 8 and the Abstract inequality of Darij
Grinberg, *Generalizations of Popoviciu's inequality* (`arXiv:0803.2958v1`, `main.tex`, lines
49–55 and 2032–2365):

1. **Cyclic shift indexing on `Fin n`** (`cyclicShift`, `cyclicShiftEquiv`): cyclic index
   reduction modulo `n` for arbitrary integer offsets `r : ℤ`, together with its bijection API.
2. **Weighted cyclic Popoviciu inequality** (`popoviciu_cyclic_weighted`): for nonnegative weights
   `w` with `w_tot = ∑ v, w v ≠ 0` and `w_tot + (w s - w (cyclicShift s r)) ≠ 0`, every function
   `f` convex on `I ⊆ ℝ` and points `x : Fin n → ℝ` in `I` satisfy
   `∑ s, (w_tot + (w s - w (cyclicShift s r))) *`
   `f ((∑ v, w v * x v + (w s * x s - w (cyclicShift s r) * x (cyclicShift s r))) /`
   `(w_tot + (w s - w (cyclicShift s r)))) ≤`
   `2 * ∑ i, w i * f (x i) + ((n : ℝ) - 2) * w_tot * f ((∑ v, w v * x v) / w_tot)`, proved by
   applying `popoviciu_criterion` for `2 ≤ n` and directly at `n = 1`.
3. **Unweighted cyclic inequality** (`popoviciu_cyclic`): specializing all weights to `1` gives
   `n * ∑ s, f (x_bar + (x s - x (cyclicShift s r)) / n) ≤`
   `2 * ∑ i, f (x i) + n * (n - 2) * f x_bar` for all `n : ℕ` and `r : ℤ`.
4. **Cîrtoaje's off-diagonal sum inequality** (`cirtoaje_off_diag_sum`): summing `popoviciu_cyclic`
   over `1 ≤ r < n` yields
   `n * ∑ i, ∑ j ∈ Finset.univ.erase i, f (x_bar + (x i - x j) / n) ≤`
   `2 * (n - 1) * ∑ i, f (x i) + n * (n - 1) * (n - 2) * f x_bar`.
5. **Rozenberg's four-variable inequality** (`rozenberg_four_pow_ineq`): for `a, b, c, d ≥ 0`,
   `2 * (a ^ 2 * b * c + b ^ 2 * c * d + c ^ 2 * d * a + d ^ 2 * a * b) ≤`
   `a ^ 4 + b ^ 4 + c ^ 4 + d ^ 4 + 4 * a * b * c * d`, proved via `popoviciu_cyclic` with
   `f = Real.exp` at `n = 4, r = 3` on positive inputs and by a sum-of-squares identity when any
   variable vanishes.

## Main declarations

All declarations live in `namespace Papers.«arxiv-0803.2958»`:

* `cyclicShift`, `cyclicShift_def`, `cyclicShift_val`, `cyclicShift_zero`, `cyclicShift_add`,
  `cyclicShift_neg_cyclicShift`, `cyclicShift_cyclicShift_neg`, `cyclicShiftEquiv`,
  `cyclicShiftEquiv_apply`, `cyclicShiftEquiv_symm_apply`
* `popoviciu_cyclic_weighted`
* `popoviciu_cyclic`
* `cirtoaje_off_diag_sum`
* `rozenberg_four_pow_ineq`

## Source correspondence

Corresponds to `main.tex` (`arXiv:0803.2958v1`), Abstract and
Section 8 (lines 49–55, 2032–2365):

* Abstract & Section 8, Theorem 15a (`main.tex`, lines 49–55, 2041–2056, 2280): `popoviciu_cyclic`.
* Section 8, Theorem 15b (`main.tex`, lines 2061–2278): `popoviciu_cyclic_weighted` (including
  `n = 1` noted in line 2087, and quantifying `s` over `Fin n`).
* Section 8, Theorem 16 (`main.tex`, lines 2288–2298): `cirtoaje_off_diag_sum`.
* Section 8, Theorem 17 (`main.tex`, lines 2306–2364): `rozenberg_four_pow_ineq`.
-/

public section

open Finset

namespace Papers.arxiv_0803_2958

/-- Cyclic shift of `s : Fin n` by an integer offset `r : ℤ` modulo `n`. -/
@[expose] def cyclicShift {n : ℕ} (s : Fin n) (r : ℤ) : Fin n :=
  ⟨Int.natMod (s.val + r) n, Int.natMod_lt s.pos.ne'⟩

/-- Definitional characterization of `cyclicShift`. -/
theorem cyclicShift_def {n : ℕ} (s : Fin n) (r : ℤ) :
    cyclicShift s r = ⟨Int.natMod (s.val + r) n, Int.natMod_lt s.pos.ne'⟩ :=
  rfl

/-- Underlying natural number value of `cyclicShift s r`. -/
theorem cyclicShift_val {n : ℕ} (s : Fin n) (r : ℤ) :
    (cyclicShift s r).val = Int.natMod (s.val + r) n :=
  rfl

/-- Shifting cyclically by `0` leaves an index unchanged. -/
@[local simp]
theorem cyclicShift_zero {n : ℕ} (s : Fin n) : cyclicShift s 0 = s := by
  ext
  rw [cyclicShift_val, add_zero, Int.natMod,
    Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr s.isLt), Int.toNat_natCast]

/-- Additive composition law for `cyclicShift`. -/
theorem cyclicShift_add {n : ℕ} (s : Fin n) (r₁ r₂ : ℤ) :
    cyclicShift (cyclicShift s r₁) r₂ = cyclicShift s (r₁ + r₂) := by
  ext
  simp only [cyclicShift_val, Int.natMod]
  have hmod : (((((s.val : ℤ) + r₁) % (n : ℤ)).toNat : ℤ) + r₂) % (n : ℤ) =
      ((s.val : ℤ) + (r₁ + r₂)) % (n : ℤ) := by
    have hn_nonneg : 0 ≤ (((s.val : ℤ) + r₁) % (n : ℤ)) :=
      Int.emod_nonneg _ (Int.natCast_ne_zero.mpr s.pos.ne')
    rw [Int.toNat_of_nonneg hn_nonneg, Int.add_emod, Int.emod_emod, ← Int.add_emod, add_assoc]
  rw [hmod]

/-- Shifting cyclically by `r` then `-r` recovers the original index. -/
@[local simp]
theorem cyclicShift_neg_cyclicShift {n : ℕ} (s : Fin n) (r : ℤ) :
    cyclicShift (cyclicShift s r) (-r) = s := by
  rw [cyclicShift_add, add_neg_cancel, cyclicShift_zero]

/-- Shifting cyclically by `-r` then `r` recovers the original index. -/
@[local simp]
theorem cyclicShift_cyclicShift_neg {n : ℕ} (s : Fin n) (r : ℤ) :
    cyclicShift (cyclicShift s (-r)) r = s := by
  rw [cyclicShift_add, neg_add_cancel, cyclicShift_zero]

/-- Cyclic shift by `r : ℤ` as an equivalence `Fin n ≃ Fin n`. -/
@[expose] def cyclicShiftEquiv (n : ℕ) (r : ℤ) : Fin n ≃ Fin n where
  toFun s := cyclicShift s r
  invFun s := cyclicShift s (-r)
  left_inv s := cyclicShift_neg_cyclicShift s r
  right_inv s := cyclicShift_cyclicShift_neg s r

/-- Forward application of `cyclicShiftEquiv`. -/
@[local simp]
theorem cyclicShiftEquiv_apply {n : ℕ} (r : ℤ) (s : Fin n) :
    cyclicShiftEquiv n r s = cyclicShift s r :=
  rfl

/-- Inverse application of `cyclicShiftEquiv`. -/
@[local simp]
theorem cyclicShiftEquiv_symm_apply {n : ℕ} (r : ℤ) (s : Fin n) :
    (cyclicShiftEquiv n r).symm s = cyclicShift s (-r) :=
  rfl

private lemma sum_cyclicShift_indicator {n : ℕ} (i : Fin n) (r : ℤ) :
    ∑ s : Fin n, (if i = cyclicShift s r then (1 : ℝ) else 0) = 1 := by
  have heq : ∀ s : Fin n, (i = cyclicShift s r ↔ s = cyclicShift i (-r)) := fun s ↦
    ⟨fun h ↦ by rw [h, cyclicShift_neg_cyclicShift],
     fun h ↦ by rw [h, cyclicShift_cyclicShift_neg]⟩
  simp only [heq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma sum_cyclicShift_mul {n : ℕ} (r : ℤ) (g : Fin n → ℝ) (i : Fin n) :
    ∑ v : Fin n, (if v = cyclicShift i r then (1 : ℝ) else 0) * g v = g (cyclicShift i r) := by
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- **Weighted cyclic Popoviciu inequality**: for `f : ℝ → ℝ` convex on `I ⊆ ℝ`, `x : Fin n → ℝ`
in `I`, nonnegative weights `w : Fin n → ℝ` with `∑ v, w v ≠ 0` and
`(∑ v, w v) + (w s - w (cyclicShift s r)) ≠ 0` for all `s : Fin n`, and any integer `r : ℤ`,
`∑ s, ((∑ v, w v) + (w s - w (cyclicShift s r))) *`
`f (((∑ v, w v * x v) + (w s * x s - w (cyclicShift s r) * x (cyclicShift s r))) /`
`((∑ v, w v) + (w s - w (cyclicShift s r)))) ≤`
`2 * ∑ i, w i * f (x i) + ((n : ℝ) - 2) * (∑ v, w v) * f ((∑ v, w v * x v) / ∑ v, w v)`. -/
theorem popoviciu_cyclic_weighted {n : ℕ} {I : Set ℝ} {f : ℝ → ℝ}
    {x w : Fin n → ℝ} (r : ℤ)
    (hf : ConvexOn ℝ I f) (hx : ∀ i, x i ∈ I) (hw : ∀ i, 0 ≤ w i)
    (hw_sum : ∑ v, w v ≠ 0)
    (hw_shift : ∀ s : Fin n, (∑ v, w v) + (w s - w (cyclicShift s r)) ≠ 0) :
    ∑ s : Fin n, ((∑ v, w v) + (w s - w (cyclicShift s r))) *
        f (((∑ v, w v * x v) + (w s * x s - w (cyclicShift s r) * x (cyclicShift s r))) /
          ((∑ v, w v) + (w s - w (cyclicShift s r)))) ≤
      2 * ∑ i, w i * f (x i) +
        ((n : ℝ) - 2) * (∑ v, w v) * f ((∑ v, w v * x v) / ∑ v, w v) := by
  classical
  rcases Nat.lt_trichotomy n 1 with hn0 | rfl | hn2
  · obtain rfl : n = 0 := by omega
    simp at hw_sum
  · have hshift0 : cyclicShift (0 : Fin 1) r = 0 := Subsingleton.elim _ _
    have hw0 : w 0 ≠ 0 := by simpa using hw_sum
    simp only [Fin.sum_univ_one, hshift0, sub_self, add_zero, mul_div_cancel_left₀ _ hw0,
      Nat.cast_one]
    linarith
  · let S : Finset (Fin n) := Finset.univ
    let a : Fin n → ℝ := fun _ ↦ 2
    let a₀ : ℝ := (n : ℝ) - 2
    let b : Fin n → ℝ := fun _ ↦ 1
    let rcoef : Fin n → Fin n → ℝ :=
      fun s i ↦ 1 + (if i = s then (1 : ℝ) else 0) - (if i = cyclicShift s r then (1 : ℝ) else 0)
    have hr : ∀ s ∈ S, ∀ i, 0 ≤ rcoef s i := by
      intro s _ i
      dsimp only [rcoef]
      have h1 : (0 : ℝ) ≤ if i = s then 1 else 0 := by split_ifs <;> norm_num
      have h2 : (if i = cyclicShift s r then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
      linarith
    have hb : ∀ s ∈ S, 0 ≤ b s := fun _ _ ↦ zero_le_one
    have heq : ∀ i : Fin n, a i + a₀ = ∑ s ∈ S, b s * rcoef s i := by
      intro i
      simp only [S, b, one_mul, rcoef, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      have h1 : ∑ s : Fin n, (if i = s then (1 : ℝ) else 0) = 1 := by
        have : ∀ s : Fin n,
            (if i = s then (1 : ℝ) else 0) = if s = i then (1 : ℝ) else 0 := by
          intro s
          simp [eq_comm]
        simp only [this, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [h1, sum_cyclicShift_indicator i r]
      dsimp only [a, a₀]
      ring
    have hsum_abs_one : ∀ i : Fin n, ∑ s : Fin n, |rcoef s i - 1| ≤ 2 := by
      intro i
      have hle : ∀ s : Fin n, |rcoef s i - 1| ≤
          (if i = s then (1 : ℝ) else 0) + (if i = cyclicShift s r then (1 : ℝ) else 0) := by
        intro s
        have hsub : rcoef s i - 1 =
            (if i = s then (1 : ℝ) else 0) + -(if i = cyclicShift s r then (1 : ℝ) else 0) := by
          dsimp only [rcoef]
          ring
        rw [hsub]
        refine (abs_add_le _ _).trans_eq ?_
        rw [abs_neg]
        congr 1
        · split_ifs <;> norm_num
        · split_ifs <;> norm_num
      have hsum_le := Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) ↦ hle s
      rw [Finset.sum_add_distrib] at hsum_le
      have h1 : ∑ s : Fin n, (if i = s then (1 : ℝ) else 0) = 1 := by
        have : ∀ s : Fin n,
            (if i = s then (1 : ℝ) else 0) = if s = i then (1 : ℝ) else 0 := fun s ↦ by
          simp [eq_comm]
        simp only [this, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [h1, sum_cyclicShift_indicator i r] at hsum_le
      linarith
    have hdiff : ∀ i j : Fin n, i ≠ j → ∑ s ∈ S, b s * |rcoef s i - rcoef s j| ≤ a i + a j := by
      intro i j _
      have hle : ∀ s : Fin n,
          b s * |rcoef s i - rcoef s j| ≤ |rcoef s i - 1| + |rcoef s j - 1| := by
        intro s
        dsimp only [b]
        rw [one_mul]
        have hid : rcoef s i - rcoef s j = (rcoef s i - 1) + (1 - rcoef s j) := by ring
        rw [hid]
        refine (abs_add_le _ _).trans_eq ?_
        rw [abs_sub_comm 1 (rcoef s j)]
      calc ∑ s ∈ S, b s * |rcoef s i - rcoef s j|
          ≤ ∑ s : Fin n, (|rcoef s i - 1| + |rcoef s j - 1|) :=
            Finset.sum_le_sum fun s _ ↦ hle s
        _ = (∑ s : Fin n, |rcoef s i - 1|) + ∑ s : Fin n, |rcoef s j - 1| :=
            Finset.sum_add_distrib
        _ ≤ 2 + 2 := add_le_add (hsum_abs_one i) (hsum_abs_one j)
    have hrw_eq : ∀ s : Fin n, ∑ v : Fin n, rcoef s v * w v =
        (∑ v, w v) + (w s - w (cyclicShift s r)) := by
      intro s
      have hterm : ∀ v : Fin n, rcoef s v * w v =
          w v + (if v = s then (1 : ℝ) else 0) * w v -
            (if v = cyclicShift s r then (1 : ℝ) else 0) * w v := by
        intro v
        dsimp only [rcoef]
        ring
      simp only [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      ring
    have hrwx_eq : ∀ s : Fin n, ∑ v : Fin n, rcoef s v * w v * x v =
        (∑ v, w v * x v) + (w s * x s - w (cyclicShift s r) * x (cyclicShift s r)) := by
      intro s
      have hterm : ∀ v : Fin n, rcoef s v * w v * x v =
          w v * x v + (if v = s then (1 : ℝ) else 0) * (w v * x v) -
            (if v = cyclicShift s r then (1 : ℝ) else 0) * (w v * x v) := by
        intro v
        dsimp only [rcoef]
        ring
      simp only [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      ring
    have hrw_sum : ∀ s ∈ S, ∑ v, rcoef s v * w v ≠ 0 := fun s _ ↦ by
      rw [hrw_eq s]
      exact hw_shift s
    have hcrit :=
      popoviciu_criterion S a w x a₀ rcoef b hr hb heq hdiff hf hw hw_sum hrw_sum hx
    have hLHS_congr :
        ∑ s ∈ S, b s * (∑ v, rcoef s v * w v) *
            f ((∑ v, rcoef s v * w v * x v) / ∑ v, rcoef s v * w v) =
          ∑ s : Fin n, ((∑ v, w v) + (w s - w (cyclicShift s r))) *
            f (((∑ v, w v * x v) + (w s * x s - w (cyclicShift s r) * x (cyclicShift s r))) /
              ((∑ v, w v) + (w s - w (cyclicShift s r)))) := by
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [hrw_eq s, hrwx_eq s]
      dsimp only [b]
      rw [one_mul]
    have hRHS1_congr : ∑ i, a i * w i * f (x i) = 2 * ∑ i, w i * f (x i) := by
      dsimp only [a]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hLHS_congr, hRHS1_congr] at hcrit
    exact hcrit

/-- **Unweighted cyclic Popoviciu inequality**: for `f : ℝ → ℝ` convex on `I ⊆ ℝ`,
`x : Fin n → ℝ` in `I`, and any integer `r : ℤ`,
`(n : ℝ) * ∑ s, f ((∑ v, x v) / n + (x s - x (cyclicShift s r)) / n) ≤`
`2 * ∑ i, f (x i) + (n : ℝ) * ((n : ℝ) - 2) * f ((∑ v, x v) / n)`. -/
theorem popoviciu_cyclic {n : ℕ} {I : Set ℝ} {f : ℝ → ℝ} {x : Fin n → ℝ} (r : ℤ)
    (hf : ConvexOn ℝ I f) (hx : ∀ i, x i ∈ I) :
    (n : ℝ) * ∑ s : Fin n, f ((∑ v, x v) / (n : ℝ) + (x s - x (cyclicShift s r)) / (n : ℝ)) ≤
      2 * ∑ i, f (x i) + (n : ℝ) * ((n : ℝ) - 2) * f ((∑ v, x v) / (n : ℝ)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hw_sum : ∑ _v : Fin n, (1 : ℝ) ≠ 0 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      exact hn_ne
    have hw_shift : ∀ s : Fin n,
        (∑ _v : Fin n, (1 : ℝ)) + ((1 : ℝ) - (1 : ℝ)) ≠ 0 := fun _ ↦ by
      simpa using hw_sum
    have hwt := popoviciu_cyclic_weighted (w := fun _ ↦ (1 : ℝ)) r hf hx
      (fun _ ↦ zero_le_one) hw_sum hw_shift
    have hsum1 : ∑ _v : Fin n, (1 : ℝ) = (n : ℝ) := by simp
    simp only [hsum1, sub_self, add_zero, one_mul] at hwt
    have hLHS :
        ∑ s : Fin n, (n : ℝ) * f (((∑ v, x v) + (x s - x (cyclicShift s r))) / (n : ℝ)) =
          (n : ℝ) * ∑ s : Fin n,
            f ((∑ v, x v) / (n : ℝ) + (x s - x (cyclicShift s r)) / (n : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [add_div]
    rw [hLHS] at hwt
    linarith

/-- **Cîrtoaje's off-diagonal sum inequality**: for `f : ℝ → ℝ` convex on `I ⊆ ℝ` and
`x : Fin n → ℝ` in `I`,
`(n : ℝ) * ∑ i, ∑ j ∈ Finset.univ.erase i, f ((∑ v, x v) / n + (x i - x j) / n) ≤`
`2 * ((n : ℝ) - 1) * ∑ i, f (x i) +`
`(n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * f ((∑ v, x v) / n)`. -/
theorem cirtoaje_off_diag_sum {n : ℕ} {I : Set ℝ} {f : ℝ → ℝ} {x : Fin n → ℝ}
    (hf : ConvexOn ℝ I f) (hx : ∀ i, x i ∈ I) :
    (n : ℝ) * ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
        f ((∑ v, x v) / (n : ℝ) + (x i - x j) / (n : ℝ)) ≤
      2 * ((n : ℝ) - 1) * ∑ i, f (x i) +
        (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * f ((∑ v, x v) / (n : ℝ)) := by
  rcases Nat.lt_trichotomy n 1 with hn0 | rfl | hn2
  · obtain rfl : n = 0 := by omega
    simp
  · simp
  · have hsum_cyc :
        ∑ r ∈ Finset.Ico 1 n,
            (n : ℝ) * ∑ s : Fin n,
              f ((∑ v, x v) / (n : ℝ) + (x s - x (cyclicShift s (r : ℤ))) / (n : ℝ)) ≤
          ∑ _r ∈ Finset.Ico 1 n,
            (2 * ∑ i, f (x i) + (n : ℝ) * ((n : ℝ) - 2) * f ((∑ v, x v) / (n : ℝ))) :=
      Finset.sum_le_sum fun r _ ↦ popoviciu_cyclic (r : ℤ) hf hx
    have hLHS :
        ∑ r ∈ Finset.Ico 1 n,
            (n : ℝ) * ∑ s : Fin n,
              f ((∑ v, x v) / (n : ℝ) + (x s - x (cyclicShift s (r : ℤ))) / (n : ℝ)) =
          (n : ℝ) * ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
            f ((∑ v, x v) / (n : ℝ) + (x i - x j) / (n : ℝ)) := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      refine Finset.sum_bij (fun r _ ↦ cyclicShift i (r : ℤ)) ?_ ?_ ?_ ?_
      · intro r hr
        rw [Finset.mem_Ico] at hr
        rw [Finset.mem_erase]
        refine ⟨?_, Finset.mem_univ _⟩
        intro heq
        have hmod : ((i.val : ℤ) + (r : ℤ)) % (n : ℤ) = (i.val : ℤ) % (n : ℤ) := by
          have hval : (cyclicShift i (r : ℤ)).val = i.val := congrArg Fin.val heq
          rw [cyclicShift_val, Int.natMod] at hval
          have hn_nonneg : 0 ≤ ((i.val : ℤ) + (r : ℤ)) % (n : ℤ) :=
            Int.emod_nonneg _ (Int.natCast_ne_zero.mpr (by omega))
          have hi_mod : (i.val : ℤ) % (n : ℤ) = (i.val : ℤ) :=
            Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr i.isLt)
          rw [hi_mod]
          have hvalZ := congrArg (Int.ofNat) hval
          simpa [Int.toNat_of_nonneg hn_nonneg] using hvalZ
        have hdvd : (n : ℤ) ∣ (r : ℤ) := by
          rw [Int.dvd_iff_emod_eq_zero]
          have h1 : (((i.val : ℤ) + (r : ℤ)) - (i.val : ℤ)) % (n : ℤ) = 0 := by
            rw [Int.sub_emod, hmod, sub_self, Int.zero_emod]
          simpa using h1
        have hr_lt : (r : ℤ) < (n : ℤ) := Int.ofNat_lt.mpr hr.2
        have hr_pos : 0 < (r : ℤ) := Int.ofNat_lt.mpr hr.1
        have hle := Int.le_of_dvd hr_pos hdvd
        omega
      · intro r₁ hr₁ r₂ hr₂ heq
        rw [Finset.mem_Ico] at hr₁ hr₂
        have hval := congrArg Fin.val heq
        simp only [cyclicShift_val, Int.natMod] at hval
        have hnonneg1 : 0 ≤ ((i.val : ℤ) + (r₁ : ℤ)) % (n : ℤ) :=
          Int.emod_nonneg _ (Int.natCast_ne_zero.mpr (by omega))
        have hnonneg2 : 0 ≤ ((i.val : ℤ) + (r₂ : ℤ)) % (n : ℤ) :=
          Int.emod_nonneg _ (Int.natCast_ne_zero.mpr (by omega))
        have hmod : ((i.val : ℤ) + (r₁ : ℤ)) % (n : ℤ) =
            ((i.val : ℤ) + (r₂ : ℤ)) % (n : ℤ) := by
          have := congrArg (Int.ofNat) hval
          simpa [Int.toNat_of_nonneg hnonneg1, Int.toNat_of_nonneg hnonneg2] using this
        have hdiff_mod : ((r₁ : ℤ) - (r₂ : ℤ)) % (n : ℤ) = 0 := by
          have h1 : (((i.val : ℤ) + (r₁ : ℤ)) - ((i.val : ℤ) + (r₂ : ℤ))) % (n : ℤ) = 0 := by
            rw [Int.sub_emod, hmod, sub_self, Int.zero_emod]
          simpa [add_sub_add_left_eq_sub] using h1
        have hdvd := Int.dvd_iff_emod_eq_zero.mpr hdiff_mod
        have hbd : |(r₁ : ℤ) - (r₂ : ℤ)| < (n : ℤ) := by
          rw [abs_lt]
          omega
        by_contra hne
        have hne_z : (r₁ : ℤ) - (r₂ : ℤ) ≠ 0 := by omega
        have hle : (n : ℤ) ≤ |(r₁ : ℤ) - (r₂ : ℤ)| := by
          refine Int.le_of_dvd (abs_pos.mpr hne_z) ?_
          rcases abs_choice ((r₁ : ℤ) - (r₂ : ℤ)) with habs | habs <;> rw [habs]
          · exact hdvd
          · exact hdvd.neg_right
        omega
      · intro j hj
        rw [Finset.mem_erase] at hj
        let d : ℕ := Int.natMod ((j.val : ℤ) - (i.val : ℤ)) n
        have hd_lt : d < n := Int.natMod_lt (by omega)
        have hd_ne0 : d ≠ 0 := by
          intro hd0
          have hmod0 : ((j.val : ℤ) - (i.val : ℤ)) % (n : ℤ) = 0 := by
            have hnonneg : 0 ≤ ((j.val : ℤ) - (i.val : ℤ)) % (n : ℤ) :=
              Int.emod_nonneg _ (Int.natCast_ne_zero.mpr (by omega))
            have htoNat : (((j.val : ℤ) - (i.val : ℤ)) % (n : ℤ)).toNat = 0 := hd0
            omega
          have hdvd := Int.dvd_iff_emod_eq_zero.mpr hmod0
          by_cases hji : j.val = i.val
          · exact hj.1 (Fin.ext hji)
          · have hne_z : (j.val : ℤ) - (i.val : ℤ) ≠ 0 := by omega
            have hle : (n : ℤ) ≤ |(j.val : ℤ) - (i.val : ℤ)| := by
              refine Int.le_of_dvd (abs_pos.mpr hne_z) ?_
              rcases abs_choice ((j.val : ℤ) - (i.val : ℤ)) with habs | habs <;> rw [habs]
              · exact hdvd
              · exact hdvd.neg_right
            have hi_lt : i.val < n := i.isLt
            have hj_lt : j.val < n := j.isLt
            have hbd : |(j.val : ℤ) - (i.val : ℤ)| < (n : ℤ) := abs_lt.mpr (by omega)
            omega
        refine ⟨d, Finset.mem_Ico.mpr ⟨Nat.pos_of_ne_zero hd_ne0, hd_lt⟩, ?_⟩
        ext
        dsimp only [d]
        rw [cyclicShift_val, Int.natMod, Int.natMod]
        have hnonneg : 0 ≤ ((j.val : ℤ) - (i.val : ℤ)) % (n : ℤ) :=
          Int.emod_nonneg _ (Int.natCast_ne_zero.mpr (by omega))
        have hmod : ((i.val : ℤ) + (((j.val : ℤ) - (i.val : ℤ)) % (n : ℤ)).toNat) % (n : ℤ) =
            (j.val : ℤ) := by
          rw [Int.toNat_of_nonneg hnonneg, Int.add_emod, Int.emod_emod, ← Int.add_emod]
          have hadd : (i.val : ℤ) + ((j.val : ℤ) - (i.val : ℤ)) = (j.val : ℤ) := by ring
          rw [hadd]
          exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr j.isLt)
        rw [hmod, Int.toNat_natCast]
      · intro r _
        rfl
    have hRHS :
        ∑ _r ∈ Finset.Ico 1 n,
            (2 * ∑ i, f (x i) + (n : ℝ) * ((n : ℝ) - 2) * f ((∑ v, x v) / (n : ℝ))) =
          2 * ((n : ℝ) - 1) * ∑ i, f (x i) +
            (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * f ((∑ v, x v) / (n : ℝ)) := by
      rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_one]
      ring
    rw [hLHS, hRHS] at hsum_cyc
    exact hsum_cyc

private lemma sos_three_vars_ineq {u v w : ℝ} :
    2 * u ^ 2 * v * w ≤ u ^ 4 + v ^ 4 + w ^ 4 := by
  nlinarith [sq_nonneg (u ^ 2 - v * w), sq_nonneg (v ^ 2 - w ^ 2), sq_nonneg (v * w)]

/-- **Rozenberg's four-variable inequality**: for nonnegative real numbers `a, b, c, d`,
`2 * (a ^ 2 * b * c + b ^ 2 * c * d + c ^ 2 * d * a + d ^ 2 * a * b) ≤`
`a ^ 4 + b ^ 4 + c ^ 4 + d ^ 4 + 4 * a * b * c * d`. -/
theorem rozenberg_four_pow_ineq {a b c d : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    2 * (a ^ 2 * b * c + b ^ 2 * c * d + c ^ 2 * d * a + d ^ 2 * a * b) ≤
      a ^ 4 + b ^ 4 + c ^ 4 + d ^ 4 + 4 * a * b * c * d := by
  by_cases hpos : 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d
  · obtain ⟨ha_pos, hb_pos, hc_pos, hd_pos⟩ := hpos
    let A : ℝ := Real.log (a ^ 4)
    let B : ℝ := Real.log (b ^ 4)
    let C : ℝ := Real.log (c ^ 4)
    let D : ℝ := Real.log (d ^ 4)
    let x : Fin 4 → ℝ := ![A, B, C, D]
    have hx0 : x 0 = A := rfl
    have hx1 : x 1 = B := rfl
    have hx2 : x 2 = C := rfl
    have hx3 : x 3 = D := rfl
    have hcyc := popoviciu_cyclic (n := 4) (x := x) 3 convexOn_exp (fun _ ↦ Set.mem_univ _)
    have hsum_x : ∑ v : Fin 4, x v = A + B + C + D := by
      rw [Fin.sum_univ_four, hx0, hx1, hx2, hx3]
    have hsum_fx : ∑ i : Fin 4, Real.exp (x i) = a ^ 4 + b ^ 4 + c ^ 4 + d ^ 4 := by
      rw [Fin.sum_univ_four, hx0, hx1, hx2, hx3]
      dsimp only [A, B, C, D]
      rw [Real.exp_log (pow_pos ha_pos 4), Real.exp_log (pow_pos hb_pos 4),
        Real.exp_log (pow_pos hc_pos 4), Real.exp_log (pow_pos hd_pos 4)]
    have hexp_all : Real.exp ((A + B + C + D) / 4) = a * b * c * d := by
      have harg : (A + B + C + D) / 4 = Real.log (a * b * c * d) := by
        dsimp only [A, B, C, D]
        rw [Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow,
          Real.log_mul (mul_pos (mul_pos ha_pos hb_pos) hc_pos).ne' hd_pos.ne',
          Real.log_mul (mul_pos ha_pos hb_pos).ne' hc_pos.ne',
          Real.log_mul ha_pos.ne' hb_pos.ne']
        push_cast
        ring
      rw [harg, Real.exp_log (mul_pos (mul_pos (mul_pos ha_pos hb_pos) hc_pos) hd_pos)]
    have hexp_pair : ∀ u v w : ℝ, 0 < u → 0 < v → 0 < w →
        Real.exp ((Real.log (u ^ 4) + Real.log (v ^ 4) + Real.log (w ^ 4) +
          Real.log (u ^ 4)) / 4) = u ^ 2 * v * w := by
      intro u v w hu hv hw
      have harg : (Real.log (u ^ 4) + Real.log (v ^ 4) + Real.log (w ^ 4) + Real.log (u ^ 4)) /
          4 = Real.log (u ^ 2 * v * w) := by
        rw [Real.log_pow, Real.log_pow, Real.log_pow,
          Real.log_mul (mul_pos (pow_pos hu 2) hv).ne' hw.ne',
          Real.log_mul (pow_pos hu 2).ne' hv.ne', Real.log_pow]
        push_cast
        ring
      rw [harg, Real.exp_log (mul_pos (mul_pos (pow_pos hu 2) hv) hw)]
    have hshift0 : cyclicShift (0 : Fin 4) 3 = 3 := by decide
    have hshift1 : cyclicShift (1 : Fin 4) 3 = 0 := by decide
    have hshift2 : cyclicShift (2 : Fin 4) 3 = 1 := by decide
    have hshift3 : cyclicShift (3 : Fin 4) 3 = 2 := by decide
    have hLHS_cyc :
        (4 : ℝ) * ∑ s : Fin 4,
            Real.exp ((∑ v, x v) / (4 : ℝ) + (x s - x (cyclicShift s 3)) / (4 : ℝ)) =
          4 * (a ^ 2 * b * c + b ^ 2 * c * d + c ^ 2 * d * a + d ^ 2 * a * b) := by
      rw [Fin.sum_univ_four, hshift0, hshift1, hshift2, hshift3, hsum_x, hx0, hx1, hx2, hx3]
      have h0 : (A + B + C + D) / 4 + (A - D) / 4 = (A + B + C + A) / 4 := by ring
      have h1 : (A + B + C + D) / 4 + (B - A) / 4 = (B + C + D + B) / 4 := by ring
      have h2 : (A + B + C + D) / 4 + (C - B) / 4 = (C + D + A + C) / 4 := by ring
      have h3 : (A + B + C + D) / 4 + (D - C) / 4 = (D + A + B + D) / 4 := by ring
      rw [h0, h1, h2, h3]
      dsimp only [A, B, C, D]
      rw [hexp_pair a b c ha_pos hb_pos hc_pos, hexp_pair b c d hb_pos hc_pos hd_pos,
        hexp_pair c d a hc_pos hd_pos ha_pos, hexp_pair d a b hd_pos ha_pos hb_pos]
    norm_num only at hcyc
    rw [hLHS_cyc, hsum_fx, hsum_x, hexp_all] at hcyc
    linarith
  · have hzero : a = 0 ∨ b = 0 ∨ c = 0 ∨ d = 0 := by
      by_contra hne
      push Not at hne
      exact hpos ⟨lt_of_le_of_ne ha hne.1.symm, lt_of_le_of_ne hb hne.2.1.symm,
        lt_of_le_of_ne hc hne.2.2.1.symm, lt_of_le_of_ne hd hne.2.2.2.symm⟩
    rcases hzero with rfl | rfl | rfl | rfl
    · have hsos := sos_three_vars_ineq (u := b) (v := c) (w := d)
      norm_num at *
      linarith
    · have hsos := sos_three_vars_ineq (u := c) (v := d) (w := a)
      norm_num at *
      linarith
    · have hsos := sos_three_vars_ineq (u := d) (v := a) (w := b)
      norm_num at *
      linarith
    · have hsos := sos_three_vars_ineq (u := a) (v := b) (w := c)
      norm_num at *
      linarith

/-- Joint intended-domain non-vacuity witness for `popoviciu_cyclic_weighted` on
`n = 4`, `r = 1` with non-uniform positive weights `w = ![1, 2, 3, 2]`, non-degenerate interval
`I = Set.Icc (-1 : ℝ) 5`, non-affine convex function `f = fun t ↦ t ^ 2`, and points
`x = ![0, 1, 3, 4]`, satisfying all hypotheses simultaneously and exhibiting strict inequality. -/
private lemma popoviciu_cyclic_weighted_joint_witness :
    let I : Set ℝ := Set.Icc (-1 : ℝ) 5
    let f : ℝ → ℝ := fun t ↦ t ^ 2
    let x : Fin 4 → ℝ := ![0, 1, 3, 4]
    let w : Fin 4 → ℝ := ![1, 2, 3, 2]
    ConvexOn ℝ I f ∧ (∀ i, x i ∈ I) ∧ (∀ i, 0 ≤ w i) ∧ (∑ v, w v ≠ 0) ∧
      (∀ s : Fin 4, (∑ v, w v) + (w s - w (cyclicShift s 1)) ≠ 0) ∧
      (∑ s : Fin 4, ((∑ v, w v) + (w s - w (cyclicShift s 1))) *
          f (((∑ v, w v * x v) + (w s * x s - w (cyclicShift s 1) * x (cyclicShift s 1))) /
            ((∑ v, w v) + (w s - w (cyclicShift s 1)))) <
        2 * ∑ i, w i * f (x i) +
          ((4 : ℝ) - 2) * (∑ v, w v) * f ((∑ v, w v * x v) / ∑ v, w v)) ∧
      (∑ s : Fin 4, ((∑ v, w v) + (w s - w (cyclicShift s 1))) *
          f (((∑ v, w v * x v) + (w s * x s - w (cyclicShift s 1) * x (cyclicShift s 1))) /
            ((∑ v, w v) + (w s - w (cyclicShift s 1)))) ≤
        2 * ∑ i, w i * f (x i) +
          ((4 : ℝ) - 2) * (∑ v, w v) * f ((∑ v, w v * x v) / ∑ v, w v)) := by
  intro I f x w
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
  have hw_sum : ∑ v, w v ≠ 0 := by norm_num [Fin.sum_univ_four, w]
  have hshift0 : cyclicShift (0 : Fin 4) 1 = 1 := by decide
  have hshift1 : cyclicShift (1 : Fin 4) 1 = 2 := by decide
  have hshift2 : cyclicShift (2 : Fin 4) 1 = 3 := by decide
  have hshift3 : cyclicShift (3 : Fin 4) 1 = 0 := by decide
  have hw_shift : ∀ s : Fin 4, (∑ v, w v) + (w s - w (cyclicShift s 1)) ≠ 0 := fun s ↦ by
    fin_cases s <;> norm_num [hshift0, hshift1, hshift2, hshift3, Fin.sum_univ_four, w]
  have hle := popoviciu_cyclic_weighted 1 hf hx hw hw_sum hw_shift
  have hlt :
      ∑ s : Fin 4, ((∑ v, w v) + (w s - w (cyclicShift s 1))) *
          f (((∑ v, w v * x v) + (w s * x s - w (cyclicShift s 1) * x (cyclicShift s 1))) /
            ((∑ v, w v) + (w s - w (cyclicShift s 1)))) <
        2 * ∑ i, w i * f (x i) +
          ((4 : ℝ) - 2) * (∑ v, w v) * f ((∑ v, w v * x v) / ∑ v, w v) := by
    norm_num [Fin.sum_univ_four, hshift0, hshift1, hshift2, hshift3, f, w, x]
  exact ⟨hf, hx, hw, hw_sum, hw_shift, hlt, hle⟩

end Papers.arxiv_0803_2958

end
