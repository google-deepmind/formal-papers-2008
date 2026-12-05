module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D. Bambusi, A. Carati, T. Penati, "Boundary
   effects on the dynamics of chains of coupled oscillators", arXiv:0802.2211,
   https://arxiv.org/abs/0802.2211, DOI: https://doi.org/10.1088/0951-7715/22/4/013. Original
   paper copyright (c) 2008 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_0802_2211.SobolevSpace

import TauCeti.Analysis.PSeries

/-!
# Asymmetric Sobolev Algebra and Discrete-Continuous Interpolation Operators

This module formalizes the asymmetric Sobolev product estimate on `AnalyticCircleSobolev` and the
discrete-to-continuous interpolation operator `I` and continuous-to-discrete restriction operator
`R` used to transfer Sobolev regularity bounds between `H^{s,σ}(𝕋)` and `ℓ²_{s,σ}`, under standard
Lean axioms.

## Main declarations

* `Papers.«arxiv-0802.2211».mulAnalytic`, `norm_mulAnalytic_le`, `evalAnalytic_mulAnalytic`:
  continuous bilinear multiplication `H^{r,σ} × H^{s,σ} → H^{r,σ}` for `s > 1/2`, `0 ≤ r ≤ s`,
  `σ ≥ 0`, with constant independent of `σ`, and pointwise compatibility with `evalAnalytic`.
* `Papers.«arxiv-0802.2211».interpSeq`, `norm_interpSeq_le`, `norm_interpSeq_eq`,
  `evalAnalytic_interpSeq`, `isOddAnalytic_interpSeq`: discrete-to-continuous trigonometric
  interpolation operator `I : ℓ²_{s,σ} → H^{s,σ}(𝕋)`.
* `Papers.«arxiv-0802.2211».restrictFn`, `norm_restrictFn_le`,
  `norm_le_of_interp_restrict`: continuous-to-discrete grid sampling operator
  `R : H^{s,σ}(𝕋) → ℓ²_{s,σ}` for `s > 1/2` with `N`-independent bound, and transfer of
  polynomial bounds from `T^c` to `T = R ∘ T^c ∘ I`.

## Source correspondence

* Interpolation operator `I` `(3.47)`, restriction operator `R` `(3.48)`, Remark 3.4 `(3.49)`,
  Lemma 3.5 `(3.50)`, and Corollary 3.3 `(3.53)` from Section 3.3.
* Asymmetric Sobolev algebra Lemma A.1 `(A.1)` from Appendix A.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped Real DiscreteConvolution

namespace Papers.arxiv_0802_2211

open TauCeti (CircleSobolev)
open DiscreteConvolution (AddConvolutionExists addConvolution)

/-! ### Asymmetric Sobolev product estimate (Lemma A.2) -/

/-- Constant `C(r, s) = √(6 · 4^r ∑' l, [l]^(-2 s))` in the asymmetric Sobolev product bound. -/
def mulAnalyticConst (r s : ℝ) : ℝ :=
  Real.sqrt (6 * (4 : ℝ) ^ r * ∑' l : ℤ, modeBracket l ^ (-(2 * s)))

theorem mulAnalyticConst_def (r s : ℝ) :
    mulAnalyticConst r s =
      Real.sqrt (6 * (4 : ℝ) ^ r * ∑' l : ℤ, modeBracket l ^ (-(2 * s))) := by
  rfl

private theorem summable_modeBracket_rpow {s : ℝ} (hs : 1 / 2 < s) :
    Summable fun l : ℤ ↦ modeBracket l ^ (-(2 * s)) := by
  have hs0 : 0 ≤ 2 * s := by linarith
  refine Summable.of_nonneg_of_le (fun l ↦ Real.rpow_nonneg (modeBracket_pos l).le _) (fun l ↦ ?_)
    ((CircleSobolev.summable_weight (r := -(2 * s)) (by linarith)).mul_left ((2 : ℝ) ^ (2 * s)))
  have h := AnalyticCircleSobolev.analyticWeight_zero_le_circleWeight (-(2 * s)) l
  rw [analyticWeight_def, zero_mul, Real.exp_zero, mul_one, neg_neg, max_eq_left hs0] at h
  exact h

theorem mulAnalyticConst_pos (r : ℝ) {s : ℝ} (hs : 1 / 2 < s) :
    0 < mulAnalyticConst r s := by
  refine Real.sqrt_pos.2 (mul_pos (by positivity) ?_)
  exact (summable_modeBracket_rpow hs).tsum_pos
    (fun l ↦ Real.rpow_nonneg (modeBracket_pos l).le _) 0 (by simp)

private theorem tsum_mul_le_sqrt_mul_sqrt {a b : ℤ → ℝ}
    (ha : ∀ m, 0 ≤ a m) (hb : ∀ m, 0 ≤ b m)
    (ha2 : Summable fun m ↦ a m ^ 2) (hb2 : Summable fun m ↦ b m ^ 2) :
    Summable (fun m ↦ a m * b m) ∧
      (∑' m, a m * b m) ≤ Real.sqrt (∑' m, a m ^ 2) * Real.sqrt (∑' m, b m ^ 2) := by
  have hab : Summable fun m ↦ a m * b m := by
    refine Summable.of_nonneg_of_le (fun m ↦ mul_nonneg (ha m) (hb m)) (fun m ↦ ?_)
      ((ha2.add hb2).div_const 2)
    have hsq : 0 ≤ (a m - b m) ^ 2 := sq_nonneg _
    nlinarith
  refine ⟨hab, ?_⟩
  set A : ℝ := Real.sqrt (∑' m, a m ^ 2)
  set B : ℝ := Real.sqrt (∑' m, b m ^ 2)
  have hA0 : 0 ≤ A := Real.sqrt_nonneg _
  have hB0 : 0 ≤ B := Real.sqrt_nonneg _
  have hA2 : A ^ 2 = ∑' m, a m ^ 2 := Real.sq_sqrt (tsum_nonneg fun m ↦ sq_nonneg _)
  have hB2 : B ^ 2 = ∑' m, b m ^ 2 := Real.sq_sqrt (tsum_nonneg fun m ↦ sq_nonneg _)
  by_cases hAB : A * B = 0
  · rw [hAB]
    rcases mul_eq_zero.mp hAB with hA | hB
    · have ha0 : ∀ m, a m = 0 := fun m ↦ by
        by_contra hne
        have hpos : 0 < ∑' i, a i ^ 2 :=
          ha2.tsum_pos (fun _ ↦ sq_nonneg _) m (sq_pos_of_ne_zero hne)
        have h0 : ∑' i, a i ^ 2 = 0 := by rw [← hA2, hA]; ring
        linarith
      simp [ha0]
    · have hb0 : ∀ m, b m = 0 := fun m ↦ by
        by_contra hne
        have hpos : 0 < ∑' i, b i ^ 2 :=
          hb2.tsum_pos (fun _ ↦ sq_nonneg _) m (sq_pos_of_ne_zero hne)
        have h0 : ∑' i, b i ^ 2 = 0 := by rw [← hB2, hB]; ring
        linarith
      simp [hb0]
  · have hAB_pos : 0 < A * B := lt_of_le_of_ne (mul_nonneg hA0 hB0) (Ne.symm hAB)
    have hlin : (∑' m, (B * a m - A * b m) ^ 2) =
        B ^ 2 * (∑' m, a m ^ 2) + A ^ 2 * (∑' m, b m ^ 2) - (2 * A * B) * (∑' m, a m * b m) := by
      have heq : (fun m ↦ (B * a m - A * b m) ^ 2) =
          fun m ↦ (B ^ 2 * a m ^ 2 + A ^ 2 * b m ^ 2) - (2 * A * B) * (a m * b m) := by
        ext m; ring
      rw [heq, (((ha2.mul_left (B ^ 2)).add (hb2.mul_left (A ^ 2))).tsum_sub
        (hab.mul_left (2 * A * B))), ((ha2.mul_left (B ^ 2)).tsum_add (hb2.mul_left (A ^ 2))),
        tsum_mul_left, tsum_mul_left, tsum_mul_left]
    have hnonneg : 0 ≤ ∑' m, (B * a m - A * b m) ^ 2 := tsum_nonneg fun _ ↦ sq_nonneg _
    rw [hlin, ← hA2, ← hB2] at hnonneg
    nlinarith

private theorem mulKernel_bound {r s : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) (j k : ℤ) :
    (modeBracket j ^ r / (modeBracket (j - k) ^ r * modeBracket k ^ s)) ^ 2 ≤
      2 * (4 : ℝ) ^ r * (2 * modeBracket k ^ (-(2 * s)) + modeBracket (j - k) ^ (-(2 * s))) := by
  have hj : 0 < modeBracket j := modeBracket_pos j
  have hjk : 0 < modeBracket (j - k) := modeBracket_pos (j - k)
  have hk : 0 < modeBracket k := modeBracket_pos k
  have hm1 : modeBracket j ^ r ≤ (2 : ℝ) ^ r * (modeBracket (j - k) ^ r + modeBracket k ^ r) := by
    calc modeBracket j ^ r ≤ (2 * max (modeBracket (j - k)) (modeBracket k)) ^ r :=
          Real.rpow_le_rpow hj.le ((modeBracket_add_le j k).trans (by
            linarith [le_max_left (modeBracket (j - k)) (modeBracket k),
              le_max_right (modeBracket (j - k)) (modeBracket k)])) hr
      _ = 2 ^ r * max (modeBracket (j - k)) (modeBracket k) ^ r :=
          Real.mul_rpow zero_le_two (le_trans hjk.le (le_max_left _ _))
      _ ≤ 2 ^ r * (modeBracket (j - k) ^ r + modeBracket k ^ r) := by
          gcongr
          rcases le_total (modeBracket (j - k)) (modeBracket k) with h | h
          · rw [max_eq_right h]; exact le_add_of_nonneg_left (by positivity)
          · rw [max_eq_left h]; exact le_add_of_nonneg_right (by positivity)
  have hm2 : modeBracket j ^ r / (modeBracket (j - k) ^ r * modeBracket k ^ s) ≤
      (2 : ℝ) ^ r *
        (modeBracket k ^ (-s) + modeBracket (j - k) ^ (-r) * modeBracket k ^ (r - s)) := by
    rw [div_le_iff₀ (by positivity)]
    refine hm1.trans_eq ?_
    rw [Real.rpow_neg hk.le, Real.rpow_neg hjk.le, Real.rpow_sub hk]
    field_simp
  have hm3 : (modeBracket j ^ r / (modeBracket (j - k) ^ r * modeBracket k ^ s)) ^ 2 ≤
      2 * (4 : ℝ) ^ r * (modeBracket k ^ (-(2 * s)) +
        modeBracket (j - k) ^ (-(2 * r)) * modeBracket k ^ (2 * r - 2 * s)) := by
    have h4 : ((2 : ℝ) ^ r) ^ 2 = (4 : ℝ) ^ r := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, mul_comm, Real.rpow_mul zero_le_two]
      norm_num
    calc _ ≤ ((2 : ℝ) ^ r * (modeBracket k ^ (-s) +
            modeBracket (j - k) ^ (-r) * modeBracket k ^ (r - s))) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hm2 2
      _ ≤ (4 : ℝ) ^ r * (2 * ((modeBracket k ^ (-s)) ^ 2 +
            (modeBracket (j - k) ^ (-r) * modeBracket k ^ (r - s)) ^ 2)) := by
          rw [mul_pow, h4]
          gcongr
          nlinarith [sq_nonneg (modeBracket k ^ (-s) -
            modeBracket (j - k) ^ (-r) * modeBracket k ^ (r - s))]
      _ = 2 * (4 : ℝ) ^ r * (modeBracket k ^ (-(2 * s)) +
            modeBracket (j - k) ^ (-(2 * r)) * modeBracket k ^ (2 * r - 2 * s)) := by
          rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul hk.le, ← Real.rpow_natCast,
            ← Real.rpow_mul hjk.le, ← Real.rpow_natCast, ← Real.rpow_mul hk.le]
          ring_nf
  have hm4 : modeBracket (j - k) ^ (-(2 * r)) * modeBracket k ^ (2 * r - 2 * s) ≤
      modeBracket (j - k) ^ (-(2 * s)) + modeBracket k ^ (-(2 * s)) := by
    set m := min (modeBracket (j - k)) (modeBracket k)
    have hm_pos : 0 < m := lt_min hjk hk
    have hmpow : m ^ (2 * s) ≤ modeBracket (j - k) ^ (2 * r) * modeBracket k ^ (2 * s - 2 * r) := by
      calc m ^ (2 * s) = m ^ (2 * r) * m ^ (2 * s - 2 * r) := by
            rw [← Real.rpow_add hm_pos, add_sub_cancel]
        _ ≤ modeBracket (j - k) ^ (2 * r) * modeBracket k ^ (2 * s - 2 * r) :=
            mul_le_mul (Real.rpow_le_rpow hm_pos.le (min_le_left _ _) (by linarith))
              (Real.rpow_le_rpow hm_pos.le (min_le_right _ _) (by linarith))
              (by positivity) (by positivity)
    have hinv : modeBracket (j - k) ^ (-(2 * r)) * modeBracket k ^ (2 * r - 2 * s) ≤
        m ^ (-(2 * s)) := by
      rw [Real.rpow_neg hjk.le, Real.rpow_neg hm_pos.le,
        show 2 * r - 2 * s = -(2 * s - 2 * r) by ring, Real.rpow_neg hk.le, ← mul_inv]
      exact inv_anti₀ (by positivity) hmpow
    refine hinv.trans ?_
    rcases le_total (modeBracket (j - k)) (modeBracket k) with h | h
    · have hm_eq : m = modeBracket (j - k) := min_eq_left h
      rw [hm_eq]; exact le_add_of_nonneg_right (by positivity)
    · have hm_eq : m = modeBracket k := min_eq_right h
      rw [hm_eq]; exact le_add_of_nonneg_left (by positivity)
  refine hm3.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  linarith

private theorem mulAnalytic_pt_bound {r s σ : ℝ} (hs : 1 / 2 < s) (hr : 0 ≤ r) (hrs : r ≤ s)
    (hσ : 0 ≤ σ) (u : AnalyticCircleSobolev r σ) (v : AnalyticCircleSobolev s σ)
    (hsum_j : ∀ j : ℤ, Summable fun k : ℤ ↦ ‖u.coeff (j - k)‖ * ‖v.coeff k‖) (j : ℤ) :
    (analyticWeight r σ j *
      ‖(u.coeff ⋆₊[(ContinuousLinearMap.mul ℂ ℂ).toLinearMap₁₂] v.coeff) j‖) ^ 2 ≤
      (6 * (4 : ℝ) ^ r * ∑' l : ℤ, modeBracket l ^ (-(2 * s))) * ∑' k : ℤ,
        (analyticWeight s σ k * ‖v.coeff k‖) ^ 2 *
          (analyticWeight r σ (j - k) * ‖u.coeff (j - k)‖) ^ 2 := by
  let L := (ContinuousLinearMap.mul ℂ ℂ).toLinearMap₁₂
  set K : ℝ := 6 * (4 : ℝ) ^ r * ∑' l : ℤ, modeBracket l ^ (-(2 * s))
  let a : ℤ → ℝ := fun k ↦ modeBracket j ^ r / (modeBracket (j - k) ^ r * modeBracket k ^ s)
  let b : ℤ → ℝ := fun k ↦
    (analyticWeight r σ (j - k) * ‖u.coeff (j - k)‖) * (analyticWeight s σ k * ‖v.coeff k‖)
  have ha_nn : ∀ k, 0 ≤ a k := fun k ↦ div_nonneg (Real.rpow_nonneg (modeBracket_pos _).le _)
    (mul_nonneg (Real.rpow_nonneg (modeBracket_pos _).le _)
      (Real.rpow_nonneg (modeBracket_pos _).le _))
  have hb_nn : ∀ k, 0 ≤ b k := fun k ↦ mul_nonneg
    (mul_nonneg (analyticWeight_nonneg _ _ _) (norm_nonneg _))
    (mul_nonneg (analyticWeight_nonneg _ _ _) (norm_nonneg _))
  have hs0 := summable_modeBracket_rpow hs
  have hsumR : Summable fun k : ℤ ↦ modeBracket (j - k) ^ (-(2 * s)) :=
    hs0.comp_injective (Equiv.subLeft j).injective
  have hsum_rhs : Summable fun k : ℤ ↦
      2 * (4 : ℝ) ^ r * (2 * modeBracket k ^ (-(2 * s)) + modeBracket (j - k) ^ (-(2 * s))) :=
    ((hs0.mul_left 2).add hsumR).mul_left (2 * (4 : ℝ) ^ r)
  have ha2 : Summable fun k : ℤ ↦ a k ^ 2 :=
    hsum_rhs.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (mulKernel_bound hr hrs j)
  have hK_le : ∑' k : ℤ, a k ^ 2 ≤ K := by
    have hshift : (∑' k : ℤ, modeBracket (j - k) ^ (-(2 * s))) =
        ∑' l : ℤ, modeBracket l ^ (-(2 * s)) :=
      (Equiv.subLeft j).tsum_eq fun l : ℤ ↦ modeBracket l ^ (-(2 * s))
    calc ∑' k : ℤ, a k ^ 2
        ≤ ∑' k : ℤ, 2 * (4 : ℝ) ^ r *
            (2 * modeBracket k ^ (-(2 * s)) + modeBracket (j - k) ^ (-(2 * s))) :=
          ha2.tsum_le_tsum (mulKernel_bound hr hrs j) hsum_rhs
      _ = K := by
          rw [tsum_mul_left, (hs0.mul_left 2).tsum_add hsumR, tsum_mul_left, hshift]
          simp only [K]; ring
  have hu_has := AnalyticCircleSobolev.hasSum_sq_weight_mul_norm_coeff u
  have hv_has := AnalyticCircleSobolev.hasSum_sq_weight_mul_norm_coeff v
  have hb2 : Summable fun k : ℤ ↦ b k ^ 2 :=
    (hv_has.summable.mul_left (‖u‖ ^ 2)).of_nonneg_of_le (fun _ ↦ sq_nonneg _) fun k ↦ by
      have hu_pt : (analyticWeight r σ (j - k) * ‖u.coeff (j - k)‖) ^ 2 ≤ ‖u‖ ^ 2 := by
        rw [← hu_has.tsum_eq]
        exact hu_has.summable.le_tsum (j - k) fun _ _ ↦ sq_nonneg _
      rw [show b k ^ 2 = (analyticWeight r σ (j - k) * ‖u.coeff (j - k)‖) ^ 2 *
        (analyticWeight s σ k * ‖v.coeff k‖) ^ 2 from mul_pow _ _ 2]
      exact mul_le_mul_of_nonneg_right hu_pt (sq_nonneg _)
  have hcs := tsum_mul_le_sqrt_mul_sqrt ha_nn hb_nn ha2 hb2
  have hexp (k : ℤ) : Real.exp (σ * |(j : ℝ)|) ≤
      Real.exp (σ * |((j - k : ℤ) : ℝ)|) * Real.exp (σ * |(k : ℝ)|) := by
    rw [← Real.exp_add, ← mul_add, Real.exp_le_exp]
    refine mul_le_mul_of_nonneg_left ?_ hσ
    rw [Int.cast_sub]
    simpa only [sub_add_cancel] using abs_add_le ((j : ℝ) - k) k
  have hconv_j : analyticWeight r σ j * ‖(u.coeff ⋆₊[L] v.coeff) j‖ ≤ ∑' k : ℤ, a k * b k := by
    have hsum_conv : Summable fun k : ℤ ↦ ‖L (u.coeff (j - k)) (v.coeff k)‖ :=
      (hsum_j j).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ by simp [L]
    calc analyticWeight r σ j * ‖(u.coeff ⋆₊[L] v.coeff) j‖
        ≤ analyticWeight r σ j * ∑' k : ℤ, ‖u.coeff (j - k)‖ * ‖v.coeff k‖ := by
          refine mul_le_mul_of_nonneg_left ?_ (analyticWeight_nonneg _ _ _)
          rw [DiscreteConvolution.addConvolution_eq_tsum_sub]
          exact (norm_tsum_le_tsum_norm hsum_conv).trans
            (hsum_conv.tsum_le_tsum (fun k ↦ by simp [L]) (hsum_j j))
      _ = ∑' k : ℤ, analyticWeight r σ j * (‖u.coeff (j - k)‖ * ‖v.coeff k‖) := tsum_mul_left.symm
      _ ≤ ∑' k : ℤ, a k * b k := by
          refine ((hsum_j j).mul_left _).tsum_le_tsum (fun k ↦ ?_) hcs.1
          have hpos1 : 0 < modeBracket (j - k) ^ r := Real.rpow_pos_of_pos (modeBracket_pos _) r
          have hpos2 : 0 < modeBracket k ^ s := Real.rpow_pos_of_pos (modeBracket_pos _) s
          calc analyticWeight r σ j * (‖u.coeff (j - k)‖ * ‖v.coeff k‖)
              = modeBracket j ^ r * Real.exp (σ * |(j : ℝ)|) *
                  (‖u.coeff (j - k)‖ * ‖v.coeff k‖) := by rw [analyticWeight_def]
            _ ≤ modeBracket j ^ r *
                  (Real.exp (σ * |((j - k : ℤ) : ℝ)|) * Real.exp (σ * |(k : ℝ)|)) *
                  (‖u.coeff (j - k)‖ * ‖v.coeff k‖) :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left (hexp k) (Real.rpow_nonneg (modeBracket_pos _).le _))
                  (mul_nonneg (norm_nonneg _) (norm_nonneg _))
            _ = a k * b k := by dsimp [a, b]; simp only [analyticWeight_def]; field_simp
  calc (analyticWeight r σ j * ‖(u.coeff ⋆₊[L] v.coeff) j‖) ^ 2
      ≤ (Real.sqrt (∑' k : ℤ, a k ^ 2) * Real.sqrt (∑' k : ℤ, b k ^ 2)) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg (analyticWeight_nonneg _ _ _) (norm_nonneg _))
          (hconv_j.trans hcs.2) 2
    _ = (∑' k : ℤ, a k ^ 2) * (∑' k : ℤ, b k ^ 2) := by
        rw [mul_pow, Real.sq_sqrt (tsum_nonneg fun _ ↦ sq_nonneg _),
          Real.sq_sqrt (tsum_nonneg fun _ ↦ sq_nonneg _)]
    _ ≤ K * ∑' k : ℤ, b k ^ 2 :=
        mul_le_mul_of_nonneg_right hK_le (tsum_nonneg fun _ ↦ sq_nonneg _)
    _ = K * ∑' k : ℤ, (analyticWeight s σ k * ‖v.coeff k‖) ^ 2 *
          (analyticWeight r σ (j - k) * ‖u.coeff (j - k)‖) ^ 2 := by
        congr 1; refine tsum_congr fun k ↦ ?_; dsimp [b]; ring

private theorem mulAnalytic_exists {r s σ : ℝ} (hs : 1 / 2 < s) (hr : 0 ≤ r) (hσ : 0 ≤ σ)
    (u : AnalyticCircleSobolev r σ) (v : AnalyticCircleSobolev s σ) :
    (∀ j : ℤ, Summable fun k : ℤ ↦ ‖u.coeff (j - k)‖ * ‖v.coeff k‖) ∧
      AddConvolutionExists (ContinuousLinearMap.mul ℂ ℂ).toLinearMap₁₂ u.coeff v.coeff := by
  have := fact_two_pi_pos
  have hv1 : Summable fun k : ℤ ↦ ‖v.coeff k‖ := by
    simpa only [AnalyticCircleSobolev.coeff_toCircleSobolev] using
      CircleSobolev.summable_norm_coeff hs (AnalyticCircleSobolev.toCircleSobolev hσ v)
  have hsum_j_all (j : ℤ) : Summable fun k : ℤ ↦ ‖u.coeff (j - k)‖ * ‖v.coeff k‖ :=
    (hv1.mul_left ‖u‖).of_nonneg_of_le (fun _ ↦ by positivity) fun k ↦
      mul_le_mul_of_nonneg_right ((u.norm_coeff_le (j - k)).trans
        (mul_le_of_le_one_left (norm_nonneg _) (by
          simpa only [analyticWeight_zero] using
            analyticWeight_le_analyticWeight (neg_nonpos.2 hr) (neg_nonpos.2 hσ) (j - k))))
        (norm_nonneg _)
  refine ⟨hsum_j_all, fun j ↦ ?_⟩
  have hsub : Summable fun k : ℤ ↦ u.coeff (j - k) * v.coeff k :=
    (hsum_j_all j).of_norm_bounded fun k ↦ (norm_mul _ _).le
  have hsub' : Summable ((fun ab : DiscreteConvolution.addFiber j ↦
      (ContinuousLinearMap.mul ℂ ℂ).toLinearMap₁₂ (u.coeff ab.1.1) (v.coeff ab.1.2)) ∘
        DiscreteConvolution.addFiberEquivSub j) :=
    hsub.congr fun k ↦ by
      simp only [Function.comp_apply, DiscreteConvolution.coe_addFiberEquivSub_apply]
      exact (ContinuousLinearMap.mul_apply' (𝕜 := ℂ) (R := ℂ) (u.coeff (j - k)) (v.coeff k)).symm
  exact (DiscreteConvolution.addFiberEquivSub j).summable_iff.1 hsub'

private theorem mulAnalytic_bound {r s σ : ℝ} (hs : 1 / 2 < s) (hr : 0 ≤ r) (hrs : r ≤ s)
    (hσ : 0 ≤ σ) (u : AnalyticCircleSobolev r σ) (v : AnalyticCircleSobolev s σ) :
    AddConvolutionExists (ContinuousLinearMap.mul ℂ ℂ).toLinearMap₁₂ u.coeff v.coeff ∧
      Summable (fun j : ℤ ↦ (analyticWeight r σ j *
        ‖(u.coeff ⋆₊[(ContinuousLinearMap.mul ℂ ℂ).toLinearMap₁₂] v.coeff) j‖) ^ 2) ∧
      ∑' j : ℤ, (analyticWeight r σ j *
        ‖(u.coeff ⋆₊[(ContinuousLinearMap.mul ℂ ℂ).toLinearMap₁₂] v.coeff) j‖) ^ 2 ≤
        (mulAnalyticConst r s * ‖u‖ * ‖v‖) ^ 2 := by
  obtain ⟨hsum_j_all, hconv⟩ := mulAnalytic_exists hs hr hσ u v
  set K : ℝ := 6 * (4 : ℝ) ^ r * ∑' l : ℤ, modeBracket l ^ (-(2 * s))
  have hK0 : 0 ≤ K := mul_nonneg (by positivity)
    (tsum_nonneg fun l ↦ Real.rpow_nonneg (modeBracket_pos l).le _)
  have hu_has := AnalyticCircleSobolev.hasSum_sq_weight_mul_norm_coeff u
  have hv_has := AnalyticCircleSobolev.hasSum_sq_weight_mul_norm_coeff v
  have hpt := mulAnalytic_pt_bound hs hr hrs hσ u v hsum_j_all
  have hv_norm : Summable fun k : ℤ ↦ ‖(analyticWeight s σ k * ‖v.coeff k‖) ^ 2‖ :=
    hv_has.summable.congr fun k ↦ (Real.norm_of_nonneg (sq_nonneg _)).symm
  have hu_norm : Summable fun l : ℤ ↦ ‖(analyticWeight r σ l * ‖u.coeff l‖) ^ 2‖ :=
    hu_has.summable.congr fun l ↦ (Real.norm_of_nonneg (sq_nonneg _)).symm
  have hbase := (DiscreteConvolution.hasSum_tsum_mul_sub hv_norm hu_norm).mul_left K
  have hrhs : K * ((∑' y : ℤ, (analyticWeight s σ y * ‖v.coeff y‖) ^ 2) *
        ∑' z : ℤ, (analyticWeight r σ z * ‖u.coeff z‖) ^ 2) =
      (mulAnalyticConst r s * ‖u‖ * ‖v‖) ^ 2 := by
    rw [hv_has.tsum_eq, hu_has.tsum_eq, mul_pow, mul_pow, mulAnalyticConst_def, Real.sq_sqrt hK0]
    ring
  rw [hrhs] at hbase
  have hsum_final : Summable fun j : ℤ ↦ (analyticWeight r σ j *
      ‖(u.coeff ⋆₊[(ContinuousLinearMap.mul ℂ ℂ).toLinearMap₁₂] v.coeff) j‖) ^ 2 :=
    hbase.summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hpt
  exact ⟨hconv, hsum_final,
    (hsum_final.tsum_le_tsum hpt hbase.summable).trans_eq hbase.tsum_eq⟩

private def mulAnalyticAux {r s σ : ℝ} (hs : 1 / 2 < s) (hr : 0 ≤ r) (hrs : r ≤ s)
    (hσ : 0 ≤ σ) (u : AnalyticCircleSobolev r σ) (v : AnalyticCircleSobolev s σ) :
    AnalyticCircleSobolev r σ where
  coeff := u.coeff ⋆₊[(ContinuousLinearMap.mul ℂ ℂ).toLinearMap₁₂] v.coeff
  memℓp := (AnalyticCircleSobolev.memℓp_iff _).2 (mulAnalytic_bound hs hr hrs hσ u v).2.1

/-- Continuous bilinear multiplication `H^{r,σ} × H^{s,σ} → H^{r,σ}` for `s > 1/2`, `0 ≤ r ≤ s`,
and `σ ≥ 0`, with operator norm bounded independently of `σ`. -/
def mulAnalytic {r s σ : ℝ} (hs : 1 / 2 < s) (hr : 0 ≤ r) (hrs : r ≤ s) (hσ : 0 ≤ σ) :
    AnalyticCircleSobolev r σ →L[ℂ] AnalyticCircleSobolev s σ →L[ℂ] AnalyticCircleSobolev r σ :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℂ (mulAnalyticAux hs hr hrs hσ)
      (fun u u' v ↦ AnalyticCircleSobolev.ext <|
        ((mulAnalytic_bound hs hr hrs hσ u v).1.add_distrib _
          (mulAnalytic_bound hs hr hrs hσ u' v).1))
      (fun _ u v ↦ AnalyticCircleSobolev.ext <| funext fun n ↦
        ((mulAnalytic_bound hs hr hrs hσ u v).1 n).vadd_convolution _)
      (fun u v v' ↦ AnalyticCircleSobolev.ext <|
        ((mulAnalytic_bound hs hr hrs hσ u v).1.distrib_add _
          (mulAnalytic_bound hs hr hrs hσ u v').1))
      (fun _ u v ↦ AnalyticCircleSobolev.ext <| funext fun n ↦
        ((mulAnalytic_bound hs hr hrs hσ u v).1 n).convolution_vadd _))
    (mulAnalyticConst r s) fun u v ↦
      (pow_le_pow_iff_left₀ (norm_nonneg _)
        (mul_nonneg (mul_nonneg (mulAnalyticConst_pos r hs).le (norm_nonneg _)) (norm_nonneg _))
        two_ne_zero).1 <| by
        rw [← (AnalyticCircleSobolev.hasSum_sq_weight_mul_norm_coeff _).tsum_eq]
        exact (mulAnalytic_bound hs hr hrs hσ u v).2.2

@[simp]
theorem coeff_mulAnalytic {r s σ : ℝ} (hs : 1 / 2 < s) (hr : 0 ≤ r) (hrs : r ≤ s)
    (hσ : 0 ≤ σ) (u : AnalyticCircleSobolev r σ) (v : AnalyticCircleSobolev s σ) :
    (mulAnalytic hs hr hrs hσ u v).coeff =
      u.coeff ⋆₊[(ContinuousLinearMap.mul ℂ ℂ).toLinearMap₁₂] v.coeff := by
  rfl

/-- Asymmetric Sobolev product inequality with constant independent of `σ ≥ 0`. -/
theorem norm_mulAnalytic_le {r s σ : ℝ} (hs : 1 / 2 < s) (hr : 0 ≤ r) (hrs : r ≤ s)
    (hσ : 0 ≤ σ) (u : AnalyticCircleSobolev r σ) (v : AnalyticCircleSobolev s σ) :
    ‖mulAnalytic hs hr hrs hσ u v‖ ≤ mulAnalyticConst r s * ‖u‖ * ‖v‖ :=
  ((mulAnalytic hs hr hrs hσ).le_opNorm₂ u v).trans <| mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right
      (LinearMap.mkContinuous₂_norm_le _ (mulAnalyticConst_pos r hs).le _) (norm_nonneg u))
    (norm_nonneg v)

theorem evalAnalytic_mulAnalytic {r s σ : ℝ} (hr : 1 / 2 < r) (hrs : r ≤ s) (hσ : 0 ≤ σ)
    (u : AnalyticCircleSobolev r σ) (v : AnalyticCircleSobolev s σ) (x : ℝ) :
    evalAnalytic hr hσ (mulAnalytic (hr.trans_le hrs) (by linarith) hrs hσ u v) x =
      evalAnalytic hr hσ u x * evalAnalytic (hr.trans_le hrs) hσ v x := by
  have := fact_two_pi_pos
  have hconv := CircleSobolev.toContinuousMap_convolution_apply (2 * Real.pi) hr
    (ContinuousLinearMap.mul ℂ ℂ) (AnalyticCircleSobolev.toCircleSobolev hσ u)
    (AnalyticCircleSobolev.toCircleSobolev hσ (AnalyticCircleSobolev.inclusion hrs le_rfl v))
    (x : AddCircle (2 * Real.pi))
  have heq1 : AnalyticCircleSobolev.toCircleSobolev hσ
      (mulAnalytic (hr.trans_le hrs) (by linarith) hrs hσ u v) =
      CircleSobolev.convolution hr (ContinuousLinearMap.mul ℂ ℂ)
        (AnalyticCircleSobolev.toCircleSobolev hσ u)
        (AnalyticCircleSobolev.toCircleSobolev hσ
          (AnalyticCircleSobolev.inclusion hrs le_rfl v)) := CircleSobolev.ext (by simp)
  rw [← evalAnalytic_inclusion hr hrs hσ le_rfl v x, evalAnalytic_def, evalAnalytic_def,
    evalAnalytic_def, heq1]
  simpa only [ContinuousLinearMap.mul_apply'] using hconv

/-! ### Discrete-continuous interpolation `I` and restriction `R` (`(3.52)`–`(3.58)`) -/

private def interpCoeff (N : ℕ) {s σ : ℝ} (q : WeightedSeq N s σ) (k : ℤ) : ℂ :=
  if hk : -(N : ℤ) ≤ k ∧ k ≤ N then
    Real.sqrt (latticeSpacing N) * (q.coeff ⟨k, by omega⟩ : ℂ)
  else if k = -(N : ℤ) - 1 then
    Real.sqrt (latticeSpacing N / 2) * (q.coeff ⟨-(N : ℤ) - 1, by omega⟩ : ℂ)
  else 0

private theorem interpCoeff_of_mem (N : ℕ) {s σ : ℝ} (q : WeightedSeq N s σ)
    (k : LatticeIdx N) (hk : -(N : ℤ) ≤ k.1) :
    interpCoeff N q k.1 = Real.sqrt (latticeSpacing N) * (q.coeff k : ℂ) := by
  have hk2 := k.2
  dsimp [interpCoeff]
  split_ifs with h1
  · congr 2
  · omega
  · omega

private theorem interpCoeff_of_bot (N : ℕ) {s σ : ℝ} (q : WeightedSeq N s σ)
    (k : LatticeIdx N) (hk : k.1 = -(N : ℤ) - 1) :
    interpCoeff N q k.1 = Real.sqrt (latticeSpacing N / 2) * (q.coeff k : ℂ) := by
  have hk_eq : (⟨-(N : ℤ) - 1, by omega⟩ : LatticeIdx N) = k := by ext; exact hk.symm
  dsimp [interpCoeff]
  split_ifs with h1
  · omega
  · rw [hk_eq]

private theorem interpCoeff_memℓp (N : ℕ) (s σ : ℝ) (q : WeightedSeq N s σ) :
    Memℓp (fun k ↦ analyticWeight s σ k • interpCoeff N q k) 2 := by
  refine (AnalyticCircleSobolev.memℓp_iff _).2 ?_
  have hfin : Set.Finite {k : ℤ | (analyticWeight s σ k * ‖interpCoeff N q k‖) ^ 2 ≠ 0} := by
    refine (Set.finite_Icc (-(N : ℤ) - 1) N).subset ?_
    intro k hk
    by_contra hnot
    simp only [Set.mem_Icc, not_and_or, not_le] at hnot
    have h0 : interpCoeff N q k = 0 := by
      dsimp [interpCoeff]
      split_ifs with h1 h2
      · omega
      · omega
      · rfl
    simp [h0] at hk
  exact summable_of_ne_finset_zero (s := hfin.toFinset) fun k hk ↦ by
    by_contra hne
    exact hk (hfin.mem_toFinset.2 hne)

/-- Discrete-to-continuous trigonometric interpolation operator `I : ℓ²_{s,σ} → H^{s,σ}(𝕋)`. -/
def interpSeq (N : ℕ) (s σ : ℝ) : WeightedSeq N s σ →ₗ[ℝ] AnalyticCircleSobolev s σ where
  toFun q := trigToExpCoeff ⟨interpCoeff N q, interpCoeff_memℓp N s σ q⟩
  map_add' p q := by
    rw [← trigToExpCoeff.map_add]
    congr 1
    ext k
    simp only [AnalyticCircleSobolev.coeff_add, Pi.add_apply, interpCoeff,
      WeightedSeq.add_coeff, Complex.ofReal_add]
    split_ifs <;> ring
  map_smul' c p := by
    rw [RingHom.id_apply, ← Complex.coe_smul, ← trigToExpCoeff.map_smul]
    congr 1
    ext k
    simp only [AnalyticCircleSobolev.coeff_smul, Pi.smul_apply, interpCoeff,
      WeightedSeq.smul_coeff, Complex.ofReal_mul, smul_eq_mul]
    split_ifs <;> ring

private theorem interpSeq_apply (N : ℕ) (s σ : ℝ) (q : WeightedSeq N s σ) :
    interpSeq N s σ q = trigToExpCoeff ⟨interpCoeff N q, interpCoeff_memℓp N s σ q⟩ := by
  rfl

theorem coeff_trigToExpCoeff_symm_interpSeq (N : ℕ) (s σ : ℝ)
    (q : WeightedSeq N s σ) (k : ℤ) :
    (trigToExpCoeff.symm (interpSeq N s σ q)).coeff k =
      if hk : -(N : ℤ) ≤ k ∧ k ≤ N then
        Real.sqrt (latticeSpacing N) * (q.coeff ⟨k, by omega⟩ : ℂ)
      else if k = -(N : ℤ) - 1 then
        Real.sqrt (latticeSpacing N / 2) * (q.coeff ⟨-(N : ℤ) - 1, by omega⟩ : ℂ)
      else 0 := by
  rw [interpSeq_apply, LinearIsometryEquiv.symm_apply_apply]
  rfl

private theorem norm_sq_interpSeq_eq_sum (N : ℕ) (s σ : ℝ) (q : WeightedSeq N s σ) :
    ‖interpSeq N s σ q‖ ^ 2 =
      ∑ k : LatticeIdx N,
        analyticWeight (2 * s) (2 * σ) k.1 * ‖interpCoeff N q k.1‖ ^ 2 := by
  have hnorm : ‖interpSeq N s σ q‖ ^ 2 =
      ∑' k : ℤ, analyticWeight (2 * s) (2 * σ) k * ‖interpCoeff N q k‖ ^ 2 := by
    rw [interpSeq_apply, trigToExpCoeff.norm_map,
      (AnalyticCircleSobolev.hasSum_norm_sq ⟨interpCoeff N q, interpCoeff_memℓp N s σ q⟩).tsum_eq]
  rw [hnorm]
  have hsupp : Function.support
      (fun k : ℤ ↦ analyticWeight (2 * s) (2 * σ) k * ‖interpCoeff N q k‖ ^ 2) ⊆
      (Finset.univ.image (fun k : LatticeIdx N ↦ k.1) : Set ℤ) := by
    intro k hk
    simp only [Function.mem_support, ne_eq] at hk
    have hne : interpCoeff N q k ≠ 0 := by intro h0; simp [h0] at hk
    dsimp [interpCoeff] at hne
    split_ifs at hne
    · exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨⟨k, by omega⟩, Finset.mem_univ _, rfl⟩)
    · exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨⟨k, by omega⟩, Finset.mem_univ _, rfl⟩)
    · exact absurd rfl hne
  rw [tsum_eq_sum fun k hk ↦ by
    by_contra h0; exact hk (hsupp (Function.mem_support.2 h0))]
  rw [Finset.sum_image fun a _ b _ hab ↦ LatticeIdx.ext hab]

/-- Norm contraction `‖I q‖_{s,σ} ≤ ‖q‖_{s,σ}` of the discrete-to-continuous interpolation. -/
theorem norm_interpSeq_le (N : ℕ) (s σ : ℝ) (q : WeightedSeq N s σ) :
    ‖interpSeq N s σ q‖ ≤ ‖q‖ := by
  have hsq : ‖interpSeq N s σ q‖ ^ 2 ≤ ‖q‖ ^ 2 := by
    rw [norm_sq_interpSeq_eq_sum, WeightedSeq.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hk := k.2
    rw [analyticWeight_eq_sobolevWeight]
    by_cases hmem : -(N : ℤ) ≤ k.1
    · rw [interpCoeff_of_mem N q k hmem, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), Complex.norm_real, mul_pow,
        Real.sq_sqrt (latticeSpacing_pos N).le, Real.norm_eq_abs, sq_abs]
      exact le_of_eq (by ring)
    · have hbot : k.1 = -(N : ℤ) - 1 := by omega
      have hμ2 : 0 ≤ latticeSpacing N / 2 := half_pos (latticeSpacing_pos N) |>.le
      rw [interpCoeff_of_bot N q k hbot, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), Complex.norm_real, mul_pow,
        Real.sq_sqrt hμ2, Real.norm_eq_abs, sq_abs]
      have hw : 0 ≤ sobolevWeight (2 * s) (2 * σ) k.1 * q.coeff k ^ 2 :=
        mul_nonneg (sobolevWeight_pos _ _ _).le (sq_nonneg _)
      have hhalf : latticeSpacing N / 2 ≤ latticeSpacing N := by linarith [latticeSpacing_pos N]
      calc sobolevWeight (2 * s) (2 * σ) k.1 * (latticeSpacing N / 2 * q.coeff k ^ 2)
          = (latticeSpacing N / 2) * (sobolevWeight (2 * s) (2 * σ) k.1 * q.coeff k ^ 2) := by ring
        _ ≤ latticeSpacing N * (sobolevWeight (2 * s) (2 * σ) k.1 * q.coeff k ^ 2) :=
            mul_le_mul_of_nonneg_right hhalf hw
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 hsq

/-- Exact norm preservation `‖I q‖_{s,σ} = ‖q‖_{s,σ}` whenever the Nyquist mode `-(N + 1)`
vanishes. -/
theorem norm_interpSeq_eq (N : ℕ) (s σ : ℝ) {q : WeightedSeq N s σ}
    (hq : q.coeff ⟨-(N : ℤ) - 1, by omega⟩ = 0) :
    ‖interpSeq N s σ q‖ = ‖q‖ := by
  have hsq : ‖interpSeq N s σ q‖ ^ 2 = ‖q‖ ^ 2 := by
    rw [norm_sq_interpSeq_eq_sum, WeightedSeq.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk := k.2
    rw [analyticWeight_eq_sobolevWeight]
    by_cases hmem : -(N : ℤ) ≤ k.1
    · rw [interpCoeff_of_mem N q k hmem, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), Complex.norm_real, mul_pow,
        Real.sq_sqrt (latticeSpacing_pos N).le, Real.norm_eq_abs, sq_abs]
      ring
    · have hbot : k = ⟨-(N : ℤ) - 1, by omega⟩ := by ext; simp; omega
      rw [interpCoeff_of_bot N q k (by omega), hbot, hq]
      simp
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 hsq

/-- Grid evaluation identity `(R ∘ I)(q) = q` on lattice sites. -/
theorem evalAnalytic_interpSeq (N : ℕ) {s σ : ℝ} (hs : 1 / 2 < s) (hσ : 0 ≤ σ)
    (q : WeightedSeq N s σ) (j : LatticeIdx N) :
    ((Real.sqrt (2 * Real.pi) : ℂ)⁻¹ *
      evalAnalytic hs hσ (interpSeq N s σ q) (latticeSpacing N * j.1)).re = toSiteSeq q j := by
  rw [interpSeq_apply, evalAnalytic_trigToExpCoeff]
  have hsupp : Function.support
      (fun k : ℤ ↦ interpCoeff N q k * (realTrigBasis k (latticeSpacing N * j.1) : ℂ)) ⊆
      (Finset.univ.image (fun k : LatticeIdx N ↦ k.1) : Set ℤ) := by
    intro k hk
    simp only [Function.mem_support, ne_eq] at hk
    have hne : interpCoeff N q k ≠ 0 := by intro h0; simp [h0] at hk
    dsimp [interpCoeff] at hne
    split_ifs at hne
    · exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨⟨k, by omega⟩, Finset.mem_univ _, rfl⟩)
    · exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨⟨k, by omega⟩, Finset.mem_univ _, rfl⟩)
    · exact absurd rfl hne
  rw [tsum_eq_sum fun k hk ↦ by by_contra h0; exact hk (hsupp (Function.mem_support.2 h0))]
  rw [Finset.sum_image fun a _ b _ hab ↦ LatticeIdx.ext hab, Complex.re_sum, toSiteSeq_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  dsimp only
  have hk := k.2
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have h2N : Real.sqrt (2 * (N : ℝ) + 2) = Real.sqrt 2 * Real.sqrt ((N : ℝ) + 1) := by
    rw [show 2 * (N : ℝ) + 2 = 2 * ((N : ℝ) + 1) by ring, Real.sqrt_mul zero_le_two]
  by_cases hkpos : 1 ≤ k.1
  · rw [interpCoeff_of_mem N q k (by omega), realTrigBasis_of_pos (by omega),
      fourierBasisPBC_sin_part N hkpos, latticeSpacing_def]
    simp only [← Complex.ofReal_mul, Complex.ofReal_re]
    have hsin : Real.sin ((k.1 : ℝ) * (Real.pi / ((N : ℝ) + 1) * j.1)) =
        Real.sin ((j.1 : ℝ) * k.1 * (Real.pi / ((N : ℝ) + 1))) := by congr 1; ring
    rw [Real.sqrt_div hpi.le, hsin]
    field_simp
  · by_cases hk0 : k.1 = 0
    · have htb : realTrigBasis k.1 (latticeSpacing N * j.1) = 1 / Real.sqrt (2 * Real.pi) := by
        rw [hk0, realTrigBasis_zero]
      have h2pi : Real.sqrt (2 * Real.pi) = Real.sqrt 2 * Real.sqrt Real.pi :=
        Real.sqrt_mul zero_le_two _
      rw [interpCoeff_of_mem N q k (by omega), htb, fourierBasisPBC_cos_part N (by omega),
        ite_eq_left (Or.inl hk0), hk0, latticeSpacing_def]
      simp only [← Complex.ofReal_mul, Complex.ofReal_re, Int.cast_zero, mul_zero, zero_mul,
        Real.cos_zero]
      rw [Real.sqrt_div hpi.le, h2pi, h2N]
      field_simp
    · have hklt : k.1 < 0 := by omega
      have hcos' : Real.cos (-(k.1 : ℝ) * (Real.pi / ((N : ℝ) + 1) * j.1)) =
          Real.cos ((j.1 : ℝ) * k.1 * (Real.pi / ((N : ℝ) + 1))) := by
        rw [← Real.cos_neg]; congr 1; ring
      by_cases hkN : k.1 = -(N : ℤ) - 1
      · rw [interpCoeff_of_bot N q k hkN, realTrigBasis_of_neg hklt,
          fourierBasisPBC_cos_part N (by omega), ite_eq_left (Or.inr hkN), latticeSpacing_def]
        simp only [← Complex.ofReal_mul, Complex.ofReal_re]
        have hdiv : Real.sqrt (Real.pi / ((N : ℝ) + 1) / 2) =
            Real.sqrt Real.pi / (Real.sqrt 2 * Real.sqrt ((N : ℝ) + 1)) := by
          rw [Real.sqrt_div (by positivity), Real.sqrt_div hpi.le, div_div,
            mul_comm (Real.sqrt 2)]
        rw [hcos', hdiv, h2N]
        field_simp
      · rw [interpCoeff_of_mem N q k (by omega), realTrigBasis_of_neg hklt,
          fourierBasisPBC_cos_part N (by omega), ite_eq_right (by omega), latticeSpacing_def]
        simp only [← Complex.ofReal_mul, Complex.ofReal_re]
        rw [Real.sqrt_div hpi.le, hcos']
        field_simp

/-- Continuous-to-discrete grid sampling operator `R : H^{s,σ}(𝕋) → ℓ²_{s,σ}`. -/
def restrictFn (N : ℕ) (s σ : ℝ) (hs : 1 / 2 < s) (hσ : 0 ≤ σ)
    (u : AnalyticCircleSobolev s σ) : WeightedSeq N s σ :=
  ofSiteSeq N s σ fun j ↦
    ((Real.sqrt (2 * Real.pi) : ℂ)⁻¹ * evalAnalytic hs hσ u (latticeSpacing N * j.1)).re

theorem restrictFn_def (N : ℕ) (s σ : ℝ) (hs : 1 / 2 < s) (hσ : 0 ≤ σ)
    (u : AnalyticCircleSobolev s σ) :
    restrictFn N s σ hs hσ u =
      ofSiteSeq N s σ fun j ↦
        ((Real.sqrt (2 * Real.pi) : ℂ)⁻¹ * evalAnalytic hs hσ u (latticeSpacing N * j.1)).re := by
  rfl

@[simp]
theorem toSiteSeq_restrictFn (N : ℕ) {s σ : ℝ} (hs : 1 / 2 < s) (hσ : 0 ≤ σ)
    (u : AnalyticCircleSobolev s σ) (j : LatticeIdx N) :
    toSiteSeq (restrictFn N s σ hs hσ u) j =
      ((Real.sqrt (2 * Real.pi) : ℂ)⁻¹ * evalAnalytic hs hσ u (latticeSpacing N * j.1)).re := by
  rw [restrictFn_def, toSiteSeq_ofSiteSeq]

theorem coeff_restrictFn (N : ℕ) {s σ : ℝ} (hs : 1 / 2 < s) (hσ : 0 ≤ σ)
    (u : AnalyticCircleSobolev s σ) (k : LatticeIdx N) :
    (restrictFn N s σ hs hσ u).coeff k =
      ∑ j : LatticeIdx N,
        ((Real.sqrt (2 * Real.pi) : ℂ)⁻¹ * evalAnalytic hs hσ u (latticeSpacing N * j.1)).re *
          fourierBasisPBC N k j := by
  rw [restrictFn_def, ofSiteSeq_coeff]

@[simp]
theorem restrictFn_zero (N : ℕ) (s σ : ℝ) (hs : 1 / 2 < s) (hσ : 0 ≤ σ) :
    restrictFn N s σ hs hσ 0 = 0 := by
  ext k; simp [coeff_restrictFn]

@[simp]
theorem restrictFn_add (N : ℕ) (s σ : ℝ) (hs : 1 / 2 < s) (hσ : 0 ≤ σ)
    (u v : AnalyticCircleSobolev s σ) :
    restrictFn N s σ hs hσ (u + v) = restrictFn N s σ hs hσ u + restrictFn N s σ hs hσ v := by
  ext k
  simp only [coeff_restrictFn, evalAnalytic_add, mul_add, Complex.add_re, add_mul,
    Finset.sum_add_distrib, WeightedSeq.add_coeff]

@[simp]
theorem restrictFn_neg (N : ℕ) (s σ : ℝ) (hs : 1 / 2 < s) (hσ : 0 ≤ σ)
    (u : AnalyticCircleSobolev s σ) :
    restrictFn N s σ hs hσ (-u) = -restrictFn N s σ hs hσ u := by
  ext k
  simp [coeff_restrictFn, Finset.sum_neg_distrib]

@[simp]
theorem restrictFn_sub (N : ℕ) (s σ : ℝ) (hs : 1 / 2 < s) (hσ : 0 ≤ σ)
    (u v : AnalyticCircleSobolev s σ) :
    restrictFn N s σ hs hσ (u - v) = restrictFn N s σ hs hσ u - restrictFn N s σ hs hσ v := by
  ext k
  simp only [coeff_restrictFn, evalAnalytic_sub, mul_sub, Complex.sub_re, sub_mul,
    Finset.sum_sub_distrib, WeightedSeq.sub_coeff]

@[simp]
theorem restrictFn_smul (N : ℕ) (s σ : ℝ) (hs : 1 / 2 < s) (hσ : 0 ≤ σ)
    (c : ℝ) (u : AnalyticCircleSobolev s σ) :
    restrictFn N s σ hs hσ (c • u) = c • restrictFn N s σ hs hσ u := by
  ext k
  simp only [coeff_restrictFn, evalAnalytic_real_smul, WeightedSeq.smul_coeff, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← mul_assoc, mul_comm _ (c : ℂ), mul_assoc, Complex.re_ofReal_mul, mul_assoc]

/-- Constant `C₆(s)` in the uniform Sobolev bound for `restrictFn`, independent of `N` and
`σ ≥ 0`. -/
def restrictConst (s : ℝ) : ℝ :=
  Real.sqrt (4 * ∑' m : ℤ, modeBracket m ^ (-(2 * s)))

theorem restrictConst_def (s : ℝ) :
    restrictConst s = Real.sqrt (4 * ∑' m : ℤ, modeBracket m ^ (-(2 * s))) := by
  rfl

theorem restrictConst_pos {s : ℝ} (hs : 1 / 2 < s) : 0 < restrictConst s := by
  refine Real.sqrt_pos.2 (mul_pos (by norm_num) ?_)
  exact (summable_modeBracket_rpow hs).tsum_pos
    (fun m ↦ Real.rpow_nonneg (modeBracket_pos m).le _) 0 (by simp)

private theorem modeBracket_mul_le_shift (N : ℕ) (k : LatticeIdx N) (m : ℤ) :
    modeBracket k.1 * modeBracket m ≤ modeBracket (k.1 + (2 * (N : ℤ) + 2) * m) := by
  by_cases hm : m = 0
  · simp [hm]
  · have hk := k.2
    have hkle : |(k.1 : ℝ)| ≤ (N : ℝ) + 1 := abs_le.2
      ⟨by have h1 : (-(N : ℤ) - 1 : ℝ) ≤ (k.1 : ℝ) := by exact_mod_cast hk.1
          push_cast at h1; linarith,
       by have h2 : (k.1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hk.2
          linarith⟩
    have hk_br : modeBracket k.1 ≤ (N : ℝ) + 1 := by
      rw [modeBracket_def]; exact max_le (by linarith [Nat.cast_nonneg (α := ℝ) N]) hkle
    have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hm
    have hrev : (2 * (N : ℝ) + 2) * |(m : ℝ)| - |(k.1 : ℝ)| ≤
        |((k.1 + (2 * (N : ℤ) + 2) * m : ℤ) : ℝ)| := by
      have htri := abs_add_le (-((k.1 : ℝ))) (((k.1 + (2 * (N : ℤ) + 2) * m : ℤ) : ℝ))
      have hsum : -((k.1 : ℝ)) + ((k.1 + (2 * (N : ℤ) + 2) * m : ℤ) : ℝ) =
          (2 * (N : ℝ) + 2) * (m : ℝ) := by push_cast; ring
      rw [hsum, abs_neg, abs_mul, abs_of_pos (by positivity)] at htri
      linarith
    calc modeBracket k.1 * modeBracket m
        ≤ ((N : ℝ) + 1) * |(m : ℝ)| := by
          rw [modeBracket_eq_abs hm]; exact mul_le_mul_of_nonneg_right hk_br (abs_nonneg _)
      _ ≤ (2 * (N : ℝ) + 2) * |(m : ℝ)| - |(k.1 : ℝ)| := by
          nlinarith [Nat.cast_nonneg (α := ℝ) N]
      _ ≤ |((k.1 + (2 * (N : ℤ) + 2) * m : ℤ) : ℝ)| := hrev
      _ ≤ modeBracket (k.1 + (2 * (N : ℤ) + 2) * m) := abs_le_modeBracket _

private theorem sobolevWeight_le_shift (N : ℕ) {s σ : ℝ} (hs : 0 ≤ s) (hσ : 0 ≤ σ)
    (k : LatticeIdx N) (m : ℤ) :
    sobolevWeight s σ k.1 ≤
      modeBracket m ^ (-s) * analyticWeight s σ (k.1 + (2 * (N : ℤ) + 2) * m) := by
  set n : ℤ := k.1 + (2 * (N : ℤ) + 2) * m
  have hm_pos : 0 < modeBracket m := modeBracket_pos m
  have hbr : modeBracket k.1 ^ s ≤ modeBracket m ^ (-s) * modeBracket n ^ s := by
    have hmul : modeBracket k.1 ^ s * modeBracket m ^ s ≤ modeBracket n ^ s := by
      rw [← Real.mul_rpow (modeBracket_pos k.1).le hm_pos.le]
      exact Real.rpow_le_rpow (mul_nonneg (modeBracket_pos k.1).le hm_pos.le)
        (modeBracket_mul_le_shift N k m) hs
    calc modeBracket k.1 ^ s
        = modeBracket m ^ (-s) * (modeBracket k.1 ^ s * modeBracket m ^ s) := by
          rw [Real.rpow_neg hm_pos.le]; field_simp
      _ ≤ modeBracket m ^ (-s) * modeBracket n ^ s := by gcongr
  have habs : |(k.1 : ℝ)| ≤ |(n : ℝ)| := by
    by_cases hn0 : n = 0
    · have hk0 : k.1 = 0 ∧ m = 0 := by
        have := k.2; have hN0 : (0 : ℤ) ≤ N := Nat.cast_nonneg N
        rcases lt_trichotomy m 0 with hm | rfl | hm <;> [nlinarith; omega; nlinarith]
      simp [hk0.1, hn0]
    · calc |(k.1 : ℝ)| ≤ modeBracket k.1 := abs_le_modeBracket k.1
        _ ≤ modeBracket k.1 * modeBracket m :=
            le_mul_of_one_le_right (modeBracket_pos k.1).le (one_le_modeBracket m)
        _ ≤ modeBracket n := modeBracket_mul_le_shift N k m
        _ = |(n : ℝ)| := modeBracket_eq_abs hn0
  have hexp : Real.exp (σ * |(k.1 : ℝ)|) ≤ Real.exp (σ * |(n : ℝ)|) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left habs hσ)
  calc sobolevWeight s σ k.1
      = modeBracket k.1 ^ s * Real.exp (σ * |(k.1 : ℝ)|) := sobolevWeight_def s σ k.1
    _ ≤ (modeBracket m ^ (-s) * modeBracket n ^ s) * Real.exp (σ * |(n : ℝ)|) :=
        mul_le_mul hbr hexp (Real.exp_pos _).le
          (mul_nonneg (Real.rpow_nonneg hm_pos.le _) (Real.rpow_nonneg (modeBracket_pos n).le _))
    _ = modeBracket m ^ (-s) * analyticWeight s σ n := by
        rw [analyticWeight_def]; ring

private theorem sqrt_latticeSpacing_mul_realTrigBasis_shift (N : ℕ) (k' : LatticeIdx N) (m : ℤ) :
    ∃ α β : ℝ, |α| ≤ 1 ∧ |β| ≤ 1 ∧ ∀ j : LatticeIdx N,
      Real.sqrt (latticeSpacing N) *
        realTrigBasis (k'.1 + (2 * (N : ℤ) + 2) * m) (latticeSpacing N * j.1) =
          α * fourierBasisPBC N k' j + β * fourierBasisPBC N (reflectIdx N k') j := by
  have hk := k'.2
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hs2 : Real.sqrt 2 / 2 ≤ 1 := by
    have : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
    linarith
  have h2pi : Real.sqrt (2 * Real.pi) = Real.sqrt 2 * Real.sqrt Real.pi :=
    Real.sqrt_mul zero_le_two _
  have h2N : Real.sqrt (2 * (N : ℝ) + 2) = Real.sqrt 2 * Real.sqrt ((N : ℝ) + 1) := by
    rw [show 2 * (N : ℝ) + 2 = 2 * ((N : ℝ) + 1) by ring, Real.sqrt_mul zero_le_two]
  have harg : ∀ j : LatticeIdx N,
      ((k'.1 + (2 * (N : ℤ) + 2) * m : ℤ) : ℝ) * (latticeSpacing N * j.1) =
        (j.1 : ℝ) * k'.1 * (Real.pi / ((N : ℝ) + 1)) + (j.1 * m : ℤ) * (2 * Real.pi) := by
    intro j; rw [latticeSpacing_def]; push_cast; field_simp
  have harg_neg : ∀ j : LatticeIdx N,
      -(((k'.1 + (2 * (N : ℤ) + 2) * m : ℤ) : ℝ)) * (latticeSpacing N * j.1) =
        -((j.1 : ℝ) * k'.1 * (Real.pi / ((N : ℝ) + 1))) + (-(j.1 * m) : ℤ) * (2 * Real.pi) := by
    intro j; rw [latticeSpacing_def]; push_cast; field_simp; ring
  by_cases h0 : k'.1 = 0
  · rcases lt_trichotomy m 0 with hm | rfl | hm
    · refine ⟨Real.sqrt 2 / 2, Real.sqrt 2 / 2, by rw [abs_of_pos (by positivity)]; exact hs2,
        by rw [abs_of_pos (by positivity)]; exact hs2, fun j ↦ ?_⟩
      have hneg : k'.1 + (2 * (N : ℤ) + 2) * m < 0 := by nlinarith
      have href : reflectIdx N k' = k' := by
        ext; rw [reflectIdx_val, ite_eq_right (by omega), h0, neg_zero]
      rw [href, ← add_mul, add_halves, realTrigBasis_of_neg hneg,
        fourierBasisPBC_cos_part N (by omega), ite_eq_left (Or.inl h0), harg_neg j,
        Real.cos_add_int_mul_two_pi, Real.cos_neg, latticeSpacing_def, Real.sqrt_div hpi.le, h2N]
      field_simp
    · refine ⟨1, 0, by norm_num, by norm_num, fun j ↦ ?_⟩
      have hzero : k'.1 + (2 * (N : ℤ) + 2) * 0 = 0 := by omega
      rw [hzero, realTrigBasis_zero, fourierBasisPBC_cos_part N (by omega),
        ite_eq_left (Or.inl h0), h0, latticeSpacing_def]
      simp only [Int.cast_zero, mul_zero, zero_mul, Real.cos_zero, one_mul, add_zero]
      rw [Real.sqrt_div hpi.le, h2pi, h2N]
      field_simp
    · refine ⟨0, 0, by norm_num, by norm_num, fun j ↦ ?_⟩
      have hpos : 0 < k'.1 + (2 * (N : ℤ) + 2) * m := by nlinarith
      rw [realTrigBasis_of_pos hpos, harg j, Real.sin_add_int_mul_two_pi, h0]
      simp
  · by_cases hN : k'.1 = -(N : ℤ) - 1
    · by_cases hm : 0 < m
      · refine ⟨0, 0, by norm_num, by norm_num, fun j ↦ ?_⟩
        have hpos : 0 < k'.1 + (2 * (N : ℤ) + 2) * m := by nlinarith
        rw [realTrigBasis_of_pos hpos, harg j, Real.sin_add_int_mul_two_pi, hN]
        have hsin : Real.sin ((j.1 : ℝ) * (-(N : ℤ) - 1 : ℤ) * (Real.pi / ((N : ℝ) + 1))) = 0 := by
          have : (j.1 : ℝ) * (-(N : ℤ) - 1 : ℤ) * (Real.pi / ((N : ℝ) + 1)) =
              (-j.1 : ℤ) * Real.pi := by push_cast; field_simp; ring
          rw [this, Real.sin_int_mul_pi]
        rw [hsin]; ring
      · refine ⟨Real.sqrt 2 / 2, Real.sqrt 2 / 2, by rw [abs_of_pos (by positivity)]; exact hs2,
          by rw [abs_of_pos (by positivity)]; exact hs2, fun j ↦ ?_⟩
        have hneg : k'.1 + (2 * (N : ℤ) + 2) * m < 0 := by nlinarith
        have href : reflectIdx N k' = k' := reflectIdx_of_eq hN
        rw [href, ← add_mul, add_halves, realTrigBasis_of_neg hneg,
          fourierBasisPBC_cos_part N (by omega), ite_eq_left (Or.inr hN), harg_neg j,
          Real.cos_add_int_mul_two_pi, Real.cos_neg, latticeSpacing_def, Real.sqrt_div hpi.le, h2N]
        field_simp
    · by_cases hkpos : 1 ≤ k'.1
      · have href : reflectIdx N k' = ⟨-k'.1, by omega⟩ := reflectIdx_of_ne (by omega)
        by_cases hsum : 0 < k'.1 + (2 * (N : ℤ) + 2) * m
        · refine ⟨1, 0, by norm_num, by norm_num, fun j ↦ ?_⟩
          rw [realTrigBasis_of_pos hsum, harg j, Real.sin_add_int_mul_two_pi,
            fourierBasisPBC_sin_part N hkpos, latticeSpacing_def, Real.sqrt_div hpi.le]
          field_simp
          ring
        · refine ⟨0, 1, by norm_num, by norm_num, fun j ↦ ?_⟩
          have hne : k'.1 + (2 * (N : ℤ) + 2) * m ≠ 0 := by
            intro heq
            have hN0 : (0 : ℤ) ≤ N := Nat.cast_nonneg N
            rcases lt_trichotomy m 0 with hm | rfl | hm <;> nlinarith
          have hneg : k'.1 + (2 * (N : ℤ) + 2) * m < 0 := by omega
          rw [realTrigBasis_of_neg hneg, harg_neg j, Real.cos_add_int_mul_two_pi,
            Real.cos_neg, href,
            fourierBasisPBC_cos_part N (k := ⟨-k'.1, by omega⟩) (show (-k'.1 : ℤ) ≤ 0 by omega)]
          have hcond : ¬ ((-k'.1 : ℤ) = 0 ∨ (-k'.1 : ℤ) = -(N : ℤ) - 1) := by omega
          rw [ite_eq_right hcond, Int.cast_neg,
            show (j.1 : ℝ) * -(k'.1 : ℝ) * (Real.pi / ((N : ℝ) + 1)) =
              -((j.1 : ℝ) * k'.1 * (Real.pi / ((N : ℝ) + 1))) by ring, Real.cos_neg,
            latticeSpacing_def, Real.sqrt_div hpi.le]
          field_simp
          ring
      · have hkneg : -(N : ℤ) ≤ k'.1 ∧ k'.1 ≤ -1 := by omega
        have href : reflectIdx N k' = ⟨-k'.1, by omega⟩ := reflectIdx_of_ne (by omega)
        by_cases hsum : 0 < k'.1 + (2 * (N : ℤ) + 2) * m
        · refine ⟨0, -1, by norm_num, by norm_num, fun j ↦ ?_⟩
          rw [realTrigBasis_of_pos hsum, harg j, Real.sin_add_int_mul_two_pi, href,
            fourierBasisPBC_sin_part N (k := ⟨-k'.1, by omega⟩) (show (1 : ℤ) ≤ -k'.1 by omega)]
          rw [Int.cast_neg,
            show (j.1 : ℝ) * -(k'.1 : ℝ) * (Real.pi / ((N : ℝ) + 1)) =
              -((j.1 : ℝ) * k'.1 * (Real.pi / ((N : ℝ) + 1))) by ring, Real.sin_neg,
            latticeSpacing_def, Real.sqrt_div hpi.le]
          field_simp
          ring
        · refine ⟨1, 0, by norm_num, by norm_num, fun j ↦ ?_⟩
          have hne : k'.1 + (2 * (N : ℤ) + 2) * m ≠ 0 := by
            intro heq
            have hN0 : (0 : ℤ) ≤ N := Nat.cast_nonneg N
            rcases lt_trichotomy m 0 with hm | rfl | hm <;> nlinarith
          have hneg : k'.1 + (2 * (N : ℤ) + 2) * m < 0 := by omega
          rw [realTrigBasis_of_neg hneg, harg_neg j, Real.cos_add_int_mul_two_pi,
            Real.cos_neg, fourierBasisPBC_cos_part N (by omega)]
          have hcond : ¬ (k'.1 = 0 ∨ k'.1 = -(N : ℤ) - 1) := by omega
          rw [ite_eq_right hcond, latticeSpacing_def, Real.sqrt_div hpi.le]
          field_simp
          ring

private def shiftLatticeEquiv (N : ℕ) : LatticeIdx N × ℤ ≃ ℤ :=
  let M : ℤ := 2 * (N : ℤ) + 2
  have hM : 0 < M := by omega
  { toFun := fun km ↦ km.1.1 + M * km.2
    invFun := fun n ↦
      let r := (n + (N : ℤ) + 1) % M
      (⟨r - (N : ℤ) - 1, by
        have hr1 : 0 ≤ r := Int.emod_nonneg _ hM.ne'
        have hr2 : r < M := Int.emod_lt_of_pos _ hM
        omega⟩, (n + (N : ℤ) + 1) / M)
    left_inv := by
      rintro ⟨k, m⟩
      have hk := k.2
      have hrem : (k.1 + M * m + (N : ℤ) + 1) % M = k.1 + (N : ℤ) + 1 := by
        rw [show k.1 + M * m + (N : ℤ) + 1 = (k.1 + (N : ℤ) + 1) + M * m by ring,
          Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
      have hquot : (k.1 + M * m + (N : ℤ) + 1) / M = m := by
        rw [show k.1 + M * m + (N : ℤ) + 1 = (k.1 + (N : ℤ) + 1) + M * m by ring,
          Int.add_mul_ediv_left _ _ hM.ne', Int.ediv_eq_zero_of_lt (by omega) (by omega), zero_add]
      ext <;> simp [hrem, hquot]
      omega
    right_inv := fun n ↦ by
      dsimp
      have hdiv := Int.emod_add_mul_ediv (n + (N : ℤ) + 1) M
      omega }

private theorem restrictFn_coeff_bound (N : ℕ) {s σ : ℝ} (hs : 1 / 2 < s) (hσ : 0 ≤ σ)
    (u : AnalyticCircleSobolev s σ)
    (hsum_abs : ∀ k' : LatticeIdx N,
      Summable fun m : ℤ ↦ |((trigToExpCoeff.symm u).coeff (k'.1 + (2 * (N : ℤ) + 2) * m)).re|)
    (k : LatticeIdx N) :
    Real.sqrt (latticeSpacing N) * |(restrictFn N s σ hs hσ u).coeff k| ≤
      (∑' m : ℤ, |((trigToExpCoeff.symm u).coeff (k.1 + (2 * (N : ℤ) + 2) * m)).re|) +
        (∑' m : ℤ,
          |((trigToExpCoeff.symm u).coeff ((reflectIdx N k).1 + (2 * (N : ℤ) + 2) * m)).re|) := by
  let v : AnalyticCircleSobolev s σ := trigToExpCoeff.symm u
  let M : ℤ := 2 * (N : ℤ) + 2
  have hM : 0 < M := by omega
  let e : LatticeIdx N × ℤ ≃ ℤ := shiftLatticeEquiv N
  have heval (j : LatticeIdx N) :
      ((Real.sqrt (2 * Real.pi) : ℂ)⁻¹ * evalAnalytic hs hσ u (latticeSpacing N * j.1)).re =
        ∑' n : ℤ, (v.coeff n).re * realTrigBasis n (latticeSpacing N * j.1) := by
    rw [show u = trigToExpCoeff v from (trigToExpCoeff.apply_symm_apply u).symm,
      evalAnalytic_trigToExpCoeff,
      Complex.re_tsum (summable_coeff_mul_realTrigBasis hs hσ v (latticeSpacing N * j.1))]
    exact tsum_congr fun n ↦ by simp [Complex.mul_re]
  have hsum_n (j : LatticeIdx N) :
      Summable fun n : ℤ ↦ (v.coeff n).re * realTrigBasis n (latticeSpacing N * j.1) :=
    (Complex.reCLM.summable
      (summable_coeff_mul_realTrigBasis hs hσ v (latticeSpacing N * j.1))).congr
        fun n ↦ by simp [Complex.mul_re]
  rw [coeff_restrictFn, ← abs_of_nonneg (Real.sqrt_nonneg (latticeSpacing N)), ← abs_mul,
    Finset.mul_sum]
  have hterm (j : LatticeIdx N) :
      Real.sqrt (latticeSpacing N) *
        (((Real.sqrt (2 * Real.pi) : ℂ)⁻¹ *
            evalAnalytic hs hσ u (latticeSpacing N * j.1)).re *
          fourierBasisPBC N k j) =
        ∑ k' : LatticeIdx N, ∑' m : ℤ,
          (v.coeff (k'.1 + M * m)).re *
            (Real.sqrt (latticeSpacing N) *
              realTrigBasis (k'.1 + M * m) (latticeSpacing N * j.1)) *
            fourierBasisPBC N k j := by
    rw [heval j, ← e.tsum_eq]
    have hprod_sum : Summable fun km : LatticeIdx N × ℤ ↦
        (v.coeff (e km)).re * realTrigBasis (e km) (latticeSpacing N * j.1) :=
      (hsum_n j).comp_injective e.injective
    rw [hprod_sum.tsum_prod' (fun b ↦ (hsum_n j).comp_injective
      fun m₁ m₂ hm ↦ mul_left_cancel₀ hM.ne' (add_left_cancel hm)),
      tsum_fintype, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k' _ ↦ ?_
    rw [← tsum_mul_right, ← tsum_mul_left]
    congr 1; ext m; dsimp [e, shiftLatticeEquiv, M]; ring
  simp_rw [hterm]
  rw [Finset.sum_comm]
  have hsum_k' (k' : LatticeIdx N) :
      |(∑ j : LatticeIdx N, ∑' m : ℤ,
          (v.coeff (k'.1 + M * m)).re *
            (Real.sqrt (latticeSpacing N) *
              realTrigBasis (k'.1 + M * m) (latticeSpacing N * j.1)) *
            fourierBasisPBC N k j)| ≤
        (if k' = k then ∑' m, |(v.coeff (k.1 + M * m)).re| else 0) +
        (if k' = reflectIdx N k then
          ∑' m, |(v.coeff ((reflectIdx N k).1 + M * m)).re| else 0) := by
    have hsum_j (j : LatticeIdx N) : Summable fun m : ℤ ↦
        (v.coeff (k'.1 + M * m)).re *
          (Real.sqrt (latticeSpacing N) *
            realTrigBasis (k'.1 + M * m) (latticeSpacing N * j.1)) *
          fourierBasisPBC N k j := by
      have h1 : Summable fun m : ℤ ↦
          (v.coeff (k'.1 + M * m)).re * realTrigBasis (k'.1 + M * m) (latticeSpacing N * j.1) :=
        (hsum_n j).comp_injective fun m₁ m₂ hm ↦ mul_left_cancel₀ hM.ne' (add_left_cancel hm)
      exact ((h1.mul_left (Real.sqrt (latticeSpacing N))).mul_right (fourierBasisPBC N k j)).congr
        fun m ↦ by ring
    rw [← Summable.tsum_finsetSum fun j _ ↦ hsum_j j]
    choose α β hα hβ htrig using fun m ↦ sqrt_latticeSpacing_mul_realTrigBasis_shift N k' m
    let c1 : ℝ := if k' = k then 1 else 0
    let c2 : ℝ := if k' = reflectIdx N k then 1 else 0
    have hc1 : 0 ≤ c1 := by dsimp [c1]; split_ifs <;> norm_num
    have hc2 : 0 ≤ c2 := by dsimp [c2]; split_ifs <;> norm_num
    have hortho (m : ℤ) :
        (∑ j : LatticeIdx N,
          (v.coeff (k'.1 + M * m)).re *
            (Real.sqrt (latticeSpacing N) *
              realTrigBasis (k'.1 + M * m) (latticeSpacing N * j.1)) *
            fourierBasisPBC N k j) =
        (v.coeff (k'.1 + M * m)).re * (α m * c1 + β m * c2) := by
      have htm : ∀ j : LatticeIdx N,
          Real.sqrt (latticeSpacing N) *
            realTrigBasis (k'.1 + M * m) (latticeSpacing N * j.1) =
          α m * fourierBasisPBC N k' j + β m * fourierBasisPBC N (reflectIdx N k') j := htrig m
      simp_rw [htm]
      calc ∑ j : LatticeIdx N,
            (v.coeff (k'.1 + M * m)).re *
              (α m * fourierBasisPBC N k' j + β m * fourierBasisPBC N (reflectIdx N k') j) *
              fourierBasisPBC N k j
          = (v.coeff (k'.1 + M * m)).re *
              (α m * ∑ j : LatticeIdx N, fourierBasisPBC N k' j * fourierBasisPBC N k j +
               β m * ∑ j : LatticeIdx N,
                 fourierBasisPBC N (reflectIdx N k') j * fourierBasisPBC N k j) := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ ↦ by ring
        _ = (v.coeff (k'.1 + M * m)).re * (α m * c1 + β m * c2) := by
            rw [sum_fourierBasisPBC_mul, sum_fourierBasisPBC_mul]
            have href_iff : (reflectIdx N k' = k) ↔ (k' = reflectIdx N k) :=
              ⟨fun h ↦ by rw [← h, reflectIdx_reflectIdx], fun h ↦ by rw [h, reflectIdx_reflectIdx]⟩
            simp only [c1, c2, href_iff]
    simp_rw [hortho]
    have hdom : Summable fun m : ℤ ↦ |(v.coeff (k'.1 + M * m)).re| * (c1 + c2) :=
      (hsum_abs k').mul_right _
    have hpt_m (m : ℤ) : |(v.coeff (k'.1 + M * m)).re * (α m * c1 + β m * c2)| ≤
        |(v.coeff (k'.1 + M * m)).re| * (c1 + c2) := by
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add ?_ ?_)) (abs_nonneg _)
      · rw [abs_mul, abs_of_nonneg hc1]; exact mul_le_of_le_one_left hc1 (hα m)
      · rw [abs_mul, abs_of_nonneg hc2]; exact mul_le_of_le_one_left hc2 (hβ m)
    have hsub_norm : Summable fun m : ℤ ↦
        ‖(v.coeff (k'.1 + M * m)).re * (α m * c1 + β m * c2)‖ :=
      hdom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun m ↦ by
        rw [Real.norm_eq_abs]; exact hpt_m m
    calc |(∑' m : ℤ, (v.coeff (k'.1 + M * m)).re * (α m * c1 + β m * c2))|
        ≤ ∑' m : ℤ, |(v.coeff (k'.1 + M * m)).re * (α m * c1 + β m * c2)| := by
          simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsub_norm
      _ ≤ ∑' m : ℤ, |(v.coeff (k'.1 + M * m)).re| * (c1 + c2) :=
          (hsub_norm.congr fun _ ↦ Real.norm_eq_abs _).tsum_le_tsum hpt_m hdom
      _ = (∑' m : ℤ, |(v.coeff (k'.1 + M * m)).re|) * (c1 + c2) := tsum_mul_right
      _ = (if k' = k then ∑' m, |(v.coeff (k.1 + M * m)).re| else 0) +
            (if k' = reflectIdx N k then
              ∑' m, |(v.coeff ((reflectIdx N k).1 + M * m)).re| else 0) := by
          rw [mul_add]; dsimp only [c1, c2]
          congr 1 <;> (split_ifs with h <;> simp [h])
  calc |(∑ k' : LatticeIdx N, ∑ j : LatticeIdx N, ∑' m : ℤ,
          (v.coeff (k'.1 + M * m)).re *
            (Real.sqrt (latticeSpacing N) *
              realTrigBasis (k'.1 + M * m) (latticeSpacing N * j.1)) *
            fourierBasisPBC N k j)|
      ≤ ∑ k' : LatticeIdx N, |(∑ j : LatticeIdx N, ∑' m : ℤ,
          (v.coeff (k'.1 + M * m)).re *
            (Real.sqrt (latticeSpacing N) *
              realTrigBasis (k'.1 + M * m) (latticeSpacing N * j.1)) *
            fourierBasisPBC N k j)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k' : LatticeIdx N,
          ((if k' = k then ∑' m, |(v.coeff (k.1 + M * m)).re| else 0) +
           (if k' = reflectIdx N k then
             ∑' m, |(v.coeff ((reflectIdx N k).1 + M * m)).re| else 0)) :=
        Finset.sum_le_sum fun k' _ ↦ hsum_k' k'
    _ = (∑' m, |(v.coeff (k.1 + M * m)).re|) +
          (∑' m, |(v.coeff ((reflectIdx N k).1 + M * m)).re|) := by
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
        simp

/-- Uniform Sobolev bound `‖R u‖_{s,σ} ≤ C₆(s) ‖u‖_{s,σ}` for `s > 1/2` and `σ ≥ 0`, with constant
independent of `N` and `σ`. -/
theorem norm_restrictFn_le (N : ℕ) {s σ : ℝ} (hs : 1 / 2 < s) (hσ : 0 ≤ σ)
    (u : AnalyticCircleSobolev s σ) :
    ‖restrictFn N s σ hs hσ u‖ ≤ restrictConst s * ‖u‖ := by
  let v : AnalyticCircleSobolev s σ := trigToExpCoeff.symm u
  have hv_norm : ‖v‖ = ‖u‖ := trigToExpCoeff.symm.norm_map u
  let M : ℤ := 2 * (N : ℤ) + 2
  have hM : 0 < M := by omega
  let e : LatticeIdx N × ℤ ≃ ℤ := shiftLatticeEquiv N
  let a : ℤ → ℝ := fun m ↦ modeBracket m ^ (-s)
  let b : LatticeIdx N → ℤ → ℝ := fun k' m ↦
    analyticWeight s σ (k'.1 + M * m) * ‖v.coeff (k'.1 + M * m)‖
  have ha_nonneg : ∀ m, 0 ≤ a m := fun m ↦ Real.rpow_nonneg (modeBracket_pos m).le _
  have ha2 : Summable fun m ↦ a m ^ 2 := by
    have heq : (fun m ↦ a m ^ 2) = fun m ↦ modeBracket m ^ (-(2 * s)) := by
      ext m; dsimp [a]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (modeBracket_pos m).le]
      congr 1; push_cast; ring
    rw [heq]; exact summable_modeBracket_rpow hs
  have hb_nonneg : ∀ k' m, 0 ≤ b k' m := fun k' m ↦
    mul_nonneg (analyticWeight_nonneg s σ _) (norm_nonneg _)
  have hv_sq_sum : Summable fun n : ℤ ↦ (analyticWeight s σ n * ‖v.coeff n‖) ^ 2 :=
    (AnalyticCircleSobolev.hasSum_sq_weight_mul_norm_coeff v).summable
  have hb2 : ∀ k' : LatticeIdx N, Summable fun m ↦ b k' m ^ 2 := fun k' ↦
    hv_sq_sum.comp_injective fun m₁ m₂ hm ↦ mul_left_cancel₀ hM.ne' (add_left_cancel hm)
  have hcs (k' : LatticeIdx N) := tsum_mul_le_sqrt_mul_sqrt ha_nonneg (hb_nonneg k') ha2 (hb2 k')
  have hsum_abs (k' : LatticeIdx N) : Summable fun m ↦ |(v.coeff (k'.1 + M * m)).re| := by
    have hw_pos : 0 < sobolevWeight s σ k'.1 := sobolevWeight_pos s σ k'.1
    refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun m ↦ ?_)
      ((hcs k').1.div_const (sobolevWeight s σ k'.1))
    rw [le_div_iff₀ hw_pos, mul_comm _ (sobolevWeight s σ k'.1)]
    calc sobolevWeight s σ k'.1 * |(v.coeff (k'.1 + M * m)).re|
        ≤ (modeBracket m ^ (-s) * analyticWeight s σ (k'.1 + M * m)) *
            ‖v.coeff (k'.1 + M * m)‖ :=
          mul_le_mul (sobolevWeight_le_shift N (by linarith) hσ k' m)
            (Complex.abs_re_le_norm _) (abs_nonneg _)
            (mul_nonneg (ha_nonneg m) (analyticWeight_nonneg s σ _))
      _ = a m * b k' m := by dsimp [a, b]; ring
  have hbound_k' (k' : LatticeIdx N) :
      (sobolevWeight s σ k'.1 * ∑' m, |(v.coeff (k'.1 + M * m)).re|) ^ 2 ≤
        (∑' m, modeBracket m ^ (-(2 * s))) * (∑' m, b k' m ^ 2) := by
    have hw_pos : 0 < sobolevWeight s σ k'.1 := sobolevWeight_pos s σ k'.1
    have hstep : sobolevWeight s σ k'.1 * ∑' m, |(v.coeff (k'.1 + M * m)).re| ≤
        ∑' m, a m * b k' m := by
      rw [← tsum_mul_left]
      refine ((hsum_abs k').mul_left _).tsum_le_tsum (fun m ↦ ?_) (hcs k').1
      calc sobolevWeight s σ k'.1 * |(v.coeff (k'.1 + M * m)).re|
          ≤ (modeBracket m ^ (-s) * analyticWeight s σ (k'.1 + M * m)) *
              ‖v.coeff (k'.1 + M * m)‖ :=
            mul_le_mul (sobolevWeight_le_shift N (by linarith) hσ k' m)
              (Complex.abs_re_le_norm _) (abs_nonneg _)
              (mul_nonneg (ha_nonneg m) (analyticWeight_nonneg s σ _))
        _ = a m * b k' m := by dsimp [a, b]; ring
    have ha_eq : (∑' m, a m ^ 2) = ∑' m, modeBracket m ^ (-(2 * s)) := by
      congr 1; ext m; dsimp [a]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (modeBracket_pos m).le]
      congr 1; push_cast; ring
    have hmul_le : sobolevWeight s σ k'.1 * ∑' m, |(v.coeff (k'.1 + M * m)).re| ≤
        Real.sqrt (∑' m, modeBracket m ^ (-(2 * s))) * Real.sqrt (∑' m, b k' m ^ 2) := by
      rw [← ha_eq]; exact hstep.trans (hcs k').2
    calc (sobolevWeight s σ k'.1 * ∑' m, |(v.coeff (k'.1 + M * m)).re|) ^ 2
        ≤ (Real.sqrt (∑' m, modeBracket m ^ (-(2 * s))) * Real.sqrt (∑' m, b k' m ^ 2)) ^ 2 :=
          pow_le_pow_left₀ (mul_nonneg hw_pos.le (tsum_nonneg fun _ ↦ abs_nonneg _)) hmul_le 2
      _ = (∑' m, modeBracket m ^ (-(2 * s))) * (∑' m, b k' m ^ 2) := by
          rw [mul_pow,
            Real.sq_sqrt (tsum_nonneg fun m ↦ Real.rpow_nonneg (modeBracket_pos m).le _),
            Real.sq_sqrt (tsum_nonneg fun _ ↦ sq_nonneg _)]
  have hweight_ref (k : LatticeIdx N) :
      sobolevWeight s σ (reflectIdx N k).1 = sobolevWeight s σ k.1 := by
    rw [reflectIdx_val]
    split_ifs with h
    · rw [h]
    · exact sobolevWeight_neg s σ k.1
  have hcoeff_bound := restrictFn_coeff_bound N hs hσ u hsum_abs
  have hsq : ‖restrictFn N s σ hs hσ u‖ ^ 2 ≤ (restrictConst s * ‖u‖) ^ 2 := by
    rw [WeightedSeq.norm_sq_eq, mul_pow, restrictConst_def,
      Real.sq_sqrt (mul_nonneg (by norm_num)
        (tsum_nonneg fun m ↦ Real.rpow_nonneg (modeBracket_pos m).le _))]
    have hsum_k : latticeSpacing N *
          ∑ k : LatticeIdx N,
            sobolevWeight (2 * s) (2 * σ) k.1 * ((restrictFn N s σ hs hσ u).coeff k) ^ 2 =
        ∑ k : LatticeIdx N,
          (sobolevWeight s σ k.1 *
            (Real.sqrt (latticeSpacing N) * |(restrictFn N s σ hs hσ u).coeff k|)) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hw : sobolevWeight (2 * s) (2 * σ) k.1 = sobolevWeight s σ k.1 ^ 2 := by
        rw [two_mul s, two_mul σ, sobolevWeight_add, sq]
      rw [hw, mul_pow, mul_pow, Real.sq_sqrt (latticeSpacing_pos N).le, sq_abs]
      ring
    rw [hsum_k]
    let href_equiv : LatticeIdx N ≃ LatticeIdx N :=
      { toFun := reflectIdx N
        invFun := reflectIdx N
        left_inv := reflectIdx_reflectIdx N
        right_inv := reflectIdx_reflectIdx N }
    have htotal : (∑ k : LatticeIdx N, ∑' m : ℤ, b k m ^ 2) = ‖u‖ ^ 2 := by
      have hb_prod : Summable fun km : LatticeIdx N × ℤ ↦ b km.1 km.2 ^ 2 :=
        hv_sq_sum.comp_injective e.injective
      calc (∑ k : LatticeIdx N, ∑' m : ℤ, b k m ^ 2)
          = ∑' k : LatticeIdx N, ∑' m : ℤ, b k m ^ 2 := (tsum_fintype _).symm
        _ = ∑' p : LatticeIdx N × ℤ, b p.1 p.2 ^ 2 := (hb_prod.tsum_prod' hb2).symm
        _ = ∑' n : ℤ, (analyticWeight s σ n * ‖v.coeff n‖) ^ 2 :=
            e.tsum_eq fun n ↦ (analyticWeight s σ n * ‖v.coeff n‖) ^ 2
        _ = ‖v‖ ^ 2 := (AnalyticCircleSobolev.hasSum_sq_weight_mul_norm_coeff v).tsum_eq
        _ = ‖u‖ ^ 2 := by rw [hv_norm]
    calc ∑ k : LatticeIdx N,
          (sobolevWeight s σ k.1 *
            (Real.sqrt (latticeSpacing N) * |(restrictFn N s σ hs hσ u).coeff k|)) ^ 2
        ≤ ∑ k : LatticeIdx N,
            ((sobolevWeight s σ k.1 * ∑' m, |(v.coeff (k.1 + M * m)).re|) +
             (sobolevWeight s σ (reflectIdx N k).1 *
               ∑' m, |(v.coeff ((reflectIdx N k).1 + M * m)).re|)) ^ 2 := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          have h1 := mul_le_mul_of_nonneg_left (hcoeff_bound k) (sobolevWeight_pos s σ k.1).le
          rw [mul_add] at h1
          have h1' : sobolevWeight s σ k.1 *
                (Real.sqrt (latticeSpacing N) * |(restrictFn N s σ hs hσ u).coeff k|) ≤
              sobolevWeight s σ k.1 * ∑' m, |(v.coeff (k.1 + M * m)).re| +
                sobolevWeight s σ (reflectIdx N k).1 *
                  ∑' m, |(v.coeff ((reflectIdx N k).1 + M * m)).re| := by
            simpa only [hweight_ref k] using h1
          exact pow_le_pow_left₀
            (mul_nonneg (sobolevWeight_pos s σ k.1).le (by positivity)) h1' 2
      _ ≤ ∑ k : LatticeIdx N,
            2 * ((sobolevWeight s σ k.1 * ∑' m, |(v.coeff (k.1 + M * m)).re|) ^ 2 +
                 (sobolevWeight s σ (reflectIdx N k).1 *
                   ∑' m, |(v.coeff ((reflectIdx N k).1 + M * m)).re|) ^ 2) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          have hsq0 : 0 ≤ ((sobolevWeight s σ k.1 * ∑' m, |(v.coeff (k.1 + M * m)).re|) -
              (sobolevWeight s σ (reflectIdx N k).1 *
                ∑' m, |(v.coeff ((reflectIdx N k).1 + M * m)).re|)) ^ 2 := sq_nonneg _
          linarith
      _ ≤ ∑ k : LatticeIdx N,
            2 * ((∑' m, modeBracket m ^ (-(2 * s))) * (∑' m, b k m ^ 2) +
                 (∑' m, modeBracket m ^ (-(2 * s))) * (∑' m, b (reflectIdx N k) m ^ 2)) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          gcongr
          · exact hbound_k' k
          · exact hbound_k' (reflectIdx N k)
      _ = 4 * (∑' m, modeBracket m ^ (-(2 * s))) *
            (∑ k : LatticeIdx N, ∑' m, b k m ^ 2) := by
          simp_rw [mul_add, Finset.sum_add_distrib]
          have href_sum : (∑ k : LatticeIdx N,
                2 * ((∑' m, modeBracket m ^ (-(2 * s))) * (∑' m, b (reflectIdx N k) m ^ 2))) =
              ∑ k : LatticeIdx N,
                2 * ((∑' m, modeBracket m ^ (-(2 * s))) * (∑' m, b k m ^ 2)) :=
            Equiv.sum_comp href_equiv
              fun k ↦ 2 * ((∑' m, modeBracket m ^ (-(2 * s))) * (∑' m, b k m ^ 2))
          rw [href_sum, ← two_mul, ← Finset.mul_sum, ← Finset.mul_sum]
          ring
      _ = 4 * (∑' m, modeBracket m ^ (-(2 * s))) * ‖u‖ ^ 2 := by rw [htotal]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _)
    (mul_nonneg (restrictConst_pos hs).le (norm_nonneg _)) two_ne_zero).1 hsq

/-- Left-inverse identity `(R ∘ I)(q) = q` for `s > 1/2`, `σ ≥ 0`. -/
@[simp]
theorem restrictFn_interpSeq (N : ℕ) {s σ : ℝ} (hs : 1 / 2 < s) (hσ : 0 ≤ σ)
    (q : WeightedSeq N s σ) :
    restrictFn N s σ hs hσ (interpSeq N s σ q) = q := by
  rw [restrictFn_def]
  have hfun : (fun j : LatticeIdx N ↦
        ((Real.sqrt (2 * Real.pi) : ℂ)⁻¹ *
          evalAnalytic hs hσ (interpSeq N s σ q) (latticeSpacing N * j.1)).re) =
      toSiteSeq q := funext (evalAnalytic_interpSeq N hs hσ q)
  rw [hfun, ofSiteSeq_toSiteSeq]

/-- Norm comparison `‖q‖_{s,σ} ≤ C₆(s) ‖I q‖_{s,σ}` on `WeightedSeq N s σ`. -/
theorem norm_le_restrictConst_mul_norm_interpSeq (N : ℕ) {s σ : ℝ} (hs : 1 / 2 < s) (hσ : 0 ≤ σ)
    (q : WeightedSeq N s σ) :
    ‖q‖ ≤ restrictConst s * ‖interpSeq N s σ q‖ := by
  calc ‖q‖ = ‖restrictFn N s σ hs hσ (interpSeq N s σ q)‖ := by rw [restrictFn_interpSeq]
    _ ≤ restrictConst s * ‖interpSeq N s σ q‖ := norm_restrictFn_le N hs hσ _

/-! ### Skew-symmetry, oddness compatibility, and operator bound transfer -/

/-- Discrete skew-symmetry `q_{-j} = -q_j` is equivalent to vanishing of all non-positive Fourier
modes `k ≤ 0`. -/
theorem toSiteSeq_reflectIdx_eq_neg_iff (N : ℕ) {s σ : ℝ} (q : WeightedSeq N s σ) :
    (∀ j : LatticeIdx N, toSiteSeq q (reflectIdx N j) = -toSiteSeq q j) ↔
      ∀ k : LatticeIdx N, k.1 ≤ 0 → q.coeff k = 0 := by
  constructor
  · intro hskew k hk
    have hcoeff : q.coeff k = ∑ j : LatticeIdx N, toSiteSeq q j * fourierBasisPBC N k j := by
      conv_lhs => rw [← ofSiteSeq_toSiteSeq q, ofSiteSeq_coeff]
    let e : LatticeIdx N ≃ LatticeIdx N :=
      { toFun := reflectIdx N
        invFun := reflectIdx N
        left_inv := reflectIdx_reflectIdx N
        right_inv := reflectIdx_reflectIdx N }
    have hneg : q.coeff k = -q.coeff k := by
      calc q.coeff k
          = ∑ j : LatticeIdx N, toSiteSeq q (e j) * fourierBasisPBC N k (e j) := by
            rw [hcoeff]
            exact (Equiv.sum_comp e fun j ↦ toSiteSeq q j * fourierBasisPBC N k j).symm
        _ = ∑ j : LatticeIdx N, -(toSiteSeq q j * fourierBasisPBC N k j) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            dsimp [e]
            rw [hskew j, fourierBasisPBC_reflectIdx, ite_eq_right (by omega), neg_mul]
        _ = -q.coeff k := by rw [Finset.sum_neg_distrib, ← hcoeff]
    linarith
  · intro hzero j
    rw [toSiteSeq_def, toSiteSeq_def, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk1 : 1 ≤ k.1
    · rw [fourierBasisPBC_reflectIdx, ite_eq_left hk1, mul_neg]
    · rw [hzero k (by omega), zero_mul, zero_mul, neg_zero]

/-- For skew-symmetric sequences `q_{-j} = -q_j`, the interpolation operator `I` is
norm-preserving: `‖I q‖_{s,σ} = ‖q‖_{s,σ}`. -/
theorem norm_interpSeq_eq_of_skew (N : ℕ) (s σ : ℝ) {q : WeightedSeq N s σ}
    (hq : ∀ j : LatticeIdx N, toSiteSeq q (reflectIdx N j) = -toSiteSeq q j) :
    ‖interpSeq N s σ q‖ = ‖q‖ :=
  norm_interpSeq_eq N s σ
    ((toSiteSeq_reflectIdx_eq_neg_iff N q).1 hq ⟨-(N : ℤ) - 1, by omega⟩ (by simp))

/-- The continuous interpolation `I q` is real-valued at every point of `ℝ`. -/
@[simp]
theorem evalAnalytic_interpSeq_im (N : ℕ) {s σ : ℝ} (hs : 1 / 2 < s) (hσ : 0 ≤ σ)
    (q : WeightedSeq N s σ) (x : ℝ) :
    (evalAnalytic hs hσ (interpSeq N s σ q) x).im = 0 := by
  let w : AnalyticCircleSobolev s σ := ⟨interpCoeff N q, interpCoeff_memℓp N s σ q⟩
  have heq : (Real.sqrt (2 * Real.pi) : ℂ)⁻¹ * evalAnalytic hs hσ (interpSeq N s σ q) x =
      ∑' k : ℤ, w.coeff k * (realTrigBasis k x : ℂ) := by
    rw [interpSeq_apply]
    exact evalAnalytic_trigToExpCoeff hs hσ w x
  have him0 :
      ((Real.sqrt (2 * Real.pi) : ℂ)⁻¹ * evalAnalytic hs hσ (interpSeq N s σ q) x).im = 0 := by
    rw [heq, Complex.im_tsum (summable_coeff_mul_realTrigBasis hs hσ w x)]
    convert tsum_zero with k
    have hcoeff_im : (w.coeff k).im = 0 := by
      dsimp [w, interpCoeff]
      split_ifs <;> simp [← Complex.ofReal_mul]
    simp [Complex.mul_im, hcoeff_im]
  have hpos : (Real.sqrt (2 * Real.pi))⁻¹ ≠ 0 :=
    inv_ne_zero (Real.sqrt_pos.2 (by positivity)).ne'
  rw [← Complex.ofReal_inv, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, add_zero] at him0
  exact (mul_eq_zero.1 him0).resolve_left hpos

/-- The interpolated function `I q` belongs to `IsOddAnalytic` if and only if all non-positive
discrete Fourier modes of `q` vanish. -/
theorem isOddAnalytic_interpSeq_iff (N : ℕ) (s σ : ℝ) (q : WeightedSeq N s σ) :
    IsOddAnalytic (interpSeq N s σ q) ↔ ∀ k : LatticeIdx N, k.1 ≤ 0 → q.coeff k = 0 := by
  rw [interpSeq_apply, isOddAnalytic_trigToExpCoeff_iff]
  constructor
  · intro h k hk
    have h0 : interpCoeff N q k.1 = 0 := h k.1 hk
    by_cases hmem : -(N : ℤ) ≤ k.1
    · rw [interpCoeff_of_mem N q k hmem, mul_eq_zero] at h0
      have hne : (Real.sqrt (latticeSpacing N) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (latticeSpacing_pos N)).ne'
      exact Complex.ofReal_eq_zero.1 (h0.resolve_left hne)
    · have hk2 := k.2
      have hbot : k.1 = -(N : ℤ) - 1 := by omega
      rw [interpCoeff_of_bot N q k hbot, mul_eq_zero] at h0
      have hne : (Real.sqrt (latticeSpacing N / 2) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (half_pos (latticeSpacing_pos N))).ne'
      exact Complex.ofReal_eq_zero.1 (h0.resolve_left hne)
  · intro h k hk
    dsimp [interpCoeff]
    split_ifs with h1 h2
    · rw [h ⟨k, by omega⟩ hk, Complex.ofReal_zero, mul_zero]
    · rw [h ⟨-(N : ℤ) - 1, by omega⟩ (by simp), Complex.ofReal_zero, mul_zero]
    · rfl

/-- Interpolating a sequence supported on positive sine modes produces an odd function in
`AnalyticCircleSobolev`. -/
theorem isOddAnalytic_interpSeq (N : ℕ) (s σ : ℝ) {q : WeightedSeq N s σ}
    (hq : ∀ k : LatticeIdx N, k.1 ≤ 0 → q.coeff k = 0) :
    IsOddAnalytic (interpSeq N s σ q) :=
  (isOddAnalytic_interpSeq_iff N s σ q).2 hq

/-- Interpolating a skew-symmetric sequence `q_{-j} = -q_j` produces an odd function in
`AnalyticCircleSobolev`. -/
theorem isOddAnalytic_interpSeq_of_skew (N : ℕ) (s σ : ℝ) {q : WeightedSeq N s σ}
    (hq : ∀ j : LatticeIdx N, toSiteSeq q (reflectIdx N j) = -toSiteSeq q j) :
    IsOddAnalytic (interpSeq N s σ q) :=
  isOddAnalytic_interpSeq N s σ ((toSiteSeq_reflectIdx_eq_neg_iff N q).1 hq)

/-- Restricting an odd function produces a skew-symmetric lattice sequence. -/
theorem toSiteSeq_restrictFn_reflectIdx (N : ℕ) {s σ : ℝ} (hs : 1 / 2 < s) (hσ : 0 ≤ σ)
    {u : AnalyticCircleSobolev s σ} (hu : IsOddAnalytic u) (j : LatticeIdx N) :
    toSiteSeq (restrictFn N s σ hs hσ u) (reflectIdx N j) =
      -toSiteSeq (restrictFn N s σ hs hσ u) j := by
  rw [toSiteSeq_restrictFn, toSiteSeq_restrictFn]
  by_cases hj : j.1 = -(N : ℤ) - 1
  · rw [reflectIdx_of_eq hj]
    have harg : latticeSpacing N * j.1 = ((-1 : ℤ) : ℝ) * Real.pi := by
      rw [hj, latticeSpacing_def]
      have hN1 : ((N : ℝ) + 1) ≠ 0 := by positivity
      push_cast
      field_simp
      ring
    rw [harg, evalAnalytic_int_mul_pi_of_isOdd hs hσ hu (-1), mul_zero, Complex.zero_re, neg_zero]
  · rw [reflectIdx_of_ne hj]
    simp only [Int.cast_neg, mul_neg]
    rw [(isOddAnalytic_iff_evalAnalytic_neg hs hσ u).1 hu, mul_neg, Complex.neg_re]

/-- Restricting an odd function annihilates all non-positive discrete Fourier modes `k ≤ 0`. -/
theorem coeff_restrictFn_eq_zero_of_isOdd (N : ℕ) {s σ : ℝ} (hs : 1 / 2 < s) (hσ : 0 ≤ σ)
    {u : AnalyticCircleSobolev s σ} (hu : IsOddAnalytic u)
    {k : LatticeIdx N} (hk : k.1 ≤ 0) :
    (restrictFn N s σ hs hσ u).coeff k = 0 :=
  (toSiteSeq_reflectIdx_eq_neg_iff N (restrictFn N s σ hs hσ u)).1
    (toSiteSeq_restrictFn_reflectIdx N hs hσ hu) k hk

private theorem norm_single_zero_one (s σ : ℝ) :
    ‖AnalyticCircleSobolev.single (s := s) (σ := σ) 0 1‖ = 1 := by
  refine (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).1 ?_
  rw [AnalyticCircleSobolev.norm_sq_eq, tsum_eq_single 0]
  · simp [analyticWeight_def]
  · intro k hk; simp [hk]

/-- Transfer of homogeneous degree-`m` bounds from a continuous operator `T_c` on
`AnalyticCircleSobolev s σ` to the discrete operator `q ↦ R (T_c (I q))` on `WeightedSeq N s σ`. -/
theorem norm_le_of_interp_restrict (N : ℕ) {s σ : ℝ} (hs : 1 / 2 < s) (hσ : 0 ≤ σ)
    {T_c : AnalyticCircleSobolev s σ → AnalyticCircleSobolev s σ} {M : ℝ} {m : ℕ}
    (hT : ∀ u : AnalyticCircleSobolev s σ, ‖T_c u‖ ≤ M * ‖u‖ ^ m)
    (q : WeightedSeq N s σ) :
    ‖restrictFn N s σ hs hσ (T_c (interpSeq N s σ q))‖ ≤ restrictConst s * M * ‖q‖ ^ m := by
  have hM : 0 ≤ M := by
    have h1 := hT (AnalyticCircleSobolev.single 0 1)
    rw [norm_single_zero_one, one_pow, mul_one] at h1
    exact (norm_nonneg _).trans h1
  calc ‖restrictFn N s σ hs hσ (T_c (interpSeq N s σ q))‖
      ≤ restrictConst s * ‖T_c (interpSeq N s σ q)‖ := norm_restrictFn_le N hs hσ _
    _ ≤ restrictConst s * (M * ‖interpSeq N s σ q‖ ^ m) :=
        mul_le_mul_of_nonneg_left (hT _) (restrictConst_pos hs).le
    _ ≤ restrictConst s * (M * ‖q‖ ^ m) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) (norm_interpSeq_le N s σ q) m) hM)
        (restrictConst_pos hs).le
    _ = restrictConst s * M * ‖q‖ ^ m := by ring

end Papers.arxiv_0802_2211
