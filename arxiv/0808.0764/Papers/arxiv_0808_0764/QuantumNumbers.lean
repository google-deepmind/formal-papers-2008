module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Scott Morrison, Emily Peters, Noah Snyder,
   "Skein theory for the D_{2n} planar algebras", arXiv:0808.0764 (v4),
   https://arxiv.org/abs/0808.0764. Original paper copyright (c) 2008 the authors, licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
public import TauCeti.QuantumGroups.QuantumInteger.Real
public import TauCeti.QuantumGroups.QuantumInteger.Basic

import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Quantum Numbers and Roots of Unity for the $D_{2n}$ Planar Algebra

This module formalizes Definition 2.1 (quantum numbers `[m]_q`) and the root-of-unity
identities at `q = exp (π i / (4n - 2))` used throughout Sections 2 to 4 of
Morrison, Peters, and Snyder, *Skein theory for the $D_{2n}$ planar algebras*
(`arXiv:0808.0764v4`).

## Main definitions

* `Papers.arxiv_0808_0764.d2nQ`: `q = exp (π i / (4n - 2))`.
* `Papers.arxiv_0808_0764.d2nHalfQ`: `q^{1/2} = exp (π i / (2 * (4n - 2)))`.
* `Papers.arxiv_0808_0764.d2nA`: the Kauffman parameter `A = i * q^{1/2} : ℂˣ`
  whose loop value `-(A^2 + A^{-2})` equals `q + q^{-1} = 2 cos (π / (4n - 2))`.
* `Papers.arxiv_0808_0764.d2nDeltaReal`, `Papers.arxiv_0808_0764.d2nDelta`: the loop
  parameter `δ = 2 cos (π / (4n - 2))` in `ℝ` and `ℂ`.
* `Papers.arxiv_0808_0764.qNumReal`, `Papers.arxiv_0808_0764.qNum`: the quantum
  numbers `[m]_q` via `TauCeti.qInt`.

## Main results

* `qNum_eq_div`: `[m]_q = (q^m - q^{-m}) / (q - q^{-1})` (Definition 2.1).
* `qNumReal_pos`: `[m]_q > 0` for `1 ≤ m ≤ 4n - 3`.
* `qNum_symm`: `[4n - 2 - m]_q = [m]_q` for `m ≤ 4n - 2`.
* `qNum_top_zero`, `qNum_top_one`, `qNum_top_two`: `[4n - 2]_q = 0`,
  `[4n - 3]_q = 1`, and `[4n - 4]_q = [2]_q`.
* `qNum_middle_ratio`: `[2n - 1]_q / [2n - 2]_q = 2 / [2]_q`.
* `d2nA_twist_pos`, `d2nA_pow_4n_sub_2`: Kauffman crossing twist factors.
-/

public section

namespace Papers.arxiv_0808_0764

open Complex Real

/-- The root of unity `q = exp (π i / (4n - 2))` from Definition 1.1 (`def:pa`). -/
noncomputable def d2nQ (n : ℕ) : ℂ :=
  Complex.exp (Real.pi * Complex.I / ((4 * n - 2 : ℕ) : ℂ))

/-- The square root `q^{1/2} = exp (π i / (2 (4n - 2)))`. -/
noncomputable def d2nHalfQ (n : ℕ) : ℂ :=
  Complex.exp (Real.pi * Complex.I / (2 * ((4 * n - 2 : ℕ) : ℂ)))

/-- The Kauffman bracket parameter `A = i * q^{1/2}` as a unit of `ℂ`.
With this parameter, `-(A^2 + A^{-2}) = q + q^{-1} = 2 cos (π / (4n - 2))` and the
Kauffman crossing `A • id + A^{-1} • e` equals `i q^{1/2} • id - i q^{-1/2} • e`. -/
noncomputable def d2nA (n : ℕ) : ℂˣ :=
  Units.mk0 (Complex.I * d2nHalfQ n) (mul_ne_zero Complex.I_ne_zero (Complex.exp_ne_zero _))

/-- The real loop parameter `δ = 2 cos (π / (4n - 2))`. -/
noncomputable def d2nDeltaReal (n : ℕ) : ℝ :=
  2 * Real.cos (Real.pi / ((4 * n - 2 : ℕ) : ℝ))

/-- The complex loop parameter `δ = 2 cos (π / (4n - 2))`. -/
noncomputable def d2nDelta (n : ℕ) : ℂ :=
  (d2nDeltaReal n : ℂ)

/-- Real quantum number `[m]_q` at `δ = 2 cos (π / (4n - 2))` (Definition 2.1). -/
noncomputable def qNumReal (n m : ℕ) : ℝ :=
  TauCeti.qInt ℝ (d2nDeltaReal n) m

/-- Complex quantum number `[m]_q` at `δ = 2 cos (π / (4n - 2))` (Definition 2.1). -/
noncomputable def qNum (n m : ℕ) : ℂ :=
  TauCeti.qInt ℂ (d2nDelta n) m

lemma qNum_def (n m : ℕ) : qNum n m = TauCeti.qInt ℂ (d2nDelta n) m := by rfl

lemma qNum_zero (n : ℕ) : qNum n 0 = 0 := by
  rw [qNum_def, TauCeti.qInt_zero]

lemma qNum_one (n : ℕ) : qNum n 1 = 1 := by
  rw [qNum_def, TauCeti.qInt_one]

lemma qNum_two (n : ℕ) : qNum n 2 = d2nDelta n := by
  rw [qNum_def, TauCeti.qInt_two]

lemma d2nA_coe (n : ℕ) : (d2nA n : ℂ) = Complex.I * d2nHalfQ n := by
  simp [d2nA]

lemma d2nQ_ne_zero (n : ℕ) : d2nQ n ≠ 0 := Complex.exp_ne_zero _

lemma d2nHalfQ_ne_zero (n : ℕ) : d2nHalfQ n ≠ 0 := Complex.exp_ne_zero _

lemma d2nHalfQ_sq (n : ℕ) : d2nHalfQ n ^ 2 = d2nQ n := by
  unfold d2nHalfQ d2nQ
  rw [sq, ← Complex.exp_add]
  congr 1
  ring

lemma d2nA_sq (n : ℕ) : ((d2nA n : ℂ) ^ 2) = -d2nQ n := by
  rw [d2nA_coe, mul_pow, Complex.I_sq, d2nHalfQ_sq, neg_one_mul]

lemma d2nA_inv_coe (n : ℕ) : ((d2nA n)⁻¹ : ℂˣ) = -Complex.I * (d2nHalfQ n)⁻¹ := by
  apply mul_left_cancel₀ (d2nA n).ne_zero
  rw [Units.mul_inv]
  symm
  rw [d2nA_coe]
  have hq : d2nHalfQ n ≠ 0 := d2nHalfQ_ne_zero n
  calc
    Complex.I * d2nHalfQ n * (-Complex.I * (d2nHalfQ n)⁻¹)
        = (-(Complex.I ^ 2)) * (d2nHalfQ n * (d2nHalfQ n)⁻¹) := by ring
    _ = 1 := by rw [Complex.I_sq, neg_neg, mul_inv_cancel₀ hq, mul_one]

lemma d2nQ_inv (n : ℕ) :
    (d2nQ n)⁻¹ = Complex.exp (-(Real.pi * Complex.I / ((4 * n - 2 : ℕ) : ℂ))) := by
  rw [d2nQ, Complex.exp_neg]

lemma d2nQ_add_inv (n : ℕ) : d2nQ n + (d2nQ n)⁻¹ = d2nDelta n := by
  rw [d2nQ_inv, d2nQ, d2nDelta, d2nDeltaReal]
  rw [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_cos, Complex.cos]
  have harg : ((Real.pi / ((4 * n - 2 : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I =
      Real.pi * Complex.I / ((4 * n - 2 : ℕ) : ℂ) := by
    push_cast
    ring
  rw [neg_mul, harg]
  ring

lemma neg_d2nA_sq_add_inv (n : ℕ) :
    -(((d2nA n : ℂ) ^ 2) + ((d2nA n : ℂ) ^ 2)⁻¹) = d2nDelta n := by
  rw [d2nA_sq, inv_neg, ← neg_add, neg_neg, d2nQ_add_inv]

lemma d2nQ_pow_two_mul_sub_one {n : ℕ} (hn : 1 ≤ n) :
    d2nQ n ^ (2 * n - 1) = Complex.I := by
  rw [d2nQ, ← Complex.exp_nat_mul]
  have h42 : (4 * n - 2 : ℕ) = 2 * (2 * n - 1) := by omega
  have hne : ((2 * n - 1 : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast (show 2 * n - 1 ≠ 0 by omega)
  have harg : ((2 * n - 1 : ℕ) : ℂ) * (Real.pi * Complex.I / ((4 * n - 2 : ℕ) : ℂ)) =
      Real.pi / 2 * Complex.I := by
    rw [h42]
    push_cast
    field_simp [hne]
  rw [harg, Complex.exp_pi_div_two_mul_I]

lemma d2nQ_pow_four_mul_sub_two {n : ℕ} (hn : 1 ≤ n) :
    d2nQ n ^ (4 * n - 2) = -1 := by
  have h42 : 4 * n - 2 = (2 * n - 1) * 2 := by omega
  rw [h42, pow_mul, d2nQ_pow_two_mul_sub_one hn, Complex.I_sq]

lemma d2nQ_sub_inv_ne_zero {n : ℕ} (hn : 2 ≤ n) : d2nQ n - (d2nQ n)⁻¹ ≠ 0 := by
  rw [d2nQ_inv, d2nQ]
  have hsin : (Real.sin (Real.pi / ((4 * n - 2 : ℕ) : ℝ)) : ℂ) =
      (Complex.exp (-(Real.pi * Complex.I / ((4 * n - 2 : ℕ) : ℂ))) -
        Complex.exp (Real.pi * Complex.I / ((4 * n - 2 : ℕ) : ℂ))) * Complex.I / 2 := by
    rw [Complex.ofReal_sin, Complex.sin]
    have harg : ((Real.pi / ((4 * n - 2 : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I =
        Real.pi * Complex.I / ((4 * n - 2 : ℕ) : ℂ) := by
      push_cast
      ring
    rw [neg_mul, harg]
  have hpos : 0 < Real.sin (Real.pi / ((4 * n - 2 : ℕ) : ℝ)) := by
    apply Real.sin_pos_of_pos_of_lt_pi
    · have h42 : (0 : ℝ) < ((4 * n - 2 : ℕ) : ℝ) := by
        exact_mod_cast (show 0 < 4 * n - 2 by omega)
      exact div_pos Real.pi_pos h42
    · have hgt : (1 : ℝ) < ((4 * n - 2 : ℕ) : ℝ) := by
        exact_mod_cast (show 1 < 4 * n - 2 by omega)
      exact div_lt_self Real.pi_pos hgt
  intro hzero
  have hzero' : Complex.exp (-(Real.pi * Complex.I / ((4 * n - 2 : ℕ) : ℂ))) -
      Complex.exp (Real.pi * Complex.I / ((4 * n - 2 : ℕ) : ℂ)) = 0 := by
    linear_combination -hzero
  rw [hzero', zero_mul, zero_div] at hsin
  have hre : Real.sin (Real.pi / ((4 * n - 2 : ℕ) : ℝ)) = 0 := by
    exact_mod_cast hsin
  linarith

lemma qNum_eq_ofReal (n m : ℕ) : qNum n m = (qNumReal n m : ℂ) := by
  unfold qNum qNumReal d2nDelta
  exact (RingHom.map_qInt (Complex.ofRealHom) (d2nDeltaReal n) m).symm

lemma star_d2nDelta (n : ℕ) : star (d2nDelta n) = d2nDelta n := by
  simp [d2nDelta]

lemma star_qNum (n m : ℕ) : star (qNum n m) = qNum n m := by
  rw [qNum_eq_ofReal]
  simp

/-- Definition 2.1: `[m]_q = (q^m - q^{-m}) / (q - q^{-1})` at `q = exp (π i / (4n - 2))`. -/
theorem qNum_eq_div {n : ℕ} (hn : 2 ≤ n) (m : ℕ) :
    qNum n m = (d2nQ n ^ m - (d2nQ n)⁻¹ ^ m) / (d2nQ n - (d2nQ n)⁻¹) := by
  have hsub : d2nQ n - (d2nQ n)⁻¹ ≠ 0 := d2nQ_sub_inv_ne_zero hn
  have hq : d2nQ n ≠ 0 := d2nQ_ne_zero n
  induction m using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 => simp [qNum]
    | 1 =>
      simp only [qNum, TauCeti.qInt_one, pow_one]
      exact (div_self hsub).symm
    | r + 2 =>
      rw [qNum, TauCeti.qInt_add_two]
      -- the `qInt` recursion step in terms of `d2nDelta` and `qNum`
      change d2nDelta n * qNum n (r + 1) - qNum n r = _
      rw [ih (r + 1) (by omega), ih r (by omega), ← d2nQ_add_inv, eq_div_iff hsub]
      have hmul : d2nQ n * (d2nQ n)⁻¹ = 1 := mul_inv_cancel₀ hq
      calc
        ((d2nQ n + (d2nQ n)⁻¹) *
            ((d2nQ n ^ (r + 1) - (d2nQ n)⁻¹ ^ (r + 1)) / (d2nQ n - (d2nQ n)⁻¹)) -
            (d2nQ n ^ r - (d2nQ n)⁻¹ ^ r) / (d2nQ n - (d2nQ n)⁻¹)) *
            (d2nQ n - (d2nQ n)⁻¹)
            = (d2nQ n + (d2nQ n)⁻¹) * (d2nQ n ^ (r + 1) - (d2nQ n)⁻¹ ^ (r + 1)) -
                (d2nQ n ^ r - (d2nQ n)⁻¹ ^ r) := by
              rw [sub_mul, mul_assoc, div_mul_cancel₀ _ hsub, div_mul_cancel₀ _ hsub]
        _ = d2nQ n ^ (r + 2) - (d2nQ n)⁻¹ ^ (r + 2) +
              (d2nQ n * (d2nQ n)⁻¹ - 1) * (d2nQ n ^ r - (d2nQ n)⁻¹ ^ r) := by
              simp only [pow_succ]
              ring
        _ = d2nQ n ^ (r + 2) - (d2nQ n)⁻¹ ^ (r + 2) := by
              rw [hmul, sub_self, zero_mul, add_zero]

/-- Sine ratio formula for real quantum numbers at `δ = 2 cos (π / (4n - 2))`. -/
theorem qNumReal_eq_sin_div {n : ℕ} (hn : 2 ≤ n) (m : ℕ) :
    qNumReal n m =
      Real.sin ((m : ℝ) * (Real.pi / ((4 * n - 2 : ℕ) : ℝ))) /
        Real.sin (Real.pi / ((4 * n - 2 : ℕ) : ℝ)) := by
  unfold qNumReal d2nDeltaReal
  apply TauCeti.qInt_two_mul_cos
  apply ne_of_gt
  apply Real.sin_pos_of_pos_of_lt_pi
  · have h42 : (0 : ℝ) < ((4 * n - 2 : ℕ) : ℝ) := by
      exact_mod_cast (show 0 < 4 * n - 2 by omega)
    exact div_pos Real.pi_pos h42
  · have hgt : (1 : ℝ) < ((4 * n - 2 : ℕ) : ℝ) := by
      exact_mod_cast (show 1 < 4 * n - 2 by omega)
    exact div_lt_self Real.pi_pos hgt

/-- For `1 ≤ m ≤ 4n - 3`, the real quantum number `[m]_q` is strictly positive. -/
theorem qNumReal_pos {n m : ℕ} (hm1 : 1 ≤ m) (hm2 : m ≤ 4 * n - 3) :
    0 < qNumReal n m := by
  unfold qNumReal d2nDeltaReal
  exact TauCeti.qInt_two_mul_cos_pi_div_pos (by omega) (by omega)

/-- For `1 ≤ m ≤ 4n - 3`, the complex quantum number `[m]_q` is nonzero (hence a unit). -/
theorem qNum_ne_zero {n m : ℕ} (hm1 : 1 ≤ m) (hm2 : m ≤ 4 * n - 3) :
    qNum n m ≠ 0 := by
  rw [qNum_eq_ofReal]
  exact_mod_cast (ne_of_gt (qNumReal_pos hm1 hm2))

theorem isUnit_qNum {n m : ℕ} (hm1 : 1 ≤ m) (hm2 : m ≤ 4 * n - 3) :
    IsUnit (qNum n m) :=
  isUnit_iff_ne_zero.mpr (qNum_ne_zero hm1 hm2)

theorem isUnit_qNum_Icc {n k : ℕ} (hk : k ≤ 4 * n - 3) :
    ∀ m ∈ Finset.Icc 1 k, IsUnit (qNum n m) := fun _ hm ↦
  isUnit_qNum (Finset.mem_Icc.mp hm).left (le_trans (Finset.mem_Icc.mp hm).right hk)

/-- `[4n - 2]_q = 0` at `q = exp (π i / (4n - 2))`. -/
theorem qNumReal_top_zero {n : ℕ} (hn : 1 ≤ n) : qNumReal n (4 * n - 2) = 0 := by
  unfold qNumReal d2nDeltaReal
  exact TauCeti.qInt_two_mul_cos_pi_div_eq_zero (by omega)

theorem qNum_top_zero {n : ℕ} (hn : 1 ≤ n) : qNum n (4 * n - 2) = 0 := by
  rw [qNum_eq_ofReal, qNumReal_top_zero hn, Complex.ofReal_zero]

/-- Symmetry identity `[4n - 2 - m]_q = [m]_q` from Section 2.3 (`sec:special-TL`). -/
theorem qNumReal_symm {n m : ℕ} (hn : 2 ≤ n) (hm : m ≤ 4 * n - 2) :
    qNumReal n (4 * n - 2 - m) = qNumReal n m := by
  rw [qNumReal_eq_sin_div hn, qNumReal_eq_sin_div hn]
  congr 1
  have hne : ((4 * n - 2 : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (show 4 * n - 2 ≠ 0 by omega)
  have hsub : ((4 * n - 2 - m : ℕ) : ℝ) * (Real.pi / ((4 * n - 2 : ℕ) : ℝ)) =
      Real.pi - (m : ℝ) * (Real.pi / ((4 * n - 2 : ℕ) : ℝ)) := by
    rw [Nat.cast_sub hm]
    field_simp [hne]
  rw [hsub, Real.sin_pi_sub]

theorem qNum_symm {n m : ℕ} (hn : 2 ≤ n) (hm : m ≤ 4 * n - 2) :
    qNum n (4 * n - 2 - m) = qNum n m := by
  rw [qNum_eq_ofReal, qNum_eq_ofReal, qNumReal_symm hn hm]

/-- `[4n - 3]_q = 1`. -/
theorem qNum_top_one {n : ℕ} (hn : 2 ≤ n) : qNum n (4 * n - 3) = 1 := by
  have h := qNum_symm (m := 1) hn (by omega)
  have heq : 4 * n - 2 - 1 = 4 * n - 3 := by omega
  rw [heq] at h
  simpa [qNum] using h

/-- `[4n - 4]_q = [2]_q = δ`. -/
theorem qNum_top_two {n : ℕ} (hn : 2 ≤ n) : qNum n (4 * n - 4) = d2nDelta n := by
  have h := qNum_symm (m := 2) hn (by omega)
  have heq : 4 * n - 2 - 2 = 4 * n - 4 := by omega
  rw [heq] at h
  simpa [qNum] using h

/-- Middle ratio identity `[2n - 1]_q / [2n - 2]_q = 2 / [2]_q` used in Lemma 4.13 (`LemmasB3`). -/
theorem qNum_middle_ratio {n : ℕ} (hn : 2 ≤ n) :
    qNum n (2 * n - 1) / qNum n (2 * n - 2) = 2 / d2nDelta n := by
  have hrec : qNum n (2 * n) = d2nDelta n * qNum n (2 * n - 1) - qNum n (2 * n - 2) := by
    have h1 : 2 * n = (2 * n - 2) + 2 := by omega
    have h2 : (2 * n - 2) + 1 = 2 * n - 1 := by omega
    conv_lhs => rw [h1]
    rw [qNum, TauCeti.qInt_add_two, h2]
    rfl
  have hsym : qNum n (2 * n) = qNum n (2 * n - 2) := by
    have h := qNum_symm (m := 2 * n - 2) hn (by omega)
    have heq : 4 * n - 2 - (2 * n - 2) = 2 * n := by omega
    rwa [heq] at h
  have hne1 : qNum n (2 * n - 2) ≠ 0 := qNum_ne_zero (by omega) (by omega)
  have hne2 : d2nDelta n ≠ 0 := by
    simpa [qNum] using qNum_ne_zero (n := n) (m := 2) (by omega) (by omega)
  rw [hsym] at hrec
  field_simp [hne1, hne2]
  linear_combination -hrec

/-- The positive Kauffman twist factor is `-(A^3) = i q^{3/2}` (Section 2.2). -/
theorem neg_d2nA_cube (n : ℕ) :
    -((d2nA n : ℂ) ^ 3) = Complex.I * d2nHalfQ n ^ 3 := by
  rw [d2nA_coe, mul_pow]
  have hI3 : Complex.I ^ 3 = -Complex.I := by
    rw [pow_succ, Complex.I_sq]
    ring
  rw [hI3]
  ring

/-- The negative Kauffman twist factor is `-(A^{-3}) = -i q^{-3/2}`. -/
theorem neg_d2nA_inv_cube (n : ℕ) :
    -(((d2nA n)⁻¹ : ℂˣ) : ℂ) ^ 3 = -Complex.I * (d2nHalfQ n)⁻¹ ^ 3 := by
  rw [d2nA_inv_coe, mul_pow]
  have hI3 : (-Complex.I) ^ 3 = Complex.I := by
    calc
      (-Complex.I) ^ 3 = -(Complex.I ^ 2 * Complex.I) := by ring
      _ = Complex.I := by rw [Complex.I_sq]; ring
  rw [hI3]
  ring

/-- Twist product for Theorem 3.2 (`pullover`) and Lemma 2.5 (`lem:f-twist`):
`(-A^3) * A^{4n - 5} = i`. -/
theorem d2nA_twist_over {n : ℕ} (hn : 2 ≤ n) :
    (-((d2nA n : ℂ) ^ 3)) * (d2nA n : ℂ) ^ (4 * n - 5) = Complex.I := by
  have hpow : (d2nA n : ℂ) ^ 3 * (d2nA n : ℂ) ^ (4 * n - 5) = (d2nA n : ℂ) ^ (4 * n - 2) := by
    rw [← pow_add]
    congr 1
    omega
  rw [neg_mul, hpow]
  have h42 : 4 * n - 2 = 2 * (2 * n - 1) := by omega
  rw [h42, pow_mul, d2nA_sq, neg_pow]
  have hodd : (-1 : ℂ) ^ (2 * n - 1) = -1 := by
    have h1 : 2 * n - 1 = 2 * (n - 1) + 1 := by omega
    rw [h1, pow_succ, pow_mul]
    norm_num
  rw [hodd, d2nQ_pow_two_mul_sub_one (by omega)]
  ring

/-- Twist product for Theorem 3.2 (`pullunder`): `(-A^{-3}) * A^{-(4n - 5)} = -i`. -/
theorem d2nA_twist_under {n : ℕ} (hn : 2 ≤ n) :
    (-(((d2nA n)⁻¹ : ℂˣ) : ℂ) ^ 3) * (((d2nA n)⁻¹ : ℂˣ) : ℂ) ^ (4 * n - 5) = -Complex.I := by
  have hprod : (-((d2nA n : ℂ) ^ 3) * (d2nA n : ℂ) ^ (4 * n - 5)) *
      ((-(((d2nA n)⁻¹ : ℂˣ) : ℂ) ^ 3) * (((d2nA n)⁻¹ : ℂˣ) : ℂ) ^ (4 * n - 5)) = 1 := by
    have h1 : (d2nA n : ℂ) ^ 3 * (((d2nA n)⁻¹ : ℂˣ) : ℂ) ^ 3 = 1 := by
      rw [← mul_pow, Units.mul_inv, one_pow]
    have h2 : (d2nA n : ℂ) ^ (4 * n - 5) * (((d2nA n)⁻¹ : ℂˣ) : ℂ) ^ (4 * n - 5) = 1 := by
      rw [← mul_pow, Units.mul_inv, one_pow]
    calc
      (-((d2nA n : ℂ) ^ 3) * (d2nA n : ℂ) ^ (4 * n - 5)) *
          ((-(((d2nA n)⁻¹ : ℂˣ) : ℂ) ^ 3) * (((d2nA n)⁻¹ : ℂˣ) : ℂ) ^ (4 * n - 5))
          = ((d2nA n : ℂ) ^ 3 * (((d2nA n)⁻¹ : ℂˣ) : ℂ) ^ 3) *
              ((d2nA n : ℂ) ^ (4 * n - 5) * (((d2nA n)⁻¹ : ℂˣ) : ℂ) ^ (4 * n - 5)) := by ring
      _ = 1 := by rw [h1, h2, mul_one]
  rw [d2nA_twist_over hn] at hprod
  calc
    (-(((d2nA n)⁻¹ : ℂˣ) : ℂ) ^ 3) * (((d2nA n)⁻¹ : ℂˣ) : ℂ) ^ (4 * n - 5)
        = (-Complex.I) * (Complex.I *
            ((-(((d2nA n)⁻¹ : ℂˣ) : ℂ) ^ 3) * (((d2nA n)⁻¹ : ℂˣ) : ℂ) ^ (4 * n - 5))) := by
          rw [← mul_assoc]
          have : (-Complex.I) * Complex.I = 1 := by
            rw [neg_mul, Complex.I_mul_I, neg_neg]
          rw [this, one_mul]
    _ = -Complex.I := by rw [hprod, mul_one]

/-- Full ribbon twist of `f^{(4n - 4)}` equals `1` (second part of Lemma 2.5, `lem:f-twist`). -/
theorem d2nA_full_twist_top {n : ℕ} (hn : 2 ≤ n) :
    (Complex.I : ℂ) ^ (4 * n - 4) = 1 := by
  have h4 : 4 * n - 4 = 4 * (n - 1) := by omega
  rw [h4, pow_mul]
  have hI4 : (Complex.I : ℂ) ^ 4 = 1 := by
    calc (Complex.I : ℂ) ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
    _ = (-1) ^ 2 := by rw [Complex.I_sq]
    _ = 1 := by norm_num
  rw [hI4, one_pow]

end Papers.arxiv_0808_0764
