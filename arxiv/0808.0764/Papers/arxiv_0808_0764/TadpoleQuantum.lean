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

public import Papers.arxiv_0808_0764.PlanarAlgebraTL
public import Papers.arxiv_0808_0764.SkeinTheory

import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Quantum Numbers and Jones-Wenzl Projections for $T_n$ (Appendix A)

This module formalizes the quantum-number identities at `q = exp (π i / (2n + 3))` (where
`k = 2n + 1` is the strand count of the generator `S` in Appendix A) and the Jones-Wenzl
projections `UnshadedPlanarAlgebra.tnJwPA P n m` in any unshaded planar algebra `P` with loop
value `tnDelta n = 2 cos (π / (2n + 3))`.

## Main definitions

* `Papers.arxiv_0808_0764.tnQ`, `tnHalfQ`, `tnA`, `tnBosonA`: the root of unity
  `q = exp (π i / (2n + 3))`, the standard Kauffman parameter `A = i * q^{1/2}`, and the
  bosonic Kauffman parameter `A_b = (-1)^{n + 1} * A` (giving an honest braiding with `Z^± = 1`
  for all `n`, matching the sign flip when `k ≡ 1 (mod 4)` in Appendix A).
* `Papers.arxiv_0808_0764.tnDeltaReal`, `tnDelta`, `tnQNumReal`, `tnQNum`: loop value and
  quantum numbers `[m]_q` at `q = exp (π i / (2n + 3))`.
* `Papers.arxiv_0808_0764.UnshadedPlanarAlgebra.tnJwPA`: Jones-Wenzl idempotents `f^{(m)}` at
  `q = exp (π i / (2n + 3))`, together with idempotence, cap/cup annihilation, partial trace,
  trace, and self-adjointness.
-/

public section

namespace Papers.arxiv_0808_0764

open Complex Real UnshadedPlanarAlgebra

/-! ### Part 1: Roots of unity and quantum numbers at `q = exp (π i / (2n + 3))` -/

/-- The root of unity `q = exp (π i / (2n + 3))` for the tadpole planar algebra `T_n`
(`k = 2n + 1`, `k + 2 = 2n + 3`). -/
noncomputable def tnQ (n : ℕ) : ℂ :=
  Complex.exp (Real.pi * Complex.I / ((2 * n + 3 : ℕ) : ℂ))

/-- The square root `q^{1/2} = exp (π i / (2 * (2n + 3)))`. -/
noncomputable def tnHalfQ (n : ℕ) : ℂ :=
  Complex.exp (Real.pi * Complex.I / (2 * ((2 * n + 3 : ℕ) : ℂ)))

/-- The standard Kauffman parameter `A = i * q^{1/2} : ℂˣ` for `T_n`. -/
noncomputable def tnA (n : ℕ) : ℂˣ :=
  Units.mk0 (Complex.I * tnHalfQ n) (mul_ne_zero Complex.I_ne_zero (Complex.exp_ne_zero _))

/-- The sign-adjusted Kauffman parameter `A_b = (-1)^{n + 1} * A : ℂˣ` for `T_n`.
It produces the same loop value `tnDelta n`, agrees with `tnA n` when `k = 2n + 1 ≡ 3 (mod 4)`,
negates the crossing when `k ≡ 1 (mod 4)` as described in Appendix A, and satisfies
`-A_b^{2n + 3} = +1` for every `n`. -/
noncomputable def tnBosonA (n : ℕ) : ℂˣ :=
  Units.mk0 (((-1 : ℂ) ^ (n + 1)) * (tnA n : ℂ))
    (mul_ne_zero (pow_ne_zero _ (by norm_num)) (Units.ne_zero _))

/-- The real loop parameter `δ = 2 cos (π / (2n + 3))` for `T_n`. -/
noncomputable def tnDeltaReal (n : ℕ) : ℝ :=
  2 * Real.cos (Real.pi / ((2 * n + 3 : ℕ) : ℝ))

/-- The complex loop parameter `δ = 2 cos (π / (2n + 3))` for `T_n`. -/
noncomputable def tnDelta (n : ℕ) : ℂ :=
  (tnDeltaReal n : ℂ)

/-- Real quantum number `[m]_q` at `δ = 2 cos (π / (2n + 3))`. -/
noncomputable def tnQNumReal (n m : ℕ) : ℝ :=
  TauCeti.qInt ℝ (tnDeltaReal n) m

/-- Complex quantum number `[m]_q` at `δ = 2 cos (π / (2n + 3))`. -/
noncomputable def tnQNum (n m : ℕ) : ℂ :=
  TauCeti.qInt ℂ (tnDelta n) m

lemma tnQNum_def (n m : ℕ) : tnQNum n m = TauCeti.qInt ℂ (tnDelta n) m := by rfl

lemma tnQNum_zero (n : ℕ) : tnQNum n 0 = 0 := by rw [tnQNum_def, TauCeti.qInt_zero]
lemma tnQNum_one (n : ℕ) : tnQNum n 1 = 1 := by rw [tnQNum_def, TauCeti.qInt_one]
lemma tnQNum_two (n : ℕ) : tnQNum n 2 = tnDelta n := by rw [tnQNum_def, TauCeti.qInt_two]

lemma tnA_coe (n : ℕ) : (tnA n : ℂ) = Complex.I * tnHalfQ n := by simp [tnA]
lemma tnBosonA_coe (n : ℕ) : (tnBosonA n : ℂ) = ((-1 : ℂ) ^ (n + 1)) * (tnA n : ℂ) := by
  simp [tnBosonA]

lemma tnQ_ne_zero (n : ℕ) : tnQ n ≠ 0 := Complex.exp_ne_zero _
lemma tnHalfQ_ne_zero (n : ℕ) : tnHalfQ n ≠ 0 := Complex.exp_ne_zero _

lemma tnHalfQ_sq (n : ℕ) : tnHalfQ n ^ 2 = tnQ n := by
  rw [tnHalfQ, tnQ, sq, ← Complex.exp_add]
  congr 1
  have hden : ((2 * n + 3 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp
  ring

lemma tnA_sq (n : ℕ) : ((tnA n : ℂ) ^ 2) = -tnQ n := by
  rw [tnA_coe, mul_pow, Complex.I_sq, tnHalfQ_sq, neg_one_mul]

lemma tnBosonA_sq (n : ℕ) : ((tnBosonA n : ℂ) ^ 2) = -tnQ n := by
  rw [tnBosonA_coe, mul_pow, ← pow_mul, mul_comm (n + 1) 2, pow_mul,
    show (-1 : ℂ) ^ 2 = 1 by norm_num, one_pow, one_mul, tnA_sq] -- the sign `(-1) ^ 2` is `1`

lemma tnA_inv_coe (n : ℕ) : (((tnA n)⁻¹ : ℂˣ) : ℂ) = -Complex.I * (tnHalfQ n)⁻¹ := by
  rw [Units.val_inv_eq_inv_val, tnA_coe, mul_inv, Complex.inv_I]

lemma tnBosonA_inv_coe (n : ℕ) :
    (((tnBosonA n)⁻¹ : ℂˣ) : ℂ) = ((-1 : ℂ) ^ (n + 1)) * (((tnA n)⁻¹ : ℂˣ) : ℂ) := by
  rw [Units.val_inv_eq_inv_val, Units.val_inv_eq_inv_val, tnBosonA_coe, mul_inv]
  congr 1
  rw [← inv_pow, inv_neg, inv_one]

lemma tnQ_inv (n : ℕ) :
    (tnQ n)⁻¹ = Complex.exp (-(Real.pi * Complex.I / ((2 * n + 3 : ℕ) : ℂ))) := by
  rw [tnQ, Complex.exp_neg]

lemma tnQ_add_inv (n : ℕ) : tnQ n + (tnQ n)⁻¹ = tnDelta n := by
  rw [tnQ_inv, tnQ, tnDelta, tnDeltaReal]
  have h : Complex.cos (Real.pi / ((2 * n + 3 : ℕ) : ℂ)) =
      (Complex.exp (Real.pi / ((2 * n + 3 : ℕ) : ℂ) * Complex.I) +
        Complex.exp (-(Real.pi / ((2 * n + 3 : ℕ) : ℂ) * Complex.I))) / 2 := by
    rw [Complex.cos]; ring_nf
  have heq : Real.pi * Complex.I / ((2 * n + 3 : ℕ) : ℂ) =
      Real.pi / ((2 * n + 3 : ℕ) : ℂ) * Complex.I := by ring
  rw [heq, ← Complex.ofReal_natCast, ← Complex.ofReal_div, Complex.ofReal_mul,
    Complex.ofReal_ofNat, Complex.ofReal_cos, Complex.ofReal_div, Complex.ofReal_natCast, h]
  ring

lemma neg_tnA_sq_add_inv (n : ℕ) :
    -(((tnA n : ℂ) ^ 2) + ((tnA n : ℂ) ^ 2)⁻¹) = tnDelta n := by
  rw [tnA_sq, inv_neg, ← neg_add, neg_neg, tnQ_add_inv]

lemma neg_tnBosonA_sq_add_inv (n : ℕ) :
    -(((tnBosonA n : ℂ) ^ 2) + ((tnBosonA n : ℂ) ^ 2)⁻¹) = tnDelta n := by
  rw [tnBosonA_sq, inv_neg, ← neg_add, neg_neg, tnQ_add_inv]

lemma tnHalfQ_pow_top (n : ℕ) : tnHalfQ n ^ (2 * n + 3) = Complex.I := by
  rw [tnHalfQ, ← Complex.exp_nat_mul]
  have hden : ((2 * n + 3 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have harg : ((2 * n + 3 : ℕ) : ℂ) * (Real.pi * Complex.I / (2 * ((2 * n + 3 : ℕ) : ℂ))) =
      Real.pi / 2 * Complex.I := by
    field_simp
  rw [harg, Complex.exp_pi_div_two_mul_I]

lemma tnQ_pow_top (n : ℕ) : tnQ n ^ (2 * n + 3) = -1 := by
  rw [← tnHalfQ_sq, ← pow_mul, mul_comm 2 (2 * n + 3), pow_mul, tnHalfQ_pow_top, Complex.I_sq]

lemma tnQ_sub_inv_ne_zero (n : ℕ) : tnQ n - (tnQ n)⁻¹ ≠ 0 := by
  rw [tnQ_inv, tnQ]
  have hsin : Complex.sin (Real.pi / ((2 * n + 3 : ℕ) : ℂ)) =
      (Complex.exp (Real.pi / ((2 * n + 3 : ℕ) : ℂ) * Complex.I) -
        Complex.exp (-(Real.pi / ((2 * n + 3 : ℕ) : ℂ) * Complex.I))) / (2 * Complex.I) := by
    rw [Complex.sin]
    have : Real.pi / ((2 * n + 3 : ℕ) : ℂ) * Complex.I =
        Real.pi / ((2 * n + 3 : ℕ) : ℂ) * Complex.I := rfl
    have hneg : -(Real.pi / ((2 * n + 3 : ℕ) : ℂ) * Complex.I) =
        -(Real.pi / ((2 * n + 3 : ℕ) : ℂ)) * Complex.I := by ring
    have h1 : Complex.exp (-(Real.pi / ((2 * n + 3 : ℕ) : ℂ)) * Complex.I) -
        Complex.exp (Real.pi / ((2 * n + 3 : ℕ) : ℂ) * Complex.I) =
      -(Complex.exp (Real.pi / ((2 * n + 3 : ℕ) : ℂ) * Complex.I) -
        Complex.exp (-(Real.pi / ((2 * n + 3 : ℕ) : ℂ) * Complex.I))) := by rw [hneg]; ring
    rw [h1]
    have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
    field_simp
    rw [Complex.I_sq]
    ring
  have hreal : 0 < Real.sin (Real.pi / ((2 * n + 3 : ℕ) : ℝ)) := by
    apply Real.sin_pos_of_pos_of_lt_pi
    · positivity
    · have hgt : (1 : ℝ) < ((2 * n + 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < 2 * n + 3)
      exact div_lt_self Real.pi_pos hgt
  have hne : Complex.sin (Real.pi / ((2 * n + 3 : ℕ) : ℂ)) ≠ 0 := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_div, ← Complex.ofReal_sin]
    exact Complex.ofReal_ne_zero.mpr (ne_of_gt hreal)
  have heq : Real.pi * Complex.I / ((2 * n + 3 : ℕ) : ℂ) =
      Real.pi / ((2 * n + 3 : ℕ) : ℂ) * Complex.I := by ring
  rw [heq]
  intro hzero
  apply hne
  rw [hsin, hzero, zero_div]

lemma tnQNum_eq_ofReal (n m : ℕ) : tnQNum n m = (tnQNumReal n m : ℂ) := by
  unfold tnQNum tnQNumReal tnDelta
  exact (RingHom.map_qInt (Complex.ofRealHom) (tnDeltaReal n) m).symm

lemma star_tnDelta (n : ℕ) : star (tnDelta n) = tnDelta n := by simp [tnDelta]

lemma star_tnQNum (n m : ℕ) : star (tnQNum n m) = tnQNum n m := by
  rw [tnQNum_eq_ofReal, Complex.star_def, Complex.conj_ofReal]

lemma tnQNum_eq_div (n m : ℕ) :
    tnQNum n m = (tnQ n ^ m - (tnQ n)⁻¹ ^ m) / (tnQ n - (tnQ n)⁻¹) := by
  have hsub : tnQ n - (tnQ n)⁻¹ ≠ 0 := tnQ_sub_inv_ne_zero n
  have hq : tnQ n ≠ 0 := tnQ_ne_zero n
  induction m using Nat.strongRecOn with
  | ind m ih =>
    match m with
    | 0 => simp [tnQNum_zero]
    | 1 => simp [tnQNum_one, div_self hsub]
    | k + 2 =>
      rw [tnQNum_def, TauCeti.qInt_add_two, ← tnQNum_def, ← tnQNum_def,
        ih (k + 1) (by omega), ih k (by omega), ← tnQ_add_inv n]
      simp only [inv_pow]
      field_simp
      ring

lemma tnQNumReal_eq_sin_div (n m : ℕ) :
    tnQNumReal n m =
      Real.sin (m * (Real.pi / ((2 * n + 3 : ℕ) : ℝ))) /
        Real.sin (Real.pi / ((2 * n + 3 : ℕ) : ℝ)) := by
  have hsin_pos : 0 < Real.sin (Real.pi / ((2 * n + 3 : ℕ) : ℝ)) := by
    apply Real.sin_pos_of_pos_of_lt_pi
    · positivity
    · exact div_lt_self Real.pi_pos (by exact_mod_cast (by omega : 1 < 2 * n + 3))
  have hsin_ne : Real.sin (Real.pi / ((2 * n + 3 : ℕ) : ℝ)) ≠ 0 := ne_of_gt hsin_pos
  have h := TauCeti.qInt_two_mul_cos_mul_sin (Real.pi / ((2 * n + 3 : ℕ) : ℝ)) m
  rw [show 2 * Real.cos (Real.pi / ((2 * n + 3 : ℕ) : ℝ)) = tnDeltaReal n from rfl,
    ← tnQNumReal] at h
  exact eq_div_of_mul_eq hsin_ne h

/-- Positivity of `[m]_q` for `1 ≤ m ≤ 2n + 2`. -/
theorem tnQNumReal_pos {n m : ℕ} (hm1 : 1 ≤ m) (hm2 : m ≤ 2 * n + 2) :
    0 < tnQNumReal n m := by
  rw [tnQNumReal_eq_sin_div]
  apply div_pos
  · apply Real.sin_pos_of_pos_of_lt_pi
    · have hm' : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
      positivity
    · rw [mul_div_assoc', div_lt_iff₀ (by positivity : (0 : ℝ) < ((2 * n + 3 : ℕ) : ℝ))]
      have hlt : (m : ℝ) < ((2 * n + 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : m < 2 * n + 3)
      nlinarith [Real.pi_pos]
  · apply Real.sin_pos_of_pos_of_lt_pi
    · positivity
    · exact div_lt_self Real.pi_pos (by exact_mod_cast (by omega : 1 < 2 * n + 3))

lemma tnQNum_ne_zero {n m : ℕ} (hm1 : 1 ≤ m) (hm2 : m ≤ 2 * n + 2) :
    tnQNum n m ≠ 0 := by
  rw [tnQNum_eq_ofReal]
  exact Complex.ofReal_ne_zero.mpr (ne_of_gt (tnQNumReal_pos hm1 hm2))

lemma isUnit_tnQNum {n m : ℕ} (hm1 : 1 ≤ m) (hm2 : m ≤ 2 * n + 2) :
    IsUnit (tnQNum n m) :=
  (tnQNum_ne_zero hm1 hm2).isUnit

/-- `[2n + 3]_q = 0`. -/
theorem tnQNum_top_zero (n : ℕ) : tnQNum n (2 * n + 3) = 0 := by
  rw [tnQNum_eq_ofReal, tnQNumReal_eq_sin_div]
  have hden : ((2 * n + 3 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [mul_div_cancel₀ _ hden, Real.sin_pi, zero_div, Complex.ofReal_zero]

/-- Symmetry `[2n + 3 - m]_q = [m]_q` for `m ≤ 2n + 3`. -/
theorem tnQNum_symm {n m : ℕ} (hm : m ≤ 2 * n + 3) :
    tnQNum n (2 * n + 3 - m) = tnQNum n m := by
  rw [tnQNum_eq_ofReal, tnQNum_eq_ofReal]
  congr 1
  rw [tnQNumReal_eq_sin_div, tnQNumReal_eq_sin_div]
  congr 1
  have hcast : ((2 * n + 3 - m : ℕ) : ℝ) = ((2 * n + 3 : ℕ) : ℝ) - (m : ℝ) :=
    Nat.cast_sub hm
  have hden : ((2 * n + 3 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [hcast, sub_mul, mul_div_cancel₀ _ hden, Real.sin_pi_sub]

/-- `[2n + 2]_q = 1`. -/
theorem tnQNum_top_one (n : ℕ) : tnQNum n (2 * n + 2) = 1 := by
  have h := tnQNum_symm (n := n) (m := 1) (by omega)
  simpa only [show 2 * n + 3 - 1 = 2 * n + 2 by omega, tnQNum_one] using h

/-- `[2n + 1]_q = [2]_q = δ`. -/
theorem tnQNum_top_two (n : ℕ) : tnQNum n (2 * n + 1) = tnDelta n := by
  have h := tnQNum_symm (n := n) (m := 2) (by omega)
  simpa only [show 2 * n + 3 - 2 = 2 * n + 1 by omega, tnQNum_two] using h

/-- Standard twist product for `T_n` overcrossing:
`(-A^3) * A^{2n} = (-1)^{n + 1} = (-1)^{(k + 1) / 2}`. -/
theorem tnA_twist_over (n : ℕ) :
    (-((tnA n : ℂ) ^ 3)) * (tnA n : ℂ) ^ (2 * n) = (-1 : ℂ) ^ (n + 1) := by
  have hpow : (tnA n : ℂ) ^ 3 * (tnA n : ℂ) ^ (2 * n) = (tnA n : ℂ) ^ (2 * n + 3) := by
    rw [← pow_add]; congr 1; omega
  calc (-((tnA n : ℂ) ^ 3)) * (tnA n : ℂ) ^ (2 * n)
      = -((tnA n : ℂ) ^ (2 * n + 3)) := by rw [neg_mul, hpow]
    _ = -((Complex.I * tnHalfQ n) ^ (2 * n + 3)) := by rw [tnA_coe]
    _ = -(Complex.I ^ (2 * n + 3) * tnHalfQ n ^ (2 * n + 3)) := by rw [mul_pow]
    _ = -(Complex.I ^ (2 * n + 3) * Complex.I) := by rw [tnHalfQ_pow_top]
    _ = -(Complex.I ^ (2 * (n + 2))) := by
        rw [← pow_succ, show 2 * n + 3 + 1 = 2 * (n + 2) by omega]
    _ = -((-1 : ℂ) ^ (n + 2)) := by rw [pow_mul, Complex.I_sq]
    _ = (-1 : ℂ) ^ (n + 1) := by rw [pow_succ]; ring

/-- Standard twist product for `T_n` undercrossing:
`(-A^{-3}) * A^{-2n} = (-1)^{n + 1} = (-1)^{(k + 1) / 2}`. -/
theorem tnA_twist_under (n : ℕ) :
    (-(((tnA n)⁻¹ : ℂˣ) : ℂ) ^ 3) * (((tnA n)⁻¹ : ℂˣ) : ℂ) ^ (2 * n) = (-1 : ℂ) ^ (n + 1) := by
  have hprod : (-((tnA n : ℂ) ^ 3) * (tnA n : ℂ) ^ (2 * n)) *
      ((-(((tnA n)⁻¹ : ℂˣ) : ℂ) ^ 3) * (((tnA n)⁻¹ : ℂˣ) : ℂ) ^ (2 * n)) = 1 := by
    have h1 : (tnA n : ℂ) ^ 3 * (((tnA n)⁻¹ : ℂˣ) : ℂ) ^ 3 = 1 := by
      rw [← mul_pow, Units.mul_inv, one_pow]
    have h2 : (tnA n : ℂ) ^ (2 * n) * (((tnA n)⁻¹ : ℂˣ) : ℂ) ^ (2 * n) = 1 := by
      rw [← mul_pow, Units.mul_inv, one_pow]
    calc (-((tnA n : ℂ) ^ 3) * (tnA n : ℂ) ^ (2 * n)) *
          ((-(((tnA n)⁻¹ : ℂˣ) : ℂ) ^ 3) * (((tnA n)⁻¹ : ℂˣ) : ℂ) ^ (2 * n))
        = ((tnA n : ℂ) ^ 3 * (((tnA n)⁻¹ : ℂˣ) : ℂ) ^ 3) *
            ((tnA n : ℂ) ^ (2 * n) * (((tnA n)⁻¹ : ℂˣ) : ℂ) ^ (2 * n)) := by ring
      _ = 1 := by rw [h1, h2, mul_one]
  rw [tnA_twist_over n] at hprod
  have hsq : (-1 : ℂ) ^ (n + 1) * (-1 : ℂ) ^ (n + 1) = 1 := by
    rw [← pow_add, show (n + 1) + (n + 1) = 2 * (n + 1) by omega, pow_mul,
      show (-1 : ℂ) ^ 2 = 1 by norm_num, one_pow] -- the sign `(-1) ^ 2` is `1`
  calc (-(((tnA n)⁻¹ : ℂˣ) : ℂ) ^ 3) * (((tnA n)⁻¹ : ℂˣ) : ℂ) ^ (2 * n)
      = (-1 : ℂ) ^ (n + 1) * ((-1 : ℂ) ^ (n + 1) *
          ((-(((tnA n)⁻¹ : ℂˣ) : ℂ) ^ 3) * (((tnA n)⁻¹ : ℂˣ) : ℂ) ^ (2 * n))) := by
        rw [← mul_assoc, hsq, one_mul]
    _ = (-1 : ℂ) ^ (n + 1) := by rw [hprod, mul_one]

/-- Bosonic twist product for `T_n`: `(-A_b^3) * A_b^{2n} = +1`. -/
theorem tnBosonA_twist_over (n : ℕ) :
    (-((tnBosonA n : ℂ) ^ 3)) * (tnBosonA n : ℂ) ^ (2 * n) = 1 := by
  rw [tnBosonA_coe, mul_pow, mul_pow]
  have h1 : (((-1 : ℂ) ^ (n + 1)) ^ 3) * (((-1 : ℂ) ^ (n + 1)) ^ (2 * n)) =
      (-1 : ℂ) ^ (n + 1) := by
    rw [← pow_add, ← pow_mul, show (n + 1) * (3 + 2 * n) = (n + 1) + 2 * ((n + 1) * (n + 1)) by
      ring, pow_add, pow_mul, show (-1 : ℂ) ^ 2 = 1 by norm_num, one_pow, mul_one]
  calc -(((-1 : ℂ) ^ (n + 1)) ^ 3 * (tnA n : ℂ) ^ 3) *
        (((-1 : ℂ) ^ (n + 1)) ^ (2 * n) * (tnA n : ℂ) ^ (2 * n))
      = (((-1 : ℂ) ^ (n + 1)) ^ 3 * (((-1 : ℂ) ^ (n + 1)) ^ (2 * n))) *
          ((-((tnA n : ℂ) ^ 3)) * (tnA n : ℂ) ^ (2 * n)) := by ring
    _ = (-1 : ℂ) ^ (n + 1) * (-1 : ℂ) ^ (n + 1) := by rw [h1, tnA_twist_over n]
    _ = 1 := by
      rw [← pow_add, show (n + 1) + (n + 1) = 2 * (n + 1) by omega, pow_mul,
        show (-1 : ℂ) ^ 2 = 1 by norm_num, one_pow] -- the sign `(-1) ^ 2` is `1`

/-- Bosonic undercrossing twist product for `T_n`: `(-A_b^{-3}) * A_b^{-2n} = +1`. -/
theorem tnBosonA_twist_under (n : ℕ) :
    (-(((tnBosonA n)⁻¹ : ℂˣ) : ℂ) ^ 3) * (((tnBosonA n)⁻¹ : ℂˣ) : ℂ) ^ (2 * n) = 1 := by
  have hprod : (-((tnBosonA n : ℂ) ^ 3) * (tnBosonA n : ℂ) ^ (2 * n)) *
      ((-(((tnBosonA n)⁻¹ : ℂˣ) : ℂ) ^ 3) * (((tnBosonA n)⁻¹ : ℂˣ) : ℂ) ^ (2 * n)) = 1 := by
    have h1 : (tnBosonA n : ℂ) ^ 3 * (((tnBosonA n)⁻¹ : ℂˣ) : ℂ) ^ 3 = 1 := by
      rw [← mul_pow, Units.mul_inv, one_pow]
    have h2 : (tnBosonA n : ℂ) ^ (2 * n) * (((tnBosonA n)⁻¹ : ℂˣ) : ℂ) ^ (2 * n) = 1 := by
      rw [← mul_pow, Units.mul_inv, one_pow]
    calc (-((tnBosonA n : ℂ) ^ 3) * (tnBosonA n : ℂ) ^ (2 * n)) *
          ((-(((tnBosonA n)⁻¹ : ℂˣ) : ℂ) ^ 3) * (((tnBosonA n)⁻¹ : ℂˣ) : ℂ) ^ (2 * n))
        = ((tnBosonA n : ℂ) ^ 3 * (((tnBosonA n)⁻¹ : ℂˣ) : ℂ) ^ 3) *
            ((tnBosonA n : ℂ) ^ (2 * n) * (((tnBosonA n)⁻¹ : ℂˣ) : ℂ) ^ (2 * n)) := by ring
      _ = 1 := by rw [h1, h2, mul_one]
  rw [tnBosonA_twist_over n, one_mul] at hprod
  exact hprod

/-! ### Part 2: Jones-Wenzl Projections `tnJwPA` in Arbitrary Planar Algebras -/

namespace UnshadedPlanarAlgebra

variable {P : UnshadedPlanarAlgebra}

/-- The `m`-th Jones-Wenzl projection `f^{(m)}` at `q = exp (π i / (2n + 3))`: the generic
`jwq` (the image of TauCeti's `jonesWenzl`) at the loop value `tnDelta n`. -/
noncomputable def tnJwPA (P : UnshadedPlanarAlgebra) (n m : ℕ) : P.Hom m m :=
  P.jwq (tnDelta n) m

lemma tnJwPA_def (n m : ℕ) : P.tnJwPA n m = P.jwq (tnDelta n) m := by rfl

@[simp] lemma tnJwPA_zero (n : ℕ) : P.tnJwPA n 0 = P.id 0 := by rw [tnJwPA_def, jwq_zero]
@[simp] lemma tnJwPA_one (n : ℕ) : P.tnJwPA n 1 = P.id 1 := by rw [tnJwPA_def, jwq_one]

lemma tnJwPA_succ_succ (n m : ℕ) :
    P.tnJwPA n (m + 2) =
      P.atPos 0 (P.tnJwPA n (m + 1)) 1 (by omega) (by omega) -
        (tnQNum n (m + 1) * Ring.inverse (tnQNum n (m + 2))) •
          P.comp (P.atPos 0 (P.tnJwPA n (m + 1)) 1 (by omega) (by omega))
            (P.comp (P.eAt (m + 2) m (by omega))
              (P.atPos 0 (P.tnJwPA n (m + 1)) 1 (by omega) (by omega))) := by
  rw [tnJwPA_def, tnJwPA_def, jwq_succ_succ, tnQNum_def, tnQNum_def]

lemma PAHom.map_tnJwPA {P Q : UnshadedPlanarAlgebra} (φ : PAHom P Q) (n m : ℕ) :
    φ.toFun (P.tnJwPA n m) = Q.tnJwPA n m :=
  φ.map_jwq _ m

lemma castHom_tnJwPA (n : ℕ) {a b : ℕ} (h : a = b) :
    P.castHom h h (P.tnJwPA n a) = P.tnJwPA n b :=
  P.castHom_jwq _ h

private lemma qInt_tnDelta_ne_zero {n m : ℕ} (hm : m ≤ 2 * n + 2) :
    ∀ k, 1 ≤ k → k ≤ m → TauCeti.qInt ℂ (tnDelta n) k ≠ 0 := fun k h1 h2 ↦ by
  rw [← tnQNum_def]; exact tnQNum_ne_zero h1 (by omega)

/-- `tnJwPA n m` is idempotent for `m ≤ 2n + 2`. -/
theorem tnJwPA_idem {n : ℕ} (hδ : P.comp P.cup P.cap = tnDelta n • P.id 0)
    {m : ℕ} (hm : m ≤ 2 * n + 2) :
    P.comp (P.tnJwPA n m) (P.tnJwPA n m) = P.tnJwPA n m :=
  P.jwq_idem hδ (qInt_tnDelta_ne_zero hm)

/-- `tnJwPA n m` kills any cap on top for `m ≤ 2n + 2`. -/
theorem tnJwPA_comp_atPos_cap {n : ℕ} (hδ : P.comp P.cup P.cap = tnDelta n • P.id 0)
    {m i : ℕ} (hm : m ≤ 2 * n + 2) (hi : i + 1 < m) :
    P.comp (P.tnJwPA n m) (P.atPos i P.cap (m - i - 2) (by omega)
      (by omega : i + 0 + (m - i - 2) = m - 2)) = 0 :=
  P.jwq_comp_atPos_cap hδ (qInt_tnDelta_ne_zero hm) hi

/-- `tnJwPA n m` kills any cup on bottom for `m ≤ 2n + 2`. -/
theorem atPos_cup_comp_tnJwPA {n : ℕ} (hδ : P.comp P.cup P.cap = tnDelta n • P.id 0)
    {m i : ℕ} (hm : m ≤ 2 * n + 2) (hi : i + 1 < m) :
    P.comp (P.atPos i P.cup (m - i - 2) (by omega : i + 0 + (m - i - 2) = m - 2) (by omega))
      (P.tnJwPA n m) = 0 :=
  P.atPos_cup_comp_jwq hδ (qInt_tnDelta_ne_zero hm) hi

/-- `tnJwPA n m` kills every Temperley-Lieb generator `e_i` on the right. -/
theorem tnJwPA_comp_eAt {n : ℕ} (hδ : P.comp P.cup P.cap = tnDelta n • P.id 0)
    {m i : ℕ} (hm : m ≤ 2 * n + 2) (hi : i + 1 < m) :
    P.comp (P.tnJwPA n m) (P.eAt m i hi) = 0 :=
  P.jwq_comp_eAt hδ (qInt_tnDelta_ne_zero hm) hi

/-- `tnJwPA n m` kills every Temperley-Lieb generator `e_i` on the left. -/
theorem eAt_comp_tnJwPA {n : ℕ} (hδ : P.comp P.cup P.cap = tnDelta n • P.id 0)
    {m i : ℕ} (hm : m ≤ 2 * n + 2) (hi : i + 1 < m) :
    P.comp (P.eAt m i hi) (P.tnJwPA n m) = 0 :=
  P.eAt_comp_jwq hδ (qInt_tnDelta_ne_zero hm) hi

/-- One-strand right partial trace of `tnJwPA n (k + 1)`. -/
theorem rightPartialTrace_tnJwPA {n : ℕ} (hδ : P.comp P.cup P.cap = tnDelta n • P.id 0)
    {k : ℕ} (hk : k + 1 ≤ 2 * n + 2) :
    P.rightPartialTrace k k 1 (P.tnJwPA n (k + 1)) =
      (tnQNum n (k + 2) * Ring.inverse (tnQNum n (k + 1))) • P.tnJwPA n k := by
  simpa only [tnJwPA_def, tnQNum_def] using
    P.rightPartialTrace_jwq hδ (qInt_tnDelta_ne_zero hk)

/-- `r`-fold right partial trace of `tnJwPA n (a + r)`. -/
theorem nestedPartialTrace_tnJwPA (P : UnshadedPlanarAlgebra) {n : ℕ}
    (hδ : P.comp P.cup P.cap = tnDelta n • P.id 0) (a r : ℕ) (ha : a ≤ 2 * n + 1)
    (har : a + r ≤ 2 * n + 2) :
    P.rightPartialTrace a a r (P.tnJwPA n (a + r)) =
      (tnQNum n (a + r + 1) * Ring.inverse (tnQNum n (a + 1))) • P.tnJwPA n a := by
  simpa only [tnJwPA_def, tnQNum_def] using P.nestedPartialTrace_jwq hδ a r
    (qInt_tnDelta_ne_zero (m := a + 1) (by omega) (a + 1) (by omega) le_rfl)
    (qInt_tnDelta_ne_zero har)

/-- Trace of `tnJwPA n m` is `[m + 1]_q • id 0`. -/
theorem rightTrace_tnJwPA {n : ℕ} (hδ : P.comp P.cup P.cap = tnDelta n • P.id 0)
    {m : ℕ} (hm : m ≤ 2 * n + 2) :
    P.rightTrace (P.tnJwPA n m) = tnQNum n (m + 1) • P.id 0 := by
  simpa only [tnJwPA_def, tnQNum_def] using P.rightTrace_jwq hδ (qInt_tnDelta_ne_zero hm)

/-- In any `StarPlanarAlgebra`, `tnJwPA n m` is self-adjoint. -/
theorem adj_tnJwPA (P : UnshadedPlanarAlgebra) [StarPlanarAlgebra P] (n m : ℕ) :
    StarPlanarAlgebra.adj (P.tnJwPA n m) = P.tnJwPA n m :=
  P.adj_jwq (star_tnDelta n) m

/-! ### Single-Strand Twist under an Uncappable `k`-Strand Box -/

/-- Reidemeister I for `underCrossing A` on a cap: `underCrossing A ∘ cap = (-A^3) • cap`. -/
lemma underCrossing_comp_cap (P : UnshadedPlanarAlgebra) {A : ℂ} (hA : A ≠ 0)
    (hδ : P.comp P.cup P.cap = (-(A ^ 2 + A⁻¹ ^ 2)) • P.id 0) :
    P.comp (P.underCrossing A) P.cap = (-(A ^ 3)) • P.cap := by
  rw [P.underCrossing_eq_overCrossing_inv, P.overCrossing_def, inv_inv,
    P.comp_add_left, P.comp_smul_left, P.comp_smul_left, P.id_comp, P.comp_assoc,
    hδ, P.comp_smul_right, P.comp_id, smul_smul, ← add_smul]
  congr 1
  field_simp
  ring

private lemma tq_uncappable_passOverRightInv_cap (P : UnshadedPlanarAlgebra) {A : ℂ} (hA : A ≠ 0)
    (hδ : P.comp P.cup P.cap = (-(A ^ 2 + A⁻¹ ^ 2)) • P.id 0) {k' : ℕ}
    (f : P.Hom (k' + 1) (k' + 1))
    (hcap : ∀ (i : ℕ) (hi : i + 1 < k' + 1),
      P.comp f (P.atPos i P.cap (k' + 1 - i - 2) (by omega)
        (by omega : i + 0 + (k' + 1 - i - 2) = k' + 1 - 2)) = 0) :
    ∀ (r : ℕ) (hr : r + 1 ≤ k'),
      P.comp f
        (P.comp (P.atPos 0 (P.passOverRightInv A (r + 1)) (k' - r - 1) (by omega)
            (by omega : 0 + (1 + (r + 1)) + (k' - r - 1) = k' + 1))
          (P.atPos 0 P.cap (k' + 1 - 2) (by omega)
            (by omega : 0 + 0 + (k' + 1 - 2) = k' + 1 - 2))) = 0
  | 0, hr => by
    rw [P.passOverRightInv_succ, P.passOverRightInv_zero, P.atPos_id, P.comp_id,
      P.atPos_atPos, P.atPos_congr_lr (by omega : 0 + 0 = 0)
        (by omega : 0 + (k' - 0 - 1) = k' + 1 - 2),
      P.atPos_comp, P.underCrossing_comp_cap hA hδ, P.atPos_smul, P.comp_smul_right]
    have h0 := hcap 0 (by omega)
    rw [P.atPos_congr_lr rfl (by omega : k' + 1 - 0 - 2 = k' + 1 - 2)] at h0
    rw [h0, smul_zero]
  | r + 1, hr => by
    rw [P.passOverRightInv_succ A (r + 1),
      ← P.atPos_comp 0 (P.atPos (r + 1) (P.underCrossing A) 0 _ _)
        (P.atPos 0 (P.passOverRightInv A (r + 1)) 1 _ _) (k' - (r + 1) - 1) (by omega)
        (by omega : 0 + ((r + 1) + 2) + (k' - (r + 1) - 1) = k' + 1) (by omega),
      P.atPos_atPos, P.atPos_atPos,
      P.atPos_congr_lr (by omega : 0 + (r + 1) = r + 1)
        (by omega : 0 + (k' - (r + 1) - 1) = k' + 1 - (r + 1) - 2),
      P.atPos_congr_lr (by omega : 0 + 0 = 0)
        (by omega : 1 + (k' - (r + 1) - 1) = k' - r - 1),
      P.underCrossing_eq_overCrossing_inv, P.overCrossing_def, inv_inv,
      P.atPos_add, P.atPos_smul, P.atPos_smul, P.atPos_id]
    simp only [P.comp_add_left, P.comp_add_right, P.comp_smul_left, P.comp_smul_right,
      P.id_comp]
    rw [tq_uncappable_passOverRightInv_cap P hA hδ f hcap r (by omega), smul_zero, zero_add]
    rw [← P.atPos_comp (r + 1) P.cap P.cup (k' + 1 - (r + 1) - 2) (by omega)
        (by omega : (r + 1) + 0 + (k' + 1 - (r + 1) - 2) = k' + 1 - 2) (by omega),
      ← P.comp_assoc, ← P.comp_assoc, ← P.comp_assoc f, hcap (r + 1) (by omega),
      P.comp_zero_left, P.comp_zero_left, P.comp_zero_left, smul_zero]

private lemma tq_uncappable_passOverRightInv_inv_term (P : UnshadedPlanarAlgebra) {A : ℂ}
    (hA : A ≠ 0)
    (hδ : P.comp P.cup P.cap = (-(A ^ 2 + A⁻¹ ^ 2)) • P.id 0) {k' j : ℕ} (hj : j + 1 ≤ k')
    (f : P.Hom (k' + 1) (k' + 1))
    (hcap : ∀ (i : ℕ) (hi : i + 1 < k' + 1),
      P.comp f (P.atPos i P.cap (k' + 1 - i - 2) (by omega)
        (by omega : i + 0 + (k' + 1 - i - 2) = k' + 1 - 2)) = 0) :
    P.comp f
      (P.comp (P.atPos (j + 2) P.cup (k' - (j + 1))
          (by omega : (j + 2) + 0 + (k' - (j + 1)) = k' + 1)
          (by omega : (j + 2) + 2 + (k' - (j + 1)) = (k' + 1) + 2))
        (P.comp (P.atPos 0 (P.passOverRightInv A (j + 1)) (k' + 1 - j)
            (by omega : 0 + ((j + 1) + 1) + (k' + 1 - j) = (k' + 1) + 2)
            (by omega : 0 + (1 + (j + 1)) + (k' + 1 - j) = (k' + 1) + 2))
          (P.atPos 0 P.cap (k' + 1) (by omega)
            (by omega : 0 + 0 + (k' + 1) = k' + 1)))) = 0 := by
  have hcomm1 := (P.atPos_comm 0 (P.passOverRightInv A (j + 1)) 0 P.cup (k' - (j + 1))
    (by omega : 0 + ((j + 1) + 1) + (0 + 0 + (k' - (j + 1))) = k' + 1)
    (by omega : 0 + (1 + (j + 1)) + (0 + 0 + (k' - (j + 1))) = k' + 1)
    (by omega : 0 + ((j + 1) + 1) + 0 + 2 + (k' - (j + 1)) = (k' + 1) + 2)
    (by omega : 0 + (1 + (j + 1)) + 0 + 2 + (k' - (j + 1)) = (k' + 1) + 2)).symm
  rw [P.atPos_congr_lr rfl (by omega : 0 + 0 + (k' - (j + 1)) = k' - j - 1),
    P.atPos_congr_lr (by omega : 0 + ((j + 1) + 1) + 0 = j + 2) rfl,
    P.atPos_congr_lr (by omega : 0 + (1 + (j + 1)) + 0 = j + 2) rfl,
    P.atPos_congr_lr rfl (by omega : 0 + 2 + (k' - (j + 1)) = k' + 1 - j)] at hcomm1
  rw [← P.comp_assoc (P.atPos (j + 2) P.cup _ _ _), hcomm1,
    P.comp_assoc (P.atPos 0 (P.passOverRightInv A (j + 1)) (k' - j - 1) _ _)]
  have hcomm2 := (P.atPos_comm 0 P.cap j P.cup (k' - (j + 1))
    (by omega : 0 + 2 + (j + 0 + (k' - (j + 1))) = k' + 1)
    (by omega : 0 + 0 + (j + 0 + (k' - (j + 1))) = k' + 1 - 2)
    (by omega : 0 + 2 + j + 2 + (k' - (j + 1)) = (k' + 1) + 2)
    (by omega : 0 + 0 + j + 2 + (k' - (j + 1)) = k' + 1)).symm
  rw [P.atPos_congr_lr rfl (by omega : j + 0 + (k' - (j + 1)) = k' + 1 - 2),
    P.atPos_congr_lr (by omega : 0 + 2 + j = j + 2) rfl,
    P.atPos_congr_lr (by omega : 0 + 0 + j = j) rfl,
    P.atPos_congr_lr rfl (by omega : j + 2 + (k' - (j + 1)) = k' + 1)] at hcomm2
  rw [hcomm2, ← P.comp_assoc, ← P.comp_assoc, P.comp_assoc f,
    tq_uncappable_passOverRightInv_cap P hA hδ f hcap j hj, P.comp_zero_left]

/-- Pulling a strand under a `k`-strand uncappable morphism `f : Hom k k` (`k ≥ 1`, killing
all caps on top) multiplies by `(-A^3) * A^{k - 1}`:
`f ∘ (id k ⊗ cup) ∘ (passOverRightInv A k ⊗ id 1) ∘ (cap ⊗ id k) = ((-A^3) * A^{k - 1}) • f`. -/
theorem uncappable_passOverRightInv_twist (P : UnshadedPlanarAlgebra) {A : ℂ} (hA : A ≠ 0)
    (hδ : P.comp P.cup P.cap = (-(A ^ 2 + A⁻¹ ^ 2)) • P.id 0) :
    ∀ {k : ℕ} (hk : 1 ≤ k) (f : P.Hom k k),
      (∀ (i : ℕ) (hi : i + 1 < k),
        P.comp f (P.atPos i P.cap (k - i - 2) (by omega)
          (by omega : i + 0 + (k - i - 2) = k - 2)) = 0) →
      P.comp f
        (P.comp (P.atPos k P.cup 0 (by omega) (by omega : k + 2 + 0 = k + 2))
          (P.comp (P.atPos 0 (P.passOverRightInv A k) 1 (by omega)
              (by omega : 0 + (1 + k) + 1 = k + 2))
            (P.atPos 0 P.cap k (by omega) (by omega : 0 + 0 + k = k)))) =
      ((-(A ^ 3)) * A ^ (k - 1)) • f := by
  intro k hk f hcap
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have hgen : ∀ (j : ℕ) (hj : j ≤ k'),
      P.comp f
        (P.comp (P.atPos (j + 1) P.cup (k' - j) (by omega : (j + 1) + 0 + (k' - j) = k' + 1)
            (by omega : (j + 1) + 2 + (k' - j) = (k' + 1) + 2))
          (P.comp (P.atPos 0 (P.passOverRightInv A (j + 1)) (k' + 1 - j) (by omega)
              (by omega : 0 + (1 + (j + 1)) + (k' + 1 - j) = (k' + 1) + 2))
            (P.atPos 0 P.cap (k' + 1) (by omega) (by omega : 0 + 0 + (k' + 1) = k' + 1)))) =
        ((-(A ^ 3)) * A ^ j) • f := by
    intro j
    induction j with
    | zero =>
      intro hj
      rw [P.passOverRightInv_succ, P.passOverRightInv_zero, P.atPos_id, P.comp_id,
        P.atPos_atPos, P.atPos_congr_lr (by omega : 0 + 0 = 0)
          (by omega : 0 + (k' + 1 - 0) = k' + 1),
        P.atPos_comp, P.underCrossing_comp_cap hA hδ, P.atPos_smul,
        P.comp_smul_right, P.comp_smul_right]
      have hzig : P.comp (P.atPos (0 + 1) P.cup (k' - 0)
            (by omega : (0 + 1) + 0 + (k' - 0) = k' + 1)
            (by omega : (0 + 1) + 2 + (k' - 0) = (k' + 1) + 2))
          (P.atPos 0 P.cap (k' + 1) (by omega) (by omega)) = P.id (k' + 1) := by
        rw [P.atPos_congr_lr rfl (Nat.sub_zero k')]
        exact P.atPos_zig_right 0 k' (k' + 1) (by omega)
      rw [hzig, P.comp_id, pow_zero, mul_one]
    | succ j ih =>
      intro hj
      rw [P.passOverRightInv_succ A (j + 1),
        ← P.atPos_comp 0 (P.atPos (j + 1) (P.underCrossing A) 0 _ _)
          (P.atPos 0 (P.passOverRightInv A (j + 1)) 1 _ _) (k' + 1 - (j + 1))
          (by omega : 0 + ((j + 1) + 2) + (k' + 1 - (j + 1)) = (k' + 1) + 2)
          (by omega : 0 + ((j + 1) + 2) + (k' + 1 - (j + 1)) = (k' + 1) + 2)
          (by omega : 0 + (1 + (j + 2)) + (k' + 1 - (j + 1)) = (k' + 1) + 2),
        P.atPos_atPos, P.atPos_atPos,
        P.atPos_congr_lr (by omega : 0 + (j + 1) = j + 1)
          (by omega : 0 + (k' + 1 - (j + 1)) = k' - j),
        P.atPos_congr_lr (by omega : 0 + 0 = 0) (by omega : 1 + (k' + 1 - (j + 1)) = k' + 1 - j)]
      rw [P.underCrossing_eq_overCrossing_inv, P.overCrossing_def, inv_inv,
        P.atPos_add, P.atPos_smul, P.atPos_smul, P.atPos_id]
      simp only [P.comp_add_left, P.comp_add_right, P.comp_smul_left, P.comp_smul_right,
        P.id_comp]
      rw [tq_uncappable_passOverRightInv_inv_term P hA hδ hj f hcap, smul_zero, zero_add]
      rw [← P.atPos_comp (j + 1) P.cap P.cup (k' - j) (by omega)
          (by omega : (j + 1) + 0 + (k' - j) = k' + 1) (by omega),
        ← P.comp_assoc (P.atPos (j + 2) P.cup (k' - (j + 1)) _ _),
        ← P.comp_assoc (P.atPos (j + 2) P.cup (k' - (j + 1)) _ _),
        ← P.comp_assoc (P.atPos (j + 2) P.cup (k' - (j + 1)) _ _)]
      have hzig : P.comp (P.atPos (j + 2) P.cup (k' - (j + 1)) (by omega)
            (by omega : (j + 2) + 2 + (k' - (j + 1)) = (k' + 1) + 2))
          (P.atPos (j + 1) P.cap (k' - j) (by omega) (by omega)) = P.id (k' + 1) := by
        rw [P.atPos_congr_lr rfl (show k' - (j + 1) = k' - 1 - j by omega),
          P.atPos_congr_lr rfl (show k' - j = k' - 1 - j + 1 by omega)]
        exact P.atPos_zig_right (j + 1) (k' - 1 - j) (k' + 1) (by omega)
      rw [hzig, P.id_comp, P.comp_assoc, ih (by omega), smul_smul]
      congr 1; rw [pow_succ]; ring
  have hfin := hgen k' le_rfl
  rw [P.atPos_congr_lr rfl (Nat.sub_self k'),
    P.atPos_congr_lr rfl (Nat.add_sub_cancel_left k' 1)] at hfin
  simpa only [Nat.add_sub_cancel] using hfin

end UnshadedPlanarAlgebra

end Papers.arxiv_0808_0764

end
