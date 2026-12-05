module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Covert, Derrick Hart, Alex Iosevich,
   Ignacio Uriarte-Tuero, "An analog of the Furstenberg-Katznelson-Weiss theorem on triangles in
   sets of positive density in finite field geometries", arXiv:0804.4894 (v1),
   https://arxiv.org/abs/0804.4894. Original paper copyright (c) 2008 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.FiniteFieldDistance.Basic
public import Mathlib.Algebra.Field.ZMod
public import Papers.arxiv_0804_4894.Defs

import PaperLib.Combinatorics.PlanarDistance.Circle
import PaperLib.Combinatorics.PlanarDistance.Fourier
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Nat.Prime.Basic
import Papers.arxiv_0804_4894.CircleFourierExtremum

/-!
# Counterexamples for the $L^2$ Sphere Intersection and Hinge Estimates

This module formalizes compiling counterexamples on canonical finite-field carriers under all
standing hypotheses of `arXiv:0804.4894v1` (`ringChar F ≠ 2`, arbitrarily large `q`), showing
why the `O(q |E|)` hinge error bound and the `≤ 8 q |E|` sphere-intersection bound fail as
originally stated (see `SimplexErrata.lean` for the `SO_d` simplex counterexamples).

## Main declarations

- `Papers.«arxiv-0804.4894».erratum_lemma_icantasteit_counterexample`: counterexample to
  `∑_{x ∈ E} |E ∩ S_a(x)|^2 ≤ 8 q |E|` for arbitrarily large prime `p` (`E = univ`, `a = 1`).
- `Papers.«arxiv-0804.4894».erratum_theorem_whatwereallyprove_counterexample`: counterexample to
  `hingeCount E a b = |E|^3 / q^2 + O(q |E|)` for arbitrarily large prime `p` using a union of
  `(p + 1) / 2` parallel lines `E = A × F_p`.

## Source correspondence

`main.tex` (`arXiv:0804.4894v1`):
- Theorem 2.2 (lines 203–205): fails with `O(q |E|)` error term.
- Lemma 3.3 (lines 319–321): fails with `≤ 8 q |E|` RHS.

## Formalization notes

See `Papers/arxiv-0804.4894/README.md` (`## Formalization Notes`) for detailed statements and
repairs.
-/

public section

namespace Papers.arxiv_0804_4894

open PaperLib.FiniteFieldDistance


/-! ### Counterexample to `8 q |E|` in Lemma 3.3 -/

section Lemma33Counterexample

/-- For arbitrarily large `q₀ : ℕ`, taking `F = ZMod p` for a prime `p ≥ max q₀ 11`,
`E = Finset.univ`, and `a = 1 ≠ 0` gives `8 * q * |E| < ∑ x ∈ E, |E ∩ sphereAt 2 x 1| ^ 2`,
disproving the `≤ 8 q |E|` estimate for sufficiently large `q`. -/
theorem erratum_lemma_icantasteit_counterexample (q₀ : ℕ) :
    ∃ (p : ℕ) (_ : Fact p.Prime), q₀ ≤ p ∧ ringChar (ZMod p) ≠ 2 ∧
      ∃ (E : Finset (Fin 2 → ZMod p)) (a : ZMod p), a ≠ 0 ∧
        8 * (Fintype.card (ZMod p) : ℝ) * (E.card : ℝ) <
          ∑ x ∈ E, ((E ∩ sphereAt 2 x a).card : ℝ) ^ 2 := by
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes (max q₀ 11)
  have : Fact p.Prime := ⟨hp_prime⟩
  have hq0 : q₀ ≤ p := le_trans (le_max_left _ _) hp_ge
  have hp11 : 11 ≤ p := le_trans (le_max_right _ _) hp_ge
  have hchar : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    omega
  refine ⟨p, inferInstance, hq0, hchar, Finset.univ, 1, one_ne_zero, ?_⟩
  have hE : (Finset.univ : Finset (Fin 2 → ZMod p)).card = p ^ 2 := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card]
  have hS : p - 1 ≤ (sphere 2 (1 : ZMod p)).card := by
    have hcard :
        (sphere 2 (1 : ZMod p)).card = (PlanarDistance.planarCircle (1 : ZMod p)).card := by
      refine Finset.card_equiv (finTwoArrowEquiv (ZMod p)) fun x ↦ ?_
      rw [PlanarDistance.mem_planarCircle_iff, mem_sphere_iff,
        quadNormSq_fin_two_eq_planarNormSq]
      rfl
    have hsub := PlanarDistance.sub_one_le_card_planarCircle_of_ne_zero hchar
      (one_ne_zero : (1 : ZMod p) ≠ 0)
    rw [ZMod.card] at hsub
    omega
  have hterm (x : Fin 2 → ZMod p) :
      p - 1 ≤ ((Finset.univ : Finset (Fin 2 → ZMod p)) ∩ sphereAt 2 x 1).card := by
    rw [Finset.univ_inter, card_sphereAt]
    exact hS
  have hsum_nat :
      8 * p * p ^ 2 <
        ∑ x ∈ (Finset.univ : Finset (Fin 2 → ZMod p)),
          ((Finset.univ ∩ sphereAt 2 x (1 : ZMod p)).card) ^ 2 := by
    have hlow : p ^ 2 * (p - 1) ^ 2 ≤
        ∑ x ∈ (Finset.univ : Finset (Fin 2 → ZMod p)),
          ((Finset.univ ∩ sphereAt 2 x (1 : ZMod p)).card) ^ 2 := by
      calc p ^ 2 * (p - 1) ^ 2
          = ∑ _x ∈ (Finset.univ : Finset (Fin 2 → ZMod p)), (p - 1) ^ 2 := by
            rw [Finset.sum_const, hE, smul_eq_mul]
        _ ≤ ∑ x ∈ (Finset.univ : Finset (Fin 2 → ZMod p)),
              ((Finset.univ ∩ sphereAt 2 x (1 : ZMod p)).card) ^ 2 :=
            Finset.sum_le_sum fun x _ ↦ Nat.pow_le_pow_left (hterm x) 2
    have hineq : 8 * p * p ^ 2 < p ^ 2 * (p - 1) ^ 2 := by
      have h1 : 8 * p < (p - 1) ^ 2 := by
        zify [show 1 ≤ p by omega]
        nlinarith
      calc 8 * p * p ^ 2 = p ^ 2 * (8 * p) := by ring
        _ < p ^ 2 * (p - 1) ^ 2 := Nat.mul_lt_mul_of_pos_left h1 (by positivity)
    exact lt_of_lt_of_le hineq hlow
  have hsum_real :
      (8 * p * p ^ 2 : ℝ) <
        ((∑ x ∈ (Finset.univ : Finset (Fin 2 → ZMod p)),
          ((Finset.univ ∩ sphereAt 2 x (1 : ZMod p)).card) ^ 2 : ℕ) : ℝ) := by
    exact_mod_cast hsum_nat
  push_cast at hsum_real
  rwa [ZMod.card, hE, Nat.cast_pow]

end Lemma33Counterexample

/-! ### Counterexample to `O(q |E|)` in Theorem 2.2 -/

section Theorem22Counterexample

private lemma coef_lb_5000 {q X A : ℝ} (hq : 5000 ≤ q) (hX : 1 / 2 - 5 / q ≤ X)
    (hA : 1 / Real.pi ^ 2 - 1 / q ^ 2 ≤ A) :
    1 / 300 ≤ (2 * X + 4) * A - 1 / 2 := by
  have hq_pos : 0 < q := by linarith
  have h10 : 10 / q = 2 * (5 / q) := by ring
  have h2X4 : 5 - 10 / q ≤ 2 * X + 4 := by linarith [h10]
  have h510 : 0 ≤ 5 - 10 / q := by
    have : 10 / q ≤ 5 := by
      rw [div_le_iff₀ hq_pos]
      linarith
    linarith
  have ha_nonneg : 0 ≤ 1 / Real.pi ^ 2 - 1 / q ^ 2 := by
    have hpi4 : Real.pi < 4 := Real.pi_lt_four
    have h1 : 1 / (16 : ℝ) ≤ 1 / Real.pi ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [Real.pi_pos]
    have h2 : 1 / q ^ 2 ≤ 1 / (16 : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith
  have hprod : (5 - 10 / q) * (1 / Real.pi ^ 2 - 1 / q ^ 2) ≤ (2 * X + 4) * A :=
    mul_le_mul h2X4 hA ha_nonneg (by linarith)
  have hpi_ub : Real.pi < 3.15 := Real.pi_lt_d2
  have hpi_lb : 3 < Real.pi := Real.pi_gt_three
  have h5pi : 5 / (3.15 : ℝ) ^ 2 ≤ 5 / Real.pi ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [Real.pi_pos]
  have h10q : 10 / (Real.pi ^ 2 * q) ≤ 10 / (9 * 5000) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have h5q2 : 5 / q ^ 2 ≤ 5 / (5000 : ℝ) ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hexp :
      (5 - 10 / q) * (1 / Real.pi ^ 2 - 1 / q ^ 2) =
        5 / Real.pi ^ 2 - 10 / (Real.pi ^ 2 * q) - 5 / q ^ 2 + 10 / q ^ 3 := by
    field_simp [hq_pos.ne', Real.pi_ne_zero]
    ring
  have h10q3 : 0 ≤ 10 / q ^ 3 := by positivity
  linarith [show (1 : ℝ) / 300 + 1 / 2 ≤ 5 / (3.15 : ℝ) ^ 2 - 10 / (9 * 5000) -
      5 / (5000 : ℝ) ^ 2 by norm_num]

private lemma hinge_excess_of_bounds {C q Ecard D H : ℝ}
    (hq_pos : 0 < q) (hE_pos : 0 < Ecard) (hE_sq_le : Ecard ≤ q ^ 2)
    (h2E : q ^ 2 ≤ 2 * Ecard) (hsqrt_gt : (|C| + 2) * 300 < Real.sqrt q)
    (hΔ_lb : q ^ 2 * Real.sqrt q * (1 / 300) - q ^ 2 ≤ D - Ecard ^ 2 / q)
    (hhinge_cs : D ^ 2 ≤ Ecard * H) :
    C * q * Ecard < |H - Ecard ^ 3 / q ^ 2| := by
  have h300 : 300 ≤ Real.sqrt q := by linarith [abs_nonneg C]
  have hΔ_pos : 0 ≤ q ^ 2 * Real.sqrt q * (1 / 300) - q ^ 2 := by nlinarith [sq_nonneg q]
  let Δ : ℝ := D - Ecard ^ 2 / q
  have hΔ_nonneg : 0 ≤ Δ := le_trans hΔ_pos hΔ_lb
  have hD_eq : D = Ecard ^ 2 / q + Δ := by dsimp only [Δ]; ring
  have hsq_ge : (Ecard ^ 2 / q) ^ 2 + 2 * (Ecard ^ 2 / q) * Δ ≤ Ecard * H := by
    rw [hD_eq] at hhinge_cs; nlinarith [sq_nonneg Δ]
  have hdiv := div_le_div_of_nonneg_right hsq_ge hE_pos.le
  have hlhs_eq : ((Ecard ^ 2 / q) ^ 2 + 2 * (Ecard ^ 2 / q) * Δ) / Ecard =
      Ecard ^ 3 / q ^ 2 + (2 * Ecard / q) * Δ := by field_simp [hE_pos.ne', hq_pos.ne']
  have hrhs_eq : (Ecard * H) / Ecard = H := by field_simp [hE_pos.ne']
  have h2m_ge : q ≤ 2 * Ecard / q := (le_div_iff₀ hq_pos).mpr (by linarith)
  have hmul_ge : q * Δ ≤ (2 * Ecard / q) * Δ := mul_le_mul_of_nonneg_right h2m_ge hΔ_nonneg
  have hhinge_lb : Ecard ^ 3 / q ^ 2 + q * Δ ≤ H := by rw [hlhs_eq, hrhs_eq] at hdiv; linarith
  have hq_lb : q ^ 3 * (Real.sqrt q / 300 - 1) ≤ q * Δ := by
    calc q ^ 3 * (Real.sqrt q / 300 - 1) = q * (q ^ 2 * Real.sqrt q * (1 / 300) - q ^ 2) := by ring
      _ ≤ q * Δ := mul_le_mul_of_nonneg_left hΔ_lb hq_pos.le
  have h1 : (|C| + 1) * q ^ 3 < q ^ 3 * (Real.sqrt q / 300 - 1) := by
    have hrt : |C| + 1 < Real.sqrt q / 300 - 1 := by linarith
    exact (mul_lt_mul_of_pos_right hrt (pow_pos hq_pos 3)).trans_eq (by ring)
  have h2 : C * q * Ecard ≤ |C| * q ^ 3 := by
    calc C * q * Ecard ≤ |C| * q * Ecard := by gcongr; exact le_abs_self C
      _ ≤ |C| * q * q ^ 2 := by gcongr
      _ = |C| * q ^ 3 := by ring
  have h3 : |C| * q ^ 3 ≤ (|C| + 1) * q ^ 3 := by nlinarith [pow_pos hq_pos 3]
  exact lt_of_lt_of_le (by linarith) (le_abs_self _)

/-- For any constant `C : ℝ` and threshold `q₀ : ℕ`, there exist a prime `p ≥ q₀` with
`ringChar (ZMod p) ≠ 2`, a subset `E ⊆ (ZMod p)^2`, and nonzero `a, b : ZMod p` such that
`|hingeCount E a b - |E|^3 / p^2| > C * p * |E|`, refuting the `O(q |E|)` error bound. -/
theorem erratum_theorem_whatwereallyprove_counterexample (C : ℝ) (q₀ : ℕ) :
    ∃ (p : ℕ) (_ : Fact p.Prime), q₀ ≤ p ∧ ringChar (ZMod p) ≠ 2 ∧
      ∃ (E : Finset (Fin 2 → ZMod p)) (a b : ZMod p), a ≠ 0 ∧ b ≠ 0 ∧
        C * (Fintype.card (ZMod p) : ℝ) * (E.card : ℝ) <
          |(hingeCount E a b : ℝ) - (E.card : ℝ) ^ 3 / (Fintype.card (ZMod p) : ℝ) ^ 2| := by
  let B : ℕ := Nat.ceil ((|C| + 2) * 300)
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes (max q₀ (max 5000 (B ^ 2 + 1)))
  have : Fact p.Prime := ⟨hp_prime⟩
  have hq0 : q₀ ≤ p := le_trans (le_max_left _ _) hp_ge
  have hp5000 : 5000 ≤ p := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hp_ge
  have hpB : B ^ 2 + 1 ≤ p := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hp_ge
  have hchar : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    omega
  have hp_odd : p % 2 = 1 := by
    rw [ZMod.ringChar_zmod_n] at hchar
    rcases hp_prime.eq_two_or_odd with rfl | h
    · exact absurd rfl hchar
    · exact h
  let q : ℝ := (p : ℝ)
  have hq_pos : 0 < q := Nat.cast_pos.mpr hp_prime.pos
  have hsqrt_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq_pos
  have hq5000 : (5000 : ℝ) ≤ q := by dsimp only [q]; exact_mod_cast hp5000
  obtain ⟨a₀, ha₀⟩ := exists_max_circle_fourier_zmod_prime p hp5000
  let a : ZMod p := (a₀ : ZMod p)
  have ha : a ≠ 0 := a₀.ne_zero
  let m : ℕ := (p + 1) / 2
  have hm2 : 2 * m = p + 1 := by omega
  have hm_le : m ≤ p := by omega
  let A : Finset (ZMod p) := (Finset.range m).image (Nat.cast : ℕ → ZMod p)
  have hA_card : A.card = m := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro x hx y hy hxy
    rw [Finset.coe_range, Set.mem_Iio] at hx hy
    have hval := congrArg ZMod.val hxy
    rw [ZMod.val_natCast_of_lt (lt_of_lt_of_le hx hm_le),
      ZMod.val_natCast_of_lt (lt_of_lt_of_le hy hm_le)] at hval
    exact hval
  let E' : Finset (ZMod p × ZMod p) := A ×ˢ Finset.univ
  let E : Finset (Fin 2 → ZMod p) := E'.map (finTwoArrowEquiv (ZMod p)).symm.toEmbedding
  have hE_card : E.card = m * p := by
    rw [Finset.card_map, Finset.card_product, hA_card, Finset.card_univ, ZMod.card]
  have hE'_card : E'.card = m * p := by
    rw [Finset.card_product, hA_card, Finset.card_univ, ZMod.card]
  let e : AddChar (ZMod p) ℂ := ZMod.stdAddChar (N := p)
  have he : e.IsPrimitive := ZMod.isPrimitive_stdAddChar p
  let aHat : ZMod p → ℂ := fun k ↦ (p : ℂ)⁻¹ * ∑ x ∈ A, e (-(x * k))
  have haHat_zero : aHat 0 = (((m : ℝ) / q : ℝ) : ℂ) := by
    dsimp only [aHat]
    simp [hA_card, q, div_eq_inv_mul]
  have haHat_neg (k : ZMod p) : aHat (-k) = star (aHat k) := by
    dsimp only [aHat]
    rw [star_mul, star_inv₀, star_natCast, mul_comm, star_sum]
    congr 1
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    change _ = starRingEnd ℂ (e (-(x * k)))
    rw [← AddChar.map_neg_eq_conj, mul_neg, neg_neg]
  have hfE' (k m₁ : ZMod p) :
      PlanarDistance.planarFourier e (PlanarDistance.setIndicator E') (k, m₁) =
        if m₁ = 0 then aHat k else 0 := by
    rw [PlanarDistance.planarFourier_def, ZMod.card]
    have hsum :
        ∑ x : ZMod p × ZMod p,
            PlanarDistance.setIndicator E' x * e (-PlanarDistance.planarDot x (k, m₁)) =
          (∑ x₀ ∈ A, e (-(x₀ * k))) * ∑ x₁ : ZMod p, e (-(x₁ * m₁)) := by
      have hE'_sum :
          ∑ x : ZMod p × ZMod p,
              PlanarDistance.setIndicator E' x * e (-PlanarDistance.planarDot x (k, m₁)) =
            ∑ x ∈ E', e (-PlanarDistance.planarDot x (k, m₁)) := by
        rw [← Finset.sum_subset (Finset.subset_univ E')
          (fun x _ hx ↦ by simp [PlanarDistance.setIndicator_apply, hx])]
        exact Finset.sum_congr rfl fun x hx ↦ by simp [PlanarDistance.setIndicator_apply, hx]
      rw [hE'_sum, Finset.sum_product, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun x₀ _ ↦ Finset.sum_congr rfl fun x₁ _ ↦ ?_
      rw [PlanarDistance.planarDot_apply, neg_add, e.map_add_eq_mul]
    rw [hsum]
    have hsum1 : ∑ x₁ : ZMod p, e (-(x₁ * m₁)) = if m₁ = 0 then (p : ℂ) else 0 := by
      have hrew : ∑ x₁ : ZMod p, e (-(x₁ * m₁)) = ∑ x₁ : ZMod p, e (x₁ * (-m₁)) := by
        refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
        rw [mul_neg]
      rw [hrew, AddChar.sum_mulShift (-m₁) he]
      simp [ZMod.card]
    rw [hsum1]
    split_ifs with hm1
    · dsimp only [aHat]
      have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp_prime.ne_zero
      field_simp [hpC]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      ring_nf
    · simp
  have haHat_parseval : ∑ k : ZMod p, ‖aHat k‖ ^ 2 = (m : ℝ) / q := by
    have hsumC : ∑ k : ZMod p, aHat k * star (aHat k) = ((m : ℝ) / q : ℂ) := by
      have hterm (k : ZMod p) :
          aHat k * star (aHat k) =
            ((p : ℂ) ^ 2)⁻¹ * ∑ x ∈ A, ∑ y ∈ A, e ((y - x) * k) := by
        dsimp only [aHat]
        rw [star_mul, star_inv₀, star_natCast, star_sum]
        calc ((p : ℂ)⁻¹ * ∑ x ∈ A, e (-(x * k))) * ((∑ y ∈ A, star (e (-(y * k)))) * (p : ℂ)⁻¹)
            = ((p : ℂ) ^ 2)⁻¹ * ((∑ x ∈ A, e (-(x * k))) * ∑ y ∈ A, star (e (-(y * k)))) := by
              ring
          _ = ((p : ℂ) ^ 2)⁻¹ * ∑ x ∈ A, ∑ y ∈ A, e (-(x * k)) * star (e (-(y * k))) := by
              rw [Finset.sum_mul_sum]
          _ = ((p : ℂ) ^ 2)⁻¹ * ∑ x ∈ A, ∑ y ∈ A, e ((y - x) * k) := by
              congr 1
              refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
              change e (-(x * k)) * starRingEnd ℂ (e (-(y * k))) = e ((y - x) * k)
              rw [← AddChar.map_neg_eq_conj, neg_neg, ← e.map_add_eq_mul]
              congr 1
              ring
      simp_rw [hterm, ← Finset.mul_sum]
      rw [Finset.sum_comm]
      have hinner :
          ∑ x ∈ A, ∑ k : ZMod p, ∑ y ∈ A, e ((y - x) * k) = (m : ℂ) * (p : ℂ) := by
        have hstep (x : ZMod p) :
            ∑ k : ZMod p, ∑ y ∈ A, e ((y - x) * k) = ∑ y ∈ A, ∑ k : ZMod p, e (k * (y - x)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
          rw [mul_comm]
        simp_rw [hstep]
        have hsum_k (x y : ZMod p) :
            ∑ k : ZMod p, e (k * (y - x)) = if y = x then (p : ℂ) else 0 := by
          rw [AddChar.sum_mulShift (y - x) he]
          by_cases hxy : y = x
          · subst hxy
            simp [ZMod.card]
          · have hne : y - x ≠ 0 := sub_ne_zero.mpr hxy
            simp [hxy, hne]
        simp_rw [hsum_k]
        calc ∑ x ∈ A, ∑ y ∈ A, (if y = x then (p : ℂ) else 0)
            = ∑ x ∈ A, (p : ℂ) := Finset.sum_congr rfl fun x hx ↦ by simp [hx]
          _ = (m : ℂ) * (p : ℂ) := by
              rw [Finset.sum_const, hA_card, nsmul_eq_mul]
      rw [hinner]
      have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp_prime.ne_zero
      push_cast [q]
      field_simp [hpC]
    have hnorm (k : ZMod p) : aHat k * star (aHat k) = (‖aHat k‖ ^ 2 : ℂ) := by
      rw [RCLike.star_def, RCLike.mul_conj]
      simp
    simp_rw [hnorm] at hsumC
    apply Complex.ofReal_injective
    push_cast [q]
    exact hsumC
  have haHat_erase_le : ∑ k ∈ Finset.univ.erase (0 : ZMod p), ‖aHat k‖ ^ 2 ≤ 1 / 4 := by
    have hsplit := Finset.add_sum_erase (Finset.univ : Finset (ZMod p)) (fun k ↦ ‖aHat k‖ ^ 2)
      (Finset.mem_univ 0)
    rw [haHat_parseval] at hsplit
    have h0 : ‖aHat 0‖ ^ 2 = ((m : ℝ) / q) ^ 2 := by
      rw [haHat_zero, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [h0] at hsplit
    have hsub : ∑ k ∈ Finset.univ.erase (0 : ZMod p), ‖aHat k‖ ^ 2 =
        (m : ℝ) / q - ((m : ℝ) / q) ^ 2 := by linarith
    rw [hsub]
    nlinarith [sq_nonneg ((m : ℝ) / q - 1 / 2)]
  have haHat_one_lb : 1 / Real.pi - 1 / q ^ 2 ≤ ‖aHat 1‖ := by
    have hsum_geom : ∑ x ∈ A, e (-(x * 1)) =
        ∑ j ∈ Finset.range m, (Complex.exp (-(2 * Real.pi * Complex.I / p))) ^ j := by
      have hinj : ∀ j₁ ∈ (Finset.range m : Set ℕ), ∀ j₂ ∈ (Finset.range m : Set ℕ),
          ((j₁ : ℕ) : ZMod p) = ((j₂ : ℕ) : ZMod p) → j₁ = j₂ := by
        intro j₁ hj₁ j₂ hj₂ heq
        rw [Finset.coe_range, Set.mem_Iio] at hj₁ hj₂
        have hval := congrArg ZMod.val heq
        rw [ZMod.val_natCast_of_lt (lt_of_lt_of_le hj₁ hm_le),
          ZMod.val_natCast_of_lt (lt_of_lt_of_le hj₂ hm_le)] at hval
        exact hval
      dsimp only [A]
      rw [Finset.sum_image hinj]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_one]
      have hcast : (-((j : ℕ) : ZMod p)) = ((-j : ℤ) : ZMod p) := by simp
      rw [hcast, ZMod.stdAddChar_coe]
      push_cast
      rw [← Complex.exp_nat_mul]
      congr 1
      ring
    have haHat1_norm : ‖aHat 1‖ =
        q⁻¹ * ‖∑ j ∈ Finset.range m, (Complex.exp (-(2 * Real.pi * Complex.I / p))) ^ j‖ := by
      dsimp only [aHat]
      rw [hsum_geom, norm_mul, norm_inv, Complex.norm_natCast]
    rw [haHat1_norm]
    exact norm_exp_geom_sum_half_prime hp5000 hm2
  have hdist_diff :
      (((PlanarDistance.planarDistCount a E' E' : ℝ) - (E'.card : ℝ) ^ 2 / q : ℝ) : ℂ) =
        (p : ℂ) ^ 4 * ∑ m ∈ Finset.univ,
          PlanarDistance.planarFourier e (PlanarDistance.setIndicator E') (-m) *
            PlanarDistance.planarFourier e (PlanarDistance.setIndicator E') m *
            (PlanarDistance.planarFourier e (PlanarDistance.planarCircleIndicator a) m -
              if m = 0 then (p : ℂ)⁻¹ else 0) := by
    have h := PlanarDistance.planarDistCount_sub_eq_fourier_sum he a E' E'
    rw [ZMod.card] at h
    push_cast [q]
    simpa only [sq] using h
  have h1_ne_m1 : (1 : ZMod p) ≠ -1 := by
    intro h
    have h20 : (2 : ZMod p) = 0 := by linear_combination h
    have hdvd : p ∣ 2 := by
      rw [← ZMod.natCast_eq_zero_iff]
      exact_mod_cast h20
    have hle := Nat.le_of_dvd (by decide) hdvd
    omega
  have hre_lb :
      q ^ 2 * Real.sqrt q * (1 / 300) - q ^ 2 ≤
        (PlanarDistance.planarDistCount a E' E' : ℝ) - (E'.card : ℝ) ^ 2 / q := by
    have h0term :
        ‖(p : ℂ) ^ 4 * (PlanarDistance.planarFourier e (PlanarDistance.setIndicator E') (-0) *
            PlanarDistance.planarFourier e (PlanarDistance.setIndicator E') 0 *
            (PlanarDistance.planarFourier e (PlanarDistance.planarCircleIndicator a) 0 -
              (p : ℂ)⁻¹))‖ ≤ q ^ 2 := by
      rw [neg_zero, show (0 : ZMod p × ZMod p) = (0, 0) from rfl, hfE' 0 0, ite_eq_left rfl,
        haHat_zero, norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_natCast]
      have hc0 : ‖PlanarDistance.planarFourier e (PlanarDistance.planarCircleIndicator a) (0, 0) -
          (p : ℂ)⁻¹‖ ≤ 1 / q ^ 2 := by
        change ‖PlanarDistance.planarFourier e (PlanarDistance.planarCircleIndicator a) 0 -
            (p : ℂ)⁻¹‖ ≤ 1 / q ^ 2
        have hcard :
            ((PlanarDistance.planarCircle a).card : ℂ) =
              (((p : ℤ) - quadraticChar (ZMod p) (-1) : ℤ) : ℂ) := by
          have hZ := PlanarDistance.card_planarCircle_eq_sub_quadraticChar hchar ha
          rw [ZMod.card] at hZ
          exact_mod_cast hZ
        rw [PlanarDistance.planarFourier_planarCircleIndicator_zero, ZMod.card, hcard]
        have hdiff_eq :
            ((((p : ℤ) - quadraticChar (ZMod p) (-1) : ℤ) : ℂ) / (p : ℂ) ^ 2 - (p : ℂ)⁻¹) =
              -(((quadraticChar (ZMod p) (-1) : ℤ) : ℂ) / (p : ℂ) ^ 2) := by
          have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp_prime.ne_zero
          push_cast
          field_simp [hpC]
          ring
        rw [hdiff_eq, norm_neg, norm_div, norm_pow, Complex.norm_natCast]
        have hχ1 : ‖((quadraticChar (ZMod p) (-1) : ℤ) : ℂ)‖ = 1 := by
          rcases quadraticChar_dichotomy (F := ZMod p) (neg_ne_zero.mpr one_ne_zero) with h | h <;>
            simp [h]
        rw [hχ1]
      have hhat0 : ‖(((m : ℝ) / q : ℝ) : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity),
          div_le_one hq_pos]
        dsimp only [q]
        exact_mod_cast hm_le
      calc q ^ 4 * (‖(((m : ℝ) / q : ℝ) : ℂ)‖ * ‖(((m : ℝ) / q : ℝ) : ℂ)‖ *
            ‖PlanarDistance.planarFourier e (PlanarDistance.planarCircleIndicator a) (0, 0) -
              (p : ℂ)⁻¹‖)
          ≤ q ^ 4 * (1 * 1 * (1 / q ^ 2)) := by gcongr
        _ = q ^ 2 := by field_simp [hq_pos.ne']
    let S_rest : Finset (ZMod p) := ((Finset.univ.erase (0 : ZMod p)).erase 1).erase (-1)
    have hsplit_sum :
        (PlanarDistance.planarDistCount a E' E' : ℝ) - (E'.card : ℝ) ^ 2 / q =
          ((p : ℂ) ^ 4 * (PlanarDistance.planarFourier e (PlanarDistance.setIndicator E') (-0) *
              PlanarDistance.planarFourier e (PlanarDistance.setIndicator E') 0 *
              (PlanarDistance.planarFourier e (PlanarDistance.planarCircleIndicator a) 0 -
                (p : ℂ)⁻¹))).re +
            2 * (q ^ 2 * Real.sqrt q) * ‖aHat 1‖ ^ 2 *
              (q * Real.sqrt q *
                (PlanarDistance.planarFourier e (PlanarDistance.planarCircleIndicator a)
                  (1, 0)).re) +
            ((p : ℂ) ^ 4 * ∑ k ∈ S_rest, (‖aHat k‖ ^ 2 : ℂ) *
              PlanarDistance.planarFourier e
                (PlanarDistance.planarCircleIndicator a) (k, 0)).re := by
      have hsum_m :
          ∑ m ∈ (Finset.univ : Finset (ZMod p × ZMod p)),
              PlanarDistance.planarFourier e (PlanarDistance.setIndicator E') (-m) *
                PlanarDistance.planarFourier e (PlanarDistance.setIndicator E') m *
                (PlanarDistance.planarFourier e (PlanarDistance.planarCircleIndicator a) m -
                  if m = 0 then (p : ℂ)⁻¹ else 0) =
            PlanarDistance.planarFourier e (PlanarDistance.setIndicator E') (-0) *
                PlanarDistance.planarFourier e (PlanarDistance.setIndicator E') 0 *
                (PlanarDistance.planarFourier e (PlanarDistance.planarCircleIndicator a) 0 -
                  (p : ℂ)⁻¹) +
              ∑ k ∈ Finset.univ.erase (0 : ZMod p),
                (‖aHat k‖ ^ 2 : ℂ) *
                  PlanarDistance.planarFourier e (PlanarDistance.planarCircleIndicator a)
                    (k, 0) := by
        rw [Fintype.sum_prod_type]
        have hinner (k : ZMod p) :
            ∑ m₁ : ZMod p,
                PlanarDistance.planarFourier e (PlanarDistance.setIndicator E') (-(k, m₁)) *
                  PlanarDistance.planarFourier e (PlanarDistance.setIndicator E') (k, m₁) *
                  (PlanarDistance.planarFourier e (PlanarDistance.planarCircleIndicator a)
                    (k, m₁) - if (k, m₁) = 0 then (p : ℂ)⁻¹ else 0) =
              PlanarDistance.planarFourier e (PlanarDistance.setIndicator E') (-(k, 0)) *
                  PlanarDistance.planarFourier e (PlanarDistance.setIndicator E') (k, 0) *
                  (PlanarDistance.planarFourier e (PlanarDistance.planarCircleIndicator a)
                    (k, 0) - if (k, (0 : ZMod p)) = 0 then (p : ℂ)⁻¹ else 0) := by
          refine Finset.sum_eq_single 0 (fun m₁ _ hm₁ ↦ ?_) (fun h ↦ absurd (Finset.mem_univ 0) h)
          rw [hfE' k m₁, ite_eq_right hm₁, mul_zero, zero_mul]
        simp_rw [hinner]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p))]
        congr 1
        · simp only [neg_zero, show ((0 : ZMod p), (0 : ZMod p)) = 0 from rfl, ↓reduceIte]
        · refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hk0 : k ≠ 0 := (Finset.mem_erase.mp hk).1
          have hkne0 : (k, (0 : ZMod p)) ≠ 0 := fun h ↦ hk0 (congrArg Prod.fst h)
          simp only [Prod.neg_mk, neg_zero, hfE', ↓reduceIte, haHat_neg, hkne0, sub_zero]
          have hconj : star (aHat k) * aHat k = (‖aHat k‖ ^ 2 : ℂ) := by
            rw [mul_comm, RCLike.star_def, RCLike.mul_conj]
            simp
          rw [hconj]
      have hk1 : (1 : ZMod p) ∈ Finset.univ.erase (0 : ZMod p) :=
        Finset.mem_erase.mpr ⟨one_ne_zero, Finset.mem_univ _⟩
      have hkm1 : (-1 : ZMod p) ∈ (Finset.univ.erase (0 : ZMod p)).erase 1 :=
        Finset.mem_erase.mpr ⟨h1_ne_m1.symm, Finset.mem_erase.mpr
          ⟨neg_ne_zero.mpr one_ne_zero, Finset.mem_univ _⟩⟩
      have hsplit_k :
          ∑ k ∈ Finset.univ.erase (0 : ZMod p),
              (‖aHat k‖ ^ 2 : ℂ) *
                PlanarDistance.planarFourier e (PlanarDistance.planarCircleIndicator a) (k, 0) =
            2 * (‖aHat 1‖ ^ 2 : ℂ) *
                PlanarDistance.planarFourier e (PlanarDistance.planarCircleIndicator a) (1, 0) +
              ∑ k ∈ S_rest,
                (‖aHat k‖ ^ 2 : ℂ) *
                  PlanarDistance.planarFourier e (PlanarDistance.planarCircleIndicator a)
                    (k, 0) := by
        rw [← Finset.add_sum_erase _ _ hk1, ← Finset.add_sum_erase _ _ hkm1]
        have hm1_eq :
            (‖aHat (-1)‖ ^ 2 : ℂ) *
                PlanarDistance.planarFourier e (PlanarDistance.planarCircleIndicator a) (-1, 0) =
              (‖aHat 1‖ ^ 2 : ℂ) *
                PlanarDistance.planarFourier e (PlanarDistance.planarCircleIndicator a) (1, 0) := by
          rw [haHat_neg 1, norm_star]
          have hsym := planarFourier_circle_symm e a (1, 0)
          rw [Prod.neg_mk, neg_zero] at hsym
          rw [hsym]
        rw [hm1_eq]
        dsimp only [S_rest]
        ring
      have hdist_re := congrArg Complex.re hdist_diff
      rw [Complex.ofReal_re] at hdist_re
      rw [hdist_re, hsum_m, hsplit_k, mul_add, mul_add, Complex.add_re, Complex.add_re,
        ← add_assoc]
      congr 1
      congr 1
      have h2_re :
          ((p : ℂ) ^ 4 * (2 * (‖aHat 1‖ ^ 2 : ℂ) *
              PlanarDistance.planarFourier e (PlanarDistance.planarCircleIndicator a) (1, 0))).re =
            2 * (q ^ 2 * Real.sqrt q) * ‖aHat 1‖ ^ 2 *
              (q * Real.sqrt q *
                (PlanarDistance.planarFourier e (PlanarDistance.planarCircleIndicator a)
                  (1, 0)).re) := by
        set c : ℝ :=
          (PlanarDistance.planarFourier e (PlanarDistance.planarCircleIndicator a) (1, 0)).re
        have hcf :
            PlanarDistance.planarFourier e (PlanarDistance.planarCircleIndicator a) (1, 0) =
              (c : ℂ) :=
          (planarFourier_circle_real e a (1, 0)).symm
        conv_lhs => rw [hcf]
        have hmul :
            (p : ℂ) ^ 4 * (2 * (‖aHat 1‖ ^ 2 : ℂ) * (c : ℂ)) =
              (((p : ℝ) ^ 4 * (2 * ‖aHat 1‖ ^ 2 * c) : ℝ) : ℂ) := by
          push_cast
          ring
        rw [hmul, Complex.ofReal_re]
        dsimp only [q]
        have hsq : Real.sqrt (p : ℝ) ^ 2 = (p : ℝ) := Real.sq_sqrt (Nat.cast_nonneg p)
        have hpow : (p : ℝ) ^ 4 =
            (p : ℝ) ^ 2 * Real.sqrt (p : ℝ) * ((p : ℝ) * Real.sqrt (p : ℝ)) := by
          calc (p : ℝ) ^ 4 = (p : ℝ) ^ 3 * (p : ℝ) := by ring
            _ = (p : ℝ) ^ 3 * Real.sqrt (p : ℝ) ^ 2 := by rw [hsq]
            _ = (p : ℝ) ^ 2 * Real.sqrt (p : ℝ) * ((p : ℝ) * Real.sqrt (p : ℝ)) := by ring
        rw [hpow]
        ring
      exact h2_re
    have hrest_norm :
        |((p : ℂ) ^ 4 * ∑ k ∈ S_rest, (‖aHat k‖ ^ 2 : ℂ) *
            PlanarDistance.planarFourier e (PlanarDistance.planarCircleIndicator a)
              (k, 0)).re| ≤
          q ^ 2 * Real.sqrt q * (1 / 2 - 4 * ‖aHat 1‖ ^ 2) := by
      have h1 := Complex.abs_re_le_norm
        ((p : ℂ) ^ 4 * ∑ k ∈ S_rest, (‖aHat k‖ ^ 2 : ℂ) *
          PlanarDistance.planarFourier e (PlanarDistance.planarCircleIndicator a) (k, 0))
      have hsum_rest :
          ∑ k ∈ S_rest, ‖aHat k‖ ^ 2 ≤ 1 / 4 - 2 * ‖aHat 1‖ ^ 2 := by
        have hk1 : (1 : ZMod p) ∈ Finset.univ.erase (0 : ZMod p) :=
          Finset.mem_erase.mpr ⟨one_ne_zero, Finset.mem_univ _⟩
        have hkm1 : (-1 : ZMod p) ∈ (Finset.univ.erase (0 : ZMod p)).erase 1 :=
          Finset.mem_erase.mpr ⟨h1_ne_m1.symm, Finset.mem_erase.mpr
            ⟨neg_ne_zero.mpr one_ne_zero, Finset.mem_univ _⟩⟩
        have hsp :
            ∑ k ∈ Finset.univ.erase (0 : ZMod p), ‖aHat k‖ ^ 2 =
              2 * ‖aHat 1‖ ^ 2 + ∑ k ∈ S_rest, ‖aHat k‖ ^ 2 := by
          rw [← Finset.add_sum_erase _ _ hk1, ← Finset.add_sum_erase _ _ hkm1, haHat_neg 1,
            norm_star]
          dsimp only [S_rest]
          ring
        linarith
      have hnorm_bound :
          ‖(p : ℂ) ^ 4 * ∑ k ∈ S_rest, (‖aHat k‖ ^ 2 : ℂ) *
              PlanarDistance.planarFourier e (PlanarDistance.planarCircleIndicator a) (k, 0)‖ ≤
            q ^ 2 * Real.sqrt q * (1 / 2 - 4 * ‖aHat 1‖ ^ 2) := by
        rw [norm_mul, norm_pow, Complex.norm_natCast]
        calc q ^ 4 *
              ‖∑ k ∈ S_rest, (‖aHat k‖ ^ 2 : ℂ) *
                PlanarDistance.planarFourier e (PlanarDistance.planarCircleIndicator a) (k, 0)‖
            ≤ q ^ 4 * ∑ k ∈ S_rest,
                ‖(‖aHat k‖ ^ 2 : ℂ)‖ *
                  ‖PlanarDistance.planarFourier e (PlanarDistance.planarCircleIndicator a)
                    (k, 0)‖ := by
              gcongr
              refine (norm_sum_le _ _).trans_eq ?_
              refine Finset.sum_congr rfl fun k _ ↦ norm_mul _ _
          _ ≤ q ^ 4 * ∑ k ∈ S_rest, ‖aHat k‖ ^ 2 * (2 / (q * Real.sqrt q)) := by
              gcongr with k hk
              · rw [norm_pow, Complex.norm_real, Real.norm_eq_abs,
                  abs_of_nonneg (norm_nonneg _)]
              · have hk0 : k ≠ 0 := by
                  have hk1 := Finset.mem_erase.mp hk
                  have hk2 := Finset.mem_erase.mp hk1.2
                  exact (Finset.mem_erase.mp hk2.2).1
                have hk0' : (k, (0 : ZMod p)) ≠ 0 := fun h ↦ hk0 (congrArg Prod.fst h)
                have hle := PlanarDistance.norm_planarFourier_planarCircleIndicator_le hchar he ha
                  hk0'
                rwa [ZMod.card] at hle
          _ = q ^ 4 * (2 / (q * Real.sqrt q)) * ∑ k ∈ S_rest, ‖aHat k‖ ^ 2 := by
              rw [← Finset.sum_mul]; ring
          _ ≤ q ^ 4 * (2 / (q * Real.sqrt q)) * (1 / 4 - 2 * ‖aHat 1‖ ^ 2) := by
              gcongr
          _ = q ^ 2 * Real.sqrt q * (1 / 2 - 4 * ‖aHat 1‖ ^ 2) := by
              field_simp [hq_pos.ne', hsqrt_pos.ne']
              rw [Real.sq_sqrt hq_pos.le]
              ring
      exact h1.trans hnorm_bound
    have h0_re_lb :
        -q ^ 2 ≤
          ((p : ℂ) ^ 4 * (PlanarDistance.planarFourier e (PlanarDistance.setIndicator E') (-0) *
              PlanarDistance.planarFourier e (PlanarDistance.setIndicator E') 0 *
              (PlanarDistance.planarFourier e (PlanarDistance.planarCircleIndicator a) 0 -
                (p : ℂ)⁻¹))).re := by
      have h1 := abs_le.mp (Complex.abs_re_le_norm _ |>.trans h0term)
      exact h1.1
    have hrest_re_lb :
        -(q ^ 2 * Real.sqrt q * (1 / 2 - 4 * ‖aHat 1‖ ^ 2)) ≤
          ((p : ℂ) ^ 4 * ∑ k ∈ S_rest, (‖aHat k‖ ^ 2 : ℂ) *
            PlanarDistance.planarFourier e (PlanarDistance.planarCircleIndicator a)
              (k, 0)).re :=
      (abs_le.mp hrest_norm).1
    let X : ℝ := q * Real.sqrt q *
      (PlanarDistance.planarFourier e (PlanarDistance.planarCircleIndicator a) (1, 0)).re
    have hX_lb : 1 / 2 - 5 / q ≤ X := by
      dsimp only [X]
      have hmul := mul_le_mul_of_nonneg_left ha₀ (by positivity : 0 ≤ q * Real.sqrt q)
      have hc : q * Real.sqrt q * ((1 / 2 - 5 / q) / (q * Real.sqrt q)) = 1 / 2 - 5 / q := by
        field_simp [hq_pos.ne', hsqrt_pos.ne']
      rwa [hc] at hmul
    have haHat1_pos : 0 ≤ 1 / Real.pi - 1 / q ^ 2 := by
      have hpi4 : Real.pi < 4 := Real.pi_lt_four
      have h1 : 1 / (4 : ℝ) ≤ 1 / Real.pi := by
        rw [div_le_div_iff₀ (by positivity) Real.pi_pos]
        linarith
      have h2 : 1 / q ^ 2 ≤ 1 / (4 : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      linarith
    have haHat1_sq_lb : 1 / Real.pi ^ 2 - 1 / q ^ 2 ≤ ‖aHat 1‖ ^ 2 := by
      have hsq := pow_le_pow_left₀ haHat1_pos haHat_one_lb 2
      have h1 : (1 / Real.pi - 1 / q ^ 2) ^ 2 =
          1 / Real.pi ^ 2 - 2 / (Real.pi * q ^ 2) + 1 / q ^ 4 := by ring
      have hpi3 : 2 ≤ Real.pi := by linarith [Real.pi_gt_three]
      have h2 : 2 / (Real.pi * q ^ 2) ≤ 1 / q ^ 2 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      linarith [show 0 ≤ 1 / q ^ 4 by positivity]
    have hcoef_lb : 1 / 300 ≤ (2 * X + 4) * ‖aHat 1‖ ^ 2 - 1 / 2 :=
      coef_lb_5000 hq5000 hX_lb haHat1_sq_lb
    have hre_ge :
        q ^ 2 * Real.sqrt q * ((2 * X + 4) * ‖aHat 1‖ ^ 2 - 1 / 2) - q ^ 2 ≤
          (PlanarDistance.planarDistCount a E' E' : ℝ) - (E'.card : ℝ) ^ 2 / q := by
      rw [hsplit_sum]
      change _ ≤ _ + 2 * (q ^ 2 * Real.sqrt q) * ‖aHat 1‖ ^ 2 * X + _
      linarith
    have hmul_c :
        q ^ 2 * Real.sqrt q * (1 / 300) ≤
          q ^ 2 * Real.sqrt q * ((2 * X + 4) * ‖aHat 1‖ ^ 2 - 1 / 2) :=
      mul_le_mul_of_nonneg_left hcoef_lb (by positivity)
    linarith
  have hdist_eq : distCount a E E = PlanarDistance.planarDistCount a E' E' :=
    distCount_fin_two_eq_planarDistCount a E' E'
  have hhinge_cs : (distCount a E E : ℝ) ^ 2 ≤ (E.card : ℝ) * (hingeCount E a a : ℝ) := by
    have hsum_deg := sum_card_inter_sphereAt_eq_distCount E a
    have hhinge_sq : hingeCount E a a = ∑ x ∈ E, (E ∩ sphereAt 2 x a).card ^ 2 := by
      rw [hingeCount_eq_sum_card_inter_sphereAt]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [sq]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq E (fun _ ↦ (1 : ℝ))
      (fun x ↦ ((E ∩ sphereAt 2 x a).card : ℝ))
    have h1 : (∑ x ∈ E, (1 : ℝ) * ((E ∩ sphereAt 2 x a).card : ℝ)) = (distCount a E E : ℝ) := by
      simp only [one_mul]
      exact_mod_cast hsum_deg
    have h2 : (∑ _x ∈ E, (1 : ℝ) ^ 2) = (E.card : ℝ) := by
      simp
    have h3 : (∑ x ∈ E, ((E ∩ sphereAt 2 x a).card : ℝ) ^ 2) = (hingeCount E a a : ℝ) := by
      exact_mod_cast hhinge_sq.symm
    rwa [h1, h2, h3] at hcs
  have hB_ge : (|C| + 2) * 300 ≤ (B : ℝ) := Nat.le_ceil _
  have hsqrt_gt : (B : ℝ) < Real.sqrt q := by
    rw [← Real.sqrt_sq (Nat.cast_nonneg B)]
    apply Real.sqrt_lt_sqrt (by positivity)
    have hnat : B ^ 2 < p := by omega
    dsimp only [q]
    exact_mod_cast hnat
  have hsqrt_C : (|C| + 2) * 300 < Real.sqrt q := lt_of_le_of_lt hB_ge hsqrt_gt
  have hΔ_lb :
      q ^ 2 * Real.sqrt q * (1 / 300) - q ^ 2 ≤
        (distCount a E E : ℝ) - (E.card : ℝ) ^ 2 / q := by
    rwa [hdist_eq, hE_card, ← hE'_card]
  have hE_pos : (0 : ℝ) < (E.card : ℝ) := by
    rw [hE_card]
    have hm_pos : 0 < m := by omega
    exact_mod_cast Nat.mul_pos hm_pos hp_prime.pos
  have hE_sq_le : (E.card : ℝ) ≤ q ^ 2 := by
    have hnat : E.card ≤ p ^ 2 := by
      rw [hE_card, sq]
      exact Nat.mul_le_mul_right p hm_le
    dsimp only [q]
    exact_mod_cast hnat
  have h2E : q ^ 2 ≤ 2 * (E.card : ℝ) := by
    rw [hE_card]
    have hnat : p ^ 2 ≤ 2 * (m * p) := by
      have : p ≤ 2 * m := by omega
      calc p ^ 2 = p * p := sq p
        _ ≤ 2 * m * p := Nat.mul_le_mul_right p this
        _ = 2 * (m * p) := by ring
    dsimp only [q]
    exact_mod_cast hnat
  refine ⟨p, inferInstance, hq0, hchar, E, a, a, ha, ha, ?_⟩
  rw [ZMod.card]
  exact hinge_excess_of_bounds hq_pos hE_pos hE_sq_le h2E hsqrt_C hΔ_lb hhinge_cs

end Theorem22Counterexample

end Papers.arxiv_0804_4894
