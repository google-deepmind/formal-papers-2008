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

public import PaperLib.Combinatorics.PlanarDistance.Circle
public import PaperLib.Combinatorics.PlanarDistance.Fourier
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.ZMod.Defs
public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter

import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.NumberTheory.GaussSum

/-!
# Extremal Circle Fourier Coefficients and Half-Circle Exponential Sums

This module establishes the discrete Fourier symmetry/reality identities for planar circles, the
existence of a nonzero radius `a : (ZMod p)ˣ` with real `(1, 0)`-Fourier coefficient at least
`(1 / 2 - 5 / p) / (p * √p)` for primes `p ≥ 5000`, and the `1 / π - 1 / p^2` lower bound on the
half-circle root-of-unity geometric sum, supporting the parallel-lines counterexample in
`ErrataCounterexamples.lean`.

## Main declarations

- `Papers.«arxiv-0804.4894».planarFourier_circle_symm`: even symmetry of
  `PlanarDistance.planarFourier e (PlanarDistance.planarCircleIndicator a)`.
- `Papers.«arxiv-0804.4894».planarFourier_circle_real`: reality of
  `PlanarDistance.planarFourier e (PlanarDistance.planarCircleIndicator a)`.
- `Papers.«arxiv-0804.4894».exists_max_circle_fourier_zmod_prime`: second-moment extremum
  producing `a : (ZMod p)ˣ` with `(planarFourier ... (1, 0)).re ≥ (1 / 2 - 5 / p) / (p √p)`.
- `Papers.«arxiv-0804.4894».norm_exp_geom_sum_half_prime`: lower bound `1 / π - 1 / p^2` on the
  normalized `(p + 1) / 2`-term geometric sum at `exp (-2πi / p)`.

## Source correspondence

Supporting analysis for the counterexample to Theorem 2.2 documented in
`Papers/arxiv-0804.4894/README.md` (`## Formalization Notes`).

## Formalization notes

See `Papers/arxiv-0804.4894/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_0804_4894

section CircleFourierExtremum

/-- Even symmetry of the planar Fourier transform of `planarCircleIndicator a`. -/
theorem planarFourier_circle_symm {F : Type*} [CommRing F] [Fintype F] [DecidableEq F]
    (e : AddChar F ℂ) (a : F) (m : F × F) :
    PlanarDistance.planarFourier e (PlanarDistance.planarCircleIndicator a) (-m) =
      PlanarDistance.planarFourier e (PlanarDistance.planarCircleIndicator a) m := by
  simp only [PlanarDistance.planarFourier_def]
  congr 1
  refine Fintype.sum_equiv (Equiv.neg (F × F)) _ _ fun x ↦ ?_
  simp only [Equiv.neg_apply, PlanarDistance.planarCircleIndicator_neg,
    PlanarDistance.planarDot_neg_left, PlanarDistance.planarDot_neg_right, neg_neg]

/-- Reality of the planar Fourier transform of `planarCircleIndicator a`. -/
theorem planarFourier_circle_real {F : Type*} [CommRing F] [Fintype F] [DecidableEq F]
    (e : AddChar F ℂ) (a : F) (m : F × F) :
    ((PlanarDistance.planarFourier e (PlanarDistance.planarCircleIndicator a) m).re : ℂ) =
      PlanarDistance.planarFourier e (PlanarDistance.planarCircleIndicator a) m := by
  have hstar :
      star (PlanarDistance.planarFourier e (PlanarDistance.planarCircleIndicator a) m) =
        PlanarDistance.planarFourier e (PlanarDistance.planarCircleIndicator a) m := by
    rw [PlanarDistance.star_planarFourier]
    have hfun : (fun x ↦ star (PlanarDistance.planarCircleIndicator a x)) =
        PlanarDistance.planarCircleIndicator a := by
      ext x
      by_cases hx : PlanarDistance.planarNormSq x = a <;>
        simp [PlanarDistance.planarCircleIndicator_eq_ite, hx]
    rw [hfun, planarFourier_circle_symm]
  have him :
      (PlanarDistance.planarFourier e (PlanarDistance.planarCircleIndicator a) m).im = 0 := by
    rw [← Complex.conj_eq_iff_im]
    exact hstar
  exact Complex.ext rfl him.symm

/-- For every prime `p ≥ 5000`, there exists `a : (ZMod p)ˣ` whose `(1, 0)` circle Fourier
coefficient satisfies `(planarFourier ... (1, 0)).re ≥ (1 / 2 - 5 / p) / (p * √p)`. -/
theorem exists_max_circle_fourier_zmod_prime (p : ℕ) [Fact p.Prime] (hp : 5000 ≤ p) :
    ∃ a : (ZMod p)ˣ,
      (1 / 2 - 5 / (p : ℝ)) / ((p : ℝ) * Real.sqrt (p : ℝ)) ≤
        (PlanarDistance.planarFourier (ZMod.stdAddChar (N := p))
          (PlanarDistance.planarCircleIndicator (a : ZMod p)) (1, 0)).re := by
  have hp_prime : Nat.Prime p := Fact.out
  have hchar : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    omega
  let e : AddChar (ZMod p) ℂ := ZMod.stdAddChar (N := p)
  have he : e.IsPrimitive := ZMod.isPrimitive_stdAddChar p
  let q : ℝ := (p : ℝ)
  have hq_pos : 0 < q := Nat.cast_pos.mpr hp_prime.pos
  have hq5000 : (5000 : ℝ) ≤ q := by dsimp only [q]; exact_mod_cast hp
  have hsqrt_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq_pos
  have hq_card : (Fintype.card (ZMod p) : ℝ) = q := by rw [ZMod.card]
  have hq_cardC : (Fintype.card (ZMod p) : ℂ) = (p : ℂ) := by rw [ZMod.card]
  let χC := (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)
  have hχ1 : χC ≠ 1 :=
    (MulChar.ringHomComp_ne_one_iff Int.cast_injective).mpr (quadraticChar_ne_one hchar)
  have hχ2 : χC.IsQuadratic := (quadraticChar_isQuadratic (ZMod p)).comp (Int.castRingHom ℂ)
  have hG2 : gaussSum χC e ^ 2 = ((quadraticChar (ZMod p) (-1) : ℤ) : ℂ) * (p : ℂ) := by
    simpa [χC, MulChar.ringHomComp_apply, ZMod.card] using gaussSum_sq hχ1 hχ2 he
  let K : ZMod p → ℂ := fun a ↦
    ∑ r ∈ Finset.univ.erase (0 : ZMod p), e (a * r + (1 : ZMod p) / (4 * r))
  have h10 : ((1 : ZMod p), (0 : ZMod p)) ≠ 0 := by
    intro h
    exact one_ne_zero (congrArg Prod.fst h)
  have hf_eq (a : ZMod p) :
      PlanarDistance.planarFourier e (PlanarDistance.planarCircleIndicator a) (1, 0) =
        ((quadraticChar (ZMod p) (-1) : ℤ) : ℂ) / ((p : ℂ) ^ 2) * K a := by
    rw [PlanarDistance.planarFourier_planarCircleIndicator_eq_gaussSum_sum hchar he a (1, 0)]
    simp only [h10, ↓reduceIte, zero_add, hq_cardC]
    have hnorm1 : PlanarDistance.planarNormSq ((1 : ZMod p), (0 : ZMod p)) = 1 := by
      simp [PlanarDistance.planarNormSq_apply]
    rw [hnorm1, hG2]
    dsimp only [K]
    have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp_prime.ne_zero
    field_simp [hpC]
  let v : (ZMod p)ˣ → ℝ := fun a ↦
    q * Real.sqrt q *
      (PlanarDistance.planarFourier e (PlanarDistance.planarCircleIndicator (a : ZMod p)) (1, 0)).re
  have hv_bound (a : (ZMod p)ˣ) : |v a| ≤ 2 := by
    have hle := PlanarDistance.norm_planarFourier_planarCircleIndicator_le hchar he a.ne_zero h10
    rw [hq_card] at hle
    have hnorm :
        ‖PlanarDistance.planarFourier e
            (PlanarDistance.planarCircleIndicator (a : ZMod p)) (1, 0)‖ =
          |(PlanarDistance.planarFourier e
            (PlanarDistance.planarCircleIndicator (a : ZMod p)) (1, 0)).re| := by
      have hre := planarFourier_circle_real e (a : ZMod p) (1, 0)
      conv_lhs => rw [← hre]
      rw [Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm] at hle
    have hmul := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ q * Real.sqrt q)
    have hcancel : q * Real.sqrt q * (2 / (q * Real.sqrt q)) = 2 := by
      field_simp [hq_pos.ne', hsqrt_pos.ne']
    rw [hcancel] at hmul
    rw [show v a = q * Real.sqrt q *
      (PlanarDistance.planarFourier e (PlanarDistance.planarCircleIndicator (a : ZMod p))
        (1, 0)).re from rfl, abs_mul, abs_of_nonneg (by positivity)]
    exact hmul
  have hv_sq (a : (ZMod p)ˣ) : v a ^ 2 = q⁻¹ * ‖K (a : ZMod p)‖ ^ 2 := by
    have hre := planarFourier_circle_real e (a : ZMod p) (1, 0)
    have hnorm_v :
        ‖((q * Real.sqrt q : ℝ) : ℂ) *
            PlanarDistance.planarFourier e (PlanarDistance.planarCircleIndicator (a : ZMod p))
              (1, 0)‖ = |v a| := by
      rw [← hre, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs]
    have hnorm_eq :
        ‖((q * Real.sqrt q : ℝ) : ℂ) *
            PlanarDistance.planarFourier e (PlanarDistance.planarCircleIndicator (a : ZMod p))
              (1, 0)‖ ^ 2 =
          q⁻¹ * ‖K (a : ZMod p)‖ ^ 2 := by
      rw [hf_eq (a : ZMod p), norm_mul, norm_mul, mul_pow, mul_pow]
      have hqs : ‖((q * Real.sqrt q : ℝ) : ℂ)‖ ^ 2 = q ^ 3 := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_pow,
          Real.sq_sqrt hq_pos.le]
        ring
      have hε : ‖(((quadraticChar (ZMod p) (-1) : ℤ) : ℂ) / (p : ℂ) ^ 2)‖ ^ 2 = (q ^ 4)⁻¹ := by
        rw [norm_div, norm_pow, Complex.norm_natCast]
        have hnum : ‖((quadraticChar (ZMod p) (-1) : ℤ) : ℂ)‖ = 1 := by
          rcases quadraticChar_dichotomy (F := ZMod p) (neg_ne_zero.mpr one_ne_zero) with h | h <;>
            simp [h]
        rw [hnum, one_div, inv_pow, ← pow_mul]
      rw [hqs, hε]
      field_simp [hq_pos.ne']
    rw [← sq_abs (v a), ← hnorm_v, hnorm_eq]
  have hK0 : K 0 = -1 := by
    have h2 : (2 : ZMod p) ≠ 0 := Ring.two_ne_zero hchar
    have h4 : (4 : ZMod p) ≠ 0 := by
      rw [show (4 : ZMod p) = 2 * 2 by norm_num]
      exact mul_ne_zero h2 h2
    let φ : ZMod p ≃ ZMod p :=
      { toFun := fun r ↦ (4 * r)⁻¹
        invFun := fun u ↦ (4 * u)⁻¹
        left_inv := fun r ↦ by
          dsimp only
          rw [mul_inv_rev, inv_inv, mul_comm 4 r, mul_assoc, mul_inv_cancel₀ h4, mul_one]
        right_inv := fun u ↦ by
          dsimp only
          rw [mul_inv_rev, inv_inv, mul_comm 4 u, mul_assoc, mul_inv_cancel₀ h4, mul_one] }
    have hK0_sum : K 0 = ∑ u ∈ Finset.univ.erase (0 : ZMod p), e u := by
      dsimp only [K]
      have hrew :
          ∑ r ∈ Finset.univ.erase (0 : ZMod p), e (0 * r + 1 / (4 * r)) =
            ∑ r ∈ Finset.univ.erase (0 : ZMod p), e (φ r) := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        simp [φ, div_eq_mul_inv]
      rw [hrew]
      have h1 : e (φ 0) + ∑ r ∈ Finset.univ.erase (0 : ZMod p), e (φ r) = ∑ r : ZMod p, e (φ r) :=
        Finset.add_sum_erase _ (fun r ↦ e (φ r)) (Finset.mem_univ 0)
      have h2' : e 0 + ∑ u ∈ Finset.univ.erase (0 : ZMod p), e u = ∑ u : ZMod p, e u :=
        Finset.add_sum_erase _ e (Finset.mem_univ 0)
      have hφ0 : φ 0 = 0 := by simp [φ]
      rw [hφ0, φ.sum_comp e] at h1
      exact add_left_cancel (h1.trans h2'.symm)
    have he1 : e ≠ 1 := AddChar.mulShift_one e ▸ he (one_ne_zero : (1 : ZMod p) ≠ 0)
    have hfull : ∑ u : ZMod p, e u = 0 := AddChar.sum_eq_zero_of_ne_one he1
    have h2' : e 0 + ∑ u ∈ Finset.univ.erase (0 : ZMod p), e u = 0 := by
      rw [Finset.add_sum_erase _ e (Finset.mem_univ 0), hfull]
    rw [hK0_sum]
    linear_combination h2' - e.map_zero_eq_one
  have hsum_K : ∑ a : (ZMod p)ˣ, K (a : ZMod p) = 1 := by
    have htot : ∑ a : ZMod p, K a = 0 := by
      dsimp only [K]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun r hr ↦ ?_
      have hr0 : r ≠ 0 := (Finset.mem_erase.mp hr).1
      have hfac : ∑ a : ZMod p, e (a * r + 1 / (4 * r)) =
          e (1 / (4 * r)) * ∑ a : ZMod p, e (a * r) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [← e.map_add_eq_mul]
        ring_nf
      rw [hfac, AddChar.sum_mulShift r he]
      simp [hr0]
    have hsplit := Fintype.sum_eq_zero_add_sum_units K
    rw [htot, hK0] at hsplit
    linear_combination -hsplit
  have hsum_K_sq : ∑ a : (ZMod p)ˣ, ‖K (a : ZMod p)‖ ^ 2 = q * (q - 1) - 1 := by
    have htotC : ∑ a : ZMod p, K a * star (K a) = (p : ℂ) * ((p : ℂ) - 1) := by
      have hterm (a : ZMod p) :
          K a * star (K a) =
            ∑ r₁ ∈ Finset.univ.erase (0 : ZMod p),
              ∑ r₂ ∈ Finset.univ.erase (0 : ZMod p),
                e (1 / (4 * r₁) - 1 / (4 * r₂)) * e (a * (r₁ - r₂)) := by
        have hstar : star (K a) =
            ∑ r₂ ∈ Finset.univ.erase (0 : ZMod p), e (-(a * r₂ + 1 / (4 * r₂))) := by
          dsimp only [K]
          rw [star_sum]
          refine Finset.sum_congr rfl fun r₂ _ ↦ ?_
          change starRingEnd ℂ (e _) = _
          rw [← AddChar.map_neg_eq_conj]
        rw [hstar]
        dsimp only [K]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun r₁ _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r₂ _ ↦ ?_
        rw [← e.map_add_eq_mul, ← e.map_add_eq_mul]
        congr 1
        ring
      simp_rw [hterm]
      rw [Finset.sum_comm]
      calc ∑ r₁ ∈ Finset.univ.erase (0 : ZMod p),
            ∑ a : ZMod p, ∑ r₂ ∈ Finset.univ.erase (0 : ZMod p),
              e (1 / (4 * r₁) - 1 / (4 * r₂)) * e (a * (r₁ - r₂))
          = ∑ r₁ ∈ Finset.univ.erase (0 : ZMod p),
              ∑ r₂ ∈ Finset.univ.erase (0 : ZMod p),
                e (1 / (4 * r₁) - 1 / (4 * r₂)) * ∑ a : ZMod p, e (a * (r₁ - r₂)) := by
            refine Finset.sum_congr rfl fun r₁ _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun r₂ _ ↦ ?_
            rw [Finset.mul_sum]
        _ = ∑ r₁ ∈ Finset.univ.erase (0 : ZMod p), (p : ℂ) := by
            refine Finset.sum_congr rfl fun r₁ hr₁ ↦ ?_
            have hinner (r₂ : ZMod p) :
                e (1 / (4 * r₁) - 1 / (4 * r₂)) * ∑ a : ZMod p, e (a * (r₁ - r₂)) =
                  if r₂ = r₁ then (p : ℂ) else 0 := by
              rw [AddChar.sum_mulShift (r₁ - r₂) he]
              by_cases h : r₂ = r₁
              · subst h
                simp [ZMod.card]
              · have hne : r₁ - r₂ ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
                simp [h, hne]
            simp_rw [hinner]
            simp [hr₁]
        _ = (p : ℂ) * ((p : ℂ) - 1) := by
            rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
              ZMod.card, nsmul_eq_mul, Nat.cast_sub hp_prime.pos, Nat.cast_one, mul_comm]
    have hsplit := Fintype.sum_eq_zero_add_sum_units (fun a : ZMod p ↦ K a * star (K a))
    rw [htotC, hK0] at hsplit
    have hnorm (a : (ZMod p)ˣ) : K (a : ZMod p) * star (K (a : ZMod p)) =
        (‖K (a : ZMod p)‖ ^ 2 : ℂ) := by
      rw [RCLike.star_def, RCLike.mul_conj]
      simp
    simp_rw [hnorm] at hsplit
    have h1 : (-1 : ℂ) * star (-1 : ℂ) = 1 := by norm_num
    rw [h1] at hsplit
    apply Complex.ofReal_injective
    push_cast [q]
    linear_combination -hsplit
  have hsum_v_abs : |∑ a : (ZMod p)ˣ, v a| ≤ 1 := by
    have hsum_v_eq :
        (∑ a : (ZMod p)ˣ, v a : ℝ) =
          ((quadraticChar (ZMod p) (-1) : ℤ) : ℝ) / Real.sqrt q := by
      have hre_sum :
          (∑ a : (ZMod p)ˣ, v a : ℂ) =
            ((q * Real.sqrt q : ℝ) : ℂ) *
              (((quadraticChar (ZMod p) (-1) : ℤ) : ℂ) / (p : ℂ) ^ 2 *
                ∑ a : (ZMod p)ˣ, K (a : ZMod p)) := by
        have hv_c (a : (ZMod p)ˣ) :
            (v a : ℂ) =
              ((q * Real.sqrt q : ℝ) : ℂ) *
                PlanarDistance.planarFourier e (PlanarDistance.planarCircleIndicator (a : ZMod p))
                  (1, 0) := by
          dsimp only [v]
          rw [Complex.ofReal_mul, planarFourier_circle_real]
        simp_rw [hv_c, ← Finset.mul_sum, hf_eq, ← Finset.mul_sum]
      rw [hsum_K, mul_one] at hre_sum
      have him := congrArg Complex.re hre_sum
      simp only [Complex.re_sum, Complex.ofReal_re] at him
      have hrewR :
          q * Real.sqrt q * (((quadraticChar (ZMod p) (-1) : ℤ) : ℝ) / q ^ 2) =
            ((quadraticChar (ZMod p) (-1) : ℤ) : ℝ) / Real.sqrt q := by
        have hqp : q ≠ 0 := hq_pos.ne'
        have hsp : Real.sqrt q ≠ 0 := hsqrt_pos.ne'
        field_simp [hqp, hsp]
        rw [Real.sq_sqrt hq_pos.le]
      have hrew :
          ((q * Real.sqrt q : ℝ) : ℂ) *
              (((quadraticChar (ZMod p) (-1) : ℤ) : ℂ) / (p : ℂ) ^ 2) =
            ((((quadraticChar (ZMod p) (-1) : ℤ) : ℝ) / Real.sqrt q : ℝ) : ℂ) := by
        have h' := congrArg Complex.ofReal hrewR
        push_cast [q] at h' ⊢
        exact h'
      rw [hrew, Complex.ofReal_re] at him
      exact him
    rw [hsum_v_eq, abs_div]
    have hε : |((quadraticChar (ZMod p) (-1) : ℤ) : ℝ)| = 1 := by
      rcases quadraticChar_dichotomy (F := ZMod p) (neg_ne_zero.mpr one_ne_zero) with h | h <;>
        simp [h]
    rw [hε, abs_of_pos hsqrt_pos]
    have h1_le : (1 : ℝ) ≤ Real.sqrt q := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by linarith)
    exact div_le_one_of_le₀ h1_le hsqrt_pos.le
  have hsum_v_sq : ∑ a : (ZMod p)ˣ, v a ^ 2 = q - 1 - q⁻¹ := by
    simp_rw [hv_sq, ← Finset.mul_sum, hsum_K_sq]
    field_simp [hq_pos.ne']
  obtain ⟨a₀, _, ha₀⟩ := Finset.exists_max_image (Finset.univ : Finset (ZMod p)ˣ) v
    ⟨1, Finset.mem_univ _⟩
  refine ⟨a₀, ?_⟩
  let M : ℝ := v a₀
  have hM_bound : |M| ≤ 2 := hv_bound a₀
  have hM_ge : M ≥ 1 / 2 - 5 / q := by
    have hnonneg (a : (ZMod p)ˣ) : 0 ≤ (2 + v a) * (M - v a) := by
      have hva := abs_le.mp (hv_bound a)
      have hmax := ha₀ a (Finset.mem_univ a)
      exact mul_nonneg (by linarith) (by linarith)
    have hsum_nonneg : 0 ≤ ∑ a : (ZMod p)ˣ, (2 + v a) * (M - v a) :=
      Finset.sum_nonneg fun a _ ↦ hnonneg a
    have hcard_u : ((Finset.univ : Finset (ZMod p)ˣ).card : ℝ) = q - 1 := by
      rw [Finset.card_univ, Fintype.card_units, ZMod.card, Nat.cast_sub hp_prime.pos, Nat.cast_one]
    have hexpand :
        ∑ a : (ZMod p)ˣ, (2 + v a) * (M - v a) =
          2 * M * (q - 1) + (M - 2) * (∑ a : (ZMod p)ˣ, v a) - ∑ a : (ZMod p)ˣ, v a ^ 2 := by
      have hterm (a : (ZMod p)ˣ) : (2 + v a) * (M - v a) = 2 * M + (M - 2) * v a - v a ^ 2 := by
        ring
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
        nsmul_eq_mul, ← Finset.mul_sum, hcard_u]
      ring
    rw [hexpand, hsum_v_sq] at hsum_nonneg
    have hms_le : |(M - 2) * ∑ a : (ZMod p)ˣ, v a| ≤ 4 := by
      have h1 : |M - 2| ≤ 4 := by
        rcases abs_le.mp hM_bound with ⟨hml, hmr⟩
        rw [abs_le]
        constructor <;> linarith
      rw [abs_mul]
      calc |M - 2| * |∑ a : (ZMod p)ˣ, v a|
          ≤ 4 * 1 := mul_le_mul h1 hsum_v_abs (abs_nonneg _) (by norm_num)
        _ = 4 := mul_one 4
    have hms_upper : (M - 2) * ∑ a : (ZMod p)ˣ, v a ≤ 4 := (abs_le.mp hms_le).2
    have hq_inv : q⁻¹ ≤ 1 := by
      rw [inv_le_one₀ hq_pos]
      linarith
    have hlin : 2 * M * (q - 1) ≥ q - 6 := by linarith
    have hq_mul : (q - 6) * q ≥ (1 / 2 - 5 / q) * 2 * (q - 1) * q := by
      have h1 : (q - 6) * q - (1 / 2 - 5 / q) * 2 * (q - 1) * q = 5 * q - 10 := by
        field_simp [hq_pos.ne']
        ring
      linarith [h1, hq5000]
    have hqm1 : 0 < q - 1 := by linarith
    have hmul_le : (1 / 2 - 5 / q) * (2 * (q - 1) * q) ≤ M * (2 * (q - 1) * q) := by
      have hlin_q : (q - 6) * q ≤ 2 * M * (q - 1) * q := by
        calc (q - 6) * q ≤ (2 * M * (q - 1)) * q :=
              mul_le_mul_of_nonneg_right hlin hq_pos.le
          _ = 2 * M * (q - 1) * q := by ring
      linarith
    exact le_of_mul_le_mul_right hmul_le (by positivity)
  have hv_def :
      (PlanarDistance.planarFourier e (PlanarDistance.planarCircleIndicator (a₀ : ZMod p))
        (1, 0)).re = M / (q * Real.sqrt q) := by
    dsimp only [M, v]
    field_simp [hq_pos.ne', hsqrt_pos.ne']
  rw [hv_def]
  exact div_le_div_of_nonneg_right hM_ge (by positivity)

/-- Lower bound `1 / π - 1 / p^2 ≤ p⁻¹ * ‖∑_{j < (p + 1) / 2} exp (-2πij / p)‖` for primes
`p ≥ 5000`. -/
theorem norm_exp_geom_sum_half_prime {p m : ℕ} (hp : 5000 ≤ p) (hm2 : 2 * m = p + 1) :
    1 / Real.pi - 1 / (p : ℝ) ^ 2 ≤
      (p : ℝ)⁻¹ * ‖∑ j ∈ Finset.range m, (Complex.exp (-(2 * Real.pi * Complex.I / p))) ^ j‖ := by
  let q : ℝ := (p : ℝ)
  have hq_pos : 0 < q := by dsimp only [q]; exact_mod_cast (by omega : 0 < p)
  have hq5000 : (5000 : ℝ) ≤ q := by dsimp only [q]; exact_mod_cast hp
  have hexp_re (θ : ℝ) : (Complex.exp ((θ : ℂ) * Complex.I)).re = Real.cos θ := by
    rw [Complex.exp_mul_I, Complex.add_re, Complex.mul_re, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin]
    simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have hexp_im (θ : ℝ) : (Complex.exp ((θ : ℂ) * Complex.I)).im = Real.sin θ := by
    rw [Complex.exp_mul_I, Complex.add_im, Complex.mul_im, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin]
    simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  let ζ : ℂ := Complex.exp (-(2 * Real.pi * Complex.I / p))
  have harg2 :
      (-(2 * Real.pi * Complex.I / p) : ℂ) = ((-(2 * Real.pi / q) : ℝ) : ℂ) * Complex.I := by
    push_cast [q]
    ring
  have hζ_ne : ζ ≠ 1 := by
    intro h1
    have him := congrArg Complex.im h1
    have hζ_im : ζ.im = -Real.sin (2 * Real.pi / q) := by
      dsimp only [ζ]
      rw [harg2, hexp_im, Real.sin_neg]
    rw [hζ_im, Complex.one_im] at him
    have hpos_arg : 0 < 2 * Real.pi / q := by positivity
    have hlt_pi : 2 * Real.pi / q < Real.pi := by
      rw [div_lt_iff₀ hq_pos]
      nlinarith [Real.pi_pos]
    have hsin_pos : 0 < Real.sin (2 * Real.pi / q) :=
      Real.sin_pos_of_pos_of_lt_pi hpos_arg hlt_pi
    linarith
  have hgeom := geom_sum_eq hζ_ne m
  have hζm : ζ ^ m = -Complex.exp (-(Real.pi * Complex.I / p)) := by
    dsimp only [ζ]
    rw [← Complex.exp_nat_mul]
    have hm_eq : (m : ℂ) * -(2 * ↑Real.pi * Complex.I / (p : ℂ)) =
        -(↑Real.pi * Complex.I) + -(↑Real.pi * Complex.I / (p : ℂ)) := by
      have hm2C : (2 : ℂ) * (m : ℂ) = (p : ℂ) + 1 := by exact_mod_cast hm2
      have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hpC]
      linear_combination -hm2C
    rw [hm_eq, Complex.exp_add, Complex.exp_neg, Complex.exp_pi_mul_I]
    ring
  have hnum_lb : 2 - Real.pi ^ 2 / (2 * q ^ 2) ≤ ‖ζ ^ m - 1‖ := by
    rw [hζm]
    have hneg : ‖-Complex.exp (-(Real.pi * Complex.I / p)) - 1‖ =
        ‖1 + Complex.exp (-(Real.pi * Complex.I / p))‖ := by
      rw [← norm_neg]
      congr 1
      ring
    rw [hneg]
    have hre_le := Complex.re_le_norm (1 + Complex.exp (-(Real.pi * Complex.I / p)))
    have harg1 : -(Real.pi * Complex.I / (p : ℂ)) = ((-(Real.pi / q) : ℝ) : ℂ) * Complex.I := by
      push_cast [q]
      ring
    have hre_eq : (1 + Complex.exp (-(Real.pi * Complex.I / p))).re =
        1 + Real.cos (Real.pi / q) := by
      rw [Complex.add_re, Complex.one_re, harg1, hexp_re, Real.cos_neg]
    rw [hre_eq] at hre_le
    have hcos_eq : 1 + Real.cos (Real.pi / q) = 2 - 2 * Real.sin (Real.pi / (2 * q)) ^ 2 := by
      have hdouble : Real.cos (Real.pi / q) = 1 - 2 * Real.sin (Real.pi / (2 * q)) ^ 2 := by
        have h := Real.cos_two_mul' (Real.pi / (2 * q))
        rw [show 2 * (Real.pi / (2 * q)) = Real.pi / q by ring] at h
        have hsq := Real.sin_sq_add_cos_sq (Real.pi / (2 * q))
        linarith
      linarith
    have hsin_nonneg : 0 ≤ Real.sin (Real.pi / (2 * q)) := by
      refine Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) ?_
      rw [div_le_iff₀ (by positivity)]
      nlinarith [Real.pi_pos]
    have hsin_le : Real.sin (Real.pi / (2 * q)) ≤ Real.pi / (2 * q) :=
      Real.sin_le (by positivity)
    have hsin_sq : Real.sin (Real.pi / (2 * q)) ^ 2 ≤ (Real.pi / (2 * q)) ^ 2 :=
      sq_le_sq' (by linarith) hsin_le
    have hbound : 2 - Real.pi ^ 2 / (2 * q ^ 2) ≤ 2 - 2 * Real.sin (Real.pi / (2 * q)) ^ 2 := by
      have : 2 * Real.sin (Real.pi / (2 * q)) ^ 2 ≤ 2 * (Real.pi / (2 * q)) ^ 2 := by linarith
      linarith [show 2 * (Real.pi / (2 * q)) ^ 2 = Real.pi ^ 2 / (2 * q ^ 2) by ring]
    linarith
  have hden_ub : ‖ζ - 1‖ ≤ 2 * Real.pi / q := by
    have hre : (ζ - 1).re = Real.cos (2 * Real.pi / q) - 1 := by
      dsimp only [ζ]
      rw [Complex.sub_re, Complex.one_re, harg2, hexp_re, Real.cos_neg]
    have him : (ζ - 1).im = -Real.sin (2 * Real.pi / q) := by
      dsimp only [ζ]
      rw [Complex.sub_im, Complex.one_im, harg2, hexp_im, Real.sin_neg, sub_zero]
    have hnorm_sq : ‖ζ - 1‖ ^ 2 = (2 * Real.sin (Real.pi / q)) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him]
      have hdouble : Real.cos (2 * Real.pi / q) = 1 - 2 * Real.sin (Real.pi / q) ^ 2 := by
        have h := Real.cos_two_mul' (Real.pi / q)
        rw [show 2 * (Real.pi / q) = 2 * Real.pi / q by ring] at h
        have hsq := Real.sin_sq_add_cos_sq (Real.pi / q)
        linarith
      have hsc := Real.sin_sq_add_cos_sq (2 * Real.pi / q)
      nlinarith [hdouble, hsc]
    have hsin_nonneg : 0 ≤ Real.sin (Real.pi / q) := by
      refine Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) ?_
      rw [div_le_iff₀ hq_pos]
      nlinarith [Real.pi_pos]
    have hnorm_eq : ‖ζ - 1‖ = 2 * Real.sin (Real.pi / q) := by
      rw [← Real.sqrt_sq (norm_nonneg _), hnorm_sq, Real.sqrt_sq (by positivity)]
    rw [hnorm_eq, mul_div_assoc]
    have hle := Real.sin_le (by positivity : 0 ≤ Real.pi / q)
    linarith
  have hden_pos : 0 < ‖ζ - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hζ_ne)
  have hdiv_ge : (2 - Real.pi ^ 2 / (2 * q ^ 2)) / (2 * Real.pi / q) ≤ ‖ζ ^ m - 1‖ / ‖ζ - 1‖ := by
    calc (2 - Real.pi ^ 2 / (2 * q ^ 2)) / (2 * Real.pi / q)
        ≤ ‖ζ ^ m - 1‖ / (2 * Real.pi / q) := div_le_div_of_nonneg_right hnum_lb (by positivity)
      _ ≤ ‖ζ ^ m - 1‖ / ‖ζ - 1‖ := div_le_div_of_nonneg_left (norm_nonneg _) hden_pos hden_ub
  have hrhs_ge :
      1 / Real.pi - 1 / q ^ 2 ≤ q⁻¹ * ((2 - Real.pi ^ 2 / (2 * q ^ 2)) / (2 * Real.pi / q)) := by
    have hrew : q⁻¹ * ((2 - Real.pi ^ 2 / (2 * q ^ 2)) / (2 * Real.pi / q)) =
        1 / Real.pi - Real.pi / (4 * q ^ 2) := by
      field_simp [hq_pos.ne', Real.pi_ne_zero]
      ring
    rw [hrew]
    have hpi4 : Real.pi / (4 * q ^ 2) ≤ 1 / q ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [Real.pi_lt_four]
    linarith
  rw [hgeom, norm_div]
  exact le_trans hrhs_ge (mul_le_mul_of_nonneg_left hdiv_ge (by positivity))

end CircleFourierExtremum

end Papers.arxiv_0804_4894
