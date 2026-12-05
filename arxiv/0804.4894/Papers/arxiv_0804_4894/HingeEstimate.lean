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

public import Papers.arxiv_0804_4894.Defs
public import Papers.arxiv_0804_4894.FourierAndSpheres

import PaperLib.Combinatorics.Additive.FiniteFieldDistance.SphereFourier
import PaperLib.FieldTheory.Finite.QuadraticInvolution

/-!
# Hinge Counting Estimates and Repaired $L^2$ Sphere Intersection Bound

This module formalizes Section 3 of `arXiv:0804.4894v1` (Proof of Theorem 2.2),
proving the Fourier representation of `hingeCount E a b`, the repaired $L^2$ sphere intersection
estimate (`sum_card_inter_sphereAt_sq_le`), the repaired hinge counting estimate
(`abs_hingeCount_sub_le`), and the positive lower bound (`hingeCount_ge_half_of_le`) whenever
`36 * q * √q ≤ |E|`.

## Main declarations

- `Papers.«arxiv-0804.4894».sum_card_inter_sphereAt_sq_le`: repaired Lemma 3.3 bound
  `∑ x ∈ E, |E ∩ sphereAt 2 x a|^2 ≤ 2 |E|^3 |S_a|^2 / q^4 + 8 q |E|`.
- `Papers.«arxiv-0804.4894».abs_hingeCount_sub_le`: repaired Theorem 2.2 bound
  `|hingeCount E a b - |E|^3 / q^2| ≤ 9 |E|^2 / √q + 6 q |E|`.
- `Papers.«arxiv-0804.4894».hingeCount_ge_half_of_le`: whenever `36 * q * √q ≤ |E|`,
  `hingeCount E a b ≥ |E|^3 / (2 q^2)`.

## Source correspondence

`main.tex` (`arXiv:0804.4894v1`):
- Section 3 (Eq. (3.1)–Eq. (3.6), lines 256–349): Fourier representation of `hingeCount`,
  Cauchy–Schwarz reduction to `∑ x ∈ E, |E ∩ S_a(x)|^2`.
- Lemma 3.3 (lines 319–335): repaired in `sum_card_inter_sphereAt_sq_le`.
- Theorem 2.2 (lines 203–205): repaired in `abs_hingeCount_sub_le` and `hingeCount_ge_half_of_le`.

## Formalization notes

See `Papers/arxiv-0804.4894/README.md` (`## Formalization Notes`): Lemma 3.3 omitted the
zero-frequency contribution `|E|^3 |S_a|^2 / q^4`, and Theorem 2.2 omitted the resulting
`O(|E|^2 / √q)` error term. Both are repaired here while preserving the threshold `|E| ≫ q^{3/2}`
needed for Theorem 1.1.
-/

public section

namespace Papers.arxiv_0804_4894

open PaperLib.FiniteFieldDistance

section HingeEstimates

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

private noncomputable def hingeProfile (E : Finset (Fin 2 → F)) (a : F) (x : Fin 2 → F) : ℂ :=
  if x ∈ E then ((E ∩ sphereAt 2 x a).card : ℂ) else 0

private lemma hingeProfile_sum_sq (E : Finset (Fin 2 → F)) (a : F) :
    ∑ x : Fin 2 → F, ‖hingeProfile E a x‖ ^ 2 =
      ∑ x ∈ E, ((E ∩ sphereAt 2 x a).card : ℝ) ^ 2 := by
  rw [← Finset.sum_subset (Finset.subset_univ E) (fun x _ hx ↦ by simp [hingeProfile, hx])]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  simp [hingeProfile, hx]

private lemma hingeProfile_sum (E : Finset (Fin 2 → F)) (a : F) :
    ∑ x : Fin 2 → F, hingeProfile E a x = (distCount a E E : ℂ) := by
  rw [← sum_card_inter_sphereAt_eq_distCount E a, Nat.cast_sum,
    ← Finset.sum_subset (Finset.subset_univ E) (fun x _ hx ↦ by simp [hingeProfile, hx])]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  simp [hingeProfile, hx]

private lemma card_inter_sphereAt_fourier_eq (e : AddChar F ℂ) (he : e.IsPrimitive)
    (E : Finset (Fin 2 → F)) (a : F) (x : Fin 2 → F) :
    ((E ∩ sphereAt 2 x a).card : ℂ) =
      (E.card : ℂ) * ((sphere 2 a).card : ℂ) / (Fintype.card F : ℂ) ^ 2 +
        (Fintype.card F : ℂ) ^ 2 *
          ∑ m ∈ Finset.univ.erase (0 : Fin 2 → F),
            e (x ⬝ᵥ m) * vecFourier e (finsetIndicator E) m *
              vecFourier e (sphereIndicator 2 a) m := by
  have hqC : (Fintype.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hq2C : (Fintype.card F : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 hqC
  have hind :
      ((E ∩ sphereAt 2 x a).card : ℂ) =
        ∑ y : Fin 2 → F, finsetIndicator E y * sphereIndicator 2 a (x - y) := by
    have hE :
        ((E ∩ sphereAt 2 x a).card : ℂ) = ∑ y ∈ E, sphereIndicator 2 a (x - y) := by
      have hcard : (E ∩ sphereAt 2 x a).card =
          ∑ y ∈ E, if quadNormSq (x - y) = a then (1 : ℕ) else 0 := by
        rw [← Finset.card_filter]
        congr 1
        ext y
        simp [mem_sphereAt_iff]
      rw [hcard, Nat.cast_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      by_cases hy : quadNormSq (x - y) = a <;> simp [sphereIndicator_eq_ite, hy]
    rw [hE, ← Finset.sum_subset (Finset.subset_univ E)
      (fun y _ hy ↦ by simp [finsetIndicator_apply, hy])]
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    simp [finsetIndicator_apply, hy]
  have hinv (y : Fin 2 → F) :
      sphereIndicator 2 a (x - y) =
        ∑ m : Fin 2 → F, e (m ⬝ᵥ (x - y)) * vecFourier e (sphereIndicator 2 a) m :=
    (vecFourier_inversion he (sphereIndicator 2 a) (x - y)).symm
  rw [hind]
  simp_rw [hinv]
  have hterm (y m : Fin 2 → F) :
      finsetIndicator E y * (e (m ⬝ᵥ (x - y)) * vecFourier e (sphereIndicator 2 a) m) =
        e (x ⬝ᵥ m) * (finsetIndicator E y * e (-(y ⬝ᵥ m))) *
          vecFourier e (sphereIndicator 2 a) m := by
    rw [dotProduct_sub, sub_eq_add_neg, e.map_add_eq_mul, dotProduct_comm m x,
      dotProduct_comm m y]
    ring
  calc ∑ y : Fin 2 → F,
          finsetIndicator E y *
            ∑ m : Fin 2 → F, e (m ⬝ᵥ (x - y)) * vecFourier e (sphereIndicator 2 a) m
      = ∑ y : Fin 2 → F, ∑ m : Fin 2 → F,
          e (x ⬝ᵥ m) * (finsetIndicator E y * e (-(y ⬝ᵥ m))) *
            vecFourier e (sphereIndicator 2 a) m := by
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun m _ ↦ hterm y m
    _ = ∑ m : Fin 2 → F,
          e (x ⬝ᵥ m) * (∑ y : Fin 2 → F, finsetIndicator E y * e (-(y ⬝ᵥ m))) *
            vecFourier e (sphereIndicator 2 a) m := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [← Finset.sum_mul, ← Finset.mul_sum]
    _ = (Fintype.card F : ℂ) ^ 2 *
          ∑ m : Fin 2 → F,
            e (x ⬝ᵥ m) * vecFourier e (finsetIndicator E) m *
              vecFourier e (sphereIndicator 2 a) m := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        have hf : ∑ y : Fin 2 → F, finsetIndicator E y * e (-(y ⬝ᵥ m)) =
            (Fintype.card F : ℂ) ^ 2 * vecFourier e (finsetIndicator E) m := by
          rw [vecFourier_def, ← mul_assoc, mul_inv_cancel₀ hq2C, one_mul]
        rw [hf]
        ring
    _ = (E.card : ℂ) * ((sphere 2 a).card : ℂ) / (Fintype.card F : ℂ) ^ 2 +
          (Fintype.card F : ℂ) ^ 2 *
            ∑ m ∈ Finset.univ.erase (0 : Fin 2 → F),
              e (x ⬝ᵥ m) * vecFourier e (finsetIndicator E) m *
                vecFourier e (sphereIndicator 2 a) m := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin 2 → F)), mul_add]
        congr 1
        simp only [dotProduct_zero, e.map_zero_eq_one, one_mul, vecFourier_finsetIndicator_zero,
          vecFourier_sphereIndicator_zero]
        field_simp [hq2C]

/-- **Repaired $L^2$ sphere-intersection estimate**: over a finite field of odd characteristic,
for any `E : Finset (Fin 2 → F)` and `a ≠ 0`,
`∑ x ∈ E, |E ∩ sphereAt 2 x a| ^ 2 ≤ 2 * |E| ^ 3 * |sphere 2 a| ^ 2 / q ^ 4 + 8 * q * |E|`. -/
theorem sum_card_inter_sphereAt_sq_le (hF : ringChar F ≠ 2) (E : Finset (Fin 2 → F))
    {a : F} (ha : a ≠ 0) :
    ∑ x ∈ E, ((E ∩ sphereAt 2 x a).card : ℝ) ^ 2 ≤
      2 * (E.card : ℝ) ^ 3 * ((sphere 2 a).card : ℝ) ^ 2 / (Fintype.card F : ℝ) ^ 4 +
        8 * (Fintype.card F : ℝ) * (E.card : ℝ) := by
  let e : AddChar F ℂ := AddChar.FiniteField.stdAddChar F
  have he : e.IsPrimitive := AddChar.FiniteField.isPrimitive_stdAddChar F
  let q : ℝ := (Fintype.card F : ℝ)
  have hq_pos : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  let A : ℂ := (E.card : ℂ) * ((sphere 2 a).card : ℂ) / (Fintype.card F : ℂ) ^ 2
  let c : (Fin 2 → F) → ℂ := fun m ↦
    if m = 0 then 0
    else (Fintype.card F : ℂ) ^ 2 * vecFourier e (finsetIndicator E) m *
      vecFourier e (sphereIndicator 2 a) m
  let B : (Fin 2 → F) → ℂ := fun x ↦ ∑ m : Fin 2 → F, e (x ⬝ᵥ m) * c m
  have hB_eq (x : Fin 2 → F) :
      ((E ∩ sphereAt 2 x a).card : ℂ) = A + B x := by
    rw [card_inter_sphereAt_fourier_eq e he E a x]
    congr 1
    dsimp only [B, c]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin 2 → F))]
    simp only [↓reduceIte, mul_zero, zero_add, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm0 : m ≠ 0 := (Finset.mem_erase.mp hm).1
    simp only [hm0, ↓reduceIte]
    ring
  have hpt (x : Fin 2 → F) :
      ((E ∩ sphereAt 2 x a).card : ℝ) ^ 2 ≤ 2 * ‖A‖ ^ 2 + 2 * ‖B x‖ ^ 2 := by
    have hnorm : ((E ∩ sphereAt 2 x a).card : ℝ) = ‖((E ∩ sphereAt 2 x a).card : ℂ)‖ := by
      rw [Complex.norm_natCast]
    rw [hnorm, hB_eq x]
    have htr : ‖A + B x‖ ≤ ‖A‖ + ‖B x‖ := norm_add_le _ _
    have hsq := pow_le_pow_left₀ (norm_nonneg _) htr 2
    nlinarith [sq_nonneg (‖A‖ - ‖B x‖)]
  have hA_sum :
      ∑ _x ∈ E, 2 * ‖A‖ ^ 2 =
        2 * (E.card : ℝ) ^ 3 * ((sphere 2 a).card : ℝ) ^ 2 / q ^ 4 := by
    have hA_norm : ‖A‖ = (E.card : ℝ) * ((sphere 2 a).card : ℝ) / q ^ 2 := by
      dsimp only [A, q]
      rw [norm_div, norm_mul, Complex.norm_natCast, Complex.norm_natCast, norm_pow,
        Complex.norm_natCast]
    rw [Finset.sum_const, nsmul_eq_mul, hA_norm]
    ring
  have hB_sum :
      ∑ x : Fin 2 → F, ‖B x‖ ^ 2 = (Fintype.card F : ℝ) ^ 2 * ∑ m : Fin 2 → F, ‖c m‖ ^ 2 := by
    have hsumC :
        ∑ x : Fin 2 → F, B x * star (B x) =
          (Fintype.card F : ℂ) ^ 2 * ∑ m : Fin 2 → F, c m * star (c m) := by
      have hterm (x : Fin 2 → F) :
          B x * star (B x) =
            ∑ m : Fin 2 → F, ∑ m' : Fin 2 → F, c m * star (c m') * e (x ⬝ᵥ (m - m')) := by
        have hstar : star (B x) = ∑ m' : Fin 2 → F, star (c m') * e (-(x ⬝ᵥ m')) := by
          dsimp only [B]
          rw [star_sum]
          refine Finset.sum_congr rfl fun m' _ ↦ ?_
          rw [star_mul']
          change starRingEnd ℂ (e (x ⬝ᵥ m')) * star (c m') = _
          rw [← AddChar.map_neg_eq_conj, mul_comm]
        rw [hstar]
        dsimp only [B]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m' _ ↦ ?_
        have heq : e (x ⬝ᵥ m) * e (-(x ⬝ᵥ m')) = e (x ⬝ᵥ (m - m')) := by
          rw [← e.map_add_eq_mul, dotProduct_sub]
          ring_nf
        calc (e (x ⬝ᵥ m) * c m) * (star (c m') * e (-(x ⬝ᵥ m')))
            = c m * star (c m') * (e (x ⬝ᵥ m) * e (-(x ⬝ᵥ m'))) := by ring
          _ = c m * star (c m') * e (x ⬝ᵥ (m - m')) := by rw [heq]
      simp_rw [hterm]
      rw [Finset.sum_comm]
      calc ∑ m : Fin 2 → F, ∑ x : Fin 2 → F, ∑ m' : Fin 2 → F,
              c m * star (c m') * e (x ⬝ᵥ (m - m'))
          = ∑ m : Fin 2 → F, ∑ m' : Fin 2 → F,
              c m * star (c m') * ∑ x : Fin 2 → F, e (x ⬝ᵥ (m - m')) := by
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun m' _ ↦ ?_
            rw [Finset.mul_sum]
        _ = ∑ m : Fin 2 → F, c m * star (c m) * (Fintype.card F : ℂ) ^ 2 := by
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            have hinner (m' : Fin 2 → F) :
                c m * star (c m') * ∑ x : Fin 2 → F, e (x ⬝ᵥ (m - m')) =
                  if m' = m then c m * star (c m) * (Fintype.card F : ℂ) ^ 2 else 0 := by
              rw [sum_addChar_dotProduct_eq_ite he (m - m')]
              by_cases hm : m' = m
              · subst hm
                simp
              · have hne : m - m' ≠ 0 := sub_ne_zero.mpr (Ne.symm hm)
                simp [hm, hne]
            simp_rw [hinner]
            simp
        _ = (Fintype.card F : ℂ) ^ 2 * ∑ m : Fin 2 → F, c m * star (c m) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun m _ ↦ by ring
    have hnorm (z : ℂ) : z * star z = (‖z‖ ^ 2 : ℂ) := by
      rw [RCLike.star_def, RCLike.mul_conj]
      simp
    simp_rw [hnorm] at hsumC
    apply Complex.ofReal_injective
    push_cast
    exact hsumC
  have hc_sum : q ^ 2 * ∑ m : Fin 2 → F, ‖c m‖ ^ 2 ≤ 4 * q * (E.card : ℝ) := by
    have hc_le (m : Fin 2 → F) :
        ‖c m‖ ^ 2 ≤ 4 * q * ‖vecFourier e (finsetIndicator E) m‖ ^ 2 := by
      by_cases hm : m = 0
      · subst hm
        dsimp only [c]
        rw [ite_eq_left rfl, norm_zero, zero_pow (by decide)]
        positivity
      · simp only [c, hm, ↓reduceIte, norm_mul, norm_pow, Complex.norm_natCast, mul_pow]
        have he1 : e ≠ 1 := AddChar.mulShift_one e ▸ he (one_ne_zero : (1 : F) ≠ 0)
        have hS := norm_vecFourier_sphereIndicator_le_rpow hF (by omega) he1 ha hm
        have hsq : (2 * q ^ (-((2 : ℝ) + 1) / 2)) ^ 2 = 4 / q ^ 3 := by
          rw [mul_pow, show (-((2 : ℝ) + 1) / 2) = -(3 / 2 : ℝ) by norm_num,
            ← Real.rpow_natCast (q ^ (-(3 / 2 : ℝ))) 2, ← Real.rpow_mul hq_pos.le,
            show -(3 / 2 : ℝ) * (2 : ℕ) = -3 by norm_num, Real.rpow_neg hq_pos.le,
            show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          ring
        have hS_sq : ‖vecFourier e (sphereIndicator 2 a) m‖ ^ 2 ≤ 4 / q ^ 3 :=
          (pow_le_pow_left₀ (norm_nonneg _) hS 2).trans_eq hsq
        calc ((q ^ 2) ^ 2 * ‖vecFourier e (finsetIndicator E) m‖ ^ 2) *
              ‖vecFourier e (sphereIndicator 2 a) m‖ ^ 2
            ≤ ((q ^ 2) ^ 2 * ‖vecFourier e (finsetIndicator E) m‖ ^ 2) * (4 / q ^ 3) := by
              gcongr
          _ = 4 * q * ‖vecFourier e (finsetIndicator E) m‖ ^ 2 := by
              field_simp [hq_pos.ne']
    calc q ^ 2 * ∑ m : Fin 2 → F, ‖c m‖ ^ 2
        ≤ q ^ 2 * ∑ m : Fin 2 → F, 4 * q * ‖vecFourier e (finsetIndicator E) m‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ ↦ hc_le m) (by positivity)
      _ = 4 * q ^ 3 * ∑ m : Fin 2 → F, ‖vecFourier e (finsetIndicator E) m‖ ^ 2 := by
          simp_rw [← Finset.mul_sum]
          ring
      _ = 4 * q ^ 3 * ((E.card : ℝ) / q ^ 2) := by
          rw [sum_norm_vecFourier_finsetIndicator_sq he E]
      _ = 4 * q * (E.card : ℝ) := by
          field_simp [hq_pos.ne']
  calc ∑ x ∈ E, ((E ∩ sphereAt 2 x a).card : ℝ) ^ 2
      ≤ ∑ x ∈ E, (2 * ‖A‖ ^ 2 + 2 * ‖B x‖ ^ 2) := Finset.sum_le_sum fun x _ ↦ hpt x
    _ = (∑ x ∈ E, 2 * ‖A‖ ^ 2) + 2 * ∑ x ∈ E, ‖B x‖ ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ (∑ x ∈ E, 2 * ‖A‖ ^ 2) + 2 * ∑ x : Fin 2 → F, ‖B x‖ ^ 2 :=
        add_le_add le_rfl
          (mul_le_mul_of_nonneg_left
            (Finset.sum_le_univ_sum_of_nonneg fun x ↦ sq_nonneg ‖B x‖) (by positivity))
    _ ≤ 2 * (E.card : ℝ) ^ 3 * ((sphere 2 a).card : ℝ) ^ 2 / q ^ 4 +
          2 * (4 * q * (E.card : ℝ)) := by
        rw [hA_sum]
        gcongr
        exact hB_sum.trans_le hc_sum
    _ = 2 * (E.card : ℝ) ^ 3 * ((sphere 2 a).card : ℝ) ^ 2 / q ^ 4 + 8 * q * (E.card : ℝ) := by
        ring

private lemma hingeCount_fourier_eq (e : AddChar F ℂ) (he : e.IsPrimitive)
    (E : Finset (Fin 2 → F)) (a b : F) :
    (hingeCount E a b : ℂ) =
      (distCount a E E : ℂ) * (E.card : ℂ) * ((sphere 2 b).card : ℂ) /
          (Fintype.card F : ℂ) ^ 2 +
        (Fintype.card F : ℂ) ^ 4 *
          ∑ m ∈ Finset.univ.erase (0 : Fin 2 → F),
            vecFourier e (hingeProfile E a) (-m) * vecFourier e (finsetIndicator E) m *
              vecFourier e (sphereIndicator 2 b) m := by
  have hqC : (Fintype.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hq2C : (Fintype.card F : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 hqC
  have hsum :
      (hingeCount E a b : ℂ) =
        ∑ x : Fin 2 → F, ∑ z : Fin 2 → F,
          hingeProfile E a x * finsetIndicator E z * sphereIndicator 2 b (x - z) := by
    rw [hingeCount_eq_sum_card_inter_sphereAt, Nat.cast_sum]
    simp_rw [Nat.cast_mul]
    have hE :
        ∑ x ∈ E, ((E ∩ sphereAt 2 x a).card : ℂ) * ((E ∩ sphereAt 2 x b).card : ℂ) =
          ∑ x ∈ E, (E ∩ sphereAt 2 x a).card * ∑ z ∈ E, sphereIndicator 2 b (x - z) := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      congr 1
      have hcard : (E ∩ sphereAt 2 x b).card =
          ∑ z ∈ E, if quadNormSq (x - z) = b then (1 : ℕ) else 0 := by
        rw [← Finset.card_filter]
        congr 1
        ext z
        simp [mem_sphereAt_iff]
      rw [hcard, Nat.cast_sum]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      by_cases hz : quadNormSq (x - z) = b <;> simp [sphereIndicator_eq_ite, hz]
    rw [hE]
    rw [← Finset.sum_subset (Finset.subset_univ E)
      (fun x _ hx ↦ by simp [hingeProfile, hx])]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    simp only [hingeProfile, hx, ↓reduceIte]
    rw [← Finset.sum_subset (Finset.subset_univ E)
      (fun z _ hz ↦ by simp [finsetIndicator_apply, hz]), Finset.mul_sum]
    refine Finset.sum_congr rfl fun z hz ↦ ?_
    simp [finsetIndicator_apply, hz]
  have hinv (x z : Fin 2 → F) :
      sphereIndicator 2 b (x - z) =
        ∑ m : Fin 2 → F, e (m ⬝ᵥ (x - z)) * vecFourier e (sphereIndicator 2 b) m :=
    (vecFourier_inversion he (sphereIndicator 2 b) (x - z)).symm
  rw [hsum]
  simp_rw [hinv]
  have hterm (x z m : Fin 2 → F) :
      hingeProfile E a x * finsetIndicator E z *
          (e (m ⬝ᵥ (x - z)) * vecFourier e (sphereIndicator 2 b) m) =
        (hingeProfile E a x * e (-(x ⬝ᵥ (-m)))) *
          (finsetIndicator E z * e (-(z ⬝ᵥ m))) * vecFourier e (sphereIndicator 2 b) m := by
    rw [dotProduct_sub, sub_eq_add_neg, e.map_add_eq_mul, dotProduct_neg, neg_neg,
      dotProduct_comm m x, dotProduct_comm m z]
    ring
  calc ∑ x : Fin 2 → F, ∑ z : Fin 2 → F,
          hingeProfile E a x * finsetIndicator E z *
            ∑ m : Fin 2 → F, e (m ⬝ᵥ (x - z)) * vecFourier e (sphereIndicator 2 b) m
      = ∑ x : Fin 2 → F, ∑ z : Fin 2 → F, ∑ m : Fin 2 → F,
          (hingeProfile E a x * e (-(x ⬝ᵥ (-m)))) *
            (finsetIndicator E z * e (-(z ⬝ᵥ m))) * vecFourier e (sphereIndicator 2 b) m := by
        refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun z _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun m _ ↦ hterm x z m
    _ = ∑ m : Fin 2 → F,
          (∑ x : Fin 2 → F, hingeProfile E a x * e (-(x ⬝ᵥ (-m)))) *
            (∑ z : Fin 2 → F, finsetIndicator E z * e (-(z ⬝ᵥ m))) *
            vecFourier e (sphereIndicator 2 b) m := by
        have hinner (x : Fin 2 → F) :
            ∑ z : Fin 2 → F, ∑ m : Fin 2 → F,
                (hingeProfile E a x * e (-(x ⬝ᵥ (-m)))) *
                  (finsetIndicator E z * e (-(z ⬝ᵥ m))) * vecFourier e (sphereIndicator 2 b) m =
              ∑ m : Fin 2 → F, ∑ z : Fin 2 → F,
                (hingeProfile E a x * e (-(x ⬝ᵥ (-m)))) *
                  (finsetIndicator E z * e (-(z ⬝ᵥ m))) * vecFourier e (sphereIndicator 2 b) m :=
          Finset.sum_comm
        simp_rw [hinner]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.mul_sum, Finset.sum_mul]
    _ = (Fintype.card F : ℂ) ^ 4 *
          ∑ m : Fin 2 → F,
            vecFourier e (hingeProfile E a) (-m) * vecFourier e (finsetIndicator E) m *
              vecFourier e (sphereIndicator 2 b) m := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        have hf : ∑ x : Fin 2 → F, hingeProfile E a x * e (-(x ⬝ᵥ (-m))) =
            (Fintype.card F : ℂ) ^ 2 * vecFourier e (hingeProfile E a) (-m) := by
          rw [vecFourier_def, ← mul_assoc, mul_inv_cancel₀ hq2C, one_mul]
        have hE : ∑ z : Fin 2 → F, finsetIndicator E z * e (-(z ⬝ᵥ m)) =
            (Fintype.card F : ℂ) ^ 2 * vecFourier e (finsetIndicator E) m := by
          rw [vecFourier_def, ← mul_assoc, mul_inv_cancel₀ hq2C, one_mul]
        rw [hf, hE]
        ring
    _ = (distCount a E E : ℂ) * (E.card : ℂ) * ((sphere 2 b).card : ℂ) /
            (Fintype.card F : ℂ) ^ 2 +
          (Fintype.card F : ℂ) ^ 4 *
            ∑ m ∈ Finset.univ.erase (0 : Fin 2 → F),
              vecFourier e (hingeProfile E a) (-m) * vecFourier e (finsetIndicator E) m *
                vecFourier e (sphereIndicator 2 b) m := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin 2 → F)), mul_add]
        congr 1
        rw [neg_zero, vecFourier_apply_zero e (hingeProfile E a), hingeProfile_sum,
          vecFourier_finsetIndicator_zero, vecFourier_sphereIndicator_zero]
        field_simp [hq2C]

/-- **Repaired hinge counting estimate**: over a finite field of odd characteristic, for any
`E : Finset (Fin 2 → F)` and `a, b ≠ 0`,
`|hingeCount E a b - |E| ^ 3 / q ^ 2| ≤ 9 * |E| ^ 2 / √q + 6 * q * |E|`. -/
theorem abs_hingeCount_sub_le (hF : ringChar F ≠ 2) (E : Finset (Fin 2 → F))
    {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    |(hingeCount E a b : ℝ) - (E.card : ℝ) ^ 3 / (Fintype.card F : ℝ) ^ 2| ≤
      9 * (E.card : ℝ) ^ 2 / Real.sqrt (Fintype.card F : ℝ) +
        6 * (Fintype.card F : ℝ) * (E.card : ℝ) := by
  let e : AddChar F ℂ := AddChar.FiniteField.stdAddChar F
  have he : e.IsPrimitive := AddChar.FiniteField.isPrimitive_stdAddChar F
  let q : ℝ := (Fintype.card F : ℝ)
  have hodd : Fintype.card F % 2 = 1 := FiniteField.odd_card_of_char_ne_two hF
  have hq1 : 1 < Fintype.card F := Fintype.one_lt_card
  have hq3 : (3 : ℝ) ≤ q := by dsimp only [q]; exact_mod_cast (by omega : 3 ≤ Fintype.card F)
  have hq_pos : 0 < q := by linarith
  have hsqrt_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq_pos
  have hsqrt_le : Real.sqrt q ≤ q := by
    conv_rhs => rw [← Real.sqrt_sq hq_pos.le]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hE_le : (E.card : ℝ) ≤ q ^ 2 := by
    have hnat : E.card ≤ Fintype.card F ^ 2 := by
      simpa [Fintype.card_fun, Fintype.card_fin] using E.card_le_univ
    dsimp only [q]
    exact_mod_cast hnat
  have hSa_le : ((sphere 2 a).card : ℝ) ≤ 4 / 3 * q := by
    have h := abs_le.mp (abs_card_sphere_fin_two_sub_le hF ha)
    linarith
  have hSb_le : ((sphere 2 b).card : ℝ) ≤ 4 / 3 * q := by
    have h := abs_le.mp (abs_card_sphere_fin_two_sub_le hF hb)
    linarith
  let I : ℝ := (distCount a E E : ℝ) * (E.card : ℝ) * ((sphere 2 b).card : ℝ) / q ^ 2
  let R : ℂ := (Fintype.card F : ℂ) ^ 4 *
    ∑ m ∈ Finset.univ.erase (0 : Fin 2 → F),
      vecFourier e (hingeProfile E a) (-m) * vecFourier e (finsetIndicator E) m *
        vecFourier e (sphereIndicator 2 b) m
  have hdiff_eq : (((hingeCount E a b : ℝ) - I : ℝ) : ℂ) = R := by
    have h := hingeCount_fourier_eq e he E a b
    dsimp only [I, R, q]
    push_cast at h ⊢
    linear_combination h
  have hI_err : |I - (E.card : ℝ) ^ 3 / q ^ 2| ≤ 4 * (E.card : ℝ) ^ 2 / Real.sqrt q := by
    have hD := abs_distCount_fin_two_sub_le hF E ha
    have hSb := abs_card_sphere_fin_two_sub_le hF hb
    have hsplit :
        I - (E.card : ℝ) ^ 3 / q ^ 2 =
          ((distCount a E E : ℝ) - (E.card : ℝ) ^ 2 / q) * (E.card : ℝ) *
              ((sphere 2 b).card : ℝ) / q ^ 2 +
            (E.card : ℝ) ^ 3 * (((sphere 2 b).card : ℝ) - q) / q ^ 3 := by
      dsimp only [I]
      field_simp [hq_pos.ne']
      ring
    rw [hsplit]
    have ht1 :
        |((distCount a E E : ℝ) - (E.card : ℝ) ^ 2 / q) * (E.card : ℝ) *
            ((sphere 2 b).card : ℝ) / q ^ 2| ≤
          8 / 3 * (E.card : ℝ) ^ 2 / Real.sqrt q := by
      rw [abs_div, abs_of_pos (pow_pos hq_pos 2), abs_mul, abs_mul,
        show |(E.card : ℝ)| = (E.card : ℝ) from abs_of_nonneg (Nat.cast_nonneg _),
        show |((sphere 2 b).card : ℝ)| = ((sphere 2 b).card : ℝ) from
          abs_of_nonneg (Nat.cast_nonneg _)]
      calc |((distCount a E E : ℝ) - (E.card : ℝ) ^ 2 / q)| * (E.card : ℝ) *
            ((sphere 2 b).card : ℝ) / q ^ 2
          ≤ (2 * Real.sqrt q * (E.card : ℝ)) * (E.card : ℝ) * (4 / 3 * q) / q ^ 2 := by gcongr
        _ = 8 / 3 * (E.card : ℝ) ^ 2 / Real.sqrt q := by
            field_simp [hq_pos.ne', hsqrt_pos.ne']
            rw [Real.sq_sqrt hq_pos.le]
            ring
    have ht2 :
        |(E.card : ℝ) ^ 3 * (((sphere 2 b).card : ℝ) - q) / q ^ 3| ≤
          (E.card : ℝ) ^ 2 / Real.sqrt q := by
      rw [abs_div, abs_of_pos (pow_pos hq_pos 3), abs_mul, abs_of_nonneg (by positivity)]
      calc (E.card : ℝ) ^ 3 * |((sphere 2 b).card : ℝ) - q| / q ^ 3
          ≤ (E.card : ℝ) ^ 3 * 1 / q ^ 3 := by gcongr
        _ = ((E.card : ℝ) / q ^ 2) * ((E.card : ℝ) ^ 2 / q) := by ring
        _ ≤ 1 * ((E.card : ℝ) ^ 2 / Real.sqrt q) := by
            gcongr
            · exact (div_le_one (pow_pos hq_pos 2)).mpr hE_le
        _ = (E.card : ℝ) ^ 2 / Real.sqrt q := one_mul _
    calc |((distCount a E E : ℝ) - (E.card : ℝ) ^ 2 / q) * (E.card : ℝ) *
            ((sphere 2 b).card : ℝ) / q ^ 2 +
          (E.card : ℝ) ^ 3 * (((sphere 2 b).card : ℝ) - q) / q ^ 3|
        ≤ |((distCount a E E : ℝ) - (E.card : ℝ) ^ 2 / q) * (E.card : ℝ) *
            ((sphere 2 b).card : ℝ) / q ^ 2| +
          |(E.card : ℝ) ^ 3 * (((sphere 2 b).card : ℝ) - q) / q ^ 3| := abs_add_le _ _
      _ ≤ 8 / 3 * (E.card : ℝ) ^ 2 / Real.sqrt q + (E.card : ℝ) ^ 2 / Real.sqrt q :=
          add_le_add ht1 ht2
      _ ≤ 4 * (E.card : ℝ) ^ 2 / Real.sqrt q := by
          have h11 : 8 / 3 * (E.card : ℝ) ^ 2 / Real.sqrt q + (E.card : ℝ) ^ 2 / Real.sqrt q =
              (11 / 3 : ℝ) * ((E.card : ℝ) ^ 2 / Real.sqrt q) := by ring
          have h4 : 4 * (E.card : ℝ) ^ 2 / Real.sqrt q =
              4 * ((E.card : ℝ) ^ 2 / Real.sqrt q) := by ring
          have hpos : 0 ≤ (E.card : ℝ) ^ 2 / Real.sqrt q := by positivity
          linarith
  have hR_norm : ‖R‖ ≤ 5 * (E.card : ℝ) ^ 2 / Real.sqrt q + 6 * q * (E.card : ℝ) := by
    have hR_sq :
        ‖R‖ ^ 2 ≤ 4 * q * (E.card : ℝ) * ∑ x ∈ E, ((E ∩ sphereAt 2 x a).card : ℝ) ^ 2 := by
      have hR_le1 :
          ‖R‖ ≤
            q ^ 4 * (2 * q ^ (-((2 : ℝ) + 1) / 2)) *
              ∑ m ∈ Finset.univ.erase (0 : Fin 2 → F),
                ‖vecFourier e (hingeProfile E a) (-m)‖ * ‖vecFourier e (finsetIndicator E) m‖ := by
        dsimp only [R]
        rw [norm_mul, norm_pow, Complex.norm_natCast]
        calc q ^ 4 *
              ‖∑ m ∈ Finset.univ.erase (0 : Fin 2 → F),
                  vecFourier e (hingeProfile E a) (-m) * vecFourier e (finsetIndicator E) m *
                    vecFourier e (sphereIndicator 2 b) m‖
            ≤ q ^ 4 *
                ∑ m ∈ Finset.univ.erase (0 : Fin 2 → F),
                  (‖vecFourier e (hingeProfile E a) (-m)‖ *
                      ‖vecFourier e (finsetIndicator E) m‖) *
                    (2 * q ^ (-((2 : ℝ) + 1) / 2)) := by
              gcongr
              refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm ↦ ?_)
              have hm0 : m ≠ 0 := (Finset.mem_erase.mp hm).1
              rw [norm_mul, norm_mul]
              have he1 : e ≠ 1 := AddChar.mulShift_one e ▸ he (one_ne_zero : (1 : F) ≠ 0)
              exact mul_le_mul_of_nonneg_left
                (norm_vecFourier_sphereIndicator_le_rpow hF (by omega) he1 hb hm0)
                (by positivity)
          _ = q ^ 4 * (2 * q ^ (-((2 : ℝ) + 1) / 2)) *
                ∑ m ∈ Finset.univ.erase (0 : Fin 2 → F),
                  ‖vecFourier e (hingeProfile E a) (-m)‖ *
                    ‖vecFourier e (finsetIndicator E) m‖ := by
              rw [← Finset.sum_mul]
              ring
      have hcs :
          (∑ m ∈ Finset.univ.erase (0 : Fin 2 → F),
              ‖vecFourier e (hingeProfile E a) (-m)‖ *
                ‖vecFourier e (finsetIndicator E) m‖) ^ 2 ≤
            ((∑ x ∈ E, ((E ∩ sphereAt 2 x a).card : ℝ) ^ 2) / q ^ 2) * ((E.card : ℝ) / q ^ 2) := by
        have h1 :
            (∑ m ∈ Finset.univ.erase (0 : Fin 2 → F),
                ‖vecFourier e (hingeProfile E a) (-m)‖ *
                  ‖vecFourier e (finsetIndicator E) m‖) ^ 2 ≤
              (∑ m : Fin 2 → F,
                ‖vecFourier e (hingeProfile E a) (-m)‖ *
                  ‖vecFourier e (finsetIndicator E) m‖) ^ 2 :=
          pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ by positivity)
            (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ by positivity) 2
        have h2 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 2 → F))
          (fun m ↦ ‖vecFourier e (hingeProfile E a) (-m)‖)
          (fun m ↦ ‖vecFourier e (finsetIndicator E) m‖)
        have hre :
            ∑ m : Fin 2 → F, ‖vecFourier e (hingeProfile E a) (-m)‖ ^ 2 =
              ∑ m : Fin 2 → F, ‖vecFourier e (hingeProfile E a) m‖ ^ 2 :=
          Fintype.sum_equiv (Equiv.neg (Fin 2 → F)) _ _ fun _ ↦ rfl
        have hf_par :
            ∑ m : Fin 2 → F, ‖vecFourier e (hingeProfile E a) m‖ ^ 2 =
              (∑ x ∈ E, ((E ∩ sphereAt 2 x a).card : ℝ) ^ 2) / q ^ 2 := by
          rw [sum_norm_vecFourier_sq he (hingeProfile E a), hingeProfile_sum_sq, div_eq_inv_mul]
        rw [hre, hf_par, sum_norm_vecFourier_finsetIndicator_sq he E] at h2
        exact h1.trans h2
      have hsq_pref :
          (q ^ 4 * (2 * q ^ (-((2 : ℝ) + 1) / 2))) ^ 2 = 4 * q ^ 5 := by
        rw [mul_pow, mul_pow, show (-((2 : ℝ) + 1) / 2) = -(3 / 2 : ℝ) by norm_num,
          ← Real.rpow_natCast (q ^ (-(3 / 2 : ℝ))) 2, ← Real.rpow_mul hq_pos.le,
          show -(3 / 2 : ℝ) * (2 : ℕ) = -3 by norm_num, Real.rpow_neg hq_pos.le,
          show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        field_simp [hq_pos.ne']
        ring
      have hq5_id : q ^ 5 / (q ^ 2 * q ^ 2) = q := by field_simp [hq_pos.ne']
      calc ‖R‖ ^ 2
          ≤ (q ^ 4 * (2 * q ^ (-((2 : ℝ) + 1) / 2)) *
              ∑ m ∈ Finset.univ.erase (0 : Fin 2 → F),
                ‖vecFourier e (hingeProfile E a) (-m)‖ *
                  ‖vecFourier e (finsetIndicator E) m‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hR_le1 2
        _ = (q ^ 4 * (2 * q ^ (-((2 : ℝ) + 1) / 2))) ^ 2 *
              (∑ m ∈ Finset.univ.erase (0 : Fin 2 → F),
                ‖vecFourier e (hingeProfile E a) (-m)‖ *
                  ‖vecFourier e (finsetIndicator E) m‖) ^ 2 := mul_pow _ _ _
        _ ≤ (4 * q ^ 5) *
              (((∑ x ∈ E, ((E ∩ sphereAt 2 x a).card : ℝ) ^ 2) / q ^ 2) *
                ((E.card : ℝ) / q ^ 2)) := by
            rw [hsq_pref]
            exact mul_le_mul_of_nonneg_left hcs (by positivity)
        _ = 4 * (q ^ 5 / (q ^ 2 * q ^ 2)) * (E.card : ℝ) *
              ∑ x ∈ E, ((E ∩ sphereAt 2 x a).card : ℝ) ^ 2 := by
            ring
        _ = 4 * q * (E.card : ℝ) * ∑ x ∈ E, ((E ∩ sphereAt 2 x a).card : ℝ) ^ 2 := by
            rw [hq5_id]
    have hL2 := sum_card_inter_sphereAt_sq_le hF E ha
    have hL2' :
        ∑ x ∈ E, ((E ∩ sphereAt 2 x a).card : ℝ) ^ 2 ≤
          (32 / 9) * (E.card : ℝ) ^ 3 / q ^ 2 + 8 * q * (E.card : ℝ) := by
      have hS2 : ((sphere 2 a).card : ℝ) ^ 2 ≤ (4 / 3 * q) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hSa_le 2
      have hq24_id : q ^ 2 / q ^ 4 = 1 / q ^ 2 := by field_simp [hq_pos.ne']
      calc ∑ x ∈ E, ((E ∩ sphereAt 2 x a).card : ℝ) ^ 2
          ≤ 2 * (E.card : ℝ) ^ 3 * ((sphere 2 a).card : ℝ) ^ 2 / q ^ 4 + 8 * q * (E.card : ℝ) :=
            hL2
        _ ≤ 2 * (E.card : ℝ) ^ 3 * (4 / 3 * q) ^ 2 / q ^ 4 + 8 * q * (E.card : ℝ) := by
            gcongr
        _ = (32 / 9) * (E.card : ℝ) ^ 3 * (q ^ 2 / q ^ 4) + 8 * q * (E.card : ℝ) := by
            ring
        _ = (32 / 9) * (E.card : ℝ) ^ 3 / q ^ 2 + 8 * q * (E.card : ℝ) := by
            rw [hq24_id]
            ring
    have hR_sq2 :
        ‖R‖ ^ 2 ≤ (128 / 9) * (E.card : ℝ) ^ 4 / q + 32 * q ^ 2 * (E.card : ℝ) ^ 2 := by
      have hq12_id : q / q ^ 2 = 1 / q := by field_simp [hq_pos.ne']
      calc ‖R‖ ^ 2
          ≤ 4 * q * (E.card : ℝ) * ∑ x ∈ E, ((E ∩ sphereAt 2 x a).card : ℝ) ^ 2 := hR_sq
        _ ≤ 4 * q * (E.card : ℝ) *
              ((32 / 9) * (E.card : ℝ) ^ 3 / q ^ 2 + 8 * q * (E.card : ℝ)) := by gcongr
        _ = (128 / 9) * (E.card : ℝ) ^ 4 * (q / q ^ 2) + 32 * q ^ 2 * (E.card : ℝ) ^ 2 := by
            ring
        _ = (128 / 9) * (E.card : ℝ) ^ 4 / q + 32 * q ^ 2 * (E.card : ℝ) ^ 2 := by
            rw [hq12_id]
            ring
    have hsq_ub :
        (128 / 9) * (E.card : ℝ) ^ 4 / q + 32 * q ^ 2 * (E.card : ℝ) ^ 2 ≤
          (5 * (E.card : ℝ) ^ 2 / Real.sqrt q + 6 * q * (E.card : ℝ)) ^ 2 := by
      have hexp :
          (5 * (E.card : ℝ) ^ 2 / Real.sqrt q + 6 * q * (E.card : ℝ)) ^ 2 =
            25 * (E.card : ℝ) ^ 4 / q + 60 * q * (E.card : ℝ) ^ 3 / Real.sqrt q +
              36 * q ^ 2 * (E.card : ℝ) ^ 2 := by
        have hrt : (Real.sqrt q) ^ 2 = q := Real.sq_sqrt hq_pos.le
        have hsq1 : (5 * (E.card : ℝ) ^ 2 / Real.sqrt q) ^ 2 = 25 * (E.card : ℝ) ^ 4 / q := by
          rw [div_pow, hrt]
          ring
        rw [add_sq, hsq1]
        ring
      rw [hexp]
      have h1 : (128 / 9) * (E.card : ℝ) ^ 4 / q ≤ 25 * (E.card : ℝ) ^ 4 / q := by
        gcongr
        norm_num
      have h2 : 0 ≤ 60 * q * (E.card : ℝ) ^ 3 / Real.sqrt q := by positivity
      have h3 : 32 * q ^ 2 * (E.card : ℝ) ^ 2 ≤ 36 * q ^ 2 * (E.card : ℝ) ^ 2 := by
        nlinarith [sq_nonneg (q * (E.card : ℝ))]
      linarith
    have hR_le_sq : ‖R‖ ^ 2 ≤ (5 * (E.card : ℝ) ^ 2 / Real.sqrt q + 6 * q * (E.card : ℝ)) ^ 2 :=
      hR_sq2.trans hsq_ub
    exact (abs_le_of_sq_le_sq' hR_le_sq (by positivity)).2
  have hdiff_abs : |(hingeCount E a b : ℝ) - I| = ‖R‖ := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real, hdiff_eq]
  calc |(hingeCount E a b : ℝ) - (E.card : ℝ) ^ 3 / q ^ 2|
      ≤ |(hingeCount E a b : ℝ) - I| + |I - (E.card : ℝ) ^ 3 / q ^ 2| := abs_sub_le _ _ _
    _ = ‖R‖ + |I - (E.card : ℝ) ^ 3 / q ^ 2| := by rw [hdiff_abs]
    _ ≤ (5 * (E.card : ℝ) ^ 2 / Real.sqrt q + 6 * q * (E.card : ℝ)) +
          4 * (E.card : ℝ) ^ 2 / Real.sqrt q := add_le_add hR_norm hI_err
    _ = 9 * (E.card : ℝ) ^ 2 / Real.sqrt q + 6 * q * (E.card : ℝ) := by ring

/-- **Hinge count lower bound**: whenever `36 * q * Real.sqrt q ≤ (E.card : ℝ)` and `a, b ≠ 0`
over a finite field of odd characteristic, `hingeCount E a b ≥ |E| ^ 3 / (2 * q ^ 2)`. -/
theorem hingeCount_ge_half_of_le (hF : ringChar F ≠ 2) (E : Finset (Fin 2 → F))
    {a b : F} (ha : a ≠ 0) (hb : b ≠ 0)
    (hE : 36 * (Fintype.card F : ℝ) * Real.sqrt (Fintype.card F : ℝ) ≤ (E.card : ℝ)) :
    (1 / 2 : ℝ) * (E.card : ℝ) ^ 3 / (Fintype.card F : ℝ) ^ 2 ≤ (hingeCount E a b : ℝ) := by
  let q : ℝ := (Fintype.card F : ℝ)
  have hq_pos : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  have hsqrt_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq_pos
  have herr := abs_le.mp (abs_hingeCount_sub_le hF E ha hb)
  have hterm1 : 9 * (E.card : ℝ) ^ 2 / Real.sqrt q ≤ (1 / 4 : ℝ) * (E.card : ℝ) ^ 3 / q ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_right hE (sq_nonneg (E.card : ℝ))
    have hlhs : 9 * (E.card : ℝ) ^ 2 / Real.sqrt q =
        (36 * q * Real.sqrt q * (E.card : ℝ) ^ 2) / (4 * q ^ 2) := by
      field_simp [hq_pos.ne', hsqrt_pos.ne']
      rw [Real.sq_sqrt hq_pos.le]
      ring
    have hrhs : (1 / 4 : ℝ) * (E.card : ℝ) ^ 3 / q ^ 2 =
        ((E.card : ℝ) * (E.card : ℝ) ^ 2) / (4 * q ^ 2) := by
      ring
    rw [hlhs, hrhs]
    exact div_le_div_of_nonneg_right hmul (by positivity)
  have hterm2 : 6 * q * (E.card : ℝ) ≤ (1 / 4 : ℝ) * (E.card : ℝ) ^ 3 / q ^ 2 := by
    have hsq := pow_le_pow_left₀ (by positivity) hE 2
    have hsq_eq : (36 * q * Real.sqrt q) ^ 2 = 1296 * q ^ 3 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hq_pos.le]
      ring
    rw [hsq_eq] at hsq
    have h24 : 24 * q ^ 3 ≤ (E.card : ℝ) ^ 2 := by nlinarith [pow_pos hq_pos 3]
    have hmul := mul_le_mul_of_nonneg_right h24 (Nat.cast_nonneg E.card)
    have hlhs : 6 * q * (E.card : ℝ) = (24 * q ^ 3 * (E.card : ℝ)) / (4 * q ^ 2) := by
      field_simp [hq_pos.ne']
      ring
    have hrhs : (1 / 4 : ℝ) * (E.card : ℝ) ^ 3 / q ^ 2 =
        ((E.card : ℝ) ^ 2 * (E.card : ℝ)) / (4 * q ^ 2) := by
      ring
    rw [hlhs, hrhs]
    exact div_le_div_of_nonneg_right hmul (by positivity)
  dsimp only [q] at hterm1 hterm2
  calc (1 / 2 : ℝ) * (E.card : ℝ) ^ 3 / (Fintype.card F : ℝ) ^ 2
      = (E.card : ℝ) ^ 3 / (Fintype.card F : ℝ) ^ 2 -
          ((1 / 4 : ℝ) * (E.card : ℝ) ^ 3 / (Fintype.card F : ℝ) ^ 2 +
            (1 / 4 : ℝ) * (E.card : ℝ) ^ 3 / (Fintype.card F : ℝ) ^ 2) := by ring
    _ ≤ (E.card : ℝ) ^ 3 / (Fintype.card F : ℝ) ^ 2 -
          (9 * (E.card : ℝ) ^ 2 / Real.sqrt (Fintype.card F : ℝ) +
            6 * (Fintype.card F : ℝ) * (E.card : ℝ)) := by gcongr
    _ ≤ (hingeCount E a b : ℝ) := by linarith [herr.1]

end HingeEstimates

end Papers.arxiv_0804_4894
