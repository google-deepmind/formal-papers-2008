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

import PaperLib.Combinatorics.PlanarDistance.Circle

/-!
# Intersecting Circles in Finite Planes

This module formalizes the two-circle intersection upper bound (`≤ 2` points when the center
difference is non-isotropic) and Lemma 2.3 (`card_inter_sphereAt_nonempty_ge`), showing that for
`a, b ≠ 0` and `w ∈ S_a(x)`, at least `(q - 3) / 2` nonzero radii `c` yield a nonempty
intersection `S_b(x) ∩ S_c(w)`.

## Main declarations

- `Papers.«arxiv-0804.4894».card_inter_sphereAt_le_two`: upper bound `≤ 2` on the intersection
  of two planar circles with arbitrary radii when `quadNormSq (x - w) ≠ 0`.
- `Papers.«arxiv-0804.4894».card_inter_sphereAt_nonempty_ge`: lower bound `(q - 3) / 2` on the
  number of nonzero radii `c` with `(sphereAt 2 x b ∩ sphereAt 2 w c).Nonempty`.

## Source correspondence

`main.tex` (`arXiv:0804.4894v1`):
- Lemma 2.3 (lines 221–227) and Section 7 (lines 446–484): `card_inter_sphereAt_le_two`
  (Eq. (7.4) having at most 2 solutions), `card_inter_sphereAt_nonempty_ge`.
-/

public section

namespace Papers.arxiv_0804_4894

open PaperLib.FiniteFieldDistance
open scoped Matrix

section IntersectingCircles

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Over a finite field of odd characteristic, two circles `sphereAt 2 x b` and `sphereAt 2 w c`
of arbitrary radii `b, c : F` intersect in at most `2` points whenever `quadNormSq (x - w) ≠ 0`. -/
theorem card_inter_sphereAt_le_two (hF : ringChar F ≠ 2) {x w : Fin 2 → F}
    (hxw : quadNormSq (x - w) ≠ 0) (b c : F) :
    (sphereAt 2 x b ∩ sphereAt 2 w c).card ≤ 2 := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  let v : Fin 2 → F := w - x
  set a : F := quadNormSq v
  have ha : a ≠ 0 := by
    dsimp only [a, v]
    rwa [quadNormSq_sub_comm]
  let μ : F := (a + b - c) / 2
  let k (z : Fin 2 → F) : F := v 0 * (z - x) 1 - v 1 * (z - x) 0
  have hk_sq {z : Fin 2 → F} (hz : z ∈ sphereAt 2 x b ∩ sphereAt 2 w c) :
      k z ^ 2 = a * b - μ ^ 2 := by
    rw [Finset.mem_inter, mem_sphereAt_iff, mem_sphereAt_iff] at hz
    have hu : quadNormSq (z - x) = b := by
      rw [quadNormSq_sub_comm]
      exact hz.1
    have hzw : z - w = (z - x) - v := by
      dsimp only [v]
      abel
    have huv : quadNormSq ((z - x) - v) = c := by
      rw [← hzw, quadNormSq_sub_comm]
      exact hz.2
    rw [quadNormSq_sub, hu] at huv
    have hdot : v 0 * (z - x) 0 + v 1 * (z - x) 1 = μ := by
      have hdot' : (z - x) ⬝ᵥ v = μ := by
        dsimp only [μ, a]
        have hmul : 2 * ((z - x) ⬝ᵥ v) = quadNormSq v + b - c := by
          linear_combination -huv
        field_simp [h2]
        linear_combination hmul
      simpa [dotProduct, Fin.sum_univ_two, mul_comm] using hdot'
    have hlag :
        (v 0 * (z - x) 0 + v 1 * (z - x) 1) ^ 2 + k z ^ 2 =
          (v 0 ^ 2 + v 1 ^ 2) * ((z - x) 0 ^ 2 + (z - x) 1 ^ 2) := by
      dsimp only [k]
      ring
    have ha' : v 0 ^ 2 + v 1 ^ 2 = a := by
      simp [a, quadNormSq_def, Fin.sum_univ_two]
    have hb' : (z - x) 0 ^ 2 + (z - x) 1 ^ 2 = b := by
      simpa [quadNormSq_def, Fin.sum_univ_two] using hu
    rw [hdot, ha', hb'] at hlag
    linear_combination hlag
  have hk_inj {z₁ z₂ : Fin 2 → F}
      (hz₁ : z₁ ∈ sphereAt 2 x b ∩ sphereAt 2 w c)
      (hz₂ : z₂ ∈ sphereAt 2 x b ∩ sphereAt 2 w c)
      (hk : k z₁ = k z₂) : z₁ = z₂ := by
    have hdot (z : Fin 2 → F) (hz : z ∈ sphereAt 2 x b ∩ sphereAt 2 w c) :
        v 0 * (z - x) 0 + v 1 * (z - x) 1 = μ := by
      rw [Finset.mem_inter, mem_sphereAt_iff, mem_sphereAt_iff] at hz
      have hu : quadNormSq (z - x) = b := by
        rw [quadNormSq_sub_comm]
        exact hz.1
      have huv : quadNormSq ((z - x) - v) = c := by
        rw [show (z - x) - v = z - w by dsimp only [v]; abel, quadNormSq_sub_comm]
        exact hz.2
      rw [quadNormSq_sub, hu] at huv
      have hdot' : (z - x) ⬝ᵥ v = μ := by
        dsimp only [μ, a]
        have hmul : 2 * ((z - x) ⬝ᵥ v) = quadNormSq v + b - c := by
          linear_combination -huv
        field_simp [h2]
        linear_combination hmul
      simpa [dotProduct, Fin.sum_univ_two, mul_comm] using hdot'
    have h1 := hdot z₁ hz₁
    have h2' := hdot z₂ hz₂
    have ha' : v 0 ^ 2 + v 1 ^ 2 = a := by simp [a, quadNormSq_def, Fin.sum_univ_two]
    have hlin0 : a * ((z₁ - x) 0 - (z₂ - x) 0) = 0 := by
      rw [← ha']
      dsimp only [k] at hk
      linear_combination v 0 * (h1 - h2') - v 1 * hk
    have hlin1 : a * ((z₁ - x) 1 - (z₂ - x) 1) = 0 := by
      rw [← ha']
      dsimp only [k] at hk
      linear_combination v 1 * (h1 - h2') + v 0 * hk
    have hz0 : z₁ 0 = z₂ 0 := by
      have h := sub_eq_zero.mp ((mul_eq_zero.mp hlin0).resolve_left ha)
      simpa using sub_left_inj.mp h
    have hz1 : z₁ 1 = z₂ 1 := by
      have h := sub_eq_zero.mp ((mul_eq_zero.mp hlin1).resolve_left ha)
      simpa using sub_left_inj.mp h
    ext i
    fin_cases i
    · exact hz0
    · exact hz1
  set S := sphereAt 2 x b ∩ sphereAt 2 w c
  by_contra h
  push Not at h
  obtain ⟨z₁, hz₁, z₂, hz₂, z₃, hz₃, h₁₂, h₁₃, h₂₃⟩ := Finset.two_lt_card.mp h
  have hsq12 : k z₁ ^ 2 = k z₂ ^ 2 := (hk_sq hz₁).trans (hk_sq hz₂).symm
  have hsq13 : k z₁ ^ 2 = k z₃ ^ 2 := (hk_sq hz₁).trans (hk_sq hz₃).symm
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq12 with h12' | h12' <;>
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq13 with h13' | h13'
  · exact h₁₂ (hk_inj hz₁ hz₂ h12')
  · exact h₁₂ (hk_inj hz₁ hz₂ h12')
  · exact h₁₃ (hk_inj hz₁ hz₃ h13')
  · exact h₂₃ (hk_inj hz₂ hz₃ (neg_inj.mp (h12'.symm.trans h13')))

/-- **Intersecting circles lower bound**: over a finite field of odd characteristic, if
`a, b ≠ 0` and `w ∈ sphereAt 2 x a`, then for at least `(q - 3) / 2` nonzero values `c : F`,
the intersection `sphereAt 2 x b ∩ sphereAt 2 w c` is nonempty. -/
theorem card_inter_sphereAt_nonempty_ge (hF : ringChar F ≠ 2) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0)
    {x w : Fin 2 → F} (hw : w ∈ sphereAt 2 x a) :
    ((Fintype.card F : ℝ) - 3) / 2 ≤
      ((Finset.univ.filter fun c : F ↦
          c ≠ 0 ∧ (sphereAt 2 x b ∩ sphereAt 2 w c).Nonempty).card : ℝ) := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  have h4 : (4 : F) ≠ 0 := by
    rw [show (4 : F) = 2 * 2 by norm_num]
    exact mul_ne_zero h2 h2
  have hab4 : 4 * a * b ≠ 0 := mul_ne_zero (mul_ne_zero h4 ha) hb
  let v : Fin 2 → F := w - x
  have hv : v 0 ^ 2 + v 1 ^ 2 = a := by
    have hw' : quadNormSq (w - x) = a := by
      rw [quadNormSq_sub_comm]
      exact mem_sphereAt_iff.mp hw
    simpa [v, quadNormSq_def, Fin.sum_univ_two] using hw'
  let P : Finset (F × F) := PlanarDistance.planarCircle (4 * a * b)
  have hP_card : Fintype.card F - 1 ≤ P.card :=
    PlanarDistance.sub_one_le_card_planarCircle_of_ne_zero hF hab4
  let T : Finset F := P.image Prod.snd
  have hfiber_le : P.card ≤ 2 * T.card := by
    have hpart : P.card = ∑ τ ∈ T, (P.filter fun p ↦ p.2 = τ).card := by
      simpa [T] using Finset.card_eq_sum_card_fiberwise
        (f := Prod.snd) (s := P) (t := T) (fun p hp ↦ Finset.mem_image_of_mem _ hp)
    rw [hpart]
    calc ∑ τ ∈ T, (P.filter fun p ↦ p.2 = τ).card
        ≤ ∑ _τ ∈ T, 2 := by
          refine Finset.sum_le_sum fun τ _ ↦ ?_
          set Fτ := P.filter fun p ↦ p.2 = τ
          by_cases hne : Fτ.Nonempty
          · obtain ⟨p₀, hp₀⟩ := hne
            have hp₀P : p₀.1 ^ 2 + p₀.2 ^ 2 = 4 * a * b :=
              PlanarDistance.mem_planarCircle_iff.mp (Finset.mem_filter.mp hp₀).1
            have hp₀2 : p₀.2 = τ := (Finset.mem_filter.mp hp₀).2
            have hsub : Fτ ⊆ {(p₀.1, τ), (-p₀.1, τ)} := by
              intro p hp
              have hpP : p.1 ^ 2 + p.2 ^ 2 = 4 * a * b :=
                PlanarDistance.mem_planarCircle_iff.mp (Finset.mem_filter.mp hp).1
              have hp2 : p.2 = τ := (Finset.mem_filter.mp hp).2
              have hsq : p.1 ^ 2 = p₀.1 ^ 2 := by
                rw [hp2] at hpP
                rw [hp₀2] at hp₀P
                linear_combination hpP - hp₀P
              rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
              · simp [Prod.ext_iff, h, hp2]
              · simp [Prod.ext_iff, h, hp2]
            exact (Finset.card_le_card hsub).trans Finset.card_le_two
          · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
            exact Nat.zero_le 2
      _ = 2 * T.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  let C₀ : Finset F := T.image fun τ ↦ a + b - τ
  have hC₀_card : C₀.card = T.card := by
    refine Finset.card_image_of_injective T fun τ₁ τ₂ h ↦ ?_
    linear_combination -h
  let C : Finset F := C₀.erase 0
  have hC_sub :
      C ⊆ Finset.univ.filter fun c : F ↦ c ≠ 0 ∧ (sphereAt 2 x b ∩ sphereAt 2 w c).Nonempty := by
    intro c hc
    rw [Finset.mem_erase, Finset.mem_image] at hc
    rcases hc with ⟨hc0, τ, hτ, rfl⟩
    rw [Finset.mem_image] at hτ
    rcases hτ with ⟨⟨k, τ'⟩, hpP, rfl⟩
    have hkt : k ^ 2 + τ' ^ 2 = 4 * a * b := by
      simpa [P, PlanarDistance.mem_planarCircle_iff, PlanarDistance.planarNormSq_apply] using hpP
    let u : Fin 2 → F := ![(v 0 * τ' - v 1 * k) / (2 * a), (v 1 * τ' + v 0 * k) / (2 * a)]
    let z : Fin 2 → F := x + u
    have hu_norm : quadNormSq u = b := by
      rw [quadNormSq_def, Fin.sum_univ_two]
      have hu0 : u 0 = (v 0 * τ' - v 1 * k) / (2 * a) := rfl
      have hu1 : u 1 = (v 1 * τ' + v 0 * k) / (2 * a) := rfl
      rw [hu0, hu1]
      field_simp [h2, ha]
      rw [show (v 0 * τ' - v 1 * k) ^ 2 + (τ' * v 1 + v 0 * k) ^ 2 =
          (v 0 ^ 2 + v 1 ^ 2) * (k ^ 2 + τ' ^ 2) by ring, hv, hkt]
      ring
    have hz1 : z ∈ sphereAt 2 x b := by
      rw [mem_sphereAt_iff, show x - z = -u by dsimp only [z]; abel, quadNormSq_neg]
      exact hu_norm
    have hz2 : z ∈ sphereAt 2 w (a + b - τ') := by
      rw [mem_sphereAt_iff, show w - z = v - u by dsimp only [v, z]; abel,
        quadNormSq_sub, show quadNormSq v = a by simpa [quadNormSq_def, Fin.sum_univ_two] using hv,
        hu_norm]
      have hdot : 2 * (v ⬝ᵥ u) = τ' := by
        simp only [dotProduct, Fin.sum_univ_two]
        have hu0 : u 0 = (v 0 * τ' - v 1 * k) / (2 * a) := rfl
        have hu1 : u 1 = (v 1 * τ' + v 0 * k) / (2 * a) := rfl
        rw [hu0, hu1]
        field_simp [h2, ha]
        rw [show v 0 * (v 0 * τ' - v 1 * k) + v 1 * (τ' * v 1 + v 0 * k) =
            (v 0 ^ 2 + v 1 ^ 2) * τ' by ring, hv, mul_comm]
      rw [hdot]
      ring
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc0, z, Finset.mem_inter.mpr ⟨hz1, hz2⟩⟩
  have hC_card : C₀.card - 1 ≤ C.card := Finset.pred_card_le_card_erase
  have hmain_nat : Fintype.card F - 1 ≤ 2 * (C.card + 1) := by
    omega
  have hq1 : 1 ≤ Fintype.card F := Fintype.card_pos
  have hnatR : (Fintype.card F : ℝ) - 1 ≤ 2 * ((C.card : ℝ) + 1) := by
    exact_mod_cast (by omega : Fintype.card F - 1 ≤ 2 * (C.card + 1))
  have hcard_le : (C.card : ℝ) ≤
      ((Finset.univ.filter fun c : F ↦
          c ≠ 0 ∧ (sphereAt 2 x b ∩ sphereAt 2 w c).Nonempty).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hC_sub
  linarith

end IntersectingCircles

end Papers.arxiv_0804_4894
