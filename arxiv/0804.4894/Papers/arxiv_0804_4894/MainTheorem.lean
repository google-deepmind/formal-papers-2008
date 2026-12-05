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
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.ZMod.Defs
public import Papers.arxiv_0804_4894.Defs

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Prime.Basic
import Papers.arxiv_0804_4894.HingeEstimate
import Papers.arxiv_0804_4894.IntersectingCircles
import Papers.arxiv_0804_4894.SimplexCongruence

/-!
# Main Theorem: Triangles in Positive-Density Sets in Finite Planes

This module formalizes Theorem 1.1 and its key distance-triple reduction Eq. (2.1)
from Section 2 of `arXiv:0804.4894v1`.

For any finite field `F` with `ringChar F ≠ 2` and any subset `E : Finset (Fin 2 → F)` with
`|E| ≥ ρ * q^2` and `36 / √q ≤ ρ ≤ 1`, combining `hingeCount_ge_half_of_le` with pigeonhole
produces for every `(a, b) ∈ (Fˣ)^2` a vertex `x ∈ E` whose fibers `A_x = E ∩ S_a(x)` and
`B_x = E ∩ S_b(x)` satisfy `|A_x| * |B_x| ≥ (1 / 2) * ρ^2 * q^2`. Fixing a point on the smaller
fiber and applying the two-circle intersection bound `card_inter_sphereAt_le_two` (Eq. (7.4)
from the proof of Lemma 2.3) shows that at least
`max |A_x| |B_x| / 2 ≥ ρ * q / (2 √2)` third distances `c` are realized in `T_{a,b,c}(E)`.
Summing over `(q - 1)^2` nonzero pairs `(a, b)` yields `card_distanceTriples_ge_of_density` with
constant `1 / 8`, and `card_distanceTriples_le_card_triangleClasses` yields Theorem 1.1.

## Main declarations

- `Papers.«arxiv-0804.4894».card_distanceTriples_ge_of_density`: Eq. (2.1) with explicit
  threshold `C = 36` and constant `c = 1 / 8`.
- `Papers.«arxiv-0804.4894».card_triangleClasses_ge_of_density`: explicit Theorem 1.1
  (`(1 / 8) * ρ * q^3 ≤ (triangleClasses F E).card`).
- `Papers.«arxiv-0804.4894».main_theorem`: universal existential statement matching Theorem 1.1.
- `Papers.«arxiv-0804.4894».witness_main_triangle_bound`,
  `Papers.«arxiv-0804.4894».witness_main_triangle_bound_exists`: non-vacuity witnesses on `ZMod p`
  verifying joint satisfiability of all hypotheses.

## Source correspondence

`main.tex` (`arXiv:0804.4894v1`):
- Theorem 1.1 (lines 132–136): `card_triangleClasses_ge_of_density`, `main_theorem`.
- Section 2 (Eq. (2.1), lines 185–230): `card_distanceTriples_ge_of_density`.

## Formalization notes

Theorem 1.1 holds verbatim under odd characteristic; see `HingeEstimate.lean`,
`SimplexCongruence.lean`, and `Papers/arxiv-0804.4894/README.md` (`## Formalization Notes`) for
the intermediate repairs used in its proof.
-/

public section

namespace Papers.arxiv_0804_4894

open PaperLib.FiniteFieldDistance

section MainResults

private lemma card_realized_c_ge_of_ne_zero {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) (E : Finset (Fin 2 → F)) {ρ : ℝ}
    (hC : 36 / Real.sqrt (Fintype.card F : ℝ) ≤ ρ)
    (hE : ρ * (Fintype.card F : ℝ) ^ 2 ≤ (E.card : ℝ))
    {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    ρ * (Fintype.card F : ℝ) / (2 * Real.sqrt 2) ≤
      ((Finset.univ.filter fun c : F ↦ (triangleDistanceSet E a b c).Nonempty).card : ℝ) := by
  let q : ℝ := (Fintype.card F : ℝ)
  have hq_pos : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  have hsqrt_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq_pos
  have hρ_pos : 0 < ρ := lt_of_lt_of_le (by positivity) hC
  have hE_ge : 36 * q * Real.sqrt q ≤ (E.card : ℝ) := by
    have h1 : 36 * q * Real.sqrt q = (36 / Real.sqrt q) * q ^ 2 := by
      field_simp [hsqrt_pos.ne']
      rw [Real.sq_sqrt hq_pos.le]
    calc 36 * q * Real.sqrt q = (36 / Real.sqrt q) * q ^ 2 := h1
      _ ≤ ρ * q ^ 2 := mul_le_mul_of_nonneg_right hC (sq_nonneg q)
      _ ≤ (E.card : ℝ) := hE
  have hE_pos : (0 : ℝ) < (E.card : ℝ) := lt_of_lt_of_le (by positivity) hE_ge
  have hE_ne : E.Nonempty := Finset.card_pos.mp (by exact_mod_cast hE_pos)
  have hhinge := hingeCount_ge_half_of_le hF E ha hb hE_ge
  rw [hingeCount_eq_sum_card_inter_sphereAt] at hhinge
  have hx_exists : ∃ x ∈ E,
      (1 / 2 : ℝ) * (E.card : ℝ) ^ 2 / q ^ 2 ≤
        ((E ∩ sphereAt 2 x a).card : ℝ) * ((E ∩ sphereAt 2 x b).card : ℝ) := by
    by_contra h
    push Not at h
    have hsum_lt :
        (∑ x ∈ E, ((E ∩ sphereAt 2 x a).card : ℝ) * ((E ∩ sphereAt 2 x b).card : ℝ)) <
          ∑ _x ∈ E, (1 / 2 : ℝ) * (E.card : ℝ) ^ 2 / q ^ 2 :=
      Finset.sum_lt_sum_of_nonempty hE_ne h
    have hrhs :
        ∑ _x ∈ E, (1 / 2 : ℝ) * (E.card : ℝ) ^ 2 / q ^ 2 =
          (1 / 2 : ℝ) * (E.card : ℝ) ^ 3 / q ^ 2 := by
      rw [Finset.sum_const, nsmul_eq_mul]
      ring
    have hhinge' : (1 / 2 : ℝ) * (E.card : ℝ) ^ 3 / q ^ 2 ≤
        ∑ x ∈ E, ((E ∩ sphereAt 2 x a).card : ℝ) * ((E ∩ sphereAt 2 x b).card : ℝ) := by
      simpa only [Nat.cast_sum, Nat.cast_mul] using hhinge
    dsimp only [q] at hrhs hsum_lt hhinge'
    linarith
  obtain ⟨x, hxE, hx_prod⟩ := hx_exists
  let Ax : Finset (Fin 2 → F) := E ∩ sphereAt 2 x a
  let Bx : Finset (Fin 2 → F) := E ∩ sphereAt 2 x b
  have hprod_ge : (1 / 2 : ℝ) * ρ ^ 2 * q ^ 2 ≤ (Ax.card : ℝ) * (Bx.card : ℝ) := by
    have hE2 : (ρ * q ^ 2) ^ 2 ≤ (E.card : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hE 2
    calc (1 / 2 : ℝ) * ρ ^ 2 * q ^ 2 = (1 / 2 : ℝ) * (ρ * q ^ 2) ^ 2 / q ^ 2 := by
          field_simp [hq_pos.ne']
      _ ≤ (1 / 2 : ℝ) * (E.card : ℝ) ^ 2 / q ^ 2 := by gcongr
      _ ≤ (Ax.card : ℝ) * (Bx.card : ℝ) := hx_prod
  have hprod_nat_pos : 0 < Ax.card * Bx.card := by
    have h : (0 : ℝ) < ((Ax.card * Bx.card : ℕ) : ℝ) := by
      push_cast
      exact lt_of_lt_of_le (by positivity) hprod_ge
    exact_mod_cast h
  have hAx_ne : Ax.Nonempty := Finset.card_pos.mp (Nat.pos_of_mul_pos_right hprod_nat_pos)
  have hBx_ne : Bx.Nonempty := Finset.card_pos.mp (Nat.pos_of_mul_pos_left hprod_nat_pos)
  let T_c : Finset F := Finset.univ.filter fun c : F ↦ (triangleDistanceSet E a b c).Nonempty
  rcases le_total Bx.card Ax.card with hBA | hAB
  · obtain ⟨z₀, hz₀⟩ := hBx_ne
    have hz₀E : z₀ ∈ E := (Finset.mem_inter.mp hz₀).1
    have hz₀S : z₀ ∈ sphereAt 2 x b := (Finset.mem_inter.mp hz₀).2
    have hxz₀ : quadNormSq (x - z₀) ≠ 0 := by
      rwa [mem_sphereAt_iff.mp hz₀S]
    let Cset : Finset F := Ax.image fun y ↦ quadNormSq (y - z₀)
    have hC_sub : Cset ⊆ T_c := by
      intro c hc
      rw [Finset.mem_image] at hc
      rcases hc with ⟨y, hy, rfl⟩
      have hyE : y ∈ E := (Finset.mem_inter.mp hy).1
      have hyS : y ∈ sphereAt 2 x a := (Finset.mem_inter.mp hy).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (x, y, z₀), ?_⟩
      exact mem_triangleDistanceSet_iff.mpr
        ⟨hxE, hyE, hz₀E, mem_sphereAt_iff.mp hyS, mem_sphereAt_iff.mp hz₀S, rfl⟩
    have hAx_le : Ax.card ≤ 2 * Cset.card := by
      have hpart : Ax.card = ∑ c ∈ Cset, (Ax.filter fun y ↦ quadNormSq (y - z₀) = c).card := by
        simpa [Cset] using Finset.card_eq_sum_card_fiberwise
          (f := fun y ↦ quadNormSq (y - z₀)) (s := Ax) (t := Cset)
          (fun y hy ↦ Finset.mem_image_of_mem _ hy)
      rw [hpart]
      calc ∑ c ∈ Cset, (Ax.filter fun y ↦ quadNormSq (y - z₀) = c).card
          ≤ ∑ _c ∈ Cset, 2 := by
            refine Finset.sum_le_sum fun c _ ↦ ?_
            have hsub :
                (Ax.filter fun y ↦ quadNormSq (y - z₀) = c) ⊆
                  sphereAt 2 x a ∩ sphereAt 2 z₀ c := by
              intro y hy
              rw [Finset.mem_filter] at hy
              have hyS : y ∈ sphereAt 2 x a := (Finset.mem_inter.mp hy.1).2
              have hyz : y ∈ sphereAt 2 z₀ c := by
                rw [mem_sphereAt_iff, quadNormSq_sub_comm]
                exact hy.2
              exact Finset.mem_inter.mpr ⟨hyS, hyz⟩
            exact (Finset.card_le_card hsub).trans (card_inter_sphereAt_le_two hF hxz₀ a c)
        _ = 2 * Cset.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have hAx_sq : (1 / 2 : ℝ) * ρ ^ 2 * q ^ 2 ≤ (Ax.card : ℝ) ^ 2 := by
      have hBA_R : (Bx.card : ℝ) ≤ (Ax.card : ℝ) := by exact_mod_cast hBA
      calc (1 / 2 : ℝ) * ρ ^ 2 * q ^ 2 ≤ (Ax.card : ℝ) * (Bx.card : ℝ) := hprod_ge
        _ ≤ (Ax.card : ℝ) * (Ax.card : ℝ) := by gcongr
        _ = (Ax.card : ℝ) ^ 2 := (sq _).symm
    have hAx_lb : ρ * q / Real.sqrt 2 ≤ (Ax.card : ℝ) := by
      have hsq : (ρ * q / Real.sqrt 2) ^ 2 = (1 / 2 : ℝ) * ρ ^ 2 * q ^ 2 := by
        rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]
        ring
      calc ρ * q / Real.sqrt 2
          = Real.sqrt ((ρ * q / Real.sqrt 2) ^ 2) := (Real.sqrt_sq (by positivity)).symm
        _ ≤ Real.sqrt ((Ax.card : ℝ) ^ 2) := Real.sqrt_le_sqrt (hsq.symm ▸ hAx_sq)
        _ = (Ax.card : ℝ) := Real.sqrt_sq (Nat.cast_nonneg _)
    have hAx_leR : (Ax.card : ℝ) ≤ 2 * (Cset.card : ℝ) := by exact_mod_cast hAx_le
    have hC_leR : (Cset.card : ℝ) ≤ (T_c.card : ℝ) := by
      exact_mod_cast Finset.card_le_card hC_sub
    calc ρ * q / (2 * Real.sqrt 2) = (ρ * q / Real.sqrt 2) / 2 := by ring
      _ ≤ (Ax.card : ℝ) / 2 := div_le_div_of_nonneg_right hAx_lb (by norm_num)
      _ ≤ (Cset.card : ℝ) := by linarith
      _ ≤ (T_c.card : ℝ) := hC_leR
  · obtain ⟨y₀, hy₀⟩ := hAx_ne
    have hy₀E : y₀ ∈ E := (Finset.mem_inter.mp hy₀).1
    have hy₀S : y₀ ∈ sphereAt 2 x a := (Finset.mem_inter.mp hy₀).2
    have hxy₀ : quadNormSq (x - y₀) ≠ 0 := by
      rwa [mem_sphereAt_iff.mp hy₀S]
    let Cset : Finset F := Bx.image fun z ↦ quadNormSq (y₀ - z)
    have hC_sub : Cset ⊆ T_c := by
      intro c hc
      rw [Finset.mem_image] at hc
      rcases hc with ⟨z, hz, rfl⟩
      have hzE : z ∈ E := (Finset.mem_inter.mp hz).1
      have hzS : z ∈ sphereAt 2 x b := (Finset.mem_inter.mp hz).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (x, y₀, z), ?_⟩
      exact mem_triangleDistanceSet_iff.mpr
        ⟨hxE, hy₀E, hzE, mem_sphereAt_iff.mp hy₀S, mem_sphereAt_iff.mp hzS, rfl⟩
    have hBx_le : Bx.card ≤ 2 * Cset.card := by
      have hpart : Bx.card = ∑ c ∈ Cset, (Bx.filter fun z ↦ quadNormSq (y₀ - z) = c).card := by
        simpa [Cset] using Finset.card_eq_sum_card_fiberwise
          (f := fun z ↦ quadNormSq (y₀ - z)) (s := Bx) (t := Cset)
          (fun z hz ↦ Finset.mem_image_of_mem _ hz)
      rw [hpart]
      calc ∑ c ∈ Cset, (Bx.filter fun z ↦ quadNormSq (y₀ - z) = c).card
          ≤ ∑ _c ∈ Cset, 2 := by
            refine Finset.sum_le_sum fun c _ ↦ ?_
            have hsub :
                (Bx.filter fun z ↦ quadNormSq (y₀ - z) = c) ⊆
                  sphereAt 2 x b ∩ sphereAt 2 y₀ c := by
              intro z hz
              rw [Finset.mem_filter] at hz
              have hzS : z ∈ sphereAt 2 x b := (Finset.mem_inter.mp hz.1).2
              have hyz : z ∈ sphereAt 2 y₀ c := by
                rw [mem_sphereAt_iff]
                exact hz.2
              exact Finset.mem_inter.mpr ⟨hzS, hyz⟩
            exact (Finset.card_le_card hsub).trans (card_inter_sphereAt_le_two hF hxy₀ b c)
        _ = 2 * Cset.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have hBx_sq : (1 / 2 : ℝ) * ρ ^ 2 * q ^ 2 ≤ (Bx.card : ℝ) ^ 2 := by
      have hAB_R : (Ax.card : ℝ) ≤ (Bx.card : ℝ) := by exact_mod_cast hAB
      calc (1 / 2 : ℝ) * ρ ^ 2 * q ^ 2 ≤ (Ax.card : ℝ) * (Bx.card : ℝ) := hprod_ge
        _ ≤ (Bx.card : ℝ) * (Bx.card : ℝ) := by gcongr
        _ = (Bx.card : ℝ) ^ 2 := (sq _).symm
    have hBx_lb : ρ * q / Real.sqrt 2 ≤ (Bx.card : ℝ) := by
      have hsq : (ρ * q / Real.sqrt 2) ^ 2 = (1 / 2 : ℝ) * ρ ^ 2 * q ^ 2 := by
        rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]
        ring
      calc ρ * q / Real.sqrt 2
          = Real.sqrt ((ρ * q / Real.sqrt 2) ^ 2) := (Real.sqrt_sq (by positivity)).symm
        _ ≤ Real.sqrt ((Bx.card : ℝ) ^ 2) := Real.sqrt_le_sqrt (hsq.symm ▸ hBx_sq)
        _ = (Bx.card : ℝ) := Real.sqrt_sq (Nat.cast_nonneg _)
    have hBx_leR : (Bx.card : ℝ) ≤ 2 * (Cset.card : ℝ) := by exact_mod_cast hBx_le
    have hC_leR : (Cset.card : ℝ) ≤ (T_c.card : ℝ) := by
      exact_mod_cast Finset.card_le_card hC_sub
    calc ρ * q / (2 * Real.sqrt 2) = (ρ * q / Real.sqrt 2) / 2 := by ring
      _ ≤ (Bx.card : ℝ) / 2 := div_le_div_of_nonneg_right hBx_lb (by norm_num)
      _ ≤ (Cset.card : ℝ) := by linarith
      _ ≤ (T_c.card : ℝ) := hC_leR

/-- **Distance-triple lower bound**: over any finite field `F` of odd characteristic, if
`E ⊆ F^2` satisfies `|E| ≥ ρ q^2` for `36 / √q ≤ ρ ≤ 1`, then at least `(1 / 8) * ρ * q^3`
ordered distance triples `(a, b, c) ∈ F^3` are realized in `E`. -/
theorem card_distanceTriples_ge_of_density {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) (E : Finset (Fin 2 → F)) {ρ : ℝ}
    (hC : 36 / Real.sqrt (Fintype.card F : ℝ) ≤ ρ) (hρ1 : ρ ≤ 1)
    (hE : ρ * (Fintype.card F : ℝ) ^ 2 ≤ (E.card : ℝ)) :
    (1 / 8 : ℝ) * ρ * (Fintype.card F : ℝ) ^ 3 ≤
      ((Finset.univ.filter fun t : F × F × F ↦
          (triangleDistanceSet E t.1 t.2.1 t.2.2).Nonempty).card : ℝ) := by
  let q : ℝ := (Fintype.card F : ℝ)
  have hq_pos : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  have hsqrt_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq_pos
  have hρ_pos : 0 < ρ := lt_of_lt_of_le (by positivity) hC
  have hsqrt_ge : 36 ≤ Real.sqrt q := by
    have h1 : 36 / Real.sqrt q ≤ 1 := hC.trans hρ1
    exact (div_le_one hsqrt_pos).mp h1
  have hq_ge : 1296 ≤ q := by
    have hsq := pow_le_pow_left₀ (by norm_num) hsqrt_ge 2
    rw [Real.sq_sqrt hq_pos.le] at hsq
    linarith
  let F₀ : Finset F := Finset.univ.erase (0 : F)
  let T : Finset (F × F × F) :=
    Finset.univ.filter fun t ↦ (triangleDistanceSet E t.1 t.2.1 t.2.2).Nonempty
  let S (ab : F × F) : Finset (F × F × F) :=
    (Finset.univ.filter fun c : F ↦ (triangleDistanceSet E ab.1 ab.2 c).Nonempty).image
      fun c ↦ (ab.1, ab.2, c)
  have hsub : (F₀ ×ˢ F₀).biUnion S ⊆ T := by
    intro t ht
    rw [Finset.mem_biUnion] at ht
    rcases ht with ⟨ab, _, htS⟩
    rw [Finset.mem_image] at htS
    rcases htS with ⟨c, hc, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hc).2⟩
  have hdisj : Set.PairwiseDisjoint (↑(F₀ ×ˢ F₀) : Set (F × F)) S := by
    intro ab₁ _ ab₂ _ hne
    refine Finset.disjoint_left.mpr fun t ht1 ht2 ↦ ?_
    rw [Finset.mem_image] at ht1 ht2
    rcases ht1 with ⟨c₁, _, rfl⟩
    rcases ht2 with ⟨c₂, _, ht⟩
    apply hne
    exact Prod.ext (congrArg Prod.fst ht).symm (congrArg (fun u : F × F × F ↦ u.2.1) ht).symm
  have hbi_card : ((F₀ ×ˢ F₀).biUnion S).card = ∑ ab ∈ F₀ ×ˢ F₀, (S ab).card :=
    Finset.card_biUnion hdisj
  have hSab_card (ab : F × F) :
      (S ab).card =
        (Finset.univ.filter fun c : F ↦ (triangleDistanceSet E ab.1 ab.2 c).Nonempty).card := by
    refine Finset.card_image_of_injective _ fun c₁ c₂ hc ↦ ?_
    exact congrArg (fun u : F × F × F ↦ u.2.2) hc
  have hsum_ge :
      ((F₀.card : ℝ) ^ 2) * (ρ * q / (2 * Real.sqrt 2)) ≤ (T.card : ℝ) := by
    have hcard_le : ((F₀ ×ˢ F₀).biUnion S).card ≤ T.card := Finset.card_le_card hsub
    have hcard_leR : (∑ ab ∈ F₀ ×ˢ F₀, ((S ab).card : ℝ)) ≤ (T.card : ℝ) := by
      have h : (∑ ab ∈ F₀ ×ˢ F₀, (S ab).card : ℕ) ≤ T.card := hbi_card ▸ hcard_le
      exact_mod_cast h
    have hterm : ∀ ab ∈ F₀ ×ˢ F₀, ρ * q / (2 * Real.sqrt 2) ≤ ((S ab).card : ℝ) := by
      intro ab hab
      rw [Finset.mem_product] at hab
      have ha : ab.1 ≠ 0 := (Finset.mem_erase.mp hab.1).1
      have hb : ab.2 ≠ 0 := (Finset.mem_erase.mp hab.2).1
      rw [hSab_card ab]
      exact card_realized_c_ge_of_ne_zero hF E hC hE ha hb
    have hsum_lb :
        (F₀.card : ℝ) ^ 2 * (ρ * q / (2 * Real.sqrt 2)) ≤
          ∑ ab ∈ F₀ ×ˢ F₀, ((S ab).card : ℝ) := by
      calc (F₀.card : ℝ) ^ 2 * (ρ * q / (2 * Real.sqrt 2))
          = (((F₀ ×ˢ F₀).card : ℕ) : ℝ) * (ρ * q / (2 * Real.sqrt 2)) := by
            rw [Finset.card_product, Nat.cast_mul, sq]
        _ = ∑ _ab ∈ F₀ ×ˢ F₀, (ρ * q / (2 * Real.sqrt 2)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ ab ∈ F₀ ×ˢ F₀, ((S ab).card : ℝ) := Finset.sum_le_sum hterm
    exact hsum_lb.trans hcard_leR
  have hF0_card : (F₀.card : ℝ) = q - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ (0 : F)), Finset.card_univ,
      Nat.cast_sub Fintype.card_pos, Nat.cast_one]
  have hF0_lb : (3 / 4 : ℝ) * q ≤ (F₀.card : ℝ) := by
    rw [hF0_card]
    linarith
  have hF0_sq : (9 / 16 : ℝ) * q ^ 2 ≤ (F₀.card : ℝ) ^ 2 := by
    have hsq := pow_le_pow_left₀ (by positivity) hF0_lb 2
    nlinarith
  have hrt2 : Real.sqrt 2 ≤ 2 := by
    rw [Real.sqrt_le_iff]
    norm_num
  have hc_lb : ρ * q / 4 ≤ ρ * q / (2 * Real.sqrt 2) := by
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  calc (1 / 8 : ℝ) * ρ * q ^ 3
      ≤ (9 / 64 : ℝ) * ρ * q ^ 3 := by nlinarith [pow_pos hq_pos 3, hρ_pos]
    _ = ((9 / 16 : ℝ) * q ^ 2) * (ρ * q / 4) := by ring
    _ ≤ (F₀.card : ℝ) ^ 2 * (ρ * q / (2 * Real.sqrt 2)) :=
        mul_le_mul hF0_sq hc_lb (by positivity) (by positivity)
    _ ≤ (T.card : ℝ) := hsum_ge

/-- **Planar triangle class lower bound (explicit constants `C = 36`, `c = 1 / 8`)**: over any
finite field `F` with `ringChar F ≠ 2`, if `E : Finset (Fin 2 → F)` satisfies `|E| ≥ ρ * q^2` for
`36 / √q ≤ ρ ≤ 1`, then `(triangleClasses F E).card ≥ (1 / 8) * ρ * q^3`. -/
theorem card_triangleClasses_ge_of_density {F : Type*} [Field F] [Fintype F]
    (hF : ringChar F ≠ 2) (E : Finset (Fin 2 → F)) {ρ : ℝ}
    (hC : 36 / Real.sqrt (Fintype.card F : ℝ) ≤ ρ) (hρ1 : ρ ≤ 1)
    (hE : ρ * (Fintype.card F : ℝ) ^ 2 ≤ (E.card : ℝ)) :
    (1 / 8 : ℝ) * ρ * (Fintype.card F : ℝ) ^ 3 ≤ ((triangleClasses F E).card : ℝ) := by
  classical
  have hpts := card_distanceTriples_ge_of_density hF E hC hρ1 hE
  have htri :
      ((Finset.univ.filter fun t : F × F × F ↦
          (triangleDistanceSet E t.1 t.2.1 t.2.2).Nonempty).card : ℝ) ≤
        ((triangleClasses F E).card : ℝ) := by
    exact_mod_cast card_distanceTriples_le_card_triangleClasses E
  exact hpts.trans htri

/-- **Planar triangle class lower bound (existential form)**: there exist universal constants
`C > 0` and `c > 0` such that for every finite field `F` with `ringChar F ≠ 2`, every subset
`E ⊆ F^2`, and every `ρ` with `C / √q ≤ ρ ≤ 1` and `|E| ≥ ρ q^2`, we have `|T_3(E)| ≥ c ρ q^3`. -/
theorem main_theorem :
    ∃ C > (0 : ℝ), ∃ c > (0 : ℝ),
      ∀ {F : Type*} [Field F] [Fintype F], ringChar F ≠ 2 →
        ∀ (E : Finset (Fin 2 → F)) (ρ : ℝ),
          C / Real.sqrt (Fintype.card F : ℝ) ≤ ρ → ρ ≤ 1 →
            ρ * (Fintype.card F : ℝ) ^ 2 ≤ (E.card : ℝ) →
              c * ρ * (Fintype.card F : ℝ) ^ 3 ≤ ((triangleClasses F E).card : ℝ) := by
  refine ⟨36, by norm_num, 1 / 8, by norm_num, fun {_} _ _ hF E ρ hC hρ1 hE ↦ ?_⟩
  exact card_triangleClasses_ge_of_density hF E hC hρ1 hE

/-- Non-vacuity witness: for any prime `p ≥ 1296`, `ZMod p` with `E = Finset.univ` and `ρ = 1`
jointly satisfies every hypothesis of `card_triangleClasses_ge_of_density`, yielding
`(1 / 8) * p^3 ≤ (triangleClasses (ZMod p) Finset.univ).card`. -/
theorem witness_main_triangle_bound (p : ℕ) [Fact p.Prime] (hp : 1296 ≤ p) :
    ringChar (ZMod p) ≠ 2 ∧
      36 / Real.sqrt (Fintype.card (ZMod p) : ℝ) ≤ (1 : ℝ) ∧
      (1 : ℝ) ≤ 1 ∧
      (1 : ℝ) * (Fintype.card (ZMod p) : ℝ) ^ 2 ≤
        ((Finset.univ : Finset (Fin 2 → ZMod p)).card : ℝ) ∧
      (1 / 8 : ℝ) * (1 : ℝ) * (Fintype.card (ZMod p) : ℝ) ^ 3 ≤
        ((triangleClasses (ZMod p) Finset.univ).card : ℝ) := by
  have hchar : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    omega
  have hC : 36 / Real.sqrt (Fintype.card (ZMod p) : ℝ) ≤ (1 : ℝ) := by
    rw [ZMod.card]
    have hpos : (0 : ℝ) < Real.sqrt (p : ℝ) :=
      Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < p))
    rw [div_le_one hpos]
    have hpR : (36 : ℝ) ^ 2 ≤ (p : ℝ) := by
      have h1 : 1296 ≤ p := hp
      exact_mod_cast h1
    calc (36 : ℝ) = Real.sqrt ((36 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt (p : ℝ) := Real.sqrt_le_sqrt hpR
  have hE : (1 : ℝ) * (Fintype.card (ZMod p) : ℝ) ^ 2 ≤
      ((Finset.univ : Finset (Fin 2 → ZMod p)).card : ℝ) := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, one_mul, Nat.cast_pow]
  have hT := card_triangleClasses_ge_of_density hchar (Finset.univ : Finset (Fin 2 → ZMod p))
    hC le_rfl hE
  exact ⟨hchar, hC, le_rfl, hE, hT⟩

/-- Unconditional existential non-vacuity witness producing a prime `p ≥ 1296` over which
all hypotheses of `card_triangleClasses_ge_of_density` hold simultaneously with a strictly
positive lower bound on `triangleClasses`. -/
theorem witness_main_triangle_bound_exists :
    ∃ (p : ℕ) (_ : Fact p.Prime), 1296 ≤ p ∧
      (0 : ℝ) < ((triangleClasses (ZMod p) Finset.univ).card : ℝ) := by
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes 1296
  have : Fact p.Prime := ⟨hp_prime⟩
  have hpos : (0 : ℝ) < (1 / 8 : ℝ) * (1 : ℝ) * (Fintype.card (ZMod p) : ℝ) ^ 3 := by
    rw [ZMod.card]
    have : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
    positivity
  exact ⟨p, inferInstance, hp_ge, lt_of_lt_of_le hpos (witness_main_triangle_bound p hp_ge).2.2.2.2⟩

end MainResults

end Papers.arxiv_0804_4894
