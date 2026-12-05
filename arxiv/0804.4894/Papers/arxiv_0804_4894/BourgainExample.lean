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

import PaperLib.Combinatorics.PlanarDistance.Circle

/-!
# Finite-Field Analog of Bourgain's Example

This module formalizes Section 1.1 of `arXiv:0804.4894v1`, proving the finite-field parallelogram
identity, the radial-sumset obstruction preventing three-term arithmetic progressions
`(x, y, (x + y) / 2)` in unions of circles `E = ⋃ t ∈ A, S_t`, and the explicit positive-density
construction over `ZMod p` for primes `p ≥ 257`.

## Main declarations

- `Papers.«arxiv-0804.4894».parallelogram_identity`,
  `Papers.«arxiv-0804.4894».quadNormSq_sub_eq_sumset`: finite-field parallelogram law.
- `Papers.«arxiv-0804.4894».bourgainSumset`, `Papers.«arxiv-0804.4894».bourgainSet`: the radial
  sumset `2A + 2A - 4A` and union of circles `E = ⋃_{t ∈ A} S_t`.
- `Papers.«arxiv-0804.4894».not_midpoint_mem_bourgainSet`,
  `Papers.«arxiv-0804.4894».card_bourgainSet_ge`: midpoint exclusion and density lower bound.
- `Papers.«arxiv-0804.4894».bourgainPrimeRadii`,
  `Papers.«arxiv-0804.4894».bourgainExample_zmod_prime`: explicit positive-density counterexample
  over `ZMod p` for every prime `p ≥ 257`.

## Source correspondence

`main.tex` (`arXiv:0804.4894v1`):
- Subsection 1.1 (`Finite field analog of Bourgain's example`, lines 149–175):
  `parallelogram_identity`, `quadNormSq_sub_eq_sumset`, `bourgainSumset`, `bourgainSet`,
  `not_midpoint_mem_bourgainSet`, `card_bourgainSet_ge`, `bourgainExample_zmod_prime`.
-/

public section

namespace Papers.arxiv_0804_4894

open PaperLib.FiniteFieldDistance

/-! ### Parallelogram identity and radial sumset obstruction -/

section Parallelogram

variable {F : Type*} [Field F]

/-- Finite-field parallelogram identity for `quadNormSq`: when `ringChar F ≠ 2`,
`2 * ‖(x + y) / 2‖ + 2 * ‖(x - y) / 2‖ = ‖x‖ + ‖y‖`. -/
theorem parallelogram_identity (hF : ringChar F ≠ 2) {d : ℕ} (x y : Fin d → F) :
    2 * quadNormSq ((2 : F)⁻¹ • (x + y)) + 2 * quadNormSq ((2 : F)⁻¹ • (x - y)) =
      quadNormSq x + quadNormSq y := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  simp only [quadNormSq_def, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  field_simp [h2]
  ring

/-- Rewriting `‖x - y‖` in terms of `‖x‖`, `‖y‖`, and `‖(x + y) / 2‖`:
`‖x - y‖ = 2 * ‖x‖ + 2 * ‖y‖ - 4 * ‖(x + y) / 2‖`. -/
theorem quadNormSq_sub_eq_sumset (hF : ringChar F ≠ 2) {d : ℕ} (x y : Fin d → F) :
    quadNormSq (x - y) =
      2 * quadNormSq x + 2 * quadNormSq y - 4 * quadNormSq ((2 : F)⁻¹ • (x + y)) := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  have hpar := parallelogram_identity hF x y
  have hdiff : quadNormSq (x - y) = 4 * quadNormSq ((2 : F)⁻¹ • (x - y)) := by
    simp only [quadNormSq_def, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    field_simp [h2]
    ring
  linear_combination hdiff + 2 * hpar

end Parallelogram

/-! ### Bourgain sumset and union-of-circles construction -/

section Sumset

variable {F : Type*} [Field F] [DecidableEq F]

/-- The radial sumset `2 * A + 2 * A - 4 * A` in `F`. -/
def bourgainSumset (A : Finset F) : Finset F :=
  (A ×ˢ A ×ˢ A).image fun t ↦ 2 * t.1 + 2 * t.2.1 - 4 * t.2.2

theorem bourgainSumset_def (A : Finset F) :
    bourgainSumset A = (A ×ˢ A ×ˢ A).image fun t ↦ 2 * t.1 + 2 * t.2.1 - 4 * t.2.2 := by
  rw [bourgainSumset]

@[simp, grind =]
theorem mem_bourgainSumset_iff {A : Finset F} {s : F} :
    s ∈ bourgainSumset A ↔ ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, 2 * a + 2 * b - 4 * c = s := by
  rw [bourgainSumset_def]
  simp only [Finset.mem_image, Finset.mem_product, Prod.exists]
  constructor
  · rintro ⟨a, b, c, ⟨ha, hb, hc⟩, rfl⟩
    exact ⟨a, ha, b, hb, c, hc, rfl⟩
  · rintro ⟨a, ha, b, hb, c, hc, rfl⟩
    exact ⟨a, b, c, ⟨ha, hb, hc⟩, rfl⟩

end Sumset

section SumsetAndCircles

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- The union of origin-centered circles `E = ⋃ t ∈ A, S_t` in `Fin 2 → F`. -/
def bourgainSet (A : Finset F) : Finset (Fin 2 → F) :=
  Finset.univ.filter fun x ↦ quadNormSq x ∈ A

theorem bourgainSet_def (A : Finset F) :
    bourgainSet A = Finset.univ.filter fun x ↦ quadNormSq x ∈ A := by
  rw [bourgainSet]

@[simp, grind =]
theorem mem_bourgainSet_iff {A : Finset F} {x : Fin 2 → F} :
    x ∈ bourgainSet A ↔ quadNormSq x ∈ A := by
  rw [bourgainSet_def]
  simp

/-- If `x, y ∈ bourgainSet A` and `quadNormSq (x - y) ∉ 2A + 2A - 4A`, then the midpoint
`(2 : F)⁻¹ • (x + y)` cannot belong to `bourgainSet A`. -/
theorem not_midpoint_mem_bourgainSet (hF : ringChar F ≠ 2) {A : Finset F}
    {x y : Fin 2 → F} (hx : x ∈ bourgainSet A) (hy : y ∈ bourgainSet A)
    (hdist : quadNormSq (x - y) ∉ bourgainSumset A) :
    (2 : F)⁻¹ • (x + y) ∉ bourgainSet A := by
  intro hm
  apply hdist
  rw [mem_bourgainSet_iff] at hx hy hm
  rw [mem_bourgainSumset_iff]
  exact ⟨quadNormSq x, hx, quadNormSq y, hy, quadNormSq ((2 : F)⁻¹ • (x + y)), hm,
    (quadNormSq_sub_eq_sumset hF x y).symm⟩

/-- Cardinality lower bound `|A| * (q - 1) ≤ |bourgainSet A|` when `0 ∉ A` and `ringChar F ≠ 2`. -/
theorem card_bourgainSet_ge (hF : ringChar F ≠ 2) {A : Finset F} (h0 : (0 : F) ∉ A) :
    A.card * (Fintype.card F - 1) ≤ (bourgainSet A).card := by
  have hunion : bourgainSet A = A.biUnion (sphere 2) := by
    ext x
    simp [mem_bourgainSet_iff, mem_sphere_iff]
  rw [hunion, Finset.card_biUnion]
  · calc A.card * (Fintype.card F - 1)
        = ∑ _t ∈ A, (Fintype.card F - 1) := by
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ t ∈ A, (sphere 2 t).card := by
          refine Finset.sum_le_sum fun t ht ↦ ?_
          have ht0 : t ≠ 0 := fun h ↦ h0 (h ▸ ht)
          have hcard : (sphere 2 t).card = (PlanarDistance.planarCircle t).card := by
            refine Finset.card_equiv (finTwoArrowEquiv F) fun x ↦ ?_
            rw [PlanarDistance.mem_planarCircle_iff, mem_sphere_iff,
              quadNormSq_fin_two_eq_planarNormSq]
            rfl
          rw [hcard]
          exact PlanarDistance.sub_one_le_card_planarCircle_of_ne_zero hF ht0
  · intro t₁ _ t₂ _ hne
    exact Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
      rw [mem_sphere_iff] at hx1 hx2
      exact hne (hx1.symm.trans hx2)

end SumsetAndCircles

/-! ### Explicit prime-field construction (`p ≥ 257`) -/

section PrimeFieldExample

/-- The set of multiples of `8` in `[1, p / 32]` (equivalently `8 * k` for `1 ≤ k ≤ p / 256`)
inside `ZMod p`. -/
def bourgainPrimeRadii (p : ℕ) : Finset (ZMod p) :=
  (Finset.Icc 1 (p / 256)).image fun k : ℕ ↦ ((8 * k : ℕ) : ZMod p)

theorem bourgainPrimeRadii_def (p : ℕ) :
    bourgainPrimeRadii p = (Finset.Icc 1 (p / 256)).image fun k : ℕ ↦ ((8 * k : ℕ) : ZMod p) := by
  rw [bourgainPrimeRadii]

/-- For every prime `p ≥ 257`, `E = bourgainSet (bourgainPrimeRadii p)` has density at least
`1 / 1024`, `1 ∉ 2A + 2A - 4A` (so `2A + 2A - 4A ≠ ZMod p`), and there exists a nonzero distance
(`1`) realized in `(ZMod p)^2` for which no midpoint triple `(x, y, (x + y) / 2)` with
`‖x - y‖ = 1` lies in `E^3`. -/
theorem bourgainExample_zmod_prime (p : ℕ) [Fact p.Prime] (hp : 257 ≤ p) :
    let A := bourgainPrimeRadii p
    let E := bourgainSet A
    (0 : ZMod p) ∉ A ∧
      (1 : ZMod p) ∉ bourgainSumset A ∧
      bourgainSumset A ≠ Finset.univ ∧
      (1 / 1024 : ℝ) * (p : ℝ) ^ 2 ≤ (E.card : ℝ) ∧
      (∃ x₀ y₀ : Fin 2 → ZMod p, quadNormSq (x₀ - y₀) = 1) ∧
      ∀ x y : Fin 2 → ZMod p, quadNormSq (x - y) = 1 →
        ¬ (x ∈ E ∧ y ∈ E ∧ (2 : ZMod p)⁻¹ • (x + y) ∈ E) := by
  dsimp only
  have hchar : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    omega
  have h0 : (0 : ZMod p) ∉ bourgainPrimeRadii p := by
    rw [bourgainPrimeRadii_def, Finset.mem_image]
    rintro ⟨k, hk, heq⟩
    rw [Finset.mem_Icc] at hk
    have hlt : 8 * k < p := by omega
    have hpos : 0 < 8 * k := by omega
    have hdvd : p ∣ 8 * k := (ZMod.natCast_eq_zero_iff (8 * k) p).mp heq
    have hle : p ≤ 8 * k := Nat.le_of_dvd hpos hdvd
    omega
  have h1 : (1 : ZMod p) ∉ bourgainSumset (bourgainPrimeRadii p) := by
    rw [mem_bourgainSumset_iff]
    rintro ⟨a, ha, b, hb, c, hc, hsum⟩
    rw [bourgainPrimeRadii_def, Finset.mem_image] at ha hb hc
    rcases ha with ⟨k₁, hk₁, rfl⟩
    rcases hb with ⟨k₂, hk₂, rfl⟩
    rcases hc with ⟨k₃, hk₃, rfl⟩
    rw [Finset.mem_Icc] at hk₁ hk₂ hk₃
    let m : ℤ := 2 * (8 * (k₁ : ℤ)) + 2 * (8 * (k₂ : ℤ)) - 4 * (8 * (k₃ : ℤ))
    have hm_cast : (m : ZMod p) = (1 : ZMod p) := by
      simpa [m, Int.cast_sub, Int.cast_add, Int.cast_mul] using hsum
    have hdvd : (p : ℤ) ∣ m - 1 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      exact sub_eq_zero.mpr hm_cast
    have hm_upper : m ≤ (p : ℤ) / 8 := by
      dsimp only [m]
      omega
    have hm_lower : -((p : ℤ) / 8) ≤ m := by
      dsimp only [m]
      omega
    have hmeven : m % 2 = 0 := by
      dsimp only [m]
      omega
    rcases hdvd with ⟨q, hq⟩
    have hq_bounds : -((p : ℤ)) < m - 1 ∧ m - 1 < (p : ℤ) := by omega
    have hq0 : q = 0 := by nlinarith
    have hm1 : m = 1 := by rw [hq0, mul_zero] at hq; omega
    omega
  have hne_univ : bourgainSumset (bourgainPrimeRadii p) ≠ Finset.univ := by
    intro h
    apply h1
    rw [h]
    exact Finset.mem_univ 1
  have hA_card : (bourgainPrimeRadii p).card = p / 256 := by
    rw [bourgainPrimeRadii_def, Finset.card_image_of_injOn, Nat.card_Icc]
    · omega
    · intro k₁ hk₁ k₂ hk₂ heq
      rw [Finset.mem_coe, Finset.mem_Icc] at hk₁ hk₂
      have h1_lt : 8 * k₁ < p := by omega
      have h2_lt : 8 * k₂ < p := by omega
      have hval := congrArg ZMod.val heq
      rw [ZMod.val_natCast_of_lt h1_lt, ZMod.val_natCast_of_lt h2_lt] at hval
      omega
  have hE_card :
      (1 / 1024 : ℝ) * (p : ℝ) ^ 2 ≤ ((bourgainSet (bourgainPrimeRadii p)).card : ℝ) := by
    have hnat := card_bourgainSet_ge hchar h0
    rw [hA_card, ZMod.card] at hnat
    have hdiv : p ≤ 512 * (p / 256) := by omega
    have hpm1 : p ≤ 2 * (p - 1) := by omega
    have hreal_nat : ((p / 256 : ℕ) : ℝ) * ((p - 1 : ℕ) : ℝ) ≤
        ((bourgainSet (bourgainPrimeRadii p)).card : ℝ) := by
      exact_mod_cast hnat
    have hdivR : (p : ℝ) / 512 ≤ ((p / 256 : ℕ) : ℝ) := by
      have : (p : ℝ) ≤ 512 * ((p / 256 : ℕ) : ℝ) := by exact_mod_cast hdiv
      linarith
    have hpm1R : (p : ℝ) / 2 ≤ ((p - 1 : ℕ) : ℝ) := by
      have : (p : ℝ) ≤ 2 * ((p - 1 : ℕ) : ℝ) := by exact_mod_cast hpm1
      linarith
    calc (1 / 1024 : ℝ) * (p : ℝ) ^ 2
        = ((p : ℝ) / 512) * ((p : ℝ) / 2) := by ring
      _ ≤ ((p / 256 : ℕ) : ℝ) * ((p - 1 : ℕ) : ℝ) := by
          exact mul_le_mul hdivR hpm1R (by positivity) (by positivity)
      _ ≤ ((bourgainSet (bourgainPrimeRadii p)).card : ℝ) := hreal_nat
  have hex : ∃ x₀ y₀ : Fin 2 → ZMod p, quadNormSq (x₀ - y₀) = 1 := by
    refine ⟨![1, 0], 0, ?_⟩
    simp [quadNormSq_def, Fin.sum_univ_two]
  refine ⟨h0, h1, hne_univ, hE_card, hex, fun x y hxy ⟨hx, hy, hm⟩ ↦ ?_⟩
  apply not_midpoint_mem_bourgainSet hchar hx hy
  · rwa [hxy]
  · exact hm

end PrimeFieldExample

end Papers.arxiv_0804_4894
