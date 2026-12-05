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
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import Papers.arxiv_0804_4894.Defs

import PaperLib.Combinatorics.Additive.FiniteFieldDistance.SphereFourier
import PaperLib.Combinatorics.FiniteFieldIncidence.EuclideanDistance
import PaperLib.Combinatorics.PlanarDistance.Circle
import PaperLib.Combinatorics.PlanarDistance.Fourier
import PaperLib.FieldTheory.Finite.QuadraticInvolution

/-!
# Discrete Fourier Analysis, Sphere Bounds, and Two-Point Distance Estimates

This module formalizes the finite-field Fourier preliminaries, sphere Fourier decay and size
asymptotics, and the $d$-dimensional two-point distance incidence estimate from `arXiv:0804.4894v1`.

## Main declarations

- `Papers.«arxiv-0804.4894».orthogonality`: character orthogonality on `Fin d → F`.
- `Papers.«arxiv-0804.4894».fourier_zero`, `Papers.«arxiv-0804.4894».plancherel`,
  `Papers.«arxiv-0804.4894».fourier_inversion`: basic discrete Fourier identities.
- `Papers.«arxiv-0804.4894».norm_vecFourier_sphereIndicator_le_rpow`,
  `Papers.«arxiv-0804.4894».abs_card_sphere_sub_pow_le`,
  `Papers.«arxiv-0804.4894».card_sphere_fin_two_eq`,
  `Papers.«arxiv-0804.4894».abs_card_sphere_fin_two_sub_le`: sphere Fourier decay and sizes.
- `Papers.«arxiv-0804.4894».abs_distCount_sub_le`,
  `Papers.«arxiv-0804.4894».abs_distCount_fin_two_sub_le`: $d$-dimensional and planar two-point
  distance estimates.

## Source correspondence

`main.tex` (`arXiv:0804.4894v1`):
- Lines 238–239: `orthogonality`.
- Lemma 2.4 (lines 241–252): `fourier_zero`, `plancherel`, `fourier_inversion`.
- Theorem 3.1 (lines 264–266, proved lines 352–380): `abs_distCount_sub_le`.
- Lemma 3.2 (lines 278–284, proved lines 382–402):
  `norm_vecFourier_sphereIndicator_le_rpow`, `abs_card_sphere_sub_pow_le`.

## Formalization notes

Lemma 3.2 is proved for `d ≥ 2`, and Theorem 3.1 holds in all dimensions `d : ℕ` (the paper's
Fourier proof covers `d ≥ 2` via Lemma 3.2, while elementary `d = 0, 1` bounds match the same
`4 q^((d-1)/2) |E|` estimate).
-/

public section

namespace Papers.arxiv_0804_4894

open PaperLib.FiniteFieldDistance
open scoped Matrix

/-! ### Discrete Fourier transform properties (Lemma `ft`) -/

section FourierProperties

variable {F : Type*} [Field F] [Fintype F] {d : ℕ}

/-- Normalized character orthogonality on `Fin d → F` for any nontrivial additive character
`e : AddChar F ℂ`. -/
theorem orthogonality [DecidableEq F] {e : AddChar F ℂ} (he : e ≠ 1) (m : Fin d → F) :
    ((Fintype.card F : ℂ) ^ d)⁻¹ * ∑ x : Fin d → F, e (-(x ⬝ᵥ m)) =
      if m = 0 then 1 else 0 := by
  have he' : e.IsPrimitive := AddChar.IsPrimitive.of_ne_one he
  have hre : ∑ x : Fin d → F, e (-(x ⬝ᵥ m)) = ∑ x : Fin d → F, e (x ⬝ᵥ (-m)) := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [dotProduct_neg]
  rw [hre, sum_addChar_dotProduct_eq_ite he' (-m)]
  have hq : ((Fintype.card F : ℂ) ^ d) ≠ 0 :=
    pow_ne_zero d (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  by_cases hm : m = 0
  · subst hm
    simp [hq]
  · simp [hm]

/-- Zero-frequency evaluation of `vecFourier e f`. -/
theorem fourier_zero (e : AddChar F ℂ) (f : (Fin d → F) → ℂ) :
    vecFourier e f 0 = ((Fintype.card F : ℂ) ^ d)⁻¹ * ∑ x : Fin d → F, f x :=
  vecFourier_apply_zero e f

/-- Plancherel identity for `vecFourier` with a nontrivial additive character `e : AddChar F ℂ`. -/
theorem plancherel {e : AddChar F ℂ} (he : e ≠ 1) (f g : (Fin d → F) → ℂ) :
    ((Fintype.card F : ℂ) ^ d)⁻¹ * ∑ x : Fin d → F, f x * starRingEnd ℂ (g x) =
      ∑ m : Fin d → F, vecFourier e f m * starRingEnd ℂ (vecFourier e g m) := by
  have he' : e.IsPrimitive := AddChar.IsPrimitive.of_ne_one he
  simpa only [RCLike.star_def] using (sum_vecFourier_mul_conj he' f g).symm

/-- Discrete Fourier inversion on `Fin d → F` for any nontrivial additive character
`e : AddChar F ℂ`. -/
theorem fourier_inversion {e : AddChar F ℂ} (he : e ≠ 1) (f : (Fin d → F) → ℂ)
    (x : Fin d → F) :
    ∑ m : Fin d → F, vecFourier e f m * e (x ⬝ᵥ m) = f x := by
  have he' : e.IsPrimitive := AddChar.IsPrimitive.of_ne_one he
  have hinv := vecFourier_inversion he' f x
  have hcomm :
      ∑ m : Fin d → F, vecFourier e f m * e (x ⬝ᵥ m) =
        ∑ m : Fin d → F, e (m ⬝ᵥ x) * vecFourier e f m := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [mul_comm, dotProduct_comm]
  rw [hcomm, hinv]

end FourierProperties

/-! ### Fourier decay and cardinalities of spheres (Lemma 3.2) -/

section SphereEstimates

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Nonzero-frequency decay bound for the sphere indicator (`rpow` form `2 * q ^ (-(d + 1) / 2)`),
holding for `d ≥ 2`, `ringChar F ≠ 2`, nonzero radius `b ≠ 0`, nonzero frequency `m ≠ 0`, and
any nontrivial additive character `e : AddChar F ℂ`. -/
theorem norm_vecFourier_sphereIndicator_le_rpow (hF : ringChar F ≠ 2) {d : ℕ} (hd : 2 ≤ d)
    {e : AddChar F ℂ} (he : e ≠ 1) {b : F} (hb : b ≠ 0) {m : Fin d → F} (hm : m ≠ 0) :
    ‖vecFourier e (sphereIndicator d b) m‖ ≤
      2 * (Fintype.card F : ℝ) ^ (-((d : ℝ) + 1) / 2) := by
  have he' : e.IsPrimitive := AddChar.IsPrimitive.of_ne_one he
  have hle := FiniteFieldIncidence.norm_vecFourier_sphereIndicator_le hF hd he' hb hm
  set q : ℝ := (Fintype.card F : ℝ)
  have hq_pos : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  have hrpow :
      2 * q ^ (((d : ℝ) - 1) / 2) / q ^ d = 2 * q ^ (-((d : ℝ) + 1) / 2) := by
    rw [div_eq_mul_inv, mul_assoc]
    congr 1
    rw [← Real.rpow_natCast q d, ← Real.rpow_neg hq_pos.le, ← Real.rpow_add hq_pos]
    congr 1
    ring
  rwa [hrpow] at hle

/-- Sphere cardinality asymptotic in dimension `d ≥ 2` over a finite field of odd characteristic:
`|(sphere d a).card - q ^ (d - 1)| ≤ 2 * q ^ ((d - 1) / 2)` for `a ≠ 0`. -/
theorem abs_card_sphere_sub_pow_le (hF : ringChar F ≠ 2) {d : ℕ} (hd : 2 ≤ d)
    {a : F} (ha : a ≠ 0) :
    |((sphere d a).card : ℝ) - (Fintype.card F : ℝ) ^ (d - 1)| ≤
      2 * (Fintype.card F : ℝ) ^ (((d : ℝ) - 1) / 2) :=
  FiniteFieldIncidence.abs_card_sphere_sub_pow_le hF hd ha

/-- Exact cardinality of a 2D nonzero-radius sphere `sphere 2 a` over a finite field of odd
characteristic: `|S_a| = q - quadraticChar F (-1)`. -/
theorem card_sphere_fin_two_eq (hF : ringChar F ≠ 2) {a : F} (ha : a ≠ 0) :
    ((sphere 2 a).card : ℤ) = (Fintype.card F : ℤ) - quadraticChar F (-1) := by
  have hcard : (sphere 2 a).card = (PlanarDistance.planarCircle a).card := by
    refine Finset.card_equiv (finTwoArrowEquiv F) fun x ↦ ?_
    rw [PlanarDistance.mem_planarCircle_iff, mem_sphere_iff,
      quadNormSq_fin_two_eq_planarNormSq]
    rfl
  rw [hcard, PlanarDistance.card_planarCircle_eq_sub_quadraticChar hF ha]

/-- In dimension `d = 2`, `|(sphere 2 a).card - q| ≤ 1` for `a ≠ 0` and `ringChar F ≠ 2`. -/
theorem abs_card_sphere_fin_two_sub_le (hF : ringChar F ≠ 2) {a : F} (ha : a ≠ 0) :
    |((sphere 2 a).card : ℝ) - (Fintype.card F : ℝ)| ≤ 1 := by
  have h := card_sphere_fin_two_eq hF ha
  have hreal :
      ((sphere 2 a).card : ℝ) - (Fintype.card F : ℝ) = -((quadraticChar F (-1) : ℤ) : ℝ) := by
    exact_mod_cast (by omega : ((sphere 2 a).card : ℤ) - (Fintype.card F : ℤ) =
      -quadraticChar F (-1))
  rw [hreal, abs_neg]
  rcases quadraticChar_dichotomy (F := F) (neg_ne_zero.mpr one_ne_zero) with hχ | hχ <;>
    simp [hχ]

end SphereEstimates

/-! ### Two-point distance incidence estimate (Theorem 3.1) -/

section TwoPointEstimate

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

private lemma abs_distCount_sub_le_dim_zero (hF : ringChar F ≠ 2) (E : Finset (Fin 0 → F))
    {t : F} (ht : t ≠ 0) :
    |((twoPointSet E t).card : ℝ) - (E.card : ℝ) ^ 2 / (Fintype.card F : ℝ)| ≤
      4 * (Fintype.card F : ℝ) ^ ((((0 : ℕ) : ℝ) - 1) / 2) * (E.card : ℝ) := by
  have hcnt : (twoPointSet E t).card = 0 := by
    rw [card_twoPointSet, distCount_def, Finset.card_eq_zero, distPairs_def,
      Finset.filter_eq_empty_iff]
    intro p _
    have h0 : p.1 - p.2 = 0 := Subsingleton.elim _ _
    rw [h0, quadNormSq_zero]
    exact ht.symm
  have hE1 : E.card ≤ 1 := by
    simpa [Fintype.card_fun, Fintype.card_fin] using E.card_le_univ
  have hE1R : (E.card : ℝ) ≤ 1 := by exact_mod_cast hE1
  have hodd : Fintype.card F % 2 = 1 := FiniteField.odd_card_of_char_ne_two hF
  have hq1 : 1 < Fintype.card F := Fintype.one_lt_card
  have hq3 : (3 : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast (by omega : 3 ≤ Fintype.card F)
  set q : ℝ := (Fintype.card F : ℝ)
  have hq_pos : 0 < q := by linarith
  have hsqrt_le : Real.sqrt q ≤ q := by
    conv_rhs => rw [← Real.sqrt_sq hq_pos.le]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hinv_le : q⁻¹ ≤ (Real.sqrt q)⁻¹ := inv_anti₀ (Real.sqrt_pos.mpr hq_pos) hsqrt_le
  have hrpow : q ^ (((0 : ℝ) - 1) / 2) = (Real.sqrt q)⁻¹ := by
    rw [zero_sub, neg_div, Real.rpow_neg hq_pos.le, ← Real.sqrt_eq_rpow]
  rw [hcnt, Nat.cast_zero, zero_sub, abs_neg,
    abs_of_nonneg (div_nonneg (sq_nonneg _) hq_pos.le), hrpow, sq, mul_div_assoc]
  calc (E.card : ℝ) * ((E.card : ℝ) / q)
      ≤ (E.card : ℝ) * (1 / q) := by gcongr
    _ = (E.card : ℝ) * q⁻¹ := by rw [one_div]
    _ ≤ (E.card : ℝ) * (Real.sqrt q)⁻¹ := by gcongr
    _ ≤ 4 * (Real.sqrt q)⁻¹ * (E.card : ℝ) := by
        nlinarith [show (0 : ℝ) ≤ (Real.sqrt q)⁻¹ * (E.card : ℝ) by positivity]

private lemma abs_distCount_sub_le_dim_one (E : Finset (Fin 1 → F)) (t : F) :
    |((twoPointSet E t).card : ℝ) - (E.card : ℝ) ^ 2 / (Fintype.card F : ℝ)| ≤
      4 * (Fintype.card F : ℝ) ^ ((((1 : ℕ) : ℝ) - 1) / 2) * (E.card : ℝ) := by
  rw [card_twoPointSet]
  have hfiber (x : Fin 1 → F) :
      (E.filter (fun y ↦ quadNormSq (x - y) = t)).card ≤ 2 := by
    set S := E.filter (fun y ↦ quadNormSq (x - y) = t)
    by_cases hne : S.Nonempty
    · obtain ⟨y₀, hy₀⟩ := hne
      have hy₀' : quadNormSq (x - y₀) = t := (Finset.mem_filter.mp hy₀).2
      have hsub : S ⊆ {y₀, fun _ ↦ 2 * x 0 - y₀ 0} := by
        intro y hy
        have hy' : quadNormSq (x - y) = t := (Finset.mem_filter.mp hy).2
        have hsq : (x 0 - y 0) ^ 2 = (x 0 - y₀ 0) ^ 2 := by
          simpa [quadNormSq_def, Fin.sum_univ_one] using hy'.trans hy₀'.symm
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
        · have hy0 : y = y₀ := by
            ext i
            fin_cases i
            change y 0 = y₀ 0
            linear_combination -h
          simp [hy0]
        · have hy1 : y = fun _ ↦ 2 * x 0 - y₀ 0 := by
            ext i
            fin_cases i
            change y 0 = 2 * x 0 - y₀ 0
            linear_combination -h
          simp [hy1]
      exact (Finset.card_le_card hsub).trans Finset.card_le_two
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
      exact Nat.zero_le 2
  have hcnt : distCount t E E ≤ 2 * E.card := by
    rw [distCount_eq_sum_card_filter]
    calc ∑ x ∈ E, (E.filter (fun y ↦ quadNormSq (x - y) = t)).card
        ≤ ∑ _x ∈ E, 2 := Finset.sum_le_sum fun x _ ↦ hfiber x
      _ = 2 * E.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hEU : E.card ≤ Fintype.card F := by
    simpa [Fintype.card_fun, Fintype.card_fin] using E.card_le_univ
  set q : ℝ := (Fintype.card F : ℝ)
  have hq_pos : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  have hcntR : (distCount t E E : ℝ) ≤ 2 * (E.card : ℝ) := by exact_mod_cast hcnt
  have hEUR : (E.card : ℝ) ≤ q := by
    dsimp only [q]
    exact_mod_cast hEU
  have hmain_le : (E.card : ℝ) ^ 2 / q ≤ (E.card : ℝ) := by
    rw [div_le_iff₀ hq_pos, sq]
    exact mul_le_mul_of_nonneg_left hEUR (Nat.cast_nonneg _)
  have hmain_nonneg : 0 ≤ (E.card : ℝ) ^ 2 / q := by positivity
  have hrpow : q ^ ((((1 : ℕ) : ℝ) - 1) / 2) = 1 := by
    simp
  rw [hrpow, mul_one, abs_le]
  constructor <;> linarith [show (0 : ℝ) ≤ (distCount t E E : ℝ) by positivity]

private lemma abs_distCount_sub_le_dim_ge_two (hF : ringChar F ≠ 2) {d : ℕ} (hd : 2 ≤ d)
    (E : Finset (Fin d → F)) {t : F} (ht : t ≠ 0) :
    |((twoPointSet E t).card : ℝ) - (E.card : ℝ) ^ 2 / (Fintype.card F : ℝ)| ≤
      4 * (Fintype.card F : ℝ) ^ (((d : ℝ) - 1) / 2) * (E.card : ℝ) := by
  rw [card_twoPointSet]
  let e : AddChar F ℂ := AddChar.FiniteField.stdAddChar F
  have he : e.IsPrimitive := AddChar.FiniteField.isPrimitive_stdAddChar F
  set q : ℝ := (Fintype.card F : ℝ)
  have hq_pos : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  have hqC : (Fintype.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hqd_pos : 0 < q ^ d := by positivity
  have hEU : (E.card : ℝ) ≤ q ^ d := by
    have hnat : E.card ≤ Fintype.card F ^ d := by
      simpa [Fintype.card_fun, Fintype.card_fin] using E.card_le_univ
    dsimp only [q]
    exact_mod_cast hnat
  have hfourier := distCount_eq_fourier_sum he d t E E
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin d → F)), mul_add] at hfourier
  have hzero :
      (Fintype.card F : ℂ) ^ (2 * d) *
          (vecFourier e (finsetIndicator E) (-0) * vecFourier e (finsetIndicator E) 0 *
            vecFourier e (sphereIndicator d t) 0) =
        (((E.card : ℝ) ^ 2 * ((sphere d t).card : ℝ) / q ^ d : ℝ) : ℂ) := by
    rw [neg_zero, vecFourier_finsetIndicator_zero, vecFourier_sphereIndicator_zero, two_mul,
      pow_add]
    push_cast [q]
    field_simp [pow_ne_zero d hqC]
  rw [hzero] at hfourier
  let M : ℝ := (E.card : ℝ) ^ 2 * ((sphere d t).card : ℝ) / q ^ d
  have hdiff_eq :
      (((distCount t E E : ℝ) - (E.card : ℝ) ^ 2 / q : ℝ) : ℂ) =
        ((M - (E.card : ℝ) ^ 2 / q : ℝ) : ℂ) +
          (Fintype.card F : ℂ) ^ (2 * d) *
            ∑ m ∈ Finset.univ.erase (0 : Fin d → F),
              vecFourier e (finsetIndicator E) (-m) * vecFourier e (finsetIndicator E) m *
                vecFourier e (sphereIndicator d t) m := by
    push_cast [M] at hfourier ⊢
    linear_combination hfourier
  have hM_bound :
      |M - (E.card : ℝ) ^ 2 / q| ≤ 2 * q ^ (((d : ℝ) - 1) / 2) * (E.card : ℝ) := by
    have hqd_split : q ^ d = q ^ (d - 1) * q := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ d)]
    have hM_diff :
        M - (E.card : ℝ) ^ 2 / q =
          ((E.card : ℝ) ^ 2 / q ^ d) * (((sphere d t).card : ℝ) - q ^ (d - 1)) := by
      dsimp only [M]
      rw [hqd_split]
      field_simp [hq_pos.ne']
    rw [hM_diff, abs_mul, abs_of_nonneg (by positivity)]
    have hS := FiniteFieldIncidence.abs_card_sphere_sub_pow_le hF hd ht
    calc (E.card : ℝ) ^ 2 / q ^ d * |((sphere d t).card : ℝ) - q ^ (d - 1)|
        ≤ (E.card : ℝ) ^ 2 / q ^ d * (2 * q ^ (((d : ℝ) - 1) / 2)) := by gcongr
      _ = ((E.card : ℝ) / q ^ d) * (2 * q ^ (((d : ℝ) - 1) / 2) * (E.card : ℝ)) := by ring
      _ ≤ 1 * (2 * q ^ (((d : ℝ) - 1) / 2) * (E.card : ℝ)) := by
          gcongr
          exact (div_le_one hqd_pos).mpr hEU
      _ = 2 * q ^ (((d : ℝ) - 1) / 2) * (E.card : ℝ) := by ring
  have hR_bound :
      ‖(Fintype.card F : ℂ) ^ (2 * d) *
          ∑ m ∈ Finset.univ.erase (0 : Fin d → F),
            vecFourier e (finsetIndicator E) (-m) * vecFourier e (finsetIndicator E) m *
              vecFourier e (sphereIndicator d t) m‖ ≤
        2 * q ^ (((d : ℝ) - 1) / 2) * (E.card : ℝ) := by
    have hparseval :
        ∑ m ∈ Finset.univ.erase (0 : Fin d → F),
            ‖vecFourier e (finsetIndicator E) (-m) * vecFourier e (finsetIndicator E) m‖ ≤
          (E.card : ℝ) / q ^ d := by
      have hterm (m : Fin d → F) :
          ‖vecFourier e (finsetIndicator E) (-m) * vecFourier e (finsetIndicator E) m‖ =
            ‖vecFourier e (finsetIndicator E) m‖ ^ 2 := by
        rw [norm_mul, ← star_vecFourier_finsetIndicator, norm_star, sq]
      simp_rw [hterm]
      exact (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _).trans_eq
        (sum_norm_vecFourier_finsetIndicator_sq he E)
    rw [norm_mul, norm_pow, Complex.norm_natCast]
    calc q ^ (2 * d) *
          ‖∑ m ∈ Finset.univ.erase (0 : Fin d → F),
              vecFourier e (finsetIndicator E) (-m) * vecFourier e (finsetIndicator E) m *
                vecFourier e (sphereIndicator d t) m‖
        ≤ q ^ (2 * d) *
            ∑ m ∈ Finset.univ.erase (0 : Fin d → F),
              ‖vecFourier e (finsetIndicator E) (-m) * vecFourier e (finsetIndicator E) m‖ *
                (2 * q ^ (((d : ℝ) - 1) / 2) / q ^ d) := by
          gcongr
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm ↦ ?_)
          have hm0 : m ≠ 0 := (Finset.mem_erase.mp hm).1
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left
            (FiniteFieldIncidence.norm_vecFourier_sphereIndicator_le hF hd he ht hm0)
            (norm_nonneg _)
      _ = q ^ (2 * d) * (2 * q ^ (((d : ℝ) - 1) / 2) / q ^ d) *
            ∑ m ∈ Finset.univ.erase (0 : Fin d → F),
              ‖vecFourier e (finsetIndicator E) (-m) * vecFourier e (finsetIndicator E) m‖ := by
          rw [← Finset.sum_mul]; ring
      _ ≤ q ^ (2 * d) * (2 * q ^ (((d : ℝ) - 1) / 2) / q ^ d) * ((E.card : ℝ) / q ^ d) := by
          gcongr
      _ = 2 * q ^ (((d : ℝ) - 1) / 2) * (E.card : ℝ) := by
          rw [two_mul d, pow_add]
          field_simp [hqd_pos.ne']
  calc |((distCount t E E : ℝ) - (E.card : ℝ) ^ 2 / q)|
      = ‖(((distCount t E E : ℝ) - (E.card : ℝ) ^ 2 / q : ℝ) : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_eq_abs]
    _ ≤ ‖((M - (E.card : ℝ) ^ 2 / q : ℝ) : ℂ)‖ +
          ‖(Fintype.card F : ℂ) ^ (2 * d) *
            ∑ m ∈ Finset.univ.erase (0 : Fin d → F),
              vecFourier e (finsetIndicator E) (-m) * vecFourier e (finsetIndicator E) m *
                vecFourier e (sphereIndicator d t) m‖ := by
        rw [hdiff_eq]
        exact norm_add_le _ _
    _ = |M - (E.card : ℝ) ^ 2 / q| +
          ‖(Fintype.card F : ℂ) ^ (2 * d) *
            ∑ m ∈ Finset.univ.erase (0 : Fin d → F),
              vecFourier e (finsetIndicator E) (-m) * vecFourier e (finsetIndicator E) m *
                vecFourier e (sphereIndicator d t) m‖ := by
        rw [Complex.norm_real, Real.norm_eq_abs]
    _ ≤ 2 * q ^ (((d : ℝ) - 1) / 2) * (E.card : ℝ) +
          2 * q ^ (((d : ℝ) - 1) / 2) * (E.card : ℝ) := add_le_add hM_bound hR_bound
    _ = 4 * q ^ (((d : ℝ) - 1) / 2) * (E.card : ℝ) := by ring

/-- **$d$-dimensional two-point distance estimate**: over a finite field `F` with `ringChar F ≠ 2`,
for any dimension `d : ℕ`, finite subset `E ⊆ F^d`, and nonzero radius `t ≠ 0`,
`|(twoPointSet E t).card - |E| ^ 2 / q| ≤ 4 * q ^ ((d - 1) / 2) * |E|`. -/
theorem abs_distCount_sub_le (hF : ringChar F ≠ 2) (d : ℕ) (E : Finset (Fin d → F))
    {t : F} (ht : t ≠ 0) :
    |((twoPointSet E t).card : ℝ) - (E.card : ℝ) ^ 2 / (Fintype.card F : ℝ)| ≤
      4 * (Fintype.card F : ℝ) ^ (((d : ℝ) - 1) / 2) * (E.card : ℝ) := by
  match d with
  | 0 => exact abs_distCount_sub_le_dim_zero hF E ht
  | 1 => exact abs_distCount_sub_le_dim_one E t
  | d + 2 => exact abs_distCount_sub_le_dim_ge_two hF (by omega) E ht

/-- Sharp planar (`d = 2`) two-point distance discrepancy bound from exact circle size:
`|(distCount t E E : ℝ) - |E| ^ 2 / q| ≤ 2 * √q * |E|`. -/
theorem abs_distCount_fin_two_sub_le (hF : ringChar F ≠ 2) (E : Finset (Fin 2 → F))
    {t : F} (ht : t ≠ 0) :
    |(distCount t E E : ℝ) - (E.card : ℝ) ^ 2 / (Fintype.card F : ℝ)| ≤
      2 * Real.sqrt (Fintype.card F : ℝ) * (E.card : ℝ) := by
  let E' := E.map (finTwoArrowEquiv F).toEmbedding
  have hE' : E'.card = E.card := Finset.card_map _
  have hcnt : distCount t E E = PlanarDistance.planarDistCount t E' E' :=
    distCount_eq_planarDistCount_fin_two t E E
  have hpl := PlanarDistance.abs_planarDistCount_sub_le hF ht E' E'
  rw [← hcnt, hE', ← sq] at hpl
  have hsqrt : Real.sqrt ((E.card : ℝ) ^ 2) = (E.card : ℝ) :=
    Real.sqrt_sq (Nat.cast_nonneg _)
  rwa [hsqrt] at hpl

end TwoPointEstimate

end Papers.arxiv_0804_4894
