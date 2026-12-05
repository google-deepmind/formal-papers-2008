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
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Papers.arxiv_0804_4894.Defs

import PaperLib.LinearAlgebra.QuadraticForm.WittExtension
import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.Basic

/-!
# Simplex Congruence and Distance-Triple Reduction

This module formalizes the repaired version of Lemma 2.1 (Section 6) and the
distance-triple reduction Eq. (2.1) of Section 2 in `arXiv:0804.4894v1`.

Because `O_d(F)` congruence (via Witt extension) is required rather than `SO_d(F)` congruence (see
`Papers/arxiv-0804.4894/SimplexErrata.lean` and `README.md`),
`simplex_congruence_orthogonalGroup` produces `(τ, O)` with `O ∈ Matrix.orthogonalGroup (Fin d) F`
for every non-degenerate `k`-simplex in `Fin d → F`. For the lower bound on `triangleClasses F E`
(`T_3(E)` modulo `SO₂(F)`), invariance of ordered pairwise quadratic distances under
`triangleSetoid F` induces `triangleDistTriple : Quotient (triangleSetoid F) → F × F × F`, giving
`|{(a, b, c) ∈ F^3 : |T_{a,b,c}(E)| > 0}| ≤ |T_3(E)|` directly
(`card_distanceTriples_le_card_triangleClasses`).

## Main declarations

- `Papers.«arxiv-0804.4894».orthogonalGroup_mem_iff_forall_quadNormSq_mulVec`: Section 6
  characterization `O ∈ O_d(F) ↔ ∀ x, quadNormSq (O *ᵥ x) = quadNormSq x`.
- `Papers.«arxiv-0804.4894».simplex_congruence_orthogonalGroup`: repaired Lemma 2.1
  with `O ∈ Matrix.orthogonalGroup (Fin d) F` for arbitrary `k, d : ℕ`.
- `Papers.«arxiv-0804.4894».triangleDistTriple`: well-defined distance-triple map on
  `Quotient (triangleSetoid F)`.
- `Papers.«arxiv-0804.4894».card_distanceTriples_le_card_triangleClasses`: reduction
  `|{(a, b, c) : (triangleDistanceSet E a b c).Nonempty}| ≤ (triangleClasses F E).card`.

## Source correspondence

`main.tex` (`arXiv:0804.4894v1`):
- Eq. (2.1) (line 187): `card_distanceTriples_le_card_triangleClasses`.
- Lemma 2.1 (lines 197–199) and Section 6 (lines 411–442):
  `orthogonalGroup_mem_iff_forall_quadNormSq_mulVec`, `simplex_congruence_orthogonalGroup`.

## Formalization notes

See `Papers/arxiv-0804.4894/README.md` (`## Formalization Notes`): Lemma 2.1 holds with
`O ∈ O_d(F_q)` (not `SO_d(F_q)`), and the `T_3(E)` lower bound from Eq. (2.1) holds by
`SO₂`-invariance of pairwise distances.
-/

public section

namespace Papers.arxiv_0804_4894

open PaperLib.FiniteFieldDistance
open scoped Matrix

/-! ### Orthogonal-group characterization and repaired Lemma 2.1 -/

section OrthogonalSimplex

/-- Norm-preservation characterization of `Matrix.orthogonalGroup (Fin d) F`: when
`ringChar F ≠ 2`, `O ∈ O_d(F)` iff `quadNormSq (O *ᵥ x) = quadNormSq x` for all `x`. -/
theorem orthogonalGroup_mem_iff_forall_quadNormSq_mulVec {F : Type*} [Field F]
    (hF : ringChar F ≠ 2) {d : ℕ} (O : Matrix (Fin d) (Fin d) F) :
    O ∈ Matrix.orthogonalGroup (Fin d) F ↔
      ∀ x : Fin d → F, quadNormSq (O *ᵥ x) = quadNormSq x := by
  refine ⟨fun hO x ↦ quadNormSq_mulVec_of_mem_orthogonalGroup hO x, fun hnorm ↦ ?_⟩
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  rw [Matrix.mem_orthogonalGroup_iff_dotProduct_mulVec]
  intro x y
  have hxy := hnorm (x + y)
  rw [Matrix.mulVec_add, quadNormSq_add, quadNormSq_add, hnorm x, hnorm y] at hxy
  have hmul : 2 * ((O *ᵥ x) ⬝ᵥ (O *ᵥ y)) = 2 * (x ⬝ᵥ y) := by
    linear_combination hxy
  exact mul_left_cancel₀ h2 hmul

/-- **Orthogonal simplex congruence**: over a field `F` with `ringChar F ≠ 2`, any two
non-degenerate `k`-simplices `V, V' : Fin (k + 1) → Fin d → F` with identical pairwise quadratic
distances `quadNormSq (V i - V j) = quadNormSq (V' i - V' j)` are congruent via a translation `τ`
and an orthogonal matrix `O ∈ Matrix.orthogonalGroup (Fin d) F`. -/
theorem simplex_congruence_orthogonalGroup {F : Type*} [Field F] (hF : ringChar F ≠ 2)
    {k d : ℕ} {V V' : Fin (k + 1) → Fin d → F}
    (hV : LinearIndependent F (fun i : Fin k ↦ V i.succ - V 0))
    (hV' : LinearIndependent F (fun i : Fin k ↦ V' i.succ - V' 0))
    (hdist : ∀ i j : Fin (k + 1), quadNormSq (V i - V j) = quadNormSq (V' i - V' j)) :
    ∃ (τ : Fin d → F) (O : Matrix.orthogonalGroup (Fin d) F),
      ∀ i : Fin (k + 1), (O : Matrix (Fin d) (Fin d) F) *ᵥ V i + τ = V' i := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  let : Invertible (2 : F) := invertibleOfNonzero h2
  let u : Fin k → Fin d → F := fun i ↦ V i.succ - V 0
  let v : Fin k → Fin d → F := fun i ↦ V' i.succ - V' 0
  have hdot : ∀ i j : Fin k, u i ⬝ᵥ u j = v i ⬝ᵥ v j := by
    intro i j
    have hui : quadNormSq (u i) = quadNormSq (v i) := hdist i.succ 0
    have huj : quadNormSq (u j) = quadNormSq (v j) := hdist j.succ 0
    have huij : quadNormSq (u i - u j) = quadNormSq (v i - v j) := by
      simpa [u, v] using hdist i.succ j.succ
    rw [quadNormSq_sub (u i) (u j), quadNormSq_sub (v i) (v j), hui, huj] at huij
    have hmul : 2 * (u i ⬝ᵥ u j) = 2 * (v i ⬝ᵥ v j) := by
      linear_combination -huij
    exact mul_left_cancel₀ h2 hmul
  obtain ⟨O, hO⟩ := Matrix.exists_orthogonalGroup_mulVec_eq_of_dotProduct_eq hV hV' hdot
  refine ⟨V' 0 - (O : Matrix (Fin d) (Fin d) F) *ᵥ V 0, O, fun i ↦ ?_⟩
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · abel
  · have hj := hO j
    rw [Matrix.mulVec_sub] at hj
    linear_combination hj

end OrthogonalSimplex

/-! ### Invariance of pairwise distances and Eq. (2.1) reduction -/

section DistanceTripleReduction

/-- Ordered pairwise quadratic distances are preserved by `triangleRel F`. -/
theorem quadNormSq_sub_eq_of_triangleRel {F : Type*} [CommRing F]
    {p q : (Fin 2 → F) × (Fin 2 → F) × (Fin 2 → F)} (h : triangleRel F p q) :
    quadNormSq (q.1 - q.2.1) = quadNormSq (p.1 - p.2.1) ∧
      quadNormSq (q.1 - q.2.2) = quadNormSq (p.1 - p.2.2) ∧
      quadNormSq (q.2.1 - q.2.2) = quadNormSq (p.2.1 - p.2.2) := by
  obtain ⟨τ, O, h1, h2, h3⟩ := (triangleRel_def F p q).mp h
  have hO : (O : Matrix (Fin 2) (Fin 2) F) ∈ Matrix.orthogonalGroup (Fin 2) F :=
    (Matrix.mem_specialOrthogonalGroup_iff.mp O.2).1
  refine ⟨?_, ?_, ?_⟩
  · have hdiff : q.1 - q.2.1 = (O : Matrix (Fin 2) (Fin 2) F) *ᵥ (p.1 - p.2.1) := by
      rw [h1, h2, Matrix.mulVec_sub]
      abel
    rw [hdiff, quadNormSq_mulVec_of_mem_orthogonalGroup hO]
  · have hdiff : q.1 - q.2.2 = (O : Matrix (Fin 2) (Fin 2) F) *ᵥ (p.1 - p.2.2) := by
      rw [h1, h3, Matrix.mulVec_sub]
      abel
    rw [hdiff, quadNormSq_mulVec_of_mem_orthogonalGroup hO]
  · have hdiff : q.2.1 - q.2.2 = (O : Matrix (Fin 2) (Fin 2) F) *ᵥ (p.2.1 - p.2.2) := by
      rw [h2, h3, Matrix.mulVec_sub]
      abel
    rw [hdiff, quadNormSq_mulVec_of_mem_orthogonalGroup hO]

/-- Well-defined map sending each `SO₂(F)`-congruence class `[x, y, z]` in
`Quotient (triangleSetoid F)` to its ordered pairwise distance triple
`(‖x - y‖, ‖x - z‖, ‖y - z‖)`. -/
def triangleDistTriple (F : Type*) [CommRing F] :
    Quotient (triangleSetoid F) → F × F × F :=
  Quotient.lift
    (fun p ↦ (quadNormSq (p.1 - p.2.1), quadNormSq (p.1 - p.2.2), quadNormSq (p.2.1 - p.2.2)))
    fun _ _ h ↦ by
      have h' := quadNormSq_sub_eq_of_triangleRel ((triangleSetoid_iff F).mp h)
      exact Prod.ext h'.1.symm (Prod.ext h'.2.1.symm h'.2.2.symm)

@[simp, grind =]
theorem triangleDistTriple_mk {F : Type*} [CommRing F]
    (p : (Fin 2 → F) × (Fin 2 → F) × (Fin 2 → F)) :
    triangleDistTriple F (Quotient.mk (triangleSetoid F) p) =
      (quadNormSq (p.1 - p.2.1), quadNormSq (p.1 - p.2.2), quadNormSq (p.2.1 - p.2.2)) := by
  rw [triangleDistTriple]
  rfl

/-- **Distance-triple injection**: the number of distance triples `(a, b, c) ∈ F^3` realized
in `E` (`(triangleDistanceSet E a b c).Nonempty`) is at most `(triangleClasses F E).card`. -/
theorem card_distanceTriples_le_card_triangleClasses {F : Type*} [CommRing F] [Fintype F]
    [DecidableEq F] (E : Finset (Fin 2 → F)) :
    ((Finset.univ : Finset (F × F × F)).filter fun t ↦
        (triangleDistanceSet E t.1 t.2.1 t.2.2).Nonempty).card ≤
      (triangleClasses F E).card := by
  classical
  have himg :
      (Finset.univ.filter fun t : F × F × F ↦
          (triangleDistanceSet E t.1 t.2.1 t.2.2).Nonempty) =
        (triangleClasses F E).image (triangleDistTriple F) := by
    ext ⟨a, b, c⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      mem_triangleClasses_iff]
    constructor
    · rintro ⟨⟨x, y, z⟩, hp⟩
      rw [mem_triangleDistanceSet_iff] at hp
      refine ⟨Quotient.mk (triangleSetoid F) (x, y, z),
        ⟨x, hp.1, y, hp.2.1, z, hp.2.2.1, rfl⟩, ?_⟩
      rw [triangleDistTriple_mk]
      exact Prod.ext hp.2.2.2.1 (Prod.ext hp.2.2.2.2.1 hp.2.2.2.2.2)
    · rintro ⟨q, ⟨x, hx, y, hy, z, hz, rfl⟩, hq⟩
      rw [triangleDistTriple_mk] at hq
      have ha : quadNormSq (x - y) = a := congrArg Prod.fst hq
      have hb : quadNormSq (x - z) = b := congrArg (fun u : F × F × F ↦ u.2.1) hq
      have hc : quadNormSq (y - z) = c := congrArg (fun u : F × F × F ↦ u.2.2) hq
      exact ⟨(x, y, z), mem_triangleDistanceSet_iff.mpr ⟨hx, hy, hz, ha, hb, hc⟩⟩
  rw [himg]
  exact Finset.card_image_le

end DistanceTripleReduction

end Papers.arxiv_0804_4894
