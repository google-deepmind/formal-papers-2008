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
public import Mathlib.LinearAlgebra.UnitaryGroup

import PaperLib.Combinatorics.PlanarDistance.Orthogonal
import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.Basic

/-!
# Counterexamples for Special-Orthogonal Simplex Congruence

This module formalizes compiling counterexamples on canonical finite-field carriers under all
standing hypotheses of `arXiv:0804.4894v1` (`ringChar F ≠ 2`), showing why `O ∈ SO_d(F_q)` in
Lemma 2.1 fails even for non-degenerate triangles (`k = d = 2`) and isotropic
segments (`k = 1 < d = 2`), whereas `O ∈ O_d(F_q)` holds in `SimplexCongruence.lean`.

## Main declarations

- `Papers.«arxiv-0804.4894».erratum_lemma_uptocrap_ordered_zmod3`: counterexample over `ZMod 3`
  showing two non-degenerate ordered simplices with identical pairwise distances can fail to be
  `SO₂`-congruent.
- `Papers.«arxiv-0804.4894».erratum_lemma_uptocrap_unordered_zmod7`: counterexample over `ZMod 7`
  showing two non-degenerate unordered scalene triangles with identical pairwise distances can fail
  to be `SO₂`-congruent.
- `Papers.«arxiv-0804.4894».erratum_lemma_uptocrap_isotropic_zmod5`: counterexample over `ZMod 5`
  for `k = 1 < d = 2` with an isotropic edge, where even `k < d` fails `SO₂`-congruence.

## Source correspondence

`main.tex` (`arXiv:0804.4894v1`):
- Lemma 2.1 (lines 197–199): fails with `O ∈ SO_d(F_q)` (holds for `O_d(F_q)`).

## Formalization notes

See `Papers/arxiv-0804.4894/README.md` (`## Formalization Notes`) for detailed statements and
repairs.
-/

public section

namespace Papers.arxiv_0804_4894

open PaperLib.FiniteFieldDistance
open scoped Matrix

section SimplexCounterexamples

/-- Over `ZMod 3`, the non-degenerate ordered simplices `V = (![0, 0], ![1, 0], ![0, 1])` and
`V' = (![0, 0], ![1, 0], ![0, -1])` have identical pairwise quadratic distances and linearly
independent edge vectors, yet admit no `τ` and `O ∈ SO₂(ZMod 3)` with `O *ᵥ V i + τ = V' i`. -/
theorem erratum_lemma_uptocrap_ordered_zmod3 :
    let V : Fin 3 → Fin 2 → ZMod 3 := ![0, ![1, 0], ![0, 1]]
    let V' : Fin 3 → Fin 2 → ZMod 3 := ![0, ![1, 0], ![0, -1]]
    ringChar (ZMod 3) ≠ 2 ∧
      LinearIndependent (ZMod 3) (fun i : Fin 2 ↦ V i.succ - V 0) ∧
      LinearIndependent (ZMod 3) (fun i : Fin 2 ↦ V' i.succ - V' 0) ∧
      (∀ i j : Fin 3, quadNormSq (V i - V j) = quadNormSq (V' i - V' j)) ∧
      ¬ ∃ (τ : Fin 2 → ZMod 3) (O : Matrix.specialOrthogonalGroup (Fin 2) (ZMod 3)),
          ∀ i : Fin 3, (O : Matrix (Fin 2) (Fin 2) (ZMod 3)) *ᵥ V i + τ = V' i := by
  dsimp only
  have hchar : ringChar (ZMod 3) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    decide
  have hV_li : LinearIndependent (ZMod 3)
      (fun i : Fin 2 ↦ (![0, ![1, 0], ![0, 1]] : Fin 3 → Fin 2 → ZMod 3) i.succ - 0) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h0 := congrFun hg 0
    have h1 := congrFun hg 1
    simp only [Fin.sum_univ_two, Pi.smul_apply, Finset.sum_apply,
      smul_eq_mul, sub_zero, Pi.zero_apply] at h0 h1
    fin_cases i
    · simpa using h0
    · simpa using h1
  have hV'_li : LinearIndependent (ZMod 3)
      (fun i : Fin 2 ↦ (![0, ![1, 0], ![0, -1]] : Fin 3 → Fin 2 → ZMod 3) i.succ - 0) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h0 := congrFun hg 0
    have h1 := congrFun hg 1
    simp only [Fin.sum_univ_two, Pi.smul_apply, Finset.sum_apply,
      smul_eq_mul, sub_zero, Pi.zero_apply] at h0 h1
    fin_cases i
    · simpa using h0
    · have : -g 1 = 0 := by simpa using h1
      exact neg_eq_zero.mp this
  have hdist : ∀ i j : Fin 3,
      quadNormSq ((![0, ![1, 0], ![0, 1]] : Fin 3 → Fin 2 → ZMod 3) i -
        (![0, ![1, 0], ![0, 1]] : Fin 3 → Fin 2 → ZMod 3) j) =
      quadNormSq ((![0, ![1, 0], ![0, -1]] : Fin 3 → Fin 2 → ZMod 3) i -
        (![0, ![1, 0], ![0, -1]] : Fin 3 → Fin 2 → ZMod 3) j) := by
    decide
  have hno : ¬ ∃ (τ : Fin 2 → ZMod 3) (O : Matrix.specialOrthogonalGroup (Fin 2) (ZMod 3)),
      ∀ i : Fin 3, (O : Matrix (Fin 2) (Fin 2) (ZMod 3)) *ᵥ
        (![0, ![1, 0], ![0, 1]] : Fin 3 → Fin 2 → ZMod 3) i + τ =
        (![0, ![1, 0], ![0, -1]] : Fin 3 → Fin 2 → ZMod 3) i := by
    rintro ⟨τ, O, hO⟩
    have h0 := hO 0
    have h1 := hO 1
    have h2 := hO 2
    simp only [Matrix.cons_val_zero, Matrix.mulVec_zero, zero_add] at h0
    subst h0
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, add_zero] at h1
    simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, add_zero] at h2
    have h00 : (O : Matrix (Fin 2) (Fin 2) (ZMod 3)) 0 0 = 1 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun h1 0
    have h10 : (O : Matrix (Fin 2) (Fin 2) (ZMod 3)) 1 0 = 0 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun h1 1
    have h01 : (O : Matrix (Fin 2) (Fin 2) (ZMod 3)) 0 1 = 0 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun h2 0
    have h11 : (O : Matrix (Fin 2) (Fin 2) (ZMod 3)) 1 1 = -1 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun h2 1
    have hdet : (O : Matrix (Fin 2) (Fin 2) (ZMod 3)).det = 1 :=
      (Matrix.mem_specialOrthogonalGroup_iff.mp O.2).2
    rw [Matrix.det_fin_two, h00, h11, h01, h10] at hdet
    norm_num at hdet
    exact absurd hdet (by decide)
  exact ⟨hchar, hV_li, hV'_li, hdist, hno⟩

/-- Over `ZMod 7`, the non-degenerate scalene triangles `V = (![0, 0], ![1, 0], ![0, 2])` and
`V' = (![0, 0], ![1, 0], ![0, 5])` have pairwise quadratic distances `{1, 4, 5}`, yet admit no
`τ` and `O ∈ SO₂(ZMod 7)` mapping `{V 0, V 1, V 2}` onto `{V' 0, V' 1, V' 2}` even as an
unordered set. -/
theorem erratum_lemma_uptocrap_unordered_zmod7 :
    let V : Fin 3 → Fin 2 → ZMod 7 := ![0, ![1, 0], ![0, 2]]
    let V' : Fin 3 → Fin 2 → ZMod 7 := ![0, ![1, 0], ![0, 5]]
    ringChar (ZMod 7) ≠ 2 ∧
      LinearIndependent (ZMod 7) (fun i : Fin 2 ↦ V i.succ - V 0) ∧
      LinearIndependent (ZMod 7) (fun i : Fin 2 ↦ V' i.succ - V' 0) ∧
      (∀ i j : Fin 3, quadNormSq (V i - V j) = quadNormSq (V' i - V' j)) ∧
      ¬ ∃ (τ : Fin 2 → ZMod 7) (O : Matrix.specialOrthogonalGroup (Fin 2) (ZMod 7))
          (σ : Equiv.Perm (Fin 3)),
          ∀ i : Fin 3, (O : Matrix (Fin 2) (Fin 2) (ZMod 7)) *ᵥ V i + τ = V' (σ i) := by
  dsimp only
  have hchar : ringChar (ZMod 7) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    decide
  have hV_li : LinearIndependent (ZMod 7)
      (fun i : Fin 2 ↦ (![0, ![1, 0], ![0, 2]] : Fin 3 → Fin 2 → ZMod 7) i.succ - 0) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h0 := congrFun hg 0
    have h1 := congrFun hg 1
    simp only [Fin.sum_univ_two, Pi.smul_apply, Finset.sum_apply,
      smul_eq_mul, sub_zero, Pi.zero_apply] at h0 h1
    have hg0 : g 0 = 0 := by simpa using h0
    have h2g1 : 2 * g 1 = 0 := by simpa [mul_comm] using h1
    have hg1 : g 1 = 0 := by
      have h42 : (4 : ZMod 7) * 2 = 1 := by decide
      calc g 1 = (4 * 2) * g 1 := by rw [h42, one_mul]
        _ = 4 * (2 * g 1) := by ring
        _ = 0 := by rw [h2g1, mul_zero]
    fin_cases i <;> assumption
  have hV'_li : LinearIndependent (ZMod 7)
      (fun i : Fin 2 ↦ (![0, ![1, 0], ![0, 5]] : Fin 3 → Fin 2 → ZMod 7) i.succ - 0) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h0 := congrFun hg 0
    have h1 := congrFun hg 1
    simp only [Fin.sum_univ_two, Pi.smul_apply, Finset.sum_apply,
      smul_eq_mul, sub_zero, Pi.zero_apply] at h0 h1
    have hg0 : g 0 = 0 := by simpa using h0
    have h5g1 : 5 * g 1 = 0 := by simpa [mul_comm] using h1
    have hg1 : g 1 = 0 := by
      have h35 : (3 : ZMod 7) * 5 = 1 := by decide
      calc g 1 = (3 * 5) * g 1 := by rw [h35, one_mul]
        _ = 3 * (5 * g 1) := by ring
        _ = 0 := by rw [h5g1, mul_zero]
    fin_cases i <;> assumption
  have hdist : ∀ i j : Fin 3,
      quadNormSq ((![0, ![1, 0], ![0, 2]] : Fin 3 → Fin 2 → ZMod 7) i -
        (![0, ![1, 0], ![0, 2]] : Fin 3 → Fin 2 → ZMod 7) j) =
      quadNormSq ((![0, ![1, 0], ![0, 5]] : Fin 3 → Fin 2 → ZMod 7) i -
        (![0, ![1, 0], ![0, 5]] : Fin 3 → Fin 2 → ZMod 7) j) := by
    decide
  have hno : ¬ ∃ (τ : Fin 2 → ZMod 7) (O : Matrix.specialOrthogonalGroup (Fin 2) (ZMod 7))
      (σ : Equiv.Perm (Fin 3)),
      ∀ i : Fin 3, (O : Matrix (Fin 2) (Fin 2) (ZMod 7)) *ᵥ
        (![0, ![1, 0], ![0, 2]] : Fin 3 → Fin 2 → ZMod 7) i + τ =
        (![0, ![1, 0], ![0, 5]] : Fin 3 → Fin 2 → ZMod 7) (σ i) := by
    rintro ⟨τ, O, σ, hO⟩
    let V : Fin 3 → Fin 2 → ZMod 7 := ![0, ![1, 0], ![0, 2]]
    let V' : Fin 3 → Fin 2 → ZMod 7 := ![0, ![1, 0], ![0, 5]]
    have hO_orth :
        (O : Matrix (Fin 2) (Fin 2) (ZMod 7)) ∈ Matrix.orthogonalGroup (Fin 2) (ZMod 7) :=
      (Matrix.mem_specialOrthogonalGroup_iff.mp O.2).1
    have hpres (i j : Fin 3) : quadNormSq (V' (σ i) - V' (σ j)) = quadNormSq (V i - V j) := by
      have hdiff : V' (σ i) - V' (σ j) =
          (O : Matrix (Fin 2) (Fin 2) (ZMod 7)) *ᵥ (V i - V j) := by
        dsimp only [V, V']
        rw [Matrix.mulVec_sub, ← hO i, ← hO j]
        abel
      rw [hdiff, quadNormSq_mulVec_of_mem_orthogonalGroup hO_orth]
    have h01 : quadNormSq (V' (σ 0) - V' (σ 1)) = 1 := (hpres 0 1).trans (by decide)
    have h02 : quadNormSq (V' (σ 0) - V' (σ 2)) = 4 := (hpres 0 2).trans (by decide)
    have h12 : quadNormSq (V' (σ 1) - V' (σ 2)) = 5 := (hpres 1 2).trans (by decide)
    have hperm_id : ∀ a b c : Fin 3,
        quadNormSq (V' a - V' b) = 1 →
        quadNormSq (V' a - V' c) = 4 →
        quadNormSq (V' b - V' c) = 5 →
        a = 0 ∧ b = 1 ∧ c = 2 := by decide
    obtain ⟨hσ0, hσ1, hσ2⟩ := hperm_id (σ 0) (σ 1) (σ 2) h01 h02 h12
    have h0 := hO 0
    have h1 := hO 1
    have h2 := hO 2
    rw [hσ0] at h0
    rw [hσ1] at h1
    rw [hσ2] at h2
    simp only [Matrix.cons_val_zero, Matrix.mulVec_zero, zero_add] at h0
    subst h0
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, add_zero] at h1
    simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, add_zero] at h2
    have h00 : (O : Matrix (Fin 2) (Fin 2) (ZMod 7)) 0 0 = 1 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun h1 0
    have h10 : (O : Matrix (Fin 2) (Fin 2) (ZMod 7)) 1 0 = 0 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun h1 1
    have h01' : (O : Matrix (Fin 2) (Fin 2) (ZMod 7)) 0 1 = 0 := by
      have h : 2 * (O : Matrix (Fin 2) (Fin 2) (ZMod 7)) 0 1 = 0 := by
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm] using congrFun h2 0
      have h42 : (4 : ZMod 7) * 2 = 1 := by decide
      calc (O : Matrix (Fin 2) (Fin 2) (ZMod 7)) 0 1
          = (4 * 2) * (O : Matrix (Fin 2) (Fin 2) (ZMod 7)) 0 1 := by rw [h42, one_mul]
        _ = 4 * (2 * (O : Matrix (Fin 2) (Fin 2) (ZMod 7)) 0 1) := by ring
        _ = 0 := by rw [h, mul_zero]
    have h11 : (O : Matrix (Fin 2) (Fin 2) (ZMod 7)) 1 1 = 6 := by
      have h : 2 * (O : Matrix (Fin 2) (Fin 2) (ZMod 7)) 1 1 = 5 := by
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm] using congrFun h2 1
      have h42 : (4 : ZMod 7) * 2 = 1 := by decide
      have h45 : (4 : ZMod 7) * 5 = 6 := by decide
      calc (O : Matrix (Fin 2) (Fin 2) (ZMod 7)) 1 1
          = (4 * 2) * (O : Matrix (Fin 2) (Fin 2) (ZMod 7)) 1 1 := by rw [h42, one_mul]
        _ = 4 * (2 * (O : Matrix (Fin 2) (Fin 2) (ZMod 7)) 1 1) := by ring
        _ = 4 * 5 := by rw [h]
        _ = 6 := h45
    have hdet : (O : Matrix (Fin 2) (Fin 2) (ZMod 7)).det = 1 :=
      (Matrix.mem_specialOrthogonalGroup_iff.mp O.2).2
    rw [Matrix.det_fin_two, h00, h11, h01', h10] at hdet
    exact absurd hdet (by decide)
  exact ⟨hchar, hV_li, hV'_li, hdist, hno⟩

/-- Over `ZMod 5`, even for a `1`-simplex in `2`-space (`k = 1 < d = 2`), the non-degenerate
isotropic `1`-simplices `(![0, 0], ![1, 2])` and `(![0, 0], ![1, 3])` have identical pairwise
distances (`0`) yet admit no `τ` and `O ∈ SO₂(ZMod 5)` mapping one to the other. -/
theorem erratum_lemma_uptocrap_isotropic_zmod5 :
    let V : Fin 2 → Fin 2 → ZMod 5 := ![0, ![1, 2]]
    let V' : Fin 2 → Fin 2 → ZMod 5 := ![0, ![1, 3]]
    ringChar (ZMod 5) ≠ 2 ∧
      LinearIndependent (ZMod 5) (fun _ : Fin 1 ↦ V 1 - V 0) ∧
      LinearIndependent (ZMod 5) (fun _ : Fin 1 ↦ V' 1 - V' 0) ∧
      (∀ i j : Fin 2, quadNormSq (V i - V j) = quadNormSq (V' i - V' j)) ∧
      ¬ ∃ (τ : Fin 2 → ZMod 5) (O : Matrix.specialOrthogonalGroup (Fin 2) (ZMod 5))
          (σ : Equiv.Perm (Fin 2)),
          ∀ i : Fin 2, (O : Matrix (Fin 2) (Fin 2) (ZMod 5)) *ᵥ V i + τ = V' (σ i) := by
  dsimp only
  have hchar : ringChar (ZMod 5) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    decide
  have hV_li : LinearIndependent (ZMod 5)
      (fun _ : Fin 1 ↦ (![0, ![1, 2]] : Fin 2 → Fin 2 → ZMod 5) 1 - 0) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    fin_cases i
    have h0 := congrFun hg 0
    simpa using h0
  have hV'_li : LinearIndependent (ZMod 5)
      (fun _ : Fin 1 ↦ (![0, ![1, 3]] : Fin 2 → Fin 2 → ZMod 5) 1 - 0) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    fin_cases i
    have h0 := congrFun hg 0
    simpa using h0
  have hdist : ∀ i j : Fin 2,
      quadNormSq ((![0, ![1, 2]] : Fin 2 → Fin 2 → ZMod 5) i -
        (![0, ![1, 2]] : Fin 2 → Fin 2 → ZMod 5) j) =
      quadNormSq ((![0, ![1, 3]] : Fin 2 → Fin 2 → ZMod 5) i -
        (![0, ![1, 3]] : Fin 2 → Fin 2 → ZMod 5) j) := by
    decide
  have hno : ¬ ∃ (τ : Fin 2 → ZMod 5) (O : Matrix.specialOrthogonalGroup (Fin 2) (ZMod 5))
      (σ : Equiv.Perm (Fin 2)),
      ∀ i : Fin 2, (O : Matrix (Fin 2) (Fin 2) (ZMod 5)) *ᵥ
        (![0, ![1, 2]] : Fin 2 → Fin 2 → ZMod 5) i + τ =
        (![0, ![1, 3]] : Fin 2 → Fin 2 → ZMod 5) (σ i) := by
    rintro ⟨τ, O, σ, hO⟩
    have hO_orth :
        (O : Matrix (Fin 2) (Fin 2) (ZMod 5)) ∈ Matrix.orthogonalGroup (Fin 2) (ZMod 5) :=
      (Matrix.mem_specialOrthogonalGroup_iff.mp O.2).1
    have hdet : (O : Matrix (Fin 2) (Fin 2) (ZMod 5)).det = 1 :=
      (Matrix.mem_specialOrthogonalGroup_iff.mp O.2).2
    have h1m1 : (1 : ZMod 5) ≠ -1 := by decide
    have heq : (O : Matrix (Fin 2) (Fin 2) (ZMod 5)) =
        PlanarDistance.rotMatrix ((O : Matrix (Fin 2) (Fin 2) (ZMod 5)) 0 0)
          ((O : Matrix (Fin 2) (Fin 2) (ZMod 5)) 1 0) := by
      have : Fact (Nat.Prime 5) := ⟨by decide⟩
      rcases PlanarDistance.eq_rotMatrix_or_reflMatrix_of_mem_orthogonalGroup hO_orth with
        ⟨_, hrot⟩ | ⟨hdetm1, _⟩
      · exact hrot
      · exact absurd (hdet.symm.trans hdetm1) h1m1
    have hdiff : (O : Matrix (Fin 2) (Fin 2) (ZMod 5)) *ᵥ ![1, 2] =
        (![0, ![1, 3]] : Fin 2 → Fin 2 → ZMod 5) (σ 1) -
          (![0, ![1, 3]] : Fin 2 → Fin 2 → ZMod 5) (σ 0) := by
      have h0 := hO 0
      have h1 := hO 1
      simp only [Matrix.cons_val_zero] at h0
      simp only [Matrix.cons_val_one] at h1
      rw [Matrix.mulVec_zero, zero_add] at h0
      rw [← h0, ← h1]
      abel
    have hrel : 2 * ((O : Matrix (Fin 2) (Fin 2) (ZMod 5)) *ᵥ ![1, 2]) 0 -
        ((O : Matrix (Fin 2) (Fin 2) (ZMod 5)) *ᵥ ![1, 2]) 1 = 0 := by
      rw [heq]
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, PlanarDistance.rotMatrix_apply]
      have h5 : (5 : ZMod 5) = 0 := by decide
      linear_combination -((O : Matrix (Fin 2) (Fin 2) (ZMod 5)) 1 0) * h5
    rw [hdiff] at hrel
    generalize hσ0 : σ 0 = a
    generalize hσ1 : σ 1 = b
    have hne : a ≠ b := by
      rw [← hσ0, ← hσ1]
      exact σ.injective.ne (by decide)
    rw [hσ0, hσ1] at hrel
    fin_cases a <;> fin_cases b
    · exact hne rfl
    · exact absurd hrel (by decide)
    · exact absurd hrel (by decide)
    · exact hne rfl
  exact ⟨hchar, hV_li, hV'_li, hdist, hno⟩

end SimplexCounterexamples

end Papers.arxiv_0804_4894
