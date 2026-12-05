module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. E. Mironov, "On a Commutative Ring of
   Two Variable Differential Operators with Matrix Coefficients", arXiv:0804.0117 (v1),
   https://arxiv.org/abs/0804.0117. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_0804_0117.BakerAkhiezerModule

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Explicit Example Setup: Spectral Curve, Intersections, Basis, and Generators $A_f$

This module formalizes the concrete example setup from Section 3.2 (`main.tex:716–775`) of
A. E. Mironov, *On a Commutative Ring of Two Variable Differential Operators with Matrix
Coefficients* (`arXiv:0804.0117v1`):

* concrete bidegree-`(1, 1)` forms `exF`, `exF₁`, `exF₂` in standard glued coordinates
  `stdVec1 = (1 : 0)` and `stdVec2 = (0 : 1)` (`main.tex:722–740`), verifying `(1)` with `A = 1`,
  `(4)` with `c₁ = 1` and `c₂ = -1`, and `ℂ`-linear independence;
* explicit intersection points `exP₁, exP₂` of `{exF = 0} ∩ {exF₁ = 0}` and `exQ₁, exQ₂` of
  `{exF = 0} ∩ {exF₂ = 0}` (`main.tex:742–750`), with full intersection characterizations and
  non-vanishing of `exF₂` at `exP₁, exP₂`;
* concrete basis numerators `exH₁, exH₂` and Baker–Akhiezer functions `exPsi₁, exPsi₂`
  (`main.tex:752–766`), explicit evaluations matching `(10)`, the determinant `exDet p₀` and its
  non-vanishing as a germ at every `p₀ : ℂ × ℂ` alongside degeneration at `(0, 0)`;
* explicit meromorphic generators `exLam₁, exLam₂, exLam₃, exLam₄ ∈ A_f` (`main.tex:771–774`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_0804_0117

noncomputable section

private lemma sqrt2_complex_sq : ((Real.sqrt 2 : ℂ) ^ 2) = 2 := by
  exact_mod_cast Real.sq_sqrt (by norm_num)

private lemma sqrt2_complex_ne_zero : (Real.sqrt 2 : ℂ) ≠ 0 := by
  exact_mod_cast (Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2))

private lemma fun_algebraMap_fin4 (p₀ : ℂ × ℂ) (a b c d : ℂ) :
    (fun i ↦ algebraMap ℂ (AnalyticGerm2 p₀) (![a, b, c, d] i)) =
      ![algebraMap ℂ (AnalyticGerm2 p₀) a, algebraMap ℂ (AnalyticGerm2 p₀) b,
        algebraMap ℂ (AnalyticGerm2 p₀) c, algebraMap ℂ (AnalyticGerm2 p₀) d] := by
  ext i; fin_cases i <;> rfl

private lemma expGerm_11_mul_neg1_1 (p₀ : ℂ × ℂ) :
    expGerm p₀ 1 1 * expGerm p₀ (-1) 1 = expGerm p₀ 0 1 * expGerm p₀ 0 1 := by
  rw [← expGerm_add, ← expGerm_add]; ring_nf

private lemma expGerm_11_mul_1_neg1 (p₀ : ℂ × ℂ) :
    expGerm p₀ 1 1 * expGerm p₀ 1 (-1) = expGerm p₀ 1 0 * expGerm p₀ 1 0 := by
  rw [← expGerm_add, ← expGerm_add]; ring_nf

private lemma expGerm_11_eq (p₀ : ℂ × ℂ) :
    expGerm p₀ 1 1 = expGerm p₀ 1 0 * expGerm p₀ 0 1 := by
  rw [← expGerm_add]; ring_nf

private lemma algMap_sqrt2_inv (p₀ : ℂ × ℂ) (s : ℂ) :
    algebraMap ℂ (AnalyticGerm2 p₀) (Real.sqrt 2 : ℂ) *
      algebraMap ℂ (AnalyticGerm2 p₀) (s / (Real.sqrt 2 : ℂ)) =
      algebraMap ℂ (AnalyticGerm2 p₀) s := by
  rw [← map_mul, mul_div_cancel₀ _ sqrt2_complex_ne_zero]

private lemma inter_w_ne_zero {z₁ w₁ z₂ w₂ s : ℂ} (h01 : z₁ ≠ 0 ∨ w₁ ≠ 0) (h23 : z₂ ≠ 0 ∨ w₂ ≠ 0)
    (hf : z₁ * z₂ + z₁ * w₂ + w₁ * w₂ = 0) (hs : s ≠ 0)
    (hg : s * z₁ * z₂ + 2 * w₁ * z₂ - s * w₁ * w₂ = 0) : w₁ ≠ 0 ∧ w₂ ≠ 0 := by
  have hw₁ : w₁ ≠ 0 := fun hw ↦ by
    have hz₁ := h01.resolve_right (not_not.mpr hw)
    rw [hw] at hf hg
    have hsz : s * (z₁ * z₂) = 0 := by linear_combination hg
    have hz₂ : z₂ = 0 := (mul_eq_zero.mp ((mul_eq_zero.mp hsz).resolve_left hs)).resolve_left hz₁
    rw [hz₂] at hf
    exact h23.elim (· hz₂) (· ((mul_eq_zero.mp (by linear_combination hf)).resolve_left hz₁))
  have hw₂ : w₂ ≠ 0 := fun hw ↦ by
    have hz₂ := h23.resolve_right (not_not.mpr hw)
    rw [hw] at hf hg
    have hz₁ : z₁ = 0 := (mul_eq_zero.mp (by linear_combination hf)).resolve_right hz₂
    rw [hz₁] at hg
    have h2w : 2 * w₁ = 0 := (mul_eq_zero.mp (by linear_combination hg)).resolve_right hz₂
    exact hw₁ ((mul_eq_zero.mp h2w).resolve_left (by norm_num))
  exact ⟨hw₁, hw₂⟩

private lemma ratio_of_eq10 {h₁ h₂ D E s : ℂ} (h10 : (Real.sqrt 2 : ℂ) * D * h₁ = -E * h₂)
    (hh₁ : h₁ = s / (Real.sqrt 2 : ℂ)) (hs : s ≠ 0) (hD : D ≠ 0) :
    h₁ / h₂ = -E / ((Real.sqrt 2 : ℂ) * D) := by
  have hmul : (Real.sqrt 2 : ℂ) * (s / (Real.sqrt 2 : ℂ)) = s := by
    field_simp [sqrt2_complex_ne_zero]
  have hh₂ : h₂ ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero, hh₁] at h10
    exact mul_ne_zero hs hD (by linear_combination h10 - D * hmul)
  rw [div_eq_div_iff hh₂ (mul_ne_zero sqrt2_complex_ne_zero hD)]; linear_combination h10

/-! ### Concrete Bidegree-`(1, 1)` Forms `exF`, `exF₁`, `exF₂` (`main.tex:722–740`) -/

/-- Concrete normalized bidegree-`(1, 1)` curve form `f(P) = z₁ z₂ + z₁ w₂ + w₁ w₂`
(`main.tex:730`). -/
def exF : Bihomogeneous ℂ 1 1 := fStd 0
theorem exF_def : exF = fStd 0 := (rfl)

@[simp] theorem eval_exF (z₁ w₁ z₂ w₂ : ℂ) :
    MvPolynomial.eval ![z₁, w₁, z₂, w₂] exF.1 = z₁ * z₂ + z₁ * w₂ + w₁ * w₂ := by
  rw [exF_def, eval_fStd]; ring

/-- Non-vanishing of the concrete curve form `exF`. -/
theorem exF_ne_zero : exF.1 ≠ 0 := fStd_ne_zero 0

/-- Verification that `exF` satisfies gluing identity `(1)` for `stdVec1`, `stdVec2`, `A = 1`. -/
theorem satisfiesGluingId1_exF : SatisfiesGluingId1 stdVec1 stdVec2 exF 1 :=
  satisfiesGluingId1_fStd 0

/-- Generic non-vanishing of `exF` along the glued coordinate line `(t, stdVec2)`. -/
theorem hf_nz_exF :
    ∃ t₁ t₂ : ℂ, MvPolynomial.eval ![t₁, t₂, stdVec2 0, stdVec2 1] exF.1 ≠ 0 :=
  hf_nz_fStd 0

/-- Concrete twisted section form `f₁(P) = z₁ z₂ + 2 w₁ z₂ - w₁ w₂` (`main.tex:733`). -/
def exF₁ : Bihomogeneous ℂ 1 1 := mkBihomogeneous11 1 0 2 (-1)
theorem exF₁_def : exF₁ = mkBihomogeneous11 1 0 2 (-1) := (rfl)

@[simp] theorem eval_exF₁ (z₁ w₁ z₂ w₂ : ℂ) :
    MvPolynomial.eval ![z₁, w₁, z₂, w₂] exF₁.1 = z₁ * z₂ + 2 * w₁ * z₂ - w₁ * w₂ := by
  rw [exF₁_def, eval_mkBihomogeneous11]; ring

/-- Concrete twisted section form `f₂(P) = -z₁ z₂ + 2 w₁ z₂ + w₁ w₂` (`main.tex:736`). -/
def exF₂ : Bihomogeneous ℂ 1 1 := mkBihomogeneous11 (-1) 0 2 1
theorem exF₂_def : exF₂ = mkBihomogeneous11 (-1) 0 2 1 := (rfl)

@[simp] theorem eval_exF₂ (z₁ w₁ z₂ w₂ : ℂ) :
    MvPolynomial.eval ![z₁, w₁, z₂, w₂] exF₂.1 = -z₁ * z₂ + 2 * w₁ * z₂ + w₁ * w₂ := by
  rw [exF₂_def, eval_mkBihomogeneous11]; ring

/-- Verification that `exF₁` satisfies `(4)` with period `c₁ = 1`. -/
theorem satisfiesSectionEq4_exF₁ : SatisfiesSectionEq4 stdVec1 stdVec2 exF 1 exF₁ 1 := by
  rw [satisfiesSectionEq4_def]; intro t₁ t₂
  simp only [stdVec1_apply_zero, stdVec1_apply_one, stdVec2_apply_zero, stdVec2_apply_one,
    eval_exF₁, eval_exF]; ring

/-- Verification that `exF₂` satisfies `(4)` with period `c₂ = -1`. -/
theorem satisfiesSectionEq4_exF₂ : SatisfiesSectionEq4 stdVec1 stdVec2 exF 1 exF₂ (-1) := by
  rw [satisfiesSectionEq4_def]; intro t₁ t₂
  simp only [stdVec1_apply_zero, stdVec1_apply_one, stdVec2_apply_zero, stdVec2_apply_one,
    eval_exF₂, eval_exF]; ring

/-- Linear independence of the three concrete bidegree-`(1, 1)` forms `exF`, `exF₁`, `exF₂`. -/
theorem linearIndependent_exF_exF₁_exF₂ : LinearIndependent ℂ ![exF, exF₁, exF₂] := by
  rw [Fintype.linearIndependent_iff]; intro c hc
  have hpoly : c 0 • exF.1 + c 1 • exF₁.1 + c 2 • exF₂.1 = 0 := by
    simpa [Fin.sum_univ_three, add_assoc] using congrArg Subtype.val hc
  have hev : ∀ z₁ w₁ z₂ w₂ : ℂ,
      c 0 * MvPolynomial.eval ![z₁, w₁, z₂, w₂] exF.1 +
        c 1 * MvPolynomial.eval ![z₁, w₁, z₂, w₂] exF₁.1 +
        c 2 * MvPolynomial.eval ![z₁, w₁, z₂, w₂] exF₂.1 = 0 := fun z₁ w₁ z₂ w₂ ↦ by
    simpa [MvPolynomial.smul_eq_C_mul] using congrArg (MvPolynomial.eval ![z₁, w₁, z₂, w₂]) hpoly
  have h00 : c 0 = 0 := by
    have h := hev 1 0 0 1; simp only [eval_exF, eval_exF₁, eval_exF₂] at h; linear_combination h
  have h12 : c 1 - c 2 = 0 := by
    have h := hev 1 0 1 0; simp only [eval_exF, eval_exF₁, eval_exF₂, h00] at h
    linear_combination h
  have h12' : 2 * c 1 + 2 * c 2 = 0 := by
    have h := hev 0 1 1 0; simp only [eval_exF, eval_exF₁, eval_exF₂, h00] at h
    linear_combination h
  have hc1 : c 1 = 0 := (mul_eq_zero.mp
    (by linear_combination 2 * h12 + h12' : 4 * c 1 = 0)).resolve_left (by norm_num)
  have hc2 : c 2 = 0 := by linear_combination hc1 - h12
  intro i; fin_cases i <;> simp [h00, hc1, hc2]

/-! ### Intersection Points `exP₁, exP₂, exQ₁, exQ₂` (`main.tex:742–750`) -/

/-- First intersection point `P₁ = (-2 - √2 : 1, -1 / √2 : 1)` of `{exF = 0} ∩ {exF₁ = 0}`. -/
def exP₁ : Fin 4 → ℂ := ![-2 - (Real.sqrt 2 : ℂ), 1, -1 / (Real.sqrt 2 : ℂ), 1]
theorem exP₁_def : exP₁ = ![-2 - (Real.sqrt 2 : ℂ), 1, -1 / (Real.sqrt 2 : ℂ), 1] := (rfl)
@[simp] theorem exP₁_apply_zero : exP₁ 0 = -2 - (Real.sqrt 2 : ℂ) := (rfl)
@[simp] theorem exP₁_apply_one : exP₁ 1 = 1 := (rfl)
@[simp] theorem exP₁_apply_two : exP₁ 2 = -1 / (Real.sqrt 2 : ℂ) := (rfl)
@[simp] theorem exP₁_apply_three : exP₁ 3 = 1 := (rfl)
theorem exP₁_valid : (exP₁ 0 ≠ 0 ∨ exP₁ 1 ≠ 0) ∧ (exP₁ 2 ≠ 0 ∨ exP₁ 3 ≠ 0) :=
  ⟨Or.inr one_ne_zero, Or.inr one_ne_zero⟩

/-- Second intersection point `P₂ = (-2 + √2 : 1, 1 / √2 : 1)` of `{exF = 0} ∩ {exF₁ = 0}`. -/
def exP₂ : Fin 4 → ℂ := ![-2 + (Real.sqrt 2 : ℂ), 1, 1 / (Real.sqrt 2 : ℂ), 1]
theorem exP₂_def : exP₂ = ![-2 + (Real.sqrt 2 : ℂ), 1, 1 / (Real.sqrt 2 : ℂ), 1] := (rfl)
@[simp] theorem exP₂_apply_zero : exP₂ 0 = -2 + (Real.sqrt 2 : ℂ) := (rfl)
@[simp] theorem exP₂_apply_one : exP₂ 1 = 1 := (rfl)
@[simp] theorem exP₂_apply_two : exP₂ 2 = 1 / (Real.sqrt 2 : ℂ) := (rfl)
@[simp] theorem exP₂_apply_three : exP₂ 3 = 1 := (rfl)
theorem exP₂_valid : (exP₂ 0 ≠ 0 ∨ exP₂ 1 ≠ 0) ∧ (exP₂ 2 ≠ 0 ∨ exP₂ 3 ≠ 0) :=
  ⟨Or.inr one_ne_zero, Or.inr one_ne_zero⟩

/-- First intersection point `Q₁ = (-√2 : 1, -1 + 1 / √2 : 1)` of `{exF = 0} ∩ {exF₂ = 0}`. -/
def exQ₁ : Fin 4 → ℂ := ![-(Real.sqrt 2 : ℂ), 1, -1 + 1 / (Real.sqrt 2 : ℂ), 1]
theorem exQ₁_def : exQ₁ = ![-(Real.sqrt 2 : ℂ), 1, -1 + 1 / (Real.sqrt 2 : ℂ), 1] := (rfl)
@[simp] theorem exQ₁_apply_zero : exQ₁ 0 = -(Real.sqrt 2 : ℂ) := (rfl)
@[simp] theorem exQ₁_apply_one : exQ₁ 1 = 1 := (rfl)
@[simp] theorem exQ₁_apply_two : exQ₁ 2 = -1 + 1 / (Real.sqrt 2 : ℂ) := (rfl)
@[simp] theorem exQ₁_apply_three : exQ₁ 3 = 1 := (rfl)
theorem exQ₁_valid : (exQ₁ 0 ≠ 0 ∨ exQ₁ 1 ≠ 0) ∧ (exQ₁ 2 ≠ 0 ∨ exQ₁ 3 ≠ 0) :=
  ⟨Or.inr one_ne_zero, Or.inr one_ne_zero⟩

/-- Second intersection point `Q₂ = (√2 : 1, -1 - 1 / √2 : 1)` of `{exF = 0} ∩ {exF₂ = 0}`. -/
def exQ₂ : Fin 4 → ℂ := ![(Real.sqrt 2 : ℂ), 1, -1 - 1 / (Real.sqrt 2 : ℂ), 1]
theorem exQ₂_def : exQ₂ = ![(Real.sqrt 2 : ℂ), 1, -1 - 1 / (Real.sqrt 2 : ℂ), 1] := (rfl)
@[simp] theorem exQ₂_apply_zero : exQ₂ 0 = (Real.sqrt 2 : ℂ) := (rfl)
@[simp] theorem exQ₂_apply_one : exQ₂ 1 = 1 := (rfl)
@[simp] theorem exQ₂_apply_two : exQ₂ 2 = -1 - 1 / (Real.sqrt 2 : ℂ) := (rfl)
@[simp] theorem exQ₂_apply_three : exQ₂ 3 = 1 := (rfl)
theorem exQ₂_valid : (exQ₂ 0 ≠ 0 ∨ exQ₂ 1 ≠ 0) ∧ (exQ₂ 2 ≠ 0 ∨ exQ₂ 3 ≠ 0) :=
  ⟨Or.inr one_ne_zero, Or.inr one_ne_zero⟩

/-- Vanishing of `exF` at `exP₁` and `exP₂`. -/
theorem eval_exF_exP₁ : MvPolynomial.eval exP₁ exF.1 = 0 := by
  rw [exP₁_def, eval_exF]; field_simp [sqrt2_complex_ne_zero]
  linear_combination -sqrt2_complex_sq
theorem eval_exF_exP₂ : MvPolynomial.eval exP₂ exF.1 = 0 := by
  rw [exP₂_def, eval_exF]; field_simp [sqrt2_complex_ne_zero]; linear_combination sqrt2_complex_sq

/-- Vanishing of `exF` at `exQ₁` and `exQ₂`. -/
theorem eval_exF_exQ₁ : MvPolynomial.eval exQ₁ exF.1 = 0 := by
  rw [exQ₁_def, eval_exF]; field_simp [sqrt2_complex_ne_zero]; ring
theorem eval_exF_exQ₂ : MvPolynomial.eval exQ₂ exF.1 = 0 := by
  rw [exQ₂_def, eval_exF]; field_simp [sqrt2_complex_ne_zero]; ring

/-- Vanishing of `exF₁` at `exP₁` and `exP₂`. -/
theorem eval_exF₁_exP₁ : MvPolynomial.eval exP₁ exF₁.1 = 0 := by
  rw [exP₁_def, eval_exF₁]; field_simp [sqrt2_complex_ne_zero]; ring
theorem eval_exF₁_exP₂ : MvPolynomial.eval exP₂ exF₁.1 = 0 := by
  rw [exP₂_def, eval_exF₁]; field_simp [sqrt2_complex_ne_zero]; ring

/-- Vanishing of `exF₂` at `exQ₁` and `exQ₂`. -/
theorem eval_exF₂_exQ₁ : MvPolynomial.eval exQ₁ exF₂.1 = 0 := by
  rw [exQ₁_def, eval_exF₂]; field_simp [sqrt2_complex_ne_zero]
  linear_combination -sqrt2_complex_sq
theorem eval_exF₂_exQ₂ : MvPolynomial.eval exQ₂ exF₂.1 = 0 := by
  rw [exQ₂_def, eval_exF₂]; field_simp [sqrt2_complex_ne_zero]
  linear_combination sqrt2_complex_sq

/-- Explicit evaluation and non-vanishing of `exF₂` at `exP₁` and `exP₂`. -/
theorem eval_exF₂_exP₁ : MvPolynomial.eval exP₁ exF₂.1 = -4 / (Real.sqrt 2 : ℂ) := by
  rw [exP₁_def, eval_exF₂]; field_simp [sqrt2_complex_ne_zero]; ring
theorem eval_exF₂_exP₁_ne_zero : MvPolynomial.eval exP₁ exF₂.1 ≠ 0 := by
  rw [eval_exF₂_exP₁]; exact div_ne_zero (by norm_num) sqrt2_complex_ne_zero
theorem eval_exF₂_exP₂ : MvPolynomial.eval exP₂ exF₂.1 = 4 / (Real.sqrt 2 : ℂ) := by
  rw [exP₂_def, eval_exF₂]; field_simp [sqrt2_complex_ne_zero]; ring
theorem eval_exF₂_exP₂_ne_zero : MvPolynomial.eval exP₂ exF₂.1 ≠ 0 := by
  rw [eval_exF₂_exP₂]; exact div_ne_zero (by norm_num) sqrt2_complex_ne_zero

/-- Complete intersection characterization `{exF = 0} ∩ {exF₁ = 0} = {[exP₁], [exP₂]}` in
`ℂP¹ × ℂP¹` (`main.tex:742–745`). -/
theorem inter_exF_exF₁ (t : Fin 4 → ℂ) (ht01 : t 0 ≠ 0 ∨ t 1 ≠ 0) (ht23 : t 2 ≠ 0 ∨ t 3 ≠ 0)
    (hf : MvPolynomial.eval t exF.1 = 0) (hf₁ : MvPolynomial.eval t exF₁.1 = 0) :
    (t 0 * exP₁ 1 = t 1 * exP₁ 0 ∧ t 2 * exP₁ 3 = t 3 * exP₁ 2) ∨
      (t 0 * exP₂ 1 = t 1 * exP₂ 0 ∧ t 2 * exP₂ 3 = t 3 * exP₂ 2) := by
  set z₁ := t 0; set w₁ := t 1; set z₂ := t 2; set w₂ := t 3
  have ht : t = ![z₁, w₁, z₂, w₂] := by ext i; fin_cases i <;> rfl
  rw [ht, eval_exF] at hf; rw [ht, eval_exF₁] at hf₁
  obtain ⟨hw₁, hw₂⟩ := inter_w_ne_zero ht01 ht23 hf one_ne_zero (by linear_combination hf₁)
  have hquad : w₁ * (2 * z₂ ^ 2 - w₂ ^ 2) = 0 := by linear_combination -z₂ * hf + (z₂ + w₂) * hf₁
  have hquad' : 2 * z₂ ^ 2 - w₂ ^ 2 = 0 := (mul_eq_zero.mp hquad).resolve_left hw₁
  have hfac : ((Real.sqrt 2 : ℂ) * z₂ + w₂) * ((Real.sqrt 2 : ℂ) * z₂ - w₂) = 0 := by
    linear_combination hquad' + z₂ ^ 2 * sqrt2_complex_sq
  rcases mul_eq_zero.mp hfac with hp | hm
  · left; simp only [exP₁_apply_zero, exP₁_apply_one, exP₁_apply_two, exP₁_apply_three]
    refine ⟨?_, by field_simp [sqrt2_complex_ne_zero]; linear_combination hp⟩
    have hwz : w₂ * (z₁ + (2 + (Real.sqrt 2 : ℂ)) * w₁) = 0 := by
      linear_combination ((Real.sqrt 2 : ℂ) + 1) * (Real.sqrt 2 : ℂ) * hf -
        ((Real.sqrt 2 : ℂ) + 1) * z₁ * hp - (z₁ * w₂ + w₁ * w₂) * sqrt2_complex_sq
    linear_combination (mul_eq_zero.mp hwz).resolve_left hw₂
  · right; simp only [exP₂_apply_zero, exP₂_apply_one, exP₂_apply_two, exP₂_apply_three]
    refine ⟨?_, by field_simp [sqrt2_complex_ne_zero]; linear_combination hm⟩
    have hwz : w₂ * (z₁ + (2 - (Real.sqrt 2 : ℂ)) * w₁) = 0 := by
      linear_combination ((Real.sqrt 2 : ℂ) - 1) * (Real.sqrt 2 : ℂ) * hf -
        ((Real.sqrt 2 : ℂ) - 1) * z₁ * hm - (z₁ * w₂ + w₁ * w₂) * sqrt2_complex_sq
    linear_combination (mul_eq_zero.mp hwz).resolve_left hw₂

/-- Complete intersection characterization `{exF = 0} ∩ {exF₂ = 0} = {[exQ₁], [exQ₂]}` in
`ℂP¹ × ℂP¹` (`main.tex:746–750`). -/
theorem inter_exF_exF₂ (t : Fin 4 → ℂ) (ht01 : t 0 ≠ 0 ∨ t 1 ≠ 0) (ht23 : t 2 ≠ 0 ∨ t 3 ≠ 0)
    (hf : MvPolynomial.eval t exF.1 = 0) (hf₂ : MvPolynomial.eval t exF₂.1 = 0) :
    (t 0 * exQ₁ 1 = t 1 * exQ₁ 0 ∧ t 2 * exQ₁ 3 = t 3 * exQ₁ 2) ∨
      (t 0 * exQ₂ 1 = t 1 * exQ₂ 0 ∧ t 2 * exQ₂ 3 = t 3 * exQ₂ 2) := by
  set z₁ := t 0; set w₁ := t 1; set z₂ := t 2; set w₂ := t 3
  have ht : t = ![z₁, w₁, z₂, w₂] := by ext i; fin_cases i <;> rfl
  rw [ht, eval_exF] at hf; rw [ht, eval_exF₂] at hf₂
  obtain ⟨hw₁, hw₂⟩ := inter_w_ne_zero ht01 ht23 hf (by norm_num : (-1 : ℂ) ≠ 0)
    (by linear_combination hf₂)
  have hf_sum : z₁ * w₂ + 2 * w₁ * z₂ + 2 * w₁ * w₂ = 0 := by linear_combination hf + hf₂
  have hquad : w₁ * (2 * (z₂ + w₂) ^ 2 - w₂ ^ 2) = 0 := by
    linear_combination -w₂ * hf + (z₂ + w₂) * hf_sum
  have hquad' : 2 * (z₂ + w₂) ^ 2 - w₂ ^ 2 = 0 := (mul_eq_zero.mp hquad).resolve_left hw₁
  have hfac : ((Real.sqrt 2 : ℂ) * (z₂ + w₂) - w₂) *
      ((Real.sqrt 2 : ℂ) * (z₂ + w₂) + w₂) = 0 := by
    linear_combination hquad' + (z₂ + w₂) ^ 2 * sqrt2_complex_sq
  rcases mul_eq_zero.mp hfac with h1 | h2
  · left; simp only [exQ₁_apply_zero, exQ₁_apply_one, exQ₁_apply_two, exQ₁_apply_three]
    refine ⟨?_, by field_simp [sqrt2_complex_ne_zero]; linear_combination h1⟩
    have hwz : w₂ * ((Real.sqrt 2 : ℂ) * z₁ + 2 * w₁) = 0 := by
      linear_combination (Real.sqrt 2 : ℂ) * hf_sum - 2 * w₁ * h1
    have hz := (mul_eq_zero.mp hwz).resolve_left hw₂
    have hz2 : 2 * (z₁ + (Real.sqrt 2 : ℂ) * w₁) = 0 := by
      linear_combination (Real.sqrt 2 : ℂ) * hz - z₁ * sqrt2_complex_sq
    linear_combination (mul_eq_zero.mp hz2).resolve_left (by norm_num)
  · right; simp only [exQ₂_apply_zero, exQ₂_apply_one, exQ₂_apply_two, exQ₂_apply_three]
    refine ⟨?_, by field_simp [sqrt2_complex_ne_zero]; linear_combination h2⟩
    have hwz : w₂ * ((Real.sqrt 2 : ℂ) * z₁ - 2 * w₁) = 0 := by
      linear_combination (Real.sqrt 2 : ℂ) * hf_sum - 2 * w₁ * h2
    have hz := (mul_eq_zero.mp hwz).resolve_left hw₂
    have hz2 : 2 * (z₁ - (Real.sqrt 2 : ℂ) * w₁) = 0 := by
      linear_combination (Real.sqrt 2 : ℂ) * hz - z₁ * sqrt2_complex_sq
    linear_combination (mul_eq_zero.mp hz2).resolve_left (by norm_num)

/-! ### Basis Numerators, Functions, `(10)`, and Determinant (`main.tex:752–766`) -/

/-- First basis numerator `h₁(P, x, y) = w₁ z₂` (`main.tex:754`). -/
def exH₁ (p₀ : ℂ × ℂ) : Bihomogeneous (AnalyticGerm2 p₀) 1 1 := mkBihomogeneous11 0 0 1 0
theorem exH₁_def (p₀ : ℂ × ℂ) : exH₁ p₀ = mkBihomogeneous11 0 0 1 0 := (rfl)

@[simp] theorem eval_exH₁ (p₀ : ℂ × ℂ) (z₁ w₁ z₂ w₂ : AnalyticGerm2 p₀) :
    MvPolynomial.eval ![z₁, w₁, z₂, w₂] (exH₁ p₀).1 = w₁ * z₂ := by
  rw [exH₁_def, eval_mkBihomogeneous11]; ring

/-- Second basis numerator `h₂(P, x, y) = e^{y-x} z₁ z₂ + z₁ w₂ + e^{x-y} w₁ w₂`
(`main.tex:757`). -/
def exH₂ (p₀ : ℂ × ℂ) : Bihomogeneous (AnalyticGerm2 p₀) 1 1 :=
  mkBihomogeneous11 (expGerm p₀ (-1) 1) 1 0 (expGerm p₀ 1 (-1))
theorem exH₂_def (p₀ : ℂ × ℂ) :
    exH₂ p₀ = mkBihomogeneous11 (expGerm p₀ (-1) 1) 1 0 (expGerm p₀ 1 (-1)) := (rfl)

@[simp] theorem eval_exH₂ (p₀ : ℂ × ℂ) (z₁ w₁ z₂ w₂ : AnalyticGerm2 p₀) :
    MvPolynomial.eval ![z₁, w₁, z₂, w₂] (exH₂ p₀).1 =
      expGerm p₀ (-1) 1 * z₁ * z₂ + z₁ * w₂ + expGerm p₀ 1 (-1) * w₁ * w₂ := by
  rw [exH₂_def, eval_mkBihomogeneous11]; ring

/-- Gluing numerator condition `(5')` for `exH₁` with `Λ = 1, A = 1, c₁ = 1, c₂ = -1`. -/
theorem satisfiesGluingId5Num_exH₁ (p₀ : ℂ × ℂ) :
    SatisfiesGluingId5Num stdVec1 stdVec2 1 1 1 (-1) p₀ 1 (exH₁ p₀) := by
  rw [satisfiesGluingId5Num_def]; intro t₁ t₂
  rw [stdVec1_apply_zero, stdVec1_apply_one, stdVec2_apply_zero, stdVec2_apply_one,
    fun_algebraMap_fin4, fun_algebraMap_fin4, eval_exH₁, eval_exH₁]; simp

/-- Gluing numerator condition `(5')` for `exH₂` with `Λ = 1, A = 1, c₁ = 1, c₂ = -1`. -/
theorem satisfiesGluingId5Num_exH₂ (p₀ : ℂ × ℂ) :
    SatisfiesGluingId5Num stdVec1 stdVec2 1 1 1 (-1) p₀ 1 (exH₂ p₀) := by
  rw [satisfiesGluingId5Num_def]; intro t₁ t₂
  have hexp : expGerm p₀ (-1) 1 * expGerm p₀ 1 (-1) = 1 := by rw [← expGerm_add]; simp
  rw [stdVec1_apply_zero, stdVec1_apply_one, stdVec2_apply_zero, stdVec2_apply_one,
    fun_algebraMap_fin4, fun_algebraMap_fin4, eval_exH₂, eval_exH₂]
  simp only [map_one, map_zero, pow_one, mul_one, one_mul, mul_zero, zero_add, neg_neg,
    Algebra.smul_def]
  linear_combination -(algebraMap ℂ (AnalyticGerm2 p₀) t₂) * hexp

/-- First Baker–Akhiezer basis function `ψ₁` (`main.tex:754`). -/
def exPsi₁ (p₀ : ℂ × ℂ) : BakerAkhiezerAmbient p₀ exF exF₁ exF₂ exF_ne_zero :=
  mkBA exF_ne_zero 1 (exH₁ p₀)
theorem exPsi₁_def (p₀ : ℂ × ℂ) : exPsi₁ p₀ = mkBA exF_ne_zero 1 (exH₁ p₀) := (rfl)

/-- Second Baker–Akhiezer basis function `ψ₂` (`main.tex:757`). -/
def exPsi₂ (p₀ : ℂ × ℂ) : BakerAkhiezerAmbient p₀ exF exF₁ exF₂ exF_ne_zero :=
  mkBA exF_ne_zero 1 (exH₂ p₀)
theorem exPsi₂_def (p₀ : ℂ × ℂ) : exPsi₂ p₀ = mkBA exF_ne_zero 1 (exH₂ p₀) := (rfl)

/-- Memberships `exPsi₁ p₀, exPsi₂ p₀ ∈ M(1)`. -/
theorem exPsi₁_mem_baFiltration1 (p₀ : ℂ × ℂ) :
    exPsi₁ p₀ ∈ baFiltrationSubmodule stdVec1 stdVec2 exF exF₁ exF₂ exF_ne_zero 1 1 1 (-1) p₀ 1 :=
  mem_baFiltrationSubmodule_iff.mpr ⟨exH₁ p₀, satisfiesGluingId5Num_exH₁ p₀, rfl⟩
theorem exPsi₂_mem_baFiltration1 (p₀ : ℂ × ℂ) :
    exPsi₂ p₀ ∈ baFiltrationSubmodule stdVec1 stdVec2 exF exF₁ exF₂ exF_ne_zero 1 1 1 (-1) p₀ 1 :=
  mem_baFiltrationSubmodule_iff.mpr ⟨exH₂ p₀, satisfiesGluingId5Num_exH₂ p₀, rfl⟩

/-- Memberships `exPsi₁ p₀, exPsi₂ p₀ ∈ M`. -/
theorem exPsi₁_mem_baModule (p₀ : ℂ × ℂ) :
    exPsi₁ p₀ ∈ baModule stdVec1 stdVec2 exF exF₁ exF₂ satisfiesGluingId1_exF exF_ne_zero
      1 1 (-1) satisfiesSectionEq4_exF₁ satisfiesSectionEq4_exF₂ p₀ :=
  mem_baModule_iff.mpr ⟨1, le_rfl, exPsi₁_mem_baFiltration1 p₀⟩
theorem exPsi₂_mem_baModule (p₀ : ℂ × ℂ) :
    exPsi₂ p₀ ∈ baModule stdVec1 stdVec2 exF exF₁ exF₂ satisfiesGluingId1_exF exF_ne_zero
      1 1 (-1) satisfiesSectionEq4_exF₁ satisfiesSectionEq4_exF₂ p₀ :=
  mem_baModule_iff.mpr ⟨1, le_rfl, exPsi₂_mem_baFiltration1 p₀⟩

@[simp] theorem eval_exH₁_exP₁ (p₀ : ℂ × ℂ) :
    MvPolynomial.eval (fun i ↦ algebraMap ℂ (AnalyticGerm2 p₀) (exP₁ i)) (exH₁ p₀).1 =
      algebraMap ℂ (AnalyticGerm2 p₀) (-1 / (Real.sqrt 2 : ℂ)) := by
  rw [exP₁_def, fun_algebraMap_fin4, eval_exH₁, map_one, one_mul]
@[simp] theorem eval_exH₁_exP₂ (p₀ : ℂ × ℂ) :
    MvPolynomial.eval (fun i ↦ algebraMap ℂ (AnalyticGerm2 p₀) (exP₂ i)) (exH₁ p₀).1 =
      algebraMap ℂ (AnalyticGerm2 p₀) (1 / (Real.sqrt 2 : ℂ)) := by
  rw [exP₂_def, fun_algebraMap_fin4, eval_exH₁, map_one, one_mul]

/-- Explicit value of `exH₂` at `exP₁`. -/
theorem eval_exH₂_exP₁ (p₀ : ℂ × ℂ) :
    MvPolynomial.eval (fun i ↦ algebraMap ℂ (AnalyticGerm2 p₀) (exP₁ i)) (exH₂ p₀).1 =
      (1 + (Real.sqrt 2 : ℂ)) • expGerm p₀ (-1) 1 -
        algebraMap ℂ (AnalyticGerm2 p₀) (2 + (Real.sqrt 2 : ℂ)) + expGerm p₀ 1 (-1) := by
  have hc : (-2 - (Real.sqrt 2 : ℂ)) * (-1 / (Real.sqrt 2 : ℂ)) = 1 + (Real.sqrt 2 : ℂ) := by
    field_simp [sqrt2_complex_ne_zero]; linear_combination -sqrt2_complex_sq
  rw [exP₁_def, fun_algebraMap_fin4, eval_exH₂, map_one, mul_one, mul_one, mul_one, mul_assoc,
    ← map_mul, hc, show (-2 - (Real.sqrt 2 : ℂ)) = -(2 + (Real.sqrt 2 : ℂ)) by ring, map_neg,
    Algebra.smul_def]; ring

/-- Explicit value of `exH₂` at `exP₂`. -/
theorem eval_exH₂_exP₂ (p₀ : ℂ × ℂ) :
    MvPolynomial.eval (fun i ↦ algebraMap ℂ (AnalyticGerm2 p₀) (exP₂ i)) (exH₂ p₀).1 =
      (1 - (Real.sqrt 2 : ℂ)) • expGerm p₀ (-1) 1 -
        algebraMap ℂ (AnalyticGerm2 p₀) (2 - (Real.sqrt 2 : ℂ)) + expGerm p₀ 1 (-1) := by
  have hc : (-2 + (Real.sqrt 2 : ℂ)) * (1 / (Real.sqrt 2 : ℂ)) = 1 - (Real.sqrt 2 : ℂ) := by
    field_simp [sqrt2_complex_ne_zero]; linear_combination sqrt2_complex_sq
  rw [exP₂_def, fun_algebraMap_fin4, eval_exH₂, map_one, mul_one, mul_one, mul_one, mul_assoc,
    ← map_mul, hc, show (-2 + (Real.sqrt 2 : ℂ)) = -(2 - (Real.sqrt 2 : ℂ)) by ring, map_neg,
    Algebra.smul_def]; ring

/-- Cross-multiplied identity `(10)` at `exP₁` in `AnalyticGerm2 p₀` (`main.tex:761`). -/
theorem eq10_exP₁ (p₀ : ℂ × ℂ) :
    (Real.sqrt 2 : ℂ) • ((expGerm p₀ 0 1 - expGerm p₀ 1 0) *
        (-expGerm p₀ 1 0 + (1 + (Real.sqrt 2 : ℂ)) • expGerm p₀ 0 1)) *
      MvPolynomial.eval (fun i ↦ algebraMap ℂ (AnalyticGerm2 p₀) (exP₁ i)) (exH₁ p₀).1 =
      -expGerm p₀ 1 1 *
        MvPolynomial.eval (fun i ↦ algebraMap ℂ (AnalyticGerm2 p₀) (exP₁ i)) (exH₂ p₀).1 := by
  rw [eval_exH₁_exP₁, eval_exH₂_exP₁]
  have hrt := by simpa only [map_neg, map_one] using algMap_sqrt2_inv p₀ (-1)
  simp only [Algebra.smul_def, map_add, map_one, map_ofNat]
  linear_combination ((expGerm p₀ 0 1 - expGerm p₀ 1 0) * (-expGerm p₀ 1 0 +
      (1 + algebraMap ℂ (AnalyticGerm2 p₀) (Real.sqrt 2 : ℂ)) * expGerm p₀ 0 1)) * hrt +
    (1 + algebraMap ℂ (AnalyticGerm2 p₀) (Real.sqrt 2 : ℂ)) * expGerm_11_mul_neg1_1 p₀ +
    expGerm_11_mul_1_neg1 p₀ -
    (2 + algebraMap ℂ (AnalyticGerm2 p₀) (Real.sqrt 2 : ℂ)) * expGerm_11_eq p₀

/-- Cross-multiplied identity `(10)` at `exP₂` in `AnalyticGerm2 p₀` (`main.tex:764`). -/
theorem eq10_exP₂ (p₀ : ℂ × ℂ) :
    (Real.sqrt 2 : ℂ) • ((expGerm p₀ 0 1 - expGerm p₀ 1 0) *
        (expGerm p₀ 1 0 + (-1 + (Real.sqrt 2 : ℂ)) • expGerm p₀ 0 1)) *
      MvPolynomial.eval (fun i ↦ algebraMap ℂ (AnalyticGerm2 p₀) (exP₂ i)) (exH₁ p₀).1 =
      -expGerm p₀ 1 1 *
        MvPolynomial.eval (fun i ↦ algebraMap ℂ (AnalyticGerm2 p₀) (exP₂ i)) (exH₂ p₀).1 := by
  rw [eval_exH₁_exP₂, eval_exH₂_exP₂]
  have hrt := by simpa only [map_one] using algMap_sqrt2_inv p₀ 1
  simp only [Algebra.smul_def, map_add, map_neg, map_one, map_sub, map_ofNat]
  linear_combination ((expGerm p₀ 0 1 - expGerm p₀ 1 0) * (expGerm p₀ 1 0 +
      (-1 + algebraMap ℂ (AnalyticGerm2 p₀) (Real.sqrt 2 : ℂ)) * expGerm p₀ 0 1)) * hrt +
    (1 - algebraMap ℂ (AnalyticGerm2 p₀) (Real.sqrt 2 : ℂ)) * expGerm_11_mul_neg1_1 p₀ +
    expGerm_11_mul_1_neg1 p₀ -
    (2 - algebraMap ℂ (AnalyticGerm2 p₀) (Real.sqrt 2 : ℂ)) * expGerm_11_eq p₀

/-- Pointwise ratio formula `(10)` at `exP₁` (`main.tex:761`) away from the vanishing locus. -/
theorem germEval_ratio_exP₁ (p₀ : ℂ × ℂ) (hxy : Complex.exp p₀.2 - Complex.exp p₀.1 ≠ 0)
    (hfac : -Complex.exp p₀.1 + (1 + (Real.sqrt 2 : ℂ)) * Complex.exp p₀.2 ≠ 0) :
    germEval p₀
        (MvPolynomial.eval (fun i ↦ algebraMap ℂ (AnalyticGerm2 p₀) (exP₁ i)) (exH₁ p₀).1) /
      germEval p₀
        (MvPolynomial.eval (fun i ↦ algebraMap ℂ (AnalyticGerm2 p₀) (exP₁ i)) (exH₂ p₀).1) =
      -Complex.exp (p₀.1 + p₀.2) /
        ((Real.sqrt 2 : ℂ) * (Complex.exp p₀.2 - Complex.exp p₀.1) *
          (-Complex.exp p₀.1 + (1 + (Real.sqrt 2 : ℂ)) * Complex.exp p₀.2)) := by
  have h10 := congrArg (germEval p₀) (eq10_exP₁ p₀)
  simp only [map_mul, map_neg, map_add, map_sub, germEval_smul, germEval_expGerm,
    one_mul, zero_mul, add_zero, zero_add] at h10
  rw [mul_assoc]
  exact ratio_of_eq10 h10 (by rw [eval_exH₁_exP₁, germEval_algebraMap]) (by norm_num)
    (mul_ne_zero hxy hfac)

/-- Pointwise ratio formula `(10)` at `exP₂` (`main.tex:764`) away from the vanishing locus. -/
theorem germEval_ratio_exP₂ (p₀ : ℂ × ℂ) (hxy : Complex.exp p₀.2 - Complex.exp p₀.1 ≠ 0)
    (hfac : Complex.exp p₀.1 + (-1 + (Real.sqrt 2 : ℂ)) * Complex.exp p₀.2 ≠ 0) :
    germEval p₀
        (MvPolynomial.eval (fun i ↦ algebraMap ℂ (AnalyticGerm2 p₀) (exP₂ i)) (exH₁ p₀).1) /
      germEval p₀
        (MvPolynomial.eval (fun i ↦ algebraMap ℂ (AnalyticGerm2 p₀) (exP₂ i)) (exH₂ p₀).1) =
      -Complex.exp (p₀.1 + p₀.2) /
        ((Real.sqrt 2 : ℂ) * (Complex.exp p₀.2 - Complex.exp p₀.1) *
          (Complex.exp p₀.1 + (-1 + (Real.sqrt 2 : ℂ)) * Complex.exp p₀.2)) := by
  have h10 := congrArg (germEval p₀) (eq10_exP₂ p₀)
  simp only [map_mul, map_neg, map_add, map_sub, germEval_smul, germEval_expGerm,
    one_mul, zero_mul, add_zero, zero_add] at h10
  rw [mul_assoc]
  exact ratio_of_eq10 h10 (by rw [eval_exH₁_exP₂, germEval_algebraMap]) one_ne_zero
    (mul_ne_zero hxy hfac)

/-- Wronskian-type basis determinant `h₁(P₁) h₂(P₂) - h₁(P₂) h₂(P₁)` in `AnalyticGerm2 p₀`. -/
def exDet (p₀ : ℂ × ℂ) : AnalyticGerm2 p₀ :=
  MvPolynomial.eval (fun i ↦ algebraMap ℂ (AnalyticGerm2 p₀) (exP₁ i)) (exH₁ p₀).1 *
    MvPolynomial.eval (fun i ↦ algebraMap ℂ (AnalyticGerm2 p₀) (exP₂ i)) (exH₂ p₀).1 -
  MvPolynomial.eval (fun i ↦ algebraMap ℂ (AnalyticGerm2 p₀) (exP₂ i)) (exH₁ p₀).1 *
    MvPolynomial.eval (fun i ↦ algebraMap ℂ (AnalyticGerm2 p₀) (exP₁ i)) (exH₂ p₀).1
theorem exDet_def (p₀ : ℂ × ℂ) : exDet p₀ =
    MvPolynomial.eval (fun i ↦ algebraMap ℂ (AnalyticGerm2 p₀) (exP₁ i)) (exH₁ p₀).1 *
      MvPolynomial.eval (fun i ↦ algebraMap ℂ (AnalyticGerm2 p₀) (exP₂ i)) (exH₂ p₀).1 -
    MvPolynomial.eval (fun i ↦ algebraMap ℂ (AnalyticGerm2 p₀) (exP₂ i)) (exH₁ p₀).1 *
      MvPolynomial.eval (fun i ↦ algebraMap ℂ (AnalyticGerm2 p₀) (exP₁ i)) (exH₂ p₀).1 := (rfl)

/-- Closed-form expression for `exDet p₀`: `-√2 * (e^{x-y} + e^{y-x} - 2)`. -/
theorem exDet_eq (p₀ : ℂ × ℂ) :
    exDet p₀ = (-(Real.sqrt 2 : ℂ)) • (expGerm p₀ 1 (-1) + expGerm p₀ (-1) 1 - 2) := by
  rw [exDet_def, eval_exH₁_exP₁, eval_exH₁_exP₂, eval_exH₂_exP₁, eval_exH₂_exP₂]
  have h12 : (1 / (Real.sqrt 2 : ℂ)) * 2 = (Real.sqrt 2 : ℂ) := by
    rw [div_mul_eq_mul_div, one_mul, div_eq_iff sqrt2_complex_ne_zero, ← sq]
    exact sqrt2_complex_sq.symm
  have hm : (-1 / (Real.sqrt 2 : ℂ)) = -(1 / (Real.sqrt 2 : ℂ)) := by ring
  have h12' : algebraMap ℂ (AnalyticGerm2 p₀) (1 / (Real.sqrt 2 : ℂ)) * 2 =
      algebraMap ℂ (AnalyticGerm2 p₀) (Real.sqrt 2 : ℂ) := by
    rw [← map_ofNat (algebraMap ℂ (AnalyticGerm2 p₀)) 2, ← map_mul, h12]
  rw [hm, map_neg]
  simp only [Algebra.smul_def, map_neg, map_add, map_sub, map_one, map_ofNat]
  linear_combination -(expGerm p₀ 1 (-1) + expGerm p₀ (-1) 1 - 2) * h12'

/-- Non-vanishing of `exDet p₀` in `AnalyticGerm2 p₀` at every base point `p₀ : ℂ × ℂ`. -/
theorem exDet_ne_zero (p₀ : ℂ × ℂ) : exDet p₀ ≠ 0 := by
  intro h0; rw [exDet_eq] at h0
  set E : AnalyticGerm2 p₀ := expGerm p₀ 1 (-1) + expGerm p₀ (-1) 1 - 2
  have hE0 : E = 0 := by
    have h1 := congrArg ((-(Real.sqrt 2 : ℂ))⁻¹ • ·) h0
    rwa [smul_smul, inv_mul_cancel₀ (neg_ne_zero.mpr sqrt2_complex_ne_zero), one_smul,
      smul_zero] at h1
  have hp2 : partialX p₀ (2 : AnalyticGerm2 p₀) = 0 := by
    rw [← map_ofNat (algebraMap ℂ (AnalyticGerm2 p₀)) 2, Derivation.map_algebraMap]
  have hd1 : partialX p₀ E = 0 := by rw [hE0, map_zero]
  simp only [E, hp2, map_sub, map_add, partialX_expGerm, neg_smul, one_smul, sub_zero] at hd1
  have hd2 : partialX p₀ (expGerm p₀ 1 (-1) - expGerm p₀ (-1) 1) = 0 := by
    rw [show expGerm p₀ 1 (-1) - expGerm p₀ (-1) 1 = 0 by linear_combination hd1, map_zero]
  simp only [map_sub, partialX_expGerm, neg_smul, one_smul, sub_neg_eq_add] at hd2
  have hev := congrArg (germEval p₀) (by linear_combination hd2 - hE0 : (2 : AnalyticGerm2 p₀) = 0)
  rw [map_ofNat, map_zero] at hev; norm_num at hev

/-- Vanishing of `exDet` at the origin `p₀ = (0, 0)`, showing failure of `germEval (0,0) det ≠ 0`.
-/
theorem germEval_zero_exDet : germEval (0, 0) (exDet (0, 0)) = 0 := by
  rw [exDet_eq, Algebra.smul_def, map_mul, germEval_algebraMap]
  simp only [map_sub, map_add, germEval_expGerm, map_ofNat]; norm_num

/-- At `p₀ = (0, 0)`, the basis numerator `exH₂ (0, 0)` specializes to `exF`. -/
theorem germEval_zero_exH₂ : MvPolynomial.map (germEval (0, 0)) (exH₂ (0, 0)).1 = exF.1 := by
  have hmap : IsBihomogeneous 1 1 (MvPolynomial.map (germEval (0, 0)) (exH₂ (0, 0)).1) := by
    rw [isBihomogeneous_def]; intro m hm
    exact (isBihomogeneous_def 1 1 (exH₂ (0, 0)).1).mp
      (mem_bihomogeneousSubmodule_iff.mp (exH₂ (0, 0)).2) m (MvPolynomial.support_map_subset _ _ hm)
  have hsub : IsBihomogeneous 1 1 (MvPolynomial.map (germEval (0, 0)) (exH₂ (0, 0)).1 - exF.1) :=
    hmap.sub (mem_bihomogeneousSubmodule_iff.mp exF.2)
  rw [← sub_eq_zero]
  refine hsub.isHomogeneous.eq_zero_of_forall_eval_eq_zero fun r ↦ ?_
  have hr : r = ![r 0, r 1, r 2, r 3] := by ext i; fin_cases i <;> rfl
  have hev : ∀ P : MvPolynomial (Fin 4) (AnalyticGerm2 (0, 0)), MvPolynomial.eval r
      (MvPolynomial.map (germEval (0, 0)) P) = germEval (0, 0) (MvPolynomial.eval
        (fun i ↦ algebraMap ℂ (AnalyticGerm2 (0, 0)) (r i)) P) := by
    intro P; induction P using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p i hp => simp [hp]
  rw [MvPolynomial.eval_sub, hev, hr, fun_algebraMap_fin4, eval_exH₂, eval_exF]; simp

/-! ### Four Simplest Meromorphic Functions `exLam₁, exLam₂, exLam₃, exLam₄ ∈ A_f`
(`main.tex:771–774`) -/

/-- Bidegree-`(1, 1)` numerator `w₁ z₂` of `λ₁`. -/
def exLam₁Num : Bihomogeneous ℂ 1 1 := mkBihomogeneous11 0 0 1 0
theorem exLam₁Num_def : exLam₁Num = mkBihomogeneous11 0 0 1 0 := (rfl)
@[simp] theorem eval_exLam₁Num (z₁ w₁ z₂ w₂ : ℂ) :
    MvPolynomial.eval ![z₁, w₁, z₂, w₂] exLam₁Num.1 = w₁ * z₂ := by
  rw [exLam₁Num_def, eval_mkBihomogeneous11]; ring
/-- Gluing compatibility for `exLam₁Num`. -/
theorem satisfiesGluingIdN_exLam₁Num : SatisfiesGluingIdN stdVec1 stdVec2 1 1 exLam₁Num := by
  rw [satisfiesGluingIdN_iff]; intro t₁ t₂
  simp [stdVec1_apply_zero, stdVec1_apply_one, stdVec2_apply_zero, stdVec2_apply_one]

/-- Bidegree-`(2, 2)` numerator `z₁ w₁ z₂²` of `λ₂`. -/
def exLam₂Num : Bihomogeneous ℂ 2 2 :=
  (mkBihomogeneous11 1 0 0 0).mul (mkBihomogeneous11 0 0 1 0)
theorem exLam₂Num_def :
    exLam₂Num = (mkBihomogeneous11 1 0 0 0).mul (mkBihomogeneous11 0 0 1 0) := (rfl)
@[simp] theorem eval_exLam₂Num (z₁ w₁ z₂ w₂ : ℂ) :
    MvPolynomial.eval ![z₁, w₁, z₂, w₂] exLam₂Num.1 = z₁ * w₁ * z₂ ^ 2 := by
  rw [exLam₂Num_def, Bihomogeneous.mul_coe, MvPolynomial.eval_mul, eval_mkBihomogeneous11,
    eval_mkBihomogeneous11]; ring
/-- Gluing compatibility for `exLam₂Num`. -/
theorem satisfiesGluingIdN_exLam₂Num : SatisfiesGluingIdN stdVec1 stdVec2 1 2 exLam₂Num := by
  rw [satisfiesGluingIdN_iff]; intro t₁ t₂
  simp [stdVec1_apply_zero, stdVec1_apply_one, stdVec2_apply_zero, stdVec2_apply_one]

/-- Bidegree-`(2, 2)` numerator `z₁ z₂ w₁ w₂` of `λ₃`. -/
def exLam₃Num : Bihomogeneous ℂ 2 2 :=
  (mkBihomogeneous11 1 0 0 0).mul (mkBihomogeneous11 0 0 0 1)
theorem exLam₃Num_def :
    exLam₃Num = (mkBihomogeneous11 1 0 0 0).mul (mkBihomogeneous11 0 0 0 1) := (rfl)
@[simp] theorem eval_exLam₃Num (z₁ w₁ z₂ w₂ : ℂ) :
    MvPolynomial.eval ![z₁, w₁, z₂, w₂] exLam₃Num.1 = z₁ * z₂ * w₁ * w₂ := by
  rw [exLam₃Num_def, Bihomogeneous.mul_coe, MvPolynomial.eval_mul, eval_mkBihomogeneous11,
    eval_mkBihomogeneous11]; ring
/-- Gluing compatibility for `exLam₃Num`. -/
theorem satisfiesGluingIdN_exLam₃Num : SatisfiesGluingIdN stdVec1 stdVec2 1 2 exLam₃Num := by
  rw [satisfiesGluingIdN_iff]; intro t₁ t₂
  simp [stdVec1_apply_zero, stdVec1_apply_one, stdVec2_apply_zero, stdVec2_apply_one]

/-- Bidegree-`(2, 2)` numerator `z₁ w₁ w₂² + z₁² z₂ w₂` of `λ₄`. -/
def exLam₄Num : Bihomogeneous ℂ 2 2 :=
  (mkBihomogeneous11 0 1 0 0).mul (mkBihomogeneous11 1 0 0 1)
theorem exLam₄Num_def :
    exLam₄Num = (mkBihomogeneous11 0 1 0 0).mul (mkBihomogeneous11 1 0 0 1) := (rfl)
@[simp] theorem eval_exLam₄Num (z₁ w₁ z₂ w₂ : ℂ) :
    MvPolynomial.eval ![z₁, w₁, z₂, w₂] exLam₄Num.1 = z₁ * w₁ * w₂ ^ 2 + z₁ ^ 2 * z₂ * w₂ := by
  rw [exLam₄Num_def, Bihomogeneous.mul_coe, MvPolynomial.eval_mul, eval_mkBihomogeneous11,
    eval_mkBihomogeneous11]; ring
/-- Gluing compatibility for `exLam₄Num`. -/
theorem satisfiesGluingIdN_exLam₄Num : SatisfiesGluingIdN stdVec1 stdVec2 1 2 exLam₄Num := by
  rw [satisfiesGluingIdN_iff]; intro t₁ t₂
  simp [stdVec1_apply_zero, stdVec1_apply_one, stdVec2_apply_zero, stdVec2_apply_one]

/-- First meromorphic generator `λ₁ = w₁ z₂ / f(P) ∈ A_f` (`main.tex:771`). -/
def exLam₁ : MeromorphicGammaRing stdVec1 stdVec2 exF 1 satisfiesGluingId1_exF exF_ne_zero :=
  MeromorphicGammaRing.mk satisfiesGluingId1_exF exF_ne_zero 1 exLam₁Num
    satisfiesGluingIdN_exLam₁Num
theorem exLam₁_def :
    exLam₁ = MeromorphicGammaRing.mk satisfiesGluingId1_exF exF_ne_zero 1 exLam₁Num
      satisfiesGluingIdN_exLam₁Num := (rfl)
@[simp] theorem evalAt_exLam₁ (z₁ w₁ z₂ w₂ : ℂ)
    (hfz : MvPolynomial.eval ![z₁, w₁, z₂, w₂] exF.1 ≠ 0) :
    MeromorphicGammaRing.evalAt satisfiesGluingId1_exF exF_ne_zero z₁ w₁ z₂ w₂ hfz exLam₁ =
      w₁ * z₂ / (z₁ * z₂ + z₁ * w₂ + w₁ * w₂) := by
  rw [exLam₁_def, MeromorphicGammaRing.evalAt_mk, eval_exLam₁Num, eval_exF, pow_one]

/-- Second meromorphic generator `λ₂ = z₁ w₁ z₂² / f(P)² ∈ A_f` (`main.tex:772`). -/
def exLam₂ : MeromorphicGammaRing stdVec1 stdVec2 exF 1 satisfiesGluingId1_exF exF_ne_zero :=
  MeromorphicGammaRing.mk satisfiesGluingId1_exF exF_ne_zero 2 exLam₂Num
    satisfiesGluingIdN_exLam₂Num
theorem exLam₂_def :
    exLam₂ = MeromorphicGammaRing.mk satisfiesGluingId1_exF exF_ne_zero 2 exLam₂Num
      satisfiesGluingIdN_exLam₂Num := (rfl)
@[simp] theorem evalAt_exLam₂ (z₁ w₁ z₂ w₂ : ℂ)
    (hfz : MvPolynomial.eval ![z₁, w₁, z₂, w₂] exF.1 ≠ 0) :
    MeromorphicGammaRing.evalAt satisfiesGluingId1_exF exF_ne_zero z₁ w₁ z₂ w₂ hfz exLam₂ =
      z₁ * w₁ * z₂ ^ 2 / (z₁ * z₂ + z₁ * w₂ + w₁ * w₂) ^ 2 := by
  rw [exLam₂_def, MeromorphicGammaRing.evalAt_mk, eval_exLam₂Num, eval_exF]

/-- Third meromorphic generator `λ₃ = z₁ z₂ w₁ w₂ / f(P)² ∈ A_f` (`main.tex:773`). -/
def exLam₃ : MeromorphicGammaRing stdVec1 stdVec2 exF 1 satisfiesGluingId1_exF exF_ne_zero :=
  MeromorphicGammaRing.mk satisfiesGluingId1_exF exF_ne_zero 2 exLam₃Num
    satisfiesGluingIdN_exLam₃Num
theorem exLam₃_def :
    exLam₃ = MeromorphicGammaRing.mk satisfiesGluingId1_exF exF_ne_zero 2 exLam₃Num
      satisfiesGluingIdN_exLam₃Num := (rfl)
@[simp] theorem evalAt_exLam₃ (z₁ w₁ z₂ w₂ : ℂ)
    (hfz : MvPolynomial.eval ![z₁, w₁, z₂, w₂] exF.1 ≠ 0) :
    MeromorphicGammaRing.evalAt satisfiesGluingId1_exF exF_ne_zero z₁ w₁ z₂ w₂ hfz exLam₃ =
      z₁ * z₂ * w₁ * w₂ / (z₁ * z₂ + z₁ * w₂ + w₁ * w₂) ^ 2 := by
  rw [exLam₃_def, MeromorphicGammaRing.evalAt_mk, eval_exLam₃Num, eval_exF]

/-- Fourth meromorphic generator `λ₄ = (z₁ w₁ w₂² + z₁² z₂ w₂) / f(P)² ∈ A_f`
(`main.tex:774`). -/
def exLam₄ : MeromorphicGammaRing stdVec1 stdVec2 exF 1 satisfiesGluingId1_exF exF_ne_zero :=
  MeromorphicGammaRing.mk satisfiesGluingId1_exF exF_ne_zero 2 exLam₄Num
    satisfiesGluingIdN_exLam₄Num
theorem exLam₄_def :
    exLam₄ = MeromorphicGammaRing.mk satisfiesGluingId1_exF exF_ne_zero 2 exLam₄Num
      satisfiesGluingIdN_exLam₄Num := (rfl)
@[simp] theorem evalAt_exLam₄ (z₁ w₁ z₂ w₂ : ℂ)
    (hfz : MvPolynomial.eval ![z₁, w₁, z₂, w₂] exF.1 ≠ 0) :
    MeromorphicGammaRing.evalAt satisfiesGluingId1_exF exF_ne_zero z₁ w₁ z₂ w₂ hfz exLam₄ =
      (z₁ * w₁ * w₂ ^ 2 + z₁ ^ 2 * z₂ * w₂) / (z₁ * z₂ + z₁ * w₂ + w₁ * w₂) ^ 2 := by
  rw [exLam₄_def, MeromorphicGammaRing.evalAt_mk, eval_exLam₄Num, eval_exF]

/-- Product `exLam₂ • exPsi₁ p₀` lies in `baFiltrationSubmodule ... p₀ 3` (`M(3)`). -/
theorem exLam₂_smul_exPsi₁_mem_baFiltration3 (p₀ : ℂ × ℂ) :
    exLam₂ • exPsi₁ p₀ ∈
      baFiltrationSubmodule stdVec1 stdVec2 exF exF₁ exF₂ exF_ne_zero 1 1 1 (-1) p₀ 3 := by
  rw [exLam₂_def]
  exact gamma_mk_smul_mem_baFiltrationSubmodule satisfiesGluingId1_exF exF_ne_zero p₀ 2 exLam₂Num
    satisfiesGluingIdN_exLam₂Num 1 (exPsi₁_mem_baFiltration1 p₀)

end

end Papers.arxiv_0804_0117
