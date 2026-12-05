module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. E. Mironov, "On a Commutative Ring of
   Two Variable Differential Operators with Matrix Coefficients", arXiv:0804.0117 (v1),
   https://arxiv.org/abs/0804.0117. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_0804_0117.ExplicitCommutingOps

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Explicit Counterexamples for Repairable Source Discrepancies (`main.tex:584–856`)

This module formalizes standard-Lean-axioms counterexamples and negated universal disproofs for
all four mathematical discrepancies in A. E. Mironov, *On a Commutative Ring of Two Variable
Differential Operators with Matrix Coefficients* (`arXiv:0804.0117v1`):

1. **Literal Lemma 2 & Theorem 2 at `p₀ = (0, 0)` (`main.tex:584–592, 689–714`)**: all standing
   hypotheses of Sections 2.2–3.1 hold for the Section 3.2 data at `p₀ = (0, 0)` (including
   linear independence `linearIndependent_diffOp2_exPsi_zero` and non-vanishing of `exDet (0, 0)`
   and `hᵢ(Pⱼ)` as analytic germs), yet `germEval (0, 0) (exDet (0, 0)) = 0` and
   `exLam₂ • exPsi₁ (0, 0) ∈ baModule ... (0, 0)` does not lie in
   `Submodule.span (DiffOp2 (0, 0)) {exPsi₁ (0, 0), exPsi₂ (0, 0)}`
   (`literal_lemma2_disproof`, `literal_theorem2_disproof`);
2. **Typo in `[D(λ₂)]₂₂` (`main.tex:805`)**: `paperOp2` uses denominator `8` instead of `4` in the
   `(∂_x + ∂_y)` term and fails the eigenfunction equation at `(Complex.log 2, 0)`
   (`paperOp2_ne_eigen_at_log2`);
3. **Typo in `[D(λ₃)]₁₂` (`main.tex:814`)**: `paperOp3` uses `+` and `(∂_x - ∂_y)^2` instead of
   `-` and `(∂_x + ∂_y)^2` and fails the eigenfunction equation at `(Complex.log 2, 0)`
   (`paperOp3_ne_eigen_at_log2`);
4. **Typo in `[D(λ₄)]₂₁` (`main.tex:845`)**: `paperOp4` uses denominator `e^x - e^y` instead of
   `e^y - e^x` in the `∂_y` term and fails the eigenfunction equation at `(Complex.log 2, 0)`
   (`paperOp4_ne_eigen_at_log2`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_0804_0117

noncomputable section

/-! ### Erratum 1: Literal Lemma 2 and Theorem 2 Fail at `p₀ = (0, 0)` -/

private lemma sqrt2_ne_zero : (Real.sqrt 2 : ℂ) ≠ 0 := by
  exact_mod_cast (Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2))

/-- At `p₀ = (0, 0)`, the basis numerators `exH₁, exH₂` are nonzero at `exP₁, exP₂` as analytic
germs in `AnalyticGerm2 (0, 0)`. -/
theorem eval_exH_exP_origin_ne_zero :
    MvPolynomial.eval (fun i ↦ algebraMap ℂ (AnalyticGerm2 (0, 0)) (exP₁ i)) (exH₁ (0, 0)).1 ≠ 0 ∧
    MvPolynomial.eval (fun i ↦ algebraMap ℂ (AnalyticGerm2 (0, 0)) (exP₂ i)) (exH₁ (0, 0)).1 ≠ 0 ∧
    MvPolynomial.eval (fun i ↦ algebraMap ℂ (AnalyticGerm2 (0, 0)) (exP₁ i)) (exH₂ (0, 0)).1 ≠ 0 ∧
    MvPolynomial.eval (fun i ↦ algebraMap ℂ (AnalyticGerm2 (0, 0)) (exP₂ i)) (exH₂ (0, 0)).1 ≠
      0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h0
    have hev := congrArg (germEval (0, 0)) h0
    rw [eval_exH₁_exP₁, germEval_algebraMap, map_zero] at hev
    exact (div_ne_zero (by norm_num) sqrt2_ne_zero) hev
  · intro h0
    have hev := congrArg (germEval (0, 0)) h0
    rw [eval_exH₁_exP₂, germEval_algebraMap, map_zero] at hev
    exact (div_ne_zero one_ne_zero sqrt2_ne_zero) hev
  · intro h0
    have hd := congrArg (fun g ↦ germEval (0, 0) (partialX (0, 0) g)) h0
    rw [eval_exH₂_exP₁, map_add, map_sub, partialX_smul, partialX_expGerm, partialX_expGerm,
      Derivation.map_algebraMap, sub_zero, map_add, map_zero, germEval_smul, germEval_smul,
      germEval_smul, germEval_expGerm, germEval_expGerm] at hd
    simp only [mul_zero, add_zero, Complex.exp_zero, mul_one, map_zero] at hd
    exact (neg_ne_zero.mpr sqrt2_ne_zero) (by linear_combination hd)
  · intro h0
    have hd := congrArg (fun g ↦ germEval (0, 0) (partialX (0, 0) g)) h0
    rw [eval_exH₂_exP₂, map_add, map_sub, partialX_smul, partialX_expGerm, partialX_expGerm,
      Derivation.map_algebraMap, sub_zero, map_add, map_zero, germEval_smul, germEval_smul,
      germEval_smul, germEval_expGerm, germEval_expGerm] at hd
    simp only [mul_zero, add_zero, Complex.exp_zero, mul_one, map_zero] at hd
    exact sqrt2_ne_zero (by linear_combination hd)

/-- At `p₀ = (0, 0)`, the basis `(exPsi₁ (0, 0), exPsi₂ (0, 0))` satisfies Lemma 1 (is linearly
independent over `DiffOp2 (0, 0)`). -/
theorem linearIndependent_diffOp2_exPsi_zero :
    LinearIndependent (DiffOp2 (0, 0)) ![exPsi₁ (0, 0), exPsi₂ (0, 0)] := by
  rw [exPsi₁_def, exPsi₂_def]
  exact linearIndependent_baBasis stdVec1_stdVec2_det one_ne_zero satisfiesGluingId1_exF
    exF_ne_zero hf_nz_exF exP₁ exP₂ exP₁_valid exP₂_valid eval_exF_exP₁ eval_exF_exP₂
    eval_exF₁_exP₁ eval_exF₁_exP₂ eval_exF₂_exP₁_ne_zero eval_exF₂_exP₂_ne_zero inter_exF_exF₁
    (0, 0) (exH₁ (0, 0)) (exH₂ (0, 0)) (by simpa only [← exDet_def] using exDet_ne_zero (0, 0))

/-- At `p₀ = (0, 0)`, `exLam₂ • exPsi₁ (0, 0)` lies in `baModule` (`M(3) ⊆ M`) yet does NOT lie in
the `DiffOp2 (0, 0)`-span `N = DiffOp2 (0, 0) • exPsi₁ (0, 0) + DiffOp2 (0, 0) • exPsi₂ (0, 0)`. -/
theorem exLam₂_smul_exPsi₁_not_mem_span_zero :
    exLam₂ • exPsi₁ (0, 0) ∈
      baModule stdVec1 stdVec2 exF exF₁ exF₂ satisfiesGluingId1_exF exF_ne_zero 1 1 (-1)
        satisfiesSectionEq4_exF₁ satisfiesSectionEq4_exF₂ (0, 0) ∧
    exLam₂ • exPsi₁ (0, 0) ∉
      Submodule.span (DiffOp2 (0, 0)) {exPsi₁ (0, 0), exPsi₂ (0, 0)} := by
  refine ⟨mem_baModule_iff.mpr ⟨3, by omega, exLam₂_smul_exPsi₁_mem_baFiltration3 (0, 0)⟩, ?_⟩
  intro hmem
  rw [Submodule.mem_span_pair] at hmem
  rcases hmem with ⟨d₁, d₂, hd⟩
  let u : AnalyticGerm2 (0, 0) := expGerm (0, 0) 1 0 - expGerm (0, 0) 0 1
  have hu_eval : germEval (0, 0) u = 0 := by
    simp only [u, map_sub, germEval_expGerm, mul_zero, add_zero, sub_self]
  have hu2_lhs : u ^ 2 • (d₁ • exPsi₁ (0, 0) + d₂ • exPsi₂ (0, 0)) =
      (u ^ 2 • d₁) • exPsi₁ (0, 0) + (u ^ 2 • d₂) • exPsi₂ (0, 0) := by
    rw [smul_add, smul_assoc, smul_assoc]
  have hclr := op2_row0_cleared_mulVec (0, 0)
  have hlin : (u ^ 2 • d₁ - op2_00_cleared (0, 0)) • exPsi₁ (0, 0) +
      (u ^ 2 • d₂ - op2_01_cleared (0, 0)) • exPsi₂ (0, 0) = 0 := by
    calc _ = ((u ^ 2 • d₁) • exPsi₁ (0, 0) + (u ^ 2 • d₂) • exPsi₂ (0, 0)) -
            (op2_00_cleared (0, 0) • exPsi₁ (0, 0) + op2_01_cleared (0, 0) • exPsi₂ (0, 0)) := by
          rw [sub_smul, sub_smul]; abel
      _ = u ^ 2 • (d₁ • exPsi₁ (0, 0) + d₂ • exPsi₂ (0, 0)) -
            u ^ 2 • (exLam₂ • exPsi₁ (0, 0)) := by rw [hu2_lhs, hclr]
      _ = 0 := by rw [hd, sub_self]
  have hzero := (Fintype.linearIndependent_iff.mp linearIndependent_diffOp2_exPsi_zero)
    ![u ^ 2 • d₁ - op2_00_cleared (0, 0), u ^ 2 • d₂ - op2_01_cleared (0, 0)] (by
      simpa [Fin.sum_univ_two] using hlin)
  have hd2_eq : u ^ 2 • d₂ = op2_01_cleared (0, 0) := sub_eq_zero.mp (hzero 1)
  have hc := congrArg (fun D : DiffOp2 (0, 0) ↦ germEval (0, 0) (D.coeff 2 0)) hd2_eq
  rw [DiffOp2.coeff_smul_germ, op2_01_cleared_def, coeff_mkOrder2DiffOp_two_zero, map_mul,
    map_pow, hu_eval, zero_pow (by norm_num), zero_mul, germEval_smul, map_mul, germEval_expGerm,
    germEval_expGerm] at hc
  simp only [mul_zero, add_zero, Complex.exp_zero, mul_one] at hc
  norm_num at hc

/-- **Disproof of literal Lemma 2** (`main.tex:689–714`): Lemma 2 without `germEval p₀ det ≠ 0`
is false even when all standing hypotheses of Sections 2.2–3.1 (including `A ≠ 0`, `Λ ≠ 0`,
`ℂ`-linear independence of `(f, f₁, f₂)`, `{f = 0} ∩ {f₁ = 0} ⊆ {[P₁], [P₂]}`, `f₂(Pᵢ) ≠ 0`,
`hᵢ(Pⱼ) ≠ 0`, and `det ≠ 0` in `AnalyticGerm2 p₀`) hold. -/
theorem literal_lemma2_disproof :
    ¬ ∀ {v₁ v₂ : Fin 2 → ℂ} (_hp : v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0 ≠ 0)
      {f f₁ f₂ : Bihomogeneous ℂ 1 1} {A : ℂ} (_hA : A ≠ 0)
      (hf1 : SatisfiesGluingId1 v₁ v₂ f A) (hf0 : f.1 ≠ 0)
      (_hf_nz : ∃ t₁ t₂ : ℂ, MvPolynomial.eval ![t₁, t₂, v₂ 0, v₂ 1] f.1 ≠ 0)
      {Λ c₁ c₂ : ℂ} (_hΛ : Λ ≠ 0) (_hc : c₁ ≠ c₂)
      (hf₁_eq4 : SatisfiesSectionEq4 v₁ v₂ f A f₁ c₁)
      (hf₂_eq4 : SatisfiesSectionEq4 v₁ v₂ f A f₂ c₂)
      (_hlinF : LinearIndependent ℂ ![f, f₁, f₂])
      (P₁ P₂ : Fin 4 → ℂ)
      (_hP₁ : (P₁ 0 ≠ 0 ∨ P₁ 1 ≠ 0) ∧ (P₁ 2 ≠ 0 ∨ P₁ 3 ≠ 0))
      (_hP₂ : (P₂ 0 ≠ 0 ∨ P₂ 1 ≠ 0) ∧ (P₂ 2 ≠ 0 ∨ P₂ 3 ≠ 0))
      (_hfP₁ : MvPolynomial.eval P₁ f.1 = 0) (_hfP₂ : MvPolynomial.eval P₂ f.1 = 0)
      (_hf₁P₁ : MvPolynomial.eval P₁ f₁.1 = 0) (_hf₁P₂ : MvPolynomial.eval P₂ f₁.1 = 0)
      (_hf₂P₁ : MvPolynomial.eval P₁ f₂.1 ≠ 0) (_hf₂P₂ : MvPolynomial.eval P₂ f₂.1 ≠ 0)
      (_hInter : ∀ t : Fin 4 → ℂ, (t 0 ≠ 0 ∨ t 1 ≠ 0) → (t 2 ≠ 0 ∨ t 3 ≠ 0) →
        MvPolynomial.eval t f.1 = 0 → MvPolynomial.eval t f₁.1 = 0 →
        (t 0 * P₁ 1 = t 1 * P₁ 0 ∧ t 2 * P₁ 3 = t 3 * P₁ 2) ∨
          (t 0 * P₂ 1 = t 1 * P₂ 0 ∧ t 2 * P₂ 3 = t 3 * P₂ 2))
      (p₀ : ℂ × ℂ) (h₁ h₂ : Bihomogeneous (AnalyticGerm2 p₀) 1 1)
      (_hh₁ : SatisfiesGluingId5Num v₁ v₂ A Λ c₁ c₂ p₀ 1 h₁)
      (_hh₂ : SatisfiesGluingId5Num v₁ v₂ A Λ c₁ c₂ p₀ 1 h₂)
      (_hh₁P₁ : MvPolynomial.eval (fun i ↦ algebraMap ℂ _ (P₁ i)) h₁.1 ≠ 0)
      (_hh₁P₂ : MvPolynomial.eval (fun i ↦ algebraMap ℂ _ (P₂ i)) h₁.1 ≠ 0)
      (_hh₂P₁ : MvPolynomial.eval (fun i ↦ algebraMap ℂ _ (P₁ i)) h₂.1 ≠ 0)
      (_hh₂P₂ : MvPolynomial.eval (fun i ↦ algebraMap ℂ _ (P₂ i)) h₂.1 ≠ 0)
      (_hdet : MvPolynomial.eval (fun i ↦ algebraMap ℂ _ (P₁ i)) h₁.1 *
          MvPolynomial.eval (fun i ↦ algebraMap ℂ _ (P₂ i)) h₂.1 -
        MvPolynomial.eval (fun i ↦ algebraMap ℂ _ (P₂ i)) h₁.1 *
          MvPolynomial.eval (fun i ↦ algebraMap ℂ _ (P₁ i)) h₂.1 ≠ 0),
      baModule v₁ v₂ f f₁ f₂ hf1 hf0 Λ c₁ c₂ hf₁_eq4 hf₂_eq4 p₀ =
        Submodule.span (DiffOp2 p₀)
          {mkBA (f₁ := f₁) (f₂ := f₂) hf0 1 h₁,
           mkBA (f₁ := f₁) (f₂ := f₂) hf0 1 h₂} := by
  intro H
  obtain ⟨hh11, hh12, hh21, hh22⟩ := eval_exH_exP_origin_ne_zero
  have heq := H stdVec1_stdVec2_det one_ne_zero satisfiesGluingId1_exF exF_ne_zero hf_nz_exF
    one_ne_zero (by norm_num : (1 : ℂ) ≠ -1) satisfiesSectionEq4_exF₁ satisfiesSectionEq4_exF₂
    linearIndependent_exF_exF₁_exF₂ exP₁ exP₂ exP₁_valid exP₂_valid eval_exF_exP₁ eval_exF_exP₂
    eval_exF₁_exP₁ eval_exF₁_exP₂ eval_exF₂_exP₁_ne_zero eval_exF₂_exP₂_ne_zero inter_exF_exF₁
    (0, 0) (exH₁ (0, 0)) (exH₂ (0, 0)) (satisfiesGluingId5Num_exH₁ (0, 0))
    (satisfiesGluingId5Num_exH₂ (0, 0)) hh11 hh12 hh21 hh22
    (by simpa only [← exDet_def] using exDet_ne_zero (0, 0))
  rw [← exPsi₁_def, ← exPsi₂_def] at heq
  exact exLam₂_smul_exPsi₁_not_mem_span_zero.2
    (heq ▸ exLam₂_smul_exPsi₁_not_mem_span_zero.1)

/-- **Disproof of literal Theorem 2** (`main.tex:584–592`): without `germEval p₀ det ≠ 0`, elements
of `M` need not be representable as `d₁ • ψ₁ + d₂ • ψ₂` over `DiffOp2 p₀`, even when `ψ₁, ψ₂`
are linearly independent over `DiffOp2 p₀` and all standing hypotheses of §§2.2–3.1 hold. -/
theorem literal_theorem2_disproof :
    ¬ ∀ {v₁ v₂ : Fin 2 → ℂ} (_hp : v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0 ≠ 0)
      {f f₁ f₂ : Bihomogeneous ℂ 1 1} {A : ℂ} (_hA : A ≠ 0)
      (hf1 : SatisfiesGluingId1 v₁ v₂ f A) (hf0 : f.1 ≠ 0)
      (_hf_nz : ∃ t₁ t₂ : ℂ, MvPolynomial.eval ![t₁, t₂, v₂ 0, v₂ 1] f.1 ≠ 0)
      {Λ c₁ c₂ : ℂ} (_hΛ : Λ ≠ 0) (_hc : c₁ ≠ c₂)
      (hf₁_eq4 : SatisfiesSectionEq4 v₁ v₂ f A f₁ c₁)
      (hf₂_eq4 : SatisfiesSectionEq4 v₁ v₂ f A f₂ c₂)
      (_hlinF : LinearIndependent ℂ ![f, f₁, f₂])
      (P₁ P₂ : Fin 4 → ℂ)
      (_hP₁ : (P₁ 0 ≠ 0 ∨ P₁ 1 ≠ 0) ∧ (P₁ 2 ≠ 0 ∨ P₁ 3 ≠ 0))
      (_hP₂ : (P₂ 0 ≠ 0 ∨ P₂ 1 ≠ 0) ∧ (P₂ 2 ≠ 0 ∨ P₂ 3 ≠ 0))
      (_hfP₁ : MvPolynomial.eval P₁ f.1 = 0) (_hfP₂ : MvPolynomial.eval P₂ f.1 = 0)
      (_hf₁P₁ : MvPolynomial.eval P₁ f₁.1 = 0) (_hf₁P₂ : MvPolynomial.eval P₂ f₁.1 = 0)
      (_hf₂P₁ : MvPolynomial.eval P₁ f₂.1 ≠ 0) (_hf₂P₂ : MvPolynomial.eval P₂ f₂.1 ≠ 0)
      (_hInter : ∀ t : Fin 4 → ℂ, (t 0 ≠ 0 ∨ t 1 ≠ 0) → (t 2 ≠ 0 ∨ t 3 ≠ 0) →
        MvPolynomial.eval t f.1 = 0 → MvPolynomial.eval t f₁.1 = 0 →
        (t 0 * P₁ 1 = t 1 * P₁ 0 ∧ t 2 * P₁ 3 = t 3 * P₁ 2) ∨
          (t 0 * P₂ 1 = t 1 * P₂ 0 ∧ t 2 * P₂ 3 = t 3 * P₂ 2))
      (p₀ : ℂ × ℂ) (h₁ h₂ : Bihomogeneous (AnalyticGerm2 p₀) 1 1)
      (_hh₁ : SatisfiesGluingId5Num v₁ v₂ A Λ c₁ c₂ p₀ 1 h₁)
      (_hh₂ : SatisfiesGluingId5Num v₁ v₂ A Λ c₁ c₂ p₀ 1 h₂)
      (_hdet : MvPolynomial.eval (fun i ↦ algebraMap ℂ _ (P₁ i)) h₁.1 *
          MvPolynomial.eval (fun i ↦ algebraMap ℂ _ (P₂ i)) h₂.1 -
        MvPolynomial.eval (fun i ↦ algebraMap ℂ _ (P₂ i)) h₁.1 *
          MvPolynomial.eval (fun i ↦ algebraMap ℂ _ (P₁ i)) h₂.1 ≠ 0)
      {φ : BakerAkhiezerAmbient p₀ f f₁ f₂ hf0}
      (_hφ : φ ∈ baModule v₁ v₂ f f₁ f₂ hf1 hf0 Λ c₁ c₂ hf₁_eq4 hf₂_eq4 p₀),
      ∃! d : DiffOp2 p₀ × DiffOp2 p₀,
        d.1 • mkBA (f₁ := f₁) (f₂ := f₂) hf0 1 h₁ +
          d.2 • mkBA (f₁ := f₁) (f₂ := f₂) hf0 1 h₂ = φ := by
  intro H
  obtain ⟨⟨d₁, d₂⟩, hd, _⟩ := H stdVec1_stdVec2_det one_ne_zero satisfiesGluingId1_exF
    exF_ne_zero hf_nz_exF one_ne_zero (by norm_num : (1 : ℂ) ≠ -1) satisfiesSectionEq4_exF₁
    satisfiesSectionEq4_exF₂ linearIndependent_exF_exF₁_exF₂ exP₁ exP₂ exP₁_valid exP₂_valid
    eval_exF_exP₁ eval_exF_exP₂ eval_exF₁_exP₁ eval_exF₁_exP₂ eval_exF₂_exP₁_ne_zero
    eval_exF₂_exP₂_ne_zero inter_exF_exF₁ (0, 0) (exH₁ (0, 0)) (exH₂ (0, 0))
    (satisfiesGluingId5Num_exH₁ (0, 0)) (satisfiesGluingId5Num_exH₂ (0, 0))
    (by simpa only [← exDet_def] using exDet_ne_zero (0, 0))
    exLam₂_smul_exPsi₁_not_mem_span_zero.1
  rw [← exPsi₁_def, ← exPsi₂_def] at hd
  exact exLam₂_smul_exPsi₁_not_mem_span_zero.2
    (Submodule.mem_span_pair.mpr ⟨d₁, d₂, hd⟩)

/-! ### Errata 2–4: Disproofs of Literal Section 3.2 Operator Formulas -/

/-- Literal printed formula for `D(λ₂)` in `main.tex:787–806` (with denominator `8` at line 805
instead of `4` in the `(∂_x + ∂_y)` term of `[D(λ₂)]₂₂`). -/
def paperOp2 (p₀ : ℂ × ℂ) (hxy : Complex.exp p₀.1 ≠ Complex.exp p₀.2) : MatrixDiffOp2 p₀ :=
  let X := expGerm p₀ 1 0
  let Y := expGerm p₀ 0 1
  let w := invExpDiff p₀ hxy
  !![exOp₂ p₀ hxy 0 0, exOp₂ p₀ hxy 0 1;
     exOp₂ p₀ hxy 1 0,
     mkOrder2DiffOp p₀ (-(1 / 8 : ℂ) • (X * w)) (algebraMap ℂ _ (-1 / 4))
       (-(1 / 8 : ℂ) • ((X - (2 : ℂ) • Y) * w))
       ((1 / 8 : ℂ) • (Y * ((2 : ℂ) • X + Y) * w ^ 2))
       ((1 / 8 : ℂ) • (Y * ((2 : ℂ) • X + Y) * w ^ 2)) 0]

theorem paperOp2_one_one (p₀ : ℂ × ℂ) (hxy : Complex.exp p₀.1 ≠ Complex.exp p₀.2) :
    paperOp2 p₀ hxy 1 1 =
      mkOrder2DiffOp p₀ (-(1 / 8 : ℂ) • (expGerm p₀ 1 0 * invExpDiff p₀ hxy))
        (algebraMap ℂ (AnalyticGerm2 p₀) (-1 / 4))
        (-(1 / 8 : ℂ) • ((expGerm p₀ 1 0 - (2 : ℂ) • expGerm p₀ 0 1) * invExpDiff p₀ hxy))
        ((1 / 8 : ℂ) • (expGerm p₀ 0 1 * ((2 : ℂ) • expGerm p₀ 1 0 + expGerm p₀ 0 1) *
          invExpDiff p₀ hxy ^ 2))
        ((1 / 8 : ℂ) • (expGerm p₀ 0 1 * ((2 : ℂ) • expGerm p₀ 1 0 + expGerm p₀ 0 1) *
          invExpDiff p₀ hxy ^ 2)) 0 :=
  (rfl)

/-- Literal printed formula for `D(λ₃)` in `main.tex:810–827` (with `+` and `(∂_x - ∂_y)^2` in
`[D(λ₃)]₁₂` at line 814 instead of `-` and `(∂_x + ∂_y)^2`). -/
def paperOp3 (p₀ : ℂ × ℂ) (hxy : Complex.exp p₀.1 ≠ Complex.exp p₀.2) : MatrixDiffOp2 p₀ :=
  let X := expGerm p₀ 1 0
  let Y := expGerm p₀ 0 1
  let w := invExpDiff p₀ hxy
  !![exOp₃ p₀ hxy 0 0,
     mkOrder2DiffOp p₀ ((1 / 8 : ℂ) • (X * Y * w ^ 2)) (-(1 / 4 : ℂ) • (X * Y * w ^ 2))
       ((1 / 8 : ℂ) • (X * Y * w ^ 2)) 0 0 0;
     exOp₃ p₀ hxy 1 0, exOp₃ p₀ hxy 1 1]

theorem paperOp3_zero_one (p₀ : ℂ × ℂ) (hxy : Complex.exp p₀.1 ≠ Complex.exp p₀.2) :
    paperOp3 p₀ hxy 0 1 =
      mkOrder2DiffOp p₀ ((1 / 8 : ℂ) • (expGerm p₀ 1 0 * expGerm p₀ 0 1 * invExpDiff p₀ hxy ^ 2))
        (-(1 / 4 : ℂ) • (expGerm p₀ 1 0 * expGerm p₀ 0 1 * invExpDiff p₀ hxy ^ 2))
        ((1 / 8 : ℂ) • (expGerm p₀ 1 0 * expGerm p₀ 0 1 * invExpDiff p₀ hxy ^ 2)) 0 0 0 :=
  (rfl)

/-- Literal printed formula for `D(λ₄)` in `main.tex:831–856` (with denominator `e^x - e^y`
instead of `e^y - e^x` in the `∂_y` coefficient of `[D(λ₄)]₂₁` at line 845). -/
def paperOp4 (p₀ : ℂ × ℂ) (hxy : Complex.exp p₀.1 ≠ Complex.exp p₀.2) : MatrixDiffOp2 p₀ :=
  let X := expGerm p₀ 1 0
  let Y := expGerm p₀ 0 1
  let w := invExpDiff p₀ hxy
  !![exOp₄ p₀ hxy 0 0, exOp₄ p₀ hxy 0 1;
     mkOrder2DiffOp p₀ (expGerm p₀ (-1) 1 - expGerm p₀ 1 (-1) - 2) 4
       (expGerm p₀ 1 (-1) - expGerm p₀ (-1) 1 - 2)
       (((5 : ℂ) • X + expGerm p₀ 2 (-1) + (9 : ℂ) • Y - (3 : ℂ) • expGerm p₀ (-1) 2) * w)
       (((9 : ℂ) • X - (3 : ℂ) • expGerm p₀ 2 (-1) + (5 : ℂ) • Y + expGerm p₀ (-1) 2) * w)
       ((2 : ℂ) • (expGerm p₀ (-1) (-1) * (expGerm p₀ 4 0 + expGerm p₀ 0 4 -
         (6 : ℂ) • expGerm p₀ 2 2 - (4 : ℂ) • expGerm p₀ 3 1 -
         (4 : ℂ) • expGerm p₀ 1 3) * w ^ 2)),
     exOp₄ p₀ hxy 1 1]

theorem paperOp4_one_zero (p₀ : ℂ × ℂ) (hxy : Complex.exp p₀.1 ≠ Complex.exp p₀.2) :
    paperOp4 p₀ hxy 1 0 =
      mkOrder2DiffOp p₀ (expGerm p₀ (-1) 1 - expGerm p₀ 1 (-1) - 2) 4
        (expGerm p₀ 1 (-1) - expGerm p₀ (-1) 1 - 2)
        (((5 : ℂ) • expGerm p₀ 1 0 + expGerm p₀ 2 (-1) + (9 : ℂ) • expGerm p₀ 0 1 -
          (3 : ℂ) • expGerm p₀ (-1) 2) * invExpDiff p₀ hxy)
        (((9 : ℂ) • expGerm p₀ 1 0 - (3 : ℂ) • expGerm p₀ 2 (-1) +
          (5 : ℂ) • expGerm p₀ 0 1 + expGerm p₀ (-1) 2) * invExpDiff p₀ hxy)
        ((2 : ℂ) • (expGerm p₀ (-1) (-1) * (expGerm p₀ 4 0 + expGerm p₀ 0 4 -
          (6 : ℂ) • expGerm p₀ 2 2 - (4 : ℂ) • expGerm p₀ 3 1 -
          (4 : ℂ) • expGerm p₀ 1 3) * invExpDiff p₀ hxy ^ 2)) :=
  (rfl)

/-- Separation condition `exp (log 2) ≠ exp 0` at the non-degenerate base point `(log 2, 0)`. -/
theorem log2_exp_ne :
    Complex.exp (Complex.log 2) ≠ Complex.exp (0 : ℂ) := by
  rw [Complex.exp_log (by norm_num), Complex.exp_zero]
  norm_num

/-- **Disproof of literal `[D(λ₂)]₂₂` (`main.tex:805`)**: at `p₀ = (Complex.log 2, 0)`,
`paperOp2` fails the eigenvalue equation `M *ᵥ ![exPsi₁, exPsi₂] = exLam₂ • ![exPsi₁, exPsi₂]`. -/
theorem paperOp2_ne_eigen_at_log2 :
    let p₀ : ℂ × ℂ := (Complex.log 2, 0)
    matrixRingOpMulVec (paperOp2 p₀ log2_exp_ne) ![exPsi₁ p₀, exPsi₂ p₀] ≠
      fun i ↦ exLam₂ • ![exPsi₁ p₀, exPsi₂ p₀] i := by
  intro p₀ hmv
  have huniq : paperOp2 p₀ log2_exp_ne = exOp₂ p₀ log2_exp_ne := by
    rw [exOp₂_eq_exBaEigenOpAlgHom p₀ log2_exp_ne]
    exact exBaEigenOpAlgHom_unique p₀ log2_exp_ne exLam₂ _ hmv
  have hc := congrArg
    (fun M : MatrixDiffOp2 p₀ ↦ germEval p₀ ((M 1 1).coeff 1 0)) huniq
  rw [paperOp2_one_one, exOp₂_one_one, coeff_mkOrder2DiffOp_one_zero,
    coeff_mkOrder2DiffOp_one_zero] at hc
  simp only [germEval_smul, map_mul, map_add, map_pow, germEval_invExpDiff, germEval_expGerm] at hc
  dsimp only [p₀] at hc
  simp only [mul_zero, add_zero, one_mul, Complex.exp_log (by norm_num : (2 : ℂ) ≠ 0),
    Complex.exp_zero] at hc
  norm_num at hc

/-- **Disproof of literal `[D(λ₃)]₁₂` (`main.tex:814`)**: at `p₀ = (Complex.log 2, 0)`,
`paperOp3` fails the eigenvalue equation `M *ᵥ ![exPsi₁, exPsi₂] = exLam₃ • ![exPsi₁, exPsi₂]`. -/
theorem paperOp3_ne_eigen_at_log2 :
    let p₀ : ℂ × ℂ := (Complex.log 2, 0)
    matrixRingOpMulVec (paperOp3 p₀ log2_exp_ne) ![exPsi₁ p₀, exPsi₂ p₀] ≠
      fun i ↦ exLam₃ • ![exPsi₁ p₀, exPsi₂ p₀] i := by
  intro p₀ hmv
  have huniq : paperOp3 p₀ log2_exp_ne = exOp₃ p₀ log2_exp_ne := by
    rw [exOp₃_eq_exBaEigenOpAlgHom p₀ log2_exp_ne]
    exact exBaEigenOpAlgHom_unique p₀ log2_exp_ne exLam₃ _ hmv
  have hc := congrArg
    (fun M : MatrixDiffOp2 p₀ ↦ germEval p₀ ((M 0 1).coeff 2 0)) huniq
  rw [paperOp3_zero_one, exOp₃_zero_one, coeff_mkOrder2DiffOp_two_zero,
    coeff_mkOrder2DiffOp_two_zero] at hc
  simp only [germEval_smul, map_mul, map_pow, germEval_invExpDiff, germEval_expGerm] at hc
  dsimp only [p₀] at hc
  simp only [mul_zero, add_zero, one_mul, Complex.exp_log (by norm_num : (2 : ℂ) ≠ 0),
    Complex.exp_zero] at hc
  norm_num at hc

/-- **Disproof of literal `[D(λ₄)]₂₁` (`main.tex:845`)**: at `p₀ = (Complex.log 2, 0)`,
`paperOp4` fails the eigenvalue equation `M *ᵥ ![exPsi₁, exPsi₂] = exLam₄ • ![exPsi₁, exPsi₂]`. -/
theorem paperOp4_ne_eigen_at_log2 :
    let p₀ : ℂ × ℂ := (Complex.log 2, 0)
    matrixRingOpMulVec (paperOp4 p₀ log2_exp_ne) ![exPsi₁ p₀, exPsi₂ p₀] ≠
      fun i ↦ exLam₄ • ![exPsi₁ p₀, exPsi₂ p₀] i := by
  intro p₀ hmv
  have huniq : paperOp4 p₀ log2_exp_ne = exOp₄ p₀ log2_exp_ne := by
    rw [exOp₄_eq_exBaEigenOpAlgHom p₀ log2_exp_ne]
    exact exBaEigenOpAlgHom_unique p₀ log2_exp_ne exLam₄ _ hmv
  have hc := congrArg
    (fun M : MatrixDiffOp2 p₀ ↦ germEval p₀ ((M 1 0).coeff 0 1)) huniq
  rw [paperOp4_one_zero, exOp₄_one_zero, coeff_mkOrder2DiffOp_zero_one,
    coeff_mkOrder2DiffOp_zero_one] at hc
  have hexp2m1 : Complex.exp (2 * Complex.log 2) = 4 := by
    rw [show (2 : ℂ) * Complex.log 2 = Complex.log 2 + Complex.log 2 by ring,
      Complex.exp_add, Complex.exp_log (by norm_num : (2 : ℂ) ≠ 0)]
    norm_num
  have hexpm12 : Complex.exp ((-1 : ℂ) * Complex.log 2) = 1 / 2 := by
    rw [neg_one_mul, Complex.exp_neg,
      Complex.exp_log (by norm_num : (2 : ℂ) ≠ 0)]
    norm_num
  simp only [map_neg, map_mul, map_sub, map_add, germEval_smul, germEval_invExpDiff,
    germEval_expGerm] at hc
  dsimp only [p₀] at hc
  simp only [mul_zero, zero_mul, add_zero, one_mul,
    Complex.exp_log (by norm_num : (2 : ℂ) ≠ 0), Complex.exp_zero] at hc
  rw [hexp2m1, hexpm12] at hc
  norm_num at hc

end

end Papers.arxiv_0804_0117
