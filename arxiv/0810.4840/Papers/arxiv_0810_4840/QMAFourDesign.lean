module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dorit Aharonov, Michael Ben-Or, Fernando G.
   S. L. Brandao, Or Sattath, "The Pursuit of Uniqueness: Extending Valiant-Vazirani Theorem to
   the Probabilistic and Quantum Settings", arXiv:0810.4840, https://arxiv.org/abs/0810.4840,
   DOI: https://doi.org/10.22331/q-2022-03-17-668. Original paper copyright (c) 2008 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_0810_4840.QMADesign

import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Approximate `(4, 4)`-Design POVMs and the Ambainis–Emerson Theorem

This module completes Section 7.2 (`unique_qma.tex:1154-1176`) of Aharonov, Ben-Or, Brandao,
and Sattath (`arXiv:0810.4840`), proving:

1. **Ambainis–Emerson approximate `(4, 4)`-design theorem** (`ambainis_emerson_fourDesign_tvd`,
   Theorem `design`, `unique_qma.tex:1157-1163`): for any `ε`-approximate `(4, 4)`-design POVM
   (`0 ≤ ε < 1/3`) on `ℂ^N` (`N ≥ 2`) and any two orthogonal unit states `ψ₁, ψ₂ ∈ ℂ^N`,
   `‖M(ψ₁) - M(ψ₂)‖₁ ≥ √((2 - 6 ε)³ / (24 + 120 ε)) = Ω(1)`.
2. **Distinguishing-event gap** (`distinguishing_event_gap_of_tvd`, `unique_qma.tex:1174`): the
   event `S = { j | p₁ j > p₂ j }` achieves acceptance gap `(1 / 2) ‖p₁ - p₂‖₁`.
3. **Unconditional non-vacuity witness** (`icosahedron_isExactFourDesignPOVM`): the 12 vertices
   of a regular icosahedron on the Bloch sphere form an exact (`ε = 0`) `(4, 4)`-design POVM on
   `ℂ²`.

## Main definitions

- `tensor4Vec`, `tensor4Proj`, `haarState`, `haarTensor4`: fourth tensor-power projectors and
  their Haar average on `(ℂ^N)^{⊗ 4}`.
- `IsApproxFourDesignPOVM`: canonical multiplicative Loewner-order definition of an
  `ε`-approximate `(4, 4)`-design POVM on `ℂ^N`.

## Main results

- `ambainis_emerson_fourDesign_tvd`: `√((2 - 6 ε)³ / (24 + 120 ε)) ≤ ‖M(ψ₁) - M(ψ₂)‖₁`.
- `distinguishing_event_gap_of_tvd`: optimal distinguishing event attains `(1 / 2) ‖p₁ - p₂‖₁`.
- `icosahedron_isExactFourDesignPOVM`: 12-vertex icosahedron witness on `ℂ²` (`ε = 0`).
-/

public section

namespace Papers.arxiv_0810_4840

open Matrix MeasureTheory Finset
open scoped BigOperators InnerProductSpace ComplexOrder

/-! ### Fourth Tensor-Power Projectors and Approximate `(4, 4)`-Design POVMs -/

section FourDesignDefs

/-- Fourth tensor power `|v⟩^{⊗ 4} ∈ (ℂ^N)^{⊗ 4}` indexed by `Fin 4 → Fin N`. -/
def tensor4Vec {N : ℕ} (v : EuclideanSpace ℂ (Fin N)) : (Fin 4 → Fin N) → ℂ :=
  fun idx => ∏ k : Fin 4, v.ofLp (idx k)

/-- Rank-1 fourth tensor-power projector `(|v⟩⟨v|)^{⊗ 4}` on `(ℂ^N)^{⊗ 4}`. -/
def tensor4Proj {N : ℕ} (v : EuclideanSpace ℂ (Fin N)) :
    Matrix (Fin 4 → Fin N) (Fin 4 → Fin N) ℂ :=
  Matrix.vecMulVec (tensor4Vec v) (star (tensor4Vec v))

/-- Conjugate of row `0` of `U ∈ U(N)` as a unit vector in `ℂ^N`, satisfying
`⟪haarState hN U, ψ⟫ = (U *ᵥ ψ) 0`. -/
noncomputable def haarState {N : ℕ} (hN : 0 < N) (U : Matrix.unitaryGroup (Fin N) ℂ) :
    EuclideanSpace ℂ (Fin N) :=
  WithLp.toLp 2 fun i => star ((U : Matrix (Fin N) (Fin N) ℂ) ⟨0, hN⟩ i)

/-- Haar average `∫_{U(N)} (|ψ⟩⟨ψ|)^{⊗ 4} dψ` on `(ℂ^N)^{⊗ 4}`. -/
noncomputable def haarTensor4 (N : ℕ) (hN : 0 < N) :
    Matrix (Fin 4 → Fin N) (Fin 4 → Fin N) ℂ :=
  Matrix.of fun a b =>
    ∫ U : Matrix.unitaryGroup (Fin N) ℂ, tensor4Proj (haarState hN U) a b ∂(unitaryHaar N)

/-- Canonical multiplicative Loewner-order definition of an `ε`-approximate `(4, 4)`-design POVM
on `ℂ^N`: normalized weights `w j ≥ 0` (`∑ w_j = 1`) and unit states `v j ∈ ℂ^N` whose fourth
tensor-power average matches `haarTensor4 N hN` within `(1 ± ε)` against every positive
semidefinite observable `A` on `(ℂ^N)^{⊗ 4}`. -/
structure IsApproxFourDesignPOVM {ι : Type*} [Fintype ι] (N : ℕ) (hN : 0 < N)
    (ε : ℝ) (w : ι → ℝ) (v : ι → EuclideanSpace ℂ (Fin N)) : Prop where
  /-- Weights are nonnegative. -/
  nonneg : ∀ j, 0 ≤ w j
  /-- Weights sum to `1`. -/
  sum_eq_one : ∑ j, w j = 1
  /-- Design vectors are unit states. -/
  norm_eq_one : ∀ j, ‖v j‖ = 1
  /-- Lower Loewner-order `(1 - ε)` comparison against `haarTensor4`. -/
  lower : ∀ A : Matrix (Fin 4 → Fin N) (Fin 4 → Fin N) ℂ, A.PosSemidef →
    (1 - ε) * (Matrix.trace (haarTensor4 N hN * A)).re ≤
      ∑ j, w j * (Matrix.trace (tensor4Proj (v j) * A)).re
  /-- Upper Loewner-order `(1 + ε)` comparison against `haarTensor4`. -/
  upper : ∀ A : Matrix (Fin 4 → Fin N) (Fin 4 → Fin N) ℂ, A.PosSemidef →
    ∑ j, w j * (Matrix.trace (tensor4Proj (v j) * A)).re ≤
      (1 + ε) * (Matrix.trace (haarTensor4 N hN * A)).re

end FourDesignDefs

/-! ### Trace Identities and the Ambainis–Emerson Theorem -/

section AmbainisEmerson

private theorem continuous_integrable_haar' {E : Type*} [NormedAddCommGroup E]
    {N : ℕ} {f : Matrix.unitaryGroup (Fin N) ℂ → E} (hf : Continuous f) :
    Integrable f (unitaryHaar N) := by
  have : IsProbabilityMeasure (unitaryHaar N) := isProbabilityMeasure_unitaryHaar N
  exact hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

private theorem continuous_uEntry' {N : ℕ} (i j : Fin N) :
    Continuous (fun U : Matrix.unitaryGroup (Fin N) ℂ => (U : Matrix (Fin N) (Fin N) ℂ) i j) :=
  (continuous_apply_apply i j).comp continuous_subtype_val

private def prodVec {N : ℕ} (f : Fin 4 → EuclideanSpace ℂ (Fin N)) : (Fin 4 → Fin N) → ℂ :=
  fun idx => ∏ k : Fin 4, (f k).ofLp (idx k)

private def prodProj {N : ℕ} (f : Fin 4 → EuclideanSpace ℂ (Fin N)) :
    Matrix (Fin 4 → Fin N) (Fin 4 → Fin N) ℂ :=
  Matrix.vecMulVec (prodVec f) (star (prodVec f))

private theorem posSemidef_prodProj {N : ℕ} (f : Fin 4 → EuclideanSpace ℂ (Fin N)) :
    (prodProj f).PosSemidef :=
  Matrix.posSemidef_vecMulVec_self_star (prodVec f)

private theorem trace_tensor4Proj_mul_vecMulVec {N : ℕ} (v : EuclideanSpace ℂ (Fin N))
    (u : (Fin 4 → Fin N) → ℂ) :
    Matrix.trace (tensor4Proj v * Matrix.vecMulVec u (star u)) =
      ((‖∑ b : Fin 4 → Fin N, star (tensor4Vec v b) * u b‖ ^ 2 : ℝ) : ℂ) := by
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, tensor4Proj, Matrix.vecMulVec_apply,
    Pi.star_apply]
  have hfactor : (∑ a : Fin 4 → Fin N, ∑ b : Fin 4 → Fin N,
      tensor4Vec v a * star (tensor4Vec v b) * (u b * star (u a))) =
      (∑ b : Fin 4 → Fin N, star (tensor4Vec v b) * u b) *
      star (∑ a : Fin 4 → Fin N, star (tensor4Vec v a) * u a) := by
    rw [star_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [star_mul', star_star]
    ring
  rw [hfactor, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private theorem re_trace_tensor4Proj_mul_prodProj {N : ℕ} (v : EuclideanSpace ℂ (Fin N))
    (f : Fin 4 → EuclideanSpace ℂ (Fin N)) :
    (Matrix.trace (tensor4Proj v * prodProj f)).re =
      ∏ k : Fin 4, ‖inner ℂ v (f k)‖ ^ 2 := by
  rw [prodProj, trace_tensor4Proj_mul_vecMulVec, Complex.ofReal_re]
  have hsum : ∑ b : Fin 4 → Fin N, star (tensor4Vec v b) * prodVec f b =
      ∏ k : Fin 4, inner ℂ v (f k) := by
    calc ∑ b : Fin 4 → Fin N, star (tensor4Vec v b) * prodVec f b
        = ∑ b : Fin 4 → Fin N, ∏ k : Fin 4, (star (v.ofLp (b k)) * (f k).ofLp (b k)) := by
          refine Finset.sum_congr rfl fun b _ => ?_
          simp only [tensor4Vec, prodVec, star_prod, Finset.prod_mul_distrib]
      _ = ∏ k : Fin 4, ∑ i : Fin N, (star (v.ofLp i) * (f k).ofLp i) :=
          (Fintype.prod_sum (fun k i => star (v.ofLp i) * (f k).ofLp i)).symm
      _ = ∏ k : Fin 4, inner ℂ v (f k) := by
          refine Finset.prod_congr rfl fun k _ => ?_
          rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
          refine Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [hsum, norm_prod, Finset.prod_pow]

private theorem continuous_tensor4Proj_haarState {N : ℕ} (hN : 0 < N)
    (a b : Fin 4 → Fin N) :
    Continuous (fun U : Matrix.unitaryGroup (Fin N) ℂ => tensor4Proj (haarState hN U) a b) := by
  have h1 : Continuous (fun U : Matrix.unitaryGroup (Fin N) ℂ =>
      ∏ k : Fin 4, star ((U : Matrix (Fin N) (Fin N) ℂ) ⟨0, hN⟩ (a k))) :=
    continuous_finsetProd _ fun k _ => (continuous_uEntry' ⟨0, hN⟩ (a k)).star
  have h2 : Continuous (fun U : Matrix.unitaryGroup (Fin N) ℂ =>
      ∏ k : Fin 4, (U : Matrix (Fin N) (Fin N) ℂ) ⟨0, hN⟩ (b k)) :=
    continuous_finsetProd _ fun k _ => continuous_uEntry' ⟨0, hN⟩ (b k)
  have h12 : Continuous (fun U : Matrix.unitaryGroup (Fin N) ℂ =>
      (∏ k : Fin 4, star ((U : Matrix (Fin N) (Fin N) ℂ) ⟨0, hN⟩ (a k))) *
      (∏ k : Fin 4, (U : Matrix (Fin N) (Fin N) ℂ) ⟨0, hN⟩ (b k))) :=
    Continuous.mul h1 h2
  simpa only [tensor4Proj, Matrix.vecMulVec_apply, tensor4Vec, Pi.star_apply, haarState,
    star_prod, star_star] using h12

private theorem re_trace_haarTensor4_mul {N : ℕ} (hN : 0 < N)
    (A : Matrix (Fin 4 → Fin N) (Fin 4 → Fin N) ℂ) :
    (Matrix.trace (haarTensor4 N hN * A)).re =
      ∫ U : Matrix.unitaryGroup (Fin N) ℂ,
        (Matrix.trace (tensor4Proj (haarState hN U) * A)).re ∂(unitaryHaar N) := by
  have hC : Matrix.trace (haarTensor4 N hN * A) =
      ∫ U : Matrix.unitaryGroup (Fin N) ℂ,
        Matrix.trace (tensor4Proj (haarState hN U) * A) ∂(unitaryHaar N) := by
    rw [Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.mul_apply, haarTensor4, Matrix.of_apply]
    have h1 (a b : Fin 4 → Fin N) :
        (∫ U : Matrix.unitaryGroup (Fin N) ℂ,
          tensor4Proj (haarState hN U) a b ∂(unitaryHaar N)) * A b a =
        ∫ U : Matrix.unitaryGroup (Fin N) ℂ,
          tensor4Proj (haarState hN U) a b * A b a ∂(unitaryHaar N) :=
      (integral_mul_const _ _).symm
    simp_rw [h1]
    have hint (a b : Fin 4 → Fin N) :
        Integrable (fun U : Matrix.unitaryGroup (Fin N) ℂ =>
          tensor4Proj (haarState hN U) a b * A b a) (unitaryHaar N) :=
      continuous_integrable_haar' ((continuous_tensor4Proj_haarState hN a b).mul continuous_const)
    have hinner_sum (a : Fin 4 → Fin N) :
        (∑ b : Fin 4 → Fin N,
          ∫ U : Matrix.unitaryGroup (Fin N) ℂ,
            tensor4Proj (haarState hN U) a b * A b a ∂(unitaryHaar N)) =
        ∫ U : Matrix.unitaryGroup (Fin N) ℂ,
          (∑ b : Fin 4 → Fin N, tensor4Proj (haarState hN U) a b * A b a) ∂(unitaryHaar N) :=
      (integral_finsetSum _ fun b _ => hint a b).symm
    simp_rw [hinner_sum]
    rw [← integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hint a b]
    refine integral_congr_ae (ae_of_all _ fun U => ?_)
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  -- Directly commute `Complex.reCLM` with the Bochner integral.
  have htr_int : Integrable (fun U : Matrix.unitaryGroup (Fin N) ℂ =>
      Matrix.trace (tensor4Proj (haarState hN U) * A)) (unitaryHaar N) := by
    refine continuous_integrable_haar' ?_
    have hcont : Continuous (fun U : Matrix.unitaryGroup (Fin N) ℂ =>
        ∑ a : Fin 4 → Fin N, ∑ b : Fin 4 → Fin N,
          tensor4Proj (haarState hN U) a b * A b a) :=
      continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
        (continuous_tensor4Proj_haarState hN a b).mul continuous_const
    simpa only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply] using hcont
  rw [hC]
  exact (Complex.reCLM.integral_comp_comm htr_int).symm

private theorem inner_haarState {N : ℕ} (hN : 0 < N) (U : Matrix.unitaryGroup (Fin N) ℂ)
    (ψ : EuclideanSpace ℂ (Fin N)) :
    inner ℂ (haarState hN U) ψ = ((U : Matrix (Fin N) (Fin N) ℂ).mulVec ψ.ofLp) ⟨0, hN⟩ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [haarState, Pi.star_apply, star_star]
  ring

private noncomputable def stdBasisVec {N : ℕ} (i : Fin N) : EuclideanSpace ℂ (Fin N) :=
  WithLp.toLp 2 fun j => if j = i then 1 else 0

private theorem inner_stdBasisVec {N : ℕ} (v : EuclideanSpace ℂ (Fin N)) (i : Fin N) :
    inner ℂ v (stdBasisVec i) = star (v.ofLp i) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  rw [Finset.sum_eq_single i]
  · simp [stdBasisVec]
  · intro j _ hji; simp [stdBasisVec, hji]
  · intro h; exact (h (Finset.mem_univ _)).elim

private noncomputable def pair2Obs {N : ℕ} (u₀ u₁ : EuclideanSpace ℂ (Fin N)) :
    Matrix (Fin 4 → Fin N) (Fin 4 → Fin N) ℂ :=
  ∑ i₁ : Fin N, ∑ i₂ : Fin N, prodProj ![u₀, u₁, stdBasisVec i₁, stdBasisVec i₂]

private theorem posSemidef_pair2Obs {N : ℕ} (u₀ u₁ : EuclideanSpace ℂ (Fin N)) :
    (pair2Obs u₀ u₁).PosSemidef :=
  Matrix.posSemidef_sum _ fun _ _ => Matrix.posSemidef_sum _ fun _ _ => posSemidef_prodProj _

private theorem re_trace_tensor4Proj_mul_pair2Obs {N : ℕ} {v : EuclideanSpace ℂ (Fin N)}
    (hv : ‖v‖ = 1) (u₀ u₁ : EuclideanSpace ℂ (Fin N)) :
    (Matrix.trace (tensor4Proj v * pair2Obs u₀ u₁)).re =
      ‖inner ℂ v u₀‖ ^ 2 * ‖inner ℂ v u₁‖ ^ 2 := by
  unfold pair2Obs
  simp only [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum, re_trace_tensor4Proj_mul_prodProj]
  have hsum_norm : ∑ i : Fin N, ‖v.ofLp i‖ ^ 2 = 1 := by
    rw [← EuclideanSpace.norm_sq_eq, hv, one_pow]
  have hprod (i₁ i₂ : Fin N) :
      (∏ k : Fin 4, ‖inner ℂ v (![u₀, u₁, stdBasisVec i₁, stdBasisVec i₂] k)‖ ^ 2) =
        (‖inner ℂ v u₀‖ ^ 2 * ‖inner ℂ v u₁‖ ^ 2) * (‖v.ofLp i₁‖ ^ 2 * ‖v.ofLp i₂‖ ^ 2) := by
    rw [Fin.prod_univ_four]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, inner_stdBasisVec,
      norm_star]
    ring
  simp_rw [hprod, ← Finset.mul_sum, hsum_norm, mul_one]
  rw [hsum_norm, mul_one]

private theorem norm_haarState {N : ℕ} (hN : 0 < N) (U : Matrix.unitaryGroup (Fin N) ℂ) :
    ‖haarState hN U‖ = 1 := by
  have hsq : ‖haarState hN U‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [haarState, norm_star]
    exact sum_row_norm_sq U ⟨0, hN⟩
  nlinarith [norm_nonneg (haarState hN U)]

/-- Finite-sum two-step Cauchy–Schwarz moment inequality:
`(∑ w_j f_j²)³ ≤ (∑ w_j |f_j|)² * (∑ w_j f_j⁴)`. -/
private theorem sum_sq_cube_le_sq_abs_mul_pow_four {ι : Type*} [Fintype ι]
    (w f : ι → ℝ) (hw : ∀ j, 0 ≤ w j) :
    (∑ j, w j * f j ^ 2) ^ 3 ≤ (∑ j, w j * |f j|) ^ 2 * (∑ j, w j * f j ^ 4) := by
  have hcs (g h : ι → ℝ) :
      (∑ j, w j * (g j * h j)) ^ 2 ≤ (∑ j, w j * g j ^ 2) * (∑ j, w j * h j ^ 2) := by
    have hquad (t : ℝ) : 0 ≤ t ^ 2 * (∑ j, w j * g j ^ 2) -
        2 * t * (∑ j, w j * (g j * h j)) + (∑ j, w j * h j ^ 2) := by
      have hnn : 0 ≤ ∑ j, w j * (t * g j - h j) ^ 2 :=
        Finset.sum_nonneg fun j _ => mul_nonneg (hw j) (sq_nonneg _)
      have hexp : (∑ j, w j * (t * g j - h j) ^ 2) =
          t ^ 2 * (∑ j, w j * g j ^ 2) - 2 * t * (∑ j, w j * (g j * h j)) +
          (∑ j, w j * h j ^ 2) := by
        simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      linarith
    set A := ∑ j, w j * g j ^ 2
    set B := ∑ j, w j * (g j * h j)
    set C := ∑ j, w j * h j ^ 2
    have hA : 0 ≤ A := Finset.sum_nonneg fun j _ => mul_nonneg (hw j) (sq_nonneg _)
    by_cases hA0 : A = 0
    · have hB0 : B = 0 := by
        by_contra hB
        have h1 := hquad (C / (2 * B) + 1)
        have h2 := hquad (C / (2 * B) - 1)
        rw [hA0, mul_zero, zero_sub] at h1 h2
        have hdiv : 2 * B * (C / (2 * B)) = C := mul_div_cancel₀ C (mul_ne_zero two_ne_zero hB)
        have he1 : -(2 * (C / (2 * B) + 1) * B) + C = -2 * B := by linear_combination -hdiv
        have he2 : -(2 * (C / (2 * B) - 1) * B) + C = 2 * B := by linear_combination -hdiv
        exact hB (by linarith)
      rw [hB0, hA0]; simp
    · have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
      have hq := hquad (B / A)
      have hmul := mul_nonneg hApos.le hq
      have halg : A * ((B / A) ^ 2 * A - 2 * (B / A) * B + C) = A * C - B ^ 2 := by
        field_simp [hApos.ne']; ring
      linarith
  have hstep1 : (∑ j, w j * f j ^ 2) ^ 2 ≤ (∑ j, w j * |f j|) * (∑ j, w j * |f j| ^ 3) := by
    have h := hcs (fun j => Real.sqrt |f j|) (fun j => Real.sqrt (|f j| ^ 3))
    have hm (j : ι) : Real.sqrt |f j| * Real.sqrt (|f j| ^ 3) = f j ^ 2 := by
      rw [← Real.sqrt_mul (abs_nonneg _), show |f j| * |f j| ^ 3 = (f j ^ 2) ^ 2 by
        rw [show (f j ^ 2) ^ 2 = (|f j| ^ 2) ^ 2 by rw [sq_abs]]; ring,
        Real.sqrt_sq (sq_nonneg _)]
    have hg (j : ι) : Real.sqrt |f j| ^ 2 = |f j| := Real.sq_sqrt (abs_nonneg _)
    have hh (j : ι) : Real.sqrt (|f j| ^ 3) ^ 2 = |f j| ^ 3 :=
      Real.sq_sqrt (pow_nonneg (abs_nonneg _) 3)
    simpa only [hm, hg, hh] using h
  have hstep2 : (∑ j, w j * |f j| ^ 3) ^ 2 ≤ (∑ j, w j * f j ^ 2) * (∑ j, w j * f j ^ 4) := by
    have h := hcs (fun j => |f j|) (fun j => f j ^ 2)
    have hm (j : ι) : |f j| * f j ^ 2 = |f j| ^ 3 := by rw [← sq_abs (f j)]; ring
    have hg (j : ι) : |f j| ^ 2 = f j ^ 2 := sq_abs _
    have hh (j : ι) : (f j ^ 2) ^ 2 = f j ^ 4 := by ring
    simpa only [hm, hg, hh] using h
  set E1 := ∑ j, w j * |f j|
  set E2 := ∑ j, w j * f j ^ 2
  set E3 := ∑ j, w j * |f j| ^ 3
  set E4 := ∑ j, w j * f j ^ 4
  have hE2 : 0 ≤ E2 := Finset.sum_nonneg fun j _ => mul_nonneg (hw j) (sq_nonneg _)
  by_cases hE2_0 : E2 = 0
  · rw [hE2_0, zero_pow (by norm_num)]
    have hE4 : 0 ≤ E4 := Finset.sum_nonneg fun j _ => mul_nonneg (hw j) (by positivity)
    positivity
  · have hE2_pos : 0 < E2 := lt_of_le_of_ne hE2 (Ne.symm hE2_0)
    have h4pow : E2 ^ 4 ≤ E1 ^ 2 * E2 * E4 := by
      calc E2 ^ 4 = (E2 ^ 2) ^ 2 := by ring
        _ ≤ (E1 * E3) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hstep1 2
        _ = E1 ^ 2 * E3 ^ 2 := by ring
        _ ≤ E1 ^ 2 * (E2 * E4) := mul_le_mul_of_nonneg_left hstep2 (sq_nonneg _)
        _ = E1 ^ 2 * E2 * E4 := by ring
    nlinarith

/-- **Theorem (`design`, Ambainis–Emerson, `unique_qma.tex:1157-1163`)**: for any `N ≥ 2`,
any `0 ≤ ε < 1 / 3`, any `ε`-approximate `(4, 4)`-design POVM `(w, v)` on `ℂ^N`, and any two
orthogonal unit states `ψ₁, ψ₂ ∈ ℂ^N`, the `ℓ₁` distance between the POVM output distributions
`p_a(j) = N w_j |⟨v_j | ψ_a⟩|²` is bounded below by `√((2 - 6 ε)³ / (24 + 120 ε)) = Ω(1)`. -/
theorem ambainis_emerson_fourDesign_tvd {ι : Type*} [Fintype ι] {N : ℕ} (hN : 2 ≤ N)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε < 1 / 3) {w : ι → ℝ} {v : ι → EuclideanSpace ℂ (Fin N)}
    (hD : IsApproxFourDesignPOVM N (by omega) ε w v)
    (ψ₁ ψ₂ : EuclideanSpace ℂ (Fin N)) (h₁ : ‖ψ₁‖ = 1) (h₂ : ‖ψ₂‖ = 1)
    (horth : inner ℂ ψ₁ ψ₂ = 0) :
    Real.sqrt ((2 - 6 * ε) ^ 3 / (24 + 120 * ε)) ≤
      ∑ j : ι, |(N : ℝ) * w j * ‖inner ℂ (v j) ψ₁‖ ^ 2 -
        (N : ℝ) * w j * ‖inner ℂ (v j) ψ₂‖ ^ 2| := by
  have hNpos_nat : 0 < N := by omega
  obtain ⟨W, hW0, hW1⟩ := exists_unitary_cols_eq hN ψ₁ ψ₂ h₁ h₂ horth
  let j₀ : Fin N := ⟨0, hNpos_nat⟩
  let j₁ : Fin N := ⟨1, by omega⟩
  have hj : j₀ ≠ j₁ := by simp [j₀, j₁, Fin.ext_iff]
  obtain ⟨hm20, hm11, hm40, hm31, hm22⟩ := haar_rowNormMoment_values hN hj (r := j₀)
  have hrot (U : Matrix.unitaryGroup (Fin N) ℂ) :
      inner ℂ (haarState hNpos_nat U) ψ₁ =
        ((U * W : Matrix.unitaryGroup (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) j₀ j₀ ∧
      inner ℂ (haarState hNpos_nat U) ψ₂ =
        ((U * W : Matrix.unitaryGroup (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) j₀ j₁ := by
    rw [inner_haarState, inner_haarState]
    constructor
    · change ∑ k : Fin N, (U : Matrix _ _ ℂ) j₀ k * _ = ∑ k : Fin N, (U : Matrix _ _ ℂ) j₀ k * _
      refine Finset.sum_congr rfl fun k _ => by rw [hW0]
    · change ∑ k : Fin N, (U : Matrix _ _ ℂ) j₀ k * _ = ∑ k : Fin N, (U : Matrix _ _ ℂ) j₀ k * _
      refine Finset.sum_congr rfl fun k _ => by rw [hW1]
  have hhaar_moment (a b : ℕ) :
      (∫ U : Matrix.unitaryGroup (Fin N) ℂ,
        ‖inner ℂ (haarState hNpos_nat U) ψ₁‖ ^ (2 * a) *
        ‖inner ℂ (haarState hNpos_nat U) ψ₂‖ ^ (2 * b) ∂(unitaryHaar N)) =
      rowNormMoment a b j₀ j₀ j₁ := by
    have hrm : rowNormMoment a b j₀ j₀ j₁ =
        ∫ U : Matrix.unitaryGroup (Fin N) ℂ,
          ‖(U : Matrix (Fin N) (Fin N) ℂ) j₀ j₀‖ ^ (2 * a) *
          ‖(U : Matrix (Fin N) (Fin N) ℂ) j₀ j₁‖ ^ (2 * b) ∂(unitaryHaar N) := by
      apply Complex.ofReal_injective
      rw [rowNormMoment_cast]
      trans (∫ U : Matrix.unitaryGroup (Fin N) ℂ,
          ((‖(U : Matrix (Fin N) (Fin N) ℂ) j₀ j₀‖ ^ (2 * a) *
            ‖(U : Matrix (Fin N) (Fin N) ℂ) j₀ j₁‖ ^ (2 * b) : ℝ) : ℂ) ∂(unitaryHaar N))
      · refine integral_congr_ae (ae_of_all _ fun U => ?_)
        dsimp only
        have hmul (z : ℂ) (k : ℕ) : ((‖z‖ ^ (2 * k) : ℝ) : ℂ) = z ^ k * (star z) ^ k := by
          rw [pow_mul, Complex.ofReal_pow, ← mul_pow]
          congr 1
          rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
        rw [Complex.ofReal_mul, hmul, hmul]; ring
      · exact integral_ofReal (𝕜 := ℂ)
    have hinv := integral_unitaryHaar_mul_right N W
      (fun U => ‖(U : Matrix (Fin N) (Fin N) ℂ) j₀ j₀‖ ^ (2 * a) *
        ‖(U : Matrix (Fin N) (Fin N) ℂ) j₀ j₁‖ ^ (2 * b))
    rw [hrm, ← hinv]
    refine integral_congr_ae (ae_of_all _ fun U => ?_)
    dsimp only
    rw [(hrot U).1, (hrot U).2]
  have hhaar_pair2 (a b : ℕ) (u₀ u₁ : EuclideanSpace ℂ (Fin N))
      (hspec : ∀ U : Matrix.unitaryGroup (Fin N) ℂ,
        ‖inner ℂ (haarState hNpos_nat U) u₀‖ ^ 2 * ‖inner ℂ (haarState hNpos_nat U) u₁‖ ^ 2 =
        ‖inner ℂ (haarState hNpos_nat U) ψ₁‖ ^ (2 * a) *
        ‖inner ℂ (haarState hNpos_nat U) ψ₂‖ ^ (2 * b)) :
      (Matrix.trace (haarTensor4 N hNpos_nat * pair2Obs u₀ u₁)).re =
        rowNormMoment a b j₀ j₀ j₁ := by
    rw [re_trace_haarTensor4_mul, ← hhaar_moment a b]
    refine integral_congr_ae (ae_of_all _ fun U => ?_)
    dsimp only
    rw [re_trace_tensor4Proj_mul_pair2Obs (norm_haarState hNpos_nat U), hspec U]
  have hhaar_prod4 (a b : ℕ) (f : Fin 4 → EuclideanSpace ℂ (Fin N))
      (hspec : ∀ U : Matrix.unitaryGroup (Fin N) ℂ,
        (∏ k : Fin 4, ‖inner ℂ (haarState hNpos_nat U) (f k)‖ ^ 2) =
        ‖inner ℂ (haarState hNpos_nat U) ψ₁‖ ^ (2 * a) *
        ‖inner ℂ (haarState hNpos_nat U) ψ₂‖ ^ (2 * b)) :
      (Matrix.trace (haarTensor4 N hNpos_nat * prodProj f)).re =
        rowNormMoment a b j₀ j₀ j₁ := by
    rw [re_trace_haarTensor4_mul, ← hhaar_moment a b]
    refine integral_congr_ae (ae_of_all _ fun U => ?_)
    dsimp only
    rw [re_trace_tensor4Proj_mul_prodProj, hspec U]
  let p₁ : ι → ℝ := fun j => ‖inner ℂ (v j) ψ₁‖ ^ 2
  let p₂ : ι → ℝ := fun j => ‖inner ℂ (v j) ψ₂‖ ^ 2
  let X : ι → ℝ := fun j => p₁ j - p₂ j
  -- Degree-2 bounds from `pair2Obs`:
  have h20_lo : (1 - ε) * (2 / ((N : ℝ) * ((N : ℝ) + 1))) ≤ ∑ j, w j * p₁ j ^ 2 := by
    have hlo := hD.lower (pair2Obs ψ₁ ψ₁) (posSemidef_pair2Obs ψ₁ ψ₁)
    rw [hhaar_pair2 2 0 ψ₁ ψ₁ (fun _ => by ring), hm20] at hlo
    refine hlo.trans_eq (Finset.sum_congr rfl fun j _ => ?_)
    rw [re_trace_tensor4Proj_mul_pair2Obs (hD.norm_eq_one j)]; dsimp only [p₁]; ring
  have h02_lo : (1 - ε) * (2 / ((N : ℝ) * ((N : ℝ) + 1))) ≤ ∑ j, w j * p₂ j ^ 2 := by
    have hlo := hD.lower (pair2Obs ψ₂ ψ₂) (posSemidef_pair2Obs ψ₂ ψ₂)
    rw [hhaar_pair2 0 2 ψ₂ ψ₂ (fun _ => by ring), rowNormMoment_symm 0 2 hj, hm20] at hlo
    refine hlo.trans_eq (Finset.sum_congr rfl fun j _ => ?_)
    rw [re_trace_tensor4Proj_mul_pair2Obs (hD.norm_eq_one j)]; dsimp only [p₂]; ring
  have h11_hi : ∑ j, w j * (p₁ j * p₂ j) ≤ (1 + ε) * (1 / ((N : ℝ) * ((N : ℝ) + 1))) := by
    have hhi := hD.upper (pair2Obs ψ₁ ψ₂) (posSemidef_pair2Obs ψ₁ ψ₂)
    rw [hhaar_pair2 1 1 ψ₁ ψ₂ (fun _ => by ring), hm11] at hhi
    refine (Finset.sum_congr rfl fun j _ => ?_).trans_le hhi
    rw [re_trace_tensor4Proj_mul_pair2Obs (hD.norm_eq_one j)]
  have hE2_lo : (2 - 6 * ε) / ((N : ℝ) * ((N : ℝ) + 1)) ≤ ∑ j, w j * X j ^ 2 := by
    have hsplit : ∑ j, w j * X j ^ 2 =
        (∑ j, w j * p₁ j ^ 2) + (∑ j, w j * p₂ j ^ 2) - 2 * ∑ j, w j * (p₁ j * p₂ j) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by dsimp only [X]; ring
    have halg : (2 - 6 * ε) / ((N : ℝ) * ((N : ℝ) + 1)) =
        (1 - ε) * (2 / ((N : ℝ) * ((N : ℝ) + 1))) + (1 - ε) * (2 / ((N : ℝ) * ((N : ℝ) + 1))) -
        2 * ((1 + ε) * (1 / ((N : ℝ) * ((N : ℝ) + 1)))) := by ring
    rw [hsplit]; linarith
  -- Degree-4 bounds from `prodProj`:
  set D4 : ℝ := (N : ℝ) * ((N : ℝ) + 1) * ((N : ℝ) + 2) * ((N : ℝ) + 3)
  have h40_hi : ∑ j, w j * p₁ j ^ 4 ≤ (1 + ε) * (24 / D4) := by
    have hhi := hD.upper (prodProj ![ψ₁, ψ₁, ψ₁, ψ₁]) (posSemidef_prodProj _)
    rw [hhaar_prod4 4 0 ![ψ₁, ψ₁, ψ₁, ψ₁] (fun _ => by
        simp only [Fin.prod_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        ring),
      hm40] at hhi
    refine (Finset.sum_congr rfl fun j _ => ?_).trans_le hhi
    rw [re_trace_tensor4Proj_mul_prodProj, Fin.prod_univ_four]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; dsimp only [p₁]; ring
  have h04_hi : ∑ j, w j * p₂ j ^ 4 ≤ (1 + ε) * (24 / D4) := by
    have hhi := hD.upper (prodProj ![ψ₂, ψ₂, ψ₂, ψ₂]) (posSemidef_prodProj _)
    rw [hhaar_prod4 0 4 ![ψ₂, ψ₂, ψ₂, ψ₂] (fun _ => by
        simp only [Fin.prod_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        ring),
      rowNormMoment_symm 0 4 hj, hm40] at hhi
    refine (Finset.sum_congr rfl fun j _ => ?_).trans_le hhi
    rw [re_trace_tensor4Proj_mul_prodProj, Fin.prod_univ_four]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; dsimp only [p₂]; ring
  have h22_hi : ∑ j, w j * (p₁ j ^ 2 * p₂ j ^ 2) ≤ (1 + ε) * (4 / D4) := by
    have hhi := hD.upper (prodProj ![ψ₁, ψ₁, ψ₂, ψ₂]) (posSemidef_prodProj _)
    rw [hhaar_prod4 2 2 ![ψ₁, ψ₁, ψ₂, ψ₂] (fun _ => by
        simp only [Fin.prod_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        ring),
      hm22] at hhi
    refine (Finset.sum_congr rfl fun j _ => ?_).trans_le hhi
    rw [re_trace_tensor4Proj_mul_prodProj, Fin.prod_univ_four]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    dsimp only [p₁, p₂]; ring
  have h31_lo : (1 - ε) * (6 / D4) ≤ ∑ j, w j * (p₁ j ^ 3 * p₂ j) := by
    have hlo := hD.lower (prodProj ![ψ₁, ψ₁, ψ₁, ψ₂]) (posSemidef_prodProj _)
    rw [hhaar_prod4 3 1 ![ψ₁, ψ₁, ψ₁, ψ₂] (fun _ => by
        simp only [Fin.prod_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        ring),
      hm31] at hlo
    refine hlo.trans_eq (Finset.sum_congr rfl fun j _ => ?_)
    rw [re_trace_tensor4Proj_mul_prodProj, Fin.prod_univ_four]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    dsimp only [p₁, p₂]; ring
  have h13_lo : (1 - ε) * (6 / D4) ≤ ∑ j, w j * (p₁ j * p₂ j ^ 3) := by
    have hlo := hD.lower (prodProj ![ψ₁, ψ₂, ψ₂, ψ₂]) (posSemidef_prodProj _)
    rw [hhaar_prod4 1 3 ![ψ₁, ψ₂, ψ₂, ψ₂] (fun _ => by
        simp only [Fin.prod_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        ring),
      rowNormMoment_symm 1 3 hj, hm31] at hlo
    refine hlo.trans_eq (Finset.sum_congr rfl fun j _ => ?_)
    rw [re_trace_tensor4Proj_mul_prodProj, Fin.prod_univ_four]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    dsimp only [p₁, p₂]; ring
  have hE4_hi : ∑ j, w j * X j ^ 4 ≤ (24 + 120 * ε) / D4 := by
    have hsplit : ∑ j, w j * X j ^ 4 =
        (∑ j, w j * p₁ j ^ 4) + (∑ j, w j * p₂ j ^ 4) + 6 * (∑ j, w j * (p₁ j ^ 2 * p₂ j ^ 2)) -
        4 * (∑ j, w j * (p₁ j ^ 3 * p₂ j)) - 4 * (∑ j, w j * (p₁ j * p₂ j ^ 3)) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by dsimp only [X]; ring
    have halg : (24 + 120 * ε) / D4 =
        (1 + ε) * (24 / D4) + (1 + ε) * (24 / D4) + 6 * ((1 + ε) * (4 / D4)) -
        4 * ((1 - ε) * (6 / D4)) - 4 * ((1 - ε) * (6 / D4)) := by ring
    rw [hsplit]; linarith
  -- Combine via 2-step Cauchy–Schwarz:
  have hcs := sum_sq_cube_le_sq_abs_mul_pow_four w X hD.nonneg
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos_nat
  have htvd_eq : (∑ j : ι, |(N : ℝ) * w j * ‖inner ℂ (v j) ψ₁‖ ^ 2 -
      (N : ℝ) * w j * ‖inner ℂ (v j) ψ₂‖ ^ 2|) = (N : ℝ) * ∑ j : ι, w j * |X j| := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hwj : 0 ≤ w j := hD.nonneg j
    calc |(N : ℝ) * w j * p₁ j - (N : ℝ) * w j * p₂ j|
        = |((N : ℝ) * w j) * X j| := by dsimp only [X]; ring_nf
      _ = |(N : ℝ) * w j| * |X j| := abs_mul _ _
      _ = (N : ℝ) * w j * |X j| := by rw [abs_of_nonneg (mul_nonneg hNpos.le hwj)]
      _ = (N : ℝ) * (w j * |X j|) := by ring
  rw [htvd_eq]
  have hE1_nn : 0 ≤ (N : ℝ) * ∑ j : ι, w j * |X j| :=
    mul_nonneg hNpos.le (Finset.sum_nonneg fun j _ => mul_nonneg (hD.nonneg j) (abs_nonneg _))
  have h26 : 0 < 2 - 6 * ε := by linarith
  have h24 : 0 < 24 + 120 * ε := by linarith
  have hD4pos : 0 < D4 := by dsimp only [D4]; positivity
  have hsq_le : (Real.sqrt ((2 - 6 * ε) ^ 3 / (24 + 120 * ε))) ^ 2 ≤
      ((N : ℝ) * ∑ j : ι, w j * |X j|) ^ 2 := by
    rw [Real.sq_sqrt (by positivity)]
    have hE2_cube : ((2 - 6 * ε) / ((N : ℝ) * ((N : ℝ) + 1))) ^ 3 ≤ (∑ j, w j * X j ^ 2) ^ 3 :=
      pow_le_pow_left₀ (by positivity) hE2_lo 3
    have hE4_le : (∑ j, w j * |X j|) ^ 2 * (∑ j, w j * X j ^ 4) ≤
        (∑ j, w j * |X j|) ^ 2 * ((24 + 120 * ε) / D4) :=
      mul_le_mul_of_nonneg_left hE4_hi (sq_nonneg _)
    have hchain : ((2 - 6 * ε) / ((N : ℝ) * ((N : ℝ) + 1))) ^ 3 ≤
        (∑ j, w j * |X j|) ^ 2 * ((24 + 120 * ε) / D4) :=
      hE2_cube.trans (hcs.trans hE4_le)
    have hmul : (2 - 6 * ε) ^ 3 / (24 + 120 * ε) * ((24 + 120 * ε) / D4) ≤
        (N : ℝ) ^ 2 * ((2 - 6 * ε) / ((N : ℝ) * ((N : ℝ) + 1))) ^ 3 := by
      have hcmp : ((N : ℝ) + 1) ^ 2 ≤ ((N : ℝ) + 2) * ((N : ℝ) + 3) := by nlinarith
      have hden : 0 < (N : ℝ) * ((N : ℝ) + 1) ^ 3 * (((N : ℝ) + 2) * ((N : ℝ) + 3)) := by
        positivity
      rw [← sub_nonneg]
      have hdiff : (N : ℝ) ^ 2 * ((2 - 6 * ε) / ((N : ℝ) * ((N : ℝ) + 1))) ^ 3 -
          (2 - 6 * ε) ^ 3 / (24 + 120 * ε) * ((24 + 120 * ε) / D4) =
          (2 - 6 * ε) ^ 3 * (((N : ℝ) + 2) * ((N : ℝ) + 3) - ((N : ℝ) + 1) ^ 2) /
            ((N : ℝ) * ((N : ℝ) + 1) ^ 3 * (((N : ℝ) + 2) * ((N : ℝ) + 3))) := by
        dsimp only [D4]
        field_simp [hNpos.ne', h24.ne', (show (N : ℝ) + 1 ≠ 0 by positivity),
          (show (N : ℝ) + 2 ≠ 0 by positivity), (show (N : ℝ) + 3 ≠ 0 by positivity)]
      rw [hdiff]
      have hsub : 0 ≤ ((N : ℝ) + 2) * ((N : ℝ) + 3) - ((N : ℝ) + 1) ^ 2 := by linarith
      exact div_nonneg (mul_nonneg (pow_nonneg h26.le 3) hsub) hden.le
    have hstep : (2 - 6 * ε) ^ 3 / (24 + 120 * ε) * ((24 + 120 * ε) / D4) ≤
        ((N : ℝ) * ∑ j, w j * |X j|) ^ 2 * ((24 + 120 * ε) / D4) := by
      calc (2 - 6 * ε) ^ 3 / (24 + 120 * ε) * ((24 + 120 * ε) / D4)
          ≤ (N : ℝ) ^ 2 * ((2 - 6 * ε) / ((N : ℝ) * ((N : ℝ) + 1))) ^ 3 := hmul
        _ ≤ (N : ℝ) ^ 2 * ((∑ j, w j * |X j|) ^ 2 * ((24 + 120 * ε) / D4)) :=
            mul_le_mul_of_nonneg_left hchain (sq_nonneg _)
        _ = ((N : ℝ) * ∑ j, w j * |X j|) ^ 2 * ((24 + 120 * ε) / D4) := by ring
    exact le_of_mul_le_mul_right hstep (div_pos h24 hD4pos)
  exact le_of_sq_le_sq hsq_le hE1_nn

/-- **Distinguishing-event gap (`unique_qma.tex:1174`)**: accepting on outcomes `j` with
`p₁ j > p₂ j` separates two probability distributions `p₁, p₂` by exactly `(1 / 2) ‖p₁ - p₂‖₁`. -/
theorem distinguishing_event_gap_of_tvd {ι : Type*} [Fintype ι]
    (p₁ p₂ : ι → ℝ) (h₁ : ∑ j, p₁ j = 1) (h₂ : ∑ j, p₂ j = 1) :
    let S := Finset.univ.filter fun j : ι => p₂ j < p₁ j
    (∑ j ∈ S, p₁ j) - (∑ j ∈ S, p₂ j) = (1 / 2 : ℝ) * ∑ j, |p₁ j - p₂ j| := by
  intro S
  have hsum_zero : ∑ j : ι, (p₁ j - p₂ j) = 0 := by
    rw [Finset.sum_sub_distrib, h₁, h₂, sub_self]
  have hsplit : ∑ j : ι, (|p₁ j - p₂ j| + (p₁ j - p₂ j)) =
      2 * ((∑ j ∈ S, p₁ j) - (∑ j ∈ S, p₂ j)) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : ι => p₂ j < p₁ j)]
    have hpos : ∑ j ∈ S, (|p₁ j - p₂ j| + (p₁ j - p₂ j)) =
        2 * ((∑ j ∈ S, p₁ j) - (∑ j ∈ S, p₂ j)) := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hlt : p₂ j < p₁ j := (Finset.mem_filter.mp hj).2
      rw [abs_of_pos (sub_pos.mpr hlt)]; ring
    have hneg : ∑ j ∈ Finset.univ.filter (fun j : ι => ¬p₂ j < p₁ j),
        (|p₁ j - p₂ j| + (p₁ j - p₂ j)) = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have hle : p₁ j ≤ p₂ j := not_lt.mp (Finset.mem_filter.mp hj).2
      rw [abs_of_nonpos (sub_nonpos.mpr hle)]; ring
    dsimp only [S] at hpos ⊢
    rw [hpos, hneg, add_zero]
  rw [Finset.sum_add_distrib, hsum_zero, add_zero] at hsplit
  linarith

end AmbainisEmerson

/-! ### Non-Vacuity Witness: 12-Vertex Regular Icosahedron Exact `(4, 4)`-Design on `ℂ²` -/

section IcosahedronWitness

private noncomputable def icoAlpha : ℝ := Real.sqrt ((5 - Real.sqrt 5) / 10)
private noncomputable def icoBeta : ℝ := Real.sqrt ((5 + Real.sqrt 5) / 10)
private noncomputable def icoOmega : ℂ := Complex.exp (2 * Real.pi * Complex.I / 5)

/-- The 12 Bloch-sphere vertices of a regular icosahedron lifted to unit states in `ℂ²`:
two poles `|0⟩, |1⟩`, five upper-pentagon states `(β, α ω^k)`, and five antipodal
lower-pentagon states `(α, -β ω^k)`. -/
noncomputable def icoState (j : Fin 12) : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 fun r =>
    if j.val = 0 then if r = 0 then 1 else 0
    else if j.val = 1 then if r = 0 then 0 else 1
    else if j.val < 7 then
      if r = 0 then (icoBeta : ℂ) else (icoAlpha : ℂ) * icoOmega ^ (j.val - 2)
    else
      if r = 0 then (icoAlpha : ℂ) else -(icoBeta : ℂ) * icoOmega ^ (j.val - 7)

private theorem icoAlpha_sq : icoAlpha ^ 2 = (5 - Real.sqrt 5) / 10 := by
  unfold icoAlpha
  refine Real.sq_sqrt ?_
  have h5 : Real.sqrt 5 ≤ 5 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5), Real.sqrt_nonneg 5]
  linarith

private theorem icoBeta_sq : icoBeta ^ 2 = (5 + Real.sqrt 5) / 10 := by
  unfold icoBeta
  exact Real.sq_sqrt (by positivity)

private theorem icoAlpha_sq_add_icoBeta_sq : icoAlpha ^ 2 + icoBeta ^ 2 = 1 := by
  rw [icoAlpha_sq, icoBeta_sq]; ring

private theorem icoAlpha_sq_mul_icoBeta_sq : icoAlpha ^ 2 * icoBeta ^ 2 = 1 / 5 := by
  rw [icoAlpha_sq, icoBeta_sq]
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  linear_combination -(1 / 100 : ℝ) * h5

private theorem icoOmega_mul_star : icoOmega * star icoOmega = 1 := by
  simp only [icoOmega, Complex.star_def, ← Complex.exp_conj, map_div₀, map_mul, map_ofNat,
    Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_add]
  have : 2 * ↑Real.pi * Complex.I / 5 + 2 * ↑Real.pi * -Complex.I / 5 = 0 := by ring
  rw [this, Complex.exp_zero]

private theorem icoOmega_pow_five : icoOmega ^ 5 = 1 := by
  rw [icoOmega, ← Complex.exp_nat_mul]
  simp only [Nat.cast_ofNat]
  have h : (5 : ℂ) * (2 * ↑Real.pi * Complex.I / 5) = 2 * ↑Real.pi * Complex.I := by ring
  rw [h, Complex.exp_two_pi_mul_I]

private theorem icoOmega_norm : ‖icoOmega‖ = 1 := by
  have hsq : ‖icoOmega‖ ^ 2 = 1 := by
    have hC : ((‖icoOmega‖ ^ 2 : ℝ) : ℂ) = 1 := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, ← Complex.star_def, icoOmega_mul_star]
    exact_mod_cast hC
  nlinarith [norm_nonneg icoOmega]

private theorem icoOmega_phase_sum_eq_zero {p q : ℕ} (hp : p ≤ 4) (hq : q ≤ 4) (hpq : p ≠ q) :
    ∑ k : Fin 5, (icoOmega ^ (4 - p) * (star icoOmega) ^ (4 - q)) ^ k.val = 0 := by
  set z : ℂ := icoOmega ^ (4 - p) * (star icoOmega) ^ (4 - q)
  have hz5 : z ^ 5 = 1 := by
    dsimp only [z]
    rw [mul_pow, ← pow_mul, mul_comm (4 - p) 5, pow_mul, icoOmega_pow_five, one_pow, one_mul,
      ← pow_mul, mul_comm (4 - q) 5, pow_mul, ← star_pow, icoOmega_pow_five, star_one, one_pow]
  have hzne : z ≠ 1 := by
    intro h
    have hexp : z = Complex.exp
        ((2 * Real.pi * Complex.I / 5) * ((((4 - p : ℕ) : ℤ) - ((4 - q : ℕ) : ℤ) : ℤ) : ℂ)) := by
      simp only [z, icoOmega, Complex.star_def, ← Complex.exp_nat_mul, ← Complex.exp_conj,
        map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_add]
      congr 1; push_cast; ring
    rw [hexp, Complex.exp_eq_one_iff] at h
    obtain ⟨n, hn⟩ := h
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hq' : ((((4 - p : ℕ) : ℤ) - ((4 - q : ℕ) : ℤ) : ℤ) : ℂ) = 5 * (n : ℂ) := by
      have h1 : (2 * (Real.pi : ℂ) * Complex.I) *
          (((((4 - p : ℕ) : ℤ) - ((4 - q : ℕ) : ℤ) : ℤ) : ℂ) - 5 * (n : ℂ)) = 0 := by
        have h2 := congrArg (fun w : ℂ => 5 * w) hn
        have h5 : (5 : ℂ) * (2 * ↑Real.pi * Complex.I / 5 *
            ↑(((4 - p : ℕ) : ℤ) - ((4 - q : ℕ) : ℤ))) =
            2 * ↑Real.pi * Complex.I * ↑(((4 - p : ℕ) : ℤ) - ((4 - q : ℕ) : ℤ)) := by ring
        rw [h5] at h2
        linear_combination h2
      have hne : 2 * (Real.pi : ℂ) * Complex.I ≠ 0 :=
        mul_ne_zero (mul_ne_zero (by norm_num) hpi) Complex.I_ne_zero
      exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hne)
    have hzint : ((4 - p : ℕ) : ℤ) - ((4 - q : ℕ) : ℤ) = 5 * n := by exact_mod_cast hq'
    omega
  have hgeom : (z - 1) * ∑ k : Fin 5, z ^ k.val = z ^ 5 - 1 := by
    rw [Fin.sum_univ_five]
    change (z - 1) * (z ^ 0 + z ^ 1 + z ^ 2 + z ^ 3 + z ^ 4) = z ^ 5 - 1
    ring
  rw [hz5, sub_self] at hgeom
  exact (mul_eq_zero.mp hgeom).resolve_left (sub_ne_zero.mpr hzne)

private theorem prod_fin4_fin2 (u : Fin 2 → ℂ) (a : Fin 4 → Fin 2) :
    ∏ k : Fin 4, u (a k) =
      u 0 ^ (Finset.univ.filter fun k : Fin 4 => a k = 0).card *
      u 1 ^ (4 - (Finset.univ.filter fun k : Fin 4 => a k = 0).card) := by
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun k : Fin 4 => a k = 0)]
  congr 1
  · calc ∏ k ∈ Finset.univ.filter (fun k : Fin 4 => a k = 0), u (a k)
        = ∏ _k ∈ Finset.univ.filter (fun k : Fin 4 => a k = 0), u 0 :=
          Finset.prod_congr rfl fun k hk => by rw [(Finset.mem_filter.mp hk).2]
      _ = u 0 ^ (Finset.univ.filter fun k : Fin 4 => a k = 0).card := Finset.prod_const _
  · have h1 (k : Fin 4) (hk : a k ≠ 0) : a k = 1 := by
      have := (a k).isLt; apply Fin.ext; omega
    have hcard : (Finset.univ.filter fun k : Fin 4 => ¬a k = 0).card =
        4 - (Finset.univ.filter fun k : Fin 4 => a k = 0).card := by
      have hadd := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin 4))) (p := fun k : Fin 4 => a k = 0)
      simp only [Finset.card_univ, Fintype.card_fin] at hadd
      omega
    calc ∏ k ∈ Finset.univ.filter (fun k : Fin 4 => ¬a k = 0), u (a k)
        = ∏ _k ∈ Finset.univ.filter (fun k : Fin 4 => ¬a k = 0), u 1 :=
          Finset.prod_congr rfl fun k hk => by rw [h1 k (Finset.mem_filter.mp hk).2]
      _ = u 1 ^ (4 - (Finset.univ.filter fun k : Fin 4 => a k = 0).card) := by
          rw [Finset.prod_const, hcard]

private theorem norm_icoState (j : Fin 12) : ‖icoState j‖ = 1 := by
  have hsq : ‖icoState j‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    fin_cases j <;>
      simp [icoState, icoOmega_norm, sq_abs, icoAlpha_sq_add_icoBeta_sq, add_comm]
  nlinarith [norm_nonneg (icoState j)]

private theorem icoState_zero : (icoState 0).ofLp 0 = 1 ∧ (icoState 0).ofLp 1 = 0 := by
  simp [icoState]

private theorem icoState_one : (icoState 1).ofLp 0 = 0 ∧ (icoState 1).ofLp 1 = 1 := by
  simp [icoState]

private theorem icoState_upper (k : Fin 5) :
    (icoState ⟨k.val + 2, by omega⟩).ofLp 0 = (icoBeta : ℂ) ∧
    (icoState ⟨k.val + 2, by omega⟩).ofLp 1 = (icoAlpha : ℂ) * icoOmega ^ k.val := by
  have hk1 : k.val + 2 ≠ 1 := by omega
  have hk7 : k.val + 2 < 7 := by omega
  have hsub : k.val + 2 - 2 = k.val := by omega
  simp [icoState, hk1, hk7, hsub]

private theorem icoState_lower (k : Fin 5) :
    (icoState ⟨k.val + 7, by omega⟩).ofLp 0 = (icoAlpha : ℂ) ∧
    (icoState ⟨k.val + 7, by omega⟩).ofLp 1 = -(icoBeta : ℂ) * icoOmega ^ k.val := by
  have hk1 : k.val + 7 ≠ 1 := by omega
  have hk7 : ¬(k.val + 7 < 7) := by omega
  have hsub : k.val + 7 - 7 = k.val := by omega
  simp [icoState, hk1, hk7, hsub]

private theorem icoState_tensor4_avg_eq_haarTensor4 :
    ∑ j : Fin 12, ((1 / 12 : ℝ) : ℂ) • tensor4Proj (icoState j) = haarTensor4 2 (by omega) := by
  ext a b
  set p := (Finset.univ.filter fun k : Fin 4 => a k = 0).card
  set q := (Finset.univ.filter fun k : Fin 4 => b k = 0).card
  have hp : p ≤ 4 := by
    have := Finset.card_filter_le (Finset.univ : Finset (Fin 4)) (fun k => a k = 0)
    simpa using this
  have hq : q ≤ 4 := by
    have := Finset.card_filter_le (Finset.univ : Finset (Fin 4)) (fun k => b k = 0)
    simpa using this
  have hhaar_entry : haarTensor4 2 (by omega) a b =
      ∫ U : Matrix.unitaryGroup (Fin 2) ℂ,
        ((U : Matrix (Fin 2) (Fin 2) ℂ) 0 0) ^ q *
        ((U : Matrix (Fin 2) (Fin 2) ℂ) 0 1) ^ (4 - q) *
        (star ((U : Matrix (Fin 2) (Fin 2) ℂ) 0 0)) ^ p *
        (star ((U : Matrix (Fin 2) (Fin 2) ℂ) 0 1)) ^ (4 - p) ∂(unitaryHaar 2) := by
    simp only [haarTensor4, Matrix.of_apply]
    refine integral_congr_ae (ae_of_all _ fun U => ?_)
    simp only [tensor4Proj, Matrix.vecMulVec_apply, tensor4Vec, Pi.star_apply, haarState,
      star_prod, star_star]
    change (∏ k : Fin 4, star ((U : Matrix (Fin 2) (Fin 2) ℂ) 0 (a k))) *
        (∏ k : Fin 4, (U : Matrix (Fin 2) (Fin 2) ℂ) 0 (b k)) = _
    rw [prod_fin4_fin2 (fun i => star ((U : Matrix (Fin 2) (Fin 2) ℂ) 0 i)) a,
      prod_fin4_fin2 (fun i => (U : Matrix (Fin 2) (Fin 2) ℂ) 0 i) b]
    ring
  have hico_entry (j : Fin 12) :
      tensor4Proj (icoState j) a b =
        ((icoState j).ofLp 0) ^ p * ((icoState j).ofLp 1) ^ (4 - p) *
        (star ((icoState j).ofLp 0)) ^ q * (star ((icoState j).ofLp 1)) ^ (4 - q) := by
    simp only [tensor4Proj, Matrix.vecMulVec_apply, tensor4Vec, Pi.star_apply, star_prod]
    rw [prod_fin4_fin2 (fun i => (icoState j).ofLp i) a,
      prod_fin4_fin2 (fun i => star ((icoState j).ofLp i)) b]
    ring
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, hico_entry, hhaar_entry]
  have hsum12 :
      (∑ j : Fin 12, ((1 / 12 : ℝ) : ℂ) *
        (((icoState j).ofLp 0) ^ p * ((icoState j).ofLp 1) ^ (4 - p) *
         (star ((icoState j).ofLp 0)) ^ q * (star ((icoState j).ofLp 1)) ^ (4 - q))) =
      ((1 / 12 : ℝ) : ℂ) *
        ((1 : ℂ) ^ p * (0 : ℂ) ^ (4 - p) * (1 : ℂ) ^ q * (0 : ℂ) ^ (4 - q) +
         (0 : ℂ) ^ p * (1 : ℂ) ^ (4 - p) * (0 : ℂ) ^ q * (1 : ℂ) ^ (4 - q) +
         ((icoBeta : ℂ) ^ (p + q) * (icoAlpha : ℂ) ^ (8 - p - q) +
          (-1 : ℂ) ^ (8 - p - q) * (icoAlpha : ℂ) ^ (p + q) * (icoBeta : ℂ) ^ (8 - p - q)) *
           ∑ k : Fin 5, (icoOmega ^ (4 - p) * (star icoOmega) ^ (4 - q)) ^ k.val) := by
    rw [← Finset.mul_sum]
    congr 1
    have hsplit12 (f : Fin 12 → ℂ) :
        ∑ j : Fin 12, f j = f 0 + f 1 +
          (∑ k : Fin 5, f ⟨k.val + 2, by omega⟩) + (∑ k : Fin 5, f ⟨k.val + 7, by omega⟩) := by
      have h1 := Fin.sum_univ_add (a := 2) (b := 10) f
      have h2 := Fin.sum_univ_add (a := 5) (b := 5) (fun i : Fin 10 => f (Fin.natAdd 2 i))
      rw [h1, h2, Fin.sum_univ_two]
      have h0 : Fin.castAdd 10 (0 : Fin 2) = 0 := Fin.ext rfl
      have h1' : Fin.castAdd 10 (1 : Fin 2) = 1 := Fin.ext rfl
      have ha : (∑ k : Fin 5, f (Fin.natAdd 2 (Fin.castAdd 5 k))) =
          ∑ k : Fin 5, f ⟨k.val + 2, by omega⟩ :=
        Finset.sum_congr rfl fun k _ => congrArg f (Fin.ext (by simp [Nat.add_comm]))
      have hb : (∑ k : Fin 5, f (Fin.natAdd 2 (Fin.natAdd 5 k))) =
          ∑ k : Fin 5, f ⟨k.val + 7, by omega⟩ :=
        Finset.sum_congr rfl fun k _ => congrArg f (Fin.ext (by simp; omega))
      rw [h0, h1', ha, hb]; ring
    rw [hsplit12]
    have h8 : 4 - p + (4 - q) = 8 - p - q := by omega
    have hupper : (∑ k : Fin 5,
        ((icoState ⟨k.val + 2, by omega⟩).ofLp 0) ^ p *
        ((icoState ⟨k.val + 2, by omega⟩).ofLp 1) ^ (4 - p) *
        (star ((icoState ⟨k.val + 2, by omega⟩).ofLp 0)) ^ q *
        (star ((icoState ⟨k.val + 2, by omega⟩).ofLp 1)) ^ (4 - q)) =
        ((icoBeta : ℂ) ^ (p + q) * (icoAlpha : ℂ) ^ (8 - p - q)) *
          ∑ k : Fin 5, (icoOmega ^ (4 - p) * (star icoOmega) ^ (4 - q)) ^ k.val := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [(icoState_upper k).1, (icoState_upper k).2, star_mul', star_pow, Complex.star_def,
        Complex.conj_ofReal, Complex.conj_ofReal, ← Complex.star_def, mul_pow, mul_pow,
        ← pow_mul, ← pow_mul, mul_comm k.val (4 - p), mul_comm k.val (4 - q), pow_mul, pow_mul]
      have hpow_a : (icoAlpha : ℂ) ^ (4 - p) * (icoAlpha : ℂ) ^ (4 - q) =
          (icoAlpha : ℂ) ^ (8 - p - q) := by rw [← pow_add, h8]
      have hpow_b : (icoBeta : ℂ) ^ p * (icoBeta : ℂ) ^ q = (icoBeta : ℂ) ^ (p + q) := by
        rw [← pow_add]
      calc (icoBeta : ℂ) ^ p * ((icoAlpha : ℂ) ^ (4 - p) * (icoOmega ^ (4 - p)) ^ k.val) *
            (icoBeta : ℂ) ^ q *
            ((icoAlpha : ℂ) ^ (4 - q) * ((star icoOmega) ^ (4 - q)) ^ k.val)
          = ((icoBeta : ℂ) ^ p * (icoBeta : ℂ) ^ q) *
            ((icoAlpha : ℂ) ^ (4 - p) * (icoAlpha : ℂ) ^ (4 - q)) *
            ((icoOmega ^ (4 - p)) ^ k.val * ((star icoOmega) ^ (4 - q)) ^ k.val) := by ring
        _ = (icoBeta : ℂ) ^ (p + q) * (icoAlpha : ℂ) ^ (8 - p - q) *
            (icoOmega ^ (4 - p) * (star icoOmega) ^ (4 - q)) ^ k.val := by
            rw [hpow_a, hpow_b, ← mul_pow]
    have hlower : (∑ k : Fin 5,
        ((icoState ⟨k.val + 7, by omega⟩).ofLp 0) ^ p *
        ((icoState ⟨k.val + 7, by omega⟩).ofLp 1) ^ (4 - p) *
        (star ((icoState ⟨k.val + 7, by omega⟩).ofLp 0)) ^ q *
        (star ((icoState ⟨k.val + 7, by omega⟩).ofLp 1)) ^ (4 - q)) =
        ((-1 : ℂ) ^ (8 - p - q) * (icoAlpha : ℂ) ^ (p + q) * (icoBeta : ℂ) ^ (8 - p - q)) *
          ∑ k : Fin 5, (icoOmega ^ (4 - p) * (star icoOmega) ^ (4 - q)) ^ k.val := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [(icoState_lower k).1, (icoState_lower k).2, star_mul', star_neg, star_pow,
        Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal, ← Complex.star_def]
      have hneg1 : (-(icoBeta : ℂ) * icoOmega ^ k.val) ^ (4 - p) =
          (-1 : ℂ) ^ (4 - p) * (icoBeta : ℂ) ^ (4 - p) * (icoOmega ^ (4 - p)) ^ k.val := by
        rw [show -(icoBeta : ℂ) * icoOmega ^ k.val = (-1 : ℂ) * (icoBeta : ℂ) * icoOmega ^ k.val
          by ring, mul_pow, mul_pow, ← pow_mul, mul_comm k.val (4 - p), pow_mul]
      have hneg2 : (-(icoBeta : ℂ) * (star icoOmega) ^ k.val) ^ (4 - q) =
          (-1 : ℂ) ^ (4 - q) * (icoBeta : ℂ) ^ (4 - q) * ((star icoOmega) ^ (4 - q)) ^ k.val := by
        rw [show -(icoBeta : ℂ) * (star icoOmega) ^ k.val =
          (-1 : ℂ) * (icoBeta : ℂ) * (star icoOmega) ^ k.val by ring,
          mul_pow, mul_pow, ← pow_mul, mul_comm k.val (4 - q), pow_mul]
      rw [hneg1, hneg2]
      have hpow_m : (-1 : ℂ) ^ (4 - p) * (-1 : ℂ) ^ (4 - q) = (-1 : ℂ) ^ (8 - p - q) := by
        rw [← pow_add, h8]
      have hpow_a : (icoAlpha : ℂ) ^ p * (icoAlpha : ℂ) ^ q = (icoAlpha : ℂ) ^ (p + q) := by
        rw [← pow_add]
      have hpow_b : (icoBeta : ℂ) ^ (4 - p) * (icoBeta : ℂ) ^ (4 - q) =
          (icoBeta : ℂ) ^ (8 - p - q) := by rw [← pow_add, h8]
      calc (icoAlpha : ℂ) ^ p *
            ((-1 : ℂ) ^ (4 - p) * (icoBeta : ℂ) ^ (4 - p) * (icoOmega ^ (4 - p)) ^ k.val) *
            (icoAlpha : ℂ) ^ q *
            ((-1 : ℂ) ^ (4 - q) * (icoBeta : ℂ) ^ (4 - q) *
              ((star icoOmega) ^ (4 - q)) ^ k.val)
          = ((-1 : ℂ) ^ (4 - p) * (-1 : ℂ) ^ (4 - q)) *
            ((icoAlpha : ℂ) ^ p * (icoAlpha : ℂ) ^ q) *
            ((icoBeta : ℂ) ^ (4 - p) * (icoBeta : ℂ) ^ (4 - q)) *
            ((icoOmega ^ (4 - p)) ^ k.val * ((star icoOmega) ^ (4 - q)) ^ k.val) := by ring
        _ = (-1 : ℂ) ^ (8 - p - q) * (icoAlpha : ℂ) ^ (p + q) * (icoBeta : ℂ) ^ (8 - p - q) *
            (icoOmega ^ (4 - p) * (star icoOmega) ^ (4 - q)) ^ k.val := by
            rw [hpow_m, hpow_a, hpow_b, ← mul_pow]
    rw [icoState_zero.1, icoState_zero.2, icoState_one.1, icoState_one.2, hupper, hlower,
      star_one, star_zero]
    ring
  rw [hsum12]
  by_cases hpq : p = q
  · rw [← hpq]
    have hw1 : icoOmega ^ (4 - p) * (star icoOmega) ^ (4 - p) = 1 := by
      rw [← mul_pow, icoOmega_mul_star, one_pow]
    have hsum5 : ∑ k : Fin 5, (icoOmega ^ (4 - p) * (star icoOmega) ^ (4 - p)) ^ k.val = 5 := by
      simp_rw [hw1]; simp
    rw [hsum5, ← rowNormMoment_cast p (4 - p) 0 0 1]
    have hj01 : (0 : Fin 2) ≠ 1 := by decide
    obtain ⟨_, _, hm40, hm31, hm22⟩ := haar_rowNormMoment_values (N := 2) (by omega) hj01 (r := 0)
    have ha2 : (icoAlpha : ℂ) ^ 2 + (icoBeta : ℂ) ^ 2 = 1 := by
      exact_mod_cast icoAlpha_sq_add_icoBeta_sq
    have hab : (icoAlpha : ℂ) ^ 2 * (icoBeta : ℂ) ^ 2 = 1 / 5 := by
      rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
        icoAlpha_sq_mul_icoBeta_sq]
      norm_num
    have h4 : (icoAlpha : ℂ) ^ 4 + (icoBeta : ℂ) ^ 4 = 3 / 5 := by
      linear_combination ((icoAlpha : ℂ) ^ 2 + (icoBeta : ℂ) ^ 2 + 1) * ha2 - 2 * hab
    have h8 : (icoAlpha : ℂ) ^ 8 + (icoBeta : ℂ) ^ 8 = 7 / 25 := by
      linear_combination ((icoAlpha : ℂ) ^ 4 + (icoBeta : ℂ) ^ 4 + 3 / 5) * h4 -
        2 * ((icoAlpha : ℂ) ^ 2 * (icoBeta : ℂ) ^ 2 + 1 / 5) * hab
    have h62 : (icoAlpha : ℂ) ^ 6 * (icoBeta : ℂ) ^ 2 + (icoAlpha : ℂ) ^ 2 * (icoBeta : ℂ) ^ 6 =
        3 / 25 := by
      linear_combination (icoAlpha : ℂ) ^ 2 * (icoBeta : ℂ) ^ 2 * h4 + (3 / 5 : ℂ) * hab
    have h44 : (icoAlpha : ℂ) ^ 4 * (icoBeta : ℂ) ^ 4 = 1 / 25 := by
      linear_combination ((icoAlpha : ℂ) ^ 2 * (icoBeta : ℂ) ^ 2 + 1 / 5) * hab
    interval_cases p
    · rw [rowNormMoment_symm 0 4 hj01, hm40]; norm_num; linear_combination (5 / 12 : ℂ) * h8
    · rw [rowNormMoment_symm 1 3 hj01, hm31]; norm_num; linear_combination (5 / 12 : ℂ) * h62
    · rw [hm22]; norm_num; linear_combination (5 / 6 : ℂ) * h44
    · rw [hm31]; norm_num; linear_combination (5 / 12 : ℂ) * h62
    · rw [hm40]; norm_num; linear_combination (5 / 12 : ℂ) * h8
  · have hzero_rhs := integral_rowMonomial_eq_zero (N := 2) (r := 0) (j₁ := 0) (j₂ := 1)
      (a := q) (b := 4 - q) (c := p) (d := 4 - p)
      (by decide) hq (by omega) hp (by omega) (Or.inl (Ne.symm hpq))
    rw [hzero_rhs, icoOmega_phase_sum_eq_zero hp hq hpq, mul_zero, add_zero]
    have ht1 : (0 : ℂ) ^ (4 - p) * (0 : ℂ) ^ (4 - q) = 0 := by
      by_cases hp4 : p = 4
      · rw [zero_pow (by omega : 4 - q ≠ 0), mul_zero]
      · rw [zero_pow (by omega : 4 - p ≠ 0), zero_mul]
    have ht2 : (0 : ℂ) ^ p * (0 : ℂ) ^ q = 0 := by
      by_cases hp0 : p = 0
      · rw [zero_pow (by omega : q ≠ 0), mul_zero]
      · rw [zero_pow hp0, zero_mul]
    have hlhs : (1 : ℂ) ^ p * (0 : ℂ) ^ (4 - p) * (1 : ℂ) ^ q * (0 : ℂ) ^ (4 - q) +
        (0 : ℂ) ^ p * (1 : ℂ) ^ (4 - p) * (0 : ℂ) ^ q * (1 : ℂ) ^ (4 - q) = 0 := by
      simp only [one_pow, one_mul, mul_one]; rw [ht1, ht2, add_zero]
    rw [hlhs, mul_zero]

/-- **Unconditional non-vacuity witness**: the 12-vertex regular icosahedron on `ℂ²` is an exact
(`ε = 0`) `(4, 4)`-design POVM. -/
theorem icosahedron_isExactFourDesignPOVM :
    IsApproxFourDesignPOVM 2 (by omega) 0 (fun _ : Fin 12 => (1 / 12 : ℝ)) icoState where
  nonneg _ := by norm_num
  sum_eq_one := by norm_num
  norm_eq_one := norm_icoState
  lower A _ := by
    have heq : (Matrix.trace (haarTensor4 2 (by omega) * A)).re =
        ∑ j : Fin 12, (1 / 12 : ℝ) * (Matrix.trace (tensor4Proj (icoState j) * A)).re := by
      rw [← icoState_tensor4_avg_eq_haarTensor4, Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
    rw [sub_zero, one_mul, heq]
  upper A _ := by
    have heq : (Matrix.trace (haarTensor4 2 (by omega) * A)).re =
        ∑ j : Fin 12, (1 / 12 : ℝ) * (Matrix.trace (tensor4Proj (icoState j) * A)).re := by
      rw [← icoState_tensor4_avg_eq_haarTensor4, Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
    rw [add_zero, one_mul, heq]

end IcosahedronWitness

end Papers.arxiv_0810_4840
