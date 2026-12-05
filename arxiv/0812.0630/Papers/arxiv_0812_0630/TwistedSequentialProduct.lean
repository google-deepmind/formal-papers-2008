module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liu Weihua, Wu Junde, "The Uniqueness
   Problem of Sequence Product on Operator Effect Algebra $\varepsilon (H)$", arXiv:0812.0630
   (v1), https://arxiv.org/abs/0812.0630, DOI: https://doi.org/10.1088/1751-8113/42/18/185206.
   Original paper copyright (c) 2008 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_0812_0630.BorelPower

import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import TauCeti.Analysis.InnerProductSpace.NormalOperator

/-!
# The Twisted Lüders Sequential Product on Quantum Effects

This module formalizes Section 4 of Liu Weihua and Wu Junde, *The Uniqueness Problem of Sequence
Product on Operator Effect Algebra $\mathcal{E}(H)$* (`arXiv:0812.0630v1`), in Lean with standard
axioms:

1. **Twisted Lüders products (`parametricTwistedProduct` and `twistedLudersProduct`)**: the
   $t$-parametric family $A \circ_t B = A^{1/2} A^{it} B A^{-it} A^{1/2}$ ($t \in \mathbb{R}$)
   and its $t = 1$ specialization $A \circ B = A^{1/2} A^i B A^{-i} A^{1/2}$, together with the
   operational Kraus factors `twistedKrausOp` ($A^{1/2} A^{it}$).
2. **Axioms (S1)–(S3) on arbitrary complex Hilbert spaces**: additivity in the second argument,
   left unit $I$, and zero-product symmetry for `parametricTwistedProduct` and
   `twistedLudersProduct`.
3. **Commutativity characterization in finite dimensions**: proof that
   $A \circ_t B = B \circ_t A \iff AB = BA$ when $\dim H < \infty$.
4. **Sequential product structure in finite dimensions**: proof that `parametricTwistedProduct t`
   and `twistedLudersProduct` satisfy all five axioms (S1)–(S5) (`IsSequentialProduct`) on every
   finite-dimensional complex Hilbert space.
5. **Two-dimensional explicit matrix formulas and negative answer to Gudder's problem**: explicit
   matrix representation `twoDimTwistedProduct` on 2-dimensional spaces, explicit non-Lüders
   witnesses on `EuclideanSpace ℂ (Fin 2)` and on every Hilbert space of dimension $\ge 2$, and
   trace-preserving Kraus sum identities.

## Main declarations

* `Papers.«arxiv-0812.0630».parametricTwistedProduct`
* `Papers.«arxiv-0812.0630».twistedLudersProduct`
* `Papers.«arxiv-0812.0630».parametricTwistedProduct_add`
* `Papers.«arxiv-0812.0630».one_parametricTwistedProduct`
* `Papers.«arxiv-0812.0630».comm_of_parametricTwistedProduct_eq_zero`
* `Papers.«arxiv-0812.0630».twistedLudersProduct_add`
* `Papers.«arxiv-0812.0630».one_twistedLudersProduct`
* `Papers.«arxiv-0812.0630».comm_of_twistedLudersProduct_eq_zero`
* `Papers.«arxiv-0812.0630».parametricTwistedProduct_comm_iff`
* `Papers.«arxiv-0812.0630».twistedLudersProduct_comm_iff`
* `Papers.«arxiv-0812.0630».isSequentialProduct_parametricTwistedProduct`
* `Papers.«arxiv-0812.0630».instIsSequentialProductTwisted`
* `Papers.«arxiv-0812.0630».twistedLudersProduct_matrix_of_finrank_two`
* `Papers.«arxiv-0812.0630».twoDimTwistedProduct`
* `Papers.«arxiv-0812.0630».twoDimTwistedProduct_eq_twistedLudersProduct`
* `Papers.«arxiv-0812.0630».exists_twistedLudersProduct_ne_ludersProduct_finTwo`
* `Papers.«arxiv-0812.0630».twistedLudersProduct_ne_ludersProduct_finTwo`
* `Papers.«arxiv-0812.0630».exists_twistedLudersProduct_ne_ludersProduct_of_two_le_finrank`
* `Papers.«arxiv-0812.0630».twistedKrausOp`
* `Papers.«arxiv-0812.0630».twistedKrausOp_mul_adjoint`
* `Papers.«arxiv-0812.0630».sum_twistedKrausOp_mul_adjoint`

## Source correspondence

`main.tex` (`arXiv:0812.0630v1`, Section 4):
* Twisted product $A \circ B = A^{1/2} A^i B A^{-i} A^{1/2}$ and $t$-parametric family
  (Remark 1): `parametricTwistedProduct`, `twistedLudersProduct`.
* Theorem 4.1: `parametricTwistedProduct_add`, `one_parametricTwistedProduct`,
  `comm_of_parametricTwistedProduct_eq_zero`, `twistedLudersProduct_add`,
  `one_twistedLudersProduct`, `comm_of_twistedLudersProduct_eq_zero`.
* Theorem 4.2: `parametricTwistedProduct_comm_iff`, `twistedLudersProduct_comm_iff`.
* Theorem 4.3: `isSequentialProduct_parametricTwistedProduct`, `instIsSequentialProductTwisted`.
* Corollary 4.4: `twistedLudersProduct_matrix_of_finrank_two`,
  `twistedLudersProduct_matrix_pos_of_finrank_two`,
  `twistedLudersProduct_matrix_left_pos_of_finrank_two`,
  `twistedLudersProduct_matrix_right_pos_of_finrank_two`,
  `twoDimTwistedProduct`, `twoDimTwistedProduct_eq_twistedLudersProduct`.
* Negative answer to Problem 1.1: `exists_twistedLudersProduct_ne_ludersProduct_finTwo`,
  `twistedLudersProduct_ne_ludersProduct_finTwo`,
  `exists_twistedLudersProduct_ne_ludersProduct_of_two_le_finrank`.
* Remark 2: `twistedKrausOp`, `twistedKrausOp_mul_adjoint`, `sum_twistedKrausOp_mul_adjoint`.
-/

namespace Papers.arxiv_0812_0630

open Filter Function MeasureTheory TauCeti Topology
open scoped ComplexOrder InnerProductSpace

@[expose] public section

section DefinitionsAndKraus

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The operational Kraus factor `K(t, A) = A^{1/2} A^{it}` associated with a quantum effect
`A` and real phase parameter `t`. -/
noncomputable def twistedKrausOp (t : ℝ) (A : QuantumEffect H) : H →L[ℂ] H :=
  CFC.sqrt (A : H →L[ℂ] H) ∘L complexPower A (t * Complex.I)

/-- The adjoint of `twistedKrausOp t A` is `A^{-it} A^{1/2}`. -/
theorem adjoint_twistedKrausOp (t : ℝ) (A : QuantumEffect H) :
    ContinuousLinearMap.adjoint (twistedKrausOp t A) =
      complexPower A ((-t) * Complex.I) ∘L CFC.sqrt (A : H →L[ℂ] H) := by
  have hs_sa : IsSelfAdjoint (CFC.sqrt (A : H →L[ℂ] H)) :=
    IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg _)
  rw [twistedKrausOp, ContinuousLinearMap.adjoint_comp, adjoint_complexPower_imag,
    ← ContinuousLinearMap.star_eq_adjoint, hs_sa.star_eq]

/-- For every quantum effect `A` and real `t`, `K(t, A) ∘L K(t, A)^* = A`. -/
theorem twistedKrausOp_mul_adjoint (t : ℝ) (A : QuantumEffect H) :
    twistedKrausOp t A ∘L ContinuousLinearMap.adjoint (twistedKrausOp t A) = A := by
  rw [adjoint_twistedKrausOp, twistedKrausOp]
  calc
    CFC.sqrt (A : H →L[ℂ] H) ∘L complexPower A (t * Complex.I) ∘L
        complexPower A ((-t) * Complex.I) ∘L CFC.sqrt (A : H →L[ℂ] H)
      = CFC.sqrt (A : H →L[ℂ] H) ∘L
          (complexPower A (t * Complex.I) ∘L complexPower A ((-t) * Complex.I)) ∘L
          CFC.sqrt (A : H →L[ℂ] H) := by rfl
    _ = CFC.sqrt (A : H →L[ℂ] H) ∘L rangeProj A ∘L CFC.sqrt (A : H →L[ℂ] H) := by
          rw [complexPower_imag_comp_neg]
    _ = (CFC.sqrt (A : H →L[ℂ] H) ∘L rangeProj A) ∘L CFC.sqrt (A : H →L[ℂ] H) := by rfl
    _ = CFC.sqrt (A : H →L[ℂ] H) ∘L CFC.sqrt (A : H →L[ℂ] H) := by
          rw [sqrt_comp_rangeProj]
    _ = A := by
          rw [← ContinuousLinearMap.mul_def, CFC.sqrt_mul_sqrt_self _ A.nonneg]

/-- Any finite resolution of the identity `∑ j, A j = 1` by quantum effects yields a resolution
`∑ j, K(t, A j) ∘L K(t, A j)^* = 1` by twisted Kraus operators. -/
theorem sum_twistedKrausOp_mul_adjoint {ι : Type*} [Fintype ι] (t : ℝ)
    (A : ι → QuantumEffect H) (hsum : (∑ j, (A j : H →L[ℂ] H)) = 1) :
    (∑ j, twistedKrausOp t (A j) ∘L
      ContinuousLinearMap.adjoint (twistedKrausOp t (A j))) = 1 := by
  simp_rw [twistedKrausOp_mul_adjoint, hsum]

/-- The `t`-parametric twisted Lüders product `A^{1/2} A^{it} B A^{-it} A^{1/2}` on
`QuantumEffect H`. -/
noncomputable def parametricTwistedProduct (t : ℝ) (A B : QuantumEffect H) :
    QuantumEffect H where
  toContinuousLinearMap :=
    CFC.sqrt (A : H →L[ℂ] H) ∘L complexPower A (t * Complex.I) ∘L
      (B : H →L[ℂ] H) ∘L complexPower A ((-t) * Complex.I) ∘L CFC.sqrt (A : H →L[ℂ] H)
  nonneg := by
    have hb_pos : (B : H →L[ℂ] H).IsPositive :=
      ContinuousLinearMap.nonneg_iff_isPositive.mp B.nonneg
    have hconj := hb_pos.conj_adjoint (twistedKrausOp t A)
    have heq : CFC.sqrt (A : H →L[ℂ] H) ∘L complexPower A (t * Complex.I) ∘L
        (B : H →L[ℂ] H) ∘L complexPower A ((-t) * Complex.I) ∘L CFC.sqrt (A : H →L[ℂ] H) =
        twistedKrausOp t A ∘L (B : H →L[ℂ] H) ∘L
          ContinuousLinearMap.adjoint (twistedKrausOp t A) := by
      rw [adjoint_twistedKrausOp, twistedKrausOp]
      rfl
    rw [heq]
    exact ContinuousLinearMap.nonneg_iff_isPositive.mpr hconj
  le_one := by
    have h1b_pos : (1 - (B : H →L[ℂ] H)).IsPositive :=
      ContinuousLinearMap.nonneg_iff_isPositive.mp (sub_nonneg.mpr B.le_one)
    have hconj := h1b_pos.conj_adjoint (twistedKrausOp t A)
    have hle : twistedKrausOp t A ∘L (B : H →L[ℂ] H) ∘L
        ContinuousLinearMap.adjoint (twistedKrausOp t A) ≤ (A : H →L[ℂ] H) := by
      rw [ContinuousLinearMap.le_def]
      convert hconj using 1
      ext x
      have hkraus : twistedKrausOp t A
          (ContinuousLinearMap.adjoint (twistedKrausOp t A) x) = (A : H →L[ℂ] H) x := by
        simpa [ContinuousLinearMap.comp_apply] using
          DFunLike.congr_fun (twistedKrausOp_mul_adjoint t A) x
      simp [hkraus, sub_eq_add_neg]
    have heq : CFC.sqrt (A : H →L[ℂ] H) ∘L complexPower A (t * Complex.I) ∘L
        (B : H →L[ℂ] H) ∘L complexPower A ((-t) * Complex.I) ∘L CFC.sqrt (A : H →L[ℂ] H) =
        twistedKrausOp t A ∘L (B : H →L[ℂ] H) ∘L
          ContinuousLinearMap.adjoint (twistedKrausOp t A) := by
      rw [adjoint_twistedKrausOp, twistedKrausOp]
      rfl
    rw [heq]
    exact hle.trans A.le_one

/-- Coercion of `parametricTwistedProduct t A B` to a continuous linear map. -/
@[simp, grind =]
theorem coe_parametricTwistedProduct (t : ℝ) (A B : QuantumEffect H) :
    ((parametricTwistedProduct t A B : QuantumEffect H) : H →L[ℂ] H) =
      CFC.sqrt (A : H →L[ℂ] H) ∘L complexPower A (t * Complex.I) ∘L
        (B : H →L[ℂ] H) ∘L complexPower A ((-t) * Complex.I) ∘L CFC.sqrt (A : H →L[ℂ] H) :=
  rfl

/-- At `t = 0`, `parametricTwistedProduct 0` reduces to the generalized Lüders product. -/
@[simp]
theorem parametricTwistedProduct_zero (A B : QuantumEffect H) :
    parametricTwistedProduct 0 A B = ludersProduct A B := by
  apply QuantumEffect.ext
  have hzero : ((0 : ℝ) : ℂ) * Complex.I = 0 := by simp
  have hneg : -((0 : ℝ) : ℂ) * Complex.I = 0 := by simp
  rw [coe_parametricTwistedProduct, coe_ludersProduct, hzero, hneg, complexPower_zero_exp]
  calc
    CFC.sqrt (A : H →L[ℂ] H) ∘L rangeProj A ∘L (B : H →L[ℂ] H) ∘L
        rangeProj A ∘L CFC.sqrt (A : H →L[ℂ] H)
      = (CFC.sqrt (A : H →L[ℂ] H) ∘L rangeProj A) ∘L (B : H →L[ℂ] H) ∘L
          (rangeProj A ∘L CFC.sqrt (A : H →L[ℂ] H)) := rfl
    _ = CFC.sqrt (A : H →L[ℂ] H) ∘L (B : H →L[ℂ] H) ∘L CFC.sqrt (A : H →L[ℂ] H) := by
          rw [sqrt_comp_rangeProj, rangeProj_comp_sqrt]

/-- The twisted Lüders sequential product `A ∘ B = A^{1/2} A^i B A^{-i} A^{1/2}` on
`QuantumEffect H`. -/
noncomputable def twistedLudersProduct (A B : QuantumEffect H) : QuantumEffect H :=
  parametricTwistedProduct 1 A B

/-- Coercion of `twistedLudersProduct A B` to a continuous linear map. -/
@[simp, grind =]
theorem coe_twistedLudersProduct (A B : QuantumEffect H) :
    ((twistedLudersProduct A B : QuantumEffect H) : H →L[ℂ] H) =
      CFC.sqrt (A : H →L[ℂ] H) ∘L complexPower A Complex.I ∘L
        (B : H →L[ℂ] H) ∘L complexPower A (-Complex.I) ∘L CFC.sqrt (A : H →L[ℂ] H) := by
  rw [twistedLudersProduct, coe_parametricTwistedProduct]
  have h1 : ((1 : ℝ) : ℂ) * Complex.I = Complex.I := by simp
  have h2 : -((1 : ℝ) : ℂ) * Complex.I = -Complex.I := by simp
  rw [h1, h2]

omit [CompleteSpace H] in
private lemma inner_self_eq_ofReal_norm_sq (v : H) :
    ⟪v, v⟫_ℂ = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
  rw [@inner_self_eq_norm_sq_to_K ℂ H _ _ _ v]; push_cast; rfl

private lemma inner_parametricTwistedProduct_self (t : ℝ) (A B : QuantumEffect H) (x : H) :
    ⟪x, (parametricTwistedProduct t A B : H →L[ℂ] H) x⟫_ℂ =
      ((‖CFC.sqrt (B : H →L[ℂ] H)
        (complexPower A ((-t) * Complex.I) (CFC.sqrt (A : H →L[ℂ] H) x))‖ ^ 2 : ℝ) : ℂ) := by
  let u := complexPower A ((-t) * Complex.I) (CFC.sqrt (A : H →L[ℂ] H) x)
  have hsB_sa : IsSelfAdjoint (CFC.sqrt (B : H →L[ℂ] H)) :=
    IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg _)
  have hadj : ContinuousLinearMap.adjoint
      (complexPower A ((-t) * Complex.I) ∘L CFC.sqrt (A : H →L[ℂ] H)) =
      CFC.sqrt (A : H →L[ℂ] H) ∘L complexPower A (t * Complex.I) := by
    have hU : complexPower A ((-t) * Complex.I) ∘L CFC.sqrt (A : H →L[ℂ] H) =
        ContinuousLinearMap.adjoint (twistedKrausOp t A) :=
      (adjoint_twistedKrausOp t A).symm
    rw [hU, ContinuousLinearMap.adjoint_adjoint, twistedKrausOp]
  have hsqB : CFC.sqrt (B : H →L[ℂ] H) (CFC.sqrt (B : H →L[ℂ] H) u) = (B : H →L[ℂ] H) u := by
    simpa [ContinuousLinearMap.mul_def] using
      DFunLike.congr_fun (CFC.sqrt_mul_sqrt_self _ B.nonneg) u
  calc
    ⟪x, (parametricTwistedProduct t A B : H →L[ℂ] H) x⟫_ℂ
      = ⟪x, ContinuousLinearMap.adjoint
          (complexPower A ((-t) * Complex.I) ∘L CFC.sqrt (A : H →L[ℂ] H))
          ((B : H →L[ℂ] H) u)⟫_ℂ := by
          rw [hadj, coe_parametricTwistedProduct]
          rfl
    _ = ⟪u, (B : H →L[ℂ] H) u⟫_ℂ :=
          ContinuousLinearMap.adjoint_inner_right _ x _
    _ = ⟪u, ContinuousLinearMap.adjoint (CFC.sqrt (B : H →L[ℂ] H))
          (CFC.sqrt (B : H →L[ℂ] H) u)⟫_ℂ := by
          rw [← ContinuousLinearMap.star_eq_adjoint, hsB_sa.star_eq, hsqB]
    _ = ⟪CFC.sqrt (B : H →L[ℂ] H) u, CFC.sqrt (B : H →L[ℂ] H) u⟫_ℂ :=
          ContinuousLinearMap.adjoint_inner_right _ u _
    _ = ((‖CFC.sqrt (B : H →L[ℂ] H) u‖ ^ 2 : ℝ) : ℂ) :=
          inner_self_eq_ofReal_norm_sq _

end DefinitionsAndKraus

section TheoremFourOne

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Additivity `(S1)` for `parametricTwistedProduct t` on orthogonal sums `B ⊕ C`. -/
theorem parametricTwistedProduct_add (t : ℝ) (A B C : QuantumEffect H)
    (hBC : (B : H →L[ℂ] H) + C ≤ 1) :
    (parametricTwistedProduct t A B : H →L[ℂ] H) + parametricTwistedProduct t A C =
      parametricTwistedProduct t A (B.add C hBC) := by
  simp only [coe_parametricTwistedProduct, QuantumEffect.coe_add, ← ContinuousLinearMap.mul_def,
    mul_add, add_mul]

/-- Additivity upper bound `(S1)` for `parametricTwistedProduct t`. -/
theorem parametricTwistedProduct_add_le_one (t : ℝ) (A B C : QuantumEffect H)
    (hBC : (B : H →L[ℂ] H) + C ≤ 1) :
    (parametricTwistedProduct t A B : H →L[ℂ] H) + parametricTwistedProduct t A C ≤ 1 := by
  rw [parametricTwistedProduct_add t A B C hBC]
  exact (parametricTwistedProduct t A (B.add C hBC)).le_one

/-- Left unit law `(S2)` for `parametricTwistedProduct t`: `1 ∘_t A = A`. -/
theorem one_parametricTwistedProduct (t : ℝ) (A : QuantumEffect H) :
    parametricTwistedProduct t 1 A = A := by
  apply QuantumEffect.ext
  have hneg : -(t : ℂ) * Complex.I = ((-t : ℝ) : ℂ) * Complex.I := by simp
  rw [coe_parametricTwistedProduct, QuantumEffect.coe_one, hneg, complexPower_one_imag t,
    complexPower_one_imag (-t)]
  simp [← ContinuousLinearMap.mul_def]

/-- Zero-product symmetry `(S3)` for `parametricTwistedProduct t` on arbitrary complex Hilbert
spaces `H`. -/
theorem comm_of_parametricTwistedProduct_eq_zero (t : ℝ) (A B : QuantumEffect H)
    (h : parametricTwistedProduct t A B = 0) :
    parametricTwistedProduct t A B = parametricTwistedProduct t B A := by
  have hsqrtB_U : ∀ y : H, CFC.sqrt (B : H →L[ℂ] H)
      (complexPower A ((-t) * Complex.I) (CFC.sqrt (A : H →L[ℂ] H) y)) = 0 := by
    intro y
    have hinner := inner_parametricTwistedProduct_self t A B y
    rw [h, QuantumEffect.coe_zero, zero_apply, inner_zero_right] at hinner
    have hnorm0 : ‖CFC.sqrt (B : H →L[ℂ] H)
        (complexPower A ((-t) * Complex.I) (CFC.sqrt (A : H →L[ℂ] H) y))‖ ^ 2 = 0 := by
      exact_mod_cast hinner.symm
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0)
  have hsqrtB_sqrtA : ∀ w : H, CFC.sqrt (B : H →L[ℂ] H) (CFC.sqrt (A : H →L[ℂ] H) w) = 0 := by
    intro w
    have hUw : complexPower A ((-t) * Complex.I)
        (CFC.sqrt (A : H →L[ℂ] H) (complexPower A (t * Complex.I) w)) =
        CFC.sqrt (A : H →L[ℂ] H) w := by
      calc
        complexPower A ((-t) * Complex.I)
            (CFC.sqrt (A : H →L[ℂ] H) (complexPower A (t * Complex.I) w))
          = CFC.sqrt (A : H →L[ℂ] H)
              (complexPower A ((-t) * Complex.I) (complexPower A (t * Complex.I) w)) := by
              rw [← mul_apply_eq_comp, (commute_sqrt_complexPower A ((-t) * Complex.I)).symm.eq,
                mul_apply_eq_comp]
        _ = CFC.sqrt (A : H →L[ℂ] H)
              ((complexPower A ((-t) * Complex.I) ∘L complexPower A (t * Complex.I)) w) := rfl
        _ = CFC.sqrt (A : H →L[ℂ] H) (rangeProj A w) := by
              rw [complexPower_neg_comp_imag]
        _ = (CFC.sqrt (A : H →L[ℂ] H) ∘L rangeProj A) w := rfl
        _ = CFC.sqrt (A : H →L[ℂ] H) w := by
              rw [sqrt_comp_rangeProj]
    rw [← hUw]
    exact hsqrtB_U _
  have hsqrtB_A : CFC.sqrt (B : H →L[ℂ] H) ∘L (A : H →L[ℂ] H) = 0 := by
    ext z
    have hsq : CFC.sqrt (A : H →L[ℂ] H) (CFC.sqrt (A : H →L[ℂ] H) z) = (A : H →L[ℂ] H) z := by
      simpa [ContinuousLinearMap.mul_def] using
        DFunLike.congr_fun (CFC.sqrt_mul_sqrt_self (A : H →L[ℂ] H) A.nonneg) z
    rw [ContinuousLinearMap.comp_apply, ← hsq, hsqrtB_sqrtA, zero_apply]
  have hA_sqrtB : (A : H →L[ℂ] H) ∘L CFC.sqrt (B : H →L[ℂ] H) = 0 := by
    have hsB_sa : IsSelfAdjoint (CFC.sqrt (B : H →L[ℂ] H)) :=
      IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg _)
    have hadj := congrArg ContinuousLinearMap.adjoint hsqrtB_A
    rw [ContinuousLinearMap.adjoint_comp, map_zero ContinuousLinearMap.adjoint,
      ← ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.star_eq_adjoint,
      A.isSelfAdjoint.star_eq, hsB_sa.star_eq] at hadj
    exact hadj
  rw [h]
  apply QuantumEffect.ext
  rw [QuantumEffect.coe_zero, coe_parametricTwistedProduct]
  have hcommB : complexPower B ((-t) * Complex.I) ∘L CFC.sqrt (B : H →L[ℂ] H) =
      CFC.sqrt (B : H →L[ℂ] H) ∘L complexPower B ((-t) * Complex.I) := by
    rw [← ContinuousLinearMap.mul_def, ← ContinuousLinearMap.mul_def,
      (commute_sqrt_complexPower B ((-t) * Complex.I)).eq]
  calc
    (0 : H →L[ℂ] H)
      = CFC.sqrt (B : H →L[ℂ] H) ∘L complexPower B (t * Complex.I) ∘L
          ((A : H →L[ℂ] H) ∘L CFC.sqrt (B : H →L[ℂ] H)) ∘L
          complexPower B ((-t) * Complex.I) := by
          simp only [hA_sqrtB, ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero]
    _ = CFC.sqrt (B : H →L[ℂ] H) ∘L complexPower B (t * Complex.I) ∘L
          (A : H →L[ℂ] H) ∘L complexPower B ((-t) * Complex.I) ∘L
          CFC.sqrt (B : H →L[ℂ] H) := by
          rw [ContinuousLinearMap.comp_assoc (A : H →L[ℂ] H), ← hcommB]

/-- Additivity `(S1)` for `twistedLudersProduct` on orthogonal sums `B ⊕ C`. -/
theorem twistedLudersProduct_add (A B C : QuantumEffect H)
    (hBC : (B : H →L[ℂ] H) + C ≤ 1) :
    (twistedLudersProduct A B : H →L[ℂ] H) + twistedLudersProduct A C =
      twistedLudersProduct A (B.add C hBC) :=
  parametricTwistedProduct_add 1 A B C hBC

/-- Left unit law `(S2)` for `twistedLudersProduct`: `1 ∘ A = A`. -/
theorem one_twistedLudersProduct (A : QuantumEffect H) :
    twistedLudersProduct 1 A = A :=
  one_parametricTwistedProduct 1 A

/-- Zero-product symmetry `(S3)` for `twistedLudersProduct` on arbitrary complex Hilbert
spaces `H`. -/
theorem comm_of_twistedLudersProduct_eq_zero (A B : QuantumEffect H)
    (h : twistedLudersProduct A B = 0) :
    twistedLudersProduct A B = twistedLudersProduct B A :=
  comm_of_parametricTwistedProduct_eq_zero 1 A B h

end TheoremFourOne

section TheoremFourTwo

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma commute_sqrt_of_commute {A : QuantumEffect H} {T : H →L[ℂ] H}
    (h : Commute (A : H →L[ℂ] H) T) :
    Commute (CFC.sqrt (A : H →L[ℂ] H)) T := by
  rw [CFC.sqrt]; exact Commute.cfcₙ_nnreal h NNReal.sqrt

private lemma commute_complexPower_of_commute (A : QuantumEffect H) {T : H →L[ℂ] H}
    (h : Commute (A : H →L[ℂ] H) T) (z : ℂ) :
    Commute (complexPower A z) T := by
  have := A.isStarNormal
  exact (((A : H →L[ℂ] H).forall_commute_borelCalculus_iff T).mpr h.symm _).symm

/-- When `A` and `B` commute as operators, `parametricTwistedProduct t A B = A ∘L B`. -/
theorem parametricTwistedProduct_of_commute (t : ℝ) {A B : QuantumEffect H}
    (hab : Commute (A : H →L[ℂ] H) B) :
    (parametricTwistedProduct t A B : H →L[ℂ] H) = (A : H →L[ℂ] H) ∘L (B : H →L[ℂ] H) := by
  have hsa : Commute (CFC.sqrt (A : H →L[ℂ] H)) (B : H →L[ℂ] H) :=
    commute_sqrt_of_commute hab
  have hpa : Commute (complexPower A ((-t) * Complex.I)) (B : H →L[ℂ] H) :=
    commute_complexPower_of_commute A hab ((-t) * Complex.I)
  rw [coe_parametricTwistedProduct]
  simp only [← ContinuousLinearMap.mul_def]
  calc
    CFC.sqrt (A : H →L[ℂ] H) * (complexPower A (t * Complex.I) *
        ((B : H →L[ℂ] H) * (complexPower A ((-t) * Complex.I) * CFC.sqrt (A : H →L[ℂ] H))))
      = CFC.sqrt (A : H →L[ℂ] H) * (complexPower A (t * Complex.I) *
          (((B : H →L[ℂ] H) * complexPower A ((-t) * Complex.I)) *
            CFC.sqrt (A : H →L[ℂ] H))) := by simp only [mul_assoc]
    _ = CFC.sqrt (A : H →L[ℂ] H) * (complexPower A (t * Complex.I) *
          ((complexPower A ((-t) * Complex.I) * (B : H →L[ℂ] H)) *
            CFC.sqrt (A : H →L[ℂ] H))) := by rw [hpa.symm.eq]
    _ = CFC.sqrt (A : H →L[ℂ] H) * ((complexPower A (t * Complex.I) *
          complexPower A ((-t) * Complex.I)) *
          ((B : H →L[ℂ] H) * CFC.sqrt (A : H →L[ℂ] H))) := by simp only [mul_assoc]
    _ = CFC.sqrt (A : H →L[ℂ] H) *
          (rangeProj A * ((B : H →L[ℂ] H) * CFC.sqrt (A : H →L[ℂ] H))) := by
          rw [ContinuousLinearMap.mul_def (complexPower A _), complexPower_imag_comp_neg]
    _ = (CFC.sqrt (A : H →L[ℂ] H) * rangeProj A) *
          ((B : H →L[ℂ] H) * CFC.sqrt (A : H →L[ℂ] H)) := by simp only [mul_assoc]
    _ = CFC.sqrt (A : H →L[ℂ] H) * ((B : H →L[ℂ] H) * CFC.sqrt (A : H →L[ℂ] H)) := by
          rw [ContinuousLinearMap.mul_def (CFC.sqrt (A : H →L[ℂ] H)), sqrt_comp_rangeProj]
    _ = CFC.sqrt (A : H →L[ℂ] H) * (CFC.sqrt (A : H →L[ℂ] H) * (B : H →L[ℂ] H)) := by
          rw [hsa.symm.eq]
    _ = (CFC.sqrt (A : H →L[ℂ] H) * CFC.sqrt (A : H →L[ℂ] H)) * (B : H →L[ℂ] H) := by
          simp only [mul_assoc]
    _ = (A : H →L[ℂ] H) * (B : H →L[ℂ] H) := by
          rw [CFC.sqrt_mul_sqrt_self _ A.nonneg]

private lemma spectral_diag_effect [FiniteDimensional ℂ H] (A : QuantumEffect H) :
    ∃ (e : OrthonormalBasis (Fin (Module.finrank ℂ H)) ℂ H)
      (lam : Fin (Module.finrank ℂ H) → ℝ),
      (∀ j, 0 ≤ lam j ∧ lam j ≤ 1) ∧
      (∀ j, (A : H →L[ℂ] H) (e j) = (lam j : ℂ) • e j) := by
  let T : Unit → H →ₗ[ℂ] H := fun _ => ((A : H →L[ℂ] H) : H →ₗ[ℂ] H)
  have hT : ∀ i, IsStarNormal (T i) := fun _ =>
    ((LinearMap.isSymmetric_iff_isSelfAdjoint _).mp
      (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp A.isSelfAdjoint)).isStarNormal
  have hC : Pairwise (Commute on T) := fun _ _ hne => absurd rfl hne
  obtain ⟨e, μ, he⟩ := TauCeti.exists_orthonormalBasis_apply_eq_smul_of_pairwise_commute
    T hT hC (Fintype.card_fin _)
  have hspec : ∀ j, μ () j ∈ spectrum ℂ (A : H →L[ℂ] H) := by
    intro j
    rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one]
    intro hunit
    obtain ⟨u, hu⟩ := hunit.exists_left_inv
    have h1 : (u * (μ () j • (1 : H →L[ℂ] H) - A)) (e j) = e j := by
      rw [hu, one_apply_eq_self]
    have h2 : (u * (μ () j • (1 : H →L[ℂ] H) - A)) (e j) = 0 := by
      have haj : (A : H →L[ℂ] H) (e j) = μ () j • e j := he () j
      rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, sub_apply, smul_apply,
        one_apply_eq_self, haj, sub_self, map_zero]
    exact e.orthonormal.ne_zero j (h1.symm.trans h2)
  refine ⟨e, fun j => (μ () j).re, fun j => ?_, fun j => ?_⟩
  · obtain ⟨_, h0, h1⟩ := spectrum_subset_Icc A (hspec j)
    exact ⟨h0, h1⟩
  · obtain ⟨hre, _, _⟩ := spectrum_subset_Icc A (hspec j)
    have haj : (A : H →L[ℂ] H) (e j) = μ () j • e j := he () j
    rw [haj, hre]

private lemma a_max_sub_nonneg (A : QuantumEffect H)
    (e : OrthonormalBasis (Fin (Module.finrank ℂ H)) ℂ H)
    (lam : Fin (Module.finrank ℂ H) → ℝ)
    (hA : ∀ j, (A : H →L[ℂ] H) (e j) = (lam j : ℂ) • e j)
    (a_max : ℝ) (hle : ∀ j, lam j ≤ a_max) :
    0 ≤ (a_max : ℂ) • (1 : H →L[ℂ] H) - (A : H →L[ℂ] H) := by
  let D : H →L[ℂ] H := (a_max : ℂ) • (1 : H →L[ℂ] H) - (A : H →L[ℂ] H)
  have hD_sa : IsSelfAdjoint D := by
    refine IsSelfAdjoint.sub ?_ A.isSelfAdjoint
    rw [IsSelfAdjoint, star_smul, star_one, Complex.star_def, Complex.conj_ofReal]
  rw [ContinuousLinearMap.nonneg_iff_isPositive]
  refine ⟨ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hD_sa, fun x => ?_⟩
  · have hx : ∑ j, ⟪e j, x⟫_ℂ • e j = x := e.sum_repr' x
    have hDx : D x = ∑ j, ((a_max - lam j : ℝ) : ℂ) • (⟪e j, x⟫_ℂ • e j) := by
      conv_lhs => rw [← hx]
      simp only [D, sub_apply, smul_apply, one_apply_eq_self, map_sum, map_smul, hA, smul_sub]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_smul, smul_smul, smul_smul, ← sub_smul, Complex.ofReal_sub]
      congr 1
      ring
    have hinner : ⟪x, D x⟫_ℂ =
        ∑ j, ((a_max - lam j : ℝ) : ℂ) * (star ⟪e j, x⟫_ℂ * ⟪e j, x⟫_ℂ) := by
      have h1 : ⟪x, D x⟫_ℂ = ⟪∑ j, ⟪e j, x⟫_ℂ • e j,
          ∑ j, ((a_max - lam j : ℝ) : ℂ) • (⟪e j, x⟫_ℂ • e j)⟫_ℂ := by
        rw [hDx]; nth_rw 1 [← hx]
      rw [h1]
      simp_rw [sum_inner, inner_sum, inner_smul_left, inner_smul_right, e.inner_eq_ite]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_eq_single j]
      · simp only [↓reduceIte, mul_one, starRingEnd_apply]
        ring
      · intro k _ hkj
        simp [hkj.symm]
      · intro hj
        exact absurd (Finset.mem_univ j) hj
    have hinner_symm : ⟪D x, x⟫_ℂ = ⟪x, D x⟫_ℂ :=
      ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hD_sa x x
    rw [ContinuousLinearMap.reApplyInnerSelf_apply,
      show ((a_max : ℂ) • (1 : H →L[ℂ] H) - (A : H →L[ℂ] H)) x = D x from rfl,
      hinner_symm, hinner, map_sum]
    refine Finset.sum_nonneg fun j _ => ?_
    have hprod : star ⟪e j, x⟫_ℂ * ⟪e j, x⟫_ℂ = ((‖⟪e j, x⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hprod, ← Complex.ofReal_mul]
    simp only [RCLike.re_to_complex, Complex.ofReal_re]
    exact mul_nonneg (sub_nonneg.mpr (hle j)) (sq_nonneg _)

private lemma inner_self_nonneg_eq_norm_sq_sqrt (T : H →L[ℂ] H) (hT : 0 ≤ T) (x : H) :
    ((‖CFC.sqrt T x‖ ^ 2 : ℝ) : ℂ) = ⟪x, T x⟫_ℂ := by
  have hs_sa : IsSelfAdjoint (CFC.sqrt T) := IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg _)
  have hsq : CFC.sqrt T (CFC.sqrt T x) = T x := by
    simpa [ContinuousLinearMap.mul_def] using
      DFunLike.congr_fun (CFC.sqrt_mul_sqrt_self T hT) x
  calc
    ((‖CFC.sqrt T x‖ ^ 2 : ℝ) : ℂ) = ⟪CFC.sqrt T x, CFC.sqrt T x⟫_ℂ :=
          (inner_self_eq_ofReal_norm_sq _).symm
    _ = ⟪x, ContinuousLinearMap.adjoint (CFC.sqrt T) (CFC.sqrt T x)⟫_ℂ :=
          (ContinuousLinearMap.adjoint_inner_right _ x _).symm
    _ = ⟪x, T x⟫_ℂ := by
          rw [← ContinuousLinearMap.star_eq_adjoint, hs_sa.star_eq, hsq]

private lemma maxEigenspace_K_invariant [FiniteDimensional ℂ H] (t : ℝ)
    (A B : QuantumEffect H)
    (hcomm : parametricTwistedProduct t A B = parametricTwistedProduct t B A)
    (a_max : ℝ) (ha_pos : 0 < a_max)
    (hD : 0 ≤ (a_max : ℂ) • (1 : H →L[ℂ] H) - (A : H →L[ℂ] H))
    {v : H} (hv : (A : H →L[ℂ] H) v = (a_max : ℂ) • v) :
    let w := complexPower B ((-t) * Complex.I) (CFC.sqrt (B : H →L[ℂ] H) v)
    (A : H →L[ℂ] H) w = (a_max : ℂ) • w := by
  intro w
  let D : H →L[ℂ] H := (a_max : ℂ) • (1 : H →L[ℂ] H) - (A : H →L[ℂ] H)
  have hABv : (parametricTwistedProduct t A B : H →L[ℂ] H) v =
      (parametricTwistedProduct t B A : H →L[ℂ] H) v :=
    DFunLike.congr_fun (congrArg QuantumEffect.toContinuousLinearMap hcomm) v
  let c : ℂ := scalarPowerFun ((-t) * Complex.I) a_max * (Real.sqrt a_max : ℂ)
  have hUAv : complexPower A ((-t) * Complex.I) (CFC.sqrt (A : H →L[ℂ] H) v) = c • v := by
    rw [sqrt_apply_of_apply_eq_smul A a_max ha_pos.le v hv, map_smul,
      complexPower_apply_of_apply_eq_smul A a_max v hv, smul_smul, mul_comm]
  have hnorm_c : ((‖c‖ ^ 2 : ℝ) : ℂ) = (a_max : ℂ) := by
    have hneg : -(t : ℂ) * Complex.I = ((-t : ℝ) : ℂ) * Complex.I := by simp
    have hr : ‖c‖ ^ 2 = a_max := by
      dsimp only [c]
      rw [norm_mul, hneg, norm_scalarPowerFun_imag_of_pos ha_pos, one_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt ha_pos.le]
    exact_mod_cast hr
  have hLHS : ⟪v, (parametricTwistedProduct t A B : H →L[ℂ] H) v⟫_ℂ =
      (a_max : ℂ) * ((‖CFC.sqrt (B : H →L[ℂ] H) v‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_parametricTwistedProduct_self, hUAv, map_smul, norm_smul,
      mul_pow, Complex.ofReal_mul, hnorm_c]
  have hRHS : ⟪v, (parametricTwistedProduct t B A : H →L[ℂ] H) v⟫_ℂ =
      ⟪w, (A : H →L[ℂ] H) w⟫_ℂ := by
    rw [inner_parametricTwistedProduct_self]
    exact inner_self_nonneg_eq_norm_sq_sqrt A A.nonneg w
  have hw_norm : ((‖w‖ ^ 2 : ℝ) : ℂ) = ((‖CFC.sqrt (B : H →L[ℂ] H) v‖ ^ 2 : ℝ) : ℂ) := by
    have hadjB : ContinuousLinearMap.adjoint (complexPower B ((-t) * Complex.I)) =
        complexPower B (t * Complex.I) := by
      have hneg : -(t : ℂ) * Complex.I = ((-t : ℝ) : ℂ) * Complex.I := by simp
      have hpos : -((-t : ℝ) : ℂ) * Complex.I = (t : ℂ) * Complex.I := by simp
      rw [hneg, adjoint_complexPower_imag, hpos]
    calc
      ((‖w‖ ^ 2 : ℝ) : ℂ) = ⟪w, w⟫_ℂ := (inner_self_eq_ofReal_norm_sq w).symm
      _ = ⟪CFC.sqrt (B : H →L[ℂ] H) v, ContinuousLinearMap.adjoint
            (complexPower B ((-t) * Complex.I)) w⟫_ℂ :=
            (ContinuousLinearMap.adjoint_inner_right _ _ _).symm
      _ = ⟪CFC.sqrt (B : H →L[ℂ] H) v,
            (complexPower B (t * Complex.I) ∘L complexPower B ((-t) * Complex.I))
              (CFC.sqrt (B : H →L[ℂ] H) v)⟫_ℂ := by rw [hadjB]; rfl
      _ = ⟪CFC.sqrt (B : H →L[ℂ] H) v,
            (rangeProj B ∘L CFC.sqrt (B : H →L[ℂ] H)) v⟫_ℂ := by
            rw [complexPower_imag_comp_neg]; rfl
      _ = ⟪CFC.sqrt (B : H →L[ℂ] H) v, CFC.sqrt (B : H →L[ℂ] H) v⟫_ℂ := by
            rw [rangeProj_comp_sqrt]
      _ = ((‖CFC.sqrt (B : H →L[ℂ] H) v‖ ^ 2 : ℝ) : ℂ) :=
            inner_self_eq_ofReal_norm_sq _
  have hDw_inner : ⟪w, D w⟫_ℂ = 0 := by
    have hAw : ⟪w, (A : H →L[ℂ] H) w⟫_ℂ =
        (a_max : ℂ) * ((‖CFC.sqrt (B : H →L[ℂ] H) v‖ ^ 2 : ℝ) : ℂ) := by
      rw [← hRHS, ← hABv, hLHS]
    calc
      ⟪w, D w⟫_ℂ = ⟪w, (a_max : ℂ) • w - (A : H →L[ℂ] H) w⟫_ℂ := rfl
      _ = (a_max : ℂ) * ((‖w‖ ^ 2 : ℝ) : ℂ) - ⟪w, (A : H →L[ℂ] H) w⟫_ℂ := by
            rw [inner_sub_right, inner_smul_right, inner_self_eq_ofReal_norm_sq w]
      _ = 0 := by rw [hAw, hw_norm, sub_self]
  have hsqrtD_w : CFC.sqrt D w = 0 := by
    have hnsq : ((‖CFC.sqrt D w‖ ^ 2 : ℝ) : ℂ) = 0 :=
      (inner_self_nonneg_eq_norm_sq_sqrt D hD w).trans hDw_inner
    have hnsq' : ‖CFC.sqrt D w‖ ^ 2 = 0 := by exact_mod_cast hnsq
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnsq')
  have hDw : D w = 0 := by
    have hsq : CFC.sqrt D (CFC.sqrt D w) = D w := by
      simpa [ContinuousLinearMap.mul_def] using
        DFunLike.congr_fun (CFC.sqrt_mul_sqrt_self D hD) w
    rw [← hsq, hsqrtD_w, map_zero]
  exact sub_eq_zero.mp (neg_inj.mp (by simpa [D, neg_sub] using hDw))

private lemma maxEigenspace_B_invariant [FiniteDimensional ℂ H] (t : ℝ)
    (A B : QuantumEffect H)
    (hcomm : parametricTwistedProduct t A B = parametricTwistedProduct t B A)
    (a_max : ℝ) (ha_pos : 0 < a_max)
    (hD : 0 ≤ (a_max : ℂ) • (1 : H →L[ℂ] H) - (A : H →L[ℂ] H))
    {v : H} (hv : (A : H →L[ℂ] H) v = (a_max : ℂ) • v) :
    (A : H →L[ℂ] H) ((B : H →L[ℂ] H) v) = (a_max : ℂ) • (B : H →L[ℂ] H) v := by
  let V : Submodule ℂ H := LinearMap.ker ((A : H →ₗ[ℂ] H) - (a_max : ℂ) • LinearMap.id)
  have hvV : v ∈ V := by simp [V, LinearMap.mem_ker, hv]
  let K : H →L[ℂ] H := complexPower B ((-t) * Complex.I) ∘L CFC.sqrt (B : H →L[ℂ] H)
  have hKV : ∀ u ∈ V, K u ∈ V := by
    intro u hu
    have hu' : (A : H →L[ℂ] H) u = (a_max : ℂ) • u := by
      simpa [V, LinearMap.mem_ker, sub_eq_zero] using hu
    simpa [V, K, LinearMap.mem_ker, sub_eq_zero] using
      maxEigenspace_K_invariant t A B hcomm a_max ha_pos hD hu'
  have hpolyV : ∀ (p : Polynomial ℂ) (u : H), u ∈ V → Polynomial.aeval K p u ∈ V := by
    intro p
    induction p using Polynomial.induction_on with
    | C a => intro u hu; simpa [Algebra.algebraMap_eq_smul_one] using V.smul_mem a hu
    | add p q hp hq => intro u hu; simpa [map_add] using V.add_mem (hp u hu) (hq u hu)
    | monomial n a hn =>
        intro u hu
        rw [pow_succ, ← mul_assoc, map_mul, mul_apply_eq_comp, Polynomial.aeval_X]
        exact hn (K u) (hKV u hu)
  obtain ⟨f, nu, hnu_mem, hBf⟩ := spectral_diag_effect B
  let c : Fin (Module.finrank ℂ H) → ℂ := fun m =>
    scalarPowerFun ((-t) * Complex.I) (nu m) * (Real.sqrt (nu m) : ℂ)
  have hKf : ∀ m, K (f m) = c m • f m := fun m => by
    dsimp only [K]
    rw [ContinuousLinearMap.comp_apply,
      sqrt_apply_of_apply_eq_smul B (nu m) (hnu_mem m).1 (f m) (hBf m),
      map_smul, complexPower_apply_of_apply_eq_smul B (nu m) (f m) (hBf m),
      smul_smul, mul_comm]
  have hc_norm : ∀ m, ((‖c m‖ ^ 2 : ℝ) : ℂ) = (nu m : ℂ) := by
    intro m
    rcases eq_or_lt_of_le (hnu_mem m).1 with hm0 | hm_pos
    · simp [c, ← hm0]
    · have hneg : -(t : ℂ) * Complex.I = ((-t : ℝ) : ℂ) * Complex.I := by simp
      have hr : ‖c m‖ ^ 2 = nu m := by
        dsimp only [c]
        rw [norm_mul, hneg, norm_scalarPowerFun_imag_of_pos hm_pos, one_mul, Complex.norm_real,
          Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (hnu_mem m).1]
      exact_mod_cast hr
  have hpoly_f : ∀ (p : Polynomial ℂ) (m : Fin (Module.finrank ℂ H)),
      Polynomial.aeval K p (f m) = Polynomial.eval (c m) p • f m := by
    intro p
    induction p using Polynomial.induction_on with
    | C a => intro m; simp [Algebra.algebraMap_eq_smul_one]
    | add p q hp hq => intro m; simp [map_add, hp m, hq m, add_smul]
    | monomial n a hn =>
        intro m
        rw [pow_succ, ← mul_assoc, map_mul, mul_apply_eq_comp, Polynomial.aeval_X,
          hKf m, map_smul, hn m, smul_smul]
        simp only [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_pow]
        congr 1
        ring
  let S : Finset ℂ := Finset.univ.image c
  let P : ℂ → Polynomial ℂ := fun γ =>
    ∏ δ ∈ S.erase γ, (Polynomial.X - Polynomial.C δ)
  have hd_ne : ∀ γ ∈ S, Polynomial.eval γ (P γ) ≠ 0 := by
    intro γ _
    rw [Polynomial.eval_prod, Finset.prod_ne_zero_iff]
    intro δ hδ
    rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    exact sub_ne_zero.mpr (Finset.ne_of_mem_erase hδ).symm
  have hP_eval_ne : ∀ {m : Fin (Module.finrank ℂ H)} {γ : ℂ},
      c m ≠ γ → Polynomial.eval (c m) (P γ) = 0 := by
    intro m γ hne
    rw [Polynomial.eval_prod]
    refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne, Finset.mem_image_of_mem c
      (Finset.mem_univ m)⟩) ?_
    simp
  have hv_expand : ∑ m, ⟪f m, v⟫_ℂ • f m = v := f.sum_repr' v
  have hBv_decomp : (B : H →L[ℂ] H) v =
      ∑ γ ∈ S, ((‖γ‖ ^ 2 : ℝ) : ℂ) •
        ((Polynomial.eval γ (P γ))⁻¹ • Polynomial.aeval K (P γ) v) := by
    have h1 : ∀ γ ∈ S,
        (B : H →L[ℂ] H) (Polynomial.aeval K (P γ) v) =
          ((‖γ‖ ^ 2 : ℝ) : ℂ) • Polynomial.aeval K (P γ) v := by
      intro γ _
      conv_lhs => rw [← hv_expand]
      conv_rhs => rw [← hv_expand]
      simp only [map_sum, map_smul, hpoly_f, hBf, Finset.smul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      by_cases hcm : c m = γ
      · simp_rw [smul_smul]
        rw [← hc_norm m, hcm]
        congr 1
        ring
      · simp [hP_eval_ne hcm]
    have h2 : ∑ γ ∈ S, (Polynomial.eval γ (P γ))⁻¹ • Polynomial.aeval K (P γ) v = v := by
      conv_lhs => arg 2; ext γ; rw [← hv_expand, map_sum]
      simp_rw [map_smul, hpoly_f, Finset.smul_sum]
      rw [Finset.sum_comm]
      conv_rhs => rw [← hv_expand]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.sum_eq_single (c m)]
      · rw [smul_smul, smul_smul, mul_right_comm, inv_mul_cancel₀ (hd_ne (c m)
          (Finset.mem_image_of_mem c (Finset.mem_univ m))), one_mul]
      · intro γ _ hγ; rw [hP_eval_ne hγ.symm, zero_smul, smul_zero, smul_zero]
      · intro hm; exact absurd (Finset.mem_image_of_mem c (Finset.mem_univ m)) hm
    calc
      (B : H →L[ℂ] H) v
        = (B : H →L[ℂ] H)
            (∑ γ ∈ S, (Polynomial.eval γ (P γ))⁻¹ • Polynomial.aeval K (P γ) v) := by rw [h2]
      _ = ∑ γ ∈ S, (Polynomial.eval γ (P γ))⁻¹ •
            (B : H →L[ℂ] H) (Polynomial.aeval K (P γ) v) := by simp only [map_sum, map_smul]
      _ = ∑ γ ∈ S, ((‖γ‖ ^ 2 : ℝ) : ℂ) •
            ((Polynomial.eval γ (P γ))⁻¹ • Polynomial.aeval K (P γ) v) := by
            refine Finset.sum_congr rfl fun γ hγ => ?_; rw [h1 γ hγ, smul_comm]
  have hBvV : (B : H →L[ℂ] H) v ∈ V := by
    rw [hBv_decomp]
    exact V.sum_mem fun γ _ => V.smul_mem _ (V.smul_mem _ (hpolyV (P γ) v hvV))
  simpa [V, LinearMap.mem_ker, sub_eq_zero] using hBvV

private lemma isStarProjection_starProjection [FiniteDimensional ℂ H] (V : Submodule ℂ H) :
    IsStarProjection V.starProjection := by
  let P : H →L[ℂ] H := V.starProjection
  have hPV : ∀ z : H, P z ∈ V := fun z => by
    rw [Submodule.starProjection_apply]; exact Submodule.coe_mem _
  refine ⟨?_, ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr fun x y => ?_⟩
  · ext x; change P (P x) = P x; rw [Submodule.starProjection_eq_self_iff.mpr (hPV x)]
  · have h1 : ∀ x y : H, ⟪y - P y, P x⟫_ℂ = 0 := fun x y =>
      Submodule.starProjection_inner_eq_zero y (P x) (hPV x)
    calc
      ⟪P x, y⟫_ℂ = ⟪P x, P y + (y - P y)⟫_ℂ := by rw [add_sub_cancel]
      _ = ⟪P x, P y⟫_ℂ := by
            rw [inner_add_right, ← inner_conj_symm (P x) (y - P y), h1, map_zero, add_zero]
      _ = ⟪P x + (x - P x), P y⟫_ℂ := by
            rw [inner_add_left, h1, add_zero]
      _ = ⟪x, P y⟫_ℂ := by rw [add_sub_cancel]

private lemma commute_starProjection_of_invariant [FiniteDimensional ℂ H]
    (V : Submodule ℂ H) (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) (hinv : ∀ v ∈ V, T v ∈ V) :
    Commute V.starProjection T := by
  let P : H →L[ℂ] H := V.starProjection
  have hP_sa : IsSelfAdjoint P := (isStarProjection_starProjection V).isSelfAdjoint
  have hPTP : P ∘L T ∘L P = T ∘L P := by
    ext x
    exact Submodule.starProjection_eq_self_iff.mpr
      (hinv (P x) (by rw [Submodule.starProjection_apply]; exact Submodule.coe_mem _))
  have hadj := congrArg ContinuousLinearMap.adjoint hPTP
  rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
    ← ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.star_eq_adjoint,
    hP_sa.star_eq, hT.star_eq] at hadj
  rw [Commute, SemiconjBy, ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def]
  exact hadj.symm.trans hPTP

private lemma complexPower_of_isStarProjection [FiniteDimensional ℂ H]
    (P : H →L[ℂ] H) (hP : IsStarProjection P) (z : ℂ) :
    complexPower (QuantumEffect.ofProjection P hP) z = P := by
  let Peff := QuantumEffect.ofProjection P hP
  ext x
  have hP1 : (Peff : H →L[ℂ] H) (P x) = (1 : ℂ) • P x := by
    rw [QuantumEffect.coe_ofProjection, one_smul, ← ContinuousLinearMap.comp_apply,
      ← ContinuousLinearMap.mul_def, hP.isIdempotentElem]
  have hP0 : (Peff : H →L[ℂ] H) (x - P x) = (0 : ℂ) • (x - P x) := by
    rw [QuantumEffect.coe_ofProjection, zero_smul, map_sub, ← ContinuousLinearMap.comp_apply,
      ← ContinuousLinearMap.mul_def, hP.isIdempotentElem, sub_self]
  conv_lhs => rw [← add_sub_cancel (P x) x]
  rw [map_add, complexPower_apply_of_apply_eq_smul Peff 1 (P x) hP1 z,
    complexPower_apply_of_apply_eq_smul Peff 0 (x - P x) hP0 z,
    scalarPowerFun_one, scalarPowerFun_zero, one_smul, zero_smul, add_zero]

private lemma commute_of_parametricTwistedProduct_eq_aux [FiniteDimensional ℂ H] (t : ℝ) :
    ∀ (n : ℕ) (A B : QuantumEffect H),
      Module.finrank ℂ (LinearMap.range (A : H →ₗ[ℂ] H)) ≤ n →
      parametricTwistedProduct t A B = parametricTwistedProduct t B A →
      Commute (A : H →L[ℂ] H) B := by
  intro n
  induction n with
  | zero =>
      intro A B hn _
      have hrange : LinearMap.range (A : H →ₗ[ℂ] H) = ⊥ :=
        Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hn)
      have hA0 : (A : H →L[ℂ] H) = 0 := by
        ext x
        have hx : (A : H →L[ℂ] H) x ∈ LinearMap.range (A : H →ₗ[ℂ] H) :=
          LinearMap.mem_range_self _ x
        rwa [hrange, Submodule.mem_bot] at hx
      rw [hA0]
      exact Commute.zero_left _
  | succ n ih =>
      intro A B hn hcomm
      by_cases hA0 : (A : H →L[ℂ] H) = 0
      · rw [hA0]
        exact Commute.zero_left _
      · obtain ⟨e, lam, hlam_mem, hAe⟩ := spectral_diag_effect A
        have hpos_fin : 0 < Module.finrank ℂ H := by
          by_contra hle
          have hsub : Subsingleton H := Module.finrank_zero_iff.mp (Nat.eq_zero_of_not_pos hle)
          exact hA0 (Subsingleton.elim _ _)
        let S_lam : Finset ℝ := Finset.univ.image lam
        have hS_ne : S_lam.Nonempty :=
          Finset.Nonempty.image ⟨⟨0, hpos_fin⟩, Finset.mem_univ _⟩ lam
        let a_max : ℝ := S_lam.max' hS_ne
        have ha_mem : a_max ∈ S_lam := Finset.max'_mem S_lam hS_ne
        obtain ⟨j₀, _, hj₀⟩ := Finset.mem_image.mp ha_mem
        have ha_le : ∀ j, lam j ≤ a_max := fun j =>
          Finset.le_max' S_lam (lam j) (Finset.mem_image_of_mem lam (Finset.mem_univ j))
        have ha_pos : 0 < a_max := by
          refine lt_of_le_of_ne (hj₀ ▸ (hlam_mem j₀).1) ?_
          intro hzero
          apply hA0
          ext x
          rw [← e.sum_repr' x, map_sum, zero_apply]
          refine Finset.sum_eq_zero fun j _ => ?_
          have hj_eq : lam j = 0 := le_antisymm (hzero ▸ ha_le j) (hlam_mem j).1
          rw [map_smul, hAe j, hj_eq, Complex.ofReal_zero, zero_smul, smul_zero]
        have hD : 0 ≤ (a_max : ℂ) • (1 : H →L[ℂ] H) - (A : H →L[ℂ] H) :=
          a_max_sub_nonneg A e lam hAe a_max ha_le
        let V : Submodule ℂ H := LinearMap.ker ((A : H →ₗ[ℂ] H) - (a_max : ℂ) • LinearMap.id)
        have hV_A : ∀ v ∈ V, (A : H →L[ℂ] H) v ∈ V := by
          intro v hv
          have hv' : (A : H →L[ℂ] H) v = (a_max : ℂ) • v := by
            simpa [V, LinearMap.mem_ker, sub_eq_zero] using hv
          simp [V, LinearMap.mem_ker, hv']
        have hV_B : ∀ v ∈ V, (B : H →L[ℂ] H) v ∈ V := by
          intro v hv
          have hv' : (A : H →L[ℂ] H) v = (a_max : ℂ) • v := by
            simpa [V, LinearMap.mem_ker, sub_eq_zero] using hv
          simpa [V, LinearMap.mem_ker, sub_eq_zero] using
            maxEigenspace_B_invariant t A B hcomm a_max ha_pos hD hv'
        let P_V : H →L[ℂ] H := V.starProjection
        let P_perp : H →L[ℂ] H := 1 - P_V
        have hP_V : IsStarProjection P_V := isStarProjection_starProjection V
        have hP_perp : IsStarProjection P_perp := hP_V.one_sub
        have hcomm_VA : Commute P_V (A : H →L[ℂ] H) :=
          commute_starProjection_of_invariant V A A.isSelfAdjoint hV_A
        have hcomm_VB : Commute P_V (B : H →L[ℂ] H) :=
          commute_starProjection_of_invariant V B B.isSelfAdjoint hV_B
        have hcomm_perpA : Commute P_perp (A : H →L[ℂ] H) :=
          (Commute.one_left (A : H →L[ℂ] H)).sub_left hcomm_VA
        have hcomm_perpB : Commute P_perp (B : H →L[ℂ] H) :=
          (Commute.one_left (B : H →L[ℂ] H)).sub_left hcomm_VB
        let P_perp_eff : QuantumEffect H := QuantumEffect.ofProjection P_perp hP_perp
        let A₀ : QuantumEffect H := mulEffect P_perp_eff A hcomm_perpA
        have hsqrt_perp : CFC.sqrt P_perp = P_perp :=
          CFC.sqrt_unique hP_perp.isIdempotentElem
            (ContinuousLinearMap.nonneg_iff_isPositive.mpr (.of_isStarProjection hP_perp))
        have hA₀_mul : (A₀ : H →L[ℂ] H) = (P_perp_eff : H →L[ℂ] H) ∘L A := rfl
        have hsqrt_A0 : CFC.sqrt (A₀ : H →L[ℂ] H) = P_perp ∘L CFC.sqrt (A : H →L[ℂ] H) := by
          rw [hA₀_mul, sqrt_mul_of_commute P_perp_eff A hcomm_perpA,
            QuantumEffect.coe_ofProjection, hsqrt_perp]
        have hpow_A0 : ∀ z : ℂ, complexPower A₀ z = P_perp ∘L complexPower A z := fun z => by
          rw [complexPower_mul_of_commute P_perp_eff A hcomm_perpA z,
            complexPower_of_isStarProjection P_perp hP_perp z]
        have hcomm_perp_sqrtA : Commute P_perp (CFC.sqrt (A : H →L[ℂ] H)) :=
          (commute_sqrt_of_commute hcomm_perpA.symm).symm
        have hcomm_perp_powA : ∀ z : ℂ, Commute P_perp (complexPower A z) := fun z =>
          (commute_complexPower_of_commute A hcomm_perpA.symm z).symm
        have hcomm_perp_sqrtB : Commute P_perp (CFC.sqrt (B : H →L[ℂ] H)) :=
          (commute_sqrt_of_commute hcomm_perpB.symm).symm
        have hcomm_perp_powB : ∀ z : ℂ, Commute P_perp (complexPower B z) := fun z =>
          (commute_complexPower_of_commute B hcomm_perpB.symm z).symm
        have hperp_idemp : P_perp * P_perp = P_perp := hP_perp.isIdempotentElem
        have hA₀_coe : (A₀ : H →L[ℂ] H) = P_perp ∘L (A : H →L[ℂ] H) := rfl
        have hcomm0 : parametricTwistedProduct t A₀ B = parametricTwistedProduct t B A₀ := by
          apply QuantumEffect.ext
          have h1 : (parametricTwistedProduct t A₀ B : H →L[ℂ] H) =
              P_perp * (parametricTwistedProduct t A B : H →L[ℂ] H) := by
            rw [coe_parametricTwistedProduct, coe_parametricTwistedProduct,
              hsqrt_A0, hpow_A0, hpow_A0]
            simp only [← ContinuousLinearMap.mul_def, mul_assoc]
            set sA := CFC.sqrt (A : H →L[ℂ] H)
            set pA := complexPower A (t * Complex.I)
            set nA := complexPower A ((-t) * Complex.I)
            rw [← mul_assoc nA P_perp sA, ← (hcomm_perp_powA ((-t) * Complex.I)).eq,
              mul_assoc P_perp nA sA, ← mul_assoc P_perp P_perp (nA * sA), hperp_idemp,
              ← mul_assoc (B : H →L[ℂ] H) P_perp (nA * sA),
              ← hcomm_perpB.eq, mul_assoc P_perp (B : H →L[ℂ] H) (nA * sA),
              ← mul_assoc pA P_perp ((B : H →L[ℂ] H) * (nA * sA)),
              ← (hcomm_perp_powA (t * Complex.I)).eq,
              mul_assoc P_perp pA ((B : H →L[ℂ] H) * (nA * sA)),
              ← mul_assoc P_perp P_perp (pA * ((B : H →L[ℂ] H) * (nA * sA))), hperp_idemp,
              ← mul_assoc sA P_perp (pA * ((B : H →L[ℂ] H) * (nA * sA))),
              ← hcomm_perp_sqrtA.eq, mul_assoc P_perp sA (pA * ((B : H →L[ℂ] H) * (nA * sA))),
              ← mul_assoc P_perp P_perp (sA * (pA * ((B : H →L[ℂ] H) * (nA * sA)))),
              hperp_idemp]
          have h2 : (parametricTwistedProduct t B A₀ : H →L[ℂ] H) =
              P_perp * (parametricTwistedProduct t B A : H →L[ℂ] H) := by
            rw [coe_parametricTwistedProduct, coe_parametricTwistedProduct, hA₀_coe]
            simp only [← ContinuousLinearMap.mul_def, mul_assoc]
            set sB := CFC.sqrt (B : H →L[ℂ] H)
            set pB := complexPower B (t * Complex.I)
            set nB := complexPower B ((-t) * Complex.I)
            rw [← mul_assoc pB P_perp ((A : H →L[ℂ] H) * (nB * sB)),
              ← (hcomm_perp_powB (t * Complex.I)).eq,
              mul_assoc P_perp pB ((A : H →L[ℂ] H) * (nB * sB)),
              ← mul_assoc sB P_perp (pB * ((A : H →L[ℂ] H) * (nB * sB))),
              ← hcomm_perp_sqrtB.eq, mul_assoc P_perp sB (pB * ((A : H →L[ℂ] H) * (nB * sB)))]
          rw [h1, h2, hcomm]
        have hrange_le : LinearMap.range (A₀ : H →ₗ[ℂ] H) ≤ LinearMap.range (A : H →ₗ[ℂ] H) := by
          rintro _ ⟨x, rfl⟩
          refine ⟨P_perp x, ?_⟩
          change (A : H →L[ℂ] H) (P_perp x) = (A₀ : H →L[ℂ] H) x
          rw [hA₀_coe, ContinuousLinearMap.comp_apply, ← mul_apply_eq_comp,
            ← hcomm_perpA.eq, mul_apply_eq_comp]
        have hrange_lt : LinearMap.range (A₀ : H →ₗ[ℂ] H) < LinearMap.range (A : H →ₗ[ℂ] H) := by
          refine lt_of_le_of_ne hrange_le ?_
          intro heq_range
          let v₀ : H := e j₀
          have hv₀_A : (A : H →L[ℂ] H) v₀ = (a_max : ℂ) • v₀ := by rw [hAe j₀, hj₀]
          have hv₀_mem : v₀ ∈ LinearMap.range (A : H →ₗ[ℂ] H) := by
            refine ⟨((a_max⁻¹ : ℝ) : ℂ) • v₀, ?_⟩
            change (A : H →L[ℂ] H) (((a_max⁻¹ : ℝ) : ℂ) • v₀) = v₀
            rw [map_smul, hv₀_A, smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ ha_pos.ne',
              Complex.ofReal_one, one_smul]
          rw [← heq_range] at hv₀_mem
          obtain ⟨y, hy⟩ := hv₀_mem
          have hv₀_V : v₀ ∈ V := by simpa [V, LinearMap.mem_ker, sub_eq_zero] using hv₀_A
          have hPV_v₀ : P_V v₀ = v₀ := Submodule.starProjection_eq_self_iff.mpr hv₀_V
          have hPV_perp : P_V ∘L P_perp = 0 := by
            ext z
            simp only [P_perp, ContinuousLinearMap.comp_apply, sub_apply, one_apply_eq_self,
              map_sub, zero_apply]
            have hidemp : P_V (P_V z) = P_V z := by
              rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def,
                hP_V.isIdempotentElem]
            rw [hidemp, sub_self]
          have hPV_y : P_V v₀ = 0 := by
            calc
              P_V v₀ = P_V ((A₀ : H →L[ℂ] H) y) := by rw [← hy]; rfl
              _ = (P_V ∘L P_perp) ((A : H →L[ℂ] H) y) := by rw [hA₀_coe]; rfl
              _ = 0 := by rw [hPV_perp, zero_apply]
          exact e.orthonormal.ne_zero j₀ (hPV_v₀.symm.trans hPV_y)
        have hfin_lt : Module.finrank ℂ (LinearMap.range (A₀ : H →ₗ[ℂ] H)) <
            Module.finrank ℂ (LinearMap.range (A : H →ₗ[ℂ] H)) :=
          Submodule.finrank_lt_finrank_of_lt hrange_lt
        have hcomm_A0B : Commute (A₀ : H →L[ℂ] H) B :=
          ih A₀ B (Nat.lt_succ_iff.mp (lt_of_lt_of_le hfin_lt hn)) hcomm0
        have hA_decomp : (A : H →L[ℂ] H) = (A₀ : H →L[ℂ] H) + (a_max : ℂ) • P_V := by
          ext x
          have hPVx : P_V x ∈ V := by rw [Submodule.starProjection_apply]; exact Submodule.coe_mem _
          have hAPVx : (A : H →L[ℂ] H) (P_V x) = (a_max : ℂ) • P_V x := by
            simpa [V, LinearMap.mem_ker, sub_eq_zero] using hPVx
          have hPA : (P_perp + P_V) ((A : H →L[ℂ] H) x) = (A : H →L[ℂ] H) x := by simp [P_perp]
          calc
            (A : H →L[ℂ] H) x = (P_perp + P_V) ((A : H →L[ℂ] H) x) := hPA.symm
            _ = (P_perp ∘L (A : H →L[ℂ] H)) x + (P_V ∘L (A : H →L[ℂ] H)) x := rfl
            _ = (A₀ : H →L[ℂ] H) x + ((A : H →L[ℂ] H) ∘L P_V) x := by
                  rw [hA₀_coe, ← ContinuousLinearMap.mul_def P_V (A : H →L[ℂ] H),
                    ← ContinuousLinearMap.mul_def (A : H →L[ℂ] H) P_V, hcomm_VA.eq]
            _ = ((A₀ : H →L[ℂ] H) + (a_max : ℂ) • P_V) x := by
                  rw [add_apply, ContinuousLinearMap.comp_apply, smul_apply, hAPVx]
        rw [hA_decomp]
        exact hcomm_A0B.add_left (hcomm_VB.smul_left (a_max : ℂ))

/-- Theorem 4.2: On a finite-dimensional complex Hilbert space `H`, `A` and `B` commute under
`parametricTwistedProduct t` if and only if they commute as operators. -/
theorem parametricTwistedProduct_comm_iff [FiniteDimensional ℂ H] (t : ℝ)
    (A B : QuantumEffect H) :
    parametricTwistedProduct t A B = parametricTwistedProduct t B A ↔
      Commute (A : H →L[ℂ] H) B := by
  constructor
  · intro hcomm
    exact commute_of_parametricTwistedProduct_eq_aux t
      (Module.finrank ℂ (LinearMap.range (A : H →ₗ[ℂ] H))) A B le_rfl hcomm
  · intro hab
    apply QuantumEffect.ext
    rw [parametricTwistedProduct_of_commute t hab,
      parametricTwistedProduct_of_commute t hab.symm,
      ← ContinuousLinearMap.mul_def, ← ContinuousLinearMap.mul_def, hab.eq]

/-- Theorem 4.2 (`t = 1`): On a finite-dimensional complex Hilbert space `H`,
`twistedLudersProduct A B = twistedLudersProduct B A` if and only if `A * B = B * A`. -/
theorem twistedLudersProduct_comm_iff [FiniteDimensional ℂ H] (A B : QuantumEffect H) :
    twistedLudersProduct A B = twistedLudersProduct B A ↔
      (A : H →L[ℂ] H) * B = B * A :=
  parametricTwistedProduct_comm_iff 1 A B

end TheoremFourTwo

section TheoremFourThree

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Theorem 4.3 (parametric version): On a finite-dimensional complex Hilbert space `H`,
`parametricTwistedProduct t` is a sequential product on `QuantumEffect H` for every `t : ℝ`. -/
theorem isSequentialProduct_parametricTwistedProduct [FiniteDimensional ℂ H] (t : ℝ) :
    IsSequentialProduct (parametricTwistedProduct (H := H) t) where
  add_le_one := parametricTwistedProduct_add_le_one t
  seq_add := parametricTwistedProduct_add t
  one_seq := one_parametricTwistedProduct t
  comm_of_seq_eq_zero := comm_of_parametricTwistedProduct_eq_zero t
  comm_oneSub A B h := by
    rw [parametricTwistedProduct_comm_iff] at h ⊢
    simpa [QuantumEffect.coe_oneSub] using (Commute.one_right (A : H →L[ℂ] H)).sub_right h
  seq_assoc_of_comm A B C h := by
    have hab : Commute (A : H →L[ℂ] H) B := (parametricTwistedProduct_comm_iff t A B).mp h
    let AB : QuantumEffect H := mulEffect A B hab
    have hAB_eq : parametricTwistedProduct t A B = AB :=
      QuantumEffect.ext (parametricTwistedProduct_of_commute t hab)
    have hsqrt_AB : CFC.sqrt (AB : H →L[ℂ] H) =
        CFC.sqrt (A : H →L[ℂ] H) ∘L CFC.sqrt (B : H →L[ℂ] H) := by
      rw [coe_mulEffect]; exact sqrt_mul_of_commute A B hab
    have hpow_pos : complexPower AB (t * Complex.I) =
        complexPower A (t * Complex.I) ∘L complexPower B (t * Complex.I) :=
      complexPower_mul_of_commute A B hab (t * Complex.I)
    have hpow_neg : complexPower AB ((-t) * Complex.I) =
        complexPower A ((-t) * Complex.I) ∘L complexPower B ((-t) * Complex.I) :=
      complexPower_mul_of_commute A B hab ((-t) * Complex.I)
    have hsA_sB : Commute (CFC.sqrt (A : H →L[ℂ] H)) (CFC.sqrt (B : H →L[ℂ] H)) :=
      (commute_sqrt_of_commute (commute_sqrt_of_commute hab).symm).symm
    have hpA_sB : Commute (complexPower A (t * Complex.I)) (CFC.sqrt (B : H →L[ℂ] H)) :=
      (commute_sqrt_of_commute (commute_complexPower_of_commute A hab _).symm).symm
    have hpAn_sB : Commute (complexPower A ((-t) * Complex.I)) (CFC.sqrt (B : H →L[ℂ] H)) :=
      (commute_sqrt_of_commute (commute_complexPower_of_commute A hab _).symm).symm
    have hn_comm : Commute (complexPower A ((-t) * Complex.I))
        (complexPower B ((-t) * Complex.I)) :=
      (commute_complexPower_of_commute B
        (commute_complexPower_of_commute A hab ((-t) * Complex.I)).symm ((-t) * Complex.I)).symm
    rw [hAB_eq]
    apply QuantumEffect.ext
    rw [coe_parametricTwistedProduct, coe_parametricTwistedProduct,
      coe_parametricTwistedProduct, hsqrt_AB, hpow_pos, hpow_neg]
    simp only [← ContinuousLinearMap.mul_def]
    set sA := CFC.sqrt (A : H →L[ℂ] H); set sB := CFC.sqrt (B : H →L[ℂ] H)
    set pA := complexPower A (t * Complex.I); set pB := complexPower B (t * Complex.I)
    set nA := complexPower A ((-t) * Complex.I); set nB := complexPower B ((-t) * Complex.I)
    calc
      sA * (pA * ((sB * (pB * ((C : H →L[ℂ] H) * (nB * sB)))) * (nA * sA)))
        = sA * ((pA * sB) * (pB * ((C : H →L[ℂ] H) * (nB * ((sB * nA) * sA))))) := by
            simp only [mul_assoc]
      _ = sA * ((sB * pA) * (pB * ((C : H →L[ℂ] H) * (nB * ((nA * sB) * sA))))) := by
            rw [hpA_sB.eq, hpAn_sB.symm.eq]
      _ = (sA * sB) * ((pA * pB) * ((C : H →L[ℂ] H) * ((nB * nA) * (sB * sA)))) := by
            simp only [mul_assoc]
      _ = (sA * sB) * ((pA * pB) * ((C : H →L[ℂ] H) * ((nA * nB) * (sA * sB)))) := by
            rw [hn_comm.symm.eq, hsA_sB.eq]
  comm_seq_of_comm A B C hCA hCB := by
    rw [parametricTwistedProduct_comm_iff] at hCA hCB ⊢
    have hCsA := (commute_sqrt_of_commute hCA.symm).symm
    have hCpA := (commute_complexPower_of_commute A hCA.symm (t * Complex.I)).symm
    have hCnA := (commute_complexPower_of_commute A hCA.symm ((-t) * Complex.I)).symm
    rw [coe_parametricTwistedProduct]
    simp only [← ContinuousLinearMap.mul_def]
    exact (((hCsA.mul_right hCpA).mul_right hCB).mul_right hCnA).mul_right hCsA
  comm_add_of_comm A B C hCA hCB hAB := by
    rw [parametricTwistedProduct_comm_iff] at hCA hCB ⊢
    simpa [QuantumEffect.coe_add] using hCA.add_right hCB

/-- Theorem 4.3: On a finite-dimensional complex Hilbert space `H`, `twistedLudersProduct` is a
sequential product on `QuantumEffect H`. -/
noncomputable instance instIsSequentialProductTwisted [FiniteDimensional ℂ H] :
    IsSequentialProduct (twistedLudersProduct (H := H)) :=
  isSequentialProduct_parametricTwistedProduct 1

end TheoremFourThree

section CorollaryFourFour

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma twisted_diag_coeff (a : ℝ) (ha : 0 ≤ a) (x : ℝ) :
    (a : ℂ) * scalarPowerFun (-Complex.I) (a ^ 2) * (x : ℂ) *
      scalarPowerFun Complex.I (a ^ 2) * (a : ℂ) =
      ((a ^ 2 * x : ℝ) : ℂ) := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp
  · have ha2 : 0 < a ^ 2 := sq_pos_of_pos ha_pos
    have h1 : scalarPowerFun Complex.I (a ^ 2) * scalarPowerFun (-Complex.I) (a ^ 2) = 1 := by
      have hm := scalarPowerFun_imag_mul_neg 1 (a ^ 2)
      rw [Complex.ofReal_one, one_mul, neg_one_mul, ite_eq_left_of_eq_true _ _ (eq_true ha2)] at hm
      exact hm
    calc
      (a : ℂ) * scalarPowerFun (-Complex.I) (a ^ 2) * (x : ℂ) *
          scalarPowerFun Complex.I (a ^ 2) * (a : ℂ)
        = ((a : ℂ) * (a : ℂ)) * (scalarPowerFun Complex.I (a ^ 2) *
            scalarPowerFun (-Complex.I) (a ^ 2)) * (x : ℂ) := by ring
      _ = ((a ^ 2 * x : ℝ) : ℂ) := by rw [h1, mul_one]; push_cast; ring

private lemma twisted_offdiag_coeff (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (w : ℂ) :
    (a : ℂ) * scalarPowerFun (-Complex.I) (a ^ 2) * w *
      scalarPowerFun Complex.I (b ^ 2) * (b : ℂ) =
      ((a * b : ℝ) : ℂ) *
        Complex.exp (-Complex.I * (Real.log (a ^ 2) - Real.log (b ^ 2))) * w := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp
  · rcases eq_or_lt_of_le hb with rfl | hb_pos
    · simp
    · have ha2 : 0 < a ^ 2 := sq_pos_of_pos ha_pos
      have hb2 : 0 < b ^ 2 := sq_pos_of_pos hb_pos
      have hexp : scalarPowerFun Complex.I (b ^ 2) * scalarPowerFun (-Complex.I) (a ^ 2) =
          Complex.exp (-Complex.I * (Real.log (a ^ 2) - Real.log (b ^ 2))) := by
        rw [scalarPowerFun_of_pos hb2, scalarPowerFun_of_pos ha2, ← Complex.exp_add]
        congr 1
        ring
      calc
        (a : ℂ) * scalarPowerFun (-Complex.I) (a ^ 2) * w *
            scalarPowerFun Complex.I (b ^ 2) * (b : ℂ)
          = ((a * b : ℝ) : ℂ) *
              (scalarPowerFun Complex.I (b ^ 2) * scalarPowerFun (-Complex.I) (a ^ 2)) *
              w := by push_cast; ring
        _ = ((a * b : ℝ) : ℂ) *
              Complex.exp (-Complex.I * (Real.log (a ^ 2) - Real.log (b ^ 2))) * w := by
              rw [hexp]

/-- Corollary 4.4 (unified 2D matrix formula): in an orthonormal basis `{e 0, e 1}` diagonalizing
`A` as `diag(a^2, b^2)`, `twistedLudersProduct A B` acts by the explicit twisted matrix. -/
theorem twistedLudersProduct_matrix_of_finrank_two
    (hdim : Module.finrank ℂ H = 2) (e : OrthonormalBasis (Fin 2) ℂ H)
    (A B : QuantumEffect H) (a b x z : ℝ) (y : ℂ)
    (ha₀ : 0 ≤ a) (hb₀ : 0 ≤ b)
    (hA₀ : (A : H →L[ℂ] H) (e 0) = ((a ^ 2 : ℝ) : ℂ) • e 0)
    (hA₁ : (A : H →L[ℂ] H) (e 1) = ((b ^ 2 : ℝ) : ℂ) • e 1)
    (hB₀ : (B : H →L[ℂ] H) (e 0) = (x : ℂ) • e 0 + star y • e 1)
    (hB₁ : (B : H →L[ℂ] H) (e 1) = y • e 0 + (z : ℂ) • e 1) :
    let θ := Real.log (a ^ 2) - Real.log (b ^ 2)
    (twistedLudersProduct A B : H →L[ℂ] H) (e 0) =
      ((a ^ 2 * x : ℝ) : ℂ) • e 0 +
        (((a * b : ℝ) : ℂ) * Complex.exp (-Complex.I * θ) * star y) • e 1 ∧
    (twistedLudersProduct A B : H →L[ℂ] H) (e 1) =
      (((a * b : ℝ) : ℂ) * Complex.exp (Complex.I * θ) * y) • e 0 +
        ((b ^ 2 * z : ℝ) : ℂ) • e 1 := by
  intro θ
  have : FiniteDimensional ℂ H := Module.finite_of_finrank_pos (by omega)
  have hs0 : CFC.sqrt (A : H →L[ℂ] H) (e 0) = (a : ℂ) • e 0 := by
    rw [sqrt_apply_of_apply_eq_smul A (a ^ 2) (sq_nonneg a) (e 0) hA₀, Real.sqrt_sq ha₀]
  have hs1 : CFC.sqrt (A : H →L[ℂ] H) (e 1) = (b : ℂ) • e 1 := by
    rw [sqrt_apply_of_apply_eq_smul A (b ^ 2) (sq_nonneg b) (e 1) hA₁, Real.sqrt_sq hb₀]
  have hp0 : complexPower A Complex.I (e 0) = scalarPowerFun Complex.I (a ^ 2) • e 0 :=
    complexPower_apply_of_apply_eq_smul A (a ^ 2) (e 0) hA₀ Complex.I
  have hp1 : complexPower A Complex.I (e 1) = scalarPowerFun Complex.I (b ^ 2) • e 1 :=
    complexPower_apply_of_apply_eq_smul A (b ^ 2) (e 1) hA₁ Complex.I
  have hn0 : complexPower A (-Complex.I) (e 0) = scalarPowerFun (-Complex.I) (a ^ 2) • e 0 :=
    complexPower_apply_of_apply_eq_smul A (a ^ 2) (e 0) hA₀ (-Complex.I)
  have hn1 : complexPower A (-Complex.I) (e 1) = scalarPowerFun (-Complex.I) (b ^ 2) • e 1 :=
    complexPower_apply_of_apply_eq_smul A (b ^ 2) (e 1) hA₁ (-Complex.I)
  constructor
  · simp only [coe_twistedLudersProduct, ContinuousLinearMap.comp_apply,
      hs0, map_smul, hn0, hB₀, map_add, hp0, hp1, hs1, smul_add, smul_smul]
    dsimp only [θ]
    rw [twisted_diag_coeff a ha₀ x, twisted_offdiag_coeff a b ha₀ hb₀ (star y), Complex.ofReal_sub]
  · simp only [coe_twistedLudersProduct, ContinuousLinearMap.comp_apply,
      hs1, map_smul, hn1, hB₁, map_add, hp0, hp1, hs0, smul_add, smul_smul]
    dsimp only [θ]
    rw [twisted_offdiag_coeff b a hb₀ ha₀ y, twisted_diag_coeff b hb₀ z, Complex.ofReal_sub]
    have hcomm_ab : ((b * a : ℝ) : ℂ) = ((a * b : ℝ) : ℂ) := by rw [mul_comm]
    have harg : -Complex.I * ((Real.log (b ^ 2) : ℂ) - Real.log (a ^ 2)) =
        Complex.I * ((Real.log (a ^ 2) : ℂ) - Real.log (b ^ 2)) := by ring
    rw [hcomm_ab, harg]

/-- Corollary 4.4, Case (i) (`0 < a`, `0 < b`): explicit 2D matrix formula with phase
`θ = log (a ^ 2) - log (b ^ 2)`. -/
theorem twistedLudersProduct_matrix_pos_of_finrank_two
    (hdim : Module.finrank ℂ H = 2) (e : OrthonormalBasis (Fin 2) ℂ H)
    (A B : QuantumEffect H) (a b x z : ℝ) (y : ℂ)
    (ha : 0 < a) (hb : 0 < b)
    (hA₀ : (A : H →L[ℂ] H) (e 0) = ((a ^ 2 : ℝ) : ℂ) • e 0)
    (hA₁ : (A : H →L[ℂ] H) (e 1) = ((b ^ 2 : ℝ) : ℂ) • e 1)
    (hB₀ : (B : H →L[ℂ] H) (e 0) = (x : ℂ) • e 0 + star y • e 1)
    (hB₁ : (B : H →L[ℂ] H) (e 1) = y • e 0 + (z : ℂ) • e 1) :
    let θ := Real.log (a ^ 2) - Real.log (b ^ 2)
    (twistedLudersProduct A B : H →L[ℂ] H) (e 0) =
      ((a ^ 2 * x : ℝ) : ℂ) • e 0 +
        (((a * b : ℝ) : ℂ) * Complex.exp (-Complex.I * θ) * star y) • e 1 ∧
    (twistedLudersProduct A B : H →L[ℂ] H) (e 1) =
      (((a * b : ℝ) : ℂ) * Complex.exp (Complex.I * θ) * y) • e 0 +
        ((b ^ 2 * z : ℝ) : ℂ) • e 1 :=
  twistedLudersProduct_matrix_of_finrank_two hdim e A B a b x z y ha.le hb.le hA₀ hA₁ hB₀ hB₁

/-- Corollary 4.4, Case (ii) (`0 < a`, `b = 0`): explicit 2D matrix formula. -/
theorem twistedLudersProduct_matrix_left_pos_of_finrank_two
    (hdim : Module.finrank ℂ H = 2) (e : OrthonormalBasis (Fin 2) ℂ H)
    (A B : QuantumEffect H) (a b x z : ℝ) (y : ℂ)
    (ha : 0 < a) (hb : b = 0)
    (hA₀ : (A : H →L[ℂ] H) (e 0) = ((a ^ 2 : ℝ) : ℂ) • e 0)
    (hA₁ : (A : H →L[ℂ] H) (e 1) = ((b ^ 2 : ℝ) : ℂ) • e 1)
    (hB₀ : (B : H →L[ℂ] H) (e 0) = (x : ℂ) • e 0 + star y • e 1)
    (hB₁ : (B : H →L[ℂ] H) (e 1) = y • e 0 + (z : ℂ) • e 1) :
    (twistedLudersProduct A B : H →L[ℂ] H) (e 0) = ((a ^ 2 * x : ℝ) : ℂ) • e 0 ∧
    (twistedLudersProduct A B : H →L[ℂ] H) (e 1) = 0 := by
  have hmat := twistedLudersProduct_matrix_of_finrank_two hdim e A B a b x z y
    ha.le (by rw [hb]) hA₀ hA₁ hB₀ hB₁
  exact ⟨by simpa [hb] using hmat.1, by simpa [hb] using hmat.2⟩

/-- Corollary 4.4, Case (iii) (`a = 0`, `0 < b`): explicit 2D matrix formula. -/
theorem twistedLudersProduct_matrix_right_pos_of_finrank_two
    (hdim : Module.finrank ℂ H = 2) (e : OrthonormalBasis (Fin 2) ℂ H)
    (A B : QuantumEffect H) (a b x z : ℝ) (y : ℂ)
    (ha : a = 0) (hb : 0 < b)
    (hA₀ : (A : H →L[ℂ] H) (e 0) = ((a ^ 2 : ℝ) : ℂ) • e 0)
    (hA₁ : (A : H →L[ℂ] H) (e 1) = ((b ^ 2 : ℝ) : ℂ) • e 1)
    (hB₀ : (B : H →L[ℂ] H) (e 0) = (x : ℂ) • e 0 + star y • e 1)
    (hB₁ : (B : H →L[ℂ] H) (e 1) = y • e 0 + (z : ℂ) • e 1) :
    (twistedLudersProduct A B : H →L[ℂ] H) (e 0) = 0 ∧
    (twistedLudersProduct A B : H →L[ℂ] H) (e 1) = ((b ^ 2 * z : ℝ) : ℂ) • e 1 := by
  have hmat := twistedLudersProduct_matrix_of_finrank_two hdim e A B a b x z y
    (by rw [ha]) hb.le hA₀ hA₁ hB₀ hB₁
  exact ⟨by simpa [ha] using hmat.1, by simpa [ha] using hmat.2⟩

end CorollaryFourFour

end

public section

section CorollaryFourFourExplicit

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem exists_twoDimTwistedData (hdim : Module.finrank ℂ H = 2)
    (A B : QuantumEffect H) :
    ∃ d : OrthonormalBasis (Fin 2) ℂ H × ℝ × ℝ × ℝ × ℝ × ℂ,
      (0 ≤ d.2.1 ∧ 0 ≤ d.2.2.1) ∧
      ((A : H →L[ℂ] H) (d.1 0) = ((d.2.1 ^ 2 : ℝ) : ℂ) • d.1 0) ∧
      ((A : H →L[ℂ] H) (d.1 1) = ((d.2.2.1 ^ 2 : ℝ) : ℂ) • d.1 1) ∧
      ((B : H →L[ℂ] H) (d.1 0) = (d.2.2.2.1 : ℂ) • d.1 0 + star d.2.2.2.2.2 • d.1 1) ∧
      ((B : H →L[ℂ] H) (d.1 1) = d.2.2.2.2.2 • d.1 0 + (d.2.2.2.2.1 : ℂ) • d.1 1) := by
  have : FiniteDimensional ℂ H := Module.finite_of_finrank_pos (by omega)
  obtain ⟨e₀, lam, hlam_mem, hAe₀⟩ := spectral_diag_effect A
  let e : OrthonormalBasis (Fin 2) ℂ H := e₀.reindex (finCongr hdim)
  let a : ℝ := Real.sqrt (lam (finCongr hdim.symm 0))
  let b : ℝ := Real.sqrt (lam (finCongr hdim.symm 1))
  let x : ℝ := RCLike.re ⟪e 0, (B : H →L[ℂ] H) (e 0)⟫_ℂ
  let z : ℝ := RCLike.re ⟪e 1, (B : H →L[ℂ] H) (e 1)⟫_ℂ
  let y : ℂ := ⟪e 0, (B : H →L[ℂ] H) (e 1)⟫_ℂ
  have hsym := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp B.isSelfAdjoint
  have hx_eq : (x : ℂ) = ⟪e 0, (B : H →L[ℂ] H) (e 0)⟫_ℂ := by
    refine Complex.ext rfl (Complex.conj_eq_iff_im.mp ?_).symm
    rw [inner_conj_symm]; exact hsym (e 0) (e 0)
  have hz_eq : (z : ℂ) = ⟪e 1, (B : H →L[ℂ] H) (e 1)⟫_ℂ := by
    refine Complex.ext rfl (Complex.conj_eq_iff_im.mp ?_).symm
    rw [inner_conj_symm]; exact hsym (e 1) (e 1)
  have hy_star : star y = ⟪e 1, (B : H →L[ℂ] H) (e 0)⟫_ℂ := by
    change starRingEnd ℂ ⟪e 0, (B : H →L[ℂ] H) (e 1)⟫_ℂ = ⟪e 1, (B : H →L[ℂ] H) (e 0)⟫_ℂ
    rw [inner_conj_symm]; exact hsym (e 1) (e 0)
  have hsq0 : ((a ^ 2 : ℝ) : ℂ) = (lam (finCongr hdim.symm 0) : ℂ) := by
    exact_mod_cast Real.sq_sqrt (hlam_mem (finCongr hdim.symm 0)).1
  have hsq1 : ((b ^ 2 : ℝ) : ℂ) = (lam (finCongr hdim.symm 1) : ℂ) := by
    exact_mod_cast Real.sq_sqrt (hlam_mem (finCongr hdim.symm 1)).1
  refine ⟨⟨e, a, b, x, z, y⟩, ⟨Real.sqrt_nonneg _, Real.sqrt_nonneg _⟩, ?_, ?_, ?_, ?_⟩
  · simpa [e, hsq0] using hAe₀ (finCongr hdim.symm 0)
  · simpa [e, hsq1] using hAe₀ (finCongr hdim.symm 1)
  · conv_lhs => rw [← e.sum_repr' ((B : H →L[ℂ] H) (e 0)), Fin.sum_univ_two]
    rw [hx_eq, hy_star]
  · conv_lhs => rw [← e.sum_repr' ((B : H →L[ℂ] H) (e 1)), Fin.sum_univ_two]
    rw [hz_eq]

private noncomputable def twoDimTwistedOp (e : OrthonormalBasis (Fin 2) ℂ H)
    (a b x z : ℝ) (y : ℂ) : H →L[ℂ] H :=
  let θ := Real.log (a ^ 2) - Real.log (b ^ 2)
  let v₀ : H :=
    if 0 < a ∧ 0 < b then
      ((a ^ 2 * x : ℝ) : ℂ) • e 0 +
        (((a * b : ℝ) : ℂ) * Complex.exp (-Complex.I * θ) * star y) • e 1
    else if 0 < a ∧ b = 0 then ((a ^ 2 * x : ℝ) : ℂ) • e 0 else 0
  let v₁ : H :=
    if 0 < a ∧ 0 < b then
      (((a * b : ℝ) : ℂ) * Complex.exp (Complex.I * θ) * y) • e 0 +
        ((b ^ 2 * z : ℝ) : ℂ) • e 1
    else if a = 0 ∧ 0 < b then ((b ^ 2 * z : ℝ) : ℂ) • e 1 else 0
  InnerProductSpace.rankOne ℂ v₀ (e 0) + InnerProductSpace.rankOne ℂ v₁ (e 1)

private lemma twoDimTwistedOp_eq (hdim : Module.finrank ℂ H = 2)
    (e : OrthonormalBasis (Fin 2) ℂ H) (A B : QuantumEffect H)
    (a b x z : ℝ) (y : ℂ) (ha₀ : 0 ≤ a) (hb₀ : 0 ≤ b)
    (hA₀ : (A : H →L[ℂ] H) (e 0) = ((a ^ 2 : ℝ) : ℂ) • e 0)
    (hA₁ : (A : H →L[ℂ] H) (e 1) = ((b ^ 2 : ℝ) : ℂ) • e 1)
    (hB₀ : (B : H →L[ℂ] H) (e 0) = (x : ℂ) • e 0 + star y • e 1)
    (hB₁ : (B : H →L[ℂ] H) (e 1) = y • e 0 + (z : ℂ) • e 1) :
    twoDimTwistedOp e a b x z y = (twistedLudersProduct A B : H →L[ℂ] H) := by
  have hmat := twistedLudersProduct_matrix_of_finrank_two hdim e A B a b x z y
    ha₀ hb₀ hA₀ hA₁ hB₀ hB₁
  have h00 : ⟪e 0, e 0⟫_ℂ = 1 := by
    rw [@inner_self_eq_norm_sq_to_K ℂ H _ _ _ (e 0), e.orthonormal.norm_eq_one 0]; norm_num
  have h11 : ⟪e 1, e 1⟫_ℂ = 1 := by
    rw [@inner_self_eq_norm_sq_to_K ℂ H _ _ _ (e 1), e.orthonormal.norm_eq_one 1]; norm_num
  have h01 : ⟪e 0, e 1⟫_ℂ = 0 := e.orthonormal.inner_eq_zero (by decide)
  have h10 : ⟪e 1, e 0⟫_ℂ = 0 := e.orthonormal.inner_eq_zero (by decide)
  have h0 : twoDimTwistedOp e a b x z y (e 0) = (twistedLudersProduct A B : H →L[ℂ] H) (e 0) := by
    rw [twoDimTwistedOp, add_apply, InnerProductSpace.rankOne_apply,
      InnerProductSpace.rankOne_apply, h00, h10, one_smul, zero_smul, add_zero]
    split_ifs with h1' h2'
    · exact hmat.1.symm
    · rw [hmat.1, h2'.2]; simp
    · have ha0 : a = 0 := le_antisymm (not_lt.mp fun ha_pos => h2' ⟨ha_pos,
        le_antisymm (not_lt.mp fun hb_pos => h1' ⟨ha_pos, hb_pos⟩) hb₀⟩) ha₀
      rw [hmat.1, ha0]; simp
  have h1 : twoDimTwistedOp e a b x z y (e 1) = (twistedLudersProduct A B : H →L[ℂ] H) (e 1) := by
    rw [twoDimTwistedOp, add_apply, InnerProductSpace.rankOne_apply,
      InnerProductSpace.rankOne_apply, h01, h11, zero_smul, one_smul, zero_add]
    split_ifs with h1' h2'
    · exact hmat.2.symm
    · rw [hmat.2, h2'.1]; simp
    · have hb0 : b = 0 := le_antisymm (not_lt.mp fun hb_pos => h2' ⟨le_antisymm
        (not_lt.mp fun ha_pos => h1' ⟨ha_pos, hb_pos⟩) ha₀, hb_pos⟩) hb₀
      rw [hmat.2, hb0]; simp
  apply ContinuousLinearMap.coe_injective
  refine e.toBasis.ext fun i => ?_
  fin_cases i <;> simp [OrthonormalBasis.coe_toBasis, h0, h1]

/-- Corollary 4.4: Explicit two-dimensional sequential product defined on `QuantumEffect H`
(when `Module.finrank ℂ H = 2`) via the three matrix formulas of Corollary 4.4. -/
noncomputable def twoDimTwistedProduct (hdim : Module.finrank ℂ H = 2)
    (A B : QuantumEffect H) : QuantumEffect H :=
  let d := Classical.choose (exists_twoDimTwistedData hdim A B)
  have hspec := Classical.choose_spec (exists_twoDimTwistedData hdim A B)
  { toContinuousLinearMap :=
      twoDimTwistedOp d.1 d.2.1 d.2.2.1 d.2.2.2.1 d.2.2.2.2.1 d.2.2.2.2.2
    nonneg := by
      rw [twoDimTwistedOp_eq hdim d.1 A B _ _ _ _ _
        hspec.1.1 hspec.1.2 hspec.2.1 hspec.2.2.1 hspec.2.2.2.1 hspec.2.2.2.2]
      exact (twistedLudersProduct A B).nonneg
    le_one := by
      rw [twoDimTwistedOp_eq hdim d.1 A B _ _ _ _ _
        hspec.1.1 hspec.1.2 hspec.2.1 hspec.2.2.1 hspec.2.2.2.1 hspec.2.2.2.2]
      exact (twistedLudersProduct A B).le_one }

/-- Corollary 4.4: The explicit 2D operator `twoDimTwistedProduct` coincides with
`twistedLudersProduct`. -/
theorem twoDimTwistedProduct_eq_twistedLudersProduct (hdim : Module.finrank ℂ H = 2)
    (A B : QuantumEffect H) :
    twoDimTwistedProduct hdim A B = twistedLudersProduct A B := by
  have hspec := Classical.choose_spec (exists_twoDimTwistedData hdim A B)
  exact QuantumEffect.ext (twoDimTwistedOp_eq hdim _ A B _ _ _ _ _
    hspec.1.1 hspec.1.2 hspec.2.1 hspec.2.2.1 hspec.2.2.2.1 hspec.2.2.2.2)

/-- Corollary 4.4: When `Module.finrank ℂ H = 2`, `twoDimTwistedProduct hdim` is a sequential
product on `QuantumEffect H`. -/
theorem isSequentialProduct_twoDimTwistedProduct (hdim : Module.finrank ℂ H = 2) :
    IsSequentialProduct (twoDimTwistedProduct hdim) := by
  have : FiniteDimensional ℂ H := Module.finite_of_finrank_pos (by omega)
  have heq : twoDimTwistedProduct hdim = twistedLudersProduct := by
    funext A B; exact twoDimTwistedProduct_eq_twistedLudersProduct hdim A B
  rw [heq]; exact instIsSequentialProductTwisted

end CorollaryFourFourExplicit

section ProblemOneOne

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Negative answer to Gudder's Problem 1.1 on any finite-dimensional complex Hilbert space `H`
with `2 ≤ Module.finrank ℂ H`: `twistedLudersProduct ≠ ludersProduct`. -/
theorem exists_twistedLudersProduct_ne_ludersProduct_of_two_le_finrank
    [FiniteDimensional ℂ H] (hdim : 2 ≤ Module.finrank ℂ H) :
    ∃ A B : QuantumEffect H, twistedLudersProduct A B ≠ ludersProduct A B := by
  obtain ⟨e⟩ : Nonempty (OrthonormalBasis (Fin (Module.finrank ℂ H)) ℂ H) :=
    ⟨stdOrthonormalBasis ℂ H⟩
  let i₀ : Fin (Module.finrank ℂ H) := ⟨0, by omega⟩
  let i₁ : Fin (Module.finrank ℂ H) := ⟨1, by omega⟩
  have hi_ne : i₀ ≠ i₁ := by simp [i₀, i₁]
  have h00 : ⟪e i₀, e i₀⟫_ℂ = 1 := by
    rw [@inner_self_eq_norm_sq_to_K ℂ H _ _ _ (e i₀), e.orthonormal.norm_eq_one i₀]; norm_num
  have h11 : ⟪e i₁, e i₁⟫_ℂ = 1 := by
    rw [@inner_self_eq_norm_sq_to_K ℂ H _ _ _ (e i₁), e.orthonormal.norm_eq_one i₁]; norm_num
  have h01 : ⟪e i₀, e i₁⟫_ℂ = 0 := e.orthonormal.inner_eq_zero hi_ne
  have h10 : ⟪e i₁, e i₀⟫_ℂ = 0 := e.orthonormal.inner_eq_zero hi_ne.symm
  let P₀ : H →L[ℂ] H := InnerProductSpace.rankOne ℂ (e i₀) (e i₀)
  let P₁ : H →L[ℂ] H := InnerProductSpace.rankOne ℂ (e i₁) (e i₁)
  have hP₀ : IsStarProjection P₀ :=
    InnerProductSpace.isStarProjection_rankOne_self (e.orthonormal.norm_eq_one i₀)
  have hP₁ : IsStarProjection P₁ :=
    InnerProductSpace.isStarProjection_rankOne_self (e.orthonormal.norm_eq_one i₁)
  let b : ℝ := Real.exp (-Real.pi / 2)
  have hb_pos : 0 < b := Real.exp_pos _
  have hb_le : b ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [Real.pi_pos])
  have hb2_pos : 0 < b ^ 2 := sq_pos_of_pos hb_pos
  have hb2_le : b ^ 2 ≤ 1 := by nlinarith
  let E₀ : QuantumEffect H := QuantumEffect.ofProjection P₀ hP₀
  let E₁ : QuantumEffect H := (QuantumEffect.ofProjection P₁ hP₁).scale (b ^ 2) hb2_pos.le hb2_le
  have hP₀P₁ : P₀ + P₁ ≤ 1 := by
    have horth : P₀ * P₁ = 0 := by
      ext x
      rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
        InnerProductSpace.rankOne_apply, InnerProductSpace.rankOne_apply,
        inner_smul_right, h01, mul_zero, zero_smul, zero_apply]
    have hproj : IsStarProjection (P₀ + P₁) := by
      refine ⟨?_, hP₀.isSelfAdjoint.add hP₁.isSelfAdjoint⟩
      rw [IsIdempotentElem, add_mul, mul_add, mul_add, hP₀.isIdempotentElem,
        hP₁.isIdempotentElem, horth, show P₁ * P₀ = 0 by
          simpa [star_mul, hP₀.isSelfAdjoint.star_eq, hP₁.isSelfAdjoint.star_eq] using
            congrArg star horth, add_zero, zero_add]
    exact (QuantumEffect.ofProjection (P₀ + P₁) hproj).le_one
  have hsum_le : (E₀ : H →L[ℂ] H) + E₁ ≤ 1 := by
    have hpos : P₁.IsPositive :=
      ContinuousLinearMap.nonneg_iff_isPositive.mp (QuantumEffect.ofProjection P₁ hP₁).nonneg
    refine sub_nonneg.mp ?_
    rw [show (1 : H →L[ℂ] H) - ((E₀ : H →L[ℂ] H) + E₁) =
        ((1 : H →L[ℂ] H) - (P₀ + P₁)) + ((1 - b ^ 2 : ℝ) : ℂ) • P₁ by
      rw [QuantumEffect.coe_ofProjection, QuantumEffect.coe_scale,
        QuantumEffect.coe_ofProjection, ← algebraMap_smul ℂ (b ^ 2),
        Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]; abel]
    exact add_nonneg (sub_nonneg.mpr hP₀P₁) (ContinuousLinearMap.nonneg_iff_isPositive.mpr
      (hpos.smul_of_nonneg (Complex.zero_le_real.mpr (sub_nonneg.mpr hb2_le))))
  let A : QuantumEffect H := E₀.add E₁ hsum_le
  let u : H := ((1 / √2 : ℝ) : ℂ) • (e i₀ + e i₁)
  have hu_norm : ‖u‖ = 1 := by
    have hsum_sq : ‖e i₀ + e i₁‖ ^ 2 = 2 := by
      rw [sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℂ) _ _ h01,
        e.orthonormal.norm_eq_one i₀, e.orthonormal.norm_eq_one i₁]; norm_num
    have hsum : ‖e i₀ + e i₁‖ = √2 :=
      ((Real.sqrt_eq_iff_eq_sq (by norm_num) (norm_nonneg _)).mpr hsum_sq.symm).symm
    rw [norm_smul, Complex.norm_real, hsum, Real.norm_of_nonneg (by positivity), one_div,
      inv_mul_cancel₀ (by positivity)]
  let B : QuantumEffect H := QuantumEffect.ofProjection
    (InnerProductSpace.rankOne ℂ u u) (InnerProductSpace.isStarProjection_rankOne_self hu_norm)
  have hA₀ : (A : H →L[ℂ] H) (e i₀) = (1 : ℂ) • e i₀ := by
    rw [QuantumEffect.coe_add, add_apply, QuantumEffect.coe_ofProjection,
      QuantumEffect.coe_scale, smul_apply, QuantumEffect.coe_ofProjection,
      InnerProductSpace.rankOne_apply, InnerProductSpace.rankOne_apply, h00, h10]
    simp
  have hA₁ : (A : H →L[ℂ] H) (e i₁) = ((b ^ 2 : ℝ) : ℂ) • e i₁ := by
    rw [QuantumEffect.coe_add, add_apply, QuantumEffect.coe_ofProjection,
      QuantumEffect.coe_scale, smul_apply, QuantumEffect.coe_ofProjection,
      InnerProductSpace.rankOne_apply, InnerProductSpace.rankOne_apply, h01, h11]
    simp [← algebraMap_smul ℂ (b ^ 2)]
  have hsqrtA₀ : CFC.sqrt (A : H →L[ℂ] H) (e i₀) = (1 : ℂ) • e i₀ := by
    rw [sqrt_apply_of_apply_eq_smul A 1 zero_le_one (e i₀) hA₀, Real.sqrt_one, Complex.ofReal_one]
  have hsqrtA₁ : CFC.sqrt (A : H →L[ℂ] H) (e i₁) = (b : ℂ) • e i₁ := by
    rw [sqrt_apply_of_apply_eq_smul A (b ^ 2) hb2_pos.le (e i₁) hA₁, Real.sqrt_sq hb_pos.le]
  have hpow_pos₀ : complexPower A Complex.I (e i₀) = e i₀ := by
    rw [complexPower_apply_of_apply_eq_smul A 1 (e i₀) hA₀ Complex.I, scalarPowerFun_one, one_smul]
  have hb2_eq : b ^ 2 = Real.exp (-Real.pi) := by rw [sq, ← Real.exp_add]; ring_nf
  have hpow_neg₁ : complexPower A (-Complex.I) (e i₁) = (-1 : ℂ) • e i₁ := by
    rw [complexPower_apply_of_apply_eq_smul A (b ^ 2) (e i₁) hA₁ (-Complex.I),
      scalarPowerFun_of_pos hb2_pos, hb2_eq, Real.log_exp]
    rw [show -Complex.I * ((-Real.pi : ℝ) : ℂ) = Real.pi * Complex.I by push_cast; ring,
      Complex.exp_pi_mul_I]
  have hpow_pos₁ : complexPower A Complex.I (e i₁) = (-1 : ℂ) • e i₁ := by
    rw [complexPower_apply_of_apply_eq_smul A (b ^ 2) (e i₁) hA₁ Complex.I,
      scalarPowerFun_of_pos hb2_pos, hb2_eq, Real.log_exp]
    rw [show Complex.I * ((-Real.pi : ℝ) : ℂ) = -(Real.pi * Complex.I) by push_cast; ring,
      Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
  have hB₁ : (B : H →L[ℂ] H) (e i₁) = (1 / 2 : ℂ) • (e i₀ + e i₁) := by
    change InnerProductSpace.rankOne ℂ u u (e i₁) = (1 / 2 : ℂ) • (e i₀ + e i₁)
    rw [InnerProductSpace.rankOne_apply,
      show ⟪u, e i₁⟫_ℂ = ((1 / √2 : ℝ) : ℂ) by rw [inner_smul_left, inner_add_left, h01, h11]; simp,
      smul_smul, show ((1 / √2 : ℝ) : ℂ) * ((1 / √2 : ℝ) : ℂ) = 1 / 2 by
        rw [← Complex.ofReal_mul, one_div_mul_one_div, Real.mul_self_sqrt (by norm_num)]; norm_num]
  refine ⟨A, B, ?_⟩
  intro heq
  have hpt := DFunLike.congr_fun (congrArg QuantumEffect.toContinuousLinearMap heq) (e i₁)
  have htw : (twistedLudersProduct A B : H →L[ℂ] H) (e i₁) =
      (-(b / 2 : ℝ) : ℂ) • e i₀ + ((b ^ 2 / 2 : ℝ) : ℂ) • e i₁ := by
    rw [coe_twistedLudersProduct, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      hsqrtA₁, map_smul, hpow_neg₁, smul_smul, map_smul, hB₁, smul_smul,
      map_smul, map_add, hpow_pos₀, hpow_pos₁, map_smul, map_add, hsqrtA₀, map_smul, hsqrtA₁]
    simp only [smul_add, smul_smul, one_smul]
    congr 1 <;> congr 1 <;> push_cast <;> ring
  have hlu : (ludersProduct A B : H →L[ℂ] H) (e i₁) =
      ((b / 2 : ℝ) : ℂ) • e i₀ + ((b ^ 2 / 2 : ℝ) : ℂ) • e i₁ := by
    rw [coe_ludersProduct, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      hsqrtA₁, map_smul, hB₁, smul_smul, map_smul, map_add, hsqrtA₀, hsqrtA₁]
    simp only [smul_add, smul_smul, one_smul]
    congr 1 <;> congr 1 <;> push_cast <;> ring
  rw [htw, hlu] at hpt
  have hinner := congrArg (fun v : H => ⟪e i₀, v⟫_ℂ) hpt
  rw [inner_add_right, inner_smul_right, inner_smul_right,
    inner_add_right, inner_smul_right, inner_smul_right, h00, h01] at hinner
  simp only [mul_one, mul_zero, add_zero] at hinner
  linarith [show -(b / 2) = b / 2 by exact_mod_cast hinner]

/-- Negative answer to Gudder's Problem 1.1 on `EuclideanSpace ℂ (Fin 2)`: there exist quantum
effects `A, B` with `twistedLudersProduct A B ≠ ludersProduct A B`. -/
theorem exists_twistedLudersProduct_ne_ludersProduct_finTwo :
    ∃ A B : QuantumEffect (EuclideanSpace ℂ (Fin 2)),
      twistedLudersProduct A B ≠ ludersProduct A B :=
  exists_twistedLudersProduct_ne_ludersProduct_of_two_le_finrank (by simp)

/-- Negative answer to Gudder's Problem 1.1 on `EuclideanSpace ℂ (Fin 2)`:
`twistedLudersProduct ≠ ludersProduct`. -/
theorem twistedLudersProduct_ne_ludersProduct_finTwo :
    twistedLudersProduct (H := EuclideanSpace ℂ (Fin 2)) ≠
      ludersProduct (H := EuclideanSpace ℂ (Fin 2)) := by
  intro h
  obtain ⟨A, B, hne⟩ := exists_twistedLudersProduct_ne_ludersProduct_finTwo
  exact hne (congrFun (congrFun h A) B)

end ProblemOneOne

end

end Papers.arxiv_0812_0630
