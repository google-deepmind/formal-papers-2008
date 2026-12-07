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

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.StarOrder

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.CStarAlgebra.Fuglede

/-!
# Quantum Effects, Sequential Products, and the Generalized Lüders Product

This module formalizes the foundational objects and axioms of sequential operator effect algebras
from Liu Weihua and Wu Junde, *The Uniqueness Problem of Sequence Product on Operator Effect
Algebra $\mathcal{E}(H)$* (`arXiv:0812.0630v3`), under standard Lean axioms:

1. **Quantum effects** `QuantumEffect H` ($\mathcal{E}(H)$): bounded linear operators `A` on a
   complex Hilbert space `H` satisfying `0 ≤ A ≤ 1` in the Loewner order, equipped with partial
   order, bounded order (`0` and `1`), complementation `oneSub` ($I - A$), real scalar contraction
   `scale` ($a A$ for $a \in [0, 1]$), partial orthogonal sum `add` ($A \oplus B$ when
   $A + B \le I$), and sharp projection effects `IsProjectionEffect` ($\mathcal{P}(H)$).
2. **Sequential product axioms** `IsSequentialProduct`: the five-axiom system characterizing
   sequential products on $\mathcal{E}(H)$ (additivity in the second argument, left identity for
   $I$, zero-product symmetry, complement and restricted associativity under commutativity, and
   commutant preservation under sequential products and orthogonal sums).
3. **Generalized Lüders product** `ludersProduct` ($A \circ B = A^{1/2} B A^{1/2}$): defined via
   the continuous functional calculus square root `CFC.sqrt` and shown to satisfy
   `IsSequentialProduct` on every complex Hilbert space `H`, accompanied by explicit
   non-commuting effect witnesses on `EuclideanSpace ℂ (Fin 2)`.

## Main declarations

* `Papers.«arxiv-0812.0630».QuantumEffect`
* `Papers.«arxiv-0812.0630».QuantumEffect.oneSub`
* `Papers.«arxiv-0812.0630».QuantumEffect.scale`
* `Papers.«arxiv-0812.0630».QuantumEffect.add`
* `Papers.«arxiv-0812.0630».QuantumEffect.IsProjectionEffect`
* `Papers.«arxiv-0812.0630».QuantumEffect.ofProjection`
* `Papers.«arxiv-0812.0630».QuantumEffect.eq_zero_of_le_projection_of_le_oneSub`
* `Papers.«arxiv-0812.0630».IsSequentialProduct`
* `Papers.«arxiv-0812.0630».ludersProduct`
* `Papers.«arxiv-0812.0630».instIsSequentialProductLuders`
* `Papers.«arxiv-0812.0630».diagEffectFinTwo`
* `Papers.«arxiv-0812.0630».offDiagProjEffectFinTwo`

## Source correspondence

`main.tex` (`arXiv:0812.0630v3`, Section 1):
* Operator effect algebra $\mathcal{E}(H)$ and sharp projections $\mathcal{P}(H)$:
  `QuantumEffect`, `QuantumEffect.oneSub`, `QuantumEffect.scale`, `QuantumEffect.add`,
  `QuantumEffect.IsProjectionEffect`, `QuantumEffect.ofProjection`.
* Sequential product axioms (S1)–(S5): `IsSequentialProduct`.
* Generalized Lüders sequential product $A \circ B = A^{1/2} B A^{1/2}$:
  `ludersProduct`, `instIsSequentialProductLuders`.
-/

namespace Papers.arxiv_0812_0630

open scoped ComplexOrder InnerProductSpace NNReal

@[expose] public section

section QuantumEffects

/-- A quantum effect on a complex Hilbert space `H` is a bounded linear operator `A` satisfying
`0 ≤ A ≤ 1` in the Loewner operator order. -/
@[ext]
structure QuantumEffect (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] where
  /-- The underlying bounded linear operator on `H`. -/
  toContinuousLinearMap : H →L[ℂ] H
  /-- Nonnegativity `0 ≤ A` in the Loewner order. -/
  nonneg : 0 ≤ toContinuousLinearMap
  /-- Upper bound `A ≤ 1` in the Loewner order. -/
  le_one : toContinuousLinearMap ≤ 1

namespace QuantumEffect

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

instance : CoeOut (QuantumEffect H) (H →L[ℂ] H) :=
  ⟨QuantumEffect.toContinuousLinearMap⟩

@[simp]
theorem coe_mk (T : H →L[ℂ] H) (h0 : 0 ≤ T) (h1 : T ≤ 1) :
    ((⟨T, h0, h1⟩ : QuantumEffect H) : H →L[ℂ] H) = T :=
  rfl

@[simp]
theorem eta (A : QuantumEffect H) :
    (⟨(A : H →L[ℂ] H), A.nonneg, A.le_one⟩ : QuantumEffect H) = A :=
  rfl

theorem coe_injective : Function.Injective ((↑) : QuantumEffect H → H →L[ℂ] H) :=
  fun _ _ h => QuantumEffect.ext h

@[simp]
theorem coe_inj {A B : QuantumEffect H} : (A : H →L[ℂ] H) = B ↔ A = B :=
  coe_injective.eq_iff

noncomputable instance : Zero (QuantumEffect H) where
  zero := ⟨0, le_rfl, zero_le_one⟩

@[simp, grind =]
theorem coe_zero : ((0 : QuantumEffect H) : H →L[ℂ] H) = 0 :=
  rfl

noncomputable instance : One (QuantumEffect H) where
  one := ⟨1, zero_le_one, le_rfl⟩

@[simp, grind =]
theorem coe_one : ((1 : QuantumEffect H) : H →L[ℂ] H) = 1 :=
  rfl

noncomputable instance : Inhabited (QuantumEffect H) :=
  ⟨0⟩

noncomputable instance : PartialOrder (QuantumEffect H) :=
  PartialOrder.lift ((↑) : QuantumEffect H → H →L[ℂ] H) coe_injective

@[simp, grind =]
theorem le_def {A B : QuantumEffect H} : A ≤ B ↔ (A : H →L[ℂ] H) ≤ B :=
  Iff.rfl

@[simp, grind =]
theorem lt_def {A B : QuantumEffect H} : A < B ↔ (A : H →L[ℂ] H) < B :=
  Iff.rfl

noncomputable instance : BoundedOrder (QuantumEffect H) where
  top := 1
  le_top A := A.le_one
  bot := 0
  bot_le A := A.nonneg

@[simp]
theorem top_eq_one : (⊤ : QuantumEffect H) = 1 :=
  rfl

@[simp]
theorem bot_eq_zero : (⊥ : QuantumEffect H) = 0 :=
  rfl

/-- Every quantum effect is self-adjoint. -/
theorem isSelfAdjoint (A : QuantumEffect H) : IsSelfAdjoint (A : H →L[ℂ] H) :=
  IsSelfAdjoint.of_nonneg A.nonneg

/-- Every quantum effect is normal. -/
theorem isStarNormal (A : QuantumEffect H) : IsStarNormal (A : H →L[ℂ] H) :=
  A.isSelfAdjoint.isStarNormal

/-- Every quantum effect is a contraction: `‖A‖ ≤ 1`. -/
theorem opNorm_le_one (A : QuantumEffect H) : ‖(A : H →L[ℂ] H)‖ ≤ 1 :=
  (CStarAlgebra.norm_le_one_iff_of_nonneg (A : H →L[ℂ] H) A.nonneg).mpr A.le_one

/-- For every quantum effect `A` and vector `x`, `0 ≤ re ⟪x, A x⟫`. -/
theorem re_inner_nonneg (A : QuantumEffect H) (x : H) :
    0 ≤ RCLike.re ⟪x, (A : H →L[ℂ] H) x⟫_ℂ :=
  (ContinuousLinearMap.nonneg_iff_isPositive.mp A.nonneg).re_inner_nonneg_right x

/-- For every quantum effect `A` and vector `x`, `re ⟪x, A x⟫ ≤ ‖x‖ ^ 2`. -/
theorem re_inner_le_norm_sq (A : QuantumEffect H) (x : H) :
    RCLike.re ⟪x, (A : H →L[ℂ] H) x⟫_ℂ ≤ ‖x‖ ^ 2 := by
  have h := (ContinuousLinearMap.nonneg_iff_isPositive.mp
    (sub_nonneg.mpr A.le_one)).re_inner_nonneg_right x
  rw [sub_apply, one_apply_eq_self, inner_sub_right, map_sub, inner_self_eq_norm_sq_to_K,
    ← RCLike.ofReal_pow, RCLike.ofReal_re, sub_nonneg] at h
  exact h

/-- The complement `1 - A` of a quantum effect `A`. -/
noncomputable def oneSub (A : QuantumEffect H) : QuantumEffect H where
  toContinuousLinearMap := 1 - (A : H →L[ℂ] H)
  nonneg := sub_nonneg.mpr A.le_one
  le_one := sub_le_self _ A.nonneg

@[simp, grind =]
theorem coe_oneSub (A : QuantumEffect H) :
    ((A.oneSub : QuantumEffect H) : H →L[ℂ] H) = 1 - (A : H →L[ℂ] H) :=
  rfl

@[simp]
theorem oneSub_oneSub (A : QuantumEffect H) : A.oneSub.oneSub = A :=
  QuantumEffect.ext (sub_sub_cancel 1 _)

@[simp]
theorem oneSub_zero : (0 : QuantumEffect H).oneSub = 1 :=
  QuantumEffect.ext (sub_zero 1)

@[simp]
theorem oneSub_one : (1 : QuantumEffect H).oneSub = 0 :=
  QuantumEffect.ext (sub_self 1)

theorem oneSub_le_oneSub {A B : QuantumEffect H} : A.oneSub ≤ B.oneSub ↔ B ≤ A := by
  rw [le_def, ContinuousLinearMap.le_def, coe_oneSub, coe_oneSub, sub_sub_sub_cancel_left]
  rfl

/-- Real scalar contraction `a • A` of a quantum effect `A` by `a ∈ [0, 1]`. -/
noncomputable def scale (a : ℝ) (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1) (A : QuantumEffect H) :
    QuantumEffect H where
  toContinuousLinearMap := a • (A : H →L[ℂ] H)
  nonneg := by
    have ha_c : (0 : ℂ) ≤ a := by exact_mod_cast ha₀
    rw [← algebraMap_smul ℂ a (A : H →L[ℂ] H)]
    exact smul_nonneg ha_c A.nonneg
  le_one := by
    have ha_c : (0 : ℂ) ≤ a := by exact_mod_cast ha₀
    rw [← algebraMap_smul ℂ a (A : H →L[ℂ] H)]
    calc
      (a : ℂ) • (A : H →L[ℂ] H)
        ≤ (a : ℂ) • (1 : H →L[ℂ] H) := smul_le_smul_of_nonneg_left A.le_one ha_c
      _ ≤ (1 : ℂ) • (1 : H →L[ℂ] H) :=
          smul_le_smul_of_nonneg_right (Complex.real_le_real.mpr ha₁) zero_le_one
      _ = 1 := one_smul ℂ _

@[simp, grind =]
theorem coe_scale (a : ℝ) (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1) (A : QuantumEffect H) :
    ((scale a ha₀ ha₁ A : QuantumEffect H) : H →L[ℂ] H) = a • (A : H →L[ℂ] H) :=
  rfl

@[simp]
theorem scale_zero_left (A : QuantumEffect H) (ha₀ : (0 : ℝ) ≤ 0 := le_rfl)
    (ha₁ : (0 : ℝ) ≤ 1 := zero_le_one) :
    scale 0 ha₀ ha₁ A = 0 :=
  QuantumEffect.ext (zero_smul ℝ _)

@[simp]
theorem scale_one_left (A : QuantumEffect H) (ha₀ : (0 : ℝ) ≤ 1 := zero_le_one)
    (ha₁ : (1 : ℝ) ≤ 1 := le_rfl) :
    scale 1 ha₀ ha₁ A = A :=
  QuantumEffect.ext (one_smul ℝ _)

@[simp]
theorem scale_zero_right (a : ℝ) (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1) :
    scale a ha₀ ha₁ (0 : QuantumEffect H) = 0 :=
  QuantumEffect.ext (smul_zero a)

/-- Partial orthogonal sum `A ⊕ B` of two quantum effects satisfying `A + B ≤ 1`. -/
noncomputable def add (A B : QuantumEffect H) (hAB : (A : H →L[ℂ] H) + B ≤ 1) :
    QuantumEffect H where
  toContinuousLinearMap := (A : H →L[ℂ] H) + B
  nonneg := add_nonneg A.nonneg B.nonneg
  le_one := hAB

@[simp, grind =]
theorem coe_add (A B : QuantumEffect H) (hAB : (A : H →L[ℂ] H) + B ≤ 1) :
    ((A.add B hAB : QuantumEffect H) : H →L[ℂ] H) = (A : H →L[ℂ] H) + B :=
  rfl

/-- A quantum effect is a sharp projection effect when its underlying operator is a star
projection. -/
def IsProjectionEffect (E : QuantumEffect H) : Prop :=
  IsStarProjection (E : H →L[ℂ] H)

@[simp]
theorem isProjectionEffect_iff (E : QuantumEffect H) :
    IsProjectionEffect E ↔ IsStarProjection (E : H →L[ℂ] H) :=
  Iff.rfl

/-- Construct a quantum effect from a star projection on `H`. -/
noncomputable def ofProjection (E : H →L[ℂ] H) (hE : IsStarProjection E) : QuantumEffect H where
  toContinuousLinearMap := E
  nonneg := ContinuousLinearMap.nonneg_iff_isPositive.mpr (.of_isStarProjection hE)
  le_one := sub_nonneg.mp <|
    ContinuousLinearMap.nonneg_iff_isPositive.mpr (.of_isStarProjection hE.one_sub)

@[simp]
theorem coe_ofProjection (E : H →L[ℂ] H) (hE : IsStarProjection E) :
    ((ofProjection E hE : QuantumEffect H) : H →L[ℂ] H) = E :=
  rfl

theorem isProjectionEffect_oneSub {E : QuantumEffect H} (hE : IsProjectionEffect E) :
    IsProjectionEffect E.oneSub :=
  hE.one_sub

theorem isProjectionEffect_zero : IsProjectionEffect (0 : QuantumEffect H) :=
  IsStarProjection.zero _

theorem isProjectionEffect_one : IsProjectionEffect (1 : QuantumEffect H) :=
  IsStarProjection.one _

/-- Sharpness of projection effects: any effect dominated by both a projection effect `E` and
its complement `1 - E` must vanish. -/
theorem eq_zero_of_le_projection_of_le_oneSub {E X : QuantumEffect H}
    (hE : IsProjectionEffect E) (h1 : X ≤ E) (h2 : X ≤ E.oneSub) : X = 0 := by
  have hx1 : (X : H →L[ℂ] H) * E = X :=
    (hE.mul_right_and_mul_left_of_nonneg_of_le X.nonneg h1).1
  have hx2 : (X : H →L[ℂ] H) * (1 - E) = X :=
    (hE.one_sub.mul_right_and_mul_left_of_nonneg_of_le X.nonneg h2).1
  ext
  rw [coe_zero, ← hx2, mul_sub, mul_one, hx1, sub_self]

end QuantumEffect

end QuantumEffects

section SequentialProduct

/-- A sequential product on `QuantumEffect H` is a binary operation satisfying the five
operational axioms of sequential operator effect algebras: additivity in the second argument,
left unit `1`, symmetry on vanishing products, complement and restricted associativity for
commuting pairs, and closure of commutants under sequential products and orthogonal sums. -/
class IsSequentialProduct {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H]
    (seq : QuantumEffect H → QuantumEffect H → QuantumEffect H) : Prop where
  /-- Additivity bound in the second argument when `B + C ≤ 1`. -/
  add_le_one : ∀ A B C : QuantumEffect H, (B : H →L[ℂ] H) + C ≤ 1 →
    (seq A B : H →L[ℂ] H) + seq A C ≤ 1
  /-- Additivity in the second argument on orthogonal sums `B ⊕ C`. -/
  seq_add : ∀ A B C : QuantumEffect H, (hBC : (B : H →L[ℂ] H) + C ≤ 1) →
    (seq A B : H →L[ℂ] H) + seq A C = seq A (QuantumEffect.add B C hBC)
  /-- Left unit law `seq 1 A = A`. -/
  one_seq : ∀ A : QuantumEffect H, seq 1 A = A
  /-- Symmetry when the sequential product vanishes. -/
  comm_of_seq_eq_zero : ∀ A B : QuantumEffect H, seq A B = 0 → seq A B = seq B A
  /-- Commuting effects commute with complements. -/
  comm_oneSub : ∀ A B : QuantumEffect H, seq A B = seq B A → seq A B.oneSub = seq B.oneSub A
  /-- Restricted associativity for sequentially commuting pairs. -/
  seq_assoc_of_comm : ∀ A B C : QuantumEffect H, seq A B = seq B A →
    seq A (seq B C) = seq (seq A B) C
  /-- Commutant closure under sequential products. -/
  comm_seq_of_comm : ∀ A B C : QuantumEffect H, seq C A = seq A C → seq C B = seq B C →
    seq C (seq A B) = seq (seq A B) C
  /-- Commutant closure under orthogonal sums. -/
  comm_add_of_comm : ∀ A B C : QuantumEffect H, seq C A = seq A C → seq C B = seq B C →
    (hAB : (A : H →L[ℂ] H) + B ≤ 1) →
    seq C (QuantumEffect.add A B hAB) = seq (QuantumEffect.add A B hAB) C

end SequentialProduct

section LudersProduct

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The generalized Lüders product `A ∘ B = A^{1/2} B A^{1/2}` on `QuantumEffect H`. -/
noncomputable def ludersProduct (A B : QuantumEffect H) : QuantumEffect H where
  toContinuousLinearMap :=
    CFC.sqrt (A : H →L[ℂ] H) ∘L (B : H →L[ℂ] H) ∘L CFC.sqrt (A : H →L[ℂ] H)
  nonneg := by
    set s : H →L[ℂ] H := CFC.sqrt (A : H →L[ℂ] H)
    have hs_sa : IsSelfAdjoint s := IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg _)
    have hb_pos : (B : H →L[ℂ] H).IsPositive :=
      ContinuousLinearMap.nonneg_iff_isPositive.mp B.nonneg
    have hconj := hb_pos.conj_adjoint s
    rw [← ContinuousLinearMap.star_eq_adjoint, hs_sa.star_eq] at hconj
    exact ContinuousLinearMap.nonneg_iff_isPositive.mpr hconj
  le_one := by
    set s : H →L[ℂ] H := CFC.sqrt (A : H →L[ℂ] H)
    have hs_sa : IsSelfAdjoint s := IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg _)
    have h1b_pos : (1 - (B : H →L[ℂ] H)).IsPositive :=
      ContinuousLinearMap.nonneg_iff_isPositive.mp (sub_nonneg.mpr B.le_one)
    have hconj := h1b_pos.conj_adjoint s
    rw [← ContinuousLinearMap.star_eq_adjoint, hs_sa.star_eq] at hconj
    have hle : s ∘L (B : H →L[ℂ] H) ∘L s ≤ (A : H →L[ℂ] H) := by
      rw [ContinuousLinearMap.le_def]
      convert hconj using 1
      ext x
      have hsq : s * s = (A : H →L[ℂ] H) := CFC.sqrt_mul_sqrt_self _ A.nonneg
      have hsqx : s (s x) = (A : H →L[ℂ] H) x := by
        simpa [ContinuousLinearMap.mul_def] using DFunLike.congr_fun hsq x
      simp [hsqx, sub_eq_add_neg]
    exact hle.trans A.le_one

@[simp]
theorem coe_ludersProduct (A B : QuantumEffect H) :
    ((ludersProduct A B : QuantumEffect H) : H →L[ℂ] H) =
      CFC.sqrt (A : H →L[ℂ] H) ∘L (B : H →L[ℂ] H) ∘L CFC.sqrt (A : H →L[ℂ] H) :=
  rfl

private lemma commute_sqrt {a b : H →L[ℂ] H} (h : Commute a b) :
    Commute (CFC.sqrt a) b := by
  rw [CFC.sqrt]
  exact Commute.cfcₙ_nnreal h NNReal.sqrt

private theorem ludersProduct_comm_of_commute {A B : QuantumEffect H}
    (hab : Commute (A : H →L[ℂ] H) B) :
    ludersProduct A B = ludersProduct B A := by
  have hst : Commute (CFC.sqrt (A : H →L[ℂ] H)) (CFC.sqrt (B : H →L[ℂ] H)) :=
    (commute_sqrt (commute_sqrt hab).symm).symm
  apply QuantumEffect.ext
  simp only [coe_ludersProduct, ← ContinuousLinearMap.mul_def]
  calc
    CFC.sqrt (A : H →L[ℂ] H) * (B * CFC.sqrt (A : H →L[ℂ] H))
      = CFC.sqrt (A : H →L[ℂ] H) * ((CFC.sqrt (B : H →L[ℂ] H) * CFC.sqrt (B : H →L[ℂ] H)) *
          CFC.sqrt (A : H →L[ℂ] H)) := by rw [CFC.sqrt_mul_sqrt_self _ B.nonneg]
    _ = (CFC.sqrt (A : H →L[ℂ] H) * CFC.sqrt (B : H →L[ℂ] H)) *
          (CFC.sqrt (B : H →L[ℂ] H) * CFC.sqrt (A : H →L[ℂ] H)) := by simp only [mul_assoc]
    _ = (CFC.sqrt (B : H →L[ℂ] H) * CFC.sqrt (A : H →L[ℂ] H)) *
          (CFC.sqrt (A : H →L[ℂ] H) * CFC.sqrt (B : H →L[ℂ] H)) := by rw [hst.eq]
    _ = CFC.sqrt (B : H →L[ℂ] H) * ((CFC.sqrt (A : H →L[ℂ] H) * CFC.sqrt (A : H →L[ℂ] H)) *
          CFC.sqrt (B : H →L[ℂ] H)) := by simp only [mul_assoc]
    _ = CFC.sqrt (B : H →L[ℂ] H) * (A * CFC.sqrt (B : H →L[ℂ] H)) := by
          rw [CFC.sqrt_mul_sqrt_self _ A.nonneg]

private theorem commute_of_ludersProduct_eq {A B : QuantumEffect H}
    (h : ludersProduct A B = ludersProduct B A) :
    Commute (A : H →L[ℂ] H) B := by
  let a : H →L[ℂ] H := A
  let b : H →L[ℂ] H := B
  let s : H →L[ℂ] H := CFC.sqrt a
  let t : H →L[ℂ] H := CFC.sqrt b
  have hs_sa : IsSelfAdjoint s := IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg a)
  have ht_sa : IsSelfAdjoint t := IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg b)
  have hop : s * b * s = t * a * t := by
    have := congrArg QuantumEffect.toContinuousLinearMap h
    simpa [a, b, s, t, coe_ludersProduct, ← ContinuousLinearMap.mul_def, mul_assoc] using this
  have hst_eq : s * (t * t) * s = t * (s * s) * t := by
    simpa [s, t, CFC.sqrt_mul_sqrt_self a A.nonneg, CFC.sqrt_mul_sqrt_self b B.nonneg] using hop
  let u : H →L[ℂ] H := t * s
  have hu_star : star u = s * t := by
    rw [star_mul, hs_sa.star_eq, ht_sa.star_eq]
  have hu_norm : IsStarNormal u := by
    refine ⟨?_⟩
    rw [hu_star]
    calc
      (s * t) * (t * s) = s * (t * t) * s := by simp only [mul_assoc]
      _ = t * (s * s) * t := hst_eq
      _ = (t * s) * (s * t) := by simp only [mul_assoc]
  have hsemi : SemiconjBy s u (star u) := by
    rw [SemiconjBy, hu_star, mul_assoc]
  have hsemi_star := hsemi.star_right hu_norm hu_norm.star
  rw [hu_star, star_mul, ht_sa.star_eq, hs_sa.star_eq] at hsemi_star
  have hat : Commute a t := by
    rw [Commute, SemiconjBy, ← CFC.sqrt_mul_sqrt_self a A.nonneg]
    simpa [s, t, SemiconjBy, mul_assoc] using hsemi_star.eq
  change Commute a b
  rw [Commute, SemiconjBy, ← CFC.sqrt_mul_sqrt_self b B.nonneg]
  exact (hat.mul_right hat).eq

/-- Two quantum effects commute under `ludersProduct` if and only if their underlying operators
commute. -/
theorem ludersProduct_comm_iff (A B : QuantumEffect H) :
    ludersProduct A B = ludersProduct B A ↔ Commute (A : H →L[ℂ] H) B :=
  ⟨commute_of_ludersProduct_eq, ludersProduct_comm_of_commute⟩

/-- The generalized Lüders product `A ∘ B = A^{1/2} B A^{1/2}` is a sequential product on
`QuantumEffect H` for every complex Hilbert space `H`. -/
noncomputable instance instIsSequentialProductLuders :
    IsSequentialProduct (ludersProduct (H := H)) where
  seq_add A B C hBC := by
    simp only [coe_ludersProduct, QuantumEffect.coe_add, ← ContinuousLinearMap.mul_def,
      mul_add, add_mul]
  add_le_one A B C hBC := by
    have hsum : (ludersProduct A B : H →L[ℂ] H) + ludersProduct A C =
        ludersProduct A (B.add C hBC) := by
      simp only [coe_ludersProduct, QuantumEffect.coe_add, ← ContinuousLinearMap.mul_def,
        mul_add, add_mul]
    rw [hsum]
    exact (ludersProduct A (B.add C hBC)).le_one
  one_seq A := by
    apply QuantumEffect.ext
    simp [← ContinuousLinearMap.mul_def]
  comm_of_seq_eq_zero A B h := by
    let a : H →L[ℂ] H := A
    let b : H →L[ℂ] H := B
    let s : H →L[ℂ] H := CFC.sqrt a
    let t : H →L[ℂ] H := CFC.sqrt b
    have hs_sa : IsSelfAdjoint s := IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg a)
    have ht_sa : IsSelfAdjoint t := IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg b)
    have hop : s * b * s = 0 := by
      have := congrArg QuantumEffect.toContinuousLinearMap h
      simpa [a, b, s, coe_ludersProduct, ← ContinuousLinearMap.mul_def, mul_assoc] using this
    have hts_zero : t * s = 0 := by
      rw [← norm_eq_zero, ← mul_self_eq_zero, ← CStarRing.norm_star_mul_self, star_mul,
        hs_sa.star_eq, ht_sa.star_eq]
      have hprod : (s * t) * (t * s) = 0 := by
        calc
          (s * t) * (t * s) = s * (t * t) * s := by simp only [mul_assoc]
          _ = s * b * s := by rw [CFC.sqrt_mul_sqrt_self b B.nonneg]
          _ = 0 := hop
      rw [hprod, norm_zero]
    have hst_zero : s * t = 0 := by
      have := congrArg star hts_zero
      simpa [star_mul, hs_sa.star_eq, ht_sa.star_eq] using this
    rw [h]
    apply QuantumEffect.ext
    simp only [QuantumEffect.coe_zero, coe_ludersProduct, ← ContinuousLinearMap.mul_def]
    calc
      (0 : H →L[ℂ] H) = (t * s) * (s * t) := by rw [hts_zero, zero_mul]
      _ = t * ((s * s) * t) := by simp only [mul_assoc]
      _ = t * (a * t) := by rw [CFC.sqrt_mul_sqrt_self a A.nonneg]
  comm_oneSub A B h := by
    rw [ludersProduct_comm_iff] at h ⊢
    simpa [QuantumEffect.coe_oneSub] using (Commute.one_right (A : H →L[ℂ] H)).sub_right h
  seq_assoc_of_comm A B C h := by
    have hab : Commute (A : H →L[ℂ] H) B := (ludersProduct_comm_iff A B).mp h
    let a : H →L[ℂ] H := A
    let b : H →L[ℂ] H := B
    let c : H →L[ℂ] H := C
    let s : H →L[ℂ] H := CFC.sqrt a
    let t : H →L[ℂ] H := CFC.sqrt b
    have hst : Commute s t := (commute_sqrt (commute_sqrt hab).symm).symm
    have hst_nn : 0 ≤ s * t :=
      Commute.mul_nonneg (CFC.sqrt_nonneg a) (CFC.sqrt_nonneg b) hst
    have hst_sq : (s * t) * (s * t) = (ludersProduct A B : H →L[ℂ] H) := by
      rw [coe_ludersProduct, ← ContinuousLinearMap.mul_def, ← ContinuousLinearMap.mul_def]
      calc
        (s * t) * (s * t) = (s * t) * (t * s) := by rw [hst.eq]
        _ = s * ((t * t) * s) := by simp only [mul_assoc]
        _ = s * (b * s) := by rw [CFC.sqrt_mul_sqrt_self b B.nonneg]
    have hsqrt_ab : CFC.sqrt (ludersProduct A B : H →L[ℂ] H) = s * t :=
      CFC.sqrt_unique hst_sq hst_nn
    apply QuantumEffect.ext
    conv_rhs => rw [coe_ludersProduct, hsqrt_ab]
    simp only [coe_ludersProduct, ← ContinuousLinearMap.mul_def]
    calc
      s * ((t * (c * t)) * s) = (s * t) * (c * (t * s)) := by simp only [mul_assoc]
      _ = (s * t) * (c * (s * t)) := by rw [hst.eq]
  comm_seq_of_comm A B C hCA hCB := by
    rw [ludersProduct_comm_iff] at hCA hCB ⊢
    have hcs : Commute (C : H →L[ℂ] H) (CFC.sqrt (A : H →L[ℂ] H)) :=
      (commute_sqrt hCA.symm).symm
    simp only [coe_ludersProduct, ← ContinuousLinearMap.mul_def]
    exact (hcs.mul_right hCB).mul_right hcs
  comm_add_of_comm A B C hCA hCB hAB := by
    rw [ludersProduct_comm_iff] at hCA hCB ⊢
    simpa [QuantumEffect.coe_add] using hCA.add_right hCB

end LudersProduct

end

public section

section Witnesses

private lemma finTwoSingle_inner (i j : Fin 2) :
    ⟪EuclideanSpace.single i (1 : ℂ), EuclideanSpace.single j (1 : ℂ)⟫_ℂ =
      if i = j then 1 else 0 := by
  simp [EuclideanSpace.inner_single_left]

private lemma finTwo_rankOne_zero_add_one :
    InnerProductSpace.rankOne ℂ
        (EuclideanSpace.single 0 (1 : ℂ)) (EuclideanSpace.single 0 (1 : ℂ)) +
      InnerProductSpace.rankOne ℂ
        (EuclideanSpace.single 1 (1 : ℂ)) (EuclideanSpace.single 1 (1 : ℂ)) =
      (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) := by
  ext x i
  have h0 : ⟪EuclideanSpace.single 0 (1 : ℂ), x⟫_ℂ = x.ofLp 0 := by
    simp [EuclideanSpace.inner_single_left]
  have h1 : ⟪EuclideanSpace.single 1 (1 : ℂ), x⟫_ℂ = x.ofLp 1 := by
    simp [EuclideanSpace.inner_single_left]
  rw [add_apply, InnerProductSpace.rankOne_apply, InnerProductSpace.rankOne_apply, h0, h1,
    one_apply_eq_self]
  fin_cases i <;> simp

/-- Non-sharp diagonal quantum effect on `EuclideanSpace ℂ (Fin 2)` with distinct eigenvalues `1`
and `1 / 2`. -/
noncomputable def diagEffectFinTwo : QuantumEffect (EuclideanSpace ℂ (Fin 2)) :=
  let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 (1 : ℂ)
  let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 (1 : ℂ)
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have he₁ : ‖e₁‖ = 1 := by simp [e₁]
  let P₀ := QuantumEffect.ofProjection
    (InnerProductSpace.rankOne ℂ e₀ e₀)
    (InnerProductSpace.isStarProjection_rankOne_self he₀)
  let P₁ := QuantumEffect.ofProjection
    (InnerProductSpace.rankOne ℂ e₁ e₁)
    (InnerProductSpace.isStarProjection_rankOne_self he₁)
  let halfP₁ := P₁.scale (1 / 2) (by norm_num) (by norm_num)
  P₀.add halfP₁ (by
    have hp₁_pos : (InnerProductSpace.rankOne ℂ e₁ e₁).IsPositive :=
      InnerProductSpace.isPositive_rankOne_self e₁
    have hhalf_pos : (((1 / 2 : ℝ) : ℂ) • InnerProductSpace.rankOne ℂ e₁ e₁).IsPositive :=
      hp₁_pos.smul_of_nonneg (by exact_mod_cast (by norm_num : (0 : ℝ) ≤ 1 / 2))
    have hsub_nonneg :
        0 ≤ 1 - ((P₀ : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) + halfP₁) := by
      rw [ContinuousLinearMap.nonneg_iff_isPositive]
      convert hhalf_pos using 1
      simp only [P₀, P₁, halfP₁, QuantumEffect.coe_scale, QuantumEffect.coe_ofProjection,
        ← algebraMap_smul ℂ (1 / 2 : ℝ)]
      rw [← finTwo_rankOne_zero_add_one, add_sub_add_left_eq_sub]
      calc
        InnerProductSpace.rankOne ℂ e₁ e₁ -
            ((1 / 2 : ℝ) : ℂ) • InnerProductSpace.rankOne ℂ e₁ e₁
          = ((1 : ℂ) - ((1 / 2 : ℝ) : ℂ)) • InnerProductSpace.rankOne ℂ e₁ e₁ := by
                rw [sub_smul, one_smul]
        _ = ((1 / 2 : ℝ) : ℂ) • InnerProductSpace.rankOne ℂ e₁ e₁ := by
                congr 1
                norm_num
    exact sub_nonneg.mp hsub_nonneg)

private lemma diagEffectFinTwo_apply_zero :
    (diagEffectFinTwo : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
      (EuclideanSpace.single 0 (1 : ℂ)) = EuclideanSpace.single 0 (1 : ℂ) := by
  rw [diagEffectFinTwo, QuantumEffect.coe_add, add_apply, QuantumEffect.coe_scale, smul_apply,
    QuantumEffect.coe_ofProjection, QuantumEffect.coe_ofProjection,
    InnerProductSpace.rankOne_apply, InnerProductSpace.rankOne_apply,
    finTwoSingle_inner, finTwoSingle_inner]
  simp

private lemma diagEffectFinTwo_apply_one :
    (diagEffectFinTwo : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
      (EuclideanSpace.single 1 (1 : ℂ)) = (1 / 2 : ℂ) • EuclideanSpace.single 1 (1 : ℂ) := by
  rw [diagEffectFinTwo, QuantumEffect.coe_add, add_apply, QuantumEffect.coe_scale, smul_apply,
    QuantumEffect.coe_ofProjection, QuantumEffect.coe_ofProjection,
    InnerProductSpace.rankOne_apply, InnerProductSpace.rankOne_apply,
    finTwoSingle_inner, finTwoSingle_inner]
  simp only [zero_ne_one, ↓reduceIte, zero_smul, one_smul, zero_add]
  rw [← algebraMap_smul ℂ]
  norm_num

private lemma diagPlusVec_norm :
    ‖((1 / √2 : ℝ) : ℂ) •
        (EuclideanSpace.single (0 : Fin 2) (1 : ℂ) +
          EuclideanSpace.single (1 : Fin 2) (1 : ℂ))‖ = 1 := by
  let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 (1 : ℂ)
  let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 (1 : ℂ)
  have horth : ⟪e₀, e₁⟫_ℂ = 0 := by simp [e₀, e₁, finTwoSingle_inner]
  have h0 : ‖e₀‖ = 1 := by simp [e₀]
  have h1 : ‖e₁‖ = 1 := by simp [e₁]
  have hsum_sq : ‖e₀ + e₁‖ ^ 2 = 2 := by
    rw [sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℂ) _ _ horth, h0, h1]
    norm_num
  have hsum : ‖e₀ + e₁‖ = √2 :=
    ((Real.sqrt_eq_iff_eq_sq (by norm_num) (norm_nonneg _)).mpr hsum_sq.symm).symm
  change ‖((1 / √2 : ℝ) : ℂ) • (e₀ + e₁)‖ = 1
  rw [norm_smul, Complex.norm_real, hsum, Real.norm_of_nonneg (by positivity), one_div,
    inv_mul_cancel₀ (by positivity)]

/-- Rank-one projection quantum effect on `EuclideanSpace ℂ (Fin 2)` onto the diagonal line
`ℂ ∙ (1/√2, 1/√2)`, which does not commute with `diagEffectFinTwo`. -/
noncomputable def offDiagProjEffectFinTwo : QuantumEffect (EuclideanSpace ℂ (Fin 2)) :=
  let u : EuclideanSpace ℂ (Fin 2) :=
    ((1 / √2 : ℝ) : ℂ) •
      (EuclideanSpace.single (0 : Fin 2) (1 : ℂ) + EuclideanSpace.single (1 : Fin 2) (1 : ℂ))
  QuantumEffect.ofProjection
    (InnerProductSpace.rankOne ℂ u u)
    (InnerProductSpace.isStarProjection_rankOne_self diagPlusVec_norm)

/-- `diagEffectFinTwo` is strictly positive: `0 < diagEffectFinTwo`. -/
theorem zero_lt_diagEffectFinTwo : 0 < diagEffectFinTwo := by
  refine lt_of_le_of_ne diagEffectFinTwo.nonneg ?_
  intro h0
  have hpt := congrArg
    (fun A : QuantumEffect (EuclideanSpace ℂ (Fin 2)) =>
      ((A : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
        (EuclideanSpace.single 0 (1 : ℂ))).ofLp 0) h0
  simp [diagEffectFinTwo_apply_zero] at hpt

/-- `diagEffectFinTwo` is strictly below `1`: `diagEffectFinTwo < 1`. -/
theorem diagEffectFinTwo_lt_one : diagEffectFinTwo < 1 := by
  refine lt_of_le_of_ne diagEffectFinTwo.le_one ?_
  intro h1
  have hpt := congrArg
    (fun A : QuantumEffect (EuclideanSpace ℂ (Fin 2)) =>
      ((A : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
        (EuclideanSpace.single 1 (1 : ℂ))).ofLp 1) h1
  simp [diagEffectFinTwo_apply_one] at hpt

/-- `offDiagProjEffectFinTwo` is a sharp projection effect. -/
theorem isProjectionEffect_offDiagProjEffectFinTwo :
    offDiagProjEffectFinTwo.IsProjectionEffect :=
  InnerProductSpace.isStarProjection_rankOne_self (𝕜 := ℂ) diagPlusVec_norm

/-- `diagEffectFinTwo` is not a sharp projection effect. -/
theorem not_isProjectionEffect_diagEffectFinTwo :
    ¬ diagEffectFinTwo.IsProjectionEffect := by
  intro hproj
  have hidemp : (diagEffectFinTwo : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) *
      diagEffectFinTwo = diagEffectFinTwo := hproj.isIdempotentElem
  have h2 := DFunLike.congr_fun hidemp (EuclideanSpace.single 1 (1 : ℂ))
  rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, diagEffectFinTwo_apply_one,
    map_smul, diagEffectFinTwo_apply_one, smul_smul] at h2
  have hcoord := congrArg (fun v : EuclideanSpace ℂ (Fin 2) => v.ofLp 1) h2
  simp at hcoord

/-- Non-vacuity witness: on `EuclideanSpace ℂ (Fin 2)`, `diagEffectFinTwo` and
`offDiagProjEffectFinTwo` do not commute under `ludersProduct`. -/
theorem ludersProduct_finTwo_noncomm :
    ludersProduct diagEffectFinTwo offDiagProjEffectFinTwo ≠
      ludersProduct offDiagProjEffectFinTwo diagEffectFinTwo := by
  rw [ne_eq, ludersProduct_comm_iff, Commute, SemiconjBy]
  intro hcomm
  let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 (1 : ℂ)
  let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 (1 : ℂ)
  let u : EuclideanSpace ℂ (Fin 2) := ((1 / √2 : ℝ) : ℂ) • (e₀ + e₁)
  have hu0 : ⟪u, e₀⟫_ℂ = ((1 / √2 : ℝ) : ℂ) := by
    rw [inner_smul_left, inner_add_left, finTwoSingle_inner 0 0, finTwoSingle_inner 1 0]
    simp
  have hQ0 : (offDiagProjEffectFinTwo : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
      e₀ = ((1 / √2 : ℝ) : ℂ) • u := by
    change (InnerProductSpace.rankOne ℂ u u) e₀ = ((1 / √2 : ℝ) : ℂ) • u
    rw [InnerProductSpace.rankOne_apply, hu0]
  have hsqrt : ((1 / √2 : ℝ) : ℂ) * ((1 / √2 : ℝ) : ℂ) = 1 / 2 := by
    rw [← Complex.ofReal_mul, one_div_mul_one_div, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hAQ0 : (diagEffectFinTwo : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
      ((offDiagProjEffectFinTwo : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) e₀) =
      (1 / 2 : ℂ) • e₀ + (1 / 4 : ℂ) • e₁ := by
    rw [hQ0, smul_smul, hsqrt, smul_add, map_add, map_smul, map_smul,
      diagEffectFinTwo_apply_zero, diagEffectFinTwo_apply_one, smul_smul]
    dsimp only [e₀, e₁]
    norm_num
  have hQA0 : (offDiagProjEffectFinTwo : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
      ((diagEffectFinTwo : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) e₀) =
      (1 / 2 : ℂ) • e₀ + (1 / 2 : ℂ) • e₁ := by
    rw [diagEffectFinTwo_apply_zero, hQ0, smul_smul, hsqrt, smul_add]
  have hpt := DFunLike.congr_fun hcomm e₀
  rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, hAQ0, hQA0] at hpt
  have hcoord := congrArg (fun v : EuclideanSpace ℂ (Fin 2) => v.ofLp 1) hpt
  simp [e₀, e₁] at hcoord

end Witnesses

end

end Papers.arxiv_0812_0630
