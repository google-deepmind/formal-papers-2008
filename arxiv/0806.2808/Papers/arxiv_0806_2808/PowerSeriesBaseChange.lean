module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Tirdad Sharif, "A tight closure approach to a
result of G. Faltings", arXiv:0806.2808 (v1, 2008-06-17), https://arxiv.org/abs/0806.2808.
Original paper copyright (c) 2008 Tirdad Sharif, licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties
(see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.RingTheory.MvPowerSeries.Ideal
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.LocalRing.Length
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.MvPowerSeries.Inverse
public import Mathlib.RingTheory.MvPowerSeries.Trunc
public import Mathlib.RingTheory.TensorProduct.Quotient

import PaperLib.RingTheory.KrullDimension.DimensionDrop
import PaperLib.RingTheory.RegularLocalRing.PowerSeries
import Mathlib.Algebra.CharP.Algebra
import Mathlib.RingTheory.AdicCompletion.Topology
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.LocalRing.ResidueField.Fiber
import TauCeti.RingTheory.MvPowerSeries.Evaluation

/-!
# Residue-Field Base Change, Length Comparisons, and Power-Series Lifting

Commutative-algebra infrastructure for Tirdad Sharif, *A tight closure approach to a result of
G. Faltings* (`arXiv:0806.2808v1`):

1. **Base change `M ⊗[O] ResidueField O` and `ResidueField O ⊗[O] M`**: quotient-tensor
   identifications, preservation of `IsLocalRing`, `IsNoetherianRing`, and prime `CharP`,
   `IsLocalHom` on induced maps, multivariate power-series base change (`MvPowerSeries`), quotient
   base change, and residue-field bijectivity.
2. **Finite-free length comparison and base change**: `IsLocalRing.length_le_of_free`,
   `IsLocalRing.length_restrictScalars_eq`, `Algebra.TensorProduct.cancelBaseChangeLeft`,
   base-change transfer of `Module.Free`, `Module.Finite`, and `Nontrivial`, and power-series
   quotient specializations.
3. **Complete power-series lifting**: total-degree truncation remainder in `(X_i) ^ N`, uniqueness
   via Krull's intersection theorem, and `MvPowerSeries.exists_lift_algHom_of_isAdicComplete`.

## Main declarations

* `Algebra.TensorProduct.quotMaximalIdealMapEquivTensorResidueField`,
  `Algebra.TensorProduct.quotMaximalIdealMapEquivQuotTensorResidueField`,
  `Algebra.TensorProduct.quotientTensorResidueFieldEquivQuotQuot`,
  `Algebra.TensorProduct.quotientMapTensorResidueFieldEquiv`,
  `Algebra.TensorProduct.residueFieldTensorQuotientMapEquiv`,
  `Algebra.TensorProduct.cancelBaseChangeLeft`
* `IsLocalRing.instIsLocalRingTensorResidueField`,
  `IsLocalRing.instIsNoetherianRingTensorResidueField`,
  `IsLocalRing.instIsNoetherianRingResidueFieldTensor`,
  `IsLocalRing.charP_tensorResidueField_of_prime`,
  `IsLocalRing.charP_residueFieldTensor_of_prime`,
  `IsLocalRing.isLocalHom_tensorResidueField_map`,
  `IsLocalRing.isLocalHom_residueFieldTensor_lTensor`
* `MvPowerSeries.tensorResidueFieldAlgEquiv`, `MvPowerSeries.residueFieldTensorAlgEquiv`,
  `MvPowerSeries.mapTensorResidueField`, `MvPowerSeries.mapResidueFieldTensor`,
  `MvPowerSeries.quotientMapTensorResidueFieldEquiv`,
  `MvPowerSeries.quotientMapResidueFieldTensorEquiv`,
  `MvPowerSeries.quotient_tensorResidueField_free_finite_nontrivial`,
  `MvPowerSeries.quotient_residueFieldTensor_free_finite_nontrivial`,
  `MvPowerSeries.length_quotient_le_quotient_tensorResidueField`,
  `MvPowerSeries.length_quotient_le_quotient_residueFieldTensor`
* `IsLocalRing.ResidueField.map_bijective_of_surjective`,
  `IsLocalRing.ResidueField.map_C_bijective`,
  `IsLocalRing.ResidueField.map_algebraMap_bijective_of_surjective_mvPowerSeries`,
  `IsLocalRing.ResidueField.map_bijective_of_mvPowerSeries_algHom`,
  `IsLocalRing.ResidueField.map_bijective_mvPowerSeries_algHom`
* `IsLocalRing.length_le_of_free`, `IsLocalRing.length_restrictScalars_eq`,
  `IsLocalRing.length_compHom_eq`
* `MvPowerSeries.mem_pow_span_range_X_of_coeff_eq_zero`,
  `MvPowerSeries.sub_truncTotal_mem_pow_span_range_X`,
  `MvPowerSeries.isLocalHom_algHom_of_X_mem_maximalIdeal`,
  `MvPowerSeries.algHom_ext_of_X_mem_maximalIdeal`,
  `MvPowerSeries.exists_lift_algHom_of_isAdicComplete_of_finite`,
  `MvPowerSeries.exists_lift_algHom_of_isAdicComplete`,
  `MvPowerSeries.exists_lift_algHom_of_isAdicComplete_of_isLocalHom`

## Source correspondence

Supports Proposition 2.8, Lemma 2.10, and Corollary 2.11 of `main.tex`
(`arXiv:0806.2808v1`, Section 2). All declarations live under `namespace Papers.«arxiv-0806.2808»`.
-/

@[expose] public section

open scoped TensorProduct

namespace Papers.arxiv_0806_2808

/-! ### 1. Local homomorphisms, characteristics, and power-series residue fields -/

section LocalHelpers

/-- If `π : A →+* B` is surjective and `g.comp π` is a local ring homomorphism, then `g` is a
local ring homomorphism. -/
theorem RingHom.isLocalHom_of_comp_surjective {A B C : Type*} [Semiring A] [Semiring B]
    [Semiring C] {π : A →+* B} (hπ : Function.Surjective π) (g : B →+* C)
    (hg : IsLocalHom (g.comp π)) : IsLocalHom g := by
  refine ⟨fun b hb ↦ ?_⟩
  obtain ⟨a, rfl⟩ := hπ b
  have _ : IsLocalHom (g.comp π) := hg
  exact (IsUnit.of_map (g.comp π) a hb).map π

/-- Any surjective ring homomorphism between commutative local rings induces a bijection on residue
fields. -/
theorem IsLocalRing.ResidueField.map_bijective_of_surjective {A B : Type*} [CommRing A]
    [IsLocalRing A] [CommRing B] [IsLocalRing B] (f : A →+* B) (hf : Function.Surjective f) :
    have : IsLocalHom f := IsLocalHom.of_surjective f hf
    Function.Bijective (IsLocalRing.ResidueField.map f) := by
  have : IsLocalHom f := IsLocalHom.of_surjective f hf
  refine ⟨RingHom.injective _, fun y ↦ ?_⟩
  obtain ⟨b, rfl⟩ := IsLocalRing.residue_surjective y
  obtain ⟨a, rfl⟩ := hf b
  exact ⟨IsLocalRing.residue A a, IsLocalRing.ResidueField.map_residue f a⟩

/-- Over a commutative semiring of characteristic `p`, `MvPowerSeries σ R` also has characteristic
`p`. -/
scoped instance MvPowerSeries.instCharP {σ R : Type*} [CommSemiring R] (p : ℕ) [CharP R p] :
    CharP (MvPowerSeries σ R) p :=
  charP_of_injective_ringHom (MvPowerSeries.C_injective (σ := σ) (R := R)) p

/-- The constant-series inclusion `MvPowerSeries.C : R →+* MvPowerSeries σ R` is a local ring
homomorphism. -/
scoped instance MvPowerSeries.isLocalHom_C {σ R : Type*} [CommRing R] :
    IsLocalHom (MvPowerSeries.C (σ := σ) (R := R)) :=
  ⟨fun r hr ↦ by rwa [MvPowerSeries.isUnit_iff_constantCoeff, MvPowerSeries.constantCoeff_C] at hr⟩

open scoped Papers.arxiv_0806_2808.MvPowerSeries

/-- Over any commutative local ring `R`, the constant-series inclusion
`MvPowerSeries.C : R →+* MvPowerSeries σ R` induces a bijection on residue fields. -/
theorem IsLocalRing.ResidueField.map_C_bijective (R σ : Type*) [CommRing R] [IsLocalRing R] :
    Function.Bijective (IsLocalRing.ResidueField.map (MvPowerSeries.C (σ := σ) (R := R))) := by
  refine ⟨RingHom.injective _, fun y ↦ ?_⟩
  obtain ⟨f, rfl⟩ := IsLocalRing.residue_surjective y
  refine ⟨IsLocalRing.residue R (MvPowerSeries.constantCoeff f), ?_⟩
  rw [IsLocalRing.ResidueField.map_residue, ← sub_eq_zero, ← map_sub,
    IsLocalRing.residue_eq_zero_iff, MvPowerSeries.mem_maximalIdeal_iff_constantCoeff, map_sub,
    MvPowerSeries.constantCoeff_C, sub_self]
  exact zero_mem _

/-- If a local ring `R` has prime characteristic `p`, then `ResidueField R` has characteristic `p`.
-/
theorem IsLocalRing.charP_residueField_of_prime (R : Type*) [CommRing R] [IsLocalRing R] (p : ℕ)
    (hp : p.Prime) [CharP R p] : CharP (IsLocalRing.ResidueField R) p := by
  refine (CharP.charP_iff_prime_eq_zero hp).mpr ?_
  rw [← map_natCast (IsLocalRing.residue R), CharP.cast_eq_zero, map_zero]

end LocalHelpers

/-! ### 2. Base change `M ⊗[O] ResidueField O` and `ResidueField O ⊗[O] M` -/

namespace Algebra.TensorProduct

open _root_.Algebra.TensorProduct _root_.IsLocalRing

section ResidueQuotEquiv

variable {O : Type*} (M : Type*) [CommRing O] [IsLocalRing O] [CommRing M] [Algebra O M]

/-- The quotient of an `O`-algebra `M` by `(maximalIdeal O).map (algebraMap O M)` is canonically
isomorphic as an `M`-algebra to `M ⊗[O] ResidueField O`. -/
noncomputable def quotMaximalIdealMapEquivTensorResidueField :
    (M ⧸ (maximalIdeal O).map (algebraMap O M)) ≃ₐ[M] M ⊗[O] ResidueField O :=
  quotIdealMapEquivTensorQuot M (maximalIdeal O)

theorem quotMaximalIdealMapEquivTensorResidueField_def :
    quotMaximalIdealMapEquivTensorResidueField (O := O) M =
      quotIdealMapEquivTensorQuot M (maximalIdeal O) := rfl

@[simp, grind =] theorem quotMaximalIdealMapEquivTensorResidueField_mk (m : M) :
    quotMaximalIdealMapEquivTensorResidueField (O := O) M
      (Ideal.Quotient.mk ((maximalIdeal O).map (algebraMap O M)) m) = m ⊗ₜ[O] 1 := rfl

@[simp, grind =] theorem quotMaximalIdealMapEquivTensorResidueField_symm_tmul (m : M) (o : O) :
    (quotMaximalIdealMapEquivTensorResidueField (O := O) M).symm (m ⊗ₜ[O] residue O o) =
      Ideal.Quotient.mk ((maximalIdeal O).map (algebraMap O M)) (o • m) := rfl

/-- The quotient of an `O`-algebra `M` by `(maximalIdeal O).map (algebraMap O M)` is canonically
isomorphic as an `O`-algebra to `ResidueField O ⊗[O] M`. -/
noncomputable def quotMaximalIdealMapEquivQuotTensorResidueField :
    (M ⧸ (maximalIdeal O).map (algebraMap O M)) ≃ₐ[O] ResidueField O ⊗[O] M :=
  (quotIdealMapEquivQuotTensor M (maximalIdeal O)).restrictScalars O

/-- Definitional formula for
`Algebra.TensorProduct.quotMaximalIdealMapEquivQuotTensorResidueField`. -/
theorem quotMaximalIdealMapEquivQuotTensorResidueField_def :
    quotMaximalIdealMapEquivQuotTensorResidueField (O := O) M =
      (quotIdealMapEquivQuotTensor M (maximalIdeal O)).restrictScalars O := rfl

@[simp, grind =] theorem quotMaximalIdealMapEquivQuotTensorResidueField_mk (m : M) :
    quotMaximalIdealMapEquivQuotTensorResidueField (O := O) M
      (Ideal.Quotient.mk ((maximalIdeal O).map (algebraMap O M)) m) = 1 ⊗ₜ[O] m := rfl

@[simp, grind =] theorem quotMaximalIdealMapEquivQuotTensorResidueField_symm_tmul (o : O) (m : M) :
    (quotMaximalIdealMapEquivQuotTensorResidueField (O := O) M).symm (residue O o ⊗ₜ[O] m) =
      Ideal.Quotient.mk ((maximalIdeal O).map (algebraMap O M)) (o • m) := rfl

end ResidueQuotEquiv

end Algebra.TensorProduct

namespace IsLocalRing

open _root_.IsLocalRing

section TensorResidueFieldProps

variable {O M : Type*} [CommRing O] [IsLocalRing O] [CommRing M] [Algebra O M]

/-- Base change of a Noetherian `O`-algebra `M` to `M ⊗[O] ResidueField O` is Noetherian. -/
scoped instance instIsNoetherianRingTensorResidueField [IsNoetherianRing M] :
    IsNoetherianRing (M ⊗[O] ResidueField O) :=
  isNoetherianRing_of_surjective M _ Algebra.TensorProduct.includeLeftRingHom
    (Algebra.TensorProduct.includeLeft_surjective O M residue_surjective)

/-- Base change of a Noetherian `O`-algebra `M` to `ResidueField O ⊗[O] M` is Noetherian. -/
scoped instance instIsNoetherianRingResidueFieldTensor [IsNoetherianRing M] :
    IsNoetherianRing (ResidueField O ⊗[O] M) :=
  isNoetherianRing_of_surjective M _ Algebra.TensorProduct.includeRight.toRingHom
    (Algebra.TensorProduct.includeRight_surjective M residue_surjective)

variable [IsLocalRing M] [IsLocalHom (algebraMap O M)]

/-- For a local `O`-algebra `M` with `[IsLocalHom (algebraMap O M)]`, the base change
`M ⊗[O] ResidueField O` is a local ring. -/
scoped instance instIsLocalRingTensorResidueField : IsLocalRing (M ⊗[O] ResidueField O) :=
  (Algebra.TensorProduct.comm O M (ResidueField O)).symm.toRingEquiv.isLocalRing

/-- The canonical inclusion `M →+* M ⊗[O] ResidueField O` is a surjective local homomorphism. -/
scoped instance isLocalHom_includeLeftRingHom_tensorResidueField :
    IsLocalHom (Algebra.TensorProduct.includeLeftRingHom : M →+* M ⊗[O] ResidueField O) :=
  IsLocalHom.of_surjective _ (Algebra.TensorProduct.includeLeft_surjective O M residue_surjective)

/-- The canonical inclusion `M →ₐ[O] ResidueField O ⊗[O] M` is a surjective local homomorphism. -/
scoped instance isLocalHom_includeRight_residueFieldTensor :
    IsLocalHom (Algebra.TensorProduct.includeRight : M →ₐ[O] ResidueField O ⊗[O] M) :=
  ⟨(IsLocalHom.of_surjective
    (Algebra.TensorProduct.includeRight : M →ₐ[O] ResidueField O ⊗[O] M).toRingHom
    (Algebra.TensorProduct.includeRight_surjective M residue_surjective)).map_nonunit⟩

/-- The structure homomorphism `O →+* M ⊗[O] ResidueField O` is a local homomorphism. -/
scoped instance isLocalHom_algebraMap_tensorResidueField :
    IsLocalHom (algebraMap O (M ⊗[O] ResidueField O)) :=
  RingHom.isLocalHom_comp Algebra.TensorProduct.includeLeftRingHom (algebraMap O M)

/-- The structure homomorphism `O →+* ResidueField O ⊗[O] M` is a local homomorphism. -/
scoped instance isLocalHom_algebraMap_residueFieldTensor :
    IsLocalHom (algebraMap O (ResidueField O ⊗[O] M)) :=
  ⟨fun o ho ↦ by
    have ho' : IsUnit ((Algebra.TensorProduct.includeRight : M →ₐ[O] ResidueField O ⊗[O] M)
        (algebraMap O M o)) := by simpa [Algebra.TensorProduct.algebraMap_apply'] using ho
    exact IsUnit.of_map (algebraMap O M) o (IsUnit.of_map
      (Algebra.TensorProduct.includeRight : M →ₐ[O] ResidueField O ⊗[O] M) _ ho')⟩

/-- If `M` has prime characteristic `p`, then `M ⊗[O] ResidueField O` also has characteristic
`p`. -/
theorem charP_tensorResidueField_of_prime (p : ℕ) (hp : p.Prime) [CharP M p] :
    CharP (M ⊗[O] ResidueField O) p := by
  refine (CharP.charP_iff_prime_eq_zero hp).mpr ?_
  rw [← map_natCast (Algebra.TensorProduct.includeLeftRingHom : M →+* M ⊗[O] ResidueField O),
    CharP.cast_eq_zero, map_zero]

/-- If `M` has prime characteristic `p`, then `M ⊗[O] ResidueField O` has characteristic `p`. -/
scoped instance instCharPTensorResidueField (p : ℕ) [hp : Fact p.Prime] [CharP M p] :
    CharP (M ⊗[O] ResidueField O) p :=
  charP_tensorResidueField_of_prime p hp.out

/-- If `M` has prime characteristic `p`, then `ResidueField O ⊗[O] M` also has characteristic
`p`. -/
theorem charP_residueFieldTensor_of_prime (p : ℕ) (hp : p.Prime) [CharP M p] :
    CharP (ResidueField O ⊗[O] M) p := by
  refine (CharP.charP_iff_prime_eq_zero hp).mpr ?_
  rw [← map_natCast (Algebra.TensorProduct.includeRight : M →ₐ[O] ResidueField O ⊗[O] M),
    CharP.cast_eq_zero, map_zero]

/-- If `M` has prime characteristic `p`, then `ResidueField O ⊗[O] M` has characteristic `p`. -/
scoped instance instCharPResidueFieldTensor (p : ℕ) [hp : Fact p.Prime] [CharP M p] :
    CharP (ResidueField O ⊗[O] M) p :=
  charP_residueFieldTensor_of_prime p hp.out

/-- If `ResidueField O` has characteristic `p`, then `ResidueField O ⊗[O] M` has characteristic `p`
(for arbitrary `p`, including `p = 0`). -/
theorem charP_residueFieldTensor_of_residueField (p : ℕ) [CharP (ResidueField O) p] :
    CharP (ResidueField O ⊗[O] M) p :=
  (Algebra.charP_iff (ResidueField O) (ResidueField O ⊗[O] M) p).mp ‹_›

/-- If `ResidueField O` has characteristic `p`, then `M ⊗[O] ResidueField O` has characteristic `p`
(for arbitrary `p`, including `p = 0`). -/
theorem charP_tensorResidueField_of_residueField (p : ℕ) [CharP (ResidueField O) p] :
    CharP (M ⊗[O] ResidueField O) p := by
  have : CharP (ResidueField O ⊗[O] M) p := charP_residueFieldTensor_of_residueField p
  exact (Algebra.TensorProduct.comm O M (ResidueField O)).toRingEquiv.toRingHom.charP
    (Algebra.TensorProduct.comm O M (ResidueField O)).injective p

end TensorResidueFieldProps

section InducedLocalHoms

variable {O M N : Type*} [CommRing O] [IsLocalRing O] [CommRing M] [CommRing N] [IsLocalRing N]
  [Algebra O M] [Algebra O N] [IsLocalHom (algebraMap O N)]

/-- A local `O`-algebra homomorphism `f : M →ₐ[O] N` induces a local `O`-algebra homomorphism
`M ⊗[O] ResidueField O →ₐ[O] N ⊗[O] ResidueField O`. -/
theorem isLocalHom_tensorResidueField_map (f : M →ₐ[O] N) [IsLocalHom (f : M →+* N)] :
    IsLocalHom (Algebra.TensorProduct.map f (AlgHom.id O (ResidueField O))) := by
  refine ⟨fun x hx ↦ ?_⟩
  obtain ⟨m, rfl⟩ := Algebra.TensorProduct.includeLeft_surjective O M residue_surjective x
  have hx' : IsUnit (Algebra.TensorProduct.includeLeftRingHom (R := O) (B := ResidueField O)
      (f m)) := by simpa [Algebra.TensorProduct.includeLeftRingHom_apply] using hx
  have hm : IsUnit (f m) := IsUnit.of_map
    (Algebra.TensorProduct.includeLeftRingHom (R := O) (A := N) (B := ResidueField O)) (f m) hx'
  exact (IsUnit.of_map (f : M →+* N) m hm).map _

/-- A local `O`-algebra homomorphism `f : M →ₐ[O] N` induces a local `ResidueField O`-algebra
homomorphism `ResidueField O ⊗[O] M →ₐ[ResidueField O] ResidueField O ⊗[O] N`. -/
theorem isLocalHom_residueFieldTensor_lTensor (f : M →ₐ[O] N) [IsLocalHom (f : M →+* N)] :
    IsLocalHom (Algebra.TensorProduct.map (AlgHom.id (ResidueField O) (ResidueField O)) f) := by
  refine ⟨fun x hx ↦ ?_⟩
  obtain ⟨m, rfl⟩ := Algebra.TensorProduct.includeRight_surjective M residue_surjective x
  have hx' : IsUnit ((Algebra.TensorProduct.includeRight : N →ₐ[O] ResidueField O ⊗[O] N)
      (f m)) := by simpa using hx
  have hm : IsUnit (f m) :=
    IsUnit.of_map (Algebra.TensorProduct.includeRight : N →ₐ[O] ResidueField O ⊗[O] N) (f m) hx'
  exact (IsUnit.of_map (f : M →+* N) m hm).map _

/-- Under `Algebra.TensorProduct.rightAlgebra`, a local `O`-algebra homomorphism `f : M →ₐ[O] N`
induces a local `ResidueField O`-algebra homomorphism
`M ⊗[O] ResidueField O →ₐ[ResidueField O] N ⊗[O] ResidueField O`. -/
theorem isLocalHom_tensorResidueField_mapRight (f : M →ₐ[O] N) [IsLocalHom (f : M →+* N)] :
    let _ := Algebra.TensorProduct.rightAlgebra (R := O) (A := M) (B := ResidueField O)
    let _ := Algebra.TensorProduct.rightAlgebra (R := O) (A := N) (B := ResidueField O)
    IsLocalHom ({ Algebra.TensorProduct.map f (AlgHom.id O (ResidueField O)) with
      commutes' := fun r ↦ by
        change Algebra.TensorProduct.map f (AlgHom.id O (ResidueField O)) (1 ⊗ₜ[O] r) = 1 ⊗ₜ[O] r
        simp } : M ⊗[O] ResidueField O →ₐ[ResidueField O] N ⊗[O] ResidueField O) := by
  let _ := Algebra.TensorProduct.rightAlgebra (R := O) (A := M) (B := ResidueField O)
  let _ := Algebra.TensorProduct.rightAlgebra (R := O) (A := N) (B := ResidueField O)
  have _ := isLocalHom_tensorResidueField_map (O := O) f
  exact ⟨fun x hx ↦ IsUnit.of_map
    (Algebra.TensorProduct.map f (AlgHom.id O (ResidueField O))) x hx⟩

/-- A local `O`-algebra homomorphism `f : M →ₐ[O] N` induces a local homomorphism on quotients
`M ⧸ (maximalIdeal O).map (algebraMap O M) →+* N ⧸ (maximalIdeal O).map (algebraMap O N)`. -/
theorem isLocalHom_quotientMap_maximalIdeal (f : M →ₐ[O] N) [IsLocalHom (f : M →+* N)] :
    IsLocalHom (Ideal.quotientMap (I := (maximalIdeal O).map (algebraMap O M))
      ((maximalIdeal O).map (algebraMap O N)) f.toRingHom
      (Ideal.map_le_iff_le_comap.mp (by
        have h : f.toRingHom.comp (algebraMap O M) = algebraMap O N := RingHom.ext f.commutes
        rw [Ideal.map_map, h]))) := by
  refine RingHom.isLocalHom_of_comp_surjective Ideal.Quotient.mk_surjective _ ?_
  change IsLocalHom ((Ideal.Quotient.mk ((maximalIdeal O).map (algebraMap O N))).comp f.toRingHom)
  have : Nontrivial (N ⧸ (maximalIdeal O).map (algebraMap O N)) :=
    Ideal.Quotient.nontrivial_iff.mpr (ne_top_of_le_ne_top (maximalIdeal.isMaximal N).ne_top
      (map_maximalIdeal_le (algebraMap O N)))
  have : IsLocalHom (Ideal.Quotient.mk ((maximalIdeal O).map (algebraMap O N))) :=
    IsLocalHom.of_surjective _ Ideal.Quotient.mk_surjective
  have _ : IsLocalHom f.toRingHom := ⟨fun m hm ↦ IsUnit.of_map (f : M →+* N) m hm⟩
  exact RingHom.isLocalHom_comp _ f.toRingHom

end InducedLocalHoms

end IsLocalRing

open scoped Papers.arxiv_0806_2808.IsLocalRing

/-! ### 3. Base change of multivariate power series and quotients -/

namespace MvPowerSeries

open _root_.MvPowerSeries _root_.IsLocalRing

section IdealMap

variable {σ R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)

/-- Extending the coordinate-variable ideal `(X_i)` along `MvPowerSeries.map f` yields the
coordinate-variable ideal over `S`. -/
@[simp]
theorem map_span_range_X :
    (Ideal.span (Set.range (X : σ → MvPowerSeries σ R))).map (MvPowerSeries.map f) =
      Ideal.span (Set.range (X : σ → MvPowerSeries σ S)) := by
  rw [Ideal.map_span, ← Set.range_comp]; congr 1; ext1; simp [Function.comp_def]

/-- Extending the `n`-th power coordinate ideal `(X_i ^ n)` along `MvPowerSeries.map f` yields
`(X_i ^ n)` over `S`. -/
@[simp]
theorem map_span_range_X_pow (n : ℕ) :
    (Ideal.span (Set.range (fun i : σ ↦ (X i : MvPowerSeries σ R) ^ n))).map
        (MvPowerSeries.map f) =
      Ideal.span (Set.range (fun i : σ ↦ (X i : MvPowerSeries σ S) ^ n)) := by
  rw [Ideal.map_span, ← Set.range_comp]; congr 1; ext1; simp [Function.comp_def]

end IdealMap

section BaseChangeResidueField

variable (σ O : Type*) [CommRing O] [IsLocalRing O] [IsNoetherianRing O]

/-- Base change of `MvPowerSeries σ O` to `ResidueField O` on the right:
`MvPowerSeries σ O ⊗[O] ResidueField O ≃ₐ[O] MvPowerSeries σ (ResidueField O)`. -/
noncomputable def tensorResidueFieldAlgEquiv :
    (MvPowerSeries σ O ⊗[O] ResidueField O) ≃ₐ[O] MvPowerSeries σ (ResidueField O) :=
  ((Algebra.TensorProduct.quotIdealMapEquivTensorQuot
      (MvPowerSeries σ O) (maximalIdeal O)).symm.restrictScalars O).trans <|
    (Ideal.quotientEquivAlgOfEq O (by rw [← c_eq_algebraMap])).trans
      (quotientMapCAlgEquiv σ (IsNoetherian.noetherian (maximalIdeal O)))

/-- Definitional formula for `MvPowerSeries.tensorResidueFieldAlgEquiv`. -/
theorem tensorResidueFieldAlgEquiv_def :
    tensorResidueFieldAlgEquiv σ O =
      ((Algebra.TensorProduct.quotIdealMapEquivTensorQuot
          (MvPowerSeries σ O) (maximalIdeal O)).symm.restrictScalars O).trans
        ((Ideal.quotientEquivAlgOfEq O (by rw [← c_eq_algebraMap])).trans
          (quotientMapCAlgEquiv σ (IsNoetherian.noetherian (maximalIdeal O)))) := rfl

variable {σ O}

@[simp, grind =]
theorem tensorResidueFieldAlgEquiv_tmul (f : MvPowerSeries σ O) (r : ResidueField O) :
    tensorResidueFieldAlgEquiv σ O (f ⊗ₜ[O] r) = C r * map (residue O) f := by
  obtain ⟨o, rfl⟩ := residue_surjective r
  have hfg : (maximalIdeal O).FG := IsNoetherian.noetherian (maximalIdeal O)
  change quotientMapCAlgEquiv σ hfg (Ideal.Quotient.mk ((maximalIdeal O).map C) (o • f)) =
    C (residue O o) * map (residue O) f
  rw [quotientMapCAlgEquiv_mk, Algebra.smul_def, ← c_eq_algebraMap, map_mul, map_C]
  rfl

@[grind =] theorem tensorResidueFieldAlgEquiv_tmul_one (f : MvPowerSeries σ O) :
    tensorResidueFieldAlgEquiv σ O (f ⊗ₜ[O] (1 : ResidueField O)) = map (residue O) f := by
  rw [tensorResidueFieldAlgEquiv_tmul, map_one, one_mul]

@[grind =] theorem tensorResidueFieldAlgEquiv_X_tmul_one (i : σ) :
    tensorResidueFieldAlgEquiv σ O ((X i : MvPowerSeries σ O) ⊗ₜ[O] (1 : ResidueField O)) =
      X i := by
  rw [tensorResidueFieldAlgEquiv_tmul_one, map_X]

@[simp, grind =] theorem tensorResidueFieldAlgEquiv_symm_map (f : MvPowerSeries σ O) :
    (tensorResidueFieldAlgEquiv σ O).symm (map (residue O) f) = f ⊗ₜ[O] 1 :=
  (tensorResidueFieldAlgEquiv σ O).symm_apply_eq.mpr
    (tensorResidueFieldAlgEquiv_tmul_one f).symm

@[simp, grind =] theorem tensorResidueFieldAlgEquiv_symm_X (i : σ) :
    (tensorResidueFieldAlgEquiv σ O).symm (X i : MvPowerSeries σ (ResidueField O)) =
      X i ⊗ₜ[O] 1 :=
  (tensorResidueFieldAlgEquiv σ O).symm_apply_eq.mpr
    (tensorResidueFieldAlgEquiv_X_tmul_one i).symm

@[simp, grind =] theorem tensorResidueFieldAlgEquiv_symm_C (r : ResidueField O) :
    (tensorResidueFieldAlgEquiv σ O).symm (C r) = (1 : MvPowerSeries σ O) ⊗ₜ[O] r :=
  (tensorResidueFieldAlgEquiv σ O).symm_apply_eq.mpr (by simp)

variable (σ O)

/-- Base change of `MvPowerSeries σ O` to `ResidueField O` on the left, as a
`ResidueField O`-algebra isomorphism:
`ResidueField O ⊗[O] MvPowerSeries σ O ≃ₐ[ResidueField O] MvPowerSeries σ (ResidueField O)`. -/
noncomputable def residueFieldTensorAlgEquiv :
    (ResidueField O ⊗[O] MvPowerSeries σ O) ≃ₐ[ResidueField O] MvPowerSeries σ (ResidueField O) :=
  AlgEquiv.ofRingEquiv
    (f := ((Algebra.TensorProduct.comm O (ResidueField O) (MvPowerSeries σ O)).trans
      (tensorResidueFieldAlgEquiv σ O)).toRingEquiv)
    fun r ↦ by
      change tensorResidueFieldAlgEquiv σ O ((1 : MvPowerSeries σ O) ⊗ₜ[O] r) =
        algebraMap (ResidueField O) (MvPowerSeries σ (ResidueField O)) r
      rw [tensorResidueFieldAlgEquiv_tmul, map_one, mul_one, c_eq_algebraMap]

/-- Definitional formula for `MvPowerSeries.residueFieldTensorAlgEquiv`. -/
theorem residueFieldTensorAlgEquiv_def :
    residueFieldTensorAlgEquiv σ O =
      AlgEquiv.ofRingEquiv
        (f := ((Algebra.TensorProduct.comm O (ResidueField O) (MvPowerSeries σ O)).trans
          (tensorResidueFieldAlgEquiv σ O)).toRingEquiv)
        fun r ↦ by
          change tensorResidueFieldAlgEquiv σ O ((1 : MvPowerSeries σ O) ⊗ₜ[O] r) =
            algebraMap (ResidueField O) (MvPowerSeries σ (ResidueField O)) r
          rw [tensorResidueFieldAlgEquiv_tmul, map_one, mul_one, c_eq_algebraMap] := rfl

variable {σ O}

@[simp, grind =] theorem residueFieldTensorAlgEquiv_tmul (r : ResidueField O)
    (f : MvPowerSeries σ O) :
    residueFieldTensorAlgEquiv σ O (r ⊗ₜ[O] f) = C r * map (residue O) f :=
  tensorResidueFieldAlgEquiv_tmul f r

@[grind =] theorem residueFieldTensorAlgEquiv_one_tmul (f : MvPowerSeries σ O) :
    residueFieldTensorAlgEquiv σ O ((1 : ResidueField O) ⊗ₜ[O] f) = map (residue O) f :=
  tensorResidueFieldAlgEquiv_tmul_one f

@[grind =] theorem residueFieldTensorAlgEquiv_one_tmul_X (i : σ) :
    residueFieldTensorAlgEquiv σ O ((1 : ResidueField O) ⊗ₜ[O] (X i : MvPowerSeries σ O)) =
      X i :=
  tensorResidueFieldAlgEquiv_X_tmul_one i

@[simp, grind =] theorem residueFieldTensorAlgEquiv_symm_map (f : MvPowerSeries σ O) :
    (residueFieldTensorAlgEquiv σ O).symm (map (residue O) f) = 1 ⊗ₜ[O] f :=
  (residueFieldTensorAlgEquiv σ O).symm_apply_eq.mpr
    (residueFieldTensorAlgEquiv_one_tmul f).symm

@[simp, grind =] theorem residueFieldTensorAlgEquiv_symm_X (i : σ) :
    (residueFieldTensorAlgEquiv σ O).symm (X i : MvPowerSeries σ (ResidueField O)) =
      1 ⊗ₜ[O] X i :=
  (residueFieldTensorAlgEquiv σ O).symm_apply_eq.mpr
    (residueFieldTensorAlgEquiv_one_tmul_X i).symm

@[simp, grind =] theorem residueFieldTensorAlgEquiv_symm_C (r : ResidueField O) :
    (residueFieldTensorAlgEquiv σ O).symm (C r) = r ⊗ₜ[O] (1 : MvPowerSeries σ O) :=
  (residueFieldTensorAlgEquiv σ O).symm_apply_eq.mpr (by simp)

section MapResidue

variable {M : Type*} [CommRing M] [Algebra O M]

/-- The `O`-algebra homomorphism `MvPowerSeries σ (ResidueField O) →ₐ[O] M ⊗[O] ResidueField O`
induced by `ψ : MvPowerSeries σ O →ₐ[O] M`. -/
noncomputable def mapTensorResidueField (ψ : MvPowerSeries σ O →ₐ[O] M) :
    MvPowerSeries σ (ResidueField O) →ₐ[O] M ⊗[O] ResidueField O :=
  (Algebra.TensorProduct.map ψ (AlgHom.id O (ResidueField O))).comp
    (tensorResidueFieldAlgEquiv σ O).symm.toAlgHom

/-- Definitional formula for `MvPowerSeries.mapTensorResidueField`. -/
theorem mapTensorResidueField_def (ψ : MvPowerSeries σ O →ₐ[O] M) :
    mapTensorResidueField ψ =
      (Algebra.TensorProduct.map ψ (AlgHom.id O (ResidueField O))).comp
        (tensorResidueFieldAlgEquiv σ O).symm.toAlgHom := rfl

@[simp, grind =]
theorem mapTensorResidueField_map (ψ : MvPowerSeries σ O →ₐ[O] M) (f : MvPowerSeries σ O) :
    mapTensorResidueField ψ (map (residue O) f) = ψ f ⊗ₜ[O] 1 := by
  rw [mapTensorResidueField_def, AlgHom.comp_apply]; simp

@[simp, grind =]
theorem mapTensorResidueField_X (ψ : MvPowerSeries σ O →ₐ[O] M) (i : σ) :
    mapTensorResidueField ψ (X i) = ψ (X i) ⊗ₜ[O] 1 := by
  rw [← map_X (residue O) i, mapTensorResidueField_map]

@[simp, grind =]
theorem mapTensorResidueField_C (ψ : MvPowerSeries σ O →ₐ[O] M) (r : ResidueField O) :
    mapTensorResidueField ψ (C r) = (1 : M) ⊗ₜ[O] r := by
  rw [mapTensorResidueField_def, AlgHom.comp_apply]; simp

/-- If `ψ : MvPowerSeries σ O →ₐ[O] M` is surjective, then `mapTensorResidueField ψ` is
surjective. -/
theorem mapTensorResidueField_surjective {ψ : MvPowerSeries σ O →ₐ[O] M}
    (hψ : Function.Surjective ψ) : Function.Surjective (mapTensorResidueField ψ) := fun y ↦ by
  obtain ⟨m, rfl⟩ := Algebra.TensorProduct.includeLeft_surjective O M residue_surjective y
  obtain ⟨f, rfl⟩ := hψ m
  exact ⟨map (residue O) f, mapTensorResidueField_map ψ f⟩

/-- If `ψ : MvPowerSeries σ O →ₐ[O] M` is a local homomorphism into a local `O`-algebra
`(M, 𝔪_M)` with `[IsLocalHom (algebraMap O M)]`, then `mapTensorResidueField ψ` is a local
homomorphism. -/
scoped instance isLocalHom_mapTensorResidueField [IsLocalRing M] [IsLocalHom (algebraMap O M)]
    (ψ : MvPowerSeries σ O →ₐ[O] M) [IsLocalHom (ψ : MvPowerSeries σ O →+* M)] :
    IsLocalHom (mapTensorResidueField ψ) := by
  rw [mapTensorResidueField_def]
  have _ := IsLocalRing.isLocalHom_tensorResidueField_map ψ
  exact ⟨fun x hx ↦ by
    have h1 := IsUnit.of_map (Algebra.TensorProduct.map ψ (AlgHom.id O (ResidueField O)))
      ((tensorResidueFieldAlgEquiv σ O).symm x) hx
    simpa using h1.map (tensorResidueFieldAlgEquiv σ O).toRingHom⟩

/-- The `ResidueField O`-algebra homomorphism
`MvPowerSeries σ (ResidueField O) →ₐ[ResidueField O] ResidueField O ⊗[O] M`
induced by `ψ : MvPowerSeries σ O →ₐ[O] M`. -/
noncomputable def mapResidueFieldTensor (ψ : MvPowerSeries σ O →ₐ[O] M) :
    MvPowerSeries σ (ResidueField O) →ₐ[ResidueField O] ResidueField O ⊗[O] M :=
  (Algebra.TensorProduct.map (AlgHom.id (ResidueField O) (ResidueField O)) ψ).comp
    (residueFieldTensorAlgEquiv σ O).symm.toAlgHom

/-- Definitional formula for `MvPowerSeries.mapResidueFieldTensor`. -/
theorem mapResidueFieldTensor_def (ψ : MvPowerSeries σ O →ₐ[O] M) :
    mapResidueFieldTensor ψ =
      (Algebra.TensorProduct.map (AlgHom.id (ResidueField O) (ResidueField O)) ψ).comp
        (residueFieldTensorAlgEquiv σ O).symm.toAlgHom := rfl

@[simp, grind =]
theorem mapResidueFieldTensor_map (ψ : MvPowerSeries σ O →ₐ[O] M) (f : MvPowerSeries σ O) :
    mapResidueFieldTensor ψ (map (residue O) f) = 1 ⊗ₜ[O] ψ f := by
  rw [mapResidueFieldTensor_def, AlgHom.comp_apply]; simp

@[simp, grind =]
theorem mapResidueFieldTensor_X (ψ : MvPowerSeries σ O →ₐ[O] M) (i : σ) :
    mapResidueFieldTensor ψ (X i) = 1 ⊗ₜ[O] ψ (X i) := by
  rw [← map_X (residue O) i, mapResidueFieldTensor_map]

@[simp, grind =]
theorem mapResidueFieldTensor_C (ψ : MvPowerSeries σ O →ₐ[O] M) (r : ResidueField O) :
    mapResidueFieldTensor ψ (C r) = r ⊗ₜ[O] (1 : M) := by
  rw [mapResidueFieldTensor_def, AlgHom.comp_apply]; simp

/-- If `ψ : MvPowerSeries σ O →ₐ[O] M` is surjective, then `mapResidueFieldTensor ψ` is
surjective. -/
theorem mapResidueFieldTensor_surjective {ψ : MvPowerSeries σ O →ₐ[O] M}
    (hψ : Function.Surjective ψ) : Function.Surjective (mapResidueFieldTensor ψ) := fun y ↦ by
  obtain ⟨m, rfl⟩ := Algebra.TensorProduct.includeRight_surjective M residue_surjective y
  obtain ⟨f, rfl⟩ := hψ m
  exact ⟨map (residue O) f, mapResidueFieldTensor_map ψ f⟩

/-- If `ψ : MvPowerSeries σ O →ₐ[O] M` is a local homomorphism into a local `O`-algebra
`(M, 𝔪_M)` with `[IsLocalHom (algebraMap O M)]`, then `mapResidueFieldTensor ψ` is a local
homomorphism. -/
scoped instance isLocalHom_mapResidueFieldTensor [IsLocalRing M] [IsLocalHom (algebraMap O M)]
    (ψ : MvPowerSeries σ O →ₐ[O] M) [IsLocalHom (ψ : MvPowerSeries σ O →+* M)] :
    IsLocalHom (mapResidueFieldTensor ψ) := by
  rw [mapResidueFieldTensor_def]
  have _ := IsLocalRing.isLocalHom_residueFieldTensor_lTensor ψ
  exact ⟨fun x hx ↦ by
    have h1 := IsUnit.of_map
      (Algebra.TensorProduct.map (AlgHom.id (ResidueField O) (ResidueField O)) ψ)
      ((residueFieldTensorAlgEquiv σ O).symm x) hx
    simpa using h1.map (residueFieldTensorAlgEquiv σ O).toRingHom⟩

end MapResidue

end BaseChangeResidueField

end MvPowerSeries

open scoped Papers.arxiv_0806_2808.MvPowerSeries

namespace Algebra.TensorProduct

open _root_.Algebra.TensorProduct _root_.IsLocalRing

section QuotientBaseChange

variable {O A M : Type*} [CommRing O] [IsLocalRing O] [CommRing A] [CommRing M]
  [Algebra O A] [Algebra O M]

/-- Base change of a quotient `M ⧸ I.map ψ` along `O → ResidueField O` identifies
`(M ⧸ I.map ψ) ⊗[O] ResidueField O` as an `O`-algebra with
`(M ⊗[O] ResidueField O) ⧸ I.map (includeLeft.comp ψ)`. -/
noncomputable def quotientMapTensorResidueFieldEquiv (ψ : A →ₐ[O] M) (I : Ideal A) :
    ((M ⧸ I.map (ψ : A →+* M)) ⊗[O] ResidueField O) ≃ₐ[O]
      (M ⊗[O] ResidueField O) ⧸
        I.map ((includeLeft : M →ₐ[O] M ⊗[O] ResidueField O).comp ψ :
          A →+* M ⊗[O] ResidueField O) :=
  (quotientTensorEquiv (R := O) O (ResidueField O) M (I.map (ψ : A →+* M))).trans
    (Ideal.quotientEquivAlgOfEq O (Ideal.map_map (ψ : A →+* M) includeLeftRingHom))

/-- Definitional formula for `Algebra.TensorProduct.quotientMapTensorResidueFieldEquiv`. -/
theorem quotientMapTensorResidueFieldEquiv_def (ψ : A →ₐ[O] M) (I : Ideal A) :
    quotientMapTensorResidueFieldEquiv (O := O) ψ I =
      (quotientTensorEquiv (R := O) O (ResidueField O) M (I.map (ψ : A →+* M))).trans
        (Ideal.quotientEquivAlgOfEq O (Ideal.map_map (ψ : A →+* M) includeLeftRingHom)) := rfl

@[simp, grind =] theorem quotientMapTensorResidueFieldEquiv_mk_tmul (ψ : A →ₐ[O] M)
    (I : Ideal A) (m : M) (r : ResidueField O) :
    quotientMapTensorResidueFieldEquiv (O := O) ψ I
        (Ideal.Quotient.mk (I.map (ψ : A →+* M)) m ⊗ₜ[O] r) =
      Ideal.Quotient.mk _ (m ⊗ₜ[O] r) := rfl

@[simp, grind =] theorem quotientMapTensorResidueFieldEquiv_symm_mk_tmul (ψ : A →ₐ[O] M)
    (I : Ideal A) (m : M) (r : ResidueField O) :
    (quotientMapTensorResidueFieldEquiv (O := O) ψ I).symm
        (Ideal.Quotient.mk _ (m ⊗ₜ[O] r)) =
      Ideal.Quotient.mk (I.map (ψ : A →+* M)) m ⊗ₜ[O] r := rfl

/-- Base change of a quotient `M ⧸ I.map ψ` along `O → ResidueField O` on the left identifies
`ResidueField O ⊗[O] (M ⧸ I.map ψ)` as a `ResidueField O`-algebra with
`(ResidueField O ⊗[O] M) ⧸ I.map (includeRight.comp ψ)`. -/
noncomputable def residueFieldTensorQuotientMapEquiv (ψ : A →ₐ[O] M) (I : Ideal A) :
    (ResidueField O ⊗[O] (M ⧸ I.map (ψ : A →+* M))) ≃ₐ[ResidueField O]
      (ResidueField O ⊗[O] M) ⧸
        I.map ((includeRight : M →ₐ[O] ResidueField O ⊗[O] M).comp ψ :
          A →+* ResidueField O ⊗[O] M) :=
  (tensorQuotientEquiv (R := O) (ResidueField O) M (ResidueField O) (I.map (ψ : A →+* M))).trans
    (Ideal.quotientEquivAlgOfEq (ResidueField O)
      (Ideal.map_map (ψ : A →+* M) (includeRight : M →ₐ[O] ResidueField O ⊗[O] M).toRingHom))

/-- Definitional formula for `Algebra.TensorProduct.residueFieldTensorQuotientMapEquiv`. -/
theorem residueFieldTensorQuotientMapEquiv_def (ψ : A →ₐ[O] M) (I : Ideal A) :
    residueFieldTensorQuotientMapEquiv (O := O) ψ I =
      (tensorQuotientEquiv (R := O) (ResidueField O) M (ResidueField O)
          (I.map (ψ : A →+* M))).trans
        (Ideal.quotientEquivAlgOfEq (ResidueField O)
          (Ideal.map_map (ψ : A →+* M)
            (includeRight : M →ₐ[O] ResidueField O ⊗[O] M).toRingHom)) := rfl

@[simp, grind =] theorem residueFieldTensorQuotientMapEquiv_tmul_mk (ψ : A →ₐ[O] M) (I : Ideal A)
    (r : ResidueField O) (m : M) :
    residueFieldTensorQuotientMapEquiv (O := O) ψ I
        (r ⊗ₜ[O] Ideal.Quotient.mk (I.map (ψ : A →+* M)) m) =
      Ideal.Quotient.mk _ (r ⊗ₜ[O] m) := rfl

@[simp, grind =] theorem residueFieldTensorQuotientMapEquiv_symm_mk_tmul (ψ : A →ₐ[O] M)
    (I : Ideal A) (r : ResidueField O) (m : M) :
    (residueFieldTensorQuotientMapEquiv (O := O) ψ I).symm
        (Ideal.Quotient.mk _ (r ⊗ₜ[O] m)) =
      r ⊗ₜ[O] Ideal.Quotient.mk (I.map (ψ : A →+* M)) m := rfl

/-- Auxiliary ideal-map compatibility for `quotientTensorResidueFieldEquivQuotQuot`. -/
theorem map_symm_quotMaximalIdealMap_algebraMap (J : Ideal M) :
    (J.map (algebraMap M (M ⊗[O] ResidueField O))).map
        ((quotMaximalIdealMapEquivTensorResidueField (O := O) M).symm :
          M ⊗[O] ResidueField O →+* M ⧸ (maximalIdeal O).map (algebraMap O M)) =
      J.map (Ideal.Quotient.mk ((maximalIdeal O).map (algebraMap O M))) := by
  rw [Ideal.map_map]; congr 1; ext m
  exact (quotMaximalIdealMapEquivTensorResidueField (O := O) M).symm_apply_eq.mpr rfl

/-- Comparing `(M ⧸ J) ⊗[O] ResidueField O` directly with the double quotient
`(M ⧸ (maximalIdeal O).map (algebraMap O M)) ⧸ J.map (Ideal.Quotient.mk _)` as `M`-algebras. -/
noncomputable def quotientTensorResidueFieldEquivQuotQuot (J : Ideal M) :
    ((M ⧸ J) ⊗[O] ResidueField O) ≃ₐ[M]
      ((M ⧸ (maximalIdeal O).map (algebraMap O M)) ⧸
        J.map (Ideal.Quotient.mk ((maximalIdeal O).map (algebraMap O M)))) :=
  (quotientTensorEquiv (R := O) M (ResidueField O) M J).trans
    (Ideal.quotientEquivAlg (R₁ := M) _ _
      (quotMaximalIdealMapEquivTensorResidueField (O := O) M).symm
      (map_symm_quotMaximalIdealMap_algebraMap J).symm)

theorem quotientTensorResidueFieldEquivQuotQuot_def (J : Ideal M) :
    quotientTensorResidueFieldEquivQuotQuot (O := O) J =
      (quotientTensorEquiv (R := O) M (ResidueField O) M J).trans
        (Ideal.quotientEquivAlg (R₁ := M) _ _
          (quotMaximalIdealMapEquivTensorResidueField (O := O) M).symm
          (map_symm_quotMaximalIdealMap_algebraMap J).symm) := rfl

@[simp, grind =] theorem quotientTensorResidueFieldEquivQuotQuot_mk_tmul_one (J : Ideal M)
    (m : M) :
    quotientTensorResidueFieldEquivQuotQuot (O := O) J
        (Ideal.Quotient.mk J m ⊗ₜ[O] (1 : ResidueField O)) =
      Ideal.Quotient.mk _ (Ideal.Quotient.mk ((maximalIdeal O).map (algebraMap O M)) m) := by
  rw [quotientTensorResidueFieldEquivQuotQuot_def, AlgEquiv.trans_apply,
    quotientTensorEquiv_apply_tmul, Ideal.quotientEquivAlg_mk]
  exact congrArg (Ideal.Quotient.mk _)
    ((quotMaximalIdealMapEquivTensorResidueField (O := O) M).symm_apply_eq.mpr rfl)

end QuotientBaseChange

end Algebra.TensorProduct

namespace IsLocalRing.ResidueField

open _root_.IsLocalRing.ResidueField

/-- If `lam : MvPowerSeries σ O →ₐ[O] M` is a surjective `O`-algebra homomorphism onto a local
`O`-algebra `(M, 𝔪_M)` with `[IsLocalHom (algebraMap O M)]`, then `algebraMap O M` induces a
bijection on residue fields `ResidueField O →+* ResidueField M`. -/
theorem map_algebraMap_bijective_of_surjective_mvPowerSeries {O M σ : Type*} [CommRing O]
    [IsLocalRing O] [CommRing M] [IsLocalRing M] [Algebra O M] [IsLocalHom (algebraMap O M)]
    (lam : MvPowerSeries σ O →ₐ[O] M) (hlam : Function.Surjective lam) :
    Function.Bijective (IsLocalRing.ResidueField.map (algebraMap O M)) := by
  have _ : IsLocalHom (lam : MvPowerSeries σ O →+* M) := IsLocalHom.of_surjective _ hlam
  have hcomp : (IsLocalRing.ResidueField.map (lam : MvPowerSeries σ O →+* M)).comp
      (IsLocalRing.ResidueField.map (MvPowerSeries.C (σ := σ) (R := O))) =
      IsLocalRing.ResidueField.map (algebraMap O M) := by
    rw [← IsLocalRing.ResidueField.map_comp]
    congr 1; ext o; exact lam.commutes o
  rw [← hcomp]
  exact (map_bijective_of_surjective _ hlam).comp (map_C_bijective O σ)

/-- If `η : MvPowerSeries σ k →ₐ[k] Q` is a local `k`-algebra homomorphism over a field `k`
into a local `k`-algebra `Q` for which `ResidueField.map (algebraMap k Q)` is bijective, then
`ResidueField.map (η : _ →+* Q)` is bijective. -/
theorem map_bijective_of_mvPowerSeries_algHom {k Q σ : Type*} [Field k] [CommRing Q]
    [IsLocalRing Q] [Algebra k Q]
    (hQ : Function.Bijective (IsLocalRing.ResidueField.map (algebraMap k Q)))
    (η : MvPowerSeries σ k →ₐ[k] Q) [IsLocalHom (η : MvPowerSeries σ k →+* Q)] :
    Function.Bijective (IsLocalRing.ResidueField.map (η : MvPowerSeries σ k →+* Q)) := by
  refine ⟨RingHom.injective _, fun y ↦ ?_⟩
  obtain ⟨c, hc⟩ := hQ.2 y
  obtain ⟨c₀, rfl⟩ := IsLocalRing.residue_surjective c
  refine ⟨IsLocalRing.residue _ (MvPowerSeries.C c₀), ?_⟩
  change IsLocalRing.residue Q (η (MvPowerSeries.C c₀)) = y
  rw [MvPowerSeries.c_eq_algebraMap, η.commutes, ← IsLocalRing.ResidueField.map_residue, hc]

/-- Any local `k`-algebra homomorphism `η : MvPowerSeries σ k →ₐ[k] MvPowerSeries τ k` over a
field `k` induces a bijection on residue fields. -/
theorem map_bijective_mvPowerSeries_algHom {k σ τ : Type*} [Field k]
    (η : MvPowerSeries σ k →ₐ[k] MvPowerSeries τ k)
    [IsLocalHom (η : MvPowerSeries σ k →+* MvPowerSeries τ k)] :
    Function.Bijective
      (IsLocalRing.ResidueField.map (η : MvPowerSeries σ k →+* MvPowerSeries τ k)) :=
  map_bijective_of_mvPowerSeries_algHom (map_C_bijective k τ) η

end IsLocalRing.ResidueField

/-! ### 4. Finite-free length comparison and base change of finite-free modules -/

section LengthComparison

namespace IsLocalRing

open _root_.IsLocalRing

/-- If `A` is a commutative ring and `M` is a nontrivial free `A`-module, then
`Module.length A A ≤ Module.length A M`. -/
theorem length_le_of_free {A M : Type*} [CommRing A] [AddCommGroup M]
    [Module A M] [Module.Free A M] [Nontrivial M] :
    Module.length A A ≤ Module.length A M := by
  rw [Module.length_of_free A M]
  have h1 : (1 : ℕ∞) ≤ (Module.rank A M).toENat :=
    Cardinal.one_le_toENat.mpr (Cardinal.one_le_iff_pos.mpr Module.rank_pos_of_free)
  exact le_mul_of_one_le_left' h1

/-- If `A →+* B` is a local homomorphism between local rings inducing a bijection on residue
fields, then `Module.length A M = Module.length B M` for any `B`-module `M`. -/
theorem length_restrictScalars_eq {A B M : Type*} [CommRing A] [CommRing B] [IsLocalRing A]
    [IsLocalRing B] [Algebra A B] [IsLocalHom (algebraMap A B)] [AddCommGroup M] [Module A M]
    [Module B M] [IsScalarTower A B M]
    (hres : Function.Bijective (IsLocalRing.ResidueField.map (algebraMap A B))) :
    Module.length A M = Module.length B M := by
  have he : Module.length (ResidueField A) (ResidueField B) = 1 := by
    let e : ResidueField A ≃ₗ[ResidueField A] ResidueField B :=
      (AlgEquiv.ofBijective (Algebra.ofId (ResidueField A) (ResidueField B)) hres).toLinearEquiv
    rw [← e.length_eq, Module.length_eq_one_iff]
    infer_instance
  rw [IsLocalRing.length_restrictScalars A B M, he, mul_one]

/-- Ring-homomorphism form of `IsLocalRing.length_restrictScalars_eq`: if `f : A →+* B` is a local
homomorphism inducing a bijection on residue fields, then restricting a `B`-module `M` along `f`
preserves its length. -/
theorem length_compHom_eq {A B M : Type*} [CommRing A] [CommRing B] [IsLocalRing A]
    [IsLocalRing B] (f : A →+* B) [IsLocalHom f]
    (hres : Function.Bijective (IsLocalRing.ResidueField.map f))
    [AddCommGroup M] [Module B M] :
    @Module.length A M _ _ (Module.compHom M f) = Module.length B M := by
  let _ : Algebra A B := f.toAlgebra
  let _ : Module A M := Module.compHom M f
  have _ : IsScalarTower A B M := ⟨fun a b m ↦ by
    change (f a * b) • m = f a • (b • m)
    rw [mul_smul]⟩
  exact length_restrictScalars_eq hres

end IsLocalRing

end LengthComparison

section FreeBaseChange

namespace Algebra.TensorProduct

open _root_.Algebra.TensorProduct

section CancelBaseChange

variable {O R S k : Type*} [CommRing O] [CommRing R] [CommRing S] [CommRing k] [Algebra O R]
  [Algebra O S] [Algebra R S] [IsScalarTower O R S] [Algebra O k] [Algebra (R ⊗[O] k) (S ⊗[O] k)]

/-- Cancellation of base change on the left: for `O`-algebras `R, S, k` with `[Algebra R S]` and
`[IsScalarTower O R S]`, and `S ⊗[O] k` equipped with an `(R ⊗[O] k)`-algebra structure compatible
with `map (Algebra.ofId R S) (AlgHom.id O k)`, there is a canonical `(R ⊗[O] k)`-algebra
isomorphism `(R ⊗[O] k) ⊗[R] S ≃ₐ[R ⊗[O] k] (S ⊗[O] k)`. -/
noncomputable def cancelBaseChangeLeft
    (halg : algebraMap (R ⊗[O] k) (S ⊗[O] k) = (map (Algebra.ofId R S) (AlgHom.id O k)).toRingHom) :
    ((R ⊗[O] k) ⊗[R] S) ≃ₐ[R ⊗[O] k] (S ⊗[O] k) := by
  have _ : IsScalarTower R S (S ⊗[O] k) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower R (R ⊗[O] k) (S ⊗[O] k) := ⟨fun r x y ↦ by
    rw [Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, ← mul_assoc]
    congr 1; rw [halg, map_mul]; rfl⟩
  let fwd : ((R ⊗[O] k) ⊗[R] S) →ₐ[R ⊗[O] k] (S ⊗[O] k) :=
    lift (Algebra.ofId (R ⊗[O] k) (S ⊗[O] k)) (IsScalarTower.toAlgHom R S (S ⊗[O] k))
      fun _ _ ↦ .all _ _
  let bwdRing : (S ⊗[O] k) →+* ((R ⊗[O] k) ⊗[R] S) :=
    (lift (R := O) (S := O) (includeRight.restrictScalars O)
      ((includeLeft (S := R ⊗[O] k) (B := S)).restrictScalars O |>.comp includeRight)
      fun _ _ ↦ .all _ _).toRingHom
  let bwd : (S ⊗[O] k) →ₐ[R ⊗[O] k] ((R ⊗[O] k) ⊗[R] S) :=
    { bwdRing with
      commutes' := fun x ↦ by
        change bwdRing (algebraMap (R ⊗[O] k) (S ⊗[O] k) x) = x ⊗ₜ[R] 1
        rw [halg]
        induction x using TensorProduct.inductionOn with
        | tmul r c =>
          change (1 ⊗ₜ[R] algebraMap R S r) * ((1 ⊗ₜ[O] c) ⊗ₜ[R] (1 : S)) = (r ⊗ₜ[O] c) ⊗ₜ[R] 1
          rw [tmul_mul_tmul, mul_one, one_mul, Algebra.algebraMap_eq_smul_one,
            TensorProduct.tmul_smul, Algebra.smul_def]
          change ((r ⊗ₜ[O] (1 : k)) ⊗ₜ[R] (1 : S)) * ((1 ⊗ₜ[O] c) ⊗ₜ[R] (1 : S)) =
            (r ⊗ₜ[O] c) ⊗ₜ[R] 1
          rw [tmul_mul_tmul, tmul_mul_tmul, mul_one, one_mul, mul_one]
        | add x y hx hy => rw [map_add, map_add, hx, hy, TensorProduct.add_tmul] }
  refine AlgEquiv.ofAlgHom fwd bwd ?_ ?_
  · apply AlgHom.toRingHom_injective; apply ringHom_ext
    · apply RingHom.ext; intro s
      change fwd ((1 ⊗ₜ[R] s) * ((1 ⊗ₜ[O] (1 : k)) ⊗ₜ[R] (1 : S))) = s ⊗ₜ[O] 1
      rw [tmul_mul_tmul, mul_one, one_mul]
      change Algebra.ofId (R ⊗[O] k) (S ⊗[O] k) (1 ⊗ₜ[O] 1) * (s ⊗ₜ[O] 1) = s ⊗ₜ[O] 1
      rw [← one_def, map_one, one_mul]
    · apply RingHom.ext; intro c
      change fwd ((1 ⊗ₜ[R] (1 : S)) * ((1 ⊗ₜ[O] c) ⊗ₜ[R] (1 : S))) = 1 ⊗ₜ[O] c
      rw [tmul_mul_tmul, mul_one, one_mul]
      change algebraMap (R ⊗[O] k) (S ⊗[O] k) (1 ⊗ₜ[O] c) *
        (IsScalarTower.toAlgHom R S (S ⊗[O] k) 1) = 1 ⊗ₜ[O] c
      rw [map_one, mul_one, halg]
      exact (map_tmul (Algebra.ofId R S) (AlgHom.id O k) 1 c).trans
        (by rw [map_one, AlgHom.id_apply])
  · apply Algebra.TensorProduct.ext
    · apply AlgHom.ext; intro x
      change bwd (algebraMap (R ⊗[O] k) (S ⊗[O] k) x *
        IsScalarTower.toAlgHom R S (S ⊗[O] k) 1) = x ⊗ₜ[R] 1
      rw [map_one, mul_one]; exact bwd.commutes x
    · apply AlgHom.ext; intro s
      change bwdRing (Algebra.ofId (R ⊗[O] k) (S ⊗[O] k) 1 * (s ⊗ₜ[O] 1)) = 1 ⊗ₜ[R] s
      rw [map_one, one_mul]
      change (((1 : R ⊗[O] k) ⊗ₜ[R] s) * ((1 ⊗ₜ[O] (1 : k)) ⊗ₜ[R] (1 : S))) =
        (1 : R ⊗[O] k) ⊗ₜ[R] s
      rw [tmul_mul_tmul, mul_one, one_mul, ← one_def]

@[simp, grind =] theorem cancelBaseChangeLeft_tmul
    (halg : algebraMap (R ⊗[O] k) (S ⊗[O] k) = (map (Algebra.ofId R S) (AlgHom.id O k)).toRingHom)
    (r : R) (c : k) (s : S) :
    cancelBaseChangeLeft halg ((r ⊗ₜ[O] c) ⊗ₜ[R] s) = (algebraMap R S r * s) ⊗ₜ[O] c := by
  change algebraMap (R ⊗[O] k) (S ⊗[O] k) (r ⊗ₜ[O] c) * (s ⊗ₜ[O] (1 : k)) = _
  rw [halg]
  change (map (Algebra.ofId R S) (AlgHom.id O k)) (r ⊗ₜ[O] c) * (s ⊗ₜ[O] 1) = _
  rw [map_tmul, Algebra.ofId_apply, AlgHom.id_apply, tmul_mul_tmul, mul_one]

@[simp, grind =] theorem cancelBaseChangeLeft_symm_tmul
    (halg : algebraMap (R ⊗[O] k) (S ⊗[O] k) = (map (Algebra.ofId R S) (AlgHom.id O k)).toRingHom)
    (s : S) (c : k) :
    (cancelBaseChangeLeft halg).symm (s ⊗ₜ[O] c) = (1 ⊗ₜ[O] c) ⊗ₜ[R] s := by
  apply (cancelBaseChangeLeft halg).injective
  rw [AlgEquiv.apply_symm_apply, cancelBaseChangeLeft_tmul, map_one, one_mul]

end CancelBaseChange

end Algebra.TensorProduct

private lemma free_finite_nontrivial_of_ringEquiv {R₁ R₂ S₁ S₂ : Type*} [CommRing R₁]
    [CommRing R₂] [AddCommGroup S₁] [AddCommGroup S₂] [Module R₁ S₁] [Module R₂ S₂]
    [Module.Free R₁ S₁] [Module.Finite R₁ S₁] [Nontrivial S₁] [Nontrivial R₂]
    (eR : R₁ ≃+* R₂) (eS : S₁ ≃+ S₂) (hsmul : ∀ r s, eS (r • s) = eR r • eS s) :
    Module.Free R₂ S₂ ∧ Module.Finite R₂ S₂ ∧ Nontrivial S₂ := by
  classical
  have _ : Nontrivial R₁ := ⟨⟨eR.symm 0, eR.symm 1, fun h ↦ zero_ne_one (eR.symm.injective h)⟩⟩
  have hntS₂ : Nontrivial S₂ := by
    obtain ⟨a, b, hab⟩ := (inferInstance : Nontrivial S₁)
    exact ⟨⟨eS a, eS b, fun h ↦ hab (eS.injective h)⟩⟩
  let b := Module.Free.chooseBasis R₁ S₁
  have _ : Finite (Module.Free.ChooseBasisIndex R₁ S₁) := Module.Finite.finite_basis b
  let repr : S₂ ≃ₗ[R₂] (Module.Free.ChooseBasisIndex R₁ S₁ →₀ R₂) :=
    { toFun := fun s ↦ (b.repr (eS.symm s)).mapRange eR (map_zero eR)
      invFun := fun f ↦ eS (b.repr.symm (f.mapRange eR.symm (map_zero eR.symm)))
      left_inv := fun s ↦ by
        dsimp only
        have hmap : ((b.repr (eS.symm s)).mapRange eR (map_zero eR)).mapRange eR.symm
            (map_zero eR.symm) = b.repr (eS.symm s) := by ext i; simp [eR.symm_apply_apply]
        rw [hmap, LinearEquiv.symm_apply_apply, eS.apply_symm_apply]
      right_inv := fun f ↦ by
        dsimp only; rw [eS.symm_apply_apply, LinearEquiv.apply_symm_apply]
        ext i; simp [eR.apply_symm_apply]
      map_add' := fun s₁ s₂ ↦ by simp only [map_add]; ext i; simp [map_add]
      map_smul' := fun r s ↦ by
        have hsymm : eS.symm (r • s) = eR.symm r • eS.symm s := eS.injective (by
          rw [eS.apply_symm_apply, hsmul, eR.apply_symm_apply, eS.apply_symm_apply])
        simp only [hsymm, map_smul, RingHom.id_apply]; ext i; simp [map_mul] }
  exact ⟨Module.Free.of_equiv repr.symm, Module.Finite.equiv repr.symm, hntS₂⟩

/-- Transfer of `Module.Free`, `Module.Finite`, and `Nontrivial` along base change `M ⊗[O] k`
and compatible equivalences `eR : R ⊗[O] k ≃ₐ[O] R'` and `eS : S ⊗[O] k ≃ₐ[O] S'`. -/
theorem Module.free_finite_nontrivial_of_baseChange_equiv {O R S k R' S' : Type*} [CommRing O]
    [CommRing R] [CommRing S] [CommRing k] [CommRing R'] [CommRing S'] [Algebra O R]
    [Algebra O S] [Algebra R S] [IsScalarTower O R S] [Algebra O k] [Algebra O R']
    [Algebra O S'] [Algebra R' S'] [Module.Free R S] [Module.Finite R S] [Nontrivial S]
    [Nontrivial R'] (eR : (R ⊗[O] k) ≃ₐ[O] R') (eS : (S ⊗[O] k) ≃ₐ[O] S')
    (hcompat : ∀ r c, algebraMap R' S' (eR (r ⊗ₜ[O] c)) = eS (algebraMap R S r ⊗ₜ[O] c)) :
    Module.Free R' S' ∧ Module.Finite R' S' ∧ Nontrivial S' := by
  let _ : Algebra (R ⊗[O] k) (S ⊗[O] k) :=
    (Algebra.TensorProduct.map (Algebra.ofId R S) (AlgHom.id O k)).toRingHom.toAlgebra
  have halg : algebraMap (R ⊗[O] k) (S ⊗[O] k) =
      (Algebra.TensorProduct.map (Algebra.ofId R S) (AlgHom.id O k)).toRingHom := rfl
  let eCancel := Algebra.TensorProduct.cancelBaseChangeLeft (O := O) (R := R) (S := S) (k := k) halg
  have _ : Module.Free (R ⊗[O] k) (S ⊗[O] k) := Module.Free.of_equiv eCancel.toLinearEquiv
  have _ : Module.Finite (R ⊗[O] k) (S ⊗[O] k) := Module.Finite.equiv eCancel.toLinearEquiv
  have _ : Nontrivial (R ⊗[O] k) :=
    ⟨⟨eR.symm 0, eR.symm 1, fun h ↦ zero_ne_one (eR.symm.injective h)⟩⟩
  have _ : Nontrivial (S ⊗[O] k) := by
    have hb := Module.Free.chooseBasis R S; obtain ⟨i⟩ := hb.index_nonempty
    have hφ : Function.Surjective (hb.coord i) := fun r ↦ ⟨r • hb i, by simp⟩
    have hψ : Function.Surjective
        ((TensorProduct.AlgebraTensorModule.rid R (R ⊗[O] k) (R ⊗[O] k)).toLinearMap ∘ₗ
          (hb.coord i).baseChange (R ⊗[O] k)) :=
      (TensorProduct.AlgebraTensorModule.rid R (R ⊗[O] k) (R ⊗[O] k)).surjective.comp
        (LinearMap.lTensor_surjective (R ⊗[O] k) hφ)
    exact (hψ.comp eCancel.symm.surjective).nontrivial
  refine free_finite_nontrivial_of_ringEquiv eR.toRingEquiv eS.toAddEquiv fun x y ↦ ?_
  rw [Algebra.smul_def, Algebra.smul_def]
  change eS (algebraMap (R ⊗[O] k) (S ⊗[O] k) x * y) = algebraMap R' S' (eR x) * eS y
  rw [map_mul eS]; congr 1
  induction x using TensorProduct.inductionOn with
  | tmul r c => exact (hcompat r c).symm
  | add x₁ x₂ hx₁ hx₂ => rw [map_add, map_add, map_add, map_add, hx₁, hx₂]

end FreeBaseChange

namespace MvPowerSeries

open _root_.MvPowerSeries _root_.IsLocalRing

section QuotientBaseChangeFree

variable {O T : Type*} [CommRing O] [IsLocalRing O] [IsNoetherianRing O] [CommRing T]
  [Algebra O T]

/-- `MvPowerSeries.map (residue O)` equals `includeLeft` followed by `tensorResidueFieldAlgEquiv`.
-/
theorem map_residue_eq_comp_includeLeft (σ : Type*) :
    MvPowerSeries.map (residue O) =
      ((tensorResidueFieldAlgEquiv σ O).toAlgHom.comp
        Algebra.TensorProduct.includeLeft).toRingHom := by
  apply RingHom.ext; intro f
  change MvPowerSeries.map (residue O) f = tensorResidueFieldAlgEquiv σ O (f ⊗ₜ[O] 1)
  exact (tensorResidueFieldAlgEquiv_tmul_one f).symm

/-- Extended ideal identity for `mapTensorResidueField`. -/
theorem map_mapTensorResidueField_ideal {σ : Type*} (ψ : MvPowerSeries σ O →ₐ[O] T)
    (I : Ideal (MvPowerSeries σ O)) :
    I.map ((Algebra.TensorProduct.includeLeft : T →ₐ[O] T ⊗[O] ResidueField O).comp ψ).toRingHom =
      (I.map (MvPowerSeries.map (residue O))).map (mapTensorResidueField ψ).toRingHom := by
  rw [Ideal.map_map]; congr 1; apply RingHom.ext; intro f
  exact (mapTensorResidueField_map ψ f).symm

/-- Extended ideal identity for `mapResidueFieldTensor`. -/
theorem map_mapResidueFieldTensor_ideal {σ : Type*} (ψ : MvPowerSeries σ O →ₐ[O] T)
    (I : Ideal (MvPowerSeries σ O)) :
    I.map ((Algebra.TensorProduct.includeRight :
        T →ₐ[O] ResidueField O ⊗[O] T).comp ψ).toRingHom =
      (I.map (MvPowerSeries.map (residue O))).map (mapResidueFieldTensor ψ).toRingHom := by
  rw [Ideal.map_map]; congr 1; apply RingHom.ext; intro f
  exact (mapResidueFieldTensor_map ψ f).symm

/-- Base change of a quotient `T ⧸ I.map ψ` by an ideal `I` of `MvPowerSeries σ O` identifies
`(T ⧸ I.map ψ) ⊗[O] ResidueField O` as an `O`-algebra with
`(T ⊗[O] ResidueField O) ⧸ (I.map (MvPowerSeries.map (residue O))).map (mapTensorResidueField ψ)`.
-/
noncomputable def quotientMapTensorResidueFieldEquiv {σ : Type*} (ψ : MvPowerSeries σ O →ₐ[O] T)
    (I : Ideal (MvPowerSeries σ O)) :
    ((T ⧸ I.map (ψ : MvPowerSeries σ O →+* T)) ⊗[O] ResidueField O) ≃ₐ[O]
      (T ⊗[O] ResidueField O) ⧸
        (I.map (MvPowerSeries.map (residue O))).map
          (mapTensorResidueField ψ :
            MvPowerSeries σ (ResidueField O) →+* T ⊗[O] ResidueField O) :=
  (Algebra.TensorProduct.quotientMapTensorResidueFieldEquiv ψ I).trans
    (Ideal.quotientEquivAlgOfEq O (map_mapTensorResidueField_ideal ψ I))

theorem quotientMapTensorResidueFieldEquiv_def {σ : Type*} (ψ : MvPowerSeries σ O →ₐ[O] T)
    (I : Ideal (MvPowerSeries σ O)) :
    quotientMapTensorResidueFieldEquiv ψ I =
      (Algebra.TensorProduct.quotientMapTensorResidueFieldEquiv ψ I).trans
        (Ideal.quotientEquivAlgOfEq O (map_mapTensorResidueField_ideal ψ I)) := rfl

@[simp, grind =] theorem quotientMapTensorResidueFieldEquiv_mk_tmul {σ : Type*}
    (ψ : MvPowerSeries σ O →ₐ[O] T) (I : Ideal (MvPowerSeries σ O)) (x : T) (r : ResidueField O) :
    quotientMapTensorResidueFieldEquiv ψ I
        (Ideal.Quotient.mk (I.map (ψ : MvPowerSeries σ O →+* T)) x ⊗ₜ[O] r) =
      Ideal.Quotient.mk _ (x ⊗ₜ[O] r) := rfl

@[simp, grind =] theorem quotientMapTensorResidueFieldEquiv_symm_mk_tmul {σ : Type*}
    (ψ : MvPowerSeries σ O →ₐ[O] T) (I : Ideal (MvPowerSeries σ O)) (x : T) (r : ResidueField O) :
    (quotientMapTensorResidueFieldEquiv ψ I).symm (Ideal.Quotient.mk _ (x ⊗ₜ[O] r)) =
      Ideal.Quotient.mk (I.map (ψ : MvPowerSeries σ O →+* T)) x ⊗ₜ[O] r := rfl

/-- Left-tensor (`ResidueField O ⊗[O] (T ⧸ I.map ψ)`) base change of a quotient as a
`ResidueField O`-algebra isomorphism. -/
noncomputable def quotientMapResidueFieldTensorEquiv {σ : Type*} (ψ : MvPowerSeries σ O →ₐ[O] T)
    (I : Ideal (MvPowerSeries σ O)) :
    (ResidueField O ⊗[O] (T ⧸ I.map (ψ : MvPowerSeries σ O →+* T))) ≃ₐ[ResidueField O]
      (ResidueField O ⊗[O] T) ⧸
        (I.map (MvPowerSeries.map (residue O))).map
          (mapResidueFieldTensor ψ :
            MvPowerSeries σ (ResidueField O) →+* ResidueField O ⊗[O] T) :=
  (Algebra.TensorProduct.residueFieldTensorQuotientMapEquiv ψ I).trans
    (Ideal.quotientEquivAlgOfEq (ResidueField O) (map_mapResidueFieldTensor_ideal ψ I))

theorem quotientMapResidueFieldTensorEquiv_def {σ : Type*} (ψ : MvPowerSeries σ O →ₐ[O] T)
    (I : Ideal (MvPowerSeries σ O)) :
    quotientMapResidueFieldTensorEquiv ψ I =
      (Algebra.TensorProduct.residueFieldTensorQuotientMapEquiv ψ I).trans
        (Ideal.quotientEquivAlgOfEq (ResidueField O)
          (map_mapResidueFieldTensor_ideal ψ I)) := rfl

@[simp, grind =] theorem quotientMapResidueFieldTensorEquiv_tmul_mk {σ : Type*}
    (ψ : MvPowerSeries σ O →ₐ[O] T) (I : Ideal (MvPowerSeries σ O)) (r : ResidueField O) (x : T) :
    quotientMapResidueFieldTensorEquiv ψ I
        (r ⊗ₜ[O] Ideal.Quotient.mk (I.map (ψ : MvPowerSeries σ O →+* T)) x) =
      Ideal.Quotient.mk _ (r ⊗ₜ[O] x) := rfl

@[simp, grind =] theorem quotientMapResidueFieldTensorEquiv_symm_mk_tmul {σ : Type*}
    (ψ : MvPowerSeries σ O →ₐ[O] T) (I : Ideal (MvPowerSeries σ O)) (r : ResidueField O) (x : T) :
    (quotientMapResidueFieldTensorEquiv ψ I).symm (Ideal.Quotient.mk _ (r ⊗ₜ[O] x)) =
      r ⊗ₜ[O] Ideal.Quotient.mk (I.map (ψ : MvPowerSeries σ O →+* T)) x := rfl

section FinQuotient

variable [IsLocalRing T] [IsLocalHom (algebraMap O T)] {t : ℕ}
  (ψ : MvPowerSeries (Fin t) O →ₐ[O] T) (I : Ideal (MvPowerSeries (Fin t) O))
  [Algebra (MvPowerSeries (Fin t) O ⧸ I) (T ⧸ I.map ψ.toRingHom)]
  (hcompat : ∀ f : MvPowerSeries (Fin t) O,
    algebraMap (MvPowerSeries (Fin t) O ⧸ I) (T ⧸ I.map ψ.toRingHom) (Ideal.Quotient.mk I f) =
      Ideal.Quotient.mk (I.map ψ.toRingHom) (ψ f))
  [Module.Free (MvPowerSeries (Fin t) O ⧸ I) (T ⧸ I.map ψ.toRingHom)]
  [Module.Finite (MvPowerSeries (Fin t) O ⧸ I) (T ⧸ I.map ψ.toRingHom)]
  [Nontrivial (T ⧸ I.map ψ.toRingHom)]

include hcompat in
/-- Base change of finite-free quotients of multivariate power series: if `T ⧸ I.map ψ` is finite
free over `MvPowerSeries (Fin t) O ⧸ I` and nontrivial, then after base change along
`O → ResidueField O`, `(T ⊗[O] ResidueField O) ⧸ I_k.map (mapTensorResidueField ψ)` is finite
free over `MvPowerSeries (Fin t) (ResidueField O) ⧸ I_k` and nontrivial, where
`I_k = I.map (MvPowerSeries.map (residue O))`. -/
theorem quotient_tensorResidueField_free_finite_nontrivial :
    let k := ResidueField O
    let A_k := MvPowerSeries (Fin t) k
    let T_k := T ⊗[O] k
    let ψ_k := mapTensorResidueField ψ
    let I_k : Ideal A_k := I.map (MvPowerSeries.map (residue O))
    let _ : Algebra (A_k ⧸ I_k) (T_k ⧸ I_k.map ψ_k.toRingHom) :=
      (Ideal.quotientMapₐ (I_k.map ψ_k.toRingHom) ψ_k Ideal.le_comap_map).toRingHom.toAlgebra
    Module.Free (A_k ⧸ I_k) (T_k ⧸ I_k.map ψ_k.toRingHom) ∧
      Module.Finite (A_k ⧸ I_k) (T_k ⧸ I_k.map ψ_k.toRingHom) ∧
      Nontrivial (T_k ⧸ I_k.map ψ_k.toRingHom) := by
  intro k A_k T_k ψ_k I_k instAlg
  let A := MvPowerSeries (Fin t) O; let R := A ⧸ I; let S := T ⧸ I.map ψ.toRingHom
  have _ : IsLocalRing S := IsLocalRing.of_surjective' _ Ideal.Quotient.mk_surjective
  have _ : IsLocalHom (algebraMap O S) := by
    have _ : IsLocalHom (Ideal.Quotient.mk (I.map ψ.toRingHom)) :=
      IsLocalHom.of_surjective _ Ideal.Quotient.mk_surjective
    exact RingHom.isLocalHom_comp (Ideal.Quotient.mk (I.map ψ.toRingHom)) (algebraMap O T)
  have _ : IsScalarTower O R S := IsScalarTower.of_algebraMap_eq fun o ↦ by
    change Ideal.Quotient.mk (I.map ψ.toRingHom) (algebraMap O T o) =
      algebraMap R S (Ideal.Quotient.mk I (algebraMap O A o))
    rw [hcompat, ψ.commutes]
  let eA := tensorResidueFieldAlgEquiv (Fin t) O
  let eR : (R ⊗[O] k) ≃ₐ[O] (A_k ⧸ I_k) :=
    (Algebra.TensorProduct.quotientTensorEquiv (R := O) O k A I).trans <|
      Ideal.quotientEquivAlg (R₁ := O) (I.map (algebraMap A (A ⊗[O] k))) I_k eA
        (by dsimp only [I_k]; rw [Ideal.map_map, map_residue_eq_comp_includeLeft (O := O) (Fin t)]
            rfl)
  let eS : (S ⊗[O] k) ≃ₐ[O] (T_k ⧸ I_k.map ψ_k.toRingHom) := quotientMapTensorResidueFieldEquiv ψ I
  have _ : IsLocalRing (S ⊗[O] k) := inferInstance
  have _ : Nontrivial (T_k ⧸ I_k.map ψ_k.toRingHom) :=
    ⟨⟨eS 0, eS 1, fun h ↦ zero_ne_one (eS.injective h)⟩⟩
  have _ : Nontrivial (A_k ⧸ I_k) :=
    (algebraMap (A_k ⧸ I_k) (T_k ⧸ I_k.map ψ_k.toRingHom)).domain_nontrivial
  refine Module.free_finite_nontrivial_of_baseChange_equiv (O := O) (R := R) (S := S) (k := k)
    eR eS fun r c ↦ ?_
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective r; obtain ⟨o, rfl⟩ := residue_surjective c
  have hr_eq : eR (Ideal.Quotient.mk I f ⊗ₜ[O] residue O o) =
      Ideal.Quotient.mk I_k (eA (f ⊗ₜ[O] residue O o)) := by rw [AlgEquiv.trans_apply]; rfl
  have hs_eq : eS (algebraMap R S (Ideal.Quotient.mk I f) ⊗ₜ[O] residue O o) =
      Ideal.Quotient.mk (I_k.map ψ_k.toRingHom)
        ((Algebra.TensorProduct.map ψ (AlgHom.id O k)) (f ⊗ₜ[O] residue O o)) := by
    rw [hcompat]; rfl
  rw [hr_eq, hs_eq]
  change Ideal.Quotient.mk (I_k.map ψ_k.toRingHom)
    (mapTensorResidueField ψ (tensorResidueFieldAlgEquiv (Fin t) O (f ⊗ₜ[O] residue O o))) = _
  rw [mapTensorResidueField_def, AlgHom.comp_apply]
  congr 1; rw [AlgEquiv.coe_toAlgHom, AlgEquiv.symm_apply_apply]

include hcompat in
/-- Left-tensor (`ResidueField O ⊗[O] T`) variant of
`MvPowerSeries.quotient_tensorResidueField_free_finite_nontrivial`. -/
theorem quotient_residueFieldTensor_free_finite_nontrivial :
    let k := ResidueField O
    let A_k := MvPowerSeries (Fin t) k
    let T_k := k ⊗[O] T
    let ψ_k := mapResidueFieldTensor ψ
    let I_k : Ideal A_k := I.map (MvPowerSeries.map (residue O))
    let _ : Algebra (A_k ⧸ I_k) (T_k ⧸ I_k.map ψ_k.toRingHom) :=
      (Ideal.quotientMapₐ (I_k.map ψ_k.toRingHom) ψ_k Ideal.le_comap_map).toRingHom.toAlgebra
    Module.Free (A_k ⧸ I_k) (T_k ⧸ I_k.map ψ_k.toRingHom) ∧
      Module.Finite (A_k ⧸ I_k) (T_k ⧸ I_k.map ψ_k.toRingHom) ∧
      Nontrivial (T_k ⧸ I_k.map ψ_k.toRingHom) := by
  intro k A_k T_k ψ_k I_k instAlg
  let eT : (T ⊗[O] k) ≃ₐ[O] T_k := Algebra.TensorProduct.comm O T k
  let ψ_kR := mapTensorResidueField ψ
  have hcomm : eT.toAlgHom.comp ψ_kR = ψ_k.restrictScalars O := by
    apply AlgHom.ext; intro f
    obtain ⟨g, rfl⟩ : ∃ g : MvPowerSeries (Fin t) O, map (residue O) g = f :=
      ⟨fun d ↦ Quotient.out (coeff d f : ResidueField O), ext fun d ↦ Ideal.Quotient.mk_out _⟩
    change eT (ψ_kR (map (residue O) g)) = ψ_k (map (residue O) g)
    rw [mapTensorResidueField_map, mapResidueFieldTensor_map, Algebra.TensorProduct.comm_tmul]
  have himg : I_k.map ψ_k.toRingHom = (I_k.map ψ_kR.toRingHom).map eT.toRingHom := by
    conv_rhs => rw [Ideal.map_map]
    congr 1; exact RingHom.ext fun f ↦ (congrArg (fun g ↦ g f) hcomm).symm
  let _ : Algebra (A_k ⧸ I_k) ((T ⊗[O] k) ⧸ I_k.map ψ_kR.toRingHom) :=
    (Ideal.quotientMapₐ (I_k.map ψ_kR.toRingHom) ψ_kR Ideal.le_comap_map).toRingHom.toAlgebra
  let eQ : ((T ⊗[O] k) ⧸ I_k.map ψ_kR.toRingHom) ≃ₐ[A_k ⧸ I_k] (T_k ⧸ I_k.map ψ_k.toRingHom) :=
    { __ := Ideal.quotientEquiv (I_k.map ψ_kR.toRingHom) (I_k.map ψ_k.toRingHom) eT.toRingEquiv himg
      commutes' := fun x ↦ by
        obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
        change Ideal.Quotient.mk (I_k.map ψ_k.toRingHom) (eT (ψ_kR f)) =
          Ideal.Quotient.mk (I_k.map ψ_k.toRingHom) (ψ_k f)
        simpa using congrArg (Ideal.Quotient.mk (I_k.map ψ_k.toRingHom))
          (congrArg (fun g ↦ g f) hcomm) }
  obtain ⟨hfree, hfin, hnt⟩ := quotient_tensorResidueField_free_finite_nontrivial ψ I hcompat
  exact ⟨Module.Free.of_equiv eQ.toLinearEquiv, Module.Finite.equiv eQ.toLinearEquiv,
    ⟨⟨eQ 0, eQ 1, fun h ↦ zero_ne_one (eQ.injective h)⟩⟩⟩

private lemma length_quotient_le_of_free {A S : Type*} [CommRing A]
    [CommRing S] (I : Ideal A) (f : A →+* S) (hI : I ≠ ⊤)
    (hf_free : let _ := (Ideal.quotientMap (I.map f) f Ideal.le_comap_map).toAlgebra
      Module.Free (A ⧸ I) (S ⧸ I.map f))
    (hf_nt : Nontrivial (S ⧸ I.map f)) :
    let _ : Algebra A (S ⧸ I.map f) := ((Ideal.Quotient.mk (I.map f)).comp f).toAlgebra
    Module.length A (A ⧸ I) ≤ Module.length A (S ⧸ I.map f) := by
  intro instAlgA
  let _ : Algebra (A ⧸ I) (S ⧸ I.map f) :=
    (Ideal.quotientMap (I.map f) f Ideal.le_comap_map).toAlgebra
  have _ : IsScalarTower A (A ⧸ I) (S ⧸ I.map f) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : Nontrivial (A ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hI
  have hle : Module.length (A ⧸ I) (A ⧸ I) ≤ Module.length (A ⧸ I) (S ⧸ I.map f) :=
    IsLocalRing.length_le_of_free
  rw [Module.length_eq_of_surjective (S := A) (R := A ⧸ I) (M := A ⧸ I)
    Ideal.Quotient.mk_surjective,
    Module.length_eq_of_surjective (S := A) (R := A ⧸ I) (M := S ⧸ I.map f)
      Ideal.Quotient.mk_surjective]
  exact hle

include hcompat in
/-- Length comparison corollary for base-changed quotients (`T ⊗[O] ResidueField O`): if
`T ⧸ I.map ψ` is finite free over `MvPowerSeries (Fin t) O ⧸ I` and nontrivial, and `I_k ≠ ⊤`,
then `Module.length A_k (A_k ⧸ I_k) ≤ Module.length A_k (T_k ⧸ I_k.map (mapTensorResidueField ψ))`.
-/
theorem length_quotient_le_quotient_tensorResidueField
    (hIk : I.map (MvPowerSeries.map (residue O)) ≠ ⊤) :
    let k := ResidueField O
    let A_k := MvPowerSeries (Fin t) k
    let T_k := T ⊗[O] k
    let ψ_k := mapTensorResidueField ψ
    let I_k : Ideal A_k := I.map (MvPowerSeries.map (residue O))
    let _ : Algebra A_k (T_k ⧸ I_k.map ψ_k.toRingHom) :=
      ((Ideal.Quotient.mk (I_k.map ψ_k.toRingHom)).comp ψ_k.toRingHom).toAlgebra
    Module.length A_k (A_k ⧸ I_k) ≤ Module.length A_k (T_k ⧸ I_k.map ψ_k.toRingHom) := by
  intro k A_k T_k ψ_k I_k instAlgAk
  obtain ⟨hfree, -, hnt⟩ := quotient_tensorResidueField_free_finite_nontrivial ψ I hcompat
  exact length_quotient_le_of_free I_k ψ_k.toRingHom hIk hfree hnt

include hcompat in
/-- Length comparison corollary for base-changed quotients (`ResidueField O ⊗[O] T`): if
`T ⧸ I.map ψ` is finite free over `MvPowerSeries (Fin t) O ⧸ I` and nontrivial, and `I_k ≠ ⊤`,
then `Module.length A_k (A_k ⧸ I_k) ≤ Module.length A_k (T_k ⧸ I_k.map (mapResidueFieldTensor ψ))`.
-/
theorem length_quotient_le_quotient_residueFieldTensor
    (hIk : I.map (MvPowerSeries.map (residue O)) ≠ ⊤) :
    let k := ResidueField O
    let A_k := MvPowerSeries (Fin t) k
    let T_k := k ⊗[O] T
    let ψ_k := mapResidueFieldTensor ψ
    let I_k : Ideal A_k := I.map (MvPowerSeries.map (residue O))
    let _ : Algebra A_k (T_k ⧸ I_k.map ψ_k.toRingHom) :=
      ((Ideal.Quotient.mk (I_k.map ψ_k.toRingHom)).comp ψ_k.toRingHom).toAlgebra
    Module.length A_k (A_k ⧸ I_k) ≤ Module.length A_k (T_k ⧸ I_k.map ψ_k.toRingHom) := by
  intro k A_k T_k ψ_k I_k instAlgAk
  obtain ⟨hfree, -, hnt⟩ := quotient_residueFieldTensor_free_finite_nontrivial ψ I hcompat
  exact length_quotient_le_of_free I_k ψ_k.toRingHom hIk hfree hnt

end FinQuotient

end QuotientBaseChangeFree

end MvPowerSeries

/-! ### 5. Complete power-series lifting and total-degree truncation -/

namespace MvPowerSeries

open _root_.MvPowerSeries _root_.IsLocalRing

section TruncTotalPow

private lemma mem_pow_span_range_X_of_coeff_eq_zero_fin {Λ : Type*} [CommRing Λ] {d N : ℕ}
    {f : MvPowerSeries (Fin d) Λ}
    (hf : ∀ m : Fin d →₀ ℕ, m.degree < N → f.coeff m = 0) :
    f ∈ (Ideal.span (Set.range (X : Fin d → MvPowerSeries (Fin d) Λ))) ^ N := by
  classical
  induction N generalizing f with
  | zero => simp
  | succ N ih =>
    let g : Fin d → MvPowerSeries (Fin d) Λ := fun i m ↦
      if ∀ j : Fin d, j < i → m j = 0 then f.coeff (m + Finsupp.single i 1) else 0
    have hf_eq : f = ∑ i : Fin d, X i * g i := by
      ext m; rw [map_sum]
      have hterm : ∀ i : Fin d, (X i * g i).coeff m =
          if 0 < m i ∧ ∀ j : Fin d, j < i → m j = 0 then f.coeff m else 0 := fun i ↦ by
        rw [X_def, coeff_monomial_mul]
        by_cases hmi : 1 ≤ m i
        · have hle : Finsupp.single i 1 ≤ m := fun j ↦ by
            by_cases hj : j = i
            · subst hj; simpa using hmi
            · rw [Finsupp.single_eq_of_ne hj]; exact Nat.zero_le _
          rw [ite_eq_left hle, one_mul]
          let m' : Fin d →₀ ℕ := m - Finsupp.single i 1
          change (if ∀ j : Fin d, j < i → m' j = 0 then
            f.coeff (m' + Finsupp.single i 1) else 0) = _
          have hiff : (∀ j : Fin d, j < i → m' j = 0) ↔ ∀ j : Fin d, j < i → m j = 0 :=
            forall₂_congr fun j hj ↦ by
              simp [m', Finsupp.tsub_apply, Finsupp.single_eq_of_ne (ne_of_lt hj)]
          rw [tsub_add_cancel_of_le hle]
          exact if_congr (hiff.trans (by simp [show 0 < m i by omega])) rfl rfl
        · rw [ite_eq_right (fun h ↦ hmi (by simpa using h i)), ite_eq_right (by omega)]
      simp_rw [hterm]
      by_cases hm0 : m = 0
      · subst hm0; rw [hf 0 (by simp)]
        exact (Finset.sum_eq_zero fun i _ ↦ ite_eq_right (by simp)).symm
      · let Spos : Finset (Fin d) := Finset.univ.filter (fun i : Fin d ↦ 0 < m i)
        have hne : Spos.Nonempty := by
          by_contra hempty; apply hm0; ext i; by_contra hi
          exact hempty ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, Nat.pos_of_ne_zero hi⟩⟩
        let i₀ := Spos.min' hne
        have hi₀_pos : 0 < m i₀ := (Finset.mem_filter.mp (Finset.min'_mem Spos hne)).2
        have hi₀_min : ∀ j : Fin d, j < i₀ → m j = 0 := fun j hj ↦ by
          by_contra hne0; exact not_lt_of_ge (Finset.min'_le Spos j
            (Finset.mem_filter.mpr ⟨Finset.mem_univ j, Nat.pos_of_ne_zero hne0⟩)) hj
        rw [Finset.sum_eq_single i₀]
        · rw [ite_eq_left ⟨hi₀_pos, hi₀_min⟩]
        · intro i _ hii₀; rw [ite_eq_right]; rintro ⟨hipos, himin⟩
          rcases lt_or_gt_of_ne hii₀ with hlt | hgt
          · exact Nat.ne_of_gt hipos (hi₀_min i hlt)
          · exact Nat.ne_of_gt hi₀_pos (himin i₀ hgt)
        · intro hni; exact absurd (Finset.mem_univ i₀) hni
    rw [hf_eq, pow_succ']
    refine Ideal.sum_mem _ fun i _ ↦ Ideal.mul_mem_mul
      (Ideal.subset_span (Set.mem_range_self i)) (ih fun m hm ↦ ?_)
    change (if ∀ j : Fin d, j < i → m j = 0 then f.coeff (m + Finsupp.single i 1) else 0) = 0
    split_ifs
    · apply hf; have hdeg : (m + Finsupp.single i 1).degree = m.degree + 1 := by
        rw [map_add, Finsupp.degree_apply, Finsupp.degree_apply]; simp
      omega
    · rfl

/-- Over any finite variable set `σ`, a multivariate power series whose coefficients of total
degree `< N` vanish belongs to `(Ideal.span (Set.range X)) ^ N`. -/
theorem mem_pow_span_range_X_of_coeff_eq_zero {σ Λ : Type*} [CommRing Λ] [Finite σ] {N : ℕ}
    {f : MvPowerSeries σ Λ} (hf : ∀ m : σ →₀ ℕ, m.degree < N → f.coeff m = 0) :
    f ∈ (Ideal.span (Set.range (X : σ → MvPowerSeries σ Λ))) ^ N := by
  classical
  cases nonempty_fintype σ
  let e := Fintype.equivFin σ; let eqv := renameEquiv Λ e
  have hf' : ∀ m : Fin (Fintype.card σ) →₀ ℕ, m.degree < N → (eqv f).coeff m = 0 := fun m hm ↦ by
    let m₀ : σ →₀ ℕ := m.embDomain e.symm.toEmbedding
    have hdeg : m₀.degree = m.degree := by
      change ∑ i ∈ (m.embDomain e.symm.toEmbedding).support, (m.embDomain e.symm.toEmbedding) i =
        ∑ i ∈ m.support, m i
      rw [Finsupp.support_embDomain, Finset.sum_map]
      exact Finset.sum_congr rfl fun i _ ↦ Finsupp.embDomain_apply_self e.symm.toEmbedding m i
    have hm_eq : m = m₀.embDomain e.toEmbedding := by
      ext i; conv_rhs => rw [← e.apply_symm_apply i]
      change m i = (m₀.embDomain e.toEmbedding) (e.toEmbedding (e.symm i))
      rw [Finsupp.embDomain_apply_self]
      exact (Finsupp.embDomain_apply_self e.symm.toEmbedding m i).symm
    have heqv : (eqv f).coeff m = (rename e.toEmbedding f).coeff m := rfl
    rw [heqv, hm_eq, coeff_embDomain_rename]; exact hf m₀ (hdeg ▸ hm)
  have hmem := mem_pow_span_range_X_of_coeff_eq_zero_fin hf'
  have hmap : f ∈ ((Ideal.span (Set.range (X : Fin (Fintype.card σ) →
        MvPowerSeries (Fin (Fintype.card σ)) Λ))) ^ N).map eqv.symm.toRingHom :=
    eqv.symm_apply_apply f ▸ Ideal.mem_map_of_mem eqv.symm.toRingHom hmem
  rw [Ideal.map_pow, Ideal.map_span, ← Set.range_comp] at hmap
  refine Ideal.pow_right_mono (Ideal.span_le.mpr ?_) N hmap
  rintro _ ⟨i, rfl⟩; exact Ideal.subset_span ⟨e.symm i, by simp [eqv]⟩

/-- For any finite variable set `σ`, `f - (f.truncTotal N : MvPowerSeries σ R)` lies in
`(Ideal.span (Set.range MvPowerSeries.X)) ^ N`. -/
theorem sub_truncTotal_mem_pow_span_range_X {σ R : Type*} [CommRing R] [Finite σ]
    (f : MvPowerSeries σ R) (N : ℕ) :
    f - (f.truncTotal N : MvPowerSeries σ R) ∈
      (Ideal.span (Set.range (X : σ → MvPowerSeries σ R))) ^ N := by
  refine mem_pow_span_range_X_of_coeff_eq_zero fun m hm ↦ ?_
  rw [map_sub, MvPolynomial.coeff_coe, coeff_truncTotal f hm, sub_self]

end TruncTotalPow

section Lifting

/-- A `B`-algebra homomorphism `φ : MvPowerSeries σ B →ₐ[B] R` into a local `B`-algebra `R`
with `[IsLocalHom (algebraMap B R)]` is a local homomorphism as soon as every variable `X i`
maps into `maximalIdeal R`. -/
theorem isLocalHom_algHom_of_X_mem_maximalIdeal {B R : Type*} [CommRing B] [IsLocalRing B]
    [CommRing R] [IsLocalRing R] [Algebra B R] [IsLocalHom (algebraMap B R)]
    {σ : Type*} [Finite σ] (φ : MvPowerSeries σ B →ₐ[B] R)
    (hX : ∀ i, φ (X i) ∈ maximalIdeal R) : IsLocalHom φ.toRingHom := by
  refine ((local_hom_tfae φ.toRingHom).out 3 1 rfl rfl).mp ?_
  rw [maximalIdeal_eq_map_C_sup_span_X B σ, Ideal.map_sup, Ideal.map_map, Ideal.map_span]
  refine sup_le ?_ (Ideal.span_le.mpr ?_)
  · have hcomp : φ.toRingHom.comp (C (σ := σ) (R := B)) = algebraMap B R := RingHom.ext φ.commutes
    rw [hcomp]; exact map_maximalIdeal_le (algebraMap B R)
  · rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩; exact hX i

/-- Uniqueness of `B`-algebra homomorphisms out of `MvPowerSeries σ B` into a Noetherian local
`B`-algebra `R` sending the variables into `maximalIdeal R`, via Krull's intersection theorem. -/
theorem algHom_ext_of_X_mem_maximalIdeal {B R : Type*} [CommRing B] [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] [Algebra B R] {σ : Type*} [Finite σ]
    {φ₁ φ₂ : MvPowerSeries σ B →ₐ[B] R} (h₁ : ∀ i, φ₁ (X i) ∈ maximalIdeal R)
    (hX : ∀ i, φ₁ (X i) = φ₂ (X i)) : φ₁ = φ₂ := by
  ext f
  rw [← sub_eq_zero, ← Ideal.mem_bot,
    ← Ideal.iInf_pow_eq_bot_of_isLocalRing (maximalIdeal R) (maximalIdeal.isMaximal R).ne_top,
    Ideal.mem_iInf]
  intro N
  have hdiff := sub_truncTotal_mem_pow_span_range_X f N
  have hpoly : ∀ p : MvPolynomial σ B,
      φ₁ (p : MvPowerSeries σ B) = φ₂ (p : MvPowerSeries σ B) := fun p ↦ by
    induction p using MvPolynomial.induction_on with
    | C b => rw [MvPolynomial.coe_C, MvPowerSeries.c_eq_algebraMap, φ₁.commutes, φ₂.commutes]
    | add p q hp hq => simp [map_add, hp, hq]
    | mul_X p i hp => simp [map_mul, MvPolynomial.coe_X, hp, hX i]
  have heq : φ₁ f - φ₂ f =
      φ₁ (f - (f.truncTotal N : MvPowerSeries σ B)) -
        φ₂ (f - (f.truncTotal N : MvPowerSeries σ B)) := by
    rw [map_sub, map_sub, hpoly (f.truncTotal N)]; ring
  have hmap₁ : (Ideal.span (Set.range (X : σ → MvPowerSeries σ B))).map φ₁.toRingHom ≤
      maximalIdeal R := by
    rw [Ideal.map_span, Ideal.span_le]; rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩; exact h₁ i
  have hmap₂ : (Ideal.span (Set.range (X : σ → MvPowerSeries σ B))).map φ₂.toRingHom ≤
      maximalIdeal R := by
    rw [Ideal.map_span, Ideal.span_le]; rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    change φ₂ (X i) ∈ maximalIdeal R; rw [← hX i]; exact h₁ i
  rw [heq]; exact sub_mem
    (Ideal.pow_right_mono hmap₁ N (Ideal.map_pow φ₁.toRingHom _ N ▸ Ideal.mem_map_of_mem _ hdiff))
    (Ideal.pow_right_mono hmap₂ N (Ideal.map_pow φ₂.toRingHom _ N ▸ Ideal.mem_map_of_mem _ hdiff))

/-- Complete power-series lifting for arbitrary finite variable types `σ, τ`: if `B` is an
`𝔪_B`-adically complete local ring and `R` is a Noetherian local `B`-algebra, any `B`-algebra
homomorphism `psi : MvPowerSeries τ B →ₐ[B] R` sending every `X i` into `maximalIdeal R` lifts
along a surjective `lam : MvPowerSeries σ B →ₐ[B] R` to a `B`-algebra homomorphism
`xi : MvPowerSeries τ B →ₐ[B] MvPowerSeries σ B` sending every `X i` into the maximal ideal. -/
theorem exists_lift_algHom_of_isAdicComplete_of_finite {B R : Type*} [CommRing B] [IsLocalRing B]
    [IsAdicComplete (maximalIdeal B) B] [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    [Algebra B R] {σ τ : Type*} [Finite σ] [Finite τ]
    (lam : MvPowerSeries σ B →ₐ[B] R) (hlam : Function.Surjective lam)
    (psi : MvPowerSeries τ B →ₐ[B] R) (hpsi : ∀ i, psi (X i) ∈ maximalIdeal R) :
    ∃ xi : MvPowerSeries τ B →ₐ[B] MvPowerSeries σ B,
      lam.comp xi = psi ∧ ∀ i, xi (X i) ∈ maximalIdeal (MvPowerSeries σ B) := by
  let Ps := MvPowerSeries σ B
  have _ : IsLocalHom lam.toRingHom := IsLocalHom.of_surjective lam.toRingHom hlam
  choose x hx_eq using fun i ↦ hlam (psi (X i))
  have hx_mem : ∀ i, x i ∈ maximalIdeal Ps := fun i ↦ by
    rw [← maximalIdeal_comap lam.toRingHom, Ideal.mem_comap]; exact (hx_eq i).symm ▸ hpsi i
  let _ : WithIdeal Ps := ⟨maximalIdeal Ps⟩; let _ : UniformSpace B := ⊥
  have hI : IsAdic (maximalIdeal Ps) := rfl
  obtain ⟨_, _⟩ := hI.isAdicComplete_iff.mp
    (MvPowerSeries.isAdicComplete_maximalIdeal : IsAdicComplete (maximalIdeal Ps) Ps)
  have _ : IsTopologicalRing Ps := hI ▸ (maximalIdeal Ps).nonarchimedean.toIsTopologicalRing
  have _ : IsLinearTopology Ps Ps := hI.isLinearTopology
  have hcont : Continuous (algebraMap B Ps) := continuous_of_discreteTopology
  have hax : HasEval x := hasEval_of_mem hI hx_mem
  let xi : MvPowerSeries τ B →ₐ[B] Ps :=
    { eval₂Hom hcont hax with
      commutes' := fun b ↦ by
        change eval₂Hom hcont hax (C b) = algebraMap B Ps b; rw [coe_eval₂Hom, eval₂_C] }
  have hxi_X : ∀ i, xi (X i) = x i := fun i ↦ by
    change eval₂Hom hcont hax (X i) = x i; rw [coe_eval₂Hom, eval₂_X]
  refine ⟨xi, algHom_ext_of_X_mem_maximalIdeal (fun i ↦ ?_) (fun i ↦ ?_), fun i ↦ ?_⟩
  · change lam (xi (X i)) ∈ maximalIdeal R; rw [hxi_X, hx_eq]; exact hpsi i
  · change lam (xi (X i)) = psi (X i); rw [hxi_X, hx_eq]
  · rw [hxi_X]; exact hx_mem i

/-- Complete power-series lifting for `Fin s` and `Fin t`: if `B` is an `𝔪_B`-adically complete
local ring and `R` is a Noetherian local `B`-algebra, any `B`-algebra homomorphism
`psi : MvPowerSeries (Fin t) B →ₐ[B] R` sending every `X i` into `maximalIdeal R` lifts along a
surjective `lam : MvPowerSeries (Fin s) B →ₐ[B] R` to a `B`-algebra homomorphism
`xi : MvPowerSeries (Fin t) B →ₐ[B] MvPowerSeries (Fin s) B` sending every `X i` into the
maximal ideal. -/
theorem exists_lift_algHom_of_isAdicComplete {B R : Type*} [CommRing B] [IsLocalRing B]
    [IsAdicComplete (maximalIdeal B) B] [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    [Algebra B R] {s t : ℕ}
    (lam : MvPowerSeries (Fin s) B →ₐ[B] R) (hlam : Function.Surjective lam)
    (psi : MvPowerSeries (Fin t) B →ₐ[B] R) (hpsi : ∀ i, psi (X i) ∈ maximalIdeal R) :
    ∃ xi : MvPowerSeries (Fin t) B →ₐ[B] MvPowerSeries (Fin s) B,
      lam.comp xi = psi ∧ ∀ i, xi (X i) ∈ maximalIdeal (MvPowerSeries (Fin s) B) :=
  exists_lift_algHom_of_isAdicComplete_of_finite lam hlam psi hpsi

/-- Corollary of `MvPowerSeries.exists_lift_algHom_of_isAdicComplete` when `psi` is a local
homomorphism: `∀ i, psi (X i) ∈ maximalIdeal R` holds automatically, and the lifted homomorphism
`xi` is also local. -/
theorem exists_lift_algHom_of_isAdicComplete_of_isLocalHom {B R : Type*} [CommRing B]
    [IsLocalRing B] [IsAdicComplete (maximalIdeal B) B] [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] [Algebra B R] {s t : ℕ}
    (lam : MvPowerSeries (Fin s) B →ₐ[B] R) (hlam : Function.Surjective lam)
    (psi : MvPowerSeries (Fin t) B →ₐ[B] R)
    [IsLocalHom (psi : MvPowerSeries (Fin t) B →+* R)] :
    ∃ xi : MvPowerSeries (Fin t) B →ₐ[B] MvPowerSeries (Fin s) B,
      lam.comp xi = psi ∧ (∀ i, xi (X i) ∈ maximalIdeal (MvPowerSeries (Fin s) B)) ∧
        IsLocalHom xi.toRingHom := by
  have hpsi : ∀ i, psi (X i) ∈ maximalIdeal R := fun i ↦
    map_nonunit (psi : MvPowerSeries (Fin t) B →+* R) (X i) (X_mem_maximalIdeal B i)
  obtain ⟨xi, hcomp, hxi⟩ := exists_lift_algHom_of_isAdicComplete lam hlam psi hpsi
  have _ : IsLocalHom (algebraMap B (MvPowerSeries (Fin s) B)) := by
    rw [← c_eq_algebraMap]; exact MvPowerSeries.isLocalHom_C
  exact ⟨xi, hcomp, hxi, isLocalHom_algHom_of_X_mem_maximalIdeal xi hxi⟩

end Lifting

end MvPowerSeries

end Papers.arxiv_0806_2808

end
