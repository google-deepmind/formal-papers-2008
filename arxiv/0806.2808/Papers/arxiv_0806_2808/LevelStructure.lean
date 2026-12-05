module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Tirdad Sharif, "A tight closure approach to a
result of G. Faltings", arXiv:0806.2808 (v1, 2008-06-17), https://arxiv.org/abs/0806.2808.
Original paper copyright (c) 2008 Tirdad Sharif, licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties
(see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.RingTheory.Frobenius.BracketPower.Basic
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Papers.arxiv_0806_2808.Defs
public import Papers.arxiv_0806_2808.PowerSeriesBaseChange

import PaperLib.RingTheory.CohenMacaulay.Equidimensional
import PaperLib.RingTheory.KrullDimension.PowerSeries
import PaperLib.RingTheory.KrullDimension.SystemOfParameters
import PaperLib.RingTheory.RegularLocalRing.PowerSeries
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.RingTheory.LocalRing.ResidueField.Fiber
import Papers.arxiv_0806_2808.MainTheorem
import TauCeti.RingTheory.RegularLocalRing.CohenMacaulay

/-!
# Level $n$-Structures, Faltings–Taylor–Wiles Criterion, and Complete Base Rings

This module formalizes the level $n$-structure machinery and its applications from Section 2 of
Tirdad Sharif, *A tight closure approach to a result of G. Faltings* (`arXiv:0806.2808v1`). All
declarations live under `namespace Papers.«arxiv-0806.2808»`:

1. **Level $n$-structures**: `IsLocalRing.LevelDiagram` (the `O`-algebra morphism data
   `(ψ_n, φ_n, λ_n, projR, projT)`) and `IsLocalRing.IsLevelStructure` (the structural properties
   `(1)`–`(4)`), together with unfolding lemmas and projections.
2. **Automatic maximal-ideal property `(5)`**:
   `IsLocalRing.LevelDiagram.psi_mem_maximalIdeal_map` proves that every `O`-algebra level diagram
   automatically satisfies `ψ_n(x) ∈ 𝔪 R_n` for all `x ∈ 𝔪 = maximalIdeal O` (since `ψ_n` is an
   `O`-algebra homomorphism).
3. **Extended Faltings–Taylor–Wiles isomorphism criterion (Proposition 2.8)**:
   `IsLocalRing.bijective_and_isCompleteIntersectionAlgebra_of_isLevelStructure` proves that if
   `φ : R →ₐ[O] T` admits level $n$-structures for all `n ≥ m ≥ 1`, then `φ` is an isomorphism
   between complete intersection `O`-algebras (without requiring finiteness of the residue field
   `k`, and omitting the redundant condition `(5)`).
4. **Canonical epimorphism normalization (Lemma 2.10)**:
   `IsLocalRing.exists_isLevelStructure_quotient_ker` replaces `R_n` by `O⟦X⟧ ⧸ ker λ_n` so that
   `λ'_n` becomes the canonical quotient epimorphism.
5. **Complete base-ring corollary (Corollary 2.11)**:
   `IsLocalRing.bijective_and_isCompleteIntersectionAlgebra_of_isAdicComplete` proves the same
   conclusion when `(O, 𝔪)` is `𝔪`-adically complete via Lemma 2.10 and
   `MvPowerSeries.exists_lift_algHom_of_isAdicComplete`.

## Main declarations

* `IsLocalRing.LevelDiagram`, `IsLocalRing.IsLevelStructure`,
  `IsLocalRing.isLevelStructure_def`, `IsLocalRing.isLevelStructure_iff`
* `IsLocalRing.LevelDiagram.psi_mem_maximalIdeal_map`
* `IsLocalRing.bijective_and_isCompleteIntersectionAlgebra_of_isLevelStructure`,
  `IsLocalRing.exists_isLevelStructure_quotient_ker`,
  `IsLocalRing.bijective_and_isCompleteIntersectionAlgebra_of_isAdicComplete`

## Source correspondence

* `main.tex` (`arXiv:0806.2808v1`, Section 2):
  - Definition 2.7: `IsLocalRing.LevelDiagram`, `IsLocalRing.IsLevelStructure`,
    `IsLocalRing.isLevelStructure_def`, `IsLocalRing.isLevelStructure_iff`.
  - Property `(5)`: `IsLocalRing.LevelDiagram.psi_mem_maximalIdeal_map`.
  - Proposition 2.8: `IsLocalRing.bijective_and_isCompleteIntersectionAlgebra_of_isLevelStructure`
    (generalizes by omitting the redundant `(5)`).
  - Lemma 2.10: `IsLocalRing.exists_isLevelStructure_quotient_ker`.
  - Corollary 2.11: `IsLocalRing.bijective_and_isCompleteIntersectionAlgebra_of_isAdicComplete`.

## Formalization notes

See `Papers/arxiv-0806.2808/README.md` (`## Formalization Notes`): in Proposition 2.8
(lines 591–593) and Corollary 2.11 (lines 667–670), the lifted power-series homomorphism into
`k⟦X⟧` or `O⟦X⟧` need not be unique when `ker λ_n ≠ ⊥`; only existence is needed and used here.
-/

@[expose] public section

open scoped TensorProduct

universe u v w u₁ u₂

namespace Papers.arxiv_0806_2808

open scoped Papers.arxiv_0806_2808 Papers.arxiv_0806_2808.IsLocalRing
  Papers.arxiv_0806_2808.MvPowerSeries

namespace IsLocalRing

open _root_.IsLocalRing

section LevelDefs

/-- The underlying commutative diagram of `O`-algebra homomorphisms of a level `n`-structure on
`φ : R →ₐ[O] T`: `ψ_n : O⟦Y₁, …, Y_t⟧ →ₐ[O] R_n`, `φ_n : R_n →ₐ[O] T_n`,
`λ_n : O⟦X₁, …, X_t⟧ →ₐ[O] R_n`, and vertical maps `projR : R_n →ₐ[O] R`,
`projT : T_n →ₐ[O] T`. -/
@[ext]
structure LevelDiagram (O : Type u) (R : Type v) (T : Type w) (Rn : Type u₁) (Tn : Type u₂)
    [CommRing O] [CommRing R] [CommRing T] [CommRing Rn] [CommRing Tn]
    [Algebra O R] [Algebra O T] [Algebra O Rn] [Algebra O Tn] (t : ℕ) where
  /-- The `O`-algebra homomorphism `ψ_n : O⟦Y₁, …, Y_t⟧ →ₐ[O] R_n`. -/
  psi : MvPowerSeries (Fin t) O →ₐ[O] Rn
  /-- The `O`-algebra homomorphism `φ_n : R_n →ₐ[O] T_n`. -/
  phiN : Rn →ₐ[O] Tn
  /-- The `O`-algebra homomorphism `λ_n : O⟦X₁, …, X_t⟧ →ₐ[O] R_n`. -/
  lam : MvPowerSeries (Fin t) O →ₐ[O] Rn
  /-- The vertical `O`-algebra homomorphism `R_n →ₐ[O] R`. -/
  projR : Rn →ₐ[O] R
  /-- The vertical `O`-algebra homomorphism `T_n →ₐ[O] T`. -/
  projT : Tn →ₐ[O] T

/-- Predicate asserting that `D : LevelDiagram O R T Rn Tn t` satisfies the diagram and module
conditions of a *level `n`-structure* for `φ : R →ₐ[O] T` in prime characteristic `p`: `n ≥ 1`, `φ`
is surjective, `T` is finite free over `O`, all morphisms in the diagram are local and commute,
`(1)` `λ_n` is surjective, `(2)` `φ_n` is surjective, `(3)` the vertical homomorphisms induce
isomorphisms `R_n ⧸ 𝔮 R_n ≃ R` and `T_n ⧸ 𝔮 T_n ≃ T`, and `(4)` `T_n ⧸ 𝔮^[p^n] T_n` is finite and
free over `O⟦Y⟧ ⧸ 𝔮^[p^n]`, where `𝔮 = (Y₁, …, Y_t)`. -/
def IsLevelStructure (O : Type u) (R : Type v) (T : Type w) (Rn : Type u₁) (Tn : Type u₂)
    [CommRing O] [CommRing R] [Algebra O R] [CommRing T] [Algebra O T]
    [CommRing Rn] [Algebra O Rn] [CommRing Tn] [Algebra O Tn]
    (φ : R →ₐ[O] T) (p t n : ℕ) [Fact p.Prime] [CharP O p]
    (D : LevelDiagram O R T Rn Tn t) : Prop :=
  let 𝔮 : Ideal (MvPowerSeries (Fin t) O) :=
    Ideal.span (Set.range (MvPowerSeries.X : Fin t → MvPowerSeries (Fin t) O))
  let 𝔮n : Ideal (MvPowerSeries (Fin t) O) := 𝔮.frobeniusBracketPow p n
  let ψT : MvPowerSeries (Fin t) O →ₐ[O] Tn := D.phiN.comp D.psi
  let _ : Algebra (MvPowerSeries (Fin t) O ⧸ 𝔮n)
      (Tn ⧸ 𝔮n.map ψT.toRingHom) :=
    (Ideal.quotientMapₐ (𝔮n.map ψT.toRingHom) ψT Ideal.le_comap_map).toRingHom.toAlgebra
  1 ≤ n ∧
    Function.Surjective φ ∧
    Module.Finite O T ∧
    Module.Free O T ∧
    IsLocalHom (D.psi : MvPowerSeries (Fin t) O →+* Rn) ∧
    IsLocalHom (D.phiN : Rn →+* Tn) ∧
    IsLocalHom (D.lam : MvPowerSeries (Fin t) O →+* Rn) ∧
    IsLocalHom (D.projR : Rn →+* R) ∧
    IsLocalHom (D.projT : Tn →+* T) ∧
    IsLocalHom (φ : R →+* T) ∧
    φ.comp D.projR = D.projT.comp D.phiN ∧
    Function.Surjective D.lam ∧
    Function.Surjective D.phiN ∧
    (Function.Surjective D.projR ∧
      RingHom.ker (D.projR : Rn →+* R) = 𝔮.map (D.psi : MvPowerSeries (Fin t) O →+* Rn)) ∧
    (Function.Surjective D.projT ∧
      RingHom.ker (D.projT : Tn →+* T) = 𝔮.map (ψT : MvPowerSeries (Fin t) O →+* Tn)) ∧
    Module.Free (MvPowerSeries (Fin t) O ⧸ 𝔮n) (Tn ⧸ 𝔮n.map ψT.toRingHom) ∧
    Module.Finite (MvPowerSeries (Fin t) O ⧸ 𝔮n) (Tn ⧸ 𝔮n.map ψT.toRingHom)

/-- Definitional unfolding of `IsLocalRing.IsLevelStructure`. -/
theorem isLevelStructure_def (O : Type u) (R : Type v) (T : Type w) (Rn : Type u₁) (Tn : Type u₂)
    [CommRing O] [CommRing R] [Algebra O R] [CommRing T] [Algebra O T]
    [CommRing Rn] [Algebra O Rn] [CommRing Tn] [Algebra O Tn]
    (φ : R →ₐ[O] T) (p t n : ℕ) [Fact p.Prime] [CharP O p]
    (D : LevelDiagram O R T Rn Tn t) :
    IsLevelStructure O R T Rn Tn φ p t n D =
      (let 𝔮 : Ideal (MvPowerSeries (Fin t) O) :=
        Ideal.span (Set.range (MvPowerSeries.X : Fin t → MvPowerSeries (Fin t) O))
      let 𝔮n : Ideal (MvPowerSeries (Fin t) O) := 𝔮.frobeniusBracketPow p n
      let ψT : MvPowerSeries (Fin t) O →ₐ[O] Tn := D.phiN.comp D.psi
      let _ : Algebra (MvPowerSeries (Fin t) O ⧸ 𝔮n) (Tn ⧸ 𝔮n.map ψT.toRingHom) :=
        (Ideal.quotientMapₐ (𝔮n.map ψT.toRingHom) ψT Ideal.le_comap_map).toRingHom.toAlgebra
      1 ≤ n ∧ Function.Surjective φ ∧ Module.Finite O T ∧ Module.Free O T ∧
        IsLocalHom (D.psi : MvPowerSeries (Fin t) O →+* Rn) ∧
        IsLocalHom (D.phiN : Rn →+* Tn) ∧
        IsLocalHom (D.lam : MvPowerSeries (Fin t) O →+* Rn) ∧
        IsLocalHom (D.projR : Rn →+* R) ∧
        IsLocalHom (D.projT : Tn →+* T) ∧
        IsLocalHom (φ : R →+* T) ∧
        φ.comp D.projR = D.projT.comp D.phiN ∧
        Function.Surjective D.lam ∧
        Function.Surjective D.phiN ∧
        (Function.Surjective D.projR ∧
          RingHom.ker (D.projR : Rn →+* R) = 𝔮.map (D.psi : MvPowerSeries (Fin t) O →+* Rn)) ∧
        (Function.Surjective D.projT ∧
          RingHom.ker (D.projT : Tn →+* T) = 𝔮.map (ψT : MvPowerSeries (Fin t) O →+* Tn)) ∧
        Module.Free (MvPowerSeries (Fin t) O ⧸ 𝔮n) (Tn ⧸ 𝔮n.map ψT.toRingHom) ∧
        Module.Finite (MvPowerSeries (Fin t) O ⧸ 𝔮n) (Tn ⧸ 𝔮n.map ψT.toRingHom)) := rfl

/-- Characterization of `IsLocalRing.IsLevelStructure`. -/
@[grind =]
theorem isLevelStructure_iff (O : Type u) (R : Type v) (T : Type w) (Rn : Type u₁) (Tn : Type u₂)
    [CommRing O] [CommRing R] [Algebra O R] [CommRing T] [Algebra O T]
    [CommRing Rn] [Algebra O Rn] [CommRing Tn] [Algebra O Tn]
    (φ : R →ₐ[O] T) (p t n : ℕ) [Fact p.Prime] [CharP O p]
    (D : LevelDiagram O R T Rn Tn t) :
    IsLevelStructure O R T Rn Tn φ p t n D ↔
      (let 𝔮 : Ideal (MvPowerSeries (Fin t) O) :=
        Ideal.span (Set.range (MvPowerSeries.X : Fin t → MvPowerSeries (Fin t) O))
      let 𝔮n : Ideal (MvPowerSeries (Fin t) O) := 𝔮.frobeniusBracketPow p n
      let ψT : MvPowerSeries (Fin t) O →ₐ[O] Tn := D.phiN.comp D.psi
      let _ : Algebra (MvPowerSeries (Fin t) O ⧸ 𝔮n) (Tn ⧸ 𝔮n.map ψT.toRingHom) :=
        (Ideal.quotientMapₐ (𝔮n.map ψT.toRingHom) ψT Ideal.le_comap_map).toRingHom.toAlgebra
      1 ≤ n ∧ Function.Surjective φ ∧ Module.Finite O T ∧ Module.Free O T ∧
        IsLocalHom (D.psi : MvPowerSeries (Fin t) O →+* Rn) ∧
        IsLocalHom (D.phiN : Rn →+* Tn) ∧
        IsLocalHom (D.lam : MvPowerSeries (Fin t) O →+* Rn) ∧
        IsLocalHom (D.projR : Rn →+* R) ∧
        IsLocalHom (D.projT : Tn →+* T) ∧
        IsLocalHom (φ : R →+* T) ∧
        φ.comp D.projR = D.projT.comp D.phiN ∧
        Function.Surjective D.lam ∧
        Function.Surjective D.phiN ∧
        (Function.Surjective D.projR ∧
          RingHom.ker (D.projR : Rn →+* R) = 𝔮.map (D.psi : MvPowerSeries (Fin t) O →+* Rn)) ∧
        (Function.Surjective D.projT ∧
          RingHom.ker (D.projT : Tn →+* T) = 𝔮.map (ψT : MvPowerSeries (Fin t) O →+* Tn)) ∧
        Module.Free (MvPowerSeries (Fin t) O ⧸ 𝔮n) (Tn ⧸ 𝔮n.map ψT.toRingHom) ∧
        Module.Finite (MvPowerSeries (Fin t) O ⧸ 𝔮n) (Tn ⧸ 𝔮n.map ψT.toRingHom)) := Iff.rfl

/-- Every `O`-algebra level diagram automatically satisfies property `(5)`: for each
`x ∈ maximalIdeal O`, `D.psi (MvPowerSeries.C x) ∈ (maximalIdeal O).map (algebraMap O Rn)`,
since `D.psi` is an `O`-algebra homomorphism. -/
theorem LevelDiagram.psi_mem_maximalIdeal_map
    {O : Type u} {R : Type v} {T : Type w} {Rn : Type u₁} {Tn : Type u₂}
    [CommRing O] [IsLocalRing O] [CommRing R] [CommRing T] [CommRing Rn] [CommRing Tn]
    [Algebra O R] [Algebra O T] [Algebra O Rn] [Algebra O Tn] {t : ℕ}
    (D : LevelDiagram O R T Rn Tn t) {x : O} (hx : x ∈ maximalIdeal O) :
    D.psi (MvPowerSeries.C x) ∈ (maximalIdeal O).map (algebraMap O Rn) := by
  rw [MvPowerSeries.c_eq_algebraMap, D.psi.commutes]
  exact Ideal.mem_map_of_mem (algebraMap O Rn) hx

end LevelDefs

section CoreHelpers

private noncomputable def projRQuotEquiv {O : Type u} {R : Type v} {Rn : Type u₁}
    [CommRing O] [CommRing R] [CommRing Rn] [Algebra O R] [Algebra O Rn]
    {t : ℕ} (ψ : MvPowerSeries (Fin t) O →ₐ[O] Rn) (projR : Rn →ₐ[O] R)
    (hsurj : Function.Surjective projR)
    (hker : RingHom.ker (projR : Rn →+* R) =
      (Ideal.span (Set.range (MvPowerSeries.X : Fin t → MvPowerSeries (Fin t) O))).map
        (ψ : MvPowerSeries (Fin t) O →+* Rn)) :
    (Rn ⧸ (Ideal.span (Set.range (MvPowerSeries.X : Fin t → MvPowerSeries (Fin t) O))).map
      (ψ : MvPowerSeries (Fin t) O →+* Rn)) ≃ₐ[O] R :=
  (Ideal.quotientEquivAlgOfEq O hker.symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective hsurj)

private lemma projRQuotEquiv_mk {O : Type u} {R : Type v} {Rn : Type u₁}
    [CommRing O] [CommRing R] [CommRing Rn] [Algebra O R] [Algebra O Rn]
    {t : ℕ} (ψ : MvPowerSeries (Fin t) O →ₐ[O] Rn) (projR : Rn →ₐ[O] R)
    (hsurj : Function.Surjective projR)
    (hker : RingHom.ker (projR : Rn →+* R) =
      (Ideal.span (Set.range (MvPowerSeries.X : Fin t → MvPowerSeries (Fin t) O))).map
        (ψ : MvPowerSeries (Fin t) O →+* Rn)) (x : Rn) :
    projRQuotEquiv ψ projR hsurj hker (Ideal.Quotient.mk _ x) = projR x :=
  rfl

private lemma isIso_of_bijective_residue_tensor {O : Type u} {R : Type v} {T : Type w}
    [CommRing O] [IsLocalRing O] [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    [Algebra O R] [IsLocalHom (algebraMap O R)]
    [CommRing T] [Algebra O T] [Module.Free O T]
    (φ : R →ₐ[O] T) (hφ_surj : Function.Surjective φ)
    (hφ_res : Function.Bijective
      (Algebra.TensorProduct.map (AlgHom.id (ResidueField O) (ResidueField O)) φ)) :
    Function.Bijective φ := by
  refine ⟨(injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_, hφ_surj⟩
  let k := ResidueField O
  let K : Ideal R := RingHom.ker (φ : R →+* T)
  have hK_le_mR : K.restrictScalars O ≤ (maximalIdeal O) • (⊤ : Submodule O R) := by
    intro r hr
    let qR := Algebra.TensorProduct.quotMaximalIdealMapEquivQuotTensorResidueField (O := O) R
    have hqR_zero : qR (Ideal.Quotient.mk ((maximalIdeal O).map (algebraMap O R)) r) =
        1 ⊗ₜ[O] r :=
      Algebra.TensorProduct.quotMaximalIdealMapEquivQuotTensorResidueField_mk R r
    have hmap_zero : Algebra.TensorProduct.map (AlgHom.id k k) φ (1 ⊗ₜ[O] r) = 0 := by
      simp only [Algebra.TensorProduct.map_tmul, map_one]
      have hφr : φ r = 0 := hr
      rw [hφr, TensorProduct.tmul_zero]
    have h0_eq : 1 ⊗ₜ[O] r = (0 : k ⊗[O] R) :=
      hφ_res.1 (hmap_zero.trans (map_zero _).symm)
    have hr_mem : Ideal.Quotient.mk ((maximalIdeal O).map (algebraMap O R)) r = 0 :=
      qR.injective (hqR_zero.trans (h0_eq.trans (map_zero qR).symm))
    rw [Ideal.Quotient.eq_zero_iff_mem] at hr_mem
    rwa [← Submodule.restrictScalars_mem O, ← Ideal.smul_top_eq_map] at hr_mem
  have _ : Module.Projective O T := inferInstance
  obtain ⟨s, hs⟩ := Module.projective_lifting_property φ.toLinearMap LinearMap.id hφ_surj
  have hs_sec : ∀ t : T, φ (s t) = t := fun t ↦ congrArg (fun f : T →ₗ[O] T ↦ f t) hs
  have hK_le_smul : K.restrictScalars O ≤ (maximalIdeal O) • K.restrictScalars O := by
    intro r hr
    have hr_mR := hK_le_mR hr
    let p : R →ₗ[O] R := LinearMap.id - s.comp φ.toLinearMap
    have hp_mem : ∀ z : R, p z ∈ K.restrictScalars O := fun z ↦ by
      change φ (z - s (φ z)) = 0
      rw [map_sub, hs_sec, sub_self]
    have hpr : p r = r := by
      change r - s (φ r) = r
      rw [show φ r = 0 from hr, map_zero, sub_zero]
    rw [← hpr]
    have himg : p r ∈ Submodule.map p ((maximalIdeal O) • (⊤ : Submodule O R)) :=
      Submodule.mem_map_of_mem hr_mR
    rw [Submodule.map_smul''] at himg
    refine Submodule.smul_mono le_rfl (fun y hy ↦ ?_) himg
    obtain ⟨z, _, hzx⟩ := Submodule.mem_map.mp hy
    rw [← hzx]
    exact hp_mem z
  let KR : Submodule R R := K
  have hK_le_maxR : KR ≤ maximalIdeal R • KR := by
    intro r hr
    have h1 := hK_le_smul hr
    refine Submodule.smul_induction_on' h1 (fun o ho y hy ↦ ?_)
      (fun a b _ _ ha hb ↦ (maximalIdeal R • KR).add_mem ha hb)
    have hsmul_eq : o • y = (algebraMap O R o) • y := by
      rw [Algebra.smul_def, smul_eq_mul]
    rw [hsmul_eq]
    have hyK : y ∈ KR := hy
    exact Submodule.smul_mem_smul
      (map_maximalIdeal_le (algebraMap O R) (Ideal.mem_map_of_mem _ ho)) hyK
  have hK_bot : KR = ⊥ :=
    Submodule.eq_bot_of_le_smul_of_le_jacobson (maximalIdeal R) KR
      (IsNoetherian.noetherian KR) hK_le_maxR (ringJacobson_eq_maximalIdeal R).ge
  have hxK : x ∈ KR := hx
  rw [hK_bot, Submodule.mem_bot] at hxK
  exact hxK

private lemma surjective_lTensor_residue {O : Type u} {M N : Type*} [CommRing O] [IsLocalRing O]
    [CommRing M] [CommRing N] [Algebra O M] [Algebra O N] {f : M →ₐ[O] N}
    (hf : Function.Surjective f) :
    Function.Surjective
      (Algebra.TensorProduct.map (AlgHom.id (ResidueField O) (ResidueField O)) f) :=
  fun y ↦ by
    obtain ⟨m, rfl⟩ := Algebra.TensorProduct.includeRight_surjective N residue_surjective y
    obtain ⟨x, rfl⟩ := hf m
    exact ⟨1 ⊗ₜ[O] x, by simp⟩

private lemma finite_residueField_tensor_of_free_finite {O T : Type*} [CommRing O] [IsLocalRing O]
    [CommRing T] [Algebra O T] [Module.Free O T] [Module.Finite O T] :
    Module.Finite (ResidueField O) (ResidueField O ⊗[O] T) := by
  classical
  let k := ResidueField O
  let b := Module.Free.chooseBasis O T
  have _ : Fintype (Module.Free.ChooseBasisIndex O T) :=
    @Fintype.ofFinite _ (Module.Finite.finite_basis b)
  let gen : Module.Free.ChooseBasisIndex O T → (k ⊗[O] T) := fun i ↦ (1 : k) ⊗ₜ[O] b i
  have hmem : ∀ x : k ⊗[O] T, x ∈ Submodule.span k (Set.range gen) := by
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul r t =>
      have ht : t = ∑ i, b.repr t i • b i := (b.sum_repr t).symm
      rw [ht, TensorProduct.tmul_sum]
      refine Submodule.sum_mem _ fun i _ ↦ ?_
      have hsm : r ⊗ₜ[O] (b.repr t i • b i) = (r * residue O (b.repr t i)) • gen i := by
        dsimp only [gen]
        rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def, mul_comm,
          ResidueField.algebraMap_eq, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [hsm]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    | add x y hx hy => exact Submodule.add_mem _ hx hy
  have htop : Submodule.span k (Set.range gen) = ⊤ := eq_top_iff.mpr fun x _ ↦ hmem x
  refine Module.finite_def.mpr ⟨Finset.univ.image gen, ?_⟩
  simpa [Finset.coe_image, Finset.coe_univ, Set.image_univ] using htop

private lemma length_quotient_le_baseChange_aux
    {O : Type u} {Tn : Type u₂} [CommRing O] [IsLocalRing O] [IsNoetherianRing O]
    [CommRing Tn] [IsLocalRing Tn] [Algebra O Tn] [IsLocalHom (algebraMap O Tn)]
    {t : ℕ} (ψT : MvPowerSeries (Fin t) O →ₐ[O] Tn)
    [IsLocalHom (ψT : MvPowerSeries (Fin t) O →+* Tn)]
    (InO : Ideal (MvPowerSeries (Fin t) O))
    (hInO_le : InO ≤ maximalIdeal (MvPowerSeries (Fin t) O))
    (hIk : InO.map (MvPowerSeries.map (residue O)) ≠ ⊤)
    (hfree : let _ : Algebra (MvPowerSeries (Fin t) O ⧸ InO) (Tn ⧸ InO.map ψT.toRingHom) :=
        (Ideal.quotientMapₐ (InO.map ψT.toRingHom) ψT Ideal.le_comap_map).toRingHom.toAlgebra
      Module.Free (MvPowerSeries (Fin t) O ⧸ InO) (Tn ⧸ InO.map ψT.toRingHom))
    (hfin : let _ : Algebra (MvPowerSeries (Fin t) O ⧸ InO) (Tn ⧸ InO.map ψT.toRingHom) :=
        (Ideal.quotientMapₐ (InO.map ψT.toRingHom) ψT Ideal.le_comap_map).toRingHom.toAlgebra
      Module.Finite (MvPowerSeries (Fin t) O ⧸ InO) (Tn ⧸ InO.map ψT.toRingHom)) :
    let k := ResidueField O
    let Ak := MvPowerSeries (Fin t) k
    let B := k ⊗[O] Tn
    let ψk := MvPowerSeries.mapResidueFieldTensor ψT
    let Ik : Ideal Ak := InO.map (MvPowerSeries.map (residue O))
    let _ : Algebra Ak (B ⧸ Ik.map ψk.toRingHom) :=
      ((Ideal.Quotient.mk (Ik.map ψk.toRingHom)).comp ψk.toRingHom).toAlgebra
    Module.length Ak (Ak ⧸ Ik) ≤ Module.length Ak (B ⧸ Ik.map ψk.toRingHom) := by
  let _ : Algebra (MvPowerSeries (Fin t) O ⧸ InO) (Tn ⧸ InO.map ψT.toRingHom) :=
    (Ideal.quotientMapₐ (InO.map ψT.toRingHom) ψT Ideal.le_comap_map).toRingHom.toAlgebra
  have hmap_le : InO.map (ψT : MvPowerSeries (Fin t) O →+* Tn) ≤ maximalIdeal Tn :=
    (Ideal.map_mono hInO_le).trans (map_maximalIdeal_le (ψT : MvPowerSeries (Fin t) O →+* Tn))
  have _ : Nontrivial (Tn ⧸ InO.map ψT.toRingHom) :=
    Ideal.Quotient.nontrivial_iff.mpr
      (ne_top_of_le_ne_top (maximalIdeal.isMaximal Tn).ne_top hmap_le)
  exact MvPowerSeries.length_quotient_le_quotient_residueFieldTensor ψT InO (fun _ ↦ rfl) hIk

private lemma isCompleteIntersection_of_levelStructure_of_lift
    {O : Type u} {R : Type v} {T : Type w} {Rn : Type u₁} {Tn : Type u₂}
    [CommRing O] [IsLocalRing O] [IsNoetherianRing O]
    [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [Algebra O R] [IsLocalHom (algebraMap O R)]
    [CommRing T] [Algebra O T]
    [CommRing Rn] [Algebra O Rn]
    [CommRing Tn] [IsLocalRing Tn] [Algebra O Tn] [IsLocalHom (algebraMap O Tn)]
    {φ : R →ₐ[O] T} {p t n : ℕ} [hp : Fact p.Prime] [CharP O p]
    {D : LevelDiagram O R T Rn Tn t} (hD : IsLevelStructure O R T Rn Tn φ p t n D)
    (ηk : MvPowerSeries (Fin t) (ResidueField O) →ₐ[ResidueField O]
      MvPowerSeries (Fin t) (ResidueField O))
    (hηk_loc : IsLocalHom (ηk : MvPowerSeries (Fin t) (ResidueField O) →+*
      MvPowerSeries (Fin t) (ResidueField O)))
    (hηk_lift : (MvPowerSeries.mapResidueFieldTensor D.lam).comp ηk =
      MvPowerSeries.mapResidueFieldTensor D.psi)
    (hq_bound : ((Module.length (ResidueField O) (ResidueField O ⊗[O] T)).toNat) ^ t * t ^ (t - 1) <
      p ^ n) :
    Function.Bijective φ ∧
      IsCompleteIntersectionAlgebra O R ∧
      IsCompleteIntersectionAlgebra O T := by
  let k := ResidueField O
  let Ak := MvPowerSeries (Fin t) k
  let Qk := MvPowerSeries (Fin t) k
  let B := k ⊗[O] Tn
  have hD' := (isLevelStructure_iff O R T Rn Tn φ p t n D).mp hD
  obtain ⟨_, hφ_surj, hT_fin, hT_free, _, _, _, _, _, _, hcomm, hlam_surj, hphiN_surj,
    ⟨hprojR_surj, hker_projR⟩, ⟨hprojT_surj, hker_projT⟩, hfree_quot, hfin_quot⟩ := hD'
  let 𝔮O : Ideal (MvPowerSeries (Fin t) O) :=
    Ideal.span (Set.range (MvPowerSeries.X : Fin t → MvPowerSeries (Fin t) O))
  let 𝔮k : Ideal Ak := Ideal.span (Set.range (MvPowerSeries.X : Fin t → Ak))
  have h𝔮k_map : 𝔮k = 𝔮O.map (MvPowerSeries.map (residue O)) :=
    (MvPowerSeries.map_span_range_X (residue O)).symm
  let lamk : Qk →ₐ[k] (k ⊗[O] Rn) := MvPowerSeries.mapResidueFieldTensor D.lam
  let psik : Ak →ₐ[k] (k ⊗[O] Rn) := MvPowerSeries.mapResidueFieldTensor D.psi
  let φnk : (k ⊗[O] Rn) →ₐ[k] B :=
    Algebra.TensorProduct.map (AlgHom.id k k) D.phiN
  let θk : Qk →ₐ[k] B := φnk.comp lamk
  let δk : Ak →+* B := (θk : Qk →+* B).comp (ηk : Ak →+* Qk)
  have hlamk_surj : Function.Surjective lamk :=
    MvPowerSeries.mapResidueFieldTensor_surjective hlam_surj
  have hφnk_surj : Function.Surjective φnk := surjective_lTensor_residue hphiN_surj
  have hθk_surj : Function.Surjective θk := hφnk_surj.comp hlamk_surj
  have _ : IsLocalHom (θk : Qk →+* B) := IsLocalHom.of_surjective _ hθk_surj
  have _ : IsLocalHom δk := RingHom.isLocalHom_comp _ _
  have _ : CharP k p := charP_residueField_of_prime O p hp.out
  have _ : CharP Ak p := MvPowerSeries.instCharP p
  have _ : IsRegularLocalRing Ak := MvPowerSeries.isRegularLocalRing_of_field k (Fin t)
  have _ : IsRegularRing Ak := TauCeti.isRegularRing_of_isRegularLocalRing
  have hdim_Ak : ringKrullDim Ak = (t : WithBot ℕ∞) := MvPowerSeries.ringKrullDim_fin_of_field k t
  have hmax_Ak : maximalIdeal Ak = 𝔮k := by
    rw [MvPowerSeries.maximalIdeal_eq_map_C_sup_span_X k (Fin t), maximalIdeal_eq_bot,
      Ideal.map_bot, bot_sup_eq]
  have hsop_k : IsSystemOfParameters Ak (MvPowerSeries.X : Fin t → Ak) := by
    rw [isSystemOfParameters_iff]
    refine ⟨inferInstance, ?_, hdim_Ak.symm⟩
    rw [show Ideal.span (Set.range (MvPowerSeries.X : Fin t → Ak)) = 𝔮k from rfl, ← hmax_Ak]
    exact (maximalIdeal.isMaximal Ak).isPrime.radical
  have htc_𝔮k : 𝔮k.tightClosure p = 𝔮k :=
    (Ideal.isTightlyClosed_def 𝔮k p).mp (IsRegularRing.isTightlyClosed p 𝔮k)
  have htc_br : (𝔮k.frobeniusBracketPow p n).IsTightlyClosed p :=
    IsRegularRing.isTightlyClosed p _
  let ψT : MvPowerSeries (Fin t) O →ₐ[O] Tn := D.phiN.comp D.psi
  have hcomp_θk : θk.comp ηk = MvPowerSeries.mapResidueFieldTensor ψT := by
    change φnk.comp (lamk.comp ηk) = _
    rw [hηk_lift]
    apply AlgHom.ext; intro f
    obtain ⟨g, rfl⟩ : ∃ g : MvPowerSeries (Fin t) O, MvPowerSeries.map (residue O) g = f :=
      ⟨fun d ↦ Quotient.out (MvPowerSeries.coeff d f : k),
        MvPowerSeries.ext fun d ↦ Ideal.Quotient.mk_out _⟩
    change φnk (psik (MvPowerSeries.map (residue O) g)) =
      MvPowerSeries.mapResidueFieldTensor ψT (MvPowerSeries.map (residue O) g)
    rw [MvPowerSeries.mapResidueFieldTensor_map, MvPowerSeries.mapResidueFieldTensor_map]
    change Algebra.TensorProduct.map (AlgHom.id k k) D.phiN (1 ⊗ₜ[O] D.psi g) = _
    simp [ψT, AlgHom.comp_apply]
  have hδk_eq : δk = (MvPowerSeries.mapResidueFieldTensor ψT : Ak →+* B) := by
    ext f
    change θk (ηk f) = MvPowerSeries.mapResidueFieldTensor ψT f
    exact congrArg (fun g : Ak →ₐ[k] B ↦ g f) hcomp_θk
  have _ : IsNoetherianRing T := isNoetherianRing_of_surjective R T φ.toRingHom hφ_surj
  have _ : IsNoetherianRing (k ⊗[O] T) := instIsNoetherianRingResidueFieldTensor
  have _ : Module.Finite k (k ⊗[O] T) := finite_residueField_tensor_of_free_finite
  have hfinlen_kT : IsFiniteLength k (k ⊗[O] T) :=
    isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨inferInstance, inferInstance⟩
  have hlen_kT_ne_top : Module.length k (k ⊗[O] T) ≠ ⊤ :=
    Module.length_ne_top_iff.mpr hfinlen_kT
  let d := (Module.length k (k ⊗[O] T)).toNat
  have hd_eq_kT : Module.length k (k ⊗[O] T) = (d : ℕ∞) := (ENat.natCast_toNat hlen_kT_ne_top).symm
  let eBT1 : (B ⧸ 𝔮k.map δk) ≃ₐ[k]
      (k ⊗[O] (Tn ⧸ 𝔮O.map (ψT : MvPowerSeries (Fin t) O →+* Tn))) :=
    (Ideal.quotientEquivAlgOfEq k (by rw [hδk_eq, h𝔮k_map])).trans
      (MvPowerSeries.quotientMapResidueFieldTensorEquiv ψT 𝔮O).symm
  let eTnT : (Tn ⧸ 𝔮O.map (ψT : MvPowerSeries (Fin t) O →+* Tn)) ≃ₐ[O] T :=
    projRQuotEquiv ψT D.projT hprojT_surj hker_projT
  let eBT : (B ⧸ 𝔮k.map δk) ≃ₗ[k] (k ⊗[O] T) :=
    eBT1.toLinearEquiv.trans
      (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl k k) eTnT.toLinearEquiv)
  have halg_kB : algebraMap k B = (θk : Qk →+* B).comp (MvPowerSeries.C : k →+* Qk) := by
    ext r
    change algebraMap k B r = θk (algebraMap k Qk r)
    exact (θk.commutes r).symm
  have _ : IsLocalHom (algebraMap k B) := by
    rw [halg_kB]
    exact RingHom.isLocalHom_comp _ _
  have hres_kB : Function.Bijective (ResidueField.map (algebraMap k B)) := by
    have hmap_eq : (ResidueField.map (θk : Qk →+* B)).comp
        (ResidueField.map (MvPowerSeries.C : k →+* Qk)) =
        ResidueField.map (algebraMap k B) := by
      rw [← ResidueField.map_comp]
      congr 1
      exact halg_kB.symm
    rw [← hmap_eq]
    exact (ResidueField.map_bijective_of_surjective _ hθk_surj).comp
      (ResidueField.map_C_bijective k (Fin t))
  have hd_B : Module.length B (B ⧸ (𝔮k.tightClosure p).map δk) = d := by
    rw [htc_𝔮k, ← length_restrictScalars_eq hres_kB, eBT.length_eq, hd_eq_kT]
  let InO : Ideal (MvPowerSeries (Fin t) O) := 𝔮O.frobeniusBracketPow p n
  let InK : Ideal Ak := InO.map (MvPowerSeries.map (residue O))
  have hInK_eq : InK = 𝔮k.frobeniusBracketPow p n := by
    dsimp only [InK, InO]
    rw [h𝔮k_map, Ideal.frobeniusBracketPow_def, Ideal.frobeniusBracketPow_def, Ideal.map_map,
      Ideal.map_map, RingHom.iterateFrobenius_comm]
  have hInK_ne_top : InK ≠ ⊤ := by
    rw [hInK_eq]
    exact ne_top_of_le_ne_top (maximalIdeal.isMaximal Ak).ne_top
      (hmax_Ak ▸ 𝔮k.frobeniusBracketPow_le_self p n)
  have hlen_AB : Module.length Ak (Ak ⧸ 𝔮k.frobeniusBracketPow p n) ≤
      Module.length B (B ⧸ (𝔮k.frobeniusBracketPow p n).map δk) := by
    have _ : IsLocalHom (ψT : MvPowerSeries (Fin t) O →+* Tn) := by
      have heq : (ψT : MvPowerSeries (Fin t) O →+* Tn) =
          (D.phiN : Rn →+* Tn).comp (D.psi : MvPowerSeries (Fin t) O →+* Rn) := rfl
      rw [heq]
      exact RingHom.isLocalHom_comp _ _
    have h𝔮O_le_m : 𝔮O ≤ maximalIdeal (MvPowerSeries (Fin t) O) :=
      Ideal.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact MvPowerSeries.X_mem_maximalIdeal O i)
    have hInO_le_m : InO ≤ maximalIdeal (MvPowerSeries (Fin t) O) :=
      (𝔮O.frobeniusBracketPow_le_self p n).trans h𝔮O_le_m
    have hraw := length_quotient_le_baseChange_aux ψT InO hInO_le_m hInK_ne_top hfree_quot hfin_quot
    dsimp only at hraw
    let _ : Algebra Ak (B ⧸ InK.map (MvPowerSeries.mapResidueFieldTensor ψT : Ak →+* B)) :=
      ((Ideal.Quotient.mk _).comp
        (MvPowerSeries.mapResidueFieldTensor ψT : Ak →+* B)).toAlgebra
    have heq_B_id : InK.map (MvPowerSeries.mapResidueFieldTensor ψT : Ak →+* B) =
        (𝔮k.frobeniusBracketPow p n).map δk := by
      rw [hInK_eq, hδk_eq]
    let _ : Module Ak (B ⧸ (𝔮k.frobeniusBracketPow p n).map δk) :=
      Module.compHom _ δk
    let eAk_quot : (Ak ⧸ InK) ≃ₗ[Ak] (Ak ⧸ 𝔮k.frobeniusBracketPow p n) :=
      (Ideal.quotientEquivAlgOfEq Ak hInK_eq).toLinearEquiv
    let eB_ring := Ideal.quotEquivOfEq heq_B_id
    let eB_quot :
        (B ⧸ InK.map (MvPowerSeries.mapResidueFieldTensor ψT : Ak →+* B)) ≃ₗ[Ak]
          (B ⧸ (𝔮k.frobeniusBracketPow p n).map δk) :=
      { eB_ring with
        map_smul' := fun a x ↦ by
          obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
          change Ideal.Quotient.mk _ (MvPowerSeries.mapResidueFieldTensor ψT a * b) =
            Ideal.Quotient.mk _ (δk a * b)
          rw [hδk_eq]
          rfl }
    have hres_comp : Function.Bijective (ResidueField.map δk) := by
      dsimp only [δk]
      rw [ResidueField.map_comp]
      exact (ResidueField.map_bijective_of_surjective _ hθk_surj).comp
        (ResidueField.map_bijective_mvPowerSeries_algHom ηk)
    have hlen_B_comp :
        @Module.length Ak (B ⧸ (𝔮k.frobeniusBracketPow p n).map δk)
            _ _ (Module.compHom _ δk) =
          Module.length B (B ⧸ (𝔮k.frobeniusBracketPow p n).map δk) :=
      length_compHom_eq δk hres_comp
    rw [← eAk_quot.length_eq, ← hlen_B_comp, ← eB_quot.length_eq]
    exact hraw
  have hequi : Ring.IsEquidimensional Ak := Ring.isEquidimensional_of_isDomain Ak
  have hcm : ∃ (C : Type u) (_ : CommRing C) (_ : TauCeti.Ring.IsCohenMacaulay C)
      (π : C →+* Ak), Function.Surjective π :=
    ⟨Ak, inferInstance, TauCeti.Ring.isCohenMacaulay_iff_of_isLocalRing.mpr
        TauCeti.IsRegularLocalRing.isCohenMacaulay,
      RingHom.id Ak, Function.surjective_id⟩
  obtain ⟨hπ_bij, _, ⟨hloc_B, hCI_B⟩⟩ :=
    isCompleteIntersection_of_tightClosure_of_isEquidimensional p 𝔮k
      ⟨MvPowerSeries.X, hsop_k, rfl⟩ (ηk : Ak →+* Qk) (θk : Qk →+* B) hdim_Ak hθk_surj
      hd_B hq_bound hlen_AB htc_br hequi hcm
  have hπ_bij' : Function.Bijective (canonicalQuotientHom (ηk : Ak →+* Qk) (θk : Qk →+* B) 𝔮k) := by
    rwa [htc_𝔮k] at hπ_bij
  have hCI_B' : ∃ (_ : IsLocalRing (B ⧸ 𝔮k.map δk)), IsCompleteIntersection (B ⧸ 𝔮k.map δk) := by
    change ∃ (_ : IsLocalRing (B ⧸ 𝔮k.map ((θk : Qk →+* B).comp (ηk : Ak →+* Qk)))),
      IsCompleteIntersection (B ⧸ 𝔮k.map ((θk : Qk →+* B).comp (ηk : Ak →+* Qk)))
    rw [← htc_𝔮k]
    exact ⟨hloc_B, hCI_B⟩
  obtain ⟨hloc_B', hCI_B''⟩ := hCI_B'
  let βk : (Qk ⧸ 𝔮k.map (ηk : Ak →+* Qk)) →+*
      ((k ⊗[O] Rn) ⧸ 𝔮k.map (psik : Ak →+* k ⊗[O] Rn)) :=
    Ideal.quotientMap (𝔮k.map (psik : Ak →+* k ⊗[O] Rn)) (lamk : Qk →+* k ⊗[O] Rn) (by
      rw [Ideal.map_le_iff_le_comap]
      intro a ha
      change lamk (ηk a) ∈ 𝔮k.map (psik : Ak →+* k ⊗[O] Rn)
      have heq : lamk (ηk a) = psik a :=
        congrArg (fun g : Ak →ₐ[k] k ⊗[O] Rn ↦ g a) hηk_lift
      rw [heq]
      exact Ideal.mem_map_of_mem _ ha)
  have hβk_surj : Function.Surjective βk := Ideal.quotientMap_surjective hlamk_surj
  let γk : ((k ⊗[O] Rn) ⧸ 𝔮k.map (psik : Ak →+* k ⊗[O] Rn)) →+* (B ⧸ 𝔮k.map δk) :=
    Ideal.quotientMap (𝔮k.map δk) (φnk : k ⊗[O] Rn →+* B) (by
      rw [Ideal.map_le_iff_le_comap]
      intro a ha
      change φnk (psik a) ∈ 𝔮k.map δk
      have heq : φnk (psik a) = δk a := by
        dsimp only [psik, δk, θk]
        rw [← hηk_lift]
        rfl
      rw [heq]
      exact Ideal.mem_map_of_mem _ ha)
  have hγk_surj : Function.Surjective γk := Ideal.quotientMap_surjective hφnk_surj
  have hcomp_γβ : ∀ z, γk (βk z) = canonicalQuotientHom (ηk : Ak →+* Qk) (θk : Qk →+* B) 𝔮k z :=
    fun z ↦ by
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
      rfl
  have hγk_bij : Function.Bijective γk := by
    refine ⟨fun x y hxy ↦ ?_, hγk_surj⟩
    obtain ⟨a, rfl⟩ := hβk_surj x
    obtain ⟨b, rfl⟩ := hβk_surj y
    congr 1
    apply hπ_bij'.1
    rw [← hcomp_γβ, ← hcomp_γβ]
    exact hxy
  let eRnR : (Rn ⧸ 𝔮O.map (D.psi : MvPowerSeries (Fin t) O →+* Rn)) ≃ₐ[O] R :=
    projRQuotEquiv D.psi D.projR hprojR_surj hker_projR
  let eKRn : ((k ⊗[O] Rn) ⧸ 𝔮k.map (psik : Ak →+* k ⊗[O] Rn)) ≃+* (k ⊗[O] R) :=
    (Ideal.quotientEquivAlgOfEq k (by rw [h𝔮k_map])).toRingEquiv.trans
      ((MvPowerSeries.quotientMapResidueFieldTensorEquiv D.psi 𝔮O).symm.toRingEquiv.trans
        (Algebra.TensorProduct.congr (AlgEquiv.refl : k ≃ₐ[O] k) eRnR).toRingEquiv)
  let eKTn : (B ⧸ 𝔮k.map δk) ≃+* (k ⊗[O] T) :=
    eBT1.toRingEquiv.trans
      (Algebra.TensorProduct.congr (AlgEquiv.refl : k ≃ₐ[O] k) eTnT).toRingEquiv
  let φk : (k ⊗[O] R) →ₐ[k] (k ⊗[O] T) := Algebra.TensorProduct.map (AlgHom.id k k) φ
  have hcomm_e : ∀ z, eKTn (γk z) = φk (eKRn z) := fun z ↦ by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
    induction x using TensorProduct.inductionOn with
    | tmul r x₀ =>
      have hl : eKTn (γk (Ideal.Quotient.mk _ (r ⊗ₜ[O] x₀))) = r ⊗ₜ[O] D.projT (D.phiN x₀) := rfl
      have hr : φk (eKRn (Ideal.Quotient.mk _ (r ⊗ₜ[O] x₀))) = r ⊗ₜ[O] φ (D.projR x₀) := rfl
      rw [hl, hr, ← AlgHom.comp_apply, ← hcomm, AlgHom.comp_apply]
    | add x₁ x₂ hx₁ hx₂ =>
      rw [map_add, map_add, map_add, map_add, hx₁, hx₂, map_add]
  have hφk_bij : Function.Bijective φk := by
    have hcomp : (φk : (k ⊗[O] R) → (k ⊗[O] T)) = fun w ↦ eKTn (γk (eKRn.symm w)) := by
      funext w
      rw [hcomm_e (eKRn.symm w), eKRn.apply_symm_apply]
    rw [hcomp]
    exact eKTn.bijective.comp (hγk_bij.comp eKRn.symm.bijective)
  have hφ_bij : Function.Bijective φ :=
    isIso_of_bijective_residue_tensor φ hφ_surj hφk_bij
  let eR_fib : (R ⊗[O] k) ≃+* (B ⧸ 𝔮k.map δk) :=
    (Algebra.TensorProduct.comm O R k).toRingEquiv.trans
      ((RingEquiv.ofBijective φk hφk_bij).trans eKTn.symm)
  have _ : IsLocalRing (R ⊗[O] k) := eR_fib.symm.isLocalRing
  have hCI_Rk : IsCompleteIntersection (R ⊗[O] k) :=
    IsCompleteIntersection.of_ringEquiv_hetero eR_fib.symm hCI_B''
  have hCI_R : IsCompleteIntersectionAlgebra O R :=
    IsCompleteIntersectionAlgebra.of_surjective_mvPowerSeries (D.projR.comp D.lam)
      (hprojR_surj.comp hlam_surj) hCI_Rk
  have hCI_T : IsCompleteIntersectionAlgebra O T :=
    IsCompleteIntersectionAlgebra.of_algEquiv (AlgEquiv.ofBijective φ hφ_bij) hCI_R
  exact ⟨hφ_bij, hCI_R, hCI_T⟩

end CoreHelpers

section MainResults

/-- **Extended Faltings–Taylor–Wiles isomorphism criterion**: over any Noetherian local ring
`(O, 𝔪, k)` of prime characteristic `p` (without assuming `k` is finite), if `φ : R →ₐ[O] T`
admits a level `n`-structure for every `n ≥ m` (with `m ≥ 1`), then `φ` is an isomorphism between
complete intersection `O`-algebras. Property `(5)` holds automatically for every `O`-algebra level
diagram (`LevelDiagram.psi_mem_maximalIdeal_map`) and is omitted. -/
theorem bijective_and_isCompleteIntersectionAlgebra_of_isLevelStructure
    (O : Type u) (R : Type v) (T : Type w)
    [CommRing O] [IsLocalRing O] [IsNoetherianRing O]
    [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [Algebra O R] [IsLocalHom (algebraMap O R)]
    [CommRing T] [Algebra O T]
    (φ : R →ₐ[O] T) (p t m : ℕ) [hp : Fact p.Prime] [CharP O p] (hm : 1 ≤ m)
    (Rn : ℕ → Type u₁) (Tn : ℕ → Type u₂)
    [∀ n, CommRing (Rn n)] [∀ n, IsLocalRing (Rn n)] [∀ n, Algebra O (Rn n)]
    [∀ n, IsLocalHom (algebraMap O (Rn n))]
    [∀ n, CommRing (Tn n)] [∀ n, IsLocalRing (Tn n)] [∀ n, Algebra O (Tn n)]
    [∀ n, IsLocalHom (algebraMap O (Tn n))]
    (D : ∀ n, LevelDiagram O R T (Rn n) (Tn n) t)
    (hD : ∀ n, m ≤ n → IsLevelStructure O R T (Rn n) (Tn n) φ p t n (D n)) :
    Function.Bijective φ ∧
      IsCompleteIntersectionAlgebra O R ∧
      IsCompleteIntersectionAlgebra O T := by
  let k := ResidueField O
  let d := (Module.length k (k ⊗[O] T)).toNat
  let n := m + d ^ t * t ^ (t - 1)
  have hmn : m ≤ n := Nat.le_add_right m _
  have hn1 : 1 ≤ n := hm.trans hmn
  have hlt : d ^ t * t ^ (t - 1) < p ^ n := by
    have h1 : d ^ t * t ^ (t - 1) < n := by omega
    exact h1.trans (Nat.lt_pow_self hp.out.one_lt)
  have hDn := hD n hmn
  have hDn' := (isLevelStructure_iff O R T (Rn n) (Tn n) φ p t n (D n)).mp hDn
  have _ : IsLocalHom ((D n).psi : MvPowerSeries (Fin t) O →+* Rn n) := hDn'.2.2.2.2.1
  have hlam_surj : Function.Surjective (D n).lam := hDn'.2.2.2.2.2.2.2.2.2.2.2.1
  have _ : IsNoetherianRing (Rn n) := isNoetherianRing_of_surjective _ _ _ hlam_surj
  have _ : IsNoetherianRing (k ⊗[O] Rn n) := instIsNoetherianRingResidueFieldTensor
  let lamk := MvPowerSeries.mapResidueFieldTensor (D n).lam
  let psik := MvPowerSeries.mapResidueFieldTensor (D n).psi
  have hlamk_surj : Function.Surjective lamk :=
    MvPowerSeries.mapResidueFieldTensor_surjective hlam_surj
  obtain ⟨ηk, hηk_lift, _, hηk_loc⟩ :=
    MvPowerSeries.exists_lift_algHom_of_isAdicComplete_of_isLocalHom lamk hlamk_surj psik
  exact isCompleteIntersection_of_levelStructure_of_lift hDn ηk hηk_loc hηk_lift hlt

/-- **Canonical epimorphism normalization**: any level `n`-structure
`D : LevelDiagram O R T Rn Tn t` can be replaced by a level `n`-structure on
`O⟦X⟧ ⧸ ker (D.lam : MvPowerSeries (Fin t) O →+* Rn)` and `Tn` whose presentation homomorphism
`λ'_n` is the canonical quotient epimorphism
`Ideal.Quotient.mkₐ O (RingHom.ker (D.lam : MvPowerSeries (Fin t) O →+* Rn))`. -/
theorem exists_isLevelStructure_quotient_ker
    {O : Type u} {R : Type v} {T : Type w} {Rn : Type u₁} {Tn : Type u₂}
    [CommRing O] [IsLocalRing O]
    [CommRing R] [Algebra O R]
    [CommRing T] [Algebra O T]
    [CommRing Rn] [IsLocalRing Rn] [Algebra O Rn] [IsLocalHom (algebraMap O Rn)]
    [CommRing Tn] [Algebra O Tn]
    {φ : R →ₐ[O] T} {p t n : ℕ} [Fact p.Prime] [CharP O p]
    {D : LevelDiagram O R T Rn Tn t} (hD : IsLevelStructure O R T Rn Tn φ p t n D) :
    let J := RingHom.ker (D.lam : MvPowerSeries (Fin t) O →+* Rn)
    ∃ (_ : IsLocalRing (MvPowerSeries (Fin t) O ⧸ J))
      (_ : IsLocalHom (algebraMap O (MvPowerSeries (Fin t) O ⧸ J)))
      (D' : LevelDiagram O R T (MvPowerSeries (Fin t) O ⧸ J) Tn t),
      IsLevelStructure O R T (MvPowerSeries (Fin t) O ⧸ J) Tn φ p t n D' ∧
        D'.lam = Ideal.Quotient.mkₐ O J := by
  have hD' := (isLevelStructure_iff O R T Rn Tn φ p t n D).mp hD
  obtain ⟨hn1, hφ_surj, hT_fin, hT_free, hpsi_loc, hphiN_loc, hlam_loc, hprojR_loc, hprojT_loc,
    hφ_loc, hcomm, hlam_surj, hphiN_surj, ⟨hprojR_surj, hker_projR⟩, ⟨hprojT_surj, hker_projT⟩,
    hfree_quot, hfin_quot⟩ := hD'
  let J : Ideal (MvPowerSeries (Fin t) O) := RingHom.ker (D.lam : MvPowerSeries (Fin t) O →+* Rn)
  let Rn' := MvPowerSeries (Fin t) O ⧸ J
  let e : Rn' ≃ₐ[O] Rn := Ideal.quotientKerAlgEquivOfSurjective hlam_surj
  have _ : IsLocalRing Rn' := e.toRingEquiv.symm.isLocalRing
  have _ : IsLocalHom (algebraMap O Rn') := by
    have hcomp : algebraMap O Rn' = (e.symm : Rn →+* Rn').comp (algebraMap O Rn) := by
      ext o
      exact (e.symm.commutes o).symm
    rw [hcomp]
    exact RingHom.isLocalHom_comp _ _
  let D' : LevelDiagram O R T Rn' Tn t :=
    { psi := e.symm.toAlgHom.comp D.psi
      phiN := D.phiN.comp e.toAlgHom
      lam := Ideal.Quotient.mkₐ O J
      projR := D.projR.comp e.toAlgHom
      projT := D.projT }
  have hD'_psi_loc : IsLocalHom (D'.psi : MvPowerSeries (Fin t) O →+* Rn') := by
    have hcomp : (D'.psi : MvPowerSeries (Fin t) O →+* Rn') =
        (e.symm : Rn →+* Rn').comp (D.psi : MvPowerSeries (Fin t) O →+* Rn) := rfl
    rw [hcomp]
    exact RingHom.isLocalHom_comp _ _
  have hD'_phiN_loc : IsLocalHom (D'.phiN : Rn' →+* Tn) := by
    have hcomp : (D'.phiN : Rn' →+* Tn) =
        (D.phiN : Rn →+* Tn).comp (e : Rn' →+* Rn) := rfl
    rw [hcomp]
    exact RingHom.isLocalHom_comp _ _
  have hD'_lam_surj : Function.Surjective D'.lam := Ideal.Quotient.mk_surjective
  have hD'_lam_loc : IsLocalHom (D'.lam : MvPowerSeries (Fin t) O →+* Rn') :=
    IsLocalHom.of_surjective _ hD'_lam_surj
  have hD'_projR_loc : IsLocalHom (D'.projR : Rn' →+* R) := by
    have hcomp : (D'.projR : Rn' →+* R) =
        (D.projR : Rn →+* R).comp (e : Rn' →+* Rn) := rfl
    rw [hcomp]
    exact RingHom.isLocalHom_comp _ _
  have hD'_comm : φ.comp D'.projR = D'.projT.comp D'.phiN := by
    ext x
    change φ (D.projR (e x)) = D.projT (D.phiN (e x))
    rw [← AlgHom.comp_apply, hcomm, AlgHom.comp_apply]
  have hD'_phiN_surj : Function.Surjective D'.phiN := hphiN_surj.comp e.surjective
  have hD'_projR_surj : Function.Surjective D'.projR := hprojR_surj.comp e.surjective
  let 𝔮 : Ideal (MvPowerSeries (Fin t) O) :=
    Ideal.span (Set.range (MvPowerSeries.X : Fin t → MvPowerSeries (Fin t) O))
  have hD'_ker_projR : RingHom.ker (D'.projR : Rn' →+* R) =
      𝔮.map (D'.psi : MvPowerSeries (Fin t) O →+* Rn') := by
    ext x
    rw [RingHom.mem_ker]
    change (D.projR : Rn →+* R) (e x) = 0 ↔ _
    rw [← RingHom.mem_ker, hker_projR]
    have hmap_eq : 𝔮.map (D'.psi : MvPowerSeries (Fin t) O →+* Rn') =
        (𝔮.map (D.psi : MvPowerSeries (Fin t) O →+* Rn)).map (e.symm : Rn →+* Rn') := by
      rw [Ideal.map_map]
      rfl
    rw [hmap_eq]
    constructor
    · intro hx
      have h1 := Ideal.mem_map_of_mem (e.symm : Rn →+* Rn') hx
      simpa using h1
    · intro hx
      obtain ⟨y, hy, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ e.symm.surjective).mp hx
      simpa using hy
  have hpsiT_eq : D'.phiN.comp D'.psi = D.phiN.comp D.psi := by
    ext f
    change D.phiN (e (e.symm (D.psi f))) = D.phiN (D.psi f)
    rw [e.apply_symm_apply]
  have hfree_fin :
      let 𝔮n := 𝔮.frobeniusBracketPow p n
      let ψT' := D'.phiN.comp D'.psi
      let _ : Algebra (MvPowerSeries (Fin t) O ⧸ 𝔮n) (Tn ⧸ 𝔮n.map ψT'.toRingHom) :=
        (Ideal.quotientMapₐ (𝔮n.map ψT'.toRingHom) ψT' Ideal.le_comap_map).toRingHom.toAlgebra
      Module.Free (MvPowerSeries (Fin t) O ⧸ 𝔮n) (Tn ⧸ 𝔮n.map ψT'.toRingHom) ∧
        Module.Finite (MvPowerSeries (Fin t) O ⧸ 𝔮n) (Tn ⧸ 𝔮n.map ψT'.toRingHom) := by
    dsimp only
    rw [hpsiT_eq]
    exact ⟨hfree_quot, hfin_quot⟩
  refine ⟨inferInstance, inferInstance, D', ?_, rfl⟩
  rw [isLevelStructure_iff]
  refine ⟨hn1, hφ_surj, hT_fin, hT_free, hD'_psi_loc, hD'_phiN_loc, hD'_lam_loc, hD'_projR_loc,
    hprojT_loc, hφ_loc, hD'_comm, hD'_lam_surj, hD'_phiN_surj, ⟨hD'_projR_surj, hD'_ker_projR⟩,
    ?_, hfree_fin⟩
  simpa only [hpsiT_eq] using ⟨hprojT_surj, hker_projT⟩

/-- **Complete base-ring corollary**: if `(O, 𝔪, k)` is an `𝔪`-adically complete Noetherian local
ring of prime characteristic `p` and `φ : R →ₐ[O] T` admits level `n`-structures for all `n ≥ m`
(with `m ≥ 1`), then via canonical-epimorphism normalization
(`IsLocalRing.exists_isLevelStructure_quotient_ker`) and complete power-series lifting
(`MvPowerSeries.exists_lift_algHom_of_isAdicComplete_of_isLocalHom`), `φ` is an isomorphism between
complete intersection `O`-algebras. -/
theorem bijective_and_isCompleteIntersectionAlgebra_of_isAdicComplete
    (O : Type u) (R : Type v) (T : Type w)
    [CommRing O] [IsLocalRing O] [IsNoetherianRing O] [IsAdicComplete (maximalIdeal O) O]
    [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [Algebra O R] [IsLocalHom (algebraMap O R)]
    [CommRing T] [Algebra O T]
    (φ : R →ₐ[O] T) (p t m : ℕ) [hp : Fact p.Prime] [CharP O p] (hm : 1 ≤ m)
    (Rn : ℕ → Type u₁) (Tn : ℕ → Type u₂)
    [∀ n, CommRing (Rn n)] [∀ n, IsLocalRing (Rn n)] [∀ n, Algebra O (Rn n)]
    [∀ n, IsLocalHom (algebraMap O (Rn n))]
    [∀ n, CommRing (Tn n)] [∀ n, IsLocalRing (Tn n)] [∀ n, Algebra O (Tn n)]
    [∀ n, IsLocalHom (algebraMap O (Tn n))]
    (D : ∀ n, LevelDiagram O R T (Rn n) (Tn n) t)
    (hD : ∀ n, m ≤ n → IsLevelStructure O R T (Rn n) (Tn n) φ p t n (D n)) :
    Function.Bijective φ ∧
      IsCompleteIntersectionAlgebra O R ∧
      IsCompleteIntersectionAlgebra O T := by
  let k := ResidueField O
  let d := (Module.length k (k ⊗[O] T)).toNat
  let n := m + d ^ t * t ^ (t - 1)
  have hmn : m ≤ n := Nat.le_add_right m _
  have hn1 : 1 ≤ n := hm.trans hmn
  have hlt : d ^ t * t ^ (t - 1) < p ^ n := by
    have h1 : d ^ t * t ^ (t - 1) < n := by omega
    exact h1.trans (Nat.lt_pow_self hp.out.one_lt)
  obtain ⟨hloc_Rn', hlocHom_Rn', D', hD', _⟩ :=
    exists_isLevelStructure_quotient_ker (hD n hmn)
  let Rn' := MvPowerSeries (Fin t) O ⧸ RingHom.ker ((D n).lam : MvPowerSeries (Fin t) O →+* Rn n)
  have _ : IsNoetherianRing Rn' := Ideal.Quotient.isNoetherianRing _
  have hD'_data := (isLevelStructure_iff O R T Rn' (Tn n) φ p t n D').mp hD'
  have _ : IsLocalHom (D'.psi : MvPowerSeries (Fin t) O →+* Rn') := hD'_data.2.2.2.2.1
  have hD'_lam_surj : Function.Surjective D'.lam := hD'_data.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨ξ, hξ_lift, _, hξ_loc⟩ :=
    MvPowerSeries.exists_lift_algHom_of_isAdicComplete_of_isLocalHom D'.lam hD'_lam_surj D'.psi
  let ηk : MvPowerSeries (Fin t) k →ₐ[k] MvPowerSeries (Fin t) k :=
    (MvPowerSeries.residueFieldTensorAlgEquiv (Fin t) O).toAlgHom.comp
      (MvPowerSeries.mapResidueFieldTensor ξ)
  have hηk_loc : IsLocalHom (ηk : MvPowerSeries (Fin t) k →+* MvPowerSeries (Fin t) k) := by
    have _ : IsLocalHom (algebraMap O (MvPowerSeries (Fin t) O)) := by
      rw [← MvPowerSeries.c_eq_algebraMap]
      exact MvPowerSeries.isLocalHom_C
    have _ : IsLocalHom (ξ : MvPowerSeries (Fin t) O →+* MvPowerSeries (Fin t) O) := hξ_loc
    have _ : IsLocalHom (MvPowerSeries.mapResidueFieldTensor ξ :
        MvPowerSeries (Fin t) k →+* k ⊗[O] MvPowerSeries (Fin t) O) :=
      ⟨fun a ha ↦ (MvPowerSeries.isLocalHom_mapResidueFieldTensor ξ).map_nonunit a ha⟩
    have _ : IsLocalHom ((MvPowerSeries.residueFieldTensorAlgEquiv (Fin t) O).toRingEquiv :
        k ⊗[O] MvPowerSeries (Fin t) O →+* MvPowerSeries (Fin t) k) :=
      IsLocalHom.of_surjective _ (MvPowerSeries.residueFieldTensorAlgEquiv (Fin t) O).surjective
    have heq : (ηk : MvPowerSeries (Fin t) k →+* MvPowerSeries (Fin t) k) =
        ((MvPowerSeries.residueFieldTensorAlgEquiv (Fin t) O).toRingEquiv :
          k ⊗[O] MvPowerSeries (Fin t) O →+* MvPowerSeries (Fin t) k).comp
          (MvPowerSeries.mapResidueFieldTensor ξ :
            MvPowerSeries (Fin t) k →+* k ⊗[O] MvPowerSeries (Fin t) O) := rfl
    rw [heq]
    exact RingHom.isLocalHom_comp _ _
  have hηk_lift : (MvPowerSeries.mapResidueFieldTensor D'.lam).comp ηk =
      MvPowerSeries.mapResidueFieldTensor D'.psi := by
    apply AlgHom.ext; intro f
    obtain ⟨g, rfl⟩ : ∃ g : MvPowerSeries (Fin t) O, MvPowerSeries.map (residue O) g = f :=
      ⟨fun c ↦ Quotient.out (MvPowerSeries.coeff c f : k),
        MvPowerSeries.ext fun c ↦ Ideal.Quotient.mk_out _⟩
    have hηk_g : ηk (MvPowerSeries.map (residue O) g) = MvPowerSeries.map (residue O) (ξ g) := by
      change (MvPowerSeries.residueFieldTensorAlgEquiv (Fin t) O)
          (MvPowerSeries.mapResidueFieldTensor ξ (MvPowerSeries.map (residue O) g)) = _
      rw [MvPowerSeries.mapResidueFieldTensor_map,
        MvPowerSeries.residueFieldTensorAlgEquiv_one_tmul]
    change MvPowerSeries.mapResidueFieldTensor D'.lam (ηk (MvPowerSeries.map (residue O) g)) =
      MvPowerSeries.mapResidueFieldTensor D'.psi (MvPowerSeries.map (residue O) g)
    rw [hηk_g, MvPowerSeries.mapResidueFieldTensor_map, MvPowerSeries.mapResidueFieldTensor_map]
    congr 1
    exact congrArg (fun h : MvPowerSeries (Fin t) O →ₐ[O] Rn' ↦ h g) hξ_lift
  exact isCompleteIntersection_of_levelStructure_of_lift hD' ηk hηk_loc hηk_lift hlt

end MainResults

end IsLocalRing

end Papers.arxiv_0806_2808
