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
public import PaperLib.RingTheory.Frobenius.BracketPower.TightClosure
public import PaperLib.RingTheory.Frobenius.BracketPower.Witnesses
public import PaperLib.RingTheory.KrullDimension.DimensionDrop
public import Mathlib.RingTheory.LocalRing.ResidueField.Defs
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Mathlib.RingTheory.TensorProduct.Basic

import Mathlib.Algebra.Ring.Shrink
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.MvPowerSeries.Equiv
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.RingTheory.TensorProduct.Quotient
import TauCeti.RingTheory.AdicCompletion.AlgHom
import TauCeti.RingTheory.RegularLocalRing.PowerSeries
import TauCeti.RingTheory.RegularLocalRing.ProjectiveDimension

/-!
# Basic Definitions and Preliminary Lemmas for Sharif's Tight-Closure Criterion

This module formalizes the foundational definitions and preliminary results from Section 2 of
Tirdad Sharif, *A tight closure approach to a result of G. Faltings* (`arXiv:0806.2808v1`). All
declarations live under `namespace Papers.«arxiv-0806.2808»`:

1. **`F`-regular rings and regular local rings**: `Ring.IsFRegular` (`∀ I : Ideal R,
   I.IsTightlyClosed p`) together with `Ring.isFRegular_def`, `Ring.isFRegular_iff`, and
   `Ring.isFRegular_of_isRegularLocalRing` (every regular local ring of prime characteristic `p`
   is `F`-regular).
2. **Complete intersection `R`-algebras**: `IsLocalRing.IsCompleteIntersectionAlgebra` (a
   quotient `R⟦X₁, …, Xₙ⟧ ⧸ J` whose closed fiber `A ⊗[R] ResidueField R` is a complete
   intersection local ring), with `isCompleteIntersectionAlgebra_def`,
   `isCompleteIntersectionAlgebra_iff`, `IsCompleteIntersectionAlgebra.of_algEquiv`,
   `AlgEquiv.isCompleteIntersectionAlgebra_iff`,
   `IsCompleteIntersectionAlgebra.of_surjective_mvPowerSeries`,
   `IsCompleteIntersectionAlgebra.isLocalRing_tensorResidueField`,
   `IsCompleteIntersectionAlgebra.isCompleteIntersection_tensorResidueField`, and nontrivial
   power-series witnesses over `ZMod 3` and `(ZMod 3)⟦X⟧`.
3. **Tight closure products, powers, and bracket-power bounds**:
   `Ideal.tightClosure_mul_tightClosure_le` (`I^* * J^* ≤ (I * J)^*`),
   `Ideal.pow_tightClosure_le_tightClosure_pow` (`(I^*)^n ≤ (I^n)^*` for all `n : ℕ`), and
   `Ideal.pow_mul_le_frobeniusBracketPow_of_span_range` (`(span (range a))^(t * p^n) ≤
   (span (range a))^[p^n]` for `1 ≤ t`).

## Main declarations

- `Ring.IsFRegular`, `Ring.isFRegular_def`, `Ring.isFRegular_iff`,
  `Ring.isFRegular_of_isRegularLocalRing`, `Ring.isFRegular_powerSeries_zmod3`
- `IsLocalRing.IsCompleteIntersectionAlgebra`, `IsLocalRing.isCompleteIntersectionAlgebra_def`,
  `IsLocalRing.isCompleteIntersectionAlgebra_iff`,
  `IsLocalRing.IsCompleteIntersectionAlgebra.of_algEquiv`,
  `AlgEquiv.isCompleteIntersectionAlgebra_iff`,
  `IsLocalRing.IsCompleteIntersectionAlgebra.of_surjective_mvPowerSeries`,
  `IsLocalRing.IsCompleteIntersectionAlgebra.isLocalRing_tensorResidueField`,
  `IsLocalRing.IsCompleteIntersectionAlgebra.isCompleteIntersection_tensorResidueField`,
  `IsLocalRing.IsCompleteIntersection.of_ringEquiv_hetero`,
  `IsLocalRing.isCompleteIntersectionAlgebra_powerSeries_zmod3`,
  `IsLocalRing.isCompleteIntersectionAlgebra_powerSeries_mvPowerSeries_zmod3`
- `Ideal.tightClosure_mul_tightClosure_le`, `Ideal.pow_tightClosure_le_tightClosure_pow`,
  `Ideal.pow_mul_le_frobeniusBracketPow_of_span_range`

## Source correspondence

- `main.tex` (`arXiv:0806.2808v1`, Section 2):
  - Definition 2.1: `IsLocalRing.IsCompleteIntersectionAlgebra`,
    `IsLocalRing.isCompleteIntersectionAlgebra_def`,
    `IsLocalRing.isCompleteIntersectionAlgebra_iff`,
    `IsLocalRing.IsCompleteIntersectionAlgebra.of_algEquiv`,
    `AlgEquiv.isCompleteIntersectionAlgebra_iff`,
    `IsLocalRing.IsCompleteIntersectionAlgebra.of_surjective_mvPowerSeries`,
    `IsLocalRing.IsCompleteIntersectionAlgebra.isLocalRing_tensorResidueField`,
    `IsLocalRing.IsCompleteIntersectionAlgebra.isCompleteIntersection_tensorResidueField`,
    `IsLocalRing.isCompleteIntersectionAlgebra_powerSeries_zmod3`,
    `IsLocalRing.isCompleteIntersectionAlgebra_powerSeries_mvPowerSeries_zmod3`.
  - Definition 2.2 & Fact 2.3: `Ring.IsFRegular`, `Ring.isFRegular_def`, `Ring.isFRegular_iff`,
    `Ring.isFRegular_of_isRegularLocalRing`, `Ring.isFRegular_powerSeries_zmod3`.
  - Lemma 2.4: `Ideal.tightClosure_mul_tightClosure_le`,
    `Ideal.pow_tightClosure_le_tightClosure_pow` (generalized to all `n : ℕ`),
    `Ideal.pow_mul_le_frobeniusBracketPow_of_span_range`.
-/

@[expose] public section

open scoped TensorProduct

universe u v w

namespace Papers.arxiv_0806_2808

/-! ### 1. F-regularity and regular local rings -/

namespace Ring

/-- A commutative ring `R` of exponential characteristic `p` is *`F`-regular* (at `p`) if every
ideal of `R` is tightly closed. -/
def IsFRegular (R : Type*) [CommRing R] (p : ℕ) [ExpChar R p] : Prop :=
  ∀ I : Ideal R, I.IsTightlyClosed p

/-- Definitional unfolding of `Ring.IsFRegular`. -/
theorem isFRegular_def (R : Type*) [CommRing R] (p : ℕ) [ExpChar R p] :
    IsFRegular R p ↔ ∀ I : Ideal R, I.IsTightlyClosed p :=
  Iff.rfl

/-- Characterization of `Ring.IsFRegular`: `R` is `F`-regular at `p` iff every ideal `I` of `R`
is tightly closed. -/
@[simp, grind =]
theorem isFRegular_iff (R : Type*) [CommRing R] (p : ℕ) [ExpChar R p] :
    IsFRegular R p ↔ ∀ I : Ideal R, I.IsTightlyClosed p :=
  Iff.rfl

/-- Every regular local ring `Q` of prime characteristic `p` is `F`-regular. -/
theorem isFRegular_of_isRegularLocalRing (Q : Type*) [CommRing Q] [IsRegularLocalRing Q]
    (p : ℕ) [Fact p.Prime] [CharP Q p] : IsFRegular Q p :=
  fun I ↦ IsRegularRing.isTightlyClosed p I

/-- Concrete `[Nontrivial]` witness: `(ZMod 3)⟦X⟧` is a nontrivial `F`-regular regular local ring
of characteristic `3`. -/
theorem isFRegular_powerSeries_zmod3 :
    ∃ (_ : ExpChar (PowerSeries (ZMod 3)) 3),
      Nontrivial (PowerSeries (ZMod 3)) ∧ IsFRegular (PowerSeries (ZMod 3)) 3 := by
  have hp : Nat.Prime 3 := by decide
  have : Fact (Nat.Prime 3) := ⟨hp⟩
  have : CharP (PowerSeries (ZMod 3)) 3 :=
    (CharP.charP_iff_prime_eq_zero hp).mpr
      (by rw [← map_natCast PowerSeries.C, CharP.cast_eq_zero, map_zero])
  have hexp : ExpChar (PowerSeries (ZMod 3)) 3 := ExpChar.prime hp
  have : IsRegularLocalRing (PowerSeries (ZMod 3)) := TauCeti.PowerSeries.isRegularLocalRing
  exact ⟨hexp, inferInstance, isFRegular_of_isRegularLocalRing (PowerSeries (ZMod 3)) 3⟩

end Ring

/-! ### 2. Complete intersection algebras over a local ring -/

namespace IsLocalRing

open _root_.IsLocalRing

/-- Over a local ring `(R, 𝔪, k)`, an `R`-algebra `A` is a *complete intersection `R`-algebra* if
`A` is isomorphic as an `R`-algebra to `R⟦X₀, …, Xₙ₋₁⟧ ⧸ J` for some `n : ℕ` and ideal `J`, and
the closed fiber `A ⊗[R] ResidueField R` is a complete intersection local ring. -/
def IsCompleteIntersectionAlgebra (R : Type u) [CommRing R] [IsLocalRing R]
    (A : Type v) [CommRing A] [Algebra R A] : Prop :=
  (∃ (n : ℕ) (J : Ideal (MvPowerSeries (Fin n) R)),
      Nonempty ((MvPowerSeries (Fin n) R ⧸ J) ≃ₐ[R] A)) ∧
    ∃ (_ : IsLocalRing (A ⊗[R] ResidueField R)),
      IsCompleteIntersection (A ⊗[R] ResidueField R)

/-- Definitional unfolding of `IsLocalRing.IsCompleteIntersectionAlgebra`. -/
theorem isCompleteIntersectionAlgebra_def (R : Type u) [CommRing R] [IsLocalRing R]
    (A : Type v) [CommRing A] [Algebra R A] :
    IsCompleteIntersectionAlgebra R A ↔
      (∃ (n : ℕ) (J : Ideal (MvPowerSeries (Fin n) R)),
          Nonempty ((MvPowerSeries (Fin n) R ⧸ J) ≃ₐ[R] A)) ∧
        ∃ (_ : IsLocalRing (A ⊗[R] ResidueField R)),
          IsCompleteIntersection (A ⊗[R] ResidueField R) :=
  Iff.rfl

/-- Characterization of `IsLocalRing.IsCompleteIntersectionAlgebra`. -/
@[grind =]
theorem isCompleteIntersectionAlgebra_iff (R : Type u) [CommRing R] [IsLocalRing R]
    (A : Type v) [CommRing A] [Algebra R A] :
    IsCompleteIntersectionAlgebra R A ↔
      (∃ (n : ℕ) (J : Ideal (MvPowerSeries (Fin n) R)),
          Nonempty ((MvPowerSeries (Fin n) R ⧸ J) ≃ₐ[R] A)) ∧
        ∃ (_ : IsLocalRing (A ⊗[R] ResidueField R)),
          IsCompleteIntersection (A ⊗[R] ResidueField R) :=
  Iff.rfl

private lemma small_quotient_maximalIdeal_pow_of_small_residue {S : Type*} [CommRing S]
    [IsLocalRing S] [IsNoetherianRing S] (hres : Small.{w} (S ⧸ maximalIdeal S)) (n : ℕ) :
    Small.{w} (S ⧸ maximalIdeal S ^ n) := by
  classical
  induction n with
  | zero =>
    rw [pow_zero, Ideal.one_eq_top]
    have : Subsingleton (S ⧸ (⊤ : Ideal S)) := Ideal.Quotient.subsingleton_iff.mpr rfl
    infer_instance
  | succ n ih =>
    obtain ⟨s, hs⟩ := (maximalIdeal S ^ n).fg_of_isNoetherianRing
    let liftRes : (S ⧸ maximalIdeal S) → S := Function.surjInv Ideal.Quotient.mk_surjective
    let liftPow : (S ⧸ maximalIdeal S ^ n) → S := Function.surjInv Ideal.Quotient.mk_surjective
    let Φ : (s → (S ⧸ maximalIdeal S)) × (S ⧸ maximalIdeal S ^ n) →
        (S ⧸ maximalIdeal S ^ (n + 1)) :=
      fun p ↦ Ideal.Quotient.mk (maximalIdeal S ^ (n + 1))
        ((∑ g : s, liftRes (p.1 g) * g.1) + liftPow p.2)
    have hΦ : Function.Surjective Φ := fun q ↦ by
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
      let qn := Ideal.Quotient.mk (maximalIdeal S ^ n) x
      let y := liftPow qn
      have hxy : x - y ∈ maximalIdeal S ^ n := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub,
          Function.surjInv_eq Ideal.Quotient.mk_surjective, sub_self]
      rw [← hs, Submodule.mem_span_finset'] at hxy
      obtain ⟨a, ha⟩ := hxy
      refine ⟨(fun g ↦ Ideal.Quotient.mk (maximalIdeal S) (a g), qn), ?_⟩
      change Ideal.Quotient.mk (maximalIdeal S ^ (n + 1)) _ = _
      rw [Ideal.Quotient.eq]
      have hdiff :
          ((∑ g : s, liftRes (Ideal.Quotient.mk (maximalIdeal S) (a g)) * g.1) + y) - x =
            ∑ g : s, (liftRes (Ideal.Quotient.mk (maximalIdeal S) (a g)) - a g) * g.1 := by
        have ha' : ∑ g : s, a g * g.1 = x - y := by simpa [smul_eq_mul] using ha
        calc ((∑ g : s, liftRes (Ideal.Quotient.mk (maximalIdeal S) (a g)) * g.1) + y) - x
            = (∑ g : s, liftRes (Ideal.Quotient.mk (maximalIdeal S) (a g)) * g.1) - (x - y) := by
              ring
          _ = (∑ g : s, liftRes (Ideal.Quotient.mk (maximalIdeal S) (a g)) * g.1) -
                ∑ g : s, a g * g.1 := by rw [ha']
          _ = ∑ g : s, (liftRes (Ideal.Quotient.mk (maximalIdeal S) (a g)) - a g) * g.1 := by
              rw [← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun g _ ↦ by ring
      rw [hdiff]
      refine Ideal.sum_mem _ fun g _ ↦ ?_
      have h1 : liftRes (Ideal.Quotient.mk (maximalIdeal S) (a g)) - a g ∈ maximalIdeal S := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub,
          Function.surjInv_eq Ideal.Quotient.mk_surjective, sub_self]
      have h2 : g.1 ∈ maximalIdeal S ^ n := hs ▸ Ideal.subset_span g.2
      rw [pow_succ']
      exact Ideal.mul_mem_mul h1 h2
    have hsmall_fin : Small.{w} (Fin s.card) :=
      ⟨⟨ULift.{w} (Fin s.card), ⟨Equiv.ulift.symm⟩⟩⟩
    have hfin : Small.{w} s := small_map (Fintype.equivFin s)
    have hnat : Small.{w} (s → (S ⧸ maximalIdeal S)) := inferInstance
    exact small_of_surjective hΦ

/-- Complete-intersection local rings are preserved under ring isomorphisms across universes. -/
theorem IsCompleteIntersection.of_ringEquiv_hetero {X : Type u} {Y : Type v}
    [CommRing X] [IsLocalRing X] [CommRing Y] [IsLocalRing Y]
    (e : X ≃+* Y) (hX : IsCompleteIntersection X) : IsCompleteIntersection Y := by
  obtain ⟨hNoethX, S, instCR, instReg, rs, hreg, ⟨eHat⟩⟩ := (isCompleteIntersection_iff X).mp hX
  have : IsNoetherianRing X := hNoethX
  let _ : CommRing S := instCR
  have : IsRegularLocalRing S := instReg
  have : IsNoetherianRing Y := isNoetherianRing_of_ringEquiv X e
  have hsmall_X : Small.{v} X := small_of_surjective e.symm.surjective
  have hsmall_Adic : Small.{v} (AdicCompletion (maximalIdeal X) X) := by
    let f : AdicCompletion (maximalIdeal X) X →
        ∀ n : ℕ, X ⧸ (maximalIdeal X ^ n • (⊤ : Submodule X X)) :=
      fun x n ↦ AdicCompletion.eval (maximalIdeal X) X n x
    have hf : Function.Injective f := fun x y hxy ↦
      AdicCompletion.ext fun n ↦ congrFun hxy n
    have hsmall_quot : ∀ n : ℕ, Small.{v} (X ⧸ (maximalIdeal X ^ n • (⊤ : Submodule X X))) :=
      fun n ↦ small_of_surjective (Submodule.Quotient.mk_surjective _)
    have : Small.{v} ℕ := ⟨⟨ULift.{v} ℕ, ⟨Equiv.ulift.symm⟩⟩⟩
    exact small_of_injective hf
  have hsmall_Q : Small.{v} (S ⧸ Ideal.ofList rs) := small_of_injective eHat.symm.injective
  have hntriv_Adic : Nontrivial (AdicCompletion (maximalIdeal X) X) := by
    refine ⟨⟨0, 1, fun h01 ↦ ?_⟩⟩
    have h1 := congrArg (AdicCompletion.evalₐ (maximalIdeal X) 1) h01
    have hntriv_q : Nontrivial (X ⧸ maximalIdeal X ^ 1) := by
      rw [Ideal.Quotient.nontrivial_iff, ne_eq, pow_one]
      exact (maximalIdeal.isMaximal X).ne_top
    rw [map_zero, map_one] at h1
    exact zero_ne_one h1
  have hntriv_Q : Nontrivial (S ⧸ Ideal.ofList rs) :=
    @Equiv.nontrivial _ _ eHat.toEquiv.symm hntriv_Adic
  have hle_max : Ideal.ofList rs ≤ maximalIdeal S :=
    le_maximalIdeal (Ideal.Quotient.nontrivial_iff.mp hntriv_Q)
  have hsmall_res : Small.{v} (S ⧸ maximalIdeal S) :=
    small_of_surjective (Ideal.Quotient.factor_surjective hle_max)
  have hsmall_S : Small.{v} S := by
    let g : S → ∀ n : ℕ, S ⧸ maximalIdeal S ^ n := fun s n ↦ Ideal.Quotient.mk _ s
    have hg : Function.Injective g := fun s₁ s₂ hs ↦ by
      rw [← sub_eq_zero, ← Ideal.mem_bot,
        ← Ideal.iInf_pow_eq_bot_of_isDomain (maximalIdeal S) (maximalIdeal.isMaximal S).ne_top,
        Ideal.mem_iInf]
      intro n
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
      exact congrFun hs n
    have hq : ∀ n : ℕ, Small.{v} (S ⧸ maximalIdeal S ^ n) :=
      small_quotient_maximalIdeal_pow_of_small_residue hsmall_res
    have : Small.{v} ℕ := ⟨⟨ULift.{v} ℕ, ⟨Equiv.ulift.symm⟩⟩⟩
    exact small_of_injective hg
  let S' := Shrink.{v} S
  let f : S' ≃+* S := Shrink.ringEquiv S
  have : IsRegularLocalRing S' := IsRegularLocalRing.of_ringEquiv f.symm
  let rs' := rs.map f.symm
  have hreg' : RingTheory.Sequence.IsRegular S' rs' :=
    (f.symm.toAddEquiv.isRegular_congr (List.forall₂_map_right_iff.mpr
      (List.forall₂_same.mpr fun r _ s ↦ by simp))).mp hreg
  have hmap_ofList : (Ideal.ofList rs).map (f.symm : S →+* S') = Ideal.ofList rs' := by
    simp only [Ideal.ofList, rs', Ideal.map_span]
    congr 1
    ext x
    simp
  let eQuot : (S ⧸ Ideal.ofList rs) ≃+* (S' ⧸ Ideal.ofList rs') :=
    Ideal.quotientEquiv (Ideal.ofList rs) (Ideal.ofList rs') f.symm hmap_ofList.symm
  let eAlg : X ≃ₐ[ℤ] Y := { e with commutes' := fun n ↦ by simp }
  have hmax : (maximalIdeal X).map (eAlg : X →ₐ[ℤ] Y) = maximalIdeal Y :=
    map_ringEquiv_maximalIdeal e
  let eComp : AdicCompletion (maximalIdeal X) X ≃+* AdicCompletion (maximalIdeal Y) Y :=
    (AdicCompletion.congrₐ eAlg hmax).toRingEquiv
  exact (isCompleteIntersection_iff Y).mpr
    ⟨inferInstance, S', inferInstance, inferInstance, rs', hreg',
      ⟨eComp.symm.trans (eHat.trans eQuot)⟩⟩

/-- Complete intersection `R`-algebras are preserved under `R`-algebra isomorphisms. -/
theorem IsCompleteIntersectionAlgebra.of_algEquiv
    {R : Type u} [CommRing R] [IsLocalRing R]
    {A : Type v} [CommRing A] [Algebra R A]
    {B : Type w} [CommRing B] [Algebra R B]
    (e : A ≃ₐ[R] B) (hA : IsCompleteIntersectionAlgebra R A) :
    IsCompleteIntersectionAlgebra R B := by
  obtain ⟨⟨n, J, ⟨eJ⟩⟩, hlocA, hCIA⟩ := hA
  let eT : (A ⊗[R] ResidueField R) ≃+* (B ⊗[R] ResidueField R) :=
    (Algebra.TensorProduct.congr e AlgEquiv.refl).toRingEquiv
  have hlocB : IsLocalRing (B ⊗[R] ResidueField R) := eT.isLocalRing
  exact ⟨⟨n, J, ⟨eJ.trans e⟩⟩, ⟨hlocB, IsCompleteIntersection.of_ringEquiv_hetero eT hCIA⟩⟩

/-- An `R`-algebra `A` admitting a surjective `R`-algebra homomorphism from
`MvPowerSeries (Fin n) R` whose closed fiber `A ⊗[R] ResidueField R` is a complete intersection
local ring is a complete intersection `R`-algebra. -/
theorem IsCompleteIntersectionAlgebra.of_surjective_mvPowerSeries
    {R : Type u} [CommRing R] [IsLocalRing R]
    {A : Type v} [CommRing A] [Algebra R A]
    {n : ℕ} (φ : MvPowerSeries (Fin n) R →ₐ[R] A) (hφ : Function.Surjective φ)
    [IsLocalRing (A ⊗[R] ResidueField R)]
    (hCI : IsCompleteIntersection (A ⊗[R] ResidueField R)) :
    IsCompleteIntersectionAlgebra R A :=
  ⟨⟨n, RingHom.ker φ.toRingHom, ⟨Ideal.quotientKerAlgEquivOfSurjective hφ⟩⟩,
    ⟨inferInstance, hCI⟩⟩

/-- The closed fiber `A ⊗[R] ResidueField R` of a complete intersection `R`-algebra is a local
ring. -/
theorem IsCompleteIntersectionAlgebra.isLocalRing_tensorResidueField
    {R : Type u} [CommRing R] [IsLocalRing R]
    {A : Type v} [CommRing A] [Algebra R A]
    (h : IsCompleteIntersectionAlgebra R A) :
    IsLocalRing (A ⊗[R] ResidueField R) :=
  h.2.1

/-- The closed fiber `A ⊗[R] ResidueField R` of a complete intersection `R`-algebra is a complete
intersection local ring. -/
theorem IsCompleteIntersectionAlgebra.isCompleteIntersection_tensorResidueField
    {R : Type u} [CommRing R] [IsLocalRing R]
    {A : Type v} [CommRing A] [Algebra R A]
    [hlocInst : IsLocalRing (A ⊗[R] ResidueField R)]
    (h : IsCompleteIntersectionAlgebra R A) :
    IsCompleteIntersection (A ⊗[R] ResidueField R) := by
  obtain ⟨-, hloc, hCI⟩ := h
  exact (Subsingleton.elim hloc hlocInst) ▸ hCI

/-- Concrete `[Nontrivial]` benchmark check over a field: `(ZMod 3)⟦X⟧` is a nontrivial complete
intersection `ZMod 3`-algebra. -/
theorem isCompleteIntersectionAlgebra_powerSeries_zmod3 :
    Nontrivial (PowerSeries (ZMod 3)) ∧
      IsCompleteIntersectionAlgebra (ZMod 3) (PowerSeries (ZMod 3)) := by
  let eFin : Fin 1 ≃ Unit :=
    ⟨fun _ ↦ (), fun _ ↦ 0, fun i ↦ Subsingleton.elim _ i, fun () ↦ rfl⟩
  let e0 := MvPowerSeries.renameEquiv (ZMod 3) eFin
  let e1 : MvPowerSeries (Fin 1) (ZMod 3) ≃ₐ[ZMod 3] PowerSeries (ZMod 3) :=
    { e0.toRingEquiv with
      commutes' := fun r ↦ by
        rw [PowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
        exact MvPowerSeries.rename_C eFin r }
  have hres : Function.Bijective (Algebra.ofId (ZMod 3) (ResidueField (ZMod 3))) := by
    refine ⟨(RingHom.injective (residue (ZMod 3))), residue_surjective⟩
  let eRes : ResidueField (ZMod 3) ≃ₐ[ZMod 3] ZMod 3 :=
    (AlgEquiv.ofBijective (Algebra.ofId (ZMod 3) (ResidueField (ZMod 3))) hres).symm
  let eFib : (PowerSeries (ZMod 3) ⊗[ZMod 3] ResidueField (ZMod 3)) ≃ₐ[ZMod 3]
      PowerSeries (ZMod 3) :=
    (Algebra.TensorProduct.congr AlgEquiv.refl eRes).trans
      (Algebra.TensorProduct.rid (ZMod 3) (ZMod 3) (PowerSeries (ZMod 3)))
  have : IsLocalRing (PowerSeries (ZMod 3) ⊗[ZMod 3] ResidueField (ZMod 3)) :=
    eFib.toRingEquiv.symm.isLocalRing
  have : IsRegularLocalRing (PowerSeries (ZMod 3)) := TauCeti.PowerSeries.isRegularLocalRing
  have hCI : IsCompleteIntersection (PowerSeries (ZMod 3) ⊗[ZMod 3] ResidueField (ZMod 3)) :=
    IsCompleteIntersection.of_ringEquiv eFib.toRingEquiv.symm
      (IsCompleteIntersection.of_isRegularLocalRing (PowerSeries (ZMod 3)))
  exact ⟨inferInstance,
    IsCompleteIntersectionAlgebra.of_surjective_mvPowerSeries e1.toAlgHom e1.surjective hCI⟩

private theorem isCompleteIntersectionAlgebra_powerSeries_of_maximalIdeal_eq_span_singleton
    (R : Type) [CommRing R] [IsLocalRing R] {x : R}
    (hmaxR : maximalIdeal R = Ideal.span {x}) :
    IsCompleteIntersectionAlgebra R (PowerSeries R) := by
  let eFin : Fin 1 ≃ Unit :=
    ⟨fun _ ↦ (), fun _ ↦ 0, fun i ↦ Subsingleton.elim _ i, fun () ↦ rfl⟩
  let e0 := MvPowerSeries.renameEquiv R eFin
  let e1 : MvPowerSeries (Fin 1) R ≃ₐ[R] PowerSeries R :=
    { e0.toRingEquiv with
      commutes' := fun r ↦ by
        rw [PowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
        exact MvPowerSeries.rename_C eFin r }
  have hker : RingHom.ker (Algebra.ofId R (ResidueField R)).toRingHom = maximalIdeal R := by
    ext z
    simp [RingHom.mem_ker, ResidueField.algebraMap_eq]
  let eRes : (R ⧸ maximalIdeal R) ≃ₐ[R] ResidueField R :=
    (Ideal.quotientEquivAlgOfEq R hker.symm).trans
      (Ideal.quotientKerAlgEquivOfSurjective (f := Algebra.ofId R (ResidueField R))
        residue_surjective)
  let eTens : (PowerSeries R ⊗[R] ResidueField R) ≃+*
      (PowerSeries R ⧸ (maximalIdeal R).map (algebraMap R (PowerSeries R))) :=
    (Algebra.TensorProduct.congr (AlgEquiv.refl : PowerSeries R ≃ₐ[R] PowerSeries R)
      eRes.symm).toRingEquiv.trans
      (Algebra.TensorProduct.quotIdealMapEquivTensorQuot (A := R) (PowerSeries R)
        (maximalIdeal R)).symm.toRingEquiv
  let π : PowerSeries R →+* PowerSeries (ResidueField R) := PowerSeries.map (residue R)
  have hπ_surj : Function.Surjective π := fun g ↦ by
    choose a ha using fun n ↦ residue_surjective (PowerSeries.coeff n g)
    refine ⟨PowerSeries.mk a, PowerSeries.ext fun n ↦ ?_⟩
    simp [π, ha n]
  have hkerπ : RingHom.ker π = (maximalIdeal R).map (algebraMap R (PowerSeries R)) := by
    rw [hmaxR, Ideal.map_span, Set.image_singleton]
    ext f
    rw [RingHom.mem_ker, Ideal.mem_span_singleton]
    constructor
    · intro hf
      have hcoeff : ∀ n : ℕ, PowerSeries.coeff n f ∈ Ideal.span {x} := fun n ↦ by
        rw [← hmaxR, ← residue_eq_zero_iff]
        exact congrArg (PowerSeries.coeff n) hf
      choose b hb using fun n ↦ Ideal.mem_span_singleton.mp (hcoeff n)
      refine ⟨PowerSeries.mk b, PowerSeries.ext fun n ↦ ?_⟩
      change PowerSeries.coeff n f =
        PowerSeries.coeff n (algebraMap R (PowerSeries R) x * PowerSeries.mk b)
      rw [PowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
        PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, hb n]
    · rintro ⟨g, rfl⟩
      rw [map_mul, PowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
        show π (PowerSeries.C x) = PowerSeries.C (residue R x) from PowerSeries.map_C _ _,
        (residue_eq_zero_iff x).mpr (hmaxR ▸ Ideal.mem_span_singleton_self x), map_zero, zero_mul]
  let eFib : (PowerSeries R ⊗[R] ResidueField R) ≃+* PowerSeries (ResidueField R) :=
    eTens.trans ((Ideal.quotEquivOfEq hkerπ.symm).trans
      (RingHom.quotientKerEquivOfSurjective hπ_surj))
  have : IsLocalRing (PowerSeries R ⊗[R] ResidueField R) := eFib.symm.isLocalRing
  have : IsRegularLocalRing (PowerSeries (ResidueField R)) := TauCeti.PowerSeries.isRegularLocalRing
  have hCI : IsCompleteIntersection (PowerSeries R ⊗[R] ResidueField R) :=
    IsCompleteIntersection.of_ringEquiv eFib.symm
      (IsCompleteIntersection.of_isRegularLocalRing (PowerSeries (ResidueField R)))
  exact IsCompleteIntersectionAlgebra.of_surjective_mvPowerSeries e1.toAlgHom e1.surjective hCI

/-- Concrete `[Nontrivial]` benchmark check over a non-field local ring: `((ZMod 3)⟦X₀⟧)⟦Y⟧` is
a nontrivial complete intersection `(ZMod 3)⟦X₀⟧`-algebra. -/
theorem isCompleteIntersectionAlgebra_powerSeries_mvPowerSeries_zmod3 :
    Nontrivial (PowerSeries (MvPowerSeries (Fin 1) (ZMod 3))) ∧
      IsCompleteIntersectionAlgebra (MvPowerSeries (Fin 1) (ZMod 3))
        (PowerSeries (MvPowerSeries (Fin 1) (ZMod 3))) := by
  let eFin : Unit ≃ Fin 1 :=
    ⟨fun () ↦ 0, fun _ ↦ (), fun () ↦ rfl, fun i ↦ Subsingleton.elim _ i⟩
  let e0 := (MvPowerSeries.renameEquiv (ZMod 3) eFin).toRingEquiv
  have hmax0 : maximalIdeal (PowerSeries (ZMod 3)) =
      Ideal.span {(PowerSeries.X : PowerSeries (ZMod 3))} := by
    rw [TauCeti.PowerSeries.maximalIdeal_eq_comap_constantCoeff, maximalIdeal_eq_bot]
    exact PowerSeries.ker_constantCoeff
  have hmaxR : maximalIdeal (MvPowerSeries (Fin 1) (ZMod 3)) =
      Ideal.span {(MvPowerSeries.X 0 : MvPowerSeries (Fin 1) (ZMod 3))} := by
    rw [← map_ringEquiv_maximalIdeal e0, hmax0, Ideal.map_span, Set.image_singleton]
    congr 2
    exact MvPowerSeries.rename_X eFin ()
  exact ⟨inferInstance,
    isCompleteIntersectionAlgebra_powerSeries_of_maximalIdeal_eq_span_singleton
      (MvPowerSeries (Fin 1) (ZMod 3)) hmaxR⟩

end IsLocalRing

/-- Being a complete intersection `R`-algebra is invariant under `R`-algebra isomorphisms. -/
theorem AlgEquiv.isCompleteIntersectionAlgebra_iff
    {R : Type u} [CommRing R] [IsLocalRing R]
    {A : Type v} [CommRing A] [Algebra R A]
    {B : Type w} [CommRing B] [Algebra R B]
    (e : A ≃ₐ[R] B) :
    IsLocalRing.IsCompleteIntersectionAlgebra R A ↔
      IsLocalRing.IsCompleteIntersectionAlgebra R B :=
  ⟨IsLocalRing.IsCompleteIntersectionAlgebra.of_algEquiv e,
    IsLocalRing.IsCompleteIntersectionAlgebra.of_algEquiv e.symm⟩

/-! ### 3. Tight closure products, powers, and bracket-power bounds -/

namespace Ideal

open _root_.Ideal

section TightClosurePower

variable {R : Type*} [CommRing R]

/-- The product of tight closures of ideals is contained in the tight closure of their product:
`I^* * J^* ≤ (I * J)^*`. -/
theorem tightClosure_mul_tightClosure_le (I J : Ideal R) (p : ℕ) [ExpChar R p] :
    I.tightClosure p * J.tightClosure p ≤ (I * J).tightClosure p := by
  refine Ideal.mul_le.mpr fun x hx y hy ↦ ?_
  rw [mem_tightClosure_iff] at hx hy ⊢
  rcases hx with ⟨c₁, hc₁, E₁, hE₁⟩
  rcases hy with ⟨c₂, hc₂, E₂, hE₂⟩
  refine ⟨c₁ * c₂, (Ring.minimalPrimeCompl R).mul_mem hc₁ hc₂, max E₁ E₂, fun e he ↦ ?_⟩
  have hmul : c₁ * c₂ * (x * y) ^ p ^ e = (c₁ * x ^ p ^ e) * (c₂ * y ^ p ^ e) := by
    rw [mul_pow]; ring
  rw [hmul, mul_frobeniusBracketPow]
  exact Ideal.mul_mem_mul (hE₁ e ((le_max_left E₁ E₂).trans he))
    (hE₂ e ((le_max_right E₁ E₂).trans he))

/-- For every `n : ℕ`, the `n`-th power of the tight closure of `I` is contained in the tight
closure of `I ^ n`: `(I^*) ^ n ≤ (I ^ n)^*`. -/
theorem pow_tightClosure_le_tightClosure_pow (I : Ideal R) (p n : ℕ) [ExpChar R p] :
    I.tightClosure p ^ n ≤ (I ^ n).tightClosure p := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero, Ideal.one_eq_top]
    exact (⊤ : Ideal R).le_tightClosure p
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (Ideal.mul_mono_left ih).trans (tightClosure_mul_tightClosure_le (I ^ n) I p)

end TightClosurePower

section BracketPowerRange

variable {R : Type*} [CommSemiring R]

/-- For a family `a : Fin t → R` with `1 ≤ t`, the `(t * p ^ n)`-th power of `Ideal.span
(Set.range a)` is contained in its `n`-th Frobenius bracket power
`(Ideal.span (Set.range a))^[p^n]`. -/
theorem pow_mul_le_frobeniusBracketPow_of_span_range {t : ℕ} (a : Fin t → R) (ht : 1 ≤ t)
    (p n : ℕ) [ExpChar R p] :
    Ideal.span (Set.range a) ^ (t * p ^ n) ≤
      (Ideal.span (Set.range a)).frobeniusBracketPow p n := by
  classical
  let s : Finset R := Finset.univ.image a
  have hs : (s : Set R) = Set.range a := by
    ext x
    simp [s]
  have hcard : s.card ≤ t := Finset.card_image_le.trans_eq (Finset.card_fin t)
  have hq : 1 ≤ p ^ n := expChar_pow_pos R p n
  have hexp : s.card * (p ^ n - 1) + 1 ≤ t * p ^ n := by
    calc s.card * (p ^ n - 1) + 1
        ≤ t * (p ^ n - 1) + t := Nat.add_le_add (Nat.mul_le_mul_right _ hcard) ht
      _ = t * (p ^ n - 1 + 1) := by ring
      _ = t * p ^ n := by rw [Nat.sub_add_cancel hq]
  rw [← hs]
  exact (Ideal.pow_le_pow_right hexp).trans (pow_le_frobeniusBracketPow_span_finset s p n)

end BracketPowerRange

end Ideal

end Papers.arxiv_0806_2808
