module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhammad Naeem, "Cohen-Macaulay monomial
   ideals of codimension 2", arXiv:0804.0475 (v1), https://arxiv.org/abs/0804.0475. Original paper
   copyright (c) 2008 Muhammad Naeem, licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Papers.arxiv_0804_0475.Defs
public import Papers.arxiv_0804_0475.GenericTreeIdeal
public import Papers.arxiv_0804_0475.TaylorSyzygies

import PaperLib.RingTheory.CohenMacaulay.PerfectModule
import PaperLib.RingTheory.CohenMacaulay.Permanence.Constructions
import PaperLib.RingTheory.CohenMacaulay.Unmixed.Macaulay
import PaperLib.RingTheory.Depth.Grade
import PaperLib.RingTheory.GradedResolution.BettiTable
import PaperLib.RingTheory.GradedResolution.PolynomialBetti
import PaperLib.RingTheory.HilbertBurch.Basic
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.CategoryTheory.Abelian.Projective.Dimension
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
import Mathlib.RingTheory.Ideal.UFD
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import TauCeti.Algebra.Category.ModuleCat.Projective.Dimension
import TauCeti.Algebra.Module.GradedModule.DirectSum
import TauCeti.Algebra.Module.GradedModule.Generated
import TauCeti.Algebra.Module.GradedModule.Shift

/-!
# Converse Hilbert–Burch Theorem, Linear Resolutions, and Tree Ideals

This module formalizes the converse Hilbert–Burch machinery, linear-resolution criterion for
degree-`1` Hilbert–Burch matrices, Corollary 1.3, and Theorem 1.5(b) (together with its sharp
properness criterion and `Fin 3` erratum witness) of Muhammad Naeem, *Cohen-Macaulay monomial
ideals of codimension 2* (`arXiv:0804.0475v1`), under standard Lean axioms:

1. **Converse Hilbert–Burch theorem and syzygy bases**:
   `isCohenMacaulayMonomialCodimTwo_of_isRelPrime_rowMatrixSignedMinor`,
   `syzygyModule_eq_span_rows_of_isRelPrime`, and
   `syzygyModule_eq_span_signed_rows_of_isRelPrime`.
2. **Linear resolutions from linear Hilbert–Burch matrices**:
   `hasLinearResolution_of_linear_hilbertBurch`.
3. **Tree gcd induction**: `isRelPrime_substitutedTreeGen`.
4. **Corollary 1.3**: `isCohenMacaulayMonomialCodimTwo_genericTreeIdeal` and
   `hasLinearResolution_genericTreeIdeal`.
5. **Theorem 1.5(b), sharp properness, and `Fin 3` counterexample**:
   `isCohenMacaulayMonomialCodimTwo_substitutedTreeIdeal`, `substitutedTreeIdeal_ne_top_iff`,
   `isCohenMacaulayMonomialCodimTwo_substitutedTreeIdeal_of_ne_one`, and
   `finThree_unitIdeal_counterexample`.

## Main declarations

* `Papers.arxiv_0804_0475.isCohenMacaulayMonomialCodimTwo_of_isRelPrime_rowMatrixSignedMinor`
* `Papers.arxiv_0804_0475.syzygyModule_eq_span_rows_of_isRelPrime`
* `Papers.arxiv_0804_0475.hasLinearResolution_of_linear_hilbertBurch`
* `Papers.arxiv_0804_0475.isRelPrime_substitutedTreeGen`
* `Papers.arxiv_0804_0475.isCohenMacaulayMonomialCodimTwo_genericTreeIdeal`
* `Papers.arxiv_0804_0475.isCohenMacaulayMonomialCodimTwo_substitutedTreeIdeal`
* `Papers.arxiv_0804_0475.finThree_unitIdeal_counterexample`

## Source correspondence

* Corollary 1.3: `isCohenMacaulayMonomialCodimTwo_genericTreeIdeal`.
* Theorem 1.5(b): `isRelPrime_substitutedTreeGen`,
  `isCohenMacaulayMonomialCodimTwo_substitutedTreeIdeal`, `substitutedTreeIdeal_ne_top_iff`,
  `isCohenMacaulayMonomialCodimTwo_substitutedTreeIdeal_of_ne_one`,
  `finThree_unitIdeal_counterexample`.
-/

public section

open scoped BigOperators DirectSum

namespace Papers.arxiv_0804_0475

/-! ### 1. Converse Hilbert–Burch theorem and syzygy bases -/

section ConverseHilbertBurch

open CategoryTheory

universe u v

private lemma two_le_height_of_isRelPrime_signedMaximalMinor {R : Type*} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] {m : ℕ} (B : Matrix (Fin (m + 1)) (Fin m) R)
    (hrel : ∀ d : R, (∀ k : Fin (m + 1), d ∣ B.signedMaximalMinor k) → IsUnit d) :
    (2 : ℕ∞) ≤ (Ideal.span (Set.range B.signedMaximalMinor)).height := by
  let I : Ideal R := Ideal.span (Set.range B.signedMaximalMinor)
  rw [Ideal.height_eq_inf_minimalPrimes]
  refine le_iInf₂ fun p hp ↦ ?_
  have hp_prime : p.IsPrime := hp.1.1
  have hI_le_p : I ≤ p := hp.1.2
  have hp_ne_bot : p ≠ ⊥ := by
    obtain ⟨k, hk⟩ := B.exists_signedMaximalMinor_ne_zero_of_isRelPrime hrel
    intro hbot
    have hmem : B.signedMaximalMinor k ∈ p := hI_le_p (Ideal.subset_span ⟨k, rfl⟩)
    rw [hbot, Ideal.mem_bot] at hmem
    exact hk hmem
  by_contra hlt
  have hle1 : p.height ≤ 1 := by
    cases hh : p.height with
    | top =>
        rw [hh] at hlt
        exact absurd le_top hlt
    | coe n =>
        rw [hh] at hlt
        have hn : n < 2 := by exact_mod_cast lt_of_not_ge hlt
        have hn1 : n ≤ 1 := by omega
        exact_mod_cast hn1
  have hpos : (1 : ℕ∞) ≤ p.height := by
    have hlt_bot : (⊥ : Ideal R) < p := bot_lt_iff_ne_bot.mpr hp_ne_bot
    have hprime_bot : (⊥ : Ideal R).IsPrime := Ideal.isPrime_bot
    have : (⊥ : Ideal R).FiniteHeight :=
      ⟨Or.inr (by rw [Ideal.height_bot]; decide)⟩
    have hstrict : (⊥ : Ideal R).height < p.height :=
      Ideal.height_strict_mono_of_isPrime hlt_bot
    rw [Ideal.height_bot] at hstrict
    exact Order.one_le_iff_pos.mpr hstrict
  have hp_ht1 : p.height = 1 := le_antisymm hle1 hpos
  have hp_princ : p.IsPrincipal := UniqueFactorizationMonoid.isPrincipal_of_height_eq_one hp_ht1
  obtain ⟨q, hq⟩ := hp_princ
  have hq_unit : IsUnit q := hrel q fun k ↦ by
    have hmem : B.signedMaximalMinor k ∈ p := hI_le_p (Ideal.subset_span ⟨k, rfl⟩)
    rw [hq] at hmem
    exact Ideal.mem_span_singleton.mp hmem
  have hp_top : p = ⊤ := by
    rw [hq, Ideal.span_singleton_eq_top]
    exact hq_unit
  exact hp_prime.ne_top hp_top

private lemma hasProjectiveDimensionLE_two_quotient_of_isRelPrime {R : Type u} [CommRing R]
    [IsDomain R] [UniqueFactorizationMonoid R] {m : ℕ} (B : Matrix (Fin (m + 1)) (Fin m) R)
    (hrel : ∀ d : R, (∀ k : Fin (m + 1), d ∣ B.signedMaximalMinor k) → IsUnit d) :
    HasProjectiveDimensionLE
      (ModuleCat.of R (R ⧸ Ideal.span (Set.range B.signedMaximalMinor))) 2 := by
  let I : Ideal R := Ideal.span (Set.range B.signedMaximalMinor)
  have hinj : Function.Injective B.mulVecLin :=
    B.mulVecLin_injective_of_isRelPrime_signedMaximalMinor hrel
  have hexact : Function.Exact B.mulVecLin B.hilbertBurchMinorLin :=
    B.exact_mulVecLin_hilbertBurchMinorLin_of_isRelPrime hrel
  have hrange : LinearMap.range B.hilbertBurchMinorLin = I := B.range_hilbertBurchMinorLin
  let φ : (Fin (m + 1) → R) →ₗ[R] I :=
    B.hilbertBurchMinorLin.codRestrict I fun v ↦ hrange ▸ LinearMap.mem_range_self _ v
  have hφ_surj : Function.Surjective φ := fun ⟨x, hx⟩ ↦ by
    obtain ⟨v, hv⟩ := hrange.symm ▸ hx
    exact ⟨v, Subtype.ext hv⟩
  have hker_eq : LinearMap.ker φ = LinearMap.range B.mulVecLin := by
    rw [← LinearMap.exact_iff.mp hexact]
    ext v
    rw [LinearMap.mem_ker, LinearMap.mem_ker, Subtype.ext_iff]
    rfl
  let eKer : (Fin m → R) ≃ₗ[R] LinearMap.ker φ :=
    (LinearEquiv.ofInjective B.mulVecLin hinj).trans (LinearEquiv.ofEq _ _ hker_eq.symm)
  have hproj_ker : Module.Projective R (LinearMap.ker φ) := Module.Projective.of_equiv eKer
  have hcat_proj : CategoryTheory.Projective (ModuleCat.of R (LinearMap.ker φ)) :=
    (IsProjective.iff_projective (R := R) (P := LinearMap.ker φ)).mp hproj_ker
  have hpd_ker : HasProjectiveDimensionLE (ModuleCat.of R (LinearMap.ker φ)) 0 :=
    (CategoryTheory.projective_iff_hasProjectiveDimensionLE_zero
      (X := ModuleCat.of R (LinearMap.ker φ))).mp hcat_proj
  have hpd_I : HasProjectiveDimensionLE (ModuleCat.of R I) 1 :=
    (LinearMap.hasProjectiveDimensionLE_succ_iff_ker hφ_surj 0).mpr hpd_ker
  let eI : ModuleCat.of R I ≃ₗ[R] ModuleCat.of R (LinearMap.ker I.mkQ) :=
    LinearEquiv.ofEq _ _ (Submodule.ker_mkQ I).symm
  have hpd_kerQ : HasProjectiveDimensionLE (ModuleCat.of R (LinearMap.ker I.mkQ)) 1 :=
    ModuleCat.hasProjectiveDimensionLE_of_linearEquiv.{u, u} eI 1
  exact (LinearMap.hasProjectiveDimensionLE_succ_iff_ker I.mkQ_surjective 1).mpr hpd_kerQ

/-- **Converse Hilbert–Burch Theorem** in `MvPolynomial σ K`: if `A` is an `m × (m + 1)` matrix
whose signed maximal minors are relatively prime and generate a proper monomial ideal `I`, then `I`
is a Cohen–Macaulay monomial ideal of codimension `2`. -/
theorem isCohenMacaulayMonomialCodimTwo_of_isRelPrime_rowMatrixSignedMinor
    {σ : Type u} {K : Type v} [Field K] [Finite σ] {m : ℕ}
    (A : Matrix (Fin m) (Fin (m + 1)) (MvPolynomial σ K))
    (hmon : MvPolynomial.IsMonomialIdeal (Ideal.span (Set.range (rowMatrixSignedMinor A))))
    (hne : Ideal.span (Set.range (rowMatrixSignedMinor A)) ≠ ⊤)
    (hrel : ∀ d : MvPolynomial σ K,
      (∀ k : Fin (m + 1), d ∣ rowMatrixSignedMinor A k) → IsUnit d) :
    IsCohenMacaulayMonomialCodimTwo (Ideal.span (Set.range (rowMatrixSignedMinor A))) := by
  let S := MvPolynomial σ K
  let B : Matrix (Fin (m + 1)) (Fin m) S := A.transpose
  have hrange_eq : Set.range (rowMatrixSignedMinor A) = Set.range B.signedMaximalMinor := by
    ext x
    simp [rowMatrixSignedMinor_def, B]
  let I : Ideal S := Ideal.span (Set.range B.signedMaximalMinor)
  have hI_eq : Ideal.span (Set.range (rowMatrixSignedMinor A)) = I := by
    rw [hrange_eq]
  rw [hI_eq] at hmon hne ⊢
  have hrel' : ∀ d : S, (∀ k : Fin (m + 1), d ∣ B.signedMaximalMinor k) → IsUnit d := by
    simpa [rowMatrixSignedMinor_def, B] using hrel
  have hpd_le : HasProjectiveDimensionLE (ModuleCat.of S (S ⧸ I)) 2 :=
    hasProjectiveDimensionLE_two_quotient_of_isRelPrime B hrel'
  have hpd_le2 : projectiveDimension (ModuleCat.of S (S ⧸ I)) ≤ (2 : WithBot ℕ∞) :=
    (projectiveDimension_le_iff _ 2).mpr hpd_le
  have hpd_ne_top : projectiveDimension (ModuleCat.of S (S ⧸ I)) ≠ ⊤ := by
    intro htop
    rw [htop] at hpd_le2
    exact ENat.natCast_ne_top 2 (WithBot.coe_inj.mp (top_unique hpd_le2))
  have hht_ge : (2 : ℕ∞) ≤ I.height :=
    two_le_height_of_isRelPrime_signedMaximalMinor B hrel'
  have : TauCeti.Ring.IsCohenMacaulay S := MvPolynomial.instIsCohenMacaulay
  have hgrade_eq : I.depth (ModuleCat.of S S) = I.height :=
    TauCeti.Ring.IsCohenMacaulay.grade_eq_height I
  have hgrade_le_pd : (I.depth (ModuleCat.of S S) : WithBot ℕ∞) ≤
      projectiveDimension (ModuleCat.of S (S ⧸ I)) :=
    Ideal.depth_self_le_projectiveDimension_quotient hne hpd_ne_top
  have hht_le2 : I.height ≤ 2 := by
    have h1 : (I.height : WithBot ℕ∞) ≤ (2 : WithBot ℕ∞) := by
      rw [← hgrade_eq]
      exact hgrade_le_pd.trans hpd_le2
    exact WithBot.coe_le_coe.mp h1
  have hht_eq : I.height = 2 := le_antisymm hht_le2 hht_ge
  have hpd_eq : projectiveDimension (ModuleCat.of S (S ⧸ I)) = (2 : WithBot ℕ∞) := by
    refine le_antisymm hpd_le2 ?_
    have h2 : (2 : WithBot ℕ∞) = (I.depth (ModuleCat.of S S) : WithBot ℕ∞) := by
      rw [hgrade_eq, hht_eq]
      rfl
    rw [h2]
    exact hgrade_le_pd
  have hperf : I.IsPerfect := by
    rw [Ideal.isPerfect_iff]
    refine ⟨hne, hpd_ne_top, ?_⟩
    rw [hgrade_eq, hht_eq, hpd_eq]
    rfl
  exact isCohenMacaulayMonomialCodimTwo_iff.mpr ⟨hmon, hperf.isCohenMacaulay_quotient, hht_eq⟩

/-- When `A` is an `m × (m + 1)` matrix with relatively prime signed maximal minors and `v` agrees
with `rowMatrixSignedMinor A` up to signs `ε : Fin (m + 1) → ℤˣ`, the sign-adjusted rows of `A`
form an `MvPolynomial σ K`-linearly independent spanning set of `syzygyModule v`. -/
theorem syzygyModule_eq_span_signed_rows_of_isRelPrime {σ : Type u} {K : Type v} [Field K] {m : ℕ}
    (A : Matrix (Fin m) (Fin (m + 1)) (MvPolynomial σ K))
    (v : Fin (m + 1) → MvPolynomial σ K) (ε : Fin (m + 1) → ℤˣ)
    (hv : ∀ k : Fin (m + 1), v k = ((ε k : ℤ) : MvPolynomial σ K) * rowMatrixSignedMinor A k)
    (hrel : ∀ d : MvPolynomial σ K,
      (∀ k : Fin (m + 1), d ∣ rowMatrixSignedMinor A k) → IsUnit d) :
    let rows : Fin m → Fin (m + 1) → MvPolynomial σ K :=
      fun r k ↦ ((ε k : ℤ) : MvPolynomial σ K) * A r k
    LinearIndependent (MvPolynomial σ K) rows ∧
      Submodule.span (MvPolynomial σ K) (Set.range rows) = syzygyModule v := by
  intro rows
  let S := MvPolynomial σ K
  let B : Matrix (Fin (m + 1)) (Fin m) S := A.transpose
  have hrel' : ∀ d : S, (∀ k : Fin (m + 1), d ∣ B.signedMaximalMinor k) → IsUnit d := by
    simpa [rowMatrixSignedMinor_def, B] using hrel
  have hinj : Function.Injective B.mulVecLin :=
    B.mulVecLin_injective_of_isRelPrime_signedMaximalMinor hrel'
  have hexact : Function.Exact B.mulVecLin B.hilbertBurchMinorLin :=
    B.exact_mulVecLin_hilbertBurchMinorLin_of_isRelPrime hrel'
  have hε_sq : ∀ k : Fin (m + 1), ((ε k : ℤ) : S) * ((ε k : ℤ) : S) = 1 := fun k ↦ by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
  let eSign : (Fin (m + 1) → S) ≃ₗ[S] (Fin (m + 1) → S) :=
    { toFun := fun f k ↦ ((ε k : ℤ) : S) * f k
      invFun := fun f k ↦ ((ε k : ℤ) : S) * f k
      left_inv := fun f ↦ by funext k; simp [← mul_assoc, hε_sq k]
      right_inv := fun f ↦ by funext k; simp [← mul_assoc, hε_sq k]
      map_add' := fun f g ↦ by funext k; simp [mul_add]
      map_smul' := fun c f ↦ by funext k; simp; ring }
  have hlin_comb : ∀ c : Fin m → S, ∑ r : Fin m, c r • rows r = eSign (B.mulVecLin c) := fun c ↦ by
    funext k
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, rows, eSign, LinearEquiv.coe_mk,
      LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, B,
      Matrix.transpose_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ by ring
  constructor
  · rw [Fintype.linearIndependent_iff]
    intro c hc
    have hzero : eSign (B.mulVecLin c) = 0 := by rw [← hlin_comb c, hc]
    have hB0 : B.mulVecLin c = 0 := eSign.injective (by simpa using hzero)
    have hc0 : c = 0 := hinj (by simpa using hB0)
    intro r
    exact congrFun hc0 r
  · ext f
    rw [mem_syzygyModule_iff, Submodule.mem_span_range_iff_exists_fun]
    constructor
    · rintro ⟨c, rfl⟩
      rw [hlin_comb c]
      have hker := (LinearMap.exact_iff.mp hexact).ge (LinearMap.mem_range_self B.mulVecLin c)
      rw [LinearMap.mem_ker, Matrix.hilbertBurchMinorLin_apply] at hker
      calc
        ∑ k : Fin (m + 1), eSign (B.mulVecLin c) k * v k
          = ∑ k : Fin (m + 1), B.signedMaximalMinor k * B.mulVecLin c k := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            simp only [eSign, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, hv k,
              rowMatrixSignedMinor_def, B]
            calc
              ((ε k : ℤ) : S) * B.mulVecLin c k * (((ε k : ℤ) : S) * B.signedMaximalMinor k)
                = (((ε k : ℤ) : S) * ((ε k : ℤ) : S)) *
                    (B.signedMaximalMinor k * B.mulVecLin c k) := by ring
              _ = B.signedMaximalMinor k * B.mulVecLin c k := by rw [hε_sq k, one_mul]
        _ = 0 := hker
    · intro hf
      have hker : eSign f ∈ LinearMap.ker B.hilbertBurchMinorLin := by
        rw [LinearMap.mem_ker, Matrix.hilbertBurchMinorLin_apply]
        calc
          ∑ k : Fin (m + 1), B.signedMaximalMinor k * eSign f k
            = ∑ k : Fin (m + 1), f k * v k := by
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              simp only [eSign, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, hv k,
                rowMatrixSignedMinor_def, B]
              ring
          _ = 0 := hf
      obtain ⟨c, hc⟩ := (LinearMap.exact_iff.mp hexact).le hker
      refine ⟨c, ?_⟩
      rw [hlin_comb c, hc]
      exact eSign.left_inv f

/-- When `A` is an `m × (m + 1)` matrix with relatively prime signed maximal minors, `v` agrees with
`rowMatrixSignedMinor A` up to signs, and every row of `A` already lies in `syzygyModule v`, the
rows of `A` themselves are `MvPolynomial σ K`-linearly independent and span `syzygyModule v`. -/
theorem syzygyModule_eq_span_rows_of_isRelPrime {σ : Type u} {K : Type v} [Field K] {m : ℕ}
    (A : Matrix (Fin m) (Fin (m + 1)) (MvPolynomial σ K))
    (v : Fin (m + 1) → MvPolynomial σ K)
    (hv : ∀ k : Fin (m + 1),
      ∃ s : ℤˣ, v k = ((s : ℤ) : MvPolynomial σ K) * rowMatrixSignedMinor A k)
    (hrows : ∀ r : Fin m, A r ∈ syzygyModule v)
    (hrel : ∀ d : MvPolynomial σ K,
      (∀ k : Fin (m + 1), d ∣ rowMatrixSignedMinor A k) → IsUnit d) :
    LinearIndependent (MvPolynomial σ K) (fun r : Fin m ↦ A r) ∧
      Submodule.span (MvPolynomial σ K) (Set.range fun r : Fin m ↦ A r) = syzygyModule v := by
  let S := MvPolynomial σ K
  let B : Matrix (Fin (m + 1)) (Fin m) S := A.transpose
  have hrel' : ∀ d : S, (∀ k : Fin (m + 1), d ∣ B.signedMaximalMinor k) → IsUnit d := by
    simpa [rowMatrixSignedMinor_def, B] using hrel
  have hker_v : ∀ r : Fin m, ∑ k : Fin (m + 1), v k * B k r = 0 := fun r ↦ by
    have hr := (mem_syzygyModule_iff).mp (hrows r)
    simpa [B, mul_comm] using hr
  obtain ⟨c, hc⟩ := B.exists_eq_smul_signedMaximalMinor_of_isRelPrime hrel' hker_v
  obtain ⟨k₀, hk₀⟩ := B.exists_signedMaximalMinor_ne_zero_of_isRelPrime hrel'
  obtain ⟨s₀, hs₀⟩ := hv k₀
  have hc_eq : c = ((s₀ : ℤ) : S) := by
    have h1 : v k₀ = c * B.signedMaximalMinor k₀ := congrFun hc k₀
    rw [hs₀, rowMatrixSignedMinor_def] at h1
    exact mul_right_cancel₀ hk₀ h1.symm
  have hv_const : ∀ k : Fin (m + 1), v k = ((s₀ : ℤ) : S) * rowMatrixSignedMinor A k := fun k ↦ by
    have h1 : v k = c * B.signedMaximalMinor k := congrFun hc k
    rw [h1, hc_eq, rowMatrixSignedMinor_def]
  have hs₀_sq : ((s₀ : ℤ) : S) * ((s₀ : ℤ) : S) = 1 := by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
  obtain ⟨hli, hspan⟩ := syzygyModule_eq_span_signed_rows_of_isRelPrime A v (fun _ ↦ s₀) hv_const
    hrel
  have hscaled : (fun r : Fin m ↦ fun k ↦ ((s₀ : ℤ) : S) * A r k) =
      fun r : Fin m ↦ ((s₀ : ℤ) : S) • A r := by
    funext r k; rfl
  rw [hscaled] at hli hspan
  constructor
  · rw [Fintype.linearIndependent_iff] at hli ⊢
    intro a ha
    refine hli a ?_
    calc
      ∑ r : Fin m, a r • ((s₀ : ℤ) : S) • A r
        = ((s₀ : ℤ) : S) • ∑ r : Fin m, a r • A r := by
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun r _ ↦ smul_comm _ _ _
      _ = 0 := by rw [ha, smul_zero]
  · rw [← hspan]
    refine le_antisymm ?_ ?_
    · rw [Submodule.span_le]
      rintro _ ⟨r, rfl⟩
      dsimp only
      have hr : A r = ((s₀ : ℤ) : S) • (((s₀ : ℤ) : S) • A r) := by
        rw [smul_smul, hs₀_sq, one_smul]
      rw [hr]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨r, rfl⟩
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)

end ConverseHilbertBurch

/-! ### 2. Linear resolution from a linear Hilbert–Burch matrix -/

section LinearResolution

universe u v

private def hbTermCount (m : ℕ) : ℕ → ℕ
  | 0 => m + 1
  | 1 => m
  | _ + 2 => 0

private noncomputable def shiftedFunGrading (σ : Type u) (K : Type v) [Field K]
    (r : ℕ) (c : ℤ) : TauCeti.InternalGrading K (Fin r → MvPolynomial σ K) ℤ :=
  let _ : GradedAlgebra (TauCeti.mvPolynomialGrade σ K) :=
    TauCeti.mvPolynomialGradedAlgebra σ K
  (TauCeti.InternalGrading.directSum (fun _ : Fin r ↦
    (TauCeti.InternalGrading.ofDecomposition (TauCeti.mvPolynomialGrade σ K)).shift c)).map
      (DirectSum.linearEquivFunOnFintype K (Fin r) (fun _ ↦ MvPolynomial σ K))

private lemma mem_shiftedFunGrading_piece_iff (σ : Type u) (K : Type v) [Field K]
    (r : ℕ) (c p : ℤ) (x : Fin r → MvPolynomial σ K) :
    x ∈ (shiftedFunGrading σ K r c).piece p ↔
      ∀ i : Fin r, x i ∈ TauCeti.mvPolynomialGrade σ K (p + c) := by
  let _ : GradedAlgebra (TauCeti.mvPolynomialGrade σ K) :=
    TauCeti.mvPolynomialGradedAlgebra σ K
  let e := DirectSum.linearEquivFunOnFintype K (Fin r) (fun _ ↦ MvPolynomial σ K)
  rw [shiftedFunGrading, TauCeti.InternalGrading.map_piece, Submodule.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩ i
    rw [TauCeti.InternalGrading.directSum_piece,
      TauCeti.InternalGrading.mem_directSumPiece_iff] at hy
    simpa [TauCeti.InternalGrading.shift_piece,
      TauCeti.InternalGrading.ofDecomposition_piece] using hy i
  · intro hx
    refine ⟨e.symm x, ?_, e.apply_symm_apply x⟩
    rw [TauCeti.InternalGrading.directSum_piece, TauCeti.InternalGrading.mem_directSumPiece_iff]
    intro i
    have happly : (e.symm x) i = x i := congrFun (e.apply_symm_apply x) i
    rw [TauCeti.InternalGrading.shift_piece, TauCeti.InternalGrading.ofDecomposition_piece, happly]
    exact hx i

private lemma gradedSMul_shiftedFunGrading (σ : Type u) (K : Type v) [Field K]
    (r : ℕ) (c : ℤ) :
    let _ : GradedAlgebra (TauCeti.mvPolynomialGrade σ K) :=
      TauCeti.mvPolynomialGradedAlgebra σ K
    SetLike.GradedSMul (TauCeti.mvPolynomialGrade σ K) (shiftedFunGrading σ K r c).piece := by
  let _ : GradedAlgebra (TauCeti.mvPolynomialGrade σ K) :=
    TauCeti.mvPolynomialGradedAlgebra σ K
  refine ⟨fun {i j} a x ha hx ↦ ?_⟩
  rw [mem_shiftedFunGrading_piece_iff] at hx ⊢
  intro k
  have hmul := SetLike.GradedMul.mul_mem ha (hx k)
  simpa [add_assoc] using hmul

private lemma isGeneratedInDegree_shiftedFunGrading (σ : Type u) (K : Type v) [Field K]
    (r : ℕ) (d : ℤ) :
    (shiftedFunGrading σ K r (-d)).IsGeneratedInDegree (MvPolynomial σ K) d := by
  let _ : GradedAlgebra (TauCeti.mvPolynomialGrade σ K) :=
    TauCeti.mvPolynomialGradedAlgebra σ K
  let eS : (DirectSum (Fin r) fun _ ↦ MvPolynomial σ K) ≃ₗ[MvPolynomial σ K]
      (Fin r → MvPolynomial σ K) :=
    DirectSum.linearEquivFunOnFintype (MvPolynomial σ K) (Fin r) (fun _ ↦ MvPolynomial σ K)
  change ((TauCeti.InternalGrading.directSum (fun _ : Fin r ↦
    (TauCeti.InternalGrading.ofDecomposition (TauCeti.mvPolynomialGrade σ K)).shift (-d))).map
      (eS.restrictScalars K)).IsGeneratedInDegree (MvPolynomial σ K) d
  rw [TauCeti.InternalGrading.isGeneratedInDegree_map_iff]
  refine TauCeti.InternalGrading.isGeneratedInDegree_directSum _ d fun _ ↦ ?_
  rw [TauCeti.InternalGrading.isGeneratedInDegree_shift_iff, add_neg_cancel,
    TauCeti.InternalGrading.isGeneratedInDegree_iff]
  intro f
  have h1 : (1 : MvPolynomial σ K) ∈
      (TauCeti.InternalGrading.ofDecomposition (TauCeti.mvPolynomialGrade σ K)).piece 0 := by
    rw [TauCeti.InternalGrading.ofDecomposition_piece]
    exact SetLike.GradedOne.one_mem
  have hf : f = f • (1 : MvPolynomial σ K) := by simp
  rw [hf]
  exact Submodule.smul_mem _ f (Submodule.subset_span h1)

/-- If `A` is an `m × (m + 1)` matrix over `MvPolynomial σ K` whose entries are all homogeneous of
degree `1` and whose signed maximal minors are relatively prime, then the ideal generated by its
signed maximal minors admits an `m`-linear graded projective resolution (`HasLinearResolution`). -/
theorem hasLinearResolution_of_linear_hilbertBurch {σ : Type u} {K : Type v} [Field K] {m : ℕ}
    (A : Matrix (Fin m) (Fin (m + 1)) (MvPolynomial σ K))
    (hdeg : ∀ k l, A k l ∈ TauCeti.mvPolynomialGrade σ K 1)
    (hrel : ∀ d : MvPolynomial σ K,
      (∀ k : Fin (m + 1), d ∣ rowMatrixSignedMinor A k) → IsUnit d) :
    HasLinearResolution (Ideal.span (Set.range (rowMatrixSignedMinor A))) := by
  let S := MvPolynomial σ K
  let _ : GradedAlgebra (TauCeti.mvPolynomialGrade σ K) :=
    TauCeti.mvPolynomialGradedAlgebra σ K
  let B : Matrix (Fin (m + 1)) (Fin m) S := A.transpose
  have hrange_eq : Set.range (rowMatrixSignedMinor A) = Set.range B.signedMaximalMinor := by
    ext x
    simp [rowMatrixSignedMinor_def, B]
  let I : Ideal S := Ideal.span (Set.range B.signedMaximalMinor)
  have hI_eq : Ideal.span (Set.range (rowMatrixSignedMinor A)) = I := by rw [hrange_eq]
  rw [hI_eq, hasLinearResolution_iff]
  have hrel' : ∀ d : S, (∀ k : Fin (m + 1), d ∣ B.signedMaximalMinor k) → IsUnit d := by
    simpa [rowMatrixSignedMinor_def, B] using hrel
  have hB_hom : ∀ i j, (B i j).IsHomogeneous 1 := fun i j ↦ by
    have h1 := hdeg j i
    rw [show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl, TauCeti.mvPolynomialGrade_natCast] at h1
    exact (MvPolynomial.mem_homogeneousSubmodule _ _).mp h1
  have hminor_deg : ∀ k : Fin (m + 1), B.signedMaximalMinor k ∈ TauCeti.mvPolynomialGrade σ K m :=
    fun k ↦ by
      have hbal : (m : ℤ) =
          Matrix.hilbertBurchMinorDegree (fun _ : Fin (m + 1) ↦ (m : ℤ))
            (fun _ : Fin m ↦ ((m + 1 : ℕ) : ℤ)) k := by
        rw [Matrix.hilbertBurchMinorDegree_def]
        simp
        ring
      have hhom : (B.signedMaximalMinor k).IsHomogeneous m :=
        Matrix.isHomogeneous_signedMaximalMinor B (fun _ ↦ (m : ℤ)) (fun _ ↦ ((m + 1 : ℕ) : ℤ))
          (fun _ _ ↦ 1) hB_hom (fun _ _ _ ↦ by push_cast; ring) k m hbal
      rw [TauCeti.mvPolynomialGrade_natCast, MvPolynomial.mem_homogeneousSubmodule]
      exact hhom
  have hI_hom : I.IsHomogeneous (TauCeti.mvPolynomialGrade σ K) := by
    refine Ideal.homogeneous_span (TauCeti.mvPolynomialGrade σ K) _ ?_
    rintro _ ⟨k, rfl⟩
    exact ⟨(m : ℤ), hminor_deg k⟩
  have hinj : Function.Injective B.mulVecLin :=
    B.mulVecLin_injective_of_isRelPrime_signedMaximalMinor hrel'
  have hexact : Function.Exact B.mulVecLin B.hilbertBurchMinorLin :=
    B.exact_mulVecLin_hilbertBurchMinorLin_of_isRelPrime hrel'
  have hrange : LinearMap.range B.hilbertBurchMinorLin = I := B.range_hilbertBurchMinorLin
  let π : (Fin (m + 1) → S) →ₗ[S] I :=
    B.hilbertBurchMinorLin.codRestrict I fun v ↦ hrange ▸ LinearMap.mem_range_self _ v
  have hπ_surj : Function.Surjective π := fun ⟨x, hx⟩ ↦ by
    obtain ⟨v, hv⟩ := hrange.symm ▸ hx
    exact ⟨v, Subtype.ext hv⟩
  have hπ_hom : TauCeti.LinearMap.IsHomogeneous π (shiftedFunGrading σ K (m + 1) (-m)).piece
      (TauCeti.GradedModuleCat.ofIdeal (TauCeti.mvPolynomialGrade σ K) I hI_hom).grading.piece 0 :=
    TauCeti.LinearMap.isHomogeneous_def.mpr fun p v hv ↦ by
      rw [mem_shiftedFunGrading_piece_iff] at hv
      rw [TauCeti.GradedModuleCat.mem_ofIdeal_piece_iff, add_zero]
      change B.hilbertBurchMinorLin v ∈ TauCeti.mvPolynomialGrade σ K p
      rw [Matrix.hilbertBurchMinorLin_apply]
      refine Submodule.sum_mem _ fun k _ ↦ ?_
      have hmul := SetLike.GradedMul.mul_mem (hminor_deg k) (hv k)
      simpa [add_assoc] using hmul
  have hd0_hom : TauCeti.LinearMap.IsHomogeneous B.mulVecLin
      (shiftedFunGrading σ K m (-((m + 1 : ℕ) : ℤ))).piece
      (shiftedFunGrading σ K (m + 1) (-m)).piece 0 :=
    TauCeti.LinearMap.isHomogeneous_def.mpr fun p w hw ↦ by
      rw [mem_shiftedFunGrading_piece_iff] at hw ⊢
      intro k
      rw [add_zero, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
      refine Submodule.sum_mem _ fun j _ ↦ ?_
      have hmul := SetLike.GradedMul.mul_mem (hdeg j k) (hw j)
      have hidx : (1 : ℤ) + (p + -((m + 1 : ℕ) : ℤ)) = p + -(m : ℤ) := by push_cast; ring
      rw [hidx] at hmul
      exact hmul
  let diff : ∀ n : ℕ, (Fin (hbTermCount m (n + 1)) → S) →ₗ[S] (Fin (hbTermCount m n) → S)
    | 0 => B.mulVecLin
    | _ + 1 => 0
  let r : TauCeti.GradedProjectiveResolution.{v, max u v, max u v, max u v}
      (TauCeti.mvPolynomialGrade σ K)
      (TauCeti.GradedModuleCat.ofIdeal (TauCeti.mvPolynomialGrade σ K) I hI_hom).grading :=
    { X := fun n ↦ Fin (hbTermCount m n) → S
      addCommGroup := fun _ ↦ inferInstance
      module := fun _ ↦ inferInstance
      moduleBase := fun _ ↦ inferInstance
      isScalarTower := fun _ ↦ inferInstance
      grading := fun n ↦ shiftedFunGrading σ K (hbTermCount m n) (-((m + n : ℕ) : ℤ))
      gradedSMul := fun n ↦ gradedSMul_shiftedFunGrading σ K (hbTermCount m n) (-((m + n : ℕ) : ℤ))
      projective := fun _ ↦ inferInstance
      d := diff
      π := π
      isHomogeneous_d := fun n ↦ by
        cases n with
        | zero => exact hd0_hom
        | succ n => exact TauCeti.LinearMap.isHomogeneous_zero _ _ 0
      isHomogeneous_π := hπ_hom
      surjective_π := hπ_surj
      exact_d_π := by
        intro v
        change π v = 0 ↔ v ∈ Set.range B.mulVecLin
        rw [show (π v = 0 ↔ B.hilbertBurchMinorLin v = 0) from Subtype.ext_iff]
        exact hexact v
      exact_d_d := fun n ↦ by
        cases n with
        | zero =>
            intro w
            change B.mulVecLin w = 0 ↔ w ∈ Set.range (0 : (Fin 0 → S) →ₗ[S] (Fin m → S))
            constructor
            · intro hw
              refine ⟨0, ?_⟩
              have hw0 : w = 0 := hinj (hw.trans (map_zero B.mulVecLin).symm)
              exact hw0.symm
            · rintro ⟨_, rfl⟩
              simp
        | succ n =>
            intro w
            change (0 : (Fin 0 → S) →ₗ[S] _) w = 0 ↔
              w ∈ Set.range (0 : (Fin 0 → S) →ₗ[S] (Fin 0 → S))
            exact ⟨fun _ ↦ ⟨0, Subsingleton.elim _ _⟩, fun _ ↦ rfl⟩ }
  refine ⟨hI_hom, m, r, ?_⟩
  rw [TauCeti.GradedProjectiveResolution.isShiftLinear_iff]
  intro n
  have hdeg_eq : (m : ℤ) + (n : ℤ) = ((m + n : ℕ) : ℤ) := by push_cast; ring
  rw [hdeg_eq]
  exact isGeneratedInDegree_shiftedFunGrading σ K (hbTermCount m n) ((m + n : ℕ) : ℤ)

end LinearResolution

/-! ### 3. Tree gcd induction lemma -/

section TreeGcdInduction

private lemma monicExponent_mul {σ R : Type*} [CommSemiring R] [Nontrivial R]
    {a b : MvPolynomial σ R} (ha : IsMonicMonomial a) (hb : IsMonicMonomial b) :
    monicExponent (a * b) = monicExponent a + monicExponent b := by
  obtain ⟨α, rfl⟩ := isMonicMonomial_iff.mp ha
  obtain ⟨β, rfl⟩ := isMonicMonomial_iff.mp hb
  rw [MvPolynomial.monomial_mul_monomial, mul_one, monicExponent_monomial_one,
    monicExponent_monomial_one, monicExponent_monomial_one]

private lemma monicExponent_prod {ι σ R : Type*} [CommSemiring R] [Nontrivial R]
    (s : Finset ι) {f : ι → MvPolynomial σ R} (hf : ∀ i ∈ s, IsMonicMonomial (f i)) :
    monicExponent (∏ i ∈ s, f i) = ∑ i ∈ s, monicExponent (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.prod_empty, Finset.sum_empty]
      have h1 : (1 : MvPolynomial σ R) = MvPolynomial.monomial 0 1 := by simp
      rw [h1, monicExponent_monomial_one]
  | @insert a s has ih =>
      rw [Finset.prod_insert has, Finset.sum_insert has,
        monicExponent_mul (hf a (Finset.mem_insert_self a s))
          (IsMonicMonomial.prod s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
        ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma monicExponent_inf_eq_zero_of_monicGcd_eq_one {σ R : Type*} [CommSemiring R]
    [Nontrivial R] {a b : MvPolynomial σ R} (ha : IsMonicMonomial a) (hb : IsMonicMonomial b)
    (hgcd : monicGcd a b = 1) (s : σ) :
    monicExponent a s = 0 ∨ monicExponent b s = 0 := by
  obtain ⟨α, rfl⟩ := isMonicMonomial_iff.mp ha
  obtain ⟨β, rfl⟩ := isMonicMonomial_iff.mp hb
  rw [monicGcd_monomial_one] at hgcd
  have h1 : (1 : MvPolynomial σ R) = MvPolynomial.monomial 0 1 := by simp
  rw [h1] at hgcd
  have hinf : α ⊓ β = 0 := (MvPolynomial.monomial_left_inj (one_ne_zero : (1 : R) ≠ 0)).mp hgcd
  have hs := congrFun (congrArg DFunLike.coe hinf) s
  simp only [Finsupp.inf_apply, Finsupp.zero_apply, min_eq_iff] at hs
  rw [monicExponent_monomial_one, monicExponent_monomial_one]
  rcases hs with ⟨h0, _⟩ | ⟨h0, _⟩
  · exact Or.inl h0
  · exact Or.inr h0

private lemma finset_sum_finsupp_apply {ι σ β : Type*} [AddCommMonoid β] (s : Finset ι)
    (f : ι → σ →₀ β) (x : σ) : (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih => rw [Finset.sum_insert has, Finset.sum_insert has, Finsupp.add_apply, ih]

private lemma firstStep_eraseLeafGraph_val {V : Type*} (Γ : SimpleGraph V) (hΓ : Γ.IsTree)
    {z : V} (hΓ' : (eraseLeafGraph Γ z).IsTree) (a b : {v : V // v ≠ z}) :
    (firstStep hΓ' a b).1 = firstStep hΓ a.1 b.1 := by
  by_cases hab : a = b
  · subst hab; simp
  let emb : eraseLeafGraph Γ z ↪g Γ :=
    { toFun := Subtype.val
      inj' := Subtype.val_injective
      map_rel_iff' := fun {x y} ↦ (eraseLeafGraph_adj_iff Γ z x y).symm }
  have hp_map : ((hΓ'.uniquePath a b).map emb.toHom).IsPath :=
    (hΓ'.uniquePath_isPath a b).map emb.injective
  have heq : (hΓ'.uniquePath a b).map emb.toHom = hΓ.uniquePath a.1 b.1 :=
    hΓ.uniquePath_eq_of_isPath hp_map
  rw [firstStep_def, firstStep_def, ← heq, SimpleGraph.Walk.snd]
  simp [emb]

private lemma substitutedTreeGen_ne_leaf_eq {V R : Type*} [CommSemiring R] [Fintype V]
    [DecidableEq V] {Γ : SimpleGraph V} (hΓ : Γ.IsTree) {z p : V}
    (huniq : ∀ w : V, Γ.Adj w z → w = p) (hΓ' : (eraseLeafGraph Γ z).IsTree) (u : V → V → R)
    (j : {v : V // v ≠ z}) :
    substitutedTreeGen hΓ u j.1 =
      u z p * substitutedTreeGen hΓ' (fun x y ↦ u x.1 y.1) j := by
  let V' := {v : V // v ≠ z}
  rw [substitutedTreeGen_def, substitutedTreeGen_def]
  have hfin_eq : (Finset.univ.erase j.1 : Finset V) =
      insert z ((Finset.univ.erase j : Finset V').image Subtype.val) := by
    ext x
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_insert,
      Finset.mem_image, Subtype.exists, ne_eq, exists_and_right, exists_eq_right]
    constructor
    · intro hxj
      by_cases hxz : x = z
      · exact Or.inl hxz
      · exact Or.inr ⟨hxz, fun h ↦ hxj (congrArg Subtype.val h)⟩
    · rintro (rfl | ⟨_, hxj⟩)
      · exact j.2.symm
      · exact fun h ↦ hxj (Subtype.ext h)
  have hz_not_mem : z ∉ (Finset.univ.erase j : Finset V').image Subtype.val := by simp
  rw [hfin_eq, Finset.prod_insert hz_not_mem, Finset.prod_image (fun x _ y _ h ↦ Subtype.ext h)]
  have hbz : firstStep hΓ z j.1 = p := huniq _ (adj_firstStep hΓ j.2.symm).symm
  rw [hbz]
  congr 1
  refine Finset.prod_congr rfl fun x _ ↦ ?_
  rw [← firstStep_eraseLeafGraph_val Γ hΓ hΓ' x j]

private lemma exists_monicExponent_substitutedTreeGen_eq_zero {σ K : Type*} [Field K] :
    ∀ (m : ℕ) {V : Type*} [Fintype V] {Γ : SimpleGraph V} (hΓ : Γ.IsTree),
      Fintype.card V = m + 2 →
      ∀ (u : V → V → MvPolynomial σ K),
        (∀ i j : V, Γ.Adj i j → IsMonicMonomial (u i j)) →
        (∀ i j : V, i ≠ j → monicGcd (u i (firstStep hΓ i j)) (u j (lastStep hΓ i j)) = 1) →
        ∀ s : σ, ∃ j : V, monicExponent (substitutedTreeGen hΓ u j) s = 0
  | 0, V, _, Γ, hΓ, hm, u, hu, hgcd, s => by
      classical
      obtain ⟨z, p, hzp, hpz, huniq⟩ := exists_leaf_of_isTree hΓ (by omega)
      have hv_or : ∀ x : V, x = z ∨ x = p := fun x ↦ by
        have hpair : ({z, p} : Finset V) = Finset.univ :=
          Finset.eq_univ_of_card _ (by rw [Finset.card_pair hzp, hm])
        have hx : x ∈ ({z, p} : Finset V) := hpair ▸ Finset.mem_univ x
        simpa using hx
      have her_z : (Finset.univ.erase z : Finset V) = {p} := by
        ext x
        simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_singleton]
        exact ⟨fun hxz ↦ (hv_or x).resolve_left hxz, fun h ↦ h ▸ hzp.symm⟩
      have her_p : (Finset.univ.erase p : Finset V) = {z} := by
        ext x
        simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_singleton]
        exact ⟨fun hxp ↦ (hv_or x).resolve_right hxp, fun h ↦ h ▸ hzp⟩
      have hvz : substitutedTreeGen hΓ u z = u p z := by
        rw [substitutedTreeGen_def, her_z, Finset.prod_singleton, firstStep_eq_of_adj hΓ hpz]
      have hvp : substitutedTreeGen hΓ u p = u z p := by
        rw [substitutedTreeGen_def, her_p, Finset.prod_singleton,
          firstStep_eq_of_adj hΓ hpz.symm]
      have hg : monicGcd (u p z) (u z p) = 1 := by
        have h := hgcd p z hzp.symm
        rwa [firstStep_eq_of_adj hΓ hpz, lastStep_eq_of_adj hΓ hpz] at h
      rcases monicExponent_inf_eq_zero_of_monicGcd_eq_one (hu p z hpz) (hu z p hpz.symm) hg s
        with hp0 | hz0
      · exact ⟨z, hvz ▸ hp0⟩
      · exact ⟨p, hvp ▸ hz0⟩
  | m + 1, V, _, Γ, hΓ, hm, u, hu, hgcd, s => by
      classical
      obtain ⟨z, p, hzp, hpz, huniq⟩ := exists_leaf_of_isTree hΓ (by omega)
      let V' := {v : V // v ≠ z}
      have hΓ' : (eraseLeafGraph Γ z).IsTree := isTree_eraseLeafGraph hΓ hzp hpz huniq
      have hcardV' : Fintype.card V' = m + 2 := by
        have := Fintype.card_subtype_compl (fun v : V ↦ v = z)
        simp [V', hm] at this ⊢
      let u' : V' → V' → MvPolynomial σ K := fun x y ↦ u x.1 y.1
      have hu' : ∀ x y : V', (eraseLeafGraph Γ z).Adj x y → IsMonicMonomial (u' x y) :=
        fun x y hxy ↦ hu x.1 y.1 ((eraseLeafGraph_adj_iff Γ z x y).mp hxy)
      have hgcd' : ∀ x y : V', x ≠ y →
          monicGcd (u' x (firstStep hΓ' x y)) (u' y (lastStep hΓ' x y)) = 1 := fun x y hxy ↦ by
        have hxy' : x.1 ≠ y.1 := fun h ↦ hxy (Subtype.ext h)
        have h := hgcd x.1 y.1 hxy'
        simpa [u', lastStep_eq_firstStep_symm, firstStep_eraseLeafGraph_val Γ hΓ hΓ'] using h
      by_cases hzp0 : monicExponent (u z p) s = 0
      · obtain ⟨j', hj'⟩ :=
          exists_monicExponent_substitutedTreeGen_eq_zero m hΓ' hcardV' u' hu' hgcd' s
        refine ⟨j'.1, ?_⟩
        rw [substitutedTreeGen_ne_leaf_eq hΓ huniq hΓ' u j',
          monicExponent_mul (hu z p hpz.symm) (isMonicMonomial_substitutedTreeGen hΓ' hu' j'),
          Finsupp.add_apply, hzp0, hj', add_zero]
      · refine ⟨z, ?_⟩
        rw [substitutedTreeGen_def,
          monicExponent_prod _ fun i hi ↦
            hu i (firstStep hΓ i z) (adj_firstStep hΓ (Finset.ne_of_mem_erase hi)),
          finset_sum_finsupp_apply]
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hiz : i ≠ z := Finset.ne_of_mem_erase hi
        have hlast : lastStep hΓ i z = p := huniq _ (adj_lastStep hΓ hiz)
        have hg : monicGcd (u i (firstStep hΓ i z)) (u z p) = 1 := by
          have h := hgcd i z hiz
          rwa [hlast] at h
        rcases monicExponent_inf_eq_zero_of_monicGcd_eq_one
            (hu i (firstStep hΓ i z) (adj_firstStep hΓ hiz)) (hu z p hpz.symm) hg s
          with hi0 | hzp'
        · exact hi0
        · exact absurd hzp' hzp0

private lemma monomial_eq_prod_X_pow {σ R : Type*} [CommSemiring R] (α : σ →₀ ℕ) :
    MvPolynomial.monomial α (1 : R) =
      ∏ s ∈ α.support, (MvPolynomial.X s : MvPolynomial σ R) ^ α s := by
  rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod]

private lemma not_X_dvd_monomial_of_apply_eq_zero {σ K : Type*} [Field K] (α : σ →₀ ℕ) (s : σ)
    (hα : α s = 0) : ¬ (MvPolynomial.X s : MvPolynomial σ K) ∣ MvPolynomial.monomial α 1 := by
  classical
  rintro ⟨g, hg⟩
  let φ : MvPolynomial σ K →+* K :=
    (MvPolynomial.eval (fun t : σ ↦ if t = s then (0 : K) else 1))
  have hval := congrArg φ hg
  have hlhs : φ (MvPolynomial.monomial α 1) = 1 := by
    change MvPolynomial.eval (fun t : σ ↦ if t = s then (0 : K) else 1)
      (MvPolynomial.monomial α 1) = 1
    rw [MvPolynomial.eval_monomial, one_mul, Finsupp.prod]
    refine Finset.prod_eq_one fun t ht ↦ ?_
    have hts : t ≠ s := fun h ↦ (Finsupp.mem_support_iff.mp ht) (h ▸ hα)
    simp [hts]
  have hrhs : φ (MvPolynomial.X s * g) = 0 := by
    simp [φ]
  rw [hlhs, hrhs] at hval
  exact one_ne_zero hval

private lemma prime_dvd_finset_prod {ι R : Type*} [CommMonoidWithZero R] {q : R} (hq : Prime q)
    (s : Finset ι) (f : ι → R) (h : q ∣ ∏ i ∈ s, f i) : ∃ i ∈ s, q ∣ f i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      rw [Finset.prod_empty] at h
      exact absurd (isUnit_of_dvd_one h) hq.not_isUnit
  | @insert a s has ih =>
      rw [Finset.prod_insert has] at h
      rcases hq.dvd_or_dvd h with ha | hs
      · exact ⟨a, Finset.mem_insert_self a s, ha⟩
      · obtain ⟨i, hi, hqi⟩ := ih hs
        exact ⟨i, Finset.mem_insert_of_mem hi, hqi⟩

private lemma isRelPrime_of_forall_exists_monicExponent_eq_zero {V σ K : Type*} [Field K]
    [Nonempty V] {v : V → MvPolynomial σ K} (hv : ∀ j : V, IsMonicMonomial (v j))
    (hzero : ∀ s : σ, ∃ j : V, monicExponent (v j) s = 0) :
    ∀ d : MvPolynomial σ K, (∀ j : V, d ∣ v j) → IsUnit d := by
  intro d hd
  by_contra hnu
  obtain ⟨j₀⟩ := ‹Nonempty V›
  have hv₀_ne : v j₀ ≠ 0 := by
    obtain ⟨α, hα⟩ := isMonicMonomial_iff.mp (hv j₀)
    rw [hα]
    exact fun h ↦ one_ne_zero (MvPolynomial.monomial_eq_zero.mp h)
  have hd_ne : d ≠ 0 := fun h0 ↦ hv₀_ne (zero_dvd_iff.mp (h0 ▸ hd j₀))
  obtain ⟨q, hq_irr, hq_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hnu hd_ne
  have hq_prime : Prime q := UniqueFactorizationMonoid.irreducible_iff_prime.mp hq_irr
  have hq_v₀ : q ∣ MvPolynomial.monomial (monicExponent (v j₀)) (1 : K) := by
    rw [monomial_monicExponent (hv j₀)]
    exact hq_dvd.trans (hd j₀)
  rw [monomial_eq_prod_X_pow] at hq_v₀
  obtain ⟨s, _, hq_pow⟩ := prime_dvd_finset_prod hq_prime _ _ hq_v₀
  have hq_X : q ∣ (MvPolynomial.X s : MvPolynomial σ K) := hq_prime.dvd_of_dvd_pow hq_pow
  have hX_irr : Irreducible (MvPolynomial.X s : MvPolynomial σ K) :=
    (MvPolynomial.prime_X).irreducible
  have hX_dvd_q : (MvPolynomial.X s : MvPolynomial σ K) ∣ q :=
    ((hX_irr.dvd_iff.mp hq_X).resolve_left hq_irr.not_isUnit).dvd
  obtain ⟨j, hj⟩ := hzero s
  have hX_vj : (MvPolynomial.X s : MvPolynomial σ K) ∣
      MvPolynomial.monomial (monicExponent (v j)) (1 : K) := by
    rw [monomial_monicExponent (hv j)]
    exact hX_dvd_q.trans (hq_dvd.trans (hd j))
  exact not_X_dvd_monomial_of_apply_eq_zero (monicExponent (v j)) s hj hX_vj

/-- **Tree gcd induction lemma**: for a finite tree `Γ` on `V` (`2 ≤ card V`) and monic edge
monomials `u i j` satisfying `monicGcd (u i (firstStep hΓ i j)) (u j (lastStep hΓ i j)) = 1` for
all `i ≠ j`, the substituted tree generators `substitutedTreeGen hΓ u j` are relatively prime in
`MvPolynomial σ K`. -/
theorem isRelPrime_substitutedTreeGen {V σ K : Type*} [Field K] [Fintype V]
    {Γ : SimpleGraph V} (hΓ : Γ.IsTree) (hcard : 2 ≤ Fintype.card V)
    {u : V → V → MvPolynomial σ K}
    (hu : ∀ i j : V, Γ.Adj i j → IsMonicMonomial (u i j))
    (hgcd : ∀ i j : V, i ≠ j →
      monicGcd (u i (firstStep hΓ i j)) (u j (lastStep hΓ i j)) = 1) :
    ∀ d : MvPolynomial σ K, (∀ j : V, d ∣ substitutedTreeGen hΓ u j) → IsUnit d := by
  have hm : Fintype.card V = (Fintype.card V - 2) + 2 := by omega
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  exact isRelPrime_of_forall_exists_monicExponent_eq_zero
    (fun j ↦ isMonicMonomial_substitutedTreeGen hΓ hu j)
    (exists_monicExponent_substitutedTreeGen_eq_zero (Fintype.card V - 2) hΓ hm u hu hgcd)

end TreeGcdInduction

/-! ### 4. Corollary 1.3 (`\label{genmon}`) and Theorem 1.5(b) (`\label{juergen}`) -/

section TreeIdealTheorems

universe u v

private lemma isMonomialIdeal_substitutedTreeIdeal {V σ R : Type*} [CommSemiring R] [Fintype V]
    {Γ : SimpleGraph V} (hΓ : Γ.IsTree) {u : V → V → MvPolynomial σ R}
    (hu : ∀ i j : V, Γ.Adj i j → IsMonicMonomial (u i j)) :
    MvPolynomial.IsMonomialIdeal (substitutedTreeIdeal hΓ u) := by
  have heq : substitutedTreeIdeal hΓ u =
      Ideal.span ((fun β : σ →₀ ℕ ↦ MvPolynomial.monomial β (1 : R)) ''
        Set.range fun j ↦ monicExponent (substitutedTreeGen hΓ u j)) := by
    rw [substitutedTreeIdeal_def, ← Set.range_comp]
    congr 1
    ext p
    simp only [Set.mem_range, Function.comp_apply]
    exact ⟨fun ⟨j, hj⟩ ↦ ⟨j, (monomial_monicExponent
        (isMonicMonomial_substitutedTreeGen hΓ hu j)).trans hj⟩,
      fun ⟨j, hj⟩ ↦ ⟨j, (monomial_monicExponent
        (isMonicMonomial_substitutedTreeGen hΓ hu j)).symm.trans hj⟩⟩
  rw [heq]
  exact MvPolynomial.isMonomialIdeal_span_monomial_image _

private lemma span_rowMatrixSignedMinor_eq_substitutedTreeIdeal {V R : Type*} [CommRing R]
    [Fintype V] [DecidableEq V] {Γ : SimpleGraph V} (hΓ : Γ.IsTree) {m : ℕ}
    (verts : Fin (m + 1) ≃ V) (edges : Fin m → V × V) (hE : IsTreeEdgeListing Γ edges)
    (u : V → V → R) :
    Ideal.span (Set.range (rowMatrixSignedMinor
      (Matrix.of fun k l ↦ edgeRelationRow u (edges k) (verts l)))) =
      substitutedTreeIdeal hΓ u := by
  let M : Matrix (Fin m) (Fin (m + 1)) R :=
    Matrix.of fun k l ↦ edgeRelationRow u (edges k) (verts l)
  rw [substitutedTreeIdeal_def]
  refine le_antisymm ?_ ?_
  · rw [Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    obtain ⟨s, hs⟩ := rowMatrixSignedMinor_treeRelationMatrix_eq_pm_prod m hΓ verts edges hE u j
    rw [hs]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨verts j, rfl⟩)
  · rw [Ideal.span_le]
    rintro _ ⟨v, rfl⟩
    let j : Fin (m + 1) := verts.symm v
    obtain ⟨s, hs⟩ := rowMatrixSignedMinor_treeRelationMatrix_eq_pm_prod m hΓ verts edges hE u j
    have hs_sq : ((s : ℤ) : R) * ((s : ℤ) : R) = 1 := by
      rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
    have hv_eq : substitutedTreeGen hΓ u v = ((s : ℤ) : R) * rowMatrixSignedMinor M j := by
      have h1 := congrArg (((s : ℤ) : R) * ·) hs
      simpa [M, j, ← mul_assoc, hs_sq] using h1.symm
    rw [hv_eq]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)

/-- **Sharp properness criterion for substituted tree ideals**: over a nontrivial commutative
semiring, `substitutedTreeIdeal hΓ u ≠ ⊤` if and only if for every vertex `j`, at least one factor
`u i (firstStep hΓ i j)` (`i ≠ j`) differs from `1`. -/
theorem substitutedTreeIdeal_ne_top_iff {V σ R : Type*} [CommSemiring R] [Nontrivial R] [Fintype V]
    {Γ : SimpleGraph V} (hΓ : Γ.IsTree) {u : V → V → MvPolynomial σ R}
    (hu : ∀ i j : V, Γ.Adj i j → IsMonicMonomial (u i j)) :
    substitutedTreeIdeal hΓ u ≠ ⊤ ↔
      ∀ j : V, ∃ i : V, i ≠ j ∧ u i (firstStep hΓ i j) ≠ 1 := by
  classical
  have hspan : substitutedTreeIdeal hΓ u =
      Ideal.span ((fun β : σ →₀ ℕ ↦ MvPolynomial.monomial β (1 : R)) ''
        Set.range fun j ↦ monicExponent (substitutedTreeGen hΓ u j)) := by
    rw [substitutedTreeIdeal_def, ← Set.range_comp]
    congr 1
    ext p
    simp only [Set.mem_range, Function.comp_apply]
    exact ⟨fun ⟨j, hj⟩ ↦ ⟨j, (monomial_monicExponent
        (isMonicMonomial_substitutedTreeGen hΓ hu j)).trans hj⟩,
      fun ⟨j, hj⟩ ↦ ⟨j, (monomial_monicExponent
        (isMonicMonomial_substitutedTreeGen hΓ hu j)).symm.trans hj⟩⟩
  have htop_iff : substitutedTreeIdeal hΓ u = ⊤ ↔
      ∃ j : V, monicExponent (substitutedTreeGen hΓ u j) = 0 := by
    rw [Ideal.eq_top_iff_one, hspan,
      show (1 : MvPolynomial σ R) = MvPolynomial.monomial 0 1 by simp,
      MvPolynomial.mem_ideal_span_monomial_image]
    have hsupp : (MvPolynomial.monomial (0 : σ →₀ ℕ) (1 : R)).support = {0} := by
      rw [MvPolynomial.support_monomial, ite_eq_right_iff.mpr (fun h ↦ absurd h one_ne_zero)]
    rw [hsupp]
    simp
  rw [ne_eq, htop_iff, not_exists]
  refine forall_congr' fun j ↦ ?_
  rw [substitutedTreeGen_def,
    monicExponent_prod _ fun i hi ↦
      hu i (firstStep hΓ i j) (adj_firstStep hΓ (Finset.ne_of_mem_erase hi))]
  constructor
  · intro hne
    by_contra hall
    push Not at hall
    apply hne
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have h1 : u i (firstStep hΓ i j) = 1 := hall i (Finset.ne_of_mem_erase hi)
    rw [h1, show (1 : MvPolynomial σ R) = MvPolynomial.monomial 0 1 by simp,
      monicExponent_monomial_one]
  · rintro ⟨i, hij, hi1⟩ hsum
    have hi_mem : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩
    have hi0 : monicExponent (u i (firstStep hΓ i j)) = 0 := by
      ext s
      have h0 : (∑ k ∈ Finset.univ.erase j, monicExponent (u k (firstStep hΓ k j))) s = 0 := by
        rw [hsum]; rfl
      rw [finset_sum_finsupp_apply] at h0
      exact (Finset.sum_eq_zero_iff.mp h0) i hi_mem
    have hu_eq := monomial_monicExponent (hu i (firstStep hΓ i j) (adj_firstStep hΓ hij))
    rw [hi0] at hu_eq
    exact hi1 (by simpa using hu_eq.symm)

/-- Given a finite tree `Γ` on `V` (`2 ≤ card V`) and monic edge monomials `u i j` satisfying the
pairwise gcd condition `monicGcd (u i (firstStep hΓ i j)) (u j (lastStep hΓ i j)) = 1`, if
`substitutedTreeIdeal hΓ u` is proper then it is a Cohen–Macaulay monomial ideal of codimension `2`.
-/
theorem isCohenMacaulayMonomialCodimTwo_substitutedTreeIdeal
    {V : Type*} [Fintype V] {σ : Type u} {K : Type v} [Field K] [Finite σ]
    {Γ : SimpleGraph V} (hΓ : Γ.IsTree) (hcard : 2 ≤ Fintype.card V)
    {u : V → V → MvPolynomial σ K}
    (hu : ∀ i j : V, Γ.Adj i j → IsMonicMonomial (u i j))
    (hgcd : ∀ i j : V, i ≠ j →
      monicGcd (u i (firstStep hΓ i j)) (u j (lastStep hΓ i j)) = 1)
    (hne : substitutedTreeIdeal hΓ u ≠ ⊤) :
    IsCohenMacaulayMonomialCodimTwo (substitutedTreeIdeal hΓ u) := by
  classical
  let m : ℕ := Fintype.card V - 1
  have hm : Fintype.card V = m + 1 := by omega
  obtain ⟨verts, edges, hE⟩ := exists_treeEdgeListing Γ hΓ hm
  let M : Matrix (Fin m) (Fin (m + 1)) (MvPolynomial σ K) :=
    Matrix.of fun k l ↦ edgeRelationRow u (edges k) (verts l)
  have hspan : Ideal.span (Set.range (rowMatrixSignedMinor M)) = substitutedTreeIdeal hΓ u :=
    span_rowMatrixSignedMinor_eq_substitutedTreeIdeal hΓ verts edges hE u
  have hmon : MvPolynomial.IsMonomialIdeal (Ideal.span (Set.range (rowMatrixSignedMinor M))) :=
    hspan.symm ▸ isMonomialIdeal_substitutedTreeIdeal hΓ hu
  have hrel_gen := isRelPrime_substitutedTreeGen hΓ hcard hu hgcd
  have hrel_minor : ∀ d : MvPolynomial σ K,
      (∀ k : Fin (m + 1), d ∣ rowMatrixSignedMinor M k) → IsUnit d := fun d hd ↦ by
    refine hrel_gen d fun v ↦ ?_
    let j : Fin (m + 1) := verts.symm v
    obtain ⟨s, hs⟩ := rowMatrixSignedMinor_treeRelationMatrix_eq_pm_prod m hΓ verts edges hE u j
    have hs_sq : ((s : ℤ) : MvPolynomial σ K) * ((s : ℤ) : MvPolynomial σ K) = 1 := by
      rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
    have hv_eq : substitutedTreeGen hΓ u v =
        ((s : ℤ) : MvPolynomial σ K) * rowMatrixSignedMinor M j := by
      have h1 := congrArg (((s : ℤ) : MvPolynomial σ K) * ·) hs
      simpa [M, j, ← mul_assoc, hs_sq] using h1.symm
    rw [hv_eq]
    exact dvd_mul_of_dvd_right (hd j) _
  rw [← hspan]
  exact isCohenMacaulayMonomialCodimTwo_of_isRelPrime_rowMatrixSignedMinor M hmon (hspan ▸ hne)
    hrel_minor

/-- When every edge monomial `u i j` is a non-unit monic monomial (`u i j ≠ 1`) and the pairwise
gcd condition holds on a finite tree `Γ` (`2 ≤ card V`), `substitutedTreeIdeal hΓ u` is
automatically proper and hence a Cohen–Macaulay monomial ideal of codimension `2`. -/
theorem isCohenMacaulayMonomialCodimTwo_substitutedTreeIdeal_of_ne_one
    {V : Type*} [Fintype V] {σ : Type u} {K : Type v} [Field K] [Finite σ]
    {Γ : SimpleGraph V} (hΓ : Γ.IsTree) (hcard : 2 ≤ Fintype.card V)
    {u : V → V → MvPolynomial σ K}
    (hu : ∀ i j : V, Γ.Adj i j → IsMonicMonomial (u i j))
    (hu_ne : ∀ i j : V, Γ.Adj i j → u i j ≠ 1)
    (hgcd : ∀ i j : V, i ≠ j →
      monicGcd (u i (firstStep hΓ i j)) (u j (lastStep hΓ i j)) = 1) :
    IsCohenMacaulayMonomialCodimTwo (substitutedTreeIdeal hΓ u) := by
  have hne : substitutedTreeIdeal hΓ u ≠ ⊤ := by
    rw [substitutedTreeIdeal_ne_top_iff hΓ hu]
    intro j
    have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨i, hij⟩ := exists_ne j
    exact ⟨i, hij, hu_ne i (firstStep hΓ i j) (adj_firstStep hΓ hij)⟩
  exact isCohenMacaulayMonomialCodimTwo_substitutedTreeIdeal hΓ hcard hu hgcd hne

private lemma genericTreeIdeal_eq_substitutedTreeIdeal (R : Type*) [CommSemiring R] {V : Type*}
    [Fintype V] {Γ : SimpleGraph V} (hΓ : Γ.IsTree) :
    genericTreeIdeal R hΓ = substitutedTreeIdeal hΓ (genericVar (V := V) (R := R)) := by
  classical
  rw [genericTreeIdeal_def, substitutedTreeIdeal_def]
  congr 1
  ext p
  simp only [Set.mem_range]
  refine exists_congr fun j ↦ ?_
  rw [genericTreeGen_def, substitutedTreeGen_def]
  simp [genericVar_apply]

/-- For every finite tree `Γ` on `V` with `2 ≤ card V`, the generic tree ideal
`genericTreeIdeal K hΓ` is a Cohen–Macaulay monomial ideal of codimension `2`. -/
theorem isCohenMacaulayMonomialCodimTwo_genericTreeIdeal {K : Type v} [Field K]
    {V : Type u} [Fintype V] {Γ : SimpleGraph V} (hΓ : Γ.IsTree) (hcard : 2 ≤ Fintype.card V) :
    IsCohenMacaulayMonomialCodimTwo (genericTreeIdeal K hΓ) := by
  rw [genericTreeIdeal_eq_substitutedTreeIdeal K hΓ]
  refine isCohenMacaulayMonomialCodimTwo_substitutedTreeIdeal_of_ne_one hΓ hcard
    (u := genericVar (V := V) (R := K))
    (fun i j _ ↦ by rw [genericVar_apply]; exact isMonicMonomial_X (i, j))
    (fun i j _ h1 ↦ ?_)
    (fun i j hij ↦ ?_)
  · have hdeg := congrArg MvPolynomial.totalDegree h1
    simp [genericVar_apply] at hdeg
  · simp only [genericVar_apply, MvPolynomial.X, monicGcd_monomial_one]
    have hne : (i, firstStep hΓ i j) ≠ (j, lastStep hΓ i j) := fun h ↦
      hij (congrArg Prod.fst h)
    have hinf : Finsupp.single (i, firstStep hΓ i j) 1 ⊓
        Finsupp.single (j, lastStep hΓ i j) 1 = 0 := by
      ext p
      simp only [Finsupp.inf_apply, Finsupp.zero_apply]
      by_cases h1 : (i, firstStep hΓ i j) = p
      · subst h1
        simp [hne.symm]
      · simp [h1]
    rw [hinf]
    simp

/-- Every generic tree ideal `genericTreeIdeal K hΓ` (`2 ≤ card V`) admits a linear graded
projective resolution. -/
theorem hasLinearResolution_genericTreeIdeal {K : Type v} [Field K] {V : Type u} [Fintype V]
    {Γ : SimpleGraph V} (hΓ : Γ.IsTree) (hcard : 2 ≤ Fintype.card V) :
    HasLinearResolution (genericTreeIdeal K hΓ) := by
  classical
  let m : ℕ := Fintype.card V - 1
  have hm : Fintype.card V = m + 1 := by omega
  obtain ⟨verts, edges, hE⟩ := exists_treeEdgeListing Γ hΓ hm
  let A : Matrix (Fin m) (Fin (m + 1)) (MvPolynomial (V × V) K) :=
    genericMatrix (R := K) verts edges
  have hA_eq : A = Matrix.of fun k l ↦
      edgeRelationRow (genericVar (V := V) (R := K)) (edges k) (verts l) :=
    Matrix.ext fun k l ↦ by
      rw [Matrix.of_apply]
      exact genericMatrix_apply (R := K) verts edges k l
  have hspan : Ideal.span (Set.range (rowMatrixSignedMinor A)) = genericTreeIdeal K hΓ := by
    rw [hA_eq, genericTreeIdeal_eq_substitutedTreeIdeal K hΓ]
    exact span_rowMatrixSignedMinor_eq_substitutedTreeIdeal hΓ verts edges hE
      (genericVar (V := V) (R := K))
  have hdeg : ∀ k l, A k l ∈ TauCeti.mvPolynomialGrade (V × V) K 1 := fun k l ↦ by
    change genericMatrix (R := K) verts edges k l ∈ TauCeti.mvPolynomialGrade (V × V) K 1
    rw [genericMatrix_apply, edgeRelationRow_def]
    dsimp only
    split_ifs
    · exact Submodule.zero_mem _
    · exact Submodule.neg_mem _ (by
        rw [genericVar_apply, show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl,
          TauCeti.mvPolynomialGrade_natCast, MvPolynomial.mem_homogeneousSubmodule]
        exact MvPolynomial.isHomogeneous_X K _)
    · rw [genericVar_apply, show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl,
        TauCeti.mvPolynomialGrade_natCast, MvPolynomial.mem_homogeneousSubmodule]
      exact MvPolynomial.isHomogeneous_X K _
    · exact Submodule.zero_mem _
  have hgcd : ∀ i j : V, i ≠ j →
      monicGcd (genericVar (R := K) i (firstStep hΓ i j))
        (genericVar (R := K) j (lastStep hΓ i j)) = 1 := fun i j hij ↦ by
    simp only [genericVar_apply, MvPolynomial.X, monicGcd_monomial_one]
    have hne : (i, firstStep hΓ i j) ≠ (j, lastStep hΓ i j) := fun h ↦
      hij (congrArg Prod.fst h)
    have hinf : Finsupp.single (i, firstStep hΓ i j) 1 ⊓
        Finsupp.single (j, lastStep hΓ i j) 1 = 0 := by
      ext p
      simp only [Finsupp.inf_apply, Finsupp.zero_apply]
      by_cases h1 : (i, firstStep hΓ i j) = p
      · subst h1
        simp [hne.symm]
      · simp [h1]
    rw [hinf]
    simp
  have hrel_gen := isRelPrime_substitutedTreeGen hΓ hcard
    (u := genericVar (V := V) (R := K))
    (fun i j _ ↦ by rw [genericVar_apply]; exact isMonicMonomial_X (i, j)) hgcd
  have hrel_minor : ∀ d : MvPolynomial (V × V) K,
      (∀ k : Fin (m + 1), d ∣ rowMatrixSignedMinor A k) → IsUnit d := fun d hd ↦ by
    refine hrel_gen d fun v ↦ ?_
    let j : Fin (m + 1) := verts.symm v
    obtain ⟨s, hs⟩ := signedMaximalMinor_genericMatrix_eq_pm_prod (R := K) hΓ verts edges hE j
    have hs_sq : ((s : ℤ) : MvPolynomial (V × V) K) * ((s : ℤ) : MvPolynomial (V × V) K) = 1 := by
      rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
    have hgen_eq : substitutedTreeGen hΓ (genericVar (V := V) (R := K)) (verts j) =
        genericTreeGen (R := K) hΓ (verts j) := by
      rw [substitutedTreeGen_def, genericTreeGen_def]
      simp [genericVar_apply]
    have hv_eq : substitutedTreeGen hΓ (genericVar (V := V) (R := K)) v =
        ((s : ℤ) : MvPolynomial (V × V) K) * rowMatrixSignedMinor A j := by
      have h1 := congrArg (((s : ℤ) : MvPolynomial (V × V) K) * ·) hs
      rw [← hgen_eq] at h1
      simpa [A, j, rowMatrixSignedMinor_def, ← mul_assoc, hs_sq] using h1.symm
    rw [hv_eq]
    exact dvd_mul_of_dvd_right (hd j) _
  rw [← hspan]
  exact hasLinearResolution_of_linear_hilbertBurch A hdeg hrel_minor

end TreeIdealTheorems

/-! ### 5. `Fin 3` erratum counterexample to Theorem 1.5(b) without properness -/

section ErratumCounterexample

private def pathThreeGraph : SimpleGraph (Fin 3) where
  Adj x y := (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) ∨ (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 1)
  symm := ⟨fun x y h ↦ by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp⟩
  loopless := ⟨by intro x; fin_cases x <;> simp⟩

private lemma isTree_pathThreeGraph : pathThreeGraph.IsTree := by
  classical
  have h01 : pathThreeGraph.Adj 0 1 := by simp [pathThreeGraph]
  have h12 : pathThreeGraph.Adj 1 2 := by simp [pathThreeGraph]
  have hconn : pathThreeGraph.Connected := by
    rw [SimpleGraph.connected_iff_exists_forall_reachable]
    refine ⟨1, fun v ↦ ?_⟩
    fin_cases v
    · exact ⟨SimpleGraph.Walk.cons h01.symm .nil⟩
    · exact SimpleGraph.Reachable.refl 1
    · exact ⟨SimpleGraph.Walk.cons h12 .nil⟩
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨hconn, ?_⟩
  have hedges : pathThreeGraph.edgeFinset = {s((0 : Fin 3), 1), s(1, 2)} := by
    ext e
    rw [SimpleGraph.mem_edgeFinset]
    induction e using Sym2.ind with
    | _ a b =>
        change pathThreeGraph.Adj a b ↔ _
        simp only [Finset.mem_insert, Finset.mem_singleton, pathThreeGraph, Sym2.eq_iff]
        fin_cases a <;> fin_cases b <;> decide
  have hcard_e : Nat.card pathThreeGraph.edgeSet = pathThreeGraph.edgeFinset.card := by
    rw [SimpleGraph.edgeFinset, Set.toFinset_card, Nat.card_eq_fintype_card]
  rw [hcard_e, hedges, Finset.card_pair (by decide), Nat.card_eq_fintype_card, Fintype.card_fin]

/-- On the 3-vertex path tree `0 - 1 - 2` over `MvPolynomial (Fin 2) K`, choosing monic edge
monomials `u 0 1 = 1`, `u 1 0 = X 0`, `u 1 2 = 1`, `u 2 1 = X 1` satisfies the pairwise geodesic
gcd condition `monicGcd (u i (firstStep hΓ i j)) (u j (lastStep hΓ i j)) = 1` for all `i ≠ j`, yet
`substitutedTreeIdeal hΓ u = ⊤` is the unit ideal and hence is not a Cohen–Macaulay monomial ideal
of codimension `2`. -/
theorem finThree_unitIdeal_counterexample (K : Type*) [Field K] :
    ∃ (Γ : SimpleGraph (Fin 3)) (hΓ : Γ.IsTree)
      (u : Fin 3 → Fin 3 → MvPolynomial (Fin 2) K),
      (∀ i j : Fin 3, Γ.Adj i j → IsMonicMonomial (u i j)) ∧
      (∀ i j : Fin 3, i ≠ j →
        monicGcd (u i (firstStep hΓ i j)) (u j (lastStep hΓ i j)) = 1) ∧
      substitutedTreeIdeal hΓ u = ⊤ ∧
      ¬ IsCohenMacaulayMonomialCodimTwo (substitutedTreeIdeal hΓ u) := by
  let u : Fin 3 → Fin 3 → MvPolynomial (Fin 2) K := fun i j ↦
    if i = 1 ∧ j = 0 then MvPolynomial.X 0
    else if i = 2 ∧ j = 1 then MvPolynomial.X 1
    else 1
  have hΓ : pathThreeGraph.IsTree := isTree_pathThreeGraph
  have h01 : pathThreeGraph.Adj 0 1 := by simp [pathThreeGraph]
  have h12 : pathThreeGraph.Adj 1 2 := by simp [pathThreeGraph]
  have hstep01 : firstStep hΓ 0 1 = 1 := firstStep_eq_of_adj hΓ h01
  have hstep10 : firstStep hΓ 1 0 = 0 := firstStep_eq_of_adj hΓ h01.symm
  have hstep12 : firstStep hΓ 1 2 = 2 := firstStep_eq_of_adj hΓ h12
  have hstep21 : firstStep hΓ 2 1 = 1 := firstStep_eq_of_adj hΓ h12.symm
  have hstep02 : firstStep hΓ 0 2 = 1 := by
    have hp : (SimpleGraph.Walk.cons h01 (SimpleGraph.Walk.cons h12 .nil) :
        pathThreeGraph.Walk 0 2).IsPath := by
      refine SimpleGraph.Walk.IsPath.cons
        (SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by simp))
        (by simp [SimpleGraph.Walk.support_cons])
    have heq := (hΓ.uniquePath_eq_of_isPath hp).symm
    simp [firstStep_def, heq]
  have hstep20 : firstStep hΓ 2 0 = 1 := by
    have hp : (SimpleGraph.Walk.cons h12.symm (SimpleGraph.Walk.cons h01.symm .nil) :
        pathThreeGraph.Walk 2 0).IsPath := by
      refine SimpleGraph.Walk.IsPath.cons
        (SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by simp))
        (by simp [SimpleGraph.Walk.support_cons])
    have heq := (hΓ.uniquePath_eq_of_isPath hp).symm
    simp [firstStep_def, heq]
  have hu : ∀ i j : Fin 3, pathThreeGraph.Adj i j → IsMonicMonomial (u i j) := by
    intro i j _
    dsimp only [u]
    split_ifs
    · exact isMonicMonomial_X 0
    · exact isMonicMonomial_X 1
    · exact isMonicMonomial_one
  have hgcd_one_left : ∀ a : MvPolynomial (Fin 2) K, IsMonicMonomial a → monicGcd 1 a = 1 := by
    intro a ha
    obtain ⟨α, rfl⟩ := isMonicMonomial_iff.mp ha
    rw [show (1 : MvPolynomial (Fin 2) K) = MvPolynomial.monomial 0 1 by simp,
      monicGcd_monomial_one]
    have hinf : (0 : Fin 2 →₀ ℕ) ⊓ α = 0 := bot_inf_eq _
    rw [hinf]
  have hgcd_one_right : ∀ a : MvPolynomial (Fin 2) K, IsMonicMonomial a → monicGcd a 1 = 1 := by
    intro a ha
    obtain ⟨α, rfl⟩ := isMonicMonomial_iff.mp ha
    rw [show (1 : MvPolynomial (Fin 2) K) = MvPolynomial.monomial 0 1 by simp,
      monicGcd_monomial_one]
    have hinf : α ⊓ (0 : Fin 2 →₀ ℕ) = 0 := inf_bot_eq _
    rw [hinf]
  have hgcd : ∀ i j : Fin 3, i ≠ j →
      monicGcd (u i (firstStep hΓ i j)) (u j (lastStep hΓ i j)) = 1 := by
    intro i j hij
    rw [lastStep_eq_firstStep_symm]
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · change monicGcd (u 0 (firstStep hΓ 0 1)) (u 1 (firstStep hΓ 1 0)) = 1
      rw [hstep01, hstep10]
      exact hgcd_one_left _ (isMonicMonomial_X 0)
    · change monicGcd (u 0 (firstStep hΓ 0 2)) (u 2 (firstStep hΓ 2 0)) = 1
      rw [hstep02, hstep20]
      exact hgcd_one_left _ (isMonicMonomial_X 1)
    · change monicGcd (u 1 (firstStep hΓ 1 0)) (u 0 (firstStep hΓ 0 1)) = 1
      rw [hstep10, hstep01]
      exact hgcd_one_right _ (isMonicMonomial_X 0)
    · exact absurd rfl hij
    · change monicGcd (u 1 (firstStep hΓ 1 2)) (u 2 (firstStep hΓ 2 1)) = 1
      rw [hstep12, hstep21]
      exact hgcd_one_left _ (isMonicMonomial_X 1)
    · change monicGcd (u 2 (firstStep hΓ 2 0)) (u 0 (firstStep hΓ 0 2)) = 1
      rw [hstep20, hstep02]
      exact hgcd_one_right _ (isMonicMonomial_X 1)
    · change monicGcd (u 2 (firstStep hΓ 2 1)) (u 1 (firstStep hΓ 1 2)) = 1
      rw [hstep21, hstep12]
      exact hgcd_one_right _ (isMonicMonomial_X 1)
    · exact absurd rfl hij
  have htop : substitutedTreeIdeal hΓ u = ⊤ := by
    rw [Ideal.eq_top_iff_one, substitutedTreeIdeal_def]
    have hv2 : substitutedTreeGen hΓ u 2 = 1 := by
      rw [substitutedTreeGen_def]
      have her : (Finset.univ.erase (2 : Fin 3)) = {0, 1} := by decide
      rw [her, Finset.prod_pair (by decide : (0 : Fin 3) ≠ 1), hstep02, hstep12]
      simp [u]
    exact hv2 ▸ Ideal.subset_span ⟨2, rfl⟩
  refine ⟨pathThreeGraph, hΓ, u, hu, hgcd, htop, ?_⟩
  intro hCM
  exact hCM.ne_top htop

end ErratumCounterexample

end Papers.arxiv_0804_0475
