module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Tirdad Sharif, "A tight closure approach to a
result of G. Faltings", arXiv:0806.2808 (v1, 2008-06-17), https://arxiv.org/abs/0806.2808.
Original paper copyright (c) 2008 Tirdad Sharif, licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties
(see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_0806_2808.LevelStructure
public import Papers.arxiv_0806_2808.MainTheorem

import PaperLib.RingTheory.CohenMacaulay.Equidimensional
import PaperLib.RingTheory.KrullDimension.PowerSeries
import PaperLib.RingTheory.RegularLocalRing.PowerSeries
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.RingTheory.AdicCompletion.Topology
import Mathlib.RingTheory.Filtration
import TauCeti.RingTheory.MvPowerSeries.Evaluation
import TauCeti.RingTheory.PowerSeries.AdicComplete
import TauCeti.RingTheory.RegularLocalRing.CohenMacaulay
import TauCeti.RingTheory.RegularLocalRing.PowerSeries

/-!
# Intended-Domain Non-Vacuity Witnesses and Lift Non-Uniqueness Counterexamples

This module constructs concrete non-degenerate intended-domain witnesses and counterexamples for
Tirdad Sharif, *A tight closure approach to a result of G. Faltings* (`arXiv:0806.2808v1`). All
declarations live under `namespace Papers.«arxiv-0806.2808»`:

1. **Univariate formal power series quotients `Λ⟦X₀⟧ ⧸ (X₀^m)`**: explicit `Λ`-basis of rank `m`
   on `MvPowerSeries (Fin 1) Λ ⧸ Ideal.span {X 0 ^ m}`, giving `Module.Free`, `Module.Finite`,
   exact length computation over fields, and rank-`2` freeness over `Λ⟦Y₀⟧ ⧸ (Y₀^m)` under
   `Y₀ ↦ X₀²`.
2. **Intended-domain witness for Theorem 2.5**: over `k = ZMod 3` (`p = 3`) in positive
   Krull dimension `t = 1`, `A = Q = k⟦X₀⟧` with `η(X₀) = X₀²`, `B = Q ⧸ (X₀^6)`, `d = 2`, `n = 1`
   (`3¹ = 3 > 2¹ · 1⁰ = 2`), where `length_B (B ⧸ 𝔮^[3] B) = 6 ≥ 3 = length_A (A ⧸ 𝔮^[3])`,
   jointly inhabiting all hypotheses of
   `IsLocalRing.isCompleteIntersection_of_tightClosure_of_isEquidimensional`.
3. **Intended-domain witness for `IsLevelStructure`, Proposition 2.8, Lemma 2.10, and
   Corollary 2.11**: over the complete discrete valuation ring `O = PowerSeries (ZMod 3)` (`p = 3`,
   `t = 1`), `R = T = O⟦X₀⟧ ⧸ (X₀²)` (a rank-`2` finite free complete intersection `O`-algebra)
   with tower `R_n = T_n = O⟦X₀⟧ ⧸ (X₀^{2 · 3^n})` and `ψ_n(Y₀) = X̄₀²`, jointly inhabiting all
   hypotheses of `IsLocalRing.bijective_and_isCompleteIntersectionAlgebra_of_isLevelStructure` and
   `IsLocalRing.bijective_and_isCompleteIntersectionAlgebra_of_isAdicComplete`.
4. **Counterexamples to the lift-uniqueness remarks in Proposition 2.8 and Corollary 2.11**: at
   level `n = 1` on the same level structure (`R_1 = O⟦X₀⟧ ⧸ (X₀^6)` with canonical quotient
   presentation `λ_1`), both `ξ₁(Y₀) = X₀²` and `ξ₂(Y₀) = X₀² + X₀^6` are local algebra lifts
   satisfying `λ_1 ∘ ξ_i = ψ_1` (and similarly over `k = ResidueField O`), with `ξ₁ ≠ ξ₂`.

## Main declarations

* `IsLocalRing.tightClosure_criterion_powerSeries_zmod3_witness`: non-degenerate `t = 1`, `d = 2`,
  `p = 3` witness for `IsLocalRing.isCompleteIntersection_of_tightClosure_of_isEquidimensional`.
* `IsLocalRing.isLevelStructure_powerSeries_zmod3_witness`: non-degenerate `O = (ZMod 3)⟦T⟧`,
  `t = 1`, rank-`2` tower witness inhabiting `IsLocalRing.IsLevelStructure`,
  `IsLocalRing.bijective_and_isCompleteIntersectionAlgebra_of_isLevelStructure`, and
  `IsLocalRing.bijective_and_isCompleteIntersectionAlgebra_of_isAdicComplete`.
* `IsLocalRing.exists_ne_local_algHom_lift_of_isAdicComplete`: two distinct local `O`-algebra
  lifts on a canonical-epimorphism level `1`-structure over the complete DVR `O = (ZMod 3)⟦T⟧`.
* `IsLocalRing.exists_ne_local_algHom_lift_residueField`: two distinct local
  `ResidueField O`-algebra lifts after base change to `k⟦X₀⟧` on the same level `1`-structure.

## Source correspondence

* `main.tex` (`arXiv:0806.2808v1`, Section 2):
  - Theorem 2.5: `IsLocalRing.tightClosure_criterion_powerSeries_zmod3_witness`.
  - Proposition 2.8, Lemma 2.10, Corollary 2.11:
    `IsLocalRing.isLevelStructure_powerSeries_zmod3_witness`,
    `IsLocalRing.exists_ne_local_algHom_lift_residueField`,
    `IsLocalRing.exists_ne_local_algHom_lift_of_isAdicComplete`.

## Formalization notes

Provides the compiling Lean counterexamples documented in `Papers/arxiv-0806.2808/README.md`
(`## Formalization Notes`) for the lift-uniqueness remarks in the proofs of Proposition 2.8
(lines 591–593) and Corollary 2.11 (lines 667–670).
-/

@[expose] public section

open scoped TensorProduct

namespace Papers.arxiv_0806_2808

open scoped Papers.arxiv_0806_2808 Papers.arxiv_0806_2808.IsLocalRing
  Papers.arxiv_0806_2808.MvPowerSeries

namespace IsLocalRing

open _root_.IsLocalRing

section QuotientBasisHelpers

private lemma fin1_finsupp_eq_single (d : Fin 1 →₀ ℕ) : d = Finsupp.single 0 (d 0) := by
  refine Finsupp.ext fun i ↦ ?_
  have hi : i = 0 := Subsingleton.elim i 0
  subst hi
  simp

private lemma mem_span_X_pow_iff_coeff_eq_zero {Λ : Type*} [CommRing Λ] (m : ℕ)
    (f : MvPowerSeries (Fin 1) Λ) :
    f ∈ Ideal.span {(MvPowerSeries.X 0 : MvPowerSeries (Fin 1) Λ) ^ m} ↔
      ∀ k < m, MvPowerSeries.coeff (Finsupp.single 0 k) f = 0 := by
  rw [Ideal.mem_span_singleton]
  constructor
  · rintro ⟨g, rfl⟩ k hk
    rw [mul_comm, MvPowerSeries.X_pow_eq, MvPowerSeries.coeff_mul_monomial]
    have hnot : ¬ (Finsupp.single (0 : Fin 1) m ≤ Finsupp.single 0 k) := fun hle ↦ by
      have h0 := hle 0
      simp only [Finsupp.single_eq_same] at h0
      omega
    rw [ite_eq_right hnot]
  · intro hf
    let g : MvPowerSeries (Fin 1) Λ := fun d ↦
      MvPowerSeries.coeff (Finsupp.single 0 (d 0 + m)) f
    refine ⟨g, ?_⟩
    ext d
    rw [fin1_finsupp_eq_single d, mul_comm, MvPowerSeries.X_pow_eq,
      MvPowerSeries.coeff_mul_monomial]
    by_cases hle : m ≤ d 0
    · have hle_fs : Finsupp.single (0 : Fin 1) m ≤ Finsupp.single 0 (d 0) := fun i ↦ by
        have hi : i = 0 := Subsingleton.elim i 0
        subst hi; simpa using hle
      rw [ite_eq_left hle_fs, mul_one]
      have hsub : Finsupp.single (0 : Fin 1) (d 0) - Finsupp.single 0 m =
          Finsupp.single 0 (d 0 - m) := by
        refine Finsupp.ext fun i ↦ ?_
        have hi : i = 0 := Subsingleton.elim i 0
        subst hi; simp
      rw [hsub]
      change MvPowerSeries.coeff (Finsupp.single 0 (d 0)) f =
        MvPowerSeries.coeff (Finsupp.single 0 ((Finsupp.single (0 : Fin 1) (d 0 - m)) 0 + m)) f
      simp [Nat.sub_add_cancel hle]
    · have hnot : ¬ (Finsupp.single (0 : Fin 1) m ≤ Finsupp.single 0 (d 0)) := fun h ↦
        hle (by simpa using h 0)
      rw [ite_eq_right hnot]
      exact hf (d 0) (by omega)

private noncomputable def quotSpanXPowEquivFun (Λ : Type*) [CommRing Λ] (m : ℕ) :
    (MvPowerSeries (Fin 1) Λ ⧸
        Ideal.span {(MvPowerSeries.X 0 : MvPowerSeries (Fin 1) Λ) ^ m}) ≃ₗ[Λ]
      (Fin m → Λ) := by
  let I : Ideal (MvPowerSeries (Fin 1) Λ) :=
    Ideal.span {(MvPowerSeries.X 0 : MvPowerSeries (Fin 1) Λ) ^ m}
  let toF : MvPowerSeries (Fin 1) Λ →ₗ[Λ] (Fin m → Λ) :=
    { toFun := fun f i ↦ MvPowerSeries.coeff (Finsupp.single 0 i.1) f
      map_add' := fun f g ↦ by ext i; simp
      map_smul' := fun r f ↦ by ext i; simp }
  have hker : I.restrictScalars Λ ≤ LinearMap.ker toF := fun f hf ↦ by
    ext i
    exact (mem_span_X_pow_iff_coeff_eq_zero m f).mp hf i.1 i.2
  let fwd : (MvPowerSeries (Fin 1) Λ ⧸ I) →ₗ[Λ] (Fin m → Λ) :=
    (I.restrictScalars Λ).liftQ toF hker
  let bwd : (Fin m → Λ) →ₗ[Λ] (MvPowerSeries (Fin 1) Λ ⧸ I) :=
    { toFun := fun c ↦ Ideal.Quotient.mk I
        (∑ i : Fin m, MvPowerSeries.C (c i) * MvPowerSeries.X 0 ^ i.1)
      map_add' := fun c₁ c₂ ↦ by
        simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
      map_smul' := fun r c ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [← Ideal.Quotient.mkₐ_eq_mk Λ I, ← map_smul, Ideal.Quotient.mkₐ_eq_mk]
        congr 1
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Algebra.smul_def, ← MvPowerSeries.c_eq_algebraMap, ← mul_assoc, ← map_mul] }
  refine LinearEquiv.ofLinearMap fwd bwd ?_ ?_
  · refine LinearMap.ext fun c ↦ funext fun j ↦ ?_
    dsimp only [LinearMap.comp_apply, LinearMap.id_apply, fwd, bwd]
    change toF (∑ i : Fin m, MvPowerSeries.C (c i) * MvPowerSeries.X 0 ^ i.1) j = c j
    dsimp only [toF, LinearMap.coe_mk, AddHom.coe_mk]
    rw [map_sum]
    have hterm : ∀ i : Fin m,
        MvPowerSeries.coeff (Finsupp.single (0 : Fin 1) j.1)
          (MvPowerSeries.C (c i) * MvPowerSeries.X (0 : Fin 1) ^ i.1) =
        if i = j then c j else 0 := fun i ↦ by
      rw [MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_X_pow]
      by_cases hij : i = j
      · subst hij; rw [ite_eq_left rfl]; split_ifs with hfs
        · simp
        · exact absurd rfl hfs
      · rw [ite_eq_right hij]; split_ifs with hfs
        · exfalso
          exact hij (Fin.ext (by have h0 := congrArg (fun x ↦ x 0) hfs; simpa using h0.symm))
        · simp
    simp_rw [hterm]
    simp
  · refine LinearMap.ext fun q ↦ ?_
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective q
    change Ideal.Quotient.mk I
        (∑ i : Fin m, MvPowerSeries.C (MvPowerSeries.coeff (Finsupp.single 0 i.1) f) *
          MvPowerSeries.X 0 ^ i.1) =
      Ideal.Quotient.mk I f
    rw [Ideal.Quotient.eq, mem_span_X_pow_iff_coeff_eq_zero]
    intro k hk
    rw [map_sub, map_sum, sub_eq_zero]
    let jk : Fin m := ⟨k, hk⟩
    rw [Finset.sum_eq_single jk]
    · rw [MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_X_pow]
      simp [jk]
    · intro i _ hne
      rw [MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_X_pow]
      have hfs : Finsupp.single (0 : Fin 1) k ≠ Finsupp.single 0 i.1 := fun h ↦
        hne (Fin.ext (by have h0 := congrArg (fun x ↦ x 0) h; simpa [jk] using h0.symm))
      simp [hfs]
    · intro hni; exact absurd (Finset.mem_univ jk) hni

private lemma quotSpanXPow_free_finite (Λ : Type*) [CommRing Λ] (m : ℕ) :
    Module.Free Λ
        (MvPowerSeries (Fin 1) Λ ⧸
          Ideal.span {(MvPowerSeries.X 0 : MvPowerSeries (Fin 1) Λ) ^ m}) ∧
      Module.Finite Λ
        (MvPowerSeries (Fin 1) Λ ⧸
          Ideal.span {(MvPowerSeries.X 0 : MvPowerSeries (Fin 1) Λ) ^ m}) := by
  let e := quotSpanXPowEquivFun Λ m
  exact ⟨Module.Free.of_equiv e.symm, Module.Finite.equiv e.symm⟩

private noncomputable def evalSingleAlgHom {B : Type*} [CommRing B] [IsLocalRing B]
    [IsAdicComplete (maximalIdeal B) B] (y : MvPowerSeries (Fin 1) B)
    (hy : y ∈ maximalIdeal (MvPowerSeries (Fin 1) B)) :
    MvPowerSeries (Fin 1) B →ₐ[B] MvPowerSeries (Fin 1) B := by
  let Ps := MvPowerSeries (Fin 1) B
  let _ : WithIdeal Ps := ⟨maximalIdeal Ps⟩
  let _ : UniformSpace B := ⊥
  have hI : IsAdic (maximalIdeal Ps) := rfl
  obtain ⟨_, _⟩ := hI.isAdicComplete_iff.mp
    (MvPowerSeries.isAdicComplete_maximalIdeal : IsAdicComplete (maximalIdeal Ps) Ps)
  have _ : IsTopologicalRing Ps := hI ▸ (maximalIdeal Ps).nonarchimedean.toIsTopologicalRing
  have _ : IsLinearTopology Ps Ps := hI.isLinearTopology
  have hcont : Continuous (algebraMap B Ps) := continuous_of_discreteTopology
  have hax : MvPowerSeries.HasEval (fun _ : Fin 1 ↦ y) :=
    MvPowerSeries.hasEval_of_mem hI (fun _ ↦ hy)
  exact
    { MvPowerSeries.eval₂Hom hcont hax with
      commutes' := fun b ↦ by
        change MvPowerSeries.eval₂Hom hcont hax (MvPowerSeries.C b) = algebraMap B Ps b
        rw [MvPowerSeries.coe_eval₂Hom, MvPowerSeries.eval₂_C] }

private lemma evalSingleAlgHom_X {B : Type*} [CommRing B] [IsLocalRing B]
    [IsAdicComplete (maximalIdeal B) B] (y : MvPowerSeries (Fin 1) B)
    (hy : y ∈ maximalIdeal (MvPowerSeries (Fin 1) B)) :
    evalSingleAlgHom y hy (MvPowerSeries.X 0) = y := by
  let Ps := MvPowerSeries (Fin 1) B
  let _ : WithIdeal Ps := ⟨maximalIdeal Ps⟩
  let _ : UniformSpace B := ⊥
  have hI : IsAdic (maximalIdeal Ps) := rfl
  obtain ⟨_, _⟩ := hI.isAdicComplete_iff.mp
    (MvPowerSeries.isAdicComplete_maximalIdeal : IsAdicComplete (maximalIdeal Ps) Ps)
  have _ : IsTopologicalRing Ps := hI ▸ (maximalIdeal Ps).nonarchimedean.toIsTopologicalRing
  have _ : IsLinearTopology Ps Ps := hI.isLinearTopology
  have hcont : Continuous (algebraMap B Ps) := continuous_of_discreteTopology
  have hax : MvPowerSeries.HasEval (fun _ : Fin 1 ↦ y) :=
    MvPowerSeries.hasEval_of_mem hI (fun _ ↦ hy)
  change MvPowerSeries.eval₂Hom hcont hax (MvPowerSeries.X 0) = y
  rw [MvPowerSeries.coe_eval₂Hom, MvPowerSeries.eval₂_X]

private lemma isLocalHom_evalSingleAlgHom {B : Type*} [CommRing B] [IsLocalRing B]
    [IsAdicComplete (maximalIdeal B) B] (y : MvPowerSeries (Fin 1) B)
    (hy : y ∈ maximalIdeal (MvPowerSeries (Fin 1) B)) :
    IsLocalHom (evalSingleAlgHom y hy : MvPowerSeries (Fin 1) B →+* MvPowerSeries (Fin 1) B) := by
  have _ : IsLocalHom (algebraMap B (MvPowerSeries (Fin 1) B)) := by
    rw [← MvPowerSeries.c_eq_algebraMap]; exact MvPowerSeries.isLocalHom_C
  refine MvPowerSeries.isLocalHom_algHom_of_X_mem_maximalIdeal (evalSingleAlgHom y hy) fun i ↦ ?_
  have hi : i = 0 := Subsingleton.elim i 0
  subst hi
  rw [evalSingleAlgHom_X]
  exact hy

private noncomputable def evalXSqAlgHom (B : Type*) [CommRing B] [IsLocalRing B]
    [IsAdicComplete (maximalIdeal B) B] :
    MvPowerSeries (Fin 1) B →ₐ[B] MvPowerSeries (Fin 1) B :=
  evalSingleAlgHom ((MvPowerSeries.X 0 : MvPowerSeries (Fin 1) B) ^ 2)
    (Ideal.pow_mem_of_mem _ (MvPowerSeries.X_mem_maximalIdeal B 0) 2 (by decide))

private lemma evalXSqAlgHom_X (B : Type*) [CommRing B] [IsLocalRing B]
    [IsAdicComplete (maximalIdeal B) B] :
    evalXSqAlgHom B (MvPowerSeries.X 0) = (MvPowerSeries.X 0 : MvPowerSeries (Fin 1) B) ^ 2 :=
  evalSingleAlgHom_X _ _

private lemma isLocalHom_evalXSqAlgHom (B : Type*) [CommRing B] [IsLocalRing B]
    [IsAdicComplete (maximalIdeal B) B] :
    IsLocalHom (evalXSqAlgHom B : MvPowerSeries (Fin 1) B →+* MvPowerSeries (Fin 1) B) :=
  isLocalHom_evalSingleAlgHom _ _

private lemma evalXSqAlgHom_sum {B : Type*} [CommRing B] [IsLocalRing B]
    [IsAdicComplete (maximalIdeal B) B] (m : ℕ) (c : Fin m → B) :
    evalXSqAlgHom B (∑ i : Fin m, MvPowerSeries.C (c i) * MvPowerSeries.X 0 ^ i.1) =
      ∑ i : Fin m, MvPowerSeries.C (c i) * MvPowerSeries.X 0 ^ (2 * i.1) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_mul, MvPowerSeries.c_eq_algebraMap, (evalXSqAlgHom B).commutes, map_pow,
    evalXSqAlgHom_X, ← pow_mul]

private lemma coeff_sum_even_odd {B : Type*} [CommRing B] {m : ℕ} (a b : Fin m → B)
    (k : ℕ) (hk : k < 2 * m) :
    MvPowerSeries.coeff (Finsupp.single (0 : Fin 1) k)
        ((∑ i : Fin m, MvPowerSeries.C (a i) * MvPowerSeries.X (0 : Fin 1) ^ (2 * i.1)) +
          (∑ i : Fin m, MvPowerSeries.C (b i) * MvPowerSeries.X (0 : Fin 1) ^ (2 * i.1)) *
            MvPowerSeries.X (0 : Fin 1)) =
      if k % 2 = 0 then a ⟨k / 2, by omega⟩ else b ⟨k / 2, by omega⟩ := by
  rw [map_add, Finset.sum_mul, map_sum, map_sum]
  have h1 : ∀ i : Fin m, MvPowerSeries.coeff (Finsupp.single (0 : Fin 1) k)
      (MvPowerSeries.C (a i) * MvPowerSeries.X (0 : Fin 1) ^ (2 * i.1)) =
      if 2 * i.1 = k then a i else 0 := fun i ↦ by
    rw [MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_X_pow]
    by_cases hi : 2 * i.1 = k
    · rw [ite_eq_left hi]; split_ifs with hfs
      · simp
      · exact absurd (by rw [hi]) hfs
    · rw [ite_eq_right hi]; split_ifs with hfs
      · exfalso; exact hi (by have h0 := congrArg (fun x ↦ x 0) hfs; simpa using h0.symm)
      · simp
  have h2 : ∀ i : Fin m, MvPowerSeries.coeff (Finsupp.single (0 : Fin 1) k)
      (MvPowerSeries.C (b i) * MvPowerSeries.X (0 : Fin 1) ^ (2 * i.1) *
        MvPowerSeries.X (0 : Fin 1)) =
      if 2 * i.1 + 1 = k then b i else 0 := fun i ↦ by
    rw [mul_assoc, ← pow_succ, MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_X_pow]
    by_cases hi : 2 * i.1 + 1 = k
    · rw [ite_eq_left hi]; split_ifs with hfs
      · simp
      · exact absurd (by rw [hi]) hfs
    · rw [ite_eq_right hi]; split_ifs with hfs
      · exfalso; exact hi (by have h0 := congrArg (fun x ↦ x 0) hfs; simpa using h0.symm)
      · simp
  simp_rw [h1, h2]
  let idx : Fin m := ⟨k / 2, by omega⟩
  split_ifs with heven
  · have hs1 : (∑ i : Fin m, if 2 * i.1 = k then a i else 0) = a idx := by
      rw [Finset.sum_eq_single idx]
      · exact ite_eq_left (by dsimp only [idx]; omega)
      · intro i _ hne; exact ite_eq_right fun h ↦ hne (Fin.ext (by dsimp only [idx]; omega))
      · intro hni; exact absurd (Finset.mem_univ idx) hni
    have hs2 : (∑ i : Fin m, if 2 * i.1 + 1 = k then b i else 0) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ ite_eq_right (by omega)
    rw [hs1, hs2, add_zero]
  · have hs1 : (∑ i : Fin m, if 2 * i.1 = k then a i else 0) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ ite_eq_right (by omega)
    have hs2 : (∑ i : Fin m, if 2 * i.1 + 1 = k then b i else 0) = b idx := by
      rw [Finset.sum_eq_single idx]
      · exact ite_eq_left (by dsimp only [idx]; omega)
      · intro i _ hne; exact ite_eq_right fun h ↦ hne (Fin.ext (by dsimp only [idx]; omega))
      · intro hni; exact absurd (Finset.mem_univ idx) hni
    rw [hs1, hs2, zero_add]

private lemma quotient_XSq_rank_two_free {B : Type*} [CommRing B] [IsLocalRing B]
    [IsAdicComplete (maximalIdeal B) B] (m : ℕ) :
    let P := MvPowerSeries (Fin 1) B
    let Im : Ideal P := Ideal.span {(MvPowerSeries.X 0 : P) ^ m}
    let I2m : Ideal P := Ideal.span {(MvPowerSeries.X 0 : P) ^ (2 * m)}
    let ψ : P →ₐ[B] (P ⧸ I2m) := (Ideal.Quotient.mkₐ B I2m).comp (evalXSqAlgHom B)
    let _ : Algebra (P ⧸ Im) ((P ⧸ I2m) ⧸ Im.map ψ.toRingHom) :=
      (Ideal.quotientMapₐ (Im.map ψ.toRingHom) ψ Ideal.le_comap_map).toRingHom.toAlgebra
    Module.Free (P ⧸ Im) ((P ⧸ I2m) ⧸ Im.map ψ.toRingHom) ∧
      Module.Finite (P ⧸ Im) ((P ⧸ I2m) ⧸ Im.map ψ.toRingHom) := by
  intro P Im I2m ψ instAlg
  let R1 := P ⧸ Im
  let R2 := P ⧸ I2m
  let M := R2 ⧸ Im.map ψ.toRingHom
  have hbot : Im.map ψ.toRingHom = ⊥ := by
    dsimp only [Im, ψ]
    rw [Ideal.map_span, Set.image_singleton]
    change Ideal.span {Ideal.Quotient.mk I2m (evalXSqAlgHom B (MvPowerSeries.X 0 ^ m))} = ⊥
    rw [map_pow, evalXSqAlgHom_X, ← pow_mul,
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _),
      Ideal.span_singleton_eq_bot]
  let mkM : R2 →+* M := Ideal.Quotient.mk (Im.map ψ.toRingHom)
  have hmkM_bij : Function.Bijective mkM := by
    refine ⟨(injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_, Ideal.Quotient.mk_surjective⟩
    rw [Ideal.Quotient.eq_zero_iff_mem, hbot, Ideal.mem_bot] at hx
    exact hx
  let e1 := quotSpanXPowEquivFun B m
  let e2 := quotSpanXPowEquivFun B (2 * m)
  let bwd : (Fin 2 → R1) →ₗ[R1] M :=
    { toFun := fun v ↦ v 0 • (1 : M) + v 1 • mkM (Ideal.Quotient.mk I2m (MvPowerSeries.X 0))
      map_add' := fun u v ↦ by simp only [Pi.add_apply, add_smul]; abel
      map_smul' := fun r v ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add, mul_smul] }
  have hbwd_bij : Function.Bijective bwd := by
    have hval : ∀ v : Fin 2 → R1, bwd v =
        mkM (Ideal.Quotient.mk I2m
          ((∑ i : Fin m, MvPowerSeries.C (e1 (v 0) i) * MvPowerSeries.X 0 ^ (2 * i.1)) +
            (∑ i : Fin m, MvPowerSeries.C (e1 (v 1) i) * MvPowerSeries.X 0 ^ (2 * i.1)) *
              MvPowerSeries.X 0)) := fun v ↦ by
      have hv0 : Ideal.Quotient.mk Im
          (∑ i : Fin m, MvPowerSeries.C (e1 (v 0) i) * MvPowerSeries.X 0 ^ i.1) = v 0 :=
        e1.symm_apply_apply (v 0)
      have hv1 : Ideal.Quotient.mk Im
          (∑ i : Fin m, MvPowerSeries.C (e1 (v 1) i) * MvPowerSeries.X 0 ^ i.1) = v 1 :=
        e1.symm_apply_apply (v 1)
      change v 0 • (1 : M) + v 1 • mkM (Ideal.Quotient.mk I2m (MvPowerSeries.X 0)) = _
      conv_lhs => rw [← hv0, ← hv1]
      rw [Algebra.smul_def, mul_one, Algebra.smul_def]
      change mkM (ψ _) + mkM (ψ _) * mkM (Ideal.Quotient.mk I2m (MvPowerSeries.X 0)) = _
      rw [← map_mul, ← map_add]
      congr 1
      change Ideal.Quotient.mk I2m (evalXSqAlgHom B _) +
          Ideal.Quotient.mk I2m (evalXSqAlgHom B _) *
            Ideal.Quotient.mk I2m (MvPowerSeries.X 0) = _
      rw [← map_mul, ← map_add, evalXSqAlgHom_sum, evalXSqAlgHom_sum]
    refine ⟨fun u v huv ↦ ?_, fun y ↦ ?_⟩
    · rw [hval u, hval v] at huv
      have hq := hmkM_bij.1 huv
      rw [Ideal.Quotient.eq, mem_span_X_pow_iff_coeff_eq_zero] at hq
      have hcoeff : ∀ k (hk : k < 2 * m),
          (if k % 2 = 0 then e1 (u 0) ⟨k / 2, by omega⟩ else e1 (u 1) ⟨k / 2, by omega⟩) =
          (if k % 2 = 0 then e1 (v 0) ⟨k / 2, by omega⟩ else e1 (v 1) ⟨k / 2, by omega⟩) := by
        intro k hk
        have hk0 :
            MvPowerSeries.coeff (Finsupp.single (0 : Fin 1) k)
              ((∑ i : Fin m, MvPowerSeries.C (e1 (u 0) i) * MvPowerSeries.X 0 ^ (2 * i.1)) +
                (∑ i : Fin m, MvPowerSeries.C (e1 (u 1) i) * MvPowerSeries.X 0 ^ (2 * i.1)) *
                  MvPowerSeries.X 0) =
            MvPowerSeries.coeff (Finsupp.single (0 : Fin 1) k)
              ((∑ i : Fin m, MvPowerSeries.C (e1 (v 0) i) * MvPowerSeries.X 0 ^ (2 * i.1)) +
                (∑ i : Fin m, MvPowerSeries.C (e1 (v 1) i) * MvPowerSeries.X 0 ^ (2 * i.1)) *
                  MvPowerSeries.X 0) :=
          sub_eq_zero.mp ((map_sub _ _ _).symm.trans (hq k hk))
        exact (coeff_sum_even_odd (e1 (u 0)) (e1 (u 1)) k hk).symm.trans
          (hk0.trans (coeff_sum_even_odd (e1 (v 0)) (e1 (v 1)) k hk))
      funext s
      apply e1.injective
      funext i
      fin_cases s
      · have he := hcoeff (2 * i.1) (by omega)
        have hmod : (2 * i.1) % 2 = 0 := by omega
        have hdiv : (⟨(2 * i.1) / 2, by omega⟩ : Fin m) = i := by ext; dsimp; omega
        simpa [hmod, hdiv] using he
      · have ho := hcoeff (2 * i.1 + 1) (by omega)
        have hmod : ¬ (2 * i.1 + 1) % 2 = 0 := by omega
        have hdiv : (⟨(2 * i.1 + 1) / 2, by omega⟩ : Fin m) = i := by ext; dsimp; omega
        simpa [hmod, hdiv] using ho
    · obtain ⟨q, rfl⟩ := hmkM_bij.2 y
      obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective q
      let a : Fin m → B := fun i ↦ MvPowerSeries.coeff (Finsupp.single 0 (2 * i.1)) f
      let b : Fin m → B := fun i ↦ MvPowerSeries.coeff (Finsupp.single 0 (2 * i.1 + 1)) f
      let v : Fin 2 → R1 := ![e1.symm a, e1.symm b]
      refine ⟨v, ?_⟩
      rw [hval v]
      congr 1
      rw [Ideal.Quotient.eq, mem_span_X_pow_iff_coeff_eq_zero]
      intro k hk
      rw [map_sub, sub_eq_zero]
      refine (coeff_sum_even_odd (e1 (v 0)) (e1 (v 1)) k hk).trans ?_
      have hv0 : e1 (v 0) = a := e1.apply_symm_apply a
      have hv1 : e1 (v 1) = b := e1.apply_symm_apply b
      rw [hv0, hv1]
      split_ifs with heven
      · dsimp only [a]
        change MvPowerSeries.coeff (Finsupp.single (0 : Fin 1) (2 * (k / 2))) f = _
        rw [show 2 * (k / 2) = k by omega]
      · dsimp only [b]
        change MvPowerSeries.coeff (Finsupp.single (0 : Fin 1) (2 * (k / 2) + 1)) f = _
        rw [show 2 * (k / 2) + 1 = k by omega]
  let eBasis : (Fin 2 → R1) ≃ₗ[R1] M := LinearEquiv.ofBijective bwd hbwd_bij
  exact ⟨Module.Free.of_equiv eBasis, Module.Finite.equiv eBasis⟩

private lemma span_range_X_fin1 (Λ : Type*) [CommSemiring Λ] :
    Ideal.span (Set.range (MvPowerSeries.X : Fin 1 → MvPowerSeries (Fin 1) Λ)) =
      Ideal.span {MvPowerSeries.X 0} := by
  congr 1
  ext f
  simp only [Set.mem_range, Set.mem_singleton_iff]
  exact ⟨fun ⟨i, hi⟩ ↦ by have h0 : i = 0 := Subsingleton.elim i 0; subst h0; exact hi.symm,
    fun hf ↦ ⟨0, hf.symm⟩⟩

end QuotientBasisHelpers

section MainTheoremWitness

/-- **Intended-domain witness for the tight-closure complete-intersection criterion**: in positive
Krull dimension `t = 1` and characteristic `p = 3` (`k = ZMod 3`), taking `A = Q = (ZMod 3)⟦X₀⟧`
with `𝔮 = (X₀)`, `η : A →+* Q` sending `X₀ ↦ X₀²`, `B = Q ⧸ (X₀^6)`,
`θ = Ideal.Quotient.mk (X₀^6)`, `d = 2`, and `n = 1` (`3¹ = 3 > 2¹ · 1⁰ = 2`) jointly satisfies
every hypothesis of `IsLocalRing.isCompleteIntersection_of_tightClosure_of_isEquidimensional` (with
`length_B (B ⧸ 𝔮^[3] B) = 6 ≥ 3 = length_A (A ⧸ 𝔮^[3])`), yielding a complete intersection
isomorphism `Q ⧸ (X₀²) ≃+* B ⧸ 𝔮 B`. -/
theorem tightClosure_criterion_powerSeries_zmod3_witness :
    let k := ZMod 3
    let A := MvPowerSeries (Fin 1) k
    let Q := MvPowerSeries (Fin 1) k
    let J : Ideal Q := Ideal.span {(MvPowerSeries.X 0 : Q) ^ 6}
    let B := Q ⧸ J
    have : Fact (Nat.Prime 3) := ⟨by decide⟩
    ∃ (_ : IsRegularLocalRing Q) (_ : IsLocalRing B) (𝔮 : Ideal A) (η : A →+* Q) (θ : Q →+* B)
      (_ : IsLocalHom η) (_ : IsLocalHom θ),
      Nontrivial B ∧
      (∃ a : Fin 1 → A, IsSystemOfParameters A a ∧ 𝔮 = Ideal.span (Set.range a)) ∧
      ringKrullDim Q = (1 : ℕ) ∧
      Function.Surjective θ ∧
      Module.length B (B ⧸ (𝔮.tightClosure 3).map (θ.comp η)) = (2 : ℕ) ∧
      (2 : ℕ) ^ 1 * (1 : ℕ) ^ (1 - 1) < 3 ^ 1 ∧
      Module.length A (A ⧸ 𝔮.frobeniusBracketPow 3 1) ≤
        Module.length B (B ⧸ (𝔮.frobeniusBracketPow 3 1).map (θ.comp η)) ∧
      (𝔮.frobeniusBracketPow 3 1).IsTightlyClosed 3 ∧
      Ring.IsEquidimensional A ∧
      Function.Bijective (canonicalQuotientHom η θ (𝔮.tightClosure 3)) ∧
      (∃ (_ : IsLocalRing (Q ⧸ (𝔮.tightClosure 3).map η)),
        IsCompleteIntersection (Q ⧸ (𝔮.tightClosure 3).map η)) ∧
      (∃ (_ : IsLocalRing (B ⧸ (𝔮.tightClosure 3).map (θ.comp η))),
        IsCompleteIntersection (B ⧸ (𝔮.tightClosure 3).map (θ.comp η))) := by
  intro k A Q J B
  have hp : Nat.Prime 3 := by decide
  have _ : Fact (Nat.Prime 3) := ⟨hp⟩
  have _ : IsRegularLocalRing A := MvPowerSeries.isRegularLocalRing_of_field k (Fin 1)
  have _ : IsRegularRing A := TauCeti.isRegularRing_of_isRegularLocalRing
  have hX6_mem : (MvPowerSeries.X 0 : Q) ^ 6 ∈ maximalIdeal Q :=
    Ideal.pow_mem_of_mem _ (MvPowerSeries.X_mem_maximalIdeal k 0) 6 (by decide)
  have hJ_ne_top : J ≠ ⊤ :=
    ne_top_of_le_ne_top (maximalIdeal.isMaximal Q).ne_top
      ((Ideal.span_singleton_le_iff_mem _).mpr hX6_mem)
  have hntB : Nontrivial B := Ideal.Quotient.nontrivial_iff.mpr hJ_ne_top
  let _ : IsLocalRing B := IsLocalRing.of_surjective' _ Ideal.Quotient.mk_surjective
  let ηAlg := evalXSqAlgHom k
  let η : A →+* Q := ηAlg.toRingHom
  have _ : IsLocalHom η := isLocalHom_evalXSqAlgHom k
  let θ : Q →+* B := Ideal.Quotient.mk J
  have hθ_surj : Function.Surjective θ := Ideal.Quotient.mk_surjective
  have _ : IsLocalHom θ := IsLocalHom.of_surjective θ hθ_surj
  have hdimQ : ringKrullDim Q = (1 : ℕ) := MvPowerSeries.ringKrullDim_fin_of_field k 1
  let 𝔮 : Ideal A := Ideal.span (Set.range (MvPowerSeries.X : Fin 1 → A))
  have hmaxA : maximalIdeal A = 𝔮 := by
    rw [MvPowerSeries.maximalIdeal_eq_map_C_sup_span_X k (Fin 1), maximalIdeal_eq_bot,
      Ideal.map_bot, bot_sup_eq]
  have hsop : IsSystemOfParameters A (MvPowerSeries.X : Fin 1 → A) := by
    rw [isSystemOfParameters_iff]
    exact ⟨inferInstance, hmaxA ▸ (maximalIdeal.isMaximal A).isPrime.radical, hdimQ.symm⟩
  have htc_𝔮 : 𝔮.tightClosure 3 = 𝔮 :=
    (Ideal.isTightlyClosed_def 𝔮 3).mp (IsRegularRing.isTightlyClosed 3 𝔮)
  have htc_br : (𝔮.frobeniusBracketPow 3 1).IsTightlyClosed 3 :=
    IsRegularRing.isTightlyClosed 3 _
  let I2 : Ideal Q := Ideal.span {(MvPowerSeries.X 0 : Q) ^ 2}
  have hmap_η : 𝔮.map η = I2 := by
    dsimp only [𝔮, I2]
    rw [span_range_X_fin1, Ideal.map_span, Set.image_singleton]
    change Ideal.span {ηAlg (MvPowerSeries.X 0)} = _
    rw [evalXSqAlgHom_X]
  have hJ_le_I2 : J ≤ I2 := by
    rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
    exact ⟨(MvPowerSeries.X 0) ^ 4, by ring⟩
  have hres_kB : Function.Bijective (ResidueField.map (algebraMap k B)) := by
    have _ : IsLocalHom (algebraMap k B) := RingHom.isLocalHom_comp θ MvPowerSeries.C
    have hcomp : (ResidueField.map θ).comp (ResidueField.map (MvPowerSeries.C : k →+* Q)) =
        ResidueField.map (algebraMap k B) := (ResidueField.map_comp _ _).symm
    rw [← hcomp]
    exact (ResidueField.map_bijective_of_surjective θ hθ_surj).comp
      (ResidueField.map_C_bijective k (Fin 1))
  have _ : IsLocalHom (algebraMap k B) := RingHom.isLocalHom_comp θ MvPowerSeries.C
  have hd_eq : Module.length B (B ⧸ (𝔮.tightClosure 3).map (θ.comp η)) = (2 : ℕ) := by
    rw [htc_𝔮, ← Ideal.map_map, hmap_η, ← length_restrictScalars_eq hres_kB]
    let eAlg : (B ⧸ I2.map θ) ≃ₐ[k] (Q ⧸ I2) := DoubleQuot.quotQuotEquivQuotOfLEₐ k hJ_le_I2
    rw [eAlg.toLinearEquiv.length_eq, (quotSpanXPowEquivFun k 2).length_eq,
      Module.length_pi, Module.length_eq_one, mul_one, ENat.card_eq_coe_fintype_card,
      Fintype.card_fin]
  have hbr_A : 𝔮.frobeniusBracketPow 3 1 = Ideal.span {(MvPowerSeries.X 0 : A) ^ 3} := by
    dsimp only [𝔮]
    rw [span_range_X_fin1, Ideal.frobeniusBracketPow_span_singleton, pow_one]
  have hbr_B : (𝔮.frobeniusBracketPow 3 1).map (θ.comp η) = ⊥ := by
    rw [hbr_A, Ideal.map_span, Set.image_singleton, RingHom.comp_apply]
    change Ideal.span {θ (ηAlg (MvPowerSeries.X 0 ^ 3))} = ⊥
    rw [map_pow, evalXSqAlgHom_X, ← pow_mul]
    have h6 : (MvPowerSeries.X 0 : Q) ^ (2 * 3) ∈ J := Ideal.mem_span_singleton_self _
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr h6, Ideal.span_singleton_eq_bot]
  have hlen_A_br : Module.length A (A ⧸ 𝔮.frobeniusBracketPow 3 1) = 3 := by
    have _ : IsLocalHom (algebraMap k A) := by
      rw [← MvPowerSeries.c_eq_algebraMap]; exact MvPowerSeries.isLocalHom_C
    have hres_kA : Function.Bijective (ResidueField.map (algebraMap k A)) := by
      convert ResidueField.map_C_bijective k (Fin 1)
      exact MvPowerSeries.c_eq_algebraMap.symm
    rw [hbr_A, ← length_restrictScalars_eq hres_kA, (quotSpanXPowEquivFun k 3).length_eq,
      Module.length_pi, Module.length_eq_one, mul_one, ENat.card_eq_coe_fintype_card,
      Fintype.card_fin]
    rfl
  have hlen_B_br : Module.length B (B ⧸ (𝔮.frobeniusBracketPow 3 1).map (θ.comp η)) = 6 := by
    rw [hbr_B, (Submodule.quotEquivOfEqBot ⊥ rfl).length_eq,
      ← length_restrictScalars_eq hres_kB, (quotSpanXPowEquivFun k 6).length_eq,
      Module.length_pi, Module.length_eq_one, mul_one, ENat.card_eq_coe_fintype_card,
      Fintype.card_fin]
    rfl
  have hlen_ineq : Module.length A (A ⧸ 𝔮.frobeniusBracketPow 3 1) ≤
      Module.length B (B ⧸ (𝔮.frobeniusBracketPow 3 1).map (θ.comp η)) := by
    rw [hlen_A_br, hlen_B_br]
    decide
  have hq_lt : (2 : ℕ) ^ 1 * (1 : ℕ) ^ (1 - 1) < 3 ^ 1 := by decide
  have hequi : Ring.IsEquidimensional A := Ring.isEquidimensional_of_isDomain A
  have hcm : ∃ (C : Type) (_ : CommRing C) (_ : TauCeti.Ring.IsCohenMacaulay C)
      (π : C →+* A), Function.Surjective π :=
    ⟨A, inferInstance, TauCeti.Ring.isCohenMacaulay_iff_of_isLocalRing.mpr
        TauCeti.IsRegularLocalRing.isCohenMacaulay,
      RingHom.id A, Function.surjective_id⟩
  obtain ⟨hbij, hCIQ, hCIB⟩ :=
    isCompleteIntersection_of_tightClosure_of_isEquidimensional 3 𝔮 ⟨MvPowerSeries.X, hsop, rfl⟩
      η θ hdimQ hθ_surj hd_eq hq_lt hlen_ineq htc_br hequi hcm
  exact ⟨inferInstance, inferInstance, 𝔮, η, θ, inferInstance, inferInstance, hntB,
    ⟨MvPowerSeries.X, hsop, rfl⟩, hdimQ, hθ_surj, hd_eq, hq_lt, hlen_ineq, htc_br, hequi,
    hbij, hCIQ, hCIB⟩

end MainTheoremWitness

section LevelStructureAndLiftWitnesses

private abbrev BaseDVR : Type := PowerSeries (ZMod 3)

private instance instFactPrimeThree : Fact (Nat.Prime 3) := ⟨by decide⟩

private instance instCharPBaseDVR : CharP BaseDVR 3 :=
  (CharP.charP_iff_prime_eq_zero (by decide : Nat.Prime 3)).mpr
    (by rw [← map_natCast PowerSeries.C, CharP.cast_eq_zero, map_zero])

private instance instIsRegularLocalRingBaseDVR : IsRegularLocalRing BaseDVR :=
  TauCeti.PowerSeries.isRegularLocalRing

private instance instIsAdicCompleteBaseDVR : IsAdicComplete (maximalIdeal BaseDVR) BaseDVR :=
  PowerSeries.isAdicComplete_maximalIdeal

private abbrev LevelQuot (n : ℕ) : Type :=
  MvPowerSeries (Fin 1) BaseDVR ⧸
    Ideal.span {(MvPowerSeries.X 0 : MvPowerSeries (Fin 1) BaseDVR) ^ (2 * 3 ^ n)}

private lemma levelQuot_ideal_le_maximal (n : ℕ) :
    Ideal.span {(MvPowerSeries.X 0 : MvPowerSeries (Fin 1) BaseDVR) ^ (2 * 3 ^ n)} ≤
      maximalIdeal (MvPowerSeries (Fin 1) BaseDVR) :=
  (Ideal.span_singleton_le_iff_mem _).mpr
    (Ideal.pow_mem_of_mem _ (MvPowerSeries.X_mem_maximalIdeal BaseDVR 0)
      (2 * 3 ^ n) (Nat.mul_pos (by decide) (pow_pos (by decide) n)))

private instance instNontrivialLevelQuot (n : ℕ) : Nontrivial (LevelQuot n) :=
  Ideal.Quotient.nontrivial_iff.mpr
    (ne_top_of_le_ne_top (maximalIdeal.isMaximal _).ne_top (levelQuot_ideal_le_maximal n))

private instance instIsLocalRingLevelQuot (n : ℕ) : IsLocalRing (LevelQuot n) :=
  IsLocalRing.of_surjective' _ Ideal.Quotient.mk_surjective

private instance instIsNoetherianRingLevelQuot (n : ℕ) : IsNoetherianRing (LevelQuot n) :=
  Ideal.Quotient.isNoetherianRing _

private instance instIsLocalHomLevelQuot (n : ℕ) :
    IsLocalHom (algebraMap BaseDVR (LevelQuot n)) := by
  have heq : algebraMap BaseDVR (LevelQuot n) =
      (Ideal.Quotient.mk _).comp (MvPowerSeries.C : BaseDVR →+* MvPowerSeries (Fin 1) BaseDVR) :=
    rfl
  have _ : IsLocalHom (Ideal.Quotient.mk
      (Ideal.span {(MvPowerSeries.X 0 : MvPowerSeries (Fin 1) BaseDVR) ^ (2 * 3 ^ n)})) :=
    IsLocalHom.of_surjective _ Ideal.Quotient.mk_surjective
  rw [heq]
  exact RingHom.isLocalHom_comp _ _

private lemma levelQuot_ideal_le_zero (n : ℕ) :
    Ideal.span {(MvPowerSeries.X 0 : MvPowerSeries (Fin 1) BaseDVR) ^ (2 * 3 ^ n)} ≤
      Ideal.span {(MvPowerSeries.X 0 : MvPowerSeries (Fin 1) BaseDVR) ^ 2} := by
  rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
  refine ⟨(MvPowerSeries.X 0) ^ (2 * 3 ^ n - 2), ?_⟩
  rw [← pow_add, Nat.add_sub_cancel' (by
    have h1 : 1 ≤ 3 ^ n := Nat.one_le_pow n 3 (by decide)
    omega)]

private noncomputable def sharifTowerDiagram (n : ℕ) :
    LevelDiagram BaseDVR (LevelQuot 0) (LevelQuot 0) (LevelQuot n) (LevelQuot n) 1 where
  psi := (Ideal.Quotient.mkₐ BaseDVR _).comp (evalXSqAlgHom BaseDVR)
  phiN := AlgHom.id BaseDVR (LevelQuot n)
  lam := Ideal.Quotient.mkₐ BaseDVR _
  projR := Ideal.Quotient.factorₐ BaseDVR (levelQuot_ideal_le_zero n)
  projT := Ideal.Quotient.factorₐ BaseDVR (levelQuot_ideal_le_zero n)

private lemma isLevelStructure_sharifTowerDiagram {n : ℕ} (hn : 1 ≤ n) :
    IsLevelStructure BaseDVR (LevelQuot 0) (LevelQuot 0) (LevelQuot n) (LevelQuot n)
      (AlgHom.id BaseDVR (LevelQuot 0)) 3 1 n (sharifTowerDiagram n) := by
  rw [isLevelStructure_iff]
  let P := MvPowerSeries (Fin 1) BaseDVR
  let In : Ideal P := Ideal.span {(MvPowerSeries.X 0 : P) ^ (2 * 3 ^ n)}
  let I0 : Ideal P := Ideal.span {(MvPowerSeries.X 0 : P) ^ 2}
  have ⟨hfree0, hfin0⟩ := quotSpanXPow_free_finite BaseDVR 2
  have hlam_surj : Function.Surjective (sharifTowerDiagram n).lam := Ideal.Quotient.mk_surjective
  have hlam_loc : IsLocalHom ((sharifTowerDiagram n).lam : P →+* LevelQuot n) :=
    IsLocalHom.of_surjective _ hlam_surj
  have hpsi_loc : IsLocalHom ((sharifTowerDiagram n).psi : P →+* LevelQuot n) := by
    have heq : ((sharifTowerDiagram n).psi : P →+* LevelQuot n) =
        (Ideal.Quotient.mk In).comp (evalXSqAlgHom BaseDVR : P →+* P) := rfl
    have _ : IsLocalHom (Ideal.Quotient.mk In) :=
      IsLocalHom.of_surjective _ Ideal.Quotient.mk_surjective
    have _ : IsLocalHom (evalXSqAlgHom BaseDVR : P →+* P) := isLocalHom_evalXSqAlgHom BaseDVR
    rw [heq]
    exact RingHom.isLocalHom_comp _ _
  have hproj_surj : Function.Surjective (sharifTowerDiagram n).projR :=
    Ideal.Quotient.factor_surjective (levelQuot_ideal_le_zero n)
  have hprojR_loc : IsLocalHom ((sharifTowerDiagram n).projR : LevelQuot n →+* LevelQuot 0) :=
    IsLocalHom.of_surjective _ hproj_surj
  have hprojT_loc : IsLocalHom ((sharifTowerDiagram n).projT : LevelQuot n →+* LevelQuot 0) :=
    IsLocalHom.of_surjective _ hproj_surj
  have hphiN_loc : IsLocalHom ((sharifTowerDiagram n).phiN : LevelQuot n →+* LevelQuot n) :=
    IsLocalHom.of_surjective _ Function.surjective_id
  have hphi_loc : IsLocalHom (AlgHom.id BaseDVR (LevelQuot 0) : LevelQuot 0 →+* LevelQuot 0) :=
    IsLocalHom.of_surjective _ Function.surjective_id
  let 𝔮 : Ideal P := Ideal.span (Set.range (MvPowerSeries.X : Fin 1 → P))
  have hker_proj :
      RingHom.ker ((sharifTowerDiagram n).projR : LevelQuot n →+* LevelQuot 0) =
        𝔮.map ((sharifTowerDiagram n).psi : P →+* LevelQuot n) := by
    dsimp only [𝔮]
    rw [span_range_X_fin1, Ideal.map_span, Set.image_singleton]
    change RingHom.ker (Ideal.Quotient.factor (levelQuot_ideal_le_zero n)) =
      Ideal.span {Ideal.Quotient.mk In (evalXSqAlgHom BaseDVR (MvPowerSeries.X 0))}
    rw [evalXSqAlgHom_X]
    ext q
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective q
    rw [RingHom.mem_ker, Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem]
    constructor
    · intro hf
      obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton.mp hf
      rw [map_mul]
      exact Ideal.mem_span_singleton.mpr ⟨Ideal.Quotient.mk In g, rfl⟩
    · intro hq
      obtain ⟨q', hq'⟩ := Ideal.mem_span_singleton.mp hq
      obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective q'
      rw [← map_mul, Ideal.Quotient.eq] at hq'
      have hg_mem : (MvPowerSeries.X 0 : P) ^ 2 * g ∈ I0 :=
        Ideal.mem_span_singleton.mpr ⟨g, rfl⟩
      have hdiff : f - (MvPowerSeries.X 0 : P) ^ 2 * g ∈ I0 :=
        levelQuot_ideal_le_zero n hq'
      simpa using I0.add_mem hdiff hg_mem
  have h𝔮n_eq : 𝔮.frobeniusBracketPow 3 n = Ideal.span {(MvPowerSeries.X 0 : P) ^ (3 ^ n)} := by
    dsimp only [𝔮]
    rw [span_range_X_fin1, Ideal.frobeniusBracketPow_span_singleton]
  have hpsiT_eq : (sharifTowerDiagram n).phiN.comp (sharifTowerDiagram n).psi =
      (Ideal.Quotient.mkₐ BaseDVR In).comp (evalXSqAlgHom BaseDVR) := rfl
  have hfree_fin :
      let 𝔮n := 𝔮.frobeniusBracketPow 3 n
      let ψT := (sharifTowerDiagram n).phiN.comp (sharifTowerDiagram n).psi
      let _ : Algebra (P ⧸ 𝔮n) (LevelQuot n ⧸ 𝔮n.map ψT.toRingHom) :=
        (Ideal.quotientMapₐ (𝔮n.map ψT.toRingHom) ψT Ideal.le_comap_map).toRingHom.toAlgebra
      Module.Free (P ⧸ 𝔮n) (LevelQuot n ⧸ 𝔮n.map ψT.toRingHom) ∧
        Module.Finite (P ⧸ 𝔮n) (LevelQuot n ⧸ 𝔮n.map ψT.toRingHom) := by
    dsimp only
    rw [h𝔮n_eq, hpsiT_eq]
    exact quotient_XSq_rank_two_free (B := BaseDVR) (3 ^ n)
  refine ⟨hn, Function.surjective_id, hfin0, hfree0, hpsi_loc, hphiN_loc, hlam_loc, hprojR_loc,
    hprojT_loc, hphi_loc, rfl, hlam_surj, Function.surjective_id,
    ⟨hproj_surj, hker_proj⟩, ⟨hproj_surj, hker_proj⟩, hfree_fin⟩

/-- **Intended-domain witness for `IsLevelStructure` and complete-intersection tower criteria**:
over the complete discrete valuation ring `O = (ZMod 3)⟦T⟧` (`p = 3`) in positive Krull dimension
`t = 1`, the rank-`2` finite free algebra `R = T = O⟦X₀⟧ ⧸ (X₀²)` and tower
`R_n = T_n = O⟦X₀⟧ ⧸ (X₀^{2 · 3^n})` with `ψ_n(Y₀) = X̄₀²` satisfy `IsLevelStructure` for every
`n ≥ 1`, jointly inhabiting all hypotheses of
`IsLocalRing.bijective_and_isCompleteIntersectionAlgebra_of_isLevelStructure`,
`IsLocalRing.exists_isLevelStructure_quotient_ker`, and
`IsLocalRing.bijective_and_isCompleteIntersectionAlgebra_of_isAdicComplete`. -/
theorem isLevelStructure_powerSeries_zmod3_witness :
    ∃ (O R T : Type) (_ : CommRing O) (_ : IsRegularLocalRing O)
      (_ : IsAdicComplete (maximalIdeal O) O) (_ : CharP O 3)
      (_ : CommRing R) (_ : IsLocalRing R) (_ : IsNoetherianRing R) (_ : Algebra O R)
      (_ : IsLocalHom (algebraMap O R)) (_ : CommRing T) (_ : Algebra O T)
      (φ : R →ₐ[O] T) (Rn Tn : ℕ → Type)
      (_ : ∀ n, CommRing (Rn n)) (_ : ∀ n, IsLocalRing (Rn n)) (_ : ∀ n, Algebra O (Rn n))
      (_ : ∀ n, IsLocalHom (algebraMap O (Rn n)))
      (_ : ∀ n, CommRing (Tn n)) (_ : ∀ n, IsLocalRing (Tn n)) (_ : ∀ n, Algebra O (Tn n))
      (_ : ∀ n, IsLocalHom (algebraMap O (Tn n)))
      (D : ∀ n, LevelDiagram O R T (Rn n) (Tn n) 1),
      Nontrivial O ∧
      ringKrullDim O = (1 : ℕ) ∧
      Nontrivial R ∧
      (∀ n, 1 ≤ n → IsLevelStructure O R T (Rn n) (Tn n) φ 3 1 n (D n)) ∧
      (Function.Bijective φ ∧ IsCompleteIntersectionAlgebra O R ∧
        IsCompleteIntersectionAlgebra O T) := by
  have hdimO : ringKrullDim BaseDVR = (1 : ℕ) := by
    let eFin : Unit ≃ Fin 1 :=
      ⟨fun () ↦ 0, fun _ ↦ (), fun () ↦ rfl, fun i ↦ Subsingleton.elim _ i⟩
    let e0 := (MvPowerSeries.renameEquiv (ZMod 3) eFin).toRingEquiv
    rw [ringKrullDim_eq_of_ringEquiv e0]
    exact MvPowerSeries.ringKrullDim_fin_of_field (ZMod 3) 1
  have hres := bijective_and_isCompleteIntersectionAlgebra_of_isAdicComplete BaseDVR
    (LevelQuot 0) (LevelQuot 0) (AlgHom.id BaseDVR (LevelQuot 0)) 3 1 1 le_rfl
    LevelQuot LevelQuot sharifTowerDiagram (fun _ hn ↦ isLevelStructure_sharifTowerDiagram hn)
  exact ⟨BaseDVR, LevelQuot 0, LevelQuot 0, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, AlgHom.id BaseDVR (LevelQuot 0), LevelQuot, LevelQuot,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, sharifTowerDiagram, inferInstance, hdimO, inferInstance,
    fun _ hn ↦ isLevelStructure_sharifTowerDiagram hn, hres⟩

/-- **Non-uniqueness of local `O`-algebra power-series lifts**: on a canonical-epimorphism level
`1`-structure over the complete discrete valuation ring `O = (ZMod 3)⟦T⟧` with
`R₁ = O⟦X₀⟧ ⧸ (X₀^6)`, `λ₁ = Ideal.Quotient.mkₐ O (X₀^6)`, and `ψ₁(Y₀) = X̄₀²`, there exist
two *distinct* local `O`-algebra homomorphisms `ξ₁, ξ₂ : O⟦Y₀⟧ →ₐ[O] O⟦X₀⟧` (`ξ₁(Y₀) = X₀²` and
`ξ₂(Y₀) = X₀² + X₀^6`), both fixing `O` (in particular `ξ_i(x) = x` on `𝔪`) and both satisfying
`λ₁ ∘ ξ_i = ψ₁`, with `ξ₁ ≠ ξ₂`. -/
theorem exists_ne_local_algHom_lift_of_isAdicComplete :
    let O := PowerSeries (ZMod 3)
    have : Fact (Nat.Prime 3) := ⟨by decide⟩
    ∃ (_ : IsRegularLocalRing O) (_ : IsAdicComplete (maximalIdeal O) O) (_ : CharP O 3)
      (R T T₁ : Type) (J₁ : Ideal (MvPowerSeries (Fin 1) O))
      (_ : CommRing R) (_ : IsLocalRing R) (_ : IsNoetherianRing R)
      (_ : Algebra O R) (_ : IsLocalHom (algebraMap O R))
      (_ : CommRing T) (_ : IsLocalRing T) (_ : Algebra O T) (_ : IsLocalHom (algebraMap O T))
      (_ : IsLocalRing (MvPowerSeries (Fin 1) O ⧸ J₁))
      (_ : IsNoetherianRing (MvPowerSeries (Fin 1) O ⧸ J₁))
      (_ : IsLocalHom (algebraMap O (MvPowerSeries (Fin 1) O ⧸ J₁)))
      (_ : CommRing T₁) (_ : IsLocalRing T₁) (_ : Algebra O T₁) (_ : IsLocalHom (algebraMap O T₁))
      (φ : R →ₐ[O] T) (D₁ : LevelDiagram O R T (MvPowerSeries (Fin 1) O ⧸ J₁) T₁ 1)
      (ξ₁ ξ₂ : MvPowerSeries (Fin 1) O →ₐ[O] MvPowerSeries (Fin 1) O),
      IsLevelStructure O R T (MvPowerSeries (Fin 1) O ⧸ J₁) T₁ φ 3 1 1 D₁ ∧
      D₁.lam = Ideal.Quotient.mkₐ O J₁ ∧
      IsLocalHom (ξ₁ : MvPowerSeries (Fin 1) O →+* MvPowerSeries (Fin 1) O) ∧
      IsLocalHom (ξ₂ : MvPowerSeries (Fin 1) O →+* MvPowerSeries (Fin 1) O) ∧
      D₁.lam.comp ξ₁ = D₁.psi ∧
      D₁.lam.comp ξ₂ = D₁.psi ∧
      (∀ x ∈ maximalIdeal O, ξ₁ (MvPowerSeries.C x) = MvPowerSeries.C x ∧
        ξ₂ (MvPowerSeries.C x) = MvPowerSeries.C x) ∧
      ξ₁ ≠ ξ₂ := by
  intro O _
  let P := MvPowerSeries (Fin 1) BaseDVR
  let J₁ : Ideal P := Ideal.span {(MvPowerSeries.X 0 : P) ^ (2 * 3 ^ 1)}
  let D₁ := sharifTowerDiagram 1
  have hD₁ : IsLevelStructure BaseDVR (LevelQuot 0) (LevelQuot 0) (LevelQuot 1) (LevelQuot 1)
      (AlgHom.id BaseDVR (LevelQuot 0)) 3 1 1 D₁ :=
    isLevelStructure_sharifTowerDiagram le_rfl
  let y₁ : P := (MvPowerSeries.X 0 : P) ^ 2
  let y₂ : P := (MvPowerSeries.X 0 : P) ^ 2 + (MvPowerSeries.X 0 : P) ^ 6
  have hy₁ : y₁ ∈ maximalIdeal P :=
    Ideal.pow_mem_of_mem _ (MvPowerSeries.X_mem_maximalIdeal BaseDVR 0) 2 (by decide)
  have hy₂ : y₂ ∈ maximalIdeal P :=
    Ideal.add_mem _ hy₁
      (Ideal.pow_mem_of_mem _ (MvPowerSeries.X_mem_maximalIdeal BaseDVR 0) 6 (by decide))
  let ξ₁ : P →ₐ[BaseDVR] P := evalSingleAlgHom y₁ hy₁
  let ξ₂ : P →ₐ[BaseDVR] P := evalSingleAlgHom y₂ hy₂
  have hloc₁ : IsLocalHom (ξ₁ : P →+* P) := isLocalHom_evalSingleAlgHom y₁ hy₁
  have hloc₂ : IsLocalHom (ξ₂ : P →+* P) := isLocalHom_evalSingleAlgHom y₂ hy₂
  have hpsi_X : D₁.psi (MvPowerSeries.X 0) = D₁.lam y₁ := by
    change Ideal.Quotient.mk _ (evalXSqAlgHom BaseDVR (MvPowerSeries.X 0)) = D₁.lam y₁
    rw [evalXSqAlgHom_X]
    rfl
  have hpsi_mem : ∀ i : Fin 1, D₁.psi (MvPowerSeries.X i) ∈ maximalIdeal (LevelQuot 1) := by
    intro i
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    have _ : IsLocalHom (D₁.lam : P →+* LevelQuot 1) :=
      IsLocalHom.of_surjective _ Ideal.Quotient.mk_surjective
    rw [hpsi_X]
    exact map_nonunit (D₁.lam : P →+* LevelQuot 1) y₁ hy₁
  have hlift₁ : D₁.lam.comp ξ₁ = D₁.psi := by
    refine (MvPowerSeries.algHom_ext_of_X_mem_maximalIdeal hpsi_mem fun i ↦ ?_).symm
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    change D₁.psi (MvPowerSeries.X 0) = D₁.lam (ξ₁ (MvPowerSeries.X 0))
    rw [evalSingleAlgHom_X, hpsi_X]
  have hlift₂ : D₁.lam.comp ξ₂ = D₁.psi := by
    refine (MvPowerSeries.algHom_ext_of_X_mem_maximalIdeal hpsi_mem fun i ↦ ?_).symm
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    change D₁.psi (MvPowerSeries.X 0) = D₁.lam (ξ₂ (MvPowerSeries.X 0))
    rw [evalSingleAlgHom_X, hpsi_X]
    dsimp only [y₂, y₁]
    rw [map_add]
    have h6_zero : D₁.lam ((MvPowerSeries.X 0 : P) ^ 6) = 0 := by
      change Ideal.Quotient.mk (Ideal.span {(MvPowerSeries.X 0 : P) ^ (2 * 3 ^ 1)})
        ((MvPowerSeries.X 0 : P) ^ 6) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_span_singleton_self _
    rw [h6_zero, add_zero]
  have hfix : ∀ x ∈ maximalIdeal BaseDVR,
      ξ₁ (MvPowerSeries.C x) = MvPowerSeries.C x ∧
      ξ₂ (MvPowerSeries.C x) = MvPowerSeries.C x := fun x _ ↦ by
    rw [MvPowerSeries.c_eq_algebraMap, ξ₁.commutes, ξ₂.commutes]
    exact ⟨rfl, rfl⟩
  have hne : ξ₁ ≠ ξ₂ := fun heq ↦ by
    have hX := congrArg (fun f : P →ₐ[BaseDVR] P ↦
      MvPowerSeries.coeff (Finsupp.single 0 6) (f (MvPowerSeries.X 0))) heq
    dsimp only [ξ₁, ξ₂] at hX
    rw [evalSingleAlgHom_X, evalSingleAlgHom_X] at hX
    dsimp only [y₁, y₂] at hX
    rw [map_add, MvPowerSeries.coeff_X_pow, MvPowerSeries.coeff_X_pow] at hX
    have hne26 : Finsupp.single (0 : Fin 1) 6 ≠ Finsupp.single 0 2 := fun h ↦ by
      have h0 := congrArg (fun x ↦ x 0) h
      simp at h0
    rw [ite_eq_right hne26, ite_eq_left rfl, zero_add] at hX
    exact zero_ne_one hX
  exact ⟨inferInstance, inferInstance, inferInstance, LevelQuot 0, LevelQuot 0, LevelQuot 1, J₁,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, AlgHom.id BaseDVR (LevelQuot 0),
    D₁, ξ₁, ξ₂, hD₁, rfl, hloc₁, hloc₂, hlift₁, hlift₂, hfix, hne⟩

/-- **Non-uniqueness of residue-field power-series lifts**: after base change to
`k = ResidueField O` on the same level `1`-structure (`O = (ZMod 3)⟦T⟧`), there exist two
*distinct* local `k`-algebra homomorphisms `η₁, η₂ : k⟦Y₀⟧ →ₐ[k] k⟦X₀⟧` (`η₁(Y₀) = X₀²` and
`η₂(Y₀) = X₀² + X₀^6`) both lifting `ψ̂₁ : k⟦Y₀⟧ →ₐ[k] k ⊗[O] R₁` along the surjective map
`λ̂₁ : k⟦X₀⟧ →ₐ[k] k ⊗[O] R₁`, with `η₁ ≠ η₂`. -/
theorem exists_ne_local_algHom_lift_residueField :
    let O := PowerSeries (ZMod 3)
    have : Fact (Nat.Prime 3) := ⟨by decide⟩
    ∃ (_ : IsRegularLocalRing O) (_ : IsNoetherianRing O) (_ : CharP O 3)
      (R T R₁ T₁ : Type) (_ : CommRing R) (_ : IsLocalRing R) (_ : IsNoetherianRing R)
      (_ : Algebra O R) (_ : IsLocalHom (algebraMap O R))
      (_ : CommRing T) (_ : IsLocalRing T) (_ : Algebra O T) (_ : IsLocalHom (algebraMap O T))
      (_ : CommRing R₁) (_ : IsLocalRing R₁) (_ : IsNoetherianRing R₁) (_ : Algebra O R₁)
      (_ : IsLocalHom (algebraMap O R₁))
      (_ : CommRing T₁) (_ : IsLocalRing T₁) (_ : Algebra O T₁) (_ : IsLocalHom (algebraMap O T₁))
      (φ : R →ₐ[O] T) (D₁ : LevelDiagram O R T R₁ T₁ 1)
      (η₁ η₂ : MvPowerSeries (Fin 1) (ResidueField O) →ₐ[ResidueField O]
        MvPowerSeries (Fin 1) (ResidueField O)),
      IsLevelStructure O R T R₁ T₁ φ 3 1 1 D₁ ∧
      IsLocalHom (η₁ : MvPowerSeries (Fin 1) (ResidueField O) →+*
        MvPowerSeries (Fin 1) (ResidueField O)) ∧
      IsLocalHom (η₂ : MvPowerSeries (Fin 1) (ResidueField O) →+*
        MvPowerSeries (Fin 1) (ResidueField O)) ∧
      (MvPowerSeries.mapResidueFieldTensor D₁.lam).comp η₁ =
        MvPowerSeries.mapResidueFieldTensor D₁.psi ∧
      (MvPowerSeries.mapResidueFieldTensor D₁.lam).comp η₂ =
        MvPowerSeries.mapResidueFieldTensor D₁.psi ∧
      η₁ ≠ η₂ := by
  intro O _
  let k := ResidueField BaseDVR
  let Pk := MvPowerSeries (Fin 1) k
  let D₁ := sharifTowerDiagram 1
  have hD₁ : IsLevelStructure BaseDVR (LevelQuot 0) (LevelQuot 0) (LevelQuot 1) (LevelQuot 1)
      (AlgHom.id BaseDVR (LevelQuot 0)) 3 1 1 D₁ :=
    isLevelStructure_sharifTowerDiagram le_rfl
  let z₁ : Pk := (MvPowerSeries.X 0 : Pk) ^ 2
  let z₂ : Pk := (MvPowerSeries.X 0 : Pk) ^ 2 + (MvPowerSeries.X 0 : Pk) ^ 6
  have hz₁ : z₁ ∈ maximalIdeal Pk :=
    Ideal.pow_mem_of_mem _ (MvPowerSeries.X_mem_maximalIdeal k 0) 2 (by decide)
  have hz₂ : z₂ ∈ maximalIdeal Pk :=
    Ideal.add_mem _ hz₁
      (Ideal.pow_mem_of_mem _ (MvPowerSeries.X_mem_maximalIdeal k 0) 6 (by decide))
  let η₁ : Pk →ₐ[k] Pk := evalSingleAlgHom z₁ hz₁
  let η₂ : Pk →ₐ[k] Pk := evalSingleAlgHom z₂ hz₂
  have hloc₁ : IsLocalHom (η₁ : Pk →+* Pk) := isLocalHom_evalSingleAlgHom z₁ hz₁
  have hloc₂ : IsLocalHom (η₂ : Pk →+* Pk) := isLocalHom_evalSingleAlgHom z₂ hz₂
  let lamk := MvPowerSeries.mapResidueFieldTensor D₁.lam
  let psik := MvPowerSeries.mapResidueFieldTensor D₁.psi
  have hlamk_surj : Function.Surjective lamk :=
    MvPowerSeries.mapResidueFieldTensor_surjective Ideal.Quotient.mk_surjective
  have _ : IsLocalHom (lamk : Pk →+* k ⊗[BaseDVR] LevelQuot 1) :=
    IsLocalHom.of_surjective _ hlamk_surj
  have hpsik_X : psik (MvPowerSeries.X 0) = lamk z₁ := by
    dsimp only [psik, lamk, z₁]
    rw [MvPowerSeries.mapResidueFieldTensor_X, map_pow, MvPowerSeries.mapResidueFieldTensor_X]
    change (1 : k) ⊗ₜ[BaseDVR] Ideal.Quotient.mk _ (evalXSqAlgHom BaseDVR (MvPowerSeries.X 0)) =
      ((1 : k) ⊗ₜ[BaseDVR] D₁.lam (MvPowerSeries.X 0)) ^ 2
    rw [evalXSqAlgHom_X, Algebra.TensorProduct.tmul_pow, one_pow, ← map_pow]
    rfl
  have hpsik_mem :
      ∀ i : Fin 1, psik (MvPowerSeries.X i) ∈ maximalIdeal (k ⊗[BaseDVR] LevelQuot 1) := by
    intro i
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    rw [hpsik_X]
    exact map_nonunit (lamk : Pk →+* k ⊗[BaseDVR] LevelQuot 1) z₁ hz₁
  have hlift₁ : lamk.comp η₁ = psik := by
    refine (MvPowerSeries.algHom_ext_of_X_mem_maximalIdeal hpsik_mem fun i ↦ ?_).symm
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    change psik (MvPowerSeries.X 0) = lamk (η₁ (MvPowerSeries.X 0))
    rw [evalSingleAlgHom_X, hpsik_X]
  have hlift₂ : lamk.comp η₂ = psik := by
    refine (MvPowerSeries.algHom_ext_of_X_mem_maximalIdeal hpsik_mem fun i ↦ ?_).symm
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    change psik (MvPowerSeries.X 0) = lamk (η₂ (MvPowerSeries.X 0))
    rw [evalSingleAlgHom_X, hpsik_X]
    dsimp only [z₂, z₁]
    rw [map_add]
    have h6_zero : lamk ((MvPowerSeries.X 0 : Pk) ^ 6) = 0 := by
      rw [map_pow, MvPowerSeries.mapResidueFieldTensor_X, Algebra.TensorProduct.tmul_pow,
        one_pow, ← map_pow]
      have h0 : D₁.lam ((MvPowerSeries.X 0 : MvPowerSeries (Fin 1) BaseDVR) ^ 6) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
      rw [h0, TensorProduct.tmul_zero]
    rw [h6_zero, add_zero]
  have hne : η₁ ≠ η₂ := fun heq ↦ by
    have hX := congrArg (fun f : Pk →ₐ[k] Pk ↦
      MvPowerSeries.coeff (Finsupp.single 0 6) (f (MvPowerSeries.X 0))) heq
    dsimp only [η₁, η₂] at hX
    rw [evalSingleAlgHom_X, evalSingleAlgHom_X] at hX
    dsimp only [z₁, z₂] at hX
    rw [map_add, MvPowerSeries.coeff_X_pow, MvPowerSeries.coeff_X_pow] at hX
    have hne26 : Finsupp.single (0 : Fin 1) 6 ≠ Finsupp.single 0 2 := fun h ↦ by
      have h0 := congrArg (fun x ↦ x 0) h
      simp at h0
    rw [ite_eq_right hne26, ite_eq_left rfl, zero_add] at hX
    exact zero_ne_one hX
  exact ⟨inferInstance, inferInstance, inferInstance, LevelQuot 0, LevelQuot 0, LevelQuot 1,
    LevelQuot 1, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, AlgHom.id BaseDVR (LevelQuot 0), D₁, η₁, η₂, hD₁, hloc₁, hloc₂,
    hlift₁, hlift₂, hne⟩

end LevelStructureAndLiftWitnesses

end IsLocalRing

end Papers.arxiv_0806_2808
