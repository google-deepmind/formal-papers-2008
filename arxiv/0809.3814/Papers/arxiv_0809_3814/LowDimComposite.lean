module

/-
Copyright 2026 Google LLC

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moharram Aghapournahr, Leif Melkersson,
   "Artinianness of local cohomology modules", arXiv:0809.3814 (v1),
   https://arxiv.org/abs/0809.3814. Original paper copyright (c) 2008 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_0809_3814.SerreQuotient
public import PaperLib.RingTheory.Support.BaseChange
public import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
public import Mathlib.RingTheory.Localization.BaseChange
public import TauCeti.RingTheory.Ideal.AssociatedPrime.Basic

/-!
# Artinianness of Composite Local Cohomology in Low Dimension

This module formalizes Grothendieck vanishing on Artinian modules and the low-dimensional
composite local cohomology theorems (Theorems 2.11 and 2.12) of Aghapournahr and Melkersson,
*Artinianness of local cohomology modules* (`arXiv:0809.3814`), under standard Lean axioms:

- **Grothendieck vanishing on Artinian modules and support preservation**:
  `subsingleton_localCohomology_succ_of_isArtinian`,
  `isArtinian_localCohomology_of_isArtinian`,
  `isArtinian_localCohomology_iff_of_ker_of_coker`, and
  `support_localCohomology_subset`.
- **Theorem 2.11 (`\label{T:dim<1}`, `main.tex:230-242`)**:
  `isArtinian_localCohomology_localCohomology_of_supportDim_le_one`.
- **Theorem 2.12 (`\label{T:dim<2}`, `main.tex:243-295`)**:
  `isArtinian_localCohomology_one_localCohomology_of_supportDim_le_two`.
-/

@[expose] public section

noncomputable section

universe u

namespace Papers.arxiv_0809_3814

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open scoped TensorProduct

section ArtinianAndPrimeAvoidanceHelpers

variable {A : Type u} [CommRing A]

/-- Finite prime avoidance: if `s` is a finite set of prime ideals of `A` and `I` is not contained
in any `p ∈ s`, then there exists `x ∈ I` avoiding every `p ∈ s`. -/
private lemma exists_mem_notMem_of_finite_primes {s : Set (Ideal A)} (hfin : s.Finite)
    (hprime : ∀ p ∈ s, p.IsPrime) {I : Ideal A} (hnot_le : ∀ p ∈ s, ¬ I ≤ p) :
    ∃ x ∈ I, ∀ p ∈ s, x ∉ p := by
  by_contra! hall
  have hsub : (I : Set A) ⊆ ⋃ p ∈ s, (p : Set A) := fun x hx ↦ by
    obtain ⟨p, hp, hxp⟩ := hall x hx
    exact Set.mem_biUnion hp hxp
  obtain ⟨p, hp, hle⟩ :=
    (Ideal.subset_union_prime_finite hfin (f := id) 0 0 fun _ hp _ _ ↦ hprime _ hp).mp hsub
  exact hnot_le p hp hle

/-- If `A ⧸ I` is an Artinian ring, every prime ideal `p` of `A` containing `I` is maximal. -/
private lemma isMaximal_of_le_of_isArtinianRing_quotient {I p : Ideal A} [hp : p.IsPrime]
    (hart : IsArtinianRing (A ⧸ I)) (hIp : I ≤ p) : p.IsMaximal := by
  have : IsArtinian A (A ⧸ I) := isArtinian_of_surjective_algebraMap (S := A) (R := A ⧸ I)
    Ideal.Quotient.mk_surjective
  have hArt_p : IsArtinian A (A ⧸ p) :=
    isArtinian_of_surjective (A ⧸ I) (Submodule.factor hIp) (Submodule.factor_surjective hIp)
  have : IsArtinianRing (A ⧸ p) := isArtinian_of_tower A hArt_p
  exact Ideal.Quotient.maximal_of_isField p (IsArtinianRing.isField_of_isDomain (A ⧸ p))

/-- Over a Noetherian ring `A`, every prime in the support of an Artinian `A`-module `N` is
maximal. -/
private lemma isMaximal_of_mem_support_of_isArtinian [IsNoetherianRing A] {N : Type u}
    [AddCommGroup N] [Module A N] [IsArtinian A N] {p : PrimeSpectrum A}
    (hp : p ∈ Module.support A N) : p.asIdeal.IsMaximal := by
  rw [Module.support_eq_biUnion_zeroLocus_associatedPrimes, Set.mem_iUnion₂] at hp
  obtain ⟨q, hq_ass, hqp⟩ := hp
  obtain ⟨hq_prime, x, hqx⟩ := hq_ass
  let J : Ideal A := (⊥ : Submodule A N).colon {x}
  have hJ_le : J ≤ LinearMap.ker (LinearMap.toSpanSingleton A N x) := fun r hr ↦ by
    rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply]
    exact Submodule.mem_colon_singleton.mp hr
  have hker_le : LinearMap.ker (LinearMap.toSpanSingleton A N x) ≤ J := fun r hr ↦ by
    rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply] at hr
    exact Submodule.mem_colon_singleton.mpr (by simpa [Submodule.mem_bot] using hr)
  let ι : A ⧸ J →ₗ[A] N := J.liftQ (LinearMap.toSpanSingleton A N x) hJ_le
  have hι_inj : Function.Injective ι :=
    LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot J _ hJ_le hker_le)
  have hArtJ : IsArtinian A (A ⧸ J) := isArtinian_of_injective ι hι_inj
  have hartJ : IsArtinianRing (A ⧸ J) := isArtinian_of_tower A hArtJ
  have hJp : J ≤ p.asIdeal := (hqx ▸ Ideal.le_radical).trans hqp
  have : p.asIdeal.IsPrime := p.isPrime
  exact isMaximal_of_le_of_isArtinianRing_quotient hartJ hJp

/-- **Grothendieck vanishing on Artinian modules**: over a Noetherian ring `A`, for any Artinian
`A`-module `N`, any ideal `fb`, and any `k : ℕ`, `H^{k+1}_fb(N) = 0`. -/
theorem subsingleton_localCohomology_succ_of_isArtinian [IsNoetherianRing A] (fb : Ideal A)
    (N : ModuleCat.{u} A) [IsArtinian A N] (k : ℕ) :
    Subsingleton ((localCohomology fb (k + 1)).obj N) := by
  rw [← Module.support_eq_empty_iff (R := A), Set.eq_empty_iff_forall_notMem]
  intro p hp
  have : p.asIdeal.IsPrime := p.isPrime
  let S := Localization.AtPrime p.asIdeal
  let H := (localCohomology fb (k + 1)).obj N
  have hnt_loc : Nontrivial (LocalizedModule p.asIdeal.primeCompl H) := hp
  let eTensorH : LocalizedModule p.asIdeal.primeCompl H ≃ₗ[S] S ⊗[A] H :=
    LocalizedModule.equivTensorProduct p.asIdeal.primeCompl H
  have hnt_tensor : Nontrivial (S ⊗[A] H) := eTensorH.symm.toEquiv.nontrivial
  let fbS : Ideal S := fb.map (algebraMap A S)
  let NS : ModuleCat.{u} S := ModuleCat.of S (S ⊗[A] N)
  have hnt_S : Nontrivial ((localCohomology fbS (k + 1)).obj NS) :=
    (localCohomology.flatBaseChangeLinearEquiv S fb (k + 1) N).symm.toEquiv.nontrivial
  have hfb_le : fb ≤ p.asIdeal :=
    localCohomology.support_obj_subset_zeroLocus fb (k + 1) N hp
  have hfbS_le_max : fbS ≤ IsLocalRing.maximalIdeal S := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal]
    exact Ideal.map_mono hfb_le
  let eTensorN : LocalizedModule p.asIdeal.primeCompl N ≃ₗ[S] S ⊗[A] N :=
    LocalizedModule.equivTensorProduct p.asIdeal.primeCompl N
  have hsupp_NS : Module.support S NS ⊆
      PrimeSpectrum.zeroLocus (IsLocalRing.maximalIdeal S : Set S) := by
    intro q hq
    rw [← eTensorN.support_eq] at hq
    have hq_A : PrimeSpectrum.comap (algebraMap A S) q ∈ Module.support A N :=
      (IsLocalizedModule.mem_support_iff p.asIdeal.primeCompl
        (LocalizedModule.mkLinearMap p.asIdeal.primeCompl N)).mp hq
    have hmax_q : (PrimeSpectrum.comap (algebraMap A S) q).asIdeal.IsMaximal :=
      isMaximal_of_mem_support_of_isArtinian hq_A
    have hcomap_le : (PrimeSpectrum.comap (algebraMap A S) q).asIdeal ≤ p.asIdeal := by
      intro a ha
      by_contra hap
      have hu : IsUnit (algebraMap A S a) :=
        IsLocalization.map_units S (⟨a, hap⟩ : p.asIdeal.primeCompl)
      exact q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem q.asIdeal ha hu)
    have hcomap_eq : (PrimeSpectrum.comap (algebraMap A S) q).asIdeal = p.asIdeal :=
      hmax_q.eq_of_le p.isPrime.ne_top hcomap_le
    change IsLocalRing.maximalIdeal S ≤ q.asIdeal
    rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_le_iff_le_comap]
    exact hcomap_eq.symm.le
  have hpt_max : (IsLocalRing.maximalIdeal S).powerTorsion NS = ⊤ :=
    powerTorsion_eq_top_of_support_subset_zeroLocus hsupp_NS
  have hpt_fbS : fbS.powerTorsion NS = ⊤ :=
    eq_top_iff.mpr (hpt_max.symm.le.trans (Ideal.powerTorsion_le_powerTorsion_of_le hfbS_le_max NS))
  have hsub_S : Subsingleton ((localCohomology fbS (k + 1)).obj NS) :=
    ModuleCat.isZero_iff_subsingleton.mp
      (localCohomology.isZero_succ_of_powerTorsion_eq_top fbS NS hpt_fbS k)
  exact false_of_nontrivial_of_subsingleton ((localCohomology fbS (k + 1)).obj NS)

/-- Over a Noetherian ring `A`, `H^i_fb(N)` is Artinian for every Artinian `A`-module `N`, ideal
`fb`, and `i : ℕ`. -/
theorem isArtinian_localCohomology_of_isArtinian [IsNoetherianRing A] (fb : Ideal A)
    (N : ModuleCat.{u} A) [IsArtinian A N] (i : ℕ) :
    IsArtinian A ((localCohomology fb i).obj N) := by
  cases i with
  | zero =>
    exact isArtinian_of_linearEquiv (localCohomology.zeroObjLinearEquiv fb N).symm
  | succ k =>
    have := subsingleton_localCohomology_succ_of_isArtinian fb N k
    infer_instance

/-- Melkersson Lemma 3.1 specialized to Artinian kernel and cokernel: if `Ker(f)` and `Coker(f)`
are Artinian, then `Ker(H^i_fb(f))` and `Coker(H^i_fb(f))` are Artinian for all `i : ℕ`, so
`H^i_fb(X)` is Artinian iff `H^i_fb(Y)` is Artinian. -/
theorem isArtinian_localCohomology_iff_of_ker_of_coker [IsNoetherianRing A] (fb : Ideal A)
    {X Y : ModuleCat.{u} A} (f : X ⟶ Y)
    (hker : IsArtinian A (kerObj f)) (hcoker : IsArtinian A (cokerObj f)) (i : ℕ) :
    IsArtinian A ((localCohomology fb i).obj X) ↔
      IsArtinian A ((localCohomology fb i).obj Y) := by
  have hK : ∀ k : ℕ, IsArtinian A ((localCohomology fb k).obj (kerObj f)) :=
    fun k ↦ isArtinian_localCohomology_of_isArtinian fb (kerObj f) k
  have hC : ∀ k : ℕ, IsArtinian A ((localCohomology fb k).obj (cokerObj f)) :=
    fun k ↦ isArtinian_localCohomology_of_isArtinian fb (cokerObj f) k
  have hker_map : IsArtinian A (kerObj ((localCohomology fb i).map f)) := by
    cases i with
    | zero => exact kerObj_localCohomology_zero_map_mem (ModuleCat.isArtinianProperty A) fb f (hK 0)
    | succ m =>
      exact kerObj_localCohomology_succ_map_mem (ModuleCat.isArtinianProperty A) fb f m
        (hK (m + 1)) (hC m)
  have hcoker_map : IsArtinian A (cokerObj ((localCohomology fb i).map f)) := by
    cases i with
    | zero =>
      exact cokerObj_localCohomology_zero_map_mem (ModuleCat.isArtinianProperty A) fb f
        (hK 1) (hC 0)
    | succ m =>
      exact cokerObj_localCohomology_succ_map_mem (ModuleCat.isArtinianProperty A) fb f m
        (hK (m + 2)) (hC (m + 1))
  exact localCohomology_obj_mem_iff_of_kerObj_of_cokerObj
    (ModuleCat.isArtinianProperty A) fb f i hker_map hcoker_map

/-- Support preservation under local cohomology: `Supp_A(H^i_fb(N)) ⊆ Supp_A(N)`. -/
theorem support_localCohomology_subset [IsNoetherianRing A] (fb : Ideal A) (i : ℕ)
    (N : ModuleCat.{u} A) :
    Module.support A ((localCohomology fb i).obj N) ⊆ Module.support A N := by
  intro p hp
  have : p.asIdeal.IsPrime := p.isPrime
  by_contra hpN
  rw [Module.notMem_support_iff] at hpN
  let S := Localization.AtPrime p.asIdeal
  let eN : LocalizedModule p.asIdeal.primeCompl N ≃ₗ[S] S ⊗[A] N :=
    LocalizedModule.equivTensorProduct p.asIdeal.primeCompl N
  have : Subsingleton (S ⊗[A] N) := eN.symm.injective.subsingleton
  let fbS := fb.map (algebraMap A S)
  have hsub_lc : Subsingleton ((localCohomology fbS i).obj (ModuleCat.of S (S ⊗[A] N))) :=
    ModuleCat.isZero_iff_subsingleton.mp
      ((localCohomology fbS i).map_isZero (ModuleCat.isZero_of_subsingleton _))
  have : Subsingleton (S ⊗[A] ((localCohomology fb i).obj N)) :=
    (localCohomology.flatBaseChangeLinearEquiv S fb i N).injective.subsingleton
  let eH : LocalizedModule p.asIdeal.primeCompl ((localCohomology fb i).obj N) ≃ₗ[S]
      S ⊗[A] ((localCohomology fb i).obj N) :=
    LocalizedModule.equivTensorProduct p.asIdeal.primeCompl _
  have : Nontrivial (LocalizedModule p.asIdeal.primeCompl ((localCohomology fb i).obj N)) := hp
  have : Subsingleton (LocalizedModule p.asIdeal.primeCompl ((localCohomology fb i).obj N)) :=
    eH.injective.subsingleton
  exact false_of_nontrivial_of_subsingleton
    (LocalizedModule p.asIdeal.primeCompl ((localCohomology fb i).obj N))

end ArtinianAndPrimeAvoidanceHelpers

section DimensionOneAndTwoTheorems

variable {A : Type u} [CommRing A]

/-- Base case `dim(M / fa M) ≤ 0`: if `M` is finite and `Module.supportDim A (modIdealQuotObj fa M)
≤ 0`, then `H^j_fa(M)` is Artinian for all `j : ℕ`. -/
theorem isArtinian_localCohomology_of_supportDim_modIdealQuotObj_le_zero [IsNoetherianRing A]
    (fa : Ideal A) (M : ModuleCat.{u} A) [Module.Finite A M]
    (hdim : Module.supportDim A (modIdealQuotObj fa M) ≤ 0) (j : ℕ) :
    IsArtinian A ((localCohomology fa j).obj M) := by
  let I : Ideal A := fa ⊔ Module.annihilator A M
  have hzl_eq : PrimeSpectrum.zeroLocus (I : Set A) =
      Module.support A (modIdealQuotObj fa M) := by
    change PrimeSpectrum.zeroLocus (I : Set A) =
      Module.support A (M ⧸ (fa • (⊤ : Submodule A M)))
    rw [Module.support_quotient fa, Module.support_eq_zeroLocus]
    ext p
    simp only [PrimeSpectrum.mem_zeroLocus, Set.mem_inter_iff, SetLike.coe_subset_coe]
    exact ⟨fun h ↦ ⟨le_sup_right.trans h, le_sup_left.trans h⟩, fun ⟨h₁, h₂⟩ ↦ sup_le h₂ h₁⟩
  have hkrull : ringKrullDim (A ⧸ I) ≤ 0 := by
    rw [ringKrullDim_quotient I, hzl_eq]
    exact hdim
  have hartI : IsArtinianRing (A ⧸ I) :=
    isArtinianRing_iff_isNoetherianRing_krullDimLE_zero.mpr
      ⟨inferInstance, Ring.krullDimLE_iff.mpr hkrull⟩
  have hpt_ann : (Module.annihilator A M).powerTorsion M = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro m
    rw [Ideal.mem_powerTorsion_iff]
    refine ⟨1, fun a ha ↦ ?_⟩
    rw [pow_one] at ha
    exact Module.mem_annihilator.mp ha m
  have : IsArtinian A ((localCohomology I j).obj M) :=
    isArtinian_localCohomology_of_isArtinianRing_quotient hartI M j
  exact isArtinian_of_linearEquiv
    (localCohomologyObjEquivSupOfPowerTorsion fa (Module.annihilator A M) j M hpt_ann)

/-- Reduction modulo `fb.powerTorsion M` (`main.tex:249-264`): when `A ⧸ (fa ⊔ fb)` is Artinian and
`M` is finite, `H^i_fb(H^j_fa(M))` is Artinian iff `H^i_fb(H^j_fa(M ⧸ fb.powerTorsion M))` is
Artinian, and `M ⧸ fb.powerTorsion M` is `fb`-torsionfree with non-increasing `supportDim` modulo
`fa`. -/
private lemma reduce_to_quotient_powerTorsion [IsNoetherianRing A] {fa fb : Ideal A}
    (hart : IsArtinianRing (A ⧸ (fa ⊔ fb))) (M : ModuleCat.{u} A) [Module.Finite A M]
    (i j : ℕ) :
    let Mbar := ModuleCat.of A (M ⧸ fb.powerTorsion M)
    (IsArtinian A ((localCohomology fb i).obj ((localCohomology fa j).obj M)) ↔
      IsArtinian A ((localCohomology fb i).obj ((localCohomology fa j).obj Mbar))) ∧
    fb.powerTorsion Mbar = ⊥ ∧
    Module.supportDim A (modIdealQuotObj fa Mbar) ≤ Module.supportDim A (modIdealQuotObj fa M) := by
  intro Mbar
  let P := fb.powerTorsion M
  have : IsNoetherian A M := inferInstance
  have : Module.Finite A P := inferInstance
  have : Module.Finite A Mbar := inferInstance
  have hSP := shortComplex_shortExact_of_function_exact
    P.injective_subtype P.mkQ_surjective (LinearMap.exact_subtype_mkQ P)
  have hP_art : ∀ k : ℕ, IsArtinian A ((localCohomology fa k).obj (ModuleCat.of A P)) := by
    intro k
    have hptP : fb.powerTorsion P = ⊤ := by
      rw [Ideal.powerTorsion_eq_primaryComponent (I := fb) (M := P),
        show P = fb.primaryComponent M from Ideal.powerTorsion_eq_primaryComponent fb M]
      exact Ideal.primaryComponent_primaryComponent_eq_top fb
    have : IsArtinian A ((localCohomology (fa ⊔ fb) k).obj (ModuleCat.of A P)) :=
      isArtinian_localCohomology_of_isArtinianRing_quotient hart (ModuleCat.of A P) k
    exact isArtinian_of_linearEquiv
      (localCohomologyObjEquivSupOfPowerTorsion fa fb k (ModuleCat.of A P) hptP)
  let π_lc := (localCohomology fa j).map (ModuleCat.ofHom P.mkQ)
  have hker_π : IsArtinian A (kerObj π_lc) :=
    kerObj_mem_of_exact_left (ModuleCat.isArtinianProperty A)
      (localCohomology.function_exact_map_f_map_g fa hSP j) (hP_art j)
  have hcoker_π : IsArtinian A (cokerObj π_lc) :=
    cokerObj_mem_of_exact_right (ModuleCat.isArtinianProperty A)
      (localCohomology.function_exact_map_g_δ fa hSP j) (hP_art (j + 1))
  have hiff := isArtinian_localCohomology_iff_of_ker_of_coker fb π_lc hker_π hcoker_π i
  have hpt_Mbar : fb.powerTorsion Mbar = ⊥ := by
    change fb.powerTorsion (M ⧸ fb.powerTorsion M) = ⊥
    rw [Ideal.powerTorsion_eq_primaryComponent (I := fb) (M := M),
      Ideal.powerTorsion_eq_primaryComponent]
    exact Ideal.primaryComponent_quotient_primaryComponent (IsNoetherian.noetherian fb)
  have hsurj_bar : Function.Surjective
      (Submodule.mapQ (fa • (⊤ : Submodule A M)) (fa • (⊤ : Submodule A Mbar)) P.mkQ (by
        intro m hm
        refine Submodule.smul_induction_on hm (fun a ha y _ ↦ ?_) (fun _ _ h₁ h₂ ↦ ?_)
        · change P.mkQ (a • y) ∈ fa • (⊤ : Submodule A Mbar)
          rw [map_smul]
          exact Submodule.smul_mem_smul ha Submodule.mem_top
        · exact Submodule.add_mem _ h₁ h₂)) := by
    intro z
    obtain ⟨q, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    exact ⟨Submodule.Quotient.mk m, rfl⟩
  exact ⟨hiff, hpt_Mbar,
    Module.supportDim_le_of_support_subset (Module.support_subset_of_surjective _ hsurj_bar)⟩

/-- Canonical short complex `N ⟶[x • -] N ⟶ N ⧸ (xA • ⊤)` in `ModuleCat.{u} A`. -/
abbrev smulShortComplex (N : ModuleCat.{u} A) (x : A) : ShortComplex (ModuleCat.{u} A) :=
  ShortComplex.mk (ModuleCat.ofHom (DistribSMul.toLinearMap A N x))
    (ModuleCat.ofHom (Ideal.span ({x} : Set A) • (⊤ : Submodule A N)).mkQ) (by
      ext z
      change Submodule.Quotient.mk (x • z) =
        (0 : N ⧸ (Ideal.span ({x} : Set A) • (⊤ : Submodule A N)))
      rw [Submodule.Quotient.mk_eq_zero]
      exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self x) Submodule.mem_top)

/-- Short exactness of `smulShortComplex N x` when `x` is `N`-regular. -/
theorem shortExact_smulShortComplex {N : ModuleCat.{u} A} {x : A} (hx : IsSMulRegular N x) :
    (smulShortComplex N x).ShortExact :=
  shortComplex_shortExact_of_function_exact
    (fun _ _ huv ↦ hx huv) (Submodule.mkQ_surjective _) (by
      intro z
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      constructor
      · intro hz
        refine Submodule.smul_induction_on hz (fun a ha y _ ↦ ?_)
          (fun _ _ ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩ ↦ ⟨w₁ + w₂, by rw [map_add, hw₁, hw₂]⟩)
        obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp ha
        exact ⟨r • y, by change x • (r • y) = (r * x) • y; rw [mul_comm, mul_smul]⟩
      · rintro ⟨w, rfl⟩
        exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self x) Submodule.mem_top)

/-- Prime-avoidance step for Theorems 2.11 and 2.12 (`main.tex:266-269`): if `A ⧸ (fa ⊔ fb)` is
Artinian, `M` is finite with `fb.powerTorsion M = ⊥`, and
`Module.supportDim A (modIdealQuotObj fa M) ≤ (d + 1 : ℕ)`, then there exists an `M`-regular
element `x ∈ fb` such that `Module.supportDim A (modIdealQuotObj fa (M ⧸ x M)) ≤ (d : ℕ)`. -/
private lemma exists_regular_mem_lowering_supportDim [IsNoetherianRing A] {fa fb : Ideal A}
    (hart : IsArtinianRing (A ⧸ (fa ⊔ fb))) (M : ModuleCat.{u} A) [Module.Finite A M]
    (hpt_bot : fb.powerTorsion M = ⊥) {d : ℕ}
    (hdim : Module.supportDim A (modIdealQuotObj fa M) ≤ (d + 1 : WithBot ℕ∞)) :
    ∃ x ∈ fb, IsSMulRegular M x ∧
      Module.supportDim A
        (modIdealQuotObj fa
          (ModuleCat.of A (M ⧸ (Ideal.span ({x} : Set A) • (⊤ : Submodule A M))))) ≤
          (d : WithBot ℕ∞) := by
  have : IsNoetherian A M := inferInstance
  have : Module.Finite A (modIdealQuotObj fa M) := inferInstance
  let J_ann : Ideal A := Module.annihilator A (modIdealQuotObj fa M)
  let s₁ : Set (Ideal A) := associatedPrimes A M
  let s₂ : Set (Ideal A) := {p ∈ J_ann.minimalPrimes | ¬ p.IsMaximal}
  have hs₁_fin : s₁.Finite := associatedPrimes.finite A M
  have hs₂_fin : s₂.Finite :=
    (Ideal.finite_minimalPrimes_of_isNoetherianRing A J_ann).subset fun _ hp ↦ hp.1
  have hfin : (s₁ ∪ s₂).Finite := hs₁_fin.union hs₂_fin
  have hprime : ∀ p ∈ s₁ ∪ s₂, p.IsPrime := by
    rintro p (hp | hp)
    · exact hp.isPrime
    · exact hp.1.1.1
  have hnot_le : ∀ p ∈ s₁ ∪ s₂, ¬ fb ≤ p := by
    rintro p (hp | hp) hle
    · have htors_bot : Submodule.torsionBySet A M fb = ⊥ :=
        eq_bot_iff.mpr ((fb.torsionBySet_le_powerTorsion M).trans hpt_bot.le)
      obtain ⟨r, hrfb, hr_reg⟩ := (fb.one_le_depth_iff_exists_isSMulRegular M).mp
        ((fb.one_le_depth_iff_torsionBySet_eq_bot M).mpr htors_bot)
      exact ((fb.exists_mem_isSMulRegular_iff (M := M)).mp ⟨r, hrfb, hr_reg⟩) p hp hle
    · have hfa_le : fa ≤ J_ann := by
        intro a ha
        rw [Module.mem_annihilator]
        intro q
        obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ q
        change Submodule.Quotient.mk (a • m) = (0 : modIdealQuotObj fa M)
        rw [Submodule.Quotient.mk_eq_zero]
        exact Submodule.smul_mem_smul ha Submodule.mem_top
      have hsup_le : fa ⊔ fb ≤ p := sup_le (hfa_le.trans hp.1.1.2) hle
      have : p.IsPrime := hp.1.1.1
      exact hp.2 (isMaximal_of_le_of_isArtinianRing_quotient hart hsup_le)
  obtain ⟨x, hxfb, hx_notMem⟩ := exists_mem_notMem_of_finite_primes hfin hprime hnot_le
  have hx_reg : IsSMulRegular M x := by
    by_contra hnot_reg
    rw [IsSMulRegular] at hnot_reg
    have hex_ne : ∃ m : M, m ≠ 0 ∧ x • m = 0 := by
      by_contra! hall
      refine hnot_reg fun m₁ m₂ hm ↦ sub_eq_zero.mp ?_
      by_contra hne
      exact hall (m₁ - m₂) hne (by rw [smul_sub]; exact sub_eq_zero.mpr hm)
    obtain ⟨m, hm0, hxm⟩ := hex_ne
    have hx_zd : x ∈ ⋃ p ∈ associatedPrimes A M, (p : Set A) := by
      rw [biUnion_associatedPrimes_eq_zero_divisors]
      exact ⟨m, hm0, hxm⟩
    obtain ⟨p, hp, hxp⟩ := Set.mem_iUnion₂.mp hx_zd
    exact hx_notMem p (Or.inl hp) hxp
  refine ⟨x, hxfb, hx_reg, ?_⟩
  let Qx : ModuleCat.{u} A :=
    ModuleCat.of A (M ⧸ (Ideal.span ({x} : Set A) • (⊤ : Submodule A M)))
  let Wx := Module.support A (modIdealQuotObj fa Qx)
  let W := Module.support A (modIdealQuotObj fa M)
  rw [Module.supportDim, Order.krullDim]
  refine iSup_le fun s ↦ ?_
  let q₀ : PrimeSpectrum A := (s 0).1
  have hq₀_Wx : q₀ ∈ Wx := (s 0).2
  have hsurj_mod : Function.Surjective
      (Submodule.mapQ (fa • (⊤ : Submodule A M)) (fa • (⊤ : Submodule A Qx))
        (Ideal.span ({x} : Set A) • (⊤ : Submodule A M)).mkQ (by
          intro m hm
          refine Submodule.smul_induction_on hm (fun a ha y _ ↦ ?_) (fun _ _ h₁ h₂ ↦ ?_)
          · change (Ideal.span ({x} : Set A) • (⊤ : Submodule A M)).mkQ (a • y) ∈
              fa • (⊤ : Submodule A Qx)
            rw [map_smul]
            exact Submodule.smul_mem_smul ha Submodule.mem_top
          · exact Submodule.add_mem _ h₁ h₂)) := by
    intro z
    obtain ⟨q, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    exact ⟨Submodule.Quotient.mk m, rfl⟩
  have hWx_sub_W : Wx ⊆ W := Module.support_subset_of_surjective _ hsurj_mod
  have hx_ann_Qx : x ∈ Module.annihilator A (modIdealQuotObj fa Qx) := by
    rw [Module.mem_annihilator]
    intro z
    obtain ⟨q, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    change Submodule.Quotient.mk (Submodule.Quotient.mk (x • m) : Qx) =
      (0 : modIdealQuotObj fa Qx)
    have hxm0 : (Submodule.Quotient.mk (x • m) : Qx) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr
        (Submodule.smul_mem_smul (Ideal.mem_span_singleton_self x) Submodule.mem_top)
    rw [hxm0, Submodule.Quotient.mk_zero]
  have hx_in_q₀ : x ∈ q₀.asIdeal :=
    IsConcreteLE.le_iff.mp (Module.annihilator_le_of_mem_support hq₀_Wx) hx_ann_Qx
  have hJ_le_q₀ : J_ann ≤ q₀.asIdeal :=
    Module.annihilator_le_of_mem_support (hWx_sub_W hq₀_Wx)
  obtain ⟨p, hp_min, hp_le_q₀⟩ := Ideal.exists_minimalPrimes_le hJ_le_q₀
  by_cases hslen : s.length = 0
  · rw [hslen]
    exact Nat.cast_le.mpr (Nat.zero_le d)
  · have hpos : 0 < s.length := Nat.pos_of_ne_zero hslen
    let q₁ : PrimeSpectrum A := (s ⟨1, Nat.lt_succ_of_le hpos⟩).1
    have hq₀_lt_q₁ : q₀ < q₁ := s.step ⟨0, hpos⟩
    have hp_not_max : ¬ p.IsMaximal := by
      intro hmax
      have hp_lt_q₁ : p < q₁.asIdeal := lt_of_le_of_lt hp_le_q₀ hq₀_lt_q₁
      exact ne_of_lt hp_lt_q₁ (hmax.eq_of_le q₁.isPrime.ne_top hp_lt_q₁.le)
    have hp_s₂ : p ∈ s₂ := ⟨hp_min, hp_not_max⟩
    have hx_not_p : x ∉ p := hx_notMem p (Or.inr hp_s₂)
    have hp_lt_q₀ : p < q₀.asIdeal :=
      lt_of_le_of_ne hp_le_q₀ fun heq ↦ hx_not_p (heq ▸ hx_in_q₀)
    let pSpec : PrimeSpectrum A := ⟨p, hp_min.1.1⟩
    have hp_W : pSpec ∈ W := Module.mem_support_iff_of_finite.mpr hp_min.1.2
    let sExt : LTSeries W :=
      { length := s.length + 1
        toFun := Fin.cons ⟨pSpec, hp_W⟩ (fun k ↦ ⟨(s k).1, hWx_sub_W (s k).2⟩)
        step := fun k ↦ by
          refine Fin.cases ?_ (fun j ↦ ?_) k
          · exact hp_lt_q₀
          · exact s.step j }
    have hsExt_le : (sExt.length : WithBot ℕ∞) ≤ Module.supportDim A (modIdealQuotObj fa M) :=
      le_iSup (fun t : LTSeries W ↦ (t.length : WithBot ℕ∞)) sExt
    have hbound : ((s.length + 1 : ℕ) : WithBot ℕ∞) ≤ ((d + 1 : ℕ) : WithBot ℕ∞) :=
      hsExt_le.trans hdim
    have hnat_le : s.length + 1 ≤ d + 1 := Nat.cast_le.mp hbound
    exact Nat.cast_le.mpr (by omega)

/-- **Theorem 2.11 (`\label{T:dim<1}`, `main.tex:230-242`)**:
Let `fa` and `fb` be ideals of a Noetherian ring `A` such that `A ⧸ (fa ⊔ fb)` is Artinian. Let
`M` be a finite `A`-module such that `dim(M / fa M) ≤ 1`
(`Module.supportDim A (modIdealQuotObj fa M) ≤ 1`). Then `H^i_fb(H^j_fa(M))` is an Artinian
`A`-module for all `i, j : ℕ`. -/
theorem isArtinian_localCohomology_localCohomology_of_supportDim_le_one [IsNoetherianRing A]
    {fa fb : Ideal A} (hart : IsArtinianRing (A ⧸ (fa ⊔ fb))) (M : ModuleCat.{u} A)
    [Module.Finite A M] (hdim : Module.supportDim A (modIdealQuotObj fa M) ≤ 1) (i j : ℕ) :
    IsArtinian A ((localCohomology fb i).obj ((localCohomology fa j).obj M)) := by
  have : IsNoetherian A M := inferInstance
  obtain ⟨hiff, hpt_Mbar, hdim_le⟩ := reduce_to_quotient_powerTorsion hart M i j
  rw [hiff]
  let Mbar := ModuleCat.of A (M ⧸ fb.powerTorsion M)
  have : Module.Finite A Mbar := inferInstance
  have hdim_Mbar : Module.supportDim A (modIdealQuotObj fa Mbar) ≤ ((0 + 1 : ℕ) : WithBot ℕ∞) :=
    hdim_le.trans hdim
  obtain ⟨x, hxfb, hx_reg, hdim_Qx⟩ :=
    exists_regular_mem_lowering_supportDim hart Mbar hpt_Mbar hdim_Mbar
  let Qx := ModuleCat.of A (Mbar ⧸ (Ideal.span ({x} : Set A) • (⊤ : Submodule A Mbar)))
  have : Module.Finite A Qx := inferInstance
  have hQx_art : ∀ k : ℕ, IsArtinian A ((localCohomology fa k).obj Qx) := fun k ↦
    isArtinian_localCohomology_of_supportDim_modIdealQuotObj_le_zero fa Qx
      (by simpa using hdim_Qx) k
  let Sx := smulShortComplex Mbar x
  have hSx := shortExact_smulShortComplex hx_reg
  let f_lc := (localCohomology fa j).map Sx.f
  have hf_eq : f_lc = x • 𝟙 ((localCohomology fa j).obj Mbar) := by
    have hmx_id : Sx.f = x • 𝟙 Mbar := by ext; rfl
    dsimp only [f_lc]
    rw [hmx_id, Functor.map_smul, CategoryTheory.Functor.map_id]
  have hker_f : IsArtinian A (kerObj f_lc) := by
    cases j with
    | zero =>
      have hinj := localCohomology.injective_map_f_zero fa hSx
      have : Subsingleton (kerObj f_lc) :=
        subsingleton_iff.mpr fun u v ↦ Subtype.ext (hinj (u.2.trans v.2.symm))
      infer_instance
    | succ m =>
      exact kerObj_mem_of_exact_left (ModuleCat.isArtinianProperty A)
        (localCohomology.function_exact_δ_map_f fa hSx m) (hQx_art m)
  have hcoker_f : IsArtinian A (cokerObj f_lc) :=
    cokerObj_mem_of_exact_right (ModuleCat.isArtinianProperty A)
      (localCohomology.function_exact_map_f_map_g fa hSx j) (hQx_art j)
  let Hij := (localCohomology fb i).obj ((localCohomology fa j).obj Mbar)
  have hker_Hij : IsArtinian A (kerObj ((localCohomology fb i).map f_lc)) := by
    cases i with
    | zero =>
      exact kerObj_localCohomology_zero_map_mem (ModuleCat.isArtinianProperty A) fb f_lc
        (isArtinian_localCohomology_of_isArtinian fb _ 0)
    | succ m =>
      exact kerObj_localCohomology_succ_map_mem (ModuleCat.isArtinianProperty A) fb f_lc m
        (isArtinian_localCohomology_of_isArtinian fb _ (m + 1))
        (isArtinian_localCohomology_of_isArtinian fb _ m)
  have hmap_Hij : (localCohomology fb i).map f_lc = x • 𝟙 Hij := by
    rw [hf_eq, Functor.map_smul, CategoryTheory.Functor.map_id]
  have hker_smul : IsArtinian A (LinearMap.ker (DistribSMul.toLinearMap A Hij x)) := by
    rw [hmap_Hij] at hker_Hij
    exact hker_Hij
  have hpt_fb : fb.powerTorsion Hij = ⊤ :=
    localCohomology.powerTorsion_obj_eq_top fb i ((localCohomology fa j).obj Mbar)
  have hpt_x : (Ideal.span ({x} : Set A)).powerTorsion Hij = ⊤ :=
    eq_top_iff.mpr (hpt_fb.symm.le.trans
      (Ideal.powerTorsion_le_powerTorsion_of_le
        (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hxfb)) Hij))
  exact isArtinian_of_powerTorsion_span_singleton x hpt_x hker_smul

/-- Vanishing of `H^{k+2}_fb(H^m_fa(M) / x H^m_fa(M))` when `A ⧸ (fa ⊔ fb)` is Artinian and
`dim(M / (fa + xA) M) ≤ 1` (`main.tex:283-285`). -/
private lemma subsingleton_localCohomology_add_two_quotObj_of_supportDim_le_one
    [IsNoetherianRing A] {fa fb : Ideal A} (hart : IsArtinianRing (A ⧸ (fa ⊔ fb)))
    (M : ModuleCat.{u} A) [Module.Finite A M] (x : A) (m k : ℕ)
    (hdim : Module.supportDim A
      (modIdealQuotObj fa
        (ModuleCat.of A (M ⧸ (Ideal.span ({x} : Set A) • (⊤ : Submodule A M))))) ≤ 1) :
    Subsingleton ((localCohomology fb (k + 2)).obj
      (localCohomologyQuotObj fa (Ideal.span ({x} : Set A)) m M)) := by
  let N := localCohomologyQuotObj fa (Ideal.span ({x} : Set A)) m M
  rw [← Module.support_eq_empty_iff (R := A), Set.eq_empty_iff_forall_notMem]
  intro p hp
  have : p.asIdeal.IsPrime := p.isPrime
  let S := Localization.AtPrime p.asIdeal
  let H := (localCohomology fb (k + 2)).obj N
  have hnt_loc : Nontrivial (LocalizedModule p.asIdeal.primeCompl H) := hp
  let eTensorH : LocalizedModule p.asIdeal.primeCompl H ≃ₗ[S] S ⊗[A] H :=
    LocalizedModule.equivTensorProduct p.asIdeal.primeCompl H
  have : Nontrivial (S ⊗[A] H) := eTensorH.symm.toEquiv.nontrivial
  let fbS : Ideal S := fb.map (algebraMap A S)
  let NS : ModuleCat.{u} S := ModuleCat.of S (S ⊗[A] N)
  have hnt_S : Nontrivial ((localCohomology fbS (k + 2)).obj NS) :=
    (localCohomology.flatBaseChangeLinearEquiv S fb (k + 2) N).symm.toEquiv.nontrivial
  have hfb_le : fb ≤ p.asIdeal :=
    localCohomology.support_obj_subset_zeroLocus fb (k + 2) N hp
  have hp_N : p ∈ Module.support A N := support_localCohomology_subset fb (k + 2) N hp
  have hfa_le : fa ≤ p.asIdeal := by
    have hp_Hm : p ∈ Module.support A ((localCohomology fa m).obj M) :=
      Module.support_subset_of_surjective _
        (modIdealQuotMk_surjective (Ideal.span ({x} : Set A)) _) hp_N
    exact localCohomology.support_obj_subset_zeroLocus fa m M hp_Hm
  let J : Ideal A := Module.annihilator A M ⊔ Ideal.span ({x} : Set A)
  have hJ_kill_N : ∀ a ∈ J, ∀ z : N, a • z = 0 := by
    intro a ha z
    obtain ⟨h, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    obtain ⟨a₁, ha₁, a₂, ha₂, rfl⟩ := Submodule.mem_sup.mp ha
    rw [add_smul]
    have h₁ : a₁ • h = 0 := by
      have ha₁_id : a₁ • 𝟙 M = 0 := by
        ext w
        exact Module.mem_annihilator.mp ha₁ w
      have hmap0 : (localCohomology fa m).map (a₁ • 𝟙 M) = 0 := by
        rw [ha₁_id, Functor.map_zero]
      rw [Functor.map_smul, CategoryTheory.Functor.map_id] at hmap0
      exact LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp hmap0) h
    have h₂ : (Submodule.Quotient.mk (a₂ • h) : N) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.smul_mem_smul ha₂ Submodule.mem_top)
    change Submodule.Quotient.mk (a₁ • h + a₂ • h) = (0 : N)
    rw [h₁, zero_add]
    exact h₂
  have hI_pt_N : (J ⊔ fa).powerTorsion N = ⊤ := by
    rw [powerTorsion_sup, eq_top_iff]
    refine le_inf ?_ ?_
    · intro z _
      rw [Ideal.mem_powerTorsion_iff]
      refine ⟨1, fun a ha ↦ ?_⟩
      rw [pow_one] at ha
      exact hJ_kill_N a ha z
    · intro z _
      obtain ⟨h, rfl⟩ := Submodule.Quotient.mk_surjective _ z
      have hh : h ∈ fa.powerTorsion ((localCohomology fa m).obj M) :=
        (localCohomology.powerTorsion_obj_eq_top fa m M) ▸ Submodule.mem_top
      exact fa.map_powerTorsion_le (modIdealQuotMk (Ideal.span ({x} : Set A)) _).hom
        ⟨h, hh, rfl⟩
  let IS : Ideal S := (J ⊔ fa).map (algebraMap A S)
  have hIS_pt_NS : IS.powerTorsion NS = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro w
    refine TensorProduct.inductionOn w (fun s z ↦ ?_) (fun u v hu hv ↦ Submodule.add_mem _ hu hv)
    have hz : z ∈ (J ⊔ fa).powerTorsion N := hI_pt_N ▸ Submodule.mem_top
    obtain ⟨r, hr⟩ := Ideal.mem_powerTorsion_iff.mp hz
    rw [Ideal.mem_powerTorsion_iff]
    refine ⟨r, fun b hb ↦ ?_⟩
    rw [← Ideal.map_pow] at hb
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hb
    · rintro _ ⟨a, ha, rfl⟩
      change (algebraMap A S a) • (s ⊗ₜ[A] z) = 0
      rw [TensorProduct.smul_tmul', smul_eq_mul, ← Algebra.smul_def,
        TensorProduct.smul_tmul, hr a ha, TensorProduct.tmul_zero]
    · exact zero_smul S _
    · intro c₁ c₂ _ _ hc₁ hc₂
      rw [add_smul, hc₁, hc₂, add_zero]
    · intro c₁ c₂ _ hc₂
      rw [smul_eq_mul, mul_smul, hc₂, smul_zero]
  let faS : Ideal S := fa.map (algebraMap A S)
  have hfaS_pt_NS : faS.powerTorsion NS = ⊤ :=
    eq_top_iff.mpr (hIS_pt_NS.symm.le.trans
      (Ideal.powerTorsion_le_powerTorsion_of_le
        (Ideal.map_mono (le_sup_right : fa ≤ J ⊔ fa)) NS))
  let mS : Ideal S := IsLocalRing.maximalIdeal S
  have hmS_prime : mS.IsPrime := inferInstance
  have hrad_mS : (fbS ⊔ faS).radical = mS := by
    apply le_antisymm
    · have hle : fbS ⊔ faS ≤ mS := by
        dsimp only [mS]
        rw [← Localization.AtPrime.map_eq_maximalIdeal]
        exact sup_le (Ideal.map_mono hfb_le) (Ideal.map_mono hfa_le)
      exact hmS_prime.radical_le_iff.mpr hle
    · rw [Ideal.radical_eq_sInf, le_sInf_iff]
      rintro P ⟨hP_le, hP_prime⟩
      have : P.IsPrime := hP_prime
      have hcomap_le : fa ⊔ fb ≤ P.comap (algebraMap A S) :=
        sup_le (Ideal.map_le_iff_le_comap.mp (le_sup_right.trans hP_le))
          (Ideal.map_le_iff_le_comap.mp (le_sup_left.trans hP_le))
      have hcomap_max : (P.comap (algebraMap A S)).IsMaximal :=
        isMaximal_of_le_of_isArtinianRing_quotient hart hcomap_le
      have hcomap_le_p : P.comap (algebraMap A S) ≤ p.asIdeal := by
        intro a ha
        by_contra hap
        have hu : IsUnit (algebraMap A S a) :=
          IsLocalization.map_units S (⟨a, hap⟩ : p.asIdeal.primeCompl)
        exact hP_prime.ne_top (Ideal.eq_top_of_isUnit_mem P ha hu)
      have hcomap_eq : P.comap (algebraMap A S) = p.asIdeal :=
        hcomap_max.eq_of_le p.isPrime.ne_top hcomap_le_p
      dsimp only [mS]
      rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_le_iff_le_comap]
      exact hcomap_eq.symm.le
  let Qx := ModuleCat.of A (M ⧸ (Ideal.span ({x} : Set A) • (⊤ : Submodule A M)))
  have hIS_sub_Wx : ∀ q : PrimeSpectrum S, IS ≤ q.asIdeal →
      PrimeSpectrum.comap (algebraMap A S) q ∈ Module.support A (modIdealQuotObj fa Qx) := by
    intro q hqIS
    change PrimeSpectrum.comap (algebraMap A S) q ∈
      Module.support A (Qx ⧸ (fa • (⊤ : Submodule A Qx)))
    rw [Module.support_quotient fa]
    have hq_comap : J ⊔ fa ≤ (PrimeSpectrum.comap (algebraMap A S) q).asIdeal :=
      Ideal.map_le_iff_le_comap.mp hqIS
    have hAnnM_le : Module.annihilator A M ≤ (PrimeSpectrum.comap (algebraMap A S) q).asIdeal :=
      (le_sup_left.trans le_sup_left).trans hq_comap
    have hx_le : Ideal.span ({x} : Set A) ≤ (PrimeSpectrum.comap (algebraMap A S) q).asIdeal :=
      (le_sup_right.trans le_sup_left).trans hq_comap
    have hfa_q : fa ≤ (PrimeSpectrum.comap (algebraMap A S) q).asIdeal :=
      le_sup_right.trans hq_comap
    have hQx_supp : PrimeSpectrum.comap (algebraMap A S) q ∈ Module.support A Qx := by
      change PrimeSpectrum.comap (algebraMap A S) q ∈
        Module.support A (M ⧸ (Ideal.span ({x} : Set A) • (⊤ : Submodule A M)))
      rw [Module.support_quotient]
      exact ⟨Module.mem_support_iff_of_finite.mpr hAnnM_le, hx_le⟩
    exact ⟨hQx_supp, hfa_q⟩
  let badS : Set (Ideal S) := {q ∈ IS.minimalPrimes | q ≠ mS}
  have : IsNoetherianRing S := IsLocalization.isNoetherianRing p.asIdeal.primeCompl S inferInstance
  have hbadS_fin : badS.Finite :=
    (Ideal.finite_minimalPrimes_of_isNoetherianRing S IS).subset fun _ hq ↦ hq.1
  have hbadS_prime : ∀ q ∈ badS, q.IsPrime := fun _ hq ↦ hq.1.1.1
  have hbadS_not_le : ∀ q ∈ badS, ¬ mS ≤ q := by
    intro q hq hmSq
    have : q.IsPrime := hq.1.1.1
    exact hq.2 (le_antisymm (IsLocalRing.le_maximalIdeal hq.1.1.1.ne_top) hmSq)
  obtain ⟨y, hymS, hy_notMem⟩ :=
    exists_mem_notMem_of_finite_primes hbadS_fin hbadS_prime hbadS_not_le
  have hIS_le_mS : IS ≤ mS := by
    have hNS_nt : Nontrivial NS := by
      by_contra hsub
      rw [not_nontrivial_iff_subsingleton] at hsub
      have hzero : Subsingleton ((localCohomology fbS (k + 2)).obj NS) :=
        ModuleCat.isZero_iff_subsingleton.mp
          ((localCohomology fbS (k + 2)).map_isZero (ModuleCat.isZero_of_subsingleton _))
      exact false_of_nontrivial_of_subsingleton ((localCohomology fbS (k + 2)).obj NS)
    by_contra hIS_top
    have htop : IS = ⊤ := by
      by_contra hne_top
      exact hIS_top (IsLocalRing.le_maximalIdeal hne_top)
    rw [htop, Ideal.powerTorsion_top] at hIS_pt_NS
    have : Subsingleton NS := subsingleton_of_forall_eq 0 fun z ↦
      (Submodule.mem_bot S).mp (hIS_pt_NS.symm ▸ Submodule.mem_top)
    exact false_of_nontrivial_of_subsingleton NS
  have hrad_yIS : (Ideal.span ({y} : Set S) ⊔ IS).radical = mS := by
    apply le_antisymm
    · exact hmS_prime.radical_le_iff.mpr
        (sup_le (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hymS)) hIS_le_mS)
    · rw [Ideal.radical_eq_sInf, le_sInf_iff]
      rintro P ⟨hP_le, hP_prime⟩
      have : P.IsPrime := hP_prime
      obtain ⟨q, hq_min, hq_le_P⟩ := Ideal.exists_minimalPrimes_le (le_sup_right.trans hP_le)
      by_cases hqm : q = mS
      · exact hqm ▸ hq_le_P
      · have hy_not_q : y ∉ q := hy_notMem q ⟨hq_min, hqm⟩
        have hy_P : y ∈ P :=
          IsConcreteLE.le_iff.mp (le_sup_left.trans hP_le) (Ideal.mem_span_singleton_self y)
        have hq_lt_P : q < P := lt_of_le_of_ne hq_le_P fun heq ↦ hy_not_q (heq ▸ hy_P)
        have hP_le_mS : P ≤ mS := IsLocalRing.le_maximalIdeal hP_prime.ne_top
        by_contra hmS_not_le
        have hP_lt_mS : P < mS := lt_of_le_of_ne hP_le_mS fun heq ↦ hmS_not_le heq.symm.le
        let qSpec : PrimeSpectrum S := ⟨q, hq_min.1.1⟩
        let PSpec : PrimeSpectrum S := ⟨P, hP_prime⟩
        let mSpec : PrimeSpectrum S := ⟨mS, hmS_prime⟩
        have hstrict : ∀ {Q₁ Q₂ : PrimeSpectrum S}, Q₁.asIdeal < Q₂.asIdeal →
            PrimeSpectrum.comap (algebraMap A S) Q₁ <
              PrimeSpectrum.comap (algebraMap A S) Q₂ := by
          intro Q₁ Q₂ hlt
          obtain ⟨s, hs₂, hs₁⟩ := IsConcreteLE.exists_of_lt hlt
          obtain ⟨⟨a, t⟩, hat⟩ := IsLocalization.surj p.asIdeal.primeCompl s
          have ha₂ : algebraMap A S a ∈ Q₂.asIdeal := by
            rw [← hat]
            exact Q₂.asIdeal.mul_mem_right _ hs₂
          have ha₁ : algebraMap A S a ∉ Q₁.asIdeal := by
            intro ha_in
            rw [← hat] at ha_in
            have ht_unit : IsUnit (algebraMap A S t) := IsLocalization.map_units S t
            obtain ⟨u, hu⟩ := ht_unit
            have hs_in : s ∈ Q₁.asIdeal := by
              have hmul := Q₁.asIdeal.mul_mem_right (↑u⁻¹ : S) ha_in
              rwa [mul_assoc, ← hu, Units.mul_inv, mul_one] at hmul
            exact hs₁ hs_in
          exact lt_of_le_of_ne (Ideal.comap_mono hlt.le) fun heq ↦
            ha₁ (by
              have hmem : a ∈ (PrimeSpectrum.comap (algebraMap A S) Q₂).asIdeal := ha₂
              rwa [← heq] at hmem)
        let chain2 : LTSeries (Module.support A (modIdealQuotObj fa Qx)) :=
          { length := 2
            toFun := ![(⟨PrimeSpectrum.comap (algebraMap A S) qSpec, hIS_sub_Wx qSpec hq_min.1.2⟩),
              (⟨PrimeSpectrum.comap (algebraMap A S) PSpec,
                hIS_sub_Wx PSpec (le_sup_right.trans hP_le)⟩),
              (⟨PrimeSpectrum.comap (algebraMap A S) mSpec, hIS_sub_Wx mSpec hIS_le_mS⟩)]
            step := fun i ↦ by
              fin_cases i
              · exact hstrict hq_lt_P
              · exact hstrict hP_lt_mS }
        have h2_le : ((2 : ℕ) : WithBot ℕ∞) ≤ Module.supportDim A (modIdealQuotObj fa Qx) :=
          le_iSup (fun s : LTSeries _ ↦ (s.length : WithBot ℕ∞)) chain2
        have h2_le_1 : ((2 : ℕ) : WithBot ℕ∞) ≤ ((1 : ℕ) : WithBot ℕ∞) := h2_le.trans hdim
        exact absurd (Nat.cast_le.mp h2_le_1) (by omega)
  have hrad_mS' : (fbS ⊔ faS).radical = mS.radical := hrad_mS.trans hmS_prime.radical.symm
  have hrad_yIS' : mS.radical = (Ideal.span ({y} : Set S) ⊔ IS).radical :=
    hmS_prime.radical.trans hrad_yIS.symm
  let e1 := (localCohomologyObjEquivSupOfPowerTorsion fbS faS (k + 2) NS hfaS_pt_NS).symm
  let e2 := ((localCohomology.isoOfSameRadical hrad_mS' (k + 2)).app NS).toLinearEquiv
  let e3 := ((localCohomology.isoOfSameRadical hrad_yIS' (k + 2)).app NS).toLinearEquiv
  let e4 := localCohomologyObjEquivSupOfPowerTorsion (Ideal.span ({y} : Set S)) IS (k + 2) NS
    hIS_pt_NS
  have hsub_y : Subsingleton ((localCohomology (Ideal.span ({y} : Set S)) (k + 2)).obj NS) :=
    ModuleCat.isZero_iff_subsingleton.mp
      (localCohomology.isZero_principal_add_two_of_isNoetherianRing y k NS)
  have hsub_fbS : Subsingleton ((localCohomology fbS (k + 2)).obj NS) :=
    (e1.trans (e2.trans (e3.trans e4))).injective.subsingleton
  exact false_of_nontrivial_of_subsingleton ((localCohomology fbS (k + 2)).obj NS)

/-- **Theorem 2.12 (`\label{T:dim<2}`, `main.tex:243-295`)**:
Let `fa` and `fb` be ideals of a Noetherian ring `A` such that `A ⧸ (fa ⊔ fb)` is Artinian. Let
`M` be a finite `A`-module such that `dim(M / fa M) ≤ 2`
(`Module.supportDim A (modIdealQuotObj fa M) ≤ 2`). Then `H^1_fb(H^i_fa(M))` is an Artinian
`A`-module for all `i : ℕ`. -/
theorem isArtinian_localCohomology_one_localCohomology_of_supportDim_le_two [IsNoetherianRing A]
    {fa fb : Ideal A} (hart : IsArtinianRing (A ⧸ (fa ⊔ fb))) (M : ModuleCat.{u} A)
    [Module.Finite A M] (hdim : Module.supportDim A (modIdealQuotObj fa M) ≤ 2) (i : ℕ) :
    IsArtinian A ((localCohomology fb 1).obj ((localCohomology fa i).obj M)) := by
  cases i with
  | zero =>
    exact isArtinian_localCohomology_of_isCofinite hart (isCofinite_localCohomology_zero fa M) 1
  | succ m =>
    have : IsNoetherian A M := inferInstance
    obtain ⟨hiff, hpt_Mbar, hdim_le⟩ := reduce_to_quotient_powerTorsion hart M 1 (m + 1)
    rw [hiff]
    let Mbar := ModuleCat.of A (M ⧸ fb.powerTorsion M)
    have : Module.Finite A Mbar := inferInstance
    have hdim_Mbar : Module.supportDim A (modIdealQuotObj fa Mbar) ≤ ((1 + 1 : ℕ) : WithBot ℕ∞) :=
      hdim_le.trans hdim
    obtain ⟨x, hxfb, hx_reg, hdim_Qx⟩ :=
      exists_regular_mem_lowering_supportDim hart Mbar hpt_Mbar hdim_Mbar
    let Qx := ModuleCat.of A (Mbar ⧸ (Ideal.span ({x} : Set A) • (⊤ : Submodule A Mbar)))
    have : Module.Finite A Qx := inferInstance
    have hdim_Qx' : Module.supportDim A (modIdealQuotObj fa Qx) ≤ 1 := by simpa using hdim_Qx
    let Sx := smulShortComplex Mbar x
    have hSx := shortExact_smulShortComplex hx_reg
    let f_lc := (localCohomology fa (m + 1)).map Sx.f
    have hf_eq : f_lc = x • 𝟙 ((localCohomology fa (m + 1)).obj Mbar) := by
      have hmx_id : Sx.f = x • 𝟙 Mbar := by ext; rfl
      dsimp only [f_lc]
      rw [hmx_id, Functor.map_smul, CategoryTheory.Functor.map_id]
    have hCok_art : IsArtinian A ((localCohomology fb 0).obj (cokerObj f_lc)) := by
      let g_m1 := (localCohomology fa (m + 1)).map Sx.g
      have hex_fg1 := localCohomology.function_exact_map_f_map_g fa hSx (m + 1)
      let jCok : cokerObj f_lc →ₗ[A] (localCohomology fa (m + 1)).obj Qx :=
        (LinearMap.range f_lc.hom).liftQ g_m1.hom (by
          rintro _ ⟨w, rfl⟩
          exact (hex_fg1 (f_lc.hom w)).mpr ⟨w, rfl⟩)
      have hjCok_inj : Function.Injective jCok := by
        rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
        intro q hq
        obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ q
        rw [Submodule.Quotient.mk_eq_zero]
        exact (hex_fg1 z).mp hq
      have hSC_cok := shortComplex_shortExact_of_function_exact
        hjCok_inj (LinearMap.range jCok).mkQ_surjective (LinearMap.exact_map_mkQ_range jCok)
      have : IsArtinian A ((localCohomology fb 0).obj ((localCohomology fa (m + 1)).obj Qx)) :=
        isArtinian_localCohomology_localCohomology_of_supportDim_le_one hart Qx hdim_Qx' 0 (m + 1)
      exact isArtinian_of_injective ((localCohomology fb 0).map (ModuleCat.ofHom jCok)).hom
        (localCohomology.injective_map_f_zero fb hSC_cok)
    have hKer_art : IsArtinian A ((localCohomology fb 1).obj (kerObj f_lc)) := by
      let f_m := (localCohomology fa m).map Sx.f
      let g_m := (localCohomology fa m).map Sx.g
      let δ_m := localCohomology.δ fa hSx m
      have hfm_eq : f_m = x • 𝟙 ((localCohomology fa m).obj Mbar) := by
        have hmx_id : Sx.f = x • 𝟙 Mbar := by ext; rfl
        dsimp only [f_m]
        rw [hmx_id, Functor.map_smul, CategoryTheory.Functor.map_id]
      have hrange_fm : LinearMap.range f_m.hom =
          Ideal.span ({x} : Set A) • (⊤ : Submodule A ((localCohomology fa m).obj Mbar)) := by
        ext z
        constructor
        · rintro ⟨w, rfl⟩
          rw [hfm_eq]
          exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self x) Submodule.mem_top
        · intro hz
          refine Submodule.smul_induction_on hz (fun a ha w _ ↦ ?_)
            (fun _ _ ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩ ↦ ⟨w₁ + w₂, by rw [map_add, hw₁, hw₂]⟩)
          obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp ha
          refine ⟨r • w, ?_⟩
          rw [hfm_eq]
          change x • (r • w) = (r * x) • w
          rw [mul_comm, mul_smul]
      have hex₀ := localCohomology.function_exact_map_f_map_g fa hSx m
      have hex₁ := localCohomology.function_exact_map_g_δ fa hSx m
      have hex₂ := localCohomology.function_exact_δ_map_f fa hSx m
      let N_quot := localCohomologyQuotObj fa (Ideal.span ({x} : Set A)) m Mbar
      let u_ker : N_quot →ₗ[A] (localCohomology fa m).obj Qx :=
        (Ideal.span ({x} : Set A) • (⊤ : Submodule A ((localCohomology fa m).obj Mbar))).liftQ
          g_m.hom (by
            rw [← hrange_fm]
            rintro _ ⟨w, rfl⟩
            exact (hex₀ (f_m.hom w)).mpr ⟨w, rfl⟩)
      have hu_inj : Function.Injective u_ker := by
        rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
        intro q hq
        obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ q
        rw [Submodule.Quotient.mk_eq_zero, ← hrange_fm]
        exact (hex₀ w).mp hq
      let v_ker : ((localCohomology fa m).obj Qx) →ₗ[A] kerObj f_lc :=
        { toFun := fun z ↦ ⟨δ_m.hom z, (hex₂ (δ_m.hom z)).mpr ⟨z, rfl⟩⟩
          map_add' := fun _ _ ↦ Subtype.ext (map_add δ_m.hom _ _)
          map_smul' := fun _ _ ↦ Subtype.ext (map_smul δ_m.hom _ _) }
      have hv_surj : Function.Surjective v_ker := fun ⟨y, hy⟩ ↦ by
        obtain ⟨z, rfl⟩ := (hex₂ y).mp hy
        exact ⟨z, rfl⟩
      have huv_ex : Function.Exact u_ker v_ker := by
        intro z
        constructor
        · intro hz0
          have hδ0 : δ_m.hom z = 0 := congrArg Subtype.val hz0
          obtain ⟨w, rfl⟩ := (hex₁ z).mp hδ0
          exact ⟨Submodule.Quotient.mk w, rfl⟩
        · rintro ⟨q, rfl⟩
          obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ q
          apply Subtype.ext
          exact (hex₁ (g_m.hom w)).mpr ⟨w, rfl⟩
      have hSC_ker := shortComplex_shortExact_of_function_exact hu_inj hv_surj huv_ex
      have hH1_Qx : IsArtinian A ((localCohomology fb 1).obj ((localCohomology fa m).obj Qx)) :=
        isArtinian_localCohomology_localCohomology_of_supportDim_le_one hart Qx hdim_Qx' 1 m
      have hH2_sub : Subsingleton ((localCohomology fb 2).obj N_quot) :=
        subsingleton_localCohomology_add_two_quotObj_of_supportDim_le_one hart Mbar x m 0 hdim_Qx'
      exact prop_of_exact (ModuleCat.isArtinianProperty A)
        (localCohomology.function_exact_map_g_δ fb hSC_ker 1) hH1_Qx
        (prop_of_subsingleton (ModuleCat.isArtinianProperty A) _)
    let H1 := (localCohomology fb 1).obj ((localCohomology fa (m + 1)).obj Mbar)
    have hker_H1 : IsArtinian A (kerObj ((localCohomology fb 1).map f_lc)) :=
      kerObj_localCohomology_succ_map_mem (ModuleCat.isArtinianProperty A) fb f_lc 0
        hKer_art hCok_art
    have hmap_H1 : (localCohomology fb 1).map f_lc = x • 𝟙 H1 := by
      rw [hf_eq, Functor.map_smul, CategoryTheory.Functor.map_id]
    have hker_smul : IsArtinian A (LinearMap.ker (DistribSMul.toLinearMap A H1 x)) := by
      rw [hmap_H1] at hker_H1
      exact hker_H1
    have hpt_fb : fb.powerTorsion H1 = ⊤ :=
      localCohomology.powerTorsion_obj_eq_top fb 1 ((localCohomology fa (m + 1)).obj Mbar)
    have hpt_x : (Ideal.span ({x} : Set A)).powerTorsion H1 = ⊤ :=
      eq_top_iff.mpr (hpt_fb.symm.le.trans
        (Ideal.powerTorsion_le_powerTorsion_of_le
          (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hxfb)) H1))
    exact isArtinian_of_powerTorsion_span_singleton x hpt_x hker_smul

end DimensionOneAndTwoTheorems

end Papers.arxiv_0809_3814
