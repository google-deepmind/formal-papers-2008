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

public import Papers.arxiv_0809_3814.LocalizationCriteria
public import Mathlib.RingTheory.SimpleRing.Principal
public import TauCeti.Algebra.Module.Injective.Envelope.Existence

/-!
# Artinianness of Local Cohomology from Cofiniteness and Torsion Finiteness

This module formalizes Proposition 2.9, Corollary 2.10, Lemma 2.13, Corollary 2.14, and
Corollary 2.15 of Aghapournahr and Melkersson, *Artinianness of local cohomology modules*
(`arXiv:0809.3814`), all proved under standard Lean axioms:

- **Proposition 2.9 (`\label{T:cofart1}`, `main.tex:212-220`)**:
  `isArtinian_localCohomology_of_isCofinite` (together with
  `isArtinian_localCohomology_of_isArtinianRing_quotient`).
- **Corollary 2.10 (`main.tex:222-229`)**:
  `isCofinite_localCohomology_of_isPrincipal` and
  `isArtinian_localCohomology_localCohomology_of_isPrincipal`.
- **Lemma 2.13 (`\label{L:cofart}`, `main.tex:298-307`)**:
  `cofiniteArtinianClass_powerTorsion_of_finite_torsionBySet` and
  `cofiniteArtinianClass_localCohomology_zero_of_finite_torsionBySet`.
- **Dibaei–Yassemi Theorem 6.3.9(b) (`main.tex:315`), Corollary 2.14 (`\label{C:cofart4}`,
  `main.tex:308-317`), and Corollary 2.15 (`\label{C:cofart2}`, `main.tex:318-323`)**:
  `finite_torsionBySet_localCohomology_of_finite_ext`,
  `cofiniteArtinianClass_localCohomology_zero_localCohomology_of_finite_ext`, and
  `cofiniteArtinianClass_localCohomology_zero_localCohomology_of_isCofinite_lt`.
-/

@[expose] public section

noncomputable section

universe u

namespace Papers.arxiv_0809_3814

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

section ArtinianLocalCohomologyFromCofinite

variable {A : Type u} [CommRing A]

private lemma isArtinian_of_finite_of_quotient_artinian {I : Ideal A}
    (hart : IsArtinianRing (A ⧸ I)) {W : Type u} [AddCommGroup W] [Module A W] [Module.Finite A W]
    (hkill : ∀ a ∈ I, ∀ w : W, a • w = 0) : IsArtinian A W := by
  have htors : Module.IsTorsionBySet A W I := fun w a ↦ hkill a.1 a.2 w
  let _ : Module (A ⧸ I) W := htors.module
  have : IsScalarTower A (A ⧸ I) W := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  have : Module.Finite (A ⧸ I) W := Module.Finite.of_restrictScalars_finite A (A ⧸ I) W
  have : IsArtinian (A ⧸ I) W := inferInstance
  exact isArtinian_of_surjective_algebraMap (S := A) (R := A ⧸ I) Ideal.Quotient.mk_surjective

/-- If `A ⧸ fc` is Artinian and `Ext^i_A(A ⧸ fc.radical, M)` is finitely generated for all `i : ℕ`,
then `H^n_fc(M)` is Artinian for all `n : ℕ`. -/
theorem isArtinian_localCohomology_of_isArtinianRing_quotient_of_finite_ext_radical
    [IsNoetherianRing A] {fc : Ideal A} (hart : IsArtinianRing (A ⧸ fc)) :
    ∀ (n : ℕ) (M : ModuleCat.{u} A),
      (∀ i : ℕ, Module.Finite A (Ext (ModuleCat.of A (A ⧸ fc.radical)) M i)) →
        IsArtinian A ((localCohomology fc n).obj M) := by
  let fr : Ideal A := fc.radical
  have hart_r : IsArtinianRing (A ⧸ fr) :=
    (Ideal.Quotient.factor_surjective (Ideal.le_radical : fc ≤ fr)).isArtinianRing
  have hred_r : IsReduced (A ⧸ fr) := ⟨fun q ⟨k, hqk⟩ ↦ by
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem] at hqk
    have hr_mem : r ∈ fc.radical := by
      rw [← Ideal.radical_idem fc]
      exact ⟨k, hqk⟩
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hr_mem⟩
  have hss_r : IsSemisimpleRing (A ⧸ fr) := IsArtinianRing.isSemisimpleRing_of_isReduced (A ⧸ fr)
  suffices hmain : ∀ (n : ℕ) (M : ModuleCat.{u} A),
      (∀ i : ℕ, Module.Finite A (Ext (ModuleCat.of A (A ⧸ fr)) M i)) →
        IsArtinian A ((localCohomology fr n).obj M) by
    intro n M hExt
    have : IsArtinian A ((localCohomology fr n).obj M) := hmain n M hExt
    let iso := (localCohomology.isoOfSameRadical (Ideal.radical_idem fc).symm n).app M
    exact isArtinian_of_linearEquiv iso.symm.toLinearEquiv
  have hstep_env : ∀ (M : ModuleCat.{u} A),
      (∀ i : ℕ, Module.Finite A (Ext (ModuleCat.of A (A ⧸ fr)) M i)) →
        ∃ (E Q : ModuleCat.{u} A) (hS : ShortComplex (ModuleCat.{u} A)),
          hS.X₁ = M ∧ hS.X₂ = E ∧ hS.X₃ = Q ∧ hS.ShortExact ∧ CategoryTheory.Injective E ∧
          IsArtinian A (fr.powerTorsion E) ∧
          (∀ i : ℕ, Module.Finite A (Ext (ModuleCat.of A (A ⧸ fr)) Q i)) := by
    intro M hExt
    obtain ⟨E₀, _, _, ι, hE⟩ := TauCeti.exists_isInjectiveEnvelope.{u, u} A M
    let E : ModuleCat.{u} A := ModuleCat.of A E₀
    let Q : ModuleCat.{u} A := ModuleCat.of A (E₀ ⧸ LinearMap.range ι)
    let hS_sc : ShortComplex (ModuleCat.{u} A) :=
      ShortComplex.mk (ModuleCat.ofHom ι) (ModuleCat.ofHom (LinearMap.range ι).mkQ) (by
        ext m
        exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨m, rfl⟩)
    have hS : hS_sc.ShortExact :=
      shortComplex_shortExact_of_function_exact hE.injective
        (LinearMap.range ι).mkQ_surjective (LinearMap.exact_map_mkQ_range ι)
    have : Module.Injective A E₀ := hE.moduleInjective
    have hInjE : CategoryTheory.Injective E := Module.injective_object_of_injective_module A E₀
    have htors_le : Submodule.torsionBySet A E₀ fr ≤ LinearMap.range ι := by
      let W := Submodule.torsionBySet A E₀ fr
      have hkillW : Module.IsTorsionBySet A W fr := fun w a ↦
        Subtype.ext ((Submodule.mem_torsionBySet_iff _ _).mp w.2 ⟨a.1, a.2⟩)
      let _ : Module (A ⧸ fr) W := hkillW.module
      have : IsScalarTower A (A ⧸ fr) W := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
      have hss_W : IsSemisimpleModule (A ⧸ fr) W := IsSemisimpleRing.isSemisimpleModule
      have hcompl : ComplementedLattice (Submodule (A ⧸ fr) W) :=
        (isSemisimpleModule_iff (A ⧸ fr) W).mp hss_W
      let W₀_A : Submodule A W := (LinearMap.range ι).comap W.subtype
      let W₀ : Submodule (A ⧸ fr) W :=
        { toAddSubmonoid := W₀_A.toAddSubmonoid
          smul_mem' := fun c x hx ↦ by
            obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective c
            change r • x ∈ W₀_A
            exact W₀_A.smul_mem r hx }
      obtain ⟨W₁, hW₁⟩ := hcompl.exists_isCompl W₀
      let W₁_A : Submodule A W := W₁.restrictScalars A
      have hdisj : LinearMap.range ι ⊓ W₁_A.map W.subtype = ⊥ := by
        rw [Submodule.eq_bot_iff]
        rintro z ⟨hzι, ⟨w, hw₁, rfl⟩⟩
        have hw₀ : w ∈ W₀ := hzι
        have hw_inf : w ∈ W₀ ⊓ W₁ := ⟨hw₀, hw₁⟩
        rw [hW₁.disjoint.eq_bot, Submodule.mem_bot] at hw_inf
        simp [hw_inf]
      have hmap_bot : W₁_A.map W.subtype = ⊥ :=
        TauCeti.isEssential_iff.mp hE.isEssential_range _ hdisj
      have hW₁_bot : W₁ = ⊥ := by
        rw [Submodule.eq_bot_iff]
        intro w hw
        have hw0 : W.subtype w = 0 := by
          have hmem : W.subtype w ∈ W₁_A.map W.subtype := ⟨w, hw, rfl⟩
          rwa [hmap_bot, Submodule.mem_bot] at hmem
        exact Subtype.ext hw0
      have hW₀_top : W₀ = ⊤ := by
        simpa [hW₁_bot] using hW₁.sup_eq_top
      intro z hz
      have hz_top : (⟨z, hz⟩ : W) ∈ W₀ := hW₀_top ▸ Submodule.mem_top
      exact hz_top
    have hsurj_tors : Function.Surjective (torsionBySetLinearMap (le_rfl : fr ≤ fr) ι) := by
      rintro ⟨z, hz⟩
      obtain ⟨m, rfl⟩ := IsConcreteLE.le_iff.mp htors_le hz
      refine ⟨⟨m, (Submodule.mem_torsionBySet_iff _ _).mpr fun ⟨b, hb⟩ ↦ hE.injective ?_⟩, rfl⟩
      rw [map_smul, map_zero]
      exact (Submodule.mem_torsionBySet_iff _ _).mp hz ⟨b, hb⟩
    have hfg_torsM : Module.Finite A (Submodule.torsionBySet A M fr) := by
      have := hExt 0
      exact Module.Finite.equiv (extZeroQuotientEquivTorsionBySet fr M)
    have hfg_torsE : Module.Finite A (Submodule.torsionBySet A E₀ fr) :=
      Module.Finite.of_surjective _ hsurj_tors
    have hart_torsE : IsArtinian A (Submodule.torsionBySet A E₀ fr) :=
      isArtinian_of_finite_of_quotient_artinian hart_r fun a ha w ↦
        Subtype.ext ((Submodule.mem_torsionBySet_iff _ _).mp w.2 ⟨a, ha⟩)
    have hart_ptE : IsArtinian A (fr.powerTorsion E₀) := by
      have hpt_self : fr.powerTorsion (fr.powerTorsion E₀) = ⊤ := by
        rw [Ideal.powerTorsion_eq_primaryComponent (I := fr) (M := E₀),
          Ideal.powerTorsion_eq_primaryComponent]
        exact Ideal.primaryComponent_primaryComponent_eq_top fr
      have htors_pt : IsArtinian A (Submodule.torsionBySet A (fr.powerTorsion E₀) fr) :=
        isArtinian_of_injective
          (torsionBySetLinearMap le_rfl (fr.powerTorsion E₀).subtype)
          (torsionBySetLinearMap_injective le_rfl (fr.powerTorsion E₀).injective_subtype)
      exact isArtinian_of_powerTorsion_of_torsionBySet (IsNoetherian.noetherian fr)
        hpt_self htors_pt
    have hExt_Q : ∀ i : ℕ, Module.Finite A (Ext (ModuleCat.of A (A ⧸ fr)) Q i) := by
      intro i
      cases i with
      | zero =>
        have hfin_E0 : Module.Finite A (Ext (ModuleCat.of A (A ⧸ fr)) E 0) :=
          Module.Finite.equiv (extZeroQuotientEquivTorsionBySet fr E).symm
        exact finite_of_exact (ext_covariant_exact₃ (ModuleCat.of A (A ⧸ fr)) hS 0)
          hfin_E0 (hExt 1)
      | succ m =>
        have : Subsingleton (Ext (ModuleCat.of A (A ⧸ fr)) E (m + 1)) :=
          Ext.subsingleton_of_injective (ModuleCat.of A (A ⧸ fr)) E m
        exact finite_of_exact (ext_covariant_exact₃ (ModuleCat.of A (A ⧸ fr)) hS (m + 1))
          inferInstance (hExt (m + 2))
    exact ⟨E, Q, hS_sc, rfl, rfl, rfl, hS, hInjE, hart_ptE, hExt_Q⟩
  intro n
  induction n with
  | zero =>
    intro M hExt
    obtain ⟨E, _, hS_sc, hX₁, hX₂, _, hS, _, hart_ptE, _⟩ := hstep_env M hExt
    have : IsArtinian A ((localCohomology fr 0).obj hS_sc.X₂) := by
      rw [hX₂]
      exact isArtinian_of_linearEquiv (localCohomology.zeroObjLinearEquiv fr E).symm
    have hArt₁ : IsArtinian A ((localCohomology fr 0).obj hS_sc.X₁) :=
      isArtinian_of_injective ((localCohomology fr 0).map hS_sc.f).hom
        (localCohomology.injective_map_f_zero fr hS)
    rwa [← hX₁]
  | succ m ih =>
    cases m with
    | zero =>
      intro M hExt
      obtain ⟨E, Q, hS_sc, hX₁, hX₂, hX₃, hS, hInjE, _, hExt_Q⟩ := hstep_env M hExt
      have hQ0 : IsArtinian A ((localCohomology fr 0).obj hS_sc.X₃) := by
        rw [hX₃]
        obtain ⟨EQ, _, hSQ_sc, hQX₁, hQX₂, _, hSQ, _, hart_ptEQ, _⟩ := hstep_env Q hExt_Q
        have : IsArtinian A ((localCohomology fr 0).obj hSQ_sc.X₂) := by
          rw [hQX₂]
          exact isArtinian_of_linearEquiv (localCohomology.zeroObjLinearEquiv fr EQ).symm
        have hArtQ := isArtinian_of_injective ((localCohomology fr 0).map hSQ_sc.f).hom
          (localCohomology.injective_map_f_zero fr hSQ)
        rwa [← hQX₁]
      have hE1 : Subsingleton ((localCohomology fr 1).obj hS_sc.X₂) := by
        rw [hX₂]
        exact ModuleCat.isZero_iff_subsingleton.mp
          (localCohomology.isZero_succ_of_injective fr 0 E)
      have hArt1 : IsArtinian A ((localCohomology fr 1).obj hS_sc.X₁) :=
        prop_of_exact (ModuleCat.isArtinianProperty A)
          (localCohomology.function_exact_δ_map_f fr hS 0) hQ0
          (prop_of_subsingleton (ModuleCat.isArtinianProperty A) _)
      rwa [← hX₁]
    | succ k =>
      intro M hExt
      obtain ⟨E, Q, hS_sc, hX₁, hX₂, hX₃, hS, hInjE, _, hExt_Q⟩ := hstep_env M hExt
      have hQ_ih : IsArtinian A ((localCohomology fr (k + 1)).obj hS_sc.X₃) := by
        rw [hX₃]
        exact ih Q hExt_Q
      have hE_k2 : Subsingleton ((localCohomology fr (k + 2)).obj hS_sc.X₂) := by
        rw [hX₂]
        exact ModuleCat.isZero_iff_subsingleton.mp
          (localCohomology.isZero_succ_of_injective fr (k + 1) E)
      have hArt_k2 : IsArtinian A ((localCohomology fr (k + 2)).obj hS_sc.X₁) :=
        prop_of_exact (ModuleCat.isArtinianProperty A)
          (localCohomology.function_exact_δ_map_f fr hS (k + 1)) hQ_ih
          (prop_of_subsingleton (ModuleCat.isArtinianProperty A) _)
      rwa [← hX₁]

/-- Over a Noetherian ring `A`, if `A ⧸ fc` is Artinian and `M` is finitely generated, then
`H^i_fc(M)` is Artinian for all `i : ℕ`. -/
theorem isArtinian_localCohomology_of_isArtinianRing_quotient [IsNoetherianRing A]
    {fc : Ideal A} (hart : IsArtinianRing (A ⧸ fc)) (M : ModuleCat.{u} A) [Module.Finite A M]
    (i : ℕ) : IsArtinian A ((localCohomology fc i).obj M) :=
  isArtinian_localCohomology_of_isArtinianRing_quotient_of_finite_ext_radical hart i M
    (fun _ ↦ inferInstance)

/-- **Proposition 2.9 (`\label{T:cofart1}`, `main.tex:212-220`)**:
Let `fa` and `fb` be ideals of a Noetherian ring `A` with `A ⧸ (fa ⊔ fb)` Artinian. If the
`A`-module `M` is `fa`-cofinite, then `H^i_fb(M)` is Artinian for all `i : ℕ`. -/
theorem isArtinian_localCohomology_of_isCofinite [IsNoetherianRing A] {fa fb : Ideal A}
    (hart : IsArtinianRing (A ⧸ (fa ⊔ fb))) {M : ModuleCat.{u} A} (hcof : IsCofinite fa M)
    (i : ℕ) : IsArtinian A ((localCohomology fb i).obj M) := by
  have hpt : fa.powerTorsion M = ⊤ := powerTorsion_eq_top_of_support_subset_zeroLocus hcof.1
  let e := localCohomologyObjEquivSupOfPowerTorsion fb fa i M hpt
  let e_comm := ((localCohomology.isoOfSameRadical
    (congrArg Ideal.radical (sup_comm fa fb)) i).app M).toLinearEquiv
  have hsupp_rad : Module.support A (ModuleCat.of A (A ⧸ (fa ⊔ fb).radical)) ⊆
      PrimeSpectrum.zeroLocus (fa : Set A) := by
    rw [Module.support_eq_zeroLocus]
    have hann : fa ≤ Module.annihilator A (ModuleCat.of A (A ⧸ (fa ⊔ fb).radical)) := by
      intro a ha
      rw [Module.mem_annihilator]
      intro q
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
      change Ideal.Quotient.mk (fa ⊔ fb).radical (a * r) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mul_mem_right r _
        (Ideal.le_radical ((IsConcreteLE.le_iff.mp (le_sup_left : fa ≤ fa ⊔ fb)) ha))
    exact PrimeSpectrum.zeroLocus_anti_mono_ideal hann
  have hExt : ∀ k : ℕ,
      Module.Finite A (Ext (ModuleCat.of A (A ⧸ (fa ⊔ fb).radical)) M k) := fun k ↦
    finite_ext_of_support_subset_zeroLocus fa M hcof.2 k _ hsupp_rad
  have : IsArtinian A ((localCohomology (fa ⊔ fb) i).obj M) :=
    isArtinian_localCohomology_of_isArtinianRing_quotient_of_finite_ext_radical hart i M hExt
  exact isArtinian_of_linearEquiv (e_comm.trans e)

/-- When `fa` is a principal ideal of a Noetherian ring `A` and `M` is finitely generated,
`H^j_fa(M)` is `fa`-cofinite for every `j : ℕ` (`main.tex:228`). -/
theorem isCofinite_localCohomology_of_isPrincipal [IsNoetherianRing A] {fa : Ideal A}
    [hprinc : fa.IsPrincipal] (M : ModuleCat.{u} A) [Module.Finite A M] (j : ℕ) :
    IsCofinite fa ((localCohomology fa j).obj M) := by
  obtain ⟨x, hx⟩ := hprinc.principal
  have hx' : Ideal.span ({x} : Set A) = fa := hx.symm
  subst hx'
  rcases j with _ | _ | k
  · exact isCofinite_localCohomology_zero (Ideal.span ({x} : Set A)) M
  · let loc := LocalizedModule.mkLinearMap (Submonoid.powers x) M
    let K : Submodule A M := LinearMap.ker loc
    let Mbar : Submodule A (LocalizedModule (Submonoid.powers x) M) := LinearMap.range loc
    have : IsNoetherian A M := inferInstance
    have : Module.Finite A (M ⧸ K) := inferInstance
    have : Module.Finite A Mbar := Module.Finite.equiv loc.quotKerEquivRange
    let Mx := ModuleCat.of A (LocalizedModule (Submonoid.powers x) M)
    let Cok := ModuleCat.of A (LocalizedModule (Submonoid.powers x) M ⧸ Mbar)
    have hS := shortComplex_shortExact_of_function_exact
      Mbar.injective_subtype Mbar.mkQ_surjective (LinearMap.exact_subtype_mkQ Mbar)
    have hExt_Mx_sub : ∀ i : ℕ,
        Subsingleton (Ext (ModuleCat.of A (A ⧸ Ideal.span ({x} : Set A))) Mx i) := by
      intro i
      refine subsingleton_of_forall_eq 0 fun z ↦ ?_
      obtain ⟨u, hu⟩ := IsLocalizedModule.map_units loc ⟨x, Submonoid.mem_powers x⟩
      let invMap : Mx ⟶ Mx := ModuleCat.ofHom u.inv
      have hinv : invMap ≫ (x • 𝟙 Mx) = (1 : A) • 𝟙 Mx := by
        rw [one_smul]
        apply ModuleCat.hom_ext
        have hmul : (algebraMap A (Module.End A Mx) x) * u.inv = 1 := by
          rw [← hu]
          exact Units.mul_inv u
        ext w
        change x • u.inv w = w
        exact LinearMap.congr_fun hmul w
      have hx_ann : x ∈ Module.annihilator A
          (ModuleCat.of A (A ⧸ Ideal.span ({x} : Set A))) := by
        rw [Module.mem_annihilator]
        intro q
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
        change Ideal.Quotient.mk (Ideal.span ({x} : Set A)) (x * r) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.mul_mem_right r _ (Ideal.mem_span_singleton_self x)
      calc
        z = (1 : A) • z := (one_smul A z).symm
        _ = z.comp (Ext.mk₀ ((1 : A) • 𝟙 Mx)) (add_zero i) := by rw [Ext.smul_eq_comp_mk₀]
        _ = z.comp (Ext.mk₀ (invMap ≫ (x • 𝟙 Mx))) (add_zero i) := by rw [hinv]
        _ = (z.comp (Ext.mk₀ invMap) (add_zero i)).comp (Ext.mk₀ (x • 𝟙 Mx)) (add_zero i) := by
          rw [← Ext.mk₀_comp_mk₀, Ext.comp_assoc_of_third_deg_zero]
        _ = x • (z.comp (Ext.mk₀ invMap) (add_zero i)) := by rw [← Ext.smul_eq_comp_mk₀]
        _ = 0 := Ext.smul_eq_zero_of_mem_annihilator_left hx_ann _
    let eCok := localCohomology.principalOneEquivCokerAwayOfIsNoetherianRing x M
    refine ⟨localCohomology.support_obj_subset_zeroLocus (Ideal.span ({x} : Set A)) 1 M, fun i ↦ ?_⟩
    have : Subsingleton (Ext (ModuleCat.of A (A ⧸ Ideal.span ({x} : Set A))) Mx i) :=
      hExt_Mx_sub i
    have hfinCok : Module.Finite A
        ((linearExtFunctorObj (R := A)
          (ModuleCat.of A (A ⧸ Ideal.span ({x} : Set A))) i).obj Cok) :=
      finite_of_exact
        (ext_covariant_exact₃ (ModuleCat.of A (A ⧸ Ideal.span ({x} : Set A))) hS i)
        inferInstance inferInstance
    let eExt := ((linearExtFunctorObj (R := A)
      (ModuleCat.of A (A ⧸ Ideal.span ({x} : Set A))) i).mapIso eCok.toModuleIso.symm).toLinearEquiv
    exact Module.Finite.equiv eExt
  · have : Subsingleton ((localCohomology (Ideal.span ({x} : Set A)) (k + 2)).obj M) :=
      ModuleCat.isZero_iff_subsingleton.mp
        (localCohomology.isZero_principal_add_two_of_isNoetherianRing x k M)
    exact isCofinite_of_finite (Ideal.span ({x} : Set A)) _
      (localCohomology.support_obj_subset_zeroLocus _ (k + 2) M)

/-- **Corollary 2.10 (`main.tex:222-229`)**:
Let `fa` and `fb` be ideals of a Noetherian ring `A` such that `A ⧸ (fa ⊔ fb)` is Artinian. If
`fa` is a principal ideal and `M` is a finite `A`-module, then `H^i_fb(H^j_fa(M))` is Artinian
for all `i, j : ℕ`. -/
theorem isArtinian_localCohomology_localCohomology_of_isPrincipal [IsNoetherianRing A]
    {fa fb : Ideal A} (hart : IsArtinianRing (A ⧸ (fa ⊔ fb))) [fa.IsPrincipal]
    (M : ModuleCat.{u} A) [Module.Finite A M] (i j : ℕ) :
    IsArtinian A ((localCohomology fb i).obj ((localCohomology fa j).obj M)) :=
  isArtinian_localCohomology_of_isCofinite hart (isCofinite_localCohomology_of_isPrincipal M j) i

end ArtinianLocalCohomologyFromCofinite

section TorsionAndDibaeiYassemi

variable {A : Type u} [CommRing A]

/-- **Lemma 2.13 (`\label{L:cofart}`, `main.tex:298-307`)**:
Let `fa` and `fb` be ideals of a Noetherian ring `A` such that `A ⧸ (fa ⊔ fb)` is Artinian. If
`M` is an `A`-module with `Supp_A(M) ⊆ V(fa)` and `(0 :_M fa)` (`Submodule.torsionBySet A M fa`)
is finitely generated, then `Γ_fb(M)` (`fb.powerTorsion M`) is `fa`-cofinite Artinian. -/
theorem cofiniteArtinianClass_powerTorsion_of_finite_torsionBySet [IsNoetherianRing A]
    {fa fb : Ideal A} (hart : IsArtinianRing (A ⧸ (fa ⊔ fb))) {M : ModuleCat.{u} A}
    (hsupp : Module.support A M ⊆ PrimeSpectrum.zeroLocus (fa : Set A))
    (htors : Module.Finite A (Submodule.torsionBySet A M fa)) :
    cofiniteArtinianClass fa (ModuleCat.of A (fb.powerTorsion M)) := by
  rw [cofiniteArtinianClass_iff_support_and_isFiniteLength_torsionBySet]
  have hsupp_pt : Module.support A (ModuleCat.of A (fb.powerTorsion M)) ⊆
      PrimeSpectrum.zeroLocus (fa : Set A) :=
    (Module.support_subset_of_injective (fb.powerTorsion M).subtype
      (fb.powerTorsion M).injective_subtype).trans hsupp
  refine ⟨hsupp_pt, ?_⟩
  let W := Submodule.torsionBySet A (fb.powerTorsion M) fa
  have : IsNoetherian A (Submodule.torsionBySet A M fa) :=
    isNoetherian_of_isNoetherianRing_of_finite A _
  have hNoeth_W : IsNoetherian A W :=
    isNoetherian_of_injective (torsionBySetLinearMap le_rfl (fb.powerTorsion M).subtype)
      (torsionBySetLinearMap_injective le_rfl (fb.powerTorsion M).injective_subtype)
  have hpt_W : (fa ⊔ fb).powerTorsion W = ⊤ := by
    rw [powerTorsion_sup, eq_top_iff]
    refine le_inf ?_ ?_
    · intro w _
      rw [Ideal.mem_powerTorsion_iff]
      refine ⟨1, fun a ha ↦ Subtype.ext ?_⟩
      rw [pow_one] at ha
      exact (Submodule.mem_torsionBySet_iff _ _).mp w.2 ⟨a, ha⟩
    · intro w _
      obtain ⟨k, hk⟩ := Ideal.mem_powerTorsion_iff.mp w.1.2
      rw [Ideal.mem_powerTorsion_iff]
      exact ⟨k, fun b hb ↦ Subtype.ext (Subtype.ext (hk b hb))⟩
  let T := Submodule.torsionBySet A W ((fa ⊔ fb : Ideal A) : Set A)
  have : Module.Finite A T := inferInstance
  have hArt_T : IsArtinian A T :=
    isArtinian_of_finite_of_quotient_artinian hart fun c hc t ↦
      Subtype.ext ((Submodule.mem_torsionBySet_iff _ _).mp t.2 ⟨c, hc⟩)
  have hArt_W : IsArtinian A W :=
    isArtinian_of_powerTorsion_of_torsionBySet (IsNoetherian.noetherian (fa ⊔ fb)) hpt_W hArt_T
  exact isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨hNoeth_W, hArt_W⟩

/-- `H^0_fb` version of **Lemma 2.13 (`\label{L:cofart}`, `main.tex:298-307`)**. -/
theorem cofiniteArtinianClass_localCohomology_zero_of_finite_torsionBySet [IsNoetherianRing A]
    {fa fb : Ideal A} (hart : IsArtinianRing (A ⧸ (fa ⊔ fb))) {M : ModuleCat.{u} A}
    (hsupp : Module.support A M ⊆ PrimeSpectrum.zeroLocus (fa : Set A))
    (htors : Module.Finite A (Submodule.torsionBySet A M fa)) :
    cofiniteArtinianClass fa ((localCohomology fb 0).obj M) :=
  prop_of_linearEquiv (cofiniteArtinianClass fa)
    (localCohomology.zeroObjLinearEquiv fb M).symm
    (cofiniteArtinianClass_powerTorsion_of_finite_torsionBySet hart hsupp htors)

/-- **Dibaei–Yassemi Theorem 6.3.9(b) (`\cite[Theorem 6.3.9 (b)]{DY1}`, `main.tex:315`)**:
Over a Noetherian ring `A`, if `Ext^n_A(A ⧸ fa, M)` and `Ext^{n+1-j}_A(A ⧸ fa, H^j_fa(M))` for all
`j < n` are finitely generated, then `Hom_A(A ⧸ fa, H^n_fa(M))` (equivalently
`Submodule.torsionBySet A ((localCohomology fa n).obj M) fa`) is finitely generated. -/
theorem finite_torsionBySet_localCohomology_of_finite_ext [IsNoetherianRing A] (fa : Ideal A) :
    ∀ (n : ℕ) (M : ModuleCat.{u} A),
      Module.Finite A (Ext (ModuleCat.of A (A ⧸ fa)) M n) →
      (∀ j < n, Module.Finite A
        (Ext (ModuleCat.of A (A ⧸ fa)) ((localCohomology fa j).obj M) (n + 1 - j))) →
      Module.Finite A (Submodule.torsionBySet A ((localCohomology fa n).obj M) fa) := by
  intro n
  induction n with
  | zero =>
    intro M hExt0 _
    have hM_tors : Module.Finite A (Submodule.torsionBySet A M fa) :=
      Module.Finite.equiv (extZeroQuotientEquivTorsionBySet fa M)
    have : IsNoetherian A (Submodule.torsionBySet A M fa) :=
      isNoetherian_of_isNoetherianRing_of_finite A _
    have : IsNoetherian A (Submodule.torsionBySet A (fa.powerTorsion M) fa) :=
      isNoetherian_of_injective (torsionBySetLinearMap le_rfl (fa.powerTorsion M).subtype)
        (torsionBySetLinearMap_injective le_rfl (fa.powerTorsion M).injective_subtype)
    have : Module.Finite A (Submodule.torsionBySet A (fa.powerTorsion M) fa) := inferInstance
    exact Module.Finite.equiv
      (torsionBySetLinearEquiv fa (localCohomology.zeroObjLinearEquiv fa M).symm)
  | succ n ih =>
    intro M hExt_sn hlt
    let P := fa.powerTorsion M
    let Mbar := ModuleCat.of A (M ⧸ P)
    have hSP := shortComplex_shortExact_of_function_exact
      P.injective_subtype P.mkQ_surjective (LinearMap.exact_subtype_mkQ P)
    have hExt_P_sn2 : Module.Finite A
        (Ext (ModuleCat.of A (A ⧸ fa)) (ModuleCat.of A P) (n + 2)) := by
      have hH0 : Module.Finite A
          ((linearExtFunctorObj (R := A) (ModuleCat.of A (A ⧸ fa)) (n + 2)).obj
            ((localCohomology fa 0).obj M)) := by
        simpa using hlt 0 (Nat.zero_lt_succ n)
      let isoP : (localCohomology fa 0).obj M ≅ ModuleCat.of A P :=
        (localCohomology.zeroObjLinearEquiv fa M).toModuleIso
      let eExt := ((linearExtFunctorObj (R := A) (ModuleCat.of A (A ⧸ fa)) (n + 2)).mapIso
        isoP).toLinearEquiv
      exact Module.Finite.equiv eExt
    have hExt_Mbar_sn : Module.Finite A (Ext (ModuleCat.of A (A ⧸ fa)) Mbar (n + 1)) :=
      finite_of_exact (ext_covariant_exact₃ (ModuleCat.of A (A ⧸ fa)) hSP (n + 1))
        hExt_sn hExt_P_sn2
    obtain ⟨E₀, _, _, ι, hE⟩ := TauCeti.exists_isInjectiveEnvelope.{u, u} A Mbar
    let E := ModuleCat.of A E₀
    let Q := ModuleCat.of A (E₀ ⧸ LinearMap.range ι)
    have hSE := shortComplex_shortExact_of_function_exact
      hE.injective (LinearMap.range ι).mkQ_surjective (LinearMap.exact_map_mkQ_range ι)
    have : Module.Injective A E₀ := hE.moduleInjective
    have : CategoryTheory.Injective E := Module.injective_object_of_injective_module A E₀
    have hpt_Mbar : fa.powerTorsion Mbar = ⊥ := by
      change fa.powerTorsion (M ⧸ fa.powerTorsion M) = ⊥
      rw [Ideal.powerTorsion_eq_primaryComponent (I := fa) (M := M),
        Ideal.powerTorsion_eq_primaryComponent]
      exact Ideal.primaryComponent_quotient_primaryComponent (IsNoetherian.noetherian fa)
    have hpt_E : fa.powerTorsion E₀ = ⊥ := by
      have hdisj : LinearMap.range ι ⊓ fa.powerTorsion E₀ = ⊥ := by
        rw [Submodule.eq_bot_iff]
        rintro z ⟨⟨w, rfl⟩, hz_pt⟩
        have hw_pt : w ∈ fa.powerTorsion Mbar := by
          obtain ⟨k, hk⟩ := Ideal.mem_powerTorsion_iff.mp hz_pt
          rw [Ideal.mem_powerTorsion_iff]
          refine ⟨k, fun a ha ↦ hE.injective ?_⟩
          rw [map_smul, map_zero]
          exact hk a ha
        rw [hpt_Mbar, Submodule.mem_bot] at hw_pt
        rw [hw_pt, map_zero]
      exact TauCeti.isEssential_iff.mp hE.isEssential_range _ hdisj
    have hE_zero_lc : ∀ k : ℕ, IsZero ((localCohomology fa k).obj E) := by
      intro k
      cases k with
      | zero =>
        rw [ModuleCat.isZero_iff_subsingleton]
        have : Subsingleton (fa.powerTorsion E₀) := hpt_E ▸ inferInstance
        exact (localCohomology.zeroObjLinearEquiv fa E).toEquiv.subsingleton
      | succ m => exact localCohomology.isZero_succ_of_injective fa m E
    have hiso_δ : ∀ k : ℕ, IsIso (localCohomology.δ fa hSE k) := by
      intro k
      have : Mono (localCohomology.δ fa hSE k) :=
        (localCohomology.exact_map_g_δ fa hSE k).mono_g ((hE_zero_lc k).eq_of_src _ _)
      have : Epi (localCohomology.δ fa hSE k) :=
        (localCohomology.exact_δ_map_f fa hSE k).epi_f ((hE_zero_lc (k + 1)).eq_of_tgt _ _)
      exact isIso_of_mono_of_epi (localCohomology.δ fa hSE k)
    let isoQ : ∀ k : ℕ, (localCohomology fa k).obj Q ≅ (localCohomology fa (k + 1)).obj M :=
      fun k ↦
        have := hiso_δ k
        asIso (localCohomology.δ fa hSE k) ≪≫
          (localCohomology.quotientPowerTorsionIsoSucc fa M k).symm
    have hExt_E_n : Subsingleton (Ext (ModuleCat.of A (A ⧸ fa)) E n) := by
      cases n with
      | zero =>
        have htorsE_bot : Submodule.torsionBySet A E₀ fa = ⊥ :=
          eq_bot_iff.mpr ((Ideal.torsionBySet_le_powerTorsion fa E₀).trans hpt_E.le)
        have : Subsingleton (Submodule.torsionBySet A E₀ fa) := htorsE_bot ▸ inferInstance
        exact (extZeroQuotientEquivTorsionBySet fa E).toEquiv.subsingleton
      | succ m => exact Ext.subsingleton_of_injective (ModuleCat.of A (A ⧸ fa)) E m
    have hExt_Q_n : Module.Finite A (Ext (ModuleCat.of A (A ⧸ fa)) Q n) :=
      finite_of_exact (ext_covariant_exact₃ (ModuleCat.of A (A ⧸ fa)) hSE n)
        inferInstance hExt_Mbar_sn
    have hlt_Q : ∀ k < n, Module.Finite A
        (Ext (ModuleCat.of A (A ⧸ fa)) ((localCohomology fa k).obj Q) (n + 1 - k)) := by
      intro k hk
      have h1 : Module.Finite A
          ((linearExtFunctorObj (R := A) (ModuleCat.of A (A ⧸ fa)) (n + 1 - k)).obj
            ((localCohomology fa (k + 1)).obj M)) := by
        have hlt_k := hlt (k + 1) (Nat.add_lt_add_right hk 1)
        have hsub_eq : n + 1 + 1 - (k + 1) = n + 1 - k := by omega
        rw [hsub_eq] at hlt_k
        exact hlt_k
      let eExt := ((linearExtFunctorObj (R := A) (ModuleCat.of A (A ⧸ fa)) (n + 1 - k)).mapIso
        (isoQ k).symm).toLinearEquiv
      exact Module.Finite.equiv eExt
    have : Module.Finite A (Submodule.torsionBySet A ((localCohomology fa n).obj Q) fa) :=
      ih Q hExt_Q_n hlt_Q
    exact Module.Finite.equiv (torsionBySetLinearEquiv fa (isoQ n).toLinearEquiv)

/-- **Corollary 2.14 (`\label{C:cofart4}`, `main.tex:308-317`)**:
Let `fa` and `fb` be ideals of a Noetherian ring `A` such that `A ⧸ (fa ⊔ fb)` is Artinian. If
`M` is an `A`-module such that `Ext^n_A(A ⧸ fa, M)` and `Ext^{n+1-j}_A(A ⧸ fa, H^j_fa(M))` for all
`j < n` are finitely generated, then `H^0_fb(H^n_fa(M))` is `fa`-cofinite Artinian. -/
theorem cofiniteArtinianClass_localCohomology_zero_localCohomology_of_finite_ext
    [IsNoetherianRing A] {fa fb : Ideal A} (hart : IsArtinianRing (A ⧸ (fa ⊔ fb)))
    {M : ModuleCat.{u} A} {n : ℕ}
    (hExt_n : Module.Finite A (Ext (ModuleCat.of A (A ⧸ fa)) M n))
    (hExt_lt : ∀ j < n, Module.Finite A
      (Ext (ModuleCat.of A (A ⧸ fa)) ((localCohomology fa j).obj M) (n + 1 - j))) :
    cofiniteArtinianClass fa ((localCohomology fb 0).obj ((localCohomology fa n).obj M)) :=
  cofiniteArtinianClass_localCohomology_zero_of_finite_torsionBySet hart
    (localCohomology.support_obj_subset_zeroLocus fa n M)
    (finite_torsionBySet_localCohomology_of_finite_ext fa n M hExt_n hExt_lt)

/-- **Corollary 2.15 (`\label{C:cofart2}`, `main.tex:318-323`)**:
Let `fa` and `fb` be ideals of a Noetherian ring `A` such that `A ⧸ (fa ⊔ fb)` is Artinian. If
`M` is a finite `A`-module such that `H^i_fa(M)` is `fa`-cofinite for all `i < n`, then
`H^0_fb(H^i_fa(M))` is `fa`-cofinite Artinian for all `i ≤ n`. -/
theorem cofiniteArtinianClass_localCohomology_zero_localCohomology_of_isCofinite_lt
    [IsNoetherianRing A] {fa fb : Ideal A} (hart : IsArtinianRing (A ⧸ (fa ⊔ fb)))
    (M : ModuleCat.{u} A) [Module.Finite A M] {n : ℕ}
    (hcof : ∀ i < n, IsCofinite fa ((localCohomology fa i).obj M)) :
    ∀ i ≤ n,
      cofiniteArtinianClass fa ((localCohomology fb 0).obj ((localCohomology fa i).obj M)) :=
  fun i hi ↦ cofiniteArtinianClass_localCohomology_zero_localCohomology_of_finite_ext hart
    inferInstance fun j hj ↦ (hcof j (lt_of_lt_of_le hj hi)).2 (i + 1 - j)

end TorsionAndDibaeiYassemi

end Papers.arxiv_0809_3814
