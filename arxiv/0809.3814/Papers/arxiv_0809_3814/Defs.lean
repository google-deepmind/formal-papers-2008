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

public import PaperLib.RingTheory.Depth.LocalCohomology
public import PaperLib.RingTheory.KrullDimension.ModuleSupport
public import PaperLib.RingTheory.LocalCohomology.CechComparison
public import PaperLib.RingTheory.LocalCohomology.FlatBaseChange
public import PaperLib.RingTheory.LocalCohomology.Principal
public import PaperLib.RingTheory.LocalCohomology.RightDerived
public import PaperLib.RingTheory.Noetherian.SerreSubcategory
public import PaperLib.RingTheory.Support.GabrielTakahashi
public import Mathlib.Algebra.Category.ModuleCat.Ext.Finite
public import Mathlib.CategoryTheory.Abelian.SerreClass.Basic
public import Mathlib.RingTheory.KrullDimension.Basic
public import TauCeti.RingTheory.KrullDimension.Quotient

/-!
# Definitions, Serre Subcategories, Cofiniteness, and Kernel–Cokernel Lemmas

This module formalizes the foundational definitions of Section 1 (`main.tex:91-108`) and
the Serre-subcategory kernel–cokernel shifting lemmas of Section 2 (`main.tex:101-108`,
`main.tex:350-399`, Lemma 2.17 `\label{L:artkercok}`, and Melkersson's Lemma 3.1) for
Aghapournahr and Melkersson, *Artinianness of local cohomology modules* (`arXiv:0809.3814`),
all proved under standard Lean axioms:

- **Serre subcategories (`main.tex:101-103`)**: represented by canonical
  `S : CategoryTheory.ObjectProperty (ModuleCat.{u} A)` equipped with `[S.IsSerreClass]`.
  Artinian modules form a Serre subcategory via `ModuleCat.isArtinianProperty A`
  (`main.tex:102`), finite-length modules via `ModuleCat.isFiniteLength A` (`main.tex:195`),
  and modules with finite support via `finiteSupportClass A` (`main.tex:191-196`).
- **Ideal-cofinite modules (`main.tex:105-107`)**: `IsCofinite fa M` and
  `cofiniteArtinianClass fa` (`main.tex:191-195`).
- **Ideal quotient objects, cohomological dimension, support dimension, and arithmetic rank**:
  `modIdealQuotObj`, `localCohomologyQuotObj`, `HasCohomologicalDimension`,
  `cohomologicalDimension`, `Module.supportDim`, `HasArithmeticRankLE`, and `arithmeticRank`.
- **Melkersson's Lemma 3.1 (`\cite[Lemma 3.1]{Mel}`, `main.tex:103, 133, 259, 292, 346`) and
  Lemma 2.17 (`\label{L:artkercok}`, `main.tex:350-399`)**: exactness and Serre-class transfer
  across kernels and cokernels of induced maps on local cohomology `localCohomology fc j`.
-/

@[expose] public section

noncomputable section

universe u

namespace Papers.arxiv_0809_3814

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

section SerreSubcategories

variable {A : Type u} [CommRing A]

/-- For an `A`-linear map `f : M →ₗ[A] N`, `ModuleCat.ofHom f` is a monomorphism in
`ModuleCat.{u} A` when `f` is injective. -/
private lemma mono_ofHom_of_injective {M N : Type u} [AddCommGroup M] [Module A M]
    [AddCommGroup N] [Module A N] (f : M →ₗ[A] N) (hf : Function.Injective f) :
    Mono (ModuleCat.ofHom f) :=
  (ModuleCat.mono_iff_injective (ModuleCat.ofHom f)).mpr hf

/-- For an `A`-linear map `f : M →ₗ[A] N`, `ModuleCat.ofHom f` is an epimorphism in
`ModuleCat.{u} A` when `f` is surjective. -/
private lemma epi_ofHom_of_surjective {M N : Type u} [AddCommGroup M] [Module A M]
    [AddCommGroup N] [Module A N] (f : M →ₗ[A] N) (hf : Function.Surjective f) :
    Epi (ModuleCat.ofHom f) :=
  (ModuleCat.epi_iff_surjective (ModuleCat.ofHom f)).mpr hf

/-- Any exact 3-term sequence of `A`-linear maps `f : M₁ →ₗ[A] M₂` and `g : M₂ →ₗ[A] M₃`
assembles into an exact `ShortComplex` in `ModuleCat.{u} A`. -/
theorem shortComplex_exact_of_function_exact {M₁ M₂ M₃ : Type u}
    [AddCommGroup M₁] [Module A M₁] [AddCommGroup M₂] [Module A M₂]
    [AddCommGroup M₃] [Module A M₃] {f : M₁ →ₗ[A] M₂} {g : M₂ →ₗ[A] M₃}
    (hfg : Function.Exact f g) :
    (ShortComplex.mk (ModuleCat.ofHom f) (ModuleCat.ofHom g) (by
      ext x
      exact (hfg (f x)).mpr ⟨x, rfl⟩)).Exact := by
  rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
  exact hfg

/-- Any short exact sequence of `A`-linear maps `0 → M₁ →f M₂ →g M₃ → 0` assembles into a
`ShortExact` short complex in `ModuleCat.{u} A`. -/
theorem shortComplex_shortExact_of_function_exact {M₁ M₂ M₃ : Type u}
    [AddCommGroup M₁] [Module A M₁] [AddCommGroup M₂] [Module A M₂]
    [AddCommGroup M₃] [Module A M₃] {f : M₁ →ₗ[A] M₂} {g : M₂ →ₗ[A] M₃}
    (hf : Function.Injective f) (hg : Function.Surjective g) (hfg : Function.Exact f g) :
    (ShortComplex.mk (ModuleCat.ofHom f) (ModuleCat.ofHom g) (by
      ext x
      exact (hfg (f x)).mpr ⟨x, rfl⟩)).ShortExact := by
  have : Mono (ModuleCat.ofHom f) := mono_ofHom_of_injective f hf
  have : Epi (ModuleCat.ofHom g) := epi_ofHom_of_surjective g hg
  exact { exact := shortComplex_exact_of_function_exact hfg }

/-- Membership in a Serre class `S` of `ModuleCat.{u} A` is preserved under `A`-linear
equivalences. -/
theorem prop_of_linearEquiv (S : ObjectProperty (ModuleCat.{u} A))
    [S.IsClosedUnderIsomorphisms] {M N : Type u} [AddCommGroup M] [Module A M]
    [AddCommGroup N] [Module A N] (e : M ≃ₗ[A] N) (hM : S (ModuleCat.of A M)) :
    S (ModuleCat.of A N) :=
  S.prop_of_iso e.toModuleIso hM

/-- Membership in a Serre class `S` of `ModuleCat.{u} A` is invariant under `A`-linear
equivalences. -/
theorem prop_iff_of_linearEquiv (S : ObjectProperty (ModuleCat.{u} A))
    [S.IsClosedUnderIsomorphisms] {M N : Type u} [AddCommGroup M] [Module A M]
    [AddCommGroup N] [Module A N] (e : M ≃ₗ[A] N) :
    S (ModuleCat.of A M) ↔ S (ModuleCat.of A N) :=
  ⟨prop_of_linearEquiv S e, prop_of_linearEquiv S e.symm⟩

/-- Every subsingleton `A`-module belongs to any zero-containing isomorphism-closed class `S`
of `ModuleCat.{u} A`. -/
theorem prop_of_subsingleton (S : ObjectProperty (ModuleCat.{u} A))
    [S.ContainsZero] [S.IsClosedUnderIsomorphisms] (M : Type u) [AddCommGroup M] [Module A M]
    [Subsingleton M] : S (ModuleCat.of A M) :=
  S.prop_of_isZero (ModuleCat.isZero_of_subsingleton (ModuleCat.of A M))

/-- In a class `S` closed under subobjects, the domain of an injective `A`-linear map into a
member of `S` belongs to `S`. -/
theorem prop_of_injective (S : ObjectProperty (ModuleCat.{u} A))
    [S.IsClosedUnderSubobjects] {M N : Type u} [AddCommGroup M] [Module A M]
    [AddCommGroup N] [Module A N] {f : M →ₗ[A] N} (hf : Function.Injective f)
    (hN : S (ModuleCat.of A N)) : S (ModuleCat.of A M) := by
  have : Mono (ModuleCat.ofHom f) := mono_ofHom_of_injective f hf
  exact S.prop_of_mono (ModuleCat.ofHom f) hN

/-- In a class `S` closed under quotients, the codomain of a surjective `A`-linear map out of a
member of `S` belongs to `S`. -/
theorem prop_of_surjective (S : ObjectProperty (ModuleCat.{u} A))
    [S.IsClosedUnderQuotients] {M N : Type u} [AddCommGroup M] [Module A M]
    [AddCommGroup N] [Module A N] {f : M →ₗ[A] N} (hf : Function.Surjective f)
    (hM : S (ModuleCat.of A M)) : S (ModuleCat.of A N) := by
  have : Epi (ModuleCat.ofHom f) := epi_ofHom_of_surjective f hf
  exact S.prop_of_epi (ModuleCat.ofHom f) hM

/-- In a Serre class `S` of `ModuleCat.{u} A`, if `f : M₁ →ₗ[A] M₂` and `g : M₂ →ₗ[A] M₃`
form an exact sequence and both `M₁` and `M₃` belong to `S`, then `M₂` belongs to `S`. -/
theorem prop_of_exact (S : ObjectProperty (ModuleCat.{u} A)) [S.IsSerreClass]
    {M₁ M₂ M₃ : Type u} [AddCommGroup M₁] [Module A M₁] [AddCommGroup M₂] [Module A M₂]
    [AddCommGroup M₃] [Module A M₃] {f : M₁ →ₗ[A] M₂} {g : M₂ →ₗ[A] M₃}
    (hfg : Function.Exact f g) (h₁ : S (ModuleCat.of A M₁)) (h₃ : S (ModuleCat.of A M₃)) :
    S (ModuleCat.of A M₂) :=
  S.prop_X₂_of_exact (shortComplex_exact_of_function_exact hfg) h₁ h₃

/-- In a Serre class `S` of `ModuleCat.{u} A`, for any submodule `N ≤ M`, `M` belongs to `S`
if and only if both `N` and `M ⧸ N` belong to `S`. -/
theorem prop_iff_submodule_and_quotient (S : ObjectProperty (ModuleCat.{u} A)) [S.IsSerreClass]
    {M : Type u} [AddCommGroup M] [Module A M] (N : Submodule A M) :
    S (ModuleCat.of A M) ↔ S (ModuleCat.of A N) ∧ S (ModuleCat.of A (M ⧸ N)) :=
  S.prop_iff_of_shortExact (shortComplex_shortExact_of_function_exact
    N.injective_subtype N.mkQ_surjective (LinearMap.exact_subtype_mkQ N))

/-- A Serre class `S` of `ModuleCat.{u} A` is closed under finite direct products `Fin r → M`. -/
theorem prop_pi_fin (S : ObjectProperty (ModuleCat.{u} A)) [S.IsSerreClass]
    {M : Type u} [AddCommGroup M] [Module A M] (hM : S (ModuleCat.of A M)) :
    ∀ r : ℕ, S (ModuleCat.of A (Fin r → M))
  | 0 => prop_of_subsingleton S (Fin 0 → M)
  | r + 1 => by
    let f : M →ₗ[A] (Fin (r + 1) → M) :=
      { toFun := fun m ↦ Fin.cons m 0
        map_add' := fun _ _ ↦ by
          ext i
          exact Fin.cases (by simp) (fun _ ↦ by simp) i
        map_smul' := fun _ _ ↦ by
          ext i
          exact Fin.cases (by simp) (fun _ ↦ by simp) i }
    let g : (Fin (r + 1) → M) →ₗ[A] (Fin r → M) :=
      { toFun := Fin.tail, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    have hfg : Function.Exact f g := fun v ↦
      ⟨fun hv ↦ ⟨v 0, by
        ext i
        refine Fin.cases (by simp [f]) (fun j ↦ ?_) i
        change (0 : M) = v j.succ
        exact (congrFun hv j).symm⟩,
       fun ⟨m, hm⟩ ↦ by
         subst hm
         ext j
         rfl⟩
    exact prop_of_exact S hfg hM (prop_pi_fin S hM r)

/-- **Section 1 (`main.tex:101-102`)**: Artinian `A`-modules form a Serre subcategory of
`ModuleCat.{u} A` (`ModuleCat.isArtinianProperty A`). -/
theorem isSerreClass_isArtinianProperty :
    (ModuleCat.isArtinianProperty A : ObjectProperty (ModuleCat.{u} A)).IsSerreClass :=
  ModuleCat.instIsSerreClassIsArtinianProperty A

/-- Scoped `IsSerreClass` instance on `ModuleCat.isFiniteLength A` (`main.tex:195`). -/
scoped instance instIsSerreClassFiniteLength :
    (ModuleCat.isFiniteLength A : ObjectProperty (ModuleCat.{u} A)).IsSerreClass :=
  ModuleCat.isSerreClass_isFiniteLength A

variable (A) in
/-- The object property on `ModuleCat.{u} A` cutting out modules with finite support
(`main.tex:191-196`). -/
def finiteSupportClass : ObjectProperty (ModuleCat.{u} A) :=
  fun M ↦ (Module.support A M).Finite

theorem finiteSupportClass_def (M : ModuleCat.{u} A) :
    finiteSupportClass A M = (Module.support A M).Finite := by rfl

@[simp]
theorem finiteSupportClass_iff (M : ModuleCat.{u} A) :
    finiteSupportClass A M ↔ (Module.support A M).Finite := Iff.rfl

/-- Every Artinian `A`-module over a commutative Noetherian ring `A` has finite support, hence
belongs to `finiteSupportClass A`. -/
theorem finiteSupportClass_of_isArtinian [IsNoetherianRing A] (M : ModuleCat.{u} A)
    [IsArtinian A M] : finiteSupportClass A M := by
  rw [finiteSupportClass_iff]
  have hfin : (associatedPrimes A M).Finite := Module.finite_associatedPrimes_of_isArtinian A M
  rw [Module.support_eq_biUnion_zeroLocus_associatedPrimes]
  refine hfin.biUnion fun p hp ↦ ?_
  obtain ⟨hp_prime, x, hpx⟩ := hp
  let I : Ideal A := (⊥ : Submodule A M).colon {x}
  let ι : A ⧸ I →ₗ[A] M := I.liftQ (LinearMap.toSpanSingleton A M x) fun r hr ↦ by
    simpa [I, Submodule.mem_colon_singleton] using hr
  have hι_inj : Function.Injective ι := LinearMap.ker_eq_bot.mp <|
    Submodule.ker_liftQ_eq_bot I _ _ fun r hr ↦ by
      simpa [I, Submodule.mem_colon_singleton] using hr
  have : IsArtinian A (A ⧸ I) := isArtinian_of_injective ι hι_inj
  have : IsArtinianRing (A ⧸ I) := isArtinian_of_tower A this
  have hIp : I ≤ p := hpx ▸ Ideal.le_radical
  have : IsArtinian A (A ⧸ p) :=
    isArtinian_of_surjective (A ⧸ I) (Submodule.factor hIp) (Submodule.factor_surjective hIp)
  have : IsArtinianRing (A ⧸ p) := isArtinian_of_tower A this
  have : p.IsPrime := hp_prime
  have hp_max : p.IsMaximal := Ideal.Quotient.maximal_of_isField p
    (IsArtinianRing.isField_of_isDomain (A ⧸ p))
  refine (Set.finite_singleton (⟨p, hp_prime⟩ : PrimeSpectrum A)).subset fun q hq ↦ ?_
  exact Set.mem_singleton_iff.mpr (PrimeSpectrum.ext (hp_max.eq_of_le q.isPrime.ne_top hq).symm)

scoped instance instContainsZeroFiniteSupportClass : (finiteSupportClass A).ContainsZero where
  exists_zero := ⟨ModuleCat.of A PUnit,
    ModuleCat.isZero_of_subsingleton (ModuleCat.of A PUnit), by
      rw [finiteSupportClass_iff]
      convert Set.finite_empty
      rw [Set.eq_empty_iff_forall_notMem]
      intro p hp
      rw [Module.mem_support_iff] at hp
      have : Subsingleton (LocalizedModule p.asIdeal.primeCompl (ModuleCat.of A PUnit)) :=
        LocalizedModule.subsingleton_iff.mpr fun _ ↦
          ⟨1, p.asIdeal.primeCompl.one_mem, Subsingleton.elim _ _⟩
      exact false_of_nontrivial_of_subsingleton
        (LocalizedModule p.asIdeal.primeCompl (ModuleCat.of A PUnit))⟩

scoped instance instIsClosedUnderIsomorphismsFiniteSupportClass :
    (finiteSupportClass A).IsClosedUnderIsomorphisms where
  of_iso e hM := by
    rw [finiteSupportClass_iff] at hM ⊢
    rwa [← e.toLinearEquiv.support_eq]

scoped instance instIsClosedUnderSubobjectsFiniteSupportClass :
    (finiteSupportClass A).IsClosedUnderSubobjects where
  prop_of_mono {M N} f _ hN := by
    rw [finiteSupportClass_iff] at hN ⊢
    exact hN.subset (Module.support_subset_of_injective f.hom
      ((ModuleCat.mono_iff_injective f).mp ‹_›))

scoped instance instIsClosedUnderQuotientsFiniteSupportClass :
    (finiteSupportClass A).IsClosedUnderQuotients where
  prop_of_epi {M N} f _ hM := by
    rw [finiteSupportClass_iff] at hM ⊢
    exact hM.subset (Module.support_subset_of_surjective f.hom
      ((ModuleCat.epi_iff_surjective f).mp ‹_›))

scoped instance instIsClosedUnderExtensionsFiniteSupportClass :
    (finiteSupportClass A).IsClosedUnderExtensions where
  prop_X₂_of_shortExact {S} hS h₁ h₃ := by
    rw [finiteSupportClass_iff] at h₁ h₃ ⊢
    have hfg : Function.Exact S.f.hom S.g.hom :=
      (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).mp hS.exact
    exact (h₁.union h₃).subset (Module.support_subset_union_of_exact hfg)

/-- **Section 2 (`main.tex:191-196`)**: The class `finiteSupportClass A` of `A`-modules with
finite support is a Serre subcategory of `ModuleCat.{u} A`. -/
scoped instance instIsSerreClassFiniteSupportClass : (finiteSupportClass A).IsSerreClass where

end SerreSubcategories

section CofiniteAndInvariants

variable {A : Type u} [CommRing A]

/-- For an ideal `fb` of `A` and an `A`-module `M : ModuleCat.{u} A`, `modIdealQuotObj fb M` is
the quotient `A`-module `M / fb M = M ⧸ (fb • ⊤)` (`main.tex:118`). -/
abbrev modIdealQuotObj (fb : Ideal A) (M : ModuleCat.{u} A) : ModuleCat.{u} A :=
  ModuleCat.of A (M ⧸ (fb • (⊤ : Submodule A M)))

theorem modIdealQuotObj_def (fb : Ideal A) (M : ModuleCat.{u} A) :
    modIdealQuotObj fb M = ModuleCat.of A (M ⧸ (fb • (⊤ : Submodule A M))) := by rfl

/-- The canonical projection `M ⟶ modIdealQuotObj fb M` onto `M / fb M`. -/
def modIdealQuotMk (fb : Ideal A) (M : ModuleCat.{u} A) : M ⟶ modIdealQuotObj fb M :=
  ModuleCat.ofHom (fb • (⊤ : Submodule A M)).mkQ

@[scoped simp]
theorem modIdealQuotMk_apply (fb : Ideal A) (M : ModuleCat.{u} A) (m : M) :
    (modIdealQuotMk fb M).hom m = Submodule.Quotient.mk m := by rfl

theorem modIdealQuotMk_surjective (fb : Ideal A) (M : ModuleCat.{u} A) :
    Function.Surjective (modIdealQuotMk fb M).hom :=
  Submodule.Quotient.mk_surjective _

/-- Every element of `modIdealQuotObj fb M = M / fb M` is annihilated by `fb`, hence lies in
`fb.powerTorsion`. -/
@[scoped simp]
theorem powerTorsion_modIdealQuotObj (fb : Ideal A) (M : ModuleCat.{u} A) :
    fb.powerTorsion (modIdealQuotObj fb M) = ⊤ := by
  rw [Submodule.eq_top_iff']
  intro z
  obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective (fb • (⊤ : Submodule A M)) z
  rw [Ideal.mem_powerTorsion_iff]
  refine ⟨1, fun b hb ↦ ?_⟩
  rw [pow_one] at hb
  change Submodule.Quotient.mk (b • m) = (0 : M ⧸ (fb • (⊤ : Submodule A M)))
  rw [Submodule.Quotient.mk_eq_zero]
  exact Submodule.smul_mem_smul hb Submodule.mem_top

/-- The quotient `H^n_fa(M) / fb H^n_fa(M)` of the `n`-th local cohomology module
(`main.tex:118`). -/
abbrev localCohomologyQuotObj (fa fb : Ideal A) (n : ℕ) (M : ModuleCat.{u} A) : ModuleCat.{u} A :=
  modIdealQuotObj fb ((localCohomology fa n).obj M)

/-- **Definition (`main.tex:105-106`)**: An `A`-module `M` is called `fa`-cofinite (Hartshorne
`\cite{Ha}`) if `Supp_A(M) ⊆ V(fa)` and `Ext^i_A(A / fa, M)` is finitely generated for all
`i : ℕ`. -/
def IsCofinite (fa : Ideal A) (M : ModuleCat.{u} A) : Prop :=
  Module.support A M ⊆ PrimeSpectrum.zeroLocus (fa : Set A) ∧
    ∀ i : ℕ, Module.Finite A (Ext (ModuleCat.of A (A ⧸ fa)) M i)

theorem isCofinite_def (fa : Ideal A) (M : ModuleCat.{u} A) :
    IsCofinite fa M =
      (Module.support A M ⊆ PrimeSpectrum.zeroLocus (fa : Set A) ∧
        ∀ i : ℕ, Module.Finite A (Ext (ModuleCat.of A (A ⧸ fa)) M i)) := by rfl

@[simp]
theorem isCofinite_iff (fa : Ideal A) (M : ModuleCat.{u} A) :
    IsCofinite fa M ↔
      Module.support A M ⊆ PrimeSpectrum.zeroLocus (fa : Set A) ∧
        ∀ i : ℕ, Module.Finite A (Ext (ModuleCat.of A (A ⧸ fa)) M i) := Iff.rfl

/-- Every `A`-linear equivalence preserves `IsCofinite fa`. -/
theorem IsCofinite.of_linearEquiv {fa : Ideal A} {M N : Type u} [AddCommGroup M] [Module A M]
    [AddCommGroup N] [Module A N] (e : M ≃ₗ[A] N) (hM : IsCofinite fa (ModuleCat.of A M)) :
    IsCofinite fa (ModuleCat.of A N) := by
  rw [isCofinite_iff] at hM ⊢
  refine ⟨by rw [← e.support_eq]; exact hM.1, fun i ↦ ?_⟩
  have := hM.2 i
  let iso : ModuleCat.of A M ≅ ModuleCat.of A N := e.toModuleIso
  let eExt : Ext (ModuleCat.of A (A ⧸ fa)) (ModuleCat.of A M) i ≃ₗ[A]
      Ext (ModuleCat.of A (A ⧸ fa)) (ModuleCat.of A N) i :=
    ((linearExtFunctorObj (R := A) (ModuleCat.of A (A ⧸ fa)) i).mapIso iso).toLinearEquiv
  exact Module.Finite.equiv eExt

/-- Over a Noetherian ring `A`, every finitely generated module `M` with `Supp_A(M) ⊆ V(fa)` is
`fa`-cofinite. -/
theorem isCofinite_of_finite [IsNoetherianRing A] (fa : Ideal A) (M : ModuleCat.{u} A)
    [Module.Finite A M] (hsupp : Module.support A M ⊆ PrimeSpectrum.zeroLocus (fa : Set A)) :
    IsCofinite fa M :=
  ⟨hsupp, fun _ ↦ inferInstance⟩

/-- Over a Noetherian ring `A`, for any finitely generated module `M`, the `0`-th local cohomology
module `H^0_fa(M)` is finitely generated and supported in `V(fa)`, hence `fa`-cofinite. -/
scoped instance instModuleFiniteLocalCohomologyZero [IsNoetherianRing A] (fa : Ideal A)
    (M : ModuleCat.{u} A) [Module.Finite A M] :
    Module.Finite A ((localCohomology fa 0).obj M) := by
  have : IsNoetherian A (fa.powerTorsion M) := inferInstance
  have : Module.Finite A (fa.powerTorsion M) := inferInstance
  exact Module.Finite.equiv (localCohomology.zeroObjLinearEquiv fa M).symm

theorem isCofinite_localCohomology_zero [IsNoetherianRing A] (fa : Ideal A)
    (M : ModuleCat.{u} A) [Module.Finite A M] :
    IsCofinite fa ((localCohomology fa 0).obj M) :=
  isCofinite_of_finite fa ((localCohomology fa 0).obj M)
    (localCohomology.support_obj_subset_zeroLocus fa 0 M)

/-- The object property on `ModuleCat.{u} A` cutting out `fa`-cofinite Artinian `A`-modules
(`main.tex:191-195`). -/
def cofiniteArtinianClass (fa : Ideal A) : ObjectProperty (ModuleCat.{u} A) :=
  fun M ↦ IsCofinite fa M ∧ IsArtinian A M

theorem cofiniteArtinianClass_def (fa : Ideal A) (M : ModuleCat.{u} A) :
    cofiniteArtinianClass fa M = (IsCofinite fa M ∧ IsArtinian A M) := by rfl

@[simp]
theorem cofiniteArtinianClass_iff (fa : Ideal A) (M : ModuleCat.{u} A) :
    cofiniteArtinianClass fa M ↔ IsCofinite fa M ∧ IsArtinian A M := Iff.rfl

/-- Over a Noetherian ring `A`, every finite-length module supported in `V(fa)` belongs to
`cofiniteArtinianClass fa`. -/
theorem cofiniteArtinianClass_of_isFiniteLength [IsNoetherianRing A] (fa : Ideal A)
    (M : ModuleCat.{u} A) (hlen : IsFiniteLength A M)
    (hsupp : Module.support A M ⊆ PrimeSpectrum.zeroLocus (fa : Set A)) :
    cofiniteArtinianClass fa M := by
  rw [isFiniteLength_iff_isNoetherian_isArtinian] at hlen
  have := hlen.1
  have := hlen.2
  have : Module.Finite A M := inferInstance
  exact ⟨isCofinite_of_finite fa M hsupp, inferInstance⟩

/-- **Cohomological dimension (`main.tex:199, 207`)**: `HasCohomologicalDimension fa M c` holds
when `c` is the largest integer `i` such that `H^i_fa(M)` is nonzero (`Nontrivial`). -/
def HasCohomologicalDimension (fa : Ideal A) (M : ModuleCat.{u} A) (c : ℕ) : Prop :=
  Nontrivial ((localCohomology fa c).obj M) ∧
    ∀ i > c, Subsingleton ((localCohomology fa i).obj M)

theorem hasCohomologicalDimension_def (fa : Ideal A) (M : ModuleCat.{u} A) (c : ℕ) :
    HasCohomologicalDimension fa M c =
      (Nontrivial ((localCohomology fa c).obj M) ∧
        ∀ i > c, Subsingleton ((localCohomology fa i).obj M)) := by rfl

@[simp]
theorem hasCohomologicalDimension_iff (fa : Ideal A) (M : ModuleCat.{u} A) (c : ℕ) :
    HasCohomologicalDimension fa M c ↔
      Nontrivial ((localCohomology fa c).obj M) ∧
        ∀ i > c, Subsingleton ((localCohomology fa i).obj M) := Iff.rfl

/-- The cohomological dimension `cd(fa, M) : WithBot ℕ∞` of `M` with respect to `fa`, defined as
the supremum of `{i : ℕ | Nontrivial ((localCohomology fa i).obj M)}` (`main.tex:34, 199, 207`). -/
def cohomologicalDimension (fa : Ideal A) (M : ModuleCat.{u} A) : WithBot ℕ∞ :=
  sSup {(i : WithBot ℕ∞) | (i : ℕ) (_ : Nontrivial ((localCohomology fa i).obj M))}

theorem cohomologicalDimension_def (fa : Ideal A) (M : ModuleCat.{u} A) :
    cohomologicalDimension fa M =
      sSup {(i : WithBot ℕ∞) | (i : ℕ) (_ : Nontrivial ((localCohomology fa i).obj M))} := by rfl

/-- Over a Noetherian ring `A`, `H^i_fa(M)` vanishes for all sufficiently large `i` (specifically,
for `i` greater than the number of generators of `fa`). -/
theorem exists_bound_subsingleton_localCohomology [IsNoetherianRing A] (fa : Ideal A)
    (M : ModuleCat.{u} A) :
    ∃ r : ℕ, ∀ i > r, Subsingleton ((localCohomology fa i).obj M) := by
  obtain ⟨r, f, hf⟩ :=
    Submodule.fg_iff_exists_fin_generating_family.mp (IsNoetherian.noetherian fa)
  refine ⟨r, fun i hi ↦ ?_⟩
  have hzero : IsZero ((localCohomology.cechCohomology f i).obj M) :=
    localCohomology.isZero_cechCohomology_of_card_lt f (by simpa using hi) M
  have hiso : (localCohomology fa i).obj M ≅ (localCohomology.cechCohomology f i).obj M :=
    (localCohomology.isoCechOfSpanEq f hf i).app M
  exact ModuleCat.isZero_iff_subsingleton.mp (hzero.of_iso hiso)

/-- For any commutative ring `A`, `cohomologicalDimension fa M = (c : ℕ)` if and only if
`HasCohomologicalDimension fa M c`. -/
@[simp]
theorem cohomologicalDimension_eq_natCast_iff (fa : Ideal A)
    (M : ModuleCat.{u} A) (c : ℕ) :
    cohomologicalDimension fa M = (c : WithBot ℕ∞) ↔ HasCohomologicalDimension fa M c := by
  rw [cohomologicalDimension_def, hasCohomologicalDimension_iff]
  constructor
  · intro heq
    have hle : ∀ i : ℕ, Nontrivial ((localCohomology fa i).obj M) → i ≤ c := by
      intro i hi
      have hmem : (i : WithBot ℕ∞) ≤ sSup {(j : WithBot ℕ∞) | (j : ℕ)
          (_ : Nontrivial ((localCohomology fa j).obj M))} :=
        le_sSup ⟨i, hi, rfl⟩
      rw [heq] at hmem
      exact Nat.cast_le.mp hmem
    refine ⟨?_, fun i hi ↦ by
      by_contra hns
      rw [not_subsingleton_iff_nontrivial] at hns
      exact Nat.not_le_of_gt hi (hle i hns)⟩
    by_contra hnc
    have hsup_le : sSup {(j : WithBot ℕ∞) | (j : ℕ)
        (_ : Nontrivial ((localCohomology fa j).obj M))} ≤
        if c = 0 then ⊥ else ((c - 1 : ℕ) : WithBot ℕ∞) := by
      refine sSup_le ?_
      rintro _ ⟨i, hi, rfl⟩
      have hic : i ≤ c := hle i hi
      have hine : i ≠ c := fun h ↦ hnc (h ▸ hi)
      have hilt : i < c := lt_of_le_of_ne hic hine
      have hc0 : c ≠ 0 := by omega
      simp only [hc0, ↓reduceIte, Nat.cast_le]
      omega
    rw [heq] at hsup_le
    split_ifs at hsup_le with hc0
    · exact WithBot.coe_ne_bot (le_bot_iff.mp hsup_le)
    · have : c ≤ c - 1 := Nat.cast_le.mp hsup_le
      omega
  · rintro ⟨hnt, hgt⟩
    apply le_antisymm
    · refine sSup_le ?_
      rintro _ ⟨i, hi, rfl⟩
      rw [Nat.cast_le]
      by_contra hlt
      exact not_subsingleton_iff_nontrivial.mpr hi (hgt i (Nat.lt_of_not_le hlt))
    · exact le_sSup ⟨c, hnt, rfl⟩

/-- Concrete producer for `HasCohomologicalDimension`: over `ℤ` at `(2)`, `cd((2), ℤ) = 1`. -/
theorem hasCohomologicalDimension_span_two_int :
    HasCohomologicalDimension (Ideal.span {(2 : ℤ)}) (ModuleCat.of ℤ ℤ) 1 := by
  refine ⟨localCohomology.nontrivial_one_span_two_int, fun i hi ↦ ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, i = k + 2 := ⟨i - 2, by omega⟩
  exact ModuleCat.isZero_iff_subsingleton.mp
    (localCohomology.isZero_principal_add_two_of_isNoetherianRing (2 : ℤ) k (ModuleCat.of ℤ ℤ))

/-- **Arithmetic rank (`main.tex:46, 402`)**: `HasArithmeticRankLE fa k` means `fa` is generated
up to radical by at most `k` elements of `A`. -/
def HasArithmeticRankLE (fa : Ideal A) (k : ℕ) : Prop :=
  ∃ s : Finset A, s.card ≤ k ∧ (Ideal.span (s : Set A)).radical = fa.radical

theorem hasArithmeticRankLE_def (fa : Ideal A) (k : ℕ) :
    HasArithmeticRankLE fa k =
      (∃ s : Finset A, s.card ≤ k ∧ (Ideal.span (s : Set A)).radical = fa.radical) := by rfl

@[simp]
theorem hasArithmeticRankLE_iff (fa : Ideal A) (k : ℕ) :
    HasArithmeticRankLE fa k ↔
      ∃ s : Finset A, s.card ≤ k ∧ (Ideal.span (s : Set A)).radical = fa.radical := Iff.rfl

/-- The arithmetic rank `ara(fa)` of an ideal `fa`, defined as the least `k : ℕ` such that
`HasArithmeticRankLE fa k` (`main.tex:46, 402`). -/
def arithmeticRank (fa : Ideal A) : ℕ :=
  sInf {k : ℕ | HasArithmeticRankLE fa k}

theorem arithmeticRank_def (fa : Ideal A) :
    arithmeticRank fa = sInf {k : ℕ | HasArithmeticRankLE fa k} := by rfl

theorem hasArithmeticRankLE_of_fg {fa : Ideal A} (hfg : fa.FG) :
    ∃ k : ℕ, HasArithmeticRankLE fa k := by
  obtain ⟨s, hs⟩ := hfg
  exact ⟨s.card, s, le_rfl, by rw [hs]⟩

theorem hasArithmeticRankLE_arithmeticRank [IsNoetherianRing A] (fa : Ideal A) :
    HasArithmeticRankLE fa (arithmeticRank fa) := by
  obtain ⟨k, hk⟩ := hasArithmeticRankLE_of_fg (IsNoetherian.noetherian fa)
  exact Nat.sInf_mem (s := {k : ℕ | HasArithmeticRankLE fa k}) ⟨k, hk⟩

@[simp]
theorem arithmeticRank_le_iff [IsNoetherianRing A] (fa : Ideal A) (k : ℕ) :
    arithmeticRank fa ≤ k ↔ HasArithmeticRankLE fa k := by
  constructor
  · intro hle
    obtain ⟨s, hs, hrad⟩ := hasArithmeticRankLE_arithmeticRank fa
    exact ⟨s, hs.trans hle, hrad⟩
  · intro hk
    exact Nat.sInf_le hk

/-- If `ara(fa) ≤ 2` (in particular if `ara(fa) = 2`), then there exist two elements `x, y : A`
such that `√(x, y) = √fa`. -/
theorem exists_pair_radical_eq_of_arithmeticRank_le_two [IsNoetherianRing A] {fa : Ideal A}
    (hara : arithmeticRank fa ≤ 2) :
    ∃ x y : A, (Ideal.span ({x, y} : Set A)).radical = fa.radical := by
  classical
  obtain ⟨s, hcard, hrad⟩ := (arithmeticRank_le_iff fa 2).mp hara
  have hcases : s.card = 0 ∨ s.card = 1 ∨ s.card = 2 := by omega
  rcases hcases with h0 | h1 | h2
  · rw [Finset.card_eq_zero.mp h0] at hrad
    refine ⟨0, 0, ?_⟩
    simpa using hrad
  · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp h1
    refine ⟨x, x, ?_⟩
    simpa using hrad
  · obtain ⟨x, y, _, rfl⟩ := Finset.card_eq_two.mp h2
    refine ⟨x, y, ?_⟩
    simpa using hrad

end CofiniteAndInvariants

section KernelCokernelShifting

variable {A : Type u} [CommRing A]

/-- The kernel object `Ker(g)` in `ModuleCat.{u} A` of a morphism `g : X ⟶ Y`. -/
abbrev kerObj {X Y : ModuleCat.{u} A} (g : X ⟶ Y) : ModuleCat.{u} A :=
  ModuleCat.of A (LinearMap.ker g.hom)

/-- The image object `Im(g)` in `ModuleCat.{u} A` of a morphism `g : X ⟶ Y`. -/
abbrev imObj {X Y : ModuleCat.{u} A} (g : X ⟶ Y) : ModuleCat.{u} A :=
  ModuleCat.of A (LinearMap.range g.hom)

/-- The cokernel object `Coker(g)` in `ModuleCat.{u} A` of a morphism `g : X ⟶ Y`. -/
abbrev cokerObj {X Y : ModuleCat.{u} A} (g : X ⟶ Y) : ModuleCat.{u} A :=
  ModuleCat.of A (Y ⧸ LinearMap.range g.hom)

/-- In a Serre class `S` of `ModuleCat.{u} A`, for any composable pair `φ : X ⟶ Y` and
`ψ : Y ⟶ Z`, `Ker(φ)` embeds into `Ker(φ ≫ ψ)`, so `S (kerObj (φ ≫ ψ)) → S (kerObj φ)`. -/
theorem kerObj_left_of_comp (S : ObjectProperty (ModuleCat.{u} A)) [S.IsSerreClass]
    {X Y Z : ModuleCat.{u} A} (φ : X ⟶ Y) (ψ : Y ⟶ Z)
    (h : S (kerObj (φ ≫ ψ))) : S (kerObj φ) := by
  have hle : LinearMap.ker φ.hom ≤ LinearMap.ker (φ ≫ ψ).hom := fun x hx ↦ by
    change ψ.hom (φ.hom x) = 0
    rw [LinearMap.mem_ker.mp hx, map_zero]
  exact prop_of_injective S (Submodule.inclusion_injective hle) h

theorem cokerObj_right_of_comp (S : ObjectProperty (ModuleCat.{u} A)) [S.IsSerreClass]
    {X Y Z : ModuleCat.{u} A} (φ : X ⟶ Y) (ψ : Y ⟶ Z)
    (h : S (cokerObj (φ ≫ ψ))) : S (cokerObj ψ) := by
  have hle : LinearMap.range (φ ≫ ψ).hom ≤ LinearMap.range ψ.hom := by
    rintro _ ⟨x, rfl⟩
    exact ⟨φ.hom x, rfl⟩
  exact prop_of_surjective S (Submodule.factor_surjective hle) h

theorem kerObj_comp_of_left_of_right (S : ObjectProperty (ModuleCat.{u} A)) [S.IsSerreClass]
    {X Y Z : ModuleCat.{u} A} (φ : X ⟶ Y) (ψ : Y ⟶ Z)
    (hφ : S (kerObj φ)) (hψ : S (kerObj ψ)) : S (kerObj (φ ≫ ψ)) := by
  have hle : LinearMap.ker φ.hom ≤ LinearMap.ker (φ ≫ ψ).hom := fun x hx ↦ by
    change ψ.hom (φ.hom x) = 0
    rw [LinearMap.mem_ker.mp hx, map_zero]
  let f : LinearMap.ker φ.hom →ₗ[A] LinearMap.ker (φ ≫ ψ).hom := Submodule.inclusion hle
  let g : LinearMap.ker (φ ≫ ψ).hom →ₗ[A] LinearMap.ker ψ.hom :=
    { toFun := fun x ↦ ⟨φ.hom x.1, x.2⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add φ.hom _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul φ.hom _ _) }
  have hfg : Function.Exact f g := fun x ↦
    ⟨fun hx ↦ ⟨⟨x.1, congrArg Subtype.val hx⟩, rfl⟩,
     fun ⟨y, hy⟩ ↦ by
       subst hy
       exact Subtype.ext y.2⟩
  exact prop_of_exact S hfg hφ hψ

theorem cokerObj_comp_of_left_of_right (S : ObjectProperty (ModuleCat.{u} A)) [S.IsSerreClass]
    {X Y Z : ModuleCat.{u} A} (φ : X ⟶ Y) (ψ : Y ⟶ Z)
    (hφ : S (cokerObj φ)) (hψ : S (cokerObj ψ)) : S (cokerObj (φ ≫ ψ)) := by
  have hle : LinearMap.range (φ ≫ ψ).hom ≤ LinearMap.range ψ.hom := by
    rintro _ ⟨x, rfl⟩
    exact ⟨φ.hom x, rfl⟩
  let f : (Y ⧸ LinearMap.range φ.hom) →ₗ[A] (Z ⧸ LinearMap.range (φ ≫ ψ).hom) :=
    Submodule.mapQ (LinearMap.range φ.hom) (LinearMap.range (φ ≫ ψ).hom) ψ.hom
      (by rintro _ ⟨x, rfl⟩; exact ⟨x, rfl⟩)
  let g : (Z ⧸ LinearMap.range (φ ≫ ψ).hom) →ₗ[A] (Z ⧸ LinearMap.range ψ.hom) :=
    Submodule.factor hle
  have hfg : Function.Exact f g := fun q ↦ by
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    change Submodule.Quotient.mk z = (0 : Z ⧸ LinearMap.range ψ.hom) ↔
      ∃ q', f q' = Submodule.Quotient.mk z
    rw [Submodule.Quotient.mk_eq_zero]
    constructor
    · rintro ⟨y, hy⟩
      exact ⟨Submodule.Quotient.mk y, congrArg Submodule.Quotient.mk hy⟩
    · rintro ⟨q', hq'⟩
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q'
      change Submodule.Quotient.mk (ψ.hom y) = Submodule.Quotient.mk z at hq'
      rw [Submodule.Quotient.eq] at hq'
      obtain ⟨x, hx⟩ := hq'
      refine ⟨y - φ.hom x, ?_⟩
      have hx' : ψ.hom (φ.hom x) = ψ.hom y - z := hx
      rw [map_sub, hx', sub_sub_cancel]
  exact prop_of_exact S hfg hφ hψ

theorem kerObj_right_iff_cokerObj_left_of_comp (S : ObjectProperty (ModuleCat.{u} A))
    [S.IsSerreClass] {X Y Z : ModuleCat.{u} A} (φ : X ⟶ Y) (ψ : Y ⟶ Z)
    (hker : S (kerObj (φ ≫ ψ))) (hcoker : S (cokerObj (φ ≫ ψ))) :
    S (kerObj ψ) ↔ S (cokerObj φ) := by
  let α : LinearMap.ker ψ.hom →ₗ[A] (Y ⧸ LinearMap.range φ.hom) :=
    (LinearMap.range φ.hom).mkQ.comp (LinearMap.ker ψ.hom).subtype
  have hkerα : S (ModuleCat.of A (LinearMap.ker α)) := by
    let p : LinearMap.ker (φ ≫ ψ).hom →ₗ[A] LinearMap.ker α :=
      { toFun := fun x ↦ ⟨⟨φ.hom x.1, x.2⟩,
          (Submodule.Quotient.mk_eq_zero _).mpr ⟨x.1, rfl⟩⟩
        map_add' := fun _ _ ↦ Subtype.ext (Subtype.ext (map_add φ.hom _ _))
        map_smul' := fun _ _ ↦ Subtype.ext (Subtype.ext (map_smul φ.hom _ _)) }
    have hp : Function.Surjective p := by
      rintro ⟨⟨y, hyψ⟩, hyφ⟩
      obtain ⟨x, rfl⟩ := (Submodule.Quotient.mk_eq_zero _).mp hyφ
      exact ⟨⟨x, hyψ⟩, rfl⟩
    exact prop_of_surjective S hp hker
  have hcokerα : S (ModuleCat.of A ((Y ⧸ LinearMap.range φ.hom) ⧸ LinearMap.range α)) := by
    let j : ((Y ⧸ LinearMap.range φ.hom) ⧸ LinearMap.range α) →ₗ[A]
        (Z ⧸ LinearMap.range (φ ≫ ψ).hom) :=
      (LinearMap.range α).liftQ
        (Submodule.mapQ (LinearMap.range φ.hom) (LinearMap.range (φ ≫ ψ).hom) ψ.hom
          (by rintro _ ⟨x, rfl⟩; exact ⟨x, rfl⟩))
        (by
          rintro _ ⟨⟨y, hy⟩, rfl⟩
          change Submodule.Quotient.mk (ψ.hom y) = (0 : Z ⧸ LinearMap.range (φ ≫ ψ).hom)
          rw [hy, Submodule.Quotient.mk_zero])
    have hj : Function.Injective j := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro q hq
      obtain ⟨q', rfl⟩ := Submodule.Quotient.mk_surjective _ q
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q'
      change Submodule.Quotient.mk (ψ.hom y) = (0 : Z ⧸ LinearMap.range (φ ≫ ψ).hom) at hq
      rw [Submodule.Quotient.mk_eq_zero] at hq
      obtain ⟨x, hx⟩ := hq
      rw [Submodule.Quotient.mk_eq_zero]
      have hyx : y - φ.hom x ∈ LinearMap.ker ψ.hom := by
        rw [LinearMap.mem_ker, map_sub]
        have hx' : ψ.hom (φ.hom x) = ψ.hom y := hx
        rw [hx', sub_self]
      refine ⟨⟨y - φ.hom x, hyx⟩, ?_⟩
      change Submodule.Quotient.mk (y - φ.hom x) = Submodule.Quotient.mk y
      rw [Submodule.Quotient.eq, sub_sub_cancel_left, neg_mem_iff]
      exact ⟨x, rfl⟩
    exact prop_of_injective S hj hcoker
  have h1 : S (kerObj ψ) ↔ S (ModuleCat.of A (LinearMap.range α)) := by
    rw [prop_iff_submodule_and_quotient S (LinearMap.ker α)]
    exact ⟨fun h ↦ prop_of_linearEquiv S α.quotKerEquivRange h.2,
      fun h ↦ ⟨hkerα, prop_of_linearEquiv S α.quotKerEquivRange.symm h⟩⟩
  have h2 : S (cokerObj φ) ↔ S (ModuleCat.of A (LinearMap.range α)) := by
    rw [prop_iff_submodule_and_quotient S (LinearMap.range α)]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hcokerα⟩⟩
  exact h1.trans h2.symm

/-- For any exact sequence `A₁ →u A₂ →f A₃` in `ModuleCat.{u} A`, `Ker(f)` is a quotient of `A₁`. -/
theorem kerObj_mem_of_exact_left (S : ObjectProperty (ModuleCat.{u} A)) [S.IsSerreClass]
    {A₁ A₂ A₃ : ModuleCat.{u} A} {u : A₁ ⟶ A₂} {f : A₂ ⟶ A₃}
    (hex : Function.Exact u.hom f.hom) (h₁ : S A₁) : S (kerObj f) := by
  let p : A₁ →ₗ[A] LinearMap.ker f.hom :=
    { toFun := fun x ↦ ⟨u.hom x, (hex (u.hom x)).mpr ⟨x, rfl⟩⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add u.hom _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul u.hom _ _) }
  have hp : Function.Surjective p := fun ⟨y, hy⟩ ↦ by
    obtain ⟨x, rfl⟩ := (hex y).mp hy
    exact ⟨x, rfl⟩
  exact prop_of_surjective S hp h₁

/-- For any exact sequence `A₂ →f A₃ →v A₄` in `ModuleCat.{u} A`, `Coker(f)` embeds into `A₄`. -/
theorem cokerObj_mem_of_exact_right (S : ObjectProperty (ModuleCat.{u} A)) [S.IsSerreClass]
    {A₂ A₃ A₄ : ModuleCat.{u} A} {f : A₂ ⟶ A₃} {v : A₃ ⟶ A₄}
    (hex : Function.Exact f.hom v.hom) (h₄ : S A₄) : S (cokerObj f) := by
  let j : (A₃ ⧸ LinearMap.range f.hom) →ₗ[A] A₄ :=
    (LinearMap.range f.hom).liftQ v.hom (by
      rintro _ ⟨x, rfl⟩
      exact (hex (f.hom x)).mpr ⟨x, rfl⟩)
  have hj : Function.Injective j := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro q hq
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    rw [Submodule.Quotient.mk_eq_zero]
    exact (hex z).mp hq
  exact prop_of_injective S hj h₄

/-- In any 4-term exact sequence `A₁ →u A₂ →v A₃ →w A₄` in `ModuleCat.{u} A`, `cokerObj u` is
`A`-linearly equivalent to `kerObj w` via `Im(v)`. -/
def cokerObjEquivKerObjOfExact {A₁ A₂ A₃ A₄ : ModuleCat.{u} A}
    {u : A₁ ⟶ A₂} {v : A₂ ⟶ A₃} {w : A₃ ⟶ A₄}
    (huv : Function.Exact u.hom v.hom) (hvw : Function.Exact v.hom w.hom) :
    (A₂ ⧸ LinearMap.range u.hom) ≃ₗ[A] LinearMap.ker w.hom :=
  ((Submodule.quotEquivOfEq _ _ huv.linearMap_ker_eq.symm).trans v.hom.quotKerEquivRange).trans
    (LinearEquiv.ofEq _ _ hvw.linearMap_ker_eq.symm)

/-- The kernel inclusion `kerObj f ⟶ L` of a morphism `f : L ⟶ M` in `ModuleCat.{u} A`. -/
abbrev kerSubtypeHom {L M : ModuleCat.{u} A} (f : L ⟶ M) : kerObj f ⟶ L :=
  ModuleCat.ofHom (LinearMap.ker f.hom).subtype

/-- The first factor `g : L ⟶ imObj f` of a morphism `f : L ⟶ M` in `ModuleCat.{u} A`. -/
abbrev rangeRestrictHom {L M : ModuleCat.{u} A} (f : L ⟶ M) : L ⟶ imObj f :=
  ModuleCat.ofHom f.hom.rangeRestrict

/-- The second factor `h : imObj f ⟶ M` of a morphism `f : L ⟶ M` in `ModuleCat.{u} A`. -/
abbrev rangeSubtypeHom {L M : ModuleCat.{u} A} (f : L ⟶ M) : imObj f ⟶ M :=
  ModuleCat.ofHom (LinearMap.range f.hom).subtype

/-- The cokernel projection `M ⟶ cokerObj f` of a morphism `f : L ⟶ M` in `ModuleCat.{u} A`. -/
abbrev cokerMkQHom {L M : ModuleCat.{u} A} (f : L ⟶ M) : M ⟶ cokerObj f :=
  ModuleCat.ofHom (LinearMap.range f.hom).mkQ

@[scoped simp]
theorem rangeRestrictHom_comp_rangeSubtypeHom {L M : ModuleCat.{u} A} (f : L ⟶ M) :
    rangeRestrictHom f ≫ rangeSubtypeHom f = f := by
  ext x
  rfl

/-- The short exact sequence `0 → Ker(f) → L → Im(f) → 0` in `ModuleCat.{u} A`. -/
abbrev kerImShortComplex {L M : ModuleCat.{u} A} (f : L ⟶ M) : ShortComplex (ModuleCat.{u} A) :=
  ShortComplex.mk (kerSubtypeHom f) (rangeRestrictHom f) (by
    ext x
    exact LinearMap.mem_ker.mp x.2)

theorem shortExact_kerImShortComplex {L M : ModuleCat.{u} A} (f : L ⟶ M) :
    (kerImShortComplex f).ShortExact :=
  shortComplex_shortExact_of_function_exact
    (LinearMap.ker f.hom).injective_subtype
    f.hom.surjective_rangeRestrict
    (fun x ↦ ⟨fun hx ↦ ⟨⟨x, congrArg Subtype.val hx⟩, rfl⟩,
      fun ⟨y, hy⟩ ↦ by
        subst hy
        exact Subtype.ext (LinearMap.mem_ker.mp y.2)⟩)

/-- The short exact sequence `0 → Im(f) → M → Coker(f) → 0` in `ModuleCat.{u} A`. -/
abbrev imCokerShortComplex {L M : ModuleCat.{u} A} (f : L ⟶ M) : ShortComplex (ModuleCat.{u} A) :=
  ShortComplex.mk (rangeSubtypeHom f) (cokerMkQHom f) (by
    ext x
    exact (Submodule.Quotient.mk_eq_zero _).mpr x.2)

theorem shortExact_imCokerShortComplex {L M : ModuleCat.{u} A} (f : L ⟶ M) :
    (imCokerShortComplex f).ShortExact :=
  shortComplex_shortExact_of_function_exact
    (LinearMap.range f.hom).injective_subtype
    (LinearMap.range f.hom).mkQ_surjective
    (LinearMap.exact_subtype_mkQ (LinearMap.range f.hom))

/-- **Melkersson's Lemma 3.1 (`\cite[Lemma 3.1]{Mel}`, degree `0`)**: For any `A`-linear map
`f : L ⟶ M`, ideal `fc` of `A`, and Serre class `S` of `ModuleCat.{u} A`:
- If `H^0_fc(Ker f) ∈ S`, then `Ker(H^0_fc(f)) ∈ S`.
- If `H^1_fc(Ker f) ∈ S` and `H^0_fc(Coker f) ∈ S`, then `Coker(H^0_fc(f)) ∈ S`. -/
theorem kerObj_localCohomology_zero_map_mem (S : ObjectProperty (ModuleCat.{u} A))
    [S.IsSerreClass] (fc : Ideal A) {L M : ModuleCat.{u} A} (f : L ⟶ M)
    (hker : S ((localCohomology fc 0).obj (kerObj f))) :
    S (kerObj ((localCohomology fc 0).map f)) := by
  rw [← rangeRestrictHom_comp_rangeSubtypeHom f, Functor.map_comp]
  have h1 : S (kerObj ((localCohomology fc 0).map (rangeRestrictHom f))) :=
    kerObj_mem_of_exact_left S
      (localCohomology.function_exact_map_f_map_g fc (shortExact_kerImShortComplex f) 0) hker
  have hinj : Function.Injective ((localCohomology fc 0).map (rangeSubtypeHom f)).hom :=
    localCohomology.injective_map_f_zero fc (shortExact_imCokerShortComplex f)
  have h2 : Subsingleton (kerObj ((localCohomology fc 0).map (rangeSubtypeHom f))) :=
    subsingleton_iff.mpr fun x y ↦ Subtype.ext <| hinj (x.2.trans y.2.symm)
  exact kerObj_comp_of_left_of_right S _ _ h1 (prop_of_subsingleton S _)

theorem cokerObj_localCohomology_zero_map_mem (S : ObjectProperty (ModuleCat.{u} A))
    [S.IsSerreClass] (fc : Ideal A) {L M : ModuleCat.{u} A} (f : L ⟶ M)
    (hker1 : S ((localCohomology fc 1).obj (kerObj f)))
    (hcoker0 : S ((localCohomology fc 0).obj (cokerObj f))) :
    S (cokerObj ((localCohomology fc 0).map f)) := by
  rw [← rangeRestrictHom_comp_rangeSubtypeHom f, Functor.map_comp]
  have h1 : S (cokerObj ((localCohomology fc 0).map (rangeRestrictHom f))) :=
    cokerObj_mem_of_exact_right S
      (localCohomology.function_exact_map_g_δ fc (shortExact_kerImShortComplex f) 0) hker1
  have h2 : S (cokerObj ((localCohomology fc 0).map (rangeSubtypeHom f))) :=
    cokerObj_mem_of_exact_right S
      (localCohomology.function_exact_map_f_map_g fc (shortExact_imCokerShortComplex f) 0) hcoker0
  exact cokerObj_comp_of_left_of_right S _ _ h1 h2

/-- **Melkersson's Lemma 3.1 (`\cite[Lemma 3.1]{Mel}`, degree `j + 1`, `main.tex:103, 259, 292,
346`)**: For any `A`-linear map `f : L ⟶ M`, ideal `fc` of `A`, and Serre class `S` of
`ModuleCat.{u} A`:
- If `H^{j+1}_fc(Ker f) ∈ S` and `H^j_fc(Coker f) ∈ S`, then `Ker(H^{j+1}_fc(f)) ∈ S`.
- If `H^{j+2}_fc(Ker f) ∈ S` and `H^{j+1}_fc(Coker f) ∈ S`, then `Coker(H^{j+1}_fc(f)) ∈ S`. -/
theorem kerObj_localCohomology_succ_map_mem (S : ObjectProperty (ModuleCat.{u} A))
    [S.IsSerreClass] (fc : Ideal A) {L M : ModuleCat.{u} A} (f : L ⟶ M) (j : ℕ)
    (hker : S ((localCohomology fc (j + 1)).obj (kerObj f)))
    (hcoker : S ((localCohomology fc j).obj (cokerObj f))) :
    S (kerObj ((localCohomology fc (j + 1)).map f)) := by
  rw [← rangeRestrictHom_comp_rangeSubtypeHom f, Functor.map_comp]
  have h1 : S (kerObj ((localCohomology fc (j + 1)).map (rangeRestrictHom f))) :=
    kerObj_mem_of_exact_left S
      (localCohomology.function_exact_map_f_map_g fc (shortExact_kerImShortComplex f) (j + 1)) hker
  have h2 : S (kerObj ((localCohomology fc (j + 1)).map (rangeSubtypeHom f))) :=
    kerObj_mem_of_exact_left S
      (localCohomology.function_exact_δ_map_f fc (shortExact_imCokerShortComplex f) j) hcoker
  exact kerObj_comp_of_left_of_right S _ _ h1 h2

theorem cokerObj_localCohomology_succ_map_mem (S : ObjectProperty (ModuleCat.{u} A))
    [S.IsSerreClass] (fc : Ideal A) {L M : ModuleCat.{u} A} (f : L ⟶ M) (j : ℕ)
    (hker : S ((localCohomology fc (j + 2)).obj (kerObj f)))
    (hcoker : S ((localCohomology fc (j + 1)).obj (cokerObj f))) :
    S (cokerObj ((localCohomology fc (j + 1)).map f)) := by
  rw [← rangeRestrictHom_comp_rangeSubtypeHom f, Functor.map_comp]
  have h1 : S (cokerObj ((localCohomology fc (j + 1)).map (rangeRestrictHom f))) :=
    cokerObj_mem_of_exact_right S
      (localCohomology.function_exact_map_g_δ fc (shortExact_kerImShortComplex f) (j + 1)) hker
  have h2 : S (cokerObj ((localCohomology fc (j + 1)).map (rangeSubtypeHom f))) :=
    cokerObj_mem_of_exact_right S
      (localCohomology.function_exact_map_f_map_g fc (shortExact_imCokerShortComplex f) (j + 1))
      hcoker
  exact cokerObj_comp_of_left_of_right S _ _ h1 h2

/-- If `Ker(H^j_fc(f)) ∈ S` and `Coker(H^j_fc(f)) ∈ S`, then `H^j_fc(L) ∈ S ↔ H^j_fc(M) ∈ S`. -/
theorem localCohomology_obj_mem_iff_of_kerObj_of_cokerObj
    (S : ObjectProperty (ModuleCat.{u} A)) [S.IsSerreClass] (fc : Ideal A)
    {L M : ModuleCat.{u} A} (f : L ⟶ M) (j : ℕ)
    (hker : S (kerObj ((localCohomology fc j).map f)))
    (hcoker : S (cokerObj ((localCohomology fc j).map f))) :
    S ((localCohomology fc j).obj L) ↔ S ((localCohomology fc j).obj M) := by
  let φ := ((localCohomology fc j).map f).hom
  have hL : S ((localCohomology fc j).obj L) ↔ S (ModuleCat.of A (LinearMap.range φ)) := by
    rw [prop_iff_submodule_and_quotient S (LinearMap.ker φ)]
    exact ⟨fun h ↦ prop_of_linearEquiv S φ.quotKerEquivRange h.2,
      fun h ↦ ⟨hker, prop_of_linearEquiv S φ.quotKerEquivRange.symm h⟩⟩
  have hM : S ((localCohomology fc j).obj M) ↔ S (ModuleCat.of A (LinearMap.range φ)) := by
    rw [prop_iff_submodule_and_quotient S (LinearMap.range φ)]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hcoker⟩⟩
  exact hL.trans hM.symm

/-- **Lemma 2.17 (`\label{L:artkercok}`, `main.tex:350-399`)**: Let `f : L ⟶ M` be `A`-linear,
`fc` an ideal of `A`, and `S` a Serre subcategory of the category of `A`-modules. If
`Ker(H^j_fc(f))` and `Coker(H^j_fc(f))` belong to `S` for all `j : ℕ`, then for each `i : ℕ`,
`H^{i+2}_fc(Ker f)` belongs to `S` if and only if `H^i_fc(Coker f)` belongs to `S`. -/
theorem localCohomology_add_two_ker_mem_iff_coker_mem
    (S : ObjectProperty (ModuleCat.{u} A)) [S.IsSerreClass] (fc : Ideal A)
    {L M : ModuleCat.{u} A} (f : L ⟶ M)
    (hker : ∀ j : ℕ, S (kerObj ((localCohomology fc j).map f)))
    (hcoker : ∀ j : ℕ, S (cokerObj ((localCohomology fc j).map f))) (i : ℕ) :
    S ((localCohomology fc (i + 2)).obj (kerObj f)) ↔
      S ((localCohomology fc i).obj (cokerObj f)) := by
  have hcomp : ∀ j : ℕ, (localCohomology fc j).map (rangeRestrictHom f) ≫
      (localCohomology fc j).map (rangeSubtypeHom f) = (localCohomology fc j).map f := fun j ↦ by
    rw [← Functor.map_comp, rangeRestrictHom_comp_rangeSubtypeHom]
  have hkerg : ∀ j : ℕ, S (kerObj ((localCohomology fc j).map (rangeRestrictHom f))) := fun j ↦
    kerObj_left_of_comp S _ _ (by rw [hcomp]; exact hker j)
  have hcokerh : ∀ j : ℕ, S (cokerObj ((localCohomology fc j).map (rangeSubtypeHom f))) := fun j ↦
    cokerObj_right_of_comp S _ _ (by rw [hcomp]; exact hcoker j)
  have hmid : S (kerObj ((localCohomology fc (i + 1)).map (rangeSubtypeHom f))) ↔
      S (cokerObj ((localCohomology fc (i + 1)).map (rangeRestrictHom f))) :=
    kerObj_right_iff_cokerObj_left_of_comp S
      ((localCohomology fc (i + 1)).map (rangeRestrictHom f))
      ((localCohomology fc (i + 1)).map (rangeSubtypeHom f))
      (by rw [hcomp]; exact hker (i + 1))
      (by rw [hcomp]; exact hcoker (i + 1))
  have hC : S ((localCohomology fc i).obj (cokerObj f)) ↔
      S (kerObj ((localCohomology fc (i + 1)).map (rangeSubtypeHom f))) := by
    let δ₂ := localCohomology.δ fc (shortExact_imCokerShortComplex f) i
    have hex₀ := localCohomology.function_exact_map_f_map_g fc (shortExact_imCokerShortComplex f) i
    have hex₁ := localCohomology.function_exact_map_g_δ fc (shortExact_imCokerShortComplex f) i
    have hex₂ := localCohomology.function_exact_δ_map_f fc (shortExact_imCokerShortComplex f) i
    have hkerδ₂ : S (kerObj δ₂) :=
      prop_of_linearEquiv S (cokerObjEquivKerObjOfExact hex₀ hex₁) (hcokerh i)
    have hrangeδ₂ : LinearMap.range δ₂.hom =
        LinearMap.ker ((localCohomology fc (i + 1)).map (rangeSubtypeHom f)).hom :=
      hex₂.linearMap_ker_eq.symm
    change S (ModuleCat.of A ((localCohomology fc i).obj (imCokerShortComplex f).X₃)) ↔ _
    rw [prop_iff_submodule_and_quotient S (LinearMap.ker δ₂.hom)]
    let e : ((localCohomology fc i).obj (imCokerShortComplex f).X₃ ⧸ LinearMap.ker δ₂.hom) ≃ₗ[A]
        kerObj ((localCohomology fc (i + 1)).map (rangeSubtypeHom f)) :=
      δ₂.hom.quotKerEquivRange.trans (LinearEquiv.ofEq _ _ hrangeδ₂)
    exact ⟨fun h ↦ prop_of_linearEquiv S e h.2,
      fun h ↦ ⟨hkerδ₂, prop_of_linearEquiv S e.symm h⟩⟩
  have hK : S ((localCohomology fc (i + 2)).obj (kerObj f)) ↔
      S (cokerObj ((localCohomology fc (i + 1)).map (rangeRestrictHom f))) := by
    let δ₁ := localCohomology.δ fc (shortExact_kerImShortComplex f) (i + 1)
    have hex₁ := localCohomology.function_exact_map_g_δ fc (shortExact_kerImShortComplex f) (i + 1)
    have hex₂ := localCohomology.function_exact_δ_map_f fc (shortExact_kerImShortComplex f) (i + 1)
    have hex₃ :=
      localCohomology.function_exact_map_f_map_g fc (shortExact_kerImShortComplex f) (i + 2)
    have hcokerδ₁ : S (cokerObj δ₁) :=
      prop_of_linearEquiv S (cokerObjEquivKerObjOfExact hex₂ hex₃).symm (hkerg (i + 2))
    have hkerδ₁ : LinearMap.ker δ₁.hom =
        LinearMap.range ((localCohomology fc (i + 1)).map (rangeRestrictHom f)).hom :=
      hex₁.linearMap_ker_eq
    change S (ModuleCat.of A ((localCohomology fc (i + 1 + 1)).obj (kerImShortComplex f).X₁)) ↔ _
    rw [prop_iff_submodule_and_quotient S (LinearMap.range δ₁.hom)]
    let e : cokerObj ((localCohomology fc (i + 1)).map (rangeRestrictHom f)) ≃ₗ[A]
        LinearMap.range δ₁.hom :=
      (Submodule.quotEquivOfEq _ _ hkerδ₁.symm).trans δ₁.hom.quotKerEquivRange
    exact ⟨fun h ↦ prop_of_linearEquiv S e.symm h.1,
      fun h ↦ ⟨prop_of_linearEquiv S e h, hcokerδ₁⟩⟩
  exact hK.trans (hmid.symm.trans hC.symm)

end KernelCokernelShifting

end Papers.arxiv_0809_3814
