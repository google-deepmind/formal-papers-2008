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

public import Papers.arxiv_0809_3814.CofiniteArtinian
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
public import Mathlib.RingTheory.Polynomial.Basic

/-!
# Serre Subcategories and Quotients of Local Cohomology Modules

This module formalizes Theorem 2.1 through Corollary 2.8 (including Remark 2.5 and Corollary 2.6)
of Aghapournahr and Melkersson, *Artinianness of local cohomology modules* (`arXiv:0809.3814`),
all proved under standard Lean axioms:

- **Support-containment transfer (`localCohomology_mem_ge_of_support_subset`)**:
  Aghapournahr–Melkersson's `\cite[Theorem 3.1]{AMel}` (`main.tex:124-125`), proved via Gruson's
  theorem on quotient-and-extension closed classes of finite modules over Noetherian rings.
- **Theorem 2.1 (`\label{P:loc/aloc}`, `main.tex:114-156`)**:
  `localCohomologyQuotObj_mem_of_modIdealQuotObj`.
- **Corollary 2.2 (`\label{T:H/bH}`, `main.tex:157-164`)**: `isArtinian_localCohomologyQuotObj`.
- **Corollary 2.3 (`\label{C:H/bH}`, `main.tex:165-172`)**:
  `isArtinian_localCohomologyQuotObj_of_isArtinianRing_quotient_sup`.
- **Corollary 2.4 (`\label{C:H/aH}`, `main.tex:173-180`)**:
  `isArtinian_localCohomologyQuotObj_self`.
- **Remark 2.5 (`\label{R:H/aH}`, `main.tex:182-187`)**:
  `not_isArtinian_localCohomologyQuotObj_zero_of_not_isArtinianRing` and
  `remark_2_5_polynomial_int_witness`.
- **Corollary 2.6 (`\label{C:loc/aloc2}`, `main.tex:189-196`)**:
  `cofiniteArtinianClass_localCohomologyQuotObj`, `finiteSupportClass_localCohomologyQuotObj`,
  `isFiniteLength_localCohomologyQuotObj_self`, and `finite_support_localCohomologyQuotObj_self`.
- **Corollary 2.7 (`\label{C:aloc=loc}`, `main.tex:197-200`)**:
  `smul_top_localCohomology_eq_top_of_hasCohomologicalDimension` and
  `smul_top_localCohomology_eq_top_of_cohomologicalDimension_eq`.
- **Corollary 2.8 (`\label{C:notfg}`, `main.tex:204-211`, Yoshida's theorem)**:
  `not_finite_localCohomology_of_hasCohomologicalDimension` and
  `not_finite_localCohomology_of_cohomologicalDimension_eq`.
-/

@[expose] public section

noncomputable section

universe u

namespace Papers.arxiv_0809_3814

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

section SubsingletonSerreClass

variable {A : Type u} [CommRing A]

variable (A) in
/-- The Serre subcategory of subsingleton (zero) `A`-modules in `ModuleCat.{u} A`. -/
def subsingletonClass : ObjectProperty (ModuleCat.{u} A) :=
  fun M ↦ Subsingleton M

theorem subsingletonClass_def (M : ModuleCat.{u} A) :
    subsingletonClass A M = Subsingleton M := by rfl

@[simp]
theorem subsingletonClass_iff (M : ModuleCat.{u} A) :
    subsingletonClass A M ↔ Subsingleton M := Iff.rfl

scoped instance instContainsZeroSubsingletonClass : (subsingletonClass A).ContainsZero where
  exists_zero := ⟨ModuleCat.of A PUnit,
    ModuleCat.isZero_of_subsingleton (ModuleCat.of A PUnit),
    (inferInstance : Subsingleton PUnit)⟩

scoped instance instIsClosedUnderIsomorphismsSubsingletonClass :
    (subsingletonClass A).IsClosedUnderIsomorphisms where
  of_iso e hM := by
    rw [subsingletonClass_iff] at hM ⊢
    exact e.toLinearEquiv.symm.injective.subsingleton

scoped instance instIsClosedUnderSubobjectsSubsingletonClass :
    (subsingletonClass A).IsClosedUnderSubobjects where
  prop_of_mono {M N} f _ hN := by
    rw [subsingletonClass_iff] at hN ⊢
    exact ((ModuleCat.mono_iff_injective f).mp ‹_›).subsingleton

scoped instance instIsClosedUnderQuotientsSubsingletonClass :
    (subsingletonClass A).IsClosedUnderQuotients where
  prop_of_epi {M N} f _ hM := by
    rw [subsingletonClass_iff] at hM ⊢
    exact ((ModuleCat.epi_iff_surjective f).mp ‹_›).subsingleton

scoped instance instIsClosedUnderExtensionsSubsingletonClass :
    (subsingletonClass A).IsClosedUnderExtensions where
  prop_X₂_of_shortExact {S} hS h₁ h₃ := by
    rw [subsingletonClass_iff] at h₁ h₃ ⊢
    have hfg : Function.Exact S.f.hom S.g.hom :=
      (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).mp hS.exact
    refine subsingleton_iff.mpr fun x y ↦ ?_
    have hxy : S.g.hom (x - y) = 0 := Subsingleton.elim _ _
    obtain ⟨z, hz⟩ := (hfg (x - y)).mp hxy
    have hz0 : z = 0 := Subsingleton.elim _ _
    rw [hz0, map_zero] at hz
    exact sub_eq_zero.mp hz.symm

/-- The class `subsingletonClass A` of zero `A`-modules is a Serre subcategory of
`ModuleCat.{u} A`. -/
scoped instance instIsSerreClassSubsingletonClass : (subsingletonClass A).IsSerreClass where

end SubsingletonSerreClass

section GrusonAndSupportTransfer

variable {A : Type u} [CommRing A]

/-- If `p ∈ Supp_A(M)` for a finitely generated `A`-module `M`, then there exists an `A`-linear map
`φ : M →ₗ[A] A ⧸ p.asIdeal` and `m₀ : M` such that `φ m₀ ≠ 0`. -/
private lemma exists_nonzero_linearMap_quotient_prime_of_mem_support
    {M : Type u} [AddCommGroup M] [Module A M] [Module.Finite A M]
    {p : PrimeSpectrum A} (hp : p ∈ Module.support A M) :
    ∃ (φ : M →ₗ[A] (A ⧸ p.asIdeal)) (m₀ : M), φ m₀ ≠ 0 := by
  have : p.asIdeal.IsPrime := p.isPrime
  let D := A ⧸ p.asIdeal
  have : IsDomain D := Ideal.Quotient.isDomain p.asIdeal
  let Q := M ⧸ (p.asIdeal • (⊤ : Submodule A M))
  have hpQ : p ∈ Module.support A Q := by
    rw [Module.support_quotient p.asIdeal]
    exact ⟨hp, fun _ ha ↦ ha⟩
  have htor : Module.IsTorsionBySet A Q p.asIdeal := fun q a ↦ by
    obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    change Submodule.Quotient.mk (a.1 • m) = (0 : Q)
    rw [Submodule.Quotient.mk_eq_zero]
    exact Submodule.smul_mem_smul a.2 Submodule.mem_top
  let _ : Module D Q := htor.module
  have : IsScalarTower A D Q := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  have : Module.Finite D Q := Module.Finite.of_restrictScalars_finite A D Q
  let T : Submodule D Q :=
    { carrier := {q : Q | ∃ d : D, d ≠ 0 ∧ d • q = 0}
      zero_mem' := ⟨1, one_ne_zero, smul_zero 1⟩
      add_mem' := by
        rintro x y ⟨d₁, hd₁, hx⟩ ⟨d₂, hd₂, hy⟩
        refine ⟨d₁ * d₂, mul_ne_zero hd₁ hd₂, ?_⟩
        calc
          (d₁ * d₂) • (x + y) = d₂ • (d₁ • x) + d₁ • (d₂ • y) := by
            rw [smul_add, mul_comm d₁ d₂, mul_smul d₂ d₁ x, mul_comm d₂ d₁, mul_smul d₁ d₂ y]
          _ = 0 := by rw [hx, hy, smul_zero, smul_zero, add_zero]
      smul_mem' := by
        rintro c x ⟨d, hd, hx⟩
        refine ⟨d, hd, ?_⟩
        rw [smul_comm, hx, smul_zero] }
  have hex_notMem : ∃ q₀ : Q, q₀ ∉ T := by
    by_contra! h_all
    obtain ⟨m, g, hg⟩ := Module.Finite.exists_fin (R := A) (M := Q)
    have hkill_i : ∀ i : Fin m, ∃ s : A, s ∉ p.asIdeal ∧ s • g i = 0 := fun i ↦ by
      obtain ⟨d, hd0, hdg⟩ := h_all (g i)
      obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective d
      have hs : s ∉ p.asIdeal := fun hsp ↦ hd0 (Ideal.Quotient.eq_zero_iff_mem.mpr hsp)
      exact ⟨s, hs, hdg⟩
    choose s hs_notMem hs_kill using hkill_i
    let Sprod : A := ∏ i : Fin m, s i
    have hSprod_notMem : Sprod ∉ p.asIdeal :=
      p.asIdeal.primeCompl.prod_mem fun i _ ↦ hs_notMem i
    have hSprod_kill : ∀ q : Q, Sprod • q = 0 := fun q ↦ by
      have hq : q ∈ Submodule.span A (Set.range g) := hg ▸ Submodule.mem_top
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hq
      · rintro _ ⟨i, rfl⟩
        obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem s (Finset.mem_univ i)
        change Sprod • g i = 0
        dsimp only [Sprod]
        rw [hc, mul_comm, mul_smul, hs_kill i, smul_zero]
      · exact smul_zero Sprod
      · intro x y _ _ hx hy
        rw [smul_add, hx, hy, add_zero]
      · intro a x _ hx
        rw [smul_comm, hx, smul_zero]
    obtain ⟨q₁, hq₁⟩ := Module.mem_support_iff'.mp hpQ
    exact hq₁ Sprod hSprod_notMem (hSprod_kill q₁)
  obtain ⟨q₀, hq₀_notMem⟩ := hex_notMem
  let Q' := Q ⧸ T
  have hq₀_ne : T.mkQ q₀ ≠ 0 := fun h0 ↦ hq₀_notMem ((Submodule.Quotient.mk_eq_zero T).mp h0)
  have : NoZeroSMulDivisors D Q' := ⟨fun {c z} hcz ↦ by
    by_cases hc : c = 0
    · exact Or.inl hc
    · refine Or.inr ?_
      obtain ⟨q, rfl⟩ := Submodule.Quotient.mk_surjective T z
      change Submodule.Quotient.mk (c • q) = (0 : Q') at hcz
      rw [Submodule.Quotient.mk_eq_zero] at hcz
      obtain ⟨d, hd0, hdcq⟩ := hcz
      rw [← mul_smul] at hdcq
      exact (Submodule.Quotient.mk_eq_zero T).mpr ⟨d * c, mul_ne_zero hd0 hc, hdcq⟩⟩
  have : Module.IsTorsionFree D Q' := inferInstance
  obtain ⟨r, f, hf⟩ := Module.exists_injective_linearMap_fin_of_isTorsionFree (D := D) (M := Q')
  have hf_ne : f (T.mkQ q₀) ≠ 0 := fun h0 ↦ hq₀_ne (hf (h0.trans (map_zero f).symm))
  have hex_coord : ∃ i : Fin r, f (T.mkQ q₀) i ≠ 0 := by
    by_contra! hall0
    exact hf_ne (funext hall0)
  obtain ⟨i, hi_ne⟩ := hex_coord
  obtain ⟨m₀, rfl⟩ := Submodule.Quotient.mk_surjective (p.asIdeal • (⊤ : Submodule A M)) q₀
  let proj_i : (Fin r → D) →ₗ[D] D := LinearMap.proj i
  let ψD : Q →ₗ[D] D := proj_i.comp (f.comp T.mkQ)
  let φ : M →ₗ[A] D := (ψD.restrictScalars A).comp (p.asIdeal • (⊤ : Submodule A M)).mkQ
  exact ⟨φ, m₀, hi_ne⟩

/-- **Gruson's theorem for quotient-and-extension closed predicates on finite modules**:
Over a Noetherian ring `A`, if a predicate `P` on `ModuleCat.{u} A` holds on subsingletons, is
invariant under `A`-linear equivalences, and on finite `A`-modules is closed under quotients and
extensions, then `P M₀` for a finite `M₀` implies `P (ModuleCat.of A N)` for every finite `N` with
`Module.support A N ⊆ Module.support A M₀`. -/
private lemma prop_of_support_subset_of_quotient_of_extension [IsNoetherianRing A]
    (P : ModuleCat.{u} A → Prop)
    (hsub : ∀ X : Type u, [AddCommGroup X] → [Module A X] → [Subsingleton X] →
      P (ModuleCat.of A X))
    (hequiv : ∀ {X Y : Type u} [AddCommGroup X] [Module A X] [AddCommGroup Y] [Module A Y],
      (X ≃ₗ[A] Y) → P (ModuleCat.of A X) → P (ModuleCat.of A Y))
    (hquot : ∀ {X Y : Type u} [AddCommGroup X] [Module A X] [Module.Finite A X]
      [AddCommGroup Y] [Module A Y] (f : X →ₗ[A] Y),
      Function.Surjective f → P (ModuleCat.of A X) → P (ModuleCat.of A Y))
    (hext : ∀ {X₁ X₂ X₃ : Type u} [AddCommGroup X₁] [Module A X₁] [Module.Finite A X₁]
      [AddCommGroup X₂] [Module A X₂] [Module.Finite A X₂]
      [AddCommGroup X₃] [Module A X₃] [Module.Finite A X₃]
      (f : X₁ →ₗ[A] X₂) (g : X₂ →ₗ[A] X₃),
      Function.Injective f → Function.Surjective g → Function.Exact f g →
      P (ModuleCat.of A X₁) → P (ModuleCat.of A X₃) → P (ModuleCat.of A X₂))
    {M₀ : Type u} [AddCommGroup M₀] [Module A M₀] [Module.Finite A M₀]
    (hM₀ : P (ModuleCat.of A M₀)) :
    ∀ (N : Type u) [AddCommGroup N] [Module A N] [Module.Finite A N],
      Module.support A N ⊆ Module.support A M₀ → P (ModuleCat.of A N) := by
  have hfilt : ∀ {W : Set (PrimeSpectrum A)},
      (∀ p ∈ W, P (ModuleCat.of A (A ⧸ p.asIdeal))) →
      ∀ (N : Type u) [AddCommGroup N] [Module A N] [Module.Finite A N],
        Module.support A N ⊆ W → P (ModuleCat.of A N) := by
    intro W hW N _ _ hfin
    induction hfin using IsNoetherianRing.induction_on_isQuotientEquivQuotientPrime A with
    | subsingleton X => intro _; exact hsub X
    | quotient X p e =>
      intro hsupp
      have hpX : p ∈ Module.support A X := by
        rw [e.support_eq, Module.support_eq_zeroLocus, Ideal.annihilator_quotient]
        exact fun _ ha ↦ ha
      exact hequiv e.symm (hW p (hsupp hpX))
    | exact X₁ X₂ X₃ f g hf hg hfg ih₁ ih₃ =>
      intro hsupp
      exact hext f g hf hg hfg
        (ih₁ ((Module.support_subset_of_injective f hf).trans hsupp))
        (ih₃ ((Module.support_subset_of_surjective g hg).trans hsupp))
  have hprime : ∀ (I : Ideal A) (hI : I.IsPrime),
      (⟨I, hI⟩ : PrimeSpectrum A) ∈ Module.support A M₀ →
      P (ModuleCat.of A (A ⧸ I)) := by
    intro I
    refine WellFoundedGT.induction I
      (motive := fun J ↦ ∀ (hJ : J.IsPrime),
        (⟨J, hJ⟩ : PrimeSpectrum A) ∈ Module.support A M₀ → P (ModuleCat.of A (A ⧸ J)))
      fun J ih hJ hpJ ↦ ?_
    let p : PrimeSpectrum A := ⟨J, hJ⟩
    obtain ⟨φ, m₀, hm₀⟩ := exists_nonzero_linearMap_quotient_prime_of_mem_support hpJ
    let Img : Submodule A (A ⧸ J) := LinearMap.range φ
    let Cok := (A ⧸ J) ⧸ Img
    have : IsNoetherian A (A ⧸ J) := inferInstance
    have : Module.Finite A Img := inferInstance
    have : Module.Finite A Cok := inferInstance
    have hImg_P : P (ModuleCat.of A Img) := hquot φ.rangeRestrict φ.surjective_rangeRestrict hM₀
    obtain ⟨a₀, ha₀⟩ := Ideal.Quotient.mk_surjective (φ m₀)
    have ha₀_notMem : a₀ ∉ J := fun hmem ↦ hm₀ (ha₀ ▸ Ideal.Quotient.eq_zero_iff_mem.mpr hmem)
    have ha₀_ann : a₀ ∈ Module.annihilator A Cok := by
      rw [Module.mem_annihilator]
      intro c
      obtain ⟨d, rfl⟩ := Submodule.Quotient.mk_surjective Img c
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective d
      change Submodule.Quotient.mk (a₀ • Ideal.Quotient.mk J r) = (0 : Cok)
      rw [Submodule.Quotient.mk_eq_zero]
      have hmul : a₀ • Ideal.Quotient.mk J r = r • φ m₀ := by
        rw [← ha₀]
        change Ideal.Quotient.mk J (a₀ * r) = Ideal.Quotient.mk J (r * a₀)
        rw [mul_comm]
      rw [hmul, ← map_smul]
      exact ⟨r • m₀, rfl⟩
    let W_strict : Set (PrimeSpectrum A) :=
      {q : PrimeSpectrum A | J < q.asIdeal ∧ q ∈ Module.support A M₀}
    have hCok_supp : Module.support A Cok ⊆ W_strict := by
      intro q hq
      have hq_quot : q ∈ Module.support A (A ⧸ J) :=
        Module.support_subset_of_surjective Img.mkQ Img.mkQ_surjective hq
      have hJq : J ≤ q.asIdeal := by
        have hann := Module.annihilator_le_of_mem_support hq_quot
        rwa [Ideal.annihilator_quotient] at hann
      have ha₀_q : a₀ ∈ q.asIdeal :=
        IsConcreteLE.le_iff.mp (Module.annihilator_le_of_mem_support hq) ha₀_ann
      have hne : J ≠ q.asIdeal := fun heq ↦ ha₀_notMem (heq ▸ ha₀_q)
      exact ⟨lt_of_le_of_ne hJq hne, Module.mem_support_mono hJq hpJ⟩
    have hCok_P : P (ModuleCat.of A Cok) :=
      hfilt (W := W_strict) (fun q hq ↦ ih q.asIdeal hq.1 q.isPrime hq.2) Cok hCok_supp
    exact hext Img.subtype Img.mkQ Img.injective_subtype Img.mkQ_surjective
      (LinearMap.exact_subtype_mkQ Img) hImg_P hCok_P
  exact hfilt (fun p hp ↦ hprime p.asIdeal p.isPrime hp)

private lemma localCohomology_mem_of_surjective
    (S : ObjectProperty (ModuleCat.{u} A)) [S.IsSerreClass] (fa : Ideal A) (k : ℕ)
    {M N : ModuleCat.{u} A} (f : M ⟶ N) (hf : Function.Surjective f.hom)
    (hM : S ((localCohomology fa k).obj M))
    (hK : S ((localCohomology fa (k + 1)).obj (kerObj f))) :
    S ((localCohomology fa k).obj N) := by
  let sc : ShortComplex (ModuleCat.{u} A) :=
    ShortComplex.mk (kerSubtypeHom f) f (by ext x; exact LinearMap.mem_ker.mp x.2)
  have hsc : sc.ShortExact := shortComplex_shortExact_of_function_exact
    (LinearMap.ker f.hom).injective_subtype hf
    (fun y ↦ ⟨fun hy ↦ ⟨⟨y, hy⟩, rfl⟩, fun ⟨x, hx⟩ ↦ hx ▸ x.2⟩)
  exact prop_of_exact S (localCohomology.function_exact_map_g_δ fa hsc k) hM hK

private lemma localCohomology_mem_step_of_support_subset [IsNoetherianRing A]
    (S : ObjectProperty (ModuleCat.{u} A)) [S.IsSerreClass] (fa : Ideal A) (k : ℕ)
    (M : ModuleCat.{u} A) [Module.Finite A M]
    (hMk : S ((localCohomology fa k).obj M))
    (hstep : ∀ L : ModuleCat.{u} A, [Module.Finite A L] →
      Module.support A L ⊆ Module.support A M → S ((localCohomology fa (k + 1)).obj L)) :
    ∀ N : ModuleCat.{u} A, [Module.Finite A N] →
      Module.support A N ⊆ Module.support A M → S ((localCohomology fa k).obj N) := by
  let P : ModuleCat.{u} A → Prop := fun X ↦
    Module.support A X ⊆ Module.support A M ∧ S ((localCohomology fa k).obj X)
  have hN := prop_of_support_subset_of_quotient_of_extension P
    (fun X _ _ _ ↦ by
      have : Subsingleton ((localCohomology fa k).obj (ModuleCat.of A X)) :=
        ModuleCat.isZero_iff_subsingleton.mp
          ((localCohomology fa k).map_isZero (ModuleCat.isZero_of_subsingleton _))
      exact ⟨by simp, prop_of_subsingleton S ((localCohomology fa k).obj _)⟩)
    (fun {X Y} _ _ _ _ e hX ↦ ⟨by rw [← e.support_eq]; exact hX.1,
      prop_of_linearEquiv S (((localCohomology fa k).mapIso e.toModuleIso).toLinearEquiv) hX.2⟩)
    (fun {X Y} _ _ _ _ _ f hf hX ↦ by
      have hsuppY : Module.support A Y ⊆ Module.support A M :=
        (Module.support_subset_of_surjective f hf).trans hX.1
      have : IsNoetherian A X := inferInstance
      have : Module.Finite A (kerObj (ModuleCat.ofHom f)) := inferInstance
      have hsuppK : Module.support A (kerObj (ModuleCat.ofHom f)) ⊆ Module.support A M :=
        (Module.support_subset_of_injective (LinearMap.ker f).subtype
          (LinearMap.ker f).injective_subtype).trans hX.1
      exact ⟨hsuppY, localCohomology_mem_of_surjective S fa k (ModuleCat.ofHom f) hf hX.2
        (hstep (kerObj (ModuleCat.ofHom f)) hsuppK)⟩)
    (fun {X₁ X₂ X₃} _ _ _ _ _ _ _ _ _ f g hf hg hfg h₁ h₃ ↦ by
      have hsc := shortComplex_shortExact_of_function_exact hf hg hfg
      exact ⟨(Module.support_subset_union_of_exact hfg).trans (Set.union_subset h₁.1 h₃.1),
        prop_of_exact S (localCohomology.function_exact_map_f_map_g fa hsc k) h₁.2 h₃.2⟩)
    ⟨subset_rfl, hMk⟩
  exact fun N _ hsupp ↦ (hN N hsupp).2

/-- **Aghapournahr–Melkersson Theorem 3.1 (`\cite[Theorem 3.1]{AMel}`, `main.tex:124-125`)**:
Over a Noetherian ring `A`, for any Serre class `S` of `ModuleCat.{u} A`, ideal `fa`, integer
`n : ℕ`, and finitely generated `A`-modules `M, N` with `Supp_A(N) ⊆ Supp_A(M)`, if
`H^i_fa(M) ∈ S` for all `i ≥ n`, then `H^i_fa(N) ∈ S` for all `i ≥ n`. -/
theorem localCohomology_mem_ge_of_support_subset [IsNoetherianRing A]
    (S : ObjectProperty (ModuleCat.{u} A)) [S.IsSerreClass] (fa : Ideal A) {n : ℕ}
    {M N : ModuleCat.{u} A} [Module.Finite A M] [Module.Finite A N]
    (hsupp : Module.support A N ⊆ Module.support A M)
    (hM : ∀ i ≥ n, S ((localCohomology fa i).obj M)) :
    ∀ i ≥ n, S ((localCohomology fa i).obj N) := by
  obtain ⟨r, f, hf⟩ :=
    Submodule.fg_iff_exists_fin_generating_family.mp (IsNoetherian.noetherian fa)
  have hvan : ∀ (L : ModuleCat.{u} A) (i : ℕ), i > r → S ((localCohomology fa i).obj L) := by
    intro L i hi
    have hzero : IsZero ((localCohomology.cechCohomology f i).obj L) :=
      localCohomology.isZero_cechCohomology_of_card_lt f (by simpa using hi) L
    have hiso := (localCohomology.isoCechOfSpanEq f hf i).app L
    have : Subsingleton ((localCohomology fa i).obj L) :=
      ModuleCat.isZero_iff_subsingleton.mp (hzero.of_iso hiso)
    exact prop_of_subsingleton S _
  have hdown : ∀ (d : ℕ) (i : ℕ), i ≥ n → i + d > r →
      ∀ (L : ModuleCat.{u} A) [Module.Finite A L],
        Module.support A L ⊆ Module.support A M → S ((localCohomology fa i).obj L) := by
    intro d
    induction d with
    | zero =>
      intro i _ hir L _ _
      exact hvan L i (by omega)
    | succ d ih =>
      intro i hin hird L _ hsuppL
      exact localCohomology_mem_step_of_support_subset S fa i M (hM i hin)
        (fun K _ hsuppK ↦ ih (i + 1) (by omega) (by omega) K hsuppK) L hsuppL
  intro i hin
  exact hdown (r + 1) i hin (by omega) N hsupp

end GrusonAndSupportTransfer

section ModIdealQuotientTransfer

variable {A : Type u} [CommRing A]

private lemma exists_fin_sum_smul_of_mem_span_smul_top {Y : Type u} [AddCommGroup Y] [Module A Y]
    {r : ℕ} (b : Fin r → A) {y : Y}
    (hy : y ∈ Submodule.span A (Set.range b) • (⊤ : Submodule A Y)) :
    ∃ v : Fin r → Y, (∑ j : Fin r, b j • v j) = y := by
  refine Submodule.smul_induction_on hy (fun a ha w _ ↦ ?_) (fun _ _ ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩ ↦ ?_)
  · refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
    · rintro _ ⟨j, rfl⟩
      classical
      refine ⟨Pi.single j w, ?_⟩
      rw [Finset.sum_eq_single j
        (fun k _ hkj ↦ by rw [Pi.single_eq_of_ne hkj, smul_zero])
        (fun hj ↦ absurd (Finset.mem_univ j) hj), Pi.single_eq_same]
    · exact ⟨0, by simp⟩
    · intro x₁ x₂ _ _ ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩
      refine ⟨v₁ + v₂, ?_⟩
      simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib, hv₁, hv₂, add_smul]
    · intro c x₁ _ ⟨v₁, hv₁⟩
      refine ⟨c • v₁, ?_⟩
      calc
        (∑ j : Fin r, b j • (c • v₁ j)) = c • ∑ j : Fin r, b j • v₁ j := by
          rw [Finset.smul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ smul_comm (b j) c (v₁ j)
        _ = (c • x₁) • w := by rw [hv₁, smul_eq_mul, mul_smul]
  · refine ⟨v₁ + v₂, ?_⟩
    simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib, hv₁, hv₂]

/-- Over a Noetherian ring `A`, for any submodule `I ≤ Y`, if `Y ⧸ I ∈ S` and `Y / fb Y ∈ S`,
then `I / fb I ∈ S`. -/
private lemma modIdealQuotObj_mem_of_submodule [IsNoetherianRing A]
    (S : ObjectProperty (ModuleCat.{u} A)) [S.IsSerreClass] (fb : Ideal A)
    {Y : Type u} [AddCommGroup Y] [Module A Y] (I : Submodule A Y)
    (hC : S (ModuleCat.of A (Y ⧸ I)))
    (hY : S (modIdealQuotObj fb (ModuleCat.of A Y))) :
    S (modIdealQuotObj fb (ModuleCat.of A I)) := by
  let C := Y ⧸ I
  let q : Y →ₗ[A] C := I.mkQ
  obtain ⟨r, b, hb⟩ :=
    Submodule.fg_iff_exists_fin_generating_family.mp (IsNoetherian.noetherian fb)
  let sumMap : (Fin r → Y) →ₗ[A] Y :=
    { toFun := fun v ↦ ∑ j : Fin r, b j • v j
      map_add' := fun u v ↦ by simp [smul_add, Finset.sum_add_distrib]
      map_smul' := fun c v ↦ by
        dsimp only [RingHom.id_apply]
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ smul_comm (b j) c (v j) }
  let P : Submodule A (Fin r → Y) := I.comap sumMap
  let α₀ : P →ₗ[A] I :=
    { toFun := fun v ↦ ⟨sumMap v.1, v.2⟩
      map_add' := fun u v ↦ Subtype.ext (map_add sumMap u.1 v.1)
      map_smul' := fun c v ↦ Subtype.ext (map_smul sumMap c v.1) }
  let α : P →ₗ[A] (I ⧸ (fb • (⊤ : Submodule A I))) := (fb • (⊤ : Submodule A I)).mkQ.comp α₀
  let β : P →ₗ[A] (Fin r → C) :=
    { toFun := fun v j ↦ q (v.1 j)
      map_add' := fun u v ↦ by ext j; exact map_add q (u.1 j) (v.1 j)
      map_smul' := fun c v ↦ by ext j; exact map_smul q c (v.1 j) }
  have hker_le : LinearMap.ker β ≤ LinearMap.ker α := by
    intro v hv
    have hex_j : ∀ j : Fin r, v.1 j ∈ I := fun j ↦ by
      have hvj : q (v.1 j) = 0 := congrFun hv j
      exact (Submodule.Quotient.mk_eq_zero I).mp hvj
    let x : Fin r → I := fun j ↦ ⟨v.1 j, hex_j j⟩
    have hα₀ : α₀ v = ∑ j : Fin r, b j • x j := by
      apply Subtype.ext
      change (∑ j : Fin r, b j • v.1 j) = ↑(∑ j : Fin r, b j • x j)
      rw [Submodule.coe_sum]
      rfl
    rw [LinearMap.mem_ker]
    change Submodule.Quotient.mk (α₀ v) = (0 : I ⧸ (fb • (⊤ : Submodule A I)))
    rw [hα₀, Submodule.Quotient.mk_eq_zero]
    refine Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem_smul ?_ Submodule.mem_top
    rw [← hb]
    exact Submodule.subset_span ⟨j, rfl⟩
  let hbar : (I ⧸ (fb • (⊤ : Submodule A I))) →ₗ[A] (Y ⧸ (fb • (⊤ : Submodule A Y))) :=
    Submodule.mapQ (fb • ⊤) (fb • ⊤) I.subtype (by
      intro x hx
      refine Submodule.smul_induction_on hx (fun a ha z _ ↦ ?_) (fun _ _ h₁ h₂ ↦ ?_)
      · change a • z.1 ∈ fb • (⊤ : Submodule A Y)
        exact Submodule.smul_mem_smul ha Submodule.mem_top
      · exact Submodule.add_mem _ h₁ h₂)
  have hker_hbar_le : LinearMap.ker hbar ≤ LinearMap.range α := by
    intro z hz
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective (fb • (⊤ : Submodule A I)) z
    change Submodule.Quotient.mk x.1 = (0 : Y ⧸ (fb • (⊤ : Submodule A Y))) at hz
    rw [Submodule.Quotient.mk_eq_zero, ← hb] at hz
    obtain ⟨v, hv⟩ := exists_fin_sum_smul_of_mem_span_smul_top b hz
    have hvP : v ∈ P := by
      change sumMap v ∈ I
      have hsum : sumMap v = x.1 := hv
      rw [hsum]
      exact x.2
    refine ⟨⟨v, hvP⟩, ?_⟩
    have hα₀_eq : α₀ ⟨v, hvP⟩ = x := Subtype.ext hv
    change Submodule.Quotient.mk (α₀ ⟨v, hvP⟩) = Submodule.Quotient.mk x
    rw [hα₀_eq]
  have hPiC : S (ModuleCat.of A (Fin r → C)) := prop_pi_fin S hC r
  have hImβ : S (ModuleCat.of A (LinearMap.range β)) :=
    prop_of_injective S (LinearMap.range β).injective_subtype hPiC
  have hImα : S (ModuleCat.of A (LinearMap.range α)) := by
    let pMap : (P ⧸ LinearMap.ker β) →ₗ[A] (P ⧸ LinearMap.ker α) := Submodule.factor hker_le
    have hpMap : Function.Surjective pMap := Submodule.factor_surjective hker_le
    have hQβ : S (ModuleCat.of A (P ⧸ LinearMap.ker β)) :=
      prop_of_linearEquiv S β.quotKerEquivRange.symm hImβ
    exact prop_of_linearEquiv S α.quotKerEquivRange (prop_of_surjective S hpMap hQβ)
  have hKerHbar : S (ModuleCat.of A (LinearMap.ker hbar)) :=
    prop_of_injective S (Submodule.inclusion_injective hker_hbar_le) hImα
  have hImHbar : S (ModuleCat.of A (LinearMap.range hbar)) :=
    prop_of_injective S (LinearMap.range hbar).injective_subtype hY
  have hQuotKer : S (ModuleCat.of A ((I ⧸ (fb • (⊤ : Submodule A I))) ⧸ LinearMap.ker hbar)) :=
    prop_of_linearEquiv S hbar.quotKerEquivRange.symm hImHbar
  exact (prop_iff_submodule_and_quotient S (LinearMap.ker hbar)).mpr ⟨hKerHbar, hQuotKer⟩

/-- Over a Noetherian ring `A`, if `f : X ⟶ Y` has `Ker(f) ∈ S`, `Coker(f) ∈ S`, and
`Y / fb Y ∈ S`, then `X / fb X ∈ S` (`main.tex:131-137`). -/
private lemma modIdealQuotObj_mem_of_ker_of_coker [IsNoetherianRing A]
    (S : ObjectProperty (ModuleCat.{u} A)) [S.IsSerreClass] (fb : Ideal A)
    {X Y : ModuleCat.{u} A} (f : X ⟶ Y)
    (hker : S (kerObj f)) (hcoker : S (cokerObj f))
    (hY : S (modIdealQuotObj fb Y)) :
    S (modIdealQuotObj fb X) := by
  let I := imObj f
  have hI : S (modIdealQuotObj fb I) :=
    modIdealQuotObj_mem_of_submodule S fb (LinearMap.range f.hom) hcoker hY
  let g : X →ₗ[A] I := f.hom.rangeRestrict
  have hg_surj : Function.Surjective g := f.hom.surjective_rangeRestrict
  let kMap : LinearMap.ker f.hom →ₗ[A] modIdealQuotObj fb X :=
    (fb • (⊤ : Submodule A X)).mkQ.comp (LinearMap.ker f.hom).subtype
  let gbar : modIdealQuotObj fb X →ₗ[A] modIdealQuotObj fb I :=
    Submodule.mapQ (fb • ⊤) (fb • ⊤) g (by
      intro x hx
      refine Submodule.smul_induction_on hx (fun a ha z _ ↦ ?_) (fun _ _ h₁ h₂ ↦ ?_)
      · change g (a • z) ∈ fb • (⊤ : Submodule A I)
        rw [map_smul]
        exact Submodule.smul_mem_smul ha Submodule.mem_top
      · exact Submodule.add_mem _ h₁ h₂)
  have hex : Function.Exact kMap gbar := by
    intro q
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective (fb • (⊤ : Submodule A X)) q
    constructor
    · intro hgx
      change Submodule.Quotient.mk (g x) = (0 : modIdealQuotObj fb I) at hgx
      rw [Submodule.Quotient.mk_eq_zero] at hgx
      have hlift : ∀ w ∈ fb • (⊤ : Submodule A I),
          ∃ x' ∈ fb • (⊤ : Submodule A X), g x' = w := by
        intro w hw
        refine Submodule.smul_induction_on hw (fun a ha y _ ↦ ?_)
          (fun _ _ ⟨x₁, hx₁, hg₁⟩ ⟨x₂, hx₂, hg₂⟩ ↦ ?_)
        · obtain ⟨x₀, rfl⟩ := hg_surj y
          exact ⟨a • x₀, Submodule.smul_mem_smul ha Submodule.mem_top, map_smul g a x₀⟩
        · exact ⟨x₁ + x₂, Submodule.add_mem _ hx₁ hx₂, by rw [map_add, hg₁, hg₂]⟩
      obtain ⟨x', hx'_mem, hx'_eq⟩ := hlift (g x) hgx
      have hdiff_ker : x - x' ∈ LinearMap.ker f.hom := by
        rw [LinearMap.mem_ker]
        have hdiff_g : g (x - x') = 0 := by rw [map_sub, hx'_eq, sub_self]
        exact congrArg Subtype.val hdiff_g
      refine ⟨⟨x - x', hdiff_ker⟩, ?_⟩
      change Submodule.Quotient.mk (x - x') = Submodule.Quotient.mk x
      rw [Submodule.Quotient.eq, sub_sub_cancel_left]
      exact Submodule.neg_mem _ hx'_mem
    · rintro ⟨⟨k, hk⟩, hkq⟩
      rw [← hkq]
      change Submodule.Quotient.mk (g k) = (0 : modIdealQuotObj fb I)
      have hgk : g k = 0 := Subtype.ext hk
      rw [hgk, Submodule.Quotient.mk_zero]
  exact prop_of_exact S hex hker hI

end ModIdealQuotientTransfer

section MainSerreQuotientResults

variable {A : Type u} [CommRing A]

/-- **Theorem 2.1 (`\label{P:loc/aloc}`, `main.tex:114-156`)**:
Let `S` be a Serre subcategory of `ModuleCat.{u} A` over a Noetherian ring `A`. Let `M` be a
finite `A`-module and `fa` an ideal of `A` such that `H^i_fa(M)` belongs to `S` for all `i > n`.
If `fb` is an ideal of `A` such that `H^n_fa(M / fb M)` belongs to `S`, then
`H^n_fa(M) / fb H^n_fa(M)` belongs to `S`. -/
theorem localCohomologyQuotObj_mem_of_modIdealQuotObj [IsNoetherianRing A]
    (S : ObjectProperty (ModuleCat.{u} A)) [S.IsSerreClass] (fa fb : Ideal A) (n : ℕ)
    (M : ModuleCat.{u} A) [Module.Finite A M]
    (hgt : ∀ i > n, S ((localCohomology fa i).obj M))
    (hmod : S ((localCohomology fa n).obj (modIdealQuotObj fb M))) :
    S (localCohomologyQuotObj fa fb n M) := by
  by_contra hnot
  have hNoethM : IsNoetherian A M := inferInstance
  let badSet : Set (Submodule A M) :=
    {N : Submodule A M | ¬ S (localCohomologyQuotObj fa fb n (ModuleCat.of A (M ⧸ N)))}
  have hbot_mem : (⊥ : Submodule A M) ∈ badSet := by
    intro hbot_S
    let eBot : (M ⧸ (⊥ : Submodule A M)) ≃ₗ[A] M := Submodule.quotEquivOfEqBot ⊥ rfl
    let eHn := ((localCohomology fa n).mapIso eBot.toModuleIso).toLinearEquiv
    let eQuot : localCohomologyQuotObj fa fb n (ModuleCat.of A (M ⧸ (⊥ : Submodule A M))) ≃ₗ[A]
        localCohomologyQuotObj fa fb n M :=
      Submodule.Quotient.equiv _ _ eHn (by
        ext y
        constructor
        · rintro ⟨x, hx, rfl⟩
          refine Submodule.smul_induction_on hx (fun a ha z _ ↦ ?_) (fun _ _ h₁ h₂ ↦ ?_)
          · rw [map_smul]
            exact Submodule.smul_mem_smul ha Submodule.mem_top
          · rw [map_add]
            exact Submodule.add_mem _ h₁ h₂
        · intro hy
          refine ⟨eHn.symm y, ?_, eHn.apply_symm_apply y⟩
          refine Submodule.smul_induction_on hy (fun a ha z _ ↦ ?_) (fun _ _ h₁ h₂ ↦ ?_)
          · rw [map_smul]
            exact Submodule.smul_mem_smul ha Submodule.mem_top
          · rw [map_add]
            exact Submodule.add_mem _ h₁ h₂)
    exact hnot (prop_of_linearEquiv S eQuot hbot_S)
  obtain ⟨N, hN_bad, hN_max⟩ :=
    (set_has_maximal_iff_noetherian.mpr hNoethM) badSet ⟨⊥, hbot_mem⟩
  -- For every finite module `K` with `Supp_A(K) ⊆ Supp_A(M)`, `H^i_fa(K) ∈ S` for all `i > n`.
  have hgt_supp : ∀ (K : ModuleCat.{u} A) [Module.Finite A K],
      Module.support A K ⊆ Module.support A M → ∀ i > n, S ((localCohomology fa i).obj K) :=
    fun K _ hsuppK i hi ↦
      localCohomology_mem_ge_of_support_subset S fa (n := n + 1) hsuppK
        (fun j hj ↦ hgt j (by omega)) i (by omega)
  -- For `M / fb M`, `H^i_fa(M / fb M) ∈ S` for all `i ≥ n`!
  have hge_Mmod : ∀ i ≥ n, S ((localCohomology fa i).obj (modIdealQuotObj fb M)) := by
    intro i hi
    rcases eq_or_lt_of_le hi with rfl | hlt
    · exact hmod
    · exact hgt_supp (modIdealQuotObj fb M)
        (Module.support_subset_of_surjective _ (modIdealQuotMk_surjective fb M)) i hlt
  -- Step 1 (`main.tex:123-137`): Show `fb.powerTorsion (M ⧸ N) = ⊥`.
  let P_MN : Submodule A (M ⧸ N) := fb.powerTorsion (M ⧸ N)
  have hP_supp : Module.support A (ModuleCat.of A P_MN) ⊆
      Module.support A (modIdealQuotObj fb M) := by
    change Module.support A P_MN ⊆ Module.support A (M ⧸ (fb • (⊤ : Submodule A M)))
    rw [Module.support_quotient fb]
    have h1 : Module.support A P_MN ⊆ Module.support A M :=
      (Module.support_subset_of_injective P_MN.subtype P_MN.injective_subtype).trans
        (Module.support_subset_of_surjective N.mkQ N.mkQ_surjective)
    have hpt_self : fb.powerTorsion P_MN = ⊤ := by
      rw [Ideal.powerTorsion_eq_primaryComponent (I := fb),
        show P_MN = fb.primaryComponent (M ⧸ N) from
          Ideal.powerTorsion_eq_primaryComponent fb (M ⧸ N)]
      exact Ideal.primaryComponent_primaryComponent_eq_top fb
    exact Set.subset_inter h1 (support_subset_zeroLocus_of_powerTorsion_eq_top hpt_self)
  have : IsNoetherian A (M ⧸ N) := inferInstance
  have : Module.Finite A P_MN := inferInstance
  have hP_ge : ∀ i ≥ n, S ((localCohomology fa i).obj (ModuleCat.of A P_MN)) :=
    localCohomology_mem_ge_of_support_subset S fa hP_supp hge_Mmod
  let L : Submodule A M := P_MN.comap N.mkQ
  have hNL : N ≤ L := fun m hm ↦ by
    change N.mkQ m ∈ P_MN
    rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero N).mpr hm]
    exact P_MN.zero_mem
  have hP_bot : P_MN = ⊥ := by
    have hNL_eq : N = L := by
      by_contra hne
      have hlt : N < L := lt_of_le_of_ne hNL hne
      have hL_good : S (localCohomologyQuotObj fa fb n (ModuleCat.of A (M ⧸ L))) := by
        by_contra hL_bad
        exact hN_max L hL_bad hlt
      let qNL : (M ⧸ N) →ₗ[A] (M ⧸ L) := Submodule.factor hNL
      have hker_qNL : LinearMap.ker qNL = P_MN := by
        ext z
        obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective N z
        change Submodule.Quotient.mk m = (0 : M ⧸ L) ↔ Submodule.Quotient.mk m ∈ P_MN
        rw [Submodule.Quotient.mk_eq_zero]
        rfl
      let scNL := ShortComplex.mk (ModuleCat.ofHom P_MN.subtype) (ModuleCat.ofHom qNL) (by
        ext w
        have hw' : w.1 ∈ LinearMap.ker qNL := by
          rw [hker_qNL]
          exact w.2
        exact LinearMap.mem_ker.mp hw')
      have hscNL : scNL.ShortExact := shortComplex_shortExact_of_function_exact
        P_MN.injective_subtype (Submodule.factor_surjective hNL)
        (fun z ↦ ⟨fun hz ↦ ⟨⟨z, by rwa [← hker_qNL]⟩, rfl⟩,
          fun ⟨w, hw⟩ ↦ by
            rw [← hw]
            change w.1 ∈ LinearMap.ker qNL
            rw [hker_qNL]
            exact w.2⟩)
      let f_lc := (localCohomology fa n).map scNL.g
      have hker_f : S (kerObj f_lc) :=
        kerObj_mem_of_exact_left S
          (localCohomology.function_exact_map_f_map_g fa hscNL n) (hP_ge n le_rfl)
      have hcoker_f : S (cokerObj f_lc) :=
        cokerObj_mem_of_exact_right S
          (localCohomology.function_exact_map_g_δ fa hscNL n) (hP_ge (n + 1) (Nat.le_succ n))
      exact hN_bad (modIdealQuotObj_mem_of_ker_of_coker S fb f_lc hker_f hcoker_f hL_good)
    rw [Submodule.eq_bot_iff]
    intro z hz
    obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective N z
    have hmL : m ∈ L := hz
    rw [← hNL_eq] at hmL
    exact (Submodule.Quotient.mk_eq_zero N).mpr hmL
  -- Step 2 (`main.tex:138-155`): Choose an `(M ⧸ N)`-regular element `x ∈ fb`!
  have htors_bot : Submodule.torsionBySet A (M ⧸ N) fb = ⊥ :=
    eq_bot_iff.mpr ((fb.torsionBySet_le_powerTorsion (M ⧸ N)).trans hP_bot.le)
  obtain ⟨x, hxfb, hx_reg⟩ :=
    (fb.one_le_depth_iff_exists_isSMulRegular (ModuleCat.of A (M ⧸ N))).mp
      ((fb.one_le_depth_iff_torsionBySet_eq_bot (ModuleCat.of A (M ⧸ N))).mpr htors_bot)
  let Nx : Submodule A M := N ⊔ (Ideal.span ({x} : Set A) • ⊤)
  have hlt_Nx : N < Nx := by
    refine lt_of_le_of_ne le_sup_left fun hEq ↦ ?_
    have hsub_MN : Subsingleton (M ⧸ N) := subsingleton_of_forall_eq 0 fun z ↦ by
      obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective N z
      have hxm : x • m ∈ Nx := Submodule.mem_sup_right
        (Submodule.smul_mem_smul (Ideal.mem_span_singleton_self x) Submodule.mem_top)
      rw [← hEq] at hxm
      have hx0 : x • (Submodule.Quotient.mk m : M ⧸ N) = x • (0 : M ⧸ N) := by
        rw [smul_zero]
        exact (Submodule.Quotient.mk_eq_zero N).mpr hxm
      exact hx_reg hx0
    have : Subsingleton (localCohomologyQuotObj fa fb n (ModuleCat.of A (M ⧸ N))) := by
      have : Subsingleton ((localCohomology fa n).obj (ModuleCat.of A (M ⧸ N))) :=
        ModuleCat.isZero_iff_subsingleton.mp
          ((localCohomology fa n).map_isZero (ModuleCat.isZero_of_subsingleton _))
      infer_instance
    exact hN_bad (prop_of_subsingleton S _)
  have hNx_good : S (localCohomologyQuotObj fa fb n (ModuleCat.of A (M ⧸ Nx))) := by
    by_contra hNx_bad
    exact hN_max Nx hNx_bad hlt_Nx
  -- Build the exact sequence `0 → M ⧸ N →[·x] M ⧸ N → M ⧸ Nx → 0` (`main.tex:139-143`)!
  let mx_MN : (M ⧸ N) →ₗ[A] (M ⧸ N) := DistribSMul.toLinearMap A (M ⧸ N) x
  let qNx : (M ⧸ N) →ₗ[A] (M ⧸ Nx) := Submodule.factor le_sup_left
  have hex_x : Function.Exact mx_MN qNx := by
    intro z
    obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective N z
    change Submodule.Quotient.mk m = (0 : M ⧸ Nx) ↔
      ∃ w : M ⧸ N, x • w = Submodule.Quotient.mk m
    rw [Submodule.Quotient.mk_eq_zero]
    constructor
    · intro hmNx
      obtain ⟨n₁, hn₁, n₂, hn₂, rfl⟩ := Submodule.mem_sup.mp hmNx
      have hex_m' : ∃ m' : M, n₂ - x • m' ∈ N := by
        refine Submodule.smul_induction_on hn₂ (fun a ha y _ ↦ ?_)
          (fun u₁ u₂ ⟨m₁, hm₁⟩ ⟨m₂, hm₂⟩ ↦ ?_)
        · obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp ha
          refine ⟨r • y, ?_⟩
          rw [mul_comm r x, mul_smul, sub_self]
          exact N.zero_mem
        · refine ⟨m₁ + m₂, ?_⟩
          have heq_sub : (u₁ + u₂) - x • (m₁ + m₂) = (u₁ - x • m₁) + (u₂ - x • m₂) := by
            rw [smul_add]
            abel
          rw [heq_sub]
          exact N.add_mem hm₁ hm₂
      obtain ⟨m', hm'⟩ := hex_m'
      refine ⟨Submodule.Quotient.mk m', ?_⟩
      change Submodule.Quotient.mk (x • m') = Submodule.Quotient.mk (n₁ + n₂)
      rw [Submodule.Quotient.eq]
      have hdiff : x • m' - (n₁ + n₂) = -(n₁ + (n₂ - x • m')) := by abel
      rw [hdiff]
      exact N.neg_mem (N.add_mem hn₁ hm')
    · rintro ⟨w, hw⟩
      obtain ⟨m', rfl⟩ := Submodule.Quotient.mk_surjective N w
      change Submodule.Quotient.mk (x • m') = Submodule.Quotient.mk m at hw
      rw [Submodule.Quotient.eq] at hw
      have hm_eq : m = -(x • m' - m) + x • m' := by abel
      rw [hm_eq]
      exact Submodule.add_mem _ (Submodule.mem_sup_left (N.neg_mem hw))
        (Submodule.mem_sup_right
          (Submodule.smul_mem_smul (Ideal.mem_span_singleton_self x) Submodule.mem_top))
  have hsc_x := shortComplex_shortExact_of_function_exact (f := mx_MN) (g := qNx)
    (fun y₁ y₂ hxy ↦ hx_reg hxy) (Submodule.factor_surjective le_sup_left) hex_x
  -- Apply `localCohomology fa` to `hsc_x`:
  -- `H^n(M/N) →[·x] H^n(M/N) →[g_lc] H^n(M/Nx) → H^{n+1}(M/N)`.
  let Hn := (localCohomology fa n).obj (ModuleCat.of A (M ⧸ N))
  let Hn_x := (localCohomology fa n).obj (ModuleCat.of A (M ⧸ Nx))
  let g_lc : Hn ⟶ Hn_x := (localCohomology fa n).map (ModuleCat.ofHom qNx)
  have hf_lc_eq : (localCohomology fa n).map (ModuleCat.ofHom mx_MN) = x • 𝟙 Hn := by
    have hmx_id : ModuleCat.ofHom mx_MN = x • 𝟙 (ModuleCat.of A (M ⧸ N)) := by ext; rfl
    rw [hmx_id, Functor.map_smul, CategoryTheory.Functor.map_id]
  have hHn1_S : S ((localCohomology fa (n + 1)).obj (ModuleCat.of A (M ⧸ N))) :=
    hgt_supp (ModuleCat.of A (M ⧸ N))
      (Module.support_subset_of_surjective N.mkQ N.mkQ_surjective) (n + 1) (Nat.lt_succ_self n)
  have hcoker_g : S (cokerObj g_lc) :=
    cokerObj_mem_of_exact_right S (localCohomology.function_exact_map_g_δ fa hsc_x n) hHn1_S
  -- Notice `Im(x • 𝟙 Hn) ≤ fb • ⊤` since `x ∈ fb`, so `Ker(g_lc) = Im(x • 𝟙 Hn)` maps to `0`
  -- in `Hn / fb Hn`! More directly, `Hn / x Hn ≃ₗ[A] Im(g_lc)` and `Im(g_lc) / fb Im(g_lc) ∈ S`!
  have hIm_g_quot : S (modIdealQuotObj fb (imObj g_lc)) :=
    modIdealQuotObj_mem_of_submodule S fb (LinearMap.range g_lc.hom) hcoker_g hNx_good
  -- Since `Ker(g_lc.hom) = LinearMap.range (x • 𝟙 Hn).hom ≤ fb • ⊤`, `Hn / fb Hn` is a quotient of
  -- `Hn / Ker(g_lc.hom) / fb (...) ≃ Im(g_lc) / fb Im(g_lc)`!
  have hker_le_fb : LinearMap.ker g_lc.hom ≤ fb • (⊤ : Submodule A Hn) := by
    have hex_fg := localCohomology.function_exact_map_f_map_g fa hsc_x n
    intro y hy
    obtain ⟨w, rfl⟩ := (hex_fg y).mp hy
    change ((localCohomology fa n).map (ModuleCat.ofHom mx_MN)).hom w ∈ fb • ⊤
    rw [hf_lc_eq]
    exact Submodule.smul_mem_smul hxfb Submodule.mem_top
  let ψ₁ : (Hn ⧸ LinearMap.ker g_lc.hom) →ₗ[A]
      localCohomologyQuotObj fa fb n (ModuleCat.of A (M ⧸ N)) :=
    (LinearMap.ker g_lc.hom).liftQ (fb • (⊤ : Submodule A Hn)).mkQ
      (by rwa [Submodule.ker_mkQ])
  let ψ₂ : imObj g_lc →ₗ[A] localCohomologyQuotObj fa fb n (ModuleCat.of A (M ⧸ N)) :=
    ψ₁.comp g_lc.hom.quotKerEquivRange.symm.toLinearMap
  have hψ₂_kill : fb • (⊤ : Submodule A (imObj g_lc)) ≤ LinearMap.ker ψ₂ := by
    intro u hu
    refine Submodule.smul_induction_on hu (fun b hb v _ ↦ ?_) (fun _ _ h₁ h₂ ↦ ?_)
    · obtain ⟨y, hy⟩ := v.2
      rw [LinearMap.mem_ker, map_smul]
      have hv_eq : g_lc.hom.quotKerEquivRange.symm v = Submodule.Quotient.mk y :=
        g_lc.hom.quotKerEquivRange.injective (by
          rw [g_lc.hom.quotKerEquivRange.apply_symm_apply]
          exact Subtype.ext hy.symm)
      have hψ₂_v : ψ₂ v = Submodule.Quotient.mk y := by
        change ψ₁ (g_lc.hom.quotKerEquivRange.symm v) = Submodule.Quotient.mk y
        rw [hv_eq]
        rfl
      rw [hψ₂_v]
      change Submodule.Quotient.mk (b • y) =
        (0 : localCohomologyQuotObj fa fb n (ModuleCat.of A (M ⧸ N)))
      rw [Submodule.Quotient.mk_eq_zero]
      exact Submodule.smul_mem_smul hb Submodule.mem_top
    · exact (LinearMap.ker ψ₂).add_mem h₁ h₂
  let π_im : modIdealQuotObj fb (imObj g_lc) →ₗ[A]
      localCohomologyQuotObj fa fb n (ModuleCat.of A (M ⧸ N)) :=
    (fb • (⊤ : Submodule A (imObj g_lc))).liftQ ψ₂ hψ₂_kill
  have hπ_surj : Function.Surjective π_im := by
    intro q
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective (fb • (⊤ : Submodule A Hn)) q
    let v : imObj g_lc := ⟨g_lc.hom y, ⟨y, rfl⟩⟩
    refine ⟨Submodule.Quotient.mk v, ?_⟩
    have hv_eq : g_lc.hom.quotKerEquivRange.symm v = Submodule.Quotient.mk y :=
      g_lc.hom.quotKerEquivRange.injective (by
        rw [g_lc.hom.quotKerEquivRange.apply_symm_apply]
        rfl)
    change ψ₁ (g_lc.hom.quotKerEquivRange.symm v) = Submodule.Quotient.mk y
    rw [hv_eq]
    rfl
  exact hN_bad (prop_of_surjective S hπ_surj hIm_g_quot)

/-- **Corollary 2.2 (`\label{T:H/bH}`, `main.tex:157-164`)**:
Let `fa` and `fb` be ideals of a Noetherian ring `A`, and `M` a finite `A`-module. If `H^i_fa(M)`
is Artinian for all `i > n` and `H^n_fa(M / fb M)` is Artinian, then `H^n_fa(M) / fb H^n_fa(M)` is
Artinian. -/
theorem isArtinian_localCohomologyQuotObj [IsNoetherianRing A] (fa fb : Ideal A) (n : ℕ)
    (M : ModuleCat.{u} A) [Module.Finite A M]
    (hgt : ∀ i > n, IsArtinian A ((localCohomology fa i).obj M))
    (hmod : IsArtinian A ((localCohomology fa n).obj (modIdealQuotObj fb M))) :
    IsArtinian A (localCohomologyQuotObj fa fb n M) :=
  localCohomologyQuotObj_mem_of_modIdealQuotObj (ModuleCat.isArtinianProperty A) fa fb n M hgt hmod

/-- **Corollary 2.3 (`\label{C:H/bH}`, `main.tex:165-172`)**:
Let `fa` and `fb` be ideals of a Noetherian ring `A` such that `A ⧸ (fa ⊔ fb)` is Artinian, and let
`M` be a finite `A`-module. If `H^i_fa(M)` is Artinian for all `i > n`, then
`H^n_fa(M) / fb H^n_fa(M)` is Artinian. -/
theorem isArtinian_localCohomologyQuotObj_of_isArtinianRing_quotient_sup [IsNoetherianRing A]
    {fa fb : Ideal A} (hart : IsArtinianRing (A ⧸ (fa ⊔ fb))) (n : ℕ)
    (M : ModuleCat.{u} A) [Module.Finite A M]
    (hgt : ∀ i > n, IsArtinian A ((localCohomology fa i).obj M)) :
    IsArtinian A (localCohomologyQuotObj fa fb n M) := by
  have : IsNoetherian A M := inferInstance
  have : Module.Finite A (modIdealQuotObj fb M) := inferInstance
  have : IsArtinian A ((localCohomology (fa ⊔ fb) n).obj (modIdealQuotObj fb M)) :=
    isArtinian_localCohomology_of_isArtinianRing_quotient hart (modIdealQuotObj fb M) n
  let e := localCohomologyObjEquivSupOfPowerTorsion fa fb n (modIdealQuotObj fb M)
    (powerTorsion_modIdealQuotObj fb M)
  exact isArtinian_localCohomologyQuotObj fa fb n M hgt (isArtinian_of_linearEquiv e)

/-- Self-quotient specialization of **Theorem 2.1**: when `n ≥ 1`, `H^n_fa(M / fa M) = 0`, so
`H^i_fa(M) ∈ S` for all `i > n` implies `H^n_fa(M) / fa H^n_fa(M) ∈ S`. -/
theorem localCohomologyQuotObj_self_mem [IsNoetherianRing A]
    (S : ObjectProperty (ModuleCat.{u} A)) [S.IsSerreClass] (fa : Ideal A) {n : ℕ}
    (hn : 1 ≤ n) (M : ModuleCat.{u} A) [Module.Finite A M]
    (hgt : ∀ i > n, S ((localCohomology fa i).obj M)) :
    S (localCohomologyQuotObj fa fa n M) := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 1 := ⟨n - 1, by omega⟩
  have hzero : Subsingleton ((localCohomology fa (k + 1)).obj (modIdealQuotObj fa M)) :=
    ModuleCat.isZero_iff_subsingleton.mp
      (localCohomology.isZero_succ_of_powerTorsion_eq_top fa (modIdealQuotObj fa M)
        (powerTorsion_modIdealQuotObj fa M) k)
  exact localCohomologyQuotObj_mem_of_modIdealQuotObj S fa fa (k + 1) M hgt
    (prop_of_subsingleton S _)

/-- **Corollary 2.4 (`\label{C:H/aH}`, `main.tex:173-180`)**:
Let `fa` be an ideal of a Noetherian ring `A` and `M` a finite `A`-module. If `n ≥ 1` and
`H^i_fa(M)` is Artinian for all `i > n`, then `H^n_fa(M) / fa H^n_fa(M)` is Artinian. -/
theorem isArtinian_localCohomologyQuotObj_self [IsNoetherianRing A] (fa : Ideal A) {n : ℕ}
    (hn : 1 ≤ n) (M : ModuleCat.{u} A) [Module.Finite A M]
    (hgt : ∀ i > n, IsArtinian A ((localCohomology fa i).obj M)) :
    IsArtinian A (localCohomologyQuotObj fa fa n M) :=
  localCohomologyQuotObj_self_mem (ModuleCat.isArtinianProperty A) fa hn M hgt

/-- **Remark 2.5 (`\label{R:H/aH}`, `main.tex:182-187`)**:
In Corollary 2.4 we must assume `n ≥ 1`: for any ideal `fa` of a Noetherian ring `A` such that
`A ⧸ fa` is not Artinian, taking `M = A ⧸ fa` gives `H^i_fa(M) = 0` (hence Artinian) for all
`i ≥ 1`, while `H^0_fa(M) / fa H^0_fa(M) ≅ A ⧸ fa` is not Artinian. -/
theorem not_isArtinian_localCohomologyQuotObj_zero_of_not_isArtinianRing [IsNoetherianRing A]
    (fa : Ideal A) (hnotArt : ¬ IsArtinianRing (A ⧸ fa)) :
    let M : ModuleCat.{u} A := ModuleCat.of A (A ⧸ fa)
    (∀ i ≥ 1, Subsingleton ((localCohomology fa i).obj M)) ∧
    (∀ i > 0, IsArtinian A ((localCohomology fa i).obj M)) ∧
    ¬ IsArtinian A (localCohomologyQuotObj fa fa 0 M) := by
  intro M
  have hpt : fa.powerTorsion M = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro q
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
    rw [Ideal.mem_powerTorsion_iff]
    refine ⟨1, fun a ha ↦ ?_⟩
    rw [pow_one] at ha
    change Ideal.Quotient.mk fa (a * r) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_right r fa ha)
  have hvan : ∀ i ≥ 1, Subsingleton ((localCohomology fa i).obj M) := by
    intro i hi
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, i = k + 1 := ⟨i - 1, by omega⟩
    exact ModuleCat.isZero_iff_subsingleton.mp
      (localCohomology.isZero_succ_of_powerTorsion_eq_top fa M hpt k)
  refine ⟨hvan, fun i hi ↦ by have := hvan i hi; infer_instance, ?_⟩
  intro hArt0
  let e0 : ((localCohomology fa 0).obj M) ≃ₗ[A] M :=
    (localCohomology.zeroObjLinearEquiv fa M).trans (LinearEquiv.ofTop _ hpt)
  have hkill_M : fa • (⊤ : Submodule A M) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro q hq
    refine Submodule.smul_induction_on hq (fun a ha z _ ↦ ?_) (fun _ _ h₁ h₂ ↦ ?_)
    · obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective z
      change Ideal.Quotient.mk fa (a * r) = 0
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_right r fa ha)
    · rw [h₁, h₂, add_zero]
  let φ : ((localCohomology fa 0).obj M) →ₗ[A] M := e0.toLinearMap
  have hker_φ : fa • (⊤ : Submodule A ((localCohomology fa 0).obj M)) ≤ LinearMap.ker φ := by
    intro x hx
    refine Submodule.smul_induction_on hx (fun a ha y _ ↦ ?_) (fun _ _ h₁ h₂ ↦ ?_)
    · rw [LinearMap.mem_ker, map_smul]
      have hmem : a • φ y ∈ fa • (⊤ : Submodule A M) :=
        Submodule.smul_mem_smul ha Submodule.mem_top
      rwa [hkill_M, Submodule.mem_bot] at hmem
    · exact (LinearMap.ker φ).add_mem h₁ h₂
  let ψ : localCohomologyQuotObj fa fa 0 M →ₗ[A] M :=
    (fa • (⊤ : Submodule A ((localCohomology fa 0).obj M))).liftQ φ hker_φ
  have hψ_surj : Function.Surjective ψ := fun m ↦
    ⟨Submodule.Quotient.mk (e0.symm m), by
      change φ (e0.symm m) = m
      exact e0.apply_symm_apply m⟩
  have hArtM : IsArtinian A M := isArtinian_of_surjective _ ψ hψ_surj
  have hArtRing : IsArtinianRing (A ⧸ fa) := isArtinian_of_tower A hArtM
  exact hnotArt hArtRing

/-- Concrete witness for **Remark 2.5 (`main.tex:182-187`)**: `A = Polynomial ℤ` and
`fa = Ideal.span {Polynomial.X}` (`A ⧸ fa ≃+* ℤ` is Noetherian and not Artinian). -/
theorem remark_2_5_polynomial_int_witness :
    let fa : Ideal (Polynomial ℤ) := Ideal.span ({Polynomial.X} : Set (Polynomial ℤ))
    let M : ModuleCat.{0} (Polynomial ℤ) := ModuleCat.of (Polynomial ℤ) (Polynomial ℤ ⧸ fa)
    ¬ IsArtinianRing (Polynomial ℤ ⧸ fa) ∧
    (∀ i ≥ 1, Subsingleton ((localCohomology fa i).obj M)) ∧
    ¬ IsArtinian (Polynomial ℤ) (localCohomologyQuotObj fa fa 0 M) := by
  intro fa M
  have hnotArt : ¬ IsArtinianRing (Polynomial ℤ ⧸ fa) := by
    intro hArt
    have hker : RingHom.ker (Polynomial.evalRingHom (0 : ℤ)) = fa := by
      ext p
      rw [RingHom.mem_ker, Polynomial.coe_evalRingHom]
      constructor
      · intro hp0
        have hroot : Polynomial.IsRoot p 0 := hp0
        rw [← Polynomial.dvd_iff_isRoot, map_zero, sub_zero] at hroot
        exact Ideal.mem_span_singleton.mpr hroot
      · intro hpfa
        obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hpfa
        simp
    let eRing : (Polynomial ℤ ⧸ fa) ≃+* ℤ :=
      (Ideal.quotEquivOfEq hker.symm).trans
        (RingHom.quotientKerEquivOfSurjective (f := Polynomial.evalRingHom (0 : ℤ))
          fun z ↦ ⟨Polynomial.C z, Polynomial.eval_C⟩)
    have hArtZ : IsArtinianRing ℤ := eRing.surjective.isArtinianRing
    exact Module.not_isArtinian_int_self hArtZ
  obtain ⟨hvan, _, hnot0⟩ :=
    not_isArtinian_localCohomologyQuotObj_zero_of_not_isArtinianRing fa hnotArt
  exact ⟨hnotArt, hvan, hnot0⟩

/-- **Corollary 2.6, `fa`-cofinite Artinian case (`\label{C:loc/aloc2}`, `main.tex:189-194`)**:
Over a Noetherian ring `A`, for ideals `fa, fb` and a finite `A`-module `M`, if `H^i_fa(M)` is
`fa`-cofinite Artinian for all `i > n` and `H^n_fa(M / fb M)` is `fa`-cofinite Artinian, then
`H^n_fa(M) / fb H^n_fa(M)` is `fa`-cofinite Artinian. -/
theorem cofiniteArtinianClass_localCohomologyQuotObj [IsNoetherianRing A] (fa fb : Ideal A) (n : ℕ)
    (M : ModuleCat.{u} A) [Module.Finite A M]
    (hgt : ∀ i > n, cofiniteArtinianClass fa ((localCohomology fa i).obj M))
    (hmod : cofiniteArtinianClass fa ((localCohomology fa n).obj (modIdealQuotObj fb M))) :
    cofiniteArtinianClass fa (localCohomologyQuotObj fa fb n M) :=
  localCohomologyQuotObj_mem_of_modIdealQuotObj (cofiniteArtinianClass fa) fa fb n M hgt hmod

/-- **Corollary 2.6, finite-support case (`\label{C:loc/aloc2}`, `main.tex:189-194`)**:
Over a Noetherian ring `A`, for ideals `fa, fb` and a finite `A`-module `M`, if `H^i_fa(M)` has
finite support for all `i > n` and `H^n_fa(M / fb M)` has finite support, then
`H^n_fa(M) / fb H^n_fa(M)` has finite support. -/
theorem finiteSupportClass_localCohomologyQuotObj [IsNoetherianRing A] (fa fb : Ideal A) (n : ℕ)
    (M : ModuleCat.{u} A) [Module.Finite A M]
    (hgt : ∀ i > n, finiteSupportClass A ((localCohomology fa i).obj M))
    (hmod : finiteSupportClass A ((localCohomology fa n).obj (modIdealQuotObj fb M))) :
    finiteSupportClass A (localCohomologyQuotObj fa fb n M) :=
  localCohomologyQuotObj_mem_of_modIdealQuotObj (finiteSupportClass A) fa fb n M hgt hmod

/-- **Corollary 2.6, `n ≥ 1` finite-length specialization (`\label{C:loc/aloc2}`,
`main.tex:194-196`)**: If `n ≥ 1` and `H^i_fa(M)` is `fa`-cofinite Artinian for all `i > n`, then
`H^n_fa(M) / fa H^n_fa(M)` has finite length. -/
theorem isFiniteLength_localCohomologyQuotObj_self [IsNoetherianRing A] (fa : Ideal A) {n : ℕ}
    (hn : 1 ≤ n) (M : ModuleCat.{u} A) [Module.Finite A M]
    (hgt : ∀ i > n, cofiniteArtinianClass fa ((localCohomology fa i).obj M)) :
    IsFiniteLength A (localCohomologyQuotObj fa fa n M) := by
  have hcof := localCohomologyQuotObj_self_mem (cofiniteArtinianClass fa) fa hn M hgt
  rw [cofiniteArtinianClass_iff_support_and_isFiniteLength_torsionBySet] at hcof
  let Q := localCohomologyQuotObj fa fa n M
  have htop : Submodule.torsionBySet A Q fa = ⊤ := by
    ext q
    simp only [Submodule.mem_top, iff_true, Submodule.mem_torsionBySet_iff]
    intro ⟨a, ha⟩
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    change Submodule.Quotient.mk (a • x) = (0 : Q)
    rw [Submodule.Quotient.mk_eq_zero]
    exact Submodule.smul_mem_smul ha Submodule.mem_top
  exact (ModuleCat.isFiniteLength_iff _).mp
    (prop_of_linearEquiv (ModuleCat.isFiniteLength A) (LinearEquiv.ofTop _ htop)
      ((ModuleCat.isFiniteLength_iff _).mpr hcof.2))

/-- **Corollary 2.6, `n ≥ 1` finite-support specialization (`\label{C:loc/aloc2}`,
`main.tex:194-196`)**: If `n ≥ 1` and `H^i_fa(M)` has finite support for all `i > n`, then
`H^n_fa(M) / fa H^n_fa(M)` has finite support. -/
theorem finite_support_localCohomologyQuotObj_self [IsNoetherianRing A] (fa : Ideal A) {n : ℕ}
    (hn : 1 ≤ n) (M : ModuleCat.{u} A) [Module.Finite A M]
    (hgt : ∀ i > n, (Module.support A ((localCohomology fa i).obj M)).Finite) :
    (Module.support A (localCohomologyQuotObj fa fa n M)).Finite :=
  localCohomologyQuotObj_self_mem (finiteSupportClass A) fa hn M hgt

/-- **Corollary 2.7 (`\label{C:aloc=loc}`, `main.tex:197-200`)**:
Over a Noetherian ring `A`, for any finite `A`-module `M`, ideal `fa`, and `c > 0` with
`HasCohomologicalDimension fa M c`, we have `H^c_fa(M) = fa H^c_fa(M)`. -/
theorem smul_top_localCohomology_eq_top_of_hasCohomologicalDimension [IsNoetherianRing A]
    {fa : Ideal A} {M : ModuleCat.{u} A} [Module.Finite A M] {c : ℕ} (hc_pos : 0 < c)
    (hcd : HasCohomologicalDimension fa M c) :
    fa • (⊤ : Submodule A ((localCohomology fa c).obj M)) = ⊤ := by
  have hsub : Subsingleton (localCohomologyQuotObj fa fa c M) :=
    localCohomologyQuotObj_self_mem (subsingletonClass A) fa hc_pos M (fun i hi ↦ hcd.2 i hi)
  rw [Submodule.eq_top_iff']
  intro x
  have h0 : (Submodule.Quotient.mk x : localCohomologyQuotObj fa fa c M) = 0 :=
    Subsingleton.elim _ _
  exact (Submodule.Quotient.mk_eq_zero _).mp h0

/-- `cohomologicalDimension`-valued form of **Corollary 2.7 (`\label{C:aloc=loc}`,
`main.tex:197-200`)**. -/
theorem smul_top_localCohomology_eq_top_of_cohomologicalDimension_eq [IsNoetherianRing A]
    {fa : Ideal A} {M : ModuleCat.{u} A} [Module.Finite A M] {c : ℕ} (hc_pos : 0 < c)
    (hcd : cohomologicalDimension fa M = (c : WithBot ℕ∞)) :
    fa • (⊤ : Submodule A ((localCohomology fa c).obj M)) = ⊤ :=
  smul_top_localCohomology_eq_top_of_hasCohomologicalDimension hc_pos
    ((cohomologicalDimension_eq_natCast_iff fa M c).mp hcd)

/-- **Corollary 2.8 (`\label{C:notfg}`, `main.tex:204-211`, Yoshida's theorem)**:
Over a Noetherian ring `A`, for any finite `A`-module `M`, ideal `fa`, and `c > 0` with
`HasCohomologicalDimension fa M c`, the top local cohomology module `H^c_fa(M)` is not finitely
generated. -/
theorem not_finite_localCohomology_of_hasCohomologicalDimension [IsNoetherianRing A]
    {fa : Ideal A} {M : ModuleCat.{u} A} [Module.Finite A M] {c : ℕ} (hc_pos : 0 < c)
    (hcd : HasCohomologicalDimension fa M c) :
    ¬ Module.Finite A ((localCohomology fa c).obj M) := by
  intro hfin
  let H := (localCohomology fa c).obj M
  have : Nontrivial H := hcd.1
  obtain ⟨p, hp⟩ := Module.nonempty_support_of_nontrivial (R := A) (M := H)
  have hp_fa : p ∈ PrimeSpectrum.zeroLocus (fa : Set A) :=
    localCohomology.support_obj_subset_zeroLocus fa c M hp
  have htop : fa • (⊤ : Submodule A H) = ⊤ :=
    smul_top_localCohomology_eq_top_of_hasCohomologicalDimension hc_pos hcd
  have : Subsingleton (H ⧸ (fa • (⊤ : Submodule A H))) := by
    rw [htop]
    infer_instance
  have hp_quot : p ∈ Module.support A (H ⧸ (fa • (⊤ : Submodule A H))) := by
    rw [Module.support_quotient fa]
    exact ⟨hp, hp_fa⟩
  rw [Module.support_eq_empty] at hp_quot
  exact hp_quot

/-- `cohomologicalDimension`-valued form of **Corollary 2.8 (`\label{C:notfg}`, `main.tex:204-211`,
Yoshida's theorem)**. -/
theorem not_finite_localCohomology_of_cohomologicalDimension_eq [IsNoetherianRing A]
    {fa : Ideal A} {M : ModuleCat.{u} A} [Module.Finite A M] {c : ℕ} (hc_pos : 0 < c)
    (hcd : cohomologicalDimension fa M = (c : WithBot ℕ∞)) :
    ¬ Module.Finite A ((localCohomology fa c).obj M) :=
  not_finite_localCohomology_of_hasCohomologicalDimension hc_pos
    ((cohomologicalDimension_eq_natCast_iff fa M c).mp hcd)

end MainSerreQuotientResults

end Papers.arxiv_0809_3814

