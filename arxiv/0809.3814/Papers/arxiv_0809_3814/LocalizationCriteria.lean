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

public import Papers.arxiv_0809_3814.Defs
public import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
public import Mathlib.Algebra.Module.LocalizedModule.Exact
public import Mathlib.RingTheory.Artinian.Module
public import Mathlib.RingTheory.HopkinsLevitzki
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import TauCeti.Algebra.Category.ModuleCat.Ext.Basic
public import TauCeti.Algebra.Module.Torsion.QuotientLinearMap

/-!
# Artinianness Criteria, Localization Exact Sequences, and Cofinite Serre Class

This module establishes the foundational local-cohomology and cofinite-module criteria cited in
Section 2 of Aghapournahr and Melkersson, *Artinianness of local cohomology modules*
(`arXiv:0809.3814`), all proved under standard Lean axioms:

- **Brodmann–Sharp Theorem 7.1.2 (`\cite[Theorem 7.1.2]{BSh}`, `main.tex:293, 348`)**:
  `isArtinian_of_powerTorsion_span_singleton` and `isArtinian_of_powerTorsion_of_torsionBySet`.
- **Brodmann–Sharp Proposition 8.1.2 (`\cite[Proposition 8.1.2]{BSh}`, `main.tex:410, 415`)
  and change-of-ideal equivalences (`main.tex:171, 258, 339`)**:
  `exists_localCohomology_sup_span_singleton_exact` and
  `localCohomologyObjEquivSupOfPowerTorsion`.
- **Melkersson's Lemma 2.1, Proposition 4.1 (`\cite[Proposition 4.1]{Mel}`, `main.tex:306`),
  and Corollary 4.4 (`main.tex:191-195`)**: `finite_ext_of_support_subset_zeroLocus`,
  `cofiniteArtinianClass_iff_support_and_isFiniteLength_torsionBySet`, and
  `instIsSerreClassCofiniteArtinianClass`.
-/

@[expose] public section

noncomputable section

universe u

namespace Papers.arxiv_0809_3814

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

section TorsionHelpers

variable {A : Type u} [CommRing A]

/-- Functorial `A`-linear map `(0 :_M J) →ₗ[A] (0 :_N I)` along `I ≤ J` and `f : M →ₗ[A] N`. -/
def torsionBySetLinearMap {I J : Ideal A} (hIJ : I ≤ J) {M N : Type u}
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N] (f : M →ₗ[A] N) :
    Submodule.torsionBySet A M J →ₗ[A] Submodule.torsionBySet A N I where
  toFun w := ⟨f w.1, (Submodule.mem_torsionBySet_iff _ _).mpr fun ⟨a, ha⟩ ↦ by
    change a • f w.1 = 0
    rw [← map_smul]
    have hw : a • w.1 = 0 :=
      (Submodule.mem_torsionBySet_iff _ _).mp w.2 ⟨a, (IsConcreteLE.le_iff.mp hIJ) ha⟩
    rw [hw, map_zero]⟩
  map_add' u v := Subtype.ext (map_add f u.1 v.1)
  map_smul' r u := Subtype.ext (map_smul f r u.1)

theorem torsionBySetLinearMap_injective {I J : Ideal A} (hIJ : I ≤ J) {M N : Type u}
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N] {f : M →ₗ[A] N}
    (hf : Function.Injective f) :
    Function.Injective (torsionBySetLinearMap hIJ f) :=
  fun _ _ huv ↦ Subtype.ext (hf (congrArg Subtype.val huv))

/-- Linear equivalence `(0 :_M I) ≃ₗ[A] (0 :_N I)` induced by `e : M ≃ₗ[A] N`. -/
def torsionBySetLinearEquiv (I : Ideal A) {M N : Type u}
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N] (e : M ≃ₗ[A] N) :
    Submodule.torsionBySet A M I ≃ₗ[A] Submodule.torsionBySet A N I where
  toLinearMap := torsionBySetLinearMap le_rfl e.toLinearMap
  invFun := torsionBySetLinearMap le_rfl e.symm.toLinearMap
  left_inv w := Subtype.ext (e.symm_apply_apply w.1)
  right_inv w := Subtype.ext (e.apply_symm_apply w.1)

@[scoped simp]
theorem support_eq_empty_of_subsingleton (M : Type u) [AddCommGroup M] [Module A M]
    [Subsingleton M] : Module.support A M = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro p hp
  rw [Module.mem_support_iff] at hp
  have : Subsingleton (LocalizedModule p.asIdeal.primeCompl M) :=
    LocalizedModule.subsingleton_iff.mpr fun _ ↦
      ⟨1, p.asIdeal.primeCompl.one_mem, Subsingleton.elim _ _⟩
  exact false_of_nontrivial_of_subsingleton (LocalizedModule p.asIdeal.primeCompl M)

end TorsionHelpers

section BrodmannSharpArtinianCriterion

variable {A : Type u} [CommRing A]

private lemma ideal_sup_pow_le (I J : Ideal A) :
    ∀ a b : ℕ, (I ⊔ J) ^ (a + b) ≤ I ^ a ⊔ J ^ b
  | 0, _ => by simp
  | _ + 1, 0 => by simp
  | a + 1, b + 1 => by
    have h1 : (I ⊔ J) ^ (a + (b + 1)) ≤ I ^ a ⊔ J ^ (b + 1) := ideal_sup_pow_le I J a (b + 1)
    have h2 : (I ⊔ J) ^ ((a + 1) + b) ≤ I ^ (a + 1) ⊔ J ^ b := ideal_sup_pow_le I J (a + 1) b
    have hexp : a + 1 + (b + 1) = (a + (b + 1)) + 1 := by omega
    have hexp' : a + (b + 1) = (a + 1) + b := by omega
    rw [hexp, pow_succ', Ideal.sup_mul]
    refine sup_le ?_ ?_
    · calc
        I * (I ⊔ J) ^ (a + (b + 1)) ≤ I * (I ^ a ⊔ J ^ (b + 1)) :=
          Ideal.mul_mono_right h1
        _ = I * I ^ a ⊔ I * J ^ (b + 1) := Ideal.mul_sup I (I ^ a) (J ^ (b + 1))
        _ ≤ I ^ (a + 1) ⊔ J ^ (b + 1) := by
          rw [← pow_succ']
          exact sup_le_sup le_rfl Ideal.mul_le_right
    · rw [hexp']
      calc
        J * (I ⊔ J) ^ ((a + 1) + b) ≤ J * (I ^ (a + 1) ⊔ J ^ b) :=
          Ideal.mul_mono_right h2
        _ = J * I ^ (a + 1) ⊔ J * J ^ b := Ideal.mul_sup J (I ^ (a + 1)) (J ^ b)
        _ ≤ I ^ (a + 1) ⊔ J ^ (b + 1) := by
          rw [← pow_succ']
          exact sup_le_sup Ideal.mul_le_right le_rfl

/-- For any two ideals `I, J` of `A`, `(I ⊔ J)`-power-torsion is the intersection of `I`-power
torsion and `J`-power torsion. -/
@[scoped simp]
theorem powerTorsion_sup (I J : Ideal A) (M : Type u) [AddCommGroup M] [Module A M] :
    (I ⊔ J).powerTorsion M = I.powerTorsion M ⊓ J.powerTorsion M := by
  apply le_antisymm
  · exact le_inf (Ideal.powerTorsion_le_powerTorsion_of_le le_sup_left M)
      (Ideal.powerTorsion_le_powerTorsion_of_le le_sup_right M)
  · rintro z ⟨hzI, hzJ⟩
    obtain ⟨k₁, hk₁⟩ := Ideal.mem_powerTorsion_iff.mp hzI
    obtain ⟨k₂, hk₂⟩ := Ideal.mem_powerTorsion_iff.mp hzJ
    rw [Ideal.mem_powerTorsion_iff]
    refine ⟨k₁ + k₂, fun a ha ↦ ?_⟩
    have ha' : a ∈ I ^ k₁ ⊔ J ^ k₂ := IsConcreteLE.le_iff.mp (ideal_sup_pow_le I J k₁ k₂) ha
    obtain ⟨a₁, ha₁, a₂, ha₂, rfl⟩ := Submodule.mem_sup.mp ha'
    rw [add_smul, hk₁ a₁ ha₁, hk₂ a₂ ha₂, add_zero]

/-- Over a Noetherian ring `A`, `Supp_A(M) ⊆ V(fc)` implies `fc.powerTorsion M = ⊤`. -/
theorem powerTorsion_eq_top_of_support_subset_zeroLocus [IsNoetherianRing A] {fc : Ideal A}
    {M : Type u} [AddCommGroup M] [Module A M]
    (hsupp : Module.support A M ⊆ PrimeSpectrum.zeroLocus (fc : Set A)) :
    fc.powerTorsion M = ⊤ := by
  rw [Submodule.eq_top_iff']
  intro m
  let S : Submodule A M := Submodule.span A {m}
  have : Module.Finite A S := Module.Finite.span_of_finite A (Set.finite_singleton m)
  have hsuppS : Module.support A S ⊆ PrimeSpectrum.zeroLocus (fc : Set A) :=
    (Module.support_subset_of_injective S.subtype S.injective_subtype).trans hsupp
  rw [Module.support_eq_zeroLocus, PrimeSpectrum.zeroLocus_subset_zeroLocus_iff] at hsuppS
  obtain ⟨k, hk⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hsuppS (IsNoetherian.noetherian fc)
  rw [Ideal.mem_powerTorsion_iff]
  refine ⟨k, fun a ha ↦ ?_⟩
  have hann : a ∈ Module.annihilator A S := IsConcreteLE.le_iff.mp hk ha
  exact congrArg Subtype.val
    (Module.mem_annihilator.mp hann ⟨m, Submodule.mem_span_singleton_self m⟩)

/-- Conversely, `fc.powerTorsion M = ⊤` implies `Supp_A(M) ⊆ V(fc)`. -/
theorem support_subset_zeroLocus_of_powerTorsion_eq_top {fc : Ideal A}
    {M : Type u} [AddCommGroup M] [Module A M] (hpt : fc.powerTorsion M = ⊤) :
    Module.support A M ⊆ PrimeSpectrum.zeroLocus (fc : Set A) := by
  intro p hp
  rw [Module.mem_support_iff'] at hp
  obtain ⟨m, hm⟩ := hp
  have hmt : m ∈ fc.powerTorsion M := hpt ▸ Submodule.mem_top
  obtain ⟨k, hk⟩ := Ideal.mem_powerTorsion_iff.mp hmt
  intro a ha
  by_contra hnot
  have hpow : a ^ k ∉ p.asIdeal := fun hmem ↦ hnot (p.isPrime.mem_of_pow_mem k hmem)
  exact hm (a ^ k) hpow (hk (a ^ k) (Ideal.pow_mem_pow ha k))

/-- **Brodmann–Sharp Theorem 7.1.2 (`\cite[Theorem 7.1.2]{BSh}`, `main.tex:293, 348`)**:
If every element of an `A`-module `N` is annihilated by a power of `x : A` and the `x`-torsion
submodule `Ker(x • - : N →ₗ[A] N)` is Artinian, then `N` is Artinian. -/
theorem isArtinian_of_powerTorsion_span_singleton {N : Type u} [AddCommGroup N] [Module A N]
    (x : A) (hpt : (Ideal.span ({x} : Set A)).powerTorsion N = ⊤)
    (hker : IsArtinian A (LinearMap.ker (DistribSMul.toLinearMap A N x))) :
    IsArtinian A N := by
  rw [← monotone_stabilizes_iff_artinian]
  intro f
  let Nseq : ℕ → Submodule A N := fun m ↦ OrderDual.ofDual (f m)
  have hanti_m : Antitone Nseq := fun m₁ m₂ hm ↦ f.monotone hm
  let K : Submodule A N := LinearMap.ker (DistribSMul.toLinearMap A N x)
  have : IsArtinian A K := hker
  let V : ℕ → ℕ → Submodule A K := fun m k ↦
    ((DistribSMul.toLinearMap A N (x ^ k)).comp (Nseq m).subtype).range.comap K.subtype
  have hV_anti_m : ∀ k, Antitone (fun m ↦ V m k) := fun k m₁ m₂ hm ↦ by
    rintro ⟨z, hzK⟩ ⟨⟨y, hy⟩, hyz⟩
    exact ⟨⟨y, hanti_m hm hy⟩, hyz⟩
  have hV_anti_k : ∀ m, Antitone (fun k ↦ V m k) := fun m k₁ k₂ hk ↦ by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    rintro ⟨z, hzK⟩ ⟨⟨y, hy⟩, hyz⟩
    refine ⟨⟨x ^ d • y, (Nseq m).smul_mem (x ^ d) hy⟩, ?_⟩
    change x ^ k₁ • (x ^ d • y) = z
    rw [← mul_smul, ← pow_add]
    exact hyz
  have hstab_m : ∀ k, ∃ M_k : ℕ, ∀ m ≥ M_k, V m k = V M_k k := fun k ↦ by
    obtain ⟨M_k, hM_k⟩ := IsArtinian.monotone_stabilizes
      ⟨fun m ↦ OrderDual.toDual (V m k), fun m₁ m₂ hm ↦ hV_anti_m k hm⟩
    exact ⟨M_k, fun m hm ↦ (hM_k m hm).symm⟩
  choose M_of hM_of using hstab_m
  let W : ℕ → Submodule A K := fun k ↦ V (M_of k) k
  have hW_anti : Antitone W := fun k₁ k₂ hk ↦ by
    let m := max (M_of k₁) (M_of k₂)
    calc
      W k₂ = V m k₂ := (hM_of k₂ m (le_max_right _ _)).symm
      _ ≤ V m k₁ := hV_anti_k m hk
      _ = W k₁ := hM_of k₁ m (le_max_left _ _)
  obtain ⟨k₀, hk₀'⟩ := IsArtinian.monotone_stabilizes
    ⟨fun k ↦ OrderDual.toDual (W k), hW_anti⟩
  have hk₀ : ∀ k ≥ k₀, W k = W k₀ := fun k hk ↦ (hk₀' k hk).symm
  let m₀ : ℕ := (Finset.range (k₀ + 1)).sup M_of
  have hm₀_ge : ∀ k ≤ k₀, M_of k ≤ m₀ := fun k hk ↦
    Finset.le_sup (f := M_of) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
  have hV_eq : ∀ m ≥ m₀, ∀ k : ℕ, V m k = V m₀ k := by
    intro m hm k
    by_cases hk : k ≤ k₀
    · have h1 : M_of k ≤ m₀ := hm₀_ge k hk
      rw [hM_of k m (h1.trans hm), hM_of k m₀ h1]
    · have hk_ge : k₀ ≤ k := Nat.le_of_not_le hk
      have h_all : ∀ n ≥ m₀, V n k = W k₀ := by
        intro n hn
        apply le_antisymm
        · calc
            V n k ≤ V n k₀ := hV_anti_k n hk_ge
            _ = W k₀ := hM_of k₀ n ((hm₀_ge k₀ le_rfl).trans hn)
        · calc
            W k₀ = W k := (hk₀ k hk_ge).symm
            _ = V (max n (M_of k)) k := (hM_of k (max n (M_of k)) (le_max_right _ _)).symm
            _ ≤ V n k := hV_anti_m k (le_max_left _ _)
      rw [h_all m hm, h_all m₀ le_rfl]
  have hpow_mem : ∀ m ≥ m₀, ∀ t : ℕ, ∀ z ∈ Nseq m₀, x ^ t • z = 0 → z ∈ Nseq m := by
    intro m hm t
    induction t with
    | zero =>
      intro z _ hz0
      rw [pow_zero, one_smul] at hz0
      rw [hz0]
      exact (Nseq m).zero_mem
    | succ t ih =>
      intro z hz0 hzt
      have hxK : x ^ t • z ∈ K := by
        change x • (x ^ t • z) = 0
        rwa [← mul_smul, ← pow_succ']
      have hmemV₀ : (⟨x ^ t • z, hxK⟩ : K) ∈ V m₀ t := ⟨⟨z, hz0⟩, rfl⟩
      have hmemVm : (⟨x ^ t • z, hxK⟩ : K) ∈ V m t := by
        rwa [hV_eq m hm t]
      obtain ⟨⟨w, hw⟩, hwz⟩ := hmemVm
      change x ^ t • w = x ^ t • z at hwz
      have hzw_mem : z - w ∈ Nseq m₀ := (Nseq m₀).sub_mem hz0 (hanti_m hm hw)
      have hzw_tors : x ^ t • (z - w) = 0 := by rw [smul_sub, hwz, sub_self]
      have hzw_m : z - w ∈ Nseq m := ih (z - w) hzw_mem hzw_tors
      simpa using (Nseq m).add_mem hzw_m hw
  refine ⟨m₀, fun m hm ↦ ?_⟩
  change Nseq m₀ = Nseq m
  apply le_antisymm _ (hanti_m hm)
  intro z hz
  have hzt : z ∈ (Ideal.span ({x} : Set A)).powerTorsion N := hpt ▸ Submodule.mem_top
  obtain ⟨t, ht⟩ := Ideal.mem_powerTorsion_iff.mp hzt
  exact hpow_mem m hm t z hz (ht (x ^ t) (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self x) t))

/-- Multi-generator consequence of Brodmann–Sharp Theorem 7.1.2: if `fc` is finitely generated,
`fc.powerTorsion N = ⊤`, and `(0 :_N fc)` (`Submodule.torsionBySet A N fc`) is Artinian, then `N`
is Artinian (`\cite[Proposition 4.1]{Mel}`, Artinian half). -/
theorem isArtinian_of_powerTorsion_of_torsionBySet {fc : Ideal A} (hfg : fc.FG)
    {N : Type u} [AddCommGroup N] [Module A N]
    (hpt : fc.powerTorsion N = ⊤)
    (htors : IsArtinian A (Submodule.torsionBySet A N fc)) :
    IsArtinian A N := by
  classical
  have hfin : ∀ (s : Finset A) {M : Type u} [AddCommGroup M] [Module A M],
      (Ideal.span (s : Set A)).powerTorsion M = ⊤ →
      IsArtinian A (Submodule.torsionBySet A M (Ideal.span (s : Set A))) →
      IsArtinian A M := by
    intro s
    induction s using Finset.induction with
    | empty =>
      intro M _ _ _ htors_M
      rw [Finset.coe_empty, Ideal.span_empty] at htors_M
      have : IsArtinian A (Submodule.torsionBySet A M (⊥ : Ideal A)) := htors_M
      have htop : Submodule.torsionBySet A M (⊥ : Ideal A) = ⊤ := by
        ext z
        simp
      exact isArtinian_of_linearEquiv (LinearEquiv.ofTop _ htop)
    | @insert x s' _ ih =>
      intro M _ _ hpt_M htors_M
      let fc' : Ideal A := Ideal.span (s' : Set A)
      have hspan : Ideal.span (↑(insert x s') : Set A) = Ideal.span ({x} : Set A) ⊔ fc' := by
        rw [Finset.coe_insert, Set.insert_eq, Ideal.span_union]
      let K : Submodule A M := LinearMap.ker (DistribSMul.toLinearMap A M x)
      have hpt_x : (Ideal.span ({x} : Set A)).powerTorsion M = ⊤ := by
        rw [Submodule.eq_top_iff']
        intro z
        have hz : z ∈ (Ideal.span (↑(insert x s') : Set A)).powerTorsion M :=
          hpt_M ▸ Submodule.mem_top
        exact Ideal.powerTorsion_le_powerTorsion_of_le (hspan ▸ le_sup_left) M hz
      have hpt_K : fc'.powerTorsion K = ⊤ := by
        rw [Submodule.eq_top_iff']
        intro ⟨z, hzx⟩
        change x • z = 0 at hzx
        have hz : z ∈ (Ideal.span ({x} : Set A) ⊔ fc').powerTorsion M := by
          rw [← hspan, hpt_M]
          exact Submodule.mem_top
        obtain ⟨k, hk⟩ := Ideal.mem_powerTorsion_iff.mp hz
        rw [Ideal.mem_powerTorsion_iff]
        refine ⟨k, fun a ha ↦ Subtype.ext ?_⟩
        change a • z = 0
        exact hk a (IsConcreteLE.le_iff.mp (Ideal.pow_right_mono le_sup_right k) ha)
      have htors_K : IsArtinian A (Submodule.torsionBySet A K fc') := by
        let j : Submodule.torsionBySet A K fc' →ₗ[A]
            Submodule.torsionBySet A M (Ideal.span (↑(insert x s') : Set A)) :=
          { toFun := fun w ↦ ⟨w.1.1, (Submodule.mem_torsionBySet_iff _ _).mpr fun ⟨b, hb⟩ ↦ by
              rw [hspan] at hb
              obtain ⟨b₁, hb₁, b₂, hb₂, rfl⟩ := Submodule.mem_sup.mp hb
              obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hb₁
              have h1 : (r * x) • w.1.1 = 0 := by
                rw [mul_smul, show x • w.1.1 = 0 from w.1.2, smul_zero]
              have h2 : b₂ • w.1.1 = 0 :=
                congrArg Subtype.val ((Submodule.mem_torsionBySet_iff _ _).mp w.2 ⟨b₂, hb₂⟩)
              rw [add_smul, h1, h2, add_zero]⟩
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl }
        have hj : Function.Injective j := fun u v huv ↦
          Subtype.ext (Subtype.ext
            (congrArg (Subtype.val : Submodule.torsionBySet A M _ → M) huv))
        have : IsArtinian A (Submodule.torsionBySet A M (Ideal.span (↑(insert x s') : Set A))) :=
          htors_M
        exact isArtinian_of_injective j hj
      have hK_art : IsArtinian A K := ih hpt_K htors_K
      exact isArtinian_of_powerTorsion_span_singleton x hpt_x hK_art
  obtain ⟨s, hs⟩ := hfg
  have hs' : Ideal.span (s : Set A) = fc := hs
  rw [← hs'] at hpt htors
  exact hfin s hpt htors

end BrodmannSharpArtinianCriterion

section BrodmannSharpLocalizationSequence

variable {A : Type u} [CommRing A]

/-- Away-localization functor `M ↦ M_y` on `ModuleCat.{u} A`. -/
def awayModuleFunctor (y : A) : ModuleCat.{u} A ⥤ ModuleCat.{u} A where
  obj M := ModuleCat.of A (LocalizedModule (Submonoid.powers y) M)
  map {M N} f := ModuleCat.ofHom
    (IsLocalizedModule.map (Submonoid.powers y)
      (LocalizedModule.mkLinearMap (Submonoid.powers y) M)
      (LocalizedModule.mkLinearMap (Submonoid.powers y) N) f.hom)
  map_id M := by
    apply ModuleCat.hom_ext
    exact IsLocalizedModule.map_id (Submonoid.powers y)
      (LocalizedModule.mkLinearMap (Submonoid.powers y) M)
  map_comp {M N P} f g := by
    apply ModuleCat.hom_ext
    exact IsLocalizedModule.map_comp' (Submonoid.powers y)
      (LocalizedModule.mkLinearMap (Submonoid.powers y) M)
      (LocalizedModule.mkLinearMap (Submonoid.powers y) N)
      (LocalizedModule.mkLinearMap (Submonoid.powers y) P) f.hom g.hom

scoped instance instAdditiveAwayModuleFunctor (y : A) : (awayModuleFunctor y).Additive where
  map_add {M N} f g := by
    apply ModuleCat.hom_ext
    exact LinearMap.map_add
      (IsLocalizedModule.map (Submonoid.powers y)
        (LocalizedModule.mkLinearMap (Submonoid.powers y) M)
        (LocalizedModule.mkLinearMap (Submonoid.powers y) N)) f.hom g.hom

/-- Canonical natural transformation `𝟭 (ModuleCat.{u} A) ⟶ awayModuleFunctor y`. -/
def toAwayNatTrans (y : A) : 𝟭 (ModuleCat.{u} A) ⟶ awayModuleFunctor y where
  app M := ModuleCat.ofHom (LocalizedModule.mkLinearMap (Submonoid.powers y) M)
  naturality {M N} f := by
    apply ModuleCat.hom_ext
    ext m
    exact (IsLocalizedModule.map_apply (Submonoid.powers y)
      (LocalizedModule.mkLinearMap (Submonoid.powers y) M)
      (LocalizedModule.mkLinearMap (Submonoid.powers y) N) f.hom m).symm

private lemma awayModuleFunctor_map_exact (y : A) {S : ShortComplex (ModuleCat.{u} A)}
    (hS : S.Exact) : (S.map (awayModuleFunctor y)).Exact := by
  have hfg : Function.Exact S.f.hom S.g.hom :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).mp hS
  rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
  exact LocalizedModule.map_exact (Submonoid.powers y) S.f.hom S.g.hom hfg

private lemma awayModuleFunctor_mono (y : A) {M N : ModuleCat.{u} A} (f : M ⟶ N) [Mono f] :
    Mono ((awayModuleFunctor y).map f) := by
  have hinj : Function.Injective f.hom := (ModuleCat.mono_iff_injective f).mp inferInstance
  rw [ModuleCat.mono_iff_injective]
  exact IsLocalizedModule.map_injective (Submonoid.powers y)
    (LocalizedModule.mkLinearMap (Submonoid.powers y) M)
    (LocalizedModule.mkLinearMap (Submonoid.powers y) N) f.hom hinj

/-- Inclusion natural transformation `(fc ⊔ fb).powerTorsionFunctor ⟶ fc.powerTorsionFunctor`. -/
def powerTorsionSupLeftNatTrans (fc fb : Ideal A) :
    (fc ⊔ fb).powerTorsionFunctor ⟶ fc.powerTorsionFunctor where
  app X := ModuleCat.ofHom
    (Submodule.inclusion (Ideal.powerTorsion_le_powerTorsion_of_le le_sup_left X))
  naturality _ _ _ := by
    apply ModuleCat.hom_ext
    ext _
    rfl

/-- Canonical morphism `H^j_{fc ⊔ fb}(M) ⟶ H^j_fc(M)` induced on right-derived local cohomology by
`fc ≤ fc ⊔ fb`. -/
def localCohomologySupLeftHom (fc fb : Ideal A) (j : ℕ) (M : ModuleCat.{u} A) :
    (localCohomology (fc ⊔ fb) j).obj M ⟶ (localCohomology fc j).obj M := by
  let J := injectiveResolution M
  let K := J.cocomplex
  have hT₁ : ∀ p k, IsZero ((localCohomology (fc ⊔ fb) (k + 1)).obj (K.X p)) := fun p k ↦ by
    have : CategoryTheory.Injective (K.X p) := J.injective p
    exact localCohomology.isZero_succ_of_injective (fc ⊔ fb) k (K.X p)
  have hT₂ : ∀ p k, IsZero ((localCohomology fc (k + 1)).obj (K.X p)) := fun p k ↦ by
    have : CategoryTheory.Injective (K.X p) := J.injective p
    exact localCohomology.isZero_succ_of_injective fc k (K.X p)
  exact (K.isoLocalCohomologyOfResolution (fc ⊔ fb) J.ι₀ J.ι₀_comp_d J.exact_ι₀
      J.cocomplex_exactAt_succ hT₁ j).hom ≫
    HomologicalComplex.homologyMap
      ((NatTrans.mapHomologicalComplex (powerTorsionSupLeftNatTrans fc fb)
        (ComplexShape.up ℕ)).app K) j ≫
    (K.isoLocalCohomologyOfResolution fc J.ι₀ J.ι₀_comp_d J.exact_ι₀
      J.cocomplex_exactAt_succ hT₂ j).inv

private lemma powerTorsion_sup_span_singleton_shortExact_of_injective [IsNoetherianRing A]
    (fc : Ideal A) (y : A) (E : ModuleCat.{u} A) [CategoryTheory.Injective E] :
    let Ey : ModuleCat.{u} A := (awayModuleFunctor y).obj E
    let ι : (fc ⊔ Ideal.span ({y} : Set A)).powerTorsionFunctor.obj E ⟶
        fc.powerTorsionFunctor.obj E :=
      (powerTorsionSupLeftNatTrans fc (Ideal.span ({y} : Set A))).app E
    let π : fc.powerTorsionFunctor.obj E ⟶ fc.powerTorsionFunctor.obj Ey :=
      fc.powerTorsionFunctor.map ((toAwayNatTrans y).app E)
    (ShortComplex.mk ι π (by
      apply ModuleCat.hom_ext
      ext ⟨z, hz⟩
      apply Subtype.ext
      change LocalizedModule.mkLinearMap (Submonoid.powers y) E z = 0
      have hzy : z ∈ (Ideal.span ({y} : Set A)).powerTorsion E :=
        Ideal.powerTorsion_le_powerTorsion_of_le le_sup_right E hz
      rwa [Ideal.powerTorsion_span_singleton_eq_ker_away] at hzy)).ShortExact := by
  intro Ey ι π
  have : Module.Injective A E := Module.injective_module_of_injective_object A E
  let loc : E →ₗ[A] LocalizedModule (Submonoid.powers y) E :=
    LocalizedModule.mkLinearMap (Submonoid.powers y) E
  have hloc_surj : Function.Surjective loc :=
    Submonoid.surjective_of_isLocalizedModule (Submonoid.powers y) loc
  let K : Submodule A E := LinearMap.ker loc
  have hK_eq : K = (Ideal.span ({y} : Set A)).primaryComponent E := by
    rw [← Ideal.powerTorsion_eq_primaryComponent, Ideal.powerTorsion_span_singleton_eq_ker_away]
  have : Module.Injective A K := by
    rw [hK_eq]
    exact Ideal.injective_primaryComponent (Ideal.span ({y} : Set A))
  have : CategoryTheory.Injective (ModuleCat.of A K) :=
    Module.injective_object_of_injective_module A K
  have : Mono (ModuleCat.ofHom K.subtype) :=
    (ModuleCat.mono_iff_injective _).mpr K.injective_subtype
  let r_cat : E ⟶ ModuleCat.of A K :=
    CategoryTheory.Injective.factorThru (𝟙 (ModuleCat.of A K)) (ModuleCat.ofHom K.subtype)
  have hr : ∀ x : K, r_cat.hom x.1 = x := fun x ↦
    LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp
      (CategoryTheory.Injective.comp_factorThru (𝟙 (ModuleCat.of A K))
        (ModuleCat.ofHom K.subtype))) x
  let p : E →ₗ[A] E := LinearMap.id - K.subtype.comp r_cat.hom
  have hp_ker : K ≤ LinearMap.ker p := fun x hx ↦ by
    rw [LinearMap.mem_ker]
    dsimp only [p]
    rw [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply, hr ⟨x, hx⟩,
      Submodule.coe_subtype, sub_self]
  let eQuot : (E ⧸ K) ≃ₗ[A] LocalizedModule (Submonoid.powers y) E :=
    loc.quotKerEquivOfSurjective hloc_surj
  let sec : LocalizedModule (Submonoid.powers y) E →ₗ[A] E :=
    (K.liftQ p hp_ker).comp eQuot.symm.toLinearMap
  have hret : ∀ w : LocalizedModule (Submonoid.powers y) E, loc (sec w) = w := by
    intro w
    obtain ⟨x, rfl⟩ := hloc_surj w
    change loc (K.liftQ p hp_ker (eQuot.symm (loc x))) = loc x
    have heq_quot : eQuot.symm (loc x) = Submodule.Quotient.mk x :=
      eQuot.injective (by
        rw [eQuot.apply_symm_apply]
        rfl)
    rw [heq_quot, Submodule.liftQ_apply]
    dsimp only [p]
    rw [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply, map_sub]
    have hk : loc (r_cat.hom x).1 = 0 := (r_cat.hom x).2
    rw [Submodule.coe_subtype, hk, sub_zero]
  have hinj_ι : Function.Injective ι.hom :=
    Submodule.inclusion_injective
      (Ideal.powerTorsion_le_powerTorsion_of_le le_sup_left E)
  have hsurj_π : Function.Surjective π.hom := by
    rintro ⟨w, hw⟩
    refine ⟨⟨sec w, fc.map_powerTorsion_le sec ⟨w, hw, rfl⟩⟩, Subtype.ext ?_⟩
    exact hret w
  have hex : Function.Exact ι.hom π.hom := by
    intro ⟨z, hz⟩
    constructor
    · intro hz0
      have hloc0 : loc z = 0 := congrArg Subtype.val hz0
      have hzy : z ∈ (Ideal.span ({y} : Set A)).powerTorsion E := by
        rwa [Ideal.powerTorsion_span_singleton_eq_ker_away]
      have hz_sup : z ∈ (fc ⊔ Ideal.span ({y} : Set A)).powerTorsion E := by
        rw [powerTorsion_sup]
        exact ⟨hz, hzy⟩
      exact ⟨⟨z, hz_sup⟩, rfl⟩
    · rintro ⟨⟨w, hw⟩, hzw⟩
      have hzw' : w = z := congrArg Subtype.val hzw
      subst hzw'
      apply Subtype.ext
      change loc w = 0
      have hwy : w ∈ (Ideal.span ({y} : Set A)).powerTorsion E :=
        Ideal.powerTorsion_le_powerTorsion_of_le le_sup_right E hw
      rwa [Ideal.powerTorsion_span_singleton_eq_ker_away] at hwy
  exact shortComplex_shortExact_of_function_exact hinj_ι hsurj_π hex

/-- **Brodmann–Sharp Proposition 8.1.2 (`\cite[Proposition 8.1.2]{BSh}`, `main.tex:410, 415`)**:
For any ideal `fc` of a Noetherian ring `A`, element `y : A`, and `A`-module `M`, there exist
connecting morphisms `δ_j : H^j_fc(M_y) ⟶ H^{j+1}_{fc ⊔ yA}(M)` fitting into the long exact
sequence
`⋯ → H^j_{fc ⊔ yA}(M) → H^j_fc(M) → H^j_fc(M_y) → H^{j+1}_{fc ⊔ yA}(M) → H^{j+1}_fc(M) → ⋯`
where `H^j_fc(M) → H^j_fc(M_y)` is `(localCohomology fc j).map ((toAwayNatTrans y).app M)`. -/
theorem exists_localCohomology_sup_span_singleton_exact [IsNoetherianRing A]
    (fc : Ideal A) (y : A) (M : ModuleCat.{u} A) :
    ∃ δ : ∀ j : ℕ, (localCohomology fc j).obj ((awayModuleFunctor y).obj M) ⟶
        (localCohomology (fc ⊔ Ideal.span ({y} : Set A)) (j + 1)).obj M,
      Function.Injective (localCohomologySupLeftHom fc (Ideal.span ({y} : Set A)) 0 M).hom ∧
      (∀ j : ℕ, Function.Exact
        (localCohomologySupLeftHom fc (Ideal.span ({y} : Set A)) j M).hom
        ((localCohomology fc j).map ((toAwayNatTrans y).app M)).hom) ∧
      (∀ j : ℕ, Function.Exact
        ((localCohomology fc j).map ((toAwayNatTrans y).app M)).hom
        (δ j).hom) ∧
      (∀ j : ℕ, Function.Exact
        (δ j).hom
        (localCohomologySupLeftHom fc (Ideal.span ({y} : Set A)) (j + 1) M).hom) := by
  let J := injectiveResolution M
  let K := J.cocomplex
  let F := awayModuleFunctor y
  let Ky : CochainComplex (ModuleCat.{u} A) ℕ := (F.mapHomologicalComplex (ComplexShape.up ℕ)).obj K
  let ψ : K ⟶ Ky :=
    { f := fun p ↦ (toAwayNatTrans y).app (K.X p)
      comm' := fun p q _ ↦ ((toAwayNatTrans y).naturality (K.d p q)).symm }
  let C₁ := ((fc ⊔ Ideal.span ({y} : Set A)).powerTorsionFunctor.mapHomologicalComplex
    (ComplexShape.up ℕ)).obj K
  let C₂ := (fc.powerTorsionFunctor.mapHomologicalComplex (ComplexShape.up ℕ)).obj K
  let C₃ := (fc.powerTorsionFunctor.mapHomologicalComplex (ComplexShape.up ℕ)).obj Ky
  let ιC : C₁ ⟶ C₂ :=
    (NatTrans.mapHomologicalComplex (powerTorsionSupLeftNatTrans fc (Ideal.span ({y} : Set A)))
      (ComplexShape.up ℕ)).app K
  let πC : C₂ ⟶ C₃ :=
    (fc.powerTorsionFunctor.mapHomologicalComplex (ComplexShape.up ℕ)).map ψ
  have hcomp0 : ιC ≫ πC = 0 := by
    ext p : 1
    apply ModuleCat.hom_ext
    ext ⟨z, hz⟩
    apply Subtype.ext
    change LocalizedModule.mkLinearMap (Submonoid.powers y) (K.X p) z = 0
    have hzy : z ∈ (Ideal.span ({y} : Set A)).powerTorsion (K.X p) :=
      Ideal.powerTorsion_le_powerTorsion_of_le le_sup_right (K.X p) hz
    rwa [Ideal.powerTorsion_span_singleton_eq_ker_away] at hzy
  let SC : ShortComplex (CochainComplex (ModuleCat.{u} A) ℕ) := ShortComplex.mk ιC πC hcomp0
  have hSC : SC.ShortExact :=
    HomologicalComplex.shortExact_of_degreewise_shortExact SC fun p ↦ by
      have : CategoryTheory.Injective (K.X p) := J.injective p
      exact powerTorsion_sup_span_singleton_shortExact_of_injective fc y (K.X p)
  have : Mono (F.map J.ι₀) := awayModuleFunctor_mono y J.ι₀
  have hηy : F.map J.ι₀ ≫ Ky.d 0 1 = 0 := by
    change F.map J.ι₀ ≫ F.map (K.d 0 1) = 0
    rw [← F.map_comp, J.ι₀_comp_d, F.map_zero]
  have hηy_ex : (ShortComplex.mk (F.map J.ι₀) (Ky.d 0 1) hηy).Exact :=
    awayModuleFunctor_map_exact y J.exact_ι₀
  have hKy_ex : ∀ p : ℕ, Ky.ExactAt (p + 1) := by
    intro p
    have hprev : K.d p (p + 1) ≫ K.d (p + 1) (p + 2) = 0 := K.d_comp_d p (p + 1) (p + 2)
    have hsc_Kp : (ShortComplex.mk (K.d p (p + 1)) (K.d (p + 1) (p + 2)) hprev).Exact :=
      (K.exactAt_iff' p (p + 1) (p + 2) (by simp) (by simp)).mp (J.cocomplex_exactAt_succ p)
    have hsc_Kyp : (ShortComplex.mk (Ky.d p (p + 1)) (Ky.d (p + 1) (p + 2))
        (Ky.d_comp_d p (p + 1) (p + 2))).Exact :=
      awayModuleFunctor_map_exact y hsc_Kp
    exact (Ky.exactAt_iff' p (p + 1) (p + 2) (by simp) (by simp)).mpr hsc_Kyp
  have hT₁ : ∀ p k : ℕ,
      IsZero ((localCohomology (fc ⊔ Ideal.span ({y} : Set A)) (k + 1)).obj (K.X p)) := by
    intro p k
    have : CategoryTheory.Injective (K.X p) := J.injective p
    exact localCohomology.isZero_succ_of_injective _ k (K.X p)
  have hT₂ : ∀ p k : ℕ, IsZero ((localCohomology fc (k + 1)).obj (K.X p)) := by
    intro p k
    have : CategoryTheory.Injective (K.X p) := J.injective p
    exact localCohomology.isZero_succ_of_injective fc k (K.X p)
  have hTy : ∀ p k : ℕ, IsZero ((localCohomology fc (k + 1)).obj (Ky.X p)) := by
    intro p k
    have : CategoryTheory.Injective (K.X p) := J.injective p
    have : Module.Injective A (K.X p) := Module.injective_module_of_injective_object A (K.X p)
    have : Module.Injective A (LocalizedModule (Submonoid.powers y) (K.X p)) :=
      Module.Injective.localizedModule_powers y (K.X p)
    have : CategoryTheory.Injective (Ky.X p) :=
      Module.injective_object_of_injective_module A (LocalizedModule (Submonoid.powers y) (K.X p))
    exact localCohomology.isZero_succ_of_injective fc k (Ky.X p)
  let e₁ : ∀ j, (localCohomology (fc ⊔ Ideal.span ({y} : Set A)) j).obj M ≅ C₁.homology j :=
    fun j ↦ K.isoLocalCohomologyOfResolution (fc ⊔ Ideal.span ({y} : Set A))
      J.ι₀ J.ι₀_comp_d J.exact_ι₀ J.cocomplex_exactAt_succ hT₁ j
  let e₂ : ∀ j, (localCohomology fc j).obj M ≅ C₂.homology j :=
    fun j ↦ K.isoLocalCohomologyOfResolution fc
      J.ι₀ J.ι₀_comp_d J.exact_ι₀ J.cocomplex_exactAt_succ hT₂ j
  let e₃ : ∀ j, (localCohomology fc j).obj (F.obj M) ≅ C₃.homology j :=
    fun j ↦ Ky.isoLocalCohomologyOfResolution fc (F.map J.ι₀) hηy hηy_ex hKy_ex hTy j
  have hcomm0 : J.ι₀ ≫ ψ.f 0 = (toAwayNatTrans y).app M ≫ F.map J.ι₀ := by
    simpa using (toAwayNatTrans y).naturality J.ι₀
  have hmap_eq : ∀ j : ℕ,
      (localCohomology fc j).map ((toAwayNatTrans y).app M) =
        (e₂ j).hom ≫ HomologicalComplex.homologyMap πC j ≫ (e₃ j).inv := by
    intro j
    have hnat := CochainComplex.isoLocalCohomologyOfResolution_hom_naturality fc
      ((toAwayNatTrans y).app M) ψ
      J.ι₀ J.ι₀_comp_d J.exact_ι₀ J.cocomplex_exactAt_succ hT₂
      (F.map J.ι₀) hηy hηy_ex hKy_ex hTy hcomm0 j
    rw [← cancel_mono (e₃ j).hom, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact hnat
  have hsq₁ : ∀ k : ℕ,
      (localCohomologySupLeftHom fc (Ideal.span ({y} : Set A)) k M).hom.comp
        (e₁ k).symm.toLinearEquiv.toLinearMap =
      (e₂ k).symm.toLinearEquiv.toLinearMap.comp (HomologicalComplex.homologyMap ιC k).hom := by
    intro k
    apply ModuleCat.hom_ext_iff.mp
    change (e₁ k).inv ≫ localCohomologySupLeftHom fc (Ideal.span ({y} : Set A)) k M =
      HomologicalComplex.homologyMap ιC k ≫ (e₂ k).inv
    dsimp only [localCohomologySupLeftHom]
    rw [Iso.inv_hom_id_assoc]
  have hsq₂ : ∀ k : ℕ,
      ((localCohomology fc k).map ((toAwayNatTrans y).app M)).hom.comp
        (e₂ k).symm.toLinearEquiv.toLinearMap =
      (e₃ k).symm.toLinearEquiv.toLinearMap.comp (HomologicalComplex.homologyMap πC k).hom := by
    intro k
    apply ModuleCat.hom_ext_iff.mp
    change (e₂ k).inv ≫ (localCohomology fc k).map ((toAwayNatTrans y).app M) =
      HomologicalComplex.homologyMap πC k ≫ (e₃ k).inv
    rw [hmap_eq k, Iso.inv_hom_id_assoc]
  have hsq₃ : ∀ k : ℕ,
      ((e₃ k).hom ≫ hSC.δ k (k + 1) rfl ≫ (e₁ (k + 1)).inv).hom.comp
        (e₃ k).symm.toLinearEquiv.toLinearMap =
      (e₁ (k + 1)).symm.toLinearEquiv.toLinearMap.comp (hSC.δ k (k + 1) rfl).hom := by
    intro k
    apply ModuleCat.hom_ext_iff.mp
    change (e₃ k).inv ≫ (e₃ k).hom ≫ hSC.δ k (k + 1) rfl ≫ (e₁ (k + 1)).inv =
      hSC.δ k (k + 1) rfl ≫ (e₁ (k + 1)).inv
    rw [Iso.inv_hom_id_assoc]
  refine ⟨fun j ↦ (e₃ j).hom ≫ hSC.δ j (j + 1) rfl ≫ (e₁ (j + 1)).inv, ?_, ?_, ?_, ?_⟩
  · have hinj_f0 : Function.Injective (SC.f.f 0).hom :=
      Submodule.inclusion_injective
        (Ideal.powerTorsion_le_powerTorsion_of_le le_sup_left (K.X 0))
    have : Mono (SC.f.f 0) := (ModuleCat.mono_iff_injective (SC.f.f 0)).mpr hinj_f0
    have : Mono (HomologicalComplex.cyclesMap SC.f 0) := inferInstance
    have hfact : HomologicalComplex.homologyMap SC.f 0 =
        (CochainComplex.isoHomologyπ₀ C₁).inv ≫
          HomologicalComplex.cyclesMap SC.f 0 ≫
            (CochainComplex.isoHomologyπ₀ C₂).hom := by
      rw [← cancel_mono (CochainComplex.isoHomologyπ₀ C₂).inv]
      simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
      exact CochainComplex.isoHomologyπ₀_inv_naturality SC.f
    have : Mono (HomologicalComplex.homologyMap SC.f 0) := by
      rw [hfact]
      exact mono_comp _ _
    have hmono_sup : Mono (localCohomologySupLeftHom fc (Ideal.span ({y} : Set A)) 0 M) := by
      dsimp only [localCohomologySupLeftHom]
      exact mono_comp _ _
    exact (ModuleCat.mono_iff_injective _).mp hmono_sup
  · intro j
    have hexC := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
      (hSC.homology_exact₂ j)
    exact Function.Exact.of_ladder_linearEquiv_of_exact
      (e₁ := (e₁ j).symm.toLinearEquiv) (e₂ := (e₂ j).symm.toLinearEquiv)
      (e₃ := (e₃ j).symm.toLinearEquiv) (hsq₁ j) (hsq₂ j) hexC
  · intro j
    have hexC := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
      (hSC.homology_exact₃ j (j + 1) rfl)
    exact Function.Exact.of_ladder_linearEquiv_of_exact
      (e₁ := (e₂ j).symm.toLinearEquiv) (e₂ := (e₃ j).symm.toLinearEquiv)
      (e₃ := (e₁ (j + 1)).symm.toLinearEquiv) (hsq₂ j) (hsq₃ j) hexC
  · intro j
    have hexC := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
      (hSC.homology_exact₁ j (j + 1) rfl)
    exact Function.Exact.of_ladder_linearEquiv_of_exact
      (e₁ := (e₃ j).symm.toLinearEquiv) (e₂ := (e₁ (j + 1)).symm.toLinearEquiv)
      (e₃ := (e₂ (j + 1)).symm.toLinearEquiv) (hsq₃ j) (hsq₁ (j + 1)) hexC

/-- Single-element specialization of `localCohomologyObjEquivSupOfPowerTorsion`. -/
def localCohomologyObjEquivSupSpanSingletonOfPowerTorsion [IsNoetherianRing A]
    (fc : Ideal A) (y : A) (j : ℕ) (M : ModuleCat.{u} A)
    (hpt : (Ideal.span ({y} : Set A)).powerTorsion M = ⊤) :
    ((localCohomology (fc ⊔ Ideal.span ({y} : Set A)) j).obj M) ≃ₗ[A]
      ((localCohomology fc j).obj M) :=
  LinearEquiv.ofBijective (localCohomologySupLeftHom fc (Ideal.span ({y} : Set A)) j M).hom <| by
    obtain ⟨δ, hinj0, hex1, _, hex3⟩ := exists_localCohomology_sup_span_singleton_exact fc y M
    have hsub_away : Subsingleton ((awayModuleFunctor y).obj M) :=
      LocalizedModule.subsingleton_iff.mpr fun m ↦ by
        have hm : m ∈ (Ideal.span ({y} : Set A)).powerTorsion M := hpt ▸ Submodule.mem_top
        obtain ⟨k, hk⟩ := Ideal.mem_powerTorsion_iff.mp hm
        exact ⟨y ^ k, ⟨k, rfl⟩,
          hk (y ^ k) (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self y) k)⟩
    have hzero_away : ∀ m : ℕ, Subsingleton ((localCohomology fc m).obj
        ((awayModuleFunctor y).obj M)) := fun m ↦
      ModuleCat.isZero_iff_subsingleton.mp
        ((localCohomology fc m).map_isZero (ModuleCat.isZero_of_subsingleton _))
    refine ⟨?_, fun z ↦ (hex1 j z).mp (Subsingleton.elim _ _)⟩
    cases j with
    | zero => exact hinj0
    | succ m =>
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro z hz
      obtain ⟨w, rfl⟩ := (hex3 m z).mp hz
      rw [Subsingleton.elim w 0, map_zero]

/-- **Change of ideal on `fb`-power-torsion modules (`main.tex:171, 258, 339`)**:
Over a Noetherian ring `A`, if `fb.powerTorsion M = ⊤`, then `H^j_{fc ⊔ fb}(M) ≃ₗ[A] H^j_fc(M)`
for every ideal `fc` and every `j : ℕ`. -/
def localCohomologyObjEquivSupOfPowerTorsion [IsNoetherianRing A] (fc fb : Ideal A) (j : ℕ)
    (M : ModuleCat.{u} A) (hpt : fb.powerTorsion M = ⊤) :
    ((localCohomology (fc ⊔ fb) j).obj M) ≃ₗ[A] ((localCohomology fc j).obj M) := by
  apply Classical.choice
  classical
  have hfin : ∀ (s : Finset A), (Ideal.span (s : Set A)).powerTorsion M = ⊤ →
      ∀ I : Ideal A,
        Nonempty (((localCohomology (I ⊔ Ideal.span (s : Set A)) j).obj M) ≃ₗ[A]
          ((localCohomology I j).obj M)) := by
    intro s
    induction s using Finset.induction with
    | empty =>
      intro _ I
      have heq : I ⊔ Ideal.span (↑(∅ : Finset A) : Set A) = I := by simp
      exact ⟨((localCohomology.isoOfSameRadical
        (congrArg Ideal.radical heq) j).app M).toLinearEquiv⟩
    | @insert y s' _ ih =>
      intro hpt_ins I
      have hspan : Ideal.span (↑(insert y s') : Set A) =
          Ideal.span (s' : Set A) ⊔ Ideal.span ({y} : Set A) := by
        rw [Finset.coe_insert, Set.insert_eq, sup_comm, Ideal.span_union]
      have hpt_s' : (Ideal.span (s' : Set A)).powerTorsion M = ⊤ := by
        rw [Submodule.eq_top_iff']
        intro m
        have hm : m ∈ (Ideal.span (↑(insert y s') : Set A)).powerTorsion M :=
          hpt_ins ▸ Submodule.mem_top
        exact Ideal.powerTorsion_le_powerTorsion_of_le (hspan ▸ le_sup_left) M hm
      have hpt_y : (Ideal.span ({y} : Set A)).powerTorsion M = ⊤ := by
        rw [Submodule.eq_top_iff']
        intro m
        have hm : m ∈ (Ideal.span (↑(insert y s') : Set A)).powerTorsion M :=
          hpt_ins ▸ Submodule.mem_top
        exact Ideal.powerTorsion_le_powerTorsion_of_le (hspan ▸ le_sup_right) M hm
      have hassoc : I ⊔ Ideal.span (↑(insert y s') : Set A) =
          (I ⊔ Ideal.span (s' : Set A)) ⊔ Ideal.span ({y} : Set A) := by
        rw [hspan, sup_assoc]
      let e₀ := ((localCohomology.isoOfSameRadical
        (congrArg Ideal.radical hassoc) j).app M).toLinearEquiv
      obtain ⟨e_ih⟩ := ih hpt_s' I
      exact ⟨e₀.trans
        ((localCohomologyObjEquivSupSpanSingletonOfPowerTorsion
          (I ⊔ Ideal.span (s' : Set A)) y j M hpt_y).trans e_ih)⟩
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian fb
  have hs' : Ideal.span (s : Set A) = fb := hs
  subst hs'
  exact hfin s hpt fc

end BrodmannSharpLocalizationSequence

section MelkerssonCofiniteArtinian

variable {A : Type u} [CommRing A]

/-- Evaluation at `1 + fc` gives `Ext^0_A(A ⧸ fc, M) ≃ₗ[A] Submodule.torsionBySet A M fc`. -/
def extZeroQuotientEquivTorsionBySet (fc : Ideal A) (M : ModuleCat.{u} A) :
    Ext (ModuleCat.of A (A ⧸ fc)) M 0 ≃ₗ[A] Submodule.torsionBySet A M fc :=
  let eHom : (ModuleCat.of A (A ⧸ fc) ⟶ M) ≃ₗ[A] ((A ⧸ fc) →ₗ[A] M) :=
    { toFun := ModuleCat.Hom.hom
      invFun := ModuleCat.ofHom
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  (Ext.linearEquiv₀ (R := A)).trans (eHom.trans (fc.quotientLinearMapEquivTorsionBySet M))

/-- Over a Noetherian ring `A`, `Module.Finite` is closed under extensions along exact sequences. -/
theorem finite_of_exact [IsNoetherianRing A] {M₁ M₂ M₃ : Type u}
    [AddCommGroup M₁] [Module A M₁] [AddCommGroup M₂] [Module A M₂]
    [AddCommGroup M₃] [Module A M₃] {f : M₁ →ₗ[A] M₂} {g : M₂ →ₗ[A] M₃}
    (hfg : Function.Exact f g) (h₁ : Module.Finite A M₁) (h₃ : Module.Finite A M₃) :
    Module.Finite A M₂ :=
  prop_of_exact (ModuleCat.isFiniteProperty A) hfg h₁ h₃

/-- Covariant `Ext` exactness `Ext^i(X, S.X₃) → Ext^{i+1}(X, S.X₁) → Ext^{i+1}(X, S.X₂)`. -/
theorem ext_covariant_exact₁ (X : ModuleCat.{u} A) {S : ShortComplex (ModuleCat.{u} A)}
    (hS : S.ShortExact) (i : ℕ) :
    Function.Exact (Ext.postcompOfLinear hS.extClass A X (rfl : i + 1 = i + 1))
      (Ext.postcompOfLinear (Ext.mk₀ S.f) A X (add_zero (i + 1))) := fun x₁ ↦
  ⟨fun hx₁ ↦ Ext.covariant_sequence_exact₁ X hS x₁ hx₁ rfl,
   fun ⟨x₃, hx₃⟩ ↦ by
     subst hx₃
     change (x₃.comp hS.extClass rfl).comp (Ext.mk₀ S.f) (add_zero (i + 1)) = 0
     rw [Ext.comp_assoc_of_third_deg_zero, ShortComplex.ShortExact.extClass_comp, Ext.comp_zero]⟩

/-- Covariant `Ext` exactness `Ext^i(X, S.X₁) → Ext^i(X, S.X₂) → Ext^i(X, S.X₃)`. -/
theorem ext_covariant_exact₂ (X : ModuleCat.{u} A) {S : ShortComplex (ModuleCat.{u} A)}
    (hS : S.ShortExact) (i : ℕ) :
    Function.Exact (Ext.postcompOfLinear (Ext.mk₀ S.f) A X (add_zero i))
      (Ext.postcompOfLinear (Ext.mk₀ S.g) A X (add_zero i)) := fun x₂ ↦
  ⟨fun hx₂ ↦ Ext.covariant_sequence_exact₂ X hS x₂ hx₂,
   fun ⟨x₁, hx₁⟩ ↦ by
     subst hx₁
     change (x₁.comp (Ext.mk₀ S.f) (add_zero i)).comp (Ext.mk₀ S.g) (add_zero i) = 0
     rw [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, S.zero, Ext.mk₀_zero, Ext.comp_zero]⟩

/-- Covariant `Ext` exactness `Ext^i(X, S.X₂) → Ext^i(X, S.X₃) → Ext^{i+1}(X, S.X₁)`. -/
theorem ext_covariant_exact₃ (X : ModuleCat.{u} A) {S : ShortComplex (ModuleCat.{u} A)}
    (hS : S.ShortExact) (i : ℕ) :
    Function.Exact (Ext.postcompOfLinear (Ext.mk₀ S.g) A X (add_zero i))
      (Ext.postcompOfLinear hS.extClass A X (rfl : i + 1 = i + 1)) := fun x₃ ↦
  ⟨fun hx₃ ↦ Ext.covariant_sequence_exact₃ X hS x₃ rfl hx₃,
   fun ⟨x₂, hx₂⟩ ↦ by
     subst hx₂
     change (x₂.comp (Ext.mk₀ S.g) (add_zero i)).comp hS.extClass rfl = 0
     rw [Ext.comp_assoc_of_second_deg_zero, ShortComplex.ShortExact.comp_extClass, Ext.comp_zero]⟩

/-- Contravariant `Ext` exactness `Ext^i(S.X₃, Y) → Ext^i(S.X₂, Y) → Ext^i(S.X₁, Y)`. -/
theorem ext_contravariant_exact₂ {S : ShortComplex (ModuleCat.{u} A)} (hS : S.ShortExact)
    (Y : ModuleCat.{u} A) (i : ℕ) :
    Function.Exact (Ext.precompOfLinear (Ext.mk₀ S.g) A Y (zero_add i))
      (Ext.precompOfLinear (Ext.mk₀ S.f) A Y (zero_add i)) := fun x₂ ↦
  ⟨fun hx₂ ↦ Ext.contravariant_sequence_exact₂ hS Y x₂ hx₂,
   fun ⟨x₃, hx₃⟩ ↦ by
     subst hx₃
     change (Ext.mk₀ S.f).comp ((Ext.mk₀ S.g).comp x₃ (zero_add i)) (zero_add i) = 0
     rw [Ext.mk₀_comp_mk₀_assoc, S.zero, Ext.mk₀_zero, Ext.zero_comp]⟩

/-- Contravariant `Ext` exactness `Ext^i(S.X₁, Y) → Ext^{i+1}(S.X₃, Y) → Ext^{i+1}(S.X₂, Y)`. -/
theorem ext_contravariant_exact₃ {S : ShortComplex (ModuleCat.{u} A)} (hS : S.ShortExact)
    (Y : ModuleCat.{u} A) (i : ℕ) :
    let h1 : 1 + i = i + 1 := Nat.add_comm 1 i
    Function.Exact (Ext.precompOfLinear hS.extClass A Y h1)
      (Ext.precompOfLinear (Ext.mk₀ S.g) A Y (zero_add (i + 1))) := fun x₃ ↦
  ⟨fun hx₃ ↦ Ext.contravariant_sequence_exact₃ hS Y x₃ hx₃ (Nat.add_comm 1 i),
   fun ⟨x₁, hx₁⟩ ↦ by
     subst hx₁
     change (Ext.mk₀ S.g).comp (hS.extClass.comp x₁ (Nat.add_comm 1 i)) (zero_add (i + 1)) = 0
     simp only [ShortComplex.ShortExact.comp_extClass_assoc]⟩

private lemma subsingleton_ext_of_subsingleton_left (X Y : ModuleCat.{u} A) [Subsingleton X]
    (i : ℕ) : Subsingleton (Ext X Y i) := by
  have h1 : (1 : A) ∈ Module.annihilator A X :=
    Module.mem_annihilator.mpr fun _ ↦ Subsingleton.elim _ _
  refine subsingleton_of_forall_eq 0 fun z ↦ ?_
  rw [← one_smul A z]
  exact Ext.smul_eq_zero_of_mem_annihilator_left h1 z

private lemma finite_ext_pi_fin [IsNoetherianRing A] (X Y : ModuleCat.{u} A) (i : ℕ)
    (hX : Module.Finite A (Ext X Y i)) :
    ∀ d : ℕ, Module.Finite A (Ext (ModuleCat.of A (Fin d → X)) Y i)
  | 0 => by
    have : Subsingleton (Ext (ModuleCat.of A (Fin 0 → X)) Y i) :=
      subsingleton_ext_of_subsingleton_left (ModuleCat.of A (Fin 0 → X)) Y i
    infer_instance
  | d + 1 => by
    let f : X →ₗ[A] (Fin (d + 1) → X) :=
      { toFun := fun x ↦ Fin.cons x 0
        map_add' := fun _ _ ↦ by
          ext k
          exact Fin.cases (by simp) (fun _ ↦ by simp) k
        map_smul' := fun _ _ ↦ by
          ext k
          exact Fin.cases (by simp) (fun _ ↦ by simp) k }
    let g : (Fin (d + 1) → X) →ₗ[A] (Fin d → X) :=
      { toFun := Fin.tail, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    have hf : Function.Injective f := fun x₁ x₂ h ↦ by
      simpa [f] using congrFun h 0
    have hg : Function.Surjective g := fun v ↦ ⟨Fin.cons 0 v, by ext k; rfl⟩
    have hfg : Function.Exact f g := fun v ↦
      ⟨fun hv ↦ ⟨v 0, by
        ext k
        refine Fin.cases (by simp [f]) (fun j ↦ ?_) k
        change (0 : X) = v j.succ
        exact (congrFun hv j).symm⟩,
       fun ⟨x, hx⟩ ↦ by
         subst hx
         ext j
         rfl⟩
    have hS := shortComplex_shortExact_of_function_exact hf hg hfg
    exact finite_of_exact (ext_contravariant_exact₂ hS Y i)
      (finite_ext_pi_fin X Y i hX d) hX

/-- **Melkersson's Lemma 2.1 / Hartshorne**: Over a Noetherian ring `A`, if
`Ext^j_A(A ⧸ fc, K)` is finite for all `j : ℕ`, then `Ext^j_A(L, K)` is finite for every finitely
generated `A`-module `L` with `Supp_A(L) ⊆ V(fc)` and every `j : ℕ`. -/
theorem finite_ext_of_support_subset_zeroLocus [IsNoetherianRing A] (fc : Ideal A)
    (K : ModuleCat.{u} A) (hK : ∀ j : ℕ, Module.Finite A (Ext (ModuleCat.of A (A ⧸ fc)) K j)) :
    ∀ (j : ℕ) (L : ModuleCat.{u} A), [Module.Finite A L] →
      Module.support A L ⊆ PrimeSpectrum.zeroLocus (fc : Set A) →
        Module.Finite A (Ext L K j) := by
  have hadic : ∀ (j : ℕ),
      (∀ Q : ModuleCat.{u} A, [Module.Finite A Q] → fc • (⊤ : Submodule A Q) = ⊥ →
        Module.Finite A (Ext Q K j)) →
      ∀ (t : ℕ) (L : ModuleCat.{u} A), [Module.Finite A L] →
        (fc ^ t) • (⊤ : Submodule A L) = ⊥ → Module.Finite A (Ext L K j) := by
    intro j hstep t
    induction t with
    | zero =>
      intro L _ ht0
      rw [pow_zero, Ideal.one_eq_top] at ht0
      have : Subsingleton L := subsingleton_of_forall_eq 0 fun x ↦ by
        have hx : (1 : A) • x ∈ (⊤ : Ideal A) • (⊤ : Submodule A L) :=
          Submodule.smul_mem_smul (Submodule.mem_top : (1 : A) ∈ (⊤ : Ideal A))
            (Submodule.mem_top : x ∈ (⊤ : Submodule A L))
        rwa [one_smul, ht0, Submodule.mem_bot] at hx
      have : Subsingleton (Ext L K j) := subsingleton_ext_of_subsingleton_left L K j
      infer_instance
    | succ t ih =>
      intro L _ hts
      let N : Submodule A L := fc • ⊤
      have : IsNoetherian A L := inferInstance
      have : Module.Finite A N := inferInstance
      have : Module.Finite A (L ⧸ N) := inferInstance
      have hQ_kill : fc • (⊤ : Submodule A (ModuleCat.of A (L ⧸ N))) = ⊥ := by
        rw [Submodule.eq_bot_iff]
        intro q hq
        refine Submodule.smul_induction_on hq (fun a ha z _ ↦ ?_) (fun _ _ h₁ h₂ ↦ ?_)
        · obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective N z
          change Submodule.Quotient.mk (a • x) = (0 : L ⧸ N)
          rw [Submodule.Quotient.mk_eq_zero]
          exact Submodule.smul_mem_smul ha Submodule.mem_top
        · rw [h₁, h₂, add_zero]
      have hN_kill : (fc ^ t) • (⊤ : Submodule A (ModuleCat.of A N)) = ⊥ := by
        rw [Submodule.eq_bot_iff]
        intro x hx
        refine Submodule.smul_induction_on hx (fun a ha y _ ↦ ?_) (fun _ _ h₁ h₂ ↦ ?_)
        · apply Subtype.ext
          change a • y.1 = 0
          have hy : y.1 ∈ fc • (⊤ : Submodule A L) := y.2
          have hay : a • y.1 ∈ (fc ^ t * fc) • (⊤ : Submodule A L) := by
            rw [Submodule.mul_smul]
            exact Submodule.smul_mem_smul ha hy
          rw [← pow_succ, hts] at hay
          exact hay
        · rw [h₁, h₂, add_zero]
      have hS := shortComplex_shortExact_of_function_exact
        N.injective_subtype N.mkQ_surjective (LinearMap.exact_subtype_mkQ N)
      exact finite_of_exact (ext_contravariant_exact₂ hS K j)
        (hstep (ModuleCat.of A (L ⧸ N)) hQ_kill) (ih (ModuleCat.of A N) hN_kill)
  have hpres : ∀ (Q : ModuleCat.{u} A) [Module.Finite A Q],
      fc • (⊤ : Submodule A Q) = ⊥ →
        ∃ (d : ℕ) (π : (Fin d → A ⧸ fc) →ₗ[A] Q), Function.Surjective π := by
    intro Q _ hkill
    obtain ⟨d, g, hg⟩ := Module.Finite.exists_fin (R := A) (M := Q)
    have hg_kill : ∀ m : Fin d, ∀ a ∈ fc, a • g m = 0 := fun m a ha ↦ by
      have hmem : a • g m ∈ fc • (⊤ : Submodule A Q) :=
        Submodule.smul_mem_smul ha Submodule.mem_top
      rwa [hkill, Submodule.mem_bot] at hmem
    let φ : Fin d → (A ⧸ fc) →ₗ[A] Q := fun m ↦
      fc.liftQ (LinearMap.toSpanSingleton A Q (g m)) fun a ha ↦ by
        rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply]
        exact hg_kill m a ha
    let π : (Fin d → A ⧸ fc) →ₗ[A] Q :=
      { toFun := fun v ↦ ∑ m : Fin d, φ m (v m)
        map_add' := fun u v ↦ by simp [Finset.sum_add_distrib]
        map_smul' := fun r v ↦ by simp [Finset.smul_sum] }
    refine ⟨d, π, fun q ↦ ?_⟩
    have hq : q ∈ Submodule.span A (Set.range g) := hg ▸ Submodule.mem_top
    have hrange : Submodule.span A (Set.range g) ≤ LinearMap.range π := by
      rw [Submodule.span_le]
      rintro _ ⟨m, rfl⟩
      classical
      refine ⟨Pi.single (M := fun _ : Fin d ↦ A ⧸ fc) m (1 : A ⧸ fc), ?_⟩
      change (∑ k : Fin d, φ k (Pi.single (M := fun _ : Fin d ↦ A ⧸ fc) m (1 : A ⧸ fc) k)) = g m
      rw [Finset.sum_eq_single m
        (fun k _ hkm ↦ by rw [Pi.single_eq_of_ne hkm, map_zero])
        (fun hm ↦ absurd (Finset.mem_univ m) hm)]
      rw [Pi.single_eq_same]
      change fc.liftQ (LinearMap.toSpanSingleton A Q (g m)) _
        (Submodule.Quotient.mk (p := fc) (1 : A)) = g m
      rw [Submodule.liftQ_apply, LinearMap.toSpanSingleton_apply, one_smul]
    exact IsConcreteLE.le_iff.mp hrange hq
  intro j
  induction j with
  | zero =>
    intro L _ hsupp
    rw [Module.support_eq_zeroLocus, PrimeSpectrum.zeroLocus_subset_zeroLocus_iff] at hsupp
    obtain ⟨t, ht⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hsupp (IsNoetherian.noetherian fc)
    have hts : (fc ^ t) • (⊤ : Submodule A L) = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro x hx
      refine Submodule.smul_induction_on hx (fun a ha y _ ↦ ?_) (fun _ _ h₁ h₂ ↦ ?_)
      · exact Module.mem_annihilator.mp (IsConcreteLE.le_iff.mp ht ha) y
      · rw [h₁, h₂, add_zero]
    refine hadic 0 (fun Q _ hkill ↦ ?_) t L hts
    obtain ⟨d, π, hπ⟩ := hpres Q hkill
    let R_ker : Submodule A (Fin d → A ⧸ fc) := LinearMap.ker π
    let SC := ShortComplex.mk (ModuleCat.ofHom R_ker.subtype) (ModuleCat.ofHom π)
      (by ext v; exact v.2)
    have hSC : SC.ShortExact := shortComplex_shortExact_of_function_exact
      R_ker.injective_subtype hπ (fun v ↦ ⟨fun hv ↦ ⟨⟨v, hv⟩, rfl⟩, fun ⟨w, hw⟩ ↦ hw ▸ w.2⟩)
    have hinj : Function.Injective
        (Ext.precompOfLinear (Ext.mk₀ SC.g) A K (zero_add 0)) := by
      have : Epi SC.g := hSC.epi_g
      exact Ext.precomp_mk₀_injective_of_epi K SC.g
    have hF_fin : Module.Finite A (Ext (ModuleCat.of A (Fin d → A ⧸ fc)) K 0) :=
      finite_ext_pi_fin (ModuleCat.of A (A ⧸ fc)) K 0 (hK 0) d
    have : IsNoetherian A (Ext (ModuleCat.of A (Fin d → A ⧸ fc)) K 0) := inferInstance
    have : IsNoetherian A (Ext Q K 0) := isNoetherian_of_injective _ hinj
    infer_instance
  | succ j ih =>
    intro L _ hsupp
    rw [Module.support_eq_zeroLocus, PrimeSpectrum.zeroLocus_subset_zeroLocus_iff] at hsupp
    obtain ⟨t, ht⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hsupp (IsNoetherian.noetherian fc)
    have hts : (fc ^ t) • (⊤ : Submodule A L) = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro x hx
      refine Submodule.smul_induction_on hx (fun a ha y _ ↦ ?_) (fun _ _ h₁ h₂ ↦ ?_)
      · exact Module.mem_annihilator.mp (IsConcreteLE.le_iff.mp ht ha) y
      · rw [h₁, h₂, add_zero]
    refine hadic (j + 1) (fun Q _ hkill ↦ ?_) t L hts
    obtain ⟨d, π, hπ⟩ := hpres Q hkill
    let R_ker : Submodule A (Fin d → A ⧸ fc) := LinearMap.ker π
    have : IsNoetherian A (Fin d → A ⧸ fc) := inferInstance
    have : Module.Finite A R_ker := inferInstance
    have hR_supp :
        Module.support A (ModuleCat.of A R_ker) ⊆ PrimeSpectrum.zeroLocus (fc : Set A) := by
      have hF_pt : fc.powerTorsion (Fin d → A ⧸ fc) = ⊤ := by
        rw [Submodule.eq_top_iff']
        intro v
        rw [Ideal.mem_powerTorsion_iff]
        refine ⟨1, fun a ha ↦ ?_⟩
        rw [pow_one] at ha
        ext m
        change Ideal.Quotient.mk fc a * v m = 0
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, zero_mul]
      exact (Module.support_subset_of_injective R_ker.subtype R_ker.injective_subtype).trans
        (support_subset_zeroLocus_of_powerTorsion_eq_top hF_pt)
    have hSC := shortComplex_shortExact_of_function_exact
      R_ker.injective_subtype hπ (fun v ↦ ⟨fun hv ↦ ⟨⟨v, hv⟩, rfl⟩, fun ⟨w, hw⟩ ↦ hw ▸ w.2⟩)
    exact finite_of_exact (ext_contravariant_exact₃ hSC K j)
      (ih (ModuleCat.of A R_ker) hR_supp)
      (finite_ext_pi_fin (ModuleCat.of A (A ⧸ fc)) K (j + 1) (hK (j + 1)) d)

/-- **Melkersson's Proposition 4.1 (`\cite[Proposition 4.1]{Mel}`, `main.tex:306`)**:
Over a Noetherian ring `A`, an `A`-module `M` is `fa`-cofinite and Artinian if and only if
`Supp_A(M) ⊆ V(fa)` and `(0 :_M fa)` (`Submodule.torsionBySet A M fa`) has finite length. -/
theorem cofiniteArtinianClass_iff_support_and_isFiniteLength_torsionBySet [IsNoetherianRing A]
    (fa : Ideal A) (M : ModuleCat.{u} A) :
    cofiniteArtinianClass fa M ↔
      Module.support A M ⊆ PrimeSpectrum.zeroLocus (fa : Set A) ∧
        IsFiniteLength A (Submodule.torsionBySet A M fa) := by
  constructor
  · rintro ⟨⟨hsupp, hExt⟩, hArt⟩
    refine ⟨hsupp, ?_⟩
    rw [isFiniteLength_iff_isNoetherian_isArtinian]
    have : IsArtinian A M := hArt
    have : Module.Finite A (Ext (ModuleCat.of A (A ⧸ fa)) M 0) := hExt 0
    have : Module.Finite A (Submodule.torsionBySet A M fa) :=
      Module.Finite.equiv (extZeroQuotientEquivTorsionBySet fa M)
    exact ⟨inferInstance, inferInstance⟩
  · rintro ⟨hsupp, hlen⟩
    rw [isFiniteLength_iff_isNoetherian_isArtinian] at hlen
    have hNoeth_tors := hlen.1
    have hArt_tors := hlen.2
    have hpt : fa.powerTorsion M = ⊤ := powerTorsion_eq_top_of_support_subset_zeroLocus hsupp
    have hArt_M : IsArtinian A M :=
      isArtinian_of_powerTorsion_of_torsionBySet (IsNoetherian.noetherian fa) hpt hArt_tors
    refine ⟨?_, hArt_M⟩
    classical
    have hgen : ∀ (s : Finset A) (X : ModuleCat.{u} A),
        IsArtinian A X →
        Module.support A X ⊆ PrimeSpectrum.zeroLocus (Ideal.span (s : Set A) : Set A) →
        Module.Finite A (Submodule.torsionBySet A X (Ideal.span (s : Set A))) →
        IsCofinite (Ideal.span (s : Set A)) X := by
      intro s
      induction s using Finset.induction with
      | empty =>
        intro X _ hX_supp hX_tors
        have htop : Submodule.torsionBySet A X (Ideal.span (↑(∅ : Finset A) : Set A)) = ⊤ := by
          ext z
          simp
        have : Module.Finite A
            (Submodule.torsionBySet A X (Ideal.span (↑(∅ : Finset A) : Set A))) :=
          hX_tors
        have : Module.Finite A X := Module.Finite.equiv (LinearEquiv.ofTop _ htop)
        exact isCofinite_of_finite _ X hX_supp
      | @insert x s' _ ih =>
        intro X hX_art hX_supp hX_tors
        let fa' : Ideal A := Ideal.span (s' : Set A)
        let fa_ins : Ideal A := Ideal.span (↑(insert x s') : Set A)
        have hspan : fa_ins = fa' ⊔ Ideal.span ({x} : Set A) := by
          dsimp only [fa_ins, fa']
          rw [Finset.coe_insert, Set.insert_eq, sup_comm, Ideal.span_union]
        have h_xkilled : ∀ (K : ModuleCat.{u} A),
            IsArtinian A K → (∀ z : K, x • z = 0) →
            Module.support A K ⊆ PrimeSpectrum.zeroLocus (fa_ins : Set A) →
            Module.Finite A (Submodule.torsionBySet A K fa_ins) →
            IsCofinite fa_ins K := by
          intro K hK_art hK_x hK_supp hK_tors
          have hK_pt_ins : fa_ins.powerTorsion K = ⊤ :=
            powerTorsion_eq_top_of_support_subset_zeroLocus hK_supp
          have hK_pt' : fa'.powerTorsion K = ⊤ := by
            rw [Submodule.eq_top_iff']
            intro z
            have hz : z ∈ (fa' ⊔ Ideal.span ({x} : Set A)).powerTorsion K := by
              rw [← hspan, hK_pt_ins]
              exact Submodule.mem_top
            obtain ⟨m, hm⟩ := Ideal.mem_powerTorsion_iff.mp hz
            rw [Ideal.mem_powerTorsion_iff]
            exact ⟨m, fun a ha ↦
              hm a (IsConcreteLE.le_iff.mp (Ideal.pow_right_mono le_sup_left m) ha)⟩
          have hK_supp' : Module.support A K ⊆ PrimeSpectrum.zeroLocus (fa' : Set A) :=
            support_subset_zeroLocus_of_powerTorsion_eq_top hK_pt'
          have hle_ins : fa' ≤ fa_ins := hspan ▸ le_sup_left
          have hK_tors_eq : Submodule.torsionBySet A K fa' =
              Submodule.torsionBySet A K fa_ins := by
            ext z
            simp only [Submodule.mem_torsionBySet_iff]
            constructor
            · intro hz ⟨b, hb⟩
              rw [hspan] at hb
              obtain ⟨b₁, hb₁, b₂, hb₂, rfl⟩ := Submodule.mem_sup.mp hb
              obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hb₂
              rw [add_smul, hz ⟨b₁, hb₁⟩, mul_smul, hK_x z, smul_zero, add_zero]
            · intro hz ⟨b, hb⟩
              exact hz ⟨b, IsConcreteLE.le_iff.mp hle_ins hb⟩
          have hK_tors' : Module.Finite A (Submodule.torsionBySet A K fa') := by
            rwa [hK_tors_eq]
          have hK_cof' : IsCofinite fa' K := ih K hK_art hK_supp' hK_tors'
          refine ⟨hK_supp, fun j ↦ ?_⟩
          have hA_supp : Module.support A (ModuleCat.of A (A ⧸ fa_ins)) ⊆
              PrimeSpectrum.zeroLocus (fa' : Set A) := by
            rw [Module.support_eq_zeroLocus]
            have hann : fa' ≤ Module.annihilator A (ModuleCat.of A (A ⧸ fa_ins)) := by
              intro a ha
              rw [Module.mem_annihilator]
              intro q
              obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
              change Ideal.Quotient.mk fa_ins (a * r) = 0
              rw [Ideal.Quotient.eq_zero_iff_mem]
              exact Ideal.mul_mem_right r fa_ins (IsConcreteLE.le_iff.mp hle_ins ha)
            exact PrimeSpectrum.zeroLocus_anti_mono_ideal hann
          exact finite_ext_of_support_subset_zeroLocus fa' K hK_cof'.2 j
            (ModuleCat.of A (A ⧸ fa_ins)) hA_supp
        have h_xpow : ∀ (t : ℕ) (Q : ModuleCat.{u} A),
            IsArtinian A Q → (∀ z : Q, x ^ t • z = 0) →
            Module.support A Q ⊆ PrimeSpectrum.zeroLocus (fa_ins : Set A) →
            Module.Finite A (Submodule.torsionBySet A Q fa_ins) →
            IsCofinite fa_ins Q := by
          intro t
          induction t with
          | zero =>
            intro Q _ hQ0 hQ_supp _
            have : Subsingleton Q := subsingleton_of_forall_eq 0 fun z ↦ by
              simpa using hQ0 z
            exact isCofinite_of_finite fa_ins Q hQ_supp
          | succ t iht =>
            intro Q hQ_art hQ_pow hQ_supp hQ_tors
            have : IsArtinian A Q := hQ_art
            let mx : Q →ₗ[A] Q := DistribSMul.toLinearMap A Q x
            let KQ : Submodule A Q := LinearMap.ker mx
            let RQ : Submodule A Q := LinearMap.range mx
            have hS := shortExact_kerImShortComplex (ModuleCat.ofHom mx)
            have hKQ_supp : Module.support A (ModuleCat.of A KQ) ⊆
                PrimeSpectrum.zeroLocus (fa_ins : Set A) :=
              (Module.support_subset_of_injective KQ.subtype KQ.injective_subtype).trans hQ_supp
            have hKQ_tors : Module.Finite A
                (Submodule.torsionBySet A (ModuleCat.of A KQ) fa_ins) := by
              have : IsNoetherian A (Submodule.torsionBySet A Q fa_ins) :=
                isNoetherian_of_isNoetherianRing_of_finite A _
              have : IsNoetherian A (Submodule.torsionBySet A KQ fa_ins) :=
                isNoetherian_of_injective (torsionBySetLinearMap le_rfl KQ.subtype)
                  (torsionBySetLinearMap_injective le_rfl KQ.injective_subtype)
              infer_instance
            have hKQ_cof : IsCofinite fa_ins (ModuleCat.of A KQ) :=
              h_xkilled (ModuleCat.of A KQ) inferInstance
                (fun z ↦ Subtype.ext z.2) hKQ_supp hKQ_tors
            have hRQ_supp : Module.support A (ModuleCat.of A RQ) ⊆
                PrimeSpectrum.zeroLocus (fa_ins : Set A) :=
              (Module.support_subset_of_injective RQ.subtype RQ.injective_subtype).trans hQ_supp
            have hRQ_pow : ∀ w : RQ, x ^ t • w = 0 := by
              rintro ⟨_, ⟨z, rfl⟩⟩
              apply Subtype.ext
              change x ^ t • (x • z) = 0
              rw [← mul_smul, ← pow_succ]
              exact hQ_pow z
            have hRQ_ext0 : Module.Finite A
                (Ext (ModuleCat.of A (A ⧸ fa_ins)) (ModuleCat.of A RQ) 0) :=
              finite_of_exact
                (ext_covariant_exact₃ (ModuleCat.of A (A ⧸ fa_ins)) hS 0)
                (Module.Finite.equiv (extZeroQuotientEquivTorsionBySet fa_ins Q).symm)
                (hKQ_cof.2 1)
            have hRQ_tors : Module.Finite A
                (Submodule.torsionBySet A (ModuleCat.of A RQ) fa_ins) :=
              Module.Finite.equiv (extZeroQuotientEquivTorsionBySet fa_ins (ModuleCat.of A RQ))
            have hRQ_cof : IsCofinite fa_ins (ModuleCat.of A RQ) :=
              iht (ModuleCat.of A RQ) inferInstance hRQ_pow hRQ_supp hRQ_tors
            refine ⟨hQ_supp, fun j ↦ ?_⟩
            exact finite_of_exact
              (ext_covariant_exact₂ (ModuleCat.of A (A ⧸ fa_ins)) hS j)
              (hKQ_cof.2 j) (hRQ_cof.2 j)
        have : IsArtinian A X := hX_art
        let chain : ℕ →o (Submodule A X)ᵒᵈ :=
          { toFun := fun k ↦ OrderDual.toDual
              (LinearMap.range (DistribSMul.toLinearMap A X (x ^ k)))
            monotone' := fun k₁ k₂ hk ↦ by
              obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
              rintro _ ⟨z, rfl⟩
              refine ⟨x ^ d • z, ?_⟩
              change x ^ k₁ • (x ^ d • z) = (x ^ (k₁ + d)) • z
              rw [← mul_smul, ← pow_add] }
        obtain ⟨t, ht⟩ := IsArtinian.monotone_stabilizes chain
        have ht_eq : LinearMap.range (DistribSMul.toLinearMap A X (x ^ (t + 1))) =
            LinearMap.range (DistribSMul.toLinearMap A X (x ^ t)) :=
          (ht (t + 1) (Nat.le_succ t)).symm
        let N : Submodule A X := LinearMap.range (DistribSMul.toLinearMap A X (x ^ t))
        have hxN_surj : Function.Surjective (DistribSMul.toLinearMap A N x) := by
          rintro ⟨y, ⟨z, rfl⟩⟩
          have hmem : x ^ t • z ∈ LinearMap.range (DistribSMul.toLinearMap A X (x ^ (t + 1))) := by
            rw [ht_eq]
            exact ⟨z, rfl⟩
          obtain ⟨w, hw⟩ := hmem
          refine ⟨⟨x ^ t • w, ⟨w, rfl⟩⟩, Subtype.ext ?_⟩
          change x • (x ^ t • w) = x ^ t • z
          rwa [← mul_smul, ← pow_succ']
        let mxN : N →ₗ[A] N := DistribSMul.toLinearMap A N x
        let KN : Submodule A N := LinearMap.ker mxN
        let SCN := ShortComplex.mk (ModuleCat.ofHom KN.subtype) (ModuleCat.ofHom mxN)
          (by ext w; exact congrArg Subtype.val (LinearMap.mem_ker.mp w.2))
        have hSN : SCN.ShortExact :=
          shortComplex_shortExact_of_function_exact KN.injective_subtype hxN_surj
            (fun w ↦ ⟨fun hw ↦ ⟨⟨w, hw⟩, rfl⟩, fun ⟨u, hu⟩ ↦ hu ▸ u.2⟩)
        have hN_supp : Module.support A (ModuleCat.of A N) ⊆
            PrimeSpectrum.zeroLocus (fa_ins : Set A) :=
          (Module.support_subset_of_injective N.subtype N.injective_subtype).trans hX_supp
        have hN_tors : Module.Finite A (Submodule.torsionBySet A (ModuleCat.of A N) fa_ins) := by
          have : IsNoetherian A (Submodule.torsionBySet A X fa_ins) :=
            isNoetherian_of_isNoetherianRing_of_finite A _
          have : IsNoetherian A (Submodule.torsionBySet A N fa_ins) :=
            isNoetherian_of_injective (torsionBySetLinearMap le_rfl N.subtype)
              (torsionBySetLinearMap_injective le_rfl N.injective_subtype)
          infer_instance
        have hKN_supp : Module.support A (ModuleCat.of A KN) ⊆
            PrimeSpectrum.zeroLocus (fa_ins : Set A) :=
          (Module.support_subset_of_injective KN.subtype KN.injective_subtype).trans hN_supp
        have hKN_tors : Module.Finite A
            (Submodule.torsionBySet A (ModuleCat.of A KN) fa_ins) := by
          have : IsNoetherian A (Submodule.torsionBySet A N fa_ins) :=
            isNoetherian_of_isNoetherianRing_of_finite A _
          have : IsNoetherian A (Submodule.torsionBySet A KN fa_ins) :=
            isNoetherian_of_injective (torsionBySetLinearMap le_rfl KN.subtype)
              (torsionBySetLinearMap_injective le_rfl KN.injective_subtype)
          infer_instance
        have hKN_cof : IsCofinite fa_ins (ModuleCat.of A KN) :=
          h_xkilled (ModuleCat.of A KN) inferInstance
            (fun z ↦ Subtype.ext z.2) hKN_supp hKN_tors
        have hN_cof : IsCofinite fa_ins (ModuleCat.of A N) := by
          refine ⟨hN_supp, fun j ↦ ?_⟩
          cases j with
          | zero =>
            exact Module.Finite.equiv
              (extZeroQuotientEquivTorsionBySet fa_ins (ModuleCat.of A N)).symm
          | succ m =>
            have hx_mem : x ∈ Module.annihilator A (ModuleCat.of A (A ⧸ fa_ins)) := by
              rw [Module.mem_annihilator]
              intro q
              obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
              change Ideal.Quotient.mk fa_ins (x * r) = 0
              rw [Ideal.Quotient.eq_zero_iff_mem]
              have hx_ins : x ∈ fa_ins := by
                rw [hspan]
                exact (IsConcreteLE.le_iff.mp (le_sup_right : Ideal.span ({x} : Set A) ≤ _))
                  (Ideal.mem_span_singleton_self x)
              exact Ideal.mul_mem_right r fa_ins hx_ins
            have hpost_zero : ∀ z : Ext (ModuleCat.of A (A ⧸ fa_ins)) (ModuleCat.of A N) (m + 1),
                Ext.postcompOfLinear (Ext.mk₀ SCN.g) A (ModuleCat.of A (A ⧸ fa_ins))
                  (add_zero (m + 1)) z = 0 := by
              intro z
              have hg_smul : SCN.g = x • 𝟙 (ModuleCat.of A N) := by
                ext w
                rfl
              change z.comp (Ext.mk₀ SCN.g) (add_zero (m + 1)) = 0
              rw [hg_smul, ← Ext.smul_eq_comp_mk₀]
              exact Ext.smul_eq_zero_of_mem_annihilator_left hx_mem z
            have hzero_right : Function.Exact
                (Ext.postcompOfLinear (Ext.mk₀ SCN.f) A (ModuleCat.of A (A ⧸ fa_ins))
                  (add_zero (m + 1)))
                (0 : Ext (ModuleCat.of A (A ⧸ fa_ins)) (ModuleCat.of A N) (m + 1) →ₗ[A] PUnit) := by
              intro z
              refine ⟨fun _ ↦ ?_, fun _ ↦ Subsingleton.elim _ _⟩
              exact (ext_covariant_exact₂ (ModuleCat.of A (A ⧸ fa_ins)) hSN (m + 1) z).mp
                (hpost_zero z)
            exact finite_of_exact hzero_right (hKN_cof.2 (m + 1)) inferInstance
        let Q := ModuleCat.of A (X ⧸ N)
        have hSX := shortComplex_shortExact_of_function_exact
          N.injective_subtype N.mkQ_surjective (LinearMap.exact_subtype_mkQ N)
        have hQ_supp : Module.support A Q ⊆ PrimeSpectrum.zeroLocus (fa_ins : Set A) :=
          (Module.support_subset_of_surjective N.mkQ N.mkQ_surjective).trans hX_supp
        have hQ_pow : ∀ q : Q, x ^ t • q = 0 := by
          intro q
          obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective N q
          change Submodule.Quotient.mk (x ^ t • z) = (0 : X ⧸ N)
          rw [Submodule.Quotient.mk_eq_zero]
          exact ⟨z, rfl⟩
        have hQ_ext0 : Module.Finite A (Ext (ModuleCat.of A (A ⧸ fa_ins)) Q 0) :=
          finite_of_exact (ext_covariant_exact₃ (ModuleCat.of A (A ⧸ fa_ins)) hSX 0)
            (Module.Finite.equiv (extZeroQuotientEquivTorsionBySet fa_ins X).symm)
            (hN_cof.2 1)
        have hQ_tors : Module.Finite A (Submodule.torsionBySet A Q fa_ins) :=
          Module.Finite.equiv (extZeroQuotientEquivTorsionBySet fa_ins Q)
        have hQ_cof : IsCofinite fa_ins Q := h_xpow t Q inferInstance hQ_pow hQ_supp hQ_tors
        refine ⟨hX_supp, fun j ↦ ?_⟩
        exact finite_of_exact (ext_covariant_exact₂ (ModuleCat.of A (A ⧸ fa_ins)) hSX j)
          (hN_cof.2 j) (hQ_cof.2 j)
    obtain ⟨s, hs⟩ := IsNoetherian.noetherian fa
    have hs' : Ideal.span (s : Set A) = fa := hs
    subst hs'
    exact hgen s M hArt_M hsupp (Module.IsNoetherian.finite A _)

scoped instance instContainsZeroCofiniteArtinianClass [IsNoetherianRing A] (fa : Ideal A) :
    (cofiniteArtinianClass fa : ObjectProperty (ModuleCat.{u} A)).ContainsZero where
  exists_zero := ⟨ModuleCat.of A PUnit,
    ModuleCat.isZero_of_subsingleton (ModuleCat.of A PUnit),
    cofiniteArtinianClass_of_isFiniteLength fa (ModuleCat.of A PUnit)
      (isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨inferInstance, inferInstance⟩)
      (by simp)⟩

scoped instance instIsClosedUnderIsomorphismsCofiniteArtinianClass
    (fa : Ideal A) :
    (cofiniteArtinianClass fa : ObjectProperty (ModuleCat.{u} A)).IsClosedUnderIsomorphisms where
  of_iso e hM := by
    rw [cofiniteArtinianClass_iff] at hM ⊢
    have := hM.2
    exact ⟨hM.1.of_linearEquiv e.toLinearEquiv, isArtinian_of_linearEquiv e.toLinearEquiv⟩

scoped instance instIsClosedUnderSubobjectsCofiniteArtinianClass [IsNoetherianRing A]
    (fa : Ideal A) :
    (cofiniteArtinianClass fa : ObjectProperty (ModuleCat.{u} A)).IsClosedUnderSubobjects where
  prop_of_mono {M N} f _ hN := by
    rw [cofiniteArtinianClass_iff_support_and_isFiniteLength_torsionBySet] at hN ⊢
    have hinj := (ModuleCat.mono_iff_injective f).mp ‹_›
    exact ⟨(Module.support_subset_of_injective f.hom hinj).trans hN.1,
      IsFiniteLength.of_injective hN.2 (torsionBySetLinearMap_injective le_rfl hinj)⟩

scoped instance instIsClosedUnderExtensionsCofiniteArtinianClass [IsNoetherianRing A]
    (fa : Ideal A) :
    (cofiniteArtinianClass fa : ObjectProperty (ModuleCat.{u} A)).IsClosedUnderExtensions where
  prop_X₂_of_shortExact {S} hS h₁ h₃ := by
    rw [cofiniteArtinianClass_iff] at h₁ h₃ ⊢
    have hfg : Function.Exact S.f.hom S.g.hom :=
      (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).mp hS.exact
    have := h₁.2
    have := h₃.2
    refine ⟨⟨(Module.support_subset_union_of_exact hfg).trans (Set.union_subset h₁.1.1 h₃.1.1),
      fun i ↦ finite_of_exact (ext_covariant_exact₂ (ModuleCat.of A (A ⧸ fa)) hS i)
        (h₁.1.2 i) (h₃.1.2 i)⟩,
      isArtinian_of_range_eq_ker S.f.hom S.g.hom hfg.linearMap_ker_eq.symm⟩

scoped instance instIsClosedUnderQuotientsCofiniteArtinianClass [IsNoetherianRing A]
    (fa : Ideal A) :
    (cofiniteArtinianClass fa : ObjectProperty (ModuleCat.{u} A)).IsClosedUnderQuotients where
  prop_of_epi {M N} f _ hM := by
    have hsurj : Function.Surjective f.hom := (ModuleCat.epi_iff_surjective f).mp ‹_›
    let K : Submodule A M := LinearMap.ker f.hom
    let SC := ShortComplex.mk (ModuleCat.ofHom K.subtype) f (by ext x; exact x.2)
    have hSC : SC.ShortExact := shortComplex_shortExact_of_function_exact
      K.injective_subtype hsurj (fun x ↦ ⟨fun hx ↦ ⟨⟨x, hx⟩, rfl⟩, fun ⟨y, hy⟩ ↦ hy ▸ y.2⟩)
    have : Mono SC.f := hSC.mono_f
    have hK : cofiniteArtinianClass fa (ModuleCat.of A K) :=
      (cofiniteArtinianClass fa).prop_of_mono SC.f hM
    rw [cofiniteArtinianClass_iff] at hM hK ⊢
    have := hM.2
    refine ⟨⟨(Module.support_subset_of_surjective f.hom hsurj).trans hM.1.1, fun i ↦
      finite_of_exact (ext_covariant_exact₃ (ModuleCat.of A (A ⧸ fa)) hSC i)
        (hM.1.2 i) (hK.1.2 (i + 1))⟩,
      isArtinian_of_surjective M f.hom hsurj⟩

/-- **Melkersson's Corollary 4.4 (`\cite[Corollary 4.4]{Mel}`, `main.tex:191-195`)**:
Over a Noetherian ring `A`, the class `cofiniteArtinianClass fa` of `fa`-cofinite Artinian
`A`-modules is a Serre subcategory of `ModuleCat.{u} A`. -/
scoped instance instIsSerreClassCofiniteArtinianClass [IsNoetherianRing A] (fa : Ideal A) :
    (cofiniteArtinianClass fa : ObjectProperty (ModuleCat.{u} A)).IsSerreClass where

end MelkerssonCofiniteArtinian

end Papers.arxiv_0809_3814
