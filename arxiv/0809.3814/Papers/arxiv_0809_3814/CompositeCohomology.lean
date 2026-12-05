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

public import Papers.arxiv_0809_3814.LowDimComposite
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.RingTheory.KrullDimension.Field

/-!
# Composite Cohomology in Degree One, Arithmetic Rank Two, and Domain Witnesses

This module completes the formalization of Section 2 of Aghapournahr and Melkersson,
*Artinianness of local cohomology modules* (`arXiv:0809.3814`), proving Theorems 2.16 and 2.18
together with concrete joint non-vacuity witnesses under standard Lean axioms:

- **Theorem 2.16 (`\label{T:cofart3}`, `main.tex:324-349`)**:
  `isArtinian_powerTorsion_and_localCohomology_one_of_finite` (plus individual projections
  `isArtinian_localCohomology_zero_localCohomology_one` and
  `isArtinian_localCohomology_one_localCohomology_one`).
- **Theorem 2.18 (`\label{T:cofart5}`, `main.tex:400-422`)**:
  `isArtinian_localCohomology_two_iff_add_two_one_of_arithmeticRank_le_two` and
  `isArtinian_localCohomology_two_iff_add_two_one_of_arithmeticRank_eq_two`.
- **Intended-domain joint non-vacuity witnesses**:
  `serre_quotient_joint_nonvacuity` (over `ℤ` at `(2)`) and
  `composite_cohomology_ara_two_joint_nonvacuity` (over `ℚ[X₀, X₁]` at `(X₀, X₁)`).
-/

@[expose] public section

noncomputable section

universe u

namespace Papers.arxiv_0809_3814

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

section DegreeOneAndArithmeticRankTwo

variable {A : Type u} [CommRing A]

/-- **Theorem 2.16, degree `0` (`\label{T:cofart3}`, `main.tex:324-330`)**:
Let `fa` and `fb` be ideals of a Noetherian ring `A` such that `A ⧸ (fa ⊔ fb)` is Artinian. For
each finite `A`-module `M`, `Γ_fb(H^1_fa(M))` (`H^0_fb(H^1_fa(M))`) is Artinian (in fact
`fa`-cofinite Artinian). -/
theorem isArtinian_localCohomology_zero_localCohomology_one [IsNoetherianRing A]
    {fa fb : Ideal A} (hart : IsArtinianRing (A ⧸ (fa ⊔ fb))) (M : ModuleCat.{u} A)
    [Module.Finite A M] :
    IsArtinian A ((localCohomology fb 0).obj ((localCohomology fa 1).obj M)) := by
  have hcof := cofiniteArtinianClass_localCohomology_zero_localCohomology_of_isCofinite_lt hart M
    (n := 1) (fun i hi ↦ by
      obtain rfl : i = 0 := by omega
      exact isCofinite_localCohomology_zero fa M) 1 le_rfl
  exact hcof.2

/-- **Theorem 2.16, degree `1` (`\label{T:cofart3}`, `main.tex:324-349`)**:
Let `fa` and `fb` be ideals of a Noetherian ring `A` such that `A ⧸ (fa ⊔ fb)` is Artinian. For
each finite `A`-module `M`, `H^1_fb(H^1_fa(M))` is Artinian. -/
theorem isArtinian_localCohomology_one_localCohomology_one [IsNoetherianRing A]
    {fa fb : Ideal A} (hart : IsArtinianRing (A ⧸ (fa ⊔ fb))) (M : ModuleCat.{u} A)
    [Module.Finite A M] :
    IsArtinian A ((localCohomology fb 1).obj ((localCohomology fa 1).obj M)) := by
  let Mbar := ModuleCat.of A (M ⧸ fa.powerTorsion M)
  have : IsNoetherian A M := inferInstance
  have : Module.Finite A Mbar := inferInstance
  let isoMbar := localCohomology.quotientPowerTorsionIsoSucc fa M 0
  let eH1 := ((localCohomology fb 1).mapIso isoMbar).toLinearEquiv
  suffices hMbar : IsArtinian A ((localCohomology fb 1).obj ((localCohomology fa 1).obj Mbar)) by
    exact eH1.isArtinian_iff.mpr hMbar
  have hpt_Mbar : fa.powerTorsion Mbar = ⊥ := by
    change fa.powerTorsion (M ⧸ fa.powerTorsion M) = ⊥
    rw [Ideal.powerTorsion_eq_primaryComponent (I := fa) (M := M),
      Ideal.powerTorsion_eq_primaryComponent]
    exact Ideal.primaryComponent_quotient_primaryComponent (IsNoetherian.noetherian fa)
  have htors_bot : Submodule.torsionBySet A Mbar fa = ⊥ :=
    eq_bot_iff.mpr ((fa.torsionBySet_le_powerTorsion Mbar).trans hpt_Mbar.le)
  obtain ⟨x, hxfa, hx_reg⟩ := (fa.one_le_depth_iff_exists_isSMulRegular Mbar).mp
    ((fa.one_le_depth_iff_torsionBySet_eq_bot Mbar).mpr htors_bot)
  let Qx := ModuleCat.of A (Mbar ⧸ (Ideal.span ({x} : Set A) • (⊤ : Submodule A Mbar)))
  have : Module.Finite A Qx := inferInstance
  let Sx := smulShortComplex Mbar x
  have hSx := shortExact_smulShortComplex hx_reg
  let f_lc := (localCohomology fa 1).map Sx.f
  have hf_eq : f_lc = x • 𝟙 ((localCohomology fa 1).obj Mbar) := by
    have hmx_id : Sx.f = x • 𝟙 Mbar := by ext; rfl
    dsimp only [f_lc]
    rw [hmx_id, Functor.map_smul, CategoryTheory.Functor.map_id]
  have hH0_Mbar : Subsingleton ((localCohomology fa 0).obj Mbar) := by
    have : Subsingleton (fa.powerTorsion Mbar) := hpt_Mbar ▸ inferInstance
    exact (localCohomology.zeroObjLinearEquiv fa Mbar).toEquiv.subsingleton
  have hex_gδ0 := localCohomology.function_exact_map_g_δ fa hSx 0
  have hex_δf0 := localCohomology.function_exact_δ_map_f fa hSx 0
  let eKer : ((localCohomology fa 0).obj Qx) ≃ₗ[A] kerObj f_lc :=
    LinearEquiv.ofBijective
      ((localCohomology.δ fa hSx 0).hom.codRestrict (LinearMap.ker f_lc.hom)
        fun z ↦ (hex_δf0 _).mpr ⟨z, rfl⟩)
      ⟨by
        intro u v huv
        have hdiff : (localCohomology.δ fa hSx 0).hom (u - v) = 0 := by
          rw [map_sub, sub_eq_zero]
          exact congrArg Subtype.val huv
        obtain ⟨w, hw⟩ := (hex_gδ0 (u - v)).mp hdiff
        rw [Subsingleton.elim w 0, map_zero] at hw
        exact sub_eq_zero.mp hw.symm,
       fun ⟨y, hy⟩ ↦ by
         obtain ⟨z, rfl⟩ := (hex_δf0 y).mp hy
         exact ⟨z, rfl⟩⟩
  have hKer_cof : IsCofinite fa (kerObj f_lc) :=
    (isCofinite_localCohomology_zero fa Qx).of_linearEquiv eKer
  have hKer_art : IsArtinian A ((localCohomology fb 1).obj (kerObj f_lc)) :=
    isArtinian_localCohomology_of_isCofinite hart hKer_cof 1
  have hCok_art : IsArtinian A ((localCohomology fb 0).obj (cokerObj f_lc)) := by
    let g_1 := (localCohomology fa 1).map Sx.g
    have hex_fg1 := localCohomology.function_exact_map_f_map_g fa hSx 1
    let jCok : cokerObj f_lc →ₗ[A] (localCohomology fa 1).obj Qx :=
      (LinearMap.range f_lc.hom).liftQ g_1.hom (by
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
    have : IsArtinian A ((localCohomology fb 0).obj ((localCohomology fa 1).obj Qx)) :=
      isArtinian_localCohomology_zero_localCohomology_one hart Qx
    exact isArtinian_of_injective ((localCohomology fb 0).map (ModuleCat.ofHom jCok)).hom
      (localCohomology.injective_map_f_zero fb hSC_cok)
  let H11 := (localCohomology fb 1).obj ((localCohomology fa 1).obj Mbar)
  have hker_H11 : IsArtinian A (kerObj ((localCohomology fb 1).map f_lc)) :=
    kerObj_localCohomology_succ_map_mem (ModuleCat.isArtinianProperty A) fb f_lc 0
      hKer_art hCok_art
  have hmap_H11 : (localCohomology fb 1).map f_lc = x • 𝟙 H11 := by
    rw [hf_eq, Functor.map_smul, CategoryTheory.Functor.map_id]
  have hker_smul : IsArtinian A (LinearMap.ker (DistribSMul.toLinearMap A H11 x)) := by
    rw [hmap_H11] at hker_H11
    exact hker_H11
  have hsupp_H11 : Module.support A H11 ⊆ PrimeSpectrum.zeroLocus (fa : Set A) :=
    (support_localCohomology_subset fb 1 ((localCohomology fa 1).obj Mbar)).trans
      (localCohomology.support_obj_subset_zeroLocus fa 1 Mbar)
  have hpt_fa : fa.powerTorsion H11 = ⊤ :=
    powerTorsion_eq_top_of_support_subset_zeroLocus hsupp_H11
  have hpt_x : (Ideal.span ({x} : Set A)).powerTorsion H11 = ⊤ :=
    eq_top_iff.mpr (hpt_fa.symm.le.trans
      (Ideal.powerTorsion_le_powerTorsion_of_le
        (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hxfa)) H11))
  exact isArtinian_of_powerTorsion_span_singleton x hpt_x hker_smul

/-- **Theorem 2.16 (`\label{T:cofart3}`, `main.tex:324-349`)**:
Let `fa` and `fb` be ideals of a Noetherian ring `A` such that `A ⧸ (fa ⊔ fb)` is Artinian. For
each finite `A`-module `M`, both `Γ_fb(H^1_fa(M))`
(`fb.powerTorsion ((localCohomology fa 1).obj M)`) and `H^1_fb(H^1_fa(M))` are Artinian
`A`-modules. -/
theorem isArtinian_powerTorsion_and_localCohomology_one_of_finite [IsNoetherianRing A]
    {fa fb : Ideal A} (hart : IsArtinianRing (A ⧸ (fa ⊔ fb))) (M : ModuleCat.{u} A)
    [Module.Finite A M] :
    IsArtinian A (fb.powerTorsion ((localCohomology fa 1).obj M)) ∧
    IsArtinian A ((localCohomology fb 1).obj ((localCohomology fa 1).obj M)) := by
  have : IsArtinian A ((localCohomology fb 0).obj ((localCohomology fa 1).obj M)) :=
    isArtinian_localCohomology_zero_localCohomology_one hart M
  exact ⟨isArtinian_of_linearEquiv
    (localCohomology.zeroObjLinearEquiv fb ((localCohomology fa 1).obj M)),
    isArtinian_localCohomology_one_localCohomology_one hart M⟩

/-- **Davis two-generator prime avoidance (`\cite[Exercise 16.8]{Mat}`, `main.tex:407-409`)**:
Over a Noetherian ring `A`, if `(Ideal.span {a₀, b₀}).radical = fa.radical` and `Mbar` is a finite
`A`-module with `fa.powerTorsion Mbar = ⊥`, then there exists `r : A` such that
`x := a₀ + r * b₀` is `Mbar`-regular and `Ideal.span {x, b₀} = Ideal.span {a₀, b₀}`. -/
private lemma exists_regular_first_generator_of_pair [IsNoetherianRing A] {fa : Ideal A}
    {a₀ b₀ : A} (hrad : (Ideal.span ({a₀, b₀} : Set A)).radical = fa.radical)
    (Mbar : ModuleCat.{u} A) [Module.Finite A Mbar] (hpt_bot : fa.powerTorsion Mbar = ⊥) :
    ∃ x : A, IsSMulRegular Mbar x ∧
      Ideal.span ({x, b₀} : Set A) = Ideal.span ({a₀, b₀} : Set A) := by
  classical
  let Ass : Set (Ideal A) := associatedPrimes A Mbar
  have hAss_fin : Ass.Finite := associatedPrimes.finite A Mbar
  have hnot_ab : ∀ p ∈ Ass, ¬ Ideal.span ({a₀, b₀} : Set A) ≤ p := by
    intro p hp hab_le
    have hfa_le : fa ≤ p :=
      Ideal.le_radical.trans (hrad ▸ hp.isPrime.radical_le_iff.mpr hab_le)
    have htors_bot : Submodule.torsionBySet A Mbar fa = ⊥ :=
      eq_bot_iff.mpr ((fa.torsionBySet_le_powerTorsion Mbar).trans hpt_bot.le)
    obtain ⟨a, hafa, ha_reg⟩ := (fa.one_le_depth_iff_exists_isSMulRegular Mbar).mp
      ((fa.one_le_depth_iff_torsionBySet_eq_bot Mbar).mpr htors_bot)
    exact ((fa.exists_mem_isSMulRegular_iff (M := Mbar)).mp ⟨a, hafa, ha_reg⟩) p hp hfa_le
  let MaxAss : Set (Ideal A) := {p ∈ Ass | ∀ q ∈ Ass, p ≤ q → p = q}
  have hMax_fin : MaxAss.Finite := hAss_fin.subset fun _ hp ↦ hp.1
  have hex_max : ∀ p ∈ Ass, ∃ q ∈ MaxAss, p ≤ q := by
    intro p hp
    have : IsNoetherianRing A := inferInstance
    obtain ⟨q, ⟨hq_Ass, hle⟩, hmax⟩ := set_has_maximal_iff_noetherian.mpr ‹_›
      {q : Ideal A | q ∈ Ass ∧ p ≤ q} ⟨p, hp, le_rfl⟩
    refine ⟨q, ⟨hq_Ass, fun q' hq' hqq' ↦ ?_⟩, hle⟩
    by_contra hne
    exact hmax q' ⟨hq', hle.trans hqq'⟩ (lt_of_le_of_ne hqq' hne)
  let Q₁ : Set (Ideal A) := {p ∈ MaxAss | b₀ ∉ p ∧ a₀ ∈ p}
  let Q₂ : Set (Ideal A) := {p ∈ MaxAss | b₀ ∉ p ∧ a₀ ∉ p}
  have hQ₁_fin : Q₁.Finite := hMax_fin.subset fun _ hp ↦ hp.1
  have hQ₂_fin : Q₂.Finite := hMax_fin.subset fun _ hp ↦ hp.1
  let I_Q₂ : Ideal A := ∏ p ∈ hQ₂_fin.toFinset, p
  have hI_not_le : ∀ q ∈ Q₁, ¬ I_Q₂ ≤ q := by
    intro q hq hle
    have hq_prime : q.IsPrime := hq.1.1.isPrime
    have hex_dvd : ∀ (S : Finset (Ideal A)), (∏ p ∈ S, p) ≤ q → ∃ p ∈ S, p ≤ q := by
      intro S
      induction S using Finset.induction with
      | empty =>
        intro htop
        rw [Finset.prod_empty, Ideal.one_eq_top] at htop
        exact absurd (top_unique htop) hq_prime.ne_top
      | @insert p₀ S' hp₀ ih =>
        intro hprod
        rw [Finset.prod_insert hp₀] at hprod
        by_cases hp₀_le : p₀ ≤ q
        · exact ⟨p₀, Finset.mem_insert_self _ _, hp₀_le⟩
        · obtain ⟨c, hcp₀, hcq⟩ : ∃ c ∈ p₀, c ∉ q := by
            by_contra! hall
            exact hp₀_le hall
          refine (ih fun d hd ↦ ?_).imp fun p ⟨hpS, hpq⟩ ↦ ⟨Finset.mem_insert_of_mem hpS, hpq⟩
          have hcd : c * d ∈ q := IsConcreteLE.le_iff.mp hprod (Ideal.mul_mem_mul hcp₀ hd)
          exact (hq_prime.mem_or_mem hcd).resolve_left hcq
    obtain ⟨p, hp_mem, hp_le_q⟩ := hex_dvd hQ₂_fin.toFinset hle
    have hp_Q₂ : p ∈ Q₂ := hQ₂_fin.mem_toFinset.mp hp_mem
    have hp_eq_q : p = q := hp_Q₂.1.2 q hq.1.1 hp_le_q
    exact hp_Q₂.2.2 (hp_eq_q ▸ hq.2.2)
  have hex_r : ∃ r ∈ I_Q₂, ∀ q ∈ Q₁, r ∉ q := by
    by_contra! hall
    have hsub : (I_Q₂ : Set A) ⊆ ⋃ q ∈ Q₁, (q : Set A) := fun a ha ↦ by
      obtain ⟨q, hq, haq⟩ := hall a ha
      exact Set.mem_biUnion hq haq
    obtain ⟨q, hq, hle⟩ :=
      (Ideal.subset_union_prime_finite hQ₁_fin (f := id) 0 0
        fun _ hq _ _ ↦ hq.1.1.isPrime).mp hsub
    exact hI_not_le q hq hle
  obtain ⟨r, hr_mem, hr_notMem⟩ := hex_r
  let x : A := a₀ + r * b₀
  have hx_span : Ideal.span ({x, b₀} : Set A) = Ideal.span ({a₀, b₀} : Set A) := by
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro z (rfl | rfl)
      · exact Ideal.add_mem _ (Ideal.subset_span (Set.mem_insert a₀ {b₀}))
          (Ideal.mul_mem_left _ r (Ideal.subset_span (Set.mem_insert_of_mem a₀ rfl)))
      · exact Ideal.subset_span (Set.mem_insert_of_mem a₀ rfl)
    · rw [Ideal.span_le]
      rintro z (hz | hz)
      · rw [Set.mem_singleton_iff.mp hz]
        have ha₀_eq : a₀ = x - r * b₀ := by dsimp only [x]; ring
        rw [ha₀_eq]
        exact Ideal.sub_mem _ (Ideal.subset_span (Set.mem_insert x {b₀}))
          (Ideal.mul_mem_left _ r (Ideal.subset_span (Set.mem_insert_of_mem x rfl)))
      · rw [Set.mem_singleton_iff.mp hz]
        exact Ideal.subset_span (Set.mem_insert_of_mem x rfl)
  have hx_not_Ass : ∀ p₀ ∈ Ass, x ∉ p₀ := by
    intro p₀ hp₀ hx_p₀
    obtain ⟨p, hp_max, hp₀_le⟩ := hex_max p₀ hp₀
    have hx_p : x ∈ p := IsConcreteLE.le_iff.mp hp₀_le hx_p₀
    have hp_prime : p.IsPrime := hp_max.1.isPrime
    by_cases hvp : b₀ ∈ p
    · have hup : a₀ ∈ p := by
        have hdiff : x - r * b₀ ∈ p := p.sub_mem hx_p (p.mul_mem_left r hvp)
        rwa [show x - r * b₀ = a₀ by dsimp only [x]; ring] at hdiff
      refine hnot_ab p hp_max.1 ?_
      rw [Ideal.span_le]
      rintro z (rfl | rfl)
      · exact hup
      · exact hvp
    · by_cases hup : a₀ ∈ p
      · have hp_Q₁ : p ∈ Q₁ := ⟨hp_max, hvp, hup⟩
        have hrv_p : r * b₀ ∈ p := by
          have hdiff : x - a₀ ∈ p := p.sub_mem hx_p hup
          rwa [show x - a₀ = r * b₀ by dsimp only [x]; ring] at hdiff
        exact (hp_prime.mem_or_mem hrv_p).elim (hr_notMem p hp_Q₁) hvp
      · have hp_Q₂ : p ∈ Q₂ := ⟨hp_max, hvp, hup⟩
        have hr_p : r ∈ p := by
          have hmem : p ∈ hQ₂_fin.toFinset := hQ₂_fin.mem_toFinset.mpr hp_Q₂
          obtain ⟨J_rest, hprod_eq⟩ := Finset.dvd_prod_of_mem (fun q ↦ q) hmem
          have hle_p : I_Q₂ ≤ p := by
            change (∏ q ∈ hQ₂_fin.toFinset, q) ≤ p
            rw [hprod_eq]
            exact Ideal.mul_le_left
          exact IsConcreteLE.le_iff.mp hle_p hr_mem
        have hu_in : a₀ ∈ p := by
          have hdiff : x - r * b₀ ∈ p := p.sub_mem hx_p (p.mul_mem_right b₀ hr_p)
          rwa [show x - r * b₀ = a₀ by dsimp only [x]; ring] at hdiff
        exact hup hu_in
  have hx_reg : IsSMulRegular Mbar x := by
    by_contra hnot_reg
    rw [IsSMulRegular] at hnot_reg
    have hex_ne : ∃ m : Mbar, m ≠ 0 ∧ x • m = 0 := by
      by_contra! hall
      refine hnot_reg fun m₁ m₂ hm ↦ sub_eq_zero.mp ?_
      by_contra hne
      exact hall (m₁ - m₂) hne (by rw [smul_sub]; exact sub_eq_zero.mpr hm)
    obtain ⟨m, hm0, hxm⟩ := hex_ne
    have hx_zd : x ∈ ⋃ p ∈ Ass, (p : Set A) := by
      rw [biUnion_associatedPrimes_eq_zero_divisors]
      exact ⟨m, hm0, hxm⟩
    obtain ⟨p, hp, hxp⟩ := Set.mem_iUnion₂.mp hx_zd
    exact hx_not_Ass p hp hxp
  exact ⟨x, hx_reg, hx_span⟩

/-- Away localization commutes with `H^1_{(x)}(-)` over a Noetherian ring `A`: there is an
`A`-linear equivalence `e : (H^1_{(x)}(X))_y ≃ₗ[A] H^1_{(x)}(X_y)` commuting with the canonical
localization maps `toAwayNatTrans y` (`main.tex:417-418`). -/
private lemma exists_away_principalOne_linearEquiv [IsNoetherianRing A] (x y : A)
    (X : ModuleCat.{u} A) :
    let H1 := (localCohomology (Ideal.span ({x} : Set A)) 1).obj X
    let H1_y := (localCohomology (Ideal.span ({x} : Set A)) 1).obj ((awayModuleFunctor y).obj X)
    ∃ e : ((awayModuleFunctor y).obj H1) ≃ₗ[A] H1_y,
      e.toLinearMap.comp ((toAwayNatTrans y).app H1).hom =
        ((localCohomology (Ideal.span ({x} : Set A)) 1).map ((toAwayNatTrans y).app X)).hom := by
  intro H1 H1_y
  let Sx := Submonoid.powers x
  let Sy := Submonoid.powers y
  let loc_x := LocalizedModule.mkLinearMap Sx X
  let loc_y := LocalizedModule.mkLinearMap Sy X
  let Xx := LocalizedModule Sx X
  let Xy := LocalizedModule Sy X
  let Cok_x := Xx ⧸ LinearMap.range loc_x
  let loc_x_Xy := LocalizedModule.mkLinearMap Sx Xy
  let Cok_x_Xy := LocalizedModule Sx Xy ⧸ LinearMap.range loc_x_Xy
  have hmul_yx : IsLocalizedModule (Submonoid.powers (y * x))
      ((LocalizedModule.mkLinearMap Sy Xx).comp loc_x) :=
    IsLocalizedModule.Away.mul y x X
  have hmul_xy : IsLocalizedModule (Submonoid.powers (y * x))
      (loc_x_Xy.comp loc_y) := by
    rw [mul_comm y x]
    exact IsLocalizedModule.Away.mul x y X
  let swap : LocalizedModule Sy Xx ≃ₗ[A] LocalizedModule Sx Xy :=
    IsLocalizedModule.linearEquiv (Submonoid.powers (y * x))
      ((LocalizedModule.mkLinearMap Sy Xx).comp loc_x) (loc_x_Xy.comp loc_y)
  have hswap_comp : swap.toLinearMap.comp ((LocalizedModule.mkLinearMap Sy Xx).comp loc_x) =
      loc_x_Xy.comp loc_y := by
    ext m
    exact IsLocalizedModule.linearEquiv_apply (Submonoid.powers (y * x))
      ((LocalizedModule.mkLinearMap Sy Xx).comp loc_x) (loc_x_Xy.comp loc_y) m
  let map_Sx_locy := IsLocalizedModule.map Sx loc_x loc_x_Xy loc_y
  have hswap_mkSy : swap.toLinearMap.comp (LocalizedModule.mkLinearMap Sy Xx) = map_Sx_locy := by
    refine IsLocalizedModule.ext Sx loc_x (IsLocalizedModule.map_units loc_x_Xy) ?_
    calc
      (swap.toLinearMap.comp (LocalizedModule.mkLinearMap Sy Xx)).comp loc_x
          = swap.toLinearMap.comp ((LocalizedModule.mkLinearMap Sy Xx).comp loc_x) := rfl
      _ = loc_x_Xy.comp loc_y := hswap_comp
      _ = map_Sx_locy.comp loc_x := (IsLocalizedModule.map_comp Sx loc_x loc_x_Xy loc_y).symm
  let map_Sy_locx := IsLocalizedModule.map Sy loc_y (LocalizedModule.mkLinearMap Sy Xx) loc_x
  have hswap_symm_mapSy : swap.symm.toLinearMap.comp loc_x_Xy = map_Sy_locx := by
    refine IsLocalizedModule.ext Sy loc_y
      (IsLocalizedModule.map_units (LocalizedModule.mkLinearMap Sy Xx)) ?_
    ext m
    change swap.symm (loc_x_Xy (loc_y m)) = map_Sy_locx (loc_y m)
    have h1 : swap.symm ((loc_x_Xy.comp loc_y) m) =
        ((LocalizedModule.mkLinearMap Sy Xx).comp loc_x) m :=
      IsLocalizedModule.linearEquiv_symm_apply (Submonoid.powers (y * x))
        ((LocalizedModule.mkLinearMap Sy Xx).comp loc_x) (loc_x_Xy.comp loc_y) m
    have h2 := IsLocalizedModule.map_apply Sy loc_y (LocalizedModule.mkLinearMap Sy Xx) loc_x m
    rw [h2]
    exact h1
  have hswap_mapSy : swap.toLinearMap.comp map_Sy_locx = loc_x_Xy := by
    rw [← hswap_symm_mapSy]
    ext w
    exact swap.apply_symm_apply (loc_x_Xy w)
  let π_x : Xx →ₗ[A] Cok_x := (LinearMap.range loc_x).mkQ
  let π_Sy := IsLocalizedModule.map Sy (LocalizedModule.mkLinearMap Sy Xx)
    (LocalizedModule.mkLinearMap Sy Cok_x) π_x
  have hπ_Sy_surj : Function.Surjective π_Sy :=
    IsLocalizedModule.map_surjective Sy (LocalizedModule.mkLinearMap Sy Xx)
      (LocalizedModule.mkLinearMap Sy Cok_x) π_x (Submodule.mkQ_surjective _)
  have hex_Sy : Function.Exact map_Sy_locx π_Sy :=
    LocalizedModule.map_exact Sy loc_x π_x (LinearMap.exact_map_mkQ_range loc_x)
  have hker_eq : LinearMap.ker ((LinearMap.range loc_x_Xy).mkQ.comp swap.toLinearMap) =
      LinearMap.ker π_Sy := by
    rw [hex_Sy.linearMap_ker_eq]
    ext w
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
    constructor
    · rintro ⟨w₀, hw₀⟩
      refine ⟨w₀, swap.injective ?_⟩
      have happ := LinearMap.congr_fun hswap_mapSy w₀
      exact happ.trans hw₀
    · rintro ⟨w₀, rfl⟩
      exact ⟨w₀, (LinearMap.congr_fun hswap_mapSy w₀).symm⟩
  let eCok : LocalizedModule Sy Cok_x ≃ₗ[A] Cok_x_Xy :=
    (π_Sy.quotKerEquivOfSurjective hπ_Sy_surj).symm.trans <|
      (Submodule.quotEquivOfEq _ _ hker_eq.symm).trans <|
        (((LinearMap.range loc_x_Xy).mkQ.comp swap.toLinearMap).quotKerEquivOfSurjective
          ((Submodule.mkQ_surjective _).comp swap.surjective))
  have heCok_mk : ∀ z : Xx,
      eCok (LocalizedModule.mkLinearMap Sy Cok_x (π_x z)) =
        (LinearMap.range loc_x_Xy).mkQ (map_Sx_locy z) := by
    intro z
    have hπ_val : π_Sy (LocalizedModule.mkLinearMap Sy Xx z) =
        LocalizedModule.mkLinearMap Sy Cok_x (π_x z) :=
      IsLocalizedModule.map_apply Sy (LocalizedModule.mkLinearMap Sy Xx)
        (LocalizedModule.mkLinearMap Sy Cok_x) π_x z
    rw [← hπ_val]
    let eqv1 := π_Sy.quotKerEquivOfSurjective hπ_Sy_surj
    have hsymm : eqv1.symm (π_Sy (LocalizedModule.mkLinearMap Sy Xx z)) =
        Submodule.Quotient.mk (LocalizedModule.mkLinearMap Sy Xx z) :=
      eqv1.injective (by rw [eqv1.apply_symm_apply]; rfl)
    dsimp only [eCok, LinearEquiv.trans_apply]
    rw [hsymm]
    have happ := LinearMap.congr_fun hswap_mkSy z
    change (LinearMap.range loc_x_Xy).mkQ ((swap.toLinearMap.comp
      (LocalizedModule.mkLinearMap Sy Xx)) z) = _
    rw [happ]
  let pEquiv_X := localCohomology.principalOneEquivCokerAwayOfIsNoetherianRing x X
  let pEquiv_Xy := localCohomology.principalOneEquivCokerAwayOfIsNoetherianRing x
    ((awayModuleFunctor y).obj X)
  let eLoc_p : ((awayModuleFunctor y).obj H1) ≃ₗ[A] LocalizedModule Sy Cok_x :=
    LinearEquiv.ofBijective
      (IsLocalizedModule.map Sy (LocalizedModule.mkLinearMap Sy H1)
        (LocalizedModule.mkLinearMap Sy Cok_x) pEquiv_X.toLinearMap)
      ⟨IsLocalizedModule.map_injective Sy _ _ _ pEquiv_X.injective,
       IsLocalizedModule.map_surjective Sy _ _ _ pEquiv_X.surjective⟩
  let e : ((awayModuleFunctor y).obj H1) ≃ₗ[A] H1_y :=
    eLoc_p.trans (eCok.trans pEquiv_Xy.symm)
  refine ⟨e, ?_⟩
  ext h
  change pEquiv_Xy.symm (eCok (eLoc_p (((toAwayNatTrans y).app H1).hom h))) =
    (((localCohomology (Ideal.span ({x} : Set A)) 1).map ((toAwayNatTrans y).app X)).hom h)
  refine pEquiv_Xy.symm_apply_eq.mpr ?_
  have heLoc_val : eLoc_p (((toAwayNatTrans y).app H1).hom h) =
      LocalizedModule.mkLinearMap Sy Cok_x (pEquiv_X h) :=
    IsLocalizedModule.map_apply Sy (LocalizedModule.mkLinearMap Sy H1)
      (LocalizedModule.mkLinearMap Sy Cok_x) pEquiv_X.toLinearMap h
  rw [heLoc_val]
  obtain ⟨z, hz⟩ := Submodule.mkQ_surjective (LinearMap.range loc_x) (pEquiv_X h)
  rw [← hz, heCok_mk z]
  have hp_X : pEquiv_X h = localCohomology.principalOneToCokerAway x X h :=
    localCohomology.principalOneEquivCokerAwayOfIsNoetherianRing_apply x X h
  have hp_Xy : pEquiv_Xy (((localCohomology (Ideal.span ({x} : Set A)) 1).map
      ((toAwayNatTrans y).app X)).hom h) =
      localCohomology.cokerAwayMap x ((toAwayNatTrans y).app X)
        (localCohomology.principalOneToCokerAway x ((𝟭 (ModuleCat A)).obj X) h) :=
    (localCohomology.principalOneEquivCokerAwayOfIsNoetherianRing_apply x _ _).trans
      (localCohomology.principalOneToCokerAway_map x ((toAwayNatTrans y).app X) h)
  have harg : localCohomology.principalOneToCokerAway x ((𝟭 (ModuleCat A)).obj X) h =
      (LinearMap.range loc_x).mkQ z := hp_X.symm.trans hz.symm
  have hz_eq : (LinearMap.range loc_x_Xy).mkQ (map_Sx_locy z) =
      localCohomology.cokerAwayMap x ((toAwayNatTrans y).app X)
        ((LinearMap.range loc_x).mkQ z) := by
    induction z using LocalizedModule.induction_on with
    | h m s =>
      have hmap_mk : map_Sx_locy (LocalizedModule.mk m s) = LocalizedModule.mk (loc_y m) s :=
        IsLocalizedModule.map_LocalizedModules Sx loc_y m s
      have hcok_mk : localCohomology.cokerAwayMap x ((toAwayNatTrans y).app X)
          ((LinearMap.range loc_x).mkQ (LocalizedModule.mk m s)) =
          (LinearMap.range loc_x_Xy).mkQ (LocalizedModule.mk (loc_y m) s) :=
        localCohomology.cokerAwayMap_mk x ((toAwayNatTrans y).app X) m s
      exact (congrArg (LinearMap.range loc_x_Xy).mkQ hmap_mk).trans hcok_mk.symm
  exact hz_eq.trans ((congrArg (localCohomology.cokerAwayMap x ((toAwayNatTrans y).app X))
    harg).symm.trans hp_Xy.symm)

/-- **Theorem 2.18 (`\label{T:cofart5}`, `main.tex:400-422`, `ara(fa) ≤ 2` form)**:
Let `fa` and `fb` be ideals of a Noetherian ring `A` such that `A ⧸ (fa ⊔ fb)` is Artinian, and
assume `arithmeticRank fa ≤ 2`. Then for each finite `A`-module `M` and each `i : ℕ`,
`H^i_fb(H^2_fa(M))` is Artinian if and only if `H^{i+2}_fb(H^1_fa(M))` is Artinian. -/
theorem isArtinian_localCohomology_two_iff_add_two_one_of_arithmeticRank_le_two
    [IsNoetherianRing A] {fa fb : Ideal A} (hart : IsArtinianRing (A ⧸ (fa ⊔ fb)))
    (hara : arithmeticRank fa ≤ 2) (M : ModuleCat.{u} A) [Module.Finite A M] (i : ℕ) :
    IsArtinian A ((localCohomology fb i).obj ((localCohomology fa 2).obj M)) ↔
      IsArtinian A ((localCohomology fb (i + 2)).obj ((localCohomology fa 1).obj M)) := by
  let Mbar := ModuleCat.of A (M ⧸ fa.powerTorsion M)
  have : IsNoetherian A M := inferInstance
  have : Module.Finite A Mbar := inferInstance
  let iso1 := localCohomology.quotientPowerTorsionIsoSucc fa M 0
  let iso2 := localCohomology.quotientPowerTorsionIsoSucc fa M 1
  change IsArtinian A ((localCohomology fb i).obj ((localCohomology fa (1 + 1)).obj
      (ModuleCat.of A M))) ↔
    IsArtinian A ((localCohomology fb (i + 2)).obj ((localCohomology fa (0 + 1)).obj
      (ModuleCat.of A M)))
  rw [(((localCohomology fb i).mapIso iso2).toLinearEquiv).isArtinian_iff,
    (((localCohomology fb (i + 2)).mapIso iso1).toLinearEquiv).isArtinian_iff]
  have hpt_Mbar : fa.powerTorsion Mbar = ⊥ := by
    change fa.powerTorsion (M ⧸ fa.powerTorsion M) = ⊥
    rw [Ideal.powerTorsion_eq_primaryComponent (I := fa) (M := M),
      Ideal.powerTorsion_eq_primaryComponent]
    exact Ideal.primaryComponent_quotient_primaryComponent (IsNoetherian.noetherian fa)
  obtain ⟨a₀, b₀, hrad_ab⟩ := exists_pair_radical_eq_of_arithmeticRank_le_two hara
  obtain ⟨x, hx_reg, hspan_xb⟩ := exists_regular_first_generator_of_pair hrad_ab Mbar hpt_Mbar
  let y : A := b₀
  let Ix : Ideal A := Ideal.span ({x} : Set A)
  let Iy : Ideal A := Ideal.span ({y} : Set A)
  have hrad_xy : (Ix ⊔ Iy).radical = fa.radical := by
    have hsup : Ix ⊔ Iy = Ideal.span ({x, b₀} : Set A) := by
      dsimp only [Ix, Iy, y]
      rw [← Ideal.span_union, Set.singleton_union]
    rw [hsup, hspan_xb, hrad_ab]
  let iso_fa1 := (localCohomology.isoOfSameRadical hrad_xy.symm 1).app Mbar
  let iso_fa2 := (localCohomology.isoOfSameRadical hrad_xy.symm 2).app Mbar
  rw [(((localCohomology fb i).mapIso iso_fa2).toLinearEquiv).isArtinian_iff,
    (((localCohomology fb (i + 2)).mapIso iso_fa1).toLinearEquiv).isArtinian_iff]
  obtain ⟨δ, _, hex1, hex2, hex3⟩ := exists_localCohomology_sup_span_singleton_exact Ix y Mbar
  let f := (localCohomology Ix 1).map ((toAwayNatTrans y).app Mbar)
  have hH0_My : Subsingleton ((localCohomology Ix 0).obj ((awayModuleFunctor y).obj Mbar)) := by
    have hx_reg_My : IsSMulRegular ((awayModuleFunctor y).obj Mbar) x := by
      have hinj_mx : Function.Injective (DistribSMul.toLinearMap A Mbar x) :=
        fun a b hab ↦ hx_reg hab
      have hinj_loc := IsLocalizedModule.map_injective (Submonoid.powers y)
        (LocalizedModule.mkLinearMap (Submonoid.powers y) Mbar)
        (LocalizedModule.mkLinearMap (Submonoid.powers y) Mbar)
        (DistribSMul.toLinearMap A Mbar x) hinj_mx
      intro z₁ z₂ hz
      refine hinj_loc ?_
      have hcomm : ∀ z : LocalizedModule (Submonoid.powers y) Mbar,
          IsLocalizedModule.map (Submonoid.powers y)
            (LocalizedModule.mkLinearMap (Submonoid.powers y) Mbar)
            (LocalizedModule.mkLinearMap (Submonoid.powers y) Mbar)
            (DistribSMul.toLinearMap A Mbar x) z = x • z := by
        intro z
        induction z using LocalizedModule.induction_on with
        | h m s =>
          rw [IsLocalizedModule.map_LocalizedModules, LocalizedModule.smul'_mk]
          rfl
      rw [hcomm z₁, hcomm z₂]
      exact hz
    have hpt_My : Ix.powerTorsion ((awayModuleFunctor y).obj Mbar) = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro z hz
      obtain ⟨k, hk⟩ := Ideal.mem_powerTorsion_iff.mp hz
      have hxk : x ^ k • z = 0 := hk (x ^ k) (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self x) k)
      have hpow_reg : IsSMulRegular ((awayModuleFunctor y).obj Mbar) (x ^ k) := hx_reg_My.pow k
      exact hpow_reg (hxk.trans (smul_zero (x ^ k)).symm)
    have : Subsingleton (Ix.powerTorsion ((awayModuleFunctor y).obj Mbar)) :=
      hpt_My ▸ inferInstance
    exact (localCohomology.zeroObjLinearEquiv Ix _).toEquiv.subsingleton
  have hH2_Ix : Subsingleton ((localCohomology Ix 2).obj Mbar) :=
    ModuleCat.isZero_iff_subsingleton.mp
      (localCohomology.isZero_principal_add_two_of_isNoetherianRing x 0 Mbar)
  let u1 := localCohomologySupLeftHom Ix Iy 1 Mbar
  have hu1_inj : Function.Injective u1.hom := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro z hz
    obtain ⟨w, rfl⟩ := (hex3 0 z).mp hz
    rw [Subsingleton.elim w 0, map_zero]
  let eKer_f : ((localCohomology (Ix ⊔ Iy) 1).obj Mbar) ≃ₗ[A] kerObj f :=
    LinearEquiv.ofBijective
      (u1.hom.codRestrict (LinearMap.ker f.hom)
        fun z ↦ (hex1 1 (u1.hom z)).mpr ⟨z, rfl⟩)
      ⟨fun a b hab ↦ hu1_inj (congrArg Subtype.val hab),
       fun ⟨w, hw⟩ ↦ by
         obtain ⟨z, rfl⟩ := (hex1 1 w).mp hw
         exact ⟨z, rfl⟩⟩
  have hδ1_surj : Function.Surjective (δ 1).hom := fun z ↦
    (hex3 1 z).mp (Subsingleton.elim _ _)
  let eCok_f : cokerObj f ≃ₗ[A] ((localCohomology (Ix ⊔ Iy) 2).obj Mbar) :=
    (Submodule.quotEquivOfEq _ _ (hex2 1).linearMap_ker_eq.symm).trans
      ((δ 1).hom.quotKerEquivOfSurjective hδ1_surj)
  let N1 := (localCohomology Ix 1).obj Mbar
  obtain ⟨eAway, heAway_comp⟩ := exists_away_principalOne_linearEquiv x y Mbar
  have hf_eq : f = (toAwayNatTrans y).app N1 ≫ eAway.toModuleIso.hom := by
    apply ModuleCat.hom_ext
    exact heAway_comp.symm
  obtain ⟨δ_fb, _, hex1_fb, hex2_fb, _⟩ := exists_localCohomology_sup_span_singleton_exact fb y N1
  have hN1_cof : IsCofinite Ix N1 := isCofinite_localCohomology_of_isPrincipal Mbar 1
  have hart_x_fby : IsArtinianRing (A ⧸ (Ix ⊔ (fb ⊔ Iy))) := by
    rw [isArtinianRing_iff_isNoetherianRing_krullDimLE_zero]
    refine ⟨inferInstance, Ring.krullDimLE_iff.mpr ?_⟩
    rw [← Ideal.topologicalKrullDim_zeroLocus]
    have hzl : PrimeSpectrum.zeroLocus ((Ix ⊔ (fb ⊔ Iy) : Ideal A) : Set A) =
        PrimeSpectrum.zeroLocus ((fa ⊔ fb : Ideal A) : Set A) := by
      rw [← PrimeSpectrum.zeroLocus_radical, ← PrimeSpectrum.zeroLocus_radical (fa ⊔ fb : Ideal A)]
      congr 1
      have hassoc : Ix ⊔ (fb ⊔ Iy) = (Ix ⊔ Iy) ⊔ fb := by ac_rfl
      rw [hassoc, Ideal.radical_sup, hrad_xy, ← Ideal.radical_sup]
    rw [hzl, Ideal.topologicalKrullDim_zeroLocus]
    exact Ring.krullDimLE_iff.mp (isArtinianRing_iff_isNoetherianRing_krullDimLE_zero.mp hart).2
  have hOuter_art : ∀ j : ℕ, IsArtinian A ((localCohomology (fb ⊔ Iy) j).obj N1) :=
    fun j ↦ isArtinian_localCohomology_of_isCofinite hart_x_fby hN1_cof j
  let g_away : ∀ j : ℕ, (localCohomology fb j).obj N1 ⟶
      (localCohomology fb j).obj ((awayModuleFunctor y).obj N1) :=
    fun j ↦ (localCohomology fb j).map ((toAwayNatTrans y).app N1)
  have hker_f_j : ∀ j : ℕ, IsArtinian A (kerObj ((localCohomology fb j).map f)) := by
    intro j
    have hker_g : IsArtinian A (kerObj (g_away j)) :=
      kerObj_mem_of_exact_left (ModuleCat.isArtinianProperty A) (hex1_fb j) (hOuter_art j)
    have hiso_map : (localCohomology fb j).map f =
        g_away j ≫ ((localCohomology fb j).mapIso eAway.toModuleIso).hom := by
      rw [hf_eq, Functor.map_comp, Functor.mapIso_hom]
    rw [hiso_map]
    let isoEnd := (localCohomology fb j).mapIso eAway.toModuleIso
    have hinj_iso : Function.Injective isoEnd.hom.hom :=
      isoEnd.toLinearEquiv.injective
    have hsub_iso : Subsingleton (kerObj isoEnd.hom) :=
      subsingleton_iff.mpr fun a b ↦ Subtype.ext (hinj_iso (a.2.trans b.2.symm))
    exact kerObj_comp_of_left_of_right (ModuleCat.isArtinianProperty A) _ _ hker_g
      (prop_of_subsingleton (ModuleCat.isArtinianProperty A) _)
  have hcoker_f_j : ∀ j : ℕ, IsArtinian A (cokerObj ((localCohomology fb j).map f)) := by
    intro j
    have hcoker_g : IsArtinian A (cokerObj (g_away j)) :=
      cokerObj_mem_of_exact_right (ModuleCat.isArtinianProperty A) (hex2_fb j) (hOuter_art (j + 1))
    have hiso_map : (localCohomology fb j).map f =
        g_away j ≫ ((localCohomology fb j).mapIso eAway.toModuleIso).hom := by
      rw [hf_eq, Functor.map_comp, Functor.mapIso_hom]
    rw [hiso_map]
    let isoEnd := (localCohomology fb j).mapIso eAway.toModuleIso
    have hsurj_iso : Function.Surjective isoEnd.hom.hom :=
      isoEnd.toLinearEquiv.surjective
    have htop_range : LinearMap.range isoEnd.hom.hom = ⊤ :=
      LinearMap.range_eq_top.mpr hsurj_iso
    have hsub_iso : Subsingleton (cokerObj isoEnd.hom) := by
      change Subsingleton (_ ⧸ LinearMap.range isoEnd.hom.hom)
      rw [htop_range]
      infer_instance
    exact cokerObj_comp_of_left_of_right (ModuleCat.isArtinianProperty A) _ _ hcoker_g
      (prop_of_subsingleton (ModuleCat.isArtinianProperty A) _)
  have hiff := (localCohomology_add_two_ker_mem_iff_coker_mem
    (ModuleCat.isArtinianProperty A) fb f hker_f_j hcoker_f_j i).symm
  exact (((localCohomology fb i).mapIso eCok_f.symm.toModuleIso).toLinearEquiv.isArtinian_iff.trans
    hiff).trans
    (((localCohomology fb (i + 2)).mapIso eKer_f.symm.toModuleIso).toLinearEquiv.isArtinian_iff)

/-- **Theorem 2.18 (`\label{T:cofart5}`, `main.tex:400-422`, exact `ara(fa) = 2` form)**:
Let `fa` and `fb` be ideals of a Noetherian ring `A` such that `A ⧸ (fa ⊔ fb)` is Artinian. Assume
`arithmeticRank fa = 2`. Then for each finite `A`-module `M` and each `i : ℕ`,
`H^i_fb(H^2_fa(M))` is Artinian if and only if `H^{i+2}_fb(H^1_fa(M))` is Artinian. -/
theorem isArtinian_localCohomology_two_iff_add_two_one_of_arithmeticRank_eq_two
    [IsNoetherianRing A] {fa fb : Ideal A} (hart : IsArtinianRing (A ⧸ (fa ⊔ fb)))
    (hara : arithmeticRank fa = 2) (M : ModuleCat.{u} A) [Module.Finite A M] (i : ℕ) :
    IsArtinian A ((localCohomology fb i).obj ((localCohomology fa 2).obj M)) ↔
      IsArtinian A ((localCohomology fb (i + 2)).obj ((localCohomology fa 1).obj M)) :=
  isArtinian_localCohomology_two_iff_add_two_one_of_arithmeticRank_le_two hart hara.le M i

end DegreeOneAndArithmeticRankTwo

section JointNonvacuityWitnesses

/-- **Concrete joint non-vacuity witness (`ℤ` at `(2)`)**: instantiates the standing Noetherian
hypotheses, principal cofiniteness, Artinian quotient `ℤ ⧸ ((2) ⊔ (2))`, positive cohomological
dimension `cd((2), ℤ) = 1`, `H^1_{(2)}(ℤ) = 2 H^1_{(2)}(ℤ)` (Corollary 2.7), non-finiteness of
`H^1_{(2)}(ℤ)` (Corollary 2.8), `fa`-cofinite Artinianness of `H^1_{(2)}(ℤ)` and
`H^0_{(2)}(H^1_{(2)}(ℤ))` (Proposition 2.9, Corollary 2.10, Lemma 2.13, Corollaries 2.14–2.15),
and Artinianness of `H^i_{(2)}(H^j_{(2)}(ℤ))` (Theorems 2.11, 2.12, 2.16) with genuinely nontrivial
cohomology. -/
theorem serre_quotient_joint_nonvacuity :
    let fa : Ideal ℤ := Ideal.span {(2 : ℤ)}
    let M : ModuleCat.{0} ℤ := ModuleCat.of ℤ ℤ
    IsArtinianRing (ℤ ⧸ (fa ⊔ fa)) ∧
    cohomologicalDimension fa M = 1 ∧
    Nontrivial ((localCohomology fa 1).obj M) ∧
    fa • (⊤ : Submodule ℤ ((localCohomology fa 1).obj M)) = ⊤ ∧
    ¬ Module.Finite ℤ ((localCohomology fa 1).obj M) ∧
    cofiniteArtinianClass fa ((localCohomology fa 0).obj ((localCohomology fa 1).obj M)) ∧
    Nontrivial ((localCohomology fa 0).obj ((localCohomology fa 1).obj M)) ∧
    IsArtinian ℤ ((localCohomology fa 1).obj ((localCohomology fa 1).obj M)) := by
  intro fa M
  have hsup_eq : fa ⊔ fa = fa := sup_idem fa
  have hart : IsArtinianRing (ℤ ⧸ (fa ⊔ fa)) := by
    rw [hsup_eq]
    have hsurj : Function.Surjective (fun b : Fin 2 ↦ Ideal.Quotient.mk fa (b.val : ℤ)) := by
      intro q
      obtain ⟨n, rfl⟩ := Ideal.Quotient.mk_surjective q
      rcases Int.emod_two_eq_zero_or_one n with h0 | h1
      · refine ⟨0, ?_⟩
        dsimp only
        rw [Fin.val_zero, Nat.cast_zero, eq_comm, Ideal.Quotient.eq]
        rw [sub_zero, Ideal.mem_span_singleton]
        exact ⟨n / 2, by omega⟩
      · refine ⟨1, ?_⟩
        dsimp only
        rw [Fin.val_one, Nat.cast_one, eq_comm, Ideal.Quotient.eq, Ideal.mem_span_singleton]
        exact ⟨n / 2, by omega⟩
    have : Finite (ℤ ⧸ fa) := Finite.of_surjective _ hsurj
    exact isArtinian_of_finite
  have hcd : HasCohomologicalDimension fa M 1 := hasCohomologicalDimension_span_two_int
  have hcd_val : cohomologicalDimension fa M = (1 : WithBot ℕ∞) :=
    (cohomologicalDimension_eq_natCast_iff fa M 1).mpr hcd
  have hnt1 : Nontrivial ((localCohomology fa 1).obj M) := hcd.1
  have hsmul := smul_top_localCohomology_eq_top_of_hasCohomologicalDimension Nat.zero_lt_one hcd
  have hnotfg := not_finite_localCohomology_of_hasCohomologicalDimension Nat.zero_lt_one hcd
  have hcof01 : cofiniteArtinianClass fa
      ((localCohomology fa 0).obj ((localCohomology fa 1).obj M)) :=
    cofiniteArtinianClass_localCohomology_zero_localCohomology_of_isCofinite_lt hart M (n := 1)
      (fun i hi ↦ by
        rcases Nat.lt_one_iff.mp hi with rfl
        exact isCofinite_localCohomology_zero fa M)
      1 le_rfl
  have hpt1 : fa.powerTorsion ((localCohomology fa 1).obj M) = ⊤ :=
    localCohomology.powerTorsion_obj_eq_top fa 1 M
  let e01 : ((localCohomology fa 0).obj ((localCohomology fa 1).obj M)) ≃ₗ[ℤ]
      ((localCohomology fa 1).obj M) :=
    (localCohomology.zeroObjLinearEquiv fa _).trans (LinearEquiv.ofTop _ hpt1)
  have hnt01 : Nontrivial ((localCohomology fa 0).obj ((localCohomology fa 1).obj M)) :=
    e01.toEquiv.nontrivial
  have hart11 : IsArtinian ℤ ((localCohomology fa 1).obj ((localCohomology fa 1).obj M)) :=
    isArtinian_localCohomology_one_localCohomology_one hart M
  exact ⟨hart, hcd_val, hnt1, hsmul, hnotfg, hcof01, hnt01, hart11⟩

/-- **Concrete joint non-vacuity witness (`ℚ[X₀, X₁]` at `(X₀, X₁)`)**: certifies `arithmeticRank
fa = 2` (exact hypothesis of Theorem 2.18), `IsArtinianRing (A ⧸ (fa ⊔ fb))`,
`cohomologicalDimension fa M = 2`, nontriviality and Artinianness of `H^0_fb(H^2_fa(M))`, and
Artinianness of `H^2_fb(H^1_fa(M))` via Theorem 2.18. -/
theorem composite_cohomology_ara_two_joint_nonvacuity :
    let A := MvPolynomial (Fin 2) ℚ
    let fa : Ideal A :=
      Ideal.span ({MvPolynomial.X (0 : Fin 2)} : Set A) ⊔
        Ideal.span ({MvPolynomial.X (1 : Fin 2)} : Set A)
    let M : ModuleCat.{0} A := ModuleCat.of A A
    IsArtinianRing (A ⧸ (fa ⊔ fa)) ∧
    arithmeticRank fa = 2 ∧
    cohomologicalDimension fa M = 2 ∧
    Nontrivial ((localCohomology fa 2).obj M) ∧
    Nontrivial ((localCohomology fa 0).obj ((localCohomology fa 2).obj M)) ∧
    IsArtinian A ((localCohomology fa 0).obj ((localCohomology fa 2).obj M)) ∧
    IsArtinian A ((localCohomology fa 2).obj ((localCohomology fa 1).obj M)) := by
  intro A fa M
  have hker_eval : RingHom.ker (MvPolynomial.eval (0 : Fin 2 → ℚ)) = fa := by
    apply le_antisymm
    · intro p hp
      rw [RingHom.mem_ker] at hp
      have hdiff : ∀ g : A, g - MvPolynomial.C (MvPolynomial.eval (0 : Fin 2 → ℚ) g) ∈ fa := by
        intro g
        induction g using MvPolynomial.induction_on with
        | C q => simp
        | add f₁ f₂ hf₁ hf₂ =>
          rw [map_add, map_add, add_sub_add_comm]
          exact fa.add_mem hf₁ hf₂
        | mul_X f j ih =>
          simp only [map_mul, MvPolynomial.eval_X, Pi.zero_apply, mul_zero, map_zero, sub_zero]
          fin_cases j
          · exact fa.mul_mem_left f
              (Ideal.mem_sup_left (Ideal.mem_span_singleton_self (MvPolynomial.X 0)))
          · exact fa.mul_mem_left f
              (Ideal.mem_sup_right (Ideal.mem_span_singleton_self (MvPolynomial.X 1)))
      have hp' := hdiff p
      rwa [hp, map_zero, sub_zero] at hp'
    · refine sup_le ?_ ?_
      · rw [Ideal.span_le]
        rintro _ rfl
        rw [SetLike.mem_coe, RingHom.mem_ker, MvPolynomial.eval_X]
        rfl
      · rw [Ideal.span_le]
        rintro _ rfl
        rw [SetLike.mem_coe, RingHom.mem_ker, MvPolynomial.eval_X]
        rfl
  let eRat : (A ⧸ fa) ≃+* ℚ :=
    (Ideal.quotEquivOfEq hker_eval.symm).trans
      (RingHom.quotientKerEquivOfSurjective (f := MvPolynomial.eval (0 : Fin 2 → ℚ))
        fun q ↦ ⟨MvPolynomial.C q, MvPolynomial.eval_C q⟩)
  have hart : IsArtinianRing (A ⧸ (fa ⊔ fa)) := by
    rw [sup_idem]
    exact eRat.symm.surjective.isArtinianRing
  have hdepth2 : fa.depth M = (2 : ℕ∞) := MvPolynomial.depth_span_X_zero_sup_span_X_one_rat
  have hnt2 : Nontrivial ((localCohomology fa 2).obj M) :=
    localCohomology.nontrivial_obj_of_depth_eq fa M hdepth2
  let gen2 : Fin 2 → A := ![MvPolynomial.X 0, MvPolynomial.X 1]
  have hspan_gen2 : Ideal.span (Set.range gen2) = fa := by
    have hrange : Set.range gen2 = {MvPolynomial.X 0, MvPolynomial.X 1} := by
      ext p
      simp [gen2, or_comm]
    rw [hrange, ← Set.singleton_union, Ideal.span_union]
  have hvan_gt2 : ∀ i > 2, Subsingleton ((localCohomology fa i).obj M) := by
    intro i hi
    have hzero : IsZero ((localCohomology.cechCohomology gen2 i).obj M) :=
      localCohomology.isZero_cechCohomology_of_card_lt gen2 (by simpa using hi) M
    exact ModuleCat.isZero_iff_subsingleton.mp
      (hzero.of_iso ((localCohomology.isoCechOfSpanEq gen2 hspan_gen2 i).app M))
  have hcd2 : cohomologicalDimension fa M = (2 : WithBot ℕ∞) :=
    (cohomologicalDimension_eq_natCast_iff fa M 2).mpr ⟨hnt2, hvan_gt2⟩
  have hara_le2 : arithmeticRank fa ≤ 2 := by
    classical
    rw [arithmeticRank_le_iff]
    let s2 : Finset A := {MvPolynomial.X 0, MvPolynomial.X 1}
    refine ⟨s2, Finset.card_insert_le _ _, ?_⟩
    have hcoe : (s2 : Set A) = Set.range gen2 := by
      ext p
      simp [s2, gen2, or_comm]
    rw [hcoe, hspan_gen2]
  have hara_not_le1 : ¬ (arithmeticRank fa ≤ 1) := by
    intro hle1
    obtain ⟨s1, hcard1, hrad1⟩ := (arithmeticRank_le_iff fa 1).mp hle1
    have hcases : s1.card = 0 ∨ s1.card = 1 := by omega
    have hex_f1 : ∃ f1 : Fin 1 → A, (Ideal.span (Set.range f1)).radical = fa.radical := by
      rcases hcases with h0 | h1
      · rw [Finset.card_eq_zero.mp h0] at hrad1
        refine ⟨fun _ ↦ 0, ?_⟩
        have hr0 : Set.range (fun _ : Fin 1 ↦ (0 : A)) = {0} := by ext; simp
        rw [hr0, Ideal.span_singleton_zero]
        simpa using hrad1
      · obtain ⟨g, rfl⟩ := Finset.card_eq_one.mp h1
        refine ⟨fun _ ↦ g, ?_⟩
        have hrg : Set.range (fun _ : Fin 1 ↦ g) = {g} := by ext; simp
        rw [hrg]
        simpa using hrad1
    obtain ⟨f1, hf1⟩ := hex_f1
    have hzero2 : IsZero ((localCohomology.cechCohomology f1 2).obj M) :=
      localCohomology.isZero_cechCohomology_of_card_lt f1
        (by decide : Fintype.card (Fin 1) < 2) M
    have : Subsingleton ((localCohomology fa 2).obj M) :=
      ModuleCat.isZero_iff_subsingleton.mp
        (hzero2.of_iso ((localCohomology.isoCechOfSameRadical f1 hf1.symm 2).app M))
    exact false_of_nontrivial_of_subsingleton ((localCohomology fa 2).obj M)
  have hara2 : arithmeticRank fa = 2 := by omega
  have hdim0 : Module.supportDim A (modIdealQuotObj fa M) ≤ 1 := by
    have hann_self : Module.annihilator A A = ⊥ := by
      rw [eq_bot_iff]
      intro a ha
      rw [Submodule.mem_bot]
      simpa using Module.mem_annihilator.mp ha (1 : A)
    have hzl : Module.support A (modIdealQuotObj fa M) =
        PrimeSpectrum.zeroLocus (fa : Set A) := by
      change Module.support A (A ⧸ (fa • (⊤ : Submodule A A))) = _
      rw [Module.support_quotient fa, Module.support_eq_zeroLocus,
        hann_self, PrimeSpectrum.zeroLocus_bot, Set.univ_inter]
    rw [Module.supportDim, hzl, ← ringKrullDim_quotient fa]
    have hfield : IsField (A ⧸ fa) := eRat.toMulEquiv.isField (Field.toIsField ℚ)
    have hdim_field : ringKrullDim (A ⧸ fa) = 0 := ringKrullDim_eq_zero_of_isField hfield
    rw [hdim_field]
    exact WithBot.coe_le_coe.mpr (zero_le : (0 : ℕ∞) ≤ 1)
  have hart02 : IsArtinian A ((localCohomology fa 0).obj ((localCohomology fa 2).obj M)) :=
    isArtinian_localCohomology_localCohomology_of_supportDim_le_one hart M hdim0 0 2
  have hart21 : IsArtinian A ((localCohomology fa 2).obj ((localCohomology fa 1).obj M)) :=
    (isArtinian_localCohomology_two_iff_add_two_one_of_arithmeticRank_eq_two hart hara2 M 0).mp
      hart02
  have hpt2 : fa.powerTorsion ((localCohomology fa 2).obj M) = ⊤ :=
    localCohomology.powerTorsion_obj_eq_top fa 2 M
  let e02 : ((localCohomology fa 0).obj ((localCohomology fa 2).obj M)) ≃ₗ[A]
      ((localCohomology fa 2).obj M) :=
    (localCohomology.zeroObjLinearEquiv fa _).trans (LinearEquiv.ofTop _ hpt2)
  have hnt02 : Nontrivial ((localCohomology fa 0).obj ((localCohomology fa 2).obj M)) :=
    e02.toEquiv.nontrivial
  exact ⟨hart, hara2, hcd2, hnt2, hnt02, hart02, hart21⟩

end JointNonvacuityWitnesses

end Papers.arxiv_0809_3814
