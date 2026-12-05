module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: João Araújo and Csaba Schneider,
   "The Rank of the Endomorphism Monoid of a Partition", arXiv:0807.1214 (v1),
   https://arxiv.org/abs/0807.1214. Original paper copyright (c) 2008 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Semigroup.EquivalenceTransformation

import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Partition Endomorphism Monoids and Transformation Wreath Products (`arXiv:0807.1214v1`)

This module formalizes under standard Lean axioms the partition-theoretic foundations, the four
partition transformation monoids and partition symmetry group, the Straubing–Meldrum wreath product
of right-acting transformation monoids, and the wreath-product decompositions on product partitions
from Sections 1 and 2 of João Araújo and Csaba Schneider, *The Rank of the Endomorphism Monoid of a
Partition* (`arXiv:0807.1214v1`).

Right-acting transformations $x \mapsto x f$ on $X$ are modeled in `(Function.End X)ᵐᵒᵖ`, where
`(f * g).unop x = g.unop (f.unop x)` follows diagram order.

## Main declarations

- **Uniform and trivial partitions (`Setoid`)**: `IsUniformPartition`,
  `isUniformPartition_iff_ncard_eq`, `isUniformPartition_classes_iff`,
  `IsUniformPartition.isUniform_mkClasses`, `IsTrivialPartition`,
  `isTrivialPartition_iff_mkClasses_eq_top_or_bot`, `isTrivialPartition_iff_ncard`,
  `prodSndPartition`, `isUniformPartition_prodSndPartition`, `mkClasses_prodSndPartition`,
  `encard_prodSndPartition`, `ncard_prodSndPartition`, `IsUniformPartition.exists_prod_equiv`,
  `IsUniformPartition.nonempty_of_not_isTrivialPartition`, `two_le_of_not_isTrivialPartition`,
  `IsUniformPartition.exists_prod_equiv_of_not_isTrivialPartition`.
- **Partition monoids, unit groups, and transport (`Semigroup`)**: `symSubmonoid`,
  `mem_symSubmonoid_iff_bijective`, `unitsEndOpMulEquivPermOp`, `symSubmonoidMulEquivPermOp`,
  `partitionEndMonoid`, `partitionEndMonoid_eq_equivPreserving`, `sameBlock`,
  `sameBlock_iff_mkClasses`, `partitionSigmaMonoid`, `partitionSigmaMonoid_le_partitionEndMonoid`,
  `partitionSigmaMonoidMulEquivDoubleEquivPreserving`, `partitionGammaMonoid`,
  `partitionGammaMonoid_le_partitionEndMonoid`, `mem_partitionGammaMonoid_iff_disjoint_or_eq`,
  `partitionGammaLiteralSet`, `partitionGammaLiteralSet_eq_empty_of_nontrivial`,
  `partitionGammaLiteralSet_eq_empty`, `partitionSymSubmonoid`, `partitionSymGroup`,
  `isUnit_submonoid_partitionEndMonoid_eq`, `isUnit_submonoid_partitionSigmaMonoid_eq`,
  `isUnit_submonoid_partitionGammaMonoid_eq`, `unitsPartitionEndMulEquivSymGroup`,
  `partitionSymSubmonoidMulEquivSymGroup`, `endOpCongr`, `partitionEndMonoidCongr`,
  `partitionSigmaMonoidCongr`, `partitionGammaMonoidCongr`, `partitionSymSubmonoidCongr`,
  `partitionSymGroupCongr`.
- **Straubing–Meldrum wreath products and product-partition decompositions (`Semigroup`)**:
  `wreathVartheta`, `TransWreath`, `TransWreath.toEndOp`, `TransWreath.toEndOp_injective`,
  `wreathSubmonoid`, `TransWreath.mulEquivWreathSubmonoid`, `TransWreath.baseHom`,
  `TransWreath.topHom`, `TransWreath.projTopHom`, `TransWreath.singleBaseHom`,
  `TransWreath.topHom_mul_baseHom_mul_topHom_inv`, `TransWreath.topHom_inv_mul_baseHom_mul_topHom`,
  `TransWreath.conjTopHom`, `TransWreath.map_conjTopHom_mrange_singleBaseHom`,
  `TransWreath.pow_base_apply`, `TransWreath.map_pow_base_apply`,
  `partitionEndMonoid_prodSndPartition`, `partitionSigmaMonoid_prodSndPartition`,
  `partitionGammaMonoid_prodSndPartition`, `partitionSymSubmonoid_prodSndPartition`.

## Source correspondence

- Section 1 (pp. 1–2): `Setoid.IsUniformPartition`, `Setoid.IsTrivialPartition`,
  `Semigroup.partitionEndMonoid`, `Semigroup.partitionSigmaMonoid`,
  `Semigroup.partitionGammaMonoid`, `Semigroup.partitionSymSubmonoid`,
  `Semigroup.partitionSymGroup`.
- Section 2: Equations `(1)`–`(6)` and Lemma 2.1.

## Formalization notes

- **Typographical note on $\Gamma(X, \mathcal{P})$ (Section 1)**: the displayed definition of
  $\Gamma(X, \mathcal{P})$ prints "$P_i f \cap P_j \neq \emptyset$ or $P_i f = P_j$" instead of
  "$P_i f \cap P_j = \emptyset$ or $P_i f = P_j$" (matching Lemma 2.1(iii)
  $\Gamma(X, \mathcal{P}) = \mathrm{S}(Y) \wr \mathrm{T}(Z)$). The intended monoid is formalized as
  `Semigroup.partitionGammaMonoid` (`Semigroup.mem_partitionGammaMonoid_iff_disjoint_or_eq`), while
  the literal printed set `Semigroup.partitionGammaLiteralSet` is shown to be empty whenever
  $\mathcal{P}$ has at least two blocks
  (`Semigroup.partitionGammaLiteralSet_eq_empty_of_nontrivial`,
  `Semigroup.partitionGammaLiteralSet_eq_empty`).
-/

@[expose] public section

namespace Papers.arxiv_0807_1214

namespace Setoid

section UniformAndTrivialPartitions
variable {X : Type*}

/-- A subset collection $\mathcal{P} \subseteq \mathcal{P}(X)$ is a *uniform partition* of $X$ if
it is a partition of $X$ and any two blocks in $\mathcal{P}$ are equipotent. -/
def IsUniformPartition (P : Set (Set X)) : Prop :=
  Setoid.IsPartition P ∧ ∀ ⦃A B : Set X⦄, A ∈ P → B ∈ P → Nonempty (A ≃ B)
lemma isUniformPartition_def (P : Set (Set X)) : IsUniformPartition P =
      (Setoid.IsPartition P ∧ ∀ ⦃A B : Set X⦄, A ∈ P → B ∈ P → Nonempty (A ≃ B)) := rfl
@[simp, grind =] theorem isUniformPartition_iff {P : Set (Set X)} : IsUniformPartition P ↔
      Setoid.IsPartition P ∧ ∀ ⦃A B : Set X⦄, A ∈ P → B ∈ P → Nonempty (A ≃ B) := Iff.rfl

/-- Every uniform partition is a partition. -/
theorem IsUniformPartition.isPartition {P : Set (Set X)} (hP : IsUniformPartition P) :
    Setoid.IsPartition P := hP.1

/-- On a finite type $X$, $\mathcal{P}$ is a uniform partition iff it is a partition whose blocks
all have equal `Set.ncard`. -/
theorem isUniformPartition_iff_ncard_eq [Finite X] {P : Set (Set X)} : IsUniformPartition P ↔
      Setoid.IsPartition P ∧ ∀ ⦃A B : Set X⦄, A ∈ P → B ∈ P → A.ncard = B.ncard := by
  refine ⟨fun ⟨hp, heq⟩ ↦ ⟨hp, fun A B hA hB ↦ ?_⟩, fun ⟨hp, hnc⟩ ↦ ⟨hp, fun A B hA hB ↦ ?_⟩⟩
  · obtain ⟨e⟩ := heq hA hB; exact Set.ncard_congr' e
  · exact Finite.card_eq.mp (by simpa only [Nat.card_coe_set_eq] using hnc hA hB)

/-- `E.classes` is a uniform partition iff $E$ is uniform. -/
theorem isUniformPartition_classes_iff {E : Setoid X} :
    IsUniformPartition E.classes ↔ E.IsUniform := by
  simp only [isUniformPartition_iff, Setoid.isUniform_iff, Setoid.isPartition_classes, true_and]

/-- The equivalence relation induced by a uniform partition is uniform. -/
theorem IsUniformPartition.isUniform_mkClasses {P : Set (Set X)} (hP : IsUniformPartition P) :
    (Setoid.mkClasses P hP.1.2).IsUniform := by
  rw [← isUniformPartition_classes_iff, Setoid.classes_mkClasses P hP.1]; exact hP

/-- A partition (or set of subsets) $\mathcal{P}$ of $X$ is *trivial* if either $\mathcal{P}$ has
at most one block (`P.Subsingleton`) or every block in $\mathcal{P}$ has at most one element
(`∀ A ∈ P, A.Subsingleton`); on a finite set $X$, a partition $\mathcal{P}$ is trivial iff it has
$1$ or $|X|$ parts (`Setoid.isTrivialPartition_iff_ncard`). -/
def IsTrivialPartition (P : Set (Set X)) : Prop :=
  P.Subsingleton ∨ ∀ A ∈ P, A.Subsingleton
lemma isTrivialPartition_def (P : Set (Set X)) :
    IsTrivialPartition P = (P.Subsingleton ∨ ∀ A ∈ P, A.Subsingleton) := rfl
@[simp, grind =] theorem isTrivialPartition_iff {P : Set (Set X)} :
    IsTrivialPartition P ↔ P.Subsingleton ∨ ∀ A ∈ P, A.Subsingleton := Iff.rfl

private lemma subsingleton_iff_mkClasses_eq_top [Nonempty X] {P : Set (Set X)}
    (hP : Setoid.IsPartition P) : P.Subsingleton ↔ Setoid.mkClasses P hP.2 = ⊤ := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have htop : (⊤ : Setoid X).classes = {Set.univ} := by
    ext A; simp only [Set.mem_singleton_iff]
    exact ⟨fun ⟨_, h⟩ ↦ h ▸ by ext; simp, fun h ↦ ⟨x₀, h ▸ by ext; simp⟩⟩
  refine ⟨fun hsub ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨A, ⟨hA, -⟩, -⟩ := hP.2 x₀
    have hPA : P = {A} := Set.ext fun B ↦ ⟨fun hB ↦ hsub hB hA, fun hB ↦ hB.symm ▸ hA⟩
    have hA_univ : A = Set.univ := by simpa [hPA] using hP.sUnion_eq_univ
    rw [Setoid.classes_inj, Setoid.classes_mkClasses _ hP, hPA, hA_univ, htop]
  · rw [← Setoid.classes_mkClasses P hP, h, htop]; exact Set.subsingleton_singleton

private lemma forall_subsingleton_iff_mkClasses_eq_bot {P : Set (Set X)}
    (hP : Setoid.IsPartition P) :
    (∀ A ∈ P, A.Subsingleton) ↔ Setoid.mkClasses P hP.2 = ⊥ := by
  refine ⟨fun hsub ↦ Setoid.ext fun x y ↦ ⟨fun hxy ↦ ?_, fun h ↦ h ▸ ?_⟩,
    fun hbot A hA x hx y hy ↦ ?_⟩
  · obtain ⟨A, ⟨hA, hxA⟩, -⟩ := hP.2 x
    exact hsub A hA hxA (hxy A hA hxA)
  · exact (Setoid.mkClasses P hP.2).refl' x
  · have hxy : Setoid.mkClasses P hP.2 x y := fun B hB hxB ↦
      Setoid.eq_of_mem_eqv_class hP.2 hB hxB hA hx ▸ hy
    rwa [hbot] at hxy

/-- On a nonempty type $X$, a partition $\mathcal{P}$ is trivial iff its associated equivalence
relation is $\top$ or $\bot$. -/
theorem isTrivialPartition_iff_mkClasses_eq_top_or_bot [Nonempty X] {P : Set (Set X)}
    (hP : Setoid.IsPartition P) :
    IsTrivialPartition P ↔ Setoid.mkClasses P hP.2 = ⊤ ∨ Setoid.mkClasses P hP.2 = ⊥ := by
  rw [isTrivialPartition_iff, subsingleton_iff_mkClasses_eq_top hP,
    forall_subsingleton_iff_mkClasses_eq_bot hP]

private lemma ncard_eq_one_iff_mkClasses_eq_top [Nonempty X] {P : Set (Set X)}
    (hP : Setoid.IsPartition P) : P.ncard = 1 ↔ Setoid.mkClasses P hP.2 = ⊤ := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have htop : (⊤ : Setoid X).classes = {Set.univ} := by
    ext A; simp only [Set.mem_singleton_iff]
    exact ⟨fun ⟨_, h⟩ ↦ h ▸ by ext; simp, fun h ↦ ⟨x₀, h ▸ by ext; simp⟩⟩
  refine ⟨fun h1 ↦ ?_, fun h ↦ by
    rw [← Setoid.classes_mkClasses P hP, h, htop, Set.ncard_singleton]⟩
  obtain ⟨A, rfl⟩ := Set.ncard_eq_one.mp h1
  have hA : A = Set.univ := by simpa using hP.sUnion_eq_univ
  subst hA; rw [Setoid.classes_inj, Setoid.classes_mkClasses _ hP, htop]

private lemma ncard_eq_card_iff_mkClasses_eq_bot [Finite X] {P : Set (Set X)}
    (hP : Setoid.IsPartition P) : P.ncard = Nat.card X ↔ Setoid.mkClasses P hP.2 = ⊥ := by
  classical
  let E : Setoid X := Setoid.mkClasses P hP.2
  let π : X → E.classes := fun x ↦ ⟨{y : X | E y x}, E.mem_classes x⟩
  have hπ_surj : Function.Surjective π := fun ⟨_, y, rfl⟩ ↦ ⟨y, rfl⟩
  have hπ_inj : Function.Injective π ↔ E = ⊥ := by
    refine ⟨fun hinj ↦ Setoid.ext fun x y ↦
      ⟨fun hxy ↦ hinj <| Subtype.ext ?_, fun h ↦ h ▸ E.refl' x⟩,
      fun hbot x y hxy ↦ ?_⟩
    · ext z; exact ⟨fun hzx ↦ E.trans' hzx hxy, fun hzy ↦ E.trans' hzy (E.symm' hxy)⟩
    · have hmem : x ∈ ({z : X | E z x} : Set X) := E.refl' x
      rw [Subtype.mk.inj hxy] at hmem; rwa [hbot] at hmem
  have : Fintype X := Fintype.ofFinite X
  have : Fintype E.classes := Fintype.ofFinite E.classes
  have hncard : P.ncard = Fintype.card E.classes := by
    rw [← Setoid.classes_mkClasses P hP, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  rw [hncard, Nat.card_eq_fintype_card, ← hπ_inj]
  exact ⟨fun hcard ↦ ((Fintype.bijective_iff_surjective_and_card π).mpr ⟨hπ_surj, hcard.symm⟩).1,
    fun hinj ↦ (Fintype.card_of_bijective ⟨hinj, hπ_surj⟩).symm⟩

/-- On a finite type $X$, a partition $\mathcal{P}$ is trivial iff it has $1$ or $|X|$ parts. -/
theorem isTrivialPartition_iff_ncard [Finite X] {P : Set (Set X)} (hP : Setoid.IsPartition P) :
    IsTrivialPartition P ↔ P.ncard = 1 ∨ P.ncard = Nat.card X := by
  rcases isEmpty_or_nonempty X with hempty | hne
  · have : Fintype X := Fintype.ofFinite X
    have hP_empty : P = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun A hA ↦
      hP.1 (Set.eq_empty_of_isEmpty A ▸ hA)
    rw [hP_empty, isTrivialPartition_iff, Set.ncard_empty, Nat.card_eq_fintype_card,
      Fintype.card_eq_zero]
    exact ⟨fun _ ↦ Or.inr rfl, fun _ ↦ Or.inl Set.subsingleton_empty⟩
  · rw [isTrivialPartition_iff_mkClasses_eq_top_or_bot hP, ncard_eq_one_iff_mkClasses_eq_top hP,
      ncard_eq_card_iff_mkClasses_eq_bot hP]
end UniformAndTrivialPartitions

section ProdSndPartition
/-- The canonical fibre partition $\{\{(y, z) \mid y \in Y\} \mid z \in Z\}$ of $Y \times Z$. -/
def prodSndPartition (Y Z : Type*) : Set (Set (Y × Z)) :=
  Set.range fun z : Z ↦ (·, z) '' Set.univ
lemma prodSndPartition_def (Y Z : Type*) :
    prodSndPartition Y Z = Set.range fun z : Z ↦ (·, z) '' Set.univ := rfl
@[simp, grind =] theorem mem_prodSndPartition_iff {Y Z : Type*} {A : Set (Y × Z)} :
    A ∈ prodSndPartition Y Z ↔ ∃ z : Z, (·, z) '' Set.univ = A := Iff.rfl

private lemma image_mk_univ_eq {Y Z : Type*} (z : Z) :
    ((·, z) '' (Set.univ : Set Y)) = {p : Y × Z | p.2 = z} := by ext ⟨_, _⟩; simp [eq_comm]

/-- Membership in `Setoid.prodSndPartition Y Z` characterized as second-coordinate fibres. -/
theorem mem_prodSndPartition_iff_exists_snd_eq {Y Z : Type*} {A : Set (Y × Z)} :
    A ∈ prodSndPartition Y Z ↔ ∃ z : Z, A = {p : Y × Z | p.2 = z} :=
  mem_prodSndPartition_iff.trans ⟨fun ⟨z, hz⟩ ↦ ⟨z, hz.symm.trans (image_mk_univ_eq z)⟩,
    fun ⟨z, hz⟩ ↦ ⟨z, (image_mk_univ_eq z).trans hz.symm⟩⟩

/-- When $Y$ is nonempty, `Setoid.prodSndPartition Y Z` is a uniform partition of $Y \times Z$. -/
theorem isUniformPartition_prodSndPartition {Y Z : Type*} [Nonempty Y] :
    IsUniformPartition (prodSndPartition Y Z) := by
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  refine ⟨Set.PairwiseDisjoint.isPartition_of_exists_of_ne_empty ?_
    (fun p ↦ ⟨(·, p.2) '' Set.univ, ⟨p.2, rfl⟩, p.1, trivial, rfl⟩)
    (fun ⟨z, hz⟩ ↦ Set.notMem_empty (y₀, z) (hz ▸ ⟨y₀, trivial, rfl⟩)), ?_⟩
  · intro A₁ hA₁ A₂ hA₂ hne
    obtain ⟨z₁, rfl⟩ := mem_prodSndPartition_iff_exists_snd_eq.mp hA₁
    obtain ⟨z₂, rfl⟩ := mem_prodSndPartition_iff_exists_snd_eq.mp hA₂
    refine Set.disjoint_left.mpr fun p hp₁ hp₂ ↦ hne ?_
    cases hp₁.symm.trans hp₂; rfl
  · intro A B hA hB
    obtain ⟨z₁, rfl⟩ := mem_prodSndPartition_iff_exists_snd_eq.mp hA
    obtain ⟨z₂, rfl⟩ := mem_prodSndPartition_iff_exists_snd_eq.mp hB
    exact ⟨{ toFun := fun p ↦ ⟨(p.1.1, z₂), rfl⟩, invFun := fun p ↦ ⟨(p.1.1, z₁), rfl⟩,
             left_inv := fun ⟨⟨_, _⟩, h⟩ ↦ Subtype.ext (Prod.ext rfl h.symm),
             right_inv := fun ⟨⟨_, _⟩, h⟩ ↦ Subtype.ext (Prod.ext rfl h.symm) }⟩

/-- The equivalence relation induced by `Setoid.prodSndPartition Y Z` is `Setoid.ker Prod.snd`. -/
@[simp, grind =] theorem mkClasses_prodSndPartition {Y Z : Type*} [Nonempty Y] :
    Setoid.mkClasses (prodSndPartition Y Z)
      (isUniformPartition_prodSndPartition (Y := Y) (Z := Z)).1.2 = Setoid.ker Prod.snd := by
  ext p₁ p₂; refine ⟨fun h ↦ ?_, fun h A hA hp₁ ↦ ?_⟩
  · have hmem : p₂ ∈ ((·, p₁.2) '' (Set.univ : Set Y)) := h _ ⟨p₁.2, rfl⟩ ⟨p₁.1, trivial, rfl⟩
    rw [image_mk_univ_eq] at hmem; exact hmem.symm
  · obtain ⟨z, rfl⟩ := mem_prodSndPartition_iff_exists_snd_eq.mp hA; exact h.symm.trans hp₁

/-- When $Y$ is nonempty, the `Set.encard` of `Setoid.prodSndPartition Y Z` equals `ENat.card Z`. -/
@[simp, grind =] theorem encard_prodSndPartition {Y Z : Type*} [Nonempty Y] :
    (prodSndPartition Y Z).encard = ENat.card Z := by
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  let φ : Z → Set (Y × Z) := fun z ↦ (·, z) '' Set.univ
  have hφ_inj : Function.Injective φ := fun z₁ z₂ h ↦ by
    rcases (h ▸ ⟨y₀, trivial, rfl⟩ : (y₀, z₁) ∈ φ z₂) with ⟨_, -, hpair⟩
    exact (Prod.mk.inj hpair).2.symm
  change (Set.range φ).encard = ENat.card Z
  rw [← ENat.card_coe_set_eq]; exact ENat.card_congr (Equiv.ofInjective φ hφ_inj).symm

/-- When $Y$ is nonempty and $Z$ is finite, the `Set.ncard` of `Setoid.prodSndPartition Y Z` equals
`Nat.card Z`. -/
@[simp, grind =] theorem ncard_prodSndPartition {Y Z : Type*} [Nonempty Y] [Finite Z] :
    (prodSndPartition Y Z).ncard = Nat.card Z := by
  have hfin : (prodSndPartition Y Z).Finite := Set.finite_range _
  rw [← ENat.natCast_inj, hfin.cast_ncard_eq, encard_prodSndPartition, ENat.card_eq_coe_natCard Z]

/-- Every uniform partition $\mathcal{P}$ of a finite nonempty type $X$ admits a bijection
$e : X \simeq \mathrm{Fin}\ n \times \mathrm{Fin}\ m$ with $1 \le n$, $1 \le m = |\mathcal{P}|$,
uniform block size $n$, $|X| = n m$, and image partition `Setoid.prodSndPartition (Fin n) (Fin m)`.
-/
theorem IsUniformPartition.exists_prod_equiv {X : Type*} [Finite X] [Nonempty X]
    {P : Set (Set X)} (hP : IsUniformPartition P) :
    ∃ (n m : ℕ) (e : X ≃ Fin n × Fin m),
      1 ≤ n ∧ 1 ≤ m ∧ m = P.ncard ∧ (∀ A ∈ P, A.ncard = n) ∧
        Nat.card X = n * m ∧ (Set.image e) '' P = prodSndPartition (Fin n) (Fin m) := by
  classical
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨A₀, ⟨hA₀, hx₀⟩, -⟩ := hP.1.2 x₀
  let n : ℕ := A₀.ncard
  let m : ℕ := P.ncard
  have hblk : ∀ A ∈ P, A.ncard = n := fun A hA ↦ (isUniformPartition_iff_ncard_eq.mp hP).2 hA hA₀
  let eP : P ≃ Fin m := Finite.equivFinOfCardEq (Nat.card_coe_set_eq P)
  let eB : ∀ j : Fin m, (eP.symm j : Set X) ≃ Fin n := fun j ↦
    Finite.equivFinOfCardEq ((Nat.card_coe_set_eq (eP.symm j : Set X)).trans (hblk _ (eP.symm j).2))
  let g : Fin n × Fin m → X := fun p ↦ ((eB p.2).symm p.1 : X)
  have hg_bij : Function.Bijective g := by
    refine ⟨fun ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h ↦ ?_, fun x ↦ ?_⟩
    · have hmem₂ : g (i₁, j₁) ∈ (eP.symm j₂ : Set X) := by rw [h]; exact ((eB j₂).symm i₂).2
      have hj : j₁ = j₂ := eP.symm.injective <| Subtype.ext <|
        Setoid.eq_of_mem_eqv_class hP.1.2 (eP.symm j₁).2 (((eB j₁).symm i₁).2) (eP.symm j₂).2 hmem₂
      subst hj; exact Prod.ext ((eB j₁).symm.injective (Subtype.ext h)) rfl
    · obtain ⟨A, ⟨hA, hxA⟩, -⟩ := hP.1.2 x
      let j : Fin m := eP ⟨A, hA⟩
      have hjA : (eP.symm j : Set X) = A := congrArg Subtype.val (eP.symm_apply_apply ⟨A, hA⟩)
      exact ⟨(eB j ⟨x, hjA.symm ▸ hxA⟩, j),
        congrArg Subtype.val ((eB j).symm_apply_apply ⟨x, hjA.symm ▸ hxA⟩)⟩
  let e : X ≃ Fin n × Fin m := (Equiv.ofBijective g hg_bij).symm
  have he_mem (S : Set X) (p : Fin n × Fin m) : p ∈ e '' S ↔ g p ∈ S :=
    ⟨fun ⟨x, hx, hxp⟩ ↦ (show g p = x from hxp ▸ e.symm_apply_apply x).symm ▸ hx,
     fun hgp ↦ ⟨g p, hgp, e.apply_symm_apply p⟩⟩
  have hmem_iff (j j' : Fin m) (i' : Fin n) : g (i', j') ∈ (eP.symm j : Set X) ↔ j' = j :=
    ⟨fun hmem ↦ eP.symm.injective <| Subtype.ext <|
      Setoid.eq_of_mem_eqv_class hP.1.2 (eP.symm j').2 (((eB j').symm i').2) (eP.symm j).2 hmem,
     fun hjj ↦ hjj ▸ ((eB j').symm i').2⟩
  refine ⟨n, m, e, (Set.ncard_pos (Set.toFinite A₀)).mpr ⟨x₀, hx₀⟩,
    (Set.ncard_pos (Set.toFinite P)).mpr ⟨A₀, hA₀⟩, rfl, hblk, ?_, ?_⟩
  · rw [Nat.card_congr e, Nat.card_prod, Nat.card_fin, Nat.card_fin]
  · ext B; simp only [Set.mem_image, mem_prodSndPartition_iff_exists_snd_eq]
    refine ⟨fun ⟨A, hA, hAB⟩ ↦ ?_,
      fun ⟨j, hB⟩ ↦ ⟨(eP.symm j : Set X), (eP.symm j).2, hB ▸ ?_⟩⟩
    · let j : Fin m := eP ⟨A, hA⟩
      have hjA : (eP.symm j : Set X) = A := congrArg Subtype.val (eP.symm_apply_apply ⟨A, hA⟩)
      refine ⟨j, hAB ▸ ?_⟩
      ext ⟨i', j'⟩; simp only [Set.mem_ofPred_eq]; rw [he_mem, ← hjA, hmem_iff]
    · ext ⟨i', j'⟩; simp only [Set.mem_ofPred_eq]; rw [he_mem, hmem_iff]

/-- Any type admitting a non-trivial uniform partition is automatically nonempty. -/
theorem IsUniformPartition.nonempty_of_not_isTrivialPartition {X : Type*}
    {P : Set (Set X)} (hP : IsUniformPartition P) (hnt : ¬ IsTrivialPartition P) : Nonempty X := by
  by_contra hempty
  have : IsEmpty X := not_nonempty_iff.mp hempty
  have hP_empty : P = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun A hA ↦
    hP.1.1 (Set.eq_empty_of_isEmpty A ▸ hA)
  exact hnt (isTrivialPartition_iff.mpr (Or.inl (hP_empty ▸ Set.subsingleton_empty)))

/-- If $1 \le n$, $1 \le m = |\mathcal{P}|$, and $|X| = n m$ for a non-trivial partition
$\mathcal{P}$ of a finite type $X$, then $2 \le n$ and $2 \le m$. -/
theorem two_le_of_not_isTrivialPartition {X : Type*} [Finite X] {P : Set (Set X)}
    (hP : Setoid.IsPartition P) (hnt : ¬ IsTrivialPartition P) {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hm_eq : m = P.ncard) (hcard : Nat.card X = n * m) : 2 ≤ n ∧ 2 ≤ m := by
  rw [isTrivialPartition_iff_ncard hP] at hnt
  refine ⟨by_contra fun hn2 ↦ hnt ?_, by_contra fun hm2 ↦ hnt ?_⟩
  · have hn1 : n = 1 := by omega
    rw [← hm_eq, hcard, hn1, one_mul]; exact Or.inr rfl
  · have hm1 : m = 1 := by omega
    rw [← hm_eq, hm1]; exact Or.inl rfl

/-- Every non-trivial uniform partition $\mathcal{P}$ of a finite type $X$ admits a bijection
$e : X \simeq \mathrm{Fin}\ n \times \mathrm{Fin}\ m$ with $2 \le n$, $2 \le m = |\mathcal{P}|$,
uniform block size $n$, $|X| = n m$, and image partition `Setoid.prodSndPartition (Fin n) (Fin m)`.
-/
theorem IsUniformPartition.exists_prod_equiv_of_not_isTrivialPartition {X : Type*} [Finite X]
    {P : Set (Set X)} (hP : IsUniformPartition P) (hnt : ¬ IsTrivialPartition P) :
    ∃ (n m : ℕ) (e : X ≃ Fin n × Fin m),
      2 ≤ n ∧ 2 ≤ m ∧ m = P.ncard ∧ (∀ A ∈ P, A.ncard = n) ∧
        Nat.card X = n * m ∧ (Set.image e) '' P = prodSndPartition (Fin n) (Fin m) := by
  have : Nonempty X := hP.nonempty_of_not_isTrivialPartition hnt
  obtain ⟨n, m, e, hn, hm, hm_eq, hblk, hcard, himg⟩ := hP.exists_prod_equiv
  obtain ⟨hn2, hm2⟩ := two_le_of_not_isTrivialPartition hP.1 hnt hn hm hm_eq hcard
  exact ⟨n, m, e, hn2, hm2, hm_eq, hblk, hcard, himg⟩
end ProdSndPartition
end Setoid

namespace Semigroup

open _root_.Semigroup

section SymSubmonoid
/-- The submonoid $\mathrm{S}(X) \le \mathrm{T}(X)$ of invertible right-acting transformations on
$X$, defined as `IsUnit.submonoid (Function.End X)ᵐᵒᵖ`. -/
def symSubmonoid (X : Type*) : Submonoid (Function.End X)ᵐᵒᵖ :=
  IsUnit.submonoid (Function.End X)ᵐᵒᵖ
lemma symSubmonoid_def (X : Type*) : symSubmonoid X = IsUnit.submonoid (Function.End X)ᵐᵒᵖ := rfl

private lemma isUnit_endOp_iff_bijective_unop {X : Type*} {f : (Function.End X)ᵐᵒᵖ} :
    IsUnit f ↔ Function.Bijective f.unop := by
  refine ⟨fun ⟨u, hu⟩ ↦ Function.bijective_iff_has_inverse.mpr ⟨(↑u⁻¹ : (Function.End X)ᵐᵒᵖ).unop,
      fun x ↦ hu ▸ congrArg (fun γ : (Function.End X)ᵐᵒᵖ ↦ γ.unop x) u.mul_inv,
      fun x ↦ hu ▸ congrArg (fun γ : (Function.End X)ᵐᵒᵖ ↦ γ.unop x) u.inv_mul⟩, fun hbij ↦ ?_⟩
  let e : X ≃ X := Equiv.ofBijective f.unop hbij
  exact ⟨{ val := f, inv := MulOpposite.op (⇑e.symm : Function.End X),
           val_inv := MulOpposite.unop_injective (funext e.symm_apply_apply),
           inv_val := MulOpposite.unop_injective (funext e.apply_symm_apply) }, rfl⟩

/-- A right-acting transformation $f \in \mathrm{T}(X)$ belongs to $\mathrm{S}(X)$ iff
$f.\mathrm{unop}$ is bijective. -/
@[simp, grind =] theorem mem_symSubmonoid_iff_bijective {X : Type*} {f : (Function.End X)ᵐᵒᵖ} :
    f ∈ symSubmonoid X ↔ Function.Bijective f.unop :=
  (IsUnit.mem_submonoid_iff f).trans isUnit_endOp_iff_bijective_unop

/-- Multiplicative equivalence `((Function.End X)ᵐᵒᵖ)ˣ ≃* (Equiv.Perm X)ᵐᵒᵖ`. -/
def unitsEndOpMulEquivPermOp (X : Type*) : ((Function.End X)ᵐᵒᵖ)ˣ ≃* (Equiv.Perm X)ᵐᵒᵖ where
  toFun u := MulOpposite.op
    { toFun := (u : (Function.End X)ᵐᵒᵖ).unop, invFun := (↑u⁻¹ : (Function.End X)ᵐᵒᵖ).unop,
      left_inv := fun x ↦ congrArg (fun γ : (Function.End X)ᵐᵒᵖ ↦ γ.unop x) u.mul_inv,
      right_inv := fun x ↦ congrArg (fun γ : (Function.End X)ᵐᵒᵖ ↦ γ.unop x) u.inv_mul }
  invFun g :=
    { val := MulOpposite.op (⇑g.unop : Function.End X),
      inv := MulOpposite.op (⇑g.unop.symm : Function.End X),
      val_inv := MulOpposite.unop_injective (funext g.unop.symm_apply_apply),
      inv_val := MulOpposite.unop_injective (funext g.unop.apply_symm_apply) }
  left_inv _ := Units.ext rfl
  right_inv _ := MulOpposite.unop_injective (Equiv.ext fun _ ↦ rfl)
  map_mul' _ _ := MulOpposite.unop_injective (Equiv.ext fun _ ↦ rfl)
@[simp, grind =] theorem unitsEndOpMulEquivPermOp_apply_unop {X : Type*}
    (u : ((Function.End X)ᵐᵒᵖ)ˣ) (x : X) :
    (unitsEndOpMulEquivPermOp X u).unop x = (u : (Function.End X)ᵐᵒᵖ).unop x := rfl
@[simp, grind =] theorem unitsEndOpMulEquivPermOp_symm_val {X : Type*} (g : (Equiv.Perm X)ᵐᵒᵖ) :
    ((unitsEndOpMulEquivPermOp X).symm g : (Function.End X)ᵐᵒᵖ) =
      MulOpposite.op (⇑g.unop : Function.End X) := rfl

/-- Multiplicative equivalence `Semigroup.symSubmonoid X ≃* (Equiv.Perm X)ᵐᵒᵖ`. -/
noncomputable def symSubmonoidMulEquivPermOp (X : Type*) : symSubmonoid X ≃* (Equiv.Perm X)ᵐᵒᵖ where
  toFun f := MulOpposite.op (Equiv.ofBijective f.1.unop (mem_symSubmonoid_iff_bijective.mp f.2))
  invFun g := ⟨MulOpposite.op (⇑g.unop : Function.End X),
    mem_symSubmonoid_iff_bijective.mpr g.unop.bijective⟩
  left_inv _ := Subtype.ext <| MulOpposite.unop_injective <| funext fun _ ↦ rfl
  right_inv _ := MulOpposite.unop_injective <| Equiv.ext fun _ ↦ rfl
  map_mul' _ _ := MulOpposite.unop_injective <| Equiv.ext fun _ ↦ rfl
@[simp, grind =] theorem symSubmonoidMulEquivPermOp_apply_unop {X : Type*}
    (f : symSubmonoid X) (x : X) : (symSubmonoidMulEquivPermOp X f).unop x = f.1.unop x := rfl
@[simp, grind =] theorem symSubmonoidMulEquivPermOp_symm_coe {X : Type*} (g : (Equiv.Perm X)ᵐᵒᵖ) :
    ((symSubmonoidMulEquivPermOp X).symm g : (Function.End X)ᵐᵒᵖ) =
      MulOpposite.op (⇑g.unop : Function.End X) := rfl
end SymSubmonoid

section PartitionMonoids
variable {X : Type*}

/-- The endomorphism monoid $\mathrm{T}(X, \mathcal{P})$ of right-acting transformations mapping
each $A \in \mathcal{P}$ into some $B \in \mathcal{P}$. -/
def partitionEndMonoid (P : Set (Set X)) : Submonoid (Function.End X)ᵐᵒᵖ where
  carrier := {f : (Function.End X)ᵐᵒᵖ | ∀ A ∈ P, ∃ B ∈ P, f.unop '' A ⊆ B}
  one_mem' A hA := ⟨A, hA, (Set.image_id A).subset⟩
  mul_mem' {f _} hf hg A hA :=
    let ⟨B, hB, hfAB⟩ := hf A hA; let ⟨C, hC, hgBC⟩ := hg B hB
    ⟨C, hC, fun _ ⟨x, hxA, hx⟩ ↦ hx ▸ hgBC ⟨f.unop x, hfAB ⟨x, hxA, rfl⟩, rfl⟩⟩
lemma partitionEndMonoid_def (P : Set (Set X)) : (partitionEndMonoid P : Set (Function.End X)ᵐᵒᵖ) =
      {f : (Function.End X)ᵐᵒᵖ | ∀ A ∈ P, ∃ B ∈ P, f.unop '' A ⊆ B} := rfl
@[simp, grind =] theorem mem_partitionEndMonoid_iff {P : Set (Set X)} {f : (Function.End X)ᵐᵒᵖ} :
    f ∈ partitionEndMonoid P ↔ ∀ A ∈ P, ∃ B ∈ P, f.unop '' A ⊆ B := Iff.rfl

/-- For a partition $\mathcal{P}$ of $X$, $\mathrm{T}(X, \mathcal{P})$ equals
`Semigroup.equivPreserving (Setoid.mkClasses P hP.2)`. -/
theorem partitionEndMonoid_eq_equivPreserving {P : Set (Set X)} (hP : Setoid.IsPartition P) :
    partitionEndMonoid P = equivPreserving (Setoid.mkClasses P hP.2) := by
  ext f; simp only [mem_partitionEndMonoid_iff, mem_equivPreserving_iff]
  refine ⟨fun hf x y hxy C hC hfxC ↦ ?_, fun hf A hA ↦ ?_⟩
  · obtain ⟨A, ⟨hA, hxA⟩, -⟩ := hP.2 x; obtain ⟨B, hB, hfAB⟩ := hf A hA
    exact Setoid.eq_of_mem_eqv_class hP.2 hC hfxC hB (hfAB ⟨x, hxA, rfl⟩) ▸
      hfAB ⟨y, hxy A hA hxA, rfl⟩
  · obtain ⟨a, haA⟩ := Setoid.nonempty_of_mem_partition hP hA
    obtain ⟨B, ⟨hB, hfaB⟩, -⟩ := hP.2 (f.unop a)
    exact ⟨B, hB, fun _ ⟨x, hxA, hx⟩ ↦ hx ▸
      hf (fun C hC haC ↦ Setoid.eq_of_mem_eqv_class hP.2 hC haC hA haA ▸ hxA) B hB hfaB⟩

/-- Two elements $x, y \in X$ lie in the same members of $\mathcal{P}$ when every
$A \in \mathcal{P}$ contains $x$ iff it contains $y$. -/
def sameBlock (P : Set (Set X)) (x y : X) : Prop := ∀ A ∈ P, (x ∈ A ↔ y ∈ A)
lemma sameBlock_def (P : Set (Set X)) (x y : X) : sameBlock P x y = ∀ A ∈ P, (x ∈ A ↔ y ∈ A) := rfl

/-- When $\mathcal{P}$ is a partition, `sameBlock P` agrees with `Setoid.mkClasses P hP.2`. -/
@[simp, grind =] theorem sameBlock_iff_mkClasses {P : Set (Set X)} (hP : Setoid.IsPartition P)
    {x y : X} : sameBlock P x y ↔ Setoid.mkClasses P hP.2 x y :=
  ⟨fun h A hA hxA ↦ (h A hA).mp hxA,
   fun h A hA ↦ ⟨h A hA, (Setoid.mkClasses P hP.2).symm' h A hA⟩⟩

/-- The double-direction partition-preserving monoid
$\Sigma(X, \mathcal{P}) = \{f \in \mathrm{T}(X) \mid x \sim_{\mathcal{P}} y \iff
x f \sim_{\mathcal{P}} y f\}$. -/
def partitionSigmaMonoid (P : Set (Set X)) : Submonoid (Function.End X)ᵐᵒᵖ where
  carrier :=
    {f : (Function.End X)ᵐᵒᵖ | ∀ ⦃x y : X⦄, sameBlock P x y ↔ sameBlock P (f.unop x) (f.unop y)}
  one_mem' _ _ := Iff.rfl
  mul_mem' {f _} hf hg x y := (@hf x y).trans (@hg (f.unop x) (f.unop y))
lemma partitionSigmaMonoid_def (P : Set (Set X)) :
    (partitionSigmaMonoid P : Set (Function.End X)ᵐᵒᵖ) =
      {f : (Function.End X)ᵐᵒᵖ |
        ∀ ⦃x y : X⦄, sameBlock P x y ↔ sameBlock P (f.unop x) (f.unop y)} := rfl
@[simp, grind =] theorem mem_partitionSigmaMonoid_iff {P : Set (Set X)} {f : (Function.End X)ᵐᵒᵖ} :
    f ∈ partitionSigmaMonoid P ↔
      ∀ ⦃x y : X⦄, sameBlock P x y ↔ sameBlock P (f.unop x) (f.unop y) := Iff.rfl

/-- Inclusion $\Sigma(X, \mathcal{P}) \le \mathrm{T}(X, \mathcal{P})$ for a partition
$\mathcal{P}$. -/
theorem partitionSigmaMonoid_le_partitionEndMonoid {P : Set (Set X)} (hP : Setoid.IsPartition P) :
    partitionSigmaMonoid P ≤ partitionEndMonoid P := by
  rw [partitionEndMonoid_eq_equivPreserving hP]; intro f hf x y hxy
  rw [← sameBlock_iff_mkClasses hP] at hxy ⊢; exact (mem_partitionSigmaMonoid_iff.mp hf).mp hxy

/-- Multiplicative equivalence `partitionSigmaMonoid P ≃* doubleEquivPreserving (mkClasses P hP.2)`.
-/
def partitionSigmaMonoidMulEquivDoubleEquivPreserving {P : Set (Set X)}
    (hP : Setoid.IsPartition P) :
    partitionSigmaMonoid P ≃* doubleEquivPreserving (Setoid.mkClasses P hP.2) where
  toFun f :=
    ⟨⟨f.1, (partitionEndMonoid_eq_equivPreserving hP) ▸
        partitionSigmaMonoid_le_partitionEndMonoid hP f.2⟩, by
      rw [mem_doubleEquivPreserving_iff]; intro x y
      simpa only [sameBlock_iff_mkClasses hP, equivPreservingFun_def] using @f.2 x y⟩
  invFun g :=
    ⟨g.1.1, by
      have hg := mem_doubleEquivPreserving_iff.mp g.2
      rw [mem_partitionSigmaMonoid_iff]; intro x y
      simpa only [sameBlock_iff_mkClasses hP, equivPreservingFun_def] using @hg x y⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext (Subtype.ext rfl)
  map_mul' _ _ := Subtype.ext (Subtype.ext rfl)

@[simp, grind =]
theorem partitionSigmaMonoidMulEquivDoubleEquivPreserving_apply_coe {P : Set (Set X)}
    (hP : Setoid.IsPartition P) (f : partitionSigmaMonoid P) :
    ((partitionSigmaMonoidMulEquivDoubleEquivPreserving hP f :
      equivPreserving (Setoid.mkClasses P hP.2)) : (Function.End X)ᵐᵒᵖ) = f.1 := rfl

@[simp, grind =]
theorem partitionSigmaMonoidMulEquivDoubleEquivPreserving_symm_apply_coe {P : Set (Set X)}
    (hP : Setoid.IsPartition P) (g : doubleEquivPreserving (Setoid.mkClasses P hP.2)) :
    ((partitionSigmaMonoidMulEquivDoubleEquivPreserving hP).symm g : (Function.End X)ᵐᵒᵖ) =
      g.1.1 := rfl

/-- The block-surjective transformation monoid $\Gamma(X, \mathcal{P})$ mapping each
$A \in \mathcal{P}$ onto some $B \in \mathcal{P}$. -/
def partitionGammaMonoid (P : Set (Set X)) : Submonoid (Function.End X)ᵐᵒᵖ where
  carrier := {f : (Function.End X)ᵐᵒᵖ | ∀ A ∈ P, ∃ B ∈ P, f.unop '' A = B}
  one_mem' A hA := ⟨A, hA, Set.image_id A⟩
  mul_mem' {f g} hf hg A hA := by
    obtain ⟨B, hB, hfAB⟩ := hf A hA; obtain ⟨C, hC, hgBC⟩ := hg B hB
    refine ⟨C, hC, Set.ext fun z ↦ ⟨?_, ?_⟩⟩
    · rintro ⟨x, hxA, rfl⟩; exact hgBC.subset ⟨f.unop x, hfAB.subset ⟨x, hxA, rfl⟩, rfl⟩
    · intro hzC
      obtain ⟨y, hyB, rfl⟩ : z ∈ g.unop '' B := hgBC.symm ▸ hzC
      obtain ⟨x, hxA, rfl⟩ : y ∈ f.unop '' A := hfAB.symm ▸ hyB
      exact ⟨x, hxA, rfl⟩
lemma partitionGammaMonoid_def (P : Set (Set X)) :
    (partitionGammaMonoid P : Set (Function.End X)ᵐᵒᵖ) =
      {f : (Function.End X)ᵐᵒᵖ | ∀ A ∈ P, ∃ B ∈ P, f.unop '' A = B} := rfl
@[simp, grind =] theorem mem_partitionGammaMonoid_iff {P : Set (Set X)} {f : (Function.End X)ᵐᵒᵖ} :
    f ∈ partitionGammaMonoid P ↔ ∀ A ∈ P, ∃ B ∈ P, f.unop '' A = B := Iff.rfl

/-- Inclusion $\Gamma(X, \mathcal{P}) \le \mathrm{T}(X, \mathcal{P})$. -/
theorem partitionGammaMonoid_le_partitionEndMonoid {P : Set (Set X)} :
    partitionGammaMonoid P ≤ partitionEndMonoid P :=
  fun _ hf A hA ↦ let ⟨B, hB, hAB⟩ := mem_partitionGammaMonoid_iff.mp hf A hA; ⟨B, hB, hAB.subset⟩

/-- For a partition $\mathcal{P}$ of $X$, $f \in \Gamma(X, \mathcal{P})$ iff
$f \in \mathrm{T}(X, \mathcal{P})$ and every $A, B \in \mathcal{P}$ satisfy
`Disjoint (f.unop '' A) B ∨ f.unop '' A = B`. -/
theorem mem_partitionGammaMonoid_iff_disjoint_or_eq {P : Set (Set X)} (hP : Setoid.IsPartition P)
    {f : (Function.End X)ᵐᵒᵖ} :
    f ∈ partitionGammaMonoid P ↔
      f ∈ partitionEndMonoid P ∧
        ∀ A ∈ P, ∀ B ∈ P, Disjoint (f.unop '' A) B ∨ f.unop '' A = B := by
  refine ⟨fun hf ↦ ⟨partitionGammaMonoid_le_partitionEndMonoid hf, fun A hA B hB ↦ ?_⟩,
    fun ⟨hf_end, hdisj⟩ A hA ↦ ?_⟩
  · obtain ⟨C, hC, hAC⟩ := mem_partitionGammaMonoid_iff.mp hf A hA; rw [hAC]
    exact if hCB : C = B then Or.inr hCB else Or.inl (hP.pairwiseDisjoint hC hB hCB)
  · obtain ⟨B, hB, hAB⟩ := hf_end A hA
    obtain ⟨a, haA⟩ := Setoid.nonempty_of_mem_partition hP hA
    exact ⟨B, hB, (hdisj A hA B hB).resolve_left fun hdis ↦
      Set.disjoint_left.mp hdis ⟨a, haA, rfl⟩ (hAB ⟨a, haA, rfl⟩)⟩

/-- The literal subset $\{f \in \mathrm{T}(X, \mathcal{P}) \mid \forall A, B \in \mathcal{P},\,
(A f \cap B \neq \emptyset) \vee A f = B\}$ from the printed definition of
$\Gamma(X, \mathcal{P})$. -/
def partitionGammaLiteralSet (P : Set (Set X)) : Set (Function.End X)ᵐᵒᵖ :=
  {f ∈ partitionEndMonoid P | ∀ A ∈ P, ∀ B ∈ P, (f.unop '' A ∩ B).Nonempty ∨ f.unop '' A = B}
lemma partitionGammaLiteralSet_def (P : Set (Set X)) : partitionGammaLiteralSet P =
      {f ∈ partitionEndMonoid P |
        ∀ A ∈ P, ∀ B ∈ P, (f.unop '' A ∩ B).Nonempty ∨ f.unop '' A = B} := rfl
@[simp, grind =] theorem mem_partitionGammaLiteralSet_iff {P : Set (Set X)}
    {f : (Function.End X)ᵐᵒᵖ} :
    f ∈ partitionGammaLiteralSet P ↔
      f ∈ partitionEndMonoid P ∧
        ∀ A ∈ P, ∀ B ∈ P, (f.unop '' A ∩ B).Nonempty ∨ f.unop '' A = B := Iff.rfl

/-- Whenever $\mathcal{P}$ is a partition of $X$ with at least two blocks (`P.Nontrivial`),
`Semigroup.partitionGammaLiteralSet P` is empty. -/
theorem partitionGammaLiteralSet_eq_empty_of_nontrivial {P : Set (Set X)}
    (hP : Setoid.IsPartition P) (hm : P.Nontrivial) : partitionGammaLiteralSet P = ∅ := by
  ext f; simp only [mem_partitionGammaLiteralSet_iff, Set.mem_empty_iff_false, iff_false]
  rintro ⟨hf_end, hlit⟩
  obtain ⟨A₁, hA₁, A₂, hA₂, hne⟩ := hm
  obtain ⟨C, hC, hA₁C⟩ := hf_end A₁ hA₁
  obtain ⟨B, hB, hBC⟩ : ∃ B ∈ P, B ≠ C :=
    if h : A₁ = C then ⟨A₂, hA₂, h ▸ hne.symm⟩ else ⟨A₁, hA₁, h⟩
  have hdis : Disjoint C B := hP.pairwiseDisjoint hC hB hBC.symm
  rcases hlit A₁ hA₁ B hB with ⟨_, hyA₁, hyB⟩ | heq
  · exact Set.disjoint_left.mp hdis (hA₁C hyA₁) hyB
  · obtain ⟨a, haA₁⟩ := Setoid.nonempty_of_mem_partition hP hA₁
    exact Set.disjoint_left.mp hdis (hA₁C ⟨a, haA₁, rfl⟩) (heq ▸ ⟨a, haA₁, rfl⟩)

/-- Whenever $\mathcal{P}$ is a partition of a finite type $X$ with $2 \le |\mathcal{P}|$,
`Semigroup.partitionGammaLiteralSet P` is empty. -/
theorem partitionGammaLiteralSet_eq_empty [Finite X] {P : Set (Set X)} (hP : Setoid.IsPartition P)
    (hm : 2 ≤ P.ncard) : partitionGammaLiteralSet P = ∅ :=
  partitionGammaLiteralSet_eq_empty_of_nontrivial hP (Set.one_lt_ncard_iff_nontrivial.mp hm)

/-- The partition symmetry submonoid
$\mathrm{S}(X, \mathcal{P}) = \mathrm{T}(X, \mathcal{P}) \cap \mathrm{S}(X)$. -/
def partitionSymSubmonoid (P : Set (Set X)) : Submonoid (Function.End X)ᵐᵒᵖ :=
  partitionEndMonoid P ⊓ symSubmonoid X
lemma partitionSymSubmonoid_def (P : Set (Set X)) :
    partitionSymSubmonoid P = partitionEndMonoid P ⊓ symSubmonoid X := rfl
@[simp, grind =] theorem mem_partitionSymSubmonoid_iff {P : Set (Set X)} {f : (Function.End X)ᵐᵒᵖ} :
    f ∈ partitionSymSubmonoid P ↔ f ∈ partitionEndMonoid P ∧ f ∈ symSubmonoid X := Iff.rfl

/-- Inclusion $\mathrm{S}(X, \mathcal{P}) \le \mathrm{T}(X, \mathcal{P})$. -/
theorem partitionSymSubmonoid_le_partitionEndMonoid (P : Set (Set X)) :
    partitionSymSubmonoid P ≤ partitionEndMonoid P := inf_le_left

/-- The partition symmetry group as a subgroup of `(Equiv.Perm X)ᵐᵒᵖ`. -/
def partitionSymGroup (P : Set (Set X)) : Subgroup (Equiv.Perm X)ᵐᵒᵖ where
  carrier :=
    {g : (Equiv.Perm X)ᵐᵒᵖ |
      MulOpposite.op (⇑g.unop : Function.End X) ∈ partitionEndMonoid P ∧
        MulOpposite.op (⇑g.unop.symm : Function.End X) ∈ partitionEndMonoid P}
  one_mem' := ⟨(partitionEndMonoid P).one_mem, (partitionEndMonoid P).one_mem⟩
  mul_mem' hg₁ hg₂ :=
    ⟨(partitionEndMonoid P).mul_mem hg₁.1 hg₂.1, (partitionEndMonoid P).mul_mem hg₂.2 hg₁.2⟩
  inv_mem' hg := ⟨hg.2, hg.1⟩
lemma partitionSymGroup_def (P : Set (Set X)) : (partitionSymGroup P : Set (Equiv.Perm X)ᵐᵒᵖ) =
      {g : (Equiv.Perm X)ᵐᵒᵖ |
        MulOpposite.op (⇑g.unop : Function.End X) ∈ partitionEndMonoid P ∧
          MulOpposite.op (⇑g.unop.symm : Function.End X) ∈ partitionEndMonoid P} := rfl
@[simp, grind =] theorem mem_partitionSymGroup_iff {P : Set (Set X)} {g : (Equiv.Perm X)ᵐᵒᵖ} :
    g ∈ partitionSymGroup P ↔
      MulOpposite.op (⇑g.unop : Function.End X) ∈ partitionEndMonoid P ∧
        MulOpposite.op (⇑g.unop.symm : Function.End X) ∈ partitionEndMonoid P := Iff.rfl

/-- Multiplicative equivalence `(partitionEndMonoid P)ˣ ≃* partitionSymGroup P`. -/
def unitsPartitionEndMulEquivSymGroup (P : Set (Set X)) :
    (partitionEndMonoid P)ˣ ≃* partitionSymGroup P where
  toFun u :=
    ⟨unitsEndOpMulEquivPermOp X (Units.map (partitionEndMonoid P).subtype u),
      ⟨(u : partitionEndMonoid P).2, (↑u⁻¹ : partitionEndMonoid P).2⟩⟩
  invFun g :=
    { val := ⟨MulOpposite.op (⇑g.1.unop : Function.End X), g.2.1⟩,
      inv := ⟨MulOpposite.op (⇑g.1.unop.symm : Function.End X), g.2.2⟩,
      val_inv := Subtype.ext (MulOpposite.unop_injective (funext g.1.unop.symm_apply_apply)),
      inv_val := Subtype.ext (MulOpposite.unop_injective (funext g.1.unop.apply_symm_apply)) }
  left_inv _ := Units.ext (Subtype.ext rfl)
  right_inv _ := Subtype.ext (MulOpposite.unop_injective (Equiv.ext fun _ ↦ rfl))
  map_mul' _ _ := Subtype.ext (MulOpposite.unop_injective (Equiv.ext fun _ ↦ rfl))
@[simp, grind =] theorem unitsPartitionEndMulEquivSymGroup_apply_unop {P : Set (Set X)}
    (u : (partitionEndMonoid P)ˣ) (x : X) :
    (unitsPartitionEndMulEquivSymGroup P u).1.unop x = (u : partitionEndMonoid P).1.unop x := rfl
@[simp, grind =] theorem unitsPartitionEndMulEquivSymGroup_symm_val {P : Set (Set X)}
    (g : partitionSymGroup P) :
    (((unitsPartitionEndMulEquivSymGroup P).symm g : partitionEndMonoid P) :
      (Function.End X)ᵐᵒᵖ) = MulOpposite.op (⇑g.1.unop : Function.End X) := rfl

private lemma isUnit_equivPreserving_of_mem_partitionSymSubmonoid [Finite X] {P : Set (Set X)}
    (hP : Setoid.IsPartition P) {f : (Function.End X)ᵐᵒᵖ} (hf : f ∈ partitionSymSubmonoid P) :
    IsUnit (⟨f, (partitionEndMonoid_eq_equivPreserving hP) ▸ hf.1⟩ :
      equivPreserving (Setoid.mkClasses P hP.2)) := by
  let E : Setoid X := Setoid.mkClasses P hP.2
  let α : equivPreserving E := ⟨f, (partitionEndMonoid_eq_equivPreserving hP) ▸ hf.1⟩
  have hfn : equivPreservingFun α = f.unop := funext fun x ↦ equivPreservingFun_def α x
  have hbij : Function.Bijective (equivPreservingFun α) :=
    hfn ▸ mem_symSubmonoid_iff_bijective.mp hf.2
  have hq_surj : Function.Surjective (equivPreservingQuotMap α) := fun q ↦
    Quotient.inductionOn q fun y ↦
      let ⟨x, hx⟩ := hbij.2 y; ⟨Quotient.mk E x, by simp [hx]⟩
  exact isUnit_equivPreserving_iff_double_and_bijective.mpr
    ⟨mem_doubleEquivPreserving_iff_quotMap_injective.mpr
      (Finite.surjective_iff_bijective.mp hq_surj).1, hbij⟩

/-- On a finite type $X$ with a partition $\mathcal{P}$,
$\mathrm{S}(X, \mathcal{P}) \le \Sigma(X, \mathcal{P})$. -/
theorem partitionSymSubmonoid_le_partitionSigmaMonoid [Finite X] {P : Set (Set X)}
    (hP : Setoid.IsPartition P) : partitionSymSubmonoid P ≤ partitionSigmaMonoid P := by
  intro f hf
  obtain ⟨hdouble, -⟩ := isUnit_equivPreserving_iff_double_and_bijective.mp
    (isUnit_equivPreserving_of_mem_partitionSymSubmonoid hP hf)
  have hd := mem_doubleEquivPreserving_iff.mp hdouble
  rw [mem_partitionSigmaMonoid_iff]; intro x y
  simpa only [sameBlock_iff_mkClasses hP, equivPreservingFun_def] using @hd x y

/-- On a finite type $X$ with a partition $\mathcal{P}$,
$\mathrm{S}(X, \mathcal{P}) \le \Gamma(X, \mathcal{P})$. -/
theorem partitionSymSubmonoid_le_partitionGammaMonoid [Finite X] {P : Set (Set X)}
    (hP : Setoid.IsPartition P) : partitionSymSubmonoid P ≤ partitionGammaMonoid P := by
  intro f hf
  let α : equivPreserving (Setoid.mkClasses P hP.2) :=
    ⟨f, (partitionEndMonoid_eq_equivPreserving hP) ▸ hf.1⟩
  obtain ⟨-, himg⟩ := isUnit_equivPreserving_iff_bijective_and_image_mem_classes.mp
    (isUnit_equivPreserving_of_mem_partitionSymSubmonoid hP hf)
  have hfn : equivPreservingFun α = f.unop := funext fun x ↦ equivPreservingFun_def α x
  rw [mem_partitionGammaMonoid_iff]; intro A hA
  have hcls : (Setoid.mkClasses P hP.2).classes = P := Setoid.classes_mkClasses P hP
  have hmem : equivPreservingFun α '' A ∈ (Setoid.mkClasses P hP.2).classes :=
    himg A (hcls.symm ▸ hA)
  rw [hfn, hcls] at hmem; exact ⟨f.unop '' A, hmem, rfl⟩

private lemma isUnit_submonoid_of_le_partitionEndMonoid [Finite X] {P : Set (Set X)}
    (hP : Setoid.IsPartition P) (M : Submonoid (Function.End X)ᵐᵒᵖ)
    (hM_le : M ≤ partitionEndMonoid P) (hSym_le : partitionSymSubmonoid P ≤ M) :
    IsUnit.submonoid M = (partitionSymSubmonoid P).comap M.subtype := by
  ext ⟨f, hf⟩
  simp only [IsUnit.mem_submonoid_iff, Submonoid.mem_comap, Submonoid.coe_subtype]
  refine ⟨fun hunit ↦ ⟨hM_le hf, (IsUnit.mem_submonoid_iff _).mpr (hunit.map M.subtype)⟩,
    fun hsym ↦ ?_⟩
  obtain ⟨u, hu⟩ := isUnit_equivPreserving_of_mem_partitionSymSubmonoid hP hsym
  let uinv : equivPreserving (Setoid.mkClasses P hP.2) := ↑u⁻¹
  have hinv_sym : uinv.1 ∈ partitionSymSubmonoid P :=
    ⟨(partitionEndMonoid_eq_equivPreserving hP).symm ▸ uinv.2,
      (IsUnit.mem_submonoid_iff _).mpr (u⁻¹.isUnit.map (equivPreserving _).subtype)⟩
  have hval : (u : equivPreserving (Setoid.mkClasses P hP.2)).1 = f := congrArg Subtype.val hu
  exact ⟨{ val := ⟨f, hf⟩, inv := ⟨uinv.1, hSym_le hinv_sym⟩,
           val_inv := Subtype.ext <| by
             simpa only [Submonoid.coe_mul, Submonoid.coe_one, hval] using
               congrArg Subtype.val u.mul_inv,
           inv_val := Subtype.ext <| by
             simpa only [Submonoid.coe_mul, Submonoid.coe_one, hval] using
               congrArg Subtype.val u.inv_mul }, rfl⟩

/-- On a finite type $X$ with a partition $\mathcal{P}$, the submonoid of units of
$\mathrm{T}(X, \mathcal{P})$ equals the pullback of $\mathrm{S}(X, \mathcal{P})$. -/
theorem isUnit_submonoid_partitionEndMonoid_eq [Finite X] {P : Set (Set X)}
    (hP : Setoid.IsPartition P) :
    IsUnit.submonoid (partitionEndMonoid P) =
      (partitionSymSubmonoid P).comap (partitionEndMonoid P).subtype :=
  isUnit_submonoid_of_le_partitionEndMonoid hP (partitionEndMonoid P) le_rfl
    (partitionSymSubmonoid_le_partitionEndMonoid P)

/-- On a finite type $X$ with a partition $\mathcal{P}$, the submonoid of units of
$\Sigma(X, \mathcal{P})$ equals the pullback of $\mathrm{S}(X, \mathcal{P})$. -/
theorem isUnit_submonoid_partitionSigmaMonoid_eq [Finite X] {P : Set (Set X)}
    (hP : Setoid.IsPartition P) :
    IsUnit.submonoid (partitionSigmaMonoid P) =
      (partitionSymSubmonoid P).comap (partitionSigmaMonoid P).subtype :=
  isUnit_submonoid_of_le_partitionEndMonoid hP (partitionSigmaMonoid P)
    (partitionSigmaMonoid_le_partitionEndMonoid hP)
    (partitionSymSubmonoid_le_partitionSigmaMonoid hP)

/-- On a finite type $X$ with a partition $\mathcal{P}$, the submonoid of units of
$\Gamma(X, \mathcal{P})$ equals the pullback of $\mathrm{S}(X, \mathcal{P})$. -/
theorem isUnit_submonoid_partitionGammaMonoid_eq [Finite X] {P : Set (Set X)}
    (hP : Setoid.IsPartition P) :
    IsUnit.submonoid (partitionGammaMonoid P) =
      (partitionSymSubmonoid P).comap (partitionGammaMonoid P).subtype :=
  isUnit_submonoid_of_le_partitionEndMonoid hP (partitionGammaMonoid P)
    partitionGammaMonoid_le_partitionEndMonoid (partitionSymSubmonoid_le_partitionGammaMonoid hP)

/-- On a finite type $X$ with a partition $\mathcal{P}$, a permutation belongs to
`Semigroup.partitionSymGroup P` iff its forward map belongs to $\mathrm{T}(X, \mathcal{P})$. -/
theorem mem_partitionSymGroup_iff_of_finite [Finite X] {P : Set (Set X)}
    (hP : Setoid.IsPartition P) {g : (Equiv.Perm X)ᵐᵒᵖ} :
    g ∈ partitionSymGroup P ↔
      MulOpposite.op (⇑g.unop : Function.End X) ∈ partitionEndMonoid P := by
  rw [mem_partitionSymGroup_iff]; refine ⟨And.left, fun hfwd ↦ ⟨hfwd, ?_⟩⟩
  have hunit :
      IsUnit (⟨MulOpposite.op (⇑g.unop : Function.End X), hfwd⟩ : partitionEndMonoid P) := by
    rw [← IsUnit.mem_submonoid_iff, isUnit_submonoid_partitionEndMonoid_eq hP]
    exact ⟨hfwd, mem_symSubmonoid_iff_bijective.mpr g.unop.bijective⟩
  rcases hunit with ⟨u, hu⟩
  have heq :
      MulOpposite.op (⇑g.unop.symm : Function.End X) = (↑u⁻¹ : partitionEndMonoid P).1 := by
    apply MulOpposite.unop_injective; funext x
    have hval : (u : partitionEndMonoid P).1 = MulOpposite.op (⇑g.unop : Function.End X) :=
      congrArg Subtype.val hu
    have hx := congrArg (fun γ : (Function.End X)ᵐᵒᵖ ↦ γ.unop (g.unop.symm x))
      (congrArg Subtype.val u.mul_inv)
    simp only [Submonoid.coe_mul, Submonoid.coe_one, hval] at hx
    change (↑u⁻¹ : partitionEndMonoid P).1.unop (g.unop (g.unop.symm x)) = g.unop.symm x at hx
    rw [g.unop.apply_symm_apply] at hx; exact hx.symm
  rw [heq]; exact (↑u⁻¹ : partitionEndMonoid P).2

/-- Multiplicative equivalence `partitionSymSubmonoid P ≃* partitionSymGroup P` for a partition
$\mathcal{P}$ of a finite type $X$. -/
noncomputable def partitionSymSubmonoidMulEquivSymGroup [Finite X] {P : Set (Set X)}
    (hP : Setoid.IsPartition P) : partitionSymSubmonoid P ≃* partitionSymGroup P where
  toFun f :=
    ⟨MulOpposite.op (Equiv.ofBijective f.1.unop (mem_symSubmonoid_iff_bijective.mp f.2.2)),
      (mem_partitionSymGroup_iff_of_finite hP).mpr f.2.1⟩
  invFun g :=
    ⟨MulOpposite.op (⇑g.1.unop : Function.End X),
      ⟨g.2.1, mem_symSubmonoid_iff_bijective.mpr g.1.unop.bijective⟩⟩
  left_inv _ := Subtype.ext <| MulOpposite.unop_injective <| funext fun _ ↦ rfl
  right_inv _ := Subtype.ext <| MulOpposite.unop_injective <| Equiv.ext fun _ ↦ rfl
  map_mul' _ _ := Subtype.ext <| MulOpposite.unop_injective <| Equiv.ext fun _ ↦ rfl
@[simp, grind =] theorem partitionSymSubmonoidMulEquivSymGroup_apply_unop [Finite X]
    {P : Set (Set X)} (hP : Setoid.IsPartition P) (f : partitionSymSubmonoid P) (x : X) :
    (partitionSymSubmonoidMulEquivSymGroup hP f).1.unop x = f.1.unop x := rfl
@[simp, grind =] theorem partitionSymSubmonoidMulEquivSymGroup_symm_coe [Finite X]
    {P : Set (Set X)} (hP : Setoid.IsPartition P) (g : partitionSymGroup P) :
    ((partitionSymSubmonoidMulEquivSymGroup hP).symm g : (Function.End X)ᵐᵒᵖ) =
      MulOpposite.op (⇑g.1.unop : Function.End X) := rfl
end PartitionMonoids

section PartitionTransport
variable {X X' : Type*} {P : Set (Set X)} {P' : Set (Set X')}

/-- Multiplicative equivalence `(Function.End X)ᵐᵒᵖ ≃* (Function.End X')ᵐᵒᵖ` induced by conjugating
right-acting transformations along $e : X \simeq X'$. -/
def endOpCongr (e : X ≃ X') : (Function.End X)ᵐᵒᵖ ≃* (Function.End X')ᵐᵒᵖ where
  toFun f := MulOpposite.op (⇑e ∘ f.unop ∘ ⇑e.symm)
  invFun f' := MulOpposite.op (⇑e.symm ∘ f'.unop ∘ ⇑e)
  left_inv f := MulOpposite.unop_injective <| funext fun x ↦ by
    change e.symm (e (f.unop (e.symm (e x)))) = f.unop x; simp
  right_inv f' := MulOpposite.unop_injective <| funext fun x' ↦ by
    change e (e.symm (f'.unop (e (e.symm x')))) = f'.unop x'; simp
  map_mul' f g := MulOpposite.unop_injective <| funext fun x' ↦ by
    change e (g.unop (f.unop (e.symm x'))) = e (g.unop (e.symm (e (f.unop (e.symm x'))))); simp
lemma endOpCongr_def (e : X ≃ X') (f : (Function.End X)ᵐᵒᵖ) :
    endOpCongr e f = MulOpposite.op (⇑e ∘ f.unop ∘ ⇑e.symm) := rfl
@[simp, grind =] theorem endOpCongr_unop_apply (e : X ≃ X') (f : (Function.End X)ᵐᵒᵖ) (x' : X') :
    (endOpCongr e f).unop x' = e (f.unop (e.symm x')) := rfl
@[simp, grind =] theorem endOpCongr_symm (e : X ≃ X') :
    (endOpCongr e).symm = endOpCongr e.symm := rfl

/-- Restricts `Semigroup.endOpCongr e` to submonoids carried into each other. -/
def submonoidEndOpCongr {M : Submonoid (Function.End X)ᵐᵒᵖ} {M' : Submonoid (Function.End X')ᵐᵒᵖ}
    (e : X ≃ X') (h₁ : ∀ ⦃f⦄, f ∈ M → endOpCongr e f ∈ M')
    (h₂ : ∀ ⦃f'⦄, f' ∈ M' → endOpCongr e.symm f' ∈ M) : M ≃* M' where
  toFun f := ⟨endOpCongr e f.1, h₁ f.2⟩
  invFun f' := ⟨endOpCongr e.symm f'.1, h₂ f'.2⟩
  left_inv f := Subtype.ext ((endOpCongr e).symm_apply_apply f.1)
  right_inv f' := Subtype.ext ((endOpCongr e).apply_symm_apply f'.1)
  map_mul' f g := Subtype.ext (map_mul (endOpCongr e) f.1 g.1)

/-- If `(Set.image e) '' P = P'`, then `(Set.image e.symm) '' P' = P`. -/
theorem image_symm_partition_eq (e : X ≃ X') (he : (Set.image e) '' P = P') :
    (Set.image e.symm) '' P' = P := by
  subst he; ext A; simp only [Set.mem_image]
  refine ⟨?_, fun hA ↦ ⟨e '' A, ⟨A, hA, rfl⟩, by ext x; simp⟩⟩
  rintro ⟨_, ⟨B, hB, rfl⟩, rfl⟩; rwa [show e.symm '' (e '' B) = B by ext x; simp]

private lemma equiv_mem_image_iff {α β : Type*} (e : α ≃ β) (s : Set α) (y : β) :
    y ∈ e '' s ↔ e.symm y ∈ s :=
  ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ (e.symm_apply_apply x).symm ▸ hx,
   fun hy ↦ ⟨e.symm y, hy, e.apply_symm_apply y⟩⟩

/-- `Semigroup.endOpCongr` maps $\mathrm{T}(X, \mathcal{P})$ into $\mathrm{T}(X', \mathcal{P}')$. -/
theorem endOpCongr_mem_partitionEndMonoid (e : X ≃ X') (he : (Set.image e) '' P = P')
    {f : (Function.End X)ᵐᵒᵖ} (hf : f ∈ partitionEndMonoid P) :
    endOpCongr e f ∈ partitionEndMonoid P' := by
  subst he; rintro _ ⟨A, hA, rfl⟩; obtain ⟨B, hB, hfAB⟩ := hf A hA
  exact ⟨e '' B, ⟨B, hB, rfl⟩, fun _ ⟨_, ⟨x, hxA, hx⟩, hy⟩ ↦
    ⟨f.unop x, hfAB ⟨x, hxA, rfl⟩, by subst hx hy; simp⟩⟩

/-- `Semigroup.endOpCongr` maps $\Sigma(X, \mathcal{P})$ into $\Sigma(X', \mathcal{P}')$. -/
theorem endOpCongr_mem_partitionSigmaMonoid (e : X ≃ X') (he : (Set.image e) '' P = P')
    {f : (Function.End X)ᵐᵒᵖ} (hf : f ∈ partitionSigmaMonoid P) :
    endOpCongr e f ∈ partitionSigmaMonoid P' := by
  have hsame : ∀ x' y' : X', sameBlock P' x' y' ↔ sameBlock P (e.symm x') (e.symm y') := by
    subst he; intro x' y'; rw [sameBlock_def, sameBlock_def]
    exact ⟨fun h A hA ↦ by simpa only [equiv_mem_image_iff] using h (e '' A) ⟨A, hA, rfl⟩,
      fun h B' hB' ↦ by rcases hB' with ⟨A, hA, rfl⟩; simpa only [equiv_mem_image_iff] using h A hA⟩
  have hf' := mem_partitionSigmaMonoid_iff.mp hf
  rw [mem_partitionSigmaMonoid_iff]; intro x' y'; rw [hsame, hsame]
  simpa only [endOpCongr_unop_apply, Equiv.symm_apply_apply] using @hf' (e.symm x') (e.symm y')

/-- `Semigroup.endOpCongr` maps $\Gamma(X, \mathcal{P})$ into $\Gamma(X', \mathcal{P}')$. -/
theorem endOpCongr_mem_partitionGammaMonoid (e : X ≃ X') (he : (Set.image e) '' P = P')
    {f : (Function.End X)ᵐᵒᵖ} (hf : f ∈ partitionGammaMonoid P) :
    endOpCongr e f ∈ partitionGammaMonoid P' := by
  subst he; rintro _ ⟨A, hA, rfl⟩
  obtain ⟨B, hB, hfAB⟩ := mem_partitionGammaMonoid_iff.mp hf A hA
  refine ⟨e '' B, ⟨B, hB, rfl⟩, ?_⟩
  rw [← hfAB]; ext y'; simp only [Set.mem_image]; refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨x, hxA, rfl⟩, rfl⟩; exact ⟨f.unop x, ⟨x, hxA, rfl⟩, by simp⟩
  · rintro ⟨_, ⟨x, hxA, rfl⟩, rfl⟩; exact ⟨e x, ⟨x, hxA, rfl⟩, by simp⟩

/-- `Semigroup.endOpCongr` maps $\mathrm{S}(X)$ into $\mathrm{S}(X')$. -/
theorem endOpCongr_mem_symSubmonoid (e : X ≃ X') {f : (Function.End X)ᵐᵒᵖ}
    (hf : f ∈ symSubmonoid X) : endOpCongr e f ∈ symSubmonoid X' :=
  mem_symSubmonoid_iff_bijective.mpr <|
    e.bijective.comp ((mem_symSubmonoid_iff_bijective.mp hf).comp e.symm.bijective)

/-- Transport of $\mathrm{T}(X, \mathcal{P})$ along $e : X \simeq X'$. -/
def partitionEndMonoidCongr (e : X ≃ X') (he : (Set.image e) '' P = P') :
    partitionEndMonoid P ≃* partitionEndMonoid P' :=
  submonoidEndOpCongr e (fun _ ↦ endOpCongr_mem_partitionEndMonoid e he)
    (fun _ ↦ endOpCongr_mem_partitionEndMonoid e.symm (image_symm_partition_eq e he))
@[simp, grind =] theorem partitionEndMonoidCongr_coe (e : X ≃ X') (he : (Set.image e) '' P = P')
    (f : partitionEndMonoid P) :
    (partitionEndMonoidCongr e he f : (Function.End X')ᵐᵒᵖ) = endOpCongr e f.1 := rfl

/-- Transport of $\Sigma(X, \mathcal{P})$ along $e : X \simeq X'$. -/
def partitionSigmaMonoidCongr (e : X ≃ X') (he : (Set.image e) '' P = P') :
    partitionSigmaMonoid P ≃* partitionSigmaMonoid P' :=
  submonoidEndOpCongr e (fun _ ↦ endOpCongr_mem_partitionSigmaMonoid e he)
    (fun _ ↦ endOpCongr_mem_partitionSigmaMonoid e.symm (image_symm_partition_eq e he))
@[simp, grind =] theorem partitionSigmaMonoidCongr_coe (e : X ≃ X') (he : (Set.image e) '' P = P')
    (f : partitionSigmaMonoid P) :
    (partitionSigmaMonoidCongr e he f : (Function.End X')ᵐᵒᵖ) = endOpCongr e f.1 := rfl

/-- Transport of $\Gamma(X, \mathcal{P})$ along $e : X \simeq X'$. -/
def partitionGammaMonoidCongr (e : X ≃ X') (he : (Set.image e) '' P = P') :
    partitionGammaMonoid P ≃* partitionGammaMonoid P' :=
  submonoidEndOpCongr e (fun _ ↦ endOpCongr_mem_partitionGammaMonoid e he)
    (fun _ ↦ endOpCongr_mem_partitionGammaMonoid e.symm (image_symm_partition_eq e he))
@[simp, grind =] theorem partitionGammaMonoidCongr_coe (e : X ≃ X') (he : (Set.image e) '' P = P')
    (f : partitionGammaMonoid P) :
    (partitionGammaMonoidCongr e he f : (Function.End X')ᵐᵒᵖ) = endOpCongr e f.1 := rfl

/-- Transport of $\mathrm{S}(X, \mathcal{P})$ along $e : X \simeq X'$. -/
def partitionSymSubmonoidCongr (e : X ≃ X') (he : (Set.image e) '' P = P') :
    partitionSymSubmonoid P ≃* partitionSymSubmonoid P' :=
  submonoidEndOpCongr e
    (fun _ hf ↦ ⟨endOpCongr_mem_partitionEndMonoid e he hf.1, endOpCongr_mem_symSubmonoid e hf.2⟩)
    (fun _ hf' ↦ ⟨endOpCongr_mem_partitionEndMonoid e.symm (image_symm_partition_eq e he) hf'.1,
      endOpCongr_mem_symSubmonoid e.symm hf'.2⟩)
@[simp, grind =] theorem partitionSymSubmonoidCongr_coe (e : X ≃ X')
    (he : (Set.image e) '' P = P') (f : partitionSymSubmonoid P) :
    (partitionSymSubmonoidCongr e he f : (Function.End X')ᵐᵒᵖ) = endOpCongr e f.1 := rfl

/-- Transport of `Semigroup.partitionSymGroup P` along $e : X \simeq X'$. -/
def partitionSymGroupCongr (e : X ≃ X') (he : (Set.image e) '' P = P') :
    partitionSymGroup P ≃* partitionSymGroup P' where
  toFun g := ⟨MulOpposite.op (e.permCongr g.1.unop),
    ⟨endOpCongr_mem_partitionEndMonoid e he g.2.1, endOpCongr_mem_partitionEndMonoid e he g.2.2⟩⟩
  invFun g' := ⟨MulOpposite.op (e.symm.permCongr g'.1.unop),
    ⟨endOpCongr_mem_partitionEndMonoid e.symm (image_symm_partition_eq e he) g'.2.1,
      endOpCongr_mem_partitionEndMonoid e.symm (image_symm_partition_eq e he) g'.2.2⟩⟩
  left_inv _ := Subtype.ext <| MulOpposite.unop_injective <| Equiv.ext fun _ ↦ by simp
  right_inv _ := Subtype.ext <| MulOpposite.unop_injective <| Equiv.ext fun _ ↦ by simp
  map_mul' g₁ g₂ := Subtype.ext <| MulOpposite.unop_injective <| Equiv.ext fun x' ↦ by
    change e ((g₂.1.unop * g₁.1.unop) (e.symm x')) =
      (e.permCongr g₂.1.unop * e.permCongr g₁.1.unop) x'
    simp [Equiv.Perm.mul_apply]
@[simp, grind =] theorem partitionSymGroupCongr_apply_unop (e : X ≃ X')
    (he : (Set.image e) '' P = P') (g : partitionSymGroup P) (x' : X') :
    (partitionSymGroupCongr e he g).1.unop x' = e (g.1.unop (e.symm x')) := rfl

/-- `partitionEndMonoidCongr` commutes with the inclusion of `partitionSymSubmonoid`. -/
@[simp, grind =] theorem partitionEndMonoidCongr_inclusion_sym (e : X ≃ X')
    (he : (Set.image e) '' P = P') (g : partitionSymSubmonoid P) :
    partitionEndMonoidCongr e he
      (Submonoid.inclusion (partitionSymSubmonoid_le_partitionEndMonoid P) g) =
      Submonoid.inclusion (partitionSymSubmonoid_le_partitionEndMonoid P')
        (partitionSymSubmonoidCongr e he g) := rfl

/-- `partitionSigmaMonoidCongr` commutes with the inclusion of `partitionSymSubmonoid`. -/
@[simp, grind =] theorem partitionSigmaMonoidCongr_inclusion_sym [Finite X] [Finite X']
    (hP : Setoid.IsPartition P) (hP' : Setoid.IsPartition P')
    (e : X ≃ X') (he : (Set.image e) '' P = P') (g : partitionSymSubmonoid P) :
    partitionSigmaMonoidCongr e he
      (Submonoid.inclusion (partitionSymSubmonoid_le_partitionSigmaMonoid hP) g) =
      Submonoid.inclusion (partitionSymSubmonoid_le_partitionSigmaMonoid hP')
        (partitionSymSubmonoidCongr e he g) := rfl

/-- `partitionGammaMonoidCongr` commutes with the inclusion of `partitionSymSubmonoid`. -/
@[simp, grind =] theorem partitionGammaMonoidCongr_inclusion_sym [Finite X] [Finite X']
    (hP : Setoid.IsPartition P) (hP' : Setoid.IsPartition P')
    (e : X ≃ X') (he : (Set.image e) '' P = P') (g : partitionSymSubmonoid P) :
    partitionGammaMonoidCongr e he
      (Submonoid.inclusion (partitionSymSubmonoid_le_partitionGammaMonoid hP) g) =
      Submonoid.inclusion (partitionSymSubmonoid_le_partitionGammaMonoid hP')
        (partitionSymSubmonoidCongr e he g) := rfl

/-- Transport along `submonoidEndOpCongr` maps the pullback of $\mathrm{S}(X, \mathcal{P})$ onto
that of $\mathrm{S}(X', \mathcal{P}')$ (applying to $\mathrm{T}$, $\Sigma$, and $\Gamma$). -/
theorem map_comap_partitionSymSubmonoid_submonoidEndOpCongr
    {M : Submonoid (Function.End X)ᵐᵒᵖ} {M' : Submonoid (Function.End X')ᵐᵒᵖ}
    (e : X ≃ X') (he : (Set.image e) '' P = P')
    (h₁ : ∀ ⦃f⦄, f ∈ M → endOpCongr e f ∈ M')
    (h₂ : ∀ ⦃f'⦄, f' ∈ M' → endOpCongr e.symm f' ∈ M) :
    ((partitionSymSubmonoid P).comap M.subtype).map (submonoidEndOpCongr e h₁ h₂).toMonoidHom =
      (partitionSymSubmonoid P').comap M'.subtype := by
  ext f'
  simp only [Submonoid.mem_map, MulEquiv.coe_toMonoidHom, Submonoid.mem_comap,
    Submonoid.coe_subtype]
  refine ⟨fun ⟨f, hf, hff'⟩ ↦ hff' ▸
    ⟨endOpCongr_mem_partitionEndMonoid e he hf.1, endOpCongr_mem_symSubmonoid e hf.2⟩,
    fun hf' ↦ ⟨(submonoidEndOpCongr e h₁ h₂).symm f',
      ⟨endOpCongr_mem_partitionEndMonoid e.symm (image_symm_partition_eq e he) hf'.1,
        endOpCongr_mem_symSubmonoid e.symm hf'.2⟩,
      (submonoidEndOpCongr e h₁ h₂).apply_symm_apply f'⟩⟩
end PartitionTransport

private lemma list_prod_map_range_eq_finset_prod {M : Type*} [CommMonoid M] (f : ℕ → M) (n : ℕ) :
    ((List.range n).map f).prod = ∏ k ∈ Finset.range n, f k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.prod_append, List.map_singleton,
      List.prod_singleton, Finset.prod_range_succ, ih]

section WreathProduct
variable {Y Z : Type*}

/-- The coordinate-shift endomorphism representation
$\vartheta : R \to \mathrm{End}(Z \to S)$ defined by $(r\vartheta)(f)(z) = f(z r)$. -/
def wreathVartheta (S : Submonoid (Function.End Y)ᵐᵒᵖ) (R : Submonoid (Function.End Z)ᵐᵒᵖ) :
    R →* Monoid.End (Z → S) where
  toFun r := { toFun := fun f z ↦ f (r.1.unop z), map_one' := rfl, map_mul' := fun _ _ ↦ rfl }
  map_one' := rfl
  map_mul' _ _ := rfl
lemma wreathVartheta_def (S : Submonoid (Function.End Y)ᵐᵒᵖ)
    (R : Submonoid (Function.End Z)ᵐᵒᵖ) (r : R) (f : Z → S) :
    wreathVartheta S R r f = fun z ↦ f (r.1.unop z) := rfl
@[simp, grind =] theorem wreathVartheta_apply (S : Submonoid (Function.End Y)ᵐᵒᵖ)
    (R : Submonoid (Function.End Z)ᵐᵒᵖ) (r : R) (f : Z → S) (z : Z) :
    wreathVartheta S R r f z = f (r.1.unop z) := rfl

/-- The Straubing–Meldrum wreath product $S \wr R$ of right-acting transformation monoids
$S \le \mathrm{T}(Y)$ and $R \le \mathrm{T}(Z)$, with underlying carrier $(Z \to S) \times R$. -/
@[ext]
structure TransWreath (S : Submonoid (Function.End Y)ᵐᵒᵖ)
    (R : Submonoid (Function.End Z)ᵐᵒᵖ) where
  /-- The base family $Z \to S$ of fibre transformations. -/
  base : Z → S
  /-- The top transformation in $R$ acting on the index type $Z$. -/
  top : R

namespace TransWreath

section MonoidStructure
variable {S : Submonoid (Function.End Y)ᵐᵒᵖ} {R : Submonoid (Function.End Z)ᵐᵒᵖ}

/-- Identity element of `Semigroup.TransWreath S R`. -/
instance instOne : One (TransWreath S R) where one := ⟨1, 1⟩

/-- Multiplication $(s_1 r_1)(s_2 r_2) = (s_1 \cdot (r_1 \vartheta) s_2)(r_1 r_2)$ in
`Semigroup.TransWreath S R`. -/
instance instMul : Mul (TransWreath S R) where
  mul w₁ w₂ := ⟨fun z ↦ w₁.base z * w₂.base (w₁.top.1.unop z), w₁.top * w₂.top⟩
@[simp, grind =] theorem one_base : (1 : TransWreath S R).base = 1 := rfl
@[simp, grind =] theorem one_top : (1 : TransWreath S R).top = 1 := rfl
@[simp, grind =] theorem mul_base_apply (w₁ w₂ : TransWreath S R) (z : Z) :
    (w₁ * w₂).base z = w₁.base z * w₂.base (w₁.top.1.unop z) := rfl

/-- Pointwise base multiplication in `Semigroup.TransWreath S R` expressed via
`Semigroup.wreathVartheta`. -/
theorem mul_base_eq_wreathVartheta (w₁ w₂ : TransWreath S R) :
    (w₁ * w₂).base = w₁.base * wreathVartheta S R w₁.top w₂.base := rfl
@[simp, grind =] theorem mul_top (w₁ w₂ : TransWreath S R) : (w₁ * w₂).top = w₁.top * w₂.top := rfl

/-- Monoid structure on `Semigroup.TransWreath S R`. -/
instance instMonoid : Monoid (TransWreath S R) where
  mul_assoc _ _ _ := TransWreath.ext (funext fun _ ↦ mul_assoc _ _ _) (mul_assoc _ _ _)
  one_mul _ := TransWreath.ext (funext fun _ ↦ one_mul _) (one_mul _)
  mul_one _ := TransWreath.ext (funext fun _ ↦ mul_one _) (mul_one _)

/-- Finiteness of `Semigroup.TransWreath S R` when $Y$ and $Z$ are finite. -/
instance instFinite [Finite Y] [Finite Z] : Finite (TransWreath S R) := by
  have : Finite (Function.End Y)ᵐᵒᵖ := Finite.of_equiv (Y → Y) MulOpposite.opEquiv
  have : Finite (Function.End Z)ᵐᵒᵖ := Finite.of_equiv (Z → Z) MulOpposite.opEquiv
  exact Finite.of_equiv ((Z → S) × R)
    { toFun := fun p ↦ ⟨p.1, p.2⟩, invFun := fun w ↦ (w.base, w.top),
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }

/-- Right-acting transformation representation of `Semigroup.TransWreath S R` on $Y \times Z$,
sending $(y, z) \mapsto (y (w.\mathrm{base}\ z), z (w.\mathrm{top}))$. -/
def toEndOp : TransWreath S R →* (Function.End (Y × Z))ᵐᵒᵖ where
  toFun w := MulOpposite.op (fun p : Y × Z ↦ ((w.base p.2).1.unop p.1, w.top.1.unop p.2))
  map_one' := rfl
  map_mul' _ _ := rfl
lemma toEndOp_def (w : TransWreath S R) :
    w.toEndOp = MulOpposite.op (fun p : Y × Z ↦ ((w.base p.2).1.unop p.1, w.top.1.unop p.2)) :=
  rfl
@[simp, grind =] theorem toEndOp_unop_apply (w : TransWreath S R) (p : Y × Z) :
    w.toEndOp.unop p = ((w.base p.2).1.unop p.1, w.top.1.unop p.2) := rfl

/-- When $Y$ is nonempty, `Semigroup.TransWreath.toEndOp` is injective. -/
theorem toEndOp_injective [Nonempty Y] : Function.Injective (toEndOp (S := S) (R := R)) := by
  obtain ⟨y₀⟩ := ‹Nonempty Y›; intro w₁ w₂ h
  have hpt (y : Y) (z : Z) := congrArg (fun f : (Function.End (Y × Z))ᵐᵒᵖ ↦ f.unop (y, z)) h
  exact TransWreath.ext
    (funext fun z ↦ Subtype.ext <| MulOpposite.unop_injective <| funext fun y ↦
      congrArg Prod.fst (hpt y z))
    (Subtype.ext <| MulOpposite.unop_injective <| funext fun z ↦ congrArg Prod.snd (hpt y₀ z))

/-- Canonical monoid embedding $(Z \to S) \to S \wr R$ sending $s \mapsto (s, 1)$. -/
def baseHom : (Z → S) →* TransWreath S R where
  toFun s := ⟨s, 1⟩
  map_one' := rfl
  map_mul' _ _ := TransWreath.ext rfl (mul_one 1).symm
lemma baseHom_def (s : Z → S) : (baseHom s : TransWreath S R) = ⟨s, 1⟩ := rfl
@[simp, grind =] theorem baseHom_base (s : Z → S) : (baseHom (R := R) s).base = s := rfl
@[simp, grind =] theorem baseHom_top (s : Z → S) : (baseHom (R := R) s).top = 1 := rfl

/-- The canonical base embedding `Semigroup.TransWreath.baseHom` is injective. -/
theorem baseHom_injective : Function.Injective (baseHom (S := S) (R := R)) :=
  fun _ _ h ↦ congrArg TransWreath.base h

/-- Canonical monoid embedding $R \to S \wr R$ sending $r \mapsto (1, r)$. -/
def topHom : R →* TransWreath S R where
  toFun r := ⟨1, r⟩
  map_one' := rfl
  map_mul' _ _ := TransWreath.ext (funext fun _ ↦ (mul_one 1).symm) rfl
lemma topHom_def (r : R) : (topHom r : TransWreath S R) = ⟨1, r⟩ := rfl
@[simp, grind =] theorem topHom_base (r : R) : (topHom (S := S) r).base = 1 := rfl
@[simp, grind =] theorem topHom_top (r : R) : (topHom (S := S) r).top = r := rfl

/-- The canonical top embedding `Semigroup.TransWreath.topHom` is injective. -/
theorem topHom_injective : Function.Injective (topHom (S := S) (R := R)) :=
  fun _ _ h ↦ congrArg TransWreath.top h

/-- Decomposition $s r = \mathrm{baseHom}(s) \cdot \mathrm{topHom}(r)$ in `TransWreath S R`. -/
theorem baseHom_mul_topHom (s : Z → S) (r : R) :
    baseHom s * topHom r = (⟨s, r⟩ : TransWreath S R) :=
  TransWreath.ext (funext fun z ↦ mul_one (s z)) (one_mul r)

/-- Every $w \in S \wr R$ factors as $\mathrm{baseHom}(w.\mathrm{base}) \cdot
\mathrm{topHom}(w.\mathrm{top})$. -/
theorem baseHom_base_mul_topHom_top (w : TransWreath S R) :
    baseHom w.base * topHom w.top = w := baseHom_mul_topHom w.base w.top

/-- Canonical top-coordinate projection homomorphism $\varrho : S \wr R \to R$. -/
def projTopHom : TransWreath S R →* R where
  toFun w := w.top
  map_one' := rfl
  map_mul' _ _ := rfl
lemma projTopHom_def (w : TransWreath S R) : projTopHom w = w.top := rfl
@[simp, grind =] theorem projTopHom_apply (w : TransWreath S R) : projTopHom w = w.top := rfl

/-- Coordinate embedding $S \to S \wr R$ into the $i$-th base factor $\overline{S}_i$. -/
noncomputable def singleBaseHom (i : Z) : S →* TransWreath S R where
  toFun s := baseHom (@Pi.mulSingle Z (fun _ ↦ S) _ (Classical.decEq Z) i s)
  map_one' := by
    classical
    have hdec : Classical.decEq Z = (inferInstance : DecidableEq Z) := Subsingleton.elim _ _
    refine TransWreath.ext (funext fun z ↦ ?_) rfl
    change @Pi.mulSingle Z (fun _ ↦ S) _ (Classical.decEq Z) i 1 z = 1; rw [hdec]; simp
  map_mul' s₁ s₂ := by
    classical
    have hdec : Classical.decEq Z = (inferInstance : DecidableEq Z) := Subsingleton.elim _ _
    refine TransWreath.ext (funext fun z ↦ ?_) (mul_one 1).symm
    change @Pi.mulSingle Z (fun _ ↦ S) _ (Classical.decEq Z) i (s₁ * s₂) z =
      @Pi.mulSingle Z (fun _ ↦ S) _ (Classical.decEq Z) i s₁ z *
        @Pi.mulSingle Z (fun _ ↦ S) _ (Classical.decEq Z) i s₂ z
    rw [hdec]; by_cases hz : z = i <;> simp [hz]
lemma singleBaseHom_def (i : Z) (s : S) : singleBaseHom (R := R) i s =
      baseHom (@Pi.mulSingle Z (fun _ ↦ S) _ (Classical.decEq Z) i s) := rfl

/-- Under any `DecidableEq Z`, `singleBaseHom i s` equals `baseHom (Pi.mulSingle i s)`. -/
theorem singleBaseHom_eq_baseHom_mulSingle [DecidableEq Z] (i : Z) (s : S) :
    singleBaseHom (R := R) i s = baseHom (Pi.mulSingle i s) := by
  have hdec : Classical.decEq Z = (inferInstance : DecidableEq Z) := Subsingleton.elim _ _
  refine TransWreath.ext (funext fun z ↦ ?_) rfl
  change @Pi.mulSingle Z (fun _ ↦ S) _ (Classical.decEq Z) i s z =
    @Pi.mulSingle Z (fun _ ↦ S) _ inferInstance i s z
  rw [hdec]
@[simp, grind =] theorem singleBaseHom_top (i : Z) (s : S) :
    (singleBaseHom (R := R) i s).top = 1 := rfl
@[simp, grind =] theorem singleBaseHom_base_self (i : Z) (s : S) :
    (singleBaseHom (R := R) i s).base i = s := by
  classical
  rw [singleBaseHom_eq_baseHom_mulSingle]; simp

/-- At any coordinate $j \neq i$, `Semigroup.TransWreath.singleBaseHom i s` has trivial base
component $1$. -/
theorem singleBaseHom_base_of_ne {i j : Z} (h : j ≠ i) (s : S) :
    (singleBaseHom (R := R) i s).base j = 1 := by
  classical
  rw [singleBaseHom_eq_baseHom_mulSingle]; simp [h]

/-- For every coordinate $i \in Z$, `Semigroup.TransWreath.singleBaseHom i` is injective. -/
theorem singleBaseHom_injective (i : Z) : Function.Injective (singleBaseHom (S := S) (R := R) i) :=
  fun _ _ h ↦ by simpa using congrArg (fun w : TransWreath S R ↦ w.base i) h

/-- Left conjugation $r s r^{-1} = (r\vartheta) s$ of a base element by $r \in R^\times$. -/
theorem topHom_mul_baseHom_mul_topHom_inv (r : Rˣ) (s : Z → S) :
    topHom (r : R) * baseHom s * topHom (↑r⁻¹ : R) =
      baseHom (wreathVartheta S R (r : R) s) :=
  TransWreath.ext (funext fun z ↦ by change (1 * s ((r : R).1.unop z)) * 1 = _; simp) (by simp)

/-- Right conjugation $s^r = r^{-1} s r = (r^{-1}\vartheta) s$ by $r \in R^\times$. -/
theorem topHom_inv_mul_baseHom_mul_topHom (r : Rˣ) (s : Z → S) :
    topHom (↑r⁻¹ : R) * baseHom s * topHom (r : R) =
      baseHom (wreathVartheta S R (↑r⁻¹ : R) s) :=
  topHom_mul_baseHom_mul_topHom_inv r⁻¹ s

/-- Right conjugation by $r \in R^\times$ maps `singleBaseHom i` to
`singleBaseHom (r.1.1.unop i)`. -/
theorem topHom_inv_mul_singleBaseHom_mul_topHom (r : Rˣ) (i : Z) (s : S) :
    topHom (↑r⁻¹ : R) * singleBaseHom i s * topHom (r : R) =
      singleBaseHom (r.1.1.unop i) s := by
  classical
  rw [singleBaseHom_eq_baseHom_mulSingle, singleBaseHom_eq_baseHom_mulSingle,
    topHom_inv_mul_baseHom_mul_topHom]
  congr 1; funext z; rw [wreathVartheta_apply]
  have hrinv_r : ∀ x : Z, (r : R).1.unop ((↑r⁻¹ : R).1.unop x) = x := fun x ↦
    congrArg (fun γ : (Function.End Z)ᵐᵒᵖ ↦ γ.unop x) (congrArg Subtype.val r.inv_mul)
  have hr_rinv : ∀ x : Z, (↑r⁻¹ : R).1.unop ((r : R).1.unop x) = x := fun x ↦
    congrArg (fun γ : (Function.End Z)ᵐᵒᵖ ↦ γ.unop x) (congrArg Subtype.val r.mul_inv)
  have heq : ((↑r⁻¹ : R).1.unop z = i) ↔ (z = r.1.1.unop i) :=
    ⟨fun h ↦ by rw [← hrinv_r z, h], fun h ↦ by rw [h]; exact hr_rinv i⟩
  by_cases hz : z = r.1.1.unop i
  · rw [heq.mpr hz, Pi.mulSingle_eq_same, hz, Pi.mulSingle_eq_same]
  · rw [Pi.mulSingle_eq_of_ne (mt heq.mp hz), Pi.mulSingle_eq_of_ne hz]

/-- Right-conjugation multiplicative automorphism $w \mapsto r^{-1} w r$ on `TransWreath S R`
associated to a unit $r \in R^\times$. -/
def conjTopHom (r : Rˣ) : TransWreath S R ≃* TransWreath S R where
  toFun w := topHom (↑r⁻¹ : R) * w * topHom (r : R)
  invFun w := topHom (r : R) * w * topHom (↑r⁻¹ : R)
  left_inv w := by
    calc topHom (r : R) * (topHom (↑r⁻¹ : R) * w * topHom (r : R)) * topHom (↑r⁻¹ : R)
        = (topHom ((r : R) * ↑r⁻¹)) * w * (topHom ((r : R) * ↑r⁻¹)) := by
          simp only [map_mul, mul_assoc]
      _ = w := by simp
  right_inv w := by
    calc topHom (↑r⁻¹ : R) * (topHom (r : R) * w * topHom (↑r⁻¹ : R)) * topHom (r : R)
        = (topHom ((↑r⁻¹ : R) * (r : R))) * w * (topHom ((↑r⁻¹ : R) * (r : R))) := by
          simp only [map_mul, mul_assoc]
      _ = w := by simp
  map_mul' w₁ w₂ := by
    calc topHom (↑r⁻¹ : R) * (w₁ * w₂) * topHom (r : R)
        = topHom (↑r⁻¹ : R) * (w₁ * topHom ((r : R) * ↑r⁻¹) * w₂) * topHom (r : R) := by simp
      _ = (topHom (↑r⁻¹ : R) * w₁ * topHom (r : R)) *
            (topHom (↑r⁻¹ : R) * w₂ * topHom (r : R)) := by simp only [map_mul, mul_assoc]

@[simp, grind =] theorem conjTopHom_apply (r : Rˣ) (w : TransWreath S R) :
    conjTopHom r w = topHom (↑r⁻¹ : R) * w * topHom (r : R) := rfl

/-- Conjugating $\overline{S}_i = \mathrm{MonoidHom.mrange}(\mathrm{singleBaseHom}\ i)$ by
`conjTopHom r` yields $\overline{S}_{i r}$. -/
theorem map_conjTopHom_mrange_singleBaseHom (r : Rˣ) (i : Z) :
    (MonoidHom.mrange (singleBaseHom (S := S) (R := R) i)).map (conjTopHom r).toMonoidHom =
      MonoidHom.mrange (singleBaseHom (S := S) (R := R) (r.1.1.unop i)) := by
  ext w; simp only [Submonoid.mem_map, MonoidHom.mem_mrange, MulEquiv.coe_toMonoidHom,
    conjTopHom_apply]
  exact ⟨fun ⟨_, ⟨s, hs⟩, hw⟩ ↦
    ⟨s, (topHom_inv_mul_singleBaseHom_mul_topHom (S := S) r i s).symm.trans (hs ▸ hw)⟩,
    fun ⟨s, hs⟩ ↦ ⟨singleBaseHom i s, ⟨s, rfl⟩,
      (topHom_inv_mul_singleBaseHom_mul_topHom (S := S) r i s).trans hs⟩⟩

/-- Top coordinate of $w^n$ in `Semigroup.TransWreath S R`. -/
@[simp, grind =] theorem pow_top (w : TransWreath S R) (n : ℕ) : (w ^ n).top = w.top ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ, mul_top, ih, pow_succ]

/-- Base coordinate of $w^n$ in `Semigroup.TransWreath S R` over `List.range n`. -/
theorem pow_base_apply (w : TransWreath S R) (n : ℕ) (z : Z) :
    (w ^ n).base z = ((List.range n).map fun k ↦ w.base ((w.top ^ k).1.unop z)).prod := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ, mul_base_apply, ih, pow_top, List.range_succ, List.map_append, List.prod_append,
      List.map_singleton, List.prod_singleton]

/-- Image of the $z$-coordinate of $w^n$ under $\varphi : S \to M$ into a commutative monoid $M$,
expressed over `Finset.range n`. -/
theorem map_pow_base_apply {M : Type*} [CommMonoid M] (φ : S →* M) (w : TransWreath S R) (n : ℕ)
    (z : Z) :
    φ ((w ^ n).base z) = ∏ k ∈ Finset.range n, φ (w.base ((w.top ^ k).1.unop z)) := by
  rw [pow_base_apply, map_list_prod, List.map_map, list_prod_map_range_eq_finset_prod]; rfl
end MonoidStructure
end TransWreath

/-- The image submonoid $(S \wr R) \le \mathrm{T}(Y \times Z)$ of `Semigroup.TransWreath.toEndOp`.
-/
def wreathSubmonoid (S : Submonoid (Function.End Y)ᵐᵒᵖ)
    (R : Submonoid (Function.End Z)ᵐᵒᵖ) : Submonoid (Function.End (Y × Z))ᵐᵒᵖ :=
  MonoidHom.mrange (TransWreath.toEndOp (S := S) (R := R))
lemma wreathSubmonoid_def (S : Submonoid (Function.End Y)ᵐᵒᵖ) (R : Submonoid (Function.End Z)ᵐᵒᵖ) :
    wreathSubmonoid S R = MonoidHom.mrange (TransWreath.toEndOp (S := S) (R := R)) := rfl
@[simp, grind =] theorem mem_wreathSubmonoid_iff {S : Submonoid (Function.End Y)ᵐᵒᵖ}
    {R : Submonoid (Function.End Z)ᵐᵒᵖ} {f : (Function.End (Y × Z))ᵐᵒᵖ} :
    f ∈ wreathSubmonoid S R ↔ ∃ w : TransWreath S R, w.toEndOp = f := Iff.rfl

/-- Multiplicative equivalence `TransWreath S R ≃* wreathSubmonoid S R` when $Y$ is nonempty. -/
noncomputable def TransWreath.mulEquivWreathSubmonoid {S : Submonoid (Function.End Y)ᵐᵒᵖ}
    {R : Submonoid (Function.End Z)ᵐᵒᵖ} [Nonempty Y] :
    TransWreath S R ≃* wreathSubmonoid S R where
  toFun w := ⟨w.toEndOp, ⟨w, rfl⟩⟩
  invFun f := Classical.choose (mem_wreathSubmonoid_iff.mp f.2)
  left_inv w :=
    TransWreath.toEndOp_injective (Classical.choose_spec (⟨w, rfl⟩ : ∃ w', w'.toEndOp = w.toEndOp))
  right_inv f := Subtype.ext (Classical.choose_spec (mem_wreathSubmonoid_iff.mp f.2))
  map_mul' w₁ w₂ := Subtype.ext (map_mul TransWreath.toEndOp w₁ w₂)
@[simp, grind =] theorem TransWreath.mulEquivWreathSubmonoid_coe
    {S : Submonoid (Function.End Y)ᵐᵒᵖ} {R : Submonoid (Function.End Z)ᵐᵒᵖ} [Nonempty Y]
    (w : TransWreath S R) :
    (TransWreath.mulEquivWreathSubmonoid w : (Function.End (Y × Z))ᵐᵒᵖ) = w.toEndOp := rfl
end WreathProduct

section ProductPartitionWreathDecompositions
variable {Y Z : Type*}

/-- Decomposition $\mathrm{T}(Y \times Z, \mathcal{P}) = \mathrm{T}(Y) \wr \mathrm{T}(Z)$ for the
second-coordinate fibre partition $\mathcal{P}$ when $Y$ is nonempty. -/
theorem partitionEndMonoid_prodSndPartition [Nonempty Y] :
    partitionEndMonoid (Setoid.prodSndPartition Y Z) =
      wreathSubmonoid (⊤ : Submonoid (Function.End Y)ᵐᵒᵖ) (⊤ : Submonoid (Function.End Z)ᵐᵒᵖ) := by
  obtain ⟨y₀⟩ := ‹Nonempty Y›; ext f; simp only [mem_wreathSubmonoid_iff]
  refine ⟨fun hf ↦ ?_, ?_⟩
  · have hP := (Setoid.isUniformPartition_prodSndPartition (Y := Y) (Z := Z)).1
    have hker : f ∈ equivPreserving (Setoid.ker Prod.snd) := by
      rwa [partitionEndMonoid_eq_equivPreserving hP, Setoid.mkClasses_prodSndPartition] at hf
    refine ⟨⟨fun z ↦ ⟨MulOpposite.op (fun y : Y ↦ (f.unop (y, z)).1), trivial⟩,
      ⟨MulOpposite.op (fun z : Z ↦ (f.unop (y₀, z)).2), trivial⟩⟩,
      MulOpposite.unop_injective <| funext fun ⟨y, z⟩ ↦ Prod.ext rfl ?_⟩
    exact mem_equivPreserving_iff.mp hker (x := (y₀, z)) (y := (y, z)) rfl
  · rintro ⟨w, rfl⟩ A hA
    obtain ⟨z, rfl⟩ := Setoid.mem_prodSndPartition_iff_exists_snd_eq.mp hA
    refine ⟨(·, w.top.1.unop z) '' Set.univ, ⟨w.top.1.unop z, rfl⟩, ?_⟩
    rintro _ ⟨⟨y, z₀⟩, hz, rfl⟩; cases (hz : z₀ = z); exact ⟨(w.base z₀).1.unop y, trivial, rfl⟩

/-- Decomposition $\Sigma(Y \times Z, \mathcal{P}) = \mathrm{T}(Y) \wr \mathrm{S}(Z)$ when $Y$ is
nonempty and $Z$ is finite. -/
theorem partitionSigmaMonoid_prodSndPartition [Nonempty Y] [Finite Z] :
    partitionSigmaMonoid (Setoid.prodSndPartition Y Z) =
      wreathSubmonoid (⊤ : Submonoid (Function.End Y)ᵐᵒᵖ) (symSubmonoid Z) := by
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  have hP := (Setoid.isUniformPartition_prodSndPartition (Y := Y) (Z := Z)).1
  ext f; simp only [mem_wreathSubmonoid_iff]; refine ⟨fun hf ↦ ?_, ?_⟩
  · have hf_end : f ∈ partitionEndMonoid (Setoid.prodSndPartition Y Z) :=
      partitionSigmaMonoid_le_partitionEndMonoid hP hf
    rw [partitionEndMonoid_prodSndPartition, mem_wreathSubmonoid_iff] at hf_end
    obtain ⟨w, rfl⟩ := hf_end
    have hr_inj : Function.Injective w.top.1.unop := fun z₁ z₂ hz ↦ by
      have hsame := (mem_partitionSigmaMonoid_iff.mp hf (x := (y₀, z₁)) (y := (y₀, z₂))).mpr
      rw [sameBlock_iff_mkClasses hP, sameBlock_iff_mkClasses hP,
        Setoid.mkClasses_prodSndPartition] at hsame
      exact hsame hz
    exact ⟨⟨w.base, ⟨w.top.1,
      mem_symSubmonoid_iff_bijective.mpr (Finite.injective_iff_bijective.mp hr_inj)⟩⟩, rfl⟩
  · rintro ⟨w, rfl⟩; rw [mem_partitionSigmaMonoid_iff]; intro p₁ p₂
    rw [sameBlock_iff_mkClasses hP, sameBlock_iff_mkClasses hP, Setoid.mkClasses_prodSndPartition]
    change p₁.2 = p₂.2 ↔ w.top.1.unop p₁.2 = w.top.1.unop p₂.2
    exact ((mem_symSubmonoid_iff_bijective.mp w.top.2).1.eq_iff).symm

/-- Decomposition $\Gamma(Y \times Z, \mathcal{P}) = \mathrm{S}(Y) \wr \mathrm{T}(Z)$ when $Y$ is
nonempty and finite. -/
theorem partitionGammaMonoid_prodSndPartition [Nonempty Y] [Finite Y] :
    partitionGammaMonoid (Setoid.prodSndPartition Y Z) =
      wreathSubmonoid (symSubmonoid Y) (⊤ : Submonoid (Function.End Z)ᵐᵒᵖ) := by
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  ext f; simp only [mem_partitionGammaMonoid_iff, mem_wreathSubmonoid_iff]
  refine ⟨fun hf ↦ ?_, ?_⟩
  · have hf_end : f ∈ partitionEndMonoid (Setoid.prodSndPartition Y Z) :=
      partitionGammaMonoid_le_partitionEndMonoid (mem_partitionGammaMonoid_iff.mpr hf)
    rw [partitionEndMonoid_prodSndPartition, mem_wreathSubmonoid_iff] at hf_end
    obtain ⟨w, rfl⟩ := hf_end
    have hs_sym (z : Z) : (w.base z).1 ∈ symSubmonoid Y := by
      rw [mem_symSubmonoid_iff_bijective]
      refine Finite.surjective_iff_bijective.mp fun y' ↦ ?_
      obtain ⟨B, hB, hBz⟩ := hf ((·, z) '' Set.univ) ⟨z, rfl⟩
      obtain ⟨z', rfl⟩ := Setoid.mem_prodSndPartition_iff_exists_snd_eq.mp hB
      have hz' : w.top.1.unop z = z' :=
        (hBz ▸ ⟨(y₀, z), ⟨y₀, trivial, rfl⟩, rfl⟩ : w.toEndOp.unop (y₀, z) ∈ {p : Y × Z | p.2 = z'})
      rcases (hBz.symm ▸ hz' : (y', w.top.1.unop z) ∈ w.toEndOp.unop '' ((·, z) '' Set.univ)) with
        ⟨_, ⟨y, -, rfl⟩, hpair⟩
      exact ⟨y, congrArg Prod.fst hpair⟩
    exact ⟨⟨fun z ↦ ⟨(w.base z).1, hs_sym z⟩, w.top⟩, rfl⟩
  · rintro ⟨w, rfl⟩ A hA
    obtain ⟨z, rfl⟩ := Setoid.mem_prodSndPartition_iff_exists_snd_eq.mp hA
    refine ⟨(·, w.top.1.unop z) '' Set.univ, ⟨w.top.1.unop z, rfl⟩, ?_⟩
    ext ⟨y', z'⟩; simp only [Set.mem_image, Set.mem_univ, true_and]
    refine ⟨fun ⟨⟨y, z₀⟩, hz₀, hpair⟩ ↦ ?_, fun ⟨y'', hpair⟩ ↦ ?_⟩
    · cases (hz₀ : z₀ = z); rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
      exact ⟨(w.base z₀).1.unop y, rfl⟩
    · rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
      obtain ⟨y, hy⟩ := (mem_symSubmonoid_iff_bijective.mp (w.base z).2).2 y''
      exact ⟨(y, z), rfl, Prod.ext hy rfl⟩

/-- Decomposition $\mathrm{S}(Y \times Z, \mathcal{P}) = \mathrm{S}(Y) \wr \mathrm{S}(Z)$ when $Y$
is nonempty and $Y, Z$ are finite. -/
theorem partitionSymSubmonoid_prodSndPartition [Nonempty Y] [Finite Y] [Finite Z] :
    partitionSymSubmonoid (Setoid.prodSndPartition Y Z) =
      wreathSubmonoid (symSubmonoid Y) (symSubmonoid Z) := by
  have hP := (Setoid.isUniformPartition_prodSndPartition (Y := Y) (Z := Z)).1
  ext f; simp only [mem_partitionSymSubmonoid_iff, mem_wreathSubmonoid_iff]
  refine ⟨fun hf ↦ ?_, ?_⟩
  · have hsig : f ∈ wreathSubmonoid (⊤ : Submonoid (Function.End Y)ᵐᵒᵖ) (symSubmonoid Z) := by
      rw [← partitionSigmaMonoid_prodSndPartition]
      exact partitionSymSubmonoid_le_partitionSigmaMonoid hP hf
    have hgam : f ∈ wreathSubmonoid (symSubmonoid Y) (⊤ : Submonoid (Function.End Z)ᵐᵒᵖ) := by
      rw [← partitionGammaMonoid_prodSndPartition]
      exact partitionSymSubmonoid_le_partitionGammaMonoid hP hf
    obtain ⟨w₁, hw₁⟩ := mem_wreathSubmonoid_iff.mp hsig
    obtain ⟨w₂, hw₂⟩ := mem_wreathSubmonoid_iff.mp hgam
    have hv : (⟨w₁.base, ⟨w₁.top.1, trivial⟩⟩ :
        TransWreath (⊤ : Submonoid (Function.End Y)ᵐᵒᵖ) (⊤ : Submonoid (Function.End Z)ᵐᵒᵖ)) =
        ⟨fun z ↦ ⟨(w₂.base z).1, trivial⟩, w₂.top⟩ :=
      TransWreath.toEndOp_injective (hw₁.trans hw₂.symm)
    have hbase (z : Z) : (w₁.base z).1 = (w₂.base z).1 :=
      congrArg Subtype.val (congrFun (congrArg TransWreath.base hv) z)
    exact ⟨⟨fun z ↦ ⟨(w₂.base z).1, (w₂.base z).2⟩, w₁.top⟩, hw₁ ▸
      MulOpposite.unop_injective (funext fun ⟨y, z⟩ ↦
        Prod.ext (congrFun (congrArg MulOpposite.unop (hbase z).symm) y) rfl)⟩
  · rintro ⟨w, rfl⟩; refine ⟨?_, ?_⟩
    · rw [partitionEndMonoid_prodSndPartition, mem_wreathSubmonoid_iff]
      exact ⟨⟨fun z ↦ ⟨(w.base z).1, trivial⟩, ⟨w.top.1, trivial⟩⟩, rfl⟩
    · rw [mem_symSubmonoid_iff_bijective]
      let eB (z : Z) : Y ≃ Y :=
        Equiv.ofBijective (w.base z).1.unop (mem_symSubmonoid_iff_bijective.mp (w.base z).2)
      let eT : Z ≃ Z := Equiv.ofBijective w.top.1.unop (mem_symSubmonoid_iff_bijective.mp w.top.2)
      refine Function.bijective_iff_has_inverse.mpr
        ⟨fun p ↦ ((eB (eT.symm p.2)).symm p.1, eT.symm p.2), fun ⟨y, z⟩ ↦ ?_, fun ⟨y, z⟩ ↦ ?_⟩
      · change ((eB (eT.symm (eT z))).symm ((eB z) y), eT.symm (eT z)) = (y, z)
        have hz : eT.symm (eT z) = z := eT.symm_apply_apply z
        exact Prod.ext (by rw [hz]; exact (eB z).symm_apply_apply y) hz
      · change (eB (eT.symm z) ((eB (eT.symm z)).symm y), eT (eT.symm z)) = (y, z)
        exact Prod.ext ((eB (eT.symm z)).apply_symm_apply y) (eT.apply_symm_apply z)
end ProductPartitionWreathDecompositions
end Semigroup

end Papers.arxiv_0807_1214
