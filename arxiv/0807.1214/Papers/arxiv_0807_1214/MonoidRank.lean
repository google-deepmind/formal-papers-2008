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

public import Mathlib.Data.Finite.Perm
public import Mathlib.GroupTheory.Rank
public import Mathlib.Logic.Equiv.Fin.Rotate

import Mathlib.Algebra.Group.Units.Opposite
import Mathlib.GroupTheory.Perm.Fin

/-!
# Monoid Rank, Relative Rank, and Full Transformation Monoid Generation

This module formalizes under standard Lean axioms the foundational monoid rank and relative rank
theory, the unit-group decomposition of rank for finite monoids, symmetric group 2-generation, and
Howie's generation and rank theorems for finite full transformation monoids from
João Araújo and Csaba Schneider, *"The Rank of the Endomorphism Monoid of a Partition"*,
`arXiv:0807.1214v1`.

## Main declarations

- **Monoid rank** (`Monoid.rank`):
  `Monoid.fg_iff'`, `Monoid.instFGMulOpposite`, `Monoid.rank`, `Monoid.rank_def`,
  `Monoid.rank_spec`, `Monoid.rank_le`, `Monoid.rank_le_ncard_of_closure_eq_top`,
  `Monoid.isLeast_rank`, `Monoid.rank_eq_zero`, `Monoid.rank_eq_zero_iff`, `Monoid.rank_pos`,
  `Monoid.rank_le_of_surjective`, `Monoid.rank_congr`, `Monoid.rank_mulOpposite`,
  `Monoid.rank_eq_group_rank`.
- **Relative rank** (`Monoid.relRank`):
  `Monoid.exists_card_closure_union_eq_top`, `Monoid.relRank`, `Monoid.relRank_def`,
  `Monoid.relRank_spec`, `Monoid.relRank_le`, `Monoid.relRank_le_ncard`,
  `Monoid.isLeast_relRank`, `Monoid.relRank_empty`, `Monoid.relRank_eq_zero_iff`,
  `Monoid.relRank_pos_iff`, `Monoid.relRank_eq_one_of_closure_insert`, `Monoid.relRank_anti`,
  `Monoid.relRank_congr`, `Monoid.relRank_congr_preimage`.
- **Unit decomposition of rank in finite monoids**:
  `Monoid.isUnit_mul_iff_of_finite`, `Monoid.closure_units_preimage_eq_top_of_finite`,
  `Monoid.subgroup_closure_units_preimage_eq_top_of_finite`,
  `Monoid.closure_inter_isUnit_submonoid_of_finite`,
  `Monoid.isUnit_submonoid_le_closure_inter_of_finite`,
  `Monoid.rank_eq_relRank_isUnit_add_rank_units`,
  `Monoid.rank_eq_relRank_isUnit_add_group_rank_units`,
  `Monoid.rank_eq_relRank_isUnit_add_rank_isUnitSubmonoid`.
- **Full transformation monoid and symmetric group rank**:
  `MulOpposite.instFinite`, `Function.End.instFinite`, `Semigroup.collapseEnd`,
  `Semigroup.collapseEnd_def`,
  `Semigroup.collapseEnd_unop_self`, `Semigroup.collapseEnd_unop_of_ne`,
  `Semigroup.not_isUnit_collapseEnd`, `Semigroup.closure_isUnit_union_collapseEnd_eq_top`,
  `Semigroup.relRank_endOp_isUnit_eq_one`, `Equiv.Perm.closure_swap_finRotate_eq_top`,
  `Group.rank_perm_le_two`, `Group.rank_perm_eq_two`, `Semigroup.rank_endOp_eq_three`,
  `Semigroup.rank_end_eq_three`.

## Source correspondence

- `main.tex` (`arXiv:0807.1214v1`):
  - Section 1 (lines 84–90): definition of generating sets (with the empty word representing `1`)
    and monoid rank (`Monoid.rank`, `Monoid.isLeast_rank`, `Monoid.rank_eq_group_rank`).
  - Section 1 (line 91) and Section 3 (lines 438–442): Howie's generation of the full
    transformation monoid over its symmetric group of units by a single elementary collapse and the
    rank-3 consequence for `|Y| ≥ 3` (`Semigroup.collapseEnd`,
    `Semigroup.closure_isUnit_union_collapseEnd_eq_top`, `Semigroup.relRank_endOp_isUnit_eq_one`,
    `Semigroup.rank_endOp_eq_three`, `Semigroup.rank_end_eq_three`).
  - Section 3 (lines 381–386): definition of relative rank `rank(S : U)` (`Monoid.relRank`,
    `Monoid.isLeast_relRank`).
  - Section 3, Lemma 3.1 (lines 391–403): unit intersection of generating sets and
    `rank S = rank(S : G) + rank G` for finite monoids (`Monoid.isUnit_mul_iff_of_finite`,
    `Monoid.closure_units_preimage_eq_top_of_finite`,
    `Monoid.subgroup_closure_units_preimage_eq_top_of_finite`,
    `Monoid.closure_inter_isUnit_submonoid_of_finite`,
    `Monoid.isUnit_submonoid_le_closure_inter_of_finite`,
    `Monoid.rank_eq_relRank_isUnit_add_rank_units`,
    `Monoid.rank_eq_relRank_isUnit_add_group_rank_units`,
    `Monoid.rank_eq_relRank_isUnit_add_rank_isUnitSubmonoid`).
  - Section 4 (lines 657–660): 2-generation of finite symmetric groups
    (`Equiv.Perm.closure_swap_finRotate_eq_top`, `Group.rank_perm_le_two`,
    `Group.rank_perm_eq_two`).

## Formalization notes

None. Note that in Section 1 (line 91), the classical remark that a finite full transformation
semigroup has rank `3` applies in its standard non-degenerate regime `|Y| ≥ 3` (whereas `|Y| ≤ 1`
gives rank `0` and `|Y| = 2` gives rank `2`), matching the standing cardinality bound `|X| ≥ 3` in
the main theorems (`Semigroup.rank_endOp_eq_three`, `Semigroup.rank_end_eq_three`).
-/

@[expose] public section

namespace Papers.arxiv_0807_1214

/-! ### 1. Rank of a Finitely Generated Monoid -/

namespace Monoid

section MonoidRank

private lemma closure_image_op_eq_top_iff {M : Type*} [Monoid M] {S : Set M} :
    Submonoid.closure (MulOpposite.op '' S) = ⊤ ↔ Submonoid.closure S = ⊤ := by
  refine ⟨fun h ↦ eq_top_iff.mpr fun x _ ↦ ?_, fun h ↦ eq_top_iff.mpr fun x _ ↦ ?_⟩
  · have hx : MulOpposite.op x ∈ Submonoid.closure (MulOpposite.op '' S) := by
      rw [h]; trivial
    suffices ∀ y ∈ Submonoid.closure (MulOpposite.op '' S), y.unop ∈ Submonoid.closure S from
      this (MulOpposite.op x) hx
    intro y hy
    refine Submonoid.closure_induction ?_ ?_ ?_ hy
    · rintro _ ⟨s, hs, rfl⟩
      exact Submonoid.subset_closure hs
    · exact Submonoid.one_mem _
    · intro a b _ _ iha ihb
      rw [MulOpposite.unop_mul]
      exact Submonoid.mul_mem _ ihb iha
  · have hx : x.unop ∈ Submonoid.closure S := by
      rw [h]; trivial
    suffices ∀ y ∈ Submonoid.closure S,
        MulOpposite.op y ∈ Submonoid.closure (MulOpposite.op '' S) by
      simpa using this x.unop hx
    intro y hy
    refine Submonoid.closure_induction ?_ ?_ ?_ hy
    · intro s hs
      exact Submonoid.subset_closure ⟨s, hs, rfl⟩
    · exact Submonoid.one_mem _
    · intro a b _ _ iha ihb
      rw [MulOpposite.op_mul]
      exact Submonoid.mul_mem _ ihb iha

/-- The multiplicative opposite `Mᵐᵒᵖ` of a finitely generated monoid `M` is finitely generated. -/
instance instFGMulOpposite {M : Type*} [Monoid M] [Monoid.FG M] : Monoid.FG Mᵐᵒᵖ := by
  classical
  obtain ⟨S, hS⟩ := Monoid.exists_of_isMulFG M
  refine Monoid.isMulFG_iff.mpr ⟨S.image MulOpposite.op, ?_⟩
  rw [Finset.coe_image, closure_image_op_eq_top_iff]
  exact hS

/-- A monoid is finitely generated if and only if it admits a finite generating set of some natural
number cardinality. -/
theorem fg_iff' {M : Type*} [Monoid M] :
    Monoid.FG M ↔ ∃ n : ℕ, ∃ S : Finset M, S.card = n ∧ Submonoid.closure (S : Set M) = ⊤ :=
  Monoid.isMulFG_iff.trans
    ⟨fun ⟨S, hS⟩ ↦ ⟨S.card, S, rfl, hS⟩, fun ⟨_, S, _, hS⟩ ↦ ⟨S, hS⟩⟩

/-- The rank of a finitely generated monoid `M`, defined as the minimum cardinality of a finite
subset `S ⊆ M` whose submonoid closure (including the empty word `1`) equals `⊤`. -/
noncomputable def rank (M : Type*) [Monoid M] [h : Monoid.FG M] : ℕ :=
  @Nat.find _ (Classical.decPred _) (fg_iff'.mp h)

/-- Definitional unfolding of `Monoid.rank`. -/
lemma rank_def (M : Type*) [Monoid M] [h : Monoid.FG M] :
    Monoid.rank M = @Nat.find _ (Classical.decPred _) (fg_iff'.mp h) := rfl

/-- Witness specification for `Monoid.rank`: there exists a finite generating set `S : Finset M` of
cardinality `Monoid.rank M`. -/
lemma rank_spec (M : Type*) [Monoid M] [h : Monoid.FG M] :
    ∃ S : Finset M, S.card = Monoid.rank M ∧ Submonoid.closure (S : Set M) = ⊤ :=
  @Nat.find_spec _ (Classical.decPred _) (fg_iff'.mp h)

/-- Any finite generating `Finset` of `M` has cardinality at least `Monoid.rank M`. -/
lemma rank_le {M : Type*} [Monoid M] [h : Monoid.FG M] {S : Finset M}
    (hS : Submonoid.closure (S : Set M) = ⊤) : Monoid.rank M ≤ S.card :=
  @Nat.find_le _ _ (Classical.decPred _) (fg_iff'.mp h) ⟨S, rfl, hS⟩

/-- Any finite generating subset `U ⊆ M` satisfies `Monoid.rank M ≤ U.ncard`. -/
theorem rank_le_ncard_of_closure_eq_top {M : Type*} [Monoid M] [Monoid.FG M] {U : Set M}
    (hfin : U.Finite) (hU : Submonoid.closure U = ⊤) : Monoid.rank M ≤ U.ncard := by
  rw [Set.ncard_eq_toFinset_card U hfin]
  exact rank_le (by simpa using hU)

/-- `Monoid.rank M` is the least natural number realized as `U.ncard` among finite generating
subsets `U ⊆ M`. -/
theorem isLeast_rank {M : Type*} [Monoid M] [Monoid.FG M] :
    IsLeast {n : ℕ | ∃ U : Set M, U.Finite ∧ Submonoid.closure U = ⊤ ∧ U.ncard = n}
      (Monoid.rank M) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨S, hScard, hSgen⟩ := rank_spec M
    exact ⟨(S : Set M), S.finite_toSet, hSgen, by simpa using hScard⟩
  · rintro n ⟨U, hfin, hU, rfl⟩
    exact rank_le_ncard_of_closure_eq_top hfin hU

/-- Every subsingleton monoid has rank `0` (generated by the empty set via the empty word `1`). -/
theorem rank_eq_zero {M : Type*} [Monoid M] [Subsingleton M] : Monoid.rank M = 0 := by
  rw [← Nat.le_zero, ← Finset.card_empty (α := M)]
  exact rank_le (Subsingleton.elim _ _)

/-- A finitely generated monoid has rank `0` if and only if it is a subsingleton. -/
theorem rank_eq_zero_iff {M : Type*} [Monoid M] [Monoid.FG M] :
    Monoid.rank M = 0 ↔ Subsingleton M := by
  refine ⟨fun h ↦ ?_, fun _ ↦ rank_eq_zero⟩
  obtain ⟨S, hScard, hSgen⟩ := rank_spec M
  rw [h, Finset.card_eq_zero] at hScard
  subst hScard
  simpa [subsingleton_iff_bot_eq_top] using hSgen

/-- Every nontrivial finitely generated monoid has positive rank. -/
theorem rank_pos {M : Type*} [Monoid M] [Nontrivial M] [Monoid.FG M] : 0 < Monoid.rank M := by
  rwa [Nat.pos_iff_ne_zero, ne_eq, rank_eq_zero_iff, not_subsingleton_iff_nontrivial]

/-- Surjective monoid homomorphisms do not increase `Monoid.rank`. -/
theorem rank_le_of_surjective {M N : Type*} [Monoid M] [Monoid N] [Monoid.FG M] [Monoid.FG N]
    (f : M →* N) (hf : Function.Surjective f) : Monoid.rank N ≤ Monoid.rank M := by
  classical
  obtain ⟨S, hScard, hSgen⟩ := rank_spec M
  calc
    Monoid.rank N ≤ (S.image f).card := by
      apply rank_le
      rw [Finset.coe_image, ← MonoidHom.map_mclosure, hSgen, ← MonoidHom.mrange_eq_map]
      exact MonoidHom.mrange_eq_top.mpr hf
    _ ≤ S.card := Finset.card_image_le
    _ = Monoid.rank M := hScard

/-- Multiplicatively isomorphic finitely generated monoids have equal `Monoid.rank`. -/
theorem rank_congr {M N : Type*} [Monoid M] [Monoid N] [Monoid.FG M] [Monoid.FG N]
    (e : M ≃* N) : Monoid.rank M = Monoid.rank N :=
  le_antisymm (rank_le_of_surjective e.symm.toMonoidHom e.symm.surjective)
    (rank_le_of_surjective e.toMonoidHom e.surjective)

/-- The opposite monoid `Mᵐᵒᵖ` has the same rank as `M`. -/
theorem rank_mulOpposite {M : Type*} [Monoid M] [Monoid.FG M] :
    Monoid.rank Mᵐᵒᵖ = Monoid.rank M := by
  classical
  refine le_antisymm ?_ ?_
  · obtain ⟨S, hScard, hSgen⟩ := rank_spec M
    have hgen : Submonoid.closure ((S.image MulOpposite.op : Finset Mᵐᵒᵖ) : Set Mᵐᵒᵖ) = ⊤ := by
      rw [Finset.coe_image, closure_image_op_eq_top_iff]
      exact hSgen
    exact (rank_le hgen).trans (Finset.card_image_le.trans_eq hScard)
  · obtain ⟨T, hTcard, hTgen⟩ := rank_spec Mᵐᵒᵖ
    have himg : MulOpposite.op '' ((T.image MulOpposite.unop : Finset M) : Set M) =
        (T : Set Mᵐᵒᵖ) := by
      ext x
      simp only [Finset.coe_image, Set.mem_image, SetLike.mem_coe]
      exact ⟨fun ⟨_, ⟨t, ht, rfl⟩, h⟩ ↦ by simpa [← h] using ht,
        fun hx ↦ ⟨x.unop, ⟨x, hx, rfl⟩, MulOpposite.op_unop x⟩⟩
    have hgen : Submonoid.closure ((T.image MulOpposite.unop : Finset M) : Set M) = ⊤ := by
      rw [← closure_image_op_eq_top_iff, himg]
      exact hTgen
    exact (rank_le hgen).trans (Finset.card_image_le.trans_eq hTcard)

private lemma mclosure_eq_top_iff_closure_eq_top_of_finite {G : Type*} [Group G] [Finite G]
    {S : Set G} : Submonoid.closure S = ⊤ ↔ Subgroup.closure S = ⊤ := by
  refine ⟨Subgroup.closure_eq_top_of_mclosure_eq_top, fun hS ↦ eq_top_iff.mpr fun x _ ↦ ?_⟩
  have hx : x ∈ Subgroup.closure S := by rw [hS]; trivial
  refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hx
  · intro s hs
    exact Submonoid.subset_closure hs
  · exact Submonoid.one_mem _
  · intro a b _ _ iha ihb
    exact Submonoid.mul_mem _ iha ihb
  · intro a _ iha
    have hpos : 0 < orderOf a := (isOfFinOrder_of_finite a).orderOf_pos
    have hinv : a⁻¹ = a ^ (orderOf a - 1) := by
      refine inv_eq_of_mul_eq_one_right ?_
      rw [← pow_succ', Nat.sub_add_cancel hpos, pow_orderOf_eq_one]
    rw [hinv]
    exact Submonoid.pow_mem _ iha (orderOf a - 1)

/-- For any finite group `G`, its monoid rank `Monoid.rank G` coincides with its group rank
`Group.rank G` since inverses are positive powers. -/
theorem rank_eq_group_rank {G : Type*} [Group G] [Finite G] :
    Monoid.rank G = Group.rank G := by
  refine le_antisymm ?_ ?_
  · obtain ⟨S, hScard, hSgen⟩ := Group.rank_spec G
    exact (rank_le (mclosure_eq_top_iff_closure_eq_top_of_finite.mpr hSgen)).trans_eq hScard
  · obtain ⟨S, hScard, hSgen⟩ := rank_spec G
    exact (Group.rank_le (mclosure_eq_top_iff_closure_eq_top_of_finite.mp hSgen)).trans_eq hScard

end MonoidRank

/-! ### 2. Relative Rank of a Finitely Generated Monoid -/

section RelativeRank

/-- For any subset `U` of a finitely generated monoid `M`, there exists a finite `Finset` `V` of
some natural number cardinality such that `V ∪ U` generates `M`. -/
theorem exists_card_closure_union_eq_top (M : Type*) [Monoid M] [Monoid.FG M] (U : Set M) :
    ∃ n : ℕ, ∃ V : Finset M, V.card = n ∧ Submonoid.closure ((V : Set M) ∪ U) = ⊤ := by
  obtain ⟨S, hS⟩ := Monoid.exists_of_isMulFG M
  exact ⟨S.card, S, rfl, eq_top_iff.mpr (hS ▸ Submonoid.closure_mono Set.subset_union_left)⟩

/-- The relative rank `rank(M : U)` of a finitely generated monoid `M` modulo a subset `U ⊆ M`,
defined as the minimum cardinality of a finite subset `V ⊆ M` satisfying
`Submonoid.closure (V ∪ U) = ⊤`. -/
noncomputable def relRank (M : Type*) [Monoid M] [Monoid.FG M] (U : Set M) : ℕ :=
  @Nat.find _ (Classical.decPred _) (exists_card_closure_union_eq_top M U)

/-- Definitional unfolding of `Monoid.relRank`. -/
lemma relRank_def (M : Type*) [Monoid M] [Monoid.FG M] (U : Set M) :
    Monoid.relRank M U =
      @Nat.find _ (Classical.decPred _) (exists_card_closure_union_eq_top M U) := rfl

/-- Witness specification for `Monoid.relRank`: there exists `V : Finset M` of cardinality
`Monoid.relRank M U` with `Submonoid.closure (V ∪ U) = ⊤`. -/
lemma relRank_spec (M : Type*) [Monoid M] [Monoid.FG M] (U : Set M) :
    ∃ V : Finset M, V.card = Monoid.relRank M U ∧ Submonoid.closure ((V : Set M) ∪ U) = ⊤ :=
  @Nat.find_spec _ (Classical.decPred _) (exists_card_closure_union_eq_top M U)

/-- Any `Finset` `V` such that `V ∪ U` generates `M` has cardinality at least
`Monoid.relRank M U`. -/
lemma relRank_le {M : Type*} [Monoid M] [Monoid.FG M] {U : Set M} {V : Finset M}
    (hV : Submonoid.closure ((V : Set M) ∪ U) = ⊤) : Monoid.relRank M U ≤ V.card :=
  @Nat.find_le _ _ (Classical.decPred _) (exists_card_closure_union_eq_top M U) ⟨V, rfl, hV⟩

/-- Any finite subset `V ⊆ M` such that `V ∪ U` generates `M` satisfies
`Monoid.relRank M U ≤ V.ncard`. -/
theorem relRank_le_ncard {M : Type*} [Monoid M] [Monoid.FG M] {U V : Set M}
    (hfin : V.Finite) (hV : Submonoid.closure (V ∪ U) = ⊤) :
    Monoid.relRank M U ≤ V.ncard := by
  rw [Set.ncard_eq_toFinset_card V hfin]
  exact relRank_le (by simpa using hV)

/-- `Monoid.relRank M U` is the least natural number realized as `V.ncard` among finite subsets
`V ⊆ M` with `Submonoid.closure (V ∪ U) = ⊤`. -/
theorem isLeast_relRank {M : Type*} [Monoid M] [Monoid.FG M] (U : Set M) :
    IsLeast {n : ℕ | ∃ V : Set M, V.Finite ∧ Submonoid.closure (V ∪ U) = ⊤ ∧ V.ncard = n}
      (Monoid.relRank M U) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨V, hVcard, hVgen⟩ := relRank_spec M U
    exact ⟨(V : Set M), V.finite_toSet, hVgen, by simpa using hVcard⟩
  · rintro n ⟨V, hfin, hVgen, rfl⟩
    exact relRank_le_ncard hfin hVgen

/-- The relative rank of `M` modulo the empty set equals `Monoid.rank M`. -/
@[simp, grind =]
theorem relRank_empty {M : Type*} [Monoid M] [Monoid.FG M] :
    Monoid.relRank M ∅ = Monoid.rank M := by
  refine le_antisymm ?_ ?_
  · obtain ⟨S, hScard, hSgen⟩ := rank_spec M
    exact (relRank_le (by simpa using hSgen)).trans_eq hScard
  · obtain ⟨V, hVcard, hVgen⟩ := relRank_spec M ∅
    exact (rank_le (by simpa using hVgen)).trans_eq hVcard

/-- The relative rank `Monoid.relRank M U` vanishes if and only if `U` generates `M`. -/
@[simp, grind =]
theorem relRank_eq_zero_iff {M : Type*} [Monoid M] [Monoid.FG M] {U : Set M} :
    Monoid.relRank M U = 0 ↔ Submonoid.closure U = ⊤ := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨V, hVcard, hVgen⟩ := relRank_spec M U
    rw [h, Finset.card_eq_zero] at hVcard
    subst hVcard
    simpa using hVgen
  · rw [← Nat.le_zero, ← Finset.card_empty (α := M)]
    exact relRank_le (by simpa using h)

/-- The relative rank `Monoid.relRank M U` is positive if and only if `U` does not generate `M`. -/
theorem relRank_pos_iff {M : Type*} [Monoid M] [Monoid.FG M] {U : Set M} :
    0 < Monoid.relRank M U ↔ Submonoid.closure U ≠ ⊤ := by
  rw [Nat.pos_iff_ne_zero, ne_eq, relRank_eq_zero_iff]

/-- If `U` does not generate `M` while `insert a U` generates `M`, then
`Monoid.relRank M U = 1`. -/
theorem relRank_eq_one_of_closure_insert {M : Type*} [Monoid M] [Monoid.FG M] {U : Set M} {a : M}
    (hU : Submonoid.closure U ≠ ⊤) (ha : Submonoid.closure (insert a U) = ⊤) :
    Monoid.relRank M U = 1 := by
  have hpos : 0 < Monoid.relRank M U := relRank_pos_iff.mpr hU
  have hle : Monoid.relRank M U ≤ ({a} : Finset M).card := relRank_le (by simpa using ha)
  rw [Finset.card_singleton] at hle
  omega

/-- Relative rank is antitone in the modulus subset: `U₁ ⊆ U₂` implies
`Monoid.relRank M U₂ ≤ Monoid.relRank M U₁`. -/
theorem relRank_anti {M : Type*} [Monoid M] [Monoid.FG M] {U₁ U₂ : Set M} (h : U₁ ⊆ U₂) :
    Monoid.relRank M U₂ ≤ Monoid.relRank M U₁ := by
  obtain ⟨V, hVcard, hVgen⟩ := relRank_spec M U₁
  refine (relRank_le (V := V) ?_).trans_eq hVcard
  rw [eq_top_iff, ← hVgen]
  exact Submonoid.closure_mono (Set.union_subset_union_right _ h)

private lemma relRank_image_le_of_surjective {M N : Type*} [Monoid M] [Monoid N]
    [Monoid.FG M] [Monoid.FG N] (f : M →* N) (hf : Function.Surjective f) (U : Set M) :
    Monoid.relRank N (f '' U) ≤ Monoid.relRank M U := by
  classical
  obtain ⟨V, hVcard, hVgen⟩ := relRank_spec M U
  calc
    Monoid.relRank N (f '' U) ≤ (V.image f).card := by
      apply relRank_le
      rw [Finset.coe_image, ← Set.image_union, ← MonoidHom.map_mclosure, hVgen,
        ← MonoidHom.mrange_eq_map]
      exact MonoidHom.mrange_eq_top.mpr hf
    _ ≤ V.card := Finset.card_image_le
    _ = Monoid.relRank M U := hVcard

/-- Relative rank is invariant under multiplicative equivalence when transporting the modulus
subset by forward image. -/
theorem relRank_congr {M N : Type*} [Monoid M] [Monoid N] [Monoid.FG M] [Monoid.FG N]
    (e : M ≃* N) (U : Set M) : Monoid.relRank N (e '' U) = Monoid.relRank M U := by
  refine le_antisymm (relRank_image_le_of_surjective e.toMonoidHom e.surjective U) ?_
  have himg : e.symm '' (e '' U) = U := e.toEquiv.symm_image_image U
  simpa [himg] using relRank_image_le_of_surjective e.symm.toMonoidHom e.symm.surjective (e '' U)

/-- Relative rank is invariant under multiplicative equivalence when pulling back the modulus
subset by preimage. -/
theorem relRank_congr_preimage {M N : Type*} [Monoid M] [Monoid N] [Monoid.FG M] [Monoid.FG N]
    (e : M ≃* N) (V : Set N) : Monoid.relRank M (e ⁻¹' V) = Monoid.relRank N V := by
  have hpre : e ⁻¹' V = e.symm '' V := (e.toEquiv.image_symm_eq_preimage V).symm
  rw [hpre]
  exact relRank_congr e.symm V

end RelativeRank

/-! ### 3. Unit Decomposition of Rank in Finite Monoids -/

section FiniteUnitsDecomposition

/-- In a finite monoid, a product `x * y` is a unit if and only if both `x` and `y` are units. -/
theorem isUnit_mul_iff_of_finite {M : Type*} [Monoid M] [Finite M] {x y : M} :
    IsUnit (x * y) ↔ IsUnit x ∧ IsUnit y := by
  refine ⟨fun hxy ↦ ?_, fun ⟨hx, hy⟩ ↦ hx.mul hy⟩
  obtain ⟨u, hu⟩ := hxy
  let w : M := y * ↑u⁻¹
  have hxw : x * w = 1 := by
    calc
      x * (y * ↑u⁻¹) = (x * y) * ↑u⁻¹ := (mul_assoc x y _).symm
      _ = (u : M) * ↑u⁻¹ := by rw [hu]
      _ = 1 := u.val_inv
  have hsurj : Function.Surjective (fun z : M ↦ x * z) := fun m ↦
    ⟨w * m, by dsimp only; rw [← mul_assoc, hxw, one_mul]⟩
  have hinj : Function.Injective (fun z : M ↦ x * z) :=
    (Finite.surjective_iff_bijective.mp hsurj).injective
  have hwx : w * x = 1 := hinj (by dsimp only; rw [← mul_assoc, hxw, one_mul, mul_one])
  have hx : IsUnit x := ⟨⟨x, w, hxw, hwx⟩, rfl⟩
  let ux : Mˣ := hx.unit
  have hy_eq : y = ↑ux⁻¹ * (x * y) := by
    rw [← hx.unit_spec, ← mul_assoc, Units.inv_mul, one_mul]
  exact ⟨hx, hy_eq ▸ ux⁻¹.isUnit.mul (hu ▸ u.isUnit)⟩

/-- In a finite monoid `M`, if `U ⊆ M` generates `M` as a monoid, then `Units.val ⁻¹' U` generates
the unit group `Mˣ` as a monoid. -/
theorem closure_units_preimage_eq_top_of_finite {M : Type*} [Monoid M] [Finite M] {U : Set M}
    (hU : Submonoid.closure U = ⊤) :
    Submonoid.closure (Units.val ⁻¹' U : Set Mˣ) = ⊤ := by
  rw [eq_top_iff]
  intro g _
  have hg : (g : M) ∈ Submonoid.closure U := by rw [hU]; trivial
  suffices ∀ m ∈ Submonoid.closure U, ∀ v : Mˣ, (v : M) = m →
      v ∈ Submonoid.closure (Units.val ⁻¹' U : Set Mˣ) from
    this (g : M) hg g rfl
  intro m hm
  refine Submonoid.closure_induction ?_ ?_ ?_ hm
  · intro u hu v hv
    exact Submonoid.subset_closure (by simpa [Set.mem_preimage, hv] using hu)
  · intro v hv
    have hv1 : v = 1 := Units.ext hv
    rw [hv1]
    exact Submonoid.one_mem _
  · intro a b _ _ iha ihb v hv
    have hab : IsUnit (a * b) := hv ▸ v.isUnit
    obtain ⟨ha, hb⟩ := isUnit_mul_iff_of_finite.mp hab
    let ua : Mˣ := ha.unit
    let ub : Mˣ := hb.unit
    have hv_eq : v = ua * ub := Units.ext (by simp [ua, ub, hv])
    rw [hv_eq]
    exact Submonoid.mul_mem _ (iha ua ha.unit_spec) (ihb ub hb.unit_spec)

/-- In a finite monoid `M`, if `U ⊆ M` generates `M` as a monoid, then `Units.val ⁻¹' U` generates
the unit group `Mˣ` as a subgroup. -/
theorem subgroup_closure_units_preimage_eq_top_of_finite {M : Type*} [Monoid M] [Finite M]
    {U : Set M} (hU : Submonoid.closure U = ⊤) :
    Subgroup.closure (Units.val ⁻¹' U : Set Mˣ) = ⊤ :=
  Subgroup.closure_eq_top_of_mclosure_eq_top (closure_units_preimage_eq_top_of_finite hU)

/-- In a finite monoid `M`, if `U ⊆ M` generates `M`, then the preimage of `U` in
`IsUnit.submonoid M` generates `IsUnit.submonoid M`. -/
theorem closure_inter_isUnit_submonoid_of_finite {M : Type*} [Monoid M] [Finite M] {U : Set M}
    (hU : Submonoid.closure U = ⊤) :
    Submonoid.closure ((IsUnit.submonoid M).subtype ⁻¹' U) = ⊤ := by
  let e : Mˣ ≃* IsUnit.submonoid M := Submonoid.unitsTypeEquivIsUnitSubmonoid
  have himg : e '' (Units.val ⁻¹' U : Set Mˣ) = (IsUnit.submonoid M).subtype ⁻¹' U := by
    ext x
    simp only [Set.mem_image, Set.mem_preimage, Submonoid.coe_subtype]
    refine ⟨?_, fun hx ↦ ?_⟩
    · rintro ⟨u, hu, rfl⟩
      exact hu
    · have hxu : IsUnit (x : M) := x.2
      exact ⟨hxu.unit, hxu.unit_spec.symm ▸ hx, Subtype.ext hxu.unit_spec⟩
  rw [← himg, ← MulEquiv.coe_toMonoidHom, ← MonoidHom.map_mclosure e.toMonoidHom,
    closure_units_preimage_eq_top_of_finite hU, ← MonoidHom.mrange_eq_map]
  exact MonoidHom.mrange_eq_top.mpr e.surjective

/-- In a finite monoid `M`, if `U ⊆ M` generates `M`, then the submonoid of units
`IsUnit.submonoid M` is contained in `Submonoid.closure (U ∩ IsUnit.submonoid M)`. -/
theorem isUnit_submonoid_le_closure_inter_of_finite {M : Type*} [Monoid M] [Finite M] {U : Set M}
    (hU : Submonoid.closure U = ⊤) :
    IsUnit.submonoid M ≤ Submonoid.closure (U ∩ (IsUnit.submonoid M : Set M)) := by
  intro m hm
  have hx : (⟨m, hm⟩ : IsUnit.submonoid M) ∈
      Submonoid.closure ((IsUnit.submonoid M).subtype ⁻¹' U) := by
    rw [closure_inter_isUnit_submonoid_of_finite hU]; trivial
  have hmap := Submonoid.mem_map_of_mem (IsUnit.submonoid M).subtype hx
  rw [MonoidHom.map_mclosure] at hmap
  refine Submonoid.closure_mono ?_ hmap
  rintro _ ⟨y, hy, rfl⟩
  exact ⟨hy, y.2⟩

/-- For any finite monoid `M`, its monoid rank decomposes as the relative rank modulo its unit
submonoid plus `Monoid.rank Mˣ`. -/
theorem rank_eq_relRank_isUnit_add_rank_units {M : Type*} [Monoid M] [Finite M] :
    Monoid.rank M = Monoid.relRank M (IsUnit.submonoid M : Set M) + Monoid.rank Mˣ := by
  classical
  let G : Set M := (IsUnit.submonoid M : Set M)
  refine le_antisymm ?_ ?_
  · obtain ⟨V, hVcard, hVgen⟩ := relRank_spec M G
    obtain ⟨W, hWcard, hWgen⟩ := rank_spec Mˣ
    let W' : Finset M := W.image Units.val
    have hG_sub : G ⊆ Submonoid.closure ((V : Set M) ∪ (W' : Set M)) := by
      intro m hm
      obtain ⟨u, rfl⟩ := hm
      have hu : u ∈ Submonoid.closure (W : Set Mˣ) := by rw [hWgen]; trivial
      have hmap := Submonoid.mem_map_of_mem (Units.coeHom M) hu
      rw [MonoidHom.map_mclosure] at hmap
      refine Submonoid.closure_mono ?_ hmap
      rintro _ ⟨w, hw, rfl⟩
      exact Or.inr (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨w, hw, rfl⟩))
    have hVW_gen : Submonoid.closure (((V ∪ W') : Finset M) : Set M) = ⊤ := by
      rw [Finset.coe_union, eq_top_iff, ← hVgen, Submonoid.closure_le]
      exact Set.union_subset
        (Submonoid.subset_closure.trans (Submonoid.closure_mono Set.subset_union_left)) hG_sub
    calc
      Monoid.rank M ≤ (V ∪ W').card := rank_le hVW_gen
      _ ≤ V.card + W'.card := Finset.card_union_le V W'
      _ ≤ V.card + W.card := Nat.add_le_add_left Finset.card_image_le V.card
      _ = Monoid.relRank M G + Monoid.rank Mˣ := by rw [hVcard, hWcard]
  · obtain ⟨S, hScard, hSgen⟩ := rank_spec M
    let S₁ : Finset M := S.filter (fun x ↦ ¬ IsUnit x)
    let S₂ : Finset M := S.filter (fun x ↦ IsUnit x)
    have hcard_split : S₁.card + S₂.card = Monoid.rank M := by
      have hdisj : Disjoint S₁ S₂ :=
        Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦
          (Finset.mem_filter.mp hx₁).2 (Finset.mem_filter.mp hx₂).2
      have hunion : S₁ ∪ S₂ = S := by
        ext x
        simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter]
        exact ⟨fun h ↦ h.elim And.left And.left,
          fun hx ↦ if h : IsUnit x then Or.inr ⟨hx, h⟩ else Or.inl ⟨hx, h⟩⟩
      rw [← Finset.card_union_of_disjoint hdisj, hunion, hScard]
    have hrel_le : Monoid.relRank M G ≤ S₁.card := by
      refine relRank_le ?_
      rw [eq_top_iff, ← hSgen]
      refine Submonoid.closure_mono fun x hx ↦ ?_
      by_cases hxu : IsUnit x
      · exact Or.inr hxu
      · exact Or.inl (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hx, hxu⟩))
    let T : Finset Mˣ := S₂.preimage Units.val Units.val_injective.injOn
    have hT_coe : (T : Set Mˣ) = Units.val ⁻¹' (S : Set M) := by
      ext u
      simp [T, S₂]
    have hT_gen : Submonoid.closure (T : Set Mˣ) = ⊤ := by
      rw [hT_coe]
      exact closure_units_preimage_eq_top_of_finite hSgen
    have hT_card : T.card ≤ S₂.card := by
      rw [← Finset.card_image_of_injOn Units.val_injective.injOn, Finset.image_preimage]
      exact Finset.card_filter_le _ _
    have hunit_le : Monoid.rank Mˣ ≤ S₂.card := (rank_le hT_gen).trans hT_card
    calc
      Monoid.relRank M G + Monoid.rank Mˣ ≤ S₁.card + S₂.card := Nat.add_le_add hrel_le hunit_le
      _ = Monoid.rank M := hcard_split

/-- For any finite monoid `M`, its monoid rank equals its relative rank modulo its unit submonoid
plus `Group.rank Mˣ`. -/
theorem rank_eq_relRank_isUnit_add_group_rank_units {M : Type*} [Monoid M] [Finite M] :
    Monoid.rank M = Monoid.relRank M (IsUnit.submonoid M : Set M) + Group.rank Mˣ := by
  rw [rank_eq_relRank_isUnit_add_rank_units, rank_eq_group_rank]

/-- For any finite monoid `M`, its monoid rank equals its relative rank modulo its unit submonoid
plus `Monoid.rank (IsUnit.submonoid M)`. -/
theorem rank_eq_relRank_isUnit_add_rank_isUnitSubmonoid {M : Type*} [Monoid M] [Finite M] :
    Monoid.rank M =
      Monoid.relRank M (IsUnit.submonoid M : Set M) + Monoid.rank (IsUnit.submonoid M) := by
  rw [rank_eq_relRank_isUnit_add_rank_units, rank_congr Submonoid.unitsTypeEquivIsUnitSubmonoid]

end FiniteUnitsDecomposition

end Monoid

/-! ### 4. Symmetric Group 2-Generation and Full Transformation Monoid Rank -/

/-- For a finite type `α`, its multiplicative opposite `αᵐᵒᵖ` is finite. -/
instance MulOpposite.instFinite {α : Type*} [Finite α] : Finite αᵐᵒᵖ :=
  Finite.of_equiv α MulOpposite.opEquiv

/-- For a finite type `Y`, the endomorphism monoid `Function.End Y` is finite. -/
instance Function.End.instFinite {Y : Type*} [Finite Y] : Finite (Function.End Y) :=
  inferInstanceAs (Finite (Y → Y))

section SymmetricGroupRank

/-- For `n ≥ 2`, the symmetric group `Equiv.Perm (Fin n)` is generated by the adjacent
transposition `Equiv.swap 0 1` and the full `n`-cycle `finRotate n`. -/
theorem Equiv.Perm.closure_swap_finRotate_eq_top {n : ℕ} (hn : 2 ≤ n) :
    Subgroup.closure {Equiv.swap (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩, finRotate n} = ⊤ := by
  rcases n with _ | _ | m
  · omega
  · omega
  have hrot0 : finRotate (m + 2) ⟨0, by omega⟩ = ⟨1, by omega⟩ := by
    ext
    simp
  have hgen := Equiv.Perm.closure_cycle_adjacent_swap (isCycle_finRotate_of_le hn)
    (support_finRotate_of_le hn) ⟨0, by omega⟩
  rwa [hrot0, Set.pair_comm] at hgen

/-- Every finite symmetric group `Equiv.Perm Y` is generated by at most `2` elements. -/
theorem Group.rank_perm_le_two {Y : Type*} [Finite Y] : Group.rank (Equiv.Perm Y) ≤ 2 := by
  classical
  let n : ℕ := Nat.card Y
  have heq : Group.rank (Equiv.Perm Y) = Group.rank (Equiv.Perm (Fin n)) :=
    Group.rank_congr (Equiv.permCongrHom (Finite.equivFin Y))
  rw [heq]
  by_cases hn : 2 ≤ n
  · let S : Finset (Equiv.Perm (Fin n)) :=
      {Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩, finRotate n}
    have hgen : Subgroup.closure (S : Set (Equiv.Perm (Fin n))) = ⊤ := by
      simpa [S] using Equiv.Perm.closure_swap_finRotate_eq_top hn
    exact (Group.rank_le hgen).trans Finset.card_le_two
  · have : Subsingleton (Fin n) := Fin.subsingleton_iff_le_one.mpr (by omega)
    rw [Group.rank_eq_zero (Equiv.Perm (Fin n))]
    omega

/-- For any finite type `Y` with `3 ≤ Nat.card Y`, the symmetric group `Equiv.Perm Y` has group
rank equal to `2`. -/
theorem Group.rank_perm_eq_two {Y : Type*} [Finite Y] (hY : 3 ≤ Nat.card Y) :
    Group.rank (Equiv.Perm Y) = 2 := by
  have hle : Group.rank (Equiv.Perm Y) ≤ 2 := Group.rank_perm_le_two
  let n : ℕ := Nat.card Y
  have hn : 3 ≤ n := hY
  have heq : Group.rank (Equiv.Perm Y) = Group.rank (Equiv.Perm (Fin n)) :=
    Group.rank_congr (Equiv.permCongrHom (Finite.equivFin Y))
  suffices 2 ≤ Group.rank (Equiv.Perm (Fin n)) by omega
  by_contra hlt
  obtain ⟨S, hScard, hSgen⟩ := Group.rank_spec (Equiv.Perm (Fin n))
  have hScard_le : S.card ≤ 1 := by omega
  let σ₁ : Equiv.Perm (Fin n) := Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩
  let σ₂ : Equiv.Perm (Fin n) := Equiv.swap ⟨1, by omega⟩ ⟨2, by omega⟩
  have hne_comm : σ₁ * σ₂ ≠ σ₂ * σ₁ := by
    intro hcomm
    have h0 := congrArg (fun τ : Equiv.Perm (Fin n) ↦ (τ ⟨0, by omega⟩).val) hcomm
    have hlhs : ((σ₁ * σ₂) ⟨0, by omega⟩).val = 1 := by
      have h20 : σ₂ ⟨0, by omega⟩ = ⟨0, by omega⟩ :=
        Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_val_ne (by simp)) (Fin.ne_of_val_ne (by simp))
      simp [σ₁, h20]
    have hrhs : ((σ₂ * σ₁) ⟨0, by omega⟩).val = 2 := by
      have h10 : σ₁ ⟨0, by omega⟩ = ⟨1, by omega⟩ := Equiv.swap_apply_left _ _
      simp [σ₂, h10]
    omega
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hScard_le with h0 | h1
  · rw [Finset.card_eq_zero] at h0
    subst h0
    have hsub : Subsingleton (Equiv.Perm (Fin n)) := by
      simpa [subsingleton_iff_bot_eq_top] using hSgen
    exact hne_comm (Subsingleton.elim _ _)
  · obtain ⟨g, rfl⟩ := Finset.card_eq_one.mp h1
    rw [Finset.coe_singleton, ← Subgroup.zpowers_eq_closure] at hSgen
    have h1_mem : σ₁ ∈ Subgroup.zpowers g := by rw [hSgen]; trivial
    have h2_mem : σ₂ ∈ Subgroup.zpowers g := by rw [hSgen]; trivial
    obtain ⟨k₁, hk₁⟩ := Subgroup.mem_zpowers_iff.mp h1_mem
    obtain ⟨k₂, hk₂⟩ := Subgroup.mem_zpowers_iff.mp h2_mem
    exact hne_comm (by rw [← hk₁, ← hk₂, ← zpow_add, ← zpow_add, add_comm])

end SymmetricGroupRank

namespace Semigroup

section FullTransformationMonoid

/-- The elementary singular collapse transformation in `(Function.End Y)ᵐᵒᵖ` sending `a` to `b` and
fixing every element `y ≠ a`. -/
noncomputable def collapseEnd {Y : Type*} (a b : Y) : (Function.End Y)ᵐᵒᵖ :=
  MulOpposite.op (fun y ↦ @ite Y (y = a) (Classical.propDecidable (y = a)) b y)

/-- Definitional unfolding of `Semigroup.collapseEnd`. -/
lemma collapseEnd_def {Y : Type*} (a b : Y) :
    collapseEnd a b =
      MulOpposite.op (fun y ↦ @ite Y (y = a) (Classical.propDecidable (y = a)) b y) := rfl

@[simp, grind =]
theorem collapseEnd_unop_self {Y : Type*} (a b : Y) :
    (collapseEnd a b).unop a = b := by
  change @ite Y (a = a) (Classical.propDecidable (a = a)) b a = b
  simp

@[simp, grind =]
theorem collapseEnd_unop_of_ne {Y : Type*} {y a b : Y} (h : y ≠ a) :
    (collapseEnd a b).unop y = y := by
  change @ite Y (y = a) (Classical.propDecidable (y = a)) b y = y
  simp [h]

/-- For distinct elements `a ≠ b`, the elementary collapse `Semigroup.collapseEnd a b` is not a
unit in `(Function.End Y)ᵐᵒᵖ`. -/
theorem not_isUnit_collapseEnd {Y : Type*} {a b : Y} (hab : a ≠ b) :
    ¬ IsUnit (collapseEnd a b) := by
  rintro ⟨u, hu⟩
  have hinv_a : (↑u⁻¹ : (Function.End Y)ᵐᵒᵖ).unop ((u : (Function.End Y)ᵐᵒᵖ).unop a) = a :=
    congrArg (fun γ : (Function.End Y)ᵐᵒᵖ ↦ γ.unop a) u.val_inv
  have hinv_b : (↑u⁻¹ : (Function.End Y)ᵐᵒᵖ).unop ((u : (Function.End Y)ᵐᵒᵖ).unop b) = b :=
    congrArg (fun γ : (Function.End Y)ᵐᵒᵖ ↦ γ.unop b) u.val_inv
  rw [hu, collapseEnd_unop_self] at hinv_a
  rw [hu, collapseEnd_unop_of_ne hab.symm] at hinv_b
  exact hab (hinv_a.symm.trans hinv_b)

private lemma op_perm_mem_isUnit_submonoid {Y : Type*} (σ : Equiv.Perm Y) :
    MulOpposite.op (α := Function.End Y) ⇑σ ∈ IsUnit.submonoid (Function.End Y)ᵐᵒᵖ :=
  ⟨{ val := MulOpposite.op (α := Function.End Y) ⇑σ
     inv := MulOpposite.op (α := Function.End Y) ⇑σ.symm
     val_inv := MulOpposite.unop_injective (funext σ.symm_apply_apply)
     inv_val := MulOpposite.unop_injective (funext σ.apply_symm_apply) }, rfl⟩

private lemma collapseEnd_mem_closure_of_ne {Y : Type*} {a b : Y} (hab : a ≠ b) (x z : Y) :
    collapseEnd x z ∈
      Submonoid.closure
        ((IsUnit.submonoid (Function.End Y)ᵐᵒᵖ : Set (Function.End Y)ᵐᵒᵖ) ∪
          {collapseEnd a b}) := by
  classical
  by_cases hxz : x = z
  · rw [hxz]
    have h1 : collapseEnd z z = 1 := by
      refine MulOpposite.unop_injective (funext fun y ↦ ?_)
      by_cases hy : y = z
      · rw [hy]; exact collapseEnd_unop_self z z
      · exact collapseEnd_unop_of_ne hy
    rw [h1]
    exact Submonoid.one_mem _
  · let σ₁ : Equiv.Perm Y := Equiv.swap x a
    let σ₂ : Equiv.Perm Y := Equiv.swap (σ₁ z) b
    let σ : Equiv.Perm Y := σ₁.trans σ₂
    have hσ₁x : σ₁ x = a := Equiv.swap_apply_left x a
    have hσ₁z_ne : σ₁ z ≠ a := fun h ↦ hxz (σ₁.injective (hσ₁x.trans h.symm))
    have hσ₂a : σ₂ a = a := Equiv.swap_apply_of_ne_of_ne hσ₁z_ne.symm hab
    have hσx : σ x = a := by simp [σ, hσ₁x, hσ₂a]
    have hσz : σ z = b := by simp [σ, σ₂]
    have hconj :
        collapseEnd x z =
          MulOpposite.op (α := Function.End Y) ⇑σ * collapseEnd a b *
            MulOpposite.op (α := Function.End Y) ⇑σ.symm := by
      refine MulOpposite.unop_injective (funext fun y ↦ ?_)
      change _ = σ.symm ((collapseEnd a b).unop (σ y))
      by_cases hy : y = x
      · rw [hy, collapseEnd_unop_self, hσx, collapseEnd_unop_self, ← hσz, σ.symm_apply_apply]
      · have hσy : σ y ≠ a := fun h ↦ hy (σ.injective (h.trans hσx.symm))
        rw [collapseEnd_unop_of_ne hy, collapseEnd_unop_of_ne hσy, σ.symm_apply_apply]
    rw [hconj]
    refine Submonoid.mul_mem _ (Submonoid.mul_mem _ ?_ ?_) ?_
    · exact Submonoid.subset_closure (Or.inl (op_perm_mem_isUnit_submonoid σ))
    · exact Submonoid.subset_closure (Or.inr rfl)
    · exact Submonoid.subset_closure (Or.inl (op_perm_mem_isUnit_submonoid σ.symm))

/-- Howie's theorem for finite full transformation monoids: for any finite type `Y` and distinct
elements `a ≠ b` in `Y`, `(Function.End Y)ᵐᵒᵖ` is generated by its group of units together with the
single elementary collapse `Semigroup.collapseEnd a b`. -/
theorem closure_isUnit_union_collapseEnd_eq_top {Y : Type*} [Finite Y] {a b : Y} (hab : a ≠ b) :
    Submonoid.closure
      ((IsUnit.submonoid (Function.End Y)ᵐᵒᵖ : Set (Function.End Y)ᵐᵒᵖ) ∪
        {collapseEnd a b}) = ⊤ := by
  classical
  cases nonempty_fintype Y
  let C : Submonoid (Function.End Y)ᵐᵒᵖ :=
    Submonoid.closure
      ((IsUnit.submonoid (Function.End Y)ᵐᵒᵖ : Set (Function.End Y)ᵐᵒᵖ) ∪ {collapseEnd a b})
  suffices ∀ k : ℕ, ∀ f : Y → Y, Fintype.card Y - (Finset.univ.image f).card = k →
      MulOpposite.op (α := Function.End Y) f ∈ C by
    rw [eq_top_iff]
    intro t _
    exact this _ t.unop rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro f hk
    have hcard_le : (Finset.univ.image f).card ≤ Fintype.card Y :=
      (Finset.card_le_card (Finset.subset_univ _)).trans_eq Finset.card_univ
    by_cases hfull : (Finset.univ.image f).card = Fintype.card Y
    · have himg : Finset.univ.image f = Finset.univ :=
        Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simp [hfull])
      have hsurj : Function.Surjective f := fun y ↦ by
        obtain ⟨x, _, hx⟩ := Finset.mem_image.mp (himg ▸ Finset.mem_univ y)
        exact ⟨x, hx⟩
      let σ : Equiv.Perm Y := Equiv.ofBijective f (Finite.surjective_iff_bijective.mp hsurj)
      exact Submonoid.subset_closure (Or.inl (op_perm_mem_isUnit_submonoid σ))
    · have hlt : (Finset.univ.image f).card < Fintype.card Y := lt_of_le_of_ne hcard_le hfull
      have hnot_inj : ¬ Function.Injective f := fun hinj ↦ by
        have hc := Finset.card_image_of_injective Finset.univ hinj
        simp only [Finset.card_univ] at hc
        exact hfull hc
      obtain ⟨x₁, x₂, hfx, hxne⟩ : ∃ x₁ x₂ : Y, f x₁ = f x₂ ∧ x₁ ≠ x₂ := by
        simpa [Function.Injective] using hnot_inj
      have hnot_univ : Finset.univ.image f ≠ Finset.univ := fun heq ↦ by
        have hc := congrArg Finset.card heq
        simp only [Finset.card_univ] at hc
        exact hfull hc
      obtain ⟨c, hc_not_mem⟩ : ∃ c : Y, c ∉ Finset.univ.image f := by
        by_contra! hall
        exact hnot_univ (Finset.eq_univ_iff_forall.mpr hall)
      let g : Y → Y := fun y ↦ if y = x₁ then c else f y
      have hsub : insert c (Finset.univ.image f) ⊆ Finset.univ.image g := by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hzf
        · exact Finset.mem_image.mpr ⟨x₁, Finset.mem_univ x₁, by simp [g]⟩
        · obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hzf
          by_cases hy : y = x₁
          · rw [hy]
            exact Finset.mem_image.mpr ⟨x₂, Finset.mem_univ x₂, by simp [g, hxne.symm, hfx]⟩
          · exact Finset.mem_image.mpr ⟨y, Finset.mem_univ y, by simp [g, hy]⟩
      have hg_card_gt : (Finset.univ.image f).card < (Finset.univ.image g).card := by
        have hins := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem hc_not_mem] at hins
        omega
      have hg_card_le : (Finset.univ.image g).card ≤ Fintype.card Y :=
        (Finset.card_le_card (Finset.subset_univ _)).trans (by simp)
      have hfg :
          MulOpposite.op (α := Function.End Y) f =
            MulOpposite.op (α := Function.End Y) g * collapseEnd c (f x₁) := by
        refine MulOpposite.unop_injective (funext fun y ↦ ?_)
        change f y = (collapseEnd c (f x₁)).unop (g y)
        by_cases hy : y = x₁
        · rw [hy]
          simp [g]
        · have hgy : g y = f y := ite_eq_right hy
          have hfy_ne : f y ≠ c := fun h ↦
            hc_not_mem (Finset.mem_image.mpr ⟨y, Finset.mem_univ y, h⟩)
          rw [hgy, collapseEnd_unop_of_ne hfy_ne]
      rw [hfg]
      refine C.mul_mem (ih (Fintype.card Y - (Finset.univ.image g).card) (by omega) g rfl) ?_
      exact collapseEnd_mem_closure_of_ne hab c (f x₁)

/-- For any finite nontrivial type `Y`, the relative rank of `(Function.End Y)ᵐᵒᵖ` modulo its group
of units is `1`. -/
theorem relRank_endOp_isUnit_eq_one {Y : Type*} [Finite Y] [Nontrivial Y] :
    Monoid.relRank (Function.End Y)ᵐᵒᵖ
      (IsUnit.submonoid (Function.End Y)ᵐᵒᵖ : Set (Function.End Y)ᵐᵒᵖ) = 1 := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne Y
  refine Monoid.relRank_eq_one_of_closure_insert (a := collapseEnd a b) ?_ ?_
  · intro htop
    rw [(IsUnit.submonoid (Function.End Y)ᵐᵒᵖ).closure_eq] at htop
    have hmem : collapseEnd a b ∈ IsUnit.submonoid (Function.End Y)ᵐᵒᵖ := by
      rw [htop]; trivial
    exact not_isUnit_collapseEnd hab hmem
  · rw [Set.insert_eq, Set.union_comm]
    exact closure_isUnit_union_collapseEnd_eq_top hab

/-- For any finite type `Y` with `3 ≤ Nat.card Y`, the opposite full transformation monoid
`(Function.End Y)ᵐᵒᵖ` has rank `3`. -/
theorem rank_endOp_eq_three {Y : Type*} [Finite Y] (hY : 3 ≤ Nat.card Y) :
    Monoid.rank (Function.End Y)ᵐᵒᵖ = 3 := by
  have : Nontrivial Y := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  let eUnits : ((Function.End Y)ᵐᵒᵖ)ˣ ≃* Equiv.Perm Y :=
    Units.opEquiv.trans
      ((MulEquiv.inv' (Function.End Y)ˣ).symm.trans Equiv.Perm.equivUnitsEnd.symm)
  rw [Monoid.rank_eq_relRank_isUnit_add_group_rank_units, relRank_endOp_isUnit_eq_one,
    Group.rank_congr eUnits, Group.rank_perm_eq_two hY]

/-- For any finite type `Y` with `3 ≤ Nat.card Y`, the full transformation monoid `Function.End Y`
has rank `3`. -/
theorem rank_end_eq_three {Y : Type*} [Finite Y] (hY : 3 ≤ Nat.card Y) :
    Monoid.rank (Function.End Y) = 3 := by
  rw [← Monoid.rank_mulOpposite, rank_endOp_eq_three hY]

end FullTransformationMonoid

end Semigroup

end Papers.arxiv_0807_1214

end
