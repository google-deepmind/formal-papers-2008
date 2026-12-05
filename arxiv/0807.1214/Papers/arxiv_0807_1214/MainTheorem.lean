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

public import Papers.arxiv_0807_1214.PermWreathRank
public import Papers.arxiv_0807_1214.RelativeRank

/-!
# The Rank of the Endomorphism Monoid of a Partition (`arXiv:0807.1214v1`)

This module formalizes under standard Lean axioms the main rank theorems for partition
transformation monoids, their equivalence-relation (`Setoid`), bundled partition
(`Setoid.Partitions`), and wreath-product counterparts, the four-generator wreath-product generation
bound, sharpness on trivial uniform partitions for $|X| \ge 3$, and concrete non-degenerate
witnesses on $\mathrm{Fin}\ 3 \times \mathrm{Fin}\ 2$ and $\mathrm{Fin}\ 6$, following João Araújo
and Csaba Schneider, *"The Rank of the Endomorphism Monoid of a Partition"*, `arXiv:0807.1214v1`.

For a finite set $X$ with $|X| \ge 3$ and a non-trivial uniform partition $\mathcal{P}$ of $X$,
combining the finite-monoid unit-rank decomposition
$\mathrm{rank}(S) = \mathrm{rank}(S : G) + \mathrm{rank}(G)$ with the relative-rank identities
$\mathrm{rank}(\mathrm{T}(X, \mathcal{P}) : \mathrm{S}(X, \mathcal{P})) = 2$ and
$\mathrm{rank}(\Sigma(X, \mathcal{P}) : \mathrm{S}(X, \mathcal{P})) =
\mathrm{rank}(\Gamma(X, \mathcal{P}) : \mathrm{S}(X, \mathcal{P})) = 1$ and the symmetric
wreath-product rank theorem $\mathrm{rank}(\mathrm{S}(X, \mathcal{P})) = 2$ yields
$\mathrm{rank}\,\mathrm{T}(X, \mathcal{P}) = 4$ and
$\mathrm{rank}\,\Sigma(X, \mathcal{P}) = \mathrm{rank}\,\Gamma(X, \mathcal{P}) = 3$.

## Main declarations

- **Main partition monoid rank theorems (`Semigroup`)**:
  `Semigroup.rank_partitionEndMonoid_eq_four`,
  `Semigroup.rank_partitionSigmaMonoid_eq_three`,
  `Semigroup.rank_partitionGammaMonoid_eq_three`,
  `Semigroup.rank_partitionMonoids_main`,
  `Semigroup.rank_partitionEndMonoid_eq_four_of_not_isTrivialPartition`,
  `Semigroup.rank_partitionSigmaMonoid_eq_three_of_not_isTrivialPartition`,
  `Semigroup.rank_partitionGammaMonoid_eq_three_of_not_isTrivialPartition`.
- **Equivalence-relation, bundled partition, and wreath-product rank forms (`Semigroup`)**:
  `Semigroup.rank_equivPreserving_eq_four`,
  `Semigroup.rank_doubleEquivPreserving_eq_three`,
  `Semigroup.rank_partitionEndMonoid_toSet_eq_four`,
  `Semigroup.rank_partitionSigmaMonoid_toSet_eq_three`,
  `Semigroup.rank_partitionGammaMonoid_toSet_eq_three`,
  `Semigroup.rank_wreathSubmonoid_top_top_eq_four`,
  `Semigroup.rank_wreathSubmonoid_top_sym_eq_three`,
  `Semigroup.rank_wreathSubmonoid_sym_top_eq_three`.
- **Single-coordinate wreath generation and four-generator bound
  (`WreathProduct`, `Semigroup.TransWreath`)**:
  `WreathProduct.singleInlHom`,
  `WreathProduct.closure_single_union_inr_eq_top`,
  `WreathProduct.rank_perm_le_four`,
  `Semigroup.TransWreath.closure_singleBaseHom_union_topHom_eq_top`.
- **Sharpness on trivial uniform partitions (`Semigroup`)**:
  `Semigroup.partitionSigmaMonoid_singleton_univ`,
  `Semigroup.partitionGammaMonoid_range_singleton`,
  `Semigroup.rank_partitionEndMonoid_singleton_univ_eq_three`,
  `Semigroup.rank_partitionSigmaMonoid_singleton_univ_eq_three`,
  `Semigroup.rank_partitionGammaMonoid_singleton_univ_eq_two`,
  `Semigroup.rank_partitionEndMonoid_range_singleton_eq_three`,
  `Semigroup.rank_partitionSigmaMonoid_range_singleton_eq_two`,
  `Semigroup.rank_partitionGammaMonoid_range_singleton_eq_three`.
- **Concrete non-degenerate witnesses (`Setoid`, `Semigroup`)**:
  `Semigroup.witness_prod_fin3_fin2`,
  `Setoid.fin6TwoThreePartition`,
  `Setoid.fin6TwoThreePartition_eq_pair`,
  `Setoid.isUniformPartition_fin6TwoThreePartition`,
  `Setoid.not_isTrivialPartition_fin6TwoThreePartition`,
  `Semigroup.witness_fin6_two_three`.

## Source correspondence

- `main.tex` (`arXiv:0807.1214v1`):
  - Section 1, Theorem 1.1 (lines 168–176) and Section 4 proof (lines 891–905):
    `Semigroup.rank_partitionEndMonoid_eq_four`,
    `Semigroup.rank_partitionSigmaMonoid_eq_three`,
    `Semigroup.rank_partitionGammaMonoid_eq_three`,
    `Semigroup.rank_partitionMonoids_main`,
    `Semigroup.rank_partitionEndMonoid_eq_four_of_not_isTrivialPartition`,
    `Semigroup.rank_partitionSigmaMonoid_eq_three_of_not_isTrivialPartition`,
    `Semigroup.rank_partitionGammaMonoid_eq_three_of_not_isTrivialPartition`,
    `Semigroup.rank_equivPreserving_eq_four`,
    `Semigroup.rank_doubleEquivPreserving_eq_three`,
    `Semigroup.rank_wreathSubmonoid_top_top_eq_four`,
    `Semigroup.rank_wreathSubmonoid_top_sym_eq_three`,
    `Semigroup.rank_wreathSubmonoid_sym_top_eq_three`.
  - Section 4, four-generator wreath-product remark (lines 548–561):
    `WreathProduct.singleInlHom`,
    `WreathProduct.closure_single_union_inr_eq_top`,
    `WreathProduct.rank_perm_le_four`,
    `Semigroup.TransWreath.closure_singleBaseHom_union_topHom_eq_top`.

## Formalization notes

- **Typographical note on $\Gamma(X, \mathcal{P})$ (Section 1, lines 161–163)**: the displayed
  definition prints "$P_i f \cap P_j \neq \emptyset$ or $P_i f = P_j$" in place of the disjointness
  condition "$P_i f \cap P_j = \emptyset$ or $P_i f = P_j$" used in Lemma 2.1(iii)
  ($\Gamma(X, \mathcal{P}) = \mathrm{S}(Y) \wr \mathrm{T}(Z)$). Both non-degenerate witnesses
  `Semigroup.witness_prod_fin3_fin2` and `Semigroup.witness_fin6_two_three` verify jointly that
  `Semigroup.partitionGammaMonoid` has rank $3$ while the literal printed subset
  `Semigroup.partitionGammaLiteralSet` is empty.
- **Non-triviality hypothesis on trivial uniform partitions**: `Semigroup.rank_partitionEndMonoid_*`
  and its companions establish the exact rank drops (`3, 3, 2` on `{Set.univ}` and `3, 2, 3` on
  `Set.range Set.singleton`) whenever $|X| \ge 3$, confirming that `¬ Setoid.IsTrivialPartition P`
  in Theorem 1.1 (and implicitly in Lemma 3.2) cannot be omitted.
-/

public section

namespace Papers.arxiv_0807_1214

/-! ### 1. Main Rank Theorems for Partition Transformation Monoids -/

namespace Semigroup

open _root_.Semigroup

section MainRankTheorems

private def comapSubtypeMulEquiv {A : Type*} [Monoid A] {G M : Submonoid A} (h : G ≤ M) :
    G.comap M.subtype ≃* G where
  toFun x := ⟨x.1.1, x.2⟩
  invFun y := ⟨⟨y.1, h y.2⟩, y.2⟩
  left_inv _ := Subtype.ext (Subtype.ext rfl)
  right_inv _ := Subtype.ext rfl
  map_mul' _ _ := Subtype.ext rfl

private lemma three_le_card_of_not_isTrivialPartition {X : Type*} [Finite X] {P : Set (Set X)}
    (hP : Setoid.IsUniformPartition P) (hnt : ¬ Setoid.IsTrivialPartition P) :
    3 ≤ Nat.card X := by
  obtain ⟨n, m, -, hn, hm, -, -, hcard, -⟩ := hP.exists_prod_equiv_of_not_isTrivialPartition hnt
  have hfour : 4 ≤ n * m := Nat.mul_le_mul hn hm
  omega

/-- For any finite type $X$ with $3 \le |X|$ and any non-trivial uniform partition $\mathcal{P}$ of
$X$, the partition endomorphism monoid $\mathrm{T}(X, \mathcal{P})$ has monoid rank $4$. -/
theorem rank_partitionEndMonoid_eq_four {X : Type*} [Finite X] (hX : 3 ≤ Nat.card X)
    {P : Set (Set X)} (hP : Setoid.IsUniformPartition P) (hnt : ¬ Setoid.IsTrivialPartition P) :
    Monoid.rank (partitionEndMonoid P) = 4 := by
  rw [Monoid.rank_eq_relRank_isUnit_add_group_rank_units,
    relRank_partitionEndMonoid_isUnit_eq_two hP hnt,
    rank_units_partitionEndMonoid_eq_two hX hP]

/-- For any finite type $X$ with $3 \le |X|$ and any non-trivial uniform partition $\mathcal{P}$ of
$X$, the double-direction partition-preserving monoid $\Sigma(X, \mathcal{P})$ has monoid rank $3$.
-/
theorem rank_partitionSigmaMonoid_eq_three {X : Type*} [Finite X] (hX : 3 ≤ Nat.card X)
    {P : Set (Set X)} (hP : Setoid.IsUniformPartition P) (hnt : ¬ Setoid.IsTrivialPartition P) :
    Monoid.rank (partitionSigmaMonoid P) = 3 := by
  let eU : IsUnit.submonoid (partitionSigmaMonoid P) ≃* partitionSymSubmonoid P :=
    (MulEquiv.submonoidCongr (isUnit_submonoid_partitionSigmaMonoid_eq hP.isPartition)).trans
      (comapSubtypeMulEquiv (partitionSymSubmonoid_le_partitionSigmaMonoid hP.isPartition))
  rw [Monoid.rank_eq_relRank_isUnit_add_rank_isUnitSubmonoid,
    relRank_partitionSigmaMonoid_isUnit_eq_one hP hnt,
    Monoid.rank_congr eU, rank_partitionSymSubmonoid_eq_two hX hP]

/-- For any finite type $X$ with $3 \le |X|$ and any non-trivial uniform partition $\mathcal{P}$ of
$X$, the block-surjective partition monoid $\Gamma(X, \mathcal{P})$ has monoid rank $3$. -/
theorem rank_partitionGammaMonoid_eq_three {X : Type*} [Finite X] (hX : 3 ≤ Nat.card X)
    {P : Set (Set X)} (hP : Setoid.IsUniformPartition P) (hnt : ¬ Setoid.IsTrivialPartition P) :
    Monoid.rank (partitionGammaMonoid P) = 3 := by
  let eU : IsUnit.submonoid (partitionGammaMonoid P) ≃* partitionSymSubmonoid P :=
    (MulEquiv.submonoidCongr (isUnit_submonoid_partitionGammaMonoid_eq hP.isPartition)).trans
      (comapSubtypeMulEquiv (partitionSymSubmonoid_le_partitionGammaMonoid hP.isPartition))
  rw [Monoid.rank_eq_relRank_isUnit_add_rank_isUnitSubmonoid,
    relRank_partitionGammaMonoid_isUnit_eq_one hP hnt,
    Monoid.rank_congr eU, rank_partitionSymSubmonoid_eq_two hX hP]

/-- Combined rank theorem for a non-trivial uniform partition $\mathcal{P}$ of a finite type $X$
with $3 \le |X|$: $\mathrm{rank}\,\mathrm{T}(X, \mathcal{P}) = 4$,
$\mathrm{rank}\,\Sigma(X, \mathcal{P}) = 3$, and $\mathrm{rank}\,\Gamma(X, \mathcal{P}) = 3$. -/
theorem rank_partitionMonoids_main {X : Type*} [Finite X] (hX : 3 ≤ Nat.card X)
    {P : Set (Set X)} (hP : Setoid.IsUniformPartition P) (hnt : ¬ Setoid.IsTrivialPartition P) :
    Monoid.rank (partitionEndMonoid P) = 4 ∧
      Monoid.rank (partitionSigmaMonoid P) = 3 ∧
      Monoid.rank (partitionGammaMonoid P) = 3 :=
  ⟨rank_partitionEndMonoid_eq_four hX hP hnt,
    rank_partitionSigmaMonoid_eq_three hX hP hnt,
    rank_partitionGammaMonoid_eq_three hX hP hnt⟩

/-- For any non-trivial uniform partition $\mathcal{P}$ of a finite type $X$ (which automatically
satisfies $4 \le |X|$), $\mathrm{rank}\,\mathrm{T}(X, \mathcal{P}) = 4$. -/
theorem rank_partitionEndMonoid_eq_four_of_not_isTrivialPartition {X : Type*} [Finite X]
    {P : Set (Set X)} (hP : Setoid.IsUniformPartition P) (hnt : ¬ Setoid.IsTrivialPartition P) :
    Monoid.rank (partitionEndMonoid P) = 4 :=
  rank_partitionEndMonoid_eq_four (three_le_card_of_not_isTrivialPartition hP hnt) hP hnt

/-- For any non-trivial uniform partition $\mathcal{P}$ of a finite type $X$ (which automatically
satisfies $4 \le |X|$), $\mathrm{rank}\,\Sigma(X, \mathcal{P}) = 3$. -/
theorem rank_partitionSigmaMonoid_eq_three_of_not_isTrivialPartition {X : Type*} [Finite X]
    {P : Set (Set X)} (hP : Setoid.IsUniformPartition P) (hnt : ¬ Setoid.IsTrivialPartition P) :
    Monoid.rank (partitionSigmaMonoid P) = 3 :=
  rank_partitionSigmaMonoid_eq_three (three_le_card_of_not_isTrivialPartition hP hnt) hP hnt

/-- For any non-trivial uniform partition $\mathcal{P}$ of a finite type $X$ (which automatically
satisfies $4 \le |X|$), $\mathrm{rank}\,\Gamma(X, \mathcal{P}) = 3$. -/
theorem rank_partitionGammaMonoid_eq_three_of_not_isTrivialPartition {X : Type*} [Finite X]
    {P : Set (Set X)} (hP : Setoid.IsUniformPartition P) (hnt : ¬ Setoid.IsTrivialPartition P) :
    Monoid.rank (partitionGammaMonoid P) = 3 :=
  rank_partitionGammaMonoid_eq_three (three_le_card_of_not_isTrivialPartition hP hnt) hP hnt

end MainRankTheorems

/-! ### 2. Equivalence-Relation, Bundled Partition, and Wreath-Product Rank Forms -/

section SetoidAndWreathRankForms

private lemma not_isTrivialPartition_classes_of_ne_bot_of_ne_top {X : Type*} [Nonempty X]
    {E : Setoid X} (hbot : E ≠ ⊥) (htop : E ≠ ⊤) :
    ¬ Setoid.IsTrivialPartition E.classes := by
  have hP : Setoid.IsPartition E.classes := Setoid.isPartition_classes E
  have hmk : Setoid.mkClasses E.classes hP.2 = E := Setoid.mkClasses_classes E
  rw [Setoid.isTrivialPartition_iff_mkClasses_eq_top_or_bot hP, hmk]
  exact not_or.mpr ⟨htop, hbot⟩

/-- For any finite type $X$ with $3 \le |X|$ and any uniform equivalence relation $E$ on $X$ with
$E \neq \bot$ and $E \neq \top$, the equivalence-preserving transformation monoid $T_E(X)$
(`Semigroup.equivPreserving E`) has monoid rank $4$. -/
theorem rank_equivPreserving_eq_four {X : Type*} [Finite X] (hX : 3 ≤ Nat.card X)
    {E : Setoid X} (hE : E.IsUniform) (hbot : E ≠ ⊥) (htop : E ≠ ⊤) :
    Monoid.rank (equivPreserving E) = 4 := by
  have : Nonempty X := (Nat.card_pos_iff.mp (by omega : 0 < Nat.card X)).1
  have hP : Setoid.IsUniformPartition E.classes := Setoid.isUniformPartition_classes_iff.mpr hE
  have hnt : ¬ Setoid.IsTrivialPartition E.classes :=
    not_isTrivialPartition_classes_of_ne_bot_of_ne_top hbot htop
  have hmk : Setoid.mkClasses E.classes hP.isPartition.2 = E := Setoid.mkClasses_classes E
  have heq : partitionEndMonoid E.classes = equivPreserving E := by
    rw [partitionEndMonoid_eq_equivPreserving hP.isPartition, hmk]
  rw [← Monoid.rank_congr (MulEquiv.submonoidCongr heq)]
  exact rank_partitionEndMonoid_eq_four hX hP hnt

/-- For any finite type $X$ with $3 \le |X|$ and any uniform equivalence relation $E$ on $X$ with
$E \neq \bot$ and $E \neq \top$, the double-direction equivalence-preserving monoid $T_{E^*}(X)$
(`Semigroup.doubleEquivPreserving E`) has monoid rank $3$. -/
theorem rank_doubleEquivPreserving_eq_three {X : Type*} [Finite X] (hX : 3 ≤ Nat.card X)
    {E : Setoid X} (hE : E.IsUniform) (hbot : E ≠ ⊥) (htop : E ≠ ⊤) :
    Monoid.rank (doubleEquivPreserving E) = 3 := by
  have : Nonempty X := (Nat.card_pos_iff.mp (by omega : 0 < Nat.card X)).1
  have hP : Setoid.IsUniformPartition E.classes := Setoid.isUniformPartition_classes_iff.mpr hE
  have hnt : ¬ Setoid.IsTrivialPartition E.classes :=
    not_isTrivialPartition_classes_of_ne_bot_of_ne_top hbot htop
  have hmk : Setoid.mkClasses E.classes hP.isPartition.2 = E := Setoid.mkClasses_classes E
  rw [← hmk, ← Monoid.rank_congr (partitionSigmaMonoidMulEquivDoubleEquivPreserving hP.isPartition)]
  exact rank_partitionSigmaMonoid_eq_three hX hP hnt

private lemma not_isTrivialPartition_toSet_of_ne_bot_of_ne_top {X : Type*} [Nonempty X]
    {p : Setoid.Partitions X} (hbot : p ≠ ⊥) (htop : p ≠ ⊤) :
    ¬ Setoid.IsTrivialPartition p.toSet := by
  rw [Setoid.isTrivialPartition_iff_mkClasses_eq_top_or_bot p.isPartition]
  have hiso : (Setoid.Partition.orderIso X).symm p = Setoid.mkClasses p.toSet p.isPartition.2 := rfl
  rw [← hiso]
  refine not_or.mpr ⟨fun h ↦ htop ?_, fun h ↦ hbot ?_⟩
  · exact (Setoid.Partition.orderIso X).symm.injective (h.trans (OrderIso.map_top _).symm)
  · exact (Setoid.Partition.orderIso X).symm.injective (h.trans (OrderIso.map_bot _).symm)

/-- Bundled `Setoid.Partitions` form of the endomorphism monoid rank theorem: for $3 \le |X|$ and
$p : \mathrm{Setoid.Partitions}\ X$ uniform with $p \neq \bot$ and $p \neq \top$,
$\mathrm{rank}\,\mathrm{T}(X, p.\mathrm{toSet}) = 4$. -/
theorem rank_partitionEndMonoid_toSet_eq_four {X : Type*} [Finite X] (hX : 3 ≤ Nat.card X)
    {p : Setoid.Partitions X} (hP : Setoid.IsUniformPartition p.toSet)
    (hbot : p ≠ ⊥) (htop : p ≠ ⊤) :
    Monoid.rank (partitionEndMonoid p.toSet) = 4 := by
  have : Nonempty X := (Nat.card_pos_iff.mp (by omega : 0 < Nat.card X)).1
  exact rank_partitionEndMonoid_eq_four hX hP
    (not_isTrivialPartition_toSet_of_ne_bot_of_ne_top hbot htop)

/-- Bundled `Setoid.Partitions` form of the $\Sigma$-monoid rank theorem: for $3 \le |X|$ and
$p : \mathrm{Setoid.Partitions}\ X$ uniform with $p \neq \bot$ and $p \neq \top$,
$\mathrm{rank}\,\Sigma(X, p.\mathrm{toSet}) = 3$. -/
theorem rank_partitionSigmaMonoid_toSet_eq_three {X : Type*} [Finite X] (hX : 3 ≤ Nat.card X)
    {p : Setoid.Partitions X} (hP : Setoid.IsUniformPartition p.toSet)
    (hbot : p ≠ ⊥) (htop : p ≠ ⊤) :
    Monoid.rank (partitionSigmaMonoid p.toSet) = 3 := by
  have : Nonempty X := (Nat.card_pos_iff.mp (by omega : 0 < Nat.card X)).1
  exact rank_partitionSigmaMonoid_eq_three hX hP
    (not_isTrivialPartition_toSet_of_ne_bot_of_ne_top hbot htop)

/-- Bundled `Setoid.Partitions` form of the $\Gamma$-monoid rank theorem: for $3 \le |X|$ and
$p : \mathrm{Setoid.Partitions}\ X$ uniform with $p \neq \bot$ and $p \neq \top$,
$\mathrm{rank}\,\Gamma(X, p.\mathrm{toSet}) = 3$. -/
theorem rank_partitionGammaMonoid_toSet_eq_three {X : Type*} [Finite X] (hX : 3 ≤ Nat.card X)
    {p : Setoid.Partitions X} (hP : Setoid.IsUniformPartition p.toSet)
    (hbot : p ≠ ⊥) (htop : p ≠ ⊤) :
    Monoid.rank (partitionGammaMonoid p.toSet) = 3 := by
  have : Nonempty X := (Nat.card_pos_iff.mp (by omega : 0 < Nat.card X)).1
  exact rank_partitionGammaMonoid_eq_three hX hP
    (not_isTrivialPartition_toSet_of_ne_bot_of_ne_top hbot htop)

private lemma not_isTrivialPartition_prodSnd_fin {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) :
    ¬ Setoid.IsTrivialPartition (Setoid.prodSndPartition (Fin n) (Fin m)) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  rw [Setoid.isTrivialPartition_iff_ncard
      Setoid.isUniformPartition_prodSndPartition.isPartition,
    Setoid.ncard_prodSndPartition, Nat.card_prod, Nat.card_fin, Nat.card_fin]
  have hgt : m < n * m := by
    calc
      m = 1 * m := (one_mul m).symm
      _ < n * m := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  omega

/-- Wreath-product monoid rank for $2 \le n$ and $2 \le m$:
$\mathrm{rank}(\mathrm{T}(\mathrm{Fin}\ n) \wr \mathrm{T}(\mathrm{Fin}\ m)) = 4$. -/
theorem rank_wreathSubmonoid_top_top_eq_four {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) :
    Monoid.rank
      (wreathSubmonoid (⊤ : Submonoid (Function.End (Fin n))ᵐᵒᵖ)
        (⊤ : Submonoid (Function.End (Fin m))ᵐᵒᵖ)) = 4 := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  rw [← Monoid.rank_congr (MulEquiv.submonoidCongr partitionEndMonoid_prodSndPartition)]
  exact rank_partitionEndMonoid_eq_four_of_not_isTrivialPartition
    Setoid.isUniformPartition_prodSndPartition (not_isTrivialPartition_prodSnd_fin hn hm)

/-- Wreath-product monoid rank for $2 \le n$ and $2 \le m$:
$\mathrm{rank}(\mathrm{T}(\mathrm{Fin}\ n) \wr \mathrm{S}(\mathrm{Fin}\ m)) = 3$. -/
theorem rank_wreathSubmonoid_top_sym_eq_three {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) :
    Monoid.rank
      (wreathSubmonoid (⊤ : Submonoid (Function.End (Fin n))ᵐᵒᵖ) (symSubmonoid (Fin m))) = 3 := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  rw [← Monoid.rank_congr (MulEquiv.submonoidCongr partitionSigmaMonoid_prodSndPartition)]
  exact rank_partitionSigmaMonoid_eq_three_of_not_isTrivialPartition
    Setoid.isUniformPartition_prodSndPartition (not_isTrivialPartition_prodSnd_fin hn hm)

/-- Wreath-product monoid rank for $2 \le n$ and $2 \le m$:
$\mathrm{rank}(\mathrm{S}(\mathrm{Fin}\ n) \wr \mathrm{T}(\mathrm{Fin}\ m)) = 3$. -/
theorem rank_wreathSubmonoid_sym_top_eq_three {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) :
    Monoid.rank
      (wreathSubmonoid (symSubmonoid (Fin n)) (⊤ : Submonoid (Function.End (Fin m))ᵐᵒᵖ)) = 3 := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  rw [← Monoid.rank_congr (MulEquiv.submonoidCongr partitionGammaMonoid_prodSndPartition)]
  exact rank_partitionGammaMonoid_eq_three_of_not_isTrivialPartition
    Setoid.isUniformPartition_prodSndPartition (not_isTrivialPartition_prodSnd_fin hn hm)

end SetoidAndWreathRankForms

end Semigroup

/-! ### 3. Single-Coordinate Wreath Generation and Four-Generator Bound -/

namespace WreathProduct

section FourGeneratorBound

/-- Embedding of the base group $D$ into the $i_0$-th coordinate subgroup of
`TauCeti.WreathProduct D Z` (without requiring a `DecidableEq Z` parameter). -/
noncomputable def singleInlHom {D Z : Type*} [Group D] (i₀ : Z) :
    D →* TauCeti.WreathProduct D Z where
  toFun d := SemidirectProduct.inl (@Pi.mulSingle Z (fun _ ↦ D) _ (Classical.decEq Z) i₀ d)
  map_one' := by
    classical
    have hdec : Classical.decEq Z = (inferInstance : DecidableEq Z) := Subsingleton.elim _ _
    apply SemidirectProduct.ext
    · funext z
      change @Pi.mulSingle Z (fun _ ↦ D) _ (Classical.decEq Z) i₀ 1 z = 1
      rw [hdec]; simp
    · rfl
  map_mul' d₁ d₂ := by
    classical
    have hdec : Classical.decEq Z = (inferInstance : DecidableEq Z) := Subsingleton.elim _ _
    apply SemidirectProduct.ext
    · funext z
      rw [TauCeti.PermutationWreathProduct.mul_left]
      simp only [SemidirectProduct.left_inl, SemidirectProduct.right_inl, inv_one, one_smul]
      change @Pi.mulSingle Z (fun _ ↦ D) _ (Classical.decEq Z) i₀ (d₁ * d₂) z =
        @Pi.mulSingle Z (fun _ ↦ D) _ (Classical.decEq Z) i₀ d₁ z *
          @Pi.mulSingle Z (fun _ ↦ D) _ (Classical.decEq Z) i₀ d₂ z
      rw [hdec]; by_cases hz : z = i₀ <;> simp [hz]
    · simp

lemma singleInlHom_def {D Z : Type*} [Group D] (i₀ : Z) (d : D) :
    singleInlHom i₀ d =
      SemidirectProduct.inl (@Pi.mulSingle Z (fun _ ↦ D) _ (Classical.decEq Z) i₀ d) := by rfl

/-- Under any `DecidableEq Z`, `singleInlHom i₀ d` agrees with
`SemidirectProduct.inl (Pi.mulSingle i₀ d)`. -/
theorem singleInlHom_eq_inl_mulSingle {D Z : Type*} [Group D] [DecidableEq Z] (i₀ : Z) (d : D) :
    singleInlHom i₀ d = SemidirectProduct.inl (Pi.mulSingle i₀ d) := by
  have hdec : Classical.decEq Z = (inferInstance : DecidableEq Z) := Subsingleton.elim _ _
  apply SemidirectProduct.ext
  · funext z
    change @Pi.mulSingle Z (fun _ ↦ D) _ (Classical.decEq Z) i₀ d z =
      @Pi.mulSingle Z (fun _ ↦ D) _ inferInstance i₀ d z
    rw [hdec]
  · rfl

@[simp, grind =]
theorem singleInlHom_left_self {D Z : Type*} [Group D] (i₀ : Z) (d : D) :
    (singleInlHom i₀ d).left i₀ = d := by
  classical
  rw [singleInlHom_eq_inl_mulSingle]; simp

/-- At any coordinate $z \neq i_0$, the base component `(singleInlHom i₀ d).left z` is $1$. -/
theorem singleInlHom_left_of_ne {D Z : Type*} [Group D] {z i₀ : Z} (h : z ≠ i₀) (d : D) :
    (singleInlHom i₀ d).left z = 1 := by
  classical
  rw [singleInlHom_eq_inl_mulSingle]; simp [h]

@[simp, grind =]
theorem singleInlHom_right {D Z : Type*} [Group D] (i₀ : Z) (d : D) :
    (singleInlHom i₀ d).right = 1 := by rfl

/-- Over a finite index type $Z$, for any $i_0 \in Z$, the single-coordinate base subgroup
`(singleInlHom i₀).range` together with the top symmetric subgroup `SemidirectProduct.inr.range`
generates the entire wreath product `TauCeti.WreathProduct D Z`, because `Equiv.Perm Z` acts
transitively by conjugation on the coordinate subgroups. -/
theorem closure_single_union_inr_eq_top {D Z : Type*} [Group D] [Finite Z] (i₀ : Z) :
    Subgroup.closure
      (((singleInlHom (D := D) i₀).range : Set (TauCeti.WreathProduct D Z)) ∪
        ((SemidirectProduct.inr : Equiv.Perm Z →* TauCeti.WreathProduct D Z).range :
          Set (TauCeti.WreathProduct D Z))) = ⊤ := by
  classical
  let H : Subgroup (TauCeti.WreathProduct D Z) :=
    Subgroup.closure
      (((singleInlHom (D := D) i₀).range : Set (TauCeti.WreathProduct D Z)) ∪
        ((SemidirectProduct.inr : Equiv.Perm Z →* TauCeti.WreathProduct D Z).range :
          Set (TauCeti.WreathProduct D Z)))
  rw [Subgroup.eq_top_iff']
  refine TauCeti.WreathProduct.mem_of_inl_mulSingle_mem_of_inr_swap_mem
    (fun i d ↦ ?_) (fun i j _ ↦ Subgroup.subset_closure (Or.inr ⟨Equiv.swap i j, rfl⟩))
  let σ : Equiv.Perm Z := Equiv.swap i₀ i
  have hσH : (SemidirectProduct.inr σ : TauCeti.WreathProduct D Z) ∈ H :=
    Subgroup.subset_closure (Or.inr ⟨σ, rfl⟩)
  have hdH : singleInlHom i₀ d ∈ H := Subgroup.subset_closure (Or.inl ⟨d, rfl⟩)
  have hconj :
      (SemidirectProduct.inr σ : TauCeti.WreathProduct D Z) * singleInlHom i₀ d *
        (SemidirectProduct.inr σ)⁻¹ = SemidirectProduct.inl (Pi.mulSingle i d) := by
    rw [singleInlHom_eq_inl_mulSingle]
    apply SemidirectProduct.ext
    · funext z
      simp only [TauCeti.PermutationWreathProduct.mul_left, SemidirectProduct.left_inr,
        SemidirectProduct.right_inr, SemidirectProduct.left_inl,
        TauCeti.PermutationWreathProduct.inv_left, Pi.one_apply, inv_one, one_mul, mul_one,
        Equiv.Perm.smul_def]
      rcases eq_or_ne z i with rfl | hzi
      · have hswap : σ⁻¹ z = i₀ := by simp [σ, Equiv.swap_inv, Equiv.swap_apply_right]
        rw [hswap, Pi.mulSingle_eq_same, Pi.mulSingle_eq_same]
      · have hswap : σ⁻¹ z ≠ i₀ := by
          intro h
          have hz : z = σ i₀ := (σ.apply_symm_apply z).symm.trans (congrArg σ h)
          exact hzi (hz.trans (Equiv.swap_apply_left i₀ i))
        rw [Pi.mulSingle_eq_of_ne hswap, Pi.mulSingle_eq_of_ne hzi]
    · simp
  rw [← hconj]
  exact H.mul_mem (H.mul_mem hσH hdH) (H.inv_mem hσH)

/-- Elementary Huisheng four-generator bound for finite symmetric wreath products: for any finite
types $Y$ and $Z$, $\mathrm{rank}(\mathrm{Sym}(Y) \wr \mathrm{Sym}(Z)) \le 4$, derived directly from
`closure_single_union_inr_eq_top` and two-generation of finite symmetric groups (sharpened to $= 2$
when $3 \le |Y| \cdot |Z|$ by `WreathProduct.rank_perm_eq_two`). -/
theorem rank_perm_le_four {Y Z : Type*} [Finite Y] [Finite Z] :
    Group.rank (TauCeti.WreathProduct (Equiv.Perm Y) Z) ≤ 4 := by
  classical
  by_cases hZ : Nonempty Z
  · obtain ⟨i₀⟩ := hZ
    obtain ⟨SY, hSYcard, hSYgen⟩ := Group.rank_spec (Equiv.Perm Y)
    obtain ⟨SZ, hSZcard, hSZgen⟩ := Group.rank_spec (Equiv.Perm Z)
    let f₁ : Equiv.Perm Y →* TauCeti.WreathProduct (Equiv.Perm Y) Z := singleInlHom i₀
    let f₂ : Equiv.Perm Z →* TauCeti.WreathProduct (Equiv.Perm Y) Z := SemidirectProduct.inr
    let S : Finset (TauCeti.WreathProduct (Equiv.Perm Y) Z) := SY.image f₁ ∪ SZ.image f₂
    have hgen : Subgroup.closure (S : Set (TauCeti.WreathProduct (Equiv.Perm Y) Z)) = ⊤ := by
      rw [eq_top_iff, ← closure_single_union_inr_eq_top (D := Equiv.Perm Y) i₀,
        Subgroup.closure_le]
      refine Set.union_subset ?_ ?_
      · rintro _ ⟨g, rfl⟩
        have hg : g ∈ Subgroup.closure (SY : Set (Equiv.Perm Y)) := by rw [hSYgen]; trivial
        have hmap := Subgroup.mem_map_of_mem f₁ hg
        rw [MonoidHom.map_closure] at hmap
        refine Subgroup.closure_mono ?_ hmap
        rintro _ ⟨y, hy, rfl⟩
        exact Finset.mem_coe.mpr (Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr ⟨y, hy, rfl⟩)))
      · rintro _ ⟨g, rfl⟩
        have hg : g ∈ Subgroup.closure (SZ : Set (Equiv.Perm Z)) := by rw [hSZgen]; trivial
        have hmap := Subgroup.mem_map_of_mem f₂ hg
        rw [MonoidHom.map_closure] at hmap
        refine Subgroup.closure_mono ?_ hmap
        rintro _ ⟨z, hz, rfl⟩
        exact Finset.mem_coe.mpr (Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨z, hz, rfl⟩)))
    have hY2 : Group.rank (Equiv.Perm Y) ≤ 2 := Group.rank_perm_le_two
    have hZ2 : Group.rank (Equiv.Perm Z) ≤ 2 := Group.rank_perm_le_two
    calc
      Group.rank (TauCeti.WreathProduct (Equiv.Perm Y) Z) ≤ S.card := Group.rank_le hgen
      _ ≤ (SY.image f₁).card + (SZ.image f₂).card := Finset.card_union_le _ _
      _ ≤ SY.card + SZ.card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
      _ = Group.rank (Equiv.Perm Y) + Group.rank (Equiv.Perm Z) := by rw [hSYcard, hSZcard]
      _ ≤ 4 := by omega
  · have : IsEmpty Z := not_nonempty_iff.mp hZ
    have hsub : Subsingleton (TauCeti.WreathProduct (Equiv.Perm Y) Z) :=
      ⟨fun w₁ w₂ ↦ SemidirectProduct.ext (funext fun z ↦ isEmptyElim z)
        (Equiv.ext fun z ↦ isEmptyElim z)⟩
    rw [Group.rank_eq_zero]
    omega

end FourGeneratorBound

end WreathProduct

namespace Semigroup.TransWreath

/-- Transformation wreath-product generation over a finite index type $Z$: for any submonoid
$S \le \mathrm{T}(Y)$ and any $i_0 \in Z$, the $i_0$-th coordinate base submonoid
`MonoidHom.mrange (singleBaseHom i₀)` together with `MonoidHom.mrange topHom` generates
`TransWreath S (symSubmonoid Z)` as a monoid. -/
theorem closure_singleBaseHom_union_topHom_eq_top {Y Z : Type*} [Finite Z]
    (S : Submonoid (Function.End Y)ᵐᵒᵖ) (i₀ : Z) :
    Submonoid.closure
      ((MonoidHom.mrange (singleBaseHom (S := S) (R := symSubmonoid Z) i₀) :
          Set (TransWreath S (symSubmonoid Z))) ∪
        (MonoidHom.mrange (topHom (S := S) (R := symSubmonoid Z)) :
          Set (TransWreath S (symSubmonoid Z)))) = ⊤ := by
  classical
  cases nonempty_fintype Z
  let C : Submonoid (TransWreath S (symSubmonoid Z)) :=
    Submonoid.closure
      ((MonoidHom.mrange (singleBaseHom (S := S) (R := symSubmonoid Z) i₀) : Set _) ∪
        (MonoidHom.mrange (topHom (S := S) (R := symSubmonoid Z)) : Set _))
  have hsingle (z : Z) (s : S) : singleBaseHom (R := symSubmonoid Z) z s ∈ C := by
    let σ : Equiv.Perm Z := Equiv.swap i₀ z
    let r : (symSubmonoid Z)ˣ :=
      { val := ⟨MulOpposite.op (⇑σ : Function.End Z),
          mem_symSubmonoid_iff_bijective.mpr σ.bijective⟩
        inv := ⟨MulOpposite.op (⇑σ.symm : Function.End Z),
          mem_symSubmonoid_iff_bijective.mpr σ.symm.bijective⟩
        val_inv := Subtype.ext (MulOpposite.unop_injective (funext σ.symm_apply_apply))
        inv_val := Subtype.ext (MulOpposite.unop_injective (funext σ.apply_symm_apply)) }
    have hconj := topHom_inv_mul_singleBaseHom_mul_topHom (S := S) r i₀ s
    have hr : r.1.1.unop i₀ = z := Equiv.swap_apply_left i₀ z
    rw [hr] at hconj
    rw [← hconj]
    refine C.mul_mem (C.mul_mem ?_ ?_) ?_
    · exact Submonoid.subset_closure (Or.inr ⟨↑r⁻¹, rfl⟩)
    · exact Submonoid.subset_closure (Or.inl ⟨s, rfl⟩)
    · exact Submonoid.subset_closure (Or.inr ⟨(r : symSubmonoid Z), rfl⟩)
  have hbase (b : Z → S) : baseHom (R := symSubmonoid Z) b ∈ C := by
    suffices ∀ t : Finset Z,
        baseHom (R := symSubmonoid Z) (fun z ↦ if z ∈ t then b z else 1) ∈ C by
      simpa using this Finset.univ
    intro t
    induction t using Finset.induction_on with
    | empty =>
      have h1 : (fun _ : Z ↦ (1 : S)) = 1 := rfl
      simp only [Finset.notMem_empty, ↓reduceIte, h1, map_one]
      exact C.one_mem
    | @insert z' t hz' ih =>
      have hsplit : (fun z : Z ↦ if z ∈ insert z' t then b z else 1) =
          Pi.mulSingle z' (b z') * (fun z : Z ↦ if z ∈ t then b z else 1) := by
        funext z
        by_cases hz : z = z'
        · subst hz; simp [hz']
        · simp [hz]
      rw [hsplit, map_mul, ← singleBaseHom_eq_baseHom_mulSingle]
      exact C.mul_mem (hsingle z' (b z')) ih
  rw [eq_top_iff]
  intro w _
  rw [← baseHom_base_mul_topHom_top w]
  exact C.mul_mem (hbase w.base) (Submonoid.subset_closure (Or.inr ⟨w.top, rfl⟩))

end Semigroup.TransWreath

/-! ### 4. Sharpness on Trivial Uniform Partitions (`3 ≤ Nat.card X`) -/

namespace Semigroup

section TrivialUniformPartitionRanks

/-- For the universal partition $\{X\}$, $\Sigma(X, \{X\})$ is the entire full transformation monoid
$\mathrm{T}(X)$. -/
@[simp, grind =]
theorem partitionSigmaMonoid_singleton_univ {X : Type*} :
    partitionSigmaMonoid ({Set.univ} : Set (Set X)) = ⊤ := by
  have hsame (x y : X) : sameBlock ({Set.univ} : Set (Set X)) x y := by
    rw [sameBlock_def]
    rintro _ rfl
    simp
  ext f
  simp [mem_partitionSigmaMonoid_iff, hsame]

/-- For the discrete partition $\{\{x\} \mid x \in X\}$, $\Gamma(X, \mathcal{P}_{\mathrm{disc}})$ is
the entire full transformation monoid $\mathrm{T}(X)$. -/
@[simp, grind =]
theorem partitionGammaMonoid_range_singleton {X : Type*} :
    partitionGammaMonoid (Set.range (Set.singleton : X → Set X)) = ⊤ := by
  ext f
  simp only [mem_partitionGammaMonoid_iff, Set.mem_range, Submonoid.mem_top, iff_true]
  rintro _ ⟨x, rfl⟩
  exact ⟨{f.unop x}, ⟨f.unop x, rfl⟩, Set.image_singleton⟩

private lemma rank_symSubmonoid_eq_two {X : Type*} [Finite X] (hX : 3 ≤ Nat.card X) :
    Monoid.rank (symSubmonoid X) = 2 := by
  rw [Monoid.rank_congr (symSubmonoidMulEquivPermOp X), Monoid.rank_mulOpposite,
    Monoid.rank_eq_group_rank]
  exact Group.rank_perm_eq_two hX

/-- Sharpness on the universal partition $\{X\}$ for $3 \le |X|$:
$\mathrm{rank}\,\mathrm{T}(X, \{X\}) = 3$ (strictly less than $4$). -/
theorem rank_partitionEndMonoid_singleton_univ_eq_three {X : Type*} [Finite X]
    (hX : 3 ≤ Nat.card X) :
    Monoid.rank (partitionEndMonoid ({Set.univ} : Set (Set X))) = 3 := by
  let e : partitionEndMonoid ({Set.univ} : Set (Set X)) ≃* (Function.End X)ᵐᵒᵖ :=
    (MulEquiv.submonoidCongr partitionEndMonoid_singleton_univ).trans Submonoid.topEquiv
  rw [Monoid.rank_congr e]
  exact rank_endOp_eq_three hX

/-- Sharpness on the universal partition $\{X\}$ for $3 \le |X|$:
$\mathrm{rank}\,\Sigma(X, \{X\}) = 3$. -/
theorem rank_partitionSigmaMonoid_singleton_univ_eq_three {X : Type*} [Finite X]
    (hX : 3 ≤ Nat.card X) :
    Monoid.rank (partitionSigmaMonoid ({Set.univ} : Set (Set X))) = 3 := by
  let e : partitionSigmaMonoid ({Set.univ} : Set (Set X)) ≃* (Function.End X)ᵐᵒᵖ :=
    (MulEquiv.submonoidCongr partitionSigmaMonoid_singleton_univ).trans Submonoid.topEquiv
  rw [Monoid.rank_congr e]
  exact rank_endOp_eq_three hX

/-- Sharpness on the universal partition $\{X\}$ for $3 \le |X|$:
$\mathrm{rank}\,\Gamma(X, \{X\}) = 2$ (strictly less than $3$). -/
theorem rank_partitionGammaMonoid_singleton_univ_eq_two {X : Type*} [Finite X]
    (hX : 3 ≤ Nat.card X) :
    Monoid.rank (partitionGammaMonoid ({Set.univ} : Set (Set X))) = 2 := by
  rw [Monoid.rank_congr (MulEquiv.submonoidCongr partitionGammaMonoid_singleton_univ)]
  exact rank_symSubmonoid_eq_two hX

/-- Sharpness on the discrete partition $\mathcal{P}_{\mathrm{disc}} = \{\{x\} \mid x \in X\}$ for
$3 \le |X|$: $\mathrm{rank}\,\mathrm{T}(X, \mathcal{P}_{\mathrm{disc}}) = 3$ (strictly less than
$4$). -/
theorem rank_partitionEndMonoid_range_singleton_eq_three {X : Type*} [Finite X]
    (hX : 3 ≤ Nat.card X) :
    Monoid.rank (partitionEndMonoid (Set.range (Set.singleton : X → Set X))) = 3 := by
  let e : partitionEndMonoid (Set.range (Set.singleton : X → Set X)) ≃* (Function.End X)ᵐᵒᵖ :=
    (MulEquiv.submonoidCongr partitionEndMonoid_range_singleton).trans Submonoid.topEquiv
  rw [Monoid.rank_congr e]
  exact rank_endOp_eq_three hX

/-- Sharpness on the discrete partition $\mathcal{P}_{\mathrm{disc}} = \{\{x\} \mid x \in X\}$ for
$3 \le |X|$: $\mathrm{rank}\,\Sigma(X, \mathcal{P}_{\mathrm{disc}}) = 2$ (strictly less than $3$).
-/
theorem rank_partitionSigmaMonoid_range_singleton_eq_two {X : Type*} [Finite X]
    (hX : 3 ≤ Nat.card X) :
    Monoid.rank (partitionSigmaMonoid (Set.range (Set.singleton : X → Set X))) = 2 := by
  rw [Monoid.rank_congr (MulEquiv.submonoidCongr partitionSigmaMonoid_range_singleton)]
  exact rank_symSubmonoid_eq_two hX

/-- Sharpness on the discrete partition $\mathcal{P}_{\mathrm{disc}} = \{\{x\} \mid x \in X\}$ for
$3 \le |X|$: $\mathrm{rank}\,\Gamma(X, \mathcal{P}_{\mathrm{disc}}) = 3$. -/
theorem rank_partitionGammaMonoid_range_singleton_eq_three {X : Type*} [Finite X]
    (hX : 3 ≤ Nat.card X) :
    Monoid.rank (partitionGammaMonoid (Set.range (Set.singleton : X → Set X))) = 3 := by
  let e : partitionGammaMonoid (Set.range (Set.singleton : X → Set X)) ≃* (Function.End X)ᵐᵒᵖ :=
    (MulEquiv.submonoidCongr partitionGammaMonoid_range_singleton).trans Submonoid.topEquiv
  rw [Monoid.rank_congr e]
  exact rank_endOp_eq_three hX

end TrivialUniformPartitionRanks

end Semigroup

/-! ### 5. Concrete Non-Degenerate Intended-Domain Witnesses -/

namespace Setoid

section Fin6WitnessPartition

/-- The intrinsic 2-block, size-3 uniform partition `{{0, 1, 2}, {3, 4, 5}}` of `Fin 6`, defined as
the equivalence classes of `Setoid.ker (fun i : Fin 6 ↦ i.val / 3)`. -/
def fin6TwoThreePartition : Set (Set (Fin 6)) :=
  (Setoid.ker (fun i : Fin 6 ↦ i.val / 3)).classes

lemma fin6TwoThreePartition_def :
    fin6TwoThreePartition = (Setoid.ker (fun i : Fin 6 ↦ i.val / 3)).classes := by rfl

/-- Explicit block decomposition `fin6TwoThreePartition = {{0, 1, 2}, {3, 4, 5}}`. -/
theorem fin6TwoThreePartition_eq_pair :
    fin6TwoThreePartition = ({{0, 1, 2}, {3, 4, 5}} : Set (Set (Fin 6))) := by
  have hlow (j : Fin 6) (hj : j.val / 3 = 0) :
      {x : Fin 6 | (Setoid.ker fun i : Fin 6 ↦ i.val / 3) x j} = ({0, 1, 2} : Set (Fin 6)) := by
    ext i
    simp only [Set.mem_ofPred_eq, Setoid.ker_def, hj, Set.mem_insert_iff, Set.mem_singleton_iff]
    fin_cases i <;> decide
  have hhigh (j : Fin 6) (hj : j.val / 3 = 1) :
      {x : Fin 6 | (Setoid.ker fun i : Fin 6 ↦ i.val / 3) x j} = ({3, 4, 5} : Set (Fin 6)) := by
    ext i
    simp only [Set.mem_ofPred_eq, Setoid.ker_def, hj, Set.mem_insert_iff, Set.mem_singleton_iff]
    fin_cases i <;> decide
  ext A
  rw [fin6TwoThreePartition_def]
  simp only [Setoid.classes, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨j, rfl⟩
    fin_cases j
    · exact Or.inl (hlow 0 rfl)
    · exact Or.inl (hlow 1 rfl)
    · exact Or.inl (hlow 2 rfl)
    · exact Or.inr (hhigh 3 rfl)
    · exact Or.inr (hhigh 4 rfl)
    · exact Or.inr (hhigh 5 rfl)
  · rintro (rfl | rfl)
    · exact ⟨0, (hlow 0 rfl).symm⟩
    · exact ⟨3, (hhigh 3 rfl).symm⟩

@[simp, grind =]
theorem mem_fin6TwoThreePartition_iff {A : Set (Fin 6)} :
    A ∈ fin6TwoThreePartition ↔
      A = ({0, 1, 2} : Set (Fin 6)) ∨ A = ({3, 4, 5} : Set (Fin 6)) := by
  rw [fin6TwoThreePartition_eq_pair, Set.mem_insert_iff, Set.mem_singleton_iff]

@[simp, grind =]
theorem ncard_fin6TwoThreePartition : fin6TwoThreePartition.ncard = 2 := by
  rw [fin6TwoThreePartition_eq_pair]
  refine Set.ncard_pair fun h ↦ ?_
  have hmem : (0 : Fin 6) ∈ ({0, 1, 2} : Set (Fin 6)) := by simp
  rw [h] at hmem
  revert hmem; decide

/-- `Setoid.fin6TwoThreePartition` is a uniform partition of `Fin 6`. -/
theorem isUniformPartition_fin6TwoThreePartition :
    IsUniformPartition fin6TwoThreePartition := by
  have h0 : ({0, 1, 2} : Set (Fin 6)).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem (by simp), Set.ncard_insert_of_notMem (by simp),
      Set.ncard_singleton]
  have h1 : ({3, 4, 5} : Set (Fin 6)).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem (by simp), Set.ncard_insert_of_notMem (by simp),
      Set.ncard_singleton]
  rw [isUniformPartition_iff_ncard_eq]
  refine ⟨fin6TwoThreePartition_def ▸ Setoid.isPartition_classes _, fun A B hA hB ↦ ?_⟩
  rcases mem_fin6TwoThreePartition_iff.mp hA with rfl | rfl <;>
    rcases mem_fin6TwoThreePartition_iff.mp hB with rfl | rfl <;>
    simp only [h0, h1]

/-- `Setoid.fin6TwoThreePartition` is a non-trivial partition of `Fin 6`. -/
theorem not_isTrivialPartition_fin6TwoThreePartition :
    ¬ IsTrivialPartition fin6TwoThreePartition := by
  rw [isTrivialPartition_iff_ncard isUniformPartition_fin6TwoThreePartition.isPartition,
    ncard_fin6TwoThreePartition, Nat.card_fin]
  decide

end Fin6WitnessPartition

end Setoid

namespace Semigroup

section ConcreteWitnesses

/-- Concrete product witness on `Fin 3 × Fin 2` (`Nat.card = 6 ≥ 3`, 2 blocks of size 3) verifying
jointly all intended-domain hypotheses, the ranks `4, 3, 3, 2` of
`T(X, P), Σ(X, P), Γ(X, P), S(X, P)`, and the emptiness of the literal printed set
`Semigroup.partitionGammaLiteralSet`. -/
theorem witness_prod_fin3_fin2 :
    3 ≤ Nat.card (Fin 3 × Fin 2) ∧
      Setoid.IsUniformPartition (Setoid.prodSndPartition (Fin 3) (Fin 2)) ∧
      ¬ Setoid.IsTrivialPartition (Setoid.prodSndPartition (Fin 3) (Fin 2)) ∧
      Monoid.rank (partitionEndMonoid (Setoid.prodSndPartition (Fin 3) (Fin 2))) = 4 ∧
      Monoid.rank (partitionSigmaMonoid (Setoid.prodSndPartition (Fin 3) (Fin 2))) = 3 ∧
      Monoid.rank (partitionGammaMonoid (Setoid.prodSndPartition (Fin 3) (Fin 2))) = 3 ∧
      Group.rank (partitionSymGroup (Setoid.prodSndPartition (Fin 3) (Fin 2))) = 2 ∧
      partitionGammaLiteralSet (Setoid.prodSndPartition (Fin 3) (Fin 2)) = ∅ := by
  have hcard : 3 ≤ Nat.card (Fin 3 × Fin 2) := by
    rw [Nat.card_prod, Nat.card_fin, Nat.card_fin]; decide
  have hP : Setoid.IsUniformPartition (Setoid.prodSndPartition (Fin 3) (Fin 2)) :=
    Setoid.isUniformPartition_prodSndPartition
  have hnt : ¬ Setoid.IsTrivialPartition (Setoid.prodSndPartition (Fin 3) (Fin 2)) := by
    rw [Setoid.isTrivialPartition_iff_ncard hP.isPartition, Setoid.ncard_prodSndPartition,
      Nat.card_prod, Nat.card_fin, Nat.card_fin]
    decide
  refine ⟨hcard, hP, hnt,
    rank_partitionEndMonoid_eq_four hcard hP hnt,
    rank_partitionSigmaMonoid_eq_three hcard hP hnt,
    rank_partitionGammaMonoid_eq_three hcard hP hnt,
    rank_partitionSymGroup_eq_two hcard hP,
    partitionGammaLiteralSet_eq_empty hP.isPartition ?_⟩
  rw [Setoid.ncard_prodSndPartition, Nat.card_fin]

/-- Intrinsic witness on `Fin 6` for `Setoid.fin6TwoThreePartition` (`{{0, 1, 2}, {3, 4, 5}}`,
2 blocks of size 3) verifying jointly all intended-domain hypotheses, the ranks `4, 3, 3, 2` of
`T(X, P), Σ(X, P), Γ(X, P), S(X, P)`, and the emptiness of `Semigroup.partitionGammaLiteralSet`. -/
theorem witness_fin6_two_three :
    3 ≤ Nat.card (Fin 6) ∧
      Setoid.IsUniformPartition Setoid.fin6TwoThreePartition ∧
      ¬ Setoid.IsTrivialPartition Setoid.fin6TwoThreePartition ∧
      Monoid.rank (partitionEndMonoid Setoid.fin6TwoThreePartition) = 4 ∧
      Monoid.rank (partitionSigmaMonoid Setoid.fin6TwoThreePartition) = 3 ∧
      Monoid.rank (partitionGammaMonoid Setoid.fin6TwoThreePartition) = 3 ∧
      Group.rank (partitionSymGroup Setoid.fin6TwoThreePartition) = 2 ∧
      partitionGammaLiteralSet Setoid.fin6TwoThreePartition = ∅ := by
  have hcard : 3 ≤ Nat.card (Fin 6) := by rw [Nat.card_fin]; decide
  have hP : Setoid.IsUniformPartition Setoid.fin6TwoThreePartition :=
    Setoid.isUniformPartition_fin6TwoThreePartition
  have hnt : ¬ Setoid.IsTrivialPartition Setoid.fin6TwoThreePartition :=
    Setoid.not_isTrivialPartition_fin6TwoThreePartition
  refine ⟨hcard, hP, hnt,
    rank_partitionEndMonoid_eq_four hcard hP hnt,
    rank_partitionSigmaMonoid_eq_three hcard hP hnt,
    rank_partitionGammaMonoid_eq_three hcard hP hnt,
    rank_partitionSymGroup_eq_two hcard hP,
    partitionGammaLiteralSet_eq_empty hP.isPartition ?_⟩
  rw [Setoid.ncard_fin6TwoThreePartition]

end ConcreteWitnesses

end Semigroup

end Papers.arxiv_0807_1214

end
