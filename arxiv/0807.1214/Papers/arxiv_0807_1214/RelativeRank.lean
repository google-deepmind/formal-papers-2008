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

public import Papers.arxiv_0807_1214.MonoidRank
public import Papers.arxiv_0807_1214.WreathMonoid

import Papers.arxiv_0807_1214.GroupWreath

/-!
# Relative Rank of Wreath Products and Partition Endomorphism Monoids (`arXiv:0807.1214v1`)

This module formalizes under standard Lean axioms the relative rank theory of wreath products of
transformation monoids and of the partition transformation monoids $\mathrm{T}(X, \mathcal{P})$,
$\Sigma(X, \mathcal{P})$, and $\Gamma(X, \mathcal{P})$ modulo their unit groups from Section 3 of
João Araújo and Csaba Schneider, *The Rank of the Endomorphism Monoid of a Partition*
(`arXiv:0807.1214v1`), together with standing-assumption-compliant counterexamples for trivial
uniform partitions on $|X| = 3$.

## Main declarations

- **Relative rank invariance for unit submonoids (`Monoid`)**:
  `Monoid.relRank_isUnit_congr`.
- **Wreath-product relative generators and generation identities (`Semigroup`)**:
  `Semigroup.wreathBaseCollapse`, `Semigroup.wreathTopCollapse`,
  `Semigroup.wreathAlpha`, `Semigroup.wreathBeta`,
  `Semigroup.wreathAlphaEnd`, `Semigroup.wreathBetaEnd`,
  `Semigroup.closure_wreathSubmonoid_sym_union_baseCollapse`,
  `Semigroup.closure_wreathSubmonoid_sym_union_topCollapse`,
  `Semigroup.closure_wreathSubmonoid_sym_union_baseCollapse_topCollapse`,
  `Semigroup.closure_wreathSubmonoid_sym_union_wreathAlphaEnd`,
  `Semigroup.closure_wreathSubmonoid_sym_union_wreathBetaEnd`,
  `Semigroup.closure_wreathSubmonoid_sym_union_wreathAlphaEnd_wreathBetaEnd`,
  `Semigroup.closure_transWreath_sym_union_wreathAlpha`,
  `Semigroup.closure_transWreath_sym_union_wreathBeta`,
  `Semigroup.closure_transWreath_sym_union_wreathAlpha_wreathBeta`.
- **Kernel obstruction and wreath-product relative ranks (`Semigroup`)**:
  `Semigroup.closure_wreathSubmonoid_sym_union_singleton_ne_top_top`,
  `Semigroup.closure_wreathSubmonoid_fin_sym_union_singleton_ne_top_top`,
  `Semigroup.isUnit_submonoid_wreathSubmonoid_top_top_eq`,
  `Semigroup.isUnit_submonoid_wreathSubmonoid_top_sym_eq`,
  `Semigroup.isUnit_submonoid_wreathSubmonoid_sym_top_eq`,
  `Semigroup.relRank_wreathSubmonoid_top_top_eq_two_of_nontrivial`,
  `Semigroup.relRank_wreathSubmonoid_top_sym_eq_one_of_nontrivial`,
  `Semigroup.relRank_wreathSubmonoid_sym_top_eq_one_of_nontrivial`,
  `Semigroup.relRank_wreathSubmonoid_top_top_eq_two`,
  `Semigroup.relRank_wreathSubmonoid_top_sym_eq_one`,
  `Semigroup.relRank_wreathSubmonoid_sym_top_eq_one`,
  `Semigroup.relRank_wreathSubmonoid_top_top_isUnit_eq_two`,
  `Semigroup.relRank_wreathSubmonoid_top_sym_isUnit_eq_one`,
  `Semigroup.relRank_wreathSubmonoid_sym_top_isUnit_eq_one`.
- **Relative ranks of partition transformation monoids (`Semigroup`)**:
  `Semigroup.relRank_partitionEndMonoid_isUnit_eq_two`,
  `Semigroup.relRank_partitionEndMonoid_sym_eq_two`,
  `Semigroup.relRank_partitionGammaMonoid_isUnit_eq_one`,
  `Semigroup.relRank_partitionGammaMonoid_sym_eq_one`,
  `Semigroup.relRank_partitionSigmaMonoid_isUnit_eq_one`,
  `Semigroup.relRank_partitionSigmaMonoid_sym_eq_one`.
- **Trivial-partition boundary behavior and counterexamples on `Fin 3` (`Setoid`, `Semigroup`)**:
  `Setoid.isUniformPartition_singleton_univ`, `Setoid.isTrivialPartition_singleton_univ`,
  `Setoid.isUniformPartition_range_singleton`, `Setoid.isTrivialPartition_range_singleton`,
  `Semigroup.partitionEndMonoid_singleton_univ`, `Semigroup.partitionGammaMonoid_singleton_univ`,
  `Semigroup.partitionEndMonoid_range_singleton`, `Semigroup.partitionSigmaMonoid_range_singleton`,
  `Semigroup.relRank_partitionEndMonoid_singleton_univ_isUnit`,
  `Semigroup.relRank_partitionGammaMonoid_singleton_univ_isUnit`,
  `Semigroup.relRank_partitionEndMonoid_range_singleton_isUnit`,
  `Semigroup.relRank_partitionSigmaMonoid_range_singleton_isUnit`,
  `Setoid.isUniformPartition_fin3_univ`,
  `Semigroup.relRank_partitionEndMonoid_fin3_univ_isUnit`,
  `Semigroup.relRank_partitionEndMonoid_fin3_univ_sym`,
  `Semigroup.relRank_partitionGammaMonoid_fin3_univ_isUnit`,
  `Semigroup.relRank_partitionGammaMonoid_fin3_univ_sym`,
  `Semigroup.counterexample_relRank_fin3_univ`,
  `Setoid.isUniformPartition_fin3_disc`,
  `Semigroup.relRank_partitionEndMonoid_fin3_disc_isUnit`,
  `Semigroup.relRank_partitionEndMonoid_fin3_disc_sym`,
  `Semigroup.relRank_partitionSigmaMonoid_fin3_disc_isUnit`,
  `Semigroup.relRank_partitionSigmaMonoid_fin3_disc_sym`,
  `Semigroup.counterexample_relRank_fin3_disc`.

## Source correspondence

- `main.tex` (`arXiv:0807.1214v1`), Section 3 (lines 405–524):
  - Equations `(9)`–`(11)` (lines 438–489):
    `Semigroup.wreathAlpha`, `Semigroup.wreathBeta`,
    `Semigroup.closure_wreathSubmonoid_sym_union_wreathAlphaEnd`,
    `Semigroup.closure_wreathSubmonoid_sym_union_wreathBetaEnd`,
    `Semigroup.closure_wreathSubmonoid_sym_union_wreathAlphaEnd_wreathBetaEnd`.
  - Kernel obstruction (lines 493–523) and Equations `(7)`–`(8)` (lines 429–436):
    `Semigroup.closure_wreathSubmonoid_sym_union_singleton_ne_top_top`,
    `Semigroup.closure_wreathSubmonoid_fin_sym_union_singleton_ne_top_top`,
    `Semigroup.relRank_wreathSubmonoid_top_top_eq_two`,
    `Semigroup.relRank_wreathSubmonoid_top_sym_eq_one`,
    `Semigroup.relRank_wreathSubmonoid_sym_top_eq_one`.
  - Lemma 3.2 (lines 408–417):
    `Semigroup.relRank_partitionEndMonoid_sym_eq_two`,
    `Semigroup.relRank_partitionEndMonoid_isUnit_eq_two`,
    `Semigroup.relRank_partitionGammaMonoid_sym_eq_one`,
    `Semigroup.relRank_partitionGammaMonoid_isUnit_eq_one`,
    `Semigroup.relRank_partitionSigmaMonoid_sym_eq_one`,
    `Semigroup.relRank_partitionSigmaMonoid_isUnit_eq_one`.

## Formalization notes

- **Statement discrepancy in Lemma 3.2 (Section 3, lines 408–417)**: the printed lemma states
  $\mathrm{rank}(\mathrm{T}(X, \mathcal{P}) : \mathrm{S}(X, \mathcal{P})) = 2$ and
  $\mathrm{rank}(\Gamma(X, \mathcal{P}) : \mathrm{S}(X, \mathcal{P})) =
  \mathrm{rank}(\Sigma(X, \mathcal{P}) : \mathrm{S}(X, \mathcal{P})) = 1$ for any uniform partition
  $\mathcal{P}$ of a finite set $X$, omitting the hypothesis `¬ Setoid.IsTrivialPartition P`
  (which is explicitly assumed in Theorem 1.1, line 173, and used implicitly in the proof of
  Lemma 3.2 when choosing distinct elements $1 \neq 2$ in $Y = \{1, \ldots, n\}$ and
  $Z = \{1, \ldots, m\}$). On $X = \mathrm{Fin}\ 3$ ($|X| = 3 \ge 3$), the universal partition
  $\mathcal{P}_{\mathrm{univ}} = \{X\}$ is uniform yet has relative rank $1 \neq 2$ for
  $\mathrm{T}(X, \mathcal{P}_{\mathrm{univ}})$ and $0 \neq 1$ for
  $\Gamma(X, \mathcal{P}_{\mathrm{univ}})$ (`Semigroup.counterexample_relRank_fin3_univ`), while
  the discrete partition $\mathcal{P}_{\mathrm{disc}} = \{\{x\} \mid x \in X\}$ is uniform yet has
  relative rank $1 \neq 2$ for $\mathrm{T}(X, \mathcal{P}_{\mathrm{disc}})$ and $0 \neq 1$ for
  $\Sigma(X, \mathcal{P}_{\mathrm{disc}})$ (`Semigroup.counterexample_relRank_fin3_disc`). Adding
  `¬ Setoid.IsTrivialPartition P` yields the intended theorem for all non-trivial uniform
  partitions.
-/

@[expose] public section

namespace Papers.arxiv_0807_1214

/-! ### 1. Relative Rank Invariance Modulo Unit Submonoids -/

namespace Monoid

/-- Multiplicative equivalences preserve relative rank modulo the submonoid of units. -/
theorem relRank_isUnit_congr {M N : Type*} [Monoid M] [Monoid N] [Monoid.FG M] [Monoid.FG N]
    (e : M ≃* N) :
    Monoid.relRank M (IsUnit.submonoid M : Set M) =
      Monoid.relRank N (IsUnit.submonoid N : Set N) := by
  have hpre : e ⁻¹' (IsUnit.submonoid N : Set N) = (IsUnit.submonoid M : Set M) := by
    ext x
    simp only [Set.mem_preimage, SetLike.mem_coe, IsUnit.mem_submonoid_iff]
    exact ⟨fun hx ↦ by simpa using hx.map e.symm.toMonoidHom, fun hx ↦ hx.map e.toMonoidHom⟩
  rw [← hpre]
  exact Monoid.relRank_congr_preimage e (IsUnit.submonoid N : Set N)

end Monoid

namespace Semigroup

/-! ### 2. Wreath-Product Relative Generators and Generation Identities -/

section WreathGenerators

/-- The elementary fibre-collapse generator in $\mathrm{T}(Y) \wr \mathrm{T}(Z)$, acting as
`Semigroup.collapseEnd y₀ y₁` on the $z_0$-th fibre and as the identity elsewhere. -/
noncomputable def wreathBaseCollapse {Y Z : Type*} (y₀ y₁ : Y) (z₀ : Z) :
    TransWreath (⊤ : Submonoid (Function.End Y)ᵐᵒᵖ) (⊤ : Submonoid (Function.End Z)ᵐᵒᵖ) :=
  TransWreath.singleBaseHom z₀ ⟨collapseEnd y₀ y₁, trivial⟩

lemma wreathBaseCollapse_def {Y Z : Type*} (y₀ y₁ : Y) (z₀ : Z) :
    wreathBaseCollapse y₀ y₁ z₀ =
      TransWreath.singleBaseHom z₀ ⟨collapseEnd y₀ y₁, trivial⟩ := rfl

@[simp, grind =]
theorem wreathBaseCollapse_top {Y Z : Type*} (y₀ y₁ : Y) (z₀ : Z) :
    (wreathBaseCollapse y₀ y₁ z₀).top = 1 := rfl

@[simp, grind =]
theorem wreathBaseCollapse_base_self {Y Z : Type*} (y₀ y₁ : Y) (z₀ : Z) :
    (wreathBaseCollapse y₀ y₁ z₀).base z₀ = ⟨collapseEnd y₀ y₁, trivial⟩ :=
  TransWreath.singleBaseHom_base_self z₀ ⟨collapseEnd y₀ y₁, trivial⟩

/-- At any fibre $z \neq z_0$, `Semigroup.wreathBaseCollapse y₀ y₁ z₀` acts as the identity $1$. -/
theorem wreathBaseCollapse_base_of_ne {Y Z : Type*} (y₀ y₁ : Y) {z z₀ : Z} (hz : z ≠ z₀) :
    (wreathBaseCollapse y₀ y₁ z₀).base z = 1 :=
  TransWreath.singleBaseHom_base_of_ne hz ⟨collapseEnd y₀ y₁, trivial⟩

/-- The elementary block-collapse generator in $\mathrm{T}(Y) \wr \mathrm{T}(Z)$, acting as the
identity on every fibre and as `Semigroup.collapseEnd z₀ z₁` on the index type $Z$. -/
noncomputable def wreathTopCollapse (Y : Type*) {Z : Type*} (z₀ z₁ : Z) :
    TransWreath (⊤ : Submonoid (Function.End Y)ᵐᵒᵖ) (⊤ : Submonoid (Function.End Z)ᵐᵒᵖ) :=
  TransWreath.topHom ⟨collapseEnd z₀ z₁, trivial⟩

lemma wreathTopCollapse_def (Y : Type*) {Z : Type*} (z₀ z₁ : Z) :
    wreathTopCollapse Y z₀ z₁ = TransWreath.topHom ⟨collapseEnd z₀ z₁, trivial⟩ := rfl

@[simp, grind =]
theorem wreathTopCollapse_base (Y : Type*) {Z : Type*} (z₀ z₁ : Z) :
    (wreathTopCollapse Y z₀ z₁).base = 1 := rfl

@[simp, grind =]
theorem wreathTopCollapse_top (Y : Type*) {Z : Type*} (z₀ z₁ : Z) :
    (wreathTopCollapse Y z₀ z₁).top = ⟨collapseEnd z₀ z₁, trivial⟩ := rfl

/-- The coordinate-collapse generator $\alpha = (\overline{\alpha}, \mathrm{id}, \ldots,
\mathrm{id})\mathrm{id}$ in $\mathrm{T}(\mathrm{Fin}\ n) \wr \mathrm{T}(\mathrm{Fin}\ m)$ sending
$0 \mapsto 1$ in the $0$-th fibre. -/
noncomputable def wreathAlpha {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m) :
    TransWreath (⊤ : Submonoid (Function.End (Fin n))ᵐᵒᵖ)
      (⊤ : Submonoid (Function.End (Fin m))ᵐᵒᵖ) :=
  TransWreath.singleBaseHom ⟨0, by omega⟩ ⟨collapseEnd ⟨0, by omega⟩ ⟨1, by omega⟩, trivial⟩

lemma wreathAlpha_def {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m) :
    wreathAlpha hn hm =
      TransWreath.singleBaseHom ⟨0, by omega⟩
        ⟨collapseEnd ⟨0, by omega⟩ ⟨1, by omega⟩, trivial⟩ := rfl

@[simp, grind =]
theorem wreathAlpha_eq_wreathBaseCollapse {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m) :
    wreathAlpha hn hm =
      wreathBaseCollapse (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩ (⟨0, by omega⟩ : Fin m) := rfl

/-- The block-collapse generator $\beta = (\mathrm{id}, \ldots, \mathrm{id})\overline{\beta}$ in
$\mathrm{T}(\mathrm{Fin}\ n) \wr \mathrm{T}(\mathrm{Fin}\ m)$ sending $0 \mapsto 1$ on
$\mathrm{Fin}\ m$. -/
noncomputable def wreathBeta (n : ℕ) {m : ℕ} (hm : 2 ≤ m) :
    TransWreath (⊤ : Submonoid (Function.End (Fin n))ᵐᵒᵖ)
      (⊤ : Submonoid (Function.End (Fin m))ᵐᵒᵖ) :=
  TransWreath.topHom ⟨collapseEnd ⟨0, by omega⟩ ⟨1, by omega⟩, trivial⟩

lemma wreathBeta_def (n : ℕ) {m : ℕ} (hm : 2 ≤ m) :
    wreathBeta n hm =
      TransWreath.topHom ⟨collapseEnd ⟨0, by omega⟩ ⟨1, by omega⟩, trivial⟩ := rfl

@[simp, grind =]
theorem wreathBeta_eq_wreathTopCollapse (n : ℕ) {m : ℕ} (hm : 2 ≤ m) :
    wreathBeta n hm =
      wreathTopCollapse (Fin n) (⟨0, by omega⟩ : Fin m) ⟨1, by omega⟩ := rfl

/-- The right-acting transformation on $\mathrm{Fin}\ n \times \mathrm{Fin}\ m$ induced by
`Semigroup.wreathAlpha`. -/
noncomputable def wreathAlphaEnd {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m) :
    (Function.End (Fin n × Fin m))ᵐᵒᵖ :=
  (wreathAlpha hn hm).toEndOp

lemma wreathAlphaEnd_def {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m) :
    wreathAlphaEnd hn hm = (wreathAlpha hn hm).toEndOp := rfl

@[simp, grind =]
theorem wreathAlphaEnd_eq_toEndOp {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m) :
    wreathAlphaEnd hn hm =
      (wreathBaseCollapse (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩ (⟨0, by omega⟩ : Fin m)).toEndOp :=
  rfl

/-- The right-acting transformation on $\mathrm{Fin}\ n \times \mathrm{Fin}\ m$ induced by
`Semigroup.wreathBeta`. -/
noncomputable def wreathBetaEnd (n : ℕ) {m : ℕ} (hm : 2 ≤ m) :
    (Function.End (Fin n × Fin m))ᵐᵒᵖ :=
  (wreathBeta n hm).toEndOp

lemma wreathBetaEnd_def (n : ℕ) {m : ℕ} (hm : 2 ≤ m) :
    wreathBetaEnd n hm = (wreathBeta n hm).toEndOp := rfl

@[simp, grind =]
theorem wreathBetaEnd_eq_toEndOp (n : ℕ) {m : ℕ} (hm : 2 ≤ m) :
    wreathBetaEnd n hm =
      (wreathTopCollapse (Fin n) (⟨0, by omega⟩ : Fin m) ⟨1, by omega⟩).toEndOp := rfl

private lemma wreathSubmonoid_mono {Y Z : Type*}
    {S₁ S₂ : Submonoid (Function.End Y)ᵐᵒᵖ} {R₁ R₂ : Submonoid (Function.End Z)ᵐᵒᵖ}
    (hS : S₁ ≤ S₂) (hR : R₁ ≤ R₂) :
    wreathSubmonoid S₁ R₁ ≤ wreathSubmonoid S₂ R₂ := by
  intro f hf
  obtain ⟨w, rfl⟩ := mem_wreathSubmonoid_iff.mp hf
  exact mem_wreathSubmonoid_iff.mpr
    ⟨⟨fun z ↦ ⟨(w.base z).1, hS (w.base z).2⟩, ⟨w.top.1, hR w.top.2⟩⟩, rfl⟩

private lemma singleBaseHom_top_toEndOp_mem_sym {Y Z : Type*} (z₀ : Z)
    {s : (Function.End Y)ᵐᵒᵖ} (hs : s ∈ symSubmonoid Y) :
    (TransWreath.singleBaseHom (S := (⊤ : Submonoid (Function.End Y)ᵐᵒᵖ))
      (R := (⊤ : Submonoid (Function.End Z)ᵐᵒᵖ)) z₀ ⟨s, trivial⟩).toEndOp ∈
      wreathSubmonoid (symSubmonoid Y) (symSubmonoid Z) := by
  refine mem_wreathSubmonoid_iff.mpr
    ⟨TransWreath.singleBaseHom (S := symSubmonoid Y) (R := symSubmonoid Z) z₀ ⟨s, hs⟩, ?_⟩
  apply MulOpposite.unop_injective
  funext ⟨y, z⟩
  by_cases hz : z = z₀
  · subst hz
    simp
  · simp [TransWreath.singleBaseHom_base_of_ne hz]

private lemma topHom_top_toEndOp_mem_sym {Y Z : Type*}
    {r : (Function.End Z)ᵐᵒᵖ} (hr : r ∈ symSubmonoid Z) :
    (TransWreath.topHom (S := (⊤ : Submonoid (Function.End Y)ᵐᵒᵖ))
      (R := (⊤ : Submonoid (Function.End Z)ᵐᵒᵖ)) ⟨r, trivial⟩).toEndOp ∈
      wreathSubmonoid (symSubmonoid Y) (symSubmonoid Z) :=
  mem_wreathSubmonoid_iff.mpr
    ⟨TransWreath.topHom (S := symSubmonoid Y) (R := symSubmonoid Z) ⟨r, hr⟩, rfl⟩

/-- For finite $Y$ and $Z$, distinct $y_0 \neq y_1$ in $Y$, and $z_0 \in Z$, adjoining the single
fibre collapse `wreathBaseCollapse y₀ y₁ z₀` to $\mathrm{S}(Y) \wr \mathrm{S}(Z)$ generates
$\mathrm{T}(Y) \wr \mathrm{S}(Z)$. -/
theorem closure_wreathSubmonoid_sym_union_baseCollapse {Y Z : Type*} [Finite Y] [Finite Z]
    {y₀ y₁ : Y} (hy : y₀ ≠ y₁) (z₀ : Z) :
    Submonoid.closure
      ((wreathSubmonoid (symSubmonoid Y) (symSubmonoid Z) : Set (Function.End (Y × Z))ᵐᵒᵖ) ∪
        {(wreathBaseCollapse y₀ y₁ z₀).toEndOp}) =
      wreathSubmonoid (⊤ : Submonoid (Function.End Y)ᵐᵒᵖ) (symSubmonoid Z) := by
  classical
  cases nonempty_fintype Z
  let G : Submonoid (Function.End (Y × Z))ᵐᵒᵖ :=
    wreathSubmonoid (symSubmonoid Y) (symSubmonoid Z)
  let C : Submonoid (Function.End (Y × Z))ᵐᵒᵖ :=
    Submonoid.closure ((G : Set (Function.End (Y × Z))ᵐᵒᵖ) ∪
      {(wreathBaseCollapse y₀ y₁ z₀).toEndOp})
  refine le_antisymm ?_ ?_
  · rw [Submonoid.closure_le]
    refine Set.union_subset (wreathSubmonoid_mono le_top le_rfl) ?_
    rw [Set.singleton_subset_iff, SetLike.mem_coe, mem_wreathSubmonoid_iff]
    exact ⟨⟨(wreathBaseCollapse y₀ y₁ z₀).base, 1⟩, rfl⟩
  · let φ₀ : (Function.End Y)ᵐᵒᵖ →* (Function.End (Y × Z))ᵐᵒᵖ :=
      TransWreath.toEndOp.comp
        ((TransWreath.singleBaseHom (S := (⊤ : Submonoid (Function.End Y)ᵐᵒᵖ))
          (R := (⊤ : Submonoid (Function.End Z)ᵐᵒᵖ)) z₀).comp
          (Submonoid.topEquiv.symm.toMonoidHom))
    have hφ₀_apply (t : (Function.End Y)ᵐᵒᵖ) :
        φ₀ t = (TransWreath.singleBaseHom (S := (⊤ : Submonoid (Function.End Y)ᵐᵒᵖ))
          (R := (⊤ : Submonoid (Function.End Z)ᵐᵒᵖ)) z₀ ⟨t, trivial⟩).toEndOp := rfl
    have hcomap_top : C.comap φ₀ = ⊤ := by
      rw [eq_top_iff, ← closure_isUnit_union_collapseEnd_eq_top hy, Submonoid.closure_le]
      refine Set.union_subset (fun s hs ↦ ?_) ?_
      · rw [SetLike.mem_coe, Submonoid.mem_comap, hφ₀_apply]
        have hs_sym : s ∈ symSubmonoid Y := by rwa [symSubmonoid_def]
        exact Submonoid.subset_closure (Or.inl (singleBaseHom_top_toEndOp_mem_sym z₀ hs_sym))
      · rw [Set.singleton_subset_iff, SetLike.mem_coe, Submonoid.mem_comap, hφ₀_apply,
          ← wreathBaseCollapse_def]
        exact Submonoid.subset_closure (Or.inr rfl)
    have hsingle_mem (z : Z) (t : (Function.End Y)ᵐᵒᵖ) :
        (TransWreath.singleBaseHom (S := (⊤ : Submonoid (Function.End Y)ᵐᵒᵖ))
          (R := (⊤ : Submonoid (Function.End Z)ᵐᵒᵖ)) z ⟨t, trivial⟩).toEndOp ∈ C := by
      let σ : Equiv.Perm Z := Equiv.swap z₀ z
      let r : (⊤ : Submonoid (Function.End Z)ᵐᵒᵖ)ˣ :=
        { val := ⟨MulOpposite.op (⇑σ : Function.End Z), trivial⟩
          inv := ⟨MulOpposite.op (⇑σ.symm : Function.End Z), trivial⟩
          val_inv := Subtype.ext (MulOpposite.unop_injective (funext σ.symm_apply_apply))
          inv_val := Subtype.ext (MulOpposite.unop_injective (funext σ.apply_symm_apply)) }
      have hconj := TransWreath.topHom_inv_mul_singleBaseHom_mul_topHom
        (S := (⊤ : Submonoid (Function.End Y)ᵐᵒᵖ)) r z₀ ⟨t, trivial⟩
      have hr_z₀ : r.1.1.unop z₀ = z := Equiv.swap_apply_left z₀ z
      rw [hr_z₀] at hconj
      have hmap := congrArg TransWreath.toEndOp hconj
      rw [map_mul, map_mul] at hmap
      rw [← hmap]
      refine C.mul_mem (C.mul_mem ?_ ?_) ?_
      · exact Submonoid.subset_closure (Or.inl (topHom_top_toEndOp_mem_sym
          (mem_symSubmonoid_iff_bijective.mpr σ.symm.bijective)))
      · have ht : t ∈ C.comap φ₀ := by rw [hcomap_top]; trivial
        exact ht
      · exact Submonoid.subset_closure (Or.inl (topHom_top_toEndOp_mem_sym
          (mem_symSubmonoid_iff_bijective.mpr σ.bijective)))
    have hbase_mem (b : Z → (⊤ : Submonoid (Function.End Y)ᵐᵒᵖ)) :
        (TransWreath.baseHom (R := (⊤ : Submonoid (Function.End Z)ᵐᵒᵖ)) b).toEndOp ∈ C := by
      suffices ∀ s : Finset Z,
          (TransWreath.baseHom (R := (⊤ : Submonoid (Function.End Z)ᵐᵒᵖ))
            (fun z ↦ if z ∈ s then b z else 1)).toEndOp ∈ C by
        simpa using this Finset.univ
      intro s
      induction s using Finset.induction_on with
      | empty =>
        have h1 : (fun _ : Z ↦ (1 : (⊤ : Submonoid (Function.End Y)ᵐᵒᵖ))) = 1 := rfl
        simp only [Finset.notMem_empty, ↓reduceIte, h1, map_one]
        exact C.one_mem
      | @insert z' s hz' ih =>
        have hsplit : (fun z : Z ↦ if z ∈ insert z' s then b z else 1) =
            Pi.mulSingle z' (b z') * (fun z : Z ↦ if z ∈ s then b z else 1) := by
          funext z
          by_cases hz : z = z'
          · subst hz
            simp [hz']
          · simp [hz]
        rw [hsplit, map_mul, map_mul, ← TransWreath.singleBaseHom_eq_baseHom_mulSingle]
        exact C.mul_mem (hsingle_mem z' (b z').1) ih
    intro f hf
    obtain ⟨w, rfl⟩ := mem_wreathSubmonoid_iff.mp hf
    let w' : TransWreath (⊤ : Submonoid (Function.End Y)ᵐᵒᵖ)
        (⊤ : Submonoid (Function.End Z)ᵐᵒᵖ) := ⟨w.base, ⟨w.top.1, trivial⟩⟩
    have hw' : w.toEndOp = w'.toEndOp := rfl
    rw [hw', ← TransWreath.baseHom_base_mul_topHom_top w', map_mul]
    exact C.mul_mem (hbase_mem w.base)
      (Submonoid.subset_closure (Or.inl (topHom_top_toEndOp_mem_sym w.top.2)))

/-- For any type $Y$, finite $Z$, and distinct $z_0 \neq z_1$ in $Z$, adjoining the single block
collapse `wreathTopCollapse Y z₀ z₁` to $\mathrm{S}(Y) \wr \mathrm{S}(Z)$ generates
$\mathrm{S}(Y) \wr \mathrm{T}(Z)$. -/
theorem closure_wreathSubmonoid_sym_union_topCollapse (Y : Type*) {Z : Type*} [Finite Z]
    {z₀ z₁ : Z} (hz : z₀ ≠ z₁) :
    Submonoid.closure
      ((wreathSubmonoid (symSubmonoid Y) (symSubmonoid Z) : Set (Function.End (Y × Z))ᵐᵒᵖ) ∪
        {(wreathTopCollapse Y z₀ z₁).toEndOp}) =
      wreathSubmonoid (symSubmonoid Y) (⊤ : Submonoid (Function.End Z)ᵐᵒᵖ) := by
  let G : Submonoid (Function.End (Y × Z))ᵐᵒᵖ :=
    wreathSubmonoid (symSubmonoid Y) (symSubmonoid Z)
  let C : Submonoid (Function.End (Y × Z))ᵐᵒᵖ :=
    Submonoid.closure ((G : Set (Function.End (Y × Z))ᵐᵒᵖ) ∪
      {(wreathTopCollapse Y z₀ z₁).toEndOp})
  refine le_antisymm ?_ ?_
  · rw [Submonoid.closure_le]
    refine Set.union_subset (wreathSubmonoid_mono le_rfl le_top) ?_
    rw [Set.singleton_subset_iff, SetLike.mem_coe, mem_wreathSubmonoid_iff]
    exact ⟨⟨1, (wreathTopCollapse Y z₀ z₁).top⟩, rfl⟩
  · let ψ : (Function.End Z)ᵐᵒᵖ →* (Function.End (Y × Z))ᵐᵒᵖ :=
      TransWreath.toEndOp.comp
        ((TransWreath.topHom (S := (⊤ : Submonoid (Function.End Y)ᵐᵒᵖ))
          (R := (⊤ : Submonoid (Function.End Z)ᵐᵒᵖ))).comp
          (Submonoid.topEquiv.symm.toMonoidHom))
    have hψ_apply (t : (Function.End Z)ᵐᵒᵖ) :
        ψ t = (TransWreath.topHom (S := (⊤ : Submonoid (Function.End Y)ᵐᵒᵖ))
          (R := (⊤ : Submonoid (Function.End Z)ᵐᵒᵖ)) ⟨t, trivial⟩).toEndOp := rfl
    have hcomap_top : C.comap ψ = ⊤ := by
      rw [eq_top_iff, ← closure_isUnit_union_collapseEnd_eq_top hz, Submonoid.closure_le]
      refine Set.union_subset (fun r hr ↦ ?_) ?_
      · rw [SetLike.mem_coe, Submonoid.mem_comap, hψ_apply]
        have hr_sym : r ∈ symSubmonoid Z := by rwa [symSubmonoid_def]
        exact Submonoid.subset_closure (Or.inl (topHom_top_toEndOp_mem_sym hr_sym))
      · rw [Set.singleton_subset_iff, SetLike.mem_coe, Submonoid.mem_comap, hψ_apply,
          ← wreathTopCollapse_def]
        exact Submonoid.subset_closure (Or.inr rfl)
    intro f hf
    obtain ⟨w, rfl⟩ := mem_wreathSubmonoid_iff.mp hf
    let w' : TransWreath (⊤ : Submonoid (Function.End Y)ᵐᵒᵖ)
        (⊤ : Submonoid (Function.End Z)ᵐᵒᵖ) :=
      ⟨fun z ↦ ⟨(w.base z).1, trivial⟩, w.top⟩
    have hw' : w.toEndOp = w'.toEndOp := rfl
    rw [hw', ← TransWreath.baseHom_base_mul_topHom_top w', map_mul]
    refine C.mul_mem ?_ ?_
    · refine Submonoid.subset_closure (Or.inl (mem_wreathSubmonoid_iff.mpr ?_))
      exact ⟨TransWreath.baseHom (R := symSubmonoid Z) w.base, rfl⟩
    · have ht : w.top.1 ∈ C.comap ψ := by rw [hcomap_top]; trivial
      exact ht

/-- For finite $Y$ and $Z$, distinct $y_0 \neq y_1$ in $Y$, $z_0 \in Z$, and distinct
$z_1 \neq z_2$ in $Z$, adjoining `wreathBaseCollapse y₀ y₁ z₀` and `wreathTopCollapse Y z₁ z₂` to
$\mathrm{S}(Y) \wr \mathrm{S}(Z)$ generates $\mathrm{T}(Y) \wr \mathrm{T}(Z)$. -/
theorem closure_wreathSubmonoid_sym_union_baseCollapse_topCollapse {Y Z : Type*}
    [Finite Y] [Finite Z] {y₀ y₁ : Y} (hy : y₀ ≠ y₁) (z₀ : Z) {z₁ z₂ : Z} (hz : z₁ ≠ z₂) :
    Submonoid.closure
      ((wreathSubmonoid (symSubmonoid Y) (symSubmonoid Z) : Set (Function.End (Y × Z))ᵐᵒᵖ) ∪
        {(wreathBaseCollapse y₀ y₁ z₀).toEndOp, (wreathTopCollapse Y z₁ z₂).toEndOp}) =
      wreathSubmonoid (⊤ : Submonoid (Function.End Y)ᵐᵒᵖ) (⊤ : Submonoid (Function.End Z)ᵐᵒᵖ) := by
  let G : Set (Function.End (Y × Z))ᵐᵒᵖ :=
    (wreathSubmonoid (symSubmonoid Y) (symSubmonoid Z) : Set (Function.End (Y × Z))ᵐᵒᵖ)
  let α : (Function.End (Y × Z))ᵐᵒᵖ := (wreathBaseCollapse y₀ y₁ z₀).toEndOp
  let β : (Function.End (Y × Z))ᵐᵒᵖ := (wreathTopCollapse Y z₁ z₂).toEndOp
  refine le_antisymm ?_ ?_
  · rw [Submonoid.closure_le]
    refine Set.union_subset (wreathSubmonoid_mono le_top le_top) ?_
    rintro x (rfl | rfl)
    · exact mem_wreathSubmonoid_iff.mpr ⟨wreathBaseCollapse y₀ y₁ z₀, rfl⟩
    · exact mem_wreathSubmonoid_iff.mpr ⟨wreathTopCollapse Y z₁ z₂, rfl⟩
  · intro f hf
    obtain ⟨w, rfl⟩ := mem_wreathSubmonoid_iff.mp hf
    rw [← TransWreath.baseHom_base_mul_topHom_top w, map_mul]
    refine Submonoid.mul_mem _ ?_ ?_
    · have hmem : (TransWreath.baseHom w.base).toEndOp ∈
          wreathSubmonoid (⊤ : Submonoid (Function.End Y)ᵐᵒᵖ) (symSubmonoid Z) :=
        mem_wreathSubmonoid_iff.mpr ⟨⟨w.base, 1⟩, rfl⟩
      rw [← closure_wreathSubmonoid_sym_union_baseCollapse hy z₀] at hmem
      refine Submonoid.closure_mono (Set.union_subset_union_right G ?_) hmem
      exact Set.singleton_subset_iff.mpr (Or.inl rfl)
    · have hmem : (TransWreath.topHom w.top).toEndOp ∈
          wreathSubmonoid (symSubmonoid Y) (⊤ : Submonoid (Function.End Z)ᵐᵒᵖ) :=
        mem_wreathSubmonoid_iff.mpr ⟨⟨1, w.top⟩, rfl⟩
      rw [← closure_wreathSubmonoid_sym_union_topCollapse Y hz] at hmem
      refine Submonoid.closure_mono (Set.union_subset_union_right G ?_) hmem
      exact Set.singleton_subset_iff.mpr (Or.inr rfl)

/-- For $2 \le n$ and $1 \le m$, adjoining `wreathAlphaEnd hn hm` to
$\mathrm{S}(\mathrm{Fin}\ n) \wr \mathrm{S}(\mathrm{Fin}\ m)$ generates
$\mathrm{T}(\mathrm{Fin}\ n) \wr \mathrm{S}(\mathrm{Fin}\ m)$. -/
theorem closure_wreathSubmonoid_sym_union_wreathAlphaEnd {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m) :
    Submonoid.closure
      ((wreathSubmonoid (symSubmonoid (Fin n)) (symSubmonoid (Fin m)) :
          Set (Function.End (Fin n × Fin m))ᵐᵒᵖ) ∪ {wreathAlphaEnd hn hm}) =
      wreathSubmonoid (⊤ : Submonoid (Function.End (Fin n))ᵐᵒᵖ) (symSubmonoid (Fin m)) := by
  have hy : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := Fin.ne_of_val_ne (by simp)
  rw [wreathAlphaEnd_eq_toEndOp]
  exact closure_wreathSubmonoid_sym_union_baseCollapse hy (⟨0, by omega⟩ : Fin m)

/-- For any $n$ and $2 \le m$, adjoining `wreathBetaEnd n hm` to
$\mathrm{S}(\mathrm{Fin}\ n) \wr \mathrm{S}(\mathrm{Fin}\ m)$ generates
$\mathrm{S}(\mathrm{Fin}\ n) \wr \mathrm{T}(\mathrm{Fin}\ m)$. -/
theorem closure_wreathSubmonoid_sym_union_wreathBetaEnd (n : ℕ) {m : ℕ} (hm : 2 ≤ m) :
    Submonoid.closure
      ((wreathSubmonoid (symSubmonoid (Fin n)) (symSubmonoid (Fin m)) :
          Set (Function.End (Fin n × Fin m))ᵐᵒᵖ) ∪ {wreathBetaEnd n hm}) =
      wreathSubmonoid (symSubmonoid (Fin n)) (⊤ : Submonoid (Function.End (Fin m))ᵐᵒᵖ) := by
  have hz : (⟨0, by omega⟩ : Fin m) ≠ ⟨1, by omega⟩ := Fin.ne_of_val_ne (by simp)
  rw [wreathBetaEnd_eq_toEndOp]
  exact closure_wreathSubmonoid_sym_union_topCollapse (Fin n) hz

/-- For $2 \le n$ and $2 \le m$, adjoining both `wreathAlphaEnd` and `wreathBetaEnd` to
$\mathrm{S}(\mathrm{Fin}\ n) \wr \mathrm{S}(\mathrm{Fin}\ m)$ generates
$\mathrm{T}(\mathrm{Fin}\ n) \wr \mathrm{T}(\mathrm{Fin}\ m)$. -/
theorem closure_wreathSubmonoid_sym_union_wreathAlphaEnd_wreathBetaEnd {n m : ℕ}
    (hn : 2 ≤ n) (hm : 2 ≤ m) :
    Submonoid.closure
      ((wreathSubmonoid (symSubmonoid (Fin n)) (symSubmonoid (Fin m)) :
          Set (Function.End (Fin n × Fin m))ᵐᵒᵖ) ∪
        {wreathAlphaEnd hn (Nat.one_le_of_lt hm), wreathBetaEnd n hm}) =
      wreathSubmonoid (⊤ : Submonoid (Function.End (Fin n))ᵐᵒᵖ)
        (⊤ : Submonoid (Function.End (Fin m))ᵐᵒᵖ) := by
  have hy : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := Fin.ne_of_val_ne (by simp)
  have hz : (⟨0, by omega⟩ : Fin m) ≠ ⟨1, by omega⟩ := Fin.ne_of_val_ne (by simp)
  rw [wreathAlphaEnd_eq_toEndOp, wreathBetaEnd_eq_toEndOp]
  exact closure_wreathSubmonoid_sym_union_baseCollapse_topCollapse hy (⟨0, by omega⟩ : Fin m) hz

private lemma submonoid_eq_of_map_injective {A B : Type*} [Monoid A] [Monoid B]
    {f : A →* B} (hf : Function.Injective f) {H₁ H₂ : Submonoid A}
    (h : H₁.map f = H₂.map f) : H₁ = H₂ := by
  ext x
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · obtain ⟨y, hy, hyx⟩ := Submonoid.mem_map.mp (h ▸ Submonoid.mem_map_of_mem f hx)
    exact hf hyx ▸ hy
  · obtain ⟨y, hy, hyx⟩ := Submonoid.mem_map.mp (h.symm ▸ Submonoid.mem_map_of_mem f hx)
    exact hf hyx ▸ hy

private lemma map_closure_eq_iff_of_injective {A B : Type*} [Monoid A] [Monoid B]
    (f : A →* B) (hf : Function.Injective f) (S : Set A) (H : Submonoid A) :
    Submonoid.closure S = H ↔ Submonoid.closure (f '' S) = H.map f := by
  rw [← MonoidHom.map_mclosure]
  exact ⟨fun h ↦ congrArg (Submonoid.map f) h, submonoid_eq_of_map_injective hf⟩

private lemma image_toEndOp_sym_eq {Y Z : Type*} :
    TransWreath.toEndOp ''
      {w : TransWreath (⊤ : Submonoid (Function.End Y)ᵐᵒᵖ)
          (⊤ : Submonoid (Function.End Z)ᵐᵒᵖ) |
        (∀ z, (w.base z).1 ∈ symSubmonoid Y) ∧ w.top.1 ∈ symSubmonoid Z} =
      (wreathSubmonoid (symSubmonoid Y) (symSubmonoid Z) :
        Set (Function.End (Y × Z))ᵐᵒᵖ) := by
  ext f
  simp only [Set.mem_image, Set.mem_ofPred_eq, SetLike.mem_coe, mem_wreathSubmonoid_iff]
  exact ⟨fun ⟨w, ⟨hb, ht⟩, hwf⟩ ↦ ⟨⟨fun z ↦ ⟨(w.base z).1, hb z⟩, ⟨w.top.1, ht⟩⟩, hwf⟩,
    fun ⟨w, hwf⟩ ↦ ⟨⟨fun z ↦ ⟨(w.base z).1, trivial⟩, ⟨w.top.1, trivial⟩⟩,
      ⟨fun z ↦ (w.base z).2, w.top.2⟩, hwf⟩⟩

/-- Generation identity in `TransWreath` corresponding to adjoining `wreathAlpha hn hm` to the
embedded copy of $\mathrm{S}(\mathrm{Fin}\ n) \wr \mathrm{S}(\mathrm{Fin}\ m)$. -/
theorem closure_transWreath_sym_union_wreathAlpha {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m) :
    Submonoid.closure
      ({w : TransWreath (⊤ : Submonoid (Function.End (Fin n))ᵐᵒᵖ)
          (⊤ : Submonoid (Function.End (Fin m))ᵐᵒᵖ) |
          (∀ z, (w.base z).1 ∈ symSubmonoid (Fin n)) ∧ w.top.1 ∈ symSubmonoid (Fin m)} ∪
        {wreathAlpha hn hm}) =
      { carrier := {w | w.top.1 ∈ symSubmonoid (Fin m)}
        one_mem' := (symSubmonoid (Fin m)).one_mem
        mul_mem' := fun hw₁ hw₂ ↦ (symSubmonoid (Fin m)).mul_mem hw₁ hw₂ } := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  rw [map_closure_eq_iff_of_injective TransWreath.toEndOp TransWreath.toEndOp_injective,
    Set.image_union, Set.image_singleton, image_toEndOp_sym_eq]
  have hmap_rhs :
      Submonoid.map TransWreath.toEndOp
        { carrier := {w : TransWreath (⊤ : Submonoid (Function.End (Fin n))ᵐᵒᵖ)
            (⊤ : Submonoid (Function.End (Fin m))ᵐᵒᵖ) | w.top.1 ∈ symSubmonoid (Fin m)}
          one_mem' := (symSubmonoid (Fin m)).one_mem
          mul_mem' := fun hw₁ hw₂ ↦ (symSubmonoid (Fin m)).mul_mem hw₁ hw₂ } =
        wreathSubmonoid (⊤ : Submonoid (Function.End (Fin n))ᵐᵒᵖ) (symSubmonoid (Fin m)) := by
    ext f
    simp only [Submonoid.mem_map, Submonoid.mem_mk, Subsemigroup.mem_mk, Set.mem_ofPred_eq,
      mem_wreathSubmonoid_iff]
    exact ⟨fun ⟨w, ht, hwf⟩ ↦ ⟨⟨w.base, ⟨w.top.1, ht⟩⟩, hwf⟩,
      fun ⟨w, hwf⟩ ↦ ⟨⟨w.base, ⟨w.top.1, trivial⟩⟩, w.top.2, hwf⟩⟩
  rw [hmap_rhs, ← wreathAlphaEnd_def]
  exact closure_wreathSubmonoid_sym_union_wreathAlphaEnd hn hm

/-- Generation identity in `TransWreath` corresponding to adjoining `wreathBeta n hm` for $1 \le n$
and $2 \le m$. -/
theorem closure_transWreath_sym_union_wreathBeta {n m : ℕ} (hn : 1 ≤ n) (hm : 2 ≤ m) :
    Submonoid.closure
      ({w : TransWreath (⊤ : Submonoid (Function.End (Fin n))ᵐᵒᵖ)
          (⊤ : Submonoid (Function.End (Fin m))ᵐᵒᵖ) |
          (∀ z, (w.base z).1 ∈ symSubmonoid (Fin n)) ∧ w.top.1 ∈ symSubmonoid (Fin m)} ∪
        {wreathBeta n hm}) =
      { carrier := {w | ∀ z, (w.base z).1 ∈ symSubmonoid (Fin n)}
        one_mem' := fun _ ↦ (symSubmonoid (Fin n)).one_mem
        mul_mem' := fun hw₁ hw₂ z ↦ (symSubmonoid (Fin n)).mul_mem (hw₁ z) (hw₂ _) } := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  rw [map_closure_eq_iff_of_injective TransWreath.toEndOp TransWreath.toEndOp_injective,
    Set.image_union, Set.image_singleton, image_toEndOp_sym_eq]
  have hmap_rhs :
      Submonoid.map TransWreath.toEndOp
        { carrier := {w : TransWreath (⊤ : Submonoid (Function.End (Fin n))ᵐᵒᵖ)
            (⊤ : Submonoid (Function.End (Fin m))ᵐᵒᵖ) | ∀ z, (w.base z).1 ∈ symSubmonoid (Fin n)}
          one_mem' := fun _ ↦ (symSubmonoid (Fin n)).one_mem
          mul_mem' := fun hw₁ hw₂ z ↦ (symSubmonoid (Fin n)).mul_mem (hw₁ z) (hw₂ _) } =
        wreathSubmonoid (symSubmonoid (Fin n)) (⊤ : Submonoid (Function.End (Fin m))ᵐᵒᵖ) := by
    ext f
    simp only [Submonoid.mem_map, Submonoid.mem_mk, Subsemigroup.mem_mk, Set.mem_ofPred_eq,
      mem_wreathSubmonoid_iff]
    exact ⟨fun ⟨w, hb, hwf⟩ ↦ ⟨⟨fun z ↦ ⟨(w.base z).1, hb z⟩, w.top⟩, hwf⟩,
      fun ⟨w, hwf⟩ ↦ ⟨⟨fun z ↦ ⟨(w.base z).1, trivial⟩, w.top⟩, fun z ↦ (w.base z).2, hwf⟩⟩
  rw [hmap_rhs, ← wreathBetaEnd_def]
  exact closure_wreathSubmonoid_sym_union_wreathBetaEnd n hm

/-- Generation identity in `TransWreath` corresponding to adjoining `wreathAlpha` and `wreathBeta`
for $2 \le n$ and $2 \le m$. -/
theorem closure_transWreath_sym_union_wreathAlpha_wreathBeta {n m : ℕ}
    (hn : 2 ≤ n) (hm : 2 ≤ m) :
    Submonoid.closure
      ({w : TransWreath (⊤ : Submonoid (Function.End (Fin n))ᵐᵒᵖ)
          (⊤ : Submonoid (Function.End (Fin m))ᵐᵒᵖ) |
          (∀ z, (w.base z).1 ∈ symSubmonoid (Fin n)) ∧ w.top.1 ∈ symSubmonoid (Fin m)} ∪
        {wreathAlpha hn (Nat.one_le_of_lt hm), wreathBeta n hm}) = ⊤ := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  rw [map_closure_eq_iff_of_injective TransWreath.toEndOp TransWreath.toEndOp_injective,
    Set.image_union, Set.image_insert_eq, Set.image_singleton, image_toEndOp_sym_eq,
    ← MonoidHom.mrange_eq_map, ← wreathSubmonoid_def, ← wreathAlphaEnd_def, ← wreathBetaEnd_def]
  exact closure_wreathSubmonoid_sym_union_wreathAlphaEnd_wreathBetaEnd hn hm

end WreathGenerators

/-! ### 3. Kernel Obstruction and Relative Ranks of Wreath Products -/

section KernelObstructionAndWreathRelRank

private lemma mem_or_exists_prefix_of_mem_closure_union_singleton {A : Type*} [Monoid A]
    {H : Submonoid A} {γ x : A}
    (hx : x ∈ Submonoid.closure ((H : Set A) ∪ {γ})) :
    x ∈ H ∨ ∃ g ∈ H, ∃ w ∈ Submonoid.closure ((H : Set A) ∪ {γ}), x = g * γ * w := by
  refine Submonoid.closure_induction ?_ ?_ ?_ hx
  · rintro u (hu | rfl)
    · exact Or.inl hu
    · exact Or.inr ⟨1, H.one_mem, 1, Submonoid.one_mem _, by simp⟩
  · exact Or.inl H.one_mem
  · rintro a b _ hb (haH | ⟨g, hg, w, hw, rfl⟩) ihb
    · rcases ihb with hbH | ⟨g, hg, w, hw, rfl⟩
      · exact Or.inl (H.mul_mem haH hbH)
      · exact Or.inr ⟨a * g, H.mul_mem haH hg, w, hw, by simp [mul_assoc]⟩
    · exact Or.inr ⟨g, hg, w * b, Submonoid.mul_mem _ hw hb, by simp [mul_assoc]⟩

private lemma ker_le_ker_mul_right {X : Type*} (a b : (Function.End X)ᵐᵒᵖ) :
    Setoid.ker a.unop ≤ Setoid.ker (a * b).unop :=
  fun _ _ h ↦ congrArg b.unop h

private lemma wreathBaseCollapse_not_mem_sym {Y Z : Type*} [Nonempty Y] [Finite Y] [Finite Z]
    {y₀ y₁ : Y} (hy : y₀ ≠ y₁) (z₀ : Z) :
    (wreathBaseCollapse y₀ y₁ z₀).toEndOp ∉
      wreathSubmonoid (symSubmonoid Y) (symSubmonoid Z) := by
  intro hmem
  rw [← partitionSymSubmonoid_prodSndPartition, mem_partitionSymSubmonoid_iff,
    mem_symSubmonoid_iff_bijective] at hmem
  have heq : (wreathBaseCollapse y₀ y₁ z₀).toEndOp.unop (y₀, z₀) =
      (wreathBaseCollapse y₀ y₁ z₀).toEndOp.unop (y₁, z₀) := by
    simp [hy.symm]
  exact hy (Prod.mk.inj (hmem.2.1 heq)).1

private lemma wreathTopCollapse_not_mem_sym {Y Z : Type*} [Nonempty Y] [Finite Y] [Finite Z]
    {z₀ z₁ : Z} (hz : z₀ ≠ z₁) :
    (wreathTopCollapse Y z₀ z₁).toEndOp ∉
      wreathSubmonoid (symSubmonoid Y) (symSubmonoid Z) := by
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  intro hmem
  rw [← partitionSymSubmonoid_prodSndPartition, mem_partitionSymSubmonoid_iff,
    mem_symSubmonoid_iff_bijective] at hmem
  have heq : (wreathTopCollapse Y z₀ z₁).toEndOp.unop (y₀, z₀) =
      (wreathTopCollapse Y z₀ z₁).toEndOp.unop (y₀, z₁) := by
    simp [hz.symm]
  exact hz (Prod.mk.inj (hmem.2.1 heq)).2

private lemma wreathBaseCollapse_ker_pair {Y Z : Type*} {y₀ y₁ : Y} (z₀ : Z)
    {p q : Y × Z} (hpq : p ≠ q)
    (hker : (wreathBaseCollapse y₀ y₁ z₀).toEndOp.unop p =
      (wreathBaseCollapse y₀ y₁ z₀).toEndOp.unop q) :
    (p = (y₀, z₀) ∧ q = (y₁, z₀)) ∨ (p = (y₁, z₀) ∧ q = (y₀, z₀)) := by
  rcases p with ⟨y, z⟩
  rcases q with ⟨y', z'⟩
  have hz_eq : z = z' := congrArg Prod.snd hker
  subst hz_eq
  rcases eq_or_ne z z₀ with rfl | hz₀
  · have hy_ne : y ≠ y' := fun h ↦ hpq (Prod.ext h rfl)
    have h1 : (collapseEnd y₀ y₁).unop y = (collapseEnd y₀ y₁).unop y' := by
      simpa using congrArg Prod.fst hker
    rcases eq_or_ne y y₀ with rfl | hy₀
    · have hy'₀ : y' ≠ y := hy_ne.symm
      rw [collapseEnd_unop_self, collapseEnd_unop_of_ne hy'₀] at h1
      exact Or.inl ⟨rfl, Prod.ext h1.symm rfl⟩
    · rcases eq_or_ne y' y₀ with rfl | hy'₀
      · rw [collapseEnd_unop_of_ne hy₀, collapseEnd_unop_self] at h1
        exact Or.inr ⟨Prod.ext h1 rfl, rfl⟩
      · rw [collapseEnd_unop_of_ne hy₀, collapseEnd_unop_of_ne hy'₀] at h1
        exact False.elim (hy_ne h1)
  · have hbase : (wreathBaseCollapse y₀ y₁ z₀).base z = 1 :=
      wreathBaseCollapse_base_of_ne y₀ y₁ hz₀
    have h1 := congrArg Prod.fst hker
    dsimp only [TransWreath.toEndOp_unop_apply] at h1
    rw [hbase] at h1
    exact False.elim (hpq (Prod.ext h1 rfl))

/-- Kernel obstruction for wreath products of finite transformation monoids: when both $Y$ and $Z$
are finite and nontrivial, no single element $\gamma \in \mathrm{T}(Y \times Z)$ can generate
$\mathrm{T}(Y) \wr \mathrm{T}(Z)$ modulo $\mathrm{S}(Y) \wr \mathrm{S}(Z)$. -/
theorem closure_wreathSubmonoid_sym_union_singleton_ne_top_top {Y Z : Type*}
    [Finite Y] [Finite Z] [Nontrivial Y] [Nontrivial Z] (γ : (Function.End (Y × Z))ᵐᵒᵖ) :
    Submonoid.closure
      ((wreathSubmonoid (symSubmonoid Y) (symSubmonoid Z) : Set (Function.End (Y × Z))ᵐᵒᵖ) ∪
        {γ}) ≠
      wreathSubmonoid (⊤ : Submonoid (Function.End Y)ᵐᵒᵖ)
        (⊤ : Submonoid (Function.End Z)ᵐᵒᵖ) := by
  obtain ⟨y₀, y₁, hy⟩ := exists_pair_ne Y
  obtain ⟨z₀, z₁, hz⟩ := exists_pair_ne Z
  let G : Submonoid (Function.End (Y × Z))ᵐᵒᵖ :=
    wreathSubmonoid (symSubmonoid Y) (symSubmonoid Z)
  intro hgen
  have hγM : γ ∈ wreathSubmonoid (⊤ : Submonoid (Function.End Y)ᵐᵒᵖ)
      (⊤ : Submonoid (Function.End Z)ᵐᵒᵖ) :=
    hgen ▸ Submonoid.subset_closure (Or.inr rfl)
  let α : (Function.End (Y × Z))ᵐᵒᵖ := (wreathBaseCollapse y₀ y₁ z₀).toEndOp
  let β : (Function.End (Y × Z))ᵐᵒᵖ := (wreathTopCollapse Y z₀ z₁).toEndOp
  have hα_not_G : α ∉ G := wreathBaseCollapse_not_mem_sym hy z₀
  have hβ_not_G : β ∉ G := wreathTopCollapse_not_mem_sym hz
  have hα_mem : α ∈ Submonoid.closure ((G : Set (Function.End (Y × Z))ᵐᵒᵖ) ∪ {γ}) := by
    change α ∈ Submonoid.closure
      ((wreathSubmonoid (symSubmonoid Y) (symSubmonoid Z) : Set _) ∪ {γ})
    rw [hgen]
    exact mem_wreathSubmonoid_iff.mpr ⟨wreathBaseCollapse y₀ y₁ z₀, rfl⟩
  have hβ_mem : β ∈ Submonoid.closure ((G : Set (Function.End (Y × Z))ᵐᵒᵖ) ∪ {γ}) := by
    change β ∈ Submonoid.closure
      ((wreathSubmonoid (symSubmonoid Y) (symSubmonoid Z) : Set _) ∪ {γ})
    rw [hgen]
    exact mem_wreathSubmonoid_iff.mpr ⟨wreathTopCollapse Y z₀ z₁, rfl⟩
  have hγ_not_G : γ ∉ G := by
    intro hγG
    have hsub : Submonoid.closure ((G : Set (Function.End (Y × Z))ᵐᵒᵖ) ∪ {γ}) ≤ G := by
      rw [Submonoid.closure_le]
      exact Set.union_subset le_rfl (Set.singleton_subset_iff.mpr hγG)
    exact hα_not_G (hsub hα_mem)
  have hγ_not_inj : ¬ Function.Injective γ.unop := by
    intro hinj
    have hbij : Function.Bijective γ.unop := Finite.injective_iff_bijective.mp hinj
    have hγ_sym : γ ∈ wreathSubmonoid (symSubmonoid Y) (symSubmonoid Z) := by
      rw [← partitionSymSubmonoid_prodSndPartition, mem_partitionSymSubmonoid_iff]
      refine ⟨?_, mem_symSubmonoid_iff_bijective.mpr hbij⟩
      rwa [partitionEndMonoid_prodSndPartition]
    exact hγ_not_G hγ_sym
  obtain ⟨u, v, huv_eq, huv_ne⟩ : ∃ u v : Y × Z, γ.unop u = γ.unop v ∧ u ≠ v := by
    simpa [Function.Injective] using hγ_not_inj
  obtain ⟨g, hgG, w, -, hα_fac⟩ :=
    (mem_or_exists_prefix_of_mem_closure_union_singleton hα_mem).resolve_left hα_not_G
  obtain ⟨h, hhG, w', -, hβ_fac⟩ :=
    (mem_or_exists_prefix_of_mem_closure_union_singleton hβ_mem).resolve_left hβ_not_G
  obtain ⟨wg, rfl⟩ := mem_wreathSubmonoid_iff.mp hgG
  obtain ⟨wh, rfl⟩ := mem_wreathSubmonoid_iff.mp hhG
  let g_inv : (Function.End (Y × Z))ᵐᵒᵖ := (wg⁻¹).toEndOp
  let h_inv : (Function.End (Y × Z))ᵐᵒᵖ := (wh⁻¹).toEndOp
  have hg_inv_mul : g_inv * wg.toEndOp = 1 := by
    rw [← map_mul, inv_mul_cancel, map_one]
  have hmul_g_inv : wg.toEndOp * g_inv = 1 := by
    rw [← map_mul, mul_inv_cancel, map_one]
  have hh_inv_mul : h_inv * wh.toEndOp = 1 := by
    rw [← map_mul, inv_mul_cancel, map_one]
  have hg_left_inv (p : Y × Z) : g_inv.unop (wg.toEndOp.unop p) = p :=
    congrArg (fun f : (Function.End (Y × Z))ᵐᵒᵖ ↦ f.unop p) hmul_g_inv
  have hg_right_inv (p : Y × Z) : wg.toEndOp.unop (g_inv.unop p) = p :=
    congrArg (fun f : (Function.End (Y × Z))ᵐᵒᵖ ↦ f.unop p) hg_inv_mul
  have hh_right_inv (p : Y × Z) : wh.toEndOp.unop (h_inv.unop p) = p :=
    congrArg (fun f : (Function.End (Y × Z))ᵐᵒᵖ ↦ f.unop p) hh_inv_mul
  have hγw_eq : γ * w = g_inv * α := by
    calc
      γ * w = 1 * (γ * w) := (one_mul _).symm
      _ = (g_inv * wg.toEndOp) * (γ * w) := by rw [hg_inv_mul]
      _ = g_inv * (wg.toEndOp * γ * w) := by simp [mul_assoc]
      _ = g_inv * α := by rw [← hα_fac]
  have hγw'_eq : γ * w' = h_inv * β := by
    calc
      γ * w' = 1 * (γ * w') := (one_mul _).symm
      _ = (h_inv * wh.toEndOp) * (γ * w') := by rw [hh_inv_mul]
      _ = h_inv * (wh.toEndOp * γ * w') := by simp [mul_assoc]
      _ = h_inv * β := by rw [← hβ_fac]
  have hker_α : Setoid.ker γ.unop ≤ Setoid.ker (g_inv * α).unop :=
    hγw_eq ▸ ker_le_ker_mul_right γ w
  have hker_β : Setoid.ker γ.unop ≤ Setoid.ker (h_inv * β).unop :=
    hγw'_eq ▸ ker_le_ker_mul_right γ w'
  have hginv_uv_ne : g_inv.unop u ≠ g_inv.unop v := fun heq ↦
    huv_ne (by rw [← hg_right_inv u, ← hg_right_inv v, heq])
  have hα_ginv_eq : α.unop (g_inv.unop u) = α.unop (g_inv.unop v) := hker_α huv_eq
  have hγ_pair : γ.unop (wg.toEndOp.unop (y₀, z₀)) = γ.unop (wg.toEndOp.unop (y₁, z₀)) := by
    rcases wreathBaseCollapse_ker_pair z₀ hginv_uv_ne hα_ginv_eq with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · have hu' : u = wg.toEndOp.unop (y₀, z₀) := by rw [← hg_right_inv u, hu]
      have hv' : v = wg.toEndOp.unop (y₁, z₀) := by rw [← hg_right_inv v, hv]
      rwa [← hu', ← hv']
    · have hu' : u = wg.toEndOp.unop (y₁, z₀) := by rw [← hg_right_inv u, hu]
      have hv' : v = wg.toEndOp.unop (y₀, z₀) := by rw [← hg_right_inv v, hv]
      exact (hu' ▸ hv' ▸ huv_eq).symm
  let p₀ : Y × Z := wg.toEndOp.unop (y₀, z₀)
  let p₁ : Y × Z := wg.toEndOp.unop (y₁, z₀)
  have hp_ne : p₀ ≠ p₁ := fun heq ↦
    hy (Prod.mk.inj
      ((hg_left_inv (y₀, z₀)).symm.trans ((congrArg g_inv.unop heq).trans
        (hg_left_inv (y₁, z₀))))).1
  have hhinv_ne : h_inv.unop p₀ ≠ h_inv.unop p₁ := fun heq ↦
    hp_ne ((hh_right_inv p₀).symm.trans ((congrArg wh.toEndOp.unop heq).trans (hh_right_inv p₁)))
  have hβ_eq : β.unop (h_inv.unop p₀) = β.unop (h_inv.unop p₁) := hker_β hγ_pair
  have hfibr_fst : (h_inv.unop p₀).1 = (h_inv.unop p₁).1 := by
    have hfst := congrArg Prod.fst hβ_eq
    exact hfst
  have hfibr_snd_ne : (h_inv.unop p₀).2 ≠ (h_inv.unop p₁).2 := fun hsnd ↦
    hhinv_ne (Prod.ext hfibr_fst hsnd)
  have hfibr_snd_eq : (h_inv.unop p₀).2 = (h_inv.unop p₁).2 := by
    have hcomp0 : h_inv.unop p₀ = (wg * wh⁻¹).toEndOp.unop (y₀, z₀) := by
      rw [map_mul]; rfl
    have hcomp1 : h_inv.unop p₁ = (wg * wh⁻¹).toEndOp.unop (y₁, z₀) := by
      rw [map_mul]; rfl
    rw [hcomp0, hcomp1, TransWreath.toEndOp_unop_apply, TransWreath.toEndOp_unop_apply]
  exact hfibr_snd_ne hfibr_snd_eq

/-- For $2 \le n$ and $2 \le m$, no single transformation $\gamma$ generates
$\mathrm{T}(\mathrm{Fin}\ n) \wr \mathrm{T}(\mathrm{Fin}\ m)$ modulo
$\mathrm{S}(\mathrm{Fin}\ n) \wr \mathrm{S}(\mathrm{Fin}\ m)$. -/
theorem closure_wreathSubmonoid_fin_sym_union_singleton_ne_top_top {n m : ℕ}
    (hn : 2 ≤ n) (hm : 2 ≤ m) (γ : (Function.End (Fin n × Fin m))ᵐᵒᵖ) :
    Submonoid.closure
      ((wreathSubmonoid (symSubmonoid (Fin n)) (symSubmonoid (Fin m)) :
          Set (Function.End (Fin n × Fin m))ᵐᵒᵖ) ∪ {γ}) ≠
      wreathSubmonoid (⊤ : Submonoid (Function.End (Fin n))ᵐᵒᵖ)
        (⊤ : Submonoid (Function.End (Fin m))ᵐᵒᵖ) := by
  have : Nontrivial (Fin n) := ⟨⟨0, by omega⟩, ⟨1, by omega⟩, Fin.ne_of_val_ne (by simp)⟩
  have : Nontrivial (Fin m) := ⟨⟨0, by omega⟩, ⟨1, by omega⟩, Fin.ne_of_val_ne (by simp)⟩
  exact closure_wreathSubmonoid_sym_union_singleton_ne_top_top γ

/-- For finite $Y$ and $Z$ with $Y$ nonempty, the unit submonoid of
$\mathrm{T}(Y) \wr \mathrm{T}(Z)$ is the pullback of $\mathrm{S}(Y) \wr \mathrm{S}(Z)$. -/
theorem isUnit_submonoid_wreathSubmonoid_top_top_eq {Y Z : Type*} [Nonempty Y]
    [Finite Y] [Finite Z] :
    IsUnit.submonoid
      (wreathSubmonoid (⊤ : Submonoid (Function.End Y)ᵐᵒᵖ)
        (⊤ : Submonoid (Function.End Z)ᵐᵒᵖ)) =
      (wreathSubmonoid (symSubmonoid Y) (symSubmonoid Z)).comap
        (wreathSubmonoid (⊤ : Submonoid (Function.End Y)ᵐᵒᵖ)
          (⊤ : Submonoid (Function.End Z)ᵐᵒᵖ)).subtype := by
  let P := Setoid.prodSndPartition Y Z
  have hP : Setoid.IsPartition P := (Setoid.isUniformPartition_prodSndPartition (Y := Y) (Z := Z)).1
  let e : partitionEndMonoid P ≃*
      wreathSubmonoid (⊤ : Submonoid (Function.End Y)ᵐᵒᵖ)
        (⊤ : Submonoid (Function.End Z)ᵐᵒᵖ) :=
    MulEquiv.submonoidCongr partitionEndMonoid_prodSndPartition
  ext x
  have hx : (x : (Function.End (Y × Z))ᵐᵒᵖ) = (e.symm x : (Function.End (Y × Z))ᵐᵒᵖ) := rfl
  have hunit : IsUnit x ↔ IsUnit (e.symm x) :=
    ⟨fun h ↦ h.map e.symm.toMonoidHom, fun h ↦ by simpa using h.map e.toMonoidHom⟩
  rw [IsUnit.mem_submonoid_iff, hunit, ← IsUnit.mem_submonoid_iff,
    isUnit_submonoid_partitionEndMonoid_eq hP, Submonoid.mem_comap, Submonoid.mem_comap,
    Submonoid.coe_subtype, Submonoid.coe_subtype, ← partitionSymSubmonoid_prodSndPartition, hx]

/-- For finite $Y$ and $Z$ with $Y$ nonempty, the unit submonoid of
$\mathrm{T}(Y) \wr \mathrm{S}(Z)$ is the pullback of $\mathrm{S}(Y) \wr \mathrm{S}(Z)$. -/
theorem isUnit_submonoid_wreathSubmonoid_top_sym_eq {Y Z : Type*} [Nonempty Y]
    [Finite Y] [Finite Z] :
    IsUnit.submonoid
      (wreathSubmonoid (⊤ : Submonoid (Function.End Y)ᵐᵒᵖ) (symSubmonoid Z)) =
      (wreathSubmonoid (symSubmonoid Y) (symSubmonoid Z)).comap
        (wreathSubmonoid (⊤ : Submonoid (Function.End Y)ᵐᵒᵖ) (symSubmonoid Z)).subtype := by
  let P := Setoid.prodSndPartition Y Z
  have hP : Setoid.IsPartition P := (Setoid.isUniformPartition_prodSndPartition (Y := Y) (Z := Z)).1
  let e : partitionSigmaMonoid P ≃*
      wreathSubmonoid (⊤ : Submonoid (Function.End Y)ᵐᵒᵖ) (symSubmonoid Z) :=
    MulEquiv.submonoidCongr partitionSigmaMonoid_prodSndPartition
  ext x
  have hx : (x : (Function.End (Y × Z))ᵐᵒᵖ) = (e.symm x : (Function.End (Y × Z))ᵐᵒᵖ) := rfl
  have hunit : IsUnit x ↔ IsUnit (e.symm x) :=
    ⟨fun h ↦ h.map e.symm.toMonoidHom, fun h ↦ by simpa using h.map e.toMonoidHom⟩
  rw [IsUnit.mem_submonoid_iff, hunit, ← IsUnit.mem_submonoid_iff,
    isUnit_submonoid_partitionSigmaMonoid_eq hP, Submonoid.mem_comap, Submonoid.mem_comap,
    Submonoid.coe_subtype, Submonoid.coe_subtype, ← partitionSymSubmonoid_prodSndPartition, hx]

/-- For finite $Y$ and $Z$ with $Y$ nonempty, the unit submonoid of
$\mathrm{S}(Y) \wr \mathrm{T}(Z)$ is the pullback of $\mathrm{S}(Y) \wr \mathrm{S}(Z)$. -/
theorem isUnit_submonoid_wreathSubmonoid_sym_top_eq {Y Z : Type*} [Nonempty Y]
    [Finite Y] [Finite Z] :
    IsUnit.submonoid
      (wreathSubmonoid (symSubmonoid Y) (⊤ : Submonoid (Function.End Z)ᵐᵒᵖ)) =
      (wreathSubmonoid (symSubmonoid Y) (symSubmonoid Z)).comap
        (wreathSubmonoid (symSubmonoid Y) (⊤ : Submonoid (Function.End Z)ᵐᵒᵖ)).subtype := by
  let P := Setoid.prodSndPartition Y Z
  have hP : Setoid.IsPartition P := (Setoid.isUniformPartition_prodSndPartition (Y := Y) (Z := Z)).1
  let e : partitionGammaMonoid P ≃*
      wreathSubmonoid (symSubmonoid Y) (⊤ : Submonoid (Function.End Z)ᵐᵒᵖ) :=
    MulEquiv.submonoidCongr partitionGammaMonoid_prodSndPartition
  ext x
  have hx : (x : (Function.End (Y × Z))ᵐᵒᵖ) = (e.symm x : (Function.End (Y × Z))ᵐᵒᵖ) := rfl
  have hunit : IsUnit x ↔ IsUnit (e.symm x) :=
    ⟨fun h ↦ h.map e.symm.toMonoidHom, fun h ↦ by simpa using h.map e.toMonoidHom⟩
  rw [IsUnit.mem_submonoid_iff, hunit, ← IsUnit.mem_submonoid_iff,
    isUnit_submonoid_partitionGammaMonoid_eq hP, Submonoid.mem_comap, Submonoid.mem_comap,
    Submonoid.coe_subtype, Submonoid.coe_subtype, ← partitionSymSubmonoid_prodSndPartition, hx]

private lemma image_subtype_comap_eq {A : Type*} [Monoid A] {G M : Submonoid A} (hGM : G ≤ M) :
    M.subtype '' ((G.comap M.subtype : Submonoid M) : Set M) = (G : Set A) := by
  ext f
  simp only [Set.mem_image, SetLike.mem_coe, Submonoid.mem_comap, Submonoid.coe_subtype]
  exact ⟨fun ⟨x, hx, hxf⟩ ↦ hxf ▸ hx, fun hf ↦ ⟨⟨f, hGM hf⟩, hf, rfl⟩⟩

/-- For finite nontrivial $Y$ and $Z$, the relative rank of $\mathrm{T}(Y) \wr \mathrm{T}(Z)$ modulo
$\mathrm{S}(Y) \wr \mathrm{S}(Z)$ equals $2$. -/
theorem relRank_wreathSubmonoid_top_top_eq_two_of_nontrivial {Y Z : Type*}
    [Finite Y] [Finite Z] [Nontrivial Y] [Nontrivial Z] :
    Monoid.relRank
      (wreathSubmonoid (⊤ : Submonoid (Function.End Y)ᵐᵒᵖ)
        (⊤ : Submonoid (Function.End Z)ᵐᵒᵖ))
      ((wreathSubmonoid (symSubmonoid Y) (symSubmonoid Z)).comap
        (wreathSubmonoid (⊤ : Submonoid (Function.End Y)ᵐᵒᵖ)
          (⊤ : Submonoid (Function.End Z)ᵐᵒᵖ)).subtype :
        Set (wreathSubmonoid (⊤ : Submonoid (Function.End Y)ᵐᵒᵖ)
          (⊤ : Submonoid (Function.End Z)ᵐᵒᵖ))) = 2 := by
  classical
  obtain ⟨y₀, y₁, hy⟩ := exists_pair_ne Y
  obtain ⟨z₀, z₁, hz⟩ := exists_pair_ne Z
  let M := wreathSubmonoid (⊤ : Submonoid (Function.End Y)ᵐᵒᵖ)
    (⊤ : Submonoid (Function.End Z)ᵐᵒᵖ)
  let G := wreathSubmonoid (symSubmonoid Y) (symSubmonoid Z)
  let U : Set M := (G.comap M.subtype : Set M)
  have hGM : G ≤ M := wreathSubmonoid_mono le_top le_top
  let α' : M := ⟨(wreathBaseCollapse y₀ y₁ z₀).toEndOp, ⟨wreathBaseCollapse y₀ y₁ z₀, rfl⟩⟩
  let β' : M := ⟨(wreathTopCollapse Y z₀ z₁).toEndOp, ⟨wreathTopCollapse Y z₀ z₁, rfl⟩⟩
  have hle : Monoid.relRank M U ≤ 2 := by
    let V : Finset M := {α', β'}
    have hVgen : Submonoid.closure ((V : Set M) ∪ U) = ⊤ := by
      refine submonoid_eq_of_map_injective (f := M.subtype) Subtype.val_injective ?_
      rw [MonoidHom.map_mclosure, ← MonoidHom.mrange_eq_map, Submonoid.mrange_subtype,
        Set.image_union, Set.union_comm, image_subtype_comap_eq hGM]
      have himgV : M.subtype '' (V : Set M) =
          {(wreathBaseCollapse y₀ y₁ z₀).toEndOp, (wreathTopCollapse Y z₀ z₁).toEndOp} := by
        simp [V, α', β']
      rw [himgV]
      exact closure_wreathSubmonoid_sym_union_baseCollapse_topCollapse hy z₀ hz
    exact (Monoid.relRank_le hVgen).trans Finset.card_le_two
  suffices hnot1 : ¬ Monoid.relRank M U ≤ 1 from Nat.le_antisymm hle (Nat.lt_of_not_le hnot1)
  intro hle1
  obtain ⟨V, hVcard, hVgen⟩ := Monoid.relRank_spec M U
  have hV1 : V.card ≤ 1 := hVcard.trans_le hle1
  have hmap_gen : Submonoid.closure ((G : Set (Function.End (Y × Z))ᵐᵒᵖ) ∪ M.subtype '' V) = M := by
    have hmap := congrArg (Submonoid.map M.subtype) hVgen
    rwa [MonoidHom.map_mclosure, ← MonoidHom.mrange_eq_map, Submonoid.mrange_subtype,
      Set.image_union, Set.union_comm, image_subtype_comap_eq hGM] at hmap
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hV1 with h0 | h1
  · rw [Finset.card_eq_zero] at h0
    subst h0
    have hsub : Submonoid.closure ((G : Set (Function.End (Y × Z))ᵐᵒᵖ) ∪ {1}) = M := by
      rw [← hmap_gen]
      refine le_antisymm ?_ ?_
      · rw [Submonoid.closure_le]
        exact Set.union_subset (fun x hx ↦ Submonoid.subset_closure (Or.inl hx))
          (Set.singleton_subset_iff.mpr (Submonoid.one_mem _))
      · refine Submonoid.closure_mono ?_
        simp
    exact closure_wreathSubmonoid_sym_union_singleton_ne_top_top 1 hsub
  · obtain ⟨γ', rfl⟩ := Finset.card_eq_one.mp h1
    simp only [Finset.coe_singleton, Set.image_singleton, Submonoid.coe_subtype] at hmap_gen
    exact closure_wreathSubmonoid_sym_union_singleton_ne_top_top γ'.1 hmap_gen

/-- For finite $Y$ and $Z$ with $Y$ nontrivial and $Z$ nonempty, the relative rank of
$\mathrm{T}(Y) \wr \mathrm{S}(Z)$ modulo $\mathrm{S}(Y) \wr \mathrm{S}(Z)$ equals $1$. -/
theorem relRank_wreathSubmonoid_top_sym_eq_one_of_nontrivial {Y Z : Type*}
    [Finite Y] [Finite Z] [Nontrivial Y] [Nonempty Z] :
    Monoid.relRank
      (wreathSubmonoid (⊤ : Submonoid (Function.End Y)ᵐᵒᵖ) (symSubmonoid Z))
      ((wreathSubmonoid (symSubmonoid Y) (symSubmonoid Z)).comap
        (wreathSubmonoid (⊤ : Submonoid (Function.End Y)ᵐᵒᵖ) (symSubmonoid Z)).subtype :
        Set (wreathSubmonoid (⊤ : Submonoid (Function.End Y)ᵐᵒᵖ) (symSubmonoid Z))) = 1 := by
  obtain ⟨y₀, y₁, hy⟩ := exists_pair_ne Y
  obtain ⟨z₀⟩ := ‹Nonempty Z›
  let M₁ := wreathSubmonoid (⊤ : Submonoid (Function.End Y)ᵐᵒᵖ) (symSubmonoid Z)
  let G := wreathSubmonoid (symSubmonoid Y) (symSubmonoid Z)
  let U₁ : Set M₁ := (G.comap M₁.subtype : Set M₁)
  have hGM₁ : G ≤ M₁ := wreathSubmonoid_mono le_top le_rfl
  let α₁ : M₁ := ⟨(wreathBaseCollapse y₀ y₁ z₀).toEndOp, ⟨⟨(wreathBaseCollapse y₀ y₁ z₀).base, 1⟩,
    rfl⟩⟩
  refine Monoid.relRank_eq_one_of_closure_insert (a := α₁) ?_ ?_
  · intro htop
    rw [(G.comap M₁.subtype).closure_eq] at htop
    have hmem : α₁ ∈ G.comap M₁.subtype := by rw [htop]; trivial
    exact wreathBaseCollapse_not_mem_sym hy z₀ hmem
  · refine submonoid_eq_of_map_injective (f := M₁.subtype) Subtype.val_injective ?_
    rw [MonoidHom.map_mclosure, ← MonoidHom.mrange_eq_map, Submonoid.mrange_subtype,
      Set.image_insert_eq, image_subtype_comap_eq hGM₁, Set.insert_eq, Set.union_comm]
    exact closure_wreathSubmonoid_sym_union_baseCollapse hy z₀

/-- For finite $Y$ and $Z$ with $Y$ nonempty and $Z$ nontrivial, the relative rank of
$\mathrm{S}(Y) \wr \mathrm{T}(Z)$ modulo $\mathrm{S}(Y) \wr \mathrm{S}(Z)$ equals $1$. -/
theorem relRank_wreathSubmonoid_sym_top_eq_one_of_nontrivial {Y Z : Type*}
    [Finite Y] [Finite Z] [Nonempty Y] [Nontrivial Z] :
    Monoid.relRank
      (wreathSubmonoid (symSubmonoid Y) (⊤ : Submonoid (Function.End Z)ᵐᵒᵖ))
      ((wreathSubmonoid (symSubmonoid Y) (symSubmonoid Z)).comap
        (wreathSubmonoid (symSubmonoid Y) (⊤ : Submonoid (Function.End Z)ᵐᵒᵖ)).subtype :
        Set (wreathSubmonoid (symSubmonoid Y) (⊤ : Submonoid (Function.End Z)ᵐᵒᵖ))) = 1 := by
  obtain ⟨z₀, z₁, hz⟩ := exists_pair_ne Z
  let M₂ := wreathSubmonoid (symSubmonoid Y) (⊤ : Submonoid (Function.End Z)ᵐᵒᵖ)
  let G := wreathSubmonoid (symSubmonoid Y) (symSubmonoid Z)
  let U₂ : Set M₂ := (G.comap M₂.subtype : Set M₂)
  have hGM₂ : G ≤ M₂ := wreathSubmonoid_mono le_rfl le_top
  let β₂ : M₂ := ⟨(wreathTopCollapse Y z₀ z₁).toEndOp, ⟨⟨1, (wreathTopCollapse Y z₀ z₁).top⟩, rfl⟩⟩
  refine Monoid.relRank_eq_one_of_closure_insert (a := β₂) ?_ ?_
  · intro htop
    rw [(G.comap M₂.subtype).closure_eq] at htop
    have hmem : β₂ ∈ G.comap M₂.subtype := by rw [htop]; trivial
    exact wreathTopCollapse_not_mem_sym hz hmem
  · refine submonoid_eq_of_map_injective (f := M₂.subtype) Subtype.val_injective ?_
    rw [MonoidHom.map_mclosure, ← MonoidHom.mrange_eq_map, Submonoid.mrange_subtype,
      Set.image_insert_eq, image_subtype_comap_eq hGM₂, Set.insert_eq, Set.union_comm]
    exact closure_wreathSubmonoid_sym_union_topCollapse Y hz

/-- For $2 \le n$ and $2 \le m$,
$\mathrm{rank}(\mathrm{T}(\mathrm{Fin}\ n) \wr \mathrm{T}(\mathrm{Fin}\ m) :
\mathrm{S}(\mathrm{Fin}\ n) \wr \mathrm{S}(\mathrm{Fin}\ m)) = 2$. -/
theorem relRank_wreathSubmonoid_top_top_eq_two {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) :
    Monoid.relRank
      (wreathSubmonoid (⊤ : Submonoid (Function.End (Fin n))ᵐᵒᵖ)
        (⊤ : Submonoid (Function.End (Fin m))ᵐᵒᵖ))
      ((wreathSubmonoid (symSubmonoid (Fin n)) (symSubmonoid (Fin m))).comap
        (wreathSubmonoid (⊤ : Submonoid (Function.End (Fin n))ᵐᵒᵖ)
          (⊤ : Submonoid (Function.End (Fin m))ᵐᵒᵖ)).subtype :
        Set (wreathSubmonoid (⊤ : Submonoid (Function.End (Fin n))ᵐᵒᵖ)
          (⊤ : Submonoid (Function.End (Fin m))ᵐᵒᵖ))) = 2 := by
  have : Nontrivial (Fin n) := ⟨⟨0, by omega⟩, ⟨1, by omega⟩, Fin.ne_of_val_ne (by simp)⟩
  have : Nontrivial (Fin m) := ⟨⟨0, by omega⟩, ⟨1, by omega⟩, Fin.ne_of_val_ne (by simp)⟩
  exact relRank_wreathSubmonoid_top_top_eq_two_of_nontrivial

/-- For $2 \le n$ and $1 \le m$,
$\mathrm{rank}(\mathrm{T}(\mathrm{Fin}\ n) \wr \mathrm{S}(\mathrm{Fin}\ m) :
\mathrm{S}(\mathrm{Fin}\ n) \wr \mathrm{S}(\mathrm{Fin}\ m)) = 1$. -/
theorem relRank_wreathSubmonoid_top_sym_eq_one {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m) :
    Monoid.relRank
      (wreathSubmonoid (⊤ : Submonoid (Function.End (Fin n))ᵐᵒᵖ) (symSubmonoid (Fin m)))
      ((wreathSubmonoid (symSubmonoid (Fin n)) (symSubmonoid (Fin m))).comap
        (wreathSubmonoid (⊤ : Submonoid (Function.End (Fin n))ᵐᵒᵖ)
          (symSubmonoid (Fin m))).subtype :
        Set (wreathSubmonoid (⊤ : Submonoid (Function.End (Fin n))ᵐᵒᵖ)
          (symSubmonoid (Fin m)))) = 1 := by
  have : Nontrivial (Fin n) := ⟨⟨0, by omega⟩, ⟨1, by omega⟩, Fin.ne_of_val_ne (by simp)⟩
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  exact relRank_wreathSubmonoid_top_sym_eq_one_of_nontrivial

/-- For $1 \le n$ and $2 \le m$,
$\mathrm{rank}(\mathrm{S}(\mathrm{Fin}\ n) \wr \mathrm{T}(\mathrm{Fin}\ m) :
\mathrm{S}(\mathrm{Fin}\ n) \wr \mathrm{S}(\mathrm{Fin}\ m)) = 1$. -/
theorem relRank_wreathSubmonoid_sym_top_eq_one {n m : ℕ} (hn : 1 ≤ n) (hm : 2 ≤ m) :
    Monoid.relRank
      (wreathSubmonoid (symSubmonoid (Fin n)) (⊤ : Submonoid (Function.End (Fin m))ᵐᵒᵖ))
      ((wreathSubmonoid (symSubmonoid (Fin n)) (symSubmonoid (Fin m))).comap
        (wreathSubmonoid (symSubmonoid (Fin n))
          (⊤ : Submonoid (Function.End (Fin m))ᵐᵒᵖ)).subtype :
        Set (wreathSubmonoid (symSubmonoid (Fin n))
          (⊤ : Submonoid (Function.End (Fin m))ᵐᵒᵖ))) = 1 := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have : Nontrivial (Fin m) := ⟨⟨0, by omega⟩, ⟨1, by omega⟩, Fin.ne_of_val_ne (by simp)⟩
  exact relRank_wreathSubmonoid_sym_top_eq_one_of_nontrivial

/-- Unit-submonoid formulation of `relRank_wreathSubmonoid_top_top_eq_two` for $2 \le n$ and
$2 \le m$. -/
theorem relRank_wreathSubmonoid_top_top_isUnit_eq_two {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) :
    Monoid.relRank
      (wreathSubmonoid (⊤ : Submonoid (Function.End (Fin n))ᵐᵒᵖ)
        (⊤ : Submonoid (Function.End (Fin m))ᵐᵒᵖ))
      (IsUnit.submonoid
        (wreathSubmonoid (⊤ : Submonoid (Function.End (Fin n))ᵐᵒᵖ)
          (⊤ : Submonoid (Function.End (Fin m))ᵐᵒᵖ)) :
        Set (wreathSubmonoid (⊤ : Submonoid (Function.End (Fin n))ᵐᵒᵖ)
          (⊤ : Submonoid (Function.End (Fin m))ᵐᵒᵖ))) = 2 := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  rw [isUnit_submonoid_wreathSubmonoid_top_top_eq]
  exact relRank_wreathSubmonoid_top_top_eq_two hn hm

/-- Unit-submonoid formulation of `relRank_wreathSubmonoid_top_sym_eq_one` for $2 \le n$ and
$1 \le m$. -/
theorem relRank_wreathSubmonoid_top_sym_isUnit_eq_one {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m) :
    Monoid.relRank
      (wreathSubmonoid (⊤ : Submonoid (Function.End (Fin n))ᵐᵒᵖ) (symSubmonoid (Fin m)))
      (IsUnit.submonoid
        (wreathSubmonoid (⊤ : Submonoid (Function.End (Fin n))ᵐᵒᵖ) (symSubmonoid (Fin m))) :
        Set (wreathSubmonoid (⊤ : Submonoid (Function.End (Fin n))ᵐᵒᵖ)
          (symSubmonoid (Fin m)))) = 1 := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  rw [isUnit_submonoid_wreathSubmonoid_top_sym_eq]
  exact relRank_wreathSubmonoid_top_sym_eq_one hn hm

/-- Unit-submonoid formulation of `relRank_wreathSubmonoid_sym_top_eq_one` for $1 \le n$ and
$2 \le m$. -/
theorem relRank_wreathSubmonoid_sym_top_isUnit_eq_one {n m : ℕ} (hn : 1 ≤ n) (hm : 2 ≤ m) :
    Monoid.relRank
      (wreathSubmonoid (symSubmonoid (Fin n)) (⊤ : Submonoid (Function.End (Fin m))ᵐᵒᵖ))
      (IsUnit.submonoid
        (wreathSubmonoid (symSubmonoid (Fin n)) (⊤ : Submonoid (Function.End (Fin m))ᵐᵒᵖ)) :
        Set (wreathSubmonoid (symSubmonoid (Fin n))
          (⊤ : Submonoid (Function.End (Fin m))ᵐᵒᵖ))) = 1 := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  rw [isUnit_submonoid_wreathSubmonoid_sym_top_eq]
  exact relRank_wreathSubmonoid_sym_top_eq_one hn hm

end KernelObstructionAndWreathRelRank

/-! ### 4. Relative Ranks of Partition Transformation Monoids -/

section PartitionRelRank

/-- For any non-trivial uniform partition $\mathcal{P}$ of a finite type $X$, the relative rank of
$\mathrm{T}(X, \mathcal{P})$ modulo its unit submonoid equals $2$. -/
theorem relRank_partitionEndMonoid_isUnit_eq_two {X : Type*} [Finite X] {P : Set (Set X)}
    (hP : Setoid.IsUniformPartition P) (hnt : ¬ Setoid.IsTrivialPartition P) :
    Monoid.relRank (partitionEndMonoid P)
      (IsUnit.submonoid (partitionEndMonoid P) : Set (partitionEndMonoid P)) = 2 := by
  obtain ⟨n, m, e, hn, hm, -, -, -, himg⟩ := hP.exists_prod_equiv_of_not_isTrivialPartition hnt
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let φ := (partitionEndMonoidCongr e himg).trans
    (MulEquiv.submonoidCongr partitionEndMonoid_prodSndPartition)
  rw [Monoid.relRank_isUnit_congr φ]
  exact relRank_wreathSubmonoid_top_top_isUnit_eq_two hn hm

/-- For any non-trivial uniform partition $\mathcal{P}$ of a finite type $X$,
$\mathrm{rank}(\mathrm{T}(X, \mathcal{P}) : \mathrm{S}(X, \mathcal{P})) = 2$. -/
theorem relRank_partitionEndMonoid_sym_eq_two {X : Type*} [Finite X] {P : Set (Set X)}
    (hP : Setoid.IsUniformPartition P) (hnt : ¬ Setoid.IsTrivialPartition P) :
    Monoid.relRank (partitionEndMonoid P)
      ((partitionSymSubmonoid P).comap (partitionEndMonoid P).subtype :
        Set (partitionEndMonoid P)) = 2 := by
  rw [← isUnit_submonoid_partitionEndMonoid_eq hP.isPartition]
  exact relRank_partitionEndMonoid_isUnit_eq_two hP hnt

/-- For any non-trivial uniform partition $\mathcal{P}$ of a finite type $X$, the relative rank of
$\Gamma(X, \mathcal{P})$ modulo its unit submonoid equals $1$. -/
theorem relRank_partitionGammaMonoid_isUnit_eq_one {X : Type*} [Finite X] {P : Set (Set X)}
    (hP : Setoid.IsUniformPartition P) (hnt : ¬ Setoid.IsTrivialPartition P) :
    Monoid.relRank (partitionGammaMonoid P)
      (IsUnit.submonoid (partitionGammaMonoid P) : Set (partitionGammaMonoid P)) = 1 := by
  obtain ⟨n, m, e, hn, hm, -, -, -, himg⟩ := hP.exists_prod_equiv_of_not_isTrivialPartition hnt
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let φ := (partitionGammaMonoidCongr e himg).trans
    (MulEquiv.submonoidCongr partitionGammaMonoid_prodSndPartition)
  rw [Monoid.relRank_isUnit_congr φ]
  exact relRank_wreathSubmonoid_sym_top_isUnit_eq_one (Nat.one_le_of_lt hn) hm

/-- For any non-trivial uniform partition $\mathcal{P}$ of a finite type $X$,
$\mathrm{rank}(\Gamma(X, \mathcal{P}) : \mathrm{S}(X, \mathcal{P})) = 1$. -/
theorem relRank_partitionGammaMonoid_sym_eq_one {X : Type*} [Finite X] {P : Set (Set X)}
    (hP : Setoid.IsUniformPartition P) (hnt : ¬ Setoid.IsTrivialPartition P) :
    Monoid.relRank (partitionGammaMonoid P)
      ((partitionSymSubmonoid P).comap (partitionGammaMonoid P).subtype :
        Set (partitionGammaMonoid P)) = 1 := by
  rw [← isUnit_submonoid_partitionGammaMonoid_eq hP.isPartition]
  exact relRank_partitionGammaMonoid_isUnit_eq_one hP hnt

/-- For any non-trivial uniform partition $\mathcal{P}$ of a finite type $X$, the relative rank of
$\Sigma(X, \mathcal{P})$ modulo its unit submonoid equals $1$. -/
theorem relRank_partitionSigmaMonoid_isUnit_eq_one {X : Type*} [Finite X] {P : Set (Set X)}
    (hP : Setoid.IsUniformPartition P) (hnt : ¬ Setoid.IsTrivialPartition P) :
    Monoid.relRank (partitionSigmaMonoid P)
      (IsUnit.submonoid (partitionSigmaMonoid P) : Set (partitionSigmaMonoid P)) = 1 := by
  obtain ⟨n, m, e, hn, hm, -, -, -, himg⟩ := hP.exists_prod_equiv_of_not_isTrivialPartition hnt
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let φ := (partitionSigmaMonoidCongr e himg).trans
    (MulEquiv.submonoidCongr partitionSigmaMonoid_prodSndPartition)
  rw [Monoid.relRank_isUnit_congr φ]
  exact relRank_wreathSubmonoid_top_sym_isUnit_eq_one hn (Nat.one_le_of_lt hm)

/-- For any non-trivial uniform partition $\mathcal{P}$ of a finite type $X$,
$\mathrm{rank}(\Sigma(X, \mathcal{P}) : \mathrm{S}(X, \mathcal{P})) = 1$. -/
theorem relRank_partitionSigmaMonoid_sym_eq_one {X : Type*} [Finite X] {P : Set (Set X)}
    (hP : Setoid.IsUniformPartition P) (hnt : ¬ Setoid.IsTrivialPartition P) :
    Monoid.relRank (partitionSigmaMonoid P)
      ((partitionSymSubmonoid P).comap (partitionSigmaMonoid P).subtype :
        Set (partitionSigmaMonoid P)) = 1 := by
  rw [← isUnit_submonoid_partitionSigmaMonoid_eq hP.isPartition]
  exact relRank_partitionSigmaMonoid_isUnit_eq_one hP hnt

end PartitionRelRank

end Semigroup

/-! ### 5. Trivial-Partition Boundary Behavior and Counterexamples on `Fin 3` -/

namespace Setoid

section TrivialUniformPartitions

/-- On any nonempty type $X$, the universal partition $\{X\}$ is a uniform partition. -/
theorem isUniformPartition_singleton_univ {X : Type*} [Nonempty X] :
    IsUniformPartition ({Set.univ} : Set (Set X)) := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have hclasses : (⊤ : Setoid X).classes = ({Set.univ} : Set (Set X)) := by
    ext A
    simp only [Set.mem_singleton_iff]
    exact ⟨fun ⟨_, h⟩ ↦ h ▸ by ext; simp, fun h ↦ ⟨x₀, h ▸ by ext; simp⟩⟩
  rw [← hclasses, isUniformPartition_classes_iff]
  exact Setoid.isUniform_top

/-- The singleton collection $\{X\}$ satisfies `Setoid.IsTrivialPartition`. -/
theorem isTrivialPartition_singleton_univ {X : Type*} :
    IsTrivialPartition ({Set.univ} : Set (Set X)) :=
  isTrivialPartition_iff.mpr (Or.inl Set.subsingleton_singleton)

/-- On any type $X$, the discrete partition $\{\{x\} \mid x \in X\}$ is a uniform partition. -/
theorem isUniformPartition_range_singleton {X : Type*} :
    IsUniformPartition (Set.range (Set.singleton : X → Set X)) := by
  have hclasses : (⊥ : Setoid X).classes = Set.range (Set.singleton : X → Set X) := by
    ext A
    simp only [Set.mem_range]
    refine ⟨fun ⟨x, hx⟩ ↦ ⟨x, ?_⟩, fun ⟨x, hx⟩ ↦ ⟨x, ?_⟩⟩
    · subst hx
      ext y
      change y ∈ ({x} : Set X) ↔ (⊥ : Setoid X) y x
      exact Set.mem_singleton_iff
    · subst hx
      ext y
      change (⊥ : Setoid X) y x ↔ y ∈ ({x} : Set X)
      exact Set.mem_singleton_iff.symm
  rw [← hclasses, isUniformPartition_classes_iff]
  exact Setoid.isUniform_bot

/-- On any type $X$, the discrete partition $\{\{x\} \mid x \in X\}$ satisfies
`Setoid.IsTrivialPartition`. -/
theorem isTrivialPartition_range_singleton {X : Type*} :
    IsTrivialPartition (Set.range (Set.singleton : X → Set X)) :=
  isTrivialPartition_iff.mpr (Or.inr fun _ ⟨_, h⟩ ↦ h ▸ Set.subsingleton_singleton)

/-- The universal partition $\{\mathrm{Set.univ}\}$ on `Fin 3` is a uniform partition. -/
theorem isUniformPartition_fin3_univ :
    IsUniformPartition ({Set.univ} : Set (Set (Fin 3))) :=
  isUniformPartition_singleton_univ

/-- The discrete partition $\{\{x\} \mid x \in \mathrm{Fin}\ 3\}$ on `Fin 3` is a uniform
partition. -/
theorem isUniformPartition_fin3_disc :
    IsUniformPartition (Set.range (Set.singleton : Fin 3 → Set (Fin 3))) :=
  isUniformPartition_range_singleton

end TrivialUniformPartitions

end Setoid

namespace Semigroup

section TrivialPartitionCounterexamples

/-- For the universal partition $\{X\}$, $\mathrm{T}(X, \{X\})$ is the entire full transformation
monoid $\mathrm{T}(X)$. -/
@[simp, grind =]
theorem partitionEndMonoid_singleton_univ {X : Type*} :
    partitionEndMonoid ({Set.univ} : Set (Set X)) = ⊤ := by
  ext f
  simp only [mem_partitionEndMonoid_iff, Set.mem_singleton_iff, Submonoid.mem_top, iff_true]
  rintro _ rfl
  exact ⟨Set.univ, rfl, Set.subset_univ _⟩

/-- For a finite type $X$, $\Gamma(X, \{X\})$ equals the symmetric submonoid $\mathrm{S}(X)$. -/
theorem partitionGammaMonoid_singleton_univ {X : Type*} [Finite X] :
    partitionGammaMonoid ({Set.univ} : Set (Set X)) = symSubmonoid X := by
  ext f
  refine mem_partitionGammaMonoid_iff.trans
    ((Iff.trans ?_ (Finite.surjective_iff_bijective (f := f.unop))).trans
      mem_symSubmonoid_iff_bijective.symm)
  refine ⟨fun h y ↦ ?_, fun hsurj A hA ↦ ?_⟩
  · obtain ⟨B, hB, hAB⟩ := h Set.univ rfl
    have hB_eq : B = Set.univ := Set.mem_singleton_iff.mp hB
    have hmem : y ∈ (f.unop : X → X) '' Set.univ := hAB.symm ▸ hB_eq.symm ▸ Set.mem_univ y
    rcases hmem with ⟨x, -, hxy⟩
    exact ⟨x, hxy⟩
  · have hA_eq : A = Set.univ := Set.mem_singleton_iff.mp hA
    subst hA_eq
    refine ⟨Set.univ, rfl, Set.ext fun y ↦ ⟨fun _ ↦ Set.mem_univ y, fun _ ↦ ?_⟩⟩
    obtain ⟨x, hxy⟩ := hsurj y
    exact ⟨x, Set.mem_univ x, hxy⟩

/-- For the discrete partition $\{\{x\} \mid x \in X\}$,
$\mathrm{T}(X, \mathcal{P}_{\mathrm{disc}})$ is the entire full transformation monoid
$\mathrm{T}(X)$. -/
@[simp, grind =]
theorem partitionEndMonoid_range_singleton {X : Type*} :
    partitionEndMonoid (Set.range (Set.singleton : X → Set X)) = ⊤ := by
  ext f
  simp only [mem_partitionEndMonoid_iff, Set.mem_range, Submonoid.mem_top, iff_true]
  rintro _ ⟨x, rfl⟩
  exact ⟨{f.unop x}, ⟨f.unop x, rfl⟩, Set.image_singleton.subset⟩

/-- For a finite type $X$, $\Sigma(X, \mathcal{P}_{\mathrm{disc}})$ equals the symmetric submonoid
$\mathrm{S}(X)$. -/
theorem partitionSigmaMonoid_range_singleton {X : Type*} [Finite X] :
    partitionSigmaMonoid (Set.range (Set.singleton : X → Set X)) = symSubmonoid X := by
  have hsame (x y : X) : sameBlock (Set.range (Set.singleton : X → Set X)) x y ↔ x = y := by
    rw [sameBlock_def]
    refine ⟨fun h ↦ ?_, fun h _ _ ↦ by rw [h]⟩
    simpa using (h {y} ⟨y, rfl⟩).mpr rfl
  ext f
  simp only [mem_partitionSigmaMonoid_iff, hsame, mem_symSubmonoid_iff_bijective]
  refine ⟨fun h ↦ Finite.injective_iff_bijective.mp fun x y hxy ↦ (h (x := x) (y := y)).mpr hxy,
    fun hbij x y ↦ hbij.1.eq_iff.symm⟩

/-- On any finite nontrivial type $X$, the relative rank of $\mathrm{T}(X, \{X\})$ modulo its unit
submonoid equals $1$. -/
theorem relRank_partitionEndMonoid_singleton_univ_isUnit {X : Type*} [Finite X] [Nontrivial X] :
    Monoid.relRank (partitionEndMonoid ({Set.univ} : Set (Set X)))
      (IsUnit.submonoid (partitionEndMonoid ({Set.univ} : Set (Set X))) :
        Set (partitionEndMonoid ({Set.univ} : Set (Set X)))) = 1 := by
  let e : partitionEndMonoid ({Set.univ} : Set (Set X)) ≃* (Function.End X)ᵐᵒᵖ :=
    (MulEquiv.submonoidCongr partitionEndMonoid_singleton_univ).trans Submonoid.topEquiv
  rw [Monoid.relRank_isUnit_congr e]
  exact relRank_endOp_isUnit_eq_one

/-- On any finite type $X$, the relative rank of $\Gamma(X, \{X\})$ modulo its unit submonoid
equals $0$. -/
theorem relRank_partitionGammaMonoid_singleton_univ_isUnit {X : Type*} [Finite X] :
    Monoid.relRank (partitionGammaMonoid ({Set.univ} : Set (Set X)))
      (IsUnit.submonoid (partitionGammaMonoid ({Set.univ} : Set (Set X))) :
        Set (partitionGammaMonoid ({Set.univ} : Set (Set X)))) = 0 := by
  let e : partitionGammaMonoid ({Set.univ} : Set (Set X)) ≃* symSubmonoid X :=
    MulEquiv.submonoidCongr partitionGammaMonoid_singleton_univ
  rw [Monoid.relRank_isUnit_congr e, Monoid.relRank_eq_zero_iff]
  have htop : IsUnit.submonoid (symSubmonoid X) = ⊤ :=
    eq_top_iff.mpr fun g _ ↦ Group.isUnit g
  rw [htop, Submonoid.coe_top, Submonoid.closure_univ]

/-- On any finite nontrivial type $X$, the relative rank of
$\mathrm{T}(X, \mathcal{P}_{\mathrm{disc}})$ modulo its unit submonoid equals $1$. -/
theorem relRank_partitionEndMonoid_range_singleton_isUnit {X : Type*} [Finite X] [Nontrivial X] :
    Monoid.relRank (partitionEndMonoid (Set.range (Set.singleton : X → Set X)))
      (IsUnit.submonoid (partitionEndMonoid (Set.range (Set.singleton : X → Set X))) :
        Set (partitionEndMonoid (Set.range (Set.singleton : X → Set X)))) = 1 := by
  let e : partitionEndMonoid (Set.range (Set.singleton : X → Set X)) ≃* (Function.End X)ᵐᵒᵖ :=
    (MulEquiv.submonoidCongr partitionEndMonoid_range_singleton).trans Submonoid.topEquiv
  rw [Monoid.relRank_isUnit_congr e]
  exact relRank_endOp_isUnit_eq_one

/-- On any finite type $X$, the relative rank of $\Sigma(X, \mathcal{P}_{\mathrm{disc}})$ modulo its
unit submonoid equals $0$. -/
theorem relRank_partitionSigmaMonoid_range_singleton_isUnit {X : Type*} [Finite X] :
    Monoid.relRank (partitionSigmaMonoid (Set.range (Set.singleton : X → Set X)))
      (IsUnit.submonoid (partitionSigmaMonoid (Set.range (Set.singleton : X → Set X))) :
        Set (partitionSigmaMonoid (Set.range (Set.singleton : X → Set X)))) = 0 := by
  let e : partitionSigmaMonoid (Set.range (Set.singleton : X → Set X)) ≃* symSubmonoid X :=
    MulEquiv.submonoidCongr partitionSigmaMonoid_range_singleton
  rw [Monoid.relRank_isUnit_congr e, Monoid.relRank_eq_zero_iff]
  have htop : IsUnit.submonoid (symSubmonoid X) = ⊤ :=
    eq_top_iff.mpr fun g _ ↦ Group.isUnit g
  rw [htop, Submonoid.coe_top, Submonoid.closure_univ]

/-- On $X = \mathrm{Fin}\ 3$, the relative rank of $\mathrm{T}(X, \{X\})$ modulo its unit submonoid
equals $1$. -/
theorem relRank_partitionEndMonoid_fin3_univ_isUnit :
    Monoid.relRank (partitionEndMonoid ({Set.univ} : Set (Set (Fin 3))))
      (IsUnit.submonoid (partitionEndMonoid ({Set.univ} : Set (Set (Fin 3)))) :
        Set (partitionEndMonoid ({Set.univ} : Set (Set (Fin 3))))) = 1 :=
  relRank_partitionEndMonoid_singleton_univ_isUnit

/-- On $X = \mathrm{Fin}\ 3$,
$\mathrm{rank}(\mathrm{T}(X, \{X\}) : \mathrm{S}(X, \{X\})) = 1$. -/
theorem relRank_partitionEndMonoid_fin3_univ_sym :
    Monoid.relRank (partitionEndMonoid ({Set.univ} : Set (Set (Fin 3))))
      ((partitionSymSubmonoid ({Set.univ} : Set (Set (Fin 3)))).comap
        (partitionEndMonoid ({Set.univ} : Set (Set (Fin 3)))).subtype :
        Set (partitionEndMonoid ({Set.univ} : Set (Set (Fin 3))))) = 1 := by
  rw [← isUnit_submonoid_partitionEndMonoid_eq Setoid.isUniformPartition_fin3_univ.isPartition]
  exact relRank_partitionEndMonoid_fin3_univ_isUnit

/-- On $X = \mathrm{Fin}\ 3$, the relative rank of $\Gamma(X, \{X\})$ modulo its unit submonoid
equals $0$. -/
theorem relRank_partitionGammaMonoid_fin3_univ_isUnit :
    Monoid.relRank (partitionGammaMonoid ({Set.univ} : Set (Set (Fin 3))))
      (IsUnit.submonoid (partitionGammaMonoid ({Set.univ} : Set (Set (Fin 3)))) :
        Set (partitionGammaMonoid ({Set.univ} : Set (Set (Fin 3))))) = 0 :=
  relRank_partitionGammaMonoid_singleton_univ_isUnit

/-- On $X = \mathrm{Fin}\ 3$,
$\mathrm{rank}(\Gamma(X, \{X\}) : \mathrm{S}(X, \{X\})) = 0$. -/
theorem relRank_partitionGammaMonoid_fin3_univ_sym :
    Monoid.relRank (partitionGammaMonoid ({Set.univ} : Set (Set (Fin 3))))
      ((partitionSymSubmonoid ({Set.univ} : Set (Set (Fin 3)))).comap
        (partitionGammaMonoid ({Set.univ} : Set (Set (Fin 3)))).subtype :
        Set (partitionGammaMonoid ({Set.univ} : Set (Set (Fin 3))))) = 0 := by
  rw [← isUnit_submonoid_partitionGammaMonoid_eq Setoid.isUniformPartition_fin3_univ.isPartition]
  exact relRank_partitionGammaMonoid_fin3_univ_isUnit

/-- Standing-assumption-compliant counterexample on $X = \mathrm{Fin}\ 3$ ($|X| = 3 \ge 3$): the
universal partition $\mathcal{P}_{\mathrm{univ}} = \{X\}$ is uniform, yet
$\mathrm{rank}(\mathrm{T}(X, \mathcal{P}_{\mathrm{univ}}) : G) = 1 \neq 2$ and
$\mathrm{rank}(\Gamma(X, \mathcal{P}_{\mathrm{univ}}) : G) = 0 \neq 1$. -/
theorem counterexample_relRank_fin3_univ :
    Nat.card (Fin 3) = 3 ∧
      Setoid.IsUniformPartition ({Set.univ} : Set (Set (Fin 3))) ∧
      Monoid.relRank (partitionEndMonoid ({Set.univ} : Set (Set (Fin 3))))
        (IsUnit.submonoid (partitionEndMonoid ({Set.univ} : Set (Set (Fin 3)))) :
          Set (partitionEndMonoid ({Set.univ} : Set (Set (Fin 3))))) ≠ 2 ∧
      Monoid.relRank (partitionGammaMonoid ({Set.univ} : Set (Set (Fin 3))))
        (IsUnit.submonoid (partitionGammaMonoid ({Set.univ} : Set (Set (Fin 3)))) :
          Set (partitionGammaMonoid ({Set.univ} : Set (Set (Fin 3))))) ≠ 1 := by
  refine ⟨Nat.card_fin 3, Setoid.isUniformPartition_fin3_univ, ?_, ?_⟩
  · rw [relRank_partitionEndMonoid_fin3_univ_isUnit]; decide
  · rw [relRank_partitionGammaMonoid_fin3_univ_isUnit]; decide

/-- On $X = \mathrm{Fin}\ 3$, the relative rank of $\mathrm{T}(X, \mathcal{P}_{\mathrm{disc}})$
modulo its unit submonoid equals $1$. -/
theorem relRank_partitionEndMonoid_fin3_disc_isUnit :
    Monoid.relRank (partitionEndMonoid (Set.range (Set.singleton : Fin 3 → Set (Fin 3))))
      (IsUnit.submonoid (partitionEndMonoid (Set.range (Set.singleton : Fin 3 → Set (Fin 3)))) :
        Set (partitionEndMonoid (Set.range (Set.singleton : Fin 3 → Set (Fin 3))))) = 1 :=
  relRank_partitionEndMonoid_range_singleton_isUnit

/-- On $X = \mathrm{Fin}\ 3$,
$\mathrm{rank}(\mathrm{T}(X, \mathcal{P}_{\mathrm{disc}}) :
\mathrm{S}(X, \mathcal{P}_{\mathrm{disc}})) = 1$. -/
theorem relRank_partitionEndMonoid_fin3_disc_sym :
    Monoid.relRank (partitionEndMonoid (Set.range (Set.singleton : Fin 3 → Set (Fin 3))))
      ((partitionSymSubmonoid (Set.range (Set.singleton : Fin 3 → Set (Fin 3)))).comap
        (partitionEndMonoid (Set.range (Set.singleton : Fin 3 → Set (Fin 3)))).subtype :
        Set (partitionEndMonoid (Set.range (Set.singleton : Fin 3 → Set (Fin 3))))) = 1 := by
  rw [← isUnit_submonoid_partitionEndMonoid_eq Setoid.isUniformPartition_fin3_disc.isPartition]
  exact relRank_partitionEndMonoid_fin3_disc_isUnit

/-- On $X = \mathrm{Fin}\ 3$, the relative rank of $\Sigma(X, \mathcal{P}_{\mathrm{disc}})$ modulo
its unit submonoid equals $0$. -/
theorem relRank_partitionSigmaMonoid_fin3_disc_isUnit :
    Monoid.relRank (partitionSigmaMonoid (Set.range (Set.singleton : Fin 3 → Set (Fin 3))))
      (IsUnit.submonoid (partitionSigmaMonoid (Set.range (Set.singleton : Fin 3 → Set (Fin 3)))) :
        Set (partitionSigmaMonoid (Set.range (Set.singleton : Fin 3 → Set (Fin 3))))) = 0 :=
  relRank_partitionSigmaMonoid_range_singleton_isUnit

/-- On $X = \mathrm{Fin}\ 3$,
$\mathrm{rank}(\Sigma(X, \mathcal{P}_{\mathrm{disc}}) :
\mathrm{S}(X, \mathcal{P}_{\mathrm{disc}})) = 0$. -/
theorem relRank_partitionSigmaMonoid_fin3_disc_sym :
    Monoid.relRank (partitionSigmaMonoid (Set.range (Set.singleton : Fin 3 → Set (Fin 3))))
      ((partitionSymSubmonoid (Set.range (Set.singleton : Fin 3 → Set (Fin 3)))).comap
        (partitionSigmaMonoid (Set.range (Set.singleton : Fin 3 → Set (Fin 3)))).subtype :
        Set (partitionSigmaMonoid (Set.range (Set.singleton : Fin 3 → Set (Fin 3))))) = 0 := by
  rw [← isUnit_submonoid_partitionSigmaMonoid_eq Setoid.isUniformPartition_fin3_disc.isPartition]
  exact relRank_partitionSigmaMonoid_fin3_disc_isUnit

/-- Standing-assumption-compliant counterexample on $X = \mathrm{Fin}\ 3$ ($|X| = 3 \ge 3$): the
discrete partition $\mathcal{P}_{\mathrm{disc}} = \{\{x\} \mid x \in X\}$ is uniform, yet
$\mathrm{rank}(\mathrm{T}(X, \mathcal{P}_{\mathrm{disc}}) : G) = 1 \neq 2$ and
$\mathrm{rank}(\Sigma(X, \mathcal{P}_{\mathrm{disc}}) : G) = 0 \neq 1$. -/
theorem counterexample_relRank_fin3_disc :
    Nat.card (Fin 3) = 3 ∧
      Setoid.IsUniformPartition (Set.range (Set.singleton : Fin 3 → Set (Fin 3))) ∧
      Monoid.relRank (partitionEndMonoid (Set.range (Set.singleton : Fin 3 → Set (Fin 3))))
        (IsUnit.submonoid (partitionEndMonoid (Set.range (Set.singleton : Fin 3 → Set (Fin 3)))) :
          Set (partitionEndMonoid (Set.range (Set.singleton : Fin 3 → Set (Fin 3))))) ≠ 2 ∧
      Monoid.relRank (partitionSigmaMonoid (Set.range (Set.singleton : Fin 3 → Set (Fin 3))))
        (IsUnit.submonoid (partitionSigmaMonoid (Set.range (Set.singleton : Fin 3 → Set (Fin 3)))) :
          Set (partitionSigmaMonoid (Set.range (Set.singleton : Fin 3 → Set (Fin 3))))) ≠ 1 := by
  refine ⟨Nat.card_fin 3, Setoid.isUniformPartition_fin3_disc, ?_, ?_⟩
  · rw [relRank_partitionEndMonoid_fin3_disc_isUnit]; decide
  · rw [relRank_partitionSigmaMonoid_fin3_disc_isUnit]; decide

end TrivialPartitionCounterexamples

end Semigroup

end Papers.arxiv_0807_1214

end
