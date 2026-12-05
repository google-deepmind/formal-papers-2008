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

public import PaperLib.GroupTheory.FiniteSimpleGroup.Basic
public import PaperLib.RepresentationTheory.SymmetricGroup.FullyDeletedModule
public import Mathlib.Order.Setoid.Partition
public import Mathlib.RepresentationTheory.Submodule

import PaperLib.GroupTheory.FiniteSimpleGroup.ScottLemma
import Mathlib.GroupTheory.GroupAction.MultipleTransitivity

/-!
# Natural Permutation Submodules and Strip Decompositions of Subdirect Products

This module develops, under standard Lean axioms, the representation-theoretic and
finite-group-theoretic prerequisites for the wreath-product two-generation argument in
arXiv:0807.1214v1:

1. **Natural permutation module over a field**: for `Equiv.Perm (Fin n)` acting on `Fin n → F` by
   permuting standard basis vectors `e_i`, we identify `Equiv.Perm (Fin n)`-invariant `F`-submodules
   with `MonoidAlgebra F (Equiv.Perm (Fin n))`-submodules of `(permRepresentation F n).asModule`,
   prove that every invariant submodule over any field `F` and any `n : ℕ` is one of `⊥`,
   `diagSubmodule F n` ($U_1$), `zeroSumSubmodule F n` ($U_2$), or `⊤`, determine the exact
   parameter range `3 ≤ n ∨ (n = 2 ∧ ringChar F ≠ 2)` where there are `2` proper nontrivial
   submodules together with boundary counterexamples at `n = 1` and `(F, n) = (ZMod 2, 2)`, prove
   the characteristic-divisibility dichotomy (`p ∣ n` versus `IsCompl`), and establish the single
   generator criterion `eq_top_of_notMem_diag_of_notMem_zeroSum`.
2. **Strips, supports, subdirect subgroups, and Scott's lemma**: for heterogeneous direct products
   `∀ i : ι, G i`, we define `Subgroup.IsStrip`, `Subgroup.stripSupport`,
   `Subgroup.AreDisjointStrips`, `Subgroup.IsFullStrip`, `Subgroup.IsNontrivialStrip`, and
   `Subgroup.IsSubdirect`, prove Scott's strip decomposition for subdirect subgroups of finite
   products of finite nonabelian simple groups
   (`exists_partition_fullStrip_mulEquiv_of_isSubdirect`), and deduce the
   `Equiv.Perm (Fin m)`-primitivity dichotomy (`eq_top_or_exists_fullDiagonal_of_perm_invariant`)
   between `⊤` and full twisted diagonals.

## Main declarations

- `Equiv.Perm.IsPermInvariantSubmodule`, `Equiv.Perm.permRepresentation`,
  `Equiv.Perm.permInvariantSubmoduleOrderIso`: permutation-invariant submodules of `Fin n → F` and
  their order isomorphism with `MonoidAlgebra F (Equiv.Perm (Fin n))`-submodules.
- `Equiv.Perm.eq_bot_or_diag_or_zeroSum_or_top_of_isPermInvariant`,
  `Equiv.Perm.properNontrivialPermSubmodules_eq`,
  `Equiv.Perm.diagSubmodule_ne_zeroSumSubmodule_iff`,
  `Equiv.Perm.ncard_properNontrivialPermSubmodules_eq_two_iff`,
  `Equiv.Perm.ncard_properNontrivialPermSubmodules_eq_two`: complete classification and cardinality
  of proper nontrivial permutation submodules.
- `Equiv.Perm.diagSubmodule_eq_zeroSumSubmodule_zmod2_two`,
  `Equiv.Perm.ncard_properNontrivialPermSubmodules_zmod2_two`,
  `Equiv.Perm.properNontrivialPermSubmodules_one_eq_empty`: small-parameter boundary witnesses.
- `Equiv.Perm.diagSubmodule_le_zeroSumSubmodule_of_dvd`,
  `Equiv.Perm.isCompl_diagSubmodule_zeroSumSubmodule_of_not_dvd`,
  `Equiv.Perm.eq_top_of_notMem_diag_of_notMem_zeroSum`: characteristic-divisibility dichotomy and
  single-vector generation criterion.
- `Subgroup.IsStrip`, `Subgroup.stripSupport`, `Subgroup.AreDisjointStrips`,
  `Subgroup.IsFullStrip`, `Subgroup.IsNontrivialStrip`, `Subgroup.isNontrivialStrip_iff_ncard`,
  `Subgroup.IsSubdirect`: strips, supports, and subdirect subgroups of direct products
  `∀ i : ι, G i`.
- `Subgroup.exists_partition_fullStrip_mulEquiv_of_isSubdirect`,
  `Subgroup.eq_top_or_exists_fullDiagonal_of_perm_invariant`,
  `Subgroup.eq_top_of_perm_invariant_of_exists_ne_one_and_eq_one`,
  `Subgroup.eq_top_of_perm_invariant_of_exists_orderOf_ne`: heterogeneous Scott strip decomposition
  and `Equiv.Perm (Fin m)`-primitive full-diagonal dichotomy.

## Source correspondence

- Lemma 4.1: `Equiv.Perm.IsPermInvariantSubmodule`, `Equiv.Perm.permRepresentation`,
  `Equiv.Perm.permInvariantSubmoduleOrderIso`,
  `Equiv.Perm.eq_bot_or_diag_or_zeroSum_or_top_of_isPermInvariant`,
  `Equiv.Perm.properNontrivialPermSubmodules_eq`,
  `Equiv.Perm.diagSubmodule_ne_zeroSumSubmodule_iff`,
  `Equiv.Perm.ncard_properNontrivialPermSubmodules_eq_two_iff`,
  `Equiv.Perm.ncard_properNontrivialPermSubmodules_eq_two`,
  `Equiv.Perm.diagSubmodule_eq_zeroSumSubmodule_zmod2_two`,
  `Equiv.Perm.ncard_properNontrivialPermSubmodules_zmod2_two`,
  `Equiv.Perm.properNontrivialPermSubmodules_one_eq_empty`,
  `Equiv.Perm.diagSubmodule_le_zeroSumSubmodule_of_dvd`,
  `Equiv.Perm.isCompl_diagSubmodule_zeroSumSubmodule_of_not_dvd`,
  `Equiv.Perm.eq_top_of_notMem_diag_of_notMem_zeroSum`.
- Lemma 4.2: `Subgroup.IsStrip`, `Subgroup.stripSupport`, `Subgroup.AreDisjointStrips`,
  `Subgroup.IsFullStrip`, `Subgroup.IsNontrivialStrip`, `Subgroup.isNontrivialStrip_iff_ncard`,
  `Subgroup.IsSubdirect`, `Subgroup.exists_partition_fullStrip_mulEquiv_of_isSubdirect`.
- Theorem 4.1 (permutation-module and strip-primitivity steps):
  `Equiv.Perm.eq_top_of_notMem_diag_of_notMem_zeroSum`,
  `Subgroup.eq_top_or_exists_fullDiagonal_of_perm_invariant`,
  `Subgroup.eq_top_of_perm_invariant_of_exists_ne_one_and_eq_one`,
  `Subgroup.eq_top_of_perm_invariant_of_exists_orderOf_ne`.

## Formalization notes

In Lemma 4.1, the statement that the natural permutation module $\mathbb{F}^n$ for
$\mathrm{S}(\{1, \ldots, n\})$ has precisely two proper nontrivial submodules ($U_1$ and $U_2$)
requires $n \ge 3$ or ($n = 2$ and $\mathrm{char}(\mathbb{F}) \ne 2$): for $n \le 1$ there are no
proper nontrivial submodules (`properNontrivialPermSubmodules_one_eq_empty`), while for $n = 2$ and
$\mathrm{char}(\mathbb{F}) = 2$ the submodules $U_1$ and $U_2$ coincide so there is exactly $1$
proper nontrivial submodule (`diagSubmodule_eq_zeroSumSubmodule_zmod2_two`,
`ncard_properNontrivialPermSubmodules_zmod2_two`). The four-way classification `{⊥, U₁, U₂, ⊤}`
and the divisibility dichotomy ($p \mid n \Rightarrow U_1 \le U_2$, $p \nmid n \Rightarrow
V = U_1 \oplus U_2$) hold unconditionally for all $n \in \mathbb{N}$.
-/

@[expose] public section

namespace Papers.arxiv_0807_1214

namespace Equiv.Perm

open _root_.Equiv.Perm

section PermRepresentation

variable (F : Type*) [Semiring F] (n : ℕ)

/-- A submodule $W \le F^n$ is invariant under the natural permutation action of
$\mathrm{Perm}(\mathrm{Fin}\,n)$ if $\sigma \cdot v \in W$ for all $\sigma$ and $v \in W$. -/
def IsPermInvariantSubmodule (W : Submodule F (Fin n → F)) : Prop :=
  ∀ (σ : Equiv.Perm (Fin n)) ⦃v : Fin n → F⦄, v ∈ W → Equiv.Perm.permActionEquiv F n σ v ∈ W

/-- Definitional unfolding of `Equiv.Perm.IsPermInvariantSubmodule`. -/
theorem isPermInvariantSubmodule_def (W : Submodule F (Fin n → F)) :
    IsPermInvariantSubmodule F n W =
      ∀ (σ : Equiv.Perm (Fin n)) ⦃v : Fin n → F⦄, v ∈ W → permActionEquiv F n σ v ∈ W := rfl

variable {F n} in
@[simp, grind =]
theorem isPermInvariantSubmodule_iff {W : Submodule F (Fin n → F)} :
    IsPermInvariantSubmodule F n W ↔
      ∀ (σ : Equiv.Perm (Fin n)) ⦃v : Fin n → F⦄, v ∈ W → permActionEquiv F n σ v ∈ W := Iff.rfl

/-- The trivial submodule $\bot$ is `Equiv.Perm (Fin n)`-invariant. -/
theorem isPermInvariantSubmodule_bot :
    IsPermInvariantSubmodule F n (⊥ : Submodule F (Fin n → F)) := by
  intro σ v hv; rw [Submodule.mem_bot] at hv ⊢; rw [hv, map_zero]

/-- The full module $\top$ is `Equiv.Perm (Fin n)`-invariant. -/
theorem isPermInvariantSubmodule_top :
    IsPermInvariantSubmodule F n (⊤ : Submodule F (Fin n → F)) := fun _ _ _ ↦ Submodule.mem_top

/-- The natural $F$-linear permutation representation of $\mathrm{Perm}(\mathrm{Fin}\,n)$ on
$F^n$, moving each standard basis vector $e_i$ to $e_{\sigma(i)}$. -/
def permRepresentation : Representation F (Equiv.Perm (Fin n)) (Fin n → F) where
  toFun σ := (permActionEquiv F n σ).toLinearMap
  map_one' := by ext v i; simp
  map_mul' _ _ := by ext v i; simp

/-- Definitional unfolding of `Equiv.Perm.permRepresentation`. -/
theorem permRepresentation_def (σ : Equiv.Perm (Fin n)) :
    permRepresentation F n σ = (permActionEquiv F n σ).toLinearMap := rfl

@[simp, grind =]
theorem permRepresentation_apply (σ : Equiv.Perm (Fin n)) (v : Fin n → F) :
    permRepresentation F n σ v = permActionEquiv F n σ v := rfl

/-- Action of `Equiv.Perm.permRepresentation` on standard basis vectors `Pi.single i c`. -/
theorem permRepresentation_single (σ : Equiv.Perm (Fin n)) (i : Fin n) (c : F) :
    permRepresentation F n σ (Pi.single i c) = Pi.single (σ i) c :=
  permActionEquiv_single F n σ i c

end PermRepresentation

section CommSemiringInvariance

variable (F : Type*) [CommSemiring F] (n : ℕ)

/-- The diagonal submodule $U_1$ is `Equiv.Perm (Fin n)`-invariant. -/
theorem isPermInvariantSubmodule_diagSubmodule :
    IsPermInvariantSubmodule F n (diagSubmodule F n) :=
  fun σ _ hv ↦ permActionEquiv_mem_diagSubmodule F n σ hv

/-- The zero-sum submodule $U_2$ is `Equiv.Perm (Fin n)`-invariant. -/
theorem isPermInvariantSubmodule_zeroSumSubmodule :
    IsPermInvariantSubmodule F n (zeroSumSubmodule F n) :=
  fun σ _ hv ↦ permActionEquiv_mem_zeroSumSubmodule F n σ hv

/-- Action of a group-ring generator `MonoidAlgebra.of F (Equiv.Perm (Fin n)) σ` on standard basis
vectors in the natural permutation module `(permRepresentation F n).asModule`. -/
theorem of_smul_asModuleEquiv_symm_single (σ : Equiv.Perm (Fin n)) (i : Fin n) (c : F) :
    MonoidAlgebra.of F (Equiv.Perm (Fin n)) σ •
        (permRepresentation F n).asModuleEquiv.symm (Pi.single i c) =
      (permRepresentation F n).asModuleEquiv.symm (Pi.single (σ i) c) := by
  rw [← Representation.asModuleEquiv_symm_map_rho, permRepresentation_single]

/-- Order isomorphism between `Equiv.Perm (Fin n)`-invariant $F$-submodules of `Fin n → F` and
`MonoidAlgebra F (Equiv.Perm (Fin n))`-submodules of the natural permutation module
`(permRepresentation F n).asModule`. -/
noncomputable def permInvariantSubmoduleOrderIso :
    {W : Submodule F (Fin n → F) // IsPermInvariantSubmodule F n W} ≃o
      Submodule (MonoidAlgebra F (Equiv.Perm (Fin n))) (permRepresentation F n).asModule :=
  OrderIso.trans
    { toFun := fun W : {W : Submodule F (Fin n → F) // IsPermInvariantSubmodule F n W} ↦
        ⟨W.1, (Representation.mem_invtSubmodule (permRepresentation F n)).mpr fun σ ↦
          (Module.End.mem_invtSubmodule _).mpr fun _ hv ↦ W.2 σ hv⟩
      invFun := fun W : (permRepresentation F n).invtSubmodule ↦
        ⟨W.1, fun σ _ hv ↦ (Module.End.mem_invtSubmodule _).mp
          ((Representation.mem_invtSubmodule (permRepresentation F n)).mp W.2 σ) hv⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
    (Representation.mapSubmodule (permRepresentation F n))

@[simp]
theorem mem_permInvariantSubmoduleOrderIso_iff
    (W : {W : Submodule F (Fin n → F) // IsPermInvariantSubmodule F n W})
    (x : (permRepresentation F n).asModule) :
    x ∈ permInvariantSubmoduleOrderIso F n W ↔
      (permRepresentation F n).asModuleEquiv x ∈ W.1 := by
  change x ∈ ((Representation.mapSubmodule (permRepresentation F n))
    ⟨W.1, (Representation.mem_invtSubmodule (permRepresentation F n)).mpr fun σ ↦
      (Module.End.mem_invtSubmodule _).mpr fun _ hv ↦ W.2 σ hv⟩) ↔ _
  change x ∈ (W.1.toAddSubmonoid.map (permRepresentation F n).asModuleEquiv.symm) ↔ _
  simp [LinearEquiv.symm_apply_eq]

@[simp]
theorem mem_coe_permInvariantSubmoduleOrderIso_symm_iff
    (M : Submodule (MonoidAlgebra F (Equiv.Perm (Fin n))) (permRepresentation F n).asModule)
    (v : Fin n → F) :
    v ∈ ((permInvariantSubmoduleOrderIso F n).symm M).1 ↔
      (permRepresentation F n).asModuleEquiv.symm v ∈ M := by
  rw [← (permInvariantSubmoduleOrderIso F n).apply_symm_apply M]
  simp only [OrderIso.symm_apply_apply, mem_permInvariantSubmoduleOrderIso_iff,
    LinearEquiv.apply_symm_apply]

end CommSemiringInvariance

section FieldClassification

variable {F : Type*} [Field F] {n : ℕ}

private lemma exists_perm_apply_pair {a b : Fin n} (hab : a ≠ b) {c d : Fin n} (hcd : c ≠ d) :
    ∃ τ : Equiv.Perm (Fin n), τ a = c ∧ τ b = d := by
  classical
  let τ₀ : Equiv.Perm (Fin n) := Equiv.swap a c
  have h1 : τ₀ a = c := Equiv.swap_apply_left a c
  have h2 : τ₀ b ≠ c := fun h ↦ hab (τ₀.injective (h.trans h1.symm).symm)
  exact ⟨Equiv.swap (τ₀ b) d * τ₀, by simp [h1, Equiv.swap_apply_of_ne_of_ne h2.symm hcd], by simp⟩

private lemma zeroSumSubmodule_le_of_notMem_diag {W : Submodule F (Fin n → F)}
    (hW : IsPermInvariantSubmodule F n W) {v : Fin n → F} (hv : v ∈ W)
    (hd : v ∉ diagSubmodule F n) : zeroSumSubmodule F n ≤ W := by
  classical
  have hex : ∃ a b : Fin n, v a ≠ v b := by
    by_contra! hall; apply hd; rw [mem_diagSubmodule_iff]
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · exact ⟨0, fun i ↦ Fin.elim0 i⟩
    · exact ⟨v ⟨0, hpos⟩, fun i ↦ hall i ⟨0, hpos⟩⟩
  obtain ⟨a, b, hvab⟩ := hex
  have hab : a ≠ b := fun h ↦ hvab (h ▸ rfl)
  have hdiff_mem : v - permActionEquiv F n (Equiv.swap a b) v ∈ W :=
    W.sub_mem hv (hW (Equiv.swap a b) hv)
  have hdiff_eq : v - permActionEquiv F n (Equiv.swap a b) v =
      (v a - v b) • (Pi.single a (1 : F) - Pi.single b (1 : F)) := funext fun i ↦ by
    simp only [Pi.sub_apply, permActionEquiv_apply, Equiv.symm_swap, Pi.smul_apply, smul_eq_mul,
      Pi.single_apply]
    by_cases hia : i = a
    · subst hia; simp [hab]
    · by_cases hib : i = b
      · subst hib; simp [Ne.symm hab]
      · simp [hia, hib, Equiv.swap_apply_of_ne_of_ne hia hib]
  rw [hdiff_eq] at hdiff_mem
  have hroot_ab : Pi.single a (1 : F) - Pi.single b (1 : F) ∈ W := by
    have hsmul := W.smul_mem (v a - v b)⁻¹ hdiff_mem
    rwa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hvab), one_smul] at hsmul
  have hroot_all : ∀ c d : Fin n, Pi.single c (1 : F) - Pi.single d (1 : F) ∈ W := fun c d ↦ by
    rcases eq_or_ne c d with rfl | hcd
    · rw [sub_self]; exact W.zero_mem
    · obtain ⟨τ, hτa, hτb⟩ := exists_perm_apply_pair hab hcd
      have hact := hW τ hroot_ab
      rwa [map_sub, permActionEquiv_single, permActionEquiv_single, hτa, hτb] at hact
  intro u hu; rw [mem_zeroSumSubmodule_iff] at hu
  have hu_eq : u = ∑ i : Fin n, u i • (Pi.single i (1 : F) - Pi.single a (1 : F)) :=
      funext fun j ↦ by
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Pi.single_apply,
      mul_sub, Finset.sum_sub_distrib]
    have h1 : ∑ i : Fin n, u i * (if j = i then (1 : F) else 0) = u j := by simp
    have h2 : ∑ i : Fin n, u i * (if j = a then (1 : F) else 0) = 0 := by
      rw [← Finset.sum_mul, hu, zero_mul]
    rw [h1, h2, sub_zero]
  rw [hu_eq]; exact Submodule.sum_mem W fun i _ ↦ W.smul_mem (u i) (hroot_all i a)

private lemma eq_top_of_zeroSumSubmodule_le_of_notMem_zeroSum {W : Submodule F (Fin n → F)}
    (hle : zeroSumSubmodule F n ≤ W) {u : Fin n → F} (huW : u ∈ W)
    (huz : u ∉ zeroSumSubmodule F n) : W = ⊤ := by
  rw [mem_zeroSumSubmodule_iff] at huz; refine top_unique fun x _ ↦ ?_
  let c : F := (∑ i : Fin n, x i) * (∑ i : Fin n, u i)⁻¹
  have hsub : x - c • u ∈ zeroSumSubmodule F n := by
    rw [mem_zeroSumSubmodule_iff]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [mul_assoc, inv_mul_cancel₀ huz, mul_one, sub_self]
  exact (sub_add_cancel x (c • u)) ▸ W.add_mem (hle hsub) (W.smul_mem c huW)

/-- **Single-vector generation of the permutation module**: if $W \le F^n$ is invariant under
$\mathrm{Perm}(\mathrm{Fin}\,n)$ and contains a vector $v$ lying in neither `diagSubmodule F n`
nor `zeroSumSubmodule F n`, then $W = \top$. -/
theorem eq_top_of_notMem_diag_of_notMem_zeroSum {W : Submodule F (Fin n → F)}
    (hW : IsPermInvariantSubmodule F n W) {v : Fin n → F} (hv : v ∈ W)
    (hd : v ∉ diagSubmodule F n) (hz : v ∉ zeroSumSubmodule F n) : W = ⊤ :=
  eq_top_of_zeroSumSubmodule_le_of_notMem_zeroSum (zeroSumSubmodule_le_of_notMem_diag hW hv hd) hv
    hz

/-- **Submodule classification for the natural permutation module**: over any field $F$ and for any
$n \in \mathbb{N}$, every $\mathrm{Perm}(\mathrm{Fin}\,n)$-invariant submodule of $F^n$ is one of
$\bot$, `diagSubmodule F n`, `zeroSumSubmodule F n`, or $\top$. -/
theorem eq_bot_or_diag_or_zeroSum_or_top_of_isPermInvariant {W : Submodule F (Fin n → F)}
    (hW : IsPermInvariantSubmodule F n W) :
    W = ⊥ ∨ W = diagSubmodule F n ∨ W = zeroSumSubmodule F n ∨ W = ⊤ := by
  by_cases hle_diag : W ≤ diagSubmodule F n
  · by_cases hbot : W = ⊥
    · exact Or.inl hbot
    · refine Or.inr (Or.inl (le_antisymm hle_diag ?_))
      obtain ⟨w, hwW, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
      obtain ⟨c, hc⟩ := (mem_diagSubmodule_iff F n).mp (hle_diag hwW)
      have hc0 : c ≠ 0 := fun h ↦ hw0 (funext fun i ↦ (hc i).trans h)
      have h1 : (fun _ : Fin n ↦ (1 : F)) = c⁻¹ • w := funext fun i ↦ by
        simp [hc i, inv_mul_cancel₀ hc0]
      rw [diagSubmodule_def, Submodule.span_singleton_le_iff_mem, h1]
      exact W.smul_mem c⁻¹ hwW
  · obtain ⟨v, hvW, hvd⟩ : ∃ v ∈ W, v ∉ diagSubmodule F n := by by_contra! hall; exact hle_diag hall
    have hle_zero : zeroSumSubmodule F n ≤ W := zeroSumSubmodule_le_of_notMem_diag hW hvW hvd
    by_cases hW_le : W ≤ zeroSumSubmodule F n
    · exact Or.inr (Or.inr (Or.inl (le_antisymm hW_le hle_zero)))
    · obtain ⟨u, huW, huz⟩ : ∃ u ∈ W, u ∉ zeroSumSubmodule F n := by
        by_contra! hall; exact hW_le hall
      exact Or.inr (Or.inr (Or.inr (eq_top_of_zeroSumSubmodule_le_of_notMem_zeroSum hle_zero huW
        huz)))

private lemma diagSubmodule_ne_bot_of_pos (hn : 1 ≤ n) : diagSubmodule F n ≠ ⊥ := fun hbot ↦ by
  have h1 := (mem_diagSubmodule_iff F n).mpr ⟨(1 : F), fun _ ↦ rfl⟩
  rw [hbot, Submodule.mem_bot] at h1; exact one_ne_zero (congrFun h1 ⟨0, hn⟩)

private lemma diagSubmodule_ne_top_of_two_le (hn : 2 ≤ n) : diagSubmodule F n ≠ ⊤ := fun htop ↦ by
  classical
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have h01 : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  obtain ⟨c, hc⟩ := (mem_diagSubmodule_iff F n).mp
    (htop.symm ▸ Submodule.mem_top : Pi.single i₀ (1 : F) ∈ diagSubmodule F n)
  exact one_ne_zero ((by simpa [i₀] using hc i₀ : (1 : F) = c).trans
    (by simpa [h01.symm] using hc i₁ : (0 : F) = c).symm)

private lemma zeroSumSubmodule_ne_bot_of_two_le (hn : 2 ≤ n) :
    zeroSumSubmodule F n ≠ ⊥ := fun hbot ↦ by
  classical
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have h01 : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  let v : Fin n → F := Pi.single i₀ 1 - Pi.single i₁ 1
  have hv : v ∈ zeroSumSubmodule F n := by rw [mem_zeroSumSubmodule_iff]; simp [v]
  rw [hbot, Submodule.mem_bot] at hv
  have hv0 : v i₀ = 0 := congrFun hv i₀
  simp [v, h01] at hv0

private lemma zeroSumSubmodule_ne_top_of_pos (hn : 1 ≤ n) :
    zeroSumSubmodule F n ≠ ⊤ := fun htop ↦ by
  classical
  have hmem : Pi.single (⟨0, hn⟩ : Fin n) (1 : F) ∈ zeroSumSubmodule F n :=
    htop.symm ▸ Submodule.mem_top
  rw [mem_zeroSumSubmodule_iff] at hmem; simp at hmem

/-- For $2 \le n$ over any field $F$, the set of proper nontrivial
$\mathrm{Perm}(\mathrm{Fin}\,n)$-invariant submodules of $F^n$ equals
`{diagSubmodule F n, zeroSumSubmodule F n}`. -/
theorem properNontrivialPermSubmodules_eq (hn : 2 ≤ n) :
    {W : Submodule F (Fin n → F) | IsPermInvariantSubmodule F n W ∧ W ≠ ⊥ ∧ W ≠ ⊤} =
      {diagSubmodule F n, zeroSumSubmodule F n} := by
  ext W; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨hW, hne_bot, hne_top⟩ ↦ ?_, ?_⟩
  · rcases eq_bot_or_diag_or_zeroSum_or_top_of_isPermInvariant hW with rfl | rfl | rfl | rfl
    · exact absurd rfl hne_bot
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact absurd rfl hne_top
  · rintro (rfl | rfl)
    · exact ⟨isPermInvariantSubmodule_diagSubmodule F n,
        diagSubmodule_ne_bot_of_pos (by omega), diagSubmodule_ne_top_of_two_le hn⟩
    · exact ⟨isPermInvariantSubmodule_zeroSumSubmodule F n,
        zeroSumSubmodule_ne_bot_of_two_le hn, zeroSumSubmodule_ne_top_of_pos (by omega)⟩

/-- Exact parameter characterization of when `diagSubmodule F n` and `zeroSumSubmodule F n` are
distinct submodules of $F^n$ over a field $F$. -/
theorem diagSubmodule_ne_zeroSumSubmodule_iff :
    diagSubmodule F n ≠ zeroSumSubmodule F n ↔
      n = 1 ∨ 3 ≤ n ∨ (n = 2 ∧ ringChar F ≠ 2) := by
  rcases n with _ | _ | _ | m
  · simp [Subsingleton.elim (diagSubmodule F 0) (zeroSumSubmodule F 0)]
  · simp only [ne_eq, true_or, iff_true]; intro heq
    have h1 := (mem_diagSubmodule_iff F 1).mpr ⟨(1 : F), fun _ ↦ rfl⟩
    rw [heq, mem_zeroSumSubmodule_iff] at h1; simp at h1
  · simp only [ne_eq, Nat.reduceEqDiff, Nat.reduceLeDiff, true_and, false_or]
    refine ⟨fun hne hchar ↦ hne ?_, fun hchar heq ↦ ?_⟩
    · have : CharP F 2 := hchar ▸ ringChar.of_eq rfl
      ext v; rw [mem_diagSubmodule_iff, mem_zeroSumSubmodule_iff, Fin.sum_univ_two]
      refine ⟨fun ⟨c, hc⟩ ↦ by rw [hc 0, hc 1, CharTwo.add_self_eq_zero], fun hsum ↦ ⟨v 0, ?_⟩⟩
      intro i; fin_cases i
      · rfl
      · change v 1 = v 0; rw [eq_neg_of_add_eq_zero_right hsum, CharTwo.neg_eq]
    · have h1 := (mem_diagSubmodule_iff F 2).mpr ⟨(1 : F), fun _ ↦ rfl⟩
      rw [heq, mem_zeroSumSubmodule_iff, Fin.sum_univ_two] at h1
      have hdvd : ringChar F ∣ 2 :=
        ringChar.dvd (by rw [Nat.cast_two, ← one_add_one_eq_two]; exact h1)
      rcases CharP.char_is_prime_or_zero F (ringChar F) with hp | h0
      · exact hchar ((Nat.dvd_prime Nat.prime_two).mp hdvd |>.resolve_left hp.ne_one)
      · rw [h0, zero_dvd_iff] at hdvd; omega
  · simp only [ne_eq, show 3 ≤ m + 3 by omega, true_or, or_true, iff_true]
    classical
    intro heq
    let i₀ : Fin (m + 3) := ⟨0, by omega⟩
    let i₁ : Fin (m + 3) := ⟨1, by omega⟩
    let i₂ : Fin (m + 3) := ⟨2, by omega⟩
    let v : Fin (m + 3) → F := Pi.single i₀ 1 - Pi.single i₁ 1
    have hvz : v ∈ zeroSumSubmodule F (m + 3) := by rw [mem_zeroSumSubmodule_iff]; simp [v]
    rw [← heq, mem_diagSubmodule_iff] at hvz; obtain ⟨c, hc⟩ := hvz
    have hv0 : v i₀ = 1 := by simp [v, i₀, i₁]
    have hv2 : v i₂ = 0 := by simp [v, i₀, i₁, i₂]
    exact one_ne_zero (hv0.symm.trans ((hc i₀).trans ((hc i₂).symm.trans hv2)))

/-- At $n = 1$ over any field $F$, there are no proper nontrivial
$\mathrm{Perm}(\mathrm{Fin}\,1)$-invariant submodules of $F^1$. -/
theorem properNontrivialPermSubmodules_one_eq_empty :
    {W : Submodule F (Fin 1 → F) | IsPermInvariantSubmodule F 1 W ∧ W ≠ ⊥ ∧ W ≠ ⊤} = ∅ := by
  ext W; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
  intro _ hne_bot hne_top
  obtain ⟨w, hwW, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  have hw0_ne : w 0 ≠ 0 := fun h ↦ hw0 (funext fun i ↦ by rw [Subsingleton.elim i 0, h]; rfl)
  refine hne_top (top_unique fun x _ ↦ ?_)
  have hx : x = (x 0 * (w 0)⁻¹) • w := funext fun i ↦ by
    rw [Subsingleton.elim i 0]; simp [mul_assoc, inv_mul_cancel₀ hw0_ne]
  exact hx ▸ W.smul_mem _ hwW

/-- Over a field $F$, the natural permutation module $F^n$ has exactly $2$ proper nontrivial
$\mathrm{Perm}(\mathrm{Fin}\,n)$-invariant submodules if and only if $3 \le n$ or
($n = 2$ and $\mathrm{char}(F) \ne 2$). -/
theorem ncard_properNontrivialPermSubmodules_eq_two_iff :
    {W : Submodule F (Fin n → F) | IsPermInvariantSubmodule F n W ∧ W ≠ ⊥ ∧ W ≠ ⊤}.ncard = 2 ↔
      3 ≤ n ∨ (n = 2 ∧ ringChar F ≠ 2) := by
  rcases lt_or_ge n 2 with hn2 | hn2
  · interval_cases n
    · have hemp : {W : Submodule F (Fin 0 → F) |
          IsPermInvariantSubmodule F 0 W ∧ W ≠ ⊥ ∧ W ≠ ⊤} = ∅ := by
        ext W; simp [Subsingleton.elim W ⊥]
      rw [hemp]; simp
    · rw [properNontrivialPermSubmodules_one_eq_empty]; simp
  · rw [properNontrivialPermSubmodules_eq hn2]
    by_cases hne : diagSubmodule F n = zeroSumSubmodule F n
    · rw [hne, Set.pair_eq_singleton, Set.ncard_singleton]
      exact ⟨fun h ↦ absurd h (by decide), fun hor ↦
        absurd hne (diagSubmodule_ne_zeroSumSubmodule_iff.mpr (Or.inr hor))⟩
    · rw [Set.ncard_pair hne]; simp only [true_iff]
      rcases diagSubmodule_ne_zeroSumSubmodule_iff.mp hne with rfl | h3 | h2
      · omega
      · exact Or.inl h3
      · exact Or.inr h2

/-- For $3 \le n$ over any field $F$, the natural permutation module $F^n$ has exactly $2$ proper
nontrivial $\mathrm{Perm}(\mathrm{Fin}\,n)$-invariant submodules. -/
theorem ncard_properNontrivialPermSubmodules_eq_two (hn : 3 ≤ n) :
    {W : Submodule F (Fin n → F) | IsPermInvariantSubmodule F n W ∧ W ≠ ⊥ ∧ W ≠ ⊤}.ncard = 2 :=
  ncard_properNontrivialPermSubmodules_eq_two_iff.mpr (Or.inl hn)

/-- Boundary witness at $(F, n) = (\mathbb{F}_2, 2)$: the diagonal and zero-sum submodules of
$\mathbb{F}_2^2$ coincide. -/
theorem diagSubmodule_eq_zeroSumSubmodule_zmod2_two :
    diagSubmodule (ZMod 2) 2 = zeroSumSubmodule (ZMod 2) 2 := by
  by_contra hne
  rcases (diagSubmodule_ne_zeroSumSubmodule_iff (F := ZMod 2) (n := 2)).mp hne with
    h1 | h3 | ⟨_, hne2⟩
  · omega
  · omega
  · exact hne2 (ZMod.ringChar_zmod_n 2)

/-- Boundary witness at $(F, n) = (\mathbb{F}_2, 2)$: the natural permutation module
$\mathbb{F}_2^2$ has exactly $1$ proper nontrivial $\mathrm{Perm}(\mathrm{Fin}\,2)$-invariant
submodule rather than $2$. -/
theorem ncard_properNontrivialPermSubmodules_zmod2_two :
    {W : Submodule (ZMod 2) (Fin 2 → ZMod 2) |
      IsPermInvariantSubmodule (ZMod 2) 2 W ∧ W ≠ ⊥ ∧ W ≠ ⊤}.ncard = 1 := by
  rw [properNontrivialPermSubmodules_eq (by omega), diagSubmodule_eq_zeroSumSubmodule_zmod2_two,
    Set.pair_eq_singleton, Set.ncard_singleton]

end FieldClassification

section CharDichotomy

variable {F : Type*} [Field F] {p n : ℕ} [CharP F p]

/-- Over a field $F$ of characteristic $p$, if $p \mid n$ then `diagSubmodule F n` is contained in
`zeroSumSubmodule F n`. -/
theorem diagSubmodule_le_zeroSumSubmodule_of_dvd (hp : p ∣ n) :
    diagSubmodule F n ≤ zeroSumSubmodule F n :=
  diagSubmodule_le_zeroSumSubmodule_iff.mpr ((CharP.cast_eq_zero_iff F p n).mpr hp)

/-- Over a field $F$ of characteristic $p$, if $p \nmid n$ then $F^n$ is the internal direct sum of
`diagSubmodule F n` and `zeroSumSubmodule F n`. -/
theorem isCompl_diagSubmodule_zeroSumSubmodule_of_not_dvd (hnp : ¬ p ∣ n) :
    IsCompl (diagSubmodule F n) (zeroSumSubmodule F n) := by
  have hcast : (n : F) ≠ 0 := fun h0 ↦ hnp ((CharP.cast_eq_zero_iff F p n).mp h0)
  refine IsCompl.of_eq ?_ ?_
  · rw [Submodule.eq_bot_iff]; intro v hv
    obtain ⟨hvd, hvz⟩ := Submodule.mem_inf.mp hv
    obtain ⟨c, hc⟩ := (mem_diagSubmodule_iff F n).mp hvd
    rw [mem_zeroSumSubmodule_iff] at hvz
    have hc0 : c = 0 := (mul_eq_zero.mp (by simpa [hc] using hvz : (n : F) * c = 0)).resolve_left
      hcast
    exact funext fun i ↦ (hc i).trans hc0
  · rw [eq_top_iff]; intro v _
    let c : F := (∑ i : Fin n, v i) * (n : F)⁻¹
    let d : Fin n → F := fun _ ↦ c
    have hd : d ∈ diagSubmodule F n := (mem_diagSubmodule_iff F n).mpr ⟨c, fun _ ↦ rfl⟩
    have hz : v - d ∈ zeroSumSubmodule F n := by
      rw [mem_zeroSumSubmodule_iff]
      simp only [d, Pi.sub_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      rw [mul_comm (n : F) c, mul_assoc, inv_mul_cancel₀ hcast, mul_one, sub_self]
    exact Submodule.mem_sup.mpr ⟨d, hd, v - d, hz, add_sub_cancel d v⟩

end CharDichotomy

end Equiv.Perm

/-! ### Strips, Supports, Subdirect Subgroups, and Scott's Lemma -/

namespace Subgroup

open _root_.Subgroup

section StripDefs

variable {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)]

/-- A subgroup $X \le \prod_{i : \iota} G_i$ is a *strip* if for every coordinate $i$, the
projection $X \varrho_i$ is either trivial or isomorphic to $X$. -/
def IsStrip (X : Subgroup (∀ i, G i)) : Prop :=
  ∀ i : ι, X.map (Pi.evalMonoidHom G i) = ⊥ ∨ Nonempty (X.map (Pi.evalMonoidHom G i) ≃* X)

/-- Definitional unfolding of `Subgroup.IsStrip`. -/
theorem isStrip_def (X : Subgroup (∀ i, G i)) :
    IsStrip X =
      ∀ i : ι, X.map (Pi.evalMonoidHom G i) = ⊥ ∨ Nonempty (X.map (Pi.evalMonoidHom G i) ≃* X) :=
  rfl

@[simp, grind =]
theorem isStrip_iff {X : Subgroup (∀ i, G i)} :
    IsStrip X ↔
      ∀ i : ι, X.map (Pi.evalMonoidHom G i) = ⊥ ∨ Nonempty (X.map (Pi.evalMonoidHom G i) ≃* X) :=
  Iff.rfl

/-- The *support* of a subgroup $X \le \prod_{i : \iota} G_i$ is the set of coordinates $i$ on
which the projection of $X$ is nontrivial. -/
def stripSupport (X : Subgroup (∀ i, G i)) : Set ι :=
  {i : ι | X.map (Pi.evalMonoidHom G i) ≠ ⊥}

/-- Definitional unfolding of `Subgroup.stripSupport`. -/
theorem stripSupport_def (X : Subgroup (∀ i, G i)) :
    stripSupport X = {i : ι | X.map (Pi.evalMonoidHom G i) ≠ ⊥} := rfl

@[simp, grind =]
theorem mem_stripSupport_iff {X : Subgroup (∀ i, G i)} {i : ι} :
    i ∈ stripSupport X ↔ X.map (Pi.evalMonoidHom G i) ≠ ⊥ := Iff.rfl

/-- Elementwise characterization of `Subgroup.stripSupport`. -/
theorem mem_stripSupport_iff_exists_ne_one {X : Subgroup (∀ i, G i)} {i : ι} :
    i ∈ stripSupport X ↔ ∃ x ∈ X, x i ≠ 1 := by
  rw [mem_stripSupport_iff, ne_eq, Subgroup.eq_bot_iff_forall]
  simp only [Subgroup.mem_map, Pi.evalMonoidHom_apply, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, not_forall]
  exact ⟨fun ⟨x, hx, hne⟩ ↦ ⟨x, hx, hne⟩, fun ⟨x, hx, hne⟩ ↦ ⟨x, hx, hne⟩⟩

@[simp]
theorem stripSupport_bot : stripSupport (⊥ : Subgroup (∀ i, G i)) = ∅ := by
  ext i; simp [mem_stripSupport_iff]

/-- Two subgroups $X_1, X_2 \le \prod_{i : \iota} G_i$ have *disjoint strip supports* if
`Disjoint (stripSupport X₁) (stripSupport X₂)`. -/
def AreDisjointStrips (X₁ X₂ : Subgroup (∀ i, G i)) : Prop :=
  Disjoint (stripSupport X₁) (stripSupport X₂)

/-- Definitional unfolding of `Subgroup.AreDisjointStrips`. -/
theorem areDisjointStrips_def (X₁ X₂ : Subgroup (∀ i, G i)) :
    AreDisjointStrips X₁ X₂ = Disjoint (stripSupport X₁) (stripSupport X₂) := rfl

@[simp, grind =]
theorem areDisjointStrips_iff {X₁ X₂ : Subgroup (∀ i, G i)} :
    AreDisjointStrips X₁ X₂ ↔ Disjoint (stripSupport X₁) (stripSupport X₂) := Iff.rfl

/-- Subgroups with disjoint supports intersect trivially. -/
theorem AreDisjointStrips.inf_eq_bot {X₁ X₂ : Subgroup (∀ i, G i)}
    (h : AreDisjointStrips X₁ X₂) : X₁ ⊓ X₂ = ⊥ := by
  rw [eq_bot_iff]; intro x ⟨hx₁, hx₂⟩; rw [Subgroup.mem_bot]; ext i
  by_cases hi : i ∈ stripSupport X₁
  · have hi₂ : i ∉ stripSupport X₂ := Set.disjoint_left.mp h hi
    rw [mem_stripSupport_iff_exists_ne_one] at hi₂; push Not at hi₂; exact hi₂ x hx₂
  · rw [mem_stripSupport_iff_exists_ne_one] at hi; push Not at hi; exact hi x hx₁

/-- A subgroup $X \le \prod_{i : \iota} G_i$ is a *full strip* if it is a strip and projects
surjectively onto $G_i$ for every $i \in \mathrm{stripSupport}(X)$. -/
def IsFullStrip (X : Subgroup (∀ i, G i)) : Prop :=
  IsStrip X ∧ ∀ i ∈ stripSupport X, X.map (Pi.evalMonoidHom G i) = ⊤

/-- Definitional unfolding of `Subgroup.IsFullStrip`. -/
theorem isFullStrip_def (X : Subgroup (∀ i, G i)) :
    IsFullStrip X = (IsStrip X ∧ ∀ i ∈ stripSupport X, X.map (Pi.evalMonoidHom G i) = ⊤) := rfl

@[simp, grind =]
theorem isFullStrip_iff {X : Subgroup (∀ i, G i)} :
    IsFullStrip X ↔ IsStrip X ∧ ∀ i ∈ stripSupport X, X.map (Pi.evalMonoidHom G i) = ⊤ := Iff.rfl

/-- Every full strip is a strip. -/
theorem IsFullStrip.isStrip {X : Subgroup (∀ i, G i)} (h : IsFullStrip X) : IsStrip X := h.1

/-- A subgroup $X \le \prod_{i : \iota} G_i$ is a *nontrivial strip* if it is a strip whose support
contains at least two distinct coordinates (`(stripSupport X).Nontrivial`). -/
def IsNontrivialStrip (X : Subgroup (∀ i, G i)) : Prop :=
  IsStrip X ∧ (stripSupport X).Nontrivial

/-- Definitional unfolding of `Subgroup.IsNontrivialStrip`. -/
theorem isNontrivialStrip_def (X : Subgroup (∀ i, G i)) :
    IsNontrivialStrip X = (IsStrip X ∧ (stripSupport X).Nontrivial) := rfl

@[simp, grind =]
theorem isNontrivialStrip_iff {X : Subgroup (∀ i, G i)} :
    IsNontrivialStrip X ↔ IsStrip X ∧ (stripSupport X).Nontrivial := Iff.rfl

/-- Every nontrivial strip is a strip. -/
theorem IsNontrivialStrip.isStrip {X : Subgroup (∀ i, G i)} (h : IsNontrivialStrip X) :
    IsStrip X := h.1

/-- On a finite index type $\iota$, a subgroup $X$ is a nontrivial strip if and only if it is a
strip and `2 ≤ (stripSupport X).ncard`. -/
theorem isNontrivialStrip_iff_ncard [Finite ι] {X : Subgroup (∀ i, G i)} :
    IsNontrivialStrip X ↔ IsStrip X ∧ 2 ≤ (stripSupport X).ncard :=
  and_congr_right' Set.one_lt_ncard_iff_nontrivial.symm

/-- A subgroup $K \le \prod_{i : \iota} G_i$ is *subdirect* if every coordinate projection
$K \varrho_i$ equals $\top$. -/
def IsSubdirect (K : Subgroup (∀ i, G i)) : Prop :=
  ∀ i : ι, K.map (Pi.evalMonoidHom G i) = ⊤

/-- Definitional unfolding of `Subgroup.IsSubdirect`. -/
theorem isSubdirect_def (K : Subgroup (∀ i, G i)) :
    IsSubdirect K = ∀ i : ι, K.map (Pi.evalMonoidHom G i) = ⊤ := rfl

@[simp, grind =]
theorem isSubdirect_iff {K : Subgroup (∀ i, G i)} :
    IsSubdirect K ↔ ∀ i : ι, K.map (Pi.evalMonoidHom G i) = ⊤ := Iff.rfl

/-- Surjectivity characterization of `Subgroup.IsSubdirect`. -/
theorem isSubdirect_iff_surjective {K : Subgroup (∀ i, G i)} :
    IsSubdirect K ↔ ∀ i : ι, Function.Surjective (fun k : K ↦ k.1 i) := by
  rw [isSubdirect_iff]
  refine forall_congr' fun i ↦ ⟨fun htop g ↦ ?_, fun hsurj ↦ top_unique fun g _ ↦ ?_⟩
  · obtain ⟨k, hk, rfl⟩ := (htop.symm ▸ Subgroup.mem_top g : g ∈ K.map (Pi.evalMonoidHom G i))
    exact ⟨⟨k, hk⟩, rfl⟩
  · obtain ⟨⟨k, hk⟩, rfl⟩ := hsurj g; exact ⟨k, hk, rfl⟩

/-- The full direct product $\top$ is a subdirect subgroup. -/
theorem isSubdirect_top : IsSubdirect (⊤ : Subgroup (∀ i, G i)) := by
  rw [isSubdirect_iff_surjective]; intro i g; classical
  exact ⟨⟨Pi.mulSingle i g, Subgroup.mem_top _⟩, by simp⟩

/-- In a finite strip $X$, each coordinate projection onto $i \in \mathrm{stripSupport}(X)$ has
trivial kernel on $X$. -/
theorem IsStrip.eq_one_of_apply_eq_one {X : Subgroup (∀ i, G i)} [Finite X] (hX : IsStrip X)
    {i : ι} (hi : i ∈ stripSupport X) {x : ∀ i, G i} (hx : x ∈ X) (hxi : x i = 1) : x = 1 := by
  obtain ⟨e⟩ := (hX i).resolve_left hi
  let p : X → X.map (Pi.evalMonoidHom G i) := fun y ↦ ⟨y.1 i, y.1, y.2, rfl⟩
  have hp_surj : Function.Surjective p := fun ⟨_, y, hy, rfl⟩ ↦ ⟨⟨y, hy⟩, rfl⟩
  have hp_inj : Function.Injective p := Function.Injective.of_comp (f := e.toEquiv)
    (Finite.injective_iff_surjective.mpr (e.toEquiv.surjective.comp hp_surj))
  exact congrArg Subtype.val (hp_inj (Subtype.ext hxi : p ⟨x, hx⟩ = p 1))

end StripDefs

section HeterogeneousScott

private lemma hetFinPi_generated_by_mulSingle :
    ∀ {m : ℕ} {T : Fin m → Type*} [∀ a, Group (T a)] {S : Subgroup (∀ a : Fin m, T a)},
      (∀ (a : Fin m) (t : T a), MonoidHom.mulSingle T a t ∈ S) → S = ⊤
  | 0, _, _, S, _ => top_unique fun f _ ↦ (Subsingleton.elim f 1).symm ▸ S.one_mem
  | m + 1, T, _, S, hS => by
      refine top_unique fun f _ ↦ ?_
      let T' : Fin m → Type _ := fun a ↦ T a.castSucc
      let emb : (∀ a : Fin m, T' a) →* (∀ a : Fin (m + 1), T a) :=
        { toFun := fun g ↦ Fin.snoc (α := T) g 1
          map_one' := funext fun j ↦ Fin.lastCases (by simp) (fun a ↦ by simp) j
          map_mul' := fun g₁ g₂ ↦ funext fun j ↦ Fin.lastCases (by simp) (fun a ↦ by simp) j }
      have hS' : S.comap emb = ⊤ := hetFinPi_generated_by_mulSingle fun a t ↦ by
        have heq : emb (MonoidHom.mulSingle T' a t) = MonoidHom.mulSingle T a.castSucc t :=
          funext fun j ↦ Fin.lastCases (by simp [emb, (Fin.castSucc_ne_last a).symm])
            (fun l ↦ by
              by_cases hla : l = a
              · subst hla; simp [emb, T']
              · simp [emb, T', hla]) j
        change emb (MonoidHom.mulSingle T' a t) ∈ S; rw [heq]; exact hS a.castSucc t
      let f' : ∀ a : Fin m, T' a := fun a ↦ f a.castSucc
      have hf'_mem : emb f' ∈ S := (hS'.symm ▸ Subgroup.mem_top f' : f' ∈ S.comap emb)
      have hmul : emb f' * MonoidHom.mulSingle T (Fin.last m) (f (Fin.last m)) = f :=
        funext fun j ↦ Fin.lastCases (by simp [emb])
          (fun a ↦ by simp [emb, f', Fin.castSucc_ne_last]) j
      exact hmul ▸ S.mul_mem hf'_mem (hS (Fin.last m) (f (Fin.last m)))

private lemma hetCoordFactor_normal {m : ℕ} {T : Fin m → Type*} [∀ a, Group (T a)] (a : Fin m) :
    ((MonoidHom.mulSingle T a).range).Normal := ⟨by
  rintro _ ⟨t, rfl⟩ g; refine ⟨g a * t * (g a)⁻¹, funext fun b ↦ ?_⟩
  by_cases hba : b = a
  · subst hba; simp
  · simp [hba]⟩

private theorem eq_top_of_surjective_pair_hetFinPi :
    ∀ {m : ℕ} {T : Fin m → Type*} [∀ a, Group (T a)] [∀ a, Group.IsNonabelianSimple (T a)]
      (S : Subgroup (∀ a : Fin m, T a)),
      (∀ a : Fin m, Function.Surjective (fun s : S ↦ s.1 a)) →
      (∀ a b : Fin m, a ≠ b → Function.Surjective (fun s : S ↦ (s.1 a, s.1 b))) →
      S = ⊤
  | 0, _, _, _, S, _, _ => top_unique fun f _ ↦ (Subsingleton.elim f 1).symm ▸ S.one_mem
  | 1, _, _, _, S, h1, _ => top_unique fun f _ ↦ by
      obtain ⟨⟨s, hs⟩, h0⟩ := h1 0 (f 0)
      exact (funext fun a ↦ by rw [Subsingleton.elim a 0]; exact h0 : s = f) ▸ hs
  | m + 2, T, _, hT, S, h1, h2 => by
      let T' : Fin (m + 1) → Type _ := fun a ↦ T a.castSucc
      let π : (∀ a : Fin (m + 2), T a) →* (∀ a : Fin (m + 1), T' a) :=
        { toFun := fun f a ↦ f a.castSucc, map_one' := rfl, map_mul' := fun _ _ ↦ rfl }
      have hπS : S.map π = ⊤ := eq_top_of_surjective_pair_hetFinPi (S.map π)
        (fun a t ↦ let ⟨⟨s, hs⟩, hst⟩ := h1 a.castSucc t; ⟨⟨π s, ⟨s, hs, rfl⟩⟩, hst⟩)
        (fun a b hab p ↦
          let ⟨⟨s, hs⟩, hst⟩ :=
            h2 a.castSucc b.castSucc (fun h ↦ hab (Fin.castSucc_injective _ h)) p
          ⟨⟨π s, ⟨s, hs, rfl⟩⟩, hst⟩)
      let last : Fin (m + 2) := Fin.last (m + 1)
      let K : Subgroup (T last) := S.comap (MonoidHom.mulSingle T last)
      have hKnorm : K.Normal := ⟨fun t ht u ↦ by
        obtain ⟨⟨s, hs⟩, hsu⟩ := h1 last u; dsimp only at hsu
        have hconj := S.mul_mem (S.mul_mem hs ht) (S.inv_mem hs)
        have heq : s * MonoidHom.mulSingle T last t * s⁻¹ =
            MonoidHom.mulSingle T last (u * t * u⁻¹) := funext fun j ↦
          Fin.lastCases (by simp [last, hsu]) (fun a ↦ by simp [last, Fin.castSucc_ne_last]) j
        change MonoidHom.mulSingle T last (u * t * u⁻¹) ∈ S; exact heq ▸ hconj⟩
      rcases (hT last).toIsSimpleGroup.eq_bot_or_eq_top_of_normal K with hKbot | hKtop
      · exfalso
        have hπ_inj : Function.Injective (π.comp S.subtype) := by
          rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]; intro ⟨s, hs⟩ hker
          have hcast : ∀ a : Fin (m + 1), s a.castSucc = 1 := fun a ↦ congrFun hker a
          have hsing : s = MonoidHom.mulSingle T last (s last) := funext fun j ↦
            Fin.lastCases (by simp [last])
              (fun a ↦ by simp [last, Fin.castSucc_ne_last, hcast a]) j
          have hmem : s last ∈ K := by
            change MonoidHom.mulSingle T last (s last) ∈ S; exact hsing ▸ hs
          rw [hKbot, Subgroup.mem_bot] at hmem
          exact Subgroup.mem_bot.mpr (Subtype.ext (by change s = 1; rw [hsing, hmem, map_one]))
        have hπ_surj : Function.Surjective (π.comp S.subtype) := fun f ↦
          let ⟨s, hs, hsf⟩ := (hπS.symm ▸ Subgroup.mem_top f : f ∈ S.map π); ⟨⟨s, hs⟩, hsf⟩
        let eπ : (∀ a : Fin (m + 1), T' a) ≃* S :=
          (MulEquiv.ofBijective (π.comp S.subtype) ⟨hπ_inj, hπ_surj⟩).symm
        let ψ : (∀ a : Fin (m + 1), T' a) →* T last :=
          (Pi.evalMonoidHom T last).comp (S.subtype.comp eπ.toMonoidHom)
        have hψ_surj : Function.Surjective ψ := fun t ↦
          let ⟨s, hst⟩ := h1 last t; ⟨eπ.symm s, by simpa [ψ] using hst⟩
        have hcomp_dich : ∀ a : Fin (m + 1),
            (ψ.comp (MonoidHom.mulSingle T' a)).range = ⊥ ∨
            (ψ.comp (MonoidHom.mulSingle T' a)).range = ⊤ := fun a ↦ by
          let L : Subgroup (∀ b : Fin (m + 1), T' b) := (MonoidHom.mulSingle T' a).range
          have hLnorm : L.Normal := hetCoordFactor_normal a
          have hRnorm : (L.map ψ).Normal := ⟨fun y ⟨x, hx, hy⟩ t ↦ by
            obtain ⟨g, rfl⟩ := hψ_surj t; subst hy
            exact ⟨g * x * g⁻¹, hLnorm.conj_mem x hx g, by simp [map_mul, map_inv]⟩⟩
          have hEq : L.map ψ = (ψ.comp (MonoidHom.mulSingle T' a)).range := by ext t; simp [L]
          rw [← hEq]; exact (hT last).toIsSimpleGroup.eq_bot_or_eq_top_of_normal (L.map ψ)
        have hex : ∃ a₀ : Fin (m + 1), (ψ.comp (MonoidHom.mulSingle T' a₀)).range = ⊤ := by
          by_contra hall; push Not at hall
          have hker : ψ.ker = ⊤ := hetFinPi_generated_by_mulSingle fun a t ↦ by
            have hbot := (hcomp_dich a).resolve_right (hall a)
            have hm : ψ (MonoidHom.mulSingle T' a t) ∈
                (ψ.comp (MonoidHom.mulSingle T' a)).range := ⟨t, rfl⟩
            rwa [hbot, Subgroup.mem_bot] at hm
          have : Nontrivial (T last) := (hT last).toIsSimpleGroup.toNontrivial
          obtain ⟨t, ht⟩ := exists_ne (1 : T last); obtain ⟨f, rfl⟩ := hψ_surj t
          exact ht (hker.symm ▸ Subgroup.mem_top f : f ∈ ψ.ker)
        obtain ⟨a₀, ha₀⟩ := hex
        have hdep : ∀ f : (∀ a : Fin (m + 1), T' a), f a₀ = 1 → ψ f = 1 := fun f hf0 ↦ by
          have hcomm : ∀ u : T last, ψ f * u = u * ψ f := fun u ↦ by
            obtain ⟨x, rfl⟩ := (ha₀.symm ▸ Subgroup.mem_top u :
              u ∈ (ψ.comp (MonoidHom.mulSingle T' a₀)).range)
            have hfx : f * MonoidHom.mulSingle T' a₀ x =
                MonoidHom.mulSingle T' a₀ x * f := funext fun j ↦ by
              by_cases hja : j = a₀
              · subst hja; simp [hf0]
              · simp [hja]
            simpa only [MonoidHom.comp_apply, ← map_mul] using congrArg ψ hfx
          have hZ : ψ f ∈ Subgroup.center (T last) :=
            Subgroup.mem_center_iff.mpr fun u ↦ (hcomm u).symm
          rwa [(hT last).center_eq_bot, Subgroup.mem_bot] at hZ
        have : Nontrivial (T last) := (hT last).toIsSimpleGroup.toNontrivial
        obtain ⟨t, ht⟩ := exists_ne (1 : T last)
        obtain ⟨s, hs⟩ := h2 a₀.castSucc last (Fin.castSucc_ne_last a₀) (1, t)
        have hsa₀ : (π s.1) a₀ = 1 := congrArg Prod.fst hs
        have hslast : s.1 last = t := congrArg Prod.snd hs
        have hψeq : ψ (π s.1) = s.1 last := by
          have he : eπ (π s.1) = s := eπ.apply_symm_apply s
          change (eπ (π s.1)).1 last = s.1 last; rw [he]
        exact ht (hslast ▸ hψeq ▸ hdep (π s.1) hsa₀)
      · refine top_unique fun f _ ↦ ?_
        obtain ⟨s, hs, hsf⟩ := (hπS.symm ▸ Subgroup.mem_top _ : π f ∈ S.map π)
        have hdiff : s⁻¹ * f = MonoidHom.mulSingle T last ((s last)⁻¹ * f last) :=
          funext fun j ↦ Fin.lastCases (by simp [last])
            (fun a ↦ by
              have ha : s a.castSucc = f a.castSucc := congrFun hsf a
              simp [last, Fin.castSucc_ne_last, ha]) j
        have hkm : (s last)⁻¹ * f last ∈ K := hKtop.symm ▸ Subgroup.mem_top _
        simpa [mul_assoc] using S.mul_mem hs (hdiff.symm ▸ hkm : s⁻¹ * f ∈ S)

private lemma exists_setoid_of_isSubdirect {ι : Type*} {G : ι → Type*}
    [∀ i, Group (G i)] [hG : ∀ i, Group.IsNonabelianSimple (G i)]
    {H : Subgroup (∀ i, G i)} (hsurj : ∀ i : ι, Function.Surjective (fun h : H ↦ h.1 i)) :
    ∃ r : Setoid ι,
      (∀ i j : ι, r.r i j ↔ ¬ Function.Surjective (fun h : H ↦ (h.1 i, h.1 j))) ∧
      ∀ i j : ι, r.r i j → ∃ β : G i ≃* G j, ∀ h : H, h.1 j = β (h.1 i) := by
  let rel : ι → ι → Prop := fun i j ↦ ¬ Function.Surjective (fun h : H ↦ (h.1 i, h.1 j))
  have hrel_iff : ∀ i j : ι, rel i j ↔ ∃ β : G i ≃* G j, ∀ h : H, h.1 j = β (h.1 i) := fun i j ↦ by
    let p : (∀ l, G l) →* G i × G j := MonoidHom.prod (Pi.evalMonoidHom G i) (Pi.evalMonoidHom G j)
    have hsurj_iff : Function.Surjective (fun h : H ↦ (h.1 i, h.1 j)) ↔ H.map p = ⊤ :=
      ⟨fun hs ↦ top_unique fun q _ ↦ let ⟨⟨h, hh⟩, hq⟩ := hs q; ⟨h, hh, hq⟩,
       fun htop q ↦ let ⟨h, hh, hqh⟩ := (htop.symm ▸ Subgroup.mem_top q : q ∈ H.map p)
         ⟨⟨h, hh⟩, hqh⟩⟩
    have h1 : Function.Surjective (fun x : H.map p ↦ x.1.1) := fun t ↦
      let ⟨⟨h, hh⟩, hht⟩ := hsurj i t; ⟨⟨p h, ⟨h, hh, rfl⟩⟩, hht⟩
    have h2 : Function.Surjective (fun x : H.map p ↦ x.1.2) := fun t ↦
      let ⟨⟨h, hh⟩, hht⟩ := hsurj j t; ⟨⟨p h, ⟨h, hh, rfl⟩⟩, hht⟩
    refine ⟨fun hns ↦ ?_, fun ⟨β, hβ⟩ hsur ↦ ?_⟩
    · rcases eq_top_or_exists_mulEquiv_of_subdirect_prod (H.map p) h1 h2 with htop | ⟨β, hβ⟩
      · exact (hns (hsurj_iff.mpr htop)).elim
      · exact ⟨β, fun h ↦ (hβ (p h)).mp ⟨h.1, h.2, rfl⟩⟩
    · have : Nontrivial (G j) := (hG j).toIsSimpleGroup.toNontrivial
      obtain ⟨t, ht⟩ := exists_ne (1 : G j); obtain ⟨h, hh⟩ := hsur (1, t)
      have h1' : h.1 i = 1 := congrArg Prod.fst hh
      have h2' : h.1 j = t := congrArg Prod.snd hh
      have hβh := hβ h; rw [h1', h2', map_one] at hβh; exact ht hβh
  refine ⟨{ r := rel
            iseqv :=
              { refl := fun i ↦ (hrel_iff i i).mpr ⟨MulEquiv.refl (G i), fun _ ↦ rfl⟩
                symm := fun {i j} hij ↦ let ⟨β, hβ⟩ := (hrel_iff i j).mp hij
                  (hrel_iff j i).mpr ⟨β.symm, fun h ↦ by rw [hβ h, MulEquiv.symm_apply_apply]⟩
                trans := fun {i j l} hij hjl ↦
                  let ⟨β₁, hβ₁⟩ := (hrel_iff i j).mp hij; let ⟨β₂, hβ₂⟩ := (hrel_iff j l).mp hjl
                  (hrel_iff i l).mpr ⟨β₁.trans β₂, fun h ↦ by rw [hβ₂ h, hβ₁ h]; rfl⟩ } },
    fun _ _ ↦ Iff.rfl, fun i j hij ↦ (hrel_iff i j).mp hij⟩

/-- **Scott's lemma for subdirect subgroups of finite products of nonabelian simple groups**: every
subdirect subgroup $H \le \prod_{i : \iota} G_i$ of a finite product of nonabelian simple groups
decomposes as the internal and external direct product of pairwise disjoint full strips indexed by a
partition $P$ of $\iota$. -/
theorem exists_partition_fullStrip_mulEquiv_of_isSubdirect {ι : Type*} [Finite ι] {G : ι → Type*}
    [∀ i, Group (G i)] [hG : ∀ i, Group.IsNonabelianSimple (G i)]
    {H : Subgroup (∀ i, G i)} (hH : IsSubdirect H) :
    ∃ (P : Set (Set ι)) (X : P → Subgroup (∀ i, G i)) (e : (∀ B : P, X B) ≃* H),
      Setoid.IsPartition P ∧
      (∀ B : P, X B ≤ H ∧ IsFullStrip (X B) ∧ stripSupport (X B) = B.1) ∧
      Pairwise (fun B₁ B₂ : P ↦ AreDisjointStrips (X B₁) (X B₂)) ∧
      ⨆ B : P, X B = H ∧
      ∀ (f : ∀ B : P, X B) (B : P) (i : ι), i ∈ B.1 →
        (e f : ∀ j, G j) i = (f B : ∀ j, G j) i := by
  classical
  have hsurj := isSubdirect_iff_surjective.mp hH
  obtain ⟨r, hr_iff, hr_equiv⟩ := exists_setoid_of_isSubdirect hsurj
  let P : Set (Set ι) := r.classes
  have hP : Setoid.IsPartition P := Setoid.isPartition_classes r
  let rep (B : P) : ι := (Setoid.nonempty_of_mem_partition hP B.2).some
  have hrep_mem : ∀ B : P, rep B ∈ B.1 := fun B ↦ (Setoid.nonempty_of_mem_partition hP B.2).some_mem
  have hr_of_mem : ∀ (B : P) {i j : ι}, i ∈ B.1 → j ∈ B.1 → r.r i j :=
    fun ⟨_, _, rfl⟩ _ _ hi hj ↦ r.iseqv.trans hi (r.iseqv.symm hj)
  let clsOf (i : ι) : P := ⟨{x : ι | r.r x i}, r.mem_classes i⟩
  have hmem_clsOf : ∀ i : ι, i ∈ (clsOf i).1 := fun i ↦ r.iseqv.refl i
  have hclsOf_eq : ∀ {B : P} {i : ι}, i ∈ B.1 → clsOf i = B := fun {B i} hi ↦
    Subtype.ext (Setoid.eq_of_mem_classes (clsOf i).2 (hmem_clsOf i) B.2 hi)
  let α (B : P) (i : ι) (hi : i ∈ B.1) : G (rep B) ≃* G i :=
    (hr_equiv (rep B) i (hr_of_mem B (hrep_mem B) hi)).choose
  have hα_spec : ∀ (B : P) (i : ι) (hi : i ∈ B.1) (h : H), h.1 i = α B i hi (h.1 (rep B)) :=
    fun B i hi ↦ (hr_equiv (rep B) i (hr_of_mem B (hrep_mem B) hi)).choose_spec
  let embed : (∀ B : P, G (rep B)) →* (∀ i : ι, G i) :=
    { toFun := fun g i ↦ α (clsOf i) i (hmem_clsOf i) (g (clsOf i))
      map_one' := funext fun i ↦ by simp
      map_mul' := fun g₁ g₂ ↦ funext fun i ↦ by simp [map_mul] }
  have hembed_apply_of_mem : ∀ (g : ∀ B : P, G (rep B)) (B : P) (i : ι) (hi : i ∈ B.1),
      embed g i = α B i hi (g B) := fun _ _ _ hi ↦ by cases hclsOf_eq hi; rfl
  have hembed_inj : Function.Injective embed := fun g₁ g₂ hg ↦ funext fun B ↦ by
    have hi := congrFun hg (rep B)
    rw [hembed_apply_of_mem g₁ B (rep B) (hrep_mem B),
      hembed_apply_of_mem g₂ B (rep B) (hrep_mem B)] at hi
    exact (α B (rep B) (hrep_mem B)).injective hi
  have hembed_H : ∀ h : H, embed (fun B : P ↦ h.1 (rep B)) = h.1 := fun h ↦
    funext fun i ↦ (hα_spec (clsOf i) i (hmem_clsOf i) h).symm
  let _ : Fintype P := Fintype.ofFinite P
  let m : ℕ := Fintype.card P
  let eP : Fin m ≃ P := (Fintype.equivFin P).symm
  let resP : (∀ B : P, G (rep B)) ≃* (∀ a : Fin m, G (rep (eP a))) :=
    { (Equiv.piCongrLeft (fun B : P ↦ G (rep B)) eP).symm with map_mul' := fun _ _ ↦ rfl }
  let toFinPi : (∀ a : Fin m, G (rep (eP a))) ≃* (∀ B : P, G (rep B)) := resP.symm
  let S : Subgroup (∀ a : Fin m, G (rep (eP a))) := H.comap (embed.comp toFinPi.toMonoidHom)
  have hH_in_S : ∀ h : H, (fun a : Fin m ↦ h.1 (rep (eP a))) ∈ S := fun h ↦ by
    change embed (resP.symm (resP (fun B : P ↦ h.1 (rep B)))) ∈ H
    rw [MulEquiv.symm_apply_apply, hembed_H h]; exact h.2
  have hS_top : S = ⊤ := eq_top_of_surjective_pair_hetFinPi S
    (fun a t ↦ let ⟨h, hh⟩ := hsurj (rep (eP a)) t; ⟨⟨fun b ↦ h.1 (rep (eP b)), hH_in_S h⟩, hh⟩)
    (fun a b hab ⟨t₁, t₂⟩ ↦ by
      have hnr : ¬ r.r (rep (eP a)) (rep (eP b)) := fun hr ↦ by
        obtain ⟨y, hy⟩ := (eP b).2
        have hmem_b : rep (eP b) ∈ (eP b).1 := hrep_mem (eP b)
        rw [hy] at hmem_b
        have hmem_ab : rep (eP a) ∈ (eP b).1 := by rw [hy]; exact r.iseqv.trans hr hmem_b
        exact hab (eP.injective (Subtype.ext
          (Setoid.eq_of_mem_classes (eP a).2 (hrep_mem (eP a)) (eP b).2 hmem_ab)))
      obtain ⟨h, hh⟩ := not_not.mp ((hr_iff _ _).not.mp hnr) (t₁, t₂)
      exact ⟨⟨fun c ↦ h.1 (rep (eP c)), hH_in_S h⟩, hh⟩)
  have hembed_mem : ∀ g : (∀ B : P, G (rep B)), embed g ∈ H := fun g ↦ by
    have hm_S : toFinPi.symm g ∈ S := hS_top.symm ▸ Subgroup.mem_top _
    change embed (toFinPi (toFinPi.symm g)) ∈ H at hm_S
    rwa [MulEquiv.apply_symm_apply] at hm_S
  let singleB (B : P) : G (rep B) →* (∀ i : ι, G i) :=
    embed.comp (MonoidHom.mulSingle (fun B' : P ↦ G (rep B')) B)
  let X (B : P) : Subgroup (∀ i, G i) := (singleB B).range
  have hsingle_inj : ∀ B : P, Function.Injective (singleB B) := fun B t₁ t₂ ht ↦
    by simpa using congrFun (hembed_inj ht) B
  let eB (B : P) : G (rep B) ≃* X B :=
    MulEquiv.ofBijective (singleB B).rangeRestrict
      ⟨fun t₁ t₂ ht ↦ hsingle_inj B (congrArg Subtype.val ht), fun ⟨_, t, ht⟩ ↦ ⟨t, Subtype.ext ht⟩⟩
  have hsingle_apply_mem : ∀ (B : P) (t : G (rep B)) {i : ι} (hi : i ∈ B.1),
      singleB B t i = α B i hi t := fun B t {i} hi ↦ by
    change embed (MonoidHom.mulSingle (fun B' : P ↦ G (rep B')) B t) i = _
    rw [hembed_apply_of_mem _ B i hi, MonoidHom.mulSingle_apply, Pi.mulSingle_eq_same]
  have hsingle_apply_notMem : ∀ (B : P) (t : G (rep B)) {i : ι} (hi : i ∉ B.1),
      singleB B t i = 1 := fun B t {i} hi ↦ by
    change embed (MonoidHom.mulSingle (fun B' : P ↦ G (rep B')) B t) i = 1
    have hne : clsOf i ≠ B := fun hEq ↦ hi (hEq ▸ hmem_clsOf i)
    rw [hembed_apply_of_mem _ (clsOf i) i (hmem_clsOf i), MonoidHom.mulSingle_apply,
      Pi.mulSingle_eq_of_ne hne, map_one]
  have hsupp : ∀ B : P, stripSupport (X B) = B.1 := fun B ↦ by
    ext i; rw [mem_stripSupport_iff_exists_ne_one]
    refine ⟨fun ⟨_, ⟨t, rfl⟩, hne⟩ ↦ by by_contra hi; exact hne (hsingle_apply_notMem B t hi),
      fun hi ↦ ?_⟩
    have : Nontrivial (G i) := (hG i).toIsSimpleGroup.toNontrivial
    obtain ⟨u, hu⟩ := exists_ne (1 : G i)
    refine ⟨singleB B ((α B i hi).symm u), ⟨(α B i hi).symm u, rfl⟩, ?_⟩
    rwa [hsingle_apply_mem B _ hi, MulEquiv.apply_symm_apply]
  have hfull : ∀ B : P, IsFullStrip (X B) := fun B ↦ by
    have hmap_top : ∀ {i : ι}, i ∈ B.1 → (X B).map (Pi.evalMonoidHom G i) = ⊤ := fun {i} hi ↦
      top_unique fun u _ ↦ ⟨singleB B ((α B i hi).symm u), ⟨(α B i hi).symm u, rfl⟩,
        by simp [hsingle_apply_mem B _ hi]⟩
    have hmap_bot : ∀ {i : ι}, i ∉ B.1 → (X B).map (Pi.evalMonoidHom G i) = ⊥ := fun {i} hi ↦ by
      rw [eq_bot_iff]; rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩; rw [Subgroup.mem_bot]
      exact hsingle_apply_notMem B t hi
    refine ⟨fun i ↦ ?_, fun i hi ↦ hmap_top ((hsupp B) ▸ hi)⟩
    by_cases hi : i ∈ B.1
    · exact Or.inr (hmap_top hi ▸ ⟨Subgroup.topEquiv.trans ((α B i hi).symm.trans (eB B))⟩)
    · exact Or.inl (hmap_bot hi)
  let embedH : (∀ B : P, G (rep B)) ≃* H :=
    MulEquiv.ofBijective (embed.codRestrict H hembed_mem)
      ⟨fun g₁ g₂ hg ↦ hembed_inj (congrArg Subtype.val hg),
       fun h ↦ ⟨fun B ↦ h.1 (rep B), Subtype.ext (hembed_H h)⟩⟩
  let e : (∀ B : P, X B) ≃* H := (MulEquiv.piCongrRight fun B ↦ (eB B).symm).trans embedH
  refine ⟨P, X, e, hP, fun B ↦ ⟨by rintro _ ⟨t, rfl⟩; exact hembed_mem _, hfull B, hsupp B⟩,
    ?_, ?_, fun f B i hi ↦ ?_⟩
  · intro B₁ B₂ hne; rw [areDisjointStrips_iff, hsupp B₁, hsupp B₂]
    exact hP.pairwiseDisjoint B₁.2 B₂.2 (Subtype.coe_ne_coe.mpr hne)
  · refine le_antisymm (iSup_le fun B ↦ by rintro _ ⟨t, rfl⟩; exact hembed_mem _) (fun h hh ↦ ?_)
    have hsup_top : (⨆ B : P, X B).comap (embed.comp toFinPi.toMonoidHom) = ⊤ :=
      hetFinPi_generated_by_mulSingle fun a t ↦ by
        have hres : resP (MonoidHom.mulSingle (fun B : P ↦ G (rep B)) (eP a) t) =
            MonoidHom.mulSingle (fun b : Fin m ↦ G (rep (eP b))) a t := funext fun b ↦ by
          change MonoidHom.mulSingle (fun B : P ↦ G (rep B)) (eP a) t (eP b) = _
          by_cases hba : b = a
          · subst hba; simp
          · simp [hba, eP.injective.ne hba]
        have hto : toFinPi (MonoidHom.mulSingle (fun b : Fin m ↦ G (rep (eP b))) a t) =
            MonoidHom.mulSingle (fun B : P ↦ G (rep B)) (eP a) t := by
          change resP.symm _ = _; rw [← hres, MulEquiv.symm_apply_apply]
        change embed (toFinPi (MonoidHom.mulSingle _ a t)) ∈ ⨆ B : P, X B
        rw [hto]; exact le_iSup X (eP a) ⟨t, rfl⟩
    have hm : resP (fun B : P ↦ h (rep B)) ∈
        (⨆ B : P, X B).comap (embed.comp toFinPi.toMonoidHom) := hsup_top.symm ▸ Subgroup.mem_top _
    change embed (resP.symm (resP (fun B : P ↦ h (rep B)))) ∈ ⨆ B : P, X B at hm
    rwa [MulEquiv.symm_apply_apply, hembed_H ⟨h, hh⟩] at hm
  · change embed (fun B' : P ↦ (eB B').symm (f B')) i = (f B : ∀ j, G j) i
    have hfB : (f B : ∀ j, G j) = singleB B ((eB B).symm (f B)) := by
      change (f B).1 = (eB B ((eB B).symm (f B))).1; rw [MulEquiv.apply_symm_apply]
    rw [hembed_apply_of_mem _ B i hi, hfB, hsingle_apply_mem B _ hi]

end HeterogeneousScott

section PermPrimitivity

/-- **Primitive `Equiv.Perm (Fin m)` dichotomy for subdirect subgroups**: if $R \le T^m$ is a
subdirect subgroup for a nonabelian simple group $T$ and every coordinate permutation
$\sigma \in \mathrm{Perm}(\mathrm{Fin}\,m)$ preserves $R$ up to coordinate automorphisms of $T$,
then either $R = \top$ or $R$ is a full twisted diagonal subgroup. -/
theorem eq_top_or_exists_fullDiagonal_of_perm_invariant {T : Type*} [Group T]
    [Group.IsNonabelianSimple T] {m : ℕ} {R : Subgroup (Fin m → T)} (hR : IsSubdirect R)
    (hinv : ∀ σ : Equiv.Perm (Fin m), ∃ π : Fin m → MulAut T,
      ∀ f ∈ R, (fun i ↦ π i (f (σ⁻¹ i))) ∈ R) :
    R = ⊤ ∨ ∃ α : Fin m → MulAut T, ∀ f : Fin m → T,
      f ∈ R ↔ ∀ i j : Fin m, (α i).symm (f i) = (α j).symm (f j) := by
  classical
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · exact Or.inl (top_unique fun f _ ↦ (Subsingleton.elim f 1).symm ▸ R.one_mem)
  obtain ⟨r, α, hr_iff, hR_mem⟩ :=
    exists_setoid_diagonal_of_surjective_eval R (isSubdirect_iff_surjective.mp hR)
  have hr_perm : ∀ (σ : Equiv.Perm (Fin m)) {i j : Fin m}, r.r i j → r.r (σ i) (σ j) := by
    intro σ i j hij; rw [hr_iff] at hij ⊢; intro hsurj_σ; apply hij
    obtain ⟨π, hπ⟩ := hinv σ⁻¹
    rintro ⟨t₁, t₂⟩
    obtain ⟨d, hd⟩ := hsurj_σ ((π i).symm t₁, (π j).symm t₂)
    have hd₁ : d.1 (σ i) = (π i).symm t₁ := congrArg Prod.fst hd
    have hd₂ : d.1 (σ j) = (π j).symm t₂ := congrArg Prod.snd hd
    refine ⟨⟨fun k ↦ π k (d.1 (σ k)), by simpa using hπ d.1 d.2⟩, ?_⟩
    ext <;> simp [hd₁, hd₂]
  let i₀ : Fin m := ⟨0, hm_pos⟩
  let B : Set (Fin m) := {j : Fin m | r.r i₀ j}
  have hB_block : MulAction.IsBlock (Equiv.Perm (Fin m)) B := by
    rw [MulAction.isBlock_iff_smul_eq_of_mem]; intro σ a ha hσa
    have hr_i₀_σi₀ : r.r i₀ (σ i₀) := r.iseqv.trans hσa (r.iseqv.symm (hr_perm σ ha))
    ext x; simp only [Set.mem_smul_set_iff_inv_smul_mem, Equiv.Perm.smul_def, B, Set.mem_ofPred_eq]
    exact ⟨fun hpre ↦ r.iseqv.trans hr_i₀_σi₀ (by simpa using hr_perm σ hpre), fun hx ↦ by
      simpa using hr_perm σ⁻¹ (r.iseqv.trans (r.iseqv.symm hr_i₀_σi₀) hx)⟩
  rcases hB_block.subsingleton_or_eq_univ with hsub | huniv
  · refine Or.inl (top_unique fun f _ ↦ (hR_mem f).mpr fun i j hij ↦ ?_)
    let σ : Equiv.Perm (Fin m) := Equiv.swap i i₀
    have hσi : σ i = i₀ := Equiv.swap_apply_left i i₀
    have hσj_mem : σ j ∈ B := by change r.r i₀ (σ j); rw [← hσi]; exact hr_perm σ hij
    rw [σ.injective (hσi.trans (hsub (r.iseqv.refl i₀) hσj_mem))]
  · have hall_r : ∀ i j : Fin m, r.r i j := fun i j ↦ by
      have hi : i ∈ B := huniv ▸ Set.mem_univ i
      have hj : j ∈ B := huniv ▸ Set.mem_univ j
      exact r.iseqv.trans (r.iseqv.symm hi) hj
    exact Or.inr ⟨α, fun f ↦ (hR_mem f).trans ⟨fun h i j ↦ h i j (hall_r i j), fun h i j _ ↦ h i j⟩⟩

/-- If a subdirect subgroup $R \le T^m$ ($T$ nonabelian simple) is preserved up to coordinate
automorphisms by `Equiv.Perm (Fin m)` and contains an element that is nontrivial in one coordinate
and trivial in another, then $R = \top$. -/
theorem eq_top_of_perm_invariant_of_exists_ne_one_and_eq_one {T : Type*} [Group T]
    [Group.IsNonabelianSimple T] {m : ℕ} {R : Subgroup (Fin m → T)} (hR : IsSubdirect R)
    (hinv : ∀ σ : Equiv.Perm (Fin m), ∃ π : Fin m → MulAut T,
      ∀ f ∈ R, (fun i ↦ π i (f (σ⁻¹ i))) ∈ R)
    {f : Fin m → T} (hf : f ∈ R) {i j : Fin m} (hfi : f i ≠ 1) (hfj : f j = 1) : R = ⊤ := by
  rcases eq_top_or_exists_fullDiagonal_of_perm_invariant hR hinv with htop | ⟨α, hα⟩
  · exact htop
  · have hij := (hα f).mp hf i j; rw [hfj, map_one] at hij
    exact absurd ((map_eq_one_iff (α i).symm (α i).symm.injective).mp hij) hfi

/-- If a subdirect subgroup $R \le T^m$ ($T$ nonabelian simple) is preserved up to coordinate
automorphisms by `Equiv.Perm (Fin m)` and contains an element whose coordinates at $i$ and $j$ have
different orders, then $R = \top$. -/
theorem eq_top_of_perm_invariant_of_exists_orderOf_ne {T : Type*} [Group T]
    [Group.IsNonabelianSimple T] {m : ℕ} {R : Subgroup (Fin m → T)} (hR : IsSubdirect R)
    (hinv : ∀ σ : Equiv.Perm (Fin m), ∃ π : Fin m → MulAut T,
      ∀ f ∈ R, (fun i ↦ π i (f (σ⁻¹ i))) ∈ R)
    {f : Fin m → T} (hf : f ∈ R) {i j : Fin m} (hord : orderOf (f i) ≠ orderOf (f j)) :
    R = ⊤ := by
  rcases eq_top_or_exists_fullDiagonal_of_perm_invariant hR hinv with htop | ⟨α, hα⟩
  · exact htop
  · exact absurd ((MulEquiv.orderOf_eq (α i).symm (f i)).symm.trans
      ((congrArg orderOf ((hα f).mp hf i j)).trans (MulEquiv.orderOf_eq (α j).symm (f j)))) hord

end PermPrimitivity

end Subgroup

end Papers.arxiv_0807_1214
