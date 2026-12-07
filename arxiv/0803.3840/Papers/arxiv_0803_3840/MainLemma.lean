module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Bukh, "Set families with a forbidden
   subposet", arXiv:0803.3840, https://arxiv.org/abs/0803.3840. Original paper copyright (c)
   2008 the author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SetFamily.ForbiddenSubposet
public import Papers.arxiv_0803_3840.MarkedChainCount
public import Papers.arxiv_0803_3840.TreePosetBasic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Papers.arxiv_0803_3840.TreePosetLeafInterval

/-!
# Spanning Marked-Chain Embedding for Saturated Tree-Hasse Posets

This module formalizes the core inductive embedding lemma of Boris Bukh, *Set families with a
forbidden subposet* (`arXiv:0803.3840v3`), proving that any sufficiently large family $\mathcal{L}$
of $k$-marked chains in a middle-layer, chain-bounded set family
$\mathcal{F} \subseteq \mathcal{P}(\mathrm{Fin}\,n)$ supports an injective monotone embedding of
any chain-saturated finite poset $P$ of height $k \ge 2$ whose Hasse diagram is a tree.

## Main declarations

All declarations below reside in `namespace Papers.arxiv_0803_3840`:

- `exists_embedding_spanning_markedChains`: repaired sharp inductive form of Bukh's core embedding
  lemma, yielding an injective monotone map $\pi : P \to \mathcal{F}$ together with a spanning
  family of maximal chains of $P$ whose images are marker sets of $k$-marked chains in
  $\mathcal{L}$.
- `isWeakSubposet_of_card_markedChains_ge`: immediate weak-subposet corollary
  `Order.IsWeakSubposet P (ℱ : Set (Finset (Fin n)))`.
- `exists_embedding_all_maximal_chains_markedChainsIn`: when $\mathcal{L}$ is the full family
  `markedChainsIn (Order.posetDepth P) ℱ`, every maximal chain of $P$ maps onto the marker set of
  some $k$-marked chain in $\mathcal{L}$.

## Source correspondence

From `treeposetturan.tex`:

- Lemma 7 (lines 428–555):
  `Papers.arxiv_0803_3840.exists_embedding_spanning_markedChains`,
  `Papers.arxiv_0803_3840.isWeakSubposet_of_card_markedChains_ge`, and
  `Papers.arxiv_0803_3840.exists_embedding_all_maximal_chains_markedChainsIn`.

## Formalization Notes

In Lemma 7 (lines 428–441, specifically lines 439–440), the paper states that every
maximal chain of the embedded copy of $P$ belongs to $\mathcal{L}$ for an arbitrary subfamily
$\mathcal{L}$; as documented in `README.md` (`## Formalization Notes`) and
`Papers/arxiv_0803_3840/MainLemmaCounterexample.lean`, the inductive proof constructs and requires
only a spanning family of maximal chains in $\mathcal{L}$ (one through every $p \in P$), which
suffices for all downstream applications and recovers all maximal chains when
$\mathcal{L} = \mathrm{markedChainsIn}\,k\,\mathcal{F}$.
-/

public section

namespace Papers.arxiv_0803_3840

open Finset
open scoped FinsetFamily

/-! ### 1. Auxiliary chain and order-duality helpers -/

section Helpers

private lemma maximal_isChain_map_ofDual {P : Type*} [PartialOrder P]
    {C : Finset Pᵒᵈ}
    (hC : Maximal (fun S : Finset Pᵒᵈ ↦ IsChain (· ≤ ·) (S : Set Pᵒᵈ)) C) :
    Maximal (fun S : Finset P ↦ IsChain (· ≤ ·) (S : Set P))
      (C.map OrderDual.ofDual.toEmbedding) := by
  have hmap_ch : ∀ {S : Finset Pᵒᵈ},
      IsChain (· ≤ ·) ((S.map OrderDual.ofDual.toEmbedding : Finset P) : Set P) ↔
        IsChain (· ≤ ·) (S : Set Pᵒᵈ) := by
    intro S
    constructor
    · intro h a ha b hb hne
      have h' := h (mem_coe.mpr (mem_map.mpr ⟨a, mem_coe.mp ha, rfl⟩))
        (mem_coe.mpr (mem_map.mpr ⟨b, mem_coe.mp hb, rfl⟩)) (by simpa using hne)
      exact h'.symm
    · intro h a ha b hb hne
      obtain ⟨x, hx, rfl⟩ := mem_map.mp (mem_coe.mp ha)
      obtain ⟨y, hy, rfl⟩ := mem_map.mp (mem_coe.mp hb)
      have hxy : x ≠ y := fun hEq ↦ hne (congrArg OrderDual.ofDual hEq)
      exact (h (mem_coe.mpr hx) (mem_coe.mpr hy) hxy).symm
  refine ⟨hmap_ch.mpr hC.1, fun D hD hCD ↦ ?_⟩
  let Dd : Finset Pᵒᵈ := D.map OrderDual.toDual.toEmbedding
  have hDd_eq : Dd.map OrderDual.ofDual.toEmbedding = D := by
    ext x; simp [Dd]
  have hDd_ch : IsChain (· ≤ ·) (Dd : Set Pᵒᵈ) := hmap_ch.mp (hDd_eq.symm ▸ hD)
  have hCDd : C ⊆ Dd := fun x hx ↦
    mem_map.mpr ⟨OrderDual.ofDual x, hCD (mem_map.mpr ⟨x, hx, rfl⟩), rfl⟩
  have hDdC : Dd ⊆ C := hC.2 hDd_ch hCDd
  intro x hx
  exact mem_map.mpr ⟨OrderDual.toDual x, hDdC (mem_map.mpr ⟨x, hx, rfl⟩), rfl⟩

private lemma isChain_compls_of_isChain {n : ℕ} {C : Finset (Finset (Fin n))}
    (hC : IsChain (· ⊆ ·) (C : Set (Finset (Fin n)))) :
    IsChain (· ⊆ ·) ((Cᶜˢ : Finset (Finset (Fin n))) : Set (Finset (Fin n))) := by
  intro A hA B hB hne
  rw [mem_coe, mem_compls] at hA hB
  have hne' : Aᶜ ≠ Bᶜ := fun hEq ↦ hne (compl_injective hEq)
  exact (hC hA hB hne').symm.imp (fun h ↦ compl_le_compl_iff_le.mp h)
    (fun h ↦ compl_le_compl_iff_le.mp h)

private lemma card_inter_compls_eq {n : ℕ} (C ℱ : Finset (Finset (Fin n))) :
    #(C ∩ ℱᶜˢ) = #(Cᶜˢ ∩ ℱ) := by
  have heq : (C ∩ ℱᶜˢ)ᶜˢ = Cᶜˢ ∩ ℱ := by
    ext X
    simp [mem_compls]
  rw [← card_compls (C ∩ ℱᶜˢ), heq]

private lemma card_filter_le_fin {k : ℕ} (j : Fin k) :
    #((Finset.univ : Finset (Fin k)).filter fun i : Fin k ↦ i ≤ j) = j.1 + 1 := by
  have heq : ((Finset.univ : Finset (Fin k)).filter fun i : Fin k ↦ i ≤ j).image Fin.val =
      Finset.range (j.1 + 1) := by
    ext r
    simp only [mem_image, mem_filter, mem_univ, true_and, mem_range]
    constructor
    · rintro ⟨i, hij, rfl⟩
      exact Nat.lt_succ_of_le hij
    · intro hr
      exact ⟨⟨r, lt_of_lt_of_le hr j.isLt⟩, Nat.lt_succ_iff.mp hr, rfl⟩
  rw [← card_image_of_injective _ Fin.val_injective, heq, card_range]

private lemma exists_maximalBooleanChain_superset {n : ℕ} {D : Finset (Finset (Fin n))}
    (hD : IsChain (· ⊆ ·) (D : Set (Finset (Fin n)))) :
    ∃ M : Finset (Finset (Fin n)), D ⊆ M ∧ IsMaximalBooleanChain M := by
  classical
  obtain ⟨M, hDM, hM_max⟩ := exists_maximal_isChain_superset (P := Finset (Fin n)) hD
  refine ⟨M, hDM, (isMaximalBooleanChain_def M).mpr ⟨hM_max.1, fun S hS hMS X hXS ↦ ?_⟩⟩
  let S' : Finset (Finset (Fin n)) := S.toFinset
  have hS'_ch : IsChain (· ≤ ·) (S' : Set (Finset (Fin n))) := by
    simpa [S'] using hS
  have hMS' : M ⊆ S' := fun Y hYM ↦ Set.mem_toFinset.mpr (hMS hYM)
  exact hM_max.2 hS'_ch hMS' (Set.mem_toFinset.mpr hXS)

end Helpers

/-! ### 2. Base case, duality reduction, and lower leaf-interval inductive step -/

section CoreInduction

private theorem exists_embedding_spanning_markedChains_base {P : Type*} [PartialOrder P]
    [Fintype P] {k : ℕ} (hk_eq : k = Order.posetDepth P) (hk : 2 ≤ k)
    (hch : IsChain (· ≤ ·) (Set.univ : Set P)) {n K : ℕ} (hn : 1 ≤ n)
    {ℱ : Finset (Finset (Fin n))}
    {𝓛 : Finset (Finset (Finset (Fin n)) × (Fin k → Finset (Fin n)))}
    (h𝓛 : ∀ L ∈ 𝓛, IsMarkedChainIn k ℱ L)
    (hcard : (((Fintype.card P + 1).choose 2 : ℝ) * (4 : ℝ) ^ (K + 1) / (n : ℝ)) *
      (n.factorial : ℝ) ≤ (#𝓛 : ℝ)) :
    ∃ π : P → Finset (Fin n), Function.Injective π ∧ Monotone π ∧ (∀ p, π p ∈ ℱ) ∧
      ∀ p : P, ∃ C : Finset P, p ∈ C ∧
        Maximal (fun S : Finset P ↦ IsChain (· ≤ ·) (S : Set P)) C ∧
        ∃ L ∈ 𝓛, Set.range L.2 = π '' (C : Set P) := by
  have hcardP : k = Fintype.card P := hk_eq.trans (posetDepth_eq_card_of_isChain_univ hch)
  have hchoose_pos : (0 : ℝ) < ((Fintype.card P + 1).choose 2 : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have h𝓛_pos : (0 : ℝ) < (#𝓛 : ℝ) := lt_of_lt_of_le (by positivity) hcard
  obtain ⟨L, hL𝓛⟩ := card_pos.mp (Nat.cast_pos.mp h𝓛_pos)
  obtain ⟨hL_mc, hL_mem⟩ := isMarkedChainIn_iff.mp (h𝓛 L hL𝓛)
  obtain ⟨_, _, hL_anti⟩ := isMarkedChain_iff.mp hL_mc
  obtain ⟨f, hf_strict, hf_range⟩ :=
    exists_strictMono_range_eq_of_isChain (C := (Finset.univ : Finset P)) (by simpa using hch)
  have hcard_univ : k = #(Finset.univ : Finset P) := by rw [card_univ]; exact hcardP
  let g : Fin k → P := fun i ↦ f (Fin.cast hcard_univ i)
  have hg_strict : StrictMono g := fun _ _ hij ↦ hf_strict (Fin.lt_def.mpr hij)
  have hg_bij : Function.Bijective g := by
    refine ⟨hg_strict.injective, fun p ↦ ?_⟩
    have hp : p ∈ Set.range f := by rw [hf_range]; simp
    obtain ⟨j, rfl⟩ := hp
    exact ⟨Fin.cast hcard_univ.symm j, congrArg f (Fin.ext rfl)⟩
  let e : Fin k ≃ P := Equiv.ofBijective g hg_bij
  let π : P → Finset (Fin n) := fun p ↦ L.2 (e.symm p).rev
  have hπ_inj : Function.Injective π :=
    hL_anti.injective.comp (Fin.rev_injective.comp e.symm.injective)
  have hπ_mono : Monotone π := by
    intro p q hpq
    have hle : e.symm p ≤ e.symm q := by
      have hp_eq : g (e.symm p) = p := e.apply_symm_apply p
      have hq_eq : g (e.symm q) = q := e.apply_symm_apply q
      exact hg_strict.le_iff_le.mp (by rwa [hp_eq, hq_eq])
    exact hL_anti.antitone (Fin.rev_le_rev.mpr hle)
  refine ⟨π, hπ_inj, hπ_mono, fun p ↦ hL_mem _, fun p ↦ ⟨Finset.univ, mem_univ p, ?_, L, hL𝓛, ?_⟩⟩
  · exact ⟨by simpa using hch, fun D _ _ ↦ subset_univ D⟩
  · ext X
    simp only [Set.mem_range, coe_univ, Set.image_univ]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨e i.rev, by simp [π]⟩
    · rintro ⟨q, rfl⟩
      exact ⟨(e.symm q).rev, rfl⟩

private theorem exists_embedding_spanning_markedChains_dual {P : Type*} [PartialOrder P]
    {k n : ℕ}
    {ℱ : Finset (Finset (Fin n))}
    {𝓛 : Finset (Finset (Finset (Fin n)) × (Fin k → Finset (Fin n)))}
    (hdual : ∃ πd : Pᵒᵈ → Finset (Fin n), Function.Injective πd ∧ Monotone πd ∧
      (∀ p, πd p ∈ ℱᶜˢ) ∧
      ∀ p : Pᵒᵈ, ∃ Cd : Finset Pᵒᵈ, p ∈ Cd ∧
        Maximal (fun S : Finset Pᵒᵈ ↦ IsChain (· ≤ ·) (S : Set Pᵒᵈ)) Cd ∧
        ∃ L' ∈ 𝓛.image dualMarkedChain, Set.range L'.2 = πd '' (Cd : Set Pᵒᵈ)) :
    ∃ π : P → Finset (Fin n), Function.Injective π ∧ Monotone π ∧ (∀ p, π p ∈ ℱ) ∧
      ∀ p : P, ∃ C : Finset P, p ∈ C ∧
        Maximal (fun S : Finset P ↦ IsChain (· ≤ ·) (S : Set P)) C ∧
        ∃ L ∈ 𝓛, Set.range L.2 = π '' (C : Set P) := by
  obtain ⟨πd, hπd_inj, hπd_mono, hπd_mem, hπd_span⟩ := hdual
  let π : P → Finset (Fin n) := fun p ↦ (πd (OrderDual.toDual p))ᶜ
  have hπ_inj : Function.Injective π :=
    compl_injective.comp (hπd_inj.comp OrderDual.toDual.injective)
  have hπ_mono : Monotone π := fun p q hpq ↦
    compl_le_compl (hπd_mono (OrderDual.toDual_le_toDual.mpr hpq))
  have hπ_mem : ∀ p, π p ∈ ℱ := fun p ↦ mem_compls.mp (hπd_mem (OrderDual.toDual p))
  refine ⟨π, hπ_inj, hπ_mono, hπ_mem, fun p ↦ ?_⟩
  obtain ⟨Cd, hpCd, hCd_max, L', hL'img, hranged⟩ := hπd_span (OrderDual.toDual p)
  obtain ⟨L, hL𝓛, rfl⟩ := mem_image.mp hL'img
  refine ⟨Cd.map OrderDual.ofDual.toEmbedding, mem_map.mpr ⟨OrderDual.toDual p, hpCd, rfl⟩,
    maximal_isChain_map_ofDual hCd_max, L, hL𝓛, ?_⟩
  ext X
  have hleft : X ∈ Set.range L.2 ↔ Xᶜ ∈ Set.range (dualMarkedChain L).2 := by
    simp only [Set.mem_range, dualMarkedChain_snd_apply]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨i.rev, by simp⟩
    · rintro ⟨i, hi⟩
      exact ⟨i.rev, compl_injective hi⟩
  have hright : Xᶜ ∈ πd '' (Cd : Set Pᵒᵈ) ↔
      X ∈ π '' ((Cd.map OrderDual.ofDual.toEmbedding : Finset P) : Set P) := by
    simp only [Set.mem_image, mem_coe, mem_map]
    constructor
    · rintro ⟨q, hqCd, hqX⟩
      exact ⟨OrderDual.ofDual q, ⟨q, hqCd, rfl⟩, by simp [π, hqX]⟩
    · rintro ⟨x, ⟨q, hqCd, rfl⟩, hqX⟩
      refine ⟨q, hqCd, ?_⟩
      have h1 : (πd q)ᶜ = X := by simpa [π] using hqX
      rw [← h1, compl_compl]
  rw [hleft, hranged, hright]

private lemma top_markers_eq_image_upper_segment {P : Type*} [PartialOrder P]
    {k s : ℕ} (hs_pos : 1 ≤ s) (hsk : s < k) {n : ℕ}
    {C : Finset P} (hC_ch : IsChain (· ≤ ·) (C : Set P))
    {u : P} (huC : u ∈ C)
    {π : P → Finset (Fin n)} (hπ_inj : Function.Injective π) (hπ_mono : Monotone π)
    {μ : Fin k → Finset (Fin n)} (hμ_anti : StrictAnti μ)
    (hrange : Set.range μ = π '' (C : Set P))
    [DecidableRel (· ≤ · : P → P → Prop)]
    (hCpos_card : #(C.filter fun w ↦ u ≤ w) = s) :
    μ ⟨s - 1, by omega⟩ = π u ∧
      Set.range (fun i : Fin s ↦ μ (Fin.castLE hsk.le i)) =
        π '' ((C.filter fun w ↦ u ≤ w : Finset P) : Set P) := by
  classical
  let Cpos : Finset P := C.filter fun w ↦ u ≤ w
  have hπ_strict : StrictMono π := hπ_mono.strictMono_of_injective hπ_inj
  have hu_range : π u ∈ Set.range μ := by
    rw [hrange]
    exact ⟨u, mem_coe.mpr huC, rfl⟩
  obtain ⟨j_u, hj_u⟩ := hu_range
  have hmem_iff : ∀ j : Fin k, μ j ∈ π '' (Cpos : Set P) ↔ j ≤ j_u := by
    intro j
    constructor
    · rintro ⟨w, hw, hμw⟩
      have huw : u ≤ w := (mem_filter.mp (mem_coe.mp hw)).2
      have hle : μ j_u ≤ μ j := by rw [hj_u, ← hμw]; exact hπ_mono huw
      exact hμ_anti.le_iff_ge.mp hle
    · intro hjj
      have hj_in : μ j ∈ π '' (C : Set P) := by
        rw [← hrange]
        exact Set.mem_range_self j
      obtain ⟨w, hwC, hπw⟩ := hj_in
      have huw : u ≤ w := by
        by_contra hnot
        have hne : w ≠ u := fun hEq ↦ hnot (by rw [hEq])
        have hwu : w < u := lt_of_le_of_ne ((hC_ch hwC huC hne).resolve_right hnot) hne
        have hlt : π w < π u := hπ_strict hwu
        have hle : π u ≤ π w := by rw [← hj_u, hπw]; exact hμ_anti.antitone hjj
        exact not_lt_of_ge hle hlt
      exact ⟨w, mem_coe.mpr (mem_filter.mpr ⟨mem_coe.mp hwC, huw⟩), hπw⟩
  have himg_eq : Cpos.image π =
      ((Finset.univ : Finset (Fin k)).filter fun j : Fin k ↦ j ≤ j_u).image μ := by
    ext X
    simp only [mem_image, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨w, hw, rfl⟩
      have hmem : π w ∈ Set.range μ := by
        rw [hrange]
        exact ⟨w, mem_coe.mpr (mem_filter.mp hw).1, rfl⟩
      obtain ⟨j, hj⟩ := hmem
      exact ⟨j, (hmem_iff j).mp ⟨w, mem_coe.mpr hw, hj.symm⟩, hj⟩
    · rintro ⟨j, hjj, rfl⟩
      obtain ⟨w, hw, hπw⟩ := (hmem_iff j).mpr hjj
      exact ⟨w, mem_coe.mp hw, hπw⟩
  have hcard_eq : s = j_u.1 + 1 := by
    have h1 := congrArg Finset.card himg_eq
    rw [card_image_of_injective _ hπ_inj, card_image_of_injective _ hμ_anti.injective,
      card_filter_le_fin j_u] at h1
    exact hCpos_card.symm.trans h1
  have hju_eq : j_u = ⟨s - 1, by omega⟩ := Fin.ext (by dsimp; omega)
  refine ⟨hju_eq ▸ hj_u, ?_⟩
  ext X
  constructor
  · rintro ⟨i, rfl⟩
    have hle : Fin.castLE hsk.le i ≤ j_u := by
      rw [hju_eq, Fin.le_def, Fin.val_castLE]
      omega
    exact (hmem_iff (Fin.castLE hsk.le i)).mpr hle
  · intro hX
    have hX_img : X ∈ Cpos.image π := by
      obtain ⟨w, hw, rfl⟩ := hX
      exact mem_image_of_mem π (mem_coe.mp hw)
    rw [himg_eq] at hX_img
    obtain ⟨j, hj_filt, rfl⟩ := mem_image.mp hX_img
    have hj_le : j ≤ j_u := (mem_filter.mp hj_filt).2
    have hj_lt : j.1 < s := by
      rw [hju_eq, Fin.le_def] at hj_le
      dsimp at hj_le
      omega
    exact ⟨⟨j.1, hj_lt⟩, rfl⟩

private theorem exists_embedding_spanning_markedChains_step.{u}
    {P : Type u} [PartialOrder P] [Fintype P]
    {k : ℕ} (hk_eq : k = Order.posetDepth P) (hk : 2 ≤ k)
    (hsat : IsChainSaturated P)
    {n K : ℕ} (hn : 1 ≤ n)
    {ℱ : Finset (Finset (Fin n))}
    {𝓛 : Finset (Finset (Finset (Fin n)) × (Fin k → Finset (Fin n)))}
    (h𝓛 : ∀ L ∈ 𝓛, IsMarkedChainIn k ℱ L)
    (hchain : ∀ C : Finset (Finset (Fin n)),
      IsChain (· ⊆ ·) (C : Set (Finset (Fin n))) → #(C ∩ ℱ) ≤ K)
    (hsize : ∀ F ∈ ℱ, (n : ℝ) / 4 ≤ (#F : ℝ) ∧ (#F : ℝ) ≤ 3 * (n : ℝ) / 4)
    (hcard : (((Fintype.card P + 1).choose 2 : ℝ) * (4 : ℝ) ^ (K + 1) / (n : ℝ)) *
      (n.factorial : ℝ) ≤ (#𝓛 : ℝ))
    (hIH : ∀ (Q : Type u) [PartialOrder Q] [Fintype Q],
      Fintype.card Q < Fintype.card P →
      k = Order.posetDepth Q →
      (SimpleGraph.hasse Q).IsTree →
      IsChainSaturated Q →
      ∀ {𝓛Q : Finset (Finset (Finset (Fin n)) × (Fin k → Finset (Fin n)))},
      (∀ L ∈ 𝓛Q, IsMarkedChainIn k ℱ L) →
      (((Fintype.card Q + 1).choose 2 : ℝ) * (4 : ℝ) ^ (K + 1) / (n : ℝ)) *
        (n.factorial : ℝ) ≤ (#𝓛Q : ℝ) →
      ∃ π : Q → Finset (Fin n), Function.Injective π ∧ Monotone π ∧ (∀ q, π q ∈ ℱ) ∧
        ∀ q : Q, ∃ C : Finset Q, q ∈ C ∧
          Maximal (fun S : Finset Q ↦ IsChain (· ≤ ·) (S : Set Q)) C ∧
          ∃ L ∈ 𝓛Q, Set.range L.2 = π '' (C : Set Q))
    {v : P} {I : Finset P} {u : P} (hI : IsLowerLeafInterval v I u) :
    ∃ π : P → Finset (Fin n), Function.Injective π ∧ Monotone π ∧ (∀ p, π p ∈ ℱ) ∧
      ∀ p : P, ∃ C : Finset P, p ∈ C ∧
        Maximal (fun S : Finset P ↦ IsChain (· ≤ ·) (S : Set P)) C ∧
        ∃ L ∈ 𝓛, Set.range L.2 = π '' (C : Set P) := by
  let _ := Classical.decEq P
  let _ := Classical.decRel (· ≤ · : P → P → Prop)
  let _ := Classical.decRel (· < · : P → P → Prop)
  rcases isLowerLeafInterval_iff.mp hI with
    ⟨hvI, hI_ch, _, _, hI_le_pred, huI, hI_comp, hsub_tree, hsub_sat, hsub_dep⟩
  have hI_pos : 1 ≤ #I := Finset.one_le_card.mpr ⟨v, hvI⟩
  have hI_lt_k : #I < k := by omega
  let s : ℕ := k - #I
  have hs_pos : 1 ≤ s := by omega
  have hsk : s < k := by omega
  let P' := {x : P // x ∉ I}
  have hcardP' : Fintype.card P' = Fintype.card P - #I := by
    rw [Fintype.card_subtype]
    have hfilt : (Finset.univ : Finset P).filter (fun x : P ↦ x ∉ I) = Finset.univ \ I := by
      ext x; simp
    rw [hfilt, card_sdiff_of_subset (subset_univ I), card_univ]
  have hI_le_P : #I ≤ Fintype.card P := by
    simpa [card_univ] using card_le_univ I
  have hcardP'_lt : Fintype.card P' < Fintype.card P := by omega
  let 𝓛' := goodMarkedChains (Fintype.card P) hsk.le ℱ 𝓛
  have h𝓛'_sub : 𝓛' ⊆ 𝓛 := goodMarkedChains_subset (Fintype.card P) hsk.le ℱ 𝓛
  have h𝓛'_in : ∀ L ∈ 𝓛', IsMarkedChainIn k ℱ L := fun L hL ↦ h𝓛 L (h𝓛'_sub hL)
  have hcard_𝓛' : (((Fintype.card P' + 1).choose 2 : ℝ) * (4 : ℝ) ^ (K + 1) / (n : ℝ)) *
      (n.factorial : ℝ) ≤ (#𝓛' : ℝ) := by
    have hgood := le_card_goodMarkedChains (m := Fintype.card P) hn hs_pos hsk h𝓛 hchain hsize
    have hchoose_id : ((Fintype.card P + 1).choose 2 : ℝ) =
        ((Fintype.card P).choose 2 : ℝ) + (Fintype.card P : ℝ) := by
      have hnat : (Fintype.card P + 1).choose 2 = (Fintype.card P).choose 2 + Fintype.card P := by
        rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
      exact_mod_cast hnat
    have hchoose_le : ((Fintype.card P' + 1).choose 2 : ℝ) ≤ ((Fintype.card P).choose 2 : ℝ) :=
      Nat.cast_le.mpr (Nat.choose_le_choose 2 (by omega))
    have hfac_nonneg : (0 : ℝ) ≤ ((4 : ℝ) ^ (K + 1) / (n : ℝ)) * (n.factorial : ℝ) := by
      positivity
    have hstep1 : (((Fintype.card P' + 1).choose 2 : ℝ) * (4 : ℝ) ^ (K + 1) / (n : ℝ)) *
        (n.factorial : ℝ) ≤
        (((Fintype.card P).choose 2 : ℝ) * (4 : ℝ) ^ (K + 1) / (n : ℝ)) * (n.factorial : ℝ) := by
      calc (((Fintype.card P' + 1).choose 2 : ℝ) * (4 : ℝ) ^ (K + 1) / (n : ℝ)) *
            (n.factorial : ℝ)
          = ((Fintype.card P' + 1).choose 2 : ℝ) *
              (((4 : ℝ) ^ (K + 1) / (n : ℝ)) * (n.factorial : ℝ)) := by ring
        _ ≤ ((Fintype.card P).choose 2 : ℝ) *
              (((4 : ℝ) ^ (K + 1) / (n : ℝ)) * (n.factorial : ℝ)) :=
            mul_le_mul_of_nonneg_right hchoose_le hfac_nonneg
        _ = (((Fintype.card P).choose 2 : ℝ) * (4 : ℝ) ^ (K + 1) / (n : ℝ)) *
              (n.factorial : ℝ) := by ring
    have hstep2 : (((Fintype.card P).choose 2 : ℝ) * (4 : ℝ) ^ (K + 1) / (n : ℝ)) *
        (n.factorial : ℝ) =
        (((Fintype.card P + 1).choose 2 : ℝ) * (4 : ℝ) ^ (K + 1) / (n : ℝ)) * (n.factorial : ℝ) -
          ((Fintype.card P : ℝ) * (4 : ℝ) ^ (K + 1) / (n : ℝ)) * (n.factorial : ℝ) := by
      rw [hchoose_id]; ring
    linarith
  obtain ⟨π', hπ'_inj, hπ'_mono, hπ'_mem, hπ'_span⟩ :=
    hIH P' hcardP'_lt (hk_eq.trans hsub_dep.symm) hsub_tree hsub_sat h𝓛'_in hcard_𝓛'
  let u' : P' := ⟨u, huI⟩
  obtain ⟨C', huC', hC'_max, L_u, hLu_mem, hLu_range⟩ := hπ'_span u'
  have hsplit := isLowerLeafInterval_maximal_chain_split hI hsat hC'_max huC'
  let Cpos : Finset P' := C'.filter fun w ↦ u' ≤ w
  have hCpos_card : #Cpos = s := by
    have h1 := hsplit.1
    dsimp only [s]
    have h2 : #Cpos = Order.posetDepth P - #I := by
      convert h1
    omega
  have hM_max : Maximal (fun S : Finset P ↦ IsChain (· ≤ ·) (S : Set P))
      (I ∪ Cpos.map (Function.Embedding.subtype _)) := by
    convert hsplit.2.2
  have hLu_anti : StrictAnti L_u.2 :=
    (isMarkedChain_iff.mp (isMarkedChainIn_iff.mp (h𝓛 L_u (h𝓛'_sub hLu_mem))).1).2.2
  have htop := top_markers_eq_image_upper_segment hs_pos hsk hC'_max.1 huC' hπ'_inj hπ'_mono
    hLu_anti hLu_range hCpos_card
  let S : Finset (Finset (Fin n)) := Finset.univ.image π'
  have hS_lt : #S < Fintype.card P := by
    rw [card_image_of_injective _ hπ'_inj, card_univ]
    exact hcardP'_lt
  obtain ⟨Lt, hLt_mem, hLt_top, hLt_avoid⟩ :=
    exists_mem_of_mem_goodMarkedChains h𝓛 hLu_mem hS_lt
  obtain ⟨hLt_mc, hLt_in_ℱ⟩ := isMarkedChainIn_iff.mp (h𝓛 Lt hLt_mem)
  obtain ⟨_, _, hLt_anti⟩ := isMarkedChain_iff.mp hLt_mc
  have hLt_u : Lt.2 ⟨s - 1, by omega⟩ = π' u' := by
    have h1 := hLt_top ⟨s - 1, by omega⟩
    exact h1.trans htop.1
  obtain ⟨fI, hfI_strict, hfI_range⟩ := exists_strictMono_range_eq_of_isChain hI_ch
  let fI' : Fin #I → I := fun r ↦ ⟨fI r, by
    have hmem : fI r ∈ (I : Set P) := hfI_range ▸ Set.mem_range_self r
    exact mem_coe.mp hmem⟩
  have hfI'_bij : Function.Bijective fI' := by
    refine ⟨fun r₁ r₂ h ↦ hfI_strict.injective (congrArg Subtype.val h), fun ⟨x, hx⟩ ↦ ?_⟩
    have hx_range : x ∈ Set.range fI := hfI_range.symm ▸ mem_coe.mpr hx
    obtain ⟨r, hr⟩ := hx_range
    exact ⟨r, Subtype.ext hr⟩
  let eI : Fin #I ≃ I := Equiv.ofBijective fI' hfI'_bij
  have heI_val : ∀ r : Fin #I, (eI r).1 = fI r := fun _ ↦ rfl
  let botIdx : Fin #I → Fin k := fun r ↦ ⟨k - 1 - r.1, by omega⟩
  have hbotIdx_anti : StrictAnti botIdx := fun r₁ r₂ h12 ↦ by
    rw [Fin.lt_def]
    dsimp only [botIdx]
    have hr₂ : r₂.1 < #I := r₂.isLt
    omega
  have hbotIdx_ge : ∀ r : Fin #I, s ≤ (botIdx r).1 := fun r ↦ by
    dsimp only [botIdx, s]
    have hr : r.1 < #I := r.isLt
    omega
  let π : P → Finset (Fin n) := fun x ↦
    if hx : x ∈ I then Lt.2 (botIdx (eI.symm ⟨x, hx⟩)) else π' ⟨x, hx⟩
  have hπ_in : ∀ (x : P) (hx : x ∈ I), π x = Lt.2 (botIdx (eI.symm ⟨x, hx⟩)) := fun x hx ↦ by
    simp [π, hx]
  have hπ_out : ∀ (x : P) (hx : x ∉ I), π x = π' ⟨x, hx⟩ := fun x hx ↦ by
    simp [π, hx]
  have hπ_in_ℱ : ∀ x : P, π x ∈ ℱ := fun x ↦ by
    by_cases hx : x ∈ I
    · rw [hπ_in x hx]; exact hLt_in_ℱ _
    · rw [hπ_out x hx]; exact hπ'_mem ⟨x, hx⟩
  have hπ_inj : Function.Injective π := by
    intro x y hxy
    by_cases hx : x ∈ I <;> by_cases hy : y ∈ I
    · rw [hπ_in x hx, hπ_in y hy] at hxy
      have h1 := hbotIdx_anti.injective (hLt_anti.injective hxy)
      have h2 := eI.symm.injective h1
      exact congrArg Subtype.val h2
    · rw [hπ_in x hx, hπ_out y hy] at hxy
      exfalso
      have hmemS : π' ⟨y, hy⟩ ∈ S := mem_image_of_mem π' (mem_univ (⟨y, hy⟩ : P'))
      exact hLt_avoid _ (hbotIdx_ge _) (hxy ▸ hmemS)
    · rw [hπ_out x hx, hπ_in y hy] at hxy
      exfalso
      have hmemS : π' ⟨x, hx⟩ ∈ S := mem_image_of_mem π' (mem_univ (⟨x, hx⟩ : P'))
      exact hLt_avoid _ (hbotIdx_ge _) (hxy.symm ▸ hmemS)
    · rw [hπ_out x hx, hπ_out y hy] at hxy
      exact congrArg Subtype.val (hπ'_inj hxy)
  have hπ_mono : Monotone π := by
    intro x y hxy
    by_cases hx : x ∈ I <;> by_cases hy : y ∈ I
    · rw [hπ_in x hx, hπ_in y hy]
      have hle_idx : eI.symm ⟨x, hx⟩ ≤ eI.symm ⟨y, hy⟩ := by
        have hfx : fI (eI.symm ⟨x, hx⟩) = x := by
          rw [← heI_val]; exact congrArg Subtype.val (eI.apply_symm_apply ⟨x, hx⟩)
        have hfy : fI (eI.symm ⟨y, hy⟩) = y := by
          rw [← heI_val]; exact congrArg Subtype.val (eI.apply_symm_apply ⟨y, hy⟩)
        exact hfI_strict.le_iff_le.mp (by rwa [hfx, hfy])
      exact hLt_anti.antitone (hbotIdx_anti.antitone hle_idx)
    · rw [hπ_in x hx, hπ_out y hy]
      have huy : u ≤ y := (hI_comp x hx y hy).2.mp hxy
      have hlt_idx : (⟨s - 1, by omega⟩ : Fin k) < botIdx (eI.symm ⟨x, hx⟩) := by
        rw [Fin.lt_def]
        have hge := hbotIdx_ge (eI.symm ⟨x, hx⟩)
        dsimp only
        omega
      have hlt_u : Lt.2 (botIdx (eI.symm ⟨x, hx⟩)) < π' u' := by
        rw [← hLt_u]
        exact hLt_anti hlt_idx
      exact hlt_u.le.trans (hπ'_mono huy)
    · exact ((hI_comp y hy x hx).1 hxy).elim
    · rw [hπ_out x hx, hπ_out y hy]
      exact hπ'_mono hxy
  refine ⟨π, hπ_inj, hπ_mono, hπ_in_ℱ, fun p ↦ ?_⟩
  by_cases hpI : p ∈ I
  · refine ⟨I ∪ Cpos.map (Function.Embedding.subtype _), mem_union_left _ hpI, hM_max,
      Lt, hLt_mem, ?_⟩
    ext X
    simp only [Set.mem_range, Set.mem_image, mem_coe, mem_union, mem_map,
      Function.Embedding.coe_subtype]
    constructor
    · rintro ⟨j, rfl⟩
      by_cases hjs : (j : ℕ) < s
      · let i : Fin s := ⟨j.1, hjs⟩
        have hEq : Lt.2 j = L_u.2 (Fin.castLE hsk.le i) := by
          have hj_eq : j = Fin.castLE hsk.le i := Fin.ext rfl
          rw [hj_eq, hLt_top i]
        have hmem_top : Lt.2 j ∈ π' '' (Cpos : Set P') := by
          rw [hEq, ← htop.2]
          exact ⟨i, rfl⟩
        obtain ⟨w, hwCpos, hwEq⟩ := hmem_top
        exact ⟨w.1, Or.inr ⟨w, mem_coe.mp hwCpos, rfl⟩, (hπ_out w.1 w.2).trans hwEq⟩
      · let r : Fin #I := ⟨k - 1 - j.1, by omega⟩
        have hbot_eq : botIdx r = j := Fin.ext (by dsimp only [botIdx, r]; omega)
        let x : P := (eI r).1
        have hxI : x ∈ I := (eI r).2
        refine ⟨x, Or.inl hxI, ?_⟩
        rw [hπ_in x hxI]
        have hsymm : eI.symm ⟨x, hxI⟩ = r := eI.symm_apply_apply r
        rw [hsymm, hbot_eq]
    · rintro ⟨x, hxI | ⟨w, hwCpos, rfl⟩, rfl⟩
      · exact ⟨botIdx (eI.symm ⟨x, hxI⟩), (hπ_in x hxI).symm⟩
      · have hmem_top : π' w ∈ Set.range (fun i : Fin s ↦ L_u.2 (Fin.castLE hsk.le i)) := by
          rw [htop.2]
          exact ⟨w, mem_coe.mpr hwCpos, rfl⟩
        obtain ⟨i, hi⟩ := hmem_top
        exact ⟨Fin.castLE hsk.le i, by rw [hπ_out w.1 w.2, hLt_top i]; exact hi⟩
  · obtain ⟨Cp, hpCp, hCp_max, Lp, hLp_mem, hLp_range⟩ := hπ'_span ⟨p, hpI⟩
    let C : Finset P := Cp.map (Function.Embedding.subtype _)
    have hC_ch : IsChain (· ≤ ·) (C : Set P) := by
      intro x hx y hy hxy
      obtain ⟨wx, hwx, rfl⟩ := mem_map.mp (mem_coe.mp hx)
      obtain ⟨wy, hwy, rfl⟩ := mem_map.mp (mem_coe.mp hy)
      exact hCp_max.1 hwx hwy (fun h ↦ hxy (congrArg Subtype.val h))
    have hC_card : #C = Order.posetDepth P := by
      rw [card_map, isChainSaturated_iff.mp hsub_sat Cp hCp_max, hsub_dep]
    refine ⟨C, mem_map.mpr ⟨⟨p, hpI⟩, hpCp, rfl⟩,
      maximal_isChain_of_card_eq_posetDepth hC_ch hC_card, Lp, h𝓛'_sub hLp_mem, ?_⟩
    rw [hLp_range]
    ext X
    simp only [Set.mem_image, mem_coe, C, mem_map, Function.Embedding.coe_subtype]
    constructor
    · rintro ⟨w, hwCp, rfl⟩
      exact ⟨w.1, ⟨w, hwCp, rfl⟩, hπ_out w.1 w.2⟩
    · rintro ⟨_, ⟨w, hwCp, rfl⟩, rfl⟩
      exact ⟨w, hwCp, (hπ_out w.1 w.2).symm⟩

private theorem exists_embedding_spanning_markedChains_of_depth.{u} :
    ∀ (m : ℕ) (P : Type u) [PartialOrder P] [Fintype P],
      Fintype.card P = m →
      ∀ {k : ℕ} (_hk_eq : k = Order.posetDepth P) (_hk : 2 ≤ k)
        (_htree : (SimpleGraph.hasse P).IsTree) (_hsat : IsChainSaturated P)
        {n K : ℕ} (_hn : 1 ≤ n)
        {ℱ : Finset (Finset (Fin n))}
        {𝓛 : Finset (Finset (Finset (Fin n)) × (Fin k → Finset (Fin n)))}
        (_h𝓛 : ∀ L ∈ 𝓛, IsMarkedChainIn k ℱ L)
        (_hchain : ∀ C : Finset (Finset (Fin n)),
          IsChain (· ⊆ ·) (C : Set (Finset (Fin n))) → #(C ∩ ℱ) ≤ K)
        (_hsize : ∀ F ∈ ℱ, (n : ℝ) / 4 ≤ (#F : ℝ) ∧ (#F : ℝ) ≤ 3 * (n : ℝ) / 4)
        (_hcard : (((Fintype.card P + 1).choose 2 : ℝ) * (4 : ℝ) ^ (K + 1) / (n : ℝ)) *
          (n.factorial : ℝ) ≤ (#𝓛 : ℝ)),
        ∃ π : P → Finset (Fin n), Function.Injective π ∧ Monotone π ∧ (∀ p, π p ∈ ℱ) ∧
          ∀ p : P, ∃ C : Finset P, p ∈ C ∧
            Maximal (fun S : Finset P ↦ IsChain (· ≤ ·) (S : Set P)) C ∧
            ∃ L ∈ 𝓛, Set.range L.2 = π '' (C : Set P) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro P _ _ hm k hk_eq hk htree hsat n K hn ℱ 𝓛 h𝓛 hchain hsize hcard
    by_cases hch : IsChain (· ≤ ·) (Set.univ : Set P)
    · exact exists_embedding_spanning_markedChains_base hk_eq hk hch hn h𝓛 hcard
    · have hh : 2 ≤ Order.posetDepth P := hk_eq ▸ hk
      have hIH_P : ∀ (Q : Type u) [PartialOrder Q] [Fintype Q],
          Fintype.card Q < Fintype.card P →
          k = Order.posetDepth Q →
          (SimpleGraph.hasse Q).IsTree →
          IsChainSaturated Q →
          ∀ {𝓛Q : Finset (Finset (Finset (Fin n)) × (Fin k → Finset (Fin n)))},
          (∀ L ∈ 𝓛Q, IsMarkedChainIn k ℱ L) →
          (((Fintype.card Q + 1).choose 2 : ℝ) * (4 : ℝ) ^ (K + 1) / (n : ℝ)) *
            (n.factorial : ℝ) ≤ (#𝓛Q : ℝ) →
          ∃ π : Q → Finset (Fin n), Function.Injective π ∧ Monotone π ∧ (∀ q, π q ∈ ℱ) ∧
            ∀ q : Q, ∃ C : Finset Q, q ∈ C ∧
              Maximal (fun S : Finset Q ↦ IsChain (· ≤ ·) (S : Set Q)) C ∧
              ∃ L ∈ 𝓛Q, Set.range L.2 = π '' (C : Set Q) :=
        fun Q _ _ hlt hkQ htreeQ hsatQ _ h𝓛Q hcardQ ↦
          ih (Fintype.card Q) (hm ▸ hlt) Q rfl hkQ hk htreeQ hsatQ hn h𝓛Q hchain hsize hcardQ
      rcases exists_lowerLeafInterval_or_dual htree hsat hh hch with
        ⟨v, I, u, hI⟩ | ⟨v, I, u, hI⟩
      · exact exists_embedding_spanning_markedChains_step hk_eq hk hsat hn h𝓛 hchain hsize hcard
          hIH_P hI
      · apply exists_embedding_spanning_markedChains_dual
        have h𝓛_dual : ∀ L' ∈ 𝓛.image dualMarkedChain, IsMarkedChainIn k (ℱᶜˢ) L' := by
          intro L' hL'
          obtain ⟨L, hL, rfl⟩ := mem_image.mp hL'
          exact isMarkedChainIn_compls_dualMarkedChain.mpr (h𝓛 L hL)
        have hchain_dual : ∀ C : Finset (Finset (Fin n)),
            IsChain (· ⊆ ·) (C : Set (Finset (Fin n))) → #(C ∩ ℱᶜˢ) ≤ K := fun C hC ↦ by
          rw [card_inter_compls_eq]
          exact hchain (Cᶜˢ) (isChain_compls_of_isChain hC)
        have hsize_dual : ∀ F ∈ ℱᶜˢ,
            (n : ℝ) / 4 ≤ (#F : ℝ) ∧ (#F : ℝ) ≤ 3 * (n : ℝ) / 4 := by
          intro F hF
          have hFc := hsize Fᶜ (mem_compls.mp hF)
          have hFle : #F ≤ n := by simpa using F.card_le_univ
          have hcard_c : (#(Fᶜ) : ℝ) = (n : ℝ) - (#F : ℝ) := by
            rw [card_compl, Fintype.card_fin, Nat.cast_sub hFle]
          rw [hcard_c] at hFc
          constructor <;> linarith
        have hcard_dual :
            (((Fintype.card Pᵒᵈ + 1).choose 2 : ℝ) * (4 : ℝ) ^ (K + 1) / (n : ℝ)) *
              (n.factorial : ℝ) ≤ (#(𝓛.image dualMarkedChain) : ℝ) := by
          rw [card_image_of_injective _ involutive_dualMarkedChain.injective,
            Fintype.card_orderDual]
          exact hcard
        have hIH_dual : ∀ (Q : Type u) [PartialOrder Q] [Fintype Q],
            Fintype.card Q < Fintype.card Pᵒᵈ →
            k = Order.posetDepth Q →
            (SimpleGraph.hasse Q).IsTree →
            IsChainSaturated Q →
            ∀ {𝓛Q : Finset (Finset (Finset (Fin n)) × (Fin k → Finset (Fin n)))},
            (∀ L ∈ 𝓛Q, IsMarkedChainIn k (ℱᶜˢ) L) →
            (((Fintype.card Q + 1).choose 2 : ℝ) * (4 : ℝ) ^ (K + 1) / (n : ℝ)) *
              (n.factorial : ℝ) ≤ (#𝓛Q : ℝ) →
            ∃ π : Q → Finset (Fin n), Function.Injective π ∧ Monotone π ∧ (∀ q, π q ∈ ℱᶜˢ) ∧
              ∀ q : Q, ∃ C : Finset Q, q ∈ C ∧
                Maximal (fun S : Finset Q ↦ IsChain (· ≤ ·) (S : Set Q)) C ∧
                ∃ L ∈ 𝓛Q, Set.range L.2 = π '' (C : Set Q) :=
          fun Q _ _ hlt hkQ htreeQ hsatQ _ h𝓛Q hcardQ ↦
            ih (Fintype.card Q) (by rw [← hm, ← Fintype.card_orderDual]; exact hlt) Q rfl hkQ hk
              htreeQ hsatQ hn h𝓛Q hchain_dual hsize_dual hcardQ
        exact exists_embedding_spanning_markedChains_step (hk_eq.trans (posetDepth_dual P).symm) hk
          ((isChainSaturated_dual_iff P).mpr hsat) hn h𝓛_dual hchain_dual hsize_dual hcard_dual
          hIH_dual hI

end CoreInduction

/-! ### 3. Public embedding theorems -/

/-- Repaired version of Bukh's core inductive embedding lemma (Lemma 7): for any
chain-saturated finite poset $P$ of height $k = h(P) \ge 2$ whose Hasse diagram is a tree, if
$\mathcal{F} \subseteq \mathcal{P}(\mathrm{Fin}\,n)$ ($n \ge 1$) has all set sizes in
$[n / 4, 3 n / 4]$ and meets every chain in at most $K$ sets, and $\mathcal{L}$ is a family of
$k$-marked chains in $\mathcal{F}$ of cardinality at least
$\frac{\binom{|P| + 1}{2} 4^{K + 1}}{n} n!$, then there exists an injective monotone embedding
$\pi : P \to \mathcal{F}$ together with a spanning family of maximal chains of $P$ (every
$p \in P$ lies in some maximal chain $C$ of $P$) whose images $\pi(C)$ are marker sets of
$k$-marked chains in $\mathcal{L}$. -/
theorem exists_embedding_spanning_markedChains {P : Type*} [PartialOrder P] [Fintype P]
    (htree : (SimpleGraph.hasse P).IsTree) (hsat : IsChainSaturated P)
    (hk : 2 ≤ Order.posetDepth P) {n K : ℕ} (hn : 1 ≤ n)
    {ℱ : Finset (Finset (Fin n))}
    {𝓛 : Finset (Finset (Finset (Fin n)) × (Fin (Order.posetDepth P) → Finset (Fin n)))}
    (h𝓛 : ∀ L ∈ 𝓛, IsMarkedChainIn (Order.posetDepth P) ℱ L)
    (hchain : ∀ C : Finset (Finset (Fin n)),
      IsChain (· ⊆ ·) (C : Set (Finset (Fin n))) → #(C ∩ ℱ) ≤ K)
    (hsize : ∀ F ∈ ℱ, (n : ℝ) / 4 ≤ (#F : ℝ) ∧ (#F : ℝ) ≤ 3 * (n : ℝ) / 4)
    (hcard : (((Fintype.card P + 1).choose 2 : ℝ) * (4 : ℝ) ^ (K + 1) / (n : ℝ)) *
      (n.factorial : ℝ) ≤ (#𝓛 : ℝ)) :
    ∃ π : P → Finset (Fin n), Function.Injective π ∧ Monotone π ∧ (∀ p, π p ∈ ℱ) ∧
      ∀ p : P, ∃ C : Finset P, p ∈ C ∧
        Maximal (fun S : Finset P ↦ IsChain (· ≤ ·) (S : Set P)) C ∧
        ∃ L ∈ 𝓛, Set.range L.2 = π '' (C : Set P) :=
  exists_embedding_spanning_markedChains_of_depth (Fintype.card P) P rfl rfl hk htree hsat hn
    h𝓛 hchain hsize hcard

/-- Weak-subposet corollary of `exists_embedding_spanning_markedChains`: under the hypotheses of
Bukh's core embedding lemma, $P$ embeds as a weak subposet into $\mathcal{F}$. -/
theorem isWeakSubposet_of_card_markedChains_ge {P : Type*} [PartialOrder P] [Fintype P]
    (htree : (SimpleGraph.hasse P).IsTree) (hsat : IsChainSaturated P)
    (hk : 2 ≤ Order.posetDepth P) {n K : ℕ} (hn : 1 ≤ n)
    {ℱ : Finset (Finset (Fin n))}
    {𝓛 : Finset (Finset (Finset (Fin n)) × (Fin (Order.posetDepth P) → Finset (Fin n)))}
    (h𝓛 : ∀ L ∈ 𝓛, IsMarkedChainIn (Order.posetDepth P) ℱ L)
    (hchain : ∀ C : Finset (Finset (Fin n)),
      IsChain (· ⊆ ·) (C : Set (Finset (Fin n))) → #(C ∩ ℱ) ≤ K)
    (hsize : ∀ F ∈ ℱ, (n : ℝ) / 4 ≤ (#F : ℝ) ∧ (#F : ℝ) ≤ 3 * (n : ℝ) / 4)
    (hcard : (((Fintype.card P + 1).choose 2 : ℝ) * (4 : ℝ) ^ (K + 1) / (n : ℝ)) *
      (n.factorial : ℝ) ≤ (#𝓛 : ℝ)) :
    Order.IsWeakSubposet P (ℱ : Set (Finset (Fin n))) := by
  obtain ⟨π, hπ_inj, hπ_mono, hπ_mem, _⟩ :=
    exists_embedding_spanning_markedChains htree hsat hk hn h𝓛 hchain hsize hcard
  exact (Order.isWeakSubposet_iff P (ℱ : Set (Finset (Fin n)))).mpr
    ⟨fun p ↦ ⟨π p, hπ_mem p⟩, fun _ _ h ↦ hπ_inj (congrArg Subtype.val h),
      fun _ _ h ↦ hπ_mono h⟩

/-- Full-family corollary of `exists_embedding_spanning_markedChains`: when $\mathcal{L}$ is the
full family `markedChainsIn (Order.posetDepth P) ℱ` of all $k$-marked chains in $\mathcal{F}$,
the embedding $\pi : P \to \mathcal{F}$ maps *every* maximal chain of $P$ onto the marker set of
some $k$-marked chain in `markedChainsIn (Order.posetDepth P) ℱ`. -/
theorem exists_embedding_all_maximal_chains_markedChainsIn {P : Type*} [PartialOrder P] [Fintype P]
    (htree : (SimpleGraph.hasse P).IsTree) (hsat : IsChainSaturated P)
    (hk : 2 ≤ Order.posetDepth P) {n K : ℕ} (hn : 1 ≤ n)
    {ℱ : Finset (Finset (Fin n))}
    (hchain : ∀ C : Finset (Finset (Fin n)),
      IsChain (· ⊆ ·) (C : Set (Finset (Fin n))) → #(C ∩ ℱ) ≤ K)
    (hsize : ∀ F ∈ ℱ, (n : ℝ) / 4 ≤ (#F : ℝ) ∧ (#F : ℝ) ≤ 3 * (n : ℝ) / 4)
    (hcard : (((Fintype.card P + 1).choose 2 : ℝ) * (4 : ℝ) ^ (K + 1) / (n : ℝ)) *
      (n.factorial : ℝ) ≤ (#(markedChainsIn (Order.posetDepth P) ℱ) : ℝ)) :
    ∃ π : P → Finset (Fin n), Function.Injective π ∧ Monotone π ∧ (∀ p, π p ∈ ℱ) ∧
      ∀ C : Finset P, Maximal (fun S : Finset P ↦ IsChain (· ≤ ·) (S : Set P)) C →
        ∃ L ∈ markedChainsIn (Order.posetDepth P) ℱ, Set.range L.2 = π '' (C : Set P) := by
  classical
  obtain ⟨π, hπ_inj, hπ_mono, hπ_mem, _⟩ := exists_embedding_spanning_markedChains htree hsat hk hn
    (𝓛 := markedChainsIn (Order.posetDepth P) ℱ) (fun _ hL ↦ mem_markedChainsIn.mp hL)
    hchain hsize hcard
  have hπ_strict : StrictMono π := hπ_mono.strictMono_of_injective hπ_inj
  refine ⟨π, hπ_inj, hπ_mono, hπ_mem, fun C hC_max ↦ ?_⟩
  have hC_card : #C = Order.posetDepth P := isChainSaturated_iff.mp hsat C hC_max
  obtain ⟨f, hf_strict, hf_range⟩ := exists_strictMono_range_eq_of_isChain hC_max.1
  let μ : Fin (Order.posetDepth P) → Finset (Fin n) :=
    fun i ↦ π (f (Fin.cast hC_card.symm i.rev))
  have hμ_anti : StrictAnti μ := fun _ _ hij ↦
    hπ_strict (hf_strict (Fin.lt_def.mpr (Fin.rev_lt_rev.mpr hij)))
  let D : Finset (Finset (Fin n)) := Finset.univ.image μ
  have hD_ch : IsChain (· ⊆ ·) (D : Set (Finset (Fin n))) := by
    intro A hA B hB _
    obtain ⟨i, _, rfl⟩ := mem_image.mp (mem_coe.mp hA)
    obtain ⟨j, _, rfl⟩ := mem_image.mp (mem_coe.mp hB)
    exact (le_total j i).imp (fun h ↦ hμ_anti.antitone h) (fun h ↦ hμ_anti.antitone h)
  obtain ⟨M, hDM, hM_max⟩ := exists_maximalBooleanChain_superset hD_ch
  refine ⟨(M, μ), mem_markedChainsIn.mpr (isMarkedChainIn_iff.mpr ⟨isMarkedChain_iff.mpr ⟨hM_max,
    fun i ↦ hDM (mem_image_of_mem μ (mem_univ i)), hμ_anti⟩, fun _ ↦ hπ_mem _⟩), ?_⟩
  ext X
  simp only [Set.mem_range, Set.mem_image]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨f (Fin.cast hC_card.symm i.rev), hf_range ▸ Set.mem_range_self _, rfl⟩
  · rintro ⟨p, hpC, rfl⟩
    have hp_range : p ∈ Set.range f := hf_range.symm ▸ hpC
    obtain ⟨j, rfl⟩ := hp_range
    refine ⟨(Fin.cast hC_card j).rev, ?_⟩
    dsimp only [μ]
    rw [Fin.rev_rev]
    exact congrArg (π ∘ f) (Fin.ext rfl)

end Papers.arxiv_0803_3840
