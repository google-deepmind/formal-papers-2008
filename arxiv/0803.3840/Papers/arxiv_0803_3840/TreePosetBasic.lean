module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Bukh, "Set families with a forbidden
   subposet", arXiv:0803.3840, https://arxiv.org/abs/0803.3840. Original paper copyright (c)
   2008 the author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Order.Heyting.PosetComb
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Hasse

import Mathlib.Data.Finset.Sort

/-!
# Basic API for Saturated Finite Posets and Hasse Trees

This module provides shared definitions and basic properties of chain-saturated finite posets,
poset height (`Order.posetDepth`), maximal chains, and order duality for the formalization of
Boris Bukh, *Set families with a forbidden subposet* (`arXiv:0803.3840v2`).

## Main declarations

- `Papers.«arxiv-0803.3840».IsChainSaturated`: a finite poset is saturated (in Bukh's sense) if
  every maximal chain has cardinality equal to `Order.posetDepth P`.
- `Papers.«arxiv-0803.3840».exists_strictMono_posetDepth`: realization of `Order.posetDepth P` by
  a strictly monotone map `Fin (Order.posetDepth P) → P`.
- `Papers.«arxiv-0803.3840».posetDepth_dual`,
  `Papers.«arxiv-0803.3840».isChainSaturated_dual_iff`,
  `Papers.«arxiv-0803.3840».hasse_isTree_dual_iff`: invariance of height, chain-saturation, and
  tree Hasse diagrams under order duality.

## Source correspondence

From `treeposetturan.tex`:

- Definition of saturated poset (p. 4, immediately before Lemma 5):
  `Papers.«arxiv-0803.3840».IsChainSaturated`.
-/

public section

namespace Papers.arxiv_0803_3840

open Finset

/-- A finite poset $P$ is chain-saturated (called *saturated* by Bukh) if every maximal chain in
$P$ has cardinality equal to the height `Order.posetDepth P`. -/
def IsChainSaturated (P : Type*) [PartialOrder P] [Fintype P] : Prop :=
  ∀ C : Finset P, Maximal (fun S : Finset P ↦ IsChain (· ≤ ·) (S : Set P)) C →
    #C = Order.posetDepth P

/-- Definitional unfolding of `IsChainSaturated`. -/
theorem isChainSaturated_def (P : Type*) [PartialOrder P] [Fintype P] :
    IsChainSaturated P =
      ∀ C : Finset P, Maximal (fun S : Finset P ↦ IsChain (· ≤ ·) (S : Set P)) C →
        #C = Order.posetDepth P := by
  rfl

/-- Characterization of `IsChainSaturated`. -/
@[simp]
theorem isChainSaturated_iff {P : Type*} [PartialOrder P] [Fintype P] :
    IsChainSaturated P ↔
      ∀ C : Finset P, Maximal (fun S : Finset P ↦ IsChain (· ≤ ·) (S : Set P)) C →
        #C = Order.posetDepth P := by
  rfl

/-- Every finite poset contains a strictly monotone chain of length `Order.posetDepth P`. -/
theorem exists_strictMono_posetDepth (P : Type*) [PartialOrder P] [Fintype P] :
    ∃ f : Fin (Order.posetDepth P) → P, StrictMono f := by
  have hmem : Order.posetDepth P ∈
      {m : ℕ | m ≤ Fintype.card P ∧ ∃ f : Fin m → P, StrictMono f} := by
    rw [Order.posetDepth_def]
    exact Nat.sSup_mem (Order.posetDepth_set_nonempty (P := P))
      (Order.posetDepth_set_bddAbove (P := P))
  exact hmem.2

/-- If `f : Fin m → P` is strictly monotone, then `m ≤ Order.posetDepth P`. -/
theorem le_posetDepth_of_strictMono {P : Type*} [PartialOrder P] [Fintype P]
    {m : ℕ} {f : Fin m → P} (hf : StrictMono f) : m ≤ Order.posetDepth P := by
  rw [Order.posetDepth_def]
  exact le_csSup (Order.posetDepth_set_bddAbove (P := P)) ⟨hf.card_le_fintype_card, f, hf⟩

/-- Every finite chain in a poset admits a strictly monotone enumeration by `Fin #C`. -/
theorem exists_strictMono_range_eq_of_isChain {P : Type*} [PartialOrder P]
    {C : Finset P} (hC : IsChain (· ≤ ·) (C : Set P)) :
    ∃ f : Fin #C → P, StrictMono f ∧ Set.range f = (C : Set P) := by
  classical
  have hle_total : ∀ a b : C, a ≤ b ∨ b ≤ a := fun a b ↦ by
    rcases eq_or_ne a.1 b.1 with h | h
    · exact Or.inl (Subtype.ext h).le
    · exact hC a.2 b.2 h
  let _ : LinearOrder C :=
    { (inferInstance : PartialOrder C) with
      le_total := hle_total
      toDecidableLE := Classical.decRel _ }
  let e : Fin #C ≃o C := Fintype.orderIsoFinOfCardEq C (Fintype.card_coe C)
  refine ⟨fun i ↦ (e i).1, fun i j hij ↦ e.strictMono hij, ?_⟩
  ext x
  simp only [Set.mem_range, mem_coe]
  constructor
  · rintro ⟨i, rfl⟩
    exact (e i).2
  · intro hx
    exact ⟨e.symm ⟨x, hx⟩, by simp⟩

/-- Every chain in a finite poset has cardinality at most `Order.posetDepth P`. -/
theorem card_le_posetDepth_of_isChain {P : Type*} [PartialOrder P] [Fintype P]
    {C : Finset P} (hC : IsChain (· ≤ ·) (C : Set P)) : #C ≤ Order.posetDepth P := by
  obtain ⟨f, hf, _⟩ := exists_strictMono_range_eq_of_isChain hC
  exact le_posetDepth_of_strictMono hf

/-- Every finite poset has a chain of cardinality equal to `Order.posetDepth P`. -/
theorem exists_isChain_card_eq_posetDepth (P : Type*) [PartialOrder P] [Fintype P] :
    ∃ C : Finset P, IsChain (· ≤ ·) (C : Set P) ∧ #C = Order.posetDepth P := by
  classical
  obtain ⟨f, hf⟩ := exists_strictMono_posetDepth P
  refine ⟨univ.image f, ?_, ?_⟩
  · intro a ha b hb _
    obtain ⟨i, _, rfl⟩ := mem_image.mp (mem_coe.mp ha)
    obtain ⟨j, _, rfl⟩ := mem_image.mp (mem_coe.mp hb)
    exact (le_total i j).imp (fun h ↦ hf.monotone h) (fun h ↦ hf.monotone h)
  · rw [card_image_of_injective _ hf.injective, card_univ, Fintype.card_fin]

/-- A nonempty finite poset has height at least `1`. -/
theorem one_le_posetDepth {P : Type*} [PartialOrder P] [Fintype P] [Nonempty P] :
    1 ≤ Order.posetDepth P := by
  obtain ⟨x⟩ := ‹Nonempty P›
  exact le_posetDepth_of_strictMono (f := fun _ : Fin 1 ↦ x) fun i j hij ↦ by omega

/-- Any chain in a finite poset of cardinality `Order.posetDepth P` is a maximal chain. -/
theorem maximal_isChain_of_card_eq_posetDepth {P : Type*} [PartialOrder P] [Fintype P]
    {C : Finset P} (hC : IsChain (· ≤ ·) (C : Set P)) (hcard : #C = Order.posetDepth P) :
    Maximal (fun S : Finset P ↦ IsChain (· ≤ ·) (S : Set P)) C := by
  refine ⟨hC, fun D hD hCD ↦ ?_⟩
  have hle : #D ≤ #C := hcard ▸ card_le_posetDepth_of_isChain hD
  exact (eq_of_subset_of_card_le hCD hle).ge

/-- Every chain in a finite poset extends to a maximal chain. -/
theorem exists_maximal_isChain_superset {P : Type*} [PartialOrder P] [Finite P]
    {C : Finset P} (hC : IsChain (· ≤ ·) (C : Set P)) :
    ∃ M : Finset P, C ⊆ M ∧ Maximal (fun S : Finset P ↦ IsChain (· ≤ ·) (S : Set P)) M := by
  classical
  cases nonempty_fintype P
  let 𝒞 : Finset (Finset P) :=
    univ.filter fun S : Finset P ↦ C ⊆ S ∧ IsChain (· ≤ ·) (S : Set P)
  have h𝒞_ne : 𝒞.Nonempty := ⟨C, mem_filter.mpr ⟨mem_univ _, Subset.rfl, hC⟩⟩
  obtain ⟨M, hM_mem, hM_max⟩ := 𝒞.exists_max_image Finset.card h𝒞_ne
  obtain ⟨hCM, hM_ch⟩ := (mem_filter.mp hM_mem).2
  refine ⟨M, hCM, hM_ch, fun D hD hMD ↦ ?_⟩
  have hD_mem : D ∈ 𝒞 := mem_filter.mpr ⟨mem_univ _, hCM.trans hMD, hD⟩
  exact (eq_of_subset_of_card_le hMD (hM_max D hD_mem)).ge

/-- Order isomorphisms preserve `Order.posetDepth`. -/
theorem posetDepth_congr {P Q : Type*} [PartialOrder P] [Fintype P] [PartialOrder Q] [Fintype Q]
    (e : P ≃o Q) : Order.posetDepth P = Order.posetDepth Q := by
  apply le_antisymm
  · obtain ⟨f, hf⟩ := exists_strictMono_posetDepth P
    exact le_posetDepth_of_strictMono (e.strictMono.comp hf)
  · obtain ⟨f, hf⟩ := exists_strictMono_posetDepth Q
    exact le_posetDepth_of_strictMono (e.symm.strictMono.comp hf)

/-- Order duality preserves `Order.posetDepth`. -/
theorem posetDepth_dual (P : Type*) [PartialOrder P] [Fintype P] :
    Order.posetDepth Pᵒᵈ = Order.posetDepth P := by
  apply le_antisymm
  · obtain ⟨f, hf⟩ := exists_strictMono_posetDepth Pᵒᵈ
    let g : Fin (Order.posetDepth Pᵒᵈ) → P := fun i ↦ OrderDual.ofDual (f i.rev)
    have hg : StrictMono g := fun i j hij ↦ hf (Fin.rev_lt_rev.mpr hij)
    exact le_posetDepth_of_strictMono hg
  · obtain ⟨f, hf⟩ := exists_strictMono_posetDepth P
    let g : Fin (Order.posetDepth P) → Pᵒᵈ := fun i ↦ OrderDual.toDual (f i.rev)
    have hg : StrictMono g := fun i j hij ↦ hf (Fin.rev_lt_rev.mpr hij)
    exact le_posetDepth_of_strictMono hg

private lemma isChainSaturated_of_orderIso {A B : Type*} [PartialOrder A] [Fintype A]
    [PartialOrder B] [Fintype B] (φ : A ≃o B) (hA : IsChainSaturated A) :
    IsChainSaturated B := by
  classical
  intro C hC
  let C₀ : Finset A := C.map φ.symm.toEquiv.toEmbedding
  have hC₀_ch : IsChain (· ≤ ·) (C₀ : Set A) := by
    intro a ha b hb _
    obtain ⟨x, hx, rfl⟩ := mem_map.mp (mem_coe.mp ha)
    obtain ⟨y, hy, rfl⟩ := mem_map.mp (mem_coe.mp hb)
    rcases eq_or_ne x y with rfl | hne
    · exact Or.inl le_rfl
    · exact (hC.1 hx hy hne).imp (fun h ↦ φ.symm.monotone h) (fun h ↦ φ.symm.monotone h)
  have hC₀_max : Maximal (fun S : Finset A ↦ IsChain (· ≤ ·) (S : Set A)) C₀ := by
    refine ⟨hC₀_ch, fun D hD hCD ↦ ?_⟩
    let D' : Finset B := D.map φ.toEquiv.toEmbedding
    have hD'_ch : IsChain (· ≤ ·) (D' : Set B) := by
      intro x hx y hy _
      obtain ⟨a, ha, rfl⟩ := mem_map.mp (mem_coe.mp hx)
      obtain ⟨b, hb, rfl⟩ := mem_map.mp (mem_coe.mp hy)
      rcases eq_or_ne a b with rfl | hne
      · exact Or.inl le_rfl
      · exact (hD ha hb hne).imp (fun h ↦ φ.monotone h) (fun h ↦ φ.monotone h)
    have hCD' : C ⊆ D' := by
      intro x hx
      have hmem : φ.symm x ∈ D := hCD (mem_map.mpr ⟨x, hx, rfl⟩)
      exact mem_map.mpr ⟨φ.symm x, hmem, φ.apply_symm_apply x⟩
    have hD'C : D' ⊆ C := hC.2 hD'_ch hCD'
    intro a ha
    have hφa : φ a ∈ C := hD'C (mem_map.mpr ⟨a, ha, rfl⟩)
    exact mem_map.mpr ⟨φ a, hφa, φ.symm_apply_apply a⟩
  have hcard := hA C₀ hC₀_max
  rw [card_map] at hcard
  exact hcard.trans (posetDepth_congr φ)

/-- Order isomorphisms preserve `IsChainSaturated`. -/
theorem isChainSaturated_congr {P Q : Type*} [PartialOrder P] [Fintype P]
    [PartialOrder Q] [Fintype Q] (e : P ≃o Q) :
    IsChainSaturated P ↔ IsChainSaturated Q :=
  ⟨isChainSaturated_of_orderIso e, isChainSaturated_of_orderIso e.symm⟩

/-- Order duality preserves `IsChainSaturated`. -/
theorem isChainSaturated_dual_iff (P : Type*) [PartialOrder P] [Fintype P] :
    IsChainSaturated Pᵒᵈ ↔ IsChainSaturated P := by
  classical
  have hmap_ch : ∀ {S : Finset P},
      IsChain (· ≤ ·) ((S.map OrderDual.toDual.toEmbedding : Finset Pᵒᵈ) : Set Pᵒᵈ) ↔
      IsChain (· ≤ ·) (S : Set P) := by
    intro S
    constructor
    · intro h a ha b hb hne
      have h' := h (mem_coe.mpr (mem_map.mpr ⟨a, mem_coe.mp ha, rfl⟩))
        (mem_coe.mpr (mem_map.mpr ⟨b, mem_coe.mp hb, rfl⟩)) (by simpa using hne)
      exact h'.symm
    · intro h a ha b hb hne
      obtain ⟨x, hx, rfl⟩ := mem_map.mp (mem_coe.mp ha)
      obtain ⟨y, hy, rfl⟩ := mem_map.mp (mem_coe.mp hb)
      have hxy : x ≠ y := fun hEq ↦ hne (congrArg OrderDual.toDual hEq)
      exact (h (mem_coe.mpr hx) (mem_coe.mpr hy) hxy).symm
  constructor
  · intro hdual C hC
    let Cd : Finset Pᵒᵈ := C.map OrderDual.toDual.toEmbedding
    have hCd_max : Maximal (fun S : Finset Pᵒᵈ ↦ IsChain (· ≤ ·) (S : Set Pᵒᵈ)) Cd := by
      refine ⟨hmap_ch.mpr hC.1, fun D hD hCD ↦ ?_⟩
      let D₀ : Finset P := D.map OrderDual.ofDual.toEmbedding
      have hD₀_eq : D₀.map OrderDual.toDual.toEmbedding = D := by
        ext x; simp [D₀]
      have hD₀_ch : IsChain (· ≤ ·) (D₀ : Set P) := hmap_ch.mp (hD₀_eq.symm ▸ hD)
      have hCD₀ : C ⊆ D₀ := fun x hx ↦
        mem_map.mpr ⟨OrderDual.toDual x, hCD (mem_map.mpr ⟨x, hx, rfl⟩), rfl⟩
      have hD₀C : D₀ ⊆ C := hC.2 hD₀_ch hCD₀
      intro x hx
      exact mem_map.mpr ⟨OrderDual.ofDual x, hD₀C (mem_map.mpr ⟨x, hx, rfl⟩), rfl⟩
    have hcard := hdual Cd hCd_max
    rw [card_map, posetDepth_dual] at hcard
    exact hcard
  · intro hP C hC
    let C₀ : Finset P := C.map OrderDual.ofDual.toEmbedding
    have hC₀_eq : C₀.map OrderDual.toDual.toEmbedding = C := by
      ext x; simp [C₀]
    have hC₀_max : Maximal (fun S : Finset P ↦ IsChain (· ≤ ·) (S : Set P)) C₀ := by
      refine ⟨hmap_ch.mp (hC₀_eq.symm ▸ hC.1), fun D hD hCD ↦ ?_⟩
      let Dd : Finset Pᵒᵈ := D.map OrderDual.toDual.toEmbedding
      have hDd_ch : IsChain (· ≤ ·) (Dd : Set Pᵒᵈ) := hmap_ch.mpr hD
      have hCDd : C ⊆ Dd := fun x hx ↦
        mem_map.mpr ⟨OrderDual.ofDual x, hCD (mem_map.mpr ⟨x, hx, rfl⟩), rfl⟩
      have hDdC : Dd ⊆ C := hC.2 hDd_ch hCDd
      intro x hx
      exact mem_map.mpr ⟨OrderDual.toDual x, hDdC (mem_map.mpr ⟨x, hx, rfl⟩), rfl⟩
    have hcard := hP C₀ hC₀_max
    rw [card_map] at hcard
    rw [posetDepth_dual]
    exact hcard

/-- Order duality preserves the tree property of the Hasse diagram. -/
theorem hasse_isTree_dual_iff (P : Type*) [PartialOrder P] :
    (SimpleGraph.hasse Pᵒᵈ).IsTree ↔ (SimpleGraph.hasse P).IsTree :=
  SimpleGraph.hasseDualIso.isTree_iff

private lemma orderIso_covBy_iff {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    (e : P ≃o Q) {a b : P} : e a ⋖ e b ↔ a ⋖ b := by
  constructor
  · rintro ⟨hlt, hbet⟩
    refine ⟨e.lt_iff_lt.mp hlt, fun c hac hcb ↦ hbet (e.lt_iff_lt.mpr hac) (e.lt_iff_lt.mpr hcb)⟩
  · rintro ⟨hlt, hbet⟩
    refine ⟨e.lt_iff_lt.mpr hlt, fun c hac hcb ↦ ?_⟩
    have h1 : a < e.symm c := by simpa using e.symm.lt_iff_lt.mpr hac
    have h2 : e.symm c < b := by simpa using e.symm.lt_iff_lt.mpr hcb
    exact hbet h1 h2

/-- Order isomorphisms preserve the tree property of the Hasse diagram. -/
theorem hasse_isTree_congr {P Q : Type*} [PartialOrder P] [PartialOrder Q] (e : P ≃o Q) :
    (SimpleGraph.hasse P).IsTree ↔ (SimpleGraph.hasse Q).IsTree := by
  let iso : SimpleGraph.hasse P ≃g SimpleGraph.hasse Q :=
    { toEquiv := e.toEquiv
      map_rel_iff' := by
        intro a b
        simp only [SimpleGraph.hasse_adj, RelIso.coe_fn_toEquiv]
        exact or_congr (orderIso_covBy_iff e) (orderIso_covBy_iff e) }
  exact iso.isTree_iff

/-- A finite poset whose entire ground set is a chain is chain-saturated, with height equal to its
cardinality. -/
theorem posetDepth_eq_card_of_isChain_univ {P : Type*} [PartialOrder P] [Fintype P]
    (hch : IsChain (· ≤ ·) (Set.univ : Set P)) : Order.posetDepth P = Fintype.card P := by
  apply le_antisymm (Order.posetDepth_le_card P)
  have h := card_le_posetDepth_of_isChain (C := (univ : Finset P)) (by simpa using hch)
  simpa using h

/-- A finite poset whose entire ground set is a chain is chain-saturated. -/
theorem isChainSaturated_of_isChain_univ {P : Type*} [PartialOrder P] [Fintype P]
    (hch : IsChain (· ≤ ·) (Set.univ : Set P)) : IsChainSaturated P := by
  intro C hC
  have hC_univ : C = univ := subset_antisymm (subset_univ _)
    (hC.2 (by simpa using hch) (subset_univ _))
  rw [hC_univ, card_univ, posetDepth_eq_card_of_isChain_univ hch]

end Papers.arxiv_0803_3840
