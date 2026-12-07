module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Bukh, "Set families with a forbidden
   subposet", arXiv:0803.3840, https://arxiv.org/abs/0803.3840. Original paper copyright (c)
   2008 the author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SetFamily.MonotoneLevels
public import PaperLib.Order.Heyting.PosetComb
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Hasse

import Papers.arxiv_0803_3840.TreePosetBasic
import Papers.arxiv_0803_3840.TreePosetSaturation
import Papers.arxiv_0803_3840.TreePosetLeafInterval

/-!
# Monotone-Level Extremal Number for Tree-Hasse Posets

This module proves the second half of Theorem 1 of Boris Bukh, *Set families
with a forbidden subposet* (`arXiv:0803.3840v3`): every finite poset $P$ whose Hasse diagram is a
tree embeds as a weak subposet into the union of any $h(P)$ distinct levels of
$\mathrm{Mon}(\mathbb{Z})$, and consequently satisfies $l(P) = h(P) - 1$.

## Main declarations

- `Papers.arxiv_0803_3840.isWeakSubposet_biUnion_monotoneLevels_of_hasse_isTree`: every finite
  poset whose Hasse diagram is a tree embeds weakly into the union of any `Order.posetDepth P`
  distinct levels of `Order.EventuallyMonotoneZ`.
- `Papers.arxiv_0803_3840.monotoneLevelEx_eq_posetDepth_sub_one`: for every finite poset whose
  Hasse diagram is a tree, `Order.monotoneLevelEx P = Order.posetDepth P - 1`.

## Source correspondence

From `treeposetturan.tex`:

- Theorem 1, second statement (lines 153 and 586–614):
  `Papers.arxiv_0803_3840.isWeakSubposet_biUnion_monotoneLevels_of_hasse_isTree`,
  `Papers.arxiv_0803_3840.monotoneLevelEx_eq_posetDepth_sub_one`.
-/

public section

namespace Papers.arxiv_0803_3840

open Finset

universe u

/-! ### Part 1: Rank rigidity and base cases -/

private lemma strictMono_fin_self_eq_id {h : ℕ} {ψ : Fin h → Fin h} (hψ : StrictMono ψ) :
    ∀ i : Fin h, ψ i = i := by
  have hge : ∀ n : ℕ, ∀ hn : n < h, n ≤ (ψ ⟨n, hn⟩).1 := by
    intro n
    induction n with
    | zero => intro _; exact Nat.zero_le _
    | succ n ih =>
      intro hn
      have hlt : ψ ⟨n, by omega⟩ < ψ ⟨n + 1, hn⟩ := hψ (by simp [Fin.lt_def])
      have ihn := ih (by omega)
      have hval : (ψ ⟨n, by omega⟩).1 < (ψ ⟨n + 1, hn⟩).1 := hlt
      omega
  have hle : ∀ d : ℕ, ∀ i : Fin h, h - 1 - i.1 = d → (ψ i).1 ≤ i.1 := by
    intro d
    induction d with
    | zero =>
      intro i hi
      have hlt : (ψ i).1 < h := (ψ i).2
      omega
    | succ d ih =>
      intro i hi
      have hsucc : i.1 + 1 < h := by omega
      have hlt : ψ i < ψ ⟨i.1 + 1, hsucc⟩ := hψ (by simp [Fin.lt_def])
      have ihd : (ψ ⟨i.1 + 1, hsucc⟩).1 ≤ i.1 + 1 := ih ⟨i.1 + 1, hsucc⟩ (by dsimp; omega)
      have hval : (ψ i).1 < (ψ ⟨i.1 + 1, hsucc⟩).1 := hlt
      omega
  intro i
  exact Fin.ext (le_antisymm (hle (h - 1 - i.1) i rfl) (hge i.1 i.2))

private lemma strictMono_eq_of_range_subset {h : ℕ} (r : Fin h ↪o ℤ) {φ : Fin h → ℤ}
    (hφ : StrictMono φ) (hrange : ∀ i : Fin h, φ i ∈ Set.range r) :
    ∀ i : Fin h, φ i = r i := by
  let ψ : Fin h → Fin h := fun i ↦ (hrange i).choose
  have hψ_spec : ∀ i : Fin h, r (ψ i) = φ i := fun i ↦ (hrange i).choose_spec
  have hψ_strict : StrictMono ψ := fun i j hij ↦ by
    rw [← r.lt_iff_lt, hψ_spec i, hψ_spec j]
    exact hφ hij
  intro i
  rw [← hψ_spec i, strictMono_fin_self_eq_id hψ_strict i]

private lemma isChain_univ_of_hasse_isTree_of_posetDepth_le_one {P : Type*} [PartialOrder P]
    [Fintype P] (htree : (SimpleGraph.hasse P).IsTree) (h1 : Order.posetDepth P ≤ 1) :
    IsChain (· ≤ ·) (Set.univ : Set P) := by
  intro x _ y _ hxy
  exfalso
  obtain ⟨w⟩ := htree.connected x y
  cases w with
  | nil => exact hxy rfl
  | cons hadj _ =>
    rename_i z _
    have hlt : ∃ a b : P, a < b := by
      rcases SimpleGraph.hasse_adj.mp hadj with h | h
      · exact ⟨x, z, h.lt⟩
      · exact ⟨z, x, h.lt⟩
    obtain ⟨a, b, hab⟩ := hlt
    let f : Fin 2 → P := fun i ↦ if i.1 = 0 then a else b
    have hf : StrictMono f := fun i j hij ↦ by
      have hi : i.1 = 0 := by omega
      have hj : j.1 = 1 := by omega
      dsimp only [f]
      rw [hi, hj]
      simpa using hab
    have h2 : 2 ≤ Order.posetDepth P := le_posetDepth_of_strictMono hf
    omega

private lemma exists_embedding_monotoneLevels_of_isChain {P : Type*} [PartialOrder P] [Fintype P]
    (hch : IsChain (· ≤ ·) (Set.univ : Set P)) (r : Fin (Order.posetDepth P) ↪o ℤ) :
    ∃ π : P → Order.EventuallyMonotoneZ, Function.Injective π ∧ Monotone π ∧
      ∀ x : P, (π x).rank ∈ Set.range r := by
  obtain ⟨f, hf_strict, hf_range⟩ :=
    exists_strictMono_range_eq_of_isChain (C := (univ : Finset P)) (by simpa using hch)
  have hcard : #(univ : Finset P) = Order.posetDepth P := by
    rw [card_univ, posetDepth_eq_card_of_isChain_univ hch]
  let g : Fin (Order.posetDepth P) → P := fun i ↦ f (Fin.cast hcard.symm i)
  have hg_strict : StrictMono g := fun _ _ hij ↦ hf_strict (Fin.lt_def.mpr hij)
  have hg_surj : Function.Surjective g := fun x ↦ by
    have hx : x ∈ Set.range f := by
      rw [hf_range]
      simp
    obtain ⟨j, rfl⟩ := hx
    exact ⟨Fin.cast hcard j, congrArg f (Fin.ext rfl)⟩
  let e : Fin (Order.posetDepth P) ≃ P := Equiv.ofBijective g ⟨hg_strict.injective, hg_surj⟩
  have he_symm_mono : Monotone e.symm := fun x y hxy ↦ by
    have hle : g (e.symm x) ≤ g (e.symm y) := by
      change e (e.symm x) ≤ e (e.symm y)
      simpa using hxy
    exact hg_strict.le_iff_le.mp hle
  refine ⟨fun x ↦ Order.EventuallyMonotoneZ.step (r (e.symm x)), ?_, ?_, ?_⟩
  · exact Order.EventuallyMonotoneZ.step_injective.comp (r.injective.comp e.symm.injective)
  · exact Order.EventuallyMonotoneZ.step_mono.comp (r.monotone.comp he_symm_mono)
  · intro x
    rw [Order.EventuallyMonotoneZ.rank_step]
    exact ⟨e.symm x, rfl⟩

/-! ### Part 2: Lower leaf-interval inductive extension -/

private lemma card_fin_filter_lt {h : ℕ} (j₀ : Fin h) :
    #(univ.filter fun j : Fin h ↦ j < j₀) = j₀.1 := by
  classical
  symm
  rw [← card_range j₀.1]
  refine Finset.card_bij (fun n hn ↦ (⟨n, lt_trans (mem_range.mp hn) j₀.2⟩ : Fin h))
    ?_ ?_ ?_
  · intro n hn
    exact mem_filter.mpr ⟨mem_univ _, Fin.mk_lt_mk.mpr (mem_range.mp hn)⟩
  · intro a _ b _ hab
    exact congrArg Fin.val hab
  · intro j hj
    have hjlt : j.1 < j₀.1 := (mem_filter.mp hj).2
    exact ⟨j.1, mem_range.mpr hjlt, Fin.ext rfl⟩

private lemma exists_embedding_monotoneLevels_of_lowerLeafInterval {P : Type u} [PartialOrder P]
    [Fintype P] (hsat : IsChainSaturated P) {v : P} {I : Finset P} {u : P}
    (hI : IsLowerLeafInterval v I u) (r : Fin (Order.posetDepth P) ↪o ℤ)
    (ih : ∃ π' : {x : P // x ∉ I} → Order.EventuallyMonotoneZ,
      Function.Injective π' ∧ Monotone π' ∧
      ∀ w : {x : P // x ∉ I}, (π' w).rank ∈ Set.range r) :
    ∃ π : P → Order.EventuallyMonotoneZ, Function.Injective π ∧ Monotone π ∧
      ∀ x : P, (π x).rank ∈ Set.range r := by
  classical
  rcases isLowerLeafInterval_iff.mp hI with
    ⟨hvI, hI_ch, _, _, hI_card, huI, hI_comp, hsub_tree, hsub_sat, hsub_depth⟩
  have h1 : 1 ≤ Order.posetDepth P := by
    have _ : Nonempty P := ⟨v⟩
    exact one_le_posetDepth
  have hI_lt : #I < Order.posetDepth P := by omega
  obtain ⟨π', hπ'_inj, hπ'_mono, hπ'_rk⟩ := ih
  let u' : {x : P // x ∉ I} := ⟨u, huI⟩
  obtain ⟨C', hu'C'_sub, hC'_max⟩ :=
    exists_maximal_isChain_superset (C := ({u'} : Finset {x : P // x ∉ I})) (by simp)
  have hu'C' : u' ∈ C' := hu'C'_sub (mem_singleton_self u')
  have hsplit := isLowerLeafInterval_maximal_chain_split hI hsat hC'_max hu'C'
  have hC'_neg_card : #(C'.filter fun w : {x : P // x ∉ I} ↦ w.1 < u) = #I := by
    convert hsplit.2.1
  have hC'_card : #C' = Order.posetDepth P := by
    rw [isChainSaturated_iff.mp hsub_sat C' hC'_max, hsub_depth]
  obtain ⟨g₀, hg₀_strict, hg₀_range⟩ := exists_strictMono_range_eq_of_isChain hC'_max.1
  let g : Fin (Order.posetDepth P) → {x : P // x ∉ I} := fun j ↦ g₀ (Fin.cast hC'_card.symm j)
  have hg_strict : StrictMono g := fun _ _ hij ↦ hg₀_strict (Fin.lt_def.mpr hij)
  have hg_range : Set.range g = (C' : Set {x : P // x ∉ I}) := by
    ext w
    rw [← hg₀_range]
    constructor
    · rintro ⟨j, rfl⟩
      exact ⟨Fin.cast hC'_card.symm j, rfl⟩
    · rintro ⟨j, rfl⟩
      exact ⟨Fin.cast hC'_card j, by simp [g]⟩
  have hrk_g : ∀ j : Fin (Order.posetDepth P), (π' (g j)).rank = r j :=
    strictMono_eq_of_range_subset r
      (Order.EventuallyMonotoneZ.rank_strictMono.comp fun i j hij ↦
        lt_of_le_of_ne (hπ'_mono (hg_strict hij).le)
          (hπ'_inj.ne (hg_strict.injective.ne hij.ne)))
      (fun j ↦ hπ'_rk (g j))
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin (Order.posetDepth P), g j₀ = u' := by
    have : u' ∈ Set.range g := by
      rw [hg_range]
      exact hu'C'
    exact this
  have hfilter_eq : (C'.filter fun w : {x : P // x ∉ I} ↦ w.1 < u) =
      (univ.filter fun j : Fin (Order.posetDepth P) ↦ j < j₀).image g := by
    ext w
    simp only [mem_filter, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨hwC', hwu⟩
      have hw_range : w ∈ Set.range g := by
        rw [hg_range]
        exact hwC'
      obtain ⟨j, rfl⟩ := hw_range
      have hlt : g j < g j₀ := by
        rw [hj₀]
        exact hwu
      exact ⟨j, hg_strict.lt_iff_lt.mp hlt, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      refine ⟨?_, ?_⟩
      · rw [← mem_coe, ← hg_range]
        exact ⟨j, rfl⟩
      · have hlt : g j < g j₀ := hg_strict hj
        rwa [hj₀] at hlt
  have hj₀_val : j₀.1 = #I := by
    rw [← card_fin_filter_lt j₀, ← card_image_of_injective _ hg_strict.injective,
      ← hfilter_eq, hC'_neg_card]
  have hπ'_u_rk : (π' u').rank = r ⟨#I, hI_lt⟩ := by
    have hj₀_eq : j₀ = ⟨#I, hI_lt⟩ := Fin.ext hj₀_val
    rw [← hj₀, hrk_g j₀, hj₀_eq]
  obtain ⟨n₀, hn₀⟩ := Order.EventuallyMonotoneZ.exists_forall_ge_eq_one (univ.image π')
  have hn₀' : ∀ w : {x : P // x ∉ I}, ∀ n : ℤ, n₀ ≤ n → π' w n = 1 := fun w n hn ↦
    hn₀ (π' w) (mem_image_of_mem _ (mem_univ w)) n hn
  obtain ⟨fI, hfI_strict, hfI_range⟩ := exists_strictMono_range_eq_of_isChain hI_ch
  have hfI_mem : ∀ j : Fin #I, fI j ∈ I := fun j ↦ by
    rw [← mem_coe, ← hfI_range]
    exact ⟨j, rfl⟩
  let gI : Fin #I → I := fun j ↦ ⟨fI j, hfI_mem j⟩
  have hgI_bij : Function.Bijective gI :=
    ⟨fun a b h ↦ hfI_strict.injective (congrArg Subtype.val h),
     fun ⟨x, hx⟩ ↦ by
       have hx' : x ∈ Set.range fI := by
         rw [hfI_range]
         exact hx
       obtain ⟨j, rfl⟩ := hx'
       exact ⟨j, rfl⟩⟩
  let eI : I ≃ Fin #I := (Equiv.ofBijective gI hgI_bij).symm
  have heI_val : ∀ x : I, fI (eI x) = x.1 := fun x ↦
    congrArg Subtype.val ((Equiv.ofBijective gI hgI_bij).apply_symm_apply x)
  have heI_mono : ∀ x y : I, x.1 ≤ y.1 → eI x ≤ eI y := fun x y hxy ↦ by
    rw [← heI_val x, ← heI_val y] at hxy
    exact hfI_strict.le_iff_le.mp hxy
  let d : Fin #I → ℕ := fun j ↦ (r ⟨#I, hI_lt⟩ - r ⟨j.1, lt_trans j.2 hI_lt⟩).toNat
  have hd_cast : ∀ j : Fin #I, (d j : ℤ) = r ⟨#I, hI_lt⟩ - r ⟨j.1, lt_trans j.2 hI_lt⟩ := by
    intro j
    have hlt : r ⟨j.1, lt_trans j.2 hI_lt⟩ < r ⟨#I, hI_lt⟩ :=
      r.strictMono (Fin.mk_lt_mk.mpr j.2)
    exact Int.toNat_of_nonneg (by omega)
  have hd_pos : ∀ j : Fin #I, 0 < d j := by
    intro j
    have hlt : r ⟨j.1, lt_trans j.2 hI_lt⟩ < r ⟨#I, hI_lt⟩ :=
      r.strictMono (Fin.mk_lt_mk.mpr j.2)
    have hc := hd_cast j
    omega
  have hd_strictAnti : StrictAnti d := fun j₁ j₂ h12 ↦ by
    have hlt : r ⟨j₁.1, lt_trans j₁.2 hI_lt⟩ < r ⟨j₂.1, lt_trans j₂.2 hI_lt⟩ :=
      r.strictMono (Fin.mk_lt_mk.mpr h12)
    have hc1 := hd_cast j₁
    have hc2 := hd_cast j₂
    omega
  let π : P → Order.EventuallyMonotoneZ := fun x ↦
    if hx : x ∈ I then (π' u').zeroBlock n₀ (d (eI ⟨x, hx⟩)) else π' ⟨x, hx⟩
  refine ⟨π, ?_, ?_, ?_⟩
  · intro x y hxy
    by_cases hx : x ∈ I <;> by_cases hy : y ∈ I
    · simp only [π, hx, hy, ↓reduceDIte] at hxy
      have hd_eq : d (eI ⟨x, hx⟩) = d (eI ⟨y, hy⟩) :=
        (Order.EventuallyMonotoneZ.zeroBlock_strictAnti (hn₀' u')).injective hxy
      have he_eq : eI ⟨x, hx⟩ = eI ⟨y, hy⟩ := hd_strictAnti.injective hd_eq
      exact congrArg Subtype.val (eI.injective he_eq)
    · exfalso
      have h0 : π x n₀ = 0 := by
        simp only [π, hx, ↓reduceDIte]
        exact Order.EventuallyMonotoneZ.zeroBlock_apply_self_of_pos _ _ (hd_pos _)
      have h1' : π y n₀ = 1 := by
        simp only [π, hy, ↓reduceDIte]
        exact hn₀' ⟨y, hy⟩ n₀ le_rfl
      rw [hxy] at h0
      exact absurd (h0.symm.trans h1') (by decide)
    · exfalso
      have h1' : π x n₀ = 1 := by
        simp only [π, hx, ↓reduceDIte]
        exact hn₀' ⟨x, hx⟩ n₀ le_rfl
      have h0 : π y n₀ = 0 := by
        simp only [π, hy, ↓reduceDIte]
        exact Order.EventuallyMonotoneZ.zeroBlock_apply_self_of_pos _ _ (hd_pos _)
      rw [hxy] at h1'
      exact absurd (h1'.symm.trans h0) (by decide)
    · simp only [π, hx, hy, ↓reduceDIte] at hxy
      exact congrArg Subtype.val (hπ'_inj hxy)
  · intro x y hxy
    by_cases hx : x ∈ I <;> by_cases hy : y ∈ I
    · simp only [π, hx, hy, ↓reduceDIte]
      exact Order.EventuallyMonotoneZ.zeroBlock_anti _ _
        (hd_strictAnti.antitone (heI_mono ⟨x, hx⟩ ⟨y, hy⟩ hxy))
    · simp only [π, hx, hy, ↓reduceDIte]
      have huy : u ≤ y := (hI_comp x hx y hy).2.mp hxy
      exact (Order.EventuallyMonotoneZ.zeroBlock_le _ _ _).trans
        (hπ'_mono (show u' ≤ ⟨y, hy⟩ from huy))
    · exact ((hI_comp y hy x hx).1 hxy).elim
    · simp only [π, hx, hy, ↓reduceDIte]
      exact hπ'_mono (show (⟨x, hx⟩ : {z : P // z ∉ I}) ≤ ⟨y, hy⟩ from hxy)
  · intro x
    by_cases hx : x ∈ I
    · simp only [π, hx, ↓reduceDIte]
      rw [Order.EventuallyMonotoneZ.rank_zeroBlock _ (hn₀' u'), hπ'_u_rk, hd_cast]
      refine ⟨⟨(eI ⟨x, hx⟩).1, lt_trans (eI ⟨x, hx⟩).2 hI_lt⟩, ?_⟩
      omega
    · simp only [π, hx, ↓reduceDIte]
      exact hπ'_rk ⟨x, hx⟩

/-! ### Part 3: Strong induction for saturated tree-Hasse posets -/

private theorem exists_embedding_monotoneLevels_saturated_aux (m : ℕ) :
    ∀ (P : Type u) [PartialOrder P] [Fintype P],
      Fintype.card P ≤ m →
      (SimpleGraph.hasse P).IsTree →
      IsChainSaturated P →
      ∀ r : Fin (Order.posetDepth P) ↪o ℤ,
        ∃ π : P → Order.EventuallyMonotoneZ, Function.Injective π ∧ Monotone π ∧
          ∀ x : P, (π x).rank ∈ Set.range r := by
  induction m with
  | zero =>
    intro P _ _ hcard htree _ _
    have _ : Nonempty P := htree.connected.nonempty
    have hpos : 0 < Fintype.card P := Fintype.card_pos
    omega
  | succ m ih =>
    intro P _ _ hcard htree hsat r
    classical
    by_cases hch : IsChain (· ≤ ·) (Set.univ : Set P)
    · exact exists_embedding_monotoneLevels_of_isChain hch r
    · have hh : 2 ≤ Order.posetDepth P := by
        by_contra hlt
        exact hch (isChain_univ_of_hasse_isTree_of_posetDepth_le_one htree (by omega))
      rcases exists_lowerLeafInterval_or_dual htree hsat hh hch with
        ⟨v, I, u, hI⟩ | ⟨v, I, u, hI⟩
      · rcases isLowerLeafInterval_iff.mp hI with
          ⟨hvI, _, _, _, _, _, _, hsub_tree, hsub_sat, hsub_depth⟩
        have hsub_card : Fintype.card {x : P // x ∉ I} ≤ m := by
          have hlt : Fintype.card {x : P // x ∉ I} < Fintype.card P :=
            Fintype.card_subtype_lt (p := fun x : P ↦ x ∉ I) (x := v) (not_not.mpr hvI)
          omega
        let rsub : Fin (Order.posetDepth {x : P // x ∉ I}) ↪o ℤ :=
          (Fin.castOrderIso hsub_depth).toOrderEmbedding.trans r
        obtain ⟨π', hπ'_inj, hπ'_mono, hπ'_rk⟩ :=
          ih {x : P // x ∉ I} hsub_card hsub_tree hsub_sat rsub
        have hπ'_rk' : ∀ w : {x : P // x ∉ I}, (π' w).rank ∈ Set.range r := fun w ↦ by
          obtain ⟨j, hj⟩ := hπ'_rk w
          exact ⟨Fin.cast hsub_depth j, hj⟩
        exact exists_embedding_monotoneLevels_of_lowerLeafInterval hsat hI r
          ⟨π', hπ'_inj, hπ'_mono, hπ'_rk'⟩
      · rcases isLowerLeafInterval_iff.mp hI with
          ⟨hvI, _, _, _, _, _, _, hsub_tree, hsub_sat, hsub_depth⟩
        have hdual_dep : Order.posetDepth Pᵒᵈ = Order.posetDepth P := posetDepth_dual P
        let r' : Fin (Order.posetDepth Pᵒᵈ) ↪o ℤ :=
          OrderEmbedding.ofStrictMono
            (fun i ↦ -(r (Fin.cast hdual_dep i).rev) - 1)
            (fun i j hij ↦ by
              have hrev : (Fin.cast hdual_dep j).rev < (Fin.cast hdual_dep i).rev :=
                Fin.rev_lt_rev.mpr (Fin.lt_def.mpr hij)
              have hlt : r (Fin.cast hdual_dep j).rev < r (Fin.cast hdual_dep i).rev :=
                r.strictMono hrev
              dsimp only
              omega)
        have hsub_card : Fintype.card {x : Pᵒᵈ // x ∉ I} ≤ m := by
          have hlt : Fintype.card {x : Pᵒᵈ // x ∉ I} < Fintype.card Pᵒᵈ :=
            Fintype.card_subtype_lt (p := fun x : Pᵒᵈ ↦ x ∉ I) (x := v) (not_not.mpr hvI)
          have hcard_dual : Fintype.card Pᵒᵈ = Fintype.card P := Fintype.card_congr OrderDual.ofDual
          omega
        let rsub' : Fin (Order.posetDepth {x : Pᵒᵈ // x ∉ I}) ↪o ℤ :=
          (Fin.castOrderIso hsub_depth).toOrderEmbedding.trans r'
        obtain ⟨π', hπ'_inj, hπ'_mono, hπ'_rk⟩ :=
          ih {x : Pᵒᵈ // x ∉ I} hsub_card hsub_tree hsub_sat rsub'
        have hπ'_rk' : ∀ w : {x : Pᵒᵈ // x ∉ I}, (π' w).rank ∈ Set.range r' := fun w ↦ by
          obtain ⟨j, hj⟩ := hπ'_rk w
          exact ⟨Fin.cast hsub_depth j, hj⟩
        obtain ⟨πd, hπd_inj, hπd_mono, hπd_rk⟩ :=
          exists_embedding_monotoneLevels_of_lowerLeafInterval
            ((isChainSaturated_dual_iff P).mpr hsat) hI r' ⟨π', hπ'_inj, hπ'_mono, hπ'_rk'⟩
        refine ⟨fun x ↦
            Order.EventuallyMonotoneZ.dualIso (OrderDual.toDual (πd (OrderDual.toDual x))),
          ?_, ?_, ?_⟩
        · exact Order.EventuallyMonotoneZ.dualIso.injective.comp
            (OrderDual.toDual.injective.comp (hπd_inj.comp OrderDual.toDual.injective))
        · intro x y hxy
          have hdual_le : OrderDual.toDual y ≤ OrderDual.toDual x :=
            OrderDual.toDual_le_toDual.mpr hxy
          have hπd_le : πd (OrderDual.toDual y) ≤ πd (OrderDual.toDual x) := hπd_mono hdual_le
          exact Order.EventuallyMonotoneZ.dualIso.monotone
            (OrderDual.toDual_le_toDual.mpr hπd_le)
        · intro x
          rw [Order.EventuallyMonotoneZ.rank_dualIso]
          obtain ⟨i, hi⟩ := hπd_rk (OrderDual.toDual x)
          refine ⟨(Fin.cast hdual_dep i).rev, ?_⟩
          have hr'i : -(r (Fin.cast hdual_dep i).rev) - 1 = (πd (OrderDual.toDual x)).rank := hi
          omega

private theorem exists_embedding_monotoneLevels_saturated {P : Type u} [PartialOrder P] [Fintype P]
    (htree : (SimpleGraph.hasse P).IsTree) (hsat : IsChainSaturated P)
    (r : Fin (Order.posetDepth P) ↪o ℤ) :
    ∃ π : P → Order.EventuallyMonotoneZ, Function.Injective π ∧ Monotone π ∧
      ∀ x : P, (π x).rank ∈ Set.range r :=
  exists_embedding_monotoneLevels_saturated_aux (Fintype.card P) P le_rfl htree hsat r

/-! ### Part 4: Public embedding theorem and evaluation `l(P) = h(P) - 1` -/

/-- Every finite poset $P$ whose Hasse diagram is a tree embeds as a weak subposet into the union
of any $h(P)$ distinct levels of $\mathrm{Mon}(\mathbb{Z})$. -/
theorem isWeakSubposet_biUnion_monotoneLevels_of_hasse_isTree {P : Type*} [PartialOrder P]
    [Fintype P] (htree : (SimpleGraph.hasse P).IsTree)
    {𝒞 : Finset (Set Order.EventuallyMonotoneZ)}
    (hL : ∀ L ∈ 𝒞, Order.IsMonotoneLevel L)
    (hcard : Order.posetDepth P ≤ #𝒞) :
    Order.IsWeakSubposet P (⋃ L ∈ 𝒞, L) := by
  classical
  obtain ⟨Q, _, _, hsatQ, htreeQ, hdepthQ, ⟨ePQ⟩⟩ :=
    exists_saturated_tree_poset_orderEmbedding htree
  let rkOf : {L : Set Order.EventuallyMonotoneZ // L ∈ 𝒞} → ℤ :=
    fun L ↦ (Order.isMonotoneLevel_iff_exists_rank.mp (hL L.1 L.2)).choose
  have hrk_spec : ∀ L : {L // L ∈ 𝒞}, L.1 = Order.monotoneLevelOfRank (rkOf L) :=
    fun L ↦ (Order.isMonotoneLevel_iff_exists_rank.mp (hL L.1 L.2)).choose_spec
  have hrk_inj : Function.Injective rkOf := fun L₁ L₂ heq ↦
    Subtype.ext ((hrk_spec L₁).trans (heq ▸ (hrk_spec L₂).symm))
  let K : Finset ℤ := 𝒞.attach.image rkOf
  have hK_card : Order.posetDepth Q ≤ #K := by
    rw [card_image_of_injective _ hrk_inj, card_attach, hdepthQ]
    exact hcard
  let r : Fin (Order.posetDepth Q) ↪o ℤ :=
    (Fin.castLEOrderEmb hK_card).trans (K.orderEmbOfFin rfl)
  obtain ⟨πQ, hπQ_inj, hπQ_mono, hπQ_rk⟩ :=
    exists_embedding_monotoneLevels_saturated htreeQ hsatQ r
  have hmem : ∀ x : P, πQ (ePQ x) ∈ ⋃ L ∈ 𝒞, L := fun x ↦ by
    obtain ⟨i, hi⟩ := hπQ_rk (ePQ x)
    have hr_mem : r i ∈ K := K.orderEmbOfFin_mem rfl (Fin.castLE hK_card i)
    obtain ⟨L, _, hLrk⟩ := mem_image.mp hr_mem
    refine Set.mem_biUnion L.2 ?_
    rw [hrk_spec L, Order.mem_monotoneLevelOfRank, hLrk, hi]
  rw [Order.isWeakSubposet_iff]
  refine ⟨fun x ↦ ⟨πQ (ePQ x), hmem x⟩, ?_, ?_⟩
  · intro x y hxy
    exact ePQ.injective (hπQ_inj (congrArg Subtype.val hxy))
  · intro x y hxy
    exact hπQ_mono (ePQ.monotone hxy)

/-- For every finite poset $P$ whose Hasse diagram is a tree, the monotone-level extremal number
$l(P)$ equals $h(P) - 1$. -/
theorem monotoneLevelEx_eq_posetDepth_sub_one {P : Type*} [PartialOrder P] [Fintype P]
    (htree : (SimpleGraph.hasse P).IsTree) :
    Order.monotoneLevelEx P = Order.posetDepth P - 1 := by
  have _ : Nonempty P := htree.connected.nonempty
  have h1 : 1 ≤ Order.posetDepth P := one_le_posetDepth
  apply le_antisymm
  · refine Order.monotoneLevelEx_le fun 𝒞 hL hfree ↦ ?_
    by_contra hgt
    have hge : Order.posetDepth P ≤ #𝒞 := by omega
    have hweak := isWeakSubposet_biUnion_monotoneLevels_of_hasse_isTree htree hL hge
    rw [Set.isPosetFree_def] at hfree
    exact hfree hweak
  · set k : ℕ := Order.posetDepth P - 1
    have hk : k + 1 = Order.posetDepth P := by omega
    obtain ⟨f, hf⟩ := exists_strictMono_posetDepth P
    have hsub : Order.IsWeakSubposet (Fin (k + 1)) P := by
      rw [Order.isWeakSubposet_iff]
      exact ⟨fun i ↦ f (Fin.cast hk i),
        hf.injective.comp (Fin.castOrderIso hk).injective,
        fun _ _ hab ↦ hf.monotone (Fin.le_def.mpr hab)⟩
    rw [← Order.monotoneLevelEx_fin_succ k]
    exact Order.monotoneLevelEx_mono_poset hsub

end Papers.arxiv_0803_3840
