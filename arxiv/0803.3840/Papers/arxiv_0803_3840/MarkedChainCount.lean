module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Bukh, "Set families with a forbidden
   subposet", arXiv:0803.3840, https://arxiv.org/abs/0803.3840. Original paper copyright (c)
   2008 the author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Sups

import PaperLib.Combinatorics.Enumerative.BooleanChainBound
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Positivity

/-!
# Maximal Boolean Chains, $k$-Marked Chains, and Bukh's Bottleneck Bad-Chain Bound

Maximal-chain and $k$-marked-chain counting on $\mathcal{P}(\mathrm{Fin}\,n)$ for Boris Bukh's
asymptotic determination of $\mathrm{ex}(n, P)$ for tree-Hasse posets (`arXiv:0803.3840v3`):

1. **Maximal Boolean chains**: `IsMaximalBooleanChain M` ($|M| = n + 1$ and chain, or unique set
   of each size $0 \le r \le n$), `maximalBooleanChains n` of size $n!$ with $|F|!(n - |F|)!$
   chains through $F$, and `Finset.compls` invariance.
2. **$k$-marked chains and duality**: `IsMarkedChain`, `IsMarkedChainIn`, `markedChainsIn`, and the
   complement-reversal involution `dualMarkedChain`.
3. **Supersaturated $k$-marked chain bound**: for $k \ge 1$ and
   $|\mathcal{F}| \ge (k - 1 + \varepsilon)\binom{n}{\lfloor n / 2 \rfloor}$, double counting gives
   $|\mathrm{markedChainsIn}\,k\,\mathcal{F}| \ge (\varepsilon / k) n!$
   (`le_card_markedChainsIn_of_card_ge`).
4. **Top-prefix bottlenecks and bad-chain bound**: for $1 \le s < k$, chain-intersection bound $K$,
   and $n / 4 \le |F| \le 3 n / 4$ on $\mathcal{F}$, two-stage upper-segment fiber counting bounds
   `badMarkedChains` by $(m \cdot 4^{K + 1} / n) n!$ (`card_badMarkedChains_le`,
   `le_card_goodMarkedChains`).

## Main declarations

All declarations below reside in `namespace Papers.arxiv_0803_3840`:

- `IsMaximalBooleanChain`, `isMaximalBooleanChain_def`, `isMaximalBooleanChain_iff`,
  `isMaximalBooleanChain_iff_existsUnique_card`, `IsMaximalBooleanChain.existsUnique_card`,
  `isMaximalBooleanChain_compls`, `maximalBooleanChains`, `maximalBooleanChains_def`,
  `mem_maximalBooleanChains`, `card_maximalBooleanChains`,
  `card_maximalBooleanChains_containing`, `card_maximalBooleanChains_containing_mul_choose`.
- `IsMarkedChain`, `isMarkedChain_def`, `isMarkedChain_iff`, `IsMarkedChainIn`,
  `isMarkedChainIn_def`, `isMarkedChainIn_iff`, `markedChainsIn`, `markedChainsIn_def`,
  `mem_markedChainsIn`, `card_markedChainsIn_eq_sum_choose`, `dualMarkedChain`,
  `dualMarkedChain_def`, `dualMarkedChain_dualMarkedChain`, `involutive_dualMarkedChain`,
  `isMarkedChain_dualMarkedChain`, `isMarkedChainIn_compls_dualMarkedChain`,
  `image_dualMarkedChain_markedChainsIn`, `card_markedChainsIn_compls`,
  `le_card_markedChainsIn_of_card_ge`.
- `IsTopBottleneck`, `isTopBottleneck_def`, `isTopBottleneck_iff`, `goodMarkedChains`,
  `goodMarkedChains_def`, `mem_goodMarkedChains`, `badMarkedChains`, `badMarkedChains_def`,
  `mem_badMarkedChains`, `exists_mem_of_mem_goodMarkedChains`, `card_badMarkedChains_le`,
  `le_card_goodMarkedChains`, `exists_goodMarkedChains_nonempty_witness`.

## Source correspondence

From `treeposetturan.tex`:

- Lines 246–253 (maximal chains and $k$-marked chains): `IsMaximalBooleanChain`,
  `isMaximalBooleanChain_iff`, `isMaximalBooleanChain_iff_existsUnique_card`,
  `maximalBooleanChains`, `card_maximalBooleanChains`, `card_maximalBooleanChains_containing`,
  `isMaximalBooleanChain_compls`, `IsMarkedChain`, `IsMarkedChainIn`, `markedChainsIn`,
  `dualMarkedChain`, `isMarkedChainIn_compls_dualMarkedChain`.
- Lemma 4 (lines 254–281): `card_markedChainsIn_eq_sum_choose`,
  `le_card_markedChainsIn_of_card_ge`.
- Bottleneck and bad-chain bound in Lemma 7 (lines 456–538): `IsTopBottleneck`,
  `goodMarkedChains`, `badMarkedChains`, `exists_mem_of_mem_goodMarkedChains`,
  `card_badMarkedChains_le`, `le_card_goodMarkedChains`,
  `exists_goodMarkedChains_nonempty_witness`.

## Formalization Notes

In Lemma 7, $s = k - |I|$ ($1 \le s < k$) is fixed on line 454 and lines 522–530 bound
bad chains for that single $s$ by $(4 |P| \binom{K}{s}^2 / n) n! \le (|P| 4^{K + 1} / n) n!$ (while
line 467 momentarily writes "for some $s$"); parameterizing by `hs : s ≤ k` isolates this exact
fixed-$s$ bound.
-/

public section

namespace Papers.arxiv_0803_3840

open Finset
open scoped FinsetFamily

/-! ### 1. Maximal chains in the Boolean lattice $\mathcal{P}(\mathrm{Fin}\,n)$ -/

section MaximalBooleanChains

private lemma injOn_card_of_isChain {α : Type*} {C : Finset (Finset α)}
    (hc : IsChain (· ⊆ ·) (C : Set (Finset α))) :
    Set.InjOn Finset.card (C : Set (Finset α)) := by
  intro A hA B hB hcard
  by_contra hne
  rcases hc hA hB hne with hAB | hBA
  · exact hne (eq_of_subset_of_card_le hAB hcard.ge)
  · exact hne (eq_of_subset_of_card_le hBA hcard.le).symm

private lemma card_image_card_of_isChain {α : Type*} {C : Finset (Finset α)}
    (hc : IsChain (· ⊆ ·) (C : Set (Finset α))) :
    #(C.image Finset.card) = #C :=
  card_image_of_injOn (injOn_card_of_isChain hc)

private lemma subset_of_card_le_of_isChain {α : Type*} {C : Finset (Finset α)}
    (hc : IsChain (· ⊆ ·) (C : Set (Finset α))) {X Y : Finset α}
    (hX : X ∈ C) (hY : Y ∈ C) (hle : #X ≤ #Y) : X ⊆ Y := by
  by_cases hEq : X = Y
  · exact hEq.le
  · rcases hc hX hY hEq with hsub | hsup
    · exact hsub
    · exact (hEq (eq_of_subset_of_card_le hsup hle).symm).elim

private lemma image_card_subset_Icc {α : Type*} [DecidableEq α] {A B : Finset α}
    {C : Finset (Finset α)} (hsub : C ⊆ Icc A B) :
    C.image Finset.card ⊆ Icc #A #B := by
  intro r hr
  obtain ⟨X, hX, rfl⟩ := mem_image.mp hr
  obtain ⟨hAX, hXB⟩ := mem_Icc.mp (hsub hX)
  exact mem_Icc.mpr ⟨card_le_card hAX, card_le_card hXB⟩

private lemma card_le_of_subset_Icc_of_isChain {α : Type*} [DecidableEq α] {A B : Finset α}
    (hAB : A ⊆ B) {C : Finset (Finset α)} (hsub : C ⊆ Icc A B)
    (hc : IsChain (· ⊆ ·) (C : Set (Finset α))) :
    #C ≤ #(B \ A) + 1 := by
  have hle := card_le_card (image_card_subset_Icc hsub)
  rw [card_image_card_of_isChain hc, Nat.card_Icc] at hle
  have hsdiff := card_sdiff_of_subset hAB
  have hcard : #A ≤ #B := card_le_card hAB
  omega

private lemma exists_subsuperset_in_chain_Icc {α : Type*} [DecidableEq α] {A B : Finset α}
    (hAB : A ⊆ B) {C : Finset (Finset α)} (hsub : C ⊆ Icc A B)
    (hc : IsChain (· ⊆ ·) (C : Set (Finset α))) {r : ℕ} (hrA : #A ≤ r) (hrB : r ≤ #B) :
    ∃ X ∈ Icc A B, #X = r ∧
      IsChain (· ⊆ ·) ((insert X C : Finset (Finset α)) : Set (Finset α)) := by
  let C' : Finset (Finset α) := insert A (insert B C)
  have hBC_ch : IsChain (· ⊆ ·) ((insert B C : Finset (Finset α)) : Set (Finset α)) := by
    rw [coe_insert]
    exact hc.insert fun Y hY _ ↦ Or.inr (mem_Icc.mp (hsub hY)).2
  have hC'_ch : IsChain (· ⊆ ·) (C' : Set (Finset α)) := by
    dsimp [C']; rw [coe_insert]
    refine hBC_ch.insert fun Y hY _ ↦ ?_
    rcases mem_insert.mp (mem_coe.mp hY) with rfl | hYC
    · exact Or.inl hAB
    · exact Or.inl (mem_Icc.mp (hsub hYC)).1
  let L := C'.filter fun Y ↦ #Y ≤ r
  let U := C'.filter fun Y ↦ r ≤ #Y
  have hAL : A ∈ L := mem_filter.mpr ⟨mem_insert_self A _, hrA⟩
  have hBU : B ∈ U := mem_filter.mpr ⟨mem_insert_of_mem (mem_insert_self B C), hrB⟩
  obtain ⟨X₀, hX₀L, hX₀max⟩ := exists_max_image L Finset.card ⟨A, hAL⟩
  obtain ⟨Y₀, hY₀U, hY₀min⟩ := exists_min_image U Finset.card ⟨B, hBU⟩
  have hX₀C' : X₀ ∈ C' := (mem_filter.mp hX₀L).1
  have hY₀C' : Y₀ ∈ C' := (mem_filter.mp hY₀U).1
  have hX₀_le : #X₀ ≤ r := (mem_filter.mp hX₀L).2
  have hr_Y₀ : r ≤ #Y₀ := (mem_filter.mp hY₀U).2
  have hAX₀ : A ⊆ X₀ :=
    subset_of_card_le_of_isChain hC'_ch (mem_insert_self A _) hX₀C' (hX₀max A hAL)
  have hY₀B : Y₀ ⊆ B :=
    subset_of_card_le_of_isChain hC'_ch hY₀C' (mem_insert_of_mem (mem_insert_self B C))
      (hY₀min B hBU)
  have hX₀Y₀ : X₀ ⊆ Y₀ := subset_of_card_le_of_isChain hC'_ch hX₀C' hY₀C' (hX₀_le.trans hr_Y₀)
  obtain ⟨X, hX₀X, hXY₀, hXcard⟩ := exists_subsuperset_card_eq hX₀Y₀ hX₀_le hr_Y₀
  refine ⟨X, mem_Icc.mpr ⟨hAX₀.trans hX₀X, hXY₀.trans hY₀B⟩, hXcard, ?_⟩
  rw [coe_insert]
  refine hc.insert fun Z hZ _ ↦ ?_
  have hZC' : Z ∈ C' := mem_insert_of_mem (mem_insert_of_mem (mem_coe.mp hZ))
  rcases le_or_gt #Z r with hZr | hZr
  · exact Or.inr ((subset_of_card_le_of_isChain hC'_ch hZC' hX₀C'
      (hX₀max Z (mem_filter.mpr ⟨hZC', hZr⟩))).trans hX₀X)
  · exact Or.inl (hXY₀.trans (subset_of_card_le_of_isChain hC'_ch hY₀C' hZC'
      (hY₀min Z (mem_filter.mpr ⟨hZC', hZr.le⟩))))

private lemma isChain_subset_iff_ssubset {α : Type*} {C : Finset (Finset α)} :
    IsChain (· ⊆ ·) (C : Set (Finset α)) ↔ IsChain (· < ·) (C : Set (Finset α)) :=
  ⟨fun h _ hX _ hY hne ↦ (h hX hY hne).imp (fun s ↦ lt_of_le_of_ne s hne)
      (fun s ↦ lt_of_le_of_ne s hne.symm),
    fun h _ hX _ hY hne ↦ (h hX hY hne).imp LT.lt.le LT.lt.le⟩

private lemma mem_maximalChainFinsetsIcc_finset_iff {α : Type*} [DecidableEq α]
    {A B : Finset α} (hAB : A ⊆ B) {C : Finset (Finset α)} :
    C ∈ PosetChain.maximalChainFinsetsIcc A B ↔
      C ⊆ Icc A B ∧ #C = #(B \ A) + 1 ∧ IsChain (· ⊆ ·) (C : Set (Finset α)) := by
  rw [PosetChain.mem_maximalChainFinsetsIcc, PosetChain.isMaximalChainIcc_iff,
    PosetChain.mem_strictChainFinsetsIcc]
  have hsdiff := card_sdiff_of_subset hAB
  have hle : #A ≤ #B := card_le_card hAB
  constructor
  · rintro ⟨⟨hsub, hch_lt, _, _⟩, hmax⟩
    have hch : IsChain (· ⊆ ·) (C : Set (Finset α)) := isChain_subset_iff_ssubset.mpr hch_lt
    refine ⟨hsub, ?_, hch⟩
    have himg_eq : C.image Finset.card = Icc #A #B := by
      refine Subset.antisymm (image_card_subset_Icc hsub) fun r hr ↦ ?_
      obtain ⟨hrA, hrB⟩ := mem_Icc.mp hr
      obtain ⟨X, hXIcc, hXcard, hXch⟩ := exists_subsuperset_in_chain_Icc hAB hsub hch hrA hrB
      have hXC : X ∈ C := by
        by_contra hnot
        exact hmax X hXIcc hnot (isChain_subset_iff_ssubset.mp hXch)
      exact mem_image.mpr ⟨X, hXC, hXcard⟩
    have hcard := congrArg Finset.card himg_eq
    rw [card_image_card_of_isChain hch, Nat.card_Icc] at hcard
    omega
  · rintro ⟨hsub, hcard, hch⟩
    have himg_eq : C.image Finset.card = Icc #A #B := by
      refine eq_of_subset_of_card_le (image_card_subset_Icc hsub) ?_
      rw [card_image_card_of_isChain hch, Nat.card_Icc]
      omega
    have hex_card : ∀ r ∈ Icc #A #B, ∃ Y ∈ C, #Y = r := fun r hr ↦
      mem_image.mp (himg_eq.symm ▸ hr)
    obtain ⟨YA, hYA, hYA_card⟩ := hex_card #A (mem_Icc.mpr ⟨le_rfl, hle⟩)
    have hAC : A ∈ C := eq_of_subset_of_card_le (mem_Icc.mp (hsub hYA)).1 hYA_card.le ▸ hYA
    obtain ⟨YB, hYB, hYB_card⟩ := hex_card #B (mem_Icc.mpr ⟨hle, le_rfl⟩)
    have hBC : B ∈ C := (eq_of_subset_of_card_le (mem_Icc.mp (hsub hYB)).2 hYB_card.ge).symm ▸ hYB
    refine ⟨⟨hsub, isChain_subset_iff_ssubset.mp hch, hAC, hBC⟩, fun X hXIcc hXnot hXch_lt ↦ ?_⟩
    obtain ⟨hAX, hXB⟩ := mem_Icc.mp hXIcc
    obtain ⟨Y, hYC, hYcard⟩ := hex_card #X (mem_Icc.mpr ⟨card_le_card hAX, card_le_card hXB⟩)
    have hXY_ne : X ≠ Y := fun hEq ↦ hXnot (hEq ▸ hYC)
    have hXch : IsChain (· ⊆ ·) ((insert X C : Finset (Finset α)) : Set (Finset α)) :=
      isChain_subset_iff_ssubset.mpr hXch_lt
    rcases hXch (mem_coe.mpr (mem_insert_self X C))
        (mem_coe.mpr (mem_insert_of_mem hYC)) hXY_ne with hXY | hYX
    · exact hXY_ne (eq_of_subset_of_card_le hXY hYcard.le)
    · exact hXY_ne (eq_of_subset_of_card_le hYX hYcard.ge).symm

/-- A finite family $M$ of subsets of $\mathrm{Fin}\,n$ is a maximal Boolean chain if $M$ is
maximal with respect to inclusion among all subset chains in $\mathcal{P}(\mathrm{Fin}\,n)$. -/
def IsMaximalBooleanChain {n : ℕ} (M : Finset (Finset (Fin n))) : Prop :=
  Maximal (fun S : Set (Finset (Fin n)) ↦ IsChain (· ⊆ ·) S) (M : Set (Finset (Fin n)))

/-- Definitional unfolding of `IsMaximalBooleanChain`. -/
theorem isMaximalBooleanChain_def {n : ℕ} (M : Finset (Finset (Fin n))) :
    IsMaximalBooleanChain M =
      Maximal (fun S : Set (Finset (Fin n)) ↦ IsChain (· ⊆ ·) S) (M : Set (Finset (Fin n))) := by
  rfl

/-- Characterization of `IsMaximalBooleanChain`: a family $M \subseteq
\mathcal{P}(\mathrm{Fin}\,n)$ is a maximal chain if and only if $|M| = n + 1$ and $M$ is a chain
under subset inclusion. -/
@[grind =]
theorem isMaximalBooleanChain_iff {n : ℕ} {M : Finset (Finset (Fin n))} :
    IsMaximalBooleanChain M ↔ #M = n + 1 ∧ IsChain (· ⊆ ·) (M : Set (Finset (Fin n))) := by
  have hsub_univ : M ⊆ Icc (∅ : Finset (Fin n)) univ := fun X _ ↦
    mem_Icc.mpr ⟨empty_subset X, subset_univ X⟩
  constructor
  · intro hM
    have hch : IsChain (· ⊆ ·) (M : Set (Finset (Fin n))) := hM.prop
    refine ⟨?_, hch⟩
    have himg_eq : M.image Finset.card = Icc 0 n := by
      refine Subset.antisymm (by simpa using image_card_subset_Icc hsub_univ) fun r hr ↦ ?_
      obtain ⟨_, hrn⟩ := mem_Icc.mp hr
      obtain ⟨X, _, hXcard, hXch⟩ := exists_subsuperset_in_chain_Icc (empty_subset univ)
        hsub_univ hch (by simp) (by simpa using hrn)
      have hXM : X ∈ M := by
        have heq := hM.eq_of_subset hXch (by rw [coe_insert]; exact Set.subset_insert X _)
        have hmem : X ∈ ((insert X M : Finset (Finset (Fin n))) : Set (Finset (Fin n))) :=
          mem_coe.mpr (mem_insert_self X M)
        exact mem_coe.mp (heq ▸ hmem)
      exact mem_image.mpr ⟨X, hXM, hXcard⟩
    have hcard := congrArg Finset.card himg_eq
    rwa [card_image_card_of_isChain hch, Nat.card_Icc, Nat.sub_zero] at hcard
  · rintro ⟨hcard, hch⟩
    have himg_eq : M.image Finset.card = Icc 0 n := by
      refine eq_of_subset_of_card_le (by simpa using image_card_subset_Icc hsub_univ) ?_
      rw [card_image_card_of_isChain hch, Nat.card_Icc, Nat.sub_zero, hcard]
    refine ⟨hch, fun S hS hMS X hXS ↦ ?_⟩
    have hXle : #X ≤ n := by simpa using X.card_le_univ
    obtain ⟨Y, hYM, hYcard⟩ := mem_image.mp (himg_eq.symm ▸ mem_Icc.mpr ⟨Nat.zero_le _, hXle⟩)
    have hYS : Y ∈ S := hMS hYM
    by_cases hXY : X = Y
    · exact hXY ▸ hYM
    · rcases hS hXS hYS hXY with hsub | hsup
      · exact eq_of_subset_of_card_le hsub hYcard.le ▸ hYM
      · exact (eq_of_subset_of_card_le hsup hYcard.ge).symm ▸ hYM

/-- Computable decidability of `IsMaximalBooleanChain`. -/
instance instDecidableIsMaximalBooleanChain {n : ℕ} (M : Finset (Finset (Fin n))) :
    Decidable (IsMaximalBooleanChain M) :=
  decidable_of_iff'
    (#M = n + 1 ∧ ∀ A ∈ M, ∀ B ∈ M, A ≠ B → A ⊆ B ∨ B ⊆ A)
    isMaximalBooleanChain_iff

/-- Every maximal Boolean chain $M$ in $\mathcal{P}(\mathrm{Fin}\,n)$ is a subset chain. -/
theorem IsMaximalBooleanChain.isChain {n : ℕ} {M : Finset (Finset (Fin n))}
    (hM : IsMaximalBooleanChain M) : IsChain (· ⊆ ·) (M : Set (Finset (Fin n))) :=
  (isMaximalBooleanChain_iff.mp hM).2

private lemma image_card_subset_range_succ {n : ℕ} (M : Finset (Finset (Fin n))) :
    M.image Finset.card ⊆ range (n + 1) := fun _ hk ↦ by
  obtain ⟨X, _, rfl⟩ := mem_image.mp hk
  exact mem_range.mpr (Nat.lt_succ_of_le (by simpa using X.card_le_univ))

/-- Every maximal Boolean chain in $\mathcal{P}(\mathrm{Fin}\,n)$ contains a unique subset of each
cardinality $0 \le r \le n$. -/
theorem IsMaximalBooleanChain.existsUnique_card {n : ℕ} {M : Finset (Finset (Fin n))}
    (hM : IsMaximalBooleanChain M) {r : ℕ} (hr : r ≤ n) : ∃! F, F ∈ M ∧ #F = r := by
  obtain ⟨hcard, hch⟩ := isMaximalBooleanChain_iff.mp hM
  have himg : M.image Finset.card = range (n + 1) := eq_of_subset_of_card_le
    (image_card_subset_range_succ M) (by rw [card_image_card_of_isChain hch, hcard, card_range])
  obtain ⟨F, hFM, hFr⟩ := mem_image.mp (himg.symm ▸ mem_range.mpr (Nat.lt_succ_of_le hr))
  exact ⟨F, ⟨hFM, hFr⟩, fun G ⟨hGM, hGr⟩ ↦ injOn_card_of_isChain hch hGM hFM (hGr.trans hFr.symm)⟩

/-- Cardinality-profile characterization of `IsMaximalBooleanChain`: a family $M \subseteq
\mathcal{P}(\mathrm{Fin}\,n)$ is a maximal chain if and only if $M$ is a subset chain and contains a
unique set of each cardinality $0 \le r \le n$. -/
theorem isMaximalBooleanChain_iff_existsUnique_card {n : ℕ} {M : Finset (Finset (Fin n))} :
    IsMaximalBooleanChain M ↔
      IsChain (· ⊆ ·) (M : Set (Finset (Fin n))) ∧ ∀ r ≤ n, ∃! F, F ∈ M ∧ #F = r := by
  refine ⟨fun hM ↦ ⟨hM.isChain, fun _ hr ↦ hM.existsUnique_card hr⟩, fun ⟨hch, hex⟩ ↦ ?_⟩
  refine isMaximalBooleanChain_iff.mpr ⟨?_, hch⟩
  have hsup : range (n + 1) ⊆ M.image Finset.card := fun r hr ↦ by
    obtain ⟨F, ⟨hFM, hFr⟩, _⟩ := hex r (Nat.lt_succ_iff.mp (mem_range.mp hr))
    exact mem_image.mpr ⟨F, hFM, hFr⟩
  have heq := congrArg Finset.card (Subset.antisymm (image_card_subset_range_succ M) hsup)
  rwa [card_image_card_of_isChain hch, card_range] at heq

/-- Complementation invariance of maximal Boolean chains: $M^{\mathrm{c}}$ is a maximal Boolean
chain if and only if $M$ is a maximal Boolean chain. -/
theorem isMaximalBooleanChain_compls {n : ℕ} {M : Finset (Finset (Fin n))} :
    IsMaximalBooleanChain Mᶜˢ ↔ IsMaximalBooleanChain M := by
  have himp : ∀ N : Finset (Finset (Fin n)),
      IsMaximalBooleanChain N → IsMaximalBooleanChain Nᶜˢ := by
    intro N hN
    obtain ⟨hcard, hch⟩ := isMaximalBooleanChain_iff.mp hN
    rw [isMaximalBooleanChain_iff, card_compls]
    refine ⟨hcard, fun A hA B hB hne ↦ ?_⟩
    rw [mem_coe, mem_compls] at hA hB
    have hne_c : Aᶜ ≠ Bᶜ := fun hEq ↦ hne (compl_injective hEq)
    exact (hch hA hB hne_c).symm.imp (fun h ↦ compl_le_compl_iff_le.mp h)
      (fun h ↦ compl_le_compl_iff_le.mp h)
  exact ⟨fun h ↦ compls_compls M ▸ himp Mᶜˢ h, himp M⟩

/-- The finite set of all maximal subset chains in $\mathcal{P}(\mathrm{Fin}\,n)$. -/
def maximalBooleanChains (n : ℕ) : Finset (Finset (Finset (Fin n))) :=
  Finset.univ.filter IsMaximalBooleanChain

/-- Definitional unfolding of `maximalBooleanChains`. -/
theorem maximalBooleanChains_def (n : ℕ) :
    maximalBooleanChains n = Finset.univ.filter IsMaximalBooleanChain := by
  rfl

/-- Membership characterization for `maximalBooleanChains`. -/
@[simp, grind =]
theorem mem_maximalBooleanChains {n : ℕ} {M : Finset (Finset (Fin n))} :
    M ∈ maximalBooleanChains n ↔ IsMaximalBooleanChain M := by
  rw [maximalBooleanChains_def, mem_filter, and_iff_right (mem_univ M)]

private lemma maximalBooleanChains_eq_maximalChainFinsetsIcc (n : ℕ) :
    maximalBooleanChains n =
      PosetChain.maximalChainFinsetsIcc (∅ : Finset (Fin n)) Finset.univ := by
  ext M
  rw [mem_maximalBooleanChains, isMaximalBooleanChain_iff,
    mem_maximalChainFinsetsIcc_finset_iff (empty_subset univ), sdiff_empty, card_univ,
    Fintype.card_fin]
  exact ⟨fun ⟨hc, hch⟩ ↦ ⟨fun X _ ↦ mem_Icc.mpr ⟨empty_subset X, subset_univ X⟩, hc, hch⟩,
    fun ⟨_, hc, hch⟩ ↦ ⟨hc, hch⟩⟩

/-- There are exactly $n!$ maximal chains in $\mathcal{P}(\mathrm{Fin}\,n)$. -/
@[simp]
theorem card_maximalBooleanChains (n : ℕ) : #(maximalBooleanChains n) = n.factorial := by
  rw [maximalBooleanChains_eq_maximalChainFinsetsIcc,
    PosetChain.card_maximalChainFinsetsIcc_finset_univ, Fintype.card_fin]

private lemma union_mem_maximalChainFinsetsIcc_of_split {α : Type*} [DecidableEq α]
    {A B D : Finset α} (hAB : A ⊆ B) (hBD : B ⊆ D) {C₁ C₂ : Finset (Finset α)}
    (hC₁ : C₁ ∈ PosetChain.maximalChainFinsetsIcc A B)
    (hC₂ : C₂ ∈ PosetChain.maximalChainFinsetsIcc B D) :
    C₁ ∪ C₂ ∈ PosetChain.maximalChainFinsetsIcc A D ∧ B ∈ C₁ ∪ C₂ ∧
      (C₁ ∪ C₂).filter (· ⊆ B) = C₁ ∧ (C₁ ∪ C₂).filter (B ⊆ ·) = C₂ := by
  have hBM₁ : B ∈ C₁ :=
    (PosetChain.mem_strictChainFinsetsIcc.mp (PosetChain.mem_maximalChainFinsetsIcc.mp hC₁).1).2.2.2
  have hBM₂ : B ∈ C₂ :=
    (PosetChain.mem_strictChainFinsetsIcc.mp (PosetChain.mem_maximalChainFinsetsIcc.mp hC₂).1).2.2.1
  obtain ⟨hsub₁, hcard₁, hch₁⟩ := (mem_maximalChainFinsetsIcc_finset_iff hAB).mp hC₁
  obtain ⟨hsub₂, hcard₂, hch₂⟩ := (mem_maximalChainFinsetsIcc_finset_iff hBD).mp hC₂
  have hinter : C₁ ∩ C₂ = {B} := Subset.antisymm
    (fun _ hX ↦ mem_singleton.mpr (Subset.antisymm
      (mem_Icc.mp (hsub₁ (mem_inter.mp hX).1)).2 (mem_Icc.mp (hsub₂ (mem_inter.mp hX).2)).1))
    (singleton_subset_iff.mpr (mem_inter.mpr ⟨hBM₁, hBM₂⟩))
  have hsub : C₁ ∪ C₂ ⊆ Icc A D := union_subset
    (hsub₁.trans (Icc_subset_Icc_right hBD)) (hsub₂.trans (Icc_subset_Icc_left hAB))
  have hcard : #(C₁ ∪ C₂) = #(D \ A) + 1 := by
    have hu := card_union_add_card_inter C₁ C₂
    rw [hinter, card_singleton, hcard₁, hcard₂, card_sdiff_of_subset hAB,
      card_sdiff_of_subset hBD] at hu
    rw [card_sdiff_of_subset (hAB.trans hBD)]
    have := card_le_card hAB; have := card_le_card hBD; omega
  have hch : IsChain (· ⊆ ·) ((C₁ ∪ C₂ : Finset (Finset α)) : Set (Finset α)) := by
    intro X hX Y hY hne
    rcases mem_union.mp (mem_coe.mp hX) with hX₁ | hX₂ <;>
      rcases mem_union.mp (mem_coe.mp hY) with hY₁ | hY₂
    · exact hch₁ hX₁ hY₁ hne
    · exact Or.inl ((mem_Icc.mp (hsub₁ hX₁)).2.trans (mem_Icc.mp (hsub₂ hY₂)).1)
    · exact Or.inr ((mem_Icc.mp (hsub₁ hY₁)).2.trans (mem_Icc.mp (hsub₂ hX₂)).1)
    · exact hch₂ hX₂ hY₂ hne
  have hfilt₁ : (C₁ ∪ C₂).filter (· ⊆ B) = C₁ := by
    ext X; simp only [mem_filter, mem_union]
    exact ⟨fun ⟨hX, hXB⟩ ↦ hX.elim id fun hX₂ ↦
        Subset.antisymm hXB (mem_Icc.mp (hsub₂ hX₂)).1 ▸ hBM₁,
      fun hX₁ ↦ ⟨Or.inl hX₁, (mem_Icc.mp (hsub₁ hX₁)).2⟩⟩
  have hfilt₂ : (C₁ ∪ C₂).filter (B ⊆ ·) = C₂ := by
    ext X; simp only [mem_filter, mem_union]
    exact ⟨fun ⟨hX, hBX⟩ ↦ hX.elim (fun hX₁ ↦
        Subset.antisymm (mem_Icc.mp (hsub₁ hX₁)).2 hBX ▸ hBM₂) id,
      fun hX₂ ↦ ⟨Or.inr hX₂, (mem_Icc.mp (hsub₂ hX₂)).1⟩⟩
  exact ⟨(mem_maximalChainFinsetsIcc_finset_iff (hAB.trans hBD)).mpr ⟨hsub, hcard, hch⟩,
    mem_union_left _ hBM₁, hfilt₁, hfilt₂⟩

private lemma split_of_mem_maximalChainFinsetsIcc {α : Type*} [DecidableEq α]
    {A B D : Finset α} (hAB : A ⊆ B) (hBD : B ⊆ D) {C : Finset (Finset α)}
    (hC : C ∈ PosetChain.maximalChainFinsetsIcc A D) (hBC : B ∈ C) :
    C.filter (· ⊆ B) ∈ PosetChain.maximalChainFinsetsIcc A B ∧
      C.filter (B ⊆ ·) ∈ PosetChain.maximalChainFinsetsIcc B D ∧
      C.filter (· ⊆ B) ∪ C.filter (B ⊆ ·) = C := by
  obtain ⟨hsub, hcard, hch⟩ := (mem_maximalChainFinsetsIcc_finset_iff (hAB.trans hBD)).mp hC
  let C₁ := C.filter (· ⊆ B); let C₂ := C.filter (B ⊆ ·)
  have hC₁_sub : C₁ ⊆ Icc A B := fun _ hX ↦
    mem_Icc.mpr ⟨(mem_Icc.mp (hsub (mem_filter.mp hX).1)).1, (mem_filter.mp hX).2⟩
  have hC₂_sub : C₂ ⊆ Icc B D := fun _ hX ↦
    mem_Icc.mpr ⟨(mem_filter.mp hX).2, (mem_Icc.mp (hsub (mem_filter.mp hX).1)).2⟩
  have hC₁_ch : IsChain (· ⊆ ·) (C₁ : Set (Finset α)) :=
    hch.mono (coe_subset.mpr (filter_subset _ _))
  have hC₂_ch : IsChain (· ⊆ ·) (C₂ : Set (Finset α)) :=
    hch.mono (coe_subset.mpr (filter_subset _ _))
  have hunion : C₁ ∪ C₂ = C := Subset.antisymm
    (union_subset (filter_subset _ _) (filter_subset _ _)) fun X hX ↦
      if hXB : X = B then mem_union_left _ (mem_filter.mpr ⟨hX, hXB.le⟩)
      else (hch hX hBC hXB).elim (fun h ↦ mem_union_left _ (mem_filter.mpr ⟨hX, h⟩))
        (fun h ↦ mem_union_right _ (mem_filter.mpr ⟨hX, h⟩))
  have hinter : C₁ ∩ C₂ = {B} := by
    ext X; simp only [C₁, C₂, mem_inter, mem_filter, mem_singleton]
    exact ⟨fun ⟨⟨_, hXB⟩, ⟨_, hBX⟩⟩ ↦ Subset.antisymm hXB hBX,
      fun hEq ↦ by subst hEq; exact ⟨⟨hBC, Subset.rfl⟩, ⟨hBC, Subset.rfl⟩⟩⟩
  have hle₁ := card_le_of_subset_Icc_of_isChain hAB hC₁_sub hC₁_ch
  have hle₂ := card_le_of_subset_Icc_of_isChain hBD hC₂_sub hC₂_ch
  have hu := card_union_add_card_inter C₁ C₂
  rw [hunion, hinter, card_singleton, hcard, card_sdiff_of_subset (hAB.trans hBD)] at hu
  rw [card_sdiff_of_subset hAB] at hle₁; rw [card_sdiff_of_subset hBD] at hle₂
  have hcAB : #A ≤ #B := card_le_card hAB
  have hcBD : #B ≤ #D := card_le_card hBD
  dsimp only [C₁, C₂] at hu hle₁ hle₂
  exact ⟨(mem_maximalChainFinsetsIcc_finset_iff hAB).mpr
      ⟨hC₁_sub, by rw [card_sdiff_of_subset hAB]; omega, hC₁_ch⟩,
    (mem_maximalChainFinsetsIcc_finset_iff hBD).mpr
      ⟨hC₂_sub, by rw [card_sdiff_of_subset hBD]; omega, hC₂_ch⟩, hunion⟩

private lemma card_maximalChainFinsetsIcc_filter_mem {α : Type*} [DecidableEq α]
    {A B D : Finset α} (hAB : A ⊆ B) (hBD : B ⊆ D) :
    #((PosetChain.maximalChainFinsetsIcc A D).filter (B ∈ ·)) =
      (#(B \ A)).factorial * (#(D \ B)).factorial := by
  rw [← PosetChain.card_maximalChainFinsetsIcc_finset hAB,
    ← PosetChain.card_maximalChainFinsetsIcc_finset hBD, ← card_product]
  refine card_bij' (fun C _ ↦ (C.filter (· ⊆ B), C.filter (B ⊆ ·)))
    (fun P _ ↦ P.1 ∪ P.2) ?_ ?_ ?_ ?_
  · intro C hC; obtain ⟨hC_mem, hBC⟩ := mem_filter.mp hC
    have h := split_of_mem_maximalChainFinsetsIcc hAB hBD hC_mem hBC
    exact mem_product.mpr ⟨h.1, h.2.1⟩
  · intro P hP; obtain ⟨h₁, h₂⟩ := mem_product.mp hP
    have h := union_mem_maximalChainFinsetsIcc_of_split hAB hBD h₁ h₂
    exact mem_filter.mpr ⟨h.1, h.2.1⟩
  · intro C hC; obtain ⟨hC_mem, hBC⟩ := mem_filter.mp hC
    exact (split_of_mem_maximalChainFinsetsIcc hAB hBD hC_mem hBC).2.2
  · intro P hP; obtain ⟨h₁, h₂⟩ := mem_product.mp hP
    obtain ⟨_, _, hf₁, hf₂⟩ := union_mem_maximalChainFinsetsIcc_of_split hAB hBD h₁ h₂
    exact Prod.ext hf₁ hf₂

/-- The number of maximal Boolean chains in $\mathcal{P}(\mathrm{Fin}\,n)$ containing a fixed set
$F \subseteq \mathrm{Fin}\,n$ equals $|F|! (n - |F|)!$. -/
theorem card_maximalBooleanChains_containing {n : ℕ} (F : Finset (Fin n)) :
    #((maximalBooleanChains n).filter (F ∈ ·)) = (#F).factorial * (n - #F).factorial := by
  rw [maximalBooleanChains_eq_maximalChainFinsetsIcc,
    card_maximalChainFinsetsIcc_filter_mem (empty_subset F) (subset_univ F),
    sdiff_empty, card_sdiff_of_subset (subset_univ F), card_univ, Fintype.card_fin]

/-- Symmetry identity for maximal Boolean chains through $F$: multiplying the count of maximal
chains containing $F$ by $\binom{n}{|F|}$ yields $n!$. -/
theorem card_maximalBooleanChains_containing_mul_choose {n : ℕ} (F : Finset (Fin n)) :
    #((maximalBooleanChains n).filter (F ∈ ·)) * n.choose #F = n.factorial := by
  have hle : #F ≤ n := by simpa using F.card_le_univ
  rw [card_maximalBooleanChains_containing, mul_comm, ← mul_assoc]
  exact Nat.choose_mul_factorial_mul_factorial hle

end MaximalBooleanChains

/-! ### 2. $k$-marked chains and complementation involution -/

section MarkedChains

/-- A $k$-marked chain in $\mathcal{P}(\mathrm{Fin}\,n)$ is a pair $L = (M, \mu)$ where $M$ is a
maximal Boolean chain, each marker $\mu(i)$ belongs to $M$, and $\mu$ is strictly antitone. -/
def IsMarkedChain (n k : ℕ) (L : Finset (Finset (Fin n)) × (Fin k → Finset (Fin n))) : Prop :=
  IsMaximalBooleanChain L.1 ∧ (∀ i : Fin k, L.2 i ∈ L.1) ∧ StrictAnti L.2

/-- Definitional unfolding of `IsMarkedChain`. -/
theorem isMarkedChain_def (n k : ℕ) (L : Finset (Finset (Fin n)) × (Fin k → Finset (Fin n))) :
    IsMarkedChain n k L =
      (IsMaximalBooleanChain L.1 ∧ (∀ i : Fin k, L.2 i ∈ L.1) ∧ StrictAnti L.2) := by
  rfl

/-- Characterization of `IsMarkedChain`. -/
@[grind =]
theorem isMarkedChain_iff {n k : ℕ} {L : Finset (Finset (Fin n)) × (Fin k → Finset (Fin n))} :
    IsMarkedChain n k L ↔
      IsMaximalBooleanChain L.1 ∧ (∀ i : Fin k, L.2 i ∈ L.1) ∧ StrictAnti L.2 := by
  exact Iff.rfl

/-- A $k$-marked chain $L = (M, \mu)$ has markers in $\mathcal{F}$ if `IsMarkedChain n k L` holds
and $\mu(i) \in \mathcal{F}$ for every $i \in \mathrm{Fin}\,k$. -/
def IsMarkedChainIn {n : ℕ} (k : ℕ) (ℱ : Finset (Finset (Fin n)))
    (L : Finset (Finset (Fin n)) × (Fin k → Finset (Fin n))) : Prop :=
  IsMarkedChain n k L ∧ ∀ i : Fin k, L.2 i ∈ ℱ

/-- Definitional unfolding of `IsMarkedChainIn`. -/
theorem isMarkedChainIn_def {n : ℕ} (k : ℕ) (ℱ : Finset (Finset (Fin n)))
    (L : Finset (Finset (Fin n)) × (Fin k → Finset (Fin n))) :
    IsMarkedChainIn k ℱ L = (IsMarkedChain n k L ∧ ∀ i : Fin k, L.2 i ∈ ℱ) := by
  rfl

/-- Characterization of `IsMarkedChainIn`. -/
@[grind =]
theorem isMarkedChainIn_iff {n k : ℕ} {ℱ : Finset (Finset (Fin n))}
    {L : Finset (Finset (Fin n)) × (Fin k → Finset (Fin n))} :
    IsMarkedChainIn k ℱ L ↔ IsMarkedChain n k L ∧ ∀ i : Fin k, L.2 i ∈ ℱ := by
  exact Iff.rfl

/-- The finite collection of all $k$-marked chains in $\mathcal{P}(\mathrm{Fin}\,n)$ whose markers
belong to $\mathcal{F}$. -/
noncomputable def markedChainsIn {n : ℕ} (k : ℕ) (ℱ : Finset (Finset (Fin n))) :
    Finset (Finset (Finset (Fin n)) × (Fin k → Finset (Fin n))) :=
  let _ := Classical.decPred (IsMarkedChainIn k ℱ)
  Finset.univ.filter (IsMarkedChainIn k ℱ)

/-- Definitional unfolding of `markedChainsIn`. -/
theorem markedChainsIn_def {n : ℕ} (k : ℕ) (ℱ : Finset (Finset (Fin n))) :
    markedChainsIn k ℱ =
      let _ := Classical.decPred (IsMarkedChainIn k ℱ)
      Finset.univ.filter (IsMarkedChainIn k ℱ) := by
  rfl

/-- Membership characterization for `markedChainsIn`. -/
@[simp, grind =]
theorem mem_markedChainsIn {n k : ℕ} {ℱ : Finset (Finset (Fin n))}
    {L : Finset (Finset (Fin n)) × (Fin k → Finset (Fin n))} :
    L ∈ markedChainsIn k ℱ ↔ IsMarkedChainIn k ℱ L := by simp [markedChainsIn]

/-- The dual $k$-marked chain obtained by complementing every set in $L.1$ and reversing and
complementing the marker tuple $L.2$. -/
def dualMarkedChain {n k : ℕ} (L : Finset (Finset (Fin n)) × (Fin k → Finset (Fin n))) :
    Finset (Finset (Fin n)) × (Fin k → Finset (Fin n)) :=
  (L.1ᶜˢ, fun i ↦ (L.2 i.rev)ᶜ)

/-- Definitional unfolding of `dualMarkedChain`. -/
theorem dualMarkedChain_def {n k : ℕ} (L : Finset (Finset (Fin n)) × (Fin k → Finset (Fin n))) :
    dualMarkedChain L = (L.1ᶜˢ, fun i ↦ (L.2 i.rev)ᶜ) := by
  rfl

@[simp, grind =]
theorem dualMarkedChain_fst {n k : ℕ} (L : Finset (Finset (Fin n)) × (Fin k → Finset (Fin n))) :
    (dualMarkedChain L).1 = L.1ᶜˢ := by
  rfl

@[simp, grind =]
theorem dualMarkedChain_snd_apply {n k : ℕ}
    (L : Finset (Finset (Fin n)) × (Fin k → Finset (Fin n))) (i : Fin k) :
    (dualMarkedChain L).2 i = (L.2 i.rev)ᶜ := by
  rfl

/-- Applying `dualMarkedChain` twice returns the original $k$-marked chain. -/
@[simp]
theorem dualMarkedChain_dualMarkedChain {n k : ℕ}
    (L : Finset (Finset (Fin n)) × (Fin k → Finset (Fin n))) :
    dualMarkedChain (dualMarkedChain L) = L := by
  ext1; · exact compls_compls L.1
  · ext i; simp

/-- `dualMarkedChain` is an involution on pairs `(M, μ)`. -/
theorem involutive_dualMarkedChain {n k : ℕ} : Function.Involutive (@dualMarkedChain n k) :=
  dualMarkedChain_dualMarkedChain

/-- Complementation duality preserves `IsMarkedChain`. -/
theorem isMarkedChain_dualMarkedChain {n k : ℕ}
    {L : Finset (Finset (Fin n)) × (Fin k → Finset (Fin n))} :
    IsMarkedChain n k (dualMarkedChain L) ↔ IsMarkedChain n k L := by
  have himp : ∀ L' : Finset (Finset (Fin n)) × (Fin k → Finset (Fin n)),
      IsMarkedChain n k L' → IsMarkedChain n k (dualMarkedChain L') := by
    rintro L' ⟨hM, hmem, hanti⟩
    refine ⟨isMaximalBooleanChain_compls.mpr hM,
      fun i ↦ compl_mem_compls (hmem i.rev), fun i j hij ↦ ?_⟩
    have hlt := hanti (Fin.rev_lt_rev.mpr hij)
    exact lt_of_le_of_ne (compl_le_compl hlt.le) (compl_injective.ne hlt.ne')
  exact ⟨fun h ↦ dualMarkedChain_dualMarkedChain L ▸ himp _ h, himp L⟩

/-- Complementation duality for $k$-marked chains in $\mathcal{F}$: `dualMarkedChain L` is a
$k$-marked chain in $\mathcal{F}^{\mathrm{c}}$ if and only if $L$ is a $k$-marked chain in
$\mathcal{F}$. -/
theorem isMarkedChainIn_compls_dualMarkedChain {n k : ℕ} {ℱ : Finset (Finset (Fin n))}
    {L : Finset (Finset (Fin n)) × (Fin k → Finset (Fin n))} :
    IsMarkedChainIn k (ℱᶜˢ) (dualMarkedChain L) ↔ IsMarkedChainIn k ℱ L := by
  refine ⟨fun ⟨hmc, hmem⟩ ↦ ⟨isMarkedChain_dualMarkedChain.mp hmc, fun i ↦ ?_⟩,
    fun ⟨hmc, hmem⟩ ↦ ⟨isMarkedChain_dualMarkedChain.mpr hmc,
      fun i ↦ compl_mem_compls (hmem i.rev)⟩⟩
  have hi := hmem i.rev
  rwa [dualMarkedChain_snd_apply, Fin.rev_rev, mem_compls, compl_compl] at hi

/-- Imaging `markedChainsIn k ℱ` under `dualMarkedChain` yields
`markedChainsIn k (ℱᶜˢ)`. -/
@[simp]
theorem image_dualMarkedChain_markedChainsIn {n : ℕ} (k : ℕ) (ℱ : Finset (Finset (Fin n))) :
    (markedChainsIn k ℱ).image dualMarkedChain = markedChainsIn k (ℱᶜˢ) := by
  ext L; simp only [mem_image, mem_markedChainsIn]
  refine ⟨fun ⟨L', hL', hEq⟩ ↦ hEq ▸ isMarkedChainIn_compls_dualMarkedChain.mpr hL',
    fun hL ↦ ⟨dualMarkedChain L, ?_, dualMarkedChain_dualMarkedChain L⟩⟩
  rwa [← isMarkedChainIn_compls_dualMarkedChain, dualMarkedChain_dualMarkedChain]

/-- Elementwise complementation preserves the number of $k$-marked chains with markers in
$\mathcal{F}$. -/
@[simp]
theorem card_markedChainsIn_compls {n : ℕ} (k : ℕ) (ℱ : Finset (Finset (Fin n))) :
    #(markedChainsIn k (ℱᶜˢ)) = #(markedChainsIn k ℱ) := by
  rw [← image_dualMarkedChain_markedChainsIn,
    card_image_of_injective _ involutive_dualMarkedChain.injective]

end MarkedChains

/-! ### 3. Decreasing chain ranks and supersaturated $k$-marked chain bound -/

section DecreasingChainRank

/-- Decreasing rank `#(C.filter (A ⊂ ·))` of a set $A$ inside a finite family $C$: when $C$ is a
subset chain, this counts the elements of $C$ strictly containing $A$. -/
private def decRank {α : Type*} [DecidableEq α] (C : Finset (Finset α)) (A : Finset α) : ℕ :=
  #(C.filter (A ⊂ ·))

private lemma decRank_lt_card {α : Type*} [DecidableEq α] {C : Finset (Finset α)} {A : Finset α}
    (hA : A ∈ C) : decRank C A < #C := by
  have hsub : C.filter (A ⊂ ·) ⊆ C.erase A := fun X hX ↦
    mem_erase.mpr ⟨(mem_filter.mp hX).2.ne', (mem_filter.mp hX).1⟩
  exact (card_le_card hsub).trans_lt (card_erase_lt_of_mem hA)

private lemma decRank_lt_decRank_of_ssubset {α : Type*} [DecidableEq α] {C : Finset (Finset α)}
    {A B : Finset α} (hA : A ∈ C) (hBA : B ⊂ A) : decRank C A < decRank C B := by
  have hsub : insert A (C.filter (A ⊂ ·)) ⊆ C.filter (B ⊂ ·) := insert_subset_iff.mpr
    ⟨mem_filter.mpr ⟨hA, hBA⟩, fun _ hX ↦
      mem_filter.mpr ⟨(mem_filter.mp hX).1, hBA.trans (mem_filter.mp hX).2⟩⟩
  have hnot : A ∉ C.filter (A ⊂ ·) := fun h ↦ (mem_filter.mp h).2.false
  have hle := card_le_card hsub; rw [card_insert_of_notMem hnot] at hle
  exact Nat.lt_of_succ_le hle

private lemma injOn_decRank_of_isChain {α : Type*} [DecidableEq α] {C : Finset (Finset α)}
    (hc : IsChain (· ⊆ ·) (C : Set (Finset α))) : Set.InjOn (decRank C) (C : Set (Finset α)) := by
  intro A hA B hB heq; by_contra hne
  rcases hc hA hB hne with hAB | hBA
  · exact (decRank_lt_decRank_of_ssubset hB (lt_of_le_of_ne hAB hne)).ne heq.symm
  · exact (decRank_lt_decRank_of_ssubset hA (lt_of_le_of_ne hBA (Ne.symm hne))).ne heq

private lemma image_decRank_eq_range_of_isChain {α : Type*} [DecidableEq α] {C : Finset (Finset α)}
    (hc : IsChain (· ⊆ ·) (C : Set (Finset α))) : C.image (decRank C) = range #C :=
  eq_of_subset_of_card_le
    (fun _ hr ↦ by obtain ⟨A, hA, rfl⟩ := mem_image.mp hr; exact mem_range.mpr (decRank_lt_card hA))
    (by rw [card_image_of_injOn (injOn_decRank_of_isChain hc), card_range])

private lemma exists_mem_decRank_eq {α : Type*} [DecidableEq α] {C : Finset (Finset α)}
    (hc : IsChain (· ⊆ ·) (C : Set (Finset α))) {r : ℕ} (hr : r < #C) :
    ∃ A ∈ C, decRank C A = r :=
  mem_image.mp (image_decRank_eq_range_of_isChain hc ▸ mem_range.mpr hr)

/-- Canonical selector returning the unique element of a subset chain $C$ at decreasing rank $r$. -/
private def elemAtDecRank {α : Type*} [DecidableEq α] (C : Finset (Finset α)) (r : ℕ) : Finset α :=
  (C.filter fun A ↦ decRank C A = r).sup id

private lemma elemAtDecRank_eq_of_decRank {α : Type*} [DecidableEq α] {C : Finset (Finset α)}
    (hc : IsChain (· ⊆ ·) (C : Set (Finset α))) {A : Finset α} (hA : A ∈ C) {r : ℕ}
    (hr : decRank C A = r) : elemAtDecRank C r = A := by
  have hfilt : C.filter (fun B ↦ decRank C B = r) = {A} := by
    ext B; simp only [mem_filter, mem_singleton]
    exact ⟨fun ⟨hBC, hBr⟩ ↦ injOn_decRank_of_isChain hc hBC hA (hBr.trans hr.symm),
      fun hEq ↦ hEq ▸ ⟨hA, hr⟩⟩
  rw [elemAtDecRank, hfilt, sup_singleton, id_eq]

private lemma elemAtDecRank_spec {α : Type*} [DecidableEq α] {C : Finset (Finset α)}
    (hc : IsChain (· ⊆ ·) (C : Set (Finset α))) {r : ℕ} (hr : r < #C) :
    elemAtDecRank C r ∈ C ∧ decRank C (elemAtDecRank C r) = r := by
  obtain ⟨A, hA, hAr⟩ := exists_mem_decRank_eq hc hr
  rw [elemAtDecRank_eq_of_decRank hc hA hAr]; exact ⟨hA, hAr⟩

private lemma elemAtDecRank_ssubset_of_lt {α : Type*} [DecidableEq α] {C : Finset (Finset α)}
    (hc : IsChain (· ⊆ ·) (C : Set (Finset α))) {r₁ r₂ : ℕ} (h12 : r₁ < r₂) (hr₂ : r₂ < #C) :
    elemAtDecRank C r₂ ⊂ elemAtDecRank C r₁ := by
  obtain ⟨h₁C, hrk₁⟩ := elemAtDecRank_spec hc (h12.trans hr₂)
  obtain ⟨h₂C, hrk₂⟩ := elemAtDecRank_spec hc hr₂
  have hne : elemAtDecRank C r₂ ≠ elemAtDecRank C r₁ := fun hEq ↦
    h12.ne' (hrk₂.symm.trans (congrArg (decRank C) hEq |>.trans hrk₁))
  rcases hc h₂C h₁C hne with hsub | hsup
  · exact lt_of_le_of_ne hsub hne
  · have hlt := decRank_lt_decRank_of_ssubset h₂C (lt_of_le_of_ne hsup hne.symm); omega

private lemma strictMono_eq_of_image_eq {k : ℕ} {β : Type*} [LinearOrder β]
    {f g : Fin k → β} (hf : StrictMono f) (hg : StrictMono g)
    (himg : Finset.univ.image f = Finset.univ.image g) : f = g := by
  let S : Finset β := Finset.univ.image f
  have hcard : #S = k := by rw [card_image_of_injective _ hf.injective, card_univ, Fintype.card_fin]
  have hf_eq := Finset.orderEmbOfFin_unique hcard (fun i ↦ mem_image_of_mem f (mem_univ i)) hf
  have hg_eq := Finset.orderEmbOfFin_unique hcard
    (fun i ↦ by dsimp [S]; rw [himg]; exact mem_image_of_mem g (mem_univ i)) hg
  exact hf_eq.trans hg_eq.symm

private lemma strictAnti_eq_of_image_eq_of_isChain {α : Type*} [DecidableEq α] {k : ℕ}
    {C : Finset (Finset α)} (hc : IsChain (· ⊆ ·) (C : Set (Finset α)))
    {μ₁ μ₂ : Fin k → Finset α} (hμ₁_mem : ∀ i, μ₁ i ∈ C) (hμ₂_mem : ∀ i, μ₂ i ∈ C)
    (hμ₁ : StrictAnti μ₁) (hμ₂ : StrictAnti μ₂)
    (himg : Finset.univ.image μ₁ = Finset.univ.image μ₂) : μ₁ = μ₂ := by
  have hrk : decRank C ∘ μ₁ = decRank C ∘ μ₂ := strictMono_eq_of_image_eq
    (fun _ _ hij ↦ decRank_lt_decRank_of_ssubset (hμ₁_mem _) (hμ₁ hij))
    (fun _ _ hij ↦ decRank_lt_decRank_of_ssubset (hμ₂_mem _) (hμ₂ hij))
    (by rw [← image_image, himg, image_image])
  exact funext fun i ↦ injOn_decRank_of_isChain hc (hμ₁_mem i) (hμ₂_mem i) (congrFun hrk i)

private lemma card_strictAnti_tuples_in_chain {n k : ℕ} {C : Finset (Finset (Fin n))}
    (hc : IsChain (· ⊆ ·) (C : Set (Finset (Fin n)))) :
    #((Finset.univ : Finset (Fin k → Finset (Fin n))).filter
        fun μ ↦ (∀ i : Fin k, μ i ∈ C) ∧ StrictAnti μ) = (#C).choose k := by
  classical
  rw [← card_powersetCard k C]
  refine card_bij' (fun μ _ ↦ Finset.univ.image μ) (fun S _ i ↦ elemAtDecRank S i) ?_ ?_ ?_ ?_
  · intro μ hμ; obtain ⟨_, hmem, hanti⟩ := mem_filter.mp hμ
    exact mem_powersetCard.mpr ⟨fun _ hX ↦ by obtain ⟨i, _, rfl⟩ := mem_image.mp hX; exact hmem i,
      by rw [card_image_of_injective _ hanti.injective, card_univ, Fintype.card_fin]⟩
  · intro S hS; obtain ⟨hSC, hSk⟩ := mem_powersetCard.mp hS
    have hcS : IsChain (· ⊆ ·) (S : Set (Finset (Fin n))) := hc.mono (coe_subset.mpr hSC)
    exact mem_filter.mpr ⟨mem_univ _, ⟨fun i ↦ hSC (elemAtDecRank_spec hcS (hSk ▸ i.isLt)).1,
      fun _ j hij ↦ elemAtDecRank_ssubset_of_lt hcS hij (hSk ▸ j.isLt)⟩⟩
  · intro μ hμ; obtain ⟨_, hmem, hanti⟩ := mem_filter.mp hμ
    let S := Finset.univ.image μ
    have hSk : #S = k := by
      rw [card_image_of_injective _ hanti.injective, card_univ, Fintype.card_fin]
    have hSC : S ⊆ C := fun _ hX ↦ by obtain ⟨i, _, rfl⟩ := mem_image.mp hX; exact hmem i
    have hcS : IsChain (· ⊆ ·) (S : Set (Finset (Fin n))) := hc.mono (coe_subset.mpr hSC)
    let ν : Fin k → Finset (Fin n) := fun i ↦ elemAtDecRank S i
    have hν_mem : ∀ i : Fin k, ν i ∈ S := fun i ↦
      (elemAtDecRank_spec hcS (by omega : (i : ℕ) < #S)).1
    have hν_anti : StrictAnti ν := fun _ j hij ↦
      elemAtDecRank_ssubset_of_lt hcS hij (by omega : (j : ℕ) < #S)
    have hν_img : Finset.univ.image ν = S := eq_of_subset_of_card_le
      (fun _ hX ↦ by obtain ⟨i, _, rfl⟩ := mem_image.mp hX; exact hν_mem i)
      (by rw [card_image_of_injective _ hν_anti.injective, card_univ, Fintype.card_fin, hSk])
    exact strictAnti_eq_of_image_eq_of_isChain hc (fun i ↦ hSC (hν_mem i)) hmem hν_anti hanti hν_img
  · intro S hS; obtain ⟨hSC, hSk⟩ := mem_powersetCard.mp hS
    have hcS : IsChain (· ⊆ ·) (S : Set (Finset (Fin n))) := hc.mono (coe_subset.mpr hSC)
    refine Subset.antisymm (fun _ hX ↦ ?_) (fun X hX ↦ ?_)
    · obtain ⟨i, _, rfl⟩ := mem_image.mp hX; exact (elemAtDecRank_spec hcS (hSk ▸ i.isLt)).1
    · exact mem_image.mpr ⟨⟨decRank S X, hSk ▸ decRank_lt_card hX⟩, mem_univ _,
        elemAtDecRank_eq_of_decRank hcS hX rfl⟩

/-- Exact fiber decomposition of `markedChainsIn`: the number of $k$-marked chains with
markers in $\mathcal{F}$ equals $\sum_{M \in \mathrm{maximalBooleanChains}\,n}
\binom{|M \cap \mathcal{F}|}{k}$. -/
theorem card_markedChainsIn_eq_sum_choose {n : ℕ} (k : ℕ) (ℱ : Finset (Finset (Fin n))) :
    #(markedChainsIn k ℱ) = ∑ M ∈ maximalBooleanChains n, (#(M ∩ ℱ)).choose k := by
  classical
  have hpart : markedChainsIn k ℱ = (maximalBooleanChains n).biUnion (fun M ↦
      ((Finset.univ : Finset (Fin k → Finset (Fin n))).filter
        fun μ ↦ (∀ i : Fin k, μ i ∈ M ∩ ℱ) ∧ StrictAnti μ).image (fun μ ↦ (M, μ))) := by
    ext ⟨M, μ⟩; simp only [mem_markedChainsIn, isMarkedChainIn_iff, isMarkedChain_iff, mem_biUnion,
      mem_maximalBooleanChains, mem_image, mem_filter, mem_univ, true_and, mem_inter, Prod.mk.injEq]
    exact ⟨fun ⟨⟨hM, hμM, hanti⟩, hμℱ⟩ ↦ ⟨M, hM, μ, ⟨fun i ↦ ⟨hμM i, hμℱ i⟩, hanti⟩, rfl, rfl⟩,
      fun ⟨M', hM', μ', ⟨hμ', hanti⟩, h1, h2⟩ ↦
        h1 ▸ h2 ▸ ⟨⟨hM', fun i ↦ (hμ' i).1, hanti⟩, fun i ↦ (hμ' i).2⟩⟩
  have hdisj : ((maximalBooleanChains n : Finset _) : Set _).PairwiseDisjoint (fun M ↦
      ((Finset.univ : Finset (Fin k → Finset (Fin n))).filter
        fun μ ↦ (∀ i : Fin k, μ i ∈ M ∩ ℱ) ∧ StrictAnti μ).image (fun μ ↦ (M, μ))) := by
    intro M₁ _ M₂ _ hne; rw [Function.onFun, disjoint_left]; intro _ hL₁ hL₂
    obtain ⟨_, _, rfl⟩ := mem_image.mp hL₁; obtain ⟨_, _, hEq⟩ := mem_image.mp hL₂
    exact hne (congrArg Prod.fst hEq).symm
  rw [hpart, card_biUnion hdisj]
  refine sum_congr rfl fun M hM ↦ ?_
  rw [card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2)]
  exact card_strictAnti_tuples_in_chain
    ((mem_maximalBooleanChains.mp hM).isChain.mono (coe_subset.mpr inter_subset_left))

private lemma sum_card_inter_maximalBooleanChains {n : ℕ} (ℱ : Finset (Finset (Fin n))) :
    ∑ M ∈ maximalBooleanChains n, #(M ∩ ℱ) = ∑ F ∈ ℱ, (#F).factorial * (n - #F).factorial := by
  calc ∑ M ∈ maximalBooleanChains n, #(M ∩ ℱ)
      = ∑ M ∈ maximalBooleanChains n, ∑ F ∈ ℱ, if F ∈ M then 1 else 0 :=
        sum_congr rfl fun M _ ↦ by rw [← card_filter, inter_comm]; congr 1
    _ = ∑ F ∈ ℱ, ∑ M ∈ maximalBooleanChains n, if F ∈ M then 1 else 0 := sum_comm
    _ = ∑ F ∈ ℱ, #((maximalBooleanChains n).filter (F ∈ ·)) :=
        sum_congr rfl fun F _ ↦ by rw [card_filter]
    _ = ∑ F ∈ ℱ, (#F).factorial * (n - #F).factorial :=
        sum_congr rfl fun F _ ↦ card_maximalBooleanChains_containing F

private lemma le_pred_add_mul_choose {k : ℕ} (hk : 1 ≤ k) (i : ℕ) :
    i ≤ (k - 1) + k * i.choose k := by
  rcases lt_or_ge i k with hlt | hge; · omega
  rcases k with _ | k'; · omega
  rcases i with _ | i'; · omega
  have habs : (k' + 1) * (i' + 1).choose (k' + 1) = (i' + 1) * i'.choose k' := by
    rw [mul_comm (k' + 1), ← Nat.add_one_mul_choose_eq i' k']
  have hmul : i' + 1 ≤ (i' + 1) * i'.choose k' :=
    le_mul_of_one_le_right (Nat.zero_le _) (Nat.choose_pos (by omega))
  omega

/-- Supersaturated $k$-marked chain lower bound: for any $k \ge 1$, $\varepsilon \in \mathbb{R}$,
and $\mathcal{F} \subseteq \mathcal{P}(\mathrm{Fin}\,n)$ satisfying
$|\mathcal{F}| \ge (k - 1 + \varepsilon) \binom{n}{\lfloor n / 2 \rfloor}$, there are at least
$(\varepsilon / k) n!$ $k$-marked chains whose markers all belong to $\mathcal{F}$. -/
theorem le_card_markedChainsIn_of_card_ge {n k : ℕ} (hk : 1 ≤ k) {ε : ℝ}
    {ℱ : Finset (Finset (Fin n))}
    (hℱ : ((k : ℝ) - 1 + ε) * (n.choose (n / 2) : ℝ) ≤ (#ℱ : ℝ)) :
    (ε / (k : ℝ)) * (n.factorial : ℝ) ≤ (#(markedChainsIn k ℱ) : ℝ) := by
  have hmid_pos : (0 : ℝ) < (n.choose (n / 2) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (Nat.div_le_self n 2))
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hinc_ge : ((k : ℝ) - 1 + ε) * (n.factorial : ℝ) ≤
      (∑ M ∈ maximalBooleanChains n, #(M ∩ ℱ) : ℕ) := by
    rw [sum_card_inter_maximalBooleanChains, Nat.cast_sum]
    calc ((k : ℝ) - 1 + ε) * (n.factorial : ℝ)
        = (((k : ℝ) - 1 + ε) * (n.choose (n / 2) : ℝ)) *
            ((n.factorial : ℝ) / (n.choose (n / 2) : ℝ)) := by
          rw [mul_assoc, mul_div_cancel₀ _ hmid_pos.ne']
      _ ≤ (#ℱ : ℝ) * ((n.factorial : ℝ) / (n.choose (n / 2) : ℝ)) :=
          mul_le_mul_of_nonneg_right hℱ (by positivity)
      _ = ∑ _F ∈ ℱ, (n.factorial : ℝ) / (n.choose (n / 2) : ℝ) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ F ∈ ℱ, (((#F).factorial * (n - #F).factorial : ℕ) : ℝ) := by
          refine sum_le_sum fun F _ ↦ ?_
          have hFle : #F ≤ n := by simpa using F.card_le_univ
          have hch_mid : (n.choose #F : ℝ) ≤ (n.choose (n / 2) : ℝ) :=
            Nat.cast_le.mpr (Nat.choose_le_middle #F n)
          have hid : (((#F).factorial * (n - #F).factorial : ℕ) : ℝ) * (n.choose #F : ℝ) =
              (n.factorial : ℝ) := by
            have hnat := Nat.choose_mul_factorial_mul_factorial hFle
            have hcast : ((n.choose #F * (#F).factorial * (n - #F).factorial : ℕ) : ℝ) =
                (n.factorial : ℝ) := by exact_mod_cast hnat
            push_cast at hcast ⊢
            linarith
          rw [div_le_iff₀ hmid_pos]
          calc (n.factorial : ℝ)
              = (((#F).factorial * (n - #F).factorial : ℕ) : ℝ) * (n.choose #F : ℝ) := hid.symm
            _ ≤ (((#F).factorial * (n - #F).factorial : ℕ) : ℝ) * (n.choose (n / 2) : ℝ) :=
                mul_le_mul_of_nonneg_left hch_mid (Nat.cast_nonneg _)
  have hinc_le_nat :
      ∑ M ∈ maximalBooleanChains n, #(M ∩ ℱ) ≤
        (k - 1) * n.factorial + k * #(markedChainsIn k ℱ) := by
    rw [card_markedChainsIn_eq_sum_choose, mul_sum, ← card_maximalBooleanChains n, mul_comm (k - 1),
      ← smul_eq_mul, ← sum_const, ← sum_add_distrib]
    exact sum_le_sum fun M _ ↦ le_pred_add_mul_choose hk #(M ∩ ℱ)
  have hinc_le :
      ((∑ M ∈ maximalBooleanChains n, #(M ∩ ℱ) : ℕ) : ℝ) ≤
        ((k : ℝ) - 1) * (n.factorial : ℝ) + (k : ℝ) * (#(markedChainsIn k ℱ) : ℝ) := by
    have hcast : ((∑ M ∈ maximalBooleanChains n, #(M ∩ ℱ) : ℕ) : ℝ) ≤
        (((k - 1) * n.factorial + k * #(markedChainsIn k ℱ) : ℕ) : ℝ) :=
      Nat.cast_le.mpr hinc_le_nat
    rwa [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hk, Nat.cast_one] at hcast
  have hlin : ε * (n.factorial : ℝ) ≤ (k : ℝ) * (#(markedChainsIn k ℱ) : ℝ) := by linarith
  rw [div_mul_eq_mul_div, div_le_iff₀ hk_pos]
  linarith

end DecreasingChainRank

/-! ### 4. Top-prefix bottlenecks and Bukh's bad-chain upper bound -/

section BottlenecksAndBadChains

/-- A length-$s$ tuple `top` is an $m$-top-bottleneck with respect to $\mathcal{F}$ and
$\mathcal{L}$ ($s \le k$) if there exists a witness $\mathcal{S} \subseteq \mathcal{F}$ of size
$|\mathcal{S}| < m$ meeting the bottom $k - s$ markers of every chain in $\mathcal{L}$ extending
`top`. -/
def IsTopBottleneck {n : ℕ} (m : ℕ) {s k : ℕ} (hs : s ≤ k) (ℱ : Finset (Finset (Fin n)))
    (𝓛 : Finset (Finset (Finset (Fin n)) × (Fin k → Finset (Fin n))))
    (top : Fin s → Finset (Fin n)) : Prop :=
  ∃ S : Finset (Finset (Fin n)), S ⊆ ℱ ∧ #S < m ∧
    ∀ L ∈ 𝓛, (∀ i : Fin s, L.2 (Fin.castLE hs i) = top i) →
      ∃ j : Fin k, s ≤ (j : ℕ) ∧ L.2 j ∈ S

/-- Definitional unfolding of `IsTopBottleneck`. -/
theorem isTopBottleneck_def {n : ℕ} (m : ℕ) {s k : ℕ} (hs : s ≤ k) (ℱ : Finset (Finset (Fin n)))
    (𝓛 : Finset (Finset (Finset (Fin n)) × (Fin k → Finset (Fin n))))
    (top : Fin s → Finset (Fin n)) :
    IsTopBottleneck m hs ℱ 𝓛 top = (∃ S : Finset (Finset (Fin n)), S ⊆ ℱ ∧ #S < m ∧
      ∀ L ∈ 𝓛, (∀ i : Fin s, L.2 (Fin.castLE hs i) = top i) →
        ∃ j : Fin k, s ≤ (j : ℕ) ∧ L.2 j ∈ S) := by
  rfl

/-- Characterization of `IsTopBottleneck`. -/
@[simp, grind =]
theorem isTopBottleneck_iff {n m s k : ℕ} {hs : s ≤ k} {ℱ : Finset (Finset (Fin n))}
    {𝓛 : Finset (Finset (Finset (Fin n)) × (Fin k → Finset (Fin n)))}
    {top : Fin s → Finset (Fin n)} :
    IsTopBottleneck m hs ℱ 𝓛 top ↔ ∃ S : Finset (Finset (Fin n)), S ⊆ ℱ ∧ #S < m ∧
      ∀ L ∈ 𝓛, (∀ i : Fin s, L.2 (Fin.castLE hs i) = top i) →
        ∃ j : Fin k, s ≤ (j : ℕ) ∧ L.2 j ∈ S := by
  exact Iff.rfl

/-- The subfamily of $k$-marked chains $L \in \mathcal{L}$ whose first $s$ markers do not form an
$m$-top-bottleneck with respect to $\mathcal{F}$ and $\mathcal{L}$. -/
noncomputable def goodMarkedChains {n : ℕ} (m : ℕ) {s k : ℕ} (hs : s ≤ k)
    (ℱ : Finset (Finset (Fin n)))
    (𝓛 : Finset (Finset (Finset (Fin n)) × (Fin k → Finset (Fin n)))) :
    Finset (Finset (Finset (Fin n)) × (Fin k → Finset (Fin n))) :=
  let _ := Classical.decPred fun L : Finset (Finset (Fin n)) × (Fin k → Finset (Fin n)) ↦
    ¬ IsTopBottleneck m hs ℱ 𝓛 (fun i ↦ L.2 (Fin.castLE hs i))
  𝓛.filter fun L ↦ ¬ IsTopBottleneck m hs ℱ 𝓛 (fun i ↦ L.2 (Fin.castLE hs i))

/-- Definitional unfolding of `goodMarkedChains`. -/
theorem goodMarkedChains_def {n : ℕ} (m : ℕ) {s k : ℕ} (hs : s ≤ k) (ℱ : Finset (Finset (Fin n)))
    (𝓛 : Finset (Finset (Finset (Fin n)) × (Fin k → Finset (Fin n)))) :
    goodMarkedChains m hs ℱ 𝓛 =
      let _ := Classical.decPred fun L : Finset (Finset (Fin n)) × (Fin k → Finset (Fin n)) ↦
        ¬ IsTopBottleneck m hs ℱ 𝓛 (fun i ↦ L.2 (Fin.castLE hs i))
      𝓛.filter fun L ↦ ¬ IsTopBottleneck m hs ℱ 𝓛 (fun i ↦ L.2 (Fin.castLE hs i)) := by
  rfl

/-- Membership characterization for `goodMarkedChains`. -/
@[simp, grind =]
theorem mem_goodMarkedChains {n m s k : ℕ} {hs : s ≤ k} {ℱ : Finset (Finset (Fin n))}
    {𝓛 : Finset (Finset (Finset (Fin n)) × (Fin k → Finset (Fin n)))}
    {L : Finset (Finset (Fin n)) × (Fin k → Finset (Fin n))} :
    L ∈ goodMarkedChains m hs ℱ 𝓛 ↔
      L ∈ 𝓛 ∧ ¬ IsTopBottleneck m hs ℱ 𝓛 (fun i ↦ L.2 (Fin.castLE hs i)) := by
  simp [goodMarkedChains]

/-- The subfamily of $k$-marked chains $L \in \mathcal{L}$ whose first $s$ markers form an
$m$-top-bottleneck with respect to $\mathcal{F}$ and $\mathcal{L}$. -/
noncomputable def badMarkedChains {n : ℕ} (m : ℕ) {s k : ℕ} (hs : s ≤ k)
    (ℱ : Finset (Finset (Fin n)))
    (𝓛 : Finset (Finset (Finset (Fin n)) × (Fin k → Finset (Fin n)))) :
    Finset (Finset (Finset (Fin n)) × (Fin k → Finset (Fin n))) :=
  let _ := Classical.decPred fun L : Finset (Finset (Fin n)) × (Fin k → Finset (Fin n)) ↦
    IsTopBottleneck m hs ℱ 𝓛 (fun i ↦ L.2 (Fin.castLE hs i))
  𝓛.filter fun L ↦ IsTopBottleneck m hs ℱ 𝓛 (fun i ↦ L.2 (Fin.castLE hs i))

/-- Definitional unfolding of `badMarkedChains`. -/
theorem badMarkedChains_def {n : ℕ} (m : ℕ) {s k : ℕ} (hs : s ≤ k) (ℱ : Finset (Finset (Fin n)))
    (𝓛 : Finset (Finset (Finset (Fin n)) × (Fin k → Finset (Fin n)))) :
    badMarkedChains m hs ℱ 𝓛 =
      let _ := Classical.decPred fun L : Finset (Finset (Fin n)) × (Fin k → Finset (Fin n)) ↦
        IsTopBottleneck m hs ℱ 𝓛 (fun i ↦ L.2 (Fin.castLE hs i))
      𝓛.filter fun L ↦ IsTopBottleneck m hs ℱ 𝓛 (fun i ↦ L.2 (Fin.castLE hs i)) := by
  rfl

/-- Membership characterization for `badMarkedChains`. -/
@[simp, grind =]
theorem mem_badMarkedChains {n m s k : ℕ} {hs : s ≤ k} {ℱ : Finset (Finset (Fin n))}
    {𝓛 : Finset (Finset (Finset (Fin n)) × (Fin k → Finset (Fin n)))}
    {L : Finset (Finset (Fin n)) × (Fin k → Finset (Fin n))} :
    L ∈ badMarkedChains m hs ℱ 𝓛 ↔
      L ∈ 𝓛 ∧ IsTopBottleneck m hs ℱ 𝓛 (fun i ↦ L.2 (Fin.castLE hs i)) := by
  simp [badMarkedChains]

/-- `goodMarkedChains` is a subset of $\mathcal{L}$. -/
theorem goodMarkedChains_subset {n : ℕ} (m : ℕ) {s k : ℕ} (hs : s ≤ k)
    (ℱ : Finset (Finset (Fin n)))
    (𝓛 : Finset (Finset (Finset (Fin n)) × (Fin k → Finset (Fin n)))) :
    goodMarkedChains m hs ℱ 𝓛 ⊆ 𝓛 := fun _ h ↦ (mem_goodMarkedChains.mp h).1

/-- `badMarkedChains` equals the set difference $\mathcal{L} \setminus
\mathrm{goodMarkedChains}$. -/
theorem badMarkedChains_eq_sdiff {n : ℕ} (m : ℕ) {s k : ℕ} (hs : s ≤ k)
    (ℱ : Finset (Finset (Fin n)))
    (𝓛 : Finset (Finset (Finset (Fin n)) × (Fin k → Finset (Fin n)))) :
    badMarkedChains m hs ℱ 𝓛 = 𝓛 \ goodMarkedChains m hs ℱ 𝓛 := by
  ext L; rw [mem_badMarkedChains, mem_sdiff, mem_goodMarkedChains]; tauto

/-- Exact partition count `#(goodMarkedChains m hs ℱ 𝓛) + #(badMarkedChains m hs ℱ 𝓛) = #𝓛`. -/
theorem card_goodMarkedChains_add_card_badMarkedChains {n : ℕ} (m : ℕ) {s k : ℕ} (hs : s ≤ k)
    (ℱ : Finset (Finset (Fin n)))
    (𝓛 : Finset (Finset (Finset (Fin n)) × (Fin k → Finset (Fin n)))) :
    #(goodMarkedChains m hs ℱ 𝓛) + #(badMarkedChains m hs ℱ 𝓛) = #𝓛 := by
  rw [badMarkedChains_eq_sdiff, add_comm,
    card_sdiff_add_card_eq_card (goodMarkedChains_subset m hs ℱ 𝓛)]

/-- Witness-avoidance elimination for good marked chains: if $L \in \mathrm{goodMarkedChains}$,
every chain in $\mathcal{L}$ has markers in $\mathcal{F}$, and $S$ has size $|S| < m$, then there
exists $\tilde{L} \in \mathcal{L}$ agreeing with $L$ on its first $s$ markers whose remaining
$k - s$ markers are all disjoint from $S$. -/
theorem exists_mem_of_mem_goodMarkedChains {n m s k : ℕ} {hs : s ≤ k}
    {ℱ : Finset (Finset (Fin n))}
    {𝓛 : Finset (Finset (Finset (Fin n)) × (Fin k → Finset (Fin n)))}
    (h𝓛 : ∀ L' ∈ 𝓛, IsMarkedChainIn k ℱ L')
    {L : Finset (Finset (Fin n)) × (Fin k → Finset (Fin n))}
    (hL : L ∈ goodMarkedChains m hs ℱ 𝓛)
    {S : Finset (Finset (Fin n))} (hS : #S < m) :
    ∃ L' ∈ 𝓛, (∀ i : Fin s, L'.2 (Fin.castLE hs i) = L.2 (Fin.castLE hs i)) ∧
      ∀ j : Fin k, s ≤ (j : ℕ) → L'.2 j ∉ S := by
  obtain ⟨_, hnot⟩ := mem_goodMarkedChains.mp hL
  rw [isTopBottleneck_iff] at hnot
  push Not at hnot
  have hS' : #(S ∩ ℱ) < m := (card_le_card inter_subset_left).trans_lt hS
  obtain ⟨L', hL'𝓛, htop, havoid⟩ := hnot (S ∩ ℱ) inter_subset_right hS'
  refine ⟨L', hL'𝓛, htop, fun j hj hmemS ↦ havoid j hj ?_⟩
  exact mem_inter.mpr ⟨hmemS, (h𝓛 L' hL'𝓛).2 j⟩

private lemma add_one_le_choose_of_lt {f q : ℕ} (hfq : f < q) : f + 1 ≤ q.choose f := by
  suffices h : ∀ q' f' : ℕ, 1 ≤ f' → f' < q' → q' ≤ q'.choose f' by
    rcases Nat.eq_zero_or_pos f with rfl | hf_pos
    · simp
    · exact (Nat.succ_le_of_lt hfq).trans (h q f hf_pos hfq)
  intro q'; induction q' with
  | zero => intro _ _ hlt; omega
  | succ q' ih =>
    rintro (_ | f'') hf' hlt; · omega
    rcases Nat.eq_zero_or_pos f'' with rfl | hf''_pos; · simp
    rw [Nat.choose_succ_succ]
    have h1 := ih f'' hf''_pos (by omega)
    have h2 := Nat.choose_pos (show f''.succ ≤ q' by omega)
    omega

private lemma decRank_filter_superset_eq {α : Type*} [DecidableEq α] {C : Finset (Finset α)}
    {Fstar A : Finset α} (hA : A ∈ C.filter (Fstar ⊆ ·)) :
    decRank (C.filter (Fstar ⊆ ·)) A = decRank C A := by
  refine congrArg Finset.card (by ext X; simp only [mem_filter]; exact
    ⟨fun ⟨⟨hXC, _⟩, hAX⟩ ↦ ⟨hXC, hAX⟩,
      fun ⟨hXC, hAX⟩ ↦ ⟨⟨hXC, (mem_filter.mp hA).2.trans hAX.le⟩, hAX⟩⟩)

private lemma card_filter_superset_eq_decRank_succ {α : Type*} [DecidableEq α]
    {C : Finset (Finset α)} {Fstar : Finset α} (hF : Fstar ∈ C) :
    #(C.filter (Fstar ⊆ ·)) = decRank C Fstar + 1 := by
  have heq : C.filter (Fstar ⊆ ·) = insert Fstar (C.filter (Fstar ⊂ ·)) := by
    ext X; simp only [mem_filter, mem_insert]
    exact ⟨fun ⟨hXC, hFX⟩ ↦ if hEq : X = Fstar then Or.inl hEq
        else Or.inr ⟨hXC, lt_of_le_of_ne hFX (Ne.symm hEq)⟩,
      fun h ↦ h.elim (fun hEq ↦ by subst hEq; exact ⟨hF, Subset.rfl⟩)
        fun ⟨hXC, hFX⟩ ↦ ⟨hXC, hFX.le⟩⟩
  rw [heq, card_insert_of_notMem (fun h ↦ (mem_filter.mp h).2.false)]; rfl

private noncomputable def natOrderIndex (R : Finset ℕ) (s : ℕ) (i : Fin s) : ℕ :=
  if hR : #R = s then R.orderEmbOfFin hR i else 0

private lemma natOrderIndex_of_card_eq {R : Finset ℕ} {s : ℕ} (hR : #R = s) (i : Fin s) :
    natOrderIndex R s i = R.orderEmbOfFin hR i := by unfold natOrderIndex; split_ifs; rfl

private noncomputable def topOfUpper {n s : ℕ} (R : Finset ℕ) (ℱ T₀ : Finset (Finset (Fin n)))
    (i : Fin s) : Finset (Fin n) :=
  elemAtDecRank (T₀ ∩ ℱ) (natOrderIndex R s i)

private lemma card_fullFiber_filter_eq {n : ℕ} {Fstar : Finset (Fin n)}
    {T₀ : Finset (Finset (Fin n))}
    (hT₀ : T₀ ∈ PosetChain.maximalChainFinsetsIcc Fstar Finset.univ)
    (q : Finset (Finset (Fin n)) → Prop) [DecidablePred q]
    (hq : ∀ M₁ ∈ PosetChain.maximalChainFinsetsIcc (∅ : Finset (Fin n)) Fstar,
      q (M₁ ∪ T₀) ↔ q M₁) :
    #(((maximalBooleanChains n).filter (fun M ↦ M.filter (Fstar ⊆ ·) = T₀)).filter q) =
      #((PosetChain.maximalChainFinsetsIcc (∅ : Finset (Fin n)) Fstar).filter q) := by
  have hF_mem_T₀ : Fstar ∈ T₀ :=
    (PosetChain.mem_strictChainFinsetsIcc.mp (PosetChain.mem_maximalChainFinsetsIcc.mp hT₀).1).2.2.1
  refine card_bij' (fun M _ ↦ M.filter (· ⊆ Fstar)) (fun M₁ _ ↦ M₁ ∪ T₀) ?_ ?_ ?_ ?_
  · intro M hM
    obtain ⟨⟨hM_max, hM_filt⟩, hqM⟩ := mem_filter.mp hM |>.imp_left mem_filter.mp
    rw [maximalBooleanChains_eq_maximalChainFinsetsIcc] at hM_max
    have hsp := split_of_mem_maximalChainFinsetsIcc (empty_subset Fstar) (subset_univ Fstar)
      hM_max (mem_filter.mp (hM_filt ▸ hF_mem_T₀)).1
    exact mem_filter.mpr ⟨hsp.1, (hq _ hsp.1).mp (by rwa [← hsp.2.2, hM_filt] at hqM)⟩
  · intro M₁ hM₁
    obtain ⟨hM₁_max, hqM₁⟩ := mem_filter.mp hM₁
    obtain ⟨hu, _, _, hf₂⟩ :=
      union_mem_maximalChainFinsetsIcc_of_split (empty_subset Fstar) (subset_univ Fstar) hM₁_max hT₀
    rw [← maximalBooleanChains_eq_maximalChainFinsetsIcc] at hu
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hu, hf₂⟩, (hq M₁ hM₁_max).mpr hqM₁⟩
  · intro M hM
    obtain ⟨hM_max, hM_filt⟩ := mem_filter.mp (mem_filter.mp hM).1
    rw [maximalBooleanChains_eq_maximalChainFinsetsIcc] at hM_max
    have hu := (split_of_mem_maximalChainFinsetsIcc (empty_subset Fstar) (subset_univ Fstar)
      hM_max (mem_filter.mp (hM_filt ▸ hF_mem_T₀)).1).2.2
    rwa [hM_filt] at hu
  · intro M₁ hM₁
    exact (union_mem_maximalChainFinsetsIcc_of_split (empty_subset Fstar) (subset_univ Fstar)
      (mem_filter.mp hM₁).1 hT₀).2.2.1

private lemma card_fullFiber_eq_factorial {n : ℕ} {Fstar : Finset (Fin n)}
    {T₀ : Finset (Finset (Fin n))}
    (hT₀ : T₀ ∈ PosetChain.maximalChainFinsetsIcc Fstar Finset.univ) :
    #((maximalBooleanChains n).filter (fun M ↦ M.filter (Fstar ⊆ ·) = T₀)) =
      (#Fstar).factorial := by
  have h := card_fullFiber_filter_eq hT₀ (fun _ ↦ True) (fun _ _ ↦ Iff.rfl)
  rw [filter_true_of_mem (fun _ _ ↦ trivial), filter_true_of_mem (fun _ _ ↦ trivial)] at h
  rw [h, PosetChain.card_maximalChainFinsetsIcc_finset (empty_subset Fstar), sdiff_empty]

private lemma card_fullFiber_containing_eq {n : ℕ} {F Fstar : Finset (Fin n)} (hFF : F ⊂ Fstar)
    {T₀ : Finset (Finset (Fin n))}
    (hT₀ : T₀ ∈ PosetChain.maximalChainFinsetsIcc Fstar Finset.univ) :
    #(((maximalBooleanChains n).filter (fun M ↦ M.filter (Fstar ⊆ ·) = T₀)).filter (F ∈ ·)) =
      (#F).factorial * (#Fstar - #F).factorial := by
  have hT₀_sub : T₀ ⊆ Icc Fstar Finset.univ :=
    (PosetChain.mem_strictChainFinsetsIcc.mp (PosetChain.mem_maximalChainFinsetsIcc.mp hT₀).1).1
  have hF_not_T₀ : F ∉ T₀ := fun hFT ↦ hFF.not_ge (mem_Icc.mp (hT₀_sub hFT)).1
  rw [card_fullFiber_filter_eq hT₀ (F ∈ ·) (fun M₁ _ ↦ by simp [mem_union, hF_not_T₀]),
    card_maximalChainFinsetsIcc_filter_mem (empty_subset F) hFF.le, sdiff_empty,
    card_sdiff_of_subset hFF.le]

private lemma nat_mul_card_badFiber_le {n k s m : ℕ} (hs_pos : 1 ≤ s) (hsk : s < k)
    {ℱ : Finset (Finset (Fin n))}
    {𝓛 : Finset (Finset (Finset (Fin n)) × (Fin k → Finset (Fin n)))}
    (h𝓛 : ∀ L ∈ 𝓛, IsMarkedChainIn k ℱ L) (hsize_low : ∀ F ∈ ℱ, n ≤ 4 * #F)
    (R : Finset ℕ) {Fstar : Finset (Fin n)} {T₀ : Finset (Finset (Fin n))}
    (hFstarℱ : Fstar ∈ ℱ) (hT₀_icc : T₀ ∈ PosetChain.maximalChainFinsetsIcc Fstar Finset.univ)
    (hT₀_card : #(T₀ ∩ ℱ) = natOrderIndex R s ⟨s - 1, by omega⟩ + 1)
    (hbot : IsTopBottleneck m hsk.le ℱ 𝓛 (topOfUpper R ℱ T₀)) :
    let fullFib := (maximalBooleanChains n).filter fun M ↦ M.filter (Fstar ⊆ ·) = T₀
    let badFib := by classical exact fullFib.filter fun M ↦
      ∃ L ∈ 𝓛, L.1 = M ∧ ∀ i : Fin s, L.2 (Fin.castLE hsk.le i) = topOfUpper R ℱ T₀ i
    n * #badFib ≤ 4 * m * #fullFib := by
  classical
  intro fullFib badFib
  let iLast : Fin s := ⟨s - 1, by omega⟩
  obtain ⟨S, hSℱ, hSm, hSwit⟩ := isTopBottleneck_iff.mp hbot
  obtain ⟨hT₀_sub, hT₀_lt, hFstarT₀, _⟩ :=
    PosetChain.mem_strictChainFinsetsIcc.mp (PosetChain.mem_maximalChainFinsetsIcc.mp hT₀_icc).1
  have hcT₀ℱ : IsChain (· ⊆ ·) ((T₀ ∩ ℱ : Finset (Finset (Fin n))) : Set (Finset (Fin n))) :=
    (isChain_subset_iff_ssubset.mpr hT₀_lt).mono (coe_subset.mpr inter_subset_left)
  have htop_last : topOfUpper R ℱ T₀ iLast = Fstar := by
    have hFstar_mem : Fstar ∈ T₀ ∩ ℱ := mem_inter.mpr ⟨hFstarT₀, hFstarℱ⟩
    have hfilt : (T₀ ∩ ℱ).filter (Fstar ⊂ ·) = (T₀ ∩ ℱ).erase Fstar := by
      ext X; simp only [mem_filter, mem_inter, mem_erase]
      exact ⟨fun ⟨⟨hXT₀, hXℱ⟩, hlt⟩ ↦ ⟨hlt.ne', hXT₀, hXℱ⟩, fun ⟨hne, hXT₀, hXℱ⟩ ↦
        ⟨⟨hXT₀, hXℱ⟩, lt_of_le_of_ne (mem_Icc.mp (hT₀_sub hXT₀)).1 (Ne.symm hne)⟩⟩
    have h1 : decRank (T₀ ∩ ℱ) Fstar = #((T₀ ∩ ℱ).erase Fstar) := congrArg Finset.card hfilt
    have h2 := card_erase_add_one hFstar_mem
    exact elemAtDecRank_eq_of_decRank hcT₀ℱ hFstar_mem (by dsimp [iLast]; omega)
  let S₀ := S.filter (· ⊂ Fstar)
  have hbad_sub : badFib ⊆ S₀.biUnion (fun F ↦ fullFib.filter (F ∈ ·)) := by
    intro M hM
    obtain ⟨hM_full, L, hL𝓛, hLM, hLtop⟩ := mem_filter.mp hM
    obtain ⟨⟨_, hLmem, hLanti⟩, _⟩ := h𝓛 L hL𝓛
    obtain ⟨j, hj_ge, hjS⟩ := hSwit L hL𝓛 hLtop
    have hij_lt : Fin.castLE hsk.le iLast < j := by
      rw [Fin.lt_def, Fin.val_castLE]; dsimp [iLast]; omega
    exact mem_biUnion.mpr ⟨L.2 j, mem_filter.mpr
      ⟨hjS, (hLanti hij_lt).trans_eq ((hLtop iLast).trans htop_last)⟩,
      mem_filter.mpr ⟨hM_full, hLM ▸ hLmem j⟩⟩
  have hterm_le : ∀ F ∈ S₀, n * #(fullFib.filter (F ∈ ·)) ≤ 4 * #fullFib := by
    intro F hFS₀
    obtain ⟨hFS, hFF⟩ := mem_filter.mp hFS₀
    rw [card_fullFiber_containing_eq hFF hT₀_icc, card_fullFiber_eq_factorial hT₀_icc]
    have hF_low : n ≤ 4 * #F := hsize_low F (hSℱ hFS)
    have hf_lt : #F < #Fstar := card_lt_card hFF
    have hch_ge : #F + 1 ≤ (#Fstar).choose #F := add_one_le_choose_of_lt hf_lt
    calc n * ((#F).factorial * (#Fstar - #F).factorial)
        ≤ (4 * (#Fstar).choose #F) * ((#F).factorial * (#Fstar - #F).factorial) :=
          Nat.mul_le_mul_right _ (by omega)
      _ = 4 * ((#Fstar).choose #F * (#F).factorial * (#Fstar - #F).factorial) := by ring
      _ = 4 * (#Fstar).factorial := by rw [Nat.choose_mul_factorial_mul_factorial hf_lt.le]
  have hS₀_le : #S₀ ≤ m := (card_le_card (filter_subset _ S)).trans hSm.le
  calc n * #badFib
      ≤ n * ∑ F ∈ S₀, #(fullFib.filter (F ∈ ·)) :=
        Nat.mul_le_mul_left n ((card_le_card hbad_sub).trans card_biUnion_le)
    _ = ∑ F ∈ S₀, n * #(fullFib.filter (F ∈ ·)) := mul_sum _ _ _
    _ ≤ ∑ _F ∈ S₀, 4 * #fullFib := sum_le_sum hterm_le
    _ = #S₀ * (4 * #fullFib) := by rw [sum_const, smul_eq_mul]
    _ ≤ m * (4 * #fullFib) := Nat.mul_le_mul_right _ hS₀_le
    _ = 4 * m * #fullFib := by ring

private lemma nat_mul_card_rBad_le {n k s m : ℕ} (hs_pos : 1 ≤ s) (hsk : s < k)
    {ℱ : Finset (Finset (Fin n))}
    {𝓛 : Finset (Finset (Finset (Fin n)) × (Fin k → Finset (Fin n)))}
    (h𝓛 : ∀ L ∈ 𝓛, IsMarkedChainIn k ℱ L) (hsize_low : ∀ F ∈ ℱ, n ≤ 4 * #F)
    (R : Finset ℕ) :
    let p : ℕ := natOrderIndex R s ⟨s - 1, by omega⟩
    let rBad : Finset (Finset (Finset (Fin n))) :=
      by classical exact (maximalBooleanChains n).filter fun M ↦
        ∃ Fstar ∈ M ∩ ℱ, decRank (M ∩ ℱ) Fstar = p ∧
          IsTopBottleneck m hsk.le ℱ 𝓛 (topOfUpper R ℱ (M.filter (Fstar ⊆ ·))) ∧
          ∃ L ∈ 𝓛, L.1 = M ∧
            ∀ i : Fin s, L.2 (Fin.castLE hsk.le i) = topOfUpper R ℱ (M.filter (Fstar ⊆ ·)) i
    n * #rBad ≤ 4 * m * n.factorial := by
  classical
  intro p rBad
  let upperPairs : Finset (Finset (Fin n) × Finset (Finset (Fin n))) :=
    (ℱ ×ˢ (Finset.univ : Finset (Finset (Finset (Fin n))))).filter fun P ↦
      P.2 ∈ PosetChain.maximalChainFinsetsIcc P.1 Finset.univ ∧
        #(P.2 ∩ ℱ) = p + 1 ∧ IsTopBottleneck m hsk.le ℱ 𝓛 (topOfUpper R ℱ P.2)
  let fullFiber : Finset (Fin n) × Finset (Finset (Fin n)) → Finset (Finset (Finset (Fin n))) :=
    fun P ↦ (maximalBooleanChains n).filter fun M ↦ M.filter (P.1 ⊆ ·) = P.2
  let badFiber : Finset (Fin n) × Finset (Finset (Fin n)) → Finset (Finset (Finset (Fin n))) :=
    fun P ↦ (fullFiber P).filter fun M ↦
      ∃ L ∈ 𝓛, L.1 = M ∧ ∀ i : Fin s, L.2 (Fin.castLE hsk.le i) = topOfUpper R ℱ P.2 i
  have hcov : rBad ⊆ upperPairs.biUnion badFiber := by
    intro M hM
    obtain ⟨hM_max, Fstar, hFMℱ, hrk, hbot, L, hL𝓛, hLM, hLtop⟩ := mem_filter.mp hM
    obtain ⟨hFM, hFℱ⟩ := mem_inter.mp hFMℱ
    let T₀ := M.filter (Fstar ⊆ ·)
    have hM_icc : M ∈ PosetChain.maximalChainFinsetsIcc (∅ : Finset (Fin n)) Finset.univ :=
      maximalBooleanChains_eq_maximalChainFinsetsIcc n ▸ hM_max
    have hT₀_icc : T₀ ∈ PosetChain.maximalChainFinsetsIcc Fstar Finset.univ :=
      (split_of_mem_maximalChainFinsetsIcc (empty_subset Fstar) (subset_univ Fstar) hM_icc hFM).2.1
    have hT₀_inter : T₀ ∩ ℱ = (M ∩ ℱ).filter (Fstar ⊆ ·) := by
      ext X; simp only [T₀, mem_inter, mem_filter]; tauto
    have hT₀_card : #(T₀ ∩ ℱ) = p + 1 := by
      rw [hT₀_inter, card_filter_superset_eq_decRank_succ hFMℱ, hrk]
    exact mem_biUnion.mpr ⟨(Fstar, T₀),
      mem_filter.mpr ⟨mem_product.mpr ⟨hFℱ, mem_univ T₀⟩, hT₀_icc, hT₀_card, hbot⟩,
      mem_filter.mpr ⟨mem_filter.mpr ⟨hM_max, rfl⟩, L, hL𝓛, hLM, hLtop⟩⟩
  have hdisj : (upperPairs : Set _).PairwiseDisjoint fullFiber := by
    rintro ⟨F₁, T₁⟩ hP₁ ⟨F₂, T₂⟩ hP₂ hne
    rw [Function.onFun, disjoint_left]
    intro M hM₁ hM₂
    obtain ⟨hprod₁, hT₁_icc, hcard₁, _⟩ := mem_filter.mp (mem_coe.mp hP₁)
    obtain ⟨hprod₂, hT₂_icc, hcard₂, _⟩ := mem_filter.mp (mem_coe.mp hP₂)
    obtain ⟨hM_max, hfilt₁⟩ := mem_filter.mp hM₁
    obtain ⟨_, hfilt₂⟩ := mem_filter.mp hM₂
    dsimp only at hT₁_icc hcard₁ hfilt₁ hT₂_icc hcard₂ hfilt₂
    have hF₁T₁ : F₁ ∈ T₁ := (PosetChain.mem_strictChainFinsetsIcc.mp
      (PosetChain.mem_maximalChainFinsetsIcc.mp hT₁_icc).1).2.2.1
    have hF₂T₂ : F₂ ∈ T₂ := (PosetChain.mem_strictChainFinsetsIcc.mp
      (PosetChain.mem_maximalChainFinsetsIcc.mp hT₂_icc).1).2.2.1
    have hF₁Mℱ : F₁ ∈ M ∩ ℱ :=
      mem_inter.mpr ⟨(mem_filter.mp (hfilt₁.symm ▸ hF₁T₁)).1, (mem_product.mp hprod₁).1⟩
    have hF₂Mℱ : F₂ ∈ M ∩ ℱ :=
      mem_inter.mpr ⟨(mem_filter.mp (hfilt₂.symm ▸ hF₂T₂)).1, (mem_product.mp hprod₂).1⟩
    have hinter₁ : T₁ ∩ ℱ = (M ∩ ℱ).filter (F₁ ⊆ ·) := by
      rw [← hfilt₁]; ext X; simp only [mem_inter, mem_filter]; tauto
    have hinter₂ : T₂ ∩ ℱ = (M ∩ ℱ).filter (F₂ ⊆ ·) := by
      rw [← hfilt₂]; ext X; simp only [mem_inter, mem_filter]; tauto
    rw [hinter₁, card_filter_superset_eq_decRank_succ hF₁Mℱ] at hcard₁
    rw [hinter₂, card_filter_superset_eq_decRank_succ hF₂Mℱ] at hcard₂
    have hcMℱ : IsChain (· ⊆ ·) ((M ∩ ℱ : Finset (Finset (Fin n))) : Set (Finset (Fin n))) :=
      (mem_maximalBooleanChains.mp hM_max).isChain.mono (coe_subset.mpr inter_subset_left)
    have hFEq : F₁ = F₂ := injOn_decRank_of_isChain hcMℱ hF₁Mℱ hF₂Mℱ (by omega)
    subst hFEq; exact hne (Prod.ext rfl (hfilt₁.symm.trans hfilt₂))
  have hbad_le : ∀ P ∈ upperPairs, n * #(badFiber P) ≤ 4 * m * #(fullFiber P) := by
    rintro ⟨Fstar, T₀⟩ hP
    obtain ⟨hprod, hT₀_icc, hT₀_card, hbot⟩ := mem_filter.mp hP
    exact nat_mul_card_badFiber_le hs_pos hsk h𝓛 hsize_low R (mem_product.mp hprod).1
      hT₀_icc hT₀_card hbot
  have hsum_full : ∑ P ∈ upperPairs, #(fullFiber P) ≤ n.factorial := by
    rw [← card_biUnion hdisj, ← card_maximalBooleanChains n]
    exact card_le_card (biUnion_subset.mpr fun _ _ ↦ filter_subset _ _)
  calc n * #rBad
      ≤ n * ∑ P ∈ upperPairs, #(badFiber P) :=
        Nat.mul_le_mul_left n ((card_le_card hcov).trans card_biUnion_le)
    _ = ∑ P ∈ upperPairs, n * #(badFiber P) := mul_sum _ _ _
    _ ≤ ∑ P ∈ upperPairs, 4 * m * #(fullFiber P) := sum_le_sum hbad_le
    _ = 4 * m * ∑ P ∈ upperPairs, #(fullFiber P) := (mul_sum _ _ _).symm
    _ ≤ 4 * m * n.factorial := Nat.mul_le_mul_left _ hsum_full

private lemma image_fin_split_union {s k : ℕ} (hsk : s ≤ k) {β : Type*} [DecidableEq β]
    (f : Fin k → β) :
    Finset.univ.image f =
      Finset.univ.image (fun i : Fin s ↦ f (Fin.castLE hsk i)) ∪
        Finset.univ.image (fun i : Fin (k - s) ↦ f ⟨s + i, by omega⟩) := by
  ext x; simp only [mem_union, mem_image, mem_univ, true_and]
  refine ⟨fun ⟨j, hj⟩ ↦ ?_, fun h ↦ h.elim (fun ⟨i, hi⟩ ↦ ⟨Fin.castLE hsk i, hi⟩)
    (fun ⟨i, hi⟩ ↦ ⟨⟨s + i, by omega⟩, hi⟩)⟩
  rcases lt_or_ge (j : ℕ) s with hjs | hjs
  · exact Or.inl ⟨⟨j, hjs⟩, hj⟩
  · refine Or.inr ⟨⟨(j : ℕ) - s, by omega⟩, ?_⟩
    have hj_eq : (⟨s + ((j : ℕ) - s), by omega⟩ : Fin k) = j := Fin.ext (by dsimp; omega)
    rwa [hj_eq]

private lemma nat_mul_card_badMarkedChains_le {n k s m K : ℕ} (hs_pos : 1 ≤ s) (hsk : s < k)
    {ℱ : Finset (Finset (Fin n))}
    {𝓛 : Finset (Finset (Finset (Fin n)) × (Fin k → Finset (Fin n)))}
    (h𝓛 : ∀ L ∈ 𝓛, IsMarkedChainIn k ℱ L)
    (hchain : ∀ C : Finset (Finset (Fin n)),
      IsChain (· ⊆ ·) (C : Set (Finset (Fin n))) → #(C ∩ ℱ) ≤ K)
    (hsize_low : ∀ F ∈ ℱ, n ≤ 4 * #F) :
    n * #(badMarkedChains m hsk.le ℱ 𝓛) ≤ m * 4 ^ (K + 1) * n.factorial := by
  classical
  let bad := badMarkedChains m hsk.le ℱ 𝓛
  let iLast : Fin s := ⟨s - 1, by omega⟩
  let rBadOf : Finset ℕ → Finset (Finset (Finset (Fin n))) :=
    fun R ↦ (maximalBooleanChains n).filter fun M ↦
      ∃ Fstar ∈ M ∩ ℱ, decRank (M ∩ ℱ) Fstar = natOrderIndex R s iLast ∧
        IsTopBottleneck m hsk.le ℱ 𝓛 (topOfUpper R ℱ (M.filter (Fstar ⊆ ·))) ∧
        ∃ L ∈ 𝓛, L.1 = M ∧
          ∀ i : Fin s, L.2 (Fin.castLE hsk.le i) = topOfUpper R ℱ (M.filter (Fstar ⊆ ·)) i
  let target : Finset (Finset ℕ × Finset (Finset (Fin n)) × Finset ℕ) :=
    (powersetCard s (range K)).biUnion fun R ↦
      (rBadOf R ×ˢ powersetCard (k - s) (range K \ R)).image fun P ↦ (R, P)
  let fullRanks : Finset (Finset (Fin n)) × (Fin k → Finset (Fin n)) → Fin k → ℕ :=
    fun L j ↦ decRank (L.1 ∩ ℱ) (L.2 j)
  have hfull_strict : ∀ L ∈ bad, StrictMono (fullRanks L) := fun L hL i j hij ↦ by
    obtain ⟨⟨_, hμM, hμanti⟩, hμℱ⟩ := h𝓛 L (mem_badMarkedChains.mp hL).1
    exact decRank_lt_decRank_of_ssubset (mem_inter.mpr ⟨hμM i, hμℱ i⟩) (hμanti hij)
  let topSet : Finset (Finset (Fin n)) × (Fin k → Finset (Fin n)) → Finset ℕ :=
    fun L ↦ Finset.univ.image (fun i : Fin s ↦ fullRanks L (Fin.castLE hsk.le i))
  let botSet : Finset (Finset (Fin n)) × (Fin k → Finset (Fin n)) → Finset ℕ :=
    fun L ↦ Finset.univ.image (fun i : Fin (k - s) ↦ fullRanks L ⟨s + i, by omega⟩)
  have hcard_le_target : #bad ≤ #target := by
    refine card_le_card_of_injOn (fun L ↦ (topSet L, (L.1, botSet L)))
      (fun L hL ↦ ?_) (fun L₁ hL₁ L₂ hL₂ heq ↦ ?_)
    · have hL' : L ∈ bad := mem_coe.mp hL
      obtain ⟨hL𝓛, hLbot⟩ := mem_badMarkedChains.mp hL'
      obtain ⟨⟨hM, hμM, hμanti⟩, hμℱ⟩ := h𝓛 L hL𝓛
      have hL_rk_lt : ∀ j : Fin k, fullRanks L j < K := fun j ↦
        (decRank_lt_card (mem_inter.mpr ⟨hμM j, hμℱ j⟩)).trans_le (hchain L.1 hM.isChain)
      let R := topSet L
      have hR_card : #R = s := by
        dsimp [R, topSet]
        rw [card_image_of_injective _
          (fun _ _ h ↦ Fin.castLE_injective hsk.le ((hfull_strict L hL').injective h)),
          card_univ, Fintype.card_fin]
      have hR_mem : R ∈ powersetCard s (range K) := mem_powersetCard.mpr
        ⟨fun _ hr ↦ by obtain ⟨_, _, rfl⟩ := mem_image.mp hr; exact mem_range.mpr (hL_rk_lt _),
          hR_card⟩
      have hB_mem : botSet L ∈ powersetCard (k - s) (range K \ R) := by
        refine mem_powersetCard.mpr ⟨fun _ hr ↦ ?_, ?_⟩
        · obtain ⟨i, _, rfl⟩ := mem_image.mp hr
          refine mem_sdiff.mpr ⟨mem_range.mpr (hL_rk_lt _), fun hrR ↦ ?_⟩
          obtain ⟨i', _, hEq⟩ := mem_image.mp hrR
          have hij := congrArg Fin.val ((hfull_strict L hL').injective hEq)
          dsimp at hij; omega
        · have hinj : Function.Injective (fun i : Fin (k - s) ↦ fullRanks L ⟨s + i, by omega⟩) :=
            fun _ _ h ↦ Fin.ext (by
              have hab := congrArg Fin.val ((hfull_strict L hL').injective h); dsimp at hab; omega)
          rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
      have hR_idx : ∀ i : Fin s, natOrderIndex R s i = fullRanks L (Fin.castLE hsk.le i) := by
        have hR_emb : (fun i : Fin s ↦ (R.orderEmbOfFin hR_card i : ℕ)) =
            fun i : Fin s ↦ fullRanks L (Fin.castLE hsk.le i) :=
          strictMono_eq_of_image_eq (R.orderEmbOfFin hR_card).strictMono
            ((hfull_strict L hL').comp (Fin.strictMono_castLE hsk.le)) (by simp [R, topSet])
        intro i; rw [natOrderIndex_of_card_eq hR_card]; exact congrFun hR_emb i
      let Fstar := L.2 (Fin.castLE hsk.le iLast)
      let T₀ := L.1.filter (Fstar ⊆ ·)
      have hT₀_inter : T₀ ∩ ℱ = (L.1 ∩ ℱ).filter (Fstar ⊆ ·) := by
        ext X; simp only [T₀, mem_inter, mem_filter]; tauto
      have hcT₀ℱ : IsChain (· ⊆ ·) ((T₀ ∩ ℱ : Finset (Finset (Fin n))) : Set (Finset (Fin n))) :=
        hM.isChain.mono (coe_subset.mpr ((filter_subset _ L.1).trans' inter_subset_left))
      have htop_eq : topOfUpper R ℱ T₀ = fun i : Fin s ↦ L.2 (Fin.castLE hsk.le i) := by
        funext i
        have hi_le : Fin.castLE hsk.le i ≤ Fin.castLE hsk.le iLast := by
          rw [Fin.le_def, Fin.val_castLE, Fin.val_castLE]; dsimp [iLast]; omega
        have hmem_T₀ℱ : L.2 (Fin.castLE hsk.le i) ∈ T₀ ∩ ℱ :=
          mem_inter.mpr ⟨mem_filter.mpr ⟨hμM _, hμanti.antitone hi_le⟩, hμℱ _⟩
        have hrk_T₀ : decRank (T₀ ∩ ℱ) (L.2 (Fin.castLE hsk.le i)) = natOrderIndex R s i := by
          rw [hT₀_inter, decRank_filter_superset_eq (hT₀_inter ▸ hmem_T₀ℱ), hR_idx]
        exact elemAtDecRank_eq_of_decRank hcT₀ℱ hmem_T₀ℱ hrk_T₀
      have hM_rBad : L.1 ∈ rBadOf R := mem_filter.mpr ⟨mem_maximalBooleanChains.mpr hM,
        Fstar, mem_inter.mpr ⟨hμM _, hμℱ _⟩, (hR_idx iLast).symm, htop_eq.symm ▸ hLbot,
        L, hL𝓛, rfl, fun i ↦ (congrFun htop_eq i).symm⟩
      exact mem_biUnion.mpr ⟨R, hR_mem, mem_image.mpr ⟨(L.1, botSet L),
        mem_product.mpr ⟨hM_rBad, hB_mem⟩, rfl⟩⟩
    · have hL₁' : L₁ ∈ bad := mem_coe.mp hL₁
      have hL₂' : L₂ ∈ bad := mem_coe.mp hL₂
      obtain ⟨hR_eq, hMB_eq⟩ := Prod.mk.inj heq
      obtain ⟨hM_eq, hB_eq⟩ := Prod.mk.inj hMB_eq
      have hfr_eq : fullRanks L₁ = fullRanks L₂ :=
        strictMono_eq_of_image_eq (hfull_strict L₁ hL₁') (hfull_strict L₂ hL₂')
          (by rw [image_fin_split_union hsk.le, image_fin_split_union hsk.le];
              exact congrArg₂ (· ∪ ·) hR_eq hB_eq)
      obtain ⟨⟨hM₁, hμ₁M, _⟩, hμ₁ℱ⟩ := h𝓛 L₁ (mem_badMarkedChains.mp hL₁').1
      obtain ⟨⟨_, hμ₂M, _⟩, hμ₂ℱ⟩ := h𝓛 L₂ (mem_badMarkedChains.mp hL₂').1
      refine Prod.ext hM_eq (funext fun j ↦ ?_)
      have hv : decRank (L₁.1 ∩ ℱ) (L₁.2 j) = decRank (L₁.1 ∩ ℱ) (L₂.2 j) := by
        have h := congrFun hfr_eq j; dsimp [fullRanks] at h; rwa [← hM_eq] at h
      exact injOn_decRank_of_isChain (hM₁.isChain.mono (coe_subset.mpr inter_subset_left))
        (mem_inter.mpr ⟨hμ₁M j, hμ₁ℱ j⟩) (hM_eq ▸ mem_inter.mpr ⟨hμ₂M j, hμ₂ℱ j⟩) hv
  have htarget_disj : ((powersetCard s (range K) : Finset _) : Set _).PairwiseDisjoint
      (fun R ↦ (rBadOf R ×ˢ powersetCard (k - s) (range K \ R)).image fun P ↦ (R, P)) := by
    intro R₁ _ R₂ _ hne; rw [Function.onFun, disjoint_left]; intro _ hx₁ hx₂
    obtain ⟨_, _, rfl⟩ := mem_image.mp hx₁; obtain ⟨_, _, hEq⟩ := mem_image.mp hx₂
    exact hne (congrArg Prod.fst hEq).symm
  have hsum_target : n * #target ≤
      K.choose s * ((4 * m * n.factorial) * (K - s).choose (k - s)) := by
    rw [card_biUnion htarget_disj, mul_sum]
    have hterm : ∀ R ∈ powersetCard s (range K),
        n * #((rBadOf R ×ˢ powersetCard (k - s) (range K \ R)).image fun P ↦ (R, P)) ≤
          (4 * m * n.factorial) * (K - s).choose (k - s) := by
      intro R hR_mem
      obtain ⟨hR_sub, hR_card⟩ := mem_powersetCard.mp hR_mem
      rw [card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2), card_product, ← mul_assoc,
        card_powersetCard, card_sdiff_of_subset hR_sub, card_range, hR_card]
      exact Nat.mul_le_mul_right _ (nat_mul_card_rBad_le hs_pos hsk h𝓛 hsize_low R)
    exact (sum_le_sum hterm).trans_eq
      (by rw [sum_const, card_powersetCard, card_range, smul_eq_mul])
  have hpow : 4 * (K.choose s * (K - s).choose (k - s)) ≤ 4 ^ (K + 1) := by
    have hmul : K.choose s * (K - s).choose (k - s) ≤ 4 ^ K :=
      (Nat.mul_le_mul (Nat.choose_le_two_pow K s)
        ((Nat.choose_le_two_pow (K - s) (k - s)).trans
          (Nat.pow_le_pow_right (by omega) (Nat.sub_le K s)))).trans_eq
        (Nat.mul_pow 2 2 K).symm
    exact (Nat.mul_le_mul_left 4 hmul).trans_eq (pow_succ' 4 K).symm
  calc n * #bad
      ≤ n * #target := Nat.mul_le_mul_left n hcard_le_target
    _ ≤ K.choose s * ((4 * m * n.factorial) * (K - s).choose (k - s)) := hsum_target
    _ = m * (4 * (K.choose s * (K - s).choose (k - s))) * n.factorial := by ring
    _ ≤ m * 4 ^ (K + 1) * n.factorial :=
        Nat.mul_le_mul_right n.factorial (Nat.mul_le_mul_left m hpow)

/-- Bukh's bad-chain upper bound: for $n \ge 1$ and $1 \le s < k$, if every element of $\mathcal{L}$
is a $k$-marked chain in $\mathcal{F}$, every subset chain meets $\mathcal{F}$ in at most $K$ sets,
and every $F \in \mathcal{F}$ satisfies $n / 4 \le |F| \le 3 n / 4$, then at most
$(m \cdot 4^{K + 1} / n) n!$ chains in $\mathcal{L}$ have an $m$-top-bottleneck prefix of length
$s$. -/
theorem card_badMarkedChains_le {n k s m K : ℕ} (hn : 1 ≤ n) (hs_pos : 1 ≤ s) (hsk : s < k)
    {ℱ : Finset (Finset (Fin n))}
    {𝓛 : Finset (Finset (Finset (Fin n)) × (Fin k → Finset (Fin n)))}
    (h𝓛 : ∀ L ∈ 𝓛, IsMarkedChainIn k ℱ L)
    (hchain : ∀ C : Finset (Finset (Fin n)),
      IsChain (· ⊆ ·) (C : Set (Finset (Fin n))) → #(C ∩ ℱ) ≤ K)
    (hsize : ∀ F ∈ ℱ, (n : ℝ) / 4 ≤ (#F : ℝ) ∧ (#F : ℝ) ≤ 3 * (n : ℝ) / 4) :
    (#(badMarkedChains m hsk.le ℱ 𝓛) : ℝ) ≤
      ((m : ℝ) * (4 : ℝ) ^ (K + 1) / (n : ℝ)) * (n.factorial : ℝ) := by
  have hsize_low : ∀ F ∈ ℱ, n ≤ 4 * #F := by
    intro F hF
    have hlow := (hsize F hF).1
    have hreal : (n : ℝ) ≤ ((4 * #F : ℕ) : ℝ) := by push_cast; linarith
    exact Nat.cast_le.mp hreal
  have hnat := nat_mul_card_badMarkedChains_le (m := m) hs_pos hsk h𝓛 hchain hsize_low
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hcast : ((n * #(badMarkedChains m hsk.le ℱ 𝓛) : ℕ) : ℝ) ≤
      ((m * 4 ^ (K + 1) * n.factorial : ℕ) : ℝ) := Nat.cast_le.mpr hnat
  push_cast at hcast
  rw [div_mul_eq_mul_div, le_div_iff₀ hn_pos]
  linarith

/-- Lower bound on good $k$-marked chains after discarding bad chains: under the hypotheses of
`card_badMarkedChains_le`, at least $|\mathcal{L}| - (m \cdot 4^{K + 1} / n) n!$ chains in
$\mathcal{L}$ belong to `goodMarkedChains`. -/
theorem le_card_goodMarkedChains {n k s m K : ℕ} (hn : 1 ≤ n) (hs_pos : 1 ≤ s) (hsk : s < k)
    {ℱ : Finset (Finset (Fin n))}
    {𝓛 : Finset (Finset (Finset (Fin n)) × (Fin k → Finset (Fin n)))}
    (h𝓛 : ∀ L ∈ 𝓛, IsMarkedChainIn k ℱ L)
    (hchain : ∀ C : Finset (Finset (Fin n)),
      IsChain (· ⊆ ·) (C : Set (Finset (Fin n))) → #(C ∩ ℱ) ≤ K)
    (hsize : ∀ F ∈ ℱ, (n : ℝ) / 4 ≤ (#F : ℝ) ∧ (#F : ℝ) ≤ 3 * (n : ℝ) / 4) :
    (#𝓛 : ℝ) - ((m : ℝ) * (4 : ℝ) ^ (K + 1) / (n : ℝ)) * (n.factorial : ℝ) ≤
      (#(goodMarkedChains m hsk.le ℱ 𝓛) : ℝ) := by
  have hbad := card_badMarkedChains_le (m := m) hn hs_pos hsk h𝓛 hchain hsize
  have hpart : (#(goodMarkedChains m hsk.le ℱ 𝓛) : ℝ) +
      (#(badMarkedChains m hsk.le ℱ 𝓛) : ℝ) = (#𝓛 : ℝ) := by
    exact_mod_cast card_goodMarkedChains_add_card_badMarkedChains m hsk.le ℱ 𝓛
  linarith

/-- Intended-domain non-vacuity check on $\mathcal{P}(\mathrm{Fin}\,4)$ ($n = 4$, $s = 1$, $k = 2$,
$K = 2$): there exist a nonempty family $\mathcal{F}$ with every set of size in $[n / 4, 3 n / 4]$
and chain intersection at most $2$, and a nonempty family $\mathcal{L}$ of $2$-marked chains in
$\mathcal{F}$, satisfying all hypotheses of `card_badMarkedChains_le`. -/
theorem exists_goodMarkedChains_nonempty_witness :
    ∃ (ℱ : Finset (Finset (Fin 4)))
      (𝓛 : Finset (Finset (Finset (Fin 4)) × (Fin 2 → Finset (Fin 4)))),
      𝓛.Nonempty ∧
      (∀ L ∈ 𝓛, IsMarkedChainIn 2 ℱ L) ∧
      (∀ C : Finset (Finset (Fin 4)),
        IsChain (· ⊆ ·) (C : Set (Finset (Fin 4))) → #(C ∩ ℱ) ≤ 2) ∧
      (∀ F ∈ ℱ, (4 : ℝ) / 4 ≤ (#F : ℝ) ∧ (#F : ℝ) ≤ 3 * (4 : ℝ) / 4) := by
  let pref : ℕ → Finset (Fin 4) := fun r ↦ Finset.univ.filter fun j : Fin 4 ↦ (j : ℕ) < r
  have hpref_sub : ∀ {a b : ℕ}, a ≤ b → pref a ⊆ pref b := fun hab _ hx ↦ by
    simp only [pref, mem_filter, mem_univ, true_and] at hx ⊢; omega
  have hpref_card : ∀ {r : ℕ}, r ≤ 4 → #(pref r) = r := fun {r} hr ↦ by
    have heq : pref r = (Finset.range r).attach.map
        ⟨fun x ↦ ⟨x.1, Nat.lt_of_lt_of_le (mem_range.mp x.2) hr⟩,
          fun _ _ h ↦ Subtype.ext (congrArg Fin.val h)⟩ := by
      ext j; simp only [pref, mem_filter, mem_univ, true_and, mem_map, mem_attach, Subtype.exists]
      exact ⟨fun hj ↦ ⟨(j : ℕ), mem_range.mpr hj, Fin.ext rfl⟩,
        fun ⟨_, ha, hEq⟩ ↦ hEq ▸ mem_range.mp ha⟩
    rw [heq, card_map, card_attach, card_range]
  let F₂ : Finset (Fin 4) := pref 1
  let F₁ : Finset (Fin 4) := pref 3
  let ℱ : Finset (Finset (Fin 4)) := {F₂, F₁}
  let M₀ : Finset (Finset (Fin 4)) := (Finset.range 5).image pref
  have hM₀_ch : IsChain (· ⊆ ·) (M₀ : Set (Finset (Fin 4))) := fun A hA B hB _ ↦ by
    obtain ⟨a, _, rfl⟩ := mem_image.mp (mem_coe.mp hA)
    obtain ⟨b, _, rfl⟩ := mem_image.mp (mem_coe.mp hB)
    exact (le_total a b).imp hpref_sub hpref_sub
  have hM₀_card : #M₀ = 5 := card_image_of_injOn fun a ha b hb hEq ↦
    (hpref_card (Nat.lt_succ_iff.mp (mem_range.mp ha))).symm.trans
      ((congrArg Finset.card hEq).trans (hpref_card (Nat.lt_succ_iff.mp (mem_range.mp hb))))
  let μ₀ : Fin 2 → Finset (Fin 4) := fun i ↦ if i = 0 then F₁ else F₂
  have hL₀ : IsMarkedChainIn 2 ℱ (M₀, μ₀) := by
    refine ⟨⟨isMaximalBooleanChain_iff.mpr ⟨hM₀_card, hM₀_ch⟩, fun i ↦ ?_, fun i j hij ↦ ?_⟩,
      fun i ↦ ?_⟩
    · fin_cases i
      · exact mem_image.mpr ⟨3, by simp, rfl⟩
      · exact mem_image.mpr ⟨1, by simp, rfl⟩
    · fin_cases i <;> fin_cases j
      · exact absurd hij (lt_irrefl _)
      · dsimp [μ₀]
        refine lt_of_le_of_ne (hpref_sub (by omega)) fun hEq ↦ ?_
        have hc := congrArg Finset.card hEq
        rw [hpref_card (by omega), hpref_card (by omega)] at hc; omega
      · exact absurd hij (by decide)
      · exact absurd hij (lt_irrefl _)
    · fin_cases i <;> simp [μ₀, ℱ]
  refine ⟨ℱ, {(M₀, μ₀)}, singleton_nonempty _,
    fun L hL ↦ mem_singleton.mp hL ▸ hL₀, fun C _ ↦ ?_, fun F hF ↦ ?_⟩
  · exact (card_le_card inter_subset_right).trans (card_insert_le F₂ {F₁})
  · rcases mem_insert.mp hF with rfl | hF₁
    · rw [hpref_card (by omega)]; norm_num
    · rw [mem_singleton.mp hF₁, hpref_card (by omega)]; norm_num

end BottlenecksAndBadChains

end Papers.arxiv_0803_3840
