module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. V. Petrov, A. M. Vershik, "Uncountable
   Graphs and Invariant Measures on the Set of Universal Countable Graphs", arXiv:0804.3386v3,
   https://arxiv.org/abs/0804.3386. Original paper copyright (c) 2008 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Pairing
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Topology.Algebra.Group.Defs
public import Papers.arxiv_0804_3386.Defs

import Mathlib.Topology.Algebra.Group.Basic
import TauCeti.Probability.Independence.InfinitePi

/-!
# Topologically Universal `K_s`-Free Graphs and Impossibility Results

Formalizes Section 3.2 and the compact-group remark of F. V. Petrov and A. M. Vershik,
*Uncountable Graphs and Invariant Measures on the Set of Universal Countable Graphs*,
`arXiv:0804.3386v3` (manuscript dated `30.06.09`), under standard Lean axioms.

## Main declarations

- **Nonexistence of shift-invariant `K_s`-free universal graphs (`s ≥ 4`)**:
  `theorem5_part2_no_vaddInvariant_abelian`, `theorem5_part2_no_shiftInvariant_countable`,
  `theorem5_part2_no_shiftInvariant_int`, `theorem5_part2_no_unitShiftInvariant_int`,
  `theorem5_part2_no_shiftInvariant_topological_real`,
  `theorem5_part2_no_shiftInvariantRel_topological_real`.
- **Existence of topologically `K_s`-free universal graphs on `ℝ` (`s ≥ 3`)**:
  `cliqueFreeTopGraph`, `cliqueFreeTopGraph_isTopologicallyCliqueFreeUniversal`,
  `cliqueFreeTopGraph_rect`, `theorem5_part2_exists`.
- **Gaussian `K_s`-free universal measure**:
  `cliqueFreeGaussianLaw`, `cliqueFreeTopGraph_gaussian_isCliqueFreeUniversal`,
  `gaussianCliqueFreeMeasure`.
- **Compact-group impossibility**:
  `no_leftGroupInvariant_topologicallyUniversal_of_compact`.

## Source correspondence

- `main.tex:586-588, 732-750` (Theorem 5, Part 2 nonexistence):
  `theorem5_part2_no_vaddInvariant_abelian`, `theorem5_part2_no_shiftInvariant_countable`,
  `theorem5_part2_no_shiftInvariant_int`, `theorem5_part2_no_shiftInvariant_topological_real`.
- `main.tex:586-587, 752-773` (Theorem 5, Part 2 existence, with off-diagonal base rectangle):
  `cliqueFreeTopGraph`, `cliqueFreeTopGraph_isTopologicallyCliqueFreeUniversal`,
  `cliqueFreeTopGraph_rect`, `theorem5_part2_exists`.
- `main.tex:780-783` (compact-group impossibility remark):
  `no_leftGroupInvariant_topologicallyUniversal_of_compact`.
- `main.tex:801-804` (Gaussian measure on `K_s`-free universal graphs):
  `cliqueFreeGaussianLaw`, `cliqueFreeTopGraph_gaussian_isCliqueFreeUniversal`,
  `gaussianCliqueFreeMeasure`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace Papers.arxiv_0804_3386

open TauCeti.DenseGraphLimits DenseGraphLimits

private lemma induce_cliqueFree_iff_forall_isNClique {V : Type*} (G : SimpleGraph V)
    (S : Set V) (k : ℕ) :
    (G.induce S).CliqueFree k ↔
      ∀ K : Finset V, (K : Set V) ⊆ S → ¬ G.IsNClique k K := by
  classical
  refine ⟨fun hcf K hKS hK ↦ ?_, fun h T hT ↦ ?_⟩
  · let f : {x : V // x ∈ K} → S := fun x ↦ ⟨x.1, hKS x.2⟩
    let T : Finset S := K.attach.map
      ⟨f, fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : S → V) h)⟩
    have hT : (G.induce S).IsNClique k T := by
      rw [SimpleGraph.isNClique_induce_iff]; convert hK using 2
      ext x; simp only [Finset.mem_map, Subtype.exists]
      refine ⟨fun ⟨w, _, hwT, heq⟩ ↦ ?_, fun hxK ↦
        ⟨x, hKS hxK, Finset.mem_map.mpr ⟨⟨x, hxK⟩, Finset.mem_attach _ _, rfl⟩, rfl⟩⟩
      obtain ⟨u, _, hu_eq⟩ := Finset.mem_map.mp hwT; rw [← heq, ← hu_eq]; exact u.2
    exact hcf T hT
  · exact h (T.map (.subtype _)) (fun x hx ↦ by
        obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hx); exact y.2)
      ((SimpleGraph.isNClique_induce_iff _ T k).mp hT)

/-! ### 1. Nonexistence of Shift-Invariant `K_s`-Free Universal Graphs (`s ≥ 4`) -/

section Nonexistence

/-- For `s ≥ 4`, no translation-invariant `K_s`-free simple graph on an abelian group satisfies
the `s`-clique-free extension property. -/
theorem theorem5_part2_no_vaddInvariant_abelian {A : Type*} [AddCommGroup A] {s : ℕ}
    (hs : 4 ≤ s) (G : SimpleGraph A)
    (hinv : ∀ a x y : A, G.Adj (x + a) (y + a) ↔ G.Adj x y) (hcf : G.CliqueFree s) :
    ¬ G.HasCliqueFreeExtensionProperty s :=
  SimpleGraph.not_hasCliqueFreeExtensionProperty_of_vaddInvariant hs G hinv hcf

/-- For `s ≥ 4`, no translation-invariant simple graph on a countable abelian group is countably
`s`-clique-free universal. -/
theorem theorem5_part2_no_shiftInvariant_countable {A : Type*} [AddCommGroup A] [Countable A]
    {s : ℕ} (hs : 4 ≤ s) (G : SimpleGraph A)
    (hinv : ∀ a x y : A, G.Adj (x + a) (y + a) ↔ G.Adj x y) :
    ¬ G.IsCountablyUniversalCliqueFree s := by
  intro hU
  have hcf : G.CliqueFree s := (SimpleGraph.isCountablyUniversalCliqueFree_iff.mp hU).1
  rw [SimpleGraph.isCountablyUniversalCliqueFree_iff_hasCliqueFreeExtensionProperty
    (by omega) hcf] at hU
  exact theorem5_part2_no_vaddInvariant_abelian hs G hinv hcf hU

/-- For `s ≥ 4`, no `ℤ`-shift-invariant simple graph on `ℤ` is countably `s`-clique-free
universal. -/
theorem theorem5_part2_no_shiftInvariant_int {s : ℕ} (hs : 4 ≤ s) (G : SimpleGraph ℤ)
    (hinv : ∀ a x y : ℤ, G.Adj (x + a) (y + a) ↔ G.Adj x y) :
    ¬ G.IsCountablyUniversalCliqueFree s :=
  theorem5_part2_no_shiftInvariant_countable hs G hinv

/-- For `s ≥ 4`, invariance under unit translation `x ↦ x + 1` on `ℤ` already rules out
countable `s`-clique-free universality. -/
theorem theorem5_part2_no_unitShiftInvariant_int {s : ℕ} (hs : 4 ≤ s) (G : SimpleGraph ℤ)
    (h1 : ∀ x y : ℤ, G.Adj (x + 1) (y + 1) ↔ G.Adj x y) :
    ¬ G.IsCountablyUniversalCliqueFree s := by
  have hnat : ∀ (k : ℕ) (x y : ℤ), G.Adj (x + k) (y + k) ↔ G.Adj x y := by
    intro k x y
    induction k generalizing x y with
    | zero => simp
    | succ k ih =>
      push_cast
      rw [← add_assoc, ← add_assoc]
      exact (h1 (x + k) (y + k)).trans (ih x y)
  have hinv : ∀ a x y : ℤ, G.Adj (x + a) (y + a) ↔ G.Adj x y := by
    intro a x y
    cases a with
    | ofNat k => exact hnat k x y
    | negSucc k =>
      have h := (hnat (k + 1) (x + Int.negSucc k) (y + Int.negSucc k)).symm
      have hx : x + Int.negSucc k + (k + 1 : ℕ) = x := by omega
      have hy : y + Int.negSucc k + (k + 1 : ℕ) = y := by omega
      rwa [hx, hy] at h
  exact theorem5_part2_no_shiftInvariant_int hs G hinv

/-- For `s ≥ 4`, no translation-invariant topological graph on `ℝ` is topologically
`s`-clique-free universal. -/
theorem theorem5_part2_no_shiftInvariant_topological_real {s : ℕ} (hs : 4 ≤ s)
    (T : TopologicalGraph ℝ)
    (hinv : ∀ a x y : ℝ, (x + a, y + a) ∈ T.edgeSet ↔ (x, y) ∈ T.edgeSet) :
    ¬ T.IsTopologicallyCliqueFreeUniversal s := by
  intro hT
  rw [TopologicalGraph.isTopologicallyCliqueFreeUniversal_iff] at hT
  obtain ⟨hcf, hwin⟩ := hT
  have hExt : T.toSimpleGraph.HasCliqueFreeExtensionProperty s := by
    rw [SimpleGraph.hasCliqueFreeExtensionProperty_iff_unrestricted (by omega)]
    intro A B hAB hAcf
    obtain ⟨z, hz⟩ := hwin A B hAB hAcf
    have hmem := interior_subset hz
    rw [TopologicalGraph.mem_commonWindow] at hmem
    refine ⟨z, fun u huA ↦ ?_, fun w hwB hadj ↦ ?_⟩
    · rw [TopologicalGraph.toSimpleGraph_adj]
      exact T.symm (hmem.1 u huA)
    · rw [TopologicalGraph.toSimpleGraph_adj] at hadj
      exact hmem.2 w hwB (T.symm hadj)
  have hinvG : ∀ a x y : ℝ, T.toSimpleGraph.Adj (x + a) (y + a) ↔ T.toSimpleGraph.Adj x y :=
    fun a x y ↦ by simp only [TopologicalGraph.toSimpleGraph_adj]; exact hinv a x y
  exact theorem5_part2_no_vaddInvariant_abelian hs T.toSimpleGraph hinvG hcf hExt

/-- Corollary for relations `{(x, y) | |x - y| ∈ Z}` (`IsShiftInvariantRel`): for `s ≥ 4`, no
such topological graph on `ℝ` is topologically `s`-clique-free universal. -/
theorem theorem5_part2_no_shiftInvariantRel_topological_real {s : ℕ} (hs : 4 ≤ s)
    (T : TopologicalGraph ℝ) (hinv : IsShiftInvariantRel T.edgeSet) :
    ¬ T.IsTopologicallyCliqueFreeUniversal s :=
  theorem5_part2_no_shiftInvariant_topological_real hs T (isShiftInvariantRel_vadd hinv)

end Nonexistence

/-! ### 2. Construction of Topologically Universal `K_s`-Free Graphs on `ℝ` (`s ≥ 3`) -/

section Existence

namespace CliqueFreeConstruction

/-- Pattern enumeration `ℕ → List (ℚ × ℚ) × List (ℚ × ℚ)` hitting every pattern infinitely often
via `Nat.unpair`. -/
def patternEnum (n : ℕ) : List (ℚ × ℚ) × List (ℚ × ℚ) :=
  (exists_surjective_nat (List (ℚ × ℚ) × List (ℚ × ℚ))).choose (Nat.unpair n).1

private lemma exists_pair_patternEnum (γ : List (ℚ × ℚ) × List (ℚ × ℚ)) :
    ∃ c : ℕ, ∀ k : ℕ, patternEnum (Nat.pair c k) = γ := by
  obtain ⟨c, hc⟩ := (exists_surjective_nat (List (ℚ × ℚ) × List (ℚ × ℚ))).choose_spec γ
  exact ⟨c, fun k ↦ by simp only [patternEnum, Nat.unpair_pair, hc]⟩

/-- Maximum absolute endpoint appearing in a list of rational intervals. -/
def listMaxAbs (L : List (ℚ × ℚ)) : ℝ :=
  L.foldr (fun p acc ↦ max acc (max |(p.1 : ℝ)| |(p.2 : ℝ)|)) 0

private lemma abs_le_listMaxAbs {L : List (ℚ × ℚ)} {p : ℚ × ℚ} (hp : p ∈ L) :
    |(p.1 : ℝ)| ≤ listMaxAbs L ∧ |(p.2 : ℝ)| ≤ listMaxAbs L := by
  induction L with
  | nil => simp at hp
  | cons q L ih =>
    simp only [listMaxAbs, List.foldr_cons]
    rcases List.mem_cons.mp hp with rfl | hpL
    · exact ⟨le_trans (le_max_left _ _) (le_max_right _ _),
        le_trans (le_max_right _ _) (le_max_right _ _)⟩
    · exact ⟨le_trans (ih hpL).1 (le_max_left _ _), le_trans (ih hpL).2 (le_max_left _ _)⟩

/-- Union of closed real intervals `[p.1, p.2]` specified by a rational interval list. -/
def intervalUnion (L : List (ℚ × ℚ)) : Set ℝ :=
  ⋃ p ∈ L, Set.Icc (p.1 : ℝ) (p.2 : ℝ)

private lemma isClosed_intervalUnion (L : List (ℚ × ℚ)) : IsClosed (intervalUnion L) := by
  classical
  have heq : intervalUnion L = ⋃ p ∈ (L.toFinset : Set (ℚ × ℚ)), Set.Icc (p.1 : ℝ) (p.2 : ℝ) := by
    ext x; simp [intervalUnion]
  rw [heq]
  exact (Finset.finite_toSet L.toFinset).isClosed_biUnion fun _ _ ↦ isClosed_Icc

private lemma abs_le_listMaxAbs_of_mem_intervalUnion {L : List (ℚ × ℚ)} {w : ℝ}
    (hw : w ∈ intervalUnion L) : |w| ≤ listMaxAbs L := by
  simp only [intervalUnion, Set.mem_iUnion, Set.mem_Icc, exists_prop] at hw
  obtain ⟨p, hp, hp1, hp2⟩ := hw
  obtain ⟨h1, h2⟩ := abs_le_listMaxAbs hp
  exact abs_le.mpr ⟨by linarith [(abs_le.mp h1).1], by linarith [(abs_le.mp h2).2]⟩

/-- Stage box bound `M_n` (`M_0 = 5`, `M_{n+1} = L_n + 2`). -/
def stepBound : ℕ → ℝ
  | 0 => 5
  | n + 1 =>
    let γ := patternEnum n
    max (stepBound n + 1) (max (listMaxAbs γ.1) (listMaxAbs γ.2) + 2) + 2

/-- Lower endpoint `L_n` of the witness interval added at step `n + 1`. -/
def stepLow (n : ℕ) : ℝ :=
  let γ := patternEnum n
  max (stepBound n + 1) (max (listMaxAbs γ.1) (listMaxAbs γ.2) + 2)

private lemma stepBound_succ (n : ℕ) : stepBound (n + 1) = stepLow n + 2 := rfl

private lemma stepBound_add_one_le_stepLow (n : ℕ) : stepBound n + 1 ≤ stepLow n :=
  le_max_left _ _

private lemma listMaxAbs_fst_add_two_le_stepLow (n : ℕ) :
    listMaxAbs (patternEnum n).1 + 2 ≤ stepLow n :=
  (add_le_add_left (le_max_left _ _) 2).trans (le_max_right _ _)

private lemma listMaxAbs_snd_add_two_le_stepLow (n : ℕ) :
    listMaxAbs (patternEnum n).2 + 2 ≤ stepLow n :=
  (add_le_add_left (le_max_right _ _) 2).trans (le_max_right _ _)

private lemma stepBound_add_three_le (n : ℕ) : stepBound n + 3 ≤ stepBound (n + 1) := by
  rw [stepBound_succ]; linarith [stepBound_add_one_le_stepLow n]

private lemma stepBound_mono {m n : ℕ} (hmn : m ≤ n) : stepBound m ≤ stepBound n := by
  induction hmn with
  | refl => exact le_rfl
  | @step k _ ih => exact ih.trans (by linarith [stepBound_add_three_le k])

private lemma exists_lt_stepBound (R : ℝ) : ∃ n : ℕ, R < stepBound n := by
  have h5 : ∀ m : ℕ, 5 + 3 * (m : ℝ) ≤ stepBound m := fun m ↦ by
    induction m with
    | zero => simp [stepBound]
    | succ k ih => push_cast; linarith [stepBound_add_three_le k]
  obtain ⟨n, hn⟩ := exists_nat_gt (max R 0)
  exact ⟨n, by linarith [h5 n, le_max_left R 0]⟩

/-- Off-diagonal base edge set `Z_0 = ([1, 2] × [3, 4]) ∪ ([3, 4] × [1, 2])`. -/
def baseEdgeSet : Set (ℝ × ℝ) :=
  (Set.Icc (1 : ℝ) 2 ×ˢ Set.Icc (3 : ℝ) 4) ∪ (Set.Icc (3 : ℝ) 4 ×ˢ Set.Icc (1 : ℝ) 2)

private lemma baseEdgeSet_symm : ∀ ⦃x y : ℝ⦄, (x, y) ∈ baseEdgeSet → (y, x) ∈ baseEdgeSet := by
  rintro x y (⟨hx, hy⟩ | ⟨hx, hy⟩) <;> [exact Or.inr ⟨hy, hx⟩; exact Or.inl ⟨hy, hx⟩]

private lemma baseEdgeSet_loopless (x : ℝ) : (x, x) ∉ baseEdgeSet := by
  rintro (⟨⟨_, hx2⟩, ⟨hx3, _⟩⟩ | ⟨⟨hx3, _⟩, ⟨_, hx2⟩⟩) <;> linarith

private lemma baseEdgeSet_subset_box :
    baseEdgeSet ⊆ Set.Icc (-stepBound 0) (stepBound 0) ×ˢ
      Set.Icc (-stepBound 0) (stepBound 0) := by
  rw [show stepBound 0 = 5 from rfl]
  rintro ⟨x, y⟩ (⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩ | ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩) <;>
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- Cumulative finite-stage edge set `Z_{\le n}` avoiding `(s - 1)`-cliques inside `W_n`. -/
def stageUnion (s : ℕ) : ℕ → Set (ℝ × ℝ)
  | 0 => baseEdgeSet
  | n + 1 => by
    classical
    let W := intervalUnion (patternEnum n).1
    exact if ((SimpleGraph.fromRel fun x y ↦ (x, y) ∈ stageUnion s n).induce W).CliqueFree
        (s - 1) then
      stageUnion s n ∪ ((Set.Icc (stepLow n) (stepLow n + 1) ×ˢ W) ∪
        (W ×ˢ Set.Icc (stepLow n) (stepLow n + 1)))
    else stageUnion s n

private lemma stageUnion_zero (s : ℕ) : stageUnion s 0 = baseEdgeSet := rfl

private lemma stageUnion_le_succ (s n : ℕ) : stageUnion s n ⊆ stageUnion s (n + 1) := by
  classical
  dsimp [stageUnion]; split_ifs
  · exact Set.subset_union_left
  · exact le_rfl

private lemma stageUnion_mono (s : ℕ) {m n : ℕ} (hmn : m ≤ n) :
    stageUnion s m ⊆ stageUnion s n := by
  induction hmn with
  | refl => exact le_rfl
  | @step k _ ih => exact ih.trans (stageUnion_le_succ s k)

private lemma isClosed_stageUnion (s n : ℕ) : IsClosed (stageUnion s n) := by
  classical
  induction n with
  | zero => exact (isClosed_Icc.prod isClosed_Icc).union (isClosed_Icc.prod isClosed_Icc)
  | succ n ih =>
    dsimp [stageUnion]; split_ifs
    · have hW := isClosed_intervalUnion (patternEnum n).1
      exact ih.union ((isClosed_Icc.prod hW).union (hW.prod isClosed_Icc))
    · exact ih

private lemma stageUnion_symm (s n : ℕ) :
    ∀ ⦃x y : ℝ⦄, (x, y) ∈ stageUnion s n → (y, x) ∈ stageUnion s n := by
  classical
  induction n with
  | zero => exact baseEdgeSet_symm
  | succ n ih =>
    intro x y hxy; dsimp [stageUnion] at hxy ⊢; split_ifs at hxy ⊢
    · rcases hxy with hxy | (⟨hx, hy⟩ | ⟨hx, hy⟩)
      · exact Or.inl (ih hxy)
      · exact Or.inr (Or.inr ⟨hy, hx⟩)
      · exact Or.inr (Or.inl ⟨hy, hx⟩)
    · exact ih hxy

private lemma stageUnion_loopless (s n : ℕ) (x : ℝ) : (x, x) ∉ stageUnion s n := by
  classical
  induction n with
  | zero => exact baseEdgeSet_loopless x
  | succ n ih =>
    intro hxx; dsimp [stageUnion] at hxx; split_ifs at hxx
    · rcases hxx with hxx | (⟨hxI, hxW⟩ | ⟨hxW, hxI⟩)
      · exact ih hxx
      · linarith [(abs_le.mp (abs_le_listMaxAbs_of_mem_intervalUnion hxW)).2, hxI.1,
          listMaxAbs_fst_add_two_le_stepLow n]
      · linarith [(abs_le.mp (abs_le_listMaxAbs_of_mem_intervalUnion hxW)).2, hxI.1,
          listMaxAbs_fst_add_two_le_stepLow n]
    · exact ih hxx

private lemma stageUnion_subset_box (s n : ℕ) :
    stageUnion s n ⊆ Set.Icc (-stepBound n) (stepBound n) ×ˢ
      Set.Icc (-stepBound n) (stepBound n) := by
  classical
  induction n with
  | zero => exact baseEdgeSet_subset_box
  | succ n ih =>
    have hmn := stepBound_mono (Nat.le_succ n)
    have hbox : Set.Icc (-stepBound n) (stepBound n) ×ˢ
        Set.Icc (-stepBound n) (stepBound n) ⊆
        Set.Icc (-stepBound (n + 1)) (stepBound (n + 1)) ×ˢ
          Set.Icc (-stepBound (n + 1)) (stepBound (n + 1)) :=
      Set.prod_mono (Set.Icc_subset_Icc (by linarith) hmn) (Set.Icc_subset_Icc (by linarith) hmn)
    have hL0 : (0 : ℝ) ≤ stepLow n := by
      linarith [stepBound_mono (Nat.zero_le n), stepBound_add_one_le_stepLow n,
        show stepBound 0 = 5 from rfl]
    have hW_sub : ∀ w ∈ intervalUnion (patternEnum n).1,
        w ∈ Set.Icc (-stepBound (n + 1)) (stepBound (n + 1)) := fun w hw ↦ by
      have hab := abs_le.mp (abs_le_listMaxAbs_of_mem_intervalUnion hw)
      rw [stepBound_succ]
      exact ⟨by linarith [hab.1, listMaxAbs_fst_add_two_le_stepLow n],
        by linarith [hab.2, listMaxAbs_fst_add_two_le_stepLow n]⟩
    have hI_sub : ∀ x ∈ Set.Icc (stepLow n) (stepLow n + 1),
        x ∈ Set.Icc (-stepBound (n + 1)) (stepBound (n + 1)) := fun x hx ↦ by
      rw [stepBound_succ]; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    dsimp [stageUnion]; split_ifs
    · rintro ⟨x, y⟩ (hxy | (⟨hxI, hyW⟩ | ⟨hxW, hyI⟩))
      · exact hbox (ih hxy)
      · exact ⟨hI_sub x hxI, hW_sub y hyW⟩
      · exact ⟨hW_sub x hxW, hI_sub y hyI⟩
    · exact ih.trans hbox

private lemma stageUnion_succ_inter_box (s n : ℕ) :
    stageUnion s (n + 1) ∩
      (Set.Icc (-stepBound n) (stepBound n) ×ˢ Set.Icc (-stepBound n) (stepBound n)) =
      stageUnion s n := by
  classical
  ext ⟨x, y⟩
  refine ⟨fun ⟨hxy, hxbox, hybox⟩ ↦ ?_,
    fun hxy ↦ ⟨stageUnion_le_succ s n hxy, stageUnion_subset_box s n hxy⟩⟩
  dsimp [stageUnion] at hxy; split_ifs at hxy
  · rcases hxy with hxy | (⟨hxI, _⟩ | ⟨_, hyI⟩)
    · exact hxy
    · linarith [hxI.1, hxbox.2, stepBound_add_one_le_stepLow n]
    · linarith [hyI.1, hybox.2, stepBound_add_one_le_stepLow n]
  · exact hxy

private lemma stageUnion_inter_box (s : ℕ) {m n : ℕ} (hmn : m ≤ n) :
    stageUnion s n ∩
      (Set.Icc (-stepBound m) (stepBound m) ×ˢ Set.Icc (-stepBound m) (stepBound m)) =
      stageUnion s m := by
  induction hmn with
  | refl => exact Set.inter_eq_left.mpr (stageUnion_subset_box s m)
  | @step k hk ih =>
    have hmk := stepBound_mono hk
    have hsub : Set.Icc (-stepBound m) (stepBound m) ×ˢ Set.Icc (-stepBound m) (stepBound m) ⊆
        Set.Icc (-stepBound k) (stepBound k) ×ˢ Set.Icc (-stepBound k) (stepBound k) :=
      Set.prod_mono (Set.Icc_subset_Icc (by linarith) hmk) (Set.Icc_subset_Icc (by linarith) hmk)
    rw [← Set.inter_eq_right.mpr hsub, ← Set.inter_assoc, stageUnion_succ_inter_box, ih]

/-- The total inductive edge set `Z = ⋃ n, Z_{\le n}` of the `K_s`-free topological graph. -/
def cliqueFreeEdgeSet (s : ℕ) : Set (ℝ × ℝ) :=
  ⋃ n : ℕ, stageUnion s n

private lemma stageUnion_subset_cliqueFreeEdgeSet (s n : ℕ) :
    stageUnion s n ⊆ cliqueFreeEdgeSet s :=
  Set.subset_iUnion _ n

private lemma cliqueFreeEdgeSet_inter_box (s n : ℕ) :
    cliqueFreeEdgeSet s ∩
      (Set.Icc (-stepBound n) (stepBound n) ×ˢ Set.Icc (-stepBound n) (stepBound n)) =
      stageUnion s n := by
  ext p
  simp only [cliqueFreeEdgeSet, Set.mem_inter_iff, Set.mem_iUnion]
  refine ⟨fun ⟨⟨k, hkp⟩, hpbox⟩ ↦ ?_, fun hp ↦ ⟨⟨n, hp⟩, stageUnion_subset_box s n hp⟩⟩
  have hmem : p ∈ stageUnion s (max n k) ∩
      (Set.Icc (-stepBound n) (stepBound n) ×ˢ Set.Icc (-stepBound n) (stepBound n)) :=
    ⟨stageUnion_mono s (le_max_right n k) hkp, hpbox⟩
  rwa [stageUnion_inter_box s (le_max_left n k)] at hmem

private lemma isClosed_cliqueFreeEdgeSet (s : ℕ) : IsClosed (cliqueFreeEdgeSet s) := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  rintro ⟨x, y⟩ hxy
  obtain ⟨n, hn⟩ := exists_lt_stepBound (max |x| |y|)
  refine ⟨(Set.Ioo (-stepBound n) (stepBound n) ×ˢ Set.Ioo (-stepBound n) (stepBound n)) \
      stageUnion s n, fun p hp hpZ ↦ hp.2 ?_,
      (isOpen_Ioo.prod isOpen_Ioo).sdiff (isClosed_stageUnion s n),
      ⟨⟨abs_lt.mp (lt_of_le_of_lt (le_max_left _ _) hn),
        abs_lt.mp (lt_of_le_of_lt (le_max_right _ _) hn)⟩,
        fun hmem ↦ hxy (stageUnion_subset_cliqueFreeEdgeSet s n hmem)⟩⟩
  rw [← cliqueFreeEdgeSet_inter_box s n]
  exact ⟨hpZ, Set.Ioo_subset_Icc_self hp.1.1, Set.Ioo_subset_Icc_self hp.1.2⟩

private lemma cliqueFreeEdgeSet_symm (s : ℕ) :
    ∀ ⦃x y : ℝ⦄, (x, y) ∈ cliqueFreeEdgeSet s → (y, x) ∈ cliqueFreeEdgeSet s := by
  intro x y hxy
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hxy
  exact Set.mem_iUnion.mpr ⟨n, stageUnion_symm s n hn⟩

private lemma cliqueFreeEdgeSet_loopless (s : ℕ) (x : ℝ) : (x, x) ∉ cliqueFreeEdgeSet s := by
  intro hxx
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hxx
  exact stageUnion_loopless s n x hn

private lemma cliqueFreeEdgeSet_nonempty_interior (s : ℕ) :
    (interior (cliqueFreeEdgeSet s)).Nonempty := by
  have hsub : Set.Ioo (1 : ℝ) 2 ×ˢ Set.Ioo (3 : ℝ) 4 ⊆ cliqueFreeEdgeSet s := fun p hp ↦
    stageUnion_subset_cliqueFreeEdgeSet s 0
      (Or.inl ⟨Set.Ioo_subset_Icc_self hp.1, Set.Ioo_subset_Icc_self hp.2⟩)
  have hopen : IsOpen (Set.Ioo (1 : ℝ) 2 ×ˢ Set.Ioo (3 : ℝ) 4) := isOpen_Ioo.prod isOpen_Ioo
  refine ⟨((3 / 2 : ℝ), (7 / 2 : ℝ)), interior_mono hsub ?_⟩
  rw [hopen.interior_eq]
  exact ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩

private lemma baseEdgeSet_cliqueFree {s : ℕ} (hs : 3 ≤ s) :
    (SimpleGraph.fromRel fun x y ↦ (x, y) ∈ baseEdgeSet).CliqueFree s := by
  intro K hK
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ :=
    Finset.two_lt_card.mp (by rw [hK.card_eq]; omega)
  have hadj : ∀ u ∈ K, ∀ v ∈ K, u ≠ v → (u, v) ∈ baseEdgeSet := fun u hu v hv huv ↦ by
    have h := hK.isClique hu hv huv
    rw [SimpleGraph.fromRel_adj] at h
    exact h.2.elim id fun h' ↦ baseEdgeSet_symm h'
  rcases hadj a ha b hb hab with ⟨⟨_, ha2⟩, ⟨hb3, _⟩⟩ | ⟨⟨ha3, _⟩, ⟨_, hb2⟩⟩ <;>
    rcases hadj a ha c hc hac with ⟨⟨_, _⟩, ⟨hc3, _⟩⟩ | ⟨⟨_, _⟩, ⟨_, hc2⟩⟩ <;>
    rcases hadj b hb c hc hbc with ⟨⟨_, hb2'⟩, ⟨_, hc4⟩⟩ | ⟨⟨hb3', _⟩, ⟨_, hc2'⟩⟩ <;>
    linarith

private lemma stageUnion_cliqueFree {s : ℕ} (hs : 3 ≤ s) (n : ℕ) :
    (SimpleGraph.fromRel fun x y ↦ (x, y) ∈ stageUnion s n).CliqueFree s := by
  classical
  induction n with
  | zero => exact baseEdgeSet_cliqueFree hs
  | succ n ih =>
    let Gn := SimpleGraph.fromRel fun x y ↦ (x, y) ∈ stageUnion s n
    let W := intervalUnion (patternEnum n).1
    by_cases hcf : (Gn.induce W).CliqueFree (s - 1)
    · have hstage : stageUnion s (n + 1) = stageUnion s n ∪
          ((Set.Icc (stepLow n) (stepLow n + 1) ×ˢ W) ∪
            (W ×ˢ Set.Icc (stepLow n) (stepLow n + 1))) := by
        dsimp [stageUnion]; exact ite_eq_left_iff.mpr fun h ↦ (h hcf).elim
      intro K hK
      let I : Set ℝ := Set.Icc (stepLow n) (stepLow n + 1)
      let KI : Finset ℝ := K.filter (· ∈ I)
      have hEdge : ∀ u ∈ K, ∀ v ∈ K, u ≠ v → (u, v) ∈ stageUnion s (n + 1) :=
        fun u hu v hv huv ↦
          ((SimpleGraph.fromRel_adj _ _ _).mp (hK.isClique hu hv huv)).2.elim
            id (stageUnion_symm s (n + 1) ·)
      have hdisjIW : ∀ w ∈ W, w ∉ I := fun w hwW hwI ↦ by
        linarith [(abs_le.mp (abs_le_listMaxAbs_of_mem_intervalUnion hwW)).2, hwI.1,
          listMaxAbs_fst_add_two_le_stepLow n]
      have hKI_le : KI.card ≤ 1 := Finset.card_le_one.mpr fun u hu v hv ↦ by
        by_contra huv
        have hmem := hEdge u (Finset.mem_filter.mp hu).1 v (Finset.mem_filter.mp hv).1 huv
        rw [hstage] at hmem
        rcases hmem with hst | (⟨_, hvW⟩ | ⟨huW, _⟩)
        · linarith [(Finset.mem_filter.mp hu).2.1, (stageUnion_subset_box s n hst).1.2,
            stepBound_add_one_le_stepLow n]
        · exact hdisjIW v hvW (Finset.mem_filter.mp hv).2
        · exact hdisjIW u huW (Finset.mem_filter.mp hu).2
      have hcl_sub : ∀ T : Finset ℝ, (∀ u ∈ T, u ∈ K) → (∀ u ∈ T, u ∉ I) →
          Gn.IsClique (T : Set ℝ) := fun T hTK hTnI u hu v hv huv ↦ by
        have hmem := hEdge u (hTK u hu) v (hTK v hv) huv
        rw [hstage] at hmem
        rcases hmem with hst | (⟨huI, _⟩ | ⟨_, hvI⟩)
        · rw [SimpleGraph.fromRel_adj]; exact ⟨huv, Or.inl hst⟩
        · exact (hTnI u hu huI).elim
        · exact (hTnI v hv hvI).elim
      by_cases hKIne : KI.Nonempty
      · obtain ⟨z, hzKI⟩ := hKIne
        have hzK : z ∈ K := (Finset.mem_filter.mp hzKI).1
        have hzI : z ∈ I := (Finset.mem_filter.mp hzKI).2
        let K' : Finset ℝ := K.erase z
        have hK'nI : ∀ w ∈ K', w ∉ I := fun w hwK' hwI ↦
          (Finset.ne_of_mem_erase hwK') (Finset.card_le_one.mp hKI_le w
            (Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hwK', hwI⟩) z hzKI)
        have hK'W : ∀ w ∈ K', w ∈ W := fun w hwK' ↦ by
          have hzw := hEdge z hzK w (Finset.mem_of_mem_erase hwK')
            (Finset.ne_of_mem_erase hwK').symm
          rw [hstage] at hzw
          rcases hzw with hst | (⟨_, hwW⟩ | ⟨hzW, _⟩)
          · exfalso; linarith [hzI.1, (stageUnion_subset_box s n hst).1.2,
              stepBound_add_one_le_stepLow n]
          · exact hwW
          · exact (hdisjIW z hzW hzI).elim
        exact (induce_cliqueFree_iff_forall_isNClique Gn W (s - 1)).mp hcf K' hK'W
          ⟨hcl_sub K' (fun _ hu ↦ Finset.mem_of_mem_erase hu) hK'nI,
            by rw [Finset.card_erase_of_mem hzK, hK.card_eq]⟩
      · exact ih K ⟨hcl_sub K (fun _ h ↦ h)
          (fun u huK huI ↦ hKIne ⟨u, Finset.mem_filter.mpr ⟨huK, huI⟩⟩), hK.card_eq⟩
    · have hstage : stageUnion s (n + 1) = stageUnion s n := by
        dsimp [stageUnion]; exact ite_eq_right_iff.mpr fun h ↦ (hcf h).elim
      exact fun K hK ↦ ih K (by simpa only [Gn, hstage] using hK)

end CliqueFreeConstruction

open CliqueFreeConstruction

/-- The topological `K_s`-free universal graph on `ℝ` (`3 ≤ s`) constructed in Section 3.2
(using the off-diagonal base rectangle `[1, 2] × [3, 4]`). -/
def cliqueFreeTopGraph (s : ℕ) (_hs : 3 ≤ s) : TopologicalGraph ℝ where
  edgeSet := cliqueFreeEdgeSet s
  isClosed_edgeSet := isClosed_cliqueFreeEdgeSet s
  nonempty_interior := cliqueFreeEdgeSet_nonempty_interior s
  symm := cliqueFreeEdgeSet_symm s
  loopless := cliqueFreeEdgeSet_loopless s

/-- Definitional formula for the edge set of `cliqueFreeTopGraph`. -/
theorem cliqueFreeTopGraph_edgeSet_def (s : ℕ) (hs : 3 ≤ s) :
    (cliqueFreeTopGraph s hs).edgeSet = cliqueFreeEdgeSet s := by rfl

private lemma cliqueFreeTopGraph_cliqueFree (s : ℕ) (hs : 3 ≤ s) :
    (cliqueFreeTopGraph s hs).toSimpleGraph.CliqueFree s := by
  intro K hK
  have hKne : K.Nonempty := Finset.card_pos.mp (by rw [hK.card_eq]; omega)
  obtain ⟨N, hRN⟩ := exists_lt_stepBound (K.sup' hKne fun u ↦ |u|)
  have hN : ∀ u ∈ K, u ∈ Set.Icc (-stepBound N) (stepBound N) := fun u hu ↦
    abs_le.mp (le_of_lt (lt_of_le_of_lt (Finset.le_sup' (fun v : ℝ ↦ |v|) hu) hRN))
  have hKn : (SimpleGraph.fromRel fun x y ↦ (x, y) ∈ stageUnion s N).IsNClique s K := by
    refine ⟨fun u hu v hv huv ↦ ?_, hK.card_eq⟩
    have hadj := hK.isClique hu hv huv
    rw [TopologicalGraph.toSimpleGraph_adj, cliqueFreeTopGraph_edgeSet_def] at hadj
    have hst : (u, v) ∈ stageUnion s N := by
      rw [← cliqueFreeEdgeSet_inter_box s N]
      exact ⟨hadj, hN u hu, hN v hv⟩
    rw [SimpleGraph.fromRel_adj]
    exact ⟨huv, Or.inl hst⟩
  exact stageUnion_cliqueFree hs N K hKn

private lemma exists_rat_interval_within (u : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ p : ℚ × ℚ, u ∈ Set.Icc (p.1 : ℝ) (p.2 : ℝ) ∧
      Set.Icc (p.1 : ℝ) (p.2 : ℝ) ⊆ Set.Icc (u - δ) (u + δ) := by
  obtain ⟨a, _, ha2⟩ := exists_rat_btwn (sub_lt_self u hδ)
  obtain ⟨b, hb1, _⟩ := exists_rat_btwn (lt_add_of_pos_right u hδ)
  exact ⟨(a, b), ⟨le_of_lt ha2, le_of_lt hb1⟩,
    fun _ hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩⟩

private lemma exists_delta_for_finsets {s : ℕ} (S : Finset ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ (∀ u ∈ S, ∀ v ∈ S, u ≠ v → 3 * δ ≤ |u - v|) ∧
      (∀ u ∈ S, ∀ v ∈ S, (u, v) ∉ cliqueFreeEdgeSet s →
        ∀ u' ∈ Set.Icc (u - δ) (u + δ), ∀ v' ∈ Set.Icc (v - δ) (v + δ),
          (u', v') ∉ cliqueFreeEdgeSet s) := by
  classical
  let Z := cliqueFreeEdgeSet s
  have hp_ex : ∀ p : ℝ × ℝ, ∃ d : ℝ, 0 < d ∧ (p.1 ≠ p.2 → 3 * d ≤ |p.1 - p.2|) ∧
      (p ∉ Z → ∀ u' ∈ Set.Icc (p.1 - d) (p.1 + d), ∀ v' ∈ Set.Icc (p.2 - d) (p.2 + d),
        (u', v') ∉ Z) := by
    intro p
    by_cases hpZ : p ∈ Z
    · by_cases hne : p.1 = p.2
      · exact ⟨1, one_pos, fun h ↦ (h hne).elim, fun h ↦ (h hpZ).elim⟩
      · exact ⟨|p.1 - p.2| / 3, div_pos (abs_pos.mpr (sub_ne_zero.mpr hne)) (by norm_num),
          fun _ ↦ by linarith, fun h ↦ (h hpZ).elim⟩
    · obtain ⟨r, hr0, hrball⟩ :=
        Metric.isOpen_iff.mp (isClosed_cliqueFreeEdgeSet s).isOpen_compl p hpZ
      let d : ℝ := if p.1 = p.2 then r / 2 else min (r / 2) (|p.1 - p.2| / 3)
      have hd : 0 < d := by
        dsimp [d]; split_ifs with h
        · exact half_pos hr0
        · exact lt_min (half_pos hr0) (div_pos (abs_pos.mpr (sub_ne_zero.mpr h)) (by norm_num))
      refine ⟨d, hd, fun hne ↦ ?_, fun _ u' hu' v' hv' ↦ ?_⟩
      · dsimp [d]; rw [ite_eq_right_iff.mpr fun h ↦ (hne h).elim]
        linarith [min_le_right (r / 2) (|p.1 - p.2| / 3)]
      · have hd_le : d ≤ r / 2 := by
          dsimp [d]; split_ifs
          · exact le_rfl
          · exact min_le_left _ _
        have hdr : d < r := by linarith [half_lt_self hr0]
        exact hrball (Metric.mem_ball.mpr (by
          rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
          exact max_lt (abs_lt.mpr ⟨by linarith [hu'.1], by linarith [hu'.2]⟩)
            (abs_lt.mpr ⟨by linarith [hv'.1], by linarith [hv'.2]⟩)))
  let f : ℝ × ℝ → ℝ := fun p ↦ (hp_ex p).choose
  let δ : ℝ := (insert 1 ((S ×ˢ S).image f)).inf' (Finset.insert_nonempty _ _) id
  have hδ0 : 0 < δ := (Finset.lt_inf'_iff _).mpr fun y hy ↦ by
    rcases Finset.mem_insert.mp hy with rfl | hyim
    · exact one_pos
    · obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hyim; exact (hp_ex p).choose_spec.1
  have hδ_le : ∀ u ∈ S, ∀ v ∈ S, δ ≤ f (u, v) := fun u hu v hv ↦ Finset.inf'_le id
    (Finset.mem_insert_of_mem (Finset.mem_image_of_mem f (Finset.mem_product.mpr ⟨hu, hv⟩)))
  refine ⟨δ, hδ0, fun u hu v hv huv ↦
      by linarith [(hp_ex (u, v)).choose_spec.2.1 huv, hδ_le u hu v hv],
    fun u hu v hv huv u' hu' v' hv' ↦ ?_⟩
  have hle := hδ_le u hu v hv
  exact (hp_ex (u, v)).choose_spec.2.2 huv
    u' ⟨by linarith [hu'.1], by linarith [hu'.2]⟩ v' ⟨by linarith [hv'.1], by linarith [hv'.2]⟩

/-- `cliqueFreeTopGraph s hs` is topologically `s`-clique-free universal for every `s ≥ 3`. -/
theorem cliqueFreeTopGraph_isTopologicallyCliqueFreeUniversal (s : ℕ) (hs : 3 ≤ s) :
    (cliqueFreeTopGraph s hs).IsTopologicallyCliqueFreeUniversal s := by
  classical
  rw [TopologicalGraph.isTopologicallyCliqueFreeUniversal_iff]
  refine ⟨cliqueFreeTopGraph_cliqueFree s hs, fun A B hAB hAcf ↦ ?_⟩
  obtain ⟨δ, hδ, hsep, hclosed⟩ := exists_delta_for_finsets (s := s) (A ∪ B)
  let pat : ℝ → ℚ × ℚ := fun u ↦ (exists_rat_interval_within u hδ).choose
  have hpat_mem (u : ℝ) := (exists_rat_interval_within u hδ).choose_spec.1
  have hpat_sub (u : ℝ) := (exists_rat_interval_within u hδ).choose_spec.2
  let WL : List (ℚ × ℚ) := A.toList.map pat
  let BL : List (ℚ × ℚ) := B.toList.map pat
  obtain ⟨c, hc⟩ := exists_pair_patternEnum (WL, BL)
  let n : ℕ := Nat.pair c 0
  have hpat_n : patternEnum n = (WL, BL) := hc 0
  have hW_mem : ∀ w ∈ intervalUnion WL, ∃ x ∈ A, w ∈ Set.Icc (x - δ) (x + δ) := fun w hw ↦ by
    simp only [intervalUnion, Set.mem_iUnion, Set.mem_Icc, exists_prop] at hw
    obtain ⟨p, hp, hp1, hp2⟩ := hw; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
    exact ⟨x, Finset.mem_toList.mp hx, hpat_sub x ⟨hp1, hp2⟩⟩
  have hA_sub_W : ∀ x ∈ A, x ∈ intervalUnion WL := fun x hx ↦
    Set.mem_iUnion₂.mpr ⟨pat x, List.mem_map.mpr ⟨x, Finset.mem_toList.mpr hx, rfl⟩, hpat_mem x⟩
  have hB_not_W : ∀ y ∈ B, y ∉ intervalUnion WL := fun y hyB hyW ↦ by
    obtain ⟨x, hxA, hxI⟩ := hW_mem y hyW
    have hxy : x ≠ y := fun h ↦ Finset.disjoint_left.mp hAB hxA (h ▸ hyB)
    have hsep_xy := hsep x (Finset.mem_union_left B hxA) y (Finset.mem_union_right A hyB) hxy
    have habs : |x - y| ≤ δ := abs_le.mpr ⟨by linarith [hxI.2], by linarith [hxI.1]⟩
    linarith
  have hB_bound : ∀ y ∈ B, |y| ≤ listMaxAbs BL := fun y hyB ↦
    abs_le_listMaxAbs_of_mem_intervalUnion
      (Set.mem_iUnion₂.mpr ⟨pat y, List.mem_map.mpr ⟨y, Finset.mem_toList.mpr hyB, rfl⟩,
        hpat_mem y⟩)
  let Gn := SimpleGraph.fromRel fun x y ↦ (x, y) ∈ stageUnion s n
  have hWcf : (Gn.induce (intervalUnion (patternEnum n).1)).CliqueFree (s - 1) := by
    rw [hpat_n, induce_cliqueFree_iff_forall_isNClique]
    intro K hKW hK
    let φ : ℝ → ℝ := fun w ↦ if h : ∃ x ∈ A, w ∈ Set.Icc (x - δ) (x + δ) then h.choose else 0
    have hφ_mem : ∀ w ∈ K, φ w ∈ A ∧ w ∈ Set.Icc (φ w - δ) (φ w + δ) := fun w hw ↦ by
      have hex := hW_mem w (hKW hw); simp only [φ, hex, ↓reduceDIte]; exact hex.choose_spec
    have hφ_inj : Set.InjOn φ (K : Set ℝ) := fun w₁ hw₁ w₂ hw₂ heq ↦ by
      by_contra hne
      have hadj := hK.isClique hw₁ hw₂ hne; rw [SimpleGraph.fromRel_adj] at hadj
      have hmemZ := stageUnion_subset_cliqueFreeEdgeSet s n
        (hadj.2.elim id fun h' ↦ stageUnion_symm s n h')
      have h1 := hφ_mem w₁ hw₁; have h2 := hφ_mem w₂ hw₂; rw [heq] at h1
      exact hclosed (φ w₂) (Finset.mem_union_left B h2.1) (φ w₂) (Finset.mem_union_left B h2.1)
        (cliqueFreeEdgeSet_loopless s (φ w₂)) w₁ h1.2 w₂ h2.2 hmemZ
    let A₀ : Finset ℝ := K.image φ
    have hA₀sub : (A₀ : Set ℝ) ⊆ A := fun x hx ↦ by
      obtain ⟨w, hwK, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx); exact (hφ_mem w hwK).1
    have hA₀cl : (cliqueFreeTopGraph s hs).toSimpleGraph.IsClique (A₀ : Set ℝ) := by
      intro x₁ hx₁ x₂ hx₂ hxne
      obtain ⟨w₁, hw₁, rfl⟩ := Finset.mem_image.mp hx₁
      obtain ⟨w₂, hw₂, rfl⟩ := Finset.mem_image.mp hx₂
      have hadj := hK.isClique hw₁ hw₂ (fun h ↦ hxne (congrArg φ h))
      rw [SimpleGraph.fromRel_adj] at hadj
      have hmemZ := stageUnion_subset_cliqueFreeEdgeSet s n
        (hadj.2.elim id fun h' ↦ stageUnion_symm s n h')
      have h1 := hφ_mem w₁ hw₁; have h2 := hφ_mem w₂ hw₂
      rw [TopologicalGraph.toSimpleGraph_adj, cliqueFreeTopGraph_edgeSet_def]
      by_contra hnot
      exact hclosed (φ w₁) (Finset.mem_union_left B h1.1) (φ w₂) (Finset.mem_union_left B h2.1)
        hnot w₁ h1.2 w₂ h2.2 hmemZ
    exact (induce_cliqueFree_iff_forall_isNClique _ _ _).mp hAcf A₀ hA₀sub
      ⟨hA₀cl, by rw [Finset.card_image_of_injOn hφ_inj, hK.card_eq]⟩
  have hwin_sub : Set.Ioo (stepLow n) (stepLow n + 1) ⊆
      (cliqueFreeTopGraph s hs).commonWindow A B := by
    intro z hz
    rw [TopologicalGraph.mem_commonWindow, cliqueFreeTopGraph_edgeSet_def]
    have hstage : stageUnion s (n + 1) = stageUnion s n ∪
        ((Set.Icc (stepLow n) (stepLow n + 1) ×ˢ intervalUnion (patternEnum n).1) ∪
          (intervalUnion (patternEnum n).1 ×ˢ Set.Icc (stepLow n) (stepLow n + 1))) := by
      dsimp [stageUnion]
      exact ite_eq_left_iff.mpr fun h ↦ (h hWcf).elim
    constructor
    · intro x hxA
      refine stageUnion_subset_cliqueFreeEdgeSet s (n + 1) ?_
      rw [hstage, hpat_n]
      exact Or.inr (Or.inr ⟨hA_sub_W x hxA, Set.Ioo_subset_Icc_self hz⟩)
    · intro y hyB hyz
      obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hyz
      have hL := listMaxAbs_snd_add_two_le_stepLow n
      rw [hpat_n] at hL
      have hb := hB_bound y hyB
      have hnot_np1 : (y, z) ∉ stageUnion s (n + 1) := by
        rw [hstage, hpat_n]
        rintro (hst | (⟨hyI, _⟩ | ⟨hyW, _⟩))
        · linarith [hz.1, (stageUnion_subset_box s n hst).2.2, stepBound_add_one_le_stepLow n]
        · linarith [(abs_le.mp hb).2, hyI.1]
        · exact hB_not_W y hyB hyW
      rcases le_or_gt m (n + 1) with hle | hgt
      · exact hnot_np1 (stageUnion_mono s hle hm)
      · have h5 : (5 : ℝ) ≤ stepBound n := by
          linarith [stepBound_mono (Nat.zero_le n), show stepBound 0 = 5 from rfl]
        have hL0 := stepBound_add_one_le_stepLow n
        have hbox : (y, z) ∈ Set.Icc (-stepBound (n + 1)) (stepBound (n + 1)) ×ˢ
            Set.Icc (-stepBound (n + 1)) (stepBound (n + 1)) := by
          rw [stepBound_succ]
          exact ⟨abs_le.mp (by linarith [(abs_le.mp hb).1, (abs_le.mp hb).2]),
            ⟨by linarith [hz.1], by linarith [hz.2]⟩⟩
        have hm' : (y, z) ∈ stageUnion s (n + 1) := by
          rw [← stageUnion_inter_box s (le_of_lt hgt)]
          exact ⟨hm, hbox⟩
        exact hnot_np1 hm'
  refine ⟨stepLow n + 1 / 2, interior_mono hwin_sub ?_⟩
  rw [isOpen_Ioo.interior_eq]
  exact ⟨by linarith, by linarith⟩

/-- Explicit off-diagonal rectangle `(5/4, 7/4) × (13/4, 15/4)` inside `cliqueFreeTopGraph s hs`,
showing two disjoint open intervals with no internal edges and complete bipartite edges between
them (matching the corrected base `Z_0 = ([1, 2] × [3, 4]) ∪ ([3, 4] × [1, 2])`). -/
theorem cliqueFreeTopGraph_rect (s : ℕ) (hs : 3 ≤ s) :
    Set.Ioo (5 / 4 : ℝ) (7 / 4) ×ˢ Set.Ioo (13 / 4 : ℝ) (15 / 4) ⊆
      (cliqueFreeTopGraph s hs).edgeSet ∧
    (Set.Ioo (5 / 4 : ℝ) (7 / 4) ×ˢ Set.Ioo (5 / 4 : ℝ) (7 / 4)) ∩
      (cliqueFreeTopGraph s hs).edgeSet = ∅ ∧
    (Set.Ioo (13 / 4 : ℝ) (15 / 4) ×ˢ Set.Ioo (13 / 4 : ℝ) (15 / 4)) ∩
      (cliqueFreeTopGraph s hs).edgeSet = ∅ := by
  have hinter : cliqueFreeEdgeSet s ∩
      (Set.Icc (-5 : ℝ) 5 ×ˢ Set.Icc (-5 : ℝ) 5) = baseEdgeSet := by
    have h0 := cliqueFreeEdgeSet_inter_box s 0
    rwa [show stepBound 0 = 5 from rfl, stageUnion_zero] at h0
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨x, y⟩ ⟨hx, hy⟩
    rw [cliqueFreeTopGraph_edgeSet_def]
    exact stageUnion_subset_cliqueFreeEdgeSet s 0
      (Or.inl ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩,
        ⟨by linarith [hy.1], by linarith [hy.2]⟩⟩)
  · refine Set.eq_empty_iff_forall_notMem.mpr fun ⟨x, y⟩ ⟨⟨hx, hy⟩, hxy⟩ ↦ ?_
    rw [cliqueFreeTopGraph_edgeSet_def] at hxy
    have hb : (x, y) ∈ baseEdgeSet := hinter ▸
      ⟨hxy, ⟨by linarith [hx.1], by linarith [hx.2]⟩, ⟨by linarith [hy.1], by linarith [hy.2]⟩⟩
    rcases hb with ⟨_, ⟨hy3, _⟩⟩ | ⟨⟨hx3, _⟩, _⟩ <;> linarith [hx.2, hy.2]
  · refine Set.eq_empty_iff_forall_notMem.mpr fun ⟨x, y⟩ ⟨⟨hx, hy⟩, hxy⟩ ↦ ?_
    rw [cliqueFreeTopGraph_edgeSet_def] at hxy
    have hb : (x, y) ∈ baseEdgeSet := hinter ▸
      ⟨hxy, ⟨by linarith [hx.1], by linarith [hx.2]⟩, ⟨by linarith [hy.1], by linarith [hy.2]⟩⟩
    rcases hb with ⟨⟨_, hx2⟩, _⟩ | ⟨_, ⟨_, hy2⟩⟩ <;> linarith [hx.1, hy.1]

/-- For every `s > 3`, there exists a topologically `s`-clique-free universal graph on `ℝ`
(Theorem 5, Part 2). -/
theorem theorem5_part2_exists :
    ∀ s : ℕ, 3 < s → ∃ T : TopologicalGraph ℝ, T.IsTopologicallyCliqueFreeUniversal s :=
  fun s hs ↦ ⟨cliqueFreeTopGraph s (by omega),
    cliqueFreeTopGraph_isTopologicallyCliqueFreeUniversal s (by omega)⟩

end Existence

/-! ### 3. Gaussian `K_s`-Free Universal Measure -/

section GaussianMeasure

private lemma measurableSet_simpleGraph_adj (u v : ℕ) :
    MeasurableSet {G : SimpleGraph ℕ | G.Adj u v} := by
  have heq : {G : SimpleGraph ℕ | G.Adj u v} =
      (fun G : SimpleGraph ℕ ↦ G.Adj u v) ⁻¹' {True} := by ext G; simp
  rw [heq]
  exact (MeasurableSet.singleton True).preimage
    (SimpleGraph.measurable_iff_adj.1 measurable_id u v)

private lemma measurableSet_simpleGraph_isNClique (k : ℕ) (K : Finset ℕ) :
    MeasurableSet {G : SimpleGraph ℕ | G.IsNClique k K} := by
  classical
  have heq : {G : SimpleGraph ℕ | G.IsNClique k K} = {G : SimpleGraph ℕ | K.card = k} ∩
      (⋂ u ∈ K, ⋂ v ∈ K, if u = v then Set.univ else {G : SimpleGraph ℕ | G.Adj u v}) := by
    ext G
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, SimpleGraph.isNClique_iff,
      SimpleGraph.isClique_iff]
    refine ⟨fun ⟨hcl, hc⟩ ↦ ⟨hc, fun u hu v hv ↦ ?_⟩, fun ⟨hc, hm⟩ ↦ ⟨fun u hu v hv huv ↦ ?_, hc⟩⟩
    · split_ifs with huv <;> first | trivial | exact hcl hu hv huv
    · have h := hm u hu v hv; rwa [ite_eq_right_iff.mpr fun h' ↦ (huv h').elim] at h
  rw [heq]
  refine (MeasurableSet.const _).inter (Finset.measurableSet_biInter K fun u _ ↦
    Finset.measurableSet_biInter K fun v _ ↦ ?_)
  split_ifs <;> first | exact MeasurableSet.univ | exact measurableSet_simpleGraph_adj u v

private lemma measurableSet_simpleGraph_cliqueFree (k : ℕ) :
    MeasurableSet {G : SimpleGraph ℕ | G.CliqueFree k} := by
  rw [show {G : SimpleGraph ℕ | G.CliqueFree k} =
      (⋃ K : Finset ℕ, {G : SimpleGraph ℕ | G.IsNClique k K})ᶜ by
    ext G; simp [SimpleGraph.CliqueFree]]
  exact (MeasurableSet.iUnion fun K ↦ measurableSet_simpleGraph_isNClique k K).compl

private lemma measurableSet_simpleGraph_induce_cliqueFree (A : Finset ℕ) (k : ℕ) :
    MeasurableSet {G : SimpleGraph ℕ | (G.induce A).CliqueFree k} := by
  classical
  have heq : {G : SimpleGraph ℕ | (G.induce A).CliqueFree k} = (⋃ K : Finset ℕ,
      if (K : Set ℕ) ⊆ A then {G : SimpleGraph ℕ | G.IsNClique k K} else ∅)ᶜ := by
    ext G
    simp only [Set.mem_compl_iff, Set.mem_iUnion, Set.mem_ofPred_eq, not_exists,
      induce_cliqueFree_iff_forall_isNClique]
    exact forall_congr' fun K ↦ by
      split_ifs with hKA <;> first | exact ⟨fun h hK ↦ h hKA hK, fun h _ hK ↦ h hK⟩ | simp [hKA]
  rw [heq]
  refine (MeasurableSet.iUnion fun K ↦ ?_).compl
  split_ifs <;> first | exact measurableSet_simpleGraph_isNClique k K | exact MeasurableSet.empty

private lemma measurableSet_simpleGraph_isCountablyUniversalCliqueFree {s : ℕ} (hs : 3 ≤ s) :
    MeasurableSet {G : SimpleGraph ℕ | G.IsCountablyUniversalCliqueFree s} := by
  classical
  have heq : {G : SimpleGraph ℕ | G.IsCountablyUniversalCliqueFree s} =
      {G : SimpleGraph ℕ | G.CliqueFree s} ∩ (⋂ A : Finset ℕ, ⋂ B : Finset ℕ,
        if Disjoint A B then {G : SimpleGraph ℕ | (G.induce A).CliqueFree (s - 1)}ᶜ ∪
          ⋃ z : ℕ, (if z ∈ B then ∅ else
            (⋂ u ∈ A, {G : SimpleGraph ℕ | G.Adj z u}) ∩
              (⋂ w ∈ B, {G : SimpleGraph ℕ | G.Adj z w}ᶜ))
        else Set.univ) := by
    ext G
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter]
    constructor
    · intro hU
      have hcf := (SimpleGraph.isCountablyUniversalCliqueFree_iff.mp hU).1
      rw [SimpleGraph.isCountablyUniversalCliqueFree_iff_hasCliqueFreeExtensionProperty hs hcf]
        at hU
      refine ⟨hcf, fun A B ↦ ?_⟩
      split_ifs with hAB
      · rw [Set.mem_union, Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_iUnion,
          or_iff_not_imp_left]
        intro hAcf; rw [not_not] at hAcf
        obtain ⟨z, hzB, hzA, hzBn⟩ :=
          SimpleGraph.hasCliqueFreeExtensionProperty_def.mp hU A B hAB hAcf
        refine ⟨z, ?_⟩; rw [ite_eq_right_iff.mpr fun h ↦ (hzB h).elim]
        exact ⟨Set.mem_iInter₂.mpr hzA, Set.mem_iInter₂.mpr hzBn⟩
      · trivial
    · rintro ⟨hcf, hExt⟩
      rw [SimpleGraph.isCountablyUniversalCliqueFree_iff_hasCliqueFreeExtensionProperty hs hcf,
        SimpleGraph.hasCliqueFreeExtensionProperty_def]
      intro A B hAB hAcf
      have hAB' := hExt A B
      rw [ite_eq_left_iff.mpr fun h ↦ (h hAB).elim,
        Set.mem_union, Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_iUnion] at hAB'
      rcases hAB' with hnot | ⟨z, hz⟩
      · exact (hnot hAcf).elim
      · by_cases hzB : z ∈ B
        · simp [hzB] at hz
        · rw [ite_eq_right_iff.mpr fun h ↦ (hzB h).elim] at hz
          exact ⟨z, hzB, Set.mem_iInter₂.mp hz.1, Set.mem_iInter₂.mp hz.2⟩
  rw [heq]
  refine (measurableSet_simpleGraph_cliqueFree s).inter
    (MeasurableSet.iInter fun A ↦ MeasurableSet.iInter fun B ↦ ?_)
  split_ifs
  · refine (measurableSet_simpleGraph_induce_cliqueFree A (s - 1)).compl.union
      (MeasurableSet.iUnion fun z ↦ ?_)
    split_ifs
    · exact MeasurableSet.empty
    · exact (Finset.measurableSet_biInter A fun u _ ↦ measurableSet_simpleGraph_adj z u).inter
        (Finset.measurableSet_biInter B fun w _ ↦ (measurableSet_simpleGraph_adj z w).compl)
  · exact MeasurableSet.univ

private lemma ae_denseRange_infinitePi {X : Type*} [TopologicalSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] (m : Measure X)
    [IsProbabilityMeasure m] [Measure.IsOpenPosMeasure m] :
    ∀ᵐ x ∂(Measure.infinitePi fun _ : ℕ ↦ m), DenseRange x := by
  obtain ⟨b, hb_count, hb_nemp, hb_basis⟩ := TopologicalSpace.exists_countable_basis X
  have hhit : ∀ U ∈ b, ∀ᵐ x ∂(Measure.infinitePi fun _ : ℕ ↦ m), ∃ n : ℕ, x n ∈ U := by
    intro U hUb
    have hUo : IsOpen U := hb_basis.isOpen hUb
    have hm_pos : 0 < m U :=
      hUo.measure_pos m (Set.nonempty_iff_ne_empty.mpr fun he ↦ hb_nemp (he ▸ hUb))
    have hmc_lt : m Uᶜ < 1 := by
      rw [measure_compl hUo.measurableSet (measure_ne_top m U), measure_univ]
      exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hm_pos.ne'
    have hS0 : (Measure.infinitePi fun _ : ℕ ↦ m) {x : ℕ → X | ∀ n : ℕ, x n ∉ U} = 0 := by
      have hle : ∀ N : ℕ,
          (Measure.infinitePi fun _ : ℕ ↦ m) {x : ℕ → X | ∀ n : ℕ, x n ∉ U} ≤ (m Uᶜ) ^ N :=
        fun N ↦ calc
          (Measure.infinitePi fun _ : ℕ ↦ m) {x : ℕ → X | ∀ n : ℕ, x n ∉ U}
            ≤ (Measure.infinitePi fun _ : ℕ ↦ m) (Set.pi (Finset.range N) fun _ ↦ Uᶜ) :=
              measure_mono fun x hx n _ ↦ hx n
          _ = (m Uᶜ) ^ N := by
              rw [Measure.infinitePi_pi _ fun _ _ ↦ hUo.measurableSet.compl]; simp
      exact le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds
        (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hmc_lt) (Filter.Eventually.of_forall hle))
        bot_le
    rw [ae_iff]
    convert hS0 using 2
    ext x; simp
  have : Countable {U : Set X // U ∈ b} := hb_count.to_subtype
  refine (ae_all_iff.mpr fun U : {U : Set X // U ∈ b} ↦ hhit U.1 U.2).mono fun x hx ↦
    hb_basis.dense_iff.mpr fun U hUb _ ↦ ?_
  obtain ⟨n, hn⟩ := hx ⟨U, hUb⟩
  exact ⟨x n, hn, Set.mem_range_self n⟩

private lemma toMeasurableGraph_isCliqueFreeUniversal_of_top {X : Type*} [TopologicalSpace X]
    [PolishSpace X] [MeasurableSpace X] [BorelSpace X] (m : Measure X)
    [IsProbabilityMeasure m] [NullSingletonClass m] [Measure.IsOpenPosMeasure m]
    (T : TopologicalGraph X) {s : ℕ} (hs : 3 ≤ s)
    (hT : T.IsTopologicallyCliqueFreeUniversal s) :
    (T.toMeasurableGraph m).IsCliqueFreeUniversal s := by
  classical
  rw [TopologicalGraph.isTopologicallyCliqueFreeUniversal_iff] at hT
  rw [MeasurableGraph.isCliqueFreeUniversal_iff]
  refine ⟨?_, ?_⟩
  · rw [MeasurableGraph.isPure_iff_ae_nbrs]
    refine ⟨∅, MeasurableSet.empty, measure_empty, fun x _ y _ hae ↦ ?_⟩
    by_contra hne
    have hcf : (T.toSimpleGraph.induce ({x} : Finset X)).CliqueFree (s - 1) :=
      SimpleGraph.cliqueFree_of_card_lt (by simp; omega : Fintype.card ({x} : Finset X) < s - 1)
    obtain ⟨w, hw⟩ := hT.2 {x} {y} (Finset.disjoint_singleton.mpr hne) hcf
    have hUpos : 0 < m (interior (T.commonWindow {x} {y})) :=
      isOpen_interior.measure_pos m ⟨w, hw⟩
    have hUsub : interior (T.commonWindow {x} {y}) ⊆
        {z : X | z ∈ (T.toMeasurableGraph m).nbrs x ∧
          z ∉ (T.toMeasurableGraph m).nbrs y} := fun z hz ↦ by
      have hmem := interior_subset hz; rw [TopologicalGraph.mem_commonWindow] at hmem
      simp only [MeasurableGraph.mem_nbrs, TopologicalGraph.toMeasurableGraph_edgeSet,
        Set.mem_ofPred_eq]
      exact ⟨hmem.1 x (Finset.mem_singleton_self x), hmem.2 y (Finset.mem_singleton_self y)⟩
    have hnull : m {z : X | z ∈ (T.toMeasurableGraph m).nbrs x ∧
        z ∉ (T.toMeasurableGraph m).nbrs y} = 0 := by
      have hae' : ∀ᵐ z ∂m, ¬ (z ∈ (T.toMeasurableGraph m).nbrs x ∧
          z ∉ (T.toMeasurableGraph m).nbrs y) :=
        hae.mono fun z hz ⟨hx, hny⟩ ↦ hny (hz.mp hx)
      rw [ae_iff] at hae'; simpa only [not_not] using hae'
    exact (lt_of_lt_of_le hUpos (measure_mono hUsub)).ne' hnull
  · have hinj : ∀ᵐ x ∂(Measure.infinitePi fun _ : ℕ ↦ m), Function.Injective x := by
      have hall := ae_all_iff.mpr fun p : {q : ℕ × ℕ // q.1 ≠ q.2} ↦
        TauCeti.Probability.ae_eval_ne_eval_infinitePi (fun _ : ℕ ↦ m) p.2
      exact hall.mono fun x hx i j hij ↦ by by_contra hne; exact hx ⟨(i, j), hne⟩ hij
    filter_upwards [hinj, ae_denseRange_infinitePi m] with x hx_inj hx_dense
    rw [TopologicalGraph.toMeasurableGraph_edgeSet]
    have hGcf : (vertexMap T.edgeSet x).CliqueFree s := fun K hK ↦ by
      refine hT.1 (K.image x) ⟨fun u hu v hv huv ↦ ?_,
        by rw [Finset.card_image_of_injective _ hx_inj, hK.card_eq]⟩
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
      have hadj := hK.isClique hi hj (fun h ↦ huv (congrArg x h))
      rw [vertexMap_adj T.symm] at hadj; rw [TopologicalGraph.toSimpleGraph_adj]; exact hadj.2
    rw [SimpleGraph.isCountablyUniversalCliqueFree_iff_hasCliqueFreeExtensionProperty hs hGcf,
      SimpleGraph.hasCliqueFreeExtensionProperty_iff_unrestricted hs]
    intro A B hAB hAcf
    let A' : Finset X := A.image x
    let B' : Finset X := B.image x
    have hA'cf : (T.toSimpleGraph.induce A').CliqueFree (s - 1) := by
      rw [induce_cliqueFree_iff_forall_isNClique]
      intro K' hK'A' hK'
      let K : Finset ℕ := A.filter (fun i ↦ x i ∈ K')
      have hK_img : K.image x = K' := by
        ext u; simp only [Finset.mem_image, Finset.mem_filter, K]
        refine ⟨fun ⟨i, ⟨_, hiK'⟩, heq⟩ ↦ heq ▸ hiK', fun huK' ↦ ?_⟩
        obtain ⟨i, hiA, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp (hK'A' huK'))
        exact ⟨i, ⟨hiA, huK'⟩, rfl⟩
      have hKcl : (vertexMap T.edgeSet x).IsClique (K : Set ℕ) := fun i hi j hj hij ↦ by
        rw [vertexMap_adj T.symm]
        refine ⟨hij, ?_⟩
        have hadj := hK'.isClique (hK_img ▸ Finset.mem_image_of_mem x hi)
          (hK_img ▸ Finset.mem_image_of_mem x hj) (fun h ↦ hij (hx_inj h))
        rwa [TopologicalGraph.toSimpleGraph_adj] at hadj
      exact (induce_cliqueFree_iff_forall_isNClique _ _ _).mp hAcf K
        (fun i hi ↦ (Finset.mem_filter.mp (Finset.mem_coe.mp hi)).1)
        ⟨hKcl, by rw [← Finset.card_image_of_injective K hx_inj, hK_img, hK'.card_eq]⟩
    obtain ⟨w, hw⟩ := hT.2 A' B' ((Finset.disjoint_image hx_inj).mpr hAB) hA'cf
    obtain ⟨_, hy_int, z, rfl⟩ := hx_dense.inter_open_nonempty _ isOpen_interior ⟨w, hw⟩
    have hmem := interior_subset hy_int; rw [TopologicalGraph.mem_commonWindow] at hmem
    refine ⟨z, fun u huA ↦ ?_, fun v hvB hadj ↦ ?_⟩
    · have hadj' := hmem.1 (x u) (Finset.mem_image_of_mem x huA)
      rw [vertexMap_adj T.symm]; exact ⟨fun h ↦ T.loopless (x u) (h ▸ hadj'), T.symm hadj'⟩
    · rw [vertexMap_adj T.symm] at hadj
      exact hmem.2 (x v) (Finset.mem_image_of_mem x hvB) (T.symm hadj.2)

/-- The permutation-ergodic probability law on `SimpleGraph ℕ` obtained by vertex-randomizing
`cliqueFreeTopGraph s hs` with the standard Gaussian measure `gaussianReal 0 1`. -/
def cliqueFreeGaussianLaw (s : ℕ) (hs : 3 ≤ s) : Measure (SimpleGraph ℕ) :=
  (Measure.infinitePi fun _ : ℕ ↦ ProbabilityTheory.gaussianReal 0 1).map
    (vertexMap (cliqueFreeTopGraph s hs).edgeSet)

/-- Definitional formula for `cliqueFreeGaussianLaw`. -/
theorem cliqueFreeGaussianLaw_def (s : ℕ) (hs : 3 ≤ s) :
    cliqueFreeGaussianLaw s hs =
      (Measure.infinitePi fun _ : ℕ ↦ ProbabilityTheory.gaussianReal 0 1).map
        (vertexMap (cliqueFreeTopGraph s hs).edgeSet) := by rfl

/-- The standard Gaussian `gaussianReal 0 1` equips `cliqueFreeTopGraph s hs` with a `K_s`-free
universal measurable graph whose vertex randomization law is `cliqueFreeGaussianLaw s hs`. -/
theorem cliqueFreeTopGraph_gaussian_isCliqueFreeUniversal (s : ℕ) (hs : 3 ≤ s) :
    ∃ (_ : NullSingletonClass (ProbabilityTheory.gaussianReal 0 1))
      (_ : MeasureTheory.Measure.IsOpenPosMeasure (ProbabilityTheory.gaussianReal 0 1)),
      let M := (cliqueFreeTopGraph s hs).toMeasurableGraph
        (ProbabilityTheory.gaussianReal 0 1)
      M.IsCliqueFreeUniversal s ∧ M.vertexMeasure = cliqueFreeGaussianLaw s hs := by
  have hns : NullSingletonClass (ProbabilityTheory.gaussianReal 0 1) :=
    ProbabilityTheory.nullSingletonClass_gaussianReal one_ne_zero
  have hop : MeasureTheory.Measure.IsOpenPosMeasure (ProbabilityTheory.gaussianReal 0 1) :=
    (ProbabilityTheory.gaussianReal_absolutelyContinuous' 0 one_ne_zero).isOpenPosMeasure
  refine ⟨hns, hop, toMeasurableGraph_isCliqueFreeUniversal_of_top _ _ hs
    (cliqueFreeTopGraph_isTopologicallyCliqueFreeUniversal s hs), ?_⟩
  rw [MeasurableGraph.vertexMeasure_eq_map_infinitePi,
    TopologicalGraph.toMeasurableGraph_edgeSet, cliqueFreeGaussianLaw_def]

/-- For every `s ≥ 3`, `cliqueFreeGaussianLaw s hs` is permutation-ergodic and concentrated on
countably `s`-clique-free universal simple graphs (`main.tex:801-802`). -/
theorem gaussianCliqueFreeMeasure (s : ℕ) (hs : 3 ≤ s) :
    IsPermErgodic (cliqueFreeGaussianLaw s hs) ∧
      ∀ᵐ G ∂(cliqueFreeGaussianLaw s hs), G.IsCountablyUniversalCliqueFree s := by
  obtain ⟨hns, hop, hM, hlaw⟩ := cliqueFreeTopGraph_gaussian_isCliqueFreeUniversal s hs
  let M := (cliqueFreeTopGraph s hs).toMeasurableGraph (ProbabilityTheory.gaussianReal 0 1)
  have herg : IsPermErgodic M.vertexMeasure := by
    rw [MeasurableGraph.vertexMeasure_def]; exact isPermErgodic_infiniteSampleLaw M.toGraphon
  rw [hlaw] at herg; rw [MeasurableGraph.isCliqueFreeUniversal_iff] at hM
  have hae_pi : ∀ᵐ x ∂(Measure.infinitePi fun _ : ℕ ↦ ProbabilityTheory.gaussianReal 0 1),
      (vertexMap (cliqueFreeTopGraph s hs).edgeSet x).IsCountablyUniversalCliqueFree s := by
    simpa only [TopologicalGraph.toMeasurableGraph_edgeSet] using hM.2
  refine ⟨herg, ?_⟩
  rw [cliqueFreeGaussianLaw_def, ae_map_iff
    (measurable_vertexMap (cliqueFreeTopGraph s hs).isClosed_edgeSet.measurableSet).aemeasurable
    (measurableSet_simpleGraph_isCountablyUniversalCliqueFree hs)]
  exact hae_pi

end GaussianMeasure

/-! ### 4. Impossibility for Left-Invariant Topological Graphs on Compact Groups -/

section CompactGroup

/-- On any compact Polish topological group `G`, no left `G`-invariant topological graph can be
topologically universal or topologically `s`-clique-free universal for any `s ≥ 3`. -/
theorem no_leftGroupInvariant_topologicallyUniversal_of_compact
    {G : Type*} [TopologicalSpace G] [PolishSpace G] [CompactSpace G]
    [Group G] [IsTopologicalGroup G]
    (T : TopologicalGraph G) (hinv : T.IsLeftGroupInvariant (G := G)) :
    ¬ T.IsTopologicallyUniversal ∧
      ∀ s : ℕ, 3 ≤ s → ¬ T.IsTopologicallyCliqueFreeUniversal s := by
  rw [TopologicalGraph.isLeftGroupInvariant_iff] at hinv
  obtain ⟨⟨a, b⟩, hab⟩ := T.nonempty_interior
  obtain ⟨V₁, V₂, _, hV₂o, _, hbV₂, hprod⟩ := isOpen_prod_iff.mp isOpen_interior a b hab
  let U : Set G := (Homeomorph.mulLeft a) ⁻¹' V₂
  have hUo : IsOpen U := hV₂o.preimage (Homeomorph.mulLeft a).continuous
  have hUne : U.Nonempty := ⟨a⁻¹ * b, by
    change a * (a⁻¹ * b) ∈ V₂; simpa [mul_inv_cancel_left] using hbV₂⟩
  have hU_nbr : U ⊆ T.nbrs 1 := fun u hu ↦ by
    rw [TopologicalGraph.mem_nbrs]
    have hshift := (hinv a⁻¹ a (a * u)).mpr (interior_subset (hprod ⟨‹a ∈ V₁›, hu⟩))
    simpa only [smul_eq_mul, inv_mul_cancel, inv_mul_cancel_left] using hshift
  let W : G → Set G := fun g ↦ (Homeomorph.mulLeft g⁻¹) ⁻¹' U
  have hW_nbr : ∀ g : G, W g ⊆ T.nbrs g := fun g y hy ↦ by
    have h1 : g⁻¹ * y ∈ T.nbrs 1 := hU_nbr hy
    rw [TopologicalGraph.mem_nbrs] at h1 ⊢
    simpa only [smul_eq_mul, mul_one, mul_inv_cancel_left] using (hinv g 1 (g⁻¹ * y)).mpr h1
  have hcover : (Set.univ : Set G) ⊆ ⋃ g : G, W g := fun y _ ↦ by
    obtain ⟨u₀, hu₀⟩ := hUne
    refine Set.mem_iUnion.mpr ⟨y * u₀⁻¹, ?_⟩
    change (y * u₀⁻¹)⁻¹ * y ∈ U; simpa [mul_inv_rev, mul_assoc] using hu₀
  obtain ⟨B, hB⟩ := isCompact_univ.elim_finite_subcover W
    (fun g ↦ hUo.preimage (Homeomorph.mulLeft g⁻¹).continuous) hcover
  have hwin_empty : T.commonWindow ∅ B = ∅ := by
    ext z
    simp only [TopologicalGraph.mem_commonWindow, Finset.notMem_empty, IsEmpty.forall_iff,
      implies_true, true_and, Set.mem_empty_iff_false, iff_false, not_forall, not_not]
    obtain ⟨g, hgB, hzg⟩ := Set.mem_iUnion₂.mp (hB (Set.mem_univ z))
    have hgn : z ∈ T.nbrs g := hW_nbr g hzg
    rw [TopologicalGraph.mem_nbrs] at hgn; exact ⟨g, hgB, hgn⟩
  have hno_int : ¬ (interior (T.commonWindow ∅ B)).Nonempty := by simp [hwin_empty]
  refine ⟨fun hU ↦ ?_, fun s hs hUs ↦ ?_⟩
  · rw [TopologicalGraph.isTopologicallyUniversal_iff] at hU
    exact hno_int (hU.2 ∅ B (Finset.disjoint_empty_left B))
  · rw [TopologicalGraph.isTopologicallyCliqueFreeUniversal_iff] at hUs
    have hcf : (T.toSimpleGraph.induce (∅ : Finset G)).CliqueFree (s - 1) :=
      SimpleGraph.cliqueFree_of_card_lt (by simp; omega : Fintype.card (∅ : Finset G) < s - 1)
    exact hno_int (hUs.2 ∅ B (Finset.disjoint_empty_left B) hcf)

end CompactGroup

end Papers.arxiv_0804_3386

end
end
