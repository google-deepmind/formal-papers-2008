module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Han Ren, Ni Cao, "Finding Short Cycles in
   an Embedded Graph in Polynomial Time", arXiv:0807.1620, https://arxiv.org/abs/0807.1620.
   Original paper copyright (c) 2008 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_0807_1620.CycleMaskAlgo

import Mathlib.Data.Finset.SymmDiff
import Papers.arxiv_0807_1620.MainTheorem

/-!
# Theorem B: Computable Shortest Two-Sided and All Shortest Even Cycle Algorithms

This module implements the two polynomial-time selection algorithms of Ren and Cao
(`arXiv:0807.1620`, Theorem B) over the flat row-major candidate masks from `CycleMaskAlgo`:

1. **Shortest $\Pi$-twosided cycle (`findShortestTwosidedMask`)**: scans all `totalCandCount n`
   candidate indices, verifies simple-cycle validity and $\Pi$-twosidedness parity, and returns
   a minimum-length $\Pi$-twosided simple-cycle mask (`findShortestTwosidedMask_correct`).
2. **All shortest even cycles (`findAllShortestEvenMasks`)**: determines the minimum even candidate
   length `minEvenCycleLen` and emits the deduplicated list of all shortest even simple-cycle
   masks (`findAllShortestEvenMasks_nodup`, `findAllShortestEvenMasks_correct`).
3. **Combined Theorem B specification (`theoremB_correct`)**: bundles unconditional correctness,
   deduplication, and polynomial candidate-count bounds (`PolyTime.lean` establishes multi-stack
   Turing-machine `ComputableInPolyTime`).

## Source correspondence

`main.tex` (`arXiv:0807.1620`, Section 1):
* Theorem B: polynomial-time algorithms for finding a shortest $\Pi$-twosided cycle and all
  shortest even cycles.
-/

public section

namespace Papers.arxiv_0807_1620

open SimpleGraph
open scoped symmDiff

/-! ### 4b. Theorem B Algorithms and Unconditional Correctness -/

section TheoremBAlgorithms

private lemma exists_min_cycle {V : Type*} {G : SimpleGraph V} (P : SimpleCycle G → Prop)
    (hEx : ∃ γ : SimpleCycle G, P γ) :
    ∃ γ₀ : SimpleCycle G, P γ₀ ∧ ∀ γ' : SimpleCycle G, P γ' → γ₀.length ≤ γ'.length := by
  classical
  let S : Set ℕ := {k : ℕ | ∃ γ : SimpleCycle G, P γ ∧ γ.length = k}
  have hSne : ∃ k, k ∈ S := let ⟨γ, hγ⟩ := hEx; ⟨γ.length, γ, hγ, rfl⟩
  obtain ⟨γ₀, hγ₀, hlen⟩ := Nat.find_spec hSne
  exact ⟨γ₀, hγ₀, fun γ' hγ' ↦ hlen ▸ Nat.find_min' hSne ⟨γ', hγ', rfl⟩⟩

private lemma candidate_of_simpleCycle {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hG : G.Connected) {γ : SimpleCycle G}
    (hγ : γ ∈ candidateCycleSet G (computableBfsTree n G)) :
    ∃ c < totalCandCount n, isValidCandIdx n (adjMaskOfSimpleGraph n G) c = true ∧
      isSimpleCycleMask n (adjMaskOfSimpleGraph n G)
        (candidateMaskAt n (adjMaskOfSimpleGraph n G) c) = true ∧
      candidateMaskAt n (adjMaskOfSimpleGraph n G) c = finsetToEdgeMask n γ.edges ∧
      maskEdgeCount n (candidateMaskAt n (adjMaskOfSimpleGraph n G) c) = γ.length := by
  have hm := (simpleCycle_mem_candidateCycleSet_iff hG γ).mp hγ
  rw [mem_computableCandidateMasks_iff] at hm; rcases hm with ⟨c, hc, hval, hm_eq⟩
  have his : isSimpleCycleMask n (adjMaskOfSimpleGraph n G)
      (candidateMaskAt n (adjMaskOfSimpleGraph n G) c) = true := by
    rw [isValidCandIdx_def, Bool.and_eq_true] at hval; exact hval.2
  have hcnt : maskEdgeCount n (candidateMaskAt n (adjMaskOfSimpleGraph n G) c) = γ.length := by
    rw [hm_eq, maskEdgeCount_eq_card_edgeMaskToFinset (isSymmIrreflMask_finsetToEdgeMask _),
      edgeMaskToFinset_finsetToEdgeMask _ (fun _ he ↦ γ.not_isDiag_of_mem_edges he)]; rfl
  exact ⟨c, hc, hval, his, hm_eq, hcnt⟩

/-- Choose the shorter of `cand` and `acc` (treating `acc = []` as empty accumulator). -/
def pickBetterMask (n : ℕ) (cand acc : List Bool) : List Bool :=
  if decide (acc.length = 0) || decide (maskEdgeCount n cand < maskEdgeCount n acc) then cand
  else acc
lemma pickBetterMask_def (n : ℕ) (cand acc : List Bool) :
    pickBetterMask n cand acc =
      if decide (acc.length = 0) || decide (maskEdgeCount n cand < maskEdgeCount n acc)
      then cand else acc := by rfl

/-- Single iteration step for `findShortestTwosidedLoop` at candidate index `k`. -/
def shortestTwosidedStep (n : ℕ) (adj negMask : List Bool) (k : ℕ) (acc : List Bool) :
    List Bool :=
  let cand := candidateMaskAt n adj k
  if isValidCandIdx n adj k && isTwosidedMask n cand negMask then pickBetterMask n cand acc
  else acc
lemma shortestTwosidedStep_def (n : ℕ) (adj negMask : List Bool) (k : ℕ) (acc : List Bool) :
    shortestTwosidedStep n adj negMask k acc =
      let cand := candidateMaskAt n adj k
      if isValidCandIdx n adj k && isTwosidedMask n cand negMask then pickBetterMask n cand acc
      else acc := by rfl

/-- Bounded `k`-step loop computing a shortest valid $\Pi$-twosided candidate mask (or `[]`). -/
def findShortestTwosidedLoop (n : ℕ) (adj negMask : List Bool) : ℕ → List Bool
  | 0 => []
  | k + 1 => shortestTwosidedStep n adj negMask k (findShortestTwosidedLoop n adj negMask k)
@[simp] lemma findShortestTwosidedLoop_zero (n : ℕ) (adj negMask : List Bool) :
    findShortestTwosidedLoop n adj negMask 0 = [] := by rfl
@[simp] lemma findShortestTwosidedLoop_succ (n : ℕ) (adj negMask : List Bool) (k : ℕ) :
    findShortestTwosidedLoop n adj negMask (k + 1) =
      shortestTwosidedStep n adj negMask k (findShortestTwosidedLoop n adj negMask k) := by rfl

/-- Algorithm returning a shortest $\Pi$-twosided candidate edge mask (or `none`). -/
def findShortestTwosidedMask (n : ℕ) (adj negMask : List Bool) : Option (List Bool) :=
  let res := findShortestTwosidedLoop n adj negMask (totalCandCount n)
  if res.length = 0 then none else some res
lemma findShortestTwosidedMask_def (n : ℕ) (adj negMask : List Bool) :
    findShortestTwosidedMask n adj negMask =
      let res := findShortestTwosidedLoop n adj negMask (totalCandCount n)
      if res.length = 0 then none else some res := by rfl

private lemma findShortestTwosidedLoop_spec (n : ℕ) (adj negMask : List Bool) : ∀ k : ℕ,
    let P : ℕ → Bool := fun j ↦
      isValidCandIdx n adj j && isTwosidedMask n (candidateMaskAt n adj j) negMask
    let res := findShortestTwosidedLoop n adj negMask k
    ((∀ j < k, P j = false) ∧ res = []) ∨
    (∃ j₀ < k, P j₀ = true ∧ res = candidateMaskAt n adj j₀ ∧
      ∀ j < k, P j = true → maskEdgeCount n res ≤ maskEdgeCount n (candidateMaskAt n adj j)) := by
  intro k; induction k with
  | zero => left; exact ⟨fun _ hj ↦ by omega, rfl⟩
  | succ k ih =>
    intro P; dsimp only; rw [findShortestTwosidedLoop_succ, shortestTwosidedStep_def]
    by_cases hk : P k = true
    · have hk' : (isValidCandIdx n adj k &&
          isTwosidedMask n (candidateMaskAt n adj k) negMask) = true := hk
      rw [ite_eq_left_iff.mpr fun h ↦ (h hk').elim]
      rcases ih with ⟨hnone, heq⟩ | ⟨j₀, hj₀, hp₀, heq, hmin⟩
      · right; rw [heq]; refine ⟨k, Nat.lt_succ_self k, hk, by simp [pickBetterMask_def], ?_⟩
        intro j hj hpj
        have hjk : j = k := by
          by_contra hne; exact Bool.false_ne_true ((hnone j (by omega)).symm.trans hpj)
        subst hjk; simp [pickBetterMask_def]
      · have his₀ : isSimpleCycleMask n adj (candidateMaskAt n adj j₀) = true := by
          have := (Bool.and_eq_true_iff.mp hp₀).1
          rw [isValidCandIdx_def, Bool.and_eq_true] at this; exact this.2
        have hlen_pos : 0 < (findShortestTwosidedLoop n adj negMask k).length := by
          rw [heq]; exact length_pos_of_isSimpleCycleMask his₀
        rw [pickBetterMask_def, decide_eq_false_iff_not.mpr (by omega), Bool.false_or]
        split_ifs with hlt
        · right; refine ⟨k, Nat.lt_succ_self k, hk, rfl, fun j hj hpj ↦ ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjk | rfl
          · exact le_of_lt ((decide_eq_true_eq.mp hlt).trans_le (hmin j hjk hpj))
          · exact le_rfl
        · right; refine ⟨j₀, Nat.lt_succ_of_lt hj₀, hp₀, heq, fun j hj hpj ↦ ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjk | rfl
          · exact hmin j hjk hpj
          · have hge : ¬ maskEdgeCount n (candidateMaskAt n adj j) <
                maskEdgeCount n (findShortestTwosidedLoop n adj negMask j) :=
              fun h ↦ hlt (decide_eq_true h)
            omega
    · have hkf : (isValidCandIdx n adj k &&
          isTwosidedMask n (candidateMaskAt n adj k) negMask) = false := Bool.eq_false_iff.mpr hk
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by simp [hkf])]
      rcases ih with ⟨hnone, heq⟩ | ⟨j₀, hj₀, hp₀, heq, hmin⟩
      · left; refine ⟨fun j hj ↦ ?_, heq⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjk | rfl
        · exact hnone j hjk
        · exact hkf
      · right; refine ⟨j₀, Nat.lt_succ_of_lt hj₀, hp₀, heq, fun j hj hpj ↦ ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjk | rfl
        · exact hmin j hjk hpj
        · exact absurd hpj hk

/-- Theorem B (Part 1): conditional correctness of `findShortestTwosidedMask`. -/
theorem findShortestTwosidedMask_correct_of_complete {n : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (hG : G.Connected) (scheme : GeneralizedEmbeddingScheme G)
    (hcomplete : ∀ γ : SimpleCycle G, IsShortestTwosided G scheme γ →
      ∃ γ' ∈ candidateCycleSet G (computableBfsTree n G), IsShortestTwosided G scheme γ') :
    match findShortestTwosidedMask n (adjMaskOfSimpleGraph n G) (negMaskOfScheme n scheme) with
    | none => ¬ ∃ γ : SimpleCycle G, scheme.IsTwosided γ
    | some m => ∃ γ : SimpleCycle G,
        m = finsetToEdgeMask n γ.edges ∧ IsShortestTwosided G scheme γ := by
  have hex_short : (∃ γ : SimpleCycle G, scheme.IsTwosided γ) →
      ∃ γ₀ : SimpleCycle G, IsShortestTwosided G scheme γ₀ := fun hex ↦ by
    obtain ⟨γ₀, hγ₀, hmin⟩ := exists_min_cycle scheme.IsTwosided hex
    exact ⟨γ₀, (isShortestTwosided_iff G scheme γ₀).mpr ⟨hγ₀, hmin⟩⟩
  have hspec := findShortestTwosidedLoop_spec n
    (adjMaskOfSimpleGraph n G) (negMaskOfScheme n scheme) (totalCandCount n)
  dsimp only at hspec; rw [findShortestTwosidedMask_def]
  rcases hspec with ⟨hnone, heq⟩ | ⟨j₀, hj₀, hp₀, heq, hmin⟩
  · rw [heq]; simp only [List.length_nil, ↓reduceIte]
    rintro hex; obtain ⟨γ₀, hshort₀⟩ := hex_short hex
    obtain ⟨γ', hγ', hshort'⟩ := hcomplete γ₀ hshort₀
    obtain ⟨c, hc, hval, _, hm_eq, _⟩ := candidate_of_simpleCycle hG hγ'
    have htwo : isTwosidedMask n (candidateMaskAt n (adjMaskOfSimpleGraph n G) c)
        (negMaskOfScheme n scheme) = true := by
      rw [hm_eq, isTwosidedMask_iff_isTwosidedEdgeSet scheme (isSymmIrreflMask_finsetToEdgeMask _),
        edgeMaskToFinset_finsetToEdgeMask _ (fun _ he ↦ γ'.not_isDiag_of_mem_edges he),
        ← GeneralizedEmbeddingScheme.isTwosided_def]
      exact ((isShortestTwosided_iff G scheme γ').mp hshort').1
    exact absurd (Bool.and_eq_true_iff.mpr ⟨hval, htwo⟩) (by simp [hnone c hc])
  · have hval₀ : isValidCandIdx n (adjMaskOfSimpleGraph n G) j₀ = true :=
      (Bool.and_eq_true_iff.mp hp₀).1
    have htwo₀ : isTwosidedMask n (candidateMaskAt n (adjMaskOfSimpleGraph n G) j₀)
        (negMaskOfScheme n scheme) = true := (Bool.and_eq_true_iff.mp hp₀).2
    have his₀ : isSimpleCycleMask n (adjMaskOfSimpleGraph n G)
        (candidateMaskAt n (adjMaskOfSimpleGraph n G) j₀) = true := by
      rw [isValidCandIdx_def, Bool.and_eq_true] at hval₀; exact hval₀.2
    have hlen_pos : 0 < (findShortestTwosidedLoop n (adjMaskOfSimpleGraph n G)
        (negMaskOfScheme n scheme) (totalCandCount n)).length := by
      rw [heq]; exact length_pos_of_isSimpleCycleMask his₀
    rw [ite_eq_right_iff.mpr fun h ↦ by omega]; dsimp only
    obtain ⟨hcyc, hm_eq⟩ := (isSimpleCycleMask_iff_isSimpleCycleEdgeSet G _).mp his₀
    let γ : SimpleCycle G :=
      ⟨edgeMaskToFinset n (candidateMaskAt n (adjMaskOfSimpleGraph n G) j₀), hcyc⟩
    have hsym_γ : IsSymmIrreflMask n (candidateMaskAt n (adjMaskOfSimpleGraph n G) j₀) := by
      rw [hm_eq]; exact isSymmIrreflMask_finsetToEdgeMask _
    have hγ_two : scheme.IsTwosided γ := by
      rw [GeneralizedEmbeddingScheme.isTwosided_def]
      exact (isTwosidedMask_iff_isTwosidedEdgeSet scheme hsym_γ).mp htwo₀
    refine ⟨γ, heq.trans hm_eq,
      (isShortestTwosided_iff G scheme γ).mpr ⟨hγ_two, fun γ₁ hγ₁ ↦ ?_⟩⟩
    obtain ⟨γ₀, hshort₀⟩ := hex_short ⟨γ₁, hγ₁⟩
    obtain ⟨γ', hγ', hshort'⟩ := hcomplete γ₀ hshort₀
    obtain ⟨c, hc, hval_c, _, hm_c, hcnt_c⟩ := candidate_of_simpleCycle hG hγ'
    have htwo_c : isTwosidedMask n (candidateMaskAt n (adjMaskOfSimpleGraph n G) c)
        (negMaskOfScheme n scheme) = true := by
      rw [hm_c, isTwosidedMask_iff_isTwosidedEdgeSet scheme (isSymmIrreflMask_finsetToEdgeMask _),
        edgeMaskToFinset_finsetToEdgeMask _ (fun _ he ↦ γ'.not_isDiag_of_mem_edges he),
        ← GeneralizedEmbeddingScheme.isTwosided_def]
      exact ((isShortestTwosided_iff G scheme γ').mp hshort').1
    have hle_cnt := hmin c hc (Bool.and_eq_true_iff.mpr ⟨hval_c, htwo_c⟩)
    rw [heq, maskEdgeCount_eq_card_edgeMaskToFinset hsym_γ, hcnt_c] at hle_cnt
    exact hle_cnt.trans (((isShortestTwosided_iff G scheme γ').mp hshort').2 γ₁ hγ₁)

/-- Boolean check that `m` is an even-length simple cycle mask of `adj`. -/
def isEvenCycleMask (n : ℕ) (adj m : List Bool) : Bool :=
  isSimpleCycleMask n adj m && decide (maskEdgeCount n m % 2 = 0)
lemma isEvenCycleMask_def (n : ℕ) (adj m : List Bool) :
    isEvenCycleMask n adj m =
      (isSimpleCycleMask n adj m && decide (maskEdgeCount n m % 2 = 0)) := by rfl

/-- Boolean check that some valid candidate mask has even length `L`. -/
def hasEvenCandOfLen (n : ℕ) (adj : List Bool) (L : ℕ) : Bool :=
  (List.range (totalCandCount n)).any fun c ↦
    isValidCandIdx n adj c && isEvenCycleMask n adj (candidateMaskAt n adj c) &&
      decide (maskEdgeCount n (candidateMaskAt n adj c) = L)
lemma hasEvenCandOfLen_def (n : ℕ) (adj : List Bool) (L : ℕ) :
    hasEvenCandOfLen n adj L =
      ((List.range (totalCandCount n)).any fun c ↦
        isValidCandIdx n adj c && isEvenCycleMask n adj (candidateMaskAt n adj c) &&
          decide (maskEdgeCount n (candidateMaskAt n adj c) = L)) := by rfl

/-- Minimum even cycle length among valid candidates (`n + 1` if no even candidate exists). -/
def minEvenCycleLen (n : ℕ) (adj : List Bool) : ℕ :=
  ((List.range (n + 1)).filter fun L ↦
    !((List.range (L + 1)).any (hasEvenCandOfLen n adj))).length
lemma minEvenCycleLen_def (n : ℕ) (adj : List Bool) :
    minEvenCycleLen n adj =
      ((List.range (n + 1)).filter fun L ↦
        !((List.range (L + 1)).any (hasEvenCandOfLen n adj))).length := by rfl

/-- Boolean equality test for two `List Bool` masks. -/
def maskEq (m₁ m₂ : List Bool) : Bool :=
  decide (m₁.length = m₂.length) &&
    (List.range m₁.length).all fun i ↦ m₁.getD i false == m₂.getD i false
lemma maskEq_def (m₁ m₂ : List Bool) :
    maskEq m₁ m₂ =
      (decide (m₁.length = m₂.length) &&
        (List.range m₁.length).all fun i ↦ m₁.getD i false == m₂.getD i false) := by rfl

lemma maskEq_iff (m₁ m₂ : List Bool) : maskEq m₁ m₂ = true ↔ m₁ = m₂ := by
  rw [maskEq_def, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]; constructor
  · rintro ⟨hlen, hall⟩; refine List.ext_getElem hlen fun i h1 h2 ↦ ?_
    have hi := beq_iff_eq.mp (hall i (List.mem_range.mpr h1))
    rwa [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1,
      List.getElem?_eq_getElem h2, Option.getD_some, Option.getD_some] at hi
  · rintro rfl; refine ⟨rfl, fun i hi ↦ ?_⟩
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (List.mem_range.mp hi)]

/-- Check that candidate `c` is valid, even, and has edge count `L`. -/
def isValidMinEvenIdx (n : ℕ) (adj : List Bool) (L c : ℕ) : Bool :=
  isValidCandIdx n adj c && isEvenCycleMask n adj (candidateMaskAt n adj c) &&
    decide (maskEdgeCount n (candidateMaskAt n adj c) = L)
lemma isValidMinEvenIdx_def (n : ℕ) (adj : List Bool) (L c : ℕ) :
    isValidMinEvenIdx n adj L c =
      (isValidCandIdx n adj c && isEvenCycleMask n adj (candidateMaskAt n adj c) &&
        decide (maskEdgeCount n (candidateMaskAt n adj c) = L)) := by rfl

/-- Check that `c` is the first valid minimal-even candidate producing its mask. -/
def isFirstMinEvenCand (n : ℕ) (adj : List Bool) (c : ℕ) : Bool :=
  let L := minEvenCycleLen n adj
  isValidMinEvenIdx n adj L c &&
    !((List.range c).any fun j ↦
      isValidMinEvenIdx n adj L j &&
        maskEq (candidateMaskAt n adj j) (candidateMaskAt n adj c))
lemma isFirstMinEvenCand_def (n : ℕ) (adj : List Bool) (c : ℕ) :
    isFirstMinEvenCand n adj c =
      (let L := minEvenCycleLen n adj
      isValidMinEvenIdx n adj L c &&
        !((List.range c).any fun j ↦
          isValidMinEvenIdx n adj L j &&
            maskEq (candidateMaskAt n adj j) (candidateMaskAt n adj c))) := by rfl

/-- Deduplicated list of all shortest even candidate `n × n` masks. -/
def findAllShortestEvenMasks (n : ℕ) (adj : List Bool) : List (List Bool) :=
  ((List.range (totalCandCount n)).filter (isFirstMinEvenCand n adj)).map
    (candidateMaskAt n adj)
lemma findAllShortestEvenMasks_def (n : ℕ) (adj : List Bool) :
    findAllShortestEvenMasks n adj =
      ((List.range (totalCandCount n)).filter (isFirstMinEvenCand n adj)).map
        (candidateMaskAt n adj) := by rfl

theorem findAllShortestEvenMasks_nodup (n : ℕ) (adj : List Bool) :
    (findAllShortestEvenMasks n adj).Nodup := by
  rw [findAllShortestEvenMasks_def, List.nodup_map_iff_inj_on (List.nodup_range.filter _)]
  intro c₁ hc₁ c₂ hc₂ heq
  simp only [List.mem_filter, List.mem_range, isFirstMinEvenCand_def, Bool.and_eq_true,
    Bool.not_eq_true', Bool.eq_false_iff, ne_eq, List.any_eq_true] at hc₁ hc₂
  by_contra hne; rcases lt_or_gt_of_ne hne with h12 | h21
  · exact hc₂.2.2 ⟨c₁, h12, hc₁.2.1, (maskEq_iff _ _).mpr heq⟩
  · exact hc₁.2.2 ⟨c₂, h21, hc₂.2.1, (maskEq_iff _ _).mpr heq.symm⟩

private lemma validCand_card_le {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {c : ℕ} (hval : isValidCandIdx n (adjMaskOfSimpleGraph n G) c = true) :
    ∃ γ : SimpleCycle G,
      edgeMaskToFinset n (candidateMaskAt n (adjMaskOfSimpleGraph n G) c) = γ.edges ∧
      candidateMaskAt n (adjMaskOfSimpleGraph n G) c = finsetToEdgeMask n γ.edges ∧
      maskEdgeCount n (candidateMaskAt n (adjMaskOfSimpleGraph n G) c) = γ.length ∧
      γ.length ≤ n := by
  have his : isSimpleCycleMask n (adjMaskOfSimpleGraph n G)
      (candidateMaskAt n (adjMaskOfSimpleGraph n G) c) = true := by
    rw [isValidCandIdx_def, Bool.and_eq_true] at hval; exact hval.2
  obtain ⟨hcyc, hm_eq⟩ := (isSimpleCycleMask_iff_isSimpleCycleEdgeSet G _).mp his
  let γ : SimpleCycle G :=
    ⟨edgeMaskToFinset n (candidateMaskAt n (adjMaskOfSimpleGraph n G) c), hcyc⟩
  have hsym : IsSymmIrreflMask n (candidateMaskAt n (adjMaskOfSimpleGraph n G) c) := by
    rw [hm_eq]; exact isSymmIrreflMask_finsetToEdgeMask _
  exact ⟨γ, rfl, hm_eq, maskEdgeCount_eq_card_edgeMaskToFinset hsym,
    by simpa using γ.length_le_card⟩

/-- Theorem B (Part 2): conditional correctness of `findAllShortestEvenMasks`. -/
theorem findAllShortestEvenMasks_correct_of_complete {n : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (hG : G.Connected)
    (hcomplete : ∀ γ : SimpleCycle G, IsShortestEven G γ →
      γ ∈ candidateCycleSet G (computableBfsTree n G)) :
    (∀ m : List Bool, m ∈ findAllShortestEvenMasks n (adjMaskOfSimpleGraph n G) ↔
      ∃ γ : SimpleCycle G, IsShortestEven G γ ∧ m = finsetToEdgeMask n γ.edges) ∧
    (∀ γ : SimpleCycle G,
      finsetToEdgeMask n γ.edges ∈ findAllShortestEvenMasks n (adjMaskOfSimpleGraph n G) ↔
        IsShortestEven G γ) := by
  have heven_char : ∀ L : ℕ, hasEvenCandOfLen n (adjMaskOfSimpleGraph n G) L = true ↔
      ∃ c < totalCandCount n,
        isValidMinEvenIdx n (adjMaskOfSimpleGraph n G) L c = true := fun L ↦ by
    simp only [hasEvenCandOfLen_def, isValidMinEvenIdx_def, List.any_eq_true, List.mem_range]
  have h_all_even_le : ∀ {L : ℕ},
      hasEvenCandOfLen n (adjMaskOfSimpleGraph n G) L = true → L ≤ n := fun hL ↦ by
    obtain ⟨c, _, hv⟩ := (heven_char _).mp hL
    simp only [isValidMinEvenIdx_def, Bool.and_eq_true, decide_eq_true_eq] at hv
    obtain ⟨_, _, _, _, hle⟩ := validCand_card_le hv.1.1; omega
  have hmem_first : ∀ {m : List Bool},
      m ∈ findAllShortestEvenMasks n (adjMaskOfSimpleGraph n G) ↔
        ∃ c < totalCandCount n, isValidMinEvenIdx n (adjMaskOfSimpleGraph n G)
          (minEvenCycleLen n (adjMaskOfSimpleGraph n G)) c = true ∧
          candidateMaskAt n (adjMaskOfSimpleGraph n G) c = m := by
    intro m; rw [findAllShortestEvenMasks_def, List.mem_map]; constructor
    · rintro ⟨c, hc, rfl⟩
      simp only [List.mem_filter, List.mem_range, isFirstMinEvenCand_def, Bool.and_eq_true] at hc
      exact ⟨c, hc.1, hc.2.1, rfl⟩
    · rintro ⟨c, hc, hvc, rfl⟩; classical
      let S : Set ℕ := {j : ℕ | j < totalCandCount n ∧
        isValidMinEvenIdx n (adjMaskOfSimpleGraph n G)
          (minEvenCycleLen n (adjMaskOfSimpleGraph n G)) j = true ∧
        candidateMaskAt n (adjMaskOfSimpleGraph n G) j =
          candidateMaskAt n (adjMaskOfSimpleGraph n G) c}
      have hSne : ∃ j, j ∈ S := ⟨c, hc, hvc, rfl⟩
      let j₀ := Nat.find hSne; obtain ⟨hj₀_lt, hj₀_v, hj₀_eq⟩ := Nat.find_spec hSne
      refine ⟨j₀, ?_, hj₀_eq⟩
      simp only [List.mem_filter, List.mem_range, isFirstMinEvenCand_def, Bool.and_eq_true,
        Bool.not_eq_true', Bool.eq_false_iff, ne_eq, List.any_eq_true]
      refine ⟨hj₀_lt, hj₀_v, ?_⟩
      rintro ⟨k, hk, hkv⟩; rw [maskEq_iff] at hkv
      exact Nat.find_min hSne hk ⟨hk.trans hj₀_lt, hkv.1, hkv.2.trans hj₀_eq⟩
  have h1 : ∀ m : List Bool, m ∈ findAllShortestEvenMasks n (adjMaskOfSimpleGraph n G) ↔
      ∃ γ : SimpleCycle G, IsShortestEven G γ ∧ m = finsetToEdgeMask n γ.edges := by
    intro m; by_cases hex : ∃ L : ℕ, hasEvenCandOfLen n (adjMaskOfSimpleGraph n G) L = true
    · classical
      let L₀ := Nat.find hex; have hL₀_true := Nat.find_spec hex
      have hL₀_le := h_all_even_le hL₀_true
      have hL₀_min : ∀ k < L₀, hasEvenCandOfLen n (adjMaskOfSimpleGraph n G) k = false :=
        fun k hk ↦ Bool.eq_false_iff.mpr fun ht ↦ Nat.find_min hex hk ht
      have hmin_eq : minEvenCycleLen n (adjMaskOfSimpleGraph n G) = L₀ := by
        have hcongr :
            ((List.range (n + 1)).filter fun L ↦
              !((List.range (L + 1)).any (hasEvenCandOfLen n (adjMaskOfSimpleGraph n G)))) =
            ((List.range (n + 1)).filter fun L ↦ decide (L < L₀)) := by
          refine List.filter_congr fun L _ ↦ ?_
          rw [Bool.eq_iff_iff, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, List.any_eq_true,
            decide_eq_true_eq]
          refine ⟨fun hno ↦ by_contra fun hge ↦ hno ⟨L₀, List.mem_range.mpr (by omega), hL₀_true⟩,
            fun _ ⟨j, hj, hj_t⟩ ↦ ?_⟩
          rw [List.mem_range] at hj
          exact Bool.false_ne_true ((hL₀_min j (by omega)).symm.trans hj_t)
        rw [minEvenCycleLen_def, hcongr, count_lt_range_eq (by omega : L₀ ≤ n + 1)]
      have hex_short_even : ∃ γ₀ : SimpleCycle G, IsShortestEven G γ₀ ∧ γ₀.length = L₀ := by
        obtain ⟨c₀, _, hv₀⟩ := (heven_char L₀).mp hL₀_true
        simp only [isValidMinEvenIdx_def, isEvenCycleMask_def, Bool.and_eq_true,
          decide_eq_true_eq] at hv₀
        obtain ⟨γ₀, _, _, hcnt₀, _⟩ := validCand_card_le hv₀.1.1
        refine ⟨γ₀, (isShortestEven_iff G γ₀).mpr
          ⟨Nat.even_iff.mpr (hcnt₀ ▸ hv₀.1.2.2), fun γ' hγ' ↦ ?_⟩, hcnt₀ ▸ hv₀.2⟩
        obtain ⟨γ₁, hev₁, hlen₁⟩ := exists_min_cycle (fun γ ↦ Even γ.length) ⟨γ', hγ'⟩
        have hshort₁ : IsShortestEven G γ₁ := (isShortestEven_iff G γ₁).mpr ⟨hev₁, hlen₁⟩
        obtain ⟨c₁, hc₁, hval₁, his₁, _, hcnt₁⟩ :=
          candidate_of_simpleCycle hG (hcomplete γ₁ hshort₁)
        have hevc₁ : hasEvenCandOfLen n (adjMaskOfSimpleGraph n G) γ₁.length = true := by
          rw [heven_char]; exact ⟨c₁, hc₁, by
            simp [isValidMinEvenIdx_def, isEvenCycleMask_def, hval₁, his₁, hcnt₁,
              Nat.even_iff.mp hev₁]⟩
        have hL₀_le_γ₁ : L₀ ≤ γ₁.length := Nat.find_min' hex hevc₁
        have hγ₁_le_γ' : γ₁.length ≤ γ'.length := hlen₁ γ' hγ'
        omega
      rw [hmem_first, hmin_eq]; constructor
      · rintro ⟨c, _, hvc, rfl⟩
        simp only [isValidMinEvenIdx_def, isEvenCycleMask_def, Bool.and_eq_true,
          decide_eq_true_eq] at hvc
        obtain ⟨γ, _, hm_eq, hcnt, _⟩ := validCand_card_le hvc.1.1
        obtain ⟨γ₀, hshort₀, hlen₀⟩ := hex_short_even
        refine ⟨γ, (isShortestEven_iff G γ).mpr
          ⟨Nat.even_iff.mpr (hcnt ▸ hvc.1.2.2), fun γ' hγ' ↦ ?_⟩, hm_eq⟩
        have h0le := ((isShortestEven_iff G γ₀).mp hshort₀).2 γ' hγ'; omega
      · rintro ⟨γ, hshort, rfl⟩
        obtain ⟨c, hc, hval_c, his_c, hm_c, hcnt_c⟩ :=
          candidate_of_simpleCycle hG (hcomplete γ hshort)
        obtain ⟨γ₀, hshort₀, hlen₀⟩ := hex_short_even
        have hs := (isShortestEven_iff G γ).mp hshort
        have hs₀ := (isShortestEven_iff G γ₀).mp hshort₀
        have hlen_eq : γ.length = L₀ := le_antisymm (hlen₀ ▸ hs.2 γ₀ hs₀.1) (hlen₀ ▸ hs₀.2 γ hs.1)
        have hev : L₀ % 2 = 0 := hlen_eq ▸ Nat.even_iff.mp hs.1
        refine ⟨c, hc, ?_, hm_c⟩
        simp [isValidMinEvenIdx_def, isEvenCycleMask_def, hval_c, his_c, hcnt_c, hlen_eq, hev]
    · have hno : ∀ L, hasEvenCandOfLen n (adjMaskOfSimpleGraph n G) L = false := fun L ↦
        Bool.eq_false_iff.mpr fun h ↦ hex ⟨L, h⟩
      have hmin_eq : minEvenCycleLen n (adjMaskOfSimpleGraph n G) = n + 1 := by
        rw [minEvenCycleLen_def, List.filter_eq_self.mpr fun L _ ↦ by simp [hno], List.length_range]
      rw [hmem_first, hmin_eq]; constructor
      · rintro ⟨c, _, hvc, _⟩
        simp only [isValidMinEvenIdx_def, Bool.and_eq_true, decide_eq_true_eq] at hvc
        obtain ⟨γ, _, _, hcnt, hle⟩ := validCand_card_le hvc.1.1; omega
      · rintro ⟨γ, hshort, _⟩
        obtain ⟨c, hc, hval_c, his_c, _, hcnt_c⟩ :=
          candidate_of_simpleCycle hG (hcomplete γ hshort)
        have htrue : hasEvenCandOfLen n (adjMaskOfSimpleGraph n G) γ.length = true := by
          rw [heven_char]; exact ⟨c, hc, by
            simp [isValidMinEvenIdx_def, isEvenCycleMask_def, hval_c, his_c, hcnt_c,
              Nat.even_iff.mp ((isShortestEven_iff G γ).mp hshort).1]⟩
        exact absurd htrue (by simp [hno γ.length])
  refine ⟨h1, fun γ ↦ ?_⟩
  rw [h1]; constructor
  · rintro ⟨γ', hshort', heq⟩
    have hedges : γ.edges = γ'.edges := by
      have h1' := congrArg (edgeMaskToFinset n) heq
      rwa [edgeMaskToFinset_finsetToEdgeMask _ (fun _ he ↦ γ.not_isDiag_of_mem_edges he),
        edgeMaskToFinset_finsetToEdgeMask _ (fun _ he ↦ γ'.not_isDiag_of_mem_edges he)] at h1'
    exact (SimpleCycle.ext hedges) ▸ hshort'
  · exact fun h ↦ ⟨γ, h, rfl⟩

/-- **Theorem B (Part 1, unconditional correctness, `arXiv:0807.1620`, `main.tex:154-156`)**:
for any connected graph `G : SimpleGraph (Fin n)` with generalized embedding scheme `scheme`,
`findShortestTwosidedMask` returns `none` iff `G` has no `Π`-twosided simple cycle, and returns
`some m` iff `m` encodes a shortest `Π`-twosided simple cycle of `(G, scheme)`. -/
theorem findShortestTwosidedMask_correct {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hG : G.Connected) (scheme : GeneralizedEmbeddingScheme G) :
    match findShortestTwosidedMask n (adjMaskOfSimpleGraph n G) (negMaskOfScheme n scheme) with
    | none => ¬ ∃ γ : SimpleCycle G, scheme.IsTwosided γ
    | some m => ∃ γ : SimpleCycle G,
        m = finsetToEdgeMask n γ.edges ∧ IsShortestTwosided G scheme γ :=
  findShortestTwosidedMask_correct_of_complete hG scheme fun γ hshort ↦
    theoremA_partA scheme (computableBfsTree_isBfsTree hG)
      ⟨γ, ((isShortestTwosided_iff G scheme γ).mp hshort).1⟩

/-- **Theorem B (Part 2, unconditional correctness, `arXiv:0807.1620`, `main.tex:154-156`)**:
for any connected graph `G : SimpleGraph (Fin n)`, `findAllShortestEvenMasks` returns the exact
deduplicated list of edge masks of all shortest even simple cycles of `G`. -/
theorem findAllShortestEvenMasks_correct {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hG : G.Connected) :
    (∀ m : List Bool, m ∈ findAllShortestEvenMasks n (adjMaskOfSimpleGraph n G) ↔
      ∃ γ : SimpleCycle G, IsShortestEven G γ ∧ m = finsetToEdgeMask n γ.edges) ∧
    (∀ γ : SimpleCycle G,
      finsetToEdgeMask n γ.edges ∈ findAllShortestEvenMasks n (adjMaskOfSimpleGraph n G) ↔
        IsShortestEven G γ) :=
  findAllShortestEvenMasks_correct_of_complete hG fun _ hshort ↦
    theoremA_partB (computableBfsTree_isBfsTree hG) hshort

/-- Combined unconditional combinatorial correctness and polynomial candidate-count bounds for the
Theorem B algorithms on any connected finite graph `G : SimpleGraph (Fin n)` with embedding scheme
`scheme`. -/
theorem theoremB_correct {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hG : G.Connected) (scheme : GeneralizedEmbeddingScheme G) :
    (match findShortestTwosidedMask n (adjMaskOfSimpleGraph n G) (negMaskOfScheme n scheme) with
      | none => ¬ ∃ γ : SimpleCycle G, scheme.IsTwosided γ
      | some m => ∃ γ : SimpleCycle G,
          m = finsetToEdgeMask n γ.edges ∧ IsShortestTwosided G scheme γ) ∧
    (findAllShortestEvenMasks n (adjMaskOfSimpleGraph n G)).Nodup ∧
    (∀ m : List Bool, m ∈ findAllShortestEvenMasks n (adjMaskOfSimpleGraph n G) ↔
      ∃ γ : SimpleCycle G, IsShortestEven G γ ∧ m = finsetToEdgeMask n γ.edges) ∧
    (∀ γ : SimpleCycle G,
      finsetToEdgeMask n γ.edges ∈ findAllShortestEvenMasks n (adjMaskOfSimpleGraph n G) ↔
        IsShortestEven G γ) ∧
    (computableCandidateMasks n (adjMaskOfSimpleGraph n G)).length ≤ n ^ 3 + n ^ 6 :=
  ⟨findShortestTwosidedMask_correct hG scheme,
    findAllShortestEvenMasks_nodup n (adjMaskOfSimpleGraph n G),
    (findAllShortestEvenMasks_correct hG).1,
    (findAllShortestEvenMasks_correct hG).2,
    (candidateMasks_poly_bounds n (adjMaskOfSimpleGraph n G)).2.2.2⟩

end TheoremBAlgorithms

end Papers.arxiv_0807_1620
