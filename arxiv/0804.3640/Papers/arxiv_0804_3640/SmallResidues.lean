module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sylwia Cichacz, Dalibor Froncek, Wenjie Xu,
   "Super edge-graceful paths", arXiv:0804.3640v1, https://arxiv.org/abs/0804.3640. Original paper
   copyright (c) 2008 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_0804_3640.Basic

/-!
# Super Edge-Graceful Labelings for Paths of Small Residue Classes

This module constructs explicit super edge-graceful labelings of path graphs
`SimpleGraph.pathGraph n` for the five infinite residue families `n = 4k + 1`, `n = 4k + 3`,
`n = 8k`, `n = 8k + 6`, and `n = 8k + 4` (`k ≥ 1`), adapted from Cichacz, Froncek, and Xu
(`arXiv:0804.3640v1`).

## Main declarations

* `Papers.«arxiv-0804.3640».isSuperEdgeGraceful_pathGraph_four_mul_add_one`: super
  edge-gracefulness of `SimpleGraph.pathGraph (4 * k + 1)` for `1 ≤ k`.
* `Papers.«arxiv-0804.3640».isSuperEdgeGraceful_pathGraph_four_mul_add_three`: super
  edge-gracefulness of `SimpleGraph.pathGraph (4 * k + 3)` for `1 ≤ k`.
* `Papers.«arxiv-0804.3640».isSuperEdgeGraceful_pathGraph_eight_mul`: super edge-gracefulness of
  `SimpleGraph.pathGraph (8 * k)` for `1 ≤ k`.
* `Papers.«arxiv-0804.3640».isSuperEdgeGraceful_pathGraph_eight_mul_add_six`: super
  edge-gracefulness of `SimpleGraph.pathGraph (8 * k + 6)` for `1 ≤ k`.
* `Papers.«arxiv-0804.3640».isSuperEdgeGraceful_pathGraph_eight_mul_add_four`: super
  edge-gracefulness of `SimpleGraph.pathGraph (8 * k + 4)` for `1 ≤ k`.

## Source correspondence

Corresponds to `labeling.tex` (proof of the main path theorem,
first five residue cases):
* `n ≡ 1 (mod 4)` (`n = 4k + 1`, `k ≥ 1`): `isSuperEdgeGraceful_pathGraph_four_mul_add_one`.
* `n ≡ 3 (mod 4)` (`n = 4k + 3`, `k ≥ 1`): `isSuperEdgeGraceful_pathGraph_four_mul_add_three`.
* `n ≡ 0 (mod 8)` (`n = 8k`, `k ≥ 1`): `isSuperEdgeGraceful_pathGraph_eight_mul`.
* `n ≡ 6 (mod 8)` (`n = 8k + 6`, `k ≥ 1`): `isSuperEdgeGraceful_pathGraph_eight_mul_add_six`.
* `n ≡ 4 (mod 8)` (`n = 8k + 4`, `k ≥ 1`): `isSuperEdgeGraceful_pathGraph_eight_mul_add_four`.
-/

@[expose] public section

namespace Papers.arxiv_0804_3640

/-! ### 1. List-from-Function Helpers -/

section Helpers

private def ofFnVertexSum {len : ℕ} (f : Fin len → ℤ) (v : Fin (len + 1)) : ℤ :=
  (if hv0 : 0 < v.val then f ⟨v.val - 1, by omega⟩ else 0) +
    (if hvn : v.val < len then f ⟨v.val, hvn⟩ else 0)

private lemma vertexSumList_ofFn {len : ℕ} (f : Fin len → ℤ) :
    vertexSumList (List.ofFn f) = List.ofFn (ofFnVertexSum f) := by
  refine List.ext_getElem (by simp) fun i hi1 hi2 ↦ ?_
  rw [getElem_vertexSumList, List.getElem_ofFn]
  simp only [vertexLabelAt_def, ofFnVertexSum, List.length_ofFn, List.getElem_ofFn]

private lemma isHalfSymmetricTarget_ofFn_int {len : ℕ} (f : Fin len → ℤ)
    (hinj : ∀ i j : Fin len, f i = f j ∨ f i = -f j → i = j)
    (hmem : ∀ i : Fin len, -(len : ℤ) ≤ f i ∧ f i ≤ len ∧ f i ≠ 0) :
    IsHalfSymmetricTarget (List.ofFn f) len := by
  refine ⟨List.length_ofFn, ?_, ?_⟩
  · rw [List.map_ofFn]
    refine List.nodup_ofFn.mpr fun i j hij ↦ ?_
    exact hinj i j (Int.natAbs_eq_natAbs_iff.mp hij)
  · intro x hx
    rw [List.mem_ofFn] at hx
    obtain ⟨i, rfl⟩ := hx
    obtain ⟨h1, h2, h3⟩ := hmem i
    omega

private def revInvFn {m : ℕ} (f : Fin m → ℤ) (i : Fin (2 * m)) : ℤ :=
  if h : i.val < m then f ⟨i.val, h⟩ else -f ⟨2 * m - 1 - i.val, by omega⟩

private lemma ofFn_revInvFn_eq {m : ℕ} (f : Fin m → ℤ) :
    List.ofFn (revInvFn f) = List.ofFn f ++ ((List.ofFn f).reverse).map (-·) := by
  refine List.ext_getElem (by simp [List.length_append]; omega) fun i hi1 hi2 ↦ ?_
  rw [List.getElem_ofFn]
  dsimp only [revInvFn]
  split_ifs with him
  · rw [List.getElem_append_left (by simpa using him), List.getElem_ofFn]
  · rw [List.getElem_append_right (by simpa using him), List.getElem_map, List.getElem_reverse,
      List.getElem_ofFn]
    simp only [List.length_ofFn]
    congr 2
    exact Fin.ext (by simp only; omega)

private lemma isSuperEdgeGraceful_pathGraph_of_rev_inv {m : ℕ} (f : Fin m → ℤ)
    (hS : IsHalfSymmetricTarget (List.ofFn f) m)
    (hv : ∀ v : Fin (2 * m + 1), ofFnVertexSum (revInvFn f) v = (m : ℤ) - v.val) :
    (SimpleGraph.pathGraph (2 * m + 1)).IsSuperEdgeGraceful := by
  have hlen : (List.ofFn (revInvFn f)).length + 1 = 2 * m + 1 := by simp
  rw [← hlen]
  refine isSuperEdgeGraceful_pathGraph_of_list ?_ ?_ ?_ ?_
  · rw [ofFn_revInvFn_eq]
    have hnodup : (List.ofFn f).Nodup := hS.2.1.of_map Int.natAbs
    refine List.nodup_append.mpr
      ⟨hnodup, List.Nodup.map neg_injective (List.nodup_reverse.mpr hnodup), ?_⟩
    intro a ha b hb heq
    subst heq
    rw [List.mem_map] at hb
    obtain ⟨x, hx, rfl⟩ := hb
    rw [List.mem_reverse] at hx
    have hbounds := hS.2.2 x hx
    have hne : -x ≠ x := by
      intro h
      have hx0 : x = 0 := by omega
      subst hx0
      simp at hbounds
    rw [List.mem_iff_getElem] at ha hx
    obtain ⟨i, hi, hai⟩ := ha
    obtain ⟨j, hj, hxj⟩ := hx
    have hij : i ≠ j := by
      intro h
      simp only [h] at hai
      exact hne (hai.symm.trans hxj)
    have habs : ((List.ofFn f).map Int.natAbs)[i]'(by simpa using hi) =
        ((List.ofFn f).map Int.natAbs)[j]'(by simpa using hj) := by
      simp only [List.getElem_map, hai, hxj, Int.natAbs_neg]
    exact hij ((hS.2.1.getElem_inj_iff).mp habs)
  · intro x hx
    rw [List.length_ofFn, SimpleGraph.mem_superEdgeGracefulTargetFinset_iff]
    have hdiv : (2 * m) / 2 = m := by omega
    rw [hdiv]
    rw [ofFn_revInvFn_eq, List.mem_append, List.mem_map] at hx
    rcases hx with hx | ⟨y, hy, rfl⟩
    · obtain ⟨h1, h2⟩ := hS.2.2 x hx
      refine ⟨?_, ?_, Or.inr ?_⟩ <;> omega
    · rw [List.mem_reverse] at hy
      obtain ⟨h1, h2⟩ := hS.2.2 y hy
      refine ⟨?_, ?_, Or.inr ?_⟩ <;> omega
  · rw [vertexSumList_ofFn, List.nodup_ofFn]
    intro u v huv
    rw [hv u, hv v] at huv
    exact Fin.ext (by omega)
  · intro y hy
    rw [List.length_ofFn]
    rw [vertexSumList_ofFn, List.mem_ofFn] at hy
    obtain ⟨v, rfl⟩ := hy
    rw [hv v, SimpleGraph.mem_superEdgeGracefulTargetFinset_iff]
    have hdiv : (2 * m + 1) / 2 = m := by omega
    have hodd : Odd (2 * m + 1) := ⟨m, rfl⟩
    rw [hdiv]
    exact ⟨by omega, by omega, Or.inl hodd⟩

end Helpers

/-! ### 2. Case 1: `n = 4k + 1` (`k ≥ 1`) -/

section Case1

private def case1Fn (k : ℕ) (i : Fin (2 * k)) : ℤ :=
  if i.val % 2 = 0 then (2 * k : ℤ) - (i.val / 2 : ℕ)
  else -((i.val / 2 : ℕ) + 1 : ℤ)

private lemma case1Fn_spec (k : ℕ) (i : Fin (2 * k)) :
    (i.val % 2 = 0 ∧ case1Fn k i = (2 * k : ℤ) - (i.val / 2 : ℕ) ∧
        (k + 1 : ℤ) ≤ case1Fn k i ∧ case1Fn k i ≤ 2 * k) ∨
      (i.val % 2 ≠ 0 ∧ case1Fn k i = -((i.val / 2 : ℕ) + 1 : ℤ) ∧
        (-k : ℤ) ≤ case1Fn k i ∧ case1Fn k i ≤ -1) := by
  dsimp only [case1Fn]
  split_ifs with he
  · exact Or.inl ⟨he, rfl, by omega, by omega⟩
  · exact Or.inr ⟨he, rfl, by omega, by omega⟩

private lemma isHalfSymmetricTarget_case1 (k : ℕ) :
    IsHalfSymmetricTarget (List.ofFn (case1Fn k)) (2 * k) := by
  refine isHalfSymmetricTarget_ofFn_int (case1Fn k) ?_ ?_
  · intro i j hij
    rcases case1Fn_spec k i with ⟨_, hi, hia, hib⟩ | ⟨_, hi, hia, hib⟩ <;>
      rcases case1Fn_spec k j with ⟨_, hj, hja, hjb⟩ | ⟨_, hj, hja, hjb⟩ <;>
      exact Fin.ext (by omega)
  · intro i
    rcases case1Fn_spec k i with ⟨_, _, h1, h2⟩ | ⟨_, _, h1, h2⟩ <;> omega

private lemma case1Fn_even {k : ℕ} (i : Fin (2 * k)) (h : i.val % 2 = 0) :
    case1Fn k i = (2 * k : ℤ) - (i.val / 2 : ℕ) := by
  dsimp only [case1Fn]
  split_ifs
  rfl

private lemma case1Fn_odd {k : ℕ} (i : Fin (2 * k)) (h : i.val % 2 ≠ 0) :
    case1Fn k i = -((i.val / 2 : ℕ) + 1 : ℤ) := by
  dsimp only [case1Fn]
  split_ifs <;> omega

private lemma ofFnVertexSum_revInvFn_case1 (k : ℕ) (v : Fin (2 * (2 * k) + 1)) :
    ofFnVertexSum (revInvFn (case1Fn k)) v = ((2 * k : ℕ) : ℤ) - v.val := by
  by_cases hv0 : v.val = 0
  · dsimp only [ofFnVertexSum, revInvFn]
    split_ifs <;> try omega
    rw [case1Fn_even ⟨v.val, by omega⟩ (by simp only; omega)]
    simp only
    omega
  · by_cases hv1 : v.val < 2 * k
    · dsimp only [ofFnVertexSum, revInvFn]
      split_ifs <;> try omega
      by_cases hp : v.val % 2 = 0
      · rw [case1Fn_odd ⟨v.val - 1, by omega⟩ (by simp only; omega),
          case1Fn_even ⟨v.val, by omega⟩ (by simp only; omega)]
        simp only
        omega
      · rw [case1Fn_even ⟨v.val - 1, by omega⟩ (by simp only; omega),
          case1Fn_odd ⟨v.val, by omega⟩ (by simp only; omega)]
        simp only
        omega
    · by_cases hv2 : v.val = 2 * k
      · dsimp only [ofFnVertexSum, revInvFn]
        split_ifs <;> try omega
        have hidx : (⟨2 * (2 * k) - 1 - v.val, by omega⟩ : Fin (2 * k)) =
            ⟨v.val - 1, by omega⟩ := Fin.ext (by simp only; omega)
        rw [hidx]
        omega
      · by_cases hv3 : v.val < 2 * (2 * k)
        · dsimp only [ofFnVertexSum, revInvFn]
          split_ifs <;> try omega
          by_cases hp : v.val % 2 = 0
          · rw [case1Fn_even ⟨2 * (2 * k) - 1 - (v.val - 1), by omega⟩ (by simp only; omega),
              case1Fn_odd ⟨2 * (2 * k) - 1 - v.val, by omega⟩ (by simp only; omega)]
            simp only
            omega
          · rw [case1Fn_odd ⟨2 * (2 * k) - 1 - (v.val - 1), by omega⟩ (by simp only; omega),
              case1Fn_even ⟨2 * (2 * k) - 1 - v.val, by omega⟩ (by simp only; omega)]
            simp only
            omega
        · dsimp only [ofFnVertexSum, revInvFn]
          split_ifs <;> try omega
          rw [case1Fn_even ⟨2 * (2 * k) - 1 - (v.val - 1), by omega⟩ (by simp only; omega)]
          simp only
          omega

/-- The path graph `P_{4k + 1}` is super edge-graceful for every `k : ℕ`. -/
theorem isSuperEdgeGraceful_pathGraph_four_mul_add_one (k : ℕ) :
    (SimpleGraph.pathGraph (4 * k + 1)).IsSuperEdgeGraceful := by
  have hlen : 2 * (2 * k) + 1 = 4 * k + 1 := by omega
  rw [← hlen]
  exact isSuperEdgeGraceful_pathGraph_of_rev_inv (case1Fn k)
    (isHalfSymmetricTarget_case1 k) (ofFnVertexSum_revInvFn_case1 k)

end Case1

/-! ### 3. Case 2: `n = 4k + 3` (`k ≥ 1`) -/

section Case2

private def case2Fn (k : ℕ) (i : Fin (2 * k + 1)) : ℤ :=
  if i.val % 2 = 0 then (2 * k + 1 : ℤ) - (i.val / 2 : ℕ)
  else -((i.val / 2 : ℕ) + 1 : ℤ)

private lemma case2Fn_spec (k : ℕ) (i : Fin (2 * k + 1)) :
    (i.val % 2 = 0 ∧ case2Fn k i = (2 * k + 1 : ℤ) - (i.val / 2 : ℕ) ∧
        (k + 1 : ℤ) ≤ case2Fn k i ∧ case2Fn k i ≤ 2 * k + 1) ∨
      (i.val % 2 ≠ 0 ∧ case2Fn k i = -((i.val / 2 : ℕ) + 1 : ℤ) ∧
        (-k : ℤ) ≤ case2Fn k i ∧ case2Fn k i ≤ -1) := by
  dsimp only [case2Fn]
  split_ifs with he
  · exact Or.inl ⟨he, rfl, by omega, by omega⟩
  · exact Or.inr ⟨he, rfl, by omega, by omega⟩

private lemma isHalfSymmetricTarget_case2 (k : ℕ) :
    IsHalfSymmetricTarget (List.ofFn (case2Fn k)) (2 * k + 1) := by
  refine isHalfSymmetricTarget_ofFn_int (case2Fn k) ?_ ?_
  · intro i j hij
    rcases case2Fn_spec k i with ⟨_, hi, hia, hib⟩ | ⟨_, hi, hia, hib⟩ <;>
      rcases case2Fn_spec k j with ⟨_, hj, hja, hjb⟩ | ⟨_, hj, hja, hjb⟩ <;>
      exact Fin.ext (by omega)
  · intro i
    rcases case2Fn_spec k i with ⟨_, _, h1, h2⟩ | ⟨_, _, h1, h2⟩ <;> omega

private lemma case2Fn_even {k : ℕ} (i : Fin (2 * k + 1)) (h : i.val % 2 = 0) :
    case2Fn k i = (2 * k + 1 : ℤ) - (i.val / 2 : ℕ) := by
  dsimp only [case2Fn]
  split_ifs
  rfl

private lemma case2Fn_odd {k : ℕ} (i : Fin (2 * k + 1)) (h : i.val % 2 ≠ 0) :
    case2Fn k i = -((i.val / 2 : ℕ) + 1 : ℤ) := by
  dsimp only [case2Fn]
  split_ifs <;> omega

private lemma ofFnVertexSum_revInvFn_case2 (k : ℕ) (v : Fin (2 * (2 * k + 1) + 1)) :
    ofFnVertexSum (revInvFn (case2Fn k)) v = ((2 * k + 1 : ℕ) : ℤ) - v.val := by
  by_cases hv0 : v.val = 0
  · dsimp only [ofFnVertexSum, revInvFn]
    split_ifs <;> try omega
    rw [case2Fn_even ⟨v.val, by omega⟩ (by simp only; omega)]
    simp only
    omega
  · by_cases hv1 : v.val < 2 * k + 1
    · dsimp only [ofFnVertexSum, revInvFn]
      split_ifs <;> try omega
      by_cases hp : v.val % 2 = 0
      · rw [case2Fn_odd ⟨v.val - 1, by omega⟩ (by simp only; omega),
          case2Fn_even ⟨v.val, by omega⟩ (by simp only; omega)]
        simp only
        omega
      · rw [case2Fn_even ⟨v.val - 1, by omega⟩ (by simp only; omega),
          case2Fn_odd ⟨v.val, by omega⟩ (by simp only; omega)]
        simp only
        omega
    · by_cases hv2 : v.val = 2 * k + 1
      · dsimp only [ofFnVertexSum, revInvFn]
        split_ifs <;> try omega
        have hidx : (⟨2 * (2 * k + 1) - 1 - v.val, by omega⟩ : Fin (2 * k + 1)) =
            ⟨v.val - 1, by omega⟩ := Fin.ext (by simp only; omega)
        rw [hidx]
        omega
      · by_cases hv3 : v.val < 2 * (2 * k + 1)
        · dsimp only [ofFnVertexSum, revInvFn]
          split_ifs <;> try omega
          by_cases hp : v.val % 2 = 0
          · rw [case2Fn_even ⟨2 * (2 * k + 1) - 1 - (v.val - 1), by omega⟩ (by simp only; omega),
              case2Fn_odd ⟨2 * (2 * k + 1) - 1 - v.val, by omega⟩ (by simp only; omega)]
            simp only
            omega
          · rw [case2Fn_odd ⟨2 * (2 * k + 1) - 1 - (v.val - 1), by omega⟩ (by simp only; omega),
              case2Fn_even ⟨2 * (2 * k + 1) - 1 - v.val, by omega⟩ (by simp only; omega)]
            simp only
            omega
        · dsimp only [ofFnVertexSum, revInvFn]
          split_ifs <;> try omega
          rw [case2Fn_even ⟨2 * (2 * k + 1) - 1 - (v.val - 1), by omega⟩ (by simp only; omega)]
          simp only
          omega

/-- The path graph `P_{4k + 3}` is super edge-graceful for every `k : ℕ`. -/
theorem isSuperEdgeGraceful_pathGraph_four_mul_add_three (k : ℕ) :
    (SimpleGraph.pathGraph (4 * k + 3)).IsSuperEdgeGraceful := by
  have hlen : 2 * (2 * k + 1) + 1 = 4 * k + 3 := by omega
  rw [← hlen]
  exact isSuperEdgeGraceful_pathGraph_of_rev_inv (case2Fn k)
    (isHalfSymmetricTarget_case2 k) (ofFnVertexSum_revInvFn_case2 k)

end Case2

/-! ### 4. Case 3: `n = 8k` (`k ≥ 1`) -/

section Case3

private def case3Fn (k : ℕ) (i : Fin (4 * k - 1)) : ℤ :=
  if i.val < 2 * k - 1 then
    if i.val % 2 = 0 then (4 * k - 1 : ℤ) - (i.val / 2 : ℕ)
    else -((i.val / 2 : ℕ) + 1 : ℤ)
  else if i.val = 2 * k - 1 then (k : ℤ)
  else
    let t := i.val - 2 * k
    if t % 2 = 0 then (-3 * k + 1 : ℤ) + (t / 2 : ℕ)
    else (k + 1 : ℤ) + (t / 2 : ℕ)

private lemma case3Fn_spec {k : ℕ} (hk : 1 ≤ k) (i : Fin (4 * k - 1)) :
    (i.val < 2 * k - 1 ∧ i.val % 2 = 0 ∧
        case3Fn k i = (4 * k - 1 : ℤ) - (i.val / 2 : ℕ) ∧
        (3 * k : ℤ) ≤ case3Fn k i ∧ case3Fn k i ≤ 4 * k - 1) ∨
      (i.val < 2 * k - 1 ∧ i.val % 2 ≠ 0 ∧
        case3Fn k i = -((i.val / 2 : ℕ) + 1 : ℤ) ∧
        (-(k - 1 : ℤ)) ≤ case3Fn k i ∧ case3Fn k i ≤ -1) ∨
      (i.val = 2 * k - 1 ∧ case3Fn k i = (k : ℤ)) ∨
      (2 * k ≤ i.val ∧ (i.val - 2 * k) % 2 = 0 ∧
        case3Fn k i = (-3 * k + 1 : ℤ) + ((i.val - 2 * k) / 2 : ℕ) ∧
        (-3 * k + 1 : ℤ) ≤ case3Fn k i ∧ case3Fn k i ≤ -2 * k) ∨
      (2 * k ≤ i.val ∧ (i.val - 2 * k) % 2 ≠ 0 ∧
        case3Fn k i = (k + 1 : ℤ) + ((i.val - 2 * k) / 2 : ℕ) ∧
        (k + 1 : ℤ) ≤ case3Fn k i ∧ case3Fn k i ≤ 2 * k - 1) := by
  dsimp only [case3Fn]
  split_ifs with h1 h2 h3 h4
  · exact Or.inl ⟨h1, h2, rfl, by omega, by omega⟩
  · exact Or.inr (Or.inl ⟨h1, h2, rfl, by omega, by omega⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h3, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, h4, rfl, by omega, by omega⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, h4, rfl, by omega, by omega⟩)))

private lemma case3Fn_b1 {k : ℕ} (i : Fin (4 * k - 1)) (h1 : i.val < 2 * k - 1)
    (h2 : i.val % 2 = 0) : case3Fn k i = (4 * k - 1 : ℤ) - (i.val / 2 : ℕ) := by
  dsimp only [case3Fn]
  split_ifs
  rfl

private lemma case3Fn_b2 {k : ℕ} (i : Fin (4 * k - 1)) (h1 : i.val < 2 * k - 1)
    (h2 : i.val % 2 ≠ 0) : case3Fn k i = -((i.val / 2 : ℕ) + 1 : ℤ) := by
  dsimp only [case3Fn]
  split_ifs
  rfl

private lemma case3Fn_b3 {k : ℕ} (i : Fin (4 * k - 1)) (h1 : i.val = 2 * k - 1) :
    case3Fn k i = (k : ℤ) := by
  dsimp only [case3Fn]
  split_ifs <;> omega

private lemma case3Fn_b4 {k : ℕ} (i : Fin (4 * k - 1)) (h1 : 2 * k ≤ i.val)
    (h2 : (i.val - 2 * k) % 2 = 0) :
    case3Fn k i = (-3 * k + 1 : ℤ) + ((i.val - 2 * k) / 2 : ℕ) := by
  dsimp only [case3Fn]
  split_ifs <;> omega

private lemma case3Fn_b5 {k : ℕ} (i : Fin (4 * k - 1)) (h1 : 2 * k ≤ i.val)
    (h2 : (i.val - 2 * k) % 2 ≠ 0) :
    case3Fn k i = (k + 1 : ℤ) + ((i.val - 2 * k) / 2 : ℕ) := by
  dsimp only [case3Fn]
  split_ifs <;> omega

private lemma isHalfSymmetricTarget_case3 {k : ℕ} (hk : 1 ≤ k) :
    IsHalfSymmetricTarget (List.ofFn (case3Fn k)) (4 * k - 1) := by
  refine isHalfSymmetricTarget_ofFn_int (case3Fn k) ?_ ?_
  · intro i j hij
    rcases case3Fn_spec hk i with ⟨_, _, hi, hia, hib⟩ | ⟨_, _, hi, hia, hib⟩ |
        ⟨_, hi⟩ | ⟨_, _, hi, hia, hib⟩ | ⟨_, _, hi, hia, hib⟩ <;>
      rcases case3Fn_spec hk j with ⟨_, _, hj, hja, hjb⟩ | ⟨_, _, hj, hja, hjb⟩ |
          ⟨_, hj⟩ | ⟨_, _, hj, hja, hjb⟩ | ⟨_, _, hj, hja, hjb⟩ <;>
      exact Fin.ext (by omega)
  · intro i
    rcases case3Fn_spec hk i with ⟨_, _, _, h1, h2⟩ | ⟨_, _, _, h1, h2⟩ |
        ⟨_, h1⟩ | ⟨_, _, _, h1, h2⟩ | ⟨_, _, _, h1, h2⟩ <;> omega

private lemma ofFnVertexSum_case3_spec {k : ℕ} (hk : 1 ≤ k) (v : Fin (4 * k - 1 + 1)) :
    (v.val = 0 ∧ ofFnVertexSum (case3Fn k) v = (4 * k - 1 : ℤ)) ∨
      (1 ≤ v.val ∧ v.val ≤ 2 * k - 2 ∧
        ofFnVertexSum (case3Fn k) v = (4 * k - 1 : ℤ) - v.val ∧
        (2 * k + 1 : ℤ) ≤ ofFnVertexSum (case3Fn k) v ∧
        ofFnVertexSum (case3Fn k) v ≤ 4 * k - 2) ∨
      (v.val = 2 * k - 1 ∧ ofFnVertexSum (case3Fn k) v = (4 * k : ℤ)) ∨
      (v.val = 2 * k ∧ ofFnVertexSum (case3Fn k) v = (-2 * k + 1 : ℤ)) ∨
      (2 * k + 1 ≤ v.val ∧ v.val ≤ 4 * k - 2 ∧
        ofFnVertexSum (case3Fn k) v = (-4 * k + 1 : ℤ) + v.val ∧
        (-2 * k + 2 : ℤ) ≤ ofFnVertexSum (case3Fn k) v ∧
        ofFnVertexSum (case3Fn k) v ≤ -1) ∨
      (v.val = 4 * k - 1 ∧ ofFnVertexSum (case3Fn k) v = (-2 * k : ℤ)) := by
  by_cases hv0 : v.val = 0
  · refine Or.inl ⟨hv0, ?_⟩
    dsimp only [ofFnVertexSum]
    split_ifs <;> try omega
    rw [case3Fn_b1 ⟨v.val, by omega⟩ (by simp only; omega) (by simp only; omega)]
    simp only
    omega
  · by_cases hv1 : v.val ≤ 2 * k - 2
    · have hsum : ofFnVertexSum (case3Fn k) v = (4 * k - 1 : ℤ) - v.val := by
        dsimp only [ofFnVertexSum]
        split_ifs <;> try omega
        by_cases hp : v.val % 2 = 0
        · rw [case3Fn_b2 ⟨v.val - 1, by omega⟩ (by simp only; omega) (by simp only; omega),
            case3Fn_b1 ⟨v.val, by omega⟩ (by simp only; omega) (by simp only; omega)]
          simp only
          omega
        · rw [case3Fn_b1 ⟨v.val - 1, by omega⟩ (by simp only; omega) (by simp only; omega),
            case3Fn_b2 ⟨v.val, by omega⟩ (by simp only; omega) (by simp only; omega)]
          simp only
          omega
      exact Or.inr (Or.inl ⟨by omega, hv1, hsum, by omega, by omega⟩)
    · by_cases hv2 : v.val = 2 * k - 1
      · refine Or.inr (Or.inr (Or.inl ⟨hv2, ?_⟩))
        dsimp only [ofFnVertexSum]
        split_ifs <;> try omega
        rw [case3Fn_b1 ⟨v.val - 1, by omega⟩ (by simp only; omega) (by simp only; omega),
          case3Fn_b3 ⟨v.val, by omega⟩ (by simp only; omega)]
        simp only
        omega
      · by_cases hv3 : v.val = 2 * k
        · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨hv3, ?_⟩)))
          dsimp only [ofFnVertexSum]
          split_ifs <;> try omega
          rw [case3Fn_b3 ⟨v.val - 1, by omega⟩ (by simp only; omega),
            case3Fn_b4 ⟨v.val, by omega⟩ (by simp only; omega) (by simp only; omega)]
          simp only
          omega
        · by_cases hv4 : v.val ≤ 4 * k - 2
          · have hsum : ofFnVertexSum (case3Fn k) v = (-4 * k + 1 : ℤ) + v.val := by
              dsimp only [ofFnVertexSum]
              split_ifs <;> try omega
              by_cases hp : (v.val - 2 * k) % 2 = 0
              · rw [case3Fn_b5 ⟨v.val - 1, by omega⟩ (by simp only; omega) (by simp only; omega),
                  case3Fn_b4 ⟨v.val, by omega⟩ (by simp only; omega) (by simp only; omega)]
                simp only
                omega
              · rw [case3Fn_b4 ⟨v.val - 1, by omega⟩ (by simp only; omega) (by simp only; omega),
                  case3Fn_b5 ⟨v.val, by omega⟩ (by simp only; omega) (by simp only; omega)]
                simp only
                omega
            exact Or.inr
              (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, hv4, hsum, by omega, by omega⟩))))
          · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, ?_⟩))))
            dsimp only [ofFnVertexSum]
            split_ifs <;> try omega
            rw [case3Fn_b4 ⟨v.val - 1, by omega⟩ (by simp only; omega) (by simp only; omega)]
            simp only
            omega

private lemma isHalfSymmetricTarget_vertexSum_case3 {k : ℕ} (hk : 1 ≤ k) :
    IsHalfSymmetricTarget (vertexSumList (List.ofFn (case3Fn k))) (4 * k - 1 + 1) := by
  rw [vertexSumList_ofFn]
  refine isHalfSymmetricTarget_ofFn_int (ofFnVertexSum (case3Fn k)) ?_ ?_
  · intro u v huv
    rcases ofFnVertexSum_case3_spec hk u with ⟨_, hu⟩ | ⟨_, _, hu, hua, hub⟩ |
        ⟨_, hu⟩ | ⟨_, hu⟩ | ⟨_, _, hu, hua, hub⟩ | ⟨_, hu⟩ <;>
      rcases ofFnVertexSum_case3_spec hk v with ⟨_, hv⟩ | ⟨_, _, hv, hva, hvb⟩ |
          ⟨_, hv⟩ | ⟨_, hv⟩ | ⟨_, _, hv, hva, hvb⟩ | ⟨_, hv⟩ <;>
      exact Fin.ext (by omega)
  · intro v
    rcases ofFnVertexSum_case3_spec hk v with ⟨_, h1⟩ | ⟨_, _, _, h1, h2⟩ |
        ⟨_, h1⟩ | ⟨_, h1⟩ | ⟨_, _, _, h1, h2⟩ | ⟨_, h1⟩ <;> omega

/-- The path graph `P_{8k}` is super edge-graceful for every `k ≥ 1`. -/
theorem isSuperEdgeGraceful_pathGraph_eight_mul {k : ℕ} (hk : 1 ≤ k) :
    (SimpleGraph.pathGraph (8 * k)).IsSuperEdgeGraceful := by
  let L := List.ofFn (case3Fn k)
  have hlenL : L.length = 4 * k - 1 := List.length_ofFn
  have hlen : 2 * (L.length + 1) = 8 * k := by omega
  rw [← hlen]
  refine isSuperEdgeGraceful_pathGraph_of_inv_join ?_ ?_
  · rw [hlenL]
    exact isHalfSymmetricTarget_case3 hk
  · rw [hlenL]
    exact isHalfSymmetricTarget_vertexSum_case3 hk

end Case3

/-! ### 5. Case 4: `n = 8k + 6` (`k ≥ 1`) -/

section Case4

private def case4Fn (k : ℕ) (i : Fin (4 * k + 2)) : ℤ :=
  if i.val < 2 * k + 1 then
    if i.val % 2 = 0 then (4 * k + 2 : ℤ) - (i.val / 2 : ℕ)
    else -((i.val / 2 : ℕ) + 1 : ℤ)
  else
    let t := i.val - (2 * k + 1)
    if t % 2 = 0 then (k + 1 : ℤ) + (t / 2 : ℕ)
    else (-3 * k - 1 : ℤ) + (t / 2 : ℕ)

private lemma case4Fn_spec (k : ℕ) (i : Fin (4 * k + 2)) :
    (i.val < 2 * k + 1 ∧ i.val % 2 = 0 ∧
        case4Fn k i = (4 * k + 2 : ℤ) - (i.val / 2 : ℕ) ∧
        (3 * k + 2 : ℤ) ≤ case4Fn k i ∧ case4Fn k i ≤ 4 * k + 2) ∨
      (i.val < 2 * k + 1 ∧ i.val % 2 ≠ 0 ∧
        case4Fn k i = -((i.val / 2 : ℕ) + 1 : ℤ) ∧
        (-k : ℤ) ≤ case4Fn k i ∧ case4Fn k i ≤ -1) ∨
      (2 * k + 1 ≤ i.val ∧ (i.val - (2 * k + 1)) % 2 = 0 ∧
        case4Fn k i = (k + 1 : ℤ) + ((i.val - (2 * k + 1)) / 2 : ℕ) ∧
        (k + 1 : ℤ) ≤ case4Fn k i ∧ case4Fn k i ≤ 2 * k + 1) ∨
      (2 * k + 1 ≤ i.val ∧ (i.val - (2 * k + 1)) % 2 ≠ 0 ∧
        case4Fn k i = (-3 * k - 1 : ℤ) + ((i.val - (2 * k + 1)) / 2 : ℕ) ∧
        (-3 * k - 1 : ℤ) ≤ case4Fn k i ∧ case4Fn k i ≤ -2 * k - 2) := by
  dsimp only [case4Fn]
  split_ifs with h1 h2 h3
  · exact Or.inl ⟨h1, h2, rfl, by omega, by omega⟩
  · exact Or.inr (Or.inl ⟨h1, h2, rfl, by omega, by omega⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨by omega, h3, rfl, by omega, by omega⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨by omega, h3, rfl, by omega, by omega⟩))

private lemma case4Fn_b1 {k : ℕ} (i : Fin (4 * k + 2)) (h1 : i.val < 2 * k + 1)
    (h2 : i.val % 2 = 0) : case4Fn k i = (4 * k + 2 : ℤ) - (i.val / 2 : ℕ) := by
  dsimp only [case4Fn]
  split_ifs
  rfl

private lemma case4Fn_b2 {k : ℕ} (i : Fin (4 * k + 2)) (h1 : i.val < 2 * k + 1)
    (h2 : i.val % 2 ≠ 0) : case4Fn k i = -((i.val / 2 : ℕ) + 1 : ℤ) := by
  dsimp only [case4Fn]
  split_ifs
  rfl

private lemma case4Fn_b3 {k : ℕ} (i : Fin (4 * k + 2)) (h1 : 2 * k + 1 ≤ i.val)
    (h2 : (i.val - (2 * k + 1)) % 2 = 0) :
    case4Fn k i = (k + 1 : ℤ) + ((i.val - (2 * k + 1)) / 2 : ℕ) := by
  dsimp only [case4Fn]
  split_ifs <;> omega

private lemma case4Fn_b4 {k : ℕ} (i : Fin (4 * k + 2)) (h1 : 2 * k + 1 ≤ i.val)
    (h2 : (i.val - (2 * k + 1)) % 2 ≠ 0) :
    case4Fn k i = (-3 * k - 1 : ℤ) + ((i.val - (2 * k + 1)) / 2 : ℕ) := by
  dsimp only [case4Fn]
  split_ifs <;> omega

private lemma isHalfSymmetricTarget_case4 (k : ℕ) :
    IsHalfSymmetricTarget (List.ofFn (case4Fn k)) (4 * k + 2) := by
  refine isHalfSymmetricTarget_ofFn_int (case4Fn k) ?_ ?_
  · intro i j hij
    rcases case4Fn_spec k i with ⟨_, _, hi, hia, hib⟩ | ⟨_, _, hi, hia, hib⟩ |
        ⟨_, _, hi, hia, hib⟩ | ⟨_, _, hi, hia, hib⟩ <;>
      rcases case4Fn_spec k j with ⟨_, _, hj, hja, hjb⟩ | ⟨_, _, hj, hja, hjb⟩ |
          ⟨_, _, hj, hja, hjb⟩ | ⟨_, _, hj, hja, hjb⟩ <;>
      exact Fin.ext (by omega)
  · intro i
    rcases case4Fn_spec k i with ⟨_, _, _, h1, h2⟩ | ⟨_, _, _, h1, h2⟩ |
        ⟨_, _, _, h1, h2⟩ | ⟨_, _, _, h1, h2⟩ <;> omega

private lemma ofFnVertexSum_case4_spec (k : ℕ) (v : Fin (4 * k + 2 + 1)) :
    (v.val = 0 ∧ ofFnVertexSum (case4Fn k) v = (4 * k + 2 : ℤ)) ∨
      (1 ≤ v.val ∧ v.val ≤ 2 * k ∧
        ofFnVertexSum (case4Fn k) v = (4 * k + 2 : ℤ) - v.val ∧
        (2 * k + 2 : ℤ) ≤ ofFnVertexSum (case4Fn k) v ∧
        ofFnVertexSum (case4Fn k) v ≤ 4 * k + 1) ∨
      (v.val = 2 * k + 1 ∧ ofFnVertexSum (case4Fn k) v = (4 * k + 3 : ℤ)) ∨
      (2 * k + 2 ≤ v.val ∧ v.val ≤ 4 * k + 1 ∧
        ofFnVertexSum (case4Fn k) v = (-4 * k - 2 : ℤ) + v.val ∧
        (-2 * k : ℤ) ≤ ofFnVertexSum (case4Fn k) v ∧
        ofFnVertexSum (case4Fn k) v ≤ -1) ∨
      (v.val = 4 * k + 2 ∧ ofFnVertexSum (case4Fn k) v = (2 * k + 1 : ℤ)) := by
  by_cases hv0 : v.val = 0
  · refine Or.inl ⟨hv0, ?_⟩
    dsimp only [ofFnVertexSum]
    split_ifs <;> try omega
    rw [case4Fn_b1 ⟨v.val, by omega⟩ (by simp only; omega) (by simp only; omega)]
    simp only
    omega
  · by_cases hv1 : v.val ≤ 2 * k
    · have hsum : ofFnVertexSum (case4Fn k) v = (4 * k + 2 : ℤ) - v.val := by
        dsimp only [ofFnVertexSum]
        split_ifs <;> try omega
        by_cases hp : v.val % 2 = 0
        · rw [case4Fn_b2 ⟨v.val - 1, by omega⟩ (by simp only; omega) (by simp only; omega),
            case4Fn_b1 ⟨v.val, by omega⟩ (by simp only; omega) (by simp only; omega)]
          simp only
          omega
        · rw [case4Fn_b1 ⟨v.val - 1, by omega⟩ (by simp only; omega) (by simp only; omega),
            case4Fn_b2 ⟨v.val, by omega⟩ (by simp only; omega) (by simp only; omega)]
          simp only
          omega
      exact Or.inr (Or.inl ⟨by omega, hv1, hsum, by omega, by omega⟩)
    · by_cases hv2 : v.val = 2 * k + 1
      · refine Or.inr (Or.inr (Or.inl ⟨hv2, ?_⟩))
        dsimp only [ofFnVertexSum]
        split_ifs <;> try omega
        rw [case4Fn_b1 ⟨v.val - 1, by omega⟩ (by simp only; omega) (by simp only; omega),
          case4Fn_b3 ⟨v.val, by omega⟩ (by simp only; omega) (by simp only; omega)]
        simp only
        omega
      · by_cases hv3 : v.val ≤ 4 * k + 1
        · have hsum : ofFnVertexSum (case4Fn k) v = (-4 * k - 2 : ℤ) + v.val := by
            dsimp only [ofFnVertexSum]
            split_ifs <;> try omega
            by_cases hp : (v.val - (2 * k + 1)) % 2 = 0
            · rw [case4Fn_b4 ⟨v.val - 1, by omega⟩ (by simp only; omega) (by simp only; omega),
                case4Fn_b3 ⟨v.val, by omega⟩ (by simp only; omega) (by simp only; omega)]
              simp only
              omega
            · rw [case4Fn_b3 ⟨v.val - 1, by omega⟩ (by simp only; omega) (by simp only; omega),
                case4Fn_b4 ⟨v.val, by omega⟩ (by simp only; omega) (by simp only; omega)]
              simp only
              omega
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, hv3, hsum, by omega, by omega⟩)))
        · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, ?_⟩)))
          dsimp only [ofFnVertexSum]
          split_ifs <;> try omega
          rw [case4Fn_b3 ⟨v.val - 1, by omega⟩ (by simp only; omega) (by simp only; omega)]
          simp only
          omega

private lemma isHalfSymmetricTarget_vertexSum_case4 (k : ℕ) :
    IsHalfSymmetricTarget (vertexSumList (List.ofFn (case4Fn k))) (4 * k + 2 + 1) := by
  rw [vertexSumList_ofFn]
  refine isHalfSymmetricTarget_ofFn_int (ofFnVertexSum (case4Fn k)) ?_ ?_
  · intro u v huv
    rcases ofFnVertexSum_case4_spec k u with ⟨_, hu⟩ | ⟨_, _, hu, hua, hub⟩ |
        ⟨_, hu⟩ | ⟨_, _, hu, hua, hub⟩ | ⟨_, hu⟩ <;>
      rcases ofFnVertexSum_case4_spec k v with ⟨_, hv⟩ | ⟨_, _, hv, hva, hvb⟩ |
          ⟨_, hv⟩ | ⟨_, _, hv, hva, hvb⟩ | ⟨_, hv⟩ <;>
      exact Fin.ext (by omega)
  · intro v
    rcases ofFnVertexSum_case4_spec k v with ⟨_, h1⟩ | ⟨_, _, _, h1, h2⟩ |
        ⟨_, h1⟩ | ⟨_, _, _, h1, h2⟩ | ⟨_, h1⟩ <;> omega

/-- The path graph `P_{8k + 6}` is super edge-graceful for every `k : ℕ`. -/
theorem isSuperEdgeGraceful_pathGraph_eight_mul_add_six (k : ℕ) :
    (SimpleGraph.pathGraph (8 * k + 6)).IsSuperEdgeGraceful := by
  let L := List.ofFn (case4Fn k)
  have hlenL : L.length = 4 * k + 2 := List.length_ofFn
  have hlen : 2 * (L.length + 1) = 8 * k + 6 := by omega
  rw [← hlen]
  refine isSuperEdgeGraceful_pathGraph_of_inv_join ?_ ?_
  · rw [hlenL]
    exact isHalfSymmetricTarget_case4 k
  · rw [hlenL]
    exact isHalfSymmetricTarget_vertexSum_case4 k

end Case4

/-! ### 6. Case 5: `n = 8k + 4` (`k ≥ 1`) -/

section Case5

private def case5Q1Fn (k : ℕ) (i : Fin (4 * k + 2)) : ℤ :=
  if i.val < 2 * k + 1 then
    if i.val % 2 = 0 then (2 * k + 1 : ℤ) - (i.val / 2 : ℕ)
    else (-2 * k - 2 : ℤ) - (i.val / 2 : ℕ)
  else if i.val < 4 * k + 1 then
    let t := i.val - (2 * k + 1)
    if t % 2 = 0 then (3 * k + 1 : ℤ) - (t / 2 : ℕ)
    else (-k - 1 : ℤ) - (t / 2 : ℕ)
  else (-2 * k - 1 : ℤ)

private lemma case5Q1Fn_spec (k : ℕ) (i : Fin (4 * k + 2)) :
    (i.val < 2 * k + 1 ∧ i.val % 2 = 0 ∧
        case5Q1Fn k i = (2 * k + 1 : ℤ) - (i.val / 2 : ℕ) ∧
        (k + 1 : ℤ) ≤ case5Q1Fn k i ∧ case5Q1Fn k i ≤ 2 * k + 1) ∨
      (i.val < 2 * k + 1 ∧ i.val % 2 ≠ 0 ∧
        case5Q1Fn k i = (-2 * k - 2 : ℤ) - (i.val / 2 : ℕ) ∧
        (-3 * k - 1 : ℤ) ≤ case5Q1Fn k i ∧ case5Q1Fn k i ≤ -2 * k - 2) ∨
      (2 * k + 1 ≤ i.val ∧ i.val < 4 * k + 1 ∧ (i.val - (2 * k + 1)) % 2 = 0 ∧
        case5Q1Fn k i = (3 * k + 1 : ℤ) - ((i.val - (2 * k + 1)) / 2 : ℕ) ∧
        (2 * k + 2 : ℤ) ≤ case5Q1Fn k i ∧ case5Q1Fn k i ≤ 3 * k + 1) ∨
      (2 * k + 1 ≤ i.val ∧ i.val < 4 * k + 1 ∧ (i.val - (2 * k + 1)) % 2 ≠ 0 ∧
        case5Q1Fn k i = (-k - 1 : ℤ) - ((i.val - (2 * k + 1)) / 2 : ℕ) ∧
        (-2 * k : ℤ) ≤ case5Q1Fn k i ∧ case5Q1Fn k i ≤ -k - 1) ∨
      (i.val = 4 * k + 1 ∧ case5Q1Fn k i = (-2 * k - 1 : ℤ)) := by
  dsimp only [case5Q1Fn]
  split_ifs with h1 h2 h3 h4
  · exact Or.inl ⟨h1, h2, rfl, by omega, by omega⟩
  · exact Or.inr (Or.inl ⟨h1, h2, rfl, by omega, by omega⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨by omega, h3, h4, rfl, by omega, by omega⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, h3, h4, rfl, by omega, by omega⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, rfl⟩)))

private lemma case5Q1Fn_b1 {k : ℕ} (i : Fin (4 * k + 2)) (h1 : i.val < 2 * k + 1)
    (h2 : i.val % 2 = 0) : case5Q1Fn k i = (2 * k + 1 : ℤ) - (i.val / 2 : ℕ) := by
  dsimp only [case5Q1Fn]
  split_ifs
  rfl

private lemma case5Q1Fn_b2 {k : ℕ} (i : Fin (4 * k + 2)) (h1 : i.val < 2 * k + 1)
    (h2 : i.val % 2 ≠ 0) : case5Q1Fn k i = (-2 * k - 2 : ℤ) - (i.val / 2 : ℕ) := by
  dsimp only [case5Q1Fn]
  split_ifs
  rfl

private lemma case5Q1Fn_b3 {k : ℕ} (i : Fin (4 * k + 2)) (h1 : 2 * k + 1 ≤ i.val)
    (h2 : i.val < 4 * k + 1) (h3 : (i.val - (2 * k + 1)) % 2 = 0) :
    case5Q1Fn k i = (3 * k + 1 : ℤ) - ((i.val - (2 * k + 1)) / 2 : ℕ) := by
  dsimp only [case5Q1Fn]
  split_ifs <;> omega

private lemma case5Q1Fn_b4 {k : ℕ} (i : Fin (4 * k + 2)) (h1 : 2 * k + 1 ≤ i.val)
    (h2 : i.val < 4 * k + 1) (h3 : (i.val - (2 * k + 1)) % 2 ≠ 0) :
    case5Q1Fn k i = (-k - 1 : ℤ) - ((i.val - (2 * k + 1)) / 2 : ℕ) := by
  dsimp only [case5Q1Fn]
  split_ifs <;> omega

private lemma case5Q1Fn_b5 {k : ℕ} (i : Fin (4 * k + 2)) (h1 : i.val = 4 * k + 1) :
    case5Q1Fn k i = (-2 * k - 1 : ℤ) := by
  dsimp only [case5Q1Fn]
  split_ifs <;> omega

private def case5Q2Fn (k : ℕ) (i : Fin (4 * k)) : ℤ :=
  if i.val < 2 * k then
    if i.val % 2 = 0 then (4 * k + 1 : ℤ) - (i.val / 2 : ℕ)
    else -((i.val / 2 : ℕ) + 1 : ℤ)
  else
    let t := i.val - 2 * k
    if t % 2 = 0 then (-3 * k - 2 : ℤ) - (t / 2 : ℕ)
    else (k : ℤ) - (t / 2 : ℕ)

private lemma case5Q2Fn_spec (k : ℕ) (i : Fin (4 * k)) :
    (i.val < 2 * k ∧ i.val % 2 = 0 ∧
        case5Q2Fn k i = (4 * k + 1 : ℤ) - (i.val / 2 : ℕ) ∧
        (3 * k + 2 : ℤ) ≤ case5Q2Fn k i ∧ case5Q2Fn k i ≤ 4 * k + 1) ∨
      (i.val < 2 * k ∧ i.val % 2 ≠ 0 ∧
        case5Q2Fn k i = -((i.val / 2 : ℕ) + 1 : ℤ) ∧
        (-k : ℤ) ≤ case5Q2Fn k i ∧ case5Q2Fn k i ≤ -1) ∨
      (2 * k ≤ i.val ∧ (i.val - 2 * k) % 2 = 0 ∧
        case5Q2Fn k i = (-3 * k - 2 : ℤ) - ((i.val - 2 * k) / 2 : ℕ) ∧
        (-4 * k - 1 : ℤ) ≤ case5Q2Fn k i ∧ case5Q2Fn k i ≤ -3 * k - 2) ∨
      (2 * k ≤ i.val ∧ (i.val - 2 * k) % 2 ≠ 0 ∧
        case5Q2Fn k i = (k : ℤ) - ((i.val - 2 * k) / 2 : ℕ) ∧
        (1 : ℤ) ≤ case5Q2Fn k i ∧ case5Q2Fn k i ≤ k) := by
  dsimp only [case5Q2Fn]
  split_ifs with h1 h2 h3
  · exact Or.inl ⟨h1, h2, rfl, by omega, by omega⟩
  · exact Or.inr (Or.inl ⟨h1, h2, rfl, by omega, by omega⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨by omega, h3, rfl, by omega, by omega⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨by omega, h3, rfl, by omega, by omega⟩))

private lemma case5Q2Fn_b1 {k : ℕ} (i : Fin (4 * k)) (h1 : i.val < 2 * k)
    (h2 : i.val % 2 = 0) : case5Q2Fn k i = (4 * k + 1 : ℤ) - (i.val / 2 : ℕ) := by
  dsimp only [case5Q2Fn]
  split_ifs
  rfl

private lemma case5Q2Fn_b2 {k : ℕ} (i : Fin (4 * k)) (h1 : i.val < 2 * k)
    (h2 : i.val % 2 ≠ 0) : case5Q2Fn k i = -((i.val / 2 : ℕ) + 1 : ℤ) := by
  dsimp only [case5Q2Fn]
  split_ifs
  rfl

private lemma case5Q2Fn_b3 {k : ℕ} (i : Fin (4 * k)) (h1 : 2 * k ≤ i.val)
    (h2 : (i.val - 2 * k) % 2 = 0) :
    case5Q2Fn k i = (-3 * k - 2 : ℤ) - ((i.val - 2 * k) / 2 : ℕ) := by
  dsimp only [case5Q2Fn]
  split_ifs <;> omega

private lemma case5Q2Fn_b4 {k : ℕ} (i : Fin (4 * k)) (h1 : 2 * k ≤ i.val)
    (h2 : (i.val - 2 * k) % 2 ≠ 0) :
    case5Q2Fn k i = (k : ℤ) - ((i.val - 2 * k) / 2 : ℕ) := by
  dsimp only [case5Q2Fn]
  split_ifs <;> omega

private lemma case5Q1Fn_injective (k : ℕ) : Function.Injective (case5Q1Fn k) := by
  intro i j hij
  rcases case5Q1Fn_spec k i with ⟨_, _, hi, hia, hib⟩ | ⟨_, _, hi, hia, hib⟩ |
      ⟨_, _, _, hi, hia, hib⟩ | ⟨_, _, _, hi, hia, hib⟩ | ⟨_, hi⟩ <;>
    rcases case5Q1Fn_spec k j with ⟨_, _, hj, hja, hjb⟩ | ⟨_, _, hj, hja, hjb⟩ |
        ⟨_, _, _, hj, hja, hjb⟩ | ⟨_, _, _, hj, hja, hjb⟩ | ⟨_, hj⟩ <;>
    exact Fin.ext (by omega)

private lemma case5Q2Fn_injective (k : ℕ) : Function.Injective (case5Q2Fn k) := by
  intro i j hij
  rcases case5Q2Fn_spec k i with ⟨_, _, hi, hia, hib⟩ | ⟨_, _, hi, hia, hib⟩ |
      ⟨_, _, hi, hia, hib⟩ | ⟨_, _, hi, hia, hib⟩ <;>
    rcases case5Q2Fn_spec k j with ⟨_, _, hj, hja, hjb⟩ | ⟨_, _, hj, hja, hjb⟩ |
        ⟨_, _, hj, hja, hjb⟩ | ⟨_, _, hj, hja, hjb⟩ <;>
    exact Fin.ext (by omega)

private lemma ofFnVertexSum_case5Q1_spec {k : ℕ} (hk : 1 ≤ k) (v : Fin (4 * k + 2 + 1)) :
    (v.val = 0 ∧ ofFnVertexSum (case5Q1Fn k) v = (2 * k + 1 : ℤ)) ∨
      (1 ≤ v.val ∧ v.val ≤ 2 * k ∧
        ofFnVertexSum (case5Q1Fn k) v = -(v.val : ℤ) ∧
        (-2 * k : ℤ) ≤ ofFnVertexSum (case5Q1Fn k) v ∧
        ofFnVertexSum (case5Q1Fn k) v ≤ -1) ∨
      (v.val = 2 * k + 1 ∧ ofFnVertexSum (case5Q1Fn k) v = (4 * k + 2 : ℤ)) ∨
      (2 * k + 2 ≤ v.val ∧ v.val ≤ 4 * k ∧
        ofFnVertexSum (case5Q1Fn k) v = (4 * k + 2 : ℤ) - v.val ∧
        (2 : ℤ) ≤ ofFnVertexSum (case5Q1Fn k) v ∧
        ofFnVertexSum (case5Q1Fn k) v ≤ 2 * k) ∨
      (v.val = 4 * k + 1 ∧ ofFnVertexSum (case5Q1Fn k) v = (-4 * k - 1 : ℤ)) ∨
      (v.val = 4 * k + 2 ∧ ofFnVertexSum (case5Q1Fn k) v = (-2 * k - 1 : ℤ)) := by
  by_cases hv0 : v.val = 0
  · refine Or.inl ⟨hv0, ?_⟩
    dsimp only [ofFnVertexSum]
    split_ifs <;> try omega
    rw [case5Q1Fn_b1 ⟨v.val, by omega⟩ (by simp only; omega) (by simp only; omega)]
    simp only
    omega
  · by_cases hv1 : v.val ≤ 2 * k
    · have hsum : ofFnVertexSum (case5Q1Fn k) v = -(v.val : ℤ) := by
        dsimp only [ofFnVertexSum]
        split_ifs <;> try omega
        by_cases hp : v.val % 2 = 0
        · rw [case5Q1Fn_b2 ⟨v.val - 1, by omega⟩ (by simp only; omega) (by simp only; omega),
            case5Q1Fn_b1 ⟨v.val, by omega⟩ (by simp only; omega) (by simp only; omega)]
          simp only
          omega
        · rw [case5Q1Fn_b1 ⟨v.val - 1, by omega⟩ (by simp only; omega) (by simp only; omega),
            case5Q1Fn_b2 ⟨v.val, by omega⟩ (by simp only; omega) (by simp only; omega)]
          simp only
          omega
      exact Or.inr (Or.inl ⟨by omega, hv1, hsum, by omega, by omega⟩)
    · by_cases hv2 : v.val = 2 * k + 1
      · refine Or.inr (Or.inr (Or.inl ⟨hv2, ?_⟩))
        dsimp only [ofFnVertexSum]
        split_ifs <;> try omega
        rw [case5Q1Fn_b1 ⟨v.val - 1, by omega⟩ (by simp only; omega) (by simp only; omega),
          case5Q1Fn_b3 ⟨v.val, by omega⟩ (by simp only; omega)
            (by simp only; omega) (by simp only; omega)]
        simp only
        omega
      · by_cases hv3 : v.val ≤ 4 * k
        · have hsum : ofFnVertexSum (case5Q1Fn k) v = (4 * k + 2 : ℤ) - v.val := by
            dsimp only [ofFnVertexSum]
            split_ifs <;> try omega
            by_cases hp : (v.val - (2 * k + 1)) % 2 = 0
            · rw [case5Q1Fn_b4 ⟨v.val - 1, by omega⟩ (by simp only; omega)
                  (by simp only; omega) (by simp only; omega),
                case5Q1Fn_b3 ⟨v.val, by omega⟩ (by simp only; omega)
                  (by simp only; omega) (by simp only; omega)]
              simp only
              omega
            · rw [case5Q1Fn_b3 ⟨v.val - 1, by omega⟩ (by simp only; omega)
                  (by simp only; omega) (by simp only; omega),
                case5Q1Fn_b4 ⟨v.val, by omega⟩ (by simp only; omega)
                  (by simp only; omega) (by simp only; omega)]
              simp only
              omega
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, hv3, hsum, by omega, by omega⟩)))
        · by_cases hv4 : v.val = 4 * k + 1
          · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hv4, ?_⟩))))
            dsimp only [ofFnVertexSum]
            split_ifs <;> try omega
            rw [case5Q1Fn_b4 ⟨v.val - 1, by omega⟩ (by simp only; omega)
                (by simp only; omega) (by simp only; omega),
              case5Q1Fn_b5 ⟨v.val, by omega⟩ (by simp only; omega)]
            simp only
            omega
          · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, ?_⟩))))
            dsimp only [ofFnVertexSum]
            split_ifs <;> try omega
            rw [case5Q1Fn_b5 ⟨v.val - 1, by omega⟩ (by simp only; omega)]
            omega

private lemma ofFnVertexSum_case5Q2_spec {k : ℕ} (hk : 1 ≤ k) (v : Fin (4 * k + 1)) :
    (v.val = 0 ∧ ofFnVertexSum (case5Q2Fn k) v = (4 * k + 1 : ℤ)) ∨
      (1 ≤ v.val ∧ v.val ≤ 2 * k - 1 ∧
        ofFnVertexSum (case5Q2Fn k) v = (4 * k + 1 : ℤ) - v.val ∧
        (2 * k + 2 : ℤ) ≤ ofFnVertexSum (case5Q2Fn k) v ∧
        ofFnVertexSum (case5Q2Fn k) v ≤ 4 * k) ∨
      (v.val = 2 * k ∧ ofFnVertexSum (case5Q2Fn k) v = (-4 * k - 2 : ℤ)) ∨
      (2 * k + 1 ≤ v.val ∧ v.val ≤ 4 * k - 1 ∧
        ofFnVertexSum (case5Q2Fn k) v = (-1 : ℤ) - v.val ∧
        (-4 * k : ℤ) ≤ ofFnVertexSum (case5Q2Fn k) v ∧
        ofFnVertexSum (case5Q2Fn k) v ≤ -2 * k - 2) ∨
      (v.val = 4 * k ∧ ofFnVertexSum (case5Q2Fn k) v = (1 : ℤ)) := by
  by_cases hv0 : v.val = 0
  · refine Or.inl ⟨hv0, ?_⟩
    dsimp only [ofFnVertexSum]
    split_ifs <;> try omega
    rw [case5Q2Fn_b1 ⟨v.val, by omega⟩ (by simp only; omega) (by simp only; omega)]
    simp only
    omega
  · by_cases hv1 : v.val ≤ 2 * k - 1
    · have hsum : ofFnVertexSum (case5Q2Fn k) v = (4 * k + 1 : ℤ) - v.val := by
        dsimp only [ofFnVertexSum]
        split_ifs <;> try omega
        by_cases hp : v.val % 2 = 0
        · rw [case5Q2Fn_b2 ⟨v.val - 1, by omega⟩ (by simp only; omega) (by simp only; omega),
            case5Q2Fn_b1 ⟨v.val, by omega⟩ (by simp only; omega) (by simp only; omega)]
          simp only
          omega
        · rw [case5Q2Fn_b1 ⟨v.val - 1, by omega⟩ (by simp only; omega) (by simp only; omega),
            case5Q2Fn_b2 ⟨v.val, by omega⟩ (by simp only; omega) (by simp only; omega)]
          simp only
          omega
      exact Or.inr (Or.inl ⟨by omega, hv1, hsum, by omega, by omega⟩)
    · by_cases hv2 : v.val = 2 * k
      · refine Or.inr (Or.inr (Or.inl ⟨hv2, ?_⟩))
        dsimp only [ofFnVertexSum]
        split_ifs <;> try omega
        rw [case5Q2Fn_b2 ⟨v.val - 1, by omega⟩ (by simp only; omega) (by simp only; omega),
          case5Q2Fn_b3 ⟨v.val, by omega⟩ (by simp only; omega) (by simp only; omega)]
        simp only
        omega
      · by_cases hv3 : v.val ≤ 4 * k - 1
        · have hsum : ofFnVertexSum (case5Q2Fn k) v = (-1 : ℤ) - v.val := by
            dsimp only [ofFnVertexSum]
            split_ifs <;> try omega
            by_cases hp : (v.val - 2 * k) % 2 = 0
            · rw [case5Q2Fn_b4 ⟨v.val - 1, by omega⟩ (by simp only; omega) (by simp only; omega),
                case5Q2Fn_b3 ⟨v.val, by omega⟩ (by simp only; omega) (by simp only; omega)]
              simp only
              omega
            · rw [case5Q2Fn_b3 ⟨v.val - 1, by omega⟩ (by simp only; omega) (by simp only; omega),
                case5Q2Fn_b4 ⟨v.val, by omega⟩ (by simp only; omega) (by simp only; omega)]
              simp only
              omega
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, hv3, hsum, by omega, by omega⟩)))
        · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, ?_⟩)))
          dsimp only [ofFnVertexSum]
          split_ifs <;> try omega
          rw [case5Q2Fn_b4 ⟨v.val - 1, by omega⟩ (by simp only; omega) (by simp only; omega)]
          simp only
          omega

private lemma ofFnVertexSum_case5Q1_injective {k : ℕ} (hk : 1 ≤ k) :
    Function.Injective (ofFnVertexSum (case5Q1Fn k)) := by
  intro u v huv
  rcases ofFnVertexSum_case5Q1_spec hk u with ⟨_, hu⟩ | ⟨_, _, hu, hua, hub⟩ |
      ⟨_, hu⟩ | ⟨_, _, hu, hua, hub⟩ | ⟨_, hu⟩ | ⟨_, hu⟩ <;>
    rcases ofFnVertexSum_case5Q1_spec hk v with ⟨_, hv⟩ | ⟨_, _, hv, hva, hvb⟩ |
        ⟨_, hv⟩ | ⟨_, _, hv, hva, hvb⟩ | ⟨_, hv⟩ | ⟨_, hv⟩ <;>
    exact Fin.ext (by omega)

private lemma ofFnVertexSum_case5Q2_injective {k : ℕ} (hk : 1 ≤ k) :
    Function.Injective (ofFnVertexSum (case5Q2Fn k)) := by
  intro u v huv
  rcases ofFnVertexSum_case5Q2_spec hk u with ⟨_, hu⟩ | ⟨_, _, hu, hua, hub⟩ |
      ⟨_, hu⟩ | ⟨_, _, hu, hua, hub⟩ | ⟨_, hu⟩ <;>
    rcases ofFnVertexSum_case5Q2_spec hk v with ⟨_, hv⟩ | ⟨_, _, hv, hva, hvb⟩ |
        ⟨_, hv⟩ | ⟨_, _, hv, hva, hvb⟩ | ⟨_, hv⟩ <;>
    exact Fin.ext (by omega)

/-- The path graph `P_{8k + 4}` is super edge-graceful for every `k ≥ 1`. -/
theorem isSuperEdgeGraceful_pathGraph_eight_mul_add_four {k : ℕ} (hk : 1 ≤ k) :
    (SimpleGraph.pathGraph (8 * k + 4)).IsSuperEdgeGraceful := by
  let Q₁ := List.ofFn (case5Q1Fn k)
  let Q₂ := List.ofFn (case5Q2Fn k)
  let L := Q₁ ++ [0] ++ Q₂
  have hlen : L.length + 1 = 8 * k + 4 := by
    simp [L, Q₁, Q₂, List.length_append]
    omega
  rw [← hlen]
  refine isSuperEdgeGraceful_pathGraph_of_list ?_ ?_ ?_ ?_
  · have hnodup1 : Q₁.Nodup := List.nodup_ofFn.mpr (case5Q1Fn_injective k)
    have hnodup2 : Q₂.Nodup := List.nodup_ofFn.mpr (case5Q2Fn_injective k)
    have h0_not_Q1 : (0 : ℤ) ∉ Q₁ := by
      rw [List.mem_ofFn]
      rintro ⟨i, hi⟩
      rcases case5Q1Fn_spec k i with ⟨_, _, _, h1, _⟩ | ⟨_, _, _, _, h2⟩ |
          ⟨_, _, _, _, h1, _⟩ | ⟨_, _, _, _, _, h2⟩ | ⟨_, h1⟩ <;> omega
    have h0_not_Q2 : (0 : ℤ) ∉ Q₂ := by
      rw [List.mem_ofFn]
      rintro ⟨i, hi⟩
      rcases case5Q2Fn_spec k i with ⟨_, _, _, h1, _⟩ | ⟨_, _, _, _, h2⟩ |
          ⟨_, _, _, _, h2⟩ | ⟨_, _, _, h1, _⟩ <;> omega
    have hdisj12 : ∀ a ∈ Q₁, ∀ b ∈ Q₂, a ≠ b := by
      intro a ha b hb heq
      subst heq
      rw [List.mem_ofFn] at ha hb
      obtain ⟨i, rfl⟩ := ha
      obtain ⟨j, hj⟩ := hb
      rcases case5Q1Fn_spec k i with ⟨_, _, _, hi1, hi2⟩ | ⟨_, _, _, hi1, hi2⟩ |
          ⟨_, _, _, _, hi1, hi2⟩ | ⟨_, _, _, _, hi1, hi2⟩ | ⟨_, hi1⟩ <;>
        rcases case5Q2Fn_spec k j with ⟨_, _, _, hj1, hj2⟩ | ⟨_, _, _, hj1, hj2⟩ |
            ⟨_, _, _, hj1, hj2⟩ | ⟨_, _, _, hj1, hj2⟩ <;>
        omega
    have hleft : (Q₁ ++ [0]).Nodup := by
      refine List.nodup_append.mpr ⟨hnodup1, List.nodup_singleton 0, ?_⟩
      intro a ha b hb
      simp only [List.mem_singleton] at hb
      subst hb
      exact fun h ↦ h0_not_Q1 (h ▸ ha)
    refine List.nodup_append.mpr ⟨hleft, hnodup2, ?_⟩
    intro a ha b hb
    simp only [List.mem_append, List.mem_singleton] at ha
    rcases ha with ha | rfl
    · exact hdisj12 a ha b hb
    · exact fun h ↦ h0_not_Q2 (h ▸ hb)
  · intro x hx
    have hlenL : L.length = 8 * k + 3 := by omega
    rw [hlenL, SimpleGraph.mem_superEdgeGracefulTargetFinset_iff]
    have hdiv : (8 * k + 3) / 2 = 4 * k + 1 := by omega
    have hodd : Odd (8 * k + 3) := ⟨4 * k + 1, by omega⟩
    rw [hdiv]
    simp only [hodd, true_or, and_true]
    simp only [L, Q₁, Q₂, List.mem_append, List.mem_singleton, List.mem_ofFn] at hx
    rcases hx with (⟨i, rfl⟩ | rfl) | ⟨j, rfl⟩
    · rcases case5Q1Fn_spec k i with ⟨_, _, _, h1, h2⟩ | ⟨_, _, _, h1, h2⟩ |
          ⟨_, _, _, _, h1, h2⟩ | ⟨_, _, _, _, h1, h2⟩ | ⟨_, h1⟩ <;> omega
    · omega
    · rcases case5Q2Fn_spec k j with ⟨_, _, _, h1, h2⟩ | ⟨_, _, _, h1, h2⟩ |
          ⟨_, _, _, h1, h2⟩ | ⟨_, _, _, h1, h2⟩ <;> omega
  · dsimp only [L, Q₁, Q₂]
    rw [vertexSumList_append_zero_append, vertexSumList_ofFn, vertexSumList_ofFn]
    refine List.nodup_append.mpr ⟨List.nodup_ofFn.mpr (ofFnVertexSum_case5Q1_injective hk),
      List.nodup_ofFn.mpr (ofFnVertexSum_case5Q2_injective hk), ?_⟩
    intro a ha b hb heq
    subst heq
    rw [List.mem_ofFn] at ha hb
    obtain ⟨u, rfl⟩ := ha
    obtain ⟨v, hv⟩ := hb
    rcases ofFnVertexSum_case5Q1_spec hk u with ⟨_, hu1⟩ | ⟨_, _, _, hu1, hu2⟩ |
        ⟨_, hu1⟩ | ⟨_, _, _, hu1, hu2⟩ | ⟨_, hu1⟩ | ⟨_, hu1⟩ <;>
      rcases ofFnVertexSum_case5Q2_spec hk v with ⟨_, hv1⟩ | ⟨_, _, _, hv1, hv2⟩ |
          ⟨_, hv1⟩ | ⟨_, _, _, hv1, hv2⟩ | ⟨_, hv1⟩ <;>
      omega
  · intro y hy
    rw [hlen, SimpleGraph.mem_superEdgeGracefulTargetFinset_iff]
    have hdiv : (8 * k + 4) / 2 = 4 * k + 2 := by omega
    rw [hdiv]
    dsimp only [L, Q₁, Q₂] at hy
    rw [vertexSumList_append_zero_append, vertexSumList_ofFn, vertexSumList_ofFn,
      List.mem_append, List.mem_ofFn, List.mem_ofFn] at hy
    rcases hy with ⟨u, rfl⟩ | ⟨v, rfl⟩
    · rcases ofFnVertexSum_case5Q1_spec hk u with ⟨_, h1⟩ | ⟨_, _, _, h1, h2⟩ |
          ⟨_, h1⟩ | ⟨_, _, _, h1, h2⟩ | ⟨_, h1⟩ | ⟨_, h1⟩ <;> refine ⟨?_, ?_, Or.inr ?_⟩ <;> omega
    · rcases ofFnVertexSum_case5Q2_spec hk v with ⟨_, h1⟩ | ⟨_, _, _, h1, h2⟩ |
          ⟨_, h1⟩ | ⟨_, _, _, h1, h2⟩ | ⟨_, h1⟩ <;> refine ⟨?_, ?_, Or.inr ?_⟩ <;> omega

end Case5

end Papers.arxiv_0804_3640
