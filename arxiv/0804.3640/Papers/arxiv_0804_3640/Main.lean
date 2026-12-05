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
public import Papers.arxiv_0804_3640.SmallResidues
public import Papers.arxiv_0804_3640.ModSixteenTwo
public import Papers.arxiv_0804_3640.ModSixteenTen

/-!
# Classification of Super Edge-Graceful Paths and Odd Cycles (`arXiv:0804.3640v1`)

This module assembles the small path witnesses and the seven modulo-16 residue constructions from
Cichacz, Froncek, and Xu (`arXiv:0804.3640v1`) to establish the complete characterization of super
edge-graceful path graphs `SimpleGraph.pathGraph n` and the odd-cycle corollary.

## Main declarations

* `Papers.«arxiv-0804.3640».isSuperEdgeGraceful_pathGraph_iff`: **Theorem 1**,
  proving that `SimpleGraph.pathGraph n` is super edge-graceful if and only if `n ≠ 2` and `n ≠ 4`.
* `Papers.«arxiv-0804.3640».isSuperEdgeGraceful_pathGraph_of_ne_two_of_ne_four`: sufficiency
  direction of Theorem 1 for every `n ≠ 2, 4`.
* `Papers.«arxiv-0804.3640».isSuperEdgeGraceful_cycleGraph_of_odd`: **Corollary 2**, proving that
  for every odd natural number `n`, the cycle graph `SimpleGraph.cycleGraph n` is super
  edge-graceful.

## Source correspondence

Corresponds to `labeling.tex`:
* Theorem 1 (lines 6–160): `isSuperEdgeGraceful_pathGraph_iff`,
  `isSuperEdgeGraceful_pathGraph_of_ne_two_of_ne_four`.
* Corollary 2 (lines 164–170): `isSuperEdgeGraceful_cycleGraph_of_odd`.
-/

@[expose] public section

namespace Papers.arxiv_0804_3640

/-- **Theorem 1** of Cichacz, Froncek, and Xu (`arXiv:0804.3640v1`): the path graph
`P_n` (`SimpleGraph.pathGraph n`) is super edge-graceful if and only if `n ≠ 2` and `n ≠ 4`. -/
theorem isSuperEdgeGraceful_pathGraph_iff (n : ℕ) :
    (SimpleGraph.pathGraph n).IsSuperEdgeGraceful ↔ n ≠ 2 ∧ n ≠ 4 := by
  refine ⟨fun h ↦ ⟨fun h2 ↦ SimpleGraph.not_isSuperEdgeGraceful_pathGraph_two (h2 ▸ h),
    fun h4 ↦ SimpleGraph.not_isSuperEdgeGraceful_pathGraph_four (h4 ▸ h)⟩, ?_⟩
  rintro ⟨hn2, hn4⟩
  have hdiv : 16 * (n / 16) + n % 16 = n := Nat.div_add_mod n 16
  have hmod : n % 16 < 16 := Nat.mod_lt n (by decide)
  set q := n / 16
  set r := n % 16
  rcases (by omega :
      r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨
      r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 ∨ r = 12 ∨ r = 13 ∨ r = 14 ∨ r = 15) with
    hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr
  · by_cases hq : q = 0
    · have hn0 : n = 0 := by omega
      subst hn0
      have hbot : SimpleGraph.pathGraph 0 = ⊥ := Subsingleton.elim _ _
      convert (SimpleGraph.isSuperEdgeGraceful_bot_iff (Fin 0)).mpr (by simp)
    · have hn8 : n = 8 * (2 * q) := by omega
      rw [hn8]
      exact isSuperEdgeGraceful_pathGraph_eight_mul (by omega)
  · have hn4 : n = 4 * (4 * q) + 1 := by omega
    rw [hn4]
    exact isSuperEdgeGraceful_pathGraph_four_mul_add_one (4 * q)
  · have hn16 : n = 16 * q + 2 := by omega
    rw [hn16]
    exact isSuperEdgeGraceful_pathGraph_sixteen_mul_add_two (by omega)
  · have hn4 : n = 4 * (4 * q) + 3 := by omega
    rw [hn4]
    exact isSuperEdgeGraceful_pathGraph_four_mul_add_three (4 * q)
  · have hn8 : n = 8 * (2 * q) + 4 := by omega
    rw [hn8]
    exact isSuperEdgeGraceful_pathGraph_eight_mul_add_four (by omega)
  · have hn4 : n = 4 * (4 * q + 1) + 1 := by omega
    rw [hn4]
    exact isSuperEdgeGraceful_pathGraph_four_mul_add_one (4 * q + 1)
  · have hn8 : n = 8 * (2 * q) + 6 := by omega
    rw [hn8]
    exact isSuperEdgeGraceful_pathGraph_eight_mul_add_six (2 * q)
  · have hn4 : n = 4 * (4 * q + 1) + 3 := by omega
    rw [hn4]
    exact isSuperEdgeGraceful_pathGraph_four_mul_add_three (4 * q + 1)
  · have hn8 : n = 8 * (2 * q + 1) := by omega
    rw [hn8]
    exact isSuperEdgeGraceful_pathGraph_eight_mul (by omega)
  · have hn4 : n = 4 * (4 * q + 2) + 1 := by omega
    rw [hn4]
    exact isSuperEdgeGraceful_pathGraph_four_mul_add_one (4 * q + 2)
  · by_cases hq : q = 0
    · have hn10 : n = 10 := by omega
      rw [hn10]
      exact isSuperEdgeGraceful_pathGraph_ten
    · have hn16 : n = 16 * q + 10 := by omega
      rw [hn16]
      exact isSuperEdgeGraceful_pathGraph_sixteen_mul_add_ten (by omega)
  · have hn4 : n = 4 * (4 * q + 2) + 3 := by omega
    rw [hn4]
    exact isSuperEdgeGraceful_pathGraph_four_mul_add_three (4 * q + 2)
  · have hn8 : n = 8 * (2 * q + 1) + 4 := by omega
    rw [hn8]
    exact isSuperEdgeGraceful_pathGraph_eight_mul_add_four (by omega)
  · have hn4 : n = 4 * (4 * q + 3) + 1 := by omega
    rw [hn4]
    exact isSuperEdgeGraceful_pathGraph_four_mul_add_one (4 * q + 3)
  · have hn8 : n = 8 * (2 * q + 1) + 6 := by omega
    rw [hn8]
    exact isSuperEdgeGraceful_pathGraph_eight_mul_add_six (2 * q + 1)
  · have hn4 : n = 4 * (4 * q + 3) + 3 := by omega
    rw [hn4]
    exact isSuperEdgeGraceful_pathGraph_four_mul_add_three (4 * q + 3)

/-- Sufficiency direction of Theorem 1: every path graph `P_n` with `n ≠ 2` and `n ≠ 4` is super
edge-graceful. -/
theorem isSuperEdgeGraceful_pathGraph_of_ne_two_of_ne_four {n : ℕ} (hn2 : n ≠ 2) (hn4 : n ≠ 4) :
    (SimpleGraph.pathGraph n).IsSuperEdgeGraceful :=
  (isSuperEdgeGraceful_pathGraph_iff n).mpr ⟨hn2, hn4⟩

/-- **Corollary 2** of Cichacz, Froncek, and Xu (`arXiv:0804.3640v1`): if `n` is odd, then the
cycle graph `C_n` (`SimpleGraph.cycleGraph n`) is super edge-graceful. -/
theorem isSuperEdgeGraceful_cycleGraph_of_odd {n : ℕ} (hn : Odd n) :
    (SimpleGraph.cycleGraph n).IsSuperEdgeGraceful := by
  by_cases h1 : n = 1
  · subst h1
    exact SimpleGraph.isSuperEdgeGraceful_cycleGraph_one
  · obtain ⟨k, rfl⟩ := hn
    have h3 : 3 ≤ 2 * k + 1 := by omega
    have hp : (SimpleGraph.pathGraph (2 * k + 1)).IsSuperEdgeGraceful :=
      (isSuperEdgeGraceful_pathGraph_iff (2 * k + 1)).mpr ⟨by omega, by omega⟩
    exact SimpleGraph.isSuperEdgeGraceful_cycleGraph_of_isSuperEdgeGraceful_pathGraph
      ⟨k, rfl⟩ h3 hp

end Papers.arxiv_0804_3640
