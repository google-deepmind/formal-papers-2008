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
# Super Edge-Graceful Paths for Orders 10 Modulo 16

This module constructs explicit edge-label lists and proves super edge-gracefulness of
`SimpleGraph.pathGraph n` for `n = 16 * k + 10` (`1 ≤ k`), corresponding to Case 7 of Theorem 1 in
Cichacz, Froncek, and Xu (`arXiv:0804.3640v1`).

## Main declarations

* `Papers.«arxiv-0804.3640».q5Label`, `Papers.«arxiv-0804.3640».q6Label`,
  `Papers.«arxiv-0804.3640».modSixteenCaseSevenLeftList`,
  `Papers.«arxiv-0804.3640».modSixteenCaseSevenRightList`,
  `Papers.«arxiv-0804.3640».isSuperEdgeGraceful_pathGraph_sixteen_mul_add_ten`: explicit edge-label
  sequences `Q₅(k)` and `Q₆(k)` joined by a `0`-labeled bridge edge, proving that
  `SimpleGraph.pathGraph (16 * k + 10)` is super edge-graceful for all `1 ≤ k`.

## Source correspondence

Corresponds to `labeling.tex`, Theorem 1, Case 7
(`n ≡ 10 (mod 16)`): `q5Label`, `q6Label`, `modSixteenCaseSevenLeftList`,
`modSixteenCaseSevenRightList`, `isSuperEdgeGraceful_pathGraph_sixteen_mul_add_ten`.
-/

@[expose] public section

namespace Papers.arxiv_0804_3640

/-! ### 1. Case 7: `n = 16 * k + 10` (`1 ≤ k`) -/

section CaseSeven

/-- Edge-label formula at index `i` for the left path `Q₅(k)` of length `8 * k + 5` in the
construction for `P_{16k + 10}`. -/
def q5Label (k i : ℕ) : ℤ :=
  if i < 4 * k + 2 then
    if i % 2 = 0 then 4 * (k : ℤ) + 2 - (i / 2 : ℕ)
    else -4 * (k : ℤ) - 3 - (i / 2 : ℕ)
  else if i = 4 * k + 2 then
    2 * (k : ℤ)
  else if (i - (4 * k + 3)) % 2 = 0 then
    6 * (k : ℤ) + 3 - ((i - (4 * k + 3)) / 2 : ℕ)
  else
    -2 * (k : ℤ) - 2 - ((i - (4 * k + 3)) / 2 : ℕ)

lemma q5Label_def (k i : ℕ) :
    q5Label k i =
      if i < 4 * k + 2 then
        if i % 2 = 0 then 4 * (k : ℤ) + 2 - (i / 2 : ℕ)
        else -4 * (k : ℤ) - 3 - (i / 2 : ℕ)
      else if i = 4 * k + 2 then
        2 * (k : ℤ)
      else if (i - (4 * k + 3)) % 2 = 0 then
        6 * (k : ℤ) + 3 - ((i - (4 * k + 3)) / 2 : ℕ)
      else
        -2 * (k : ℤ) - 2 - ((i - (4 * k + 3)) / 2 : ℕ) := rfl

/-- Edge-label formula at index `i` for the right path `Q₆(k)` of length `8 * k + 3` in the
construction for `P_{16k + 10}`. -/
def q6Label (k i : ℕ) : ℤ :=
  if i < 4 * k then
    if i % 2 = 0 then 8 * (k : ℤ) + 4 - (i / 2 : ℕ)
    else -2 - (i / 2 : ℕ)
  else if i = 4 * k then
    6 * (k : ℤ) + 4
  else if i = 4 * k + 1 then
    2 * (k : ℤ) + 1
  else if i < 8 * k - 2 then
    if (i - (4 * k + 2)) % 4 = 0 then -6 * (k : ℤ) - 5 - 2 * ((i - (4 * k + 2)) / 4 : ℕ)
    else if (i - (4 * k + 2)) % 4 = 1 then 2 * (k : ℤ) - 2 - 2 * ((i - (4 * k + 2)) / 4 : ℕ)
    else if (i - (4 * k + 2)) % 4 = 2 then -6 * (k : ℤ) - 4 - 2 * ((i - (4 * k + 2)) / 4 : ℕ)
    else 2 * (k : ℤ) - 1 - 2 * ((i - (4 * k + 2)) / 4 : ℕ)
  else if i = 8 * k - 2 then
    -8 * (k : ℤ) - 3
  else if i = 8 * k - 1 then
    1
  else if i = 8 * k then
    -8 * (k : ℤ) - 2
  else if i = 8 * k + 1 then
    -1
  else
    -8 * (k : ℤ) - 4

lemma q6Label_def (k i : ℕ) :
    q6Label k i =
      if i < 4 * k then
        if i % 2 = 0 then 8 * (k : ℤ) + 4 - (i / 2 : ℕ)
        else -2 - (i / 2 : ℕ)
      else if i = 4 * k then
        6 * (k : ℤ) + 4
      else if i = 4 * k + 1 then
        2 * (k : ℤ) + 1
      else if i < 8 * k - 2 then
        if (i - (4 * k + 2)) % 4 = 0 then -6 * (k : ℤ) - 5 - 2 * ((i - (4 * k + 2)) / 4 : ℕ)
        else if (i - (4 * k + 2)) % 4 = 1 then 2 * (k : ℤ) - 2 - 2 * ((i - (4 * k + 2)) / 4 : ℕ)
        else if (i - (4 * k + 2)) % 4 = 2 then -6 * (k : ℤ) - 4 - 2 * ((i - (4 * k + 2)) / 4 : ℕ)
        else 2 * (k : ℤ) - 1 - 2 * ((i - (4 * k + 2)) / 4 : ℕ)
      else if i = 8 * k - 2 then
        -8 * (k : ℤ) - 3
      else if i = 8 * k - 1 then
        1
      else if i = 8 * k then
        -8 * (k : ℤ) - 2
      else if i = 8 * k + 1 then
        -1
      else
        -8 * (k : ℤ) - 4 := rfl

/-- The left edge-label list `Q₅(k)` of length `8 * k + 5` in Case 7 (`n = 16 * k + 10`). -/
def modSixteenCaseSevenLeftList (k : ℕ) : List ℤ :=
  (List.range (8 * k + 5)).map (q5Label k)

lemma modSixteenCaseSevenLeftList_def (k : ℕ) :
    modSixteenCaseSevenLeftList k = (List.range (8 * k + 5)).map (q5Label k) := rfl

@[simp]
lemma length_modSixteenCaseSevenLeftList (k : ℕ) :
    (modSixteenCaseSevenLeftList k).length = 8 * k + 5 := by
  simp [modSixteenCaseSevenLeftList]

@[simp]
lemma getElem_modSixteenCaseSevenLeftList (k i : ℕ)
    (hi : i < (modSixteenCaseSevenLeftList k).length) :
    (modSixteenCaseSevenLeftList k)[i] = q5Label k i := by
  simp [modSixteenCaseSevenLeftList]

/-- The right edge-label list `Q₆(k)` of length `8 * k + 3` in Case 7 (`n = 16 * k + 10`). -/
def modSixteenCaseSevenRightList (k : ℕ) : List ℤ :=
  (List.range (8 * k + 3)).map (q6Label k)

lemma modSixteenCaseSevenRightList_def (k : ℕ) :
    modSixteenCaseSevenRightList k = (List.range (8 * k + 3)).map (q6Label k) := rfl

@[simp]
lemma length_modSixteenCaseSevenRightList (k : ℕ) :
    (modSixteenCaseSevenRightList k).length = 8 * k + 3 := by
  simp [modSixteenCaseSevenRightList]

@[simp]
lemma getElem_modSixteenCaseSevenRightList (k i : ℕ)
    (hi : i < (modSixteenCaseSevenRightList k).length) :
    (modSixteenCaseSevenRightList k)[i] = q6Label k i := by
  simp [modSixteenCaseSevenRightList]

private lemma mem_modSixteenCaseSevenLeftList_iff {k : ℕ} {x : ℤ} :
    x ∈ modSixteenCaseSevenLeftList k ↔ ∃ i < 8 * k + 5, q5Label k i = x := by
  simp [modSixteenCaseSevenLeftList]

private lemma mem_modSixteenCaseSevenRightList_iff {k : ℕ} {x : ℤ} :
    x ∈ modSixteenCaseSevenRightList k ↔ ∃ i < 8 * k + 3, q6Label k i = x := by
  simp [modSixteenCaseSevenRightList]

private lemma q5Label_bounds {k i : ℕ} (hi : i < 8 * k + 5) :
    -(8 * (k : ℤ) + 4) ≤ q5Label k i ∧ q5Label k i ≤ 8 * (k : ℤ) + 4 := by
  dsimp only [q5Label]; split_ifs <;> omega

private lemma q6Label_bounds {k : ℕ} (hk : 1 ≤ k) (i : ℕ) :
    -(8 * (k : ℤ) + 4) ≤ q6Label k i ∧ q6Label k i ≤ 8 * (k : ℤ) + 4 := by
  have hk' : (1 : ℤ) ≤ k := by exact_mod_cast hk
  dsimp only [q6Label]; split_ifs <;> omega

private lemma q5Label_two_mul {k j : ℕ} (hj : j < 2 * k + 1) :
    q5Label k (2 * j) = 4 * (k : ℤ) + 2 - (j : ℤ) := by
  dsimp only [q5Label]; split_ifs <;> omega

private lemma q5Label_two_mul_add_one {k j : ℕ} (hj : j < 2 * k + 1) :
    q5Label k (2 * j + 1) = -4 * (k : ℤ) - 3 - (j : ℤ) := by
  dsimp only [q5Label]; split_ifs <;> omega

private lemma q5Label_four_mul_add_two {k : ℕ} : q5Label k (4 * k + 2) = 2 * (k : ℤ) := by
  dsimp only [q5Label]; split_ifs <;> omega

private lemma q5Label_shift_two_mul {k j : ℕ} (hj : j < 2 * k + 1) :
    q5Label k (4 * k + 3 + 2 * j) = 6 * (k : ℤ) + 3 - (j : ℤ) := by
  dsimp only [q5Label]; split_ifs <;> omega

private lemma q5Label_shift_two_mul_add_one {k j : ℕ} (_hj : j < 2 * k + 1) :
    q5Label k (4 * k + 3 + (2 * j + 1)) = -2 * (k : ℤ) - 2 - (j : ℤ) := by
  dsimp only [q5Label]; split_ifs <;> omega

private lemma vertexLabelAt_q5 (k v : ℕ) (hv : v < (modSixteenCaseSevenLeftList k).length + 1) :
    vertexLabelAt (modSixteenCaseSevenLeftList k) ⟨v, hv⟩ =
      (if 0 < v then q5Label k (v - 1) else 0) + (if v < 8 * k + 5 then q5Label k v else 0) :=
  vertexLabelAt_of_list (length_modSixteenCaseSevenLeftList k)
    (fun i _ ↦ getElem_modSixteenCaseSevenLeftList k i _) v hv

private lemma vertexSum_q5_zero {k : ℕ} (hv : 0 < (modSixteenCaseSevenLeftList k).length + 1) :
    vertexLabelAt (modSixteenCaseSevenLeftList k) ⟨0, hv⟩ = 4 * (k : ℤ) + 2 := by
  rw [vertexLabelAt_q5]; simp [q5Label_two_mul (j := 0) (by omega)]

private lemma vertexSum_q5_odd_low {k j : ℕ} (hj : j < 2 * k + 1)
    (hv : 2 * j + 1 < (modSixteenCaseSevenLeftList k).length + 1) :
    vertexLabelAt (modSixteenCaseSevenLeftList k) ⟨2 * j + 1, hv⟩ = -1 - 2 * (j : ℤ) := by
  rw [vertexLabelAt_q5]
  simp only [show 0 < 2 * j + 1 by omega, show 2 * j + 1 < 8 * k + 5 by omega, ↓reduceIte,
    Nat.add_sub_cancel]
  rw [q5Label_two_mul hj, q5Label_two_mul_add_one hj]; omega

private lemma vertexSum_q5_even_low {k j : ℕ} (hj : j + 1 < 2 * k + 1)
    (hv : 2 * j + 2 < (modSixteenCaseSevenLeftList k).length + 1) :
    vertexLabelAt (modSixteenCaseSevenLeftList k) ⟨2 * j + 2, hv⟩ = -2 - 2 * (j : ℤ) := by
  rw [vertexLabelAt_q5]
  simp only [show 0 < 2 * j + 2 by omega, show 2 * j + 2 < 8 * k + 5 by omega, ↓reduceIte,
    show 2 * j + 2 - 1 = 2 * j + 1 by omega]
  rw [show 2 * j + 2 = 2 * (j + 1) by omega,
    q5Label_two_mul_add_one (by omega), q5Label_two_mul (by omega)]; push_cast; omega

private lemma vertexSum_q5_mid_left {k : ℕ}
    (hv : 4 * k + 2 < (modSixteenCaseSevenLeftList k).length + 1) :
    vertexLabelAt (modSixteenCaseSevenLeftList k) ⟨4 * k + 2, hv⟩ = -4 * (k : ℤ) - 3 := by
  rw [vertexLabelAt_q5]
  simp only [show 0 < 4 * k + 2 by omega, show 4 * k + 2 < 8 * k + 5 by omega, ↓reduceIte,
    show 4 * k + 2 - 1 = 2 * (2 * k) + 1 by omega]
  rw [q5Label_two_mul_add_one (by omega), q5Label_four_mul_add_two]; push_cast; omega

private lemma vertexSum_q5_mid_right {k : ℕ}
    (hv : 4 * k + 3 < (modSixteenCaseSevenLeftList k).length + 1) :
    vertexLabelAt (modSixteenCaseSevenLeftList k) ⟨4 * k + 3, hv⟩ = 8 * (k : ℤ) + 3 := by
  rw [vertexLabelAt_q5]
  simp only [show 0 < 4 * k + 3 by omega, show 4 * k + 3 < 8 * k + 5 by omega, ↓reduceIte,
    show 4 * k + 3 - 1 = 4 * k + 2 by omega]
  have hR : q5Label k (4 * k + 3) = 6 * (k : ℤ) + 3 := by
    simpa using q5Label_shift_two_mul (k := k) (j := 0) (by omega)
  rw [q5Label_four_mul_add_two, hR]; omega

private lemma vertexSum_q5_odd_high {k j : ℕ} (hj : j < 2 * k + 1)
    (hv : 4 * k + 4 + 2 * j < (modSixteenCaseSevenLeftList k).length + 1) :
    vertexLabelAt (modSixteenCaseSevenLeftList k) ⟨4 * k + 4 + 2 * j, hv⟩ =
      4 * (k : ℤ) + 1 - 2 * (j : ℤ) := by
  rw [vertexLabelAt_q5]
  simp only [show 0 < 4 * k + 4 + 2 * j by omega, show 4 * k + 4 + 2 * j < 8 * k + 5 by omega,
    ↓reduceIte, show 4 * k + 4 + 2 * j - 1 = 4 * k + 3 + 2 * j by omega]
  rw [show 4 * k + 4 + 2 * j = 4 * k + 3 + (2 * j + 1) by omega,
    q5Label_shift_two_mul hj, q5Label_shift_two_mul_add_one hj]; omega

private lemma vertexSum_q5_even_high {k j : ℕ} (hj : j + 1 < 2 * k + 1)
    (hv : 4 * k + 5 + 2 * j < (modSixteenCaseSevenLeftList k).length + 1) :
    vertexLabelAt (modSixteenCaseSevenLeftList k) ⟨4 * k + 5 + 2 * j, hv⟩ =
      4 * (k : ℤ) - 2 * (j : ℤ) := by
  rw [vertexLabelAt_q5]
  simp only [show 0 < 4 * k + 5 + 2 * j by omega, show 4 * k + 5 + 2 * j < 8 * k + 5 by omega,
    ↓reduceIte, show 4 * k + 5 + 2 * j - 1 = 4 * k + 3 + (2 * j + 1) by omega]
  rw [show 4 * k + 5 + 2 * j = 4 * k + 3 + 2 * (j + 1) by omega,
    q5Label_shift_two_mul_add_one (by omega), q5Label_shift_two_mul (by omega)]; push_cast; omega

private lemma vertexSum_q5_last {k : ℕ}
    (hv : 8 * k + 5 < (modSixteenCaseSevenLeftList k).length + 1) :
    vertexLabelAt (modSixteenCaseSevenLeftList k) ⟨8 * k + 5, hv⟩ = -4 * (k : ℤ) - 2 := by
  rw [vertexLabelAt_q5]
  simp only [show 0 < 8 * k + 5 by omega, lt_irrefl, ↓reduceIte, add_zero,
    show 8 * k + 5 - 1 = 4 * k + 3 + (2 * (2 * k) + 1) by omega]
  rw [q5Label_shift_two_mul_add_one (by omega)]; push_cast; omega

private lemma q6Label_two_mul {k j : ℕ} (hj : j < 2 * k) :
    q6Label k (2 * j) = 8 * (k : ℤ) + 4 - (j : ℤ) := by
  dsimp only [q6Label]; split_ifs <;> omega

private lemma q6Label_two_mul_add_one {k j : ℕ} (hj : j < 2 * k) :
    q6Label k (2 * j + 1) = -2 - (j : ℤ) := by
  dsimp only [q6Label]; split_ifs <;> omega

private lemma q6Label_four_mul {k : ℕ} : q6Label k (4 * k) = 6 * (k : ℤ) + 4 := by
  dsimp only [q6Label]; split_ifs <;> omega

private lemma q6Label_four_mul_add_one {k : ℕ} : q6Label k (4 * k + 1) = 2 * (k : ℤ) + 1 := by
  dsimp only [q6Label]; split_ifs <;> omega

private lemma q6Label_block0 {k j : ℕ} (hj : j + 1 < k) :
    q6Label k (4 * k + 2 + 4 * j) = -6 * (k : ℤ) - 5 - 2 * (j : ℤ) := by
  dsimp only [q6Label]; split_ifs <;> omega

private lemma q6Label_block1 {k j : ℕ} (hj : j + 1 < k) :
    q6Label k (4 * k + 2 + 4 * j + 1) = 2 * (k : ℤ) - 2 - 2 * (j : ℤ) := by
  dsimp only [q6Label]; split_ifs <;> omega

private lemma q6Label_block2 {k j : ℕ} (hj : j + 1 < k) :
    q6Label k (4 * k + 2 + 4 * j + 2) = -6 * (k : ℤ) - 4 - 2 * (j : ℤ) := by
  dsimp only [q6Label]; split_ifs <;> omega

private lemma q6Label_block3 {k j : ℕ} (hj : j + 1 < k) :
    q6Label k (4 * k + 2 + 4 * j + 3) = 2 * (k : ℤ) - 1 - 2 * (j : ℤ) := by
  dsimp only [q6Label]; split_ifs <;> omega

private lemma q6Label_end0 {k : ℕ} (hk : 1 ≤ k) : q6Label k (8 * k - 2) = -8 * (k : ℤ) - 3 := by
  dsimp only [q6Label]; split_ifs <;> omega

private lemma q6Label_end1 {k : ℕ} (hk : 1 ≤ k) : q6Label k (8 * k - 1) = 1 := by
  dsimp only [q6Label]; split_ifs <;> omega

private lemma q6Label_end2 {k : ℕ} (hk : 1 ≤ k) : q6Label k (8 * k) = -8 * (k : ℤ) - 2 := by
  dsimp only [q6Label]; split_ifs <;> omega

private lemma q6Label_end3 {k : ℕ} (hk : 1 ≤ k) : q6Label k (8 * k + 1) = -1 := by
  dsimp only [q6Label]; split_ifs <;> omega

private lemma q6Label_end4 {k : ℕ} (hk : 1 ≤ k) : q6Label k (8 * k + 2) = -8 * (k : ℤ) - 4 := by
  dsimp only [q6Label]; split_ifs <;> omega

private lemma vertexLabelAt_q6 (k v : ℕ) (hv : v < (modSixteenCaseSevenRightList k).length + 1) :
    vertexLabelAt (modSixteenCaseSevenRightList k) ⟨v, hv⟩ =
      (if 0 < v then q6Label k (v - 1) else 0) + (if v < 8 * k + 3 then q6Label k v else 0) :=
  vertexLabelAt_of_list (length_modSixteenCaseSevenRightList k)
    (fun i _ ↦ getElem_modSixteenCaseSevenRightList k i _) v hv

private lemma vertexSum_q6_zero {k : ℕ} (hk : 1 ≤ k)
    (hv : 0 < (modSixteenCaseSevenRightList k).length + 1) :
    vertexLabelAt (modSixteenCaseSevenRightList k) ⟨0, hv⟩ = 8 * (k : ℤ) + 4 := by
  have h0 : q6Label k 0 = 8 * (k : ℤ) + 4 := by
    simpa using q6Label_two_mul (k := k) (j := 0) (by omega)
  rw [vertexLabelAt_q6]; simp [h0]

private lemma vertexSum_q6_odd_low {k j : ℕ} (hj : j < 2 * k)
    (hv : 2 * j + 1 < (modSixteenCaseSevenRightList k).length + 1) :
    vertexLabelAt (modSixteenCaseSevenRightList k) ⟨2 * j + 1, hv⟩ =
      8 * (k : ℤ) + 2 - 2 * (j : ℤ) := by
  rw [vertexLabelAt_q6]
  simp only [show 0 < 2 * j + 1 by omega, show 2 * j + 1 < 8 * k + 3 by omega, ↓reduceIte,
    Nat.add_sub_cancel]
  rw [q6Label_two_mul hj, q6Label_two_mul_add_one hj]; omega

private lemma vertexSum_q6_even_low {k j : ℕ} (hj : j + 1 < 2 * k)
    (hv : 2 * j + 2 < (modSixteenCaseSevenRightList k).length + 1) :
    vertexLabelAt (modSixteenCaseSevenRightList k) ⟨2 * j + 2, hv⟩ =
      8 * (k : ℤ) + 1 - 2 * (j : ℤ) := by
  rw [vertexLabelAt_q6]
  simp only [show 0 < 2 * j + 2 by omega, show 2 * j + 2 < 8 * k + 3 by omega, ↓reduceIte,
    show 2 * j + 2 - 1 = 2 * j + 1 by omega]
  rw [show 2 * j + 2 = 2 * (j + 1) by omega,
    q6Label_two_mul_add_one (by omega), q6Label_two_mul (by omega)]; push_cast; omega

private lemma vertexSum_q6_mid_left {k : ℕ} (hk : 1 ≤ k)
    (hv : 4 * k < (modSixteenCaseSevenRightList k).length + 1) :
    vertexLabelAt (modSixteenCaseSevenRightList k) ⟨4 * k, hv⟩ = 4 * (k : ℤ) + 3 := by
  rw [vertexLabelAt_q6]
  simp only [show 0 < 4 * k by omega, show 4 * k < 8 * k + 3 by omega, ↓reduceIte,
    show 4 * k - 1 = 2 * (2 * k - 1) + 1 by omega]
  rw [q6Label_two_mul_add_one (by omega), q6Label_four_mul]; omega

private lemma vertexSum_q6_mid_right {k : ℕ}
    (hv : 4 * k + 1 < (modSixteenCaseSevenRightList k).length + 1) :
    vertexLabelAt (modSixteenCaseSevenRightList k) ⟨4 * k + 1, hv⟩ = 8 * (k : ℤ) + 5 := by
  rw [vertexLabelAt_q6]
  simp only [show 0 < 4 * k + 1 by omega, show 4 * k + 1 < 8 * k + 3 by omega, ↓reduceIte,
    Nat.add_sub_cancel]
  rw [q6Label_four_mul, q6Label_four_mul_add_one]; omega

private lemma vertexSum_q6_four_mul_add_two {k : ℕ} (hk : 1 ≤ k)
    (hv : 4 * k + 2 < (modSixteenCaseSevenRightList k).length + 1) :
    vertexLabelAt (modSixteenCaseSevenRightList k) ⟨4 * k + 2, hv⟩ = -4 * (k : ℤ) - 4 := by
  rw [vertexLabelAt_q6]
  simp only [show 0 < 4 * k + 2 by omega, show 4 * k + 2 < 8 * k + 3 by omega, ↓reduceIte,
    show 4 * k + 2 - 1 = 4 * k + 1 by omega]
  rw [q6Label_four_mul_add_one]
  by_cases hk1 : k = 1
  · subst hk1
    have hR : q6Label 1 (4 * 1 + 2) = -8 * (1 : ℤ) - 3 := by
      simpa using q6Label_end0 (k := 1) le_rfl
    omega
  · have hR : q6Label k (4 * k + 2) = -6 * (k : ℤ) - 5 := by
      simpa using q6Label_block0 (k := k) (j := 0) (by omega)
    omega

private lemma vertexSum_q6_block1 {k : ℕ} (j : ℕ) (hj : j + 1 < k)
    (hv : 4 * k + 2 + 4 * j + 1 < (modSixteenCaseSevenRightList k).length + 1) :
    vertexLabelAt (modSixteenCaseSevenRightList k) ⟨4 * k + 2 + 4 * j + 1, hv⟩ =
      -4 * (k : ℤ) - 7 - 4 * (j : ℤ) := by
  rw [vertexLabelAt_q6]
  simp only [show 0 < 4 * k + 2 + 4 * j + 1 by omega,
    show 4 * k + 2 + 4 * j + 1 < 8 * k + 3 by omega, ↓reduceIte, Nat.add_sub_cancel]
  rw [q6Label_block0 hj, q6Label_block1 hj]; omega

private lemma vertexSum_q6_block2 {k : ℕ} (j : ℕ) (hj : j + 1 < k)
    (hv : 4 * k + 2 + 4 * j + 2 < (modSixteenCaseSevenRightList k).length + 1) :
    vertexLabelAt (modSixteenCaseSevenRightList k) ⟨4 * k + 2 + 4 * j + 2, hv⟩ =
      -4 * (k : ℤ) - 6 - 4 * (j : ℤ) := by
  rw [vertexLabelAt_q6]
  simp only [show 0 < 4 * k + 2 + 4 * j + 2 by omega,
    show 4 * k + 2 + 4 * j + 2 < 8 * k + 3 by omega, ↓reduceIte,
    show 4 * k + 2 + 4 * j + 2 - 1 = 4 * k + 2 + 4 * j + 1 by omega]
  rw [q6Label_block1 hj, q6Label_block2 hj]; omega

private lemma vertexSum_q6_block3 {k : ℕ} (j : ℕ) (hj : j + 1 < k)
    (hv : 4 * k + 2 + 4 * j + 3 < (modSixteenCaseSevenRightList k).length + 1) :
    vertexLabelAt (modSixteenCaseSevenRightList k) ⟨4 * k + 2 + 4 * j + 3, hv⟩ =
      -4 * (k : ℤ) - 5 - 4 * (j : ℤ) := by
  rw [vertexLabelAt_q6]
  simp only [show 0 < 4 * k + 2 + 4 * j + 3 by omega,
    show 4 * k + 2 + 4 * j + 3 < 8 * k + 3 by omega, ↓reduceIte,
    show 4 * k + 2 + 4 * j + 3 - 1 = 4 * k + 2 + 4 * j + 2 by omega]
  rw [q6Label_block2 hj, q6Label_block3 hj]; omega

private lemma vertexSum_q6_block4 {k : ℕ} (j : ℕ) (hj : j + 1 < k)
    (hv : 4 * k + 2 + 4 * j + 4 < (modSixteenCaseSevenRightList k).length + 1) :
    vertexLabelAt (modSixteenCaseSevenRightList k) ⟨4 * k + 2 + 4 * j + 4, hv⟩ =
      -4 * (k : ℤ) - 8 - 4 * (j : ℤ) := by
  rw [vertexLabelAt_q6]
  simp only [show 0 < 4 * k + 2 + 4 * j + 4 by omega,
    show 4 * k + 2 + 4 * j + 4 < 8 * k + 3 by omega, ↓reduceIte,
    show 4 * k + 2 + 4 * j + 4 - 1 = 4 * k + 2 + 4 * j + 3 by omega]
  rw [q6Label_block3 hj]
  by_cases hj2 : j + 2 < k
  · have hR : q6Label k (4 * k + 2 + 4 * j + 4) =
        -6 * (k : ℤ) - 5 - 2 * ((j + 1 : ℕ) : ℤ) := by
      simpa [Nat.mul_add, Nat.add_assoc] using q6Label_block0 (k := k) (j := j + 1) hj2
    rw [hR]; push_cast; omega
  · have heq : 4 * k + 2 + 4 * j + 4 = 8 * k - 2 := by omega
    rw [heq, q6Label_end0 (by omega)]; omega

private lemma vertexSum_q6_end1 {k : ℕ} (hk : 1 ≤ k)
    (hv : 8 * k - 1 < (modSixteenCaseSevenRightList k).length + 1) :
    vertexLabelAt (modSixteenCaseSevenRightList k) ⟨8 * k - 1, hv⟩ = -8 * (k : ℤ) - 2 := by
  rw [vertexLabelAt_q6]
  simp only [show 0 < 8 * k - 1 by omega, show 8 * k - 1 < 8 * k + 3 by omega, ↓reduceIte,
    show 8 * k - 1 - 1 = 8 * k - 2 by omega]
  rw [q6Label_end0 hk, q6Label_end1 hk]; omega

private lemma vertexSum_q6_end2 {k : ℕ} (hk : 1 ≤ k)
    (hv : 8 * k < (modSixteenCaseSevenRightList k).length + 1) :
    vertexLabelAt (modSixteenCaseSevenRightList k) ⟨8 * k, hv⟩ = -8 * (k : ℤ) - 1 := by
  rw [vertexLabelAt_q6]
  simp only [show 0 < 8 * k by omega, show 8 * k < 8 * k + 3 by omega, ↓reduceIte]
  rw [q6Label_end1 hk, q6Label_end2 hk]; omega

private lemma vertexSum_q6_end3 {k : ℕ} (hk : 1 ≤ k)
    (hv : 8 * k + 1 < (modSixteenCaseSevenRightList k).length + 1) :
    vertexLabelAt (modSixteenCaseSevenRightList k) ⟨8 * k + 1, hv⟩ = -8 * (k : ℤ) - 3 := by
  rw [vertexLabelAt_q6]
  simp only [show 0 < 8 * k + 1 by omega, show 8 * k + 1 < 8 * k + 3 by omega, ↓reduceIte,
    Nat.add_sub_cancel]
  rw [q6Label_end2 hk, q6Label_end3 hk]; omega

private lemma vertexSum_q6_end4 {k : ℕ} (hk : 1 ≤ k)
    (hv : 8 * k + 2 < (modSixteenCaseSevenRightList k).length + 1) :
    vertexLabelAt (modSixteenCaseSevenRightList k) ⟨8 * k + 2, hv⟩ = -8 * (k : ℤ) - 5 := by
  rw [vertexLabelAt_q6]
  simp only [show 0 < 8 * k + 2 by omega, show 8 * k + 2 < 8 * k + 3 by omega, ↓reduceIte,
    show 8 * k + 2 - 1 = 8 * k + 1 by omega]
  rw [q6Label_end3 hk, q6Label_end4 hk]; omega

private lemma vertexSum_q6_last {k : ℕ} (hk : 1 ≤ k)
    (hv : 8 * k + 3 < (modSixteenCaseSevenRightList k).length + 1) :
    vertexLabelAt (modSixteenCaseSevenRightList k) ⟨8 * k + 3, hv⟩ = -8 * (k : ℤ) - 4 := by
  rw [vertexLabelAt_q6]
  simp only [show 0 < 8 * k + 3 by omega, lt_irrefl, ↓reduceIte, add_zero,
    show 8 * k + 3 - 1 = 8 * k + 2 by omega]
  exact q6Label_end4 hk

private lemma mem_modSixteenCaseSevenLeftList_of_bounds {k : ℕ} {x : ℤ}
    (hx : (-6 * (k : ℤ) - 3 ≤ x ∧ x ≤ -4 * (k : ℤ) - 3) ∨
      (-4 * (k : ℤ) - 2 ≤ x ∧ x ≤ -2 * (k : ℤ) - 2) ∨
      x = 2 * (k : ℤ) ∨
      (2 * (k : ℤ) + 2 ≤ x ∧ x ≤ 4 * (k : ℤ) + 2) ∨
      (4 * (k : ℤ) + 3 ≤ x ∧ x ≤ 6 * (k : ℤ) + 3)) :
    x ∈ modSixteenCaseSevenLeftList k := by
  rw [mem_modSixteenCaseSevenLeftList_iff]
  rcases hx with h1 | h2 | h3 | h4 | h5
  · obtain ⟨j, hj⟩ : ∃ j : ℕ, (j : ℤ) = -4 * (k : ℤ) - 3 - x :=
      ⟨(-4 * (k : ℤ) - 3 - x).toNat, Int.toNat_of_nonneg (by omega)⟩
    exact ⟨2 * j + 1, by omega, by rw [q5Label_two_mul_add_one (by omega)]; omega⟩
  · obtain ⟨j, hj⟩ : ∃ j : ℕ, (j : ℤ) = -2 * (k : ℤ) - 2 - x :=
      ⟨(-2 * (k : ℤ) - 2 - x).toNat, Int.toNat_of_nonneg (by omega)⟩
    exact ⟨4 * k + 3 + (2 * j + 1), by omega,
      by rw [q5Label_shift_two_mul_add_one (by omega)]; omega⟩
  · exact ⟨4 * k + 2, by omega, by rw [q5Label_four_mul_add_two]; omega⟩
  · obtain ⟨j, hj⟩ : ∃ j : ℕ, (j : ℤ) = 4 * (k : ℤ) + 2 - x :=
      ⟨(4 * (k : ℤ) + 2 - x).toNat, Int.toNat_of_nonneg (by omega)⟩
    exact ⟨2 * j, by omega, by rw [q5Label_two_mul (by omega)]; omega⟩
  · obtain ⟨j, hj⟩ : ∃ j : ℕ, (j : ℤ) = 6 * (k : ℤ) + 3 - x :=
      ⟨(6 * (k : ℤ) + 3 - x).toNat, Int.toNat_of_nonneg (by omega)⟩
    exact ⟨4 * k + 3 + 2 * j, by omega, by rw [q5Label_shift_two_mul (by omega)]; omega⟩

private lemma mem_modSixteenCaseSevenRightList_of_bounds {k : ℕ} (hk : 1 ≤ k) {x : ℤ}
    (hx : (-8 * (k : ℤ) - 4 ≤ x ∧ x ≤ -6 * (k : ℤ) - 4) ∨
      (-2 * (k : ℤ) - 1 ≤ x ∧ x ≤ -1) ∨
      (1 ≤ x ∧ x ≤ 2 * (k : ℤ) - 1) ∨
      x = 2 * (k : ℤ) + 1 ∨
      (6 * (k : ℤ) + 4 ≤ x ∧ x ≤ 8 * (k : ℤ) + 4)) :
    x ∈ modSixteenCaseSevenRightList k := by
  rw [mem_modSixteenCaseSevenRightList_iff]
  rcases hx with h1 | h2 | h3 | h4 | h5
  · by_cases hx84 : x = -8 * (k : ℤ) - 4
    · exact ⟨8 * k + 2, by omega, by rw [q6Label_end4 hk]; omega⟩
    · by_cases hx83 : x = -8 * (k : ℤ) - 3
      · exact ⟨8 * k - 2, by omega, by rw [q6Label_end0 hk]; omega⟩
      · by_cases hx82 : x = -8 * (k : ℤ) - 2
        · exact ⟨8 * k, by omega, by rw [q6Label_end2 hk]; omega⟩
        · by_cases hmod : x % 2 = 0
          · obtain ⟨j, hj⟩ : ∃ j : ℕ, 2 * (j : ℤ) = -6 * (k : ℤ) - 4 - x :=
              ⟨(-6 * (k : ℤ) - 4 - x).toNat / 2, by omega⟩
            exact ⟨4 * k + 2 + 4 * j + 2, by omega, by rw [q6Label_block2 (by omega)]; omega⟩
          · obtain ⟨j, hj⟩ : ∃ j : ℕ, 2 * (j : ℤ) = -6 * (k : ℤ) - 5 - x :=
              ⟨(-6 * (k : ℤ) - 5 - x).toNat / 2, by omega⟩
            exact ⟨4 * k + 2 + 4 * j, by omega, by rw [q6Label_block0 (by omega)]; omega⟩
  · by_cases hxm1 : x = -1
    · exact ⟨8 * k + 1, by omega, by rw [q6Label_end3 hk]; omega⟩
    · obtain ⟨j, hj⟩ : ∃ j : ℕ, (j : ℤ) = -2 - x :=
        ⟨(-2 - x).toNat, Int.toNat_of_nonneg (by omega)⟩
      exact ⟨2 * j + 1, by omega, by rw [q6Label_two_mul_add_one (by omega)]; omega⟩
  · by_cases hx1 : x = 1
    · exact ⟨8 * k - 1, by omega, by rw [q6Label_end1 hk]; omega⟩
    · by_cases hmod : x % 2 = 0
      · obtain ⟨j, hj⟩ : ∃ j : ℕ, 2 * (j : ℤ) = 2 * (k : ℤ) - 2 - x :=
          ⟨(2 * (k : ℤ) - 2 - x).toNat / 2, by omega⟩
        exact ⟨4 * k + 2 + 4 * j + 1, by omega, by rw [q6Label_block1 (by omega)]; omega⟩
      · obtain ⟨j, hj⟩ : ∃ j : ℕ, 2 * (j : ℤ) = 2 * (k : ℤ) - 1 - x :=
          ⟨(2 * (k : ℤ) - 1 - x).toNat / 2, by omega⟩
        exact ⟨4 * k + 2 + 4 * j + 3, by omega, by rw [q6Label_block3 (by omega)]; omega⟩
  · exact ⟨4 * k + 1, by omega, by rw [q6Label_four_mul_add_one]; omega⟩
  · by_cases hx64 : x = 6 * (k : ℤ) + 4
    · exact ⟨4 * k, by omega, by rw [q6Label_four_mul]; omega⟩
    · obtain ⟨j, hj⟩ : ∃ j : ℕ, (j : ℤ) = 8 * (k : ℤ) + 4 - x :=
        ⟨(8 * (k : ℤ) + 4 - x).toNat, Int.toNat_of_nonneg (by omega)⟩
      exact ⟨2 * j, by omega, by rw [q6Label_two_mul (by omega)]; omega⟩

private lemma mem_vertexSumList_modSixteenCaseSevenLeftList_of_bounds {k : ℕ} {y : ℤ}
    (hy : (-4 * (k : ℤ) - 3 ≤ y ∧ y ≤ -1) ∨
      (1 ≤ y ∧ y ≤ 4 * (k : ℤ) + 2) ∨
      y = 8 * (k : ℤ) + 3) :
    y ∈ vertexSumList (modSixteenCaseSevenLeftList k) := by
  have hlen : (modSixteenCaseSevenLeftList k).length + 1 = 8 * k + 6 := by
    rw [length_modSixteenCaseSevenLeftList]
  rcases hy with h1 | h2 | h3
  · by_cases hym3 : y = -4 * (k : ℤ) - 3
    · exact mem_vertexSumList_of_label (4 * k + 2) (by omega)
        (by rw [vertexSum_q5_mid_left]; omega)
    · by_cases hym2 : y = -4 * (k : ℤ) - 2
      · exact mem_vertexSumList_of_label (8 * k + 5) (by omega)
          (by rw [vertexSum_q5_last]; omega)
      · by_cases hmod : y % 2 = 0
        · obtain ⟨j, hj⟩ : ∃ j : ℕ, 2 * (j : ℤ) = -2 - y :=
            ⟨(-2 - y).toNat / 2, by omega⟩
          exact mem_vertexSumList_of_label (2 * j + 2) (by omega)
            (by rw [vertexSum_q5_even_low (by omega)]; omega)
        · obtain ⟨j, hj⟩ : ∃ j : ℕ, 2 * (j : ℤ) = -1 - y :=
            ⟨(-1 - y).toNat / 2, by omega⟩
          exact mem_vertexSumList_of_label (2 * j + 1) (by omega)
            (by rw [vertexSum_q5_odd_low (by omega)]; omega)
  · by_cases hy42 : y = 4 * (k : ℤ) + 2
    · exact mem_vertexSumList_of_label 0 (by omega) (by rw [vertexSum_q5_zero]; omega)
    · by_cases hmod : y % 2 = 0
      · obtain ⟨j, hj⟩ : ∃ j : ℕ, 2 * (j : ℤ) = 4 * (k : ℤ) - y :=
          ⟨(4 * (k : ℤ) - y).toNat / 2, by omega⟩
        exact mem_vertexSumList_of_label (4 * k + 5 + 2 * j) (by omega)
          (by rw [vertexSum_q5_even_high (by omega)]; omega)
      · obtain ⟨j, hj⟩ : ∃ j : ℕ, 2 * (j : ℤ) = 4 * (k : ℤ) + 1 - y :=
          ⟨(4 * (k : ℤ) + 1 - y).toNat / 2, by omega⟩
        exact mem_vertexSumList_of_label (4 * k + 4 + 2 * j) (by omega)
          (by rw [vertexSum_q5_odd_high (by omega)]; omega)
  · exact mem_vertexSumList_of_label (4 * k + 3) (by omega)
      (by rw [vertexSum_q5_mid_right]; omega)

private lemma mem_vertexSumList_modSixteenCaseSevenRightList_of_bounds {k : ℕ} (hk : 1 ≤ k) {y : ℤ}
    (hy : (-8 * (k : ℤ) - 5 ≤ y ∧ y ≤ -4 * (k : ℤ) - 4) ∨
      (4 * (k : ℤ) + 3 ≤ y ∧ y ≤ 8 * (k : ℤ) + 2) ∨
      y = 8 * (k : ℤ) + 4 ∨
      y = 8 * (k : ℤ) + 5) :
    y ∈ vertexSumList (modSixteenCaseSevenRightList k) := by
  have hlen : (modSixteenCaseSevenRightList k).length + 1 = 8 * k + 4 := by
    rw [length_modSixteenCaseSevenRightList]
  rcases hy with h1 | h2 | h3 | h4
  · by_cases hym5 : y = -8 * (k : ℤ) - 5
    · exact mem_vertexSumList_of_label (8 * k + 2) (by omega)
        (by rw [vertexSum_q6_end4 hk]; omega)
    · by_cases hym4 : y = -8 * (k : ℤ) - 4
      · exact mem_vertexSumList_of_label (8 * k + 3) (by omega)
          (by rw [vertexSum_q6_last hk]; omega)
      · by_cases hym3 : y = -8 * (k : ℤ) - 3
        · exact mem_vertexSumList_of_label (8 * k + 1) (by omega)
            (by rw [vertexSum_q6_end3 hk]; omega)
        · by_cases hym2 : y = -8 * (k : ℤ) - 2
          · exact mem_vertexSumList_of_label (8 * k - 1) (by omega)
              (by rw [vertexSum_q6_end1 hk]; omega)
          · by_cases hym1 : y = -8 * (k : ℤ) - 1
            · exact mem_vertexSumList_of_label (8 * k) (by omega)
                (by rw [vertexSum_q6_end2 hk]; omega)
            · by_cases hy44 : y = -4 * (k : ℤ) - 4
              · exact mem_vertexSumList_of_label (4 * k + 2) (by omega)
                  (by rw [vertexSum_q6_four_mul_add_two hk]; omega)
              · obtain ⟨d, hd⟩ : ∃ d : ℕ, (d : ℤ) = -4 * (k : ℤ) - 4 - y :=
                  ⟨(-4 * (k : ℤ) - 4 - y).toNat, Int.toNat_of_nonneg (by omega)⟩
                obtain ⟨j, r, hr, rfl⟩ : ∃ j r, r < 4 ∧ d = 4 * j + r :=
                  ⟨d / 4, d % 4, by omega, by omega⟩
                rcases (by omega : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 0) with rfl | rfl | rfl | rfl
                · exact mem_vertexSumList_of_label (4 * k + 2 + 4 * j + 3) (by omega)
                    (by rw [vertexSum_q6_block3 j (by omega)]; omega)
                · exact mem_vertexSumList_of_label (4 * k + 2 + 4 * j + 2) (by omega)
                    (by rw [vertexSum_q6_block2 j (by omega)]; omega)
                · exact mem_vertexSumList_of_label (4 * k + 2 + 4 * j + 1) (by omega)
                    (by rw [vertexSum_q6_block1 j (by omega)]; omega)
                · exact mem_vertexSumList_of_label (4 * k + 2 + 4 * (j - 1) + 4) (by omega)
                    (by rw [vertexSum_q6_block4 (j - 1) (by omega)]; omega)
  · by_cases hy43 : y = 4 * (k : ℤ) + 3
    · exact mem_vertexSumList_of_label (4 * k) (by omega)
        (by rw [vertexSum_q6_mid_left hk]; omega)
    · by_cases hmod : y % 2 = 0
      · obtain ⟨j, hj⟩ : ∃ j : ℕ, 2 * (j : ℤ) = 8 * (k : ℤ) + 2 - y :=
          ⟨(8 * (k : ℤ) + 2 - y).toNat / 2, by omega⟩
        exact mem_vertexSumList_of_label (2 * j + 1) (by omega)
          (by rw [vertexSum_q6_odd_low (by omega)]; omega)
      · obtain ⟨j, hj⟩ : ∃ j : ℕ, 2 * (j : ℤ) = 8 * (k : ℤ) + 1 - y :=
          ⟨(8 * (k : ℤ) + 1 - y).toNat / 2, by omega⟩
        exact mem_vertexSumList_of_label (2 * j + 2) (by omega)
          (by rw [vertexSum_q6_even_low (by omega)]; omega)
  · exact mem_vertexSumList_of_label 0 (by omega) (by rw [vertexSum_q6_zero hk]; omega)
  · exact mem_vertexSumList_of_label (4 * k + 1) (by omega)
      (by rw [vertexSum_q6_mid_right]; omega)

private lemma vertexLabelAt_modSixteenCaseSevenLeftList_mem {k : ℕ}
    (v : Fin ((modSixteenCaseSevenLeftList k).length + 1)) :
    vertexLabelAt (modSixteenCaseSevenLeftList k) v ∈
      SimpleGraph.superEdgeGracefulTargetFinset (2 * (8 * k + 4) + 2) := by
  rw [SimpleGraph.mem_superEdgeGracefulTargetFinset_iff]
  have hdiv : (2 * (8 * k + 4) + 2) / 2 = 8 * k + 5 := by omega
  rw [hdiv]
  rcases v with ⟨v, hv⟩
  have hlen : (modSixteenCaseSevenLeftList k).length + 1 = 8 * k + 6 := by
    rw [length_modSixteenCaseSevenLeftList]
  have hval : ∃ y, vertexLabelAt (modSixteenCaseSevenLeftList k) ⟨v, hv⟩ = y ∧
      -(8 * (k : ℤ) + 5) ≤ y ∧ y ≤ 8 * (k : ℤ) + 5 ∧ y ≠ 0 := by
    by_cases hv0 : v = 0
    · subst hv0; exact ⟨_, vertexSum_q5_zero hv, by omega, by omega, by omega⟩
    · by_cases hv1 : v < 4 * k + 2
      · obtain ⟨j, rfl | rfl⟩ : ∃ j, v = 2 * j ∨ v = 2 * j + 1 := ⟨v / 2, by omega⟩
        · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
          exact ⟨_, vertexSum_q5_even_low (by omega) hv, by omega, by omega, by omega⟩
        · exact ⟨_, vertexSum_q5_odd_low (by omega) hv, by omega, by omega, by omega⟩
      · by_cases hv2 : v = 4 * k + 2
        · subst hv2; exact ⟨_, vertexSum_q5_mid_left hv, by omega, by omega, by omega⟩
        · by_cases hv3 : v = 4 * k + 3
          · subst hv3; exact ⟨_, vertexSum_q5_mid_right hv, by omega, by omega, by omega⟩
          · by_cases hv4 : v < 8 * k + 5
            · obtain ⟨j, rfl | rfl⟩ : ∃ j,
                  v = 4 * k + 4 + 2 * j ∨ v = 4 * k + 5 + 2 * j :=
                ⟨(v - (4 * k + 4)) / 2, by omega⟩
              · exact ⟨_, vertexSum_q5_odd_high (by omega) hv, by omega, by omega, by omega⟩
              · exact ⟨_, vertexSum_q5_even_high (by omega) hv, by omega, by omega, by omega⟩
            · have hvlast : v = 8 * k + 5 := by omega
              subst hvlast; exact ⟨_, vertexSum_q5_last hv, by omega, by omega, by omega⟩
  obtain ⟨y, hy, hlo, hhi, hne⟩ := hval
  rw [hy]; push_cast; exact ⟨hlo, hhi, Or.inr hne⟩

private lemma vertexLabelAt_modSixteenCaseSevenRightList_mem {k : ℕ} (hk : 1 ≤ k)
    (v : Fin ((modSixteenCaseSevenRightList k).length + 1)) :
    vertexLabelAt (modSixteenCaseSevenRightList k) v ∈
      SimpleGraph.superEdgeGracefulTargetFinset (2 * (8 * k + 4) + 2) := by
  rw [SimpleGraph.mem_superEdgeGracefulTargetFinset_iff]
  have hdiv : (2 * (8 * k + 4) + 2) / 2 = 8 * k + 5 := by omega
  rw [hdiv]
  rcases v with ⟨v, hv⟩
  have hlen : (modSixteenCaseSevenRightList k).length + 1 = 8 * k + 4 := by
    rw [length_modSixteenCaseSevenRightList]
  have hval : ∃ y, vertexLabelAt (modSixteenCaseSevenRightList k) ⟨v, hv⟩ = y ∧
      -(8 * (k : ℤ) + 5) ≤ y ∧ y ≤ 8 * (k : ℤ) + 5 ∧ y ≠ 0 := by
    by_cases hv0 : v = 0
    · subst hv0; exact ⟨_, vertexSum_q6_zero hk hv, by omega, by omega, by omega⟩
    · by_cases hv1 : v < 4 * k
      · obtain ⟨j, rfl | rfl⟩ : ∃ j, v = 2 * j ∨ v = 2 * j + 1 := ⟨v / 2, by omega⟩
        · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
          exact ⟨_, vertexSum_q6_even_low (by omega) hv, by omega, by omega, by omega⟩
        · exact ⟨_, vertexSum_q6_odd_low (by omega) hv, by omega, by omega, by omega⟩
      · by_cases hv2 : v = 4 * k
        · subst hv2; exact ⟨_, vertexSum_q6_mid_left hk hv, by omega, by omega, by omega⟩
        · by_cases hv3 : v = 4 * k + 1
          · subst hv3; exact ⟨_, vertexSum_q6_mid_right hv, by omega, by omega, by omega⟩
          · by_cases hv4 : v = 4 * k + 2
            · subst hv4
              exact ⟨_, vertexSum_q6_four_mul_add_two hk hv, by omega, by omega, by omega⟩
            · by_cases hv5 : v ≤ 8 * k - 2
              · obtain ⟨j, hcases⟩ : ∃ j,
                    v = 4 * k + 2 + 4 * j + 1 ∨
                    v = 4 * k + 2 + 4 * j + 2 ∨
                    v = 4 * k + 2 + 4 * j + 3 ∨
                    v = 4 * k + 2 + 4 * j + 4 := ⟨(v - (4 * k + 3)) / 4, by omega⟩
                rcases hcases with rfl | rfl | rfl | rfl
                · exact ⟨_, vertexSum_q6_block1 j (by omega) (by omega),
                    by omega, by omega, by omega⟩
                · exact ⟨_, vertexSum_q6_block2 j (by omega) (by omega),
                    by omega, by omega, by omega⟩
                · exact ⟨_, vertexSum_q6_block3 j (by omega) (by omega),
                    by omega, by omega, by omega⟩
                · exact ⟨_, vertexSum_q6_block4 j (by omega) (by omega),
                    by omega, by omega, by omega⟩
              · by_cases hv6 : v = 8 * k - 1
                · subst hv6; exact ⟨_, vertexSum_q6_end1 hk hv, by omega, by omega, by omega⟩
                · by_cases hv7 : v = 8 * k
                  · subst hv7; exact ⟨_, vertexSum_q6_end2 hk hv, by omega, by omega, by omega⟩
                  · by_cases hv8 : v = 8 * k + 1
                    · subst hv8; exact ⟨_, vertexSum_q6_end3 hk hv, by omega, by omega, by omega⟩
                    · by_cases hv9 : v = 8 * k + 2
                      · subst hv9; exact ⟨_, vertexSum_q6_end4 hk hv, by omega, by omega, by omega⟩
                      · have hvlast : v = 8 * k + 3 := by omega
                        subst hvlast
                        exact ⟨_, vertexSum_q6_last hk hv, by omega, by omega, by omega⟩
  obtain ⟨y, hy, hlo, hhi, hne⟩ := hval
  rw [hy]; push_cast; exact ⟨hlo, hhi, Or.inr hne⟩

/-- **Case 7 of Theorem 1**: For every positive integer `k` (`1 ≤ k`), the path graph
`SimpleGraph.pathGraph (16 * k + 10)` is super edge-graceful, witnessed by joining `Q₅(k)` and
`Q₆(k)` across a `0`-labeled bridge edge. -/
theorem isSuperEdgeGraceful_pathGraph_sixteen_mul_add_ten {k : ℕ} (hk : 1 ≤ k) :
    (SimpleGraph.pathGraph (16 * k + 10)).IsSuperEdgeGraceful := by
  have h16 : 16 * k + 10 = 2 * (8 * k + 4) + 2 := by omega
  rw [h16]
  refine isSuperEdgeGraceful_of_bridge_lists
    (L₁ := modSixteenCaseSevenLeftList k) (L₂ := modSixteenCaseSevenRightList k)
    (M := 8 * k + 4)
    (by simp only [length_modSixteenCaseSevenLeftList, length_modSixteenCaseSevenRightList]; omega)
    ?_ ?_ ?_ ?_
  · intro x hx
    rw [SimpleGraph.mem_superEdgeGracefulTargetFinset_iff]
    have hdiv : (2 * (8 * k + 4) + 1) / 2 = 8 * k + 4 := by omega
    rw [hdiv]
    rw [List.mem_append, mem_modSixteenCaseSevenLeftList_iff,
      mem_modSixteenCaseSevenRightList_iff] at hx
    rcases hx with ⟨i, hi, rfl⟩ | ⟨i, _, rfl⟩
    · have hb := q5Label_bounds hi
      push_cast; exact ⟨by omega, by omega, Or.inl ⟨8 * k + 4, rfl⟩⟩
    · have hb := q6Label_bounds hk i
      push_cast; exact ⟨by omega, by omega, Or.inl ⟨8 * k + 4, rfl⟩⟩
  · intro x hx
    rw [SimpleGraph.mem_superEdgeGracefulTargetFinset_iff] at hx
    have hdiv : (2 * (8 * k + 4) + 1) / 2 = 8 * k + 4 := by omega
    rw [hdiv] at hx
    rcases hx with ⟨hlo, hhi, _⟩
    push_cast at hlo hhi
    by_cases hx0 : x = 0
    · exact Or.inl hx0
    · by_cases hL :
          (-6 * (k : ℤ) - 3 ≤ x ∧ x ≤ -4 * (k : ℤ) - 3) ∨
          (-4 * (k : ℤ) - 2 ≤ x ∧ x ≤ -2 * (k : ℤ) - 2) ∨
          x = 2 * (k : ℤ) ∨
          (2 * (k : ℤ) + 2 ≤ x ∧ x ≤ 4 * (k : ℤ) + 2) ∨
          (4 * (k : ℤ) + 3 ≤ x ∧ x ≤ 6 * (k : ℤ) + 3)
      · exact Or.inr (Or.inl (mem_modSixteenCaseSevenLeftList_of_bounds hL))
      · refine Or.inr (Or.inr (mem_modSixteenCaseSevenRightList_of_bounds hk ?_)); omega
  · intro y hy
    rw [List.mem_append, mem_vertexSumList_iff, mem_vertexSumList_iff] at hy
    rcases hy with ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩
    · exact vertexLabelAt_modSixteenCaseSevenLeftList_mem ⟨v, hv⟩
    · exact vertexLabelAt_modSixteenCaseSevenRightList_mem hk ⟨v, hv⟩
  · intro y hy
    rw [SimpleGraph.mem_superEdgeGracefulTargetFinset_iff] at hy
    have hdiv : (2 * (8 * k + 4) + 2) / 2 = 8 * k + 5 := by omega
    have hnotodd : ¬Odd (2 * (8 * k + 4) + 2) := by
      rw [Nat.not_odd_iff_even]; exact ⟨8 * k + 5, by omega⟩
    rw [hdiv] at hy
    simp only [hnotodd, false_or, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hy
    rcases hy with ⟨hlo, hhi, hne⟩
    by_cases hL :
        (-4 * (k : ℤ) - 3 ≤ y ∧ y ≤ -1) ∨
        (1 ≤ y ∧ y ≤ 4 * (k : ℤ) + 2) ∨
        y = 8 * (k : ℤ) + 3
    · exact Or.inl (mem_vertexSumList_modSixteenCaseSevenLeftList_of_bounds hL)
    · refine Or.inr (mem_vertexSumList_modSixteenCaseSevenRightList_of_bounds hk ?_); omega

end CaseSeven

end Papers.arxiv_0804_3640
