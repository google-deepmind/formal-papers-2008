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
# Super Edge-Graceful Paths for Orders 2 Modulo 16

This module constructs explicit edge-label lists and proves super edge-gracefulness of
`SimpleGraph.pathGraph n` for `n = 16 * k + 2` (`1 ≤ k`), corresponding to Case 6 of Theorem 1 in
Cichacz, Froncek, and Xu (`arXiv:0804.3640v1`).

## Main declarations

* `Papers.«arxiv-0804.3640».q3Label`, `Papers.«arxiv-0804.3640».q4Label`,
  `Papers.«arxiv-0804.3640».modSixteenCaseSixLeftList`,
  `Papers.«arxiv-0804.3640».modSixteenCaseSixRightList`,
  `Papers.«arxiv-0804.3640».isSuperEdgeGraceful_pathGraph_sixteen_mul_add_two`: explicit edge-label
  sequences `Q₃(k)` and `Q₄(k)` joined by a `0`-labeled bridge edge, proving that
  `SimpleGraph.pathGraph (16 * k + 2)` is super edge-graceful for all `1 ≤ k`.

## Source correspondence

Corresponds to `labeling.tex`, Theorem 1, Case 6
(`n ≡ 2 (mod 16)`): `q3Label`, `q4Label`, `modSixteenCaseSixLeftList`,
`modSixteenCaseSixRightList`, `isSuperEdgeGraceful_pathGraph_sixteen_mul_add_two`.
-/

@[expose] public section

namespace Papers.arxiv_0804_3640

/-! ### 1. Case 6: `n = 16 * k + 2` (`1 ≤ k`) -/

section CaseSix

/-- Edge-label formula at index `i` for the left path `Q₃(k)` of length `8 * k + 1` in the
construction for `P_{16k + 2}`. -/
def q3Label (k i : ℕ) : ℤ :=
  if i < 4 * k then
    if i % 2 = 0 then 4 * (k : ℤ) - (i / 2 : ℕ)
    else -4 * (k : ℤ) - 1 - (i / 2 : ℕ)
  else if i = 4 * k then
    2 * (k : ℤ) - 1
  else if (i - (4 * k + 1)) % 2 = 0 then
    6 * (k : ℤ) - ((i - (4 * k + 1)) / 2 : ℕ)
  else
    -2 * (k : ℤ) - 1 - ((i - (4 * k + 1)) / 2 : ℕ)

lemma q3Label_def (k i : ℕ) :
    q3Label k i =
      if i < 4 * k then
        if i % 2 = 0 then 4 * (k : ℤ) - (i / 2 : ℕ)
        else -4 * (k : ℤ) - 1 - (i / 2 : ℕ)
      else if i = 4 * k then
        2 * (k : ℤ) - 1
      else if (i - (4 * k + 1)) % 2 = 0 then
        6 * (k : ℤ) - ((i - (4 * k + 1)) / 2 : ℕ)
      else
        -2 * (k : ℤ) - 1 - ((i - (4 * k + 1)) / 2 : ℕ) := rfl

/-- Edge-label formula at index `i` for the right path `Q₄(k)` of length `8 * k - 1` in the
construction for `P_{16k + 2}`. -/
def q4Label (k i : ℕ) : ℤ :=
  if i < 4 * k - 2 then
    if i % 2 = 0 then 8 * (k : ℤ) - (i / 2 : ℕ)
    else -2 - (i / 2 : ℕ)
  else if i = 4 * k - 2 then
    6 * (k : ℤ) + 1
  else if i = 4 * k - 1 then
    2 * (k : ℤ)
  else if i < 8 * k - 4 then
    if (i - 4 * k) % 4 = 0 then -6 * (k : ℤ) - 2 - 2 * ((i - 4 * k) / 4 : ℕ)
    else if (i - 4 * k) % 4 = 1 then 2 * (k : ℤ) - 3 - 2 * ((i - 4 * k) / 4 : ℕ)
    else if (i - 4 * k) % 4 = 2 then -6 * (k : ℤ) - 1 - 2 * ((i - 4 * k) / 4 : ℕ)
    else 2 * (k : ℤ) - 2 - 2 * ((i - 4 * k) / 4 : ℕ)
  else if i = 8 * k - 4 then
    -8 * (k : ℤ)
  else if i = 8 * k - 3 then
    -1
  else
    -8 * (k : ℤ) + 1

lemma q4Label_def (k i : ℕ) :
    q4Label k i =
      if i < 4 * k - 2 then
        if i % 2 = 0 then 8 * (k : ℤ) - (i / 2 : ℕ)
        else -2 - (i / 2 : ℕ)
      else if i = 4 * k - 2 then
        6 * (k : ℤ) + 1
      else if i = 4 * k - 1 then
        2 * (k : ℤ)
      else if i < 8 * k - 4 then
        if (i - 4 * k) % 4 = 0 then -6 * (k : ℤ) - 2 - 2 * ((i - 4 * k) / 4 : ℕ)
        else if (i - 4 * k) % 4 = 1 then 2 * (k : ℤ) - 3 - 2 * ((i - 4 * k) / 4 : ℕ)
        else if (i - 4 * k) % 4 = 2 then -6 * (k : ℤ) - 1 - 2 * ((i - 4 * k) / 4 : ℕ)
        else 2 * (k : ℤ) - 2 - 2 * ((i - 4 * k) / 4 : ℕ)
      else if i = 8 * k - 4 then
        -8 * (k : ℤ)
      else if i = 8 * k - 3 then
        -1
      else
        -8 * (k : ℤ) + 1 := rfl

/-- The left edge-label list `Q₃(k)` of length `8 * k + 1` in Case 6 (`n = 16 * k + 2`). -/
def modSixteenCaseSixLeftList (k : ℕ) : List ℤ :=
  (List.range (8 * k + 1)).map (q3Label k)

lemma modSixteenCaseSixLeftList_def (k : ℕ) :
    modSixteenCaseSixLeftList k = (List.range (8 * k + 1)).map (q3Label k) := rfl

@[simp]
lemma length_modSixteenCaseSixLeftList (k : ℕ) :
    (modSixteenCaseSixLeftList k).length = 8 * k + 1 := by
  simp [modSixteenCaseSixLeftList]

@[simp]
lemma getElem_modSixteenCaseSixLeftList (k i : ℕ)
    (hi : i < (modSixteenCaseSixLeftList k).length) :
    (modSixteenCaseSixLeftList k)[i] = q3Label k i := by
  simp [modSixteenCaseSixLeftList]

/-- The right edge-label list `Q₄(k)` of length `8 * k - 1` in Case 6 (`n = 16 * k + 2`). -/
def modSixteenCaseSixRightList (k : ℕ) : List ℤ :=
  (List.range (8 * k - 1)).map (q4Label k)

lemma modSixteenCaseSixRightList_def (k : ℕ) :
    modSixteenCaseSixRightList k = (List.range (8 * k - 1)).map (q4Label k) := rfl

@[simp]
lemma length_modSixteenCaseSixRightList (k : ℕ) :
    (modSixteenCaseSixRightList k).length = 8 * k - 1 := by
  simp [modSixteenCaseSixRightList]

@[simp]
lemma getElem_modSixteenCaseSixRightList (k i : ℕ)
    (hi : i < (modSixteenCaseSixRightList k).length) :
    (modSixteenCaseSixRightList k)[i] = q4Label k i := by
  simp [modSixteenCaseSixRightList]

private lemma mem_modSixteenCaseSixLeftList_iff {k : ℕ} {x : ℤ} :
    x ∈ modSixteenCaseSixLeftList k ↔ ∃ i < 8 * k + 1, q3Label k i = x := by
  simp [modSixteenCaseSixLeftList]

private lemma mem_modSixteenCaseSixRightList_iff {k : ℕ} {x : ℤ} :
    x ∈ modSixteenCaseSixRightList k ↔ ∃ i < 8 * k - 1, q4Label k i = x := by
  simp [modSixteenCaseSixRightList]

private lemma q3Label_bounds {k i : ℕ} (hk : 1 ≤ k) (hi : i < 8 * k + 1) :
    -8 * (k : ℤ) ≤ q3Label k i ∧ q3Label k i ≤ 8 * (k : ℤ) := by
  dsimp only [q3Label]; split_ifs <;> omega

private lemma q4Label_bounds {k : ℕ} (hk : 1 ≤ k) (i : ℕ) :
    -8 * (k : ℤ) ≤ q4Label k i ∧ q4Label k i ≤ 8 * (k : ℤ) := by
  have hk' : (1 : ℤ) ≤ k := by exact_mod_cast hk
  dsimp only [q4Label]; split_ifs <;> omega

private lemma q3Label_two_mul {k j : ℕ} (hj : j < 2 * k) :
    q3Label k (2 * j) = 4 * (k : ℤ) - (j : ℤ) := by
  dsimp only [q3Label]; split_ifs <;> omega

private lemma q3Label_two_mul_add_one {k j : ℕ} (hj : j < 2 * k) :
    q3Label k (2 * j + 1) = -4 * (k : ℤ) - 1 - (j : ℤ) := by
  dsimp only [q3Label]; split_ifs <;> omega

private lemma q3Label_four_mul {k : ℕ} : q3Label k (4 * k) = 2 * (k : ℤ) - 1 := by
  dsimp only [q3Label]; split_ifs <;> omega

private lemma q3Label_shift_two_mul {k j : ℕ} (hj : j < 2 * k) :
    q3Label k (4 * k + 1 + 2 * j) = 6 * (k : ℤ) - (j : ℤ) := by
  dsimp only [q3Label]; split_ifs <;> omega

private lemma q3Label_shift_two_mul_add_one {k j : ℕ} :
    q3Label k (4 * k + 1 + (2 * j + 1)) = -2 * (k : ℤ) - 1 - (j : ℤ) := by
  dsimp only [q3Label]; split_ifs <;> omega

private lemma vertexLabelAt_q3 (k v : ℕ) (hv : v < (modSixteenCaseSixLeftList k).length + 1) :
    vertexLabelAt (modSixteenCaseSixLeftList k) ⟨v, hv⟩ =
      (if 0 < v then q3Label k (v - 1) else 0) + (if v < 8 * k + 1 then q3Label k v else 0) :=
  vertexLabelAt_of_list (length_modSixteenCaseSixLeftList k)
    (fun i _ ↦ getElem_modSixteenCaseSixLeftList k i _) v hv

private lemma vertexSum_q3_zero {k : ℕ} (hk : 1 ≤ k)
    (hv : 0 < (modSixteenCaseSixLeftList k).length + 1) :
    vertexLabelAt (modSixteenCaseSixLeftList k) ⟨0, hv⟩ = 4 * (k : ℤ) := by
  have h0 : q3Label k 0 = 4 * (k : ℤ) := by
    simpa using q3Label_two_mul (k := k) (j := 0) (by omega)
  rw [vertexLabelAt_q3]; simp [h0]

private lemma vertexSum_q3_odd_low {k j : ℕ} (hj : j < 2 * k)
    (hv : 2 * j + 1 < (modSixteenCaseSixLeftList k).length + 1) :
    vertexLabelAt (modSixteenCaseSixLeftList k) ⟨2 * j + 1, hv⟩ = -1 - 2 * (j : ℤ) := by
  rw [vertexLabelAt_q3]
  simp only [show 0 < 2 * j + 1 by omega, show 2 * j + 1 < 8 * k + 1 by omega, ↓reduceIte,
    Nat.add_sub_cancel]
  rw [q3Label_two_mul hj, q3Label_two_mul_add_one hj]; omega

private lemma vertexSum_q3_even_low {k j : ℕ} (hj : j + 1 < 2 * k)
    (hv : 2 * j + 2 < (modSixteenCaseSixLeftList k).length + 1) :
    vertexLabelAt (modSixteenCaseSixLeftList k) ⟨2 * j + 2, hv⟩ = -2 - 2 * (j : ℤ) := by
  rw [vertexLabelAt_q3]
  simp only [show 0 < 2 * j + 2 by omega, show 2 * j + 2 < 8 * k + 1 by omega, ↓reduceIte]
  rw [show 2 * j + 2 - 1 = 2 * j + 1 by omega, show 2 * j + 2 = 2 * (j + 1) by omega,
    q3Label_two_mul_add_one (by omega), q3Label_two_mul (by omega)]
  push_cast; omega

private lemma vertexSum_q3_mid_left {k : ℕ} (hk : 1 ≤ k)
    (hv : 4 * k < (modSixteenCaseSixLeftList k).length + 1) :
    vertexLabelAt (modSixteenCaseSixLeftList k) ⟨4 * k, hv⟩ = -4 * (k : ℤ) - 1 := by
  rw [vertexLabelAt_q3]
  simp only [show 0 < 4 * k by omega, show 4 * k < 8 * k + 1 by omega, ↓reduceIte,
    show 4 * k - 1 = 2 * (2 * k - 1) + 1 by omega]
  rw [q3Label_two_mul_add_one (by omega), q3Label_four_mul]; omega

private lemma vertexSum_q3_mid_right {k : ℕ} (hk : 1 ≤ k)
    (hv : 4 * k + 1 < (modSixteenCaseSixLeftList k).length + 1) :
    vertexLabelAt (modSixteenCaseSixLeftList k) ⟨4 * k + 1, hv⟩ = 8 * (k : ℤ) - 1 := by
  rw [vertexLabelAt_q3]
  simp only [show 0 < 4 * k + 1 by omega, show 4 * k + 1 < 8 * k + 1 by omega, ↓reduceIte,
    Nat.add_sub_cancel]
  have hR : q3Label k (4 * k + 1) = 6 * (k : ℤ) := by
    simpa using q3Label_shift_two_mul (k := k) (j := 0) (by omega)
  rw [q3Label_four_mul, hR]; omega

private lemma vertexSum_q3_odd_high {k j : ℕ} (hj : j < 2 * k)
    (hv : 4 * k + 2 + 2 * j < (modSixteenCaseSixLeftList k).length + 1) :
    vertexLabelAt (modSixteenCaseSixLeftList k) ⟨4 * k + 2 + 2 * j, hv⟩ =
      4 * (k : ℤ) - 1 - 2 * (j : ℤ) := by
  rw [vertexLabelAt_q3]
  simp only [show 0 < 4 * k + 2 + 2 * j by omega, show 4 * k + 2 + 2 * j < 8 * k + 1 by omega,
    ↓reduceIte]
  rw [show 4 * k + 2 + 2 * j - 1 = 4 * k + 1 + 2 * j by omega,
    show 4 * k + 2 + 2 * j = 4 * k + 1 + (2 * j + 1) by omega,
    q3Label_shift_two_mul hj, q3Label_shift_two_mul_add_one]
  omega

private lemma vertexSum_q3_even_high {k j : ℕ} (hj : j + 1 < 2 * k)
    (hv : 4 * k + 3 + 2 * j < (modSixteenCaseSixLeftList k).length + 1) :
    vertexLabelAt (modSixteenCaseSixLeftList k) ⟨4 * k + 3 + 2 * j, hv⟩ =
      4 * (k : ℤ) - 2 - 2 * (j : ℤ) := by
  rw [vertexLabelAt_q3]
  simp only [show 0 < 4 * k + 3 + 2 * j by omega, show 4 * k + 3 + 2 * j < 8 * k + 1 by omega,
    ↓reduceIte]
  rw [show 4 * k + 3 + 2 * j - 1 = 4 * k + 1 + (2 * j + 1) by omega,
    show 4 * k + 3 + 2 * j = 4 * k + 1 + 2 * (j + 1) by omega,
    q3Label_shift_two_mul_add_one, q3Label_shift_two_mul (by omega)]
  push_cast; omega

private lemma vertexSum_q3_last {k : ℕ} (hk : 1 ≤ k)
    (hv : 8 * k + 1 < (modSixteenCaseSixLeftList k).length + 1) :
    vertexLabelAt (modSixteenCaseSixLeftList k) ⟨8 * k + 1, hv⟩ = -4 * (k : ℤ) := by
  rw [vertexLabelAt_q3]
  simp only [show 0 < 8 * k + 1 by omega, lt_irrefl, ↓reduceIte, add_zero,
    show 8 * k + 1 - 1 = 4 * k + 1 + (2 * (2 * k - 1) + 1) by omega]
  rw [q3Label_shift_two_mul_add_one]; omega

private lemma q4Label_two_mul {k j : ℕ} (hj : j + 1 < 2 * k) :
    q4Label k (2 * j) = 8 * (k : ℤ) - (j : ℤ) := by
  dsimp only [q4Label]; split_ifs <;> omega

private lemma q4Label_two_mul_add_one {k j : ℕ} (hj : j + 1 < 2 * k) :
    q4Label k (2 * j + 1) = -2 - (j : ℤ) := by
  dsimp only [q4Label]; split_ifs <;> omega

private lemma q4Label_four_mul_sub_two {k : ℕ} (hk : 1 ≤ k) :
    q4Label k (4 * k - 2) = 6 * (k : ℤ) + 1 := by
  dsimp only [q4Label]; split_ifs <;> omega

private lemma q4Label_four_mul_sub_one {k : ℕ} (hk : 1 ≤ k) :
    q4Label k (4 * k - 1) = 2 * (k : ℤ) := by
  dsimp only [q4Label]; split_ifs <;> omega

private lemma q4Label_block0 {k j : ℕ} (hj : j + 1 < k) :
    q4Label k (4 * k + 4 * j) = -6 * (k : ℤ) - 2 - 2 * (j : ℤ) := by
  dsimp only [q4Label]; split_ifs <;> omega

private lemma q4Label_block1 {k j : ℕ} (hj : j + 1 < k) :
    q4Label k (4 * k + 4 * j + 1) = 2 * (k : ℤ) - 3 - 2 * (j : ℤ) := by
  dsimp only [q4Label]; split_ifs <;> omega

private lemma q4Label_block2 {k j : ℕ} (hj : j + 1 < k) :
    q4Label k (4 * k + 4 * j + 2) = -6 * (k : ℤ) - 1 - 2 * (j : ℤ) := by
  dsimp only [q4Label]; split_ifs <;> omega

private lemma q4Label_block3 {k j : ℕ} (hj : j + 1 < k) :
    q4Label k (4 * k + 4 * j + 3) = 2 * (k : ℤ) - 2 - 2 * (j : ℤ) := by
  dsimp only [q4Label]; split_ifs <;> omega

private lemma q4Label_end0 {k : ℕ} (hk : 1 ≤ k) : q4Label k (8 * k - 4) = -8 * (k : ℤ) := by
  dsimp only [q4Label]; split_ifs <;> omega

private lemma q4Label_end1 {k : ℕ} (hk : 1 ≤ k) : q4Label k (8 * k - 3) = -1 := by
  dsimp only [q4Label]; split_ifs <;> omega

private lemma q4Label_end2 {k : ℕ} (hk : 1 ≤ k) : q4Label k (8 * k - 2) = -8 * (k : ℤ) + 1 := by
  dsimp only [q4Label]; split_ifs <;> omega

private lemma vertexLabelAt_q4 (k v : ℕ) (hv : v < (modSixteenCaseSixRightList k).length + 1) :
    vertexLabelAt (modSixteenCaseSixRightList k) ⟨v, hv⟩ =
      (if 0 < v then q4Label k (v - 1) else 0) + (if v < 8 * k - 1 then q4Label k v else 0) :=
  vertexLabelAt_of_list (length_modSixteenCaseSixRightList k)
    (fun i hi ↦ getElem_modSixteenCaseSixRightList k i
      (by rw [length_modSixteenCaseSixRightList]; exact hi)) v hv

private lemma vertexSum_q4_zero {k : ℕ} (hk : 1 ≤ k)
    (hv : 0 < (modSixteenCaseSixRightList k).length + 1) :
    vertexLabelAt (modSixteenCaseSixRightList k) ⟨0, hv⟩ = 8 * (k : ℤ) := by
  have h0 : q4Label k 0 = 8 * (k : ℤ) := by
    simpa using q4Label_two_mul (k := k) (j := 0) (by omega)
  rw [vertexLabelAt_q4]; simp [show 0 < 8 * k - 1 by omega, h0]

private lemma vertexSum_q4_odd_low {k j : ℕ} (hj : j + 1 < 2 * k)
    (hv : 2 * j + 1 < (modSixteenCaseSixRightList k).length + 1) :
    vertexLabelAt (modSixteenCaseSixRightList k) ⟨2 * j + 1, hv⟩ =
      8 * (k : ℤ) - 2 - 2 * (j : ℤ) := by
  rw [vertexLabelAt_q4]
  simp only [show 0 < 2 * j + 1 by omega, show 2 * j + 1 < 8 * k - 1 by omega, ↓reduceIte,
    Nat.add_sub_cancel]
  rw [q4Label_two_mul hj, q4Label_two_mul_add_one hj]; omega

private lemma vertexSum_q4_even_low {k j : ℕ} (hj : j + 2 < 2 * k)
    (hv : 2 * j + 2 < (modSixteenCaseSixRightList k).length + 1) :
    vertexLabelAt (modSixteenCaseSixRightList k) ⟨2 * j + 2, hv⟩ =
      8 * (k : ℤ) - 3 - 2 * (j : ℤ) := by
  rw [vertexLabelAt_q4]
  simp only [show 0 < 2 * j + 2 by omega, show 2 * j + 2 < 8 * k - 1 by omega, ↓reduceIte]
  rw [show 2 * j + 2 - 1 = 2 * j + 1 by omega, show 2 * j + 2 = 2 * (j + 1) by omega,
    q4Label_two_mul_add_one (by omega), q4Label_two_mul (by omega)]
  push_cast; omega

private lemma vertexSum_q4_mid_left {k : ℕ} (hk : 1 ≤ k)
    (hv : 4 * k - 2 < (modSixteenCaseSixRightList k).length + 1) :
    vertexLabelAt (modSixteenCaseSixRightList k) ⟨4 * k - 2, hv⟩ = 4 * (k : ℤ) + 1 := by
  rw [vertexLabelAt_q4]
  simp only [show 0 < 4 * k - 2 by omega, show 4 * k - 2 < 8 * k - 1 by omega, ↓reduceIte,
    show 4 * k - 2 - 1 = 2 * (2 * k - 2) + 1 by omega]
  rw [q4Label_two_mul_add_one (by omega), q4Label_four_mul_sub_two hk]; omega

private lemma vertexSum_q4_mid_right {k : ℕ} (hk : 1 ≤ k)
    (hv : 4 * k - 1 < (modSixteenCaseSixRightList k).length + 1) :
    vertexLabelAt (modSixteenCaseSixRightList k) ⟨4 * k - 1, hv⟩ = 8 * (k : ℤ) + 1 := by
  rw [vertexLabelAt_q4]
  simp only [show 0 < 4 * k - 1 by omega, show 4 * k - 1 < 8 * k - 1 by omega, ↓reduceIte,
    show 4 * k - 1 - 1 = 4 * k - 2 by omega]
  rw [q4Label_four_mul_sub_two hk, q4Label_four_mul_sub_one hk]; omega

private lemma vertexSum_q4_four_mul {k : ℕ} (hk : 1 ≤ k)
    (hv : 4 * k < (modSixteenCaseSixRightList k).length + 1) :
    vertexLabelAt (modSixteenCaseSixRightList k) ⟨4 * k, hv⟩ = -4 * (k : ℤ) - 2 := by
  rw [vertexLabelAt_q4]
  simp only [show 0 < 4 * k by omega, show 4 * k < 8 * k - 1 by omega, ↓reduceIte]
  rw [q4Label_four_mul_sub_one hk]
  by_cases hk1 : k = 1
  · subst hk1
    have hR : q4Label 1 (4 * 1) = -8 * (1 : ℤ) := by simpa using q4Label_end0 (k := 1) le_rfl
    omega
  · have hR : q4Label k (4 * k) = -6 * (k : ℤ) - 2 := by
      simpa using q4Label_block0 (k := k) (j := 0) (by omega)
    omega

private lemma vertexSum_q4_block1 {k : ℕ} (j : ℕ) (hj : j + 1 < k)
    (hv : 4 * k + 4 * j + 1 < (modSixteenCaseSixRightList k).length + 1) :
    vertexLabelAt (modSixteenCaseSixRightList k) ⟨4 * k + 4 * j + 1, hv⟩ =
      -4 * (k : ℤ) - 5 - 4 * (j : ℤ) := by
  rw [vertexLabelAt_q4]
  simp only [show 0 < 4 * k + 4 * j + 1 by omega, show 4 * k + 4 * j + 1 < 8 * k - 1 by omega,
    ↓reduceIte, Nat.add_sub_cancel]
  rw [q4Label_block0 hj, q4Label_block1 hj]; omega

private lemma vertexSum_q4_block2 {k : ℕ} (j : ℕ) (hj : j + 1 < k)
    (hv : 4 * k + 4 * j + 2 < (modSixteenCaseSixRightList k).length + 1) :
    vertexLabelAt (modSixteenCaseSixRightList k) ⟨4 * k + 4 * j + 2, hv⟩ =
      -4 * (k : ℤ) - 4 - 4 * (j : ℤ) := by
  rw [vertexLabelAt_q4]
  simp only [show 0 < 4 * k + 4 * j + 2 by omega, show 4 * k + 4 * j + 2 < 8 * k - 1 by omega,
    ↓reduceIte, show 4 * k + 4 * j + 2 - 1 = 4 * k + 4 * j + 1 by omega]
  rw [q4Label_block1 hj, q4Label_block2 hj]; omega

private lemma vertexSum_q4_block3 {k : ℕ} (j : ℕ) (hj : j + 1 < k)
    (hv : 4 * k + 4 * j + 3 < (modSixteenCaseSixRightList k).length + 1) :
    vertexLabelAt (modSixteenCaseSixRightList k) ⟨4 * k + 4 * j + 3, hv⟩ =
      -4 * (k : ℤ) - 3 - 4 * (j : ℤ) := by
  rw [vertexLabelAt_q4]
  simp only [show 0 < 4 * k + 4 * j + 3 by omega, show 4 * k + 4 * j + 3 < 8 * k - 1 by omega,
    ↓reduceIte, show 4 * k + 4 * j + 3 - 1 = 4 * k + 4 * j + 2 by omega]
  rw [q4Label_block2 hj, q4Label_block3 hj]; omega

private lemma vertexSum_q4_block4 {k : ℕ} (j : ℕ) (hj : j + 1 < k)
    (hv : 4 * k + 4 * j + 4 < (modSixteenCaseSixRightList k).length + 1) :
    vertexLabelAt (modSixteenCaseSixRightList k) ⟨4 * k + 4 * j + 4, hv⟩ =
      -4 * (k : ℤ) - 6 - 4 * (j : ℤ) := by
  rw [vertexLabelAt_q4]
  simp only [show 0 < 4 * k + 4 * j + 4 by omega, show 4 * k + 4 * j + 4 < 8 * k - 1 by omega,
    ↓reduceIte, show 4 * k + 4 * j + 4 - 1 = 4 * k + 4 * j + 3 by omega]
  rw [q4Label_block3 hj]
  by_cases hj2 : j + 2 < k
  · have hR : q4Label k (4 * k + 4 * j + 4) = -6 * (k : ℤ) - 2 - 2 * ((j + 1 : ℕ) : ℤ) := by
      simpa [Nat.mul_add, Nat.add_assoc] using q4Label_block0 (k := k) (j := j + 1) hj2
    rw [hR]; push_cast; omega
  · have heq : 4 * k + 4 * j + 4 = 8 * k - 4 := by omega
    rw [heq, q4Label_end0 (by omega)]; omega

private lemma vertexSum_q4_end1 {k : ℕ} (hk : 1 ≤ k)
    (hv : 8 * k - 3 < (modSixteenCaseSixRightList k).length + 1) :
    vertexLabelAt (modSixteenCaseSixRightList k) ⟨8 * k - 3, hv⟩ = -8 * (k : ℤ) - 1 := by
  rw [vertexLabelAt_q4]
  simp only [show 0 < 8 * k - 3 by omega, show 8 * k - 3 < 8 * k - 1 by omega, ↓reduceIte,
    show 8 * k - 3 - 1 = 8 * k - 4 by omega]
  rw [q4Label_end0 hk, q4Label_end1 hk]; omega

private lemma vertexSum_q4_end2 {k : ℕ} (hk : 1 ≤ k)
    (hv : 8 * k - 2 < (modSixteenCaseSixRightList k).length + 1) :
    vertexLabelAt (modSixteenCaseSixRightList k) ⟨8 * k - 2, hv⟩ = -8 * (k : ℤ) := by
  rw [vertexLabelAt_q4]
  simp only [show 0 < 8 * k - 2 by omega, show 8 * k - 2 < 8 * k - 1 by omega, ↓reduceIte,
    show 8 * k - 2 - 1 = 8 * k - 3 by omega]
  rw [q4Label_end1 hk, q4Label_end2 hk]; omega

private lemma vertexSum_q4_last {k : ℕ} (hk : 1 ≤ k)
    (hv : 8 * k - 1 < (modSixteenCaseSixRightList k).length + 1) :
    vertexLabelAt (modSixteenCaseSixRightList k) ⟨8 * k - 1, hv⟩ = -8 * (k : ℤ) + 1 := by
  rw [vertexLabelAt_q4]
  simp only [show 0 < 8 * k - 1 by omega, lt_irrefl, ↓reduceIte, add_zero,
    show 8 * k - 1 - 1 = 8 * k - 2 by omega]
  exact q4Label_end2 hk

private lemma mem_modSixteenCaseSixLeftList_of_bounds {k : ℕ} {x : ℤ}
    (hx : (-6 * (k : ℤ) ≤ x ∧ x ≤ -4 * (k : ℤ) - 1) ∨
      (-4 * (k : ℤ) ≤ x ∧ x ≤ -2 * (k : ℤ) - 1) ∨
      x = 2 * (k : ℤ) - 1 ∨
      (2 * (k : ℤ) + 1 ≤ x ∧ x ≤ 4 * (k : ℤ)) ∨
      (4 * (k : ℤ) + 1 ≤ x ∧ x ≤ 6 * (k : ℤ))) :
    x ∈ modSixteenCaseSixLeftList k := by
  rw [mem_modSixteenCaseSixLeftList_iff]
  rcases hx with h1 | h2 | h3 | h4 | h5
  · obtain ⟨j, hj⟩ : ∃ j : ℕ, (j : ℤ) = -4 * (k : ℤ) - 1 - x :=
      ⟨(-4 * (k : ℤ) - 1 - x).toNat, Int.toNat_of_nonneg (by omega)⟩
    exact ⟨2 * j + 1, by omega, by rw [q3Label_two_mul_add_one (by omega)]; omega⟩
  · obtain ⟨j, hj⟩ : ∃ j : ℕ, (j : ℤ) = -2 * (k : ℤ) - 1 - x :=
      ⟨(-2 * (k : ℤ) - 1 - x).toNat, Int.toNat_of_nonneg (by omega)⟩
    exact ⟨4 * k + 1 + (2 * j + 1), by omega, by rw [q3Label_shift_two_mul_add_one]; omega⟩
  · exact ⟨4 * k, by omega, by rw [q3Label_four_mul]; omega⟩
  · obtain ⟨j, hj⟩ : ∃ j : ℕ, (j : ℤ) = 4 * (k : ℤ) - x :=
      ⟨(4 * (k : ℤ) - x).toNat, Int.toNat_of_nonneg (by omega)⟩
    exact ⟨2 * j, by omega, by rw [q3Label_two_mul (by omega)]; omega⟩
  · obtain ⟨j, hj⟩ : ∃ j : ℕ, (j : ℤ) = 6 * (k : ℤ) - x :=
      ⟨(6 * (k : ℤ) - x).toNat, Int.toNat_of_nonneg (by omega)⟩
    exact ⟨4 * k + 1 + 2 * j, by omega, by rw [q3Label_shift_two_mul (by omega)]; omega⟩

private lemma mem_modSixteenCaseSixRightList_of_bounds {k : ℕ} (hk : 1 ≤ k) {x : ℤ}
    (hx : (-8 * (k : ℤ) ≤ x ∧ x ≤ -6 * (k : ℤ) - 1) ∨
      (-2 * (k : ℤ) ≤ x ∧ x ≤ -1) ∨
      (1 ≤ x ∧ x ≤ 2 * (k : ℤ) - 2) ∨
      x = 2 * (k : ℤ) ∨
      (6 * (k : ℤ) + 1 ≤ x ∧ x ≤ 8 * (k : ℤ))) :
    x ∈ modSixteenCaseSixRightList k := by
  rw [mem_modSixteenCaseSixRightList_iff]
  rcases hx with h1 | h2 | h3 | h4 | h5
  · by_cases hx8 : x = -8 * (k : ℤ)
    · exact ⟨8 * k - 4, by omega, by rw [q4Label_end0 hk]; omega⟩
    · by_cases hx81 : x = -8 * (k : ℤ) + 1
      · exact ⟨8 * k - 2, by omega, by rw [q4Label_end2 hk]; omega⟩
      · by_cases hmod : x % 2 = 0
        · obtain ⟨j, hj⟩ : ∃ j : ℕ, 2 * (j : ℤ) = -6 * (k : ℤ) - 2 - x :=
            ⟨(-6 * (k : ℤ) - 2 - x).toNat / 2, by omega⟩
          exact ⟨4 * k + 4 * j, by omega, by rw [q4Label_block0 (by omega)]; omega⟩
        · obtain ⟨j, hj⟩ : ∃ j : ℕ, 2 * (j : ℤ) = -6 * (k : ℤ) - 1 - x :=
            ⟨(-6 * (k : ℤ) - 1 - x).toNat / 2, by omega⟩
          exact ⟨4 * k + 4 * j + 2, by omega, by rw [q4Label_block2 (by omega)]; omega⟩
  · by_cases hxm1 : x = -1
    · exact ⟨8 * k - 3, by omega, by rw [q4Label_end1 hk]; omega⟩
    · obtain ⟨j, hj⟩ : ∃ j : ℕ, (j : ℤ) = -2 - x :=
        ⟨(-2 - x).toNat, Int.toNat_of_nonneg (by omega)⟩
      exact ⟨2 * j + 1, by omega, by rw [q4Label_two_mul_add_one (by omega)]; omega⟩
  · by_cases hmod : x % 2 = 0
    · obtain ⟨j, hj⟩ : ∃ j : ℕ, 2 * (j : ℤ) = 2 * (k : ℤ) - 2 - x :=
        ⟨(2 * (k : ℤ) - 2 - x).toNat / 2, by omega⟩
      exact ⟨4 * k + 4 * j + 3, by omega, by rw [q4Label_block3 (by omega)]; omega⟩
    · obtain ⟨j, hj⟩ : ∃ j : ℕ, 2 * (j : ℤ) = 2 * (k : ℤ) - 3 - x :=
        ⟨(2 * (k : ℤ) - 3 - x).toNat / 2, by omega⟩
      exact ⟨4 * k + 4 * j + 1, by omega, by rw [q4Label_block1 (by omega)]; omega⟩
  · exact ⟨4 * k - 1, by omega, by rw [q4Label_four_mul_sub_one hk]; omega⟩
  · by_cases hx61 : x = 6 * (k : ℤ) + 1
    · exact ⟨4 * k - 2, by omega, by rw [q4Label_four_mul_sub_two hk]; omega⟩
    · obtain ⟨j, hj⟩ : ∃ j : ℕ, (j : ℤ) = 8 * (k : ℤ) - x :=
        ⟨(8 * (k : ℤ) - x).toNat, Int.toNat_of_nonneg (by omega)⟩
      exact ⟨2 * j, by omega, by rw [q4Label_two_mul (by omega)]; omega⟩

private lemma mem_vertexSumList_modSixteenCaseSixLeftList_of_bounds {k : ℕ} (hk : 1 ≤ k) {y : ℤ}
    (hy : (-4 * (k : ℤ) - 1 ≤ y ∧ y ≤ -1) ∨
      (1 ≤ y ∧ y ≤ 4 * (k : ℤ)) ∨
      y = 8 * (k : ℤ) - 1) :
    y ∈ vertexSumList (modSixteenCaseSixLeftList k) := by
  have hlen : (modSixteenCaseSixLeftList k).length + 1 = 8 * k + 2 := by
    rw [length_modSixteenCaseSixLeftList]
  rcases hy with h1 | h2 | h3
  · by_cases hym1 : y = -4 * (k : ℤ) - 1
    · exact mem_vertexSumList_of_label (4 * k) (by omega)
        (by rw [vertexSum_q3_mid_left hk]; omega)
    · by_cases hym0 : y = -4 * (k : ℤ)
      · exact mem_vertexSumList_of_label (8 * k + 1) (by omega)
          (by rw [vertexSum_q3_last hk]; omega)
      · by_cases hmod : y % 2 = 0
        · obtain ⟨j, hj⟩ : ∃ j : ℕ, 2 * (j : ℤ) = -2 - y :=
            ⟨(-2 - y).toNat / 2, by omega⟩
          exact mem_vertexSumList_of_label (2 * j + 2) (by omega)
            (by rw [vertexSum_q3_even_low (by omega)]; omega)
        · obtain ⟨j, hj⟩ : ∃ j : ℕ, 2 * (j : ℤ) = -1 - y :=
            ⟨(-1 - y).toNat / 2, by omega⟩
          exact mem_vertexSumList_of_label (2 * j + 1) (by omega)
            (by rw [vertexSum_q3_odd_low (by omega)]; omega)
  · by_cases hy4 : y = 4 * (k : ℤ)
    · exact mem_vertexSumList_of_label 0 (by omega) (by rw [vertexSum_q3_zero hk]; omega)
    · by_cases hmod : y % 2 = 0
      · obtain ⟨j, hj⟩ : ∃ j : ℕ, 2 * (j : ℤ) = 4 * (k : ℤ) - 2 - y :=
          ⟨(4 * (k : ℤ) - 2 - y).toNat / 2, by omega⟩
        exact mem_vertexSumList_of_label (4 * k + 3 + 2 * j) (by omega)
          (by rw [vertexSum_q3_even_high (by omega)]; omega)
      · obtain ⟨j, hj⟩ : ∃ j : ℕ, 2 * (j : ℤ) = 4 * (k : ℤ) - 1 - y :=
          ⟨(4 * (k : ℤ) - 1 - y).toNat / 2, by omega⟩
        exact mem_vertexSumList_of_label (4 * k + 2 + 2 * j) (by omega)
          (by rw [vertexSum_q3_odd_high (by omega)]; omega)
  · exact mem_vertexSumList_of_label (4 * k + 1) (by omega)
      (by rw [vertexSum_q3_mid_right hk]; omega)

private lemma mem_vertexSumList_modSixteenCaseSixRightList_of_bounds {k : ℕ} (hk : 1 ≤ k) {y : ℤ}
    (hy : (-8 * (k : ℤ) - 1 ≤ y ∧ y ≤ -4 * (k : ℤ) - 2) ∨
      (4 * (k : ℤ) + 1 ≤ y ∧ y ≤ 8 * (k : ℤ) - 2) ∨
      y = 8 * (k : ℤ) ∨
      y = 8 * (k : ℤ) + 1) :
    y ∈ vertexSumList (modSixteenCaseSixRightList k) := by
  have hlen : (modSixteenCaseSixRightList k).length + 1 = 8 * k := by
    rw [length_modSixteenCaseSixRightList]; omega
  rcases hy with h1 | h2 | h3 | h4
  · by_cases hym1 : y = -8 * (k : ℤ) - 1
    · exact mem_vertexSumList_of_label (8 * k - 3) (by omega)
        (by rw [vertexSum_q4_end1 hk]; omega)
    · by_cases hym0 : y = -8 * (k : ℤ)
      · exact mem_vertexSumList_of_label (8 * k - 2) (by omega)
          (by rw [vertexSum_q4_end2 hk]; omega)
      · by_cases hyp1 : y = -8 * (k : ℤ) + 1
        · exact mem_vertexSumList_of_label (8 * k - 1) (by omega)
            (by rw [vertexSum_q4_last hk]; omega)
        · by_cases hy42 : y = -4 * (k : ℤ) - 2
          · exact mem_vertexSumList_of_label (4 * k) (by omega)
              (by rw [vertexSum_q4_four_mul hk]; omega)
          · obtain ⟨d, hd⟩ : ∃ d : ℕ, (d : ℤ) = -4 * (k : ℤ) - 2 - y :=
              ⟨(-4 * (k : ℤ) - 2 - y).toNat, Int.toNat_of_nonneg (by omega)⟩
            obtain ⟨j, r, hr, rfl⟩ : ∃ j r, r < 4 ∧ d = 4 * j + r :=
              ⟨d / 4, d % 4, by omega, by omega⟩
            rcases (by omega : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 0) with rfl | rfl | rfl | rfl
            · exact mem_vertexSumList_of_label (4 * k + 4 * j + 3) (by omega)
                (by rw [vertexSum_q4_block3 j (by omega)]; omega)
            · exact mem_vertexSumList_of_label (4 * k + 4 * j + 2) (by omega)
                (by rw [vertexSum_q4_block2 j (by omega)]; omega)
            · exact mem_vertexSumList_of_label (4 * k + 4 * j + 1) (by omega)
                (by rw [vertexSum_q4_block1 j (by omega)]; omega)
            · exact mem_vertexSumList_of_label (4 * k + 4 * (j - 1) + 4) (by omega)
                (by rw [vertexSum_q4_block4 (j - 1) (by omega)]; omega)
  · by_cases hy41 : y = 4 * (k : ℤ) + 1
    · exact mem_vertexSumList_of_label (4 * k - 2) (by omega)
        (by rw [vertexSum_q4_mid_left hk]; omega)
    · by_cases hmod : y % 2 = 0
      · obtain ⟨j, hj⟩ : ∃ j : ℕ, 2 * (j : ℤ) = 8 * (k : ℤ) - 2 - y :=
          ⟨(8 * (k : ℤ) - 2 - y).toNat / 2, by omega⟩
        exact mem_vertexSumList_of_label (2 * j + 1) (by omega)
          (by rw [vertexSum_q4_odd_low (by omega)]; omega)
      · obtain ⟨j, hj⟩ : ∃ j : ℕ, 2 * (j : ℤ) = 8 * (k : ℤ) - 3 - y :=
          ⟨(8 * (k : ℤ) - 3 - y).toNat / 2, by omega⟩
        exact mem_vertexSumList_of_label (2 * j + 2) (by omega)
          (by rw [vertexSum_q4_even_low (by omega)]; omega)
  · exact mem_vertexSumList_of_label 0 (by omega) (by rw [vertexSum_q4_zero hk]; omega)
  · exact mem_vertexSumList_of_label (4 * k - 1) (by omega)
      (by rw [vertexSum_q4_mid_right hk]; omega)

private lemma vertexLabelAt_modSixteenCaseSixLeftList_mem {k : ℕ} (hk : 1 ≤ k)
    (v : Fin ((modSixteenCaseSixLeftList k).length + 1)) :
    vertexLabelAt (modSixteenCaseSixLeftList k) v ∈
      SimpleGraph.superEdgeGracefulTargetFinset (2 * (8 * k) + 2) := by
  rw [SimpleGraph.mem_superEdgeGracefulTargetFinset_iff]
  have hdiv : (2 * (8 * k) + 2) / 2 = 8 * k + 1 := by omega
  rw [hdiv]
  rcases v with ⟨v, hv⟩
  have hlen : (modSixteenCaseSixLeftList k).length + 1 = 8 * k + 2 := by
    rw [length_modSixteenCaseSixLeftList]
  have hval : ∃ y, vertexLabelAt (modSixteenCaseSixLeftList k) ⟨v, hv⟩ = y ∧
      -(8 * (k : ℤ) + 1) ≤ y ∧ y ≤ 8 * (k : ℤ) + 1 ∧ y ≠ 0 := by
    by_cases hv0 : v = 0
    · subst hv0; exact ⟨_, vertexSum_q3_zero hk hv, by omega, by omega, by omega⟩
    · by_cases hv1 : v < 4 * k
      · obtain ⟨j, rfl | rfl⟩ : ∃ j, v = 2 * j ∨ v = 2 * j + 1 := ⟨v / 2, by omega⟩
        · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
          exact ⟨_, vertexSum_q3_even_low (by omega) hv, by omega, by omega, by omega⟩
        · exact ⟨_, vertexSum_q3_odd_low (by omega) hv, by omega, by omega, by omega⟩
      · by_cases hv2 : v = 4 * k
        · subst hv2; exact ⟨_, vertexSum_q3_mid_left hk hv, by omega, by omega, by omega⟩
        · by_cases hv3 : v = 4 * k + 1
          · subst hv3; exact ⟨_, vertexSum_q3_mid_right hk hv, by omega, by omega, by omega⟩
          · by_cases hv4 : v < 8 * k + 1
            · obtain ⟨t, rfl⟩ : ∃ t, v = 4 * k + 2 + t := ⟨v - (4 * k + 2), by omega⟩
              obtain ⟨j, rfl | rfl⟩ : ∃ j, t = 2 * j ∨ t = 2 * j + 1 := ⟨t / 2, by omega⟩
              · exact ⟨_, vertexSum_q3_odd_high (by omega) (by omega), by omega, by omega, by omega⟩
              · exact ⟨_, (congrArg (vertexLabelAt (modSixteenCaseSixLeftList k))
                    (Fin.ext (by dsimp only; omega))).trans
                  (vertexSum_q3_even_high (j := j) (by omega) (by omega)),
                  by omega, by omega, by omega⟩
            · have hvlast : v = 8 * k + 1 := by omega
              subst hvlast; exact ⟨_, vertexSum_q3_last hk hv, by omega, by omega, by omega⟩
  obtain ⟨y, hy, hlo, hhi, hne⟩ := hval
  rw [hy]; push_cast; exact ⟨hlo, hhi, Or.inr hne⟩

private lemma vertexLabelAt_modSixteenCaseSixRightList_mem {k : ℕ} (hk : 1 ≤ k)
    (v : Fin ((modSixteenCaseSixRightList k).length + 1)) :
    vertexLabelAt (modSixteenCaseSixRightList k) v ∈
      SimpleGraph.superEdgeGracefulTargetFinset (2 * (8 * k) + 2) := by
  rw [SimpleGraph.mem_superEdgeGracefulTargetFinset_iff]
  have hdiv : (2 * (8 * k) + 2) / 2 = 8 * k + 1 := by omega
  rw [hdiv]
  rcases v with ⟨v, hv⟩
  have hlen : (modSixteenCaseSixRightList k).length + 1 = 8 * k := by
    rw [length_modSixteenCaseSixRightList]; omega
  have hval : ∃ y, vertexLabelAt (modSixteenCaseSixRightList k) ⟨v, hv⟩ = y ∧
      -(8 * (k : ℤ) + 1) ≤ y ∧ y ≤ 8 * (k : ℤ) + 1 ∧ y ≠ 0 := by
    by_cases hv0 : v = 0
    · subst hv0; exact ⟨_, vertexSum_q4_zero hk hv, by omega, by omega, by omega⟩
    · by_cases hv1 : v < 4 * k - 2
      · obtain ⟨j, rfl | rfl⟩ : ∃ j, v = 2 * j ∨ v = 2 * j + 1 := ⟨v / 2, by omega⟩
        · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
          exact ⟨_, vertexSum_q4_even_low (by omega) hv, by omega, by omega, by omega⟩
        · exact ⟨_, vertexSum_q4_odd_low (by omega) hv, by omega, by omega, by omega⟩
      · by_cases hv2 : v = 4 * k - 2
        · subst hv2; exact ⟨_, vertexSum_q4_mid_left hk hv, by omega, by omega, by omega⟩
        · by_cases hv3 : v = 4 * k - 1
          · subst hv3; exact ⟨_, vertexSum_q4_mid_right hk hv, by omega, by omega, by omega⟩
          · by_cases hv4 : v = 4 * k
            · subst hv4; exact ⟨_, vertexSum_q4_four_mul hk hv, by omega, by omega, by omega⟩
            · by_cases hv5 : v ≤ 8 * k - 4
              · obtain ⟨t, rfl⟩ : ∃ t, v = 4 * k + 1 + t := ⟨v - (4 * k + 1), by omega⟩
                obtain ⟨j, r, hr, rfl⟩ : ∃ j r, r < 4 ∧ t = 4 * j + r :=
                  ⟨t / 4, t % 4, by omega, by omega⟩
                rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3) with rfl | rfl | rfl | rfl
                · exact ⟨_, (congrArg (vertexLabelAt (modSixteenCaseSixRightList k))
                      (Fin.ext (by dsimp only; omega))).trans
                    (vertexSum_q4_block1 (k := k) j (by omega) (by omega)),
                    by omega, by omega, by omega⟩
                · exact ⟨_, (congrArg (vertexLabelAt (modSixteenCaseSixRightList k))
                      (Fin.ext (by dsimp only; omega))).trans
                    (vertexSum_q4_block2 (k := k) j (by omega) (by omega)),
                    by omega, by omega, by omega⟩
                · exact ⟨_, (congrArg (vertexLabelAt (modSixteenCaseSixRightList k))
                      (Fin.ext (by dsimp only; omega))).trans
                    (vertexSum_q4_block3 (k := k) j (by omega) (by omega)),
                    by omega, by omega, by omega⟩
                · exact ⟨_, (congrArg (vertexLabelAt (modSixteenCaseSixRightList k))
                      (Fin.ext (by dsimp only; omega))).trans
                    (vertexSum_q4_block4 (k := k) j (by omega) (by omega)),
                    by omega, by omega, by omega⟩
              · by_cases hv6 : v = 8 * k - 3
                · subst hv6; exact ⟨_, vertexSum_q4_end1 hk hv, by omega, by omega, by omega⟩
                · by_cases hv7 : v = 8 * k - 2
                  · subst hv7; exact ⟨_, vertexSum_q4_end2 hk hv, by omega, by omega, by omega⟩
                  · have hvlast : v = 8 * k - 1 := by omega
                    subst hvlast; exact ⟨_, vertexSum_q4_last hk hv, by omega, by omega, by omega⟩
  obtain ⟨y, hy, hlo, hhi, hne⟩ := hval
  rw [hy]; push_cast; exact ⟨hlo, hhi, Or.inr hne⟩

/-- **Case 6 of Theorem 1**: For every positive integer `k` (`1 ≤ k`), the path graph
`SimpleGraph.pathGraph (16 * k + 2)` is super edge-graceful, witnessed by joining `Q₃(k)` and
`Q₄(k)` across a `0`-labeled bridge edge. -/
theorem isSuperEdgeGraceful_pathGraph_sixteen_mul_add_two {k : ℕ} (hk : 1 ≤ k) :
    (SimpleGraph.pathGraph (16 * k + 2)).IsSuperEdgeGraceful := by
  have h16 : 16 * k + 2 = 2 * (8 * k) + 2 := by omega
  rw [h16]
  refine isSuperEdgeGraceful_of_bridge_lists
    (L₁ := modSixteenCaseSixLeftList k) (L₂ := modSixteenCaseSixRightList k) (M := 8 * k)
    (by simp only [length_modSixteenCaseSixLeftList, length_modSixteenCaseSixRightList]; omega)
    ?_ ?_ ?_ ?_
  · intro x hx
    rw [SimpleGraph.mem_superEdgeGracefulTargetFinset_iff]
    have hdiv : (2 * (8 * k) + 1) / 2 = 8 * k := by omega
    rw [hdiv]
    rw [List.mem_append, mem_modSixteenCaseSixLeftList_iff,
      mem_modSixteenCaseSixRightList_iff] at hx
    rcases hx with ⟨i, hi, rfl⟩ | ⟨i, _, rfl⟩
    · have hb := q3Label_bounds hk hi
      push_cast; exact ⟨by omega, by omega, Or.inl ⟨8 * k, rfl⟩⟩
    · have hb := q4Label_bounds hk i
      push_cast; exact ⟨by omega, by omega, Or.inl ⟨8 * k, rfl⟩⟩
  · intro x hx
    rw [SimpleGraph.mem_superEdgeGracefulTargetFinset_iff] at hx
    have hdiv : (2 * (8 * k) + 1) / 2 = 8 * k := by omega
    rw [hdiv] at hx
    rcases hx with ⟨hlo, hhi, _⟩
    push_cast at hlo hhi
    by_cases hx0 : x = 0
    · exact Or.inl hx0
    · by_cases hL :
          (-6 * (k : ℤ) ≤ x ∧ x ≤ -4 * (k : ℤ) - 1) ∨
          (-4 * (k : ℤ) ≤ x ∧ x ≤ -2 * (k : ℤ) - 1) ∨
          x = 2 * (k : ℤ) - 1 ∨
          (2 * (k : ℤ) + 1 ≤ x ∧ x ≤ 4 * (k : ℤ)) ∨
          (4 * (k : ℤ) + 1 ≤ x ∧ x ≤ 6 * (k : ℤ))
      · exact Or.inr (Or.inl (mem_modSixteenCaseSixLeftList_of_bounds hL))
      · refine Or.inr (Or.inr (mem_modSixteenCaseSixRightList_of_bounds hk ?_)); omega
  · intro y hy
    rw [List.mem_append, mem_vertexSumList_iff, mem_vertexSumList_iff] at hy
    rcases hy with ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩
    · exact vertexLabelAt_modSixteenCaseSixLeftList_mem hk ⟨v, hv⟩
    · exact vertexLabelAt_modSixteenCaseSixRightList_mem hk ⟨v, hv⟩
  · intro y hy
    rw [SimpleGraph.mem_superEdgeGracefulTargetFinset_iff] at hy
    have hdiv : (2 * (8 * k) + 2) / 2 = 8 * k + 1 := by omega
    have hnotodd : ¬Odd (2 * (8 * k) + 2) := by
      rw [Nat.not_odd_iff_even]; exact ⟨8 * k + 1, by omega⟩
    rw [hdiv] at hy
    simp only [hnotodd, false_or, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
      Nat.cast_one] at hy
    rcases hy with ⟨hlo, hhi, hne⟩
    by_cases hL :
        (-4 * (k : ℤ) - 1 ≤ y ∧ y ≤ -1) ∨
        (1 ≤ y ∧ y ≤ 4 * (k : ℤ)) ∨
        y = 8 * (k : ℤ) - 1
    · exact Or.inl (mem_vertexSumList_modSixteenCaseSixLeftList_of_bounds hk hL)
    · refine Or.inr (mem_vertexSumList_modSixteenCaseSixRightList_of_bounds hk ?_); omega

end CaseSix

end Papers.arxiv_0804_3640
