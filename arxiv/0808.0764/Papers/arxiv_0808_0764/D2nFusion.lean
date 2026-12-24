module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Scott Morrison, Emily Peters, Noah Snyder,
   "Skein theory for the D_{2n} planar algebras", arXiv:0808.0764 (v4),
   https://arxiv.org/abs/0808.0764. Original paper copyright (c) 2008 the authors, licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_0808_0764.D2nMult

/-!
# Section 4.1 (Part 4b): Full Fusion Table for $D_{2n}$ (Theorem 4.14)

This module proves **Theorem 4.14** from Section 4.1 (`sec:category`) of Morrison, Peters, and
Snyder, *Skein theory for the $D_{2n}$ planar algebras* (`arXiv:0808.0764v4`): the tensor product on
`Mat(C_{D_{2n}})` is commutative and obeys the full fusion table:

* `matIso_jw_tensor_jw_small`: `f^{(j)} ⊗ f^{(k)}` for `j + k < 2n - 2`,
* `matIso_jw_tensor_jw_large`: `f^{(j)} ⊗ f^{(k)}` for `j, k ≤ 2n - 2` and `2n - 2 ≤ j + k`
  (Eq. (3)), with `f^{(2n-2)} = jwObj n hn (2n - 2) ≅ P ⊕ Q` (`matIsoJwObjTop`),
* `matIso_P_tensor_jw_odd` and `matIso_Q_tensor_jw_odd`: `P ⊗ f^{(2k + 1)}` and
  `Q ⊗ f^{(2k + 1)}` (Eq. (4)),
* `matIso_P_tensor_jw_even` and `matIso_Q_tensor_jw_even`: `P ⊗ f^{(2k)}` and `Q ⊗ f^{(2k)}`
  (Eqs. (5) and (6)),
* `matIso_P_tensor_P`, `matIso_Q_tensor_Q`, `matIso_P_tensor_Q`, `matIso_Q_tensor_P` for even and
  odd `n` (with the sharp upper summation bounds `4l ≤ 2n - 4` and `4l + 2 ≤ 2n - 4` for the
  `P ⊗ Q` formulas; see `README.md` Formalization Notes),
* `matIso_tensor_comm`: commutativity `π₁ ⊗ π₂ ≅ π₂ ⊗ π₁` for all projections `π₁, π₂`.
-/

public section

namespace Papers.arxiv_0808_0764

open UnshadedPlanarAlgebra

/-! ### Part 1: Closed-Form Multiplicities for `f^{(j)} ⊗ f^{(k)}`, `P ⊗ f^{(k)}`, `Q ⊗ f^{(k)}` -/

/-- Closed-form multiplicity of `i` in `f^{(j)} ⊗ f^{(k)}`. -/
@[expose] def multJwJw (n j k : ℕ) : D2nLabel n → ℕ
  | .jw r =>
      (if (r.val + j + k) % 2 = 0 ∧ (if j ≤ k then k - j else j - k) ≤ r.val ∧ r.val ≤ j + k
        then 1 else 0) +
      (if (r.val + j + k) % 2 = 0 ∧ 4 * n - 4 ≤ j + k + r.val then 1 else 0)
  | .P => if 2 * n - 2 ≤ j + k ∧ (j + k) % 2 = 0 then 1 else 0
  | .Q => if 2 * n - 2 ≤ j + k ∧ (j + k) % 2 = 0 then 1 else 0

/-- Helper: step recurrence for the indicator `|j - k| ≤ r ≤ j + k` (when `r + j + k` is odd). -/
private lemma multJwJw_band_step (j k r : ℕ) (hk1 : 1 ≤ k) (hpar : (r + j + k) % 2 ≠ 0) :
    (if (if j ≤ k - 1 then k - 1 - j else j - (k - 1)) ≤ r ∧ r ≤ j + (k - 1) then 1 else 0) +
      (if (if j ≤ k + 1 then k + 1 - j else j - (k + 1)) ≤ r ∧ r ≤ j + (k + 1) then 1 else 0) =
    (if 0 < r ∧ (if j ≤ k then k - j else j - k) ≤ r - 1 ∧ r - 1 ≤ j + k then 1 else 0) +
      (if (if j ≤ k then k - j else j - k) ≤ r + 1 ∧ r + 1 ≤ j + k then 1 else 0) := by
  rcases lt_trichotomy j k with hlt | rfl | hgt
  · have h1 : j ≤ k - 1 := by omega
    have h2 : j ≤ k := by omega
    have h3 : j ≤ k + 1 := by omega
    simp only [h1, h2, h3, ↓reduceIte]
    split_ifs <;> omega
  · have h1 : ¬ (j ≤ j - 1) := by omega
    have h2 : j ≤ j := le_rfl
    have h3 : j ≤ j + 1 := by omega
    simp only [h1, h2, h3, ↓reduceIte]
    split_ifs <;> omega
  · have h1 : ¬ (j ≤ k - 1) := by omega
    have h2 : ¬ (j ≤ k) := by omega
    have h3 : ¬ (j ≤ k + 1) ∨ j = k + 1 := by omega
    rcases h3 with h3 | rfl
    · simp only [h1, h2, h3, ↓reduceIte]; split_ifs <;> omega
    · have h3' : k + 1 ≤ k + 1 := le_rfl
      simp only [h1, h2, h3', ↓reduceIte]; split_ifs <;> omega

/-- Fast `ℕ`-level step recurrence for `multJwJw` (splits parity and separates the two terms). -/
private lemma multJwJw_step_nat (n j k r : ℕ) (hn : 2 ≤ n) (hj : j < 2 * n - 2)
    (hk1 : 1 ≤ k) (hk2 : k + 1 < 2 * n - 2) (hr : r < 2 * n - 2) :
    multJwJw n j (k - 1) (.jw ⟨r, hr⟩) + multJwJw n j (k + 1) (.jw ⟨r, hr⟩) =
      ((d2nNeighbors n hn (.jw ⟨r, hr⟩)).map (multJwJw n j k)).sum := by
  by_cases hpar : (r + j + k) % 2 = 0
  · rcases r with _ | r'
    · simp only [d2nNeighbors, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        add_zero, multJwJw]
      have h1 : (0 + j + (k - 1)) % 2 ≠ 0 := by omega
      have h2 : (0 + j + (k + 1)) % 2 ≠ 0 := by omega
      have h3 : (1 + j + k) % 2 ≠ 0 := by omega
      simp only [h1, h2, h3, false_and, ↓reduceIte]
    · by_cases htop : r' + 1 = 2 * n - 3
      · simp only [d2nNeighbors, dite_eq_left htop, List.map_cons, List.map_nil, List.sum_cons,
          List.sum_nil, add_zero, multJwJw]
        have h1 : (r' + 1 + j + (k - 1)) % 2 ≠ 0 := by omega
        have h2 : (r' + 1 + j + (k + 1)) % 2 ≠ 0 := by omega
        have h3 : (r' + j + k) % 2 ≠ 0 := by omega
        have h4 : (j + k) % 2 ≠ 0 := by omega
        simp only [h1, h2, h3, h4, false_and, and_false, ↓reduceIte]
      · simp only [d2nNeighbors, dite_eq_right htop, List.map_cons, List.map_nil, List.sum_cons,
          List.sum_nil, add_zero, multJwJw]
        have h1 : (r' + 1 + j + (k - 1)) % 2 ≠ 0 := by omega
        have h2 : (r' + 1 + j + (k + 1)) % 2 ≠ 0 := by omega
        have h3 : (r' + j + k) % 2 ≠ 0 := by omega
        have h4 : (r' + 2 + j + k) % 2 ≠ 0 := by omega
        simp only [h1, h2, h3, h4, false_and, ↓reduceIte]
  · have hpar1 : (r + j + (k - 1)) % 2 = 0 := by omega
    have hpar2 : (r + j + (k + 1)) % 2 = 0 := by omega
    have hband := multJwJw_band_step j k r hk1 hpar
    rcases r with _ | r'
    · simp only [d2nNeighbors, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        add_zero, multJwJw]
      have hpar3 : (1 + j + k) % 2 = 0 := by omega
      simp only [hpar1, hpar2, hpar3, true_and]
      have hband0 : (if (if j ≤ k - 1 then k - 1 - j else j - (k - 1)) ≤ 0 ∧
            0 ≤ j + (k - 1) then 1 else 0) +
          (if (if j ≤ k + 1 then k + 1 - j else j - (k + 1)) ≤ 0 ∧
            0 ≤ j + (k + 1) then 1 else 0) =
          (if (if j ≤ k then k - j else j - k) ≤ 1 ∧ 1 ≤ j + k then 1 else 0) := by
        simpa using hband
      have htail : (if 4 * n - 4 ≤ j + (k - 1) then 1 else 0) +
          (if 4 * n - 4 ≤ j + (k + 1) then 1 else 0) =
          (if 4 * n - 4 ≤ j + k + 1 then 1 else 0) := by split_ifs <;> omega
      omega
    · by_cases htop : r' + 1 = 2 * n - 3
      · simp only [d2nNeighbors, dite_eq_left htop, List.map_cons, List.map_nil, List.sum_cons,
          List.sum_nil, add_zero, multJwJw]
        have hpar3 : (r' + j + k) % 2 = 0 := by omega
        have hpar4 : (j + k) % 2 = 0 := by omega
        simp only [hpar1, hpar2, hpar3, hpar4, true_and, and_true]
        have hband' : (if (if j ≤ k - 1 then k - 1 - j else j - (k - 1)) ≤ r' + 1 ∧
              r' + 1 ≤ j + (k - 1) then 1 else 0) +
            (if (if j ≤ k + 1 then k + 1 - j else j - (k + 1)) ≤ r' + 1 ∧
              r' + 1 ≤ j + (k + 1) then 1 else 0) =
            (if (if j ≤ k then k - j else j - k) ≤ r' ∧ r' ≤ j + k then 1 else 0) +
              (if 2 * n - 2 ≤ j + k then 1 else 0) := by
          have h1 := hband
          simp only [Nat.succ_pos, true_and, Nat.add_sub_cancel] at h1
          have htop1 : (if (if j ≤ k then k - j else j - k) ≤ r' + 1 + 1 ∧ r' + 1 + 1 ≤ j + k
              then 1 else 0) = (if 2 * n - 2 ≤ j + k then 1 else 0) := by
            split_ifs <;> omega
          omega
        have htail : (if 4 * n - 4 ≤ j + (k - 1) + (r' + 1) then 1 else 0) +
            (if 4 * n - 4 ≤ j + (k + 1) + (r' + 1) then 1 else 0) =
            (if 4 * n - 4 ≤ j + k + r' then 1 else 0) +
              (if 2 * n - 2 ≤ j + k then 1 else 0) := by split_ifs <;> omega
        omega
      · simp only [d2nNeighbors, dite_eq_right htop, List.map_cons, List.map_nil, List.sum_cons,
          List.sum_nil, add_zero, multJwJw]
        have hpar3 : (r' + j + k) % 2 = 0 := by omega
        have hpar4 : (r' + 2 + j + k) % 2 = 0 := by omega
        simp only [hpar1, hpar2, hpar3, hpar4, true_and]
        have hband' : (if (if j ≤ k - 1 then k - 1 - j else j - (k - 1)) ≤ r' + 1 ∧
              r' + 1 ≤ j + (k - 1) then 1 else 0) +
            (if (if j ≤ k + 1 then k + 1 - j else j - (k + 1)) ≤ r' + 1 ∧
              r' + 1 ≤ j + (k + 1) then 1 else 0) =
            (if (if j ≤ k then k - j else j - k) ≤ r' ∧ r' ≤ j + k then 1 else 0) +
              (if (if j ≤ k then k - j else j - k) ≤ r' + 2 ∧ r' + 2 ≤ j + k
                then 1 else 0) := by
          have h1 := hband
          simp only [Nat.succ_pos, true_and, Nat.add_sub_cancel] at h1
          exact h1
        have htail : (if 4 * n - 4 ≤ j + (k - 1) + (r' + 1) then 1 else 0) +
            (if 4 * n - 4 ≤ j + (k + 1) + (r' + 1) then 1 else 0) =
            (if 4 * n - 4 ≤ j + k + r' then 1 else 0) +
              (if 4 * n - 4 ≤ j + k + (r' + 2) then 1 else 0) := by split_ifs <;> omega
        omega

/-- Exact multiplicity formula for `f^{(j)} ⊗ f^{(k)}` (`j, k < 2n - 2`). -/
lemma d2nMult_jw_tensor_jw (n : ℕ) (hn : 2 ≤ n) (j k : Fin (2 * n - 2)) (i : D2nLabel n) :
    d2nMult n hn ((d2nObj n hn (.jw j)).tensor (d2nObj n hn (.jw k))) i =
      multJwJw n j.val k.val i := by
  refine d2nMult_tensor_jw_eq_of_rec n hn (d2nObj n hn (.jw j))
    (fun k' i' ↦ multJwJw n j.val k' i') ?_ ?_ ?_ k.val k.isLt i
  · intro i'
    rw [d2nMult_obj]
    have hj := j.isLt
    cases i' with
    | jw r =>
      have hr := r.isLt
      simp only [multJwJw, D2nLabel.jw.injEq, Fin.ext_iff]
      split_ifs <;> omega
    | P => simp only [multJwJw, reduceCtorEq, ↓reduceIte]; split_ifs <;> omega
    | Q => simp only [multJwJw, reduceCtorEq, ↓reduceIte]; split_ifs <;> omega
  · intro i'
    have hj := j.isLt
    cases i' with
    | jw r =>
      rcases r with ⟨_ | r', hr⟩
      · simp only [d2nNeighbors, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          add_zero, d2nMult_obj, multJwJw, D2nLabel.jw.injEq, Fin.ext_iff]
        split_ifs <;> omega
      · by_cases htop : r' + 1 = 2 * n - 3
        · simp only [d2nNeighbors, dite_eq_left htop, List.map_cons, List.map_nil, List.sum_cons,
            List.sum_nil, add_zero, d2nMult_obj, multJwJw, D2nLabel.jw.injEq, Fin.ext_iff,
            reduceCtorEq, ↓reduceIte]
          split_ifs <;> omega
        · simp only [d2nNeighbors, dite_eq_right htop, List.map_cons, List.map_nil, List.sum_cons,
            List.sum_nil, add_zero, d2nMult_obj, multJwJw, D2nLabel.jw.injEq, Fin.ext_iff]
          split_ifs <;> omega
    | P =>
      simp only [d2nNeighbors, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        d2nMult_obj, multJwJw, D2nLabel.jw.injEq, Fin.ext_iff]
      split_ifs <;> omega
    | Q =>
      simp only [d2nNeighbors, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        d2nMult_obj, multJwJw, D2nLabel.jw.injEq, Fin.ext_iff]
      split_ifs <;> omega
  · intro k' hk1 hk2 i'
    have hj := j.isLt
    cases i' with
    | jw r => exact multJwJw_step_nat n j.val k' r.val hn hj hk1 hk2 r.isLt
    | P =>
      simp only [d2nNeighbors, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        multJwJw]
      split_ifs <;> omega
    | Q =>
      simp only [d2nNeighbors, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        multJwJw]
      split_ifs <;> omega

/-- Closed-form multiplicity of `i` in `P ⊗ f^{(k)}` (`isP = true`) or `Q ⊗ f^{(k)}`
(`isP = false`). -/
@[expose] def multPQJw (n : ℕ) (isP : Bool) (k : ℕ) : D2nLabel n → ℕ
  | .jw r => if (r.val + k) % 2 = 0 ∧ 2 * n - 2 ≤ k + r.val then 1 else 0
  | .P => if k % 4 = (if isP then 0 else 2) then 1 else 0
  | .Q => if k % 4 = (if isP then 2 else 0) then 1 else 0

private lemma d2nMult_PQ_tensor_jw (n : ℕ) (hn : 2 ≤ n) (isP : Bool) (k : Fin (2 * n - 2))
    (i : D2nLabel n) :
    d2nMult n hn ((d2nObj n hn (if isP then .P else .Q)).tensor (d2nObj n hn (.jw k))) i =
      multPQJw n isP k.val i := by
  refine d2nMult_tensor_jw_eq_of_rec n hn (d2nObj n hn (if isP then .P else .Q))
    (fun k' i' ↦ multPQJw n isP k' i') ?_ ?_ ?_ k.val k.isLt i
  · intro i'
    rw [d2nMult_obj]
    cases isP <;> cases i' with
    | jw r =>
      have hr := r.isLt
      simp only [multPQJw, reduceCtorEq, ↓reduceIte]
      split_ifs <;> omega
    | P => simp [multPQJw]
    | Q => simp [multPQJw]
  · intro i'
    cases isP <;> cases i' with
    | jw r =>
      rcases r with ⟨_ | r', hr⟩
      · simp only [d2nNeighbors, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          add_zero, d2nMult_obj, multPQJw, reduceCtorEq, ↓reduceIte]
        split_ifs <;> omega
      · by_cases htop : r' + 1 = 2 * n - 3
        · simp only [d2nNeighbors, dite_eq_left htop, List.map_cons, List.map_nil, List.sum_cons,
            List.sum_nil, add_zero, d2nMult_obj, multPQJw, reduceCtorEq, ↓reduceIte]
          split_ifs <;> omega
        · simp only [d2nNeighbors, dite_eq_right htop, List.map_cons, List.map_nil, List.sum_cons,
            List.sum_nil, add_zero, d2nMult_obj, multPQJw, reduceCtorEq, ↓reduceIte]
          split_ifs <;> omega
    | P => simp [d2nNeighbors, d2nMult_obj, multPQJw]
    | Q => simp [d2nNeighbors, d2nMult_obj, multPQJw]
  · intro k' hk1 hk2 i'
    cases isP <;> cases i' with
    | jw r =>
      rcases r with ⟨_ | r', hr⟩
      · simp only [d2nNeighbors, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          add_zero, multPQJw]
        split_ifs <;> omega
      · by_cases htop : r' + 1 = 2 * n - 3
        · simp only [d2nNeighbors, dite_eq_left htop, List.map_cons, List.map_nil, List.sum_cons,
            List.sum_nil, add_zero, multPQJw]
          split_ifs <;> omega
        · simp only [d2nNeighbors, dite_eq_right htop, List.map_cons, List.map_nil, List.sum_cons,
            List.sum_nil, add_zero, multPQJw]
          split_ifs <;> omega
    | P =>
      simp only [d2nNeighbors, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        multPQJw]
      split_ifs <;> omega
    | Q =>
      simp only [d2nNeighbors, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        multPQJw]
      split_ifs <;> omega

lemma d2nMult_P_tensor_jw (n : ℕ) (hn : 2 ≤ n) (k : Fin (2 * n - 2)) (i : D2nLabel n) :
    d2nMult n hn ((d2nObj n hn .P).tensor (d2nObj n hn (.jw k))) i = multPQJw n true k.val i :=
  d2nMult_PQ_tensor_jw n hn true k i

lemma d2nMult_Q_tensor_jw (n : ℕ) (hn : 2 ≤ n) (k : Fin (2 * n - 2)) (i : D2nLabel n) :
    d2nMult n hn ((d2nObj n hn .Q).tensor (d2nObj n hn (.jw k))) i = multPQJw n false k.val i :=
  d2nMult_PQ_tensor_jw n hn false k i

/-! ### Part 2: Multiplicities for `P ⊗ P`, `Q ⊗ Q`, `P ⊗ Q`, `Q ⊗ P` -/

private lemma d2nMult_tensor_jw_zero_val (n : ℕ) (hn : 2 ≤ n) (a b : D2nLabel n) :
    d2nMult n hn ((d2nObj n hn a).tensor (d2nObj n hn b)) (.jw ⟨0, by omega⟩) =
      if b.dual n = a then 1 else 0 := by
  rw [d2nMult_frobenius, d2nObj_jw_zero, d2nMult_congr (matIsoTensorUnitLeft _), d2nMult_obj]

/-- Unified recurrence for `a ⊗ b` when `a, b ∈ {P, Q}`. -/
private lemma d2nMult_PQ_tensor_PQ_aux (n : ℕ) (hn : 2 ≤ n) (a b : D2nLabel n)
    (ha : a = .P ∨ a = .Q) (hb : b = .P ∨ b = .Q) :
    let f := d2nMult n hn ((d2nObj n hn a).tensor (d2nObj n hn b))
    (∀ r : Fin (2 * n - 2),
      f (.jw r) =
        if r.val % 2 = 1 then 0
        else if r.val % 4 = 0 then f (.jw ⟨0, by omega⟩)
        else 1 - f (.jw ⟨0, by omega⟩)) ∧
    f (.jw ⟨2 * n - 4, by omega⟩) + f .P + f .Q = 1 := by
  intro f
  have hXstep : ∀ i : D2nLabel n,
      ((d2nNeighbors n hn i).map f).sum =
        match i with
        | .jw r => if r.val % 2 = 1 then 1 else 0
        | .P => 0
        | .Q => 0 := by
    intro i
    have h1 : ((d2nNeighbors n hn i).map f).sum =
        d2nMult n hn (((d2nObj n hn a).tensor (d2nObj n hn b)).tensor
          (ProjObj.X (D2nPA n hn))) i := (d2nMult_tensor_X n hn _ i).symm
    rw [h1, d2nMult_tensor_assoc]
    have heb : Nonempty (MatIso [(d2nObj n hn b).tensor (ProjObj.X (D2nPA n hn))]
        [d2nObj n hn (.jw ⟨2 * n - 3, by omega⟩)]) := by
      rcases hb with rfl | rfl
      · exact ⟨matIsoPTensorX n hn⟩
      · exact ⟨matIsoQTensorX n hn⟩
    rcases heb with ⟨eb⟩
    have hsum := d2nMult_tensor_right_sum (d2nObj n hn a)
      ((d2nObj n hn b).tensor (ProjObj.X (D2nPA n hn)))
      (l := [.jw ⟨2 * n - 3, by omega⟩]) eb i
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hsum
    rw [hsum]
    rcases ha with rfl | rfl
    · rw [d2nMult_P_tensor_jw]
      cases i with
      | jw r => simp only [multPQJw]; have hr := r.isLt; split_ifs <;> omega
      | P => simp only [multPQJw, ite_true]; rw [ite_eq_right (by omega)]
      | Q => simp only [multPQJw, ite_true]; rw [ite_eq_right (by omega)]
    · rw [d2nMult_Q_tensor_jw]
      cases i with
      | jw r => simp only [multPQJw]; have hr := r.isLt; split_ifs <;> omega
      | P => simp only [multPQJw, Bool.false_eq_true, ↓reduceIte]; rw [ite_eq_right (by omega)]
      | Q => simp only [multPQJw, Bool.false_eq_true, ↓reduceIte]; rw [ite_eq_right (by omega)]
  have hf0_le : f (.jw ⟨0, by omega⟩) ≤ 1 := by
    change d2nMult n hn _ _ ≤ 1 -- `f` is `d2nMult` of the tensor product
    rw [d2nMult_tensor_jw_zero_val]
    split_ifs <;> omega
  have hf1 : f (.jw ⟨1, by omega⟩) = 0 := by
    have h := hXstep (.jw ⟨0, by omega⟩)
    simp only [d2nNeighbors, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero] at h
    exact h
  have hrec : ∀ (m : ℕ) (hm : m + 2 < 2 * n - 2),
      f (.jw ⟨m, by omega⟩) + f (.jw ⟨m + 2, hm⟩) = if (m + 1) % 2 = 1 then 1 else 0 := by
    intro m hm
    have h := hXstep (.jw ⟨m + 1, by omega⟩)
    have hne : m + 1 ≠ 2 * n - 3 := by omega
    simp only [d2nNeighbors, dite_eq_right hne, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero] at h
    exact h
  have htop : f (.jw ⟨2 * n - 4, by omega⟩) + f .P + f .Q = 1 := by
    have h := hXstep (.jw ⟨2 * n - 3, by omega⟩)
    have h23 : 2 * n - 3 = (2 * n - 4) + 1 := by omega
    have h23' : (⟨2 * n - 3, by omega⟩ : Fin (2 * n - 2)) = ⟨(2 * n - 4) + 1, by omega⟩ :=
      Fin.ext h23
    rw [h23'] at h
    simp only [d2nNeighbors, dite_eq_left h23.symm, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero] at h
    have hodd : ((2 * n - 4) + 1) % 2 = 1 := by omega
    rw [ite_eq_left hodd] at h
    omega
  refine ⟨?_, htop⟩
  intro ⟨r, hr⟩
  induction r using Nat.strongRecOn with
  | ind r ih =>
    match r with
    | 0 => simp
    | 1 => exact hf1
    | m + 2 =>
      have h1 := ih m (by omega) (by omega)
      have h2 := hrec m hr
      dsimp only at h1 h2 ⊢
      split_ifs at h1 h2 ⊢ <;> omega

lemma d2nMult_P_tensor_Q (n : ℕ) (hn : 2 ≤ n) (i : D2nLabel n) :
    d2nMult n hn ((d2nObj n hn .P).tensor (d2nObj n hn .Q)) i =
      match i with
      | .jw r => if Even n then (if r.val % 4 = 0 then 1 else 0)
                 else (if r.val % 4 = 2 then 1 else 0)
      | .P => 0
      | .Q => 0 := by
  rcases d2nMult_PQ_tensor_PQ_aux n hn .P .Q (Or.inl rfl) (Or.inr rfl) with ⟨hjw, htop⟩
  have hm0 : d2nMult n hn ((d2nObj n hn .P).tensor (d2nObj n hn .Q)) (.jw ⟨0, by omega⟩) =
      if Even n then 1 else 0 := by
    rw [d2nMult_tensor_jw_zero_val]
    simp only [D2nLabel.dual]
    by_cases hodd : Odd n
    · have hne : ¬ Even n := Nat.not_even_iff_odd.mpr hodd
      simp only [hodd, hne, ↓reduceIte, reduceCtorEq]
    · have hev : Even n := Nat.even_or_odd n |>.resolve_right hodd
      simp only [hodd, hev, ↓reduceIte]
  have htop_jw := hjw ⟨2 * n - 4, by omega⟩
  rw [hm0] at hjw htop_jw
  have hPQ0 : d2nMult n hn ((d2nObj n hn .P).tensor (d2nObj n hn .Q)) .P = 0 ∧
      d2nMult n hn ((d2nObj n hn .P).tensor (d2nObj n hn .Q)) .Q = 0 := by
    by_cases hev : Even n
    · rcases hev with ⟨m, rfl⟩
      have h4 : (2 * (m + m) - 4) % 4 = 0 := by omega
      have h2 : (2 * (m + m) - 4) % 2 ≠ 1 := by omega
      dsimp only at htop_jw
      simp only [Even.add_self, ↓reduceIte, h4, h2] at htop_jw; omega
    · have hodd : Odd n := Nat.not_even_iff_odd.mp hev
      rcases hodd with ⟨m, rfl⟩
      have h4 : (2 * (2 * m + 1) - 4) % 4 = 2 := by omega
      have h2 : (2 * (2 * m + 1) - 4) % 2 ≠ 1 := by omega
      dsimp only at htop_jw
      simp only [hev, h4, h2, ↓reduceIte, OfNat.ofNat_ne_zero, Nat.sub_zero] at htop_jw; omega
  cases i with
  | jw r =>
    rw [hjw r]
    by_cases hev : Even n <;> simp only [hev, ↓reduceIte] <;> split_ifs <;> omega
  | P => exact hPQ0.left
  | Q => exact hPQ0.right

lemma d2nMult_Q_tensor_P (n : ℕ) (hn : 2 ≤ n) (i : D2nLabel n) :
    d2nMult n hn ((d2nObj n hn .Q).tensor (d2nObj n hn .P)) i =
      d2nMult n hn ((d2nObj n hn .P).tensor (d2nObj n hn .Q)) i := by
  by_cases hodd : Odd n
  · rw [d2nMult_tensor_dual, d2nObj_dual, d2nObj_dual]
    simp only [D2nLabel.dual, hodd, ↓reduceIte, d2nMult_P_tensor_Q]
    cases i with
    | jw _ => rfl
    | P => simp
    | Q => simp
  · have hev : Even n := Nat.even_or_odd n |>.resolve_right hodd
    rcases d2nMult_PQ_tensor_PQ_aux n hn .Q .P (Or.inr rfl) (Or.inl rfl) with ⟨hjw, htop⟩
    have hm0 : d2nMult n hn ((d2nObj n hn .Q).tensor (d2nObj n hn .P)) (.jw ⟨0, by omega⟩) = 1 := by
      rw [d2nMult_tensor_jw_zero_val]
      simp [D2nLabel.dual, hodd]
    have htop_jw := hjw ⟨2 * n - 4, by omega⟩
    rw [hm0] at hjw htop_jw
    rcases hev with ⟨m, rfl⟩
    have h4 : (2 * (m + m) - 4) % 4 = 0 := by omega
    have h2 : (2 * (m + m) - 4) % 2 ≠ 1 := by omega
    dsimp only at htop_jw
    simp only [h4, h2, ↓reduceIte] at htop_jw
    cases i with
    | jw r =>
      rw [hjw r, d2nMult_P_tensor_Q]
      simp only [Even.add_self, ↓reduceIte]; split_ifs <;> omega
    | P => simp only [d2nMult_P_tensor_Q]; omega
    | Q => simp only [d2nMult_P_tensor_Q]; omega

lemma d2nMult_P_tensor_P (n : ℕ) (hn : 2 ≤ n) (i : D2nLabel n) :
    d2nMult n hn ((d2nObj n hn .P).tensor (d2nObj n hn .P)) i =
      match i with
      | .jw r => if Even n then (if r.val % 4 = 2 then 1 else 0)
                 else (if r.val % 4 = 0 then 1 else 0)
      | .P => if Even n then 0 else 1
      | .Q => if Even n then 1 else 0 := by
  rcases d2nMult_PQ_tensor_PQ_aux n hn .P .P (Or.inl rfl) (Or.inl rfl) with ⟨hjw, htop⟩
  have hm0 : d2nMult n hn ((d2nObj n hn .P).tensor (d2nObj n hn .P)) (.jw ⟨0, by omega⟩) =
      if Even n then 0 else 1 := by
    rw [d2nMult_tensor_jw_zero_val]
    simp only [D2nLabel.dual]
    by_cases hodd : Odd n
    · have hne : ¬ Even n := Nat.not_even_iff_odd.mpr hodd
      simp only [hodd, hne, ↓reduceIte]
    · have hev : Even n := Nat.even_or_odd n |>.resolve_right hodd
      simp only [hodd, hev, ↓reduceIte, reduceCtorEq]
  have htop_jw := hjw ⟨2 * n - 4, by omega⟩
  rw [hm0] at hjw htop_jw
  have hsumPQ : d2nMult n hn ((d2nObj n hn .P).tensor (d2nObj n hn .P)) .P +
      d2nMult n hn ((d2nObj n hn .P).tensor (d2nObj n hn .P)) .Q = 1 := by
    by_cases hev : Even n
    · rcases hev with ⟨m, rfl⟩
      have h4 : (2 * (m + m) - 4) % 4 = 0 := by omega
      have h2 : (2 * (m + m) - 4) % 2 ≠ 1 := by omega
      dsimp only at htop_jw
      simp only [Even.add_self, ↓reduceIte, h4, h2] at htop_jw; omega
    · have hodd : Odd n := Nat.not_even_iff_odd.mp hev
      rcases hodd with ⟨m, rfl⟩
      have h4 : (2 * (2 * m + 1) - 4) % 4 = 2 := by omega
      have h2 : (2 * (2 * m + 1) - 4) % 2 ≠ 1 := by omega
      dsimp only at htop_jw
      simp only [hev, h4, h2, ↓reduceIte, OfNat.ofNat_ne_zero, Nat.sub_self] at htop_jw; omega
  cases i with
  | jw r =>
    rw [hjw r]
    by_cases hev : Even n <;> simp only [hev, ↓reduceIte] <;> split_ifs <;> omega
  | P =>
    by_cases hev : Even n
    · simp only [hev, ↓reduceIte]
      have hf := d2nMult_frobenius n hn .P .P .P
      simp only [D2nLabel.dual, Nat.not_odd_iff_even.mpr hev, ↓reduceIte] at hf
      rw [hf, d2nMult_P_tensor_Q]
    · simp only [hev, ↓reduceIte]
      have hf := d2nMult_frobenius n hn .P .P .Q
      simp only [D2nLabel.dual, Nat.not_even_iff_odd.mp hev, ↓reduceIte] at hf
      simp only [d2nMult_Q_tensor_P, d2nMult_P_tensor_Q] at hf; omega
  | Q =>
    by_cases hev : Even n
    · simp only [hev, ↓reduceIte]
      have hf := d2nMult_frobenius n hn .P .P .P
      simp only [D2nLabel.dual, Nat.not_odd_iff_even.mpr hev, ↓reduceIte] at hf
      simp only [d2nMult_P_tensor_Q] at hf; omega
    · simp only [hev, ↓reduceIte]
      have hf := d2nMult_frobenius n hn .P .P .Q
      simp only [D2nLabel.dual, Nat.not_even_iff_odd.mp hev, ↓reduceIte] at hf
      rw [hf, d2nMult_Q_tensor_P, d2nMult_P_tensor_Q]

lemma d2nMult_Q_tensor_Q (n : ℕ) (hn : 2 ≤ n) (i : D2nLabel n) :
    d2nMult n hn ((d2nObj n hn .Q).tensor (d2nObj n hn .Q)) i =
      match i with
      | .jw r => if Even n then (if r.val % 4 = 2 then 1 else 0)
                 else (if r.val % 4 = 0 then 1 else 0)
      | .P => if Even n then 1 else 0
      | .Q => if Even n then 0 else 1 := by
  by_cases hev : Even n
  · rw [d2nMult_tensor_dual, d2nObj_dual]
    have hno : ¬ Odd n := Nat.not_odd_iff_even.mpr hev
    simp only [D2nLabel.dual, hno, ↓reduceIte, d2nMult_P_tensor_P]
    cases i with
    | jw _ => rfl
    | P => simp [hev]
    | Q => simp [hev]
  · rcases d2nMult_PQ_tensor_PQ_aux n hn .Q .Q (Or.inr rfl) (Or.inr rfl) with ⟨hjw, htop⟩
    have hodd : Odd n := Nat.not_even_iff_odd.mp hev
    have hm0 : d2nMult n hn ((d2nObj n hn .Q).tensor (d2nObj n hn .Q)) (.jw ⟨0, by omega⟩) = 1 := by
      rw [d2nMult_tensor_jw_zero_val]; simp [D2nLabel.dual, hodd]
    have htop_jw := hjw ⟨2 * n - 4, by omega⟩
    rw [hm0] at hjw htop_jw
    rcases hodd with ⟨m, rfl⟩
    have h4 : (2 * (2 * m + 1) - 4) % 4 ≠ 0 := by omega
    have h2 : (2 * (2 * m + 1) - 4) % 2 ≠ 1 := by omega
    dsimp only at htop_jw
    rw [ite_eq_right h2, ite_eq_right h4] at htop_jw
    have hQP : d2nMult (2 * m + 1) hn ((d2nObj (2 * m + 1) hn .Q).tensor
        (d2nObj (2 * m + 1) hn .Q)) .P = 0 := by
      have hf := d2nMult_frobenius (2 * m + 1) hn .Q .Q .P
      have ho : Odd (2 * m + 1) := ⟨m, rfl⟩
      simp only [D2nLabel.dual, ho, ↓reduceIte] at hf
      rw [hf, d2nMult_P_tensor_Q]
    cases i with
    | jw r => rw [hjw r]; simp only [hev, ↓reduceIte]; split_ifs <;> omega
    | P => simp only [hev, ↓reduceIte]; exact hQP
    | Q => simp only [hev, ↓reduceIte]; omega

/-! ### Part 3: Commutativity and Theorem 4.14 Fusion Isomorphisms -/

/-- Symmetry of tensor product multiplicities on minimal projections. -/
lemma d2nMult_obj_tensor_comm (n : ℕ) (hn : 2 ≤ n) (a b i : D2nLabel n) :
    d2nMult n hn ((d2nObj n hn a).tensor (d2nObj n hn b)) i =
      d2nMult n hn ((d2nObj n hn b).tensor (d2nObj n hn a)) i := by
  have hPjw : ∀ k : Fin (2 * n - 2),
      d2nMult n hn ((d2nObj n hn (.jw k)).tensor (d2nObj n hn .P)) i =
        d2nMult n hn ((d2nObj n hn .P).tensor (d2nObj n hn (.jw k))) i := fun k ↦ by
    rw [d2nMult_tensor_dual, d2nObj_dual, d2nObj_dual, d2nMult_P_tensor_jw]
    by_cases hodd : Odd n
    · simp only [D2nLabel.dual, hodd, ↓reduceIte, d2nMult_P_tensor_jw]
      cases i with
      | jw _ => rfl
      | P => simp
      | Q => simp
    · simp only [D2nLabel.dual, hodd, ↓reduceIte, d2nMult_Q_tensor_jw]
      cases i with
      | jw _ => rfl
      | P => simp [multPQJw]
      | Q => simp [multPQJw]
  have hQjw : ∀ k : Fin (2 * n - 2),
      d2nMult n hn ((d2nObj n hn (.jw k)).tensor (d2nObj n hn .Q)) i =
        d2nMult n hn ((d2nObj n hn .Q).tensor (d2nObj n hn (.jw k))) i := fun k ↦ by
    rw [d2nMult_tensor_dual, d2nObj_dual, d2nObj_dual, d2nMult_Q_tensor_jw]
    by_cases hodd : Odd n
    · simp only [D2nLabel.dual, hodd, ↓reduceIte, d2nMult_Q_tensor_jw]
      cases i with
      | jw _ => rfl
      | P => simp
      | Q => simp
    · simp only [D2nLabel.dual, hodd, ↓reduceIte, d2nMult_P_tensor_jw]
      cases i with
      | jw _ => rfl
      | P => simp [multPQJw]
      | Q => simp [multPQJw]
  cases a with
  | jw j =>
    cases b with
    | jw k =>
      rw [d2nMult_jw_tensor_jw, d2nMult_jw_tensor_jw]
      cases i <;> simp only [multJwJw] <;> split_ifs <;> omega
    | P => exact hPjw j
    | Q => exact hQjw j
  | P =>
    cases b with
    | jw k => exact (hPjw k).symm
    | P => rfl
    | Q => exact (d2nMult_Q_tensor_P n hn i).symm
  | Q =>
    cases b with
    | jw k => exact (hQjw k).symm
    | P => exact d2nMult_Q_tensor_P n hn i
    | Q => rfl

/-- **Theorem 4.14 (commutativity)**: The tensor product on `Mat(C_{D_{2n}})` is commutative:
`[π₁ ⊗ π₂] ≅ [π₂ ⊗ π₁]` for all projections `π₁, π₂`. -/
theorem matIso_tensor_comm (n : ℕ) (hn : 2 ≤ n) (π₁ π₂ : ProjObj (D2nPA n hn)) :
    Nonempty (MatIso [π₁.tensor π₂] [π₂.tensor π₁]) := by
  rw [matIso_proj_iff_d2nMult_eq]
  intro i
  rcases (d2nPA_isSemisimple n hn).proj_decomposes π₁ with ⟨l₁, ⟨e₁⟩⟩
  rcases (d2nPA_isSemisimple n hn).proj_decomposes π₂ with ⟨l₂, ⟨e₂⟩⟩
  rw [d2nMult_tensor_left_sum π₁ π₂ e₁ i, d2nMult_tensor_right_sum π₂ π₁ e₁ i]
  congr 1
  apply List.map_congr_left
  intro a _
  rw [d2nMult_tensor_right_sum (d2nObj n hn a) π₂ e₂ i,
    d2nMult_tensor_left_sum π₂ (d2nObj n hn a) e₂ i]
  congr 1
  apply List.map_congr_left
  intro b _
  exact d2nMult_obj_tensor_comm n hn a b i

/-! #### Explicit summand lists and Theorem 4.14 statements -/

private lemma count_map_finRange_inj {α : Type*} [DecidableEq α] (m : ℕ) (f : Fin m → α)
    (hinj : Function.Injective f) (x : α) :
    ((List.finRange m).map f).count x = if ∃ a : Fin m, f a = x then 1 else 0 := by
  have hnodup : ((List.finRange m).map f).Nodup := (List.nodup_finRange m).map hinj
  by_cases hmem : x ∈ (List.finRange m).map f
  · have hex : ∃ a : Fin m, f a = x := by
      rcases List.mem_map.mp hmem with ⟨a, _, rfl⟩; exact ⟨a, rfl⟩
    rw [List.count_eq_one_of_mem hnodup hmem, ite_eq_left hex]
  · have hnex : ¬ ∃ a : Fin m, f a = x := by
      rintro ⟨a, rfl⟩; exact hmem (List.mem_map.mpr ⟨a, List.mem_finRange a, rfl⟩)
    rw [List.count_eq_zero.mpr hmem, ite_eq_right hnex]

private lemma count_jw_filter_finRange (n : ℕ) (p : Fin (2 * n - 2) → Prop) [DecidablePred p]
    (r : Fin (2 * n - 2)) :
    (((List.finRange (2 * n - 2)).filter p).map D2nLabel.jw).count (.jw r) =
      if p r then 1 else 0 := by
  rw [List.count_map_of_injective _ _ (fun _ _ h ↦ by cases h; rfl)]
  split_ifs with h
  · rw [List.count_filter (by simpa using h), List.count_eq_one_of_mem (List.nodup_finRange _)
      (List.mem_finRange r)]
  · exact List.count_eq_zero.mpr fun hm ↦ h (by simpa using (List.mem_filter.mp hm).right)

private lemma count_PQ_filter_finRange (n : ℕ) (p : Fin (2 * n - 2) → Prop) [DecidablePred p]
    (x : D2nLabel n) (hx : ∀ r, x ≠ .jw r) :
    (((List.finRange (2 * n - 2)).filter p).map D2nLabel.jw).count x = 0 :=
  List.count_eq_zero.mpr fun hm ↦ by
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp hm
    exact hx r rfl

/-- Summand list for `f^{(j)} ⊗ f^{(k)}` when `j + k < 2n - 2`: the labels `f^{(r)}` with
`r ≡ j + k (mod 2)` and `|j - k| ≤ r ≤ j + k`, that is `⊕_{t = 0}^{min j k} f^{(|j - k| + 2t)}`. -/
def jwJwSmallList (n j k : ℕ) : List (D2nLabel n) :=
  ((List.finRange (2 * n - 2)).filter fun r ↦
    (r.val + j + k) % 2 = 0 ∧ (if j ≤ k then k - j else j - k) ≤ r.val ∧ r.val ≤ j + k).map .jw

/-- **Theorem 4.14 (Eq. for `j + k < 2n - 2`)**:
`f^{(j)} ⊗ f^{(k)} ≅ ⊕_{l = |j - k|/2}^{(j + k)/2} f^{(2l)}`. -/
theorem matIso_jw_tensor_jw_small (n : ℕ) (hn : 2 ≤ n) (j k : Fin (2 * n - 2))
    (hjk : j.val + k.val < 2 * n - 2) :
    Nonempty (MatIso [(d2nObj n hn (.jw j)).tensor (d2nObj n hn (.jw k))]
      ((jwJwSmallList n j k).map (d2nObj n hn))) := by
  rw [matIso_iff_d2nMult_eq]
  intro i
  rw [d2nMult_jw_tensor_jw]
  cases i with
  | jw r =>
    have hr := r.isLt
    rw [jwJwSmallList, count_jw_filter_finRange]
    simp only [multJwJw]
    split_ifs <;> omega
  | P =>
    rw [jwJwSmallList, count_PQ_filter_finRange _ _ _ (fun _ h ↦ by cases h)]
    simp only [multJwJw]
    split_ifs <;> omega
  | Q =>
    rw [jwJwSmallList, count_PQ_filter_finRange _ _ _ (fun _ h ↦ by cases h)]
    simp only [multJwJw]
    split_ifs <;> omega

/-- Summand list for `f^{(j)} ⊗ f^{(k)}` when `2n - 2 ≤ j + k ≤ 4n - 4` (Eq. (3)). With
`s = j + k` and `d = |j - k|`, it lists once each `f^{(r)}` with `r ≡ s (mod 2)` and
`d ≤ r ≤ 4n - 6 - s`, twice each `f^{(r)}` with `r ≡ s (mod 2)` and `4n - 4 - s ≤ r ≤ 2n - 3`,
and `P, Q` when `s` is even. -/
def jwJwLargeList (n j k : ℕ) : List (D2nLabel n) :=
  let d := if j ≤ k then k - j else j - k
  let s := j + k
  let block1 := (List.finRange (2 * n - 2)).filter fun r ↦
    (r.val + s) % 2 = 0 ∧ d ≤ r.val ∧ r.val + s ≤ 4 * n - 6
  let block2 := (List.finRange (2 * n - 2)).filter fun r ↦
    (r.val + s) % 2 = 0 ∧ 4 * n - 4 ≤ r.val + s
  block1.map .jw ++ block2.map .jw ++ block2.map .jw ++ (if s % 2 = 0 then [.P, .Q] else [])

/-- The Jones-Wenzl projection `f^{(j)}` as an object of `C_P`, for `j ≤ 4n - 3`. For
`j < 2n - 2` it is the minimal projection `d2nObj (.jw j)` (`jwObj_eq_d2nObj`); `f^{(2n-2)}`
splits as `P ⊕ Q` (`matIsoJwObjTop`). -/
noncomputable def jwObj (n : ℕ) (hn : 2 ≤ n) (j : ℕ) (hj : j ≤ 4 * n - 3) :
    ProjObj (D2nPA n hn) :=
  ⟨j, (D2nPA n hn).jwPA n j, (D2nPA n hn).jwPA_idem (d2nPA_delta n hn) hj⟩

lemma jwObj_eq_d2nObj (n : ℕ) (hn : 2 ≤ n) (j : Fin (2 * n - 2)) (hj : j.val ≤ 4 * n - 3) :
    jwObj n hn j.val hj = d2nObj n hn (.jw j) := by rfl

/-- `f^{(2n-2)} ≅ P ⊕ Q` in `Mat(C_{D_{2n}})`. -/
noncomputable def matIsoJwObjTop (n : ℕ) (hn : 2 ≤ n) :
    MatIso [jwObj n hn (2 * n - 2) (by omega)] ([.P, .Q].map (d2nObj n hn)) := by
  have h : ProjObj.addOrth (projP n hn) (projQ n hn) (projP_idem n hn) (projQ_idem n hn)
      (projP_comp_projQ n hn) (projQ_comp_projP n hn) = jwObj n hn (2 * n - 2) (by omega) := by
    simp only [ProjObj.addOrth, jwObj, ProjObj.mk.injEq, heq_eq_eq, true_and]
    exact projP_add_projQ n hn
  exact h ▸ (matIsoAddOrth (projP n hn) (projQ n hn) (projP_idem n hn) (projQ_idem n hn)
    (projP_comp_projQ n hn) (projQ_comp_projP n hn)).symm

private lemma d2nMult_jwObj_top_tensor_jw (n : ℕ) (hn : 2 ≤ n) (k : Fin (2 * n - 2))
    (i : D2nLabel n) :
    d2nMult n hn ((jwObj n hn (2 * n - 2) (by omega)).tensor (d2nObj n hn (.jw k))) i =
      multJwJw n (2 * n - 2) k.val i := by
  rw [d2nMult_tensor_left_sum _ _ (matIsoJwObjTop n hn) i]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    d2nMult_P_tensor_jw, d2nMult_Q_tensor_jw]
  have hk := k.isLt
  cases i with
  | jw r => have hr := r.isLt; simp only [multPQJw, multJwJw]; split_ifs <;> omega
  | P =>
    simp only [multPQJw, multJwJw, ↓reduceIte, Bool.false_eq_true]
    split_ifs <;> omega
  | Q =>
    simp only [multPQJw, multJwJw, ↓reduceIte, Bool.false_eq_true]
    split_ifs <;> omega

private lemma d2nMult_jwObj_top_tensor_top (n : ℕ) (hn : 2 ≤ n) (i : D2nLabel n) :
    d2nMult n hn ((jwObj n hn (2 * n - 2) (by omega)).tensor
      (jwObj n hn (2 * n - 2) (by omega))) i = multJwJw n (2 * n - 2) (2 * n - 2) i := by
  rw [d2nMult_tensor_left_sum _ _ (matIsoJwObjTop n hn) i]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [d2nMult_tensor_right_sum _ _ (matIsoJwObjTop n hn) i,
    d2nMult_tensor_right_sum _ _ (matIsoJwObjTop n hn) i]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    d2nMult_P_tensor_P, d2nMult_P_tensor_Q, d2nMult_Q_tensor_Q, d2nMult_Q_tensor_P]
  rcases Nat.even_or_odd n with hev | hodd
  · obtain ⟨t, ht⟩ := id hev
    cases i with
    | jw r =>
      have hr := r.isLt
      simp only [multJwJw, hev, ↓reduceIte]
      split_ifs <;> omega
    | P => simp only [multJwJw, hev, ↓reduceIte]; split_ifs <;> omega
    | Q => simp only [multJwJw, hev, ↓reduceIte]; split_ifs <;> omega
  · have hne : ¬ Even n := Nat.not_even_iff_odd.mpr hodd
    obtain ⟨t, ht⟩ := hodd
    cases i with
    | jw r =>
      have hr := r.isLt
      simp only [multJwJw, hne, ↓reduceIte]
      split_ifs <;> omega
    | P => simp only [multJwJw, hne, ↓reduceIte]; split_ifs <;> omega
    | Q => simp only [multJwJw, hne, ↓reduceIte]; split_ifs <;> omega

/-- Multiplicities of `f^{(j)} ⊗ f^{(k)}` for `j, k ≤ 2n - 2`, including `f^{(2n-2)} = P ⊕ Q`. -/
lemma d2nMult_jwObj_tensor_jwObj (n : ℕ) (hn : 2 ≤ n) (j k : ℕ) (hj : j ≤ 2 * n - 2)
    (hk : k ≤ 2 * n - 2) (i : D2nLabel n) :
    d2nMult n hn ((jwObj n hn j (by omega)).tensor (jwObj n hn k (by omega))) i =
      multJwJw n j k i := by
  have hsymm : ∀ a b : ℕ, multJwJw n a b i = multJwJw n b a i := fun a b ↦ by
    cases i <;> simp only [multJwJw] <;> split_ifs <;> omega
  rcases Nat.lt_or_ge j (2 * n - 2) with hj' | hj'
  · rcases Nat.lt_or_ge k (2 * n - 2) with hk' | hk'
    · exact d2nMult_jw_tensor_jw n hn ⟨j, hj'⟩ ⟨k, hk'⟩ i
    · obtain rfl : k = 2 * n - 2 := by omega
      calc d2nMult n hn ((jwObj n hn j (by omega)).tensor (jwObj n hn (2 * n - 2) (by omega))) i
          = d2nMult n hn ((jwObj n hn (2 * n - 2) (by omega)).tensor
              (d2nObj n hn (.jw ⟨j, hj'⟩))) i :=
            d2nMult_congr (matIso_tensor_comm n hn _ _).some i
        _ = multJwJw n (2 * n - 2) j i := d2nMult_jwObj_top_tensor_jw n hn ⟨j, hj'⟩ i
        _ = multJwJw n j (2 * n - 2) i := hsymm _ _
  · obtain rfl : j = 2 * n - 2 := by omega
    rcases Nat.lt_or_ge k (2 * n - 2) with hk' | hk'
    · exact d2nMult_jwObj_top_tensor_jw n hn ⟨k, hk'⟩ i
    · obtain rfl : k = 2 * n - 2 := by omega
      exact d2nMult_jwObj_top_tensor_top n hn i

/-- **Theorem 4.14 (Eq. (3), `eq:wjwk-large`)**: decomposition of `f^{(j)} ⊗ f^{(k)}` for
`j, k ≤ 2n - 2` with `2n - 2 ≤ j + k`, where `f^{(2n-2)}` is the (non-minimal) Jones-Wenzl
projection `jwObj n hn (2n - 2)`. -/
theorem matIso_jw_tensor_jw_large (n : ℕ) (hn : 2 ≤ n) (j k : ℕ) (hj : j ≤ 2 * n - 2)
    (hk : k ≤ 2 * n - 2) (hjk : 2 * n - 2 ≤ j + k) :
    Nonempty (MatIso [(jwObj n hn j (by omega)).tensor (jwObj n hn k (by omega))]
      ((jwJwLargeList n j k).map (d2nObj n hn))) := by
  rw [matIso_iff_d2nMult_eq]
  intro i
  rw [d2nMult_jwObj_tensor_jwObj n hn j k hj hk i]
  simp only [jwJwLargeList, List.count_append]
  cases i with
  | jw r =>
    have hr := r.isLt
    rw [count_jw_filter_finRange, count_jw_filter_finRange]
    have htail : (if (j + k) % 2 = 0 then [D2nLabel.P, D2nLabel.Q] else []).count
        (D2nLabel.jw r : D2nLabel n) = 0 := by split_ifs <;> simp
    rw [htail]
    simp only [multJwJw]
    split_ifs <;> omega
  | P =>
    rw [count_PQ_filter_finRange _ _ _ (fun _ h ↦ by cases h),
      count_PQ_filter_finRange _ _ _ (fun _ h ↦ by cases h)]
    simp only [multJwJw]
    split_ifs <;> simp_all
  | Q =>
    rw [count_PQ_filter_finRange _ _ _ (fun _ h ↦ by cases h),
      count_PQ_filter_finRange _ _ _ (fun _ h ↦ by cases h)]
    simp only [multJwJw]
    split_ifs <;> simp_all

/-- Summand list for `P ⊗ f^{(2k + 1)}` and `Q ⊗ f^{(2k + 1)}` (Eq. (4)):
`⊕_{l = 0}^k f^{(2n - 2l - 3)}`. -/
def pqJwOddList (n k : ℕ) (hk : 2 * k + 1 < 2 * n - 2) : List (D2nLabel n) :=
  (List.finRange (k + 1)).map fun l ↦ .jw ⟨2 * n - 2 * l.val - 3, by omega⟩

private lemma count_pqJwOddList (n : ℕ) (hn : 2 ≤ n) (isP : Bool) (k : ℕ)
    (hk : 2 * k + 1 < 2 * n - 2) (i : D2nLabel n) :
    multPQJw n isP (2 * k + 1) i = (pqJwOddList n k hk).count i := by
  unfold pqJwOddList
  rw [count_map_finRange_inj]
  · cases i with
    | jw r =>
      have hr := r.isLt
      simp only [multPQJw, D2nLabel.jw.injEq, Fin.ext_iff]
      have hiff : (∃ a : Fin (k + 1), 2 * n - 2 * a.val - 3 = r.val) ↔
          ((r.val + (2 * k + 1)) % 2 = 0 ∧ 2 * n - 2 ≤ 2 * k + 1 + r.val) := by
        constructor
        · rintro ⟨⟨a, ha⟩, hEq⟩; omega
        · intro h; exact ⟨⟨(2 * n - 3 - r.val) / 2, by omega⟩, by dsimp only; omega⟩
      simp_rw [hiff]
    | P =>
      simp only [multPQJw, reduceCtorEq, exists_false, ↓reduceIte]
      cases isP <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> rw [ite_eq_right (by omega)]
    | Q =>
      simp only [multPQJw, reduceCtorEq, exists_false, ↓reduceIte]
      cases isP <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> rw [ite_eq_right (by omega)]
  · intro a b h
    simp only [D2nLabel.jw.injEq, Fin.ext_iff] at h
    exact Fin.ext (by omega)

/-- **Theorem 4.14 (Eq. (4), `eq:pqw-odd`)**:
`P ⊗ f^{(2k + 1)} ≅ ⊕_{l = 0}^k f^{(2n - 2l - 3)}`. -/
theorem matIso_P_tensor_jw_odd (n : ℕ) (hn : 2 ≤ n) (k : ℕ) (hk : 2 * k + 1 < 2 * n - 2) :
    Nonempty (MatIso [(d2nObj n hn .P).tensor (d2nObj n hn (.jw ⟨2 * k + 1, hk⟩))]
      ((pqJwOddList n k hk).map (d2nObj n hn))) := by
  rw [matIso_iff_d2nMult_eq]; intro i
  rw [d2nMult_P_tensor_jw]; exact count_pqJwOddList n hn true k hk i

/-- **Theorem 4.14 (Eq. (4), `eq:pqw-odd`)**:
`Q ⊗ f^{(2k + 1)} ≅ ⊕_{l = 0}^k f^{(2n - 2l - 3)}`. -/
theorem matIso_Q_tensor_jw_odd (n : ℕ) (hn : 2 ≤ n) (k : ℕ) (hk : 2 * k + 1 < 2 * n - 2) :
    Nonempty (MatIso [(d2nObj n hn .Q).tensor (d2nObj n hn (.jw ⟨2 * k + 1, hk⟩))]
      ((pqJwOddList n k hk).map (d2nObj n hn))) := by
  rw [matIso_iff_d2nMult_eq]; intro i
  rw [d2nMult_Q_tensor_jw]; exact count_pqJwOddList n hn false k hk i

/-- Summand list for `P ⊗ f^{(2k)}` (Eq. (5)). -/
def pJwEvenList (n k : ℕ) (hk : 2 * k < 2 * n - 2) : List (D2nLabel n) :=
  (if Even k then .P else .Q) ::
    (List.finRange k).map fun l ↦ .jw ⟨2 * n - 2 * l.val - 4, by omega⟩

/-- Summand list for `Q ⊗ f^{(2k)}` (Eq. (6)). -/
def qJwEvenList (n k : ℕ) (hk : 2 * k < 2 * n - 2) : List (D2nLabel n) :=
  (if Even k then .Q else .P) ::
    (List.finRange k).map fun l ↦ .jw ⟨2 * n - 2 * l.val - 4, by omega⟩

private lemma count_pqJwEvenList (n : ℕ) (hn : 2 ≤ n) (isP : Bool) (k : ℕ)
    (hk : 2 * k < 2 * n - 2) (i : D2nLabel n) :
    multPQJw n isP (2 * k) i =
      ((if Even k then (if isP then .P else .Q) else (if isP then .Q else .P)) ::
        (List.finRange k).map fun l ↦ .jw ⟨2 * n - 2 * l.val - 4, by omega⟩).count i := by
  rw [List.count_cons, count_map_finRange_inj]
  · cases i with
    | jw r =>
      have hr := r.isLt
      simp only [multPQJw, D2nLabel.jw.injEq, Fin.ext_iff]
      have hhead : ((if Even k then (if isP then D2nLabel.P else D2nLabel.Q)
          else (if isP then D2nLabel.Q else D2nLabel.P)) == D2nLabel.jw r) = false := by
        cases isP <;> split_ifs <;> simp
      rw [hhead]; simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
      have hiff : (∃ a : Fin k, 2 * n - 2 * a.val - 4 = r.val) ↔
          ((r.val + 2 * k) % 2 = 0 ∧ 2 * n - 2 ≤ 2 * k + r.val) := by
        constructor
        · rintro ⟨⟨a, ha⟩, hEq⟩; omega
        · intro h; exact ⟨⟨(2 * n - 4 - r.val) / 2, by omega⟩, by dsimp only; omega⟩
      simp_rw [hiff]
    | P =>
      simp only [multPQJw, reduceCtorEq, exists_false, ↓reduceIte, zero_add]
      by_cases hev : Even k
      · rcases hev with ⟨m, rfl⟩
        cases isP <;> simp only [Even.add_self, Bool.false_eq_true, ↓reduceIte,
          beq_self_eq_true, beq_iff_eq, reduceCtorEq] <;>
          first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)]
      · have hodd := Nat.not_even_iff_odd.mp hev
        rcases hodd with ⟨m, rfl⟩
        cases isP <;> simp only [hev, Bool.false_eq_true, ↓reduceIte,
          beq_self_eq_true, beq_iff_eq, reduceCtorEq] <;>
          first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)]
    | Q =>
      simp only [multPQJw, reduceCtorEq, exists_false, ↓reduceIte, zero_add]
      by_cases hev : Even k
      · rcases hev with ⟨m, rfl⟩
        cases isP <;> simp only [Even.add_self, Bool.false_eq_true, ↓reduceIte,
          beq_self_eq_true, beq_iff_eq, reduceCtorEq] <;>
          first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)]
      · have hodd := Nat.not_even_iff_odd.mp hev
        rcases hodd with ⟨m, rfl⟩
        cases isP <;> simp only [hev, Bool.false_eq_true, ↓reduceIte,
          beq_self_eq_true, beq_iff_eq, reduceCtorEq] <;>
          first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)]
  · intro a b h
    simp only [D2nLabel.jw.injEq, Fin.ext_iff] at h
    exact Fin.ext (by omega)

/-- **Theorem 4.14 (Eq. (5), `eq:pw-even`)**:
`P ⊗ f^{(2k)} ≅ (if Even k then P else Q) ⊕ ⊕_{l = 0}^{k - 1} f^{(2n - 2l - 4)}`. -/
theorem matIso_P_tensor_jw_even (n : ℕ) (hn : 2 ≤ n) (k : ℕ) (hk : 2 * k < 2 * n - 2) :
    Nonempty (MatIso [(d2nObj n hn .P).tensor (d2nObj n hn (.jw ⟨2 * k, hk⟩))]
      ((pJwEvenList n k hk).map (d2nObj n hn))) := by
  rw [matIso_iff_d2nMult_eq]; intro i
  rw [d2nMult_P_tensor_jw]; exact count_pqJwEvenList n hn true k hk i

/-- **Theorem 4.14 (Eq. (6), `eq:qw-even`)**:
`Q ⊗ f^{(2k)} ≅ (if Even k then Q else P) ⊕ ⊕_{l = 0}^{k - 1} f^{(2n - 2l - 4)}`. -/
theorem matIso_Q_tensor_jw_even (n : ℕ) (hn : 2 ≤ n) (k : ℕ) (hk : 2 * k < 2 * n - 2) :
    Nonempty (MatIso [(d2nObj n hn .Q).tensor (d2nObj n hn (.jw ⟨2 * k, hk⟩))]
      ((qJwEvenList n k hk).map (d2nObj n hn))) := by
  rw [matIso_iff_d2nMult_eq]; intro i
  rw [d2nMult_Q_tensor_jw]; exact count_pqJwEvenList n hn false k hk i

/-- All `f^{(4l)}` with `4l ≤ 2n - 4` (i.e. `0 ≤ l ≤ (n - 2) / 2`). -/
def wFourList (n : ℕ) (hn : 2 ≤ n) : List (D2nLabel n) :=
  (List.finRange ((n - 2) / 2 + 1)).map fun l ↦ .jw ⟨4 * l.val, by omega⟩

/-- All `f^{(4l + 2)}` with `4l + 2 ≤ 2n - 4` (i.e. `0 ≤ l < (n - 1) / 2`). -/
def wFourPlusList (n : ℕ) (hn : 2 ≤ n) : List (D2nLabel n) :=
  (List.finRange ((n - 1) / 2)).map fun l ↦ .jw ⟨4 * l.val + 2, by omega⟩

private lemma count_wFourList (n : ℕ) (hn : 2 ≤ n) (i : D2nLabel n) :
    (wFourList n hn).count i =
      match i with
      | .jw r => if r.val % 4 = 0 then 1 else 0
      | .P => 0
      | .Q => 0 := by
  unfold wFourList
  rw [count_map_finRange_inj]
  · cases i with
    | jw r =>
      have hr := r.isLt
      simp only [D2nLabel.jw.injEq, Fin.ext_iff]
      have hiff : (∃ a : Fin ((n - 2) / 2 + 1), 4 * a.val = r.val) ↔ r.val % 4 = 0 := by
        constructor
        · rintro ⟨a, ha⟩; omega
        · intro h; exact ⟨⟨r.val / 4, by omega⟩, by dsimp only; omega⟩
      simp_rw [hiff]
    | P => simp
    | Q => simp
  · intro a b h; simp only [D2nLabel.jw.injEq, Fin.ext_iff] at h; exact Fin.ext (by omega)

private lemma count_wFourPlusList (n : ℕ) (hn : 2 ≤ n) (i : D2nLabel n) :
    (wFourPlusList n hn).count i =
      match i with
      | .jw r => if r.val % 4 = 2 then 1 else 0
      | .P => 0
      | .Q => 0 := by
  unfold wFourPlusList
  rw [count_map_finRange_inj]
  · cases i with
    | jw r =>
      have hr := r.isLt
      simp only [D2nLabel.jw.injEq, Fin.ext_iff]
      have hiff : (∃ a : Fin ((n - 1) / 2), 4 * a.val + 2 = r.val) ↔ r.val % 4 = 2 := by
        constructor
        · rintro ⟨a, ha⟩; omega
        · intro h; exact ⟨⟨r.val / 4, by omega⟩, by dsimp only; omega⟩
      simp_rw [hiff]
    | P => simp
    | Q => simp
  · intro a b h; simp only [D2nLabel.jw.injEq, Fin.ext_iff] at h; exact Fin.ext (by omega)

/-- **Theorem 4.14 (`P ⊗ P`)**:
`P ⊗ P ≅ Q ⊕ ⊕_{4l+2 ≤ 2n-4} f^{(4l+2)}` when `n` is even, and
`P ⊗ P ≅ P ⊕ ⊕_{4l ≤ 2n-4} f^{(4l)}` when `n` is odd. -/
theorem matIso_P_tensor_P (n : ℕ) (hn : 2 ≤ n) :
    Nonempty (MatIso [(d2nObj n hn .P).tensor (d2nObj n hn .P)]
      ((if Even n then .Q :: wFourPlusList n hn else .P :: wFourList n hn).map (d2nObj n hn))) := by
  rw [matIso_iff_d2nMult_eq]; intro i; rw [d2nMult_P_tensor_P]
  by_cases hev : Even n
  · simp only [hev, ↓reduceIte, List.count_cons, count_wFourPlusList]; cases i <;> simp
  · simp only [hev, ↓reduceIte, List.count_cons, count_wFourList]; cases i <;> simp

/-- **Theorem 4.14 (`Q ⊗ Q`)**:
`Q ⊗ Q ≅ P ⊕ ⊕_{4l+2 ≤ 2n-4} f^{(4l+2)}` when `n` is even, and
`Q ⊗ Q ≅ Q ⊕ ⊕_{4l ≤ 2n-4} f^{(4l)}` when `n` is odd. -/
theorem matIso_Q_tensor_Q (n : ℕ) (hn : 2 ≤ n) :
    Nonempty (MatIso [(d2nObj n hn .Q).tensor (d2nObj n hn .Q)]
      ((if Even n then .P :: wFourPlusList n hn else .Q :: wFourList n hn).map (d2nObj n hn))) := by
  rw [matIso_iff_d2nMult_eq]; intro i; rw [d2nMult_Q_tensor_Q]
  by_cases hev : Even n
  · simp only [hev, ↓reduceIte, List.count_cons, count_wFourPlusList]; cases i <;> simp
  · simp only [hev, ↓reduceIte, List.count_cons, count_wFourList]; cases i <;> simp

/-- **Theorem 4.14 (`P ⊗ Q`)**:
`P ⊗ Q ≅ ⊕_{4l ≤ 2n-4} f^{(4l)}` when `n` is even, and
`P ⊗ Q ≅ ⊕_{4l+2 ≤ 2n-4} f^{(4l+2)}` when `n` is odd. -/
theorem matIso_P_tensor_Q (n : ℕ) (hn : 2 ≤ n) :
    Nonempty (MatIso [(d2nObj n hn .P).tensor (d2nObj n hn .Q)]
      ((if Even n then wFourList n hn else wFourPlusList n hn).map (d2nObj n hn))) := by
  rw [matIso_iff_d2nMult_eq]; intro i; rw [d2nMult_P_tensor_Q]
  by_cases hev : Even n
  · simp only [hev, ↓reduceIte, count_wFourList]
  · simp only [hev, ↓reduceIte, count_wFourPlusList]

/-- **Theorem 4.14 (`Q ⊗ P`)**:
`Q ⊗ P ≅ ⊕_{4l ≤ 2n-4} f^{(4l)}` when `n` is even, and
`Q ⊗ P ≅ ⊕_{4l+2 ≤ 2n-4} f^{(4l+2)}` when `n` is odd. -/
theorem matIso_Q_tensor_P (n : ℕ) (hn : 2 ≤ n) :
    Nonempty (MatIso [(d2nObj n hn .Q).tensor (d2nObj n hn .P)]
      ((if Even n then wFourList n hn else wFourPlusList n hn).map (d2nObj n hn))) := by
  rw [matIso_iff_d2nMult_eq]; intro i; rw [d2nMult_Q_tensor_P, d2nMult_P_tensor_Q]
  by_cases hev : Even n
  · simp only [hev, ↓reduceIte, count_wFourList]
  · simp only [hev, ↓reduceIte, count_wFourPlusList]

end Papers.arxiv_0808_0764
