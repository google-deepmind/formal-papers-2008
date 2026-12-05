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

public import Papers.arxiv_0807_1620.TreeBranching

import Mathlib.Data.Finset.SymmDiff

/-!
# Flat Row-Major Edge Masks and `Finset (Sym2 (Fin n))` Bridges

This module implements flat row-major `List Bool` edge masks of length `n * n` and proves exact
roundtrip correspondences with `Finset (Sym2 (Fin n))` and `GeneralizedEmbeddingScheme.sig`:

1. **Row-major indexing helpers (`rowMajor_rect_lt`, `rowMajor_lt`, `rowMajor_div`,
   `rowMajor_mod`, `rowMajor_inj`)**: bounds and injectivity for `i * n + j`.
2. **Flat Boolean mask operations (`adjMaskOfSimpleGraph`, `edgeMaskGet`, `emptyEdgeMask`,
   `edgeMaskSetSym`, `singleEdgeMask`, `xorMask`, `IsSymmIrreflMask`)**: length and entry
   specifications plus closure under symmetric-irreflexive operations.
3. **Finset bridges & edge/signature counts (`edgeMaskToFinset`, `finsetToEdgeMask`,
   `maskEdgeCount`, `maskNegCount`, `isTwosidedMask`, `negMaskOfScheme`)**: roundtrip bijections,
   symmetric difference correspondence (`edgeMaskToFinset_xorMask`), and
   `isTwosidedMask_iff_isTwosidedEdgeSet`.

## Source correspondence

`main.tex` (`arXiv:0807.1620`, Section 1):
* Combinatorial representation of simple graph edge sets, symmetric differences, and
  $\Pi$-twosidedness parity counts for the polynomial-time cycle algorithms.
-/

public section

namespace Papers.arxiv_0807_1620

open SimpleGraph
open scoped symmDiff

/-! ### 1. Flat Row-Major Edge Masks and `Finset (Sym2 (Fin n))` Bridges -/

section FlatEdgeMasks

lemma rowMajor_rect_lt {m n i j : ℕ} (hi : i < m) (hj : j < n) : i * n + j < m * n := by
  have h1 : (i + 1) * n ≤ m * n := Nat.mul_le_mul_right n hi
  rw [Nat.add_one_mul] at h1; omega

lemma rowMajor_lt {n i j : ℕ} (hi : i < n) (hj : j < n) : i * n + j < n * n :=
  rowMajor_rect_lt hi hj

lemma rowMajor_div {n i j : ℕ} (hj : j < n) : (i * n + j) / n = i := by
  rw [Nat.mul_comm i n, Nat.mul_add_div (by omega : 0 < n), Nat.div_eq_of_lt hj, add_zero]

lemma rowMajor_mod {n i j : ℕ} (hj : j < n) : (i * n + j) % n = j := by
  rw [Nat.add_comm (i * n) j, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]

lemma rowMajor_inj {n i₁ j₁ i₂ j₂ : ℕ} (hj₁ : j₁ < n) (hj₂ : j₂ < n)
    (heq : i₁ * n + j₁ = i₂ * n + j₂) : i₁ = i₂ ∧ j₁ = j₂ := by
  have hi : i₁ = i₂ := by rw [← @rowMajor_div n i₁ j₁ hj₁, heq, @rowMajor_div n i₂ j₂ hj₂]
  subst hi; exact ⟨rfl, by omega⟩

/-- Row-major `n * n` adjacency bit-list of a finite simple graph on `Fin n`. -/
def adjMaskOfSimpleGraph (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    List Bool :=
  (List.finRange n).flatMap fun i ↦ (List.finRange n).map fun j ↦ decide (G.Adj i j)

lemma adjMaskOfSimpleGraph_def (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    adjMaskOfSimpleGraph n G =
      (List.finRange n).flatMap fun i ↦
        (List.finRange n).map fun j ↦ decide (G.Adj i j) := by rfl

/-- Read entry `(u, v)` from a flat row-major `n × n` Boolean edge mask. -/
def edgeMaskGet (n : ℕ) (m : List Bool) (u v : ℕ) : Bool := m.getD (u * n + v) false

lemma edgeMaskGet_def (n : ℕ) (m : List Bool) (u v : ℕ) :
    edgeMaskGet n m u v = m.getD (u * n + v) false := by rfl

private lemma length_matrixMask {n : ℕ} (f : Fin n → Fin n → Bool) :
    ((List.finRange n).flatMap fun i ↦ (List.finRange n).map fun j ↦ f i j).length =
      n * n := by simp [List.length_flatMap, List.sum_replicate]

private lemma edgeMaskGet_matrixMask {n : ℕ} (f : Fin n → Fin n → Bool) (i j : Fin n) :
    edgeMaskGet n
      ((List.finRange n).flatMap fun a ↦ (List.finRange n).map fun b ↦ f a b) i.1 j.1 =
      f i j := by
  let g : Fin n → List Bool := fun a ↦ (List.finRange n).map fun b ↦ f a b
  have hg : ∀ a, (g a).length = n := fun _ ↦ by simp [g]
  have haux : ∀ (L : List (Fin n)) (k : ℕ) (hk : k < L.length),
      (L.flatMap g)[k * n + j.1]'(by
          rw [List.length_flatMap, List.map_congr_left (fun a _ ↦ hg a), List.map_const',
            List.sum_replicate, smul_eq_mul]
          have h1 := Nat.mul_le_mul_right n hk; rw [Nat.add_one_mul] at h1; omega) =
        (g (L[k]'hk))[j.1]'(by rw [hg]; exact j.2) := by
    intro L; induction L with
    | nil => intro _ hk; cases hk
    | cons a _ ih =>
      intro k hk; cases k with
      | zero =>
        simp only [List.flatMap_cons, zero_mul, zero_add, List.getElem_cons_zero]
        exact List.getElem_append_left (by rw [hg]; exact j.2)
      | succ k =>
        simp only [List.flatMap_cons, List.getElem_cons_succ]
        rw [List.getElem_append_right (by rw [hg, Nat.add_one_mul]; omega)]
        simp only [show (k + 1) * n + j.1 - (g a).length = k * n + j.1 by
          rw [hg, Nat.add_one_mul]; omega]
        exact ih k (Nat.lt_of_succ_lt_succ hk)
  rw [edgeMaskGet_def, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by rw [length_matrixMask]; exact rowMajor_lt i.2 j.2),
    Option.getD_some]
  simpa [g] using haux (List.finRange n) i.1 (by simp)

@[simp] lemma length_adjMaskOfSimpleGraph (n : ℕ) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] : (adjMaskOfSimpleGraph n G).length = n * n := length_matrixMask _

@[simp] lemma edgeMaskGet_adjMaskOfSimpleGraph {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (i j : Fin n) :
    edgeMaskGet n (adjMaskOfSimpleGraph n G) i.1 j.1 = decide (G.Adj i j) :=
  edgeMaskGet_matrixMask _ i j

/-- Empty `n * n` edge mask filled with `false`. -/
def emptyEdgeMask (n : ℕ) : List Bool := List.replicate (n * n) false

lemma emptyEdgeMask_def (n : ℕ) : emptyEdgeMask n = List.replicate (n * n) false := by rfl

@[simp] lemma length_emptyEdgeMask (n : ℕ) :
    (emptyEdgeMask n).length = n * n := List.length_replicate

@[simp] lemma edgeMaskGet_emptyEdgeMask (n u v : ℕ) :
    edgeMaskGet n (emptyEdgeMask n) u v = false := by
  rw [edgeMaskGet_def, emptyEdgeMask_def, List.getD_eq_getElem?_getD]
  cases h : (List.replicate (n * n) false)[u * n + v]? with
  | none => rfl | some _ => simpa using (List.getElem?_eq_some_iff.mp h).2.symm

/-- Set both `(u, v)` and `(v, u)` to `b` in an `n × n` edge mask (when `u < n` and `v < n`). -/
def edgeMaskSetSym (n : ℕ) (m : List Bool) (u v : ℕ) (b : Bool) : List Bool :=
  if u < n ∧ v < n then (m.set (u * n + v) b).set (v * n + u) b else m

lemma edgeMaskSetSym_def (n : ℕ) (m : List Bool) (u v : ℕ) (b : Bool) :
    edgeMaskSetSym n m u v b =
      if u < n ∧ v < n then (m.set (u * n + v) b).set (v * n + u) b else m := by rfl

@[simp] lemma length_edgeMaskSetSym (n : ℕ) (m : List Bool) (u v : ℕ) (b : Bool) :
    (edgeMaskSetSym n m u v b).length = m.length := by rw [edgeMaskSetSym_def]; split_ifs <;> simp

lemma edgeMaskGet_edgeMaskSetSym {n : ℕ} {m : List Bool} (hm : m.length = n * n)
    {u v i j : ℕ} (hu : u < n) (hv : v < n) (hi : i < n) (hj : j < n) (b : Bool) :
    edgeMaskGet n (edgeMaskSetSym n m u v b) i j =
      if (i = u ∧ j = v) ∨ (i = v ∧ j = u) then b else edgeMaskGet n m i j := by
  rw [edgeMaskGet_def, edgeMaskGet_def, edgeMaskSetSym_def,
    ite_eq_left_iff.mpr fun h ↦ (h ⟨hu, hv⟩).elim]
  have h3 : i * n + j < ((m.set (u * n + v) b).set (v * n + u) b).length := by
    rw [List.length_set, List.length_set]; exact hm ▸ rowMajor_lt hi hj
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h3, Option.getD_some,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hm ▸ rowMajor_lt hi hj),
    Option.getD_some, List.getElem_set]
  by_cases heq2 : v * n + u = i * n + j
  · obtain ⟨rfl, rfl⟩ := rowMajor_inj hu hj heq2; simp
  · rw [ite_eq_right_iff.mpr fun h ↦ (heq2 h).elim, List.getElem_set]
    by_cases heq1 : u * n + v = i * n + j
    · obtain ⟨rfl, rfl⟩ := rowMajor_inj hv hj heq1; simp
    · rw [ite_eq_right_iff.mpr fun h ↦ (heq1 h).elim, ite_eq_right_iff.mpr fun h ↦
        (h.elim (fun p ↦ heq1 (p.1 ▸ p.2 ▸ rfl)) (fun p ↦ heq2 (p.1 ▸ p.2 ▸ rfl))).elim]

/-- Single-edge `n × n` mask containing `{u, v}` when `u ≠ v` and `u, v < n`. -/
def singleEdgeMask (n u v : ℕ) : List Bool :=
  if u = v then emptyEdgeMask n else edgeMaskSetSym n (emptyEdgeMask n) u v true

lemma singleEdgeMask_def (n u v : ℕ) :
    singleEdgeMask n u v =
      if u = v then emptyEdgeMask n else edgeMaskSetSym n (emptyEdgeMask n) u v true := by rfl

@[simp] lemma length_singleEdgeMask (n u v : ℕ) : (singleEdgeMask n u v).length = n * n := by
  rw [singleEdgeMask_def]; split_ifs <;> simp

lemma edgeMaskGet_singleEdgeMask {n u v i j : ℕ} (hu : u < n) (hv : v < n)
    (hi : i < n) (hj : j < n) :
    edgeMaskGet n (singleEdgeMask n u v) i j =
      decide (u ≠ v ∧ ((i = u ∧ j = v) ∨ (i = v ∧ j = u))) := by
  rw [singleEdgeMask_def]; by_cases huv : u = v
  · subst huv; simp
  · rw [ite_eq_right_iff.mpr fun h ↦ (huv h).elim,
      edgeMaskGet_edgeMaskSetSym (length_emptyEdgeMask n) hu hv hi hj true,
      edgeMaskGet_emptyEdgeMask]
    by_cases h : (i = u ∧ j = v) ∨ (i = v ∧ j = u) <;> simp [huv, h]

/-- Bitwise XOR of two flat Boolean edge masks (indexed over `m₁.length`). -/
def xorMask (m₁ m₂ : List Bool) : List Bool :=
  (List.range m₁.length).map fun idx ↦ xor (m₁.getD idx false) (m₂.getD idx false)

lemma xorMask_def (m₁ m₂ : List Bool) :
    xorMask m₁ m₂ =
      (List.range m₁.length).map fun idx ↦
        xor (m₁.getD idx false) (m₂.getD idx false) := by rfl

@[simp] lemma length_xorMask (m₁ m₂ : List Bool) :
    (xorMask m₁ m₂).length = m₁.length := by simp [xorMask_def]

lemma edgeMaskGet_xorMask {n : ℕ} {m₁ m₂ : List Bool} (hm₁ : m₁.length = n * n)
    {i j : ℕ} (hi : i < n) (hj : j < n) :
    edgeMaskGet n (xorMask m₁ m₂) i j = xor (edgeMaskGet n m₁ i j) (edgeMaskGet n m₂ i j) := by
  have hlt : i * n + j < m₁.length := hm₁ ▸ rowMajor_lt hi hj
  rw [edgeMaskGet_def, edgeMaskGet_def, edgeMaskGet_def, xorMask_def,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hlt])]; simp [hlt]

/-- Predicate asserting that `m` is an `n × n` symmetric, irreflexive edge mask. -/
def IsSymmIrreflMask (n : ℕ) (m : List Bool) : Prop :=
  m.length = n * n ∧
    ∀ i j : ℕ, i < n → j < n → edgeMaskGet n m i j = true →
      i ≠ j ∧ edgeMaskGet n m j i = true

lemma isSymmIrreflMask_def (n : ℕ) (m : List Bool) :
    IsSymmIrreflMask n m =
      (m.length = n * n ∧
        ∀ i j : ℕ, i < n → j < n → edgeMaskGet n m i j = true →
          i ≠ j ∧ edgeMaskGet n m j i = true) := by rfl

lemma isSymmIrreflMask_adjMaskOfSimpleGraph {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] : IsSymmIrreflMask n (adjMaskOfSimpleGraph n G) := by
  refine ⟨length_adjMaskOfSimpleGraph n G, fun i j hi hj h ↦ ?_⟩
  rw [edgeMaskGet_adjMaskOfSimpleGraph G ⟨i, hi⟩ ⟨j, hj⟩, decide_eq_true_eq] at h
  refine ⟨fun heq ↦ G.loopless.irrefl ⟨i, hi⟩ (by simp [heq] at h), ?_⟩
  rw [edgeMaskGet_adjMaskOfSimpleGraph G ⟨j, hj⟩ ⟨i, hi⟩, decide_eq_true_eq]; exact h.symm

lemma isSymmIrreflMask_emptyEdgeMask (n : ℕ) : IsSymmIrreflMask n (emptyEdgeMask n) :=
  ⟨length_emptyEdgeMask n, fun _ _ _ _ h ↦ by simp at h⟩

lemma isSymmIrreflMask_edgeMaskSetSym {n : ℕ} {m : List Bool} (hm : IsSymmIrreflMask n m)
    {u v : ℕ} (hu : u < n) (hv : v < n) (huv : u ≠ v) :
    IsSymmIrreflMask n (edgeMaskSetSym n m u v true) := by
  refine ⟨by simp [hm.1], fun i j hi hj h ↦ ?_⟩
  rw [edgeMaskGet_edgeMaskSetSym hm.1 hu hv hi hj true] at h
  rw [edgeMaskGet_edgeMaskSetSym hm.1 hu hv hj hi true]
  split_ifs at h with h1
  · rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact ⟨huv, by simp⟩; exact ⟨huv.symm, by simp⟩]
  · obtain ⟨hne, hsym⟩ := hm.2 i j hi hj h; exact ⟨hne, by split_ifs <;> simp [hsym]⟩

lemma isSymmIrreflMask_singleEdgeMask {n u v : ℕ} (hu : u < n) (hv : v < n) :
    IsSymmIrreflMask n (singleEdgeMask n u v) := by
  rw [singleEdgeMask_def]; split_ifs with h
  · exact isSymmIrreflMask_emptyEdgeMask n
  · exact isSymmIrreflMask_edgeMaskSetSym (isSymmIrreflMask_emptyEdgeMask n) hu hv h

lemma isSymmIrreflMask_xorMask {n : ℕ} {m₁ m₂ : List Bool}
    (hm₁ : IsSymmIrreflMask n m₁) (hm₂ : IsSymmIrreflMask n m₂) :
    IsSymmIrreflMask n (xorMask m₁ m₂) := by
  refine ⟨by simp [hm₁.1], fun i j hi hj h ↦ ?_⟩
  rw [edgeMaskGet_xorMask hm₁.1 hi hj] at h; rw [edgeMaskGet_xorMask hm₁.1 hj hi]
  cases h1 : edgeMaskGet n m₁ i j <;> cases h2 : edgeMaskGet n m₂ i j <;> simp [h1, h2] at h
  · obtain ⟨hne, hs⟩ := hm₂.2 i j hi hj h2
    have h1' : edgeMaskGet n m₁ j i = false := Bool.eq_false_iff.mpr fun hji ↦ by
      have := (hm₁.2 j i hj hi hji).2; simp [h1] at this
    exact ⟨hne, by simp [h1', hs]⟩
  · obtain ⟨hne, hs⟩ := hm₁.2 i j hi hj h1
    have h2' : edgeMaskGet n m₂ j i = false := Bool.eq_false_iff.mpr fun hji ↦ by
      have := (hm₂.2 j i hj hi hji).2; simp [h2] at this
    exact ⟨hne, by simp [hs, h2']⟩

/-- Decode a flat `n * n` edge mask to a `Finset (Sym2 (Fin n))` of off-diagonal unordered
pairs `{u, v}` where both `(u, v)` and `(v, u)` are `true`. -/
def edgeMaskToFinset (n : ℕ) (m : List Bool) : Finset (Sym2 (Fin n)) :=
  Finset.univ.filter fun e : Sym2 (Fin n) ↦
    Sym2.lift
      ⟨fun u v ↦ decide (u ≠ v) && edgeMaskGet n m u.1 v.1 && edgeMaskGet n m v.1 u.1,
        fun u v ↦ by
          dsimp only; rw [decide_eq_decide.mpr ne_comm, Bool.and_assoc, Bool.and_assoc]
          congr 1; exact Bool.and_comm _ _⟩
      e = true

lemma edgeMaskToFinset_def (n : ℕ) (m : List Bool) :
    edgeMaskToFinset n m =
      Finset.univ.filter fun e : Sym2 (Fin n) ↦
        Sym2.lift
          ⟨fun u v ↦ decide (u ≠ v) && edgeMaskGet n m u.1 v.1 && edgeMaskGet n m v.1 u.1,
            fun u v ↦ by
              dsimp only; rw [decide_eq_decide.mpr ne_comm, Bool.and_assoc, Bool.and_assoc]
              congr 1; exact Bool.and_comm _ _⟩
          e = true := by rfl

/-- Encode a `Finset (Sym2 (Fin n))` to a flat row-major `n * n` edge mask. -/
def finsetToEdgeMask (n : ℕ) (s : Finset (Sym2 (Fin n))) : List Bool :=
  (List.finRange n).flatMap fun i ↦
    (List.finRange n).map fun j ↦ decide (i ≠ j ∧ s(i, j) ∈ s)

lemma finsetToEdgeMask_def (n : ℕ) (s : Finset (Sym2 (Fin n))) :
    finsetToEdgeMask n s =
      (List.finRange n).flatMap fun i ↦
        (List.finRange n).map fun j ↦ decide (i ≠ j ∧ s(i, j) ∈ s) := by rfl

@[simp] lemma length_finsetToEdgeMask (n : ℕ) (s : Finset (Sym2 (Fin n))) :
    (finsetToEdgeMask n s).length = n * n := length_matrixMask _

lemma edgeMaskGet_finsetToEdgeMask {n : ℕ} (s : Finset (Sym2 (Fin n))) (i j : Fin n) :
    edgeMaskGet n (finsetToEdgeMask n s) i.1 j.1 = decide (i ≠ j ∧ s(i, j) ∈ s) :=
  edgeMaskGet_matrixMask _ i j

lemma isSymmIrreflMask_finsetToEdgeMask {n : ℕ} (s : Finset (Sym2 (Fin n))) :
    IsSymmIrreflMask n (finsetToEdgeMask n s) := by
  refine ⟨length_finsetToEdgeMask n s, fun i j hi hj h ↦ ?_⟩
  rw [edgeMaskGet_finsetToEdgeMask s ⟨i, hi⟩ ⟨j, hj⟩, decide_eq_true_eq] at h
  refine ⟨fun heq ↦ h.1 (Fin.ext heq), ?_⟩
  change edgeMaskGet n (finsetToEdgeMask n s) (⟨j, hj⟩ : Fin n).1 (⟨i, hi⟩ : Fin n).1 = true
  rw [edgeMaskGet_finsetToEdgeMask, decide_eq_true_eq, Sym2.eq_swap]; exact ⟨h.1.symm, h.2⟩

lemma mem_edgeMaskToFinset_iff {n : ℕ} {m : List Bool} (hm : IsSymmIrreflMask n m)
    (u v : Fin n) : s(u, v) ∈ edgeMaskToFinset n m ↔ edgeMaskGet n m u.1 v.1 = true := by
  simp only [edgeMaskToFinset_def, Finset.mem_filter, Finset.mem_univ, true_and, Sym2.lift_mk,
    Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨fun h ↦ h.1.2, fun h ↦ ?_⟩
  obtain ⟨hne, hsym⟩ := hm.2 u.1 v.1 u.2 v.2 h
  exact ⟨⟨fun heq ↦ hne (congrArg Fin.val heq), h⟩, hsym⟩

lemma not_isDiag_of_mem_edgeMaskToFinset {n : ℕ} {m : List Bool} {e : Sym2 (Fin n)}
    (he : e ∈ edgeMaskToFinset n m) : ¬ e.IsDiag := by
  induction e using Sym2.ind with | _ u v =>
    simp only [edgeMaskToFinset_def, Finset.mem_filter, Finset.mem_univ, true_and, Sym2.lift_mk,
      Bool.and_eq_true, decide_eq_true_eq] at he
    exact Sym2.mk_isDiag_iff.not.mpr he.1.1

@[simp] lemma edgeMaskToFinset_adjMaskOfSimpleGraph {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] : edgeMaskToFinset n (adjMaskOfSimpleGraph n G) = G.edgeFinset := by
  ext e; induction e using Sym2.ind with | _ u v =>
    rw [mem_edgeMaskToFinset_iff (isSymmIrreflMask_adjMaskOfSimpleGraph G),
      edgeMaskGet_adjMaskOfSimpleGraph, decide_eq_true_eq, mem_edgeFinset, mem_edgeSet]

lemma finsetToEdgeMask_edgeFinset {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    finsetToEdgeMask n G.edgeFinset = adjMaskOfSimpleGraph n G := by
  simp only [finsetToEdgeMask_def, adjMaskOfSimpleGraph_def]
  congr 1; funext i; congr 1; funext j
  simp only [decide_eq_decide, mem_edgeFinset, mem_edgeSet]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.ne, h⟩⟩

@[simp] lemma edgeMaskToFinset_emptyEdgeMask (n : ℕ) :
    edgeMaskToFinset n (emptyEdgeMask n) = ∅ := by
  ext e; induction e using Sym2.ind with
  | _ u v => rw [mem_edgeMaskToFinset_iff (isSymmIrreflMask_emptyEdgeMask n)]; simp

lemma edgeMaskToFinset_singleEdgeMask {n : ℕ} {u v : Fin n} (huv : u ≠ v) :
    edgeMaskToFinset n (singleEdgeMask n u.1 v.1) = {s(u, v)} := by
  ext e; induction e using Sym2.ind with | _ i j =>
    rw [mem_edgeMaskToFinset_iff (isSymmIrreflMask_singleEdgeMask u.2 v.2),
      edgeMaskGet_singleEdgeMask u.2 v.2 i.2 j.2, decide_eq_true_eq, Finset.mem_singleton,
      Sym2.eq_iff]; simp [Fin.ext_iff, Fin.val_ne_of_ne huv]

lemma edgeMaskToFinset_edgeMaskSetSym_true {n : ℕ} {m : List Bool} (hm : IsSymmIrreflMask n m)
    {u v : Fin n} (huv : u ≠ v) :
    edgeMaskToFinset n (edgeMaskSetSym n m u.1 v.1 true) =
      insert s(u, v) (edgeMaskToFinset n m) := by
  ext e; induction e using Sym2.ind with | _ i j =>
    have h1 := isSymmIrreflMask_edgeMaskSetSym hm u.2 v.2 (Fin.val_ne_of_ne huv)
    rw [mem_edgeMaskToFinset_iff h1, edgeMaskGet_edgeMaskSetSym hm.1 u.2 v.2 i.2 j.2 true,
      Finset.mem_insert, mem_edgeMaskToFinset_iff hm, Sym2.eq_iff]
    by_cases h : (i = u ∧ j = v) ∨ (i = v ∧ j = u)
    · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    · have h' : ¬ ((i.1 = u.1 ∧ j.1 = v.1) ∨ (i.1 = v.1 ∧ j.1 = u.1)) := by
        rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact h (by simp [Fin.ext_iff, h1, h2])
      simp [h, h']

lemma edgeMaskToFinset_xorMask {n : ℕ} {m₁ m₂ : List Bool}
    (hm₁ : IsSymmIrreflMask n m₁) (hm₂ : IsSymmIrreflMask n m₂) :
    edgeMaskToFinset n (xorMask m₁ m₂) = edgeMaskToFinset n m₁ ∆ edgeMaskToFinset n m₂ := by
  ext e; induction e using Sym2.ind with | _ u v =>
    rw [mem_edgeMaskToFinset_iff (isSymmIrreflMask_xorMask hm₁ hm₂),
      edgeMaskGet_xorMask hm₁.1 u.2 v.2, Finset.mem_symmDiff,
      mem_edgeMaskToFinset_iff hm₁, mem_edgeMaskToFinset_iff hm₂]
    cases edgeMaskGet n m₁ u.1 v.1 <;> cases edgeMaskGet n m₂ u.1 v.1 <;> decide

lemma edgeMaskToFinset_finsetToEdgeMask {n : ℕ} (s : Finset (Sym2 (Fin n)))
    (hs : ∀ e ∈ s, ¬ e.IsDiag) : edgeMaskToFinset n (finsetToEdgeMask n s) = s := by
  ext e; induction e using Sym2.ind with | _ u v =>
    simp only [edgeMaskToFinset_def, Finset.mem_filter, Finset.mem_univ, true_and, Sym2.lift_mk,
      Bool.and_eq_true, edgeMaskGet_finsetToEdgeMask, decide_eq_true_eq]
    refine ⟨fun h ↦ h.1.2.2, fun h ↦ ?_⟩
    have huv : u ≠ v := Sym2.mk_isDiag_iff.not.mp (hs _ h)
    exact ⟨⟨huv, huv, h⟩, huv.symm, by simpa [Sym2.eq_swap] using h⟩

lemma finsetToEdgeMask_edgeMaskToFinset {n : ℕ} {m : List Bool} (hm : IsSymmIrreflMask n m) :
    finsetToEdgeMask n (edgeMaskToFinset n m) = m := by
  refine List.ext_getElem (by rw [length_finsetToEdgeMask, hm.1]) fun idx h1 h2 ↦ ?_
  have hsq : idx < n * n := by rwa [length_finsetToEdgeMask] at h1
  have hn : 0 < n := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hsq
  let i : Fin n := ⟨idx / n, Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩
  let j : Fin n := ⟨idx % n, Nat.mod_lt idx hn⟩
  have hidx : i.1 * n + j.1 = idx := by
    dsimp only [i, j]; rw [Nat.mul_comm]; exact Nat.div_add_mod idx n
  have hg1 : (finsetToEdgeMask n (edgeMaskToFinset n m))[idx]'h1 =
      edgeMaskGet n (finsetToEdgeMask n (edgeMaskToFinset n m)) i.1 j.1 := by
    rw [edgeMaskGet_def, hidx, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (hidx ▸ h1), Option.getD_some]
  have hg2 : m[idx]'h2 = edgeMaskGet n m i.1 j.1 := by
    rw [edgeMaskGet_def, hidx, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (hidx ▸ h2), Option.getD_some]
  rw [hg1, hg2, edgeMaskGet_finsetToEdgeMask, Bool.eq_iff_iff, decide_eq_true_eq,
    mem_edgeMaskToFinset_iff hm]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun heq ↦ (hm.2 i.1 j.1 i.2 j.2 h).1 (congrArg Fin.val heq), h⟩⟩

/-- Number of undirected edges `{i, j}` (`i < j < n`) present in a flat edge mask `m`. -/
def maskEdgeCount (n : ℕ) (m : List Bool) : ℕ :=
  ((List.range (n * n)).filter fun idx ↦
    let i := idx / n; let j := idx % n
    decide (i < j) && edgeMaskGet n m i j).length

lemma maskEdgeCount_def (n : ℕ) (m : List Bool) :
    maskEdgeCount n m =
      ((List.range (n * n)).filter fun idx ↦
        let i := idx / n; let j := idx % n
        decide (i < j) && edgeMaskGet n m i j).length := by rfl

lemma count_lt_pairs_eq_card_filter {n : ℕ} (P : Fin n → Fin n → Bool)
    (hP : ∀ i j : Fin n, P i j = P j i) (hirr : ∀ i : Fin n, P i i = false) :
    ((List.range (n * n)).filter fun idx ↦
        decide (idx / n < idx % n) &&
          if h : idx < n * n then
            let hn : 0 < n := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at h
            P ⟨idx / n, Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩
              ⟨idx % n, Nat.mod_lt idx hn⟩
          else false).length =
      (Finset.univ.filter fun e : Sym2 (Fin n) ↦
        Sym2.lift ⟨fun u v ↦ P u v, hP⟩ e = true).card := by
  rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
  refine Finset.card_bij (fun idx hidx ↦
      have hr := List.mem_range.mp (List.mem_filter.mp (List.mem_toFinset.mp hidx)).1
      have hn : 0 < n := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hr
      s(⟨idx / n, Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩, ⟨idx % n, Nat.mod_lt idx hn⟩))
    (fun idx hidx ↦ by
      have hm := List.mem_filter.mp (List.mem_toFinset.mp hidx)
      simpa [List.mem_range.mp hm.1] using (Bool.and_eq_true_iff.mp hm.2).2)
    (fun a ha b hb heq ↦ by
      have hma := List.mem_filter.mp (List.mem_toFinset.mp ha)
      have hmb := List.mem_filter.mp (List.mem_toFinset.mp hb)
      have hlt_a := decide_eq_true_eq.mp (Bool.and_eq_true_iff.mp hma.2).1
      have hlt_b := decide_eq_true_eq.mp (Bool.and_eq_true_iff.mp hmb.2).1
      simp only [Sym2.eq_iff, Fin.ext_iff] at heq
      rcases heq with ⟨hi, hj⟩ | ⟨_, _⟩
      · rw [← Nat.div_add_mod a n, ← Nat.div_add_mod b n, hi, hj]
      · exfalso; omega)
    (fun e he ↦ by
      induction e using Sym2.ind with | _ u v =>
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sym2.lift_mk] at he
      have huv_ne : u ≠ v := fun huv ↦ by subst huv; simp [hirr] at he
      rcases lt_or_gt_of_ne huv_ne with huv | hvu
      · refine ⟨u.1 * n + v.1, ?_, by simp [rowMajor_div v.2, rowMajor_mod v.2]⟩
        simp [List.mem_toFinset, List.mem_range, rowMajor_lt u.2 v.2,
          rowMajor_div v.2, rowMajor_mod v.2, huv, he]
      · refine ⟨v.1 * n + u.1, ?_, by simp [rowMajor_div u.2, rowMajor_mod u.2, Sym2.eq_swap]⟩
        simp [List.mem_toFinset, List.mem_range, rowMajor_lt v.2 u.2,
          rowMajor_div u.2, rowMajor_mod u.2, hvu, hP u v ▸ he])

lemma symmMask_get_comm {n : ℕ} {m : List Bool} (hm : IsSymmIrreflMask n m) (u v : Fin n) :
    edgeMaskGet n m u.1 v.1 = edgeMaskGet n m v.1 u.1 := by
  cases h1 : edgeMaskGet n m u.1 v.1 <;> cases h2 : edgeMaskGet n m v.1 u.1
  · rfl
  · exact ((hm.2 v.1 u.1 v.2 u.2 h2).2.symm.trans h1).symm
  · exact (hm.2 u.1 v.1 u.2 v.2 h1).2.symm.trans h2
  · rfl

lemma symmMask_get_diag {n : ℕ} {m : List Bool} (hm : IsSymmIrreflMask n m) (u : Fin n) :
    edgeMaskGet n m u.1 u.1 = false := by
  cases h : edgeMaskGet n m u.1 u.1
  · rfl
  · exact ((hm.2 u.1 u.1 u.2 u.2 h).1 rfl).elim

theorem maskEdgeCount_eq_card_edgeMaskToFinset {n : ℕ} {m : List Bool}
    (hm : IsSymmIrreflMask n m) : maskEdgeCount n m = (edgeMaskToFinset n m).card := by
  let P : Fin n → Fin n → Bool := fun u v ↦ edgeMaskGet n m u.1 v.1
  have hP := symmMask_get_comm hm; have hirr := symmMask_get_diag hm
  have hcongr : edgeMaskToFinset n m =
      Finset.univ.filter fun e : Sym2 (Fin n) ↦ Sym2.lift ⟨fun u v ↦ P u v, hP⟩ e = true := by
    ext e; induction e using Sym2.ind with | _ u v => rw [mem_edgeMaskToFinset_iff hm]; simp [P]
  rw [maskEdgeCount_def, hcongr, ← count_lt_pairs_eq_card_filter P hP hirr]
  congr 1; refine List.filter_congr fun idx hidx ↦ ?_; simp [List.mem_range.mp hidx, P]

/-- Number of negative-signature edges `{i, j}` (`i < j < n`) in a flat edge mask `m`. -/
def maskNegCount (n : ℕ) (m negMask : List Bool) : ℕ :=
  ((List.range (n * n)).filter fun idx ↦
    let i := idx / n; let j := idx % n
    decide (i < j) && edgeMaskGet n m i j && edgeMaskGet n negMask i j).length

lemma maskNegCount_def (n : ℕ) (m negMask : List Bool) :
    maskNegCount n m negMask =
      ((List.range (n * n)).filter fun idx ↦
        let i := idx / n; let j := idx % n
        decide (i < j) && edgeMaskGet n m i j && edgeMaskGet n negMask i j).length := by rfl

/-- Boolean test checking whether an edge mask contains an even number of negative edges. -/
def isTwosidedMask (n : ℕ) (m negMask : List Bool) : Bool :=
  decide (maskNegCount n m negMask % 2 = 0)

lemma isTwosidedMask_def (n : ℕ) (m negMask : List Bool) :
    isTwosidedMask n m negMask = decide (maskNegCount n m negMask % 2 = 0) := by rfl

lemma isTwosidedMask_iff (n : ℕ) (m negMask : List Bool) :
    isTwosidedMask n m negMask = true ↔ Even (maskNegCount n m negMask) := by
  rw [isTwosidedMask_def, decide_eq_true_eq, Nat.even_iff]

/-- Row-major `n × n` bit-mask of negative-signature (`scheme.sig s(i, j) = -1`) edges. -/
noncomputable def negMaskOfScheme (n : ℕ) {G : SimpleGraph (Fin n)}
    (scheme : GeneralizedEmbeddingScheme G) : List Bool :=
  (List.finRange n).flatMap fun i ↦ (List.finRange n).map fun j ↦ decide (scheme.sig s(i, j) = -1)

lemma negMaskOfScheme_def (n : ℕ) {G : SimpleGraph (Fin n)}
    (scheme : GeneralizedEmbeddingScheme G) :
    negMaskOfScheme n scheme =
      (List.finRange n).flatMap fun i ↦
        (List.finRange n).map fun j ↦ decide (scheme.sig s(i, j) = -1) := by rfl

@[simp] lemma length_negMaskOfScheme (n : ℕ) {G : SimpleGraph (Fin n)}
    (scheme : GeneralizedEmbeddingScheme G) : (negMaskOfScheme n scheme).length = n * n :=
  length_matrixMask _

@[simp] lemma edgeMaskGet_negMaskOfScheme {n : ℕ} {G : SimpleGraph (Fin n)}
    (scheme : GeneralizedEmbeddingScheme G) (i j : Fin n) :
    edgeMaskGet n (negMaskOfScheme n scheme) i.1 j.1 = decide (scheme.sig s(i, j) = -1) :=
  edgeMaskGet_matrixMask _ i j

theorem isTwosidedMask_iff_isTwosidedEdgeSet {n : ℕ} {G : SimpleGraph (Fin n)}
    (scheme : GeneralizedEmbeddingScheme G) {m : List Bool} (hm : IsSymmIrreflMask n m) :
    isTwosidedMask n m (negMaskOfScheme n scheme) = true ↔
      scheme.IsTwosidedEdgeSet (edgeMaskToFinset n m) := by
  rw [isTwosidedMask_iff, scheme.isTwosidedEdgeSet_iff_even_neg]
  let P : Fin n → Fin n → Bool := fun u v ↦
    edgeMaskGet n m u.1 v.1 && edgeMaskGet n (negMaskOfScheme n scheme) u.1 v.1
  have hP : ∀ u v : Fin n, P u v = P v u := fun u v ↦ by
    simp only [P, symmMask_get_comm hm u v, edgeMaskGet_negMaskOfScheme, Sym2.eq_swap]
  have hirr : ∀ u : Fin n, P u u = false := fun u ↦ by simp [P, symmMask_get_diag hm u]
  have hcongr : ((edgeMaskToFinset n m).filter fun e ↦ scheme.sig e = -1) =
      Finset.univ.filter fun e : Sym2 (Fin n) ↦ Sym2.lift ⟨fun u v ↦ P u v, hP⟩ e = true := by
    ext e; induction e using Sym2.ind with | _ u v =>
      simp only [Finset.mem_filter, mem_edgeMaskToFinset_iff hm, Finset.mem_univ, true_and,
        Sym2.lift_mk, P, Bool.and_eq_true, edgeMaskGet_negMaskOfScheme, decide_eq_true_eq]
  rw [maskNegCount_def, hcongr, ← count_lt_pairs_eq_card_filter P hP hirr]
  refine iff_of_eq (congrArg Even (congrArg List.length (List.filter_congr fun idx hidx ↦ ?_)))
  have hr := List.mem_range.mp hidx
  simp only [hr, ↓reduceDIte, P, Bool.and_assoc]

end FlatEdgeMasks

end Papers.arxiv_0807_1620
