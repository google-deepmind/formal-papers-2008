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

public import Papers.arxiv_0808_0764.D2nCategory

import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Section 4.1 (Part 4a): Multiplicity Calculus in $\mathrm{Mat}(\mathcal{C}_{D_{2n}})$

This module develops the multiplicity calculus for the semisimple projection category
`Mat(C_{D_{2n}})` of Morrison, Peters, and Snyder, *Skein theory for the $D_{2n}$ planar algebras*
(`arXiv:0808.0764v4`), supporting the proof of **Theorem 4.14** in `D2nFusion.lean`:

* `d2nMult`: multiplicity `dim_ℂ Hom(d2nObj i, π)` of a minimal projection in `π`,
* `matIso_iff_d2nMult_eq` and `matIso_proj_iff_d2nMult_eq`: objects in `Mat(C_{D_{2n}})` are
  isomorphic iff their multiplicities agree on every minimal projection,
* `d2nMult_dual`, `d2nMult_tensor_assoc`, `d2nMult_tensor_dual`, `d2nMult_frobenius`,
* `d2nMult_tensor_X` and `d2nMult_tensor_jw_eq_of_rec`: 2-step recurrence for tensoring with
  Jones-Wenzl projections `f^{(k)}`.
-/

public section

namespace Papers.arxiv_0808_0764

open UnshadedPlanarAlgebra

/-! ### Part 1: Multiplicity Calculus in `Mat(C_{D_{2n}})` -/

/-- Multiplicity of the minimal projection `d2nObj n hn i` in an object `π : ProjObj (D2nPA n hn)`,
defined as `dim_ℂ Hom(d2nObj n hn i, π)`. -/
@[expose] noncomputable def d2nMult (n : ℕ) (hn : 2 ≤ n) (π : ProjObj (D2nPA n hn))
    (i : D2nLabel n) : ℕ :=
  Module.finrank ℂ (ProjHom (d2nObj n hn i) π)

private lemma list_sum_fin {α : Type*} (l : List α) (g : α → ℕ) :
    (∑ k : Fin l.length, g (l.get k)) = (l.map g).sum := by
  simp only [List.get_eq_getElem]
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.map_cons, List.sum_cons]
    -- the sum over `Fin (a :: t).length` as `Fin (t.length + 1)`
    change (∑ k : Fin (t.length + 1), g (a :: t)[k.val]) = _
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ, ih]

private lemma list_count_fin {α : Type*} [DecidableEq α] (l : List α) (i : α) :
    (Finset.univ.filter (fun k : Fin l.length ↦ l.get k = i)).card = l.count i := by
  simp only [List.get_eq_getElem]
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.count_cons, Finset.card_filter]
    -- the count as a sum over `Fin (t.length + 1)`
    change (∑ k : Fin (t.length + 1), if (a :: t)[k.val] = i then 1 else 0) = _
    rw [Fin.sum_univ_succ, ← Finset.card_filter]
    simp only [Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ,
      beq_iff_eq, ih]
    by_cases h : a = i
    · subst h; simp only [↓reduceIte]; omega
    · simp only [h, ↓reduceIte]; omega

/-- Linear equivalence `ProjHom π₁ π₂ ≃ₗ[ℂ] MatHom [π₁] [π₂]`. -/
private def projHomEquivMatHom {P : UnshadedPlanarAlgebra} (π₁ π₂ : ProjObj P) :
    ProjHom π₁ π₂ ≃ₗ[ℂ] MatHom [π₁] [π₂] where
  toFun f a b := ProjHom.eqCast (list_singleton_get π₁ a) (list_singleton_get π₂ b) f
  map_add' _ _ := by funext a b; exact projHom_eqCast_add ..
  map_smul' _ _ := by funext a b; exact projHom_eqCast_smul ..
  invFun F := F ⟨0, by simp⟩ ⟨0, by simp⟩
  left_inv _ := ProjHom.eqCast_rfl _
  right_inv F := by
    funext a b
    rcases a with ⟨_ | _, ha⟩
    · rcases b with ⟨_ | _, hb⟩
      · exact ProjHom.eqCast_rfl _
      · simp at hb
    · simp at ha

/-- Linear equivalence `MatHom [π] (l.map f) ≃ₗ[ℂ] ∀ k : Fin l.length, ProjHom π (f (l.get k))`. -/
private def matHomToPi {P : UnshadedPlanarAlgebra} {α : Type*} (π : ProjObj P)
    (f : α → ProjObj P) (l : List α) :
    MatHom [π] (l.map f) ≃ₗ[ℂ] ∀ k : Fin l.length, ProjHom π (f (l.get k)) :=
  have hget : ∀ k : Fin (l.map f).length,
      (l.map f).get k = f (l.get (k.cast (List.length_map ..))) := fun k ↦ by
    simp only [List.get_eq_getElem, List.getElem_map, Fin.val_cast]
  { toFun := fun F k ↦ ProjHom.eqCast rfl (by rw [hget]; congr 2)
      (F ⟨0, by simp⟩ (k.cast (List.length_map ..).symm))
    map_add' := fun _ _ ↦ by funext k; exact projHom_eqCast_add ..
    map_smul' := fun _ _ ↦ by funext k; exact projHom_eqCast_smul ..
    invFun := fun g a k ↦
      ProjHom.eqCast (list_singleton_get π a) (hget k).symm (g (k.cast (List.length_map ..)))
    left_inv := fun F ↦ by
      funext a k
      rcases a with ⟨_ | _, ha⟩
      · dsimp only [Fin.cast_cast, Fin.cast_refl, id_eq]
        rw [ProjHom.eqCast_eqCast]; exact ProjHom.eqCast_rfl _
      · simp at ha
    right_inv := fun g ↦ by
      funext k
      dsimp only [Fin.cast_cast, Fin.cast_refl, id_eq]
      rw [ProjHom.eqCast_eqCast]; exact ProjHom.eqCast_rfl _ }

/-- Linear equivalence `MatHom (l.map f) [π] ≃ₗ[ℂ] ∀ k : Fin l.length, ProjHom (f (l.get k)) π`. -/
private def matHomFromPi {P : UnshadedPlanarAlgebra} {α : Type*} (f : α → ProjObj P)
    (l : List α) (π : ProjObj P) :
    MatHom (l.map f) [π] ≃ₗ[ℂ] ∀ k : Fin l.length, ProjHom (f (l.get k)) π :=
  have hget : ∀ k : Fin (l.map f).length,
      (l.map f).get k = f (l.get (k.cast (List.length_map ..))) := fun k ↦ by
    simp only [List.get_eq_getElem, List.getElem_map, Fin.val_cast]
  { toFun := fun F k ↦ ProjHom.eqCast (by rw [hget]; congr 2) rfl
      (F (k.cast (List.length_map ..).symm) ⟨0, by simp⟩)
    map_add' := fun _ _ ↦ by funext k; exact projHom_eqCast_add ..
    map_smul' := fun _ _ ↦ by funext k; exact projHom_eqCast_smul ..
    invFun := fun g a b ↦
      ProjHom.eqCast (hget a).symm (list_singleton_get π b) (g (a.cast (List.length_map ..)))
    left_inv := fun F ↦ by
      funext a b
      rcases b with ⟨_ | _, hb⟩
      · dsimp only [Fin.cast_cast, Fin.cast_refl, id_eq]
        rw [ProjHom.eqCast_eqCast]; exact ProjHom.eqCast_rfl _
      · simp at hb
    right_inv := fun g ↦ by
      funext k
      dsimp only [Fin.cast_cast, Fin.cast_refl, id_eq]
      rw [ProjHom.eqCast_eqCast]; exact ProjHom.eqCast_rfl _ }

/-- Every `ProjHom (d2nObj i) π` is finite-dimensional over `ℂ`. -/
private lemma finite_projHom_obj (n : ℕ) (hn : 2 ≤ n) (i : D2nLabel n)
    (π : ProjObj (D2nPA n hn)) : Module.Finite ℂ (ProjHom (d2nObj n hn i) π) := by
  rcases (d2nPA_isSemisimple n hn).proj_decomposes π with ⟨l, ⟨e⟩⟩
  have hEq := (projHomEquivMatHom (d2nObj n hn i) π).trans
    ((e.postCompEquiv (C := [d2nObj n hn i])).trans (matHomToPi (d2nObj n hn i) (d2nObj n hn) l))
  have hfin : ∀ m : Fin l.length,
      Module.Finite ℂ (ProjHom (d2nObj n hn i) (d2nObj n hn (l.get m))) := by
    intro m
    by_cases him : i = l.get m
    · rw [← him]; exact Module.finite_of_finrank_pos (by rw [isMinimalProj_d2nObj n hn i]; omega)
    · have := d2nObj_orthogonal n hn him; infer_instance
  exact hEq.symm.finiteDimensional

/-- A `MatIso [π₁] [π₂]` preserves all multiplicities `d2nMult`. -/
lemma d2nMult_congr {n : ℕ} {hn : 2 ≤ n} {π₁ π₂ : ProjObj (D2nPA n hn)}
    (e : MatIso [π₁] [π₂]) (i : D2nLabel n) :
    d2nMult n hn π₁ i = d2nMult n hn π₂ i :=
  ((projHomEquivMatHom (d2nObj n hn i) π₁).trans ((e.postCompEquiv (C := [d2nObj n hn i])).trans
    (projHomEquivMatHom (d2nObj n hn i) π₂).symm)).finrank_eq

/-- If `[π] ≅ l.map (d2nObj n hn)`, then `d2nMult n hn π i = l.count i`. -/
lemma d2nMult_of_matIso {n : ℕ} {hn : 2 ≤ n} {π : ProjObj (D2nPA n hn)} {l : List (D2nLabel n)}
    (e : MatIso [π] (l.map (d2nObj n hn))) (i : D2nLabel n) :
    d2nMult n hn π i = l.count i := by
  unfold d2nMult
  have eqv : ProjHom (d2nObj n hn i) π ≃ₗ[ℂ] MatHom [d2nObj n hn i] (l.map (d2nObj n hn)) :=
    (projHomEquivMatHom (d2nObj n hn i) π).trans (e.postCompEquiv (C := [d2nObj n hn i]))
  rw [eqv.finrank_eq]
  exact finrank_matHom_obj_list (isMinimalProj_d2nObj n hn)
    (fun h ↦ d2nObj_orthogonal n hn h) i l

/-- Swap isomorphism `[a, b] ≅ [b, a]` in `Mat(C_P)`. -/
private def matIsoSwap {P : UnshadedPlanarAlgebra} (a b : ProjObj P) : MatIso [a, b] [b, a] :=
  let swapHom (x y : ProjObj P) : MatHom [x, y] [y, x] := fun i j ↦
    match i, j with
    | ⟨0, _⟩, ⟨1, _⟩ => ProjHom.id x
    | ⟨1, _⟩, ⟨0, _⟩ => ProjHom.id y
    | ⟨0, _⟩, ⟨0, _⟩ => 0
    | ⟨1, _⟩, ⟨1, _⟩ => 0
  have hcomp : ∀ x y : ProjObj P,
      MatHom.comp (swapHom x y) (swapHom y x) = MatHom.id [x, y] := by
    intro x y
    funext i k
    rcases i with ⟨_ | _ | i, hi⟩
    · rcases k with ⟨_ | _ | k, hk⟩
      · rw [MatHom.comp_apply, MatHom.id_apply, dite_eq_left rfl, ProjHom.eqCast_rfl]
        change (∑ j : Fin 2, _) = ProjHom.id x -- composite entry as a sum over `Fin 2`
        rw [Fin.sum_univ_two]
        -- the two summands, with entries of `MatHom.id` and `0`
        change ProjHom.comp (0 : ProjHom x y) (0 : ProjHom y x) +
          ProjHom.comp (ProjHom.id x) (ProjHom.id x) = ProjHom.id x
        rw [ProjHom.comp_zero_left, zero_add, ProjHom.id_comp]
      · have hne : (⟨0, hi⟩ : Fin [x, y].length) ≠ ⟨1, hk⟩ := fun h ↦ by
          have := congrArg Fin.val h; simp at this
        rw [MatHom.comp_apply, MatHom.id_apply, dite_eq_right hne]
        change (∑ j : Fin 2, _) = 0 -- composite entry as a sum over `Fin 2`
        rw [Fin.sum_univ_two]
        -- the two summands, with entries of `MatHom.id` and `0`
        change ProjHom.comp (0 : ProjHom x y) (ProjHom.id y) +
          ProjHom.comp (ProjHom.id x) (0 : ProjHom x y) = 0
        rw [ProjHom.comp_zero_left, ProjHom.comp_zero_right, add_zero]
      · simp only [List.length_cons, List.length_nil] at hk; omega
    · rcases k with ⟨_ | _ | k, hk⟩
      · have hne : (⟨1, hi⟩ : Fin [x, y].length) ≠ ⟨0, hk⟩ := fun h ↦ by
          have := congrArg Fin.val h; simp at this
        rw [MatHom.comp_apply, MatHom.id_apply, dite_eq_right hne]
        change (∑ j : Fin 2, _) = 0 -- composite entry as a sum over `Fin 2`
        rw [Fin.sum_univ_two]
        -- the two summands, with entries of `MatHom.id` and `0`
        change ProjHom.comp (ProjHom.id y) (0 : ProjHom y x) +
          ProjHom.comp (0 : ProjHom y x) (ProjHom.id x) = 0
        rw [ProjHom.comp_zero_right, ProjHom.comp_zero_left, add_zero]
      · rw [MatHom.comp_apply, MatHom.id_apply, dite_eq_left rfl, ProjHom.eqCast_rfl]
        change (∑ j : Fin 2, _) = ProjHom.id y -- composite entry as a sum over `Fin 2`
        rw [Fin.sum_univ_two]
        -- the two summands, with entries of `MatHom.id` and `0`
        change ProjHom.comp (ProjHom.id y) (ProjHom.id y) +
          ProjHom.comp (0 : ProjHom y x) (0 : ProjHom x y) = ProjHom.id y
        rw [ProjHom.comp_zero_left, add_zero, ProjHom.id_comp]
      · simp only [List.length_cons, List.length_nil] at hk; omega
    · simp only [List.length_cons, List.length_nil] at hi; omega
  ⟨swapHom a b, swapHom b a, hcomp a b, hcomp b a⟩

/-- A permutation of lists induces a `MatIso` in `Mat(C_P)`. -/
private lemma matIso_of_perm {P : UnshadedPlanarAlgebra} {A B : MatObj P} (h : A.Perm B) :
    Nonempty (MatIso A B) := by
  induction h with
  | nil => exact ⟨MatIso.refl []⟩
  | cons x _ ih => rcases ih with ⟨e⟩; exact ⟨MatIso.append (MatIso.refl [x]) e⟩
  | swap x y l => exact ⟨MatIso.append (matIsoSwap y x) (MatIso.refl l)⟩
  | trans _ _ ih1 ih2 => rcases ih1 with ⟨e1⟩; rcases ih2 with ⟨e2⟩; exact ⟨e1.trans e2⟩

/-- **Semisimple decomposition criterion**: `[π] ≅ l.map (d2nObj n hn)` in `Mat(C_{D_{2n}})`
if and only if `d2nMult n hn π i = l.count i` for every minimal projection label `i`. -/
theorem matIso_iff_d2nMult_eq (n : ℕ) (hn : 2 ≤ n) (π : ProjObj (D2nPA n hn))
    (l : List (D2nLabel n)) :
    Nonempty (MatIso [π] (l.map (d2nObj n hn))) ↔ ∀ i, d2nMult n hn π i = l.count i := by
  constructor
  · rintro ⟨e⟩ i; exact d2nMult_of_matIso e i
  · intro hmult
    rcases (d2nPA_isSemisimple n hn).proj_decomposes π with ⟨l₀, ⟨e₀⟩⟩
    have hperm : l₀.Perm l := List.perm_iff_count.mpr fun i ↦ by
      rw [← d2nMult_of_matIso e₀ i, hmult i]
    rcases matIso_of_perm (hperm.map (d2nObj n hn)) with ⟨ep⟩
    exact ⟨e₀.trans ep⟩

/-- Two projections in `C_{D_{2n}}` are isomorphic in `Mat(C_{D_{2n}})` iff they have the same
multiplicities for all minimal projections. -/
theorem matIso_proj_iff_d2nMult_eq (n : ℕ) (hn : 2 ≤ n) (π₁ π₂ : ProjObj (D2nPA n hn)) :
    Nonempty (MatIso [π₁] [π₂]) ↔ ∀ i, d2nMult n hn π₁ i = d2nMult n hn π₂ i := by
  constructor
  · rintro ⟨e⟩ i; exact d2nMult_congr e i
  · intro h
    rcases (d2nPA_isSemisimple n hn).proj_decomposes π₁ with ⟨l, ⟨e₁⟩⟩
    have h₂ : ∀ i, d2nMult n hn π₂ i = l.count i := fun i ↦ by
      rw [← h i, d2nMult_of_matIso e₁ i]
    rcases (matIso_iff_d2nMult_eq n hn π₂ l).mpr h₂ with ⟨e₂⟩
    exact ⟨e₁.trans e₂.symm⟩

/-! ### Part 2: Structural Identities for `d2nMult` -/

/-- Left-whiskering a matrix morphism by a single projection `σ`. -/
private def matHomWhiskerLeft {P : UnshadedPlanarAlgebra} (σ : ProjObj P) {A B : MatObj P}
    (f : MatHom A B) : MatHom (A.map (σ.tensor ·)) (B.map (σ.tensor ·)) := fun i j ↦
  ProjHom.eqCast
    (by simp : (A.map (σ.tensor ·)).get i = σ.tensor (A.get ⟨i.val, by simpa using i.isLt⟩)).symm
    (by simp : (B.map (σ.tensor ·)).get j = σ.tensor (B.get ⟨j.val, by simpa using j.isLt⟩)).symm
    (ProjHom.tensor (ProjHom.id σ)
      (f ⟨i.val, by simpa using i.isLt⟩ ⟨j.val, by simpa using j.isLt⟩))

private lemma matHomWhiskerLeft_id {P : UnshadedPlanarAlgebra} (σ : ProjObj P) (A : MatObj P) :
    matHomWhiskerLeft σ (MatHom.id A) = MatHom.id (A.map (σ.tensor ·)) := by
  funext i j
  dsimp only [matHomWhiskerLeft]
  rw [MatHom.id_apply, MatHom.id_apply]
  by_cases h : i = j
  · subst h
    rw [dite_eq_left rfl, dite_eq_left rfl, ProjHom.eqCast_rfl, ProjHom.eqCast_rfl]
    have hget : (A.map (σ.tensor ·)).get i = σ.tensor (A.get ⟨i.val, by simpa using i.isLt⟩) := by
      simp
    have haux : ∀ {π₁ π₂ : ProjObj P} (heq : σ.tensor π₁ = π₂),
        ProjHom.eqCast heq heq (ProjHom.tensor (ProjHom.id σ) (ProjHom.id π₁)) =
          ProjHom.id π₂ := by
      intro π₁ π₂ heq; subst heq
      apply ProjHom.ext
      rw [ProjHom.eqCast_rfl, ProjHom.tensor_val, ProjHom.id_val, ProjHom.id_val, ProjHom.id_val]
      rfl
    exact haux hget.symm
  · have hne : (⟨i.val, by simpa using i.isLt⟩ : Fin A.length) ≠
        ⟨j.val, by simpa using j.isLt⟩ := fun heq ↦
      h (Fin.ext (by simpa using congrArg Fin.val heq))
    rw [dite_eq_right h, dite_eq_right hne]
    let π₁ := A.get ⟨i.val, by simpa using i.isLt⟩
    let π₂ := A.get ⟨j.val, by simpa using j.isLt⟩
    have hz : ProjHom.tensor (ProjHom.id σ) (0 : ProjHom π₁ π₂) = 0 := by
      apply ProjHom.ext
      rw [ProjHom.tensor_val]
      exact P.tensor_zero_right _
    rw [hz, ProjHom.eqCast_zero]

private lemma matHomWhiskerLeft_comp {P : UnshadedPlanarAlgebra} (σ : ProjObj P)
    {A B C : MatObj P} (f : MatHom A B) (g : MatHom B C) :
    MatHom.comp (matHomWhiskerLeft σ f) (matHomWhiskerLeft σ g) =
      matHomWhiskerLeft σ (MatHom.comp f g) := by
  funext i k
  rw [MatHom.comp_apply]
  dsimp only [matHomWhiskerLeft]
  rw [MatHom.comp_apply]
  have h1 : ∀ {π₁ π₂ π₃ π₁' π₂' π₃' : ProjObj P}
      (h₁ : π₁ = π₁') (h₂ : π₂ = π₂') (h₃ : π₃ = π₃')
      (u : ProjHom π₁ π₂) (v : ProjHom π₂ π₃),
      ProjHom.comp (ProjHom.eqCast h₁ h₂ u) (ProjHom.eqCast h₂ h₃ v) =
        ProjHom.eqCast h₁ h₃ (ProjHom.comp u v) := by
    intro π₁ π₂ π₃ π₁' π₂' π₃' h₁ h₂ h₃ u v
    subst h₁; subst h₂; subst h₃
    rw [ProjHom.eqCast_rfl, ProjHom.eqCast_rfl, ProjHom.eqCast_rfl]
  have hgetA : σ.tensor (A.get ⟨i.val, by simpa using i.isLt⟩) = (A.map (σ.tensor ·)).get i := by
    simp
  have hgetB : ∀ j : Fin (B.map (σ.tensor ·)).length,
      σ.tensor (B.get ⟨j.val, by simpa using j.isLt⟩) = (B.map (σ.tensor ·)).get j := by
    intro j; simp
  have hgetC : σ.tensor (C.get ⟨k.val, by simpa using k.isLt⟩) = (C.map (σ.tensor ·)).get k := by
    simp
  have hterm : ∀ j : Fin (B.map (σ.tensor ·)).length,
      ProjHom.comp
        (ProjHom.eqCast hgetA (hgetB j) (ProjHom.tensor (ProjHom.id σ)
          (f ⟨i.val, by simpa using i.isLt⟩ ⟨j.val, by simpa using j.isLt⟩)))
        (ProjHom.eqCast (hgetB j) hgetC (ProjHom.tensor (ProjHom.id σ)
          (g ⟨j.val, by simpa using j.isLt⟩ ⟨k.val, by simpa using k.isLt⟩))) =
      ProjHom.eqCast hgetA hgetC (ProjHom.tensor (ProjHom.id σ)
        (ProjHom.comp (f ⟨i.val, by simpa using i.isLt⟩ ⟨j.val, by simpa using j.isLt⟩)
          (g ⟨j.val, by simpa using j.isLt⟩ ⟨k.val, by simpa using k.isLt⟩))) := by
    intro j
    rw [h1]
    congr 1
    apply ProjHom.ext
    rw [ProjHom.comp_val, ProjHom.tensor_val, ProjHom.tensor_val, ProjHom.tensor_val,
      ProjHom.comp_val, ProjHom.id_val]
    -- `ProjHom.id σ` has underlying morphism `σ.proj`
    change P.comp (P.tensor σ.proj _) (P.tensor σ.proj _) = P.tensor σ.proj (P.comp _ _)
    rw [P.tensor_comp, σ.idem]
  simp_rw [hterm]
  rw [← ProjHom.eqCast_sum]
  congr 1
  have hsum : (∑ j : Fin (B.map (σ.tensor ·)).length,
        ProjHom.tensor (ProjHom.id σ)
          (ProjHom.comp (f ⟨i.val, by simpa using i.isLt⟩ ⟨j.val, by simpa using j.isLt⟩)
            (g ⟨j.val, by simpa using j.isLt⟩ ⟨k.val, by simpa using k.isLt⟩))) =
      ∑ j : Fin B.length,
        ProjHom.tensor (ProjHom.id σ)
          (ProjHom.comp (f ⟨i.val, by simpa using i.isLt⟩ j)
            (g j ⟨k.val, by simpa using k.isLt⟩)) :=
    Fintype.sum_equiv (finCongr (List.length_map ..)) _ _ (fun _ ↦ rfl)
  rw [hsum]
  apply ProjHom.ext
  rw [Submodule.coe_sum, ProjHom.tensor_val, Submodule.coe_sum]
  simp_rw [ProjHom.tensor_val, ProjHom.id_val]
  symm
  let u : Fin B.length → P.Hom (A.get ⟨i.val, by simpa using i.isLt⟩).strands
      (C.get ⟨k.val, by simpa using k.isLt⟩).strands := fun j ↦
    (ProjHom.comp (f ⟨i.val, by simpa using i.isLt⟩ j) (g j ⟨k.val, by simpa using k.isLt⟩)).val
  -- the summands are the abbreviations `u j`
  change P.tensor σ.proj (∑ j : Fin B.length, u j) = ∑ j : Fin B.length, P.tensor σ.proj (u j)
  induction (Finset.univ : Finset (Fin B.length)) using Finset.cons_induction with
  | empty => simp only [Finset.sum_empty, P.tensor_zero_right]
  | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, P.tensor_add_right, ih]

/-- Left-whiskering a `MatIso` by a projection `σ`. -/
private def matIsoWhiskerLeft {P : UnshadedPlanarAlgebra} (σ : ProjObj P) {A B : MatObj P}
    (e : MatIso A B) : MatIso (A.map (σ.tensor ·)) (B.map (σ.tensor ·)) where
  hom := matHomWhiskerLeft σ e.hom
  inv := matHomWhiskerLeft σ e.inv
  hom_inv := by rw [matHomWhiskerLeft_comp, e.hom_inv, matHomWhiskerLeft_id]
  inv_hom := by rw [matHomWhiskerLeft_comp, e.inv_hom, matHomWhiskerLeft_id]

/-- General `castHom`-induced isomorphism `[π₁] ≅ [π₂]` when `π₁.strands = π₂.strands`
and `P.castHom h h π₁.proj = π₂.proj`. -/
private def matIsoOfCastHom {P : UnshadedPlanarAlgebra} {π₁ π₂ : ProjObj P}
    (h : π₁.strands = π₂.strands) (hp : P.castHom h h π₁.proj = π₂.proj) :
    MatIso [π₁] [π₂] :=
  let f : ProjHom π₁ π₂ :=
    ⟨P.castHom rfl h π₁.proj, ProjHom.mem_iff.mpr ⟨by
        rw [P.castHom_comp_right, π₁.idem],
      by
        rw [← hp, P.castHom_comp rfl h h, π₁.idem]⟩⟩
  let g : ProjHom π₂ π₁ :=
    ⟨P.castHom h rfl π₁.proj, ProjHom.mem_iff.mpr ⟨by
        rw [← hp, P.castHom_comp h h rfl, π₁.idem],
      by
        rw [P.castHom_comp_left, π₁.idem]⟩⟩
  MatIso.ofProj f g
    (ProjHom.ext (by
      rw [ProjHom.comp_val, ProjHom.id_val]
      -- `f`, `g` are casts of `π₁.proj`
      change P.comp (P.castHom rfl h π₁.proj) (P.castHom h rfl π₁.proj) = π₁.proj
      rw [P.castHom_comp rfl h rfl, P.castHom_rfl, π₁.idem]))
    (ProjHom.ext (by
      rw [ProjHom.comp_val, ProjHom.id_val]
      -- `g`, `f` are casts of `π₁.proj`
      change P.comp (P.castHom h rfl π₁.proj) (P.castHom rfl h π₁.proj) = π₂.proj
      rw [P.castHom_comp h rfl h, π₁.idem, hp]))

/-- Associativity isomorphism `[(π₁ ⊗ π₂) ⊗ π₃] ≅ [π₁ ⊗ (π₂ ⊗ π₃)]` in `Mat(C_P)`. -/
private def matIsoTensorAssoc {P : UnshadedPlanarAlgebra} (π₁ π₂ π₃ : ProjObj P) :
    MatIso [(π₁.tensor π₂).tensor π₃] [π₁.tensor (π₂.tensor π₃)] :=
  matIsoOfCastHom (Nat.add_assoc π₁.strands π₂.strands π₃.strands)
    (P.tensor_assoc_castHom π₁.proj π₂.proj π₃.proj)

/-- Duality reverses tensor products: `[(π₁ ⊗ π₂).dual] ≅ [π₂.dual ⊗ π₁.dual]`. -/
private def matIsoDualTensor {P : UnshadedPlanarAlgebra} (π₁ π₂ : ProjObj P) :
    MatIso [(π₁.tensor π₂).dual] [π₂.dual.tensor π₁.dual] :=
  (matIsoOfCastHom (Nat.add_comm π₂.strands π₁.strands)
    (P.rightMate_tensor π₁.proj π₂.proj).symm).symm

/-- Right unitality: `[π ⊗ unit] ≅ [π]`. -/
private def matIsoTensorUnitRight {P : UnshadedPlanarAlgebra} (π : ProjObj P) :
    MatIso [π.tensor (ProjObj.unit P)] [π] :=
  matIsoOfCastHom (Nat.add_zero π.strands) (by
    -- the unit projection is `P.id 0` and `Nat.add_zero` is `rfl`
    change P.castHom rfl rfl (P.tensor π.proj (P.id 0)) = π.proj
    rw [P.castHom_rfl, P.tensor_id_right])

/-- Left unitality: `[unit ⊗ π] ≅ [π]`. -/
noncomputable def matIsoTensorUnitLeft {P : UnshadedPlanarAlgebra} (π : ProjObj P) :
    MatIso [(ProjObj.unit P).tensor π] [π] :=
  matIsoOfCastHom (Nat.zero_add π.strands) (P.tensor_id_left_castHom π.proj)

lemma d2nObj_jw_zero (n : ℕ) (hn : 2 ≤ n) :
    d2nObj n hn (.jw ⟨0, by omega⟩) = ProjObj.unit (D2nPA n hn) := by
  dsimp only [d2nObj, ProjObj.unit]; congr 1; exact (D2nPA n hn).jwPA_zero n

private lemma d2nObj_jw_one (n : ℕ) (hn : 2 ≤ n) :
    d2nObj n hn (.jw ⟨1, by omega⟩) = ProjObj.X (D2nPA n hn) := by
  dsimp only [d2nObj, ProjObj.X]; congr 1; exact (D2nPA n hn).jwPA_one n

private lemma projObj_X_dual (P : UnshadedPlanarAlgebra) :
    (ProjObj.X P).dual = ProjObj.X P := by
  dsimp only [ProjObj.X, ProjObj.dual]; congr 1; exact P.rightMate_id 1

/-- `dim_ℂ Hom(d2nObj a, d2nObj i) = if a = i then 1 else 0`. -/
lemma d2nMult_obj (n : ℕ) (hn : 2 ≤ n) (a i : D2nLabel n) :
    d2nMult n hn (d2nObj n hn a) i = if a = i then 1 else 0 := by
  have h := d2nMult_of_matIso (MatIso.refl [d2nObj n hn a]) (l := [a]) i
  rw [h, List.count_singleton]
  by_cases hai : a = i
  · subst hai; simp only [beq_self_eq_true, ↓reduceIte]
  · have hbeq : (a == i) = false := beq_eq_false_iff_ne.mpr hai
    simp only [hai, hbeq, Bool.false_eq_true, ↓reduceIte]

/-- `Hom(π, d2nObj i)` has the same dimension as `Hom(d2nObj i, π)`. -/
lemma finrank_projHom_to_obj (n : ℕ) (hn : 2 ≤ n) (π : ProjObj (D2nPA n hn)) (i : D2nLabel n) :
    Module.finrank ℂ (ProjHom π (d2nObj n hn i)) = d2nMult n hn π i := by
  rcases (d2nPA_isSemisimple n hn).proj_decomposes π with ⟨l, ⟨e⟩⟩
  rw [d2nMult_of_matIso e i]
  have eqv := (projHomEquivMatHom π (d2nObj n hn i)).trans
    ((e.preCompEquiv (C := [d2nObj n hn i])).trans
      (matHomFromPi (d2nObj n hn) l (d2nObj n hn i)))
  rw [eqv.finrank_eq]
  have hfin : ∀ k : Fin l.length,
      Module.Finite ℂ (ProjHom (d2nObj n hn (l.get k)) (d2nObj n hn i)) := by
    intro k
    by_cases hki : l.get k = i
    · rw [hki]; exact Module.finite_of_finrank_pos (by rw [isMinimalProj_d2nObj n hn i]; omega)
    · have := d2nObj_orthogonal n hn hki; infer_instance
  rw [Module.finrank_pi_fintype]
  have hterm : ∀ k : Fin l.length,
      Module.finrank ℂ (ProjHom (d2nObj n hn (l.get k)) (d2nObj n hn i)) =
        if l.get k = i then 1 else 0 := by
    intro k
    split_ifs with hki
    · rw [hki]; exact isMinimalProj_d2nObj n hn i
    · have := d2nObj_orthogonal n hn hki; exact Module.finrank_zero_of_subsingleton
  simp_rw [hterm]
  rw [Finset.sum_boole, Nat.cast_id]
  exact list_count_fin l i

/-- For any `π`, `d2nMult π.dual i = d2nMult π (i.dual n)`. -/
lemma d2nMult_dual (n : ℕ) (hn : 2 ≤ n) (π : ProjObj (D2nPA n hn)) (i : D2nLabel n) :
    d2nMult n hn π.dual i = d2nMult n hn π (i.dual n) := by
  unfold d2nMult
  rw [(ProjHom.dualEquiv (d2nObj n hn i) π.dual).finrank_eq]
  have hπ : π.dual.dual = π := by
    cases π with | mk s p hp =>
    dsimp only [ProjObj.dual]; congr 1; exact (D2nPA n hn).rightMate_rightMate p
  rw [hπ, d2nObj_dual n hn i]
  exact finrank_projHom_to_obj n hn π (i.dual n)

/-- Associativity for `d2nMult`. -/
lemma d2nMult_tensor_assoc (n : ℕ) (hn : 2 ≤ n) (π₁ π₂ π₃ : ProjObj (D2nPA n hn))
    (i : D2nLabel n) :
    d2nMult n hn ((π₁.tensor π₂).tensor π₃) i = d2nMult n hn (π₁.tensor (π₂.tensor π₃)) i :=
  d2nMult_congr (matIsoTensorAssoc π₁ π₂ π₃) i

/-- Duality reversal on tensor products for `d2nMult`. -/
lemma d2nMult_tensor_dual (n : ℕ) (hn : 2 ≤ n) (π₁ π₂ : ProjObj (D2nPA n hn)) (i : D2nLabel n) :
    d2nMult n hn (π₁.tensor π₂) i = d2nMult n hn (π₂.dual.tensor π₁.dual) (i.dual n) := by
  rw [← d2nMult_congr (matIsoDualTensor π₁ π₂) (i.dual n), d2nMult_dual]
  have hinv : (i.dual n).dual n = i := by
    cases i <;> simp only [D2nLabel.dual] <;> split_ifs <;> rfl
  rw [hinv]

/-- Frobenius reciprocity for `d2nMult`:
`d2nMult (a ⊗ b) c = d2nMult (c ⊗ b.dual) a`. -/
lemma d2nMult_frobenius (n : ℕ) (hn : 2 ≤ n) (a b c : D2nLabel n) :
    d2nMult n hn ((d2nObj n hn a).tensor (d2nObj n hn b)) c =
      d2nMult n hn ((d2nObj n hn c).tensor (d2nObj n hn (b.dual n))) a := by
  rw [← finrank_projHom_to_obj,
    (ProjHom.tensorRightEquiv (d2nObj n hn a) (d2nObj n hn b) (d2nObj n hn c)).finrank_eq,
    d2nObj_dual n hn b]
  rfl

/-- Additivity of `d2nMult (π₁ ⊗ ·)` over direct sum decompositions of `π₂`. -/
lemma d2nMult_tensor_right_sum {n : ℕ} {hn : 2 ≤ n} (π₁ π₂ : ProjObj (D2nPA n hn))
    {l : List (D2nLabel n)} (e : MatIso [π₂] (l.map (d2nObj n hn))) (i : D2nLabel n) :
    d2nMult n hn (π₁.tensor π₂) i =
      (l.map (fun x ↦ d2nMult n hn (π₁.tensor (d2nObj n hn x)) i)).sum := by
  unfold d2nMult
  have ew : MatIso [π₁.tensor π₂] (l.map (fun x ↦ π₁.tensor (d2nObj n hn x))) := by
    have hm : l.map (fun x ↦ π₁.tensor (d2nObj n hn x)) =
        (l.map (d2nObj n hn)).map (π₁.tensor ·) := by simp only [List.map_map, Function.comp_def]
    rw [hm]; exact matIsoWhiskerLeft π₁ e
  have eqv := (projHomEquivMatHom (d2nObj n hn i) (π₁.tensor π₂)).trans
    ((ew.postCompEquiv (C := [d2nObj n hn i])).trans
      (matHomToPi (d2nObj n hn i) (fun x ↦ π₁.tensor (d2nObj n hn x)) l))
  have hfin : ∀ k : Fin l.length,
      Module.Finite ℂ (ProjHom (d2nObj n hn i) (π₁.tensor (d2nObj n hn (l.get k)))) := fun k ↦
    finite_projHom_obj n hn i _
  rw [eqv.finrank_eq, Module.finrank_pi_fintype]
  exact list_sum_fin l
    (fun x ↦ Module.finrank ℂ (ProjHom (d2nObj n hn i) (π₁.tensor (d2nObj n hn x))))

/-- Additivity of `d2nMult (· ⊗ π₂)` over direct sum decompositions of `π₁`. -/
lemma d2nMult_tensor_left_sum {n : ℕ} {hn : 2 ≤ n} (π₁ π₂ : ProjObj (D2nPA n hn))
    {l : List (D2nLabel n)} (e : MatIso [π₁] (l.map (d2nObj n hn))) (i : D2nLabel n) :
    d2nMult n hn (π₁.tensor π₂) i =
      (l.map (fun x ↦ d2nMult n hn ((d2nObj n hn x).tensor π₂) i)).sum := by
  unfold d2nMult
  have ew : MatIso [π₁.tensor π₂] (l.map (fun x ↦ (d2nObj n hn x).tensor π₂)) := by
    have hm : l.map (fun x ↦ (d2nObj n hn x).tensor π₂) =
        (l.map (d2nObj n hn)).map (·.tensor π₂) := by simp only [List.map_map, Function.comp_def]
    rw [hm]; exact e.whiskerRight π₂
  have eqv := (projHomEquivMatHom (d2nObj n hn i) (π₁.tensor π₂)).trans
    ((ew.postCompEquiv (C := [d2nObj n hn i])).trans
      (matHomToPi (d2nObj n hn i) (fun x ↦ (d2nObj n hn x).tensor π₂) l))
  have hfin : ∀ k : Fin l.length,
      Module.Finite ℂ (ProjHom (d2nObj n hn i) ((d2nObj n hn (l.get k)).tensor π₂)) := fun k ↦
    finite_projHom_obj n hn i _
  rw [eqv.finrank_eq, Module.finrank_pi_fintype]
  exact list_sum_fin l
    (fun x ↦ Module.finrank ℂ (ProjHom (d2nObj n hn i) ((d2nObj n hn x).tensor π₂)))

/-- Step relation for tensoring on the right by `X = f^{(1)}`:
`d2nMult (π ⊗ X) i = ∑_{r ∈ d2nNeighbors i} d2nMult π r`. -/
lemma d2nMult_tensor_X (n : ℕ) (hn : 2 ≤ n) (π : ProjObj (D2nPA n hn)) (i : D2nLabel n) :
    d2nMult n hn (π.tensor (ProjObj.X (D2nPA n hn))) i =
      ((d2nNeighbors n hn i).map (d2nMult n hn π)).sum := by
  unfold d2nMult
  have hX : (ProjObj.X (D2nPA n hn)).dual = ProjObj.X (D2nPA n hn) := projObj_X_dual (D2nPA n hn)
  have h1 : ProjHom (d2nObj n hn i) (π.tensor (ProjObj.X (D2nPA n hn))) ≃ₗ[ℂ]
      ProjHom ((d2nObj n hn i).tensor (ProjObj.X (D2nPA n hn))) π := by
    have e := (ProjHom.tensorRightEquiv (d2nObj n hn i) (ProjObj.X (D2nPA n hn)) π).symm
    rw [hX] at e
    exact e
  let l := d2nNeighbors n hn i
  have eqv := h1.trans ((projHomEquivMatHom _ π).trans
    (((matIsoD2nObjTensorX n hn i).preCompEquiv (C := [π])).trans
      (matHomFromPi (d2nObj n hn) l π)))
  have hfin : ∀ k : Fin l.length, Module.Finite ℂ (ProjHom (d2nObj n hn (l.get k)) π) := fun k ↦
    finite_projHom_obj n hn (l.get k) π
  rw [eqv.finrank_eq, Module.finrank_pi_fintype]
  exact list_sum_fin l (fun r ↦ Module.finrank ℂ (ProjHom (d2nObj n hn r) π))

/-- Master 2-step recurrence for tensoring any projection `π` with `f^{(k)}` (`1 ≤ k < 2n - 3`). -/
lemma d2nMult_tensor_jw_step (n : ℕ) (hn : 2 ≤ n) (π : ProjObj (D2nPA n hn))
    (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k + 1 < 2 * n - 2) (i : D2nLabel n) :
    d2nMult n hn (π.tensor (d2nObj n hn (.jw ⟨k - 1, by omega⟩))) i +
      d2nMult n hn (π.tensor (d2nObj n hn (.jw ⟨k + 1, hk2⟩))) i =
    ((d2nNeighbors n hn i).map
      (d2nMult n hn (π.tensor (d2nObj n hn (.jw ⟨k, by omega⟩))))).sum := by
  rw [← d2nMult_tensor_X n hn (π.tensor (d2nObj n hn (.jw ⟨k, by omega⟩))) i,
    d2nMult_tensor_assoc]
  have e := matIsoJwTensorX n hn k hk1 (by omega)
  have hsum := d2nMult_tensor_right_sum π
    ((d2nObj n hn (.jw ⟨k, by omega⟩)).tensor (ProjObj.X (D2nPA n hn)))
    (l := [.jw ⟨k - 1, by omega⟩, .jw ⟨k + 1, hk2⟩]) e i
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hsum
  exact hsum.symm

/-- Base case `k = 0`: `d2nMult (π ⊗ f^{(0)}) i = d2nMult π i`. -/
lemma d2nMult_tensor_jw_zero (n : ℕ) (hn : 2 ≤ n) (π : ProjObj (D2nPA n hn)) (i : D2nLabel n) :
    d2nMult n hn (π.tensor (d2nObj n hn (.jw ⟨0, by omega⟩))) i = d2nMult n hn π i := by
  rw [d2nObj_jw_zero]; exact d2nMult_congr (matIsoTensorUnitRight π) i

/-- Base case `k = 1`: `d2nMult (π ⊗ f^{(1)}) i = ∑_{r ∈ d2nNeighbors i} d2nMult π r`. -/
lemma d2nMult_tensor_jw_one (n : ℕ) (hn : 2 ≤ n) (π : ProjObj (D2nPA n hn)) (i : D2nLabel n) :
    d2nMult n hn (π.tensor (d2nObj n hn (.jw ⟨1, by omega⟩))) i =
      ((d2nNeighbors n hn i).map (d2nMult n hn π)).sum := by
  rw [d2nObj_jw_one]; exact d2nMult_tensor_X n hn π i

/-- General 2-step induction principle for `k ↦ d2nMult (π ⊗ f^{(k)}) i`. -/
lemma d2nMult_tensor_jw_eq_of_rec (n : ℕ) (hn : 2 ≤ n) (π : ProjObj (D2nPA n hn))
    (F : ℕ → D2nLabel n → ℕ)
    (h0 : ∀ i, d2nMult n hn π i = F 0 i)
    (h1 : ∀ i, ((d2nNeighbors n hn i).map (d2nMult n hn π)).sum = F 1 i)
    (hstep : ∀ (k : ℕ), 1 ≤ k → k + 1 < 2 * n - 2 → ∀ i : D2nLabel n,
      F (k - 1) i + F (k + 1) i = ((d2nNeighbors n hn i).map (F k)).sum) :
    ∀ (k : ℕ) (hk : k < 2 * n - 2) (i : D2nLabel n),
      d2nMult n hn (π.tensor (d2nObj n hn (.jw ⟨k, hk⟩))) i = F k i := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hk i
    match k with
    | 0 => rw [d2nMult_tensor_jw_zero]; exact h0 i
    | 1 => rw [d2nMult_tensor_jw_one]; exact h1 i
    | m + 2 =>
      have hm1 : 1 ≤ m + 1 := by omega
      have hrec := d2nMult_tensor_jw_step n hn π (m + 1) hm1 hk i
      have hFrec := hstep (m + 1) hm1 hk i
      have hprev := ih m (by omega) (by omega) i
      have hcur : ∀ r, d2nMult n hn (π.tensor (d2nObj n hn (.jw ⟨m + 1, by omega⟩))) r =
          F (m + 1) r := fun r ↦ ih (m + 1) (by omega) (by omega) r
      simp only [Nat.add_sub_cancel] at hrec hFrec
      rw [hprev] at hrec
      have hmap : (d2nNeighbors n hn i).map
            (d2nMult n hn (π.tensor (d2nObj n hn (.jw ⟨m + 1, by omega⟩)))) =
          (d2nNeighbors n hn i).map (F (m + 1)) := List.map_congr_left fun r _ ↦ hcur r
      rw [hmap] at hrec
      have hrec' : F m i + d2nMult n hn (π.tensor (d2nObj n hn (.jw ⟨m + 2, hk⟩))) i =
          ((d2nNeighbors n hn i).map (F (m + 1))).sum := hrec
      have hFrec' : F m i + F (m + 2) i = ((d2nNeighbors n hn i).map (F (m + 1))).sum := hFrec
      omega


end Papers.arxiv_0808_0764
