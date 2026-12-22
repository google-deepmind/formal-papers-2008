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

public import Papers.arxiv_0808_0764.D2nTensorX

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# Section 4.1 (Part 3): Semisimplicity and Principal Graph $D_{2n}$ (Theorem 4.7)

This module proves Theorem 4.7 from Section 4.1 (`sec:category`) of Morrison, Peters, and Snyder,
*Skein theory for the $D_{2n}$ planar algebras* (`arXiv:0808.0764v4`):

* `d2nPA_id_decomposes`: every `m`-strand identity decomposes into minimal projections.
* `isSemisimplePA_of_id_decomposes`: general idempotent splitting in `Mat(C_P)` upgrading
  `id_decomposes` to full semisimplicity.
* **Theorem 4.7**: `D2nPA n hn` is semisimple (`d2nPA_isSemisimple`) with principal graph the
  Dynkin diagram `D_{2n}` (`d2nPA_principalGraphMult`).
-/

public section

namespace Papers.arxiv_0808_0764

open UnshadedPlanarAlgebra

/-! ### Part 3: Theorem 4.7 (Semisimplicity and Principal Graph $D_{2n}$) -/

/-- The list of summands of `(d2nObj n hn l) ⊗ X` in `Mat(C_{D_{2n}})`. -/
@[expose] def d2nNeighbors (n : ℕ) (hn : 2 ≤ n) : D2nLabel n → List (D2nLabel n)
  | .jw ⟨0, _⟩ => [.jw ⟨1, by omega⟩]
  | .jw ⟨k + 1, hk⟩ =>
      if h : k + 1 = 2 * n - 3 then
        [.jw ⟨k, by omega⟩, .P, .Q]
      else
        [.jw ⟨k, by omega⟩, .jw ⟨k + 2, by omega⟩]
  | .P => [.jw ⟨2 * n - 3, by omega⟩]
  | .Q => [.jw ⟨2 * n - 3, by omega⟩]

lemma mem_d2nNeighbors_iff (n : ℕ) (hn : 2 ≤ n) (i j : D2nLabel n) :
    j ∈ d2nNeighbors n hn i ↔ d2nAdj n i j := by
  cases i with
  | jw a =>
    rcases a with ⟨_ | k, hk⟩
    · cases j with
      | jw b =>
        simp only [d2nNeighbors, List.mem_singleton, d2nAdj, D2nLabel.jw.injEq, Fin.ext_iff]
        omega
      | P => simp only [d2nNeighbors, List.mem_singleton, reduceCtorEq, d2nAdj, false_iff]; omega
      | Q => simp only [d2nNeighbors, List.mem_singleton, reduceCtorEq, d2nAdj, false_iff]; omega
    · by_cases htop : k + 1 = 2 * n - 3
      · simp only [d2nNeighbors, dite_eq_left htop, List.mem_cons, List.not_mem_nil, or_false]
        cases j with
        | jw b =>
          simp only [D2nLabel.jw.injEq, Fin.ext_iff, reduceCtorEq, or_false, d2nAdj]
          omega
        | P => simp only [reduceCtorEq, or_false, false_or, d2nAdj, htop]
        | Q => simp only [reduceCtorEq, or_true, d2nAdj, htop]
      · simp only [d2nNeighbors, dite_eq_right htop, List.mem_cons, List.not_mem_nil, or_false]
        cases j with
        | jw b =>
          simp only [D2nLabel.jw.injEq, Fin.ext_iff, d2nAdj]
          omega
        | P => simp only [reduceCtorEq, or_self, d2nAdj, htop]
        | Q => simp only [reduceCtorEq, or_self, d2nAdj, htop]
  | P =>
    cases j with
    | jw b =>
      simp only [d2nNeighbors, List.mem_singleton, D2nLabel.jw.injEq, Fin.ext_iff, d2nAdj]
    | P => simp only [d2nNeighbors, List.mem_singleton, reduceCtorEq, d2nAdj]
    | Q => simp only [d2nNeighbors, List.mem_singleton, reduceCtorEq, d2nAdj]
  | Q =>
    cases j with
    | jw b =>
      simp only [d2nNeighbors, List.mem_singleton, D2nLabel.jw.injEq, Fin.ext_iff, d2nAdj]
    | P => simp only [d2nNeighbors, List.mem_singleton, reduceCtorEq, d2nAdj]
    | Q => simp only [d2nNeighbors, List.mem_singleton, reduceCtorEq, d2nAdj]

lemma nodup_d2nNeighbors (n : ℕ) (hn : 2 ≤ n) (i : D2nLabel n) :
    (d2nNeighbors n hn i).Nodup := by
  cases i with
  | jw a =>
    rcases a with ⟨_ | k, hk⟩
    · simp only [d2nNeighbors, List.nodup_singleton]
    · by_cases htop : k + 1 = 2 * n - 3
      · simp only [d2nNeighbors, dite_eq_left htop, List.nodup_cons, List.mem_cons,
          List.not_mem_nil, reduceCtorEq, or_self, not_false_eq_true, List.nodup_nil, and_self]
      · simp only [d2nNeighbors, dite_eq_right htop, List.nodup_cons, List.mem_singleton,
          D2nLabel.jw.injEq, Fin.ext_iff, List.nodup_nil, List.not_mem_nil, not_false_eq_true,
          and_true]
        omega
  | P => simp only [d2nNeighbors, List.nodup_singleton]
  | Q => simp only [d2nNeighbors, List.nodup_singleton]

private noncomputable def matIsoCast {P : UnshadedPlanarAlgebra} {A₁ A₂ B₁ B₂ : MatObj P}
    (hA : A₁ = A₂) (hB : B₁ = B₂) (e : MatIso A₁ B₁) : MatIso A₂ B₂ :=
  hA ▸ hB ▸ e

private lemma matIsoCast_hom_eq_adj {P : UnshadedPlanarAlgebra} [StarPlanarAlgebra P]
    {A₁ A₂ B₁ B₂ : MatObj P} (hA : A₁ = A₂) (hB : B₁ = B₂) (e : MatIso A₁ B₁)
    (i : Fin A₂.length) (j : Fin B₂.length) (c : ℂ)
    (h : (e.hom (i.cast (congrArg List.length hA.symm))
          (j.cast (congrArg List.length hB.symm))).val =
      c • StarPlanarAlgebra.adj
        (e.inv (j.cast (congrArg List.length hB.symm))
          (i.cast (congrArg List.length hA.symm))).val) :
    ((matIsoCast hA hB e).hom i j).val =
      c • StarPlanarAlgebra.adj ((matIsoCast hA hB e).inv j i).val := by
  subst hA; subst hB; exact h

/-- Single-step tensoring isomorphism `[d2nObj l ⊗ X] ≅ (d2nNeighbors l).map d2nObj`. -/
noncomputable def matIsoD2nObjTensorX (n : ℕ) (hn : 2 ≤ n) :
    (l : D2nLabel n) →
    MatIso [(d2nObj n hn l).tensor (ProjObj.X (D2nPA n hn))]
      ((d2nNeighbors n hn l).map (d2nObj n hn))
  | .jw ⟨0, hk⟩ =>
      matIsoCast
        (by
          congr 1; dsimp only [ProjObj.tensor, ProjObj.X, d2nObj]; congr 1
          rw [(D2nPA n hn).jwPA_zero, (D2nPA n hn).jwPA_one, (D2nPA n hn).tensor_id])
        rfl
        { hom := MatHom.id [d2nObj n hn (.jw ⟨1, by omega⟩)]
          inv := MatHom.id [d2nObj n hn (.jw ⟨1, by omega⟩)]
          hom_inv := MatHom.id_comp _
          inv_hom := MatHom.id_comp _ }
  | .jw ⟨k + 1, hk⟩ =>
      if htop : k + 1 = 2 * n - 3 then
        matIsoCast
          (by
            congr 1; congr 1; congr 1; congr 1
            exact Fin.ext htop.symm)
          (by
            simp only [d2nNeighbors, dite_eq_left htop, List.map_cons, List.map_nil]
            congr 1; congr 1; congr 1; exact Fin.ext (by dsimp only; omega))
          (matIsoJwLastTensorX n hn)
      else
        matIsoCast rfl
          (by
            simp only [d2nNeighbors, dite_eq_right htop, List.map_cons, List.map_nil,
              Nat.add_sub_cancel])
          (matIsoJwTensorX n hn (k + 1) (by omega) (by omega))
  | .P => matIsoPTensorX n hn
  | .Q => matIsoQTensorX n hn

/-- Real quantum dimension (trace) of each minimal projection of `D2nPA n hn`:
`tr(f^{(k)}) = [k + 1]_q` and `tr(P) = tr(Q) = [2n - 1]_q / 2`. -/
@[expose] noncomputable def d2nTraceReal (n : ℕ) : D2nLabel n → ℝ
  | .jw k => qNumReal n (k.val + 1)
  | .P => (2 : ℝ)⁻¹ * qNumReal n (2 * n - 1)
  | .Q => (2 : ℝ)⁻¹ * qNumReal n (2 * n - 1)

lemma d2nTraceReal_pos (n : ℕ) (hn : 2 ≤ n) (i : D2nLabel n) : 0 < d2nTraceReal n i := by
  cases i with
  | jw k => have := k.isLt; exact qNumReal_pos (by omega) (by omega)
  | P => exact mul_pos (by norm_num) (qNumReal_pos (by omega) (by omega))
  | Q => exact mul_pos (by norm_num) (qNumReal_pos (by omega) (by omega))

/-- Value table for the real theta-symbol `θ(p̄, q, X)` (Definition 4.15) of adjacent minimal
projections `p, q` on `D_{2n}`: `tr(f^{(k)})` for `{f^{(k-1)}, f^{(k)}}` and `tr(P) = tr(Q)` for
`{f^{(2n-3)}, P/Q}`. That these are the closed theta diagrams of the chosen trivalent vertices is
`d2nStep_closed_theta`. -/
@[expose] noncomputable def d2nThetaReal (n : ℕ) : D2nLabel n → D2nLabel n → ℝ
  | .jw i, .jw j => if i.val + 1 = j.val then d2nTraceReal n (.jw j) else d2nTraceReal n (.jw i)
  | .jw _, .P => d2nTraceReal n .P
  | .jw _, .Q => d2nTraceReal n .Q
  | .P, .jw _ => d2nTraceReal n .P
  | .Q, .jw _ => d2nTraceReal n .Q
  | _, _ => 0

lemma d2nThetaReal_pos (n : ℕ) (hn : 2 ≤ n) {p q : D2nLabel n} (hadj : d2nAdj n p q) :
    0 < d2nThetaReal n p q := by
  match p, q with
  | .jw _, .jw _ => dsimp only [d2nThetaReal]; split_ifs <;> exact d2nTraceReal_pos n hn _
  | .jw _, .P | .P, .jw _ => exact d2nTraceReal_pos n hn .P
  | .jw _, .Q | .Q, .jw _ => exact d2nTraceReal_pos n hn .Q
  | .P, .P | .P, .Q | .Q, .P | .Q, .Q => exact False.elim hadj

lemma d2nThetaReal_symm (n : ℕ) {p q : D2nLabel n} (hadj : d2nAdj n p q) :
    d2nThetaReal n p q = d2nThetaReal n q p := by
  match p, q with
  | .jw _, .jw _ =>
      dsimp only [d2nAdj] at hadj; dsimp only [d2nThetaReal]
      split_ifs <;> first | rfl | omega
  | .jw _, .P | .P, .jw _ | .jw _, .Q | .Q, .jw _ => rfl
  | .P, .P | .P, .Q | .Q, .P | .Q, .Q => exact False.elim hadj

/-- Key star-compatibility of `matIsoD2nObjTensorX`: for every minimal projection `p` and
every neighbor `q = (d2nNeighbors n hn p).get j`, the forward component `hom 0 j` equals
`(tr(q) / θ(p̄, q, X)) • adj (inv j 0)`. -/
lemma matIso_d2nObj_tensor_X_hom_eq_adj (n : ℕ) (hn : 2 ≤ n) (p : D2nLabel n)
    (j : Fin (d2nNeighbors n hn p).length) :
    let e := matIsoD2nObjTensorX n hn p
    let q := (d2nNeighbors n hn p).get j
    (e.hom ⟨0, by simp⟩ (j.cast (List.length_map _).symm)).val =
      ((d2nTraceReal n q / d2nThetaReal n p q : ℝ) : ℂ) •
        StarPlanarAlgebra.adj (e.inv (j.cast (List.length_map _).symm) ⟨0, by simp⟩).val := by
  have hdiv : ∀ (a b : ℕ), 1 ≤ b → b ≤ 4 * n - 3 →
      ((qNumReal n a / qNumReal n b : ℝ) : ℂ) = qNum n a * Ring.inverse (qNum n b) := by
    intro a b hb1 hb2
    rw [Complex.ofReal_div, ← qNum_eq_ofReal, ← qNum_eq_ofReal, Ring.inverse_eq_inv,
      div_eq_mul_inv]
  have hdelta_ratio : ((qNumReal n (2 * n - 2) /
        ((2 : ℝ)⁻¹ * qNumReal n (2 * n - 1)) : ℝ) : ℂ) = d2nDelta n := by
    have hmid := qNum_middle_ratio hn
    have h1 : qNum n (2 * n - 1) ≠ 0 := qNum_ne_zero (by omega) (by omega)
    have h2 : qNum n (2 * n - 2) ≠ 0 := qNum_ne_zero (by omega) (by omega)
    have hδ : d2nDelta n ≠ 0 := by rw [← qNum_two]; exact qNum_ne_zero (by omega) (by omega)
    rw [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_ofNat,
      ← qNum_eq_ofReal, ← qNum_eq_ofReal]
    rw [div_eq_div_iff h2 hδ] at hmid
    field_simp [h1, hδ]
    linear_combination -hmid
  cases p with
  | jw a =>
    rcases a with ⟨_ | k, hk⟩
    · rcases j with ⟨_ | j, hj⟩
      · dsimp only [matIsoD2nObjTensorX]
        apply matIsoCast_hom_eq_adj
        have htr : d2nTraceReal n (.jw ⟨1, by omega⟩) /
            d2nThetaReal n (.jw ⟨0, hk⟩) (.jw ⟨1, by omega⟩) = 1 := by
          dsimp only [d2nThetaReal, ite_true]
          exact div_self (ne_of_gt (d2nTraceReal_pos n hn _))
        have hq : (d2nNeighbors n hn (.jw ⟨0, hk⟩)).get ⟨0, hj⟩ = .jw ⟨1, by omega⟩ := rfl
        rw [hq, htr, Complex.ofReal_one, one_smul]
        -- compare underlying morphisms of the `MatHom.id` entry and its adjoint
        change (MatHom.id [d2nObj n hn (.jw ⟨1, by omega⟩)] ⟨0, by simp⟩ ⟨0, by simp⟩).val =
          StarPlanarAlgebra.adj
            (MatHom.id [d2nObj n hn (.jw ⟨1, by omega⟩)] ⟨0, by simp⟩ ⟨0, by simp⟩).val
        rw [MatHom.id_apply, dite_eq_left rfl, ProjHom.eqCast_rfl, ProjHom.id_val]
        exact (adj_d2nObj n hn (.jw ⟨1, by omega⟩)).symm
      · simp only [d2nNeighbors, List.length_cons, List.length_nil] at hj; omega
    · by_cases htop : k + 1 = 2 * n - 3
      · have hjlen : (d2nNeighbors n hn (.jw ⟨k + 1, hk⟩)).length = 3 := by
          simp only [d2nNeighbors, dite_eq_left htop, List.length_cons, List.length_nil]
        have hadj := matIso_jw_last_tensor_X_hom_eq_adj n hn
        dsimp only [matIsoD2nObjTensorX]; rw [dite_eq_left htop]
        rcases j with ⟨_ | _ | _ | j, hj⟩
        · apply matIsoCast_hom_eq_adj
          have hq : (d2nNeighbors n hn (.jw ⟨k + 1, hk⟩)).get ⟨0, hj⟩ = .jw ⟨k, by omega⟩ := by
            simp only [d2nNeighbors, dite_eq_left htop, List.get_eq_getElem, List.getElem_cons_zero]
          have hcoef : ((d2nTraceReal n (.jw ⟨k, by omega⟩) /
              d2nThetaReal n (.jw ⟨k + 1, hk⟩) (.jw ⟨k, by omega⟩) : ℝ) : ℂ) =
              qNum n (2 * n - 3) * Ring.inverse (qNum n (2 * n - 2)) := by
            dsimp only [d2nThetaReal, d2nTraceReal]
            rw [ite_eq_right (by omega : k + 1 + 1 ≠ k),
              hdiv (k + 1) (k + 1 + 1) (by omega) (by omega), htop]
            congr 1; congr 1; congr 1; omega
          rw [hq, hcoef]; exact hadj.left
        · apply matIsoCast_hom_eq_adj
          have hq : (d2nNeighbors n hn (.jw ⟨k + 1, hk⟩)).get ⟨1, hj⟩ = .P := by
            simp only [d2nNeighbors, dite_eq_left htop, List.get_eq_getElem,
              List.getElem_cons_succ, List.getElem_cons_zero]
          have htr : d2nTraceReal n .P / d2nThetaReal n (.jw ⟨k + 1, hk⟩) .P = 1 :=
            div_self (ne_of_gt (d2nTraceReal_pos n hn .P))
          rw [hq, htr, Complex.ofReal_one, one_smul]; exact hadj.right.left
        · apply matIsoCast_hom_eq_adj
          have hq : (d2nNeighbors n hn (.jw ⟨k + 1, hk⟩)).get ⟨2, hj⟩ = .Q := by
            simp only [d2nNeighbors, dite_eq_left htop, List.get_eq_getElem,
              List.getElem_cons_succ, List.getElem_cons_zero]
          have htr : d2nTraceReal n .Q / d2nThetaReal n (.jw ⟨k + 1, hk⟩) .Q = 1 :=
            div_self (ne_of_gt (d2nTraceReal_pos n hn .Q))
          rw [hq, htr, Complex.ofReal_one, one_smul]; exact hadj.right.right
        · omega
      · have hjlen : (d2nNeighbors n hn (.jw ⟨k + 1, hk⟩)).length = 2 := by
          simp only [d2nNeighbors, dite_eq_right htop, List.length_cons, List.length_nil]
        have hadj := matIso_jw_tensor_X_hom_eq_adj n hn (k + 1) (by omega) (by omega)
        dsimp only [matIsoD2nObjTensorX]; rw [dite_eq_right htop]
        rcases j with ⟨_ | _ | j, hj⟩
        · apply matIsoCast_hom_eq_adj
          have hq : (d2nNeighbors n hn (.jw ⟨k + 1, hk⟩)).get ⟨0, hj⟩ = .jw ⟨k, by omega⟩ := by
            simp only [d2nNeighbors, dite_eq_right htop, List.get_eq_getElem,
              List.getElem_cons_zero]
          have hcoef : ((d2nTraceReal n (.jw ⟨k, by omega⟩) /
              d2nThetaReal n (.jw ⟨k + 1, hk⟩) (.jw ⟨k, by omega⟩) : ℝ) : ℂ) =
              qNum n (k + 1) * Ring.inverse (qNum n (k + 1 + 1)) := by
            dsimp only [d2nThetaReal, d2nTraceReal]
            rw [ite_eq_right (by omega : k + 1 + 1 ≠ k),
              hdiv (k + 1) (k + 1 + 1) (by omega) (by omega)]
          rw [hq, hcoef]; exact hadj.left
        · apply matIsoCast_hom_eq_adj
          have hq : (d2nNeighbors n hn (.jw ⟨k + 1, hk⟩)).get ⟨1, hj⟩ = .jw ⟨k + 2, by omega⟩ := by
            simp only [d2nNeighbors, dite_eq_right htop, List.get_eq_getElem,
              List.getElem_cons_succ, List.getElem_cons_zero]
          have htr : d2nTraceReal n (.jw ⟨k + 2, by omega⟩) /
              d2nThetaReal n (.jw ⟨k + 1, hk⟩) (.jw ⟨k + 2, by omega⟩) = 1 := by
            dsimp only [d2nThetaReal]; rw [ite_eq_left rfl]
            exact div_self (ne_of_gt (d2nTraceReal_pos n hn _))
          rw [hq, htr, Complex.ofReal_one, one_smul]; exact hadj.right
        · omega
  | P =>
    rcases j with ⟨_ | j, hj⟩
    · dsimp only [d2nNeighbors, List.get_eq_getElem, List.getElem_cons_zero,
        d2nTraceReal, d2nThetaReal]
      have hq : (2 * n - 3) + 1 = 2 * n - 2 := by omega
      rw [hq, hdelta_ratio]
      exact matIso_P_tensor_X_hom_eq_adj n hn
    · simp only [d2nNeighbors, List.length_cons, List.length_nil] at hj; omega
  | Q =>
    rcases j with ⟨_ | j, hj⟩
    · dsimp only [d2nNeighbors, List.get_eq_getElem, List.getElem_cons_zero,
        d2nTraceReal, d2nThetaReal]
      have hq : (2 * n - 3) + 1 = 2 * n - 2 := by omega
      rw [hq, hdelta_ratio]
      exact matIso_Q_tensor_X_hom_eq_adj n hn
    · simp only [d2nNeighbors, List.length_cons, List.length_nil] at hj; omega

/-- Tensoring a list of minimal projections on the right by `X` decomposes into minimal
projections. -/
private theorem matIso_list_tensor_X (n : ℕ) (hn : 2 ≤ n) :
    ∀ l : List (D2nLabel n),
      ∃ l' : List (D2nLabel n),
        Nonempty (MatIso ((l.map (d2nObj n hn)).map (·.tensor (ProjObj.X (D2nPA n hn))))
          (l'.map (d2nObj n hn)))
  | [] => ⟨[], ⟨MatIso.refl []⟩⟩
  | a :: t => by
    rcases matIso_list_tensor_X n hn t with ⟨t', ⟨et⟩⟩
    refine ⟨d2nNeighbors n hn a ++ t', ⟨?_⟩⟩
    rw [List.map_cons, List.map_cons, List.map_append]
    exact MatIso.append (matIsoD2nObjTensorX n hn a) et

/-- Every `m`-strand identity projection `idProj (D2nPA n hn) m` decomposes as a finite direct sum
of minimal projections `d2nObj n hn`. -/
theorem d2nPA_id_decomposes (n : ℕ) (hn : 2 ≤ n) :
    ∀ m : ℕ, ∃ l : List (D2nLabel n),
      Nonempty (MatIso [ProjObj.idProj (D2nPA n hn) m] (l.map (d2nObj n hn)))
  | 0 => by
    refine ⟨[.jw ⟨0, by omega⟩], ⟨?_⟩⟩
    have heq : ProjObj.idProj (D2nPA n hn) 0 = d2nObj n hn (.jw ⟨0, by omega⟩) := by
      dsimp only [ProjObj.idProj, d2nObj]
      congr 1
      exact ((D2nPA n hn).jwPA_zero n).symm
    rw [heq]
    exact MatIso.refl _
  | m + 1 => by
    rcases d2nPA_id_decomposes n hn m with ⟨l, ⟨el⟩⟩
    rcases matIso_list_tensor_X n hn l with ⟨l', ⟨el'⟩⟩
    refine ⟨l', ⟨?_⟩⟩
    have hstep : ProjObj.idProj (D2nPA n hn) (m + 1) =
        (ProjObj.idProj (D2nPA n hn) m).tensor (ProjObj.X (D2nPA n hn)) := by
      dsimp only [ProjObj.idProj, ProjObj.tensor, ProjObj.X]
      congr 1
      exact ((D2nPA n hn).tensor_id m 1).symm
    rw [hstep]
    exact (el.whiskerRight (ProjObj.X (D2nPA n hn))).trans el'

/-! #### General idempotent splitting in `Mat(C_P)` for `proj_decomposes` -/

private lemma list_get_map {α β : Type*} (f : α → β) (l : List α) (k : Fin (l.map f).length) :
    (l.map f).get k = f (l.get (k.cast (List.length_map ..))) := by
  simp only [List.get_eq_getElem, List.getElem_map, Fin.val_cast]

lemma list_singleton_get {α : Type*} (x : α) (i : Fin [x].length) :
    x = [x].get i := by
  rcases i with ⟨_ | _, hi⟩
  · rfl
  · exfalso; simp at hi

lemma projHom_eqCast_add {P : UnshadedPlanarAlgebra} {π₁ π₂ π₁' π₂' : ProjObj P}
    (h₁ : π₁ = π₁') (h₂ : π₂ = π₂') (f g : ProjHom π₁ π₂) :
    ProjHom.eqCast h₁ h₂ (f + g) = ProjHom.eqCast h₁ h₂ f + ProjHom.eqCast h₁ h₂ g := by
  subst h₁; subst h₂; rw [ProjHom.eqCast_rfl, ProjHom.eqCast_rfl, ProjHom.eqCast_rfl]

lemma projHom_eqCast_smul {P : UnshadedPlanarAlgebra} {π₁ π₂ π₁' π₂' : ProjObj P}
    (h₁ : π₁ = π₁') (h₂ : π₂ = π₂') (c : ℂ) (f : ProjHom π₁ π₂) :
    ProjHom.eqCast h₁ h₂ (c • f) = c • ProjHom.eqCast h₁ h₂ f := by
  subst h₁; subst h₂; rw [ProjHom.eqCast_rfl, ProjHom.eqCast_rfl]

/-- Dimension of `MatHom [obj i] (l.map obj)` when `obj` are pairwise orthogonal minimal
projections: equals the multiplicity `l.count i`. -/
lemma finrank_matHom_obj_list {P : UnshadedPlanarAlgebra} {ι : Type*} [DecidableEq ι]
    {obj : ι → ProjObj P} (hmin : ∀ i, IsMinimalProj (obj i))
    (horth : ∀ {i j}, i ≠ j → Subsingleton (ProjHom (obj i) (obj j)))
    (i : ι) (l : List ι) :
    Module.finrank ℂ (MatHom [obj i] (l.map obj)) = l.count i := by
  let e1 : MatHom [obj i] (l.map obj) ≃ₗ[ℂ]
      ∀ j : Fin l.length, ProjHom (obj i) (obj (l.get j)) :=
    { toFun := fun f j ↦
        ProjHom.eqCast rfl (by rw [list_get_map]; congr 2) (f ⟨0, by simp⟩ (j.cast (by simp)))
      map_add' := fun f g ↦ by funext j; exact projHom_eqCast_add ..
      map_smul' := fun c f ↦ by funext j; exact projHom_eqCast_smul ..
      invFun := fun g a j ↦
        ProjHom.eqCast (by
            rcases a with ⟨_ | _, ha⟩
            · rfl
            · exfalso; simp at ha)
          (list_get_map obj l j).symm (g (j.cast (List.length_map ..)))
      left_inv := fun f ↦ by
        funext a j
        rcases a with ⟨_ | _, ha⟩
        · dsimp only [Fin.cast_cast, Fin.cast_refl, id_eq]
          rw [ProjHom.eqCast_eqCast]; exact ProjHom.eqCast_rfl _
        · simp at ha
      right_inv := fun g ↦ by
        funext j
        dsimp only [Fin.cast_cast, Fin.cast_refl, id_eq]
        rw [ProjHom.eqCast_eqCast]; exact ProjHom.eqCast_rfl _ }
  rw [e1.finrank_eq]
  have hfin : ∀ j : Fin l.length, Module.Finite ℂ (ProjHom (obj i) (obj (l.get j))) := by
    intro j
    by_cases hij : i = l.get j
    · rw [← hij]
      exact Module.finite_of_finrank_pos (by rw [hmin i]; omega)
    · have := horth hij
      infer_instance
  rw [Module.finrank_pi_fintype]
  have hsum : ∀ j : Fin l.length,
      Module.finrank ℂ (ProjHom (obj i) (obj (l.get j))) = if l.get j = i then 1 else 0 := by
    intro j
    split_ifs with hij
    · rw [hij]; exact hmin i
    · have := horth (Ne.symm hij)
      exact Module.finrank_zero_of_subsingleton
  simp_rw [hsum]
  rw [Finset.sum_boole, Nat.cast_id]
  clear e1 hfin hsum
  simp only [List.get_eq_getElem]
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.count_cons, Finset.card_filter]
    -- the count as a sum over `Fin (t.length + 1)`
    change (∑ x : Fin (t.length + 1), if (a :: t)[x.val] = i then 1 else 0) = _
    rw [Fin.sum_univ_succ, ← Finset.card_filter]
    simp only [List.getElem_cons_zero, List.getElem_cons_succ, beq_iff_eq, Fin.val_zero,
      Fin.val_succ]
    rw [ih]
    by_cases h : a = i
    · subst h; simp only [↓reduceIte]; omega
    · simp only [h, ↓reduceIte]; omega

private lemma d2nCat_minimal_coord {P : UnshadedPlanarAlgebra} (π : ProjObj P)
    (hmin : IsMinimalProj π) :
    ∃ φ : ProjHom π π ≃ₗ[ℂ] ℂ,
      φ (ProjHom.id π) = 1 ∧ ∀ x : ProjHom π π, x = φ x • ProjHom.id π := by
  have h1 : Module.finrank ℂ (ProjHom π π) = 1 := hmin
  have hfin : Module.Finite ℂ (ProjHom π π) := Module.finite_of_finrank_pos (by omega)
  have hne : ProjHom.id π ≠ 0 := by
    intro h0
    have hsub : Subsingleton (ProjHom π π) := ⟨fun x y ↦ by
      have hx : x = 0 := by rw [← ProjHom.id_comp x, h0, ProjHom.comp_zero_left]
      have hy : y = 0 := by rw [← ProjHom.id_comp y, h0, ProjHom.comp_zero_left]
      rw [hx, hy]⟩
    have h0' := Module.finrank_zero_of_subsingleton (R := ℂ) (M := ProjHom π π)
    omega
  have hind : LinearIndependent ℂ (fun _ : Unit ↦ ProjHom.id π) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg u
    simp only [Fintype.sum_unique, smul_eq_zero] at hg
    exact hg.resolve_right hne
  have htop : Submodule.span ℂ (Set.range (fun _ : Unit ↦ ProjHom.id π)) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card hind, Fintype.card_unit, h1]
  let b : Module.Basis Unit ℂ (ProjHom π π) := Module.Basis.mk hind (by rw [htop])
  let φ : ProjHom π π ≃ₗ[ℂ] ℂ := b.equivFun.trans (LinearEquiv.funUnique Unit ℂ ℂ)
  refine ⟨φ, ?_, ?_⟩
  · change b.repr (ProjHom.id π) () = 1 -- unfold basis coordinate equivalence
    have hb : b () = ProjHom.id π := by simp [b]
    rw [← hb, b.repr_self, Finsupp.single_eq_same]
  · intro x
    have hx := b.sum_repr x
    simp only [Fintype.sum_unique, b, Module.Basis.coe_mk] at hx
    exact hx.symm

private lemma d2nCat_comp_id_cast {P : UnshadedPlanarAlgebra}
    {π₁ π₂ π₃ σ : ProjObj P} (h₁ : σ = π₁) (h₂ : σ = π₂) (h₃ : σ = π₃) (c₁ c₂ : ℂ) :
    ProjHom.comp (c₁ • ProjHom.eqCast h₁ h₂ (ProjHom.id σ))
      (c₂ • ProjHom.eqCast h₂ h₃ (ProjHom.id σ)) =
    (c₁ * c₂) • ProjHom.eqCast h₁ h₃ (ProjHom.id σ) := by
  subst h₁; subst h₂; subst h₃
  simp only [ProjHom.eqCast_rfl, ProjHom.comp_smul_left, ProjHom.comp_smul_right,
    ProjHom.id_comp, smul_smul, mul_comm]

private lemma d2nCat_getE_entry {P : UnshadedPlanarAlgebra} {ι : Type*} [DecidableEq ι]
    {obj : ι → ProjObj P} (horth : ∀ {i j}, i ≠ j → Subsingleton (ProjHom (obj i) (obj j)))
    (φ : ∀ i : ι, ProjHom (obj i) (obj i) ≃ₗ[ℂ] ℂ)
    (hφ_eq : ∀ i x, x = φ i x • ProjHom.id (obj i))
    (l : List ι) (E : MatHom (l.map obj) (l.map obj)) (a b : Fin l.length) :
    have hget : ∀ k : Fin l.length,
        (l.map obj).get (k.cast (List.length_map ..).symm) = obj (l.get k) := fun k ↦ by
      rw [list_get_map]; rfl
    E (a.cast (List.length_map ..).symm) (b.cast (List.length_map ..).symm) =
      if h : l.get a = l.get b then
        φ (l.get a) (ProjHom.eqCast (hget a) (by rw [hget b, h])
          (E (a.cast (List.length_map ..).symm) (b.cast (List.length_map ..).symm))) •
          ProjHom.eqCast (hget a).symm (by rw [hget b, h]) (ProjHom.id (obj (l.get a)))
      else 0 := by
  dsimp only
  have hget : ∀ k : Fin l.length,
      (l.map obj).get (k.cast (List.length_map ..).symm) = obj (l.get k) := fun k ↦ by
    rw [list_get_map]; rfl
  by_cases h : l.get a = l.get b
  · rw [dite_eq_left h]
    set x : ProjHom (obj (l.get a)) (obj (l.get a)) :=
      ProjHom.eqCast (hget a) (by rw [hget b, h])
        (E (a.cast (List.length_map ..).symm) (b.cast (List.length_map ..).symm))
    have hx := hφ_eq (l.get a) x
    have hb_eq : obj (l.get a) = (l.map obj).get (b.cast (List.length_map ..).symm) := by
      rw [hget b, h]
    have hx' := congrArg (ProjHom.eqCast (hget a).symm hb_eq) hx
    have hl : ProjHom.eqCast (hget a).symm hb_eq x =
        E (a.cast (List.length_map ..).symm) (b.cast (List.length_map ..).symm) := by
      dsimp only [x]; rw [ProjHom.eqCast_eqCast]; exact ProjHom.eqCast_rfl _
    rw [hl] at hx'
    rw [hx', projHom_eqCast_smul]
  · rw [dite_eq_right h]
    have : Subsingleton (ProjHom ((l.map obj).get (a.cast (List.length_map ..).symm))
        ((l.map obj).get (b.cast (List.length_map ..).symm))) := by
      rw [hget a, hget b]; exact horth h
    exact Subsingleton.elim _ _

private lemma d2nCat_getE_idem {P : UnshadedPlanarAlgebra} {ι : Type*} [DecidableEq ι]
    {obj : ι → ProjObj P} (horth : ∀ {i j}, i ≠ j → Subsingleton (ProjHom (obj i) (obj j)))
    (φ : ∀ i : ι, ProjHom (obj i) (obj i) ≃ₗ[ℂ] ℂ)
    (hφ1 : ∀ i, φ i (ProjHom.id (obj i)) = 1)
    (hφ_eq : ∀ i x, x = φ i x • ProjHom.id (obj i))
    (l : List ι) (E : MatHom (l.map obj) (l.map obj)) (hE : MatHom.comp E E = E)
    (a c : Fin l.length) :
    have hget : ∀ k : Fin l.length,
        (l.map obj).get (k.cast (List.length_map ..).symm) = obj (l.get k) := fun k ↦ by
      rw [list_get_map]; rfl
    let getE : Fin l.length → Fin l.length → ℂ := fun u v ↦
      if h : l.get u = l.get v then
        φ (l.get u) (ProjHom.eqCast (hget u) (by rw [hget v, h])
          (E (u.cast (List.length_map ..).symm) (v.cast (List.length_map ..).symm)))
      else 0
    ∑ b : Fin l.length, getE a b * getE b c = getE a c := by
  dsimp only
  have hget : ∀ k : Fin l.length,
      (l.map obj).get (k.cast (List.length_map ..).symm) = obj (l.get k) := fun k ↦ by
    rw [list_get_map]; rfl
  let getE : Fin l.length → Fin l.length → ℂ := fun u v ↦
    if h : l.get u = l.get v then
      φ (l.get u) (ProjHom.eqCast (hget u) (by rw [hget v, h])
        (E (u.cast (List.length_map ..).symm) (v.cast (List.length_map ..).symm)))
    else 0
  have hE_entry : ∀ u v : Fin l.length,
      E (u.cast (List.length_map ..).symm) (v.cast (List.length_map ..).symm) =
        if h : l.get u = l.get v then
          getE u v • ProjHom.eqCast (hget u).symm (by rw [hget v, h]) (ProjHom.id (obj (l.get u)))
        else 0 := fun u v ↦ by
    have he := d2nCat_getE_entry horth φ hφ_eq l E u v
    by_cases h : l.get u = l.get v
    · simp only [getE, h, ↓reduceDIte] at he ⊢; exact he
    · simp only [h, ↓reduceDIte] at he ⊢; exact he
  have hcomp := congrFun (congrFun hE (a.cast (List.length_map ..).symm))
    (c.cast (List.length_map ..).symm)
  by_cases hac : l.get a = l.get c
  · have hLHS : ∀ b : Fin l.length,
        ProjHom.eqCast (hget a) (by rw [hget c, hac])
          (ProjHom.comp
            (E (a.cast (List.length_map ..).symm) (b.cast (List.length_map ..).symm))
            (E (b.cast (List.length_map ..).symm) (c.cast (List.length_map ..).symm))) =
        (getE a b * getE b c) • ProjHom.id (obj (l.get a)) := by
      intro b
      rw [hE_entry a b, hE_entry b c]
      by_cases hab : l.get a = l.get b
      · have hbc : l.get b = l.get c := hab.symm.trans hac
        rw [dite_eq_left hab, dite_eq_left hbc]
        have h1 : ∀ {π₁ π₂ π₃ : ProjObj P} {ia ib : ι} (hab' : ia = ib)
            (h₁ : π₁ = obj ia) (h₂ : π₂ = obj ia) (h₂' : π₂ = obj ib)
            (h₃ : π₃ = obj ia) (h₃' : π₃ = obj ib) (c₁ c₂ : ℂ),
            ProjHom.eqCast h₁ h₃
              (ProjHom.comp (c₁ • ProjHom.eqCast h₁.symm h₂.symm (ProjHom.id (obj ia)))
                (c₂ • ProjHom.eqCast h₂'.symm h₃'.symm (ProjHom.id (obj ib)))) =
            (c₁ * c₂) • ProjHom.id (obj ia) := by
          intro π₁ π₂ π₃ ia ib hab' h₁ h₂ h₂' h₃ h₃' c₁ c₂
          subst hab'; subst h₁; subst h₂; subst h₃
          simp only [ProjHom.eqCast_rfl, ProjHom.comp_smul_left, ProjHom.comp_smul_right,
            ProjHom.id_comp, smul_smul, mul_comm]
        exact h1 hab (hget a) (by rw [hget b, hab]) (hget b) (by rw [hget c, hac])
          (by rw [hget c, hbc]) (getE a b) (getE b c)
      · rw [dite_eq_right hab, ProjHom.comp_zero_left, ProjHom.eqCast_zero]
        dsimp only [getE]
        rw [dite_eq_right hab, zero_mul, zero_smul]
    have hc_eq : (l.map obj).get (c.cast (List.length_map ..).symm) = obj (l.get a) := by
      rw [hget c, hac]
    have hsum_eq :
        ProjHom.eqCast (hget a) hc_eq
          (MatHom.comp E E (a.cast (List.length_map ..).symm)
            (c.cast (List.length_map ..).symm)) =
        (∑ b : Fin l.length, getE a b * getE b c) • ProjHom.id (obj (l.get a)) := by
      rw [MatHom.comp_apply, ProjHom.eqCast_sum]
      have hreindex := Fintype.sum_equiv (finCongr (List.length_map ..))
        (fun b : Fin (l.map obj).length ↦ ProjHom.eqCast (hget a) hc_eq
          (ProjHom.comp (E (a.cast (List.length_map ..).symm) b)
            (E b (c.cast (List.length_map ..).symm))))
        (fun b : Fin l.length ↦ ProjHom.eqCast (hget a) hc_eq
          (ProjHom.comp
            (E (a.cast (List.length_map ..).symm) (b.cast (List.length_map ..).symm))
            (E (b.cast (List.length_map ..).symm) (c.cast (List.length_map ..).symm))))
        (fun _ ↦ rfl)
      rw [hreindex]
      simp_rw [hLHS, ← Finset.sum_smul]
    have hphi := congrArg (φ (l.get a)) (by
      rw [← hsum_eq, hcomp] :
        (∑ b : Fin l.length, getE a b * getE b c) • ProjHom.id (obj (l.get a)) =
        ProjHom.eqCast (hget a) hc_eq
          (E (a.cast (List.length_map ..).symm) (c.cast (List.length_map ..).symm)))
    rw [LinearEquiv.map_smul, hφ1, smul_eq_mul, mul_one] at hphi
    rw [dite_eq_left hac]; exact hphi
  · rw [dite_eq_right hac]
    apply Finset.sum_eq_zero; intro b _
    by_cases hab : l.get a = l.get b
    · have hbc : l.get b ≠ l.get c := fun h ↦ hac (hab.trans h)
      rw [dite_eq_right hbc, mul_zero]
    · rw [dite_eq_right hab, zero_mul]

private lemma d2nCat_split_idempotent_matrix {α : Type*} [Fintype α]
    (M : Matrix α α ℂ) (hMM : M * M = M) :
    ∃ (r : ℕ) (Pmat : α → Fin r → ℂ) (Qmat : Fin r → α → ℂ),
      (∀ a c, ∑ k : Fin r, Pmat a k * Qmat k c = M a c) ∧
      (∀ k₁ k₂ : Fin r, ∑ b : α, Qmat k₁ b * Pmat b k₂ = if k₁ = k₂ then 1 else 0) := by
  classical
  let T : (α → ℂ) →ₗ[ℂ] (α → ℂ) := Matrix.mulVecLin M
  have hTT : ∀ v, T (T v) = T v := fun v ↦ by
    change M.mulVec (M.mulVec v) = M.mulVec v -- unfold Matrix.mulVecLin
    rw [Matrix.mulVec_mulVec, hMM]
  let W := LinearMap.range T
  let r := Module.finrank ℂ W
  let B : Module.Basis (Fin r) ℂ W := Module.finBasis ℂ W
  let Pmat : α → Fin r → ℂ := fun a k ↦ (B k).val a
  let Qmat : Fin r → α → ℂ := fun k b ↦
    B.repr ⟨T (Pi.single b 1), LinearMap.mem_range_self T _⟩ k
  refine ⟨r, Pmat, Qmat, ?_, ?_⟩
  · intro a c
    have hsum := B.sum_repr ⟨T (Pi.single c 1), LinearMap.mem_range_self T _⟩
    have hval := congrFun (congrArg Subtype.val hsum) a
    rw [Submodule.coe_sum] at hval
    simp only [Finset.sum_apply, SetLike.val_smul, Pi.smul_apply, smul_eq_mul] at hval
    calc ∑ k : Fin r, Pmat a k * Qmat k c
        = ∑ k : Fin r, Qmat k c * Pmat a k := by congr 1; funext k; exact mul_comm _ _
      _ = T (Pi.single c 1) a := hval
      _ = M a c := by
          change (M.mulVec (Pi.single c 1)) a = M a c -- unfold Matrix.mulVecLin
          simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
            Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  · intro k₁ k₂
    have hfix : T (B k₂).val = (B k₂).val := by
      rcases (B k₂).property with ⟨u, hu⟩; rw [← hu, hTT]
    have hvec : (∑ b : α, (B k₂).val b • (⟨T (Pi.single b 1),
          LinearMap.mem_range_self T _⟩ : W)) = B k₂ := by
      apply Subtype.ext
      rw [Submodule.coe_sum]; simp only [SetLike.val_smul]
      simp_rw [← map_smul]; rw [← map_sum]
      have hpi : (∑ b : α, (B k₂).val b • Pi.single b (1 : ℂ)) = (B k₂).val := by
        funext a
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite,
          mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      rw [hpi, hfix]
    have hrepr := congrArg (fun w ↦ (Finsupp.lapply k₁ : (Fin r →₀ ℂ) →ₗ[ℂ] ℂ) (B.repr w)) hvec
    rw [map_sum, map_sum] at hrepr
    simp only [map_smul, Finsupp.lapply_apply, smul_eq_mul, B.repr_self,
      Finsupp.single_apply] at hrepr
    calc ∑ b : α, Qmat k₁ b * Pmat b k₂
        = ∑ b : α, Pmat b k₂ * Qmat k₁ b := by congr 1; funext b; exact mul_comm _ _
      _ = if k₂ = k₁ then 1 else 0 := hrepr
      _ = if k₁ = k₂ then 1 else 0 := by by_cases h : k₁ = k₂ <;> simp [h, eq_comm]

private lemma d2nCat_split_pq_eq_E {P : UnshadedPlanarAlgebra} {ι : Type*} [DecidableEq ι]
    {obj : ι → ProjObj P} (l : List ι) (E : MatHom (l.map obj) (l.map obj))
    (getE : Fin l.length → Fin l.length → ℂ)
    (hE_entry : ∀ a b : Fin l.length,
      E (a.cast (List.length_map ..).symm) (b.cast (List.length_map ..).symm) =
        if h : l.get a = l.get b then
          getE a b • ProjHom.eqCast (by rw [list_get_map]; rfl) (by rw [list_get_map, h]; rfl)
            (ProjHom.id (obj (l.get a)))
        else 0)
    (r : ι → ℕ)
    (Pmat : ∀ i : ι, {a : Fin l.length // l.get a = i} → Fin (r i) → ℂ)
    (Qmat : ∀ i : ι, Fin (r i) → {a : Fin l.length // l.get a = i} → ℂ)
    (hPQ : ∀ i a c, ∑ k : Fin (r i), Pmat i a k * Qmat i k c = getE a.val c.val)
    (u : List (Σ i : {i : ι // i ∈ l.dedup}, Fin (r i.val)))
    (hu_nodup : u.Nodup) (hu_mem : ∀ x, x ∈ u) :
    let l' : List ι := u.map (fun x ↦ x.fst.val)
    have hlen : (l'.map obj).length = u.length := by simp [l']
    have hget_l' : ∀ j : Fin (l'.map obj).length,
        (l'.map obj).get j = obj (u.get (j.cast hlen)).fst.val := fun j ↦ by
      simp only [l', List.map_map, List.get_eq_getElem, List.getElem_map, Function.comp_apply,
        Fin.val_cast]
    let p : MatHom (l.map obj) (l'.map obj) := fun a j ↦
      let a' : Fin l.length := a.cast (List.length_map ..)
      let x := u.get (j.cast hlen)
      if h : l.get a' = x.fst.val then
        Pmat x.fst.val ⟨a', h⟩ x.snd •
          ProjHom.eqCast (by rw [list_get_map, h]) (hget_l' j).symm (ProjHom.id (obj x.fst.val))
      else 0
    let q : MatHom (l'.map obj) (l.map obj) := fun j c ↦
      let c' : Fin l.length := c.cast (List.length_map ..)
      let x := u.get (j.cast hlen)
      if h : l.get c' = x.fst.val then
        Qmat x.fst.val x.snd ⟨c', h⟩ •
          ProjHom.eqCast (hget_l' j).symm (by rw [list_get_map, h]) (ProjHom.id (obj x.fst.val))
      else 0
    MatHom.comp p q = E := by
  intro l' hlen hget_l' p q
  have hget : ∀ k : Fin l.length,
      (l.map obj).get (k.cast (List.length_map ..).symm) = obj (l.get k) := fun k ↦ by
    rw [list_get_map]; rfl
  let Idx := Σ i : {i : ι // i ∈ l.dedup}, Fin (r i.val)
  funext a c
  let a' : Fin l.length := a.cast (List.length_map ..)
  let c' : Fin l.length := c.cast (List.length_map ..)
  have ha_eq : a = a'.cast (List.length_map ..).symm := by ext; rfl
  have hc_eq : c = c'.cast (List.length_map ..).symm := by ext; rfl
  rw [ha_eq, hc_eq, hE_entry a' c', MatHom.comp_apply]
  let hequiv : Fin (l'.map obj).length ≃ Idx :=
    (finCongr hlen).trans
      (Equiv.ofBijective (fun k : Fin u.length ↦ u.get k)
        ⟨fun k₁ k₂ h ↦ List.nodup_iff_injective_get.mp hu_nodup h,
        fun x ↦ by rcases List.mem_iff_get.mp (hu_mem x) with ⟨k, hk⟩; exact ⟨k, hk⟩⟩)
  have hsum_idx : (∑ j : Fin (l'.map obj).length,
        ProjHom.comp (p (a'.cast (List.length_map ..).symm) j)
          (q j (c'.cast (List.length_map ..).symm))) =
      ∑ x : Idx,
        if ha : l.get a' = x.fst.val then
          if hc : l.get c' = x.fst.val then
            (Pmat x.fst.val ⟨a', ha⟩ x.snd * Qmat x.fst.val x.snd ⟨c', hc⟩) •
              ProjHom.eqCast (by rw [hget a', ha]) (by rw [hget c', hc])
                (ProjHom.id (obj x.fst.val))
          else 0
        else 0 := by
    exact Fintype.sum_equiv hequiv _ _ (fun j ↦ by
      have hEq : hequiv j = u.get (j.cast hlen) := rfl
      rw [hEq]; simp only [p, q, Fin.cast_cast, Fin.cast_refl, id_eq]
      by_cases ha : l.get a' = (u.get (j.cast hlen)).fst.val
      · rw [dite_eq_left ha, dite_eq_left ha]
        by_cases hc : l.get c' = (u.get (j.cast hlen)).fst.val
        · rw [dite_eq_left hc, dite_eq_left hc]; exact d2nCat_comp_id_cast _ _ _ _ _
        · rw [dite_eq_right hc, dite_eq_right hc, ProjHom.comp_zero_right]
      · rw [dite_eq_right ha, dite_eq_right ha, ProjHom.comp_zero_left])
  rw [hsum_idx]
  by_cases hac : l.get a' = l.get c'
  · rw [dite_eq_left hac]
    let i₀ : {i : ι // i ∈ l.dedup} := ⟨l.get a', List.mem_dedup.mpr (List.get_mem l a')⟩
    rw [Fintype.sum_sigma]
    have hsingle : ∀ i : {i : ι // i ∈ l.dedup}, i ≠ i₀ →
        (∑ k : Fin (r i.val),
          if ha : l.get a' = i.val then
            if hc : l.get c' = i.val then
              (Pmat i.val ⟨a', ha⟩ k * Qmat i.val k ⟨c', hc⟩) •
                ProjHom.eqCast
                  (by rw [hget a', ha] :
                    obj i.val = (l.map obj).get (a'.cast (List.length_map ..).symm))
                  (by rw [hget c', hc] :
                    obj i.val = (l.map obj).get (c'.cast (List.length_map ..).symm))
                  (ProjHom.id (obj i.val))
            else 0
          else 0) = 0 := fun i hi ↦
      Finset.sum_eq_zero (fun k _ ↦ by
        rw [dite_eq_right (fun h ↦ hi (Subtype.ext h.symm))])
    rw [Finset.sum_eq_single i₀ (fun i _ hi ↦ hsingle i hi) (fun h ↦ (h (Finset.mem_univ _)).elim)]
    have ha0 : l.get a' = i₀.val := rfl
    have hc0 : l.get c' = i₀.val := hac.symm
    simp_rw [dite_eq_left ha0, dite_eq_left hc0, ← Finset.sum_smul]
    rw [hPQ i₀.val ⟨a', ha0⟩ ⟨c', hc0⟩]
  · rw [dite_eq_right hac]
    apply Finset.sum_eq_zero; intro x _
    by_cases ha : l.get a' = x.fst.val
    · rw [dite_eq_left ha, dite_eq_right (fun h ↦ hac (ha.trans h.symm))]
    · rw [dite_eq_right ha]

private lemma d2nCat_split_qp_sum_same {P : UnshadedPlanarAlgebra} {ι : Type*} [DecidableEq ι]
    {obj : ι → ProjObj P} (l : List ι) (r : ι → ℕ)
    (Pmat : ∀ i : ι, {a : Fin l.length // l.get a = i} → Fin (r i) → ℂ)
    (Qmat : ∀ i : ι, Fin (r i) → {a : Fin l.length // l.get a = i} → ℂ)
    {π₁ π₂ : ProjObj P}
    (x₁ x₂ : Σ i : {i : ι // i ∈ l.dedup}, Fin (r i.val))
    (hx12 : x₁.fst = x₂.fst)
    (h1 : obj x₁.fst.val = π₁) (h2 : obj x₂.fst.val = π₂) :
    (∑ b : Fin l.length,
        if h₁ : l.get b = x₁.fst.val then
          if h₂ : l.get b = x₂.fst.val then
            (Qmat x₁.fst.val x₁.snd ⟨b, h₁⟩ * Pmat x₂.fst.val ⟨b, h₂⟩ x₂.snd) •
              ProjHom.eqCast h1 (by rw [← h2, ← h₂, h₁] : obj x₁.fst.val = π₂)
                (ProjHom.id (obj x₁.fst.val))
          else 0
        else 0) =
      (∑ b : {a : Fin l.length // l.get a = x₁.fst.val},
        Qmat x₁.fst.val x₁.snd b * Pmat x₁.fst.val b (hx12 ▸ x₂.snd)) •
        ProjHom.eqCast h1 (by rw [← h2, ← congrArg Subtype.val hx12] : obj x₁.fst.val = π₂)
          (ProjHom.id (obj x₁.fst.val)) := by
  have hval : x₁.fst.val = x₂.fst.val := congrArg Subtype.val hx12
  rw [Finset.sum_smul]
  have hfilt : (∑ b : {a : Fin l.length // l.get a = x₁.fst.val},
        (Qmat x₁.fst.val x₁.snd b * Pmat x₁.fst.val b (hx12 ▸ x₂.snd)) •
          ProjHom.eqCast h1 (by rw [← h2, ← hval] : obj x₁.fst.val = π₂)
            (ProjHom.id (obj x₁.fst.val))) =
      ∑ b ∈ Finset.univ.filter (fun b : Fin l.length ↦ l.get b = x₁.fst.val),
        if h₁ : l.get b = x₁.fst.val then
          if h₂ : l.get b = x₂.fst.val then
            (Qmat x₁.fst.val x₁.snd ⟨b, h₁⟩ * Pmat x₂.fst.val ⟨b, h₂⟩ x₂.snd) •
              ProjHom.eqCast h1 (by rw [← h2, ← h₂, h₁] : obj x₁.fst.val = π₂)
                (ProjHom.id (obj x₁.fst.val))
          else 0
        else 0 := by
    rw [Finset.sum_subtype (Finset.univ.filter (fun b : Fin l.length ↦ l.get b = x₁.fst.val))
      (p := fun b ↦ l.get b = x₁.fst.val)
      (fun x ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and])]
    congr 1; funext b
    have hb1 : l.get b.val = x₁.fst.val := b.property
    have hb2 : l.get b.val = x₂.fst.val := hb1.trans hval
    rw [dite_eq_left hb1, dite_eq_left hb2]
    congr 1
    have hcoef : ∀ (y₁ y₂ : Σ i : {i : ι // i ∈ l.dedup}, Fin (r i.val)) (hy : y₁.fst = y₂.fst)
        (b' : {a : Fin l.length // l.get a = y₁.fst.val}) (hb' : l.get b'.val = y₂.fst.val),
        Qmat y₁.fst.val y₁.snd b' * Pmat y₁.fst.val b' (hy ▸ y₂.snd) =
          Qmat y₁.fst.val y₁.snd ⟨b'.val, b'.property⟩ * Pmat y₂.fst.val ⟨b'.val, hb'⟩ y₂.snd := by
      rintro ⟨i₁, k₁⟩ ⟨i₂, k₂⟩ hy b' hb'; dsimp only at hy; subst hy; rfl
    exact hcoef x₁ x₂ hx12 b hb2
  rw [hfilt]; symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro b _ hb
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
  rw [dite_eq_right hb]

private lemma d2nCat_split_qp_eq_id {P : UnshadedPlanarAlgebra} {ι : Type*} [DecidableEq ι]
    {obj : ι → ProjObj P} (l : List ι) (r : ι → ℕ)
    (Pmat : ∀ i : ι, {a : Fin l.length // l.get a = i} → Fin (r i) → ℂ)
    (Qmat : ∀ i : ι, Fin (r i) → {a : Fin l.length // l.get a = i} → ℂ)
    (hQP : ∀ i (k₁ k₂ : Fin (r i)), ∑ b : {a : Fin l.length // l.get a = i},
      Qmat i k₁ b * Pmat i b k₂ = if k₁ = k₂ then 1 else 0)
    (u : List (Σ i : {i : ι // i ∈ l.dedup}, Fin (r i.val))) (hu_nodup : u.Nodup) :
    let l' : List ι := u.map (fun x ↦ x.fst.val)
    have hlen : (l'.map obj).length = u.length := by simp [l']
    have hget_l' : ∀ j : Fin (l'.map obj).length,
        (l'.map obj).get j = obj (u.get (j.cast hlen)).fst.val := fun j ↦ by
      simp only [l', List.map_map, List.get_eq_getElem, List.getElem_map, Function.comp_apply,
        Fin.val_cast]
    let p : MatHom (l.map obj) (l'.map obj) := fun a j ↦
      let a' : Fin l.length := a.cast (List.length_map ..)
      let x := u.get (j.cast hlen)
      if h : l.get a' = x.fst.val then
        Pmat x.fst.val ⟨a', h⟩ x.snd •
          ProjHom.eqCast (by rw [list_get_map, h]) (hget_l' j).symm (ProjHom.id (obj x.fst.val))
      else 0
    let q : MatHom (l'.map obj) (l.map obj) := fun j c ↦
      let c' : Fin l.length := c.cast (List.length_map ..)
      let x := u.get (j.cast hlen)
      if h : l.get c' = x.fst.val then
        Qmat x.fst.val x.snd ⟨c', h⟩ •
          ProjHom.eqCast (hget_l' j).symm (by rw [list_get_map, h]) (ProjHom.id (obj x.fst.val))
      else 0
    MatHom.comp q p = MatHom.id (l'.map obj) := by
  intro l' hlen hget_l' p q
  let Idx := Σ i : {i : ι // i ∈ l.dedup}, Fin (r i.val)
  funext j₁ j₂
  rw [MatHom.comp_apply, MatHom.id_apply]
  let x₁ : Idx := u.get (j₁.cast hlen)
  let x₂ : Idx := u.get (j₂.cast hlen)
  have hreindex : (∑ b : Fin (l.map obj).length, ProjHom.comp (q j₁ b) (p b j₂)) =
      ∑ b : Fin l.length,
        if h₁ : l.get b = x₁.fst.val then
          if h₂ : l.get b = x₂.fst.val then
            (Qmat x₁.fst.val x₁.snd ⟨b, h₁⟩ * Pmat x₂.fst.val ⟨b, h₂⟩ x₂.snd) •
              ProjHom.eqCast (hget_l' j₁).symm
                (by rw [hget_l' j₂, ← h₂, h₁] : obj x₁.fst.val = (l'.map obj).get j₂)
                (ProjHom.id (obj x₁.fst.val))
          else 0
        else 0 := by
    exact Fintype.sum_equiv (finCongr (List.length_map ..)) _ _ (fun b ↦ by
      simp only [q, p, finCongr_apply, x₁, x₂]
      by_cases h₁ : l.get (b.cast (List.length_map ..)) = (u.get (j₁.cast hlen)).fst.val
      · rw [dite_eq_left h₁, dite_eq_left h₁]
        by_cases h₂ : l.get (b.cast (List.length_map ..)) = (u.get (j₂.cast hlen)).fst.val
        · rw [dite_eq_left h₂, dite_eq_left h₂]
          have hx : (u.get (j₂.cast hlen)).fst.val = (u.get (j₁.cast hlen)).fst.val :=
            h₂.symm.trans h₁
          have haux : ∀ {σ₁ σ₂ π₁ π₂ : ProjObj P} (hσ : σ₁ = σ₂)
              (ha₁ : σ₁ = π₁) (hb₁ : σ₁ = π₂) (ha₂ : σ₂ = π₁) (hb₂ : σ₂ = π₂),
              ProjHom.eqCast ha₁ hb₁ (ProjHom.id σ₁) =
                ProjHom.eqCast ha₂ hb₂ (ProjHom.id σ₂) := by
            intro σ₁ σ₂ π₁ π₂ hσ ha₁ hb₁ ha₂ hb₂; subst hσ; rfl
          have hstep : ProjHom.eqCast
                (by rw [list_get_map, h₂] :
                  obj (u.get (j₂.cast hlen)).fst.val = (l.map obj).get b)
                (hget_l' j₂).symm (ProjHom.id (obj (u.get (j₂.cast hlen)).fst.val)) =
              ProjHom.eqCast
                (by rw [list_get_map, h₁] :
                  obj (u.get (j₁.cast hlen)).fst.val = (l.map obj).get b)
                (by rw [hget_l' j₂, hx] :
                  obj (u.get (j₁.cast hlen)).fst.val = (l'.map obj).get j₂)
                (ProjHom.id (obj (u.get (j₁.cast hlen)).fst.val)) :=
            haux (congrArg obj hx) _ _ _ _
          rw [hstep]
          exact d2nCat_comp_id_cast _ _ _ _ _
        · rw [dite_eq_right h₂, dite_eq_right h₂, ProjHom.comp_zero_right]
      · rw [dite_eq_right h₁, dite_eq_right h₁, ProjHom.comp_zero_left])
  rw [hreindex]
  by_cases hx12 : x₁.fst = x₂.fst
  · rw [d2nCat_split_qp_sum_same l r Pmat Qmat x₁ x₂ hx12 (hget_l' j₁).symm (hget_l' j₂).symm,
      hQP x₁.fst.val x₁.snd (hx12 ▸ x₂.snd)]
    by_cases hj : j₁ = j₂
    · subst hj; rw [dite_eq_left rfl]
      have h1 : (if x₁.snd = hx12 ▸ x₁.snd then (1 : ℂ) else 0) = 1 := ite_eq_left rfl
      rw [h1, one_smul, ProjHom.eqCast_id, ProjHom.eqCast_rfl]
    · rw [dite_eq_right hj]
      have hne_x : x₁ ≠ x₂ := fun h ↦ hj (by
        have hc : j₁.cast hlen = j₂.cast hlen := List.nodup_iff_injective_get.mp hu_nodup h
        exact Fin.ext (by simpa [Fin.val_cast] using congrArg Fin.val hc))
      have hne_k : x₁.snd ≠ hx12 ▸ x₂.snd := by
        have haux : ∀ (y₁ y₂ : Idx), y₁ ≠ y₂ → (hy : y₁.fst = y₂.fst) → y₁.snd ≠ hy ▸ y₂.snd := by
          rintro ⟨i₁, k₁⟩ ⟨i₂, k₂⟩ hne hy hk
          dsimp only at hy hk; subst hy; subst hk; exact hne rfl
        exact haux x₁ x₂ hne_x hx12
      simp only [hne_k, ↓reduceIte, zero_smul]
  · have hj : j₁ ≠ j₂ := fun h ↦ hx12 (by subst h; rfl)
    rw [dite_eq_right hj]
    apply Finset.sum_eq_zero; intro b _
    by_cases h₁ : l.get b = x₁.fst.val
    · rw [dite_eq_left h₁, dite_eq_right (fun h ↦ hx12 (Subtype.ext (h₁.symm.trans h)))]
    · rw [dite_eq_right h₁]

/-- Splitting an idempotent endomorphism `E : MatHom (l.map obj) (l.map obj)` in `Mat(C_P)` when
`obj` are pairwise orthogonal minimal projections. -/
private theorem split_idempotent_matHom {P : UnshadedPlanarAlgebra} {ι : Type*}
    {obj : ι → ProjObj P} (hmin : ∀ i, IsMinimalProj (obj i))
    (horth : ∀ {i j}, i ≠ j → Subsingleton (ProjHom (obj i) (obj j)))
    (l : List ι) (E : MatHom (l.map obj) (l.map obj)) (hE : MatHom.comp E E = E) :
    ∃ (l' : List ι) (p : MatHom (l.map obj) (l'.map obj)) (q : MatHom (l'.map obj) (l.map obj)),
      MatHom.comp p q = E ∧ MatHom.comp q p = MatHom.id (l'.map obj) := by
  classical
  choose φ hφ1 hφ_eq using fun i ↦ d2nCat_minimal_coord (obj i) (hmin i)
  have hget : ∀ a : Fin l.length,
      (l.map obj).get (a.cast (List.length_map ..).symm) = obj (l.get a) := fun a ↦ by
    rw [list_get_map]; rfl
  let getE : Fin l.length → Fin l.length → ℂ := fun a b ↦
    if h : l.get a = l.get b then
      φ (l.get a) (ProjHom.eqCast (hget a) (by rw [hget b, h])
        (E (a.cast (List.length_map ..).symm) (b.cast (List.length_map ..).symm)))
    else 0
  have hE_entry : ∀ a b : Fin l.length,
      E (a.cast (List.length_map ..).symm) (b.cast (List.length_map ..).symm) =
        if h : l.get a = l.get b then
          getE a b • ProjHom.eqCast (by rw [list_get_map]; rfl) (by rw [list_get_map, h]; rfl)
            (ProjHom.id (obj (l.get a)))
        else 0 := fun a b ↦ by
    have he := d2nCat_getE_entry horth φ hφ_eq l E a b
    by_cases h : l.get a = l.get b
    · simp only [getE, h, ↓reduceDIte] at he ⊢; exact he
    · simp only [h, ↓reduceDIte] at he ⊢; exact he
  have hM_idem : ∀ a c : Fin l.length, ∑ b : Fin l.length, getE a b * getE b c = getE a c :=
    fun a c ↦ d2nCat_getE_idem horth φ hφ1 hφ_eq l E hE a c
  have hsplit_block : ∀ i : ι,
      ∃ (r : ℕ) (Pmat : {a : Fin l.length // l.get a = i} → Fin r → ℂ)
        (Qmat : Fin r → {a : Fin l.length // l.get a = i} → ℂ),
        (∀ a c, ∑ k : Fin r, Pmat a k * Qmat k c = getE a.val c.val) ∧
        (∀ k₁ k₂ : Fin r, ∑ b : {a : Fin l.length // l.get a = i},
          Qmat k₁ b * Pmat b k₂ = if k₁ = k₂ then 1 else 0) := by
    intro i
    let α := {a : Fin l.length // l.get a = i}
    let M : Matrix α α ℂ := fun a c ↦ getE a.val c.val
    refine d2nCat_split_idempotent_matrix M ?_
    ext a c; rw [Matrix.mul_apply]
    -- the matrix product entry as a sum over `α`
    change (∑ b : α, getE a.val b.val * getE b.val c.val) = getE a.val c.val
    rw [← hM_idem a.val c.val]
    have hsub : (∑ b : α, getE a.val b.val * getE b.val c.val) =
        ∑ b ∈ Finset.univ.filter (fun b : Fin l.length ↦ l.get b = i),
          getE a.val b * getE b c.val := by
      rw [Finset.sum_subtype (Finset.univ.filter (fun b : Fin l.length ↦ l.get b = i))
        (p := fun b ↦ l.get b = i)
        (fun x ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and])]
    rw [hsub]
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro b _ hb; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
    dsimp only [getE]
    rw [dite_eq_right (by rw [a.property]; exact Ne.symm hb), zero_mul]
  choose r Pmat Qmat hPQ hQP using hsplit_block
  let Idx := Σ i : {i : ι // i ∈ l.dedup}, Fin (r i.val)
  let u : List Idx := (Finset.univ : Finset Idx).toList
  exact ⟨u.map (fun x ↦ x.fst.val), _, _,
    d2nCat_split_pq_eq_E l E getE hE_entry r Pmat Qmat hPQ u (Finset.nodup_toList _)
      (fun x ↦ Finset.mem_toList.mpr (Finset.mem_univ x)),
    d2nCat_split_qp_eq_id l r Pmat Qmat hQP u (Finset.nodup_toList _)⟩

/-- General semisimplicity upgrade: if `obj : ι → ProjObj P` are pairwise orthogonal minimal
projections and every `idProj P m` decomposes into `obj`, then every projection `π : ProjObj P`
also decomposes into `obj`. -/
theorem isSemisimplePA_of_id_decomposes {P : UnshadedPlanarAlgebra} {ι : Type*}
    {obj : ι → ProjObj P} (hmin : ∀ i, IsMinimalProj (obj i))
    (horth : ∀ {i j}, i ≠ j → Subsingleton (ProjHom (obj i) (obj j)))
    (hid : ∀ m : ℕ, ∃ l : List ι, Nonempty (MatIso [ProjObj.idProj P m] (l.map obj))) :
    IsSemisimplePA P ι obj where
  minimal := hmin
  orthogonal := horth
  proj_decomposes := by
    classical
    intro π
    rcases hid π.strands with ⟨l, ⟨e⟩⟩
    let ιπ : MatHom [π] [ProjObj.idProj P π.strands] := fun i j ↦
      ProjHom.eqCast (list_singleton_get π i)
        (list_singleton_get (ProjObj.idProj P π.strands) j)
        (⟨π.proj, ProjHom.mem_iff.mpr ⟨π.idem, P.comp_id _⟩⟩ :
          ProjHom π (ProjObj.idProj P π.strands))
    let ρπ : MatHom [ProjObj.idProj P π.strands] [π] := fun i j ↦
      ProjHom.eqCast (list_singleton_get (ProjObj.idProj P π.strands) i)
        (list_singleton_get π j)
        (⟨π.proj, ProjHom.mem_iff.mpr ⟨P.id_comp _, π.idem⟩⟩ :
          ProjHom (ProjObj.idProj P π.strands) π)
    have hιρ : MatHom.comp ιπ ρπ = MatHom.id [π] := by
      funext i j
      rcases i with ⟨_ | _, hi⟩
      · rcases j with ⟨_ | _, hj⟩
        · rw [MatHom.comp_apply, MatHom.id_apply, dite_eq_left rfl]
          change (∑ r : Fin 1, _) = _ -- composite entry as a sum over `Fin 1`
          rw [Fin.sum_univ_one]
          apply ProjHom.ext
          dsimp only [ιπ, ρπ]
          rw [ProjHom.comp_val, ProjHom.eqCast_rfl, ProjHom.eqCast_rfl, ProjHom.eqCast_rfl,
            ProjHom.id_val]
          exact π.idem
        · simp only [List.length_cons, List.length_nil] at hj; omega
      · simp only [List.length_cons, List.length_nil] at hi; omega
    let E : MatHom (l.map obj) (l.map obj) :=
      MatHom.comp e.inv (MatHom.comp (MatHom.comp ρπ ιπ) e.hom)
    have hE : MatHom.comp E E = E := by
      dsimp only [E]
      rw [MatHom.comp_assoc e.inv, MatHom.comp_assoc (MatHom.comp ρπ ιπ),
        ← MatHom.comp_assoc e.hom e.inv, e.hom_inv, MatHom.id_comp,
        ← MatHom.comp_assoc (MatHom.comp ρπ ιπ), MatHom.comp_assoc ρπ ιπ,
        ← MatHom.comp_assoc ιπ ρπ, hιρ, MatHom.id_comp, MatHom.comp_assoc]
    rcases split_idempotent_matHom hmin horth l E hE with ⟨l', p, q, hpq, hqp⟩
    refine ⟨l', ⟨{
      hom := MatHom.comp (MatHom.comp ιπ e.hom) p
      inv := MatHom.comp q (MatHom.comp e.inv ρπ)
      hom_inv := by
        calc MatHom.comp (MatHom.comp (MatHom.comp ιπ e.hom) p)
              (MatHom.comp q (MatHom.comp e.inv ρπ))
            = MatHom.comp (MatHom.comp ιπ e.hom)
                (MatHom.comp (MatHom.comp p q) (MatHom.comp e.inv ρπ)) := by
              simp only [MatHom.comp_assoc]
          _ = MatHom.comp ιπ (MatHom.comp (MatHom.comp e.hom e.inv)
                (MatHom.comp ρπ (MatHom.comp ιπ (MatHom.comp (MatHom.comp e.hom e.inv) ρπ)))) := by
              rw [hpq]; dsimp only [E]; simp only [MatHom.comp_assoc]
          _ = MatHom.comp (MatHom.comp ιπ ρπ) (MatHom.comp ιπ ρπ) := by
              rw [e.hom_inv, MatHom.id_comp, MatHom.id_comp]; simp only [MatHom.comp_assoc]
          _ = MatHom.id [π] := by rw [hιρ, MatHom.id_comp]
      inv_hom := by
        calc MatHom.comp (MatHom.comp q (MatHom.comp e.inv ρπ))
              (MatHom.comp (MatHom.comp ιπ e.hom) p)
            = MatHom.comp q (MatHom.comp E p) := by
              dsimp only [E]; simp only [MatHom.comp_assoc]
          _ = MatHom.comp (MatHom.comp q p) (MatHom.comp q p) := by
              rw [← hpq]; simp only [MatHom.comp_assoc]
          _ = MatHom.id (l'.map obj) := by rw [hqp, MatHom.id_comp] }⟩⟩

/-- **Theorem 4.7 (part 1)**: The planar algebra `D2nPA n hn` is semisimple, with complete set of
minimal projections `{f^{(0)}, ..., f^{(2n - 3)}, P, Q}`. -/
theorem d2nPA_isSemisimple (n : ℕ) (hn : 2 ≤ n) :
    IsSemisimplePA (D2nPA n hn) (D2nLabel n) (d2nObj n hn) :=
  isSemisimplePA_of_id_decomposes
    (isMinimalProj_d2nObj n hn)
    (fun h ↦ d2nObj_orthogonal n hn h)
    (d2nPA_id_decomposes n hn)

/-- **Theorem 4.7 (part 2)**: The principal graph of `D2nPA n hn` is the Dynkin diagram `D_{2n}`:
for all `i, j : D2nLabel n`,
`dim_ℂ Hom(d2nObj i ⊗ X, d2nObj j) = 1` if `d2nAdj n i j` and `0` otherwise. -/
theorem d2nPA_principalGraphMult (n : ℕ) (hn : 2 ≤ n) (i j : D2nLabel n) :
    principalGraphMult (D2nPA n hn) (d2nObj n hn i) (d2nObj n hn j) =
      if d2nAdj n i j then 1 else 0 := by
  unfold principalGraphMult
  let π₁ := (d2nObj n hn i).tensor (ProjObj.X (D2nPA n hn))
  let π₂ := d2nObj n hn j
  let eSingle : ProjHom π₁ π₂ ≃ₗ[ℂ] MatHom [π₁] [π₂] :=
    { toFun := fun f a b ↦
        ProjHom.eqCast (list_singleton_get π₁ a) (list_singleton_get π₂ b) f
      map_add' := fun f g ↦ by
        funext a b; exact projHom_eqCast_add ..
      map_smul' := fun c f ↦ by
        funext a b; exact projHom_eqCast_smul ..
      invFun := fun F ↦ F ⟨0, by simp⟩ ⟨0, by simp⟩
      left_inv := fun _ ↦ ProjHom.eqCast_rfl _
      right_inv := fun F ↦ by
        funext a b
        rcases a with ⟨_ | _, ha⟩
        · rcases b with ⟨_ | _, hb⟩
          · exact ProjHom.eqCast_rfl _
          · simp at hb
        · simp at ha }
  let ePre := (matIsoD2nObjTensorX n hn i).preCompEquiv (C := [π₂])
  let l := d2nNeighbors n hn i
  let ePi : MatHom (l.map (d2nObj n hn)) [π₂] ≃ₗ[ℂ]
      ∀ k : Fin l.length, ProjHom (d2nObj n hn (l.get k)) (d2nObj n hn j) :=
    { toFun := fun F k ↦ ProjHom.eqCast (by rw [list_get_map]; congr 2) rfl
        (F (k.cast (List.length_map ..).symm) ⟨0, by simp⟩)
      map_add' := fun F G ↦ by funext k; exact projHom_eqCast_add ..
      map_smul' := fun c F ↦ by funext k; exact projHom_eqCast_smul ..
      invFun := fun g a b ↦
        ProjHom.eqCast (list_get_map (d2nObj n hn) l a).symm
          (list_singleton_get π₂ b)
          (g (a.cast (List.length_map ..)))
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
  rw [(eSingle.trans (ePre.trans ePi)).finrank_eq]
  have hfin : ∀ k : Fin l.length,
      Module.Finite ℂ (ProjHom (d2nObj n hn (l.get k)) (d2nObj n hn j)) := by
    intro k
    by_cases hkj : l.get k = j
    · rw [hkj]; exact Module.finite_of_finrank_pos (by rw [isMinimalProj_d2nObj n hn j]; omega)
    · have := d2nObj_orthogonal n hn hkj; infer_instance
  rw [Module.finrank_pi_fintype]
  have hterm : ∀ k : Fin l.length,
      Module.finrank ℂ (ProjHom (d2nObj n hn (l.get k)) (d2nObj n hn j)) =
        if l.get k = j then 1 else 0 := by
    intro k
    split_ifs with hkj
    · rw [hkj]; exact isMinimalProj_d2nObj n hn j
    · have := d2nObj_orthogonal n hn hkj
      exact Module.finrank_zero_of_subsingleton
  simp_rw [hterm]
  rw [Finset.sum_boole, Nat.cast_id]
  have hcnt : (Finset.univ.filter (fun k : Fin l.length ↦ l.get k = j)).card = l.count j := by
    clear eSingle ePre ePi hfin hterm
    simp only [List.get_eq_getElem]
    induction l with
    | nil => simp
    | cons a t ih =>
      rw [List.count_cons, Finset.card_filter]
      -- the count as a sum over `Fin (t.length + 1)`
      change (∑ k : Fin (t.length + 1), if (a :: t)[k.val] = j then 1 else 0) = _
      rw [Fin.sum_univ_succ, ← Finset.card_filter]
      simp only [List.getElem_cons_zero, List.getElem_cons_succ, beq_iff_eq, Fin.val_zero,
        Fin.val_succ]
      rw [ih]
      by_cases h : a = j
      · subst h; simp only [↓reduceIte]; omega
      · simp only [h, ↓reduceIte]; omega
  rw [hcnt]
  by_cases hadj : d2nAdj n i j
  · simp only [hadj, ↓reduceIte]
    have hmem : j ∈ l := (mem_d2nNeighbors_iff n hn i j).mpr hadj
    exact List.count_eq_one_of_mem (nodup_d2nNeighbors n hn i) hmem
  · simp only [hadj, ↓reduceIte]
    have hmem : j ∉ l := fun h ↦ hadj ((mem_d2nNeighbors_iff n hn i j).mp h)
    exact List.count_eq_zero.mpr hmem

end Papers.arxiv_0808_0764
