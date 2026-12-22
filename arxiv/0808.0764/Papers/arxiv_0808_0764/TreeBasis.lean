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

import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Section 4.2 and Main Theorem: Tree Basis and Positive Definiteness

This module formalizes Section 4.2 (`sec:basis`) and the Main Theorem (`thm:main`) of
Morrison, Peters, and Snyder, *Skein theory for the $D_{2n}$ planar algebras* (`arXiv:0808.0764v4`):

* **Definition 4.15 (theta symbols)**: the theta symbol `θ(p̄, q, X)` of the chosen trivalent
  vertices `d2nStepDown` and `d2nStepUp` between adjacent minimal projections is the closed
  trace of their composite; `d2nStep_closed_theta` proves that it equals the value table
  `d2nThetaReal`, whose entries are `tr(f^{(k)})`, `tr(P)` and `tr(Q)`
  (`d2nThetaReal_jw_succ`, `d2nThetaReal_jw_P`, `d2nThetaReal_jw_Q`); together with
  `rightTrace_d2nObj` (`tr(f^{(k)}) = [k + 1]_q`, `tr(P) = tr(Q) = [2n - 1]_q / 2`).
* **Definition 4.16 (`D2nPathTo`, `D2nPath`, `D2nClosedPath`, `treeDown`, `treeUp`,
  `treeBasisElem`)**: tree diagrams indexed by paths on the principal graph `D_{2n}`.
* **Theorem 4.17 (`thm:identity-tree`, `d2nPA_id_eq_sum_tree`)**: decomposition of the `k`-strand
  identity as a weighted sum of tree diagrams.
* **Theorem 4.18 (`d2nTreeBasis`, `treeBasisElem_inner`, `treeNormReal_pos`)**: the closed tree
  diagrams form a positive orthogonal basis for `Hom(0, k) = Hom(id, X^{\otimes k})`.
* **Corollary 4.19 (`d2nPA_pos_def`)**: positive definiteness of `D2nPA n hn`.
* **Main Theorem (`thm:main`, `d2nPA_isSubfactorPlanarAlgebra`, `d2nPA_main_theorem`)**:
  `D2nPA n hn` is an unshaded subfactor planar algebra with principal graph `D_{2n}` and
  self-adjoint generator `S`.
-/

public section

namespace Papers.arxiv_0808_0764

open UnshadedPlanarAlgebra

/-! ### Part 1: Traces, Trivalent Step Morphisms, and Theta-Symbols (Definition 4.15) -/

/-- Exact closed trace of each minimal projection of `D2nPA n hn`:
`tr(f^{(k)}) = [k + 1]_q` and `tr(P) = tr(Q) = [2n - 1]_q / 2`. -/
theorem rightTrace_d2nObj (n : ℕ) (hn : 2 ≤ n) (i : D2nLabel n) :
    (D2nPA n hn).rightTrace (d2nObj n hn i).proj =
      (d2nTraceReal n i : ℂ) • (D2nPA n hn).id 0 := by
  cases i with
  | jw k =>
    have hk := k.isLt
    -- the projection of `.jw k` is `jwPA n k.val`
    change (D2nPA n hn).rightTrace ((D2nPA n hn).jwPA n k.val) = (qNumReal n (k.val + 1) : ℂ) • _
    rw [(D2nPA n hn).rightTrace_jwPA (d2nPA_delta n hn) (by omega), qNum_eq_ofReal]
  | P =>
    change (D2nPA n hn).rightTrace (projP n hn) = -- the projection of `.P` is `projP`
      (((2 : ℝ)⁻¹ * qNumReal n (2 * n - 1) : ℝ) : ℂ) • (D2nPA n hn).id 0
    rw [rightTrace_projP, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_ofNat,
      ← qNum_eq_ofReal]
  | Q =>
    change (D2nPA n hn).rightTrace (projQ n hn) = -- the projection of `.Q` is `projQ`
      (((2 : ℝ)⁻¹ * qNumReal n (2 * n - 1) : ℝ) : ℂ) • (D2nPA n hn).id 0
    rw [rightTrace_projQ, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_ofNat,
      ← qNum_eq_ofReal]

lemma d2nThetaReal_jw_succ (n : ℕ) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k < 2 * n - 2) :
    d2nThetaReal n (.jw ⟨k - 1, by omega⟩) (.jw ⟨k, hk2⟩) =
      d2nTraceReal n (.jw ⟨k, hk2⟩) := by
  dsimp only [d2nThetaReal]
  rw [ite_eq_left (by omega)]

lemma d2nThetaReal_jw_P (n : ℕ) (hn : 2 ≤ n) :
    d2nThetaReal n (.jw ⟨2 * n - 3, by omega⟩) .P = d2nTraceReal n .P := by rfl

lemma d2nThetaReal_jw_Q (n : ℕ) (hn : 2 ≤ n) :
    d2nThetaReal n (.jw ⟨2 * n - 3, by omega⟩) .Q = d2nTraceReal n .Q := by rfl

/-- Canonical downward trivalent step morphism `q → p ⊗ X` for a neighbor
`q = (d2nNeighbors n hn p).get j` of `p`, extracted from `matIsoD2nObjTensorX`. -/
noncomputable def d2nStepDown (n : ℕ) (hn : 2 ≤ n) (p : D2nLabel n)
    (j : Fin (d2nNeighbors n hn p).length) :
    ProjHom (d2nObj n hn ((d2nNeighbors n hn p).get j))
      ((d2nObj n hn p).tensor (ProjObj.X (D2nPA n hn))) :=
  ProjHom.eqCast
    (by simp only [List.get_eq_getElem, List.getElem_map, Fin.val_cast])
    rfl
    ((matIsoD2nObjTensorX n hn p).inv (j.cast (List.length_map _).symm) ⟨0, by simp⟩)

/-- Canonical upward trivalent step morphism `p ⊗ X → q`, defined as the adjoint of
`d2nStepDown n hn p j`. -/
noncomputable def d2nStepUp (n : ℕ) (hn : 2 ≤ n) (p : D2nLabel n)
    (j : Fin (d2nNeighbors n hn p).length) :
    ProjHom ((d2nObj n hn p).tensor (ProjObj.X (D2nPA n hn)))
      (d2nObj n hn ((d2nNeighbors n hn p).get j)) :=
  ⟨StarPlanarAlgebra.adj (d2nStepDown n hn p j).val,
    ProjHom.mem_iff.mpr ⟨by
      have h2 := (ProjHom.mem_iff.mp (d2nStepDown n hn p j).property).right
      have h := congrArg StarPlanarAlgebra.adj h2
      rw [StarPlanarAlgebra.adj_comp] at h
      have hadj : StarPlanarAlgebra.adj
          ((d2nObj n hn p).tensor (ProjObj.X (D2nPA n hn))).proj =
          ((d2nObj n hn p).tensor (ProjObj.X (D2nPA n hn))).proj := by
        change StarPlanarAlgebra.adj -- unfold star involution
          ((D2nPA n hn).tensor (d2nObj n hn p).proj ((D2nPA n hn).id 1)) =
          (D2nPA n hn).tensor (d2nObj n hn p).proj ((D2nPA n hn).id 1)
        rw [StarPlanarAlgebra.adj_tensor, adj_d2nObj n hn p, StarPlanarAlgebra.adj_id]
      rw [hadj] at h
      exact h,
    by
      have h1 := (ProjHom.mem_iff.mp (d2nStepDown n hn p j).property).left
      have h := congrArg StarPlanarAlgebra.adj h1
      rw [StarPlanarAlgebra.adj_comp, adj_d2nObj n hn _] at h
      exact h⟩⟩

lemma d2nStepUp_val (n : ℕ) (hn : 2 ≤ n) (p : D2nLabel n)
    (j : Fin (d2nNeighbors n hn p).length) :
    (d2nStepUp n hn p j).val = StarPlanarAlgebra.adj (d2nStepDown n hn p j).val := by rfl

lemma adj_d2nStepUp_val (n : ℕ) (hn : 2 ≤ n) (p : D2nLabel n)
    (j : Fin (d2nNeighbors n hn p).length) :
    StarPlanarAlgebra.adj (d2nStepUp n hn p j).val = (d2nStepDown n hn p j).val := by
  rw [d2nStepUp_val, StarPlanarAlgebra.adj_adj]

/-- Underlying planar-algebra morphism of `d2nStepDown`, with explicit `+ 1` target strands. -/
noncomputable def d2nStepDownVal (n : ℕ) (hn : 2 ≤ n) (p : D2nLabel n)
    (j : Fin (d2nNeighbors n hn p).length) :
    (D2nPA n hn).Hom (d2nObj n hn ((d2nNeighbors n hn p).get j)).strands
      ((d2nObj n hn p).strands + 1) :=
  (d2nStepDown n hn p j).val

/-- Underlying planar-algebra morphism of `d2nStepUp`, with explicit `+ 1` source strands. -/
noncomputable def d2nStepUpVal (n : ℕ) (hn : 2 ≤ n) (p : D2nLabel n)
    (j : Fin (d2nNeighbors n hn p).length) :
    (D2nPA n hn).Hom ((d2nObj n hn p).strands + 1)
      (d2nObj n hn ((d2nNeighbors n hn p).get j)).strands :=
  (d2nStepUp n hn p j).val

lemma adj_d2nStepDownVal (n : ℕ) (hn : 2 ≤ n) (p : D2nLabel n)
    (j : Fin (d2nNeighbors n hn p).length) :
    StarPlanarAlgebra.adj (d2nStepDownVal n hn p j) = d2nStepUpVal n hn p j := by
  exact (d2nStepUp_val n hn p j).symm

lemma d2nStepDownVal_left_proj (n : ℕ) (hn : 2 ≤ n) (p : D2nLabel n)
    (j : Fin (d2nNeighbors n hn p).length) :
    (D2nPA n hn).comp (d2nObj n hn ((d2nNeighbors n hn p).get j)).proj
      (d2nStepDownVal n hn p j) = d2nStepDownVal n hn p j :=
  (ProjHom.mem_iff.mp (d2nStepDown n hn p j).property).left

lemma d2nStepUpVal_right_proj (n : ℕ) (hn : 2 ≤ n) (p : D2nLabel n)
    (j : Fin (d2nNeighbors n hn p).length) :
    (D2nPA n hn).comp (d2nStepUpVal n hn p j)
      (d2nObj n hn ((d2nNeighbors n hn p).get j)).proj = d2nStepUpVal n hn p j :=
  (ProjHom.mem_iff.mp (d2nStepUp n hn p j).property).right

lemma d2nStepUpVal_left_proj (n : ℕ) (hn : 2 ≤ n) (p : D2nLabel n)
    (j : Fin (d2nNeighbors n hn p).length) :
    (D2nPA n hn).comp ((D2nPA n hn).tensor (d2nObj n hn p).proj ((D2nPA n hn).id 1))
      (d2nStepUpVal n hn p j) = d2nStepUpVal n hn p j :=
  (ProjHom.mem_iff.mp (d2nStepUp n hn p j).property).left

private lemma projHom_eqCast_val_eq {P : UnshadedPlanarAlgebra} {π₁ π₂ π₁' π₂' : ProjObj P}
    (h₁ : π₁ = π₁') (h₂ : π₂ = π₂') (f : ProjHom π₁ π₂) :
    (ProjHom.eqCast h₁ h₂ f).val =
      P.castHom (congrArg ProjObj.strands h₁) (congrArg ProjObj.strands h₂) f.val := by
  subst h₁; subst h₂; rw [ProjHom.eqCast_rfl, P.castHom_rfl]

private lemma d2nStep_hom_eq_smul_up (n : ℕ) (hn : 2 ≤ n) (p : D2nLabel n)
    (j : Fin (d2nNeighbors n hn p).length) :
    let q := (d2nNeighbors n hn p).get j
    ProjHom.eqCast rfl (by simp only [List.get_eq_getElem, List.getElem_map, Fin.val_cast])
      ((matIsoD2nObjTensorX n hn p).hom ⟨0, by simp⟩ (j.cast (List.length_map _).symm)) =
    ((d2nTraceReal n q / d2nThetaReal n p q : ℝ) : ℂ) • d2nStepUp n hn p j := by
  apply ProjHom.ext
  rw [Submodule.coe_smul, d2nStepUp_val, d2nStepDown, projHom_eqCast_val_eq, projHom_eqCast_val_eq,
    StarPlanarAlgebra.adj_castHom, ← (D2nPA n hn).castHom_smul]
  exact congrArg ((D2nPA n hn).castHom rfl _) (matIso_d2nObj_tensor_X_hom_eq_adj n hn p j)

/-- **Local resolution of identity on `p ⊗ X`** (induction step of Theorem 4.17):
`p ⊗ id 1 = ∑_{q adj p} (tr(q) / θ(p̄, q, X)) • (stepUp ∘ stepDown)`. -/
theorem d2nStep_resolution (n : ℕ) (hn : 2 ≤ n) (p : D2nLabel n) :
    (∑ j : Fin (d2nNeighbors n hn p).length,
      ((d2nTraceReal n ((d2nNeighbors n hn p).get j) /
        d2nThetaReal n p ((d2nNeighbors n hn p).get j) : ℝ) : ℂ) •
        (D2nPA n hn).comp (d2nStepUp n hn p j).val (d2nStepDown n hn p j).val) =
    (D2nPA n hn).tensor (d2nObj n hn p).proj ((D2nPA n hn).id 1) := by
  let e := matIsoD2nObjTensorX n hn p
  have h := congrFun (congrFun e.hom_inv ⟨0, by simp⟩) ⟨0, by simp⟩
  rw [MatHom.comp_apply, MatHom.id_apply, dite_eq_left rfl, ProjHom.eqCast_rfl] at h
  have hv : (∑ i : Fin ((d2nNeighbors n hn p).map (d2nObj n hn)).length,
      (ProjHom.comp (e.hom ⟨0, by simp⟩ i) (e.inv i ⟨0, by simp⟩)).val) =
      (D2nPA n hn).tensor (d2nObj n hn p).proj ((D2nPA n hn).id 1) := by
    have hv' := congrArg Subtype.val h
    rw [Submodule.coe_sum, ProjHom.id_val] at hv'
    exact hv'
  rw [← hv]
  refine Fintype.sum_equiv (finCongr (List.length_map _).symm)
    (fun j : Fin (d2nNeighbors n hn p).length ↦
      ((d2nTraceReal n ((d2nNeighbors n hn p).get j) /
        d2nThetaReal n p ((d2nNeighbors n hn p).get j) : ℝ) : ℂ) •
        (D2nPA n hn).comp (d2nStepUp n hn p j).val (d2nStepDown n hn p j).val)
    (fun i : Fin ((d2nNeighbors n hn p).map (d2nObj n hn)).length ↦
      (ProjHom.comp (e.hom ⟨0, by simp⟩ i) (e.inv i ⟨0, by simp⟩)).val) fun j ↦ ?_
  have hterm := d2nStep_hom_eq_smul_up n hn p j
  have hcomp : ProjHom.comp
      ((matIsoD2nObjTensorX n hn p).hom ⟨0, by simp⟩ (j.cast (List.length_map _).symm))
      ((matIsoD2nObjTensorX n hn p).inv (j.cast (List.length_map _).symm) ⟨0, by simp⟩) =
      ((d2nTraceReal n ((d2nNeighbors n hn p).get j) /
        d2nThetaReal n p ((d2nNeighbors n hn p).get j) : ℝ) : ℂ) •
        ProjHom.comp (d2nStepUp n hn p j) (d2nStepDown n hn p j) := by
    have hq : ((d2nNeighbors n hn p).map (d2nObj n hn)).get (j.cast (List.length_map _).symm) =
        d2nObj n hn ((d2nNeighbors n hn p).get j) := by
      simp only [List.get_eq_getElem, List.getElem_map, Fin.val_cast]
    have h1 : ProjHom.comp
        ((matIsoD2nObjTensorX n hn p).hom ⟨0, by simp⟩ (j.cast (List.length_map _).symm))
        ((matIsoD2nObjTensorX n hn p).inv (j.cast (List.length_map _).symm) ⟨0, by simp⟩) =
        ProjHom.comp
          (ProjHom.eqCast rfl hq
            ((matIsoD2nObjTensorX n hn p).hom ⟨0, by simp⟩
              (j.cast (List.length_map _).symm)))
          (ProjHom.eqCast hq rfl
            ((matIsoD2nObjTensorX n hn p).inv (j.cast (List.length_map _).symm)
              ⟨0, by simp⟩)) := by
      apply ProjHom.ext
      rw [ProjHom.comp_val, ProjHom.comp_val, projHom_eqCast_val_eq, projHom_eqCast_val_eq,
        (D2nPA n hn).castHom_comp_mid (congrArg ProjObj.strands hq),
        (D2nPA n hn).castHom_trans, (D2nPA n hn).castHom_rfl]
    rw [h1, hterm]
    apply ProjHom.ext
    rw [ProjHom.comp_val, Submodule.coe_smul, Submodule.coe_smul, ProjHom.comp_val,
      (D2nPA n hn).comp_smul_left]
    rfl
  -- the right side is the underlying morphism of the composite entry
  change _ = (ProjHom.comp (e.hom ⟨0, by simp⟩ (j.cast (List.length_map _).symm))
      (e.inv (j.cast (List.length_map _).symm) ⟨0, by simp⟩)).val
  rw [hcomp, Submodule.coe_smul, ProjHom.comp_val]

/-- **Open theta-symbol identity** (Theorem 4.18):
`stepDown ∘ stepUp = (θ(p̄, q, X) / tr(q)) • q`. -/
theorem d2nStep_open_theta (n : ℕ) (hn : 2 ≤ n) (p : D2nLabel n)
    (j : Fin (d2nNeighbors n hn p).length) :
    let q := (d2nNeighbors n hn p).get j
    (D2nPA n hn).comp (d2nStepDown n hn p j).val (d2nStepUp n hn p j).val =
      ((d2nThetaReal n p q / d2nTraceReal n q : ℝ) : ℂ) • (d2nObj n hn q).proj := by
  let q := (d2nNeighbors n hn p).get j
  let e := matIsoD2nObjTensorX n hn p
  have hadj : d2nAdj n p q := (mem_d2nNeighbors_iff n hn p q).mp (List.get_mem _ j)
  have htr : d2nTraceReal n q ≠ 0 := ne_of_gt (d2nTraceReal_pos n hn q)
  have hth : d2nThetaReal n p q ≠ 0 := ne_of_gt (d2nThetaReal_pos n hn hadj)
  have h := congrFun (congrFun e.inv_hom (j.cast (List.length_map _).symm))
    (j.cast (List.length_map _).symm)
  rw [MatHom.comp_apply, MatHom.id_apply, dite_eq_left rfl, ProjHom.eqCast_rfl] at h
  change (∑ r : Fin 1, _) = _ at h -- entry of `h` as a sum over `Fin 1`
  rw [Fin.sum_univ_one] at h
  have hq : ((d2nNeighbors n hn p).map (d2nObj n hn)).get (j.cast (List.length_map _).symm) =
      d2nObj n hn q := by
    simp only [q, List.get_eq_getElem, List.getElem_map, Fin.val_cast]
  have hcast : ProjHom.comp (d2nStepDown n hn p j)
      (ProjHom.eqCast rfl hq (e.hom ⟨0, by simp⟩ (j.cast (List.length_map _).symm))) =
      ProjHom.id (d2nObj n hn q) := by
    apply ProjHom.ext
    rw [ProjHom.comp_val, d2nStepDown, projHom_eqCast_val_eq, projHom_eqCast_val_eq,
      (D2nPA n hn).castHom_comp (congrArg ProjObj.strands hq) rfl (congrArg ProjObj.strands hq)]
    have hv : (D2nPA n hn).comp
        ((matIsoD2nObjTensorX n hn p).inv (j.cast (List.length_map _).symm) ⟨0, by simp⟩).val
        ((matIsoD2nObjTensorX n hn p).hom ⟨0, by simp⟩ (j.cast (List.length_map _).symm)).val =
        (((d2nNeighbors n hn p).map (d2nObj n hn)).get (j.cast (List.length_map _).symm)).proj := by
      have hv' := congrArg Subtype.val h
      rw [ProjHom.comp_val, ProjHom.id_val] at hv'
      exact hv'
    dsimp only [e]
    rw [hv, ProjHom.id_val]
    have haux : ∀ (π : ProjObj (D2nPA n hn)) (hπ : π = d2nObj n hn q),
        (D2nPA n hn).castHom (congrArg ProjObj.strands hπ) (congrArg ProjObj.strands hπ) π.proj =
          (d2nObj n hn q).proj := by
      intro π hπ; subst hπ; exact (D2nPA n hn).castHom_rfl _
    exact haux _ hq
  rw [d2nStep_hom_eq_smul_up n hn p j] at hcast
  have hv : (D2nPA n hn).comp (d2nStepDown n hn p j).val
      (((d2nTraceReal n q / d2nThetaReal n p q : ℝ) : ℂ) • (d2nStepUp n hn p j).val) =
      (d2nObj n hn q).proj := by
    have hv' := congrArg Subtype.val hcast
    rw [ProjHom.comp_val, Submodule.coe_smul, ProjHom.id_val] at hv'
    exact hv'
  rw [(D2nPA n hn).comp_smul_right] at hv
  have hmul := congrArg (((d2nThetaReal n p q / d2nTraceReal n q : ℝ) : ℂ) • ·) hv
  rw [smul_smul, ← Complex.ofReal_mul] at hmul
  have hinv : (d2nThetaReal n p q / d2nTraceReal n q) *
      (d2nTraceReal n q / d2nThetaReal n p q) = 1 := by field_simp [htr, hth]
  rw [hinv, Complex.ofReal_one, one_smul] at hmul
  exact hmul

/-- **Closed theta-symbol evaluation (Definition 4.15)**:
`tr(stepDown ∘ stepUp) = θ(p̄, q, X) • id 0`. -/
theorem d2nStep_closed_theta (n : ℕ) (hn : 2 ≤ n) (p : D2nLabel n)
    (j : Fin (d2nNeighbors n hn p).length) :
    let q := (d2nNeighbors n hn p).get j
    (D2nPA n hn).rightTrace
        ((D2nPA n hn).comp (d2nStepDown n hn p j).val (d2nStepUp n hn p j).val) =
      (d2nThetaReal n p q : ℂ) • (D2nPA n hn).id 0 := by
  let q := (d2nNeighbors n hn p).get j
  have htr : d2nTraceReal n q ≠ 0 := ne_of_gt (d2nTraceReal_pos n hn q)
  rw [d2nStep_open_theta n hn p j, (D2nPA n hn).rightTrace_smul, rightTrace_d2nObj n hn q,
    smul_smul, ← Complex.ofReal_mul, div_mul_cancel₀ _ htr]

/-! ### Part 2: Paths on $D_{2n}$ and Tree Diagrams (Definition 4.16) -/

/-- A length-`k` path on the principal graph `D_{2n}` from `f^{(0)}` to `p`. -/
inductive D2nPathTo (n : ℕ) (hn : 2 ≤ n) : ℕ → D2nLabel n → Type
  | nil : D2nPathTo n hn 0 (.jw ⟨0, by omega⟩)
  | snoc {k : ℕ} {p : D2nLabel n} (γ : D2nPathTo n hn k p)
      (j : Fin (d2nNeighbors n hn p).length) :
      D2nPathTo n hn (k + 1) ((d2nNeighbors n hn p).get j)

/-- A length-`k` path on `D_{2n}` starting at `f^{(0)}` with arbitrary endpoint `γ.1`.
(For `k ≥ 1`, step 1 necessarily visits `X = f^{(1)}`, matching `Γ_{k - 1}` in Theorem 4.17.) -/
abbrev D2nPath (n : ℕ) (hn : 2 ≤ n) (k : ℕ) : Type :=
  Σ p : D2nLabel n, D2nPathTo n hn k p

/-- Closed paths of length `k` on `D_{2n}` starting and ending at `f^{(0)}`. -/
abbrev D2nClosedPath (n : ℕ) (hn : 2 ≤ n) (k : ℕ) : Type :=
  { γ : D2nPath n hn k // γ.1 = .jw ⟨0, by omega⟩ }

/-- Equivalence identifying `D2nPath n hn 0` with `Unit`. -/
def d2nPathZeroEquiv (n : ℕ) (hn : 2 ≤ n) : D2nPath n hn 0 ≃ Unit where
  toFun | ⟨_, .nil⟩ => ()
  invFun := fun _ ↦ ⟨.jw ⟨0, by omega⟩, .nil⟩
  left_inv | ⟨_, .nil⟩ => rfl
  right_inv | () => rfl

/-- Equivalence splitting a length-`(k + 1)` path into its length-`k` prefix and final step. -/
def d2nPathSuccEquiv (n : ℕ) (hn : 2 ≤ n) (k : ℕ) :
    D2nPath n hn (k + 1) ≃ Σ γ : D2nPath n hn k, Fin (d2nNeighbors n hn γ.1).length where
  toFun | ⟨_, .snoc γ j⟩ => ⟨⟨_, γ⟩, j⟩
  invFun | ⟨⟨_, γ⟩, j⟩ => ⟨_, .snoc γ j⟩
  left_inv | ⟨_, .snoc _ _⟩ => rfl
  right_inv | ⟨⟨_, _⟩, _⟩ => rfl

instance instDecidableEqD2nPath (n : ℕ) (hn : 2 ≤ n) : ∀ k, DecidableEq (D2nPath n hn k)
  | 0 => fun a b ↦
      decidable_of_iff (d2nPathZeroEquiv n hn a = d2nPathZeroEquiv n hn b)
        (d2nPathZeroEquiv n hn).injective.eq_iff
  | k + 1 => fun a b ↦
      haveI := instDecidableEqD2nPath n hn k
      decidable_of_iff (d2nPathSuccEquiv n hn k a = d2nPathSuccEquiv n hn k b)
        (d2nPathSuccEquiv n hn k).injective.eq_iff

instance instFintypeD2nPath (n : ℕ) (hn : 2 ≤ n) : ∀ k, Fintype (D2nPath n hn k)
  | 0 => Fintype.ofEquiv Unit (d2nPathZeroEquiv n hn).symm
  | k + 1 =>
      haveI := instFintypeD2nPath n hn k
      Fintype.ofEquiv _ (d2nPathSuccEquiv n hn k).symm

/-- **Definition 4.16 (downward tree diagram)**: morphism `Hom((d2nObj p).strands, k)`. -/
noncomputable def treeDown (n : ℕ) (hn : 2 ≤ n) :
    ∀ {k : ℕ} {p : D2nLabel n}, D2nPathTo n hn k p →
      (D2nPA n hn).Hom (d2nObj n hn p).strands k
  | 0, _, .nil => (D2nPA n hn).id 0
  | _ + 1, _, .snoc (p := p) γ j =>
      (D2nPA n hn).comp (d2nStepDownVal n hn p j)
        ((D2nPA n hn).tensor (treeDown n hn γ) ((D2nPA n hn).id 1))

/-- **Definition 4.16 (upward tree diagram)**: morphism `Hom(k, (d2nObj p).strands)`,
which is the adjoint of `treeDown n hn γ`. -/
noncomputable def treeUp (n : ℕ) (hn : 2 ≤ n) :
    ∀ {k : ℕ} {p : D2nLabel n}, D2nPathTo n hn k p →
      (D2nPA n hn).Hom k (d2nObj n hn p).strands
  | 0, _, .nil => (D2nPA n hn).id 0
  | _ + 1, _, .snoc (p := p) γ j =>
      (D2nPA n hn).comp ((D2nPA n hn).tensor (treeUp n hn γ) ((D2nPA n hn).id 1))
        (d2nStepUpVal n hn p j)

lemma treeDown_snoc (n : ℕ) (hn : 2 ≤ n) {k : ℕ} {p : D2nLabel n}
    (γ : D2nPathTo n hn k p) (j : Fin (d2nNeighbors n hn p).length) :
    treeDown n hn (.snoc γ j) =
      (D2nPA n hn).comp (d2nStepDownVal n hn p j)
        ((D2nPA n hn).tensor (treeDown n hn γ) ((D2nPA n hn).id 1)) := by rfl

lemma treeUp_snoc (n : ℕ) (hn : 2 ≤ n) {k : ℕ} {p : D2nLabel n}
    (γ : D2nPathTo n hn k p) (j : Fin (d2nNeighbors n hn p).length) :
    treeUp n hn (.snoc γ j) =
      (D2nPA n hn).comp ((D2nPA n hn).tensor (treeUp n hn γ) ((D2nPA n hn).id 1))
        (d2nStepUpVal n hn p j) := by rfl

lemma treeDown_left_proj (n : ℕ) (hn : 2 ≤ n) :
    ∀ {k : ℕ} {p : D2nLabel n} (γ : D2nPathTo n hn k p),
      (D2nPA n hn).comp (d2nObj n hn p).proj (treeDown n hn γ) = treeDown n hn γ
  | 0, _, .nil => by
      -- the `.jw 0` projection is `jwPA n 0`; `treeDown .nil` is `id 0`
      change (D2nPA n hn).comp ((D2nPA n hn).jwPA n 0) ((D2nPA n hn).id 0) = (D2nPA n hn).id 0
      rw [(D2nPA n hn).jwPA_zero, (D2nPA n hn).id_comp]
  | _ + 1, _, .snoc (p := p) γ j => by
      rw [treeDown_snoc, ← (D2nPA n hn).comp_assoc, d2nStepDownVal_left_proj]

lemma treeUp_right_proj (n : ℕ) (hn : 2 ≤ n) :
    ∀ {k : ℕ} {p : D2nLabel n} (γ : D2nPathTo n hn k p),
      (D2nPA n hn).comp (treeUp n hn γ) (d2nObj n hn p).proj = treeUp n hn γ
  | 0, _, .nil => by
      -- the `.jw 0` projection is `jwPA n 0`; `treeUp .nil` is `id 0`
      change (D2nPA n hn).comp ((D2nPA n hn).id 0) ((D2nPA n hn).jwPA n 0) = (D2nPA n hn).id 0
      rw [(D2nPA n hn).jwPA_zero, (D2nPA n hn).id_comp]
  | _ + 1, _, .snoc (p := p) γ j => by
      rw [treeUp_snoc, (D2nPA n hn).comp_assoc, d2nStepUpVal_right_proj]

lemma adj_treeDown (n : ℕ) (hn : 2 ≤ n) :
    ∀ {k : ℕ} {p : D2nLabel n} (γ : D2nPathTo n hn k p),
      StarPlanarAlgebra.adj (treeDown n hn γ) = treeUp n hn γ
  | 0, _, .nil => StarPlanarAlgebra.adj_id 0
  | _ + 1, _, .snoc (p := p) γ j => by
      rw [treeDown_snoc, treeUp_snoc, StarPlanarAlgebra.adj_comp, StarPlanarAlgebra.adj_tensor,
        adj_treeDown n hn γ, StarPlanarAlgebra.adj_id, adj_d2nStepDownVal]

/-- Weight `∏ (tr(γ_{i+1}) / θ(γ̄_i, γ_{i+1}, X))` of a path `γ` in Theorem 4.17. -/
noncomputable def treeWeightReal (n : ℕ) (hn : 2 ≤ n) :
    ∀ {k : ℕ} {p : D2nLabel n}, D2nPathTo n hn k p → ℝ
  | 0, _, .nil => 1
  | _ + 1, _, .snoc (p := p) γ j =>
      let q := (d2nNeighbors n hn p).get j
      treeWeightReal n hn γ * (d2nTraceReal n q / d2nThetaReal n p q)

/-- Squared norm `∏ (θ(γ̄_i, γ_{i+1}, X) / tr(γ_{i+1}))` of a tree diagram in Theorem 4.18. -/
noncomputable def treeNormReal (n : ℕ) (hn : 2 ≤ n) :
    ∀ {k : ℕ} {p : D2nLabel n}, D2nPathTo n hn k p → ℝ
  | 0, _, .nil => 1
  | _ + 1, _, .snoc (p := p) γ j =>
      let q := (d2nNeighbors n hn p).get j
      treeNormReal n hn γ * (d2nThetaReal n p q / d2nTraceReal n q)

lemma treeWeightReal_pos (n : ℕ) (hn : 2 ≤ n) :
    ∀ {k : ℕ} {p : D2nLabel n} (γ : D2nPathTo n hn k p), 0 < treeWeightReal n hn γ
  | 0, _, .nil => zero_lt_one
  | _ + 1, _, .snoc γ j =>
      mul_pos (treeWeightReal_pos n hn γ)
        (div_pos (d2nTraceReal_pos n hn _)
          (d2nThetaReal_pos n hn ((mem_d2nNeighbors_iff n hn _ _).mp (List.get_mem _ j))))

lemma treeNormReal_pos (n : ℕ) (hn : 2 ≤ n) :
    ∀ {k : ℕ} {p : D2nLabel n} (γ : D2nPathTo n hn k p), 0 < treeNormReal n hn γ
  | 0, _, .nil => zero_lt_one
  | _ + 1, _, .snoc γ j =>
      mul_pos (treeNormReal_pos n hn γ)
        (div_pos (d2nThetaReal_pos n hn ((mem_d2nNeighbors_iff n hn _ _).mp (List.get_mem _ j)))
          (d2nTraceReal_pos n hn _))

/-! ### Part 3: Theorem 4.17 (Identity Decomposition into Tree Diagrams) -/

/-- **Theorem 4.17 (`thm:identity-tree`)**: The `k`-strand identity decomposes as a weighted sum of
tree diagrams over all length-`k` paths `γ` on `D_{2n}` starting at `f^{(0)}`. -/
theorem d2nPA_id_eq_sum_tree (n : ℕ) (hn : 2 ≤ n) :
    ∀ k : ℕ,
      (D2nPA n hn).id k =
        ∑ γ : D2nPath n hn k,
          (treeWeightReal n hn γ.2 : ℂ) •
            (D2nPA n hn).comp (treeUp n hn γ.2) (treeDown n hn γ.2)
  | 0 => by
      rw [Fintype.sum_equiv (d2nPathZeroEquiv n hn) _ (fun _ ↦ (D2nPA n hn).id 0)]
      · simp
      · rintro ⟨_, γ⟩; cases γ
        -- the weight and trees of the empty path are `1` and `id 0`
        change (1 : ℂ) • (D2nPA n hn).comp ((D2nPA n hn).id 0) ((D2nPA n hn).id 0) = _
        rw [one_smul, (D2nPA n hn).id_comp]
  | k + 1 => by
      set P := D2nPA n hn
      have ih := d2nPA_id_eq_sum_tree n hn k
      rw [← P.tensor_id k 1, ih]
      have h1 : P.tensor (∑ γ : D2nPath n hn k, (treeWeightReal n hn γ.2 : ℂ) •
          P.comp (treeUp n hn γ.2) (treeDown n hn γ.2)) (P.id 1) =
          ∑ γ : D2nPath n hn k, (treeWeightReal n hn γ.2 : ℂ) •
            P.tensor (P.comp (treeUp n hn γ.2) (treeDown n hn γ.2)) (P.id 1) := by
        have hlin : ∀ (s : Finset (D2nPath n hn k)) (f : D2nPath n hn k → P.Hom k k),
            P.tensor (∑ x ∈ s, f x) (P.id 1) = ∑ x ∈ s, P.tensor (f x) (P.id 1) := by
          intro s f
          classical
          induction s using Finset.induction_on with
          | empty => simp [P.tensor_zero_left]
          | insert a s ha ihs =>
            rw [Finset.sum_insert ha, P.tensor_add_left, ihs, Finset.sum_insert ha]
        rw [hlin]
        refine Finset.sum_congr rfl fun γ _ ↦ P.tensor_smul_left _ _ _
      rw [Fintype.sum_equiv (d2nPathSuccEquiv n hn k) _
        (fun x : Σ γ : D2nPath n hn k, Fin (d2nNeighbors n hn γ.1).length ↦
          (treeWeightReal n hn (.snoc x.fst.snd x.snd) : ℂ) •
            P.comp (treeUp n hn (.snoc x.fst.snd x.snd)) (treeDown n hn (.snoc x.fst.snd x.snd)))
        (fun γ ↦ by rcases γ with ⟨_, γ⟩; cases γ; rfl)]
      rw [Fintype.sum_sigma, h1]
      refine Finset.sum_congr rfl fun γ _ ↦ ?_
      have habs : P.comp (treeUp n hn γ.2) (treeDown n hn γ.2) =
          P.comp (treeUp n hn γ.2) (P.comp (d2nObj n hn γ.1).proj (treeDown n hn γ.2)) := by
        rw [treeDown_left_proj n hn γ.2]
      have hmid : P.tensor (P.comp (treeUp n hn γ.2)
          (P.comp (d2nObj n hn γ.1).proj (treeDown n hn γ.2))) (P.id 1) =
          P.comp (P.tensor (treeUp n hn γ.2) (P.id 1))
            (P.comp (P.tensor (d2nObj n hn γ.1).proj (P.id 1))
              (P.tensor (treeDown n hn γ.2) (P.id 1))) := by
        rw [P.tensor_comp, P.tensor_comp, P.id_comp, P.id_comp]
      have hres : P.tensor (d2nObj n hn γ.1).proj (P.id 1) =
          ∑ j : Fin (d2nNeighbors n hn γ.1).length,
            ((d2nTraceReal n ((d2nNeighbors n hn γ.1).get j) /
              d2nThetaReal n γ.1 ((d2nNeighbors n hn γ.1).get j) : ℝ) : ℂ) •
              P.comp (d2nStepUpVal n hn γ.1 j) (d2nStepDownVal n hn γ.1 j) :=
        (d2nStep_resolution n hn γ.1).symm
      rw [habs, hmid, hres]
      have hlinL : ∀ (s : Finset (Fin (d2nNeighbors n hn γ.1).length))
          (f : Fin (d2nNeighbors n hn γ.1).length →
            P.Hom ((d2nObj n hn γ.1).strands + 1) ((d2nObj n hn γ.1).strands + 1)),
          P.comp (P.tensor (treeUp n hn γ.2) (P.id 1))
            (P.comp (∑ j ∈ s, f j) (P.tensor (treeDown n hn γ.2) (P.id 1))) =
          ∑ j ∈ s, P.comp (P.tensor (treeUp n hn γ.2) (P.id 1))
            (P.comp (f j) (P.tensor (treeDown n hn γ.2) (P.id 1))) := by
        intro s f
        classical
        induction s using Finset.induction_on with
        | empty => simp [P.comp_zero_left, P.comp_zero_right]
        | insert a s ha ihs =>
          rw [Finset.sum_insert ha, P.comp_add_left, P.comp_add_right, ihs, Finset.sum_insert ha]
      rw [hlinL, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [P.comp_smul_left, P.comp_smul_right, smul_smul, ← Complex.ofReal_mul]
      -- the product of weights is `treeWeightReal` of `.snoc γ.2 j`
      change (treeWeightReal n hn (.snoc γ.2 j) : ℂ) • _ =
        (treeWeightReal n hn (.snoc γ.2 j) : ℂ) • _
      congr 1
      rw [treeUp_snoc, treeDown_snoc, P.comp_assoc, P.comp_assoc]

/-! ### Part 4: Theorem 4.18 (Positive Orthogonal Basis of Tree Diagrams) -/

/-- General orthogonality and norm identity for tree diagrams with arbitrary endpoints `q₁, q₂`:
`treeDown γ₁ ∘ treeUp γ₂ = δ_{γ₁, γ₂} • treeNormReal(γ₁) • q₁`. -/
theorem treeDown_comp_treeUp (n : ℕ) (hn : 2 ≤ n) :
    ∀ {k : ℕ} {q₁ q₂ : D2nLabel n} (γ₁ : D2nPathTo n hn k q₁) (γ₂ : D2nPathTo n hn k q₂),
      (D2nPA n hn).comp (treeDown n hn γ₁) (treeUp n hn γ₂) =
      if h : (⟨q₁, γ₁⟩ : D2nPath n hn k) = ⟨q₂, γ₂⟩ then
        (treeNormReal n hn γ₁ : ℂ) •
          (D2nPA n hn).castHom rfl (congrArg (fun x ↦ (d2nObj n hn x.fst).strands) h)
            (d2nObj n hn q₁).proj
      else 0
  | 0, _, _, .nil, .nil => by
      rw [dite_eq_left rfl, (D2nPA n hn).castHom_rfl]
      simp only [treeNormReal, Complex.ofReal_one, one_smul]
      -- the trees of `.nil` are `id 0`; the `.jw 0` projection is `jwPA n 0`
      change (D2nPA n hn).comp ((D2nPA n hn).id 0) ((D2nPA n hn).id 0) = (D2nPA n hn).jwPA n 0
      rw [(D2nPA n hn).id_comp, (D2nPA n hn).jwPA_zero]
  | k + 1, _, _, .snoc (p := p₁) γ₁ j₁, .snoc (p := p₂) γ₂ j₂ => by
      rw [treeDown_snoc, treeUp_snoc, (D2nPA n hn).comp_assoc,
        ← (D2nPA n hn).comp_assoc ((D2nPA n hn).tensor (treeDown n hn γ₁) ((D2nPA n hn).id 1)),
        (D2nPA n hn).tensor_comp, (D2nPA n hn).id_comp]
      have hih := treeDown_comp_treeUp n hn γ₁ γ₂
      by_cases hγ : (⟨p₁, γ₁⟩ : D2nPath n hn k) = ⟨p₂, γ₂⟩
      · have hp : p₁ = p₂ := congrArg Sigma.fst hγ
        subst hp
        have hγ' : γ₁ = γ₂ := eq_of_heq (Sigma.mk.inj_iff.mp hγ).right
        subst hγ'
        rw [dite_eq_left rfl, (D2nPA n hn).castHom_rfl] at hih
        rw [hih, (D2nPA n hn).tensor_smul_left, (D2nPA n hn).comp_smul_left,
          (D2nPA n hn).comp_smul_right, d2nStepUpVal_left_proj]
        by_cases hj : j₁ = j₂
        · subst hj
          rw [dite_eq_left rfl, (D2nPA n hn).castHom_rfl]
          have htheta : (D2nPA n hn).comp (d2nStepDownVal n hn p₁ j₁)
              (d2nStepUpVal n hn p₁ j₁) =
              ((d2nThetaReal n p₁ ((d2nNeighbors n hn p₁).get j₁) /
                d2nTraceReal n ((d2nNeighbors n hn p₁).get j₁) : ℝ) : ℂ) •
                (d2nObj n hn ((d2nNeighbors n hn p₁).get j₁)).proj :=
            d2nStep_open_theta n hn p₁ j₁
          rw [htheta, smul_smul, ← Complex.ofReal_mul]
          rfl
        · have hne : (⟨(d2nNeighbors n hn p₁).get j₁, D2nPathTo.snoc γ₁ j₁⟩ :
              D2nPath n hn (k + 1)) ≠ ⟨_, D2nPathTo.snoc γ₁ j₂⟩ := by
            intro h
            have h' := congrArg (d2nPathSuccEquiv n hn k) h
            dsimp only [d2nPathSuccEquiv] at h'
            exact hj (eq_of_heq (Sigma.mk.inj_iff.mp h').right)
          rw [dite_eq_right hne]
          have hqne : (d2nNeighbors n hn p₁).get j₁ ≠ (d2nNeighbors n hn p₁).get j₂ :=
            fun hq ↦ hj ((List.nodup_iff_injective_get.mp (nodup_d2nNeighbors n hn p₁)) hq)
          have hzero : (D2nPA n hn).comp (d2nStepDownVal n hn p₁ j₁)
              (d2nStepUpVal n hn p₁ j₂) = 0 := by
            let fh : ProjHom (d2nObj n hn ((d2nNeighbors n hn p₁).get j₁))
                (d2nObj n hn ((d2nNeighbors n hn p₁).get j₂)) :=
              ⟨(D2nPA n hn).comp (d2nStepDownVal n hn p₁ j₁) (d2nStepUpVal n hn p₁ j₂),
                ProjHom.mem_iff.mpr ⟨by
                  rw [← (D2nPA n hn).comp_assoc, d2nStepDownVal_left_proj],
                  by rw [(D2nPA n hn).comp_assoc, d2nStepUpVal_right_proj]⟩⟩
            have hhom : fh = 0 := @Subsingleton.elim _ (d2nObj_orthogonal n hn hqne) fh 0
            exact congrArg Subtype.val hhom
          rw [hzero, smul_zero]
      · have hne : (⟨(d2nNeighbors n hn p₁).get j₁, D2nPathTo.snoc γ₁ j₁⟩ :
            D2nPath n hn (k + 1)) ≠ ⟨_, D2nPathTo.snoc γ₂ j₂⟩ := by
          intro h
          have h' := congrArg (d2nPathSuccEquiv n hn k) h
          dsimp only [d2nPathSuccEquiv] at h'
          exact hγ (Sigma.mk.inj_iff.mp h').left
        rw [dite_eq_right hne]
        rw [dite_eq_right hγ] at hih
        rw [hih, (D2nPA n hn).tensor_zero_left, (D2nPA n hn).comp_zero_left,
          (D2nPA n hn).comp_zero_right]

/-- The tree basis element in `(D2nPA n hn).Hom 0 k` associated to a closed path
`γ : D2nClosedPath n hn k`. -/
noncomputable def treeBasisElem (n : ℕ) (hn : 2 ≤ n) {k : ℕ} (γ : D2nClosedPath n hn k) :
    (D2nPA n hn).Hom 0 k :=
  (D2nPA n hn).castHom (by rw [γ.2]; rfl) rfl (treeDown n hn γ.1.2)

lemma adj_treeBasisElem (n : ℕ) (hn : 2 ≤ n) {k : ℕ} (γ : D2nClosedPath n hn k) :
    StarPlanarAlgebra.adj (treeBasisElem n hn γ) =
      (D2nPA n hn).castHom rfl (by rw [γ.2]; rfl) (treeUp n hn γ.1.2) := by
  unfold treeBasisElem
  rw [StarPlanarAlgebra.adj_castHom, adj_treeDown]

private lemma castHom_d2nObj_jw_zero (n : ℕ) (hn : 2 ≤ n)
    (h1 h2 : (d2nObj n hn (.jw ⟨0, by omega⟩)).strands = 0) :
    (D2nPA n hn).castHom h1 h2 (d2nObj n hn (.jw ⟨0, by omega⟩)).proj = (D2nPA n hn).id 0 := by
  -- the `.jw 0` projection is `jwPA n 0` on `0` strands
  change (D2nPA n hn).castHom rfl rfl ((D2nPA n hn).jwPA n 0) = (D2nPA n hn).id 0
  rw [(D2nPA n hn).castHom_rfl, (D2nPA n hn).jwPA_zero]

/-- **Theorem 4.18 (orthogonality and positive norm)**: For any two closed paths `γ₁, γ₂`,
`treeBasisElem γ₁ ∘ (treeBasisElem γ₂)* = δ_{γ₁, γ₂} • treeNormReal(γ₁) • id 0`. -/
theorem treeBasisElem_inner (n : ℕ) (hn : 2 ≤ n) {k : ℕ} (γ₁ γ₂ : D2nClosedPath n hn k) :
    (D2nPA n hn).comp (treeBasisElem n hn γ₁)
      (StarPlanarAlgebra.adj (treeBasisElem n hn γ₂)) =
    if γ₁ = γ₂ then (treeNormReal n hn γ₁.1.2 : ℂ) • (D2nPA n hn).id 0 else 0 := by
  rw [adj_treeBasisElem n hn γ₂]
  unfold treeBasisElem
  rw [(D2nPA n hn).castHom_comp (by rw [γ₁.2]; rfl) rfl (by rw [γ₂.2]; rfl),
    treeDown_comp_treeUp n hn γ₁.1.2 γ₂.1.2]
  by_cases h : γ₁.1 = γ₂.1
  · have hsub : γ₁ = γ₂ := Subtype.ext h
    rw [dite_eq_left h, ite_eq_left hsub, (D2nPA n hn).castHom_smul, (D2nPA n hn).castHom_trans]
    rcases γ₁ with ⟨⟨p₁, γ₁⟩, hp₁⟩
    dsimp only at hp₁ ⊢
    subst hp₁
    rw [castHom_d2nObj_jw_zero n hn]
  · have hsub : γ₁ ≠ γ₂ := fun hs ↦ h (congrArg Subtype.val hs)
    rw [dite_eq_right h, ite_eq_right hsub, (D2nPA n hn).castHom_zero]

private lemma sum_dite_eq_sum_subtype {α M : Type*} [Fintype α] [AddCommMonoid M]
    (P : α → Prop) [DecidablePred P] (f : {a : α // P a} → M) :
    (∑ a : α, if h : P a then f ⟨a, h⟩ else 0) = ∑ a : {a : α // P a}, f a := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ P]
  have hzero : ∑ a ∈ Finset.univ.filter (fun x ↦ ¬ P x),
      (if h : P a then f ⟨a, h⟩ else 0) = 0 :=
    Finset.sum_eq_zero fun a ha ↦ dite_eq_right (Finset.mem_filter.mp ha).right
  rw [hzero, add_zero]
  symm
  refine Finset.sum_bij (fun x _ ↦ x.val)
    (fun x _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.property⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun a ha ↦ ⟨⟨a, (Finset.mem_filter.mp ha).right⟩, Finset.mem_univ _, rfl⟩)
    (fun x _ ↦ by rw [dite_eq_left x.property])

/-- **Theorem 4.18 (spanning)**: Every `x ∈ Hom(0, k)` is a linear combination of closed tree
diagrams `treeBasisElem γ`. -/
theorem treeBasisElem_repr (n : ℕ) (hn : 2 ≤ n) {k : ℕ} (x : (D2nPA n hn).Hom 0 k) :
    x = ∑ γ : D2nClosedPath n hn k,
      ((treeWeightReal n hn γ.1.2 : ℂ) *
        d2nEvalClosed n hn
          ((D2nPA n hn).comp x (StarPlanarAlgebra.adj (treeBasisElem n hn γ)))) •
        treeBasisElem n hn γ := by
  have hid := d2nPA_id_eq_sum_tree n hn k
  conv_lhs => rw [← (D2nPA n hn).comp_id x, hid]
  have hlin : ∀ (s : Finset (D2nPath n hn k)) (f : D2nPath n hn k → (D2nPA n hn).Hom k k),
      (D2nPA n hn).comp x (∑ γ ∈ s, f γ) = ∑ γ ∈ s, (D2nPA n hn).comp x (f γ) := by
    intro s f
    classical
    induction s using Finset.induction_on with
    | empty => simp [(D2nPA n hn).comp_zero_right]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, (D2nPA n hn).comp_add_right, ih, Finset.sum_insert ha]
  rw [hlin]
  have hterm : ∀ γ : D2nPath n hn k,
      (D2nPA n hn).comp x ((treeWeightReal n hn γ.2 : ℂ) •
        (D2nPA n hn).comp (treeUp n hn γ.2) (treeDown n hn γ.2)) =
      if h0 : γ.1 = .jw ⟨0, by omega⟩ then
        ((treeWeightReal n hn γ.2 : ℂ) *
          d2nEvalClosed n hn ((D2nPA n hn).comp x
            (StarPlanarAlgebra.adj (treeBasisElem n hn ⟨γ, h0⟩)))) •
          treeBasisElem n hn ⟨γ, h0⟩
      else 0 := by
    rintro ⟨p, γ⟩
    rw [(D2nPA n hn).comp_smul_right, ← (D2nPA n hn).comp_assoc]
    by_cases h0 : p = .jw ⟨0, by omega⟩
    · subst h0
      rw [dite_eq_left rfl]
      set γc : D2nClosedPath n hn k := ⟨⟨.jw ⟨0, by omega⟩, γ⟩, rfl⟩
      have hstr : (d2nObj n hn (.jw ⟨0, by omega⟩)).strands = 0 := rfl
      have hcomp_eq : (D2nPA n hn).comp ((D2nPA n hn).comp x (treeUp n hn γ)) (treeDown n hn γ) =
          (D2nPA n hn).comp ((D2nPA n hn).comp x (StarPlanarAlgebra.adj (treeBasisElem n hn γc)))
            (treeBasisElem n hn γc) := by
        rw [adj_treeBasisElem n hn γc]
        unfold treeBasisElem
        rw [← (D2nPA n hn).castHom_rfl x,
          (D2nPA n hn).castHom_comp rfl rfl hstr,
          (D2nPA n hn).castHom_comp_mid hstr,
          (D2nPA n hn).castHom_trans, (D2nPA n hn).castHom_rfl, (D2nPA n hn).castHom_rfl]
      dsimp only
      rw [hcomp_eq]
      have heval : (D2nPA n hn).comp x (StarPlanarAlgebra.adj (treeBasisElem n hn γc)) =
          d2nEvalClosed n hn
            ((D2nPA n hn).comp x (StarPlanarAlgebra.adj (treeBasisElem n hn γc))) •
              (D2nPA n hn).id 0 := by
        conv_lhs =>
          rw [← (d2nEvalClosed n hn).symm_apply_apply
            ((D2nPA n hn).comp x (StarPlanarAlgebra.adj (treeBasisElem n hn γc)))]
        exact d2nEvalClosed_symm_apply n hn _
      conv_lhs => rw [heval]
      rw [(D2nPA n hn).comp_smul_left, (D2nPA n hn).id_comp, smul_smul]
    · rw [dite_eq_right h0]
      have hzero : (D2nPA n hn).comp x (treeUp n hn γ) = 0 := by
        let x0 : (D2nPA n hn).Hom (d2nObj n hn (.jw ⟨0, by omega⟩)).strands k := x
        let xh : ProjHom (d2nObj n hn (.jw ⟨0, by omega⟩)) (d2nObj n hn p) :=
          ⟨(D2nPA n hn).comp x0 (treeUp n hn γ), ProjHom.mem_iff.mpr ⟨by
            have h0p : (d2nObj n hn (.jw ⟨0, by omega⟩)).proj = (D2nPA n hn).id 0 :=
              (D2nPA n hn).jwPA_zero n
            rw [h0p]
            exact (D2nPA n hn).id_comp _,
            by rw [(D2nPA n hn).comp_assoc, treeUp_right_proj n hn γ]⟩⟩
        have hsub := d2nObj_orthogonal n hn (Ne.symm h0)
        have hxh : xh = 0 := @Subsingleton.elim _ hsub xh 0
        exact congrArg Subtype.val hxh
      rw [hzero, (D2nPA n hn).comp_zero_left, smul_zero]
  simp_rw [hterm]
  exact sum_dite_eq_sum_subtype (fun γ : D2nPath n hn k ↦ γ.1 = .jw ⟨0, by omega⟩)
    (fun γ : D2nClosedPath n hn k ↦
      ((treeWeightReal n hn γ.1.2 : ℂ) *
        d2nEvalClosed n hn ((D2nPA n hn).comp x
          (StarPlanarAlgebra.adj (treeBasisElem n hn γ)))) •
        treeBasisElem n hn γ)

/-- **Theorem 4.18 (linear independence)**: Closed tree diagrams are linearly independent. -/
theorem treeBasisElem_linearIndependent (n : ℕ) (hn : 2 ≤ n) (k : ℕ) :
    LinearIndependent ℂ (treeBasisElem n hn (k := k)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hsum γ₀
  have h := congrArg
    (fun v ↦ (D2nPA n hn).comp v (StarPlanarAlgebra.adj (treeBasisElem n hn γ₀))) hsum
  rw [(D2nPA n hn).comp_zero_left] at h
  have hlin : ∀ (s : Finset (D2nClosedPath n hn k))
      (f : D2nClosedPath n hn k → (D2nPA n hn).Hom 0 k),
      (D2nPA n hn).comp (∑ γ ∈ s, f γ) (StarPlanarAlgebra.adj (treeBasisElem n hn γ₀)) =
        ∑ γ ∈ s, (D2nPA n hn).comp (f γ) (StarPlanarAlgebra.adj (treeBasisElem n hn γ₀)) := by
    intro s f
    classical
    induction s using Finset.induction_on with
    | empty => simp [(D2nPA n hn).comp_zero_left]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, (D2nPA n hn).comp_add_left, ih, Finset.sum_insert ha]
  rw [hlin] at h
  have hterm : ∀ γ : D2nClosedPath n hn k,
      (D2nPA n hn).comp (c γ • treeBasisElem n hn γ)
        (StarPlanarAlgebra.adj (treeBasisElem n hn γ₀)) =
      if γ = γ₀ then (c γ₀ * (treeNormReal n hn γ₀.1.2 : ℂ)) • (D2nPA n hn).id 0 else 0 := by
    intro γ
    rw [(D2nPA n hn).comp_smul_left, treeBasisElem_inner n hn γ γ₀]
    split_ifs with heq
    · subst heq; rw [smul_smul]
    · rw [smul_zero]
  simp_rw [hterm] at h
  rw [Finset.sum_ite_eq' Finset.univ γ₀, ite_eq_left (Finset.mem_univ γ₀)] at h
  have hmul : c γ₀ * (treeNormReal n hn γ₀.1.2 : ℂ) = 0 := by
    by_contra hne
    have h0 : (D2nPA n hn).id 0 = 0 := by
      have := congrArg ((c γ₀ * (treeNormReal n hn γ₀.1.2 : ℂ))⁻¹ • ·) h
      rw [smul_smul, inv_mul_cancel₀ hne, one_smul, smul_zero] at this
      exact this
    exact d2nPA_id_zero_ne_zero n hn h0
  have hnorm : (treeNormReal n hn γ₀.1.2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (treeNormReal_pos n hn γ₀.1.2))
  exact (mul_eq_zero.mp hmul).resolve_right hnorm

/-- **Theorem 4.18**: The explicit positive orthogonal basis of closed tree diagrams for
`Hom(0, k) = Hom(id, X^{\otimes k})`. -/
noncomputable def d2nTreeBasis (n : ℕ) (hn : 2 ≤ n) (k : ℕ) :
    Module.Basis (D2nClosedPath n hn k) ℂ ((D2nPA n hn).Hom 0 k) :=
  Module.Basis.mk (treeBasisElem_linearIndependent n hn k) (by
    intro x _
    rw [treeBasisElem_repr n hn x]
    exact Submodule.sum_mem _ fun γ _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨γ, rfl⟩))

@[simp] lemma d2nTreeBasis_apply (n : ℕ) (hn : 2 ≤ n) (k : ℕ) (γ : D2nClosedPath n hn k) :
    d2nTreeBasis n hn k γ = treeBasisElem n hn γ := by
  simp [d2nTreeBasis]

/-! ### Part 5: Corollary 4.19 (Positive Definiteness) and Main Theorem -/

/-- **Corollary 4.19**: The planar algebra `D2nPA n hn` is positive definite on every `Hom(0, k)`.
-/
theorem d2nPA_pos_def (n : ℕ) (hn : 2 ≤ n) (k : ℕ) (x : (D2nPA n hn).Hom 0 k) (hx : x ≠ 0) :
    ∃ c : ℝ, 0 < c ∧
      (D2nPA n hn).comp x (StarPlanarAlgebra.adj x) = (c : ℂ) • (D2nPA n hn).id 0 := by
  let B := d2nTreeBasis n hn k
  let coeff : D2nClosedPath n hn k → ℂ := fun γ ↦ B.repr x γ
  have hdecomp : x = ∑ γ : D2nClosedPath n hn k, coeff γ • treeBasisElem n hn γ := by
    have h := (B.sum_repr x).symm
    dsimp only [B, coeff] at h ⊢
    simpa only [d2nTreeBasis_apply] using h
  have hadj : StarPlanarAlgebra.adj x =
      ∑ γ : D2nClosedPath n hn k, (starRingEnd ℂ (coeff γ)) •
        StarPlanarAlgebra.adj (treeBasisElem n hn γ) := by
    rw [hdecomp]
    have hsum : ∀ (s : Finset (D2nClosedPath n hn k))
        (f : D2nClosedPath n hn k → (D2nPA n hn).Hom 0 k),
        StarPlanarAlgebra.adj (∑ γ ∈ s, f γ) = ∑ γ ∈ s, StarPlanarAlgebra.adj (f γ) := by
      intro s f
      classical
      induction s using Finset.induction_on with
      | empty => simp [StarPlanarAlgebra.adj_zero]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, StarPlanarAlgebra.adj_add, ih, Finset.sum_insert ha]
    rw [hsum]
    refine Finset.sum_congr rfl fun γ _ ↦ StarPlanarAlgebra.adj_smul _ _
  have hinner : (D2nPA n hn).comp x (StarPlanarAlgebra.adj x) =
      ((∑ γ : D2nClosedPath n hn k,
        Complex.normSq (coeff γ) * treeNormReal n hn γ.1.2 : ℝ) : ℂ) • (D2nPA n hn).id 0 := by
    have hsplit : (D2nPA n hn).comp x (StarPlanarAlgebra.adj x) =
        (D2nPA n hn).comp (∑ γ : D2nClosedPath n hn k, coeff γ • treeBasisElem n hn γ)
          (∑ γ : D2nClosedPath n hn k, (starRingEnd ℂ (coeff γ)) •
            StarPlanarAlgebra.adj (treeBasisElem n hn γ)) := by
      rw [← hdecomp, ← hadj]
    rw [hsplit]
    have hlinL : ∀ (s : Finset (D2nClosedPath n hn k))
        (f : D2nClosedPath n hn k → (D2nPA n hn).Hom 0 k) (y : (D2nPA n hn).Hom k 0),
        (D2nPA n hn).comp (∑ γ ∈ s, f γ) y = ∑ γ ∈ s, (D2nPA n hn).comp (f γ) y := by
      intro s f y
      classical
      induction s using Finset.induction_on with
      | empty => simp [(D2nPA n hn).comp_zero_left]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, (D2nPA n hn).comp_add_left, ih, Finset.sum_insert ha]
    have hlinR : ∀ (s : Finset (D2nClosedPath n hn k))
        (y : (D2nPA n hn).Hom 0 k) (f : D2nClosedPath n hn k → (D2nPA n hn).Hom k 0),
        (D2nPA n hn).comp y (∑ γ ∈ s, f γ) = ∑ γ ∈ s, (D2nPA n hn).comp y (f γ) := by
      intro s y f
      classical
      induction s using Finset.induction_on with
      | empty => simp [(D2nPA n hn).comp_zero_right]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, (D2nPA n hn).comp_add_right, ih, Finset.sum_insert ha]
    rw [hlinL]
    have hrow : ∀ γ₁ : D2nClosedPath n hn k,
        (D2nPA n hn).comp (coeff γ₁ • treeBasisElem n hn γ₁)
          (∑ γ₂ : D2nClosedPath n hn k,
            (starRingEnd ℂ (coeff γ₂)) • StarPlanarAlgebra.adj (treeBasisElem n hn γ₂)) =
        ((Complex.normSq (coeff γ₁) * treeNormReal n hn γ₁.1.2 : ℝ) : ℂ) • (D2nPA n hn).id 0 := by
      intro γ₁
      rw [hlinR]
      have hpair : ∀ γ₂ : D2nClosedPath n hn k,
          (D2nPA n hn).comp (coeff γ₁ • treeBasisElem n hn γ₁)
            ((starRingEnd ℂ (coeff γ₂)) • StarPlanarAlgebra.adj (treeBasisElem n hn γ₂)) =
          if γ₁ = γ₂ then
            ((Complex.normSq (coeff γ₁) * treeNormReal n hn γ₁.1.2 : ℝ) : ℂ) • (D2nPA n hn).id 0
          else 0 := by
        intro γ₂
        rw [(D2nPA n hn).comp_smul_left, (D2nPA n hn).comp_smul_right,
          treeBasisElem_inner n hn γ₁ γ₂]
        split_ifs with heq
        · subst heq
          rw [smul_smul, smul_smul, Complex.mul_conj, Complex.ofReal_mul]
        · rw [smul_zero, smul_zero]
      simp_rw [hpair]
      rw [Finset.sum_ite_eq Finset.univ γ₁, ite_eq_left (Finset.mem_univ γ₁)]
    simp_rw [hrow]
    rw [Complex.ofReal_sum, Finset.sum_smul]
  refine ⟨∑ γ : D2nClosedPath n hn k, Complex.normSq (coeff γ) * treeNormReal n hn γ.1.2, ?_,
    hinner⟩
  have hne : ∃ γ₀ : D2nClosedPath n hn k, coeff γ₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hx
    rw [hdecomp]
    exact Finset.sum_eq_zero fun γ _ ↦ by rw [hall γ, zero_smul]
  rcases hne with ⟨γ₀, hγ₀⟩
  refine Finset.sum_pos' (fun γ _ ↦ mul_nonneg (Complex.normSq_nonneg _)
    (le_of_lt (treeNormReal_pos n hn γ.1.2))) ⟨γ₀, Finset.mem_univ γ₀,
      mul_pos (Complex.normSq_pos.mpr hγ₀) (treeNormReal_pos n hn γ₀.1.2)⟩

/-- Finite-dimensionality of every box space `(D2nPA n hn).Hom a b`. -/
theorem d2nPA_finiteDimensional (n : ℕ) (hn : 2 ≤ n) (a b : ℕ) :
    Module.Finite ℂ ((D2nPA n hn).Hom a b) := by
  have : Module.Finite ℂ ((D2nPA n hn).Hom 0 (b + a)) :=
    Module.Finite.of_basis (d2nTreeBasis n hn (b + a))
  exact Module.Finite.equiv ((D2nPA n hn).bendRightEquiv b a)

/-- **Main Theorem (`thm:main`, Part 1)**: `D2nPA n hn` is an unshaded subfactor planar algebra. -/
theorem d2nPA_isSubfactorPlanarAlgebra (n : ℕ) (hn : 2 ≤ n) :
    IsSubfactorPlanarAlgebra (D2nPA n hn) where
  id_zero_ne_zero := d2nPA_id_zero_ne_zero n hn
  eval_zero := d2nPA_closed_eq_smul n hn
  odd_eq_zero := fun _ _ h ↦ d2nPA_odd_subsingleton hn h
  spherical := d2nPA_isSpherical n hn
  finiteDimensional := d2nPA_finiteDimensional n hn
  pos_def := d2nPA_pos_def n hn

/-- **Main Theorem (`thm:main`)**: For every `n ≥ 2`, the planar algebra `D2nPA n hn` presented by
the skein relations of Definition 1.1 is a positive definite unshaded subfactor planar algebra with
self-adjoint generator `S`, semisimple projection category, and principal graph the Dynkin diagram
`D_{2n}`. -/
theorem d2nPA_main_theorem (n : ℕ) (hn : 2 ≤ n) :
    IsSubfactorPlanarAlgebra (D2nPA n hn) ∧
      IsSemisimplePA (D2nPA n hn) (D2nLabel n) (d2nObj n hn) ∧
      (∀ i j : D2nLabel n,
        principalGraphMult (D2nPA n hn) (d2nObj n hn i) (d2nObj n hn j) =
          if d2nAdj n i j then 1 else 0) ∧
      StarPlanarAlgebra.adj (genSSquare n hn) = genSSquare n hn ∧
      Module.finrank ℂ ((D2nPA n hn).Hom 0 0) = 1 :=
  ⟨d2nPA_isSubfactorPlanarAlgebra n hn,
    d2nPA_isSemisimple n hn,
    d2nPA_principalGraphMult n hn,
    adj_genSSquare n hn,
    d2nPA_finrank_zero n hn⟩

/-- Unconditional non-vacuity witness for `d2nPA_main_theorem` at `n = 2` (`D_4`). -/
example :
    IsSubfactorPlanarAlgebra (D2nPA 2 (by omega)) ∧
      IsSemisimplePA (D2nPA 2 (by omega)) (D2nLabel 2) (d2nObj 2 (by omega)) ∧
      (∀ i j : D2nLabel 2,
        principalGraphMult (D2nPA 2 (by omega)) (d2nObj 2 (by omega) i) (d2nObj 2 (by omega) j) =
          if d2nAdj 2 i j then 1 else 0) ∧
      StarPlanarAlgebra.adj (genSSquare 2 (by omega)) = genSSquare 2 (by omega) ∧
      Module.finrank ℂ ((D2nPA 2 (by omega)).Hom 0 0) = 1 :=
  d2nPA_main_theorem 2 (by omega)

end Papers.arxiv_0808_0764
