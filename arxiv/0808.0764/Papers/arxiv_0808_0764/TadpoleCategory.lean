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
public import Papers.arxiv_0808_0764.TadpolePA

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# Appendix A: Semisimplicity, Mirror Isomorphisms, and Tadpole Principal Graph $T_n$

This module completes the formalization of Appendix A of Morrison, Peters, and Snyder,
*Skein theory for the $D_{2n}$ planar algebras* (`arXiv:0808.0764v4`), proving the projection
category classification for the tadpole planar algebras `TnPA n` (`k = 2n + 1`,
`q = exp(π i / (2n + 3))`):

* `TnLabel n`, `tnJwObj`, `tnObj`: the `(n + 1)` minimal projections `{f^{(0)}, ..., f^{(n)}}`
  (note `(k - 1) / 2 = n`).
* `tnPAIsoMirror`: the element `S` induces explicit isomorphisms `f^{(i)} ≅ f^{(2n + 1 - i)}`
  in `Mat(C_{TnPA n})` for every `i ≤ 2n + 1`.
* `isMinimalProj_tnObj`, `tnObj_orthogonal`: `{f^{(0)}, ..., f^{(n)}}` are pairwise orthogonal
  minimal projections.
* `matIsoTnJwTensorX`, `matIsoTnObjTensorX`: Wenzl splitting and single-step tensoring
  with `X = f^{(1)}`, using `f^{(n + 1)} ≅ f^{(n)}` at the tadpole loop vertex `n`.
* `tnPA_isSemisimple`: `TnPA n` is semisimple with complete set of minimal projections
  `{f^{(0)}, ..., f^{(n)}}`.
* `tnAdj`, `tnPA_principalGraphMult`: the principal graph of `TnPA n` is the tadpole graph
  `T_n` (a path `0 - 1 - ... - n` with a single self-loop at `n`).
-/

public section

namespace Papers.arxiv_0808_0764

open UnshadedPlanarAlgebra

/-! ### Part 1: Minimal Projection Family `{f^{(0)}, ..., f^{(n)}}` and Mirror Isomorphisms -/

/-- Index type for the minimal projections `{f^{(0)}, ..., f^{(n)}}` of `TnPA n`
(note `(k - 1) / 2 = n` where `k = 2n + 1`). -/
abbrev TnLabel (n : ℕ) : Type := Fin (n + 1)

/-- The `m`-th Jones-Wenzl projection as an object of `C_{TnPA n}` (for `m ≤ 2n + 2`). -/
noncomputable abbrev tnJwObj (n m : ℕ) (hm : m ≤ 2 * n + 2) : ProjObj (TnPA n) :=
  ⟨m, (TnPA n).tnJwPA n m, (TnPA n).tnJwPA_idem (tnPA_delta n) hm⟩

/-- The `i`-th minimal projection `f^{(i)}` (`0 ≤ i ≤ n`) of `TnPA n`. -/
noncomputable abbrev tnObj (n : ℕ) (i : TnLabel n) : ProjObj (TnPA n) :=
  tnJwObj n i.val (by omega)

private lemma projObj_eq {P : UnshadedPlanarAlgebra} {π₁ π₂ : ProjObj P}
    (h1 : π₁.strands = π₂.strands) (h2 : P.castHom h1 h1 π₁.proj = π₂.proj) : π₁ = π₂ := by
  cases π₁; cases π₂; dsimp only at h1 h2; subst h1; rw [P.castHom_rfl] at h2; subst h2; rfl

private lemma tnJwObj_congr {n m₁ m₂ : ℕ} (h : m₁ = m₂)
    (h₁ : m₁ ≤ 2 * n + 2) (h₂ : m₂ ≤ 2 * n + 2) :
    tnJwObj n m₁ h₁ = tnJwObj n m₂ h₂ := by
  subst h; rfl

private lemma atPos_cup_comp_tnGenSDown (n j : ℕ) (hj : j + 2 ≤ 2 * n + 1) :
    (TnPA n).comp ((TnPA n).atPos j (TnPA n).cup (2 * n + 1 - j - 2)
      (by omega : j + 0 + (2 * n + 1 - j - 2) = 2 * n + 1 - 2) (by omega))
      (tnGenSDown n) = 0 := by
  have hc := tnPA_capS_all n (2 * n + 1 - j - 2) (by omega)
  have hrm := congrArg (TnPA n).rightMate hc
  rw [(TnPA n).capAt_def, (TnPA n).rightMate_comp, (TnPA n).rightMate_atPos,
    (TnPA n).rightMate_cap, ← tnGenSDown_def, (TnPA n).rightMate_zero] at hrm
  simpa only [(TnPA n).atPos_congr_lr
    (by omega : 2 * n + 1 - (2 * n + 1 - j - 2) - 2 = j) rfl] using hrm

private lemma tnPA_scalar_eq_of_smul_id_zero {n : ℕ} {c d : ℂ}
    (h : c • (TnPA n).id 0 = d • (TnPA n).id 0) : c = d := by
  by_contra hne
  have hne' : c - d ≠ 0 := sub_ne_zero.mpr hne
  have hsub : (c - d) • (TnPA n).id 0 = 0 := by rw [sub_smul, h, sub_self]
  have h0 := congrArg ((c - d)⁻¹ • ·) hsub
  simp only [smul_smul, inv_mul_cancel₀ hne', one_smul, smul_zero] at h0
  exact tnPA_id_zero_ne_zero n h0

private noncomputable def tc_mirror_gv (n i : ℕ) (hi : i ≤ 2 * n + 1) :
    (TnPA n).Hom i (2 * n + 1 - i) :=
  let P := TnPA n
  let j := 2 * n + 1 - i
  have hij : i + j = 2 * n + 1 := by omega
  P.comp (P.atPos i (P.nestedCup j) 0 (by omega : i + 0 + 0 = i)
      (by omega : i + (j + j) + 0 = (i + j) + j))
    (P.atPos 0 (P.castHom hij.symm rfl (tnGenSDown n)) j
      (by omega : 0 + (i + j) + j = (i + j) + j) (by omega : 0 + 0 + j = j))

private noncomputable def tc_mirror_gAdjv (n i : ℕ) (hi : i ≤ 2 * n + 1) :
    (TnPA n).Hom (2 * n + 1 - i) i :=
  let P := TnPA n
  let j := 2 * n + 1 - i
  have hij : i + j = 2 * n + 1 := by omega
  P.comp (P.atPos 0 (P.castHom rfl hij.symm (tnGenS n)) j
      (by omega : 0 + 0 + j = j) (by omega : 0 + (i + j) + j = (i + j) + j))
    (P.atPos i (P.nestedCap j) 0 (by omega : i + (j + j) + 0 = (i + j) + j)
      (by omega : i + 0 + 0 = i))

private lemma tc_mirror_gv_left (n i : ℕ) (hi : i ≤ 2 * n + 1) :
    (TnPA n).comp ((TnPA n).tnJwPA n i) (tc_mirror_gv n i hi) = tc_mirror_gv n i hi := by
  set P := TnPA n
  set j := 2 * n + 1 - i
  have hij : i + j = 2 * n + 1 := by omega
  have h := atPos_tnJwPA_comp_of_cup_eq_zero P n (k := 0) (m := i) (M := i) (by omega)
    (tc_mirror_gv n i hi) (fun r hr ↦ by
      unfold tc_mirror_gv
      rw [← P.comp_assoc]
      have hcomm := P.atPos_comm (0 + r) P.cup (i - (0 + r) - 2) (P.nestedCup j) 0
        (by omega : 0 + r + 0 + (i - (0 + r) - 2 + 0 + 0) = i - 2)
        (by omega : 0 + r + 2 + (i - (0 + r) - 2 + 0 + 0) = i)
        (by omega : 0 + r + 0 + (i - (0 + r) - 2) + (j + j) + 0 = (i - 2) + (j + j))
        (by omega : 0 + r + 2 + (i - (0 + r) - 2) + (j + j) + 0 = (i + j) + j)
      rw [P.atPos_congr_lr rfl (by omega : i - (0 + r) - 2 + 0 + 0 = i - (0 + r) - 2),
        P.atPos_congr_lr (by omega : 0 + r + 2 + (i - (0 + r) - 2) = i) rfl,
        P.atPos_congr_lr (by omega : 0 + r + 0 + (i - (0 + r) - 2) = i - 2) rfl,
        P.atPos_congr_lr rfl (by omega : i - (0 + r) - 2 + (j + j) + 0 = i - r - 2 + j + j)]
        at hcomm
      rw [hcomm, P.comp_assoc]
      have hcup : P.comp (P.atPos (0 + r) P.cup (i - r - 2 + j + j)
            (by omega : 0 + r + 0 + (i - r - 2 + j + j) = (i - 2) + (j + j))
            (by omega : 0 + r + 2 + (i - r - 2 + j + j) = (i + j) + j))
          (P.atPos 0 (P.castHom hij.symm rfl (tnGenSDown n)) j
            (by omega : 0 + (i + j) + j = (i + j) + j) (by omega : 0 + 0 + j = j)) = 0 := by
        rw [show P.atPos (0 + r) P.cup (i - r - 2 + j + j)
              (by omega : 0 + r + 0 + (i - r - 2 + j + j) = (i - 2) + (j + j))
              (by omega : 0 + r + 2 + (i - r - 2 + j + j) = (i + j) + j) =
            P.atPos 0 (P.atPos r P.cup (i + j - r - 2)
              (by omega : r + 0 + (i + j - r - 2) = i + j - 2)
              (by omega : r + 2 + (i + j - r - 2) = i + j)) j
              (by omega) (by omega) from by
          rw [P.atPos_atPos,
            P.atPos_congr_lr (by omega : 0 + r = 0 + r)
              (by omega : i + j - r - 2 + j = i - r - 2 + j + j)],
          P.atPos_comp,
          -- a cup at `r` composed with the cast `S'` vanishes
          show P.comp (P.atPos r P.cup (i + j - r - 2) (by omega) (by omega))
              (P.castHom hij.symm rfl (tnGenSDown n)) = 0 from by
            have h0 := congrArg (P.castHom (by omega : 2 * n + 1 - 2 = i + j - 2) rfl)
              (atPos_cup_comp_tnGenSDown n r (by omega))
            rw [P.castHom_zero, ← P.castHom_comp_left, P.castHom_atPos,
              P.atPos_congr_lr rfl (by omega : 2 * n + 1 - r - 2 = i + j - r - 2)] at h0
            rwa [← P.castHom_comp_mid hij, P.castHom_atPos],
          P.atPos_zero]
      rw [hcup, P.comp_zero_right])
  simpa only [Nat.sub_zero, Nat.sub_self, P.atPos_zero_zero] using h

private lemma tc_mirror_gv_right (n i : ℕ) (hi : i ≤ 2 * n + 1) :
    (TnPA n).comp (tc_mirror_gv n i hi) ((TnPA n).tnJwPA n (2 * n + 1 - i)) =
      tc_mirror_gv n i hi := by
  set P := TnPA n
  set j := 2 * n + 1 - i
  have hij : i + j = 2 * n + 1 := by omega
  unfold tc_mirror_gv
  rw [P.comp_assoc]
  have hcomm := P.atPos_comm 0 (P.castHom hij.symm rfl (tnGenSDown n)) 0 (P.tnJwPA n j) 0
    (by omega : 0 + (i + j) + (0 + j + 0) = (i + j) + j)
    (by omega : 0 + 0 + (0 + j + 0) = j)
    (by omega : 0 + (i + j) + 0 + j + 0 = (i + j) + j)
    (by omega : 0 + 0 + 0 + j + 0 = j)
  rw [P.atPos_congr_lr rfl (by omega : 0 + j + 0 = j),
    P.atPos_congr_lr (by omega : 0 + 0 + 0 = 0) rfl,
    P.atPos_congr_lr (by omega : 0 + (i + j) + 0 = i + j) rfl,
    P.atPos_zero_zero] at hcomm
  rw [hcomm, ← P.comp_assoc]
  have hslide : P.comp (P.atPos i (P.nestedCup j) 0 (by omega : i + 0 + 0 = i)
        (by omega : i + (j + j) + 0 = (i + j) + j))
      (P.atPos (i + j) (P.tnJwPA n j) 0 (by omega : (i + j) + j + 0 = (i + j) + j)
        (by omega : (i + j) + j + 0 = (i + j) + j)) =
      P.comp (P.atPos i (P.nestedCup j) 0 (by omega : i + 0 + 0 = i)
        (by omega : i + (j + j) + 0 = (i + j) + j))
        (P.atPos i (P.tnJwPA n j) j (by omega : i + j + j = (i + j) + j)
          (by omega : i + j + j = (i + j) + j)) := by
    have hs := P.rightMate_slide_cup_right (P.tnJwPA n j)
    rw [rightMate_tnJwPA (tnPA_delta n) (by omega)] at hs
    have hsat := congrArg (fun (x : P.Hom 0 (j + j)) ↦
      P.atPos i x 0 (by omega : i + 0 + 0 = i) (by omega : i + (j + j) + 0 = (i + j) + j)) hs
    rw [← P.atPos_comp i (P.nestedCup j) (P.atPos j (P.tnJwPA n j) 0 (by omega) (by omega)) 0
        (by omega : i + 0 + 0 = i) (by omega : i + (j + j) + 0 = (i + j) + j)
        (by omega : i + (j + j) + 0 = (i + j) + j),
      ← P.atPos_comp i (P.nestedCup j) (P.atPos 0 (P.tnJwPA n j) j (by omega) (by omega)) 0
        (by omega : i + 0 + 0 = i) (by omega : i + (j + j) + 0 = (i + j) + j)
        (by omega : i + (j + j) + 0 = (i + j) + j),
      P.atPos_atPos, P.atPos_atPos,
      P.atPos_congr_lr (by omega : i + j = i + j) (by omega : 0 + 0 = 0),
      P.atPos_congr_lr (by omega : i + 0 = i) (by omega : j + 0 = j)] at hsat
    exact hsat
  rw [hslide, P.comp_assoc]
  congr 1
  rw [show P.atPos i (P.tnJwPA n j) j (by omega : i + j + j = (i + j) + j)
        (by omega : i + j + j = (i + j) + j) =
      P.atPos 0 (P.atPos i (P.tnJwPA n j) 0 (by omega : i + j + 0 = i + j)
        (by omega : i + j + 0 = i + j)) j (by omega) (by omega) from by
    rw [P.atPos_atPos, P.atPos_congr_lr (by omega : 0 + i = i) (by omega : 0 + j = j)],
    P.atPos_comp]
  congr 1
  have habs := atPos_tnJwPA_comp_of_cup_eq_zero P n (k := i) (m := j) (M := i + j) (by omega)
    (P.castHom hij.symm rfl (tnGenSDown n)) (fun r hr ↦ by
      have h0 := congrArg (P.castHom (by omega : 2 * n + 1 - 2 = i + j - 2) rfl)
        (atPos_cup_comp_tnGenSDown n (i + r) (by omega))
      rw [P.castHom_zero, ← P.castHom_comp_left, P.castHom_atPos,
        P.atPos_congr_lr rfl (by omega : 2 * n + 1 - (i + r) - 2 = i + j - (i + r) - 2)] at h0
      rwa [← P.castHom_comp_mid hij, P.castHom_atPos])
  simpa only [P.atPos_congr_lr rfl (by omega : i + j - i - j = 0)] using habs

private lemma tc_mirror_adj_gv (n i : ℕ) (hi : i ≤ 2 * n + 1) :
    StarPlanarAlgebra.adj (tc_mirror_gv n i hi) = tc_mirror_gAdjv n i hi := by
  set P := TnPA n
  set j := 2 * n + 1 - i
  unfold tc_mirror_gv tc_mirror_gAdjv
  have hnc : StarPlanarAlgebra.adj (P.nestedCup j) = P.nestedCap j := by
    -- `adj` is the `.val` of the image under `tnAdjHom`
    change ((tnAdjHom n).toFun (P.nestedCup j)).val = P.nestedCap j
    rw [(tnAdjHom n).map_nestedCup, P.conjOp_nestedCup]
  rw [StarPlanarAlgebra.adj_comp, StarPlanarAlgebra.adj_atPos, StarPlanarAlgebra.adj_atPos,
    StarPlanarAlgebra.adj_castHom, adj_tnGenSDown n, hnc]

private lemma tc_mirror_gv_comp_gAdjv (n i : ℕ) (hi : i ≤ 2 * n + 1) :
    (TnPA n).comp (tc_mirror_gv n i hi) (tc_mirror_gAdjv n i hi) =
      (tnQNum n (n + 1) * Ring.inverse (tnQNum n (i + 1))) • (TnPA n).tnJwPA n i := by
  set P := TnPA n
  set j := 2 * n + 1 - i
  have hij : i + j = 2 * n + 1 := by omega
  unfold tc_mirror_gv tc_mirror_gAdjv
  rw [P.comp_assoc, ← P.comp_assoc (P.atPos 0 (P.castHom hij.symm rfl (tnGenSDown n)) j _ _),
    P.atPos_comp, P.castHom_comp_left, P.castHom_comp_right, P.castHom_trans, tnPA_twoS n,
    P.castHom_smul, P.castHom_tnJwPA n hij.symm, P.atPos_smul, P.comp_smul_left,
    P.comp_smul_right]
  have hrpt : P.comp (P.atPos i (P.nestedCup j) 0 (by omega)
        (by omega : i + (j + j) + 0 = (i + j) + j))
      (P.comp (P.atPos 0 (P.tnJwPA n (i + j)) j (by omega) (by omega))
        (P.atPos i (P.nestedCap j) 0 (by omega : i + (j + j) + 0 = (i + j) + j) (by omega))) =
      P.rightPartialTrace i i j (P.tnJwPA n (i + j)) := by
    rw [P.rightPartialTrace_def]
    congr 1
    have h1 : P.atPos 0 (P.tnJwPA n (i + j)) j (by omega : 0 + (i + j) + j = i + j + j)
        (by omega : 0 + (i + j) + j = (i + j) + j) =
        P.castHom rfl (Nat.add_assoc i j j).symm
          (P.atPos 0 (P.tnJwPA n (i + j)) j (by omega : 0 + (i + j) + j = i + j + j)
            (by omega : 0 + (i + j) + j = i + (j + j))) := by
      rw [P.castHom_atPos]
    rw [h1, P.castHom_comp_mid, P.castHom_atPos]
  rw [hrpt, P.nestedPartialTrace_tnJwPA (tnPA_delta n) i j (by omega) (by omega),
    -- rewrite the index `i + j + 1` as `2 * n + 2`
    show i + j + 1 = 2 * n + 2 by omega, tnQNum_top_one n, one_mul, smul_smul]

private lemma tc_mirror_gAdjv_comp_gv (n i : ℕ) (hi : i ≤ 2 * n + 1) :
    (TnPA n).comp (tc_mirror_gAdjv n i hi) (tc_mirror_gv n i hi) =
      (tnQNum n (n + 1) * Ring.inverse (tnQNum n (i + 1))) •
        (TnPA n).tnJwPA n (2 * n + 1 - i) := by
  set P := TnPA n
  set j := 2 * n + 1 - i
  set c : ℂ := tnQNum n (n + 1) * Ring.inverse (tnQNum n (i + 1))
  have hadj_g := tc_mirror_adj_gv n i hi
  have hgAdj_left : P.comp (P.tnJwPA n j) (tc_mirror_gAdjv n i hi) = tc_mirror_gAdjv n i hi := by
    have h := congrArg StarPlanarAlgebra.adj (tc_mirror_gv_right n i hi)
    rwa [StarPlanarAlgebra.adj_comp, P.adj_tnJwPA n j, hadj_g] at h
  have hmem : P.comp (tc_mirror_gAdjv n i hi) (tc_mirror_gv n i hi) ∈ P.tlNormal j j :=
    tnPA_even_mem_tlNormal n (by omega) _
  have hsand := (comp_tlNormal_sandwich P
    (fun r hr ↦ P.tnJwPA_comp_atPos_cap (tnPA_delta n) (by omega) hr)
    (fun r hr ↦ P.atPos_cup_comp_tnJwPA (tnPA_delta n) (by omega) hr) hmem).right rfl
  obtain ⟨α, hα⟩ := hsand
  rw [P.castHom_rfl, P.tnJwPA_idem (tnPA_delta n) (by omega), P.comp_assoc,
    tc_mirror_gv_right n i hi, ← P.comp_assoc, hgAdj_left] at hα
  have htr := congrArg P.rightTrace hα
  rw [P.rightTrace_comp_comm, tc_mirror_gv_comp_gAdjv n i hi, P.rightTrace_smul, P.rightTrace_smul,
    P.rightTrace_tnJwPA (tnPA_delta n) (by omega),
    P.rightTrace_tnJwPA (tnPA_delta n) (by omega), smul_smul, smul_smul] at htr
  have hcoef := tnPA_scalar_eq_of_smul_id_zero htr
  have hsymm : tnQNum n (j + 1) = tnQNum n (i + 1) := by
    have h := tnQNum_symm (n := n) (m := i + 1) (by omega)
    simpa only [show 2 * n + 3 - (i + 1) = j + 1 by omega] using h
  rw [hsymm] at hcoef
  have hαc : α = c := mul_right_cancel₀ (tnQNum_ne_zero (by omega) (by omega)) hcoef.symm
  rwa [hαc] at hα

/-- **Appendix A (mirror isomorphism)**: For every `i ≤ 2n + 1`, bending `S` induces an explicit
isomorphism `f^{(i)} ≅ f^{(2n + 1 - i)}` in `Mat(C_{TnPA n})`. -/
noncomputable def tnPAIsoMirror (n i : ℕ) (hi : i ≤ 2 * n + 1) :
    MatIso [tnJwObj n i (by omega)] [tnJwObj n (2 * n + 1 - i) (by omega)] :=
  let P := TnPA n
  let j := 2 * n + 1 - i
  let c : ℂ := tnQNum n (n + 1) * Ring.inverse (tnQNum n (i + 1))
  have hc : c ≠ 0 := mul_ne_zero (tnQNum_ne_zero (by omega) (by omega))
    ((isUnit_tnQNum (by omega) (by omega)).ringInverse.ne_zero)
  let gv : P.Hom i j := tc_mirror_gv n i hi
  let gAdjv : P.Hom j i := tc_mirror_gAdjv n i hi
  have hg_left : P.comp (P.tnJwPA n i) gv = gv := tc_mirror_gv_left n i hi
  have hg_right : P.comp gv (P.tnJwPA n j) = gv := tc_mirror_gv_right n i hi
  have hadj_g : StarPlanarAlgebra.adj gv = gAdjv := tc_mirror_adj_gv n i hi
  have hgAdj_left : P.comp (P.tnJwPA n j) gAdjv = gAdjv := by
    have h := congrArg StarPlanarAlgebra.adj hg_right
    rwa [StarPlanarAlgebra.adj_comp, P.adj_tnJwPA n j, hadj_g] at h
  have hgAdj_right : P.comp gAdjv (P.tnJwPA n i) = gAdjv := by
    have h := congrArg StarPlanarAlgebra.adj hg_left
    rwa [StarPlanarAlgebra.adj_comp, P.adj_tnJwPA n i, hadj_g] at h
  let f : ProjHom (tnJwObj n i (by omega)) (tnJwObj n j (by omega)) :=
    ⟨c⁻¹ • gv, ProjHom.mem_iff.mpr
      ⟨by change P.comp (P.tnJwPA n i) (c⁻¹ • gv) = c⁻¹ • gv
          rw [P.comp_smul_right, hg_left],
       by change P.comp (c⁻¹ • gv) (P.tnJwPA n j) = c⁻¹ • gv
          rw [P.comp_smul_left, hg_right]⟩⟩
  let g : ProjHom (tnJwObj n j (by omega)) (tnJwObj n i (by omega)) :=
    ⟨gAdjv, ProjHom.mem_iff.mpr ⟨hgAdj_left, hgAdj_right⟩⟩
  MatIso.ofProj f g
    (ProjHom.ext (by
      rw [ProjHom.comp_val, ProjHom.id_val]
      change P.comp (c⁻¹ • gv) gAdjv = P.tnJwPA n i -- `f ≫ g` on underlying `TnPA` morphisms
      rw [P.comp_smul_left, tc_mirror_gv_comp_gAdjv n i hi, smul_smul,
        inv_mul_cancel₀ hc, one_smul]))
    (ProjHom.ext (by
      rw [ProjHom.comp_val, ProjHom.id_val]
      change P.comp gAdjv (c⁻¹ • gv) = P.tnJwPA n j -- `g ≫ f` on underlying `TnPA` morphisms
      rw [P.comp_smul_right, tc_mirror_gAdjv_comp_gv n i hi, smul_smul,
        inv_mul_cancel₀ hc, one_smul]))

/-! ### Part 2: Minimality and Pairwise Orthogonality of `{f^{(0)}, ..., f^{(n)}}` -/

/-- Every `f^{(i)}` (`0 ≤ i ≤ n`) is a minimal projection in `C_{TnPA n}`. -/
theorem isMinimalProj_tnObj (n : ℕ) (i : TnLabel n) :
    IsMinimalProj (tnObj n i) := by
  have hne : (TnPA n).tnJwPA n i.val ≠ 0 := by
    intro h0
    have htr := congrArg (TnPA n).rightTrace h0
    rw [(TnPA n).rightTrace_tnJwPA (tnPA_delta n) (by omega), (TnPA n).rightTrace_zero] at htr
    have hq := tnPA_scalar_eq_of_smul_id_zero (htr.trans (zero_smul ℂ ((TnPA n).id 0)).symm)
    exact tnQNum_ne_zero (by omega) (by omega) hq
  let e : ℂ ≃ₗ[ℂ] ProjHom (tnObj n i) (tnObj n i) :=
    LinearEquiv.ofBijective
      { toFun := fun c ↦ c • ProjHom.id (tnObj n i)
        map_add' := fun a b ↦ add_smul a b _
        map_smul' := fun a b ↦ by dsimp only [RingHom.id_apply]; exact mul_smul a b _ }
      ⟨fun a b hab ↦ by
        have hv : a • (TnPA n).tnJwPA n i.val = b • (TnPA n).tnJwPA n i.val := by
          have hv0 := congrArg Subtype.val hab
          simpa only [LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_smul, ProjHom.id_val] using hv0
        by_contra hne'
        have hsub : (a - b) • (TnPA n).tnJwPA n i.val = 0 := by rw [sub_smul, hv, sub_self]
        have h0 := congrArg ((a - b)⁻¹ • ·) hsub
        simp only [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hne'), one_smul, smul_zero] at h0
        exact hne h0,
       fun f ↦ by
        have hf1 : (TnPA n).comp ((TnPA n).tnJwPA n i.val) f.val = f.val :=
          (ProjHom.mem_iff.mp f.property).left
        have hf2 : (TnPA n).comp f.val ((TnPA n).tnJwPA n i.val) = f.val :=
          (ProjHom.mem_iff.mp f.property).right
        have hmem : f.val ∈ (TnPA n).tlNormal i.val i.val :=
          tnPA_even_mem_tlNormal n (by omega) f.val
        have hsand := (comp_tlNormal_sandwich (TnPA n)
          (fun r hr ↦ (TnPA n).tnJwPA_comp_atPos_cap (tnPA_delta n) (by omega) hr)
          (fun r hr ↦ (TnPA n).atPos_cup_comp_tnJwPA (tnPA_delta n) (by omega) hr) hmem).right rfl
        obtain ⟨c, hc⟩ := hsand
        rw [(TnPA n).castHom_rfl, (TnPA n).tnJwPA_idem (tnPA_delta n) (by omega), hf2, hf1] at hc
        refine ⟨c, ProjHom.ext ?_⟩
        simpa only [LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_smul, ProjHom.id_val] using
          hc.symm⟩
  unfold IsMinimalProj
  rw [← e.finrank_eq, Module.finrank_self]

/-- Distinct projections `f^{(i)}, f^{(j)}` (`i ≠ j`, `i, j ≤ n`) are orthogonal
(`Hom(f^{(i)}, f^{(j)}) = 0`). -/
theorem tnObj_orthogonal (n : ℕ) {i j : TnLabel n} (hij : i ≠ j) :
    Subsingleton (ProjHom (tnObj n i) (tnObj n j)) := by
  refine ⟨fun f g ↦ ?_⟩
  have hzero : ∀ h : ProjHom (tnObj n i) (tnObj n j), h.val = 0 := by
    intro h
    have hh1 : (TnPA n).comp ((TnPA n).tnJwPA n i.val) h.val = h.val :=
      (ProjHom.mem_iff.mp h.property).left
    have hh2 : (TnPA n).comp h.val ((TnPA n).tnJwPA n j.val) = h.val :=
      (ProjHom.mem_iff.mp h.property).right
    have hne : i.val ≠ j.val := fun heq ↦ hij (Fin.ext heq)
    by_cases hpar : (i.val + j.val) % 2 = 0
    · have hmem : h.val ∈ (TnPA n).tlNormal i.val j.val :=
        tnPA_even_mem_tlNormal n hpar h.val
      have h0 := (comp_tlNormal_sandwich (TnPA n)
        (fun r hr ↦ (TnPA n).tnJwPA_comp_atPos_cap (tnPA_delta n) (by omega) hr)
        (fun r hr ↦ (TnPA n).atPos_cup_comp_tnJwPA (tnPA_delta n) (by omega) hr) hmem).left hne
      rwa [hh2, hh1] at h0
    · have hodd : (i.val + j.val) % 2 = 1 := by omega
      rcases Submodule.mem_sup.mp (tnPA_at_most_one_S n (a := i.val) (b := j.val) h.val) with
        ⟨h₀, hh₀, h₁, hh₁, heq⟩
      rw [tlNormal_eq_zero_of_odd (TnPA n) hodd hh₀, zero_add] at heq
      have hs : (TnPA n).comp ((TnPA n).tnJwPA n i.val)
          ((TnPA n).comp h₁ ((TnPA n).tnJwPA n j.val)) = 0 := by
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hh₁
        · rintro _ ⟨t, ht, rfl⟩
          rw [← (TnPA n).comp_assoc ((TnPA n).tnJwPA n i.val)]
          let X : (TnPA n).Hom i.val ((2 * n + 1) + i.val) :=
            (TnPA n).comp ((TnPA n).tnJwPA n i.val)
              ((TnPA n).atPos 0 (tnGenS n) i.val (by omega) (by omega))
          have hcap1 : ∀ (r : ℕ) (hr : r + 2 ≤ 2 * n + 1),
              (TnPA n).comp X ((TnPA n).atPos r (TnPA n).cap ((2 * n + 1) + i.val - r - 2)
                (by omega)
                (by omega : r + 0 + ((2 * n + 1) + i.val - r - 2) = (2 * n + 1) + i.val - 2)) =
                0 := by
            intro r hr
            dsimp only [X]
            rw [(TnPA n).comp_assoc,
              -- factor the cap at `r` through a cap on the first `2 * n + 1` strands
              show (TnPA n).atPos r (TnPA n).cap ((2 * n + 1) + i.val - r - 2) (by omega)
                  (by omega : r + 0 + ((2 * n + 1) + i.val - r - 2) = (2 * n + 1) + i.val - 2) =
                (TnPA n).atPos 0 ((TnPA n).atPos r (TnPA n).cap (2 * n + 1 - r - 2)
                  (by omega : r + 2 + (2 * n + 1 - r - 2) = 2 * n + 1)
                  (by omega : r + 0 + (2 * n + 1 - r - 2) = 2 * n + 1 - 2)) i.val
                  (by omega) (by omega) from by
                rw [(TnPA n).atPos_atPos,
                  (TnPA n).atPos_congr_lr (by omega : 0 + r = r)
                    (by omega : 2 * n + 1 - r - 2 + i.val = (2 * n + 1) + i.val - r - 2)],
              (TnPA n).atPos_comp,
              -- capping `S` at position `r` gives zero (`tnPA_capS_all`)
              show (TnPA n).comp (tnGenS n) ((TnPA n).atPos r (TnPA n).cap (2 * n + 1 - r - 2)
                  (by omega) (by omega)) = 0 from by
                have hc := tnPA_capS_all n r hr; rwa [(TnPA n).capAt_def] at hc,
              (TnPA n).atPos_zero, (TnPA n).comp_zero_right]
          have hcap2 : ∀ (r : ℕ) (hr : r + 2 ≤ i.val),
              (TnPA n).comp X ((TnPA n).atPos ((2 * n + 1) + r) (TnPA n).cap
                ((2 * n + 1) + i.val - ((2 * n + 1) + r) - 2) (by omega)
                (by omega : (2 * n + 1) + r + 0 + ((2 * n + 1) + i.val - ((2 * n + 1) + r) - 2) =
                  (2 * n + 1) + i.val - 2)) = 0 := by
            intro r hr
            dsimp only [X]
            rw [(TnPA n).comp_assoc]
            have hcomm := (TnPA n).atPos_comm 0 (tnGenS n) r (TnPA n).cap (i.val - r - 2)
              (by omega : 0 + 0 + (r + 2 + (i.val - r - 2)) = i.val)
              (by omega : 0 + (2 * n + 1) + (r + 2 + (i.val - r - 2)) = (2 * n + 1) + i.val)
              (by omega : 0 + 0 + r + 0 + (i.val - r - 2) = i.val - 2)
              (by omega : 0 + (2 * n + 1) + r + 0 + (i.val - r - 2) = (2 * n + 1) + i.val - 2)
            rw [(TnPA n).atPos_congr_lr rfl (by omega : r + 2 + (i.val - r - 2) = i.val),
              (TnPA n).atPos_congr_lr (by omega : 0 + (2 * n + 1) + r = (2 * n + 1) + r)
                (by omega : i.val - r - 2 = (2 * n + 1) + i.val - ((2 * n + 1) + r) - 2),
              (TnPA n).atPos_congr_lr (by omega : 0 + 0 + r = r) rfl,
              (TnPA n).atPos_congr_lr rfl (by omega : r + 0 + (i.val - r - 2) = i.val - 2)] at hcomm
            rw [hcomm, ← (TnPA n).comp_assoc,
              (TnPA n).tnJwPA_comp_atPos_cap (tnPA_delta n) (by omega) (by omega),
              (TnPA n).comp_zero_left]
          rw [← (TnPA n).comp_assoc ((TnPA n).tnJwPA n i.val), (TnPA n).comp_assoc]
          exact (comp_tlNormal_twoBlocks (TnPA n) X ((TnPA n).tnJwPA n j.val) hcap1 hcap2
            (fun r hr ↦ (TnPA n).atPos_cup_comp_tnJwPA (tnPA_delta n) (by omega) hr) ht).left
            (by omega)
        · rw [(TnPA n).comp_zero_left, (TnPA n).comp_zero_right]
        · intro x y _ _ hx hy
          rw [(TnPA n).comp_add_left, (TnPA n).comp_add_right, hx, hy, add_zero]
        · intro c x _ hx
          rw [(TnPA n).comp_smul_left, (TnPA n).comp_smul_right, hx, smul_zero]
      have hwrap : (TnPA n).comp ((TnPA n).tnJwPA n i.val)
          ((TnPA n).comp h.val ((TnPA n).tnJwPA n j.val)) = h.val := by
        rw [hh2, hh1]
      rw [← hwrap, ← heq, hs]
  exact ProjHom.ext ((hzero f).trans (hzero g).symm)

/-! ### Part 3: Wenzl Decomposition, Tensoring by `X`, Semisimplicity, and Tadpole Graph `T_n` -/

private lemma tn_atPos_zero_one_eq_tensor (P : UnshadedPlanarAlgebra) {a b : ℕ} (f : P.Hom a b) :
    P.atPos 0 f 1 (by omega : 0 + a + 1 = a + 1) (by omega : 0 + b + 1 = b + 1) =
      P.tensor f (P.id 1) := by
  rw [P.atPos_zero_left, P.castHom_rfl]

private lemma tn_atPos_cup_comp_atPos_comp_cap_cast (P : UnshadedPlanarAlgebra) {k m : ℕ}
    (hm : k = m + 1) (f : P.Hom k k) :
    P.comp (P.atPos m P.cup 0 (by omega : m + 0 + 0 = m) (by omega : m + 2 + 0 = k + 1))
      (P.comp (P.atPos 0 f 1 (by omega : 0 + k + 1 = k + 1) (by omega : 0 + k + 1 = k + 1))
        (P.atPos m P.cap 0 (by omega : m + 2 + 0 = k + 1) (by omega : m + 0 + 0 = m))) =
      P.rightPartialTrace m m 1 (P.castHom hm hm f) := by
  subst hm
  rw [P.rightPartialTrace_def, P.nestedCup_one, P.nestedCap_one, P.castHom_rfl]

private lemma tc_wenzl_absL (n k : ℕ) (hk2 : k ≤ 2 * n + 1) :
    (TnPA n).comp ((TnPA n).tensor ((TnPA n).tnJwPA n k) ((TnPA n).id 1))
      ((TnPA n).tnJwPA n (k + 1)) = (TnPA n).tnJwPA n (k + 1) := by
  set P := TnPA n
  have h := atPos_tnJwPA_comp_of_cup_eq_zero P n (k := 0) (m := k) (M := k + 1) (by omega)
    (P.tnJwPA n (k + 1)) (fun r hr ↦ by
      have h0 := P.atPos_cup_comp_tnJwPA (tnPA_delta n) (m := k + 1) (i := r)
        (by omega) (by omega)
      simpa only [Nat.zero_add] using h0)
  have h1 : P.atPos 0 (P.tnJwPA n k) (k + 1 - 0 - k) (by omega) (by omega) =
      P.tensor (P.tnJwPA n k) (P.id 1) := by
    rw [P.atPos_congr_lr rfl (by omega : k + 1 - 0 - k = 1), tn_atPos_zero_one_eq_tensor]
  rwa [h1] at h

private lemma tc_wenzl_absR (n k : ℕ) (hk2 : k ≤ 2 * n + 1) :
    (TnPA n).comp ((TnPA n).tnJwPA n (k + 1))
      ((TnPA n).tensor ((TnPA n).tnJwPA n k) ((TnPA n).id 1)) = (TnPA n).tnJwPA n (k + 1) := by
  set P := TnPA n
  have h := comp_atPos_tnJwPA_of_cap_eq_zero P n (k := 0) (m := k) (M := k + 1) (by omega)
    (P.tnJwPA n (k + 1)) (fun r hr ↦ by
      have h0 := P.tnJwPA_comp_atPos_cap (tnPA_delta n) (m := k + 1) (i := r)
        (by omega) (by omega)
      simpa only [Nat.zero_add] using h0)
  have h1 : P.atPos 0 (P.tnJwPA n k) (k + 1 - 0 - k) (by omega) (by omega) =
      P.tensor (P.tnJwPA n k) (P.id 1) := by
    rw [P.atPos_congr_lr rfl (by omega : k + 1 - 0 - k = 1), tn_atPos_zero_one_eq_tensor]
  rwa [h1] at h

private lemma tc_wenzl_cap_f (n k : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ 2 * n + 1) :
    (TnPA n).comp ((TnPA n).tensor ((TnPA n).tnJwPA n k) ((TnPA n).id 1))
      ((TnPA n).atPos (k - 1) (TnPA n).cap 0 (by omega) (by omega)) =
    (TnPA n).comp ((TnPA n).tensor ((TnPA n).tnJwPA n k) ((TnPA n).id 1))
      ((TnPA n).comp ((TnPA n).atPos (k - 1) (TnPA n).cap 0 (by omega) (by omega))
        ((TnPA n).tnJwPA n (k - 1))) := by
  set P := TnPA n
  have h := comp_atPos_tnJwPA_of_cap_eq_zero P n (k := 0) (m := k - 1) (M := k - 1) (by omega)
    (P.comp (P.tensor (P.tnJwPA n k) (P.id 1)) (P.atPos (k - 1) P.cap 0 (by omega) (by omega)))
    (fun r hr ↦ by
      rw [P.comp_assoc,
        P.atPos_congr_lr (Nat.zero_add r) (by omega : k - 1 - (0 + r) - 2 = k - 1 - r - 2)]
      have hcomm := P.atPos_comm r P.cap (k - 1 - r - 2) P.cap 0
        (by omega : r + 2 + ((k - 1 - r - 2) + 2 + 0) = k + 1)
        (by omega : r + 0 + ((k - 1 - r - 2) + 2 + 0) = k - 1)
        (by omega : r + 2 + (k - 1 - r - 2) + 0 + 0 = k - 1)
        (by omega : r + 0 + (k - 1 - r - 2) + 0 + 0 = k - 1 - 2)
      rw [P.atPos_congr_lr rfl (by omega : k - 1 - r - 2 + 2 + 0 = k - r - 1),
        P.atPos_congr_lr (by omega : r + 2 + (k - 1 - r - 2) = k - 1) rfl,
        P.atPos_congr_lr rfl (by omega : k - 1 - r - 2 + 0 + 0 = k - 1 - r - 2),
        P.atPos_congr_lr (by omega : r + 0 + (k - 1 - r - 2) = k - 3) rfl] at hcomm
      rw [← hcomm, ← P.comp_assoc]
      have hcomp := P.atPos_comp 0 (P.tnJwPA n k)
        (P.atPos r P.cap (k - r - 2) (by omega : r + 2 + (k - r - 2) = k)
          (by omega : r + 0 + (k - r - 2) = k - 2)) 1
        (by omega : 0 + k + 1 = k + 1) (by omega : 0 + k + 1 = k + 1)
        (by omega : 0 + (k - 2) + 1 = k - 1)
      rw [P.atPos_atPos, tn_atPos_zero_one_eq_tensor,
        P.atPos_congr_lr (by omega : 0 + r = r) (by omega : k - r - 2 + 1 = k - r - 1)] at hcomp
      rw [hcomp, P.tnJwPA_comp_atPos_cap (tnPA_delta n) (by omega) (by omega), P.atPos_zero,
        P.comp_zero_left])
  rw [P.atPos_congr_lr rfl (by omega : k - 1 - 0 - (k - 1) = 0), P.atPos_zero_zero,
    P.comp_assoc] at h
  exact h.symm

private lemma tc_wenzl_cup_g (n k : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ 2 * n + 1) :
    (TnPA n).comp ((TnPA n).atPos (k - 1) (TnPA n).cup 0 (by omega) (by omega))
      ((TnPA n).tensor ((TnPA n).tnJwPA n k) ((TnPA n).id 1)) =
    (TnPA n).comp ((TnPA n).tnJwPA n (k - 1))
      ((TnPA n).comp ((TnPA n).atPos (k - 1) (TnPA n).cup 0 (by omega) (by omega))
        ((TnPA n).tensor ((TnPA n).tnJwPA n k) ((TnPA n).id 1))) := by
  set P := TnPA n
  have h := atPos_tnJwPA_comp_of_cup_eq_zero P n (k := 0) (m := k - 1) (M := k - 1) (by omega)
    (P.comp (P.atPos (k - 1) P.cup 0 (by omega) (by omega)) (P.tensor (P.tnJwPA n k) (P.id 1)))
    (fun r hr ↦ by
      rw [← P.comp_assoc,
        P.atPos_congr_lr (Nat.zero_add r) (by omega : k - 1 - (0 + r) - 2 = k - 1 - r - 2)]
      have hcomm := P.atPos_comm r P.cup (k - 1 - r - 2) P.cup 0
        (by omega : r + 0 + ((k - 1 - r - 2) + 0 + 0) = k - 1 - 2)
        (by omega : r + 2 + ((k - 1 - r - 2) + 0 + 0) = k - 1)
        (by omega : r + 0 + (k - 1 - r - 2) + 2 + 0 = k - 1)
        (by omega : r + 2 + (k - 1 - r - 2) + 2 + 0 = k + 1)
      rw [P.atPos_congr_lr rfl (by omega : k - 1 - r - 2 + 0 + 0 = k - 1 - r - 2),
        P.atPos_congr_lr (by omega : r + 2 + (k - 1 - r - 2) = k - 1) rfl,
        P.atPos_congr_lr (by omega : r + 0 + (k - 1 - r - 2) = k - 3) rfl,
        P.atPos_congr_lr rfl (by omega : k - 1 - r - 2 + 2 + 0 = k - r - 1)] at hcomm
      rw [hcomm, P.comp_assoc]
      have hcomp := P.atPos_comp 0
        (P.atPos r P.cup (k - r - 2) (by omega : r + 0 + (k - r - 2) = k - 2)
          (by omega : r + 2 + (k - r - 2) = k))
        (P.tnJwPA n k) 1 (by omega : 0 + (k - 2) + 1 = k - 1)
        (by omega : 0 + k + 1 = k + 1) (by omega : 0 + k + 1 = k + 1)
      rw [P.atPos_atPos, tn_atPos_zero_one_eq_tensor,
        P.atPos_congr_lr (by omega : 0 + r = r) (by omega : k - r - 2 + 1 = k - r - 1)] at hcomp
      rw [hcomp, P.atPos_cup_comp_tnJwPA (tnPA_delta n) (by omega) (by omega), P.atPos_zero,
        P.comp_zero_right])
  rw [P.atPos_congr_lr rfl (by omega : k - 1 - 0 - (k - 1) = 0), P.atPos_zero_zero] at h
  exact h.symm

private lemma tc_wenzl_h11 (n k : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ 2 * n + 1) :
    let P := TnPA n
    let c : ℂ := tnQNum n k * Ring.inverse (tnQNum n (k + 1))
    P.comp
      (P.comp (P.atPos (k - 1) P.cup 0 (by omega : (k - 1) + 0 + 0 = k - 1)
        (by omega : (k - 1) + 2 + 0 = k + 1)) (P.tensor (P.tnJwPA n k) (P.id 1)))
      (c • P.comp (P.tensor (P.tnJwPA n k) (P.id 1))
        (P.atPos (k - 1) P.cap 0 (by omega : (k - 1) + 2 + 0 = k + 1)
          (by omega : (k - 1) + 0 + 0 = k - 1))) =
    P.tnJwPA n (k - 1) := by
  dsimp only
  set P := TnPA n
  set m := k - 1
  have hm : k = m + 1 := by omega
  set c : ℂ := tnQNum n k * Ring.inverse (tnQNum n (k + 1))
  rw [P.comp_smul_right, P.comp_assoc, ← P.comp_assoc (P.tensor (P.tnJwPA n k) (P.id 1)),
    P.tensor_comp, P.tnJwPA_idem (tnPA_delta n) (by omega), P.id_comp,
    ← tn_atPos_zero_one_eq_tensor, tn_atPos_cup_comp_atPos_comp_cap_cast P hm (P.tnJwPA n k),
    P.castHom_tnJwPA n hm, P.rightPartialTrace_tnJwPA (tnPA_delta n) (by omega), smul_smul]
  have hmul : c * (tnQNum n (m + 2) * Ring.inverse (tnQNum n (m + 1))) = 1 := by
    dsimp only [c]
    rw [congrArg (tnQNum n) hm.symm, congrArg (tnQNum n) (by omega : m + 2 = k + 1),
      mul_assoc, ← mul_assoc (Ring.inverse (tnQNum n (k + 1))),
      Ring.inverse_mul_cancel _ (isUnit_tnQNum (by omega) (by omega)), one_mul,
      Ring.mul_inverse_cancel _ (isUnit_tnQNum (by omega) (by omega))]
  rw [hmul, one_smul]

private lemma tc_wenzl_hsum (n k : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ 2 * n + 1) :
    let P := TnPA n
    let c : ℂ := tnQNum n k * Ring.inverse (tnQNum n (k + 1))
    P.comp
      (c • P.comp (P.tensor (P.tnJwPA n k) (P.id 1))
        (P.atPos (k - 1) P.cap 0 (by omega : (k - 1) + 2 + 0 = k + 1)
          (by omega : (k - 1) + 0 + 0 = k - 1)))
      (P.comp (P.atPos (k - 1) P.cup 0 (by omega : (k - 1) + 0 + 0 = k - 1)
        (by omega : (k - 1) + 2 + 0 = k + 1)) (P.tensor (P.tnJwPA n k) (P.id 1))) +
    P.comp (P.tnJwPA n (k + 1)) (P.tnJwPA n (k + 1)) =
    P.tensor (P.tnJwPA n k) (P.id 1) := by
  dsimp only
  set P := TnPA n
  set m := k - 1
  have hm : k = m + 1 := by omega
  set c : ℂ := tnQNum n k * Ring.inverse (tnQNum n (k + 1))
  rw [P.tnJwPA_idem (tnPA_delta n) (by omega), P.comp_smul_left, P.comp_assoc,
    ← P.comp_assoc (P.atPos (k - 1) P.cap 0 _ _)]
  have he : P.comp (P.atPos (k - 1) P.cap 0 (by omega : (k - 1) + 2 + 0 = k + 1)
        (by omega : (k - 1) + 0 + 0 = k - 1))
      (P.atPos (k - 1) P.cup 0 (by omega : (k - 1) + 0 + 0 = k - 1)
        (by omega : (k - 1) + 2 + 0 = k + 1)) = P.eAt (k + 1) (k - 1) (by omega) := by
    rw [P.eAt_eq_comp_cap_cup]
    congr 1 <;> exact P.atPos_congr_lr rfl (by omega) _ _ _
  rw [he]
  have hsucc : P.tnJwPA n (k + 1) =
      P.tensor (P.tnJwPA n k) (P.id 1) -
        c • P.comp (P.tensor (P.tnJwPA n k) (P.id 1))
          (P.comp (P.eAt (k + 1) (k - 1) (by omega)) (P.tensor (P.tnJwPA n k) (P.id 1))) := by
    have hw := P.tnJwPA_succ_succ n m
    have haux : ∀ (x : ℕ) (hx : m + 1 = x),
        P.tnJwPA n (x + 1) = P.tensor (P.tnJwPA n x) (P.id 1) -
          (tnQNum n x * Ring.inverse (tnQNum n (x + 1))) •
            P.comp (P.tensor (P.tnJwPA n x) (P.id 1))
              (P.comp (P.eAt (x + 1) (x - 1) (by omega)) (P.tensor (P.tnJwPA n x) (P.id 1))) := by
      intro x hx; subst hx; simpa only [tn_atPos_zero_one_eq_tensor, Nat.add_sub_cancel] using hw
    exact haux k hm.symm
  rw [hsucc, add_sub_cancel]

/-- Wenzl decomposition in `Mat(C_{TnPA n})`: for `1 ≤ k ≤ 2n + 1`,
`[f^{(k)} ⊗ X] ≅ [f^{(k - 1)}, f^{(k + 1)}]`. -/
noncomputable def matIsoTnJwTensorX (n k : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ 2 * n + 1) :
    MatIso [(tnJwObj n k (by omega)).tensor (ProjObj.X (TnPA n))]
      [tnJwObj n (k - 1) (by omega), tnJwObj n (k + 1) (by omega)] :=
  let P := TnPA n
  let πk : ProjObj P := tnJwObj n k (by omega)
  let πkX : ProjObj P := πk.tensor (ProjObj.X P)
  let πm : ProjObj P := tnJwObj n (k - 1) (by omega)
  let πp : ProjObj P := tnJwObj n (k + 1) (by omega)
  let c : ℂ := tnQNum n k * Ring.inverse (tnQNum n (k + 1))
  let f₁v : P.Hom (k + 1) (k - 1) :=
    c • P.comp (P.tensor (P.tnJwPA n k) (P.id 1))
      (P.atPos (k - 1) P.cap 0 (by omega : (k - 1) + 2 + 0 = k + 1)
        (by omega : (k - 1) + 0 + 0 = k - 1))
  let f₂v : P.Hom (k + 1) (k + 1) := P.tnJwPA n (k + 1)
  let g₁v : P.Hom (k - 1) (k + 1) :=
    P.comp (P.atPos (k - 1) P.cup 0 (by omega : (k - 1) + 0 + 0 = k - 1)
      (by omega : (k - 1) + 2 + 0 = k + 1)) (P.tensor (P.tnJwPA n k) (P.id 1))
  let g₂v : P.Hom (k + 1) (k + 1) := P.tnJwPA n (k + 1)
  have hjwp : P.comp (P.tnJwPA n (k + 1)) (P.tnJwPA n (k + 1)) = P.tnJwPA n (k + 1) :=
    P.tnJwPA_idem (tnPA_delta n) (by omega)
  let f₁ : ProjHom πkX πm := ⟨f₁v, ProjHom.mem_iff.mpr
    ⟨by change P.comp (P.tensor (P.tnJwPA n k) (P.id 1)) f₁v = f₁v
        dsimp only [f₁v]; rw [P.comp_smul_right, ← P.comp_assoc, P.tensor_comp,
          P.tnJwPA_idem (tnPA_delta n) (by omega), P.id_comp],
     by change P.comp f₁v (P.tnJwPA n (k - 1)) = f₁v
        dsimp only [f₁v]; rw [P.comp_smul_left, P.comp_assoc, ← tc_wenzl_cap_f n k hk1 hk2]⟩⟩
  let f₂ : ProjHom πkX πp := ⟨f₂v, ProjHom.mem_iff.mpr ⟨tc_wenzl_absL n k hk2, hjwp⟩⟩
  let g₁ : ProjHom πm πkX := ⟨g₁v, ProjHom.mem_iff.mpr
    ⟨(tc_wenzl_cup_g n k hk1 hk2).symm,
     by change P.comp g₁v (P.tensor (P.tnJwPA n k) (P.id 1)) = g₁v
        dsimp only [g₁v]; rw [P.comp_assoc, P.tensor_comp,
          P.tnJwPA_idem (tnPA_delta n) (by omega), P.id_comp]⟩⟩
  let g₂ : ProjHom πp πkX := ⟨g₂v, ProjHom.mem_iff.mpr ⟨hjwp, tc_wenzl_absR n k hk2⟩⟩
  have h12 : P.comp g₁v f₂v = 0 := by
    dsimp only [g₁v, f₂v]; rw [P.comp_assoc, tc_wenzl_absL n k hk2,
      P.atPos_congr_lr rfl (by omega : 0 = k + 1 - (k - 1) - 2) _ _ _,
      P.atPos_cup_comp_tnJwPA (tnPA_delta n) (m := k + 1) (by omega) (by omega)]
  have h21 : P.comp g₂v f₁v = 0 := by
    dsimp only [g₂v, f₁v]; rw [P.comp_smul_right, ← P.comp_assoc, tc_wenzl_absR n k hk2,
      P.atPos_congr_lr rfl (by omega : 0 = k + 1 - (k - 1) - 2) _ _ _,
      P.tnJwPA_comp_atPos_cap (tnPA_delta n) (m := k + 1) (by omega) (by omega), smul_zero]
  { hom := fun i j ↦ match i, j with | ⟨0, _⟩, ⟨0, _⟩ => f₁ | ⟨0, _⟩, ⟨1, _⟩ => f₂
    inv := fun i j ↦ match i, j with | ⟨0, _⟩, ⟨0, _⟩ => g₁ | ⟨1, _⟩, ⟨0, _⟩ => g₂
    hom_inv := by
      funext i j; rcases i with ⟨_ | i, hi⟩
      · rcases j with ⟨_ | j, hj⟩
        · rw [MatHom.comp_apply, MatHom.id_apply, dite_eq_left rfl, ProjHom.eqCast_rfl]
          change (∑ r : Fin 2, _) = _; rw [Fin.sum_univ_two] -- matrix entry as a sum over `Fin 2`
          apply ProjHom.ext
          rw [Submodule.coe_add, ProjHom.comp_val, ProjHom.comp_val, ProjHom.id_val]
          exact tc_wenzl_hsum n k hk1 hk2
        · simp at hj
      · simp at hi
    inv_hom := by
      funext i j; rcases i with ⟨_ | _ | i, hi⟩
      · rcases j with ⟨_ | _ | j, hj⟩
        · rw [MatHom.comp_apply, MatHom.id_apply, dite_eq_left rfl, ProjHom.eqCast_rfl]
          change (∑ r : Fin 1, _) = _; rw [Fin.sum_univ_one] -- matrix entry as a sum over `Fin 1`
          apply ProjHom.ext
          rw [ProjHom.comp_val, ProjHom.id_val]; exact tc_wenzl_h11 n k hk1 hk2
        · rw [MatHom.comp_apply, MatHom.id_apply, dite_eq_right (by simp)]
          change (∑ r : Fin 1, _) = _; rw [Fin.sum_univ_one] -- matrix entry as a sum over `Fin 1`
          apply ProjHom.ext
          rw [ProjHom.comp_val, ZeroMemClass.coe_zero]; exact h12
        · simp at hj
      · rcases j with ⟨_ | _ | j, hj⟩
        · rw [MatHom.comp_apply, MatHom.id_apply, dite_eq_right (by simp)]
          change (∑ r : Fin 1, _) = _; rw [Fin.sum_univ_one] -- matrix entry as a sum over `Fin 1`
          apply ProjHom.ext
          rw [ProjHom.comp_val, ZeroMemClass.coe_zero]; exact h21
        · rw [MatHom.comp_apply, MatHom.id_apply, dite_eq_left rfl, ProjHom.eqCast_rfl]
          change (∑ r : Fin 1, _) = _; rw [Fin.sum_univ_one] -- matrix entry as a sum over `Fin 1`
          apply ProjHom.ext
          rw [ProjHom.comp_val, ProjHom.id_val]; exact hjwp
        · simp at hj
      · simp at hi }

/-- Adjacency relation of the tadpole graph `T_n` on vertices `Fin (n + 1)`:
a path `0 - 1 - ... - n` together with a single self-loop at `n`. -/
@[expose] def tnAdj (n : ℕ) (i j : TnLabel n) : Prop :=
  i.val + 1 = j.val ∨ j.val + 1 = i.val ∨ (i.val = n ∧ j.val = n)

instance (n : ℕ) (i j : TnLabel n) : Decidable (tnAdj n i j) := by
  unfold tnAdj; infer_instance

/-- Neighbor list of vertex `i` in the tadpole graph `T_n`. -/
@[expose] def tnNeighbors (n : ℕ) (i : TnLabel n) : List (TnLabel n) :=
  if h0 : i.val = 0 then
    if hn : n = 0 then [⟨0, by omega⟩] else [⟨1, by omega⟩]
  else if htop : i.val = n then
    [⟨n - 1, by omega⟩, ⟨n, by omega⟩]
  else
    [⟨i.val - 1, by omega⟩, ⟨i.val + 1, by omega⟩]

lemma mem_tnNeighbors_iff (n : ℕ) (i j : TnLabel n) :
    j ∈ tnNeighbors n i ↔ tnAdj n i j := by
  unfold tnNeighbors tnAdj
  split_ifs with h0 hn htop
  · simp only [List.mem_singleton, Fin.ext_iff]; omega
  · simp only [List.mem_singleton, Fin.ext_iff]; omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false, Fin.ext_iff]; omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false, Fin.ext_iff]; omega

lemma nodup_tnNeighbors (n : ℕ) (i : TnLabel n) : (tnNeighbors n i).Nodup := by
  unfold tnNeighbors
  split_ifs with h0 hn htop
  · exact List.nodup_singleton _
  · exact List.nodup_singleton _
  · rw [List.nodup_cons]
    refine ⟨?_, List.nodup_singleton _⟩
    simp only [List.mem_singleton, Fin.ext_iff]; omega
  · rw [List.nodup_cons]
    refine ⟨?_, List.nodup_singleton _⟩
    simp only [List.mem_singleton, Fin.ext_iff]; omega

private noncomputable def tnMatIsoCast {P : UnshadedPlanarAlgebra} {A₁ A₂ B₁ B₂ : MatObj P}
    (hA : A₁ = A₂) (hB : B₁ = B₂) (e : MatIso A₁ B₁) : MatIso A₂ B₂ :=
  hA ▸ hB ▸ e

private lemma tnObj_zero_tensor_X (n : ℕ) (i : TnLabel n) (h0 : i.val = 0) :
    tnJwObj n 1 (by omega) = (tnObj n i).tensor (ProjObj.X (TnPA n)) := by
  rcases i with ⟨i, hi⟩
  dsimp only at h0
  subst h0
  refine projObj_eq rfl ?_
  dsimp only [ProjObj.tensor, ProjObj.X, tnObj, tnJwObj]
  rw [(TnPA n).castHom_rfl, (TnPA n).tnJwPA_zero, (TnPA n).tnJwPA_one, (TnPA n).tensor_id]

/-- Single-step tensoring isomorphism `[tnObj n i ⊗ X] ≅ (tnNeighbors n i).map (tnObj n)`. -/
noncomputable def matIsoTnObjTensorX (n : ℕ) (i : TnLabel n) :
    MatIso [(tnObj n i).tensor (ProjObj.X (TnPA n))]
      ((tnNeighbors n i).map (tnObj n)) :=
  if h0 : i.val = 0 then
    if hn : n = 0 then
      tnMatIsoCast
        (congrArg (fun x ↦ [x]) (tnObj_zero_tensor_X n i h0))
        (by
          unfold tnNeighbors
          simp only [dite_eq_left h0, dite_eq_left hn, List.map_cons, List.map_nil]
          congr 1; exact tnJwObj_congr (by omega) _ _)
        (tnPAIsoMirror n 1 (by omega))
    else
      tnMatIsoCast
        (congrArg (fun x ↦ [x]) (tnObj_zero_tensor_X n i h0))
        (by
          unfold tnNeighbors
          simp only [dite_eq_left h0, dite_eq_right hn, List.map_cons, List.map_nil])
        (MatIso.refl [tnObj n ⟨1, by omega⟩])
  else if htop : i.val = n then
    let e1 := matIsoTnJwTensorX n i.val (by omega) (by omega)
    let e2 := MatIso.append (MatIso.refl [tnJwObj n (i.val - 1) (by omega)])
      (tnPAIsoMirror n (i.val + 1) (by omega))
    tnMatIsoCast rfl
      (by
        unfold tnNeighbors
        simp only [dite_eq_right h0, dite_eq_left htop, List.map_cons, List.map_nil,
          List.singleton_append]
        congr 1
        · exact tnJwObj_congr (by dsimp only; omega) _ _
        · congr 1; exact tnJwObj_congr (by dsimp only; omega) _ _)
      (e1.trans e2)
  else
    tnMatIsoCast rfl
      (by
        unfold tnNeighbors
        simp only [dite_eq_right h0, dite_eq_right htop, List.map_cons, List.map_nil])
      (matIsoTnJwTensorX n i.val (by omega) (by omega))

private lemma tnPA_id_decomposes (n : ℕ) :
    ∀ m : ℕ, ∃ l : List (TnLabel n),
      Nonempty (MatIso [ProjObj.idProj (TnPA n) m] (l.map (tnObj n)))
  | 0 =>
      ⟨[⟨0, by omega⟩],
        ⟨tnMatIsoCast
          (by
            congr 1
            refine projObj_eq rfl ?_
            dsimp only [ProjObj.idProj, tnObj, tnJwObj]
            rw [(TnPA n).castHom_rfl, (TnPA n).tnJwPA_zero])
          rfl (MatIso.refl [tnObj n ⟨0, by omega⟩])⟩⟩
  | m + 1 => by
      obtain ⟨l, ⟨e⟩⟩ := tnPA_id_decomposes n m
      have hmap : ∀ L : List (TnLabel n),
          Nonempty (MatIso ((L.map (tnObj n)).map (·.tensor (ProjObj.X (TnPA n))))
            ((L.flatMap (tnNeighbors n)).map (tnObj n))) := by
        intro L
        induction L with
        | nil => exact ⟨MatIso.refl []⟩
        | cons a t ih =>
          obtain ⟨et⟩ := ih
          have hcons := (matIsoTnObjTensorX n a).append et
          exact ⟨tnMatIsoCast rfl (by simp only [List.flatMap_cons, List.map_append]) hcons⟩
      obtain ⟨eStep⟩ := hmap l
      have hXm : [ProjObj.idProj (TnPA n) (m + 1)] =
          ([ProjObj.idProj (TnPA n) m]).map (·.tensor (ProjObj.X (TnPA n))) := by
        simp only [List.map_cons, List.map_nil]
        congr 1; dsimp only [ProjObj.idProj, ProjObj.tensor, ProjObj.X]
        congr 1; exact ((TnPA n).tensor_id m 1).symm
      exact ⟨l.flatMap (tnNeighbors n),
        ⟨(tnMatIsoCast hXm.symm rfl (e.whiskerRight (ProjObj.X (TnPA n)))).trans eStep⟩⟩

/-- **Appendix A (semisimplicity)**: `TnPA n` is semisimple with complete set of minimal
projections `{f^{(0)}, f^{(1)}, ..., f^{(n)}}` (`n = (k - 1) / 2`). -/
theorem tnPA_isSemisimple (n : ℕ) :
    IsSemisimplePA (TnPA n) (TnLabel n) (tnObj n) :=
  isSemisimplePA_of_id_decomposes
    (isMinimalProj_tnObj n) (fun h ↦ tnObj_orthogonal n h) (tnPA_id_decomposes n)

private lemma tn_list_singleton_get {P : UnshadedPlanarAlgebra} (π : ProjObj P)
    (a : Fin ([π] : MatObj P).length) : ([π] : MatObj P).get a = π := by
  rcases a with ⟨_ | _, ha⟩
  · rfl
  · simp at ha

private lemma tn_list_get_map {α β : Type*} (f : α → β) (l : List α)
    (i : Fin (l.map f).length) :
    (l.map f).get i = f (l.get (i.cast (List.length_map ..))) :=
  List.getElem_map ..

private lemma tn_projHom_eqCast_add {P : UnshadedPlanarAlgebra} {π₁ π₁' π₂ π₂' : ProjObj P}
    (h₁ : π₁ = π₁') (h₂ : π₂ = π₂') (f g : ProjHom π₁ π₂) :
    ProjHom.eqCast h₁ h₂ (f + g) = ProjHom.eqCast h₁ h₂ f + ProjHom.eqCast h₁ h₂ g := by
  subst h₁; subst h₂; simp only [ProjHom.eqCast_rfl]

private lemma tn_projHom_eqCast_smul {P : UnshadedPlanarAlgebra} {π₁ π₁' π₂ π₂' : ProjObj P}
    (h₁ : π₁ = π₁') (h₂ : π₂ = π₂') (c : ℂ) (f : ProjHom π₁ π₂) :
    ProjHom.eqCast h₁ h₂ (c • f) = c • ProjHom.eqCast h₁ h₂ f := by
  subst h₁; subst h₂; simp only [ProjHom.eqCast_rfl]

/-- **Appendix A (tadpole principal graph `T_n`)**: The principal graph of `TnPA n` is the
tadpole graph `T_n`: for all `i, j : Fin (n + 1)`,
`dim_ℂ Hom(f^{(i)} ⊗ X, f^{(j)}) = 1` if `tnAdj n i j` and `0` otherwise. -/
theorem tnPA_principalGraphMult (n : ℕ) (i j : TnLabel n) :
    principalGraphMult (TnPA n) (tnObj n i) (tnObj n j) =
      if tnAdj n i j then 1 else 0 := by
  unfold principalGraphMult
  let π₁ := (tnObj n i).tensor (ProjObj.X (TnPA n))
  let π₂ := tnObj n j
  let eSingle : ProjHom π₁ π₂ ≃ₗ[ℂ] MatHom [π₁] [π₂] :=
    { toFun := fun f a b ↦
        ProjHom.eqCast (tn_list_singleton_get π₁ a).symm (tn_list_singleton_get π₂ b).symm f
      map_add' := fun f g ↦ by
        funext a b; exact tn_projHom_eqCast_add ..
      map_smul' := fun c f ↦ by
        funext a b; exact tn_projHom_eqCast_smul ..
      invFun := fun F ↦ F ⟨0, by simp⟩ ⟨0, by simp⟩
      left_inv := fun _ ↦ ProjHom.eqCast_rfl _
      right_inv := fun F ↦ by
        funext a b
        rcases a with ⟨_ | _, ha⟩
        · rcases b with ⟨_ | _, hb⟩
          · exact ProjHom.eqCast_rfl _
          · simp at hb
        · simp at ha }
  let ePre := (matIsoTnObjTensorX n i).preCompEquiv (C := [π₂])
  let l := tnNeighbors n i
  let ePi : MatHom (l.map (tnObj n)) [π₂] ≃ₗ[ℂ]
      ∀ k : Fin l.length, ProjHom (tnObj n (l.get k)) (tnObj n j) :=
    { toFun := fun F k ↦ ProjHom.eqCast (by rw [tn_list_get_map]; congr 2) rfl
        (F (k.cast (List.length_map ..).symm) ⟨0, by simp⟩)
      map_add' := fun F G ↦ by funext k; exact tn_projHom_eqCast_add ..
      map_smul' := fun c F ↦ by funext k; exact tn_projHom_eqCast_smul ..
      invFun := fun g a b ↦
        ProjHom.eqCast (tn_list_get_map (tnObj n) l a).symm
          (tn_list_singleton_get π₂ b).symm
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
      Module.Finite ℂ (ProjHom (tnObj n (l.get k)) (tnObj n j)) := by
    intro k
    by_cases hkj : l.get k = j
    · rw [hkj]; exact Module.finite_of_finrank_pos (by rw [isMinimalProj_tnObj n j]; omega)
    · have := tnObj_orthogonal n hkj; infer_instance
  rw [Module.finrank_pi_fintype]
  have hterm : ∀ k : Fin l.length,
      Module.finrank ℂ (ProjHom (tnObj n (l.get k)) (tnObj n j)) =
        if l.get k = j then 1 else 0 := by
    intro k
    split_ifs with hkj
    · rw [hkj]; exact isMinimalProj_tnObj n j
    · have := tnObj_orthogonal n hkj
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
      -- the filter card as a sum over `Fin (t.length + 1)`
      change (∑ k : Fin (t.length + 1), if (a :: t)[k.val] = j then 1 else 0) = _
      rw [Fin.sum_univ_succ, ← Finset.card_filter]
      simp only [List.getElem_cons_zero, List.getElem_cons_succ, beq_iff_eq, Fin.val_zero,
        Fin.val_succ]
      rw [ih]
      by_cases h : a = j
      · subst h; simp only [↓reduceIte]; omega
      · simp only [h, ↓reduceIte]; omega
  rw [hcnt]
  by_cases hadj : tnAdj n i j
  · simp only [hadj, ↓reduceIte]
    have hmem : j ∈ l := (mem_tnNeighbors_iff n i j).mpr hadj
    exact List.count_eq_one_of_mem (nodup_tnNeighbors n i) hmem
  · simp only [hadj, ↓reduceIte]
    have hmem : j ∉ l := fun h ↦ hadj ((mem_tnNeighbors_iff n i j).mp h)
    exact List.count_eq_zero.mpr hmem

/-! ### Non-vacuity Witnesses for `T_1` (Fibonacci, `k = 3`) and `T_2` (`k = 5`) -/

/-- Non-vacuity witness at `n = 1` (`T_1`, Fibonacci): `id 0 ≠ 0`, semisimple with 2 minimal
projections, self-loop at vertex `1`, and honestly braided with the standard crossing (`k = 3`). -/
example :
    (TnPA 1).id 0 ≠ 0 ∧
    IsSemisimplePA (TnPA 1) (TnLabel 1) (tnObj 1) ∧
    principalGraphMult (TnPA 1) (tnObj 1 ⟨1, by omega⟩) (tnObj 1 ⟨1, by omega⟩) = 1 ∧
    ((2 * 1 + 1) % 4 = 3) :=
  ⟨tnPA_id_zero_ne_zero 1, tnPA_isSemisimple 1,
    by rw [tnPA_principalGraphMult]; simp [tnAdj], by decide⟩

/-- Non-vacuity witness at `n = 2` (`T_2`, `k = 5`): `id 0 ≠ 0`, semisimple with 3 minimal
projections, self-loop at vertex `2`, and honestly braided via negated crossings. -/
example :
    (TnPA 2).id 0 ≠ 0 ∧
    IsSemisimplePA (TnPA 2) (TnLabel 2) (tnObj 2) ∧
    principalGraphMult (TnPA 2) (tnObj 2 ⟨2, by omega⟩) (tnObj 2 ⟨2, by omega⟩) = 1 ∧
    (TnPA 2).overCrossing (tnBosonA 2 : ℂ) = -((TnPA 2).overCrossing (tnA 2 : ℂ)) :=
  ⟨tnPA_id_zero_ne_zero 2, tnPA_isSemisimple 2,
    by rw [tnPA_principalGraphMult]; simp [tnAdj],
    (tnPA_bosonCrossing_eq_neg_mod4_eq1 (n := 2) (by decide)).left⟩

end Papers.arxiv_0808_0764

end
