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

public import Papers.arxiv_0808_0764.SkeinCorollaries
public import Papers.arxiv_0808_0764.TadpoleModel
public import Papers.arxiv_0808_0764.TadpolePresentation

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Appendix A: Skein Theory, Braiding, Sphericality, and Consistency for $T_n$

This module develops the skein theory, braiding properties, sphericality, and unconditional
consistency of the tadpole planar algebras `TnPA n` (`k = 2n + 1`, `q = exp(π i / (2n + 3))`)
from Appendix A of Morrison, Peters, and Snyder, *Skein theory for the $D_{2n}$ planar algebras*
(`arXiv:0808.0764v4`):

* `instStarPlanarAlgebraTnPA`, `adj_tnGenS`, `adj_tnGenSDown`: conjugate-linear star involution.
* `tnPA_capS_all`, `tnGenS_comp_tnJwPA`, `tnPA_jw_top_eq_zero`, `tnPA_enoughcappings`:
  vanishing of `f^{(2n + 2)}` and capping uniqueness.
* `tnPA_pullover`, `tnPA_pullunder`: pulling a strand over/under `S` multiplies by
  `Z^+ = Z^- = (-1)^{n + 1} = (-1)^{(k + 1) / 2}`.
* `tnPA_braided_mod4_eq3`, `tnPA_pullover_boson`, `tnPA_pullunder_boson`,
  `tnPA_bosonCrossing_eq_neg_mod4_eq1`: strands pass over and under `S` with sign `+1` when
  `k ≡ 3 (mod 4)`, and for the negated crossings (`-overCrossing`, `-underCrossing`, that is
  parameter `tnBosonA n = -tnA n`) when `k ≡ 1 (mod 4)`.
* `tnPA_at_most_one_S`, `tnPA_even_mem_tlNormal`, `tnPA_closed_eq_smul`, `tnPA_isSpherical`:
  at-most-one-`S` reduction, parity vanishing of `1-S` terms in even box spaces, closed diagram
  evaluation, and sphericality.
* `tnEvalModelHom`, `tnPA_id_zero_ne_zero`, `tnEvalClosed`, `tnPA_finrank_zero`: unconditional
  consistency (`id 0 ≠ 0`, `dim Hom(0, 0) = 1`) via the evaluation model `TnEvalModel n`.
-/

public section

namespace Papers.arxiv_0808_0764

open UnshadedPlanarAlgebra

/-! ### Part 1: Star Involution and Jones-Wenzl Absorption -/

/-- In any unshaded planar algebra, `tnJwPA n m` is fixed by the conjugate opposite `conjOp`. -/
lemma conjOp_tnJwPA (P : UnshadedPlanarAlgebra) (n : ℕ) :
    ∀ m : ℕ, (P.conjOp.tnJwPA n m).val = P.tnJwPA n m
  | 0 => by rw [P.conjOp.tnJwPA_zero, P.tnJwPA_zero]; rfl
  | 1 => by rw [P.conjOp.tnJwPA_one, P.tnJwPA_one]; rfl
  | m + 2 => by
    rw [P.conjOp.tnJwPA_succ_succ, P.tnJwPA_succ_succ]
    change (P.conjOp.atPos 0 (P.conjOp.tnJwPA n (m + 1)) 1 _ _).val - -- unfold star involution
        star (tnQNum n (m + 1) * Ring.inverse (tnQNum n (m + 2))) •
          P.comp (P.comp (P.conjOp.atPos 0 (P.conjOp.tnJwPA n (m + 1)) 1 _ _).val
              (P.conjOp.eAt (m + 2) m _).val)
            (P.conjOp.atPos 0 (P.conjOp.tnJwPA n (m + 1)) 1 _ _).val = _
    rw [P.conjOp_atPos, P.conjOp_eAt, conjOp_tnJwPA P n (m + 1), P.comp_assoc]
    have hstar : star (tnQNum n (m + 1) * Ring.inverse (tnQNum n (m + 2))) =
        tnQNum n (m + 1) * Ring.inverse (tnQNum n (m + 2)) := by
      rw [star_mul', star_tnQNum]
      congr 1
      by_cases h0 : tnQNum n (m + 2) = 0
      · rw [h0, Ring.inverse_zero, star_zero]
      · rw [Ring.inverse_eq_inv', star_inv₀, star_tnQNum]
    rw [hstar]

/-- Capping any adjacent pair of strands of `tnGenS n` vanishes. -/
theorem tnPA_capS_all (n : ℕ) (j : ℕ) (hj : j + 2 ≤ 2 * n + 1) :
    (TnPA n).capAt (2 * n + 1) j hj (tnGenS n) = 0 := by
  have hn : 1 ≤ n := by omega
  induction j with
  | zero => exact tnPA_capS hn
  | succ j ih =>
    have h := (TnPA n).rot_capAt_succ (k := 2 * n) (j := j) (by omega) (tnGenS n)
    rw [tnPA_rotS n, ih (by omega), (TnPA n).castHom_zero] at h
    have h1 := congrArg (TnPA n).rotInv h
    rw [(TnPA n).rotInv_rot, (TnPA n).rotInv_zero] at h1
    have h2 := congrArg ((TnPA n).castHom rfl (by omega : 2 * n - 2 + 1 = 2 * n + 1 - 2)) h1
    simpa only [(TnPA n).castHom_trans, (TnPA n).castHom_rfl, (TnPA n).castHom_zero] using h2

/-- The conjugate-linear involution `TnPA n → (TnPA n).conjOp` sending `S ↦ S' = rightMate S`. -/
noncomputable def tnAdjHom (n : ℕ) : PAHom (TnPA n) (TnPA n).conjOp :=
  TnPA.lift (TnPA n).conjOp ⟨tnGenSDown n⟩
    (by
      apply ConjOpHom.ext
      -- loop relation `cup ≫ cap = star δ • id 0` on underlying `.val`
      change (TnPA n).comp (TnPA n).cup (TnPA n).cap = star (tnDelta n) • (TnPA n).id 0
      rw [star_tnDelta, tnPA_delta])
    (by
      apply ConjOpHom.ext
      let sOp : (TnPA n).conjOp.Hom 0 (2 * n + 1) := ⟨tnGenSDown n⟩
      change ((TnPA n).conjOp.rot sOp).val = tnGenSDown n -- rotation of `S'` on `.val`
      rw [(TnPA n).conjOp.rot_def]
      change (TnPA n).comp -- `conjOp.rot` as cap composite, on `.val`
          ((TnPA n).comp ((TnPA n).conjOp.atPos 0 (TnPA n).conjOp.cap (2 * n + 1) _ _).val
            ((TnPA n).conjOp.atPos 1 sOp 1 _ _).val)
          (TnPA n).cap = tnGenSDown n
      rw [(TnPA n).conjOp_atPos, (TnPA n).conjOp_atPos, (TnPA n).comp_assoc]
      have hrotInv : (TnPA n).rotInv (tnGenS n) = tnGenS n := by
        calc (TnPA n).rotInv (tnGenS n)
            = (TnPA n).rotInv ((TnPA n).rot (tnGenS n)) := by rw [tnPA_rotS n]
          _ = tnGenS n := (TnPA n).rotInv_rot _
      have hrmInv := congrArg (TnPA n).rightMate hrotInv
      rw [← tnGenSDown_def, (TnPA n).rotInv_def, (TnPA n).rightMate_comp, (TnPA n).rightMate_comp,
        (TnPA n).rightMate_atPos, (TnPA n).rightMate_atPos, (TnPA n).rightMate_cup,
        (TnPA n).rightMate_cap, ← tnGenSDown_def, (TnPA n).comp_assoc] at hrmInv
      exact hrmInv)
    (fun hn ↦ by
      apply ConjOpHom.ext
      let sOp : (TnPA n).conjOp.Hom 0 (2 * n + 1) := ⟨tnGenSDown n⟩
      -- capping relation for `S'`, on the underlying `.val`
      change ((TnPA n).conjOp.capAt (2 * n + 1) 0 (by omega) sOp).val = 0
      rw [(TnPA n).conjOp.capAt_def]
      -- `conjOp.capAt` is composition with a `conjOp` cap at position 0
      change (TnPA n).comp ((TnPA n).conjOp.atPos 0 (TnPA n).conjOp.cap (2 * n + 1 - 0 - 2) _ _).val
          (tnGenSDown n) = 0
      rw [(TnPA n).conjOp_atPos]
      have hc' : (TnPA n).capAt (2 * n + 1) (2 * n - 1) (by omega) (tnGenS n) = 0 :=
        tnPA_capS_all n (2 * n - 1) (by omega)
      have hrm := congrArg (TnPA n).rightMate hc'
      rw [(TnPA n).capAt_def, (TnPA n).rightMate_comp, (TnPA n).rightMate_atPos,
        (TnPA n).rightMate_cap, ← tnGenSDown_def, (TnPA n).rightMate_zero] at hrm
      have hrm' : (TnPA n).comp ((TnPA n).atPos 0 (TnPA n).cup (2 * n + 1 - 0 - 2)
          (by omega : 0 + 0 + (2 * n + 1 - 0 - 2) = 2 * n + 1 - 2)
          (by omega : 0 + 2 + (2 * n + 1 - 0 - 2) = 2 * n + 1)) (tnGenSDown n) = 0 := by
        simpa only [(TnPA n).atPos_congr_lr (by omega : 2 * n + 1 - (2 * n - 1) - 2 = 0)
          (by omega : 2 * n - 1 = 2 * n + 1 - 0 - 2)] using hrm
      exact hrm')
    (by
      apply ConjOpHom.ext
      let sOp : (TnPA n).conjOp.Hom 0 (2 * n + 1) := ⟨tnGenSDown n⟩
      -- two-`S` relation for `S'`, on the underlying `.val`
      change (TnPA n).comp sOp.val ((TnPA n).conjOp.rightMate sOp).val =
        star (tnQNum n (n + 1)) • ((TnPA n).conjOp.tnJwPA n (2 * n + 1)).val
      rw [(TnPA n).conjOp_rightMate, conjOp_tnJwPA]
      dsimp only [sOp]
      rw [tnGenSDown_def, (TnPA n).rightMate_rightMate, ← tnGenSDown_def, tnPA_twoS, star_tnQNum])

/-- Star planar algebra structure on `TnPA n` with `adj S = rightMate S`. -/
noncomputable instance instStarPlanarAlgebraTnPA (n : ℕ) : StarPlanarAlgebra (TnPA n) where
  adj f := ((tnAdjHom n).toFun f).val
  adj_add f g := congrArg ConjOpHom.val (map_add (tnAdjHom n).toFun f g)
  adj_smul c f := congrArg ConjOpHom.val ((tnAdjHom n).toFun.map_smul c f)
  adj_adj f := by
    let φ : PAHom (TnPA n) (TnPA n) :=
      { toFun := fun {a b} ↦
          { toFun := fun x ↦ ((tnAdjHom n).toFun ((tnAdjHom n).toFun x).val).val
            map_add' := fun x y ↦ by
              rw [map_add]; exact congrArg ConjOpHom.val (map_add (tnAdjHom n).toFun _ _)
            map_smul' := fun c x ↦ by
              -- `φ (c • x)` is the double `tnAdjHom` image of `c • x`
              change ((tnAdjHom n).toFun ((tnAdjHom n).toFun (c • x)).val).val = _
              rw [(tnAdjHom n).toFun.map_smul]
              -- the inner conjugate-linear step turns `c` into `star c`
              change ((tnAdjHom n).toFun (star c • ((tnAdjHom n).toFun x).val)).val = _
              rw [(tnAdjHom n).toFun.map_smul]
              change star (star c) • _ = c • _ -- the outer step gives `star (star c)`
              rw [star_star] }
        map_id := fun m ↦ by
          -- `φ (id m)` is the double `tnAdjHom` image of `id m`
          change ((tnAdjHom n).toFun ((tnAdjHom n).toFun ((TnPA n).id m)).val).val = _
          rw [(tnAdjHom n).map_id]
          exact congrArg ConjOpHom.val ((tnAdjHom n).map_id m)
        map_comp := fun g h ↦ by
          -- `φ (comp g h)` is the double `tnAdjHom` image
          change ((tnAdjHom n).toFun ((tnAdjHom n).toFun ((TnPA n).comp g h)).val).val = _
          rw [(tnAdjHom n).map_comp]
          exact congrArg ConjOpHom.val ((tnAdjHom n).map_comp _ _)
        map_tensor := fun g h ↦ by
          -- `φ (tensor g h)` is the double `tnAdjHom` image
          change ((tnAdjHom n).toFun ((tnAdjHom n).toFun ((TnPA n).tensor g h)).val).val = _
          rw [(tnAdjHom n).map_tensor]
          exact congrArg ConjOpHom.val ((tnAdjHom n).map_tensor _ _)
        map_cup := by
          -- `φ cup` is the double `tnAdjHom` image of `cup`
          change ((tnAdjHom n).toFun ((tnAdjHom n).toFun (TnPA n).cup).val).val = _
          rw [(tnAdjHom n).map_cup]
          exact congrArg ConjOpHom.val (tnAdjHom n).map_cap
        map_cap := by
          -- `φ cap` is the double `tnAdjHom` image of `cap`
          change ((tnAdjHom n).toFun ((tnAdjHom n).toFun (TnPA n).cap).val).val = _
          rw [(tnAdjHom n).map_cap]
          exact congrArg ConjOpHom.val (tnAdjHom n).map_cup }
    let idHom : PAHom (TnPA n) (TnPA n) :=
      { toFun := LinearMap.id
        map_id := fun _ ↦ rfl
        map_comp := fun _ _ ↦ rfl
        map_tensor := fun _ _ ↦ rfl
        map_cup := rfl
        map_cap := rfl }
    have hS : φ.toFun (tnGenS n) = idHom.toFun (tnGenS n) := by
      -- evaluate `φ` and `idHom` at the generator `S`
      change ((tnAdjHom n).toFun ((tnAdjHom n).toFun (tnGenS n)).val).val = tnGenS n
      have h1 : ((tnAdjHom n).toFun (tnGenS n)).val = tnGenSDown n := by
        unfold tnAdjHom; exact congrArg ConjOpHom.val (TnPA.lift_tnGenS _ _ _ _ _ _)
      rw [h1, tnGenSDown_def n, (tnAdjHom n).map_rightMate, (TnPA n).conjOp_rightMate, h1,
        tnGenSDown_def n, (TnPA n).rightMate_rightMate]
    exact TnPA.hom_ext φ idHom hS f
  adj_id a := congrArg ConjOpHom.val ((tnAdjHom n).map_id a)
  adj_comp f g := congrArg ConjOpHom.val ((tnAdjHom n).map_comp f g)
  adj_tensor f g := congrArg ConjOpHom.val ((tnAdjHom n).map_tensor f g)
  adj_cup := congrArg ConjOpHom.val (tnAdjHom n).map_cup
  adj_cap := congrArg ConjOpHom.val (tnAdjHom n).map_cap

@[simp] lemma adj_tnGenS (n : ℕ) : StarPlanarAlgebra.adj (tnGenS n) = tnGenSDown n := by
  change ((tnAdjHom n).toFun (tnGenS n)).val = tnGenSDown n -- `adj` is `.val` of `tnAdjHom`
  unfold tnAdjHom; exact congrArg ConjOpHom.val (TnPA.lift_tnGenS _ _ _ _ _ _)

@[simp] lemma adj_tnGenSDown (n : ℕ) : StarPlanarAlgebra.adj (tnGenSDown n) = tnGenS n := by
  rw [← adj_tnGenS n, StarPlanarAlgebra.adj_adj]

/-- General absorption of `atPos k (tnJwPA n m) _` on the right by any morphism `f : a → M`
killing all top caps in the window `[k, k + m)`. -/
theorem comp_atPos_tnJwPA_of_cap_eq_zero (P : UnshadedPlanarAlgebra) (n : ℕ) :
    ∀ {a M k m : ℕ} (hkm : k + m ≤ M) (f : P.Hom a M),
      (∀ (j : ℕ) (hj : j + 2 ≤ m),
        P.comp f (P.atPos (k + j) P.cap (M - (k + j) - 2) (by omega)
          (by omega : (k + j) + 0 + (M - (k + j) - 2) = M - 2)) = 0) →
      P.comp f (P.atPos k (P.tnJwPA n m) (M - k - m) (by omega) (by omega)) = f
  | _, _, _, 0, _, f, _ => by rw [P.tnJwPA_zero, P.atPos_id, P.comp_id]
  | _, _, _, 1, _, f, _ => by rw [P.tnJwPA_one, P.atPos_id, P.comp_id]
  | a, M, k, m + 2, hkm, f, hf => by
      have ih := comp_atPos_tnJwPA_of_cap_eq_zero P n (k := k) (m := m + 1) (by omega) f
        (fun j hj ↦ hf j (by omega))
      rw [P.tnJwPA_succ_succ, P.atPos_sub, P.atPos_smul, P.comp_sub_right, P.comp_smul_right,
        P.atPos_atPos,
        P.atPos_congr_lr (by omega : k + 0 = k)
          (by omega : 1 + (M - k - (m + 2)) = M - k - (m + 1)),
        ← P.atPos_comp k (P.atPos 0 (P.tnJwPA n (m + 1)) 1 (by omega) (by omega))
          (P.comp (P.eAt (m + 2) m (by omega))
            (P.atPos 0 (P.tnJwPA n (m + 1)) 1 (by omega) (by omega)))
          (M - k - (m + 2)) (by omega) (by omega : k + (m + 2) + (M - k - (m + 2)) = M)
          (by omega),
        ← P.atPos_comp k (P.eAt (m + 2) m (by omega))
          (P.atPos 0 (P.tnJwPA n (m + 1)) 1 (by omega) (by omega))
          (M - k - (m + 2)) (by omega) (by omega : k + (m + 2) + (M - k - (m + 2)) = M)
          (by omega),
        P.atPos_atPos,
        P.atPos_congr_lr (by omega : k + 0 = k)
          (by omega : 1 + (M - k - (m + 2)) = M - k - (m + 1)),
        ← P.comp_assoc f, ih, ← P.comp_assoc f,
        -- `atPos k` of `eAt (m + 2) m` is `eAt M (k + m)`
        show P.atPos k (P.eAt (m + 2) m (by omega)) (M - k - (m + 2)) (by omega) (by omega) =
          P.eAt M (k + m) (by omega) from by
            rw [P.eAt_def, P.eAt_def, P.atPos_atPos,
              P.atPos_congr_lr rfl
                (by omega : m + 2 - m - 2 + (M - k - (m + 2)) = M - (k + m) - 2)],
        P.eAt_eq_comp_cap_cup, ← P.comp_assoc f, hf m (by omega), P.comp_zero_left,
        P.comp_zero_left, smul_zero, sub_zero]

/-- Dual absorption of `atPos k (tnJwPA n m) _` on the left by any morphism `g : M → b`
killing all bottom cups in the window `[k, k + m)`. -/
theorem atPos_tnJwPA_comp_of_cup_eq_zero (P : UnshadedPlanarAlgebra) (n : ℕ) :
    ∀ {M b k m : ℕ} (hkm : k + m ≤ M) (g : P.Hom M b),
      (∀ (j : ℕ) (hj : j + 2 ≤ m),
        P.comp (P.atPos (k + j) P.cup (M - (k + j) - 2)
          (by omega : (k + j) + 0 + (M - (k + j) - 2) = M - 2) (by omega)) g = 0) →
      P.comp (P.atPos k (P.tnJwPA n m) (M - k - m) (by omega) (by omega)) g = g
  | _, _, _, 0, _, g, _ => by rw [P.tnJwPA_zero, P.atPos_id, P.id_comp]
  | _, _, _, 1, _, g, _ => by rw [P.tnJwPA_one, P.atPos_id, P.id_comp]
  | M, b, k, m + 2, hkm, g, hg => by
      have ih := atPos_tnJwPA_comp_of_cup_eq_zero P n (k := k) (m := m + 1) (by omega) g
        (fun j hj ↦ hg j (by omega))
      rw [P.tnJwPA_succ_succ, P.atPos_sub, P.atPos_smul, P.comp_sub_left, P.comp_smul_left,
        P.atPos_atPos,
        P.atPos_congr_lr (by omega : k + 0 = k)
          (by omega : 1 + (M - k - (m + 2)) = M - k - (m + 1)),
        ← P.atPos_comp k (P.atPos 0 (P.tnJwPA n (m + 1)) 1 (by omega) (by omega))
          (P.comp (P.eAt (m + 2) m (by omega))
            (P.atPos 0 (P.tnJwPA n (m + 1)) 1 (by omega) (by omega)))
          (M - k - (m + 2)) (by omega) (by omega : k + (m + 2) + (M - k - (m + 2)) = M)
          (by omega),
        ← P.atPos_comp k (P.eAt (m + 2) m (by omega))
          (P.atPos 0 (P.tnJwPA n (m + 1)) 1 (by omega) (by omega))
          (M - k - (m + 2)) (by omega) (by omega : k + (m + 2) + (M - k - (m + 2)) = M)
          (by omega),
        P.atPos_atPos,
        P.atPos_congr_lr (by omega : k + 0 = k)
          (by omega : 1 + (M - k - (m + 2)) = M - k - (m + 1)),
        P.comp_assoc, P.comp_assoc, ih,
        -- `atPos k` of `eAt (m + 2) m` is `eAt M (k + m)`
        show P.atPos k (P.eAt (m + 2) m (by omega)) (M - k - (m + 2)) (by omega) (by omega) =
          P.eAt M (k + m) (by omega) from by
            rw [P.eAt_def, P.eAt_def, P.atPos_atPos,
              P.atPos_congr_lr rfl
                (by omega : m + 2 - m - 2 + (M - k - (m + 2)) = M - (k + m) - 2)],
        P.eAt_eq_comp_cap_cup, P.comp_assoc, hg m (by omega), P.comp_zero_right,
        P.comp_zero_right, smul_zero, sub_zero]

/-- `tnGenS n` absorbs `tnJwPA n (2n + 1)` on the right. -/
lemma tnGenS_comp_tnJwPA (n : ℕ) :
    (TnPA n).comp (tnGenS n) ((TnPA n).tnJwPA n (2 * n + 1)) = tnGenS n := by
  have h1 := comp_atPos_tnJwPA_of_cap_eq_zero (TnPA n) n (k := 0) (m := 2 * n + 1)
    (M := 2 * n + 1) (by omega) (tnGenS n) (fun j hj ↦ by
      have hc := tnPA_capS_all n j hj
      rw [(TnPA n).capAt_def] at hc
      simpa only [Nat.zero_add] using hc)
  simpa only [Nat.sub_zero, Nat.sub_self, (TnPA n).atPos_zero_zero] using h1

/-- Vanishing of the `(2n + 2)`-th Jones-Wenzl projection in `TnPA n`. -/
theorem tnPA_jw_top_eq_zero (n : ℕ) : (TnPA n).tnJwPA n (2 * n + 2) = 0 := by
  set P := TnPA n
  set m := 2 * n
  set c := tnQNum n (n + 1)
  have hc : c ≠ 0 := tnQNum_ne_zero (by omega) (by omega)
  set S : P.Hom 0 (m + 1) := tnGenS n
  have htwo : P.comp (P.rightMate S) S = c • P.tnJwPA n (m + 1) := by
    have h := tnPA_twoS n; rwa [tnGenSDown_def] at h
  have hsq : (c * c) • P.comp (P.atPos 0 (P.tnJwPA n (m + 1)) 1
          (by omega : 0 + (m + 1) + 1 = m + 2) (by omega : 0 + (m + 1) + 1 = m + 2))
        (P.comp (P.eAt (m + 2) m (by omega))
          (P.atPos 0 (P.tnJwPA n (m + 1)) 1
            (by omega : 0 + (m + 1) + 1 = m + 2) (by omega : 0 + (m + 1) + 1 = m + 2))) =
      (c * c * Ring.inverse (tnQNum n 2)) •
        P.atPos 0 (P.tnJwPA n (m + 1)) 1
          (by omega : 0 + (m + 1) + 1 = m + 2) (by omega : 0 + (m + 1) + 1 = m + 2) := by
    calc
      (c * c) • P.comp (P.atPos 0 (P.tnJwPA n (m + 1)) 1 (by omega) (by omega))
          (P.comp (P.eAt (m + 2) m (by omega))
            (P.atPos 0 (P.tnJwPA n (m + 1)) 1 (by omega) (by omega)))
          = P.comp (P.atPos 0 (c • P.tnJwPA n (m + 1)) 1 (by omega) (by omega))
              (P.comp (P.eAt (m + 2) m (by omega))
                (P.atPos 0 (c • P.tnJwPA n (m + 1)) 1 (by omega) (by omega))) := by
            rw [P.atPos_smul, P.comp_smul_left, P.comp_smul_right, P.comp_smul_right, smul_smul]
      _ = P.comp (P.atPos 0 (P.comp (P.rightMate S) S) 1 (by omega) (by omega))
            (P.comp (P.eAt (m + 2) m (by omega))
              (P.atPos 0 (P.comp (P.rightMate S) S) 1 (by omega) (by omega))) := by
            rw [← htwo]
      _ = P.comp (P.atPos 0 (P.rightMate S) 1 (by omega) (by omega : 0 + 0 + 1 = 1))
            (P.comp (P.comp (P.atPos 0 S 1 (by omega) (by omega : 0 + (m + 1) + 1 = m + 2))
                (P.comp (P.eAt (m + 2) m (by omega))
                  (P.atPos 0 (P.rightMate S) 1 (by omega) (by omega : 0 + 0 + 1 = 1))))
              (P.atPos 0 S 1 (by omega) (by omega))) := by
            rw [← P.atPos_comp 0 (P.rightMate S) S 1
                (by omega : 0 + (m + 1) + 1 = m + 2)
                (by omega : 0 + 0 + 1 = 1)
                (by omega : 0 + (m + 1) + 1 = m + 2),
              P.comp_assoc, P.comp_assoc, P.comp_assoc]
      _ = P.comp (P.atPos 0 (P.rightMate S) 1 (by omega) (by omega : 0 + 0 + 1 = 1))
            (P.comp (P.rightPartialTrace 1 1 m
                (P.castHom (by omega : m + 1 = 1 + m) (by omega : m + 1 = 1 + m)
                  (P.comp (P.rightMate S) S)))
              (P.atPos 0 S 1 (by omega) (by omega))) := by
            rw [P.middle_S_contract m S]
      _ = (c * (tnQNum n (1 + m + 1) * Ring.inverse (tnQNum n 2))) •
            P.comp (P.atPos 0 (P.rightMate S) 1 (by omega) (by omega : 0 + 0 + 1 = 1))
              (P.atPos 0 S 1 (by omega) (by omega)) := by
            rw [htwo, P.castHom_smul, P.castHom_tnJwPA n (by omega : m + 1 = 1 + m),
              P.rightPartialTrace_smul,
              P.nestedPartialTrace_tnJwPA (tnPA_delta n) 1 m (by omega) (by omega),
              P.tnJwPA_one, P.comp_smul_left, P.comp_smul_left, P.id_comp,
              P.comp_smul_right, P.comp_smul_right, smul_smul]
      _ = (c * c * Ring.inverse (tnQNum n 2)) •
            P.atPos 0 (P.tnJwPA n (m + 1)) 1 (by omega) (by omega) := by
            rw [P.atPos_comp, htwo, P.atPos_smul, smul_smul,
              -- rewrite the index `1 + m + 1` as `2 * n + 2`
              show 1 + m + 1 = 2 * n + 2 by omega, tnQNum_top_one n, one_mul]
            congr 1; ring
  have he : P.comp (P.atPos 0 (P.tnJwPA n (m + 1)) 1
          (by omega : 0 + (m + 1) + 1 = m + 2) (by omega : 0 + (m + 1) + 1 = m + 2))
        (P.comp (P.eAt (m + 2) m (by omega))
          (P.atPos 0 (P.tnJwPA n (m + 1)) 1
            (by omega : 0 + (m + 1) + 1 = m + 2) (by omega : 0 + (m + 1) + 1 = m + 2))) =
      Ring.inverse (tnQNum n 2) • P.atPos 0 (P.tnJwPA n (m + 1)) 1
        (by omega : 0 + (m + 1) + 1 = m + 2) (by omega : 0 + (m + 1) + 1 = m + 2) := by
    have hinv := congrArg ((c * c)⁻¹ • ·) hsq
    simpa only [smul_smul, inv_mul_cancel₀ (mul_ne_zero hc hc), one_smul, one_mul,
      ← mul_assoc] using hinv
  rw [show 2 * n + 2 = m + 2 by omega, P.tnJwPA_succ_succ, he, smul_smul]
  have hcoef : tnQNum n (m + 1) * Ring.inverse (tnQNum n (m + 2)) *
      Ring.inverse (tnQNum n 2) = 1 := by
    rw [show m + 1 = 2 * n + 1 by omega, show m + 2 = 2 * n + 2 by omega,
      tnQNum_top_two n, tnQNum_top_one n, ← tnQNum_two n,
      Ring.inverse_one, mul_one, Ring.mul_inverse_cancel _ (isUnit_tnQNum (by omega) (by omega))]
  rw [hcoef, one_smul, sub_self]

/-- Capping uniqueness (`enoughcappings`) in `TnPA n`. -/
theorem tnPA_enoughcappings (n : ℕ) {M k : ℕ} (hkm : k + (2 * n + 2) ≤ M)
    (T T' : (TnPA n).Hom 0 M)
    (hcap : ∀ (j : ℕ) (hj : j + 2 ≤ 2 * n + 2),
      (TnPA n).capAt M (k + j) (by omega) T = (TnPA n).capAt M (k + j) (by omega) T') :
    T = T' := by
  have hdiff : T - T' = 0 := by
    have h1 := comp_atPos_tnJwPA_of_cap_eq_zero (TnPA n) n (k := k) (m := 2 * n + 2) (M := M) hkm
      (T - T') (fun j hj ↦ by
        have hc := hcap j hj
        rw [(TnPA n).capAt_def, (TnPA n).capAt_def] at hc
        rw [(TnPA n).comp_sub_left, hc, sub_self])
    rw [tnPA_jw_top_eq_zero n, (TnPA n).atPos_zero, (TnPA n).comp_zero_right] at h1
    exact h1.symm
  exact sub_eq_zero.mp hdiff

/-! ### Part 2: Pulling Strings Over/Under `S` and Honest Braiding -/

private lemma tnPA_pull_aux (n : ℕ) (A s : ℂ) (hA : A ≠ 0)
    (hδA : (TnPA n).comp (TnPA n).cup (TnPA n).cap = (-(A ^ 2 + A⁻¹ ^ 2)) • (TnPA n).id 0)
    (htwist : s * ((-A ^ 3) * A ^ (2 * n)) = 1) :
    (TnPA n).comp (TnPA n).cup
        ((TnPA n).atPos 1 (tnGenS n) 1 (by omega)
          (by omega : 1 + (2 * n + 1) + 1 = 2 * n + 3)) =
      s • (TnPA n).comp
        ((TnPA n).castHom (by omega : 0 + 0 = 0)
          (by omega : 2 + (2 * n + 1) = 2 * n + 3)
          ((TnPA n).tensor (TnPA n).cup (tnGenS n)))
        ((TnPA n).atPos 1 ((TnPA n).passOverRight A (2 * n + 1)) 0
          (by omega) (by omega : 1 + (2 * n + 1 + 1) + 0 = 2 * n + 3)) := by
  set P := TnPA n
  refine P.pull_across_box (k := 2 * n) (by omega) (by omega) (tnGenS n) (tnPA_capS_all n)
    (fun T T' h ↦ tnPA_enoughcappings n (M := 2 * n + 3) (k := 0) (by omega) T T'
      (fun j hj ↦ by simpa only [Nat.zero_add] using h j (by omega))) hA hδA ?_ htwist
  have hrot := tnPA_rotS n
  rw [P.rot_def, ← P.comp_assoc] at hrot
  rw [one_smul]
  exact hrot

private lemma tnPA_delta_tnA (n : ℕ) :
    (TnPA n).comp (TnPA n).cup (TnPA n).cap =
      (-(((tnA n : ℂ) ^ 2) + ((tnA n : ℂ)⁻¹) ^ 2)) • (TnPA n).id 0 := by
  rw [tnPA_delta, ← neg_tnA_sq_add_inv, inv_pow]

private lemma tnPA_delta_tnBosonA (n : ℕ) :
    (TnPA n).comp (TnPA n).cup (TnPA n).cap =
      (-(((tnBosonA n : ℂ) ^ 2) + ((tnBosonA n : ℂ)⁻¹) ^ 2)) • (TnPA n).id 0 := by
  rw [tnPA_delta, ← neg_tnBosonA_sq_add_inv, inv_pow]

/-- **Appendix A (`pullstringoverS-T`)**: Pulling a strand over `S` with the standard Temperley-Lieb
crossing (`A = tnA n`) multiplies by `Z^+ = (-1)^{n + 1} = (-1)^{(k + 1) / 2}`. -/
theorem tnPA_pullover (n : ℕ) :
    (TnPA n).comp (TnPA n).cup
        ((TnPA n).atPos 1 (tnGenS n) 1 (by omega)
          (by omega : 1 + (2 * n + 1) + 1 = 2 * n + 3)) =
      (-1 : ℂ) ^ (n + 1) • (TnPA n).comp
        ((TnPA n).castHom (by omega : 0 + 0 = 0)
          (by omega : 2 + (2 * n + 1) = 2 * n + 3)
          ((TnPA n).tensor (TnPA n).cup (tnGenS n)))
        ((TnPA n).atPos 1 ((TnPA n).passOverRight (tnA n : ℂ) (2 * n + 1)) 0
          (by omega) (by omega : 1 + (2 * n + 1 + 1) + 0 = 2 * n + 3)) :=
  tnPA_pull_aux n (tnA n : ℂ) ((-1 : ℂ) ^ (n + 1)) (tnA n).ne_zero (tnPA_delta_tnA n) (by
    rw [tnA_twist_over n, ← pow_add, ← two_mul, pow_mul]; norm_num)

/-- **Appendix A (`pullstringunderS-T`)**: Pulling a strand under `S` with the standard
Temperley-Lieb crossing (`A = tnA n`) multiplies by `Z^- = (-1)^{n + 1} = (-1)^{(k + 1) / 2}`. -/
theorem tnPA_pullunder (n : ℕ) :
    (TnPA n).comp (TnPA n).cup
        ((TnPA n).atPos 1 (tnGenS n) 1 (by omega)
          (by omega : 1 + (2 * n + 1) + 1 = 2 * n + 3)) =
      (-1 : ℂ) ^ (n + 1) • (TnPA n).comp
        ((TnPA n).castHom (by omega : 0 + 0 = 0)
          (by omega : 2 + (2 * n + 1) = 2 * n + 3)
          ((TnPA n).tensor (TnPA n).cup (tnGenS n)))
        ((TnPA n).atPos 1 ((TnPA n).passUnderRight (tnA n : ℂ) (2 * n + 1)) 0
          (by omega) (by omega : 1 + (2 * n + 1 + 1) + 0 = 2 * n + 3)) := by
  rw [(TnPA n).passUnderRight_eq_passOverRight_inv]
  refine tnPA_pull_aux n ((tnA n : ℂ)⁻¹) ((-1 : ℂ) ^ (n + 1)) (inv_ne_zero (tnA n).ne_zero) ?_ ?_
  · rw [inv_inv, add_comm]; exact tnPA_delta_tnA n
  · have h := tnA_twist_under n
    simp only [Units.val_inv_eq_inv_val] at h
    rw [h, ← pow_add, ← two_mul, pow_mul]; norm_num

/-- **Appendix A (honest braiding when `k ≡ 3 (mod 4)`)**: When `(2n + 1) % 4 = 3`,
`Z^+ = Z^- = +1`, so the standard Temperley-Lieb crossing gives an honest braiding on `TnPA n`. -/
theorem tnPA_braided_mod4_eq3 {n : ℕ} (hk : (2 * n + 1) % 4 = 3) :
    ((TnPA n).comp (TnPA n).cup
        ((TnPA n).atPos 1 (tnGenS n) 1 (by omega)
          (by omega : 1 + (2 * n + 1) + 1 = 2 * n + 3)) =
      (TnPA n).comp
        ((TnPA n).castHom (by omega : 0 + 0 = 0)
          (by omega : 2 + (2 * n + 1) = 2 * n + 3)
          ((TnPA n).tensor (TnPA n).cup (tnGenS n)))
        ((TnPA n).atPos 1 ((TnPA n).passOverRight (tnA n : ℂ) (2 * n + 1)) 0
          (by omega) (by omega : 1 + (2 * n + 1 + 1) + 0 = 2 * n + 3))) ∧
    ((TnPA n).comp (TnPA n).cup
        ((TnPA n).atPos 1 (tnGenS n) 1 (by omega)
          (by omega : 1 + (2 * n + 1) + 1 = 2 * n + 3)) =
      (TnPA n).comp
        ((TnPA n).castHom (by omega : 0 + 0 = 0)
          (by omega : 2 + (2 * n + 1) = 2 * n + 3)
          ((TnPA n).tensor (TnPA n).cup (tnGenS n)))
        ((TnPA n).atPos 1 ((TnPA n).passUnderRight (tnA n : ℂ) (2 * n + 1)) 0
          (by omega) (by omega : 1 + (2 * n + 1 + 1) + 0 = 2 * n + 3))) := by
  have heven : Even (n + 1) := ⟨(n + 1) / 2, by omega⟩
  have h1 : (-1 : ℂ) ^ (n + 1) = 1 := heven.neg_one_pow
  exact ⟨by simpa only [h1, one_smul] using tnPA_pullover n,
    by simpa only [h1, one_smul] using tnPA_pullunder n⟩

/-- With the bosonic Kauffman parameter `tnBosonA n = (-1)^{n + 1} * tnA n`, pulling a strand
over `S` ALWAYS has factor `+1` (for all `n : ℕ`). -/
theorem tnPA_pullover_boson (n : ℕ) :
    (TnPA n).comp (TnPA n).cup
        ((TnPA n).atPos 1 (tnGenS n) 1 (by omega)
          (by omega : 1 + (2 * n + 1) + 1 = 2 * n + 3)) =
      (TnPA n).comp
        ((TnPA n).castHom (by omega : 0 + 0 = 0)
          (by omega : 2 + (2 * n + 1) = 2 * n + 3)
          ((TnPA n).tensor (TnPA n).cup (tnGenS n)))
        ((TnPA n).atPos 1 ((TnPA n).passOverRight (tnBosonA n : ℂ) (2 * n + 1)) 0
          (by omega) (by omega : 1 + (2 * n + 1 + 1) + 0 = 2 * n + 3)) := by
  simpa only [one_smul] using tnPA_pull_aux n (tnBosonA n : ℂ) 1 (tnBosonA n).ne_zero
    (tnPA_delta_tnBosonA n) (by rw [one_mul, tnBosonA_twist_over n])

/-- With the bosonic Kauffman parameter `tnBosonA n = (-1)^{n + 1} * tnA n`, pulling a strand
under `S` ALWAYS has factor `+1` (for all `n : ℕ`). -/
theorem tnPA_pullunder_boson (n : ℕ) :
    (TnPA n).comp (TnPA n).cup
        ((TnPA n).atPos 1 (tnGenS n) 1 (by omega)
          (by omega : 1 + (2 * n + 1) + 1 = 2 * n + 3)) =
      (TnPA n).comp
        ((TnPA n).castHom (by omega : 0 + 0 = 0)
          (by omega : 2 + (2 * n + 1) = 2 * n + 3)
          ((TnPA n).tensor (TnPA n).cup (tnGenS n)))
        ((TnPA n).atPos 1 ((TnPA n).passUnderRight (tnBosonA n : ℂ) (2 * n + 1)) 0
          (by omega) (by omega : 1 + (2 * n + 1 + 1) + 0 = 2 * n + 3)) := by
  rw [(TnPA n).passUnderRight_eq_passOverRight_inv]
  have h := tnPA_pull_aux n ((tnBosonA n : ℂ)⁻¹) 1 (inv_ne_zero (tnBosonA n).ne_zero)
    (by rw [inv_inv, add_comm]; exact tnPA_delta_tnBosonA n)
    (by
      have ht := tnBosonA_twist_under n
      simp only [Units.val_inv_eq_inv_val] at ht
      rw [one_mul, ht])
  simpa only [one_smul] using h

/-- **Appendix A (negated crossings when `k ≡ 1 (mod 4)`)**: When `(2n + 1) % 4 = 1`, the
crossing with the bosonic Kauffman parameter, `overCrossing (tnBosonA n)`, is the negated
standard crossing `-overCrossing (tnA n)`, and similarly for `underCrossing`. Combined with
`tnPA_pullover_boson` and `tnPA_pullunder_boson`, strands pass over and under `S` with sign
`+1` for these negated crossings; naturality of a braiding for all morphisms is not stated. -/
theorem tnPA_bosonCrossing_eq_neg_mod4_eq1 {n : ℕ} (hk : (2 * n + 1) % 4 = 1) :
    (TnPA n).overCrossing (tnBosonA n : ℂ) = -((TnPA n).overCrossing (tnA n : ℂ)) ∧
    (TnPA n).underCrossing (tnBosonA n : ℂ) = -((TnPA n).underCrossing (tnA n : ℂ)) := by
  have hodd : Odd (n + 1) := ⟨n / 2, by omega⟩
  have hAb : (tnBosonA n : ℂ) = -((tnA n : ℂ)) := by
    rw [tnBosonA_coe, hodd.neg_one_pow, neg_one_mul]
  constructor
  · rw [(TnPA n).overCrossing_def, (TnPA n).overCrossing_def, hAb, inv_neg, neg_smul, neg_smul,
      neg_add]
  · rw [(TnPA n).underCrossing_eq_overCrossing_inv, (TnPA n).underCrossing_eq_overCrossing_inv,
      (TnPA n).overCrossing_def, (TnPA n).overCrossing_def, hAb, inv_neg, inv_neg, neg_smul,
      neg_smul, neg_add]

/-! ### Part 3: Reduction to at Most One `S`, Parity Vanishing, Sphericality, and Consistency -/

private lemma tnPA_pullOver_boson_right (n : ℕ) :
    (TnPA n).comp
        ((TnPA n).atPos 1 (tnGenS n) 0 (by omega : 1 + 0 + 0 = 1)
          (by omega : 1 + (2 * n + 1) + 0 = 1 + (2 * n + 1)))
        ((TnPA n).passOverRight (tnBosonA n : ℂ) (2 * n + 1)) =
      (TnPA n).atPos 0 (tnGenS n) 1 (by omega : 0 + 0 + 1 = 1)
        (by omega : 0 + (2 * n + 1) + 1 = (2 * n + 1) + 1) := by
  set P := TnPA n
  set k := 2 * n + 1
  have hpull := tnPA_pullover_boson n
  have hbend := congrArg (fun x ↦ P.bendLeft 1 (k + 1)
      (P.castHom rfl (by omega : 2 * n + 3 = 1 + (k + 1)) x)) hpull
  have hlhs : P.bendLeft 1 (k + 1)
        (P.castHom rfl (by omega : 2 * n + 3 = 1 + (k + 1))
          (P.comp P.cup (P.atPos 1 (tnGenS n) 1 (by omega)
            (by omega : 1 + k + 1 = 2 * n + 3)))) =
      P.atPos 0 (tnGenS n) 1 (by omega : 0 + 0 + 1 = 1) (by omega : 0 + k + 1 = k + 1) := by
    rw [P.bendLeft_def, P.nestedCap_one, P.atPos_castHom,
      ← P.atPos_comp 1 P.cup (P.atPos 1 (tnGenS n) 1 (by omega) (by omega)) 0
        (by omega) (by omega : 1 + 2 + 0 = 3) (by omega),
      P.atPos_atPos, P.atPos_congr_lr (by omega : 1 + 1 = 2) (by omega : 1 + 0 = 1),
      P.comp_assoc]
    have hcomm := P.atPos_comm 0 P.cap 0 (tnGenS n) 1
      (by omega : 0 + 2 + (0 + 0 + 1) = 3)
      (by omega : 0 + 0 + (0 + 0 + 1) = 1)
      (by omega : 0 + 2 + 0 + k + 1 = 1 + 1 + (k + 1))
      (by omega : 0 + 0 + 0 + k + 1 = k + 1)
    rw [P.atPos_congr_lr rfl (by omega : 0 + 0 + 1 = 1),
      P.atPos_congr_lr (by omega : 0 + 2 + 0 = 2) rfl,
      P.atPos_congr_lr (by omega : 0 + 0 + 0 = 0) rfl,
      P.atPos_congr_lr rfl (by omega : 0 + k + 1 = k + 1)] at hcomm
    rw [← hcomm, ← P.comp_assoc, P.atPos_zig_right, P.id_comp]
  have hrhs : P.bendLeft 1 (k + 1)
        (P.castHom rfl (by omega : 2 * n + 3 = 1 + (k + 1))
          (P.comp (P.castHom (by omega : 0 + 0 = 0) (by omega : 2 + k = 2 * n + 3)
              (P.tensor P.cup (tnGenS n)))
            (P.atPos 1 (P.passOverRight (tnBosonA n : ℂ) k) 0 (by omega)
              (by omega : 1 + (k + 1) + 0 = 2 * n + 3)))) =
      P.comp (P.atPos 1 (tnGenS n) 0 (by omega : 1 + 0 + 0 = 1) (by omega : 1 + k + 0 = 1 + k))
        (P.passOverRight (tnBosonA n : ℂ) k) := by
    rw [P.bendLeft_def, P.nestedCap_one, P.atPos_castHom,
      ← P.atPos_comp 1
        (P.castHom (by omega : 0 + 0 = 0) (by omega : 2 + k = 2 * n + 3)
          (P.tensor P.cup (tnGenS n)))
        (P.atPos 1 (P.passOverRight (tnBosonA n : ℂ) k) 0
          (by omega : 1 + (1 + k) + 0 = 2 * n + 3) (by omega : 1 + (k + 1) + 0 = 2 * n + 3))
        0 (by omega : 1 + 0 + 0 = 1) (by omega : 1 + (2 * n + 3) + 0 = 3 + k)
        (by omega : 1 + (2 * n + 3) + 0 = 1 + 1 + (k + 1)),
      P.atPos_castHom, P.atPos_atPos,
      P.atPos_congr_lr (by omega : 1 + 1 = 2) (by omega : 0 + 0 = 0),
      P.comp_assoc]
    have hcomm := P.atPos_comm 0 P.cap 0 (P.passOverRight (tnBosonA n : ℂ) k) 0
      (by omega : 0 + 2 + (0 + (1 + k) + 0) = 3 + k)
      (by omega : 0 + 0 + (0 + (1 + k) + 0) = 1 + k)
      (by omega : 0 + 2 + 0 + (k + 1) + 0 = 1 + 1 + (k + 1))
      (by omega : 0 + 0 + 0 + (k + 1) + 0 = k + 1)
    rw [P.atPos_congr_lr rfl (by omega : 0 + (1 + k) + 0 = 1 + k),
      P.atPos_congr_lr (by omega : 0 + 2 + 0 = 2) rfl,
      P.atPos_congr_lr (by omega : 0 + 0 + 0 = 0) rfl,
      P.atPos_congr_lr rfl (by omega : 0 + (k + 1) + 0 = k + 1),
      P.atPos_zero_zero] at hcomm
    rw [← hcomm, ← P.comp_assoc]
    congr 1
    have h1 : P.atPos 1 (P.tensor P.cup (tnGenS n)) 0 (by omega : 1 + (0 + 0) + 0 = 1)
          (by omega : 1 + (2 + k) + 0 = 3 + k) =
        P.comp (P.atPos 1 P.cup 0 (by omega : 1 + 0 + 0 = 1) (by omega : 1 + 2 + 0 = 3))
          (P.atPos 3 (tnGenS n) 0 (by omega : 3 + 0 + 0 = 3) (by omega : 3 + k + 0 = 3 + k)) := by
      have ht := P.tensor_comp P.cup (P.id 2) (P.id 0) (tnGenS n)
      rw [P.comp_id, P.id_comp] at ht
      rw [← ht, ← P.atPos_comp 1 _ _ 0 (by omega : 1 + (0 + 0) + 0 = 1)
        (by omega : 1 + (2 + 0) + 0 = 3) (by omega : 1 + (2 + k) + 0 = 3 + k)]
      congr 1
      · rw [P.atPos_def, P.atPos_def, P.tensor_id_right,
          ← P.tensor_assoc_castHom (P.id 1) P.cup (P.id 0), P.castHom_trans]
      · rw [P.atPos_def, P.atPos_def,
          ← P.tensor_assoc_castHom (P.id 1) (P.id 2) (tnGenS n),
          P.castHom_tensor_left, P.castHom_trans, P.tensor_id]
    rw [h1, P.comp_assoc]
    have hc2 := P.atPos_comm 0 P.cap 1 (tnGenS n) 0
      (by omega : 0 + 2 + (1 + 0 + 0) = 3)
      (by omega : 0 + 0 + (1 + 0 + 0) = 1)
      (by omega : 0 + 2 + 1 + k + 0 = 3 + k)
      (by omega : 0 + 0 + 1 + k + 0 = 1 + k)
    rw [P.atPos_congr_lr rfl (by omega : 1 + 0 + 0 = 1),
      P.atPos_congr_lr (by omega : 0 + 2 + 1 = 3) rfl,
      P.atPos_congr_lr (by omega : 0 + 0 + 1 = 1) rfl,
      P.atPos_congr_lr rfl (by omega : 1 + k + 0 = 1 + k)] at hc2
    rw [← hc2, ← P.comp_assoc, P.atPos_zig_right, P.id_comp]
  rw [hlhs, hrhs] at hbend
  exact hbend.symm

private lemma tnPA_pullOver_boson_left (n : ℕ) :
    (TnPA n).comp
        ((TnPA n).atPos 0 (tnGenS n) 1 (by omega : 0 + 0 + 1 = 1)
          (by omega : 0 + (2 * n + 1) + 1 = (2 * n + 1) + 1))
        ((TnPA n).passOverRightInv (tnBosonA n : ℂ) (2 * n + 1)) =
      (TnPA n).atPos 1 (tnGenS n) 0 (by omega : 1 + 0 + 0 = 1)
        (by omega : 1 + (2 * n + 1) + 0 = 1 + (2 * n + 1)) := by
  have h := congrArg
    (fun x ↦ (TnPA n).comp x ((TnPA n).passOverRightInv (tnBosonA n : ℂ) (2 * n + 1)))
    (tnPA_pullOver_boson_right n)
  rw [(TnPA n).comp_assoc,
    (TnPA n).passOverRight_comp_passOverRightInv (tnBosonA n).ne_zero (tnPA_delta_tnBosonA n),
    (TnPA n).comp_id] at h
  exact h.symm

private lemma overCrossing_mem_tlNormal (P : UnshadedPlanarAlgebra) {δ : ℂ}
    (hδ : P.comp P.cup P.cap = δ • P.id 0) (A : ℂ) :
    P.overCrossing A ∈ P.tlNormal 2 2 := by
  rw [P.overCrossing_def]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (P.id_mem_tlNormal 2))
    (Submodule.smul_mem _ _ (P.comp_mem_tlNormal hδ P.cap_mem_tlNormal P.cup_mem_tlNormal))

private lemma passOverRightInv_mem_tlNormal (P : UnshadedPlanarAlgebra) {δ : ℂ}
    (hδ : P.comp P.cup P.cap = δ • P.id 0) (A : ℂ) :
    ∀ k : ℕ, P.passOverRightInv A k ∈ P.tlNormal (k + 1) (1 + k)
  | 0 => by rw [P.passOverRightInv_zero]; exact P.id_mem_tlNormal 1
  | k + 1 => by
    rw [P.passOverRightInv_succ]
    have huc : P.underCrossing A ∈ P.tlNormal 2 2 := by
      rw [P.underCrossing_eq_overCrossing_inv]; exact overCrossing_mem_tlNormal P hδ A⁻¹
    exact P.comp_mem_tlNormal hδ
      (P.atPos_mem_tlNormal k huc 0 (by omega : k + 2 + 0 = k + 1 + 1)
        (by omega : k + 2 + 0 = k + 1 + 1))
      (P.atPos_mem_tlNormal 0 (passOverRightInv_mem_tlNormal P hδ A k) 1
        (by omega : 0 + (k + 1) + 1 = k + 1 + 1) (by omega : 0 + (1 + k) + 1 = 1 + (k + 1)))

private lemma tnPA_pullOver_left_many (n : ℕ) :
    ∀ l : ℕ, ∃ α : (TnPA n).Hom ((2 * n + 1) + l) (l + (2 * n + 1)),
      α ∈ (TnPA n).tlNormal ((2 * n + 1) + l) (l + (2 * n + 1)) ∧
      (TnPA n).comp
        ((TnPA n).atPos 0 (tnGenS n) l (by omega : 0 + 0 + l = l)
          (by omega : 0 + (2 * n + 1) + l = (2 * n + 1) + l)) α =
        (TnPA n).atPos l (tnGenS n) 0 (by omega : l + 0 + 0 = l)
          (by omega : l + (2 * n + 1) + 0 = l + (2 * n + 1))
  | 0 =>
      ⟨(TnPA n).castHom rfl (Nat.zero_add (2 * n + 1)).symm ((TnPA n).id (2 * n + 1)),
        (TnPA n).castHom_mem_tlNormal _ _ ((TnPA n).id_mem_tlNormal _),
        by
          rw [(TnPA n).castHom_comp_right, (TnPA n).comp_id, (TnPA n).castHom_atPos]⟩
  | l + 1 => by
      obtain ⟨α, hα, hαeq⟩ := tnPA_pullOver_left_many n l
      let β1 : (TnPA n).Hom ((2 * n + 1) + (l + 1)) (1 + ((2 * n + 1) + l)) :=
        (TnPA n).atPos 0 ((TnPA n).passOverRightInv (tnBosonA n : ℂ) (2 * n + 1)) l
          (by omega) (by omega)
      let β2 : (TnPA n).Hom (1 + ((2 * n + 1) + l)) (l + 1 + (2 * n + 1)) :=
        (TnPA n).atPos 1 α 0 (by omega) (by omega)
      refine ⟨(TnPA n).comp β1 β2, (TnPA n).comp_mem_tlNormal (tnPA_delta n)
        ((TnPA n).atPos_mem_tlNormal 0
          (passOverRightInv_mem_tlNormal (TnPA n) (tnPA_delta n) (tnBosonA n : ℂ) (2 * n + 1)) l
          (by omega : 0 + ((2 * n + 1) + 1) + l = (2 * n + 1) + (l + 1))
          (by omega : 0 + (1 + (2 * n + 1)) + l = 1 + ((2 * n + 1) + l)))
        ((TnPA n).atPos_mem_tlNormal 1 hα 0
          (by omega : 1 + ((2 * n + 1) + l) + 0 = 1 + ((2 * n + 1) + l))
          (by omega : 1 + (l + (2 * n + 1)) + 0 = l + 1 + (2 * n + 1))), ?_⟩
      dsimp only [β1, β2]
      rw [← (TnPA n).comp_assoc,
        -- factor `atPos 0 S (l + 1)` through `atPos 0 S 1` padded by `l` strands
        show (TnPA n).atPos 0 (tnGenS n) (l + 1) (by omega : 0 + 0 + (l + 1) = l + 1)
            (by omega : 0 + (2 * n + 1) + (l + 1) = (2 * n + 1) + (l + 1)) =
          (TnPA n).atPos 0 ((TnPA n).atPos 0 (tnGenS n) 1 (by omega : 0 + 0 + 1 = 1)
            (by omega : 0 + (2 * n + 1) + 1 = (2 * n + 1) + 1)) l
            (by omega) (by omega) from by
          rw [(TnPA n).atPos_atPos,
            (TnPA n).atPos_congr_lr (by omega : 0 + 0 = 0) (by omega : 1 + l = l + 1)],
        (TnPA n).atPos_comp, tnPA_pullOver_boson_left n, (TnPA n).atPos_atPos,
        (TnPA n).atPos_congr_lr (by omega : 0 + 1 = 1) (by omega : 0 + l = l),
        -- factor `atPos 1 S l` through `atPos 0 S l` shifted past one strand
        show (TnPA n).atPos 1 (tnGenS n) l (by omega : 1 + 0 + l = l + 1)
            (by omega : 1 + (2 * n + 1) + l = 1 + ((2 * n + 1) + l)) =
          (TnPA n).atPos 1 ((TnPA n).atPos 0 (tnGenS n) l (by omega : 0 + 0 + l = l)
            (by omega : 0 + (2 * n + 1) + l = (2 * n + 1) + l)) 0 (by omega) (by omega) from by
          rw [(TnPA n).atPos_atPos,
            (TnPA n).atPos_congr_lr (by omega : 1 + 0 = 1) (by omega : l + 0 = l)],
        (TnPA n).atPos_comp, hαeq, (TnPA n).atPos_atPos,
        (TnPA n).atPos_congr_lr (by omega : 1 + l = l + 1) (by omega : 0 + 0 = 0)]

/-- `S ⊗ S` is a Temperley-Lieb diagram: `[n + 1]_q • unbendRight k k (tnJwPA n k)`. -/
lemma tnPA_tensor_tnGenS_tnGenS (n : ℕ) :
    (TnPA n).tensor (tnGenS n) (tnGenS n) =
      (TnPA n).castHom (by omega : 0 = 0 + 0) rfl
        (tnQNum n (n + 1) •
          (TnPA n).unbendRight (2 * n + 1) (2 * n + 1) ((TnPA n).tnJwPA n (2 * n + 1))) := by
  set P := TnPA n
  set k := 2 * n + 1
  have h := congrArg (P.unbendRight k k) (tnPA_twoS n)
  have hsmul : P.unbendRight k k (tnQNum n (n + 1) • P.tnJwPA n k) =
      tnQNum n (n + 1) • P.unbendRight k k (P.tnJwPA n k) := by
    rw [P.unbendRight_def, P.unbendRight_def, P.atPos_smul, P.comp_smul_right]
  rw [hsmul, P.unbendRight_def,
    ← P.atPos_comp 0 (tnGenSDown n) (tnGenS n) k (by omega) (by omega : 0 + 0 + k = k)
      (by omega),
    ← P.comp_assoc, tnGenSDown_def n] at h
  have hslide := congrArg (P.castHom rfl (Nat.zero_add k))
    (P.rightMate_slide_cup_left (tnGenS n))
  rw [P.nestedCup_zero, P.id_comp, P.atPos_zero_zero_cast, P.castHom_trans, P.castHom_rfl,
    ← P.castHom_comp_right, P.castHom_atPos] at hslide
  rw [hslide] at h
  have ht : P.comp (tnGenS n) (P.atPos 0 (tnGenS n) k (by omega) (by omega)) =
      P.castHom (by omega : 0 + 0 = 0) rfl (P.tensor (tnGenS n) (tnGenS n)) := by
    have hcomp := P.tensor_comp (P.id 0) (tnGenS n) (tnGenS n) (P.id k)
    rw [P.id_comp, P.comp_id] at hcomp
    rw [P.atPos_zero_left,
      ← P.castHom_trans (by omega : 0 + k = k) rfl rfl (by omega : k + k = k + k),
      P.castHom_comp_right, P.castHom_rfl,
      ← P.castHom_comp_mid (by omega : k = 0 + k)]
    have h0 : P.castHom rfl (by omega : k = 0 + k) (tnGenS n) =
        P.castHom (by omega : 0 + 0 = 0) rfl (P.tensor (P.id 0) (tnGenS n)) := by
      have ht0 := P.tensor_id_left_castHom (tnGenS n)
      exact (congrArg (P.castHom rfl (by omega : k = 0 + k)) ht0).symm.trans
        (P.castHom_trans _ _ _ _ _)
    rw [h0, P.castHom_comp_left, hcomp]
  rw [ht] at h
  have h' := congrArg (P.castHom (by omega : 0 = 0 + 0) rfl) h
  rw [P.castHom_trans, P.castHom_rfl] at h'
  exact h'

private lemma tnJwPA_mem_tlNormal (P : UnshadedPlanarAlgebra) {δ : ℂ}
    (hδ : P.comp P.cup P.cap = δ • P.id 0) (n : ℕ) :
    ∀ m : ℕ, P.tnJwPA n m ∈ P.tlNormal m m
  | 0 => by rw [P.tnJwPA_zero]; exact P.id_mem_tlNormal 0
  | 1 => by rw [P.tnJwPA_one]; exact P.id_mem_tlNormal 1
  | m + 2 => by
    rw [P.tnJwPA_succ_succ]
    have hf : P.atPos 0 (P.tnJwPA n (m + 1)) 1 (by omega) (by omega) ∈ P.tlNormal (m + 2) (m + 2) :=
      P.atPos_mem_tlNormal 0 (tnJwPA_mem_tlNormal P hδ n (m + 1)) 1 (by omega) (by omega)
    have he : P.eAt (m + 2) m (by omega) ∈ P.tlNormal (m + 2) (m + 2) := by
      rw [P.eAt_def]
      exact P.atPos_mem_tlNormal m
        (P.comp_mem_tlNormal hδ P.cap_mem_tlNormal P.cup_mem_tlNormal) _ (by omega) (by omega)
    exact Submodule.sub_mem _ hf
      (Submodule.smul_mem _ _ (P.comp_mem_tlNormal hδ hf (P.comp_mem_tlNormal hδ he hf)))

private lemma tnPA_tensor_tnGenS_tnGenS_mem_tlNormal (n : ℕ) :
    (TnPA n).tensor (tnGenS n) (tnGenS n) ∈
      (TnPA n).tlNormal (0 + 0) ((2 * n + 1) + (2 * n + 1)) := by
  rw [tnPA_tensor_tnGenS_tnGenS]
  exact (TnPA n).castHom_mem_tlNormal _ _ (Submodule.smul_mem _ _
    ((TnPA n).unbendRight_mem_tlNormal (tnPA_delta n) _ _
      (tnJwPA_mem_tlNormal (TnPA n) (tnPA_delta n) n (2 * n + 1))))

/-- The `ℂ`-submodule of `(TnPA n).Hom a b` spanned by diagrams with at most one `S` box
(i.e. `tlNormal a b` plus diagrams `(S ⊗ id a) ∘ t` with `t ∈ tlNormal ((2n + 1) + a) b`). -/
@[expose] noncomputable def TnAtMostOneS (n a b : ℕ) : Submodule ℂ ((TnPA n).Hom a b) :=
  (TnPA n).tlNormal a b ⊔
    Submodule.span ℂ
      { f | ∃ t : (TnPA n).Hom ((2 * n + 1) + a) b,
        t ∈ (TnPA n).tlNormal ((2 * n + 1) + a) b ∧
        f = (TnPA n).comp
          ((TnPA n).atPos 0 (tnGenS n) a (by omega : 0 + 0 + a = a)
            (by omega : 0 + (2 * n + 1) + a = (2 * n + 1) + a)) t }

private lemma tnPA_oneS_comp_tl (n : ℕ) {a b c : ℕ}
    {t : (TnPA n).Hom ((2 * n + 1) + a) b} (ht : t ∈ (TnPA n).tlNormal ((2 * n + 1) + a) b)
    {g : (TnPA n).Hom b c} (hg : g ∈ (TnPA n).tlNormal b c) :
    (TnPA n).comp ((TnPA n).comp ((TnPA n).atPos 0 (tnGenS n) a (by omega) (by omega)) t) g ∈
      TnAtMostOneS n a c := by
  rw [(TnPA n).comp_assoc]
  exact Submodule.mem_sup_right (Submodule.subset_span
    ⟨(TnPA n).comp t g, (TnPA n).comp_mem_tlNormal (tnPA_delta n) ht hg, rfl⟩)

private lemma tnPA_tl_comp_oneS (n : ℕ) {a b c : ℕ}
    {f : (TnPA n).Hom a b} (hf : f ∈ (TnPA n).tlNormal a b)
    {t : (TnPA n).Hom ((2 * n + 1) + b) c} (ht : t ∈ (TnPA n).tlNormal ((2 * n + 1) + b) c) :
    (TnPA n).comp f ((TnPA n).comp ((TnPA n).atPos 0 (tnGenS n) b (by omega) (by omega)) t) ∈
      TnAtMostOneS n a c := by
  have hcomm := (TnPA n).atPos_comm 0 (tnGenS n) 0 f 0
    (by omega : 0 + 0 + (0 + a + 0) = a)
    (by omega : 0 + (2 * n + 1) + (0 + a + 0) = (2 * n + 1) + a)
    (by omega : 0 + 0 + 0 + b + 0 = b)
    (by omega : 0 + (2 * n + 1) + 0 + b + 0 = (2 * n + 1) + b)
  rw [(TnPA n).atPos_congr_lr rfl (by omega : 0 + a + 0 = a),
    (TnPA n).atPos_congr_lr (by omega : 0 + 0 + 0 = 0) rfl,
    (TnPA n).atPos_congr_lr (by omega : 0 + (2 * n + 1) + 0 = 2 * n + 1) rfl,
    (TnPA n).atPos_congr_lr rfl (by omega : 0 + b + 0 = b),
    (TnPA n).atPos_zero_zero] at hcomm
  rw [← (TnPA n).comp_assoc, ← hcomm, (TnPA n).comp_assoc]
  exact Submodule.mem_sup_right (Submodule.subset_span
    ⟨(TnPA n).comp ((TnPA n).atPos (2 * n + 1) f 0 (by omega) (by omega)) t,
      (TnPA n).comp_mem_tlNormal (tnPA_delta n)
        ((TnPA n).atPos_mem_tlNormal (2 * n + 1) hf 0 (by omega) (by omega)) ht, rfl⟩)

private lemma tnPA_oneS_comp_oneS (n : ℕ) {a b c : ℕ}
    {t₁ : (TnPA n).Hom ((2 * n + 1) + a) b} (ht₁ : t₁ ∈ (TnPA n).tlNormal ((2 * n + 1) + a) b)
    {t₂ : (TnPA n).Hom ((2 * n + 1) + b) c} (ht₂ : t₂ ∈ (TnPA n).tlNormal ((2 * n + 1) + b) c) :
    (TnPA n).comp
      ((TnPA n).comp ((TnPA n).atPos 0 (tnGenS n) a (by omega) (by omega)) t₁)
      ((TnPA n).comp ((TnPA n).atPos 0 (tnGenS n) b (by omega) (by omega)) t₂) ∈
      TnAtMostOneS n a c := by
  have hcomm := (TnPA n).atPos_comm 0 (tnGenS n) 0 t₁ 0
    (by omega : 0 + 0 + (0 + ((2 * n + 1) + a) + 0) = (2 * n + 1) + a)
    (by omega : 0 + (2 * n + 1) + (0 + ((2 * n + 1) + a) + 0) = (2 * n + 1) + ((2 * n + 1) + a))
    (by omega : 0 + 0 + 0 + b + 0 = b)
    (by omega : 0 + (2 * n + 1) + 0 + b + 0 = (2 * n + 1) + b)
  rw [(TnPA n).atPos_congr_lr rfl (by omega : 0 + ((2 * n + 1) + a) + 0 = (2 * n + 1) + a),
    (TnPA n).atPos_congr_lr (by omega : 0 + 0 + 0 = 0) rfl,
    (TnPA n).atPos_congr_lr (by omega : 0 + (2 * n + 1) + 0 = 2 * n + 1) rfl,
    (TnPA n).atPos_congr_lr rfl (by omega : 0 + b + 0 = b),
    (TnPA n).atPos_zero_zero] at hcomm
  rw [(TnPA n).comp_assoc, ← (TnPA n).comp_assoc t₁, ← hcomm, (TnPA n).comp_assoc,
    ← (TnPA n).comp_assoc]
  have hSS : (TnPA n).comp
        ((TnPA n).atPos 0 (tnGenS n) a (by omega : 0 + 0 + a = a)
          (by omega : 0 + (2 * n + 1) + a = (2 * n + 1) + a))
        ((TnPA n).atPos 0 (tnGenS n) ((2 * n + 1) + a)
          (by omega : 0 + 0 + ((2 * n + 1) + a) = (2 * n + 1) + a)
          (by omega : 0 + (2 * n + 1) + ((2 * n + 1) + a) = (2 * n + 1) + ((2 * n + 1) + a))) =
      (TnPA n).atPos 0 ((TnPA n).tensor (tnGenS n) (tnGenS n)) a
        (by omega : 0 + (0 + 0) + a = a)
        (by omega : 0 + ((2 * n + 1) + (2 * n + 1)) + a = (2 * n + 1) + ((2 * n + 1) + a)) := by
    have hcomp := (TnPA n).tensor_comp
      ((TnPA n).id 0) (tnGenS n) (tnGenS n) ((TnPA n).id (2 * n + 1))
    rw [(TnPA n).id_comp, (TnPA n).comp_id] at hcomp
    have hF1 : (TnPA n).atPos 0 (tnGenS n) a (by omega : 0 + 0 + a = a)
          (by omega : 0 + (2 * n + 1) + a = (2 * n + 1) + a) =
        (TnPA n).atPos 0 ((TnPA n).tensor ((TnPA n).id 0) (tnGenS n)) a
          (by omega : 0 + (0 + 0) + a = a)
          (by omega : 0 + (0 + (2 * n + 1)) + a = (2 * n + 1) + a) := by
      rw [(TnPA n).atPos_zero_left, (TnPA n).atPos_zero_left]
      have hl := (TnPA n).tensor_id_left_castHom (tnGenS n)
      conv_lhs => rw [← hl]
      rw [(TnPA n).castHom_tensor_left, (TnPA n).castHom_trans]
    have hF2 : (TnPA n).atPos 0 (tnGenS n) ((2 * n + 1) + a)
          (by omega : 0 + 0 + ((2 * n + 1) + a) = (2 * n + 1) + a)
          (by omega : 0 + (2 * n + 1) + ((2 * n + 1) + a) = (2 * n + 1) + ((2 * n + 1) + a)) =
        (TnPA n).atPos 0 ((TnPA n).tensor (tnGenS n) ((TnPA n).id (2 * n + 1))) a
          (by omega : 0 + (0 + (2 * n + 1)) + a = (2 * n + 1) + a)
          (by omega : 0 + ((2 * n + 1) + (2 * n + 1)) + a = (2 * n + 1) + ((2 * n + 1) + a)) := by
      rw [(TnPA n).atPos_zero_left, (TnPA n).atPos_zero_left,
        ← (TnPA n).tensor_id (2 * n + 1) a,
        ← (TnPA n).tensor_assoc_castHom (tnGenS n) ((TnPA n).id (2 * n + 1)) ((TnPA n).id a),
        (TnPA n).castHom_trans]
    rw [hF1, hF2, (TnPA n).atPos_comp, hcomp]
  rw [hSS]
  exact Submodule.mem_sup_left ((TnPA n).comp_mem_tlNormal (tnPA_delta n)
    ((TnPA n).atPos_mem_tlNormal 0
      (tnPA_tensor_tnGenS_tnGenS_mem_tlNormal n) a (by omega) (by omega))
    ((TnPA n).comp_mem_tlNormal (tnPA_delta n)
      ((TnPA n).atPos_mem_tlNormal (2 * n + 1) ht₁ 0 (by omega) (by omega)) ht₂))

private lemma tnPA_comp_mem_atMostOneS (n : ℕ) {a b c : ℕ}
    {f : (TnPA n).Hom a b} {g : (TnPA n).Hom b c}
    (hf : f ∈ TnAtMostOneS n a b) (hg : g ∈ TnAtMostOneS n b c) :
    (TnPA n).comp f g ∈ TnAtMostOneS n a c := by
  rcases Submodule.mem_sup.mp hf with ⟨f₀, hf₀, f₁, hf₁, rfl⟩
  rcases Submodule.mem_sup.mp hg with ⟨g₀, hg₀, g₁, hg₁, rfl⟩
  rw [(TnPA n).comp_add_left, (TnPA n).comp_add_right, (TnPA n).comp_add_right]
  refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) (Submodule.add_mem _ ?_ ?_)
  · exact Submodule.mem_sup_left ((TnPA n).comp_mem_tlNormal (tnPA_delta n) hf₀ hg₀)
  · refine Submodule.span_induction ?_ ?_ ?_ ?_ hg₁
    · rintro _ ⟨t, ht, rfl⟩; exact tnPA_tl_comp_oneS n hf₀ ht
    · rw [(TnPA n).comp_zero_right]; exact Submodule.zero_mem _
    · intro x y _ _ hx hy; rw [(TnPA n).comp_add_right]; exact Submodule.add_mem _ hx hy
    · intro r x _ hx; rw [(TnPA n).comp_smul_right]; exact Submodule.smul_mem _ r hx
  · refine Submodule.span_induction ?_ ?_ ?_ ?_ hf₁
    · rintro _ ⟨t, ht, rfl⟩; exact tnPA_oneS_comp_tl n ht hg₀
    · rw [(TnPA n).comp_zero_left]; exact Submodule.zero_mem _
    · intro x y _ _ hx hy; rw [(TnPA n).comp_add_left]; exact Submodule.add_mem _ hx hy
    · intro r x _ hx; rw [(TnPA n).comp_smul_left]; exact Submodule.smul_mem _ r hx
  · refine Submodule.span_induction ?_ ?_ ?_ ?_ hf₁
    · rintro _ ⟨t₁, ht₁, rfl⟩
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hg₁
      · rintro _ ⟨t₂, ht₂, rfl⟩; exact tnPA_oneS_comp_oneS n ht₁ ht₂
      · rw [(TnPA n).comp_zero_right]; exact Submodule.zero_mem _
      · intro x y _ _ hx hy; rw [(TnPA n).comp_add_right]; exact Submodule.add_mem _ hx hy
      · intro r x _ hx; rw [(TnPA n).comp_smul_right]; exact Submodule.smul_mem _ r hx
    · rw [(TnPA n).comp_zero_left]; exact Submodule.zero_mem _
    · intro x y _ _ hx hy; rw [(TnPA n).comp_add_left]; exact Submodule.add_mem _ hx hy
    · intro r x _ hx; rw [(TnPA n).comp_smul_left]; exact Submodule.smul_mem _ r hx

/-- **Appendix A (at most one `S`)**: Every morphism in `TnPA n` is a `ℂ`-linear combination of
Temperley-Lieb normal-form diagrams and single-`S` diagrams `(S ⊗ id a) ∘ t` with `t ∈ tlNormal`. -/
theorem tnPA_at_most_one_S (n : ℕ) {a b : ℕ} (f : (TnPA n).Hom a b) :
    f ∈ TnAtMostOneS n a b := by
  refine TnPA.hom_ind ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ f
  · exact Submodule.zero_mem _
  · intro _ _ _ _ hx hy; exact Submodule.add_mem _ hx hy
  · intro _ _ _ hx; exact Submodule.neg_mem _ hx
  · intro _ _ c _ hx; exact Submodule.smul_mem _ c hx
  · intro m; exact Submodule.mem_sup_left ((TnPA n).id_mem_tlNormal m)
  · intro _ _ _ _ _ hf hg; exact tnPA_comp_mem_atMostOneS n hf hg
  · intro a₁ b₁ a₂ b₂ f g hf hg
    have hAtPosL : ∀ {u v : ℕ} (x : (TnPA n).Hom u v) (r : ℕ),
        x ∈ TnAtMostOneS n u v →
        (TnPA n).atPos 0 x r (by omega) (by omega) ∈ TnAtMostOneS n (u + r) (v + r) := by
      intro u v x r hx
      rcases Submodule.mem_sup.mp hx with ⟨x₀, hx₀, x₁, hx₁, rfl⟩
      rw [(TnPA n).atPos_add]
      refine Submodule.add_mem _
        (Submodule.mem_sup_left ((TnPA n).atPos_mem_tlNormal 0 hx₀ r (by omega) (by omega))) ?_
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hx₁
      · rintro _ ⟨t, ht, rfl⟩
        rw [← (TnPA n).atPos_comp 0 _ _ r (by omega)
          (by omega : 0 + ((2 * n + 1) + u) + r = (2 * n + 1) + (u + r)) (by omega),
          (TnPA n).atPos_atPos,
          (TnPA n).atPos_congr_lr (by omega : 0 + 0 = 0) (by omega : u + r = u + r)]
        exact Submodule.mem_sup_right (Submodule.subset_span
          ⟨(TnPA n).atPos 0 t r (by omega) (by omega),
            (TnPA n).atPos_mem_tlNormal 0 ht r (by omega) (by omega), rfl⟩)
      · rw [(TnPA n).atPos_zero]; exact Submodule.zero_mem _
      · intro x y _ _ hx' hy'; rw [(TnPA n).atPos_add]; exact Submodule.add_mem _ hx' hy'
      · intro c x _ hx'; rw [(TnPA n).atPos_smul]; exact Submodule.smul_mem _ c hx'
    have hAtPosR : ∀ {u v : ℕ} (l : ℕ) (x : (TnPA n).Hom u v),
        x ∈ TnAtMostOneS n u v →
        (TnPA n).atPos l x 0 (by omega) (by omega) ∈ TnAtMostOneS n (l + u) (l + v) := by
      intro u v l x hx
      rcases Submodule.mem_sup.mp hx with ⟨x₀, hx₀, x₁, hx₁, rfl⟩
      rw [(TnPA n).atPos_add]
      refine Submodule.add_mem _
        (Submodule.mem_sup_left ((TnPA n).atPos_mem_tlNormal l hx₀ 0 (by omega) (by omega))) ?_
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hx₁
      · rintro _ ⟨t, ht, rfl⟩
        obtain ⟨α, hα, hαeq⟩ := tnPA_pullOver_left_many n l
        rw [← (TnPA n).atPos_comp l _ _ 0 (by omega)
          (by omega : l + ((2 * n + 1) + u) + 0 = (l + (2 * n + 1)) + u) (by omega),
          (TnPA n).atPos_atPos,
          (TnPA n).atPos_congr_lr (by omega : l + 0 = l) (by omega : u + 0 = u),
          -- factor `atPos l S u` through `atPos l S 0` padded by `u` strands
          show (TnPA n).atPos l (tnGenS n) u (by omega : l + 0 + u = l + u)
              (by omega : l + (2 * n + 1) + u = l + (2 * n + 1) + u) =
            (TnPA n).atPos 0 ((TnPA n).atPos l (tnGenS n) 0 (by omega : l + 0 + 0 = l)
              (by omega : l + (2 * n + 1) + 0 = l + (2 * n + 1))) u
              (by omega) (by omega) from by
            rw [(TnPA n).atPos_atPos,
              (TnPA n).atPos_congr_lr (by omega : 0 + l = l) (by omega : 0 + u = u)],
          ← hαeq,
          ← (TnPA n).atPos_comp 0 _ _ u (by omega)
            (by omega : 0 + ((2 * n + 1) + l) + u = (2 * n + 1) + (l + u)) (by omega),
          (TnPA n).atPos_atPos,
          (TnPA n).atPos_congr_lr (by omega : 0 + 0 = 0) (by omega : l + u = l + u),
          (TnPA n).comp_assoc]
        exact Submodule.mem_sup_right (Submodule.subset_span
          ⟨(TnPA n).comp ((TnPA n).atPos 0 α u (by omega) (by omega))
              ((TnPA n).atPos l t 0 (by omega) (by omega)),
            (TnPA n).comp_mem_tlNormal (tnPA_delta n)
              ((TnPA n).atPos_mem_tlNormal 0 hα u (by omega) (by omega))
              ((TnPA n).atPos_mem_tlNormal l ht 0 (by omega) (by omega)), rfl⟩)
      · rw [(TnPA n).atPos_zero]; exact Submodule.zero_mem _
      · intro x y _ _ hx' hy'; rw [(TnPA n).atPos_add]; exact Submodule.add_mem _ hx' hy'
      · intro c x _ hx'; rw [(TnPA n).atPos_smul]; exact Submodule.smul_mem _ c hx'
    rw [(TnPA n).tensor_eq_comp_atPos f g]
    exact tnPA_comp_mem_atMostOneS n (hAtPosL f a₂ hf) (hAtPosR b₁ g hg)
  · exact Submodule.mem_sup_left (TnPA n).cup_mem_tlNormal
  · exact Submodule.mem_sup_left (TnPA n).cap_mem_tlNormal
  · refine Submodule.mem_sup_right (Submodule.subset_span
      ⟨(TnPA n).castHom rfl (Nat.add_zero (2 * n + 1)).symm ((TnPA n).id (2 * n + 1)),
        (TnPA n).castHom_mem_tlNormal _ _ ((TnPA n).id_mem_tlNormal _), ?_⟩)
    rw [(TnPA n).castHom_comp_right, (TnPA n).comp_id, (TnPA n).castHom_atPos,
      (TnPA n).atPos_zero_zero]

/-- Any Temperley-Lieb normal-form diagram `t : a → b` vanishes when `a + b` is odd. -/
lemma tlNormal_eq_zero_of_odd (P : UnshadedPlanarAlgebra) {a b : ℕ}
    (hodd : (a + b) % 2 = 1) {t : P.Hom a b} (ht : t ∈ P.tlNormal a b) : t = 0 := by
  have hgen : ∀ {u v : ℕ} {f : P.Hom u v}, IsTLNormalGen P f → (u + v) % 2 = 0 := by
    intro u v f hf
    induction hf with
    | id m => omega
    | preCap i r h₁ h₂ _ ih => omega
    | postCup j r h₁ h₂ _ ih => omega
  refine P.tlNormal_induction (motive := fun x ↦ x = 0)
    (fun {f} hf ↦ absurd (hgen hf) (by omega)) rfl
    (fun {x y} hx hy ↦ by rw [hx, hy, add_zero]) (fun c {x} hx ↦ by rw [hx, smul_zero]) ht

/-- Because `k = 2n + 1` is odd, every even-parity box space `(TnPA n).Hom a b` (`(a + b) % 2 = 0`)
consists purely of Temperley-Lieb diagrams (`tlNormal a b`). -/
theorem tnPA_even_mem_tlNormal (n : ℕ) {a b : ℕ} (heven : (a + b) % 2 = 0)
    (f : (TnPA n).Hom a b) : f ∈ (TnPA n).tlNormal a b := by
  rcases Submodule.mem_sup.mp (tnPA_at_most_one_S n f) with ⟨f₀, hf₀, f₁, hf₁, rfl⟩
  have hf₁0 : f₁ = 0 := by
    refine Submodule.span_induction ?_ rfl
      (fun x y _ _ hx hy ↦ by rw [hx, hy, add_zero])
      (fun c x _ hx ↦ by rw [hx, smul_zero]) hf₁
    rintro _ ⟨t, ht, rfl⟩
    rw [tlNormal_eq_zero_of_odd (TnPA n) (by omega) ht, (TnPA n).comp_zero_right]
  rw [hf₁0, add_zero]
  exact hf₀

/-- **Appendix A (closed diagram evaluation)**: Every closed diagram in `(TnPA n).Hom 0 0` is a
scalar multiple of the empty diagram `id 0`. -/
theorem tnPA_closed_eq_smul (n : ℕ) (f : (TnPA n).Hom 0 0) :
    ∃ c : ℂ, f = c • (TnPA n).id 0 :=
  (TnPA n).tlNormal_zero_zero (tnPA_even_mem_tlNormal n (by omega) f)

/-- **Appendix A (sphericality)**: `TnPA n` is spherical (left and right traces agree on every
endomorphism). -/
theorem tnPA_isSpherical (n : ℕ) : (TnPA n).IsSpherical := fun m f ↦
  (TnPA n).tlNormal_spherical (tnPA_delta n) (tnPA_even_mem_tlNormal n (by omega) f)

/-- Planar algebra homomorphism from `TnPA n` to the evaluation model `TnEvalModel n`. -/
noncomputable def tnEvalModelHom (n : ℕ) : PAHom (TnPA n) (TnEvalModel n) :=
  TnPA.lift (TnEvalModel n) (tnSModel n)
    (tnEvalModel_delta n) (tnEvalModel_rotS n)
    (fun hn ↦ tnEvalModel_capS hn) (tnEvalModel_twoS n)

/-- **Appendix A (unconditional consistency)**: The empty diagram in `TnPA n` is nonzero, so the
Appendix A relations (with sharp `rot S = S`) do not collapse `TnPA n` to zero. -/
theorem tnPA_id_zero_ne_zero (n : ℕ) : (TnPA n).id 0 ≠ 0 := by
  intro h
  have h1 := congrArg (tnEvalModelHom n).toFun h
  rw [(tnEvalModelHom n).map_id, map_zero] at h1
  exact tnEvalModel_id_zero_ne_zero n h1

/-- Canonical `ℂ`-linear isomorphism `(TnPA n).Hom 0 0 ≃ₗ[ℂ] ℂ` sending `id 0 ↦ 1`. -/
noncomputable def tnEvalClosed (n : ℕ) : (TnPA n).Hom 0 0 ≃ₗ[ℂ] ℂ :=
  LinearEquiv.ofBijective
    { toFun := fun f ↦ Classical.choose (tnPA_closed_eq_smul n f)
      map_add' := fun f g ↦ by
        set cf := Classical.choose (tnPA_closed_eq_smul n f)
        set cg := Classical.choose (tnPA_closed_eq_smul n g)
        set cfg := Classical.choose (tnPA_closed_eq_smul n (f + g))
        have hf : f = cf • (TnPA n).id 0 := Classical.choose_spec (tnPA_closed_eq_smul n f)
        have hg : g = cg • (TnPA n).id 0 := Classical.choose_spec (tnPA_closed_eq_smul n g)
        have hfg : f + g = cfg • (TnPA n).id 0 :=
          Classical.choose_spec (tnPA_closed_eq_smul n (f + g))
        have hsub : (cfg - (cf + cg)) • (TnPA n).id 0 = 0 := by
          rw [sub_smul, add_smul, ← hf, ← hg, ← hfg, sub_self]
        by_contra hne
        have hne' : cfg - (cf + cg) ≠ 0 := sub_ne_zero.mpr hne
        have h0 := congrArg ((cfg - (cf + cg))⁻¹ • ·) hsub
        simp only [smul_smul, inv_mul_cancel₀ hne', one_smul, smul_zero] at h0
        exact tnPA_id_zero_ne_zero n h0
      map_smul' := fun c f ↦ by
        set cf := Classical.choose (tnPA_closed_eq_smul n f)
        set ccf := Classical.choose (tnPA_closed_eq_smul n (c • f))
        have hf : f = cf • (TnPA n).id 0 := Classical.choose_spec (tnPA_closed_eq_smul n f)
        have hcf : c • f = ccf • (TnPA n).id 0 :=
          Classical.choose_spec (tnPA_closed_eq_smul n (c • f))
        have hsub : (ccf - c * cf) • (TnPA n).id 0 = 0 := by
          rw [sub_smul, mul_smul, ← hf, ← hcf, sub_self]
        change ccf = c * cf -- scalar of `c • f` is `c` times scalar of `f`
        by_contra hne
        have hne' : ccf - c * cf ≠ 0 := sub_ne_zero.mpr hne
        have h0 := congrArg ((ccf - c * cf)⁻¹ • ·) hsub
        simp only [smul_smul, inv_mul_cancel₀ hne', one_smul, smul_zero] at h0
        exact tnPA_id_zero_ne_zero n h0 }
    ⟨fun f g hfg ↦ by
      have hf := Classical.choose_spec (tnPA_closed_eq_smul n f)
      have hg := Classical.choose_spec (tnPA_closed_eq_smul n g)
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk] at hfg
      rw [hf, hg, hfg],
     fun c ↦ ⟨c • (TnPA n).id 0, by
      set d := Classical.choose (tnPA_closed_eq_smul n (c • (TnPA n).id 0))
      have hd : c • (TnPA n).id 0 = d • (TnPA n).id 0 :=
        Classical.choose_spec (tnPA_closed_eq_smul n (c • (TnPA n).id 0))
      change d = c -- chosen scalar of `c • id 0` is `c`
      by_contra hne
      have hne' : d - c ≠ 0 := sub_ne_zero.mpr hne
      have hsub : (d - c) • (TnPA n).id 0 = 0 := by rw [sub_smul, ← hd, sub_self]
      have h0 := congrArg ((d - c)⁻¹ • ·) hsub
      simp only [smul_smul, inv_mul_cancel₀ hne', one_smul, smul_zero] at h0
      exact tnPA_id_zero_ne_zero n h0⟩⟩

/-- `(TnPA n).Hom 0 0` is 1-dimensional over `ℂ`. -/
theorem tnPA_finrank_zero (n : ℕ) : Module.finrank ℂ ((TnPA n).Hom 0 0) = 1 := by
  rw [(tnEvalClosed n).finrank_eq, Module.finrank_self]

end Papers.arxiv_0808_0764

end
