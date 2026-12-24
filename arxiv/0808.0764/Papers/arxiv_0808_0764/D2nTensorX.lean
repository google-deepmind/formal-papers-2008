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

public import Papers.arxiv_0808_0764.D2nTensorXBase

import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# Section 4.1 (Part 2b): Tensor Decompositions of `P` and `Q` by `X` (Lemma 4.13)

This module re-exports Lemmas 4.11 and 4.12 (`D2nTensorXBase`) and proves Lemma 4.13 (`LemmasB3`)
from
Section 4.1 (`sec:category`) of Morrison, Peters, and Snyder, *Skein theory for the $D_{2n}$ planar
algebras* (`arXiv:0808.0764v4`):

* **Lemma 4.13 (`LemmasB3`)**: `P ⊗ f^{(1)} ≅ f^{(2n - 3)}` and `Q ⊗ f^{(1)} ≅ f^{(2n - 3)}`
  (`matIsoPTensorX`, `matIsoQTensorX`).
-/

public section

namespace Papers.arxiv_0808_0764

open UnshadedPlanarAlgebra

/-! ### Part 2: Lemma 4.13 (`LemmasB3`: `P ⊗ f^{(1)} ≅ f^{(2n - 3)}` and
`Q ⊗ f^{(1)} ≅ f^{(2n - 3)}`)
-/

private lemma d2nTensorX_atPos_zero_one_eq_tensor (P : UnshadedPlanarAlgebra) {a b : ℕ}
    (f : P.Hom a b) :
    P.atPos 0 f 1 (by omega : 0 + a + 1 = a + 1) (by omega : 0 + b + 1 = b + 1) =
      P.tensor f (P.id 1) := by
  rw [P.atPos_zero_left, P.castHom_rfl]

private lemma d2nTensorX_atPos_cup_comp_atPos_comp_cap_cast (P : UnshadedPlanarAlgebra)
    {k m : ℕ} (hm : k = m + 1) (f : P.Hom k k) :
    P.comp (P.atPos m P.cup 0 (by omega : m + 0 + 0 = m) (by omega : m + 2 + 0 = k + 1))
      (P.comp (P.atPos 0 f 1 (by omega : 0 + k + 1 = k + 1) (by omega : 0 + k + 1 = k + 1))
        (P.atPos m P.cap 0 (by omega : m + 2 + 0 = k + 1) (by omega : m + 0 + 0 = m))) =
      P.rightPartialTrace m m 1 (P.castHom hm hm f) := by
  subst hm
  simpa only [P.castHom_rfl] using P.atPos_cup_comp_atPos_comp_cap m f

/-- First bending identity for Lemma 4.13:
`(genSSquare ▷ 1) ∘ atPos (2n - 3) cap 0 = bendRight (2n - 3) (2n - 1) genS`. -/
private lemma genSSquare_comp_lastCap (n : ℕ) (hn : 2 ≤ n) :
    (D2nPA n hn).comp
      ((D2nPA n hn).atPos 0 (genSSquare n hn) 1 (by omega : 0 + (2 * n - 2) + 1 = 2 * n - 1)
        (by omega : 0 + (2 * n - 2) + 1 = 2 * n - 1))
      ((D2nPA n hn).atPos (2 * n - 3) (D2nPA n hn).cap 0 (by omega) (by omega)) =
    (D2nPA n hn).bendRight (2 * n - 3) (2 * n - 1)
      ((D2nPA n hn).castHom rfl (by omega : 4 * n - 4 = (2 * n - 3) + (2 * n - 1))
        (genS n hn)) := by
  rw [genSSquare_def]
  set P := D2nPA n hn
  set m := 2 * n - 2
  set k := 2 * n - 3
  have h4 : 4 * n - 4 = m + m := by omega
  rw [P.bendRight_def, P.bendRight_def,
    ← P.atPos_comp 0 _ _ 1 (by omega : 0 + m + 1 = 2 * n - 1)
      (by omega : 0 + (m + (m + m)) + 1 = k + ((2 * n - 1) + (2 * n - 1)))
      (by omega : 0 + m + 1 = 2 * n - 1),
    P.atPos_atPos, P.atPos_atPos,
    P.atPos_congr_lr (by omega : 0 + 0 = 0) (by omega : m + 1 = 2 * n - 1),
    P.atPos_congr_lr (by omega : 0 + m = k + 1) (by omega : 0 + 1 = 1),
    P.comp_assoc]
  have hmerge :
      P.comp (P.atPos (k + 1) (P.nestedCap m) 1
          (by omega : (k + 1) + (m + m) + 1 = k + ((2 * n - 1) + (2 * n - 1)))
          (by omega : (k + 1) + 0 + 1 = 2 * n - 1))
        (P.atPos k P.cap 0 (by omega : k + 2 + 0 = 2 * n - 1) (by omega : k + 0 + 0 = k)) =
      P.atPos k (P.nestedCap (2 * n - 1)) 0
        (by omega : k + ((2 * n - 1) + (2 * n - 1)) + 0 = k + ((2 * n - 1) + (2 * n - 1)))
        (by omega : k + 0 + 0 = k) := by
    have hm1 : 2 * n - 1 = m + 1 := by omega
    have hnc : P.nestedCap (2 * n - 1) =
        P.castHom (by omega : m + 1 + (m + 1) = (2 * n - 1) + (2 * n - 1)) rfl
          (P.comp (P.atPos 1 (P.nestedCap m) 1 (by omega) (by omega)) P.cap) := by
      have h := P.nestedCap_succ_outer m
      have haux : ∀ (x y : ℕ) (hxy : x = y),
          P.nestedCap x = P.castHom (by omega : y + y = x + x) rfl (P.nestedCap y) := by
        intro x y hxy; subst hxy; exact (P.castHom_rfl _).symm
      rw [haux (2 * n - 1) (m + 1) hm1, h]
    rw [hnc, P.atPos_castHom k (by omega : m + 1 + (m + 1) = (2 * n - 1) + (2 * n - 1)) rfl _ 0
        (by omega : k + ((2 * n - 1) + (2 * n - 1)) + 0 = k + ((2 * n - 1) + (2 * n - 1)))
        (by omega : k + 0 + 0 = k),
      ← P.atPos_comp k (P.atPos 1 (P.nestedCap m) 1 (by omega : 1 + (m + m) + 1 = m + 1 + (m + 1))
          (by omega : 1 + 0 + 1 = 2)) P.cap 0
        (by omega : k + (m + 1 + (m + 1)) + 0 = k + ((2 * n - 1) + (2 * n - 1)))
        (by omega : k + 2 + 0 = 2 * n - 1) (by omega : k + 0 + 0 = k),
      P.atPos_atPos,
      P.atPos_congr_lr (by omega : k + 1 = k + 1) (by omega : 1 + 0 = 1)]
  rw [hmerge]
  congr 1
  have h1 := P.atPos_castHom 0 rfl h4 (genS n hn) (2 * n - 1)
    (by omega : 0 + 0 + (2 * n - 1) = 2 * n - 1)
    (by omega : 0 + (m + m) + (2 * n - 1) = k + ((2 * n - 1) + (2 * n - 1)))
  have h2 := P.atPos_castHom 0 rfl (by omega : 4 * n - 4 = k + (2 * n - 1)) (genS n hn)
    (2 * n - 1) (by omega : 0 + 0 + (2 * n - 1) = 2 * n - 1)
    (by omega : 0 + (k + (2 * n - 1)) + (2 * n - 1) = k + ((2 * n - 1) + (2 * n - 1)))
  rw [h1, h2]

/-- Second bending identity for Lemma 4.13:
`atPos (2n - 3) cup 0 ∘ (genSSquare ▷ 1) = bendRight (2n - 1) (2n - 3) genS`. -/
private lemma lastCup_comp_genSSquare (n : ℕ) (hn : 2 ≤ n) :
    (D2nPA n hn).comp
      ((D2nPA n hn).atPos (2 * n - 3) (D2nPA n hn).cup 0 (by omega) (by omega))
      ((D2nPA n hn).atPos 0 (genSSquare n hn) 1 (by omega : 0 + (2 * n - 2) + 1 = 2 * n - 1)
        (by omega : 0 + (2 * n - 2) + 1 = 2 * n - 1)) =
    (D2nPA n hn).bendRight (2 * n - 1) (2 * n - 3)
      ((D2nPA n hn).castHom rfl (by omega : 4 * n - 4 = (2 * n - 1) + (2 * n - 3))
        (genS n hn)) := by
  rw [genSSquare_def]
  set P := D2nPA n hn
  set m := 2 * n - 2
  set k := 2 * n - 3
  have hm : m = k + 1 := by omega
  have h4 : 4 * n - 4 = m + m := by omega
  rw [P.bendRight_def, P.bendRight_def,
    ← P.atPos_comp 0 _ _ 1 (by omega : 0 + m + 1 = 2 * n - 1)
      (by omega : 0 + (m + (m + m)) + 1 = m + (m + m) + 1) (by omega : 0 + m + 1 = 2 * n - 1),
    P.atPos_atPos, P.atPos_atPos,
    P.atPos_congr_lr (by omega : 0 + 0 = 0) (by omega : m + 1 = 2 * n - 1),
    P.atPos_congr_lr (by omega : 0 + m = m) (by omega : 0 + 1 = 1),
    ← P.comp_assoc]
  have hcomm := P.atPos_comm 0 (P.castHom rfl h4 (genS n hn)) k P.cup 0
    (by omega : 0 + 0 + (k + 0 + 0) = k)
    (by omega : 0 + (m + m) + (k + 0 + 0) = (2 * n - 1) + (k + k))
    (by omega : 0 + 0 + k + 2 + 0 = 2 * n - 1)
    (by omega : 0 + (m + m) + k + 2 + 0 = m + (m + m) + 1)
  rw [P.atPos_congr_lr rfl (by omega : k + 0 + 0 = k),
    P.atPos_congr_lr (by omega : 0 + (m + m) + k = (2 * n - 1) + (k + k)) rfl,
    P.atPos_congr_lr (by omega : 0 + 0 + k = k) rfl,
    P.atPos_congr_lr rfl (by omega : k + 2 + 0 = 2 * n - 1)] at hcomm
  rw [← hcomm, P.comp_assoc]
  have hcancel :
      P.comp (P.atPos ((2 * n - 1) + (k + k)) P.cup 0 (by omega)
          (by omega : ((2 * n - 1) + (k + k)) + 2 + 0 = m + (m + m) + 1))
        (P.atPos m (P.nestedCap m) 1 (by omega : m + (m + m) + 1 = m + (m + m) + 1)
          (by omega : m + 0 + 1 = 2 * n - 1)) =
      P.atPos (2 * n - 1) (P.nestedCap k) 0
        (by omega : (2 * n - 1) + (k + k) + 0 = (2 * n - 1) + (k + k))
        (by omega : (2 * n - 1) + 0 + 0 = 2 * n - 1) := by
    have hnc : P.nestedCap m =
        P.castHom (by omega : k + 1 + (k + 1) = m + m) rfl
          (P.comp (P.atPos 1 (P.nestedCap k) 1 (by omega) (by omega)) P.cap) := by
      have h := P.nestedCap_succ_outer k
      have haux : ∀ (x y : ℕ) (hxy : x = y),
          P.nestedCap x = P.castHom (by omega : y + y = x + x) rfl (P.nestedCap y) := by
        intro x y hxy; subst hxy; exact (P.castHom_rfl _).symm
      rw [haux m (k + 1) hm, h]
    rw [hnc, P.atPos_castHom m (by omega : k + 1 + (k + 1) = m + m) rfl _ 1
        (by omega : m + (m + m) + 1 = m + (m + m) + 1) (by omega : m + 0 + 1 = 2 * n - 1),
      ← P.atPos_comp m (P.atPos 1 (P.nestedCap k) 1 (by omega : 1 + (k + k) + 1 = k + 1 + (k + 1))
          (by omega : 1 + 0 + 1 = 2)) P.cap 1
        (by omega : m + (k + 1 + (k + 1)) + 1 = m + (m + m) + 1)
        (by omega : m + 2 + 1 = m + 3) (by omega : m + 0 + 1 = 2 * n - 1),
      P.atPos_atPos,
      P.atPos_congr_lr (by omega : m + 1 = 2 * n - 1) (by omega : 1 + 1 = 2)]
    have hc := P.atPos_comm (2 * n - 1) (P.nestedCap k) 0 P.cup 0
      (by omega : (2 * n - 1) + (k + k) + (0 + 0 + 0) = (2 * n - 1) + (k + k))
      (by omega : (2 * n - 1) + 0 + (0 + 0 + 0) = 2 * n - 1)
      (by omega : (2 * n - 1) + (k + k) + 0 + 2 + 0 = m + (m + m) + 1)
      (by omega : (2 * n - 1) + 0 + 0 + 2 + 0 = m + 3)
    rw [P.atPos_congr_lr rfl (by omega : 0 + 0 + 0 = 0),
      P.atPos_congr_lr (by omega : (2 * n - 1) + (k + k) + 0 = (2 * n - 1) + (k + k)) rfl,
      P.atPos_congr_lr rfl (by omega : 0 + 2 + 0 = 2),
      P.atPos_congr_lr (by omega : (2 * n - 1) + 0 + 0 = 2 * n - 1) rfl] at hc
    rw [← P.comp_assoc, ← hc, P.comp_assoc]
    have hzig : P.comp (P.atPos (2 * n - 1) P.cup 0 (by omega)
          (by omega : (2 * n - 1) + 2 + 0 = m + 3))
        (P.atPos m P.cap 1 (by omega : m + 2 + 1 = m + 3) (by omega)) =
        P.id (2 * n - 1) := by
      have hzig_aux : ∀ (M : ℕ) (hM : M = 2 * n - 1 + 2),
          P.comp (P.atPos (2 * n - 1) P.cup 0 (by omega) (by omega : (2 * n - 1) + 2 + 0 = M))
            (P.atPos m P.cap 1 (by omega : m + 2 + 1 = M) (by omega)) = P.id (2 * n - 1) := by
        intro M hM; subst hM
        rw [P.atPos_congr_lr (by omega : 2 * n - 1 = m + 1) rfl,
          P.atPos_congr_lr rfl (by omega : 1 = 0 + 1)]
        exact P.atPos_zig_right m 0 (2 * n - 1) (by omega)
      exact hzig_aux (m + 3) (by omega)
    rw [hzig, P.comp_id]
  rw [hcancel]
  congr 1
  have h1 := P.atPos_castHom 0 rfl h4 (genS n hn) k (by omega : 0 + 0 + k = k)
    (by omega : 0 + (m + m) + k = (2 * n - 1) + (k + k))
  have h2 := P.atPos_castHom 0 rfl (by omega : 4 * n - 4 = (2 * n - 1) + k) (genS n hn) k
    (by omega : 0 + 0 + k = k) (by omega : 0 + ((2 * n - 1) + k) + k = (2 * n - 1) + (k + k))
  rw [h1, h2]

/-- Fourth term in the expansion of `P ∘ e_{2n - 3} ∘ P` (Lemma 4.13):
`(S ▷ 1) ∘ e_{2n - 3} ∘ (S ▷ 1) = ([2n - 1]_q / [2n - 2]_q) • f^{(2n - 1)}`. -/
private lemma genSSquare_eAt_genSSquare (n : ℕ) (hn : 2 ≤ n) :
    (D2nPA n hn).comp
      ((D2nPA n hn).atPos 0 (genSSquare n hn) 1 (by omega) (by omega))
      ((D2nPA n hn).comp
        ((D2nPA n hn).eAt (2 * n - 1) (2 * n - 3) (by omega))
        ((D2nPA n hn).atPos 0 (genSSquare n hn) 1 (by omega) (by omega))) =
    (qNum n (2 * n - 1) * Ring.inverse (qNum n (2 * n - 2))) •
      (D2nPA n hn).jwPA n (2 * n - 1) := by
  set P := D2nPA n hn
  set a := 2 * n - 1
  set b := 2 * n - 3
  have hab : 4 * n - 4 = a + b := by omega
  have he : P.eAt a b (by omega) =
      P.comp (P.atPos b P.cap 0 (by omega : b + 2 + 0 = a) (by omega : b + 0 + 0 = b))
        (P.atPos b P.cup 0 (by omega : b + 0 + 0 = b) (by omega : b + 2 + 0 = a)) := by
    rw [P.eAt_eq_comp_cap_cup]
    congr 1 <;> exact P.atPos_congr_lr rfl (by omega) _ _ _
  rw [he, P.comp_assoc (P.atPos b P.cap 0 _ _),
    ← P.comp_assoc (P.atPos 0 (genSSquare n hn) 1 _ _) (P.atPos b P.cap 0 _ _),
    genSSquare_comp_lastCap n hn, lastCup_comp_genSSquare n hn]
  have hgen := rightPartialTrace_comp_rightMate_gen P a b (P.castHom rfl hab (genS n hn))
  rw [P.castHom_trans] at hgen
  rw [← hgen]
  have htwo : P.comp (P.rightMate (P.castHom rfl hab (genS n hn)))
      (P.castHom rfl hab (genS n hn)) =
      qNum n (2 * n - 1) • P.jwPA n (a + b) := by
    have hrm : P.rightMate (P.castHom rfl hab (genS n hn)) =
        P.castHom hab rfl (P.rightMate (genS n hn)) := by
      rw [P.rightMate_castHom]
    rw [hrm, P.castHom_comp hab rfl hab, ← genSDown_def, d2nPA_twoS n hn,
      P.castHom_smul, P.castHom_jwPA]
  rw [htwo, P.rightPartialTrace_smul,
    P.nestedPartialTrace_jwPA hn (d2nPA_delta n hn) a b (by omega) (by omega), smul_smul]
  congr 1
  have htop : a + b + 1 = 4 * n - 3 := by omega
  have hsym : a + 1 = 4 * n - 2 - (2 * n - 2) := by omega
  rw [htop, qNum_top_one hn, one_mul, hsym, qNum_symm hn (by omega)]

private noncomputable def d2nTensorX_mixT1 (n : ℕ) (hn : 2 ≤ n) :
    (D2nPA n hn).Hom (2 * n - 1) (2 * n - 1) :=
  (D2nPA n hn).comp
    ((D2nPA n hn).atPos 0 (genSSquare n hn) 1 (by omega) (by omega))
    ((D2nPA n hn).comp ((D2nPA n hn).eAt (2 * n - 1) (2 * n - 3) (by omega))
      ((D2nPA n hn).atPos 0 ((D2nPA n hn).jwPA n (2 * n - 2)) 1 (by omega) (by omega)))

private noncomputable def d2nTensorX_mixT2 (n : ℕ) (hn : 2 ≤ n) :
    (D2nPA n hn).Hom (2 * n - 1) (2 * n - 1) :=
  (D2nPA n hn).comp
    ((D2nPA n hn).atPos 0 ((D2nPA n hn).jwPA n (2 * n - 2)) 1 (by omega) (by omega))
    ((D2nPA n hn).comp ((D2nPA n hn).eAt (2 * n - 1) (2 * n - 3) (by omega))
      ((D2nPA n hn).atPos 0 (genSSquare n hn) 1 (by omega) (by omega)))

private lemma d2nTensorX_mix_T1_topCap (n : ℕ) (hn : 2 ≤ n) :
    let P := D2nPA n hn
    P.comp (d2nTensorX_mixT1 n hn)
        (P.atPos (2 * n - 3) P.cap 0 (by omega : (2 * n - 3) + 2 + 0 = 2 * n - 1)
          (by omega : (2 * n - 3) + 0 + 0 = 2 * n - 3)) =
      (2 * (d2nDelta n)⁻¹) • P.comp
        (P.atPos 0 (genSSquare n hn) 1 (by omega : 0 + (2 * n - 2) + 1 = 2 * n - 1)
          (by omega : 0 + (2 * n - 2) + 1 = 2 * n - 1))
        (P.atPos (2 * n - 3) P.cap 0 (by omega : (2 * n - 3) + 2 + 0 = 2 * n - 1)
          (by omega : (2 * n - 3) + 0 + 0 = 2 * n - 3)) := by
  dsimp only [d2nTensorX_mixT1]
  set P := D2nPA n hn
  set m := 2 * n - 2
  set a := 2 * n - 1
  set k := 2 * n - 3
  have hratio : qNum n a * Ring.inverse (qNum n m) = 2 * (d2nDelta n)⁻¹ := by
    have h1 := qNum_middle_ratio hn
    rw [div_eq_mul_inv, div_eq_mul_inv] at h1
    rw [Ring.inverse_eq_inv]
    exact h1
  rw [P.comp_assoc, P.comp_assoc, P.eAt_eq_comp_cap_cup, P.comp_assoc]
  have hcup_cap : P.comp (P.atPos k P.cup 0 (by omega : k + 0 + 0 = k) (by omega : k + 2 + 0 = a))
      (P.comp (P.atPos 0 (P.jwPA n m) 1 (by omega : 0 + m + 1 = a) (by omega : 0 + m + 1 = a))
        (P.atPos k P.cap 0 (by omega : k + 2 + 0 = a) (by omega : k + 0 + 0 = k))) =
      (2 * (d2nDelta n)⁻¹) • P.jwPA n k := by
    have hma : m + 1 = a := by omega
    have hpt := d2nTensorX_atPos_cup_comp_atPos_comp_cap_cast P (by omega : m = k + 1) (P.jwPA n m)
    have haux : ∀ (x : ℕ) (hx : m + 1 = x),
        P.comp (P.atPos k P.cup 0 (by omega : k + 0 + 0 = k) (by omega : k + 2 + 0 = x))
          (P.comp (P.atPos 0 (P.jwPA n m) 1 (by omega : 0 + m + 1 = x)
              (by omega : 0 + m + 1 = x))
            (P.atPos k P.cap 0 (by omega : k + 2 + 0 = x) (by omega : k + 0 + 0 = k))) =
          P.rightPartialTrace k k 1
            (P.castHom (by omega : m = k + 1) (by omega : m = k + 1) (P.jwPA n m)) := by
      intro x hx; subst hx; exact hpt
    rw [haux a hma, P.castHom_jwPA n (by omega : m = k + 1),
      P.rightPartialTrace_jwPA (d2nPA_delta n hn) (by omega)]
    have hq1 : k + 2 = a := by omega
    have hq2 : k + 1 = m := by omega
    rw [hq1, hq2, hratio]
  have he' : P.atPos k P.cup (a - k - 2) (by omega : k + 0 + (a - k - 2) = a - 2)
        (by omega : k + 2 + (a - k - 2) = a) =
      P.atPos k P.cup 0 (by omega : k + 0 + 0 = k) (by omega : k + 2 + 0 = a) :=
    P.atPos_congr_lr rfl (by omega) _ _ _
  have he'' : P.atPos k P.cap (a - k - 2) (by omega : k + 2 + (a - k - 2) = a)
        (by omega : k + 0 + (a - k - 2) = a - 2) =
      P.atPos k P.cap 0 (by omega : k + 2 + 0 = a) (by omega : k + 0 + 0 = k) :=
    P.atPos_congr_lr rfl (by omega) _ _ _
  rw [he', he'', hcup_cap, P.comp_smul_right, P.comp_smul_right, ← P.comp_assoc]
  congr 1
  have habs : P.comp (P.atPos 0 (genSSquare n hn) 1 (by omega : 0 + m + 1 = a)
        (by omega : 0 + m + 1 = a))
      (P.comp (P.atPos k P.cap 0 (by omega : k + 2 + 0 = a) (by omega : k + 0 + 0 = k))
        (P.jwPA n k)) =
      P.comp (P.atPos 0 (genSSquare n hn) 1 (by omega : 0 + m + 1 = a)
          (by omega : 0 + m + 1 = a))
        (P.atPos k P.cap 0 (by omega : k + 2 + 0 = a) (by omega : k + 0 + 0 = k)) := by
    have hcomm := P.atPos_comm 0 (P.jwPA n k) 0 P.cap 0
      (by omega : 0 + k + (0 + 2 + 0) = a) (by omega : 0 + k + (0 + 2 + 0) = a)
      (by omega : 0 + k + 0 + 0 + 0 = k) (by omega : 0 + k + 0 + 0 + 0 = k)
    rw [P.atPos_congr_lr rfl (by omega : 0 + 2 + 0 = 2),
      P.atPos_congr_lr (by omega : 0 + k + 0 = k) rfl,
      P.atPos_congr_lr rfl (by omega : 0 + 0 + 0 = 0), P.atPos_zero_zero] at hcomm
    rw [← hcomm, ← P.comp_assoc]
    have h1 := P.atPos_comp 0 (genSSquare n hn)
      (P.atPos 0 (P.jwPA n k) 1 (by omega : 0 + k + 1 = m) (by omega : 0 + k + 1 = m)) 1
      (by omega : 0 + m + 1 = a) (by omega : 0 + m + 1 = a) (by omega : 0 + m + 1 = a)
    rw [P.atPos_atPos,
      P.atPos_congr_lr (by omega : 0 + 0 = 0) (by omega : 1 + 1 = 2)] at h1
    rw [h1, genSSquare_comp_jwPA_prev n hn]
  rw [P.comp_assoc, habs]

private lemma d2nTensorX_mix_T2_topCap (n : ℕ) (hn : 2 ≤ n) :
    let P := D2nPA n hn
    P.comp (d2nTensorX_mixT2 n hn)
      (P.atPos (2 * n - 3) P.cap 0 (by omega : (2 * n - 3) + 2 + 0 = 2 * n - 1)
        (by omega : (2 * n - 3) + 0 + 0 = 2 * n - 3)) = 0 := by
  dsimp only [d2nTensorX_mixT2]
  set P := D2nPA n hn
  set m := 2 * n - 2
  set a := 2 * n - 1
  set k := 2 * n - 3
  rw [P.comp_assoc, P.comp_assoc, P.eAt_eq_comp_cap_cup, P.comp_assoc]
  have he' : P.atPos k P.cup (a - k - 2) (by omega : k + 0 + (a - k - 2) = a - 2)
        (by omega : k + 2 + (a - k - 2) = a) =
      P.atPos k P.cup 0 (by omega : k + 0 + 0 = k) (by omega : k + 2 + 0 = a) :=
    P.atPos_congr_lr rfl (by omega) _ _ _
  rw [he']
  have hma : m + 1 = a := by omega
  have hpt := d2nTensorX_atPos_cup_comp_atPos_comp_cap_cast P (by omega : m = k + 1)
    (genSSquare n hn)
  have haux : ∀ (x : ℕ) (hx : m + 1 = x),
      P.comp (P.atPos k P.cup 0 (by omega : k + 0 + 0 = k) (by omega : k + 2 + 0 = x))
        (P.comp (P.atPos 0 (genSSquare n hn) 1 (by omega : 0 + m + 1 = x)
            (by omega : 0 + m + 1 = x))
          (P.atPos k P.cap 0 (by omega : k + 2 + 0 = x) (by omega : k + 0 + 0 = k))) =
        P.rightPartialTrace k k 1
          (P.castHom (by omega : m = k + 1) (by omega : m = k + 1) (genSSquare n hn)) := by
    intro x hx; subst hx; exact hpt
  rw [haux a hma, rightPartialTrace_genSSquare_one n hn, P.comp_zero_right, P.comp_zero_right]

private lemma d2nTensorX_mix_adj (n : ℕ) (hn : 2 ≤ n) :
    StarPlanarAlgebra.adj (d2nTensorX_mixT1 n hn) = d2nTensorX_mixT2 n hn ∧
    StarPlanarAlgebra.adj (d2nTensorX_mixT2 n hn) = d2nTensorX_mixT1 n hn := by
  have h1 : StarPlanarAlgebra.adj (d2nTensorX_mixT1 n hn) = d2nTensorX_mixT2 n hn := by
    dsimp only [d2nTensorX_mixT1, d2nTensorX_mixT2]
    rw [StarPlanarAlgebra.adj_comp, StarPlanarAlgebra.adj_comp,
      StarPlanarAlgebra.adj_atPos, StarPlanarAlgebra.adj_atPos,
      adj_jwPA, adj_genSSquare, (D2nPA n hn).eAt_eq_comp_cap_cup, StarPlanarAlgebra.adj_comp,
      StarPlanarAlgebra.adj_atPos, StarPlanarAlgebra.adj_atPos,
      StarPlanarAlgebra.adj_cap, StarPlanarAlgebra.adj_cup, (D2nPA n hn).comp_assoc]
  exact ⟨h1, by rw [← h1, StarPlanarAlgebra.adj_adj]⟩

private lemma d2nTensorX_mix_botCup (n : ℕ) (hn : 2 ≤ n) :
    let P := D2nPA n hn
    P.comp (P.atPos (2 * n - 3) P.cup 0 (by omega : (2 * n - 3) + 0 + 0 = 2 * n - 3)
        (by omega : (2 * n - 3) + 2 + 0 = 2 * n - 1)) (d2nTensorX_mixT2 n hn) =
      (2 * (d2nDelta n)⁻¹) • P.comp
        (P.atPos (2 * n - 3) P.cup 0 (by omega : (2 * n - 3) + 0 + 0 = 2 * n - 3)
          (by omega : (2 * n - 3) + 2 + 0 = 2 * n - 1))
        (P.atPos 0 (genSSquare n hn) 1 (by omega : 0 + (2 * n - 2) + 1 = 2 * n - 1)
          (by omega : 0 + (2 * n - 2) + 1 = 2 * n - 1)) ∧
    P.comp (P.atPos (2 * n - 3) P.cup 0 (by omega : (2 * n - 3) + 0 + 0 = 2 * n - 3)
        (by omega : (2 * n - 3) + 2 + 0 = 2 * n - 1)) (d2nTensorX_mixT1 n hn) = 0 := by
  have hadj := d2nTensorX_mix_adj n hn
  refine ⟨?_, ?_⟩
  · have h := congrArg StarPlanarAlgebra.adj (d2nTensorX_mix_T1_topCap n hn)
    rw [StarPlanarAlgebra.adj_comp, hadj.left, StarPlanarAlgebra.adj_smul,
      StarPlanarAlgebra.adj_comp, StarPlanarAlgebra.adj_atPos, StarPlanarAlgebra.adj_atPos,
      StarPlanarAlgebra.adj_cap, adj_genSSquare] at h
    have hstar : (starRingEnd ℂ) (2 * (d2nDelta n)⁻¹) = 2 * (d2nDelta n)⁻¹ := by
      rw [map_mul, map_inv₀, map_ofNat]
      change 2 * (star (d2nDelta n))⁻¹ = 2 * (d2nDelta n)⁻¹ -- `starRingEnd ℂ` acts as `star`
      rw [star_d2nDelta]
    rw [hstar] at h
    exact h
  · have h := congrArg StarPlanarAlgebra.adj (d2nTensorX_mix_T2_topCap n hn)
    rw [StarPlanarAlgebra.adj_comp, StarPlanarAlgebra.adj_zero, StarPlanarAlgebra.adj_atPos,
      StarPlanarAlgebra.adj_cap, hadj.right] at h
    exact h

private lemma d2nTensorX_rightPartialTrace_eAt_last (P : UnshadedPlanarAlgebra) {k m a : ℕ}
    (hm : m = k + 1) (ha : a = m + 1) (u v : P.Hom m m) :
    P.rightPartialTrace m m 1
        (P.castHom ha ha
          (P.comp (P.atPos 0 u 1 (by omega) (by omega))
            (P.comp (P.eAt a k (by omega)) (P.atPos 0 v 1 (by omega) (by omega))))) =
      P.comp u v := by
  have h := P.rightPartialTrace_comp_eAt_last k (P.castHom hm hm u) (P.castHom hm hm v)
  have hcast := congrArg (P.castHom hm.symm hm.symm) h
  rw [← P.castHom_comp hm.symm hm.symm hm.symm, P.castHom_trans, P.castHom_rfl,
    P.castHom_trans, P.castHom_rfl] at hcast
  rw [← hcast]
  have haux : ∀ (x y : ℕ) (hxy : x = y) (w : P.Hom (x + 1) (x + 1)),
      P.castHom hxy hxy (P.rightPartialTrace x x 1 w) =
        P.rightPartialTrace y y 1 (P.castHom (by omega) (by omega) w) := by
    intro x y hxy w; subst hxy; simp
  rw [haux (k + 1) m hm.symm]
  congr 1
  rw [← P.castHom_comp (by omega : k + 2 = m + 1) (by omega : k + 2 = m + 1)
      (by omega : k + 2 = m + 1),
    ← P.castHom_comp (by omega : k + 2 = m + 1) (by omega : k + 2 = m + 1)
      (by omega : k + 2 = m + 1),
    ← P.castHom_comp ha ha ha, ← P.castHom_comp ha ha ha]
  congr 1
  · rw [P.castHom_atPos, P.atPos_castHom, P.castHom_atPos]
  · congr 1
    · rw [P.eAt_eq_comp_cap_cup, P.eAt_eq_comp_cap_cup,
        ← P.castHom_comp (by omega : k + 2 = m + 1) (by omega : k + 2 - 2 = m + 1 - 2)
          (by omega : k + 2 = m + 1),
        ← P.castHom_comp ha (by omega : a - 2 = m + 1 - 2) ha,
        P.castHom_atPos, P.castHom_atPos, P.castHom_atPos, P.castHom_atPos]
      congr 1 <;> exact P.atPos_congr_lr rfl (by omega) _ _ _
    · rw [P.castHom_atPos, P.atPos_castHom, P.castHom_atPos]

private lemma d2nTensorX_mix_kill_top (n : ℕ) (hn : 2 ≤ n) {j : ℕ} (hj1 : j + 1 < 2 * n - 2)
    (f : (D2nPA n hn).Hom (2 * n - 2) (2 * n - 2))
    (hf : (D2nPA n hn).comp f ((D2nPA n hn).atPos j (D2nPA n hn).cap (2 * n - 2 - j - 2)
      (by omega) (by omega : j + 0 + (2 * n - 2 - j - 2) = 2 * n - 2 - 2)) = 0) :
    (D2nPA n hn).comp ((D2nPA n hn).atPos 0 f 1 (by omega : 0 + (2 * n - 2) + 1 = 2 * n - 1)
        (by omega : 0 + (2 * n - 2) + 1 = 2 * n - 1))
      ((D2nPA n hn).atPos j (D2nPA n hn).cap (2 * n - 1 - j - 2) (by omega)
        (by omega : j + 0 + (2 * n - 1 - j - 2) = 2 * n - 1 - 2)) = 0 := by
  have hcomp := (D2nPA n hn).atPos_comp 0 f
    ((D2nPA n hn).atPos j (D2nPA n hn).cap (2 * n - 2 - j - 2) (by omega)
      (by omega : j + 0 + (2 * n - 2 - j - 2) = 2 * n - 2 - 2)) 1
    (by omega : 0 + (2 * n - 2) + 1 = 2 * n - 1) (by omega : 0 + (2 * n - 2) + 1 = 2 * n - 1)
    (by omega : 0 + (2 * n - 2 - 2) + 1 = 2 * n - 1 - 2)
  rw [(D2nPA n hn).atPos_atPos,
    (D2nPA n hn).atPos_congr_lr (by omega : 0 + j = j)
      (by omega : 2 * n - 2 - j - 2 + 1 = 2 * n - 1 - j - 2)] at hcomp
  rw [hcomp, hf, (D2nPA n hn).atPos_zero]

private lemma d2nTensorX_mix_kill_bot (n : ℕ) (hn : 2 ≤ n) {j : ℕ}
    (hj5 : 2 * n - 1 < j) (hj : j + 2 ≤ (2 * n - 1) + (2 * n - 1))
    (f : (D2nPA n hn).Hom (2 * n - 2) (2 * n - 2))
    (hf : (D2nPA n hn).comp
      ((D2nPA n hn).atPos (2 * n - 1 - 2 - (j - (2 * n - 1))) (D2nPA n hn).cup
        (2 * n - 2 - (2 * n - 1 - 2 - (j - (2 * n - 1))) - 2)
        (by omega : (2 * n - 1 - 2 - (j - (2 * n - 1))) + 0 +
          (2 * n - 2 - (2 * n - 1 - 2 - (j - (2 * n - 1))) - 2) = 2 * n - 2 - 2)
        (by omega : (2 * n - 1 - 2 - (j - (2 * n - 1))) + 2 +
          (2 * n - 2 - (2 * n - 1 - 2 - (j - (2 * n - 1))) - 2) = 2 * n - 2)) f = 0) :
    (D2nPA n hn).comp
      ((D2nPA n hn).atPos (2 * n - 1 - 2 - (j - (2 * n - 1))) (D2nPA n hn).cup
        (j - (2 * n - 1))
        (by omega : (2 * n - 1 - 2 - (j - (2 * n - 1))) + 0 + (j - (2 * n - 1)) = 2 * n - 1 - 2)
        (by omega : (2 * n - 1 - 2 - (j - (2 * n - 1))) + 2 + (j - (2 * n - 1)) = 2 * n - 1))
      ((D2nPA n hn).atPos 0 f 1 (by omega : 0 + (2 * n - 2) + 1 = 2 * n - 1)
        (by omega : 0 + (2 * n - 2) + 1 = 2 * n - 1)) = 0 := by
  set i := j - (2 * n - 1)
  have hcomp := (D2nPA n hn).atPos_comp 0
    ((D2nPA n hn).atPos (2 * n - 1 - 2 - i) (D2nPA n hn).cup (2 * n - 2 - (2 * n - 1 - 2 - i) - 2)
      (by omega : (2 * n - 1 - 2 - i) + 0 + (2 * n - 2 - (2 * n - 1 - 2 - i) - 2) = 2 * n - 2 - 2)
      (by omega)) f 1
    (by omega : 0 + (2 * n - 2 - 2) + 1 = 2 * n - 1 - 2)
    (by omega : 0 + (2 * n - 2) + 1 = 2 * n - 1) (by omega : 0 + (2 * n - 2) + 1 = 2 * n - 1)
  rw [(D2nPA n hn).atPos_atPos,
    (D2nPA n hn).atPos_congr_lr (by omega : 0 + (2 * n - 1 - 2 - i) = 2 * n - 1 - 2 - i)
      (by omega : 2 * n - 2 - (2 * n - 1 - 2 - i) - 2 + 1 = i)] at hcomp
  rw [hcomp, hf, (D2nPA n hn).atPos_zero]

private lemma d2nTensorX_mix_mid_eq (n : ℕ) (hn : 2 ≤ n) :
    let P := D2nPA n hn
    let a := 2 * n - 1
    let m := 2 * n - 2
    P.capAt (a + a) m (by omega) (P.unbendRight a a (d2nTensorX_mixT1 n hn)) +
      P.capAt (a + a) m (by omega) (P.unbendRight a a (d2nTensorX_mixT2 n hn)) =
    P.capAt (a + a) m (by omega) (P.unbendRight a a
      ((2 * (d2nDelta n)⁻¹) • P.atPos 0 (genSSquare n hn) 1 (by omega) (by omega))) := by
  dsimp only
  set P := D2nPA n hn
  set m := 2 * n - 2
  set a := 2 * n - 1
  set k := 2 * n - 3
  rw [unbendRight_capAt_mid P (by omega : a = m + 1),
    unbendRight_capAt_mid P (by omega : a = m + 1),
    unbendRight_capAt_mid P (by omega : a = m + 1)]
  have htr1 : P.rightPartialTrace m m 1 (P.castHom (by omega) (by omega) (d2nTensorX_mixT1 n hn)) =
      genSSquare n hn := by
    rw [d2nTensorX_mixT1, d2nTensorX_rightPartialTrace_eAt_last P (k := k) (by omega) (by omega),
      genSSquare_comp_jwPA n hn]
  have htr2 : P.rightPartialTrace m m 1 (P.castHom (by omega) (by omega) (d2nTensorX_mixT2 n hn)) =
      genSSquare n hn := by
    rw [d2nTensorX_mixT2, d2nTensorX_rightPartialTrace_eAt_last P (k := k) (by omega) (by omega),
      jwPA_comp_genSSquare n hn]
  have htrR : P.rightPartialTrace m m 1 (P.castHom (by omega : a = m + 1) (by omega : a = m + 1)
      ((2 * (d2nDelta n)⁻¹) • P.atPos 0 (genSSquare n hn) 1
        (by omega : 0 + m + 1 = a) (by omega : 0 + m + 1 = a))) =
      (2 : ℂ) • genSSquare n hn := by
    rw [P.castHom_smul, P.rightPartialTrace_smul, P.castHom_atPos,
      P.rightPartialTrace_atPos_one (d2nPA_delta n hn), smul_smul]
    have hδ0 : d2nDelta n ≠ 0 := by
      rw [← qNum_two]; exact qNum_ne_zero (by omega) (by omega)
    rw [mul_assoc, inv_mul_cancel₀ hδ0, mul_one]
  have hunb_add_m : ∀ x y : P.Hom m m,
      P.unbendRight m m (x + y) = P.unbendRight m m x + P.unbendRight m m y := fun x y ↦ by
    rw [P.unbendRight_def, P.unbendRight_def, P.unbendRight_def, P.atPos_add, P.comp_add_right]
  rw [htr1, htr2, htrR, ← P.castHom_add, ← hunb_add_m, two_smul]

/-- Key mixed identity (`JWEnS.tex`) in the proof of Lemma 4.13:
`(S ▷ 1) ∘ e_{2n - 3} ∘ (f^{(2n - 2)} ▷ 1) + (f^{(2n - 2)} ▷ 1) ∘ e_{2n - 3} ∘ (S ▷ 1)
  = (2 / [2]_q) • (S ▷ 1)`. -/
private lemma jwPA_eAt_genSSquare_add (n : ℕ) (hn : 2 ≤ n) :
    (D2nPA n hn).comp
      ((D2nPA n hn).atPos 0 (genSSquare n hn) 1 (by omega : 0 + (2 * n - 2) + 1 = 2 * n - 1)
        (by omega : 0 + (2 * n - 2) + 1 = 2 * n - 1))
      ((D2nPA n hn).comp
        ((D2nPA n hn).eAt (2 * n - 1) (2 * n - 3) (by omega))
        ((D2nPA n hn).atPos 0 ((D2nPA n hn).jwPA n (2 * n - 2)) 1
          (by omega : 0 + (2 * n - 2) + 1 = 2 * n - 1)
          (by omega : 0 + (2 * n - 2) + 1 = 2 * n - 1))) +
    (D2nPA n hn).comp
      ((D2nPA n hn).atPos 0 ((D2nPA n hn).jwPA n (2 * n - 2)) 1
        (by omega : 0 + (2 * n - 2) + 1 = 2 * n - 1)
        (by omega : 0 + (2 * n - 2) + 1 = 2 * n - 1))
      ((D2nPA n hn).comp
        ((D2nPA n hn).eAt (2 * n - 1) (2 * n - 3) (by omega))
        ((D2nPA n hn).atPos 0 (genSSquare n hn) 1 (by omega : 0 + (2 * n - 2) + 1 = 2 * n - 1)
          (by omega : 0 + (2 * n - 2) + 1 = 2 * n - 1))) =
    (2 * (d2nDelta n)⁻¹) •
      (D2nPA n hn).atPos 0 (genSSquare n hn) 1 (by omega : 0 + (2 * n - 2) + 1 = 2 * n - 1)
        (by omega : 0 + (2 * n - 2) + 1 = 2 * n - 1) := by
  set P := D2nPA n hn
  set m := 2 * n - 2
  set a := 2 * n - 1
  set k := 2 * n - 3
  let T₁ := d2nTensorX_mixT1 n hn
  let T₂ := d2nTensorX_mixT2 n hn
  let R : P.Hom a a := (2 * (d2nDelta n)⁻¹) • P.atPos 0 (genSSquare n hn) 1 (by omega) (by omega)
  change T₁ + T₂ = R -- the summands are `T₁`, `T₂` and the right side is `R`
  have hinj : ∀ {x y : P.Hom a a}, P.unbendRight a a x = P.unbendRight a a y → x = y := by
    intro x y h
    have h' := congrArg (P.bendRight a a) h
    rw [P.bendRight_unbendRight, P.bendRight_unbendRight] at h'
    exact h'
  apply hinj
  apply d2nPA_enoughcappings n hn (M := a + a) (k := 0) (by omega)
  intro j hj
  simp only [Nat.zero_add]
  have hunb_add : P.unbendRight a a (T₁ + T₂) = P.unbendRight a a T₁ + P.unbendRight a a T₂ := by
    rw [P.unbendRight_def, P.unbendRight_def, P.unbendRight_def, P.atPos_add, P.comp_add_right]
  have hunb_zero : ∀ p q : ℕ, P.unbendRight p q 0 = 0 := fun p q ↦ by
    rw [P.unbendRight_def, P.atPos_zero, P.comp_zero_right]
  rw [hunb_add, P.capAt_add]
  by_cases hj1 : j + 1 < m
  · rw [unbendRight_capAt_top P (by omega),
      unbendRight_capAt_top P (by omega),
      unbendRight_capAt_top P (by omega)]
    have h1 : P.comp T₁ (P.atPos j P.cap (a - j - 2) (by omega : j + 2 + (a - j - 2) = a)
        (by omega : j + 0 + (a - j - 2) = a - 2)) = 0 := by
      dsimp only [T₁, d2nTensorX_mixT1]; rw [P.comp_assoc, P.comp_assoc,
        d2nTensorX_mix_kill_top n hn hj1 _ (P.jwPA_comp_atPos_cap (d2nPA_delta n hn)
          (by omega) hj1), P.comp_zero_right, P.comp_zero_right]
    have h2 : P.comp T₂ (P.atPos j P.cap (a - j - 2) (by omega : j + 2 + (a - j - 2) = a)
        (by omega : j + 0 + (a - j - 2) = a - 2)) = 0 := by
      dsimp only [T₂, d2nTensorX_mixT2]; rw [P.comp_assoc, P.comp_assoc,
        d2nTensorX_mix_kill_top n hn hj1 _ (genSSquare_comp_atPos_cap n hn j hj1),
        P.comp_zero_right, P.comp_zero_right]
    have h3 : P.comp R (P.atPos j P.cap (a - j - 2) (by omega : j + 2 + (a - j - 2) = a)
        (by omega : j + 0 + (a - j - 2) = a - 2)) = 0 := by
      dsimp only [R]; rw [P.comp_smul_left,
        d2nTensorX_mix_kill_top n hn hj1 _ (genSSquare_comp_atPos_cap n hn j hj1), smul_zero]
    rw [h1, h2, h3, hunb_zero, P.castHom_zero, add_zero]
  · by_cases hj2 : j = k
    · subst hj2
      rw [unbendRight_capAt_top P (by omega),
        unbendRight_capAt_top P (by omega),
        unbendRight_capAt_top P (by omega)]
      have hpos : P.atPos k P.cap (a - k - 2) (by omega : k + 2 + (a - k - 2) = a)
            (by omega : k + 0 + (a - k - 2) = a - 2) =
          P.atPos k P.cap 0 (by omega : k + 2 + 0 = a) (by omega : k + 0 + 0 = k) :=
        P.atPos_congr_lr rfl (by omega) _ _ _
      rw [hpos, d2nTensorX_mix_T1_topCap n hn, d2nTensorX_mix_T2_topCap n hn, hunb_zero,
        P.castHom_zero, add_zero]
      dsimp only [R]; rw [P.comp_smul_left]
    · by_cases hj3 : j = m
      · subst hj3; exact d2nTensorX_mix_mid_eq n hn
      · by_cases hj4 : j = a
        · subst hj4
          rw [unbendRight_capAt_bot P le_rfl (by omega),
            unbendRight_capAt_bot P le_rfl (by omega),
            unbendRight_capAt_bot P le_rfl (by omega)]
          have hpos : P.atPos (a - 2 - (a - a)) P.cup (a - a)
                (by omega : (a - 2 - (a - a)) + 0 + (a - a) = a - 2)
                (by omega : (a - 2 - (a - a)) + 2 + (a - a) = a) =
              P.atPos k P.cup 0 (by omega : k + 0 + 0 = k) (by omega : k + 2 + 0 = a) :=
            P.atPos_congr_lr (by omega) (by omega) _ _ _
          have hbot := d2nTensorX_mix_botCup n hn
          rw [hpos, hbot.right, hbot.left, hunb_zero, P.castHom_zero, zero_add]
          dsimp only [R]; rw [P.comp_smul_right]
        · have hj5 : a < j := by omega
          have hip : a - 2 - (j - a) + 1 < m := by omega
          rw [unbendRight_capAt_bot P (by omega) (by omega),
            unbendRight_capAt_bot P (by omega) (by omega),
            unbendRight_capAt_bot P (by omega) (by omega)]
          have h1 : P.comp (P.atPos (a - 2 - (j - a)) P.cup (j - a)
              (by omega : (a - 2 - (j - a)) + 0 + (j - a) = a - 2)
              (by omega : (a - 2 - (j - a)) + 2 + (j - a) = a)) T₁ = 0 := by
            dsimp only [T₁, d2nTensorX_mixT1]; rw [← P.comp_assoc,
              d2nTensorX_mix_kill_bot n hn hj5 (by omega) _ (atPos_cup_comp_genSSquare n hn _ hip),
              P.comp_zero_left]
          have h2 : P.comp (P.atPos (a - 2 - (j - a)) P.cup (j - a)
              (by omega : (a - 2 - (j - a)) + 0 + (j - a) = a - 2)
              (by omega : (a - 2 - (j - a)) + 2 + (j - a) = a)) T₂ = 0 := by
            dsimp only [T₂, d2nTensorX_mixT2]; rw [← P.comp_assoc,
              d2nTensorX_mix_kill_bot n hn hj5 (by omega) _
                (P.atPos_cup_comp_jwPA (d2nPA_delta n hn) (by omega) hip), P.comp_zero_left]
          have h3 : P.comp (P.atPos (a - 2 - (j - a)) P.cup (j - a)
              (by omega : (a - 2 - (j - a)) + 0 + (j - a) = a - 2)
              (by omega : (a - 2 - (j - a)) + 2 + (j - a) = a)) R = 0 := by
            dsimp only [R]; rw [P.comp_smul_right,
              d2nTensorX_mix_kill_bot n hn hj5 (by omega) _ (atPos_cup_comp_genSSquare n hn _ hip),
              smul_zero]
          rw [h1, h2, h3, hunb_zero, P.castHom_zero, add_zero]

private lemma d2nTensorX_projPQ_cap_abs (n : ℕ) (hn : 2 ≤ n) (ε : ℂ) :
    let P := D2nPA n hn
    P.comp (P.tensor (projPQ n hn ε) (P.id 1))
        (P.atPos (2 * n - 3) P.cap 0 (by omega) (by omega)) =
      P.comp (P.tensor (projPQ n hn ε) (P.id 1))
        (P.comp (P.atPos (2 * n - 3) P.cap 0 (by omega) (by omega)) (P.jwPA n (2 * n - 3))) := by
  dsimp only
  set P := D2nPA n hn
  set m := 2 * n - 2
  set k := 2 * n - 3
  have hcomm := P.atPos_comm 0 (P.jwPA n k) 0 P.cap 0
    (by omega : 0 + k + (0 + 2 + 0) = m + 1) (by omega : 0 + k + (0 + 2 + 0) = m + 1)
    (by omega : 0 + k + 0 + 0 + 0 = k) (by omega : 0 + k + 0 + 0 + 0 = k)
  rw [P.atPos_congr_lr rfl (by omega : 0 + 2 + 0 = 2),
    P.atPos_congr_lr (by omega : 0 + k + 0 = k) rfl,
    P.atPos_congr_lr rfl (by omega : 0 + 0 + 0 = 0), P.atPos_zero_zero] at hcomm
  rw [← hcomm, ← P.comp_assoc]
  have h1 := P.atPos_comp 0 (projPQ n hn ε)
    (P.atPos 0 (P.jwPA n k) 1 (by omega : 0 + k + 1 = m) (by omega : 0 + k + 1 = m)) 1
    (by omega : 0 + m + 1 = m + 1) (by omega : 0 + m + 1 = m + 1)
    (by omega : 0 + m + 1 = m + 1)
  rw [P.atPos_atPos, d2nTensorX_atPos_zero_one_eq_tensor,
    P.atPos_congr_lr (by omega : 0 + 0 = 0) (by omega : 1 + 1 = 2)] at h1
  rw [h1, projPQ_comp_jwPA_prev n hn ε, d2nTensorX_atPos_zero_one_eq_tensor]

private lemma d2nTensorX_cup_projPQ_abs (n : ℕ) (hn : 2 ≤ n) (ε : ℂ) :
    let P := D2nPA n hn
    P.comp (P.atPos (2 * n - 3) P.cup 0 (by omega) (by omega))
        (P.tensor (projPQ n hn ε) (P.id 1)) =
      P.comp (P.jwPA n (2 * n - 3))
        (P.comp (P.atPos (2 * n - 3) P.cup 0 (by omega) (by omega))
          (P.tensor (projPQ n hn ε) (P.id 1))) := by
  dsimp only
  set P := D2nPA n hn
  set m := 2 * n - 2
  set k := 2 * n - 3
  have hcomm := P.atPos_comm 0 (P.jwPA n k) 0 P.cup 0
    (by omega : 0 + k + (0 + 0 + 0) = k) (by omega : 0 + k + (0 + 0 + 0) = k)
    (by omega : 0 + k + 0 + 2 + 0 = m + 1) (by omega : 0 + k + 0 + 2 + 0 = m + 1)
  rw [P.atPos_congr_lr rfl (by omega : 0 + 0 + 0 = 0),
    P.atPos_congr_lr (by omega : 0 + k + 0 = k) rfl,
    P.atPos_congr_lr rfl (by omega : 0 + 2 + 0 = 2), P.atPos_zero_zero] at hcomm
  rw [← P.comp_assoc, hcomm, P.comp_assoc]
  have h1 := P.atPos_comp 0
    (P.atPos 0 (P.jwPA n k) 1 (by omega : 0 + k + 1 = m) (by omega : 0 + k + 1 = m))
    (projPQ n hn ε) 1 (by omega : 0 + m + 1 = m + 1) (by omega : 0 + m + 1 = m + 1)
    (by omega : 0 + m + 1 = m + 1)
  rw [P.atPos_atPos, d2nTensorX_atPos_zero_one_eq_tensor,
    P.atPos_congr_lr (by omega : 0 + 0 = 0) (by omega : 1 + 1 = 2)] at h1
  rw [h1, jwPA_prev_comp_projPQ n hn ε, d2nTensorX_atPos_zero_one_eq_tensor]

private lemma d2nTensorX_projPQ_gf (n : ℕ) (hn : 2 ≤ n) {ε : ℂ} (hε : ε ^ 2 = 1) :
    let P := D2nPA n hn
    P.comp
      (P.comp (P.atPos (2 * n - 3) P.cup 0 (by omega : (2 * n - 3) + 0 + 0 = 2 * n - 3)
          (by omega : (2 * n - 3) + 2 + 0 = (2 * n - 2) + 1))
        (P.tensor (projPQ n hn ε) (P.id 1)))
      (d2nDelta n • P.comp (P.tensor (projPQ n hn ε) (P.id 1))
        (P.atPos (2 * n - 3) P.cap 0 (by omega : (2 * n - 3) + 2 + 0 = (2 * n - 2) + 1)
          (by omega : (2 * n - 3) + 0 + 0 = 2 * n - 3))) =
      P.jwPA n (2 * n - 3) := by
  dsimp only
  set P := D2nPA n hn
  set m := 2 * n - 2
  set k := 2 * n - 3
  set a := 2 * n - 1
  have hratio : qNum n a * Ring.inverse (qNum n m) = 2 * (d2nDelta n)⁻¹ := by
    have h1 := qNum_middle_ratio hn
    rw [div_eq_mul_inv, div_eq_mul_inv] at h1
    rw [Ring.inverse_eq_inv]
    exact h1
  have hδ0 : d2nDelta n ≠ 0 := by
    rw [← qNum_two]; exact qNum_ne_zero (by omega) (by omega)
  rw [P.comp_smul_right, P.comp_assoc, ← P.comp_assoc (P.tensor (projPQ n hn ε) (P.id 1)),
    P.tensor_comp, projPQ_idem n hn hε, P.id_comp, ← d2nTensorX_atPos_zero_one_eq_tensor,
    d2nTensorX_atPos_cup_comp_atPos_comp_cap_cast P (by omega : m = k + 1) (projPQ n hn ε),
    projPQ_def, P.castHom_smul, P.castHom_add, P.castHom_smul,
    P.rightPartialTrace_smul, P.rightPartialTrace_add, P.rightPartialTrace_smul,
    P.castHom_jwPA n (by omega : m = k + 1),
    P.rightPartialTrace_jwPA (d2nPA_delta n hn) (by omega),
    rightPartialTrace_genSSquare_one n hn, smul_zero, add_zero, smul_smul, smul_smul]
  have hq1 : k + 2 = a := by omega
  have hq2 : k + 1 = m := by omega
  rw [hq1, hq2, hratio]
  have hcoef : d2nDelta n * (2 : ℂ)⁻¹ * (2 * (d2nDelta n)⁻¹) = 1 := by field_simp [hδ0]
  rw [hcoef, one_smul]

private lemma d2nTensorX_jwPA_eAt_mid (n : ℕ) (hn : 2 ≤ n) :
    let P := D2nPA n hn
    P.comp (P.atPos 0 (P.jwPA n (2 * n - 2)) 1 (by omega) (by omega))
      (P.comp (P.eAt (2 * n - 1) (2 * n - 3) (by omega))
        (P.atPos 0 (P.jwPA n (2 * n - 2)) 1 (by omega) (by omega))) =
      (2 * (d2nDelta n)⁻¹) •
        (P.atPos 0 (P.jwPA n (2 * n - 2)) 1 (by omega) (by omega) - P.jwPA n (2 * n - 1)) := by
  dsimp only
  set P := D2nPA n hn
  set m := 2 * n - 2
  set k := 2 * n - 3
  set a := 2 * n - 1
  have hratio : qNum n a * Ring.inverse (qNum n m) = 2 * (d2nDelta n)⁻¹ := by
    have h1 := qNum_middle_ratio hn
    rw [div_eq_mul_inv, div_eq_mul_inv] at h1
    rw [Ring.inverse_eq_inv]
    exact h1
  have hw'' : P.jwPA n a = P.atPos 0 (P.jwPA n m) 1 (by omega) (by omega) -
      (qNum n m * Ring.inverse (qNum n a)) •
        P.comp (P.atPos 0 (P.jwPA n m) 1 (by omega) (by omega))
          (P.comp (P.eAt a k (by omega))
            (P.atPos 0 (P.jwPA n m) 1 (by omega) (by omega))) := by
    have haux : ∀ (x y : ℕ) (hx : k + 1 = x) (hy : k + 2 = y),
        P.jwPA n y = P.atPos 0 (P.jwPA n x) 1 (by omega) (by omega) -
          (qNum n x * Ring.inverse (qNum n y)) •
            P.comp (P.atPos 0 (P.jwPA n x) 1 (by omega) (by omega))
              (P.comp (P.eAt y k (by omega))
                (P.atPos 0 (P.jwPA n x) 1 (by omega) (by omega))) := fun _ _ hx hy ↦ by
      subst hx; subst hy; exact P.jwPA_succ_succ n k
    exact haux m a (by omega) (by omega)
  have hmul := congrArg ((qNum n a * Ring.inverse (qNum n m)) • ·)
    (show (qNum n m * Ring.inverse (qNum n a)) •
        P.comp (P.atPos 0 (P.jwPA n m) 1 (by omega) (by omega))
          (P.comp (P.eAt a k (by omega))
            (P.atPos 0 (P.jwPA n m) 1 (by omega) (by omega))) =
        P.atPos 0 (P.jwPA n m) 1 (by omega) (by omega) - P.jwPA n a by
      rw [hw'', sub_sub_cancel]) -- rearrange Wenzl recurrence
  rw [smul_smul, hratio, show (2 * (d2nDelta n)⁻¹) * (qNum n m * Ring.inverse (qNum n a)) = 1
    by rw [← hratio, mul_assoc, ← mul_assoc (Ring.inverse (qNum n m)),
      Ring.inverse_mul_cancel _ (isUnit_qNum (by omega) (by omega)), one_mul,
      Ring.mul_inverse_cancel _ (isUnit_qNum (by omega) (by omega))], one_smul] at hmul
  exact hmul

private lemma d2nTensorX_projPQ_fg (n : ℕ) (hn : 2 ≤ n) {ε : ℂ} (hε : ε ^ 2 = 1) :
    let P := D2nPA n hn
    P.comp
      (d2nDelta n • P.comp (P.tensor (projPQ n hn ε) (P.id 1))
        (P.atPos (2 * n - 3) P.cap 0 (by omega : (2 * n - 3) + 2 + 0 = (2 * n - 2) + 1)
          (by omega : (2 * n - 3) + 0 + 0 = 2 * n - 3)))
      (P.comp (P.atPos (2 * n - 3) P.cup 0 (by omega : (2 * n - 3) + 0 + 0 = 2 * n - 3)
          (by omega : (2 * n - 3) + 2 + 0 = (2 * n - 2) + 1))
        (P.tensor (projPQ n hn ε) (P.id 1))) =
      P.tensor (projPQ n hn ε) (P.id 1) := by
  dsimp only
  set P := D2nPA n hn
  set m := 2 * n - 2
  set k := 2 * n - 3
  set a := 2 * n - 1
  have hratio : qNum n a * Ring.inverse (qNum n m) = 2 * (d2nDelta n)⁻¹ := by
    have h1 := qNum_middle_ratio hn
    rw [div_eq_mul_inv, div_eq_mul_inv] at h1
    rw [Ring.inverse_eq_inv]
    exact h1
  have hδ0 : d2nDelta n ≠ 0 := by
    rw [← qNum_two]; exact qNum_ne_zero (by omega) (by omega)
  rw [P.comp_smul_left, P.comp_assoc, ← P.comp_assoc (P.atPos k P.cap 0 _ _)]
  have he : P.comp (P.atPos k P.cap 0 (by omega : k + 2 + 0 = m + 1)
        (by omega : k + 0 + 0 = k))
      (P.atPos k P.cup 0 (by omega : k + 0 + 0 = k) (by omega : k + 2 + 0 = m + 1)) =
      P.eAt (m + 1) k (by omega) := by
    rw [P.eAt_eq_comp_cap_cup]
    congr 1 <;> exact P.atPos_congr_lr rfl (by omega) _ _ _
  rw [he, ← d2nTensorX_atPos_zero_one_eq_tensor]
  have hma : m + 1 = a := by omega
  apply P.castHom_injective hma hma
  rw [P.castHom_smul]
  have hexp : P.castHom hma hma
      (P.comp (P.atPos 0 (projPQ n hn ε) 1 (by omega) (by omega))
        (P.comp (P.eAt (m + 1) k (by omega))
          (P.atPos 0 (projPQ n hn ε) 1 (by omega) (by omega)))) =
      P.comp (P.atPos 0 (projPQ n hn ε) 1 (by omega) (by omega))
        (P.comp (P.eAt a k (by omega))
          (P.atPos 0 (projPQ n hn ε) 1 (by omega) (by omega))) := by
    have he_cast : ∀ (x y : ℕ) (hxy : x = y) (hk : k + 1 < x),
        P.castHom hxy hxy (P.eAt x k hk) = P.eAt y k (hxy ▸ hk) := by
      intro x y hxy _; subst hxy; exact P.castHom_rfl _
    rw [← P.castHom_comp hma hma hma, ← P.castHom_comp hma hma hma,
      P.castHom_atPos, he_cast (m + 1) a hma (by omega)]
  have hrhs : P.castHom hma hma (P.atPos 0 (projPQ n hn ε) 1 (by omega) (by omega)) =
      P.atPos 0 (projPQ n hn ε) 1 (by omega) (by omega) := P.castHom_atPos ..
  rw [hexp, hrhs, projPQ_def, P.atPos_smul, P.atPos_add, P.atPos_smul,
    P.comp_smul_left, P.comp_smul_right, P.comp_smul_right,
    P.comp_add_left, P.comp_add_right, P.comp_add_right, P.comp_add_right,
    P.comp_smul_left, P.comp_smul_right, P.comp_smul_right, P.comp_smul_left, P.comp_smul_right,
    d2nTensorX_jwPA_eAt_mid n hn, genSSquare_eAt_genSSquare n hn, hratio]
  have hsq : ε * ε = 1 := by linear_combination hε
  set J : P.Hom a a := P.atPos 0 (P.jwPA n m) 1 (by omega : 0 + m + 1 = a)
    (by omega : 0 + m + 1 = a)
  set S1 : P.Hom a a := P.atPos 0 (genSSquare n hn) 1 (by omega : 0 + m + 1 = a)
    (by omega : 0 + m + 1 = a)
  set E1 := P.comp J (P.comp (P.eAt a k (by omega)) S1)
  set E2 := P.comp S1 (P.comp (P.eAt a k (by omega)) J)
  have hE : ε • E1 + ε • E2 = (ε * (2 * (d2nDelta n)⁻¹)) • S1 := by
    rw [← smul_add, add_comm E1 E2, jwPA_eAt_genSSquare_add n hn, smul_smul]
  calc d2nDelta n • (2 : ℂ)⁻¹ • (2 : ℂ)⁻¹ •
        (((2 * (d2nDelta n)⁻¹) • (J - P.jwPA n a) + ε • E1) +
          (ε • E2 + ε • ε • (2 * (d2nDelta n)⁻¹) • P.jwPA n a))
      = d2nDelta n • (2 : ℂ)⁻¹ • (2 : ℂ)⁻¹ •
        (((2 * (d2nDelta n)⁻¹) • (J - P.jwPA n a) +
          (ε • E1 + ε • E2)) + (2 * (d2nDelta n)⁻¹) • P.jwPA n a) := by
        rw [smul_smul ε ε, hsq, one_smul]
        congr 1; congr 1; congr 1; abel
    _ = d2nDelta n • (2 : ℂ)⁻¹ • (2 : ℂ)⁻¹ •
        ((2 * (d2nDelta n)⁻¹) • J + (ε * (2 * (d2nDelta n)⁻¹)) • S1) := by
        rw [hE, smul_sub]
        congr 1; congr 1; congr 1; abel
    _ = (2 : ℂ)⁻¹ • (J + ε • S1) := by
        rw [smul_add, smul_add, smul_add, smul_smul, smul_smul, smul_smul,
          smul_smul, smul_smul, smul_smul, smul_add, smul_smul]
        congr 1
        · congr 1; field_simp [hδ0]
        · congr 1; field_simp [hδ0]

/-- Generalized Lemma 4.13: `[P_ε ⊗ X] ≅ [f^{(2n - 3)}]` for `ε ^ 2 = 1`. -/
private noncomputable def matIso_projPQ_tensor_X (n : ℕ) (hn : 2 ≤ n) {ε : ℂ} (hε : ε ^ 2 = 1) :
    MatIso
      [ProjObj.tensor ⟨2 * n - 2, projPQ n hn ε, projPQ_idem n hn hε⟩ (ProjObj.X (D2nPA n hn))]
      [d2nObj n hn (.jw ⟨2 * n - 3, by omega⟩)] :=
  let P := D2nPA n hn
  let m := 2 * n - 2
  let k := 2 * n - 3
  let πPQ : ProjObj P := ⟨m, projPQ n hn ε, projPQ_idem n hn hε⟩
  let πPQX : ProjObj P := πPQ.tensor (ProjObj.X P)
  let πk : ProjObj P := d2nObj n hn (.jw ⟨k, by omega⟩)
  let fv : P.Hom (m + 1) k :=
    d2nDelta n • P.comp (P.tensor (projPQ n hn ε) (P.id 1))
      (P.atPos k P.cap 0 (by omega : k + 2 + 0 = m + 1) (by omega : k + 0 + 0 = k))
  let gv : P.Hom k (m + 1) :=
    P.comp (P.atPos k P.cup 0 (by omega : k + 0 + 0 = k) (by omega : k + 2 + 0 = m + 1))
      (P.tensor (projPQ n hn ε) (P.id 1))
  let f : ProjHom πPQX πk :=
    ⟨fv, ProjHom.mem_iff.mpr ⟨by
        change P.comp (P.tensor (projPQ n hn ε) (P.id 1)) fv = fv -- source projection fixes `fv`
        dsimp only [fv]
        rw [P.comp_smul_right, ← P.comp_assoc, P.tensor_comp, projPQ_idem n hn hε, P.id_comp],
      by
        change P.comp fv (P.jwPA n k) = fv -- target projection fixes `fv`
        dsimp only [fv]
        rw [P.comp_smul_left, P.comp_assoc, ← d2nTensorX_projPQ_cap_abs n hn ε]⟩⟩
  let g : ProjHom πk πPQX :=
    ⟨gv, ProjHom.mem_iff.mpr ⟨by
        change P.comp (P.jwPA n k) gv = gv -- source projection fixes `gv`
        exact (d2nTensorX_cup_projPQ_abs n hn ε).symm,
      by
        change P.comp gv (P.tensor (projPQ n hn ε) (P.id 1)) = gv -- target projection fixes `gv`
        dsimp only [gv]
        rw [P.comp_assoc, P.tensor_comp, projPQ_idem n hn hε, P.id_comp]⟩⟩
  { hom := fun i j ↦ match i, j with | ⟨0, _⟩, ⟨0, _⟩ => f
    inv := fun i j ↦ match i, j with | ⟨0, _⟩, ⟨0, _⟩ => g
    hom_inv := by
      funext i j; rcases i with ⟨_ | i, hi⟩ <;> rcases j with ⟨_ | j, hj⟩
      · rw [MatHom.comp_apply, MatHom.id_apply, dite_eq_left rfl]
        change (∑ r : Fin 1, _) = _; rw [Fin.sum_univ_one, ProjHom.eqCast_rfl] -- sum over 1
        exact ProjHom.ext (by
          rw [ProjHom.comp_val, ProjHom.id_val]; exact d2nTensorX_projPQ_fg n hn hε)
      all_goals (exfalso; simp only [List.length_cons, List.length_nil] at hi hj; omega)
    inv_hom := by
      funext i j; rcases i with ⟨_ | i, hi⟩ <;> rcases j with ⟨_ | j, hj⟩
      · rw [MatHom.comp_apply, MatHom.id_apply, dite_eq_left rfl]
        change (∑ r : Fin 1, _) = _; rw [Fin.sum_univ_one, ProjHom.eqCast_rfl] -- sum over 1
        exact ProjHom.ext (by
          rw [ProjHom.comp_val, ProjHom.id_val]; exact d2nTensorX_projPQ_gf n hn hε)
      all_goals (exfalso; simp only [List.length_cons, List.length_nil] at hi hj; omega) }

/-- **Lemma 4.13 (`LemmasB3`, part 1)**: `P ⊗ f^{(1)} ≅ f^{(2n - 3)}` in `Mat(C_{D_{2n}})`. -/
noncomputable def matIsoPTensorX (n : ℕ) (hn : 2 ≤ n) :
    MatIso
      [(d2nObj n hn .P).tensor (ProjObj.X (D2nPA n hn))]
      [d2nObj n hn (.jw ⟨2 * n - 3, by omega⟩)] :=
  have hP : (⟨2 * n - 2, projPQ n hn 1, projPQ_idem n hn (by norm_num)⟩ :
      ProjObj (D2nPA n hn)) = d2nObj n hn .P := by
    dsimp only [d2nObj]; congr 1; rw [projP_eq, projPQ_def, one_smul]
  hP ▸ matIso_projPQ_tensor_X n hn (ε := 1) (by norm_num)

/-- **Lemma 4.13 (`LemmasB3`, part 2)**: `Q ⊗ f^{(1)} ≅ f^{(2n - 3)}` in `Mat(C_{D_{2n}})`. -/
noncomputable def matIsoQTensorX (n : ℕ) (hn : 2 ≤ n) :
    MatIso
      [(d2nObj n hn .Q).tensor (ProjObj.X (D2nPA n hn))]
      [d2nObj n hn (.jw ⟨2 * n - 3, by omega⟩)] :=
  have hQ : (⟨2 * n - 2, projPQ n hn (-1), projPQ_idem n hn (by norm_num)⟩ :
      ProjObj (D2nPA n hn)) = d2nObj n hn .Q := by
    dsimp only [d2nObj]; congr 1
    rw [projQ_eq, projPQ_def, neg_smul, one_smul, sub_eq_add_neg]
  hQ ▸ matIso_projPQ_tensor_X n hn (ε := -1) (by norm_num)

private lemma matIso_projPQ_tensor_X_hom_eq_adj_cast (n : ℕ) (hn : 2 ≤ n) {ε : ℂ}
    (hε : ε ^ 2 = 1) (hstar : (starRingEnd ℂ) ε = ε) (π : ProjObj (D2nPA n hn))
    (heq : (⟨2 * n - 2, projPQ n hn ε, projPQ_idem n hn hε⟩ : ProjObj (D2nPA n hn)) = π) :
    let e : MatIso [π.tensor (ProjObj.X (D2nPA n hn))]
        [d2nObj n hn (.jw ⟨2 * n - 3, by omega⟩)] :=
      heq ▸ matIso_projPQ_tensor_X n hn hε
    (e.hom ⟨0, by simp⟩ ⟨0, by simp⟩).val =
      d2nDelta n • StarPlanarAlgebra.adj (e.inv ⟨0, by simp⟩ ⟨0, by simp⟩).val := by
  subst heq
  -- the entries of `e` are `fv` and `gv` written out
  change d2nDelta n • (D2nPA n hn).comp ((D2nPA n hn).tensor (projPQ n hn ε) ((D2nPA n hn).id 1))
      ((D2nPA n hn).atPos (2 * n - 3) (D2nPA n hn).cap 0
        (by omega : (2 * n - 3) + 2 + 0 = (2 * n - 2) + 1)
        (by omega : (2 * n - 3) + 0 + 0 = 2 * n - 3)) =
    d2nDelta n • StarPlanarAlgebra.adj
      ((D2nPA n hn).comp ((D2nPA n hn).atPos (2 * n - 3) (D2nPA n hn).cup 0
        (by omega : (2 * n - 3) + 0 + 0 = 2 * n - 3)
        (by omega : (2 * n - 3) + 2 + 0 = (2 * n - 2) + 1))
        ((D2nPA n hn).tensor (projPQ n hn ε) ((D2nPA n hn).id 1)))
  congr 1
  have hadjPQ : StarPlanarAlgebra.adj (projPQ n hn ε) = projPQ n hn ε := by
    rw [projPQ_def, StarPlanarAlgebra.adj_smul, StarPlanarAlgebra.adj_add,
      (D2nPA n hn).adj_jwPA, StarPlanarAlgebra.adj_smul, adj_genSSquare, hstar,
      -- `2⁻¹` is fixed by complex conjugation
      show (starRingEnd ℂ) ((2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ by rw [map_inv₀, map_ofNat]]
  rw [StarPlanarAlgebra.adj_comp, StarPlanarAlgebra.adj_tensor, hadjPQ,
    StarPlanarAlgebra.adj_id, StarPlanarAlgebra.adj_atPos, StarPlanarAlgebra.adj_cup]

lemma matIso_P_tensor_X_hom_eq_adj (n : ℕ) (hn : 2 ≤ n) :
    let e := matIsoPTensorX n hn
    (e.hom ⟨0, by simp⟩ ⟨0, by simp⟩).val =
      d2nDelta n • StarPlanarAlgebra.adj (e.inv ⟨0, by simp⟩ ⟨0, by simp⟩).val :=
  matIso_projPQ_tensor_X_hom_eq_adj_cast n hn (ε := 1) (by norm_num) (by simp) _
    (by dsimp only [d2nObj]; congr 1; rw [projP_eq, projPQ_def, one_smul])

lemma matIso_Q_tensor_X_hom_eq_adj (n : ℕ) (hn : 2 ≤ n) :
    let e := matIsoQTensorX n hn
    (e.hom ⟨0, by simp⟩ ⟨0, by simp⟩).val =
      d2nDelta n • StarPlanarAlgebra.adj (e.inv ⟨0, by simp⟩ ⟨0, by simp⟩).val :=
  matIso_projPQ_tensor_X_hom_eq_adj_cast n hn (ε := -1) (by norm_num) (by simp) _
    (by dsimp only [d2nObj]; congr 1; rw [projQ_eq, projPQ_def, neg_smul, one_smul, sub_eq_add_neg])

end Papers.arxiv_0808_0764
