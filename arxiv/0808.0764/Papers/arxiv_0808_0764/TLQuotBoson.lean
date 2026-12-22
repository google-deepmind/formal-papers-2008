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

public import Papers.arxiv_0808_0764.TLQuotBosonBase

import Mathlib.Tactic.Ring

/-!
# Boson Calculus on `tlQuotPA n` (Rotation-Twist Identity)

This module re-exports the boson cup/cap and braiding calculus from `TLQuotBosonBase` and proves
the rotation-twist identity (`qUnder_one_rot_twist`, Lemma 2.5 / `lem:f-twist`) for the top
Jones-Wenzl projection `qP n = f^{(4n-4)}` inside `tlQuotPA n`, used to build the consistency
evaluation model in Section 3.3 (`sec:consistency`) of Morrison, Peters, and Snyder,
*Skein theory for the $D_{2n}$ planar algebras* (`arXiv:0808.0764v4`).

## Main results

* `qUnder_one_rot_twist` (Lemma 2.5): rotation of `qP n` via `qUnder n 1` multiplies by `+i`.
-/

public section

namespace Papers.arxiv_0808_0764

open CategoryTheory Category MonoidalCategory BraidedCategory
open TauCeti TauCeti.TemperleyLieb CategoryTheory.SpinTL
open scoped Matrix

/-! ### Lemma 2.5 (`lem:f-twist`) rotation identity for `qUnder n 1` -/

private noncomputable def tlqb_bInv (n r : ℕ) : (tlQuotPA n).Hom (r + 1) (1 + r) :=
  (toD2nQuot n).map
    (eqToHom (spinTL_of_add n r 1).symm ≫
      (β_ (SpinTL.of (d2nA n) 1) (SpinTL.of (d2nA n) r)).inv ≫
      eqToHom (spinTL_of_add n 1 r))

private noncomputable def tlqb_bHom (n r : ℕ) : (tlQuotPA n).Hom (1 + r) (r + 1) :=
  (toD2nQuot n).map
    (eqToHom (spinTL_of_add n 1 r).symm ≫
      (β_ (SpinTL.of (d2nA n) 1) (SpinTL.of (d2nA n) r)).hom ≫
      eqToHom (spinTL_of_add n r 1))

private lemma tlqb_braid_inv_one_one_comp_cap (n : ℕ) :
    (β_ (SpinTL.of (d2nA n) 1) (SpinTL.of (d2nA n) 1)).inv ≫
      eqToHom (spinTL_of_add n 1 1) ≫ SpinTL.cap (d2nA n) =
    (-((d2nA n : ℂ) ^ 3)) • (eqToHom (spinTL_of_add n 1 1) ≫ SpinTL.cap (d2nA n)) := by
  rw [tlqb_braiding_one_one_inv_d2n]
  have hgen_cap : SpinTL.gen2 (d2nA n) ≫ SpinTL.cap (d2nA n) =
      SpinTL.delta (d2nA n) • SpinTL.cap (d2nA n) :=
    SpinTL.gen2_comp_cap (d2nA n)
  simp only [Preadditive.add_comp, Linear.smul_comp, Category.id_comp, Category.assoc,
    eqToHom_trans_assoc, eqToHom_refl, hgen_cap, Linear.comp_smul, smul_smul, ← add_smul]
  congr 1
  rw [SpinTL.delta_eq_neg_A_sq, Units.val_inv_eq_inv_val]
  have hA : (d2nA n : ℂ) ≠ 0 := Units.ne_zero _
  field_simp [hA]
  ring

private lemma tlqb_bend_braid_zero (n : ℕ) :
    (tlQuotPA n).comp
      ((tlQuotPA n).atPos (1 + 0) (tlQuotPA n).cup 0 (by omega)
        (by omega : (1 + 0) + 2 + 0 = 1 + ((0 + 1) + 1)))
      ((tlQuotPA n).comp
        ((tlQuotPA n).atPos 1 (tlqb_bInv n 0) 1 (by omega)
          (by omega : 1 + (1 + 0) + 1 = 2 + (0 + 1)))
        ((tlQuotPA n).atPos 0 (tlQuotPA n).cap (0 + 1) (by omega) (by omega))) =
    tlqb_bHom n 0 := by
  let T := tlQuotPA n
  have h0 : tlqb_bInv n 0 = T.id 1 := by
    unfold tlqb_bInv
    have hbr : (β_ (SpinTL.of (d2nA n) 1) (SpinTL.of (d2nA n) 0)).inv =
        eqToHom (SpinTL.ext (by simp only [SpinTL.tensorObj_len, SpinTL.len_of])) := by
      have htrans : ∀ {X Y : D2nSpinTL n} (hXY : X = Y),
          (β_ (SpinTL.of (d2nA n) 1) X).inv =
            eqToHom (congrArg (· ⊗ SpinTL.of (d2nA n) 1) hXY) ≫
              (β_ (SpinTL.of (d2nA n) 1) Y).inv ≫
              eqToHom (congrArg (SpinTL.of (d2nA n) 1 ⊗ ·) hXY.symm) := by
        rintro X _ rfl; simp
      rw [htrans (spinTL_of_zero n)]
      have hinv : (β_ (SpinTL.of (d2nA n) 1) (𝟙_ (D2nSpinTL n))).inv =
          (λ_ _).hom ≫ (ρ_ _).inv := by
        apply tlqb_iso_inv_eq
        rw [braiding_tensorUnit_right (SpinTL.of (d2nA n) 1)]; simp
      rw [hinv, leftUnitor_hom_eq_spin, rightUnitor_inv_eq_spin]; simp only [eqToHom_trans]
    rw [hbr]; simp only [eqToHom_trans, eqToHom_refl, CategoryTheory.Functor.map_id]; rfl
  have h0h : tlqb_bHom n 0 = T.id 1 := by
    unfold tlqb_bHom
    have hbr : (β_ (SpinTL.of (d2nA n) 1) (SpinTL.of (d2nA n) 0)).hom =
        eqToHom (SpinTL.ext (by simp only [SpinTL.tensorObj_len, SpinTL.len_of])) := by
      have htrans : ∀ {X Y : D2nSpinTL n} (hXY : X = Y),
          (β_ (SpinTL.of (d2nA n) 1) X).hom =
            eqToHom (congrArg (SpinTL.of (d2nA n) 1 ⊗ ·) hXY) ≫
              (β_ (SpinTL.of (d2nA n) 1) Y).hom ≫
              eqToHom (congrArg (· ⊗ SpinTL.of (d2nA n) 1) hXY.symm) := by
        rintro X _ rfl; simp
      rw [htrans (spinTL_of_zero n), braiding_tensorUnit_right, rightUnitor_hom_eq_spin,
        leftUnitor_inv_eq_spin]
      simp only [eqToHom_trans]
    rw [hbr]; simp only [eqToHom_trans, eqToHom_refl, CategoryTheory.Functor.map_id]; rfl
  rw [h0, h0h, T.atPos_id, T.id_comp]
  exact T.atPos_zig_right 0 0 1 (by omega)

private lemma tlqb_bend_braid_one (n : ℕ) :
    (tlQuotPA n).comp
      ((tlQuotPA n).atPos 2 (tlQuotPA n).cup 0 (by omega) (by omega : 2 + 2 + 0 = 1 + (2 + 1)))
      ((tlQuotPA n).comp
        ((tlQuotPA n).atPos 1 (tlqb_bInv n 1) 1 (by omega) (by omega : 1 + 2 + 1 = 2 + 2))
        ((tlQuotPA n).atPos 0 (tlQuotPA n).cap 2 (by omega) (by omega))) =
    tlqb_bHom n 1 := by
  let T := tlQuotPA n
  -- unfold `T` abbreviation in goal
  change T.comp (T.atPos 2 T.cup 0 (by omega) (by omega : 2 + 2 + 0 = 1 + (2 + 1)))
      (T.comp (T.atPos 1 (tlqb_bInv n 1) 1 (by omega) (by omega : 1 + 2 + 1 = 2 + 2))
        (T.atPos 0 T.cap 2 (by omega) (by omega))) = tlqb_bHom n 1
  have hgen_e : (toD2nQuot n).map (SpinTL.gen2 (d2nA n)) = T.comp T.cap T.cup := by
    rw [SpinTL.gen2_def, Functor.map_comp]; rfl
  have hbi : tlqb_bInv n 1 =
      (((d2nA n)⁻¹ : ℂˣ) : ℂ) • T.id 2 + (d2nA n : ℂ) • T.comp T.cap T.cup := by
    unfold tlqb_bInv
    rw [tlqb_braiding_one_one_inv_d2n]
    simp only [Preadditive.comp_add, Preadditive.add_comp, Linear.comp_smul, Linear.smul_comp,
      Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.id_comp,
      Category.comp_id, Functor.map_add, Functor.map_smul, hgen_e]
    have hid2' : (toD2nQuot n).map (𝟙 (SpinTL.of (d2nA n) 2)) = T.id 2 := by
      rw [CategoryTheory.Functor.map_id]; rfl
    rw [hid2']; rfl
  have hbh : tlqb_bHom n 1 =
      (d2nA n : ℂ) • T.id 2 + (((d2nA n)⁻¹ : ℂˣ) : ℂ) • T.comp T.cap T.cup := by
    unfold tlqb_bHom
    rw [tlqb_braiding_one_one_hom_d2n]
    simp only [Preadditive.comp_add, Preadditive.add_comp, Linear.comp_smul, Linear.smul_comp,
      Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.id_comp,
      Category.comp_id, Functor.map_add, Functor.map_smul, hgen_e]
    have hid2' : (toD2nQuot n).map (𝟙 (SpinTL.of (d2nA n) 2)) = T.id 2 := by
      rw [CategoryTheory.Functor.map_id]; rfl
    rw [hid2']; rfl
  rw [hbi, hbh]
  simp only [T.atPos_add, T.atPos_smul, T.comp_add_left, T.comp_add_right,
    T.comp_smul_left, T.comp_smul_right, T.atPos_id, T.id_comp]
  have ht1 : T.comp (T.atPos 2 T.cup 0 (by omega) (by omega : 2 + 2 + 0 = 2 + 2))
      (T.atPos 0 T.cap 2 (by omega) (by omega)) = T.comp T.cap T.cup := by
    have hc := T.atPos_comm 0 T.cap 0 T.cup 0
      (by omega : 0 + 2 + (0 + 0 + 0) = 2) (by omega : 0 + 0 + (0 + 0 + 0) = 0)
      (by omega : 0 + 2 + 0 + 2 + 0 = 4) (by omega : 0 + 0 + 0 + 2 + 0 = 2)
    rw [T.atPos_congr_lr rfl (by omega : 0 + 0 + 0 = 0),
      T.atPos_congr_lr (by omega : 0 + 2 + 0 = 2) rfl,
      T.atPos_congr_lr (by omega : 0 + 0 + 0 = 0) rfl,
      T.atPos_congr_lr rfl (by omega : 0 + 2 + 0 = 2),
      T.atPos_zero_zero, T.atPos_zero_zero] at hc
    exact hc.symm
  have ht2 : T.comp (T.atPos 2 T.cup 0 (by omega) (by omega : 2 + 2 + 0 = 1 + (2 + 1)))
      (T.comp (T.atPos 1 (T.comp T.cap T.cup) 1 (by omega) (by omega : 1 + 2 + 1 = 2 + 2))
        (T.atPos 0 T.cap 2 (by omega) (by omega))) = T.id 2 := by
    rw [← T.atPos_comp 1 T.cap T.cup 1 (by omega) (by omega : 1 + 0 + 1 = 2) (by omega),
      ← T.comp_assoc (T.atPos 2 T.cup 0 _ _)]
    have hzig1 : T.comp (T.atPos 2 T.cup 0 (by omega) (by omega : 2 + 2 + 0 = 1 + (2 + 1)))
        (T.atPos 1 T.cap 1 (by omega) (by omega : 1 + 0 + 1 = 2)) = T.id 2 :=
      T.atPos_zig_right 1 0 2 (by omega)
    have hzig2 : T.comp (T.atPos 1 T.cup 1 (by omega) (by omega : 1 + 2 + 1 = 2 + 2))
        (T.atPos 0 T.cap 2 (by omega) (by omega)) = T.id 2 :=
      T.atPos_zig_right 0 1 2 (by omega)
    rw [← T.comp_assoc (T.atPos 2 T.cup 0 _ _), hzig1, T.id_comp, hzig2]
  rw [ht1, ht2]
  exact add_comm _ _

private lemma tlqb_bInv_succ (n j : ℕ) :
    tlqb_bInv n (j + 1) =
      (tlQuotPA n).comp
        ((tlQuotPA n).atPos j (tlqb_bInv n 1) 0 (by omega)
          (by omega : j + (1 + 1) + 0 = (j + 1) + 1))
        ((tlQuotPA n).atPos 0 (tlqb_bInv n j) 1 (by omega) (by omega)) := by
  let T := tlQuotPA n
  rw [tlqb_atPos_zero_right, T.atPos_zero_left, tlQuotPA_castHom_map, tlQuotPA_castHom_map]
  unfold tlqb_bInv
  -- `T.comp` is `≫`; each `atPos` is a `qTensor` with `𝟙` between casts
  change (toD2nQuot n).map _ =
    ((toD2nQuot n).map _ ≫ qTensor (𝟙 (qObj n j)) ((toD2nQuot n).map _) ≫
      (toD2nQuot n).map _) ≫
      ((toD2nQuot n).map _ ≫ qTensor ((toD2nQuot n).map _) (𝟙 (qObj n 1)) ≫
        (toD2nQuot n).map _)
  rw [show 𝟙 (qObj n j) = (toD2nQuot n).map (𝟙 (SpinTL.of (d2nA n) j)) from -- unfold id
      (CategoryTheory.Functor.map_id _ _).symm,
    show 𝟙 (qObj n 1) = (toD2nQuot n).map (𝟙 (SpinTL.of (d2nA n) 1)) from -- unfold id
      (CategoryTheory.Functor.map_id _ _).symm,
    ← toD2nQuot_map_sTensor, ← toD2nQuot_map_sTensor]
  simp only [← Functor.map_comp]
  apply congrArg (toD2nQuot n).map
  rw [sTensor_def, sTensor_def]
  have htrans : ∀ {X Y : D2nSpinTL n} (hXY : X = Y),
      (β_ (SpinTL.of (d2nA n) 1) X).inv =
        eqToHom (congrArg (· ⊗ SpinTL.of (d2nA n) 1) hXY) ≫
          (β_ (SpinTL.of (d2nA n) 1) Y).inv ≫
          eqToHom (congrArg (SpinTL.of (d2nA n) 1 ⊗ ·) hXY.symm) := by
    rintro X _ rfl; simp
  rw [htrans (spinTL_of_add n j 1).symm, tlqb_braiding_inv_hexagon_forward]
  simp only [associator_hom_eq_spin, associator_inv_eq_spin,
    MonoidalCategory.tensorHom_id, MonoidalCategory.id_tensorHom,
    MonoidalCategory.comp_whiskerRight, MonoidalCategory.whiskerLeft_comp,
    MonoidalCategory.eqToHom_whiskerRight, MonoidalCategory.whiskerLeft_eqToHom,
    Category.assoc, eqToHom_trans_assoc, eqToHom_trans]

private lemma tlqb_bHom_succ (n j : ℕ) :
    tlqb_bHom n (j + 1) =
      (tlQuotPA n).comp
        ((tlQuotPA n).atPos 0 (tlqb_bHom n j) 1 (by omega)
          (by omega : 0 + (j + 1) + 1 = (j + 1) + 1))
        ((tlQuotPA n).atPos j (tlqb_bHom n 1) 0 (by omega) (by omega)) := by
  let T := tlQuotPA n
  rw [T.atPos_zero_left, tlqb_atPos_zero_right, tlQuotPA_castHom_map, tlQuotPA_castHom_map]
  unfold tlqb_bHom
  -- `T.comp` is `≫`; each `atPos` is a `qTensor` with `𝟙` between casts
  change (toD2nQuot n).map _ =
    ((toD2nQuot n).map _ ≫ qTensor ((toD2nQuot n).map _) (𝟙 (qObj n 1)) ≫
      (toD2nQuot n).map _) ≫
      ((toD2nQuot n).map _ ≫ qTensor (𝟙 (qObj n j)) ((toD2nQuot n).map _) ≫
        (toD2nQuot n).map _)
  rw [show 𝟙 (qObj n j) = (toD2nQuot n).map (𝟙 (SpinTL.of (d2nA n) j)) from -- unfold id
      (CategoryTheory.Functor.map_id _ _).symm,
    show 𝟙 (qObj n 1) = (toD2nQuot n).map (𝟙 (SpinTL.of (d2nA n) 1)) from -- unfold id
      (CategoryTheory.Functor.map_id _ _).symm,
    ← toD2nQuot_map_sTensor, ← toD2nQuot_map_sTensor]
  simp only [← Functor.map_comp]
  apply congrArg (toD2nQuot n).map
  rw [sTensor_def, sTensor_def]
  have htrans : ∀ {X Y : D2nSpinTL n} (hXY : X = Y),
      (β_ (SpinTL.of (d2nA n) 1) X).hom =
        eqToHom (congrArg (SpinTL.of (d2nA n) 1 ⊗ ·) hXY) ≫
          (β_ (SpinTL.of (d2nA n) 1) Y).hom ≫
          eqToHom (congrArg (· ⊗ SpinTL.of (d2nA n) 1) hXY.symm) := by
    rintro X _ rfl; simp
  rw [htrans (spinTL_of_add n j 1).symm, tlqb_braiding_hom_hexagon_forward]
  simp only [associator_hom_eq_spin, associator_inv_eq_spin,
    MonoidalCategory.tensorHom_id, MonoidalCategory.id_tensorHom,
    MonoidalCategory.comp_whiskerRight, MonoidalCategory.whiskerLeft_comp,
    MonoidalCategory.eqToHom_whiskerRight, MonoidalCategory.whiskerLeft_eqToHom,
    Category.assoc, eqToHom_trans_assoc, eqToHom_trans]

private lemma tlqb_bend_braid_hc_cup_b (n j : ℕ) :
    (tlQuotPA n).comp
        ((tlQuotPA n).atPos 1 (tlqb_bInv n j) 2 (by omega)
          (by omega : 1 + (1 + j) + 2 = 2 + (j + 2)))
        ((tlQuotPA n).comp
          ((tlQuotPA n).atPos 0 (tlQuotPA n).cap (j + 2) (by omega)
            (by omega : 0 + 0 + (j + 2) = (j + 1) + 1))
          ((tlQuotPA n).atPos (j + 2) (tlQuotPA n).cup 0 (by omega)
            (by omega : (j + 2) + 2 + 0 = (j + 2) + 2))) =
      (tlQuotPA n).comp
        ((tlQuotPA n).atPos (j + 4) (tlQuotPA n).cup 0
          (by omega : (j + 4) + 0 + 0 = 1 + (j + 1) + 2)
          (by omega : (j + 4) + 2 + 0 = 1 + (j + 1) + 4))
        ((tlQuotPA n).comp
          ((tlQuotPA n).atPos 1 (tlqb_bInv n j) 4 (by omega)
            (by omega : 1 + (1 + j) + 4 = 2 + (j + 4)))
          ((tlQuotPA n).atPos 0 (tlQuotPA n).cap (j + 4) (by omega)
            (by omega : 0 + 0 + (j + 4) = (j + 2) + 2))) := by
  let T := tlQuotPA n
  have hA := T.atPos_comm 0 T.cap (j + 2) T.cup 0
    (by omega : 0 + 2 + ((j + 2) + 0 + 0) = 2 + (j + 2))
    (by omega : 0 + 0 + ((j + 2) + 0 + 0) = (j + 1) + 1)
    (by omega : 0 + 2 + (j + 2) + 2 + 0 = 2 + (j + 4))
    (by omega : 0 + 0 + (j + 2) + 2 + 0 = (j + 2) + 2)
  rw [T.atPos_congr_lr rfl (by omega : j + 2 + 0 + 0 = j + 2),
    T.atPos_congr_lr (by omega : 0 + 0 + (j + 2) = j + 2) rfl,
    T.atPos_congr_lr (by omega : 0 + 2 + (j + 2) = j + 4) rfl,
    T.atPos_congr_lr rfl (by omega : j + 2 + 2 + 0 = j + 4)] at hA
  have hB := T.atPos_comm 1 (tlqb_bInv n j) 2 T.cup 0
    (by omega : 1 + (j + 1) + (2 + 0 + 0) = 1 + (j + 1) + 2)
    (by omega : 1 + (1 + j) + (2 + 0 + 0) = 2 + (j + 2))
    (by omega : 1 + (j + 1) + 2 + 2 + 0 = 1 + (j + 1) + 4)
    (by omega : 1 + (1 + j) + 2 + 2 + 0 = 2 + (j + 4))
  rw [T.atPos_congr_lr rfl (by omega : 2 + 0 + 0 = 2),
    T.atPos_congr_lr (by omega : 1 + (1 + j) + 2 = j + 4) rfl,
    T.atPos_congr_lr (by omega : 1 + (j + 1) + 2 = j + 4) rfl,
    T.atPos_congr_lr rfl (by omega : 2 + 2 + 0 = 4)] at hB
  rw [hA, ← T.comp_assoc, hB, T.comp_assoc]

private lemma tlqb_bend_braid_hc_cap_b (n j : ℕ) :
    (tlQuotPA n).comp
        ((tlQuotPA n).atPos 0 (tlQuotPA n).cap (j + 4) (by omega)
          (by omega : 0 + 0 + (j + 4) = (j + 2) + 2))
        ((tlQuotPA n).comp
          ((tlQuotPA n).atPos (j + 1) (tlqb_bInv n 1) 1 (by omega)
            (by omega : (j + 1) + (1 + 1) + 1 = j + 2 + 2))
          ((tlQuotPA n).atPos j (tlQuotPA n).cap 2 (by omega)
            (by omega : j + 0 + 2 = (j + 1) + 1))) =
      (tlQuotPA n).comp
        ((tlQuotPA n).atPos (j + 3) (tlqb_bInv n 1) 1
          (by omega : (j + 3) + (1 + 1) + 1 = 2 + (j + 4))
          (by omega : (j + 3) + (1 + 1) + 1 = 2 + (j + 4)))
        ((tlQuotPA n).comp
          ((tlQuotPA n).atPos (j + 2) (tlQuotPA n).cap 2 (by omega)
            (by omega : (j + 2) + 0 + 2 = 2 + (j + 2)))
          ((tlQuotPA n).atPos 0 (tlQuotPA n).cap (j + 2) (by omega)
            (by omega : 0 + 0 + (j + 2) = (j + 1) + 1))) := by
  let T := tlQuotPA n
  have hC := T.atPos_comm 0 T.cap (j + 1) (tlqb_bInv n 1) 1
    (by omega : 0 + 2 + ((j + 1) + 2 + 1) = 2 + (j + 4))
    (by omega : 0 + 0 + ((j + 1) + 2 + 1) = (j + 2) + 2)
    (by omega : 0 + 2 + (j + 1) + 2 + 1 = 2 + (j + 4))
    (by omega : 0 + 0 + (j + 1) + 2 + 1 = (j + 2) + 2)
  rw [T.atPos_congr_lr rfl (by omega : j + 1 + 2 + 1 = j + 4),
    T.atPos_congr_lr (by omega : 0 + 0 + (j + 1) = j + 1) rfl,
    T.atPos_congr_lr (by omega : 0 + 2 + (j + 1) = j + 3) rfl,
    T.atPos_congr_lr rfl (by omega : j + 1 + 2 + 1 = j + 4)] at hC
  have hD := T.atPos_comm 0 T.cap j T.cap 2
    (by omega : 0 + 2 + (j + 2 + 2) = 2 + (j + 4))
    (by omega : 0 + 0 + (j + 2 + 2) = (j + 2) + 2)
    (by omega : 0 + 2 + j + 0 + 2 = 2 + (j + 2))
    (by omega : 0 + 0 + j + 0 + 2 = (j + 1) + 1)
  rw [T.atPos_congr_lr rfl (by omega : j + 2 + 2 = j + 4),
    T.atPos_congr_lr (by omega : 0 + 0 + j = j) rfl,
    T.atPos_congr_lr (by omega : 0 + 2 + j = j + 2) rfl,
    T.atPos_congr_lr rfl (by omega : j + 0 + 2 = j + 2)] at hD
  rw [← T.comp_assoc, hC, T.comp_assoc, hD]

private lemma tlqb_bend_braid_hc_b_b (n j : ℕ) :
    (tlQuotPA n).comp
        ((tlQuotPA n).atPos 1 (tlqb_bInv n j) 4
          (by omega : 1 + (j + 1) + 4 = 1 + (j + 1) + 4)
          (by omega : 1 + (1 + j) + 4 = 2 + (j + 4)))
        ((tlQuotPA n).atPos (j + 3) (tlqb_bInv n 1) 1 (by omega)
          (by omega : (j + 3) + (1 + 1) + 1 = 2 + (j + 4))) =
      (tlQuotPA n).comp
        ((tlQuotPA n).atPos (j + 3) (tlqb_bInv n 1) 1 (by omega)
          (by omega : (j + 3) + (1 + 1) + 1 = 1 + (j + 1) + 4))
        ((tlQuotPA n).atPos 1 (tlqb_bInv n j) 4 (by omega)
          (by omega : 1 + (1 + j) + 4 = 2 + (j + 4))) := by
  let T := tlQuotPA n
  have hE := T.atPos_comm 1 (tlqb_bInv n j) 1 (tlqb_bInv n 1) 1
    (by omega : 1 + (j + 1) + (1 + 2 + 1) = 1 + (j + 1) + 4)
    (by omega : 1 + (1 + j) + (1 + 2 + 1) = 2 + (j + 4))
    (by omega : 1 + (j + 1) + 1 + 2 + 1 = 1 + (j + 1) + 4)
    (by omega : 1 + (1 + j) + 1 + 2 + 1 = 2 + (j + 4))
  rw [T.atPos_congr_lr rfl (by omega : 1 + 2 + 1 = 4),
    T.atPos_congr_lr (by omega : 1 + (1 + j) + 1 = j + 3) rfl,
    T.atPos_congr_lr (by omega : 1 + (j + 1) + 1 = j + 3) rfl,
    T.atPos_congr_lr rfl (by omega : 1 + 2 + 1 = 4)] at hE
  exact hE

private lemma tlqb_bend_braid_hc_b_cap (n j : ℕ) :
    (tlQuotPA n).comp
        ((tlQuotPA n).atPos 1 (tlqb_bInv n j) 4
          (by omega : 1 + (j + 1) + 4 = 1 + (j + 1) + 4)
          (by omega : 1 + (1 + j) + 4 = 2 + (j + 4)))
        ((tlQuotPA n).atPos (j + 2) (tlQuotPA n).cap 2 (by omega)
          (by omega : (j + 2) + 0 + 2 = 2 + (j + 2))) =
      (tlQuotPA n).comp
        ((tlQuotPA n).atPos (j + 2) (tlQuotPA n).cap 2 (by omega)
          (by omega : (j + 2) + 0 + 2 = 1 + (j + 1) + 2))
        ((tlQuotPA n).atPos 1 (tlqb_bInv n j) 2 (by omega)
          (by omega : 1 + (1 + j) + 2 = 2 + (j + 2))) := by
  let T := tlQuotPA n
  have hF := T.atPos_comm 1 (tlqb_bInv n j) 0 T.cap 2
    (by omega : 1 + (j + 1) + (0 + 2 + 2) = 1 + (j + 1) + 4)
    (by omega : 1 + (1 + j) + (0 + 2 + 2) = 2 + (j + 4))
    (by omega : 1 + (j + 1) + 0 + 0 + 2 = 1 + (j + 1) + 2)
    (by omega : 1 + (1 + j) + 0 + 0 + 2 = 2 + (j + 2))
  rw [T.atPos_congr_lr rfl (by omega : 0 + 2 + 2 = 4),
    T.atPos_congr_lr (by omega : 1 + (1 + j) + 0 = j + 2) rfl,
    T.atPos_congr_lr (by omega : 1 + (j + 1) + 0 = j + 2) rfl,
    T.atPos_congr_lr rfl (by omega : 0 + 0 + 2 = 2)] at hF
  exact hF

private lemma tlqb_bend_braid_comm_step (n j : ℕ) :
    (tlQuotPA n).comp
        ((tlQuotPA n).atPos (1 + (j + 1)) (tlQuotPA n).cup 0
          (by omega : (1 + (j + 1)) + 0 + 0 = 1 + (j + 1))
          (by omega : (1 + (j + 1)) + 2 + 0 = 1 + (j + 1) + 2))
        ((tlQuotPA n).comp
          ((tlQuotPA n).comp
            ((tlQuotPA n).atPos (j + 1) (tlqb_bInv n 1) 1
              (by omega : (j + 1) + (1 + 1) + 1 = 1 + (j + 1) + 2)
              (by omega : (j + 1) + (1 + 1) + 1 = 1 + (j + 1) + 2))
            ((tlQuotPA n).atPos 1 (tlqb_bInv n j) 2
              (by omega : 1 + (j + 1) + 2 = 1 + (j + 1) + 2)
              (by omega : 1 + (1 + j) + 2 = 2 + (j + 2))))
          ((tlQuotPA n).atPos 0 (tlQuotPA n).cap (j + 2)
            (by omega : 0 + 2 + (j + 2) = 2 + (j + 2))
            (by omega : 0 + 0 + (j + 2) = (j + 1) + 1))) =
      (tlQuotPA n).comp
        ((tlQuotPA n).comp
          ((tlQuotPA n).atPos (1 + j) (tlQuotPA n).cup 1
            (by omega : (1 + j) + 0 + 1 = 1 + (j + 1))
            (by omega : (1 + j) + 2 + 1 = 1 + (j + 1) + 2))
          ((tlQuotPA n).comp
            ((tlQuotPA n).atPos 1 (tlqb_bInv n j) 2
              (by omega : 1 + (j + 1) + 2 = 1 + (j + 1) + 2)
              (by omega : 1 + (1 + j) + 2 = 2 + (j + 2)))
            ((tlQuotPA n).atPos 0 (tlQuotPA n).cap (j + 2)
              (by omega : 0 + 2 + (j + 2) = 2 + (j + 2))
              (by omega : 0 + 0 + (j + 2) = (j + 1) + 1))))
        ((tlQuotPA n).comp
          ((tlQuotPA n).atPos (j + 2) (tlQuotPA n).cup 0
            (by omega : (j + 2) + 0 + 0 = (j + 1) + 1)
            (by omega : (j + 2) + 2 + 0 = (j + 2) + 2))
          ((tlQuotPA n).comp
            ((tlQuotPA n).atPos (j + 1) (tlqb_bInv n 1) 1
              (by omega : (j + 1) + 2 + 1 = (j + 2) + 2)
              (by omega : (j + 1) + 2 + 1 = j + 2 + 2))
            ((tlQuotPA n).atPos j (tlQuotPA n).cap 2
              (by omega : j + 2 + 2 = j + 2 + 2)
              (by omega : j + 0 + 2 = (j + 1) + 1)))) := by
  set T := tlQuotPA n
  have hcup_cup : T.comp (T.atPos (1 + j) T.cup 1 (by omega : (1 + j) + 0 + 1 = 1 + (j + 1))
        (by omega : (1 + j) + 2 + 1 = 1 + (j + 1) + 2))
      (T.atPos (j + 4) T.cup 0 (by omega) (by omega : (j + 4) + 2 + 0 = 1 + (j + 1) + 4)) =
      T.comp (T.atPos (1 + (j + 1)) T.cup 0 (by omega)
        (by omega : (1 + (j + 1)) + 2 + 0 = 1 + (j + 1) + 2))
        (T.atPos (1 + j) T.cup 3 (by omega) (by omega : (1 + j) + 2 + 3 = 1 + (j + 1) + 4)) := by
    have hG := T.atPos_comm (1 + j) T.cup 1 T.cup 0
      (by omega : (1 + j) + 0 + (1 + 0 + 0) = 1 + (j + 1))
      (by omega : (1 + j) + 2 + (1 + 0 + 0) = 1 + (j + 1) + 2)
      (by omega : (1 + j) + 0 + 1 + 2 + 0 = 1 + (j + 1) + 2)
      (by omega : (1 + j) + 2 + 1 + 2 + 0 = 1 + (j + 1) + 4)
    rw [T.atPos_congr_lr rfl (by omega : 1 + 0 + 0 = 1),
      T.atPos_congr_lr (by omega : 1 + j + 2 + 1 = j + 4) rfl,
      T.atPos_congr_lr (by omega : 1 + j + 0 + 1 = 1 + (j + 1)) rfl,
      T.atPos_congr_lr rfl (by omega : 1 + 2 + 0 = 3)] at hG
    exact hG
  have hcup_b1 : T.comp (T.atPos (1 + j) T.cup 3 (by omega : (1 + j) + 0 + 3 = 1 + (j + 1) + 2)
        (by omega : (1 + j) + 2 + 3 = 1 + (j + 1) + 4))
      (T.atPos (j + 3) (tlqb_bInv n 1) 1 (by omega)
        (by omega : (j + 3) + (1 + 1) + 1 = 1 + (j + 1) + 4)) =
      T.comp (T.atPos (j + 1) (tlqb_bInv n 1) 1 (by omega)
        (by omega : (j + 1) + (1 + 1) + 1 = 1 + (j + 1) + 2))
        (T.atPos (1 + j) T.cup 3 (by omega) (by omega : (1 + j) + 2 + 3 = 1 + (j + 1) + 4)) := by
    have hH := T.atPos_comm (1 + j) T.cup 0 (tlqb_bInv n 1) 1
      (by omega : (1 + j) + 0 + (0 + 2 + 1) = 1 + (j + 1) + 2)
      (by omega : (1 + j) + 2 + (0 + 2 + 1) = 1 + (j + 1) + 4)
      (by omega : (1 + j) + 0 + 0 + 2 + 1 = 1 + (j + 1) + 2)
      (by omega : (1 + j) + 2 + 0 + 2 + 1 = 1 + (j + 1) + 4)
    rw [T.atPos_congr_lr rfl (by omega : 0 + 2 + 1 = 3),
      T.atPos_congr_lr (by omega : 1 + j + 2 + 0 = j + 3) rfl,
      T.atPos_congr_lr (by omega : 1 + j + 0 + 0 = j + 1) rfl,
      T.atPos_congr_lr rfl (by omega : 0 + 2 + 1 = 3)] at hH
    exact hH
  have hzig_mid : T.comp (T.atPos (1 + j) T.cup 3 (by omega)
        (by omega : (1 + j) + 2 + 3 = 1 + (j + 1) + 4))
      (T.atPos (j + 2) T.cap 2 (by omega) (by omega : (j + 2) + 0 + 2 = 1 + (j + 1) + 2)) =
      T.id (1 + (j + 1) + 2) := by
    have hz := T.atPos_zig_left (1 + j) 2 (1 + (j + 1) + 2) (by omega)
    rw [T.atPos_congr_lr rfl (by omega : 1 + 2 = 3),
      T.atPos_congr_lr (by omega : 1 + j + 1 = j + 2) rfl] at hz
    exact hz
  simp only [UnshadedPlanarAlgebra.comp_assoc]
  rw [← T.comp_assoc (T.atPos 0 T.cap (j + 2) _ _),
    ← T.comp_assoc (T.atPos 1 (tlqb_bInv n j) 2 _ _), tlqb_bend_braid_hc_cup_b n j,
    T.comp_assoc, T.comp_assoc, tlqb_bend_braid_hc_cap_b n j,
    ← T.comp_assoc (T.atPos 1 (tlqb_bInv n j) 4 _ _), tlqb_bend_braid_hc_b_b n j,
    T.comp_assoc, ← T.comp_assoc (T.atPos 1 (tlqb_bInv n j) 4 _ _), tlqb_bend_braid_hc_b_cap n j,
    ← T.comp_assoc (T.atPos (1 + j) T.cup 1 _ _), hcup_cup,
    T.comp_assoc, ← T.comp_assoc (T.atPos (1 + j) T.cup 3 _ _), hcup_b1,
    T.comp_assoc, ← T.comp_assoc (T.atPos (1 + j) T.cup 3 _ _),
    ← T.comp_assoc (T.atPos (1 + j) T.cup 3 _ _), hzig_mid, T.id_comp]

private lemma bend_braid_inv_one_eq_hom (n : ℕ) :
    ∀ j : ℕ,
      (tlQuotPA n).comp
        ((tlQuotPA n).atPos (1 + j) (tlQuotPA n).cup 0 (by omega)
          (by omega : (1 + j) + 2 + 0 = 1 + ((j + 1) + 1)))
        ((tlQuotPA n).comp
          ((tlQuotPA n).atPos 1 (tlqb_bInv n j) 1 (by omega)
            (by omega : 1 + (1 + j) + 1 = 2 + (j + 1)))
          ((tlQuotPA n).atPos 0 (tlQuotPA n).cap (j + 1) (by omega) (by omega))) =
      tlqb_bHom n j
  | 0 => tlqb_bend_braid_zero n
  | j + 1 => by
    let T := tlQuotPA n
    have ih := bend_braid_inv_one_eq_hom n j
    rw [tlqb_bInv_succ n j, tlqb_bHom_succ n j]
    have hstepA : T.atPos 0 (tlqb_bHom n j) 1 (by omega : 0 + (1 + j) + 1 = 1 + (j + 1))
          (by omega : 0 + (j + 1) + 1 = (j + 1) + 1) =
        T.comp (T.atPos (1 + j) T.cup 1 (by omega) (by omega : (1 + j) + 2 + 1 = 1 + (j + 1) + 2))
          (T.comp (T.atPos 1 (tlqb_bInv n j) 2 (by omega)
              (by omega : 1 + (1 + j) + 2 = 2 + (j + 2)))
            (T.atPos 0 T.cap (j + 2) (by omega) (by omega))) := by
      have h := congrArg (fun u ↦ T.atPos 0 u 1 (by omega : 0 + (1 + j) + 1 = 1 + (j + 1))
        (by omega : 0 + (j + 1) + 1 = (j + 1) + 1)) ih
      rw [← T.atPos_comp 0 (T.atPos (1 + j) T.cup 0 _ _) _ 1
          (by omega) (by omega : 0 + (1 + (j + 1 + 1)) + 1 = 1 + (j + 1) + 2) (by omega),
        ← T.atPos_comp 0 (T.atPos 1 (tlqb_bInv n j) 1 _ _) (T.atPos 0 T.cap (j + 1) _ _) 1
          (by omega) (by omega : 0 + (2 + (j + 1)) + 1 = 2 + (j + 2)) (by omega),
        T.atPos_atPos, T.atPos_atPos, T.atPos_atPos,
        T.atPos_congr_lr (by omega : 0 + (1 + j) = 1 + j) (by omega : 0 + 1 = 1),
        T.atPos_congr_lr (by omega : 0 + 1 = 1) (by omega : 1 + 1 = 2),
        T.atPos_congr_lr (by omega : 0 + 0 = 0) (by omega : (j + 1) + 1 = j + 2)] at h
      exact h.symm
    have hstepB : T.atPos j (tlqb_bHom n 1) 0 (by omega : j + 2 + 0 = (j + 1) + 1)
          (by omega : j + 2 + 0 = (j + 1) + 1) =
        T.comp (T.atPos (j + 2) T.cup 0 (by omega) (by omega : (j + 2) + 2 + 0 = (j + 2) + 2))
          (T.comp (T.atPos (j + 1) (tlqb_bInv n 1) 1 (by omega)
              (by omega : (j + 1) + 2 + 1 = j + 2 + 2))
            (T.atPos j T.cap 2 (by omega) (by omega))) := by
      have h := congrArg (fun u ↦ T.atPos j u 0 (by omega : j + 2 + 0 = (j + 1) + 1)
        (by omega : j + 2 + 0 = (j + 1) + 1)) (tlqb_bend_braid_one n)
      rw [← T.atPos_comp j (T.atPos 2 T.cup 0 _ _) _ 0
          (by omega) (by omega : j + (1 + (2 + 1)) + 0 = (j + 2) + 2) (by omega),
        ← T.atPos_comp j (T.atPos 1 (tlqb_bInv n 1) 1 _ _) (T.atPos 0 T.cap 2 _ _) 0
          (by omega) (by omega : j + (2 + 2) + 0 = j + 2 + 2) (by omega),
        T.atPos_atPos, T.atPos_atPos, T.atPos_atPos,
        T.atPos_congr_lr (by omega : j + 2 = j + 2) (by omega : 0 + 0 = 0),
        T.atPos_congr_lr (by omega : j + 1 = j + 1) (by omega : 1 + 0 = 1),
        T.atPos_congr_lr (by omega : j + 0 = j) (by omega : 2 + 0 = 2)] at h
      exact h.symm
    rw [hstepA, hstepB,
      ← T.atPos_comp 1 (T.atPos j (tlqb_bInv n 1) 0 _ _) (T.atPos 0 (tlqb_bInv n j) 1 _ _) 1
        (by omega) (by omega : 1 + ((j + 1) + 1) + 1 = 1 + (j + 1) + 2) (by omega),
      T.atPos_atPos, T.atPos_atPos,
      T.atPos_congr_lr (by omega : 1 + j = j + 1) (by omega : 0 + 1 = 1),
      T.atPos_congr_lr (by omega : 1 + 0 = 1) (by omega : 1 + 1 = 2)]
    exact tlqb_bend_braid_comm_step n j

private lemma tlqb_jwD2n_whisker_braid_one_one {n : ℕ} (j : ℕ) (hj : j + 1 + 1 ≤ 4 * n - 3) :
    jwD2n n (j + 1 + 1) ≫
      eqToHom (SpinTL.ext (by rw [SpinTL.tensorObj_len, SpinTL.tensorObj_len,
        SpinTL.len_of, SpinTL.len_of, SpinTL.len_of])) ≫
      (SpinTL.of (d2nA n) j ◁ (β_ (SpinTL.of (d2nA n) 1) (SpinTL.of (d2nA n) 1)).hom) ≫
      eqToHom (SpinTL.ext (by rw [SpinTL.tensorObj_len, SpinTL.tensorObj_len,
        SpinTL.len_of, SpinTL.len_of, SpinTL.len_of])).symm =
    (d2nA n : ℂ) • jwD2n n (j + 1 + 1) := by
  have he3 : SpinTL.of (d2nA n) (j + 1 + 1) =
      SpinTL.of (d2nA n) j ⊗ (SpinTL.of (d2nA n) 1 ⊗ SpinTL.of (d2nA n) 1) :=
    SpinTL.ext (by rw [SpinTL.tensorObj_len, SpinTL.tensorObj_len,
      SpinTL.len_of, SpinTL.len_of, SpinTL.len_of])
  rw [tlqb_braiding_one_one_hom_d2n]
  simp only [MonoidalPreadditive.whiskerLeft_add, MonoidalLinear.whiskerLeft_smul,
    MonoidalCategory.whiskerLeft_id, Preadditive.comp_add, Preadditive.add_comp,
    Linear.comp_smul, Linear.smul_comp, Category.id_comp,
    eqToHom_trans, eqToHom_refl, Category.comp_id]
  have hgen : eqToHom he3 ≫
      (SpinTL.of (d2nA n) j ◁
        (eqToHom (spinTL_of_add n 1 1) ≫ SpinTL.gen2 (d2nA n) ≫
          eqToHom (spinTL_of_add n 1 1).symm)) ≫
      eqToHom he3.symm =
      SpinTL.genAt (d2nA n) (j + 1 + 1) ⟨j, by omega⟩ := by
    apply homMat_ext
    have h1 := cupAt_mul_capAt_eq_genAt_val (d2nA n) j 0
    rw [SpinTL.cupAt_def, SpinTL.capAt_def, SpinTL.matTensor_rightUnitor,
      SpinTL.matTensor_rightUnitor, SpinTL.matTensor_mul, Matrix.one_mul] at h1
    rw [← h1]
    have h2 : eqToHom he3 ≫
        (SpinTL.of (d2nA n) j ◁
          (eqToHom (spinTL_of_add n 1 1) ≫ SpinTL.gen2 (d2nA n) ≫
            eqToHom (spinTL_of_add n 1 1).symm)) ≫
        eqToHom he3.symm =
        sTensor (𝟙 (SpinTL.of (d2nA n) j)) (SpinTL.gen2 (d2nA n)) := by
      rw [sTensor_def, MonoidalCategory.id_tensorHom]
      simp only [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_eqToHom,
        Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
    have hmt : spHomMat (sTensor (𝟙 (SpinTL.of (d2nA n) j)) (SpinTL.gen2 (d2nA n))) =
        SpinTL.matTensor (spHomMat (𝟙 (SpinTL.of (d2nA n) j)))
          (spHomMat (SpinTL.gen2 (d2nA n))) := by
      have h1' : spHomMat (sTensor (𝟙 (SpinTL.of (d2nA n) j)) (SpinTL.gen2 (d2nA n))) =
          SpinTL.matCast (rfl : j + 2 = j + 2) *
            SpinTL.matTensor (spHomMat (𝟙 (SpinTL.of (d2nA n) j)))
              (spHomMat (SpinTL.gen2 (d2nA n))) *
            SpinTL.matCast (rfl : j + 2 = j + 2) := by
        rw [sTensor_def]; unfold spHomMat
        rw [SpinTL.comp_val, SpinTL.comp_val, SpinTL.eqToHom_val, SpinTL.eqToHom_val,
          SpinTL.tensorHom_val]
        rfl
      rw [h1', SpinTL.matCast_rfl, Matrix.one_mul, Matrix.mul_one]
    rw [h2, hmt]
    simp only [spHomMat, SpinTL.id_val, SpinTL.gen2_def, SpinTL.comp_val,
      SpinTL.cap_val, SpinTL.cup_val]
    rfl
  rw [hgen, jwD2n_comp_genAt (n := n) (j := j + 1 + 1) (by omega) ⟨j, by omega⟩,
    smul_zero, add_zero]

private lemma jwD2n_comp_braid_one_left {n : ℕ} :
    ∀ (j : ℕ) (_hj : j + 1 ≤ 4 * n - 3),
      jwD2n n (j + 1) ≫
        eqToHom (SpinTL.ext (by simp only [SpinTL.tensorObj_len, SpinTL.len_of]; omega)) ≫
        (β_ (SpinTL.of (d2nA n) 1) (SpinTL.of (d2nA n) j)).hom ≫
        eqToHom (SpinTL.ext (by simp only [SpinTL.tensorObj_len, SpinTL.len_of])) =
      (d2nA n : ℂ) ^ j • jwD2n n (j + 1)
  | 0, _ => by
    have hbr : (β_ (SpinTL.of (d2nA n) 1) (SpinTL.of (d2nA n) 0)).hom =
        eqToHom (SpinTL.ext (by simp only [SpinTL.tensorObj_len, SpinTL.len_of])) := by
      have htrans : ∀ {X Y : D2nSpinTL n} (hXY : X = Y),
          (β_ (SpinTL.of (d2nA n) 1) X).hom =
            eqToHom (congrArg (SpinTL.of (d2nA n) 1 ⊗ ·) hXY) ≫
              (β_ (SpinTL.of (d2nA n) 1) Y).hom ≫
              eqToHom (congrArg (· ⊗ SpinTL.of (d2nA n) 1) hXY.symm) := by
        rintro X _ rfl; simp
      rw [htrans (spinTL_of_zero n), braiding_tensorUnit_right, rightUnitor_hom_eq_spin,
        leftUnitor_inv_eq_spin]
      simp only [eqToHom_trans]
    rw [hbr, pow_zero, one_smul]
    simp only [eqToHom_trans, eqToHom_refl, Category.comp_id]
  | j + 1, hj => by
    have ih := jwD2n_comp_braid_one_left (n := n) j (by omega)
    have htrans : ∀ {X Y : D2nSpinTL n} (hXY : X = Y),
        (β_ (SpinTL.of (d2nA n) 1) X).hom =
          eqToHom (congrArg (SpinTL.of (d2nA n) 1 ⊗ ·) hXY) ≫
            (β_ (SpinTL.of (d2nA n) 1) Y).hom ≫
            eqToHom (congrArg (· ⊗ SpinTL.of (d2nA n) 1) hXY.symm) := by
      rintro X _ rfl; simp
    rw [htrans (spinTL_of_add n j 1).symm, tlqb_braiding_hom_hexagon_forward]
    simp only [associator_hom_eq_spin, associator_inv_eq_spin,
      Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
    have habs : jwD2n n (j + 1 + 1) =
        jwD2n n (j + 1 + 1) ≫
          eqToHom (spinTL_of_add n (j + 1) 1).symm ≫
          (jwD2n n (j + 1) ▷ SpinTL.of (d2nA n) 1) ≫
          eqToHom (spinTL_of_add n (j + 1) 1) :=
      (jwD2n_comp_whiskerRight_jwD2n (n := n) (m := j + 1 + 1) (s := 1) (by omega) (by omega)).symm
    have he1 : SpinTL.of (d2nA n) (j + 1 + 1) =
        (SpinTL.of (d2nA n) 1 ⊗ SpinTL.of (d2nA n) j) ⊗ SpinTL.of (d2nA n) 1 :=
      SpinTL.ext (by simp only [SpinTL.tensorObj_len, SpinTL.len_of]; omega)
    have he2 : SpinTL.of (d2nA n) (j + 1 + 1) =
        (SpinTL.of (d2nA n) j ⊗ SpinTL.of (d2nA n) 1) ⊗ SpinTL.of (d2nA n) 1 :=
      SpinTL.ext (by simp only [SpinTL.tensorObj_len, SpinTL.len_of])
    have he1' : SpinTL.of (d2nA n) (j + 1) = SpinTL.of (d2nA n) 1 ⊗ SpinTL.of (d2nA n) j :=
      SpinTL.ext (by simp only [SpinTL.tensorObj_len, SpinTL.len_of]; omega)
    have he2' : SpinTL.of (d2nA n) j ⊗ SpinTL.of (d2nA n) 1 = SpinTL.of (d2nA n) (j + 1) :=
      SpinTL.ext (by simp only [SpinTL.tensorObj_len, SpinTL.len_of])
    have hstep1 : jwD2n n (j + 1 + 1) ≫ eqToHom he1 ≫
        ((β_ (SpinTL.of (d2nA n) 1) (SpinTL.of (d2nA n) j)).hom ▷ SpinTL.of (d2nA n) 1) =
        (d2nA n : ℂ) ^ j • (jwD2n n (j + 1 + 1) ≫ eqToHom he2) := by
      conv_lhs => rw [habs]
      simp only [Category.assoc, eqToHom_trans_assoc]
      have hwr : (jwD2n n (j + 1) ▷ SpinTL.of (d2nA n) 1) ≫
          eqToHom (SpinTL.ext (by simp only [SpinTL.tensorObj_len, SpinTL.len_of]; omega)) ≫
          ((β_ (SpinTL.of (d2nA n) 1) (SpinTL.of (d2nA n) j)).hom ▷ SpinTL.of (d2nA n) 1) =
          ((jwD2n n (j + 1) ≫ eqToHom he1' ≫
            (β_ (SpinTL.of (d2nA n) 1) (SpinTL.of (d2nA n) j)).hom ≫ eqToHom he2') ▷
              SpinTL.of (d2nA n) 1) ≫
          eqToHom (SpinTL.ext (by simp only [SpinTL.tensorObj_len, SpinTL.len_of])) := by
        simp only [MonoidalCategory.comp_whiskerRight, MonoidalCategory.eqToHom_whiskerRight,
          Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
      rw [hwr, ih, MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul,
        Linear.comp_smul]
      congr 1
      calc jwD2n n (j + 1 + 1) ≫ eqToHom (spinTL_of_add n (j + 1) 1).symm ≫
              (jwD2n n (j + 1) ▷ SpinTL.of (d2nA n) 1) ≫ eqToHom _
          = (jwD2n n (j + 1 + 1) ≫ eqToHom (spinTL_of_add n (j + 1) 1).symm ≫
              (jwD2n n (j + 1) ▷ SpinTL.of (d2nA n) 1) ≫
              eqToHom (spinTL_of_add n (j + 1) 1)) ≫ eqToHom he2 := by
            simp only [Category.assoc, eqToHom_trans]
        _ = jwD2n n (j + 1 + 1) ≫ eqToHom he2 := by
            rw [← habs]
    rw [← Category.assoc (eqToHom he1), ← Category.assoc (jwD2n n (j + 1 + 1)), hstep1,
      Linear.smul_comp, Category.assoc, eqToHom_trans_assoc,
      tlqb_jwD2n_whisker_braid_one_one j hj, smul_smul, pow_succ]

private lemma tlqb_qUnder_one_slide_qP (n : ℕ) :
    (tlQuotPA n).comp
        ((tlQuotPA n).atPos 0 (qUnder n 1) 1
          (by omega : 0 + ((4 * n - 4) + 1) + 1 = ((4 * n - 4) + 1) + 1)
          (by omega : 0 + (1 + (4 * n - 4)) + 1 = 1 + (4 * n - 4) + 1))
        ((tlQuotPA n).atPos 1 (qP n) 1
          (by omega : 1 + (4 * n - 4) + 1 = 1 + (4 * n - 4) + 1)
          (by omega : 1 + (4 * n - 4) + 1 = 1 + (4 * n - 4) + 1)) =
      (tlQuotPA n).comp
        ((tlQuotPA n).atPos 0 (qP n) 2
          (by omega : 0 + (4 * n - 4) + 2 = ((4 * n - 4) + 1) + 1)
          (by omega : 0 + (4 * n - 4) + 2 = ((4 * n - 4) + 1) + 1))
        ((tlQuotPA n).atPos 0 (qUnder n 1) 1
          (by omega : 0 + ((4 * n - 4) + 1) + 1 = ((4 * n - 4) + 1) + 1)
          (by omega : 0 + (1 + (4 * n - 4)) + 1 = 1 + (4 * n - 4) + 1)) := by
  let T := tlQuotPA n
  set k := 4 * n - 4
  have hnat : T.comp (T.atPos 0 (qP n) 1 (by omega : 0 + k + 1 = k + 1)
        (by omega : 0 + k + 1 = k + 1)) (qUnder n 1) =
      T.comp (qUnder n 1) (T.atPos 1 (qP n) 0 (by omega : 1 + k + 0 = 1 + k)
        (by omega : 1 + k + 0 = 1 + k)) := by
    rw [T.atPos_zero_left, tlqb_atPos_zero_right, tlQuotPA_castHom_map, tlQuotPA_castHom_map,
      qP_def, qUnder_def, jwQuot_def]
    -- `T.comp` is `≫`; each `atPos` is a `qTensor` with `𝟙` between casts
    change ((toD2nQuot n).map _ ≫ qTensor _ (𝟙 (qObj n 1)) ≫ (toD2nQuot n).map _) ≫
        (toD2nQuot n).map _ =
      (toD2nQuot n).map _ ≫ ((toD2nQuot n).map _ ≫ qTensor (𝟙 (qObj n 1)) _ ≫
        (toD2nQuot n).map _)
    rw [show 𝟙 (qObj n 1) = (toD2nQuot n).map (𝟙 (SpinTL.of (d2nA n) 1)) from -- unfold id
        (CategoryTheory.Functor.map_id _ _).symm,
      ← toD2nQuot_map_sTensor, ← toD2nQuot_map_sTensor]
    simp only [← Functor.map_comp]
    apply congrArg (toD2nQuot n).map
    rw [sTensor_def, sTensor_def]
    have hn1 := BraidedCategory.braiding_inv_naturality_left (jwD2n n k) (SpinTL.of (d2nA n) 1)
    simp only [MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_id,
      Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Category.comp_id]
    rw [← Category.assoc (jwD2n n k ▷ SpinTL.of (d2nA n) 1), hn1, Category.assoc]
  have h := congrArg (fun u ↦ T.atPos 0 u 1 (by omega : 0 + (k + 1) + 1 = (k + 1) + 1)
    (by omega : 0 + (1 + k) + 1 = 1 + k + 1)) hnat
  rw [← T.atPos_comp 0 (T.atPos 0 (qP n) 1 _ _) (qUnder n 1) 1
      (by omega) (by omega : 0 + (k + 1) + 1 = (k + 1) + 1) (by omega),
    ← T.atPos_comp 0 (qUnder n 1) (T.atPos 1 (qP n) 0 _ _) 1
      (by omega) (by omega : 0 + (1 + k) + 1 = 1 + k + 1) (by omega),
    T.atPos_atPos, T.atPos_atPos,
    T.atPos_congr_lr (by omega : 0 + 0 = 0) (by omega : 1 + 1 = 2),
    T.atPos_congr_lr (by omega : 0 + 1 = 1) (by omega : 0 + 1 = 1)] at h
  exact h.symm

private lemma tlqb_qUnder_one_split {n : ℕ} (hn : 2 ≤ n) :
    qUnder n 1 =
      (tlQuotPA n).comp
        ((tlQuotPA n).atPos 1 (tlqb_bInv n (4 * n - 5)) 0 (by omega)
          (by omega : 1 + (1 + (4 * n - 5)) + 0 = 1 + (4 * n - 4)))
        ((tlQuotPA n).atPos 0 (tlqb_bInv n 1) (4 * n - 5) (by omega) (by omega)) := by
  let T := tlQuotPA n
  set k := 4 * n - 4
  rw [tlqb_atPos_zero_right, T.atPos_zero_left, tlQuotPA_castHom_map, tlQuotPA_castHom_map,
    qUnder_def]
  unfold tlqb_bInv
  -- `T.comp` is `≫`; each `atPos` is a `qTensor` with `𝟙` between casts
  change (toD2nQuot n).map _ =
    ((toD2nQuot n).map _ ≫ qTensor (𝟙 (qObj n 1)) ((toD2nQuot n).map _) ≫
      (toD2nQuot n).map _) ≫
      ((toD2nQuot n).map _ ≫ qTensor ((toD2nQuot n).map _) (𝟙 (qObj n (4 * n - 5))) ≫
        (toD2nQuot n).map _)
  rw [show 𝟙 (qObj n 1) = (toD2nQuot n).map (𝟙 (SpinTL.of (d2nA n) 1)) from -- unfold id
      (CategoryTheory.Functor.map_id _ _).symm,
    show 𝟙 (qObj n (4 * n - 5)) = (toD2nQuot n).map (𝟙 (SpinTL.of (d2nA n) (4 * n - 5))) from
      (CategoryTheory.Functor.map_id _ _).symm, -- unfold id
    ← toD2nQuot_map_sTensor, ← toD2nQuot_map_sTensor]
  simp only [← Functor.map_comp]
  apply congrArg (toD2nQuot n).map
  rw [sTensor_def, sTensor_def]
  have h145 : SpinTL.of (d2nA n) k =
      SpinTL.of (d2nA n) 1 ⊗ SpinTL.of (d2nA n) (4 * n - 5) :=
    SpinTL.ext (by simp only [SpinTL.tensorObj_len, SpinTL.len_of]; omega)
  have htrans : ∀ {X Y : D2nSpinTL n} (hXY : X = Y),
      (β_ (SpinTL.of (d2nA n) 1) X).inv =
        eqToHom (congrArg (· ⊗ SpinTL.of (d2nA n) 1) hXY) ≫
          (β_ (SpinTL.of (d2nA n) 1) Y).inv ≫
          eqToHom (congrArg (SpinTL.of (d2nA n) 1 ⊗ ·) hXY.symm) := by
    rintro X _ rfl; simp
  rw [htrans h145, tlqb_braiding_inv_hexagon_forward]
  simp only [associator_hom_eq_spin, associator_inv_eq_spin,
    MonoidalCategory.tensorHom_id, MonoidalCategory.id_tensorHom,
    MonoidalCategory.comp_whiskerRight, MonoidalCategory.whiskerLeft_comp,
    MonoidalCategory.eqToHom_whiskerRight, MonoidalCategory.whiskerLeft_eqToHom,
    Category.assoc, eqToHom_trans_assoc, eqToHom_trans]

private lemma tlqb_heA {n : ℕ} (hn : 2 ≤ n) :
    SpinTL.of (d2nA n) (4 * n - 4) =
      SpinTL.of (d2nA n) 1 ⊗ SpinTL.of (d2nA n) (4 * n - 5) :=
  SpinTL.ext (by simp only [SpinTL.tensorObj_len, SpinTL.len_of]; omega)

private lemma tlqb_heB {n : ℕ} (hn : 2 ≤ n) :
    SpinTL.of (d2nA n) (4 * n - 5) ⊗ SpinTL.of (d2nA n) 1 =
      SpinTL.of (d2nA n) (4 * n - 4) :=
  SpinTL.ext (by simp only [SpinTL.tensorObj_len, SpinTL.len_of]; omega)

private lemma tlqb_qUnder_one_bend {n : ℕ} (hn : 2 ≤ n) :
    (tlQuotPA n).comp
        ((tlQuotPA n).atPos (4 * n - 4) (tlQuotPA n).cup 0
          (by omega : (4 * n - 4) + 0 + 0 = 4 * n - 4)
          (by omega : (4 * n - 4) + 2 + 0 = ((4 * n - 4) + 1) + 1))
        ((tlQuotPA n).comp
          ((tlQuotPA n).atPos 1 (tlqb_bInv n (4 * n - 5)) 1
            (by omega : 1 + ((4 * n - 5) + 1) + 1 = ((4 * n - 4) + 1) + 1)
            (by omega : 1 + (1 + (4 * n - 5)) + 1 = 2 + (4 * n - 4)))
          ((tlQuotPA n).atPos 0 (tlQuotPA n).cap (4 * n - 4)
            (by omega : 0 + 2 + (4 * n - 4) = 2 + (4 * n - 4))
            (by omega : 0 + 0 + (4 * n - 4) = 4 * n - 4))) =
      (toD2nQuot n).map
        (eqToHom (tlqb_heA hn) ≫
          (β_ (SpinTL.of (d2nA n) 1) (SpinTL.of (d2nA n) (4 * n - 5))).hom ≫
          eqToHom (tlqb_heB hn)) := by
  let T := tlQuotPA n
  set k := 4 * n - 4
  have hc := congrArg (T.castHom (by omega : 1 + (4 * n - 5) = k)
    (by omega : (4 * n - 5) + 1 = k)) (bend_braid_inv_one_eq_hom n (4 * n - 5))
  rw [← T.castHom_comp (hb := (by omega : 1 + (((4 * n - 5) + 1) + 1) = (k + 1) + 1)),
    ← T.castHom_comp (hb := (by omega : 2 + ((4 * n - 5) + 1) = 2 + k)),
    T.castHom_atPos, T.castHom_atPos, T.castHom_atPos,
    T.atPos_congr_lr (by omega : 1 + (4 * n - 5) = k) rfl,
    T.atPos_congr_lr rfl (by omega : (4 * n - 5) + 1 = k)] at hc
  exact hc.trans ((tlQuotPA_castHom_map (by omega : 1 + (4 * n - 5) = k)
    (by omega : (4 * n - 5) + 1 = k) _).trans (by
    unfold tlqb_bHom
    rw [← Functor.map_comp, ← Functor.map_comp]
    apply congrArg (toD2nQuot n).map
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]))

private lemma tlqb_qP_comp_braid_hom {n : ℕ} (hn : 2 ≤ n) :
    (tlQuotPA n).comp (qP n)
      ((toD2nQuot n).map
        (eqToHom (tlqb_heA hn) ≫
          (β_ (SpinTL.of (d2nA n) 1) (SpinTL.of (d2nA n) (4 * n - 5))).hom ≫
          eqToHom (tlqb_heB hn))) =
      (d2nA n : ℂ) ^ (4 * n - 5) • qP n := by
  set k := 4 * n - 4
  rw [qP_def, jwQuot_def]
  -- `T.comp` is `≫` of `toD2nQuot` images
  change (toD2nQuot n).map (jwD2n n k) ≫ (toD2nQuot n).map _ =
    (d2nA n : ℂ) ^ (4 * n - 5) • (toD2nQuot n).map (jwD2n n k)
  rw [← Functor.map_comp, ← Functor.map_smul]
  apply congrArg (toD2nQuot n).map
  have h44 : (4 * n - 5) + 1 = k := by omega
  have hbr := jwD2n_comp_braid_one_left (n := n) (4 * n - 5) (by omega)
  have hcast : ∀ {a b : ℕ} (hab : a = b)
      (h1 : SpinTL.of (d2nA n) a = SpinTL.of (d2nA n) 1 ⊗ SpinTL.of (d2nA n) (4 * n - 5))
      (h2 : SpinTL.of (d2nA n) (4 * n - 5) ⊗ SpinTL.of (d2nA n) 1 = SpinTL.of (d2nA n) a)
      (h1' : SpinTL.of (d2nA n) b = SpinTL.of (d2nA n) 1 ⊗ SpinTL.of (d2nA n) (4 * n - 5))
      (h2' : SpinTL.of (d2nA n) (4 * n - 5) ⊗ SpinTL.of (d2nA n) 1 = SpinTL.of (d2nA n) b),
      (jwD2n n a ≫ eqToHom h1 ≫
        (β_ (SpinTL.of (d2nA n) 1) (SpinTL.of (d2nA n) (4 * n - 5))).hom ≫ eqToHom h2 =
        (d2nA n : ℂ) ^ (4 * n - 5) • jwD2n n a) →
      (jwD2n n b ≫ eqToHom h1' ≫
        (β_ (SpinTL.of (d2nA n) 1) (SpinTL.of (d2nA n) (4 * n - 5))).hom ≫ eqToHom h2' =
        (d2nA n : ℂ) ^ (4 * n - 5) • jwD2n n b) := by
    rintro a _ rfl _ _ _ _ h; exact h
  exact hcast h44 _ _ (tlqb_heA hn) (tlqb_heB hn) hbr

/-- **Lemma 2.5 (`lem:f-twist`)** in `tlQuotPA n`: one-click rotation of `qP n` via `qUnder n 1`
multiplies `qP n` by `+i`. -/
lemma qUnder_one_rot_twist {n : ℕ} (hn : 2 ≤ n) :
    (tlQuotPA n).comp
        ((tlQuotPA n).atPos (4 * n - 4) (tlQuotPA n).cup 0 (by omega)
          (by omega : (4 * n - 4) + 2 + 0 = ((4 * n - 4) + 1) + 1))
        ((tlQuotPA n).comp
          ((tlQuotPA n).atPos 0 (qUnder n 1) 1 (by omega)
            (by omega : 0 + (1 + (4 * n - 4)) + 1 = 1 + (4 * n - 4) + 1))
          ((tlQuotPA n).comp
            ((tlQuotPA n).atPos 1 (qP n) 1 (by omega)
              (by omega : 1 + (4 * n - 4) + 1 = 2 + (4 * n - 4)))
            ((tlQuotPA n).atPos 0 (tlQuotPA n).cap (4 * n - 4) (by omega) (by omega)))) =
      Complex.I • qP n := by
  let T := tlQuotPA n
  set k := 4 * n - 4
  have hcup_p : T.comp (T.atPos k T.cup 0 (by omega) (by omega : k + 2 + 0 = (k + 1) + 1))
      (T.atPos 0 (qP n) 2 (by omega) (by omega : 0 + k + 2 = (k + 1) + 1)) =
      T.comp (qP n) (T.atPos k T.cup 0 (by omega) (by omega : k + 2 + 0 = (k + 1) + 1)) := by
    have hc := T.atPos_comm 0 (qP n) 0 T.cup 0
      (by omega : 0 + k + (0 + 0 + 0) = k) (by omega : 0 + k + (0 + 0 + 0) = k)
      (by omega : 0 + k + 0 + 2 + 0 = (k + 1) + 1) (by omega : 0 + k + 0 + 2 + 0 = (k + 1) + 1)
    rw [T.atPos_congr_lr rfl (by omega : 0 + 0 + 0 = 0),
      T.atPos_congr_lr (by omega : 0 + k + 0 = k) rfl,
      T.atPos_congr_lr rfl (by omega : 0 + 2 + 0 = 2), T.atPos_zero_zero] at hc
    exact hc.symm
  have hkink : T.comp
      (T.atPos 0 (tlqb_bInv n 1) k (by omega : 0 + (1 + 1) + k = 2 + k)
        (by omega : 0 + (1 + 1) + k = 2 + k))
      (T.atPos 0 T.cap k (by omega) (by omega : 0 + 0 + k = k)) =
      (-((d2nA n : ℂ) ^ 3)) • T.atPos 0 T.cap k (by omega) (by omega : 0 + 0 + k = k) := by
    rw [T.atPos_comp]
    have hkc : T.comp (tlqb_bInv n 1) T.cap = (-((d2nA n : ℂ) ^ 3)) • T.cap := by
      unfold tlqb_bInv
      -- `T.comp` is `≫` and `T.cap` is `toD2nQuot.map (SpinTL.cap _)`
      change (toD2nQuot n).map _ ≫ (toD2nQuot n).map (SpinTL.cap (d2nA n)) =
        (-((d2nA n : ℂ) ^ 3)) • (toD2nQuot n).map (SpinTL.cap (d2nA n))
      rw [← Functor.map_comp, Category.assoc, Category.assoc, tlqb_braid_inv_one_one_comp_cap,
        Linear.comp_smul, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Functor.map_smul]
    rw [hkc, T.atPos_smul]
  rw [← T.comp_assoc (T.atPos 0 (qUnder n 1) 1 _ _),
    -- `atPos` landing in `2 + k` as a `castHom` of the one in `1 + k + 1`
    show T.atPos 1 (qP n) 1 (by omega) (by omega : 1 + k + 1 = 2 + k) =
      T.castHom rfl (by omega : 1 + k + 1 = 2 + k)
        (T.atPos 1 (qP n) 1 (by omega) (by omega : 1 + k + 1 = 1 + k + 1)) from by
      rw [T.castHom_atPos],
    T.castHom_comp_right (by omega : 1 + k + 1 = 2 + k),
    tlqb_qUnder_one_slide_qP n, ← T.castHom_comp_right (by omega : 1 + k + 1 = 2 + k),
    T.castHom_atPos, T.comp_assoc (T.atPos 0 (qP n) 2 _ _),
    ← T.comp_assoc (T.atPos k T.cup 0 _ _), hcup_p, T.comp_assoc (qP n),
    tlqb_qUnder_one_split hn,
    ← T.atPos_comp 0 _ _ 1 (by omega) (by omega : 0 + (1 + k) + 1 = 2 + k) (by omega),
    T.atPos_atPos, T.atPos_atPos,
    T.atPos_congr_lr (by omega : 0 + 1 = 1) (by omega : 0 + 1 = 1),
    T.atPos_congr_lr (by omega : 0 + 0 = 0) (by omega : (4 * n - 5) + 1 = k),
    T.comp_assoc (T.atPos 1 (tlqb_bInv n (4 * n - 5)) 1
      (by omega : 1 + ((4 * n - 5) + 1) + 1 = (k + 1) + 1)
      (by omega : 1 + (1 + (4 * n - 5)) + 1 = 2 + k)),
    hkink, T.comp_smul_right, T.comp_smul_right, T.comp_smul_right,
    tlqb_qUnder_one_bend hn, tlqb_qP_comp_braid_hom hn, smul_smul, d2nA_twist_over hn]

end Papers.arxiv_0808_0764

end
