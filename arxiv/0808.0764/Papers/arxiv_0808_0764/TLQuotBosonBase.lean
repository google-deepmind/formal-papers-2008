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

public import Papers.arxiv_0808_0764.TLQuotPA

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-!
# Boson Cup/Cap and Braiding Base Calculus on `tlQuotPA n`

This module establishes the base boson cup/cap and braiding (`qUnder`) calculus for the top
Jones-Wenzl projection `qP n = f^{(4n-4)}` inside `tlQuotPA n`, used to build the consistency
evaluation model in Section 3.3 (`sec:consistency`) of Morrison, Peters, and Snyder,
*Skein theory for the $D_{2n}$ planar algebras* (`arXiv:0808.0764v4`).

## Main definitions

* `Papers.arxiv_0808_0764.qP`: the top Jones-Wenzl projection `f^{(4n-4)}` inside `tlQuotPA n`.
* `Papers.arxiv_0808_0764.qBosonCup`, `Papers.arxiv_0808_0764.qBosonCap`: boson cup and cap
  diagrams between `0` and `(4n - 4) + (4n - 4)` strands.
* `Papers.arxiv_0808_0764.qUnder`: passing `4n - 4` strands under `m` strands via
  `(β_{m, 4n-4}).inv` in `D2nTLQuot n`.

## Main results

* `qBosonCup_comp_qBosonCap`, `qBosonCap_comp_qBosonCup` (Lemma 2.4), `qBoson_zig_left`,
  `qBoson_zig_right`, `qBoson_reassoc`: boson cup/cap calculus.
* `qUnder_zero`, `qUnder_add`, `qUnder_natural`, `qUnder_p_comp_p` (Lemma 2.6),
  `qBosonCup_pass_under`, `qBosonCap_pass_under`: boson braiding calculus.
-/

public section

namespace Papers.arxiv_0808_0764

open CategoryTheory Category MonoidalCategory BraidedCategory
open TauCeti TauCeti.TemperleyLieb CategoryTheory.SpinTL
open scoped Matrix

/-! ### Shared helpers for `TLQuotBosonBase` and `TLQuotBoson` -/

lemma tlqb_atPos_zero_right (P : UnshadedPlanarAlgebra) (l : ℕ) {a b m₁ m₂ : ℕ}
    (f : P.Hom a b) (h₁ : l + a + 0 = m₁) (h₂ : l + b + 0 = m₂) :
    P.atPos l f 0 h₁ h₂ =
      P.castHom (by omega : l + a = m₁) (by omega : l + b = m₂) (P.tensor (P.id l) f) := by
  rw [P.atPos_def, P.tensor_id_right]

lemma tlqb_iso_inv_eq {C : Type*} [Category C] {X Y : C} (e : X ≅ Y) {g : Y ⟶ X}
    (h : e.hom ≫ g = 𝟙 X) : e.inv = g := by
  rw [← Category.comp_id e.inv, ← h, ← Category.assoc, e.inv_hom_id, Category.id_comp]

lemma tlqb_braiding_one_one_hom_d2n (n : ℕ) :
    (β_ (SpinTL.of (d2nA n) 1) (SpinTL.of (d2nA n) 1)).hom =
      (d2nA n : ℂ) • 𝟙 (SpinTL.of (d2nA n) 1 ⊗ SpinTL.of (d2nA n) 1) +
      (((d2nA n)⁻¹ : ℂˣ) : ℂ) • (eqToHom (spinTL_of_add n 1 1) ≫ SpinTL.gen2 (d2nA n) ≫
        eqToHom (spinTL_of_add n 1 1).symm) := by
  rw [SpinTL.braiding_one_one, SpinTL.braid11_def]
  simp only [Preadditive.comp_add, Preadditive.add_comp, Linear.comp_smul, Linear.smul_comp,
    Category.id_comp, eqToHom_trans, eqToHom_refl]

lemma tlqb_braiding_one_one_inv_d2n (n : ℕ) :
    (β_ (SpinTL.of (d2nA n) 1) (SpinTL.of (d2nA n) 1)).inv =
      (((d2nA n)⁻¹ : ℂˣ) : ℂ) • 𝟙 (SpinTL.of (d2nA n) 1 ⊗ SpinTL.of (d2nA n) 1) +
      (d2nA n : ℂ) • (eqToHom (spinTL_of_add n 1 1) ≫ SpinTL.gen2 (d2nA n) ≫
        eqToHom (spinTL_of_add n 1 1).symm) := by
  apply tlqb_iso_inv_eq
  rw [tlqb_braiding_one_one_hom_d2n]
  simp only [Preadditive.comp_add, Preadditive.add_comp, Linear.comp_smul, Linear.smul_comp,
    Category.id_comp, Category.comp_id, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
    smul_add, smul_smul]
  have hA : (d2nA n : ℂ) ≠ 0 := Units.ne_zero _
  have hmul : (d2nA n : ℂ) * (((d2nA n)⁻¹ : ℂˣ) : ℂ) = 1 := by
    rw [Units.val_inv_eq_inv_val]; exact mul_inv_cancel₀ hA
  have hmul' : (((d2nA n)⁻¹ : ℂˣ) : ℂ) * (d2nA n : ℂ) = 1 := by
    rw [Units.val_inv_eq_inv_val]; exact inv_mul_cancel₀ hA
  have hcoef : (((d2nA n)⁻¹ : ℂˣ) : ℂ) * (((d2nA n)⁻¹ : ℂˣ) : ℂ) +
      (d2nA n : ℂ) * (d2nA n : ℂ) +
      (d2nA n : ℂ) * (((d2nA n)⁻¹ : ℂˣ) : ℂ) * SpinTL.delta (d2nA n) = 0 := by
    rw [SpinTL.delta_eq_neg_A_sq, hmul]; ring
  rw [hmul', one_smul]
  set G : SpinTL.of (d2nA n) 1 ⊗ SpinTL.of (d2nA n) 1 ⟶
      SpinTL.of (d2nA n) 1 ⊗ SpinTL.of (d2nA n) 1 :=
    eqToHom (spinTL_of_add n 1 1) ≫ SpinTL.gen2 (d2nA n) ≫ eqToHom (spinTL_of_add n 1 1).symm
  have hG2 : eqToHom (spinTL_of_add n 1 1) ≫ SpinTL.gen2 (d2nA n) ≫ SpinTL.gen2 (d2nA n) ≫
      eqToHom (spinTL_of_add n 1 1).symm = SpinTL.delta (d2nA n) • G := by
    rw [← Category.assoc (SpinTL.gen2 (d2nA n)), SpinTL.gen2_comp_gen2, Linear.smul_comp,
      Linear.comp_smul]
  rw [hG2, smul_smul]
  calc 𝟙 _ + ((((d2nA n)⁻¹ : ℂˣ) : ℂ) * (((d2nA n)⁻¹ : ℂˣ) : ℂ)) • G +
        (((d2nA n : ℂ) * (d2nA n : ℂ)) • G +
          ((d2nA n : ℂ) * (((d2nA n)⁻¹ : ℂˣ) : ℂ) * SpinTL.delta (d2nA n)) • G)
      = 𝟙 _ + ((((d2nA n)⁻¹ : ℂˣ) : ℂ) * (((d2nA n)⁻¹ : ℂˣ) : ℂ) +
          (d2nA n : ℂ) * (d2nA n : ℂ) +
          (d2nA n : ℂ) * (((d2nA n)⁻¹ : ℂˣ) : ℂ) * SpinTL.delta (d2nA n)) • G := by
        module
    _ = 𝟙 _ := by rw [hcoef, zero_smul, add_zero]

lemma tlqb_braiding_hom_hexagon_forward {n : ℕ} (X Y Z : D2nSpinTL n) :
    (β_ X (Y ⊗ Z)).hom =
      (α_ X Y Z).inv ≫ ((β_ X Y).hom ▷ Z) ≫ (α_ Y X Z).hom ≫
        (Y ◁ (β_ X Z).hom) ≫ (α_ Y Z X).inv := by
  have h := congrArg (fun u ↦ (α_ X Y Z).inv ≫ u ≫ (α_ Y Z X).inv)
    (BraidedCategory.hexagon_forward X Y Z)
  simpa only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id, Category.comp_id] using h

lemma tlqb_braiding_inv_hexagon_forward {n : ℕ} (X Y Z : D2nSpinTL n) :
    (β_ X (Y ⊗ Z)).inv =
      (α_ Y Z X).hom ≫ (Y ◁ (β_ X Z).inv) ≫ (α_ Y X Z).inv ≫
        ((β_ X Y).inv ▷ Z) ≫ (α_ X Y Z).hom := by
  apply tlqb_iso_inv_eq
  rw [tlqb_braiding_hom_hexagon_forward]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, Iso.hom_inv_id, MonoidalCategory.whiskerLeft_id,
    Category.id_comp, ← MonoidalCategory.comp_whiskerRight_assoc, MonoidalCategory.id_whiskerRight,
    Iso.inv_hom_id]

private lemma tlqb_braiding_inv_hexagon_reverse {n : ℕ} (X Y Z : D2nSpinTL n) :
    (β_ (X ⊗ Y) Z).inv =
      (α_ Z X Y).inv ≫ ((β_ X Z).inv ▷ Y) ≫ (α_ X Z Y).hom ≫
        (X ◁ (β_ Y Z).inv) ≫ (α_ X Y Z).inv := by
  have hhex' : (β_ (X ⊗ Y) Z).hom =
      (α_ X Y Z).hom ≫ (X ◁ (β_ Y Z).hom) ≫ (α_ X Z Y).inv ≫
        ((β_ X Z).hom ▷ Y) ≫ (α_ Z X Y).hom := by
    have h := congrArg (fun u ↦ (α_ X Y Z).hom ≫ u ≫ (α_ Z X Y).hom)
      (BraidedCategory.hexagon_reverse X Y Z)
    simpa only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id, Category.comp_id] using h
  apply tlqb_iso_inv_eq
  rw [hhex']
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc,
    ← MonoidalCategory.comp_whiskerRight_assoc, Iso.hom_inv_id, MonoidalCategory.id_whiskerRight,
    Category.id_comp, ← MonoidalCategory.whiskerLeft_comp_assoc, MonoidalCategory.whiskerLeft_id,
    Iso.hom_inv_id]

/-! ### Boson crossing `qUnder` and boson cup/cap inside `tlQuotPA n` -/

/-- Passing `4n - 4` strands UNDER `m` strands in `tlQuotPA n`, transported from
`(β_{of m, of (4n - 4)}).inv` in `D2nSpinTL n`. -/
noncomputable def qUnder (n m : ℕ) : (tlQuotPA n).Hom ((4 * n - 4) + m) (m + (4 * n - 4)) :=
  (toD2nQuot n).map (eqToHom (spinTL_of_add n (4 * n - 4) m).symm ≫
    (β_ (SpinTL.of (d2nA n) m) (SpinTL.of (d2nA n) (4 * n - 4))).inv ≫
    eqToHom (spinTL_of_add n m (4 * n - 4)))
lemma qUnder_def (n m : ℕ) : qUnder n m = (toD2nQuot n).map
    (eqToHom (spinTL_of_add n (4 * n - 4) m).symm ≫
      (β_ (SpinTL.of (d2nA n) m) (SpinTL.of (d2nA n) (4 * n - 4))).inv ≫
      eqToHom (spinTL_of_add n m (4 * n - 4))) := by rfl

/-- The top Jones-Wenzl projection `f^{(4n-4)}` inside `tlQuotPA n`. -/
noncomputable def qP (n : ℕ) : (tlQuotPA n).Hom (4 * n - 4) (4 * n - 4) := jwQuot n (4 * n - 4)
lemma qP_def (n : ℕ) : qP n = jwQuot n (4 * n - 4) := by rfl

/-- Boson cup `0 → (4n - 4) + (4n - 4)` inside `tlQuotPA n`. -/
noncomputable def qBosonCup (n : ℕ) : (tlQuotPA n).Hom 0 ((4 * n - 4) + (4 * n - 4)) :=
  (tlQuotPA n).comp ((tlQuotPA n).nestedCup (4 * n - 4)) ((tlQuotPA n).tensor (qP n) (qP n))
lemma qBosonCup_def (n : ℕ) : qBosonCup n =
    (tlQuotPA n).comp ((tlQuotPA n).nestedCup (4 * n - 4)) ((tlQuotPA n).tensor (qP n) (qP n)) := by
  rfl

/-- Boson cap `(4n - 4) + (4n - 4) → 0` inside `tlQuotPA n`. -/
noncomputable def qBosonCap (n : ℕ) : (tlQuotPA n).Hom ((4 * n - 4) + (4 * n - 4)) 0 :=
  (tlQuotPA n).comp ((tlQuotPA n).tensor (qP n) (qP n)) ((tlQuotPA n).nestedCap (4 * n - 4))
lemma qBosonCap_def (n : ℕ) : qBosonCap n =
    (tlQuotPA n).comp ((tlQuotPA n).tensor (qP n) (qP n)) ((tlQuotPA n).nestedCap (4 * n - 4)) := by
  rfl

lemma qP_idem {n : ℕ} (hn : 2 ≤ n) : (tlQuotPA n).comp (qP n) (qP n) = qP n := by
  unfold qP; rw [jwQuot_def]
  -- `T.comp` is `≫` of `toD2nQuot` images
  change (toD2nQuot n).map (jwD2n n (4 * n - 4)) ≫ (toD2nQuot n).map (jwD2n n (4 * n - 4)) = _
  rw [← Functor.map_comp, jwD2n_idem (by omega)]

lemma qP_rightMate {n : ℕ} (hn : 2 ≤ n) : (tlQuotPA n).rightMate (qP n) = qP n := by
  unfold qP; rw [jwQuot_def, tlQuotPA_rightMate, rightAdjointMate_jwD2n (by omega)]

private lemma qBosonCup_eq (n : ℕ) : qBosonCup n = (toD2nQuot n).map
      (eqToHom (spinTL_of_zero n) ≫ SpinTL.nestedCup (d2nA n) (SpinTL.of (d2nA n) (4 * n - 4)) ≫
        (jwD2n n (4 * n - 4) ⊗ₘ jwD2n n (4 * n - 4)) ≫
        eqToHom (spinTL_of_add n (4 * n - 4) (4 * n - 4))) := by
  unfold qBosonCup qP; rw [tlQuotPA_nestedCup, jwQuot_def]
  -- PA `comp`/`tensor` as `≫` and `qTensor` of `toD2nQuot` images
  change (toD2nQuot n).map _ ≫ qTensor ((toD2nQuot n).map _) ((toD2nQuot n).map _) = _
  rw [← toD2nQuot_map_sTensor, ← Functor.map_comp]; apply congrArg (toD2nQuot n).map
  rw [sNestedCup_def, sTensor_def]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

private lemma qBosonCap_eq (n : ℕ) :
    qBosonCap n = (toD2nQuot n).map
      (eqToHom (spinTL_of_add n (4 * n - 4) (4 * n - 4)).symm ≫
        (jwD2n n (4 * n - 4) ⊗ₘ jwD2n n (4 * n - 4)) ≫
        SpinTL.nestedCap (d2nA n) (SpinTL.of (d2nA n) (4 * n - 4)) ≫
        eqToHom (spinTL_of_zero n).symm) := by
  unfold qBosonCap qP
  rw [tlQuotPA_nestedCap, jwQuot_def]
  -- PA `comp`/`tensor` as `≫` and `qTensor` of `toD2nQuot` images
  change qTensor ((toD2nQuot n).map _) ((toD2nQuot n).map _) ≫ (toD2nQuot n).map _ = _
  rw [← toD2nQuot_map_sTensor, ← Functor.map_comp]
  apply congrArg (toD2nQuot n).map
  rw [sNestedCap_def, sTensor_def]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

lemma qBosonCup_comp_qBosonCap {n : ℕ} (hn : 2 ≤ n) :
    (tlQuotPA n).comp (qBosonCup n) (qBosonCap n) = (tlQuotPA n).id 0 := by
  rw [qBosonCup_eq, qBosonCap_eq]
  -- `T.comp` is `≫` and `T.id 0` is `𝟙 (qObj n 0)`
  change (toD2nQuot n).map _ ≫ (toD2nQuot n).map _ = 𝟙 (qObj n 0)
  rw [← Functor.map_comp]
  have h := bosonCup_comp_bosonCap hn
  rw [bosonCup_def, bosonCap_def, ← Functor.map_comp] at h
  have h' := congrArg (fun u ↦ (toD2nQuot n).map (eqToHom (spinTL_of_zero n)) ≫ u ≫
      (toD2nQuot n).map (eqToHom (spinTL_of_zero n).symm)) h
  simp only [Category.id_comp, ← Functor.map_comp, eqToHom_trans, eqToHom_refl,
    CategoryTheory.Functor.map_id, Category.assoc] at h'
  simpa only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
    tensorHom_comp_tensorHom_assoc, jwD2n_idem (n := n) (j := 4 * n - 4) (by omega)] using h'

/-- **Lemma 2.4 (`lem:2f`)** inside `tlQuotPA n`: `qBosonCap ∘ qBosonCup = qP ⊗ qP`. -/
lemma qBosonCap_comp_qBosonCup {n : ℕ} (hn : 2 ≤ n) :
    (tlQuotPA n).comp (qBosonCap n) (qBosonCup n) = (tlQuotPA n).tensor (qP n) (qP n) := by
  rw [qBosonCap_eq, qBosonCup_eq]
  unfold qP; rw [jwQuot_def]
  -- PA `comp`/`tensor` as `≫` and `qTensor` of `toD2nQuot` images
  change (toD2nQuot n).map _ ≫ (toD2nQuot n).map _ =
    qTensor ((toD2nQuot n).map (jwD2n n (4 * n - 4))) ((toD2nQuot n).map (jwD2n n (4 * n - 4)))
  rw [← toD2nQuot_map_sTensor, ← Functor.map_comp, sTensor_def]
  have h := jwQuot_top_reconnect hn
  rw [bosonCap_def, bosonCup_def, ← Functor.map_comp] at h
  have h' := congrArg (fun u ↦ (toD2nQuot n).map
      (eqToHom (spinTL_of_add n (4 * n - 4) (4 * n - 4)).symm) ≫ u ≫
      (toD2nQuot n).map (eqToHom (spinTL_of_add n (4 * n - 4) (4 * n - 4)))) h
  simp only [← Functor.map_comp, Category.assoc] at h'
  simpa only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp] using h'.symm

lemma qBosonCup_abs_left {n : ℕ} (hn : 2 ≤ n) :
    (tlQuotPA n).comp (qBosonCup n)
      ((tlQuotPA n).atPos 0 (qP n) (4 * n - 4) (by omega) (by omega)) = qBosonCup n := by
  let T := tlQuotPA n
  set k := 4 * n - 4
  unfold qBosonCup
  rw [T.comp_assoc, T.tensor_eq_comp_atPos (qP n) (qP n),
    T.comp_assoc (T.atPos 0 (qP n) k _ _)]
  have hc := T.atPos_comm 0 (qP n) 0 (qP n) 0
    (by omega : 0 + k + (0 + k + 0) = k + k)
    (by omega : 0 + k + (0 + k + 0) = k + k)
    (by omega : 0 + k + 0 + k + 0 = k + k)
    (by omega : 0 + k + 0 + k + 0 = k + k)
  rw [T.atPos_congr_lr rfl (by omega : 0 + k + 0 = k),
    T.atPos_congr_lr (by omega : 0 + k + 0 = k) rfl] at hc
  rw [← hc, ← T.comp_assoc (T.atPos 0 (qP n) k _ _), T.atPos_comp, qP_idem hn]

lemma qBosonCup_abs_right {n : ℕ} (hn : 2 ≤ n) :
    (tlQuotPA n).comp (qBosonCup n)
      ((tlQuotPA n).atPos (4 * n - 4) (qP n) 0 (by omega) (by omega)) = qBosonCup n := by
  let T := tlQuotPA n
  set k := 4 * n - 4
  unfold qBosonCup
  rw [T.comp_assoc, T.tensor_eq_comp_atPos (qP n) (qP n), T.comp_assoc, T.atPos_comp, qP_idem hn]

lemma qBosonCap_abs_left {n : ℕ} (hn : 2 ≤ n) :
    (tlQuotPA n).comp
      ((tlQuotPA n).atPos 0 (qP n) (4 * n - 4) (by omega) (by omega)) (qBosonCap n) =
      qBosonCap n := by
  let T := tlQuotPA n
  set k := 4 * n - 4
  unfold qBosonCap
  rw [← T.comp_assoc, T.tensor_eq_comp_atPos (qP n) (qP n), ← T.comp_assoc, T.atPos_comp,
    qP_idem hn]

lemma qBosonCap_abs_right {n : ℕ} (hn : 2 ≤ n) :
    (tlQuotPA n).comp
      ((tlQuotPA n).atPos (4 * n - 4) (qP n) 0 (by omega) (by omega)) (qBosonCap n) =
      qBosonCap n := by
  let T := tlQuotPA n
  set k := 4 * n - 4
  unfold qBosonCap
  rw [← T.comp_assoc, T.tensor_eq_comp_atPos (qP n) (qP n), ← T.comp_assoc]
  have hc := T.atPos_comm 0 (qP n) 0 (qP n) 0
    (by omega : 0 + k + (0 + k + 0) = k + k)
    (by omega : 0 + k + (0 + k + 0) = k + k)
    (by omega : 0 + k + 0 + k + 0 = k + k)
    (by omega : 0 + k + 0 + k + 0 = k + k)
  rw [T.atPos_congr_lr rfl (by omega : 0 + k + 0 = k),
    T.atPos_congr_lr (by omega : 0 + k + 0 = k) rfl] at hc
  rw [T.comp_assoc (T.atPos k (qP n) 0 _ _), hc,
    ← T.comp_assoc (T.atPos k (qP n) 0 _ _), T.atPos_comp, qP_idem hn, ← hc]

lemma qBoson_zig_left {n : ℕ} (hn : 2 ≤ n) :
    (tlQuotPA n).comp
        ((tlQuotPA n).atPos 0 (qBosonCup n) (4 * n - 4) (by omega)
          (by omega : 0 + ((4 * n - 4) + (4 * n - 4)) + (4 * n - 4) =
            (4 * n - 4) + ((4 * n - 4) + (4 * n - 4))))
        ((tlQuotPA n).atPos (4 * n - 4) (qBosonCap n) 0 (by omega) (by omega)) =
      qP n := by
  let T := tlQuotPA n
  set k := 4 * n - 4
  have hcup_slide : T.comp (T.nestedCup k) (T.atPos 0 (qP n) k (by omega : 0 + k + k = k + k)
        (by omega : 0 + k + k = k + k)) =
      T.comp (T.nestedCup k) (T.atPos k (qP n) 0 (by omega : k + k + 0 = k + k)
        (by omega : k + k + 0 = k + k)) := by
    have h := T.rightMate_slide_cup_left (qP n)
    rwa [qP_rightMate hn] at h
  have hcap_slide : T.comp (T.atPos 0 (qP n) k (by omega : 0 + k + k = k + k)
        (by omega : 0 + k + k = k + k)) (T.nestedCap k) =
      T.comp (T.atPos k (qP n) 0 (by omega : k + k + 0 = k + k)
        (by omega : k + k + 0 = k + k)) (T.nestedCap k) := by
    have h := T.rightMate_slide_cap_right (qP n)
    rw [qP_rightMate hn] at h; exact h.symm
  have hcup_one : qBosonCup n =
      T.comp (T.nestedCup k) (T.atPos 0 (qP n) k (by omega : 0 + k + k = k + k)
        (by omega : 0 + k + k = k + k)) := by
    unfold qBosonCup
    rw [T.tensor_eq_comp_atPos (qP n) (qP n), ← T.comp_assoc, hcup_slide, T.comp_assoc,
      T.atPos_comp, qP_idem hn, ← hcup_slide]
  have hcap_one : qBosonCap n =
      T.comp (T.atPos k (qP n) 0 (by omega : k + k + 0 = k + k)
        (by omega : k + k + 0 = k + k)) (T.nestedCap k) := by
    unfold qBosonCap
    rw [T.tensor_eq_comp_atPos (qP n) (qP n), T.comp_assoc, ← hcap_slide, ← T.comp_assoc,
      T.atPos_comp, qP_idem hn, hcap_slide]
  rw [hcup_one, hcap_one,
    ← T.atPos_comp 0 (T.nestedCup k) (T.atPos 0 (qP n) k _ _) k
      (by omega) (by omega : 0 + (k + k) + k = k + (k + k)) (by omega),
    ← T.atPos_comp k (T.atPos k (qP n) 0 _ _) (T.nestedCap k) 0
      (by omega) (by omega : k + (k + k) + 0 = k + (k + k)) (by omega),
    T.atPos_atPos, T.atPos_atPos,
    T.atPos_congr_lr (by omega : 0 + 0 = 0) (by omega : k + k = k + k),
    T.atPos_congr_lr (by omega : k + k = k + k) (by omega : 0 + 0 = 0)]
  have hcomm1 := T.atPos_comm 0 (qP n) 0 (T.nestedCap k) 0
    (by omega : 0 + k + (0 + (k + k) + 0) = k + (k + k))
    (by omega : 0 + k + (0 + (k + k) + 0) = k + (k + k))
    (by omega : 0 + k + 0 + 0 + 0 = k)
    (by omega : 0 + k + 0 + 0 + 0 = k)
  rw [T.atPos_congr_lr rfl (by omega : 0 + (k + k) + 0 = k + k),
    T.atPos_congr_lr (by omega : 0 + k + 0 = k) rfl,
    T.atPos_congr_lr rfl (by omega : 0 + 0 + 0 = 0), T.atPos_zero_zero] at hcomm1
  have hcomm2 := T.atPos_comm 0 (T.nestedCup k) 0 (qP n) 0
    (by omega : 0 + 0 + (0 + k + 0) = k)
    (by omega : 0 + (k + k) + (0 + k + 0) = k + (k + k))
    (by omega : 0 + 0 + 0 + k + 0 = k)
    (by omega : 0 + (k + k) + 0 + k + 0 = k + (k + k))
  rw [T.atPos_congr_lr rfl (by omega : 0 + k + 0 = k),
    T.atPos_congr_lr (by omega : 0 + (k + k) + 0 = k + k) rfl,
    T.atPos_congr_lr (by omega : 0 + 0 + 0 = 0) rfl, T.atPos_zero_zero] at hcomm2
  have hcomm3 := T.atPos_comm 0 (qP n) k (qP n) 0
    (by omega : 0 + k + (k + k + 0) = k + (k + k))
    (by omega : 0 + k + (k + k + 0) = k + (k + k))
    (by omega : 0 + k + k + k + 0 = k + (k + k))
    (by omega : 0 + k + k + k + 0 = k + (k + k))
  rw [T.atPos_congr_lr rfl (by omega : k + k + 0 = k + k),
    T.atPos_congr_lr (by omega : 0 + k + k = k + k) rfl] at hcomm3
  rw [T.comp_assoc, ← T.comp_assoc (T.atPos 0 (qP n) (k + k) _ _), hcomm3,
    ← T.comp_assoc (T.atPos 0 (T.nestedCup k) k _ _),
    ← T.comp_assoc (T.atPos 0 (T.nestedCup k) k _ _), hcomm2,
    T.comp_assoc (qP n), T.comp_assoc (qP n),
    T.comp_assoc (T.atPos 0 (T.nestedCup k) k _ _), hcomm1,
    ← T.comp_assoc (T.atPos 0 (T.nestedCup k) k _ _), T.nested_zig_left k,
    T.id_comp, qP_idem hn]

lemma qBoson_zig_right {n : ℕ} (hn : 2 ≤ n) :
    (tlQuotPA n).comp
        ((tlQuotPA n).atPos (4 * n - 4) (qBosonCup n) 0 (by omega)
          (by omega : (4 * n - 4) + ((4 * n - 4) + (4 * n - 4)) + 0 =
            ((4 * n - 4) + (4 * n - 4)) + (4 * n - 4)))
        ((tlQuotPA n).atPos 0 (qBosonCap n) (4 * n - 4) (by omega) (by omega)) =
      qP n := by
  let T := tlQuotPA n
  set k := 4 * n - 4
  have hcup_slide : T.comp (T.nestedCup k) (T.atPos 0 (qP n) k (by omega : 0 + k + k = k + k)
        (by omega : 0 + k + k = k + k)) =
      T.comp (T.nestedCup k) (T.atPos k (qP n) 0 (by omega : k + k + 0 = k + k)
        (by omega : k + k + 0 = k + k)) := by
    have h := T.rightMate_slide_cup_left (qP n)
    rwa [qP_rightMate hn] at h
  have hcap_slide : T.comp (T.atPos 0 (qP n) k (by omega : 0 + k + k = k + k)
        (by omega : 0 + k + k = k + k)) (T.nestedCap k) =
      T.comp (T.atPos k (qP n) 0 (by omega : k + k + 0 = k + k)
        (by omega : k + k + 0 = k + k)) (T.nestedCap k) := by
    have h := T.rightMate_slide_cap_right (qP n)
    rw [qP_rightMate hn] at h; exact h.symm
  have hcup_one : qBosonCup n =
      T.comp (T.nestedCup k) (T.atPos k (qP n) 0 (by omega : k + k + 0 = k + k)
        (by omega : k + k + 0 = k + k)) := by
    unfold qBosonCup
    rw [T.tensor_eq_comp_atPos (qP n) (qP n), ← T.comp_assoc, hcup_slide, T.comp_assoc,
      T.atPos_comp, qP_idem hn]
  have hcap_one : qBosonCap n =
      T.comp (T.atPos 0 (qP n) k (by omega : 0 + k + k = k + k)
        (by omega : 0 + k + k = k + k)) (T.nestedCap k) := by
    unfold qBosonCap
    rw [T.tensor_eq_comp_atPos (qP n) (qP n), T.comp_assoc, ← hcap_slide, ← T.comp_assoc,
      T.atPos_comp, qP_idem hn]
  rw [hcup_one, hcap_one,
    ← T.atPos_comp k (T.nestedCup k) (T.atPos k (qP n) 0 _ _) 0
      (by omega) (by omega : k + (k + k) + 0 = (k + k) + k) (by omega),
    ← T.atPos_comp 0 (T.atPos 0 (qP n) k _ _) (T.nestedCap k) k
      (by omega) (by omega : 0 + (k + k) + k = (k + k) + k) (by omega),
    T.atPos_atPos, T.atPos_atPos,
    T.atPos_congr_lr (by omega : k + k = k + k) (by omega : 0 + 0 = 0),
    T.atPos_congr_lr (by omega : 0 + 0 = 0) (by omega : k + k = k + k)]
  have hcomm1 := T.atPos_comm 0 (T.nestedCap k) 0 (qP n) 0
    (by omega : 0 + (k + k) + (0 + k + 0) = (k + k) + k)
    (by omega : 0 + 0 + (0 + k + 0) = k)
    (by omega : 0 + (k + k) + 0 + k + 0 = (k + k) + k)
    (by omega : 0 + 0 + 0 + k + 0 = k)
  rw [T.atPos_congr_lr rfl (by omega : 0 + k + 0 = k),
    T.atPos_congr_lr (by omega : 0 + 0 + 0 = 0) rfl,
    T.atPos_congr_lr (by omega : 0 + (k + k) + 0 = k + k) rfl, T.atPos_zero_zero] at hcomm1
  have hcomm2 := T.atPos_comm 0 (qP n) 0 (T.nestedCup k) 0
    (by omega : 0 + k + (0 + 0 + 0) = k)
    (by omega : 0 + k + (0 + 0 + 0) = k)
    (by omega : 0 + k + 0 + (k + k) + 0 = (k + k) + k)
    (by omega : 0 + k + 0 + (k + k) + 0 = (k + k) + k)
  rw [T.atPos_congr_lr rfl (by omega : 0 + 0 + 0 = 0),
    T.atPos_congr_lr (by omega : 0 + k + 0 = k) rfl,
    T.atPos_congr_lr rfl (by omega : 0 + (k + k) + 0 = k + k), T.atPos_zero_zero] at hcomm2
  have hcomm3 := T.atPos_comm 0 (qP n) k (qP n) 0
    (by omega : 0 + k + (k + k + 0) = (k + k) + k)
    (by omega : 0 + k + (k + k + 0) = (k + k) + k)
    (by omega : 0 + k + k + k + 0 = (k + k) + k)
    (by omega : 0 + k + k + k + 0 = (k + k) + k)
  rw [T.atPos_congr_lr rfl (by omega : k + k + 0 = k + k),
    T.atPos_congr_lr (by omega : 0 + k + k = k + k) rfl] at hcomm3
  rw [T.comp_assoc, ← T.comp_assoc (T.atPos (k + k) (qP n) 0 _ _),
    ← hcomm3, ← T.comp_assoc (T.atPos k (T.nestedCup k) 0 _ _),
    ← T.comp_assoc (T.atPos k (T.nestedCup k) 0 _ _), ← hcomm2,
    T.comp_assoc (qP n), T.comp_assoc (qP n),
    T.comp_assoc (T.atPos k (T.nestedCup k) 0 _ _), ← hcomm1,
    ← T.comp_assoc (T.atPos k (T.nestedCup k) 0 _ _), T.nested_zig_right k,
    T.id_comp, qP_idem hn]

/-- Associativity of the boson cup on `qP`:
`qP ∘ (id k ⊗ qBosonCup) = qP ∘ (qBosonCup ⊗ id k)` (from Lemma 2.4 + zig-zag). -/
lemma qBoson_reassoc {n : ℕ} (hn : 2 ≤ n) :
    (tlQuotPA n).comp (qP n)
        ((tlQuotPA n).atPos (4 * n - 4) (qBosonCup n) 0 (by omega)
          (by omega : (4 * n - 4) + ((4 * n - 4) + (4 * n - 4)) + 0 =
            (4 * n - 4) + ((4 * n - 4) + (4 * n - 4)))) =
      (tlQuotPA n).comp (qP n)
        ((tlQuotPA n).atPos 0 (qBosonCup n) (4 * n - 4) (by omega)
          (by omega : 0 + ((4 * n - 4) + (4 * n - 4)) + (4 * n - 4) =
            (4 * n - 4) + ((4 * n - 4) + (4 * n - 4)))) := by
  let T := tlQuotPA n
  set k := 4 * n - 4
  have habs : T.comp (qP n) (T.atPos k (qBosonCup n) 0 (by omega : k + 0 + 0 = k)
        (by omega : k + (k + k) + 0 = k + (k + k))) =
      T.comp (T.atPos k (qBosonCup n) 0 (by omega : k + 0 + 0 = k)
          (by omega : k + (k + k) + 0 = k + (k + k)))
        (T.atPos 0 (T.tensor (qP n) (qP n)) k (by omega : 0 + (k + k) + k = k + (k + k))
          (by omega : 0 + (k + k) + k = k + (k + k))) := by
    have h2 : T.comp (qP n) (T.atPos k (qBosonCup n) 0 (by omega : k + 0 + 0 = k)
          (by omega : k + (k + k) + 0 = k + (k + k))) =
        T.comp (T.atPos k (qBosonCup n) 0 (by omega : k + 0 + 0 = k)
            (by omega : k + (k + k) + 0 = k + (k + k)))
          (T.atPos 0 (qP n) (k + k) (by omega : 0 + k + (k + k) = k + (k + k))
            (by omega : 0 + k + (k + k) = k + (k + k))) := by
      have hc := T.atPos_comm 0 (qP n) 0 (qBosonCup n) 0
        (by omega : 0 + k + (0 + 0 + 0) = k)
        (by omega : 0 + k + (0 + 0 + 0) = k)
        (by omega : 0 + k + 0 + (k + k) + 0 = k + (k + k))
        (by omega : 0 + k + 0 + (k + k) + 0 = k + (k + k))
      rw [T.atPos_congr_lr rfl (by omega : 0 + 0 + 0 = 0),
        T.atPos_congr_lr (by omega : 0 + k + 0 = k) rfl,
        T.atPos_congr_lr rfl (by omega : 0 + (k + k) + 0 = k + k), T.atPos_zero_zero] at hc
      exact hc
    rw [T.tensor_eq_comp_atPos (qP n) (qP n),
      ← T.atPos_comp 0 _ _ k (by omega) (by omega : 0 + (k + k) + k = k + (k + k)) (by omega),
      T.atPos_atPos, T.atPos_atPos,
      T.atPos_congr_lr (by omega : 0 + 0 = 0) (by omega : k + k = k + k),
      T.atPos_congr_lr (by omega : 0 + k = k) (by omega : 0 + k = k),
      ← T.comp_assoc, ← h2, T.comp_assoc (qP n)]
    congr 1
    have h1' := congrArg (fun u ↦ T.atPos k u 0 (by omega : k + 0 + 0 = k)
      (by omega : k + (k + k) + 0 = k + (k + k))) (qBosonCup_abs_left hn)
    rw [← T.atPos_comp k (qBosonCup n) (T.atPos 0 (qP n) k _ _) 0
      (by omega) (by omega : k + (k + k) + 0 = k + (k + k)) (by omega),
      T.atPos_atPos, T.atPos_congr_lr (by omega : k + 0 = k) (by omega : k + 0 = k)] at h1'
    exact h1'.symm
  rw [habs, ← qBosonCap_comp_qBosonCup hn,
    ← T.atPos_comp 0 (qBosonCap n) (qBosonCup n) k
      (by omega) (by omega : 0 + 0 + k = k) (by omega),
    ← T.comp_assoc,
    -- `atPos` into `k + (k + k)` as a `castHom` of the one into `(k + k) + k`
    show T.atPos k (qBosonCup n) 0 (by omega : k + 0 + 0 = k)
        (by omega : k + (k + k) + 0 = k + (k + k)) =
      T.castHom rfl (by omega : (k + k) + k = k + (k + k))
        (T.atPos k (qBosonCup n) 0 (by omega : k + 0 + 0 = k)
          (by omega : k + (k + k) + 0 = (k + k) + k)) from by rw [T.castHom_atPos],
    T.castHom_comp_mid (by omega : (k + k) + k = k + (k + k)),
    T.castHom_atPos, qBoson_zig_right hn]

/-! ### Boson braiding calculus (`qUnder`) -/

lemma qUnder_zero (n : ℕ) :
    qUnder n 0 =
      (tlQuotPA n).castHom (Nat.add_zero (4 * n - 4)).symm (Nat.zero_add (4 * n - 4)).symm
        ((tlQuotPA n).id (4 * n - 4)) := by
  rw [qUnder, tlQuotPA_castHom_map]
  -- `T.id` is `𝟙 (qObj n _)`, between the `castHom` casts
  change (toD2nQuot n).map _ = (toD2nQuot n).map _ ≫ 𝟙 (qObj n (4 * n - 4)) ≫ (toD2nQuot n).map _
  rw [Category.id_comp, ← Functor.map_comp]
  apply congrArg (toD2nQuot n).map
  have h0 : SpinTL.of (d2nA n) 0 = 𝟙_ (D2nSpinTL n) := spinTL_of_zero n
  have hbr : (β_ (SpinTL.of (d2nA n) 0) (SpinTL.of (d2nA n) (4 * n - 4))).inv =
      eqToHom (SpinTL.ext (by simp only [SpinTL.tensorObj_len, SpinTL.len_of]; omega)) := by
    have h2 : (β_ (𝟙_ (D2nSpinTL n)) (SpinTL.of (d2nA n) (4 * n - 4))).hom =
        (λ_ _).hom ≫ (ρ_ _).inv :=
      braiding_tensorUnit_left (SpinTL.of (d2nA n) (4 * n - 4))
    have hinv : (β_ (𝟙_ (D2nSpinTL n)) (SpinTL.of (d2nA n) (4 * n - 4))).inv =
        (ρ_ _).hom ≫ (λ_ _).inv := by
      apply tlqb_iso_inv_eq
      rw [h2]; simp
    have htrans : ∀ {X Y : D2nSpinTL n} (hXY : X = Y),
        (β_ X (SpinTL.of (d2nA n) (4 * n - 4))).inv =
          eqToHom (congrArg (SpinTL.of (d2nA n) (4 * n - 4) ⊗ ·) hXY) ≫
            (β_ Y (SpinTL.of (d2nA n) (4 * n - 4))).inv ≫
            eqToHom (congrArg (· ⊗ SpinTL.of (d2nA n) (4 * n - 4)) hXY.symm) := by
      rintro X _ rfl; simp
    rw [htrans h0, hinv, rightUnitor_hom_eq_spin, leftUnitor_inv_eq_spin]
    simp only [eqToHom_trans]
  rw [hbr]; simp only [eqToHom_trans]

lemma qUnder_add (n m₁ m₂ : ℕ) :
    qUnder n (m₁ + m₂) =
      (tlQuotPA n).comp
        ((tlQuotPA n).atPos 0 (qUnder n m₁) m₂ (by omega)
          (by omega : 0 + (m₁ + (4 * n - 4)) + m₂ = m₁ + ((4 * n - 4) + m₂)))
        ((tlQuotPA n).atPos m₁ (qUnder n m₂) 0 (by omega) (by omega)) := by
  let T := tlQuotPA n
  set k := 4 * n - 4
  rw [T.atPos_zero_left, tlqb_atPos_zero_right, tlQuotPA_castHom_map, tlQuotPA_castHom_map,
    qUnder, qUnder, qUnder]
  -- `T.comp` is `≫`; each `atPos` is a `qTensor` with `𝟙` between casts
  change (toD2nQuot n).map _ =
    ((toD2nQuot n).map _ ≫ qTensor ((toD2nQuot n).map _) (𝟙 (qObj n m₂)) ≫ (toD2nQuot n).map _) ≫
      ((toD2nQuot n).map _ ≫ qTensor (𝟙 (qObj n m₁)) ((toD2nQuot n).map _) ≫ (toD2nQuot n).map _)
  rw [show 𝟙 (qObj n m₂) = (toD2nQuot n).map (𝟙 (SpinTL.of (d2nA n) m₂)) from
      (CategoryTheory.Functor.map_id _ _).symm,
    show 𝟙 (qObj n m₁) = (toD2nQuot n).map (𝟙 (SpinTL.of (d2nA n) m₁)) from
      (CategoryTheory.Functor.map_id _ _).symm,
    ← toD2nQuot_map_sTensor, ← toD2nQuot_map_sTensor]
  simp only [← Functor.map_comp]
  apply congrArg (toD2nQuot n).map
  rw [sTensor_def, sTensor_def]
  have htrans : ∀ {X Y : D2nSpinTL n} (hXY : X = Y),
      (β_ X (SpinTL.of (d2nA n) k)).inv =
        eqToHom (congrArg (SpinTL.of (d2nA n) k ⊗ ·) hXY) ≫
          (β_ Y (SpinTL.of (d2nA n) k)).inv ≫
          eqToHom (congrArg (· ⊗ SpinTL.of (d2nA n) k) hXY.symm) := by
    rintro X _ rfl; simp
  rw [htrans (spinTL_of_add n m₁ m₂).symm, tlqb_braiding_inv_hexagon_reverse]
  simp only [associator_hom_eq_spin, associator_inv_eq_spin,
    MonoidalCategory.tensorHom_id, MonoidalCategory.id_tensorHom,
    MonoidalCategory.comp_whiskerRight, MonoidalCategory.whiskerLeft_comp,
    MonoidalCategory.eqToHom_whiskerRight, MonoidalCategory.whiskerLeft_eqToHom,
    Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
  rfl

lemma qUnder_natural {n a b : ℕ} (f : (tlQuotPA n).Hom a b) :
    (tlQuotPA n).comp
        ((tlQuotPA n).atPos (4 * n - 4) f 0 (by omega) (by omega)) (qUnder n b) =
      (tlQuotPA n).comp (qUnder n a)
        ((tlQuotPA n).atPos 0 f (4 * n - 4) (by omega) (by omega)) := by
  let T := tlQuotPA n
  set k := 4 * n - 4
  rw [tlqb_atPos_zero_right, T.atPos_zero_left, tlQuotPA_castHom_map, tlQuotPA_castHom_map,
    qUnder, qUnder]
  rcases toD2nQuot_surjective f with ⟨f', hf'⟩
  rw [← hf']
  -- `T.comp` is `≫`; each `atPos` is a `qTensor` with `𝟙` between casts
  change ((toD2nQuot n).map _ ≫ qTensor (𝟙 (qObj n k)) ((toD2nQuot n).map f') ≫
      (toD2nQuot n).map _) ≫ (toD2nQuot n).map _ =
    (toD2nQuot n).map _ ≫ ((toD2nQuot n).map _ ≫ qTensor ((toD2nQuot n).map f') (𝟙 (qObj n k)) ≫
      (toD2nQuot n).map _)
  rw [show 𝟙 (qObj n k) = (toD2nQuot n).map (𝟙 (SpinTL.of (d2nA n) k)) from
      (CategoryTheory.Functor.map_id _ _).symm,
    ← toD2nQuot_map_sTensor, ← toD2nQuot_map_sTensor]
  simp only [← Functor.map_comp]
  apply congrArg (toD2nQuot n).map
  rw [sTensor_def, sTensor_def]
  have hnat := BraidedCategory.braiding_inv_naturality_right (SpinTL.of (d2nA n) k) f'
  dsimp only [k] at hnat ⊢
  simp only [MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_id,
    Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Category.comp_id]
  rw [← Category.assoc (SpinTL.of (d2nA n) (4 * n - 4) ◁ f'), hnat, Category.assoc]

/-- **Lemma 2.6 (`lem:f-crossings`)** inside `tlQuotPA n`:
`(qP ⊗ qP) ∘ qUnder (4n - 4) = qP ⊗ qP`. -/
lemma qUnder_p_comp_p {n : ℕ} (hn : 2 ≤ n) :
    (tlQuotPA n).comp ((tlQuotPA n).tensor (qP n) (qP n)) (qUnder n (4 * n - 4)) =
      (tlQuotPA n).tensor (qP n) (qP n) := by
  unfold qP qUnder
  rw [jwQuot_def]
  -- PA `comp`/`tensor` as `≫` and `qTensor` of `toD2nQuot` images
  change qTensor ((toD2nQuot n).map _) ((toD2nQuot n).map _) ≫ (toD2nQuot n).map _ =
    qTensor ((toD2nQuot n).map _) ((toD2nQuot n).map _)
  rw [← toD2nQuot_map_sTensor, ← Functor.map_comp, sTensor_def]
  have h := jwQuot_top_undercrossing_eq_id hn
  have h' := congrArg (fun u ↦ (toD2nQuot n).map
      (eqToHom (spinTL_of_add n (4 * n - 4) (4 * n - 4)).symm) ≫ u ≫
      (toD2nQuot n).map (eqToHom (spinTL_of_add n (4 * n - 4) (4 * n - 4)))) h
  simp only [← Functor.map_comp, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp] at h' ⊢
  exact h'

lemma qBosonCup_comp_qUnder_self {n : ℕ} (hn : 2 ≤ n) :
    (tlQuotPA n).comp (qBosonCup n) (qUnder n (4 * n - 4)) = qBosonCup n := by
  unfold qBosonCup
  rw [(tlQuotPA n).comp_assoc, qUnder_p_comp_p hn]

lemma qUnder_self_comp_qBosonCap {n : ℕ} (hn : 2 ≤ n) :
    (tlQuotPA n).comp (qUnder n (4 * n - 4)) (qBosonCap n) = qBosonCap n := by
  let T := tlQuotPA n
  set k := 4 * n - 4
  have h1 : T.comp (qUnder n k) (T.tensor (qP n) (qP n)) = T.tensor (qP n) (qP n) := by
    have hnat1 := qUnder_natural (n := n) (qP n)
    have hnat2 : T.comp (T.atPos 0 (qP n) k (by omega) (by omega)) (qUnder n k) =
        T.comp (qUnder n k) (T.atPos k (qP n) 0 (by omega) (by omega)) := by
      rw [T.atPos_zero_left, tlqb_atPos_zero_right, tlQuotPA_castHom_map, tlQuotPA_castHom_map]
      unfold qP qUnder; rw [jwQuot_def]
      -- `T.comp` is `≫`; each `atPos` is a `qTensor` with `𝟙` between casts
      change ((toD2nQuot n).map _ ≫ qTensor _ (𝟙 (qObj n k)) ≫ (toD2nQuot n).map _) ≫
          (toD2nQuot n).map _ =
        (toD2nQuot n).map _ ≫ ((toD2nQuot n).map _ ≫ qTensor (𝟙 (qObj n k)) _ ≫
          (toD2nQuot n).map _)
      rw [show 𝟙 (qObj n k) = (toD2nQuot n).map (𝟙 (SpinTL.of (d2nA n) k)) from
          (CategoryTheory.Functor.map_id _ _).symm,
        ← toD2nQuot_map_sTensor, ← toD2nQuot_map_sTensor]
      simp only [← Functor.map_comp]
      apply congrArg (toD2nQuot n).map
      rw [sTensor_def, sTensor_def]
      have hnat := BraidedCategory.braiding_inv_naturality_left (jwD2n n k) (SpinTL.of (d2nA n) k)
      simp only [MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_id,
        Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Category.comp_id]
      rw [← Category.assoc (jwD2n n k ▷ SpinTL.of (d2nA n) k), hnat, Category.assoc]
    rw [T.tensor_eq_comp_atPos (qP n) (qP n), ← T.comp_assoc, ← hnat1,
      T.comp_assoc (T.atPos k (qP n) 0 _ _), ← hnat2, ← T.comp_assoc]
    have hc := T.atPos_comm 0 (qP n) 0 (qP n) 0
      (by omega : 0 + k + (0 + k + 0) = k + k)
      (by omega : 0 + k + (0 + k + 0) = k + k)
      (by omega : 0 + k + 0 + k + 0 = k + k)
      (by omega : 0 + k + 0 + k + 0 = k + k)
    rw [T.atPos_congr_lr rfl (by omega : 0 + k + 0 = k),
      T.atPos_congr_lr (by omega : 0 + k + 0 = k) rfl] at hc
    rw [← hc, ← T.tensor_eq_comp_atPos (qP n) (qP n), qUnder_p_comp_p hn]
  unfold qBosonCap
  rw [← T.comp_assoc, h1]

lemma qBosonCup_pass_under (n m : ℕ) :
    (tlQuotPA n).comp
        ((tlQuotPA n).atPos 0 (qBosonCup n) m (by omega)
          (by omega : 0 + ((4 * n - 4) + (4 * n - 4)) + m = (4 * n - 4) + ((4 * n - 4) + m)))
        ((tlQuotPA n).comp
          ((tlQuotPA n).atPos (4 * n - 4) (qUnder n m) 0 (by omega)
            (by omega : (4 * n - 4) + (m + (4 * n - 4)) + 0 = ((4 * n - 4) + m) + (4 * n - 4)))
          ((tlQuotPA n).atPos 0 (qUnder n m) (4 * n - 4) (by omega)
            (by omega : 0 + (m + (4 * n - 4)) + (4 * n - 4) = m + ((4 * n - 4) + (4 * n - 4))))) =
      (tlQuotPA n).atPos m (qBosonCup n) 0 (by omega : m + 0 + 0 = m)
        (by omega : m + ((4 * n - 4) + (4 * n - 4)) + 0 = m + ((4 * n - 4) + (4 * n - 4))) := by
  let T := tlQuotPA n
  set k := 4 * n - 4
  rw [T.atPos_zero_left, tlqb_atPos_zero_right, T.atPos_zero_left, tlqb_atPos_zero_right,
    tlQuotPA_castHom_map, tlQuotPA_castHom_map, tlQuotPA_castHom_map, tlQuotPA_castHom_map,
    qBosonCup_eq, qUnder]
  -- `T.comp` is `≫`; each `atPos` is a `qTensor` with `𝟙` between casts
  change ((toD2nQuot n).map _ ≫ qTensor _ (𝟙 (qObj n m)) ≫ (toD2nQuot n).map _) ≫
      (((toD2nQuot n).map _ ≫ qTensor (𝟙 (qObj n k)) _ ≫ (toD2nQuot n).map _) ≫
        ((toD2nQuot n).map _ ≫ qTensor _ (𝟙 (qObj n k)) ≫ (toD2nQuot n).map _)) =
    (toD2nQuot n).map _ ≫ qTensor (𝟙 (qObj n m)) _ ≫ (toD2nQuot n).map _
  rw [show 𝟙 (qObj n m) = (toD2nQuot n).map (𝟙 (SpinTL.of (d2nA n) m)) from
      (CategoryTheory.Functor.map_id _ _).symm,
    show 𝟙 (qObj n k) = (toD2nQuot n).map (𝟙 (SpinTL.of (d2nA n) k)) from
      (CategoryTheory.Functor.map_id _ _).symm,
    ← toD2nQuot_map_sTensor, ← toD2nQuot_map_sTensor,
    ← toD2nQuot_map_sTensor, ← toD2nQuot_map_sTensor]
  simp only [← Functor.map_comp]
  apply congrArg (toD2nQuot n).map
  rw [sTensor_def, sTensor_def, sTensor_def, sTensor_def]
  let X := SpinTL.of (d2nA n) k
  let M := SpinTL.of (d2nA n) m
  let c : 𝟙_ (D2nSpinTL n) ⟶ X ⊗ X :=
    SpinTL.nestedCup (d2nA n) X ≫ (jwD2n n k ⊗ₘ jwD2n n k)
  have hnat := BraidedCategory.braiding_inv_naturality_left c M
  have hbr0 : (β_ M (𝟙_ (D2nSpinTL n))).inv = (λ_ M).hom ≫ (ρ_ M).inv := by
    apply tlqb_iso_inv_eq
    rw [braiding_tensorUnit_right M]; simp
  rw [tlqb_braiding_inv_hexagon_forward, hbr0] at hnat
  simp only [MonoidalCategory.tensorHom_id, MonoidalCategory.id_tensorHom,
    MonoidalCategory.comp_whiskerRight, MonoidalCategory.whiskerLeft_comp,
    MonoidalCategory.eqToHom_whiskerRight, MonoidalCategory.whiskerLeft_eqToHom,
    associator_hom_eq_spin, associator_inv_eq_spin,
    leftUnitor_hom_eq_spin, rightUnitor_inv_eq_spin,
    Category.assoc, eqToHom_trans_assoc, eqToHom_trans] at hnat ⊢
  have hL : SpinTL.of (d2nA n) m = 𝟙_ (D2nSpinTL n) ⊗ M :=
    SpinTL.ext (by simp only [SpinTL.tensorObj_len, SpinTL.tensorUnit_len, SpinTL.len_of, M]; omega)
  have hR : M ⊗ (X ⊗ X) = SpinTL.of (d2nA n) (m + (k + k)) :=
    SpinTL.ext (by simp only [SpinTL.tensorObj_len, SpinTL.len_of, M, X])
  have hc := congrArg (fun u ↦ eqToHom hL ≫ u ≫ eqToHom hR) hnat
  dsimp only [c, X, M] at hc
  simp only [MonoidalCategory.comp_whiskerRight, MonoidalCategory.whiskerLeft_comp,
    Category.assoc, eqToHom_trans_assoc, eqToHom_trans] at hc
  exact hc

lemma qBosonCap_pass_under (n m : ℕ) :
    (tlQuotPA n).comp
        ((tlQuotPA n).atPos (4 * n - 4) (qUnder n m) 0 (by omega)
          (by omega : (4 * n - 4) + (m + (4 * n - 4)) + 0 = ((4 * n - 4) + m) + (4 * n - 4)))
        ((tlQuotPA n).comp
          ((tlQuotPA n).atPos 0 (qUnder n m) (4 * n - 4) (by omega)
            (by omega : 0 + (m + (4 * n - 4)) + (4 * n - 4) = m + ((4 * n - 4) + (4 * n - 4))))
          ((tlQuotPA n).atPos m (qBosonCap n) 0 (by omega) (by omega : m + 0 + 0 = m))) =
      (tlQuotPA n).atPos 0 (qBosonCap n) m
        (by omega : 0 + ((4 * n - 4) + (4 * n - 4)) + m = (4 * n - 4) + ((4 * n - 4) + m))
        (by omega : 0 + 0 + m = m) := by
  let T := tlQuotPA n
  set k := 4 * n - 4
  rw [tlqb_atPos_zero_right, T.atPos_zero_left, tlqb_atPos_zero_right, T.atPos_zero_left,
    tlQuotPA_castHom_map, tlQuotPA_castHom_map, tlQuotPA_castHom_map, tlQuotPA_castHom_map,
    qBosonCap_eq, qUnder]
  -- `T.comp` is `≫`; each `atPos` is a `qTensor` with `𝟙` between casts
  change ((toD2nQuot n).map _ ≫ qTensor (𝟙 (qObj n k)) _ ≫ (toD2nQuot n).map _) ≫
      (((toD2nQuot n).map _ ≫ qTensor _ (𝟙 (qObj n k)) ≫ (toD2nQuot n).map _) ≫
        ((toD2nQuot n).map _ ≫ qTensor (𝟙 (qObj n m)) _ ≫ (toD2nQuot n).map _)) =
    (toD2nQuot n).map _ ≫ qTensor _ (𝟙 (qObj n m)) ≫ (toD2nQuot n).map _
  rw [show 𝟙 (qObj n m) = (toD2nQuot n).map (𝟙 (SpinTL.of (d2nA n) m)) from
      (CategoryTheory.Functor.map_id _ _).symm,
    show 𝟙 (qObj n k) = (toD2nQuot n).map (𝟙 (SpinTL.of (d2nA n) k)) from
      (CategoryTheory.Functor.map_id _ _).symm,
    ← toD2nQuot_map_sTensor, ← toD2nQuot_map_sTensor,
    ← toD2nQuot_map_sTensor, ← toD2nQuot_map_sTensor]
  simp only [← Functor.map_comp]
  apply congrArg (toD2nQuot n).map
  rw [sTensor_def, sTensor_def, sTensor_def, sTensor_def]
  let X := SpinTL.of (d2nA n) k
  let M := SpinTL.of (d2nA n) m
  let c : X ⊗ X ⟶ 𝟙_ (D2nSpinTL n) :=
    (jwD2n n k ⊗ₘ jwD2n n k) ≫ SpinTL.nestedCap (d2nA n) X
  have hnat := BraidedCategory.braiding_inv_naturality_left c M
  have hbr0 : (β_ M (𝟙_ (D2nSpinTL n))).inv = (λ_ M).hom ≫ (ρ_ M).inv := by
    apply tlqb_iso_inv_eq
    rw [braiding_tensorUnit_right M]; simp
  rw [tlqb_braiding_inv_hexagon_forward, hbr0] at hnat
  simp only [MonoidalCategory.tensorHom_id, MonoidalCategory.id_tensorHom,
    MonoidalCategory.comp_whiskerRight, MonoidalCategory.whiskerLeft_comp,
    MonoidalCategory.eqToHom_whiskerRight, MonoidalCategory.whiskerLeft_eqToHom,
    associator_hom_eq_spin, associator_inv_eq_spin,
    leftUnitor_hom_eq_spin, rightUnitor_inv_eq_spin,
    Category.assoc, eqToHom_trans_assoc, eqToHom_trans] at hnat ⊢
  have hL : SpinTL.of (d2nA n) (k + (k + m)) = (X ⊗ X) ⊗ M :=
    SpinTL.ext (by simp only [SpinTL.tensorObj_len, SpinTL.len_of, X, M]; omega)
  have hR : M ⊗ 𝟙_ (D2nSpinTL n) = SpinTL.of (d2nA n) m :=
    SpinTL.ext (by simp only [SpinTL.tensorObj_len, SpinTL.tensorUnit_len, SpinTL.len_of, M]; omega)
  have hc := congrArg (fun u ↦ eqToHom hL ≫ u ≫ eqToHom hR) hnat.symm
  dsimp only [c, X, M] at hc
  simp only [MonoidalCategory.comp_whiskerRight, MonoidalCategory.whiskerLeft_comp,
    Category.assoc, eqToHom_trans_assoc, eqToHom_trans] at hc
  exact hc

end Papers.arxiv_0808_0764

end
