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

public import Papers.arxiv_0808_0764.SpecialTL
public import TauCeti.CategoryTheory.Monoidal.Rigid.DualFunctor

import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Jones-Wenzl Partial Traces, Rotational Symmetry, and `topCap`/`topCup`

This module provides structural lemmas on `jwD2n n m` in `D2nSpinTL n` needed for Section 2.3
(`sec:special-TL`) of Morrison, Peters, and Snyder, *Skein theory for the $D_{2n}$ planar algebras*
(`arXiv:0808.0764v4`):

* `jwD2n_whiskerRight_comp_of_genAt_eq_zero`, `jwD2n_comp_whiskerRight_jwD2n`,
  `jwD2n_comp_whiskerLeft_jwD2n`: left and right absorption of smaller Jones-Wenzl projections.
* `nestedPartialTrace_jwD2n`: `r`-fold right partial trace of `f^{(m)}`.
* `rightAdjointMate_genAt_d2n`, `rightAdjointMate_jwD2n`: rotational symmetry of `genAt` and
  `f^{(j)}`.
* `jwD2n_comp_nestedCap`, `nestedCup_comp_jwD2n`: sliding `f^{(j)}` across nested caps and cups.
* `topCap`, `topCup`, `topCup_comp_topCap`: the cap/cup retraction between `f^{(4n-4)} ⊗ f^{(r)}`
  and `f^{(4n-4-r)}`.
-/

public section

namespace Papers.arxiv_0808_0764

open CategoryTheory Category MonoidalCategory BraidedCategory
open TauCeti TauCeti.TemperleyLieb CategoryTheory.SpinTL
open scoped Matrix

/-! ### Left and right absorption and `r`-fold partial trace of `jwD2n` -/

/-- Right-adjoint mate of a tensor product in `D2nSpinTL n`. -/
lemma rightAdjointMate_tensorHom_d2n {n : ℕ} {X₁ Y₁ X₂ Y₂ : D2nSpinTL n}
    (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    (f ⊗ₘ g)ᘁ = eqToHom (SpinTL.ext (Nat.add_comm Y₁.len Y₂.len)) ≫
      (gᘁ ⊗ₘ fᘁ) ≫ eqToHom (SpinTL.ext (Nat.add_comm X₂.len X₁.len)) := by
  have h := TauCeti.rightDualTensorIso_hom_naturality f g
  rw [SpinTL.rightDualTensorIso_eq, SpinTL.rightDualTensorIso_eq] at h
  have hc := congrArg (· ≫ eqToHom (SpinTL.ext (Nat.add_comm X₂.len X₁.len))) h
  simpa only [eqToIso.hom, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] using hc

/-- Right-adjoint mate of right whiskering in `D2nSpinTL n`. -/
lemma rightAdjointMate_whiskerRight_d2n {n : ℕ} {X Y Z : D2nSpinTL n} (f : X ⟶ Y) :
    (f ▷ Z)ᘁ = eqToHom (SpinTL.ext (Nat.add_comm Y.len Z.len)) ≫
      (Z ◁ fᘁ) ≫ eqToHom (SpinTL.ext (Nat.add_comm Z.len X.len)) := by
  rw [← tensorHom_id, rightAdjointMate_tensorHom_d2n, rightAdjointMate_id]
  have hid : (𝟙 Zᘁ ⊗ₘ (fᘁ)) = Z ◁ (fᘁ) := id_tensorHom Z (fᘁ)
  rw [hid]

/-- Right-adjoint mate of left whiskering in `D2nSpinTL n`. -/
lemma rightAdjointMate_whiskerLeft_d2n {n : ℕ} {X Y Z : D2nSpinTL n} (f : Y ⟶ Z) :
    (X ◁ f)ᘁ = eqToHom (SpinTL.ext (Nat.add_comm X.len Z.len)) ≫
      (fᘁ ▷ X) ≫ eqToHom (SpinTL.ext (Nat.add_comm Y.len X.len)) := by
  rw [← id_tensorHom, rightAdjointMate_tensorHom_d2n, rightAdjointMate_id]
  have hid : ((fᘁ) ⊗ₘ 𝟙 Xᘁ) = (fᘁ) ▷ X := tensorHom_id (fᘁ) X
  rw [hid]

/-- Any morphism `f : m + r ⟶ Y` killed on the left by `genAt i` for `i < m - 1` absorbs
`jwD2n n m ▷ r` on the left. -/
lemma jwD2n_whiskerRight_comp_of_genAt_eq_zero {n : ℕ} :
    ∀ (m r : ℕ) {Y : D2nSpinTL n} (_hm : m ≤ 4 * n - 3)
      (f : SpinTL.of (d2nA n) (m + r) ⟶ Y),
      (∀ i : Fin (m - 1), SpinTL.genAt (d2nA n) (m + r) ⟨i.val, by omega⟩ ≫ f = 0) →
      eqToHom (SpinTL.ext (by simp only [SpinTL.tensorObj_len, SpinTL.len_of])) ≫
        (jwD2n n m ▷ SpinTL.of (d2nA n) r) ≫
        eqToHom (SpinTL.ext (by simp only [SpinTL.tensorObj_len, SpinTL.len_of])) ≫ f = f
  | 0, r, _, _, f, _ => by
    rw [jwD2n_zero, id_whiskerRight]
    simp [eqToHom_trans_assoc]
  | 1, r, _, _, f, _ => by
    rw [jwD2n_one, id_whiskerRight]
    simp [eqToHom_trans_assoc]
  | s + 2, r, Y, hm, f, hf => by
    have hw := wenzl_relation_d2n (n := n) (m := s + 1) (by omega) (by omega)
    have hne : qNum n (s + 2) ≠ 0 := qNum_ne_zero (by omega) (by omega)
    have h12 : SpinTL.of (d2nA n) (s + 1 + (1 + r)) = SpinTL.of (d2nA n) (s + 2 + r) :=
      SpinTL.ext (by simp only [SpinTL.len_of]; omega)
    have hgen_cast : ∀ {a b : ℕ} (hab : a = b) (i : ℕ) (hi : i < a - 1),
        SpinTL.genAt (d2nA n) a ⟨i, hi⟩ ≫ eqToHom (congrArg (SpinTL.of (d2nA n)) hab) =
          eqToHom (congrArg (SpinTL.of (d2nA n)) hab) ≫
            SpinTL.genAt (d2nA n) b ⟨i, hab ▸ hi⟩ := by
      rintro a _ rfl i hi; simp
    have ih := jwD2n_whiskerRight_comp_of_genAt_eq_zero (s + 1) (1 + r) (by omega)
      (eqToHom h12 ≫ f) (fun i ↦ by
        have h12' : s + 1 + (1 + r) = s + 2 + r := by omega
        have hg := hgen_cast h12' i.val (by omega)
        have heq_hom : eqToHom (congrArg (SpinTL.of (d2nA n)) h12') = eqToHom h12 := rfl
        rw [heq_hom] at hg
        rw [← Category.assoc, hg, Category.assoc, hf ⟨i.val, by omega⟩, Limits.comp_zero])
    have heq_sr : SpinTL.of (d2nA n) (s + 2) ⊗ SpinTL.of (d2nA n) r =
        SpinTL.of (d2nA n) (s + 2 + r) :=
      SpinTL.ext (by simp only [SpinTL.tensorObj_len, SpinTL.len_of])
    have hleft_abs : eqToHom heq_sr.symm ≫
        (jwLeftD2n n (s + 1) ▷ SpinTL.of (d2nA n) r) ≫ eqToHom heq_sr ≫ f = f := by
      have hconv : eqToHom heq_sr.symm ≫
          (jwLeftD2n n (s + 1) ▷ SpinTL.of (d2nA n) r) ≫ eqToHom heq_sr =
        eqToHom (SpinTL.ext (by simp only [SpinTL.tensorObj_len, SpinTL.len_of]; omega)) ≫
          (jwD2n n (s + 1) ▷ SpinTL.of (d2nA n) (1 + r)) ≫
          eqToHom (SpinTL.ext (by simp only [SpinTL.tensorObj_len, SpinTL.len_of]; omega)) := by
        rw [jwLeftD2n_def]
        simp only [MonoidalCategory.comp_whiskerRight, MonoidalCategory.eqToHom_whiskerRight,
          Category.assoc]
        have h1r : SpinTL.of (d2nA n) (1 + r) = SpinTL.of (d2nA n) 1 ⊗ SpinTL.of (d2nA n) r :=
          SpinTL.ext (by simp only [SpinTL.tensorObj_len, SpinTL.len_of])
        rw [whiskerRight_eq_of_eq_spin _ h1r]
        have ha : jwD2n n (s + 1) ▷ (SpinTL.of (d2nA n) 1 ⊗ SpinTL.of (d2nA n) r) =
            (α_ _ _ _).inv ≫ ((jwD2n n (s + 1) ▷ SpinTL.of (d2nA n) 1) ▷ SpinTL.of (d2nA n) r) ≫
              (α_ _ _ _).hom := by
          rw [← Category.assoc, ← Iso.comp_inv_eq]
          exact MonoidalCategory.associator_inv_naturality_left _ _ _
        rw [ha]
        simp only [associator_hom_eq_spin, associator_inv_eq_spin, Category.assoc,
          eqToHom_trans_assoc, eqToHom_trans]
      have hconv' := congrArg (· ≫ f) hconv
      simp only [Category.assoc] at hconv'
      rw [hconv']
      have hc := congrArg (eqToHom h12.symm ≫ ·) ih
      simpa only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp] using hc
    have hgen_last : eqToHom heq_sr.symm ≫
        (SpinTL.genAt (d2nA n) (s + 2) ⟨s, by omega⟩ ▷ SpinTL.of (d2nA n) r) ≫ eqToHom heq_sr =
      SpinTL.genAt (d2nA n) (s + 2 + r) ⟨s, by omega⟩ := by
      have h1 := cupAt_mul_capAt_eq_genAt_val (d2nA n) s 0
      have h2 := cupAt_mul_capAt_eq_genAt_val (d2nA n) s r
      ext : 1
      have hl : (eqToHom heq_sr.symm ≫
          (SpinTL.genAt (d2nA n) (s + 2) ⟨s, by omega⟩ ▷ SpinTL.of (d2nA n) r) ≫
            eqToHom heq_sr).val =
          SpinTL.matCast (rfl : s + 2 + r = s + 2 + r) *
            SpinTL.matTensor (spHomMat (SpinTL.genAt (d2nA n) (s + 2) ⟨s, by omega⟩))
              (1 : Matrix (Fin r → Bool) (Fin r → Bool) ℂ) *
            SpinTL.matCast (rfl : s + 2 + r = s + 2 + r) := by
        rw [SpinTL.comp_val, SpinTL.comp_val, SpinTL.eqToHom_val, SpinTL.eqToHom_val,
          SpinTL.whiskerRight_val]
        rfl
      rw [hl, SpinTL.matCast_rfl, Matrix.one_mul, Matrix.mul_one]
      -- write the RHS `.val` as `spHomMat` of `genAt`
      change SpinTL.matTensor (spHomMat (SpinTL.genAt (d2nA n) (s + 2) ⟨s, by omega⟩)) 1 =
        spHomMat (SpinTL.genAt (d2nA n) (s + 2 + r) ⟨s, by omega⟩)
      rw [← h1, ← h2]
      simp only [SpinTL.cupAt_def, SpinTL.capAt_def, SpinTL.matTensor_mul,
        SpinTL.matTensor_rightUnitor, Matrix.mul_one]
    have hscal := congrArg (fun x ↦
        eqToHom heq_sr.symm ≫ (x ▷ SpinTL.of (d2nA n) r) ≫ eqToHom heq_sr ≫ f) hw
    have hsub_wr : ∀ {X Y Z : D2nSpinTL n} (u v : X ⟶ Y),
        (u - v) ▷ Z = u ▷ Z - v ▷ Z := fun u v ↦
      eq_sub_of_add_eq (by rw [← MonoidalPreadditive.add_whiskerRight, sub_add_cancel])
    simp only [hsub_wr, MonoidalLinear.smul_whiskerRight, MonoidalCategory.comp_whiskerRight,
      Preadditive.sub_comp, Preadditive.comp_sub, Linear.smul_comp, Linear.comp_smul,
      Category.assoc] at hscal
    have hzero_term : eqToHom heq_sr.symm ≫
        (jwLeftD2n n (s + 1) ▷ SpinTL.of (d2nA n) r) ≫
        (SpinTL.genAt (d2nA n) (s + 1 + 1) ⟨s + 1 - 1, by omega⟩ ▷ SpinTL.of (d2nA n) r) ≫
        (jwLeftD2n n (s + 1) ▷ SpinTL.of (d2nA n) r) ≫ eqToHom heq_sr ≫ f = 0 := by
      have hstep1 : (jwLeftD2n n (s + 1) ▷ SpinTL.of (d2nA n) r) ≫ eqToHom heq_sr ≫ f =
          eqToHom heq_sr ≫ f := by
        have hc := congrArg (eqToHom heq_sr ≫ ·) hleft_abs
        simpa only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp] using hc
      rw [hstep1]
      have hidx : (⟨s + 1 - 1, by omega⟩ : Fin (s + 2 - 1)) = ⟨s, by omega⟩ :=
        Fin.ext rfl
      have hstep2 : (SpinTL.genAt (d2nA n) (s + 1 + 1) ⟨s + 1 - 1, by omega⟩ ▷
          SpinTL.of (d2nA n) r) ≫ eqToHom heq_sr ≫ f = 0 := by
        have hc := congrArg (eqToHom heq_sr ≫ ·) (congrArg (· ≫ f) hgen_last)
        simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp] at hc
        -- write the `genAt` length `s + 1 + 1` as `s + 2`
        change (SpinTL.genAt (d2nA n) (s + 2) ⟨s + 1 - 1, by omega⟩ ▷ SpinTL.of (d2nA n) r) ≫
          eqToHom heq_sr ≫ f = 0
        rw [hidx, hc, hf ⟨s, by omega⟩, Limits.comp_zero]
      rw [hstep2, Limits.comp_zero, Limits.comp_zero]
    rw [hleft_abs, hzero_term, smul_zero, sub_zero] at hscal
    have hfinal := congrArg ((qNum n (s + 2))⁻¹ • ·) hscal
    rw [smul_smul, smul_smul, inv_mul_cancel₀ hne, one_smul, one_smul] at hfinal
    exact hfinal

/-- Right-side absorption of `jwD2n n (m - s) ▷ s` by `jwD2n n m`. -/
lemma jwD2n_comp_whiskerRight_jwD2n {n m : ℕ} (hm : m ≤ 4 * n - 3) :
    ∀ (s : ℕ) (_hs : s ≤ m),
      jwD2n n m ≫
        eqToHom (SpinTL.ext (by simp only [SpinTL.tensorObj_len, SpinTL.len_of]; omega)) ≫
        (jwD2n n (m - s) ▷ SpinTL.of (d2nA n) s) ≫
        eqToHom (SpinTL.ext (by simp only [SpinTL.tensorObj_len, SpinTL.len_of]; omega)) =
      jwD2n n m
  | 0, _ => by
    have h0 : SpinTL.of (d2nA n) 0 = 𝟙_ (D2nSpinTL n) := rfl
    have hwr : jwD2n n (m - 0) ▷ SpinTL.of (d2nA n) 0 =
        eqToHom (SpinTL.ext (by simp only [SpinTL.tensorObj_len, SpinTL.len_of]; omega)) ≫
          jwD2n n m ≫
        eqToHom (SpinTL.ext (by simp only [SpinTL.tensorObj_len, SpinTL.len_of]; omega)) := by
      have h1 : jwD2n n (m - 0) ▷ 𝟙_ (D2nSpinTL n) =
          (ρ_ _).hom ≫ jwD2n n (m - 0) ≫ (ρ_ _).inv := by
        rw [← Category.assoc, Iso.eq_comp_inv]
        exact MonoidalCategory.rightUnitor_naturality _
      rw [whiskerRight_eq_of_eq_spin _ h0, h1, rightUnitor_hom_eq_spin, rightUnitor_inv_eq_spin]
      simp only [Nat.sub_zero, Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
    rw [hwr]
    simpa only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
      Category.id_comp, Category.comp_id] using jwD2n_idem hm
  | s + 1, hs => by
    have hprev := jwD2n_comp_whiskerRight_jwD2n hm s (by omega)
    have hms : m - (s + 1) + 1 = m - s := by omega
    have hstep' : jwD2n n (m - s) ≫
        eqToHom (SpinTL.ext (by simp only [SpinTL.tensorObj_len, SpinTL.len_of]; omega)) ≫
        (jwD2n n (m - (s + 1)) ▷ SpinTL.of (d2nA n) 1) ≫
        eqToHom (SpinTL.ext (by simp only [SpinTL.tensorObj_len, SpinTL.len_of]; omega)) =
      jwD2n n (m - s) := by
      have hgen : ∀ {a b : ℕ} (hab : a + 1 = b) (_hb : b ≤ 4 * n - 3),
          jwD2n n b ≫
            eqToHom (SpinTL.ext (by simp only [SpinTL.tensorObj_len, SpinTL.len_of]; omega)) ≫
            (jwD2n n a ▷ SpinTL.of (d2nA n) 1) ≫
            eqToHom (SpinTL.ext (by simp only [SpinTL.tensorObj_len, SpinTL.len_of]; omega)) =
          jwD2n n b := by
        rintro a _ rfl hb
        simpa [jwLeftD2n_def] using jwD2n_comp_jwLeftD2n (n := n) (m := a) hb
      exact hgen hms (by omega)
    have h1s : SpinTL.of (d2nA n) (s + 1) = SpinTL.of (d2nA n) 1 ⊗ SpinTL.of (d2nA n) s :=
      SpinTL.ext (by simp only [SpinTL.tensorObj_len, SpinTL.len_of]; omega)
    have hwr_split : jwD2n n (m - (s + 1)) ▷ SpinTL.of (d2nA n) (s + 1) =
        eqToHom (SpinTL.ext (by simp only [SpinTL.tensorObj_len, SpinTL.len_of]; omega)) ≫
        ((jwD2n n (m - (s + 1)) ▷ SpinTL.of (d2nA n) 1) ▷ SpinTL.of (d2nA n) s) ≫
        eqToHom (SpinTL.ext (by simp only [SpinTL.tensorObj_len, SpinTL.len_of]; omega)) := by
      rw [whiskerRight_eq_of_eq_spin _ h1s]
      have ha : jwD2n n (m - (s + 1)) ▷ (SpinTL.of (d2nA n) 1 ⊗ SpinTL.of (d2nA n) s) =
          (α_ _ _ _).inv ≫
          ((jwD2n n (m - (s + 1)) ▷ SpinTL.of (d2nA n) 1) ▷ SpinTL.of (d2nA n) s) ≫
          (α_ _ _ _).hom := by
        rw [← Category.assoc, ← Iso.comp_inv_eq]
        exact MonoidalCategory.associator_inv_naturality_left _ _ _
      rw [ha]
      simp only [associator_hom_eq_spin, associator_inv_eq_spin, Category.assoc,
        eqToHom_trans_assoc, eqToHom_trans]
    have hstep_w := congrArg (· ▷ SpinTL.of (d2nA n) s) hstep'
    simp only [MonoidalCategory.comp_whiskerRight, MonoidalCategory.eqToHom_whiskerRight] at hstep_w
    have heq_m : SpinTL.of (d2nA n) m = SpinTL.of (d2nA n) (m - s) ⊗ SpinTL.of (d2nA n) s :=
      SpinTL.ext (by simp only [SpinTL.tensorObj_len, SpinTL.len_of]; omega)
    have hmid : (jwD2n n (m - s) ▷ SpinTL.of (d2nA n) s) ≫ eqToHom heq_m.symm ≫
        eqToHom (SpinTL.ext (by simp only [SpinTL.tensorObj_len, SpinTL.len_of]; omega)) ≫
        (jwD2n n (m - (s + 1)) ▷ SpinTL.of (d2nA n) (s + 1)) ≫
        eqToHom (SpinTL.ext (by simp only [SpinTL.tensorObj_len, SpinTL.len_of]; omega)) =
        (jwD2n n (m - s) ▷ SpinTL.of (d2nA n) s) ≫ eqToHom heq_m.symm := by
      rw [hwr_split]
      have hc := congrArg (· ≫ eqToHom heq_m.symm) hstep_w
      simpa only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans] using hc
    calc
      jwD2n n m ≫ eqToHom _ ≫ (jwD2n n (m - (s + 1)) ▷ SpinTL.of (d2nA n) (s + 1)) ≫
          eqToHom _
          = (jwD2n n m ≫ eqToHom heq_m ≫ (jwD2n n (m - s) ▷ SpinTL.of (d2nA n) s) ≫
              eqToHom heq_m.symm) ≫
            eqToHom _ ≫ (jwD2n n (m - (s + 1)) ▷ SpinTL.of (d2nA n) (s + 1)) ≫ eqToHom _ := by
            rw [hprev]
      _ = jwD2n n m ≫ eqToHom heq_m ≫
            ((jwD2n n (m - s) ▷ SpinTL.of (d2nA n) s) ≫ eqToHom heq_m.symm ≫
            eqToHom _ ≫ (jwD2n n (m - (s + 1)) ▷ SpinTL.of (d2nA n) (s + 1)) ≫ eqToHom _) := by
            simp only [Category.assoc]
      _ = jwD2n n m ≫ eqToHom heq_m ≫ (jwD2n n (m - s) ▷ SpinTL.of (d2nA n) s) ≫
            eqToHom heq_m.symm := by
            rw [hmid]
      _ = jwD2n n m := hprev

/-- The pivotal isomorphism on `SpinTL A` is `(-1)^W.len • 𝟙 W`. -/
lemma pivotalIsoApp_hom_spinTL (A : ℂˣ) :
    ∀ (W : SpinTL A), (TauCeti.pivotalIsoApp W).hom = ((-1 : ℂ) ^ W.len) • 𝟙 W := by
  have h0 : (TauCeti.pivotalIsoApp (SpinTL.of A 0)).hom = 𝟙 (SpinTL.of A 0) := by
    -- `of A 0` is the monoidal unit `𝟙_ (SpinTL A)`
    change (TauCeti.pivotalIsoApp (𝟙_ (SpinTL A))).hom = 𝟙 (𝟙_ (SpinTL A))
    rw [TauCeti.pivotalIsoApp_unit_hom, SpinTL.doubleRightDualFunctor_ε_eq]
  have h1 : (TauCeti.pivotalIsoApp (SpinTL.of A 1)).hom = (-1 : ℂ) • 𝟙 (SpinTL.of A 1) := by
    have ht := SpinTL.balancedOfBraidedPivotal_twist_one A
    rw [TauCeti.balancedOfBraidedPivotal_twist_hom_app, SpinTL.drinfeldIso_one_inv,
      Linear.comp_smul] at ht
    have hcomp : (TauCeti.pivotalIsoApp (SpinTL.of A 1)).hom ≫ 𝟙 (SpinTL.of A 1) =
        (TauCeti.pivotalIsoApp (SpinTL.of A 1)).hom :=
      Category.comp_id ((TauCeti.pivotalIsoApp (SpinTL.of A 1)).hom : SpinTL.of A 1 ⟶ SpinTL.of A 1)
    rw [hcomp] at ht
    have hne : (-((A : ℂ) ^ 3)) ≠ 0 := neg_ne_zero.mpr (pow_ne_zero 3 A.ne_zero)
    have hc := congrArg ((-((A : ℂ) ^ 3))⁻¹ • ·) ht
    rw [smul_smul, smul_smul, inv_mul_cancel₀ hne, one_smul] at hc
    have hrat : (-((A : ℂ) ^ 3))⁻¹ * ((A : ℂ) ^ 3) = -1 := by
      rw [inv_neg, neg_mul, inv_mul_cancel₀ (pow_ne_zero 3 A.ne_zero)]
    rwa [hrat] at hc
  have hrec : ∀ k : ℕ,
      (TauCeti.pivotalIsoApp (SpinTL.of A k)).hom = ((-1 : ℂ) ^ k) • 𝟙 (SpinTL.of A k) := by
    intro k
    induction k with
    | zero => simpa using h0
    | succ k ih =>
      have heq : SpinTL.of A (k + 1) = SpinTL.of A k ⊗ SpinTL.of A 1 :=
        SpinTL.ext (by simp only [SpinTL.tensorObj_len, SpinTL.len_of])
      have hten := TauCeti.pivotalIsoApp_tensor_hom (SpinTL.of A k) (SpinTL.of A 1)
      rw [SpinTL.doubleRightDualFunctor_μ_eq] at hten
      have hten' : (TauCeti.pivotalIsoApp (SpinTL.of A k ⊗ SpinTL.of A 1)).hom =
          ((TauCeti.pivotalIsoApp (SpinTL.of A k)).hom : SpinTL.of A k ⟶ SpinTL.of A k) ⊗ₘ
          ((TauCeti.pivotalIsoApp (SpinTL.of A 1)).hom : SpinTL.of A 1 ⟶ SpinTL.of A 1) := by
        exact hten.trans (Category.comp_id
          (((TauCeti.pivotalIsoApp (SpinTL.of A k)).hom : SpinTL.of A k ⟶ SpinTL.of A k) ⊗ₘ
           ((TauCeti.pivotalIsoApp (SpinTL.of A 1)).hom : SpinTL.of A 1 ⟶ SpinTL.of A 1)))
      rw [ih, h1, tensorHom_def, MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul,
        Linear.smul_comp, Linear.comp_smul, id_whiskerRight, whiskerLeft_id, Category.comp_id,
        smul_smul, ← pow_succ] at hten'
      have hgen : ∀ {X Y : SpinTL A} (hXY : X = Y),
          (TauCeti.pivotalIsoApp Y).hom = ((-1 : ℂ) ^ (k + 1)) • 𝟙 Y →
          (TauCeti.pivotalIsoApp X).hom = ((-1 : ℂ) ^ (k + 1)) • 𝟙 X := by
        rintro X _ rfl h; exact h
      exact hgen heq hten'
  intro W
  have hW : W = SpinTL.of A W.len := SpinTL.ext rfl
  have hgen : ∀ {X Y : SpinTL A} (hXY : X = Y),
      (TauCeti.pivotalIsoApp Y).hom = ((-1 : ℂ) ^ Y.len) • 𝟙 Y →
      (TauCeti.pivotalIsoApp X).hom = ((-1 : ℂ) ^ X.len) • 𝟙 X := by
    rintro X _ rfl h; exact h
  exact hgen hW (hrec W.len)

private lemma rightPartialTrace_eq_nested_spinTL {A : ℂˣ} {X W : SpinTL A}
    (h : X ⊗ W ⟶ X ⊗ W) :
    SpinTL.rightPartialTrace h =
      ((-1 : ℂ) ^ W.len) •
        ((ρ_ X).inv ≫ X ◁ SpinTL.nestedCup A W ≫ (α_ X W W).inv ≫ h ▷ W ≫
          (α_ X W W).hom ≫ X ◁ SpinTL.nestedCap A W ≫ (ρ_ X).hom) := by
  rw [SpinTL.rightPartialTrace, TauCeti.pivotalExactPairing_evaluation, pivotalIsoApp_hom_spinTL]
  -- the evaluation is `((-1) ^ W.len • 𝟙 W) ▷ W ≫ nestedCap A W`
  change (ρ_ X).inv ≫ X ◁ SpinTL.nestedCup A W ≫ (α_ X W W).inv ≫ h ▷ W ≫
      (α_ X W W).hom ≫ X ◁ ((((-1 : ℂ) ^ W.len) • 𝟙 W) ▷ W ≫ SpinTL.nestedCap A W) ≫
      (ρ_ X).hom = _
  simp only [MonoidalLinear.smul_whiskerRight, id_whiskerRight, Linear.smul_comp,
    Category.id_comp, MonoidalLinear.whiskerLeft_smul, Linear.comp_smul]

/-- `r`-fold planar right partial trace of `jwD2n n m`:
`[m + 1 - r]_q • Tr_r(f^{(m)}) = [m + 1]_q • f^{(m - r)}`. -/
theorem nestedPartialTrace_jwD2n {n r m : ℕ} (hn : 2 ≤ n) (hm : m ≤ 4 * n - 3) (hr : r ≤ m) :
    qNum n (m + 1 - r) •
      (eqToHom (SpinTL.ext (by
          simp only [SpinTL.tensorObj_len, SpinTL.tensorUnit_len, SpinTL.len_of]; omega)) ≫
        (SpinTL.of (d2nA n) (m - r) ◁ SpinTL.nestedCup (d2nA n) (SpinTL.of (d2nA n) r)) ≫
        eqToHom (SpinTL.ext (by simp only [SpinTL.tensorObj_len, SpinTL.len_of]; omega)) ≫
        (jwD2n n m ▷ SpinTL.of (d2nA n) r) ≫
        eqToHom (SpinTL.ext (by simp only [SpinTL.tensorObj_len, SpinTL.len_of]; omega)) ≫
        (SpinTL.of (d2nA n) (m - r) ◁ SpinTL.nestedCap (d2nA n) (SpinTL.of (d2nA n) r)) ≫
        eqToHom (SpinTL.ext (by
          simp only [SpinTL.tensorObj_len, SpinTL.tensorUnit_len, SpinTL.len_of]; omega))) =
      qNum n (m + 1) • jwD2n n (m - r) := by
  have heq : SpinTL.of (d2nA n) (m - r) ⊗ SpinTL.of (d2nA n) r = SpinTL.of (d2nA n) m :=
    SpinTL.ext (by simp only [SpinTL.tensorObj_len, SpinTL.len_of]; omega)
  let h : SpinTL.of (d2nA n) (m - r) ⊗ SpinTL.of (d2nA n) r ⟶
      SpinTL.of (d2nA n) (m - r) ⊗ SpinTL.of (d2nA n) r :=
    eqToHom heq ≫ jwD2n n m ≫ eqToHom heq.symm
  have hpt_eq :
      eqToHom (SpinTL.ext (by
          simp only [SpinTL.tensorObj_len, SpinTL.tensorUnit_len, SpinTL.len_of]; omega)) ≫
        (SpinTL.of (d2nA n) (m - r) ◁ SpinTL.nestedCup (d2nA n) (SpinTL.of (d2nA n) r)) ≫
        eqToHom (SpinTL.ext (by simp only [SpinTL.tensorObj_len, SpinTL.len_of]; omega)) ≫
        (jwD2n n m ▷ SpinTL.of (d2nA n) r) ≫
        eqToHom (SpinTL.ext (by simp only [SpinTL.tensorObj_len, SpinTL.len_of]; omega)) ≫
        (SpinTL.of (d2nA n) (m - r) ◁ SpinTL.nestedCap (d2nA n) (SpinTL.of (d2nA n) r)) ≫
        eqToHom (SpinTL.ext (by
          simp only [SpinTL.tensorObj_len, SpinTL.tensorUnit_len, SpinTL.len_of]; omega)) =
      ((-1 : ℂ) ^ r) • SpinTL.rightPartialTrace h := by
    rw [rightPartialTrace_eq_nested_spinTL]
    simp only [SpinTL.len_of, smul_smul, ← pow_add, ← two_mul, pow_mul, neg_sq, one_pow, one_smul]
    dsimp only [h]
    simp only [MonoidalCategory.comp_whiskerRight, MonoidalCategory.eqToHom_whiskerRight,
      rightUnitor_inv_eq_spin, rightUnitor_hom_eq_spin, associator_inv_eq_spin,
      associator_hom_eq_spin, Category.assoc, eqToHom_trans_assoc]
  have habsL : (jwD2n n (m - r) ▷ SpinTL.of (d2nA n) r) ≫ h = h := by
    have hgen_cast : ∀ {a b : ℕ} (hab : a = b) (i : ℕ) (hi : i < a - 1),
        SpinTL.genAt (d2nA n) a ⟨i, hi⟩ ≫ eqToHom (congrArg (SpinTL.of (d2nA n)) hab) =
          eqToHom (congrArg (SpinTL.of (d2nA n)) hab) ≫
            SpinTL.genAt (d2nA n) b ⟨i, hab ▸ hi⟩ := by
      rintro a _ rfl i hi; simp
    have hmr : m - r + r = m := Nat.sub_add_cancel hr
    have h1 := jwD2n_whiskerRight_comp_of_genAt_eq_zero (m - r) r (by omega)
      (eqToHom (congrArg (SpinTL.of (d2nA n)) hmr) ≫ jwD2n n m) (fun i ↦ by
        rw [← Category.assoc, hgen_cast hmr i.val (by omega), Category.assoc,
          genAt_comp_jwD2n hm ⟨i.val, by omega⟩, Limits.comp_zero])
    dsimp only [h]
    have heq_l : SpinTL.of (d2nA n) (m - r) ⊗ SpinTL.of (d2nA n) r =
        SpinTL.of (d2nA n) (m - r + r) :=
      SpinTL.ext (by simp only [SpinTL.tensorObj_len, SpinTL.len_of])
    have hc := congrArg (fun x ↦ eqToHom heq_l ≫ x ≫ eqToHom heq.symm) h1
    simpa only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
      Category.id_comp, Category.comp_id] using hc
  have habsR : h ≫ (jwD2n n (m - r) ▷ SpinTL.of (d2nA n) r) = h := by
    dsimp only [h]
    have hc := congrArg (fun x ↦ eqToHom heq ≫ x ≫ eqToHom heq.symm)
      (jwD2n_comp_whiskerRight_jwD2n hm r hr)
    simpa only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
      Category.id_comp, Category.comp_id] using hc
  have hpt_abs : jwD2n n (m - r) ≫ SpinTL.rightPartialTrace h ≫ jwD2n n (m - r) =
      SpinTL.rightPartialTrace h := by
    rw [← SpinTL.rightPartialTrace_comp_whiskerRight,
      ← SpinTL.rightPartialTrace_whiskerRight_comp, habsR, habsL]
  obtain ⟨c, hc⟩ := jwD2n_comp_end_comp_jwD2n_eq_smul hn (by omega : m - r ≤ 4 * n - 3)
    (SpinTL.rightPartialTrace h)
  rw [hpt_abs] at hc
  have htr : TauCeti.rightTrace (SpinTL.rightPartialTrace h) = TauCeti.rightTrace h :=
    SpinTL.rightTrace_rightPartialTrace h
  have htr_h : TauCeti.rightTrace h =
      ((-1 : ℂ) ^ m * qNum n (m + 1)) • 𝟙 (𝟙_ (D2nSpinTL n)) := by
    have htr1 : TauCeti.rightTrace h = TauCeti.rightTrace (jwD2n n m) := by
      dsimp only [h]
      rw [TauCeti.rightTrace_comm]
      simp [Category.assoc]
    rw [htr1]
    have hp := planarTrace_jwD2n (n := n) (m := m) hm
    rw [planarTrace_def] at hp
    have hc1 := congrArg (((-1 : ℂ) ^ m) • ·) hp
    simp only [SpinTL.len_of, smul_smul, ← pow_add, ← two_mul, pow_mul, neg_sq, one_pow,
      one_smul] at hc1
    exact hc1
  have htr_rhs : TauCeti.rightTrace (SpinTL.rightPartialTrace h) =
      (c * ((-1 : ℂ) ^ (m - r) * qNum n (m - r + 1))) • 𝟙 (𝟙_ (D2nSpinTL n)) := by
    rw [hc, TauCeti.rightTrace_smul]
    have hp := planarTrace_jwD2n (n := n) (m := m - r) (by omega)
    rw [planarTrace_def] at hp
    have hc1 := congrArg (((-1 : ℂ) ^ (m - r)) • ·) hp
    simp only [SpinTL.len_of, smul_smul, ← pow_add, ← two_mul, pow_mul, neg_sq, one_pow,
      one_smul] at hc1
    rw [hc1, smul_smul]
  have hcoeff : c * ((-1 : ℂ) ^ (m - r) * qNum n (m - r + 1)) =
      (-1 : ℂ) ^ m * qNum n (m + 1) := by
    have heq0 := htr_rhs.symm.trans (htr.trans htr_h)
    have hval := congrArg (fun f : 𝟙_ (D2nSpinTL n) ⟶ 𝟙_ (D2nSpinTL n) ↦
      f.val Fin.elim0 Fin.elim0) heq0
    simpa [SpinTL.smul_val, SpinTL.id_val] using hval
  rw [hpt_eq, hc, smul_smul, smul_smul]
  congr 1
  have hpow : (-1 : ℂ) ^ (m - r) * (-1 : ℂ) ^ r = (-1 : ℂ) ^ m := by
    rw [← pow_add, Nat.sub_add_cancel hr]
  have hidx : m + 1 - r = m - r + 1 := by omega
  rw [hidx]
  have hstep : (-1 : ℂ) ^ (m - r) * (qNum n (m - r + 1) * ((-1 : ℂ) ^ r * c)) =
      (-1 : ℂ) ^ (m - r) * qNum n (m + 1) := by
    calc
      (-1 : ℂ) ^ (m - r) * (qNum n (m - r + 1) * ((-1 : ℂ) ^ r * c))
          = (-1 : ℂ) ^ r * (c * ((-1 : ℂ) ^ (m - r) * qNum n (m - r + 1))) := by ring
      _ = (-1 : ℂ) ^ r * ((-1 : ℂ) ^ m * qNum n (m + 1)) := by rw [hcoeff]
      _ = (-1 : ℂ) ^ (m - r) * (((-1 : ℂ) ^ r * (-1 : ℂ) ^ r) * qNum n (m + 1)) := by
            rw [← hpow]; ring
      _ = (-1 : ℂ) ^ (m - r) * qNum n (m + 1) := by
            rw [← pow_add, ← two_mul, pow_mul, neg_sq, one_pow, one_pow, one_mul]
  rw [mul_assoc]
  exact mul_left_cancel₀ (pow_ne_zero (m - r) (by norm_num : (-1 : ℂ) ≠ 0)) hstep

/-! ### Right adjoint mate of `genAt` and `jwD2n` -/

/-- In `D2nSpinTL n`, `genAt i` under right adjoint mate is `genAt (j - 2 - i)`. -/
lemma rightAdjointMate_genAt_d2n (n j : ℕ) (i : Fin (j - 1)) :
    (SpinTL.genAt (d2nA n) j i)ᘁ = SpinTL.genAt (d2nA n) j ⟨j - 2 - i.val, by omega⟩ := by
  have hgen_decomp : ∀ (a b : ℕ) (m : ℕ) (hm : m = a + 2 + b),
      SpinTL.genAt (d2nA n) m ⟨a, by omega⟩ =
        eqToHom (SpinTL.ext (by simp only [SpinTL.tensorObj_len, SpinTL.len_of]; omega)) ≫
          ((SpinTL.of (d2nA n) a ◁ SpinTL.gen2 (d2nA n)) ▷ SpinTL.of (d2nA n) b) ≫
        eqToHom (SpinTL.ext (by simp only [SpinTL.tensorObj_len, SpinTL.len_of]; omega)) := by
    intro a b m hm
    subst hm
    have h1 := cupAt_mul_capAt_eq_genAt_val (d2nA n) a b
    ext : 1
    -- the `ext` goal on `spHomMat` matrices
    change spHomMat (SpinTL.genAt (d2nA n) (a + 2 + b) ⟨a, by omega⟩) =
      spHomMat (eqToHom (SpinTL.ext (by simp only [SpinTL.tensorObj_len, SpinTL.len_of])) ≫
        ((SpinTL.of (d2nA n) a ◁ SpinTL.gen2 (d2nA n)) ▷ SpinTL.of (d2nA n) b) ≫
        eqToHom (SpinTL.ext (by simp only [SpinTL.tensorObj_len, SpinTL.len_of])))
    have hr : spHomMat (eqToHom (SpinTL.ext (by simp only [SpinTL.tensorObj_len, SpinTL.len_of])) ≫
        ((SpinTL.of (d2nA n) a ◁ SpinTL.gen2 (d2nA n)) ▷ SpinTL.of (d2nA n) b) ≫
        eqToHom (SpinTL.ext (by simp only [SpinTL.tensorObj_len, SpinTL.len_of]))) =
        SpinTL.matCast (rfl : a + 2 + b = a + 2 + b) *
          (SpinTL.cupAt ((d2nA n) ^ 2) a b * SpinTL.capAt ((d2nA n) ^ 2) a b) *
          SpinTL.matCast (rfl : a + 2 + b = a + 2 + b) := by
      dsimp only [spHomMat]
      rw [SpinTL.comp_val, SpinTL.comp_val, SpinTL.eqToHom_val, SpinTL.eqToHom_val,
        SpinTL.whiskerRight_val, SpinTL.whiskerLeft_val, SpinTL.gen2_def, SpinTL.comp_val,
        SpinTL.cup_val, SpinTL.cap_val, SpinTL.cupAt_def, SpinTL.capAt_def,
        SpinTL.matTensor_mul, SpinTL.matTensor_mul, Matrix.one_mul, Matrix.one_mul]
      rfl
    rw [hr, SpinTL.matCast_rfl, Matrix.one_mul, Matrix.mul_one]
    exact h1.symm
  have hgen2_mate : (SpinTL.gen2 (d2nA n))ᘁ = SpinTL.gen2 (d2nA n) := by
    rw [SpinTL.gen2_def, CategoryTheory.comp_rightAdjointMate, SpinTL.rightAdjointMate_cup,
      SpinTL.rightAdjointMate_cap]
  have hmate_eqToHom : ∀ {X Y : D2nSpinTL n} (h : X = Y), (eqToHom h)ᘁ = eqToHom h.symm := by
    intro X Y h; subst h; exact rightAdjointMate_id
  have hi : i = ⟨i.val, by omega⟩ := Fin.ext rfl
  rw [hi, hgen_decomp i.val (j - 2 - i.val) j (by omega),
    hgen_decomp (j - 2 - i.val) i.val j (by omega),
    CategoryTheory.comp_rightAdjointMate, CategoryTheory.comp_rightAdjointMate,
    hmate_eqToHom, hmate_eqToHom, rightAdjointMate_whiskerRight_d2n,
    rightAdjointMate_whiskerLeft_d2n, hgen2_mate]
  have ha : (SpinTL.of (d2nA n) (j - 2 - i.val) ◁ SpinTL.gen2 (d2nA n)) ▷ SpinTL.of (d2nA n) i.val =
      (α_ _ _ _).hom ≫
        (SpinTL.of (d2nA n) (j - 2 - i.val) ◁ (SpinTL.gen2 (d2nA n) ▷ SpinTL.of (d2nA n) i.val)) ≫
        (α_ _ _ _).inv := by
    rw [← Category.assoc, Iso.eq_comp_inv]
    exact MonoidalCategory.associator_naturality_middle _ _ _
  rw [ha]
  simp only [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_eqToHom,
    associator_hom_eq_spin, associator_inv_eq_spin, Category.assoc, eqToHom_trans_assoc,
    eqToHom_trans]

/-- Every Jones-Wenzl projection `jwD2n n j` (`j ≤ 4n - 3`) is fixed by 180-degree rotation
(right adjoint mate). -/
theorem rightAdjointMate_jwD2n {n j : ℕ} (hj : j ≤ 4 * n - 3) :
    (jwD2n n j)ᘁ = jwD2n n j := by
  let jm : SpinTL.of (d2nA n) j ⟶ SpinTL.of (d2nA n) j := (jwD2n n j)ᘁ
  change jm = jwD2n n j -- fold `(jwD2n n j)ᘁ` into `jm`
  have hgen_kill : ∀ i : Fin (j - 1), SpinTL.genAt (d2nA n) j i ≫ jm = 0 := by
    intro i
    have h1 := rightAdjointMate_genAt_d2n n j ⟨j - 2 - i.val, by omega⟩
    have hi : (⟨j - 2 - (j - 2 - i.val), by omega⟩ : Fin (j - 1)) = i := Fin.ext (by dsimp; omega)
    rw [hi] at h1
    have hcomp : (jwD2n n j ≫ SpinTL.genAt (d2nA n) j ⟨j - 2 - i.val, by omega⟩)ᘁ =
        (SpinTL.genAt (d2nA n) j ⟨j - 2 - i.val, by omega⟩)ᘁ ≫ jm :=
      CategoryTheory.comp_rightAdjointMate
    rw [← h1, ← hcomp, jwD2n_comp_genAt hj, SpinTL.rightAdjointMate_zero]
  have habs : jwD2n n j ≫ jm = jm := by
    have hj0 : j + 0 = j := Nat.add_zero j
    have hgen_cast : ∀ {a b : ℕ} (hab : a = b) (i : ℕ) (hi : i < a - 1),
        SpinTL.genAt (d2nA n) a ⟨i, hi⟩ ≫ eqToHom (congrArg (SpinTL.of (d2nA n)) hab) =
          eqToHom (congrArg (SpinTL.of (d2nA n)) hab) ≫
            SpinTL.genAt (d2nA n) b ⟨i, hab ▸ hi⟩ := by
      rintro a _ rfl i hi; simp
    have h := jwD2n_whiskerRight_comp_of_genAt_eq_zero j 0 hj
      (eqToHom (congrArg (SpinTL.of (d2nA n)) hj0) ≫ jm) (fun i ↦ by
        rw [← Category.assoc, hgen_cast hj0 i.val (by omega), Category.assoc, hgen_kill i,
          Limits.comp_zero])
    have h0 : SpinTL.of (d2nA n) 0 = 𝟙_ (D2nSpinTL n) := rfl
    have hwr : jwD2n n j ▷ SpinTL.of (d2nA n) 0 =
        eqToHom (SpinTL.ext (by simp only [SpinTL.tensorObj_len, SpinTL.len_of]; omega)) ≫
          jwD2n n j ≫
        eqToHom (SpinTL.ext (by simp only [SpinTL.tensorObj_len, SpinTL.len_of]; omega)) := by
      have h1 : jwD2n n j ▷ 𝟙_ (D2nSpinTL n) =
          (ρ_ (SpinTL.of (d2nA n) j)).hom ≫ jwD2n n j ≫ (ρ_ (SpinTL.of (d2nA n) j)).inv := by
        rw [← Category.assoc, Iso.eq_comp_inv]
        exact MonoidalCategory.rightUnitor_naturality (jwD2n n j)
      rw [whiskerRight_eq_of_eq_spin _ h0, h1, rightUnitor_hom_eq_spin, rightUnitor_inv_eq_spin]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
    rw [hwr] at h
    have hc := congrArg (eqToHom (congrArg (SpinTL.of (d2nA n)) hj0).symm ≫ ·) h
    simpa only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp] using hc
  have hmate := congrArg (fun f : SpinTL.of (d2nA n) j ⟶ SpinTL.of (d2nA n) j ↦ fᘁ) habs
  have hcomp : (jwD2n n j ≫ jm)ᘁ = (jmᘁ) ≫ (jwD2n n j)ᘁ := CategoryTheory.comp_rightAdjointMate
  have hdbl : jmᘁ = jwD2n n j := SpinTL.double_rightAdjointMate_eq (jwD2n n j)
  change (jwD2n n j ≫ jm)ᘁ = jmᘁ at hmate -- fold `(jwD2n n j)ᘁ` into `jm` in `hmate`
  rw [hcomp, hdbl] at hmate
  exact habs.symm.trans hmate

/-- Sliding `jwD2n n j` across `nestedCap`. -/
lemma jwD2n_comp_nestedCap {n j : ℕ} (hj : j ≤ 4 * n - 3) :
    (jwD2n n j ▷ SpinTL.of (d2nA n) j) ≫ SpinTL.nestedCap (d2nA n) (SpinTL.of (d2nA n) j) =
      (SpinTL.of (d2nA n) j ◁ jwD2n n j) ≫ SpinTL.nestedCap (d2nA n) (SpinTL.of (d2nA n) j) := by
  have h := CategoryTheory.rightAdjointMate_comp_evaluation (jwD2n n j)
  -- write the evaluation `ε_` on `of j` as `nestedCap` in `h`
  change ((jwD2n n j)ᘁ ▷ SpinTL.of (d2nA n) j) ≫ SpinTL.nestedCap (d2nA n) (SpinTL.of (d2nA n) j) =
    (SpinTL.of (d2nA n) j ◁ jwD2n n j) ≫ SpinTL.nestedCap (d2nA n) (SpinTL.of (d2nA n) j) at h
  rwa [rightAdjointMate_jwD2n hj] at h

/-- Sliding `jwD2n n j` across `nestedCup`. -/
lemma nestedCup_comp_jwD2n {n j : ℕ} (hj : j ≤ 4 * n - 3) :
    SpinTL.nestedCup (d2nA n) (SpinTL.of (d2nA n) j) ≫ (jwD2n n j ▷ SpinTL.of (d2nA n) j) =
      SpinTL.nestedCup (d2nA n) (SpinTL.of (d2nA n) j) ≫ (SpinTL.of (d2nA n) j ◁ jwD2n n j) := by
  have h := CategoryTheory.coevaluation_comp_rightAdjointMate (jwD2n n j)
  have h1 : (jwD2n n j)ᘁ = jwD2n n j := rightAdjointMate_jwD2n hj
  have h2 := congrArg
    (fun x : SpinTL.of (d2nA n) j ⟶ SpinTL.of (d2nA n) j ↦
      SpinTL.nestedCup (d2nA n) (SpinTL.of (d2nA n) j) ≫ (SpinTL.of (d2nA n) j ◁ x)) h1
  exact h.symm.trans h2

/-! ### `topCap`, `topCup`, and `topCup_comp_topCap` -/

/-- The cap morphism `k + r ⟶ k - r` pairing the middle `r` strands between `f^{(k)}` and `f^{(r)}`
where `k = 4n - 4`. -/
noncomputable def topCap (n r : ℕ) (hr : r ≤ 4 * n - 4) :
    SpinTL.of (d2nA n) (4 * n - 4) ⊗ SpinTL.of (d2nA n) r ⟶
      SpinTL.of (d2nA n) (4 * n - 4 - r) :=
  (jwD2n n (4 * n - 4) ⊗ₘ jwD2n n r) ≫
    eqToHom (SpinTL.ext (by simp only [SpinTL.tensorObj_len, SpinTL.len_of]; omega)) ≫
    (SpinTL.of (d2nA n) (4 * n - 4 - r) ◁ SpinTL.nestedCap (d2nA n) (SpinTL.of (d2nA n) r)) ≫
    eqToHom (SpinTL.ext (by
      simp only [SpinTL.tensorObj_len, SpinTL.tensorUnit_len, SpinTL.len_of]; omega)) ≫
    jwD2n n (4 * n - 4 - r)

lemma topCap_def (n r : ℕ) (hr : r ≤ 4 * n - 4) :
    topCap n r hr =
      (jwD2n n (4 * n - 4) ⊗ₘ jwD2n n r) ≫
        eqToHom (SpinTL.ext (by simp only [SpinTL.tensorObj_len, SpinTL.len_of]; omega)) ≫
        (SpinTL.of (d2nA n) (4 * n - 4 - r) ◁ SpinTL.nestedCap (d2nA n) (SpinTL.of (d2nA n) r)) ≫
        eqToHom (SpinTL.ext (by
          simp only [SpinTL.tensorObj_len, SpinTL.tensorUnit_len, SpinTL.len_of]; omega)) ≫
        jwD2n n (4 * n - 4 - r) := by rfl

/-- The cup morphism `k - r ⟶ k + r` inserting `r` nested cups with scalar `[r + 1]_q`. -/
noncomputable def topCup (n r : ℕ) (hr : r ≤ 4 * n - 4) :
    SpinTL.of (d2nA n) (4 * n - 4 - r) ⟶
      SpinTL.of (d2nA n) (4 * n - 4) ⊗ SpinTL.of (d2nA n) r :=
  qNum n (r + 1) •
    (jwD2n n (4 * n - 4 - r) ≫
      eqToHom (SpinTL.ext (by
        simp only [SpinTL.tensorObj_len, SpinTL.tensorUnit_len, SpinTL.len_of]; omega)) ≫
      (SpinTL.of (d2nA n) (4 * n - 4 - r) ◁ SpinTL.nestedCup (d2nA n) (SpinTL.of (d2nA n) r)) ≫
      eqToHom (SpinTL.ext (by simp only [SpinTL.tensorObj_len, SpinTL.len_of]; omega)) ≫
      (jwD2n n (4 * n - 4) ⊗ₘ jwD2n n r))

lemma topCup_def (n r : ℕ) (hr : r ≤ 4 * n - 4) :
    topCup n r hr =
      qNum n (r + 1) •
        (jwD2n n (4 * n - 4 - r) ≫
          eqToHom (SpinTL.ext (by
            simp only [SpinTL.tensorObj_len, SpinTL.tensorUnit_len, SpinTL.len_of]; omega)) ≫
          (SpinTL.of (d2nA n) (4 * n - 4 - r) ◁
            SpinTL.nestedCup (d2nA n) (SpinTL.of (d2nA n) r)) ≫
          eqToHom (SpinTL.ext (by simp only [SpinTL.tensorObj_len, SpinTL.len_of]; omega)) ≫
          (jwD2n n (4 * n - 4) ⊗ₘ jwD2n n r)) := by rfl

lemma topCap_comp_jwD2n {n r : ℕ} (hr : r ≤ 4 * n - 4) :
    topCap n r hr ≫ jwD2n n (4 * n - 4 - r) = topCap n r hr := by
  rw [topCap_def]
  simp only [Category.assoc, jwD2n_idem (n := n) (j := 4 * n - 4 - r) (by omega)]

lemma jwD2n_comp_topCup {n r : ℕ} (hr : r ≤ 4 * n - 4) :
    jwD2n n (4 * n - 4 - r) ≫ topCup n r hr = topCup n r hr := by
  rw [topCup_def]
  simp only [Linear.comp_smul, ← Category.assoc,
    jwD2n_idem (n := n) (j := 4 * n - 4 - r) (by omega)]

lemma jwD2n_tensor_comp_topCap {n r : ℕ} (hr : r ≤ 4 * n - 4) :
    (jwD2n n (4 * n - 4) ⊗ₘ jwD2n n r) ≫ topCap n r hr = topCap n r hr := by
  rw [topCap_def]
  simp only [← Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom,
    jwD2n_idem (n := n) (j := 4 * n - 4) (by omega), jwD2n_idem (n := n) (j := r) (by omega)]

lemma topCup_comp_jwD2n_tensor {n r : ℕ} (hr : r ≤ 4 * n - 4) :
    topCup n r hr ≫ (jwD2n n (4 * n - 4) ⊗ₘ jwD2n n r) = topCup n r hr := by
  rw [topCup_def]
  simp only [Linear.smul_comp, Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom,
    jwD2n_idem (n := n) (j := 4 * n - 4) (by omega), jwD2n_idem (n := n) (j := r) (by omega)]

/-- Right-side absorption of `jwD2n n r` on the right `r` strands of `jwD2n n m` (`r ≤ m`). -/
lemma jwD2n_comp_whiskerLeft_jwD2n {n r m : ℕ} (hm : m ≤ 4 * n - 3) (hr : r ≤ m) :
    eqToHom (SpinTL.ext (by simp only [SpinTL.tensorObj_len, SpinTL.len_of]; omega)) ≫
      (SpinTL.of (d2nA n) (m - r) ◁ jwD2n n r) ≫
      eqToHom (SpinTL.ext (by simp only [SpinTL.tensorObj_len, SpinTL.len_of]; omega)) ≫
      jwD2n n m = jwD2n n m := by
  have hmate_eqToHom : ∀ {X Y : D2nSpinTL n} (h : X = Y), (eqToHom h)ᘁ = eqToHom h.symm := by
    intro X Y h; subst h; exact rightAdjointMate_id
  have hR := jwD2n_comp_whiskerRight_jwD2n hm (m - r) (Nat.sub_le m r)
  have hmr : m - (m - r) = r := Nat.sub_sub_self hr
  have hR' : jwD2n n m ≫
      eqToHom (SpinTL.ext (by simp only [SpinTL.tensorObj_len, SpinTL.len_of]; omega)) ≫
      (jwD2n n r ▷ SpinTL.of (d2nA n) (m - r)) ≫
      eqToHom (SpinTL.ext (by simp only [SpinTL.tensorObj_len, SpinTL.len_of]; omega)) =
    jwD2n n m := by
    have hgen : ∀ {a b : ℕ} (hab : a = b) (_h1 : m = a + (m - r)),
        jwD2n n m ≫
          eqToHom (SpinTL.ext (by simp only [SpinTL.tensorObj_len, SpinTL.len_of]; omega)) ≫
          (jwD2n n a ▷ SpinTL.of (d2nA n) (m - r)) ≫
          eqToHom (SpinTL.ext (by simp only [SpinTL.tensorObj_len, SpinTL.len_of]; omega)) =
        jwD2n n m →
        jwD2n n m ≫
          eqToHom (SpinTL.ext (by simp only [SpinTL.tensorObj_len, SpinTL.len_of]; omega)) ≫
          (jwD2n n b ▷ SpinTL.of (d2nA n) (m - r)) ≫
          eqToHom (SpinTL.ext (by simp only [SpinTL.tensorObj_len, SpinTL.len_of]; omega)) =
        jwD2n n m := by
      rintro a _ rfl _ h; exact h
    exact hgen hmr (by omega) hR
  have hmate := congrArg (fun f : SpinTL.of (d2nA n) m ⟶ SpinTL.of (d2nA n) m ↦ fᘁ) hR'
  rw [CategoryTheory.comp_rightAdjointMate, CategoryTheory.comp_rightAdjointMate,
    CategoryTheory.comp_rightAdjointMate, hmate_eqToHom, hmate_eqToHom,
    rightAdjointMate_whiskerRight_d2n, rightAdjointMate_jwD2n hm,
    rightAdjointMate_jwD2n (by omega)] at hmate
  simpa only [Category.assoc, eqToHom_trans_assoc] using hmate

/-- `topCup n r ≫ topCap n r = jwD2n n (4n - 4 - r)` in `D2nSpinTL n`. -/
theorem topCup_comp_topCap {n r : ℕ} (hn : 2 ≤ n) (hr : r ≤ 4 * n - 4) :
    topCup n r hr ≫ topCap n r hr = jwD2n n (4 * n - 4 - r) := by
  unfold topCup topCap
  rw [Linear.smul_comp]
  simp only [Category.assoc]
  have hidem_kr : (jwD2n n (4 * n - 4) ⊗ₘ jwD2n n r) ≫ (jwD2n n (4 * n - 4) ⊗ₘ jwD2n n r) =
      jwD2n n (4 * n - 4) ⊗ₘ jwD2n n r := by
    rw [MonoidalCategory.tensorHom_comp_tensorHom, jwD2n_idem (by omega), jwD2n_idem (by omega)]
  have hkill_cup :
      (SpinTL.of (d2nA n) (4 * n - 4 - r) ◁ SpinTL.nestedCup (d2nA n) (SpinTL.of (d2nA n) r)) ≫
      eqToHom (SpinTL.ext (by simp only [SpinTL.tensorObj_len, SpinTL.len_of]; omega)) ≫
      (jwD2n n (4 * n - 4) ⊗ₘ jwD2n n r) =
      (SpinTL.of (d2nA n) (4 * n - 4 - r) ◁ SpinTL.nestedCup (d2nA n) (SpinTL.of (d2nA n) r)) ≫
      eqToHom (SpinTL.ext (by simp only [SpinTL.tensorObj_len, SpinTL.len_of]; omega)) ≫
      (jwD2n n (4 * n - 4) ▷ SpinTL.of (d2nA n) r) := by
    rw [tensorHom_def']
    have hslide := (nestedCup_comp_jwD2n (n := n) (j := r) (by omega)).symm
    have heq_kr : SpinTL.of (d2nA n) (4 * n - 4) =
        SpinTL.of (d2nA n) (4 * n - 4 - r) ⊗ SpinTL.of (d2nA n) r :=
      SpinTL.ext (by simp only [SpinTL.tensorObj_len, SpinTL.len_of]; omega)
    have hcomm :
        eqToHom (SpinTL.ext (by simp only [SpinTL.tensorObj_len, SpinTL.len_of]; omega)) ≫
        (SpinTL.of (d2nA n) (4 * n - 4) ◁ jwD2n n r) =
        (SpinTL.of (d2nA n) (4 * n - 4 - r) ◁ (SpinTL.of (d2nA n) r ◁ jwD2n n r)) ≫
        eqToHom (SpinTL.ext (by simp only [SpinTL.tensorObj_len, SpinTL.len_of]; omega)) := by
      rw [whiskerLeft_eq_of_eq_spin heq_kr (jwD2n n r)]
      have ha : (SpinTL.of (d2nA n) (4 * n - 4 - r) ⊗ SpinTL.of (d2nA n) r) ◁ jwD2n n r =
          (α_ _ _ _).hom ≫
            (SpinTL.of (d2nA n) (4 * n - 4 - r) ◁ (SpinTL.of (d2nA n) r ◁ jwD2n n r)) ≫
            (α_ _ _ _).inv := by
        rw [← Category.assoc, Iso.eq_comp_inv]
        exact MonoidalCategory.associator_naturality_right _ _ _
      rw [ha]
      simp only [associator_hom_eq_spin, associator_inv_eq_spin, Category.assoc,
        eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
    have hcomm2 :
        (SpinTL.of (d2nA n) (4 * n - 4 - r) ◁ (jwD2n n r ▷ SpinTL.of (d2nA n) r)) ≫
        eqToHom (SpinTL.ext (by simp only [SpinTL.tensorObj_len, SpinTL.len_of]; omega)) =
        eqToHom (SpinTL.ext (by simp only [SpinTL.tensorObj_len, SpinTL.len_of]; omega)) ≫
        ((eqToHom heq_kr ≫ (SpinTL.of (d2nA n) (4 * n - 4 - r) ◁ jwD2n n r) ≫
          eqToHom heq_kr.symm) ▷ SpinTL.of (d2nA n) r) := by
      simp only [MonoidalCategory.comp_whiskerRight, MonoidalCategory.eqToHom_whiskerRight]
      have ha : (SpinTL.of (d2nA n) (4 * n - 4 - r) ◁ jwD2n n r) ▷ SpinTL.of (d2nA n) r =
          (α_ _ _ _).hom ≫
            (SpinTL.of (d2nA n) (4 * n - 4 - r) ◁ (jwD2n n r ▷ SpinTL.of (d2nA n) r)) ≫
            (α_ _ _ _).inv := by
        rw [← Category.assoc, Iso.eq_comp_inv]
        exact MonoidalCategory.associator_naturality_middle _ _ _
      rw [ha]
      simp only [associator_hom_eq_spin, associator_inv_eq_spin, Category.assoc,
        eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
    calc
      (SpinTL.of (d2nA n) (4 * n - 4 - r) ◁ SpinTL.nestedCup (d2nA n) (SpinTL.of (d2nA n) r)) ≫
          eqToHom _ ≫ (SpinTL.of (d2nA n) (4 * n - 4) ◁ jwD2n n r) ≫
          (jwD2n n (4 * n - 4) ▷ SpinTL.of (d2nA n) r)
          = (SpinTL.of (d2nA n) (4 * n - 4 - r) ◁
              (SpinTL.nestedCup (d2nA n) (SpinTL.of (d2nA n) r) ≫
                (SpinTL.of (d2nA n) r ◁ jwD2n n r))) ≫
            eqToHom _ ≫ (jwD2n n (4 * n - 4) ▷ SpinTL.of (d2nA n) r) := by
            rw [← Category.assoc (eqToHom _), hcomm, MonoidalCategory.whiskerLeft_comp,
              Category.assoc, Category.assoc]
      _ = (SpinTL.of (d2nA n) (4 * n - 4 - r) ◁
              (SpinTL.nestedCup (d2nA n) (SpinTL.of (d2nA n) r) ≫
                (jwD2n n r ▷ SpinTL.of (d2nA n) r))) ≫
            eqToHom _ ≫ (jwD2n n (4 * n - 4) ▷ SpinTL.of (d2nA n) r) := by
            rw [hslide]
      _ = (SpinTL.of (d2nA n) (4 * n - 4 - r) ◁
              SpinTL.nestedCup (d2nA n) (SpinTL.of (d2nA n) r)) ≫
            eqToHom _ ≫
            (((eqToHom heq_kr ≫ (SpinTL.of (d2nA n) (4 * n - 4 - r) ◁ jwD2n n r) ≫
              eqToHom heq_kr.symm) ≫ jwD2n n (4 * n - 4)) ▷ SpinTL.of (d2nA n) r) := by
            rw [MonoidalCategory.whiskerLeft_comp, Category.assoc,
              ← Category.assoc (SpinTL.of (d2nA n) (4 * n - 4 - r) ◁ (jwD2n n r ▷ _)), hcomm2,
              Category.assoc, ← MonoidalCategory.comp_whiskerRight]
      _ = (SpinTL.of (d2nA n) (4 * n - 4 - r) ◁
              SpinTL.nestedCup (d2nA n) (SpinTL.of (d2nA n) r)) ≫
            eqToHom _ ≫ (jwD2n n (4 * n - 4) ▷ SpinTL.of (d2nA n) r) := by
            have habs := jwD2n_comp_whiskerLeft_jwD2n (n := n) (r := r) (m := 4 * n - 4)
              (by omega) hr
            simpa only [Category.assoc] using congrArg
              (fun x ↦ (SpinTL.of (d2nA n) (4 * n - 4 - r) ◁
                SpinTL.nestedCup (d2nA n) (SpinTL.of (d2nA n) r)) ≫
                eqToHom (SpinTL.ext (by simp only [SpinTL.tensorObj_len, SpinTL.len_of]; omega)) ≫
                (x ▷ SpinTL.of (d2nA n) r)) habs
  have hpt := nestedPartialTrace_jwD2n (n := n) (r := r) (m := 4 * n - 4) hn (by omega) hr
  have hsym : qNum n (4 * n - 4 + 1 - r) = qNum n (r + 1) := by
    have h1 := qNum_symm (n := n) (m := r + 1) hn (by omega)
    have hidx : 4 * n - 2 - (r + 1) = 4 * n - 4 + 1 - r := by omega
    rwa [hidx] at h1
  have htop : qNum n (4 * n - 4 + 1) = 1 := by
    have hidx : 4 * n - 4 + 1 = 4 * n - 3 := by omega
    rw [hidx, qNum_top_one hn]
  rw [hsym, htop, one_smul] at hpt
  have hmid :
      (SpinTL.of (d2nA n) (4 * n - 4 - r) ◁ SpinTL.nestedCup (d2nA n) (SpinTL.of (d2nA n) r)) ≫
      eqToHom (SpinTL.ext (by simp only [SpinTL.tensorObj_len, SpinTL.len_of]; omega)) ≫
      (jwD2n n (4 * n - 4) ⊗ₘ jwD2n n r) ≫ (jwD2n n (4 * n - 4) ⊗ₘ jwD2n n r) =
      (SpinTL.of (d2nA n) (4 * n - 4 - r) ◁ SpinTL.nestedCup (d2nA n) (SpinTL.of (d2nA n) r)) ≫
      eqToHom (SpinTL.ext (by simp only [SpinTL.tensorObj_len, SpinTL.len_of]; omega)) ≫
      (jwD2n n (4 * n - 4) ▷ SpinTL.of (d2nA n) r) := by
    rw [hidem_kr, hkill_cup]
  have hmid' := congrArg (fun x ↦
      jwD2n n (4 * n - 4 - r) ≫
      (qNum n (r + 1) • (eqToHom (SpinTL.ext (by
          simp only [SpinTL.tensorObj_len, SpinTL.tensorUnit_len, SpinTL.len_of]; omega)) ≫
        x ≫
        eqToHom (SpinTL.ext (by simp only [SpinTL.tensorObj_len, SpinTL.len_of]; omega)) ≫
        (SpinTL.of (d2nA n) (4 * n - 4 - r) ◁ SpinTL.nestedCap (d2nA n) (SpinTL.of (d2nA n) r)) ≫
        eqToHom (SpinTL.ext (by
          simp only [SpinTL.tensorObj_len, SpinTL.tensorUnit_len, SpinTL.len_of]; omega)))) ≫
      jwD2n n (4 * n - 4 - r)) hmid
  simp only [Linear.comp_smul, Linear.smul_comp, Category.assoc] at hmid'
  have hstep2 := congrArg (fun x ↦ jwD2n n (4 * n - 4 - r) ≫ x ≫ jwD2n n (4 * n - 4 - r)) hpt
  simp only [Linear.comp_smul, Linear.smul_comp, Category.assoc] at hstep2
  rw [hmid', hstep2, jwD2n_idem (by omega), jwD2n_idem (by omega)]

end Papers.arxiv_0808_0764
