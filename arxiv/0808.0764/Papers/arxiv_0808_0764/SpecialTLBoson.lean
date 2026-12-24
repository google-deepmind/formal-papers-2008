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

public import Papers.arxiv_0808_0764.SpecialTLTop
public import PaperLib.CategoryTheory.ModularTensorExtension.EnvelopeRibbon

import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Top Jones-Wenzl Boson Properties: Lemmas 2.4 and 2.6 (`lem:2f`, `lem:f-crossings`)

This module completes Section 2.3 (`sec:special-TL`) of Morrison, Peters, and Snyder,
*Skein theory for the $D_{2n}$ planar algebras* (`arXiv:0808.0764v4`), proving:

* `topCap_comp_topCup_quot`: isomorphism `f^{(4n-4)} ⊗ f^{(r)} ≅ f^{(4n-4-r)}` in `D2nTLQuot n`.
* `bosonCap`, `bosonCup`, `bosonCup_comp_bosonCap`: cap and cup pairing two `f^{(4n-4)}` strands.
* `jwQuot_top_reconnect`: **Lemma 2.4 (`lem:2f`)**, strands cabled by `f^{(4n-4)}` can be
  reconnected (`f^{(4n-4)} ⊗ f^{(4n-4)} = bosonCap ≫ bosonCup` in `D2nTLQuot n`).
* `jwQuot_top_undercrossing_eq_id`, `jwQuot_top_overcrossing_eq_id`: **Lemma 2.6
  (`lem:f-crossings`)**, overcrossings, undercrossings, and the 2-string identity cabled by
  `f^{(4n-4)}` are all equal in `D2nTLQuot n`.
* `jwQuot_top_doubleBraiding_one`: the double braiding of `f^{(4n-4)}` with a single strand
  is `-1` in `D2nTLQuot n`.
-/

public section

namespace Papers.arxiv_0808_0764

open CategoryTheory Category MonoidalCategory BraidedCategory
open TauCeti TauCeti.TemperleyLieb CategoryTheory.SpinTL
open scoped Matrix
open scoped PaperLib.CategoryTheory.MonoidalIdeal PaperLib.CategoryTheory.MonoidalQuotient

/-! ### Helper: Wenzl Splitting of `jwD2n n m ▷ 1` -/

private lemma nestedCap_one_eq_cap {A : ℂˣ} :
    SpinTL.nestedCap A (SpinTL.of A 1) =
      eqToHom (SpinTL.ext (by simp only [SpinTL.tensorObj_len, SpinTL.len_of])) ≫
        SpinTL.cap A := by
  ext : 1
  -- the `ext` goal: `nestedCapMat` vs `capMat` times a trivial `matCast`
  change SpinTL.nestedCapMat (A ^ 2) 1 = SpinTL.capMat (A ^ 2) * SpinTL.matCast (rfl : 2 = 2)
  rw [SpinTL.matCast_rfl, Matrix.mul_one]
  ext s t
  simp [SpinTL.nestedCapMat, SpinTL.capMat, Fin.rev]

private lemma nestedCup_one_eq_cup {A : ℂˣ} :
    SpinTL.nestedCup A (SpinTL.of A 1) =
      SpinTL.cup A ≫
        eqToHom (SpinTL.ext (by simp only [SpinTL.tensorObj_len, SpinTL.len_of])) := by
  ext : 1
  -- the `ext` goal: `nestedCupMat` vs a trivial `matCast` times `cupMat`
  change SpinTL.nestedCupMat (A ^ 2) 1 = SpinTL.matCast (rfl : 2 = 2) * SpinTL.cupMat (A ^ 2)
  rw [SpinTL.matCast_rfl, Matrix.one_mul]
  ext s t
  simp [SpinTL.nestedCupMat, SpinTL.cupMat, Fin.rev]

private lemma nestedCap_comp_nestedCup_one {A : ℂˣ} :
    SpinTL.nestedCap A (SpinTL.of A 1) ≫ SpinTL.nestedCup A (SpinTL.of A 1) =
      eqToHom (SpinTL.ext (by simp only [SpinTL.tensorObj_len, SpinTL.len_of])) ≫
        SpinTL.gen2 A ≫
      eqToHom (SpinTL.ext (by simp only [SpinTL.tensorObj_len, SpinTL.len_of])) := by
  have h1 := nestedCap_one_eq_cap (A := A)
  have h2 := nestedCup_one_eq_cup (A := A)
  rw [h1, h2, SpinTL.gen2_def]
  -- the rewritten goal, bracketed to expose `cap ≫ cup`
  change (eqToHom _ ≫ SpinTL.cap A) ≫ (SpinTL.cup A ≫ eqToHom _) =
    eqToHom _ ≫ (SpinTL.cap A ≫ SpinTL.cup A) ≫ eqToHom _
  simp only [Category.assoc]

/-- Upper summand `f^{(m+1)}` transported to `of m ⊗ of 1`. -/
private noncomputable def wenzlUp (n m : ℕ) :
    SpinTL.of (d2nA n) m ⊗ SpinTL.of (d2nA n) 1 ⟶
      SpinTL.of (d2nA n) m ⊗ SpinTL.of (d2nA n) 1 :=
  eqToHom (SpinTL.ext (by simp only [SpinTL.tensorObj_len, SpinTL.len_of])) ≫
    jwD2n n (m + 1) ≫
  eqToHom (SpinTL.ext (by simp only [SpinTL.tensorObj_len, SpinTL.len_of]))

/-- Lower-summand cap `of m ⊗ of 1 ⟶ of (m - 1)` for `1 ≤ m`. -/
private noncomputable def wenzlCap (n m : ℕ) (hm1 : 1 ≤ m) :
    SpinTL.of (d2nA n) m ⊗ SpinTL.of (d2nA n) 1 ⟶ SpinTL.of (d2nA n) (m - 1) :=
  (jwD2n n m ▷ SpinTL.of (d2nA n) 1) ≫
    eqToHom (SpinTL.ext (by simp only [SpinTL.tensorObj_len, SpinTL.len_of]; omega)) ≫
    (SpinTL.of (d2nA n) (m - 1) ◁ SpinTL.nestedCap (d2nA n) (SpinTL.of (d2nA n) 1)) ≫
    eqToHom (SpinTL.ext (by
      simp only [SpinTL.tensorObj_len, SpinTL.tensorUnit_len, SpinTL.len_of]; omega)) ≫
    jwD2n n (m - 1)

/-- Lower-summand cup `of (m - 1) ⟶ of m ⊗ of 1` for `1 ≤ m`. -/
private noncomputable def wenzlCup (n m : ℕ) (hm1 : 1 ≤ m) :
    SpinTL.of (d2nA n) (m - 1) ⟶ SpinTL.of (d2nA n) m ⊗ SpinTL.of (d2nA n) 1 :=
  (qNum n m * (qNum n (m + 1))⁻¹) •
    (jwD2n n (m - 1) ≫
      eqToHom (SpinTL.ext (by
        simp only [SpinTL.tensorObj_len, SpinTL.tensorUnit_len, SpinTL.len_of]; omega)) ≫
      (SpinTL.of (d2nA n) (m - 1) ◁ SpinTL.nestedCup (d2nA n) (SpinTL.of (d2nA n) 1)) ≫
      eqToHom (SpinTL.ext (by simp only [SpinTL.tensorObj_len, SpinTL.len_of]; omega)) ≫
      (jwD2n n m ▷ SpinTL.of (d2nA n) 1))

/-- Lower summand `wenzlCap ≫ wenzlCup` on `of m ⊗ of 1`. -/
private noncomputable def wenzlDown (n m : ℕ) (hm1 : 1 ≤ m) :
    SpinTL.of (d2nA n) m ⊗ SpinTL.of (d2nA n) 1 ⟶
      SpinTL.of (d2nA n) m ⊗ SpinTL.of (d2nA n) 1 :=
  wenzlCap n m hm1 ≫ wenzlCup n m hm1

private lemma wenzlCap_abs_jw {n m : ℕ} (hm1 : 1 ≤ m) (hm : m ≤ 4 * n - 3) :
    (jwD2n n m ▷ SpinTL.of (d2nA n) 1) ≫
      eqToHom (SpinTL.ext (by simp only [SpinTL.tensorObj_len, SpinTL.len_of]; omega)) ≫
      (SpinTL.of (d2nA n) (m - 1) ◁ SpinTL.nestedCap (d2nA n) (SpinTL.of (d2nA n) 1)) ≫
      eqToHom (SpinTL.ext (by
        simp only [SpinTL.tensorObj_len, SpinTL.tensorUnit_len, SpinTL.len_of]; omega)) ≫
      jwD2n n (m - 1) =
    (jwD2n n m ▷ SpinTL.of (d2nA n) 1) ≫
      eqToHom (SpinTL.ext (by simp only [SpinTL.tensorObj_len, SpinTL.len_of]; omega)) ≫
      (SpinTL.of (d2nA n) (m - 1) ◁ SpinTL.nestedCap (d2nA n) (SpinTL.of (d2nA n) 1)) ≫
      eqToHom (SpinTL.ext (by
        simp only [SpinTL.tensorObj_len, SpinTL.tensorUnit_len, SpinTL.len_of]; omega)) := by
  have hcomm :
      (SpinTL.of (d2nA n) (m - 1) ◁ SpinTL.nestedCap (d2nA n) (SpinTL.of (d2nA n) 1)) ≫
        eqToHom (SpinTL.ext (by
          simp only [SpinTL.tensorObj_len, SpinTL.tensorUnit_len, SpinTL.len_of]; omega)) ≫
        jwD2n n (m - 1) =
      (jwD2n n (m - 1) ▷ (SpinTL.of (d2nA n) 1 ⊗ SpinTL.of (d2nA n) 1)) ≫
        (SpinTL.of (d2nA n) (m - 1) ◁ SpinTL.nestedCap (d2nA n) (SpinTL.of (d2nA n) 1)) ≫
        eqToHom (SpinTL.ext (by
          simp only [SpinTL.tensorObj_len, SpinTL.tensorUnit_len, SpinTL.len_of]; omega)) := by
    have h2 : (jwD2n n (m - 1) ▷ (SpinTL.of (d2nA n) 1 ⊗ SpinTL.of (d2nA n) 1)) ≫
        (SpinTL.of (d2nA n) (m - 1) ◁ SpinTL.nestedCap (d2nA n) (SpinTL.of (d2nA n) 1)) =
        (SpinTL.of (d2nA n) (m - 1) ◁ SpinTL.nestedCap (d2nA n) (SpinTL.of (d2nA n) 1)) ≫
          (jwD2n n (m - 1) ▷ 𝟙_ (D2nSpinTL n)) :=
      (MonoidalCategory.whisker_exchange (jwD2n n (m - 1))
        (SpinTL.nestedCap (d2nA n) (SpinTL.of (d2nA n) 1))).symm
    have hru : jwD2n n (m - 1) ▷ 𝟙_ (D2nSpinTL n) =
        (ρ_ _).hom ≫ jwD2n n (m - 1) ≫ (ρ_ _).inv := by
      rw [← Category.assoc, Iso.eq_comp_inv]
      exact MonoidalCategory.rightUnitor_naturality _
    have heq_u : SpinTL.of (d2nA n) (m - 1) ⊗ 𝟙_ (D2nSpinTL n) = SpinTL.of (d2nA n) (m - 1) :=
      SpinTL.ext (by simp only [SpinTL.tensorObj_len, SpinTL.tensorUnit_len, SpinTL.len_of]; omega)
    have h2' := congrArg (· ≫ eqToHom heq_u) h2
    rw [Category.assoc, hru, rightUnitor_hom_eq_spin, rightUnitor_inv_eq_spin] at h2'
    simp only [Category.assoc, eqToHom_trans] at h2'
    have hr : eqToHom (rfl : SpinTL.of (d2nA n) (m - 1) = SpinTL.of (d2nA n) (m - 1)) =
        𝟙 (SpinTL.of (d2nA n) (m - 1)) := rfl
    rw [hr, Category.comp_id] at h2'
    exact h2'.symm
  have hstep := jwD2n_comp_whiskerRight_jwD2n (n := n) (m := m) hm 1 hm1
  have hstep_w := congrArg (· ▷ SpinTL.of (d2nA n) 1) hstep
  simp only [MonoidalCategory.comp_whiskerRight, MonoidalCategory.eqToHom_whiskerRight] at hstep_w
  have ha : jwD2n n (m - 1) ▷ (SpinTL.of (d2nA n) 1 ⊗ SpinTL.of (d2nA n) 1) =
      (α_ _ _ _).inv ≫ ((jwD2n n (m - 1) ▷ SpinTL.of (d2nA n) 1) ▷ SpinTL.of (d2nA n) 1) ≫
        (α_ _ _ _).hom := by
    rw [← Category.assoc, ← Iso.comp_inv_eq]
    exact MonoidalCategory.associator_inv_naturality_left _ _ _
  have heq_t : SpinTL.of (d2nA n) m ⊗ SpinTL.of (d2nA n) 1 =
      SpinTL.of (d2nA n) (m - 1) ⊗ SpinTL.of (d2nA n) 1 ⊗ SpinTL.of (d2nA n) 1 :=
    SpinTL.ext (by simp only [SpinTL.tensorObj_len, SpinTL.len_of]; omega)
  have habs_w : (jwD2n n m ▷ SpinTL.of (d2nA n) 1) ≫ eqToHom heq_t ≫
      (jwD2n n (m - 1) ▷ (SpinTL.of (d2nA n) 1 ⊗ SpinTL.of (d2nA n) 1)) =
    (jwD2n n m ▷ SpinTL.of (d2nA n) 1) ≫ eqToHom heq_t := by
    rw [ha]
    have hc := congrArg (· ≫ eqToHom heq_t) hstep_w
    simpa only [associator_hom_eq_spin, associator_inv_eq_spin, Category.assoc,
      eqToHom_trans_assoc, eqToHom_trans] using hc
  rw [hcomm, ← Category.assoc _ (jwD2n n (m - 1) ▷ _),
    ← Category.assoc (jwD2n n m ▷ _), habs_w, Category.assoc]

private lemma wenzlCup_abs_jw {n m : ℕ} (hm1 : 1 ≤ m) (hm : m ≤ 4 * n - 3) :
    jwD2n n (m - 1) ≫
      eqToHom (SpinTL.ext (by
        simp only [SpinTL.tensorObj_len, SpinTL.tensorUnit_len, SpinTL.len_of]; omega)) ≫
      (SpinTL.of (d2nA n) (m - 1) ◁ SpinTL.nestedCup (d2nA n) (SpinTL.of (d2nA n) 1)) ≫
      eqToHom (SpinTL.ext (by simp only [SpinTL.tensorObj_len, SpinTL.len_of]; omega)) ≫
      (jwD2n n m ▷ SpinTL.of (d2nA n) 1) =
    eqToHom (SpinTL.ext (by
        simp only [SpinTL.tensorObj_len, SpinTL.tensorUnit_len, SpinTL.len_of]; omega)) ≫
      (SpinTL.of (d2nA n) (m - 1) ◁ SpinTL.nestedCup (d2nA n) (SpinTL.of (d2nA n) 1)) ≫
      eqToHom (SpinTL.ext (by simp only [SpinTL.tensorObj_len, SpinTL.len_of]; omega)) ≫
      (jwD2n n m ▷ SpinTL.of (d2nA n) 1) := by
  have hcomm :
      jwD2n n (m - 1) ≫
        eqToHom (SpinTL.ext (by
          simp only [SpinTL.tensorObj_len, SpinTL.tensorUnit_len, SpinTL.len_of]; omega)) ≫
        (SpinTL.of (d2nA n) (m - 1) ◁ SpinTL.nestedCup (d2nA n) (SpinTL.of (d2nA n) 1)) =
      eqToHom (SpinTL.ext (by
          simp only [SpinTL.tensorObj_len, SpinTL.tensorUnit_len, SpinTL.len_of]; omega)) ≫
        (SpinTL.of (d2nA n) (m - 1) ◁ SpinTL.nestedCup (d2nA n) (SpinTL.of (d2nA n) 1)) ≫
        (jwD2n n (m - 1) ▷ (SpinTL.of (d2nA n) 1 ⊗ SpinTL.of (d2nA n) 1)) := by
    have h2 : (jwD2n n (m - 1) ▷ 𝟙_ (D2nSpinTL n)) ≫
        (SpinTL.of (d2nA n) (m - 1) ◁ SpinTL.nestedCup (d2nA n) (SpinTL.of (d2nA n) 1)) =
        (SpinTL.of (d2nA n) (m - 1) ◁ SpinTL.nestedCup (d2nA n) (SpinTL.of (d2nA n) 1)) ≫
          (jwD2n n (m - 1) ▷ (SpinTL.of (d2nA n) 1 ⊗ SpinTL.of (d2nA n) 1)) :=
      (MonoidalCategory.whisker_exchange (jwD2n n (m - 1))
        (SpinTL.nestedCup (d2nA n) (SpinTL.of (d2nA n) 1))).symm
    have hru : jwD2n n (m - 1) ▷ 𝟙_ (D2nSpinTL n) =
        (ρ_ _).hom ≫ jwD2n n (m - 1) ≫ (ρ_ _).inv := by
      rw [← Category.assoc, Iso.eq_comp_inv]
      exact MonoidalCategory.rightUnitor_naturality _
    rw [hru, rightUnitor_hom_eq_spin, rightUnitor_inv_eq_spin] at h2
    have heq_u : SpinTL.of (d2nA n) (m - 1) = SpinTL.of (d2nA n) (m - 1) ⊗ 𝟙_ (D2nSpinTL n) :=
      SpinTL.ext (by simp only [SpinTL.tensorObj_len, SpinTL.tensorUnit_len, SpinTL.len_of]; omega)
    have hc := congrArg (eqToHom heq_u ≫ ·) h2
    simp only [Category.assoc, eqToHom_trans_assoc] at hc
    have hr : eqToHom (rfl : SpinTL.of (d2nA n) (m - 1) = SpinTL.of (d2nA n) (m - 1)) =
        𝟙 (SpinTL.of (d2nA n) (m - 1)) := rfl
    rw [hr, Category.id_comp] at hc
    exact hc
  have hleft : eqToHom (SpinTL.ext (by simp only [SpinTL.tensorObj_len, SpinTL.len_of]; omega)) ≫
      (jwD2n n (m - 1) ▷ SpinTL.of (d2nA n) 1) ≫
      eqToHom (SpinTL.ext (by simp only [SpinTL.tensorObj_len, SpinTL.len_of]; omega)) ≫
      jwD2n n m = jwD2n n m := by
    have hgen : ∀ {a b : ℕ} (hab : a + 1 = b) (_hb : b ≤ 4 * n - 3),
        eqToHom (SpinTL.ext (by simp only [SpinTL.tensorObj_len, SpinTL.len_of]; omega)) ≫
          (jwD2n n a ▷ SpinTL.of (d2nA n) 1) ≫
          eqToHom (SpinTL.ext (by simp only [SpinTL.tensorObj_len, SpinTL.len_of]; omega)) ≫
          jwD2n n b = jwD2n n b := by
      rintro a _ rfl hb
      simpa [jwLeftD2n_def] using jwLeftD2n_comp_jwD2n (n := n) (m := a) hb
    exact hgen (by omega) hm
  have hleft_w := congrArg (· ▷ SpinTL.of (d2nA n) 1) hleft
  simp only [MonoidalCategory.comp_whiskerRight, MonoidalCategory.eqToHom_whiskerRight] at hleft_w
  have ha : jwD2n n (m - 1) ▷ (SpinTL.of (d2nA n) 1 ⊗ SpinTL.of (d2nA n) 1) =
      (α_ _ _ _).inv ≫ ((jwD2n n (m - 1) ▷ SpinTL.of (d2nA n) 1) ▷ SpinTL.of (d2nA n) 1) ≫
        (α_ _ _ _).hom := by
    rw [← Category.assoc, ← Iso.comp_inv_eq]
    exact MonoidalCategory.associator_inv_naturality_left _ _ _
  have heq_t : SpinTL.of (d2nA n) (m - 1) ⊗ SpinTL.of (d2nA n) 1 ⊗ SpinTL.of (d2nA n) 1 =
      SpinTL.of (d2nA n) m ⊗ SpinTL.of (d2nA n) 1 :=
    SpinTL.ext (by simp only [SpinTL.tensorObj_len, SpinTL.len_of]; omega)
  have habs_w : (jwD2n n (m - 1) ▷ (SpinTL.of (d2nA n) 1 ⊗ SpinTL.of (d2nA n) 1)) ≫
      eqToHom heq_t ≫ (jwD2n n m ▷ SpinTL.of (d2nA n) 1) =
    eqToHom heq_t ≫ (jwD2n n m ▷ SpinTL.of (d2nA n) 1) := by
    rw [ha]
    have hc := congrArg (eqToHom heq_t ≫ ·) hleft_w
    simpa only [associator_hom_eq_spin, associator_inv_eq_spin, Category.assoc,
      eqToHom_trans_assoc, eqToHom_refl, Category.id_comp] using hc
  have hstep1 := congrArg (· ≫ eqToHom heq_t ≫ (jwD2n n m ▷ SpinTL.of (d2nA n) 1)) hcomm
  simp only [Category.assoc] at hstep1 ⊢
  rw [hstep1, habs_w]

private lemma wenzlUp_add_wenzlDown {n m : ℕ} (hm1 : 1 ≤ m) (hm : m ≤ 4 * n - 4) :
    wenzlUp n m + wenzlDown n m hm1 = jwD2n n m ▷ SpinTL.of (d2nA n) 1 := by
  have hw := wenzl_relation_d2n (n := n) (m := m) hm1 hm
  have hne : qNum n (m + 1) ≠ 0 := qNum_ne_zero (by omega) (by omega)
  have hgen : SpinTL.genAt (d2nA n) (m + 1) ⟨m - 1, by omega⟩ =
      eqToHom (SpinTL.ext (by simp only [SpinTL.tensorObj_len, SpinTL.len_of]; omega)) ≫
        (SpinTL.of (d2nA n) (m - 1) ◁ SpinTL.nestedCap (d2nA n) (SpinTL.of (d2nA n) 1)) ≫
        (SpinTL.of (d2nA n) (m - 1) ◁ SpinTL.nestedCup (d2nA n) (SpinTL.of (d2nA n) 1)) ≫
      eqToHom (SpinTL.ext (by simp only [SpinTL.tensorObj_len, SpinTL.len_of]; omega)) := by
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, nestedCap_comp_nestedCup_one,
      MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp,
      MonoidalCategory.whiskerLeft_eqToHom, MonoidalCategory.whiskerLeft_eqToHom]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
    have h1 := cupAt_mul_capAt_eq_genAt_val (d2nA n) (m - 1) 0
    have hm' : m - 1 + 2 + 0 = m + 1 := by omega
    ext : 1
    have hl : spHomMat (SpinTL.genAt (d2nA n) (m + 1) ⟨m - 1, by omega⟩) =
        SpinTL.matCast hm' *
          (SpinTL.cupAt ((d2nA n) ^ 2) (m - 1) 0 * SpinTL.capAt ((d2nA n) ^ 2) (m - 1) 0) *
          SpinTL.matCast hm'.symm := by
      have hgen_cast : ∀ {a b : ℕ} (hab : a = b) (hb : m - 1 < b - 1),
          spHomMat (SpinTL.genAt (d2nA n) b ⟨m - 1, hb⟩) =
            SpinTL.matCast hab * spHomMat (SpinTL.genAt (d2nA n) a ⟨m - 1, hab ▸ hb⟩) *
              SpinTL.matCast hab.symm := by
        rintro a _ rfl hb; simp [SpinTL.matCast_rfl]
      rw [hgen_cast hm' (by omega), h1]
    -- write the LHS `.val` as `spHomMat`, matching `hl`
    change spHomMat (SpinTL.genAt (d2nA n) (m + 1) ⟨m - 1, by omega⟩) = _
    rw [hl]
    simp only [SpinTL.comp_val, SpinTL.eqToHom_val, SpinTL.whiskerLeft_val, SpinTL.gen2_def,
      SpinTL.cap_val, SpinTL.cup_val, SpinTL.cupAt_def, SpinTL.capAt_def,
      SpinTL.matTensor_rightUnitor, SpinTL.matTensor_mul, Matrix.mul_one, Matrix.mul_assoc]
    rfl
  have heq : SpinTL.of (d2nA n) m ⊗ SpinTL.of (d2nA n) 1 = SpinTL.of (d2nA n) (m + 1) :=
    SpinTL.ext (by simp only [SpinTL.tensorObj_len, SpinTL.len_of])
  have hdown_eq : wenzlDown n m hm1 =
      (qNum n m * (qNum n (m + 1))⁻¹) •
        (eqToHom heq ≫
          (jwLeftD2n n m ≫ SpinTL.genAt (d2nA n) (m + 1) ⟨m - 1, by omega⟩ ≫ jwLeftD2n n m) ≫
          eqToHom heq.symm) := by
    unfold wenzlDown wenzlCap wenzlCup
    rw [Linear.comp_smul]
    congr 1
    rw [wenzlCap_abs_jw hm1 (by omega), Category.assoc, Category.assoc, Category.assoc]
    rw [wenzlCup_abs_jw (n := n) (m := m) hm1 (by omega), hgen, jwLeftD2n_def]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.id_comp,
      Category.comp_id]
  have hconj := congrArg (fun x ↦ (qNum n (m + 1))⁻¹ • (eqToHom heq ≫ x ≫ eqToHom heq.symm)) hw
  simp only [Preadditive.comp_sub, Preadditive.sub_comp, Linear.comp_smul, Linear.smul_comp,
    smul_sub, smul_smul, inv_mul_cancel₀ hne, one_smul] at hconj
  have hleft_conj : eqToHom heq ≫ jwLeftD2n n m ≫ eqToHom heq.symm =
      jwD2n n m ▷ SpinTL.of (d2nA n) 1 := by
    rw [jwLeftD2n_def]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
      Category.id_comp, Category.comp_id]
  rw [hleft_conj, mul_comm (qNum n (m + 1))⁻¹ (qNum n m)] at hconj
  -- fold the conjugated `jwD2n n (m + 1)` in `hconj` into `wenzlUp`
  change wenzlUp n m = jwD2n n m ▷ SpinTL.of (d2nA n) 1 - _ at hconj
  rw [← hdown_eq] at hconj
  rw [hconj, sub_add_cancel]

private lemma wenzlCup_comp_wenzlCap {n m : ℕ} (hn : 2 ≤ n) (hm1 : 1 ≤ m) (hm : m ≤ 4 * n - 4) :
    wenzlCup n m hm1 ≫ wenzlCap n m hm1 = jwD2n n (m - 1) := by
  unfold wenzlCup wenzlCap
  rw [Linear.smul_comp]
  simp only [Category.assoc]
  have hidem : (jwD2n n m ▷ SpinTL.of (d2nA n) 1) ≫ (jwD2n n m ▷ SpinTL.of (d2nA n) 1) =
      jwD2n n m ▷ SpinTL.of (d2nA n) 1 := by
    rw [← MonoidalCategory.comp_whiskerRight, jwD2n_idem (by omega)]
  have hpt := nestedPartialTrace_jwD2n (n := n) (r := 1) (m := m) hn (by omega) hm1
  have hm_idx : m + 1 - 1 = m := by omega
  rw [hm_idx] at hpt
  have hne : qNum n (m + 1) ≠ 0 := qNum_ne_zero (by omega) (by omega)
  have hmid := congrArg (fun x ↦
    jwD2n n (m - 1) ≫
    ((qNum n m * (qNum n (m + 1))⁻¹) •
      (eqToHom (SpinTL.ext (by
          simp only [SpinTL.tensorObj_len, SpinTL.tensorUnit_len, SpinTL.len_of]; omega)) ≫
        (SpinTL.of (d2nA n) (m - 1) ◁ SpinTL.nestedCup (d2nA n) (SpinTL.of (d2nA n) 1)) ≫
        eqToHom (SpinTL.ext (by simp only [SpinTL.tensorObj_len, SpinTL.len_of]; omega)) ≫
        x ≫
        eqToHom (SpinTL.ext (by simp only [SpinTL.tensorObj_len, SpinTL.len_of]; omega)) ≫
        (SpinTL.of (d2nA n) (m - 1) ◁ SpinTL.nestedCap (d2nA n) (SpinTL.of (d2nA n) 1)) ≫
        eqToHom (SpinTL.ext (by
          simp only [SpinTL.tensorObj_len, SpinTL.tensorUnit_len, SpinTL.len_of]; omega)))) ≫
    jwD2n n (m - 1)) hidem
  simp only [Linear.comp_smul, Linear.smul_comp, Category.assoc] at hmid
  have hstep2 := congrArg (fun x ↦
    jwD2n n (m - 1) ≫ ((qNum n (m + 1))⁻¹ • x) ≫ jwD2n n (m - 1)) hpt
  simp only [Linear.comp_smul, Linear.smul_comp, smul_smul,
    mul_comm (qNum n (m + 1))⁻¹ (qNum n m), Category.assoc] at hstep2
  rw [hmid, hstep2, inv_mul_cancel₀ hne, one_smul, jwD2n_idem (by omega),
    jwD2n_idem (by omega)]

private lemma wenzlCap_comp_jw {n m : ℕ} (hm1 : 1 ≤ m) (hm : m ≤ 4 * n - 3) :
    wenzlCap n m hm1 ≫ jwD2n n (m - 1) = wenzlCap n m hm1 := by
  unfold wenzlCap
  simp only [Category.assoc, jwD2n_idem (n := n) (j := m - 1) (by omega)]

private lemma jw_comp_wenzlCup {n m : ℕ} (hm1 : 1 ≤ m) (hm : m ≤ 4 * n - 3) :
    jwD2n n (m - 1) ≫ wenzlCup n m hm1 = wenzlCup n m hm1 := by
  unfold wenzlCup
  simp only [Linear.comp_smul, ← Category.assoc, jwD2n_idem (n := n) (j := m - 1) (by omega)]

private lemma wenzlUp_comp_wenzlCap {n m : ℕ} (hn : 2 ≤ n) (hm1 : 1 ≤ m) (hm : m ≤ 4 * n - 4) :
    wenzlUp n m ≫ wenzlCap n m hm1 = 0 := by
  unfold wenzlUp wenzlCap
  have h0 := jwD2n_comp_hom_comp_jwD2n_eq_zero hn (by omega : m + 1 ≤ 4 * n - 3)
    (by omega : m - 1 ≤ 4 * n - 3) (by omega : m + 1 ≠ m - 1)
    (eqToHom (SpinTL.ext (by simp only [SpinTL.tensorObj_len, SpinTL.len_of])) ≫
      (jwD2n n m ▷ SpinTL.of (d2nA n) 1) ≫
      eqToHom (SpinTL.ext (by simp only [SpinTL.tensorObj_len, SpinTL.len_of]; omega)) ≫
      (SpinTL.of (d2nA n) (m - 1) ◁ SpinTL.nestedCap (d2nA n) (SpinTL.of (d2nA n) 1)) ≫
      eqToHom (SpinTL.ext (by
        simp only [SpinTL.tensorObj_len, SpinTL.tensorUnit_len, SpinTL.len_of]; omega)))
  simp only [Category.assoc] at h0 ⊢
  rw [h0, Limits.comp_zero]

private lemma wenzlCup_comp_wenzlUp {n m : ℕ} (hn : 2 ≤ n) (hm1 : 1 ≤ m) (hm : m ≤ 4 * n - 4) :
    wenzlCup n m hm1 ≫ wenzlUp n m = 0 := by
  unfold wenzlCup wenzlUp
  rw [Linear.smul_comp]
  have h0 := jwD2n_comp_hom_comp_jwD2n_eq_zero hn (by omega : m - 1 ≤ 4 * n - 3)
    (by omega : m + 1 ≤ 4 * n - 3) (by omega : m - 1 ≠ m + 1)
    (eqToHom (SpinTL.ext (by
        simp only [SpinTL.tensorObj_len, SpinTL.tensorUnit_len, SpinTL.len_of]; omega)) ≫
      (SpinTL.of (d2nA n) (m - 1) ◁ SpinTL.nestedCup (d2nA n) (SpinTL.of (d2nA n) 1)) ≫
      eqToHom (SpinTL.ext (by simp only [SpinTL.tensorObj_len, SpinTL.len_of]; omega)) ≫
      (jwD2n n m ▷ SpinTL.of (d2nA n) 1) ≫
      eqToHom (SpinTL.ext (by simp only [SpinTL.tensorObj_len, SpinTL.len_of])))
  have heq_m1 : SpinTL.of (d2nA n) (m + 1) = SpinTL.of (d2nA n) m ⊗ SpinTL.of (d2nA n) 1 :=
    SpinTL.ext (by simp only [SpinTL.tensorObj_len, SpinTL.len_of])
  have h0' := congrArg (· ≫ eqToHom heq_m1) h0
  simp only [Category.assoc, Limits.zero_comp] at h0' ⊢
  rw [h0', smul_zero]

private lemma rightTrace_jwD2n {n m : ℕ} (hm : m ≤ 4 * n - 3) :
    TauCeti.rightTrace (jwD2n n m) =
      ((-1 : ℂ) ^ m * qNum n (m + 1)) • 𝟙 (𝟙_ (D2nSpinTL n)) := by
  have hp := planarTrace_jwD2n (n := n) (m := m) hm
  rw [planarTrace_def] at hp
  have hc := congrArg (((-1 : ℂ) ^ m) • ·) hp
  simpa only [SpinTL.len_of, smul_smul, ← pow_add, ← two_mul, pow_mul, neg_sq, one_pow,
    one_smul] using hc

private lemma rightTrace_jwD2n_quot_ne_zero {n m : ℕ} (hn : 2 ≤ n) (hm : m ≤ 4 * n - 4) :
    (toD2nQuot n).map (TauCeti.rightTrace (jwD2n n m)) ≠ 0 := by
  intro h0
  have hmem :=
    ((SpinTL.negligibleIdeal (d2nA n)).toMorphismIdeal.quotientFunctor_map_eq_zero_iff).mp h0
  have htr0 := (SpinTL.mem_negligibleIdeal_hom.mp hmem) (𝟙 _)
  rw [Category.comp_id] at htr0
  have htr_unit :
      ∀ u : 𝟙_ (D2nSpinTL n) ⟶ 𝟙_ (D2nSpinTL n), TauCeti.rightTrace u = u :=
    fun u ↦ TauCeti.rightTrace_unit u
  rw [htr_unit, rightTrace_jwD2n (by omega)] at htr0
  have hval := congrArg (fun f : 𝟙_ (D2nSpinTL n) ⟶ 𝟙_ (D2nSpinTL n) ↦
    f.val Fin.elim0 Fin.elim0) htr0
  simp only [SpinTL.smul_val, SpinTL.id_val, SpinTL.zero_val, Matrix.smul_apply,
    Matrix.one_apply_eq, smul_eq_mul, mul_one, Matrix.zero_apply] at hval
  exact mul_ne_zero (pow_ne_zero m (by norm_num : (-1 : ℂ) ≠ 0))
    (qNum_ne_zero (by omega) (by omega)) hval

private lemma rightTrace_tensorHom_d2n {n : ℕ} {X Y : D2nSpinTL n} (f : X ⟶ X) (g : Y ⟶ Y) :
    TauCeti.rightTrace (f ⊗ₘ g) =
      (λ_ (𝟙_ (D2nSpinTL n))).inv ≫ (TauCeti.rightTrace f ⊗ₘ TauCeti.rightTrace g) ≫
        (λ_ (𝟙_ (D2nSpinTL n))).hom := by
  rw [← SpinTL.rightTrace_rightPartialTrace, SpinTL.rightPartialTrace_tensorHom]
  have h1 : TauCeti.rightTrace g =
      ((TauCeti.rightTrace g).val Fin.elim0 Fin.elim0) • 𝟙 (𝟙_ (D2nSpinTL n)) :=
    SpinTL.hom_unit_eq_smul_id _
  rw [h1]
  simp only [MonoidalLinear.whiskerLeft_smul, Linear.comp_smul, Linear.smul_comp, whiskerLeft_id,
    Category.id_comp, Iso.inv_hom_id, Category.comp_id, TauCeti.rightTrace_smul,
    tensorHom_def]
  have h2 : (λ_ (𝟙_ (D2nSpinTL n))).inv ≫
      (TauCeti.rightTrace f ▷ 𝟙_ (D2nSpinTL n)) ≫ (λ_ (𝟙_ (D2nSpinTL n))).hom =
      TauCeti.rightTrace f := by
    have hnat := MonoidalCategory.rightUnitor_naturality (TauCeti.rightTrace f)
    rw [← MonoidalCategory.unitors_equal] at hnat
    rw [hnat, Iso.inv_hom_id_assoc]
  rw [h2]

/-! ### `topCap_comp_topCup_quot`: `f^{(4n-4)} ⊗ f^{(r)} ≅ f^{(4n-4-r)}` in `D2nTLQuot n` -/

private lemma topCap_comp_topCup_quot_zero {n : ℕ} (hr : 0 ≤ 4 * n - 4) :
    (toD2nQuot n).map (topCap n 0 hr ≫ topCup n 0 hr) =
      (toD2nQuot n).map (jwD2n n (4 * n - 4) ⊗ₘ jwD2n n 0) := by
  rw [topCap_def, topCup_def]
  have h0 : SpinTL.of (d2nA n) 0 = 𝟙_ (D2nSpinTL n) := rfl
  have hcup0 : SpinTL.nestedCup (d2nA n) (SpinTL.of (d2nA n) 0) =
      eqToHom (SpinTL.ext (by simp)) := by
    ext : 1
    -- the `ext` goal: `nestedCupMat _ 0` vs the trivial `matCast`
    change SpinTL.nestedCupMat (d2nA n ^ 2) 0 = SpinTL.matCast (rfl : 0 = 0)
    rw [SpinTL.matCast_rfl]
    ext s t
    have hst : s = t := funext fun i ↦ Fin.elim0 i
    subst hst
    simp [SpinTL.nestedCupMat, Matrix.one_apply_eq]
  have hcap0 : SpinTL.nestedCap (d2nA n) (SpinTL.of (d2nA n) 0) =
      eqToHom (SpinTL.ext (by simp)) := by
    ext : 1
    -- the `ext` goal: `nestedCapMat _ 0` vs the trivial `matCast`
    change SpinTL.nestedCapMat (d2nA n ^ 2) 0 = SpinTL.matCast (rfl : 0 = 0)
    rw [SpinTL.matCast_rfl]
    ext s t
    have hst : s = t := funext fun i ↦ Fin.elim0 i
    subst hst
    simp [SpinTL.nestedCapMat, Matrix.one_apply_eq]
  simp only [Nat.sub_zero, jwD2n_zero, tensorHom_id, hcup0, hcap0,
    MonoidalCategory.whiskerLeft_eqToHom, Category.assoc, eqToHom_trans_assoc]
  have hwr : jwD2n n (4 * n - 4) ▷ SpinTL.of (d2nA n) 0 =
      eqToHom (SpinTL.ext (by simp only [SpinTL.tensorObj_len, SpinTL.len_of]; omega)) ≫
        jwD2n n (4 * n - 4) ≫
      eqToHom (SpinTL.ext (by simp only [SpinTL.tensorObj_len, SpinTL.len_of]; omega)) := by
    have h1 : jwD2n n (4 * n - 4) ▷ 𝟙_ (D2nSpinTL n) =
        (ρ_ _).hom ≫ jwD2n n (4 * n - 4) ≫ (ρ_ _).inv := by
      rw [← Category.assoc, Iso.eq_comp_inv]
      exact MonoidalCategory.rightUnitor_naturality _
    rw [whiskerRight_eq_of_eq_spin _ h0, h1, rightUnitor_hom_eq_spin, rightUnitor_inv_eq_spin]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
  rw [hwr]
  simp only [Nat.zero_add, qNum_one, one_smul, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp]
  have hi := jwD2n_idem (n := n) (j := 4 * n - 4) (by omega)
  simp only [← Category.assoc, hi]

private noncomputable def topStepIsoL (n r : ℕ) (hr : r ≤ 4 * n - 4) :
    SpinTL.of (d2nA n) (4 * n - 4) ⊗ SpinTL.of (d2nA n) (r + 1) ⟶
      SpinTL.of (d2nA n) (4 * n - 4 - r) ⊗ SpinTL.of (d2nA n) 1 :=
  (SpinTL.of (d2nA n) (4 * n - 4) ◁
      eqToHom (SpinTL.ext (by simp only [SpinTL.tensorObj_len, SpinTL.len_of]))) ≫
    (α_ (SpinTL.of (d2nA n) (4 * n - 4)) (SpinTL.of (d2nA n) r) (SpinTL.of (d2nA n) 1)).inv ≫
    (topCap n r hr ▷ SpinTL.of (d2nA n) 1)

private noncomputable def topStepIsoR (n r : ℕ) (hr : r ≤ 4 * n - 4) :
    SpinTL.of (d2nA n) (4 * n - 4 - r) ⊗ SpinTL.of (d2nA n) 1 ⟶
      SpinTL.of (d2nA n) (4 * n - 4) ⊗ SpinTL.of (d2nA n) (r + 1) :=
  (topCup n r hr ▷ SpinTL.of (d2nA n) 1) ≫
    (α_ (SpinTL.of (d2nA n) (4 * n - 4)) (SpinTL.of (d2nA n) r) (SpinTL.of (d2nA n) 1)).hom ≫
    (SpinTL.of (d2nA n) (4 * n - 4) ◁
      eqToHom (SpinTL.ext (by simp only [SpinTL.tensorObj_len, SpinTL.len_of])))

private noncomputable def topStepP (n r : ℕ) (hr : r ≤ 4 * n - 4) :
    SpinTL.of (d2nA n) (4 * n - 4 - r) ⊗ SpinTL.of (d2nA n) 1 ⟶
      SpinTL.of (d2nA n) (4 * n - 4 - r) ⊗ SpinTL.of (d2nA n) 1 :=
  topStepIsoR n r hr ≫ (jwD2n n (4 * n - 4) ⊗ₘ jwD2n n (r + 1)) ≫ topStepIsoL n r hr

private noncomputable def topStepQ (n r : ℕ) (hr : r + 1 ≤ 4 * n - 4) :
    SpinTL.of (d2nA n) (4 * n - 4 - r) ⊗ SpinTL.of (d2nA n) 1 ⟶
      SpinTL.of (d2nA n) (4 * n - 4 - r) ⊗ SpinTL.of (d2nA n) 1 :=
  topStepIsoR n r (by omega) ≫ topCap n (r + 1) hr ≫ topCup n (r + 1) hr ≫
    topStepIsoL n r (by omega)

private lemma topStepIsoL_comp_isoR {n r : ℕ} (hr : r ≤ 4 * n - 4)
    (ih : (toD2nQuot n).map (topCap n r hr ≫ topCup n r hr) =
      (toD2nQuot n).map (jwD2n n (4 * n - 4) ⊗ₘ jwD2n n r)) :
    (toD2nQuot n).map (topStepIsoL n r hr ≫ topStepIsoR n r hr) =
      (toD2nQuot n).map (jwD2n n (4 * n - 4) ⊗ₘ jwLeftD2n n r) := by
  let Q := toD2nQuot n
  let k := 4 * n - 4
  have heq_r1 : SpinTL.of (d2nA n) r ⊗ SpinTL.of (d2nA n) 1 = SpinTL.of (d2nA n) (r + 1) :=
    SpinTL.ext (by simp only [SpinTL.tensorObj_len, SpinTL.len_of])
  have hmid : Q.map ((topCap n r hr ▷ SpinTL.of (d2nA n) 1) ≫
      (topCup n r hr ▷ SpinTL.of (d2nA n) 1)) =
      Q.map ((jwD2n n k ⊗ₘ jwD2n n r) ▷ SpinTL.of (d2nA n) 1) := by
    rw [← MonoidalCategory.comp_whiskerRight]
    have h1 := congrArg (fun x ↦
      Functor.OplaxMonoidal.δ Q (SpinTL.of (d2nA n) k ⊗ SpinTL.of (d2nA n) r)
        (SpinTL.of (d2nA n) 1) ≫ (x ▷ Q.obj (SpinTL.of (d2nA n) 1)) ≫
      Functor.LaxMonoidal.μ Q (SpinTL.of (d2nA n) k ⊗ SpinTL.of (d2nA n) r)
        (SpinTL.of (d2nA n) 1)) ih
    have hmap_wr : ∀ (f : SpinTL.of (d2nA n) k ⊗ SpinTL.of (d2nA n) r ⟶
        SpinTL.of (d2nA n) k ⊗ SpinTL.of (d2nA n) r),
        Q.map (f ▷ SpinTL.of (d2nA n) 1) =
          Functor.OplaxMonoidal.δ Q _ _ ≫ (Q.map f ▷ Q.obj (SpinTL.of (d2nA n) 1)) ≫
            Functor.LaxMonoidal.μ Q _ _ := fun f ↦ by
      rw [Functor.Monoidal.map_whiskerRight]
    rw [hmap_wr, hmap_wr]
    exact h1
  have hcat : Q.map (topStepIsoL n r hr ≫ topStepIsoR n r hr) =
      Q.map ((SpinTL.of (d2nA n) k ◁ eqToHom heq_r1.symm) ≫
        (α_ _ _ _).inv ≫ ((jwD2n n k ⊗ₘ jwD2n n r) ▷ SpinTL.of (d2nA n) 1) ≫ (α_ _ _ _).hom ≫
        (SpinTL.of (d2nA n) k ◁ eqToHom heq_r1)) := by
    dsimp only [topStepIsoL, topStepIsoR]
    simp only [Functor.map_comp, Category.assoc]
    rw [← Category.assoc (Q.map (topCap n r _ ▷ _)), ← Functor.map_comp, hmid]
  rw [hcat]
  congr 1
  have ha_nat : (α_ (SpinTL.of (d2nA n) k) (SpinTL.of (d2nA n) r) (SpinTL.of (d2nA n) 1)).inv ≫
      ((jwD2n n k ⊗ₘ jwD2n n r) ▷ SpinTL.of (d2nA n) 1) ≫
      (α_ (SpinTL.of (d2nA n) k) (SpinTL.of (d2nA n) r) (SpinTL.of (d2nA n) 1)).hom =
      jwD2n n k ⊗ₘ (jwD2n n r ▷ SpinTL.of (d2nA n) 1) := by
    have h := MonoidalCategory.associator_inv_naturality (jwD2n n k) (jwD2n n r)
      (𝟙 (SpinTL.of (d2nA n) 1))
    simp only [tensorHom_id] at h
    have h' := congrArg (· ≫ (α_ _ _ _).hom) h
    simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id] using h'.symm
  have ha' := congrArg (fun z ↦
    (SpinTL.of (d2nA n) k ◁ eqToHom heq_r1.symm) ≫ z ≫
    (SpinTL.of (d2nA n) k ◁ eqToHom heq_r1)) ha_nat
  simp only [Category.assoc] at ha'
  rw [ha', jwLeftD2n_def, ← id_tensorHom, ← id_tensorHom,
    MonoidalCategory.tensorHom_comp_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom,
    Category.id_comp, Category.comp_id]

private lemma topStep_abs_LR_L {n r : ℕ} (hr : r + 1 ≤ 4 * n - 4)
    (hiso : (toD2nQuot n).map (topStepIsoL n r (by omega) ≫ topStepIsoR n r (by omega)) =
      (toD2nQuot n).map (jwD2n n (4 * n - 4) ⊗ₘ jwLeftD2n n r)) :
    (toD2nQuot n).map
        ((jwD2n n (4 * n - 4) ⊗ₘ jwD2n n (r + 1)) ≫
          topStepIsoL n r (by omega) ≫ topStepIsoR n r (by omega)) =
      (toD2nQuot n).map (jwD2n n (4 * n - 4) ⊗ₘ jwD2n n (r + 1)) := by
  rw [Functor.map_comp, hiso, ← Functor.map_comp,
    MonoidalCategory.tensorHom_comp_tensorHom, jwD2n_idem (by omega),
    jwD2n_comp_jwLeftD2n (by omega)]

private lemma topStep_abs_LR_R {n r : ℕ} (hr : r + 1 ≤ 4 * n - 4)
    (hiso : (toD2nQuot n).map (topStepIsoL n r (by omega) ≫ topStepIsoR n r (by omega)) =
      (toD2nQuot n).map (jwD2n n (4 * n - 4) ⊗ₘ jwLeftD2n n r)) :
    (toD2nQuot n).map
        (topStepIsoL n r (by omega) ≫ topStepIsoR n r (by omega) ≫
          (jwD2n n (4 * n - 4) ⊗ₘ jwD2n n (r + 1))) =
      (toD2nQuot n).map (jwD2n n (4 * n - 4) ⊗ₘ jwD2n n (r + 1)) := by
  rw [← Category.assoc, Functor.map_comp, hiso, ← Functor.map_comp,
    MonoidalCategory.tensorHom_comp_tensorHom, jwD2n_idem (by omega),
    jwLeftD2n_comp_jwD2n (by omega)]

private lemma topStepP_decomp {n r : ℕ} (hn : 2 ≤ n) (hr : r + 1 ≤ 4 * n - 4) :
    ∃ cUp cDown : ℂ,
      topStepP n r (by omega) =
        cUp • wenzlUp n (4 * n - 4 - r) +
        cDown • wenzlDown n (4 * n - 4 - r) (by omega) := by
  let m := 4 * n - 4 - r
  have hm1 : 1 ≤ m := by omega
  have hm_le : m ≤ 4 * n - 4 := by omega
  have heq_m1 : SpinTL.of (d2nA n) m ⊗ SpinTL.of (d2nA n) 1 = SpinTL.of (d2nA n) (m + 1) :=
    SpinTL.ext (by simp only [SpinTL.tensorObj_len, SpinTL.len_of])
  have hp_absL : (jwD2n n m ▷ SpinTL.of (d2nA n) 1) ≫ topStepP n r (by omega) =
      topStepP n r (by omega) := by
    dsimp only [topStepP, topStepIsoR]
    simp only [← Category.assoc]
    rw [← MonoidalCategory.comp_whiskerRight, jwD2n_comp_topCup (n := n) (r := r) (by omega)]
  have hp_absR : topStepP n r (by omega) ≫ (jwD2n n m ▷ SpinTL.of (d2nA n) 1) =
      topStepP n r (by omega) := by
    dsimp only [topStepP, topStepIsoL]
    simp only [Category.assoc]
    rw [← MonoidalCategory.comp_whiskerRight, topCap_comp_jwD2n (n := n) (r := r) (by omega)]
  have hUD : wenzlUp n m ≫ topStepP n r (by omega) ≫ wenzlDown n m hm1 = 0 := by
    unfold wenzlUp wenzlDown wenzlCap
    have h0 := jwD2n_comp_hom_comp_jwD2n_eq_zero hn (by omega : m + 1 ≤ 4 * n - 3)
      (by omega : m - 1 ≤ 4 * n - 3) (by omega : m + 1 ≠ m - 1)
      (eqToHom heq_m1.symm ≫ topStepP n r (by omega) ≫
        (jwD2n n m ▷ SpinTL.of (d2nA n) 1) ≫
        eqToHom (SpinTL.ext (by simp only [SpinTL.tensorObj_len, SpinTL.len_of]; omega)) ≫
        (SpinTL.of (d2nA n) (m - 1) ◁ SpinTL.nestedCap (d2nA n) (SpinTL.of (d2nA n) 1)) ≫
        eqToHom (SpinTL.ext (by
          simp only [SpinTL.tensorObj_len, SpinTL.tensorUnit_len, SpinTL.len_of]; omega)))
    have h0' := congrArg (fun x ↦ eqToHom heq_m1 ≫ x ≫ wenzlCup n m hm1) h0
    simpa only [Category.assoc, Limits.zero_comp, Limits.comp_zero] using h0'
  have hDU : wenzlDown n m hm1 ≫ topStepP n r (by omega) ≫ wenzlUp n m = 0 := by
    unfold wenzlDown wenzlCup wenzlUp
    rw [Linear.comp_smul, Linear.smul_comp]
    have h0 := jwD2n_comp_hom_comp_jwD2n_eq_zero hn (by omega : m - 1 ≤ 4 * n - 3)
      (by omega : m + 1 ≤ 4 * n - 3) (by omega : m - 1 ≠ m + 1)
      (eqToHom (SpinTL.ext (by
          simp only [SpinTL.tensorObj_len, SpinTL.tensorUnit_len, SpinTL.len_of]; omega)) ≫
        (SpinTL.of (d2nA n) (m - 1) ◁ SpinTL.nestedCup (d2nA n) (SpinTL.of (d2nA n) 1)) ≫
        eqToHom (SpinTL.ext (by simp only [SpinTL.tensorObj_len, SpinTL.len_of]; omega)) ≫
        (jwD2n n m ▷ SpinTL.of (d2nA n) 1) ≫ topStepP n r (by omega) ≫ eqToHom heq_m1)
    have h0' := congrArg (fun x ↦ wenzlCap n m hm1 ≫ x ≫ eqToHom heq_m1.symm) h0
    simp only [Category.assoc, Limits.zero_comp, Limits.comp_zero] at h0' ⊢
    rw [h0', smul_zero]
  obtain ⟨cUp, hcUp⟩ := jwD2n_comp_end_comp_jwD2n_eq_smul hn (by omega : m + 1 ≤ 4 * n - 3)
    (eqToHom heq_m1.symm ≫ topStepP n r (by omega) ≫ eqToHom heq_m1)
  have hUp_eq : wenzlUp n m ≫ topStepP n r (by omega) ≫ wenzlUp n m = cUp • wenzlUp n m := by
    unfold wenzlUp
    have hc := congrArg (fun x ↦ eqToHom heq_m1 ≫ x ≫ eqToHom heq_m1.symm) hcUp
    simpa only [Linear.comp_smul, Linear.smul_comp, Category.assoc] using hc
  obtain ⟨cDown, hcDown⟩ := jwD2n_comp_end_comp_jwD2n_eq_smul hn (by omega : m - 1 ≤ 4 * n - 3)
    (wenzlCup n m hm1 ≫ topStepP n r (by omega) ≫ wenzlCap n m hm1)
  have hDown_eq : wenzlDown n m hm1 ≫ topStepP n r (by omega) ≫ wenzlDown n m hm1 =
      cDown • wenzlDown n m hm1 := by
    have hcup_abs := jw_comp_wenzlCup (n := n) hm1 (by omega)
    have hcap_abs := wenzlCap_comp_jw (n := n) hm1 (by omega)
    simp only [Category.assoc] at hcDown
    rw [hcap_abs, ← Category.assoc (jwD2n n (m - 1)), hcup_abs] at hcDown
    have hc := congrArg (fun x ↦ wenzlCap n m hm1 ≫ x ≫ wenzlCup n m hm1) hcDown
    simpa only [wenzlDown, Linear.comp_smul, Linear.smul_comp, Category.assoc,
      hcap_abs, hcup_abs] using hc
  refine ⟨cUp, cDown, ?_⟩
  calc
    topStepP n r (by omega) = (jwD2n n m ▷ SpinTL.of (d2nA n) 1) ≫ topStepP n r (by omega) ≫
        (jwD2n n m ▷ SpinTL.of (d2nA n) 1) := by rw [hp_absR, hp_absL]
    _ = (wenzlUp n m + wenzlDown n m hm1) ≫ topStepP n r (by omega) ≫
        (wenzlUp n m + wenzlDown n m hm1) := by rw [wenzlUp_add_wenzlDown hm1 hm_le]
    _ = (wenzlUp n m ≫ topStepP n r (by omega) ≫ wenzlUp n m) +
        (wenzlUp n m ≫ topStepP n r (by omega) ≫ wenzlDown n m hm1) +
        ((wenzlDown n m hm1 ≫ topStepP n r (by omega) ≫ wenzlUp n m) +
          (wenzlDown n m hm1 ≫ topStepP n r (by omega) ≫ wenzlDown n m hm1)) := by
          simp only [Preadditive.add_comp, Preadditive.comp_add]; abel
    _ = cUp • wenzlUp n m + cDown • wenzlDown n m hm1 := by
          rw [hUp_eq, hUD, hDU, hDown_eq, add_zero, zero_add]

private lemma topStepQ_wenzl_absorb {n r : ℕ} (hn : 2 ≤ n) (hr : r + 1 ≤ 4 * n - 4) :
    wenzlUp n (4 * n - 4 - r) ≫ topStepQ n r hr = 0 ∧
      wenzlDown n (4 * n - 4 - r) (by omega) ≫ topStepQ n r hr = topStepQ n r hr ∧
      topStepQ n r hr ≫ wenzlDown n (4 * n - 4 - r) (by omega) = topStepQ n r hr := by
  let m := 4 * n - 4 - r
  have hm1 : 1 ≤ m := by omega
  have hm_le : m ≤ 4 * n - 4 := by omega
  have heq_m1 : SpinTL.of (d2nA n) m ⊗ SpinTL.of (d2nA n) 1 = SpinTL.of (d2nA n) (m + 1) :=
    SpinTL.ext (by simp only [SpinTL.tensorObj_len, SpinTL.len_of])
  have hq_kill_U : wenzlUp n m ≫ topStepQ n r hr = 0 := by
    dsimp only [topStepQ]; unfold wenzlUp; rw [topCap_def]
    have h0 := jwD2n_comp_hom_comp_jwD2n_eq_zero hn (by omega : m + 1 ≤ 4 * n - 3)
      (by omega : 4 * n - 4 - (r + 1) ≤ 4 * n - 3) (by omega : m + 1 ≠ 4 * n - 4 - (r + 1))
      (eqToHom heq_m1.symm ≫ topStepIsoR n r (by omega) ≫
        (jwD2n n (4 * n - 4) ⊗ₘ jwD2n n (r + 1)) ≫
        eqToHom (SpinTL.ext (by simp only [SpinTL.tensorObj_len, SpinTL.len_of]; omega)) ≫
        (SpinTL.of (d2nA n) (4 * n - 4 - (r + 1)) ◁
          SpinTL.nestedCap (d2nA n) (SpinTL.of (d2nA n) (r + 1))) ≫
        eqToHom (SpinTL.ext (by
          simp only [SpinTL.tensorObj_len, SpinTL.tensorUnit_len, SpinTL.len_of]; omega)))
    have h0' := congrArg (fun x ↦ eqToHom heq_m1 ≫ x ≫ topCup n (r + 1) hr ≫
      topStepIsoL n r (by omega)) h0
    simpa only [Category.assoc, Limits.zero_comp, Limits.comp_zero] using h0'
  have hq_absL : (jwD2n n m ▷ SpinTL.of (d2nA n) 1) ≫ topStepQ n r hr = topStepQ n r hr := by
    dsimp only [topStepQ, topStepIsoR]
    simp only [← Category.assoc]
    rw [← MonoidalCategory.comp_whiskerRight, jwD2n_comp_topCup (n := n) (r := r) (by omega)]
  have hq_absR : topStepQ n r hr ≫ (jwD2n n m ▷ SpinTL.of (d2nA n) 1) = topStepQ n r hr := by
    dsimp only [topStepQ, topStepIsoL]
    simp only [Category.assoc]
    rw [← MonoidalCategory.comp_whiskerRight, topCap_comp_jwD2n (n := n) (r := r) (by omega)]
  have hq_downL : wenzlDown n m hm1 ≫ topStepQ n r hr = topStepQ n r hr := by
    have h := congrArg (· ≫ topStepQ n r hr) (wenzlUp_add_wenzlDown hm1 hm_le)
    rw [Preadditive.add_comp, hq_kill_U, zero_add, hq_absL] at h
    exact h
  have hq_kill_UR : topStepQ n r hr ≫ wenzlUp n m = 0 := by
    dsimp only [topStepQ]; unfold wenzlUp; rw [topCup_def]
    simp only [Linear.comp_smul, Linear.smul_comp]
    have h0 := jwD2n_comp_hom_comp_jwD2n_eq_zero hn
      (by omega : 4 * n - 4 - (r + 1) ≤ 4 * n - 3) (by omega : m + 1 ≤ 4 * n - 3)
      (by omega : 4 * n - 4 - (r + 1) ≠ m + 1)
      (eqToHom (SpinTL.ext (by
          simp only [SpinTL.tensorObj_len, SpinTL.tensorUnit_len, SpinTL.len_of]; omega)) ≫
        (SpinTL.of (d2nA n) (4 * n - 4 - (r + 1)) ◁
          SpinTL.nestedCup (d2nA n) (SpinTL.of (d2nA n) (r + 1))) ≫
        eqToHom (SpinTL.ext (by simp only [SpinTL.tensorObj_len, SpinTL.len_of]; omega)) ≫
        (jwD2n n (4 * n - 4) ⊗ₘ jwD2n n (r + 1)) ≫
        topStepIsoL n r (by omega) ≫ eqToHom heq_m1)
    have h0' := congrArg (fun x ↦ topStepIsoR n r (by omega) ≫ topCap n (r + 1) hr ≫
      x ≫ eqToHom heq_m1.symm) h0
    simp only [Category.assoc, Limits.zero_comp, Limits.comp_zero] at h0' ⊢
    rw [h0', smul_zero]
  have hq_downR : topStepQ n r hr ≫ wenzlDown n m hm1 = topStepQ n r hr := by
    have h := congrArg (topStepQ n r hr ≫ ·) (wenzlUp_add_wenzlDown hm1 hm_le)
    rw [Preadditive.comp_add, hq_kill_UR, zero_add, hq_absR] at h
    exact h
  exact ⟨hq_kill_U, hq_downL, hq_downR⟩

private lemma topStepQ_rightTrace {n r : ℕ} (hn : 2 ≤ n) (hr : r + 1 ≤ 4 * n - 4)
    (habsL : (toD2nQuot n).map
        ((jwD2n n (4 * n - 4) ⊗ₘ jwD2n n (r + 1)) ≫
          topStepIsoL n r (by omega) ≫ topStepIsoR n r (by omega)) =
      (toD2nQuot n).map (jwD2n n (4 * n - 4) ⊗ₘ jwD2n n (r + 1))) :
    TauCeti.rightTrace ((toD2nQuot n).map (topStepQ n r hr)) =
      (toD2nQuot n).map (TauCeti.rightTrace (jwD2n n (4 * n - 4 - r - 1))) := by
  let Q := toD2nQuot n
  let k := 4 * n - 4
  let m := k - r
  have htc_R : topCup n (r + 1) hr ≫ (jwD2n n k ⊗ₘ jwD2n n (r + 1)) =
      topCup n (r + 1) hr := topCup_comp_jwD2n_tensor hr
  have hidx : 4 * n - 4 - (r + 1) = m - 1 := by omega
  have hjw_eq : Q.map (TauCeti.rightTrace (jwD2n n (4 * n - 4 - (r + 1)))) =
      Q.map (TauCeti.rightTrace (jwD2n n (m - 1))) := by
    rw [rightTrace_jwD2n (by omega), rightTrace_jwD2n (by omega), hidx]
  dsimp only [topStepQ]
  have hmid : Q.map (topCup n (r + 1) hr) ≫
      Q.map (topStepIsoL n r (by omega) ≫ topStepIsoR n r (by omega)) ≫
      Q.map (topCap n (r + 1) hr) = Q.map (jwD2n n (4 * n - 4 - (r + 1))) := by
    have hstep1 : Q.map (topCup n (r + 1) hr) ≫
        Q.map (topStepIsoL n r (by omega) ≫ topStepIsoR n r (by omega)) =
        Q.map (topCup n (r + 1) hr) := by
      rw [← htc_R, Functor.map_comp, Category.assoc, ← Functor.map_comp, habsL,
        ← Functor.map_comp, htc_R]
    rw [← Category.assoc, hstep1, ← Functor.map_comp, topCup_comp_topCap hn hr]
  have hcyc1 : TauCeti.rightTrace (Q.map (topStepIsoR n r (by omega) ≫ topCap n (r + 1) hr ≫
      topCup n (r + 1) hr ≫ topStepIsoL n r (by omega))) =
      TauCeti.rightTrace (Q.map (topCup n (r + 1) hr ≫ topStepIsoL n r (by omega)) ≫
        Q.map (topStepIsoR n r (by omega) ≫ topCap n (r + 1) hr)) := by
    have h := TauCeti.rightTrace_comm
      (Q.map (topStepIsoR n r (by omega) ≫ topCap n (r + 1) hr))
      (Q.map (topCup n (r + 1) hr ≫ topStepIsoL n r (by omega)))
    simpa only [← Functor.map_comp, Category.assoc] using h
  have h1 : Q.map (topCup n (r + 1) hr ≫ topStepIsoL n r (by omega)) ≫
      Q.map (topStepIsoR n r (by omega) ≫ topCap n (r + 1) hr) =
      Q.map (jwD2n n (4 * n - 4 - (r + 1))) := by
    simpa only [Functor.map_comp, Category.assoc] using hmid
  rw [hcyc1, h1, PaperLib.CategoryTheory.MonoidalQuotient.rightTrace_toMonoidalQuotient_map,
    hjw_eq]

private lemma topStepP_rightTrace {n r : ℕ} (hn : 2 ≤ n) (hr : r + 1 ≤ 4 * n - 4)
    (habsL : (toD2nQuot n).map
        ((jwD2n n (4 * n - 4) ⊗ₘ jwD2n n (r + 1)) ≫
          topStepIsoL n r (by omega) ≫ topStepIsoR n r (by omega)) =
      (toD2nQuot n).map (jwD2n n (4 * n - 4) ⊗ₘ jwD2n n (r + 1))) :
    TauCeti.rightTrace ((toD2nQuot n).map (topStepP n r (by omega))) =
      (toD2nQuot n).map (TauCeti.rightTrace (jwD2n n (4 * n - 4 - r - 1))) := by
  let Q := toD2nQuot n
  let k := 4 * n - 4
  let m := k - r
  dsimp only [topStepP]
  have hcyc : TauCeti.rightTrace (Q.map (topStepIsoR n r (by omega) ≫
      (jwD2n n k ⊗ₘ jwD2n n (r + 1)) ≫ topStepIsoL n r (by omega))) =
      TauCeti.rightTrace (Q.map ((jwD2n n k ⊗ₘ jwD2n n (r + 1)) ≫
        topStepIsoL n r (by omega) ≫ topStepIsoR n r (by omega))) := by
    have h := TauCeti.rightTrace_comm (Q.map (topStepIsoR n r (by omega)))
      (Q.map ((jwD2n n k ⊗ₘ jwD2n n (r + 1)) ≫ topStepIsoL n r (by omega)))
    simpa only [← Functor.map_comp, Category.assoc] using h
  rw [hcyc, habsL,
    PaperLib.CategoryTheory.MonoidalQuotient.rightTrace_toMonoidalQuotient_map]
  congr 1
  rw [rightTrace_tensorHom_d2n, rightTrace_jwD2n (by omega), rightTrace_jwD2n (by omega),
    rightTrace_jwD2n (by omega)]
  simp only [tensorHom_def, MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul,
    Linear.smul_comp, Linear.comp_smul, id_whiskerRight, whiskerLeft_id, Category.id_comp,
    Iso.inv_hom_id, smul_smul]
  congr 1
  have hk1 : qNum n (k + 1) = 1 := by
    have h43 : k + 1 = 4 * n - 3 := by omega
    rw [h43, qNum_top_one hn]
  have hsym : qNum n (r + 2) = qNum n (m - 1 + 1) := by
    have h1 := qNum_symm (n := n) (m := r + 2) hn (by omega)
    have hidx : 4 * n - 2 - (r + 2) = m - 1 + 1 := by omega
    rw [hidx] at h1
    exact h1.symm
  have hpar : (-1 : ℂ) ^ k * (-1 : ℂ) ^ (r + 1) = (-1 : ℂ) ^ (m - 1) := by
    have h2 : k + (r + 1) = (m - 1) + 2 * (r + 1) := by omega
    rw [← pow_add, h2, pow_add, pow_mul, neg_sq, one_pow, one_pow, mul_one]
  calc
    (-1 : ℂ) ^ (r + 1) * qNum n (r + 1 + 1) * ((-1 : ℂ) ^ k * qNum n (k + 1))
        = ((-1 : ℂ) ^ k * (-1 : ℂ) ^ (r + 1)) * qNum n (k + 1) * qNum n (r + 2) := by ring
    _ = (-1 : ℂ) ^ (m - 1) * qNum n (m - 1 + 1) := by rw [hpar, hk1, hsym, mul_one]

private lemma topStepP_eq_wenzlDown_quot {n r : ℕ} (hn : 2 ≤ n) (hr : r + 1 ≤ 4 * n - 4)
    (habsL : (toD2nQuot n).map
        ((jwD2n n (4 * n - 4) ⊗ₘ jwD2n n (r + 1)) ≫
          topStepIsoL n r (by omega) ≫ topStepIsoR n r (by omega)) =
      (toD2nQuot n).map (jwD2n n (4 * n - 4) ⊗ₘ jwD2n n (r + 1))) :
    (toD2nQuot n).map (topStepP n r (by omega)) =
      (toD2nQuot n).map (wenzlDown n (4 * n - 4 - r) (by omega)) := by
  let Q := toD2nQuot n
  let k := 4 * n - 4
  let m := k - r
  have hm1 : 1 ≤ m := by omega
  have hm_le : m ≤ 4 * n - 4 := by omega
  obtain ⟨cUp, cDown, hp_decomp⟩ := topStepP_decomp hn hr
  obtain ⟨hq_kill_U, hq_downL, _⟩ := topStepQ_wenzl_absorb hn hr
  have htr_q := topStepQ_rightTrace hn hr habsL
  have htr_p := topStepP_rightTrace hn hr habsL
  have hq_abs_pL : Q.map (topStepP n r (by omega) ≫ topStepQ n r hr) =
      Q.map (topStepQ n r hr) := by
    have htc_L : (jwD2n n k ⊗ₘ jwD2n n (r + 1)) ≫ topCap n (r + 1) hr =
        topCap n (r + 1) hr := jwD2n_tensor_comp_topCap hr
    dsimp only [topStepP, topStepQ]
    have h1 : Q.map ((topStepIsoR n r (by omega) ≫ (jwD2n n k ⊗ₘ jwD2n n (r + 1)) ≫
        topStepIsoL n r (by omega)) ≫
        topStepIsoR n r (by omega) ≫ topCap n (r + 1) hr ≫ topCup n (r + 1) hr ≫
        topStepIsoL n r (by omega)) =
        Q.map (topStepIsoR n r (by omega)) ≫
          Q.map ((jwD2n n k ⊗ₘ jwD2n n (r + 1)) ≫
            topStepIsoL n r (by omega) ≫ topStepIsoR n r (by omega)) ≫
          Q.map (topCap n (r + 1) hr ≫ topCup n (r + 1) hr ≫ topStepIsoL n r (by omega)) := by
      simp only [Functor.map_comp, Category.assoc]
    rw [h1, habsL, ← Functor.map_comp, ← Functor.map_comp]
    congr 1
    rw [← Category.assoc (jwD2n n k ⊗ₘ jwD2n n (r + 1)), htc_L]
  have hq_ne : Q.map (topStepQ n r hr) ≠ 0 := by
    intro h0
    rw [h0, TauCeti.rightTrace_zero] at htr_q
    exact rightTrace_jwD2n_quot_ne_zero hn (by omega) htr_q.symm
  have hcDown1 : cDown = 1 := by
    have h1 : Q.map (topStepP n r (by omega) ≫ topStepQ n r hr) =
        cDown • Q.map (topStepQ n r hr) := by
      rw [hp_decomp, Preadditive.add_comp, Linear.smul_comp, Linear.smul_comp,
        hq_kill_U, smul_zero, zero_add, hq_downL, Functor.map_smul]
    rw [hq_abs_pL] at h1
    have h2 : (cDown - 1) • Q.map (topStepQ n r hr) = 0 := by
      rw [sub_smul, one_smul, ← h1, sub_self]
    rcases smul_eq_zero.mp h2 with hsub | h0
    · exact sub_eq_zero.mp hsub
    · exact absurd h0 hq_ne
  have htr_down : TauCeti.rightTrace (wenzlDown n m hm1) =
      TauCeti.rightTrace (jwD2n n (m - 1)) := by
    unfold wenzlDown
    rw [TauCeti.rightTrace_comm, wenzlCup_comp_wenzlCap hn hm1 hm_le]
  have htr_up : TauCeti.rightTrace (wenzlUp n m) = TauCeti.rightTrace (jwD2n n (m + 1)) := by
    unfold wenzlUp
    rw [TauCeti.rightTrace_comm]
    simp [Category.assoc]
  have hp_q : Q.map (topStepP n r (by omega)) =
      cUp • Q.map (wenzlUp n m) + Q.map (wenzlDown n m hm1) := by
    rw [hp_decomp, hcDown1, one_smul, Functor.map_add, Functor.map_smul]
  by_cases hr0 : r = 0
  · have hm_top : m + 1 = 4 * n - 3 := by omega
    have htop_z : Q.map (wenzlUp n m) = 0 := by
      unfold wenzlUp
      have hgen : ∀ {a b : ℕ} (hab : a = b), Q.map (jwD2n n b) = 0 → Q.map (jwD2n n a) = 0 := by
        rintro a _ rfl h; exact h
      have hz_top : Q.map (jwD2n n (4 * n - 3)) = 0 := by
        simpa only [jwQuot_def] using jwQuot_top_eq_zero hn
      have hz : Q.map (jwD2n n (m + 1)) = 0 := hgen hm_top hz_top
      simp only [Functor.map_comp, hz, Limits.zero_comp, Limits.comp_zero]
    rw [hp_q, htop_z, smul_zero, zero_add]
  · have htr_eq := congrArg TauCeti.rightTrace hp_q
    rw [htr_p, TauCeti.rightTrace_add, TauCeti.rightTrace_smul] at htr_eq
    have hu : TauCeti.rightTrace (Q.map (wenzlUp n m)) =
        Q.map (TauCeti.rightTrace (jwD2n n (m + 1))) := by
      rw [PaperLib.CategoryTheory.MonoidalQuotient.rightTrace_toMonoidalQuotient_map, htr_up]
    have hd' : TauCeti.rightTrace (Q.map (wenzlDown n m hm1)) =
        Q.map (TauCeti.rightTrace (jwD2n n (m - 1))) := by
      rw [PaperLib.CategoryTheory.MonoidalQuotient.rightTrace_toMonoidalQuotient_map, htr_down]
    rw [hu, hd'] at htr_eq
    have hzero : cUp • Q.map (TauCeti.rightTrace (jwD2n n (m + 1))) = 0 := by
      have h := congrArg (· - Q.map (TauCeti.rightTrace (jwD2n n (m - 1)))) htr_eq
      dsimp only [Q, m, k] at h ⊢
      simpa only [sub_self, add_sub_cancel_right] using h.symm
    rcases smul_eq_zero.mp hzero with hc0 | htr0
    · rw [hp_q, hc0, zero_smul, zero_add]
    · exact absurd htr0 (rightTrace_jwD2n_quot_ne_zero hn (by omega))

private lemma topStepQ_eq_wenzlDown_quot {n r : ℕ} (hn : 2 ≤ n) (hr : r + 1 ≤ 4 * n - 4)
    (habsL : (toD2nQuot n).map
        ((jwD2n n (4 * n - 4) ⊗ₘ jwD2n n (r + 1)) ≫
          topStepIsoL n r (by omega) ≫ topStepIsoR n r (by omega)) =
      (toD2nQuot n).map (jwD2n n (4 * n - 4) ⊗ₘ jwD2n n (r + 1))) :
    (toD2nQuot n).map (topStepQ n r hr) =
      (toD2nQuot n).map (wenzlDown n (4 * n - 4 - r) (by omega)) := by
  let Q := toD2nQuot n
  let m := 4 * n - 4 - r
  have hm1 : 1 ≤ m := by omega
  have hm_le : m ≤ 4 * n - 4 := by omega
  obtain ⟨_, hq_downL, hq_downR⟩ := topStepQ_wenzl_absorb hn hr
  have htr_q := topStepQ_rightTrace hn hr habsL
  have htr_down : TauCeti.rightTrace (wenzlDown n m hm1) =
      TauCeti.rightTrace (jwD2n n (m - 1)) := by
    unfold wenzlDown
    rw [TauCeti.rightTrace_comm, wenzlCup_comp_wenzlCap hn hm1 hm_le]
  obtain ⟨d, hd⟩ := jwD2n_comp_end_comp_jwD2n_eq_smul hn (by omega : m - 1 ≤ 4 * n - 3)
    (wenzlCup n m hm1 ≫ topStepQ n r hr ≫ wenzlCap n m hm1)
  have hcup_abs := jw_comp_wenzlCup (n := n) hm1 (by omega)
  have hcap_abs := wenzlCap_comp_jw (n := n) hm1 (by omega)
  simp only [Category.assoc] at hd
  rw [hcap_abs, ← Category.assoc (jwD2n n (m - 1)), hcup_abs] at hd
  have hq_sc : topStepQ n r hr = d • wenzlDown n m hm1 := by
    have hc := congrArg (fun x ↦ wenzlCap n m hm1 ≫ x ≫ wenzlCup n m hm1) hd
    simp only [Linear.comp_smul, Linear.smul_comp, Category.assoc, hcup_abs] at hc
    have hrew : wenzlCap n m hm1 ≫ wenzlCup n m hm1 ≫ topStepQ n r hr ≫ wenzlCap n m hm1 ≫
        wenzlCup n m hm1 = wenzlDown n m hm1 ≫ topStepQ n r hr ≫ wenzlDown n m hm1 := by
      unfold wenzlDown; simp only [Category.assoc]
    rw [hrew, hq_downR, hq_downL] at hc
    exact hc
  have hq_sc_q : Q.map (topStepQ n r hr) = d • Q.map (wenzlDown n m hm1) := by
    rw [hq_sc, Functor.map_smul]
  have htr_d := congrArg TauCeti.rightTrace hq_sc_q
  rw [htr_q, TauCeti.rightTrace_smul,
    PaperLib.CategoryTheory.MonoidalQuotient.rightTrace_toMonoidalQuotient_map,
    htr_down] at htr_d
  have hsub : (d - 1) • Q.map (TauCeti.rightTrace (jwD2n n (m - 1))) = 0 := by
    rw [sub_smul, one_smul, ← htr_d, sub_self]
  rcases smul_eq_zero.mp hsub with hd1 | htr0
  · rw [hq_sc_q, sub_eq_zero.mp hd1, one_smul]
  · exact absurd htr0 (rightTrace_jwD2n_quot_ne_zero hn (by omega))

/-- In `D2nTLQuot n`, `topCap n r ≫ topCup n r = jwQuot n (4n - 4) ⊗ₘ jwQuot n r` for all
`r ≤ 4n - 4`. Proved by induction on `r` using the Wenzl splitting, Schur's lemma, and trace. -/
theorem topCap_comp_topCup_quot {n : ℕ} (hn : 2 ≤ n) :
    ∀ r : ℕ, (hr : r ≤ 4 * n - 4) →
      (toD2nQuot n).map (topCap n r hr ≫ topCup n r hr) =
        (toD2nQuot n).map (jwD2n n (4 * n - 4) ⊗ₘ jwD2n n r)
  | 0, hr => topCap_comp_topCup_quot_zero hr
  | r + 1, hr => by
    let Q := toD2nQuot n
    let k := 4 * n - 4
    have ih := topCap_comp_topCup_quot hn r (by omega)
    have hiso_LR := topStepIsoL_comp_isoR (by omega) ih
    have habs_LR_L := topStep_abs_LR_L hr hiso_LR
    have habs_LR_R := topStep_abs_LR_R hr hiso_LR
    have hp_eq_down := topStepP_eq_wenzlDown_quot hn hr habs_LR_L
    have hq_eq_down := topStepQ_eq_wenzlDown_quot hn hr habs_LR_L
    have hconj_eq := congrArg
      (fun x ↦ Q.map (topStepIsoL n r (by omega)) ≫ x ≫ Q.map (topStepIsoR n r (by omega)))
      (hq_eq_down.trans hp_eq_down.symm)
    have htc_L : (jwD2n n k ⊗ₘ jwD2n n (r + 1)) ≫ topCap n (r + 1) hr = topCap n (r + 1) hr :=
      jwD2n_tensor_comp_topCap hr
    have htc_R : topCup n (r + 1) hr ≫ (jwD2n n k ⊗ₘ jwD2n n (r + 1)) = topCup n (r + 1) hr :=
      topCup_comp_jwD2n_tensor hr
    have hlhs : Q.map (topStepIsoL n r (by omega)) ≫ Q.map (topStepQ n r hr) ≫
        Q.map (topStepIsoR n r (by omega)) =
        Q.map (topCap n (r + 1) hr ≫ topCup n (r + 1) hr) := by
      dsimp only [topStepQ]
      have h1 : Q.map (topStepIsoL n r (by omega)) ≫
          Q.map (topStepIsoR n r (by omega) ≫ topCap n (r + 1) hr ≫ topCup n (r + 1) hr ≫
            topStepIsoL n r (by omega)) ≫
          Q.map (topStepIsoR n r (by omega)) =
          Q.map (topStepIsoL n r (by omega) ≫ topStepIsoR n r (by omega) ≫
              (jwD2n n k ⊗ₘ jwD2n n (r + 1))) ≫
            Q.map (topCap n (r + 1) hr) ≫ Q.map (topCup n (r + 1) hr) ≫
            Q.map ((jwD2n n k ⊗ₘ jwD2n n (r + 1)) ≫
              topStepIsoL n r (by omega) ≫ topStepIsoR n r (by omega)) := by
        conv_lhs => rw [← htc_L, ← htc_R]
        simp only [Functor.map_comp, Category.assoc]
      rw [h1, habs_LR_R, habs_LR_L, ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp]
      congr 1
      rw [← Category.assoc (jwD2n n k ⊗ₘ jwD2n n (r + 1)), htc_L,
        ← Category.assoc (topCap n (r + 1) hr), Category.assoc (topCap n (r + 1) hr), htc_R]
    have hrhs : Q.map (topStepIsoL n r (by omega)) ≫ Q.map (topStepP n r (by omega)) ≫
        Q.map (topStepIsoR n r (by omega)) =
        Q.map (jwD2n n k ⊗ₘ jwD2n n (r + 1)) := by
      dsimp only [topStepP]
      have h1 : Q.map (topStepIsoL n r (by omega)) ≫
          Q.map (topStepIsoR n r (by omega) ≫ (jwD2n n k ⊗ₘ jwD2n n (r + 1)) ≫
            topStepIsoL n r (by omega)) ≫
          Q.map (topStepIsoR n r (by omega)) =
          Q.map (topStepIsoL n r (by omega) ≫ topStepIsoR n r (by omega) ≫
              (jwD2n n k ⊗ₘ jwD2n n (r + 1))) ≫
            Q.map (topStepIsoL n r (by omega) ≫ topStepIsoR n r (by omega)) := by
        simp only [Functor.map_comp, Category.assoc]
      rw [h1, habs_LR_R, ← Functor.map_comp]
      exact habs_LR_L
    rw [← hlhs, ← hrhs]
    exact hconj_eq

/-! ### Lemma 2.4 (`lem:2f`): Reconnection of `f^{(4n-4)}` strands -/

/-- The boson cap `f^{(4n-4)} ⊗ f^{(4n-4)} ⟶ 𝟙` in `D2nTLQuot n`. -/
noncomputable def bosonCap (n : ℕ) :
    (toD2nQuot n).obj (SpinTL.of (d2nA n) (4 * n - 4) ⊗ SpinTL.of (d2nA n) (4 * n - 4)) ⟶
      (toD2nQuot n).obj (𝟙_ (D2nSpinTL n)) :=
  (toD2nQuot n).map
    ((jwD2n n (4 * n - 4) ⊗ₘ jwD2n n (4 * n - 4)) ≫
      SpinTL.nestedCap (d2nA n) (SpinTL.of (d2nA n) (4 * n - 4)))

lemma bosonCap_def (n : ℕ) :
    bosonCap n = (toD2nQuot n).map
      ((jwD2n n (4 * n - 4) ⊗ₘ jwD2n n (4 * n - 4)) ≫
        SpinTL.nestedCap (d2nA n) (SpinTL.of (d2nA n) (4 * n - 4))) := by rfl

/-- The boson cup `𝟙 ⟶ f^{(4n-4)} ⊗ f^{(4n-4)}` in `D2nTLQuot n`. -/
noncomputable def bosonCup (n : ℕ) :
    (toD2nQuot n).obj (𝟙_ (D2nSpinTL n)) ⟶
      (toD2nQuot n).obj (SpinTL.of (d2nA n) (4 * n - 4) ⊗ SpinTL.of (d2nA n) (4 * n - 4)) :=
  (toD2nQuot n).map
    (SpinTL.nestedCup (d2nA n) (SpinTL.of (d2nA n) (4 * n - 4)) ≫
      (jwD2n n (4 * n - 4) ⊗ₘ jwD2n n (4 * n - 4)))

lemma bosonCup_def (n : ℕ) :
    bosonCup n = (toD2nQuot n).map
      (SpinTL.nestedCup (d2nA n) (SpinTL.of (d2nA n) (4 * n - 4)) ≫
        (jwD2n n (4 * n - 4) ⊗ₘ jwD2n n (4 * n - 4))) := by rfl

private lemma topCap_top_eq (n : ℕ) :
    topCap n (4 * n - 4) le_rfl =
      (jwD2n n (4 * n - 4) ⊗ₘ jwD2n n (4 * n - 4)) ≫
        SpinTL.nestedCap (d2nA n) (SpinTL.of (d2nA n) (4 * n - 4)) ≫
        eqToHom (SpinTL.ext (by simp only [SpinTL.tensorUnit_len, SpinTL.len_of]; omega)) := by
  rw [topCap_def]
  have hsub : 4 * n - 4 - (4 * n - 4) = 0 := Nat.sub_self _
  have hjw0 : jwD2n n (4 * n - 4 - (4 * n - 4)) = 𝟙 _ := by
    have hgen : ∀ {a : ℕ} (ha : a = 0), jwD2n n a = 𝟙 (SpinTL.of (d2nA n) a) := by
      rintro _ rfl; exact jwD2n_zero n
    exact hgen hsub
  rw [hjw0, Category.comp_id]
  congr 1
  have h0eq : SpinTL.of (d2nA n) (4 * n - 4 - (4 * n - 4)) = 𝟙_ (D2nSpinTL n) :=
    SpinTL.ext (by simp only [SpinTL.tensorUnit_len, SpinTL.len_of]; omega)
  have heq_l : SpinTL.of (d2nA n) (4 * n - 4) ⊗ SpinTL.of (d2nA n) (4 * n - 4) =
      𝟙_ (D2nSpinTL n) ⊗ (SpinTL.of (d2nA n) (4 * n - 4) ⊗ SpinTL.of (d2nA n) (4 * n - 4)) :=
    SpinTL.ext (by simp only [SpinTL.tensorObj_len, SpinTL.tensorUnit_len, SpinTL.len_of]; omega)
  have heq_r : 𝟙_ (D2nSpinTL n) = SpinTL.of (d2nA n) (4 * n - 4 - (4 * n - 4)) := h0eq.symm
  rw [whiskerLeft_eq_of_eq_spin h0eq]
  have h1 := MonoidalCategory.leftUnitor_naturality
    (SpinTL.nestedCap (d2nA n) (SpinTL.of (d2nA n) (4 * n - 4)))
  rw [leftUnitor_hom_eq_spin, leftUnitor_hom_eq_spin] at h1
  have hc := congrArg (eqToHom heq_l ≫ · ≫ eqToHom heq_r) h1
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans] at hc ⊢
  have hr : eqToHom (rfl : SpinTL.of (d2nA n) (4 * n - 4) ⊗ SpinTL.of (d2nA n) (4 * n - 4) =
      SpinTL.of (d2nA n) (4 * n - 4) ⊗ SpinTL.of (d2nA n) (4 * n - 4)) =
      𝟙 (SpinTL.of (d2nA n) (4 * n - 4) ⊗ SpinTL.of (d2nA n) (4 * n - 4)) := rfl
  rw [hr, Category.id_comp] at hc
  exact hc

private lemma topCup_top_eq {n : ℕ} (hn : 2 ≤ n) :
    topCup n (4 * n - 4) le_rfl =
      eqToHom (SpinTL.ext (by simp only [SpinTL.tensorUnit_len, SpinTL.len_of]; omega)) ≫
        SpinTL.nestedCup (d2nA n) (SpinTL.of (d2nA n) (4 * n - 4)) ≫
        (jwD2n n (4 * n - 4) ⊗ₘ jwD2n n (4 * n - 4)) := by
  rw [topCup_def]
  have h43 : 4 * n - 4 + 1 = 4 * n - 3 := by omega
  rw [h43, qNum_top_one hn, one_smul]
  have hsub : 4 * n - 4 - (4 * n - 4) = 0 := Nat.sub_self _
  have hjw0 : jwD2n n (4 * n - 4 - (4 * n - 4)) = 𝟙 _ := by
    have hgen : ∀ {a : ℕ} (ha : a = 0), jwD2n n a = 𝟙 (SpinTL.of (d2nA n) a) := by
      rintro _ rfl; exact jwD2n_zero n
    exact hgen hsub
  rw [hjw0, Category.id_comp]
  have h0eq : SpinTL.of (d2nA n) (4 * n - 4 - (4 * n - 4)) = 𝟙_ (D2nSpinTL n) :=
    SpinTL.ext (by simp only [SpinTL.tensorUnit_len, SpinTL.len_of]; omega)
  have heq_r : 𝟙_ (D2nSpinTL n) ⊗
      (SpinTL.of (d2nA n) (4 * n - 4) ⊗ SpinTL.of (d2nA n) (4 * n - 4)) =
      SpinTL.of (d2nA n) (4 * n - 4) ⊗ SpinTL.of (d2nA n) (4 * n - 4) :=
    SpinTL.ext (by simp only [SpinTL.tensorObj_len, SpinTL.tensorUnit_len, SpinTL.len_of]; omega)
  rw [whiskerLeft_eq_of_eq_spin h0eq]
  have h1 := MonoidalCategory.leftUnitor_inv_naturality
    (SpinTL.nestedCup (d2nA n) (SpinTL.of (d2nA n) (4 * n - 4)))
  rw [leftUnitor_inv_eq_spin, leftUnitor_inv_eq_spin] at h1
  have hc := congrArg (eqToHom h0eq ≫ · ≫ eqToHom heq_r ≫
    (jwD2n n (4 * n - 4) ⊗ₘ jwD2n n (4 * n - 4))) h1.symm
  simp only [Category.assoc, eqToHom_trans_assoc] at hc ⊢
  have hr : eqToHom (rfl : SpinTL.of (d2nA n) (4 * n - 4) ⊗ SpinTL.of (d2nA n) (4 * n - 4) =
      SpinTL.of (d2nA n) (4 * n - 4) ⊗ SpinTL.of (d2nA n) (4 * n - 4)) =
      𝟙 (SpinTL.of (d2nA n) (4 * n - 4) ⊗ SpinTL.of (d2nA n) (4 * n - 4)) := rfl
  rw [hr, Category.id_comp] at hc
  exact hc

/-- `bosonCup n ≫ bosonCap n = 𝟙` in `D2nTLQuot n`. -/
theorem bosonCup_comp_bosonCap {n : ℕ} (hn : 2 ≤ n) :
    bosonCup n ≫ bosonCap n = 𝟙 ((toD2nQuot n).obj (𝟙_ (D2nSpinTL n))) := by
  have h := topCup_comp_topCap (n := n) (r := 4 * n - 4) hn le_rfl
  rw [topCup_top_eq hn, topCap_top_eq] at h
  have hsub : 4 * n - 4 - (4 * n - 4) = 0 := Nat.sub_self _
  have hjw0 : jwD2n n (4 * n - 4 - (4 * n - 4)) = 𝟙 _ := by
    have hgen : ∀ {a : ℕ} (ha : a = 0), jwD2n n a = 𝟙 (SpinTL.of (d2nA n) a) := by
      rintro _ rfl; exact jwD2n_zero n
    exact hgen hsub
  rw [hjw0] at h
  have h0eq : 𝟙_ (D2nSpinTL n) = SpinTL.of (d2nA n) (4 * n - 4 - (4 * n - 4)) :=
    SpinTL.ext (by simp only [SpinTL.tensorUnit_len, SpinTL.len_of]; omega)
  have h1 := congrArg (eqToHom h0eq ≫ · ≫ eqToHom h0eq.symm) h
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
    Category.id_comp, Category.comp_id] at h1
  unfold bosonCup bosonCap
  rw [← Functor.map_comp, ← CategoryTheory.Functor.map_id (toD2nQuot n)]
  congr 1
  simpa only [Category.assoc] using h1

/-- **Lemma 2.4 (`lem:2f`)**: In `D2nTLQuot n`, two parallel strands cabled by `f^{(4n-4)}` can be
reconnected via a cap and a cup:
`f^{(4n-4)} ⊗ f^{(4n-4)} = bosonCap ≫ bosonCup`. -/
theorem jwQuot_top_reconnect {n : ℕ} (hn : 2 ≤ n) :
    (toD2nQuot n).map (jwD2n n (4 * n - 4) ⊗ₘ jwD2n n (4 * n - 4)) =
      bosonCap n ≫ bosonCup n := by
  have h := (topCap_comp_topCup_quot hn (4 * n - 4) le_rfl).symm
  rw [topCap_top_eq, topCup_top_eq hn] at h
  unfold bosonCap bosonCup
  rw [← Functor.map_comp]
  simpa only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp] using h

/-! ### Lemma 2.6 (`lem:f-crossings`) and double braiding with a single strand -/

/-- **Lemma 2.6 (`lem:f-crossings`), undercrossing**: in `D2nTLQuot n`, an undercrossing of two
`f^{(4n-4)}` strands equals the uncrossed identity `f^{(4n-4)} ⊗ f^{(4n-4)}`. -/
theorem jwQuot_top_undercrossing_eq_id {n : ℕ} (hn : 2 ≤ n) :
    (toD2nQuot n).map
      ((jwD2n n (4 * n - 4) ⊗ₘ jwD2n n (4 * n - 4)) ≫
        (β_ (SpinTL.of (d2nA n) (4 * n - 4)) (SpinTL.of (d2nA n) (4 * n - 4))).inv) =
    (toD2nQuot n).map (jwD2n n (4 * n - 4) ⊗ₘ jwD2n n (4 * n - 4)) := by
  let X := SpinTL.of (d2nA n) (4 * n - 4)
  have hcd := (TauCeti.coevaluation_comp_drinfeldIso_inv (X := X)).symm
  -- write the coevaluation `η_` on `X` as `nestedCup` in `hcd`
  change SpinTL.nestedCup (d2nA n) X ≫ (β_ X X).inv =
    SpinTL.nestedCup (d2nA n) X ≫ (X ◁ (TauCeti.drinfeldIso X).inv) at hcd
  have htw_eq : (TauCeti.drinfeldIso X).inv ≫ jwD2n n (4 * n - 4) = jwD2n n (4 * n - 4) := by
    have htw := jwD2n_full_twist hn
    have hpiv : (TauCeti.pivotalIsoApp X).hom = 𝟙 X := by
      rw [pivotalIsoApp_hom_spinTL]
      have heven : X.len = 2 * (2 * n - 2) := by
        dsimp only [X]; simp only [SpinTL.len_of]; omega
      rw [heven, pow_mul, neg_sq, one_pow, one_pow, one_smul]
    rw [TauCeti.balancedOfBraidedPivotal_twist_hom_app, hpiv, Category.id_comp] at htw
    exact htw
  have hcup_braid : SpinTL.nestedCup (d2nA n) X ≫ (jwD2n n (4 * n - 4) ⊗ₘ jwD2n n (4 * n - 4)) ≫
      (β_ X X).inv =
      SpinTL.nestedCup (d2nA n) X ≫ (jwD2n n (4 * n - 4) ⊗ₘ jwD2n n (4 * n - 4)) := by
    calc
      SpinTL.nestedCup (d2nA n) X ≫ (jwD2n n (4 * n - 4) ⊗ₘ jwD2n n (4 * n - 4)) ≫ (β_ X X).inv
          = SpinTL.nestedCup (d2nA n) X ≫ (β_ X X).inv ≫
              (jwD2n n (4 * n - 4) ⊗ₘ jwD2n n (4 * n - 4)) := by
            rw [BraidedCategory.braiding_inv_naturality]
      _ = SpinTL.nestedCup (d2nA n) X ≫ (X ◁ (TauCeti.drinfeldIso X).inv) ≫
            (jwD2n n (4 * n - 4) ⊗ₘ jwD2n n (4 * n - 4)) := by
            rw [← Category.assoc, hcd, Category.assoc]
      _ = SpinTL.nestedCup (d2nA n) X ≫
            (jwD2n n (4 * n - 4) ⊗ₘ ((TauCeti.drinfeldIso X).inv ≫ jwD2n n (4 * n - 4))) := by
            rw [tensorHom_def', ← MonoidalCategory.whiskerLeft_comp_assoc, ← tensorHom_def']
      _ = SpinTL.nestedCup (d2nA n) X ≫ (jwD2n n (4 * n - 4) ⊗ₘ jwD2n n (4 * n - 4)) := by
            rw [htw_eq]
  rw [Functor.map_comp, jwQuot_top_reconnect hn]
  unfold bosonCap bosonCup
  simp only [Category.assoc, ← Functor.map_comp]
  dsimp only [X] at hcup_braid
  rw [hcup_braid]

/-- **Lemma 2.6 (`lem:f-crossings`), overcrossing**: in `D2nTLQuot n`, an overcrossing of two
`f^{(4n-4)}` strands equals the uncrossed identity `f^{(4n-4)} ⊗ f^{(4n-4)}`. -/
theorem jwQuot_top_overcrossing_eq_id {n : ℕ} (hn : 2 ≤ n) :
    (toD2nQuot n).map
      ((jwD2n n (4 * n - 4) ⊗ₘ jwD2n n (4 * n - 4)) ≫
        (β_ (SpinTL.of (d2nA n) (4 * n - 4)) (SpinTL.of (d2nA n) (4 * n - 4))).hom) =
    (toD2nQuot n).map (jwD2n n (4 * n - 4) ⊗ₘ jwD2n n (4 * n - 4)) := by
  have h := congrArg (· ≫ (toD2nQuot n).map
    (β_ (SpinTL.of (d2nA n) (4 * n - 4)) (SpinTL.of (d2nA n) (4 * n - 4))).hom)
    (jwQuot_top_undercrossing_eq_id hn)
  simpa only [← Functor.map_comp, Category.assoc, Iso.inv_hom_id, Category.comp_id] using h.symm

/-- In `D2nTLQuot n`, the double braiding of `f^{(4n-4)}` with a single strand is `-1`.
This is the key sign used in Section 3.3 (`sec:consistency`) to verify Theorem 3.2 on the
evaluation model. -/
theorem jwQuot_top_doubleBraiding_one {n : ℕ} (hn : 2 ≤ n) :
    (toD2nQuot n).map
      ((jwD2n n (4 * n - 4) ▷ SpinTL.of (d2nA n) 1) ≫
        (β_ (SpinTL.of (d2nA n) (4 * n - 4)) (SpinTL.of (d2nA n) 1)).hom ≫
        (β_ (SpinTL.of (d2nA n) 1) (SpinTL.of (d2nA n) (4 * n - 4))).hom) =
    -(toD2nQuot n).map (jwD2n n (4 * n - 4) ▷ SpinTL.of (d2nA n) 1) := by
  let k := 4 * n - 4
  let X := SpinTL.of (d2nA n) k
  let one := SpinTL.of (d2nA n) 1
  let _ : TauCeti.BalancedCategory (D2nSpinTL n) := TauCeti.balancedOfBraidedPivotal (D2nSpinTL n)
  let θ : ∀ Y : D2nSpinTL n, Y ⟶ Y := fun Y ↦ TauCeti.BalancedCategory.twist.hom.app Y
  have htw_tensor : θ (X ⊗ one) =
      (θ X ⊗ₘ θ one) ≫ (β_ X one).hom ≫ (β_ one X).hom :=
    TauCeti.BalancedCategory.twist_tensor X one
  have htw_lhs : (jwD2n n k ▷ one) ≫ (θ X ⊗ₘ θ one) =
      ((d2nA n : ℂ) ^ 3) • (jwD2n n k ▷ one) := by
    have hθk : jwD2n n k ≫ θ X = jwD2n n k := by
      have hnat := TauCeti.BalancedCategory.twist.hom.naturality (jwD2n n k)
      -- drop the `𝟭` wrappers in `hnat`, writing the twist as `θ X`
      change jwD2n n k ≫ θ X = θ X ≫ jwD2n n k at hnat
      rw [hnat]
      exact jwD2n_full_twist hn
    have hθ1 : θ one = ((d2nA n : ℂ) ^ 3) • 𝟙 one :=
      SpinTL.balancedOfBraidedPivotal_twist_one (d2nA n)
    rw [← tensorHom_id, MonoidalCategory.tensorHom_comp_tensorHom, hθk, Category.id_comp, hθ1,
      tensorHom_def, MonoidalLinear.whiskerLeft_smul, Linear.comp_smul, whiskerLeft_id,
      Category.comp_id, tensorHom_id]
  have htw_4n5 : θ (SpinTL.of (d2nA n) (4 * n - 5)) ≫ jwD2n n (4 * n - 5) =
      (-((d2nA n : ℂ) ^ 3)) • jwD2n n (4 * n - 5) := by
    have h1 := twist_comp_jwD2n_pow (n := n) (4 * n - 5) (by omega)
    -- write the twist in `h1` as `θ`
    change θ (SpinTL.of (d2nA n) (4 * n - 5)) ≫ jwD2n n (4 * n - 5) =
      ((d2nA n : ℂ) ^ ((4 * n - 5) * (4 * n - 5 + 2))) • jwD2n n (4 * n - 5) at h1
    rw [h1]
    congr 1
    have hpow : (4 * n - 5) * (4 * n - 5 + 2) = (4 * n - 2) * (4 * n - 6) + 3 := by
      zify [show 5 ≤ 4 * n by omega, show 2 ≤ 4 * n by omega, show 6 ≤ 4 * n by omega]
      ring
    rw [hpow, pow_add, pow_mul]
    have hbase : (d2nA n : ℂ) ^ (4 * n - 2) = -Complex.I := by
      have h := d2nA_twist_over hn
      have hexp : (d2nA n : ℂ) ^ 3 * (d2nA n : ℂ) ^ (4 * n - 5) = (d2nA n : ℂ) ^ (4 * n - 2) := by
        rw [← pow_add]; congr 1; omega
      rw [← hexp]
      linear_combination -h
    rw [hbase]
    have h46 : 4 * n - 6 = 4 * (n - 2) + 2 := by omega
    rw [h46, pow_add, pow_mul]
    have hI4 : (-Complex.I : ℂ) ^ 4 = 1 := by
      calc (-Complex.I : ℂ) ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
        _ = (-1) ^ 2 := by rw [Complex.I_sq]
        _ = 1 := by ring
    have hI2 : (-Complex.I : ℂ) ^ 2 = -1 := by rw [neg_sq, Complex.I_sq]
    rw [hI4, one_pow, one_mul, hI2]
    ring
  have hiso1 : (toD2nQuot n).map (topCap n 1 (by omega) ≫ topCup n 1 (by omega)) =
      (toD2nQuot n).map (jwD2n n k ▷ one) := by
    have h := topCap_comp_topCup_quot hn 1 (by omega)
    simpa only [jwD2n_one, tensorHom_id] using h
  have hnat := TauCeti.BalancedCategory.twist.hom.naturality (topCap n 1 (by omega))
  -- restate `hnat` with `θ` and explicit objects
  change topCap n 1 (by omega) ≫ θ (SpinTL.of (d2nA n) (k - 1)) =
    θ (X ⊗ one) ≫ topCap n 1 (by omega) at hnat
  have htc_abs : topCap n 1 (by omega) ≫ jwD2n n (k - 1) = topCap n 1 (by omega) :=
    topCap_comp_jwD2n (by omega)
  have hk1 : k - 1 = 4 * n - 5 := by omega
  have htw_k1 : θ (SpinTL.of (d2nA n) (k - 1)) ≫ jwD2n n (k - 1) =
      (-((d2nA n : ℂ) ^ 3)) • jwD2n n (k - 1) := by
    have hgen : ∀ {a b : ℕ} (hab : a = b),
        θ (SpinTL.of (d2nA n) b) ≫ jwD2n n b = (-((d2nA n : ℂ) ^ 3)) • jwD2n n b →
        θ (SpinTL.of (d2nA n) a) ≫ jwD2n n a = (-((d2nA n : ℂ) ^ 3)) • jwD2n n a := by
      rintro a _ rfl h; exact h
    exact hgen hk1 htw_4n5
  have htw_rhs : (toD2nQuot n).map ((jwD2n n k ▷ one) ≫ θ (X ⊗ one)) =
      (-((d2nA n : ℂ) ^ 3)) • (toD2nQuot n).map (jwD2n n k ▷ one) := by
    calc
      (toD2nQuot n).map ((jwD2n n k ▷ one) ≫ θ (X ⊗ one))
          = (toD2nQuot n).map (topCap n 1 (by omega) ≫ topCup n 1 (by omega)) ≫
              (toD2nQuot n).map (θ (X ⊗ one)) := by
            rw [Functor.map_comp, hiso1]
      _ = (toD2nQuot n).map (θ (X ⊗ one) ≫ topCap n 1 (by omega) ≫ topCup n 1 (by omega)) := by
            rw [← Functor.map_comp]
            congr 1
            have hnat' := TauCeti.BalancedCategory.twist.hom.naturality
              (topCap n 1 (by omega) ≫ topCup n 1 (by omega))
            exact hnat'
      _ = (toD2nQuot n).map
            (topCap n 1 (by omega) ≫ (jwD2n n (k - 1) ≫ θ (SpinTL.of (d2nA n) (k - 1))) ≫
              topCup n 1 (by omega)) := by
            congr 1
            rw [← Category.assoc (θ (X ⊗ one)), ← hnat, Category.assoc]
            simp only [← Category.assoc, htc_abs]
      _ = (-((d2nA n : ℂ) ^ 3)) • (toD2nQuot n).map
            (topCap n 1 (by omega) ≫ topCup n 1 (by omega)) := by
            have hnat' := TauCeti.BalancedCategory.twist.hom.naturality (jwD2n n (k - 1))
            -- drop the `𝟭` wrappers in `hnat'`, writing the twist with `θ`
            change jwD2n n (k - 1) ≫ θ (SpinTL.of (d2nA n) (k - 1)) =
              θ (SpinTL.of (d2nA n) (k - 1)) ≫ jwD2n n (k - 1) at hnat'
            rw [hnat', htw_k1, Linear.smul_comp, Linear.comp_smul, ← Category.assoc, htc_abs,
              Functor.map_smul]
      _ = (-((d2nA n : ℂ) ^ 3)) • (toD2nQuot n).map (jwD2n n k ▷ one) := by
            rw [hiso1]
  have hcomb : ((d2nA n : ℂ) ^ 3) • (toD2nQuot n).map
        ((jwD2n n k ▷ one) ≫ (β_ X one).hom ≫ (β_ one X).hom) =
      (-((d2nA n : ℂ) ^ 3)) • (toD2nQuot n).map (jwD2n n k ▷ one) := by
    calc
      ((d2nA n : ℂ) ^ 3) • (toD2nQuot n).map
          ((jwD2n n k ▷ one) ≫ (β_ X one).hom ≫ (β_ one X).hom)
          = (toD2nQuot n).map
              ((((d2nA n : ℂ) ^ 3) • (jwD2n n k ▷ one)) ≫ (β_ X one).hom ≫ (β_ one X).hom) := by
            rw [Linear.smul_comp, Functor.map_smul]
      _ = (toD2nQuot n).map ((jwD2n n k ▷ one) ≫ θ (X ⊗ one)) := by
            rw [← htw_lhs, Category.assoc, ← htw_tensor]
      _ = (-((d2nA n : ℂ) ^ 3)) • (toD2nQuot n).map (jwD2n n k ▷ one) := htw_rhs
  have hne : ((d2nA n : ℂ) ^ 3) ≠ 0 := pow_ne_zero 3 (d2nA n).ne_zero
  have hfinal := congrArg (((d2nA n : ℂ) ^ 3)⁻¹ • ·) hcomb
  rw [smul_smul, smul_smul, inv_mul_cancel₀ hne, one_smul, mul_neg, inv_mul_cancel₀ hne,
    neg_smul, one_smul] at hfinal
  exact hfinal

end Papers.arxiv_0808_0764
