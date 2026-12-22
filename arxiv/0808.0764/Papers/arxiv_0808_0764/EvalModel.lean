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

public import Papers.arxiv_0808_0764.TLQuotBoson
public import Papers.arxiv_0808_0764.BosonExt

/-!
# The `ℤ/2`-Graded Evaluation Model `D2nEvalModel` (Section 3.3)

This module instantiates the generic simple-current boson extension `BosonExtData.toPA` from
`BosonExt.lean` with the top Jones-Wenzl boson `qP n = f^{(4n - 4)}` of `tlQuotPA n`, producing
`D2nEvalModel n hn` and the even inclusion `tlQuotToEvalModel n hn`.
-/

public section

namespace Papers.arxiv_0808_0764

open CategoryTheory CategoryTheory.SpinTL UnshadedPlanarAlgebra

lemma qUnder_abs_left {n : ℕ} (m : ℕ) :
    (tlQuotPA n).comp
        ((tlQuotPA n).atPos 0 (qP n) m (by omega) (by omega)) (qUnder n m) =
      (tlQuotPA n).comp (qUnder n m)
        ((tlQuotPA n).atPos m (qP n) 0 (by omega) (by omega)) := by
  let T := tlQuotPA n
  set k := 4 * n - 4
  rw [T.atPos_zero_left]
  have h0 : T.atPos m (qP n) 0 (by omega : m + k + 0 = m + k) (by omega : m + k + 0 = m + k) =
      T.tensor (T.id m) (qP n) := by
    rw [T.atPos_def, T.tensor_id_right, T.castHom_rfl]
  rw [h0, tlQuotPA_castHom_map, qP_def, qUnder_def, jwQuot_def]
  -- the goal as composites of `toD2nQuot n` images and `qTensor`
  change ((toD2nQuot n).map _ ≫ qTensor _ (𝟙 (qObj n m)) ≫ (toD2nQuot n).map _) ≫
      (toD2nQuot n).map _ =
    (toD2nQuot n).map _ ≫ qTensor (𝟙 (qObj n m)) _
  rw [show 𝟙 (qObj n m) = (toD2nQuot n).map (𝟙 (SpinTL.of (d2nA n) m)) from
      (CategoryTheory.Functor.map_id _ _).symm,
    ← toD2nQuot_map_sTensor, ← toD2nQuot_map_sTensor]
  simp only [← Functor.map_comp]
  apply congrArg (toD2nQuot n).map
  rw [sTensor_def, sTensor_def]
  have hn1 := BraidedCategory.braiding_inv_naturality_left (jwD2n n k) (SpinTL.of (d2nA n) m)
  simp only [MonoidalCategory.tensorHom_id, MonoidalCategory.id_tensorHom, Category.assoc,
    eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Category.comp_id]
  rw [← Category.assoc (MonoidalCategory.whiskerRight (jwD2n n k) (SpinTL.of (d2nA n) m)),
    hn1, Category.assoc]

/-- The `BosonExtData` package for the top Jones-Wenzl boson `f^{(4n - 4)}` in `tlQuotPA n`. -/
noncomputable abbrev d2nBosonExtData (n : ℕ) (hn : 2 ≤ n) : BosonExtData where
  P := tlQuotPA n
  k := 4 * n - 4
  c := qNum n (2 * n - 1)
  qP := qP n
  qUnder := qUnder n
  qBosonCup := qBosonCup n
  qBosonCap := qBosonCap n
  qBosonCup_eq := qBosonCup_def n
  qP_idem := qP_idem hn
  qP_rightMate := qP_rightMate hn
  qBosonCap_abs_left := qBosonCap_abs_left hn
  qBosonCap_abs_right := qBosonCap_abs_right hn
  qBoson_zig_left := qBoson_zig_left hn
  qBoson_zig_right := qBoson_zig_right hn
  qBoson_reassoc := qBoson_reassoc hn
  qUnder_zero := qUnder_zero n
  qUnder_add := qUnder_add n
  qUnder_natural := qUnder_natural (n := n)
  qUnder_abs_left := qUnder_abs_left (n := n)
  qBosonCup_comp_qUnder_self := qBosonCup_comp_qUnder_self hn
  qUnder_self_comp_qBosonCap := qUnder_self_comp_qBosonCap hn
  qBosonCup_pass_under := qBosonCup_pass_under n

/-- The `ℤ/2`-graded evaluation planar algebra `D2nEvalModel n hn`: the simple-current extension
of `tlQuotPA n` by the top Jones-Wenzl boson `qP n = f^{(4n - 4)}`. -/
noncomputable abbrev D2nEvalModel (n : ℕ) (hn : 2 ≤ n) : UnshadedPlanarAlgebra :=
  (d2nBosonExtData n hn).toPA

/-- The even-grading inclusion `tlQuotPA n → D2nEvalModel n hn` as a planar algebra homomorphism. -/
noncomputable abbrev tlQuotToEvalModel (n : ℕ) (hn : 2 ≤ n) :
    PAHom (tlQuotPA n) (D2nEvalModel n hn) :=
  (d2nBosonExtData n hn).ofEvenHom

lemma d2nEvalModel_comp_fst {n : ℕ} (hn : 2 ≤ n) {a b c : ℕ}
    (f : (D2nEvalModel n hn).Hom a b) (g : (D2nEvalModel n hn).Hom b c) :
    ((D2nEvalModel n hn).comp f g).fst =
      (tlQuotPA n).comp f.fst g.fst +
        qNum n (2 * n - 1) •
          (tlQuotPA n).comp ((tlQuotPA n).atPos 0 (qBosonCup n) a (by omega)
              (by omega : 0 + ((4 * n - 4) + (4 * n - 4)) + a = (4 * n - 4) + ((4 * n - 4) + a)))
            ((tlQuotPA n).comp ((tlQuotPA n).atPos (4 * n - 4) f.snd.val 0
              (by dsimp [d2nBosonExtData]) (by dsimp [d2nBosonExtData]))
              g.snd.val) :=
  bosonExt_comp_fst (D := d2nBosonExtData n hn) f g

lemma d2nEvalModel_comp_snd {n : ℕ} (hn : 2 ≤ n) {a b c : ℕ}
    (f : (D2nEvalModel n hn).Hom a b) (g : (D2nEvalModel n hn).Hom b c) :
    ((D2nEvalModel n hn).comp f g).snd.val =
      (tlQuotPA n).comp ((tlQuotPA n).atPos (4 * n - 4) f.fst 0
        (by dsimp [d2nBosonExtData]) (by dsimp [d2nBosonExtData])) g.snd.val +
        (tlQuotPA n).comp f.snd.val g.fst :=
  bosonExt_comp_snd (D := d2nBosonExtData n hn) f g

lemma d2nEvalModel_castHom_fst {n : ℕ} (hn : 2 ≤ n) {a b a' b' : ℕ} (ha : a = a') (hb : b = b')
    (f : (D2nEvalModel n hn).Hom a b) :
    ((D2nEvalModel n hn).castHom ha hb f).fst = (tlQuotPA n).castHom ha hb f.fst :=
  bosonExt_castHom_fst (D := d2nBosonExtData n hn) ha hb f

lemma d2nEvalModel_castHom_snd {n : ℕ} (hn : 2 ≤ n) {a b a' b' : ℕ} (ha : a = a') (hb : b = b')
    (f : (D2nEvalModel n hn).Hom a b) :
    ((D2nEvalModel n hn).castHom ha hb f).snd.val =
      (tlQuotPA n).castHom (congrArg ((4 * n - 4) + ·) ha) hb f.snd.val :=
  bosonExt_castHom_snd (D := d2nBosonExtData n hn) ha hb f

lemma d2nEvalModel_atPos_fst {n : ℕ} (hn : 2 ≤ n) (l : ℕ) {a b : ℕ}
    (f : (D2nEvalModel n hn).Hom a b) (r : ℕ) {m₁ m₂ : ℕ}
    (h₁ : l + a + r = m₁) (h₂ : l + b + r = m₂) :
    ((D2nEvalModel n hn).atPos l f r h₁ h₂).fst = (tlQuotPA n).atPos l f.fst r h₁ h₂ :=
  bosonExt_atPos_fst (D := d2nBosonExtData n hn) l f r h₁ h₂

lemma d2nEvalModel_atPos_snd {n : ℕ} (hn : 2 ≤ n) (l : ℕ) {a b : ℕ}
    (f : (D2nEvalModel n hn).Hom a b) (r : ℕ) {m₁ m₂ : ℕ}
    (h₁ : l + a + r = m₁) (h₂ : l + b + r = m₂) :
    ((D2nEvalModel n hn).atPos l f r h₁ h₂).snd.val =
      (tlQuotPA n).comp
        ((tlQuotPA n).atPos 0 (qUnder n l) (a + r) (by dsimp [d2nBosonExtData]; omega)
          (by omega : 0 + (l + (4 * n - 4)) + (a + r) = l + ((4 * n - 4) + a) + r))
        ((tlQuotPA n).atPos l f.snd.val r (by dsimp [d2nBosonExtData]) h₂) :=
  bosonExt_atPos_snd (D := d2nBosonExtData n hn) l f r h₁ h₂

lemma mem_oddHom_iff {n : ℕ} {hn : 2 ≤ n} {a b : ℕ}
    {g : (tlQuotPA n).Hom ((4 * n - 4) + a) b} :
    g ∈ BosonOddHom (d2nBosonExtData n hn) a b ↔
      (tlQuotPA n).comp ((tlQuotPA n).atPos 0 (qP n) a (by omega) (by omega)) g = g :=
  mem_bosonOddHom_iff (D := d2nBosonExtData n hn)

@[simp] lemma tlQuotToEvalModel_fst {n : ℕ} (hn : 2 ≤ n) {a b : ℕ} (f : (tlQuotPA n).Hom a b) :
    ((tlQuotToEvalModel n hn).toFun f).fst = f :=
  bosonExt_ofEvenHom_fst (D := d2nBosonExtData n hn) f
@[simp] lemma tlQuotToEvalModel_snd {n : ℕ} (hn : 2 ≤ n) {a b : ℕ} (f : (tlQuotPA n).Hom a b) :
    ((tlQuotToEvalModel n hn).toFun f).snd.val = 0 :=
  bosonExt_ofEvenHom_snd (D := d2nBosonExtData n hn) f
lemma d2nEvalModel_id_fst {n : ℕ} (hn : 2 ≤ n) (a : ℕ) :
    ((D2nEvalModel n hn).id a).fst = (tlQuotPA n).id a :=
  bosonExt_id_fst (D := d2nBosonExtData n hn) a
lemma d2nEvalModel_id_snd {n : ℕ} (hn : 2 ≤ n) (a : ℕ) :
    ((D2nEvalModel n hn).id a).snd.val = 0 :=
  bosonExt_id_snd (D := d2nBosonExtData n hn) a
lemma d2nEvalModel_cup_fst {n : ℕ} (hn : 2 ≤ n) :
    ((D2nEvalModel n hn).cup).fst = (tlQuotPA n).cup :=
  bosonExt_cup_fst (D := d2nBosonExtData n hn)
lemma d2nEvalModel_cup_snd {n : ℕ} (hn : 2 ≤ n) :
    ((D2nEvalModel n hn).cup).snd.val = 0 :=
  bosonExt_cup_snd (D := d2nBosonExtData n hn)
lemma d2nEvalModel_cap_fst {n : ℕ} (hn : 2 ≤ n) :
    ((D2nEvalModel n hn).cap).fst = (tlQuotPA n).cap :=
  bosonExt_cap_fst (D := d2nBosonExtData n hn)
lemma d2nEvalModel_cap_snd {n : ℕ} (hn : 2 ≤ n) :
    ((D2nEvalModel n hn).cap).snd.val = 0 :=
  bosonExt_cap_snd (D := d2nBosonExtData n hn)

end Papers.arxiv_0808_0764

end
