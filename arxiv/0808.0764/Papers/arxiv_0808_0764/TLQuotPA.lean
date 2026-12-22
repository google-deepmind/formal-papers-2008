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

public import Papers.arxiv_0808_0764.SpecialTLBoson
public import Papers.arxiv_0808_0764.PlanarAlgebraTL

public import Papers.arxiv_0808_0764.SpinTLQuotPA
import Mathlib.Tactic.Ring

/-!
# Planar Algebra Structure on `D2nTLQuot n`

The semisimplified Temperley-Lieb quotient `D2nTLQuot n` at `A = d2nA n`, as the unshaded planar
algebra `tlQuotPA n := spinTLQuotPA (d2nA n)`, together with the `D2n`-specialised names of the
generic bridges of `Papers.arxiv_0808_0764.SpinTLQuotPA` used in Section 3.3
(`sec:consistency`) of Morrison, Peters, and Snyder, *Skein theory for the $D_{2n}$ planar
algebras* (`arXiv:0808.0764v4`).

## Main definitions

* `Papers.arxiv_0808_0764.tlQuotPA`: the unshaded planar algebra structure on `D2nTLQuot n`.

## Main results

* `tlQuotPA_delta`, `tlQuotPA_id_zero_ne_zero`, `tlQuotPA_nestedCup`, `tlQuotPA_nestedCap`,
  `tlQuotPA_rightMate`, `tlQuotPA_eAt`, `tlQuotPA_jwPA_eq_jwQuot`.
-/

public section

namespace Papers.arxiv_0808_0764

open CategoryTheory Category MonoidalCategory BraidedCategory
open TauCeti TauCeti.TemperleyLieb CategoryTheory.SpinTL

/-- Object of `D2nTLQuot n` corresponding to `m` strands. -/
noncomputable abbrev qObj (n m : ℕ) : D2nTLQuot n := sqObj (d2nA n) m

lemma spinTL_of_add (n a b : ℕ) :
    SpinTL.of (d2nA n) a ⊗ SpinTL.of (d2nA n) b = SpinTL.of (d2nA n) (a + b) :=
  spOf_add (d2nA n) a b

lemma spinTL_of_zero (n : ℕ) : SpinTL.of (d2nA n) 0 = 𝟙_ (D2nSpinTL n) :=
  spOf_zero (d2nA n)

/-- Tensor product on `SpinTL.of (d2nA n) _` with endpoints kept in `of (a₁ + a₂)`. -/
noncomputable abbrev sTensor {n a₁ b₁ a₂ b₂ : ℕ}
    (f : SpinTL.of (d2nA n) a₁ ⟶ SpinTL.of (d2nA n) b₁)
    (g : SpinTL.of (d2nA n) a₂ ⟶ SpinTL.of (d2nA n) b₂) :
    SpinTL.of (d2nA n) (a₁ + a₂) ⟶ SpinTL.of (d2nA n) (b₁ + b₂) :=
  spTensor f g

lemma sTensor_def {n a₁ b₁ a₂ b₂ : ℕ}
    (f : SpinTL.of (d2nA n) a₁ ⟶ SpinTL.of (d2nA n) b₁)
    (g : SpinTL.of (d2nA n) a₂ ⟶ SpinTL.of (d2nA n) b₂) :
    sTensor f g =
      eqToHom (spinTL_of_add n a₁ a₂).symm ≫ (f ⊗ₘ g) ≫ eqToHom (spinTL_of_add n b₁ b₂) :=
  spTensor_def f g

lemma homMat_ext {n a b : ℕ} {f g : SpinTL.of (d2nA n) a ⟶ SpinTL.of (d2nA n) b}
    (h : spHomMat f = spHomMat g) : f = g :=
  SpinTL.hom_ext h

lemma eqToHom_qObj {n a b : ℕ} (h : a = b) :
    eqToHom (congrArg (qObj n) h) =
      (toD2nQuot n).map (eqToHom (congrArg (SpinTL.of (d2nA n)) h)) :=
  eqToHom_sqObj h

/-- Tensor product on `qObj n _` induced by `MonoidalCategory` on `D2nTLQuot n`. -/
noncomputable abbrev qTensor {n a₁ b₁ a₂ b₂ : ℕ}
    (f : qObj n a₁ ⟶ qObj n b₁) (g : qObj n a₂ ⟶ qObj n b₂) :
    qObj n (a₁ + a₂) ⟶ qObj n (b₁ + b₂) :=
  sqTensor f g

lemma toD2nQuot_map_sTensor {n a₁ b₁ a₂ b₂ : ℕ}
    (f : SpinTL.of (d2nA n) a₁ ⟶ SpinTL.of (d2nA n) b₁)
    (g : SpinTL.of (d2nA n) a₂ ⟶ SpinTL.of (d2nA n) b₂) :
    (toD2nQuot n).map (sTensor f g) =
      qTensor ((toD2nQuot n).map f) ((toD2nQuot n).map g) :=
  toSpinTLQuot_map_spTensor f g

lemma toD2nQuot_surjective {n a b : ℕ} (f : qObj n a ⟶ qObj n b) :
    ∃ g : SpinTL.of (d2nA n) a ⟶ SpinTL.of (d2nA n) b, (toD2nQuot n).map g = f :=
  toSpinTLQuot_surjective f

/-- Nested cup in `D2nSpinTL n` with endpoints `of 0 ⟶ of (k + k)`. -/
noncomputable abbrev sNestedCup (n k : ℕ) :
    SpinTL.of (d2nA n) 0 ⟶ SpinTL.of (d2nA n) (k + k) :=
  spNestedCup (d2nA n) k

lemma sNestedCup_def (n k : ℕ) :
    sNestedCup n k =
      eqToHom (spinTL_of_zero n) ≫
        SpinTL.nestedCup (d2nA n) (SpinTL.of (d2nA n) k) ≫
        eqToHom (spinTL_of_add n k k) :=
  spNestedCup_def (d2nA n) k

/-- Nested cap in `D2nSpinTL n` with endpoints `of (k + k) ⟶ of 0`. -/
noncomputable abbrev sNestedCap (n k : ℕ) :
    SpinTL.of (d2nA n) (k + k) ⟶ SpinTL.of (d2nA n) 0 :=
  spNestedCap (d2nA n) k

lemma sNestedCap_def (n k : ℕ) :
    sNestedCap n k =
      eqToHom (spinTL_of_add n k k).symm ≫
        SpinTL.nestedCap (d2nA n) (SpinTL.of (d2nA n) k) ≫
        eqToHom (spinTL_of_zero n).symm :=
  spNestedCap_def (d2nA n) k

/-- The unshaded planar algebra structure on the semisimplified Temperley-Lieb quotient
`D2nTLQuot n`. Exposed so `(tlQuotPA n).Hom a b` reduces definitionally to
`qObj n a ⟶ qObj n b`. -/
@[expose] noncomputable def tlQuotPA (n : ℕ) : UnshadedPlanarAlgebra := spinTLQuotPA (d2nA n)

lemma tlQuotPA_castHom {n a b a' b' : ℕ} (ha : a = a') (hb : b = b')
    (u : (tlQuotPA n).Hom a b) :
    (tlQuotPA n).castHom ha hb u =
      eqToHom (congrArg (qObj n) ha.symm) ≫ u ≫ eqToHom (congrArg (qObj n) hb) :=
  spinTLQuotPA_castHom ha hb u

lemma tlQuotPA_castHom_map {n a b a' b' : ℕ} (ha : a = a') (hb : b = b')
    (u : (tlQuotPA n).Hom a b) :
    (tlQuotPA n).castHom ha hb u =
      (toD2nQuot n).map (eqToHom (congrArg (SpinTL.of (d2nA n)) ha.symm)) ≫ u ≫
        (toD2nQuot n).map (eqToHom (congrArg (SpinTL.of (d2nA n)) hb)) :=
  spinTLQuotPA_castHom_map ha hb u

lemma tlQuotPA_delta (n : ℕ) :
    (tlQuotPA n).comp (tlQuotPA n).cup (tlQuotPA n).cap = d2nDelta n • (tlQuotPA n).id 0 := by
  rw [← delta_d2nA]
  exact spinTLQuotPA_delta (d2nA n)

lemma tlQuotPA_id_zero_ne_zero (n : ℕ) : (tlQuotPA n).id 0 ≠ 0 :=
  spinTLQuotPA_id_zero_ne_zero (d2nA n)

lemma tlQuotPA_nestedCup (n k : ℕ) :
    (tlQuotPA n).nestedCup k = (toD2nQuot n).map (sNestedCup n k) :=
  spinTLQuotPA_nestedCup (d2nA n) k

lemma tlQuotPA_nestedCap (n k : ℕ) :
    (tlQuotPA n).nestedCap k = (toD2nQuot n).map (sNestedCap n k) :=
  spinTLQuotPA_nestedCap (d2nA n) k

lemma tlQuotPA_rightMate {n a b : ℕ} (f : SpinTL.of (d2nA n) a ⟶ SpinTL.of (d2nA n) b) :
    (tlQuotPA n).rightMate ((toD2nQuot n).map f) = (toD2nQuot n).map (fᘁ) :=
  spinTLQuotPA_rightMate f

lemma tlQuotPA_eAt (n m i : ℕ) (hi : i + 1 < m) :
    (tlQuotPA n).eAt m i hi = (toD2nQuot n).map (SpinTL.genAt (d2nA n) m ⟨i, by omega⟩) :=
  spinTLQuotPA_eAt (d2nA n) m i hi

lemma tlQuotPA_jwPA_eq_jwQuot {n : ℕ} (hn : 2 ≤ n) :
    ∀ m : ℕ, m ≤ 4 * n - 3 → (tlQuotPA n).jwPA n m = jwQuot n m
  | 0, _ => by
    rw [(tlQuotPA n).jwPA_zero, jwQuot_def, jwD2n_zero, CategoryTheory.Functor.map_id]; rfl
  | 1, _ => by
    rw [(tlQuotPA n).jwPA_one, jwQuot_def, jwD2n_one, CategoryTheory.Functor.map_id]; rfl
  | m + 2, hm => by
    rw [(tlQuotPA n).jwPA_succ_succ, tlQuotPA_jwPA_eq_jwQuot hn (m + 1) (by omega),
      tlQuotPA_eAt, jwQuot_def, jwQuot_def]
    have hw := wenzl_relation_d2n (n := n) (m := m + 1) (by omega) (by omega)
    have hqne : qNum n (m + 2) ≠ 0 := qNum_ne_zero (n := n) (by omega) (by omega)
    have hw' : jwD2n n (m + 2) = jwLeftD2n n (m + 1) -
        (qNum n (m + 1) / qNum n (m + 2)) •
          (jwLeftD2n n (m + 1) ≫ SpinTL.genAt (d2nA n) (m + 2) ⟨m, by omega⟩ ≫
            jwLeftD2n n (m + 1)) := by
      have h1 := congrArg ((qNum n (m + 2))⁻¹ • ·) hw
      simp only [smul_smul, inv_mul_cancel₀ hqne, one_smul, smul_sub] at h1
      rw [h1, div_eq_inv_mul]
      rfl
    have hqnum : qNum n (m + 1) * Ring.inverse (qNum n (m + 2)) =
        qNum n (m + 1) / qNum n (m + 2) := by
      rw [div_eq_mul_inv, Ring.inverse_eq_inv']
    have hpos : (tlQuotPA n).atPos 0 ((toD2nQuot n).map (jwD2n n (m + 1))) 1
        (by omega) (by omega) = (toD2nQuot n).map (jwLeftD2n n (m + 1)) := by
      let j0 : (tlQuotPA n).Hom (m + 1) (m + 1) := (toD2nQuot n).map (jwD2n n (m + 1))
      change (tlQuotPA n).atPos 0 j0 1 (by omega) (by omega) = -- name the input `j0`
        (toD2nQuot n).map (jwLeftD2n n (m + 1))
      rw [(tlQuotPA n).atPos_zero_left, tlQuotPA_castHom_map, jwLeftD2n_def]
      -- `tlQuotPA` composes by `≫` and tensors by `qTensor` in the quotient
      change (toD2nQuot n).map _ ≫ qTensor j0 (𝟙 (qObj n 1)) ≫ (toD2nQuot n).map _ = _
      rw [show 𝟙 (qObj n 1) = (toD2nQuot n).map (𝟙 (SpinTL.of (d2nA n) 1)) from
          (CategoryTheory.Functor.map_id _ _).symm,
        ← toD2nQuot_map_sTensor]
      simp only [← Functor.map_comp]
      apply congrArg (toD2nQuot n).map
      rw [sTensor_def, MonoidalCategory.tensorHom_id]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
    rw [hpos, hqnum]
    -- PA `-`, `•`, `comp` as `-`, `•`, `≫` of `toD2nQuot` images
    change (toD2nQuot n).map (jwLeftD2n n (m + 1)) -
        (qNum n (m + 1) / qNum n (m + 2)) •
          ((toD2nQuot n).map (jwLeftD2n n (m + 1)) ≫
            ((toD2nQuot n).map (SpinTL.genAt (d2nA n) (m + 2) ⟨m, by omega⟩) ≫
              (toD2nQuot n).map (jwLeftD2n n (m + 1)))) =
      (toD2nQuot n).map (jwD2n n (m + 2))
    rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_smul, ← Functor.map_sub]
    exact congrArg (toD2nQuot n).map hw'.symm

end Papers.arxiv_0808_0764

end
