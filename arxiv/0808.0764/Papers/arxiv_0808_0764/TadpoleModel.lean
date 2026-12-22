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

public import Papers.arxiv_0808_0764.BosonExt
public import Papers.arxiv_0808_0764.SpinTLJonesWenzl
public import Papers.arxiv_0808_0764.TadpoleBoson

import Papers.arxiv_0808_0764.SpecialTLTop
import PaperLib.CategoryTheory.ModularTensorExtension.EnvelopeRibbon
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel

/-!
# Evaluation Model and Consistency for the $T_n$ Tadpole Planar Algebras (Appendix A)

This module constructs the `ℤ/2`-graded simple-current boson extension `TnEvalModel n` of
`tnQuotPA n := spinTLQuotPA (tnBosonA n)` by the top Jones-Wenzl projection `f^{(2n + 1)}`
at `q = exp (π i / (2n + 3))` (`k = 2n + 1`), and proves that its odd generator `tnSModel n`
satisfies all four defining relations of Appendix A (with the sharp rotation relation
`rot S = S`):

* `tnQuotPA_jw_top_eq_zero`: `f^{(2n + 2)} = 0` in `tnQuotPA n`.
* `tnQUnder`: braiding undercrossing of `2n + 1` strands under `m` strands in `tnQuotPA n`.
* `tnBosonExtData`, `TnEvalModel`, `tnSModel`: the evaluation model for `T_n`.
* `tnEvalModel_delta`, `tnEvalModel_capS`, `tnEvalModel_rotS`, `tnEvalModel_twoS`,
  `tnEvalModel_id_zero_ne_zero`: verification of all relations and non-triviality `id 0 ≠ 0`.
-/

public section

namespace Papers.arxiv_0808_0764

open CategoryTheory Category MonoidalCategory BraidedCategory
open TauCeti TauCeti.TemperleyLieb CategoryTheory.SpinTL UnshadedPlanarAlgebra
open scoped Matrix
open scoped PaperLib.CategoryTheory.MonoidalIdeal PaperLib.CategoryTheory.MonoidalQuotient

/-! ### Part 1: `tnQuotPA n`, `f^{(j)}`, and vanishing of `f^{(2n + 2)}` -/

/-- The semisimplified Temperley-Lieb planar algebra at `A = tnBosonA n` (loop value
`tnDelta n = 2 cos (π / (2n + 3))`). -/
noncomputable abbrev tnQuotPA (n : ℕ) : UnshadedPlanarAlgebra :=
  spinTLQuotPA (tnBosonA n)

/-- Loop parameter of `SpinTL (tnBosonA n)` equals `tnDelta n`. -/
lemma delta_tnBosonA (n : ℕ) : SpinTL.delta (tnBosonA n) = tnDelta n := by
  rw [SpinTL.delta_eq_neg_A_sq]
  have hinv : (((tnBosonA n)⁻¹ : ℂˣ) : ℂ) ^ 2 = ((tnBosonA n : ℂ) ^ 2)⁻¹ := by
    rw [Units.val_inv_eq_inv_val, inv_pow]
  rw [hinv, neg_tnBosonA_sq_add_inv]

/-- Loop value in `tnQuotPA n` is `tnDelta n`. -/
lemma tnQuotPA_delta (n : ℕ) :
    (tnQuotPA n).comp (tnQuotPA n).cup (tnQuotPA n).cap = tnDelta n • (tnQuotPA n).id 0 := by
  rw [spinTLQuotPA_delta, delta_tnBosonA]

lemma jwUnits_tnBosonA {n j : ℕ} (hj : j ≤ 2 * n + 2) : JWUnits (tnBosonA n) j := by
  rw [jwUnits_iff]
  intro k hk
  rw [Finset.mem_Icc] at hk
  rw [delta_tnBosonA, ← tnQNum_def]
  exact isUnit_tnQNum hk.left (by omega)

private lemma delta_tnBosonA_ne_zero (n : ℕ) : SpinTL.delta (tnBosonA n) ≠ 0 := by
  rw [delta_tnBosonA, ← tnQNum_two]
  exact tnQNum_ne_zero (by omega) (by omega)

/-- In `tnQuotPA n`, `tnJwPA n m` equals the quotient image of `jwSpin (tnBosonA n) m` for
every `m`. -/
theorem tnQuotPA_jwPA_eq_jwQuot (n : ℕ) : ∀ m : ℕ,
    (tnQuotPA n).tnJwPA n m = (toSpinTLQuot (tnBosonA n)).map (jwSpin (tnBosonA n) m)
  | 0 => by
    rw [(tnQuotPA n).tnJwPA_zero, jwSpin_zero, CategoryTheory.Functor.map_id]; rfl
  | 1 => by
    rw [(tnQuotPA n).tnJwPA_one, jwSpin_one, CategoryTheory.Functor.map_id]; rfl
  | m + 2 => by
    have hw := jwSpin_add_two (tnBosonA n) m
    rw [delta_tnBosonA, ← tnQNum_def, ← tnQNum_def] at hw
    rw [(tnQuotPA n).tnJwPA_succ_succ, hw,
      Functor.map_sub, Functor.map_smul, Functor.map_comp, Functor.map_comp,
      ← spinTLQuotPA_eAt (tnBosonA n) (m + 2) m (by omega)]
    have hL : (tnQuotPA n).atPos 0 ((tnQuotPA n).tnJwPA n (m + 1)) 1 (by omega) (by omega) =
        (toSpinTLQuot (tnBosonA n)).map (jwLeft (tnBosonA n) (m + 1)) := by
      rw [(tnQuotPA n).atPos_zero_left, (tnQuotPA n).castHom_rfl,
        tnQuotPA_jwPA_eq_jwQuot n (m + 1)]
      -- `atPos 0 _ 1` in `spinTLQuotPA` is `sqTensor _ (𝟙 1)` by definition
      change sqTensor ((toSpinTLQuot (tnBosonA n)).map (jwSpin (tnBosonA n) (m + 1)))
          (𝟙 (sqObj (tnBosonA n) 1)) = _
      rw [show 𝟙 (sqObj (tnBosonA n) 1) =
            (toSpinTLQuot (tnBosonA n)).map (𝟙 (SpinTL.of (tnBosonA n) 1)) from
          (CategoryTheory.Functor.map_id _ _).symm,
        ← toSpinTLQuot_map_spTensor, spTensor_def, MonoidalCategory.tensorHom_id, jwLeft_def]
    rw [hL]; rfl

/-- The top Jones-Wenzl projection `f^{(2n + 2)}` vanishes in `tnQuotPA n`. -/
theorem tnQuotPA_jw_top_eq_zero (n : ℕ) : (tnQuotPA n).tnJwPA n (2 * n + 2) = 0 := by
  rw [tnQuotPA_jwPA_eq_jwQuot n (2 * n + 2)]
  refine ((SpinTL.negligibleIdeal (tnBosonA n)).toMorphismIdeal.quotientFunctor_map_eq_zero_iff).mpr
    (jwSpin_mem_negligible (delta_tnBosonA_ne_zero n) (jwUnits_tnBosonA le_rfl) ?_)
  rw [delta_tnBosonA, ← tnQNum_def, show 2 * n + 2 + 1 = 2 * n + 3 by omega, tnQNum_top_zero]

/-! ### Part 2: Ribbon twist on `f^{(2n + 1)}` -/

private lemma braiding_one_one_hom_tn (n : ℕ) :
    (β_ (SpinTL.of (tnBosonA n) 1) (SpinTL.of (tnBosonA n) 1)).hom =
      (tnBosonA n : ℂ) • 𝟙 (SpinTL.of (tnBosonA n) 1 ⊗ SpinTL.of (tnBosonA n) 1) +
        (((tnBosonA n)⁻¹ : ℂˣ) : ℂ) • (eqToHom (spOf_add (tnBosonA n) 1 1) ≫
          SpinTL.gen2 (tnBosonA n) ≫ eqToHom (spOf_add (tnBosonA n) 1 1).symm) := by
  rw [SpinTL.braiding_one_one, SpinTL.braid11_def]
  simp only [Preadditive.comp_add, Preadditive.add_comp, Linear.comp_smul, Linear.smul_comp,
    Category.id_comp, eqToHom_trans, eqToHom_refl]

private lemma drinfeldIso_inv_comp_jwSpin_top (n : ℕ) :
    (TauCeti.drinfeldIso (SpinTL.of (tnBosonA n) (2 * n + 1))).inv ≫
        jwSpin (tnBosonA n) (2 * n + 1) =
      jwSpin (tnBosonA n) (2 * n + 1) := by
  let X := SpinTL.of (tnBosonA n) (2 * n + 1)
  have htw := twist_comp_jwSpin_pow (tnBosonA n) (2 * n + 1) (jwUnits_tnBosonA (by omega))
  have hpow : (tnBosonA n : ℂ) ^ ((2 * n + 1) * (2 * n + 1 + 2)) = -1 := by
    have hbase : (tnBosonA n : ℂ) ^ (2 * n + 3) = -1 := by
      have h := tnBosonA_twist_over n
      have hexp : (tnBosonA n : ℂ) ^ 3 * (tnBosonA n : ℂ) ^ (2 * n) =
          (tnBosonA n : ℂ) ^ (2 * n + 3) := by rw [← pow_add]; congr 1; omega
      rw [neg_mul, hexp] at h
      linear_combination -h
    rw [show (2 * n + 1) * (2 * n + 1 + 2) = (2 * n + 3) * (2 * n + 1) by ring,
      pow_mul, hbase]
    simp [pow_add, pow_mul]
  rw [hpow, TauCeti.balancedOfBraidedPivotal_twist_hom_app, pivotalIsoApp_hom_spinTL] at htw
  have hodd : ((-1 : ℂ) ^ X.len) = -1 := by
    change (-1 : ℂ) ^ (2 * n + 1) = -1 -- `X.len` is `2 * n + 1`
    simp [pow_add, pow_mul]
  rw [Category.assoc] at htw
  -- restate `htw` with the twist as `(-1) ^ X.len • 𝟙 X` then `drinfeldIso.inv`
  change ((-1 : ℂ) ^ X.len • 𝟙 X) ≫ (TauCeti.drinfeldIso X).inv ≫ jwSpin (tnBosonA n) (2 * n + 1) =
    (-1 : ℂ) • jwSpin (tnBosonA n) (2 * n + 1) at htw
  rw [hodd, Linear.smul_comp, Category.id_comp] at htw
  have hneg := congrArg ((-1 : ℂ) • ·) htw
  simpa only [smul_smul, neg_mul_neg, one_mul, one_smul] using hneg

/-! ### Part 3: Undercrossing `tnQUnder` and `tnBosonExtData` -/

/-- Passing `2n + 1` strands under `m` strands in `tnQuotPA n` via `(β_{m, 2n + 1}).inv`. -/
noncomputable def tnQUnder (n m : ℕ) :
    (tnQuotPA n).Hom ((2 * n + 1) + m) (m + (2 * n + 1)) :=
  (toSpinTLQuot (tnBosonA n)).map
    (eqToHom (spOf_add (tnBosonA n) (2 * n + 1) m).symm ≫
      (β_ (SpinTL.of (tnBosonA n) m) (SpinTL.of (tnBosonA n) (2 * n + 1))).inv ≫
      eqToHom (spOf_add (tnBosonA n) m (2 * n + 1)))

private lemma atPos_zero_right_tn (P : UnshadedPlanarAlgebra) (l : ℕ) {a b m₁ m₂ : ℕ}
    (f : P.Hom a b) (h₁ : l + a + 0 = m₁) (h₂ : l + b + 0 = m₂) :
    P.atPos l f 0 h₁ h₂ =
      P.castHom (by omega : l + a = m₁) (by omega : l + b = m₂) (P.tensor (P.id l) f) := by
  rw [P.atPos_def, P.tensor_id_right]

private lemma braiding_one_one_inv_tn (n : ℕ) :
    (β_ (SpinTL.of (tnBosonA n) 1) (SpinTL.of (tnBosonA n) 1)).inv =
      (((tnBosonA n)⁻¹ : ℂˣ) : ℂ) • 𝟙 (SpinTL.of (tnBosonA n) 1 ⊗ SpinTL.of (tnBosonA n) 1) +
        (tnBosonA n : ℂ) • (eqToHom (spOf_add (tnBosonA n) 1 1) ≫
          SpinTL.gen2 (tnBosonA n) ≫ eqToHom (spOf_add (tnBosonA n) 1 1).symm) := by
  apply iso_inv_eq_sp
  have h11 : SpinTL.of (tnBosonA n) 1 ⊗ SpinTL.of (tnBosonA n) 1 = SpinTL.of (tnBosonA n) 2 :=
    spOf_add (tnBosonA n) 1 1
  rw [braiding_one_one_hom_tn n]
  have hgen_sq : SpinTL.gen2 (tnBosonA n) ≫ SpinTL.gen2 (tnBosonA n) =
      tnDelta n • SpinTL.gen2 (tnBosonA n) := by
    have hg := sp_gen2_sq (tnBosonA n)
    rwa [delta_tnBosonA] at hg
  simp only [Preadditive.add_comp, Preadditive.comp_add, Linear.smul_comp, Linear.comp_smul,
    smul_add, Category.id_comp, Category.comp_id, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
    smul_smul]
  have hA1 : (((tnBosonA n)⁻¹ : ℂˣ) : ℂ) * (tnBosonA n : ℂ) = 1 := by
    rw [Units.val_inv_eq_inv_val, inv_mul_cancel₀ (tnBosonA n).ne_zero]
  have hA2 : (((tnBosonA n)⁻¹ : ℂˣ) : ℂ) * (((tnBosonA n)⁻¹ : ℂˣ) : ℂ) +
      (tnBosonA n : ℂ) * (tnBosonA n : ℂ) +
      (tnBosonA n : ℂ) * (((tnBosonA n)⁻¹ : ℂˣ) : ℂ) * tnDelta n = 0 := by
    rw [mul_comm (tnBosonA n : ℂ) (((tnBosonA n)⁻¹ : ℂˣ) : ℂ), hA1, one_mul,
      ← delta_tnBosonA, SpinTL.delta_eq_neg_A_sq]
    ring
  rw [hA1, one_smul]
  set G : SpinTL.of (tnBosonA n) 1 ⊗ SpinTL.of (tnBosonA n) 1 ⟶
      SpinTL.of (tnBosonA n) 1 ⊗ SpinTL.of (tnBosonA n) 1 :=
    eqToHom h11 ≫ SpinTL.gen2 (tnBosonA n) ≫ eqToHom h11.symm
  have hG2 : eqToHom h11 ≫ SpinTL.gen2 (tnBosonA n) ≫ SpinTL.gen2 (tnBosonA n) ≫
      eqToHom h11.symm = tnDelta n • G := by
    rw [← Category.assoc (SpinTL.gen2 (tnBosonA n)), hgen_sq, Linear.smul_comp, Linear.comp_smul]
  rw [hG2, smul_smul]
  calc
    𝟙 _ + ((((tnBosonA n)⁻¹ : ℂˣ) : ℂ) * (((tnBosonA n)⁻¹ : ℂˣ) : ℂ)) • G +
        (((tnBosonA n : ℂ) * (tnBosonA n : ℂ)) • G +
          ((tnBosonA n : ℂ) * (((tnBosonA n)⁻¹ : ℂˣ) : ℂ) * tnDelta n) • G)
      = 𝟙 _ + ((((tnBosonA n)⁻¹ : ℂˣ) : ℂ) * (((tnBosonA n)⁻¹ : ℂˣ) : ℂ) +
          (tnBosonA n : ℂ) * (tnBosonA n : ℂ) +
          (tnBosonA n : ℂ) * (((tnBosonA n)⁻¹ : ℂˣ) : ℂ) * tnDelta n) • G := by module
    _ = 𝟙 _ := by rw [hA2, zero_smul, add_zero]

lemma tnQUnder_zero (n : ℕ) :
    tnQUnder n 0 =
      (tnQuotPA n).castHom (Nat.add_zero (2 * n + 1)).symm (Nat.zero_add (2 * n + 1)).symm
        ((tnQuotPA n).id (2 * n + 1)) := by
  rw [spinTLQuotPA_castHom_map (ha := (Nat.add_zero (2 * n + 1)).symm)
    (hb := (Nat.zero_add (2 * n + 1)).symm) (u := (tnQuotPA n).id (2 * n + 1))]
  unfold tnQUnder
  change (toSpinTLQuot (tnBosonA n)).map _ = -- cast of `id` as `map _ ≫ 𝟙 _ ≫ map _`
    (toSpinTLQuot (tnBosonA n)).map _ ≫ 𝟙 (sqObj (tnBosonA n) (2 * n + 1)) ≫
      (toSpinTLQuot (tnBosonA n)).map _
  rw [Category.id_comp, ← Functor.map_comp]
  apply congrArg (toSpinTLQuot (tnBosonA n)).map
  have h0 : SpinTL.of (tnBosonA n) 0 = 𝟙_ (SpinTL (tnBosonA n)) := rfl
  have hinv : (β_ (SpinTL.of (tnBosonA n) 0) (SpinTL.of (tnBosonA n) (2 * n + 1))).inv =
      eqToHom (SpinTL.ext (by simp only [SpinTL.tensorObj_len, SpinTL.len_of]; omega)) := by
    apply iso_inv_eq_sp
    rw [braiding_hom_eq_of_eq_spin h0 rfl, braiding_tensorUnit_left, leftUnitor_hom_eq_spin,
      rightUnitor_inv_eq_spin]
    simp only [Category.assoc, Category.id_comp, eqToHom_trans, eqToHom_refl]
  rw [hinv]
  simp only [eqToHom_trans]

lemma tnQUnder_add (n m₁ m₂ : ℕ) :
    tnQUnder n (m₁ + m₂) =
      (tnQuotPA n).comp
        ((tnQuotPA n).atPos 0 (tnQUnder n m₁) m₂ (by omega)
          (by omega : 0 + (m₁ + (2 * n + 1)) + m₂ = m₁ + ((2 * n + 1) + m₂)))
        ((tnQuotPA n).atPos m₁ (tnQUnder n m₂) 0 (by omega) (by omega)) := by
  let T := tnQuotPA n
  set k := 2 * n + 1
  rw [T.atPos_zero_left, atPos_zero_right_tn, spinTLQuotPA_castHom_map, spinTLQuotPA_castHom_map]
  unfold tnQUnder
  change (toSpinTLQuot (tnBosonA n)).map _ = -- `atPos` sides as `map ≫ sqTensor ≫ map`
    ((toSpinTLQuot (tnBosonA n)).map _ ≫
      sqTensor ((toSpinTLQuot (tnBosonA n)).map _) (𝟙 (sqObj (tnBosonA n) m₂)) ≫
      (toSpinTLQuot (tnBosonA n)).map _) ≫
    ((toSpinTLQuot (tnBosonA n)).map _ ≫
      sqTensor (𝟙 (sqObj (tnBosonA n) m₁)) ((toSpinTLQuot (tnBosonA n)).map _) ≫
      (toSpinTLQuot (tnBosonA n)).map _)
  rw [show 𝟙 (sqObj (tnBosonA n) m₁) =
        (toSpinTLQuot (tnBosonA n)).map (𝟙 (SpinTL.of (tnBosonA n) m₁)) from
      (CategoryTheory.Functor.map_id _ _).symm,
    show 𝟙 (sqObj (tnBosonA n) m₂) = -- `𝟙` on `sqObj` as the image of `𝟙` in `SpinTL`
        (toSpinTLQuot (tnBosonA n)).map (𝟙 (SpinTL.of (tnBosonA n) m₂)) from
      (CategoryTheory.Functor.map_id _ _).symm,
    ← toSpinTLQuot_map_spTensor, ← toSpinTLQuot_map_spTensor]
  simp only [← Functor.map_comp]
  apply congrArg (toSpinTLQuot (tnBosonA n)).map
  rw [spTensor_def, spTensor_def]
  have hm : SpinTL.of (tnBosonA n) (m₁ + m₂) =
      SpinTL.of (tnBosonA n) m₁ ⊗ SpinTL.of (tnBosonA n) m₂ := (spOf_add (tnBosonA n) m₁ m₂).symm
  have hbr : (β_ (SpinTL.of (tnBosonA n) (m₁ + m₂)) (SpinTL.of (tnBosonA n) k)).inv =
      eqToHom (congrArg (SpinTL.of (tnBosonA n) k ⊗ ·) hm) ≫
      (β_ (SpinTL.of (tnBosonA n) m₁ ⊗ SpinTL.of (tnBosonA n) m₂) (SpinTL.of (tnBosonA n) k)).inv ≫
      eqToHom (congrArg (· ⊗ SpinTL.of (tnBosonA n) k) hm.symm) := by
    apply iso_inv_eq_sp
    rw [braiding_hom_eq_of_eq_spin hm rfl]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
      Iso.hom_inv_id_assoc, eqToHom_trans]
  rw [hbr, braiding_inv_hexagon_reverse_sp, associator_hom_eq_spin, associator_inv_eq_spin,
    associator_inv_eq_spin]
  simp only [MonoidalCategory.tensorHom_id, MonoidalCategory.id_tensorHom,
    MonoidalCategory.comp_whiskerRight, MonoidalCategory.whiskerLeft_comp,
    MonoidalCategory.eqToHom_whiskerRight, MonoidalCategory.whiskerLeft_eqToHom,
    Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
  dsimp only [k]

lemma tnQUnder_natural {n a b : ℕ} (f : (tnQuotPA n).Hom a b) :
    (tnQuotPA n).comp
        ((tnQuotPA n).atPos (2 * n + 1) f 0 (by omega) (by omega))
        (tnQUnder n b) =
      (tnQuotPA n).comp (tnQUnder n a)
        ((tnQuotPA n).atPos 0 f (2 * n + 1) (by omega) (by omega)) := by
  let T := tnQuotPA n
  set k := 2 * n + 1
  rcases toSpinTLQuot_surjective f with ⟨f', hf'⟩
  rw [atPos_zero_right_tn, T.atPos_zero_left, spinTLQuotPA_castHom_map, spinTLQuotPA_castHom_map,
    ← hf']
  unfold tnQUnder
  change ((toSpinTLQuot (tnBosonA n)).map _ ≫ -- `atPos` sides as `map ≫ sqTensor ≫ map`
      sqTensor (𝟙 (sqObj (tnBosonA n) k)) ((toSpinTLQuot (tnBosonA n)).map f') ≫
      (toSpinTLQuot (tnBosonA n)).map _) ≫ (toSpinTLQuot (tnBosonA n)).map _ =
    (toSpinTLQuot (tnBosonA n)).map _ ≫ ((toSpinTLQuot (tnBosonA n)).map _ ≫
      sqTensor ((toSpinTLQuot (tnBosonA n)).map f') (𝟙 (sqObj (tnBosonA n) k)) ≫
      (toSpinTLQuot (tnBosonA n)).map _)
  rw [show 𝟙 (sqObj (tnBosonA n) k) =
        (toSpinTLQuot (tnBosonA n)).map (𝟙 (SpinTL.of (tnBosonA n) k)) from
      (CategoryTheory.Functor.map_id _ _).symm,
    ← toSpinTLQuot_map_spTensor, ← toSpinTLQuot_map_spTensor]
  simp only [← Functor.map_comp]
  apply congrArg (toSpinTLQuot (tnBosonA n)).map
  rw [spTensor_def, spTensor_def]
  have hnat := BraidedCategory.braiding_inv_naturality_right (SpinTL.of (tnBosonA n) k) f'
  dsimp only [k] at hnat ⊢
  simp only [MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_id,
    Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Category.comp_id]
  rw [← Category.assoc (SpinTL.of (tnBosonA n) (2 * n + 1) ◁ f'), hnat, Category.assoc]

lemma tnQUnder_abs_left (n m : ℕ) :
    (tnQuotPA n).comp
        ((tnQuotPA n).atPos 0 ((tnQuotPA n).tnJwPA n (2 * n + 1)) m (by omega) (by omega))
        (tnQUnder n m) =
      (tnQuotPA n).comp (tnQUnder n m)
        ((tnQuotPA n).atPos m ((tnQuotPA n).tnJwPA n (2 * n + 1)) 0 (by omega) (by omega)) := by
  let T := tnQuotPA n
  set k := 2 * n + 1
  rw [T.atPos_zero_left, atPos_zero_right_tn, spinTLQuotPA_castHom_map, spinTLQuotPA_castHom_map,
    tnQuotPA_jwPA_eq_jwQuot]
  unfold tnQUnder
  change ((toSpinTLQuot (tnBosonA n)).map _ ≫ -- `atPos` sides as `map ≫ sqTensor ≫ map`
      sqTensor ((toSpinTLQuot (tnBosonA n)).map (jwSpin (tnBosonA n) k))
        (𝟙 (sqObj (tnBosonA n) m)) ≫
      (toSpinTLQuot (tnBosonA n)).map _) ≫ (toSpinTLQuot (tnBosonA n)).map _ =
    (toSpinTLQuot (tnBosonA n)).map _ ≫ ((toSpinTLQuot (tnBosonA n)).map _ ≫
      sqTensor (𝟙 (sqObj (tnBosonA n) m))
        ((toSpinTLQuot (tnBosonA n)).map (jwSpin (tnBosonA n) k)) ≫
      (toSpinTLQuot (tnBosonA n)).map _)
  rw [show 𝟙 (sqObj (tnBosonA n) m) =
        (toSpinTLQuot (tnBosonA n)).map (𝟙 (SpinTL.of (tnBosonA n) m)) from
      (CategoryTheory.Functor.map_id _ _).symm,
    ← toSpinTLQuot_map_spTensor, ← toSpinTLQuot_map_spTensor]
  simp only [← Functor.map_comp]
  apply congrArg (toSpinTLQuot (tnBosonA n)).map
  rw [spTensor_def, spTensor_def]
  have hnat :=
    BraidedCategory.braiding_inv_naturality_left (jwSpin (tnBosonA n) k) (SpinTL.of (tnBosonA n) m)
  dsimp only [k] at hnat ⊢
  simp only [MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_id,
    Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Category.comp_id]
  rw [← Category.assoc (jwSpin (tnBosonA n) (2 * n + 1) ▷ SpinTL.of (tnBosonA n) m), hnat,
    Category.assoc]

lemma tnBosonCup_comp_tnQUnder_self (n : ℕ) :
    (tnQuotPA n).comp (tnBosonCup (tnQuotPA n) n) (tnQUnder n (2 * n + 1)) =
      tnBosonCup (tnQuotPA n) n := by
  set k := 2 * n + 1
  let X := SpinTL.of (tnBosonA n) k
  rw [tnBosonCup_def, spinTLQuotPA_nestedCup, tnQuotPA_jwPA_eq_jwQuot]
  unfold tnQUnder
  change ((toSpinTLQuot (tnBosonA n)).map _ ≫ -- `tnBosonCup` as `map _ ≫ sqTensor jw jw`
      sqTensor ((toSpinTLQuot (tnBosonA n)).map (jwSpin (tnBosonA n) k))
        ((toSpinTLQuot (tnBosonA n)).map (jwSpin (tnBosonA n) k))) ≫
      (toSpinTLQuot (tnBosonA n)).map _ =
    (toSpinTLQuot (tnBosonA n)).map _ ≫
      sqTensor ((toSpinTLQuot (tnBosonA n)).map (jwSpin (tnBosonA n) k))
        ((toSpinTLQuot (tnBosonA n)).map (jwSpin (tnBosonA n) k))
  rw [← toSpinTLQuot_map_spTensor]
  simp only [← Functor.map_comp]
  apply congrArg (toSpinTLQuot (tnBosonA n)).map
  rw [spNestedCup_def, spTensor_def]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  have hcd := (TauCeti.coevaluation_comp_drinfeldIso_inv (X := X)).symm
  change SpinTL.nestedCup (tnBosonA n) X ≫ (β_ X X).inv = -- `hcd` with `η_ X` as `nestedCup`
    SpinTL.nestedCup (tnBosonA n) X ≫ (X ◁ (TauCeti.drinfeldIso X).inv) at hcd
  set F := jwSpin (tnBosonA n) k with hF
  have hcup_braid : SpinTL.nestedCup (tnBosonA n) X ≫ (F ⊗ₘ F) ≫ (β_ X X).inv =
      SpinTL.nestedCup (tnBosonA n) X ≫ (F ⊗ₘ F) := by
    calc
      SpinTL.nestedCup (tnBosonA n) X ≫ (F ⊗ₘ F) ≫ (β_ X X).inv
          = SpinTL.nestedCup (tnBosonA n) X ≫ (β_ X X).inv ≫ (F ⊗ₘ F) := by
            rw [BraidedCategory.braiding_inv_naturality]
      _ = SpinTL.nestedCup (tnBosonA n) X ≫ (X ◁ (TauCeti.drinfeldIso X).inv) ≫
            (F ⊗ₘ F) := by rw [← Category.assoc, hcd, Category.assoc]
      _ = SpinTL.nestedCup (tnBosonA n) X ≫
            (F ⊗ₘ ((TauCeti.drinfeldIso X).inv ≫ F)) := by
            rw [tensorHom_def', ← MonoidalCategory.whiskerLeft_comp_assoc, ← tensorHom_def']
      _ = SpinTL.nestedCup (tnBosonA n) X ≫ (F ⊗ₘ F) := by
            rw [hF, drinfeldIso_inv_comp_jwSpin_top n]
  have hrew := congrArg (eqToHom (spOf_zero (tnBosonA n)) ≫ · ≫
      eqToHom (spOf_add (tnBosonA n) k k)) hcup_braid
  simpa only [Category.assoc] using hrew

lemma tnQUnder_self_comp_tnBosonCap (n : ℕ) :
    (tnQuotPA n).comp (tnQUnder n (2 * n + 1)) (tnBosonCap (tnQuotPA n) n) =
      tnBosonCap (tnQuotPA n) n := by
  let T := tnQuotPA n
  set k := 2 * n + 1
  set qP := T.tnJwPA n k
  have hpp : T.comp (T.tensor qP qP) (tnQUnder n k) = T.tensor qP qP := by
    rw [← tnBosonCap_comp_cup (tnQuotPA_delta n) (tnQuotPA_jw_top_eq_zero n),
      T.comp_assoc, tnBosonCup_comp_tnQUnder_self n]
  have h1 : T.comp (tnQUnder n k) (T.tensor qP qP) = T.tensor qP qP := by
    rw [T.tensor_eq_comp_atPos qP qP, ← T.comp_assoc, ← tnQUnder_natural qP,
      T.comp_assoc (T.atPos k qP 0 _ _), ← tnQUnder_abs_left n k, ← T.comp_assoc]
    have hc := T.atPos_comm 0 qP 0 qP 0
      (by omega : 0 + k + (0 + k + 0) = k + k) (by omega : 0 + k + (0 + k + 0) = k + k)
      (by omega : 0 + k + 0 + k + 0 = k + k) (by omega : 0 + k + 0 + k + 0 = k + k)
    rw [T.atPos_congr_lr rfl (by omega : 0 + k + 0 = k),
      T.atPos_congr_lr (by omega : 0 + k + 0 = k) rfl] at hc
    rw [← hc, ← T.tensor_eq_comp_atPos qP qP, hpp]
  rw [tnBosonCap_def, ← T.comp_assoc, h1]

lemma tnBosonCup_pass_under (n m : ℕ) :
    (tnQuotPA n).comp
        ((tnQuotPA n).atPos 0 (tnBosonCup (tnQuotPA n) n) m (by omega)
          (by omega : 0 + ((2 * n + 1) + (2 * n + 1)) + m = (2 * n + 1) + ((2 * n + 1) + m)))
        ((tnQuotPA n).comp
          ((tnQuotPA n).atPos (2 * n + 1) (tnQUnder n m) 0 (by omega)
            (by omega : (2 * n + 1) + (m + (2 * n + 1)) + 0 = ((2 * n + 1) + m) + (2 * n + 1)))
          ((tnQuotPA n).atPos 0 (tnQUnder n m) (2 * n + 1) (by omega)
            (by omega : 0 + (m + (2 * n + 1)) + (2 * n + 1) = m + ((2 * n + 1) + (2 * n + 1))))) =
      (tnQuotPA n).atPos m (tnBosonCup (tnQuotPA n) n) 0 (by omega : m + 0 + 0 = m)
        (by omega : m + ((2 * n + 1) + (2 * n + 1)) + 0 = m + ((2 * n + 1) + (2 * n + 1))) := by
  let T := tnQuotPA n
  set k := 2 * n + 1
  rw [T.atPos_zero_left, atPos_zero_right_tn, T.atPos_zero_left, atPos_zero_right_tn,
    spinTLQuotPA_castHom_map, spinTLQuotPA_castHom_map, spinTLQuotPA_castHom_map,
    spinTLQuotPA_castHom_map, tnBosonCup_def, spinTLQuotPA_nestedCup, tnQuotPA_jwPA_eq_jwQuot]
  unfold tnQUnder
  change ((toSpinTLQuot (tnBosonA n)).map _ ≫ -- `atPos` sides as `map ≫ sqTensor ≫ map`
      sqTensor ((toSpinTLQuot (tnBosonA n)).map _ ≫
        sqTensor ((toSpinTLQuot (tnBosonA n)).map (jwSpin (tnBosonA n) k))
          ((toSpinTLQuot (tnBosonA n)).map (jwSpin (tnBosonA n) k)))
        (𝟙 (sqObj (tnBosonA n) m)) ≫
      (toSpinTLQuot (tnBosonA n)).map _) ≫
      (((toSpinTLQuot (tnBosonA n)).map _ ≫
        sqTensor (𝟙 (sqObj (tnBosonA n) k)) ((toSpinTLQuot (tnBosonA n)).map _) ≫
        (toSpinTLQuot (tnBosonA n)).map _) ≫
      ((toSpinTLQuot (tnBosonA n)).map _ ≫
        sqTensor ((toSpinTLQuot (tnBosonA n)).map _) (𝟙 (sqObj (tnBosonA n) k)) ≫
        (toSpinTLQuot (tnBosonA n)).map _)) =
    (toSpinTLQuot (tnBosonA n)).map _ ≫
      sqTensor (𝟙 (sqObj (tnBosonA n) m))
        ((toSpinTLQuot (tnBosonA n)).map _ ≫
          sqTensor ((toSpinTLQuot (tnBosonA n)).map (jwSpin (tnBosonA n) k))
            ((toSpinTLQuot (tnBosonA n)).map (jwSpin (tnBosonA n) k))) ≫
      (toSpinTLQuot (tnBosonA n)).map _
  rw [show 𝟙 (sqObj (tnBosonA n) m) =
        (toSpinTLQuot (tnBosonA n)).map (𝟙 (SpinTL.of (tnBosonA n) m)) from
      (CategoryTheory.Functor.map_id _ _).symm,
    show 𝟙 (sqObj (tnBosonA n) k) = -- `𝟙` on `sqObj` as the image of `𝟙` in `SpinTL`
        (toSpinTLQuot (tnBosonA n)).map (𝟙 (SpinTL.of (tnBosonA n) k)) from
      (CategoryTheory.Functor.map_id _ _).symm,
    ← toSpinTLQuot_map_spTensor, ← Functor.map_comp,
    ← toSpinTLQuot_map_spTensor, ← toSpinTLQuot_map_spTensor,
    ← toSpinTLQuot_map_spTensor, ← toSpinTLQuot_map_spTensor]
  simp only [← Functor.map_comp]
  apply congrArg (toSpinTLQuot (tnBosonA n)).map
  rw [spNestedCup_def, spTensor_def, spTensor_def, spTensor_def, spTensor_def, spTensor_def]
  let X := SpinTL.of (tnBosonA n) k
  let M := SpinTL.of (tnBosonA n) m
  let c : 𝟙_ (SpinTL (tnBosonA n)) ⟶ X ⊗ X :=
    SpinTL.nestedCup (tnBosonA n) X ≫ (jwSpin (tnBosonA n) k ⊗ₘ jwSpin (tnBosonA n) k)
  have hnat := BraidedCategory.braiding_inv_naturality_left c M
  have hbr0 : (β_ M (𝟙_ (SpinTL (tnBosonA n)))).inv = (λ_ M).hom ≫ (ρ_ M).inv := by
    apply iso_inv_eq_sp
    rw [braiding_tensorUnit_right, Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id]
  rw [hbr0, braiding_inv_hexagon_forward_sp M X X] at hnat
  simp only [MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_id,
    MonoidalCategory.comp_whiskerRight, MonoidalCategory.whiskerLeft_comp,
    MonoidalCategory.eqToHom_whiskerRight, MonoidalCategory.whiskerLeft_eqToHom,
    associator_hom_eq_spin, associator_inv_eq_spin, leftUnitor_hom_eq_spin, rightUnitor_inv_eq_spin,
    Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Category.comp_id] at hnat ⊢
  have hnat' := congrArg
    (eqToHom (SpinTL.ext (show (SpinTL.of (tnBosonA n) m).len =
      (𝟙_ (SpinTL (tnBosonA n)) ⊗ M).len by
      simp only [M, SpinTL.tensorObj_len, SpinTL.tensorUnit_len, SpinTL.len_of]; omega)) ≫ · ≫
    eqToHom (SpinTL.ext (show (M ⊗ (X ⊗ X)).len = (SpinTL.of (tnBosonA n) (m + (k + k))).len by
      simp only [X, M, SpinTL.tensorObj_len, SpinTL.len_of]))) hnat
  dsimp only [c, X, M, k] at hnat' ⊢
  simp only [MonoidalCategory.comp_whiskerRight, MonoidalCategory.whiskerLeft_comp,
    Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
    Category.id_comp, Category.comp_id] at hnat' ⊢
  exact hnat'

/-! ### Part 4: Single-strand pass `tnQUnder n 1` and rotation twist `= 1` -/

private lemma tnQUnder_one_gen (n : ℕ) : ∀ m : ℕ,
    (toSpinTLQuot (tnBosonA n)).map
        (eqToHom (spOf_add (tnBosonA n) m 1).symm ≫
          (β_ (SpinTL.of (tnBosonA n) 1) (SpinTL.of (tnBosonA n) m)).inv ≫
          eqToHom (spOf_add (tnBosonA n) 1 m)) =
      (tnQuotPA n).passOverRightInv (tnBosonA n : ℂ) m
  | 0 => by
    rw [(tnQuotPA n).passOverRightInv_zero]
    -- LHS is a `toSpinTLQuot` image, RHS is `𝟙` on `sqObj _ 1`
    change (toSpinTLQuot (tnBosonA n)).map _ = 𝟙 (sqObj (tnBosonA n) 1)
    rw [show 𝟙 (sqObj (tnBosonA n) 1) =
          (toSpinTLQuot (tnBosonA n)).map (𝟙 (SpinTL.of (tnBosonA n) 1)) from
        (CategoryTheory.Functor.map_id _ _).symm]
    apply congrArg (toSpinTLQuot (tnBosonA n)).map
    have h0 : SpinTL.of (tnBosonA n) 0 = 𝟙_ (SpinTL (tnBosonA n)) := rfl
    have hinv : (β_ (SpinTL.of (tnBosonA n) 1) (SpinTL.of (tnBosonA n) 0)).inv =
        eqToHom (SpinTL.ext (by simp only [SpinTL.tensorObj_len, SpinTL.len_of])) := by
      apply iso_inv_eq_sp
      rw [braiding_hom_eq_of_eq_spin rfl h0, braiding_tensorUnit_right,
        rightUnitor_hom_eq_spin, leftUnitor_inv_eq_spin]
      have h10 : (𝟙 ({ len := (SpinTL.of (tnBosonA n) 1).len + 0 } : SpinTL (tnBosonA n))) =
          𝟙 (SpinTL.of (tnBosonA n) 1 ⊗ 𝟙_ (SpinTL (tnBosonA n))) := rfl
      simp only [h10, Category.id_comp, eqToHom_trans, eqToHom_refl]
    rw [hinv]; simp only [eqToHom_trans, eqToHom_refl]
  | m + 1 => by
    let T := tnQuotPA n
    rw [T.passOverRightInv_succ, atPos_zero_right_tn, T.atPos_zero_left, spinTLQuotPA_castHom_map,
      spinTLQuotPA_castHom_map, ← tnQUnder_one_gen n m]
    have hunder : T.underCrossing (tnBosonA n : ℂ) =
        (toSpinTLQuot (tnBosonA n)).map
          (eqToHom (spOf_add (tnBosonA n) 1 1).symm ≫
            (β_ (SpinTL.of (tnBosonA n) 1) (SpinTL.of (tnBosonA n) 1)).inv ≫
            eqToHom (spOf_add (tnBosonA n) 1 1)) := by
      rw [T.underCrossing_eq_overCrossing_inv, T.overCrossing_def, inv_inv,
        show T.comp T.cap T.cup = T.eAt 2 0 (by omega) from by
          rw [T.eAt_def, T.atPos_zero_zero],
        spinTLQuotPA_eAt (tnBosonA n) 2 0 (by omega), braiding_one_one_inv_tn n]
      have hg2 : SpinTL.genAt (tnBosonA n) 2 ⟨0, by omega⟩ = SpinTL.gen2 (tnBosonA n) := by
        apply SpinTL.hom_ext
        -- compare `SpinTL` morphisms via their underlying `.val` matrices
        change (SpinTL.genAt (tnBosonA n) 2 ⟨0, by omega⟩).val = spHomMat (SpinTL.gen2 (tnBosonA n))
        rw [sp_gen2_val_eq, SpinTL.genAt_val]
        ext s t
        simp only [spinGenerator_apply, Matrix.mul_apply, SpinTL.cupMat_apply, SpinTL.capMat_apply,
          Finset.univ_unique, Finset.sum_singleton]
        split_ifs with h
        · rfl
        · exfalso; apply h; intro l hl; fin_cases l <;> simp at hl
      rw [hg2]
      change (((tnBosonA n : ℂ)⁻¹) • (toSpinTLQuot (tnBosonA n)).map -- `A⁻¹ • 𝟙 + A • gen2` images
            (𝟙 (SpinTL.of (tnBosonA n) 2)) +
          (tnBosonA n : ℂ) • (toSpinTLQuot (tnBosonA n)).map (SpinTL.gen2 (tnBosonA n))) = _
      rw [Preadditive.add_comp, Preadditive.comp_add, Linear.smul_comp, Linear.comp_smul,
        Linear.smul_comp, Linear.comp_smul, Category.id_comp, eqToHom_trans, eqToHom_refl,
        Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
        Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id, Functor.map_add,
        Functor.map_smul, Functor.map_smul, Units.val_inv_eq_inv_val]
    rw [hunder]
    change (toSpinTLQuot (tnBosonA n)).map _ = -- `atPos` sides as `map ≫ sqTensor ≫ map`
      ((toSpinTLQuot (tnBosonA n)).map _ ≫
        sqTensor (𝟙 (sqObj (tnBosonA n) m)) ((toSpinTLQuot (tnBosonA n)).map _) ≫
        (toSpinTLQuot (tnBosonA n)).map _) ≫
      ((toSpinTLQuot (tnBosonA n)).map _ ≫
        sqTensor ((toSpinTLQuot (tnBosonA n)).map _) (𝟙 (sqObj (tnBosonA n) 1)) ≫
        (toSpinTLQuot (tnBosonA n)).map _)
    rw [show 𝟙 (sqObj (tnBosonA n) m) =
          (toSpinTLQuot (tnBosonA n)).map (𝟙 (SpinTL.of (tnBosonA n) m)) from
        (CategoryTheory.Functor.map_id _ _).symm,
      show 𝟙 (sqObj (tnBosonA n) 1) = -- `𝟙` on `sqObj` as the image of `𝟙` in `SpinTL`
          (toSpinTLQuot (tnBosonA n)).map (𝟙 (SpinTL.of (tnBosonA n) 1)) from
        (CategoryTheory.Functor.map_id _ _).symm,
      ← toSpinTLQuot_map_spTensor, ← toSpinTLQuot_map_spTensor]
    simp only [← Functor.map_comp]
    apply congrArg (toSpinTLQuot (tnBosonA n)).map
    rw [spTensor_def, spTensor_def]
    have hm1 : SpinTL.of (tnBosonA n) (m + 1) =
        SpinTL.of (tnBosonA n) m ⊗ SpinTL.of (tnBosonA n) 1 := (spOf_add (tnBosonA n) m 1).symm
    have hbr : (β_ (SpinTL.of (tnBosonA n) 1) (SpinTL.of (tnBosonA n) (m + 1))).inv =
        eqToHom (congrArg (· ⊗ SpinTL.of (tnBosonA n) 1) hm1) ≫
        (β_ (SpinTL.of (tnBosonA n) 1) (SpinTL.of (tnBosonA n) m ⊗ SpinTL.of (tnBosonA n) 1)).inv ≫
        eqToHom (congrArg (SpinTL.of (tnBosonA n) 1 ⊗ ·) hm1.symm) := by
      apply iso_inv_eq_sp
      rw [braiding_hom_eq_of_eq_spin rfl hm1]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
        Iso.hom_inv_id_assoc, eqToHom_trans]
    rw [hbr, braiding_inv_hexagon_forward_sp, associator_hom_eq_spin, associator_inv_eq_spin,
      associator_hom_eq_spin]
    simp only [MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_id,
      MonoidalCategory.whiskerLeft_comp, MonoidalCategory.comp_whiskerRight,
      MonoidalCategory.whiskerLeft_eqToHom, MonoidalCategory.eqToHom_whiskerRight,
      Category.assoc, eqToHom_trans_assoc, eqToHom_trans]

/-- Single-strand undercrossing `tnQUnder n 1` equals `passOverRightInv (tnBosonA n) (2n + 1)`. -/
lemma tnQUnder_one_eq_passOverRightInv (n : ℕ) :
    tnQUnder n 1 = (tnQuotPA n).passOverRightInv (tnBosonA n : ℂ) (2 * n + 1) :=
  tnQUnder_one_gen n (2 * n + 1)

/-- Pulling a single strand around `f^{(2n + 1)}` via `tnQUnder n 1` gives `+1 • f^{(2n + 1)}`. -/
theorem tnQUnder_one_rot_twist (n : ℕ) :
    let T := tnQuotPA n
    let k := 2 * n + 1
    T.comp (T.tnJwPA n k)
      (T.comp (T.atPos k T.cup 0 (by omega) (by omega : k + 2 + 0 = k + 2))
        (T.comp (T.atPos 0 (tnQUnder n 1) 1 (by omega) (by omega : 0 + (1 + k) + 1 = k + 2))
          (T.atPos 0 T.cap k (by omega) (by omega : 0 + 0 + k = k)))) =
      T.tnJwPA n k := by
  dsimp only
  rw [tnQUnder_one_eq_passOverRightInv]
  have hδA : (tnQuotPA n).comp (tnQuotPA n).cup (tnQuotPA n).cap =
      (-((tnBosonA n : ℂ) ^ 2 + (tnBosonA n : ℂ)⁻¹ ^ 2)) • (tnQuotPA n).id 0 := by
    rw [tnQuotPA_delta, ← neg_tnBosonA_sq_add_inv, inv_pow]
  have htw := (tnQuotPA n).uncappable_passOverRightInv_twist (tnBosonA n).ne_zero hδA
    (k := 2 * n + 1) (by omega) ((tnQuotPA n).tnJwPA n (2 * n + 1))
    (fun i hi ↦ (tnQuotPA n).tnJwPA_comp_atPos_cap (tnQuotPA_delta n) (by omega) hi)
  rw [htw, show 2 * n + 1 - 1 = 2 * n by omega, tnBosonA_twist_over n, one_smul]

/-! ### Part 5: `tnBosonExtData`, `TnEvalModel`, `tnSModel`, and consistency -/

/-- The `BosonExtData` package for the $T_n$ tadpole planar algebra (Appendix A):
`P = tnQuotPA n`, `k = 2n + 1`, `c = [n + 1]_q`, `qP = f^{(2n + 1)}`. -/
noncomputable abbrev tnBosonExtData (n : ℕ) : BosonExtData where
  P := tnQuotPA n
  k := 2 * n + 1
  c := tnQNum n (n + 1)
  qP := (tnQuotPA n).tnJwPA n (2 * n + 1)
  qUnder := tnQUnder n
  qBosonCup := tnBosonCup (tnQuotPA n) n
  qBosonCap := tnBosonCap (tnQuotPA n) n
  qBosonCup_eq := tnBosonCup_def (tnQuotPA n) n
  qP_idem := (tnQuotPA n).tnJwPA_idem (tnQuotPA_delta n) (by omega)
  qP_rightMate := rightMate_tnJwPA (tnQuotPA_delta n) (by omega)
  qBosonCap_abs_left := tnBosonCap_abs_left (tnQuotPA_delta n)
  qBosonCap_abs_right := tnBosonCap_abs_right (tnQuotPA_delta n)
  qBoson_zig_left := tnBoson_zig_left (tnQuotPA_delta n)
  qBoson_zig_right := tnBoson_zig_right (tnQuotPA_delta n)
  qBoson_reassoc := tnBoson_reassoc (tnQuotPA_delta n) (tnQuotPA_jw_top_eq_zero n)
  qUnder_zero := tnQUnder_zero n
  qUnder_add := tnQUnder_add n
  qUnder_natural := tnQUnder_natural
  qUnder_abs_left := tnQUnder_abs_left n
  qBosonCup_comp_qUnder_self := tnBosonCup_comp_tnQUnder_self n
  qUnder_self_comp_qBosonCap := tnQUnder_self_comp_tnBosonCap n
  qBosonCup_pass_under := tnBosonCup_pass_under n

/-- The `ℤ/2`-graded simple-current evaluation planar algebra for $T_n$ (Appendix A). -/
noncomputable abbrev TnEvalModel (n : ℕ) : UnshadedPlanarAlgebra :=
  (tnBosonExtData n).toPA

/-- The even-sector inclusion `tnQuotPA n → TnEvalModel n`. -/
noncomputable abbrev tnQuotToEvalModel (n : ℕ) : PAHom (tnQuotPA n) (TnEvalModel n) :=
  (tnBosonExtData n).ofEvenHom

private lemma tnEvalHom_ext {n a b : ℕ} {x y : (TnEvalModel n).Hom a b}
    (h1 : x.fst = y.fst) (h2 : x.snd.val = y.snd.val) : x = y :=
  Prod.ext h1 (Subtype.ext h2)

/-- The image of the odd generator `S : 0 → 2n + 1` in `TnEvalModel n`. -/
noncomputable def tnSModel (n : ℕ) : (TnEvalModel n).Hom 0 (2 * n + 1) :=
  (0, ⟨(tnQuotPA n).castHom (Nat.add_zero (2 * n + 1)).symm rfl
      ((tnQuotPA n).tnJwPA n (2 * n + 1)),
    (mem_bosonOddHom_iff (D := tnBosonExtData n)).mpr (by
      simpa only [(tnQuotPA n).atPos_zero_zero, (tnQuotPA n).castHom_rfl] using
        (tnQuotPA n).tnJwPA_idem (tnQuotPA_delta n) (by omega))⟩)

/-- Relation (1) in `TnEvalModel n`: loop value equals `tnDelta n = 2 cos (π / (2n + 3))`. -/
theorem tnEvalModel_delta (n : ℕ) :
    (TnEvalModel n).comp (TnEvalModel n).cup (TnEvalModel n).cap =
      tnDelta n • (TnEvalModel n).id 0 := by
  rw [← (tnQuotToEvalModel n).map_cup, ← (tnQuotToEvalModel n).map_cap,
    ← (tnQuotToEvalModel n).map_comp, tnQuotPA_delta n, LinearMap.map_smul,
    (tnQuotToEvalModel n).map_id]

/-- Relation (2) (sharp form) in `TnEvalModel n`: 1-click rotation fixes `tnSModel n`
(`rot S = S`). -/
theorem tnEvalModel_rotS (n : ℕ) :
    (TnEvalModel n).rot (tnSModel n) = tnSModel n := by
  set k := 2 * n + 1
  rw [(TnEvalModel n).rot_def]
  have hs1 : (tnSModel n).fst = 0 := rfl
  have hs2 : (tnSModel n).snd.val =
      (tnQuotPA n).castHom (Nat.add_zero k).symm rfl ((tnQuotPA n).tnJwPA n k) := rfl
  have hcap1 : ((TnEvalModel n).atPos 0 (TnEvalModel n).cap k
      (by omega : 0 + 2 + k = (2 * n) + 3)
      (by omega : 0 + 0 + k = k)).fst =
      (tnQuotPA n).atPos 0 (tnQuotPA n).cap k (by omega) (by omega) := by
    rw [bosonExt_atPos_fst (D := tnBosonExtData n), bosonExt_cap_fst (D := tnBosonExtData n)]
  have hcap2 : ((TnEvalModel n).atPos 0 (TnEvalModel n).cap k
      (by omega : 0 + 2 + k = (2 * n) + 3)
      (by omega : 0 + 0 + k = k)).snd.val = 0 := by
    rw [bosonExt_atPos_snd (D := tnBosonExtData n), bosonExt_cap_snd (D := tnBosonExtData n),
      (tnQuotPA n).atPos_zero, (tnQuotPA n).comp_zero_right]
  apply tnEvalHom_ext
  · rw [bosonExt_comp_fst (D := tnBosonExtData n), bosonExt_comp_fst (D := tnBosonExtData n),
      bosonExt_atPos_fst (D := tnBosonExtData n), hs1, hcap1, hcap2,
      bosonExt_cup_snd (D := tnBosonExtData n)]
    simp only [(tnQuotPA n).atPos_zero, (tnQuotPA n).comp_zero_left,
      (tnQuotPA n).comp_zero_right, smul_zero, add_zero]
  · rw [bosonExt_comp_snd (D := tnBosonExtData n), bosonExt_comp_snd (D := tnBosonExtData n),
      bosonExt_atPos_fst (D := tnBosonExtData n), hcap2,
      bosonExt_atPos_snd (D := tnBosonExtData n), hs1, hs2, hcap1,
      bosonExt_cup_fst (D := tnBosonExtData n), bosonExt_cup_snd (D := tnBosonExtData n)]
    simp only [(tnQuotPA n).atPos_zero, (tnQuotPA n).comp_zero_left, zero_add, add_zero,
      (tnQuotPA n).comp_assoc, (tnQuotPA n).atPos_castHom]
    have habs1 : (tnQuotPA n).comp
        ((tnQuotPA n).atPos 0 (tnQUnder n 1) (0 + 1) (by omega : 0 + (k + 1) + (0 + 1) = k + 2)
          (by omega : 0 + (1 + k) + (0 + 1) = 1 + (k + 0) + 1))
        ((tnQuotPA n).atPos 1 ((tnQuotPA n).tnJwPA n k) 1
          (by omega : 1 + k + 1 = 1 + (k + 0) + 1) (by omega : 1 + k + 1 = (2 * n) + 3)) =
        (tnQuotPA n).comp
          ((tnQuotPA n).atPos 0 ((tnQuotPA n).tnJwPA n k) 2
            (by omega : 0 + k + 2 = k + 2) (by omega : 0 + k + 2 = k + 2))
          ((tnQuotPA n).atPos 0 (tnQUnder n 1) 1 (by omega : 0 + (k + 1) + 1 = k + 2)
            (by omega : 0 + (1 + k) + 1 = (2 * n) + 3)) := by
      have h1 : (tnQuotPA n).atPos 1 ((tnQuotPA n).tnJwPA n k) 1
          (by omega : 1 + k + 1 = 1 + (k + 0) + 1) (by omega : 1 + k + 1 = (2 * n) + 3) =
          (tnQuotPA n).atPos 0 ((tnQuotPA n).atPos 1 ((tnQuotPA n).tnJwPA n k) 0
            (by omega : 1 + k + 0 = 1 + k) (by omega : 1 + k + 0 = 1 + k)) 1
            (by omega) (by omega) := by
        rw [(tnQuotPA n).atPos_atPos,
          (tnQuotPA n).atPos_congr_lr (by omega : 0 + 1 = 1) (by omega : 0 + 1 = 1)]
      have h2 : (tnQuotPA n).atPos 0 ((tnQuotPA n).tnJwPA n k) 2
          (by omega : 0 + k + 2 = k + 2) (by omega : 0 + k + 2 = k + 2) =
          (tnQuotPA n).atPos 0 ((tnQuotPA n).atPos 0 ((tnQuotPA n).tnJwPA n k) 1
            (by omega : 0 + k + 1 = k + 1) (by omega : 0 + k + 1 = k + 1)) 1
            (by omega) (by omega) := by
        rw [(tnQuotPA n).atPos_atPos,
          (tnQuotPA n).atPos_congr_lr (by omega : 0 + 0 = 0) (by omega : 1 + 1 = 2)]
      rw [h1, h2, (tnQuotPA n).atPos_congr_lr rfl (by omega : 0 + 1 = 1),
        (tnQuotPA n).atPos_comp, (tnQuotPA n).atPos_comp, tnQUnder_abs_left n 1]
    have hcomm_cup := ((tnQuotPA n).atPos_comm 0 ((tnQuotPA n).tnJwPA n k) 0 (tnQuotPA n).cup 0
      (by omega : 0 + k + (0 + 0 + 0) = k + 0)
      (by omega : 0 + k + (0 + 0 + 0) = k + 0)
      (by omega : 0 + k + 0 + 2 + 0 = k + 2)
      (by omega : 0 + k + 0 + 2 + 0 = k + 2)).symm
    rw [(tnQuotPA n).atPos_congr_lr rfl (by omega : 0 + 0 + 0 = 0),
      (tnQuotPA n).atPos_congr_lr (by omega : 0 + k + 0 = k) rfl,
      (tnQuotPA n).atPos_congr_lr rfl (by omega : 0 + 2 + 0 = 2)] at hcomm_cup
    rw [← (tnQuotPA n).comp_assoc ((tnQuotPA n).atPos 0 (tnQUnder n 1) (0 + 1) _ _), habs1,
      (tnQuotPA n).comp_assoc,
      ← (tnQuotPA n).comp_assoc ((tnQuotPA n).atPos k (tnQuotPA n).cup 0 _ _),
      hcomm_cup, (tnQuotPA n).comp_assoc]
    have htw := congrArg ((tnQuotPA n).castHom (Nat.add_zero k).symm rfl)
      (tnQUnder_one_rot_twist n)
    rw [← (tnQuotPA n).castHom_comp (hb := (by omega : k = k)),
      ← (tnQuotPA n).castHom_comp (hb := (by omega : k + 2 = k + 2)),
      ← (tnQuotPA n).castHom_comp (hb := (by omega : k + 2 = (2 * n) + 3)),
      (tnQuotPA n).castHom_atPos, (tnQuotPA n).castHom_atPos,
      (tnQuotPA n).castHom_atPos] at htw
    rw [(tnQuotPA n).atPos_zero_zero]
    simpa only [(tnQuotPA n).castHom_rfl] using htw

/-- Relation (3) in `TnEvalModel n`: capping `tnSModel n` at position `0` vanishes for `n ≥ 1`. -/
theorem tnEvalModel_capS {n : ℕ} (hn : 1 ≤ n) :
    (TnEvalModel n).capAt (2 * n + 1) 0 (by omega) (tnSModel n) = 0 := by
  rw [UnshadedPlanarAlgebra.capAt_def]
  apply tnEvalHom_ext
  · rw [bosonExt_comp_fst (D := tnBosonExtData n), bosonExt_atPos_fst (D := tnBosonExtData n),
      bosonExt_atPos_snd (D := tnBosonExtData n)]
    simp only [bosonExt_cap_fst (D := tnBosonExtData n), bosonExt_cap_snd (D := tnBosonExtData n),
      tnSModel, (tnQuotPA n).atPos_zero, (tnQuotPA n).comp_zero_left, (tnQuotPA n).comp_zero_right,
      smul_zero, add_zero]
    rfl
  · rw [bosonExt_comp_snd (D := tnBosonExtData n), bosonExt_atPos_fst (D := tnBosonExtData n),
      bosonExt_atPos_snd (D := tnBosonExtData n)]
    simp only [bosonExt_cap_fst (D := tnBosonExtData n), bosonExt_cap_snd (D := tnBosonExtData n),
      tnSModel, (tnQuotPA n).atPos_zero, (tnQuotPA n).comp_zero_left,
      (tnQuotPA n).comp_zero_right, zero_add]
    rw [(tnQuotPA n).castHom_rfl]
    exact (tnQuotPA n).tnJwPA_comp_atPos_cap (tnQuotPA_delta n) (by omega) (by omega)

/-- Relation (4) (`twoS-T`) in `TnEvalModel n`:
`rightMate (tnSModel n) ∘ tnSModel n = [n + 1]_q • f^{(2n + 1)}`. -/
theorem tnEvalModel_twoS (n : ℕ) :
    (TnEvalModel n).comp ((TnEvalModel n).rightMate (tnSModel n)) (tnSModel n) =
      tnQNum n (n + 1) • (TnEvalModel n).tnJwPA n (2 * n + 1) := by
  set k := 2 * n + 1
  have hnk : (TnEvalModel n).nestedCap k =
      (tnQuotToEvalModel n).toFun ((tnQuotPA n).nestedCap k) :=
    ((tnQuotToEvalModel n).map_nestedCap k).symm
  have hrm1 : ((TnEvalModel n).rightMate (tnSModel n)).fst = 0 := by
    rw [(TnEvalModel n).rightMate_def, (TnEvalModel n).nestedCup_zero,
      (TnEvalModel n).atPos_id, (TnEvalModel n).id_comp, (TnEvalModel n).atPos_zero_zero,
      bosonExt_comp_fst (D := tnBosonExtData n), bosonExt_atPos_fst (D := tnBosonExtData n), hnk,
      bosonExt_ofEvenHom_snd (D := tnBosonExtData n)]
    have hs1 : (tnSModel n).fst = 0 := rfl
    rw [hs1]
    simp only [(tnQuotPA n).atPos_zero, (tnQuotPA n).comp_zero_left,
      (tnQuotPA n).comp_zero_right, smul_zero, add_zero]
  have hrm2 : ((TnEvalModel n).rightMate (tnSModel n)).snd.val = tnBosonCap (tnQuotPA n) n := by
    rw [(TnEvalModel n).rightMate_def, (TnEvalModel n).nestedCup_zero,
      (TnEvalModel n).atPos_id, (TnEvalModel n).id_comp, (TnEvalModel n).atPos_zero_zero,
      bosonExt_comp_snd (D := tnBosonExtData n), bosonExt_atPos_snd (D := tnBosonExtData n), hnk,
      bosonExt_ofEvenHom_fst (D := tnBosonExtData n),
      bosonExt_ofEvenHom_snd (D := tnBosonExtData n)]
    have hs2 : (tnSModel n).snd.val =
        (tnQuotPA n).castHom (Nat.add_zero k).symm rfl ((tnQuotPA n).tnJwPA n k) := rfl
    rw [hs2, (tnQuotPA n).comp_zero_right, zero_add, (tnQuotPA n).atPos_zero_zero,
      (tnQuotPA n).atPos_castHom, (tnQuotPA n).comp_assoc]
    have hcap_one : (tnQuotPA n).comp
        ((tnQuotPA n).atPos k ((tnQuotPA n).tnJwPA n k) 0 (by omega)
          (by omega : k + k + 0 = k + k))
        ((tnQuotPA n).nestedCap k) = tnBosonCap (tnQuotPA n) n := by
      rw [tnBosonCap_def]
      have hs := (tnQuotPA n).rightMate_slide_cap_right ((tnQuotPA n).tnJwPA n k)
      rw [rightMate_tnJwPA (tnQuotPA_delta n) (by omega)] at hs
      rw [(tnQuotPA n).tensor_eq_comp_atPos, (tnQuotPA n).comp_assoc, ← hs.symm,
        ← (tnQuotPA n).comp_assoc, (tnQuotPA n).atPos_comp,
        (tnQuotPA n).tnJwPA_idem (tnQuotPA_delta n) (by omega), hs.symm]
    rw [hcap_one, tnQUnder_self_comp_tnBosonCap n]
  have hjw : (TnEvalModel n).tnJwPA n k =
      (tnQuotToEvalModel n).toFun ((tnQuotPA n).tnJwPA n k) := by
    have hmap : ∀ m : ℕ,
        (tnQuotToEvalModel n).toFun ((tnQuotPA n).tnJwPA n m) = (TnEvalModel n).tnJwPA n m := by
      intro m
      induction m using Nat.strong_induction_on with
      | ind m ih =>
        match m with
        | 0 =>
          rw [(tnQuotPA n).tnJwPA_zero, (TnEvalModel n).tnJwPA_zero]
          exact (tnQuotToEvalModel n).map_id 0
        | 1 =>
          rw [(tnQuotPA n).tnJwPA_one, (TnEvalModel n).tnJwPA_one]
          exact (tnQuotToEvalModel n).map_id 1
        | m + 2 =>
          rw [(tnQuotPA n).tnJwPA_succ_succ, (TnEvalModel n).tnJwPA_succ_succ, map_sub, map_smul,
            (tnQuotToEvalModel n).map_atPos, (tnQuotToEvalModel n).map_comp,
            (tnQuotToEvalModel n).map_comp, (tnQuotToEvalModel n).map_atPos,
            (tnQuotToEvalModel n).map_eAt, ih (m + 1) (by omega)]
    exact (hmap k).symm
  rw [hjw]
  apply tnEvalHom_ext
  · rw [bosonExt_comp_fst (D := tnBosonExtData n), hrm1, hrm2]
    change (tnQuotPA n).comp 0 0 + tnQNum n (n + 1) • -- `fst` of the composite, written out
        (tnQuotPA n).comp ((tnQuotPA n).atPos 0 (tnBosonCup (tnQuotPA n) n) k _ _)
          ((tnQuotPA n).comp ((tnQuotPA n).atPos k (tnBosonCap (tnQuotPA n) n) 0 _ _)
            ((tnQuotPA n).castHom _ _ ((tnQuotPA n).tnJwPA n k))) =
      tnQNum n (n + 1) • ((tnQuotToEvalModel n).toFun ((tnQuotPA n).tnJwPA n k)).fst
    rw [bosonExt_ofEvenHom_fst (D := tnBosonExtData n), (tnQuotPA n).comp_zero_left, zero_add]
    congr 1
    rw [← (tnQuotPA n).comp_assoc, tnBoson_zig_left (tnQuotPA_delta n), (tnQuotPA n).castHom_rfl,
      (tnQuotPA n).tnJwPA_idem (tnQuotPA_delta n) (by omega)]
  · rw [bosonExt_comp_snd (D := tnBosonExtData n), hrm1]
    -- `snd` of the composite as a sum of two `comp`s
    change (tnQuotPA n).comp ((tnQuotPA n).atPos k 0 0 _ _) _ + (tnQuotPA n).comp _ 0 =
      tnQNum n (n + 1) • ((tnQuotToEvalModel n).toFun ((tnQuotPA n).tnJwPA n k)).snd.val
    rw [bosonExt_ofEvenHom_snd (D := tnBosonExtData n)]
    simp only [(tnQuotPA n).atPos_zero, (tnQuotPA n).comp_zero_left,
      (tnQuotPA n).comp_zero_right, add_zero, smul_zero]

/-- Non-triviality of `TnEvalModel n`: `id 0 ≠ 0`. -/
theorem tnEvalModel_id_zero_ne_zero (n : ℕ) : (TnEvalModel n).id 0 ≠ 0 := by
  intro h
  have h1 : (tnQuotPA n).id 0 = 0 := by
    have h0 := congrArg Prod.fst h
    rw [bosonExt_id_fst (D := tnBosonExtData n)] at h0
    exact h0
  exact spinTLQuotPA_id_zero_ne_zero (tnBosonA n) h1

end Papers.arxiv_0808_0764

end
