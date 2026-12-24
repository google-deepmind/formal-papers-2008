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

public import Papers.arxiv_0808_0764.PlanarAlgebraTL
public import PaperLib.CategoryTheory.ModularTensorExtension.TemperleyLiebQuotient

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-!
# Generic Planar Algebra Structure on `SpinTLQuot A`

This module equips the semisimplified Temperley-Lieb quotient
`SpinTLQuot A = TauCeti.MonoidalQuotient (SpinTL.negligibleIdeal A)` for an arbitrary Kauffman
parameter `A : ℂˣ` with the structure of an `UnshadedPlanarAlgebra` (`spinTLQuotPA A`).
-/

public section

namespace Papers.arxiv_0808_0764

open CategoryTheory Category MonoidalCategory BraidedCategory
open TauCeti TauCeti.TemperleyLieb CategoryTheory.SpinTL
open scoped Matrix
open scoped PaperLib.CategoryTheory.MonoidalIdeal PaperLib.CategoryTheory.MonoidalQuotient

/-- The semisimplified quotient of `SpinTL A` by its negligible ideal for any `A : ℂˣ`. -/
abbrev SpinTLQuot (A : ℂˣ) :=
  TauCeti.MonoidalQuotient (SpinTL.negligibleIdeal A)

/-- The canonical projection functor `SpinTL A ⥤ SpinTLQuot A`. -/
noncomputable abbrev toSpinTLQuot (A : ℂˣ) : CategoryTheory.SpinTL A ⥤ SpinTLQuot A :=
  TauCeti.toMonoidalQuotient (SpinTL.negligibleIdeal A)

/-! ### Objects, tensor product, and matrix helpers in `CategoryTheory.SpinTL A` / `SpinTLQuot A` -/

/-- Object of `SpinTLQuot A` corresponding to `m` strands. -/
noncomputable abbrev sqObj (A : ℂˣ) (m : ℕ) : SpinTLQuot A :=
  (toSpinTLQuot A).obj (SpinTL.of (A) m)

lemma spOf_add (A : ℂˣ) (a b : ℕ) :
    SpinTL.of (A) a ⊗ SpinTL.of (A) b = SpinTL.of (A) (a + b) :=
  SpinTL.ext (by simp only [SpinTL.tensorObj_len, SpinTL.len_of])

lemma spOf_zero (A : ℂˣ) :
    SpinTL.of (A) 0 = 𝟙_ (CategoryTheory.SpinTL A) :=
  SpinTL.ext (by simp only [SpinTL.tensorUnit_len, SpinTL.len_of])

/-- Tensor product on `SpinTL.of (A) _` with endpoints kept in `of (a₁ + a₂)`. -/
noncomputable def spTensor {A : ℂˣ} {a₁ b₁ a₂ b₂ : ℕ}
    (f : SpinTL.of (A) a₁ ⟶ SpinTL.of (A) b₁)
    (g : SpinTL.of (A) a₂ ⟶ SpinTL.of (A) b₂) :
    SpinTL.of (A) (a₁ + a₂) ⟶ SpinTL.of (A) (b₁ + b₂) :=
  eqToHom (spOf_add A a₁ a₂).symm ≫ (f ⊗ₘ g) ≫ eqToHom (spOf_add A b₁ b₂)

lemma spTensor_def {A : ℂˣ} {a₁ b₁ a₂ b₂ : ℕ}
    (f : SpinTL.of (A) a₁ ⟶ SpinTL.of (A) b₁)
    (g : SpinTL.of (A) a₂ ⟶ SpinTL.of (A) b₂) :
    spTensor f g =
      eqToHom (spOf_add A a₁ a₂).symm ≫ (f ⊗ₘ g) ≫ eqToHom (spOf_add A b₁ b₂) := by rfl

/-- Underlying spin-model matrix of a morphism in `SpinTL A`. -/
abbrev spHomMat {A : ℂˣ} {a b : ℕ} (f : SpinTL.of A a ⟶ SpinTL.of A b) :
    Matrix (Fin b → Bool) (Fin a → Bool) ℂ :=
  f.val

lemma spHomMat_ext {A : ℂˣ} {a b : ℕ} {f g : SpinTL.of (A) a ⟶ SpinTL.of (A) b}
    (h : spHomMat f = spHomMat g) : f = g :=
  SpinTL.hom_ext h

lemma spHomMat_id (A : ℂˣ) (a : ℕ) :
    spHomMat (𝟙 (SpinTL.of (A) a)) = (1 : Matrix (Fin a → Bool) (Fin a → Bool) ℂ) := rfl

lemma spHomMat_comp {A : ℂˣ} {a b c : ℕ}
    (f : SpinTL.of (A) a ⟶ SpinTL.of (A) b)
    (g : SpinTL.of (A) b ⟶ SpinTL.of (A) c) :
    spHomMat (f ≫ g) = spHomMat g * spHomMat f := rfl

lemma spHomMat_zero {A : ℂˣ} {a b : ℕ} :
    spHomMat (0 : SpinTL.of (A) a ⟶ SpinTL.of (A) b) = 0 := rfl

lemma spHomMat_add {A : ℂˣ} {a b : ℕ} (f g : SpinTL.of (A) a ⟶ SpinTL.of (A) b) :
    spHomMat (f + g) = spHomMat f + spHomMat g := rfl

lemma spHomMat_smul {A : ℂˣ} {a b : ℕ} (r : ℂ)
    (f : SpinTL.of (A) a ⟶ SpinTL.of (A) b) :
    spHomMat (r • f) = r • spHomMat f := rfl

lemma spinTL_of_eq_len {A : ℂˣ} {a b : ℕ}
    (h : SpinTL.of (A) a = SpinTL.of (A) b) : a = b := by
  simpa only [SpinTL.len_of] using congrArg SpinTL.len h

lemma spHomMat_eqToHom {A : ℂˣ} {a b : ℕ} (h : SpinTL.of (A) a = SpinTL.of (A) b) :
    spHomMat (eqToHom h) = SpinTL.matCast (spinTL_of_eq_len h) := by
  have hab : a = b := spinTL_of_eq_len h
  subst hab
  rw [SpinTL.matCast_rfl]; rfl

lemma eqToHom_sqObj {A : ℂˣ} {a b : ℕ} (h : a = b) :
    eqToHom (congrArg (sqObj A) h) =
      (toSpinTLQuot A).map (eqToHom (congrArg (SpinTL.of (A)) h)) := by
  subst h; simp

private lemma homMat_spTensor {A : ℂˣ} {a₁ b₁ a₂ b₂ : ℕ}
    (f : SpinTL.of (A) a₁ ⟶ SpinTL.of (A) b₁)
    (g : SpinTL.of (A) a₂ ⟶ SpinTL.of (A) b₂) :
    spHomMat (spTensor f g) = SpinTL.matTensor (spHomMat f) (spHomMat g) := by
  have h1 : spHomMat (spTensor f g) =
      SpinTL.matCast (rfl : b₁ + b₂ = b₁ + b₂) * SpinTL.matTensor (spHomMat f) (spHomMat g) *
        SpinTL.matCast (rfl : a₁ + a₂ = a₁ + a₂) := by
    unfold spTensor spHomMat
    rw [SpinTL.comp_val, SpinTL.comp_val, SpinTL.eqToHom_val, SpinTL.eqToHom_val,
      SpinTL.tensorHom_val]
    rfl
  rw [h1]
  simp only [SpinTL.matCast_rfl, Matrix.one_mul, Matrix.mul_one]

/-- Tensor product on `sqObj A _` induced by `MonoidalCategory` on `SpinTLQuot A`. -/
@[expose] noncomputable def sqTensor {A : ℂˣ} {a₁ b₁ a₂ b₂ : ℕ}
    (f : sqObj A a₁ ⟶ sqObj A b₁) (g : sqObj A a₂ ⟶ sqObj A b₂) :
    sqObj A (a₁ + a₂) ⟶ sqObj A (b₁ + b₂) :=
  eqToHom (congrArg (toSpinTLQuot A).obj (spOf_add A a₁ a₂).symm) ≫
    Functor.OplaxMonoidal.δ (toSpinTLQuot A) _ _ ≫
    (f ⊗ₘ g) ≫
    Functor.LaxMonoidal.μ (toSpinTLQuot A) _ _ ≫
    eqToHom (congrArg (toSpinTLQuot A).obj (spOf_add A b₁ b₂))

lemma toSpinTLQuot_map_spTensor {A : ℂˣ} {a₁ b₁ a₂ b₂ : ℕ}
    (f : SpinTL.of (A) a₁ ⟶ SpinTL.of (A) b₁)
    (g : SpinTL.of (A) a₂ ⟶ SpinTL.of (A) b₂) :
    (toSpinTLQuot A).map (spTensor f g) =
      sqTensor ((toSpinTLQuot A).map f) ((toSpinTLQuot A).map g) := by
  unfold spTensor sqTensor
  rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map,
    MonoidalCategory.tensorHom_def, MonoidalCategory.tensorHom_def, Functor.map_comp,
    Functor.Monoidal.map_whiskerRight, Functor.Monoidal.map_whiskerLeft]
  simp only [Category.assoc, Functor.Monoidal.μ_δ_assoc]

lemma toSpinTLQuot_surjective {A : ℂˣ} {a b : ℕ} (f : sqObj A a ⟶ sqObj A b) :
    ∃ g : SpinTL.of (A) a ⟶ SpinTL.of (A) b, (toSpinTLQuot A).map g = f :=
  ⟨(toSpinTLQuot A).preimage f, (toSpinTLQuot A).map_preimage f⟩

lemma spinTL_rightAdjointMate_eq_leftAdjointMate {A : ℂˣ} {a b : ℕ}
    (f : SpinTL.of (A) a ⟶ SpinTL.of (A) b) :
    fᘁ = ᘁf := by
  calc fᘁ = ᘁ((fᘁ)ᘁ) := (leftAdjointMate_rightAdjointMate (fᘁ)).symm
    _ = ᘁf := by rw [SpinTL.double_rightAdjointMate_eq]

private lemma eq_mp_sqObj {A : ℂˣ} {x y x' y' : ℕ} (hx : x = x') (hy : y = y')
    (u : sqObj A x ⟶ sqObj A y) :
    Eq.mp (congrArg₂ (fun p q ↦ sqObj A p ⟶ sqObj A q) hx hy) u =
      (toSpinTLQuot A).map (eqToHom (congrArg (SpinTL.of (A)) hx.symm)) ≫ u ≫
        (toSpinTLQuot A).map (eqToHom (congrArg (SpinTL.of (A)) hy)) := by
  subst hx; subst hy; simp

/-- Nested cup in `CategoryTheory.SpinTL A` with endpoints `of 0 ⟶ of (k + k)`. -/
noncomputable def spNestedCup (A : ℂˣ) (k : ℕ) :
    SpinTL.of (A) 0 ⟶ SpinTL.of (A) (k + k) :=
  eqToHom (spOf_zero A) ≫
    SpinTL.nestedCup (A) (SpinTL.of (A) k) ≫
    eqToHom (spOf_add A k k)

lemma spNestedCup_def (A : ℂˣ) (k : ℕ) :
    spNestedCup A k =
      eqToHom (spOf_zero A) ≫
        SpinTL.nestedCup (A) (SpinTL.of (A) k) ≫
        eqToHom (spOf_add A k k) := by rfl

/-- Nested cap in `CategoryTheory.SpinTL A` with endpoints `of (k + k) ⟶ of 0`. -/
noncomputable def spNestedCap (A : ℂˣ) (k : ℕ) :
    SpinTL.of (A) (k + k) ⟶ SpinTL.of (A) 0 :=
  eqToHom (spOf_add A k k).symm ≫
    SpinTL.nestedCap (A) (SpinTL.of (A) k) ≫
    eqToHom (spOf_zero A).symm

lemma spNestedCap_def (A : ℂˣ) (k : ℕ) :
    spNestedCap A k =
      eqToHom (spOf_add A k k).symm ≫
        SpinTL.nestedCap (A) (SpinTL.of (A) k) ≫
        eqToHom (spOf_zero A).symm := by rfl

private lemma homMat_spNestedCup (A : ℂˣ) (k : ℕ) :
    spHomMat (spNestedCup A k) = SpinTL.nestedCupMat (A ^ 2) k := by
  have h1 : spHomMat (spNestedCup A k) =
      SpinTL.matCast (rfl : k + k = k + k) * SpinTL.nestedCupMat (A ^ 2) k *
        SpinTL.matCast (rfl : 0 = 0) := by
    unfold spNestedCup spHomMat
    rw [SpinTL.comp_val, SpinTL.comp_val, SpinTL.eqToHom_val, SpinTL.eqToHom_val]
    rfl
  rw [h1]
  simp only [SpinTL.matCast_rfl, Matrix.one_mul, Matrix.mul_one]

private lemma homMat_spNestedCap (A : ℂˣ) (k : ℕ) :
    spHomMat (spNestedCap A k) = SpinTL.nestedCapMat (A ^ 2) k := by
  have h1 : spHomMat (spNestedCap A k) =
      SpinTL.matCast (rfl : 0 = 0) * SpinTL.nestedCapMat (A ^ 2) k *
        SpinTL.matCast (rfl : k + k = k + k) := by
    unfold spNestedCap spHomMat
    rw [SpinTL.comp_val, SpinTL.comp_val, SpinTL.eqToHom_val, SpinTL.eqToHom_val]
    rfl
  rw [h1]
  simp only [SpinTL.matCast_rfl, Matrix.one_mul, Matrix.mul_one]

private lemma spNestedCup_zero (A : ℂˣ) :
    spNestedCup A 0 = 𝟙 (SpinTL.of (A) 0) := by
  apply spHomMat_ext
  rw [homMat_spNestedCup, spHomMat_id]
  ext s t
  have hst : s = t := by ext i; exact Fin.elim0 i
  simp [SpinTL.nestedCupMat, Matrix.one_apply, hst]

private lemma spNestedCap_zero (A : ℂˣ) :
    spNestedCap A 0 = 𝟙 (SpinTL.of (A) 0) := by
  apply spHomMat_ext
  rw [homMat_spNestedCap, spHomMat_id]
  ext s t
  have hst : s = t := by ext i; exact Fin.elim0 i
  simp [SpinTL.nestedCapMat, Matrix.one_apply, hst]

private lemma spNestedCup_succ (A : ℂˣ) (k : ℕ) :
    spNestedCup A (k + 1) =
      spNestedCup A k ≫
        eqToHom (congrArg (SpinTL.of (A)) (by omega : k + k = k + (0 + k))) ≫
        spTensor (𝟙 (SpinTL.of (A) k))
          (spTensor (SpinTL.cup (A)) (𝟙 (SpinTL.of (A) k))) ≫
        eqToHom (congrArg (SpinTL.of (A)) (by omega : k + (2 + k) = k + 1 + (k + 1))) := by
  apply spHomMat_ext
  simp only [spHomMat_comp, homMat_spNestedCup, spHomMat_eqToHom, homMat_spTensor, spHomMat_id]
  have hcup : spHomMat (SpinTL.cup (A)) = SpinTL.cupMat (A ^ 2) := SpinTL.cup_val (A)
  rw [hcup, SpinTL.nestedCupMat_succ, SpinTL.cupAt_def]
  have ha := SpinTL.matTensor_assoc (1 : Matrix (Fin k → Bool) (Fin k → Bool) ℂ)
    (SpinTL.cupMat (A ^ 2)) (1 : Matrix (Fin k → Bool) (Fin k → Bool) ℂ)
  rw [← Matrix.mul_assoc (SpinTL.matCast _),
    ← SpinTL.matCast_mul_matCast (by omega : k + 2 + k = k + (2 + k))
      (by omega : k + (2 + k) = k + 1 + (k + 1)),
    Matrix.mul_assoc (SpinTL.matCast _), ha, ← Matrix.mul_assoc]

private lemma spNestedCap_succ (A : ℂˣ) (k : ℕ) :
    spNestedCap A (k + 1) =
      eqToHom (congrArg (SpinTL.of (A)) (by omega : k + 1 + (k + 1) = k + (2 + k))) ≫
        spTensor (𝟙 (SpinTL.of (A) k))
          (spTensor (SpinTL.cap (A)) (𝟙 (SpinTL.of (A) k))) ≫
        eqToHom (congrArg (SpinTL.of (A)) (by omega : k + (0 + k) = k + k)) ≫
        spNestedCap A k := by
  apply spHomMat_ext
  simp only [spHomMat_comp, homMat_spNestedCap, spHomMat_eqToHom, homMat_spTensor, spHomMat_id]
  have hcap : spHomMat (SpinTL.cap (A)) = SpinTL.capMat (A ^ 2) := SpinTL.cap_val (A)
  rw [hcap, SpinTL.nestedCapMat_succ, SpinTL.capAt_def]
  have ha := SpinTL.matTensor_assoc (1 : Matrix (Fin k → Bool) (Fin k → Bool) ℂ)
    (SpinTL.capMat (A ^ 2)) (1 : Matrix (Fin k → Bool) (Fin k → Bool) ℂ)
  rw [← SpinTL.matCast_mul_matCast (by omega : k + 1 + (k + 1) = k + 2 + k)
      (by omega : k + 2 + k = k + (2 + k)),
    ← Matrix.mul_assoc (SpinTL.nestedCapMat _ _ * SpinTL.matCast _ * SpinTL.matTensor _ _),
    Matrix.mul_assoc (SpinTL.nestedCapMat _ _ * SpinTL.matCast _), ← ha,
    ← Matrix.mul_assoc (SpinTL.nestedCapMat _ _ * SpinTL.matCast _),
    Matrix.mul_assoc (SpinTL.nestedCapMat _ _), Matrix.mul_assoc (SpinTL.nestedCapMat _ _),
    SpinTL.matCast_mul_matCast, SpinTL.matCast_rfl, Matrix.mul_one, Matrix.mul_assoc]

private lemma sp_associator_hom {A : ℂˣ} (X Y Z : SpinTL A) :
    (α_ X Y Z).hom = eqToHom (SpinTL.ext (Nat.add_assoc X.len Y.len Z.len)) := rfl
private lemma sp_associator_inv {A : ℂˣ} (X Y Z : SpinTL A) :
    (α_ X Y Z).inv = eqToHom (SpinTL.ext (Nat.add_assoc X.len Y.len Z.len).symm) := rfl
private lemma sp_leftUnitor_hom {A : ℂˣ} (X : SpinTL A) :
    (λ_ X).hom = eqToHom (SpinTL.ext (Nat.zero_add X.len)) := rfl
private lemma sp_leftUnitor_inv {A : ℂˣ} (X : SpinTL A) :
    (λ_ X).inv = eqToHom (SpinTL.ext (Nat.zero_add X.len).symm) := rfl
private lemma sp_rightUnitor_hom {A : ℂˣ} (X : SpinTL A) :
    (ρ_ X).hom = eqToHom (SpinTL.ext (Nat.add_zero X.len)) := rfl
private lemma sp_rightUnitor_inv {A : ℂˣ} (X : SpinTL A) :
    (ρ_ X).inv = eqToHom (SpinTL.ext (Nat.add_zero X.len).symm) := rfl

lemma spHomMat_rightAdjointMate {A : ℂˣ} {a b : ℕ}
    (f : SpinTL.of (A) a ⟶ SpinTL.of (A) b) :
    spHomMat (fᘁ) =
      SpinTL.matCast (by omega : 0 + a = a) *
        (SpinTL.matTensor (SpinTL.nestedCapMat (A ^ 2) b)
            (1 : Matrix (Fin a → Bool) (Fin a → Bool) ℂ) *
          (SpinTL.matCast (by omega : b + (b + a) = b + b + a) *
            (SpinTL.matTensor (1 : Matrix (Fin b → Bool) (Fin b → Bool) ℂ)
                (SpinTL.matTensor (spHomMat f) (1 : Matrix (Fin a → Bool) (Fin a → Bool) ℂ)) *
              (SpinTL.matTensor (1 : Matrix (Fin b → Bool) (Fin b → Bool) ℂ)
                  (SpinTL.nestedCupMat (A ^ 2) a) *
                SpinTL.matCast (by omega : b = b + 0))))) := by
  unfold spHomMat CategoryTheory.rightAdjointMate
  simp only [SpinTL.comp_val, SpinTL.whiskerLeft_val, SpinTL.whiskerRight_val,
    SpinTL.eqToHom_val, sp_associator_inv,
    sp_leftUnitor_hom, sp_rightUnitor_inv, Matrix.mul_assoc]
  rfl

lemma spHomMat_leftAdjointMate {A : ℂˣ} {a b : ℕ}
    (f : SpinTL.of (A) a ⟶ SpinTL.of (A) b) :
    spHomMat (ᘁf) =
      SpinTL.matCast (by omega : a + 0 = a) *
        (SpinTL.matTensor (1 : Matrix (Fin a → Bool) (Fin a → Bool) ℂ)
            (SpinTL.nestedCapMat (A ^ 2) b) *
          (SpinTL.matCast (by omega : a + b + b = a + (b + b)) *
            (SpinTL.matTensor
                (SpinTL.matTensor (1 : Matrix (Fin a → Bool) (Fin a → Bool) ℂ) (spHomMat f))
                (1 : Matrix (Fin b → Bool) (Fin b → Bool) ℂ) *
              (SpinTL.matTensor (SpinTL.nestedCupMat (A ^ 2) a)
                  (1 : Matrix (Fin b → Bool) (Fin b → Bool) ℂ) *
                SpinTL.matCast (by omega : b = 0 + b))))) := by
  unfold spHomMat CategoryTheory.leftAdjointMate
  simp only [SpinTL.comp_val, SpinTL.whiskerLeft_val, SpinTL.whiskerRight_val,
    SpinTL.eqToHom_val, sp_associator_hom,
    sp_leftUnitor_inv, sp_rightUnitor_hom, Matrix.mul_assoc]
  rfl

/-! ### `UnshadedPlanarAlgebra` structure on `SpinTLQuot A` -/

private lemma spinTLQuotPA_tensor_zero_left {A : ℂˣ} {a₁ b₁ a₂ b₂ : ℕ}
    (g : sqObj A a₂ ⟶ sqObj A b₂) :
    sqTensor (0 : sqObj A a₁ ⟶ sqObj A b₁) g = 0 := by
  rcases toSpinTLQuot_surjective g with ⟨g', rfl⟩
  rw [← Functor.map_zero (toSpinTLQuot A), ← toSpinTLQuot_map_spTensor]
  congr 1; apply spHomMat_ext
  rw [homMat_spTensor, spHomMat_zero, spHomMat_zero]
  ext s t; simp [SpinTL.matTensor]

private lemma spinTLQuotPA_tensor_zero_right {A : ℂˣ} {a₁ b₁ a₂ b₂ : ℕ}
    (f : sqObj A a₁ ⟶ sqObj A b₁) :
    sqTensor f (0 : sqObj A a₂ ⟶ sqObj A b₂) = 0 := by
  rcases toSpinTLQuot_surjective f with ⟨f', rfl⟩
  rw [← Functor.map_zero (toSpinTLQuot A), ← toSpinTLQuot_map_spTensor]
  congr 1; apply spHomMat_ext
  rw [homMat_spTensor, spHomMat_zero, spHomMat_zero]
  ext s t; simp [SpinTL.matTensor]

private lemma spinTLQuotPA_tensor_add_left {A : ℂˣ} {a₁ b₁ a₂ b₂ : ℕ}
    (f₁ f₂ : sqObj A a₁ ⟶ sqObj A b₁) (g : sqObj A a₂ ⟶ sqObj A b₂) :
    sqTensor (f₁ + f₂) g = sqTensor f₁ g + sqTensor f₂ g := by
  rcases toSpinTLQuot_surjective f₁ with ⟨f₁', rfl⟩
  rcases toSpinTLQuot_surjective f₂ with ⟨f₂', rfl⟩
  rcases toSpinTLQuot_surjective g with ⟨g', rfl⟩
  rw [← Functor.map_add, ← toSpinTLQuot_map_spTensor, ← toSpinTLQuot_map_spTensor,
    ← toSpinTLQuot_map_spTensor, ← Functor.map_add]
  congr 1; apply spHomMat_ext
  rw [homMat_spTensor, spHomMat_add, spHomMat_add, homMat_spTensor, homMat_spTensor]
  ext s t; simp only [SpinTL.matTensor, Matrix.of_apply, Matrix.add_apply]; ring

private lemma spinTLQuotPA_tensor_add_right {A : ℂˣ} {a₁ b₁ a₂ b₂ : ℕ}
    (f : sqObj A a₁ ⟶ sqObj A b₁) (g₁ g₂ : sqObj A a₂ ⟶ sqObj A b₂) :
    sqTensor f (g₁ + g₂) = sqTensor f g₁ + sqTensor f g₂ := by
  rcases toSpinTLQuot_surjective f with ⟨f', rfl⟩
  rcases toSpinTLQuot_surjective g₁ with ⟨g₁', rfl⟩
  rcases toSpinTLQuot_surjective g₂ with ⟨g₂', rfl⟩
  rw [← Functor.map_add, ← toSpinTLQuot_map_spTensor, ← toSpinTLQuot_map_spTensor,
    ← toSpinTLQuot_map_spTensor, ← Functor.map_add]
  congr 1; apply spHomMat_ext
  rw [homMat_spTensor, spHomMat_add, spHomMat_add, homMat_spTensor, homMat_spTensor]
  ext s t; simp only [SpinTL.matTensor, Matrix.of_apply, Matrix.add_apply]; ring

private lemma spinTLQuotPA_tensor_smul_left {A : ℂˣ} {a₁ b₁ a₂ b₂ : ℕ} (r : ℂ)
    (f : sqObj A a₁ ⟶ sqObj A b₁) (g : sqObj A a₂ ⟶ sqObj A b₂) :
    sqTensor (r • f) g = r • sqTensor f g := by
  rcases toSpinTLQuot_surjective f with ⟨f', rfl⟩
  rcases toSpinTLQuot_surjective g with ⟨g', rfl⟩
  rw [← Functor.map_smul, ← toSpinTLQuot_map_spTensor,
    ← toSpinTLQuot_map_spTensor, ← Functor.map_smul]
  congr 1; apply spHomMat_ext
  rw [homMat_spTensor, spHomMat_smul, spHomMat_smul, homMat_spTensor]
  ext s t; simp only [SpinTL.matTensor, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]; ring

private lemma spinTLQuotPA_tensor_smul_right {A : ℂˣ} {a₁ b₁ a₂ b₂ : ℕ} (r : ℂ)
    (f : sqObj A a₁ ⟶ sqObj A b₁) (g : sqObj A a₂ ⟶ sqObj A b₂) :
    sqTensor f (r • g) = r • sqTensor f g := by
  rcases toSpinTLQuot_surjective f with ⟨f', rfl⟩
  rcases toSpinTLQuot_surjective g with ⟨g', rfl⟩
  rw [← Functor.map_smul, ← toSpinTLQuot_map_spTensor,
    ← toSpinTLQuot_map_spTensor, ← Functor.map_smul]
  congr 1; apply spHomMat_ext
  rw [homMat_spTensor, spHomMat_smul, spHomMat_smul, homMat_spTensor]
  ext s t; simp only [SpinTL.matTensor, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]; ring

private lemma spinTLQuotPA_tensor_id (A : ℂˣ) (a b : ℕ) :
    sqTensor (𝟙 (sqObj A a)) (𝟙 (sqObj A b)) = 𝟙 (sqObj A (a + b)) := by
  rw [← CategoryTheory.Functor.map_id (toSpinTLQuot A),
    ← CategoryTheory.Functor.map_id (toSpinTLQuot A),
    ← toSpinTLQuot_map_spTensor, ← CategoryTheory.Functor.map_id (toSpinTLQuot A)]
  congr 1; unfold spTensor; rw [MonoidalCategory.id_tensorHom_id]
  simp only [Category.id_comp, eqToHom_trans, eqToHom_refl]

private lemma spinTLQuotPA_tensor_comp {A : ℂˣ} {a₁ b₁ c₁ a₂ b₂ c₂ : ℕ}
    (f₁ : sqObj A a₁ ⟶ sqObj A b₁) (g₁ : sqObj A b₁ ⟶ sqObj A c₁)
    (f₂ : sqObj A a₂ ⟶ sqObj A b₂) (g₂ : sqObj A b₂ ⟶ sqObj A c₂) :
    sqTensor f₁ f₂ ≫ sqTensor g₁ g₂ = sqTensor (f₁ ≫ g₁) (f₂ ≫ g₂) := by
  rcases toSpinTLQuot_surjective f₁ with ⟨f₁', rfl⟩
  rcases toSpinTLQuot_surjective g₁ with ⟨g₁', rfl⟩
  rcases toSpinTLQuot_surjective f₂ with ⟨f₂', rfl⟩
  rcases toSpinTLQuot_surjective g₂ with ⟨g₂', rfl⟩
  rw [← Functor.map_comp, ← Functor.map_comp, ← toSpinTLQuot_map_spTensor,
    ← toSpinTLQuot_map_spTensor, ← toSpinTLQuot_map_spTensor, ← Functor.map_comp]
  congr 1; unfold spTensor
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
    tensorHom_comp_tensorHom_assoc]

private lemma spinTLQuotPA_tensor_assoc {A : ℂˣ} {a₁ b₁ a₂ b₂ a₃ b₃ : ℕ}
    (f : sqObj A a₁ ⟶ sqObj A b₁) (g : sqObj A a₂ ⟶ sqObj A b₂)
    (h : sqObj A a₃ ⟶ sqObj A b₃) :
    Eq.mp (congrArg₂ (fun p q ↦ sqObj A p ⟶ sqObj A q)
        (Nat.add_assoc a₁ a₂ a₃) (Nat.add_assoc b₁ b₂ b₃))
      (sqTensor (sqTensor f g) h) = sqTensor f (sqTensor g h) := by
  rcases toSpinTLQuot_surjective f with ⟨f', rfl⟩
  rcases toSpinTLQuot_surjective g with ⟨g', rfl⟩
  rcases toSpinTLQuot_surjective h with ⟨h', rfl⟩
  rw [← toSpinTLQuot_map_spTensor, ← toSpinTLQuot_map_spTensor, ← toSpinTLQuot_map_spTensor,
    ← toSpinTLQuot_map_spTensor,
    eq_mp_sqObj (hx := Nat.add_assoc a₁ a₂ a₃) (hy := Nat.add_assoc b₁ b₂ b₃),
    ← Functor.map_comp, ← Functor.map_comp]
  congr 1; apply spHomMat_ext
  simp only [spHomMat_comp, homMat_spTensor, spHomMat_eqToHom]
  rw [SpinTL.matTensor_assoc (spHomMat f') (spHomMat g') (spHomMat h'),
    Matrix.mul_assoc, SpinTL.matCast_mul_matCast, SpinTL.matCast_rfl, Matrix.mul_one]

private lemma spinTLQuotPA_tensor_id_left {A : ℂˣ} {a b : ℕ} (f : sqObj A a ⟶ sqObj A b) :
    Eq.mp (congrArg₂ (fun p q ↦ sqObj A p ⟶ sqObj A q) (Nat.zero_add a) (Nat.zero_add b))
      (sqTensor (𝟙 (sqObj A 0)) f) = f := by
  rcases toSpinTLQuot_surjective f with ⟨f', rfl⟩
  rw [← CategoryTheory.Functor.map_id (toSpinTLQuot A), ← toSpinTLQuot_map_spTensor,
    eq_mp_sqObj (hx := Nat.zero_add a) (hy := Nat.zero_add b),
    ← Functor.map_comp, ← Functor.map_comp]
  congr 1; apply spHomMat_ext
  simp only [spHomMat_comp, homMat_spTensor, spHomMat_id, spHomMat_eqToHom]
  rw [SpinTL.matTensor_leftUnitor (spHomMat f'),
    Matrix.mul_assoc, SpinTL.matCast_mul_matCast, SpinTL.matCast_rfl, Matrix.mul_one]

private lemma spinTLQuotPA_tensor_id_right {A : ℂˣ} {a b : ℕ} (f : sqObj A a ⟶ sqObj A b) :
    sqTensor f (𝟙 (sqObj A 0)) = f := by
  rcases toSpinTLQuot_surjective f with ⟨f', rfl⟩
  rw [← CategoryTheory.Functor.map_id (toSpinTLQuot A), ← toSpinTLQuot_map_spTensor]
  congr 1; apply spHomMat_ext
  simp only [homMat_spTensor, spHomMat_id, SpinTL.matTensor_rightUnitor]

private lemma spinTLQuotPA_zig_left (A : ℂˣ) :
    Eq.mp (congrArg₂ (fun p q ↦ sqObj A p ⟶ sqObj A q) (Nat.zero_add 1) rfl)
        (sqTensor ((toSpinTLQuot A).map (SpinTL.cup A)) (𝟙 (sqObj A 1))) ≫
      Eq.mp (congrArg₂ (fun p q ↦ sqObj A p ⟶ sqObj A q) (by omega : 1 + 2 = 2 + 1) rfl)
        (sqTensor (𝟙 (sqObj A 1)) ((toSpinTLQuot A).map (SpinTL.cap A))) =
      𝟙 (sqObj A 1) := by
  rw [← CategoryTheory.Functor.map_id (toSpinTLQuot A), ← toSpinTLQuot_map_spTensor,
    ← toSpinTLQuot_map_spTensor,
    eq_mp_sqObj (hx := Nat.zero_add 1) (hy := rfl),
    eq_mp_sqObj (hx := (by omega : 1 + 2 = 2 + 1)) (hy := rfl)]
  simp only [← Functor.map_comp]
  congr 1; apply spHomMat_ext
  simp only [spHomMat_comp, homMat_spTensor, spHomMat_id, spHomMat_eqToHom]
  have hcup : spHomMat (SpinTL.cup (A)) = SpinTL.cupMat (A ^ 2) := SpinTL.cup_val (A)
  have hcap : spHomMat (SpinTL.cap (A)) = SpinTL.capMat (A ^ 2) := SpinTL.cap_val (A)
  rw [hcup, hcap]
  have hz := SpinTL.capAt_mul_cupAt_succ (A ^ 2) 0 0
  have hl : SpinTL.matTensor (1 : Matrix (Fin 0 → Bool) (Fin 0 → Bool) ℂ)
      (SpinTL.cupMat (A ^ 2)) = SpinTL.cupMat (A ^ 2) := by
    have h := SpinTL.matTensor_leftUnitor (SpinTL.cupMat (A ^ 2))
    simpa [SpinTL.matCast_rfl] using h
  simp only [SpinTL.capAt_def, SpinTL.cupAt_def, hl, SpinTL.matTensor_rightUnitor,
    SpinTL.matCast_rfl, Matrix.mul_one] at hz
  have h1 := congrArg (fun M ↦ SpinTL.matCast (by omega : 1 + 0 = 1) * M *
    SpinTL.matCast (by omega : 1 = 0 + 1)) hz
  simp only [SpinTL.matCast_rfl, Matrix.one_mul, Matrix.mul_one] at h1 ⊢
  exact h1

private lemma spinTLQuotPA_zig_right (A : ℂˣ) :
    sqTensor (𝟙 (sqObj A 1)) ((toSpinTLQuot A).map (SpinTL.cup A)) ≫
      Eq.mp (congrArg₂ (fun p q ↦ sqObj A p ⟶ sqObj A q)
          (by omega : 2 + 1 = 1 + 2) (Nat.zero_add 1))
        (sqTensor ((toSpinTLQuot A).map (SpinTL.cap A)) (𝟙 (sqObj A 1))) =
      𝟙 (sqObj A 1) := by
  rw [← CategoryTheory.Functor.map_id (toSpinTLQuot A), ← toSpinTLQuot_map_spTensor,
    ← toSpinTLQuot_map_spTensor,
    eq_mp_sqObj (hx := (by omega : 2 + 1 = 1 + 2)) (hy := Nat.zero_add 1)]
  simp only [← Functor.map_comp]
  congr 1; apply spHomMat_ext
  simp only [spHomMat_comp, homMat_spTensor, spHomMat_id, spHomMat_eqToHom]
  have hcup : spHomMat (SpinTL.cup (A)) = SpinTL.cupMat (A ^ 2) := SpinTL.cup_val (A)
  have hcap : spHomMat (SpinTL.cap (A)) = SpinTL.capMat (A ^ 2) := SpinTL.cap_val (A)
  rw [hcup, hcap]
  have hz := SpinTL.capAt_mul_cupAt_pred (A ^ 2) 0 0
  have hl : SpinTL.matTensor (1 : Matrix (Fin 0 → Bool) (Fin 0 → Bool) ℂ)
      (SpinTL.capMat (A ^ 2)) = SpinTL.capMat (A ^ 2) := by
    have h := SpinTL.matTensor_leftUnitor (SpinTL.capMat (A ^ 2))
    simpa [SpinTL.matCast_rfl] using h
  simp only [SpinTL.capAt_def, SpinTL.cupAt_def, hl, SpinTL.matTensor_rightUnitor,
    SpinTL.matCast_rfl, Matrix.mul_one] at hz
  have h1 := congrArg (fun M ↦ SpinTL.matCast (by omega : 0 + 1 = 1) * M) hz
  simp only [SpinTL.matCast_rfl, Matrix.one_mul, Matrix.mul_one] at h1 ⊢
  exact h1

private lemma spinTLQuotPA_rec_nestedCup (A : ℂˣ) : ∀ k : ℕ,
    (Nat.rec (𝟙 (sqObj A 0)) (fun k ih ↦
      Eq.mp (congrArg₂ (fun p q ↦ sqObj A p ⟶ sqObj A q) rfl
        (by omega : k + (2 + k) = k + 1 + (k + 1)))
        (ih ≫ Eq.mp (congrArg₂ (fun p q ↦ sqObj A p ⟶ sqObj A q)
            (by omega : k + (0 + k) = k + k) rfl)
          (sqTensor (𝟙 (sqObj A k))
            (sqTensor ((toSpinTLQuot A).map (SpinTL.cup (A))) (𝟙 (sqObj A k)))))) k :
      sqObj A 0 ⟶ sqObj A (k + k)) = (toSpinTLQuot A).map (spNestedCup A k)
  | 0 => by
    rw [spNestedCup_zero, CategoryTheory.Functor.map_id]; rfl
  | k + 1 => by
    dsimp only
    rw [spinTLQuotPA_rec_nestedCup A k, eq_mp_sqObj (hx := rfl) (hy := by omega),
      eq_mp_sqObj (hx := by omega) (hy := rfl),
      show 𝟙 (sqObj A k) = (toSpinTLQuot A).map (𝟙 (SpinTL.of (A) k)) from
        (CategoryTheory.Functor.map_id _ _).symm,
      ← toSpinTLQuot_map_spTensor, ← toSpinTLQuot_map_spTensor]
    simp only [eqToHom_refl, CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id,
      ← Functor.map_comp, Category.assoc]
    congr 1; exact (spNestedCup_succ A k).symm

private lemma spinTLQuotPA_rec_nestedCap (A : ℂˣ) : ∀ k : ℕ,
    (Nat.rec (𝟙 (sqObj A 0)) (fun k ih ↦
      Eq.mp (congrArg₂ (fun p q ↦ sqObj A p ⟶ sqObj A q)
        (by omega : k + (2 + k) = k + 1 + (k + 1)) rfl)
        (sqTensor (𝟙 (sqObj A k))
          (sqTensor ((toSpinTLQuot A).map (SpinTL.cap (A))) (𝟙 (sqObj A k)))) ≫
      Eq.mp (congrArg₂ (fun p q ↦ sqObj A p ⟶ sqObj A q)
        (by omega : k + k = k + (0 + k)) rfl) ih) k :
      sqObj A (k + k) ⟶ sqObj A 0) = (toSpinTLQuot A).map (spNestedCap A k)
  | 0 => by
    rw [spNestedCap_zero, CategoryTheory.Functor.map_id]; rfl
  | k + 1 => by
    dsimp only
    rw [spinTLQuotPA_rec_nestedCap A k, eq_mp_sqObj (hx := by omega) (hy := rfl),
      eq_mp_sqObj (hx := by omega) (hy := rfl),
      show 𝟙 (sqObj A k) = (toSpinTLQuot A).map (𝟙 (SpinTL.of (A) k)) from
        (CategoryTheory.Functor.map_id _ _).symm,
      ← toSpinTLQuot_map_spTensor, ← toSpinTLQuot_map_spTensor]
    simp only [eqToHom_refl, CategoryTheory.Functor.map_id, Category.comp_id,
      ← Functor.map_comp, Category.assoc]
    congr 1; exact (spNestedCap_succ A k).symm

private lemma spinTLQuotPA_pivotal {A : ℂˣ} {a b : ℕ} (f : sqObj A a ⟶ sqObj A b) :
    let nCup := fun m : ℕ ↦ (Nat.rec (𝟙 (sqObj A 0)) (fun k ih ↦
      Eq.mp (congrArg₂ (fun p q ↦ sqObj A p ⟶ sqObj A q) rfl
        (by omega : k + (2 + k) = k + 1 + (k + 1)))
        (ih ≫ Eq.mp (congrArg₂ (fun p q ↦ sqObj A p ⟶ sqObj A q)
            (by omega : k + (0 + k) = k + k) rfl)
          (sqTensor (𝟙 (sqObj A k))
            (sqTensor ((toSpinTLQuot A).map (SpinTL.cup A)) (𝟙 (sqObj A k)))))) m :
      sqObj A 0 ⟶ sqObj A (m + m))
    let nCap := fun m : ℕ ↦ (Nat.rec (𝟙 (sqObj A 0)) (fun k ih ↦
      Eq.mp (congrArg₂ (fun p q ↦ sqObj A p ⟶ sqObj A q)
        (by omega : k + (2 + k) = k + 1 + (k + 1)) rfl)
        (sqTensor (𝟙 (sqObj A k))
          (sqTensor ((toSpinTLQuot A).map (SpinTL.cap A)) (𝟙 (sqObj A k)))) ≫
      Eq.mp (congrArg₂ (fun p q ↦ sqObj A p ⟶ sqObj A q)
        (by omega : k + k = k + (0 + k)) rfl) ih) m :
      sqObj A (m + m) ⟶ sqObj A 0)
    sqTensor (𝟙 (sqObj A b)) (nCup a) ≫
      (Eq.mp (congrArg₂ (fun p q ↦ sqObj A p ⟶ sqObj A q)
          (by omega : b + a + a = b + (a + a)) rfl)
        (sqTensor (sqTensor (𝟙 (sqObj A b)) f) (𝟙 (sqObj A a))) ≫
      Eq.mp (congrArg₂ (fun p q ↦ sqObj A p ⟶ sqObj A q) rfl (Nat.zero_add a))
        (sqTensor (nCap b) (𝟙 (sqObj A a)))) =
    Eq.mp (congrArg₂ (fun p q ↦ sqObj A p ⟶ sqObj A q) (Nat.zero_add b) rfl)
        (sqTensor (nCup a) (𝟙 (sqObj A b))) ≫
      (Eq.mp (congrArg₂ (fun p q ↦ sqObj A p ⟶ sqObj A q)
          (by omega : a + (a + b) = a + a + b) rfl)
        (sqTensor (𝟙 (sqObj A a)) (sqTensor f (𝟙 (sqObj A b)))) ≫
      sqTensor (𝟙 (sqObj A a)) (nCap b)) := by
  intro nCup nCap
  rcases toSpinTLQuot_surjective f with ⟨f', rfl⟩
  dsimp only [nCup, nCap]
  rw [spinTLQuotPA_rec_nestedCup A a, spinTLQuotPA_rec_nestedCap A b,
    eq_mp_sqObj (hx := (by omega : b + a + a = b + (a + a))) (hy := rfl),
    eq_mp_sqObj (hx := rfl) (hy := Nat.zero_add a),
    eq_mp_sqObj (hx := Nat.zero_add b) (hy := rfl),
    eq_mp_sqObj (hx := (by omega : a + (a + b) = a + a + b)) (hy := rfl),
    show 𝟙 (sqObj A b) = (toSpinTLQuot A).map (𝟙 (SpinTL.of (A) b)) from
      (CategoryTheory.Functor.map_id _ _).symm,
    show 𝟙 (sqObj A a) = (toSpinTLQuot A).map (𝟙 (SpinTL.of (A) a)) from
      (CategoryTheory.Functor.map_id _ _).symm,
    ← toSpinTLQuot_map_spTensor, ← toSpinTLQuot_map_spTensor,
    ← toSpinTLQuot_map_spTensor, ← toSpinTLQuot_map_spTensor,
    ← toSpinTLQuot_map_spTensor, ← toSpinTLQuot_map_spTensor,
    ← toSpinTLQuot_map_spTensor, ← toSpinTLQuot_map_spTensor]
  simp only [← Functor.map_comp]
  congr 1; apply spHomMat_ext
  have hlr : spHomMat (f'ᘁ) = spHomMat (ᘁf') :=
    congrArg spHomMat (spinTL_rightAdjointMate_eq_leftAdjointMate f')
  rw [spHomMat_rightAdjointMate, spHomMat_leftAdjointMate] at hlr
  simp only [spHomMat_comp, homMat_spTensor, spHomMat_id, spHomMat_eqToHom,
    homMat_spNestedCup, homMat_spNestedCap, SpinTL.matCast_rfl, Matrix.mul_one, Matrix.one_mul,
    Matrix.mul_assoc]
  have ha1 := SpinTL.matTensor_assoc (1 : Matrix (Fin b → Bool) (Fin b → Bool) ℂ) (spHomMat f')
    (1 : Matrix (Fin a → Bool) (Fin a → Bool) ℂ)
  have ha2 := SpinTL.matTensor_assoc (1 : Matrix (Fin a → Bool) (Fin a → Bool) ℂ) (spHomMat f')
    (1 : Matrix (Fin b → Bool) (Fin b → Bool) ℂ)
  have hr1 : SpinTL.matCast (by omega : b + (b + a) = b + b + a) *
      SpinTL.matTensor (1 : Matrix (Fin b → Bool) _ ℂ)
        (SpinTL.matTensor (spHomMat f') (1 : Matrix (Fin a → Bool) _ ℂ)) =
      SpinTL.matTensor (SpinTL.matTensor (1 : Matrix (Fin b → Bool) _ ℂ) (spHomMat f'))
        (1 : Matrix (Fin a → Bool) _ ℂ) *
        SpinTL.matCast (by omega : b + (a + a) = b + a + a) := by
    have h := congrArg (fun M ↦ SpinTL.matCast (by omega : b + (b + a) = b + b + a) * M *
      SpinTL.matCast (by omega : b + (a + a) = b + a + a)) ha1.symm
    rw [Matrix.mul_assoc (SpinTL.matCast _), Matrix.mul_assoc (SpinTL.matTensor _ _),
      SpinTL.matCast_mul_matCast, SpinTL.matCast_rfl, Matrix.mul_one,
      ← Matrix.mul_assoc (SpinTL.matCast _) (SpinTL.matCast _),
      SpinTL.matCast_mul_matCast, SpinTL.matCast_rfl, Matrix.one_mul] at h
    exact h
  have hr2 : SpinTL.matCast (by omega : a + b + b = a + (b + b)) *
      SpinTL.matTensor
        (SpinTL.matTensor (1 : Matrix (Fin a → Bool) _ ℂ) (spHomMat f'))
        (1 : Matrix (Fin b → Bool) _ ℂ) =
      SpinTL.matTensor (1 : Matrix (Fin a → Bool) _ ℂ)
        (SpinTL.matTensor (spHomMat f') (1 : Matrix (Fin b → Bool) _ ℂ)) *
        SpinTL.matCast (by omega : a + a + b = a + (a + b)) := ha2
  simp only [SpinTL.matCast_rfl, Matrix.mul_one, Matrix.one_mul] at hlr ⊢
  rw [← Matrix.mul_assoc (SpinTL.matCast (by omega : b + (b + a) = b + b + a)), hr1] at hlr
  rw [← Matrix.mul_assoc (SpinTL.matCast (by omega : a + b + b = a + (b + b))), hr2] at hlr
  simp only [Matrix.mul_assoc] at hlr ⊢
  exact hlr

/-- The unshaded planar algebra structure on the semisimplified Temperley-Lieb quotient
`SpinTLQuot A`. Exposed so `(spinTLQuotPA A).Hom a b` reduces definitionally to
`sqObj A a ⟶ sqObj A b`. -/
@[expose] noncomputable def spinTLQuotPA (A : ℂˣ) : UnshadedPlanarAlgebra where
  Hom a b := sqObj A a ⟶ sqObj A b
  addCommGroup _ _ := inferInstance
  module _ _ := inferInstance
  id a := 𝟙 (sqObj A a)
  comp f g := f ≫ g
  tensor f g := sqTensor f g
  cup := (toSpinTLQuot A).map (SpinTL.cup (A))
  cap := (toSpinTLQuot A).map (SpinTL.cap (A))
  comp_zero_left _ := by simp
  comp_zero_right _ := by simp
  comp_add_left f₁ f₂ g := Preadditive.add_comp _ _ _ f₁ f₂ g
  comp_add_right f g₁ g₂ := Preadditive.comp_add _ _ _ f g₁ g₂
  comp_smul_left r f g := Linear.smul_comp _ _ _ r f g
  comp_smul_right r f g := Linear.comp_smul _ _ _ f r g
  tensor_zero_left g := by exact spinTLQuotPA_tensor_zero_left g
  tensor_zero_right f := by exact spinTLQuotPA_tensor_zero_right f
  tensor_add_left f₁ f₂ g := by exact spinTLQuotPA_tensor_add_left f₁ f₂ g
  tensor_add_right f g₁ g₂ := by exact spinTLQuotPA_tensor_add_right f g₁ g₂
  tensor_smul_left r f g := by exact spinTLQuotPA_tensor_smul_left r f g
  tensor_smul_right r f g := by exact spinTLQuotPA_tensor_smul_right r f g
  id_comp f := Category.id_comp f
  comp_id f := Category.comp_id f
  comp_assoc f g h := Category.assoc f g h
  tensor_id a b := by exact spinTLQuotPA_tensor_id A a b
  tensor_comp f₁ g₁ f₂ g₂ := by exact spinTLQuotPA_tensor_comp f₁ g₁ f₂ g₂
  tensor_assoc f g h := by exact spinTLQuotPA_tensor_assoc f g h
  tensor_id_left f := by exact spinTLQuotPA_tensor_id_left f
  tensor_id_right f := by exact spinTLQuotPA_tensor_id_right f
  zig_left := by exact spinTLQuotPA_zig_left A
  zig_right := by exact spinTLQuotPA_zig_right A
  pivotal f := by exact spinTLQuotPA_pivotal f

/-! ### Bridges between `spinTLQuotPA A` and `SpinTLQuot A` -/

lemma spinTLQuotPA_castHom {A : ℂˣ} {a b a' b' : ℕ} (ha : a = a') (hb : b = b')
    (u : (spinTLQuotPA A).Hom a b) :
    (spinTLQuotPA A).castHom ha hb u =
      eqToHom (congrArg (sqObj A) ha.symm) ≫ u ≫ eqToHom (congrArg (sqObj A) hb) := by
  subst ha; subst hb
  rw [(spinTLQuotPA A).castHom_rfl, eqToHom_refl, eqToHom_refl]
  let u' : sqObj A a ⟶ sqObj A b := u
  -- retype `u` as a `sqObj` hom `u'`; the goal is `u' = 𝟙 ≫ u' ≫ 𝟙`
  change u' = 𝟙 (sqObj A a) ≫ u' ≫ 𝟙 (sqObj A b)
  rw [Category.comp_id, Category.id_comp]

lemma spinTLQuotPA_castHom_map {A : ℂˣ} {a b a' b' : ℕ} (ha : a = a') (hb : b = b')
    (u : (spinTLQuotPA A).Hom a b) :
    (spinTLQuotPA A).castHom ha hb u =
      (toSpinTLQuot A).map (eqToHom (congrArg (SpinTL.of (A)) ha.symm)) ≫ u ≫
        (toSpinTLQuot A).map (eqToHom (congrArg (SpinTL.of (A)) hb)) := by
  subst ha; subst hb
  rw [(spinTLQuotPA A).castHom_rfl, eqToHom_refl, CategoryTheory.Functor.map_id]
  let u' : sqObj A a ⟶ sqObj A b := u
  -- retype `u` as a `sqObj` hom `u'`; the goal is `u' = 𝟙 ≫ u' ≫ 𝟙`
  change u' = 𝟙 (sqObj A a) ≫ u' ≫ 𝟙 (sqObj A b)
  rw [Category.comp_id, Category.id_comp]

lemma spinTLQuotPA_delta (A : ℂˣ) :
    (spinTLQuotPA A).comp (spinTLQuotPA A).cup (spinTLQuotPA A).cap =
      SpinTL.delta A • (spinTLQuotPA A).id 0 := by
  -- PA `cup`, `cap`, `comp`, `id` are `map cup`, `map cap`, `≫`, `𝟙`
  change (toSpinTLQuot A).map (SpinTL.cup (A)) ≫ (toSpinTLQuot A).map (SpinTL.cap (A)) =
    SpinTL.delta A • 𝟙 (sqObj A 0)
  rw [← Functor.map_comp, SpinTL.cup_comp_cap, Functor.map_smul,
    CategoryTheory.Functor.map_id]

lemma spinTLQuotPA_id_zero_ne_zero (A : ℂˣ) : (spinTLQuotPA A).id 0 ≠ 0 := by
  intro h
  have h1 : (toSpinTLQuot A).map (𝟙 (SpinTL.of (A) 0)) = 0 := by
    change 𝟙 (sqObj A 0) = 0 at h -- PA `id 0` is `𝟙 (sqObj A 0)`
    rwa [CategoryTheory.Functor.map_id]
  have hmem := ((SpinTL.negligibleIdeal (A)).toMorphismIdeal.quotientFunctor_map_eq_zero_iff).mp
    h1
  have htr0 := (SpinTL.mem_negligibleIdeal_hom.mp hmem) (𝟙 _)
  rw [Category.comp_id] at htr0
  have htr1 : (TauCeti.rightTrace (𝟙 (SpinTL.of A 0))).val Fin.elim0 Fin.elim0 = 1 := by
    have hid : 𝟙 (SpinTL.of A 0) =
        (SpinTL.tlToSpinTL A 0 (1 : TemperleyLieb ℂ (SpinTL.delta A) 0)).asHom := by
      rw [map_one]; rfl
    rw [hid, SpinTL.rightTrace_tlToSpinTL_eq_markovTrace, markovTrace_one]
    simp
  have h0 : (TauCeti.rightTrace (𝟙 (SpinTL.of (A) 0))).val Fin.elim0 Fin.elim0 = 0 := by
    rw [htr0]; rfl
  exact one_ne_zero (htr1.symm.trans h0)

lemma spinTLQuotPA_nestedCup (A : ℂˣ) : ∀ k : ℕ,
    (spinTLQuotPA A).nestedCup k = (toSpinTLQuot A).map (spNestedCup A k)
  | 0 => by
    rw [(spinTLQuotPA A).nestedCup_zero, spNestedCup_zero, CategoryTheory.Functor.map_id]; rfl
  | k + 1 => by
    rw [(spinTLQuotPA A).nestedCup_succ, spinTLQuotPA_nestedCup A k, (spinTLQuotPA A).atPos_def,
      spinTLQuotPA_castHom]
    -- PA `atPos` is `sqTensor` with `𝟙` between casts
    change _ ≫ (eqToHom _ ≫ sqTensor (sqTensor (𝟙 (sqObj A k))
      ((toSpinTLQuot A).map (SpinTL.cup (A)))) (𝟙 (sqObj A k)) ≫ eqToHom _) = _
    rw [show 𝟙 (sqObj A k) = (toSpinTLQuot A).map (𝟙 (SpinTL.of (A) k)) from
        (CategoryTheory.Functor.map_id _ _).symm,
      ← toSpinTLQuot_map_spTensor, ← toSpinTLQuot_map_spTensor,
      eqToHom_sqObj (by omega), eqToHom_sqObj (by omega)]
    simp only [← Functor.map_comp]
    congr 1; apply spHomMat_ext
    simp only [spHomMat_comp, homMat_spNestedCup, homMat_spTensor, spHomMat_id, spHomMat_eqToHom]
    have hcup : spHomMat (SpinTL.cup (A)) = SpinTL.cupMat (A ^ 2) := SpinTL.cup_val (A)
    rw [hcup, SpinTL.nestedCupMat_succ, SpinTL.cupAt_def]
    simp only [Matrix.mul_assoc, SpinTL.matCast_rfl, Matrix.mul_one]

lemma spinTLQuotPA_nestedCap (A : ℂˣ) : ∀ k : ℕ,
    (spinTLQuotPA A).nestedCap k = (toSpinTLQuot A).map (spNestedCap A k)
  | 0 => by
    rw [(spinTLQuotPA A).nestedCap_zero, spNestedCap_zero, CategoryTheory.Functor.map_id]; rfl
  | k + 1 => by
    rw [(spinTLQuotPA A).nestedCap_succ, spinTLQuotPA_nestedCap A k, (spinTLQuotPA A).atPos_def,
      spinTLQuotPA_castHom]
    -- PA `atPos` is `sqTensor` with `𝟙` between casts
    change (eqToHom _ ≫ sqTensor (sqTensor (𝟙 (sqObj A k))
      ((toSpinTLQuot A).map (SpinTL.cap (A)))) (𝟙 (sqObj A k)) ≫ eqToHom _) ≫ _ = _
    rw [show 𝟙 (sqObj A k) = (toSpinTLQuot A).map (𝟙 (SpinTL.of (A) k)) from
        (CategoryTheory.Functor.map_id _ _).symm,
      ← toSpinTLQuot_map_spTensor, ← toSpinTLQuot_map_spTensor,
      eqToHom_sqObj (by omega), eqToHom_sqObj (by omega)]
    simp only [← Functor.map_comp]
    congr 1; apply spHomMat_ext
    simp only [spHomMat_comp, homMat_spNestedCap, homMat_spTensor, spHomMat_id, spHomMat_eqToHom]
    have hcap : spHomMat (SpinTL.cap (A)) = SpinTL.capMat (A ^ 2) := SpinTL.cap_val (A)
    rw [hcap, SpinTL.nestedCapMat_succ, SpinTL.capAt_def]
    simp only [Matrix.mul_assoc, SpinTL.matCast_rfl, Matrix.one_mul]

lemma spinTLQuotPA_rightMate {A : ℂˣ} {a b : ℕ} (f : SpinTL.of (A) a ⟶ SpinTL.of (A) b) :
    (spinTLQuotPA A).rightMate ((toSpinTLQuot A).map f) = (toSpinTLQuot A).map (fᘁ) := by
  let f0 : (spinTLQuotPA A).Hom a b := (toSpinTLQuot A).map f
  change (spinTLQuotPA A).rightMate f0 = (toSpinTLQuot A).map (fᘁ) -- name the input `f0`
  rw [(spinTLQuotPA A).rightMate_def,
    (spinTLQuotPA A).atPos_def, (spinTLQuotPA A).atPos_def, (spinTLQuotPA A).atPos_def,
    spinTLQuotPA_nestedCup, spinTLQuotPA_nestedCap,
    spinTLQuotPA_castHom_map, spinTLQuotPA_castHom_map, spinTLQuotPA_castHom_map]
  dsimp only [spinTLQuotPA, f0]
  rw [show 𝟙 (sqObj A b) = (toSpinTLQuot A).map (𝟙 (SpinTL.of (A) b)) from
      (CategoryTheory.Functor.map_id _ _).symm,
    show 𝟙 (sqObj A a) = (toSpinTLQuot A).map (𝟙 (SpinTL.of (A) a)) from
      (CategoryTheory.Functor.map_id _ _).symm,
    show 𝟙 (sqObj A 0) = (toSpinTLQuot A).map (𝟙 (SpinTL.of (A) 0)) from
      (CategoryTheory.Functor.map_id _ _).symm,
    ← toSpinTLQuot_map_spTensor, ← toSpinTLQuot_map_spTensor,
    ← toSpinTLQuot_map_spTensor, ← toSpinTLQuot_map_spTensor,
    ← toSpinTLQuot_map_spTensor, ← toSpinTLQuot_map_spTensor]
  simp only [← Functor.map_comp]
  apply congrArg (toSpinTLQuot A).map
  apply spHomMat_ext
  rw [spHomMat_rightAdjointMate]
  simp only [spHomMat_comp, homMat_spTensor, spHomMat_id, spHomMat_eqToHom,
    homMat_spNestedCup, homMat_spNestedCap, SpinTL.matTensor_rightUnitor,
    SpinTL.matCast_rfl, Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc]
  have ha1 := SpinTL.matTensor_assoc (1 : Matrix (Fin b → Bool) (Fin b → Bool) ℂ) (spHomMat f)
    (1 : Matrix (Fin a → Bool) (Fin a → Bool) ℂ)
  have hr1 : SpinTL.matCast (by omega : b + (b + a) = b + b + a) *
      SpinTL.matTensor (1 : Matrix (Fin b → Bool) (Fin b → Bool) ℂ)
        (SpinTL.matTensor (spHomMat f) (1 : Matrix (Fin a → Bool) (Fin a → Bool) ℂ)) =
      SpinTL.matTensor (SpinTL.matTensor (1 : Matrix (Fin b → Bool) (Fin b → Bool) ℂ) (spHomMat f))
        (1 : Matrix (Fin a → Bool) (Fin a → Bool) ℂ) *
        SpinTL.matCast (by omega : b + (a + a) = b + a + a) := by
    have h := congrArg (fun M ↦ SpinTL.matCast (by omega : b + (b + a) = b + b + a) * M *
      SpinTL.matCast (by omega : b + (a + a) = b + a + a)) ha1.symm
    rw [Matrix.mul_assoc (SpinTL.matCast _), Matrix.mul_assoc (SpinTL.matTensor _ _),
      SpinTL.matCast_mul_matCast, SpinTL.matCast_rfl, Matrix.mul_one,
      ← Matrix.mul_assoc (SpinTL.matCast _) (SpinTL.matCast _),
      SpinTL.matCast_mul_matCast, SpinTL.matCast_rfl, Matrix.one_mul] at h
    exact h
  have hlu : SpinTL.matTensor (1 : Matrix (Fin 0 → Bool) (Fin 0 → Bool) ℂ)
      (SpinTL.nestedCapMat (A ^ 2) b) =
      SpinTL.nestedCapMat (A ^ 2) b * SpinTL.matCast (by omega : 0 + (b + b) = b + b) := by
    have h := SpinTL.matTensor_leftUnitor (SpinTL.nestedCapMat (A ^ 2) b)
    simpa only [SpinTL.matCast_rfl, Matrix.one_mul] using h
  rw [hlu, ← Matrix.mul_one (1 : Matrix (Fin a → Bool) (Fin a → Bool) ℂ),
    ← SpinTL.matTensor_mul, Matrix.mul_one, Matrix.mul_assoc,
    ← Matrix.mul_assoc (SpinTL.matTensor (SpinTL.matCast _) _)]
  have hmc : ∀ {x y : ℕ} (h : x = y),
      SpinTL.matTensor (SpinTL.matCast h) (1 : Matrix (Fin a → Bool) (Fin a → Bool) ℂ) *
        SpinTL.matCast (by omega : y + a = x + a) =
      (1 : Matrix (Fin (y + a) → Bool) (Fin (y + a) → Bool) ℂ) := by
    intro x y h; subst h
    rw [SpinTL.matCast_rfl, SpinTL.matCast_rfl, Matrix.mul_one]
    ext s t
    simp only [SpinTL.matTensor, Matrix.of_apply, Matrix.one_apply]
    by_cases hst : s = t
    · subst hst; simp
    · rw [ite_eq_right (fun h ↦ absurd h hst)]
      by_cases h1 : (fun i ↦ s (Fin.castAdd a i)) = fun i ↦ t (Fin.castAdd a i)
      · have h2 : (fun j ↦ s (Fin.natAdd x j)) ≠ fun j ↦ t (Fin.natAdd x j) := by
          intro h2; apply hst; ext k
          by_cases hk : k.val < x
          · exact congrFun h1 ⟨k.val, hk⟩
          · have h2' := congrFun h2 ⟨k.val - x, by omega⟩
            simpa only [Fin.natAdd, show x + (k.val - x) = k.val by omega] using h2'
        simp [h1, h2]
      · simp [h1]
  rw [hmc (by omega : 0 + (b + b) = b + b), Matrix.one_mul,
    ← Matrix.mul_assoc (SpinTL.matCast (by omega : b + (b + a) = b + b + a)), hr1]
  simp only [Matrix.mul_assoc]

lemma cupAt_mul_capAt_eq_genAt_val (A : ℂˣ) (a b : ℕ) :
    SpinTL.cupAt (A ^ 2) a b * SpinTL.capAt (A ^ 2) a b =
      spHomMat (SpinTL.genAt A (a + 2 + b) ⟨a, by omega⟩) := by
  have ha : a + 1 < a + 2 + b := by omega
  rw [SpinTL.cupAt_def, SpinTL.capAt_def, SpinTL.matTensor_mul, SpinTL.matTensor_mul,
    Matrix.one_mul, Matrix.one_mul]
  change _ = (SpinTL.genAt A (a + 2 + b) ⟨a, by omega⟩).val -- RHS `spHomMat` as `.val` of `genAt`
  rw [SpinTL.genAt_val]
  ext s t
  simp only [SpinTL.matTensor_apply, Matrix.one_apply, Matrix.mul_apply, SpinTL.cupMat_apply,
    SpinTL.capMat_apply, spinGenerator_apply, Finset.univ_unique, Finset.sum_singleton]
  have hiff :
      ((fun j : Fin a ↦ s (Fin.castAdd b (Fin.castAdd 2 j))) =
          (fun j : Fin a ↦ t (Fin.castAdd b (Fin.castAdd 2 j))) ∧
        (fun j : Fin b ↦ s (Fin.natAdd (a + 2) j)) =
          (fun j : Fin b ↦ t (Fin.natAdd (a + 2) j))) ↔
      (∀ l ∉ ({(⟨a, by omega⟩ : Fin (a + 2 + b)), ⟨a + 1, ha⟩} : Finset (Fin (a + 2 + b))),
        s l = t l) := by
    constructor
    · rintro ⟨h1, h2⟩ l hl
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
      have hl1 : l.val ≠ a := fun h ↦ hl.left (Fin.ext h)
      have hl2 : l.val ≠ a + 1 := fun h ↦ hl.right (Fin.ext h)
      by_cases hlt : l.val < a
      · have h := congr_fun h1 ⟨l.val, hlt⟩
        convert h using 2 <;> exact Fin.ext (by simp)
      · have hgt : a + 2 ≤ l.val := by omega
        have h := congr_fun h2 ⟨l.val - (a + 2), by omega⟩
        convert h using 2 <;> exact Fin.ext (by simp only [Fin.val_natAdd]; omega)
    · intro h
      refine ⟨funext fun j ↦ h _ ?_, funext fun j ↦ h _ ?_⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, Fin.val_castAdd, not_or]
        omega
      · simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, Fin.val_natAdd, not_or]
        omega
  by_cases hall :
      ∀ l ∉ ({(⟨a, by omega⟩ : Fin (a + 2 + b)), ⟨a + 1, ha⟩} : Finset (Fin (a + 2 + b))),
        s l = t l
  · obtain ⟨h1, h2⟩ := hiff.mpr hall
    simp only [h1, h2, ↓reduceIte, one_mul, mul_one]
    exact (ite_eq_left hall).symm ▸ congrArg₂ (· * ·)
      (congrArg₂ (spinCup (A ^ 2)) (congrArg s (Fin.ext (by simp)))
        (congrArg s (Fin.ext (by simp))))
      (congrArg₂ (spinCap (A ^ 2)) (congrArg t (Fin.ext (by simp)))
        (congrArg t (Fin.ext (by simp))))
  · have hnot : ¬ ((fun j : Fin a ↦ s (Fin.castAdd b (Fin.castAdd 2 j))) =
        (fun j : Fin a ↦ t (Fin.castAdd b (Fin.castAdd 2 j))) ∧
        (fun j : Fin b ↦ s (Fin.natAdd (a + 2) j)) =
        (fun j : Fin b ↦ t (Fin.natAdd (a + 2) j))) :=
      fun hp ↦ hall (hiff.mp hp)
    rw [not_and_or] at hnot
    rcases hnot with h1 | h2
    · simp only [h1, ↓reduceIte, zero_mul]
      exact (ite_eq_right hall).symm
    · simp only [h2, ↓reduceIte, mul_zero]
      exact (ite_eq_right hall).symm

lemma spHomMat_genAt_eq (A : ℂˣ) (m i r : ℕ) (hi : i + 1 < m) (hm : i + 2 + r = m) :
    SpinTL.matCast hm *
      SpinTL.matTensor (SpinTL.matTensor (1 : Matrix (Fin i → Bool) _ ℂ)
        (SpinTL.cupMat (A ^ 2) * SpinTL.capMat (A ^ 2)))
        (1 : Matrix (Fin r → Bool) _ ℂ) *
      SpinTL.matCast hm.symm =
    spHomMat (SpinTL.genAt (A) m ⟨i, by omega⟩) := by
  subst hm
  rw [SpinTL.matCast_rfl, Matrix.one_mul, Matrix.mul_one, ← cupAt_mul_capAt_eq_genAt_val A i r,
    SpinTL.cupAt_def, SpinTL.capAt_def, SpinTL.matTensor_mul, SpinTL.matTensor_mul,
    Matrix.one_mul, Matrix.one_mul]

lemma spinTLQuotPA_eAt (A : ℂˣ) (m i : ℕ) (hi : i + 1 < m) :
    (spinTLQuotPA A).eAt m i hi = (toSpinTLQuot A).map (SpinTL.genAt (A) m ⟨i, by omega⟩) := by
  rw [(spinTLQuotPA A).eAt_def, (spinTLQuotPA A).atPos_def, spinTLQuotPA_castHom]
  -- PA `eAt` is `sqTensor` of `map cap ≫ map cup` with `𝟙`, between casts
  change eqToHom _ ≫ sqTensor (sqTensor (𝟙 (sqObj A i))
    ((toSpinTLQuot A).map (SpinTL.cap (A)) ≫ (toSpinTLQuot A).map (SpinTL.cup (A))))
    (𝟙 (sqObj A (m - i - 2))) ≫ eqToHom _ = _
  rw [← Functor.map_comp,
    show 𝟙 (sqObj A i) = (toSpinTLQuot A).map (𝟙 (SpinTL.of (A) i)) from
      (CategoryTheory.Functor.map_id _ _).symm,
    show 𝟙 (sqObj A (m - i - 2)) = (toSpinTLQuot A).map (𝟙 (SpinTL.of (A) (m - i - 2))) from
      (CategoryTheory.Functor.map_id _ _).symm,
    ← toSpinTLQuot_map_spTensor, ← toSpinTLQuot_map_spTensor,
    eqToHom_sqObj (by omega), eqToHom_sqObj (by omega)]
  simp only [← Functor.map_comp]
  congr 1; apply spHomMat_ext
  simp only [spHomMat_comp, homMat_spTensor, spHomMat_id, spHomMat_eqToHom]
  have hcup : spHomMat (SpinTL.cup (A)) = SpinTL.cupMat (A ^ 2) := SpinTL.cup_val (A)
  have hcap : spHomMat (SpinTL.cap (A)) = SpinTL.capMat (A ^ 2) := SpinTL.cap_val (A)
  rw [hcup, hcap]
  exact spHomMat_genAt_eq A m i (m - i - 2) hi (by omega)

lemma iso_inv_eq_sp {C : Type*} [Category C] {X Y : C} (e : X ≅ Y) {g : Y ⟶ X}
    (h : e.hom ≫ g = 𝟙 X) : e.inv = g := by
  rw [← Category.comp_id e.inv, ← h, ← Category.assoc, e.inv_hom_id, Category.id_comp]

lemma braiding_inv_hexagon_forward_sp {A : ℂˣ} (X Y Z : SpinTL A) :
    (β_ X (Y ⊗ Z)).inv =
      (α_ Y Z X).hom ≫ (Y ◁ (β_ X Z).inv) ≫ (α_ Y X Z).inv ≫
        ((β_ X Y).inv ▷ Z) ≫ (α_ X Y Z).hom := by
  apply iso_inv_eq_sp
  have hfwd := BraidedCategory.hexagon_forward X Y Z
  have h1 := congrArg ((α_ X Y Z).inv ≫ · ≫ (α_ Y Z X).inv) hfwd
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id, Category.comp_id] at h1
  rw [h1]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, ← MonoidalCategory.comp_whiskerRight_assoc,
    Iso.hom_inv_id, whiskerLeft_id, id_whiskerRight, Category.id_comp, Iso.inv_hom_id]

lemma braiding_inv_hexagon_reverse_sp {A : ℂˣ} (X Y Z : SpinTL A) :
    (β_ (X ⊗ Y) Z).inv =
      (α_ Z X Y).inv ≫ ((β_ X Z).inv ▷ Y) ≫ (α_ X Z Y).hom ≫
        (X ◁ (β_ Y Z).inv) ≫ (α_ X Y Z).inv := by
  apply iso_inv_eq_sp
  have hrev := BraidedCategory.hexagon_reverse X Y Z
  have h1 := congrArg ((α_ X Y Z).hom ≫ · ≫ (α_ Z X Y).hom) hrev
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id, Category.comp_id] at h1
  rw [h1]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, ← MonoidalCategory.comp_whiskerRight_assoc,
    whiskerLeft_id, id_whiskerRight, Category.id_comp, Iso.hom_inv_id]

lemma sp_gen2_val_eq (A : ℂˣ) :
    spHomMat (SpinTL.gen2 A) = SpinTL.cupMat (A ^ 2) * SpinTL.capMat (A ^ 2) := by
  change (SpinTL.gen2 A).val = _ -- `spHomMat` is `.val`
  rw [SpinTL.gen2_def, SpinTL.comp_val, SpinTL.cup_val, SpinTL.cap_val]
  rfl

lemma sp_gen2_sq (A : ℂˣ) :
    SpinTL.gen2 A ≫ SpinTL.gen2 A = SpinTL.delta A • SpinTL.gen2 A :=
  SpinTL.gen2_comp_gen2 A

end Papers.arxiv_0808_0764

end
