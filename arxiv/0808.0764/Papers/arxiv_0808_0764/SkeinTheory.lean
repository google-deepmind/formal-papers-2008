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

public import Papers.arxiv_0808_0764.D2nPresentation

import Mathlib.Tactic.Ring

/-!
# Skein Theory Consequences and Partial Braiding (Sections 3.1 to 3.2)

This module formalizes Sections 3.1 and 3.2 of Morrison, Peters, and Snyder,
*Skein theory for the $D_{2n}$ planar algebras* (`arXiv:0808.0764v4`):

* **Theorem 3.1 (`easyconsequences`)**:
  1. `d2nPA_StimesS`: `genSSquare ∘ genSSquare = f^{(2n - 2)}`.
  2. `d2nPA_otherScaps`: capping any adjacent pair of strands of `S` yields `0`.
  3. `d2nPA_jw_top_eq_zero`: `f^{(4n - 3)} = 0` in `D2nPA n hn`.
  4. `d2nPA_enoughcappings`: any `T, T' ∈ Hom 0 m` (`m ≥ 4n - 3`) agreeing on `4n - 4` consecutive
     cappings are equal.
* **Star planar algebra structure on `D2nPA n hn`** (`instStarPlanarAlgebraD2nPA`): constructed via
  the conjugate-linear opposite planar algebra `UnshadedPlanarAlgebra.conjOp` and `D2nPA.lift`,
  satisfying `adj (genS n hn) = genSDown n hn` and `adj (genSSquare n hn) = genSSquare n hn`.
* **Theorem 3.2 (`thm:passacrossS`)**:
  1. `d2nPA_pullover`: pulling a strand over `S` has factor `+1`.
  2. `d2nPA_pullunder`: pulling a strand under `S` has factor `-1`.
  Together with the strand-sliding variants `d2nPA_pullOver_right`, `d2nPA_pullOver_left`,
  `d2nPA_pullUnder_right`, and `d2nPA_pullUnder_left`.
-/

public section

namespace Papers.arxiv_0808_0764

open UnshadedPlanarAlgebra

/-! ### General Planar Algebra Identities for `S`-Box Contractions and `conjOp` -/

namespace UnshadedPlanarAlgebra

variable (P : UnshadedPlanarAlgebra)

private lemma unbendRight_injective (a b : ℕ) :
    Function.Injective (P.unbendRight a b) := fun x y h ↦ by
  have := congrArg (P.bendRight a b) h
  rwa [P.bendRight_unbendRight, P.bendRight_unbendRight] at this

private lemma rightMate_tensor_split {a₁ b₁ a₂ b₂ : ℕ}
    (f : P.Hom a₁ b₁) (g : P.Hom a₂ b₂) :
    P.atPos 0 (P.tensor f g) (b₁ + b₂)
        (by omega : 0 + (a₁ + a₂) + (b₁ + b₂) = a₁ + a₂ + (b₁ + b₂))
        (by omega : 0 + (b₁ + b₂) + (b₁ + b₂) = (b₁ + b₂) + (b₁ + b₂)) =
      P.comp (P.atPos 0 f (a₂ + (b₁ + b₂)) (by omega)
          (by omega : 0 + b₁ + (a₂ + (b₁ + b₂)) = b₁ + a₂ + (b₂ + b₁)))
        (P.atPos b₁ g (b₂ + b₁) (by omega)
          (by omega : b₁ + b₂ + (b₂ + b₁) = (b₁ + b₂) + (b₁ + b₂))) := by
  have hstep_gen : ∀ m (hm : m = b₁ + b₂),
      P.castHom (by omega : b₁ + a₂ + m = b₁ + (a₂ + (b₁ + b₂)))
        (by omega : b₁ + b₂ + m = b₁ + (b₂ + (b₁ + b₂)))
        (P.tensor (P.tensor (P.id b₁) g) (P.id m)) =
      P.tensor (P.id b₁) (P.tensor g (P.id (b₁ + b₂))) := by
    intro m hm; subst hm; exact P.tensor_assoc_castHom (P.id b₁) g (P.id (b₁ + b₂))
  have hstep := hstep_gen (b₂ + b₁) (Nat.add_comm b₂ b₁)
  rw [P.atPos_zero_left, P.atPos_zero_left, P.atPos_def,
    ← P.castHom_trans rfl (by omega : b₁ + (a₂ + (b₁ + b₂)) = b₁ + a₂ + (b₂ + b₁))
      (by omega : a₁ + (a₂ + (b₁ + b₂)) = a₁ + a₂ + (b₁ + b₂)) rfl,
    P.castHom_comp_left,
    ← P.castHom_trans (by omega : b₁ + a₂ + (b₂ + b₁) = b₁ + a₂ + (b₂ + b₁)) rfl rfl
      (by omega : b₁ + b₂ + (b₂ + b₁) = (b₁ + b₂) + (b₁ + b₂)),
    P.castHom_comp_right, P.castHom_trans,
    P.castHom_comp_mid (by omega : b₁ + (a₂ + (b₁ + b₂)) = b₁ + a₂ + (b₂ + b₁)),
    P.castHom_trans,
    ← P.castHom_trans (by omega : b₁ + a₂ + (b₂ + b₁) = b₁ + (a₂ + (b₁ + b₂)))
      (by omega : b₁ + b₂ + (b₂ + b₁) = b₁ + (b₂ + (b₁ + b₂)))
      rfl (by omega : b₁ + (b₂ + (b₁ + b₂)) = b₁ + b₂ + (b₂ + b₁)),
    hstep, P.castHom_comp_right, P.castHom_trans,
    ← P.tensor_id a₂ (b₁ + b₂), P.tensor_comp, P.comp_id,
    P.tensor_comp, P.id_comp, P.id_comp, ← P.tensor_assoc_castHom f g (P.id (b₁ + b₂)),
    P.castHom_trans]

private lemma rightMate_tensor_join {a₁ b₁ a₂ b₂ : ℕ}
    (f : P.Hom a₁ b₁) (g : P.Hom a₂ b₂) :
    P.comp (P.atPos (a₁ + a₂) (P.rightMate g) b₁ (by omega)
        (by omega : a₁ + a₂ + a₂ + b₁ = a₁ + (a₂ + a₂) + b₁))
      (P.atPos (a₁ + (a₂ + a₂)) (P.rightMate f) 0 (by omega)
        (by omega : a₁ + (a₂ + a₂) + a₁ + 0 = (a₁ + a₂) + (a₁ + a₂))) =
      P.atPos (a₁ + a₂) (P.tensor (P.rightMate g) (P.rightMate f)) 0
        (by omega : (a₁ + a₂) + (b₂ + b₁) + 0 = a₁ + a₂ + (b₁ + b₂))
        (by omega : (a₁ + a₂) + (a₂ + a₁) + 0 = (a₁ + a₂) + (a₁ + a₂)) := by
  rw [P.atPos_def, P.atPos_def, P.atPos_def]
  simp only [P.tensor_id_right]
  have hmid : P.castHom (by omega : a₁ + (a₂ + a₂) + b₁ = (a₁ + a₂) + a₂ + b₁)
        (by omega : a₁ + (a₂ + a₂) + a₁ = (a₁ + a₂) + a₂ + a₁)
        (P.tensor (P.id (a₁ + (a₂ + a₂))) (P.rightMate f)) =
      P.tensor (P.tensor (P.id (a₁ + a₂)) (P.id a₂)) (P.rightMate f) := by
    have h : ∀ k (hk : k = (a₁ + a₂) + a₂),
        P.castHom (by omega : k + b₁ = (a₁ + a₂) + a₂ + b₁)
          (by omega : k + a₁ = (a₁ + a₂) + a₂ + a₁)
          (P.tensor (P.id k) (P.rightMate f)) =
        P.tensor (P.id ((a₁ + a₂) + a₂)) (P.rightMate f) := by
      intro k hk; subst hk; exact P.castHom_rfl _
    rw [h (a₁ + (a₂ + a₂)) (by omega), P.tensor_id]
  rw [← P.castHom_trans rfl (by omega : (a₁ + a₂) + a₂ + b₁ = a₁ + (a₂ + a₂) + b₁)
        (by omega : (a₁ + a₂) + b₂ + b₁ = a₁ + a₂ + (b₁ + b₂)) rfl,
    P.castHom_comp_left,
    ← P.castHom_trans (by omega : (a₁ + (a₂ + a₂)) + b₁ = a₁ + (a₂ + a₂) + b₁) rfl rfl
        (by omega : (a₁ + (a₂ + a₂)) + a₁ = (a₁ + a₂) + (a₁ + a₂)),
    P.castHom_comp_right, P.castHom_trans,
    P.castHom_comp_mid (by omega : (a₁ + a₂) + a₂ + b₁ = (a₁ + (a₂ + a₂)) + b₁),
    P.castHom_trans,
    ← P.castHom_trans (by omega : a₁ + (a₂ + a₂) + b₁ = (a₁ + a₂) + a₂ + b₁)
        (by omega : a₁ + (a₂ + a₂) + a₁ = (a₁ + a₂) + a₂ + a₁)
        rfl (by omega : (a₁ + a₂) + a₂ + a₁ = a₁ + (a₂ + a₂) + a₁),
    hmid, P.castHom_comp_right, P.castHom_trans,
    P.tensor_comp, P.tensor_comp, P.comp_id, P.comp_id, P.id_comp,
    ← P.tensor_assoc_castHom (P.id (a₁ + a₂)) (P.rightMate g) (P.rightMate f),
    P.castHom_trans]

private lemma rightMate_tensor_cap {a₁ b₁ a₂ b₂ : ℕ}
    (f : P.Hom a₁ b₁) (g : P.Hom a₂ b₂) :
    P.comp (P.atPos 0 (P.tensor f g) (b₁ + b₂)
        (by omega : 0 + (a₁ + a₂) + (b₁ + b₂) = a₁ + a₂ + (b₁ + b₂))
        (by omega : 0 + (b₁ + b₂) + (b₁ + b₂) = (b₁ + b₂) + (b₁ + b₂)))
      (P.nestedCap (b₁ + b₂)) =
      P.comp (P.atPos (a₁ + a₂) (P.castHom (Nat.add_comm b₂ b₁) (Nat.add_comm a₂ a₁)
          (P.tensor (P.rightMate g) (P.rightMate f))) 0
          (by omega : (a₁ + a₂) + (b₁ + b₂) + 0 = a₁ + a₂ + (b₁ + b₂))
          (by omega : (a₁ + a₂) + (a₁ + a₂) + 0 = (a₁ + a₂) + (a₁ + a₂)))
        (P.nestedCap (a₁ + a₂)) := by
  rw [P.atPos_castHom, P.nestedCap_add b₁ b₂, P.nestedCap_add a₁ a₂,
    P.rightMate_tensor_split f g, P.comp_assoc,
    ← P.comp_assoc (P.atPos b₁ g (b₂ + b₁) _ _)]
  have hg : P.comp (P.atPos b₁ g (b₂ + b₁) (by omega : b₁ + a₂ + (b₂ + b₁) = b₁ + a₂ + (b₂ + b₁))
        (by omega : b₁ + b₂ + (b₂ + b₁) = (b₁ + b₂) + (b₁ + b₂)))
      (P.atPos b₁ (P.nestedCap b₂) b₁ (by omega) (by omega : b₁ + 0 + b₁ = b₁ + b₁)) =
      P.comp (P.atPos (b₁ + a₂) (P.rightMate g) b₁ (by omega)
          (by omega : b₁ + a₂ + a₂ + b₁ = b₁ + (a₂ + a₂) + b₁))
        (P.atPos b₁ (P.nestedCap a₂) b₁ (by omega) (by omega)) := by
    have hs := congrArg (fun x ↦ P.atPos b₁ x b₁
        (by omega : b₁ + (a₂ + b₂) + b₁ = b₁ + a₂ + (b₂ + b₁))
        (by omega : b₁ + 0 + b₁ = b₁ + b₁)) (P.rightMate_slide_cap_right g).symm
    rw [← P.atPos_comp b₁ (P.atPos 0 g b₂ (by omega) (by omega)) (P.nestedCap b₂) b₁
        (by omega) (by omega : b₁ + (b₂ + b₂) + b₁ = (b₁ + b₂) + (b₁ + b₂)) (by omega),
      ← P.atPos_comp b₁ (P.atPos a₂ (P.rightMate g) 0 (by omega) (by omega)) (P.nestedCap a₂) b₁
        (by omega) (by omega : b₁ + (a₂ + a₂) + b₁ = b₁ + (a₂ + a₂) + b₁) (by omega),
      P.atPos_atPos, P.atPos_atPos,
      P.atPos_congr_lr (by omega : b₁ + 0 = b₁) (by omega : b₂ + b₁ = b₂ + b₁),
      P.atPos_congr_lr (by omega : b₁ + a₂ = b₁ + a₂) (by omega : 0 + b₁ = b₁)] at hs
    exact hs
  rw [hg, ← P.comp_assoc (P.atPos 0 f (a₂ + (b₁ + b₂))
      (by omega : 0 + a₁ + (a₂ + (b₁ + b₂)) = a₁ + a₂ + (b₁ + b₂)) _)]
  have hcomm_fg : P.comp (P.atPos 0 f (a₂ + (b₁ + b₂))
        (by omega : 0 + a₁ + (a₂ + (b₁ + b₂)) = a₁ + a₂ + (b₁ + b₂))
        (by omega : 0 + b₁ + (a₂ + (b₁ + b₂)) = b₁ + a₂ + (b₂ + b₁)))
      (P.atPos (b₁ + a₂) (P.rightMate g) b₁ (by omega)
        (by omega : b₁ + a₂ + a₂ + b₁ = b₁ + (a₂ + a₂) + b₁)) =
      P.comp (P.atPos (a₁ + a₂) (P.rightMate g) b₁ (by omega)
          (by omega : a₁ + a₂ + a₂ + b₁ = a₁ + (a₂ + a₂) + b₁))
        (P.atPos 0 f ((a₂ + a₂) + b₁) (by omega) (by omega)) := by
    have hc := P.atPos_comm 0 f a₂ (P.rightMate g) b₁
      (by omega : 0 + a₁ + (a₂ + b₂ + b₁) = a₁ + a₂ + (b₁ + b₂))
      (by omega : 0 + b₁ + (a₂ + b₂ + b₁) = b₁ + a₂ + (b₂ + b₁))
      (by omega : 0 + a₁ + a₂ + a₂ + b₁ = a₁ + (a₂ + a₂) + b₁)
      (by omega : 0 + b₁ + a₂ + a₂ + b₁ = b₁ + (a₂ + a₂) + b₁)
    rw [P.atPos_congr_lr rfl (by omega : a₂ + b₂ + b₁ = a₂ + (b₁ + b₂)),
      P.atPos_congr_lr (by omega : 0 + b₁ + a₂ = b₁ + a₂) rfl,
      P.atPos_congr_lr (by omega : 0 + a₁ + a₂ = a₁ + a₂) rfl,
      P.atPos_congr_lr rfl (by omega : a₂ + a₂ + b₁ = (a₂ + a₂) + b₁)] at hc
    exact hc
  rw [← P.comp_assoc (P.atPos 0 f _ _ _), hcomm_fg, P.comp_assoc, P.comp_assoc]
  have hcomm_fcap : P.comp (P.atPos 0 f ((a₂ + a₂) + b₁)
        (by omega : 0 + a₁ + ((a₂ + a₂) + b₁) = a₁ + (a₂ + a₂) + b₁)
        (by omega : 0 + b₁ + ((a₂ + a₂) + b₁) = b₁ + (a₂ + a₂) + b₁))
      (P.atPos b₁ (P.nestedCap a₂) b₁ (by omega) (by omega : b₁ + 0 + b₁ = b₁ + b₁)) =
      P.comp (P.atPos a₁ (P.nestedCap a₂) b₁ (by omega) (by omega : a₁ + 0 + b₁ = a₁ + b₁))
        (P.atPos 0 f b₁ (by omega) (by omega)) := by
    have hc := P.atPos_comm 0 f 0 (P.nestedCap a₂) b₁
      (by omega : 0 + a₁ + (0 + (a₂ + a₂) + b₁) = a₁ + (a₂ + a₂) + b₁)
      (by omega : 0 + b₁ + (0 + (a₂ + a₂) + b₁) = b₁ + (a₂ + a₂) + b₁)
      (by omega : 0 + a₁ + 0 + 0 + b₁ = a₁ + b₁)
      (by omega : 0 + b₁ + 0 + 0 + b₁ = b₁ + b₁)
    rw [P.atPos_congr_lr rfl (by omega : 0 + (a₂ + a₂) + b₁ = (a₂ + a₂) + b₁),
      P.atPos_congr_lr (by omega : 0 + b₁ + 0 = b₁) rfl,
      P.atPos_congr_lr (by omega : 0 + a₁ + 0 = a₁) rfl,
      P.atPos_congr_lr rfl (by omega : 0 + 0 + b₁ = b₁)] at hc
    exact hc
  rw [← P.comp_assoc (P.atPos 0 f _ _ _), hcomm_fcap, P.comp_assoc,
    ← P.rightMate_slide_cap_right f]
  have hcomm_cap_rf : P.comp (P.atPos a₁ (P.nestedCap a₂) b₁
        (by omega : a₁ + (a₂ + a₂) + b₁ = a₁ + (a₂ + a₂) + b₁)
        (by omega : a₁ + 0 + b₁ = a₁ + b₁))
      (P.atPos a₁ (P.rightMate f) 0 (by omega) (by omega : a₁ + a₁ + 0 = a₁ + a₁)) =
      P.comp (P.atPos (a₁ + (a₂ + a₂)) (P.rightMate f) 0 (by omega)
          (by omega : a₁ + (a₂ + a₂) + a₁ + 0 = (a₁ + a₂) + (a₁ + a₂)))
        (P.atPos a₁ (P.nestedCap a₂) a₁ (by omega) (by omega)) := by
    have hc := P.atPos_comm a₁ (P.nestedCap a₂) 0 (P.rightMate f) 0
      (by omega : a₁ + (a₂ + a₂) + (0 + b₁ + 0) = a₁ + (a₂ + a₂) + b₁)
      (by omega : a₁ + 0 + (0 + b₁ + 0) = a₁ + b₁)
      (by omega : a₁ + (a₂ + a₂) + 0 + a₁ + 0 = (a₁ + a₂) + (a₁ + a₂))
      (by omega : a₁ + 0 + 0 + a₁ + 0 = a₁ + a₁)
    rw [P.atPos_congr_lr rfl (by omega : 0 + b₁ + 0 = b₁),
      P.atPos_congr_lr (by omega : a₁ + 0 + 0 = a₁) rfl,
      P.atPos_congr_lr (by omega : a₁ + (a₂ + a₂) + 0 = a₁ + (a₂ + a₂)) rfl,
      P.atPos_congr_lr rfl (by omega : 0 + a₁ + 0 = a₁)] at hc
    exact hc
  rw [← P.comp_assoc (P.atPos a₁ (P.nestedCap a₂) b₁ _ _), hcomm_cap_rf,
    P.comp_assoc (P.atPos (a₁ + (a₂ + a₂)) (P.rightMate f) 0 _ _),
    ← P.comp_assoc (P.atPos (a₁ + a₂) (P.rightMate g) b₁ _ _),
    P.rightMate_tensor_join f g]

/-- Right mate of a horizontal tensor product reverses the factor order. -/
lemma rightMate_tensor {a₁ b₁ a₂ b₂ : ℕ} (f : P.Hom a₁ b₁) (g : P.Hom a₂ b₂) :
    P.rightMate (P.tensor f g) =
      P.castHom (Nat.add_comm b₂ b₁) (Nat.add_comm a₂ a₁)
        (P.tensor (P.rightMate g) (P.rightMate f)) := by
  have hcap := P.rightMate_tensor_cap f g
  rw [← P.rightMate_slide_cap_right (P.tensor f g)] at hcap
  -- Cancel `nestedCap (a₁ + a₂)` on the right using `nested_zig_left`
  have h1 := congrArg (fun x ↦ P.comp (P.atPos 0 (P.nestedCup (a₁ + a₂)) (b₁ + b₂)
      (by omega : 0 + 0 + (b₁ + b₂) = b₁ + b₂)
      (by omega : 0 + ((a₁ + a₂) + (a₁ + a₂)) + (b₁ + b₂) = (a₁ + a₂) + ((a₁ + a₂) + (b₁ + b₂))))
    (P.atPos (a₁ + a₂) x 0 (by omega) (by omega : (a₁ + a₂) + 0 + 0 = a₁ + a₂))) hcap
  rw [← P.atPos_comp (a₁ + a₂) _ (P.nestedCap (a₁ + a₂)) 0 (by omega)
      (by omega : (a₁ + a₂) + ((a₁ + a₂) + (a₁ + a₂)) + 0 = (a₁ + a₂) + ((a₁ + a₂) + (a₁ + a₂)))
      (by omega),
    ← P.atPos_comp (a₁ + a₂) _ (P.nestedCap (a₁ + a₂)) 0 (by omega)
      (by omega : (a₁ + a₂) + ((a₁ + a₂) + (a₁ + a₂)) + 0 = (a₁ + a₂) + ((a₁ + a₂) + (a₁ + a₂)))
      (by omega),
    P.atPos_atPos, P.atPos_atPos] at h1
  have hpull : ∀ (h : P.Hom (b₁ + b₂) (a₁ + a₂)),
      P.comp (P.atPos 0 (P.nestedCup (a₁ + a₂)) (b₁ + b₂)
          (by omega : 0 + 0 + (b₁ + b₂) = b₁ + b₂)
          (by omega : 0 + ((a₁ + a₂) + (a₁ + a₂)) + (b₁ + b₂) =
            (a₁ + a₂) + ((a₁ + a₂) + (b₁ + b₂))))
        (P.comp (P.atPos ((a₁ + a₂) + (a₁ + a₂)) h (0 + 0)
            (by omega) (by omega : (a₁ + a₂) + (a₁ + a₂) + (a₁ + a₂) + (0 + 0) =
              (a₁ + a₂) + ((a₁ + a₂) + (a₁ + a₂))))
          (P.atPos (a₁ + a₂) (P.nestedCap (a₁ + a₂)) 0 (by omega)
            (by omega : (a₁ + a₂) + 0 + 0 = a₁ + a₂))) = h := by
    intro h
    rw [← P.comp_assoc]
    have hc := P.atPos_comm 0 (P.nestedCup (a₁ + a₂)) 0 h 0
      (by omega : 0 + 0 + (0 + (b₁ + b₂) + 0) = b₁ + b₂)
      (by omega : 0 + ((a₁ + a₂) + (a₁ + a₂)) + (0 + (b₁ + b₂) + 0) =
        (a₁ + a₂) + ((a₁ + a₂) + (b₁ + b₂)))
      (by omega : 0 + 0 + 0 + (a₁ + a₂) + 0 = a₁ + a₂)
      (by omega : 0 + ((a₁ + a₂) + (a₁ + a₂)) + 0 + (a₁ + a₂) + 0 =
        (a₁ + a₂) + ((a₁ + a₂) + (a₁ + a₂)))
    rw [P.atPos_congr_lr rfl (by omega : 0 + (b₁ + b₂) + 0 = b₁ + b₂),
      P.atPos_congr_lr (by omega : 0 + ((a₁ + a₂) + (a₁ + a₂)) + 0 = (a₁ + a₂) + (a₁ + a₂))
        (by omega : 0 = 0 + 0),
      P.atPos_congr_lr (by omega : 0 + 0 + 0 = 0) rfl,
      P.atPos_congr_lr rfl (by omega : 0 + (a₁ + a₂) + 0 = a₁ + a₂)] at hc
    rw [hc, P.comp_assoc, P.nested_zig_left (a₁ + a₂), P.comp_id, P.atPos_zero_zero]
  simpa only [hpull] using h1

/-- Right mate of `atPos l f r` swaps `l` and `r`. -/
lemma rightMate_atPos (l : ℕ) {a b : ℕ} (f : P.Hom a b) (r : ℕ)
    {m₁ m₂ : ℕ} (h₁ : l + a + r = m₁) (h₂ : l + b + r = m₂) :
    P.rightMate (P.atPos l f r h₁ h₂) =
      P.atPos r (P.rightMate f) l (by omega) (by omega) := by
  rw [P.atPos_def, P.rightMate_castHom, P.rightMate_tensor, P.rightMate_tensor,
    P.rightMate_id, P.rightMate_id, P.castHom_tensor_right, P.castHom_trans,
    ← P.tensor_assoc_castHom, P.castHom_trans, P.castHom_trans, P.atPos_def]

/-- Right partial trace of `S' ∘ S` for `S : 0 → k + k` equals `(bendRight k k S)²`
(used in Theorem 3.1(1), `StimesS`). -/
lemma rightPartialTrace_comp_rightMate (k : ℕ) (S : P.Hom 0 (k + k)) :
    P.rightPartialTrace k k k (P.comp (P.rightMate S) S) =
      P.comp (P.bendRight k k S) (P.bendRight k k S) := by
  rw [P.rightPartialTrace_def,
    ← P.atPos_comp 0 (P.rightMate S) S k (by omega) (by omega : 0 + 0 + k = k) (by omega),
    ← P.comp_assoc (P.atPos k (P.nestedCup k) 0 _ _),
    ← P.comp_assoc (P.atPos k (P.nestedCup k) 0 _ _),
    P.comp_assoc (P.comp (P.atPos k (P.nestedCup k) 0 _ _) (P.atPos 0 (P.rightMate S) k _ _))]
  have hleft : P.comp (P.atPos k (P.nestedCup k) 0 (by omega)
        (by omega : k + (k + k) + 0 = k + k + k))
      (P.atPos 0 (P.rightMate S) k (by omega) (by omega)) = P.bendRight k k S := by
    apply P.unbendRight_injective k k
    rw [P.unbendRight_bendRight, P.unbendRight_def,
      ← P.atPos_comp 0 _ (P.atPos 0 (P.rightMate S) k _ _) k
        (by omega) (by omega : 0 + (k + k + k) + k = (k + k) + (k + k)) (by omega),
      P.atPos_atPos, P.atPos_atPos, ← P.comp_assoc,
      P.atPos_congr_lr (by omega : 0 + k = k) (by omega : 0 + k = k),
      ← P.nestedCup_add k k,
      P.atPos_congr_lr (by omega : 0 + 0 = 0) (by omega : k + k = k + k)]
    have hslide := congrArg (P.castHom rfl (Nat.zero_add (k + k))) (P.rightMate_slide_cup_left S)
    rw [P.nestedCup_zero, P.id_comp, P.atPos_zero_zero_cast, P.castHom_trans, P.castHom_rfl,
      ← P.castHom_comp_right, P.castHom_atPos] at hslide
    exact hslide
  rw [hleft, ← P.bendRight_def]

/-- Middle `S`-box contraction used in Theorem 3.1(3) (`JWzero`): for any `S : 0 → m + 1`,
`(S ⊗ id 1) ∘ e_m ∘ (S' ⊗ id 1) = rightPartialTrace 1 1 m (S' ∘ S)`. -/
lemma middle_S_contract (m : ℕ) (S : P.Hom 0 (m + 1)) :
    P.comp (P.atPos 0 S 1 (by omega) (by omega : 0 + (m + 1) + 1 = m + 2))
      (P.comp (P.eAt (m + 2) m (by omega))
        (P.atPos 0 (P.rightMate S) 1 (by omega) (by omega))) =
    P.rightPartialTrace 1 1 m
      (P.castHom (by omega : m + 1 = 1 + m) (by omega : m + 1 = 1 + m)
        (P.comp (P.rightMate S) S)) := by
  rw [P.eAt_eq_comp_cap_cup_add m m (by omega),
    P.atPos_congr_lr rfl (by omega : m + 2 - m - 2 = 0),
    P.atPos_congr_lr rfl (by omega : m + 2 - m - 2 = 0),
    P.comp_assoc (P.atPos m P.cap 0 _ _),
    ← P.comp_assoc (P.atPos 0 S 1 _ _)]
  rw [P.rightPartialTrace_def, P.atPos_castHom,
    ← P.atPos_comp 0 (P.rightMate S) S m (by omega) (by omega : 0 + 0 + m = m) (by omega),
    ← P.comp_assoc (P.atPos 1 (P.nestedCup m) 0 _ _),
    ← P.comp_assoc (P.atPos 1 (P.nestedCup m) 0 _ _),
    P.comp_assoc (P.comp (P.atPos 1 (P.nestedCup m) 0 _ _) (P.atPos 0 (P.rightMate S) m _ _))]
  set F₁ : P.Hom 1 m :=
    P.comp (P.atPos 1 (P.nestedCup m) 0 (by omega) (by omega : 1 + (m + m) + 0 = 1 + m + m))
      (P.atPos 0 (P.rightMate S) m (by omega) (by omega))
  set F₂ : P.Hom m 1 :=
    P.comp (P.atPos 0 S m (by omega) (by omega : 0 + (m + 1) + m = 1 + (m + m)))
      (P.atPos 1 (P.nestedCap m) 0 (by omega) (by omega))
  have hF₁ : F₁ = P.bendRight m 1 S := by
    apply P.unbendRight_injective m 1
    rw [P.unbendRight_bendRight, P.unbendRight_def]
    dsimp only [F₁]
    rw [← P.atPos_comp 0 _ _ 1 (by omega)
        (by omega : 0 + (1 + m + m) + 1 = (m + 1) + (m + 1)) (by omega),
      P.atPos_atPos, P.atPos_atPos, ← P.comp_assoc]
    have hcup : P.comp (P.nestedCup 1)
        (P.atPos (0 + 1) (P.nestedCup m) (0 + 1) (by omega)
          (by omega : 0 + 1 + (m + m) + (0 + 1) = (1 + m) + (1 + m))) =
        P.nestedCup (1 + m) := by
      rw [P.nestedCup_add 1 m]
    have hcup' : P.comp (P.nestedCup 1)
        (P.atPos (0 + 1) (P.nestedCup m) (0 + 1) (by omega)
          (by omega : 0 + 1 + (m + m) + (0 + 1) = (m + 1) + (m + 1))) =
        P.castHom rfl (by omega : (1 + m) + (1 + m) = (m + 1) + (m + 1)) (P.nestedCup (1 + m)) := by
      rw [← hcup, ← P.castHom_comp_right, P.castHom_atPos]
    rw [hcup', P.castHom_comp_mid (by omega : (1 + m) + (1 + m) = (m + 1) + (m + 1)),
      P.castHom_atPos,
      P.atPos_congr_lr (by omega : 0 + 0 = 0) (by omega : m + 1 = 1 + m)]
    have hslide := congrArg (P.castHom rfl (by omega : 0 + (1 + m) = m + 1))
      (P.rightMate_slide_cup_left (P.castHom rfl (by omega : m + 1 = 1 + m) S))
    rw [P.rightMate_castHom, P.atPos_castHom, P.nestedCup_zero, P.id_comp,
      P.atPos_zero_zero_cast, P.castHom_trans, P.castHom_trans, P.castHom_rfl,
      ← P.castHom_comp_right, P.castHom_atPos] at hslide
    exact hslide
  have hF₂ : P.comp (P.atPos m P.cup 0 (by omega) (by omega : m + 2 + 0 = (m + 1) + 1))
      (P.atPos 0 (P.rightMate S) 1 (by omega) (by omega)) = F₂ := by
    have hmate : P.rightMate S =
        P.comp (P.atPos 0 F₂ 1 (by omega) (by omega : 0 + 1 + 1 = 2)) P.cap := by
      dsimp only [F₂]
      rw [← P.atPos_comp 0 _ _ 1 (by omega)
          (by omega : 0 + (1 + (m + m)) + 1 = 1 + (m + m) + 1) (by omega),
        P.atPos_atPos, P.atPos_atPos, P.comp_assoc]
      have hcap : P.comp (P.atPos (0 + 1) (P.nestedCap m) (0 + 1) (by omega)
            (by omega : 0 + 1 + 0 + (0 + 1) = 1 + 1))
          (P.nestedCap 1) = P.nestedCap (1 + m) := by
        rw [P.nestedCap_add 1 m]
      have hcap' : P.comp (P.atPos (0 + 1) (P.nestedCap m) (0 + 1)
            (by omega : 0 + 1 + (m + m) + (0 + 1) = 1 + (m + m) + 1)
            (by omega : 0 + 1 + 0 + (0 + 1) = 1 + 1))
          (P.nestedCap 1) =
          P.castHom (by omega : (1 + m) + (1 + m) = 1 + (m + m) + 1) rfl (P.nestedCap (1 + m)) := by
        rw [← hcap, ← P.castHom_comp_left, P.castHom_atPos]
      rw [← P.nestedCap_one, hcap',
        ← P.castHom_comp_mid (by omega : 1 + (m + m) + 1 = (1 + m) + (1 + m)),
        P.castHom_atPos,
        P.atPos_congr_lr (by omega : 0 + 0 = 0) (by omega : m + 1 = 1 + m)]
      have hslide := congrArg (P.castHom (by omega : 0 + (1 + m) = m + 1) rfl)
        (P.rightMate_slide_cap_right (P.castHom rfl (by omega : m + 1 = 1 + m) S))
      rw [P.rightMate_castHom, P.atPos_castHom, P.atPos_castHom, P.atPos_zero_zero_cast,
        P.nestedCap_zero, P.comp_id, P.castHom_trans, P.castHom_rfl, ← P.castHom_comp_left,
        P.castHom_atPos] at hslide
      exact hslide
    rw [hmate, ← P.atPos_comp 0 _ P.cap 1 (by omega) (by omega : 0 + 2 + 1 = 3) (by omega),
      P.atPos_atPos, ← P.comp_assoc]
    have hc := P.atPos_comm 0 F₂ 0 P.cup 0
      (by omega : 0 + m + (0 + 0 + 0) = m)
      (by omega : 0 + 1 + (0 + 0 + 0) = 1)
      (by omega : 0 + m + 0 + 2 + 0 = m + 2)
      (by omega : 0 + 1 + 0 + 2 + 0 = 3)
    rw [P.atPos_congr_lr rfl (by omega : 0 + 0 + 0 = 0),
      P.atPos_congr_lr (by omega : 0 + 1 + 0 = 1) rfl,
      P.atPos_congr_lr (by omega : 0 + m + 0 = m) rfl,
      P.atPos_congr_lr rfl (by omega : 0 + 2 + 0 = 2)] at hc
    rw [P.atPos_congr_lr (by omega : 0 + 0 = 0) (by omega : 1 + 1 = 2),
      hc.symm, P.comp_assoc, P.atPos_zig_right 0 0 1 rfl, P.comp_id, P.atPos_zero_zero]
  -- goal as (`S`, then cap at `m`) followed by (cup at `m`, then `rightMate S`)
  change P.comp (P.comp (P.atPos 0 S 1 _ _) (P.atPos m P.cap 0 _ _))
      (P.comp (P.atPos m P.cup 0 _ _) (P.atPos 0 (P.rightMate S) 1 _ _)) = P.comp F₁ F₂
  rw [hF₁, hF₂, P.bendRight_def, P.nestedCap_one]

/-- Rotating a `(0, k + 1)`-box shifts its capping index by 1:
`rot (capAt (k + 1) (j + 1) _ f) = capAt (k + 1) j _ (rot f)`. -/
lemma rot_capAt_succ {k j : ℕ} (hj : j + 3 ≤ k + 1) (f : P.Hom 0 (k + 1)) :
    P.rot (P.castHom rfl (by omega : k + 1 - 2 = (k - 2) + 1)
        (P.capAt (k + 1) (j + 1) (by omega) f)) =
      P.castHom rfl (by omega : k + 1 - 2 = (k - 2) + 1)
        (P.capAt (k + 1) j (by omega) (P.rot f)) := by
  rw [P.rot_def, P.rot_def, P.capAt_def, P.capAt_def, P.atPos_castHom,
    ← P.castHom_comp_right,
    ← P.atPos_comp 1 f (P.atPos (j + 1) P.cap (k + 1 - (j + 1) - 2) (by omega)
        (by omega : j + 1 + 0 + (k + 1 - (j + 1) - 2) = k + 1 - 2)) 1
      (by omega) (by omega : 1 + (k + 1) + 1 = k + 3) (by omega),
    P.atPos_atPos, P.comp_assoc (P.atPos 1 f 1 _ _), P.comp_assoc P.cup,
    P.comp_assoc (P.atPos 1 f 1 _ _)]
  congr 1; congr 1
  rw [P.castHom_atPos]
  have hc := P.atPos_comm 0 P.cap j P.cap (k + 1 - j - 2)
    (by omega : 0 + 2 + (j + 2 + (k + 1 - j - 2)) = k + 3)
    (by omega : 0 + 0 + (j + 2 + (k + 1 - j - 2)) = k + 1)
    (by omega : 0 + 2 + j + 0 + (k + 1 - j - 2) = k - 2 + 1 + 2)
    (by omega : 0 + 0 + j + 0 + (k + 1 - j - 2) = k - 2 + 1)
  rw [P.atPos_congr_lr rfl (by omega : j + 2 + (k + 1 - j - 2) = k + 1),
    P.atPos_congr_lr (by omega : 0 + 0 + j = j) rfl,
    P.atPos_congr_lr (by omega : 0 + 2 + j = 1 + (j + 1))
      (by omega : k + 1 - j - 2 = k + 1 - (j + 1) - 2 + 1),
    P.atPos_congr_lr rfl (by omega : j + 0 + (k + 1 - j - 2) = k - 2 + 1)] at hc
  exact hc.symm

/-- `comp f (atPos k (jwPA n m) _)` fixes `f : 0 → M` whenever all `m - 1` cappings of `f`
within `[k, k + m)` vanish (general form of Theorem 3.1(4), `enoughcappings`). -/
lemma comp_atPos_jwPA_of_capAt_eq_zero (n : ℕ) :
    ∀ {M k m : ℕ} (hkm : k + m ≤ M) (f : P.Hom 0 M),
      (∀ (j : ℕ) (hj : j + 2 ≤ m), P.capAt M (k + j) (by omega) f = 0) →
      P.comp f (P.atPos k (P.jwPA n m) (M - k - m) (by omega) (by omega)) = f
  | _, _, 0, _, f, _ => by
    rw [P.jwPA_zero, P.atPos_id, P.comp_id]
  | _, _, 1, _, f, _ => by
    rw [P.jwPA_one, P.atPos_id, P.comp_id]
  | M, k, m + 2, hkm, f, hcap => by
    rw [P.jwPA_succ_succ, P.atPos_sub, P.atPos_smul, P.comp_sub_right, P.comp_smul_right,
      P.atPos_atPos,
      P.atPos_congr_lr (by omega : k + 0 = k) (by omega : 1 + (M - k - (m + 2)) = M - k - (m + 1))]
    have hih : P.comp f (P.atPos k (P.jwPA n (m + 1)) (M - k - (m + 1)) (by omega) (by omega)) =
        f :=
      comp_atPos_jwPA_of_capAt_eq_zero n (by omega) f fun j hj ↦ hcap j (by omega)
    rw [hih,
      ← P.atPos_comp k _ _ (M - k - (m + 2)) (by omega)
        (by omega : k + (m + 2) + (M - k - (m + 2)) = M) (by omega),
      ← P.atPos_comp k _ _ (M - k - (m + 2)) (by omega)
        (by omega : k + (m + 2) + (M - k - (m + 2)) = M) (by omega),
      P.atPos_atPos,
      P.atPos_congr_lr (by omega : k + 0 = k) (by omega : 1 + (M - k - (m + 2)) = M - k - (m + 1)),
      ← P.comp_assoc, hih, ← P.comp_assoc, P.eAt_eq_comp_cap_cup_add m m (by omega),
      ← P.atPos_comp k _ _ (M - k - (m + 2)) (by omega)
        (by omega : k + m + (M - k - (m + 2)) = M - 2) (by omega),
      P.atPos_atPos, ← P.comp_assoc,
      P.atPos_congr_lr (by omega : k + m = k + m)
        (by omega : m + 2 - m - 2 + (M - k - (m + 2)) = M - (k + m) - 2)]
    have hzero : P.comp f (P.atPos (k + m) P.cap (M - (k + m) - 2) (by omega)
        (by omega : k + m + 0 + (M - (k + m) - 2) = M - 2)) = 0 := by
      have hc := hcap m (by omega)
      rwa [P.capAt_def] at hc
    rw [hzero, P.comp_zero_left, P.comp_zero_left, smul_zero, sub_zero]

/-! ### Conjugate-Linear Opposite Planar Algebra `P.conjOp` -/

/-- Wrapper type for the conjugate-linear vertical opposite of `P`:
`ConjOpHom P a b` wraps `P.Hom b a` with conjugate-linear scalar multiplication. -/
structure ConjOpHom (P : UnshadedPlanarAlgebra) (a b : ℕ) where
  /-- The underlying morphism in `P.Hom b a`. -/
  val : P.Hom b a

namespace ConjOpHom

variable {P : UnshadedPlanarAlgebra}

instance (a b : ℕ) : AddCommGroup (ConjOpHom P a b) where
  zero := ⟨0⟩
  add x y := ⟨x.val + y.val⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  nsmul n x := ⟨n • x.val⟩
  zsmul z x := ⟨z • x.val⟩
  add_assoc x y z := congrArg ConjOpHom.mk (add_assoc x.val y.val z.val)
  zero_add x := congrArg ConjOpHom.mk (zero_add x.val)
  add_zero x := congrArg ConjOpHom.mk (add_zero x.val)
  neg_add_cancel x := congrArg ConjOpHom.mk (neg_add_cancel x.val)
  add_comm x y := congrArg ConjOpHom.mk (add_comm x.val y.val)
  sub_eq_add_neg x y := congrArg ConjOpHom.mk (sub_eq_add_neg x.val y.val)
  nsmul_zero x := congrArg ConjOpHom.mk (zero_nsmul x.val)
  nsmul_succ n x := congrArg ConjOpHom.mk (succ_nsmul x.val n)
  zsmul_zero' x := congrArg ConjOpHom.mk (zero_zsmul x.val)
  zsmul_succ' n x := congrArg ConjOpHom.mk (SubNegMonoid.zsmul_succ' n x.val)
  zsmul_neg' n x := congrArg ConjOpHom.mk (SubNegMonoid.zsmul_neg' n x.val)

instance (a b : ℕ) : Module ℂ (ConjOpHom P a b) where
  smul c x := ⟨star c • x.val⟩
  one_smul x := congrArg ConjOpHom.mk (by simp)
  mul_smul c d x := congrArg ConjOpHom.mk (by
    -- `•` on `ConjOpHom` acts on `.val` through `star`
    change star (c * d) • x.val = star c • star d • x.val
    rw [star_mul', mul_smul])
  smul_zero c := congrArg ConjOpHom.mk (smul_zero _)
  smul_add c x y := congrArg ConjOpHom.mk (smul_add _ _ _)
  add_smul c d x := congrArg ConjOpHom.mk (by
    -- `•` on `ConjOpHom` acts on `.val` through `star`
    change star (c + d) • x.val = star c • x.val + star d • x.val
    rw [star_add, add_smul])
  zero_smul x := congrArg ConjOpHom.mk (by simp)

lemma ext {a b : ℕ} {x y : ConjOpHom P a b} (h : x.val = y.val) : x = y := by
  cases x; cases y; exact congrArg ConjOpHom.mk h

lemma eq_mp_val {a b a' b' : ℕ} (ha : a = a') (hb : b = b') (x : ConjOpHom P a b) :
    (Eq.mp (congrArg₂ (ConjOpHom P) ha hb) x).val = P.castHom hb ha x.val := by
  subst ha; subst hb; exact (P.castHom_rfl _).symm

end ConjOpHom

/-- The conjugate-linear vertical opposite `P.conjOp` of an unshaded planar algebra `P`.
Exposed so `P.conjOp.Hom a b` reduces definitionally to `ConjOpHom P a b`. -/
@[expose] def conjOp : UnshadedPlanarAlgebra where
  Hom := ConjOpHom P
  addCommGroup := inferInstance
  module := inferInstance
  id a := ⟨P.id a⟩
  comp f g := ⟨P.comp g.val f.val⟩
  tensor f g := ⟨P.tensor f.val g.val⟩
  cup := ⟨P.cap⟩
  cap := ⟨P.cup⟩
  comp_zero_left g := ConjOpHom.ext (P.comp_zero_right g.val)
  comp_zero_right f := ConjOpHom.ext (P.comp_zero_left f.val)
  comp_add_left f₁ f₂ g := ConjOpHom.ext (P.comp_add_right g.val f₁.val f₂.val)
  comp_add_right f g₁ g₂ := ConjOpHom.ext (P.comp_add_left g₁.val g₂.val f.val)
  comp_smul_left r f g := ConjOpHom.ext (P.comp_smul_right (star r) g.val f.val)
  comp_smul_right r f g := ConjOpHom.ext (P.comp_smul_left (star r) g.val f.val)
  tensor_zero_left g := ConjOpHom.ext (P.tensor_zero_left g.val)
  tensor_zero_right f := ConjOpHom.ext (P.tensor_zero_right f.val)
  tensor_add_left f₁ f₂ g := ConjOpHom.ext (P.tensor_add_left f₁.val f₂.val g.val)
  tensor_add_right f g₁ g₂ := ConjOpHom.ext (P.tensor_add_right f.val g₁.val g₂.val)
  tensor_smul_left r f g := ConjOpHom.ext (P.tensor_smul_left (star r) f.val g.val)
  tensor_smul_right r f g := ConjOpHom.ext (P.tensor_smul_right (star r) f.val g.val)
  id_comp f := ConjOpHom.ext (P.comp_id f.val)
  comp_id f := ConjOpHom.ext (P.id_comp f.val)
  comp_assoc f g h := ConjOpHom.ext (P.comp_assoc h.val g.val f.val).symm
  tensor_id a b := ConjOpHom.ext (P.tensor_id a b)
  tensor_comp f₁ g₁ f₂ g₂ := ConjOpHom.ext (P.tensor_comp g₁.val f₁.val g₂.val f₂.val)
  tensor_assoc f g h := ConjOpHom.ext (by
    rw [ConjOpHom.eq_mp_val (Nat.add_assoc _ _ _) (Nat.add_assoc _ _ _)]
    exact P.tensor_assoc_castHom f.val g.val h.val)
  tensor_id_left f := ConjOpHom.ext (by
    rw [ConjOpHom.eq_mp_val (Nat.zero_add _) (Nat.zero_add _)]
    exact P.tensor_id_left_castHom f.val)
  tensor_id_right f := ConjOpHom.ext (P.tensor_id_right f.val)
  zig_left := ConjOpHom.ext (by
    dsimp only
    rw [ConjOpHom.eq_mp_val (by omega : 1 + 2 = 2 + 1) rfl,
      ConjOpHom.eq_mp_val (Nat.zero_add 1) rfl]
    have h := P.zig_right_castHom
    rw [← P.castHom_trans (by omega : 2 + 1 = 1 + 2) rfl rfl (Nat.zero_add 1),
      ← P.castHom_comp_mid (by omega : 1 + 2 = 2 + 1)] at h
    exact h)
  zig_right := ConjOpHom.ext (by
    dsimp only
    rw [ConjOpHom.eq_mp_val (by omega : 2 + 1 = 1 + 2) (Nat.zero_add 1)]
    have h := P.zig_left_castHom
    rw [← P.castHom_comp_mid (by omega : 1 + 2 = 2 + 1), P.castHom_trans] at h
    exact h)
  pivotal {a b} f := ConjOpHom.ext (by
    dsimp only
    have hcup : ∀ k : ℕ, (Nat.rec (⟨P.id 0⟩ : ConjOpHom P 0 0) (fun k ih ↦
        Eq.mp (congrArg₂ (ConjOpHom P) rfl (by omega : k + (2 + k) = k + 1 + (k + 1)))
          ⟨P.comp (Eq.mp (congrArg₂ (ConjOpHom P) (by omega : k + (0 + k) = k + k) rfl)
            ⟨P.tensor (P.id k) (P.tensor P.cap (P.id k))⟩).val ih.val⟩) k :
        ConjOpHom P 0 (k + k)).val = P.nestedCap k := by
      intro k; induction k with
      | zero => exact P.nestedCap_zero.symm
      | succ k ih =>
        dsimp only
        rw [ConjOpHom.eq_mp_val rfl (by omega : k + (2 + k) = k + 1 + (k + 1)),
          ConjOpHom.eq_mp_val (by omega : k + (0 + k) = k + k) rfl, ih, P.nestedCap_succ k,
          P.atPos_def, ← P.castHom_comp_left, P.castHom_trans, ← P.tensor_assoc_castHom,
          P.castHom_trans]
    have hcap : ∀ k : ℕ, (Nat.rec (⟨P.id 0⟩ : ConjOpHom P 0 0) (fun k ih ↦
        ⟨P.comp (Eq.mp (congrArg₂ (ConjOpHom P) (by omega : k + k = k + (0 + k)) rfl) ih).val
          (Eq.mp (congrArg₂ (ConjOpHom P) (by omega : k + (2 + k) = k + 1 + (k + 1)) rfl)
            ⟨P.tensor (P.id k) (P.tensor P.cup (P.id k))⟩).val⟩) k :
        ConjOpHom P (k + k) 0).val = P.nestedCup k := by
      intro k; induction k with
      | zero => exact P.nestedCup_zero.symm
      | succ k ih =>
        dsimp only
        rw [ConjOpHom.eq_mp_val (by omega : k + k = k + (0 + k)) rfl,
          ConjOpHom.eq_mp_val (by omega : k + (2 + k) = k + 1 + (k + 1)) rfl, ih,
          P.nestedCup_succ k, P.atPos_def,
          P.castHom_comp_mid (by omega : k + k = k + (0 + k)), P.castHom_trans,
          ← P.tensor_assoc_castHom, P.castHom_trans]
    rw [hcup a, hcap b,
      ConjOpHom.eq_mp_val rfl (Nat.zero_add a),
      ConjOpHom.eq_mp_val (by omega : b + a + a = b + (a + a)) rfl,
      ConjOpHom.eq_mp_val (by omega : a + (a + b) = a + a + b) rfl,
      ConjOpHom.eq_mp_val (Nat.zero_add b) rfl, P.comp_assoc, P.comp_assoc]
    have hlhs : P.comp (P.castHom (Nat.zero_add a) rfl (P.tensor (P.nestedCup b) (P.id a)))
        (P.comp (P.castHom rfl (by omega : b + a + a = b + (a + a))
            (P.tensor (P.tensor (P.id b) f.val) (P.id a)))
          (P.tensor (P.id b) (P.nestedCap a))) = P.leftMate f.val := by
      rw [P.leftMate_def, P.atPos_zero_left, P.atPos_def, P.atPos_def]
      simp only [P.tensor_id_right]
      rw [P.castHom_comp_left, P.castHom_comp_left, P.castHom_comp_right, P.castHom_comp_right,
        P.castHom_trans]
    have hrhs : P.comp (P.tensor (P.id a) (P.nestedCup b))
        (P.comp (P.castHom rfl (by omega : a + (a + b) = a + a + b)
            (P.tensor (P.id a) (P.tensor f.val (P.id b))))
          (P.castHom rfl (Nat.zero_add b) (P.tensor (P.nestedCap a) (P.id b)))) =
        P.rightMate f.val := by
      rw [P.rightMate_def, P.atPos_def, P.atPos_def, P.atPos_zero_left]
      simp only [P.tensor_id_right]
      rw [← P.tensor_assoc_castHom (P.id a) f.val (P.id b), P.castHom_trans,
        P.castHom_comp_right, P.castHom_comp_right,
        ← P.castHom_trans (by omega : a + b + b = a + (b + b)) rfl rfl
          (by omega : a + a + b = a + a + b),
        P.castHom_comp_mid (by omega : a + (b + b) = a + b + b), P.castHom_trans,
        P.castHom_rfl, P.castHom_comp_right, P.castHom_trans,
        ← P.castHom_trans (by omega : a + b + b = a + (b + b)) rfl rfl (Nat.zero_add b),
        P.castHom_comp_right, ← P.castHom_comp_left]
    rw [hlhs, hrhs, P.rightMate_eq_leftMate])

lemma conjOp_castHom {a b a' b' : ℕ} (ha : a = a') (hb : b = b') (x : P.conjOp.Hom a b) :
    (P.conjOp.castHom ha hb x).val = P.castHom hb ha x.val := by
  subst ha; subst hb; rw [P.conjOp.castHom_rfl, P.castHom_rfl]

lemma conjOp_atPos (l : ℕ) {a b : ℕ} (x : P.conjOp.Hom a b) (r : ℕ)
    {m₁ m₂ : ℕ} (h₁ : l + a + r = m₁) (h₂ : l + b + r = m₂) :
    (P.conjOp.atPos l x r h₁ h₂).val = P.atPos l x.val r h₂ h₁ := by
  rw [P.conjOp.atPos_def, conjOp_castHom, P.atPos_def]; rfl

lemma conjOp_nestedCup : ∀ k : ℕ, (P.conjOp.nestedCup k).val = P.nestedCap k
  | 0 => by rw [P.conjOp.nestedCup_zero, P.nestedCap_zero]; rfl
  | k + 1 => by
    rw [P.conjOp.nestedCup_succ, P.nestedCap_succ]
    -- unfold star involution
    change P.comp (P.conjOp.atPos k P.conjOp.cup k _ _).val (P.conjOp.nestedCup k).val = _
    rw [conjOp_atPos, conjOp_nestedCup k]; rfl

lemma conjOp_nestedCap : ∀ k : ℕ, (P.conjOp.nestedCap k).val = P.nestedCup k
  | 0 => by rw [P.conjOp.nestedCap_zero, P.nestedCup_zero]; rfl
  | k + 1 => by
    rw [P.conjOp.nestedCap_succ, P.nestedCup_succ]
    -- unfold star involution
    change P.comp (P.conjOp.nestedCap k).val (P.conjOp.atPos k P.conjOp.cap k _ _).val = _
    rw [conjOp_atPos, conjOp_nestedCap k]; rfl

lemma conjOp_rightMate {a b : ℕ} (x : P.conjOp.Hom a b) :
    (P.conjOp.rightMate x).val = P.rightMate x.val := by
  rw [P.conjOp.rightMate_def]
  -- unfold star involution
  change P.comp (P.comp (P.conjOp.atPos 0 (P.conjOp.nestedCap b) a _ _).val
      (P.conjOp.atPos b x a _ _).val)
    (P.conjOp.atPos b (P.conjOp.nestedCup a) 0 _ _).val = _
  rw [conjOp_atPos, conjOp_atPos, conjOp_atPos, conjOp_nestedCup, conjOp_nestedCap, P.comp_assoc]
  let y : P.Hom b a := x.val
  -- the goal in `P` with `y := x.val`: nested cup, `y`, nested cap
  change P.comp (P.atPos 0 (P.nestedCup b) a _ _)
      (P.comp (P.atPos b y a _ _) (P.atPos b (P.nestedCap a) 0 _ _)) = P.rightMate y
  rw [P.rightMate_eq_leftMate, P.leftMate_def]
  congr 1
  rw [← P.castHom_atPos (hm₁ := rfl) (hm₂ := (Nat.add_assoc b a a).symm),
    P.castHom_comp_mid (Nat.add_assoc b a a).symm, P.castHom_atPos]

lemma conjOp_eAt (m i : ℕ) (hi : i + 1 < m) :
    (P.conjOp.eAt m i hi).val = P.eAt m i hi := by
  rw [P.conjOp.eAt_def, P.eAt_def, conjOp_atPos]; rfl

lemma conjOp_jwPA (n : ℕ) : ∀ m : ℕ, (P.conjOp.jwPA n m).val = P.jwPA n m
  | 0 => by rw [P.conjOp.jwPA_zero, P.jwPA_zero]; rfl
  | 1 => by rw [P.conjOp.jwPA_one, P.jwPA_one]; rfl
  | m + 2 => by
    rw [P.conjOp.jwPA_succ_succ, P.jwPA_succ_succ]
    change (P.conjOp.atPos 0 (P.conjOp.jwPA n (m + 1)) 1 _ _).val - -- unfold star involution
      star (qNum n (m + 1) * Ring.inverse (qNum n (m + 2))) •
        P.comp (P.comp (P.conjOp.atPos 0 (P.conjOp.jwPA n (m + 1)) 1 _ _).val
            (P.conjOp.eAt (m + 2) m _).val)
          (P.conjOp.atPos 0 (P.conjOp.jwPA n (m + 1)) 1 _ _).val = _
    have hstar : star (qNum n (m + 1) * Ring.inverse (qNum n (m + 2))) =
        qNum n (m + 1) * Ring.inverse (qNum n (m + 2)) := by
      rw [star_mul', star_qNum, Ring.inverse_eq_inv', star_inv₀, star_qNum]
    rw [conjOp_atPos, conjOp_eAt, conjOp_jwPA n (m + 1), hstar, P.comp_assoc]

end UnshadedPlanarAlgebra

/-! ### Theorem 3.1 (`easyconsequences`, Section 3.1) -/

/-- **Theorem 3.1(1) (`StimesS`)**: In `D2nPA n hn`, composing the rectangular
`(2n - 2, 2n - 2)`-box
form of `S` with itself yields the Jones-Wenzl idempotent `f^{(2n - 2)}`. -/
theorem d2nPA_StimesS (n : ℕ) (hn : 2 ≤ n) :
    (D2nPA n hn).comp (genSSquare n hn) (genSSquare n hn) =
      (D2nPA n hn).jwPA n (2 * n - 2) := by
  set P := D2nPA n hn
  set k := 2 * n - 2
  have hk : 4 * n - 4 = k + k := by omega
  set S_k : P.Hom 0 (k + k) := P.castHom rfl hk (genS n hn)
  have htwo : P.comp (P.rightMate S_k) S_k =
      qNum n (2 * n - 1) • P.jwPA n (k + k) := by
    dsimp only [S_k]
    rw [P.rightMate_castHom, P.castHom_comp_left hk, P.castHom_comp_right hk, P.castHom_trans,
      ← genSDown_def n hn, d2nPA_twoS n hn, P.castHom_smul, P.castHom_jwPA n hk]
  have hpt := P.rightPartialTrace_comp_rightMate k S_k
  rw [htwo, P.rightPartialTrace_smul] at hpt
  have hjw := P.nestedPartialTrace_jwPA hn (d2nPA_delta n hn) k k (by omega) (by omega)
  rw [hjw, smul_smul] at hpt
  have hkk : k + k + 1 = 4 * n - 3 := by omega
  have hk1 : k + 1 = 2 * n - 1 := by omega
  have hcoef : qNum n (2 * n - 1) * (qNum n (k + k + 1) * Ring.inverse (qNum n (k + 1))) = 1 := by
    rw [hkk, hk1, qNum_top_one hn, one_mul,
      Ring.mul_inverse_cancel _ (isUnit_qNum (by omega) (by omega))]
  rw [hcoef, one_smul] at hpt
  rw [genSSquare_def]
  exact hpt.symm

/-- **Theorem 3.1(2) (`otherScaps`)**: Capping any two adjacent strands of `genS n hn` yields `0`.
-/
theorem d2nPA_otherScaps (n : ℕ) (hn : 2 ≤ n) :
    ∀ (j : ℕ) (hj : j + 2 ≤ 4 * n - 4),
      (D2nPA n hn).capAt (4 * n - 4) j hj (genS n hn) = 0
  | 0, _ => d2nPA_capS n hn
  | j + 1, hj => by
    set P := D2nPA n hn
    have hm : 4 * n - 4 = (4 * n - 5) + 1 := by omega
    have hstep := P.rot_capAt_succ (k := 4 * n - 5) (j := j) (by omega)
      (P.castHom rfl hm (genS n hn))
    rw [d2nPA_rotS n hn, P.capAt_smul] at hstep
    have hcast_cap : ∀ (r : ℕ) (hr : r + 2 ≤ 4 * n - 4),
        P.capAt ((4 * n - 5) + 1) r (by omega) (P.castHom rfl hm (genS n hn)) =
          P.castHom rfl (by omega) (P.capAt (4 * n - 4) r hr (genS n hn)) := by
      intro r hr
      rw [P.capAt_def, P.capAt_def, ← P.castHom_comp_right, P.castHom_comp_mid hm,
        P.castHom_atPos, P.castHom_atPos,
        P.atPos_congr_lr rfl (by omega : 4 * n - 4 - r - 2 = (4 * n - 5) + 1 - r - 2)]
    rw [hcast_cap (j + 1) hj, hcast_cap j (by omega),
      d2nPA_otherScaps n hn j (by omega), P.castHom_zero, smul_zero, P.castHom_zero] at hstep
    have hrotinv := congrArg P.rotInv hstep
    rw [P.rotInv_rot, P.rotInv_zero, P.castHom_trans] at hrotinv
    exact (P.castHom_injective rfl (by omega : 4 * n - 4 - 2 = (4 * n - 5 - 2) + 1))
      (hrotinv.trans (P.castHom_zero rfl _).symm)

/-! ### Star Planar Algebra Structure on `D2nPA n hn` -/

private lemma d2nPA_rotInvS (n : ℕ) (hn : 2 ≤ n) :
    (D2nPA n hn).rotInv
        ((D2nPA n hn).castHom rfl (by omega : 4 * n - 4 = 4 * n - 5 + 1) (genS n hn)) =
      (-Complex.I) •
        ((D2nPA n hn).castHom rfl (by omega : 4 * n - 4 = 4 * n - 5 + 1) (genS n hn)) := by
  have h := congrArg (D2nPA n hn).rotInv (d2nPA_rotS n hn)
  rw [(D2nPA n hn).rotInv_rot, (D2nPA n hn).rotInv_smul] at h
  have h2 := congrArg ((-Complex.I) • ·) h
  simpa only [smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul] using h2.symm

/-- Adjoint involution `D2nPA n hn → (D2nPA n hn).conjOp` sending `genS ↦ genSDown`. -/
def d2nAdjHom (n : ℕ) (hn : 2 ≤ n) :
    PAHom (D2nPA n hn) (D2nPA n hn).conjOp :=
  D2nPA.lift hn (D2nPA n hn).conjOp ⟨genSDown n hn⟩
    (by
      apply congrArg ConjOpHom.mk
      -- the `conjOp` loop relation read in `D2nPA`, with conjugated scalar
      change (D2nPA n hn).comp (D2nPA n hn).cup (D2nPA n hn).cap =
        star (d2nDelta n) • (D2nPA n hn).id 0
      rw [star_d2nDelta, d2nPA_delta])
    (by
      set P := D2nPA n hn
      set k := 4 * n - 5
      have hm : 4 * n - 4 = k + 1 := by omega
      let sQ : P.conjOp.Hom 0 (4 * n - 4) := ⟨genSDown n hn⟩
      apply ConjOpHom.ext
      change (P.conjOp.rot (P.conjOp.castHom rfl hm sQ)).val = -- unfold star involution
        (Complex.I • P.conjOp.castHom rfl hm sQ).val
      rw [P.conjOp.rot_def]
      -- unfold star involution
      change P.comp (P.comp (P.conjOp.atPos 0 P.conjOp.cap (k + 1) _ _).val
          (P.conjOp.atPos 1 (P.conjOp.castHom rfl hm sQ) 1 _ _).val) P.cap =
        star Complex.I • (P.conjOp.castHom rfl hm sQ).val
      rw [P.conjOp_atPos, P.conjOp_atPos, P.conjOp_castHom]
      have hcapVal : P.conjOp.cap.val = P.cup := rfl
      have hsQVal : sQ.val = genSDown n hn := rfl
      rw [hcapVal, hsQVal]
      have hrm : P.rightMate (P.rotInv (P.castHom rfl hm (genS n hn))) =
          P.comp (P.comp (P.atPos 0 P.cup (k + 1) (by omega) (by omega : 0 + 2 + (k + 1) = k + 3))
            (P.atPos 1 (P.castHom hm rfl (genSDown n hn)) 1 (by omega)
              (by omega : 1 + 0 + 1 = 2))) P.cap := by
        rw [P.rotInv_def, P.rightMate_comp, P.rightMate_comp, P.rightMate_cup, P.rightMate_atPos,
          P.rightMate_atPos, P.rightMate_cap, P.rightMate_castHom, ← genSDown_def n hn]
      rw [← hrm, d2nPA_rotInvS n hn, P.rightMate_smul, P.rightMate_castHom, ← genSDown_def n hn]
      simp only [Complex.star_def, Complex.conj_I])
    (by
      set P := D2nPA n hn
      let sQ : P.conjOp.Hom 0 (4 * n - 4) := ⟨genSDown n hn⟩
      apply ConjOpHom.ext
      change (P.conjOp.capAt (4 * n - 4) 0 (by omega) sQ).val = 0 -- unfold star involution
      rw [P.conjOp.capAt_def]
      -- unfold star involution
      change P.comp (P.conjOp.atPos 0 P.conjOp.cap (4 * n - 4 - 2) _ _).val sQ.val = 0
      rw [P.conjOp_atPos]
      have hcapVal : P.conjOp.cap.val = P.cup := rfl
      have hsQVal : sQ.val = genSDown n hn := rfl
      rw [hcapVal, hsQVal]
      have hrm : P.rightMate (P.capAt (4 * n - 4) (4 * n - 6) (by omega) (genS n hn)) =
          P.comp (P.atPos 0 P.cup (4 * n - 4 - 2) (by omega) (by omega)) (genSDown n hn) := by
        rw [P.capAt_def, P.rightMate_comp, P.rightMate_atPos, P.rightMate_cap, ← genSDown_def n hn,
          P.atPos_congr_lr (by omega : 4 * n - 4 - (4 * n - 6) - 2 = 0)
            (by omega : 4 * n - 6 = 4 * n - 4 - 2)]
      rw [← hrm, d2nPA_otherScaps n hn (4 * n - 6) (by omega), P.rightMate_zero])
    (by
      set P := D2nPA n hn
      let sQ : P.conjOp.Hom 0 (4 * n - 4) := ⟨genSDown n hn⟩
      apply ConjOpHom.ext
      change P.comp sQ.val (P.conjOp.rightMate sQ).val = -- unfold star involution
        star (qNum n (2 * n - 1)) • (P.conjOp.jwPA n (4 * n - 4)).val
      rw [P.conjOp_rightMate, P.conjOp_jwPA]
      have hsQVal : sQ.val = genSDown n hn := rfl
      rw [hsQVal, star_qNum, genSDown_def n hn,
        P.rightMate_rightMate, ← genSDown_def n hn, d2nPA_twoS n hn])

/-- The canonical conjugate-linear involution (`StarPlanarAlgebra`) on `D2nPA n hn`,
sending `genS n hn ↦ genSDown n hn`. -/
instance instStarPlanarAlgebraD2nPA (n : ℕ) (hn : 2 ≤ n) :
    StarPlanarAlgebra (D2nPA n hn) where
  adj f := ((d2nAdjHom n hn).toFun f).val
  adj_add f g := congrArg ConjOpHom.val ((d2nAdjHom n hn).toFun.map_add f g)
  adj_smul c f := congrArg ConjOpHom.val ((d2nAdjHom n hn).toFun.map_smul c f)
  adj_adj {a b} f := by
    let φ : PAHom (D2nPA n hn) (D2nPA n hn) :=
      { toFun := fun {_ _} ↦
          { toFun := fun g ↦ ((d2nAdjHom n hn).toFun ((d2nAdjHom n hn).toFun g).val).val
            map_add' := fun g₁ g₂ ↦ by
              have h1 : ((d2nAdjHom n hn).toFun (g₁ + g₂)).val =
                  ((d2nAdjHom n hn).toFun g₁).val + ((d2nAdjHom n hn).toFun g₂).val :=
                congrArg ConjOpHom.val ((d2nAdjHom n hn).toFun.map_add g₁ g₂)
              rw [h1]
              exact congrArg ConjOpHom.val ((d2nAdjHom n hn).toFun.map_add _ _)
            map_smul' := fun c g ↦ by
              have h1 : ((d2nAdjHom n hn).toFun (c • g)).val =
                  star c • ((d2nAdjHom n hn).toFun g).val :=
                congrArg ConjOpHom.val ((d2nAdjHom n hn).toFun.map_smul c g)
              have h2 : ((d2nAdjHom n hn).toFun (star c • ((d2nAdjHom n hn).toFun g).val)).val =
                  star (star c) • ((d2nAdjHom n hn).toFun ((d2nAdjHom n hn).toFun g).val).val :=
                congrArg ConjOpHom.val ((d2nAdjHom n hn).toFun.map_smul (star c) _)
              rw [h1, h2, star_star]; rfl }
        map_id := fun k ↦ by
          -- `φ` on `id k` is `d2nAdjHom` applied twice
          change ((d2nAdjHom n hn).toFun ((d2nAdjHom n hn).toFun ((D2nPA n hn).id k)).val).val = _
          rw [(d2nAdjHom n hn).map_id]; exact congrArg ConjOpHom.val ((d2nAdjHom n hn).map_id k)
        map_comp := fun g h ↦ by
          -- `φ` on `comp g h` is `d2nAdjHom` applied twice
          change ((d2nAdjHom n hn).toFun ((d2nAdjHom n hn).toFun ((D2nPA n hn).comp g h)).val).val =
            _
          rw [(d2nAdjHom n hn).map_comp]
          exact congrArg ConjOpHom.val ((d2nAdjHom n hn).map_comp _ _)
        map_tensor := fun g h ↦ by
          change ((d2nAdjHom n hn).toFun -- `φ` on `tensor g h` is `d2nAdjHom` applied twice
            ((d2nAdjHom n hn).toFun ((D2nPA n hn).tensor g h)).val).val = _
          rw [(d2nAdjHom n hn).map_tensor]
          exact congrArg ConjOpHom.val ((d2nAdjHom n hn).map_tensor _ _)
        map_cup := by
          -- `φ` on `cup` is `d2nAdjHom` applied twice
          change ((d2nAdjHom n hn).toFun ((d2nAdjHom n hn).toFun (D2nPA n hn).cup).val).val = _
          rw [(d2nAdjHom n hn).map_cup]
          exact congrArg ConjOpHom.val (d2nAdjHom n hn).map_cap
        map_cap := by
          -- `φ` on `cap` is `d2nAdjHom` applied twice
          change ((d2nAdjHom n hn).toFun ((d2nAdjHom n hn).toFun (D2nPA n hn).cap).val).val = _
          rw [(d2nAdjHom n hn).map_cap]
          exact congrArg ConjOpHom.val (d2nAdjHom n hn).map_cup }
    let idHom : PAHom (D2nPA n hn) (D2nPA n hn) :=
      { toFun := LinearMap.id
        map_id := fun _ ↦ rfl
        map_comp := fun _ _ ↦ rfl
        map_tensor := fun _ _ ↦ rfl
        map_cup := rfl
        map_cap := rfl }
    have hS : φ.toFun (genS n hn) = idHom.toFun (genS n hn) := by
      -- `φ (genS n hn)` is `d2nAdjHom` applied twice to `genS n hn`
      change ((d2nAdjHom n hn).toFun ((d2nAdjHom n hn).toFun (genS n hn)).val).val = genS n hn
      have h1 : ((d2nAdjHom n hn).toFun (genS n hn)).val = genSDown n hn := by
        unfold d2nAdjHom
        exact congrArg ConjOpHom.val (D2nPA.lift_genS hn _ _ _ _ _ _)
      rw [h1, genSDown_def n hn, (d2nAdjHom n hn).map_rightMate, (D2nPA n hn).conjOp_rightMate, h1,
        genSDown_def n hn, (D2nPA n hn).rightMate_rightMate]
    exact D2nPA.hom_ext φ idHom hS f
  adj_id a := congrArg ConjOpHom.val ((d2nAdjHom n hn).map_id a)
  adj_comp f g := congrArg ConjOpHom.val ((d2nAdjHom n hn).map_comp f g)
  adj_tensor f g := congrArg ConjOpHom.val ((d2nAdjHom n hn).map_tensor f g)
  adj_cup := congrArg ConjOpHom.val (d2nAdjHom n hn).map_cup
  adj_cap := congrArg ConjOpHom.val (d2nAdjHom n hn).map_cap

private lemma adj_eq_d2nAdjHom {n : ℕ} {hn : 2 ≤ n} {a b : ℕ} (f : (D2nPA n hn).Hom a b) :
    StarPlanarAlgebra.adj f = ((d2nAdjHom n hn).toFun f).val := by rfl

@[simp] lemma adj_genS (n : ℕ) (hn : 2 ≤ n) :
    StarPlanarAlgebra.adj (genS n hn) = genSDown n hn := by
  rw [adj_eq_d2nAdjHom]; unfold d2nAdjHom
  exact congrArg ConjOpHom.val (D2nPA.lift_genS hn _ _ _ _ _ _)

@[simp] lemma adj_genSDown (n : ℕ) (hn : 2 ≤ n) :
    StarPlanarAlgebra.adj (genSDown n hn) = genS n hn := by
  rw [← adj_genS n hn, StarPlanarAlgebra.adj_adj]

/-- The rectangular `(2n - 2, 2n - 2)`-box `genSSquare n hn` is self-adjoint. -/
@[simp] lemma adj_genSSquare (n : ℕ) (hn : 2 ≤ n) :
    StarPlanarAlgebra.adj (genSSquare n hn) = genSSquare n hn := by
  set P := D2nPA n hn
  set k := 2 * n - 2
  have hk : 4 * n - 4 = k + k := by omega
  set S_k : P.Hom 0 (k + k) := P.castHom rfl hk (genS n hn)
  have hadj_nestedCap : StarPlanarAlgebra.adj (P.nestedCap k) = P.nestedCup k := by
    rw [adj_eq_d2nAdjHom, (d2nAdjHom n hn).map_nestedCap, P.conjOp_nestedCap]
  rw [genSSquare_def n hn, P.bendRight_def, StarPlanarAlgebra.adj_comp, StarPlanarAlgebra.adj_atPos,
    StarPlanarAlgebra.adj_atPos, hadj_nestedCap]
  have hadj_Sk : StarPlanarAlgebra.adj S_k = P.rightMate S_k := by
    dsimp only [S_k]
    rw [StarPlanarAlgebra.adj_castHom, adj_genS, P.rightMate_castHom, genSDown_def n hn]
  rw [hadj_Sk]
  apply P.unbendRight_injective k k
  rw [← P.bendRight_def, P.unbendRight_bendRight, P.unbendRight_def,
    ← P.atPos_comp 0 _ _ k (by omega)
      (by omega : 0 + (k + (k + k)) + k = (k + k) + (k + k)) (by omega),
    P.atPos_atPos, P.atPos_atPos, ← P.comp_assoc,
    P.atPos_congr_lr (by omega : 0 + k = k) (by omega : 0 + k = k),
    ← P.nestedCup_add k k,
    P.atPos_congr_lr (by omega : 0 + 0 = 0) (by omega : k + k = k + k)]
  have hslide := congrArg (P.castHom rfl (Nat.zero_add (k + k))) (P.rightMate_slide_cup_left S_k)
  rw [P.nestedCup_zero, P.id_comp, P.atPos_zero_zero_cast, P.castHom_trans, P.castHom_rfl,
    ← P.castHom_comp_right, P.castHom_atPos] at hslide
  exact hslide

/-! ### Theorem 3.1(3) (`JWzero`) and Theorem 3.1(4) (`enoughcappings`) -/

/-- **Theorem 3.1(3) (`JWzero`)**: The `(4n - 3)`-th Jones-Wenzl idempotent vanishes
in `D2nPA n hn`. -/
theorem d2nPA_jw_top_eq_zero (n : ℕ) (hn : 2 ≤ n) :
    (D2nPA n hn).jwPA n (4 * n - 3) = 0 := by
  set P := D2nPA n hn
  set m := 4 * n - 5
  have hm1 : 4 * n - 4 = m + 1 := by omega
  have hm2 : 4 * n - 3 = m + 2 := by omega
  set c := qNum n (2 * n - 1)
  have hc : c ≠ 0 := qNum_ne_zero (by omega) (by omega)
  set S : P.Hom 0 (m + 1) := P.castHom rfl hm1 (genS n hn)
  have htwo : P.comp (P.rightMate S) S = c • P.jwPA n (m + 1) := by
    dsimp only [S]
    rw [P.rightMate_castHom, P.castHom_comp_left hm1, P.castHom_comp_right hm1, P.castHom_trans,
      ← genSDown_def n hn, d2nPA_twoS n hn, P.castHom_smul, P.castHom_jwPA n hm1]
  have hsq : (c * c) • P.comp (P.atPos 0 (P.jwPA n (m + 1)) 1
          (by omega : 0 + (m + 1) + 1 = m + 2) (by omega : 0 + (m + 1) + 1 = m + 2))
        (P.comp (P.eAt (m + 2) m (by omega))
          (P.atPos 0 (P.jwPA n (m + 1)) 1
            (by omega : 0 + (m + 1) + 1 = m + 2) (by omega : 0 + (m + 1) + 1 = m + 2))) =
      (c * c * Ring.inverse (qNum n 2)) •
        P.atPos 0 (P.jwPA n (m + 1)) 1
          (by omega : 0 + (m + 1) + 1 = m + 2) (by omega : 0 + (m + 1) + 1 = m + 2) := by
    calc
      (c * c) • P.comp (P.atPos 0 (P.jwPA n (m + 1)) 1 (by omega) (by omega))
          (P.comp (P.eAt (m + 2) m (by omega))
            (P.atPos 0 (P.jwPA n (m + 1)) 1 (by omega) (by omega)))
          = P.comp (P.atPos 0 (c • P.jwPA n (m + 1)) 1 (by omega) (by omega))
              (P.comp (P.eAt (m + 2) m (by omega))
                (P.atPos 0 (c • P.jwPA n (m + 1)) 1 (by omega) (by omega))) := by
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
      _ = (c * (qNum n (1 + m + 1) * Ring.inverse (qNum n 2))) •
            P.comp (P.atPos 0 (P.rightMate S) 1 (by omega) (by omega : 0 + 0 + 1 = 1))
              (P.atPos 0 S 1 (by omega) (by omega)) := by
            rw [htwo, P.castHom_smul, P.castHom_jwPA n (by omega : m + 1 = 1 + m),
              P.rightPartialTrace_smul,
              P.nestedPartialTrace_jwPA hn (d2nPA_delta n hn) 1 m (by omega) (by omega),
              P.jwPA_one, P.comp_smul_left, P.comp_smul_left, P.id_comp,
              P.comp_smul_right, P.comp_smul_right, smul_smul]
      _ = (c * c * Ring.inverse (qNum n 2)) •
            P.atPos 0 (P.jwPA n (m + 1)) 1 (by omega) (by omega) := by
            rw [P.atPos_comp, htwo, P.atPos_smul, smul_smul,
              -- the top index `1 + m + 1` equals `4 * n - 3`
              show 1 + m + 1 = 4 * n - 3 by omega, qNum_top_one hn, one_mul]
            congr 1; ring
  have he : P.comp (P.atPos 0 (P.jwPA n (m + 1)) 1
          (by omega : 0 + (m + 1) + 1 = m + 2) (by omega : 0 + (m + 1) + 1 = m + 2))
        (P.comp (P.eAt (m + 2) m (by omega))
          (P.atPos 0 (P.jwPA n (m + 1)) 1
            (by omega : 0 + (m + 1) + 1 = m + 2) (by omega : 0 + (m + 1) + 1 = m + 2))) =
      Ring.inverse (qNum n 2) • P.atPos 0 (P.jwPA n (m + 1)) 1
        (by omega : 0 + (m + 1) + 1 = m + 2) (by omega : 0 + (m + 1) + 1 = m + 2) := by
    have hinv := congrArg ((c * c)⁻¹ • ·) hsq
    simpa only [smul_smul, inv_mul_cancel₀ (mul_ne_zero hc hc), one_smul, one_mul,
      ← mul_assoc] using hinv
  rw [hm2, P.jwPA_succ_succ, he, smul_smul]
  have hcoef : qNum n (m + 1) * Ring.inverse (qNum n (m + 2)) * Ring.inverse (qNum n 2) = 1 := by
    rw [← hm1, ← hm2, qNum_top_two hn, qNum_top_one hn, ← qNum_two n,
      Ring.inverse_one, mul_one, Ring.mul_inverse_cancel _ (isUnit_qNum (by omega) (by omega))]
  rw [hcoef, one_smul, sub_self]

/-- **Theorem 3.1(4) (`enoughcappings`)**: For `M ≥ 4n - 3` and any window `[k, k + (4n - 3))` of
length `4n - 3`, if `T, T' ∈ (D2nPA n hn).Hom 0 M` have equal cappings at all `4n - 4` consecutive
adjacent pairs in the window, then `T = T'`. -/
theorem d2nPA_enoughcappings (n : ℕ) (hn : 2 ≤ n) {M k : ℕ} (hkm : k + (4 * n - 3) ≤ M)
    (T T' : (D2nPA n hn).Hom 0 M)
    (hcap : ∀ (j : ℕ) (hj : j + 2 ≤ 4 * n - 3),
      (D2nPA n hn).capAt M (k + j) (by omega) T =
        (D2nPA n hn).capAt M (k + j) (by omega) T') :
    T = T' := by
  have hsub : ∀ (j : ℕ) (hj : j + 2 ≤ 4 * n - 3),
      (D2nPA n hn).capAt M (k + j) (by omega) (T - T') = 0 := fun j hj ↦ by
    rw [sub_eq_add_neg, (D2nPA n hn).capAt_add, show -T' = (-1 : ℂ) • T' by simp,
      (D2nPA n hn).capAt_smul, hcap j hj, neg_one_smul, add_neg_cancel]
  have hfix := (D2nPA n hn).comp_atPos_jwPA_of_capAt_eq_zero n hkm (T - T') hsub
  rw [d2nPA_jw_top_eq_zero n hn, (D2nPA n hn).atPos_zero, (D2nPA n hn).comp_zero_right] at hfix
  exact sub_eq_zero.mp hfix.symm

/-- `S` absorbs the `(4n - 4)`-th Jones-Wenzl projection `f^{(4n - 4)}`. -/
lemma genS_comp_jwPA (n : ℕ) (hn : 2 ≤ n) :
    (D2nPA n hn).comp (genS n hn) ((D2nPA n hn).jwPA n (4 * n - 4)) = genS n hn := by
  have h := (D2nPA n hn).comp_atPos_jwPA_of_capAt_eq_zero n (k := 0) (m := 4 * n - 4)
    (by omega) (genS n hn) (fun j hj ↦ by simpa using d2nPA_otherScaps n hn j hj)
  simpa [(D2nPA n hn).atPos_zero_zero] using h

/-! ### Theorem 3.2 (`thm:passacrossS`, Section 3.2) -/

private lemma d2nPA_delta_A (n : ℕ) (hn : 2 ≤ n) :
    (D2nPA n hn).comp (D2nPA n hn).cup (D2nPA n hn).cap =
      (-(((d2nA n : ℂ) ^ 2) + ((d2nA n : ℂ)⁻¹) ^ 2)) • (D2nPA n hn).id 0 := by
  rw [d2nPA_delta, ← neg_d2nA_sq_add_inv, inv_pow]

/-- Unified proof of Theorem 3.2 (`pullover`, `A = d2nA n`, `s = 1`) and Theorem 3.2 (`pullunder`,
`A = (d2nA n)⁻¹`, `s = -1`). -/
private lemma d2nPA_pull_aux (n : ℕ) (hn : 2 ≤ n) (A s : ℂ) (hA : A ≠ 0)
    (hδA : (D2nPA n hn).comp (D2nPA n hn).cup (D2nPA n hn).cap =
      (-(A ^ 2 + A⁻¹ ^ 2)) • (D2nPA n hn).id 0)
    (htwist : s * ((-A ^ 3) * A ^ (4 * n - 5)) = Complex.I) :
    (D2nPA n hn).comp (D2nPA n hn).cup
        ((D2nPA n hn).atPos 1 (genS n hn) 1 (by omega)
          (by omega : 1 + (4 * n - 4) + 1 = 4 * n - 2)) =
      s • (D2nPA n hn).comp
        ((D2nPA n hn).castHom (by omega : 0 + 0 = 0)
          (by omega : 2 + (4 * n - 4) = 4 * n - 2)
          ((D2nPA n hn).tensor (D2nPA n hn).cup (genS n hn)))
        ((D2nPA n hn).atPos 1 ((D2nPA n hn).passOverRight A (4 * n - 4)) 0
          (by omega) (by omega : 1 + (4 * n - 4 + 1) + 0 = 4 * n - 2)) := by
  set P := D2nPA n hn
  refine P.pull_across_box (k := 4 * n - 5) (by omega) (by omega) (genS n hn)
    (d2nPA_otherScaps n hn)
    (fun T T' h ↦ d2nPA_enoughcappings n hn (M := 4 * n - 2) (k := 0) (by omega) T T'
      (fun j hj ↦ by simpa only [Nat.zero_add] using h j (by omega))) hA hδA ?_ htwist
  have hlhs : P.capAt (4 * n - 2) 0 (by omega)
      (P.comp P.cup (P.atPos 1 (genS n hn) 1 (by omega)
        (by omega : 1 + (4 * n - 4) + 1 = 4 * n - 2))) = Complex.I • genS n hn := by
    rw [P.capAt_def, P.comp_assoc]
    have hrot := d2nPA_rotS n hn
    have hcast := congrArg (P.castHom rfl (by omega : 4 * n - 5 + 1 = 4 * n - 4)) hrot
    rw [P.castHom_smul, P.castHom_trans, P.castHom_rfl, P.rot_def,
      ← P.castHom_comp_right, ← P.castHom_comp_right, P.castHom_atPos, P.atPos_castHom,
      P.atPos_congr_lr rfl (by omega : 4 * n - 5 + 1 = 4 * n - 4)] at hcast
    rw [← hcast]; congr 1
    rw [← P.castHom_atPos (hm₁ := rfl) (hm₂ := (by omega : 4 * n - 2 = 4 * n - 5 + 3)),
      P.castHom_comp_mid (by omega : 4 * n - 2 = 4 * n - 5 + 3), P.castHom_atPos,
      P.atPos_congr_lr rfl (by omega : 4 * n - 2 - 0 - 2 = 4 * n - 4)]
  rwa [P.capAt_def, P.atPos_congr_lr rfl (by omega : 4 * n - 2 - 0 - 2 = 4 * n - 4)] at hlhs

/-- **Theorem 3.2 (`pullover`)**: Pulling a strand over `S` has factor `+1`. -/
theorem d2nPA_pullover (n : ℕ) (hn : 2 ≤ n) :
    (D2nPA n hn).comp (D2nPA n hn).cup
        ((D2nPA n hn).atPos 1 (genS n hn) 1 (by omega)
          (by omega : 1 + (4 * n - 4) + 1 = 4 * n - 2)) =
      (D2nPA n hn).comp
        ((D2nPA n hn).castHom (by omega : 0 + 0 = 0)
          (by omega : 2 + (4 * n - 4) = 4 * n - 2)
          ((D2nPA n hn).tensor (D2nPA n hn).cup (genS n hn)))
        ((D2nPA n hn).atPos 1 ((D2nPA n hn).passOverRight (d2nA n : ℂ) (4 * n - 4)) 0
          (by omega) (by omega : 1 + (4 * n - 4 + 1) + 0 = 4 * n - 2)) := by
  simpa only [one_smul] using d2nPA_pull_aux n hn (d2nA n : ℂ) 1 (d2nA n).ne_zero
    (d2nPA_delta_A n hn) (by rw [one_mul, d2nA_twist_over hn])

/-- **Theorem 3.2 (`pullunder`)**: Pulling a strand under `S` introduces a factor of `-1`. -/
theorem d2nPA_pullunder (n : ℕ) (hn : 2 ≤ n) :
    (D2nPA n hn).comp (D2nPA n hn).cup
        ((D2nPA n hn).atPos 1 (genS n hn) 1 (by omega)
          (by omega : 1 + (4 * n - 4) + 1 = 4 * n - 2)) =
      -((D2nPA n hn).comp
        ((D2nPA n hn).castHom (by omega : 0 + 0 = 0)
          (by omega : 2 + (4 * n - 4) = 4 * n - 2)
          ((D2nPA n hn).tensor (D2nPA n hn).cup (genS n hn)))
        ((D2nPA n hn).atPos 1 ((D2nPA n hn).passUnderRight (d2nA n : ℂ) (4 * n - 4)) 0
          (by omega) (by omega : 1 + (4 * n - 4 + 1) + 0 = 4 * n - 2))) := by
  have h := d2nPA_pull_aux n hn (d2nA n : ℂ)⁻¹ (-1) (inv_ne_zero (d2nA n).ne_zero)
    (by simpa only [inv_inv, add_comm] using d2nPA_delta_A n hn)
    (by
      have htw := d2nA_twist_under hn
      simp only [Units.val_inv_eq_inv_val] at htw
      rw [htw, neg_one_mul, neg_neg])
  simpa only [neg_one_smul, (D2nPA n hn).passUnderRight_eq_passOverRight_inv] using h

/-- Unified strand-sliding helper from `d2nPA_pull_aux` via `bendLeft 1 (4n - 3)`. -/
private lemma d2nPA_pull_right_aux (n : ℕ) (hn : 2 ≤ n) (A s : ℂ)
    (hpull : (D2nPA n hn).comp (D2nPA n hn).cup
        ((D2nPA n hn).atPos 1 (genS n hn) 1 (by omega)
          (by omega : 1 + (4 * n - 4) + 1 = 4 * n - 2)) =
      s • (D2nPA n hn).comp
        ((D2nPA n hn).castHom (by omega : 0 + 0 = 0)
          (by omega : 2 + (4 * n - 4) = 4 * n - 2)
          ((D2nPA n hn).tensor (D2nPA n hn).cup (genS n hn)))
        ((D2nPA n hn).atPos 1 ((D2nPA n hn).passOverRight A (4 * n - 4)) 0
          (by omega) (by omega : 1 + (4 * n - 4 + 1) + 0 = 4 * n - 2))) :
    s • (D2nPA n hn).comp
        ((D2nPA n hn).atPos 1 (genS n hn) 0 (by omega : 1 + 0 + 0 = 1)
          (by omega : 1 + (4 * n - 4) + 0 = 1 + (4 * n - 4)))
        ((D2nPA n hn).passOverRight A (4 * n - 4)) =
      (D2nPA n hn).atPos 0 (genS n hn) 1 (by omega : 0 + 0 + 1 = 1)
        (by omega : 0 + (4 * n - 4) + 1 = (4 * n - 4) + 1) := by
  set P := D2nPA n hn
  have h := congrArg (fun f ↦ P.bendLeft 1 ((4 * n - 4) + 1)
      (P.castHom rfl (by omega : 4 * n - 2 = 1 + ((4 * n - 4) + 1)) f)) hpull
  rw [P.castHom_smul, P.bendLeft_def, P.bendLeft_def, P.nestedCap_one,
    P.atPos_smul, P.comp_smul_left, P.atPos_castHom, P.atPos_castHom] at h
  have hlhs : P.comp (P.atPos 1 (P.comp P.cup (P.atPos 1 (genS n hn) 1 (by omega : 1 + 0 + 1 = 2)
          (by omega : 1 + (4 * n - 4) + 1 = 4 * n - 2))) 0
        (by omega : 1 + 0 + 0 = 1)
        (by omega : 1 + (4 * n - 2) + 0 = 2 + ((4 * n - 4) + 1)))
      (P.atPos 0 P.cap ((4 * n - 4) + 1)
        (by omega : 0 + 2 + ((4 * n - 4) + 1) = 2 + ((4 * n - 4) + 1))
        (by omega : 0 + 0 + ((4 * n - 4) + 1) = (4 * n - 4) + 1)) =
      P.atPos 0 (genS n hn) 1 (by omega) (by omega) := by
    rw [← P.atPos_comp 1 P.cup (P.atPos 1 (genS n hn) 1 _ _) 0
        (by omega) (by omega : 1 + 2 + 0 = 3) (by omega),
      P.atPos_atPos, P.comp_assoc]
    have hc := P.atPos_comm 0 P.cap 0 (genS n hn) 1
      (by omega : 0 + 2 + (0 + 0 + 1) = 3)
      (by omega : 0 + 0 + (0 + 0 + 1) = 1)
      (by omega : 0 + 2 + 0 + (4 * n - 4) + 1 = 2 + ((4 * n - 4) + 1))
      (by omega : 0 + 0 + 0 + (4 * n - 4) + 1 = (4 * n - 4) + 1)
    rw [P.atPos_congr_lr rfl (by omega : 0 + 0 + 1 = 1),
      P.atPos_congr_lr (by omega : 0 + 0 + 0 = 0) rfl,
      P.atPos_congr_lr (by omega : 0 + 2 + 0 = 1 + 1) (by omega : 1 = 1 + 0),
      P.atPos_congr_lr rfl (by omega : 0 + (4 * n - 4) + 1 = (4 * n - 4) + 1)] at hc
    rw [hc.symm, ← P.comp_assoc, P.atPos_zig_right 0 0 1 rfl, P.id_comp]
  have hrhs : P.comp (P.atPos 1 (P.comp (P.castHom (by omega : 0 + 0 = 0)
            (by omega : 2 + (4 * n - 4) = 4 * n - 2) (P.tensor P.cup (genS n hn)))
          (P.atPos 1 (P.passOverRight A (4 * n - 4)) 0
            (by omega : 1 + (1 + (4 * n - 4)) + 0 = 4 * n - 2)
            (by omega : 1 + (4 * n - 4 + 1) + 0 = 4 * n - 2))) 0
        (by omega : 1 + 0 + 0 = 1)
        (by omega : 1 + (4 * n - 2) + 0 = 2 + ((4 * n - 4) + 1)))
      (P.atPos 0 P.cap ((4 * n - 4) + 1)
        (by omega : 0 + 2 + ((4 * n - 4) + 1) = 2 + ((4 * n - 4) + 1))
        (by omega : 0 + 0 + ((4 * n - 4) + 1) = (4 * n - 4) + 1)) =
      P.comp (P.atPos 1 (genS n hn) 0 (by omega : 1 + 0 + 0 = 1)
          (by omega : 1 + (4 * n - 4) + 0 = 1 + (4 * n - 4)))
        (P.passOverRight A (4 * n - 4)) := by
    rw [← P.atPos_comp 1 _ _ 0 (by omega)
        (by omega : 1 + (4 * n - 2) + 0 = 2 + ((4 * n - 4) + 1)) (by omega),
      P.atPos_atPos, P.comp_assoc]
    have hc1 := P.atPos_comm 0 P.cap 0 (P.passOverRight A (4 * n - 4)) 0
      (by omega : 0 + 2 + (0 + (1 + (4 * n - 4)) + 0) = 2 + ((4 * n - 4) + 1))
      (by omega : 0 + 0 + (0 + (1 + (4 * n - 4)) + 0) = 1 + (4 * n - 4))
      (by omega : 0 + 2 + 0 + (4 * n - 4 + 1) + 0 = 2 + ((4 * n - 4) + 1))
      (by omega : 0 + 0 + 0 + (4 * n - 4 + 1) + 0 = (4 * n - 4) + 1)
    rw [P.atPos_congr_lr rfl (by omega : 0 + (1 + (4 * n - 4)) + 0 = 1 + (4 * n - 4)),
      P.atPos_congr_lr (by omega : 0 + 0 + 0 = 0) rfl,
      P.atPos_congr_lr (by omega : 0 + 2 + 0 = 1 + 1) (by omega : 0 = 0 + 0),
      P.atPos_congr_lr rfl (by omega : 0 + (4 * n - 4 + 1) + 0 = (4 * n - 4) + 1)] at hc1
    rw [hc1.symm, ← P.comp_assoc, P.atPos_zero_zero]
    congr 1
    have htensor : P.castHom (by omega : 0 + 0 = 0) (by omega : 2 + (4 * n - 4) = 4 * n - 2)
        (P.tensor P.cup (genS n hn)) =
        P.comp P.cup (P.atPos 2 (genS n hn) 0 (by omega) (by omega)) := by
      have ht := P.tensor_comp P.cup (P.id 2) (P.id 0) (genS n hn)
      rw [P.comp_id, P.id_comp] at ht
      rw [P.atPos_def, P.castHom_comp_right, P.tensor_id_right, ← ht, P.tensor_id_right]
    rw [htensor,
      ← P.atPos_comp 1 P.cup (P.atPos 2 (genS n hn) 0 _ _) 0
        (by omega) (by omega : 1 + 2 + 0 = 3) (by omega),
      P.atPos_atPos, P.comp_assoc]
    have hc2 := P.atPos_comm 0 P.cap 1 (genS n hn) 0
      (by omega : 0 + 2 + (1 + 0 + 0) = 3)
      (by omega : 0 + 0 + (1 + 0 + 0) = 1)
      (by omega : 0 + 2 + 1 + (4 * n - 4) + 0 = 2 + ((4 * n - 4) + 1))
      (by omega : 0 + 0 + 1 + (4 * n - 4) + 0 = 1 + (4 * n - 4))
    rw [P.atPos_congr_lr rfl (by omega : 1 + 0 + 0 = 1),
      P.atPos_congr_lr (by omega : 0 + 0 + 1 = 1) rfl,
      P.atPos_congr_lr (by omega : 0 + 2 + 1 = 1 + 2) (by omega : 0 = 0 + 0),
      P.atPos_congr_lr rfl (by omega : 1 + (4 * n - 4) + 0 = 1 + (4 * n - 4))] at hc2
    rw [hc2.symm, ← P.comp_assoc, P.atPos_zig_right 0 0 1 rfl, P.id_comp]
  rw [hlhs, hrhs] at h
  exact h.symm

/-- Strand-sliding form of Theorem 3.2 (`pullover`):
`(id 1 ⊗ S) ∘ passOverRight A (4n - 4) = S ⊗ id 1`. -/
theorem d2nPA_pullOver_right (n : ℕ) (hn : 2 ≤ n) :
    (D2nPA n hn).comp
        ((D2nPA n hn).atPos 1 (genS n hn) 0 (by omega : 1 + 0 + 0 = 1)
          (by omega : 1 + (4 * n - 4) + 0 = 1 + (4 * n - 4)))
        ((D2nPA n hn).passOverRight (d2nA n : ℂ) (4 * n - 4)) =
      (D2nPA n hn).atPos 0 (genS n hn) 1 (by omega : 0 + 0 + 1 = 1)
        (by omega : 0 + (4 * n - 4) + 1 = (4 * n - 4) + 1) := by
  simpa only [one_smul] using d2nPA_pull_right_aux n hn (d2nA n : ℂ) 1
    (by simpa only [one_smul] using d2nPA_pullover n hn)

/-- Strand-sliding form of Theorem 3.2 (`pullover`) in the opposite direction:
`(S ⊗ id 1) ∘ passOverRightInv A (4n - 4) = id 1 ⊗ S`. -/
theorem d2nPA_pullOver_left (n : ℕ) (hn : 2 ≤ n) :
    (D2nPA n hn).comp
        ((D2nPA n hn).atPos 0 (genS n hn) 1 (by omega : 0 + 0 + 1 = 1)
          (by omega : 0 + (4 * n - 4) + 1 = (4 * n - 4) + 1))
        ((D2nPA n hn).passOverRightInv (d2nA n : ℂ) (4 * n - 4)) =
      (D2nPA n hn).atPos 1 (genS n hn) 0 (by omega : 1 + 0 + 0 = 1)
        (by omega : 1 + (4 * n - 4) + 0 = 1 + (4 * n - 4)) := by
  have h := congrArg (fun x ↦ (D2nPA n hn).comp x
      ((D2nPA n hn).passOverRightInv (d2nA n : ℂ) (4 * n - 4)))
    (d2nPA_pullOver_right n hn)
  rw [(D2nPA n hn).comp_assoc,
    (D2nPA n hn).passOverRight_comp_passOverRightInv (d2nA n).ne_zero (d2nPA_delta_A n hn),
    (D2nPA n hn).comp_id] at h
  exact h.symm

/-- Strand-sliding form of Theorem 3.2 (`pullunder`):
`(id 1 ⊗ S) ∘ passUnderRight A (4n - 4) = -(S ⊗ id 1)`. -/
theorem d2nPA_pullUnder_right (n : ℕ) (hn : 2 ≤ n) :
    (D2nPA n hn).comp
        ((D2nPA n hn).atPos 1 (genS n hn) 0 (by omega : 1 + 0 + 0 = 1)
          (by omega : 1 + (4 * n - 4) + 0 = 1 + (4 * n - 4)))
        ((D2nPA n hn).passUnderRight (d2nA n : ℂ) (4 * n - 4)) =
      -((D2nPA n hn).atPos 0 (genS n hn) 1 (by omega : 0 + 0 + 1 = 1)
        (by omega : 0 + (4 * n - 4) + 1 = (4 * n - 4) + 1)) := by
  have h := d2nPA_pull_right_aux n hn (d2nA n : ℂ)⁻¹ (-1)
    (by simpa only [neg_one_smul, (D2nPA n hn).passUnderRight_eq_passOverRight_inv] using
      d2nPA_pullunder n hn)
  rw [neg_one_smul, ← (D2nPA n hn).passUnderRight_eq_passOverRight_inv] at h
  exact neg_eq_iff_eq_neg.mp h

/-- Strand-sliding form of Theorem 3.2 (`pullunder`) in the opposite direction:
`(S ⊗ id 1) ∘ passUnderRightInv A (4n - 4) = -(id 1 ⊗ S)`. -/
theorem d2nPA_pullUnder_left (n : ℕ) (hn : 2 ≤ n) :
    (D2nPA n hn).comp
        ((D2nPA n hn).atPos 0 (genS n hn) 1 (by omega : 0 + 0 + 1 = 1)
          (by omega : 0 + (4 * n - 4) + 1 = (4 * n - 4) + 1))
        ((D2nPA n hn).passUnderRightInv (d2nA n : ℂ) (4 * n - 4)) =
      -((D2nPA n hn).atPos 1 (genS n hn) 0 (by omega : 1 + 0 + 0 = 1)
        (by omega : 1 + (4 * n - 4) + 0 = 1 + (4 * n - 4))) := by
  have h := congrArg (fun x ↦ (D2nPA n hn).comp x
      ((D2nPA n hn).passUnderRightInv (d2nA n : ℂ) (4 * n - 4)))
    (d2nPA_pullUnder_right n hn)
  rw [(D2nPA n hn).comp_assoc,
    (D2nPA n hn).passUnderRight_comp_passUnderRightInv (d2nA n).ne_zero (d2nPA_delta_A n hn),
    (D2nPA n hn).comp_id, (D2nPA n hn).comp_neg_left] at h
  exact neg_eq_iff_eq_neg.mp h.symm

end Papers.arxiv_0808_0764
