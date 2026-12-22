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


public import Papers.arxiv_0808_0764.PlanarAlgebraBase

/-!
# Unshaded Planar Algebras: Rotation, Traces, and Subfactor Planar Algebras (Section 2.1)

This module continues `Papers.arxiv_0808_0764.PlanarAlgebraBase` with the planar operations of
Section 2.1 of Morrison, Peters, and Snyder, *Skein theory for the $D_{2n}$ planar algebras*
(`arXiv:0808.0764v4`): `rightTrace`, `leftTrace`, `rightPartialTrace`, `IsSpherical`,
`IsSubfactorPlanarAlgebra`, 1-click rotation `rot` / `rotInv`, capping `capAt`, bending
`bendRight` / `unbendRight`, planar algebra homomorphisms `PAHom`, and `StarPlanarAlgebra`
lemmas.
-/

public section

namespace Papers.arxiv_0808_0764

namespace UnshadedPlanarAlgebra

variable {P : UnshadedPlanarAlgebra}

/-! ### Bending, Rotation, Capping, and Partial Traces -/

/-- Bend the rightmost `b` strands of `f : 0 → a + b` down to inputs, yielding `b → a`. -/
def bendRight (a b : ℕ) (f : P.Hom 0 (a + b)) : P.Hom b a :=
  P.comp (P.atPos 0 f b (by omega) (by omega : 0 + (a + b) + b = a + (b + b)))
    (P.atPos a (P.nestedCap b) 0 (by omega) (by omega))

lemma bendRight_def (a b : ℕ) (f : P.Hom 0 (a + b)) :
    P.bendRight a b f =
      P.comp (P.atPos 0 f b (by omega) (by omega : 0 + (a + b) + b = a + (b + b)))
        (P.atPos a (P.nestedCap b) 0 (by omega) (by omega)) := by rfl

/-- Unbend the `b` input strands of `g : b → a` up to the right, yielding `0 → a + b`. -/
def unbendRight (a b : ℕ) (g : P.Hom b a) : P.Hom 0 (a + b) :=
  P.comp (P.nestedCup b) (P.atPos 0 g b (by omega) (by omega))

lemma unbendRight_def (a b : ℕ) (g : P.Hom b a) :
    P.unbendRight a b g = P.comp (P.nestedCup b) (P.atPos 0 g b (by omega) (by omega)) := by rfl

/-- Bend the leftmost `a` strands of `f : 0 → a + b` down to inputs, yielding `a → b`. -/
def bendLeft (a b : ℕ) (f : P.Hom 0 (a + b)) : P.Hom a b :=
  P.comp (P.atPos a f 0 (by omega) (by omega : a + (a + b) + 0 = (a + a) + b))
    (P.atPos 0 (P.nestedCap a) b (by omega) (by omega))

lemma bendLeft_def (a b : ℕ) (f : P.Hom 0 (a + b)) : P.bendLeft a b f =
    P.comp (P.atPos a f 0 (by omega) (by omega : a + (a + b) + 0 = (a + a) + b))
      (P.atPos 0 (P.nestedCap a) b (by omega) (by omega)) := by rfl

/-- Unbend the `a` input strands of `g : a → b` up to the left, yielding `0 → a + b`. -/
def unbendLeft (a b : ℕ) (g : P.Hom a b) : P.Hom 0 (a + b) :=
  P.comp (P.nestedCup a) (P.atPos a g 0 (by omega) (by omega))

lemma unbendLeft_def (a b : ℕ) (g : P.Hom a b) :
    P.unbendLeft a b g = P.comp (P.nestedCup a) (P.atPos a g 0 (by omega) (by omega)) := by rfl

lemma bendRight_unbendRight (a b : ℕ) (g : P.Hom b a) :
    P.bendRight a b (P.unbendRight a b g) = g := by
  unfold bendRight unbendRight
  rw [← P.atPos_comp 0 _ _ b (by omega) (by omega : 0 + (b + b) + b = b + (b + b)) (by omega),
    P.atPos_atPos, P.atPos_congr_lr (by omega : 0 + 0 = 0) rfl, P.comp_assoc]
  have hc := (P.atPos_comm 0 g 0 (P.nestedCap b) 0
    (by omega : 0 + b + (0 + (b + b) + 0) = b + (b + b))
    (by omega : 0 + a + (0 + (b + b) + 0) = a + (b + b))
    (by omega : 0 + b + 0 + 0 + 0 = b)
    (by omega : 0 + a + 0 + 0 + 0 = a)).symm
  simp only [Nat.zero_add, Nat.add_zero, P.atPos_zero_zero] at hc
  rw [← hc, ← P.comp_assoc, P.nested_zig_left b, P.id_comp]

lemma unbendRight_bendRight (a b : ℕ) (f : P.Hom 0 (a + b)) :
    P.unbendRight a b (P.bendRight a b f) = f := by
  unfold bendRight unbendRight
  rw [← P.atPos_comp 0 _ _ b (by omega) (by omega : 0 + (a + (b + b)) + b = (a + b) + (b + b))
    (by omega), P.atPos_atPos, P.atPos_atPos, ← P.comp_assoc]
  rw [P.atPos_congr_lr (by omega : 0 + 0 = 0) rfl,
    P.atPos_congr_lr (by omega : 0 + a = a) (by omega : 0 + b = b)]
  have hc := P.atPos_comm 0 f 0 (P.nestedCup b) 0
    (by omega : 0 + 0 + (0 + 0 + 0) = 0)
    (by omega : 0 + (a + b) + (0 + 0 + 0) = a + b)
    (by omega : 0 + 0 + 0 + (b + b) + 0 = b + b)
    (by omega : 0 + (a + b) + 0 + (b + b) + 0 = (a + b) + (b + b))
  simp only [Nat.zero_add, Nat.add_zero, P.atPos_zero_zero] at hc
  rw [← hc, P.comp_assoc]
  have hzig := congrArg
    (fun x ↦ P.atPos a x 0 (by omega : a + b + 0 = a + b) (by omega : a + b + 0 = a + b))
    (P.nested_zig_right b)
  rw [← P.atPos_comp a _ _ 0 (by omega) (by omega : a + ((b + b) + b) + 0 = (a + b) + (b + b))
      (by omega),
    P.atPos_atPos, P.atPos_atPos, P.atPos_id] at hzig
  rw [P.atPos_congr_lr (by omega : a + b = a + b) (by omega : 0 + 0 = 0),
    P.atPos_congr_lr (by omega : a + 0 = a) (by omega : b + 0 = b)] at hzig
  rw [hzig, P.comp_id]

lemma bendLeft_unbendLeft (a b : ℕ) (g : P.Hom a b) :
    P.bendLeft a b (P.unbendLeft a b g) = g := by
  unfold bendLeft unbendLeft
  rw [← P.atPos_comp a _ _ 0 (by omega) (by omega : a + (a + a) + 0 = (a + a) + a) (by omega),
    P.atPos_atPos, P.atPos_congr_lr rfl (by omega : 0 + 0 = 0), P.comp_assoc]
  have hc := P.atPos_comm 0 (P.nestedCap a) 0 g 0
    (by omega : 0 + (a + a) + (0 + a + 0) = (a + a) + a)
    (by omega : 0 + 0 + (0 + a + 0) = a)
    (by omega : 0 + (a + a) + 0 + b + 0 = (a + a) + b)
    (by omega : 0 + 0 + 0 + b + 0 = b)
  simp only [Nat.zero_add, Nat.add_zero, P.atPos_zero_zero] at hc
  rw [← hc, ← P.comp_assoc, P.nested_zig_right a, P.id_comp]

lemma unbendLeft_bendLeft (a b : ℕ) (f : P.Hom 0 (a + b)) :
    P.unbendLeft a b (P.bendLeft a b f) = f := by
  unfold bendLeft unbendLeft
  rw [← P.atPos_comp a _ _ 0 (by omega) (by omega : a + ((a + a) + b) + 0 = (a + a) + (a + b))
    (by omega), P.atPos_atPos, P.atPos_atPos, ← P.comp_assoc]
  rw [P.atPos_congr_lr rfl (by omega : 0 + 0 = 0),
    P.atPos_congr_lr (by omega : a + 0 = a) (by omega : b + 0 = b)]
  have hc := (P.atPos_comm 0 (P.nestedCup a) 0 f 0
    (by omega : 0 + 0 + (0 + 0 + 0) = 0)
    (by omega : 0 + (a + a) + (0 + 0 + 0) = a + a)
    (by omega : 0 + 0 + 0 + (a + b) + 0 = a + b)
    (by omega : 0 + (a + a) + 0 + (a + b) + 0 = (a + a) + (a + b))).symm
  simp only [Nat.zero_add, Nat.add_zero, P.atPos_zero_zero] at hc
  rw [← hc, P.comp_assoc]
  have hzig := congrArg
    (fun x ↦ P.atPos 0 x b (by omega : 0 + a + b = a + b) (by omega : 0 + a + b = a + b))
    (P.nested_zig_left a)
  rw [← P.atPos_comp 0 _ _ b (by omega) (by omega : 0 + (a + (a + a)) + b = (a + a) + (a + b))
      (by omega),
    P.atPos_atPos, P.atPos_atPos, P.atPos_id] at hzig
  rw [P.atPos_congr_lr (by omega : 0 + 0 = 0) (by omega : a + b = a + b),
    P.atPos_congr_lr (by omega : 0 + a = a) (by omega : 0 + b = b)] at hzig
  rw [hzig, P.comp_id]

/-- Linear equivalence `P.Hom 0 (a + b) ≃ₗ[ℂ] P.Hom b a` via `bendRight` / `unbendRight`. -/
def bendRightEquiv (a b : ℕ) : P.Hom 0 (a + b) ≃ₗ[ℂ] P.Hom b a where
  toFun := P.bendRight a b
  map_add' x y := by simp [bendRight, P.comp_add_left]
  map_smul' c x := by simp [bendRight, P.comp_smul_left]
  invFun := P.unbendRight a b
  left_inv := P.unbendRight_bendRight a b
  right_inv := P.bendRight_unbendRight a b

/-- `bendRight 0 m f = rightMate f` for `f : 0 → m`. -/
lemma bendRight_zero_left (m : ℕ) (f : P.Hom 0 (0 + m)) :
    P.bendRight 0 m f = P.rightMate (P.castHom rfl (Nat.zero_add m) f) := by
  rw [P.rightMate_eq_leftMate, P.leftMate_def]; unfold bendRight
  rw [P.nestedCup_zero, P.atPos_id_cast, P.castHom_comp_mid (by omega : m = 0 + 0 + m),
    P.id_comp, ← P.castHom_comp_left (by omega : 0 + 0 + m = m), P.castHom_atPos,
    P.atPos_castHom]

/-- `bendLeft m 0 f = rightMate f` for `f : 0 → m`. -/
lemma bendLeft_zero_right (m : ℕ) (f : P.Hom 0 (m + 0)) :
    P.bendLeft m 0 f = P.rightMate (P.castHom rfl (Nat.add_zero m) f) := by
  rw [P.rightMate_def]; unfold bendLeft
  rw [P.nestedCup_zero, P.atPos_id_cast, P.castHom_comp_mid (by omega : m = m + 0 + 0),
    P.id_comp, ← P.castHom_comp_left (by omega : m + 0 + 0 = m), P.castHom_atPos,
    P.atPos_castHom]

/-- One-click rotation of `f : 0 → k + 1`: leftmost strand loops left, under `f`, up on right. -/
def rot {k : ℕ} (f : P.Hom 0 (k + 1)) : P.Hom 0 (k + 1) :=
  P.comp P.cup
    (P.comp (P.atPos 1 f 1 (by omega) (by omega : 1 + (k + 1) + 1 = k + 3))
      (P.atPos 0 P.cap (k + 1) (by omega) (by omega)))

lemma rot_def {k : ℕ} (f : P.Hom 0 (k + 1)) :
    P.rot f = P.comp P.cup (P.comp (P.atPos 1 f 1 (by omega) (by omega : 1 + (k + 1) + 1 = k + 3))
      (P.atPos 0 P.cap (k + 1) (by omega) (by omega))) := by rfl

/-- Inverse one-click rotation of `f : 0 → k + 1`: rightmost strand loops right and up on left. -/
def rotInv {k : ℕ} (f : P.Hom 0 (k + 1)) : P.Hom 0 (k + 1) :=
  P.comp P.cup
    (P.comp (P.atPos 1 f 1 (by omega) (by omega : 1 + (k + 1) + 1 = k + 3))
      (P.atPos (k + 1) P.cap 0 (by omega) (by omega)))

lemma rotInv_def {k : ℕ} (f : P.Hom 0 (k + 1)) : P.rotInv f = P.comp P.cup
    (P.comp (P.atPos 1 f 1 (by omega) (by omega : 1 + (k + 1) + 1 = k + 3))
      (P.atPos (k + 1) P.cap 0 (by omega) (by omega))) := by rfl

@[simp] lemma rot_zero (k : ℕ) : P.rot (0 : P.Hom 0 (k + 1)) = 0 := by
  simp [rot, P.comp_zero_left, P.comp_zero_right]
@[simp] lemma rot_add {k : ℕ} (f g : P.Hom 0 (k + 1)) : P.rot (f + g) = P.rot f + P.rot g := by
  simp [rot, P.comp_add_left, P.comp_add_right]
@[simp] lemma rot_smul {k : ℕ} (c : ℂ) (f : P.Hom 0 (k + 1)) : P.rot (c • f) = c • P.rot f := by
  simp [rot, P.comp_smul_left, P.comp_smul_right]
@[simp] lemma rotInv_zero (k : ℕ) : P.rotInv (0 : P.Hom 0 (k + 1)) = 0 := by
  simp [rotInv, P.comp_zero_left, P.comp_zero_right]
@[simp] lemma rotInv_add {k : ℕ} (f g : P.Hom 0 (k + 1)) :
    P.rotInv (f + g) = P.rotInv f + P.rotInv g := by
  simp [rotInv, P.comp_add_left, P.comp_add_right]
@[simp] lemma rotInv_smul {k : ℕ} (c : ℂ) (f : P.Hom 0 (k + 1)) :
    P.rotInv (c • f) = c • P.rotInv f := by
  simp [rotInv, P.comp_smul_left, P.comp_smul_right]

/-- `rot` expressed as bending 1 strand left and unbending it right. -/
lemma rot_eq_unbendRight_bendLeft {k : ℕ} (f : P.Hom 0 (k + 1)) :
    P.rot f = P.unbendRight k 1 (P.bendLeft 1 k (P.castHom rfl (Nat.add_comm k 1) f)) := by
  unfold rot unbendRight bendLeft
  rw [P.nestedCup_one, P.nestedCap_one,
    ← P.atPos_comp 0 _ _ 1 (by omega) (by omega : 0 + (1 + 1 + k) + 1 = k + 3) (by omega),
    P.atPos_atPos, P.atPos_atPos, P.atPos_castHom]

/-- `rotInv` expressed as bending 1 strand right and unbending it left. -/
lemma rotInv_eq_unbendLeft_bendRight {k : ℕ} (f : P.Hom 0 (k + 1)) :
    P.rotInv f = P.castHom rfl (Nat.add_comm 1 k) (P.unbendLeft 1 k (P.bendRight k 1 f)) := by
  unfold rotInv unbendLeft bendRight
  rw [P.nestedCup_one, P.nestedCap_one,
    ← P.atPos_comp 1 _ _ 0 (by omega) (by omega : 1 + (k + (1 + 1)) + 0 = k + 3) (by omega),
    P.atPos_atPos, P.atPos_atPos,
    ← P.castHom_comp_right (Nat.add_comm 1 k), ← P.castHom_comp_right (Nat.add_comm 1 k),
    P.castHom_atPos,
    P.atPos_congr_lr (by omega : 1 + 0 = 1) (by omega : 1 + 0 = 1),
    P.atPos_congr_lr (by omega : 1 + k = k + 1) (by omega : 0 + 0 = 0)]

lemma rot_rotInv {k : ℕ} (f : P.Hom 0 (k + 1)) : P.rot (P.rotInv f) = f := by
  rw [P.rot_eq_unbendRight_bendLeft, P.rotInv_eq_unbendLeft_bendRight, P.castHom_trans,
    P.castHom_rfl, P.bendLeft_unbendLeft, P.unbendRight_bendRight]

lemma rotInv_rot {k : ℕ} (f : P.Hom 0 (k + 1)) : P.rotInv (P.rot f) = f := by
  rw [P.rotInv_eq_unbendLeft_bendRight, P.rot_eq_unbendRight_bendLeft,
    P.bendRight_unbendRight, P.unbendLeft_bendLeft, P.castHom_trans, P.castHom_rfl]

/-- `k`-click rotation moving the leftmost `a` strands of `f : 0 → a + b` to the right. -/
def rotK (a b : ℕ) (f : P.Hom 0 (a + b)) : P.Hom 0 (b + a) :=
  P.unbendRight b a (P.bendLeft a b f)

lemma rotK_def (a b : ℕ) (f : P.Hom 0 (a + b)) :
    P.rotK a b f = P.unbendRight b a (P.bendLeft a b f) := by rfl

lemma rotK_zero (m : ℕ) (f : P.Hom 0 (0 + m)) :
    P.rotK 0 m f = P.castHom rfl (by omega) f := by
  unfold rotK unbendRight bendLeft
  rw [P.nestedCup_zero, P.nestedCap_zero, P.atPos_id_cast, P.id_comp, P.castHom_comp_right,
    P.comp_id, P.atPos_zero_zero_cast, P.atPos_zero_zero_cast, P.castHom_trans, P.castHom_trans]

lemma rotK_full (m : ℕ) (f : P.Hom 0 (m + 0)) :
    P.rotK m 0 f = P.castHom rfl (by omega) f := by
  unfold rotK unbendRight
  rw [P.bendLeft_zero_right m f, P.rightMate_slide_cup_left, P.nestedCup_zero, P.id_comp,
    P.atPos_zero_zero_cast, P.castHom_trans]

/-- Cap adjacent strands `j` and `j + 1` of `f : 0 → m` (requires `j + 2 ≤ m`). -/
def capAt (m j : ℕ) (hj : j + 2 ≤ m) (f : P.Hom 0 m) : P.Hom 0 (m - 2) :=
  P.comp f (P.atPos j P.cap (m - j - 2) (by omega) (by omega))

lemma capAt_def (m j : ℕ) (hj : j + 2 ≤ m) (f : P.Hom 0 m) :
    P.capAt m j hj f = P.comp f (P.atPos j P.cap (m - j - 2) (by omega) (by omega)) := by rfl

@[simp] lemma capAt_zero (m j : ℕ) (hj : j + 2 ≤ m) : P.capAt m j hj (0 : P.Hom 0 m) = 0 := by
  simp [capAt, P.comp_zero_left]
@[simp] lemma capAt_add (m j : ℕ) (hj : j + 2 ≤ m) (f g : P.Hom 0 m) :
    P.capAt m j hj (f + g) = P.capAt m j hj f + P.capAt m j hj g := by
  simp [capAt, P.comp_add_left]
@[simp] lemma capAt_smul (m j : ℕ) (hj : j + 2 ≤ m) (c : ℂ) (f : P.Hom 0 m) :
    P.capAt m j hj (c • f) = c • P.capAt m j hj f := by
  simp [capAt, P.comp_smul_left]

/-- Right `r`-fold partial trace of `f : a + r → b + r`, yielding `a → b`. -/
def rightPartialTrace (a b r : ℕ) (f : P.Hom (a + r) (b + r)) : P.Hom a b :=
  P.comp (P.atPos a (P.nestedCup r) 0 (by omega) (by omega : a + (r + r) + 0 = a + r + r))
    (P.comp (P.atPos 0 f r (by omega) (by omega : 0 + (b + r) + r = b + (r + r)))
      (P.atPos b (P.nestedCap r) 0 (by omega) (by omega)))

lemma rightPartialTrace_def (a b r : ℕ) (f : P.Hom (a + r) (b + r)) :
    P.rightPartialTrace a b r f =
      P.comp (P.atPos a (P.nestedCup r) 0 (by omega) (by omega : a + (r + r) + 0 = a + r + r))
        (P.comp (P.atPos 0 f r (by omega) (by omega : 0 + (b + r) + r = b + (r + r)))
          (P.atPos b (P.nestedCap r) 0 (by omega) (by omega))) := by rfl

@[simp] lemma rightPartialTrace_zero_hom (a b r : ℕ) :
    P.rightPartialTrace a b r (0 : P.Hom (a + r) (b + r)) = 0 := by
  simp [rightPartialTrace, P.comp_zero_left, P.comp_zero_right]

@[simp] lemma rightPartialTrace_add (a b r : ℕ) (f g : P.Hom (a + r) (b + r)) :
    P.rightPartialTrace a b r (f + g) =
      P.rightPartialTrace a b r f + P.rightPartialTrace a b r g := by
  simp [rightPartialTrace, P.comp_add_left, P.comp_add_right]

@[simp] lemma rightPartialTrace_sub (a b r : ℕ) (f g : P.Hom (a + r) (b + r)) :
    P.rightPartialTrace a b r (f - g) =
      P.rightPartialTrace a b r f - P.rightPartialTrace a b r g := by
  simp [rightPartialTrace]

@[simp] lemma rightPartialTrace_smul (a b r : ℕ) (c : ℂ) (f : P.Hom (a + r) (b + r)) :
    P.rightPartialTrace a b r (c • f) = c • P.rightPartialTrace a b r f := by
  simp [rightPartialTrace, P.comp_smul_left, P.comp_smul_right]

/-- Right trace of an endomorphism `f : a → a`, yielding a closed diagram `0 → 0`. -/
def rightTrace {a : ℕ} (f : P.Hom a a) : P.Hom 0 0 :=
  P.comp (P.nestedCup a) (P.comp (P.atPos 0 f a (by omega) (by omega)) (P.nestedCap a))

lemma rightTrace_def {a : ℕ} (f : P.Hom a a) :
    P.rightTrace f = P.comp (P.nestedCup a)
      (P.comp (P.atPos 0 f a (by omega) (by omega)) (P.nestedCap a)) := by rfl

/-- Left trace of an endomorphism `f : a → a`, yielding a closed diagram `0 → 0`. -/
def leftTrace {a : ℕ} (f : P.Hom a a) : P.Hom 0 0 :=
  P.comp (P.nestedCup a) (P.comp (P.atPos a f 0 (by omega) (by omega)) (P.nestedCap a))

lemma leftTrace_def {a : ℕ} (f : P.Hom a a) :
    P.leftTrace f = P.comp (P.nestedCup a)
      (P.comp (P.atPos a f 0 (by omega) (by omega)) (P.nestedCap a)) := by rfl

lemma rightTrace_eq_rightPartialTrace {a : ℕ} (f : P.Hom a a) :
    P.rightTrace f =
      P.rightPartialTrace 0 0 a (P.castHom (Nat.zero_add a).symm (Nat.zero_add a).symm f) := by
  unfold rightTrace rightPartialTrace
  rw [P.atPos_zero_zero_cast, P.atPos_zero_zero_cast, P.atPos_castHom,
    P.castHom_comp_mid (by omega : a + a = 0 + a + a),
    ← P.castHom_comp_left (by omega : 0 + a + a = a + a), P.castHom_atPos,
    ← P.castHom_comp_mid (by omega : 0 + (a + a) = a + a), P.castHom_atPos]

lemma rightPartialTrace_zero (a b : ℕ) (f : P.Hom (a + 0) (b + 0)) :
    P.rightPartialTrace a b 0 f = P.castHom (Nat.add_zero a) (Nat.add_zero b) f := by
  unfold rightPartialTrace
  rw [P.nestedCup_zero, P.nestedCap_zero, P.atPos_id, P.atPos_id, P.id_comp, P.comp_id,
    P.atPos_zero_zero_cast]

lemma rightPartialTrace_succ (a b r : ℕ) (f : P.Hom (a + (r + 1)) (b + (r + 1))) :
    P.rightPartialTrace a b (r + 1) f =
      P.rightPartialTrace a b 1
        (P.rightPartialTrace (a + 1) (b + 1) r
          (P.castHom (by omega : a + (r + 1) = a + 1 + r)
            (by omega : b + (r + 1) = b + 1 + r) f)) := by
  unfold rightPartialTrace
  rw [P.nestedCup_succ_outer r, P.nestedCap_succ_outer r, P.nestedCup_one, P.nestedCap_one,
    ← P.atPos_comp a P.cup (P.atPos 1 (P.nestedCup r) 1 (by omega) (by omega)) 0
      (by omega) (by omega : a + 2 + 0 = a + 1 + 1) (by omega),
    ← P.atPos_comp b (P.atPos 1 (P.nestedCap r) 1 (by omega) (by omega)) P.cap 0
      (by omega) (by omega : b + 2 + 0 = b + 1 + 1) (by omega),
    ← P.atPos_comp 0 _ _ 1 (by omega) (by omega : 0 + (a + 1 + r + r) + 1 = a + (r + 1) + (r + 1))
      (by omega),
    ← P.atPos_comp 0 _ _ 1 (by omega)
      (by omega : 0 + (b + 1 + (r + r)) + 1 = b + ((r + 1) + (r + 1))) (by omega),
    P.atPos_atPos, P.atPos_atPos, P.atPos_atPos, P.atPos_atPos, P.atPos_atPos,
    P.atPos_castHom, P.comp_assoc, P.comp_assoc, P.comp_assoc]
  rw [P.atPos_congr_lr (by omega : 0 + (a + 1) = a + 1) (by omega : 0 + 1 = 1 + 0),
    P.atPos_congr_lr (by omega : 0 + 0 = 0) rfl,
    P.atPos_congr_lr (by omega : 0 + (b + 1) = b + 1) (by omega : 0 + 1 = 1 + 0)]

@[simp] lemma rightTrace_zero (a : ℕ) : P.rightTrace (0 : P.Hom a a) = 0 := by
  simp [rightTrace, P.comp_zero_left, P.comp_zero_right]

@[simp] lemma rightTrace_add {a : ℕ} (f g : P.Hom a a) :
    P.rightTrace (f + g) = P.rightTrace f + P.rightTrace g := by
  simp [rightTrace, P.comp_add_left, P.comp_add_right]

@[simp] lemma rightTrace_smul {a : ℕ} (c : ℂ) (f : P.Hom a a) :
    P.rightTrace (c • f) = c • P.rightTrace f := by
  simp [rightTrace, P.comp_smul_left, P.comp_smul_right]

lemma rightTrace_rightMate {a : ℕ} (f : P.Hom a a) :
    P.rightTrace (P.rightMate f) = P.leftTrace f := by
  unfold rightTrace leftTrace
  rw [P.rightMate_slide_cap_left]

lemma rightTrace_comp_comm {a b : ℕ} (f : P.Hom a b) (g : P.Hom b a) :
    P.rightTrace (P.comp f g) = P.rightTrace (P.comp g f) := by
  unfold rightTrace
  rw [← P.atPos_comp 0 f g a (by omega) (by omega : 0 + b + a = b + a) (by omega), P.comp_assoc,
    ← P.rightMate_slide_cap_right g, ← P.comp_assoc,
    ← P.rightMate_slide_cup_right f, P.comp_assoc,
    ← P.comp_assoc (P.atPos b (P.rightMate f) 0 _ _),
    P.atPos_comp, ← P.rightMate_comp g f, ← P.comp_assoc,
    P.rightMate_slide_cup_right (P.comp g f), P.comp_assoc]

/-- Right trace of `f ⊗ g` when `rightTrace g = c • id 0`. -/
lemma rightTrace_tensor_of_eq_smul {a b : ℕ} (f : P.Hom a a) (g : P.Hom b b) {c : ℂ}
    (hg : P.rightTrace g = c • P.id 0) :
    P.rightTrace (P.tensor f g) = c • P.rightTrace f := by
  unfold rightTrace at hg ⊢
  rw [P.nestedCup_add a b, P.nestedCap_add a b, P.tensor_eq_comp_atPos f g,
    ← P.atPos_comp 0 _ _ (a + b) (by omega)
      (by omega : 0 + (a + b) + (a + b) = a + b + (a + b)) (by omega),
    P.atPos_atPos, P.atPos_atPos,
    P.atPos_congr_lr (by omega : 0 + 0 = 0) (by omega : b + (a + b) = b + b + a),
    P.atPos_congr_lr (by omega : 0 + a = a) (by omega : 0 + (a + b) = b + a)]
  have hcomm1 := P.atPos_comm 0 f 0 (P.nestedCup b) a
    (by omega : 0 + a + (0 + 0 + a) = a + a)
    (by omega : 0 + a + (0 + 0 + a) = a + a)
    (by omega : 0 + a + 0 + (b + b) + a = a + b + (a + b))
    (by omega : 0 + a + 0 + (b + b) + a = a + b + (a + b))
  simp only [Nat.zero_add, Nat.add_zero] at hcomm1
  rw [P.comp_assoc, ← P.comp_assoc (P.atPos a (P.nestedCup b) a _ _),
    ← P.comp_assoc (P.atPos a (P.nestedCup b) a _ _), ← hcomm1,
    P.comp_assoc (P.atPos 0 f a _ _), P.comp_assoc (P.atPos 0 f a _ _),
    ← P.comp_assoc (P.comp (P.atPos a (P.nestedCup b) a _ _) _)]
  have hmid : P.comp
      (P.comp (P.atPos a (P.nestedCup b) a (by omega : a + 0 + a = a + a)
          (by omega : a + (b + b) + a = a + b + (a + b)))
        (P.atPos a g (b + a) (by omega) (by omega : a + b + (b + a) = a + b + (a + b))))
      (P.atPos a (P.nestedCap b) a (by omega) (by omega : a + 0 + a = a + a)) =
      P.atPos a (c • P.id 0) a (by omega : a + 0 + a = a + a)
        (by omega : a + 0 + a = a + a) := by
    rw [← hg, ← P.atPos_comp a _ _ a (by omega) (by omega : a + (b + b) + a = a + b + (a + b))
        (by omega),
      ← P.atPos_comp a _ _ a (by omega) (by omega : a + (b + b) + a = a + b + (a + b)) (by omega),
      P.atPos_atPos, P.atPos_congr_lr (by omega : a + 0 = a) rfl, P.comp_assoc]
  rw [hmid, P.atPos_smul, P.atPos_id, P.comp_smul_left, P.id_comp, P.comp_smul_right,
    P.comp_smul_right]

/-! ### Sphericality and Subfactor Planar Algebras -/

/-- A planar algebra is spherical if left and right traces coincide on all endomorphisms. -/
@[expose] def IsSpherical (P : UnshadedPlanarAlgebra) : Prop :=
  ∀ (a : ℕ) (f : P.Hom a a), P.rightTrace f = P.leftTrace f

/-- A subfactor planar algebra (Section 2.1), with respect to the star structure of `P`:
1-dimensional `P_0`, odd spaces vanish, spherical, finite-dimensional box spaces, and positive
definite inner product `⟨x, y⟩ = tr(y^* x)` on every `P.Hom 0 a`. -/
structure IsSubfactorPlanarAlgebra (P : UnshadedPlanarAlgebra) [StarPlanarAlgebra P] :
    Prop where
  id_zero_ne_zero : P.id 0 ≠ 0
  eval_zero : ∀ x : P.Hom 0 0, ∃ c : ℂ, x = c • P.id 0
  odd_eq_zero : ∀ a b : ℕ, (a + b) % 2 = 1 → Subsingleton (P.Hom a b)
  spherical : P.IsSpherical
  finiteDimensional : ∀ a b : ℕ, Module.Finite ℂ (P.Hom a b)
  pos_def : ∀ (a : ℕ) (x : P.Hom 0 a), x ≠ 0 →
    ∃ c : ℝ, 0 < c ∧ P.comp x (StarPlanarAlgebra.adj x) = (c : ℂ) • P.id 0

/-! ### Planar Algebra Homomorphisms -/

/-- A homomorphism of unshaded planar algebras (preserving `ℂ`-linear structure, identity,
composition, tensor product, `cup`, and `cap`). -/
structure PAHom (P Q : UnshadedPlanarAlgebra) where
  /-- The underlying family of `ℂ`-linear maps on box spaces. -/
  toFun : ∀ {a b : ℕ}, P.Hom a b →ₗ[ℂ] Q.Hom a b
  map_id : ∀ a : ℕ, toFun (P.id a) = Q.id a
  map_comp : ∀ {a b c : ℕ} (f : P.Hom a b) (g : P.Hom b c),
    toFun (P.comp f g) = Q.comp (toFun f) (toFun g)
  map_tensor : ∀ {a₁ b₁ a₂ b₂ : ℕ} (f : P.Hom a₁ b₁) (g : P.Hom a₂ b₂),
    toFun (P.tensor f g) = Q.tensor (toFun f) (toFun g)
  map_cup : toFun P.cup = Q.cup
  map_cap : toFun P.cap = Q.cap

namespace PAHom

variable {P Q R : UnshadedPlanarAlgebra}

lemma map_castHom (φ : PAHom P Q) {a b a' b' : ℕ} (ha : a = a') (hb : b = b') (f : P.Hom a b) :
    φ.toFun (P.castHom ha hb f) = Q.castHom ha hb (φ.toFun f) := by
  subst ha; subst hb; rw [P.castHom_rfl, Q.castHom_rfl]

lemma map_atPos (φ : PAHom P Q) (l : ℕ) {a b : ℕ} (f : P.Hom a b) (r : ℕ)
    {m₁ m₂ : ℕ} (h₁ : l + a + r = m₁) (h₂ : l + b + r = m₂) :
    φ.toFun (P.atPos l f r h₁ h₂) = Q.atPos l (φ.toFun f) r h₁ h₂ := by
  rw [P.atPos_def, Q.atPos_def, φ.map_castHom, φ.map_tensor, φ.map_tensor, φ.map_id, φ.map_id]

lemma map_nestedCup (φ : PAHom P Q) : ∀ k : ℕ, φ.toFun (P.nestedCup k) = Q.nestedCup k
  | 0 => by rw [P.nestedCup_zero, Q.nestedCup_zero, φ.map_id]
  | k + 1 => by
    rw [P.nestedCup_succ k, Q.nestedCup_succ k, φ.map_comp, φ.map_nestedCup k,
      φ.map_atPos, φ.map_cup]

lemma map_nestedCap (φ : PAHom P Q) : ∀ k : ℕ, φ.toFun (P.nestedCap k) = Q.nestedCap k
  | 0 => by rw [P.nestedCap_zero, Q.nestedCap_zero, φ.map_id]
  | k + 1 => by
    rw [P.nestedCap_succ k, Q.nestedCap_succ k, φ.map_comp, φ.map_nestedCap k,
      φ.map_atPos, φ.map_cap]

lemma map_rightMate (φ : PAHom P Q) {a b : ℕ} (f : P.Hom a b) :
    φ.toFun (P.rightMate f) = Q.rightMate (φ.toFun f) := by
  rw [P.rightMate_def, Q.rightMate_def, φ.map_comp, φ.map_comp, φ.map_atPos, φ.map_atPos,
    φ.map_atPos,
    φ.map_nestedCup, φ.map_nestedCap]

lemma map_rot (φ : PAHom P Q) {k : ℕ} (f : P.Hom 0 (k + 1)) :
    φ.toFun (P.rot f) = Q.rot (φ.toFun f) := by
  unfold UnshadedPlanarAlgebra.rot
  rw [φ.map_comp, φ.map_comp, φ.map_cup, φ.map_atPos, φ.map_atPos, φ.map_cap]

lemma map_capAt (φ : PAHom P Q) (m j : ℕ) (hj : j + 2 ≤ m) (f : P.Hom 0 m) :
    φ.toFun (P.capAt m j hj f) = Q.capAt m j hj (φ.toFun f) := by
  unfold UnshadedPlanarAlgebra.capAt
  rw [φ.map_comp, φ.map_atPos, φ.map_cap]

lemma map_rightPartialTrace (φ : PAHom P Q) (a b r : ℕ) (f : P.Hom (a + r) (b + r)) :
    φ.toFun (P.rightPartialTrace a b r f) = Q.rightPartialTrace a b r (φ.toFun f) := by
  unfold UnshadedPlanarAlgebra.rightPartialTrace
  rw [φ.map_comp, φ.map_comp, φ.map_atPos, φ.map_atPos, φ.map_atPos,
    φ.map_nestedCup, φ.map_nestedCap]

lemma map_rightTrace (φ : PAHom P Q) {a : ℕ} (f : P.Hom a a) :
    φ.toFun (P.rightTrace f) = Q.rightTrace (φ.toFun f) := by
  unfold UnshadedPlanarAlgebra.rightTrace
  rw [φ.map_comp, φ.map_comp, φ.map_nestedCup, φ.map_atPos, φ.map_nestedCap]

end PAHom
/-! ### `StarPlanarAlgebra` Lemmas -/
lemma StarPlanarAlgebra.adj_zero [StarPlanarAlgebra P] (a b : ℕ) :
    StarPlanarAlgebra.adj (0 : P.Hom a b) = 0 := by
  simpa using StarPlanarAlgebra.adj_smul (P := P) 0 (0 : P.Hom a b)
lemma StarPlanarAlgebra.adj_neg [StarPlanarAlgebra P] {a b : ℕ} (f : P.Hom a b) :
    StarPlanarAlgebra.adj (-f) = -StarPlanarAlgebra.adj f := by
  rw [← neg_one_smul ℂ f, StarPlanarAlgebra.adj_smul, map_neg, map_one, neg_one_smul]
lemma StarPlanarAlgebra.adj_sub [StarPlanarAlgebra P] {a b : ℕ} (f g : P.Hom a b) :
    StarPlanarAlgebra.adj (f - g) = StarPlanarAlgebra.adj f - StarPlanarAlgebra.adj g := by
  rw [sub_eq_add_neg, StarPlanarAlgebra.adj_add, StarPlanarAlgebra.adj_neg, ← sub_eq_add_neg]
lemma StarPlanarAlgebra.adj_castHom [StarPlanarAlgebra P] {a b a' b' : ℕ}
    (ha : a = a') (hb : b = b') (f : P.Hom a b) :
    StarPlanarAlgebra.adj (P.castHom ha hb f) = P.castHom hb ha (StarPlanarAlgebra.adj f) := by
  subst ha; subst hb; rw [P.castHom_rfl, P.castHom_rfl]

lemma StarPlanarAlgebra.adj_atPos [StarPlanarAlgebra P] (l : ℕ) {a b : ℕ} (f : P.Hom a b) (r : ℕ)
    {m₁ m₂ : ℕ} (h₁ : l + a + r = m₁) (h₂ : l + b + r = m₂) :
    StarPlanarAlgebra.adj (P.atPos l f r h₁ h₂) = P.atPos l (StarPlanarAlgebra.adj f) r h₂ h₁ := by
  rw [P.atPos_def, P.atPos_def, StarPlanarAlgebra.adj_castHom, StarPlanarAlgebra.adj_tensor,
    StarPlanarAlgebra.adj_tensor,
    StarPlanarAlgebra.adj_id, StarPlanarAlgebra.adj_id]

end UnshadedPlanarAlgebra
end Papers.arxiv_0808_0764
