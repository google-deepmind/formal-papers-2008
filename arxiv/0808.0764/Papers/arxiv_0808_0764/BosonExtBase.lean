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

public import Papers.arxiv_0808_0764.PlanarAlgebra

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-!
# Base Operations for the `ℤ/2`-Graded Simple-Current Boson Extension

This module defines `BosonExtData`, the odd-sector submodule `BosonOddHom`, morphisms
`BosonExtHom`, composition `beComp`, left/right whiskering `beWL`/`beWR`, tensor product
`beTensor`, and proves their linearity, associativity, and interchange laws used by
`Papers.arxiv_0808_0764.BosonExt`.
-/

public section

namespace Papers.arxiv_0808_0764

open UnshadedPlanarAlgebra

/-- Abstract data for a `ℤ/2`-graded simple-current extension of an unshaded planar algebra `P`
by a self-dual bosonic projection `qP : P.Hom k k` with scaling factor `c : ℂ`. -/
structure BosonExtData where
  /-- Base unshaded planar algebra. -/
  P : UnshadedPlanarAlgebra
  /-- Strand count of the boson projection. -/
  k : ℕ
  /-- Multiplication scalar in the odd-times-odd composition component. -/
  c : ℂ
  /-- Self-dual idempotent boson projection `qP : Hom k k`. -/
  qP : P.Hom k k
  /-- Undercrossing morphism passing `k` boson strands under `m` strands. -/
  qUnder : ∀ m : ℕ, P.Hom (k + m) (m + k)
  /-- Boson cup `0 → k + k`. -/
  qBosonCup : P.Hom 0 (k + k)
  /-- Boson cap `k + k → 0`. -/
  qBosonCap : P.Hom (k + k) 0
  /-- Explicit formula for the boson cup. -/
  qBosonCup_eq : qBosonCup = P.comp (P.nestedCup k) (P.tensor qP qP)
  /-- Idempotence of `qP`. -/
  qP_idem : P.comp qP qP = qP
  /-- Self-duality of `qP`. -/
  qP_rightMate : P.rightMate qP = qP
  /-- Left absorption of `qP` by `qBosonCap`. -/
  qBosonCap_abs_left : P.comp (P.atPos 0 qP k (by omega) (by omega)) qBosonCap = qBosonCap
  /-- Right absorption of `qP` by `qBosonCap`. -/
  qBosonCap_abs_right : P.comp (P.atPos k qP 0 (by omega) (by omega)) qBosonCap = qBosonCap
  /-- Left zig-zag for the boson cup and cap. -/
  qBoson_zig_left :
    P.comp (P.atPos 0 qBosonCup k (by omega) (by omega : 0 + (k + k) + k = k + (k + k)))
      (P.atPos k qBosonCap 0 (by omega) (by omega)) = qP
  /-- Right zig-zag for the boson cup and cap. -/
  qBoson_zig_right :
    P.comp (P.atPos k qBosonCup 0 (by omega) (by omega : k + (k + k) + 0 = (k + k) + k))
      (P.atPos 0 qBosonCap k (by omega) (by omega)) = qP
  /-- Reassociation of `qP` with `qBosonCup`. -/
  qBoson_reassoc :
    P.comp qP (P.atPos k qBosonCup 0 (by omega) (by omega : k + (k + k) + 0 = k + (k + k))) =
      P.comp qP (P.atPos 0 qBosonCup k (by omega) (by omega : 0 + (k + k) + k = k + (k + k)))
  /-- Zero-strand undercrossing is the cast identity. -/
  qUnder_zero :
    qUnder 0 = P.castHom (Nat.add_zero k).symm (Nat.zero_add k).symm (P.id k)
  /-- Additivity of the undercrossing in the strand count. -/
  qUnder_add : ∀ m₁ m₂ : ℕ,
    qUnder (m₁ + m₂) =
      P.comp (P.atPos 0 (qUnder m₁) m₂ (by omega)
          (by omega : 0 + (m₁ + k) + m₂ = m₁ + (k + m₂)))
        (P.atPos m₁ (qUnder m₂) 0 (by omega) (by omega))
  /-- Naturality of `qUnder` with respect to morphisms of `P`. -/
  qUnder_natural : ∀ {a b : ℕ} (f : P.Hom a b),
    P.comp (P.atPos k f 0 (by omega) (by omega)) (qUnder b) =
      P.comp (qUnder a) (P.atPos 0 f k (by omega) (by omega))
  /-- Absorption of `qP` across `qUnder`. -/
  qUnder_abs_left : ∀ m : ℕ,
    P.comp (P.atPos 0 qP m (by omega) (by omega)) (qUnder m) =
      P.comp (qUnder m) (P.atPos m qP 0 (by omega) (by omega))
  /-- Boson cup absorbs the self-undercrossing. -/
  qBosonCup_comp_qUnder_self : P.comp qBosonCup (qUnder k) = qBosonCup
  /-- Boson cap absorbs the self-undercrossing. -/
  qUnder_self_comp_qBosonCap : P.comp (qUnder k) qBosonCap = qBosonCap
  /-- Passing `qBosonCup` under `m` strands. -/
  qBosonCup_pass_under : ∀ m : ℕ,
    P.comp (P.atPos 0 qBosonCup m (by omega) (by omega : 0 + (k + k) + m = k + (k + m)))
      (P.comp (P.atPos k (qUnder m) 0 (by omega)
          (by omega : k + (m + k) + 0 = (k + m) + k))
        (P.atPos 0 (qUnder m) k (by omega)
          (by omega : 0 + (m + k) + k = m + (k + k)))) =
      P.atPos m qBosonCup 0 (by omega : m + 0 + 0 = m)
        (by omega : m + (k + k) + 0 = m + (k + k))

/-! ### Part 1: `BosonOddHom`, composition, and whiskering -/

variable {D : BosonExtData}

/-- The `ℂ`-submodule of `D.P.Hom (D.k + a) b` absorbed by `D.qP` on the leftmost `D.k` strands. -/
noncomputable def BosonOddHom (D : BosonExtData) (a b : ℕ) :
    Submodule ℂ (D.P.Hom (D.k + a) b) where
  carrier := { g | D.P.comp (D.P.atPos 0 D.qP a (by omega) (by omega)) g = g }
  zero_mem' := D.P.comp_zero_right _
  add_mem' {x y} hx hy := by
    change D.P.comp _ (x + y) = x + y -- `carrier` membership for `x + y`
    rw [D.P.comp_add_right, hx, hy]
  smul_mem' r {x} hx := by
    change D.P.comp _ (r • x) = r • x -- `carrier` membership for `r • x`
    rw [D.P.comp_smul_right, hx]

lemma bosonOddHom_abs {a b : ℕ} (f : BosonOddHom D a b) :
    D.P.comp (D.P.atPos 0 D.qP a (by omega) (by omega)) f.val = f.val :=
  f.property

lemma mem_bosonOddHom_iff {a b : ℕ} {g : D.P.Hom (D.k + a) b} :
    g ∈ BosonOddHom D a b ↔
      D.P.comp (D.P.atPos 0 (D.qP) a (by omega) (by omega)) g = g := by rfl

/-- Morphisms of `D.toPA`: pairs `(even, odd)` in `D.P`. -/
abbrev BosonExtHom (D : BosonExtData) (a b : ℕ) : Type :=
  D.P.Hom a b × BosonOddHom D a b

lemma beHom_ext {a b : ℕ} {x y : BosonExtHom D a b}
    (h1 : x.fst = y.fst) (h2 : x.snd.val = y.snd.val) : x = y :=
  Prod.ext h1 (Subtype.ext h2)

/-- Cast a `BosonExtHom` along equalities of strand counts. -/
@[expose] noncomputable def beCast {a b a' b' : ℕ} (ha : a = a') (hb : b = b')
    (f : BosonExtHom D a b) : BosonExtHom D a' b' :=
  Eq.mp (congrArg₂ (BosonExtHom D) ha hb) f

lemma beCast_rfl {a b : ℕ} (f : BosonExtHom D a b) : beCast rfl rfl f = f := by rfl

lemma beCast_fst {a b a' b' : ℕ} (ha : a = a') (hb : b = b') (f : BosonExtHom D a b) :
    (beCast ha hb f).fst = D.P.castHom ha hb f.fst := by
  subst ha; subst hb; simp [beCast]

lemma beCast_snd {a b a' b' : ℕ} (ha : a = a') (hb : b = b') (f : BosonExtHom D a b) :
    (beCast ha hb f).snd.val =
      D.P.castHom (congrArg (D.k + ·) ha) hb f.snd.val := by
  subst ha; subst hb; simp [beCast]

/-- Composition in `D.toPA`. -/
noncomputable def beComp {a b c : ℕ}
    (f : BosonExtHom D a b) (g : BosonExtHom D b c) : BosonExtHom D a c :=
  let T := D.P
  let ev : T.Hom a c :=
    T.comp f.fst g.fst +
      D.c •
        T.comp (T.atPos 0 (D.qBosonCup) a (by omega)
            (by omega : 0 + (D.k + D.k) + a = D.k + (D.k + a)))
          (T.comp (T.atPos D.k f.snd.val 0 (by omega) (by omega)) g.snd.val)
  let odVal : T.Hom (D.k + a) c :=
    T.comp (T.atPos D.k f.fst 0 (by omega) (by omega)) g.snd.val + T.comp f.snd.val g.fst
  let odMem : T.comp (T.atPos 0 (D.qP) a (by omega) (by omega)) odVal = odVal := by
    dsimp only [odVal]
    rw [T.comp_add_right, ← T.comp_assoc (T.atPos 0 (D.qP) a _ _) f.snd.val, bosonOddHom_abs f.snd]
    congr 1
    have hcomm := T.atPos_comm 0 (D.qP) 0 f.fst 0
      (by omega : 0 + D.k + (0 + a + 0) = D.k + a)
      (by omega : 0 + D.k + (0 + a + 0) = D.k + a)
      (by omega : 0 + D.k + 0 + b + 0 = D.k + b)
      (by omega : 0 + D.k + 0 + b + 0 = D.k + b)
    rw [T.atPos_congr_lr rfl (by omega : 0 + a + 0 = a),
      T.atPos_congr_lr (by omega : 0 + D.k + 0 = D.k) rfl,
      T.atPos_congr_lr rfl (by omega : 0 + b + 0 = b)] at hcomm
    rw [← T.comp_assoc, hcomm, T.comp_assoc, bosonOddHom_abs g.snd]
  (ev, ⟨odVal, odMem⟩)

lemma beComp_fst {a b c : ℕ} (f : BosonExtHom D a b) (g : BosonExtHom D b c) :
    (beComp f g).fst =
      D.P.comp f.fst g.fst +
        D.c •
          D.P.comp (D.P.atPos 0 (D.qBosonCup) a (by omega)
              (by omega : 0 + (D.k + D.k) + a = D.k + (D.k + a)))
            (D.P.comp (D.P.atPos D.k f.snd.val 0 (by omega) (by omega)) g.snd.val) := by rfl

lemma beComp_snd {a b c : ℕ} (f : BosonExtHom D a b) (g : BosonExtHom D b c) :
    (beComp f g).snd.val =
      D.P.comp (D.P.atPos D.k f.fst 0 (by omega) (by omega)) g.snd.val +
        D.P.comp f.snd.val g.fst := by rfl

/-- Right whiskering `f ⊗ id r` in `D.toPA`. -/
noncomputable def beWR {a b : ℕ}
    (f : BosonExtHom D a b) (r : ℕ) : BosonExtHom D (a + r) (b + r) :=
  let T := D.P
  let ev : T.Hom (a + r) (b + r) := T.atPos 0 f.fst r (by omega) (by omega)
  let odVal : T.Hom (D.k + (a + r)) (b + r) :=
    T.atPos 0 f.snd.val r (by omega) (by omega)
  let odMem : T.comp (T.atPos 0 (D.qP) (a + r) (by omega) (by omega)) odVal = odVal := by
    dsimp only [odVal]
    rw [show T.atPos 0 (D.qP) (a + r) (by omega : 0 + D.k + (a + r) = D.k + (a + r))
          (by omega : 0 + D.k + (a + r) = D.k + (a + r)) =
        T.atPos 0 (T.atPos 0 (D.qP) a (by omega : 0 + D.k + a = D.k + a)
          (by omega : 0 + D.k + a = D.k + a)) r (by omega) (by omega) from by
        rw [T.atPos_atPos, T.atPos_congr_lr (by omega : 0 + 0 = 0) rfl],
      T.atPos_comp, bosonOddHom_abs f.snd]
  (ev, ⟨odVal, odMem⟩)

lemma beWR_fst {a b : ℕ} (f : BosonExtHom D a b) (r : ℕ) :
    (beWR f r).fst = D.P.atPos 0 f.fst r (by omega) (by omega) := by rfl

lemma beWR_snd {a b : ℕ} (f : BosonExtHom D a b) (r : ℕ) :
    (beWR f r).snd.val = D.P.atPos 0 f.snd.val r (by omega) (by omega) := by rfl

/-- Left whiskering `id l ⊗ g` in `D.toPA` (passes boson leg under `l` via `qUnder`). -/
noncomputable def beWL {a b : ℕ}
    (l : ℕ) (g : BosonExtHom D a b) : BosonExtHom D (l + a) (l + b) :=
  let T := D.P
  let ev : T.Hom (l + a) (l + b) := T.atPos l g.fst 0 (by omega) (by omega)
  let odVal : T.Hom (D.k + (l + a)) (l + b) :=
    T.comp (T.atPos 0 (D.qUnder l) a (by omega)
        (by omega : 0 + (l + D.k) + a = l + (D.k + a)))
      (T.atPos l g.snd.val 0 (by omega) (by omega))
  let odMem : T.comp (T.atPos 0 (D.qP) (l + a) (by omega) (by omega)) odVal = odVal := by
    dsimp only [odVal]
    rw [← T.comp_assoc,
      -- `atPos 0 qP (l + a)` as `atPos 0 (atPos 0 qP l) a`
      show T.atPos 0 (D.qP) (l + a) (by omega) (by omega) =
        T.atPos 0 (T.atPos 0 (D.qP) l (by omega : 0 + D.k + l = D.k + l)
          (by omega : 0 + D.k + l = D.k + l)) a (by omega) (by omega) from by
        rw [T.atPos_atPos, T.atPos_congr_lr (by omega : 0 + 0 = 0) rfl],
      T.atPos_comp, D.qUnder_abs_left l,
      ← T.atPos_comp 0 (D.qUnder l) (T.atPos l (D.qP) 0 _ _) a
        (by omega) (by omega : 0 + (l + D.k) + a = l + (D.k + a)) (by omega),
      T.atPos_atPos, T.atPos_congr_lr (by omega : 0 + l = l) (by omega : 0 + a = a),
      T.comp_assoc,
      -- `atPos l qP a` as `atPos l (atPos 0 qP a) 0`
      show T.atPos l (D.qP) a (by omega) (by omega) =
        T.atPos l (T.atPos 0 (D.qP) a (by omega : 0 + D.k + a = D.k + a)
          (by omega : 0 + D.k + a = D.k + a)) 0 (by omega) (by omega) from by
        rw [T.atPos_atPos, T.atPos_congr_lr (by omega : l + 0 = l) (by omega : a + 0 = a)],
      T.atPos_comp, bosonOddHom_abs g.snd]
  (ev, ⟨odVal, odMem⟩)

lemma beWL_fst {a b : ℕ} (l : ℕ) (g : BosonExtHom D a b) :
    (beWL l g).fst = D.P.atPos l g.fst 0 (by omega) (by omega) := by rfl

lemma beWL_snd {a b : ℕ} (l : ℕ) (g : BosonExtHom D a b) :
    (beWL l g).snd.val =
      D.P.comp (D.P.atPos 0 (D.qUnder l) a (by omega)
          (by omega : 0 + (l + D.k) + a = l + (D.k + a)))
        (D.P.atPos l g.snd.val 0 (by omega) (by omega)) := by rfl

/-- Tensor product in `D.toPA`, defined via whiskering. -/
noncomputable def beTensor {a₁ b₁ a₂ b₂ : ℕ}
    (f : BosonExtHom D a₁ b₁) (g : BosonExtHom D a₂ b₂) : BosonExtHom D (a₁ + a₂) (b₁ + b₂) :=
  beComp (beWR f a₂) (beWL b₁ g)

lemma beTensor_def {a₁ b₁ a₂ b₂ : ℕ}
    (f : BosonExtHom D a₁ b₁) (g : BosonExtHom D a₂ b₂) :
    beTensor f g = beComp (beWR f a₂) (beWL b₁ g) := by rfl

/-- Identity morphism in `D.toPA`. -/
noncomputable def beId (D : BosonExtData) (a : ℕ) : BosonExtHom D a a :=
  (D.P.id a, 0)

lemma beId_fst (a : ℕ) : (beId D a).fst = D.P.id a := by rfl

lemma beId_snd (a : ℕ) : (beId D a).snd.val = 0 := by rfl

/-- Even embedding of `D.P.Hom a b` into `BosonExtHom D a b`. -/
noncomputable def beOfEven {a b : ℕ} (f : D.P.Hom a b) : BosonExtHom D a b :=
  (f, 0)

lemma beOfEven_fst {a b : ℕ} (f : D.P.Hom a b) : (beOfEven (D := D) f).fst = f := by rfl

lemma beOfEven_snd {a b : ℕ} (f : D.P.Hom a b) : (beOfEven (D := D) f).snd.val = 0 := by rfl

lemma beId_eq_ofEven (D : BosonExtData) (a : ℕ) : beId D a = beOfEven (D.P.id a) := by rfl

lemma beOfEven_add {a b : ℕ} (f g : D.P.Hom a b) :
    beOfEven (D := D) (f + g) = beOfEven f + beOfEven g :=
  beHom_ext rfl (add_zero (0 : D.P.Hom (D.k + a) b)).symm

lemma beOfEven_smul {a b : ℕ} (c : ℂ) (f : D.P.Hom a b) :
    beOfEven (D := D) (c • f) = c • beOfEven f :=
  beHom_ext rfl (smul_zero c).symm

/-! ### Part 2: Linearity, associativity, and whiskering laws -/

lemma beComp_zero_left {a b c : ℕ} (g : BosonExtHom D b c) :
    beComp (0 : BosonExtHom D a b) g = 0 := by
  apply beHom_ext <;>
    simp [beComp, D.P.comp_zero_left, D.P.comp_zero_right]

lemma beComp_zero_right {a b c : ℕ} (f : BosonExtHom D a b) :
    beComp f (0 : BosonExtHom D b c) = 0 := by
  apply beHom_ext <;>
    simp [beComp, D.P.comp_zero_right]

lemma beComp_add_left {a b c : ℕ} (f₁ f₂ : BosonExtHom D a b) (g : BosonExtHom D b c) :
    beComp (f₁ + f₂) g = beComp f₁ g + beComp f₂ g := by
  apply beHom_ext
  · dsimp only [beComp]
    rw [Prod.fst_add, Prod.fst_add, Prod.snd_add, Submodule.coe_add]
    simp only [D.P.comp_add_left, D.P.atPos_add, D.P.comp_add_right, smul_add]
    abel
  · dsimp only [beComp]
    rw [Prod.snd_add, Submodule.coe_add, Prod.fst_add, Prod.snd_add, Submodule.coe_add]
    simp only [D.P.atPos_add, D.P.comp_add_left]; abel

lemma beComp_add_right {a b c : ℕ} (f : BosonExtHom D a b) (g₁ g₂ : BosonExtHom D b c) :
    beComp f (g₁ + g₂) = beComp f g₁ + beComp f g₂ := by
  apply beHom_ext
  · dsimp only [beComp]
    rw [Prod.fst_add, Prod.fst_add, Prod.snd_add, Submodule.coe_add]
    simp only [D.P.comp_add_right, smul_add]; abel
  · dsimp only [beComp]
    rw [Prod.snd_add, Submodule.coe_add, Prod.fst_add, Prod.snd_add, Submodule.coe_add]
    simp only [D.P.comp_add_right]; abel

lemma beComp_smul_left {a b c : ℕ} (r : ℂ) (f : BosonExtHom D a b) (g : BosonExtHom D b c) :
    beComp (r • f) g = r • beComp f g := by
  apply beHom_ext
  · dsimp only [beComp]
    rw [Prod.smul_fst, Prod.smul_fst, Prod.smul_snd, Submodule.coe_smul]
    simp only [D.P.comp_smul_left, D.P.atPos_smul, D.P.comp_smul_right, smul_add, smul_comm r]
  · dsimp only [beComp]
    rw [Prod.smul_snd, Submodule.coe_smul, Prod.smul_fst, Prod.smul_snd, Submodule.coe_smul]
    simp only [D.P.atPos_smul, D.P.comp_smul_left, smul_add]

lemma beComp_smul_right {a b c : ℕ} (r : ℂ)
    (f : BosonExtHom D a b) (g : BosonExtHom D b c) :
    beComp f (r • g) = r • beComp f g := by
  apply beHom_ext
  · dsimp only [beComp]
    rw [Prod.smul_fst, Prod.smul_fst, Prod.smul_snd, Submodule.coe_smul]
    simp only [D.P.comp_smul_right, smul_add, smul_comm r]
  · dsimp only [beComp]
    rw [Prod.smul_snd, Submodule.coe_smul, Prod.smul_fst, Prod.smul_snd, Submodule.coe_smul]
    simp only [D.P.comp_smul_right, smul_add]

lemma beWR_zero {a b : ℕ} (r : ℕ) :
    beWR (0 : BosonExtHom D a b) r = 0 := by
  apply beHom_ext <;> simp [beWR]

lemma beWR_add {a b : ℕ} (f₁ f₂ : BosonExtHom D a b) (r : ℕ) :
    beWR (f₁ + f₂) r = beWR f₁ r + beWR f₂ r := by
  apply beHom_ext <;> simp [beWR]

lemma beWR_smul {a b : ℕ} (c : ℂ) (f : BosonExtHom D a b) (r : ℕ) :
    beWR (c • f) r = c • beWR f r := by
  apply beHom_ext <;> simp [beWR]

lemma beWL_zero {a b : ℕ} (l : ℕ) :
    beWL l (0 : BosonExtHom D a b) = 0 := by
  apply beHom_ext <;> simp [beWL, D.P.comp_zero_right]

lemma beWL_add {a b : ℕ} (l : ℕ) (g₁ g₂ : BosonExtHom D a b) :
    beWL l (g₁ + g₂) = beWL l g₁ + beWL l g₂ := by
  apply beHom_ext <;> simp [beWL, D.P.comp_add_right]

lemma beWL_smul {a b : ℕ} (l : ℕ) (c : ℂ) (g : BosonExtHom D a b) :
    beWL l (c • g) = c • beWL l g := by
  apply beHom_ext <;> simp [beWL, D.P.comp_smul_right]

lemma beId_comp {a b : ℕ} (f : BosonExtHom D a b) :
    beComp (beId D a) f = f := by
  apply beHom_ext <;>
    simp [beComp, beId, D.P.id_comp, D.P.comp_zero_left, D.P.comp_zero_right]

lemma beComp_id {a b : ℕ} (f : BosonExtHom D a b) :
    beComp f (beId D b) = f := by
  apply beHom_ext <;>
    simp [beComp, beId, D.P.comp_id, D.P.comp_zero_right]

private lemma beComp_assoc_odd_triple {a b c d : ℕ}
    (f : BosonExtHom D a b) (g : BosonExtHom D b c) (h : BosonExtHom D c d) :
    D.P.comp (D.P.atPos D.k (D.P.comp (D.P.atPos 0 (D.qBosonCup) a (by omega : 0 + 0 + a = a)
        (by omega : 0 + (D.k + D.k) + a = D.k + (D.k + a)))
        (D.P.comp (D.P.atPos D.k f.snd.val 0 (by omega) (by omega)) g.snd.val)) 0
        (by omega : D.k + a + 0 = D.k + a) (by omega : D.k + c + 0 = D.k + c))
      h.snd.val =
      D.P.comp f.snd.val (D.P.comp (D.P.atPos 0 (D.qBosonCup) b (by omega)
        (by omega : 0 + (D.k + D.k) + b = D.k + (D.k + b)))
        (D.P.comp (D.P.atPos D.k g.snd.val 0 (by omega) (by omega)) h.snd.val)) := by
  let T := D.P
  set k := D.k
  rw [← T.atPos_comp k (T.atPos 0 (D.qBosonCup) a _ _) _ 0
      (by omega) (by omega : k + (k + (k + a)) + 0 = k + (k + k) + a) (by omega),
    ← T.atPos_comp k (T.atPos k f.snd.val 0 _ _) g.snd.val 0
      (by omega) (by omega : k + (k + b) + 0 = k + (k + b)) (by omega),
    T.atPos_atPos, T.atPos_atPos,
    T.atPos_congr_lr (by omega : k + 0 = k) (by omega : a + 0 = a),
    T.atPos_congr_lr (by omega : k + k = k + k) (by omega : 0 + 0 = 0)]
  have hcomm_p_g : T.comp (T.atPos 0 (D.qP) (k + b) (by omega : 0 + k + (k + b) = k + (k + b))
        (by omega : 0 + k + (k + b) = k + (k + b)))
      (T.atPos k g.snd.val 0 (by omega) (by omega : k + c + 0 = k + c)) =
      T.comp (T.atPos k g.snd.val 0 (by omega) (by omega : k + c + 0 = k + c))
        (T.atPos 0 (D.qP) c (by omega) (by omega)) := by
    have hc := T.atPos_comm 0 (D.qP) 0 g.snd.val 0
      (by omega : 0 + k + (0 + (k + b) + 0) = k + (k + b))
      (by omega : 0 + k + (0 + (k + b) + 0) = k + (k + b))
      (by omega : 0 + k + 0 + c + 0 = k + c)
      (by omega : 0 + k + 0 + c + 0 = k + c)
    rw [T.atPos_congr_lr rfl (by omega : 0 + (k + b) + 0 = k + b),
      T.atPos_congr_lr (by omega : 0 + k + 0 = k) rfl,
      T.atPos_congr_lr rfl (by omega : 0 + c + 0 = c)] at hc
    exact hc
  have hcomm_p_f : T.comp (T.atPos 0 (D.qP) (k + (k + a))
        (by omega : 0 + k + (k + (k + a)) = k + (k + k) + a)
        (by omega : 0 + k + (k + (k + a)) = k + (k + k) + a))
      (T.atPos (k + k) f.snd.val 0 (by omega) (by omega : (k + k) + b + 0 = k + (k + b))) =
      T.comp (T.atPos (k + k) f.snd.val 0 (by omega) (by omega : (k + k) + b + 0 = k + (k + b)))
        (T.atPos 0 (D.qP) (k + b) (by omega) (by omega)) := by
    have hc := T.atPos_comm 0 (D.qP) k f.snd.val 0
      (by omega : 0 + k + (k + (k + a) + 0) = k + (k + k) + a)
      (by omega : 0 + k + (k + (k + a) + 0) = k + (k + k) + a)
      (by omega : 0 + k + k + b + 0 = k + (k + b))
      (by omega : 0 + k + k + b + 0 = k + (k + b))
    rw [T.atPos_congr_lr rfl (by omega : k + (k + a) + 0 = k + (k + a)),
      T.atPos_congr_lr (by omega : 0 + k + k = k + k) rfl,
      T.atPos_congr_lr rfl (by omega : k + b + 0 = k + b)] at hc
    exact hc
  have hcomm_p_cup : T.comp (T.atPos 0 (D.qP) a (by omega : 0 + k + a = k + a)
        (by omega : 0 + k + a = k + a))
      (T.atPos k (D.qBosonCup) a (by omega) (by omega : k + (k + k) + a = k + (k + k) + a)) =
      T.comp (T.atPos k (D.qBosonCup) a (by omega)
          (by omega : k + (k + k) + a = k + (k + k) + a))
        (T.atPos 0 (D.qP) (k + (k + a)) (by omega) (by omega)) := by
    have hc := T.atPos_comm 0 (D.qP) 0 (D.qBosonCup) a
      (by omega : 0 + k + (0 + 0 + a) = k + a)
      (by omega : 0 + k + (0 + 0 + a) = k + a)
      (by omega : 0 + k + 0 + (k + k) + a = k + (k + k) + a)
      (by omega : 0 + k + 0 + (k + k) + a = k + (k + k) + a)
    rw [T.atPos_congr_lr rfl (by omega : 0 + 0 + a = a),
      T.atPos_congr_lr (by omega : 0 + k + 0 = k) rfl,
      T.atPos_congr_lr rfl (by omega : 0 + (k + k) + a = k + (k + a))] at hc
    exact hc
  have hreassoc : T.comp (T.atPos 0 (D.qP) a (by omega : 0 + k + a = k + a)
        (by omega : 0 + k + a = k + a))
      (T.atPos k (D.qBosonCup) a (by omega) (by omega : k + (k + k) + a = k + (k + k) + a)) =
      T.comp (T.atPos 0 (D.qP) a (by omega : 0 + k + a = k + a)
          (by omega : 0 + k + a = k + a))
        (T.atPos 0 (D.qBosonCup) (k + a) (by omega)
          (by omega : 0 + (k + k) + (k + a) = k + (k + k) + a)) := by
    have hr := congrArg (fun u ↦ T.atPos 0 u a (by omega : 0 + k + a = k + a)
      (by omega : 0 + (k + (k + k)) + a = k + (k + k) + a)) (D.qBoson_reassoc)
    rw [← T.atPos_comp 0 (D.qP) (T.atPos k (D.qBosonCup) 0 _ _) a
        (by omega) (by omega : 0 + k + a = k + a) (by omega),
      ← T.atPos_comp 0 (D.qP) (T.atPos 0 (D.qBosonCup) k _ _) a
        (by omega) (by omega : 0 + k + a = k + a) (by omega),
      T.atPos_atPos, T.atPos_atPos,
      T.atPos_congr_lr (by omega : 0 + k = k) (by omega : 0 + a = a),
      T.atPos_congr_lr (by omega : 0 + 0 = 0) (by omega : k + a = k + a)] at hr
    exact hr
  have hcomm_cup_f : T.comp (T.atPos 0 (D.qBosonCup) (k + a) (by omega)
        (by omega : 0 + (k + k) + (k + a) = k + (k + k) + a))
      (T.atPos (k + k) f.snd.val 0 (by omega) (by omega)) =
      T.comp f.snd.val (T.atPos 0 (D.qBosonCup) b (by omega)
        (by omega : 0 + (k + k) + b = k + (k + b))) := by
    have hc := T.atPos_comm 0 (D.qBosonCup) 0 f.snd.val 0
      (by omega : 0 + 0 + (0 + (k + a) + 0) = k + a)
      (by omega : 0 + (k + k) + (0 + (k + a) + 0) = k + (k + k) + a)
      (by omega : 0 + 0 + 0 + b + 0 = b)
      (by omega : 0 + (k + k) + 0 + b + 0 = k + (k + b))
    rw [T.atPos_congr_lr rfl (by omega : 0 + (k + a) + 0 = k + a),
      T.atPos_congr_lr (by omega : 0 + (k + k) + 0 = k + k) rfl,
      T.atPos_congr_lr (by omega : 0 + 0 + 0 = 0) rfl,
      T.atPos_congr_lr rfl (by omega : 0 + b + 0 = b), T.atPos_zero_zero] at hc
    exact hc
  conv_lhs => rw [← bosonOddHom_abs h.snd]
  rw [T.comp_assoc (T.atPos k (D.qBosonCup) a _ _),
    T.comp_assoc (T.atPos (k + k) f.snd.val 0 _ _),
    ← T.comp_assoc (T.atPos k g.snd.val 0 _ _), ← hcomm_p_g,
    T.comp_assoc (T.atPos 0 (D.qP) (k + b) _ _),
    ← T.comp_assoc (T.atPos (k + k) f.snd.val 0 _ _), ← hcomm_p_f,
    T.comp_assoc (T.atPos 0 (D.qP) (k + (k + a)) _ _),
    ← T.comp_assoc (T.atPos k (D.qBosonCup) a _ _), ← hcomm_p_cup, hreassoc,
    T.comp_assoc (T.atPos 0 (D.qP) a _ _),
    ← T.comp_assoc (T.atPos 0 (D.qBosonCup) (k + a) _ _), hcomm_cup_f,
    T.comp_assoc f.snd.val,
    ← T.comp_assoc (T.atPos 0 (D.qP) a _ _) f.snd.val, bosonOddHom_abs f.snd]

lemma beComp_assoc {a b c d : ℕ}
    (f : BosonExtHom D a b) (g : BosonExtHom D b c) (h : BosonExtHom D c d) :
    beComp (beComp f g) h = beComp f (beComp g h) := by
  let T := D.P
  set k := D.k
  apply beHom_ext
  · dsimp only [beComp]
    simp only [D.P.comp_add_left, D.P.comp_add_right, D.P.atPos_add,
      D.P.comp_smul_left, D.P.comp_smul_right, smul_add, D.P.comp_assoc]
    have h011 : T.comp (T.atPos 0 (D.qBosonCup) a (by omega : 0 + 0 + a = a)
          (by omega : 0 + (k + k) + a = k + (k + a)))
        (T.comp (T.atPos k (T.comp (T.atPos k f.fst 0 (by omega : k + a + 0 = k + a)
            (by omega : k + b + 0 = k + b)) g.snd.val) 0
            (by omega : k + (k + a) + 0 = k + (k + a)) (by omega : k + c + 0 = k + c)) h.snd.val) =
        T.comp f.fst (T.comp (T.atPos 0 (D.qBosonCup) b (by omega)
            (by omega : 0 + (k + k) + b = k + (k + b)))
          (T.comp (T.atPos k g.snd.val 0 (by omega) (by omega)) h.snd.val)) := by
      rw [← T.atPos_comp k (T.atPos k f.fst 0 (by omega : k + a + 0 = k + a)
            (by omega : k + b + 0 = k + b)) g.snd.val 0
          (by omega) (by omega : k + (k + b) + 0 = k + (k + b)) (by omega),
        T.atPos_atPos, T.atPos_congr_lr (by omega : k + k = k + k) (by omega : 0 + 0 = 0),
        ← T.comp_assoc (T.atPos 0 (D.qBosonCup) a _ _)]
      have hcomm := T.atPos_comm 0 (D.qBosonCup) 0 f.fst 0
        (by omega : 0 + 0 + (0 + a + 0) = a)
        (by omega : 0 + (k + k) + (0 + a + 0) = k + (k + a))
        (by omega : 0 + 0 + 0 + b + 0 = b)
        (by omega : 0 + (k + k) + 0 + b + 0 = k + (k + b))
      rw [T.atPos_congr_lr rfl (by omega : 0 + a + 0 = a),
        T.atPos_congr_lr (by omega : 0 + (k + k) + 0 = k + k) rfl,
        T.atPos_congr_lr (by omega : 0 + 0 + 0 = 0) rfl,
        T.atPos_congr_lr rfl (by omega : 0 + b + 0 = b), T.atPos_zero_zero] at hcomm
      rw [← T.comp_assoc (T.atPos 0 (D.qBosonCup) a _ _), hcomm, T.comp_assoc f.fst, T.comp_assoc,
        T.comp_assoc]
    have h101 :
        T.comp (T.atPos k (T.comp f.snd.val g.fst) 0 (by omega : k + (k + a) + 0 = k + (k + a))
          (by omega : k + c + 0 = k + c)) h.snd.val =
        T.comp (T.atPos k f.snd.val 0 (by omega) (by omega : k + b + 0 = k + b))
          (T.comp (T.atPos k g.fst 0 (by omega) (by omega)) h.snd.val) := by
      rw [← T.atPos_comp k f.snd.val g.fst 0 (by omega) (by omega : k + b + 0 = k + b) (by omega),
        T.comp_assoc]
    rw [h011, h101]; abel
  · dsimp only [beComp]
    simp only [D.P.atPos_add, D.P.atPos_smul, D.P.comp_add_left,
      D.P.comp_add_right, D.P.comp_smul_left, D.P.comp_smul_right,
      D.P.comp_assoc]
    have h001 : T.comp (T.atPos k (T.comp f.fst g.fst) 0 (by omega : k + a + 0 = k + a)
          (by omega : k + c + 0 = k + c)) h.snd.val =
        T.comp (T.atPos k f.fst 0 (by omega) (by omega : k + b + 0 = k + b))
          (T.comp (T.atPos k g.fst 0 (by omega) (by omega)) h.snd.val) := by
      rw [← T.atPos_comp k f.fst g.fst 0 (by omega) (by omega : k + b + 0 = k + b) (by omega),
        T.comp_assoc]
    rw [h001, beComp_assoc_odd_triple f g h]; abel

lemma beWR_id {a r : ℕ} :
    beWR (beId D a) r = beId D (a + r) := by
  apply beHom_ext <;> simp [beWR, beId]

lemma beWL_id {l a : ℕ} :
    beWL l (beId D a) = beId D (l + a) := by
  apply beHom_ext <;> simp [beWL, beId, D.P.comp_zero_right]

lemma beWR_zero_r {a b : ℕ} (f : BosonExtHom D a b) :
    beWR f 0 = f := by
  apply beHom_ext <;> simp [beWR]

lemma beWL_zero_l {a b : ℕ} (g : BosonExtHom D a b) :
    beCast (Nat.zero_add a) (Nat.zero_add b) (beWL 0 g) = g := by
  let T := D.P
  apply beHom_ext
  · rw [beCast_fst]; dsimp only [beWL]; rw [T.castHom_atPos, T.atPos_zero_zero]
  · rw [beCast_snd]; dsimp only [beWL, T]
    rw [D.qUnder_zero, D.P.atPos_castHom, D.P.atPos_id_cast,
      D.P.castHom_comp_mid (by omega : D.k + (0 + a) = 0 + (D.k + a)),
      D.P.id_comp, D.P.castHom_trans,
      D.P.castHom_atPos, D.P.atPos_zero_zero]

lemma beWR_comp {a b c : ℕ}
    (f : BosonExtHom D a b) (g : BosonExtHom D b c) (r : ℕ) :
    beWR (beComp f g) r =
      beComp (beWR f r) (beWR g r) := by
  let T := D.P
  set k := D.k
  apply beHom_ext
  · dsimp only [beWR, beComp]
    rw [T.atPos_add, T.atPos_smul,
      ← T.atPos_comp 0 f.fst g.fst r (by omega) (by omega : 0 + b + r = b + r) (by omega),
      ← T.atPos_comp 0 (T.atPos 0 (D.qBosonCup) a _ _) _ r
        (by omega) (by omega : 0 + (k + (k + a)) + r = k + (k + (a + r))) (by omega),
      ← T.atPos_comp 0 (T.atPos k f.snd.val 0 _ _) g.snd.val r
        (by omega) (by omega : 0 + (k + b) + r = k + (b + r)) (by omega),
      T.atPos_atPos, T.atPos_atPos, T.atPos_atPos,
      T.atPos_congr_lr (by omega : 0 + 0 = 0) (by omega : a + r = a + r),
      T.atPos_congr_lr (by omega : 0 + k = k) (by omega : 0 + r = r),
      T.atPos_congr_lr (by omega : k + 0 = k) (by omega : r + 0 = r)]
  · dsimp only [beWR, beComp]
    rw [T.atPos_add,
      ← T.atPos_comp 0 (T.atPos k f.fst 0 _ _) g.snd.val r
        (by omega) (by omega : 0 + (k + b) + r = k + (b + r)) (by omega),
      ← T.atPos_comp 0 f.snd.val g.fst r (by omega) (by omega : 0 + b + r = b + r) (by omega),
      T.atPos_atPos, T.atPos_atPos,
      T.atPos_congr_lr (by omega : 0 + k = k) (by omega : 0 + r = r),
      T.atPos_congr_lr (by omega : k + 0 = k) (by omega : r + 0 = r)]

lemma beWL_comp {a b c : ℕ}
    (l : ℕ) (f : BosonExtHom D a b) (g : BosonExtHom D b c) :
    beWL l (beComp f g) =
      beComp (beWL l f) (beWL l g) := by
  let T := D.P
  set k := D.k
  apply beHom_ext
  · dsimp only [beWL, beComp]
    rw [T.atPos_add, T.atPos_smul,
      ← T.atPos_comp l f.fst g.fst 0 (by omega) (by omega : l + b + 0 = l + b) (by omega)]
    congr 2
    rw [← T.atPos_comp l (T.atPos 0 (D.qBosonCup) a _ _) _ 0
        (by omega) (by omega : l + (k + (k + a)) + 0 = l + (k + (k + a))) (by omega),
      ← T.atPos_comp l (T.atPos k f.snd.val 0 _ _) g.snd.val 0
        (by omega) (by omega : l + (k + b) + 0 = l + (k + b)) (by omega),
      T.atPos_atPos, T.atPos_atPos,
      T.atPos_congr_lr (by omega : l + 0 = l) (by omega : a + 0 = a),
      T.atPos_congr_lr (by omega : l + k = l + k) (by omega : 0 + 0 = 0)]
    rw [← T.atPos_comp k (T.atPos 0 (D.qUnder l) a _ _) (T.atPos l f.snd.val 0 _ _) 0
        (by omega) (by omega : k + (l + (k + a)) + 0 = (k + l) + (k + a)) (by omega),
      T.atPos_atPos, T.atPos_atPos,
      T.atPos_congr_lr (by omega : k + 0 = k) (by omega : a + 0 = a),
      T.atPos_congr_lr (by omega : k + l = k + l) (by omega : 0 + 0 = 0)]
    have hcomm : T.comp (T.atPos (k + l) f.snd.val 0
          (by omega : (k + l) + (k + a) + 0 = (k + l) + (k + a))
          (by omega : (k + l) + b + 0 = k + (l + b)))
        (T.atPos 0 (D.qUnder l) b (by omega) (by omega : 0 + (l + k) + b = l + (k + b))) =
        T.comp (T.atPos 0 (D.qUnder l) (k + a) (by omega)
            (by omega : 0 + (l + k) + (k + a) = l + (k + (k + a))))
          (T.atPos (l + k) f.snd.val 0 (by omega) (by omega)) := by
      have hc := T.atPos_comm 0 (D.qUnder l) 0 f.snd.val 0
        (by omega : 0 + (k + l) + (0 + (k + a) + 0) = (k + l) + (k + a))
        (by omega : 0 + (l + k) + (0 + (k + a) + 0) = l + (k + (k + a)))
        (by omega : 0 + (k + l) + 0 + b + 0 = k + (l + b))
        (by omega : 0 + (l + k) + 0 + b + 0 = l + (k + b))
      rw [T.atPos_congr_lr rfl (by omega : 0 + (k + a) + 0 = k + a),
        T.atPos_congr_lr (by omega : 0 + (l + k) + 0 = l + k) rfl,
        T.atPos_congr_lr (by omega : 0 + (k + l) + 0 = k + l) rfl,
        T.atPos_congr_lr rfl (by omega : 0 + b + 0 = b)] at hc
      exact hc.symm
    have hpass : T.comp (T.atPos 0 (D.qBosonCup) (l + a) (by omega : 0 + 0 + (l + a) = l + a)
          (by omega : 0 + (k + k) + (l + a) = k + (k + (l + a))))
        (T.comp (T.atPos k (D.qUnder l) a (by omega)
            (by omega : k + (l + k) + a = (k + l) + (k + a)))
          (T.atPos 0 (D.qUnder l) (k + a) (by omega)
            (by omega : 0 + (l + k) + (k + a) = l + (k + (k + a))))) =
        T.atPos l (D.qBosonCup) a (by omega)
          (by omega : l + (k + k) + a = l + (k + (k + a))) := by
      have hp := congrArg (fun u ↦ T.atPos 0 u a (by omega : 0 + l + a = l + a)
        (by omega : 0 + (l + (k + k)) + a = l + (k + (k + a)))) (D.qBosonCup_pass_under l)
      rw [← T.atPos_comp 0 (T.atPos 0 (D.qBosonCup) l _ _) _ a
          (by omega) (by omega : 0 + (k + (k + l)) + a = k + (k + (l + a))) (by omega),
        ← T.atPos_comp 0 (T.atPos k (D.qUnder l) 0 _ _) (T.atPos 0 (D.qUnder l) k _ _) a
          (by omega) (by omega : 0 + ((k + l) + k) + a = (k + l) + (k + a)) (by omega),
        T.atPos_atPos, T.atPos_atPos, T.atPos_atPos, T.atPos_atPos,
        T.atPos_congr_lr (by omega : 0 + 0 = 0) (by omega : l + a = l + a),
        T.atPos_congr_lr (by omega : 0 + k = k) (by omega : 0 + a = a),
        T.atPos_congr_lr (by omega : 0 + 0 = 0) (by omega : k + a = k + a),
        T.atPos_congr_lr (by omega : 0 + l = l) (by omega : 0 + a = a)] at hp
      exact hp
    rw [T.comp_assoc (T.atPos k (D.qUnder l) a _ _),
      ← T.comp_assoc (T.atPos (k + l) f.snd.val 0 _ _), hcomm,
      T.comp_assoc (T.atPos 0 (D.qUnder l) (k + a) _ _),
      ← T.comp_assoc (T.atPos k (D.qUnder l) a _ _) (T.atPos 0 (D.qUnder l) (k + a) _ _),
      ← D.P.comp_assoc (D.P.atPos 0 (D.qBosonCup) (l + a) _ _), hpass]
  · dsimp only [beWL, beComp]
    rw [T.atPos_add, T.comp_add_right,
      ← T.atPos_comp l (T.atPos k f.fst 0 _ _) g.snd.val 0
        (by omega) (by omega : l + (k + b) + 0 = l + (k + b)) (by omega),
      ← T.atPos_comp l f.snd.val g.fst 0
        (by omega) (by omega : l + b + 0 = l + b) (by omega),
      T.atPos_atPos, T.atPos_atPos,
      T.atPos_congr_lr (by omega : l + k = l + k) (by omega : 0 + 0 = 0),
      T.atPos_congr_lr (by omega : k + l = k + l) (by omega : 0 + 0 = 0),
      T.comp_assoc (T.atPos 0 (D.qUnder l) a _ _)]
    congr 1
    have hc := T.atPos_comm 0 (D.qUnder l) 0 f.fst 0
      (by omega : 0 + (k + l) + (0 + a + 0) = k + (l + a))
      (by omega : 0 + (l + k) + (0 + a + 0) = l + (k + a))
      (by omega : 0 + (k + l) + 0 + b + 0 = k + (l + b))
      (by omega : 0 + (l + k) + 0 + b + 0 = l + (k + b))
    rw [T.atPos_congr_lr rfl (by omega : 0 + a + 0 = a),
      T.atPos_congr_lr (by omega : 0 + (l + k) + 0 = l + k) rfl,
      T.atPos_congr_lr (by omega : 0 + (k + l) + 0 = k + l) rfl,
      T.atPos_congr_lr rfl (by omega : 0 + b + 0 = b)] at hc
    rw [← T.comp_assoc, ← T.comp_assoc, hc]

private lemma beW_comm_fst_odd {a₁ b₁ a₂ b₂ : ℕ}
    (f : BosonExtHom D a₁ b₁) (g : BosonExtHom D a₂ b₂) :
    D.P.comp (D.P.atPos 0 (D.qBosonCup) (a₁ + a₂) (by omega : 0 + 0 + (a₁ + a₂) = a₁ + a₂)
        (by omega : 0 + (D.k + D.k) + (a₁ + a₂) = D.k + (D.k + (a₁ + a₂))))
      (D.P.comp (D.P.atPos D.k (D.P.atPos 0 f.snd.val a₂
            (by omega : 0 + (D.k + a₁) + a₂ = D.k + (a₁ + a₂))
            (by omega : 0 + b₁ + a₂ = b₁ + a₂)) 0
          (by omega) (by omega : D.k + (b₁ + a₂) + 0 = D.k + (b₁ + a₂)))
        (D.P.comp (D.P.atPos 0 (D.qUnder b₁) a₂ (by omega)
            (by omega : 0 + (b₁ + D.k) + a₂ = b₁ + (D.k + a₂)))
          (D.P.atPos b₁ g.snd.val 0 (by omega) (by omega : b₁ + b₂ + 0 = b₁ + b₂)))) =
    D.P.comp (D.P.atPos 0 (D.qBosonCup) (a₁ + a₂) (by omega : 0 + 0 + (a₁ + a₂) = a₁ + a₂)
        (by omega : 0 + (D.k + D.k) + (a₁ + a₂) = D.k + (D.k + (a₁ + a₂))))
      (D.P.comp (D.P.atPos D.k (D.P.comp (D.P.atPos 0 (D.qUnder a₁) a₂
              (by omega : 0 + (D.k + a₁) + a₂ = D.k + (a₁ + a₂))
              (by omega : 0 + (a₁ + D.k) + a₂ = a₁ + (D.k + a₂)))
            (D.P.atPos a₁ g.snd.val 0 (by omega) (by omega : a₁ + b₂ + 0 = a₁ + b₂))) 0
          (by omega) (by omega : D.k + (a₁ + b₂) + 0 = D.k + (a₁ + b₂)))
        (D.P.atPos 0 f.snd.val b₂ (by omega) (by omega : 0 + b₁ + b₂ = b₁ + b₂))) := by
  let T := D.P
  set k := D.k
  rw [T.atPos_atPos, T.atPos_congr_lr (by omega : k + 0 = k) (by omega : a₂ + 0 = a₂),
    ← T.atPos_comp k (T.atPos 0 (D.qUnder a₁) a₂ _ _) (T.atPos a₁ g.snd.val 0 _ _) 0
      (by omega) (by omega : k + (a₁ + (k + a₂)) + 0 = (k + a₁) + (k + a₂)) (by omega),
    T.atPos_atPos, T.atPos_atPos,
    T.atPos_congr_lr (by omega : k + 0 = k) (by omega : a₂ + 0 = a₂),
    T.atPos_congr_lr (by omega : k + a₁ = k + a₁) (by omega : 0 + 0 = 0)]
  have hnat :
      T.comp (T.atPos k f.snd.val a₂ (by omega : k + (k + a₁) + a₂ = k + (k + (a₁ + a₂)))
        (by omega : k + b₁ + a₂ = k + (b₁ + a₂)))
      (T.atPos 0 (D.qUnder b₁) a₂ (by omega)
        (by omega : 0 + (b₁ + k) + a₂ = b₁ + (k + a₂))) =
      T.comp (T.atPos 0 (D.qUnder (k + a₁)) a₂ (by omega)
        (by omega : 0 + ((k + a₁) + k) + a₂ = (k + a₁) + (k + a₂)))
        (T.atPos 0 f.snd.val (k + a₂) (by omega) (by omega)) := by
    have h := congrArg (fun u ↦ T.atPos 0 u a₂
      (by omega : 0 + (k + (k + a₁)) + a₂ = k + (k + (a₁ + a₂)))
      (by omega : 0 + (b₁ + k) + a₂ = b₁ + (k + a₂))) (D.qUnder_natural f.snd.val)
    rw [← T.atPos_comp 0 (T.atPos k f.snd.val 0 _ _) (D.qUnder b₁) a₂
        (by omega) (by omega : 0 + (k + b₁) + a₂ = k + (b₁ + a₂)) (by omega),
      ← T.atPos_comp 0 (D.qUnder (k + a₁)) (T.atPos 0 f.snd.val k _ _) a₂
        (by omega) (by omega : 0 + ((k + a₁) + k) + a₂ = (k + a₁) + (k + a₂)) (by omega),
      T.atPos_atPos, T.atPos_atPos,
      T.atPos_congr_lr (by omega : 0 + k = k) (by omega : 0 + a₂ = a₂),
      T.atPos_congr_lr (by omega : 0 + 0 = 0) (by omega : k + a₂ = k + a₂)] at h
    exact h
  have hcomm_fg : T.comp (T.atPos 0 f.snd.val (k + a₂)
        (by omega : 0 + (k + a₁) + (k + a₂) = (k + a₁) + (k + a₂))
        (by omega : 0 + b₁ + (k + a₂) = b₁ + (k + a₂)))
      (T.atPos b₁ g.snd.val 0 (by omega) (by omega : b₁ + b₂ + 0 = b₁ + b₂)) =
      T.comp (T.atPos (k + a₁) g.snd.val 0 (by omega)
          (by omega : (k + a₁) + b₂ + 0 = k + (a₁ + b₂)))
        (T.atPos 0 f.snd.val b₂ (by omega) (by omega)) := by
    have hc := T.atPos_comm 0 f.snd.val 0 g.snd.val 0
      (by omega : 0 + (k + a₁) + (0 + (k + a₂) + 0) = (k + a₁) + (k + a₂))
      (by omega : 0 + b₁ + (0 + (k + a₂) + 0) = b₁ + (k + a₂))
      (by omega : 0 + (k + a₁) + 0 + b₂ + 0 = k + (a₁ + b₂))
      (by omega : 0 + b₁ + 0 + b₂ + 0 = b₁ + b₂)
    rw [T.atPos_congr_lr rfl (by omega : 0 + (k + a₂) + 0 = k + a₂),
      T.atPos_congr_lr (by omega : 0 + b₁ + 0 = b₁) rfl,
      T.atPos_congr_lr (by omega : 0 + (k + a₁) + 0 = k + a₁) rfl,
      T.atPos_congr_lr rfl (by omega : 0 + b₂ + 0 = b₂)] at hc
    exact hc
  rw [← T.comp_assoc (T.atPos k f.snd.val a₂ _ _), hnat,
    T.comp_assoc (T.atPos 0 (D.qUnder (k + a₁)) a₂ _ _), hcomm_fg,
    D.qUnder_add k a₁,
    ← T.atPos_comp 0 (T.atPos 0 (D.qUnder k) a₁ _ _) (T.atPos k (D.qUnder a₁) 0 _ _) a₂
      (by omega) (by omega : 0 + (k + (k + a₁)) + a₂ = k + (k + (a₁ + a₂))) (by omega),
    T.atPos_atPos, T.atPos_atPos,
    T.atPos_congr_lr (by omega : 0 + 0 = 0) (by omega : a₁ + a₂ = a₁ + a₂),
    T.atPos_congr_lr (by omega : 0 + k = k) (by omega : 0 + a₂ = a₂),
    T.comp_assoc (T.atPos 0 (D.qUnder k) (a₁ + a₂) _ _),
    ← T.comp_assoc (T.atPos 0 (D.qBosonCup) (a₁ + a₂) _ _),
    T.atPos_comp, D.qBosonCup_comp_qUnder_self, T.comp_assoc]

private lemma beW_comm_snd {a₁ b₁ a₂ b₂ : ℕ}
    (f : BosonExtHom D a₁ b₁) (g : BosonExtHom D a₂ b₂) :
    (beComp (beWR f a₂) (beWL b₁ g)).snd.val =
      (beComp (beWL a₁ g) (beWR f b₂)).snd.val := by
  let T := D.P
  set k := D.k
  dsimp only [beComp, beWR, beWL]
  rw [T.atPos_atPos, T.atPos_atPos,
    T.atPos_congr_lr (by omega : k + 0 = k) (by omega : a₂ + 0 = a₂),
    T.atPos_congr_lr (by omega : k + a₁ = k + a₁) (by omega : 0 + 0 = 0)]
  have h1 : T.comp (T.atPos k f.fst a₂ (by omega : k + a₁ + a₂ = k + (a₁ + a₂))
        (by omega : k + b₁ + a₂ = k + (b₁ + a₂)))
      (T.comp (T.atPos 0 (D.qUnder b₁) a₂ (by omega)
        (by omega : 0 + (b₁ + k) + a₂ = b₁ + (k + a₂)))
        (T.atPos b₁ g.snd.val 0 (by omega) (by omega : b₁ + b₂ + 0 = b₁ + b₂))) =
      T.comp (T.comp (T.atPos 0 (D.qUnder a₁) a₂ (by omega)
        (by omega : 0 + (a₁ + k) + a₂ = a₁ + (k + a₂)))
        (T.atPos a₁ g.snd.val 0 (by omega) (by omega : a₁ + b₂ + 0 = a₁ + b₂)))
        (T.atPos 0 f.fst b₂ (by omega) (by omega)) := by
    have hnat := congrArg (fun u ↦ T.atPos 0 u a₂
      (by omega : 0 + (k + a₁) + a₂ = k + (a₁ + a₂))
      (by omega : 0 + (b₁ + k) + a₂ = b₁ + (k + a₂))) (D.qUnder_natural f.fst)
    rw [← T.atPos_comp 0 (T.atPos k f.fst 0 _ _) (D.qUnder b₁) a₂
        (by omega) (by omega : 0 + (k + b₁) + a₂ = k + (b₁ + a₂)) (by omega),
      ← T.atPos_comp 0 (D.qUnder a₁) (T.atPos 0 f.fst k _ _) a₂
        (by omega) (by omega : 0 + (a₁ + k) + a₂ = a₁ + (k + a₂)) (by omega),
      T.atPos_atPos, T.atPos_atPos,
      T.atPos_congr_lr (by omega : 0 + k = k) (by omega : 0 + a₂ = a₂),
      T.atPos_congr_lr (by omega : 0 + 0 = 0) (by omega : k + a₂ = k + a₂)] at hnat
    have hc := T.atPos_comm 0 f.fst 0 g.snd.val 0
      (by omega : 0 + a₁ + (0 + (k + a₂) + 0) = a₁ + (k + a₂))
      (by omega : 0 + b₁ + (0 + (k + a₂) + 0) = b₁ + (k + a₂))
      (by omega : 0 + a₁ + 0 + b₂ + 0 = a₁ + b₂)
      (by omega : 0 + b₁ + 0 + b₂ + 0 = b₁ + b₂)
    rw [T.atPos_congr_lr rfl (by omega : 0 + (k + a₂) + 0 = k + a₂),
      T.atPos_congr_lr (by omega : 0 + b₁ + 0 = b₁) rfl,
      T.atPos_congr_lr (by omega : 0 + a₁ + 0 = a₁) rfl,
      T.atPos_congr_lr rfl (by omega : 0 + b₂ + 0 = b₂)] at hc
    rw [← T.comp_assoc, hnat, T.comp_assoc, hc, ← T.comp_assoc]
  have h2 : T.comp (T.atPos 0 f.snd.val a₂ (by omega : 0 + (k + a₁) + a₂ = k + (a₁ + a₂))
        (by omega : 0 + b₁ + a₂ = b₁ + a₂))
      (T.atPos b₁ g.fst 0 (by omega) (by omega : b₁ + b₂ + 0 = b₁ + b₂)) =
      T.comp (T.atPos (k + a₁) g.fst 0 (by omega) (by omega : (k + a₁) + b₂ + 0 = k + (a₁ + b₂)))
        (T.atPos 0 f.snd.val b₂ (by omega) (by omega)) := by
    have hc := T.atPos_comm 0 f.snd.val 0 g.fst 0
      (by omega : 0 + (k + a₁) + (0 + a₂ + 0) = k + (a₁ + a₂))
      (by omega : 0 + b₁ + (0 + a₂ + 0) = b₁ + a₂)
      (by omega : 0 + (k + a₁) + 0 + b₂ + 0 = k + (a₁ + b₂))
      (by omega : 0 + b₁ + 0 + b₂ + 0 = b₁ + b₂)
    rw [T.atPos_congr_lr rfl (by omega : 0 + a₂ + 0 = a₂),
      T.atPos_congr_lr (by omega : 0 + b₁ + 0 = b₁) rfl,
      T.atPos_congr_lr (by omega : 0 + (k + a₁) + 0 = k + a₁) rfl,
      T.atPos_congr_lr rfl (by omega : 0 + b₂ + 0 = b₂)] at hc
    exact hc
  rw [h1, h2]; exact add_comm _ _

/-- Core interchange law between right whiskering and left whiskering. -/
lemma beW_comm {a₁ b₁ a₂ b₂ : ℕ}
    (f : BosonExtHom D a₁ b₁) (g : BosonExtHom D a₂ b₂) :
    beComp (beWR f a₂) (beWL b₁ g) =
      beComp (beWL a₁ g) (beWR f b₂) := by
  let T := D.P
  apply beHom_ext
  · dsimp only [beComp, beWR, beWL]
    congr 1
    · have hc := T.atPos_comm 0 f.fst 0 g.fst 0
        (by omega : 0 + a₁ + (0 + a₂ + 0) = a₁ + a₂)
        (by omega : 0 + b₁ + (0 + a₂ + 0) = b₁ + a₂)
        (by omega : 0 + a₁ + 0 + b₂ + 0 = a₁ + b₂)
        (by omega : 0 + b₁ + 0 + b₂ + 0 = b₁ + b₂)
      rw [T.atPos_congr_lr rfl (by omega : 0 + a₂ + 0 = a₂),
        T.atPos_congr_lr (by omega : 0 + b₁ + 0 = b₁) rfl,
        T.atPos_congr_lr (by omega : 0 + a₁ + 0 = a₁) rfl,
        T.atPos_congr_lr rfl (by omega : 0 + b₂ + 0 = b₂)] at hc
      exact hc
    · congr 1
      exact beW_comm_fst_odd f g
  · exact beW_comm_snd f g

lemma beTensor_comp {a₁ b₁ c₁ a₂ b₂ c₂ : ℕ}
    (f₁ : BosonExtHom D a₁ b₁) (g₁ : BosonExtHom D b₁ c₁)
    (f₂ : BosonExtHom D a₂ b₂) (g₂ : BosonExtHom D b₂ c₂) :
    beComp (beTensor f₁ f₂) (beTensor g₁ g₂) =
      beTensor (beComp f₁ g₁) (beComp f₂ g₂) := by
  unfold beTensor
  rw [beComp_assoc, ← beComp_assoc (beWL b₁ f₂),
    ← beW_comm g₁ f₂, beComp_assoc (beWR g₁ a₂),
    ← beComp_assoc (beWR f₁ a₂),
    ← beWR_comp, ← beWL_comp]

lemma beWR_right {a b : ℕ} (f : BosonExtHom D a b) (r₁ r₂ : ℕ) :
    beCast (Nat.add_assoc a r₁ r₂) (Nat.add_assoc b r₁ r₂)
      (beWR (beWR f r₁) r₂) = beWR f (r₁ + r₂) := by
  let T := D.P
  apply beHom_ext
  · rw [beCast_fst]; dsimp only [beWR]
    rw [T.castHom_atPos, T.atPos_atPos, T.atPos_congr_lr (by omega : 0 + 0 = 0) rfl]
  · rw [beCast_snd]; dsimp only [beWR]
    rw [T.castHom_atPos, T.atPos_atPos, T.atPos_congr_lr (by omega : 0 + 0 = 0) rfl]

lemma beWL_left {a b : ℕ} (l₁ l₂ : ℕ) (f : BosonExtHom D a b) :
    beCast (Nat.add_assoc l₁ l₂ a).symm (Nat.add_assoc l₁ l₂ b).symm
      (beWL l₁ (beWL l₂ f)) = beWL (l₁ + l₂) f := by
  let T := D.P
  set k := D.k
  apply beHom_ext
  · rw [beCast_fst]; dsimp only [beWL]
    rw [T.castHom_atPos, T.atPos_atPos, T.atPos_congr_lr rfl (by omega : 0 + 0 = 0)]
  · rw [beCast_snd]; dsimp only [beWL]
    rw [← T.atPos_comp l₁ (T.atPos 0 (D.qUnder l₂) a _ _) (T.atPos l₂ f.snd.val 0 _ _) 0
        (by omega) (by omega : l₁ + (l₂ + (k + a)) + 0 = l₁ + (l₂ + (k + a))) (by omega),
      T.atPos_atPos, T.atPos_atPos,
      T.atPos_congr_lr (by omega : l₁ + 0 = l₁) (by omega : a + 0 = a),
      T.atPos_congr_lr rfl (by omega : 0 + 0 = 0),
      ← T.castHom_comp (hb := (by omega : l₁ + (k + (l₂ + a)) = l₁ + (k + l₂) + a)),
      ← T.castHom_comp (hb := (by omega : l₁ + (l₂ + (k + a)) = (l₁ + l₂) + (k + a))),
      T.castHom_atPos, T.castHom_atPos, T.castHom_atPos,
      D.qUnder_add l₁ l₂,
      ← T.atPos_comp 0 (T.atPos 0 (D.qUnder l₁) l₂ _ _) (T.atPos l₁ (D.qUnder l₂) 0 _ _) a
        (by omega) (by omega : 0 + (l₁ + (k + l₂)) + a = l₁ + (k + l₂) + a) (by omega),
      T.atPos_atPos, T.atPos_atPos,
      T.atPos_congr_lr (by omega : 0 + 0 = 0) (by omega : l₂ + a = l₂ + a),
      T.atPos_congr_lr (by omega : 0 + l₁ = l₁) (by omega : 0 + a = a), T.comp_assoc]

lemma beWL_right {a b : ℕ} (l : ℕ) (f : BosonExtHom D a b) (r : ℕ) :
    beCast (Nat.add_assoc l a r) (Nat.add_assoc l b r)
      (beWR (beWL l f) r) = beWL l (beWR f r) := by
  let T := D.P
  set k := D.k
  apply beHom_ext
  · rw [beCast_fst]; dsimp only [beWR, beWL]
    rw [T.castHom_atPos, T.atPos_atPos, T.atPos_atPos,
      T.atPos_congr_lr (by omega : 0 + l = l) (by omega : 0 + r = r),
      T.atPos_congr_lr (by omega : l + 0 = l) (by omega : r + 0 = r)]
  · rw [beCast_snd]; dsimp only [beWR, beWL]
    rw [← T.atPos_comp 0 (T.atPos 0 (D.qUnder l) a _ _) (T.atPos l f.snd.val 0 _ _) r
        (by omega) (by omega : 0 + (l + (k + a)) + r = l + (k + a) + r) (by omega),
      T.atPos_atPos, T.atPos_atPos, T.atPos_atPos,
      ← T.castHom_comp (hb := (by omega : l + (k + a) + r = l + (k + (a + r)))),
      T.castHom_atPos, T.castHom_atPos,
      T.atPos_congr_lr (by omega : 0 + 0 = 0) (by omega : a + r = a + r),
      T.atPos_congr_lr (by omega : 0 + l = l) (by omega : 0 + r = r),
      T.atPos_congr_lr (by omega : l + 0 = l) (by omega : r + 0 = r)]

lemma beCast_comp {a b c a' b' c' : ℕ}
    (ha : a = a') (hb : b = b') (hc : c = c') (f : BosonExtHom D a b) (g : BosonExtHom D b c) :
    beCast ha hc (beComp f g) = beComp (beCast ha hb f) (beCast hb hc g) := by
  subst ha; subst hb; subst hc; rfl

lemma beCast_symm_eq {a b a' b' : ℕ} (ha : a = a') (hb : b = b')
    {f : BosonExtHom D a b} {g : BosonExtHom D a' b'} (h : beCast ha hb f = g) :
    beCast ha.symm hb.symm g = f := by
  subst ha; subst hb; exact h.symm

lemma beCast_trans {a b a' b' a'' b'' : ℕ}
    (ha₁ : a = a') (hb₁ : b = b') (ha₂ : a' = a'') (hb₂ : b' = b'') (f : BosonExtHom D a b) :
    beCast ha₂ hb₂ (beCast ha₁ hb₁ f) = beCast (ha₁.trans ha₂) (hb₁.trans hb₂) f := by
  subst ha₁; subst hb₁; subst ha₂; subst hb₂; rfl

lemma beTensor_assoc {a₁ b₁ a₂ b₂ a₃ b₃ : ℕ}
    (f : BosonExtHom D a₁ b₁) (g : BosonExtHom D a₂ b₂) (h : BosonExtHom D a₃ b₃) :
    beCast (Nat.add_assoc a₁ a₂ a₃) (Nat.add_assoc b₁ b₂ b₃)
      (beTensor (beTensor f g) h) = beTensor f (beTensor g h) := by
  unfold beTensor
  rw [beWR_comp,
    beCast_comp (Nat.add_assoc a₁ a₂ a₃) (Nat.add_assoc b₁ b₂ a₃) (Nat.add_assoc b₁ b₂ b₃),
    beCast_comp (Nat.add_assoc a₁ a₂ a₃) (Nat.add_assoc b₁ a₂ a₃) (Nat.add_assoc b₁ b₂ a₃),
    beWR_right, beWL_right,
    beCast_symm_eq (Nat.add_assoc b₁ b₂ a₃).symm (Nat.add_assoc b₁ b₂ b₃).symm
      (beWL_left b₁ b₂ h),
    beComp_assoc, ← beWL_comp]

lemma beComp_ofEven {a b c : ℕ} (f : D.P.Hom a b) (g : D.P.Hom b c) :
    beComp (beOfEven f) (beOfEven g) = beOfEven (D.P.comp f g) := by
  apply beHom_ext <;>
    simp [beComp, beOfEven, D.P.comp_zero_left, D.P.comp_zero_right]

lemma beTensor_ofEven {a₁ b₁ a₂ b₂ : ℕ} (f : D.P.Hom a₁ b₁) (g : D.P.Hom a₂ b₂) :
    beTensor (beOfEven f) (beOfEven g) = beOfEven (D.P.tensor f g) := by
  unfold beTensor
  have h1 : beWR (beOfEven f) a₂ =
      beOfEven (D.P.atPos 0 f a₂ (by omega) (by omega)) := by
    apply beHom_ext <;> simp [beWR, beOfEven]
  have h2 : beWL b₁ (beOfEven g) =
      beOfEven (D.P.atPos b₁ g 0 (by omega) (by omega)) := by
    apply beHom_ext <;> simp [beWL, beOfEven, D.P.comp_zero_right]
  rw [h1, h2, beComp_ofEven, D.P.tensor_eq_comp_atPos]

lemma beCast_ofEven {a b a' b' : ℕ} (ha : a = a') (hb : b = b') (f : D.P.Hom a b) :
    beCast ha hb (beOfEven f) = beOfEven (D.P.castHom ha hb f) := by
  subst ha; subst hb; simp [beCast]

lemma beCast_ofEven_mp {a b a' b' : ℕ} (ha : a = a') (hb : b = b') (f : D.P.Hom a b) :
    beCast ha hb (beOfEven f) =
      beOfEven (Eq.mp (congrArg₂ D.P.Hom ha hb) f) := by
  subst ha; subst hb; rfl

end Papers.arxiv_0808_0764

end
