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

public import Papers.arxiv_0808_0764.ProjectionCategory

import Mathlib.Tactic.NormNum

/-!
# Section 3.3: The evaluation algorithm (Definition 3.7, Theorem 3.8)

The evaluation algorithm of Definition 3.7 acts on closed diagrams (no relations imposed) built
from the box `S`, and, after some steps, Jones-Wenzl boxes `f^{(4n-4)}` and crossings.

## Data

* `AlgGen n`: the boxes `S : 0 → 4n - 4`, `F : 4n - 4 → 4n - 4` (the box `f^{(4n-4)}`) and
  `U : 2 → 2` (the crossing of the replacement cable with a strand).
* A *diagram* is an expression `D : PExpr (AlgGen n) a b` with `D.IsDiagram`: it is built from
  identities, cups, caps and boxes by composition and tensor product, with no linear
  combinations. `algSCount D` counts its `S` boxes.
* Two expressions are *isotopic* (`AlgIsotopic`) if they are related by the axioms of an
  unshaded planar algebra (`PRel` with no further relations), i.e. they are equal in the free
  planar algebra on the boxes.

## Choices

A choice in Step 1 of a pair of `S` boxes and a transverse arc joining them is recorded as an
isotopy `D ≈ X ; (id_l ⊗ sPairE r₁ r₂ m ⊗ id_r) ; Y`. Here
`sPairE r₁ r₂ m = rot^{r₁} S ⊗ id_m ⊗ rot^{r₂} S`: after an isotopy the arc runs horizontally
from the right side of the first box to the left side of the second, crossing the `m` strands of
the diagram in between; `rᵢ` is the number of strands between the marked point of the `i`-th box
and the attachment point of the arc. Every pair with an arc can be put in this position by a
planar isotopy.

The replacement `fPairE m` joins two `F` boxes by `4n - 4` parallel strands (`cupFFE`) which then
cross the `m` strands (`cableE m`, built from crossings `U`).

## Results

* `EvalAlgorithm n hn D v`: the run relation of Definition 3.7 (Steps 1, 2, 3).
* `evalAlgorithm_sound`: every run returns the value of `D` in `D2nPA n hn`.
* `evalAlgorithm_well_defined`: any two runs on the same closed diagram, with any choices of
  pairs, arcs, attachment points and order, return the same number.
* `evalAlgorithm_exists`: every closed diagram has a run. A diagram with at least two `S` boxes
  is isotopic to one in the position of Step 1 (`exists_S_pair`).
* **Theorem 3.8** `evalAlgorithm_existsUnique`: on every closed diagram the algorithm returns
  exactly one value.
* `evalAlgorithm_d2n_existsUnique`, `evalAlgorithm_d2n_sound`: the same for diagrams in the
  generator `S` of Definition 1.1, where the value is the element of `D2nPA n hn` represented by
  the diagram.
* Non-vacuity witnesses: `evalAlgorithm_ssClosed` (value `[2n - 1]_q` on `tr(S' S)`) and
  `evalAlgorithm_crossed_exists` (a pair step with a crossed strand and a rotated box).

## Corrections to the printed algorithm

* Step 1 multiplies by `[2n - 1]_q`, not `1 / [2n - 1]_q`: see `trace_SS_ne_inv_qNum`.
* With the crossing convention of `ResolvedCrossing.tex` and Theorem 3.2, the replacement strands
  must pass *under* the strands of the diagram (the crossing `U` is `underCrossing`). Strands
  passing above give the opposite sign whenever `m` is odd: see `sPair_eq_neg_overCable`.
-/

public section

namespace Papers.arxiv_0808_0764

open UnshadedPlanarAlgebra

/-! ### Boxes and diagrams -/

/-- Boxes used by the evaluation algorithm: `S`, the Jones-Wenzl box `F = f^{(4n-4)}`, and the
crossing `U` of a replacement strand with a strand of the diagram. -/
inductive AlgGen (n : ℕ) : ℕ → ℕ → Type
  | S : AlgGen n 0 (4 * n - 4)
  | F : AlgGen n (4 * n - 4) (4 * n - 4)
  | U : AlgGen n 2 2

/-- Number of `S` boxes in a single box. -/
def AlgGen.sCount {n : ℕ} : ∀ {a b : ℕ}, AlgGen n a b → ℕ
  | _, _, .S => 1
  | _, _, .F => 0
  | _, _, .U => 0

/-- Number of `S` boxes in an expression. -/
abbrev algSCount {n : ℕ} {a b : ℕ} (e : PExpr (AlgGen n) a b) : ℕ :=
  PExpr.genCount (@AlgGen.sCount n) e

@[simp] lemma algSCount_comp {n a b c : ℕ} (x : PExpr (AlgGen n) a b) (y : PExpr (AlgGen n) b c) :
    algSCount (.comp x y) = algSCount x + algSCount y := by rfl

@[simp] lemma algSCount_tensor {n a₁ b₁ a₂ b₂ : ℕ} (x : PExpr (AlgGen n) a₁ b₁)
    (y : PExpr (AlgGen n) a₂ b₂) : algSCount (.tensor x y) = algSCount x + algSCount y := by rfl

@[simp] lemma algSCount_atPos {n : ℕ} (l : ℕ) {a b m₁ m₂ : ℕ} (e : PExpr (AlgGen n) a b) (r : ℕ)
    (h₁ : l + a + r = m₁) (h₂ : l + b + r = m₂) :
    algSCount (PExpr.atPos l e r h₁ h₂) = algSCount e :=
  PExpr.genCount_atPos _ l e r h₁ h₂

@[simp] lemma algSCount_cast {n a b a' b' : ℕ} (ha : a = a') (hb : b = b')
    (e : PExpr (AlgGen n) a b) : algSCount (PExpr.cast ha hb e) = algSCount e :=
  PExpr.genCount_cast _ ha hb e

@[simp] lemma algSCount_id {n : ℕ} (a : ℕ) : algSCount (.id a : PExpr (AlgGen n) a a) = 0 := by
  rfl

@[simp] lemma algSCount_cup {n : ℕ} : algSCount (.cup : PExpr (AlgGen n) 0 2) = 0 := by rfl

@[simp] lemma algSCount_cap {n : ℕ} : algSCount (.cap : PExpr (AlgGen n) 2 0) = 0 := by rfl

@[simp] lemma algSCount_gen_S {n : ℕ} : algSCount (.gen (AlgGen.S (n := n))) = 1 := by rfl

@[simp] lemma algSCount_gen_F {n : ℕ} : algSCount (.gen (AlgGen.F (n := n))) = 0 := by rfl

@[simp] lemma algSCount_gen_U {n : ℕ} : algSCount (.gen (AlgGen.U (n := n))) = 0 := by rfl

@[simp] lemma algSCount_nestedCup {n : ℕ} (k : ℕ) :
    algSCount (PExpr.nestedCup (AlgGen n) k) = 0 :=
  PExpr.genCount_nestedCup _ k

@[simp] lemma algSCount_nestedCap {n : ℕ} (k : ℕ) :
    algSCount (PExpr.nestedCap (AlgGen n) k) = 0 :=
  PExpr.genCount_nestedCap _ k

/-- Isotopy of expressions: equality in the free unshaded planar algebra on `AlgGen n`. -/
def AlgIsotopic {n : ℕ} {a b : ℕ} (x y : PExpr (AlgGen n) a b) : Prop :=
  PRel (AlgGen n) (fun _ _ _ _ ↦ False) x y

/-- The images of the boxes in `D2nPA n hn`. -/
noncomputable def algGenD2n (n : ℕ) (hn : 2 ≤ n) :
    ∀ {a b : ℕ}, AlgGen n a b → (D2nPA n hn).Hom a b
  | _, _, .S => genS n hn
  | _, _, .F => (D2nPA n hn).jwPA n (4 * n - 4)
  | _, _, .U => (D2nPA n hn).underCrossing (d2nA n : ℂ)

/-- The images of the boxes in Temperley-Lieb (`tlQuotPA n`), used in Step 3, where no `S` box
is left. -/
noncomputable def algGenTL (n : ℕ) : ∀ {a b : ℕ}, AlgGen n a b → (tlQuotPA n).Hom a b
  | _, _, .S => 0
  | _, _, .F => qP n
  | _, _, .U => (tlQuotPA n).underCrossing (d2nA n : ℂ)

@[simp] lemma algGenD2n_S (n : ℕ) (hn : 2 ≤ n) : algGenD2n n hn AlgGen.S = genS n hn := by rfl
@[simp] lemma algGenD2n_F (n : ℕ) (hn : 2 ≤ n) :
    algGenD2n n hn AlgGen.F = (D2nPA n hn).jwPA n (4 * n - 4) := by rfl
@[simp] lemma algGenD2n_U (n : ℕ) (hn : 2 ≤ n) :
    algGenD2n n hn AlgGen.U = (D2nPA n hn).underCrossing (d2nA n : ℂ) := by rfl

/-- Value of an expression in `D2nPA n hn`. -/
noncomputable abbrev algEval (n : ℕ) (hn : 2 ≤ n) {a b : ℕ} (e : PExpr (AlgGen n) a b) :
    (D2nPA n hn).Hom a b :=
  PExpr.eval (D2nPA n hn) (algGenD2n n hn) e

lemma algEval_congr {n : ℕ} (hn : 2 ≤ n) {a b : ℕ} {x y : PExpr (AlgGen n) a b}
    (h : AlgIsotopic x y) : algEval n hn x = algEval n hn y :=
  PExpr.eval_respects _ _ (fun h ↦ h.elim) h

/-! ### The local configurations -/

/-- `r`-fold one-click rotation of `S`. -/
def rotSE (n : ℕ) : ℕ → PExpr (AlgGen n) 0 (4 * n - 4)
  | 0 => .gen .S
  | r + 1 => PExpr.rotE (rotSE n r)

/-- A strand moving from the bottom right to the top left across `k` strands, using the
crossing `U` (the expression of `passOverRightInv`). -/
def pulE (n : ℕ) : ∀ k : ℕ, PExpr (AlgGen n) (k + 1) (1 + k)
  | 0 => .id 1
  | k + 1 => .comp (PExpr.atPos k (.gen .U) 0 (by omega) (by omega : k + 2 + 0 = k + 2))
      (PExpr.atPos 0 (pulE n k) 1 (by omega) (by omega))

/-- The `4n - 4` replacement strands crossing `m` strands of the diagram. -/
def cableE (n : ℕ) : ∀ m : ℕ, PExpr (AlgGen n) ((4 * n - 4) + m) (m + (4 * n - 4))
  | 0 => PExpr.cast rfl (by omega) (.id ((4 * n - 4) + 0))
  | m + 1 => .comp
      (PExpr.atPos 0 (pulE n (4 * n - 4)) m
        (by omega : 0 + (4 * n - 4 + 1) + m = 4 * n - 4 + (m + 1))
        (by omega : 0 + (1 + (4 * n - 4)) + m = 1 + (4 * n - 4 + m)))
      (PExpr.atPos 1 (cableE n m) 0 (by omega : 1 + (4 * n - 4 + m) + 0 = 1 + (4 * n - 4 + m))
        (by omega : 1 + (m + (4 * n - 4)) + 0 = m + 1 + (4 * n - 4)))

/-- A pair of `S` boxes (rotated `r₁` and `r₂` clicks) with `m` strands between them. -/
def sPairE (n : ℕ) (r₁ r₂ m : ℕ) : PExpr (AlgGen n) m ((4 * n - 4) + m + (4 * n - 4)) :=
  .comp (PExpr.atPos 0 (rotSE n r₁) m (by omega) (by omega : 0 + (4 * n - 4) + m = 4 * n - 4 + m))
    (PExpr.atPos (4 * n - 4 + m) (rotSE n r₂) 0 (by omega) (by omega))

/-- Two `F` boxes joined by `4n - 4` parallel strands. -/
def cupFFE (n : ℕ) : PExpr (AlgGen n) 0 ((4 * n - 4) + (4 * n - 4)) :=
  .comp (PExpr.nestedCup _ (4 * n - 4)) (.tensor (.gen .F) (.gen .F))

/-- The replacement of `sPairE r₁ r₂ m` in Step 1: two `F` boxes joined by `4n - 4` strands that
cross the `m` strands in between. -/
def fPairE (n : ℕ) (m : ℕ) : PExpr (AlgGen n) m ((4 * n - 4) + m + (4 * n - 4)) :=
  .comp (PExpr.atPos 0 (cupFFE n) m (by omega)
      (by omega : 0 + (4 * n - 4 + (4 * n - 4)) + m = 4 * n - 4 + (4 * n - 4 + m)))
    (PExpr.atPos (4 * n - 4) (cableE n m) 0 (by omega) (by omega))

/-! ### Definition 3.7 -/

/-- **Definition 3.7 (`defn:algorithm`)**: `EvalAlgorithm n hn D v` says that some run of the
evaluation algorithm on the closed diagram `D` returns `v`.

1. `pairStep` (Step 1): choose two `S` boxes and an arc, i.e. an isotopy
   `D ≈ X ; (id_l ⊗ sPairE r₁ r₂ m ⊗ id_r) ; Y`; replace the pair by `fPairE m`, multiply by
   `[2n - 1]_q i^{r₁ + r₂}` and continue.
2. `oneS` (Step 2): a diagram with exactly one `S` box evaluates to `0`.
3. `tlBase` (Step 3): a diagram with no `S` box is evaluated in Temperley-Lieb at
   `q + q⁻¹ = 2 cos(π / (4n - 2))`. -/
inductive EvalAlgorithm (n : ℕ) (hn : 2 ≤ n) : PExpr (AlgGen n) 0 0 → ℂ → Prop
  | pairStep (D : PExpr (AlgGen n) 0 0) (hD : D.IsDiagram) {l m r : ℕ}
      (X : PExpr (AlgGen n) 0 (l + m + r))
      (Y : PExpr (AlgGen n) (l + ((4 * n - 4) + m + (4 * n - 4)) + r) 0)
      (hX : X.IsDiagram) (hY : Y.IsDiagram) (r₁ r₂ : ℕ)
      (harc : AlgIsotopic D (.comp X (.comp (PExpr.atPos l (sPairE n r₁ r₂ m) r rfl rfl) Y)))
      {v : ℂ}
      (hnext : EvalAlgorithm n hn (.comp X (.comp (PExpr.atPos l (fPairE n m) r rfl rfl) Y)) v) :
      EvalAlgorithm n hn D (qNum n (2 * n - 1) * Complex.I ^ (r₁ + r₂) * v)
  | oneS (D : PExpr (AlgGen n) 0 0) (hD : D.IsDiagram) (h1 : algSCount D = 1) :
      EvalAlgorithm n hn D 0
  | tlBase (D : PExpr (AlgGen n) 0 0) (hD : D.IsDiagram) (h0 : algSCount D = 0) (v : ℂ)
      (hv : PExpr.eval (tlQuotPA n) (algGenTL n) D = v • (tlQuotPA n).id 0) :
      EvalAlgorithm n hn D v

/-- A strand to the right of `Y : 0 → b` can be removed when the loop value is nonzero. -/
private lemma eq_zero_of_atPos_one {P : UnshadedPlanarAlgebra} {δ : ℂ}
    (hδ : P.comp P.cup P.cap = δ • P.id 0) (hδ0 : δ ≠ 0) {b : ℕ} (Y : P.Hom 0 b)
    (h : P.atPos 0 Y 1 (by omega : 0 + 0 + 1 = 1) (by omega : 0 + b + 1 = b + 1) = 0) :
    Y = 0 := by
  have hc := P.atPos_comm 0 Y 0 P.cup 0 (m₁ := 0) (m₂ := b) (m₂' := 2) (m₃ := b + 2)
    (by omega) (by omega) (by omega) (by omega)
  rw [P.atPos_congr_lr (rfl : 0 = 0) (by omega : 0 + 0 + 0 = 0) Y, P.atPos_zero_zero,
    P.atPos_congr_lr (by omega : 0 + b + 0 = b) (rfl : 0 = 0) P.cup,
    P.atPos_congr_lr (by omega : 0 + 0 + 0 = 0) (rfl : 0 = 0) P.cup, P.atPos_zero_zero,
    P.atPos_congr_lr (rfl : 0 = 0) (by omega : 0 + 2 + 0 = 1 + 1) Y,
    ← P.atPos_atPos 0 0 Y 1 1 (by omega : 0 + 0 + 1 = 1) (by omega : 0 + b + 1 = b + 1)
      (by omega : 0 + 1 + 1 = 2) (by omega : 0 + (b + 1) + 1 = b + 2), h,
    P.atPos_zero, P.comp_zero_right] at hc
  have key := congrArg (P.comp · (P.atPos b P.cap 0 (by omega : b + 2 + 0 = b + 2)
    (by omega : b + 0 + 0 = b))) hc
  simp only [P.comp_zero_left] at key
  rw [P.comp_assoc, P.atPos_cup_cap hδ b 0 b (by omega), P.comp_smul_right, P.comp_id] at key
  exact (smul_eq_zero.mp key).resolve_left hδ0

/-! ### The local identity behind Step 1 -/

section Local

variable (n : ℕ) (hn : 2 ≤ n)

lemma algEval_rotSE : ∀ r : ℕ, algEval n hn (rotSE n r) = Complex.I ^ r • genS n hn
  | 0 => by dsimp only [algEval]; rw [pow_zero, one_smul, rotSE, PExpr.eval_gen, algGenD2n_S]
  | r + 1 => by
    have ih := algEval_rotSE r
    dsimp only [algEval] at ih ⊢
    apply (D2nPA n hn).castHom_injective rfl (by omega : 4 * n - 4 = 4 * n - 5 + 1)
    rw [rotSE, PExpr.eval_rotE_cast, ih, (D2nPA n hn).castHom_smul,
      (D2nPA n hn).rot_smul, d2nPA_rotS, smul_smul, (D2nPA n hn).castHom_smul, pow_succ]

lemma algEval_pulE : ∀ k : ℕ,
    algEval n hn (pulE n k) = (D2nPA n hn).passOverRightInv (d2nA n : ℂ) k
  | 0 => by dsimp only [algEval]; rw [pulE, PExpr.eval_id, passOverRightInv_zero]
  | k + 1 => by
    have ih := algEval_pulE k
    dsimp only [algEval] at ih ⊢
    rw [pulE, PExpr.eval_comp, PExpr.eval_atPos, PExpr.eval_atPos, PExpr.eval_gen,
      algGenD2n_U, ih, passOverRightInv_succ]

lemma algEval_cableE_zero :
    algEval n hn (cableE n 0) =
      (D2nPA n hn).castHom rfl (by omega) ((D2nPA n hn).id ((4 * n - 4) + 0)) := by
  dsimp only [algEval]; rw [cableE, PExpr.eval_cast, PExpr.eval_id]

lemma algEval_cableE_succ (m : ℕ) :
    algEval n hn (cableE n (m + 1)) =
      (D2nPA n hn).comp
        ((D2nPA n hn).atPos 0 ((D2nPA n hn).passOverRightInv (d2nA n : ℂ) (4 * n - 4)) m
          (by omega : 0 + (4 * n - 4 + 1) + m = 4 * n - 4 + (m + 1))
          (by omega : 0 + (1 + (4 * n - 4)) + m = 1 + (4 * n - 4 + m)))
        ((D2nPA n hn).atPos 1 (algEval n hn (cableE n m)) 0
          (by omega : 1 + (4 * n - 4 + m) + 0 = 1 + (4 * n - 4 + m))
          (by omega : 1 + (m + (4 * n - 4)) + 0 = m + 1 + (4 * n - 4))) := by
  have h := algEval_pulE n hn (4 * n - 4)
  dsimp only [algEval] at h ⊢
  rw [cableE, PExpr.eval_comp, PExpr.eval_atPos, PExpr.eval_atPos, h]

/-- Theorem 3.2 (`pullover`) iterated: strands pass over `S` freely, so `S` moves to the right
across `m` strands, leaving the cable `cableE m` behind. -/
theorem algEval_pull_cable : ∀ m : ℕ,
    (D2nPA n hn).comp
        ((D2nPA n hn).atPos 0 (genS n hn) m (by omega : 0 + 0 + m = m)
          (by omega : 0 + (4 * n - 4) + m = (4 * n - 4) + m))
        (algEval n hn (cableE n m)) =
      (D2nPA n hn).atPos m (genS n hn) 0 (by omega : m + 0 + 0 = m)
        (by omega : m + (4 * n - 4) + 0 = m + (4 * n - 4)) := by
  set P := D2nPA n hn
  set k := 4 * n - 4
  intro m
  induction m with
  | zero =>
    rw [algEval_cableE_zero, P.castHom_comp_right, P.comp_id, P.castHom_atPos]
  | succ l ih =>
    rw [algEval_cableE_succ, ← P.comp_assoc,
      -- `atPos 0 S (l + 1)` as `atPos 0 (atPos 0 S 1) l`
      show P.atPos 0 (genS n hn) (l + 1) (by omega : 0 + 0 + (l + 1) = l + 1)
          (by omega : 0 + k + (l + 1) = k + (l + 1)) =
        P.atPos 0 (P.atPos 0 (genS n hn) 1 (by omega : 0 + 0 + 1 = 1)
            (by omega : 0 + k + 1 = k + 1)) l
          (by omega : 0 + 1 + l = l + 1) (by omega : 0 + (k + 1) + l = k + (l + 1)) from by
        rw [P.atPos_atPos, P.atPos_congr_lr (by omega : 0 + 0 = 0) (by omega : 1 + l = l + 1)],
      P.atPos_comp, d2nPA_pullOver_left n hn, P.atPos_atPos,
      -- `atPos (0 + 1) S (0 + l)` as `atPos 1 (atPos 0 S l) 0`
      show P.atPos (0 + 1) (genS n hn) (0 + l) (by omega : 0 + 1 + 0 + (0 + l) = l + 1)
          (by omega : 0 + 1 + k + (0 + l) = 1 + (k + l)) =
        P.atPos 1 (P.atPos 0 (genS n hn) l (by omega : 0 + 0 + l = l)
            (by omega : 0 + k + l = k + l)) 0
          (by omega : 1 + l + 0 = l + 1) (by omega : 1 + (k + l) + 0 = 1 + (k + l)) from by
        rw [P.atPos_atPos, P.atPos_congr_lr (by omega : 1 + 0 = 0 + 1)
          (by omega : l + 0 = 0 + l)],
      P.atPos_comp, ih, P.atPos_atPos,
      P.atPos_congr_lr (by omega : 1 + l = l + 1) (by omega : 0 + 0 = 0)]

/-- Two `F` boxes joined by `4n - 4` strands: the unbent Jones-Wenzl projection. -/
lemma algEval_cupFFE :
    algEval n hn (cupFFE n) =
      (D2nPA n hn).unbendRight (4 * n - 4) (4 * n - 4) ((D2nPA n hn).jwPA n (4 * n - 4)) := by
  set P := D2nPA n hn
  set k := 4 * n - 4
  dsimp only [algEval]
  rw [cupFFE, PExpr.eval_comp, PExpr.eval_nestedCup, PExpr.eval_tensor, PExpr.eval_gen,
    algGenD2n_F]
  have hδ := d2nPA_delta n hn
  have hjw : P.rightMate (P.jwPA n k) = P.jwPA n k := rightMate_jwPA P hδ (by omega)
  have hs := P.rightMate_slide_cup_left (P.jwPA n k)
  rw [hjw] at hs
  rw [P.unbendRight_def, P.tensor_eq_comp_atPos, ← P.comp_assoc, hs, P.comp_assoc, P.atPos_comp,
    P.jwPA_idem hδ (by omega)]

/-- Two `S` boxes side by side are `[2n - 1]_q` times two `F` boxes joined by `4n - 4` strands. -/
theorem algEval_SS :
    (D2nPA n hn).comp (genS n hn)
        ((D2nPA n hn).atPos (4 * n - 4) (genS n hn) 0 (by omega)
          (by omega : 4 * n - 4 + (4 * n - 4) + 0 = 4 * n - 4 + (4 * n - 4))) =
      qNum n (2 * n - 1) • algEval n hn (cupFFE n) := by
  set P := D2nPA n hn
  set k := 4 * n - 4
  have hT := d2nPA_tensor_genS_genS n hn
  rw [P.tensor_eq_comp_atPos, P.atPos_zero_zero_cast] at hT
  have e1 : ∀ (h : 0 = 0 + 0) (h' : k = k + 0), P.castHom h h' (genS n hn) = genS n hn :=
    fun _ _ ↦ P.castHom_rfl _
  have e2 : ∀ (h : 0 = 0 + 0) (x : P.Hom 0 (k + k)), P.castHom h rfl x = x :=
    fun _ _ ↦ P.castHom_rfl _
  rw [e1, e2] at hT
  rw [algEval_cupFFE]
  exact hT

/-- Moving the second `S` box of a pair across the `m` strands between them, along any
`C : (4n - 4) + m → m + (4n - 4)` with `id_m ⊗ S = ε • (S ⊗ id_m) ; C`, and then fusing the two
`S` boxes by Relation 4. -/
theorem sPair_eq_of_slide (m : ℕ) (ε : ℂ)
    (C : (D2nPA n hn).Hom ((4 * n - 4) + m) (m + (4 * n - 4)))
    (hC : (D2nPA n hn).atPos m (genS n hn) 0 (by omega : m + 0 + 0 = m)
        (by omega : m + (4 * n - 4) + 0 = m + (4 * n - 4)) =
      ε • (D2nPA n hn).comp ((D2nPA n hn).atPos 0 (genS n hn) m (by omega : 0 + 0 + m = m)
          (by omega : 0 + (4 * n - 4) + m = (4 * n - 4) + m)) C) :
    (D2nPA n hn).comp ((D2nPA n hn).atPos 0 (genS n hn) m (by omega : 0 + 0 + m = m)
          (by omega : 0 + (4 * n - 4) + m = 4 * n - 4 + m))
        ((D2nPA n hn).atPos (4 * n - 4 + m) (genS n hn) 0
          (by omega : 4 * n - 4 + m + 0 + 0 = 4 * n - 4 + m)
          (by omega : 4 * n - 4 + m + (4 * n - 4) + 0 = 4 * n - 4 + m + (4 * n - 4))) =
      (ε * qNum n (2 * n - 1)) • (D2nPA n hn).comp
        ((D2nPA n hn).atPos 0 (algEval n hn (cupFFE n)) m (by omega : 0 + 0 + m = m)
          (by omega : 0 + (4 * n - 4 + (4 * n - 4)) + m = 4 * n - 4 + (4 * n - 4 + m)))
        ((D2nPA n hn).atPos (4 * n - 4) C 0
          (by omega : 4 * n - 4 + (4 * n - 4 + m) + 0 = 4 * n - 4 + (4 * n - 4 + m))
          (by omega : 4 * n - 4 + (m + (4 * n - 4)) + 0 = 4 * n - 4 + m + (4 * n - 4))) := by
  set P := D2nPA n hn
  set k := 4 * n - 4
  rw [show P.atPos (k + m) (genS n hn) 0 (by omega : k + m + 0 + 0 = k + m)
        (by omega : k + m + k + 0 = k + m + k) =
      P.atPos k (P.atPos m (genS n hn) 0 (by omega : m + 0 + 0 = m)
        (by omega : m + k + 0 = m + k)) 0 (by omega : k + m + 0 = k + m)
        (by omega : k + (m + k) + 0 = k + m + k) from by
      rw [P.atPos_atPos, P.atPos_congr_lr rfl (by omega : 0 + 0 = 0)],
    hC, P.atPos_smul, P.comp_smul_right,
    ← P.atPos_comp k _ _ 0 (by omega) (by omega : k + (k + m) + 0 = k + (k + m)) (by omega),
    ← P.comp_assoc,
    -- swap the order of the two nested placements of `genS`
    show P.atPos k (P.atPos 0 (genS n hn) m (by omega : 0 + 0 + m = m)
        (by omega : 0 + k + m = k + m)) 0 (by omega : k + m + 0 = k + m)
        (by omega : k + (k + m) + 0 = k + (k + m)) =
      P.atPos 0 (P.atPos k (genS n hn) 0 (by omega : k + 0 + 0 = k)
        (by omega : k + k + 0 = k + k)) m (by omega : 0 + k + m = k + m)
        (by omega : 0 + (k + k) + m = k + (k + m)) from by
      rw [P.atPos_atPos, P.atPos_atPos, P.atPos_congr_lr (by omega : k + 0 = 0 + k)
        (by omega : m + 0 = 0 + m)],
    P.atPos_comp, algEval_SS, P.atPos_smul, P.comp_smul_left, smul_smul]

/-- The local identity behind Step 1 (with the sign-correct crossing): a pair of `S` boxes with
`m` strands between them equals `[2n - 1]_q i^{r₁ + r₂}` times its replacement. -/
theorem algEval_sPairE (r₁ r₂ m : ℕ) :
    algEval n hn (sPairE n r₁ r₂ m) =
      (qNum n (2 * n - 1) * Complex.I ^ (r₁ + r₂)) • algEval n hn (fPairE n m) := by
  set P := D2nPA n hn
  set k := 4 * n - 4
  have hr₁ := algEval_rotSE n hn r₁
  have hr₂ := algEval_rotSE n hn r₂
  have hcore := sPair_eq_of_slide n hn m 1 _ (by rw [one_smul, algEval_pull_cable])
  have hX : algEval n hn (cupFFE n) = PExpr.eval P (algGenD2n n hn) (cupFFE n) := rfl
  dsimp only [algEval] at hr₁ hr₂ hcore ⊢
  rw [sPairE, fPairE, PExpr.eval_comp, PExpr.eval_comp, PExpr.eval_atPos, PExpr.eval_atPos,
    PExpr.eval_atPos, PExpr.eval_atPos, hr₁, hr₂, P.atPos_smul, P.atPos_smul, P.comp_smul_left,
    P.comp_smul_right, hcore, smul_smul, smul_smul, pow_add, one_mul]
  congr 1
  ring

/-- **The crossing of the replacement strands.** If the `4n - 4` replacement strands passed
*above* the strand between the two boxes (the crossing `overCrossing`, as printed in Figure 3 of
the paper), the replacement would be off by a sign: for `m = 1`, the pair of `S` boxes is
`-[2n - 1]_q` times the replacement with strands above. Together with
`algEval_sPairE_one_ne_zero` this shows that the replacement strands must pass under the strands
of the diagram. -/
theorem sPair_eq_neg_overCable :
    algEval n hn (sPairE n 0 0 1) =
      (-qNum n (2 * n - 1)) • (D2nPA n hn).comp
        ((D2nPA n hn).atPos 0 (algEval n hn (cupFFE n)) 1 (by omega : 0 + 0 + 1 = 1)
          (by omega : 0 + (4 * n - 4 + (4 * n - 4)) + 1 = 4 * n - 4 + (4 * n - 4 + 1)))
        ((D2nPA n hn).atPos (4 * n - 4) ((D2nPA n hn).passUnderRightInv (d2nA n : ℂ) (4 * n - 4)) 0
          (by omega : 4 * n - 4 + (4 * n - 4 + 1) + 0 = 4 * n - 4 + (4 * n - 4 + 1))
          (by omega : 4 * n - 4 + (1 + (4 * n - 4)) + 0 = 4 * n - 4 + 1 + (4 * n - 4))) := by
  have hcore := sPair_eq_of_slide n hn 1 (-1) _ (by
    rw [neg_one_smul, d2nPA_pullUnder_left, neg_neg])
  have hr := algEval_rotSE n hn 0
  dsimp only [algEval] at hr hcore ⊢
  rw [sPairE, PExpr.eval_comp, PExpr.eval_atPos, PExpr.eval_atPos, hr, pow_zero, one_smul,
    hcore, neg_one_mul]

/-- The configuration `S ⊗ id_1 ⊗ S` is nonzero in `D2nPA n hn`. -/
theorem algEval_sPairE_one_ne_zero : algEval n hn (sPairE n 0 0 1) ≠ 0 := by
  set P := D2nPA n hn
  set k := 4 * n - 4
  intro h0
  have hr := algEval_rotSE n hn 0
  dsimp only [algEval] at h0 hr
  rw [sPairE, PExpr.eval_comp, PExpr.eval_atPos, PExpr.eval_atPos, hr, pow_zero, one_smul]
    at h0
  have h1 := congrArg (P.comp · (P.atPos k (P.passOverRight (d2nA n : ℂ) k) 0
    (by omega : k + (1 + k) + 0 = k + 1 + k) (by omega : k + (k + 1) + 0 = k + (k + 1)))) h0
  simp only [P.comp_zero_left] at h1
  rw [show P.atPos (k + 1) (genS n hn) 0 (by omega : k + 1 + 0 + 0 = k + 1)
        (by omega : k + 1 + k + 0 = k + 1 + k) =
      P.atPos k (P.atPos 1 (genS n hn) 0 (by omega : 1 + 0 + 0 = 1)
        (by omega : 1 + k + 0 = 1 + k)) 0 (by omega : k + 1 + 0 = k + 1)
        (by omega : k + (1 + k) + 0 = k + 1 + k) from by
      rw [P.atPos_atPos, P.atPos_congr_lr rfl (by omega : 0 + 0 = 0)],
    P.comp_assoc, P.atPos_comp, d2nPA_pullOver_right,
    -- swap the order of the two nested placements of `genS`
    show P.atPos k (P.atPos 0 (genS n hn) 1 (by omega : 0 + 0 + 1 = 1)
        (by omega : 0 + k + 1 = k + 1)) 0 (by omega : k + 1 + 0 = k + 1)
        (by omega : k + (k + 1) + 0 = k + (k + 1)) =
      P.atPos 0 (P.atPos k (genS n hn) 0 (by omega : k + 0 + 0 = k)
        (by omega : k + k + 0 = k + k)) 1 (by omega : 0 + k + 1 = k + 1)
        (by omega : 0 + (k + k) + 1 = k + (k + 1)) from by
      rw [P.atPos_atPos, P.atPos_atPos, P.atPos_congr_lr (by omega : k + 0 = 0 + k)
        (by omega : 1 + 0 = 0 + 1)],
    P.atPos_comp, algEval_SS, P.atPos_smul] at h1
  have hq : qNum n (2 * n - 1) ≠ 0 := qNum_ne_zero (by omega) (by omega)
  have hδ0 : d2nDelta n ≠ 0 := by rw [← qNum_two]; exact qNum_ne_zero (by omega) (by omega)
  have hX := eq_zero_of_atPos_one (d2nPA_delta n hn) hδ0 _
    ((smul_eq_zero.mp h1).resolve_left hq)
  rw [algEval_cupFFE] at hX
  have hjw : P.jwPA n k = 0 := by
    rw [← P.bendRight_unbendRight k k (P.jwPA n k), hX, P.bendRight_def]
    simp only [P.atPos_zero, P.comp_zero_left]
  have htr := d2nEvalClosed_rightTrace_twoS n hn
  rw [d2nPA_twoS, hjw, smul_zero, P.rightTrace_zero, map_zero] at htr
  exact hq htr.symm

end Local

/-! ### Evaluation in the boson-extension model -/

section Model

variable {n : ℕ} (hn : 2 ≤ n)

private lemma map_underCrossing {P Q : UnshadedPlanarAlgebra} (φ : PAHom P Q) (A : ℂ) :
    φ.toFun (P.underCrossing A) = Q.underCrossing A := by
  rw [P.underCrossing_eq_overCrossing_inv, Q.underCrossing_eq_overCrossing_inv, P.overCrossing_def,
    Q.overCrossing_def, map_add, map_smul, map_smul, φ.map_id, φ.map_comp, φ.map_cap, φ.map_cup]

/-- The images of the boxes in the model `D2nEvalModel n hn`. -/
private noncomputable abbrev modelGen {a b : ℕ} (g : AlgGen n a b) :
    (D2nEvalModel n hn).Hom a b :=
  (d2nEvalModelHom n hn).toFun (algGenD2n n hn g)

private lemma modelGen_F :
    modelGen hn AlgGen.F = (tlQuotToEvalModel n hn).toFun (qP n) := by
  rw [modelGen, algGenD2n_F, (d2nEvalModelHom n hn).map_jwPA,
    ← (tlQuotToEvalModel n hn).map_jwPA n (4 * n - 4),
    tlQuotPA_jwPA_eq_jwQuot hn (4 * n - 4) (by omega), qP_def]

private lemma modelGen_U :
    modelGen hn AlgGen.U =
      (tlQuotToEvalModel n hn).toFun ((tlQuotPA n).underCrossing (d2nA n : ℂ)) := by
  rw [modelGen, algGenD2n_U, map_underCrossing, map_underCrossing]

private lemma modelGen_S_fst : (modelGen hn AlgGen.S).fst = 0 := by
  rw [modelGen, algGenD2n_S, d2nEvalModelHom_genS, sModel_fst]

private lemma evalModel_parity_comp {a b c k₁ k₂ : ℕ}
    {x : (D2nEvalModel n hn).Hom a b} {y : (D2nEvalModel n hn).Hom b c}
    (hx : (k₁ % 2 = 0 → x.snd.val = 0) ∧ (k₁ % 2 = 1 → x.fst = 0))
    (hy : (k₂ % 2 = 0 → y.snd.val = 0) ∧ (k₂ % 2 = 1 → y.fst = 0)) :
    ((k₁ + k₂) % 2 = 0 → ((D2nEvalModel n hn).comp x y).snd.val = 0) ∧
    ((k₁ + k₂) % 2 = 1 → ((D2nEvalModel n hn).comp x y).fst = 0) := by
  constructor <;> intro hp
  · rw [d2nEvalModel_comp_snd]
    by_cases h1 : k₁ % 2 = 0
    · rw [hx.left h1, hy.left (by omega), (tlQuotPA n).comp_zero_left,
        (tlQuotPA n).comp_zero_right, add_zero]
    · rw [hx.right (by omega), hy.right (by omega), (tlQuotPA n).atPos_zero,
        (tlQuotPA n).comp_zero_left, (tlQuotPA n).comp_zero_right, add_zero]
  · rw [d2nEvalModel_comp_fst]
    by_cases h1 : k₁ % 2 = 0
    · rw [hx.left h1, hy.right (by omega), (tlQuotPA n).atPos_zero,
        (tlQuotPA n).comp_zero_left, (tlQuotPA n).comp_zero_right,
        (tlQuotPA n).comp_zero_right, smul_zero, add_zero]
    · rw [hx.right (by omega), hy.left (by omega), (tlQuotPA n).comp_zero_left,
        (tlQuotPA n).comp_zero_right, (tlQuotPA n).comp_zero_right, smul_zero, add_zero]

private lemma evalModel_parity_atPos {a b c d k l r : ℕ}
    {x : (D2nEvalModel n hn).Hom a b} {h₁ : l + a + r = c} {h₂ : l + b + r = d}
    (hx : (k % 2 = 0 → x.snd.val = 0) ∧ (k % 2 = 1 → x.fst = 0)) :
    (k % 2 = 0 → ((D2nEvalModel n hn).atPos l x r h₁ h₂).snd.val = 0) ∧
    (k % 2 = 1 → ((D2nEvalModel n hn).atPos l x r h₁ h₂).fst = 0) :=
  ⟨fun hp ↦ by
    rw [d2nEvalModel_atPos_snd, hx.left hp, (tlQuotPA n).atPos_zero, (tlQuotPA n).comp_zero_right],
   fun hp ↦ by rw [d2nEvalModel_atPos_fst, hx.right hp, (tlQuotPA n).atPos_zero]⟩

/-- In the model, a diagram with an even number of `S` boxes is even, and one with an odd number
is odd. -/
private lemma evalModel_parity : ∀ {a b : ℕ} (e : PExpr (AlgGen n) a b), e.IsDiagram →
    (algSCount e % 2 = 0 → (PExpr.eval (D2nEvalModel n hn) (modelGen hn) e).snd.val = 0) ∧
    (algSCount e % 2 = 1 → (PExpr.eval (D2nEvalModel n hn) (modelGen hn) e).fst = 0)
  | _, _, .zero, h => h.elim
  | _, _, .add _ _, h => h.elim
  | _, _, .neg _, h => h.elim
  | _, _, .smul _ _, h => h.elim
  | _, _, .id _, _ => ⟨fun _ ↦ by rw [PExpr.eval_id, d2nEvalModel_id_snd],
      fun hp ↦ by simp [algSCount, PExpr.genCount] at hp⟩
  | _, _, .cup, _ => ⟨fun _ ↦ by rw [PExpr.eval_cup, d2nEvalModel_cup_snd],
      fun hp ↦ by simp [algSCount, PExpr.genCount] at hp⟩
  | _, _, .cap, _ => ⟨fun _ ↦ by rw [PExpr.eval_cap, d2nEvalModel_cap_snd],
      fun hp ↦ by simp [algSCount, PExpr.genCount] at hp⟩
  | _, _, .gen g, _ => by
    cases g with
    | S => exact ⟨fun hp ↦ by simp [algSCount, PExpr.genCount, AlgGen.sCount] at hp,
        fun _ ↦ by rw [PExpr.eval_gen, modelGen_S_fst]⟩
    | F => exact ⟨fun _ ↦ by rw [PExpr.eval_gen, modelGen_F, tlQuotToEvalModel_snd],
        fun hp ↦ by simp [algSCount, PExpr.genCount, AlgGen.sCount] at hp⟩
    | U => exact ⟨fun _ ↦ by rw [PExpr.eval_gen, modelGen_U, tlQuotToEvalModel_snd],
        fun hp ↦ by simp [algSCount, PExpr.genCount, AlgGen.sCount] at hp⟩
  | _, _, .comp x y, h => by
    rw [PExpr.eval_comp]
    exact evalModel_parity_comp hn (evalModel_parity x h.left) (evalModel_parity y h.right)
  | _, _, .tensor x y, h => by
    rw [PExpr.eval_tensor, (D2nEvalModel n hn).tensor_eq_comp_atPos]
    exact evalModel_parity_comp hn (evalModel_parity_atPos hn (evalModel_parity x h.left))
      (evalModel_parity_atPos hn (evalModel_parity y h.right))

/-- Two evaluations agreeing on `F` and `U` agree on expressions without `S` boxes. -/
private lemma eval_congr_of_sCount_zero {Q : UnshadedPlanarAlgebra}
    (σ τ : ∀ {a b : ℕ}, AlgGen n a b → Q.Hom a b) (hF : σ AlgGen.F = τ AlgGen.F)
    (hU : σ AlgGen.U = τ AlgGen.U) :
    ∀ {a b : ℕ} (e : PExpr (AlgGen n) a b), algSCount e = 0 →
      PExpr.eval Q σ e = PExpr.eval Q τ e
  | _, _, .zero, _ => by rw [PExpr.eval_zero, PExpr.eval_zero]
  | _, _, .add x y, h => by
    simp only [algSCount, PExpr.genCount, Nat.add_eq_zero_iff] at h
    rw [PExpr.eval_add, PExpr.eval_add, eval_congr_of_sCount_zero σ τ hF hU x h.left,
      eval_congr_of_sCount_zero σ τ hF hU y h.right]
  | _, _, .neg x, h => by
    rw [PExpr.eval_neg, PExpr.eval_neg, eval_congr_of_sCount_zero σ τ hF hU x h]
  | _, _, .smul c x, h => by
    rw [PExpr.eval_smul, PExpr.eval_smul, eval_congr_of_sCount_zero σ τ hF hU x h]
  | _, _, .id _, _ => by rw [PExpr.eval_id, PExpr.eval_id]
  | _, _, .comp x y, h => by
    simp only [algSCount, PExpr.genCount, Nat.add_eq_zero_iff] at h
    rw [PExpr.eval_comp, PExpr.eval_comp, eval_congr_of_sCount_zero σ τ hF hU x h.left,
      eval_congr_of_sCount_zero σ τ hF hU y h.right]
  | _, _, .tensor x y, h => by
    simp only [algSCount, PExpr.genCount, Nat.add_eq_zero_iff] at h
    rw [PExpr.eval_tensor, PExpr.eval_tensor, eval_congr_of_sCount_zero σ τ hF hU x h.left,
      eval_congr_of_sCount_zero σ τ hF hU y h.right]
  | _, _, .cup, _ => by rw [PExpr.eval_cup, PExpr.eval_cup]
  | _, _, .cap, _ => by rw [PExpr.eval_cap, PExpr.eval_cap]
  | _, _, .gen g, h => by
    rw [PExpr.eval_gen, PExpr.eval_gen]
    cases g with
    | S => simp [algSCount, PExpr.genCount, AlgGen.sCount] at h
    | F => exact hF
    | U => exact hU

private lemma evalModel_closed (D : PExpr (AlgGen n) 0 0) :
    (PExpr.eval (D2nEvalModel n hn) (modelGen hn) D).fst =
      d2nEvalClosed n hn (algEval n hn D) • (tlQuotPA n).id 0 := by
  rw [← PExpr.eval_map (d2nEvalModelHom n hn) (algGenD2n n hn) D, d2nEvalModelHom_closed]

private lemma tlQuot_smul_id_injective {c₁ c₂ : ℂ}
    (h : c₁ • (tlQuotPA n).id 0 = c₂ • (tlQuotPA n).id 0) : c₁ = c₂ := by
  have hsub : (c₁ - c₂) • (tlQuotPA n).id 0 = 0 := by rw [sub_smul, h, sub_self]
  rcases smul_eq_zero.mp hsub with hc | hid
  · exact sub_eq_zero.mp hc
  · exact absurd hid (tlQuotPA_id_zero_ne_zero n)

end Model

/-! ### Soundness and Theorem 3.8 -/

/-- **Soundness of Definition 3.7**: every run of the algorithm on a closed diagram `D` returns
the value of `D` in `D2nPA n hn`. -/
theorem evalAlgorithm_sound (n : ℕ) (hn : 2 ≤ n) {D : PExpr (AlgGen n) 0 0} {v : ℂ}
    (h : EvalAlgorithm n hn D v) : v = d2nEvalClosed n hn (algEval n hn D) := by
  induction h with
  | @pairStep D hD l m r X Y hX hY r₁ r₂ harc v hnext ih =>
    rw [ih, algEval_congr hn harc]
    have hloc := algEval_sPairE n hn r₁ r₂ m
    dsimp only [algEval] at hloc ⊢
    rw [PExpr.eval_comp, PExpr.eval_comp, PExpr.eval_comp, PExpr.eval_comp, PExpr.eval_atPos,
      PExpr.eval_atPos, hloc, (D2nPA n hn).atPos_smul, (D2nPA n hn).comp_smul_left,
      (D2nPA n hn).comp_smul_right, LinearEquiv.map_smul, smul_eq_mul]
  | oneS D hD h1 =>
    apply tlQuot_smul_id_injective
    rw [zero_smul, ← evalModel_closed hn, (evalModel_parity hn D hD).right (by omega)]
  | tlBase D hD h0 v hv =>
    apply tlQuot_smul_id_injective
    rw [← evalModel_closed hn,
      eval_congr_of_sCount_zero (modelGen hn)
        (fun g ↦ (tlQuotToEvalModel n hn).toFun (algGenTL n g)) (modelGen_F hn) (modelGen_U hn)
        D h0,
      ← PExpr.eval_map (tlQuotToEvalModel n hn) (algGenTL n) D, tlQuotToEvalModel_fst, hv]

/-- Uniqueness part of **Theorem 3.8 (`thm:algorithm-well-defined`)**: two runs on the same
closed diagram, with any choices of pairs of `S` boxes, arcs, attachment points and order, return
the same number. Existence of a run is `evalAlgorithm_exists`; both together are
`evalAlgorithm_existsUnique`. -/
theorem evalAlgorithm_well_defined (n : ℕ) (hn : 2 ≤ n) {D : PExpr (AlgGen n) 0 0} {v₁ v₂ : ℂ}
    (h₁ : EvalAlgorithm n hn D v₁) (h₂ : EvalAlgorithm n hn D v₂) : v₁ = v₂ :=
  (evalAlgorithm_sound n hn h₁).trans (evalAlgorithm_sound n hn h₂).symm

/-! ### Diagrams in the generator `S` of Definition 1.1 -/

/-- The box `S` of Definition 1.1 as a box of the algorithm. -/
def d2nToAlgGen {n : ℕ} : ∀ {a b : ℕ}, D2nGen n a b → AlgGen n a b
  | _, _, .S => .S

/-- For a closed diagram `e` in the generator `S` of Definition 1.1, every run of the algorithm
returns the element of `D2nPA n hn` represented by `e`. -/
theorem evalAlgorithm_d2n_sound (n : ℕ) (hn : 2 ≤ n) {e : PExpr (D2nGen n) 0 0} {v : ℂ}
    (h : EvalAlgorithm n hn (PExpr.mapGen d2nToAlgGen e) v) :
    v = d2nEvalClosed n hn (PExpr.eval (D2nPA n hn) (d2nGenEval (genS n hn)) e) := by
  rw [evalAlgorithm_sound n hn h, algEval, PExpr.eval_mapGen]
  congr 2
  funext a b g
  cases g
  rw [d2nGenEval_S]
  rfl

/-! ### Step 3, and two explicit runs -/

lemma isDiagram_pulE (n : ℕ) : ∀ k : ℕ, (pulE n k).IsDiagram
  | 0 => trivial
  | k + 1 => ⟨PExpr.isDiagram_atPos _ _ _ _ trivial,
      PExpr.isDiagram_atPos _ _ _ _ (isDiagram_pulE n k)⟩

lemma isDiagram_cableE (n : ℕ) : ∀ m : ℕ, (cableE n m).IsDiagram
  | 0 => PExpr.isDiagram_cast _ _ trivial
  | m + 1 => ⟨PExpr.isDiagram_atPos _ _ _ _ (isDiagram_pulE n _),
      PExpr.isDiagram_atPos _ _ _ _ (isDiagram_cableE n m)⟩

lemma isDiagram_rotSE (n : ℕ) : ∀ r : ℕ, (rotSE n r).IsDiagram
  | 0 => trivial
  | r + 1 => by rw [rotSE]; exact PExpr.isDiagram_rotE (isDiagram_rotSE n r)

lemma isDiagram_sPairE (n r₁ r₂ m : ℕ) : (sPairE n r₁ r₂ m).IsDiagram :=
  ⟨PExpr.isDiagram_atPos _ _ _ _ (isDiagram_rotSE n r₁),
    PExpr.isDiagram_atPos _ _ _ _ (isDiagram_rotSE n r₂)⟩

lemma isDiagram_fPairE (n m : ℕ) : (fPairE n m).IsDiagram :=
  ⟨PExpr.isDiagram_atPos _ _ _ _ ⟨PExpr.isDiagram_nestedCup _, trivial, trivial⟩,
    PExpr.isDiagram_atPos _ _ _ _ (isDiagram_cableE n m)⟩

lemma algSCount_pulE (n : ℕ) : ∀ k : ℕ, algSCount (pulE n k) = 0
  | 0 => rfl
  | k + 1 => by
    rw [pulE]; simp only [algSCount_comp, algSCount_atPos, algSCount_gen_U, algSCount_pulE n k]

lemma algSCount_cableE (n : ℕ) : ∀ m : ℕ, algSCount (cableE n m) = 0
  | 0 => by rw [cableE]; simp only [algSCount_cast, algSCount_id]
  | m + 1 => by
    rw [cableE]
    simp only [algSCount_comp, algSCount_atPos, algSCount_pulE, algSCount_cableE n m]

lemma algSCount_fPairE (n m : ℕ) : algSCount (fPairE n m) = 0 := by
  rw [fPairE, cupFFE]
  simp only [algSCount_comp, algSCount_atPos, algSCount_nestedCup, algSCount_tensor,
    algSCount_gen_F, algSCount_cableE]

/-- Step 3 can always be carried out on a diagram without `S` boxes. -/
theorem evalAlgorithm_tlBase_exists (n : ℕ) (hn : 2 ≤ n) (D : PExpr (AlgGen n) 0 0)
    (hD : D.IsDiagram) (h0 : algSCount D = 0) :
    EvalAlgorithm n hn D (d2nEvalClosed n hn (algEval n hn D)) := by
  refine .tlBase D hD h0 _ ?_
  have h := evalModel_closed hn D
  rw [eval_congr_of_sCount_zero (modelGen hn)
      (fun g ↦ (tlQuotToEvalModel n hn).toFun (algGenTL n g)) (modelGen_F hn) (modelGen_U hn)
      D h0,
    ← PExpr.eval_map (tlQuotToEvalModel n hn) (algGenTL n) D, tlQuotToEvalModel_fst] at h
  exact h

/-- Closing the legs of `S ⊗ S` pairwise: the closed diagram `tr(S' S)`. -/
def ssClosedE (n : ℕ) : PExpr (AlgGen n) 0 0 :=
  .comp (.id 0) (.comp (PExpr.atPos 0 (sPairE n 0 0 0) 0 rfl rfl)
    (PExpr.cast (by omega) rfl (PExpr.nestedCap _ (4 * n - 4))))

/-- The diagram left by Step 1 on `ssClosedE n`: two `F` boxes joined by `4n - 4` strands, then
closed. -/
def ssReplE (n : ℕ) : PExpr (AlgGen n) 0 0 :=
  .comp (.id 0) (.comp (PExpr.atPos 0 (fPairE n 0) 0 rfl rfl)
    (PExpr.cast (by omega : (4 * n - 4) + (4 * n - 4) = 0 + ((4 * n - 4) + 0 + (4 * n - 4)) + 0)
      rfl (PExpr.nestedCap _ (4 * n - 4))))

lemma algEval_ssReplE (n : ℕ) (hn : 2 ≤ n) : algEval n hn (ssReplE n) = (D2nPA n hn).id 0 := by
  set P := D2nPA n hn
  set k := 4 * n - 4
  have hc := algEval_cableE_zero n hn
  have hu := algEval_cupFFE n hn
  dsimp only [algEval] at hc hu ⊢
  rw [ssReplE, PExpr.eval_comp, PExpr.eval_id, P.id_comp, PExpr.eval_comp, PExpr.eval_atPos,
    fPairE, PExpr.eval_comp, PExpr.eval_atPos, PExpr.eval_atPos, hc, hu, PExpr.eval_cast,
    PExpr.eval_nestedCap, P.atPos_castHom, P.atPos_id_cast, P.castHom_comp_right,
    P.comp_id, P.atPos_zero_zero_cast, P.castHom_trans, P.atPos_zero_zero_cast,
    P.castHom_comp_mid, P.castHom_trans, P.unbendRight_def, P.castHom_comp_mid, P.castHom_trans,
    P.castHom_rfl, P.comp_assoc, ← P.rightTrace_def,
    P.rightTrace_jwPA (d2nPA_delta n hn) (by omega),
    -- the trace index `4n - 4 + 1` is `4n - 3`
    show 4 * n - 4 + 1 = 4 * n - 3 by omega, qNum_top_one hn, one_smul]

/-- Non-vacuity of Step 1: the run on `tr(S' S)` with one pair step returns `[2n - 1]_q`, for
every `n ≥ 2` (with the printed factor the run would return `1 / [2n - 1]_q`). -/
theorem evalAlgorithm_ssClosed (n : ℕ) (hn : 2 ≤ n) :
    EvalAlgorithm n hn (ssClosedE n) (qNum n (2 * n - 1)) := by
  have hY : (PExpr.cast (by omega :
      (4 * n - 4) + (4 * n - 4) = 0 + ((4 * n - 4) + 0 + (4 * n - 4)) + 0)
      rfl (PExpr.nestedCap (AlgGen n) (4 * n - 4))).IsDiagram :=
    PExpr.isDiagram_cast _ _ (PExpr.isDiagram_nestedCap _)
  have hD' : (ssReplE n).IsDiagram :=
    ⟨trivial, PExpr.isDiagram_atPos _ _ _ _ (isDiagram_fPairE n 0), hY⟩
  have h0 : algSCount (ssReplE n) = 0 := by
    rw [ssReplE]
    simp only [algSCount_comp, algSCount_id, algSCount_atPos, algSCount_fPairE, algSCount_cast,
      algSCount_nestedCap]
  have hD : (ssClosedE n).IsDiagram := ⟨trivial, PExpr.isDiagram_atPos _ _ _ _
      ⟨PExpr.isDiagram_atPos _ _ _ _ trivial, PExpr.isDiagram_atPos _ _ _ _ trivial⟩, hY⟩
  have hrun := EvalAlgorithm.pairStep (l := 0) (m := 0) (r := 0) (ssClosedE n) hD (.id 0) _
    trivial hY 0 0 (PRel.refl _) (evalAlgorithm_tlBase_exists n hn (ssReplE n) hD' h0)
  rwa [algEval_ssReplE, d2nEvalClosed_id_zero, pow_zero, mul_one, mul_one] at hrun

/-- Two `S` boxes, the first rotated by one click, with one strand between them (a cup whose
other end lies to the left), closed off by nested caps. -/
def crossedE (n : ℕ) : PExpr (AlgGen n) 0 0 :=
  .comp .cup (.comp (PExpr.atPos 1 (sPairE n 1 0 1) 0 rfl rfl)
    (PExpr.cast (by omega :
        (4 * n - 4 + 1) + (4 * n - 4 + 1) = 1 + ((4 * n - 4) + 1 + (4 * n - 4)) + 0)
      rfl (PExpr.nestedCap _ (4 * n - 4 + 1))))

/-- Non-vacuity of Step 1 with a crossed strand and a rotated box: a run on `crossedE n` whose
pair step has `m = 1` and `r₁ = 1`. By `evalAlgorithm_existsUnique` its value agrees with that of
every other run on `crossedE n`, for instance the one built by `evalAlgorithm_exists`, whose
pair step uses unrotated boxes. -/
theorem evalAlgorithm_crossed_exists (n : ℕ) (hn : 2 ≤ n) :
    ∃ v : ℂ, EvalAlgorithm n hn (crossedE n) (qNum n (2 * n - 1) * Complex.I ^ (1 + 0) * v) := by
  have hY : (PExpr.cast (by omega :
      (4 * n - 4 + 1) + (4 * n - 4 + 1) = 1 + ((4 * n - 4) + 1 + (4 * n - 4)) + 0)
      rfl (PExpr.nestedCap (AlgGen n) (4 * n - 4 + 1))).IsDiagram :=
    PExpr.isDiagram_cast _ _ (PExpr.isDiagram_nestedCap _)
  have hD : (crossedE n).IsDiagram :=
    ⟨trivial, PExpr.isDiagram_atPos _ _ _ _ (isDiagram_sPairE n 1 0 1), hY⟩
  have hD' : (PExpr.comp .cup (.comp (PExpr.atPos 1 (fPairE n 1) 0 rfl rfl)
      (PExpr.cast (by omega :
        (4 * n - 4 + 1) + (4 * n - 4 + 1) = 1 + ((4 * n - 4) + 1 + (4 * n - 4)) + 0)
        rfl (PExpr.nestedCap (AlgGen n) (4 * n - 4 + 1))))).IsDiagram :=
    ⟨trivial, PExpr.isDiagram_atPos _ _ _ _ (isDiagram_fPairE n 1), hY⟩
  have h0 : algSCount (PExpr.comp .cup (.comp (PExpr.atPos 1 (fPairE n 1) 0 rfl rfl)
      (PExpr.cast (by omega :
        (4 * n - 4 + 1) + (4 * n - 4 + 1) = 1 + ((4 * n - 4) + 1 + (4 * n - 4)) + 0)
        rfl (PExpr.nestedCap (AlgGen n) (4 * n - 4 + 1))))) = 0 := by
    simp only [algSCount_comp, algSCount_cup, algSCount_atPos, algSCount_fPairE, algSCount_cast,
      algSCount_nestedCap]
  exact ⟨_, EvalAlgorithm.pairStep (l := 1) (m := 1) (r := 0) (crossedE n) hD .cup _ trivial hY
    1 0 (PRel.refl _) (evalAlgorithm_tlBase_exists n hn _ hD' h0)⟩

/-! ### Runs exist on every closed diagram

Every closed diagram with at least two `S` boxes can be put in the position required by Step 1.
Isolate one `S` box in a layer of its own (`exists_S_layer`), then a second one in the part of
the diagram above or below it. Between the two layers sits a diagram `M`; bending the outputs of
`M` to the right of the upper box down around it (`UnshadedPlanarAlgebra.pair_level`) brings both
boxes to one height, joined by a horizontal arc which crosses the strands between them. -/

namespace UnshadedPlanarAlgebra

variable {P : UnshadedPlanarAlgebra}

/-- Split an offset placement into two nested ones, with arbitrary bookkeeping of the indices. -/
lemma atPos_split {l r l₁ l₂ r₂ r₁ a b k₁ k₂ m₁ m₂ : ℕ} (hl : l = l₁ + l₂) (hr : r = r₂ + r₁)
    (f : P.Hom a b) (h₁ : l + a + r = m₁) (h₂ : l + b + r = m₂)
    (hk₁ : l₂ + a + r₂ = k₁) (hk₂ : l₂ + b + r₂ = k₂)
    (hm₁ : l₁ + k₁ + r₁ = m₁) (hm₂ : l₁ + k₂ + r₁ = m₂) :
    P.atPos l f r h₁ h₂ = P.atPos l₁ (P.atPos l₂ f r₂ hk₁ hk₂) r₁ hm₁ hm₂ := by
  rw [P.atPos_atPos]; exact P.atPos_congr_lr hl hr f h₁ h₂

/-- The `c`-fold zig-zag `id_B ⊗ (id_c ⊗ nestedCup c ; nestedCap c ⊗ id_c)` is the identity. -/
lemma zig_at {B c m₂ : ℕ} (h₁ : B + c + 0 + 0 = B + c) (h₂ : B + c + (c + c) + 0 = m₂)
    (h₃ : B + (c + c) + c = m₂) (h₄ : B + 0 + c = B + c) :
    P.comp (P.atPos (B + c) (P.nestedCup c) 0 h₁ h₂) (P.atPos B (P.nestedCap c) c h₃ h₄) =
      P.id (B + c) := by
  rw [P.atPos_split (l₁ := B) (l₂ := c) (r₂ := 0) (r₁ := 0) (k₁ := c) rfl rfl _ h₁ h₂ (by omega)
      (by omega : c + (c + c) + 0 = c + c + c) (by omega) (by omega),
    P.atPos_split (l := B) (r := c) (l₁ := B) (l₂ := 0) (r₂ := c) (r₁ := 0) (k₂ := c)
      (by omega) (by omega) _ h₃ h₄
      (by omega : 0 + (c + c) + c = c + c + c) (by omega) (by omega) (by omega),
    P.atPos_comp, P.nested_zig_right, P.atPos_id]

/-- Change the name of the middle object of a composite whose first factor is a placement. -/
lemma comp_atPos_mid {l r a b m₁ m₂ m₂' c : ℕ} (f : P.Hom a b) (h₁ : l + a + r = m₁)
    (h₂ : l + b + r = m₂) (h₂' : l + b + r = m₂') (g : P.Hom m₂ c) :
    P.comp (P.atPos l f r h₁ h₂) g =
      P.comp (P.atPos l f r h₁ h₂') (P.castHom (h₂.symm.trans h₂') rfl g) := by
  subst h₂; subst h₂'; rw [P.castHom_rfl]

/-- Bending the last `c` outputs of `M : A → B + c` down to the right. -/
lemma unbend_right {A B c : ℕ} (M : P.Hom A (B + c)) :
    M = P.comp (P.atPos A (P.nestedCup c) 0 (by omega) (by omega : A + (c + c) + 0 = A + c + c))
      (P.atPos 0 (P.comp (P.atPos 0 M c (m₁ := A + c) (by omega)
          (by omega : 0 + (B + c) + c = B + (c + c)))
        (P.atPos B (P.nestedCap c) 0 (m₂ := B) (by omega) (by omega))) c
        (m₁ := A + c + c) (m₂ := B + c) (by omega) (by omega)) := by
  rw [← P.atPos_comp 0 _ _ c (by omega : 0 + (A + c) + c = A + c + c)
      (by omega : 0 + (B + (c + c)) + c = B + (c + c) + c) (by omega : 0 + B + c = B + c),
    P.atPos_atPos, P.atPos_atPos, ← P.comp_assoc]
  have h := P.atPos_comm 0 M 0 (P.nestedCup c) 0 (m₁ := A) (m₂ := B + c)
    (m₂' := A + c + c) (m₃ := B + (c + c) + c) (by omega) (by omega) (by omega) (by omega)
  simp only [Nat.zero_add, Nat.add_zero] at h ⊢
  rw [← h, P.comp_assoc, zig_at, P.comp_id, P.atPos_zero_zero_cast, P.castHom_rfl]

/-- Two boxes `s, t : 0 → k` at different heights, separated by `M`, brought to one height: the
last `r'` outputs of `M` are bent down to the right, so that the `r + r'` strands between the two
boxes are crossed by a horizontal arc joining them. -/
lemma pair_level {l r l' r' k : ℕ} (s t : P.Hom 0 k) (M : P.Hom (l + k + r) (l' + r')) :
    P.comp (P.atPos l s r (m₁ := l + r) (m₂ := l + k + r) (by omega) rfl)
      (P.comp M (P.atPos l' t r' (m₁ := l' + r') (m₂ := l' + k + r') (by omega) rfl)) =
    P.comp (P.atPos (l + r) (P.nestedCup r') 0 (m₁ := l + r) (m₂ := l + (r + r') + r')
        (by omega) (by omega))
      (P.comp (P.atPos l (P.comp (P.atPos 0 s (r + r') (m₁ := r + r') (m₂ := k + (r + r'))
            (by omega) (by omega))
          (P.atPos (k + (r + r')) t 0 (m₂ := k + (r + r') + k) (by omega) (by omega))) r'
          (m₁ := l + (r + r') + r') (m₂ := l + (k + (r + r') + k) + r') (by omega) (by omega))
        (P.atPos 0 (P.comp (P.atPos 0 M r' (m₁ := l + k + r + r') (m₂ := l' + (r' + r'))
            (by omega) (by omega))
          (P.atPos l' (P.nestedCap r') 0 (m₂ := l') (by omega) (by omega))) (k + r')
          (m₁ := l + (k + (r + r') + k) + r') (m₂ := l' + k + r') (by omega) (by omega))) := by
  conv_lhs => rw [unbend_right M]
  have h1 := P.atPos_comm 0 (P.comp (P.atPos 0 M r' (m₁ := l + k + r + r')
      (m₂ := l' + (r' + r')) (by omega) (by omega))
      (P.atPos l' (P.nestedCap r') 0 (m₂ := l') (by omega) (by omega))) 0 t r'
    (m₁ := l + k + r + r' + r') (m₂ := l' + r') (m₂' := l + (k + (r + r') + k) + r')
    (m₃ := l' + k + r') (by omega) (by omega) (by omega) (by omega)
  have h2 := P.atPos_comm l s r (P.nestedCup r') 0
    (m₁ := l + r) (m₂ := l + k + r) (m₂' := l + (r + r') + r') (m₃ := l + k + r + r' + r')
    (by omega) (by omega) (by omega) (by omega)
  simp only [Nat.zero_add, Nat.add_zero] at h1 h2
  rw [P.comp_assoc, h1, ← P.comp_assoc, ← P.comp_assoc, h2]
  rw [← P.atPos_comp l _ _ r' (m₂ := l + (k + (r + r')) + r') (by omega) (by omega) (by omega),
    P.atPos_atPos, P.atPos_atPos]
  simp only [Nat.zero_add, Nat.add_zero, P.comp_assoc]
  rw [comp_atPos_mid (l := l) (r := r + (r' + r')) s _ _
      (by omega : l + k + (r + (r' + r')) = l + (k + (r + r')) + r'),
    ← P.castHom_comp_left, P.castHom_atPos,
    P.atPos_congr_lr rfl (Nat.add_assoc r r' r').symm s,
    P.atPos_congr_lr (by omega : l + k + r + r' = l + (k + (r + r'))) rfl t]

end UnshadedPlanarAlgebra

/-- The free unshaded planar algebra on the boxes `AlgGen n`. -/
abbrev FreeAlg (n : ℕ) : UnshadedPlanarAlgebra := PresentedPA (AlgGen n) (fun _ _ _ _ ↦ False)

/-- Value of an expression in the free planar algebra `FreeAlg n`. -/
abbrev freeEval (n : ℕ) {a b : ℕ} (e : PExpr (AlgGen n) a b) : (FreeAlg n).Hom a b :=
  PExpr.eval (FreeAlg n) PresentedPA.gen e

lemma algIsotopic_iff {n a b : ℕ} {x y : PExpr (AlgGen n) a b} :
    AlgIsotopic x y ↔ freeEval n x = freeEval n y :=
  PresentedPA.eval_eq_iff.symm

/-- Any diagram with an `S` box is isotopic to one where that box sits alone in a layer
`id_l ⊗ S ⊗ id_r`, with diagrams `X` below and `Y` above. -/
theorem exists_S_layer (n : ℕ) : ∀ {a b : ℕ} (e : PExpr (AlgGen n) a b), e.IsDiagram →
    1 ≤ algSCount e →
    ∃ (l r : ℕ) (X : PExpr (AlgGen n) a (l + r)) (Y : PExpr (AlgGen n) (l + (4 * n - 4) + r) b),
      X.IsDiagram ∧ Y.IsDiagram ∧ algSCount X + algSCount Y + 1 = algSCount e ∧
      freeEval n e = (FreeAlg n).comp (freeEval n X) ((FreeAlg n).comp
        ((FreeAlg n).atPos l (PresentedPA.gen AlgGen.S) r (by omega) rfl) (freeEval n Y))
  | _, _, .zero, h, _ => h.elim
  | _, _, .add _ _, h, _ => h.elim
  | _, _, .neg _, h, _ => h.elim
  | _, _, .smul _ _, h, _ => h.elim
  | _, _, .id _, _, hc => by simp only [algSCount_id] at hc; omega
  | _, _, .cup, _, hc => by simp only [algSCount_cup] at hc; omega
  | _, _, .cap, _, hc => by simp only [algSCount_cap] at hc; omega
  | _, _, .gen .F, _, hc => by simp only [algSCount_gen_F] at hc; omega
  | _, _, .gen .U, _, hc => by simp only [algSCount_gen_U] at hc; omega
  | _, _, .gen .S, _, _ => by
    refine ⟨0, 0, .id 0, PExpr.cast (by omega) rfl (.id _), trivial,
      PExpr.isDiagram_cast _ _ trivial, ?_, ?_⟩
    · simp only [algSCount_id, algSCount_cast, algSCount_gen_S]
    · simp only [freeEval]
      rw [PExpr.eval_id, PExpr.eval_cast, PExpr.eval_id, PExpr.eval_gen, (FreeAlg n).id_comp,
        (FreeAlg n).atPos_zero_zero_cast, (FreeAlg n).castHom_comp, (FreeAlg n).comp_id,
        (FreeAlg n).castHom_rfl]
  | _, _, .comp x y, hD, hc => by
    obtain ⟨hx, hy⟩ := hD
    by_cases h : 1 ≤ algSCount x
    · obtain ⟨l, r, X, Y, hX, hY, hcnt, heq⟩ := exists_S_layer n x hx h
      refine ⟨l, r, X, .comp Y y, hX, ⟨hY, hy⟩, ?_, ?_⟩
      · simp only [algSCount_comp] at hcnt ⊢; omega
      · simp only [freeEval] at heq ⊢
        rw [PExpr.eval_comp, heq, PExpr.eval_comp, (FreeAlg n).comp_assoc,
          (FreeAlg n).comp_assoc]
    · have hy1 : 1 ≤ algSCount y := by
        simp only [algSCount_comp] at hc h ⊢; omega
      obtain ⟨l, r, X, Y, hX, hY, hcnt, heq⟩ := exists_S_layer n y hy hy1
      refine ⟨l, r, .comp x X, Y, ⟨hx, hX⟩, hY, ?_, ?_⟩
      · simp only [algSCount_comp] at hcnt h hc ⊢; omega
      · simp only [freeEval] at heq ⊢
        rw [PExpr.eval_comp, heq, PExpr.eval_comp, (FreeAlg n).comp_assoc]
  | _, _, .tensor (a₁ := a₁) (b₁ := b₁) (a₂ := a₂) (b₂ := b₂) x y, hD, hc => by
    obtain ⟨hx, hy⟩ := hD
    by_cases h : 1 ≤ algSCount x
    · obtain ⟨l, r, X, Y, hX, hY, hcnt, heq⟩ := exists_S_layer n x hx h
      refine ⟨l, r + a₂, PExpr.atPos 0 X a₂ (by omega) (by omega),
        .comp (PExpr.atPos 0 Y a₂ (by omega) (by omega : 0 + b₁ + a₂ = b₁ + a₂))
          (PExpr.atPos b₁ y 0 (by omega) (by omega)),
        PExpr.isDiagram_atPos _ _ _ _ hX, ?_, ?_, ?_⟩
      · exact ⟨PExpr.isDiagram_atPos _ _ _ _ hY, PExpr.isDiagram_atPos _ _ _ _ hy⟩
      · simp only [algSCount_comp, algSCount_tensor, algSCount_atPos] at hcnt ⊢; omega
      · simp only [freeEval] at heq ⊢
        rw [PExpr.eval_tensor, (FreeAlg n).tensor_eq_comp_atPos, heq]
        simp only [PExpr.eval_comp, PExpr.eval_atPos]
        rw [← (FreeAlg n).atPos_comp 0 _ _ a₂ (m₂ := l + (r + a₂)) (by omega) (by omega)
            (by omega),
          ← (FreeAlg n).atPos_comp 0 _ _ a₂ (m₂ := l + (4 * n - 4) + (r + a₂)) (by omega)
            (by omega) (by omega),
          (FreeAlg n).atPos_atPos, (FreeAlg n).atPos_congr_lr (Nat.zero_add l) rfl,
          (FreeAlg n).comp_assoc, (FreeAlg n).comp_assoc]
    · have hy1 : 1 ≤ algSCount y := by
        simp only [algSCount_tensor] at hc h ⊢; omega
      obtain ⟨l, r, X, Y, hX, hY, hcnt, heq⟩ := exists_S_layer n y hy hy1
      refine ⟨b₁ + l, r, .comp (PExpr.atPos 0 x a₂ (by omega) (by omega : 0 + b₁ + a₂ = b₁ + a₂))
          (PExpr.atPos b₁ X 0 (by omega) (by omega)),
        PExpr.atPos b₁ Y 0 (by omega) (by omega),
        ?_, PExpr.isDiagram_atPos _ _ _ _ hY, ?_, ?_⟩
      · exact ⟨PExpr.isDiagram_atPos _ _ _ _ hx, PExpr.isDiagram_atPos _ _ _ _ hX⟩
      · simp only [algSCount_comp, algSCount_tensor, algSCount_atPos] at hcnt h hc ⊢; omega
      · simp only [freeEval] at heq ⊢
        rw [PExpr.eval_tensor, (FreeAlg n).tensor_eq_comp_atPos, heq]
        simp only [PExpr.eval_comp, PExpr.eval_atPos]
        rw [← (FreeAlg n).atPos_comp b₁ _ _ 0 (m₂ := b₁ + l + r) (by omega) (by omega)
            (by omega),
          ← (FreeAlg n).atPos_comp b₁ _ _ 0 (m₂ := b₁ + l + (4 * n - 4) + r) (by omega)
            (by omega) (by omega),
          (FreeAlg n).atPos_atPos, (FreeAlg n).atPos_congr_lr rfl (Nat.add_zero r),
          (FreeAlg n).comp_assoc]

/-- Two `S` layers separated by a diagram `M` give the position required by Step 1. -/
theorem exists_S_pair_of_layers (n : ℕ) {l r l' r' : ℕ} (D : PExpr (AlgGen n) 0 0)
    (X₀ : PExpr (AlgGen n) 0 (l + r)) (M : PExpr (AlgGen n) (l + (4 * n - 4) + r) (l' + r'))
    (Y₀ : PExpr (AlgGen n) (l' + (4 * n - 4) + r') 0)
    (hX₀ : X₀.IsDiagram) (hM : M.IsDiagram) (hY₀ : Y₀.IsDiagram)
    (heq : freeEval n D = (FreeAlg n).comp (freeEval n X₀) ((FreeAlg n).comp
      ((FreeAlg n).atPos l (PresentedPA.gen AlgGen.S) r (by omega) rfl) ((FreeAlg n).comp
        (freeEval n M) ((FreeAlg n).comp
          ((FreeAlg n).atPos l' (PresentedPA.gen AlgGen.S) r' (by omega) rfl) (freeEval n Y₀))))) :
    ∃ (l m r : ℕ) (X : PExpr (AlgGen n) 0 (l + m + r))
      (Y : PExpr (AlgGen n) (l + ((4 * n - 4) + m + (4 * n - 4)) + r) 0),
      X.IsDiagram ∧ Y.IsDiagram ∧
      algSCount X + algSCount Y = algSCount X₀ + algSCount M + algSCount Y₀ ∧
      AlgIsotopic D (.comp X (.comp (PExpr.atPos l (sPairE n 0 0 m) r rfl rfl) Y)) := by
  refine ⟨l, r + r', r',
    .comp X₀ (PExpr.atPos (l + r) (PExpr.nestedCup _ r') 0 (by omega)
      (by omega : l + r + (r' + r') + 0 = l + (r + r') + r')),
    .comp (PExpr.atPos 0 (.comp (PExpr.atPos 0 M r' (m₁ := l + (4 * n - 4) + r + r') (by omega)
        (by omega : 0 + (l' + r') + r' = l' + (r' + r')))
      (PExpr.atPos l' (PExpr.nestedCap _ r') 0 (m₂ := l') (by omega) (by omega))) ((4 * n - 4) + r')
        (by omega) (by omega)) Y₀, ?_, ?_, ?_, ?_⟩
  · exact ⟨hX₀, PExpr.isDiagram_atPos _ _ _ _ (PExpr.isDiagram_nestedCup _)⟩
  · exact ⟨PExpr.isDiagram_atPos _ _ _ _ ⟨PExpr.isDiagram_atPos _ _ _ _ hM,
      PExpr.isDiagram_atPos _ _ _ _ (PExpr.isDiagram_nestedCap _)⟩, hY₀⟩
  · simp only [algSCount_comp, algSCount_atPos, algSCount_nestedCup, algSCount_nestedCap]
    omega
  · rw [algIsotopic_iff, heq]
    have key := congrArg (fun z ↦ (FreeAlg n).comp (freeEval n X₀) ((FreeAlg n).comp z
      (freeEval n Y₀))) ((FreeAlg n).pair_level (PresentedPA.gen AlgGen.S)
        (PresentedPA.gen AlgGen.S) (freeEval n M) (l := l) (r := r) (l' := l') (r' := r'))
    simp only [freeEval, (FreeAlg n).comp_assoc] at key ⊢
    rw [key]
    simp only [PExpr.eval_comp, PExpr.eval_atPos, PExpr.eval_nestedCup, PExpr.eval_nestedCap,
      sPairE, rotSE, PExpr.eval_gen, (FreeAlg n).comp_assoc]

/-- Every closed diagram with at least two `S` boxes can be put in the position required by
Step 1 of the algorithm. -/
theorem exists_S_pair (n : ℕ) (D : PExpr (AlgGen n) 0 0) (hD : D.IsDiagram)
    (h2 : 2 ≤ algSCount D) :
    ∃ (l m r : ℕ) (X : PExpr (AlgGen n) 0 (l + m + r))
      (Y : PExpr (AlgGen n) (l + ((4 * n - 4) + m + (4 * n - 4)) + r) 0),
      X.IsDiagram ∧ Y.IsDiagram ∧ algSCount X + algSCount Y + 2 = algSCount D ∧
      AlgIsotopic D (.comp X (.comp (PExpr.atPos l (sPairE n 0 0 m) r rfl rfl) Y)) := by
  obtain ⟨l, r, X₁, Y₁, hX₁, hY₁, hc₁, he₁⟩ := exists_S_layer n D hD (by omega)
  by_cases hY : 1 ≤ algSCount Y₁
  · obtain ⟨l', r', X₂, Y₂, hX₂, hY₂, hc₂, he₂⟩ := exists_S_layer n Y₁ hY₁ hY
    obtain ⟨l₀, m₀, r₀, X, Y, hX, hY', hc, hiso⟩ := exists_S_pair_of_layers n D X₁ X₂ Y₂ hX₁ hX₂ hY₂
      (by rw [he₁, he₂])
    exact ⟨l₀, m₀, r₀, X, Y, hX, hY', by omega, hiso⟩
  · obtain ⟨l', r', X₂, Y₂, hX₂, hY₂, hc₂, he₂⟩ := exists_S_layer n X₁ hX₁ (by omega)
    obtain ⟨l₀, m₀, r₀, X, Y, hX, hY', hc, hiso⟩ := exists_S_pair_of_layers n D X₂ Y₂ Y₁ hX₂ hY₂ hY₁
      (by rw [he₁, he₂]; simp only [(FreeAlg n).comp_assoc])
    exact ⟨l₀, m₀, r₀, X, Y, hX, hY', by omega, hiso⟩

/-- Some run of the evaluation algorithm exists on every closed diagram. -/
theorem evalAlgorithm_exists (n : ℕ) (hn : 2 ≤ n) (D : PExpr (AlgGen n) 0 0)
    (hD : D.IsDiagram) : ∃ v : ℂ, EvalAlgorithm n hn D v := by
  suffices h : ∀ c : ℕ, ∀ D : PExpr (AlgGen n) 0 0, D.IsDiagram → algSCount D = c →
      ∃ v : ℂ, EvalAlgorithm n hn D v from h _ D hD rfl
  intro c
  induction c using Nat.strong_induction_on with
  | _ c ih =>
    intro D hD hc
    rcases (by omega : c = 0 ∨ c = 1 ∨ 2 ≤ c) with h | h | h
    · exact ⟨_, evalAlgorithm_tlBase_exists n hn D hD (hc.trans h)⟩
    · exact ⟨0, .oneS D hD (hc.trans h)⟩
    · obtain ⟨l, m, r, X, Y, hX, hY, hcnt, hiso⟩ := exists_S_pair n D hD (by omega)
      obtain ⟨v, hv⟩ := ih (algSCount X + algSCount Y) (by omega)
        (.comp X (.comp (PExpr.atPos l (fPairE n m) r rfl rfl) Y))
        ⟨hX, PExpr.isDiagram_atPos _ _ _ _ (isDiagram_fPairE n m), hY⟩
        (by simp only [algSCount_comp, algSCount_atPos, algSCount_fPairE]; omega)
      exact ⟨_, .pairStep D hD X Y hX hY 0 0 hiso hv⟩

/-- **Theorem 3.8 (`thm:algorithm-well-defined`)**: on every closed diagram the evaluation
algorithm can be run, and all runs, whatever pairs, arcs, attachment points and order are
chosen, return the same number. -/
theorem evalAlgorithm_existsUnique (n : ℕ) (hn : 2 ≤ n) (D : PExpr (AlgGen n) 0 0)
    (hD : D.IsDiagram) : ∃! v : ℂ, EvalAlgorithm n hn D v := by
  obtain ⟨v, hv⟩ := evalAlgorithm_exists n hn D hD
  exact ⟨v, hv, fun w hw ↦ evalAlgorithm_well_defined n hn hw hv⟩

/-- **Theorem 3.8** for diagrams in the generator `S` of Definition 1.1: the algorithm returns
exactly one value, which is the element of `D2nPA n hn` represented by the diagram
(`evalAlgorithm_d2n_sound`). -/
theorem evalAlgorithm_d2n_existsUnique (n : ℕ) (hn : 2 ≤ n) {e : PExpr (D2nGen n) 0 0}
    (he : e.IsDiagram) : ∃! v : ℂ, EvalAlgorithm n hn (PExpr.mapGen d2nToAlgGen e) v :=
  evalAlgorithm_existsUnique n hn _ (PExpr.isDiagram_mapGen _ he)


/-! ### The factor in Step 1 -/

/-- The factor in Step 1 is `[2n - 1]_q`, not `1 / [2n - 1]_q`: at `n = 2`, closing two `S` boxes
(`tr(S' S)`, whose replacement `tr(f^{(4)})` is `[5]_q = 1`) gives `[3]_q = 2`, not `1 / 2`. -/
theorem trace_SS_ne_inv_qNum :
    d2nEvalClosed 2 (by decide)
        ((D2nPA 2 (by decide)).rightTrace ((D2nPA 2 (by decide)).comp (genSDown 2 (by decide))
          (genS 2 (by decide)))) ≠
      (qNum 2 3)⁻¹ := by
  rw [d2nEvalClosed_rightTrace_twoS 2 (by decide)]
  have hq3 : qNum 2 3 = (2 : ℂ) := by
    rw [qNum_eq_ofReal, qNumReal_eq_sin_div (by decide)]
    have h1 : ((3 : ℕ) : ℝ) * (Real.pi / ((4 * 2 - 2 : ℕ) : ℝ)) = Real.pi / 2 := by
      norm_num; ring
    have h2 : Real.pi / ((4 * 2 - 2 : ℕ) : ℝ) = Real.pi / 6 := by norm_num
    rw [h1, h2, Real.sin_pi_div_two, Real.sin_pi_div_six]
    norm_num
  rw [hq3]
  norm_num

end Papers.arxiv_0808_0764
