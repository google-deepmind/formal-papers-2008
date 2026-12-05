module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ufuk Topcu, Kenneth Hsu, and Kameshwar Poolla, "On Base Station Localization for State Estimation
over Lossy Networks", arXiv:0809.4089 (v1), https://arxiv.org/abs/0809.4089. Original paper
copyright (c) 2008 the author(s), licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties (see Sections 5-6 of
https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Data.Matrix.ColumnRowPartitioned

import PaperLib.Analysis.Matrix.Loewner.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Convex.Deriv

/-!
# Loewner Matrix Concavity, Entrywise Matrix Calculus, and Endpoint Minimization

For real symmetric matrices ordered by the Loewner cone, this module develops the quadratic-form
characterization of Loewner concavity, norm-free entrywise matrix derivatives on subsets of `ℝ`,
the Boyd–Vandenberghe second-derivative criterion for matrix concavity, the two-sensor
bilinear-linear matrix calculus and direct concavity decomposition on `[0, 1]`, homogeneous `2 × 2`
block-matrix inversion identities and Loewner bounds, and endpoint Loewner minimization (`IsLeast`)
on `[0, 1]`.

## Main declarations

All declarations below live in `namespace Papers.«arxiv-0809.4089»`:

- `posSemidef_iff_isSymm_and_forall_dotProduct_mulVec_nonneg`,
  `concaveOn_matrix_iff_forall_dotProduct_mulVec`: quadratic-form characterizations of real positive
  semidefiniteness and Loewner matrix concavity.
- `entryDerivWithin`, `entryDerivWithin2`, `entryDerivWithin_const`, `entryDerivWithin_add`,
  `entryDerivWithin_sub`, `entryDerivWithin_smul_const`, `entryDerivWithin2_smul_const`,
  `concaveOn_matrix_of_entryDerivWithin2_nonpos`: entrywise matrix derivatives and the
  second-derivative criterion for Loewner matrix concavity.
- `derivWithin_Icc_nonpos_of_antitoneOn`, `derivWithin2_Icc_nonneg_of_convexOn`: derivative sign
  lemmas for antitone and convex functions on `[0, 1]`.
- `twoSensorMatrixCombo`, `twoSensorMatrixCombo_same`, `entryDerivWithin2_twoSensorMatrixCombo`,
  `entryDerivWithin2_twoSensorMatrixCombo_same`, `entryDerivWithin2_twoSensorMatrixCombo_nonpos`,
  `concaveOn_twoSensorMatrixCombo_of_deriv2`, `concaveOn_twoSensorMatrixCombo`: two-sensor matrix
  combination, exact five-term and homogeneous four-term second-derivative identities,
  second-derivative concavity proof, and differentiability-free convex-antitone concavity theorem.
- `posDef_fromBlocks_add`, `fromRows_transpose_mul_fromBlocks_inv_mul_fromRows`,
  `posSemidef_transpose_mul_add_inv_mul`, `transpose_mul_add_inv_mul_le_half`,
  `transpose_mul_add_half_inv_mul_le_two_smul`: homogeneous `2 × 2` block-matrix positive
  definiteness, stacked-row quadratic-over-linear reduction to `X + (1 / 2) • R`, and Loewner
  comparison inequalities.
- `isLeast_Icc_zero_of_concaveOn_of_le`, `isLeast_Icc_one_of_concaveOn_of_le`,
  `isLeast_Icc_zero_and_one_of_concaveOn_of_eq`: endpoint Loewner minimization for matrix concave
  maps on `[0, 1]`.

## Source correspondence

- Section 3.2 (The 2 Sensor Case): `derivWithin_Icc_nonpos_of_antitoneOn`,
  `derivWithin2_Icc_nonneg_of_convexOn`, `twoSensorMatrixCombo`, `twoSensorMatrixCombo_def`,
  `twoSensorMatrixCombo_apply`.
- Section 3.2.1 (Vector-valued Measurements, Same Covariances) and Proposition 1:
  `posSemidef_iff_isSymm_and_forall_dotProduct_mulVec_nonneg`,
  `concaveOn_matrix_iff_forall_dotProduct_mulVec`, `entryDerivWithin`, `entryDerivWithin_def`,
  `entryDerivWithin_apply`, `entryDerivWithin2`, `entryDerivWithin2_def`,
  `entryDerivWithin2_apply`, `entryDerivWithin_const`, `entryDerivWithin_add`,
  `entryDerivWithin_sub`, `entryDerivWithin_smul_const`, `entryDerivWithin2_smul_const`,
  `concaveOn_matrix_of_entryDerivWithin2_nonpos`, `twoSensorMatrixCombo_same`,
  `entryDerivWithin2_twoSensorMatrixCombo_same`, `posDef_fromBlocks_add`,
  `fromRows_transpose_mul_fromBlocks_inv_mul_fromRows`, `posSemidef_transpose_mul_add_inv_mul`,
  `transpose_mul_add_inv_mul_le_half`, `transpose_mul_add_half_inv_mul_le_two_smul`.
- Corollary 1: `isLeast_Icc_zero_of_concaveOn_of_le`, `isLeast_Icc_one_of_concaveOn_of_le`,
  `isLeast_Icc_zero_and_one_of_concaveOn_of_eq`.
- Section 3.2.2 (Scalar-valued Measurements), Lemma 1, and Proposition 2:
  `entryDerivWithin2_twoSensorMatrixCombo`, `entryDerivWithin2_twoSensorMatrixCombo_nonpos`,
  `concaveOn_twoSensorMatrixCombo_of_deriv2`, `concaveOn_twoSensorMatrixCombo`.

## Formalization notes

- In Section 3.2.1, the unnumbered expected-covariance display preceding Proposition 1 interchanges
  the matrices multiplying `f(d) f(1 - d)` and `f(d) - 2 f(d) f(1 - d) + f(1 - d)` relative to the
  preceding probability table and the proof of Proposition 1; `twoSensorMatrixCombo_same`
  formalizes the table-consistent expression used in the proof.
- In Section 3.2.2, Lemma 1 and the proof of Proposition 2 write `M_0 - M_1 - M_2 ⪰ 0`
  (`M_1 + M_2 - M_0 ⪯ 0`), whereas nonpositivity of the term
  `-2 f'(d) f'(1 - d) (M_1 + M_2 - M_0)` requires `0 ≤ M₁ + M₂ - M₀` (subadditivity of the joint
  information gain relative to the sum of single-sensor gains), as formalized in
  `entryDerivWithin2_twoSensorMatrixCombo_nonpos`, `concaveOn_twoSensorMatrixCombo_of_deriv2`, and
  `concaveOn_twoSensorMatrixCombo`. Moreover, `concaveOn_twoSensorMatrixCombo` establishes Loewner
  concavity directly for any convex antitone `f : [0, 1] → [0, 1]` without assuming twice
  differentiability or `f(0) = 1`.
-/

@[expose] public section

open Matrix Set
open scoped Matrix MatrixOrder

namespace Papers.arxiv_0809_4089

/-! ### Quadratic-Form Characterization of Loewner Order and Matrix Concavity -/

section QuadraticForm

variable {n : Type*} [Fintype n]

/-- A real `n × n` matrix `M` is positive semidefinite if and only if it is symmetric and its
quadratic form `x ⬝ᵥ (M *ᵥ x)` is nonnegative for every `x : n → ℝ`. -/
theorem posSemidef_iff_isSymm_and_forall_dotProduct_mulVec_nonneg {M : Matrix n n ℝ} :
    M.PosSemidef ↔ M.IsSymm ∧ ∀ x : n → ℝ, 0 ≤ x ⬝ᵥ (M *ᵥ x) := by
  simpa [IsHermitian, conjTranspose_eq_transpose_of_trivial, IsSymm] using
    (posSemidef_iff_dotProduct_mulVec (M := M))

/-- A symmetric-matrix-valued map `J : ℝ → Matrix n n ℝ` on a convex set `D` is Loewner concave on
`D` if and only if every scalar quadratic form `d ↦ x ⬝ᵥ (J d *ᵥ x)` is concave on `D`. -/
theorem concaveOn_matrix_iff_forall_dotProduct_mulVec {D : Set ℝ} (hD : Convex ℝ D)
    {J : ℝ → Matrix n n ℝ} (hSymm : ∀ d ∈ D, (J d).IsSymm) :
    ConcaveOn ℝ D J ↔ ∀ x : n → ℝ, ConcaveOn ℝ D (fun d ↦ x ⬝ᵥ (J d *ᵥ x)) := by
  constructor
  · intro hJ x
    refine ⟨hD, fun d₁ hd₁ d₂ hd₂ a b ha hb hab ↦ ?_⟩
    have hle := hJ.2 hd₁ hd₂ ha hb hab
    have hpsd := (posSemidef_iff_isSymm_and_forall_dotProduct_mulVec_nonneg.mp
      (Matrix.le_iff.mp hle)).2 x
    simp only [sub_mulVec, add_mulVec, smul_mulVec, dotProduct_sub, dotProduct_add,
      dotProduct_smul, smul_eq_mul] at hpsd ⊢
    linarith
  · intro h
    refine ⟨hD, fun d₁ hd₁ d₂ hd₂ a b ha hb hab ↦ ?_⟩
    rw [Matrix.le_iff, posSemidef_iff_isSymm_and_forall_dotProduct_mulVec_nonneg]
    refine ⟨?_, fun x ↦ ?_⟩
    · exact (hSymm _ (hD hd₁ hd₂ ha hb hab)).sub
        (((hSymm d₁ hd₁).smul a).add ((hSymm d₂ hd₂).smul b))
    · have hx := (h x).2 hd₁ hd₂ ha hb hab
      simp only [sub_mulVec, add_mulVec, smul_mulVec, dotProduct_sub, dotProduct_add,
        dotProduct_smul, smul_eq_mul] at hx ⊢
      linarith

end QuadraticForm

/-! ### Entrywise Matrix Derivatives and Boyd–Vandenberghe Second-Derivative Concavity Criterion -/

section EntryDeriv

variable {m n : Type*}

/-- Entrywise derivative of a matrix-valued map `J : ℝ → Matrix m n ℝ` within a set `s ⊆ ℝ` at
`d : ℝ`. -/
noncomputable def entryDerivWithin (J : ℝ → Matrix m n ℝ) (s : Set ℝ) (d : ℝ) : Matrix m n ℝ :=
  Matrix.of fun i j ↦ derivWithin (fun t ↦ J t i j) s d

/-- Definitional expansion of `entryDerivWithin`. -/
lemma entryDerivWithin_def (J : ℝ → Matrix m n ℝ) (s : Set ℝ) (d : ℝ) :
    entryDerivWithin J s d = Matrix.of fun i j ↦ derivWithin (fun t ↦ J t i j) s d :=
  rfl

@[simp, grind =]
lemma entryDerivWithin_apply (J : ℝ → Matrix m n ℝ) (s : Set ℝ) (d : ℝ) (i : m) (j : n) :
    entryDerivWithin J s d i j = derivWithin (fun t ↦ J t i j) s d :=
  rfl

/-- Iterated entrywise second derivative of `J : ℝ → Matrix m n ℝ` within `s ⊆ ℝ` at `d : ℝ`. -/
noncomputable def entryDerivWithin2 (J : ℝ → Matrix m n ℝ) (s : Set ℝ) (d : ℝ) : Matrix m n ℝ :=
  entryDerivWithin (fun x ↦ entryDerivWithin J s x) s d

/-- Definitional expansion of `entryDerivWithin2`. -/
lemma entryDerivWithin2_def (J : ℝ → Matrix m n ℝ) (s : Set ℝ) (d : ℝ) :
    entryDerivWithin2 J s d = entryDerivWithin (fun x ↦ entryDerivWithin J s x) s d :=
  rfl

@[simp, grind =]
lemma entryDerivWithin2_apply (J : ℝ → Matrix m n ℝ) (s : Set ℝ) (d : ℝ) (i : m) (j : n) :
    entryDerivWithin2 J s d i j = derivWithin (derivWithin (fun t ↦ J t i j) s) s d :=
  rfl

/-- The entrywise derivative of a constant matrix function is `0`. -/
lemma entryDerivWithin_const (M : Matrix m n ℝ) (s : Set ℝ) (d : ℝ) :
    entryDerivWithin (fun _ ↦ M) s d = 0 := by
  ext i j
  simp

/-- Entrywise derivative of a sum of matrix-valued functions whose entries are differentiable
within `s` at `d`. -/
lemma entryDerivWithin_add {J₁ J₂ : ℝ → Matrix m n ℝ} {s : Set ℝ} {d : ℝ}
    (hJ₁ : ∀ i j, DifferentiableWithinAt ℝ (fun t ↦ J₁ t i j) s d)
    (hJ₂ : ∀ i j, DifferentiableWithinAt ℝ (fun t ↦ J₂ t i j) s d) :
    entryDerivWithin (fun t ↦ J₁ t + J₂ t) s d =
      entryDerivWithin J₁ s d + entryDerivWithin J₂ s d := by
  ext i j
  exact derivWithin_fun_add (hJ₁ i j) (hJ₂ i j)

/-- Entrywise derivative of a difference of matrix-valued functions whose entries are
differentiable within `s` at `d`. -/
lemma entryDerivWithin_sub {J₁ J₂ : ℝ → Matrix m n ℝ} {s : Set ℝ} {d : ℝ}
    (hJ₁ : ∀ i j, DifferentiableWithinAt ℝ (fun t ↦ J₁ t i j) s d)
    (hJ₂ : ∀ i j, DifferentiableWithinAt ℝ (fun t ↦ J₂ t i j) s d) :
    entryDerivWithin (fun t ↦ J₁ t - J₂ t) s d =
      entryDerivWithin J₁ s d - entryDerivWithin J₂ s d := by
  ext i j
  exact derivWithin_fun_sub (hJ₁ i j) (hJ₂ i j)

/-- Entrywise derivative of a scalar-valued function multiplying a constant matrix. -/
lemma entryDerivWithin_smul_const {g : ℝ → ℝ} (M : Matrix m n ℝ) {s : Set ℝ} {d : ℝ}
    (hg : DifferentiableWithinAt ℝ g s d) :
    entryDerivWithin (fun t ↦ g t • M) s d = derivWithin g s d • M := by
  ext i j
  exact derivWithin_mul_const hg (M i j)

/-- Iterated entrywise second derivative of a scalar-valued function multiplying a constant
matrix. -/
lemma entryDerivWithin2_smul_const {g : ℝ → ℝ} (M : Matrix m n ℝ) {s : Set ℝ} {d : ℝ}
    (hg : DifferentiableOn ℝ g s)
    (hg' : DifferentiableWithinAt ℝ (derivWithin g s) s d) (hd : d ∈ s) :
    entryDerivWithin2 (fun t ↦ g t • M) s d = derivWithin (derivWithin g s) s d • M := by
  ext i j
  simp only [entryDerivWithin2_apply, Matrix.smul_apply, smul_eq_mul]
  rw [derivWithin_congr (fun x hx ↦ derivWithin_mul_const (hg x hx) (M i j))
    (derivWithin_mul_const (hg d hd) (M i j))]
  exact derivWithin_mul_const hg' (M i j)

end EntryDeriv

section SecondDerivConcavity

/-- Boyd–Vandenberghe second-derivative criterion for Loewner matrix concavity: if `J` takes
symmetric values on a convex set `D ⊆ ℝ`, has twice entrywise differentiable entries within `D`,
and satisfies `entryDerivWithin2 J D d ≤ 0` on `interior D`, then `J` is Loewner concave on `D`. -/
theorem concaveOn_matrix_of_entryDerivWithin2_nonpos {n : Type*} [Finite n] {D : Set ℝ}
    (hD : Convex ℝ D) {J : ℝ → Matrix n n ℝ} (hSymm : ∀ d ∈ D, (J d).IsSymm)
    (hDiff1 : ∀ i j, DifferentiableOn ℝ (fun t ↦ J t i j) D)
    (hDiff2 : ∀ i j, DifferentiableOn ℝ (derivWithin (fun t ↦ J t i j) D) D)
    (hNonpos : ∀ d ∈ interior D, entryDerivWithin2 J D d ≤ 0) :
    ConcaveOn ℝ D J := by
  cases nonempty_fintype n
  rw [concaveOn_matrix_iff_forall_dotProduct_mulVec hD hSymm]
  intro x
  have hquad_eq : ∀ A : Matrix n n ℝ,
      x ⬝ᵥ (A *ᵥ x) = ∑ i, ∑ j, x i * (A i j * x j) := by
    intro A
    simp [dotProduct, mulVec, Finset.mul_sum]
  have hderiv1 : ∀ d ∈ D, HasDerivWithinAt (fun t ↦ x ⬝ᵥ (J t *ᵥ x))
      (x ⬝ᵥ (entryDerivWithin J D d *ᵥ x)) D d := by
    intro d hd
    simp only [hquad_eq, entryDerivWithin_apply]
    exact HasDerivWithinAt.fun_sum fun i _ ↦ HasDerivWithinAt.fun_sum fun j _ ↦
      (((hDiff1 i j d hd).hasDerivWithinAt).mul_const (x j)).const_mul (x i)
  refine concaveOn_of_hasDerivWithinAt2_nonpos hD
    (f' := fun d ↦ x ⬝ᵥ (entryDerivWithin J D d *ᵥ x))
    (f'' := fun d ↦ x ⬝ᵥ (entryDerivWithin2 J D d *ᵥ x))
    (fun d hd ↦ (hderiv1 d hd).continuousWithinAt)
    (fun d hd ↦ (hderiv1 d (interior_subset hd)).mono interior_subset) ?_ ?_
  · intro d hd
    simp only [hquad_eq, entryDerivWithin_apply, entryDerivWithin2_apply]
    exact HasDerivWithinAt.fun_sum fun i _ ↦ HasDerivWithinAt.fun_sum fun j _ ↦
      (((hDiff2 i j d (interior_subset hd)).hasDerivWithinAt.mono interior_subset).mul_const
        (x j)).const_mul (x i)
  · intro d hd
    have hpsd := (posSemidef_iff_isSymm_and_forall_dotProduct_mulVec_nonneg.mp
      (Matrix.le_iff.mp (hNonpos d hd))).2 x
    simp only [zero_sub, neg_mulVec, dotProduct_neg] at hpsd
    linarith

end SecondDerivConcavity

/-! ### Scalar Derivative Signs on `[0, 1]` and Two-Sensor Bilinear-Linear Matrix Calculus -/

section ScalarIccSigns

/-- An antitone function `f : ℝ → ℝ` on `[0, 1]` has nonpositive derivative within `[0, 1]` at
every point `d ∈ [0, 1]`. -/
theorem derivWithin_Icc_nonpos_of_antitoneOn {f : ℝ → ℝ}
    (hf_anti : AntitoneOn f (Icc (0 : ℝ) 1)) {d : ℝ} (hd : d ∈ Icc (0 : ℝ) 1) :
    derivWithin f (Icc 0 1) d ≤ 0 := by
  by_cases hdiff : DifferentiableWithinAt ℝ f (Icc 0 1) d
  · exact hdiff.hasDerivWithinAt.nonpos_of_antitoneOn (uniqueDiffOn_Icc_zero_one d hd).accPt
      hf_anti
  · simp [derivWithin_zero_of_not_differentiableWithinAt hdiff]

/-- A convex function `f : ℝ → ℝ` that is differentiable within `[0, 1]` has nonnegative iterated
second derivative within `[0, 1]` at every point `d ∈ [0, 1]`. -/
theorem derivWithin2_Icc_nonneg_of_convexOn {f : ℝ → ℝ}
    (hf' : DifferentiableOn ℝ f (Icc (0 : ℝ) 1))
    (hf_conv : ConvexOn ℝ (Icc (0 : ℝ) 1) f) {d : ℝ} (hd : d ∈ Icc (0 : ℝ) 1) :
    0 ≤ derivWithin (derivWithin f (Icc 0 1)) (Icc 0 1) d := by
  by_cases hdiff : DifferentiableWithinAt ℝ (derivWithin f (Icc 0 1)) (Icc 0 1) d
  · exact hdiff.hasDerivWithinAt.nonneg_of_monotoneOn (uniqueDiffOn_Icc_zero_one d hd).accPt
      (hf_conv.monotoneOn_derivWithin hf')
  · simp [derivWithin_zero_of_not_differentiableWithinAt hdiff]

end ScalarIccSigns

section TwoSensorCombo

variable {n : Type*}

/-- Two-sensor expected error covariance combination
`S - f(d) f(1 - d) • M₀ - f(d) (1 - f(1 - d)) • M₁ - f(1 - d) (1 - f(d)) • M₂` for base-station
location `d` and packet-arrival probability profile `f`. -/
def twoSensorMatrixCombo (S M₀ M₁ M₂ : Matrix n n ℝ) (f : ℝ → ℝ) (d : ℝ) : Matrix n n ℝ :=
  S - (f d * f (1 - d)) • M₀ - (f d * (1 - f (1 - d))) • M₁ - (f (1 - d) * (1 - f d)) • M₂

/-- Definitional expansion of `twoSensorMatrixCombo`. -/
lemma twoSensorMatrixCombo_def (S M₀ M₁ M₂ : Matrix n n ℝ) (f : ℝ → ℝ) (d : ℝ) :
    twoSensorMatrixCombo S M₀ M₁ M₂ f d =
      S - (f d * f (1 - d)) • M₀ - (f d * (1 - f (1 - d))) • M₁ -
        (f (1 - d) * (1 - f d)) • M₂ :=
  rfl

@[simp, grind =]
lemma twoSensorMatrixCombo_apply (S M₀ M₁ M₂ : Matrix n n ℝ) (f : ℝ → ℝ) (d : ℝ) (i j : n) :
    twoSensorMatrixCombo S M₀ M₁ M₂ f d i j =
      S i j - f d * f (1 - d) * M₀ i j - f d * (1 - f (1 - d)) * M₁ i j -
        f (1 - d) * (1 - f d) * M₂ i j :=
  rfl

/-- Homogeneous specialization of `twoSensorMatrixCombo` when `M₁ = M₂`: the two
single-sensor terms coalesce into `(f d - 2 * f d * f (1 - d) + f (1 - d)) • M₁`. -/
theorem twoSensorMatrixCombo_same (S M₀ M₁ : Matrix n n ℝ) (f : ℝ → ℝ) (d : ℝ) :
    twoSensorMatrixCombo S M₀ M₁ M₁ f d =
      S - (f d * f (1 - d)) • M₀ - (f d - 2 * f d * f (1 - d) + f (1 - d)) • M₁ := by
  ext i j
  simp only [twoSensorMatrixCombo_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

private lemma mapsTo_one_sub_Icc : MapsTo (fun t : ℝ ↦ 1 - t) (Icc 0 1) (Icc 0 1) :=
  fun _ ht ↦ ⟨sub_nonneg.mpr ht.2, sub_le_self 1 ht.1⟩

private lemma hasDerivWithinAt_comp_one_sub {g : ℝ → ℝ} {s : Set ℝ}
    (hs : MapsTo (fun x : ℝ ↦ 1 - x) s s) {t g' : ℝ}
    (hg : HasDerivWithinAt g g' s (1 - t)) :
    HasDerivWithinAt (fun x ↦ g (1 - x)) (-g') s t := by
  have hlin : HasDerivWithinAt (fun x : ℝ ↦ 1 - x) (-1) s t :=
    (hasDerivWithinAt_id t s).const_sub (1 : ℝ)
  have hmul : g' * (-1) = -g' := mul_neg_one g'
  exact hmul ▸ hg.comp t hlin hs

private lemma hasDerivWithinAt_twoSensorCombo_entry (S M₀ M₁ M₂ : Matrix n n ℝ) {f : ℝ → ℝ}
    (hf' : DifferentiableOn ℝ f (Icc (0 : ℝ) 1)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (i j : n) :
    let f' := derivWithin f (Icc 0 1)
    HasDerivWithinAt (fun x ↦ twoSensorMatrixCombo S M₀ M₁ M₂ f x i j)
      (-(f' t * f (1 - t) - f t * f' (1 - t)) * M₀ i j -
        (f' t * (1 - f (1 - t)) + f t * f' (1 - t)) * M₁ i j -
        (-f' (1 - t) * (1 - f t) - f (1 - t) * f' t) * M₂ i j)
      (Icc 0 1) t := by
  intro f'
  have h1t : 1 - t ∈ Icc (0 : ℝ) 1 := mapsTo_one_sub_Icc ht
  have hdf : HasDerivWithinAt f (f' t) (Icc 0 1) t := (hf' t ht).hasDerivWithinAt
  have hdf1 : HasDerivWithinAt (fun x ↦ f (1 - x)) (-f' (1 - t)) (Icc 0 1) t :=
    hasDerivWithinAt_comp_one_sub mapsTo_one_sub_Icc (hf' (1 - t) h1t).hasDerivWithinAt
  have h1f : HasDerivWithinAt (fun x ↦ 1 - f x) (-f' t) (Icc 0 1) t := hdf.const_sub (1 : ℝ)
  have h1f1 : HasDerivWithinAt (fun x ↦ 1 - f (1 - x)) (f' (1 - t)) (Icc 0 1) t :=
    neg_neg (f' (1 - t)) ▸ hdf1.const_sub (1 : ℝ)
  have h0 := (hdf.fun_mul hdf1).mul_const (M₀ i j)
  have h1 := (hdf.fun_mul h1f1).mul_const (M₁ i j)
  have h2 := (hdf1.fun_mul h1f).mul_const (M₂ i j)
  have hS := hasDerivWithinAt_const t (Icc (0 : ℝ) 1) (S i j)
  have hcomb := ((hS.fun_sub h0).fun_sub h1).fun_sub h2
  have hval : 0 - (f' t * f (1 - t) + f t * -f' (1 - t)) * M₀ i j -
      (f' t * (1 - f (1 - t)) + f t * f' (1 - t)) * M₁ i j -
      (-f' (1 - t) * (1 - f t) + f (1 - t) * -f' t) * M₂ i j =
      -(f' t * f (1 - t) - f t * f' (1 - t)) * M₀ i j -
        (f' t * (1 - f (1 - t)) + f t * f' (1 - t)) * M₁ i j -
        (-f' (1 - t) * (1 - f t) - f (1 - t) * f' t) * M₂ i j := by
    ring
  exact hval ▸ hcomb

private lemma hasDerivWithinAt2_twoSensorCombo_entry (S M₀ M₁ M₂ : Matrix n n ℝ) {f : ℝ → ℝ}
    (hf' : DifferentiableOn ℝ f (Icc (0 : ℝ) 1))
    (hf'' : DifferentiableOn ℝ (derivWithin f (Icc 0 1)) (Icc 0 1))
    {d : ℝ} (hd : d ∈ Icc (0 : ℝ) 1) (i j : n) :
    let f' := derivWithin f (Icc 0 1)
    let f'' := derivWithin f' (Icc 0 1)
    HasDerivWithinAt (derivWithin (fun x ↦ twoSensorMatrixCombo S M₀ M₁ M₂ f x i j) (Icc 0 1))
      (f'' d * (f (1 - d) - 1) * M₁ i j + f'' (1 - d) * (f d - 1) * M₂ i j -
        2 * f' d * f' (1 - d) * (M₁ i j + M₂ i j - M₀ i j) +
        f'' d * f (1 - d) * (M₂ i j - M₀ i j) + f d * f'' (1 - d) * (M₁ i j - M₀ i j))
      (Icc 0 1) d := by
  intro f' f''
  have h1d : 1 - d ∈ Icc (0 : ℝ) 1 := mapsTo_one_sub_Icc hd
  have hdf : HasDerivWithinAt f (f' d) (Icc 0 1) d := (hf' d hd).hasDerivWithinAt
  have hdf1 : HasDerivWithinAt (fun x ↦ f (1 - x)) (-f' (1 - d)) (Icc 0 1) d :=
    hasDerivWithinAt_comp_one_sub mapsTo_one_sub_Icc (hf' (1 - d) h1d).hasDerivWithinAt
  have hdf' : HasDerivWithinAt f' (f'' d) (Icc 0 1) d := (hf'' d hd).hasDerivWithinAt
  have hdf1' : HasDerivWithinAt (fun x ↦ f' (1 - x)) (-f'' (1 - d)) (Icc 0 1) d :=
    hasDerivWithinAt_comp_one_sub mapsTo_one_sub_Icc (hf'' (1 - d) h1d).hasDerivWithinAt
  have h1f : HasDerivWithinAt (fun x ↦ 1 - f x) (-f' d) (Icc 0 1) d := hdf.const_sub (1 : ℝ)
  have h1f1 : HasDerivWithinAt (fun x ↦ 1 - f (1 - x)) (f' (1 - d)) (Icc 0 1) d :=
    neg_neg (f' (1 - d)) ▸ hdf1.const_sub (1 : ℝ)
  have h_a0 := (((hdf'.fun_mul hdf1).fun_sub (hdf.fun_mul hdf1')).fun_neg).mul_const (M₀ i j)
  have h_a1 := ((hdf'.fun_mul h1f1).fun_add (hdf.fun_mul hdf1')).mul_const (M₁ i j)
  have h_a2 := (((hdf1'.fun_neg).fun_mul h1f).fun_sub (hdf1.fun_mul hdf')).mul_const (M₂ i j)
  have hraw := (h_a0.fun_sub h_a1).fun_sub h_a2
  have hval :
      -(f'' d * f (1 - d) + f' d * -f' (1 - d) - (f' d * f' (1 - d) + f d * -f'' (1 - d))) *
          M₀ i j -
        (f'' d * (1 - f (1 - d)) + f' d * f' (1 - d) + (f' d * f' (1 - d) + f d * -f'' (1 - d))) *
          M₁ i j -
        (- -f'' (1 - d) * (1 - f d) + -f' (1 - d) * -f' d -
            (-f' (1 - d) * f' d + f (1 - d) * f'' d)) * M₂ i j =
        f'' d * (f (1 - d) - 1) * M₁ i j + f'' (1 - d) * (f d - 1) * M₂ i j -
          2 * f' d * f' (1 - d) * (M₁ i j + M₂ i j - M₀ i j) +
          f'' d * f (1 - d) * (M₂ i j - M₀ i j) + f d * f'' (1 - d) * (M₁ i j - M₀ i j) := by
    ring
  have hcomb : HasDerivWithinAt
      (fun t ↦ -(f' t * f (1 - t) - f t * f' (1 - t)) * M₀ i j -
        (f' t * (1 - f (1 - t)) + f t * f' (1 - t)) * M₁ i j -
        (-f' (1 - t) * (1 - f t) - f (1 - t) * f' t) * M₂ i j)
      (f'' d * (f (1 - d) - 1) * M₁ i j + f'' (1 - d) * (f d - 1) * M₂ i j -
        2 * f' d * f' (1 - d) * (M₁ i j + M₂ i j - M₀ i j) +
        f'' d * f (1 - d) * (M₂ i j - M₀ i j) + f d * f'' (1 - d) * (M₁ i j - M₀ i j))
      (Icc 0 1) d :=
    hval ▸ hraw
  refine hcomb.congr (fun t ht ↦ ?_) ?_
  · exact (hasDerivWithinAt_twoSensorCombo_entry S M₀ M₁ M₂ hf' ht i j).derivWithin
      (uniqueDiffOn_Icc_zero_one t ht)
  · exact (hasDerivWithinAt_twoSensorCombo_entry S M₀ M₁ M₂ hf' hd i j).derivWithin
      (uniqueDiffOn_Icc_zero_one d hd)

/-- Exact five-term entrywise second-derivative identity on `[0, 1]` for the two-sensor matrix
combination `twoSensorMatrixCombo`. -/
theorem entryDerivWithin2_twoSensorMatrixCombo (S M₀ M₁ M₂ : Matrix n n ℝ) {f : ℝ → ℝ}
    (hf' : DifferentiableOn ℝ f (Icc (0 : ℝ) 1))
    (hf'' : DifferentiableOn ℝ (derivWithin f (Icc 0 1)) (Icc 0 1))
    {d : ℝ} (hd : d ∈ Icc (0 : ℝ) 1) :
    let f' := derivWithin f (Icc 0 1)
    let f'' := derivWithin f' (Icc 0 1)
    entryDerivWithin2 (twoSensorMatrixCombo S M₀ M₁ M₂ f) (Icc 0 1) d =
      (f'' d * (f (1 - d) - 1)) • M₁ + (f'' (1 - d) * (f d - 1)) • M₂ -
        (2 * f' d * f' (1 - d)) • (M₁ + M₂ - M₀) +
        (f'' d * f (1 - d)) • (M₂ - M₀) + (f d * f'' (1 - d)) • (M₁ - M₀) := by
  intro f' f''
  ext i j
  rw [entryDerivWithin2_apply,
    (hasDerivWithinAt2_twoSensorCombo_entry S M₀ M₁ M₂ hf' hf'' hd i j).derivWithin
      (uniqueDiffOn_Icc_zero_one d hd)]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  rfl

/-- Exact four-term entrywise second-derivative identity on `[0, 1]` for the homogeneous
two-sensor matrix combination (`M₁ = M₂`). -/
theorem entryDerivWithin2_twoSensorMatrixCombo_same (S M₀ M₁ : Matrix n n ℝ) {f : ℝ → ℝ}
    (hf' : DifferentiableOn ℝ f (Icc (0 : ℝ) 1))
    (hf'' : DifferentiableOn ℝ (derivWithin f (Icc 0 1)) (Icc 0 1))
    {d : ℝ} (hd : d ∈ Icc (0 : ℝ) 1) :
    let f' := derivWithin f (Icc 0 1)
    let f'' := derivWithin f' (Icc 0 1)
    entryDerivWithin2 (twoSensorMatrixCombo S M₀ M₁ M₁ f) (Icc 0 1) d =
      (f'' d * (f (1 - d) - 1)) • M₁ + (f'' (1 - d) * (f d - 1)) • M₁ -
        (2 * f' d * f' (1 - d)) • ((2 : ℝ) • M₁ - M₀) +
        (f'' d * f (1 - d) + f d * f'' (1 - d)) • (M₁ - M₀) := by
  intro f' f''
  rw [entryDerivWithin2_twoSensorMatrixCombo S M₀ M₁ M₁ hf' hf'' hd]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

private lemma smul_nonpos_of_nonpos_of_nonneg {c : ℝ} {M : Matrix n n ℝ}
    (hc : c ≤ 0) (hM : 0 ≤ M) : c • M ≤ 0 := by
  rw [Matrix.le_iff, zero_sub, ← neg_smul]
  exact (Matrix.nonneg_iff_posSemidef.mp hM).smul (neg_nonneg.mpr hc)

private lemma smul_nonpos_of_nonneg_of_le {c : ℝ} {A B : Matrix n n ℝ}
    (hc : 0 ≤ c) (hAB : A ≤ B) : c • (A - B) ≤ 0 := by
  rw [Matrix.le_iff, zero_sub, ← smul_neg, neg_sub]
  exact (Matrix.le_iff.mp hAB).smul hc

/-- Nonpositivity in Loewner order of the second derivative of `twoSensorMatrixCombo` on
`[0, 1]` when `0 ≤ M₁`, `0 ≤ M₂`, `M₁ ≤ M₀`, `M₂ ≤ M₀`, `0 ≤ M₁ + M₂ - M₀`, and
`f : [0, 1] → [0, 1]` is twice differentiable within `[0, 1]`, convex, antitone, and satisfies
`f 0 = 1`. -/
theorem entryDerivWithin2_twoSensorMatrixCombo_nonpos (S : Matrix n n ℝ) {M₀ M₁ M₂ : Matrix n n ℝ}
    {f : ℝ → ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hM₁₀ : M₁ ≤ M₀) (hM₂₀ : M₂ ≤ M₀)
    (hSum : 0 ≤ M₁ + M₂ - M₀) (hf_maps : MapsTo f (Icc 0 1) (Icc 0 1))
    (hf' : DifferentiableOn ℝ f (Icc (0 : ℝ) 1))
    (hf'' : DifferentiableOn ℝ (derivWithin f (Icc 0 1)) (Icc 0 1))
    (hf_conv : ConvexOn ℝ (Icc (0 : ℝ) 1) f) (hf_anti : AntitoneOn f (Icc (0 : ℝ) 1))
    (hf₀ : f 0 = 1) {d : ℝ} (hd : d ∈ Icc (0 : ℝ) 1) :
    entryDerivWithin2 (twoSensorMatrixCombo S M₀ M₁ M₂ f) (Icc 0 1) d ≤ 0 := by
  rw [entryDerivWithin2_twoSensorMatrixCombo S M₀ M₁ M₂ hf' hf'' hd]
  have h1d : 1 - d ∈ Icc (0 : ℝ) 1 := mapsTo_one_sub_Icc hd
  have hfd_nonneg : 0 ≤ f d := (hf_maps hd).1
  have hf1d_nonneg : 0 ≤ f (1 - d) := (hf_maps h1d).1
  have hfd_le_one : f d ≤ 1 := (hf_anti (left_mem_Icc.mpr zero_le_one) hd hd.1).trans_eq hf₀
  have hf1d_le_one : f (1 - d) ≤ 1 :=
    (hf_anti (left_mem_Icc.mpr zero_le_one) h1d h1d.1).trans_eq hf₀
  have hf'_d : derivWithin f (Icc 0 1) d ≤ 0 := derivWithin_Icc_nonpos_of_antitoneOn hf_anti hd
  have hf'_1d : derivWithin f (Icc 0 1) (1 - d) ≤ 0 :=
    derivWithin_Icc_nonpos_of_antitoneOn hf_anti h1d
  have hf''_d : 0 ≤ derivWithin (derivWithin f (Icc 0 1)) (Icc 0 1) d :=
    derivWithin2_Icc_nonneg_of_convexOn hf' hf_conv hd
  have hf''_1d : 0 ≤ derivWithin (derivWithin f (Icc 0 1)) (Icc 0 1) (1 - d) :=
    derivWithin2_Icc_nonneg_of_convexOn hf' hf_conv h1d
  have ht1 : (derivWithin (derivWithin f (Icc 0 1)) (Icc 0 1) d * (f (1 - d) - 1)) • M₁ ≤ 0 :=
    smul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos hf''_d (sub_nonpos.mpr hf1d_le_one)) hM₁
  have ht2 : (derivWithin (derivWithin f (Icc 0 1)) (Icc 0 1) (1 - d) * (f d - 1)) • M₂ ≤ 0 :=
    smul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos hf''_1d (sub_nonpos.mpr hfd_le_one)) hM₂
  have ht3 : 0 ≤ (2 * derivWithin f (Icc 0 1) d * derivWithin f (Icc 0 1) (1 - d)) •
      (M₁ + M₂ - M₀) := by
    rw [Matrix.nonneg_iff_posSemidef]
    have hc : 0 ≤ 2 * derivWithin f (Icc 0 1) d * derivWithin f (Icc 0 1) (1 - d) := by
      rw [mul_assoc]
      exact mul_nonneg zero_le_two (mul_nonneg_of_nonpos_of_nonpos hf'_d hf'_1d)
    exact (Matrix.nonneg_iff_posSemidef.mp hSum).smul hc
  have ht4 : (derivWithin (derivWithin f (Icc 0 1)) (Icc 0 1) d * f (1 - d)) • (M₂ - M₀) ≤ 0 :=
    smul_nonpos_of_nonneg_of_le (mul_nonneg hf''_d hf1d_nonneg) hM₂₀
  have ht5 : (f d * derivWithin (derivWithin f (Icc 0 1)) (Icc 0 1) (1 - d)) • (M₁ - M₀) ≤ 0 :=
    smul_nonpos_of_nonneg_of_le (mul_nonneg hfd_nonneg hf''_1d) hM₁₀
  have h12 : (derivWithin (derivWithin f (Icc 0 1)) (Icc 0 1) d * (f (1 - d) - 1)) • M₁ +
      (derivWithin (derivWithin f (Icc 0 1)) (Icc 0 1) (1 - d) * (f d - 1)) • M₂ ≤ 0 := by
    simpa using add_le_add ht1 ht2
  have h123 : (derivWithin (derivWithin f (Icc 0 1)) (Icc 0 1) d * (f (1 - d) - 1)) • M₁ +
      (derivWithin (derivWithin f (Icc 0 1)) (Icc 0 1) (1 - d) * (f d - 1)) • M₂ -
      (2 * derivWithin f (Icc 0 1) d * derivWithin f (Icc 0 1) (1 - d)) • (M₁ + M₂ - M₀) ≤ 0 := by
    simpa using sub_le_sub h12 ht3
  have h1234 : (derivWithin (derivWithin f (Icc 0 1)) (Icc 0 1) d * (f (1 - d) - 1)) • M₁ +
      (derivWithin (derivWithin f (Icc 0 1)) (Icc 0 1) (1 - d) * (f d - 1)) • M₂ -
      (2 * derivWithin f (Icc 0 1) d * derivWithin f (Icc 0 1) (1 - d)) • (M₁ + M₂ - M₀) +
      (derivWithin (derivWithin f (Icc 0 1)) (Icc 0 1) d * f (1 - d)) • (M₂ - M₀) ≤ 0 := by
    simpa using add_le_add h123 ht4
  simpa using add_le_add h1234 ht5

private lemma isSymm_of_posSemidef {M : Matrix n n ℝ} (hM : M.PosSemidef) : M.IsSymm := by
  simpa [IsHermitian, conjTranspose_eq_transpose_of_trivial, IsSymm] using hM.isHermitian

private lemma isSymm_twoSensorMatrixCombo {S M₀ M₁ M₂ : Matrix n n ℝ} (hS : S.IsSymm)
    (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hM₁₀ : M₁ ≤ M₀) (f : ℝ → ℝ) (d : ℝ) :
    (twoSensorMatrixCombo S M₀ M₁ M₂ f d).IsSymm := by
  have hSymm₁ : M₁.IsSymm := isSymm_of_posSemidef (Matrix.nonneg_iff_posSemidef.mp hM₁)
  have hSymm₂ : M₂.IsSymm := isSymm_of_posSemidef (Matrix.nonneg_iff_posSemidef.mp hM₂)
  have hSymm₀ : M₀.IsSymm := by
    have hdiff : (M₀ - M₁).IsSymm := isSymm_of_posSemidef (Matrix.le_iff.mp hM₁₀)
    simpa using hdiff.add hSymm₁
  exact (((hS.sub (hSymm₀.smul _)).sub (hSymm₁.smul _)).sub (hSymm₂.smul _))

end TwoSensorCombo

section TwoSensorConcavity

variable {n : Type*} [Finite n]

/-- Loewner concavity of `twoSensorMatrixCombo` on `[0, 1]` proved via the entrywise
second-derivative criterion when `f : [0, 1] → [0, 1]` is twice differentiable within `[0, 1]`,
convex, antitone, and satisfies `f 0 = 1`. -/
theorem concaveOn_twoSensorMatrixCombo_of_deriv2 {S M₀ M₁ M₂ : Matrix n n ℝ} {f : ℝ → ℝ}
    (hS : S.IsSymm) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hM₁₀ : M₁ ≤ M₀) (hM₂₀ : M₂ ≤ M₀)
    (hSum : 0 ≤ M₁ + M₂ - M₀) (hf_maps : MapsTo f (Icc 0 1) (Icc 0 1))
    (hf' : DifferentiableOn ℝ f (Icc (0 : ℝ) 1))
    (hf'' : DifferentiableOn ℝ (derivWithin f (Icc 0 1)) (Icc 0 1))
    (hf_conv : ConvexOn ℝ (Icc (0 : ℝ) 1) f) (hf_anti : AntitoneOn f (Icc (0 : ℝ) 1))
    (hf₀ : f 0 = 1) :
    ConcaveOn ℝ (Icc (0 : ℝ) 1) (twoSensorMatrixCombo S M₀ M₁ M₂ f) := by
  refine concaveOn_matrix_of_entryDerivWithin2_nonpos (convex_Icc 0 1)
    (fun d _ ↦ isSymm_twoSensorMatrixCombo hS hM₁ hM₂ hM₁₀ f d)
    (fun i j t ht ↦ (hasDerivWithinAt_twoSensorCombo_entry S M₀ M₁ M₂ hf' ht i j
      |>.differentiableWithinAt))
    (fun i j t ht ↦ (hasDerivWithinAt2_twoSensorCombo_entry S M₀ M₁ M₂ hf' hf'' ht i j
      |>.differentiableWithinAt))
    fun d hd ↦ entryDerivWithin2_twoSensorMatrixCombo_nonpos S hM₁ hM₂ hM₁₀ hM₂₀ hSum hf_maps
      hf' hf'' hf_conv hf_anti hf₀ (interior_subset hd)

/-- Differentiability-free Loewner concavity of `twoSensorMatrixCombo` on `[0, 1]` for any
convex antitone profile `f` mapping `[0, 1]` into `[0, 1]` (without assuming differentiability or
`f 0 = 1`). -/
theorem concaveOn_twoSensorMatrixCombo {S M₀ M₁ M₂ : Matrix n n ℝ} {f : ℝ → ℝ}
    (hS : S.IsSymm) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hM₁₀ : M₁ ≤ M₀) (hM₂₀ : M₂ ≤ M₀)
    (hSum : 0 ≤ M₁ + M₂ - M₀) (hf_maps : MapsTo f (Icc 0 1) (Icc 0 1))
    (hf_conv : ConvexOn ℝ (Icc (0 : ℝ) 1) f) (hf_anti : AntitoneOn f (Icc (0 : ℝ) 1)) :
    ConcaveOn ℝ (Icc (0 : ℝ) 1) (twoSensorMatrixCombo S M₀ M₁ M₂ f) := by
  cases nonempty_fintype n
  rw [concaveOn_matrix_iff_forall_dotProduct_mulVec (convex_Icc 0 1)
    (fun d _ ↦ isSymm_twoSensorMatrixCombo hS hM₁ hM₂ hM₁₀ f d)]
  intro x
  refine ⟨convex_Icc 0 1, fun d₁ hd₁ d₂ hd₂ a b ha hb hab ↦ ?_⟩
  have hd : a • d₁ + b • d₂ ∈ Icc (0 : ℝ) 1 := (convex_Icc 0 1) hd₁ hd₂ ha hb hab
  have h1d₁ : 1 - d₁ ∈ Icc (0 : ℝ) 1 := mapsTo_one_sub_Icc hd₁
  have h1d₂ : 1 - d₂ ∈ Icc (0 : ℝ) 1 := mapsTo_one_sub_Icc hd₂
  have h1_comb : 1 - (a * d₁ + b * d₂) = a * (1 - d₁) + b * (1 - d₂) := by
    linear_combination -hab
  have hu_conv : f (a * d₁ + b * d₂) ≤ a * f d₁ + b * f d₂ := by
    simpa [smul_eq_mul] using hf_conv.2 hd₁ hd₂ ha hb hab
  have hv_conv : f (1 - (a * d₁ + b * d₂)) ≤ a * f (1 - d₁) + b * f (1 - d₂) := by
    rw [h1_comb]
    simpa [smul_eq_mul] using hf_conv.2 h1d₁ h1d₂ ha hb hab
  have hu_bounds := hf_maps hd
  have hv₁_bounds := hf_maps h1d₁
  have hv₂_bounds := hf_maps h1d₂
  have hbar_v_nonneg : 0 ≤ a * f (1 - d₁) + b * f (1 - d₂) :=
    add_nonneg (mul_nonneg ha hv₁_bounds.1) (mul_nonneg hb hv₂_bounds.1)
  have hbar_v_le_one : a * f (1 - d₁) + b * f (1 - d₂) ≤ 1 := by
    calc a * f (1 - d₁) + b * f (1 - d₂)
        ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left hv₁_bounds.2 ha)
            (mul_le_mul_of_nonneg_left hv₂_bounds.2 hb)
      _ = 1 := by linear_combination hab
  have hcheb : 0 ≤ (f d₁ - f d₂) * (f (1 - d₂) - f (1 - d₁)) := by
    rcases le_total d₁ d₂ with hle | hle
    · exact mul_nonneg (sub_nonneg.mpr (hf_anti hd₁ hd₂ hle))
        (sub_nonneg.mpr (hf_anti h1d₂ h1d₁ (sub_le_sub_left hle 1)))
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hf_anti hd₂ hd₁ hle))
        (sub_nonpos.mpr (hf_anti h1d₁ h1d₂ (sub_le_sub_left hle 1)))
  have hqM₁ : 0 ≤ x ⬝ᵥ (M₁ *ᵥ x) :=
    (posSemidef_iff_isSymm_and_forall_dotProduct_mulVec_nonneg.mp
      (Matrix.nonneg_iff_posSemidef.mp hM₁)).2 x
  have hqM₂ : 0 ≤ x ⬝ᵥ (M₂ *ᵥ x) :=
    (posSemidef_iff_isSymm_and_forall_dotProduct_mulVec_nonneg.mp
      (Matrix.nonneg_iff_posSemidef.mp hM₂)).2 x
  have hqSum : 0 ≤ x ⬝ᵥ ((M₁ + M₂ - M₀) *ᵥ x) :=
    (posSemidef_iff_isSymm_and_forall_dotProduct_mulVec_nonneg.mp
      (Matrix.nonneg_iff_posSemidef.mp hSum)).2 x
  have hqM₁₀ : 0 ≤ x ⬝ᵥ ((M₀ - M₁) *ᵥ x) :=
    (posSemidef_iff_isSymm_and_forall_dotProduct_mulVec_nonneg.mp (Matrix.le_iff.mp hM₁₀)).2 x
  have hqM₂₀ : 0 ≤ x ⬝ᵥ ((M₀ - M₂) *ᵥ x) :=
    (posSemidef_iff_isSymm_and_forall_dotProduct_mulVec_nonneg.mp (Matrix.le_iff.mp hM₂₀)).2 x
  have ht1 : 0 ≤ (a * f d₁ + b * f d₂ - f (a * d₁ + b * d₂)) *
      (1 - (a * f (1 - d₁) + b * f (1 - d₂))) * (x ⬝ᵥ (M₁ *ᵥ x)) :=
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hu_conv) (sub_nonneg.mpr hbar_v_le_one)) hqM₁
  have ht2 : 0 ≤ (a * f (1 - d₁) + b * f (1 - d₂) - f (1 - (a * d₁ + b * d₂))) *
      (1 - f (a * d₁ + b * d₂)) * (x ⬝ᵥ (M₂ *ᵥ x)) :=
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hv_conv) (sub_nonneg.mpr hu_bounds.2)) hqM₂
  have ht3 : 0 ≤ a * b * ((f d₁ - f d₂) * (f (1 - d₂) - f (1 - d₁))) *
      (x ⬝ᵥ ((M₁ + M₂ - M₀) *ᵥ x)) :=
    mul_nonneg (mul_nonneg (mul_nonneg ha hb) hcheb) hqSum
  have ht4 : 0 ≤ (a * f d₁ + b * f d₂ - f (a * d₁ + b * d₂)) *
      (a * f (1 - d₁) + b * f (1 - d₂)) * (x ⬝ᵥ ((M₀ - M₂) *ᵥ x)) :=
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hu_conv) hbar_v_nonneg) hqM₂₀
  have ht5 : 0 ≤ (a * f (1 - d₁) + b * f (1 - d₂) - f (1 - (a * d₁ + b * d₂))) *
      f (a * d₁ + b * d₂) * (x ⬝ᵥ ((M₀ - M₁) *ᵥ x)) :=
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hv_conv) hu_bounds.1) hqM₁₀
  simp only [twoSensorMatrixCombo_def, sub_mulVec, add_mulVec, smul_mulVec, dotProduct_sub,
    dotProduct_add, dotProduct_smul, smul_eq_mul] at hqSum hqM₁₀ hqM₂₀ ht1 ht2 ht3 ht4 ht5 ⊢
  have h_ident :
      (x ⬝ᵥ (S *ᵥ x) - f (a * d₁ + b * d₂) * f (1 - (a * d₁ + b * d₂)) * (x ⬝ᵥ (M₀ *ᵥ x)) -
          f (a * d₁ + b * d₂) * (1 - f (1 - (a * d₁ + b * d₂))) * (x ⬝ᵥ (M₁ *ᵥ x)) -
          f (1 - (a * d₁ + b * d₂)) * (1 - f (a * d₁ + b * d₂)) * (x ⬝ᵥ (M₂ *ᵥ x))) -
        (a * (x ⬝ᵥ (S *ᵥ x) - f d₁ * f (1 - d₁) * (x ⬝ᵥ (M₀ *ᵥ x)) -
            f d₁ * (1 - f (1 - d₁)) * (x ⬝ᵥ (M₁ *ᵥ x)) -
            f (1 - d₁) * (1 - f d₁) * (x ⬝ᵥ (M₂ *ᵥ x))) +
          b * (x ⬝ᵥ (S *ᵥ x) - f d₂ * f (1 - d₂) * (x ⬝ᵥ (M₀ *ᵥ x)) -
            f d₂ * (1 - f (1 - d₂)) * (x ⬝ᵥ (M₁ *ᵥ x)) -
            f (1 - d₂) * (1 - f d₂) * (x ⬝ᵥ (M₂ *ᵥ x)))) =
        (a * f d₁ + b * f d₂ - f (a * d₁ + b * d₂)) *
            (1 - (a * f (1 - d₁) + b * f (1 - d₂))) * (x ⬝ᵥ (M₁ *ᵥ x)) +
          (a * f (1 - d₁) + b * f (1 - d₂) - f (1 - (a * d₁ + b * d₂))) *
            (1 - f (a * d₁ + b * d₂)) * (x ⬝ᵥ (M₂ *ᵥ x)) +
          a * b * ((f d₁ - f d₂) * (f (1 - d₂) - f (1 - d₁))) *
            (x ⬝ᵥ (M₁ *ᵥ x) + x ⬝ᵥ (M₂ *ᵥ x) - x ⬝ᵥ (M₀ *ᵥ x)) +
          (a * f d₁ + b * f d₂ - f (a * d₁ + b * d₂)) *
            (a * f (1 - d₁) + b * f (1 - d₂)) * (x ⬝ᵥ (M₀ *ᵥ x) - x ⬝ᵥ (M₂ *ᵥ x)) +
          (a * f (1 - d₁) + b * f (1 - d₂) - f (1 - (a * d₁ + b * d₂))) *
            f (a * d₁ + b * d₂) * (x ⬝ᵥ (M₀ *ᵥ x) - x ⬝ᵥ (M₁ *ᵥ x)) := by
    have hb_eq : b = 1 - a := by linarith
    subst hb_eq
    ring
  linarith

end TwoSensorConcavity

/-! ### Homogeneous `2 × 2` Block-Matrix Inversion and Loewner Chain -/

section HomogeneousBlock

/-- For positive semidefinite `X` and positive definite `R`, the `2 × 2` block matrix
`fromBlocks (X + R) X X (X + R)` is positive definite. -/
theorem posDef_fromBlocks_add {m : Type*} [Finite m] {X R : Matrix m m ℝ}
    (hX : X.PosSemidef) (hR : R.PosDef) :
    (Matrix.fromBlocks (X + R) X X (X + R)).PosDef := by
  cases nonempty_fintype m
  rw [posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun z hz ↦ ?_⟩
  · rw [IsHermitian, fromBlocks_conjTranspose, (hX.isHermitian.add hR.isHermitian).eq,
      hX.isHermitian.eq]
  · let u : m → ℝ := z ∘ Sum.inl
    let v : m → ℝ := z ∘ Sum.inr
    have h_eq : star z ⬝ᵥ (fromBlocks (X + R) X X (X + R) *ᵥ z) =
        star (u + v) ⬝ᵥ (X *ᵥ (u + v)) + star u ⬝ᵥ (R *ᵥ u) + star v ⬝ᵥ (R *ᵥ v) := by
      have hz_sum : Sum.elim u v = z := by ext (i | i) <;> rfl
      rw [← hz_sum]
      simp only [star_trivial, fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
        sumElim_dotProduct_sumElim, add_mulVec, mulVec_add, dotProduct_add, add_dotProduct]
      abel
    rw [h_eq]
    have hX_nonneg : 0 ≤ star (u + v) ⬝ᵥ (X *ᵥ (u + v)) := hX.dotProduct_mulVec_nonneg (u + v)
    have hRu_nonneg : 0 ≤ star u ⬝ᵥ (R *ᵥ u) := hR.posSemidef.dotProduct_mulVec_nonneg u
    have hRv_nonneg : 0 ≤ star v ⬝ᵥ (R *ᵥ v) := hR.posSemidef.dotProduct_mulVec_nonneg v
    have huv_ne : u ≠ 0 ∨ v ≠ 0 := by
      by_contra! h
      apply hz
      ext (i | i)
      · exact congr_fun h.1 i
      · exact congr_fun h.2 i
    rcases huv_ne with hu | hv
    · linarith [hR.dotProduct_mulVec_pos hu]
    · linarith [hR.dotProduct_mulVec_pos hv]

/-- Stacked-row quadratic-over-linear reduction for two identical sensors:
`(fromRows C C)ᵀ * (fromBlocks (X + R) X X (X + R))⁻¹ * fromRows C C =
  Cᵀ * (X + (1 / 2) • R)⁻¹ * C`. -/
theorem fromRows_transpose_mul_fromBlocks_inv_mul_fromRows
    {m n : Type*} [Fintype m] [DecidableEq m]
    {X R : Matrix m m ℝ} (hX : X.PosSemidef) (hR : R.PosDef) (C : Matrix m n ℝ) :
    (Matrix.fromRows C C)ᵀ * (Matrix.fromBlocks (X + R) X X (X + R))⁻¹ * Matrix.fromRows C C =
      Cᵀ * (X + (1 / 2 : ℝ) • R)⁻¹ * C := by
  let B := Matrix.fromBlocks (X + R) X X (X + R)
  let H := X + (1 / 2 : ℝ) • R
  have hB : B.PosDef := posDef_fromBlocks_add hX hR
  have hH : H.PosDef := by
    have hR2 : ((1 / 2 : ℝ) • R).PosDef := hR.smul (by norm_num)
    simpa [H, add_comm] using hR2.add_posSemidef hX
  let _ : Invertible B := hB.isUnit.invertible
  let _ : Invertible H := hH.isUnit.invertible
  let M : Matrix m n ℝ := (1 / 2 : ℝ) • (H⁻¹ * C)
  have hblock_mul : ((X + R) * M + X * M) = C := by
    have h2H : (X + R) + X = (2 : ℝ) • H := by
      ext i j
      simp only [H, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    calc (X + R) * M + X * M
        = ((X + R) + X) * M := (Matrix.add_mul (X + R) X M).symm
      _ = ((2 : ℝ) • H) * ((1 / 2 : ℝ) • (H⁻¹ * C)) := by rw [h2H]
      _ = H * (H⁻¹ * C) := by
            simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
            norm_num
      _ = C := by rw [← Matrix.mul_assoc, Matrix.mul_inv_of_invertible, Matrix.one_mul]
  have hBM : B * Matrix.fromRows M M = Matrix.fromRows C C := by
    rw [Matrix.fromBlocks_mul_fromRows, hblock_mul, add_comm (X * M) ((X + R) * M), hblock_mul]
  have hBinv : B⁻¹ * Matrix.fromRows C C = Matrix.fromRows M M := by
    rw [← hBM, ← Matrix.mul_assoc, Matrix.inv_mul_of_invertible, Matrix.one_mul]
  calc (Matrix.fromRows C C)ᵀ * B⁻¹ * Matrix.fromRows C C
      = (Matrix.fromRows C C)ᵀ * (B⁻¹ * Matrix.fromRows C C) := by rw [Matrix.mul_assoc]
    _ = Matrix.fromCols Cᵀ Cᵀ * Matrix.fromRows M M := by rw [hBinv, Matrix.transpose_fromRows]
    _ = Cᵀ * M + Cᵀ * M := Matrix.fromCols_mul_fromRows Cᵀ Cᵀ M M
    _ = Cᵀ * H⁻¹ * C := by
          simp only [M, Matrix.mul_smul, ← add_smul, Matrix.mul_assoc]
          norm_num

section LoewnerChain

variable {m n : Type*} [Fintype m] [DecidableEq m] [Finite n]

/-- Nonnegativity in Loewner order of the single-sensor information gain term
`Wᵀ * (X + R)⁻¹ * W`. -/
theorem posSemidef_transpose_mul_add_inv_mul {X R : Matrix m m ℝ}
    (hX : X.PosSemidef) (hR : R.PosDef) (W : Matrix m n ℝ) :
    0 ≤ Wᵀ * (X + R)⁻¹ * W := by
  cases nonempty_fintype n
  rw [Matrix.nonneg_iff_posSemidef, ← conjTranspose_eq_transpose_of_trivial]
  exact (hX.add hR.posSemidef).inv.conjTranspose_mul_mul_same W

/-- Halving the positive definite noise covariance increases the quadratic-over-linear gain in
Loewner order: `Wᵀ * (X + R)⁻¹ * W ≤ Wᵀ * (X + (1 / 2) • R)⁻¹ * W`. -/
theorem transpose_mul_add_inv_mul_le_half {X R : Matrix m m ℝ}
    (hX : X.PosSemidef) (hR : R.PosDef) (W : Matrix m n ℝ) :
    Wᵀ * (X + R)⁻¹ * W ≤ Wᵀ * (X + (1 / 2 : ℝ) • R)⁻¹ * W := by
  cases nonempty_fintype n
  have hH : (X + (1 / 2 : ℝ) • R).PosDef := by
    have hR2 : ((1 / 2 : ℝ) • R).PosDef := hR.smul (by norm_num)
    simpa [add_comm] using hR2.add_posSemidef hX
  have hle : X + (1 / 2 : ℝ) • R ≤ X + R := by
    rw [Matrix.le_iff]
    have hdiff : X + R - (X + (1 / 2 : ℝ) • R) = (1 / 2 : ℝ) • R := by
      ext i j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [hdiff]
    exact hR.posSemidef.smul (by norm_num)
  have hinv : (X + R)⁻¹ ≤ (X + (1 / 2 : ℝ) • R)⁻¹ := hH.inv_le_inv hle
  rw [Matrix.le_iff]
  have hcongr : Wᵀ * (X + (1 / 2 : ℝ) • R)⁻¹ * W - Wᵀ * (X + R)⁻¹ * W =
      Wᴴ * ((X + (1 / 2 : ℝ) • R)⁻¹ - (X + R)⁻¹) * W := by
    rw [conjTranspose_eq_transpose_of_trivial, Matrix.mul_sub, Matrix.sub_mul]
  rw [hcongr]
  exact (Matrix.le_iff.mp hinv).conjTranspose_mul_mul_same W

/-- Subadditivity bound comparing the two-sensor homogeneous gain to twice the single-sensor gain:
`Wᵀ * (X + (1 / 2) • R)⁻¹ * W ≤ 2 • (Wᵀ * (X + R)⁻¹ * W)`. -/
theorem transpose_mul_add_half_inv_mul_le_two_smul {X R : Matrix m m ℝ}
    (hX : X.PosSemidef) (hR : R.PosDef) (W : Matrix m n ℝ) :
    Wᵀ * (X + (1 / 2 : ℝ) • R)⁻¹ * W ≤ (2 : ℝ) • (Wᵀ * (X + R)⁻¹ * W) := by
  cases nonempty_fintype n
  have hXR : (X + R).PosDef := by simpa [add_comm] using hR.add_posSemidef hX
  let _ : Invertible (X + R) := hXR.isUnit.invertible
  have hHalf : ((1 / 2 : ℝ) • (X + R)).PosDef := hXR.smul (by norm_num)
  have hle : (1 / 2 : ℝ) • (X + R) ≤ X + (1 / 2 : ℝ) • R := by
    rw [Matrix.le_iff]
    have hdiff : X + (1 / 2 : ℝ) • R - (1 / 2 : ℝ) • (X + R) = (1 / 2 : ℝ) • X := by
      ext i j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [hdiff]
    exact hX.smul (by norm_num)
  have hinv_half : ((1 / 2 : ℝ) • (X + R))⁻¹ = (2 : ℝ) • (X + R)⁻¹ := by
    apply Matrix.inv_eq_right_inv
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_inv_of_invertible]
    norm_num
  have hinv : (X + (1 / 2 : ℝ) • R)⁻¹ ≤ (2 : ℝ) • (X + R)⁻¹ :=
    hinv_half ▸ hHalf.inv_le_inv hle
  rw [Matrix.le_iff]
  have hcongr : (2 : ℝ) • (Wᵀ * (X + R)⁻¹ * W) - Wᵀ * (X + (1 / 2 : ℝ) • R)⁻¹ * W =
      Wᴴ * ((2 : ℝ) • (X + R)⁻¹ - (X + (1 / 2 : ℝ) • R)⁻¹) * W := by
    rw [conjTranspose_eq_transpose_of_trivial, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
      Matrix.smul_mul]
  rw [hcongr]
  exact (Matrix.le_iff.mp hinv).conjTranspose_mul_mul_same W

end LoewnerChain

end HomogeneousBlock

/-! ### Endpoint Loewner Minimization (`IsLeast`) on `[0, 1]` -/

section EndpointMinimization

variable {n : Type*}

/-- If `J : ℝ → Matrix n n ℝ` is Loewner concave on `[0, 1]` and `J 0 ≤ J 1`, then `J 0` is the
Loewner-least element of `J '' Icc 0 1`. -/
theorem isLeast_Icc_zero_of_concaveOn_of_le {J : ℝ → Matrix n n ℝ}
    (hJ : ConcaveOn ℝ (Icc (0 : ℝ) 1) J) (h01 : J 0 ≤ J 1) :
    IsLeast (J '' Icc 0 1) (J 0) := by
  refine ⟨⟨0, left_mem_Icc.mpr zero_le_one, rfl⟩, ?_⟩
  rintro _ ⟨d, hd, rfl⟩
  have hconc : (1 - d) • J 0 + d • J 1 ≤ J d := by
    simpa using hJ.2 (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
      (sub_nonneg.mpr hd.2) hd.1 (sub_add_cancel 1 d)
  have hmono : J 0 ≤ (1 - d) • J 0 + d • J 1 := by
    rw [Matrix.le_iff]
    have hdiff : (1 - d) • J 0 + d • J 1 - J 0 = d • (J 1 - J 0) := by
      ext i j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [hdiff]
    exact (Matrix.le_iff.mp h01).smul hd.1
  exact hmono.trans hconc

/-- If `J : ℝ → Matrix n n ℝ` is Loewner concave on `[0, 1]` and `J 1 ≤ J 0`, then `J 1` is the
Loewner-least element of `J '' Icc 0 1`. -/
theorem isLeast_Icc_one_of_concaveOn_of_le {J : ℝ → Matrix n n ℝ}
    (hJ : ConcaveOn ℝ (Icc (0 : ℝ) 1) J) (h10 : J 1 ≤ J 0) :
    IsLeast (J '' Icc 0 1) (J 1) := by
  refine ⟨⟨1, right_mem_Icc.mpr zero_le_one, rfl⟩, ?_⟩
  rintro _ ⟨d, hd, rfl⟩
  have hconc : (1 - d) • J 0 + d • J 1 ≤ J d := by
    simpa using hJ.2 (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
      (sub_nonneg.mpr hd.2) hd.1 (sub_add_cancel 1 d)
  have hmono : J 1 ≤ (1 - d) • J 0 + d • J 1 := by
    rw [Matrix.le_iff]
    have hdiff : (1 - d) • J 0 + d • J 1 - J 1 = (1 - d) • (J 0 - J 1) := by
      ext i j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [hdiff]
    exact (Matrix.le_iff.mp h10).smul (sub_nonneg.mpr hd.2)
  exact hmono.trans hconc

/-- If `J : ℝ → Matrix n n ℝ` is Loewner concave on `[0, 1]` and `J 0 = J 1`, then both endpoint
values `J 0` and `J 1` are Loewner-least elements of `J '' Icc 0 1`. -/
theorem isLeast_Icc_zero_and_one_of_concaveOn_of_eq {J : ℝ → Matrix n n ℝ}
    (hJ : ConcaveOn ℝ (Icc (0 : ℝ) 1) J) (hEq : J 0 = J 1) :
    IsLeast (J '' Icc 0 1) (J 0) ∧ IsLeast (J '' Icc 0 1) (J 1) :=
  ⟨isLeast_Icc_zero_of_concaveOn_of_le hJ hEq.le,
    isLeast_Icc_one_of_concaveOn_of_le hJ hEq.symm.le⟩

end EndpointMinimization

end Papers.arxiv_0809_4089
