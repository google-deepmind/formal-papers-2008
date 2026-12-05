module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D. Bambusi, A. Carati, T. Penati, "Boundary
   effects on the dynamics of chains of coupled oscillators", arXiv:0802.2211,
   https://arxiv.org/abs/0802.2211, DOI: https://doi.org/10.1088/0951-7715/22/4/013. Original
   paper copyright (c) 2008 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Complex.Basic

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lattice Geometry, Discrete Operators, and Discrete Fourier Bases

This module formalizes the periodic and Dirichlet lattice geometries, the discrete step sequence,
the discrete Laplacian, linear normal-mode frequencies, and the orthonormal discrete Fourier bases
for the 1D Klein–Gordon oscillator chain of Bambusi, Carati, and Penati, under standard Lean
axioms.

## Main declarations

* `Papers.«arxiv-0802.2211».latticeSpacing`, `LatticeIdx`, `shiftRightIdx`, `shiftLeftIdx`,
  `reflectIdx`: periodic lattice of size `2 N + 2` with spacing `μ = π / (N + 1)` and reflection
  involution `j ↦ -j`.
* `Papers.«arxiv-0802.2211».stepSeq`, `discreteLaplacian`: discrete odd sign sequence `s_j` and
  symmetric discrete Laplacian `(Δ₁ q)_j = 2 q_j - q_{j+1} - q_{j-1}`.
* `Papers.«arxiv-0802.2211».modeFreq`, `freqShift`: normal-mode frequencies
  `ω_k = √(1 + 4 a sin²(k π / (2 N + 2)))` and frequency shifts `ν_k = ω_k - 1`.
* `Papers.«arxiv-0802.2211».fourierBasisPBC`, `fourierBasisDBC`: orthonormal discrete Fourier bases
  for periodic and Dirichlet boundary conditions, with orthonormality, completeness, and
  Laplacian diagonalization theorems.

## Source correspondence

* Discrete Fourier bases `(2.8)` and normal-mode frequencies `(2.10)` from Section 2.1.
* Discrete step sequence `(3.8)` and discrete Laplacian `(3.9)` from Remark 3.1.
* Symmetry and spectral action of the discrete Laplacian from Remarks 3.6–3.7.

## Implementation notes

* The discrete odd sign sequence `stepSeq` uses `s_j = -1` for `j ≤ -1`, and the discrete
  Laplacian `(3.9)` acts on the discrete Fourier basis by `4 sin²(k π / (2 N + 2))`. See
  `README.md` (`## Formalization Notes`).
-/

@[expose] public section

namespace Papers.arxiv_0802_2211

section LatticeGeometry

/-- Lattice spacing `μ = π / (N + 1)`. -/
noncomputable def latticeSpacing (N : ℕ) : ℝ :=
  Real.pi / ((N : ℝ) + 1)

lemma latticeSpacing_def (N : ℕ) :
    latticeSpacing N = Real.pi / ((N : ℝ) + 1) :=
  rfl

/-- The lattice spacing is strictly positive for all `N`. -/
lemma latticeSpacing_pos (N : ℕ) : 0 < latticeSpacing N := by
  unfold latticeSpacing
  positivity

/-- The lattice spacing is nonzero for all `N`. -/
lemma latticeSpacing_ne_zero (N : ℕ) : latticeSpacing N ≠ 0 :=
  (latticeSpacing_pos N).ne'

/-- Periodic lattice and Fourier mode index `k ∈ {-(N + 1), ..., N}`. -/
@[ext]
structure LatticeIdx (N : ℕ) where
  /-- Underlying integer index. -/
  val : ℤ
  /-- Index bounds `-(N + 1) ≤ val ≤ N`. -/
  prop : -(N : ℤ) - 1 ≤ val ∧ val ≤ N
  deriving DecidableEq

@[simp]
lemma LatticeIdx.val_mk {N : ℕ} (v : ℤ) (h : -(N : ℤ) - 1 ≤ v ∧ v ≤ N) :
    (⟨v, h⟩ : LatticeIdx N).val = v :=
  rfl

/-- Equivalence between `LatticeIdx N` and `Fin (2 * N + 2)`. -/
def latticeIdxEquivFin (N : ℕ) : LatticeIdx N ≃ Fin (2 * N + 2) where
  toFun k := ⟨(k.1 + N + 1).toNat, by have := k.2; omega⟩
  invFun m := ⟨(m.1 : ℤ) - N - 1, by omega⟩
  left_inv k := by ext; have := k.2; simp; omega
  right_inv m := by ext; simp; omega

instance (N : ℕ) : Fintype (LatticeIdx N) :=
  Fintype.ofEquiv (Fin (2 * N + 2)) (latticeIdxEquivFin N).symm

instance (N : ℕ) : Nonempty (LatticeIdx N) :=
  ⟨⟨0, by omega⟩⟩

/-- Cardinality of the periodic lattice is `2 N + 2`. -/
@[simp]
lemma card_latticeIdx (N : ℕ) : Fintype.card (LatticeIdx N) = 2 * N + 2 := by
  rw [Fintype.card_congr (latticeIdxEquivFin N), Fintype.card_fin]

/-- Periodic right shift `j ↦ j + 1` wrapping `N ↦ -(N + 1)`. -/
def shiftRightIdx (N : ℕ) (j : LatticeIdx N) : LatticeIdx N :=
  if h : j.1 = N then ⟨-(N : ℤ) - 1, by omega⟩
  else ⟨j.1 + 1, by have := j.2; omega⟩

/-- Periodic left shift `j ↦ j - 1` wrapping `-(N + 1) ↦ N`. -/
def shiftLeftIdx (N : ℕ) (j : LatticeIdx N) : LatticeIdx N :=
  if h : j.1 = -(N : ℤ) - 1 then ⟨N, by omega⟩
  else ⟨j.1 - 1, by have := j.2; omega⟩

/-- Reflection involution `-(N + 1) ↦ -(N + 1)` and `j ↦ -j` for `-N ≤ j ≤ N`. -/
def reflectIdx (N : ℕ) (j : LatticeIdx N) : LatticeIdx N :=
  if h : j.1 = -(N : ℤ) - 1 then ⟨-(N : ℤ) - 1, by omega⟩
  else ⟨-j.1, by have := j.2; omega⟩

@[simp]
lemma shiftRightIdx_val (N : ℕ) (j : LatticeIdx N) :
    (shiftRightIdx N j).val = if j.val = N then -(N : ℤ) - 1 else j.val + 1 := by
  dsimp [shiftRightIdx]; split_ifs <;> rfl

@[simp]
lemma shiftLeftIdx_val (N : ℕ) (j : LatticeIdx N) :
    (shiftLeftIdx N j).val = if j.val = -(N : ℤ) - 1 then (N : ℤ) else j.val - 1 := by
  dsimp [shiftLeftIdx]; split_ifs <;> rfl

@[simp]
lemma reflectIdx_val (N : ℕ) (j : LatticeIdx N) :
    (reflectIdx N j).val = if j.val = -(N : ℤ) - 1 then -(N : ℤ) - 1 else -j.val := by
  dsimp [reflectIdx]; split_ifs <;> rfl

lemma shiftLeftIdx_of_eq {N : ℕ} {j : LatticeIdx N} (h : j.1 = -(N : ℤ) - 1) :
    shiftLeftIdx N j = ⟨N, by omega⟩ := by
  ext; simp [h]

lemma shiftLeftIdx_of_ne {N : ℕ} {j : LatticeIdx N} (h : j.1 ≠ -(N : ℤ) - 1) :
    shiftLeftIdx N j = ⟨j.1 - 1, by have := j.2; omega⟩ := by
  ext; simp [h]

lemma reflectIdx_of_eq {N : ℕ} {j : LatticeIdx N} (h : j.1 = -(N : ℤ) - 1) :
    reflectIdx N j = j := by
  ext; simp [h]

lemma reflectIdx_of_ne {N : ℕ} {j : LatticeIdx N} (h : j.1 ≠ -(N : ℤ) - 1) :
    reflectIdx N j = ⟨-j.1, by have := j.2; omega⟩ := by
  ext; simp [h]

@[simp]
lemma shiftRightIdx_shiftLeftIdx (N : ℕ) (j : LatticeIdx N) :
    shiftRightIdx N (shiftLeftIdx N j) = j := by
  have := j.2
  ext; simp; split_ifs <;> omega

@[simp]
lemma shiftLeftIdx_shiftRightIdx (N : ℕ) (j : LatticeIdx N) :
    shiftLeftIdx N (shiftRightIdx N j) = j := by
  have := j.2
  ext; simp; split_ifs <;> omega

lemma shiftRightIdx_bijective (N : ℕ) : Function.Bijective (shiftRightIdx N) :=
  Function.bijective_iff_has_inverse.mpr
    ⟨shiftLeftIdx N, shiftLeftIdx_shiftRightIdx N, shiftRightIdx_shiftLeftIdx N⟩

lemma shiftLeftIdx_bijective (N : ℕ) : Function.Bijective (shiftLeftIdx N) :=
  Function.bijective_iff_has_inverse.mpr
    ⟨shiftRightIdx N, shiftRightIdx_shiftLeftIdx N, shiftLeftIdx_shiftRightIdx N⟩

@[simp]
lemma reflectIdx_reflectIdx (N : ℕ) (j : LatticeIdx N) :
    reflectIdx N (reflectIdx N j) = j := by
  have := j.2
  ext; simp; split_ifs <;> omega

lemma reflectIdx_bijective (N : ℕ) : Function.Bijective (reflectIdx N) :=
  Function.bijective_iff_has_inverse.mpr
    ⟨reflectIdx N, reflectIdx_reflectIdx N, reflectIdx_reflectIdx N⟩

lemma reflectIdx_shiftRightIdx (N : ℕ) (j : LatticeIdx N) :
    reflectIdx N (shiftRightIdx N j) = shiftLeftIdx N (reflectIdx N j) := by
  have := j.2
  ext; simp; split_ifs <;> omega

lemma reflectIdx_shiftLeftIdx (N : ℕ) (j : LatticeIdx N) :
    reflectIdx N (shiftLeftIdx N j) = shiftRightIdx N (reflectIdx N j) := by
  have := j.2
  ext; simp; split_ifs <;> omega

/-- Discrete step sequence `s_j`: `1` for `j ≥ 1`, `0` for `j = 0`, `-1` for `j ≤ -1`. -/
def stepSeq (j : ℤ) : ℝ :=
  if 1 ≤ j then 1 else if j = 0 then 0 else -1

lemma stepSeq_def (j : ℤ) :
    stepSeq j = if 1 ≤ j then 1 else if j = 0 then 0 else -1 :=
  rfl

@[simp]
lemma stepSeq_zero : stepSeq 0 = 0 := by
  simp [stepSeq]

lemma stepSeq_of_pos {j : ℤ} (hj : 0 < j) : stepSeq j = 1 := by
  simp [stepSeq, show (1 : ℤ) ≤ j by omega]

lemma stepSeq_of_neg {j : ℤ} (hj : j < 0) : stepSeq j = -1 := by
  simp [stepSeq, show ¬ (1 : ℤ) ≤ j by omega, show j ≠ 0 by omega]

@[simp]
lemma stepSeq_neg (j : ℤ) : stepSeq (-j) = -stepSeq j := by
  dsimp [stepSeq]
  split_ifs <;> norm_num <;> omega

lemma stepSeq_abs_le_one (j : ℤ) : |stepSeq j| ≤ 1 := by
  dsimp [stepSeq]
  split_ifs <;> norm_num

/-- Discrete Laplacian `(Δ₁ q)_j = 2 q_j - q_{j+1} - q_{j-1}` on periodic sequences. -/
def discreteLaplacian (N : ℕ) (q : LatticeIdx N → ℝ) (j : LatticeIdx N) : ℝ :=
  2 * q j - q (shiftRightIdx N j) - q (shiftLeftIdx N j)

lemma discreteLaplacian_def (N : ℕ) (q : LatticeIdx N → ℝ) (j : LatticeIdx N) :
    discreteLaplacian N q j = 2 * q j - q (shiftRightIdx N j) - q (shiftLeftIdx N j) :=
  rfl

/-- Symmetry of the discrete Laplacian on periodic sequences. -/
theorem sum_mul_discreteLaplacian_eq (N : ℕ) (p q : LatticeIdx N → ℝ) :
    ∑ j : LatticeIdx N, p j * discreteLaplacian N q j =
      ∑ j : LatticeIdx N, discreteLaplacian N p j * q j := by
  let eR : LatticeIdx N ≃ LatticeIdx N :=
    ⟨shiftRightIdx N, shiftLeftIdx N, shiftLeftIdx_shiftRightIdx N, shiftRightIdx_shiftLeftIdx N⟩
  let eL : LatticeIdx N ≃ LatticeIdx N := eR.symm
  have h1 : ∑ j : LatticeIdx N, p j * q (shiftRightIdx N j) =
      ∑ j : LatticeIdx N, p (shiftLeftIdx N j) * q j := by
    rw [← Equiv.sum_comp eL]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change p (shiftLeftIdx N j) * q (shiftRightIdx N (shiftLeftIdx N j)) = _
    rw [shiftRightIdx_shiftLeftIdx]
  have h2 : ∑ j : LatticeIdx N, p j * q (shiftLeftIdx N j) =
      ∑ j : LatticeIdx N, p (shiftRightIdx N j) * q j := by
    rw [← Equiv.sum_comp eR]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change p (shiftRightIdx N j) * q (shiftLeftIdx N (shiftRightIdx N j)) = _
    rw [shiftLeftIdx_shiftRightIdx]
  simp only [discreteLaplacian, mul_sub, Finset.sum_sub_distrib, h1, h2]
  simp only [sub_mul, Finset.sum_sub_distrib, mul_assoc, mul_left_comm]
  ring

/-- Summation by parts identity for the discrete Laplacian quadratic form. -/
theorem sum_mul_discreteLaplacian_self (N : ℕ) (q : LatticeIdx N → ℝ) :
    ∑ j : LatticeIdx N, q j * discreteLaplacian N q j =
      ∑ j : LatticeIdx N, (q j - q (shiftLeftIdx N j)) ^ 2 := by
  let eL : LatticeIdx N ≃ LatticeIdx N :=
    ⟨shiftLeftIdx N, shiftRightIdx N, shiftRightIdx_shiftLeftIdx N, shiftLeftIdx_shiftRightIdx N⟩
  have hsq : ∑ j : LatticeIdx N, q (shiftLeftIdx N j) ^ 2 = ∑ j : LatticeIdx N, q j ^ 2 :=
    Equiv.sum_comp eL (fun j ↦ q j ^ 2)
  have hcross : ∑ j : LatticeIdx N, q j * q (shiftRightIdx N j) =
      ∑ j : LatticeIdx N, q j * q (shiftLeftIdx N j) := by
    rw [← Equiv.sum_comp eL]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change q (shiftLeftIdx N j) * q (shiftRightIdx N (shiftLeftIdx N j)) = _
    rw [shiftRightIdx_shiftLeftIdx, mul_comm]
  simp only [discreteLaplacian, mul_sub, sub_sq, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    hsq, hcross]
  have h2 : (∑ x : LatticeIdx N, q x * (2 * q x)) = 2 * ∑ x : LatticeIdx N, q x ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ by ring
  rw [h2]
  simp only [mul_assoc, ← Finset.mul_sum]
  ring

/-- Linear harmonic mode frequency `ω_k = √(1 + 4 a sin²(k π / (2 N + 2)))`. -/
noncomputable def modeFreq (N : ℕ) (a : ℝ) (k : ℤ) : ℝ :=
  Real.sqrt (1 + 4 * a * Real.sin ((k : ℝ) * Real.pi / (2 * (N : ℝ) + 2)) ^ 2)

lemma modeFreq_def (N : ℕ) (a : ℝ) (k : ℤ) :
    modeFreq N a k =
      Real.sqrt (1 + 4 * a * Real.sin ((k : ℝ) * Real.pi / (2 * (N : ℝ) + 2)) ^ 2) :=
  rfl

/-- Frequency shift `ν_k = ω_k - 1`. -/
noncomputable def freqShift (N : ℕ) (a : ℝ) (k : ℤ) : ℝ :=
  modeFreq N a k - 1

lemma freqShift_def (N : ℕ) (a : ℝ) (k : ℤ) :
    freqShift N a k = modeFreq N a k - 1 :=
  rfl

lemma one_le_modeFreq (N : ℕ) {a : ℝ} (ha : 0 ≤ a) (k : ℤ) : 1 ≤ modeFreq N a k := by
  calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
    _ ≤ modeFreq N a k := Real.sqrt_le_sqrt
        (by have := sq_nonneg (Real.sin ((k : ℝ) * Real.pi / (2 * N + 2))); nlinarith)

lemma modeFreq_pos (N : ℕ) {a : ℝ} (ha : 0 ≤ a) (k : ℤ) : 0 < modeFreq N a k :=
  lt_of_lt_of_le zero_lt_one (one_le_modeFreq N ha k)

lemma modeFreq_le (N : ℕ) {a : ℝ} (ha : 0 ≤ a) (k : ℤ) : modeFreq N a k ≤ 1 + 2 * a := by
  rw [modeFreq_def]
  refine Real.sqrt_le_iff.mpr ⟨by linarith, ?_⟩
  have hsin : Real.sin ((k : ℝ) * Real.pi / (2 * (N : ℝ) + 2)) ^ 2 ≤ 1 :=
    Real.sin_sq_le_one _
  nlinarith [sq_nonneg a]

lemma freqShift_nonneg (N : ℕ) {a : ℝ} (ha : 0 ≤ a) (k : ℤ) : 0 ≤ freqShift N a k :=
  sub_nonneg.mpr (one_le_modeFreq N ha k)

lemma freqShift_le (N : ℕ) {a : ℝ} (ha : 0 ≤ a) (k : ℤ) : freqShift N a k ≤ 2 * a := by
  linarith [modeFreq_le N ha k, freqShift_def N a k]

lemma freqShift_eq_div (N : ℕ) {a : ℝ} (ha : 0 ≤ a) (k : ℤ) :
    freqShift N a k =
      a * (4 * Real.sin ((k : ℝ) * Real.pi / (2 * (N : ℝ) + 2)) ^ 2) /
        (modeFreq N a k + 1) := by
  have hpos : 0 < modeFreq N a k + 1 := by linarith [one_le_modeFreq N ha k]
  rw [eq_div_iff hpos.ne', freqShift_def]
  have hsq : modeFreq N a k ^ 2 =
      1 + 4 * a * Real.sin ((k : ℝ) * Real.pi / (2 * (N : ℝ) + 2)) ^ 2 := by
    rw [modeFreq_def, Real.sq_sqrt]
    have := sq_nonneg (Real.sin ((k : ℝ) * Real.pi / (2 * (N : ℝ) + 2)))
    nlinarith
  nlinarith

end LatticeGeometry

section DiscreteFourier

/-- Orthonormal discrete Fourier basis for periodic boundary conditions on `2 N + 2` sites. -/
noncomputable def fourierBasisPBC (N : ℕ) (k j : LatticeIdx N) : ℝ :=
  if 1 ≤ k.1 then Real.sin ((j.1 : ℝ) * k.1 * Real.pi / ((N : ℝ) + 1)) / Real.sqrt ((N : ℝ) + 1)
  else if k.1 = 0 then 1 / Real.sqrt (2 * (N : ℝ) + 2)
  else if k.1 = -(N : ℤ) - 1 then ((-1 : ℝ) ^ j.1) / Real.sqrt (2 * (N : ℝ) + 2)
  else Real.cos ((j.1 : ℝ) * k.1 * Real.pi / ((N : ℝ) + 1)) / Real.sqrt ((N : ℝ) + 1)

lemma fourierBasisPBC_def (N : ℕ) (k j : LatticeIdx N) :
    fourierBasisPBC N k j =
      if 1 ≤ k.1 then Real.sin ((j.1 : ℝ) * k.1 * Real.pi / ((N : ℝ) + 1)) / Real.sqrt ((N : ℝ) + 1)
      else if k.1 = 0 then 1 / Real.sqrt (2 * (N : ℝ) + 2)
      else if k.1 = -(N : ℤ) - 1 then ((-1 : ℝ) ^ j.1) / Real.sqrt (2 * (N : ℝ) + 2)
      else Real.cos ((j.1 : ℝ) * k.1 * Real.pi / ((N : ℝ) + 1)) / Real.sqrt ((N : ℝ) + 1) :=
  rfl

/-- Orthonormal discrete sine basis for Dirichlet boundary conditions on `N` interior sites. -/
noncomputable def fourierBasisDBC (N : ℕ) (k j : Fin N) : ℝ :=
  Real.sqrt 2 / Real.sqrt ((N : ℝ) + 1) *
    Real.sin (((j.1 : ℝ) + 1) * ((k.1 : ℝ) + 1) * Real.pi / ((N : ℝ) + 1))

lemma fourierBasisDBC_def (N : ℕ) (k j : Fin N) :
    fourierBasisDBC N k j =
      Real.sqrt 2 / Real.sqrt ((N : ℝ) + 1) *
        Real.sin (((j.1 : ℝ) + 1) * ((k.1 : ℝ) + 1) * Real.pi / ((N : ℝ) + 1)) :=
  rfl

private lemma sum_latticeIdx_cexp (N : ℕ) (r : ℤ) :
    (∑ j : LatticeIdx N,
        Complex.exp ((j.1 : ℂ) * (r : ℂ) * (Real.pi / ((N : ℂ) + 1)) * Complex.I)) =
      if (2 * (N : ℤ) + 2) ∣ r then (2 * (N : ℂ) + 2) else 0 := by
  have hN1 : ((N : ℂ) + 1) ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) < (N : ℝ) + 1).ne'
  let ζ : ℂ := Complex.exp ((r : ℂ) * (Real.pi / ((N : ℂ) + 1)) * Complex.I)
  have hrew : (∑ j : LatticeIdx N,
      Complex.exp ((j.1 : ℂ) * (r : ℂ) * (Real.pi / ((N : ℂ) + 1)) * Complex.I)) =
      Complex.exp (-((N : ℂ) + 1) * (r : ℂ) * (Real.pi / ((N : ℂ) + 1)) * Complex.I) *
        ∑ m : Fin (2 * N + 2), ζ ^ m.1 := by
    rw [← Equiv.sum_comp (latticeIdxEquivFin N).symm]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hval : ((latticeIdxEquivFin N).symm m).1 = (m.1 : ℤ) - (N : ℤ) - 1 := rfl
    rw [hval]
    have hpow : ζ ^ m.1 =
        Complex.exp ((m.1 : ℂ) * ((r : ℂ) * (Real.pi / ((N : ℂ) + 1)) * Complex.I)) := by
      rw [← Complex.exp_nat_mul]
    rw [hpow, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hrew]
  by_cases hd : (2 * (N : ℤ) + 2) ∣ r
  · obtain ⟨q, rfl⟩ := hd
    have hζ : ζ = 1 := by
      dsimp [ζ]
      rw [Complex.exp_eq_one_iff]
      refine ⟨q, ?_⟩
      push_cast
      field_simp
    have hpre : Complex.exp (-((N : ℂ) + 1) * ((2 * (N : ℤ) + 2) * q : ℤ) *
        (Real.pi / ((N : ℂ) + 1)) * Complex.I) = 1 := by
      rw [Complex.exp_eq_one_iff]
      refine ⟨-(((N : ℤ) + 1) * q), ?_⟩
      push_cast
      field_simp
    rw [ite_eq_left ⟨q, rfl⟩, hζ, hpre]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, one_pow, nsmul_eq_mul,
      mul_one, one_mul]
    push_cast
    ring
  · rw [ite_eq_right hd]
    have hζne : ζ ≠ 1 := by
      intro h
      rw [Complex.exp_eq_one_iff] at h
      obtain ⟨q, hq⟩ := h
      apply hd
      refine ⟨q, ?_⟩
      have hC : ((r : ℂ)) = ((2 * (N : ℤ) + 2) * q : ℤ) := by
        have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
        have hI : Complex.I ≠ 0 := Complex.I_ne_zero
        push_cast
        have hmul := congrArg (fun x ↦ x * ((N : ℂ) + 1)) hq
        have h1 : (r : ℂ) * (Real.pi / ((N : ℂ) + 1)) * Complex.I * ((N : ℂ) + 1) =
            (r : ℂ) * Real.pi * Complex.I := by field_simp
        rw [h1] at hmul
        have h2 : (q : ℂ) * (2 * Real.pi * Complex.I) * ((N : ℂ) + 1) =
            (2 * (N : ℂ) + 2) * (q : ℂ) * Real.pi * Complex.I := by ring
        rw [h2] at hmul
        exact mul_right_cancel₀ hpi (mul_right_cancel₀ hI hmul)
      exact_mod_cast hC
    have hpowM : ζ ^ (2 * N + 2) = 1 := by
      dsimp [ζ]
      rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
      refine ⟨r, ?_⟩
      push_cast
      field_simp
    have hsum : (∑ m : Fin (2 * N + 2), ζ ^ m.1) = 0 := by
      have hg := geom_sum_mul ζ (2 * N + 2)
      rw [hpowM, sub_self, mul_eq_zero] at hg
      have hfin : (∑ m : Fin (2 * N + 2), ζ ^ m.1) = ∑ i ∈ Finset.range (2 * N + 2), ζ ^ i :=
        Fin.sum_univ_eq_sum_range _ _
      rw [hfin]
      exact hg.resolve_right (sub_ne_zero.mpr hζne)
    rw [hsum, mul_zero]

private lemma sum_latticeIdx_cos (N : ℕ) (r : ℤ) :
    (∑ j : LatticeIdx N, Real.cos ((j.1 : ℝ) * r * (Real.pi / ((N : ℝ) + 1)))) =
      if (2 * (N : ℤ) + 2) ∣ r then (2 * (N : ℝ) + 2) else 0 := by
  have h := congrArg Complex.re (sum_latticeIdx_cexp N r)
  have hre : (∑ j : LatticeIdx N,
      (Complex.exp ((j.1 : ℂ) * (r : ℂ) * (Real.pi / ((N : ℂ) + 1)) * Complex.I)).re) =
      ∑ j : LatticeIdx N, Real.cos ((j.1 : ℝ) * r * (Real.pi / ((N : ℝ) + 1))) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hc : (j.1 : ℂ) * (r : ℂ) * (Real.pi / ((N : ℂ) + 1)) * Complex.I =
        (((j.1 : ℝ) * r * (Real.pi / ((N : ℝ) + 1)) : ℝ) : ℂ) * Complex.I := by
      push_cast; rfl
    rw [hc, Complex.exp_ofReal_mul_I_re]
  rw [Complex.re_sum, hre] at h
  by_cases hd : (2 * (N : ℤ) + 2) ∣ r
  · rw [ite_eq_left hd] at h ⊢; simpa using h
  · rw [ite_eq_right hd] at h ⊢; simpa using h

private lemma sum_latticeIdx_sin (N : ℕ) (r : ℤ) :
    (∑ j : LatticeIdx N, Real.sin ((j.1 : ℝ) * r * (Real.pi / ((N : ℝ) + 1)))) = 0 := by
  have h := congrArg Complex.im (sum_latticeIdx_cexp N r)
  have him : (∑ j : LatticeIdx N,
      (Complex.exp ((j.1 : ℂ) * (r : ℂ) * (Real.pi / ((N : ℂ) + 1)) * Complex.I)).im) =
      ∑ j : LatticeIdx N, Real.sin ((j.1 : ℝ) * r * (Real.pi / ((N : ℝ) + 1))) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hc : (j.1 : ℂ) * (r : ℂ) * (Real.pi / ((N : ℂ) + 1)) * Complex.I =
        (((j.1 : ℝ) * r * (Real.pi / ((N : ℝ) + 1)) : ℝ) : ℂ) * Complex.I := by
      push_cast; rfl
    rw [hc, Complex.exp_ofReal_mul_I_im]
  rw [Complex.im_sum, him] at h
  split_ifs at h <;> simpa using h

lemma fourierBasisPBC_cos_part (N : ℕ) {k : LatticeIdx N} (hk : k.1 ≤ 0) (j : LatticeIdx N) :
    fourierBasisPBC N k j =
      Real.cos ((j.1 : ℝ) * k.1 * (Real.pi / ((N : ℝ) + 1))) /
        if k.1 = 0 ∨ k.1 = -(N : ℤ) - 1 then Real.sqrt (2 * (N : ℝ) + 2)
        else Real.sqrt ((N : ℝ) + 1) := by
  have hN1 : ((N : ℝ) + 1) ≠ 0 := by positivity
  dsimp [fourierBasisPBC]
  rw [ite_eq_right (by omega)]
  by_cases h0 : k.1 = 0
  · simp [h0]
  · by_cases hN : k.1 = -(N : ℤ) - 1
    · rw [hN, ite_eq_right (by omega), ite_eq_left rfl, ite_eq_left (Or.inr rfl)]
      have harg : (j.1 : ℝ) * (-(N : ℤ) - 1 : ℤ) * (Real.pi / ((N : ℝ) + 1)) =
          -((j.1 : ℝ) * Real.pi) := by push_cast; field_simp; ring
      rw [harg, Real.cos_neg, Real.cos_int_mul_pi]
    · simp only [h0, hN, ↓reduceIte, or_self, mul_div_assoc]

lemma fourierBasisPBC_sin_part (N : ℕ) {k : LatticeIdx N} (hk : 1 ≤ k.1) (j : LatticeIdx N) :
    fourierBasisPBC N k j =
      Real.sin ((j.1 : ℝ) * k.1 * (Real.pi / ((N : ℝ) + 1))) / Real.sqrt ((N : ℝ) + 1) := by
  dsimp [fourierBasisPBC]
  rw [ite_eq_left (by omega), mul_div_assoc]

private lemma dvd_sub_latticeIdx_iff (N : ℕ) {k m : LatticeIdx N} (hk : k.1 ≤ 0) (hm : m.1 ≤ 0) :
    (2 * (N : ℤ) + 2) ∣ (k.1 - m.1) ↔ k = m := by
  have hk2 := k.2
  have hm2 := m.2
  have hN0 : (0 : ℤ) ≤ N := Nat.cast_nonneg N
  constructor
  · rintro ⟨q, hq⟩
    have hq1 : (2 * (N : ℤ) + 2) * q ≤ 2 * (N : ℤ) + 1 := by omega
    have hq2 : -(2 * (N : ℤ) + 1) ≤ (2 * (N : ℤ) + 2) * q := by omega
    have hq0 : q = 0 := by nlinarith
    subst hq0
    ext
    omega
  · rintro rfl
    simp

private lemma dvd_add_latticeIdx_iff (N : ℕ) {k m : LatticeIdx N} (hk : k.1 ≤ 0) (hm : m.1 ≤ 0) :
    (2 * (N : ℤ) + 2) ∣ (k.1 + m.1) ↔ (k.1 = 0 ∧ m.1 = 0) ∨
      (k.1 = -(N : ℤ) - 1 ∧ m.1 = -(N : ℤ) - 1) := by
  have hk2 := k.2
  have hm2 := m.2
  have hN0 : (0 : ℤ) ≤ N := Nat.cast_nonneg N
  constructor
  · rintro ⟨q, hq⟩
    have hq1 : -(2 * (N : ℤ) + 2) ≤ (2 * (N : ℤ) + 2) * q := by omega
    have hq2 : (2 * (N : ℤ) + 2) * q ≤ 0 := by omega
    have : -1 ≤ q := by nlinarith
    have : q ≤ 0 := by nlinarith
    have hqle : q = 0 ∨ q = -1 := by omega
    rcases hqle with rfl | rfl <;> omega
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨0, by omega⟩
    · exact ⟨-1, by omega⟩

/-- Orthonormality of the periodic discrete Fourier basis `(2.6)`. -/
theorem sum_fourierBasisPBC_mul (N : ℕ) (k m : LatticeIdx N) :
    ∑ j : LatticeIdx N, fourierBasisPBC N k j * fourierBasisPBC N m j =
      if k = m then 1 else 0 := by
  have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hN2 : (0 : ℝ) < 2 * (N : ℝ) + 2 := by positivity
  have hN0 : (0 : ℤ) ≤ N := Nat.cast_nonneg N
  have hdiv : ∀ (a b c : ℝ), a * b / c = (a * b) * c⁻¹ := fun a b c ↦ div_eq_mul_inv (a * b) c
  by_cases hk : 1 ≤ k.1 <;> by_cases hm : 1 ≤ m.1
  · simp only [fourierBasisPBC_sin_part N hk, fourierBasisPBC_sin_part N hm, div_mul_div_comm]
    have hprod : ∀ j : LatticeIdx N,
        Real.sin ((j.1 : ℝ) * k.1 * (Real.pi / ((N : ℝ) + 1))) *
          Real.sin ((j.1 : ℝ) * m.1 * (Real.pi / ((N : ℝ) + 1))) =
        (Real.cos ((j.1 : ℝ) * (k.1 - m.1 : ℤ) * (Real.pi / ((N : ℝ) + 1))) -
          Real.cos ((j.1 : ℝ) * (k.1 + m.1 : ℤ) * (Real.pi / ((N : ℝ) + 1)))) * (2 : ℝ)⁻¹ := by
      intro j
      have h := Real.two_mul_sin_mul_sin
        ((j.1 : ℝ) * k.1 * (Real.pi / ((N : ℝ) + 1)))
        ((j.1 : ℝ) * m.1 * (Real.pi / ((N : ℝ) + 1)))
      rw [show (j.1 : ℝ) * k.1 * (Real.pi / ((N : ℝ) + 1)) -
            (j.1 : ℝ) * m.1 * (Real.pi / ((N : ℝ) + 1)) =
            (j.1 : ℝ) * (k.1 - m.1 : ℤ) * (Real.pi / ((N : ℝ) + 1)) by push_cast; ring,
          show (j.1 : ℝ) * k.1 * (Real.pi / ((N : ℝ) + 1)) +
            (j.1 : ℝ) * m.1 * (Real.pi / ((N : ℝ) + 1)) =
            (j.1 : ℝ) * (k.1 + m.1 : ℤ) * (Real.pi / ((N : ℝ) + 1)) by push_cast; ring] at h
      linarith
    simp_rw [hprod, hdiv]
    rw [Real.mul_self_sqrt hN1.le, ← Finset.sum_mul, ← Finset.sum_mul]
    simp only [Finset.sum_sub_distrib, sum_latticeIdx_cos]
    have hk2 := k.2
    have hm2 := m.2
    have hd1 : (2 * (N : ℤ) + 2) ∣ (k.1 - m.1) ↔ k = m := by
      constructor
      · rintro ⟨q, hq⟩
        have hq1 : (2 * (N : ℤ) + 2) * q ≤ 2 * (N : ℤ) + 1 := by omega
        have hq2 : -(2 * (N : ℤ) + 1) ≤ (2 * (N : ℤ) + 2) * q := by omega
        have hq0 : q = 0 := by nlinarith
        subst hq0
        ext; omega
      · rintro rfl; simp
    have hd2 : ¬ ((2 * (N : ℤ) + 2) ∣ (k.1 + m.1)) := by
      rintro ⟨q, hq⟩
      have hq1 : 2 ≤ (2 * (N : ℤ) + 2) * q := by omega
      have hq2 : (2 * (N : ℤ) + 2) * q ≤ 2 * (N : ℤ) := by omega
      have : 1 ≤ q := by nlinarith
      nlinarith
    simp only [hd1, hd2, ↓reduceIte, sub_zero]
    split_ifs with hkm
    · field_simp
    · simp
  · have hm' : m.1 ≤ 0 := by omega
    simp only [fourierBasisPBC_sin_part N hk, fourierBasisPBC_cos_part N hm', div_mul_div_comm]
    have hprod : ∀ j : LatticeIdx N,
        Real.sin ((j.1 : ℝ) * k.1 * (Real.pi / ((N : ℝ) + 1))) *
          Real.cos ((j.1 : ℝ) * m.1 * (Real.pi / ((N : ℝ) + 1))) =
        (Real.sin ((j.1 : ℝ) * (k.1 + m.1 : ℤ) * (Real.pi / ((N : ℝ) + 1))) +
          Real.sin ((j.1 : ℝ) * (k.1 - m.1 : ℤ) * (Real.pi / ((N : ℝ) + 1)))) * (2 : ℝ)⁻¹ := by
      intro j
      have h := Real.two_mul_sin_mul_cos
        ((j.1 : ℝ) * k.1 * (Real.pi / ((N : ℝ) + 1)))
        ((j.1 : ℝ) * m.1 * (Real.pi / ((N : ℝ) + 1)))
      rw [show (j.1 : ℝ) * k.1 * (Real.pi / ((N : ℝ) + 1)) +
            (j.1 : ℝ) * m.1 * (Real.pi / ((N : ℝ) + 1)) =
            (j.1 : ℝ) * (k.1 + m.1 : ℤ) * (Real.pi / ((N : ℝ) + 1)) by push_cast; ring,
          show (j.1 : ℝ) * k.1 * (Real.pi / ((N : ℝ) + 1)) -
            (j.1 : ℝ) * m.1 * (Real.pi / ((N : ℝ) + 1)) =
            (j.1 : ℝ) * (k.1 - m.1 : ℤ) * (Real.pi / ((N : ℝ) + 1)) by push_cast; ring] at h
      linarith
    simp_rw [hprod, hdiv]
    rw [← Finset.sum_mul, ← Finset.sum_mul]
    have hne : k ≠ m := by intro h; subst h; omega
    simp only [Finset.sum_add_distrib, sum_latticeIdx_sin, hne, ↓reduceIte]
    norm_num
  · have hk' : k.1 ≤ 0 := by omega
    simp only [fourierBasisPBC_cos_part N hk', fourierBasisPBC_sin_part N hm, div_mul_div_comm]
    have hprod : ∀ j : LatticeIdx N,
        Real.cos ((j.1 : ℝ) * k.1 * (Real.pi / ((N : ℝ) + 1))) *
          Real.sin ((j.1 : ℝ) * m.1 * (Real.pi / ((N : ℝ) + 1))) =
        (Real.sin ((j.1 : ℝ) * (m.1 + k.1 : ℤ) * (Real.pi / ((N : ℝ) + 1))) +
          Real.sin ((j.1 : ℝ) * (m.1 - k.1 : ℤ) * (Real.pi / ((N : ℝ) + 1)))) * (2 : ℝ)⁻¹ := by
      intro j
      have h := Real.two_mul_sin_mul_cos
        ((j.1 : ℝ) * m.1 * (Real.pi / ((N : ℝ) + 1)))
        ((j.1 : ℝ) * k.1 * (Real.pi / ((N : ℝ) + 1)))
      rw [show (j.1 : ℝ) * m.1 * (Real.pi / ((N : ℝ) + 1)) +
            (j.1 : ℝ) * k.1 * (Real.pi / ((N : ℝ) + 1)) =
            (j.1 : ℝ) * (m.1 + k.1 : ℤ) * (Real.pi / ((N : ℝ) + 1)) by push_cast; ring,
          show (j.1 : ℝ) * m.1 * (Real.pi / ((N : ℝ) + 1)) -
            (j.1 : ℝ) * k.1 * (Real.pi / ((N : ℝ) + 1)) =
            (j.1 : ℝ) * (m.1 - k.1 : ℤ) * (Real.pi / ((N : ℝ) + 1)) by push_cast; ring] at h
      linarith
    simp_rw [hprod, hdiv]
    rw [← Finset.sum_mul, ← Finset.sum_mul]
    have hne : k ≠ m := by intro h; subst h; omega
    simp only [Finset.sum_add_distrib, sum_latticeIdx_sin, hne, ↓reduceIte]
    norm_num
  · have hk' : k.1 ≤ 0 := by omega
    have hm' : m.1 ≤ 0 := by omega
    simp only [fourierBasisPBC_cos_part N hk', fourierBasisPBC_cos_part N hm', div_mul_div_comm]
    have hprod : ∀ j : LatticeIdx N,
        Real.cos ((j.1 : ℝ) * k.1 * (Real.pi / ((N : ℝ) + 1))) *
          Real.cos ((j.1 : ℝ) * m.1 * (Real.pi / ((N : ℝ) + 1))) =
        (Real.cos ((j.1 : ℝ) * (k.1 - m.1 : ℤ) * (Real.pi / ((N : ℝ) + 1))) +
          Real.cos ((j.1 : ℝ) * (k.1 + m.1 : ℤ) * (Real.pi / ((N : ℝ) + 1)))) * (2 : ℝ)⁻¹ := by
      intro j
      have h := Real.two_mul_cos_mul_cos
        ((j.1 : ℝ) * k.1 * (Real.pi / ((N : ℝ) + 1)))
        ((j.1 : ℝ) * m.1 * (Real.pi / ((N : ℝ) + 1)))
      rw [show (j.1 : ℝ) * k.1 * (Real.pi / ((N : ℝ) + 1)) -
            (j.1 : ℝ) * m.1 * (Real.pi / ((N : ℝ) + 1)) =
            (j.1 : ℝ) * (k.1 - m.1 : ℤ) * (Real.pi / ((N : ℝ) + 1)) by push_cast; ring,
          show (j.1 : ℝ) * k.1 * (Real.pi / ((N : ℝ) + 1)) +
            (j.1 : ℝ) * m.1 * (Real.pi / ((N : ℝ) + 1)) =
            (j.1 : ℝ) * (k.1 + m.1 : ℤ) * (Real.pi / ((N : ℝ) + 1)) by push_cast; ring] at h
      linarith
    simp_rw [hprod, hdiv]
    rw [← Finset.sum_mul, ← Finset.sum_mul]
    simp only [Finset.sum_add_distrib, sum_latticeIdx_cos, dvd_sub_latticeIdx_iff N hk' hm',
      dvd_add_latticeIdx_iff N hk' hm']
    by_cases hkm : k = m
    · subst hkm
      rw [ite_eq_left rfl, ite_eq_left rfl]
      by_cases hbd : k.1 = 0 ∨ k.1 = -(N : ℤ) - 1
      · rcases hbd with h0 | hN
        · rw [ite_eq_left (Or.inl h0), ite_eq_left (Or.inl ⟨h0, h0⟩),
            ← sq, Real.sq_sqrt hN2.le]
          field_simp; ring
        · rw [ite_eq_left (Or.inr hN), ite_eq_left (Or.inr ⟨hN, hN⟩),
            ← sq, Real.sq_sqrt hN2.le]
          field_simp; ring
      · rw [ite_eq_right hbd,
          ite_eq_right (by rintro (⟨h1, _⟩ | ⟨h1, _⟩) <;> exact hbd (by tauto)),
          add_zero, ← sq, Real.sq_sqrt hN1.le]
        field_simp
    · have hnot : ¬ ((k.1 = 0 ∧ m.1 = 0) ∨ (k.1 = -(N : ℤ) - 1 ∧ m.1 = -(N : ℤ) - 1)) := by
        rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> apply hkm <;> ext <;> omega
      rw [ite_eq_right hkm, ite_eq_right hkm, ite_eq_right hnot]
      norm_num

/-- Completeness (transpose orthogonality) of the periodic discrete Fourier basis. -/
theorem sum_fourierBasisPBC_transpose (N : ℕ) (j m : LatticeIdx N) :
    ∑ k : LatticeIdx N, fourierBasisPBC N k j * fourierBasisPBC N k m =
      if j = m then 1 else 0 := by
  let U : Matrix (LatticeIdx N) (LatticeIdx N) ℝ := Matrix.of (fourierBasisPBC N)
  have hUU : U * U.transpose = 1 := by
    ext k k'
    simpa [U, Matrix.mul_apply, Matrix.one_apply] using sum_fourierBasisPBC_mul N k k'
  let _ : Invertible U.det := Matrix.detInvertibleOfRightInverse U U.transpose hUU
  let _ : Invertible U := Matrix.invertibleOfDetInvertible U
  have hUtU : U.transpose * U = 1 := by
    have hinv : ⅟U = U.transpose := by
      calc ⅟U = ⅟U * (U * U.transpose) := by rw [hUU, mul_one]
        _ = (⅟U * U) * U.transpose := by rw [mul_assoc]
        _ = U.transpose := by rw [invOf_mul_self, one_mul]
    rw [← hinv, invOf_mul_self]
  have h := congrFun (congrFun hUtU j) m
  simpa [U, Matrix.mul_apply, Matrix.one_apply] using h

lemma fourierBasisPBC_reflectIdx (N : ℕ) (k j : LatticeIdx N) :
    fourierBasisPBC N k (reflectIdx N j) =
      if 1 ≤ k.1 then -fourierBasisPBC N k j else fourierBasisPBC N k j := by
  have hj := j.2
  have hk := k.2
  by_cases hk1 : 1 ≤ k.1
  · rw [ite_eq_left (by omega), fourierBasisPBC_sin_part N hk1, fourierBasisPBC_sin_part N hk1]
    dsimp [reflectIdx]
    split_ifs with hN
    · have h1 : ((⟨-(N : ℤ) - 1, by omega⟩ : LatticeIdx N).1 : ℝ) * k.1 *
          (Real.pi / ((N : ℝ) + 1)) = -(k.1 : ℝ) * Real.pi := by
        push_cast; field_simp; ring
      have h2 : (j.1 : ℝ) * k.1 * (Real.pi / ((N : ℝ) + 1)) = -(k.1 : ℝ) * Real.pi := by
        rw [hN]; push_cast; field_simp; ring
      rw [h1, h2, show -(k.1 : ℝ) * Real.pi = (-k.1 : ℤ) * Real.pi by push_cast; ring,
        Real.sin_int_mul_pi]
      simp
    · dsimp
      push_cast
      rw [show (-(j.1 : ℝ)) * k.1 * (Real.pi / ((N : ℝ) + 1)) =
          -((j.1 : ℝ) * k.1 * (Real.pi / ((N : ℝ) + 1))) by ring, Real.sin_neg, neg_div]
  · rw [ite_eq_right (by omega), fourierBasisPBC_cos_part N (by omega),
      fourierBasisPBC_cos_part N (by omega)]
    by_cases hN : j.1 = -(N : ℤ) - 1
    · simp only [reflectIdx, hN, ↓reduceDIte]
    · simp only [reflectIdx, hN, ↓reduceDIte, Int.cast_neg]
      rw [show -(j.1 : ℝ) * k.1 * (Real.pi / ((N : ℝ) + 1)) =
          -((j.1 : ℝ) * k.1 * (Real.pi / ((N : ℝ) + 1))) by ring, Real.cos_neg]

/-- Orthonormality of the Dirichlet discrete sine basis `(2.6)`. -/
theorem sum_fourierBasisDBC_mul (N : ℕ) (k m : Fin N) :
    ∑ j : Fin N, fourierBasisDBC N k j * fourierBasisDBC N m j =
      if k = m then 1 else 0 := by
  let k' : LatticeIdx N := ⟨(k.1 : ℤ) + 1, by omega⟩
  let m' : LatticeIdx N := ⟨(m.1 : ℤ) + 1, by omega⟩
  have hk' : 1 ≤ k'.1 := by dsimp [k']; omega
  have hm' : 1 ≤ m'.1 := by dsimp [m']; omega
  have hPBC := sum_fourierBasisPBC_mul N k' m'
  have hsplit : (∑ j : LatticeIdx N, fourierBasisPBC N k' j * fourierBasisPBC N m' j) =
      2 * ∑ j : Fin N,
        fourierBasisPBC N k' ⟨(j.1 : ℤ) + 1, by omega⟩ *
          fourierBasisPBC N m' ⟨(j.1 : ℤ) + 1, by omega⟩ := by
    let g : LatticeIdx N → ℝ := fun j ↦ fourierBasisPBC N k' j * fourierBasisPBC N m' j
    have hg_even : ∀ j : LatticeIdx N, g (reflectIdx N j) = g j := fun j ↦ by
      dsimp [g]
      rw [fourierBasisPBC_reflectIdx N k' j, fourierBasisPBC_reflectIdx N m' j,
        ite_eq_left (by omega), ite_eq_left (by omega), neg_mul_neg]
    have hg0 : g ⟨0, by omega⟩ = 0 := by
      simp [g, fourierBasisPBC_sin_part N hk']
    have hgN : g ⟨-(N : ℤ) - 1, by omega⟩ = 0 := by
      dsimp [g]
      rw [fourierBasisPBC_sin_part N hk', fourierBasisPBC_sin_part N hm']
      have harg : ((-(N : ℤ) - 1 : ℤ) : ℝ) * k'.1 * (Real.pi / ((N : ℝ) + 1)) =
          (-k'.1 : ℤ) * Real.pi := by
        push_cast; field_simp; ring
      rw [harg, Real.sin_int_mul_pi]
      simp
    let e : (Fin N ⊕ Fin N ⊕ Unit ⊕ Unit) ≃ LatticeIdx N :=
      { toFun := Sum.elim (fun j ↦ ⟨(j.1 : ℤ) + 1, by omega⟩)
          (Sum.elim (fun j ↦ ⟨-(j.1 : ℤ) - 1, by omega⟩)
            (Sum.elim (fun _ ↦ ⟨0, by omega⟩) (fun _ ↦ ⟨-(N : ℤ) - 1, by omega⟩)))
        invFun := fun j ↦
          if h1 : 1 ≤ j.1 then Sum.inl ⟨(j.1 - 1).toNat, by have := j.2; omega⟩
          else if h2 : -(N : ℤ) ≤ j.1 ∧ j.1 ≤ -1 then
            Sum.inr (Sum.inl ⟨(-j.1 - 1).toNat, by omega⟩)
          else if h0 : j.1 = 0 then Sum.inr (Sum.inr (Sum.inl ()))
          else Sum.inr (Sum.inr (Sum.inr ()))
        left_inv := by
          rintro (j | j | ⟨⟩ | ⟨⟩) <;> dsimp
          · have h1 : (1 : ℤ) ≤ (j.1 : ℤ) + 1 := by omega
            simp only [h1, ↓reduceDIte]
            congr 1; ext; simp
          · have h1 : ¬ ((1 : ℤ) ≤ -(j.1 : ℤ) - 1) := by omega
            have h2 : -(N : ℤ) ≤ -(j.1 : ℤ) - 1 ∧ -(j.1 : ℤ) - 1 ≤ -1 := by omega
            simp only [h1, h2, true_and, ↓reduceDIte]
            congr 2; ext; simp
          · simp
          · have hN0 : (0 : ℤ) ≤ N := Nat.cast_nonneg N
            have h1 : ¬ ((1 : ℤ) ≤ -(N : ℤ) - 1) := by omega
            have h2 : ¬ (-(N : ℤ) ≤ -(N : ℤ) - 1 ∧ -(N : ℤ) - 1 ≤ -1) := by omega
            have h0 : -(N : ℤ) - 1 ≠ 0 := by omega
            simp only [h1, h2, h0, ↓reduceDIte, ite_false]
        right_inv := by
          intro j
          have := j.2
          dsimp
          split_ifs with h1 h2 h0 <;> ext <;> simp at * <;> omega }
    rw [← Equiv.sum_comp e g]
    simp only [Fintype.sum_sum_type, Fintype.sum_unique, e, Equiv.coe_fn_mk, Sum.elim_inl,
      Sum.elim_inr]
    have hneg : ∀ j : Fin N,
        g ⟨-(j.1 : ℤ) - 1, by omega⟩ = g ⟨(j.1 : ℤ) + 1, by omega⟩ := fun j ↦ by
      have href : reflectIdx N ⟨(j.1 : ℤ) + 1, by omega⟩ = ⟨-(j.1 : ℤ) - 1, by omega⟩ := by
        dsimp [reflectIdx]
        split_ifs <;> try omega
        ext; simp; omega
      rw [← href, hg_even]
    simp_rw [hneg, hg0, hgN, add_zero]
    ring
  have hDBC : ∀ j : Fin N,
      fourierBasisDBC N k j = Real.sqrt 2 * fourierBasisPBC N k' ⟨(j.1 : ℤ) + 1, by omega⟩ := by
    intro j
    rw [fourierBasisDBC_def, fourierBasisPBC_sin_part N hk']
    dsimp [k']
    push_cast
    ring_nf
  have hmDBC : ∀ j : Fin N,
      fourierBasisDBC N m j = Real.sqrt 2 * fourierBasisPBC N m' ⟨(j.1 : ℤ) + 1, by omega⟩ := by
    intro j
    rw [fourierBasisDBC_def, fourierBasisPBC_sin_part N hm']
    dsimp [m']
    push_cast
    ring_nf
  have hsum : ∑ j : Fin N, fourierBasisDBC N k j * fourierBasisDBC N m j =
      2 * ∑ j : Fin N,
        fourierBasisPBC N k' ⟨(j.1 : ℤ) + 1, by omega⟩ *
          fourierBasisPBC N m' ⟨(j.1 : ℤ) + 1, by omega⟩ := by
    simp_rw [hDBC, hmDBC]
    calc ∑ j : Fin N, (Real.sqrt 2 * fourierBasisPBC N k' ⟨(j.1 : ℤ) + 1, by omega⟩) *
          (Real.sqrt 2 * fourierBasisPBC N m' ⟨(j.1 : ℤ) + 1, by omega⟩)
        = ∑ j : Fin N, (Real.sqrt 2 ^ 2) *
            (fourierBasisPBC N k' ⟨(j.1 : ℤ) + 1, by omega⟩ *
              fourierBasisPBC N m' ⟨(j.1 : ℤ) + 1, by omega⟩) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
      _ = 2 * ∑ j : Fin N,
            fourierBasisPBC N k' ⟨(j.1 : ℤ) + 1, by omega⟩ *
              fourierBasisPBC N m' ⟨(j.1 : ℤ) + 1, by omega⟩ := by
          rw [← Finset.mul_sum, Real.sq_sqrt (by norm_num)]
  rw [hsum, ← hsplit, hPBC]
  have heq : (k' = m') ↔ (k = m) := by
    simp [k', m', LatticeIdx.ext_iff, Fin.ext_iff]
  simp [heq]

/-- Completeness (transpose orthogonality) of the Dirichlet discrete sine basis. -/
theorem sum_fourierBasisDBC_transpose (N : ℕ) (j m : Fin N) :
    ∑ k : Fin N, fourierBasisDBC N k j * fourierBasisDBC N k m =
      if j = m then 1 else 0 := by
  let U : Matrix (Fin N) (Fin N) ℝ := Matrix.of (fourierBasisDBC N)
  have hUU : U * U.transpose = 1 := by
    ext k k'
    simpa [U, Matrix.mul_apply, Matrix.one_apply] using sum_fourierBasisDBC_mul N k k'
  let _ : Invertible U.det := Matrix.detInvertibleOfRightInverse U U.transpose hUU
  let _ : Invertible U := Matrix.invertibleOfDetInvertible U
  have hUtU : U.transpose * U = 1 := by
    have hinv : ⅟U = U.transpose := by
      calc ⅟U = ⅟U * (U * U.transpose) := by rw [hUU, mul_one]
        _ = (⅟U * U) * U.transpose := by rw [mul_assoc]
        _ = U.transpose := by rw [invOf_mul_self, one_mul]
    rw [← hinv, invOf_mul_self]
  have h := congrFun (congrFun hUtU j) m
  simpa [U, Matrix.mul_apply, Matrix.one_apply] using h

private lemma shiftRightIdx_mul_eq (N : ℕ) (j k : LatticeIdx N) :
    ∃ m : ℤ, ((shiftRightIdx N j).1 : ℝ) * k.1 * (Real.pi / ((N : ℝ) + 1)) =
      (j.1 + 1 : ℝ) * k.1 * (Real.pi / ((N : ℝ) + 1)) + m * (2 * Real.pi) := by
  have hN1 : (N : ℝ) + 1 ≠ 0 := by positivity
  dsimp [shiftRightIdx]
  split_ifs with h
  · refine ⟨-k.1, ?_⟩
    rw [h]
    push_cast
    field_simp
    ring
  · refine ⟨0, ?_⟩
    push_cast
    ring

private lemma shiftLeftIdx_mul_eq (N : ℕ) (j k : LatticeIdx N) :
    ∃ m : ℤ, ((shiftLeftIdx N j).1 : ℝ) * k.1 * (Real.pi / ((N : ℝ) + 1)) =
      (j.1 - 1 : ℝ) * k.1 * (Real.pi / ((N : ℝ) + 1)) + m * (2 * Real.pi) := by
  have hN1 : (N : ℝ) + 1 ≠ 0 := by positivity
  dsimp [shiftLeftIdx]
  split_ifs with h
  · refine ⟨k.1, ?_⟩
    rw [h]
    push_cast
    field_simp
    ring
  · refine ⟨0, ?_⟩
    push_cast
    ring

/-- The discrete Fourier basis diagonalizes `discreteLaplacian` with eigenvalues
`4 sin²(k π / (2 N + 2))`. -/
theorem discreteLaplacian_fourierBasisPBC (N : ℕ) (k j : LatticeIdx N) :
    discreteLaplacian N (fourierBasisPBC N k) j =
      4 * Real.sin ((k.1 : ℝ) * Real.pi / (2 * (N : ℝ) + 2)) ^ 2 * fourierBasisPBC N k j := by
  have hN1 : (N : ℝ) + 1 ≠ 0 := by positivity
  have hhalf : (k.1 : ℝ) * (Real.pi / ((N : ℝ) + 1)) =
      2 * ((k.1 : ℝ) * Real.pi / (2 * (N : ℝ) + 2)) := by
    field_simp
  have hcos_id : 2 - 2 * Real.cos ((k.1 : ℝ) * (Real.pi / ((N : ℝ) + 1))) =
      4 * Real.sin ((k.1 : ℝ) * Real.pi / (2 * (N : ℝ) + 2)) ^ 2 := by
    rw [hhalf, Real.cos_two_mul, Real.cos_sq']
    ring
  rw [discreteLaplacian_def]
  obtain ⟨mr, hmr⟩ := shiftRightIdx_mul_eq N j k
  obtain ⟨ml, hml⟩ := shiftLeftIdx_mul_eq N j k
  by_cases hk1 : 1 ≤ k.1
  · simp_rw [fourierBasisPBC_sin_part N hk1, hmr, hml, Real.sin_add_int_mul_two_pi]
    have htrig : Real.sin ((j.1 + 1 : ℝ) * k.1 * (Real.pi / ((N : ℝ) + 1))) +
        Real.sin ((j.1 - 1 : ℝ) * k.1 * (Real.pi / ((N : ℝ) + 1))) =
        2 * Real.sin ((j.1 : ℝ) * k.1 * (Real.pi / ((N : ℝ) + 1))) *
          Real.cos ((k.1 : ℝ) * (Real.pi / ((N : ℝ) + 1))) := by
      rw [show (j.1 + 1 : ℝ) * k.1 * (Real.pi / ((N : ℝ) + 1)) =
            (j.1 : ℝ) * k.1 * (Real.pi / ((N : ℝ) + 1)) +
            (k.1 : ℝ) * (Real.pi / ((N : ℝ) + 1)) by ring,
          show (j.1 - 1 : ℝ) * k.1 * (Real.pi / ((N : ℝ) + 1)) =
            (j.1 : ℝ) * k.1 * (Real.pi / ((N : ℝ) + 1)) -
            (k.1 : ℝ) * (Real.pi / ((N : ℝ) + 1)) by ring,
          Real.sin_add, Real.sin_sub]
      ring
    rw [← hcos_id]
    calc 2 * (Real.sin ((j.1 : ℝ) * k.1 * (Real.pi / ((N : ℝ) + 1))) / Real.sqrt ((N : ℝ) + 1)) -
          Real.sin ((j.1 + 1 : ℝ) * k.1 * (Real.pi / ((N : ℝ) + 1))) / Real.sqrt ((N : ℝ) + 1) -
          Real.sin ((j.1 - 1 : ℝ) * k.1 * (Real.pi / ((N : ℝ) + 1))) / Real.sqrt ((N : ℝ) + 1)
        = (2 * Real.sin ((j.1 : ℝ) * k.1 * (Real.pi / ((N : ℝ) + 1))) -
            (Real.sin ((j.1 + 1 : ℝ) * k.1 * (Real.pi / ((N : ℝ) + 1))) +
              Real.sin ((j.1 - 1 : ℝ) * k.1 * (Real.pi / ((N : ℝ) + 1))))) /
            Real.sqrt ((N : ℝ) + 1) := by ring
      _ = (2 - 2 * Real.cos ((k.1 : ℝ) * (Real.pi / ((N : ℝ) + 1)))) *
            (Real.sin ((j.1 : ℝ) * k.1 * (Real.pi / ((N : ℝ) + 1))) /
              Real.sqrt ((N : ℝ) + 1)) := by rw [htrig]; ring
  · have hk0 : k.1 ≤ 0 := by omega
    simp_rw [fourierBasisPBC_cos_part N hk0, hmr, hml, Real.cos_add_int_mul_two_pi]
    have htrig : Real.cos ((j.1 + 1 : ℝ) * k.1 * (Real.pi / ((N : ℝ) + 1))) +
        Real.cos ((j.1 - 1 : ℝ) * k.1 * (Real.pi / ((N : ℝ) + 1))) =
        2 * Real.cos ((j.1 : ℝ) * k.1 * (Real.pi / ((N : ℝ) + 1))) *
          Real.cos ((k.1 : ℝ) * (Real.pi / ((N : ℝ) + 1))) := by
      rw [show (j.1 + 1 : ℝ) * k.1 * (Real.pi / ((N : ℝ) + 1)) =
            (j.1 : ℝ) * k.1 * (Real.pi / ((N : ℝ) + 1)) +
            (k.1 : ℝ) * (Real.pi / ((N : ℝ) + 1)) by ring,
          show (j.1 - 1 : ℝ) * k.1 * (Real.pi / ((N : ℝ) + 1)) =
            (j.1 : ℝ) * k.1 * (Real.pi / ((N : ℝ) + 1)) -
            (k.1 : ℝ) * (Real.pi / ((N : ℝ) + 1)) by ring,
          Real.cos_add, Real.cos_sub]
      ring
    rw [← hcos_id]
    set d : ℝ := if k.1 = 0 ∨ k.1 = -(N : ℤ) - 1 then Real.sqrt (2 * (N : ℝ) + 2)
      else Real.sqrt ((N : ℝ) + 1)
    calc 2 * (Real.cos ((j.1 : ℝ) * k.1 * (Real.pi / ((N : ℝ) + 1))) / d) -
          Real.cos ((j.1 + 1 : ℝ) * k.1 * (Real.pi / ((N : ℝ) + 1))) / d -
          Real.cos ((j.1 - 1 : ℝ) * k.1 * (Real.pi / ((N : ℝ) + 1))) / d
        = (2 * Real.cos ((j.1 : ℝ) * k.1 * (Real.pi / ((N : ℝ) + 1))) -
            (Real.cos ((j.1 + 1 : ℝ) * k.1 * (Real.pi / ((N : ℝ) + 1))) +
              Real.cos ((j.1 - 1 : ℝ) * k.1 * (Real.pi / ((N : ℝ) + 1))))) / d := by ring
      _ = (2 - 2 * Real.cos ((k.1 : ℝ) * (Real.pi / ((N : ℝ) + 1)))) *
            (Real.cos ((j.1 : ℝ) * k.1 * (Real.pi / ((N : ℝ) + 1))) / d) := by
          rw [htrig]; ring

end DiscreteFourier

end Papers.arxiv_0802_2211
