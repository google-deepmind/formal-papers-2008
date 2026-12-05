module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Alvaro Francisco Huertas-Rosero,
"An Algorithm for Singular Value Decomposition of Matrices in Blocks", arXiv:0804.4305 (v2,
DCS Technical Report TR-2008-269, 2008-06-07), https://arxiv.org/abs/0804.4305.
Original paper copyright (c) 2008 Alvaro Francisco Huertas-Rosero, licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties (see Sections 5-6 of
https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.Analysis.Matrix.CompactSVD
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.Analysis.Matrix.PosDef
public import TauCeti.Analysis.Matrix.SingularValues
import TauCeti.Analysis.Matrix.FunctionalCalculus

/-!
# Economy SVD, Rayleigh Extremality, Frobenius Trace, and Norm Sorting

Formalization of Section 2.3 (`getting the economy decomposition`) and Sections 3–4 (`Frobenius
norm and a better starting point` and `Partial SVD`) of Alvaro Francisco Huertas-Rosero,
*An Algorithm for Singular Value Decomposition of Matrices in Blocks* (`arXiv:0804.4305v2`,
lines 121–185 and 381–382 of `SVD_block_algorithm.tex`, Eqs. 7–15): the economy SVD via the
Gram matrix `Aᵀ * A`, Rayleigh-quotient extremality and eigenvector characterization for the top
singular value, Frobenius-trace identities, row/column Euclidean norm vectors, and descending
norm sorting with `k`-subset Frobenius optimality.

## Main declarations

* **Economy SVD via `Aᵀ * A`**: `Papers.«arxiv-0804.4305».economySVD_outer_ne_one_of_lt`,
  `Papers.«arxiv-0804.4305».economySVDLeftSlice`,
  `Papers.«arxiv-0804.4305».economySVDLeftSlice_def`,
  `Papers.«arxiv-0804.4305».economySVDLeftSlice_apply`,
  `Papers.«arxiv-0804.4305».economySVD_transpose_mul_leftSlice`,
  `Papers.«arxiv-0804.4305».economySVD_mul_one_sub_outer`,
  `Papers.«arxiv-0804.4305».economySVD_factorization`,
  `Papers.«arxiv-0804.4305».economySVD_cfc_inv_sqrt_mul_sqrt_of_posDef`,
  `Papers.«arxiv-0804.4305».economySVD_cfc_inv_sqrt_mul_sqrt`,
  `Papers.«arxiv-0804.4305».economySVD_isCompactSVD`,
  `Papers.«arxiv-0804.4305».economySVD_exists_gram_decomp`,
  `Papers.«arxiv-0804.4305».economySVD_exists_compactSVD`.
* **Rayleigh quotient & Frobenius trace**:
  `Papers.«arxiv-0804.4305».rayleighSingular_transpose_mul_self`,
  `Papers.«arxiv-0804.4305».rayleighSingular_mul_transpose_self`,
  `Papers.«arxiv-0804.4305».eq_eigenvector_of_rayleighSingular_transpose_mul_self_eq`,
  `Papers.«arxiv-0804.4305».eq_eigenvector_of_rayleighSingular_mul_transpose_self_eq`,
  `Papers.«arxiv-0804.4305».economySVD_trace_transpose_mul_self_eq_sum_sq`,
  `Papers.«arxiv-0804.4305».economySVD_trace_mul_transpose_self`,
  `Papers.«arxiv-0804.4305».economySVD_trace_eq_sum_sq_compactSVD`,
  `Papers.«arxiv-0804.4305».economySVD_trace_eq_sum_sq_singularValues`.
* **Row/column norm vectors & descending norm sorting**:
  `Papers.«arxiv-0804.4305».rowNormVec`, `Papers.«arxiv-0804.4305».rowNormVec_def`,
  `Papers.«arxiv-0804.4305».rowNormVec_apply`, `Papers.«arxiv-0804.4305».rowNormVec_nonneg`,
  `Papers.«arxiv-0804.4305».rowNormVec_norm_sq`, `Papers.«arxiv-0804.4305».colNormVec`,
  `Papers.«arxiv-0804.4305».colNormVec_def`, `Papers.«arxiv-0804.4305».colNormVec_apply`,
  `Papers.«arxiv-0804.4305».colNormVec_nonneg`, `Papers.«arxiv-0804.4305».colNormVec_norm_sq`,
  `Papers.«arxiv-0804.4305».normSortRowPerm`, `Papers.«arxiv-0804.4305».normSortRowPerm_def`,
  `Papers.«arxiv-0804.4305».normSortColPerm`, `Papers.«arxiv-0804.4305».normSortColPerm_def`,
  `Papers.«arxiv-0804.4305».normSortMatrix`, `Papers.«arxiv-0804.4305».normSortMatrix_def`,
  `Papers.«arxiv-0804.4305».normSortMatrix_apply`,
  `Papers.«arxiv-0804.4305».normSortMatrix_rowNormVec`,
  `Papers.«arxiv-0804.4305».normSortMatrix_colNormVec`,
  `Papers.«arxiv-0804.4305».normSortMatrix_rowNormVec_antitone`,
  `Papers.«arxiv-0804.4305».normSortMatrix_colNormVec_antitone`,
  `Papers.«arxiv-0804.4305».normSortMatrix_singularValues_eq`,
  `Papers.«arxiv-0804.4305».normSortMatrix_trace_transpose_mul_self`,
  `Papers.«arxiv-0804.4305».normSortMatrix_frobenius_subset_le`.

## Source correspondence

Corresponds to `SVD_block_algorithm.tex` (`arXiv:0804.4305v2`):
* Section 2.3 (lines 121–146, Eqs. 7–10): Eq. 7
  (`Papers.«arxiv-0804.4305».economySVD_outer_ne_one_of_lt`), Eq. 8
  (`Papers.«arxiv-0804.4305».economySVD_exists_gram_decomp`), Eq. 9
  (`Papers.«arxiv-0804.4305».economySVD_cfc_inv_sqrt_mul_sqrt_of_posDef`,
  `Papers.«arxiv-0804.4305».economySVD_cfc_inv_sqrt_mul_sqrt`,
  `Papers.«arxiv-0804.4305».economySVD_factorization`), line 141
  (`Papers.«arxiv-0804.4305».economySVDLeftSlice`), Eq. 10
  (`Papers.«arxiv-0804.4305».economySVD_transpose_mul_leftSlice`), and
  `Papers.«arxiv-0804.4305».economySVD_exists_compactSVD`.
* Sections 3–4 (lines 147–185, Eqs. 11–15) and Section 7 steps 2–3 (lines 381–382): Eq. 11
  (`Papers.«arxiv-0804.4305».rayleighSingular_mul_transpose_self`), Eq. 12
  (`Papers.«arxiv-0804.4305».rayleighSingular_transpose_mul_self`), line 152
  (`Papers.«arxiv-0804.4305».eq_eigenvector_of_rayleighSingular_transpose_mul_self_eq`,
  `Papers.«arxiv-0804.4305».eq_eigenvector_of_rayleighSingular_mul_transpose_self_eq`), Eq. 13
  (`Papers.«arxiv-0804.4305».economySVD_trace_transpose_mul_self_eq_sum_sq`), lines 163–166
  (`Papers.«arxiv-0804.4305».economySVD_trace_mul_transpose_self`), Eqs. 14–15
  (`Papers.«arxiv-0804.4305».economySVD_trace_eq_sum_sq_compactSVD`,
  `Papers.«arxiv-0804.4305».economySVD_trace_eq_sum_sq_singularValues`), line 170
  (`Papers.«arxiv-0804.4305».rowNormVec`, `Papers.«arxiv-0804.4305».rowNormVec_norm_sq`,
  `Papers.«arxiv-0804.4305».colNormVec`, `Papers.«arxiv-0804.4305».colNormVec_norm_sq`), and
  lines 150, 170–175, 381–382 (`Papers.«arxiv-0804.4305».normSortRowPerm`,
  `Papers.«arxiv-0804.4305».normSortColPerm`, `Papers.«arxiv-0804.4305».normSortMatrix`,
  `Papers.«arxiv-0804.4305».normSortMatrix_frobenius_subset_le`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_0804_4305

open Matrix
open scoped InnerProductSpace Matrix

/-! ### 1. Economy Decomposition via `Aᵀ * A` -/

section EconomySVD

/-- **Non-completeness of thin rectangular factors**: any `m × r` real matrix
`U : Matrix (Fin m) (Fin r) ℝ` with `r < m` satisfies `U * Uᵀ ≠ 1` (in particular, this applies
to orthonormal-column slices satisfying `Uᵀ * U = 1`). -/
theorem economySVD_outer_ne_one_of_lt {m r : ℕ} (U : Matrix (Fin m) (Fin r) ℝ)
    (hr : r < m) : U * Uᵀ ≠ 1 := by
  intro heq
  have hr1 : (U * Uᵀ).rank ≤ U.rank := Matrix.rank_mul_le_left U Uᵀ
  have hr2 : U.rank ≤ r := by simpa only [Fintype.card_fin] using U.rank_le_card_width
  have hr3 : (1 : Matrix (Fin m) (Fin m) ℝ).rank = m := by simp
  rw [heq, hr3] at hr1; omega

/-- Left singular-vector slice `U = A * V * diagonal (fun i ↦ (√(d i))⁻¹)` constructed from a
right factor `V` and diagonal weights `d`. -/
noncomputable def economySVDLeftSlice {m n r : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (V : Matrix (Fin n) (Fin r) ℝ) (d : Fin r → ℝ) : Matrix (Fin m) (Fin r) ℝ :=
  A * V * Matrix.diagonal (fun i ↦ (Real.sqrt (d i))⁻¹)

/-- Definitional expansion of `Papers.«arxiv-0804.4305».economySVDLeftSlice`. -/
theorem economySVDLeftSlice_def {m n r : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (V : Matrix (Fin n) (Fin r) ℝ) (d : Fin r → ℝ) :
    economySVDLeftSlice A V d = A * V * Matrix.diagonal (fun i ↦ (Real.sqrt (d i))⁻¹) := by rfl

/-- Entrywise evaluation of `Papers.«arxiv-0804.4305».economySVDLeftSlice`. -/
@[simp, grind =]
theorem economySVDLeftSlice_apply {m n r : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (V : Matrix (Fin n) (Fin r) ℝ) (d : Fin r → ℝ) (i : Fin m) (k : Fin r) :
    economySVDLeftSlice A V d i k = (A * V) i k * (Real.sqrt (d k))⁻¹ := by
  simp [economySVDLeftSlice, Matrix.mul_diagonal]

/-- **Column orthonormality of the left slice**: if `Vᵀ * V = 1`, `∀ i, 0 < d i`, and
`Aᵀ * A = V * diagonal d * Vᵀ`, then
`(economySVDLeftSlice A V d)ᵀ * economySVDLeftSlice A V d = 1`. -/
theorem economySVD_transpose_mul_leftSlice {m n r : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {V : Matrix (Fin n) (Fin r) ℝ} {d : Fin r → ℝ}
    (hV : Vᵀ * V = 1) (hd : ∀ i, 0 < d i) (hGram : Aᵀ * A = V * Matrix.diagonal d * Vᵀ) :
    (economySVDLeftSlice A V d)ᵀ * economySVDLeftSlice A V d = 1 := by
  set w : Fin r → ℝ := fun i ↦ (Real.sqrt (d i))⁻¹
  calc
    (economySVDLeftSlice A V d)ᵀ * economySVDLeftSlice A V d
        = Matrix.diagonal w * Vᵀ * (Aᵀ * A) * V * Matrix.diagonal w := by
          simp only [economySVDLeftSlice_def, Matrix.transpose_mul, Matrix.diagonal_transpose,
            Matrix.mul_assoc]; rfl
    _ = Matrix.diagonal w * (Vᵀ * V) * Matrix.diagonal d * (Vᵀ * V) * Matrix.diagonal w := by
          rw [hGram]; simp only [Matrix.mul_assoc]
    _ = Matrix.diagonal w * Matrix.diagonal d * Matrix.diagonal w := by
          rw [hV, Matrix.mul_one, Matrix.mul_one]
    _ = Matrix.diagonal (fun i ↦ w i * d i * w i) := by
          rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    _ = 1 := by
          rw [← Matrix.diagonal_one]; congr 1; funext i
          have hsq : Real.sqrt (d i) ^ 2 = d i := Real.sq_sqrt (hd i).le
          have hs_ne : Real.sqrt (d i) ≠ 0 := (Real.sqrt_pos.mpr (hd i)).ne'
          dsimp [w]; field_simp [hs_ne]; exact hsq.symm

/-- **Null-complement annihilation**: if `Vᵀ * V = 1` and `Aᵀ * A = V * diagonal d * Vᵀ`, then
`A * (1 - V * Vᵀ) = 0`, even when `Aᵀ * A` is singular. -/
theorem economySVD_mul_one_sub_outer {m n r : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {V : Matrix (Fin n) (Fin r) ℝ} {d : Fin r → ℝ}
    (hV : Vᵀ * V = 1) (hGram : Aᵀ * A = V * Matrix.diagonal d * Vᵀ) :
    A * (1 - V * Vᵀ) = 0 := by
  let P : Matrix (Fin n) (Fin n) ℝ := 1 - V * Vᵀ
  have hVP : Vᵀ * P = 0 := by
    simp only [P, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hV, Matrix.one_mul,
      sub_self]
  have hGramP : (Aᵀ * A) * P = 0 := by
    rw [hGram, Matrix.mul_assoc, Matrix.mul_assoc, hVP, Matrix.mul_zero, Matrix.mul_zero]
  have hEtE : (A * P)ᵀ * (A * P) = 0 := by
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Aᵀ, hGramP, Matrix.mul_zero]
  ext i j
  have hdiag : ((A * P)ᵀ * (A * P)) j j = 0 := congrFun (congrFun hEtE j) j
  have hsum : ∑ k : Fin m, (A * P) k j ^ 2 = 0 := by
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, ← sq] using hdiag
  exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
    sq_nonneg ((A * P) k j)).mp hsum i (Finset.mem_univ i))

/-- **Economy SVD reconstruction**: if `Vᵀ * V = 1`, `∀ i, 0 < d i`, and
`Aᵀ * A = V * diagonal d * Vᵀ`, then `economySVDLeftSlice A V d * diagonal (√d) * Vᵀ = A`. -/
theorem economySVD_factorization {m n r : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {V : Matrix (Fin n) (Fin r) ℝ} {d : Fin r → ℝ}
    (hV : Vᵀ * V = 1) (hd : ∀ i, 0 < d i) (hGram : Aᵀ * A = V * Matrix.diagonal d * Vᵀ) :
    economySVDLeftSlice A V d * Matrix.diagonal (fun i ↦ Real.sqrt (d i)) * Vᵀ = A := by
  have hdiag : Matrix.diagonal (fun i ↦ (Real.sqrt (d i))⁻¹) *
      Matrix.diagonal (fun i ↦ Real.sqrt (d i)) = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; funext i; exact inv_mul_cancel₀ (Real.sqrt_pos.mpr (hd i)).ne'
  have hAVV : A * (V * Vᵀ) = A := by
    have hsub : A - A * (V * Vᵀ) = 0 := by
      simpa only [Matrix.mul_sub, Matrix.mul_one] using economySVD_mul_one_sub_outer hV hGram
    exact (sub_eq_zero.mp hsub).symm
  calc
    economySVDLeftSlice A V d * Matrix.diagonal (fun i ↦ Real.sqrt (d i)) * Vᵀ
        = A * V * (Matrix.diagonal (fun i ↦ (Real.sqrt (d i))⁻¹) *
            Matrix.diagonal (fun i ↦ Real.sqrt (d i))) * Vᵀ := by
          simp only [economySVDLeftSlice_def, Matrix.mul_assoc]
    _ = A * (V * Vᵀ) := by rw [hdiag, Matrix.mul_one, Matrix.mul_assoc]
    _ = A := hAVV

/-- **Positive definite Gram inverse-square-root cancellation**: when `(Aᵀ * A).PosDef`,
`cfc (fun t ↦ (Real.sqrt t)⁻¹) (Aᵀ * A) * cfc Real.sqrt (Aᵀ * A) = 1`. -/
theorem economySVD_cfc_inv_sqrt_mul_sqrt_of_posDef {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : (Aᵀ * A).PosDef) :
    cfc (fun t : ℝ ↦ (Real.sqrt t)⁻¹) (Aᵀ * A) * cfc Real.sqrt (Aᵀ * A) = 1 := by
  have hGh : (Aᵀ * A).IsHermitian := hA.isHermitian
  have hcont₁ : ContinuousOn (fun t : ℝ ↦ (Real.sqrt t)⁻¹) (spectrum ℝ (Aᵀ * A)) :=
    (Aᵀ * A).finite_real_spectrum.continuousOn _
  have hcont₂ : ContinuousOn Real.sqrt (spectrum ℝ (Aᵀ * A)) :=
    (Aᵀ * A).finite_real_spectrum.continuousOn _
  rw [← cfc_mul _ _ (Aᵀ * A) hcont₁ hcont₂]
  have hone : ∀ t ∈ spectrum ℝ (Aᵀ * A), (Real.sqrt t)⁻¹ * Real.sqrt t = 1 := by
    intro t ht
    obtain ⟨i, rfl⟩ := hGh.spectrum_real_eq_range_eigenvalues ▸ ht
    exact inv_mul_cancel₀ (Real.sqrt_pos.mpr (hA.eigenvalues_pos i)).ne'
  rw [cfc_congr hone, cfc_const (1 : ℝ) (Aᵀ * A) hGh.isSelfAdjoint, map_one]

/-- **Gram inverse-square-root identity (Eq. 9)**: for any real matrix `A`,
`A * cfc (fun t ↦ (Real.sqrt t)⁻¹) (Aᵀ * A) * cfc Real.sqrt (Aᵀ * A) = A`, including when
`Aᵀ * A` is singular. -/
theorem economySVD_cfc_inv_sqrt_mul_sqrt {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    A * cfc (fun t : ℝ ↦ (Real.sqrt t)⁻¹) (Aᵀ * A) * cfc Real.sqrt (Aᵀ * A) = A := by
  have hG_psd : (Aᵀ * A).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self A
  have hGh : (Aᵀ * A).IsHermitian := hG_psd.isHermitian
  let f : ℝ → ℝ := fun t ↦ (Real.sqrt t)⁻¹
  let g : ℝ → ℝ := Real.sqrt
  have hcont_f : ContinuousOn f (spectrum ℝ (Aᵀ * A)) :=
    (Aᵀ * A).finite_real_spectrum.continuousOn _
  have hcont_g : ContinuousOn g (spectrum ℝ (Aᵀ * A)) :=
    (Aᵀ * A).finite_real_spectrum.continuousOn _
  let P : Matrix (Fin n) (Fin n) ℝ := cfc f (Aᵀ * A) * cfc g (Aᵀ * A)
  have hP_cfc : P = cfc (fun t ↦ f t * g t) (Aᵀ * A) :=
    (cfc_mul f g (Aᵀ * A) hcont_f hcont_g).symm
  have hGP : (Aᵀ * A) * P = Aᵀ * A := by
    rw [hP_cfc, hGh.mul_cfc (fun t ↦ f t * g t)]
    have hid : ∀ t ∈ spectrum ℝ (Aᵀ * A), t * (f t * g t) = t := by
      intro t ht
      obtain ⟨i, rfl⟩ := hGh.spectrum_real_eq_range_eigenvalues ▸ ht
      have ht0 : 0 ≤ hGh.eigenvalues i := hG_psd.eigenvalues_nonneg i
      rcases eq_or_lt_of_le ht0 with ht_eq | ht_pos
      · rw [← ht_eq, zero_mul]
      · dsimp [f, g]
        rw [inv_mul_cancel₀ (Real.sqrt_pos.mpr ht_pos).ne', mul_one]
    rw [cfc_congr hid, cfc_id' ℝ (Aᵀ * A) hGh.isSelfAdjoint]
  let E : Matrix (Fin m) (Fin n) ℝ := A * (1 - P)
  have hEtE : Eᵀ * E = 0 := by
    calc Eᵀ * E
        = (1 - P)ᵀ * (Aᵀ * A) * (1 - P) := by
          simp only [E, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = (1 - P)ᵀ * ((Aᵀ * A) - (Aᵀ * A) * P) := by
          rw [Matrix.mul_assoc, Matrix.mul_sub, Matrix.mul_one]
      _ = 0 := by rw [hGP, sub_self, Matrix.mul_zero]
  have hE0 : E = 0 := by
    ext i j
    have hdiag : (Eᵀ * E) j j = 0 := congrFun (congrFun hEtE j) j
    have hsum : ∑ k : Fin m, E k j ^ 2 = 0 := by
      simpa only [Matrix.mul_apply, Matrix.transpose_apply, ← sq] using hdiag
    exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
      sq_nonneg (E k j)).mp hsum i (Finset.mem_univ i))
  have hsub : A - A * P = 0 := by
    simpa only [E, Matrix.mul_sub, Matrix.mul_one] using hE0
  rw [Matrix.mul_assoc]
  exact (sub_eq_zero.mp hsub).symm

/-- Bundled compact SVD certificate for
`Papers.«arxiv-0804.4305».economySVDLeftSlice A V d`. -/
theorem economySVD_isCompactSVD {m n r : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {V : Matrix (Fin n) (Fin r) ℝ} {d : Fin r → ℝ}
    (hV : Vᵀ * V = 1) (hd : ∀ i, 0 < d i) (hGram : Aᵀ * A = V * Matrix.diagonal d * Vᵀ) :
    ({ U := economySVDLeftSlice A V d, s := fun i ↦ Real.sqrt (d i), V := V } :
      CompactSVD m n r).IsCompactSVD A := by
  rw [CompactSVD.isCompactSVD_iff, CompactSVD.eval_def]
  exact ⟨economySVD_transpose_mul_leftSlice hV hd hGram, hV,
    fun i ↦ Real.sqrt_nonneg (d i), (economySVD_factorization hV hd hGram).symm⟩

/-- **Unconditional Gram eigendecomposition at exact rank**: every real matrix
`A : Matrix (Fin m) (Fin n) ℝ` admits an orthonormal-column `n × rank A` slice `V` and strictly
positive eigenvalues `d : Fin A.rank → ℝ` such that `Aᵀ * A = V * diagonal d * Vᵀ`. -/
theorem economySVD_exists_gram_decomp {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    ∃ (V : Matrix (Fin n) (Fin A.rank) ℝ) (d : Fin A.rank → ℝ),
      Vᵀ * V = 1 ∧ (∀ i, 0 < d i) ∧ Aᵀ * A = V * Matrix.diagonal d * Vᵀ := by
  obtain ⟨D, hD⟩ := exists_orderedThinSVD A
  have hr_le : A.rank ≤ min m n :=
    le_min (by simpa only [Fintype.card_fin] using A.rank_le_card_height)
      (by simpa only [Fintype.card_fin] using A.rank_le_card_width)
  let ι : Fin A.rank → Fin (min m n) := Fin.castLE hr_le
  let V : Matrix (Fin n) (Fin A.rank) ℝ := D.V.submatrix id ι
  let d : Fin A.rank → ℝ := fun k ↦ D.s (ι k) ^ 2
  have hD_comp := (CompactSVD.isCompactSVD_iff D A).mp hD.1
  have hV_gram : Vᵀ * V = 1 := by
    ext a b
    have hVV : (D.Vᵀ * D.V) (ι a) (ι b) =
        (1 : Matrix (Fin (min m n)) (Fin (min m n)) ℝ) (ι a) (ι b) :=
      congrFun (congrFun hD_comp.2.1 (ι a)) (ι b)
    simpa only [V, ι, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
      Matrix.one_apply, Fin.castLE_inj] using hVV
  have hd_pos : ∀ k : Fin A.rank, 0 < d k := fun k ↦
    sq_pos_of_pos ((hD.singularValues_pos_iff_lt_rank (ι k)).mpr k.isLt)
  have hAA : Aᵀ * A = D.V * Matrix.diagonal (fun k ↦ D.s k ^ 2) * D.Vᵀ := by
    rw [hD_comp.2.2.2, CompactSVD.eval_def, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.diagonal_transpose]
    calc
      D.V * (Matrix.diagonal D.s * D.Uᵀ) * (D.U * Matrix.diagonal D.s * D.Vᵀ)
          = D.V * Matrix.diagonal D.s * (D.Uᵀ * D.U) * Matrix.diagonal D.s * D.Vᵀ := by
            simp only [Matrix.mul_assoc]
      _ = D.V * (Matrix.diagonal D.s * Matrix.diagonal D.s) * D.Vᵀ := by
            rw [hD_comp.1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = D.V * Matrix.diagonal (fun k ↦ D.s k ^ 2) * D.Vᵀ := by
            rw [Matrix.diagonal_mul_diagonal]; congr 3; funext k; exact (sq (D.s k)).symm
  have htail : ∀ k : Fin (min m n), A.rank ≤ (k : ℕ) → D.s k = 0 := fun k hk ↦ by
    have hnot : ¬ 0 < D.s k := by rw [hD.singularValues_pos_iff_lt_rank k]; omega
    exact le_antisymm (not_lt.mp hnot) (hD_comp.2.2.1 k)
  have hGram : Aᵀ * A = V * Matrix.diagonal d * Vᵀ := by
    rw [hAA]; ext i j; rw [Matrix.mul_apply, Matrix.mul_apply]
    simp_rw [Matrix.mul_diagonal, Matrix.transpose_apply]; symm
    rw [← Finset.sum_subset (s₁ := Finset.univ.image ι) (Finset.subset_univ _)]
    · rw [Finset.sum_image fun a _ b _ hab ↦ Fin.castLE_injective hr_le hab]; rfl
    · intro k _ hk
      have hge : A.rank ≤ (k : ℕ) := by
        by_contra hlt
        exact hk (Finset.mem_image.mpr ⟨⟨k, Nat.lt_of_not_le hlt⟩, Finset.mem_univ _, rfl⟩)
      rw [htail k hge, zero_pow two_ne_zero, mul_zero, zero_mul]
  exact ⟨V, d, hV_gram, hd_pos, hGram⟩

/-- **Existence of rank-`A.rank` economy SVD**: every real matrix admits an exact rank-`A.rank`
compact SVD constructed via `Papers.«arxiv-0804.4305».economySVDLeftSlice`. -/
theorem economySVD_exists_compactSVD {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    ∃ D : CompactSVD m n A.rank, D.IsCompactSVD A ∧ ∀ k, 0 < D.s k := by
  obtain ⟨V, d, hV, hd, hGram⟩ := economySVD_exists_gram_decomp A
  exact ⟨⟨economySVDLeftSlice A V d, fun i ↦ Real.sqrt (d i), V⟩,
    economySVD_isCompactSVD hV hd hGram, fun i ↦ Real.sqrt_pos.mpr (hd i)⟩

end EconomySVD

/-! ### 2. Rayleigh Quotient, Frobenius Trace, Norm Vectors, and Norm Sorting -/

section RayleighAndFrobenius

private lemma rayleigh_transpose_mul_self_inner_eq_norm_sq {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (Φ : EuclideanSpace ℝ (Fin n)) :
    ⟪Φ, (Aᵀ * A).toEuclideanLin Φ⟫_ℝ = ‖A.toEuclideanLin Φ‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← LinearMap.adjoint_inner_right,
    ← toEuclideanLin_conjTranspose_eq_adjoint, conjTranspose_eq_transpose_of_trivial]
  simp only [toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply]

/-- **Right Rayleigh quotient maximization**: on a nonempty `m × n` matrix, the maximum of
`⟪Φ, (Aᵀ * A) Φ⟫` over unit vectors `Φ` equals `σ₀(A) ^ 2`. -/
theorem rayleighSingular_transpose_mul_self {m n : ℕ} [NeZero m] [NeZero n]
    (A : Matrix (Fin m) (Fin n) ℝ) :
    IsGreatest {x : ℝ | ∃ Φ : EuclideanSpace ℝ (Fin n), ‖Φ‖ = 1 ∧
      x = ⟪Φ, (Aᵀ * A).toEuclideanLin Φ⟫_ℝ} ((toEuclideanLin A).singularValues 0 ^ 2) := by
  have hmin : 0 < min m n := lt_min (NeZero.pos m) (NeZero.pos n)
  obtain ⟨D, hD⟩ := exists_orderedThinSVD A
  have hσ0 : D.s ⟨0, hmin⟩ = (toEuclideanLin A).singularValues 0 := by
    simpa using hD.singularValues_eq ⟨0, hmin⟩
  have hnorm0 : ‖A.toEuclideanLin.toContinuousLinearMap‖ =
      (toEuclideanLin A).singularValues 0 := by
    rw [← hσ0, hD.singularValues_zero_eq_l2_opNorm hmin]
  refine ⟨?_, ?_⟩
  · let Φ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun j ↦ D.V j ⟨0, hmin⟩)
    have hΦ_norm : ‖Φ‖ = 1 := by
      have hsq : ‖Φ‖ ^ 2 = 1 := by
        have hdot := hD.1.dotProduct_col_V ⟨0, hmin⟩ ⟨0, hmin⟩
        simpa only [EuclideanSpace.norm_sq_eq, Φ, Real.norm_eq_abs, sq_abs, dotProduct,
          ← sq, ↓reduceIte] using hdot
      exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hsq)
    have hΦ_eig : (Aᵀ * A).toEuclideanLin Φ = ((toEuclideanLin A).singularValues 0 ^ 2) • Φ := by
      ext j
      have hgram := congrFun (hD.1.transpose_mul_self_mulVec_col_V ⟨0, hmin⟩) j
      simpa only [Φ, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Pi.smul_apply, smul_eq_mul,
        WithLp.ofLp_smul, WithLp.ofLp_toLp, hσ0] using hgram
    refine ⟨Φ, hΦ_norm, ?_⟩
    rw [hΦ_eig, real_inner_smul_right, real_inner_self_eq_norm_sq, hΦ_norm, one_pow, mul_one]
  · rintro x ⟨Φ, hΦ, rfl⟩
    rw [rayleigh_transpose_mul_self_inner_eq_norm_sq]
    have hle : ‖A.toEuclideanLin Φ‖ ≤ (toEuclideanLin A).singularValues 0 := by
      have hop := A.toEuclideanLin.toContinuousLinearMap.le_opNorm Φ
      rw [LinearMap.coe_toContinuousLinearMap', hΦ, mul_one, hnorm0] at hop; exact hop
    exact pow_le_pow_left₀ (norm_nonneg _) hle 2

/-- **Left Rayleigh quotient maximization**: on a nonempty `m × n` matrix, the maximum of
`⟪Ψ, (A * Aᵀ) Ψ⟫` over unit vectors `Ψ` equals `σ₀(A) ^ 2`. -/
theorem rayleighSingular_mul_transpose_self {m n : ℕ} [NeZero m] [NeZero n]
    (A : Matrix (Fin m) (Fin n) ℝ) :
    IsGreatest {x : ℝ | ∃ Ψ : EuclideanSpace ℝ (Fin m), ‖Ψ‖ = 1 ∧
      x = ⟪Ψ, (A * Aᵀ).toEuclideanLin Ψ⟫_ℝ} ((toEuclideanLin A).singularValues 0 ^ 2) := by
  have hadj : (toEuclideanLin Aᵀ).singularValues = (toEuclideanLin A).singularValues := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial, toEuclideanLin_conjTranspose_eq_adjoint,
      LinearMap.singularValues_adjoint]
  simpa only [Matrix.transpose_transpose, hadj] using rayleighSingular_transpose_mul_self Aᵀ

/-- **Right Rayleigh quotient maximizers are top right singular eigenvectors**: if `‖Φ‖ = 1`
and `⟪Φ, (Aᵀ * A).toEuclideanLin Φ⟫_ℝ = σ₀(A) ^ 2`, then
`(Aᵀ * A).toEuclideanLin Φ = (σ₀(A) ^ 2) • Φ`. -/
theorem eq_eigenvector_of_rayleighSingular_transpose_mul_self_eq {m n : ℕ} [NeZero m] [NeZero n]
    (A : Matrix (Fin m) (Fin n) ℝ) {Φ : EuclideanSpace ℝ (Fin n)} (hΦ : ‖Φ‖ = 1)
    (hmax : ⟪Φ, (Aᵀ * A).toEuclideanLin Φ⟫_ℝ = (toEuclideanLin A).singularValues 0 ^ 2) :
    (Aᵀ * A).toEuclideanLin Φ = ((toEuclideanLin A).singularValues 0 ^ 2) • Φ := by
  set μ : ℝ := (toEuclideanLin A).singularValues 0 ^ 2
  have hupper := (rayleighSingular_transpose_mul_self A).2
  have hbound : ∀ x : EuclideanSpace ℝ (Fin n),
      ⟪x, (Aᵀ * A).toEuclideanLin x⟫_ℝ ≤ μ * ‖x‖ ^ 2 := by
    intro x
    by_cases hx : x = 0
    · rw [hx, inner_zero_left, norm_zero, zero_pow two_ne_zero, mul_zero]
    · have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
      let u : EuclideanSpace ℝ (Fin n) := (‖x‖⁻¹) • x
      have hu_norm : ‖u‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnx.le), inv_mul_cancel₀ hnx.ne']
      have hu_le : ⟪u, (Aᵀ * A).toEuclideanLin u⟫_ℝ ≤ μ := hupper ⟨u, hu_norm, rfl⟩
      have hu_inner : ⟪u, (Aᵀ * A).toEuclideanLin u⟫_ℝ =
          (‖x‖ ^ 2)⁻¹ * ⟪x, (Aᵀ * A).toEuclideanLin x⟫_ℝ := by
        dsimp [u]
        rw [map_smul, real_inner_smul_left, real_inner_smul_right]
        ring
      rw [hu_inner] at hu_le
      have hnx2 : 0 < ‖x‖ ^ 2 := sq_pos_of_pos hnx
      calc ⟪x, (Aᵀ * A).toEuclideanLin x⟫_ℝ
          = ‖x‖ ^ 2 * ((‖x‖ ^ 2)⁻¹ * ⟪x, (Aᵀ * A).toEuclideanLin x⟫_ℝ) := by
            rw [← mul_assoc, mul_inv_cancel₀ hnx2.ne', one_mul]
        _ ≤ ‖x‖ ^ 2 * μ := mul_le_mul_of_nonneg_left hu_le hnx2.le
        _ = μ * ‖x‖ ^ 2 := mul_comm _ _
  let T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    μ • LinearMap.id - (Aᵀ * A).toEuclideanLin
  have hgram_symm : ∀ x y : EuclideanSpace ℝ (Fin n),
      ⟪x, (Aᵀ * A).toEuclideanLin y⟫_ℝ = ⟪(Aᵀ * A).toEuclideanLin x, y⟫_ℝ := by
    intro x y
    have h1 : ∀ u v : EuclideanSpace ℝ (Fin n),
        ⟪u, (Aᵀ * A).toEuclideanLin v⟫_ℝ = ⟪A.toEuclideanLin u, A.toEuclideanLin v⟫_ℝ := by
      intro u v
      have hcomp : (Aᵀ * A).toEuclideanLin v = Aᵀ.toEuclideanLin (A.toEuclideanLin v) := by
        simp only [toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply]
      rw [hcomp, ← Matrix.conjTranspose_eq_transpose_of_trivial,
        toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]
    rw [h1 x y, real_inner_comm, ← h1 y x, real_inner_comm y]
  have hT_symm : ∀ x y : EuclideanSpace ℝ (Fin n), ⟪x, T y⟫_ℝ = ⟪T x, y⟫_ℝ := by
    intro x y
    simp only [T, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      inner_sub_right, inner_sub_left, real_inner_smul_right, real_inner_smul_left,
      hgram_symm x y]
  have hT_nonneg : ∀ x : EuclideanSpace ℝ (Fin n), 0 ≤ ⟪x, T x⟫_ℝ := by
    intro x
    simp only [T, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    linarith [hbound x]
  have hT_Φ : ⟪Φ, T Φ⟫_ℝ = 0 := by
    simp only [T, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hΦ, one_pow, mul_one,
      hmax, sub_self]
  let v : EuclideanSpace ℝ (Fin n) := T Φ
  have hquad : ∀ t : ℝ, 0 ≤ 2 * t * ‖v‖ ^ 2 + t ^ 2 * ⟪v, T v⟫_ℝ := by
    intro t
    have hnonneg := hT_nonneg (Φ + t • v)
    have hexp : ⟪Φ + t • v, T (Φ + t • v)⟫_ℝ =
        2 * t * ‖v‖ ^ 2 + t ^ 2 * ⟪v, T v⟫_ℝ := by
      rw [map_add, map_smul, inner_add_left, inner_add_right, inner_add_right,
        real_inner_smul_left, real_inner_smul_left, real_inner_smul_right,
        real_inner_smul_right]
      change ⟪Φ, v⟫_ℝ + t * ⟪Φ, T v⟫_ℝ + (t * ⟪v, v⟫_ℝ + t * (t * ⟪v, T v⟫_ℝ)) =
        2 * t * ‖v‖ ^ 2 + t ^ 2 * ⟪v, T v⟫_ℝ
      rw [hT_Φ, hT_symm Φ v, show (T Φ : EuclideanSpace ℝ (Fin n)) = v from rfl,
        real_inner_self_eq_norm_sq]
      ring
    linarith
  set a : ℝ := ‖v‖ ^ 2
  set b : ℝ := ⟪v, T v⟫_ℝ
  have hb0 : 0 ≤ b := hT_nonneg v
  have hb1 : (0 : ℝ) < b + 1 := by linarith
  have hinst := hquad (-a / (b + 1))
  have hmul : 0 ≤ (2 * (-a / (b + 1)) * a + (-a / (b + 1)) ^ 2 * b) * (b + 1) ^ 2 :=
    mul_nonneg hinst (sq_nonneg (b + 1))
  have hid : (2 * (-a / (b + 1)) * a + (-a / (b + 1)) ^ 2 * b) * (b + 1) ^ 2 =
      -(a ^ 2 * (b + 2)) := by
    field_simp [hb1.ne']
    ring
  rw [hid] at hmul
  have ha2_le : a ^ 2 ≤ 0 := by nlinarith
  have ha2_eq : a ^ 2 = 0 := le_antisymm ha2_le (sq_nonneg a)
  have ha_eq : a = 0 := sq_eq_zero_iff.mp ha2_eq
  have hv_norm : ‖v‖ = 0 := sq_eq_zero_iff.mp ha_eq
  have hv_zero : v = 0 := norm_eq_zero.mp hv_norm
  have hsub : μ • Φ - (Aᵀ * A).toEuclideanLin Φ = 0 := hv_zero
  exact (sub_eq_zero.mp hsub).symm

/-- **Left Rayleigh quotient maximizers are top left singular eigenvectors**: if `‖Ψ‖ = 1`
and `⟪Ψ, (A * Aᵀ).toEuclideanLin Ψ⟫_ℝ = σ₀(A) ^ 2`, then
`(A * Aᵀ).toEuclideanLin Ψ = (σ₀(A) ^ 2) • Ψ`. -/
theorem eq_eigenvector_of_rayleighSingular_mul_transpose_self_eq {m n : ℕ} [NeZero m] [NeZero n]
    (A : Matrix (Fin m) (Fin n) ℝ) {Ψ : EuclideanSpace ℝ (Fin m)} (hΨ : ‖Ψ‖ = 1)
    (hmax : ⟪Ψ, (A * Aᵀ).toEuclideanLin Ψ⟫_ℝ = (toEuclideanLin A).singularValues 0 ^ 2) :
    (A * Aᵀ).toEuclideanLin Ψ = ((toEuclideanLin A).singularValues 0 ^ 2) • Ψ := by
  have hadj : (toEuclideanLin Aᵀ).singularValues = (toEuclideanLin A).singularValues := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial, toEuclideanLin_conjTranspose_eq_adjoint,
      LinearMap.singularValues_adjoint]
  simpa only [Matrix.transpose_transpose, hadj] using
    eq_eigenvector_of_rayleighSingular_transpose_mul_self_eq Aᵀ hΨ
      (by simpa only [Matrix.transpose_transpose, hadj] using hmax)

/-- **Frobenius trace identity**: `(Aᵀ * A).trace = ∑ i, ∑ j, A i j ^ 2`. -/
theorem economySVD_trace_transpose_mul_self_eq_sum_sq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    (Aᵀ * A).trace = ∑ i : Fin m, ∑ j : Fin n, A i j ^ 2 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, ← sq]
  exact Finset.sum_comm

/-- **Gram trace commutativity**: `(A * Aᵀ).trace = (Aᵀ * A).trace`. -/
theorem economySVD_trace_mul_transpose_self {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    (A * Aᵀ).trace = (Aᵀ * A).trace := Matrix.trace_mul_comm A Aᵀ

/-- **Frobenius trace via compact SVD**: for any compact SVD `D` of `A`,
`(Aᵀ * A).trace = ∑ k, D.s k ^ 2`. -/
theorem economySVD_trace_eq_sum_sq_compactSVD {m n r : ℕ} {D : CompactSVD m n r}
    {A : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsCompactSVD A) :
    (Aᵀ * A).trace = ∑ k : Fin r, D.s k ^ 2 := hD.sum_sq_eq_trace_transpose_mul_self.symm

/-- **Frobenius trace via singular values**: `(Aᵀ * A).trace = ∑ k : Fin (min m n), σₖ(A) ^ 2`. -/
theorem economySVD_trace_eq_sum_sq_singularValues {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    (Aᵀ * A).trace = ∑ k : Fin (min m n), (toEuclideanLin A).singularValues k ^ 2 := by
  obtain ⟨D, hD⟩ := exists_orderedThinSVD A
  rw [economySVD_trace_eq_sum_sq_compactSVD hD.1]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [hD.singularValues_eq k]

/-- Vector of Euclidean norms of the rows of `A`. -/
noncomputable def rowNormVec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun i ↦ Real.sqrt (∑ j : Fin n, A i j ^ 2)

/-- Definitional expansion of `Papers.«arxiv-0804.4305».rowNormVec`. -/
theorem rowNormVec_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    rowNormVec A = WithLp.toLp 2 fun i ↦ Real.sqrt (∑ j : Fin n, A i j ^ 2) := by rfl

/-- Coordinate evaluation of `Papers.«arxiv-0804.4305».rowNormVec`. -/
@[simp, grind =]
theorem rowNormVec_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) :
    rowNormVec A i = Real.sqrt (∑ j : Fin n, A i j ^ 2) := by rfl

/-- Every coordinate of `Papers.«arxiv-0804.4305».rowNormVec A` is nonnegative. -/
theorem rowNormVec_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) :
    0 ≤ rowNormVec A i := Real.sqrt_nonneg _

/-- The squared Euclidean norm of `Papers.«arxiv-0804.4305».rowNormVec A` equals
`(Aᵀ * A).trace`. -/
theorem rowNormVec_norm_sq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    ‖rowNormVec A‖ ^ 2 = (Aᵀ * A).trace := by
  rw [EuclideanSpace.norm_sq_eq, economySVD_trace_transpose_mul_self_eq_sum_sq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [rowNormVec_apply, Real.norm_eq_abs, sq_abs]
  exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Vector of Euclidean norms of the columns of `A`. -/
noncomputable def colNormVec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun j ↦ Real.sqrt (∑ i : Fin m, A i j ^ 2)

/-- Definitional expansion of `Papers.«arxiv-0804.4305».colNormVec`. -/
theorem colNormVec_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    colNormVec A = WithLp.toLp 2 fun j ↦ Real.sqrt (∑ i : Fin m, A i j ^ 2) := by rfl

/-- Coordinate evaluation of `Papers.«arxiv-0804.4305».colNormVec`. -/
@[simp, grind =]
theorem colNormVec_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (j : Fin n) :
    colNormVec A j = Real.sqrt (∑ i : Fin m, A i j ^ 2) := by rfl

/-- Every coordinate of `Papers.«arxiv-0804.4305».colNormVec A` is nonnegative. -/
theorem colNormVec_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (j : Fin n) :
    0 ≤ colNormVec A j := Real.sqrt_nonneg _

/-- The squared Euclidean norm of `Papers.«arxiv-0804.4305».colNormVec A` equals
`(Aᵀ * A).trace`. -/
theorem colNormVec_norm_sq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    ‖colNormVec A‖ ^ 2 = (Aᵀ * A).trace := by
  rw [EuclideanSpace.norm_sq_eq, economySVD_trace_transpose_mul_self_eq_sum_sq, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [colNormVec_apply, Real.norm_eq_abs, sq_abs]
  exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Row permutation sorting the row norms of `A` in descending (antitone) order via
`Tuple.sort`. -/
noncomputable def normSortRowPerm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    Equiv.Perm (Fin m) :=
  Tuple.sort (OrderDual.toDual ∘ fun i ↦ rowNormVec A i)

/-- Definitional expansion of `Papers.«arxiv-0804.4305».normSortRowPerm`. -/
theorem normSortRowPerm_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    normSortRowPerm A = Tuple.sort (OrderDual.toDual ∘ fun i ↦ rowNormVec A i) := by rfl

/-- Column permutation sorting the column norms of `A` in descending (antitone) order via
`Tuple.sort`. -/
noncomputable def normSortColPerm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    Equiv.Perm (Fin n) :=
  Tuple.sort (OrderDual.toDual ∘ fun j ↦ colNormVec A j)

/-- Definitional expansion of `Papers.«arxiv-0804.4305».normSortColPerm`. -/
theorem normSortColPerm_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    normSortColPerm A = Tuple.sort (OrderDual.toDual ∘ fun j ↦ colNormVec A j) := by rfl

/-- Matrix obtained from `A` by permuting rows and columns in descending order of their
Euclidean norms. -/
noncomputable def normSortMatrix {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin m) (Fin n) ℝ :=
  A.submatrix (normSortRowPerm A) (normSortColPerm A)

/-- Definitional expansion of `Papers.«arxiv-0804.4305».normSortMatrix`. -/
theorem normSortMatrix_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    normSortMatrix A = A.submatrix (normSortRowPerm A) (normSortColPerm A) := by rfl

/-- Entrywise evaluation of `Papers.«arxiv-0804.4305».normSortMatrix`. -/
@[simp, grind =]
theorem normSortMatrix_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) (j : Fin n) :
    normSortMatrix A i j = A (normSortRowPerm A i) (normSortColPerm A j) := by rfl

/-- Permuting columns does not change row norms: `rowNormVec (normSortMatrix A) i` is the
`normSortRowPerm A i`-th row norm of `A`. -/
theorem normSortMatrix_rowNormVec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) :
    rowNormVec (normSortMatrix A) i = rowNormVec A (normSortRowPerm A i) := by
  simp only [rowNormVec_apply, normSortMatrix_apply]
  exact congrArg Real.sqrt (Equiv.sum_comp (normSortColPerm A)
    fun j ↦ A (normSortRowPerm A i) j ^ 2)

/-- Permuting rows does not change column norms: `colNormVec (normSortMatrix A) j` is the
`normSortColPerm A j`-th column norm of `A`. -/
theorem normSortMatrix_colNormVec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (j : Fin n) :
    colNormVec (normSortMatrix A) j = colNormVec A (normSortColPerm A j) := by
  simp only [colNormVec_apply, normSortMatrix_apply]
  exact congrArg Real.sqrt (Equiv.sum_comp (normSortRowPerm A)
    fun i ↦ A i (normSortColPerm A j) ^ 2)

/-- The row norms of `Papers.«arxiv-0804.4305».normSortMatrix A` are sorted in descending
(`Antitone`) order. -/
theorem normSortMatrix_rowNormVec_antitone {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    Antitone fun i ↦ rowNormVec (normSortMatrix A) i := by
  have h : (fun i ↦ rowNormVec (normSortMatrix A) i) =
      (fun i ↦ rowNormVec A i) ∘ Tuple.sortDesc (fun i ↦ rowNormVec A i) :=
    funext fun i ↦ normSortMatrix_rowNormVec A i
  rw [h]; exact Tuple.antitone_sortDesc _

/-- The column norms of `Papers.«arxiv-0804.4305».normSortMatrix A` are sorted in descending
(`Antitone`) order. -/
theorem normSortMatrix_colNormVec_antitone {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    Antitone fun j ↦ colNormVec (normSortMatrix A) j := by
  have h : (fun j ↦ colNormVec (normSortMatrix A) j) =
      (fun j ↦ colNormVec A j) ∘ Tuple.sortDesc (fun j ↦ colNormVec A j) :=
    funext fun j ↦ normSortMatrix_colNormVec A j
  rw [h]; exact Tuple.antitone_sortDesc _

private lemma normSort_permMatrix_mem_unitaryGroup {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    σ.permMatrix ℝ ∈ Matrix.unitaryGroup (Fin n) ℝ := by
  rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, Matrix.conjTranspose_permMatrix,
    ← Matrix.permMatrix_mul, inv_mul_cancel, Matrix.permMatrix_one]

private lemma submatrix_perm_eq_permMatrix_mul {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (σ : Equiv.Perm (Fin m)) (τ : Equiv.Perm (Fin n)) :
    A.submatrix σ τ = σ.permMatrix ℝ * A * (τ⁻¹).permMatrix ℝ := by
  ext i j
  rw [Matrix.submatrix_apply, Matrix.mul_apply, Finset.sum_eq_single (τ j)
    (fun k _ hk ↦ by
      have hk' : (τ⁻¹).permMatrix ℝ k j = 0 := by
        simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply,
          show (Equiv.symm τ) k ≠ j from fun h ↦ hk (τ.eq_symm_apply.mp h.symm).symm]
      rw [hk', mul_zero])
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  have hright : (τ⁻¹).permMatrix ℝ (τ j) j = 1 := by
    simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]
  have hleft : (σ.permMatrix ℝ * A) i (τ j) = A (σ i) (τ j) := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (σ i)
      (fun k _ hk ↦ by
        have hk' : σ.permMatrix ℝ i k = 0 := by
          simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, hk.symm]
        rw [hk', zero_mul])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]
  rw [hright, mul_one, hleft]

/-- `Papers.«arxiv-0804.4305».normSortMatrix A` has the exact same singular values as `A`. -/
theorem normSortMatrix_singularValues_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    (toEuclideanLin (normSortMatrix A)).singularValues = (toEuclideanLin A).singularValues := by
  rw [normSortMatrix_def, submatrix_perm_eq_permMatrix_mul, Matrix.mul_assoc,
    singularValues_toEuclideanLin_unitary_mul _ ⟨_, normSort_permMatrix_mem_unitaryGroup _⟩,
    singularValues_toEuclideanLin_mul_unitary _ ⟨_, normSort_permMatrix_mem_unitaryGroup _⟩]

/-- `Papers.«arxiv-0804.4305».normSortMatrix A` preserves the squared Frobenius norm
`(Aᵀ * A).trace`. -/
theorem normSortMatrix_trace_transpose_mul_self {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    ((normSortMatrix A)ᵀ * normSortMatrix A).trace = (Aᵀ * A).trace := by
  rw [economySVD_trace_transpose_mul_self_eq_sum_sq,
    economySVD_trace_transpose_mul_self_eq_sum_sq]
  simp only [normSortMatrix_apply]
  calc
    ∑ i : Fin m, ∑ j : Fin n, A (normSortRowPerm A i) (normSortColPerm A j) ^ 2
        = ∑ i : Fin m, ∑ j : Fin n, A (normSortRowPerm A i) j ^ 2 :=
          Finset.sum_congr rfl fun i _ ↦
            Equiv.sum_comp (normSortColPerm A) fun j ↦ A (normSortRowPerm A i) j ^ 2
    _ = ∑ i : Fin m, ∑ j : Fin n, A i j ^ 2 :=
          Equiv.sum_comp (normSortRowPerm A) fun i ↦ ∑ j : Fin n, A i j ^ 2

private lemma fin_val_le_of_strictMono {k n : ℕ} {e : Fin k → Fin n} (he : StrictMono e)
    (j : Fin k) : (j : ℕ) ≤ (e j : ℕ) := by
  have hrec : ∀ m (hm : m < k), m ≤ (e ⟨m, hm⟩ : ℕ) := by
    intro m; induction m with
    | zero => intro _; exact Nat.zero_le _
    | succ m ih =>
      intro hm
      have hm' : m < k := Nat.lt_of_succ_lt hm
      exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih hm') (he (by simp [Fin.lt_def])))
  exact hrec j.1 j.2

/-- **Frobenius fraction optimality of column norm sorting**: for any `k ≤ n` and any
`k`-element column subset `S : Finset (Fin n)`, the captured squared Frobenius norm over `S` is at
most the sum of squared norms of the first `k` columns of
`Papers.«arxiv-0804.4305».normSortMatrix A`. -/
theorem normSortMatrix_frobenius_subset_le {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (hk : k ≤ n) {S : Finset (Fin n)} (hS : S.card = k) :
    ∑ j ∈ S, ∑ i : Fin m, A i j ^ 2 ≤
      ∑ j : Fin k, ∑ i : Fin m, normSortMatrix A i (Fin.castLE hk j) ^ 2 := by
  let σ := normSortColPerm A
  let T : Finset (Fin n) := S.image σ.symm
  have hT_card : T.card = k := by rw [Finset.card_image_of_injective S σ.symm.injective, hS]
  have hsum_eq : ∑ j ∈ S, ∑ i : Fin m, A i j ^ 2 = ∑ t ∈ T, ∑ i : Fin m, A i (σ t) ^ 2 := by
    rw [Finset.sum_image (fun a _ b _ hab ↦ σ.symm.injective hab)]
    refine Finset.sum_congr rfl fun a _ ↦ ?_; simp [σ]
  let g : Fin n → ℝ := fun t ↦ ∑ i : Fin m, normSortMatrix A i t ^ 2
  have hg_eq : ∀ t : Fin n, ∑ i : Fin m, A i (σ t) ^ 2 = g t := fun t ↦ by
    dsimp [g]; simpa only [normSortMatrix_apply, σ] using
      (Equiv.sum_comp (normSortRowPerm A) (fun i ↦ A i (σ t) ^ 2)).symm
  have hg_anti : Antitone g := fun a b hab ↦ by
    have hsq := pow_le_pow_left₀ (colNormVec_nonneg (normSortMatrix A) b)
      (normSortMatrix_colNormVec_antitone A hab) 2
    simpa only [g, colNormVec_apply, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      using hsq
  let e : Fin k ↪o Fin n := T.orderEmbOfFin hT_card
  have hT_sum : ∑ t ∈ T, g t = ∑ j : Fin k, g (e j) := by
    rw [← Finset.map_orderEmbOfFin_univ T hT_card, Finset.sum_map]; rfl
  rw [hsum_eq, Finset.sum_congr rfl (fun t _ ↦ hg_eq t), hT_sum]
  exact Finset.sum_le_sum fun j _ ↦ hg_anti (fin_val_le_of_strictMono e.strictMono j)

end RayleighAndFrobenius

end Papers.arxiv_0804_4305
