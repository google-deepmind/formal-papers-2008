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

public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.Analysis.Matrix.PosDef
public import Papers.arxiv_0804_4305.BlockHouseholder
import TauCeti.Analysis.Matrix.FunctionalCalculus

/-!
# Polar Factorization and Commuting Block Annihilation

Formalization of the polar-factorization block annihilation construction from Section 5
(lines 208–235, Eqs. 18–20) of Alvaro Francisco Huertas-Rosero, *An Algorithm for Singular Value
Decomposition of Matrices in Blocks* (`arXiv:0804.4305v2`, `SVD_block_algorithm.tex`), together
with counterexamples to the printed Eq. (20) parameter formulas and a commuting polar construction
for `(2, 1)`-block annihilation via `Papers.«arxiv-0804.4305».blockHouseholder`.

## Main declarations

- **Polar factorization (Eq. 18)**:
  `Papers.«arxiv-0804.4305».blockHouseholder_polar_posDef_iff_isUnit`,
  `Papers.«arxiv-0804.4305».blockHouseholder_polar_posDef_of_rank_eq`,
  `Papers.«arxiv-0804.4305».blockHouseholder_polar_factor`,
  `Papers.«arxiv-0804.4305».blockHouseholder_polar_factor_of_isUnit`.
- **Eq. (20) counterexamples**:
  `Papers.«arxiv-0804.4305».blockHouseholder_eq20_exponent_counterexample`,
  `Papers.«arxiv-0804.4305».blockHouseholder_eq20_noncomm_counterexample`.
- **Commuting polar block annihilation (Eqs. 19–20)**:
  `Papers.«arxiv-0804.4305».blockHouseholder_polar_annihilate_of_commute`,
  `Papers.«arxiv-0804.4305».blockHouseholder_polar_beta_eq_cfc_sqrt_of_posSemidef`,
  `Papers.«arxiv-0804.4305».blockHouseholder_polar_annihilate_comm_witness`.

## Source correspondence

Corresponds to `SVD_block_algorithm.tex` (`arXiv:0804.4305v2`):
- Section 5 (lines 208–215, Eq. 18, polar decomposition `A_{ij} = U_{ij} S_{ij}`):
  `Papers.«arxiv-0804.4305».blockHouseholder_polar_posDef_iff_isUnit`,
  `Papers.«arxiv-0804.4305».blockHouseholder_polar_posDef_of_rank_eq`,
  `Papers.«arxiv-0804.4305».blockHouseholder_polar_factor`,
  `Papers.«arxiv-0804.4305».blockHouseholder_polar_factor_of_isUnit`.
- Section 5 (lines 215–235, Eqs. 19–20, `(2, 1)`-block annihilation parameters):
  `Papers.«arxiv-0804.4305».blockHouseholder_eq20_exponent_counterexample`,
  `Papers.«arxiv-0804.4305».blockHouseholder_eq20_noncomm_counterexample`,
  `Papers.«arxiv-0804.4305».blockHouseholder_polar_annihilate_of_commute`,
  `Papers.«arxiv-0804.4305».blockHouseholder_polar_beta_eq_cfc_sqrt_of_posSemidef`,
  `Papers.«arxiv-0804.4305».blockHouseholder_polar_annihilate_comm_witness`.

## Formalization Notes

1. Printed Eq. (20) (`SVD_block_algorithm.tex:232`) writes
   `\alpha = (1_{m \times m} + S_{21} S_{11}^2 S_{21})^{-1/2}` and
   `\beta = (1_{m \times m} - \alpha^2)^{1/2}` instead of using `S_{11}^{-2}`. Already in the
   `1 × 1` positive definite case `S₁₁ = 2`, `S₂₁ = 1`, these formulas give
   `β * S₁₁ - α * S₂₁ = 3 / √5 ≠ 0` and fail to annihilate the `(2, 1)` block
   (`Papers.«arxiv-0804.4305».blockHouseholder_eq20_exponent_counterexample`).
2. Even after correcting the exponent (`S₁₁⁻¹` in place of `S₁₁`), Section 5 assumes `S₁₁`
   and `S₂₁` admit symmetric commuting parameters `α, β` satisfying `α ^ 2 + β ^ 2 = 1` and
   `β * S₁₁ - α * S₂₁ = 0`. When `S₁₁` and `S₂₁` are symmetric positive definite matrices that
   do not commute, no such `α, β` need exist
   (`Papers.«arxiv-0804.4305».blockHouseholder_eq20_noncomm_counterexample`).
-/

public section

namespace Papers.arxiv_0804_4305

open Matrix

section PolarAnnihilation

private lemma cfc_sqrt_sq_of_posSemidef {m : ℕ} {G : Matrix (Fin m) (Fin m) ℝ}
    (hG : G.PosSemidef) :
    cfc Real.sqrt G * cfc Real.sqrt G = G := by
  have hGh : G.IsHermitian := hG.isHermitian
  have hcont : ContinuousOn Real.sqrt (spectrum ℝ G) := G.finite_real_spectrum.continuousOn _
  rw [← cfc_mul Real.sqrt Real.sqrt G hcont hcont]
  calc cfc (fun t ↦ Real.sqrt t * Real.sqrt t) G
      = cfc id G := by
        refine cfc_congr fun t ht ↦ ?_
        obtain ⟨i, rfl⟩ := hGh.spectrum_real_eq_range_eigenvalues ▸ ht
        exact Real.mul_self_sqrt (hG.eigenvalues_nonneg i)
    _ = G := cfc_id' ℝ G hGh.isSelfAdjoint

private lemma posDef_cfc_of_pos {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : M.IsHermitian) {f : ℝ → ℝ} (hf : ∀ t ∈ spectrum ℝ M, 0 < f t) :
    (cfc f M).PosDef := by
  rw [hM.cfc_eq f, IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  have hdiag : (Matrix.diagonal (fun i ↦ f (hM.eigenvalues i))).PosDef :=
    Matrix.posDef_diagonal_iff.mpr fun i ↦ hf _ (hM.eigenvalues_mem_spectrum_real i)
  simpa only [RCLike.ofReal_real_eq_id, Function.comp_def, id_eq] using
    (Matrix.IsUnit.posDef_star_right_conjugate_iff Unitary.isUnit_coe).mpr hdiag

/-- For any real matrix `B`, `(Bᵀ * B).PosDef` holds if and only if the symmetric square root
`cfc Real.sqrt (Bᵀ * B)` is a unit. -/
theorem blockHouseholder_polar_posDef_iff_isUnit {n m : ℕ} (B : Matrix (Fin n) (Fin m) ℝ) :
    (Bᵀ * B).PosDef ↔ IsUnit (cfc Real.sqrt (Bᵀ * B)) := by
  have hG_psd : (Bᵀ * B).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self B
  have hsq : cfc Real.sqrt (Bᵀ * B) * cfc Real.sqrt (Bᵀ * B) = Bᵀ * B :=
    cfc_sqrt_sq_of_posSemidef hG_psd
  constructor
  · intro hG
    have hS : (cfc Real.sqrt (Bᵀ * B)).PosDef := by
      refine posDef_cfc_of_pos hG.isHermitian fun t ht ↦ ?_
      obtain ⟨i, rfl⟩ := hG.isHermitian.spectrum_real_eq_range_eigenvalues ▸ ht
      exact Real.sqrt_pos.mpr (hG.eigenvalues_pos i)
    exact hS.isUnit
  · intro hunit
    rw [hG_psd.posDef_iff_isUnit, ← hsq]
    exact hunit.mul hunit

/-- Full column rank `B.rank = m` implies `(Bᵀ * B).PosDef`. -/
theorem blockHouseholder_polar_posDef_of_rank_eq {n m : ℕ} {B : Matrix (Fin n) (Fin m) ℝ}
    (hrank : B.rank = m) : (Bᵀ * B).PosDef := by
  have hG_psd : (Bᵀ * B).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self B
  have hsurj : Bᵀ.mulVec.Surjective := by
    rw [Matrix.mulVec_surjective_iff_rank_eq_card, Matrix.rank_transpose, hrank, Fintype.card_fin]
  have hinj : Function.Injective B.mulVec := by
    intro x y hxy
    have hdot : ∀ z : Fin n → ℝ, z ⬝ᵥ (B *ᵥ (x - y)) = 0 := fun z ↦ by
      rw [Matrix.mulVec_sub, hxy, sub_self, dotProduct_zero]
    have hxt : ∀ w : Fin m → ℝ, w ⬝ᵥ (x - y) = 0 := fun w ↦ by
      obtain ⟨z, rfl⟩ := hsurj w
      rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec]
      exact hdot z
    have hnorm : (x - y) ⬝ᵥ (x - y) = 0 := hxt (x - y)
    have hzero : x - y = 0 := by
      ext i
      have hi := Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ mul_self_nonneg ((x - y) j))
        |>.mp hnorm i (Finset.mem_univ i)
      exact mul_self_eq_zero.mp hi
    exact sub_eq_zero.mp hzero
  rw [hG_psd.posDef_iff_isUnit, ← Matrix.mulVec_injective_iff_isUnit]
  intro x y hxy
  apply hinj
  have hzero : (Bᵀ * B) *ᵥ (x - y) = 0 := by rw [Matrix.mulVec_sub, hxy, sub_self]
  have hdot : (x - y) ⬝ᵥ ((Bᵀ * B) *ᵥ (x - y)) = 0 := by rw [hzero, dotProduct_zero]
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose] at hdot
  have hBxy : B *ᵥ (x - y) = 0 := by
    ext i
    have hi := Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ ↦ mul_self_nonneg ((B *ᵥ (x - y)) j)) |>.mp hdot i (Finset.mem_univ i)
    exact mul_self_eq_zero.mp hi
  rwa [Matrix.mulVec_sub, sub_eq_zero] at hBxy

/-- Polar factorization of a full-column-rank matrix `B` with `(Bᵀ * B).PosDef`:
`S = cfc Real.sqrt (Bᵀ * B)` is symmetric positive definite and `U = B * S⁻¹` satisfies
`Uᵀ * U = 1` and `B = U * S`. -/
theorem blockHouseholder_polar_factor {n m : ℕ} {B : Matrix (Fin n) (Fin m) ℝ}
    (hB : (Bᵀ * B).PosDef) :
    let S := cfc Real.sqrt (Bᵀ * B)
    let U := B * S⁻¹
    S.PosDef ∧ Uᵀ * U = 1 ∧ B = U * S ∧ S.IsSymm := by
  intro S U
  have hS_posDef : S.PosDef := by
    refine posDef_cfc_of_pos hB.isHermitian fun t ht ↦ ?_
    obtain ⟨i, rfl⟩ := hB.isHermitian.spectrum_real_eq_range_eigenvalues ▸ ht
    exact Real.sqrt_pos.mpr (hB.eigenvalues_pos i)
  have hS_symm : S.IsSymm := hS_posDef.isHermitian.isSymm
  have hS_det : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hS_posDef.isUnit
  have hS_sq : S * S = Bᵀ * B := cfc_sqrt_sq_of_posSemidef hB.posSemidef
  have hS_inv_symm : (S⁻¹)ᵀ = S⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hS_symm.eq]
  have hUtU : Uᵀ * U = 1 := by
    calc (B * S⁻¹)ᵀ * (B * S⁻¹)
        = (S⁻¹)ᵀ * (Bᵀ * B) * S⁻¹ := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = S⁻¹ * (S * S) * S⁻¹ := by rw [hS_inv_symm, hS_sq]
      _ = (S⁻¹ * S) * (S * S⁻¹) := by simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [Matrix.nonsing_inv_mul S hS_det, Matrix.mul_nonsing_inv S hS_det, Matrix.mul_one]
  have hB_eq : B = U * S := by
    calc B = B * (S⁻¹ * S) := by rw [Matrix.nonsing_inv_mul S hS_det, Matrix.mul_one]
      _ = (B * S⁻¹) * S := (Matrix.mul_assoc B S⁻¹ S).symm
  exact ⟨hS_posDef, hUtU, hB_eq, hS_symm⟩

/-- Polar factorization of `B` assuming `IsUnit (cfc Real.sqrt (Bᵀ * B))`:
`S = cfc Real.sqrt (Bᵀ * B)` is symmetric positive definite and `U = B * S⁻¹` satisfies
`Uᵀ * U = 1` and `B = U * S`. -/
theorem blockHouseholder_polar_factor_of_isUnit {n m : ℕ} {B : Matrix (Fin n) (Fin m) ℝ}
    (hS : IsUnit (cfc Real.sqrt (Bᵀ * B))) :
    let S := cfc Real.sqrt (Bᵀ * B)
    let U := B * S⁻¹
    S.PosDef ∧ Uᵀ * U = 1 ∧ B = U * S ∧ S.IsSymm :=
  blockHouseholder_polar_factor ((blockHouseholder_polar_posDef_iff_isUnit B).mpr hS)

private lemma cfc_fin_one_scalar (f : ℝ → ℝ) (c : ℝ) :
    cfc f (Matrix.of (fun _ _ : Fin 1 ↦ c)) = Matrix.of (fun _ _ : Fin 1 ↦ f c) := by
  have hdiag : Matrix.of (fun _ _ : Fin 1 ↦ c) = c • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j; fin_cases i; fin_cases j; simp
  have hspec : ∀ t ∈ spectrum ℝ (c • (1 : Matrix (Fin 1) (Fin 1) ℝ)), f t = f c := by
    intro t ht
    rw [← Algebra.algebraMap_eq_smul_one, spectrum.mem_iff, Algebra.algebraMap_eq_smul_one,
      Algebra.algebraMap_eq_smul_one, ← sub_smul] at ht
    have hne : t - c = 0 := by
      by_contra htc
      apply ht
      exact ⟨⟨(t - c) • 1, (t - c)⁻¹ • 1,
        by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.one_mul,
          mul_inv_cancel₀ htc, one_smul],
        by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.one_mul,
          inv_mul_cancel₀ htc, one_smul]⟩, rfl⟩
    rw [sub_eq_zero.mp hne]
  have hsymm : IsSelfAdjoint (c • (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
    rw [isSelfAdjoint_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul,
      star_trivial, Matrix.conjTranspose_one]
  rw [hdiag, cfc_congr hspec, cfc_const (f c) _ hsymm, Algebra.algebraMap_eq_smul_one]
  ext i j; fin_cases i; fin_cases j; simp

/-- `1 × 1` counterexample showing that setting `α = (1 + S₂₁ * S₁₁ ^ 2 * S₂₁) ^ (-1 / 2)`
and `β = √(1 - α ^ 2)` fails to annihilate `V * (β * S₁₁ - α * S₂₁)`: for `S₁₁ = 2` and
`S₂₁ = 1`, `β * S₁₁ - α * S₂₁ = 3 / √5 ≠ 0`. -/
theorem blockHouseholder_eq20_exponent_counterexample :
    let S₁₁ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 2
    let S₂₁ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
    let U : Matrix (Fin 1) (Fin 1) ℝ := 1
    let V : Matrix (Fin 1) (Fin 1) ℝ := 1
    let α := cfc (fun t : ℝ ↦ (Real.sqrt t)⁻¹) (1 + S₂₁ * S₁₁ ^ 2 * S₂₁)
    let β := cfc Real.sqrt (1 - α ^ 2)
    S₁₁.PosDef ∧ S₂₁.PosDef ∧ Uᵀ * U = 1 ∧ Vᵀ * V = 1 ∧
      α = Matrix.of (fun _ _ : Fin 1 ↦ (Real.sqrt 5)⁻¹) ∧
      β = Matrix.of (fun _ _ : Fin 1 ↦ 2 * (Real.sqrt 5)⁻¹) ∧
      β * S₁₁ - α * S₂₁ = Matrix.of (fun _ _ : Fin 1 ↦ 3 * (Real.sqrt 5)⁻¹) ∧
      β * S₁₁ - α * S₂₁ ≠ 0 ∧
      (blockHouseholder U V α β *
        Matrix.fromBlocks (U * S₁₁) (0 : Matrix (Fin 1) (Fin 1) ℝ) (V * S₂₁) 0).toBlocks₂₁ ≠
          0 := by
  intro S₁₁ S₂₁ U V α β
  have hS₁₁_pd : S₁₁.PosDef := by
    rw [show S₁₁ = Matrix.diagonal (fun _ : Fin 1 ↦ (2 : ℝ)) by
      ext i j; fin_cases i; fin_cases j; rfl]
    exact Matrix.posDef_diagonal_iff.mpr fun _ ↦ by norm_num
  have hS₂₁_pd : S₂₁.PosDef := by
    rw [show S₂₁ = (1 : Matrix (Fin 1) (Fin 1) ℝ) by
      ext i j; fin_cases i; fin_cases j; simp [S₂₁]]
    exact Matrix.PosDef.one
  have hfive : 1 + S₂₁ * S₁₁ ^ 2 * S₂₁ = Matrix.of (fun _ _ : Fin 1 ↦ (5 : ℝ)) := by
    ext i j; fin_cases i; fin_cases j
    simp only [S₁₁, S₂₁, sq, Matrix.add_apply, Matrix.one_apply, ↓reduceIte,
      Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_one]
    norm_num
  have hα_eq : α = Matrix.of (fun _ _ : Fin 1 ↦ (Real.sqrt 5)⁻¹) := by
    dsimp [α]; rw [hfive, cfc_fin_one_scalar]
  have hfourfifths : 1 - α ^ 2 = Matrix.of (fun _ _ : Fin 1 ↦ (4 / 5 : ℝ)) := by
    rw [hα_eq]
    ext i j; fin_cases i; fin_cases j
    simp only [sq, Matrix.sub_apply, Matrix.one_apply, ↓reduceIte, Matrix.mul_apply,
      Matrix.of_apply, Fin.sum_univ_one]
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hβ_eq : β = Matrix.of (fun _ _ : Fin 1 ↦ 2 * (Real.sqrt 5)⁻¹) := by
    dsimp [β]; rw [hfourfifths, cfc_fin_one_scalar]
    ext i j; fin_cases i; fin_cases j
    simp only [Matrix.of_apply]
    rw [Real.sqrt_div (by norm_num) 5,
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
      div_eq_mul_inv]
  have hres : β * S₁₁ - α * S₂₁ = Matrix.of (fun _ _ : Fin 1 ↦ 3 * (Real.sqrt 5)⁻¹) := by
    rw [hα_eq, hβ_eq]
    ext i j; fin_cases i; fin_cases j
    simp only [S₁₁, S₂₁, Matrix.sub_apply, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_one]
    ring
  have hne0 : β * S₁₁ - α * S₂₁ ≠ 0 := by
    intro h
    have h00 := congrFun (congrFun h 0) 0
    rw [hres, Matrix.of_apply, Matrix.zero_apply] at h00
    have hpos : (0 : ℝ) < 3 * (Real.sqrt 5)⁻¹ := by positivity
    linarith
  have hblk_ne0 :
      (blockHouseholder U V α β *
        Matrix.fromBlocks (U * S₁₁) (0 : Matrix (Fin 1) (Fin 1) ℝ) (V * S₂₁) 0).toBlocks₂₁ ≠
          0 := by
    rw [blockHouseholder_mul_fromBlocks_toBlocks₂₁ S₁₁ S₂₁
      (0 : Matrix (Fin 1) (Fin 1) ℝ) 0 (by simp [U]) (by simp [V])]
    simpa [V] using hne0
  exact ⟨hS₁₁_pd, hS₂₁_pd, by simp [U], by simp [V], hα_eq, hβ_eq, hres, hne0, hblk_ne0⟩

private lemma posDef_two_by_two_diag_off (d o : ℝ) (ho : |o| < d) :
    (Matrix.of fun i j : Fin 2 ↦ if i = j then d else o).PosDef := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then d else o
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp, fun x hx ↦ ?_⟩
  have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
    by_contra hboth
    push Not at hboth
    exact hx (funext fun i ↦ by fin_cases i <;> simp [hboth.1, hboth.2])
  have hquad : star x ⬝ᵥ (M *ᵥ x) = d * x 0 ^ 2 + 2 * o * x 0 * x 1 + d * x 1 ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, star_trivial, Fin.sum_univ_two, M, Matrix.of_apply]
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [↓reduceIte, h01, h10]
    ring
  rw [hquad]
  have hsq : 0 < x 0 ^ 2 + x 1 ^ 2 := by rcases hne with h0 | h1 <;> positivity
  have hpos1 : 0 < (d - |o|) * (x 0 ^ 2 + x 1 ^ 2) := mul_pos (sub_pos.mpr ho) hsq
  by_cases ho0 : 0 ≤ o
  · have h2 : 0 ≤ |o| * (x 0 + x 1) ^ 2 := by positivity
    rw [abs_of_nonneg ho0] at hpos1 h2
    linarith
  · have h2 : 0 ≤ |o| * (x 0 - x 1) ^ 2 := by positivity
    rw [abs_of_neg (lt_of_not_ge ho0)] at hpos1 h2
    linarith

/-- `2 × 2` counterexample showing that when `S₁₁` and `S₂₁` are symmetric positive definite
matrices that do not commute, there may exist no symmetric commuting `α, β` satisfying
`α ^ 2 + β ^ 2 = 1` and `β * S₁₁ - α * S₂₁ = 0`. -/
theorem blockHouseholder_eq20_noncomm_counterexample :
    let S₁₁ : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then (2 : ℝ) else 1
    let S₂₁ : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i = j then (2 : ℝ) else 1
    S₁₁.PosDef ∧ S₂₁.PosDef ∧ ¬ Commute S₁₁ S₂₁ ∧
      ¬ ∃ α β : Matrix (Fin 2) (Fin 2) ℝ,
        α.IsSymm ∧ β.IsSymm ∧ Commute α β ∧ α ^ 2 + β ^ 2 = 1 ∧ β * S₁₁ - α * S₂₁ = 0 := by
  intro S₁₁ S₂₁
  have hS₁₁_pd : S₁₁.PosDef :=
    Matrix.posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have hS₂₁_pd : S₂₁.PosDef := posDef_two_by_two_diag_off 2 1 (by norm_num)
  have hnoncomm : ¬ Commute S₁₁ S₂₁ := by
    intro hc
    have h01 := congrFun (congrFun hc.eq 0) 1
    simp [S₁₁, S₂₁, Matrix.mul_apply, Fin.sum_univ_two] at h01
  refine ⟨hS₁₁_pd, hS₂₁_pd, hnoncomm, ?_⟩
  rintro ⟨α, β, hα, hβ, hcomm, hsq, hann⟩
  have hα10 : α 1 0 = α 0 1 := hα.apply 0 1
  have hβ10 : β 1 0 = β 0 1 := hβ.apply 0 1
  have hann_eq : β * S₁₁ = α * S₂₁ := sub_eq_zero.mp hann
  have e00 : 2 * β 0 0 = 2 * α 0 0 + α 0 1 := by
    have h := congrFun (congrFun hann_eq 0) 0
    simp [S₁₁, S₂₁, Matrix.mul_apply, Fin.sum_univ_two] at h; linarith
  have e01 : β 0 1 = α 0 0 + 2 * α 0 1 := by
    have h := congrFun (congrFun hann_eq 0) 1
    simp [S₁₁, S₂₁, Matrix.mul_apply, Fin.sum_univ_two] at h; linarith
  have e10 : 2 * β 0 1 = 2 * α 0 1 + α 1 1 := by
    have h := congrFun (congrFun hann_eq 1) 0
    simp [S₁₁, S₂₁, Matrix.mul_apply, Fin.sum_univ_two, hβ10] at h; linarith
  have e11 : β 1 1 = α 0 1 + 2 * α 1 1 := by
    have h := congrFun (congrFun hann_eq 1) 1
    simp [S₁₁, S₂₁, Matrix.mul_apply, Fin.sum_univ_two, hα10] at h; linarith
  have hc01 : (α * β) 0 1 = (β * α) 0 1 := congrFun (congrFun hcomm.eq 0) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two] at hc01
  have hsq00 : (α ^ 2 + β ^ 2) 0 0 = 1 := by
    simpa only [Matrix.one_apply_eq] using congrFun (congrFun hsq 0) 0
  have hsq01 : (α ^ 2 + β ^ 2) 0 1 = 0 := by
    simpa using congrFun (congrFun hsq 0) 1
  simp only [sq, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two, hα10, hβ10] at hsq00 hsq01
  have ha2 : α 1 1 = 2 * α 0 0 + 2 * α 0 1 := by linarith
  have hb0 : β 0 0 = α 0 0 + α 0 1 / 2 := by linarith
  have hb1 : β 0 1 = α 0 0 + 2 * α 0 1 := e01
  have hb2 : β 1 1 = 4 * α 0 0 + 5 * α 0 1 := by linarith
  have hpoly1 : 2 * α 0 0 ^ 2 + 2 * α 0 0 * α 0 1 - α 0 1 ^ 2 = 0 := by
    rw [ha2, hb0, hb1, hb2] at hc01
    linarith
  have hpoly2 : 10 * α 0 0 ^ 2 + 37 * α 0 0 * α 0 1 + 26 * α 0 1 ^ 2 = 0 := by
    rw [ha2, hb0, hb1, hb2] at hsq01
    linarith
  have hfac : α 0 1 * (27 * α 0 0 + 31 * α 0 1) = 0 := by linarith
  have ha01_zero : α 0 1 = 0 := by
    rcases mul_eq_zero.mp hfac with h | h
    · exact h
    · have h27 :
          2 * (27 * α 0 0) ^ 2 + 2 * (27 * α 0 0) * (27 * α 0 1) - (27 * α 0 1) ^ 2 = 0 := by
        linarith [show (27 : ℝ) ^ 2 * (2 * α 0 0 ^ 2 + 2 * α 0 0 * α 0 1 - α 0 1 ^ 2) = 0 by
          rw [hpoly1, mul_zero]]
      have h481 : (-481 : ℝ) * α 0 1 ^ 2 = 0 := by
        have hsub : 27 * α 0 0 = -31 * α 0 1 := by linarith
        rw [hsub] at h27
        linarith
      exact sq_eq_zero_iff.mp (by linarith)
  have ha00_zero : α 0 0 = 0 := by
    rw [ha01_zero] at hpoly1
    exact sq_eq_zero_iff.mp (by linarith)
  rw [ha00_zero, ha01_zero] at hb0 hb1
  nlinarith [hsq00, ha00_zero, ha01_zero, hb0, hb1]

private lemma commute_inv_of_posDef_of_commute {m : ℕ} {S₁₁ S₂₁ : Matrix (Fin m) (Fin m) ℝ}
    (hS₁₁ : S₁₁.PosDef) (hcomm : Commute S₁₁ S₂₁) :
    S₁₁⁻¹ * S₁₁ = 1 ∧ S₁₁ * S₁₁⁻¹ = 1 ∧ Commute S₁₁⁻¹ S₂₁ := by
  have hdet : IsUnit S₁₁.det := (Matrix.isUnit_iff_isUnit_det S₁₁).mp hS₁₁.isUnit
  have hinv_mul : S₁₁⁻¹ * S₁₁ = 1 := Matrix.nonsing_inv_mul S₁₁ hdet
  have hmul_inv : S₁₁ * S₁₁⁻¹ = 1 := Matrix.mul_nonsing_inv S₁₁ hdet
  refine ⟨hinv_mul, hmul_inv, ?_⟩
  calc S₁₁⁻¹ * S₂₁ = S₁₁⁻¹ * (S₂₁ * (S₁₁ * S₁₁⁻¹)) := by rw [hmul_inv, Matrix.mul_one]
    _ = S₁₁⁻¹ * ((S₂₁ * S₁₁) * S₁₁⁻¹) := by rw [Matrix.mul_assoc]
    _ = S₁₁⁻¹ * ((S₁₁ * S₂₁) * S₁₁⁻¹) := by rw [hcomm.eq]
    _ = (S₁₁⁻¹ * S₁₁) * S₂₁ * S₁₁⁻¹ := by simp only [Matrix.mul_assoc]
    _ = S₂₁ * S₁₁⁻¹ := by rw [hinv_mul, Matrix.one_mul]

/-- Polar block annihilation under `Uᵀ * U = 1`, `Vᵀ * V = 1`, `S₁₁.PosDef`, `S₂₁.IsHermitian`,
and `Commute S₁₁ S₂₁`: setting `Q = S₁₁⁻¹ * S₂₁`,
`α = cfc (fun t ↦ (Real.sqrt (1 + t ^ 2))⁻¹) Q`, and `β = α * Q` produces symmetric commuting
parameters with `α ^ 2 + β ^ 2 = 1`, orthogonal `blockHouseholder U V α β`, and exact
`(2, 1)`-block annihilation. -/
theorem blockHouseholder_polar_annihilate_of_commute {n₁ n₂ m p : ℕ}
    {U : Matrix (Fin n₁) (Fin m) ℝ} {V : Matrix (Fin n₂) (Fin m) ℝ}
    {S₁₁ S₂₁ : Matrix (Fin m) (Fin m) ℝ}
    (A₁₂ : Matrix (Fin n₁) (Fin p) ℝ) (A₂₂ : Matrix (Fin n₂) (Fin p) ℝ)
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    (hS₁₁ : S₁₁.PosDef) (hS₂₁ : S₂₁.IsHermitian) (hcomm : Commute S₁₁ S₂₁) :
    let Q := S₁₁⁻¹ * S₂₁
    let α := cfc (fun t : ℝ ↦ (Real.sqrt (1 + t ^ 2))⁻¹) Q
    let β := α * Q
    Q.IsSymm ∧ α.IsSymm ∧ β.IsSymm ∧ Commute α β ∧ α ^ 2 + β ^ 2 = 1 ∧
      β = cfc (fun t : ℝ ↦ t / Real.sqrt (1 + t ^ 2)) Q ∧
      blockHouseholder U V α β ∈ Matrix.orthogonalGroup (Fin n₁ ⊕ Fin n₂) ℝ ∧
      (blockHouseholder U V α β * Matrix.fromBlocks (U * S₁₁) A₁₂ (V * S₂₁) A₂₂).toBlocks₂₁ =
        0 := by
  intro Q α β
  obtain ⟨hinv_mul, _, hcomm_inv⟩ := commute_inv_of_posDef_of_commute hS₁₁ hcomm
  have hQ_symm : Q.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_nonsing_inv,
      hS₁₁.isHermitian.isSymm.eq, hS₂₁.isSymm.eq, ← hcomm_inv.eq]
  have hQ_herm : Q.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hQ_symm
  have hQ_mul_S₁₁ : Q * S₁₁ = S₂₁ := by
    calc Q * S₁₁ = (S₂₁ * S₁₁⁻¹) * S₁₁ := by rw [← hcomm_inv.eq]
      _ = S₂₁ * (S₁₁⁻¹ * S₁₁) := Matrix.mul_assoc _ _ _
      _ = S₂₁ := by rw [hinv_mul, Matrix.mul_one]
  let f : ℝ → ℝ := fun t ↦ (Real.sqrt (1 + t ^ 2))⁻¹
  let g : ℝ → ℝ := fun t ↦ t / Real.sqrt (1 + t ^ 2)
  have hcont : ∀ h : ℝ → ℝ, ContinuousOn h (spectrum ℝ Q) := fun h ↦
    Q.finite_real_spectrum.continuousOn h
  have hβ_cfc : β = cfc g Q := by
    dsimp [β, α]; rw [hQ_herm.cfc_mul f]
    refine cfc_congr fun t _ ↦ ?_
    dsimp [f, g]; rw [div_eq_inv_mul, mul_comm]
  have hα_symm : α.IsSymm :=
    (Matrix.isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate f Q)).isSymm
  have hβ_symm : β.IsSymm := by
    rw [hβ_cfc]; exact (Matrix.isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate g Q)).isSymm
  have hcomm_αβ : Commute α β := by
    rw [Commute, SemiconjBy, hβ_cfc]; dsimp [α]
    rw [← cfc_mul f g Q (hcont f) (hcont g), ← cfc_mul g f Q (hcont g) (hcont f)]
    exact cfc_congr fun t _ ↦ mul_comm (f t) (g t)
  have hsq_αβ : α ^ 2 + β ^ 2 = 1 := by
    rw [sq, sq, hβ_cfc]; dsimp [α]
    rw [← cfc_mul f f Q (hcont f) (hcont f), ← cfc_mul g g Q (hcont g) (hcont g),
      ← cfc_add Q _ _ (hcont _) (hcont _)]
    have hsum : ∀ t ∈ spectrum ℝ Q, f t * f t + g t * g t = 1 := fun t _ ↦ by
      have hpos : 0 < 1 + t ^ 2 := by positivity
      have hsq_sqrt : Real.sqrt (1 + t ^ 2) * Real.sqrt (1 + t ^ 2) = 1 + t ^ 2 :=
        Real.mul_self_sqrt hpos.le
      dsimp [f, g]; field_simp [Real.sqrt_ne_zero'.mpr hpos]; linarith [hsq_sqrt]
    rw [cfc_congr hsum, cfc_const 1 Q hQ_herm.isSelfAdjoint, Algebra.algebraMap_eq_smul_one,
      one_smul]
  have horth : blockHouseholder U V α β ∈ Matrix.orthogonalGroup (Fin n₁ ⊕ Fin n₂) ℝ :=
    blockHouseholder_mem_orthogonalGroup hU hV hα_symm hβ_symm hcomm_αβ hsq_αβ
  have hann :
      (blockHouseholder U V α β * Matrix.fromBlocks (U * S₁₁) A₁₂ (V * S₂₁) A₂₂).toBlocks₂₁ =
        0 := by
    rw [blockHouseholder_mul_fromBlocks_toBlocks₂₁ S₁₁ S₂₁ A₁₂ A₂₂ hU hV]
    have hzero : β * S₁₁ - α * S₂₁ = 0 := by
      dsimp [β]; rw [Matrix.mul_assoc, hQ_mul_S₁₁, sub_self]
    rw [hzero, Matrix.mul_zero]
  exact ⟨hQ_symm, hα_symm, hβ_symm, hcomm_αβ, hsq_αβ, hβ_cfc, horth, hann⟩

/-- When `S₂₁` is positive semidefinite and commutes with `S₁₁.PosDef`, `Q = S₁₁⁻¹ * S₂₁` is
positive semidefinite and `β = α * Q` agrees with `cfc (fun t ↦ √(1 - ((√(1 + t²))⁻¹)²)) Q`. -/
theorem blockHouseholder_polar_beta_eq_cfc_sqrt_of_posSemidef {m : ℕ}
    {S₁₁ S₂₁ : Matrix (Fin m) (Fin m) ℝ}
    (hS₁₁ : S₁₁.PosDef) (hS₂₁ : S₂₁.PosSemidef) (hcomm : Commute S₁₁ S₂₁) :
    let Q := S₁₁⁻¹ * S₂₁
    let α := cfc (fun t : ℝ ↦ (Real.sqrt (1 + t ^ 2))⁻¹) Q
    let β := α * Q
    Q.PosSemidef ∧
      β = cfc (fun t : ℝ ↦ Real.sqrt (1 - ((Real.sqrt (1 + t ^ 2))⁻¹) ^ 2)) Q := by
  intro Q α β
  obtain ⟨_, _, hcomm_inv⟩ := commute_inv_of_posDef_of_commute hS₁₁ hcomm
  have hinv_pd : (S₁₁⁻¹).PosDef := hS₁₁.inv
  let R := cfc Real.sqrt (S₁₁⁻¹)
  have hR_sq : R * R = S₁₁⁻¹ := cfc_sqrt_sq_of_posSemidef hinv_pd.posSemidef
  have hR_herm : R.IsHermitian := (cfc_predicate Real.sqrt (S₁₁⁻¹)).isHermitian
  have hR_comm : R * S₂₁ = S₂₁ * R :=
    hinv_pd.isHermitian.cfc_mul_eq_mul_cfc hinv_pd.isHermitian hcomm_inv.eq Real.sqrt
  have hQ_eq : Q = Rᴴ * S₂₁ * R := by
    rw [hR_herm.eq]
    calc S₁₁⁻¹ * S₂₁ = (R * R) * S₂₁ := by rw [hR_sq]
      _ = R * (R * S₂₁) := Matrix.mul_assoc R R S₂₁
      _ = R * (S₂₁ * R) := by rw [hR_comm]
      _ = R * S₂₁ * R := (Matrix.mul_assoc R S₂₁ R).symm
  have hQ_psd : Q.PosSemidef := by
    rw [hQ_eq]
    exact hS₂₁.conjTranspose_mul_mul_same R
  have hQ_herm : Q.IsHermitian := hQ_psd.isHermitian
  have hβ_cfc : β = cfc (fun t : ℝ ↦ t / Real.sqrt (1 + t ^ 2)) Q := by
    dsimp [β, α]
    rw [hQ_herm.cfc_mul]
    refine cfc_congr fun t _ ↦ ?_
    rw [div_eq_inv_mul, mul_comm]
  refine ⟨hQ_psd, ?_⟩
  rw [hβ_cfc]
  refine cfc_congr fun t ht ↦ ?_
  obtain ⟨i, rfl⟩ := hQ_herm.spectrum_real_eq_range_eigenvalues ▸ ht
  have ht_nonneg : 0 ≤ hQ_herm.eigenvalues i := hQ_psd.eigenvalues_nonneg i
  have hpos : 0 < 1 + hQ_herm.eigenvalues i ^ 2 := by positivity
  have h1sub :
      1 - ((Real.sqrt (1 + hQ_herm.eigenvalues i ^ 2))⁻¹) ^ 2 =
        (hQ_herm.eigenvalues i / Real.sqrt (1 + hQ_herm.eigenvalues i ^ 2)) ^ 2 := by
    rw [inv_pow, Real.sq_sqrt hpos.le, div_pow, Real.sq_sqrt hpos.le]
    field_simp [hpos.ne']
    ring
  rw [h1sub, Real.sqrt_sq (div_nonneg ht_nonneg (Real.sqrt_nonneg _))]

/-- Non-diagonal `2 × 2` positive witness illustrating joint satisfiability of the commuting
polar annihilation theorem. -/
theorem blockHouseholder_polar_annihilate_comm_witness :
    let S₁₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 3 else 1
    let S₂₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 2 else 1
    let U : Matrix (Fin 2) (Fin 2) ℝ := 1
    let V : Matrix (Fin 2) (Fin 2) ℝ := 1
    let Q := S₁₁⁻¹ * S₂₁
    let α := cfc (fun t : ℝ ↦ (Real.sqrt (1 + t ^ 2))⁻¹) Q
    let β := α * Q
    S₁₁.PosDef ∧ S₂₁.PosDef ∧ Commute S₁₁ S₂₁ ∧ S₁₁ 0 1 ≠ 0 ∧ S₂₁ 0 1 ≠ 0 ∧
      blockHouseholder U V α β ∈ Matrix.orthogonalGroup (Fin 2 ⊕ Fin 2) ℝ ∧
      (blockHouseholder U V α β *
        Matrix.fromBlocks (U * S₁₁) (0 : Matrix (Fin 2) (Fin 2) ℝ) (V * S₂₁) 0).toBlocks₂₁ =
          0 := by
  intro S₁₁ S₂₁ U V Q α β
  have hS₁₁_pd : S₁₁.PosDef := posDef_two_by_two_diag_off 3 1 (by norm_num)
  have hS₂₁_pd : S₂₁.PosDef := posDef_two_by_two_diag_off 2 1 (by norm_num)
  have hcomm : Commute S₁₁ S₂₁ := by
    rw [Commute, SemiconjBy]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [S₁₁, S₂₁, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hann := blockHouseholder_polar_annihilate_of_commute (U := U) (V := V)
    (0 : Matrix (Fin 2) (Fin 2) ℝ) (0 : Matrix (Fin 2) (Fin 2) ℝ)
    (by simp [U]) (by simp [V]) hS₁₁_pd hS₂₁_pd.isHermitian hcomm
  exact ⟨hS₁₁_pd, hS₂₁_pd, hcomm, by simp [S₁₁], by simp [S₂₁], hann.2.2.2.2.2.2.1,
    hann.2.2.2.2.2.2.2⟩

end PolarAnnihilation

end Papers.arxiv_0804_4305
