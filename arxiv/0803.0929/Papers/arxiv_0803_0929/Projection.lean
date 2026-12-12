module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel A. Spielman, Nikhil Srivastava,
   "Graph Sparsification by Effective Resistances", arXiv:0803.0929 (v4),
   https://arxiv.org/abs/0803.0929. Original paper copyright (c) 2008 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_0803_0929.Basic
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Spectrum

/-!
# The Projection Matrix `Π` (Lemma 3) and the Reduction Lemma (Lemma 4)

Section 3 of Spielman–Srivastava (`arXiv:0803.0929v4`, `main.tex:329–420`).

The `m × m` matrix `Π = W^{1/2} B L⁺ Bᵀ W^{1/2}` (`main.tex:330`) is an orthogonal projection
onto `im(W^{1/2} B)` whose diagonal entries are `Π(e, e) = w_e R_e`.

## Main declarations

- `projMatrix` (`Π`), `projMatrix_apply_self` (`Π(e, e) = w_e R_e`).
- **Lemma 3** (`main.tex:333–339`): `projMatrix_mul_self` and `transpose_projMatrix` (i),
  `range_projMatrix` and `range_wIncidence` (ii),
  `lemma3_eigenvalues` (iii), `projMatrix_apply_self_eq_sum_sq` (iv); bundled as `lemma3`.
- `trace_projMatrix` (`Tr Π = ∑_e w_e R_e = n - 1`, `main.tex:440`).
- **Lemma 4** (`main.tex:396–420`): `lemma4`.
-/

public section

noncomputable section

open Matrix ElectricalNetwork ElectricalNetwork.ResistorNetwork Finset
open scoped Matrix.Norms.L2Operator

namespace Papers.arxiv_0803_0929

variable {V : Type*} [Fintype V] [DecidableEq V] {N : ResistorNetwork V}

/-! ### 1. The weighted incidence matrix `Y = W^{1/2} B` -/

/-- The weighted incidence matrix `W^{1/2} B`. -/
def wIncidence (N : ResistorNetwork V) : Matrix (Edge N) V ℝ :=
  sqrtWeightDiag N * incidence N

theorem transpose_wIncidence : (wIncidence N)ᵀ = (incidence N)ᵀ * sqrtWeightDiag N := by
  rw [wIncidence, transpose_mul, transpose_sqrtWeightDiag]

theorem wIncidence_mulVec_apply (x : V → ℝ) (e : Edge N) :
    (wIncidence N *ᵥ x) e = Real.sqrt e.weight * (x e.head - x e.tail) := by
  rw [wIncidence, ← mulVec_mulVec, sqrtWeightDiag_def, mulVec_diagonal, incidence_mulVec_apply]

theorem transpose_wIncidence_mul_wIncidence :
    (wIncidence N)ᵀ * wIncidence N = N.laplacianMatrix := by
  rw [transpose_wIncidence, wIncidence, Matrix.mul_assoc, ← Matrix.mul_assoc (sqrtWeightDiag N),
    sqrtWeightDiag_mul_self, ← Matrix.mul_assoc,
    transpose_incidence_mul_weightDiag_mul_incidence]

theorem wIncidence_mul_lapPinv_mul_laplacian :
    wIncidence N * (lapPinv N * N.laplacianMatrix) = wIncidence N := by
  rw [wIncidence, Matrix.mul_assoc, incidence_mul_lapPinv_mul_laplacian]

/-! ### 2. The projection matrix `Π` -/

/-- The matrix `Π = W^{1/2} B L⁺ Bᵀ W^{1/2}` of `main.tex:330`. -/
def projMatrix (N : ResistorNetwork V) : Matrix (Edge N) (Edge N) ℝ :=
  sqrtWeightDiag N * incidence N * lapPinv N * (incidence N)ᵀ * sqrtWeightDiag N

theorem projMatrix_eq : projMatrix N = wIncidence N * lapPinv N * (wIncidence N)ᵀ := by
  rw [projMatrix, transpose_wIncidence, wIncidence]
  simp only [Matrix.mul_assoc]

/-- Lemma 3 (i), idempotence: `Π² = Π` (`main.tex:341–348`). -/
theorem projMatrix_mul_self : projMatrix N * projMatrix N = projMatrix N := by
  rw [projMatrix_eq]
  calc wIncidence N * lapPinv N * (wIncidence N)ᵀ * (wIncidence N * lapPinv N * (wIncidence N)ᵀ)
      = wIncidence N * (lapPinv N * ((wIncidence N)ᵀ * wIncidence N) * lapPinv N) *
          (wIncidence N)ᵀ := by simp only [Matrix.mul_assoc]
    _ = wIncidence N * lapPinv N * (wIncidence N)ᵀ := by
          rw [transpose_wIncidence_mul_wIncidence, lapPinv_mul_laplacian_mul_lapPinv]

/-- Lemma 3 (i), symmetry: `Πᵀ = Π`, so `Π` is an orthogonal projection matrix. -/
theorem transpose_projMatrix : (projMatrix N)ᵀ = projMatrix N := by
  rw [projMatrix_eq, transpose_mul, transpose_mul, transpose_transpose, transpose_lapPinv,
    Matrix.mul_assoc]

theorem isHermitian_projMatrix : (projMatrix N).IsHermitian := by
  rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_projMatrix]

/-- `Π W^{1/2} B = W^{1/2} B`: `Π` is the identity on `im(W^{1/2} B)` (`main.tex:354–358`). -/
theorem projMatrix_mul_wIncidence : projMatrix N * wIncidence N = wIncidence N := by
  rw [projMatrix_eq, Matrix.mul_assoc, transpose_wIncidence_mul_wIncidence, Matrix.mul_assoc,
    wIncidence_mul_lapPinv_mul_laplacian]

/-- Lemma 3 (ii): `im(Π) = im(W^{1/2} B)` (`main.tex:350–359`). -/
theorem range_projMatrix :
    LinearMap.range (projMatrix N).mulVecLin = LinearMap.range (wIncidence N).mulVecLin := by
  apply le_antisymm
  · rintro _ ⟨z, rfl⟩
    refine ⟨lapPinv N *ᵥ ((wIncidence N)ᵀ *ᵥ z), ?_⟩
    simp only [mulVecLin_apply, mulVec_mulVec, projMatrix_eq, Matrix.mul_assoc]
  · rintro _ ⟨x, rfl⟩
    refine ⟨wIncidence N *ᵥ x, ?_⟩
    simp only [mulVecLin_apply, mulVec_mulVec, projMatrix_mul_wIncidence]

/-- Lemma 3 (ii), second equality: `im(W^{1/2} B) = W^{1/2} 𝔹` where `𝔹 = im(B)` is the cut
space. -/
theorem range_wIncidence :
    LinearMap.range (wIncidence N).mulVecLin =
      (LinearMap.range (incidence N).mulVecLin).map (sqrtWeightDiag N).mulVecLin := by
  rw [wIncidence, mulVecLin_mul, LinearMap.range_comp]

/-- `(A P Aᵀ)(i, j) = a_i ⬝ P a_j`. -/
theorem mul_mul_transpose_apply {ι E : Type*} [Fintype ι] (A : Matrix E ι ℝ)
    (P : Matrix ι ι ℝ) (i j : E) : (A * P * Aᵀ) i j = A i ⬝ᵥ P *ᵥ A j := by
  simp only [Matrix.mul_apply, transpose_apply, dotProduct, mulVec, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
  ring

/-- `Π(e, e) = w_e R_e` (`main.tex:331–332`). -/
theorem projMatrix_apply_self (e : Edge N) : projMatrix N e e = e.weight * e.resistance := by
  have h : projMatrix N = sqrtWeightDiag N *
      (incidence N * lapPinv N * (incidence N)ᵀ) * sqrtWeightDiag N := by
    rw [projMatrix]; simp only [Matrix.mul_assoc]
  rw [h, sqrtWeightDiag_def, mul_diagonal, diagonal_mul, mul_mul_transpose_apply,
    Edge.resistance_def]
  have := Real.mul_self_sqrt e.weight_pos.le
  calc Real.sqrt e.weight * (incidence N e ⬝ᵥ lapPinv N *ᵥ incidence N e) * Real.sqrt e.weight
      = (Real.sqrt e.weight * Real.sqrt e.weight) *
          (incidence N e ⬝ᵥ lapPinv N *ᵥ incidence N e) := by ring
    _ = _ := by rw [this]

/-- Lemma 3 (iv): `Π(e, e) = ‖Π(·, e)‖²` (`main.tex:367–368`). -/
theorem projMatrix_apply_self_eq_sum_sq (e : Edge N) :
    projMatrix N e e = ∑ f, projMatrix N f e ^ 2 := by
  conv_lhs => rw [← projMatrix_mul_self, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  rw [sq, ← transpose_apply (projMatrix N) e f, transpose_projMatrix]

/-- `Tr Π = ∑_e w_e R_e = n - 1` for connected `G` (`main.tex:440`). -/
theorem trace_projMatrix (hconn : N.Connected) :
    (projMatrix N).trace = (Fintype.card V : ℝ) - 1 := by
  rw [trace, ← sum_weight_mul_resistance hconn]
  exact Finset.sum_congr rfl fun e _ ↦ projMatrix_apply_self e

/-- Lemma 3 (iii) (`main.tex:361–365`): for connected `G`, every eigenvalue of `Π` is `0` or `1`,
the eigenvalue `1` has multiplicity `n - 1`, and the eigenvalue `0` has multiplicity
`m - n + 1` (with `n - 1 ≤ m`, so the natural-number subtraction is exact). -/
theorem lemma3_eigenvalues (hconn : N.Connected) :
    (∀ e, isHermitian_projMatrix.eigenvalues e = 0 ∨
        (isHermitian_projMatrix (N := N)).eigenvalues e = 1) ∧
      Fintype.card {e // (isHermitian_projMatrix (N := N)).eigenvalues e = 1} =
        Fintype.card V - 1 ∧
      Fintype.card V - 1 ≤ Fintype.card (Edge N) ∧
      Fintype.card {e // (isHermitian_projMatrix (N := N)).eigenvalues e = 0} =
        Fintype.card (Edge N) - (Fintype.card V - 1) := by
  set hP := (isHermitian_projMatrix (N := N))
  have h01 : ∀ e, hP.eigenvalues e = 0 ∨ hP.eigenvalues e = 1 := by
    intro e
    set v := hP.eigenvectorBasis e
    have hv := hP.mulVec_eigenvectorBasis e
    have hvne : (⇑v : Edge N → ℝ) ≠ 0 := by
      intro h0
      have : v = 0 := by
        ext f
        exact congrFun h0 f
      exact (hP.eigenvectorBasis.orthonormal.ne_zero e) this
    have hsq : (hP.eigenvalues e * hP.eigenvalues e) • (⇑v : Edge N → ℝ) =
        hP.eigenvalues e • (⇑v : Edge N → ℝ) := by
      have := congrArg (projMatrix N *ᵥ ·) hv
      simp only [mulVec_mulVec, projMatrix_mul_self, mulVec_smul] at this
      rw [hv, smul_smul] at this
      exact this.symm
    have : hP.eigenvalues e * hP.eigenvalues e = hP.eigenvalues e :=
      smul_left_injective ℝ hvne hsq
    rcases mul_eq_zero.mp (show hP.eigenvalues e * (hP.eigenvalues e - 1) = 0 by
      rw [mul_sub, mul_one, this, sub_self]) with h | h
    · exact Or.inl h
    · exact Or.inr (sub_eq_zero.mp h)
  classical
  have htr : ∑ e, hP.eigenvalues e = (Fintype.card V : ℝ) - 1 := by
    rw [← trace_projMatrix hconn, hP.trace_eq_sum_eigenvalues]
    simp
  have hsum : ∑ e, hP.eigenvalues e =
      (Fintype.card {e // hP.eigenvalues e = 1} : ℝ) := by
    rw [Fintype.card_subtype, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rcases h01 e with h | h <;> simp [h]
  have hn : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr hconn.nonempty
  have hcard1 : Fintype.card {e // hP.eigenvalues e = 1} = Fintype.card V - 1 := by
    have : (Fintype.card {e // hP.eigenvalues e = 1} : ℝ) = ((Fintype.card V - 1 : ℕ) : ℝ) := by
      rw [← hsum, htr, Nat.cast_sub hn, Nat.cast_one]
    exact_mod_cast this
  have hpart : Fintype.card {e // hP.eigenvalues e = 0} +
      Fintype.card {e // hP.eigenvalues e = 1} = Fintype.card (Edge N) := by
    rw [Fintype.card_subtype, Fintype.card_subtype, ← Finset.card_union_of_disjoint]
    · congr 1
      ext e
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact h01 e
    · rw [Finset.disjoint_filter]
      intro e _ h0 h1
      rw [h0] at h1
      exact zero_ne_one h1
  refine ⟨h01, hcard1, ?_, ?_⟩ <;> omega

/-- **Lemma 3** (`main.tex:333–339`), bundled: for a connected weighted graph, (i) `Π` is a
symmetric idempotent (orthogonal projection) matrix; (ii) `im(Π) = im(W^{1/2} B)`; (iii) its
eigenvalues are `1` with multiplicity `n - 1` and `0` with multiplicity `m - n + 1`; (iv)
`Π(e, e) = ‖Π(·, e)‖²`. -/
theorem lemma3 (hconn : N.Connected) :
    (projMatrix N * projMatrix N = projMatrix N ∧ (projMatrix N)ᵀ = projMatrix N) ∧
      LinearMap.range (projMatrix N).mulVecLin = LinearMap.range (wIncidence N).mulVecLin ∧
      ((∀ e, isHermitian_projMatrix.eigenvalues e = 0 ∨
          (isHermitian_projMatrix (N := N)).eigenvalues e = 1) ∧
        Fintype.card {e // (isHermitian_projMatrix (N := N)).eigenvalues e = 1} =
          Fintype.card V - 1 ∧
        Fintype.card {e // (isHermitian_projMatrix (N := N)).eigenvalues e = 0} =
          Fintype.card (Edge N) - (Fintype.card V - 1)) ∧
      (∀ e, projMatrix N e e = ∑ f, projMatrix N f e ^ 2) := by
  obtain ⟨h1, h2, -, h4⟩ := lemma3_eigenvalues hconn
  exact ⟨⟨projMatrix_mul_self, transpose_projMatrix⟩, range_projMatrix, ⟨h1, h2, h4⟩,
    projMatrix_apply_self_eq_sum_sq⟩

/-! ### 3. Lemma 4: reduction from `xᵀ L x` to `yᵀ Π y` -/

/-- `|yᵀ A y| ≤ ‖A‖₂ · yᵀ y` for the spectral (`L2`-operator) norm. -/
theorem abs_dotProduct_mulVec_le {E : Type*} [Fintype E] [DecidableEq E] (A : Matrix E E ℝ)
    (y : E → ℝ) : |y ⬝ᵥ A *ᵥ y| ≤ ‖A‖ * (y ⬝ᵥ y) := by
  have h1 : y ⬝ᵥ A *ᵥ y =
      inner ℝ (WithLp.toLp 2 y) ((EuclideanSpace.equiv E ℝ).symm (A *ᵥ y)) := by
    rw [PiLp.inner_apply]
    simp [dotProduct, mul_comm]
  have h2 : y ⬝ᵥ y = ‖(WithLp.toLp 2 y : EuclideanSpace ℝ E)‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
    simp [dotProduct, sq]
  have h3 := l2_opNorm_mulVec A (WithLp.toLp 2 y : EuclideanSpace ℝ E)
  rw [WithLp.ofLp_toLp] at h3
  rw [h1, h2]
  calc |inner ℝ (WithLp.toLp 2 y) ((EuclideanSpace.equiv E ℝ).symm (A *ᵥ y))|
      ≤ ‖(WithLp.toLp 2 y : EuclideanSpace ℝ E)‖ *
          ‖(EuclideanSpace.equiv E ℝ).symm (A *ᵥ y)‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖(WithLp.toLp 2 y : EuclideanSpace ℝ E)‖ *
          (‖A‖ * ‖(WithLp.toLp 2 y : EuclideanSpace ℝ E)‖) := by gcongr
    _ = ‖A‖ * ‖(WithLp.toLp 2 y : EuclideanSpace ℝ E)‖ ^ 2 := by ring

/-- The Laplacian `L̃ = Bᵀ W^{1/2} S W^{1/2} B` of the graph `H` whose edge `e` carries weight
`S(e, e) w_e` (`main.tex:387–390`). -/
def reweightedLaplacian (N : ResistorNetwork V) (S : Edge N → ℝ) : Matrix V V ℝ :=
  (incidence N)ᵀ * sqrtWeightDiag N * diagonal S * sqrtWeightDiag N * incidence N

theorem reweightedLaplacian_eq (S : Edge N → ℝ) :
    reweightedLaplacian N S = (wIncidence N)ᵀ * diagonal S * wIncidence N := by
  rw [reweightedLaplacian, transpose_wIncidence, wIncidence]
  simp only [Matrix.mul_assoc]

/-- `xᵀ L̃ x = ∑_e S(e, e) w_e (x(head e) - x(tail e))²`. -/
theorem dotProduct_reweightedLaplacian (S : Edge N → ℝ) (x : V → ℝ) :
    x ⬝ᵥ reweightedLaplacian N S *ᵥ x =
      (wIncidence N *ᵥ x) ⬝ᵥ diagonal S *ᵥ (wIncidence N *ᵥ x) := by
  rw [reweightedLaplacian_eq, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
    vecMul_transpose]

theorem dotProduct_laplacian_eq_wIncidence (x : V → ℝ) :
    x ⬝ᵥ N.laplacianMatrix *ᵥ x = (wIncidence N *ᵥ x) ⬝ᵥ (wIncidence N *ᵥ x) := by
  rw [← transpose_wIncidence_mul_wIncidence, ← mulVec_mulVec, dotProduct_mulVec,
    vecMul_transpose]

/-- **Lemma 4** (`main.tex:396–402`). If `S` is a diagonal matrix with
`‖Π S Π - Π Π‖₂ ≤ ε`, then `(1 - ε) xᵀ L x ≤ xᵀ L̃ x ≤ (1 + ε) xᵀ L x` for every `x ∈ ℝⁿ`, where
`L = Bᵀ W B` and `L̃ = Bᵀ W^{1/2} S W^{1/2} B`. (The paper assumes `S ≥ 0`; the argument
of `main.tex:403–420` does not use it, so the hypothesis is omitted.) -/
theorem lemma4 (S : Edge N → ℝ) {ε : ℝ}
    (h : ‖projMatrix N * diagonal S * projMatrix N - projMatrix N * projMatrix N‖ ≤ ε)
    (x : V → ℝ) :
    (1 - ε) * (x ⬝ᵥ N.laplacianMatrix *ᵥ x) ≤ x ⬝ᵥ reweightedLaplacian N S *ᵥ x ∧
      x ⬝ᵥ reweightedLaplacian N S *ᵥ x ≤ (1 + ε) * (x ⬝ᵥ N.laplacianMatrix *ᵥ x) := by
  set y := wIncidence N *ᵥ x with hy
  have hPy : projMatrix N *ᵥ y = y := by
    rw [hy, mulVec_mulVec, projMatrix_mul_wIncidence]
  have hyP : y ᵥ* projMatrix N = y := by
    calc y ᵥ* projMatrix N = y ᵥ* (projMatrix N)ᵀ := by rw [transpose_projMatrix]
      _ = projMatrix N *ᵥ y := vecMul_transpose _ _
      _ = y := hPy
  have hdot : ∀ z, y ⬝ᵥ projMatrix N *ᵥ z = y ⬝ᵥ z := fun z ↦ by
    rw [dotProduct_mulVec, hyP]
  have hA : (projMatrix N * diagonal S * projMatrix N) *ᵥ y =
      projMatrix N *ᵥ (diagonal S *ᵥ y) := by
    rw [← mulVec_mulVec, hPy, ← mulVec_mulVec]
  have hB : (projMatrix N * projMatrix N) *ᵥ y = projMatrix N *ᵥ y := by
    rw [← mulVec_mulVec, hPy, hPy]
  have hQ : y ⬝ᵥ (projMatrix N * diagonal S * projMatrix N - projMatrix N * projMatrix N) *ᵥ y =
      x ⬝ᵥ reweightedLaplacian N S *ᵥ x - x ⬝ᵥ N.laplacianMatrix *ᵥ x := by
    rw [sub_mulVec, dotProduct_sub, hA, hB, hdot, hdot, dotProduct_reweightedLaplacian,
      dotProduct_laplacian_eq_wIncidence]
  have hyy : y ⬝ᵥ y = x ⬝ᵥ N.laplacianMatrix *ᵥ x := (dotProduct_laplacian_eq_wIncidence x).symm
  have hnn : 0 ≤ y ⬝ᵥ y := by
    rw [hyy, dotProduct_laplacian_eq_sum_edge]
    exact Finset.sum_nonneg fun e _ ↦ mul_nonneg e.weight_pos.le (sq_nonneg _)
  have habs := abs_dotProduct_mulVec_le
    (projMatrix N * diagonal S * projMatrix N - projMatrix N * projMatrix N) y
  rw [hQ, hyy] at habs
  have hle : ‖projMatrix N * diagonal S * projMatrix N - projMatrix N * projMatrix N‖ *
      (x ⬝ᵥ N.laplacianMatrix *ᵥ x) ≤ ε * (x ⬝ᵥ N.laplacianMatrix *ᵥ x) :=
    mul_le_mul_of_nonneg_right h (hyy ▸ hnn)
  obtain ⟨hlo, hhi⟩ := abs_le.mp (habs.trans hle)
  constructor <;> nlinarith

end Papers.arxiv_0803_0929
