module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. G. Barriuso, J. J. Monzon, L. L.
   Sanchez-Soto, A. F. Costa, "Escherlike quasiperiodic heterostructures", arXiv:0807.2619 (v1),
   https://arxiv.org/abs/0807.2619. Original paper copyright (c) 2008 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.UnitDisc.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction
public import Papers.arxiv_0807_2619.Defs
public import TauCeti.Analysis.Complex.UpperHalfPlane.Cayley

/-!
# $\mathrm{SU}(1,1)$ Transfer Matrices, Möbius Disk Action, and Trace Classification

This module formalizes the optical transfer matrix formalism, the $\mathrm{SU}(1,1)$ group
structure, the Möbius transfer function action on the complex plane, and the fixed-point trace
classification of Barriuso, Monzón, Sánchez-Soto, and Costa, *Escherlike quasiperiodic
heterostructures* (`arXiv:0807.2619v1`, lines 103–207, Eqs. (1)–(6)).
-/

public section

namespace Papers.arxiv_0807_2619

open Complex Matrix
open scoped Matrix ComplexConjugate

/-! ## 1. $\mathrm{SU}(1,1)$ Characterization and Group Structure (`prlv1.tex:132–150`) -/

private lemma mul_star_self_eq_norm_sq (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

lemma IsSU11.one_zero {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : IsSU11 M) : M 1 0 = star (M 0 1) :=
  ((isSU11_iff M).mp hM).1

lemma IsSU11.one_one {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : IsSU11 M) : M 1 1 = star (M 0 0) :=
  ((isSU11_iff M).mp hM).2.1

lemma IsSU11.det_eq_one {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : IsSU11 M) : M.det = 1 :=
  ((isSU11_iff M).mp hM).2.2

/-- The determinant of `su11Matrix α β` equals $|\alpha|^2 - |\beta|^2$. -/
lemma det_su11Matrix (α β : ℂ) : (su11Matrix α β).det = ((‖α‖ ^ 2 - ‖β‖ ^ 2 : ℝ) : ℂ) := by
  rw [su11Matrix_def, det_fin_two_of, mul_star_self_eq_norm_sq, mul_star_self_eq_norm_sq,
    Complex.ofReal_sub]

/-- A matrix `su11Matrix α β` belongs to $\mathrm{SU}(1,1)$ iff $|\alpha|^2 - |\beta|^2 = 1$. -/
theorem isSU11_su11Matrix_iff (α β : ℂ) : IsSU11 (su11Matrix α β) ↔ ‖α‖ ^ 2 - ‖β‖ ^ 2 = 1 := by
  simp only [isSU11_iff, su11Matrix_apply_one_zero, su11Matrix_apply_zero_one,
    su11Matrix_apply_one_one, su11Matrix_apply_zero_zero, det_su11Matrix, true_and]
  exact_mod_cast Iff.rfl

/-- Every matrix $M \in \mathrm{SU}(1,1)$ has the canonical form `su11Matrix (M 0 0) (M 0 1)`. -/
theorem IsSU11.eq_su11Matrix {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : IsSU11 M) :
    M = su11Matrix (M 0 0) (M 0 1) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [hM.one_zero, hM.one_one]

/-- For $M \in \mathrm{SU}(1,1)$, the upper-row entries satisfy $|M_{00}|^2 - |M_{01}|^2 = 1$. -/
theorem IsSU11.norm_zero_zero_sq_sub_norm_zero_one_sq {M : Matrix (Fin 2) (Fin 2) ℂ}
    (hM : IsSU11 M) : ‖M 0 0‖ ^ 2 - ‖M 0 1‖ ^ 2 = 1 := by
  have h := hM; rw [hM.eq_su11Matrix] at h; exact (isSU11_su11Matrix_iff (M 0 0) (M 0 1)).mp h

/-- For $M \in \mathrm{SU}(1,1)$, the entry $M_{00}$ satisfies $|M_{00}| \ge 1$. -/
theorem IsSU11.norm_zero_zero_ge_one {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : IsSU11 M) :
    1 ≤ ‖M 0 0‖ := by
  have hsq : 1 ≤ ‖M 0 0‖ ^ 2 := by
    linarith [hM.norm_zero_zero_sq_sub_norm_zero_one_sq, sq_nonneg ‖M 0 1‖]
  nlinarith [norm_nonneg (M 0 0)]

/-- For $M \in \mathrm{SU}(1,1)$, the entry $M_{00}$ is nonzero. -/
theorem IsSU11.zero_zero_ne_zero {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : IsSU11 M) : M 0 0 ≠ 0 := by
  have h := hM.norm_zero_zero_ge_one; intro h0; rw [h0, norm_zero] at h; linarith

/-- Every $M \in \mathrm{SU}(1,1)$ satisfies $M^\dagger \eta M = \eta$. -/
theorem IsSU11.conjTranspose_mul_etaMatrix_mul {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : IsSU11 M) :
    M.conjTranspose * etaMatrix * M = etaMatrix := by
  have hdet := hM.det_eq_one
  rw [det_fin_two, hM.one_zero, hM.one_one, Complex.star_def] at hdet
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, hM.one_zero, hM.one_one]
  · linear_combination hdet
  · ring
  · ring
  · linear_combination -hdet

/-- Full $\mathrm{SU}(1,1)$ characterization: $M \in \mathrm{SU}(1,1)$ iff
$M^\dagger \eta M = \eta$ and $\det M = 1$ (`prlv1.tex:145–147`). -/
theorem isSU11_iff_conjTranspose_mul_etaMatrix_mul (M : Matrix (Fin 2) (Fin 2) ℂ) :
    IsSU11 M ↔ M.conjTranspose * etaMatrix * M = etaMatrix ∧ M.det = 1 := by
  refine ⟨fun hM => ⟨hM.conjTranspose_mul_etaMatrix_mul, hM.det_eq_one⟩, fun ⟨hη, hdet⟩ => ?_⟩
  have hη2 : etaMatrix * etaMatrix = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hprod : (etaMatrix * M.conjTranspose * etaMatrix) * M = 1 := by
    calc (etaMatrix * M.conjTranspose * etaMatrix) * M
        = etaMatrix * (M.conjTranspose * etaMatrix * M) := by simp [Matrix.mul_assoc]
      _ = 1 := by rw [hη, hη2]
  have heq : etaMatrix * M.conjTranspose * etaMatrix = M.adjugate := by
    calc etaMatrix * M.conjTranspose * etaMatrix
        = (etaMatrix * M.conjTranspose * etaMatrix) * (M * M.adjugate) := by
          rw [Matrix.mul_adjugate, hdet, one_smul, mul_one]
      _ = M.adjugate := by rw [← Matrix.mul_assoc, hprod, one_mul]
  have h00 : star (M 0 0) = M 1 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two, adjugate_fin_two] using
      congrFun (congrFun heq 0) 0
  have h01 : -star (M 1 0) = -M 0 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two, adjugate_fin_two] using
      congrFun (congrFun heq 0) 1
  have h10 : M 1 0 = star (M 0 1) := by simpa using congrArg star (neg_inj.mp h01)
  exact (isSU11_iff M).mpr ⟨h10, h00.symm, hdet⟩

/-- The $2 \times 2$ identity matrix belongs to $\mathrm{SU}(1,1)$. -/
theorem isSU11_one : IsSU11 1 := by rw [isSU11_iff]; exact ⟨by simp, by simp, det_one⟩

/-- $\mathrm{SU}(1,1)$ is closed under matrix multiplication. -/
theorem IsSU11.mul {M₁ M₂ : Matrix (Fin 2) (Fin 2) ℂ} (h₁ : IsSU11 M₁) (h₂ : IsSU11 M₂) :
    IsSU11 (M₁ * M₂) := by
  rw [isSU11_iff]
  refine ⟨?_, ?_, by rw [det_mul, h₁.det_eq_one, h₂.det_eq_one, mul_one]⟩
  · simp [Matrix.mul_apply, Fin.sum_univ_two, h₁.one_zero, h₁.one_one, h₂.one_zero, h₂.one_one]
    ring
  · simp [Matrix.mul_apply, Fin.sum_univ_two, h₁.one_zero, h₁.one_one, h₂.one_zero, h₂.one_one]
    ring

/-- Explicit formula for the inverse of a matrix $M \in \mathrm{SU}(1,1)$. -/
lemma IsSU11.inv_eq {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : IsSU11 M) :
    M⁻¹ = su11Matrix (star (M 0 0)) (-M 0 1) := by
  rw [Matrix.inv_def, hM.det_eq_one, Ring.inverse_one, one_smul, adjugate_fin_two,
    hM.one_zero, hM.one_one, su11Matrix_def, star_neg, star_star]

/-- $\mathrm{SU}(1,1)$ is closed under matrix inversion. -/
theorem IsSU11.inv {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : IsSU11 M) : IsSU11 M⁻¹ := by
  rw [hM.inv_eq, isSU11_su11Matrix_iff, norm_star, norm_neg]
  exact hM.norm_zero_zero_sq_sub_norm_zero_one_sq

/-- $\mathrm{SU}(1,1)$ is closed under matrix negation. -/
theorem IsSU11.neg {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : IsSU11 M) : IsSU11 (-M) := by
  rw [isSU11_iff]; refine ⟨by simp [hM.one_zero], by simp [hM.one_one], ?_⟩
  have hd := hM.det_eq_one; rw [det_fin_two] at hd ⊢; simpa using hd

/-- $\mathrm{SU}(1,1)$ is closed under natural number powers. -/
theorem IsSU11.pow {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : IsSU11 M) (n : ℕ) : IsSU11 (M ^ n) := by
  induction n with
  | zero => simpa using isSU11_one
  | succ k ih => rw [pow_succ]; exact ih.mul hM

/-- $\mathrm{SU}(1,1)$ is closed under integer powers `matrixZPow`. -/
theorem IsSU11.matrixZPow {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : IsSU11 M) (k : ℤ) :
    IsSU11 (matrixZPow M k) := by
  rw [matrixZPow_def]; split_ifs; exacts [hM.pow k.toNat, hM.inv.pow (-k).toNat]

/-- The trace of any matrix $M \in \mathrm{SU}(1,1)$ has zero imaginary part. -/
theorem IsSU11.im_trace_eq_zero {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : IsSU11 M) :
    (M.trace).im = 0 := by
  rw [trace_fin_two, hM.one_one, Complex.add_im, Complex.star_def, Complex.conj_im, add_neg_cancel]

/-- The real part of the trace of $M \in \mathrm{SU}(1,1)$ equals $2\,\mathrm{Re}(M_{00})$. -/
theorem IsSU11.re_trace_eq {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : IsSU11 M) :
    (M.trace).re = 2 * (M 0 0).re := by
  rw [trace_fin_two, hM.one_one, Complex.add_re, Complex.star_def, Complex.conj_re, two_mul]

/-- The trace of $M \in \mathrm{SU}(1,1)$ is real:
$\mathrm{Tr}(M) = \mathrm{Re}(\mathrm{Tr}(M))$. -/
theorem IsSU11.trace_eq_ofReal {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : IsSU11 M) :
    M.trace = ((M.trace).re : ℂ) := by
  apply Complex.ext <;> simp [hM.im_trace_eq_zero]

/-! ## 2. Lossless Optical Transfer Matrix (Eqs. (1)–(3), `prlv1.tex:114–150`) -/

/-- The lossless optical transfer matrix has the canonical $\mathrm{SU}(1,1)$ form with
$\alpha = 1/T$ and $\beta = R^\ast / T^\ast$. -/
theorem losslessTransferMatrix_eq_su11Matrix (R T : ℂ) :
    losslessTransferMatrix R T = su11Matrix (1 / T) (star R / star T) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- The determinant of the lossless optical transfer matrix equals $(1 - |R|^2) / |T|^2$. -/
theorem det_losslessTransferMatrix (R T : ℂ) (hT : T ≠ 0) :
    (losslessTransferMatrix R T).det = (((1 - ‖R‖ ^ 2) / ‖T‖ ^ 2 : ℝ) : ℂ) := by
  rw [losslessTransferMatrix_def, det_fin_two_of]
  have hTstar : star T ≠ 0 := star_ne_zero.mpr hT
  have hR : ((‖R‖ : ℂ) ^ 2) = R * star R := by
    rw [← Complex.ofReal_pow, ← mul_star_self_eq_norm_sq]
  have hTn : ((‖T‖ : ℂ) ^ 2) = T * star T := by
    rw [← Complex.ofReal_pow, ← mul_star_self_eq_norm_sq]
  push_cast; rw [hR, hTn]; field_simp [hT, hTstar]

/-- For $T \neq 0$, unimodularity $\det \mathsf{M} = +1$ is equivalent to energy conservation
$|R|^2 + |T|^2 = 1$ (`prlv1.tex:145–147`). -/
theorem det_losslessTransferMatrix_eq_one_iff (R T : ℂ) (hT : T ≠ 0) :
    (losslessTransferMatrix R T).det = 1 ↔ ‖R‖ ^ 2 + ‖T‖ ^ 2 = 1 := by
  rw [det_losslessTransferMatrix R T hT]
  have hTnorm : ‖T‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hT)
  have hreal : (((1 - ‖R‖ ^ 2) / ‖T‖ ^ 2 : ℝ) : ℂ) = 1 ↔ (1 - ‖R‖ ^ 2) / ‖T‖ ^ 2 = 1 := by
    exact_mod_cast Iff.rfl
  rw [hreal, div_eq_iff hTnorm, one_mul]
  constructor <;> intro h <;> linarith

/-- For $T \neq 0$, the lossless transfer matrix belongs to $\mathrm{SU}(1,1)$ iff
$|R|^2 + |T|^2 = 1$. -/
theorem isSU11_losslessTransferMatrix_iff (R T : ℂ) (hT : T ≠ 0) :
    IsSU11 (losslessTransferMatrix R T) ↔ ‖R‖ ^ 2 + ‖T‖ ^ 2 = 1 := by
  rw [isSU11_iff, det_losslessTransferMatrix_eq_one_iff R T hT]; simp

/-- Every $M \in \mathrm{SU}(1,1)$ equals
`losslessTransferMatrix (star (M 0 1) / M 0 0) (1 / M 0 0)`. -/
theorem IsSU11.eq_losslessTransferMatrix {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : IsSU11 M) :
    M = losslessTransferMatrix (star (M 0 1) / M 0 0) (1 / M 0 0) := by
  have h00 : M 0 0 ≠ 0 := hM.zero_zero_ne_zero
  have h00s : star (M 0 0) ≠ 0 := star_ne_zero.mpr h00
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [hM.one_zero, hM.one_one, star_div₀] <;> field_simp [h00, h00s]

/-- Every $M \in \mathrm{SU}(1,1)$ arises as a lossless transfer matrix with $T = 1/M_{00} \neq 0$,
$R = M_{01}^\ast / M_{00} = f_M(0)$, and $|R|^2 + |T|^2 = 1$ (`prlv1.tex:133–147`). -/
theorem losslessTransferMatrix_of_isSU11 {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : IsSU11 M) :
    ∃ R T : ℂ, T ≠ 0 ∧ ‖R‖ ^ 2 + ‖T‖ ^ 2 = 1 ∧ M = losslessTransferMatrix R T ∧
      transferFun M 0 = R := by
  refine ⟨star (M 0 1) / M 0 0, 1 / M 0 0, one_div_ne_zero hM.zero_zero_ne_zero, ?_,
    hM.eq_losslessTransferMatrix, by rw [transferFun_def]; simp [hM.one_zero]⟩
  have h00 : ‖M 0 0‖ ≠ 0 := norm_ne_zero_iff.mpr hM.zero_zero_ne_zero
  have hnorm := hM.norm_zero_zero_sq_sub_norm_zero_one_sq
  simp only [norm_div, norm_star, norm_one, div_pow, one_pow]; field_simp [h00]; linarith

/-! ## 3. Field Quotients and Möbius Transfer Function (Eqs. (4)–(5), `prlv1.tex:151–178`) -/

/-- The linear transfer relation $\mathbf{E}_a = \mathsf{M} \mathbf{E}_s$ (Eq. (2)) induces the
Möbius transfer function $z_a = f_{\mathsf{M}}(z_s)$ (Eq. (5)) on the field quotients
$z = E^{(-)} / E^{(+)}$ (Eq. (4)). -/
theorem fieldQuotient_mulVec_eq_transferFun (M : Matrix (Fin 2) (Fin 2) ℂ) (E_s : Fin 2 → ℂ)
    (hE : E_s 0 ≠ 0) : fieldQuotient (M.mulVec E_s) = transferFun M (fieldQuotient E_s) := by
  simp only [fieldQuotient_apply, transferFun_def, mulVec, dotProduct, Fin.sum_univ_two]
  have hnum : M 1 0 + M 1 1 * (E_s 1 / E_s 0) = (M 1 0 * E_s 0 + M 1 1 * E_s 1) / E_s 0 := by
    field_simp
  have hden : M 0 0 + M 0 1 * (E_s 1 / E_s 0) = (M 0 0 * E_s 0 + M 0 1 * E_s 1) / E_s 0 := by
    field_simp
  rw [hnum, hden, div_div_div_cancel_right₀ hE]

/-- Evaluation of the Möbius transfer function at $z_s = 0$. -/
@[simp] theorem transferFun_zero (M : Matrix (Fin 2) (Fin 2) ℂ) :
    transferFun M 0 = M 1 0 / M 0 0 := by simp [transferFun_def]

/-- When no light is incident from the substrate ($z_s = 0$), $z_a = R$ (`prlv1.tex:168–169`). -/
theorem transferFun_losslessTransferMatrix_zero (R T : ℂ) (hT : T ≠ 0) :
    transferFun (losslessTransferMatrix R T) 0 = R := by
  rw [transferFun_zero, losslessTransferMatrix_apply_one_zero,
    losslessTransferMatrix_apply_zero_zero, div_div_div_cancel_right₀ hT, div_one]

/-- Norm-difference identity for $M \in \mathrm{SU}(1,1)$:
$|M_{00} + M_{01} z|^2 - |M_{10} + M_{11} z|^2 = 1 - |z|^2$. -/
theorem IsSU11.norm_denom_sq_sub_norm_numer_sq {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : IsSU11 M)
    (z : ℂ) : ‖M 0 0 + M 0 1 * z‖ ^ 2 - ‖M 1 0 + M 1 1 * z‖ ^ 2 = 1 - ‖z‖ ^ 2 := by
  have hdet := hM.det_eq_one
  rw [det_fin_two, hM.one_zero, hM.one_one] at hdet
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sub, Complex.ofReal_one, ← mul_star_self_eq_norm_sq, hM.one_zero,
    hM.one_one, star_add, star_mul, star_star]
  linear_combination (1 - z * star z) * hdet

/-- For $M \in \mathrm{SU}(1,1)$ and $|z| \le 1$, the denominator $M_{00} + M_{01} z$ is nonzero. -/
theorem IsSU11.denom_ne_zero_of_norm_le_one {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : IsSU11 M)
    {z : ℂ} (hz : ‖z‖ ≤ 1) : M 0 0 + M 0 1 * z ≠ 0 := by
  intro hzero
  have heq : M 0 0 = -(M 0 1 * z) := eq_neg_of_add_eq_zero_left hzero
  have hnorm : ‖M 0 0‖ = ‖M 0 1‖ * ‖z‖ := by rw [heq, norm_neg, norm_mul]
  have hsq : ‖M 0 0‖ ^ 2 ≤ ‖M 0 1‖ ^ 2 := by
    have hz2 : ‖z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg z]
    calc
      ‖M 0 0‖ ^ 2 = ‖M 0 1‖ ^ 2 * ‖z‖ ^ 2 := by rw [hnorm, mul_pow]
      _ ≤ ‖M 0 1‖ ^ 2 * 1 := mul_le_mul_of_nonneg_left hz2 (sq_nonneg _)
      _ = ‖M 0 1‖ ^ 2 := mul_one _
  linarith [hM.norm_zero_zero_sq_sub_norm_zero_one_sq]

/-- For $M \in \mathrm{SU}(1,1)$, $1 - |f_M(z)|^2 = (1 - |z|^2) / |M_{00} + M_{01} z|^2$ wherever
$M_{00} + M_{01} z \neq 0$. -/
theorem IsSU11.one_sub_norm_transferFun_sq {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : IsSU11 M)
    {z : ℂ} (hden : M 0 0 + M 0 1 * z ≠ 0) :
    1 - ‖transferFun M z‖ ^ 2 = (1 - ‖z‖ ^ 2) / ‖M 0 0 + M 0 1 * z‖ ^ 2 := by
  have hden_norm : ‖M 0 0 + M 0 1 * z‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hden)
  rw [transferFun_def, norm_div, div_pow, one_sub_div hden_norm,
    hM.norm_denom_sq_sub_norm_numer_sq z]

/-- Invariance of the open unit disk $\mathbb{D}$ under $M \in \mathrm{SU}(1,1)$
(`prlv1.tex:170–172`). -/
theorem IsSU11.transferFun_mem_openUnitDisk {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : IsSU11 M)
    {z : ℂ} (hz : z ∈ openUnitDisk) : transferFun M z ∈ openUnitDisk := by
  rw [mem_openUnitDisk_iff] at hz ⊢
  have hden : M 0 0 + M 0 1 * z ≠ 0 := hM.denom_ne_zero_of_norm_le_one (le_of_lt hz)
  have hden_pos : 0 < ‖M 0 0 + M 0 1 * z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hden)
  have hz_pos : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have hdiff : 0 < 1 - ‖transferFun M z‖ ^ 2 := by
    rw [hM.one_sub_norm_transferFun_sq hden]; exact div_pos hz_pos hden_pos
  nlinarith [norm_nonneg (transferFun M z)]

/-- Invariance of the unit circle $\partial\mathbb{D}$ under $M \in \mathrm{SU}(1,1)$
(`prlv1.tex:170–172`). -/
theorem IsSU11.transferFun_mem_unitCircle {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : IsSU11 M)
    {z : ℂ} (hz : z ∈ unitCircle) : transferFun M z ∈ unitCircle := by
  rw [mem_unitCircle_iff] at hz ⊢
  have hden : M 0 0 + M 0 1 * z ≠ 0 := hM.denom_ne_zero_of_norm_le_one (le_of_eq hz)
  have hdiff := hM.one_sub_norm_transferFun_sq hden
  rw [hz, one_pow, sub_self, zero_div] at hdiff
  nlinarith [norm_nonneg (transferFun M z)]

/-- Invariance of the exterior region $\{|z| > 1\}$ under $M \in \mathrm{SU}(1,1)$
(`prlv1.tex:170–172`). -/
theorem IsSU11.transferFun_mem_exteriorDisk {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : IsSU11 M)
    {z : ℂ} (hz : z ∈ exteriorDisk) (hden : M 0 0 + M 0 1 * z ≠ 0) :
    transferFun M z ∈ exteriorDisk := by
  rw [mem_exteriorDisk_iff] at hz ⊢
  have hden_pos : 0 < ‖M 0 0 + M 0 1 * z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hden)
  have hz_neg : 1 - ‖z‖ ^ 2 < 0 := by nlinarith
  have hdiff : 1 - ‖transferFun M z‖ ^ 2 < 0 := by
    rw [hM.one_sub_norm_transferFun_sq hden]; exact div_neg_of_neg_of_pos hz_neg hden_pos
  nlinarith [norm_nonneg (transferFun M z)]

/-- `Set.MapsTo` formulation of open unit disk invariance under $M \in \mathrm{SU}(1,1)$. -/
theorem IsSU11.mapsTo_openUnitDisk {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : IsSU11 M) :
    Set.MapsTo (transferFun M) openUnitDisk openUnitDisk :=
  fun _ hz => hM.transferFun_mem_openUnitDisk hz

/-- `Set.MapsTo` formulation of unit circle invariance under $M \in \mathrm{SU}(1,1)$. -/
theorem IsSU11.mapsTo_unitCircle {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : IsSU11 M) :
    Set.MapsTo (transferFun M) unitCircle unitCircle :=
  fun _ hz => hM.transferFun_mem_unitCircle hz

/-- The identity matrix induces the identity transfer function on $\mathbb{C}$. -/
@[simp] theorem transferFun_one (z : ℂ) : transferFun 1 z = z := by simp [transferFun_def]

/-- Negating a transfer matrix leaves the induced Möbius transfer function unchanged. -/
@[simp] theorem transferFun_neg (M : Matrix (Fin 2) (Fin 2) ℂ) (z : ℂ) :
    transferFun (-M) z = transferFun M z := by
  simp only [transferFun_def, Matrix.neg_apply]
  have hnum : -M 1 0 + -M 1 1 * z = -(M 1 0 + M 1 1 * z) := by ring
  have hden : -M 0 0 + -M 0 1 * z = -(M 0 0 + M 0 1 * z) := by ring
  rw [hnum, hden, neg_div_neg_eq]

/-- Invariance of the closed unit disk $|z| \le 1$ under $M \in \mathrm{SU}(1,1)$. -/
theorem IsSU11.norm_transferFun_le_one {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : IsSU11 M)
    {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖transferFun M z‖ ≤ 1 := by
  have hden := hM.denom_ne_zero_of_norm_le_one hz
  have hden_pos : 0 < ‖M 0 0 + M 0 1 * z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hden)
  have hz_nonneg : 0 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have hdiff : 0 ≤ 1 - ‖transferFun M z‖ ^ 2 := by
    rw [hM.one_sub_norm_transferFun_sq hden]; exact div_nonneg hz_nonneg (le_of_lt hden_pos)
  nlinarith [norm_nonneg (transferFun M z)]

/-- Matrix multiplication in $\mathrm{SU}(1,1)$ corresponds to composition of Möbius transfer
functions on the closed unit disk $|z| \le 1$. -/
theorem IsSU11.transferFun_mul {M₁ M₂ : Matrix (Fin 2) (Fin 2) ℂ} (h₁ : IsSU11 M₁)
    (h₂ : IsSU11 M₂) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    transferFun (M₁ * M₂) z = transferFun M₁ (transferFun M₂ z) := by
  have hden₂ : M₂ 0 0 + M₂ 0 1 * z ≠ 0 := h₂.denom_ne_zero_of_norm_le_one hz
  have hden₁ : M₁ 0 0 + M₁ 0 1 * transferFun M₂ z ≠ 0 :=
    h₁.denom_ne_zero_of_norm_le_one (h₂.norm_transferFun_le_one hz)
  have hden₁₂ : (M₁ * M₂) 0 0 + (M₁ * M₂) 0 1 * z ≠ 0 :=
    (h₁.mul h₂).denom_ne_zero_of_norm_le_one hz
  simp only [transferFun_def] at hden₁ ⊢
  simp only [Matrix.mul_apply, Fin.sum_univ_two] at hden₁₂ ⊢
  field_simp [hden₁, hden₂, hden₁₂]; ring

/-! ## 4. Fixed Points, Trace Classification, and $\mathrm{SL}(2,\mathbb{R})$ (Eq. (6)) -/

/-- For $M \in \mathrm{SU}(1,1)$ and $M_{00} + M_{01} z \neq 0$, a point $z \in \mathbb{C}$ is a
fixed point of $f_M$ iff $\beta z^2 + 2i\,\mathrm{Im}(\alpha)\,z - \beta^\ast = 0$ (Eq. (6)). -/
theorem IsSU11.transferFun_eq_self_iff {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : IsSU11 M)
    {z : ℂ} (hden : M 0 0 + M 0 1 * z ≠ 0) :
    transferFun M z = z ↔
      M 0 1 * z ^ 2 + 2 * Complex.I * ((M 0 0).im : ℂ) * z - star (M 0 1) = 0 := by
  rw [transferFun_def, div_eq_iff hden, hM.one_zero, hM.one_one]
  have him : M 0 0 - star (M 0 0) = 2 * Complex.I * ((M 0 0).im : ℂ) := by
    rw [Complex.star_def, Complex.sub_conj]; push_cast; ring
  constructor <;> intro h <;> linear_combination -h - z * him

/-- The square of `traceDiscrSqrt M` equals `(traceDiscr M : ℂ)`. -/
theorem traceDiscrSqrt_sq (M : Matrix (Fin 2) (Fin 2) ℂ) :
    (traceDiscrSqrt M) ^ 2 = (traceDiscr M : ℂ) := by
  rw [traceDiscrSqrt_def]; split_ifs with h
  · rw [← Complex.ofReal_pow, Real.sq_sqrt h]
  · push Not at h
    rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (by linarith)]
    push_cast; ring

/-- For $M \in \mathrm{SU}(1,1)$,
$[\mathrm{Tr}(M)]^2 - 4 = 4(|M_{01}|^2 - [\mathrm{Im}(M_{00})]^2)$. -/
lemma IsSU11.traceDiscr_eq {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : IsSU11 M) :
    traceDiscr M = 4 * (‖M 0 1‖ ^ 2 - (M 0 0).im ^ 2) := by
  have hn := hM.norm_zero_zero_sq_sub_norm_zero_one_sq
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at hn
  rw [traceDiscr_apply, hM.re_trace_eq]; linarith

/-- Factorization of the fixed-point quadratic polynomial for $M \in \mathrm{SU}(1,1)$ with
$\beta = M_{01} \neq 0$. -/
lemma IsSU11.quad_eq_mul_sub_fixedPoints {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : IsSU11 M)
    (hβ : M 0 1 ≠ 0) (z : ℂ) :
    M 0 1 * z ^ 2 + 2 * Complex.I * ((M 0 0).im : ℂ) * z - star (M 0 1) =
      M 0 1 * (z - fixedPointPlus M) * (z - fixedPointMinus M) := by
  have hsq : (traceDiscrSqrt M) ^ 2 = 4 * (M 0 1 * star (M 0 1) - ((M 0 0).im : ℂ) ^ 2) := by
    rw [traceDiscrSqrt_sq, hM.traceDiscr_eq, mul_star_self_eq_norm_sq]; push_cast; ring
  rw [fixedPointPlus_def, fixedPointMinus_def]; field_simp [hβ]; ring_nf
  rw [hsq, Complex.I_sq]; ring

/-- For $M \in \mathrm{SU}(1,1)$ with $M_{01} \neq 0$, the solutions of the fixed-point quadratic
equation are precisely `fixedPointPlus M` and `fixedPointMinus M` (Eq. (6)). -/
theorem IsSU11.quad_eq_zero_iff {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : IsSU11 M)
    (hβ : M 0 1 ≠ 0) (z : ℂ) :
    M 0 1 * z ^ 2 + 2 * Complex.I * ((M 0 0).im : ℂ) * z - star (M 0 1) = 0 ↔
      z = fixedPointPlus M ∨ z = fixedPointMinus M := by
  rw [hM.quad_eq_mul_sub_fixedPoints hβ z, mul_assoc, mul_eq_zero, or_iff_right hβ,
    mul_eq_zero, sub_eq_zero, sub_eq_zero]

private lemma norm_fixedPoints_eq_one_of_traceDiscr_nonneg {M : Matrix (Fin 2) (Fin 2) ℂ}
    (hM : IsSU11 M) (hβ : M 0 1 ≠ 0) (hd : 0 ≤ traceDiscr M) :
    ‖fixedPointPlus M‖ = 1 ∧ ‖fixedPointMinus M‖ = 1 := by
  have hsqrt : traceDiscrSqrt M = (Real.sqrt (traceDiscr M) : ℂ) := by
    rw [traceDiscrSqrt_def, ite_eq_left_iff.mpr (fun h => absurd hd h)]
  have hdsq : Real.sqrt (traceDiscr M) ^ 2 = 4 * (‖M 0 1‖ ^ 2 - (M 0 0).im ^ 2) := by
    rw [Real.sq_sqrt hd, hM.traceDiscr_eq]
  have hdsq_neg : (-Real.sqrt (traceDiscr M)) ^ 2 = 4 * (‖M 0 1‖ ^ 2 - (M 0 0).im ^ 2) := by
    simpa [neg_sq] using hdsq
  have hβn : (2 * ‖M 0 1‖) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (mul_ne_zero two_ne_zero (norm_ne_zero_iff.mpr hβ))
  have hnorm : ∀ c : ℝ, c ^ 2 = 4 * (‖M 0 1‖ ^ 2 - (M 0 0).im ^ 2) →
      ‖1 / (2 * M 0 1) * (-2 * Complex.I * ((M 0 0).im : ℂ) + (c : ℂ))‖ = 1 := by
    intro c hc
    have hsq : ‖1 / (2 * M 0 1) * (-2 * Complex.I * ((M 0 0).im : ℂ) + (c : ℂ))‖ ^ 2 = 1 := by
      rw [show -2 * Complex.I * ((M 0 0).im : ℂ) + (c : ℂ) =
          (c : ℂ) + ((-2 * (M 0 0).im : ℝ) : ℂ) * Complex.I by push_cast; ring,
        one_div_mul_eq_div, norm_div, div_pow, ← Complex.normSq_eq_norm_sq,
        Complex.normSq_add_mul_I, norm_mul, Complex.norm_ofNat, mul_pow, div_eq_one_iff_eq hβn]
      linarith
    nlinarith [norm_nonneg (1 / (2 * M 0 1) * (-2 * Complex.I * ((M 0 0).im : ℂ) + (c : ℂ)))]
  rw [fixedPointPlus_def, fixedPointMinus_def, hsqrt]
  exact ⟨hnorm _ hdsq,
    by rw [sub_eq_add_neg, ← Complex.ofReal_neg]; exact hnorm _ hdsq_neg⟩

/-- For a parabolic action ($[\mathrm{Tr}(M)]^2 = 4$), the trace discriminant vanishes. -/
theorem IsParabolicAction.traceDiscr_eq_zero {M : Matrix (Fin 2) (Fin 2) ℂ}
    (hP : IsParabolicAction M) : traceDiscr M = 0 := by
  rw [isParabolicAction_iff] at hP; rw [traceDiscr_apply, hP.1, sub_self]

/-- For a parabolic action, the two branches of Eq. (6) coincide (`prlv1.tex:199–201`). -/
theorem IsParabolicAction.fixedPointPlus_eq_fixedPointMinus {M : Matrix (Fin 2) (Fin 2) ℂ}
    (hP : IsParabolicAction M) : fixedPointPlus M = fixedPointMinus M := by
  have hsqrt : traceDiscrSqrt M = 0 := by rw [traceDiscrSqrt_def, hP.traceDiscr_eq_zero]; simp
  simp [fixedPointPlus_def, fixedPointMinus_def, hsqrt]

/-- The double fixed point of a parabolic action lies on $\partial\mathbb{D}$. -/
theorem IsParabolicAction.fixedPointPlus_mem_unitCircle {M : Matrix (Fin 2) (Fin 2) ℂ}
    (hM : IsSU11 M) (hP : IsParabolicAction M) : fixedPointPlus M ∈ unitCircle := by
  rw [mem_unitCircle_iff]
  exact (norm_fixedPoints_eq_one_of_traceDiscr_nonneg hM ((isParabolicAction_iff M).mp hP).2
    (le_of_eq hP.traceDiscr_eq_zero.symm)).1

/-- `fixedPointPlus M` is fixed by the Möbius transfer function of a parabolic $M$. -/
theorem IsParabolicAction.transferFun_fixedPointPlus {M : Matrix (Fin 2) (Fin 2) ℂ}
    (hM : IsSU11 M) (hP : IsParabolicAction M) :
    transferFun M (fixedPointPlus M) = fixedPointPlus M := by
  have hmem := (mem_unitCircle_iff _).mp (hP.fixedPointPlus_mem_unitCircle hM)
  rw [hM.transferFun_eq_self_iff (hM.denom_ne_zero_of_norm_le_one (le_of_eq hmem)),
    hM.quad_eq_zero_iff ((isParabolicAction_iff M).mp hP).2]
  exact Or.inl rfl

/-- Bridge to Mathlib's `Matrix.IsParabolic` for a parabolic $\mathrm{SU}(1,1)$ matrix. -/
theorem IsParabolicAction.isParabolic {M : Matrix (Fin 2) (Fin 2) ℂ}
    (hM : IsSU11 M) (hP : IsParabolicAction M) : M.IsParabolic := by
  rw [isParabolicAction_iff] at hP
  refine ⟨fun ⟨a, ha⟩ => hP.2 (by rw [← ha, scalar_apply, diagonal_apply_ne _ zero_ne_one]), ?_⟩
  rw [Matrix.discr_fin_two, hM.trace_eq_ofReal, hM.det_eq_one, mul_one, ← Complex.ofReal_pow,
    hP.1]; norm_num

/-- A hyperbolic action ($[\mathrm{Tr}(M)]^2 > 4$) in $\mathrm{SU}(1,1)$ has $M_{01} \neq 0$. -/
theorem IsHyperbolicAction.beta_ne_zero {M : Matrix (Fin 2) (Fin 2) ℂ}
    (hM : IsSU11 M) (hH : IsHyperbolicAction M) : M 0 1 ≠ 0 := by
  rw [isHyperbolicAction_iff] at hH
  have hd : 0 < 4 * (‖M 0 1‖ ^ 2 - (M 0 0).im ^ 2) := by
    rw [← hM.traceDiscr_eq, traceDiscr_apply]; linarith
  intro h0; rw [h0, norm_zero] at hd; nlinarith [sq_nonneg (M 0 0).im]

/-- For a hyperbolic action in $\mathrm{SU}(1,1)$, the two fixed points are distinct. -/
theorem IsHyperbolicAction.fixedPointPlus_ne_fixedPointMinus {M : Matrix (Fin 2) (Fin 2) ℂ}
    (hM : IsSU11 M) (hH : IsHyperbolicAction M) :
    fixedPointPlus M ≠ fixedPointMinus M := by
  have hβ := hH.beta_ne_zero hM; rw [isHyperbolicAction_iff] at hH
  have hd : 0 < traceDiscr M := by rw [traceDiscr_apply]; linarith
  have hsqrt_ne : traceDiscrSqrt M ≠ 0 := by
    rw [traceDiscrSqrt_def, ite_eq_left_iff.mpr (fun h => absurd (le_of_lt hd) h)]
    exact Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr hd))
  intro heq; rw [fixedPointPlus_def, fixedPointMinus_def] at heq
  apply hsqrt_ne
  linear_combination (mul_left_cancel₀ (one_div_ne_zero (mul_ne_zero two_ne_zero hβ)) heq) / 2

/-- Both fixed points of a hyperbolic action in $\mathrm{SU}(1,1)$ lie on $\partial\mathbb{D}$
(`fixedPointPlus`, `prlv1.tex:193–195`). -/
theorem IsHyperbolicAction.fixedPointPlus_mem_unitCircle {M : Matrix (Fin 2) (Fin 2) ℂ}
    (hM : IsSU11 M) (hH : IsHyperbolicAction M) : fixedPointPlus M ∈ unitCircle := by
  have hβ := hH.beta_ne_zero hM
  rw [mem_unitCircle_iff]; rw [isHyperbolicAction_iff] at hH
  exact (norm_fixedPoints_eq_one_of_traceDiscr_nonneg hM hβ
    (by rw [traceDiscr_apply]; linarith)).1

/-- Both fixed points of a hyperbolic action in $\mathrm{SU}(1,1)$ lie on $\partial\mathbb{D}$
(`fixedPointMinus`, `prlv1.tex:193–195`). -/
theorem IsHyperbolicAction.fixedPointMinus_mem_unitCircle {M : Matrix (Fin 2) (Fin 2) ℂ}
    (hM : IsSU11 M) (hH : IsHyperbolicAction M) : fixedPointMinus M ∈ unitCircle := by
  have hβ := hH.beta_ne_zero hM
  rw [mem_unitCircle_iff]; rw [isHyperbolicAction_iff] at hH
  exact (norm_fixedPoints_eq_one_of_traceDiscr_nonneg hM hβ
    (by rw [traceDiscr_apply]; linarith)).2

/-- `fixedPointPlus M` is fixed by the Möbius transfer function of a hyperbolic $M$. -/
theorem IsHyperbolicAction.transferFun_fixedPointPlus {M : Matrix (Fin 2) (Fin 2) ℂ}
    (hM : IsSU11 M) (hH : IsHyperbolicAction M) :
    transferFun M (fixedPointPlus M) = fixedPointPlus M := by
  have hm := (mem_unitCircle_iff _).mp (hH.fixedPointPlus_mem_unitCircle hM)
  rw [hM.transferFun_eq_self_iff (hM.denom_ne_zero_of_norm_le_one (le_of_eq hm)),
    hM.quad_eq_zero_iff (hH.beta_ne_zero hM)]
  exact Or.inl rfl

/-- `fixedPointMinus M` is fixed by the Möbius transfer function of a hyperbolic $M$. -/
theorem IsHyperbolicAction.transferFun_fixedPointMinus {M : Matrix (Fin 2) (Fin 2) ℂ}
    (hM : IsSU11 M) (hH : IsHyperbolicAction M) :
    transferFun M (fixedPointMinus M) = fixedPointMinus M := by
  have hm := (mem_unitCircle_iff _).mp (hH.fixedPointMinus_mem_unitCircle hM)
  rw [hM.transferFun_eq_self_iff (hM.denom_ne_zero_of_norm_le_one (le_of_eq hm)),
    hM.quad_eq_zero_iff (hH.beta_ne_zero hM)]
  exact Or.inr rfl

private lemma elliptic_norm_mul_and_ne_one {M : Matrix (Fin 2) (Fin 2) ℂ}
    (hM : IsSU11 M) (hE : IsEllipticAction M) (hβ : M 0 1 ≠ 0) :
    ‖fixedPointPlus M‖ * ‖fixedPointMinus M‖ = 1 ∧ ‖fixedPointPlus M‖ ≠ 1 := by
  rw [isEllipticAction_iff] at hE
  have hd : traceDiscr M < 0 := by rw [traceDiscr_apply]; linarith
  have hsqrt : traceDiscrSqrt M = Complex.I * (Real.sqrt (-traceDiscr M) : ℂ) := by
    rw [traceDiscrSqrt_def, ite_eq_right_iff.mpr (fun h => absurd h (not_le_of_gt hd))]
  set s := Real.sqrt (-traceDiscr M)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (neg_pos.mpr hd)
  have hssq : s ^ 2 = 4 * ((M 0 0).im ^ 2 - ‖M 0 1‖ ^ 2) := by
    rw [Real.sq_sqrt (by linarith), hM.traceDiscr_eq]; ring
  have hnorm : ∀ c : ℝ,
      ‖1 / (2 * M 0 1) * (-2 * Complex.I * ((M 0 0).im : ℂ) + Complex.I * (c : ℂ))‖ =
        |-2 * (M 0 0).im + c| / (2 * ‖M 0 1‖) := fun c => by
    rw [show -2 * Complex.I * ((M 0 0).im : ℂ) + Complex.I * (c : ℂ) =
        Complex.I * ((-2 * (M 0 0).im + c : ℝ) : ℂ) by push_cast; ring,
      one_div_mul_eq_div, norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, norm_mul, Complex.norm_ofNat]
  have hp : ‖fixedPointPlus M‖ = |-2 * (M 0 0).im + s| / (2 * ‖M 0 1‖) := by
    rw [fixedPointPlus_def, hsqrt, hnorm s]
  have hm : ‖fixedPointMinus M‖ = |-2 * (M 0 0).im - s| / (2 * ‖M 0 1‖) := by
    rw [fixedPointMinus_def, hsqrt,
      show -2 * Complex.I * ((M 0 0).im : ℂ) - Complex.I * (s : ℂ) =
        -2 * Complex.I * ((M 0 0).im : ℂ) + Complex.I * ((-s : ℝ) : ℂ) by push_cast; ring,
      hnorm (-s), ← sub_eq_add_neg]
  have hraw : (-2 * (M 0 0).im + s) * (-2 * (M 0 0).im - s) = (2 * ‖M 0 1‖) ^ 2 := by
    linarith [hssq]
  have hβpos : 0 < ‖M 0 1‖ := norm_pos_iff.mpr hβ
  refine ⟨by rw [hp, hm, div_mul_div_comm, ← abs_mul, hraw, abs_of_pos (by positivity), sq,
    div_self (by positivity)], fun hone => ?_⟩
  have hsq1 : (-2 * (M 0 0).im + s) ^ 2 = (2 * ‖M 0 1‖) ^ 2 := by
    rw [hp, div_eq_one_iff_eq (by positivity)] at hone; rw [← sq_abs, hone]
  rcases mul_eq_zero.mp (show (-2 * (M 0 0).im + s) * (2 * s) = 0 by linarith) with h0 | h0
  · rw [h0] at hsq1; nlinarith [hβpos]
  · linarith [hs_pos]

/-- An elliptic action ($[\mathrm{Tr}(\mathsf{M})]^2 < 4$, with $M_{01} \neq 0$) in
$\mathrm{SU}(1,1)$ has a unique fixed point inside the open unit disk $\mathbb{D}$
(`prlv1.tex:188–191`). -/
theorem IsEllipticAction.existsUnique_fixedPoint_in_openUnitDisk {M : Matrix (Fin 2) (Fin 2) ℂ}
    (hM : IsSU11 M) (hE : IsEllipticAction M) (hβ : M 0 1 ≠ 0) :
    ∃! z, z ∈ openUnitDisk ∧ transferFun M z = z := by
  have hiff : ∀ z ∈ openUnitDisk,
      transferFun M z = z ↔ z = fixedPointPlus M ∨ z = fixedPointMinus M := fun z hz => by
    rw [mem_openUnitDisk_iff] at hz
    rw [hM.transferFun_eq_self_iff (hM.denom_ne_zero_of_norm_le_one (le_of_lt hz)),
      hM.quad_eq_zero_iff hβ]
  rcases elliptic_norm_mul_and_ne_one hM hE hβ with ⟨hprod, hne1⟩
  rcases lt_or_gt_of_ne hne1 with hlt | hgt
  · have hm : fixedPointPlus M ∈ openUnitDisk := (mem_openUnitDisk_iff _).mpr hlt
    refine ⟨fixedPointPlus M, ⟨hm, (hiff _ hm).mpr (Or.inl rfl)⟩, fun z ⟨hd, hf⟩ => ?_⟩
    rcases (hiff z hd).mp hf with rfl | rfl
    · rfl
    · rw [mem_openUnitDisk_iff] at hd; exfalso
      nlinarith [norm_nonneg (fixedPointPlus M), norm_nonneg (fixedPointMinus M)]
  · have hm : fixedPointMinus M ∈ openUnitDisk :=
      (mem_openUnitDisk_iff _).mpr (by nlinarith [norm_nonneg (fixedPointMinus M)])
    refine ⟨fixedPointMinus M, ⟨hm, (hiff _ hm).mpr (Or.inr rfl)⟩, fun z ⟨hd, hf⟩ => ?_⟩
    rcases (hiff z hd).mp hf with rfl | rfl
    · rw [mem_openUnitDisk_iff] at hd; exfalso; linarith
    · rfl

/-- In the diagonal case $M_{01} = 0$, an elliptic action in $\mathrm{SU}(1,1)$ has $z = 0$ as
its unique fixed point inside the open unit disk $\mathbb{D}$ (`prlv1.tex:188–191`). -/
theorem IsEllipticAction.existsUnique_fixedPoint_in_openUnitDisk_of_zero
    {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : IsSU11 M) (hE : IsEllipticAction M)
    (hβ : M 0 1 = 0) :
    (0 : ℂ) ∈ openUnitDisk ∧ transferFun M 0 = 0 ∧
      ∀ z, z ∈ openUnitDisk ∧ transferFun M z = z → z = 0 := by
  have him_ne : (M 0 0).im ≠ 0 := by
    rw [isEllipticAction_iff, hM.re_trace_eq] at hE
    have hn := hM.norm_zero_zero_sq_sub_norm_zero_one_sq
    rw [hβ, norm_zero, zero_pow two_ne_zero, sub_zero, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply] at hn
    intro h0; rw [h0, mul_zero, add_zero] at hn; nlinarith
  refine ⟨by simp, by rw [transferFun_zero, hM.one_zero, hβ, star_zero, zero_div],
    fun z ⟨hz, hfz⟩ => ?_⟩
  rw [mem_openUnitDisk_iff] at hz
  have hq := (hM.transferFun_eq_self_iff (hM.denom_ne_zero_of_norm_le_one (le_of_lt hz))).mp hfz
  rw [hβ, zero_mul, zero_add, star_zero, sub_zero] at hq
  exact (mul_eq_zero.mp hq).resolve_left
    (mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr him_ne))

/-- Unconditional existence and uniqueness of the interior fixed point for any elliptic action
in $\mathrm{SU}(1,1)$ (`prlv1.tex:188–191`), without requiring $M_{01} \neq 0$. -/
theorem IsEllipticAction.existsUnique_fixedPoint_in_openUnitDisk'
    {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : IsSU11 M) (hE : IsEllipticAction M) :
    ∃! z, z ∈ openUnitDisk ∧ transferFun M z = z := by
  by_cases hβ : M 0 1 = 0
  · obtain ⟨h0, hf0, huniq⟩ := hE.existsUnique_fixedPoint_in_openUnitDisk_of_zero hM hβ
    exact ⟨0, ⟨h0, hf0⟩, huniq⟩
  · exact hE.existsUnique_fixedPoint_in_openUnitDisk hM hβ

/-- Explicit Cayley-conjugation mapping from $\mathrm{SU}(1,1)$ to $\mathrm{SL}(2,\mathbb{R})$
(`prlv1.tex:203–207`). -/
noncomputable def su11ToRealMatrix (M : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(M 0 0).re + (M 0 1).re, (M 0 0).im - (M 0 1).im;
     -(M 0 0).im - (M 0 1).im, (M 0 0).re - (M 0 1).re]

lemma su11ToRealMatrix_def (M : Matrix (Fin 2) (Fin 2) ℂ) :
    su11ToRealMatrix M = !![(M 0 0).re + (M 0 1).re, (M 0 0).im - (M 0 1).im;
      -(M 0 0).im - (M 0 1).im, (M 0 0).re - (M 0 1).re] := by rfl

/-- Inverse mapping from $2 \times 2$ real matrices to $\mathrm{SU}(1,1)$ (`prlv1.tex:203–207`). -/
noncomputable def realMatrixToSU11 (N : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  su11Matrix ((((N 0 0 + N 1 1) / 2 : ℝ) : ℂ) + (((N 0 1 - N 1 0) / 2 : ℝ) : ℂ) * Complex.I)
    ((((N 0 0 - N 1 1) / 2 : ℝ) : ℂ) + ((-(N 0 1 + N 1 0) / 2 : ℝ) : ℂ) * Complex.I)

lemma realMatrixToSU11_def (N : Matrix (Fin 2) (Fin 2) ℝ) :
    realMatrixToSU11 N = su11Matrix
      ((((N 0 0 + N 1 1) / 2 : ℝ) : ℂ) + (((N 0 1 - N 1 0) / 2 : ℝ) : ℂ) * Complex.I)
      ((((N 0 0 - N 1 1) / 2 : ℝ) : ℂ) + ((-(N 0 1 + N 1 0) / 2 : ℝ) : ℂ) * Complex.I) := by rfl

private lemma inv_eq_of_mul_eq_one {A B : Matrix (Fin 2) (Fin 2) ℂ} (h : A * B = 1) : A⁻¹ = B := by
  have hu := Matrix.isUnit_det_of_right_inverse h
  rw [← one_mul B, ← Matrix.nonsing_inv_mul _ hu, Matrix.mul_assoc, h, mul_one]

/-- Cayley conjugation matrix $C = \begin{pmatrix} 1 & 1 \\ i & -i \end{pmatrix}$
(`prlv1.tex:203–207`). -/
noncomputable def cayleyConjMatrix : Matrix (Fin 2) (Fin 2) ℂ := !![1, 1; Complex.I, -Complex.I]

lemma cayleyConjMatrix_def : cayleyConjMatrix = !![1, 1; Complex.I, -Complex.I] := by rfl

lemma cayleyConjMatrix_inv :
    cayleyConjMatrix⁻¹ = (1 / 2 : ℂ) • !![1, -Complex.I; 1, Complex.I] := by
  apply inv_eq_of_mul_eq_one
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [cayleyConjMatrix_def, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf
  rw [Complex.I_sq]; norm_num

/-- Conjugation by `cayleyConjMatrix` maps $M \in \mathrm{SU}(1,1)$ to
`(su11ToRealMatrix M).map Complex.ofReal`. -/
theorem IsSU11.cayleyConjMatrix_mul_eq {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : IsSU11 M) :
    cayleyConjMatrix * M * cayleyConjMatrix⁻¹ = (su11ToRealMatrix M).map Complex.ofReal := by
  rw [cayleyConjMatrix_inv, cayleyConjMatrix_def, su11ToRealMatrix_def]
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Matrix.map_apply, Fin.zero_eta, Fin.mk_one, Fin.isValue,
      hM.one_zero, hM.one_one]
     apply Complex.ext <;>
       simp only [Complex.star_def, Complex.add_re, Complex.add_im, Complex.mul_re,
         Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.div_re, Complex.div_im,
         Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
         Complex.I_im, Complex.re_ofNat, Complex.im_ofNat, Complex.normSq_ofNat, Complex.one_re,
         Complex.one_im] <;>
       ring)

/-- `su11ToRealMatrix M` is the real part of `cayleyConjMatrix * M * cayleyConjMatrix⁻¹`. -/
theorem IsSU11.su11ToRealMatrix_eq_map_re {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : IsSU11 M) :
    su11ToRealMatrix M = (cayleyConjMatrix * M * cayleyConjMatrix⁻¹).map Complex.re := by
  rw [hM.cayleyConjMatrix_mul_eq, Matrix.map_map]; ext i j; simp

/-- For $M \in \mathrm{SU}(1,1)$, `su11ToRealMatrix M` is unimodular ($\det = 1$). -/
theorem su11ToRealMatrix_det {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : IsSU11 M) :
    (su11ToRealMatrix M).det = 1 := by
  have h := hM.norm_zero_zero_sq_sub_norm_zero_one_sq
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at h
  rw [su11ToRealMatrix_def, det_fin_two_of]; linarith

/-- The trace of `su11ToRealMatrix M` equals the real trace of $M \in \mathrm{SU}(1,1)$. -/
theorem su11ToRealMatrix_trace {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : IsSU11 M) :
    (su11ToRealMatrix M).trace = (M.trace).re := by
  rw [su11ToRealMatrix_def, trace_fin_two_of, hM.re_trace_eq]; ring

/-- The map `su11ToRealMatrix` sends the identity matrix to `1`. -/
@[simp] theorem su11ToRealMatrix_one : su11ToRealMatrix 1 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [su11ToRealMatrix_def]

/-- The map `su11ToRealMatrix` is a multiplicative homomorphism on $\mathrm{SU}(1,1)$. -/
theorem su11ToRealMatrix_mul {M₁ M₂ : Matrix (Fin 2) (Fin 2) ℂ}
    (h₁ : IsSU11 M₁) (h₂ : IsSU11 M₂) :
    su11ToRealMatrix (M₁ * M₂) = su11ToRealMatrix M₁ * su11ToRealMatrix M₂ := by
  have hinv : cayleyConjMatrix⁻¹ * cayleyConjMatrix = 1 := by
    rw [cayleyConjMatrix_inv, cayleyConjMatrix_def]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;> simp [Complex.I_sq] <;> ring
  have hC : cayleyConjMatrix * (M₁ * M₂) * cayleyConjMatrix⁻¹ =
      (cayleyConjMatrix * M₁ * cayleyConjMatrix⁻¹) *
        (cayleyConjMatrix * M₂ * cayleyConjMatrix⁻¹) := by
    simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc cayleyConjMatrix⁻¹, hinv, one_mul]
  have hmap : (su11ToRealMatrix (M₁ * M₂)).map Complex.ofReal =
      (su11ToRealMatrix M₁ * su11ToRealMatrix M₂).map Complex.ofReal := by
    rw [← (h₁.mul h₂).cayleyConjMatrix_mul_eq, hC, h₁.cayleyConjMatrix_mul_eq,
      h₂.cayleyConjMatrix_mul_eq]
    ext i j; simp [Matrix.mul_apply, Fin.sum_univ_two]
  ext i j; exact Complex.ofReal_injective (congrFun (congrFun hmap i) j)

/-- `realMatrixToSU11` is a left inverse to `su11ToRealMatrix` on $\mathrm{SU}(1,1)$. -/
theorem realMatrixToSU11_su11ToRealMatrix {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : IsSU11 M) :
    realMatrixToSU11 (su11ToRealMatrix M) = M := by
  conv_rhs => rw [hM.eq_su11Matrix]
  rw [realMatrixToSU11_def, su11ToRealMatrix_def]; congr 1 <;> (apply Complex.ext <;> simp)

/-- For $M \in \mathrm{SU}(1,1)$, `(su11ToRealMatrix M).IsElliptic` holds iff `IsEllipticAction M`.
-/
theorem IsSU11.isElliptic_su11ToRealMatrix_iff {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : IsSU11 M) :
    (su11ToRealMatrix M).IsElliptic ↔ IsEllipticAction M := by
  rw [Matrix.IsElliptic, Matrix.discr_fin_two, su11ToRealMatrix_trace hM,
    su11ToRealMatrix_det hM, mul_one, sub_lt_zero, isEllipticAction_iff]

/-- For $M \in \mathrm{SU}(1,1)$, `(su11ToRealMatrix M).IsHyperbolic` holds iff
`IsHyperbolicAction M`. -/
theorem IsSU11.isHyperbolic_su11ToRealMatrix_iff {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : IsSU11 M) :
    (su11ToRealMatrix M).IsHyperbolic ↔ IsHyperbolicAction M := by
  rw [Matrix.IsHyperbolic, Matrix.discr_fin_two, su11ToRealMatrix_trace hM,
    su11ToRealMatrix_det hM, mul_one, sub_pos, isHyperbolicAction_iff]

/-- For $M \in \mathrm{SU}(1,1)$, `(su11ToRealMatrix M).IsParabolic` holds iff
`IsParabolicAction M` (`prlv1.tex:199–207`). -/
theorem IsSU11.isParabolic_su11ToRealMatrix_iff {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : IsSU11 M) :
    (su11ToRealMatrix M).IsParabolic ↔ IsParabolicAction M := by
  rw [Matrix.IsParabolic, Matrix.discr_fin_two, su11ToRealMatrix_trace hM,
    su11ToRealMatrix_det hM, mul_one, sub_eq_zero, isParabolicAction_iff]
  refine ⟨fun ⟨hns, htr⟩ => ⟨htr, fun hβ => hns ⟨(M 0 0).re, ?_⟩⟩,
    fun ⟨htr, hβ⟩ => ⟨fun ⟨a, ha⟩ => hβ ?_, htr⟩⟩
  · have hd := hM.traceDiscr_eq; rw [traceDiscr_apply, htr, sub_self, hβ, norm_zero] at hd
    have him : (M 0 0).im = 0 := by nlinarith
    ext i j; fin_cases i <;> fin_cases j <;> simp [su11ToRealMatrix_def, hβ, him]
  · have h00 := congrFun (congrFun ha 0) 0; have h11 := congrFun (congrFun ha 1) 1
    have h01 := congrFun (congrFun ha 0) 1; have h10 := congrFun (congrFun ha 1) 0
    simp [su11ToRealMatrix_def] at h00 h11 h01 h10; apply Complex.ext <;> simp <;> linarith

/-- The group $\mathrm{SU}(1,1)$ as a subgroup of $\mathrm{SL}(2,\mathbb{C})$ (`prlv1.tex:145–147`).
-/
def SU11 : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℂ) where
  carrier := {M | IsSU11 (M : Matrix (Fin 2) (Fin 2) ℂ)}
  mul_mem' h₁ h₂ := by simpa [Matrix.SpecialLinearGroup.coe_mul] using h₁.mul h₂
  one_mem' := by simpa [Matrix.SpecialLinearGroup.coe_one] using isSU11_one
  inv_mem' {M} hM := by
    have hinv : ((M⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
        (M : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ := by
      rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.inv_def, M.det_coe, Ring.inverse_one, one_smul]
    simpa [hinv] using hM.inv

@[simp] lemma mem_SU11_iff (M : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    M ∈ SU11 ↔ IsSU11 (M : Matrix (Fin 2) (Fin 2) ℂ) := by rfl

/-- If $\det N = 1$, then `realMatrixToSU11 N` belongs to $\mathrm{SU}(1,1)$ (`prlv1.tex:203–207`).
-/
theorem isSU11_realMatrixToSU11 {N : Matrix (Fin 2) (Fin 2) ℝ} (hN : N.det = 1) :
    IsSU11 (realMatrixToSU11 N) := by
  rw [realMatrixToSU11_def, isSU11_su11Matrix_iff]
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]
  rw [det_fin_two N] at hN; linarith

/-- `su11ToRealMatrix` is a left inverse to `realMatrixToSU11`. -/
theorem su11ToRealMatrix_realMatrixToSU11 (N : Matrix (Fin 2) (Fin 2) ℝ) :
    su11ToRealMatrix (realMatrixToSU11 N) = N := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [su11ToRealMatrix_def, realMatrixToSU11_def] <;> ring

/-- Canonical group isomorphism $\mathrm{SU}(1,1) \simeq \mathrm{SL}(2,\mathbb{R})$
(`prlv1.tex:203–207`). -/
noncomputable def su11EquivSL2R : SU11 ≃* Matrix.SpecialLinearGroup (Fin 2) ℝ where
  toFun M := ⟨su11ToRealMatrix (M : Matrix (Fin 2) (Fin 2) ℂ), su11ToRealMatrix_det M.2⟩
  invFun N := ⟨⟨realMatrixToSU11 (N : Matrix (Fin 2) (Fin 2) ℝ),
    (isSU11_realMatrixToSU11 N.det_coe).det_eq_one⟩, isSU11_realMatrixToSU11 N.det_coe⟩
  left_inv M := by ext i j; exact congrFun (congrFun (realMatrixToSU11_su11ToRealMatrix M.2) i) j
  right_inv N := by ext i j; exact congrFun (congrFun (su11ToRealMatrix_realMatrixToSU11 _) i) j
  map_mul' M₁ M₂ := by ext i j; exact congrFun (congrFun (su11ToRealMatrix_mul M₁.2 M₂.2) i) j

@[simp] lemma su11EquivSL2R_apply_coe (M : SU11) :
    (su11EquivSL2R M : Matrix (Fin 2) (Fin 2) ℝ) =
      su11ToRealMatrix (M : Matrix (Fin 2) (Fin 2) ℂ) := by rfl

@[simp] lemma su11EquivSL2R_symm_apply_coe (N : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
    ((su11EquivSL2R.symm N : SU11) : Matrix (Fin 2) (Fin 2) ℂ) =
      realMatrixToSU11 (N : Matrix (Fin 2) (Fin 2) ℝ) := by rfl

/-- Inverse Cayley transform $z \mapsto i\frac{1+z}{1-z}$ from `Complex.UnitDisc` to
`UpperHalfPlane` (`prlv1.tex:203–207`). -/
noncomputable def diskToUpperHalfPlane (z : Complex.UnitDisc) : UpperHalfPlane :=
  UpperHalfPlane.mk (Complex.I * (1 + (z : ℂ)) / (1 - (z : ℂ))) <|
    TauCeti.bijOn_I_mul_one_add_div_one_sub_ball.mapsTo <| by
      simpa [Metric.mem_ball, dist_zero_right] using z.norm_lt_one

@[simp] lemma coe_diskToUpperHalfPlane (z : Complex.UnitDisc) :
    (diskToUpperHalfPlane z : ℂ) = Complex.I * (1 + (z : ℂ)) / (1 - (z : ℂ)) := by rfl

/-- Cayley conjugation matrix $\begin{pmatrix} i & i \\ 1 & -1 \end{pmatrix}$ intertwining disk
and upper half-plane actions (`prlv1.tex:203–207`). -/
noncomputable def cayleyUpperHalfConjMatrix : Matrix (Fin 2) (Fin 2) ℂ :=
  !![Complex.I, Complex.I; 1, -1]

lemma cayleyUpperHalfConjMatrix_def :
    cayleyUpperHalfConjMatrix = !![Complex.I, Complex.I; 1, -1] := by rfl

lemma cayleyUpperHalfConjMatrix_inv :
    cayleyUpperHalfConjMatrix⁻¹ = (1 / 2 : ℂ) • !![-Complex.I, 1; -Complex.I, -1] := by
  apply inv_eq_of_mul_eq_one
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [cayleyUpperHalfConjMatrix_def, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf
  rw [Complex.I_sq]; norm_num

/-- $\mathrm{SL}(2,\mathbb{R})$ matrix $\mathrm{diag}(1,-1)\,\mathrm{su11ToRealMatrix}(M)\,
\mathrm{diag}(1,-1)$ acting on `UpperHalfPlane` (`prlv1.tex:203–207`). -/
noncomputable def su11ToUpperHalfPlaneSL2R (M : Matrix (Fin 2) (Fin 2) ℂ) (hM : IsSU11 M) :
    Matrix.SpecialLinearGroup (Fin 2) ℝ :=
  ⟨!![1, 0; 0, -1] * su11ToRealMatrix M * !![1, 0; 0, -1], by
    rw [det_mul, det_mul, su11ToRealMatrix_det hM]; simp [det_fin_two_of]⟩

lemma su11ToUpperHalfPlaneSL2R_coe (M : Matrix (Fin 2) (Fin 2) ℂ) (hM : IsSU11 M) :
    (su11ToUpperHalfPlaneSL2R M hM : Matrix (Fin 2) (Fin 2) ℝ) =
      !![1, 0; 0, -1] * su11ToRealMatrix M * !![1, 0; 0, -1] := by rfl

/-- Conjugation by `cayleyUpperHalfConjMatrix` equates $M \in \mathrm{SU}(1,1)$ with the
complexification of `su11ToUpperHalfPlaneSL2R M hM`. -/
theorem IsSU11.cayleyUpperHalfConj_eq {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : IsSU11 M) :
    cayleyUpperHalfConjMatrix * M * cayleyUpperHalfConjMatrix⁻¹ =
      (su11ToUpperHalfPlaneSL2R M hM : Matrix (Fin 2) (Fin 2) ℝ).map Complex.ofReal := by
  have hrel : cayleyUpperHalfConjMatrix = Complex.I • (etaMatrix * cayleyConjMatrix) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [cayleyUpperHalfConjMatrix_def, etaMatrix_def, cayleyConjMatrix_def]
  have hrelInv : cayleyUpperHalfConjMatrix⁻¹ = (-Complex.I) • (cayleyConjMatrix⁻¹ * etaMatrix) := by
    rw [cayleyUpperHalfConjMatrix_inv, cayleyConjMatrix_inv, etaMatrix_def]
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring_nf <;> rw [Complex.I_sq] <;> norm_num
  rw [hrelInv, hrel]; simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [neg_mul, Complex.I_mul_I, neg_neg, one_smul]
  have hassoc : etaMatrix * cayleyConjMatrix * M * (cayleyConjMatrix⁻¹ * etaMatrix) =
      etaMatrix * (cayleyConjMatrix * M * cayleyConjMatrix⁻¹) * etaMatrix := by
    simp [Matrix.mul_assoc]
  rw [hassoc, hM.cayleyConjMatrix_mul_eq, su11ToUpperHalfPlaneSL2R_coe]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [etaMatrix_def, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]

/-- Equivariance of `diskToUpperHalfPlane` between `transferFun` on `Complex.UnitDisc` and the
$\mathrm{SL}(2,\mathbb{R})$ Möbius action on `UpperHalfPlane` (`prlv1.tex:203–207`). -/
theorem IsSU11.diskToUpperHalfPlane_transferFun {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : IsSU11 M)
    (z : Complex.UnitDisc) :
    diskToUpperHalfPlane (Complex.UnitDisc.mk (transferFun M (z : ℂ))
      ((mem_openUnitDisk_iff _).mp (hM.transferFun_mem_openUnitDisk
        ((mem_openUnitDisk_iff _).mpr z.norm_lt_one)))) =
      su11ToUpperHalfPlaneSL2R M hM • diskToUpperHalfPlane z := by
  apply UpperHalfPlane.coe_injective
  rw [coe_diskToUpperHalfPlane, Complex.UnitDisc.coe_mk,
    UpperHalfPlane.coe_specialLinearGroup_apply, coe_diskToUpperHalfPlane]
  set N := (su11ToUpperHalfPlaneSL2R M hM : Matrix (Fin 2) (Fin 2) ℝ)
  have hKinv : cayleyUpperHalfConjMatrix⁻¹ * cayleyUpperHalfConjMatrix = 1 := by
    rw [cayleyUpperHalfConjMatrix_inv, cayleyUpperHalfConjMatrix_def]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;> rw [Complex.I_sq] <;> norm_num
  have hconj :
      cayleyUpperHalfConjMatrix * M = N.map Complex.ofReal * cayleyUpperHalfConjMatrix := by
    rw [← hM.cayleyUpperHalfConj_eq, Matrix.mul_assoc, Matrix.mul_assoc, hKinv, mul_one]
  have hdiv := congrArg (fun u : Fin 2 → ℂ => u 0 / u 1)
    (congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ => A.mulVec ![1, (z : ℂ)]) hconj)
  simp only [cayleyUpperHalfConjMatrix_def, Matrix.mulVec, Matrix.mul_apply, dotProduct,
    Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.map_apply,
    Matrix.of_apply] at hdiv
  have hden := hM.denom_ne_zero_of_norm_le_one (le_of_lt z.norm_lt_one)
  have h1z : 1 - (z : ℂ) ≠ 0 := sub_ne_zero.mpr z.coe_ne_one.symm
  rw [transferFun_def, mul_div_assoc', mul_div_assoc', div_add' _ _ _ h1z, div_add' _ _ _ h1z,
    div_div_div_cancel_right₀ h1z, one_add_div hden, one_sub_div hden, mul_div_assoc',
    div_div_div_cancel_right₀ hden]
  simp only [Algebra.algebraMap_self, RingHom.id_apply]; convert hdiv using 2 <;> simp <;> ring

end Papers.arxiv_0807_2619
