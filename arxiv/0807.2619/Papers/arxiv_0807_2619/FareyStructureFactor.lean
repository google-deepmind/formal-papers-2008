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

public import Papers.arxiv_0807_2619.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Farey Dual-Tree Word Recursion, Table I Invariance, and Normal-Form Words

This module formalizes the Farey dual-tree recursion, Table I invariants, zig-zag words, initial
barycenters, and alternating normal-form words from Barriuso, Monzón, Sánchez-Soto, and Costa,
*Escherlike quasiperiodic heterostructures* (`arXiv:0807.2619v1`, lines 284–397, Table I, Fig. 2,
Eqs. (8)–(9)):

1. Partial and total zig-zag words (Eq. (8), Fig. 3 caption), $\mathrm{SU}(1,1)$ invariance,
   free reduction `reduceWord`, and projective word inversion `wordInv`.
2. Table I matrix-state validity (`IsValidTableMatrixState`) and projective generator conjugation
   invariance (`IsTableGeneratorConjugate`) across every transition and along the zig-zag path.
3. Alternating normal-form words (Eq. (9)), reduced zig-zag words for $z_1, \ldots, z_5$, and
   exact closed forms for the initial barycenters $z_0, z_1, z_2, z_3, z_4$ of Fig. 2.

All results in this module are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_0807_2619

open Complex Matrix
open scoped Matrix ComplexConjugate

/-! ## 1. Table I Recursion, Zig-Zag Words (Eq. (8)), and Projective Reduction -/

/-- Exact partial word $z_0 \to z_1 : \mathsf{B}$ (`prlv1.tex:371`, Eq. (8)). -/
theorem zigZagStepWord_zero : zigZagStepWord 0 = [.B] := by decide
/-- Exact partial word $z_1 \to z_2 : \mathsf{B}\mathsf{A}^{-1}\mathsf{B}$ (`prlv1.tex:372–373`). -/
theorem zigZagStepWord_one : zigZagStepWord 1 = [.B, .AInv, .B] := by decide
/-- Exact partial word $z_2 \to z_3 : \mathsf{B}\mathsf{A}^{-1}\mathsf{B}$ (`prlv1.tex:374–375`). -/
theorem zigZagStepWord_two : zigZagStepWord 2 = [.B, .AInv, .B] := by decide
/-- Exact partial word $z_3 \to z_4$ (`prlv1.tex:376–378`, Eq. (8)). -/
theorem zigZagStepWord_three :
    zigZagStepWord 3 = [.B, .AInv, .AInv, .B, .A, .A, .B] := by decide
/-- Exact partial word $z_4 \to z_5$ (`prlv1.tex:379–381`, Eq. (8)). -/
theorem zigZagStepWord_four :
    zigZagStepWord 4 = [.B, .AInv, .AInv, .B, .A, .B, .A, .A, .B] := by decide
/-- Exact partial word $z_5 \to z_6$ along the zig-zag path (`prlv1.tex:364–385, 402–404`). -/
theorem zigZagStepWord_five :
    zigZagStepWord 5 = [.B, .AInv, .AInv, .B, .A, .B, .A, .A, .B] := by decide
/-- Exact partial word $z_6 \to z_7$ along the zig-zag path (`prlv1.tex:364–385, 402–404`). -/
theorem zigZagStepWord_six :
    zigZagStepWord 6 =
      [.B, .AInv, .AInv, .B, .A, .A, .B, .AInv, .AInv, .B, .A, .A, .B] := by decide
/-- Exact partial word $z_7 \to z_8$ along the zig-zag path (`prlv1.tex:364–385, 402–404`). -/
theorem zigZagStepWord_seven :
    zigZagStepWord 7 =
      [.B, .AInv, .AInv, .B, .A, .A, .B, .A, .B, .AInv, .AInv, .B, .A, .A, .B] := by decide
/-- Total concatenated word $z_0 \to z_5$ has $23$ letters (`prlv1.tex:368–385`, Eq. (8)). -/
theorem length_zigZagTotalWord_five : (zigZagTotalWord 5).length = 23 := by decide
/-- Total concatenated word $z_0 \to z_8$ has $60$ letters (`prlv1.tex:402–404`, Fig. 3). -/
theorem length_zigZagTotalWord_eight : (zigZagTotalWord 8).length = 60 := by decide

private lemma sqrt_three_ne_zero : (Real.sqrt 3 : ℂ) ≠ 0 := by
  exact_mod_cast Real.sqrt_ne_zero'.mpr (by norm_num)
private lemma sqrt_three_sq : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
  exact_mod_cast Real.sq_sqrt (by norm_num)
private lemma sqrt_three_pow_three : (Real.sqrt 3 : ℂ) ^ 3 = 3 * (Real.sqrt 3 : ℂ) := by
  rw [pow_succ, sqrt_three_sq]
private lemma fin3_cases (s : Fin 3) : s = 0 ∨ s = 1 ∨ s = 2 := by fin_cases s <;> simp

private lemma sign_mul {s₁ s₂ : ℂ} (h₁ : s₁ = 1 ∨ s₁ = -1) (h₂ : s₂ = 1 ∨ s₂ = -1) :
    s₁ * s₂ = 1 ∨ s₁ * s₂ = -1 := by rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;> simp
private lemma sign_neg {s : ℂ} (h : s = 1 ∨ s = -1) : -s = 1 ∨ -s = -1 := by
  rcases h with rfl | rfl <;> simp
private lemma sign_sq {s : ℂ} (h : s = 1 ∨ s = -1) : s * s = 1 := by
  rcases h with rfl | rfl <;> norm_num
private lemma isSU11_one : IsSU11 1 := by rw [isSU11_iff]; simp

private lemma IsSU11.mul {M N : Matrix (Fin 2) (Fin 2) ℂ} (hM : IsSU11 M) (hN : IsSU11 N) :
    IsSU11 (M * N) := by
  rcases (isSU11_iff M).mp hM with ⟨hM10, hM11, hMdet⟩
  rcases (isSU11_iff N).mp hN with ⟨hN10, hN11, hNdet⟩
  rw [isSU11_iff]; refine ⟨?_, ?_, by rw [det_mul, hMdet, hNdet, mul_one]⟩ <;>
    · rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Fin.sum_univ_two,
        hM10, hM11, hN10, hN11]; simp only [star_add, star_mul, star_star]; ring

private lemma IsSU11.pow {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : IsSU11 M) (n : ℕ) :
    IsSU11 (M ^ n) := by
  induction n with | zero => simpa using isSU11_one | succ _ ih => rw [pow_succ]; exact ih.mul hM

private lemma mul_inv_of_det_eq_one {M : Matrix (Fin 2) (Fin 2) ℂ} (hdet : M.det = 1) :
    M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M (hdet ▸ isUnit_one)

private lemma inv_mul_of_det_eq_one {M : Matrix (Fin 2) (Fin 2) ℂ} (hdet : M.det = 1) :
    M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M (hdet ▸ isUnit_one)

private lemma inv_eq_of_det_eq_one {M : Matrix (Fin 2) (Fin 2) ℂ} (hdet : M.det = 1) :
    M⁻¹ = !![M 1 1, -M 0 1; -M 1 0, M 0 0] := by
  rw [Matrix.inv_def, hdet, Ring.inverse_one, one_smul, adjugate_fin_two]

private lemma mul_inv_of_det_eq_one_rev {M N : Matrix (Fin 2) (Fin 2) ℂ}
    (hM : M.det = 1) (hN : N.det = 1) : (M * N)⁻¹ = N⁻¹ * M⁻¹ := by
  refine inv_eq_right_inv ?_
  calc (M * N) * (N⁻¹ * M⁻¹) = M * (N * N⁻¹) * M⁻¹ := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [mul_inv_of_det_eq_one hN, Matrix.mul_one, mul_inv_of_det_eq_one hM]

private lemma trace_inv_of_det_eq_one {M : Matrix (Fin 2) (Fin 2) ℂ} (hdet : M.det = 1) :
    M⁻¹.trace = M.trace := by
  rw [inv_eq_of_det_eq_one hdet, trace_fin_two, trace_fin_two]; simp [add_comm]

private lemma IsSU11.det_eq_one {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : IsSU11 M) : M.det = 1 :=
  ((isSU11_iff M).mp hM).2.2

private lemma IsSU11.inv {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : IsSU11 M) : IsSU11 M⁻¹ := by
  rcases (isSU11_iff M).mp hM with ⟨h10, h11, hdet⟩
  rw [isSU11_iff, inv_eq_of_det_eq_one hdet]; refine ⟨by simp [h10], by simp [h11], ?_⟩
  rw [det_fin_two] at hdet ⊢; simp; linear_combination hdet

private lemma IsSU11.zpow {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : IsSU11 M) (k : ℤ) :
    IsSU11 (matrixZPow M k) := by
  rw [matrixZPow_def]; split_ifs
  · exact hM.pow k.toNat
  · exact hM.inv.pow (-k).toNat

private lemma IsSU11.smul_sign {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : IsSU11 M)
    {s : ℂ} (hs : s = 1 ∨ s = -1) : IsSU11 (s • M) := by
  rcases hs with rfl | rfl
  · simpa using hM
  · rcases (isSU11_iff M).mp hM with ⟨h10, h11, hdet⟩
    rw [neg_one_smul, isSU11_iff]; refine ⟨by simp [h10], by simp [h11], ?_⟩
    rw [det_neg, Fintype.card_fin]; simpa using hdet

private lemma isSU11_matrixA : IsSU11 matrixA := by
  rw [isSU11_iff]; refine ⟨by simp, by simp; ring, ?_⟩
  rw [det_fin_two, matrixA_apply_zero_zero, matrixA_apply_zero_one, matrixA_apply_one_zero,
    matrixA_apply_one_one]
  field_simp [sqrt_three_ne_zero]; ring_nf; simp [I_sq, sqrt_three_sq]

private lemma isSU11_matrixB : IsSU11 matrixB := by
  rw [isSU11_iff]; refine ⟨by simp, by simp, ?_⟩
  rw [det_fin_two, matrixB_apply_zero_zero, matrixB_apply_zero_one, matrixB_apply_one_zero,
    matrixB_apply_one_one]
  field_simp [sqrt_three_ne_zero]; ring_nf; simp [I_sq, sqrt_three_sq]; norm_num

private lemma matrixB_sq : matrixB ^ 2 = -1 := by
  ext i j; rw [sq, Matrix.mul_apply, Fin.sum_univ_two, Matrix.neg_apply, matrixB_def]
  fin_cases i <;> fin_cases j
  · dsimp; field_simp [sqrt_three_ne_zero]; ring_nf; simp [I_sq, sqrt_three_sq]; norm_num
  · dsimp; field_simp [sqrt_three_ne_zero]; ring_nf; simp [sqrt_three_sq]
  · dsimp; field_simp [sqrt_three_ne_zero]; ring_nf; simp [sqrt_three_sq]
  · dsimp; field_simp [sqrt_three_ne_zero]; ring_nf; simp [I_sq, sqrt_three_sq]; norm_num

private lemma matrixB_inv_eq_neg : matrixB⁻¹ = -matrixB := by
  refine inv_eq_right_inv ?_; rw [Matrix.mul_neg, ← sq, matrixB_sq, neg_neg]

private lemma matrixA_inv_eq_toMatrix_AInv : matrixA⁻¹ = Letter.AInv.toMatrix := by
  rw [inv_eq_of_det_eq_one isSU11_matrixA.det_eq_one, Letter.toMatrix_AInv]
  ext i j; fin_cases i <;> fin_cases j <;> simp [neg_div]

private lemma letter_inv_toMatrix (l : Letter) :
    ∃ s : ℂ, (s = 1 ∨ s = -1) ∧ l.inv.toMatrix = s • l.toMatrix⁻¹ := by
  cases l with
  | B => exact ⟨-1, Or.inr rfl, by simp [matrixB_inv_eq_neg]⟩
  | A => exact ⟨1, Or.inl rfl, by simp [matrixA_inv_eq_toMatrix_AInv]⟩
  | AInv =>
    refine ⟨1, Or.inl rfl, ?_⟩
    simp only [Letter.inv_AInv, Letter.toMatrix_A, one_smul, ← matrixA_inv_eq_toMatrix_AInv]
    exact (inv_eq_right_inv (inv_mul_of_det_eq_one isSU11_matrixA.det_eq_one)).symm

/-- Every letter in $\{\mathsf{B}, \mathsf{A}, \mathsf{A}^{-1}\}$ maps into $\mathrm{SU}(1,1)$
(`prlv1.tex:262–288`, Eq. (7)). -/
theorem isSU11_letter_toMatrix (l : Letter) : IsSU11 l.toMatrix := by
  cases l with
  | B => simpa using isSU11_matrixB
  | A => simpa using isSU11_matrixA
  | AInv => rw [← matrixA_inv_eq_toMatrix_AInv]; exact isSU11_matrixA.inv

/-- Every word $W$ in $\{\mathsf{B}, \mathsf{A}, \mathsf{A}^{-1}\}$ has transfer matrix in
$\mathrm{SU}(1,1)$ (`prlv1.tex:147–149, 336–338`). -/
theorem isSU11_wordToMatrix (W : Word) : IsSU11 (wordToMatrix W) := by
  induction W with
  | nil => simpa using isSU11_one
  | cons l W ih => rw [wordToMatrix_cons]; exact (isSU11_letter_toMatrix l).mul ih

private lemma IsSU11.transferFun_zero_eq {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : IsSU11 M) :
    transferFun M 0 = star (M 0 1) / M 0 0 := by
  rcases (isSU11_iff M).mp hM with ⟨h10, _, _⟩; simp [transferFun_def, h10]

private lemma IsSU11.transferFun_zero_mem_openUnitDisk {M : Matrix (Fin 2) (Fin 2) ℂ}
    (hM : IsSU11 M) : transferFun M 0 ∈ openUnitDisk := by
  rcases (isSU11_iff M).mp hM with ⟨h10, h11, hdet⟩
  rw [hM.transferFun_zero_eq, mem_openUnitDisk_iff, norm_div, norm_star]
  have hnorm_det : ‖M 0 0‖ ^ 2 - ‖M 0 1‖ ^ 2 = 1 := by
    have h1 : (M 0 0 * star (M 0 0) - M 0 1 * star (M 0 1)).re = (1 : ℂ).re := by
      rw [← h10, ← h11, ← det_fin_two, hdet]
    simpa [Complex.mul_conj, Complex.normSq_eq_norm_sq, sq] using h1
  have h00_pos : 0 < ‖M 0 0‖ := by nlinarith [norm_nonneg (M 0 0), sq_nonneg ‖M 0 1‖]
  rw [div_lt_one h00_pos]; nlinarith [norm_nonneg (M 0 1), norm_nonneg (M 0 0)]

/-- The image of $z_0 = 0$ under `wordToMatrix W` equals $M_{01}^\ast / M_{00}$
(`prlv1.tex:294–298`, Fig. 2). -/
theorem wordToMatrix_transforms_origin_eq_reflection (W : Word) :
    transferFun (wordToMatrix W) 0 = star (wordToMatrix W 0 1) / wordToMatrix W 0 0 :=
  (isSU11_wordToMatrix W).transferFun_zero_eq

/-- The image of $z_0 = 0$ under `wordToMatrix W` lies in the open unit disk $\mathbb{D}$
(`prlv1.tex:294–298`, Fig. 2). -/
theorem wordToMatrix_transforms_origin_mem_openUnitDisk (W : Word) :
    transferFun (wordToMatrix W) 0 ∈ openUnitDisk :=
  (isSU11_wordToMatrix W).transferFun_zero_mem_openUnitDisk

private lemma cancels_toMatrix_mul {l₁ l₂ : Letter} (hc : l₁.cancels l₂ = true) :
    ∃ s : ℂ, (s = 1 ∨ s = -1) ∧ l₁.toMatrix * l₂.toMatrix = s • 1 := by
  cases l₁ <;> cases l₂ <;> simp [Letter.cancels_def] at hc
  · exact ⟨-1, Or.inr rfl, by simpa [sq] using matrixB_sq⟩
  · refine ⟨1, Or.inl rfl, ?_⟩
    simpa [← matrixA_inv_eq_toMatrix_AInv] using mul_inv_of_det_eq_one isSU11_matrixA.det_eq_one
  · refine ⟨1, Or.inl rfl, ?_⟩
    simpa [← matrixA_inv_eq_toMatrix_AInv] using inv_mul_of_det_eq_one isSU11_matrixA.det_eq_one

/-- Free reduction `reduceWord W` in
$\langle \mathsf{A}, \mathsf{B} \mid \mathsf{B}^2 = 1 \rangle$ preserves `wordToMatrix` up to
$s \in \{1, -1\}$ (`prlv1.tex:284–288, 308–323`). -/
theorem wordToMatrix_reduceWord (W : Word) :
    ∃ s : ℂ, (s = 1 ∨ s = -1) ∧ wordToMatrix (reduceWord W) = s • wordToMatrix W := by
  induction W with
  | nil => exact ⟨1, Or.inl rfl, by rw [reduceWord_nil, wordToMatrix_nil, one_smul]⟩
  | cons l W ih =>
    rcases ih with ⟨s, hs, hW⟩; rw [reduceWord_cons]
    cases hacc : reduceWord W with
    | nil =>
      dsimp only; rw [hacc, wordToMatrix_nil] at hW; refine ⟨s, hs, ?_⟩
      calc wordToMatrix [l] = l.toMatrix * 1 := by rw [wordToMatrix_singleton, mul_one]
        _ = s • wordToMatrix (l :: W) := by rw [hW, wordToMatrix_cons, mul_smul_comm]
    | cons h t =>
      dsimp only; rw [hacc, wordToMatrix_cons] at hW; split_ifs with hc
      · rcases cancels_toMatrix_mul hc with ⟨s₀, hs₀, hmul⟩
        refine ⟨s₀ * s, sign_mul hs₀ hs, ?_⟩; rw [wordToMatrix_cons]
        calc wordToMatrix t = (s₀ * s₀) • wordToMatrix t := by rw [sign_sq hs₀, one_smul]
          _ = s₀ • ((s₀ • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * wordToMatrix t) := by
            rw [← smul_smul, Matrix.smul_mul, Matrix.one_mul]
          _ = (s₀ * s) • (l.toMatrix * wordToMatrix W) := by
            rw [← hmul, Matrix.mul_assoc, hW, mul_smul_comm, smul_smul]
      · exact ⟨s, hs, by
          rw [wordToMatrix_cons, wordToMatrix_cons, wordToMatrix_cons, hW, mul_smul_comm]⟩

/-- Free word reduction `reduceWord W` induces the same Möbius action `transferFun` on
$\mathbb{C}$ (`prlv1.tex:284–288`). -/
theorem transferFun_wordToMatrix_reduceWord (W : Word) (z : ℂ) :
    transferFun (wordToMatrix (reduceWord W)) z = transferFun (wordToMatrix W) z := by
  rcases wordToMatrix_reduceWord W with ⟨s, hs, hM⟩
  have hs0 : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  rw [hM, transferFun_def, transferFun_def]
  simp only [Matrix.smul_apply, smul_eq_mul, mul_assoc, ← mul_add, mul_div_mul_left _ _ hs0]

/-- Word inversion `wordInv W` represents the inverse transfer matrix $W^{-1}$ up to a
projective sign $s \in \{1, -1\}$ (`prlv1.tex:284–288`). -/
theorem wordToMatrix_wordInv (W : Word) :
    ∃ s : ℂ, (s = 1 ∨ s = -1) ∧ wordToMatrix (wordInv W) = s • (wordToMatrix W)⁻¹ := by
  induction W with
  | nil => exact ⟨1, Or.inl rfl, by simp⟩
  | cons l W ih =>
    rcases ih with ⟨sW, hsW, hW⟩; rcases letter_inv_toMatrix l with ⟨sl, hsl, hl⟩
    have hcons : wordInv (l :: W) = wordInv W ++ [l.inv] := by simpa using wordInv_append [l] W
    refine ⟨sW * sl, sign_mul hsW hsl, ?_⟩
    rw [hcons, wordToMatrix_append, wordToMatrix_singleton, hW, hl, wordToMatrix_cons,
      mul_inv_of_det_eq_one_rev (isSU11_letter_toMatrix l).det_eq_one
        (isSU11_wordToMatrix W).det_eq_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul]

/-! ## 2. Table I Soundness and Generator Conjugation Invariance -/

/-- Structural invariant for the matrix state $(\mathsf{A}_n, \mathsf{B}_n)$ in Table I: both
generators belong to $\mathrm{SU}(1,1)$, $\mathsf{B}_n^2 = -I$, $\mathrm{Tr}(\mathsf{B}_n) = 0$,
and $[\mathrm{Tr}(\mathsf{A}_n)]^2 = 4$ (`prlv1.tex:302–324, 351–362`, Table I). -/
def IsValidTableMatrixState (st : TableMatrixState) : Prop :=
  IsSU11 st.matA ∧ IsSU11 st.matB ∧ st.matB ^ 2 = -1 ∧
    (st.matB.trace).re = 0 ∧ (st.matA.trace).re ^ 2 = 4

@[simp] lemma isValidTableMatrixState_iff (st : TableMatrixState) :
    IsValidTableMatrixState st ↔
      IsSU11 st.matA ∧ IsSU11 st.matB ∧ st.matB ^ 2 = -1 ∧
        (st.matB.trace).re = 0 ∧ (st.matA.trace).re ^ 2 = 4 := by rfl

/-- The initial Table I matrix state $(\mathsf{A}_0, \mathsf{B}_0) = (\mathsf{A}, \mathsf{B})$
satisfies `IsValidTableMatrixState` (`prlv1.tex:359–361`). -/
theorem isValidTableMatrixState_init : IsValidTableMatrixState initTableMatrixState := by
  rw [initTableMatrixState_def]
  refine ⟨isSU11_matrixA, isSU11_matrixB, matrixB_sq, by simp [trace_fin_two, matrixB_def], ?_⟩
  simp [trace_fin_two, matrixA_def]; norm_num

/-- Matrix state $(\mathsf{A}_n, \mathsf{B}_n)$ associated to a Table I word state
(`prlv1.tex:308–323`, Table I). -/
noncomputable def TableWordState.toMatrixState (st : TableWordState) : TableMatrixState :=
  { color := st.color, matA := wordToMatrix st.wordA, matB := wordToMatrix st.wordB }

lemma TableWordState.toMatrixState_def (st : TableWordState) :
    st.toMatrixState =
      { color := st.color, matA := wordToMatrix st.wordA, matB := wordToMatrix st.wordB } := by
  rw [TableWordState.toMatrixState]

@[simp] lemma TableWordState.toMatrixState_color (st : TableWordState) :
    st.toMatrixState.color = st.color := by rw [TableWordState.toMatrixState_def]
@[simp] lemma TableWordState.toMatrixState_matA (st : TableWordState) :
    st.toMatrixState.matA = wordToMatrix st.wordA := by rw [TableWordState.toMatrixState_def]
@[simp] lemma TableWordState.toMatrixState_matB (st : TableWordState) :
    st.toMatrixState.matB = wordToMatrix st.wordB := by rw [TableWordState.toMatrixState_def]
@[simp] lemma TableWordState.toMatrixState_init :
    initTableWordState.toMatrixState = initTableMatrixState := by
  rw [TableWordState.toMatrixState_def, initTableWordState_def, initTableMatrixState_def]; simp

/-- Every partial transition word `tableTransWord st side` maps into $\mathrm{SU}(1,1)$
(`prlv1.tex:308–323`, Table I). -/
theorem isSU11_wordToMatrix_tableTransWord (st : TableWordState) (side : Fin 3) :
    IsSU11 (wordToMatrix (tableTransWord st side)) :=
  isSU11_wordToMatrix (tableTransWord st side)

private lemma IsValidTableMatrixState.smul_sign {st st' : TableMatrixState}
    (hst : IsValidTableMatrixState st) {sA sB : ℂ}
    (hsA : sA = 1 ∨ sA = -1) (hsB : sB = 1 ∨ sB = -1)
    (hA : st'.matA = sA • st.matA) (hB : st'.matB = sB • st.matB) :
    IsValidTableMatrixState st' := by
  rcases (isValidTableMatrixState_iff st).mp hst with ⟨hMA, hMB, hBsq, hBtr, hAtr⟩
  rw [isValidTableMatrixState_iff, hA, hB]
  refine ⟨hMA.smul_sign hsA, hMB.smul_sign hsB, ?_, ?_, ?_⟩
  · rw [sq, Matrix.smul_mul, Matrix.mul_smul, smul_smul, sign_sq hsB, one_smul, ← sq, hBsq]
  · rcases hsB with rfl | rfl <;> simp [hBtr]
  · rcases hsA with rfl | rfl <;> simp [hAtr]

private lemma conj_sq_eq_neg_one {P Q B : Matrix (Fin 2) (Fin 2) ℂ}
    (hPQ : P * Q = 1) (hQP : Q * P = 1) (hB : B ^ 2 = -1) : (P * B * Q) ^ 2 = -1 := by
  calc (P * B * Q) ^ 2 = P * (B * ((Q * P) * B)) * Q := by simp only [sq, Matrix.mul_assoc]
    _ = P * (B ^ 2) * Q := by rw [hQP, Matrix.one_mul, sq, Matrix.mul_assoc]
    _ = -1 := by rw [hB, Matrix.mul_neg, Matrix.mul_one, Matrix.neg_mul, hPQ]

private lemma conj_trace_eq {P Q X : Matrix (Fin 2) (Fin 2) ℂ} (hQP : Q * P = 1) :
    (P * X * Q).trace = X.trace := by
  rw [Matrix.trace_mul_comm (P * X) Q, ← Matrix.mul_assoc, hQP, Matrix.one_mul]

/-- Every step of the Table I matrix recursion preserves `IsValidTableMatrixState`
(`prlv1.tex:308–323`, Table I). -/
theorem IsValidTableMatrixState.tableNextMatrixState {st : TableMatrixState}
    (hst : IsValidTableMatrixState st) (side : Fin 3) :
    IsValidTableMatrixState (tableNextMatrixState st side) := by
  rcases (isValidTableMatrixState_iff st).mp hst with ⟨hA, hB, hBsq, hBtr, hAtr⟩
  have hAPQ := mul_inv_of_det_eq_one hA.det_eq_one
  have hAQP := inv_mul_of_det_eq_one hA.det_eq_one
  have hAtr_inv : (st.matA⁻¹.trace).re ^ 2 = 4 := by
    rw [trace_inv_of_det_eq_one hA.det_eq_one, hAtr]
  have hBtr_neg : ∀ X : Matrix (Fin 2) (Fin 2) ℂ,
      ((st.matB * X * st.matB).trace).re ^ 2 = (X.trace).re ^ 2 := fun X => by
    rw [Matrix.trace_mul_comm (st.matB * X) st.matB, ← Matrix.mul_assoc, ← sq, hBsq,
      Matrix.neg_mul, Matrix.one_mul, Matrix.trace_neg, Complex.neg_re, neg_sq]
  cases hc : st.color <;> rcases fin3_cases side with rfl | rfl | rfl
  · rw [tableNextMatrixState_red_zero st hc, isValidTableMatrixState_iff]
    exact ⟨(hB.mul hA).mul hB, hB, hBsq, hBtr, by dsimp; rw [hBtr_neg st.matA, hAtr]⟩
  · rw [tableNextMatrixState_red_one st hc, isValidTableMatrixState_iff]
    exact ⟨hA, (hA.mul hB).mul hA.inv, conj_sq_eq_neg_one hAPQ hAQP hBsq,
      by dsimp; rw [conj_trace_eq hAQP, hBtr], hAtr⟩
  · rw [tableNextMatrixState_red_two st hc, isValidTableMatrixState_iff]
    exact ⟨hA.inv, (hA.inv.mul hB).mul hA, conj_sq_eq_neg_one hAQP hAPQ hBsq,
      by dsimp; rw [conj_trace_eq hAPQ, hBtr], hAtr_inv⟩
  · rw [tableNextMatrixState_yellow_zero st hc, isValidTableMatrixState_iff]
    exact ⟨(hB.mul hA.inv).mul hB, hB, hBsq, hBtr, by dsimp; rw [hBtr_neg st.matA⁻¹, hAtr_inv]⟩
  · rw [tableNextMatrixState_yellow_one st hc, isValidTableMatrixState_iff]
    exact ⟨hA, (hA.inv.mul hB).mul hA, conj_sq_eq_neg_one hAQP hAPQ hBsq,
      by dsimp; rw [conj_trace_eq hAPQ, hBtr], hAtr⟩
  · rw [tableNextMatrixState_yellow_two st hc, isValidTableMatrixState_iff]
    exact ⟨hA.inv, (hA.mul hB).mul hA.inv, conj_sq_eq_neg_one hAPQ hAQP hBsq,
      by dsimp; rw [conj_trace_eq hAQP, hBtr], hAtr_inv⟩

private lemma tableTransWord_eq (st : TableWordState) (side : Fin 3) :
    tableTransWord st side = match st.color, side.val with
      | .red, 0 => st.wordB | .red, 1 => st.wordA | .red, _ => wordInv st.wordA
      | .yellow, 0 => st.wordB | .yellow, 1 => wordInv st.wordA | .yellow, _ => st.wordA := by
  rcases st with ⟨_ | _, _, _⟩ <;> rcases fin3_cases side with rfl | rfl | rfl <;> rfl

private lemma tableNextWordState_eq (st : TableWordState) (side : Fin 3) :
    tableNextWordState st side = match st.color, side.val with
      | .red, 0 => ⟨.yellow, reduceWord (st.wordB ++ st.wordA ++ st.wordB), st.wordB⟩
      | .red, 1 => ⟨.yellow, st.wordA, reduceWord (st.wordA ++ st.wordB ++ wordInv st.wordA)⟩
      | .red, _ =>
          ⟨.yellow, wordInv st.wordA, reduceWord (wordInv st.wordA ++ st.wordB ++ st.wordA)⟩
      | .yellow, 0 => ⟨.red, reduceWord (st.wordB ++ wordInv st.wordA ++ st.wordB), st.wordB⟩
      | .yellow, 1 => ⟨.red, st.wordA, reduceWord (wordInv st.wordA ++ st.wordB ++ st.wordA)⟩
      | .yellow, _ =>
          ⟨.red, wordInv st.wordA, reduceWord (st.wordA ++ st.wordB ++ wordInv st.wordA)⟩ := by
  rcases st with ⟨_ | _, _, _⟩ <;> rcases fin3_cases side with rfl | rfl | rfl <;> rfl

private lemma zigZagStepWord_eq (n : ℕ) :
    zigZagStepWord n = tableTransWord (zigZagWordState n) (zigZagSide n) := rfl

/-- The partial transition word `tableTransWord st side` agrees with
`tableTransMatrix st.toMatrixState side` up to a projective sign `±1`
(`prlv1.tex:308–323`, Table I). -/
theorem wordToMatrix_tableTransWord_proj (st : TableWordState) (side : Fin 3) :
    ∃ s : ℂ, (s = 1 ∨ s = -1) ∧
      wordToMatrix (tableTransWord st side) = s • tableTransMatrix st.toMatrixState side := by
  rcases wordToMatrix_wordInv st.wordA with ⟨sw, hsw, hw⟩; rw [tableTransWord_eq]
  cases hc : st.color <;> rcases fin3_cases side with rfl | rfl | rfl
  · exact ⟨1, Or.inl rfl, by simp [hc]⟩
  · exact ⟨1, Or.inl rfl, by simp [hc]⟩
  · exact ⟨sw, hsw, by simp [hc, hw]⟩
  · exact ⟨1, Or.inl rfl, by simp [hc]⟩
  · exact ⟨sw, hsw, by simp [hc, hw]⟩
  · exact ⟨1, Or.inl rfl, by simp [hc]⟩

/-- Single step of `tableNextWordState` agrees with `tableNextMatrixState` up to projective signs
`±1` on `matA` and `matB` (`prlv1.tex:308–323`, Table I). -/
theorem tableNextWordState_toMatrixState_proj (st : TableWordState) (side : Fin 3) :
    (tableNextWordState st side).toMatrixState.color =
      (tableNextMatrixState st.toMatrixState side).color ∧
    ∃ sA sB : ℂ, (sA = 1 ∨ sA = -1) ∧ (sB = 1 ∨ sB = -1) ∧
      wordToMatrix (tableNextWordState st side).wordA =
        sA • (tableNextMatrixState st.toMatrixState side).matA ∧
      wordToMatrix (tableNextWordState st side).wordB =
        sB • (tableNextMatrixState st.toMatrixState side).matB := by
  rcases wordToMatrix_wordInv st.wordA with ⟨sw, hsw, hw⟩; rw [tableNextWordState_eq]
  have hL : ∃ sr : ℂ, (sr = 1 ∨ sr = -1) ∧
      wordToMatrix (reduceWord (st.wordA ++ st.wordB ++ wordInv st.wordA)) =
        (sr * sw) •
          (wordToMatrix st.wordA * wordToMatrix st.wordB * (wordToMatrix st.wordA)⁻¹) := by
    rcases wordToMatrix_reduceWord (st.wordA ++ st.wordB ++ wordInv st.wordA) with ⟨sr, hsr, hr⟩
    exact ⟨sr, hsr, by simpa [wordToMatrix_append, hw, Matrix.mul_smul, smul_smul,
      Matrix.mul_assoc] using hr⟩
  have hR : ∃ sr : ℂ, (sr = 1 ∨ sr = -1) ∧
      wordToMatrix (reduceWord (wordInv st.wordA ++ st.wordB ++ st.wordA)) =
        (sr * sw) •
          ((wordToMatrix st.wordA)⁻¹ * wordToMatrix st.wordB * wordToMatrix st.wordA) := by
    rcases wordToMatrix_reduceWord (wordInv st.wordA ++ st.wordB ++ st.wordA) with ⟨sr, hsr, hr⟩
    exact ⟨sr, hsr, by simpa [wordToMatrix_append, hw, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Matrix.mul_assoc] using hr⟩
  cases hc : st.color <;> rcases fin3_cases side with rfl | rfl | rfl
  · rw [tableNextMatrixState_red_zero _ hc]
    rcases wordToMatrix_reduceWord (st.wordB ++ st.wordA ++ st.wordB) with ⟨sr, hsr, hr⟩
    exact ⟨by simp, sr, 1, hsr, Or.inl rfl,
      by simpa [wordToMatrix_append, Matrix.mul_assoc] using hr, by simp⟩
  · rw [tableNextMatrixState_red_one _ hc]; rcases hL with ⟨sr, hsr, hr⟩
    exact ⟨by simp, 1, sr * sw, Or.inl rfl, sign_mul hsr hsw, by simp, by simpa using hr⟩
  · rw [tableNextMatrixState_red_two _ hc]; rcases hR with ⟨sr, hsr, hr⟩
    exact ⟨by simp, sw, sr * sw, hsw, sign_mul hsr hsw, by simpa using hw, by simpa using hr⟩
  · rw [tableNextMatrixState_yellow_zero _ hc]
    rcases wordToMatrix_reduceWord (st.wordB ++ wordInv st.wordA ++ st.wordB) with ⟨sr, hsr, hr⟩
    exact ⟨by simp, sr * sw, 1, sign_mul hsr hsw, Or.inl rfl, by
      simpa [wordToMatrix_append, hw, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
        Matrix.mul_assoc] using hr, by simp⟩
  · rw [tableNextMatrixState_yellow_one _ hc]; rcases hR with ⟨sr, hsr, hr⟩
    exact ⟨by simp, 1, sr * sw, Or.inl rfl, sign_mul hsr hsw, by simp, by simpa using hr⟩
  · rw [tableNextMatrixState_yellow_two _ hc]; rcases hL with ⟨sr, hsr, hr⟩
    exact ⟨by simp, sw, sr * sw, hsw, sign_mul hsr hsw, by simpa using hw, by simpa using hr⟩

/-- Every Table I state along the zig-zag path satisfies `IsValidTableMatrixState`
(`prlv1.tex:302–324, 364–385`, Table I). -/
theorem isValidTableMatrixState_zigZag (n : ℕ) :
    IsValidTableMatrixState (zigZagWordState n).toMatrixState := by
  induction n with
  | zero =>
    rw [zigZagWordState_zero, TableWordState.toMatrixState_init]; exact isValidTableMatrixState_init
  | succ n ih =>
    rw [zigZagWordState_succ]; have hnext := ih.tableNextMatrixState (zigZagSide n)
    rcases tableNextWordState_toMatrixState_proj (zigZagWordState n) (zigZagSide n) with
      ⟨_, sA, sB, hsA, hsB, hA, hB⟩
    exact hnext.smul_sign hsA hsB hA hB

/-- Projective conjugation invariant for Table I generator states $(\mathsf{A}_n, \mathsf{B}_n)$:
$\mathsf{A}_n = s_A M \mathsf{A}^{\pm 1} M^{-1}$ and $\mathsf{B}_n = s_B M \mathsf{B} M^{-1}$ for
$s_A, s_B \in \{1, -1\}$ (`prlv1.tex:308–323, 351–362`, Table I). -/
def IsTableGeneratorConjugate (M : Matrix (Fin 2) (Fin 2) ℂ) (st : TableMatrixState) : Prop :=
  ∃ (sA sB : ℂ) (σ : Bool), (sA = 1 ∨ sA = -1) ∧ (sB = 1 ∨ sB = -1) ∧
    st.matA = sA • (M * (if σ then matrixA else matrixA⁻¹) * M⁻¹) ∧
    st.matB = sB • (M * matrixB * M⁻¹)

@[simp] lemma isTableGeneratorConjugate_iff (M : Matrix (Fin 2) (Fin 2) ℂ)
    (st : TableMatrixState) :
    IsTableGeneratorConjugate M st ↔
      ∃ (sA sB : ℂ) (σ : Bool), (sA = 1 ∨ sA = -1) ∧ (sB = 1 ∨ sB = -1) ∧
        st.matA = sA • (M * (if σ then matrixA else matrixA⁻¹) * M⁻¹) ∧
        st.matB = sB • (M * matrixB * M⁻¹) := by rfl

/-- The initial Table I matrix state at $z_0 = 0$ satisfies `IsTableGeneratorConjugate 1`
(`prlv1.tex:359–361`). -/
theorem isTableGeneratorConjugate_init : IsTableGeneratorConjugate 1 initTableMatrixState := by
  refine ⟨1, 1, true, Or.inl rfl, Or.inl rfl, ?_, ?_⟩ <;> simp

private lemma IsTableGeneratorConjugate.smul_left {M : Matrix (Fin 2) (Fin 2) ℂ}
    {st : TableMatrixState} (hdet : M.det = 1) (hconj : IsTableGeneratorConjugate M st)
    {s : ℂ} (hs : s = 1 ∨ s = -1) : IsTableGeneratorConjugate (s • M) st := by
  rcases hs with rfl | rfl
  · simpa using hconj
  · rcases hconj with ⟨sA, sB, σ, hsA, hsB, hA, hB⟩
    have hinv : (-M)⁻¹ = -M⁻¹ := by refine inv_eq_right_inv ?_; simp [mul_inv_of_det_eq_one hdet]
    refine ⟨sA, sB, σ, hsA, hsB, ?_, ?_⟩
    · cases σ <;> simp [hinv, hA]
    · simp [hinv, hB]

private lemma IsTableGeneratorConjugate.smul_state {M : Matrix (Fin 2) (Fin 2) ℂ}
    {st st' : TableMatrixState} (hconj : IsTableGeneratorConjugate M st)
    {sA' sB' : ℂ} (hsA' : sA' = 1 ∨ sA' = -1) (hsB' : sB' = 1 ∨ sB' = -1)
    (hA : st'.matA = sA' • st.matA) (hB : st'.matB = sB' • st.matB) :
    IsTableGeneratorConjugate M st' := by
  rcases hconj with ⟨sA, sB, σ, hsA, hsB, hstA, hstB⟩
  exact ⟨sA' * sA, sB' * sB, σ, sign_mul hsA' hsA, sign_mul hsB' hsB,
    by rw [hA, hstA, smul_smul], by rw [hB, hstB, smul_smul]⟩

private lemma conj_trans_conj {M X Y : Matrix (Fin 2) (Fin 2) ℂ}
    (hM_mul : M * M⁻¹ = 1) (hM_inv : M⁻¹ * M = 1) (hX_mul : X * X⁻¹ = 1)
    {s : ℂ} (hs : s = 1 ∨ s = -1) :
    ((s • (M * X * M⁻¹)) * M) * Y * ((s • (M * X * M⁻¹)) * M)⁻¹ =
      M * (X * Y * X⁻¹) * M⁻¹ := by
  have hTM : (s • (M * X * M⁻¹)) * M = s • (M * X) := by
    rw [Matrix.smul_mul, Matrix.mul_assoc (M * X), hM_inv, Matrix.mul_one]
  have hTMinv : (s • (M * X))⁻¹ = s • (X⁻¹ * M⁻¹) := by
    refine inv_eq_right_inv ?_
    rcases hs with rfl | rfl <;>
      · simp only [one_smul, neg_one_smul, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
        rw [Matrix.mul_assoc M X (X⁻¹ * M⁻¹), ← Matrix.mul_assoc X X⁻¹ M⁻¹, hX_mul,
          Matrix.one_mul, hM_mul]
  rw [hTM, hTMinv]; rcases hs with rfl | rfl <;> simp [Matrix.mul_assoc]

private lemma conj_triple {M X Y : Matrix (Fin 2) (Fin 2) ℂ} (hM_inv : M⁻¹ * M = 1)
    (s₁ s₂ s₃ : ℂ) :
    (s₁ • (M * X * M⁻¹)) * (s₂ • (M * Y * M⁻¹)) * (s₃ • (M * X⁻¹ * M⁻¹)) =
      (s₁ * s₂ * s₃) • (M * (X * Y * X⁻¹) * M⁻¹) := by
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  congr 1; · ring
  calc M * X * M⁻¹ * (M * Y * M⁻¹) * (M * X⁻¹ * M⁻¹)
      = M * (X * ((M⁻¹ * M) * Y * ((M⁻¹ * M) * X⁻¹))) * M⁻¹ := by simp only [Matrix.mul_assoc]
    _ = M * (X * Y * X⁻¹) * M⁻¹ := by
        rw [hM_inv, Matrix.one_mul, Matrix.one_mul]; simp only [Matrix.mul_assoc]

/-- Every step of the Table I matrix recursion preserves `IsTableGeneratorConjugate` when `M` is
updated on the left by `tableTransMatrix st side` (`prlv1.tex:308–323, 351–362`, Table I). -/
theorem IsTableGeneratorConjugate.tableNextMatrixState {M : Matrix (Fin 2) (Fin 2) ℂ}
    {st : TableMatrixState} (hM : IsSU11 M) (hconj : IsTableGeneratorConjugate M st)
    (side : Fin 3) :
    IsTableGeneratorConjugate (tableTransMatrix st side * M) (tableNextMatrixState st side) := by
  rcases hconj with ⟨sA, sB, σ, hsA, hsB, hstA, hstB⟩
  set A₀ := if σ then matrixA else matrixA⁻¹
  have hA₀_det : A₀.det = 1 := by
    cases σ <;> simp [A₀, isSU11_matrixA.det_eq_one, isSU11_matrixA.inv.det_eq_one]
  have hA₀_mul := mul_inv_of_det_eq_one hA₀_det
  have hA₀_inv := inv_mul_of_det_eq_one hA₀_det
  have hA₀_inv_inv : (A₀⁻¹)⁻¹ = A₀ := inv_eq_right_inv hA₀_inv
  have hA₀_inv_mul : A₀⁻¹ * (A₀⁻¹)⁻¹ = 1 := by rw [hA₀_inv_inv, hA₀_inv]
  have hA₀_neg : A₀⁻¹ = if !σ then matrixA else matrixA⁻¹ := by
    cases σ
    · simpa [A₀] using inv_eq_right_inv (inv_mul_of_det_eq_one isSU11_matrixA.det_eq_one)
    · simp [A₀]
  have hM_mul := mul_inv_of_det_eq_one hM.det_eq_one
  have hM_inv := inv_mul_of_det_eq_one hM.det_eq_one
  have hB_mul := mul_inv_of_det_eq_one isSU11_matrixB.det_eq_one
  have hstA_inv : st.matA⁻¹ = sA • (M * A₀⁻¹ * M⁻¹) := by
    refine inv_eq_right_inv ?_
    rw [hstA, Matrix.smul_mul, Matrix.mul_smul, smul_smul, sign_sq hsA, one_smul]
    calc M * A₀ * M⁻¹ * (M * A₀⁻¹ * M⁻¹)
        = M * (A₀ * ((M⁻¹ * M) * A₀⁻¹)) * M⁻¹ := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hM_inv, Matrix.one_mul, hA₀_mul, Matrix.mul_one, hM_mul]
  have hstepB0 : ∀ X : Matrix (Fin 2) (Fin 2) ℂ,
      (sB • (M * matrixB * M⁻¹)) * (sA • (M * X * M⁻¹)) * (sB • (M * matrixB * M⁻¹)) =
        (-sA) • (((sB • (M * matrixB * M⁻¹)) * M) * X *
          ((sB • (M * matrixB * M⁻¹)) * M)⁻¹) := fun X => by
    rw [conj_trans_conj hM_mul hM_inv hB_mul hsB]
    have hB2 : sB • (M * matrixB * M⁻¹) = (-sB) • (M * matrixB⁻¹ * M⁻¹) := by
      rw [matrixB_inv_eq_neg]; simp
    conv_lhs => rhs; rw [hB2]
    rw [conj_triple hM_inv, matrixB_inv_eq_neg]
    have hss : sB * sA * -sB = -sA := by rcases hsB with rfl | rfl <;> ring
    rw [hss]
  have hstepB : ∀ (X : Matrix (Fin 2) (Fin 2) ℂ), X * X⁻¹ = 1 →
      (sA • (M * X * M⁻¹)) * (sB • (M * matrixB * M⁻¹)) * (sA • (M * X⁻¹ * M⁻¹)) =
        sB • (((sA • (M * X * M⁻¹)) * M) * matrixB *
          ((sA • (M * X * M⁻¹)) * M)⁻¹) := fun X hX => by
    rw [conj_trans_conj hM_mul hM_inv hX hsA, conj_triple hM_inv,
      mul_right_comm sA sB sA, sign_sq hsA, one_mul]
  have hstepB_id : sB • (M * matrixB * M⁻¹) =
      sB • (((sB • (M * matrixB * M⁻¹)) * M) * matrixB *
        ((sB • (M * matrixB * M⁻¹)) * M)⁻¹) := by
    rw [conj_trans_conj hM_mul hM_inv hB_mul hsB, Matrix.mul_assoc matrixB, hB_mul, Matrix.mul_one]
  have hstepA_id : ∀ (X : Matrix (Fin 2) (Fin 2) ℂ), X * X⁻¹ = 1 →
      sA • (M * X * M⁻¹) = sA • (((sA • (M * X * M⁻¹)) * M) * X *
        ((sA • (M * X * M⁻¹)) * M)⁻¹) := fun X hX => by
    rw [conj_trans_conj hM_mul hM_inv hX hsA, Matrix.mul_assoc X X X⁻¹, hX, Matrix.mul_one]
  cases hc : st.color <;> rcases fin3_cases side with rfl | rfl | rfl
  · refine ⟨-sA, sB, σ, sign_neg hsA, hsB, ?_, ?_⟩ <;>
      rw [tableNextMatrixState_red_zero st hc, tableTransMatrix_red_zero st hc] <;> dsimp
    · rw [hstB, hstA]; exact hstepB0 A₀
    · rw [hstB]; exact hstepB_id
  · refine ⟨sA, sB, σ, hsA, hsB, ?_, ?_⟩ <;>
      rw [tableNextMatrixState_red_one st hc, tableTransMatrix_red_one st hc] <;> dsimp
    · rw [hstA]; exact hstepA_id A₀ hA₀_mul
    · rw [hstA_inv, hstA, hstB]; exact hstepB A₀ hA₀_mul
  · refine ⟨sA, sB, !σ, hsA, hsB, ?_, ?_⟩ <;>
      rw [tableNextMatrixState_red_two st hc, tableTransMatrix_red_two st hc] <;> dsimp
    · rw [← hA₀_neg, hstA_inv]; exact hstepA_id A₀⁻¹ hA₀_inv_mul
    · rw [hstA_inv, hstB, hstA]; simpa [hA₀_inv_inv] using hstepB A₀⁻¹ hA₀_inv_mul
  · refine ⟨-sA, sB, !σ, sign_neg hsA, hsB, ?_, ?_⟩ <;>
      rw [tableNextMatrixState_yellow_zero st hc, tableTransMatrix_yellow_zero st hc] <;> dsimp
    · rw [← hA₀_neg, hstB, hstA_inv]; exact hstepB0 A₀⁻¹
    · rw [hstB]; exact hstepB_id
  · refine ⟨sA, sB, σ, hsA, hsB, ?_, ?_⟩ <;>
      rw [tableNextMatrixState_yellow_one st hc, tableTransMatrix_yellow_one st hc] <;> dsimp
    · rw [hstA_inv, hstA, conj_trans_conj hM_mul hM_inv hA₀_inv_mul hsA,
        hA₀_inv_inv, hA₀_inv, Matrix.one_mul]
    · rw [hstA_inv, hstB, hstA]; simpa [hA₀_inv_inv] using hstepB A₀⁻¹ hA₀_inv_mul
  · refine ⟨sA, sB, !σ, hsA, hsB, ?_, ?_⟩ <;>
      rw [tableNextMatrixState_yellow_two st hc, tableTransMatrix_yellow_two st hc] <;> dsimp
    · rw [← hA₀_neg, hstA_inv, hstA, conj_trans_conj hM_mul hM_inv hA₀_mul hsA,
        hA₀_mul, Matrix.one_mul]
    · rw [hstA_inv, hstA, hstB]; exact hstepB A₀ hA₀_mul

/-- Along the zig-zag path of Fig. 2, every Table I state $(\mathsf{A}_n, \mathsf{B}_n)$ is
projectively conjugate to $(\mathsf{A}^{\pm 1}, \mathsf{B})$ by
`wordToMatrix (zigZagComposedWord n)` (`prlv1.tex:308–323, 351–385`, Table I). -/
theorem isTableGeneratorConjugate_zigZag (n : ℕ) :
    IsTableGeneratorConjugate (wordToMatrix (zigZagComposedWord n))
      (zigZagWordState n).toMatrixState := by
  induction n with
  | zero =>
    rw [zigZagComposedWord_zero, wordToMatrix_nil, zigZagWordState_zero,
      TableWordState.toMatrixState_init]; exact isTableGeneratorConjugate_init
  | succ n ih =>
    have hM := isSU11_wordToMatrix (zigZagComposedWord n)
    have hstep := ih.tableNextMatrixState hM (zigZagSide n)
    rcases (isValidTableMatrixState_iff (zigZagWordState n).toMatrixState).mp
      (isValidTableMatrixState_zigZag n) with ⟨hA, hB, _, _, _⟩
    have hTdet : (tableTransMatrix (zigZagWordState n).toMatrixState (zigZagSide n)).det = 1 := by
      cases hc : (zigZagWordState n).toMatrixState.color <;>
        rcases fin3_cases (zigZagSide n) with hside | hside | hside
      · rw [hside, tableTransMatrix_red_zero _ hc]; exact hB.det_eq_one
      · rw [hside, tableTransMatrix_red_one _ hc]; exact hA.det_eq_one
      · rw [hside, tableTransMatrix_red_two _ hc]; exact hA.inv.det_eq_one
      · rw [hside, tableTransMatrix_yellow_zero _ hc]; exact hB.det_eq_one
      · rw [hside, tableTransMatrix_yellow_one _ hc]; exact hA.inv.det_eq_one
      · rw [hside, tableTransMatrix_yellow_two _ hc]; exact hA.det_eq_one
    rcases wordToMatrix_tableTransWord_proj (zigZagWordState n) (zigZagSide n) with ⟨sT, hsT, hT⟩
    rcases tableNextWordState_toMatrixState_proj (zigZagWordState n) (zigZagSide n) with
      ⟨_, sA, sB, hsA, hsB, hmatA, hmatB⟩
    have hMnext : wordToMatrix (zigZagComposedWord (n + 1)) =
        sT • (tableTransMatrix (zigZagWordState n).toMatrixState (zigZagSide n) *
          wordToMatrix (zigZagComposedWord n)) := by
      rw [zigZagComposedWord_succ, wordToMatrix_append, zigZagStepWord_eq, hT, Matrix.smul_mul]
    rw [hMnext, zigZagWordState_succ]
    refine (hstep.smul_left ?_ hsT).smul_state hsA hsB hmatA hmatB
    rw [Matrix.det_mul, hTdet, hM.det_eq_one, mul_one]

/-! ## 3. Alternating Normal-Form Words (Eq. (9)) and Fig. 2 Barycenters -/

/-- The core product $\mathsf{A}^{k_1} \mathsf{B} \cdots \mathsf{B} \mathsf{A}^{k_r}$ in Eq. (9)
lies in $\mathrm{SU}(1,1)$ (`prlv1.tex:387–397`, Eq. (9)). -/
theorem isSU11_antoineCoreMatrix : ∀ ks : List ℤ, IsSU11 (antoineCoreMatrix ks)
  | [] => by simpa using isSU11_one
  | [k] => by simpa using isSU11_matrixA.zpow k
  | k :: k' :: rest => by
      rw [antoineCoreMatrix_cons_cons]
      exact ((isSU11_matrixA.zpow k).mul isSU11_matrixB).mul
        (isSU11_antoineCoreMatrix (k' :: rest))

/-- Every alternating normal-form matrix in Eq. (9) lies in $\mathrm{SU}(1,1)$
(`prlv1.tex:387–397`, Eq. (9)). -/
theorem isSU11_antoineWordMatrix (s₁ s₂ : Bool) (ks : List ℤ) :
    IsSU11 (antoineWordMatrix s₁ s₂ ks) := by
  rw [antoineWordMatrix_def]
  have hs₁ : IsSU11 (if s₁ then matrixB else 1) := by
    cases s₁ <;> simp [isSU11_one, isSU11_matrixB]
  have hs₂ : IsSU11 (if s₂ then matrixB else 1) := by
    cases s₂ <;> simp [isSU11_one, isSU11_matrixB]
  exact (hs₁.mul (isSU11_antoineCoreMatrix ks)).mul hs₂

/-- Every alternating normal-form matrix maps $z_0 = 0$ into `openUnitDisk`
(`prlv1.tex:294–298, 387–397`, Eq. (9)). -/
theorem antoineWordMatrix_transforms_origin_mem_openUnitDisk (s₁ s₂ : Bool) (ks : List ℤ) :
    transferFun (antoineWordMatrix s₁ s₂ ks) 0 ∈ openUnitDisk :=
  (isSU11_antoineWordMatrix s₁ s₂ ks).transferFun_zero_mem_openUnitDisk

/-- Every alternating normal-form matrix maps $z_0 = 0$ to $M_{01}^\ast / M_{00}$
(`prlv1.tex:294–298, 387–397`, Eq. (9)). -/
theorem antoineWordMatrix_transforms_origin_eq_reflection (s₁ s₂ : Bool) (ks : List ℤ) :
    transferFun (antoineWordMatrix s₁ s₂ ks) 0 =
      star (antoineWordMatrix s₁ s₂ ks 0 1) / antoineWordMatrix s₁ s₂ ks 0 0 :=
  (isSU11_antoineWordMatrix s₁ s₂ ks).transferFun_zero_eq

/-- Explicit word in $\{\mathsf{A}, \mathsf{A}^{-1}\}$ representing $\mathsf{A}^k$. -/
def intPowAWord (k : ℤ) : Word :=
  if 0 ≤ k then List.replicate k.toNat .A else List.replicate (-k).toNat .AInv

/-- Explicit word representing $\mathsf{A}^{k_1}\mathsf{B}\cdots\mathsf{B}\mathsf{A}^{k_r}$. -/
def antoineCoreWord : List ℤ → Word
  | [] => []
  | [k] => intPowAWord k
  | k :: k' :: rest => intPowAWord k ++ [.B] ++ antoineCoreWord (k' :: rest)

/-- Explicit word representing the alternating normal form of Eq. (9)
(`prlv1.tex:387–397`, Eq. (9)). -/
def antoineWord (s₁ s₂ : Bool) (ks : List ℤ) : Word :=
  (if s₁ then [.B] else []) ++ antoineCoreWord ks ++ (if s₂ then [.B] else [])

private lemma wordToMatrix_intPowAWord (k : ℤ) :
    wordToMatrix (intPowAWord k) = matrixZPow matrixA k := by
  rw [intPowAWord, matrixZPow_def]; split_ifs
  · simp [wordToMatrix_def]
  · simp [wordToMatrix_def, matrixA_inv_eq_toMatrix_AInv]

private lemma wordToMatrix_antoineCoreWord :
    ∀ ks : List ℤ, wordToMatrix (antoineCoreWord ks) = antoineCoreMatrix ks
  | [] => by simp [antoineCoreWord]
  | [k] => by simpa [antoineCoreWord] using wordToMatrix_intPowAWord k
  | k :: k' :: rest => by
      simp [antoineCoreWord, wordToMatrix_intPowAWord,
        wordToMatrix_antoineCoreWord (k' :: rest), Matrix.mul_assoc]

/-- The transfer matrix of `antoineWord s₁ s₂ ks` equals `antoineWordMatrix s₁ s₂ ks`
(`prlv1.tex:387–397`, Eq. (9)). -/
@[simp] theorem wordToMatrix_antoineWord (s₁ s₂ : Bool) (ks : List ℤ) :
    wordToMatrix (antoineWord s₁ s₂ ks) = antoineWordMatrix s₁ s₂ ks := by
  rw [antoineWord, antoineWordMatrix_def, wordToMatrix_append, wordToMatrix_append,
    wordToMatrix_antoineCoreWord]; cases s₁ <;> cases s₂ <;> simp

/-- Every alternating normal-form matrix in Eq. (9) is realized by an explicit word
(`prlv1.tex:387–397`, Eq. (9)). -/
theorem exists_word_wordToMatrix_eq_antoineWordMatrix (s₁ s₂ : Bool) (ks : List ℤ) :
    ∃ W : Word, wordToMatrix W = antoineWordMatrix s₁ s₂ ks :=
  ⟨antoineWord s₁ s₂ ks, wordToMatrix_antoineWord s₁ s₂ ks⟩

/-- Reduced composed word from $z_0$ to $z_1$ in Fig. 2 ($\mathsf{B}$). -/
theorem reduceWord_zigZagComposedWord_one : reduceWord (zigZagComposedWord 1) = [.B] := by decide
/-- Reduced composed word from $z_0$ to $z_2$ in Fig. 2 ($\mathsf{B}\mathsf{A}^{-1}$). -/
theorem reduceWord_zigZagComposedWord_two :
    reduceWord (zigZagComposedWord 2) = [.B, .AInv] := by decide
/-- Reduced composed word from $z_0$ to $z_3$ in Fig. 2 ($\mathsf{B}\mathsf{A}^{-2}$). -/
theorem reduceWord_zigZagComposedWord_three :
    reduceWord (zigZagComposedWord 3) = [.B, .AInv, .AInv] := by decide
/-- Reduced composed word from $z_0$ to $z_4$ in Fig. 2
($\mathsf{B}\mathsf{A}^{-2}\mathsf{B}$). -/
theorem reduceWord_zigZagComposedWord_four :
    reduceWord (zigZagComposedWord 4) = [.B, .AInv, .AInv, .B] := by decide
/-- Reduced composed word from $z_0$ to $z_5$ in Fig. 2
($\mathsf{B}\mathsf{A}^{-2}\mathsf{B}\mathsf{A}$). -/
theorem reduceWord_zigZagComposedWord_five :
    reduceWord (zigZagComposedWord 5) = [.B, .AInv, .AInv, .B, .A] := by decide

/-- Eq. (9) normal-form correspondence for $z_1$. -/
theorem reduceWord_zigZagComposedWord_eq_antoine_one :
    reduceWord (zigZagComposedWord 1) = antoineWord true false [] := by decide
/-- Eq. (9) normal-form correspondence for $z_2$. -/
theorem reduceWord_zigZagComposedWord_eq_antoine_two :
    reduceWord (zigZagComposedWord 2) = antoineWord true false [-1] := by decide
/-- Eq. (9) normal-form correspondence for $z_3$. -/
theorem reduceWord_zigZagComposedWord_eq_antoine_three :
    reduceWord (zigZagComposedWord 3) = antoineWord true false [-2] := by decide
/-- Eq. (9) normal-form correspondence for $z_4$. -/
theorem reduceWord_zigZagComposedWord_eq_antoine_four :
    reduceWord (zigZagComposedWord 4) = antoineWord true true [-2] := by decide
/-- Eq. (9) normal-form correspondence for $z_5$. -/
theorem reduceWord_zigZagComposedWord_eq_antoine_five :
    reduceWord (zigZagComposedWord 5) = antoineWord true false [-2, 1] := by decide

private lemma transferFun_zero_eq_of_mul_eq {M : Matrix (Fin 2) (Fin 2) ℂ} {w : ℂ}
    (h00 : M 0 0 ≠ 0) (heq : M 1 0 = w * M 0 0) : transferFun M 0 = w := by
  rw [transferFun_def, mul_zero, mul_zero, add_zero, add_zero, heq, mul_div_cancel_right₀ _ h00]

private lemma wordToMatrix_B_AInv :
    wordToMatrix [.B, .AInv] =
      !![1 + 2 * Complex.I / (Real.sqrt 3 : ℂ), -1 / (Real.sqrt 3 : ℂ) - Complex.I;
         -1 / (Real.sqrt 3 : ℂ) + Complex.I, 1 - 2 * Complex.I / (Real.sqrt 3 : ℂ)] := by
  rw [wordToMatrix_cons, wordToMatrix_singleton, Letter.toMatrix_B, matrixB_def,
    Letter.toMatrix_AInv]
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j
  · dsimp; field_simp [sqrt_three_ne_zero]; ring_nf; simp [I_sq, sqrt_three_sq]; ring
  · dsimp; field_simp [sqrt_three_ne_zero]; ring_nf; simp [sqrt_three_sq]
  · dsimp; field_simp [sqrt_three_ne_zero]; ring_nf; simp [sqrt_three_sq]; ring
  · dsimp; field_simp [sqrt_three_ne_zero]; ring_nf; simp [I_sq, sqrt_three_sq]; ring

private lemma wordToMatrix_B_AInv_AInv :
    wordToMatrix [.B, .AInv, .AInv] =
      !![2 + 2 * Complex.I / (Real.sqrt 3 : ℂ), -1 / (Real.sqrt 3 : ℂ) - 2 * Complex.I;
         -1 / (Real.sqrt 3 : ℂ) + 2 * Complex.I, 2 - 2 * Complex.I / (Real.sqrt 3 : ℂ)] := by
  rw [show ([.B, .AInv, .AInv] : Word) = [.B, .AInv] ++ [.AInv] from rfl, wordToMatrix_append,
    wordToMatrix_singleton, wordToMatrix_B_AInv, Letter.toMatrix_AInv]
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;>
    · dsimp; field_simp [sqrt_three_ne_zero]; ring_nf; simp [I_sq, sqrt_three_sq]; ring

private lemma wordToMatrix_B_AInv_AInv_B :
    wordToMatrix [.B, .AInv, .AInv, .B] =
      !![-1 + 2 * (Real.sqrt 3 : ℂ) * Complex.I, -2 * (Real.sqrt 3 : ℂ);
         -2 * (Real.sqrt 3 : ℂ), -1 - 2 * (Real.sqrt 3 : ℂ) * Complex.I] := by
  rw [show ([.B, .AInv, .AInv, .B] : Word) = [.B, .AInv, .AInv] ++ [.B] from rfl,
    wordToMatrix_append, wordToMatrix_singleton, wordToMatrix_B_AInv_AInv, Letter.toMatrix_B,
    matrixB_def]
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;>
    · dsimp; field_simp [sqrt_three_ne_zero]; ring_nf
      simp [I_sq, sqrt_three_sq, sqrt_three_pow_three]; ring

/-- Exact Fig. 2 origin barycenter $z_0 = 0$ (`prlv1.tex:359–361`, Fig. 2). -/
theorem transferFun_zigZagComposedWord_zero :
    transferFun (wordToMatrix (zigZagComposedWord 0)) 0 = 0 := by simp [transferFun_def]

/-- Exact Fig. 2 barycenter $z_1 = i/2$ (`prlv1.tex:371`, Fig. 2). -/
theorem transferFun_zigZagComposedWord_one :
    transferFun (wordToMatrix (zigZagComposedWord 1)) 0 = Complex.I / 2 := by
  rw [← transferFun_wordToMatrix_reduceWord (zigZagComposedWord 1) 0,
    reduceWord_zigZagComposedWord_one, wordToMatrix_singleton, Letter.toMatrix_B]
  refine transferFun_zero_eq_of_mul_eq ?_ ?_
  · rw [matrixB_apply_zero_zero]; intro h0; have him := congrArg Complex.im h0; simp at him
  · rw [matrixB_apply_one_zero, matrixB_apply_zero_zero]
    field_simp [sqrt_three_ne_zero]; simp [I_sq]

/-- Exact Fig. 2 barycenter $z_2 = (\sqrt{3} + 5i)/7$ (`prlv1.tex:372–373`, Fig. 2). -/
theorem transferFun_zigZagComposedWord_two :
    transferFun (wordToMatrix (zigZagComposedWord 2)) 0 =
      ((Real.sqrt 3 : ℂ) + 5 * Complex.I) / 7 := by
  rw [← transferFun_wordToMatrix_reduceWord (zigZagComposedWord 2) 0,
    reduceWord_zigZagComposedWord_two, wordToMatrix_B_AInv]
  refine transferFun_zero_eq_of_mul_eq (fun h0 => by simpa using congrArg Complex.re h0) ?_
  dsimp; field_simp [sqrt_three_ne_zero]; ring_nf; simp [I_sq, sqrt_three_sq]; ring

/-- Exact Fig. 2 barycenter $z_3 = (\sqrt{3} + 7i)/8$ (`prlv1.tex:374–375`, Fig. 2). -/
theorem transferFun_zigZagComposedWord_three :
    transferFun (wordToMatrix (zigZagComposedWord 3)) 0 =
      ((Real.sqrt 3 : ℂ) + 7 * Complex.I) / 8 := by
  rw [← transferFun_wordToMatrix_reduceWord (zigZagComposedWord 3) 0,
    reduceWord_zigZagComposedWord_three, wordToMatrix_B_AInv_AInv]
  refine transferFun_zero_eq_of_mul_eq (fun h0 => by simpa using congrArg Complex.re h0) ?_
  dsimp; field_simp [sqrt_three_ne_zero]; ring_nf; simp [I_sq, sqrt_three_sq]; ring

/-- Exact Fig. 2 barycenter $z_4 = (2\sqrt{3} + 12i)/13$ (`prlv1.tex:376–378`, Fig. 2). -/
theorem transferFun_zigZagComposedWord_four :
    transferFun (wordToMatrix (zigZagComposedWord 4)) 0 =
      (2 * (Real.sqrt 3 : ℂ) + 12 * Complex.I) / 13 := by
  rw [← transferFun_wordToMatrix_reduceWord (zigZagComposedWord 4) 0,
    reduceWord_zigZagComposedWord_four, wordToMatrix_B_AInv_AInv_B]
  refine transferFun_zero_eq_of_mul_eq (fun h0 => by simpa using congrArg Complex.re h0) ?_
  dsimp; field_simp [sqrt_three_ne_zero]; ring_nf; simp [I_sq, sqrt_three_sq]; ring

end Papers.arxiv_0807_2619
