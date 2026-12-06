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

public import Papers.arxiv_0807_2619.ConjugacyAndOrbifold
public import Papers.arxiv_0807_2619.FareyStructureFactor
public import Papers.arxiv_0807_2619.StructureFactor

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination

/-!
# Eq. (9) Normal-Form Characterization, Zig-Zag Words, and Hyperbolic Classification

This module completes the formalization of Table I, Eqs. (8)–(10), Figs. 2–3, and the
orbifold/classification remarks of Barriuso, Monzón, Sánchez-Soto, and Costa, *Escherlike
quasiperiodic heterostructures* (`arXiv:0807.2619v1`, lines 294–298, 345–425, 430–431):

1. **Table I orientation alternation, step composition, $z_5$, and Fig. 3 $z_8$ spectrum**:
   color alternation along the zig-zag path, inductive Möbius composition of `zigZagComposedWord`,
   exact barycenter $z_5 = (3\sqrt{3} + 19i)/20$, and the $60$-letter total power spectrum
   $\sum_{k=0}^{59} |F_k|^2 = 3600$.
2. **Eq. (9) normal-form group characterization and barycenter uniqueness**: lifting
   `antoineCoreMatrix` and `antoineWordMatrix` to `SU11`, showing every element of
   $\langle \mathsf{A}, \mathsf{B} \rangle$ has Eq. (9) normal form up to projective sign $\pm 1$,
   proving trivial stabilizer at the origin $z_0 = 0$ via `ModularGroup.fdThree`, and deducing
   barycenter injectivity modulo $\pm I$.
3. **Eq. (9) hyperbolicity discrepancy (`prlv1.tex:430–431`)**: disproof of the remark that every
   Eq. (9) word is hyperbolic via explicit parabolic and elliptic counterexamples (including the
   infinite family $(\mathsf{B}\mathsf{A})^r$), together with the sharp iff characterization for
   $s_1 \neq s_2$.

All results in this module are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_0807_2619

open Complex
open Matrix hiding mul_inv_rev zpow_neg zpow_neg_one zpow_add zpow_mul
open Matrix.SpecialLinearGroup ModularGroup UpperHalfPlane
open scoped Matrix ComplexConjugate MatrixGroups

private lemma sqrt3_ne_zero : (Real.sqrt 3 : ℂ) ≠ 0 := by
  exact_mod_cast Real.sqrt_ne_zero'.mpr (by norm_num)

private lemma sqrt3_sq_c : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
  exact_mod_cast Real.sq_sqrt (by norm_num)

private lemma sqrt3_pow_three_c : (Real.sqrt 3 : ℂ) ^ 3 = 3 * (Real.sqrt 3 : ℂ) := by
  rw [pow_succ, sqrt3_sq_c]

private lemma real_sqrt3_pos : (0 : ℝ) < Real.sqrt 3 := by positivity

private lemma real_sqrt3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)

/-! ## 1. Table I Color Alternation, Step Composition, $z_5$, and Fig. 3 $z_8$ Spectrum -/

private lemma tableNextWordState_color (st : TableWordState) (side : Fin 3) :
    (tableNextWordState st side).color = st.color.flip := by
  rcases st with ⟨c, wA, wB⟩
  rcases side with ⟨s, hs⟩
  cases c <;> interval_cases s <;> rfl

/-- Along the zig-zag path of Fig. 2, triangle orientations alternate between `red` (even steps)
and `yellow` (odd steps) (`prlv1.tex:308–323, 345–350`). -/
theorem zigZagWordState_color (n : ℕ) :
    (zigZagWordState n).color = if Even n then .red else .yellow := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [zigZagWordState_succ, tableNextWordState_color, ih]
    by_cases hn : Even n
    · have hn1 : ¬ Even (n + 1) := by simpa [Nat.even_add_one] using hn
      simp [hn, hn1]
    · have hn1 : Even (n + 1) := by simpa [Nat.even_add_one] using hn
      simp [hn, hn1]

/-- Each Table I transition along `zigZagComposedWord` composes on the left with the Möbius action
of `zigZagStepWord n` (`prlv1.tex:351–385`, Table I, Eq. (8)). -/
theorem transferFun_zigZagComposedWord_succ_eq (n : ℕ) :
    transferFun (wordToMatrix (zigZagComposedWord (n + 1))) 0 =
      transferFun (wordToMatrix (zigZagStepWord n))
        (transferFun (wordToMatrix (zigZagComposedWord n)) 0) := by
  rw [zigZagComposedWord_succ, wordToMatrix_append]
  exact (isSU11_wordToMatrix (zigZagStepWord n)).transferFun_mul
    (isSU11_wordToMatrix (zigZagComposedWord n)) (by norm_num)

private lemma matrixB_mul_matrixZPow_matrixA (k : ℤ) :
    matrixB * matrixZPow matrixA k =
      !![-(k : ℂ) + 2 * Complex.I / (Real.sqrt 3 : ℂ),
          -1 / (Real.sqrt 3 : ℂ) + Complex.I * k;
         -1 / (Real.sqrt 3 : ℂ) - Complex.I * k,
          -(k : ℂ) - 2 * Complex.I / (Real.sqrt 3 : ℂ)] := by
  rw [matrixB_def, matrixZPow_matrixA]
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> dsimp <;> field_simp [sqrt3_ne_zero] <;>
    ring_nf <;> simp [Complex.I_sq, sqrt3_sq_c] <;> ring

/-- Exact Fig. 2 barycenter $z_5 = (3\sqrt{3} + 19i)/20$ (`prlv1.tex:379–385`, Fig. 2). -/
theorem transferFun_zigZagComposedWord_five :
    transferFun (wordToMatrix (zigZagComposedWord 5)) 0 =
      (3 * (Real.sqrt 3 : ℂ) + 19 * Complex.I) / 20 := by
  rw [← transferFun_wordToMatrix_reduceWord (zigZagComposedWord 5) 0,
    reduceWord_zigZagComposedWord_eq_antoine_five, wordToMatrix_antoineWord]
  have hM : antoineWordMatrix true false [-2, 1] =
      (matrixB * matrixZPow matrixA (-2)) * (matrixB * matrixZPow matrixA 1) := by
    simp [antoineWordMatrix_def, Matrix.mul_assoc]
  rw [hM, transferFun_zero]
  have h00 : ((matrixB * matrixZPow matrixA (-2)) * (matrixB * matrixZPow matrixA 1)) 0 0 =
      -5 + 5 * Complex.I / (Real.sqrt 3 : ℂ) := by
    rw [Matrix.mul_apply, Fin.sum_univ_two, matrixB_mul_matrixZPow_matrixA (-2),
      matrixB_mul_matrixZPow_matrixA 1]
    dsimp; field_simp [sqrt3_ne_zero]; ring_nf; simp [Complex.I_sq, sqrt3_sq_c]; ring
  have h10 : ((matrixB * matrixZPow matrixA (-2)) * (matrixB * matrixZPow matrixA 1)) 1 0 =
      -7 / (Real.sqrt 3 : ℂ) - 4 * Complex.I := by
    rw [Matrix.mul_apply, Fin.sum_univ_two, matrixB_mul_matrixZPow_matrixA (-2),
      matrixB_mul_matrixZPow_matrixA 1]
    dsimp; field_simp [sqrt3_ne_zero]; ring_nf; simp [Complex.I_sq, sqrt3_sq_c]; ring
  have hden :
      ((matrixB * matrixZPow matrixA (-2)) * (matrixB * matrixZPow matrixA 1)) 0 0 ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re (h00.symm.trans h0)
    simp [Complex.div_ofReal_re] at hre
  rw [h10, h00, div_eq_div_iff (h00 ▸ hden) (by norm_num)]
  field_simp [sqrt3_ne_zero]; ring_nf; simp [Complex.I_sq, sqrt3_sq_c]; ring

/-- The $z_0 \to z_8$ composed word of Fig. 3 has length $60$ (`prlv1.tex:402–404`). -/
theorem length_zigZagComposedWord_eight : (zigZagComposedWord 8).length = 60 := by decide

/-- Total power spectrum $\sum_{k=0}^{59} |F_k|^2 = 3600$ for `zigZagComposedWord 8`
(`prlv1.tex:402–425`, Eq. (10) and Fig. 3). -/
theorem sum_structureFactor_zigZagComposedWord_eight :
    ∑ k ∈ Finset.range 60, structureFactor (zigZagComposedWord 8) k = 3600 := by
  have hlen : (zigZagComposedWord 8).length = 60 := length_zigZagComposedWord_eight
  rw [← hlen, sum_structureFactor_eq_length_sq, hlen]
  norm_num

/-- Total normalized power spectrum $\sum_{k=0}^{59} |F_k|^2 / 60^2 = 1$ for
`zigZagComposedWord 8` (`prlv1.tex:402–425`, Fig. 3). -/
theorem sum_normalizedStructureFactor_zigZagComposedWord_eight :
    ∑ k ∈ Finset.range 60, normalizedStructureFactor (zigZagComposedWord 8) k = 1 := by
  have hne : zigZagComposedWord 8 ≠ [] := by decide
  have hlen : (zigZagComposedWord 8).length = 60 := length_zigZagComposedWord_eight
  rw [← hlen]
  exact sum_normalizedStructureFactor_eq_one (zigZagComposedWord 8) hne

/-! ## 2. Eq. (9) Normal-Form Group Characterization and Barycenter Uniqueness -/

/-- Distributive negation on `SU11`, making `-1 : SU11` and `-M : SU11` well-typed. -/
scoped instance instHasDistribNegSU11 : HasDistribNeg SU11 where
  neg M := ⟨-(M : SL(2, ℂ)), (mem_SU11_iff _).mpr ((mem_SU11_iff _).mp M.2).neg⟩
  neg_neg M := Subtype.ext (neg_neg (M : SL(2, ℂ)))
  neg_mul M₁ M₂ := Subtype.ext (neg_mul (M₁ : SL(2, ℂ)) (M₂ : SL(2, ℂ)))
  mul_neg M₁ M₂ := Subtype.ext (mul_neg (M₁ : SL(2, ℂ)) (M₂ : SL(2, ℂ)))

@[simp] lemma coe_neg_su11 (M : SU11) :
    ((-M : SU11) : SL(2, ℂ)) = -(M : SL(2, ℂ)) := rfl

private lemma coe_su11_ext {M₁ M₂ : SU11}
    (h : (M₁ : Matrix (Fin 2) (Fin 2) ℂ) = (M₂ : Matrix (Fin 2) (Fin 2) ℂ)) : M₁ = M₂ :=
  Subtype.ext (Subtype.ext h)

private lemma coe_mul_su11 (M₁ M₂ : SU11) :
    ((M₁ * M₂ : SU11) : Matrix (Fin 2) (Fin 2) ℂ) =
      (M₁ : Matrix (Fin 2) (Fin 2) ℂ) * (M₂ : Matrix (Fin 2) (Fin 2) ℂ) := rfl

private lemma coe_one_su11 : ((1 : SU11) : Matrix (Fin 2) (Fin 2) ℂ) = 1 := rfl

private lemma coe_neg_su11_mat (M : SU11) :
    ((-M : SU11) : Matrix (Fin 2) (Fin 2) ℂ) = -(M : Matrix (Fin 2) (Fin 2) ℂ) := rfl

private lemma coe_inv_su11_mat (M : SU11) :
    ((M⁻¹ : SU11) : Matrix (Fin 2) (Fin 2) ℂ) = (M : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ := by
  change (((M : SL(2, ℂ))⁻¹ : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) = _
  rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.inv_def, (M : SL(2, ℂ)).det_coe,
    Ring.inverse_one, one_smul]

private lemma coe_su11_pow (M : SU11) (n : ℕ) :
    ((M ^ n : SU11) : Matrix (Fin 2) (Fin 2) ℂ) = (M : Matrix (Fin 2) (Fin 2) ℂ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_succ, coe_mul_su11, ih]

private lemma coe_su11A_zpow (k : ℤ) :
    ((su11A ^ k : SU11) : Matrix (Fin 2) (Fin 2) ℂ) = matrixZPow matrixA k := by
  rw [matrixZPow_def]
  split_ifs with hk
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hk
    rw [zpow_natCast, coe_su11_pow, su11A_coe, Int.toNat_natCast]
  · have hneg : 0 ≤ -k := by omega
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hneg
    have hk_eq : k = -(n : ℤ) := by omega
    rw [hk_eq, zpow_neg, zpow_natCast, ← inv_pow, coe_su11_pow, coe_inv_su11_mat, su11A_coe,
      neg_neg, Int.toNat_natCast]

private lemma su11B_sq : su11B * su11B = -1 := by
  apply coe_su11_ext
  rw [coe_mul_su11, coe_neg_su11_mat, coe_one_su11, su11B_coe, matrixB_mul_self]

private lemma su11B_inv : su11B⁻¹ = -su11B := by
  refine inv_eq_of_mul_eq_one_right ?_
  rw [mul_neg, su11B_sq, neg_neg]

/-- The core Eq. (9) alternating product $\mathsf{A}^{k_1}\mathsf{B}\cdots\mathsf{B}
\mathsf{A}^{k_r}$ bundled as an element of `SU11`.

Source correspondence: `prlv1.tex:387–397`, Eq. (9). -/
noncomputable def su11AntoineCore (ks : List ℤ) : SU11 :=
  ⟨⟨antoineCoreMatrix ks, (isSU11_antoineCoreMatrix ks).det_eq_one⟩,
    (mem_SU11_iff _).mpr (isSU11_antoineCoreMatrix ks)⟩

/-- The alternating normal-form word $\mathsf{B}^{s_1}\mathsf{A}^{k_1}\mathsf{B}\cdots
\mathsf{B}\mathsf{A}^{k_r}\mathsf{B}^{s_2}$ of Eq. (9) bundled in `SU11`.

Source correspondence: `prlv1.tex:387–397`, Eq. (9). -/
noncomputable def su11AntoineWord (s₁ s₂ : Bool) (ks : List ℤ) : SU11 :=
  ⟨⟨antoineWordMatrix s₁ s₂ ks, (isSU11_antoineWordMatrix s₁ s₂ ks).det_eq_one⟩,
    (mem_SU11_iff _).mpr (isSU11_antoineWordMatrix s₁ s₂ ks)⟩

@[simp] lemma coe_su11AntoineCore (ks : List ℤ) :
    (su11AntoineCore ks : Matrix (Fin 2) (Fin 2) ℂ) = antoineCoreMatrix ks := by rfl

@[simp] lemma coe_su11AntoineWord (s₁ s₂ : Bool) (ks : List ℤ) :
    (su11AntoineWord s₁ s₂ ks : Matrix (Fin 2) (Fin 2) ℂ) = antoineWordMatrix s₁ s₂ ks := by rfl

@[simp] lemma su11AntoineCore_nil : su11AntoineCore [] = 1 := by
  apply coe_su11_ext; simp

@[simp] lemma su11AntoineCore_singleton (k : ℤ) : su11AntoineCore [k] = su11A ^ k := by
  apply coe_su11_ext; rw [coe_su11AntoineCore, antoineCoreMatrix_singleton, coe_su11A_zpow]

@[simp] lemma su11AntoineCore_cons_cons (k k' : ℤ) (rest : List ℤ) :
    su11AntoineCore (k :: k' :: rest) =
      su11A ^ k * su11B * su11AntoineCore (k' :: rest) := by
  apply coe_su11_ext
  rw [coe_su11AntoineCore, antoineCoreMatrix_cons_cons, coe_mul_su11, coe_mul_su11,
    coe_su11A_zpow, su11B_coe, coe_su11AntoineCore]

lemma su11AntoineWord_eq (s₁ s₂ : Bool) (ks : List ℤ) :
    su11AntoineWord s₁ s₂ ks =
      (if s₁ then su11B else 1) * su11AntoineCore ks * (if s₂ then su11B else 1) := by
  apply coe_su11_ext
  rw [coe_su11AntoineWord, antoineWordMatrix_def, coe_mul_su11, coe_mul_su11, coe_su11AntoineCore]
  cases s₁ <;> cases s₂ <;> simp

private lemma su11A_mem_fuchsianGroupAB : su11A ∈ fuchsianGroupAB := by
  rw [fuchsianGroupAB_def]; exact Subgroup.subset_closure (Or.inl rfl)

private lemma su11B_mem_fuchsianGroupAB : su11B ∈ fuchsianGroupAB := by
  rw [fuchsianGroupAB_def]; exact Subgroup.subset_closure (Or.inr rfl)

/-- Every Eq. (9) core product belongs to `fuchsianGroupAB`. -/
theorem su11AntoineCore_mem_fuchsianGroupAB : ∀ ks : List ℤ, su11AntoineCore ks ∈ fuchsianGroupAB
  | [] => by rw [su11AntoineCore_nil]; exact fuchsianGroupAB.one_mem
  | [k] => by
    rw [su11AntoineCore_singleton]
    exact fuchsianGroupAB.zpow_mem su11A_mem_fuchsianGroupAB k
  | k :: k' :: rest => by
    rw [su11AntoineCore_cons_cons]
    exact fuchsianGroupAB.mul_mem
      (fuchsianGroupAB.mul_mem (fuchsianGroupAB.zpow_mem su11A_mem_fuchsianGroupAB k)
        su11B_mem_fuchsianGroupAB)
      (su11AntoineCore_mem_fuchsianGroupAB (k' :: rest))

/-- Every Eq. (9) alternating normal-form matrix belongs to
$\langle \mathsf{A}, \mathsf{B} \rangle$ (`prlv1.tex:294–298, 387–397`). -/
theorem su11AntoineWord_mem_fuchsianGroupAB (s₁ s₂ : Bool) (ks : List ℤ) :
    su11AntoineWord s₁ s₂ ks ∈ fuchsianGroupAB := by
  rw [su11AntoineWord_eq]
  have hs₁ : (if s₁ then su11B else 1) ∈ fuchsianGroupAB := by
    cases s₁; exacts [fuchsianGroupAB.one_mem, su11B_mem_fuchsianGroupAB]
  have hs₂ : (if s₂ then su11B else 1) ∈ fuchsianGroupAB := by
    cases s₂; exacts [fuchsianGroupAB.one_mem, su11B_mem_fuchsianGroupAB]
  exact fuchsianGroupAB.mul_mem
    (fuchsianGroupAB.mul_mem hs₁ (su11AntoineCore_mem_fuchsianGroupAB ks)) hs₂

private def HasAntoineForm (M : SU11) : Prop :=
  ∃ (s₁ s₂ : Bool) (ks : List ℤ) (ε : Bool),
    (∀ k ∈ ks, k ≠ 0) ∧ M = (if ε then 1 else -1) * su11AntoineWord s₁ s₂ ks

private lemma hasAntoineForm_one : HasAntoineForm 1 :=
  ⟨false, false, [], true, fun _ h => by simp at h, by simp [su11AntoineWord_eq]⟩

private lemma hasAntoineForm_neg {M : SU11} (hM : HasAntoineForm M) : HasAntoineForm (-M) := by
  rcases hM with ⟨s₁, s₂, ks, ε, hks, rfl⟩
  refine ⟨s₁, s₂, ks, !ε, hks, ?_⟩
  cases ε <;> simp [neg_mul]

private lemma hasAntoineForm_mul_sign (ε : Bool) {M : SU11} (hM : HasAntoineForm M) :
    HasAntoineForm ((if ε then 1 else -1) * M) := by
  cases ε
  · simpa using hasAntoineForm_neg hM
  · simpa using hM

private lemma mul_sign_comm (ε : Bool) (X Y : SU11) :
    X * ((if ε then 1 else -1) * Y) = (if ε then 1 else -1) * (X * Y) := by
  cases ε <;> simp

private lemma hasAntoineForm_left_mul_su11B {s₁ s₂ : Bool} {ks : List ℤ}
    (hks : ∀ k ∈ ks, k ≠ 0) : HasAntoineForm (su11B * su11AntoineWord s₁ s₂ ks) := by
  cases s₁
  · exact ⟨true, s₂, ks, true, hks, by simp [su11AntoineWord_eq, mul_assoc]⟩
  · refine ⟨false, s₂, ks, false, hks, ?_⟩
    rw [su11AntoineWord_eq, su11AntoineWord_eq]
    simp only [↓reduceIte, Bool.false_eq_true, one_mul]
    rw [← mul_assoc, ← mul_assoc, su11B_sq, mul_assoc]

private lemma su11A_zpow_mul_su11AntoineCore (m k : ℤ) (rest : List ℤ) :
    su11A ^ m * su11AntoineCore (k :: rest) = su11AntoineCore ((m + k) :: rest) := by
  cases rest with
  | nil => rw [su11AntoineCore_singleton, su11AntoineCore_singleton, ← zpow_add]
  | cons k' rest' =>
    simp only [su11AntoineCore_cons_cons]
    rw [← mul_assoc, ← mul_assoc, ← zpow_add]

private lemma hasAntoineForm_left_mul_su11A_zpow {m : ℤ} (hm : m ≠ 0)
    {s₁ s₂ : Bool} {ks : List ℤ} (hks : ∀ k ∈ ks, k ≠ 0) :
    HasAntoineForm (su11A ^ m * su11AntoineWord s₁ s₂ ks) := by
  cases s₁
  · cases ks with
    | nil => exact ⟨false, s₂, [m], true, by simp [hm], by simp [su11AntoineWord_eq]⟩
    | cons k rest =>
      have hrest : ∀ x ∈ rest, x ≠ 0 := fun x hx => hks x (List.mem_cons_of_mem k hx)
      by_cases hmk : m + k = 0
      · have hadd : su11A ^ m * su11A ^ k = 1 := by rw [← zpow_add, hmk, zpow_zero]
        cases rest with
        | nil =>
          refine ⟨s₂, false, [], true, by simp, ?_⟩
          rw [su11AntoineWord_eq, su11AntoineWord_eq]
          cases s₂
          · simp [hadd]
          · simp only [↓reduceIte, Bool.false_eq_true, su11AntoineCore_singleton,
              su11AntoineCore_nil, one_mul, mul_one]
            rw [← mul_assoc, hadd, one_mul]
        | cons k' rest' =>
          refine ⟨true, s₂, k' :: rest', true, hrest, ?_⟩
          rw [su11AntoineWord_eq, su11AntoineWord_eq]
          simp only [Bool.false_eq_true, ↓reduceIte, one_mul, su11AntoineCore_cons_cons,
            mul_assoc]
          rw [← mul_assoc (su11A ^ m) (su11A ^ k), hadd, one_mul]
      · refine ⟨false, s₂, (m + k) :: rest, true, ?_, ?_⟩
        · intro x hx; rcases List.mem_cons.mp hx with rfl | hx'; exacts [hmk, hrest x hx']
        · rw [su11AntoineWord_eq, su11AntoineWord_eq]
          simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
          rw [← mul_assoc (su11A ^ m), su11A_zpow_mul_su11AntoineCore]
  · cases ks with
    | nil =>
      cases s₂
      · exact ⟨false, true, [m], true, by simp [hm], by simp [su11AntoineWord_eq]⟩
      · refine ⟨false, false, [m], false, by simp [hm], ?_⟩
        rw [su11AntoineWord_eq, su11AntoineWord_eq]
        simp [su11B_sq]
    | cons k rest =>
      refine ⟨false, s₂, m :: k :: rest, true, ?_, ?_⟩
      · intro x hx; rcases List.mem_cons.mp hx with rfl | hx'; exacts [hm, hks x hx']
      · rw [su11AntoineWord_eq, su11AntoineWord_eq]
        simp [mul_assoc]

/-- Every element of $\langle \mathsf{A}, \mathsf{B} \rangle \le \mathrm{SU}(1,1)$ admits an
Eq. (9) alternating normal form up to projective sign $\pm 1$ (`prlv1.tex:387–397`, Eq. (9)). -/
theorem exists_antoineWord_of_mem_fuchsianGroupAB {M : SU11} (hM : M ∈ fuchsianGroupAB) :
    ∃ (s₁ s₂ : Bool) (ks : List ℤ) (ε : Bool),
      (∀ k ∈ ks, k ≠ 0) ∧ M = (if ε then 1 else -1) * su11AntoineWord s₁ s₂ ks := by
  let K : Subgroup SU11 :=
    { carrier := {X : SU11 |
        ∀ N, HasAntoineForm N → HasAntoineForm (X * N) ∧ HasAntoineForm (X⁻¹ * N)}
      one_mem' := fun N hN => ⟨by simpa using hN, by simpa using hN⟩
      mul_mem' := fun {X Y} hX hY N hN =>
        ⟨by rw [mul_assoc]; exact (hX _ (hY N hN).1).1,
         by rw [mul_inv_rev, mul_assoc]; exact (hY _ (hX N hN).2).2⟩
      inv_mem' := fun {X} hX N hN =>
        ⟨(hX N hN).2, by simpa using (hX N hN).1⟩ }
  have hle : fuchsianGroupAB ≤ K := by
    rw [fuchsianGroupAB_def, Subgroup.closure_le]
    rintro X (rfl | rfl)
    · intro N hN
      rcases hN with ⟨s₁, s₂, ks, ε, hks, rfl⟩
      refine ⟨?_, ?_⟩
      · rw [mul_sign_comm]
        exact hasAntoineForm_mul_sign ε
          (by simpa using hasAntoineForm_left_mul_su11A_zpow (m := 1) one_ne_zero hks)
      · rw [mul_sign_comm]
        exact hasAntoineForm_mul_sign ε
          (by simpa [zpow_neg_one] using
            hasAntoineForm_left_mul_su11A_zpow (m := -1) (by decide) hks)
    · intro N hN
      rcases hN with ⟨s₁, s₂, ks, ε, hks, rfl⟩
      refine ⟨?_, ?_⟩
      · rw [mul_sign_comm]
        exact hasAntoineForm_mul_sign ε (hasAntoineForm_left_mul_su11B hks)
      · rw [su11B_inv, neg_mul, mul_sign_comm]
        exact hasAntoineForm_neg
          (hasAntoineForm_mul_sign ε (hasAntoineForm_left_mul_su11B hks))
  rcases (hle hM 1 hasAntoineForm_one).1 with ⟨s₁, s₂, ks, ε, hks, hEq⟩
  exact ⟨s₁, s₂, ks, ε, hks, by simpa using hEq⟩

private lemma sl_coe_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (A : SL(2, R)) :
    ((SpecialLinearGroup.map f A : SL(2, S)) : Matrix (Fin 2) (Fin 2) S) =
      (A : Matrix (Fin 2) (Fin 2) R).map f := rfl

private lemma su11ToUpperHalfPlaneHom_eq_su11ToUpperHalfPlaneSL2R (M : SU11) :
    su11ToUpperHalfPlaneHom M =
      su11ToUpperHalfPlaneSL2R (M : Matrix (Fin 2) (Fin 2) ℂ) ((mem_SU11_iff _).mp M.2) := by
  apply Subtype.ext
  rw [su11ToUpperHalfPlaneHom_apply_coe, su11ToUpperHalfPlaneSL2R_coe]

private lemma diskToUpperHalfPlane_zero : diskToUpperHalfPlane 0 = UpperHalfPlane.I := by
  apply UpperHalfPlane.coe_injective
  rw [coe_diskToUpperHalfPlane, UpperHalfPlane.coe_I]
  simp

private lemma gammaThetaConjSL2R_smul_I :
    gammaThetaConjSL2R • UpperHalfPlane.I =
      UpperHalfPlane.mk (Real.sqrt 3 * Complex.I) (by simp) := by
  let C : Matrix (Fin 2) (Fin 2) ℝ := (gammaThetaConjSL2R : Matrix (Fin 2) (Fin 2) ℝ)
  have hA_sl : gammaThetaConjSL2R * su11ToUpperHalfPlaneHom su11A =
      (SpecialLinearGroup.map (Int.castRingHom ℝ)) (ModularGroup.T ^ (-2 : ℤ)) *
        gammaThetaConjSL2R := by
    have h := congrArg (· * gammaThetaConjSL2R) gammaThetaConjSL2R_conj_su11A
    rwa [mul_assoc, inv_mul_cancel, mul_one] at h
  have hB_sl : gammaThetaConjSL2R * su11ToUpperHalfPlaneHom su11B =
      (SpecialLinearGroup.map (Int.castRingHom ℝ)) ModularGroup.S * gammaThetaConjSL2R := by
    have h := congrArg (· * gammaThetaConjSL2R) gammaThetaConjSL2R_conj_su11B
    rwa [mul_assoc, inv_mul_cancel, mul_one] at h
  have hA := congrArg (Subtype.val : SL(2, ℝ) → Matrix (Fin 2) (Fin 2) ℝ) hA_sl
  have hB := congrArg (Subtype.val : SL(2, ℝ) → Matrix (Fin 2) (Fin 2) ℝ) hB_sl
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul] at hA hB
  have hA_coe : (su11ToUpperHalfPlaneHom su11A : Matrix (Fin 2) (Fin 2) ℝ) =
      !![1 + 1 / Real.sqrt 3, -1 / Real.sqrt 3; 1 / Real.sqrt 3, 1 - 1 / Real.sqrt 3] := by
    rw [su11ToUpperHalfPlaneHom_apply_coe, su11A_coe, su11ToRealMatrix_def,
      matrixA_apply_zero_zero, matrixA_apply_zero_one]
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Complex.div_ofReal_re, Complex.div_ofReal_im] <;>
      field_simp [real_sqrt3_pos.ne'] <;> nlinarith [real_sqrt3_sq]
  have hB_coe : (su11ToUpperHalfPlaneHom su11B : Matrix (Fin 2) (Fin 2) ℝ) =
      !![-1 / Real.sqrt 3, -2 / Real.sqrt 3; 2 / Real.sqrt 3, 1 / Real.sqrt 3] := by
    rw [su11ToUpperHalfPlaneHom_apply_coe, su11B_coe, su11ToRealMatrix_def,
      matrixB_apply_zero_zero, matrixB_apply_zero_one]
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Complex.div_ofReal_re, Complex.div_ofReal_im] <;>
      ring
  have hT2_coe : ((SpecialLinearGroup.map (Int.castRingHom ℝ)) (ModularGroup.T ^ (-2 : ℤ)) :
      Matrix (Fin 2) (Fin 2) ℝ) = !![1, -2; 0, 1] := by
    rw [sl_coe_map, ModularGroup.coe_T_zpow]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hS_coe : ((SpecialLinearGroup.map (Int.castRingHom ℝ)) ModularGroup.S :
      Matrix (Fin 2) (Fin 2) ℝ) = !![0, -1; 1, 0] := by
    rw [sl_coe_map, ModularGroup.coe_S]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have h10 := congrFun (congrFun hA 1) 0
  have h00 := congrFun (congrFun hB 0) 0
  have h01 := congrFun (congrFun hB 0) 1
  change (C * (su11ToUpperHalfPlaneHom su11A : Matrix (Fin 2) (Fin 2) ℝ)) 1 0 =
    (((SpecialLinearGroup.map (Int.castRingHom ℝ)) (ModularGroup.T ^ (-2 : ℤ)) :
      Matrix (Fin 2) (Fin 2) ℝ) * C) 1 0 at h10
  change (C * (su11ToUpperHalfPlaneHom su11B : Matrix (Fin 2) (Fin 2) ℝ)) 0 0 =
    (((SpecialLinearGroup.map (Int.castRingHom ℝ)) ModularGroup.S :
      Matrix (Fin 2) (Fin 2) ℝ) * C) 0 0 at h00
  change (C * (su11ToUpperHalfPlaneHom su11B : Matrix (Fin 2) (Fin 2) ℝ)) 0 1 =
    (((SpecialLinearGroup.map (Int.castRingHom ℝ)) ModularGroup.S :
      Matrix (Fin 2) (Fin 2) ℝ) * C) 0 1 at h01
  rw [hA_coe, hT2_coe] at h10
  rw [hB_coe, hS_coe] at h00 h01
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h10 h00 h01
  have hs0 : Real.sqrt 3 ≠ 0 := real_sqrt3_pos.ne'
  have hs_eq : C 1 1 = -C 1 0 := by
    have hmul := congrArg (· * Real.sqrt 3) h10
    field_simp [hs0] at hmul; linarith
  have hp_eq_q : C 0 0 = C 0 1 := by
    have hm0 := congrArg (· * Real.sqrt 3) h00
    have hm1 := congrArg (· * Real.sqrt 3) h01
    rw [hs_eq] at hm1
    field_simp [hs0] at hm0 hm1; linarith
  have hp_eq : C 0 0 = -Real.sqrt 3 * C 1 0 := by
    have hm0 := congrArg (· * Real.sqrt 3) h00
    field_simp [hs0] at hm0; rw [hp_eq_q] at hm0 ⊢; linarith
  have hr_ne : C 1 0 ≠ 0 := by
    intro hr0
    have hdet := gammaThetaConjSL2R.det_coe
    rw [det_fin_two] at hdet
    change C 0 0 * C 1 1 - C 0 1 * C 1 0 = 1 at hdet
    rw [← hp_eq_q, hp_eq, hs_eq, hr0] at hdet; norm_num at hdet
  apply UpperHalfPlane.coe_injective
  rw [UpperHalfPlane.coe_specialLinearGroup_apply, UpperHalfPlane.coe_I, UpperHalfPlane.coe_mk]
  simp only [Algebra.algebraMap_self, RingHom.id_apply]
  change ((C 0 0 : ℂ) * Complex.I + (C 0 1 : ℂ)) /
      ((C 1 0 : ℂ) * Complex.I + (C 1 1 : ℂ)) = (Real.sqrt 3 : ℂ) * Complex.I
  rw [← hp_eq_q, hp_eq, hs_eq]
  have hden : ((-Real.sqrt 3 * C 1 0 : ℝ) : ℂ) * Complex.I + ((-Real.sqrt 3 * C 1 0 : ℝ) : ℂ) =
      ((Real.sqrt 3 : ℂ) * Complex.I) * ((C 1 0 : ℂ) * Complex.I + ((-C 1 0 : ℝ) : ℂ)) := by
    push_cast; ring_nf; rw [Complex.I_sq]; ring
  have hdne : (C 1 0 : ℂ) * Complex.I + ((-C 1 0 : ℝ) : ℂ) ≠ 0 := by
    intro h0
    have him := congrArg Complex.im h0
    simp only [Complex.zero_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_one, zero_mul, add_zero] at him
    exact hr_ne him
  rw [div_eq_iff hdne]; exact hden

private lemma sqrt3_mul_I_mem_fdThree :
    UpperHalfPlane.mk (Real.sqrt 3 * Complex.I) (by simp) ∈ ModularGroup.fdThree := by
  rw [ModularGroup.mem_fdThree_iff]
  refine ⟨?_, by simp⟩
  rw [UpperHalfPlane.coe_mk, Complex.normSq_mul, Complex.normSq_ofReal, Complex.normSq_I, mul_one]
  nlinarith [real_sqrt3_sq]

private lemma map_intCast_smul_uhp (γ : SL(2, ℤ)) (z : ℍ) :
    SpecialLinearGroup.map (Int.castRingHom ℝ) γ • z = γ • z := by
  apply UpperHalfPlane.coe_injective
  rw [UpperHalfPlane.coe_specialLinearGroup_apply, UpperHalfPlane.coe_specialLinearGroup_apply]
  simp

/-- The stabilizer of the origin $z_0 = 0$ in $\langle \mathsf{A}, \mathsf{B} \rangle$ consists
solely of $\pm I$ (`prlv1.tex:294–298, 326–332`). -/
theorem fuchsianGroupAB_stabilizer_zero {M : SU11} (hM : M ∈ fuchsianGroupAB) :
    transferFun (M : Matrix (Fin 2) (Fin 2) ℂ) 0 = 0 ↔ M = 1 ∨ M = -1 := by
  constructor
  · intro hz
    let φ : SU11 →* SL(2, ℝ) :=
      (MulAut.conj gammaThetaConjSL2R).toMonoidHom.comp su11ToUpperHalfPlaneHom
    have hφ_mem :
        φ M ∈ ModularGroup.GammaTheta.map (SpecialLinearGroup.map (Int.castRingHom ℝ)) := by
      have hmap := map_fuchsianGroupAB_conj_eq_GammaTheta
      rw [Subgroup.map_map] at hmap
      change fuchsianGroupAB.map φ = _ at hmap
      rw [← hmap]
      exact Subgroup.mem_map_of_mem φ hM
    rcases Subgroup.mem_map.mp hφ_mem with ⟨γ, hγ, hγ_eq⟩
    have hsu := ((mem_SU11_iff _).mp M.2).diskToUpperHalfPlane_transferFun 0
    have hdisk : diskToUpperHalfPlane (Complex.UnitDisc.mk
        (transferFun (M : Matrix (Fin 2) (Fin 2) ℂ) ((0 : Complex.UnitDisc) : ℂ))
        ((mem_openUnitDisk_iff _).mp (((mem_SU11_iff _).mp M.2).transferFun_mem_openUnitDisk
          ((mem_openUnitDisk_iff _).mpr (0 : Complex.UnitDisc).norm_lt_one)))) =
        diskToUpperHalfPlane 0 := by
      congr 1; apply Subtype.ext
      change transferFun (M : Matrix (Fin 2) (Fin 2) ℂ) 0 = 0
      exact hz
    rw [hdisk, ← su11ToUpperHalfPlaneHom_eq_su11ToUpperHalfPlaneSL2R M] at hsu
    let z₀ : ℍ := UpperHalfPlane.mk (Real.sqrt 3 * Complex.I) (by simp)
    have hγ_smul : γ • z₀ = z₀ := by
      rw [← map_intCast_smul_uhp, hγ_eq]
      change (gammaThetaConjSL2R * su11ToUpperHalfPlaneHom M * gammaThetaConjSL2R⁻¹) • z₀ = z₀
      dsimp only [z₀]
      rw [← gammaThetaConjSL2R_smul_I, ← diskToUpperHalfPlane_zero]
      rw [mul_smul, mul_smul, inv_smul_smul, ← hsu]
    have hcases := ModularGroup.cases_of_mem_fdThree_smul_mem_fdThree hγ sqrt3_mul_I_mem_fdThree
      (hγ_smul ▸ sqrt3_mul_I_mem_fdThree)
    have hz_re : z₀.re = 0 := by simp [z₀]
    have hz_ns : Complex.normSq (z₀ : ℂ) = 3 := by simp [z₀, Complex.normSq_mul]
    have hγ1 : γ = 1 ∨ γ = -1 := by
      rcases hcases with h | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
      · exact h
      · rw [hz_re] at h; norm_num at h
      · rw [hz_re] at h; norm_num at h
      · rw [hz_ns] at h; norm_num at h
    have hφ_inj : Function.Injective φ :=
      (MulAut.conj gammaThetaConjSL2R).injective.comp su11ToUpperHalfPlaneHom_injective
    rcases hγ1 with rfl | rfl
    · left; apply hφ_inj; rw [← hγ_eq, map_one, map_one]
    · right; apply hφ_inj
      have hneg1 : φ (-1 : SU11) = -1 := by
        apply Subtype.ext
        have hU : su11ToUpperHalfPlaneHom (-1 : SU11) = -1 := by
          apply Subtype.ext
          rw [su11ToUpperHalfPlaneHom_apply_coe, coe_neg_su11_mat, coe_one_su11]
          ext i j; fin_cases i <;> fin_cases j <;>
            simp [su11ToRealMatrix_def, Matrix.mul_apply, Fin.sum_univ_two]
        have hφ_eq : φ (-1 : SU11) =
            gammaThetaConjSL2R * su11ToUpperHalfPlaneHom (-1 : SU11) * gammaThetaConjSL2R⁻¹ := by
          rfl
        rw [hφ_eq, hU]; simp
      rw [← hγ_eq, hneg1]; simp
  · rintro (rfl | rfl)
    · rw [coe_one_su11, transferFun_one]
    · rw [coe_neg_su11_mat, coe_one_su11, transferFun_neg, transferFun_one]

/-- Two elements of $\langle \mathsf{A}, \mathsf{B} \rangle$ produce the same triangle barycenter
$f_M(0)$ if and only if they coincide up to projective sign $\pm I$ (`prlv1.tex:294–298,
387–397`). -/
theorem fuchsianGroupAB_barycenter_eq_iff {M₁ M₂ : SU11}
    (h₁ : M₁ ∈ fuchsianGroupAB) (h₂ : M₂ ∈ fuchsianGroupAB) :
    transferFun (M₁ : Matrix (Fin 2) (Fin 2) ℂ) 0 =
      transferFun (M₂ : Matrix (Fin 2) (Fin 2) ℂ) 0 ↔ M₁ = M₂ ∨ M₁ = -M₂ := by
  constructor
  · intro heq
    have hmem : M₂⁻¹ * M₁ ∈ fuchsianGroupAB :=
      fuchsianGroupAB.mul_mem (fuchsianGroupAB.inv_mem h₂) h₁
    have hzero : transferFun ((M₂⁻¹ * M₁ : SU11) : Matrix (Fin 2) (Fin 2) ℂ) 0 = 0 := by
      have hsu1 : IsSU11 (M₁ : Matrix (Fin 2) (Fin 2) ℂ) := (mem_SU11_iff _).mp M₁.2
      have hsu2 : IsSU11 (M₂ : Matrix (Fin 2) (Fin 2) ℂ) := (mem_SU11_iff _).mp M₂.2
      have hsu2i : IsSU11 ((M₂⁻¹ : SU11) : Matrix (Fin 2) (Fin 2) ℂ) :=
        (mem_SU11_iff _).mp (M₂⁻¹).2
      rw [coe_mul_su11, hsu2i.transferFun_mul hsu1 (by norm_num), heq,
        ← hsu2i.transferFun_mul hsu2 (by norm_num), ← coe_mul_su11, inv_mul_cancel,
        coe_one_su11, transferFun_one]
    rcases (fuchsianGroupAB_stabilizer_zero hmem).mp hzero with h | h
    · left
      have h' := congrArg (M₂ * ·) h
      rwa [← mul_assoc, mul_inv_cancel, one_mul, mul_one] at h'
    · right
      have h' := congrArg (M₂ * ·) h
      rwa [← mul_assoc, mul_inv_cancel, one_mul, mul_neg, mul_one] at h'
  · rintro (rfl | rfl)
    · rfl
    · rw [coe_neg_su11_mat, transferFun_neg]

/-! ## 3. Non-Hyperbolic Eq. (9) Words (`prlv1.tex:430–431`): Counterexamples & Characterization -/

private lemma not_isHyperbolicAction_of_isParabolicAction {M : Matrix (Fin 2) (Fin 2) ℂ}
    (h : IsParabolicAction M) : ¬ IsHyperbolicAction M := by
  rw [isParabolicAction_iff] at h
  rw [isHyperbolicAction_iff]
  linarith

private lemma not_isHyperbolicAction_of_isEllipticAction {M : Matrix (Fin 2) (Fin 2) ℂ}
    (h : IsEllipticAction M) : ¬ IsHyperbolicAction M := by
  rw [isEllipticAction_iff] at h
  rw [isHyperbolicAction_iff]
  linarith

/-- Counterexample $z_2 = \mathsf{B}\mathsf{A}^{-1}$ (`s₁ = true, s₂ = false, ks = [-1]`):
parabolic with trace $2$, not hyperbolic (`prlv1.tex:430–431`). -/
theorem antoineWordMatrix_true_false_neg_one_isParabolic :
    ¬ IsHyperbolicAction (antoineWordMatrix true false [-1]) ∧
      IsParabolicAction (antoineWordMatrix true false [-1]) := by
  have hp : IsParabolicAction (antoineWordMatrix true false [-1]) := by
    rw [antoineWordMatrix_def]; simp only [↓reduceIte, Bool.false_eq_true, Matrix.mul_one,
      antoineCoreMatrix_singleton, isParabolicAction_iff]
    refine ⟨?_, ?_⟩
    · rw [trace_matrixB_mul_matrixZPow_matrixA (-1)]; norm_num
    · rw [matrixB_mul_matrixZPow_matrixA (-1)]
      intro h0
      have him := congrArg Complex.im h0
      simp at him
  exact ⟨not_isHyperbolicAction_of_isParabolicAction hp, hp⟩

/-- Every $s_1 = s_2 = \mathrm{false}$, $ks = [k]$ ($k \neq 0$) word $\mathsf{A}^k$ is parabolic,
not hyperbolic (`prlv1.tex:430–431`). -/
theorem antoineWordMatrix_false_false_singleton_isParabolic {k : ℤ} (hk : k ≠ 0) :
    ¬ IsHyperbolicAction (antoineWordMatrix false false [k]) ∧
      IsParabolicAction (antoineWordMatrix false false [k]) := by
  have hp : IsParabolicAction (antoineWordMatrix false false [k]) := by
    rw [antoineWordMatrix_def]; simp only [Bool.false_eq_true, ↓reduceIte, Matrix.one_mul,
      Matrix.mul_one, antoineCoreMatrix_singleton, isParabolicAction_iff, matrixZPow_matrixA]
    refine ⟨?_, ?_⟩
    · rw [trace_fin_two]; simp; norm_num
    · dsimp; exact div_ne_zero (Int.cast_ne_zero.mpr hk) sqrt3_ne_zero
  exact ⟨not_isHyperbolicAction_of_isParabolicAction hp, hp⟩

/-- Every $s_1 = s_2 = \mathrm{true}$, $ks = [k]$ ($k \neq 0$) word
$\mathsf{B}\mathsf{A}^k\mathsf{B}$ is parabolic with trace $-2$, not hyperbolic
(`prlv1.tex:430–431`). -/
theorem antoineWordMatrix_true_true_singleton_isParabolic {k : ℤ} (hk : k ≠ 0) :
    ¬ IsHyperbolicAction (antoineWordMatrix true true [k]) ∧
      IsParabolicAction (antoineWordMatrix true true [k]) := by
  have hp : IsParabolicAction (antoineWordMatrix true true [k]) := by
    rw [antoineWordMatrix_def]; simp only [↓reduceIte, antoineCoreMatrix_singleton,
      isParabolicAction_iff]
    refine ⟨?_, ?_⟩
    · rw [Matrix.trace_mul_comm (matrixB * matrixZPow matrixA k) matrixB, ← Matrix.mul_assoc,
        ← sq, matrixB_sq, Matrix.neg_mul, Matrix.one_mul, Matrix.trace_neg, matrixZPow_matrixA,
        trace_fin_two]
      simp; norm_num
    · rw [matrixB_mul_matrixZPow_matrixA, matrixB_def, Matrix.mul_apply, Fin.sum_univ_two]
      dsimp
      have h01 : (-(k : ℂ) + 2 * Complex.I / (Real.sqrt 3 : ℂ)) * (-1 / (Real.sqrt 3 : ℂ)) +
          (-1 / (Real.sqrt 3 : ℂ) + Complex.I * k) * (-2 * Complex.I / (Real.sqrt 3 : ℂ)) =
          (Real.sqrt 3 : ℂ) * (k : ℂ) := by
        field_simp [sqrt3_ne_zero]; ring_nf; simp [Complex.I_sq, sqrt3_pow_three_c]; ring
      rw [h01]
      exact mul_ne_zero sqrt3_ne_zero (Int.cast_ne_zero.mpr hk)
  exact ⟨not_isHyperbolicAction_of_isParabolicAction hp, hp⟩

/-- Counterexample $z_4 = \mathsf{B}\mathsf{A}^{-2}\mathsf{B}$
(`s₁ = true, s₂ = true, ks = [-2]`): parabolic with trace $-2$, not hyperbolic
(`prlv1.tex:430–431`). -/
theorem antoineWordMatrix_true_true_neg_two_isParabolic :
    ¬ IsHyperbolicAction (antoineWordMatrix true true [-2]) ∧
      IsParabolicAction (antoineWordMatrix true true [-2]) :=
  antoineWordMatrix_true_true_singleton_isParabolic (by decide)

/-- Counterexample `s₁ = true, s₂ = true, ks = [-2, 2]` along the Fig. 2 path: elliptic with
trace $0$, not hyperbolic (`prlv1.tex:430–431`). -/
theorem antoineWordMatrix_true_true_neg_two_two_isElliptic :
    ¬ IsHyperbolicAction (antoineWordMatrix true true [-2, 2]) ∧
      IsEllipticAction (antoineWordMatrix true true [-2, 2]) := by
  have he : IsEllipticAction (antoineWordMatrix true true [-2, 2]) := by
    rw [isEllipticAction_iff, antoineWordMatrix_def]
    simp only [↓reduceIte, antoineCoreMatrix_cons_cons, antoineCoreMatrix_singleton]
    have htr :
        (matrixB * (matrixZPow matrixA (-2) * matrixB * matrixZPow matrixA 2) * matrixB).trace =
          0 := by
      rw [Matrix.trace_mul_comm _ matrixB, ← Matrix.mul_assoc, ← sq, matrixB_sq,
        Matrix.neg_mul, Matrix.one_mul, Matrix.trace_neg, Matrix.mul_assoc,
        Matrix.trace_mul_comm (matrixZPow matrixA (-2)) (matrixB * matrixZPow matrixA 2),
        Matrix.mul_assoc, ← matrixZPow_matrixA_add, show (2 : ℤ) + (-2) = 0 by ring,
        matrixZPow_zero, Matrix.mul_one, trace_matrixB, neg_zero]
    rw [htr]; norm_num
  exact ⟨not_isHyperbolicAction_of_isEllipticAction he, he⟩

private lemma antoineWordMatrix_replicate_one_eq :
    ∀ r : ℕ, 1 ≤ r →
      antoineWordMatrix true false (List.replicate r 1) = (matrixB * matrixA) ^ r
  | 0, h => by omega
  | 1, _ => by simp [antoineWordMatrix_def]
  | r + 2, _ => by
    have ih := antoineWordMatrix_replicate_one_eq (r + 1) (by omega)
    rw [antoineWordMatrix_def] at ih ⊢
    simp only [↓reduceIte, Bool.false_eq_true, Matrix.mul_one] at ih ⊢
    rw [List.replicate_succ, List.replicate_succ, antoineCoreMatrix_cons_cons, matrixZPow_one,
      ← List.replicate_succ]
    calc matrixB * (matrixA * matrixB * antoineCoreMatrix (List.replicate (r + 1) 1))
        = (matrixB * matrixA) * (matrixB * antoineCoreMatrix (List.replicate (r + 1) 1)) := by
          simp only [Matrix.mul_assoc]
      _ = (matrixB * matrixA) * (matrixB * matrixA) ^ (r + 1) := by rw [ih]
      _ = (matrixB * matrixA) ^ (r + 2) := (pow_succ' _ (r + 1)).symm

private lemma matrixB_mul_matrixA_pow (r : ℕ) :
    (matrixB * matrixA) ^ r =
      ((-1 : ℂ) ^ r) • (1 - (r : ℂ) • (matrixB * matrixA + 1)) := by
  let M : Matrix (Fin 2) (Fin 2) ℂ := matrixB * matrixA
  let N : Matrix (Fin 2) (Fin 2) ℂ := M + 1
  have hN_eq : N = !![2 * Complex.I / (Real.sqrt 3 : ℂ), -1 / (Real.sqrt 3 : ℂ) + Complex.I;
      -1 / (Real.sqrt 3 : ℂ) - Complex.I, -2 * Complex.I / (Real.sqrt 3 : ℂ)] := by
    have hM : M = matrixB * matrixZPow matrixA 1 := by simp [M]
    rw [show N = M + 1 from rfl, hM, matrixB_mul_matrixZPow_matrixA 1]
    ext i j; fin_cases i <;> fin_cases j <;> simp; ring
  have hN_sq : N * N = 0 := by
    rw [hN_eq]; ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> dsimp <;> field_simp [sqrt3_ne_zero] <;>
      ring_nf <;> simp [Complex.I_sq, sqrt3_sq_c] <;> norm_num
  induction r with
  | zero => simp
  | succ r ih =>
    change M ^ r = ((-1 : ℂ) ^ r) • (1 - (r : ℂ) • N) at ih
    change M ^ (r + 1) = ((-1 : ℂ) ^ (r + 1)) • (1 - ((r + 1 : ℕ) : ℂ) • N)
    rw [pow_succ, ih]
    have hM_eq : M = -1 + N := by dsimp [N]; simp
    conv_lhs => rhs; rw [hM_eq]
    rw [Matrix.smul_mul, Matrix.mul_add, Matrix.mul_neg, Matrix.mul_one,
      Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, hN_sq, smul_zero, sub_zero]
    ext i j
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.add_apply, Matrix.neg_apply,
      Matrix.sub_apply, Matrix.one_apply, Nat.cast_add, Nat.cast_one, pow_succ]
    ring

/-- Infinite family of parabolic Eq. (9) counterexamples $(\mathsf{B}\mathsf{A})^r$
(`s₁ = true, s₂ = false, ks = List.replicate r 1`, $r \ge 1$) (`prlv1.tex:430–431`). -/
theorem antoineWordMatrix_replicate_one_isParabolic :
    ∀ r : ℕ, 1 ≤ r →
      ¬ IsHyperbolicAction (antoineWordMatrix true false (List.replicate r 1)) ∧
        IsParabolicAction (antoineWordMatrix true false (List.replicate r 1)) := by
  intro r hr
  have hp : IsParabolicAction (antoineWordMatrix true false (List.replicate r 1)) := by
    rw [antoineWordMatrix_replicate_one_eq r hr, matrixB_mul_matrixA_pow, isParabolicAction_iff]
    have hM1 : (matrixB * matrixA) 0 1 = -1 / (Real.sqrt 3 : ℂ) + Complex.I := by
      have h := matrixB_mul_matrixZPow_matrixA 1
      rw [matrixZPow_one] at h
      simpa using congrFun (congrFun h 0) 1
    have htr1 : (1 : Matrix (Fin 2) (Fin 2) ℂ).trace = 2 := by
      rw [trace_fin_two]; simp; norm_num
    refine ⟨?_, ?_⟩
    · have hNtr : (matrixB * matrixA + 1).trace = 0 := by
        rw [Matrix.trace_add, trace_matrixB_mul_matrixA, htr1]; norm_num
      rw [Matrix.trace_smul, smul_eq_mul, Matrix.trace_sub, htr1,
        Matrix.trace_smul, smul_eq_mul, hNtr, mul_zero, sub_zero]
      have hre : (((-1 : ℂ) ^ r * 2).re) = (-1 : ℝ) ^ r * 2 := by
        rw [show ((-1 : ℂ) ^ r * 2) = ((((-1 : ℝ) ^ r * 2 : ℝ) : ℂ)) by push_cast; ring,
          Complex.ofReal_re]
      rw [hre, mul_pow, ← pow_mul, mul_comm r 2, pow_mul, neg_one_sq, one_pow, one_mul]
      norm_num
    · simp only [Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply,
        Matrix.one_apply_ne zero_ne_one, Matrix.add_apply, zero_sub, hM1, add_zero]
      intro h0
      have hne : (-1 : ℂ) ^ r ≠ 0 := pow_ne_zero r (by norm_num)
      have hr0 : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have him : (-1 / (Real.sqrt 3 : ℂ) + Complex.I) ≠ 0 := fun hi => by
        have := congrArg Complex.im hi; simp at this
      have h1 := (mul_eq_zero.mp h0).resolve_left hne
      have h2 := (mul_eq_zero.mp (neg_eq_zero.mp h1)).resolve_left hr0
      exact him h2
  exact ⟨not_isHyperbolicAction_of_isParabolicAction hp, hp⟩

/-- **Formalization note (`prlv1.tex:430–431`)**: Not every Eq. (9) transfer matrix
`antoineWordMatrix s₁ s₂ ks` (with `ks ≠ []` and all `k ∈ ks` nonzero) represents a hyperbolic
transformation. -/
theorem prlv1_antoineWord_not_always_hyperbolic :
    ¬ ∀ (s₁ s₂ : Bool) (ks : List ℤ), ks ≠ [] → (∀ k ∈ ks, k ≠ 0) →
      IsHyperbolicAction (antoineWordMatrix s₁ s₂ ks) := by
  intro hall
  exact antoineWordMatrix_true_false_neg_one_isParabolic.1
    (hall true false [-1] (by decide) (by simp))

/-- Existential disproof witnessing a non-hyperbolic Eq. (9) transfer matrix (`z_2` with
`s₁ = true, s₂ = false, ks = [-1]`, `prlv1.tex:430–431`). -/
theorem exists_antoineWordMatrix_not_isHyperbolicAction :
    ∃ (s₁ s₂ : Bool) (ks : List ℤ),
      ks ≠ [] ∧ (∀ k ∈ ks, k ≠ 0) ∧ ¬ IsHyperbolicAction (antoineWordMatrix s₁ s₂ ks) :=
  ⟨true, false, [-1], by decide, by simp, antoineWordMatrix_true_false_neg_one_isParabolic.1⟩

private def sl2zAntoineStep (k : ℤ) : SL(2, ℤ) :=
  ModularGroup.S * ModularGroup.T ^ (-2 * k)

private def sl2zAntoineProd : List ℤ → SL(2, ℤ)
  | [] => 1
  | k :: rest => sl2zAntoineStep k * sl2zAntoineProd rest

private lemma sl2zAntoineStep_coe (k : ℤ) :
    (sl2zAntoineStep k : Matrix (Fin 2) (Fin 2) ℤ) = !![0, -1; 1, -2 * k] := by
  rw [sl2zAntoineStep, Matrix.SpecialLinearGroup.coe_mul, ModularGroup.coe_S,
    ModularGroup.coe_T_zpow]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma sl2zAntoineProd_append_singleton (ks : List ℤ) (k : ℤ) :
    sl2zAntoineProd (ks ++ [k]) = sl2zAntoineProd ks * sl2zAntoineStep k := by
  induction ks with
  | nil => simp [sl2zAntoineProd]
  | cons a rest ih => simp [sl2zAntoineProd, ih, mul_assoc]

private lemma conj_phi_su11B_mul_su11A_zpow (k : ℤ) :
    (MulAut.conj gammaThetaConjSL2R).toMonoidHom
        (su11ToUpperHalfPlaneHom (su11B * su11A ^ k)) =
      SpecialLinearGroup.map (Int.castRingHom ℝ) (sl2zAntoineStep k) := by
  rw [map_mul, map_mul, map_zpow, map_zpow]
  change (gammaThetaConjSL2R * su11ToUpperHalfPlaneHom su11B * gammaThetaConjSL2R⁻¹) *
      (gammaThetaConjSL2R * su11ToUpperHalfPlaneHom su11A * gammaThetaConjSL2R⁻¹) ^ k = _
  rw [gammaThetaConjSL2R_conj_su11B, gammaThetaConjSL2R_conj_su11A, ← map_zpow, ← map_mul,
    ← zpow_mul]
  rfl

private lemma phi_su11AntoineWord_true_false :
    ∀ ks : List ℤ, ks ≠ [] →
      (MulAut.conj gammaThetaConjSL2R).toMonoidHom
          (su11ToUpperHalfPlaneHom (su11AntoineWord true false ks)) =
        SpecialLinearGroup.map (Int.castRingHom ℝ) (sl2zAntoineProd ks)
  | [], h => absurd rfl h
  | [k], _ => by
    rw [su11AntoineWord_eq, su11AntoineCore_singleton]
    simp only [↓reduceIte, Bool.false_eq_true, mul_one, sl2zAntoineProd]
    exact conj_phi_su11B_mul_su11A_zpow k
  | k :: k' :: rest, _ => by
    have ih := phi_su11AntoineWord_true_false (k' :: rest) (by simp)
    have hsplit : su11AntoineWord true false (k :: k' :: rest) =
        (su11B * su11A ^ k) * su11AntoineWord true false (k' :: rest) := by
      rw [su11AntoineWord_eq, su11AntoineWord_eq]
      simp only [↓reduceIte, Bool.false_eq_true, mul_one, su11AntoineCore_cons_cons, mul_assoc]
    rw [hsplit, map_mul, map_mul, conj_phi_su11B_mul_su11A_zpow, ih, ← map_mul]
    rfl

private lemma re_trace_su11_eq_conj_trace (M : SU11) :
    ((M : Matrix (Fin 2) (Fin 2) ℂ).trace).re =
      (((MulAut.conj gammaThetaConjSL2R).toMonoidHom
        (su11ToUpperHalfPlaneHom M) : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ).trace := by
  let C : Matrix (Fin 2) (Fin 2) ℝ := (gammaThetaConjSL2R : Matrix (Fin 2) (Fin 2) ℝ)
  let Cinv : Matrix (Fin 2) (Fin 2) ℝ :=
    ((gammaThetaConjSL2R⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ)
  have hCCinv : Cinv * C = 1 :=
    congrArg (Subtype.val : SL(2, ℝ) → Matrix (Fin 2) (Fin 2) ℝ)
      (inv_mul_cancel gammaThetaConjSL2R)
  have hconj :
      (((MulAut.conj gammaThetaConjSL2R).toMonoidHom
        (su11ToUpperHalfPlaneHom M) : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) =
      C * (su11ToUpperHalfPlaneHom M : Matrix (Fin 2) (Fin 2) ℝ) * Cinv := rfl
  rw [hconj, Matrix.trace_mul_comm (C * _) Cinv, ← Matrix.mul_assoc Cinv C, hCCinv,
    Matrix.one_mul, su11ToUpperHalfPlaneHom_apply_coe]
  let D : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]
  have hDD : D * D = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [D, Matrix.mul_apply, Fin.sum_univ_two]
  change ((M : Matrix (Fin 2) (Fin 2) ℂ).trace).re =
    (D * su11ToRealMatrix (M : Matrix (Fin 2) (Fin 2) ℂ) * D).trace
  rw [Matrix.trace_mul_comm (D * _) D, ← Matrix.mul_assoc D D, hDD, Matrix.one_mul,
    su11ToRealMatrix_trace ((mem_SU11_iff _).mp M.2)]

private lemma isHyperbolicAction_antoineWordMatrix_iff_sl2z {s₁ s₂ : Bool} (hs : s₁ ≠ s₂)
    {ks : List ℤ} (hks : ks ≠ []) :
    IsHyperbolicAction (antoineWordMatrix s₁ s₂ ks) ↔
      (4 : ℤ) < (sl2zAntoineProd ks : Matrix (Fin 2) (Fin 2) ℤ).trace ^ 2 := by
  have htr_eq : (antoineWordMatrix s₁ s₂ ks).trace = (antoineWordMatrix true false ks).trace := by
    cases s₁ <;> cases s₂
    · exact absurd rfl hs
    · rw [antoineWordMatrix_def, antoineWordMatrix_def]
      simp only [Bool.false_eq_true, ↓reduceIte, Matrix.one_mul, Matrix.mul_one]
      exact Matrix.trace_mul_comm _ _
    · rfl
    · exact absurd rfl hs
  have hmap_tr :
      ((SpecialLinearGroup.map (Int.castRingHom ℝ) (sl2zAntoineProd ks) : SL(2, ℝ)) :
        Matrix (Fin 2) (Fin 2) ℝ).trace =
        ((sl2zAntoineProd ks : Matrix (Fin 2) (Fin 2) ℤ).trace : ℝ) := by
    rw [sl_coe_map, trace_fin_two, trace_fin_two]; simp
  rw [isHyperbolicAction_iff, htr_eq, ← coe_su11AntoineWord true false ks,
    re_trace_su11_eq_conj_trace, phi_su11AntoineWord_true_false ks hks, hmap_tr]
  exact_mod_cast Iff.rfl

private lemma sl2zAntoineStep_vec_lt {k x y : ℤ} (hk : k ≠ 0) (hxy : |x| < |y|) :
    |(-y)| < |x - 2 * k * y| := by
  rw [abs_neg]
  have hk1 : 1 ≤ |k| := Int.one_le_abs hk
  have hmul : 2 * |y| ≤ |2 * k * y| := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℤ) < 2)]
    nlinarith [abs_nonneg y]
  have htri : |2 * k * y| ≤ |x - 2 * k * y| + |x| := by
    have heq : 2 * k * y = (2 * k * y - x) + x := by ring
    calc |2 * k * y| = |(2 * k * y - x) + x| := congrArg abs heq
      _ ≤ |2 * k * y - x| + |x| := abs_add_le _ _
      _ = |x - 2 * k * y| + |x| := by rw [abs_sub_comm]
  linarith

private lemma sl2zAntoineProd_vec_sign (s : ℤ) (hs : s = 1 ∨ s = -1) :
    ∀ ks : List ℤ, (∀ k ∈ ks, k ≠ 0) →
      let P := (sl2zAntoineProd ks : Matrix (Fin 2) (Fin 2) ℤ)
      let x := s * P 0 0 + P 0 1
      let y := s * P 1 0 + P 1 1
      ((∀ k ∈ ks, k = s) ∧ x = s * y ∧ (y = 1 ∨ y = -1)) ∨
        ((∃ k ∈ ks, k ≠ s) ∧ |x| < |y|)
  | [], _ => by
    left; refine ⟨fun _ h => by simp at h, by simp [sl2zAntoineProd]⟩
  | k :: rest, hne => by
    have hk : k ≠ 0 := hne k List.mem_cons_self
    have hrest : ∀ z ∈ rest, z ≠ 0 := fun z hz => hne z (List.mem_cons_of_mem k hz)
    have ih := sl2zAntoineProd_vec_sign s hs rest hrest
    dsimp only at ih ⊢
    set R := (sl2zAntoineProd rest : Matrix (Fin 2) (Fin 2) ℤ)
    have hstep_x :
        s * (sl2zAntoineProd (k :: rest) : Matrix (Fin 2) (Fin 2) ℤ) 0 0 +
          (sl2zAntoineProd (k :: rest) : Matrix (Fin 2) (Fin 2) ℤ) 0 1 =
        -(s * R 1 0 + R 1 1) := by
      rw [sl2zAntoineProd, Matrix.SpecialLinearGroup.coe_mul, sl2zAntoineStep_coe,
        Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Fin.sum_univ_two]
      simp [R]; ring
    have hstep_y :
        s * (sl2zAntoineProd (k :: rest) : Matrix (Fin 2) (Fin 2) ℤ) 1 0 +
          (sl2zAntoineProd (k :: rest) : Matrix (Fin 2) (Fin 2) ℤ) 1 1 =
        (s * R 0 0 + R 0 1) - 2 * k * (s * R 1 0 + R 1 1) := by
      rw [sl2zAntoineProd, Matrix.SpecialLinearGroup.coe_mul, sl2zAntoineStep_coe,
        Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Fin.sum_univ_two]
      simp [R]; ring
    rw [hstep_x, hstep_y]
    rcases ih with ⟨hall, hx_eq, hy_unit⟩ | ⟨⟨k₀, hk₀, hne_s⟩, hlt⟩
    · by_cases hk_s : k = s
      · left
        refine ⟨?_, ?_, ?_⟩
        · intro z hz; rcases List.mem_cons.mp hz with rfl | hz'; exacts [hk_s, hall z hz']
        · rcases hs with rfl | rfl <;> rw [hk_s, hx_eq] <;> ring
        · rcases hs with rfl | rfl <;> rcases hy_unit with hy1 | hy1 <;>
            rw [hk_s, hx_eq, hy1] <;> simp
      · right
        refine ⟨⟨k, List.mem_cons_self, hk_s⟩, ?_⟩
        rw [hx_eq, abs_neg]
        have hmul : s * (s * R 1 0 + R 1 1) - 2 * k * (s * R 1 0 + R 1 1) =
            (s - 2 * k) * (s * R 1 0 + R 1 1) := by ring
        rw [hmul, abs_mul]
        have habs_y : |s * R 1 0 + R 1 1| = 1 := by rcases hy_unit with hy1 | hy1 <;> simp [hy1]
        have hk3 : 3 ≤ |s - 2 * k| := by
          rcases hs with rfl | rfl
          · rcases le_or_gt k (-1) with hk_le | hk_gt
            · rw [abs_of_nonneg (by omega)]; omega
            · rw [abs_of_neg (by omega)]; omega
          · rcases le_or_gt k (-2) with hk_le | hk_gt
            · rw [abs_of_nonneg (by omega)]; omega
            · rw [abs_of_neg (by omega)]; omega
        rw [habs_y, mul_one]; omega
    · right
      exact ⟨⟨k₀, List.mem_cons_of_mem k hk₀, hne_s⟩, sl2zAntoineStep_vec_lt hk hlt⟩

private lemma sl2zAntoineProd_bottom_row :
    ∀ ks : List ℤ, ks ≠ [] → (∀ k ∈ ks, k ≠ 0) →
      (sl2zAntoineProd ks : Matrix (Fin 2) (Fin 2) ℤ) 1 0 ≠ 0 ∧
        |(sl2zAntoineProd ks : Matrix (Fin 2) (Fin 2) ℤ) 1 0| <
          |(sl2zAntoineProd ks : Matrix (Fin 2) (Fin 2) ℤ) 1 1| := by
  intro ks
  induction ks using List.reverseRecOn with
  | nil => intro h; exact absurd rfl h
  | append_singleton rest k ih =>
    intro _ hne
    have hk : k ≠ 0 := hne k (by simp)
    have hrest : ∀ z ∈ rest, z ≠ 0 := fun z hz => hne z (by simp [hz])
    cases rest with
    | nil =>
      simp only [List.nil_append, sl2zAntoineProd, mul_one, sl2zAntoineStep_coe,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      refine ⟨one_ne_zero, ?_⟩
      rw [abs_one, abs_mul, show |(-2 : ℤ)| = 2 by decide]
      have hk1 : 1 ≤ |k| := Int.one_le_abs hk
      omega
    | cons a rest' =>
      obtain ⟨hc, hlt⟩ := ih (by simp) hrest
      rw [sl2zAntoineProd_append_singleton, Matrix.SpecialLinearGroup.coe_mul,
        sl2zAntoineStep_coe]
      set P := (sl2zAntoineProd (a :: rest') : Matrix (Fin 2) (Fin 2) ℤ)
      have h10 : (P * !![0, -1; 1, -2 * k]) 1 0 = P 1 1 := by
        rw [Matrix.mul_apply, Fin.sum_univ_two]; simp
      have h11 : (P * !![0, -1; 1, -2 * k]) 1 1 = -P 1 0 - 2 * k * P 1 1 := by
        rw [Matrix.mul_apply, Fin.sum_univ_two]; simp; ring
      change (P * !![0, -1; 1, -2 * k]) 1 0 ≠ 0 ∧
        |(P * !![0, -1; 1, -2 * k]) 1 0| < |(P * !![0, -1; 1, -2 * k]) 1 1|
      rw [h10, h11]
      have hd_ne : P 1 1 ≠ 0 := by
        intro hd0; rw [hd0, abs_zero] at hlt; linarith [abs_nonneg (P 1 0)]
      refine ⟨hd_ne, ?_⟩
      have hk1 : 1 ≤ |k| := Int.one_le_abs hk
      have hmul : 2 * |P 1 1| ≤ |2 * k * P 1 1| := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℤ) < 2)]
        nlinarith [abs_nonneg (P 1 1)]
      have htri : |2 * k * P 1 1| ≤ |-P 1 0 - 2 * k * P 1 1| + |P 1 0| := by
        have heq : 2 * k * P 1 1 = -(-P 1 0 - 2 * k * P 1 1) - P 1 0 := by ring
        calc |2 * k * P 1 1| = |-(-P 1 0 - 2 * k * P 1 1) - P 1 0| := congrArg abs heq
          _ ≤ |-(-P 1 0 - 2 * k * P 1 1)| + |P 1 0| := abs_sub _ _
          _ = |-P 1 0 - 2 * k * P 1 1| + |P 1 0| := by rw [abs_neg]
      linarith

/-- **Adjusted formulation (`prlv1.tex:430–431`)**: When $s_1 \neq s_2$, $ks \neq []$, and every
exponent $k \in ks$ is nonzero, `antoineWordMatrix s₁ s₂ ks` is hyperbolic if and only if $ks$ is
neither all $1$'s (the parabolic $(\mathsf{B}\mathsf{A})^r$ family) nor all $-1$'s (the parabolic
$(\mathsf{B}\mathsf{A}^{-1})^r$ family). -/
theorem isHyperbolicAction_antoineWordMatrix_iff {s₁ s₂ : Bool} {ks : List ℤ}
    (hs : s₁ ≠ s₂) (hks : ks ≠ []) (hne : ∀ k ∈ ks, k ≠ 0) :
    IsHyperbolicAction (antoineWordMatrix s₁ s₂ ks) ↔
      ¬ (∀ k ∈ ks, k = 1) ∧ ¬ (∀ k ∈ ks, k = -1) := by
  rw [isHyperbolicAction_antoineWordMatrix_iff_sl2z hs hks]
  let P := (sl2zAntoineProd ks : Matrix (Fin 2) (Fin 2) ℤ)
  let a := P 0 0; let b := P 0 1; let c := P 1 0; let d := P 1 1
  have hdet : a * d - b * c = 1 := by
    have hd := (sl2zAntoineProd ks).det_coe
    rwa [det_fin_two] at hd
  have htr : P.trace = a + d := trace_fin_two P
  rw [htr]
  constructor
  · intro hgt
    by_contra hnot
    have hcase : (∀ k ∈ ks, k = 1) ∨ (∀ k ∈ ks, k = -1) := by
      rw [not_and_or, not_not, not_not] at hnot; exact hnot
    rcases hcase with hall1 | hallm1
    · rcases sl2zAntoineProd_vec_sign 1 (Or.inl rfl) ks hne with
          ⟨_, hxy, hy⟩ | ⟨⟨k, hk, hne1⟩, _⟩
      · have hsq : (a + d) ^ 2 = 4 := by
          simp only [one_mul] at hxy hy
          rcases hy with hy1 | hy1
          · change a + b = c + d at hxy; change c + d = 1 at hy1
            have hb : b = 1 - a := by linarith
            have hc : c = 1 - d := by linarith
            rw [hb, hc] at hdet
            have had : a + d = 2 := by linarith
            rw [had]; norm_num
          · change a + b = c + d at hxy; change c + d = -1 at hy1
            have hb : b = -1 - a := by linarith
            have hc : c = -1 - d := by linarith
            rw [hb, hc] at hdet
            have had : a + d = -2 := by linarith
            rw [had]; norm_num
        omega
      · exact hne1 (hall1 k hk)
    · rcases sl2zAntoineProd_vec_sign (-1) (Or.inr rfl) ks hne with
          ⟨_, hxy, hy⟩ | ⟨⟨k, hk, hne1⟩, _⟩
      · have hsq : (a + d) ^ 2 = 4 := by
          simp only [neg_one_mul] at hxy hy
          rcases hy with hy1 | hy1
          · change -a + b = -(-c + d) at hxy; change -c + d = 1 at hy1
            have hb : b = a - 1 := by linarith
            have hc : c = d - 1 := by linarith
            rw [hb, hc] at hdet
            have had : a + d = 2 := by linarith
            rw [had]; norm_num
          · change -a + b = -(-c + d) at hxy; change -c + d = -1 at hy1
            have hb : b = a + 1 := by linarith
            have hc : c = d + 1 := by linarith
            rw [hb, hc] at hdet
            have had : a + d = -2 := by linarith
            rw [had]; norm_num
        omega
      · exact hne1 (hallm1 k hk)
  · rintro ⟨hnot1, hnotm1⟩
    push Not at hnot1 hnotm1
    have hlt1 : |a + b| < |c + d| := by
      rcases sl2zAntoineProd_vec_sign 1 (Or.inl rfl) ks hne with ⟨hall1, _⟩ | ⟨_, hlt⟩
      · rcases hnot1 with ⟨k, hk, hne1⟩; exact absurd (hall1 k hk) hne1
      · simpa [one_mul] using hlt
    have hltm1 : |-a + b| < |-c + d| := by
      rcases sl2zAntoineProd_vec_sign (-1) (Or.inr rfl) ks hne with ⟨hallm1, _⟩ | ⟨_, hlt⟩
      · rcases hnotm1 with ⟨k, hk, hne1⟩; exact absurd (hallm1 k hk) hne1
      · simpa [neg_one_mul] using hlt
    obtain ⟨hc_ne, hcd_lt⟩ := sl2zAntoineProd_bottom_row ks hks hne
    change c ≠ 0 at hc_ne
    change |c| < |d| at hcd_lt
    have hd_ne : d ≠ 0 := by
      intro hd0; rw [hd0, abs_zero] at hcd_lt; linarith [abs_nonneg c]
    let f1 : ℤ := -c + (a - d) + b
    let fm1 : ℤ := -c - (a - d) + b
    have hf_neg : f1 * fm1 < 0 := by
      rcases lt_or_gt_of_ne hd_ne with hd_lt | hd_gt
      · have hcd_abs : |c| < -d := by rwa [abs_of_neg hd_lt] at hcd_lt
        have hcd1 : c + d < 0 := by linarith [le_abs_self c]
        have hcd2 : -c + d < 0 := by linarith [neg_le_abs c]
        rw [abs_of_neg hcd1] at hlt1
        rw [abs_of_neg hcd2] at hltm1
        have hf1 : 0 < f1 := by dsimp [f1]; linarith [neg_le_abs (a + b)]
        have hfm1 : fm1 < 0 := by dsimp [fm1]; linarith [le_abs_self (-a + b)]
        exact mul_neg_of_pos_of_neg hf1 hfm1
      · have hcd_abs : |c| < d := by rwa [abs_of_pos hd_gt] at hcd_lt
        have hcd1 : 0 < c + d := by linarith [neg_le_abs c]
        have hcd2 : 0 < -c + d := by linarith [le_abs_self c]
        rw [abs_of_pos hcd1] at hlt1
        rw [abs_of_pos hcd2] at hltm1
        have hf1 : f1 < 0 := by dsimp [f1]; linarith [le_abs_self (a + b)]
        have hfm1 : 0 < fm1 := by dsimp [fm1]; linarith [neg_le_abs (-a + b)]
        exact mul_neg_of_neg_of_pos hf1 hfm1
    by_contra hle
    have hle' : (a + d) ^ 2 ≤ 4 := not_lt.mp hle
    have hid1 : 4 * c * f1 = -(2 * c - (a - d)) ^ 2 + ((a + d) ^ 2 - 4) := by
      dsimp [f1]; linear_combination -4 * hdet
    have hid2 : 4 * c * fm1 = -(2 * c + (a - d)) ^ 2 + ((a + d) ^ 2 - 4) := by
      dsimp [fm1]; linear_combination -4 * hdet
    have h1 : 4 * c * f1 ≤ 0 := by nlinarith [sq_nonneg (2 * c - (a - d))]
    have h2 : 4 * c * fm1 ≤ 0 := by nlinarith [sq_nonneg (2 * c + (a - d))]
    have hnonneg : 0 ≤ 16 * c ^ 2 * (f1 * fm1) := by
      have heq : 16 * c ^ 2 * (f1 * fm1) = (4 * c * f1) * (4 * c * fm1) := by ring
      rw [heq]; exact mul_nonneg_of_nonpos_of_nonpos h1 h2
    have hc2_pos : 0 < 16 * c ^ 2 := mul_pos (by norm_num) (sq_pos_iff.mpr hc_ne)
    have hneg : 16 * c ^ 2 * (f1 * fm1) < 0 := mul_neg_of_pos_of_neg hc2_pos hf_neg
    omega

/-- Positive example (`prlv1.tex:379–385, 430–431`): the $z_5$ normal-form matrix
$\mathsf{B}\mathsf{A}^{-2}\mathsf{B}\mathsf{A}$ (`s₁ = true, s₂ = false, ks = [-2, 1]`) is
hyperbolic. -/
theorem isHyperbolicAction_zigZagComposedWord_five :
    IsHyperbolicAction (antoineWordMatrix true false [-2, 1]) := by
  rw [isHyperbolicAction_antoineWordMatrix_iff (by decide) (by decide) (by simp)]
  refine ⟨fun h => by have := h (-2) (by simp); norm_num at this,
    fun h => by have := h (-2) (by simp); norm_num at this⟩

end Papers.arxiv_0807_2619
