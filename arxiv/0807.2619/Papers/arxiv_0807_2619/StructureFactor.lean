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
public import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Algebra.Field.GeomSum

/-!
# Discrete Fourier Transform and Structure Factor (Eq. (10) and Fig. 3)

This module formalizes the ternary phase assignment, discrete Fourier transform (Eq. (10)), and
structure factor from Barriuso, Monzón, Sánchez-Soto, and Costa, *Escherlike quasiperiodic
heterostructures* (`arXiv:0807.2619v1`, lines 402–425):

1. Unit-circle and cube-root-of-unity properties of the ternary phase assignment `letterPhase`.
2. Periodicity, nonnegativity, and sharp upper bound $|F_k|^2 \le L^2$ for `structureFactor`.
3. Canonical bridge identifying `wordDFT` with `ZMod.dft` on $\mathbb{Z}/L\mathbb{Z}$.
4. Parseval's identity $\sum_{k=0}^{L-1} |F_k|^2 = L^2$, normalized structure factor in $[0, 1]$
   (Fig. 3), and the exact total power spectrum $3600$ for the 60-letter word `zigZagTotalWord 8`.

All results in this module are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_0807_2619

open Complex
open scoped ComplexConjugate

/-! ## 1. Ternary Phase Assignment and Basic DFT / Structure Factor Properties -/

/-- Each ternary phase value $f_n \in \{1, e^{2\pi i/3}, e^{-2\pi i/3}\}$ is a cube root of unity.

Source correspondence: `prlv1.tex:413–415`. -/
theorem letterPhase_pow_three (l : Letter) : letterPhase l ^ 3 = 1 := by
  cases l <;>
    simp only [letterPhase_B, letterPhase_A, letterPhase_AInv, one_pow, ← Complex.exp_nat_mul]
  · have h : (3 : ℕ) * (2 * (Real.pi : ℂ) * I / 3) = 2 * (Real.pi : ℂ) * I := by
      push_cast; ring
    rw [h, Complex.exp_two_pi_mul_I]
  · have h : (3 : ℕ) * (-2 * (Real.pi : ℂ) * I / 3) = -(2 * (Real.pi : ℂ) * I) := by
      push_cast; ring
    rw [h, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one]

/-- Each ternary phase value $f_n$ lies on the unit circle ($|f_n| = 1$).

Source correspondence: `prlv1.tex:413–415`. -/
@[simp] theorem norm_letterPhase (l : Letter) : ‖letterPhase l‖ = 1 := by
  have h : ‖letterPhase l‖ ^ 3 = (1 : ℝ) ^ 3 := by
    rw [← norm_pow, letterPhase_pow_three, norm_one, one_pow]
  exact (Odd.strictMono_pow (by decide : Odd 3)).injective h

/-- Inverting a letter conjugates its ternary phase assignment.

Source correspondence: `prlv1.tex:413–415`. -/
theorem letterPhase_inv (l : Letter) : letterPhase l.inv = star (letterPhase l) := by
  cases l <;>
    simp only [Letter.inv_B, Letter.inv_A, Letter.inv_AInv, letterPhase_B, letterPhase_A,
      letterPhase_AInv, star_one]
  · rw [Complex.star_def, ← Complex.exp_conj]; congr 1
    simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]; ring
  · rw [Complex.star_def, ← Complex.exp_conj]; congr 1
    simp only [map_div₀, map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I]; ring

/-- Within the length of a word $W$, every term of the phase sequence $f_n$ has unit modulus.

Source correspondence: `prlv1.tex:413–416`. -/
theorem norm_wordPhaseSeq (W : Word) {n : ℕ} (hn : n < W.length) :
    ‖wordPhaseSeq W n‖ = 1 := by
  rw [wordPhaseSeq_def, List.getElem?_eq_getElem hn]
  exact norm_letterPhase W[n]

/-- Periodicity of the discrete Fourier transform $F_{k+L} = F_k$ with period
$L = W.\mathrm{length}$.

Source correspondence: `prlv1.tex:416–420`, Eq. (10). -/
theorem wordDFT_add_length (W : Word) (k : ℕ) :
    wordDFT W (k + W.length) = wordDFT W k := by
  by_cases hL : W.length = 0
  · simp [wordDFT_def, hL]
  · have hLc : (W.length : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hL
    rw [wordDFT_def, wordDFT_def]
    refine Finset.sum_congr rfl fun n _ => ?_
    congr 1
    have hexp :
        -(2 * (Real.pi : ℂ) * I * ((k + W.length : ℕ) : ℂ) * (n : ℂ) / (W.length : ℂ)) =
          -(2 * (Real.pi : ℂ) * I * (k : ℂ) * (n : ℂ) / (W.length : ℂ)) +
            (-(n : ℤ) : ℤ) * (2 * (Real.pi : ℂ) * I) := by
      push_cast; field_simp [hLc]; ring
    rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Periodicity of the structure factor $|F_{k+L}|^2 = |F_k|^2$ with period
$L = W.\mathrm{length}$.

Source correspondence: `prlv1.tex:416–421`, Eq. (10). -/
theorem structureFactor_add_length (W : Word) (k : ℕ) :
    structureFactor W (k + W.length) = structureFactor W k := by
  simp [wordDFT_add_length]

/-- Nonnegativity of the structure factor $|F_k|^2 \ge 0$.

Source correspondence: `prlv1.tex:420–421`. -/
theorem structureFactor_nonneg (W : Word) (k : ℕ) : 0 ≤ structureFactor W k := by
  rw [structureFactor_apply]; positivity

private lemma norm_exp_dft_kernel (L k n : ℕ) :
    ‖Complex.exp (-(2 * (Real.pi : ℂ) * I * (k : ℂ) * (n : ℂ) / (L : ℂ)))‖ = 1 := by
  have h :
      -(2 * (Real.pi : ℂ) * I * (k : ℂ) * (n : ℂ) / (L : ℂ)) =
        ((-(2 * Real.pi * (k : ℝ) * (n : ℝ) / (L : ℝ)) : ℝ) : ℂ) * I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

/-- Sharp upper bound $|F_k|^2 \le L^2$ for the structure factor of a word of length $L$.

Source correspondence: `prlv1.tex:416–421`, Eq. (10). -/
theorem structureFactor_le_length_sq (W : Word) (k : ℕ) :
    structureFactor W k ≤ (W.length : ℝ) ^ 2 := by
  rw [structureFactor_apply, wordDFT_def]
  have hle :
      ‖∑ n ∈ Finset.range W.length,
          wordPhaseSeq W n *
            Complex.exp (-(2 * (Real.pi : ℂ) * I * (k : ℂ) * (n : ℂ) / (W.length : ℂ)))‖ ≤
        (W.length : ℝ) := by
    calc
      ‖∑ n ∈ Finset.range W.length,
          wordPhaseSeq W n *
            Complex.exp (-(2 * (Real.pi : ℂ) * I * (k : ℂ) * (n : ℂ) / (W.length : ℂ)))‖
        ≤ ∑ n ∈ Finset.range W.length,
            ‖wordPhaseSeq W n *
              Complex.exp (-(2 * (Real.pi : ℂ) * I * (k : ℂ) * (n : ℂ) / (W.length : ℂ)))‖ :=
          norm_sum_le _ _
      _ = ∑ n ∈ Finset.range W.length, (1 : ℝ) := by
          refine Finset.sum_congr rfl fun n hn => ?_
          rw [norm_mul, norm_wordPhaseSeq W (Finset.mem_range.mp hn),
            norm_exp_dft_kernel, mul_one]
      _ = (W.length : ℝ) := by simp
  exact pow_le_pow_left₀ (norm_nonneg _) hle 2

/-! ## 2. Canonical `ZMod.dft` Bridge and Parseval's Identity -/

/-- View the word phase sequence $f_n$ as a periodic function on $\mathbb{Z}/L\mathbb{Z}$ via
$j \mapsto f_{j.\mathrm{val}}$.

Source correspondence: `prlv1.tex:413–420`, Eq. (10). -/
noncomputable def wordPhaseZMod (W : Word) : ZMod W.length → ℂ :=
  fun n => wordPhaseSeq W n.val

lemma wordPhaseZMod_def (W : Word) :
    wordPhaseZMod W = fun n => wordPhaseSeq W n.val := by rfl

@[simp] lemma wordPhaseZMod_apply (W : Word) (n : ZMod W.length) :
    wordPhaseZMod W n = wordPhaseSeq W n.val := by rfl

private lemma sum_zmod_eq_sum_range {N : ℕ} [NeZero N] {M : Type*} [AddCommMonoid M]
    (f : ZMod N → M) :
    ∑ j : ZMod N, f j = ∑ n ∈ Finset.range N, f (n : ZMod N) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne N)
  rw [← Fin.sum_univ_eq_sum_range (fun n : ℕ => f (n : ZMod (m + 1))) (m + 1)]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact congrArg f (Fin.cast_val_eq_self j).symm

/-- For any nonempty word $W$ (`[NeZero W.length]`), `wordDFT W k` coincides with Mathlib's
canonical discrete Fourier transform `ZMod.dft (wordPhaseZMod W) (k : ZMod W.length)`.

Source correspondence: `prlv1.tex:416–420`, Eq. (10). -/
theorem wordDFT_eq_zmod_dft (W : Word) [NeZero W.length] (k : ℕ) :
    wordDFT W k = ZMod.dft (wordPhaseZMod W) (k : ZMod W.length) := by
  rw [wordDFT_def, ZMod.dft_apply, sum_zmod_eq_sum_range]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hnL : n < W.length := Finset.mem_range.mp hn
  rw [smul_eq_mul, wordPhaseZMod_apply, ZMod.val_natCast_of_lt hnL, mul_comm]
  congr 1
  have hcast :
      -((n : ZMod W.length) * (k : ZMod W.length)) =
        ((-( (n : ℤ) * (k : ℤ) ) : ℤ) : ZMod W.length) := by
    push_cast; rfl
  rw [hcast, ZMod.stdAddChar_coe]
  congr 1; push_cast; ring

private lemma star_stdAddChar {N : ℕ} [NeZero N] (x : ZMod N) :
    star (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) := by
  have hx : x = ((x.val : ℤ) : ZMod N) := by simp
  rw [hx, ZMod.stdAddChar_coe, ← Int.cast_neg, ZMod.stdAddChar_coe, Complex.star_def,
    ← Complex.exp_conj]
  congr 1
  simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
    Complex.conj_natCast, Int.cast_neg, Int.cast_natCast]
  ring

private lemma sum_norm_sq_zmod_dft {N : ℕ} [NeZero N] (Φ : ZMod N → ℂ) :
    ∑ k : ZMod N, ‖ZMod.dft Φ k‖ ^ 2 = (N : ℝ) * ∑ j : ZMod N, ‖Φ j‖ ^ 2 := by
  apply Complex.ofReal_injective
  push_cast
  have hlhs :
      (∑ k : ZMod N, (‖ZMod.dft Φ k‖ : ℂ) ^ 2) =
        ∑ k : ZMod N, ZMod.dft Φ k * star (ZMod.dft Φ k) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Complex.star_def, Complex.mul_conj']
  have hrhs :
      ((N : ℂ) * ∑ j : ZMod N, (‖Φ j‖ : ℂ) ^ 2) =
        (N : ℂ) * ∑ j : ZMod N, Φ j * star (Φ j) := by
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.star_def, Complex.mul_conj']
  rw [hlhs, hrhs]
  simp only [ZMod.dft_apply, smul_eq_mul, star_sum, star_mul, star_stdAddChar]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hswap :
      (∑ x : ZMod N, ∑ k : ZMod N, ∑ y : ZMod N,
        ZMod.stdAddChar (-(x * k)) * Φ x * (star (Φ y) * ZMod.stdAddChar (- -(y * k)))) =
        ∑ x : ZMod N, ∑ y : ZMod N,
          Φ x * star (Φ y) * ∑ k : ZMod N, ZMod.stdAddChar ((y - x) * k) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hmul : ZMod.stdAddChar (-(x * k)) * ZMod.stdAddChar (- -(y * k)) =
        ZMod.stdAddChar ((y - x) * k) := by
      rw [← AddChar.map_add_eq_mul]
      congr 1; ring
    calc
      ZMod.stdAddChar (-(x * k)) * Φ x * (star (Φ y) * ZMod.stdAddChar (- -(y * k)))
        = Φ x * star (Φ y) * (ZMod.stdAddChar (-(x * k)) * ZMod.stdAddChar (- -(y * k))) := by
          ring
      _ = Φ x * star (Φ y) * ZMod.stdAddChar ((y - x) * k) := by rw [hmul]
  rw [hswap]
  have hinner :
      ∀ x : ZMod N,
        (∑ y : ZMod N, Φ x * star (Φ y) * ∑ k : ZMod N, ZMod.stdAddChar ((y - x) * k)) =
          (N : ℂ) * (Φ x * star (Φ x)) := by
    intro x
    have hcongr :
        (∑ y : ZMod N, Φ x * star (Φ y) * ∑ k : ZMod N, ZMod.stdAddChar ((y - x) * k)) =
          ∑ y : ZMod N, if y = x then Φ x * star (Φ y) * (N : ℂ) else 0 := by
      refine Finset.sum_congr rfl fun y _ => ?_
      have horth : (∑ k : ZMod N, ZMod.stdAddChar ((y - x) * k)) =
          if y - x = 0 then (N : ℂ) else 0 := by
        split_ifs with h
        · simp [h]
        · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar N h)
      rw [horth]
      by_cases hyx : y = x
      · simp [hyx]
      · simp [hyx, mt sub_eq_zero.mp hyx]
    rw [hcongr, Finset.sum_ite_eq', ite_eq_left_iff.mpr (fun h => (h (Finset.mem_univ x)).elim)]
    ring
  rw [Finset.sum_congr rfl (fun x _ => hinner x), ← Finset.mul_sum]

/-- Parseval's identity for the structure factor: $\sum_{k=0}^{L-1} |F_k|^2 = L^2$.

Source correspondence: `prlv1.tex:413–421`, Eq. (10). -/
theorem sum_structureFactor_eq_length_sq (W : Word) :
    ∑ k ∈ Finset.range W.length, structureFactor W k = (W.length : ℝ) ^ 2 := by
  by_cases hW : W = []
  · subst hW; simp
  · have : NeZero W.length := ⟨mt List.length_eq_zero_iff.mp hW⟩
    have hlhs :
        (∑ k ∈ Finset.range W.length, structureFactor W k) =
          ∑ k : ZMod W.length, ‖ZMod.dft (wordPhaseZMod W) k‖ ^ 2 := by
      rw [sum_zmod_eq_sum_range]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [structureFactor_apply, wordDFT_eq_zmod_dft]
    have hrhs : (∑ j : ZMod W.length, ‖wordPhaseZMod W j‖ ^ 2) = (W.length : ℝ) := by
      have hterm : ∀ j : ZMod W.length, ‖wordPhaseZMod W j‖ ^ 2 = 1 := fun j => by
        rw [wordPhaseZMod_apply, norm_wordPhaseSeq W (ZMod.val_lt j), one_pow]
      rw [Finset.sum_congr rfl fun j _ => hterm j]
      simp
    rw [hlhs, sum_norm_sq_zmod_dft, hrhs, sq]

/-! ## 3. Normalized Structure Factor and 60-Letter Zig-Zag Word (Fig. 3) -/

/-- The normalized structure factor $|F_k|^2 / L^2 \in [0, 1]$ plotted in Fig. 3.

Source correspondence: `prlv1.tex:402–425` (Fig. 3 caption and Eq. (10)). -/
noncomputable def normalizedStructureFactor (W : Word) (k : ℕ) : ℝ :=
  structureFactor W k / (W.length : ℝ) ^ 2

lemma normalizedStructureFactor_def (W : Word) :
    normalizedStructureFactor W = fun k => structureFactor W k / (W.length : ℝ) ^ 2 := by rfl

@[simp] lemma normalizedStructureFactor_apply (W : Word) (k : ℕ) :
    normalizedStructureFactor W k = structureFactor W k / (W.length : ℝ) ^ 2 := by rfl

/-- Periodicity of the normalized structure factor with period $L = W.\mathrm{length}$.

Source correspondence: `prlv1.tex:402–421`, Eq. (10) and Fig. 3. -/
theorem normalizedStructureFactor_add_length (W : Word) (k : ℕ) :
    normalizedStructureFactor W (k + W.length) = normalizedStructureFactor W k := by
  rw [normalizedStructureFactor_apply, normalizedStructureFactor_apply,
    structureFactor_add_length]

/-- Nonnegativity of the normalized structure factor.

Source correspondence: `prlv1.tex:402–421`, Fig. 3. -/
theorem normalizedStructureFactor_nonneg (W : Word) (k : ℕ) :
    0 ≤ normalizedStructureFactor W k := by
  rw [normalizedStructureFactor_apply]
  exact div_nonneg (structureFactor_nonneg W k) (sq_nonneg _)

/-- Upper bound $0 \le |F_k|^2 / L^2 \le 1$ matching the $[0, 1]$-normalized plot in Fig. 3.

Source correspondence: `prlv1.tex:402–421`, Fig. 3. -/
theorem normalizedStructureFactor_le_one (W : Word) (k : ℕ) :
    normalizedStructureFactor W k ≤ 1 := by
  rw [normalizedStructureFactor_apply]
  by_cases hL : W.length = 0
  · simp [hL]
  · have hpos : (0 : ℝ) < (W.length : ℝ) ^ 2 := by positivity
    exact (div_le_one hpos).mpr (structureFactor_le_length_sq W k)

/-- Total normalized power spectrum $\sum_{k=0}^{L-1} |F_k|^2 / L^2 = 1$ for every nonempty
word $W$.

Source correspondence: `prlv1.tex:402–421`, Eq. (10) and Fig. 3. -/
theorem sum_normalizedStructureFactor_eq_one (W : Word) (hW : W ≠ []) :
    ∑ k ∈ Finset.range W.length, normalizedStructureFactor W k = 1 := by
  have hne : ((W.length : ℝ) ^ 2) ≠ 0 :=
    pow_ne_zero 2 (Nat.cast_ne_zero.mpr (mt List.length_eq_zero_iff.mp hW))
  simp_rw [normalizedStructureFactor_apply]
  rw [← Finset.sum_div, sum_structureFactor_eq_length_sq, div_self hne]

/-- Total power spectrum $\sum_{k=0}^{59} |F_k|^2 = 3600$ for the 60-letter word connecting $z_0$
with $z_8$ in Fig. 3.

Source correspondence: `prlv1.tex:402–404` (Fig. 3 caption) and `prlv1.tex:413–425`, Eq. (10). -/
theorem sum_structureFactor_zigZagTotalWord_eight :
    ∑ k ∈ Finset.range 60, structureFactor (zigZagTotalWord 8) k = 3600 := by
  have hlen : (zigZagTotalWord 8).length = 60 := by decide
  rw [← hlen, sum_structureFactor_eq_length_sq, hlen]
  norm_num

/-- Total normalized power spectrum $\sum_{k=0}^{59} |F_k|^2 / 60^2 = 1$ for the 60-letter word
connecting $z_0$ with $z_8$ in Fig. 3.

Source correspondence: `prlv1.tex:402–404` (Fig. 3 caption). -/
theorem sum_normalizedStructureFactor_zigZagTotalWord_eight :
    ∑ k ∈ Finset.range 60, normalizedStructureFactor (zigZagTotalWord 8) k = 1 := by
  have hne : zigZagTotalWord 8 ≠ [] := by decide
  have hlen : (zigZagTotalWord 8).length = 60 := by decide
  rw [← hlen]
  exact sum_normalizedStructureFactor_eq_one (zigZagTotalWord 8) hne

end Papers.arxiv_0807_2619
