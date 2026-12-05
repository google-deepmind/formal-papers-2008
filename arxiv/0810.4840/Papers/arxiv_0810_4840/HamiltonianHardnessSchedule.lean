module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dorit Aharonov, Michael Ben-Or, Fernando G.
   S. L. Brandao, Or Sattath, "The Pursuit of Uniqueness: Extending Valiant-Vazirani Theorem to
   the Probabilistic and Quantum Settings", arXiv:0810.4840, https://arxiv.org/abs/0810.4840,
   DOI: https://doi.org/10.22331/q-2022-03-17-668. Original paper copyright (c) 2008 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import Papers.arxiv_0810_4840.HamiltonianDefs

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Path-Graph Spectral Gaps and Flat Shift-by-1 Quantum Schedules

This module provides the first half of the algebraic machinery for the 1-D `UQMA`-hardness and
`PGQMA`-hardness reductions:

1. **Path-graph spectral gaps** (`pathLaplacian_spectralGap`, `pinnedPath_lowerBound`):
   elementary Cauchy–Schwarz lower bounds (`1 / n²` and `1 / (4 n²)`) on the discrete Dirichlet
   energy of a path graph of length `n`.
2. **Exact `ℚ[√2, i]` primitive gates** (`Gate1Op`, `Bond2Op`): `1`-qubit wire-`0` gates
   `{I, H, X, T, T⁻¹}` and `2`-qubit nearest-neighbor bond gates `{I, SWAP, CT, CT⁻¹}`, with
   unitarity and explicit `QSqrt2I` norm bounds.
3. **Flat shift-by-1 macro schedules** (`MacroOp`, `schedWire0`, `schedBonds`, `evalShiftRounds`,
   `evalMacroOps`): non-overlapping `List.flatMap` schedule compilation with exact prefix
   compositionality (`evalShiftRounds_sched_prefix`).

## Main definitions

- `Gate1Op`, `Bond2Op`, `MacroOp`: primitive shift-schedule operations with exact `QSqrt2I` entries.
- `singleWireEmb`, `adjPairEmb`, `applyWire0`, `applyBond2`: placed primitive gates.
- `schedRounds`, `schedWire0`, `schedBonds`, `evalShiftRounds`, `evalMacroOps`: flat shift-by-1
  schedules and their unitary semantics.

## Main results

- `pathLaplacian_spectralGap`, `pinnedPath_lowerBound`: discrete path Dirichlet energy bounds.
- `evalShiftRounds_sched_prefix`, `evalShiftRounds_sched_total`: exact prefix and total unitary
  compositionality of flat shift-by-1 schedules.
-/

public section

namespace Papers.arxiv_0810_4840

open Cslib Cslib.Quantum Finset
open scoped BigOperators

/-! ### Helper: Computational Basis Extensionality for `Qubits N` -/

/-- Two unitary equivalences on `Qubits N` agreeing on every computational basis ket are equal. -/
theorem qubits_equiv_eq_of_ket {N : ℕ} {f g : Qubits N ≃ₗᵢ[ℂ] Qubits N}
    (h : ∀ x : Fin N → Bool, f (ket x) = g (ket x)) : f = g := by
  ext ψ y
  have hψ : ψ = ∑ x : Fin N → Bool, ψ.ofLp x • ket x := by
    ext z
    simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, ket_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [hψ, map_sum, map_sum]
  simp_rw [map_smul, h]

/-! ### Path-Graph Spectral Gap Inequalities -/

section PathSpectralGap

private theorem finset_sq_sum_le_card_mul_sum_sq {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ a ∈ s, f a) ^ 2 ≤ (s.card : ℝ) * ∑ a ∈ s, f a ^ 2 := by
  have hnn : 0 ≤ ∑ a ∈ s, ∑ b ∈ s, (f a - f b) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hexp : ∑ a ∈ s, ∑ b ∈ s, (f a - f b) ^ 2 =
      2 * (s.card : ℝ) * ∑ a ∈ s, f a ^ 2 - 2 * (∑ a ∈ s, f a) ^ 2 := by
    have h1 : ∀ a b : ι, (f a - f b) ^ 2 = f a ^ 2 + f b ^ 2 - 2 * (f a * f b) := fun a b => by
      ring
    simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul]
    simp only [← Finset.mul_sum]
    ring
  linarith

private theorem norm_sq_sub_le_path_sum {n : ℕ} (x : Fin n → ℂ) (i j : Fin n)
    (hij : i.val ≤ j.val) :
    ‖x j - x i‖ ^ 2 ≤
      (n : ℝ) * ∑ k : Fin (n - 1),
        ‖x ⟨k.val + 1, by omega⟩ - x ⟨k.val, by omega⟩‖ ^ 2 := by
  let d : ℕ → ℂ := fun k =>
    if hk : k + 1 < n then x ⟨k + 1, hk⟩ - x ⟨k, by omega⟩ else 0
  have htel : ∀ m : ℕ, (hm : i.val + m < n) →
      x ⟨i.val + m, hm⟩ - x i = ∑ r ∈ Finset.range m, d (i.val + r) := by
    intro m
    induction m with
    | zero => intro hm; simp
    | succ m ih =>
      intro hm
      rw [Finset.sum_range_succ, ← ih (by omega)]
      have hdm : d (i.val + m) =
          x ⟨i.val + m + 1, by omega⟩ - x ⟨i.val + m, by omega⟩ := by
        simp only [d, show i.val + m + 1 < n by omega, ↓reduceDIte]
      rw [hdm]
      have heq : (⟨i.val + (m + 1), hm⟩ : Fin n) = ⟨i.val + m + 1, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [heq]; ring
  let m := j.val - i.val
  have hm : i.val + m < n := by have := j.isLt; dsimp only [m]; omega
  have hj_eq : j = ⟨i.val + m, hm⟩ := Fin.ext (by dsimp only [m]; omega)
  have hdiff : x j - x i = ∑ r ∈ Finset.range m, d (i.val + r) := by
    rw [hj_eq]; exact htel m hm
  rw [hdiff]
  have h1 : ‖∑ r ∈ Finset.range m, d (i.val + r)‖ ≤
      ∑ r ∈ Finset.range m, ‖d (i.val + r)‖ := norm_sum_le _ _
  have h2 : (∑ r ∈ Finset.range m, ‖d (i.val + r)‖) ^ 2 ≤
      (m : ℝ) * ∑ r ∈ Finset.range m, ‖d (i.val + r)‖ ^ 2 := by
    simpa [Finset.card_range] using
      finset_sq_sum_le_card_mul_sum_sq (Finset.range m) (fun r => ‖d (i.val + r)‖)
  have h3 : ∑ r ∈ Finset.range m, ‖d (i.val + r)‖ ^ 2 ≤
      ∑ k : Fin (n - 1), ‖x ⟨k.val + 1, by omega⟩ - x ⟨k.val, by omega⟩‖ ^ 2 := by
    let shiftEmb : ℕ ↪ ℕ := ⟨fun r => i.val + r, fun a b h => by dsimp only at h; omega⟩
    have hsub : ∑ r ∈ Finset.range m, ‖d (i.val + r)‖ ^ 2 =
        ∑ k ∈ (Finset.range m).map shiftEmb, ‖d k‖ ^ 2 := by
      rw [Finset.sum_map]; rfl
    rw [hsub]
    have hsubset : (Finset.range m).map shiftEmb ⊆ Finset.range (n - 1) := by
      intro k hk
      simp only [Finset.mem_map, Finset.mem_range] at hk ⊢
      obtain ⟨r, hr, rfl⟩ := hk
      change i.val + r < n - 1
      have := j.isLt; dsimp only [m] at hr; omega
    calc ∑ k ∈ (Finset.range m).map shiftEmb, ‖d k‖ ^ 2
        ≤ ∑ k ∈ Finset.range (n - 1), ‖d k‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsubset fun _ _ _ => sq_nonneg _
      _ = ∑ k : Fin (n - 1), ‖d k.val‖ ^ 2 :=
          (Fin.sum_univ_eq_sum_range (fun k => ‖d k‖ ^ 2) (n - 1)).symm
      _ = ∑ k : Fin (n - 1), ‖x ⟨k.val + 1, by omega⟩ - x ⟨k.val, by omega⟩‖ ^ 2 := by
          refine Finset.sum_congr rfl fun k _ => ?_
          simp only [d, show k.val + 1 < n by omega, ↓reduceDIte]
  have hm_le : (m : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (show m ≤ n by have := j.isLt; dsimp only [m]; omega)
  calc ‖∑ r ∈ Finset.range m, d (i.val + r)‖ ^ 2
      ≤ (∑ r ∈ Finset.range m, ‖d (i.val + r)‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ (m : ℝ) * ∑ r ∈ Finset.range m, ‖d (i.val + r)‖ ^ 2 := h2
    _ ≤ (n : ℝ) * ∑ k : Fin (n - 1),
          ‖x ⟨k.val + 1, by omega⟩ - x ⟨k.val, by omega⟩‖ ^ 2 :=
        mul_le_mul hm_le h3 (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg n)

private theorem norm_sq_sub_le_path_sum_any {n : ℕ} (x : Fin n → ℂ) (i j : Fin n) :
    ‖x j - x i‖ ^ 2 ≤
      (n : ℝ) * ∑ k : Fin (n - 1),
        ‖x ⟨k.val + 1, by omega⟩ - x ⟨k.val, by omega⟩‖ ^ 2 := by
  rcases le_total i.val j.val with hij | hji
  · exact norm_sq_sub_le_path_sum x i j hij
  · rw [← norm_neg, neg_sub]
    exact norm_sq_sub_le_path_sum x j i hji

/-- **Path-graph spectral gap for mean-zero vectors**: if `∑ i, x i = 0` on `Fin n` (`n ≥ 1`),
then `(1 / n²) ∑ ‖x i‖² ≤ (1/2) ∑ ‖x (k + 1) - x k‖²`. -/
theorem pathLaplacian_spectralGap {n : ℕ} (hn : 1 ≤ n) (x : Fin n → ℂ)
    (hsum : ∑ i : Fin n, x i = 0) :
    (1 : ℝ) / (n : ℝ) ^ 2 * ∑ i : Fin n, ‖x i‖ ^ 2 ≤
      (1 / 2 : ℝ) * ∑ k : Fin (n - 1),
        ‖x ⟨k.val + 1, by omega⟩ - x ⟨k.val, by omega⟩‖ ^ 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hident : ∑ i : Fin n, ∑ j : Fin n, ‖x j - x i‖ ^ 2 =
      2 * (n : ℝ) * ∑ i : Fin n, ‖x i‖ ^ 2 := by
    have hexp (a b : ℂ) : ‖b - a‖ ^ 2 = ‖b‖ ^ 2 + ‖a‖ ^ 2 - 2 * (b * star a).re := by
      rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.normSq_sub]
      have hre : (b * star a).re = b.re * a.re + b.im * a.im := by
        simp [Complex.mul_re]
      have hre' : (b * (starRingEnd ℂ) a).re = b.re * a.re + b.im * a.im := by
        simp [Complex.mul_re]
      linarith
    simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hcross : ∑ i : Fin n, ∑ j : Fin n, (x j * star (x i)).re = 0 := by
      have h1 : ∑ i : Fin n, ∑ j : Fin n, x j * star (x i) = 0 := by
        simp_rw [← Finset.sum_mul, hsum, zero_mul, Finset.sum_const_zero]
      have h2 := congrArg Complex.re h1
      simpa only [Complex.re_sum, Complex.zero_re] using h2
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hcross,
      mul_zero, sub_zero, ← Finset.mul_sum]
    ring
  have hbound : ∑ i : Fin n, ∑ j : Fin n, ‖x j - x i‖ ^ 2 ≤
      (n : ℝ) ^ 3 * ∑ k : Fin (n - 1),
        ‖x ⟨k.val + 1, by omega⟩ - x ⟨k.val, by omega⟩‖ ^ 2 := by
    calc ∑ i : Fin n, ∑ j : Fin n, ‖x j - x i‖ ^ 2
        ≤ ∑ _i : Fin n, ∑ _j : Fin n,
            (n : ℝ) * ∑ k : Fin (n - 1),
              ‖x ⟨k.val + 1, by omega⟩ - x ⟨k.val, by omega⟩‖ ^ 2 :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
            norm_sq_sub_le_path_sum_any x i j
      _ = (n : ℝ) ^ 3 * ∑ k : Fin (n - 1),
            ‖x ⟨k.val + 1, by omega⟩ - x ⟨k.val, by omega⟩‖ ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  rw [hident] at hbound
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith

/-- **Pinned path-graph lower bound**: for any vertex `v₀ : Fin n` (`n ≥ 1`) and `x : Fin n → ℂ`,
`(1 / (4 n²)) ∑ ‖x i‖² ≤ ‖x v₀‖² + (1/2) ∑ ‖x (k + 1) - x k‖²`. -/
theorem pinnedPath_lowerBound {n : ℕ} (hn : 1 ≤ n) (v₀ : Fin n) (x : Fin n → ℂ) :
    (1 : ℝ) / (4 * (n : ℝ) ^ 2) * ∑ i : Fin n, ‖x i‖ ^ 2 ≤
      ‖x v₀‖ ^ 2 +
      (1 / 2 : ℝ) * ∑ k : Fin (n - 1),
        ‖x ⟨k.val + 1, by omega⟩ - x ⟨k.val, by omega⟩‖ ^ 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hpoint (i : Fin n) :
      ‖x i‖ ^ 2 ≤ 2 * ‖x v₀‖ ^ 2 +
        2 * (n : ℝ) * ∑ k : Fin (n - 1),
          ‖x ⟨k.val + 1, by omega⟩ - x ⟨k.val, by omega⟩‖ ^ 2 := by
    have htri : ‖x i‖ ≤ ‖x v₀‖ + ‖x i - x v₀‖ := by
      simpa [add_sub_cancel] using norm_add_le (x v₀) (x i - x v₀)
    have hsq : ‖x i‖ ^ 2 ≤ 2 * ‖x v₀‖ ^ 2 + 2 * ‖x i - x v₀‖ ^ 2 := by
      have h1 : ‖x i‖ ^ 2 ≤ (‖x v₀‖ + ‖x i - x v₀‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htri 2
      have h2 : 0 ≤ (‖x v₀‖ - ‖x i - x v₀‖) ^ 2 := sq_nonneg _
      nlinarith
    have hpath := norm_sq_sub_le_path_sum_any x v₀ i
    nlinarith
  have hsum : ∑ i : Fin n, ‖x i‖ ^ 2 ≤
      2 * (n : ℝ) * ‖x v₀‖ ^ 2 +
      2 * (n : ℝ) ^ 2 * ∑ k : Fin (n - 1),
        ‖x ⟨k.val + 1, by omega⟩ - x ⟨k.val, by omega⟩‖ ^ 2 := by
    calc ∑ i : Fin n, ‖x i‖ ^ 2
        ≤ ∑ _i : Fin n, (2 * ‖x v₀‖ ^ 2 +
            2 * (n : ℝ) * ∑ k : Fin (n - 1),
              ‖x ⟨k.val + 1, by omega⟩ - x ⟨k.val, by omega⟩‖ ^ 2) :=
          Finset.sum_le_sum fun i _ => hpoint i
      _ = 2 * (n : ℝ) * ‖x v₀‖ ^ 2 +
          2 * (n : ℝ) ^ 2 * ∑ k : Fin (n - 1),
            ‖x ⟨k.val + 1, by omega⟩ - x ⟨k.val, by omega⟩‖ ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  have h2n : 2 * (n : ℝ) ≤ 4 * (n : ℝ) ^ 2 := by nlinarith
  have hnn1 : 0 ≤ ‖x v₀‖ ^ 2 := sq_nonneg _
  nlinarith

end PathSpectralGap

/-! ### Exact `QSqrt2I` Constants and Primitive Shift-Schedule Gates -/

section PrimitiveGates

/-- Exact `0 ∈ ℚ[√2, i]`. -/
@[expose] def qzZero : QSqrt2I := (0, (0, (0, 0)))

/-- Exact `1 ∈ ℚ[√2, i]`. -/
@[expose] def qzOne : QSqrt2I := (1, (0, (0, 0)))

/-- Exact `1 / √2 = (1/2) √2 ∈ ℚ[√2, i]`. -/
@[expose] def qzInvSqrt2 : QSqrt2I := (0, (1 / 2, (0, 0)))

/-- Exact `-1 / √2 ∈ ℚ[√2, i]`. -/
@[expose] def qzNegInvSqrt2 : QSqrt2I := (0, (-(1 / 2), (0, 0)))

/-- Exact `ω = e^{iπ/4} = (1 + i) / √2 ∈ ℚ[√2, i]`. -/
@[expose] def qzOmega : QSqrt2I := (0, (1 / 2, (0, 1 / 2)))

/-- Exact `ω⁻¹ = e^{-iπ/4} = (1 - i) / √2 ∈ ℚ[√2, i]`. -/
@[expose] def qzOmegaConj : QSqrt2I := (0, (1 / 2, (0, -(1 / 2))))

/-- Negate a `QSqrt2I` element. -/
@[expose] def qzNeg (z : QSqrt2I) : QSqrt2I := (-z.1, (-z.2.1, (-z.2.2.1, -z.2.2.2)))

/-- Scale a `QSqrt2I` element by a rational `q`. -/
@[expose] def qzScale (q : ℚ) (z : QSqrt2I) : QSqrt2I :=
  (q * z.1, (q * z.2.1, (q * z.2.2.1, q * z.2.2.2)))

/-- Explicit tuple formula for `qzZero`. -/
theorem qzZero_eq : qzZero = (0, (0, (0, 0))) := rfl
/-- Explicit tuple formula for `qzOne`. -/
theorem qzOne_eq : qzOne = (1, (0, (0, 0))) := rfl
/-- Explicit tuple formula for `qzInvSqrt2`. -/
theorem qzInvSqrt2_eq : qzInvSqrt2 = (0, (1 / 2, (0, 0))) := rfl
/-- Explicit tuple formula for `qzNegInvSqrt2`. -/
theorem qzNegInvSqrt2_eq : qzNegInvSqrt2 = (0, (-(1 / 2), (0, 0))) := rfl
/-- Explicit tuple formula for `qzOmega`. -/
theorem qzOmega_eq : qzOmega = (0, (1 / 2, (0, 1 / 2))) := rfl
/-- Explicit tuple formula for `qzOmegaConj`. -/
theorem qzOmegaConj_eq : qzOmegaConj = (0, (1 / 2, (0, -(1 / 2)))) := rfl
/-- Explicit tuple formula for `qzScale`. -/
theorem qzScale_eq (q : ℚ) (z : QSqrt2I) :
    qzScale q z = (q * z.1, (q * z.2.1, (q * z.2.2.1, q * z.2.2.2))) := rfl

theorem evalQSqrt2I_qzZero : evalQSqrt2I qzZero = 0 := by
  apply Complex.ext <;> simp [evalQSqrt2I_eq, qzZero]

theorem evalQSqrt2I_qzOne : evalQSqrt2I qzOne = 1 := by
  apply Complex.ext <;> simp [evalQSqrt2I_eq, qzOne]

theorem evalQSqrt2I_qzInvSqrt2 : evalQSqrt2I qzInvSqrt2 = ((Real.sqrt 2)⁻¹ : ℝ) := by
  apply Complex.ext
  · simp only [evalQSqrt2I_eq, qzInvSqrt2, Rat.cast_zero, Rat.cast_div, Rat.cast_one,
      Rat.cast_ofNat, zero_add, Complex.ofReal_re]
    have hsq : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    field_simp [hsq]; linarith
  · simp [evalQSqrt2I_eq, qzInvSqrt2]

theorem evalQSqrt2I_qzNeg (z : QSqrt2I) : evalQSqrt2I (qzNeg z) = -evalQSqrt2I z := by
  apply Complex.ext <;> simp [evalQSqrt2I_eq, qzNeg] <;> ring

theorem evalQSqrt2I_qzNegInvSqrt2 : evalQSqrt2I qzNegInvSqrt2 = -((Real.sqrt 2)⁻¹ : ℝ) := by
  rw [show qzNegInvSqrt2 = qzNeg qzInvSqrt2 by simp [qzNegInvSqrt2, qzNeg, qzInvSqrt2],
    evalQSqrt2I_qzNeg, evalQSqrt2I_qzInvSqrt2]

theorem evalQSqrt2I_qzScale (q : ℚ) (z : QSqrt2I) :
    evalQSqrt2I (qzScale q z) = ((q : ℝ) : ℂ) * evalQSqrt2I z := by
  apply Complex.ext <;> simp [evalQSqrt2I_eq, qzScale, Complex.mul_re, Complex.mul_im] <;> ring

theorem normBoundQSqrt2I_qzScale (q : ℚ) (z : QSqrt2I) :
    normBoundQSqrt2I (qzScale q z) = |q| * normBoundQSqrt2I z := by
  simp only [normBoundQSqrt2I_eq, qzScale, abs_mul]; ring

theorem normBoundQSqrt2I_qzNeg (z : QSqrt2I) :
    normBoundQSqrt2I (qzNeg z) = normBoundQSqrt2I z := by
  simp [normBoundQSqrt2I_eq, qzNeg]

theorem evalQSqrt2I_qzOmega_sq : evalQSqrt2I qzOmega * evalQSqrt2I qzOmega = Complex.I := by
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  apply Complex.ext
  · simp [evalQSqrt2I_eq, qzOmega, Complex.mul_re]
  · simp [evalQSqrt2I_eq, qzOmega, Complex.mul_im]; nlinarith

theorem evalQSqrt2I_qzOmegaConj_sq :
    evalQSqrt2I qzOmegaConj * evalQSqrt2I qzOmegaConj = -Complex.I := by
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  apply Complex.ext
  · simp [evalQSqrt2I_eq, qzOmegaConj, Complex.mul_re]
  · simp [evalQSqrt2I_eq, qzOmegaConj, Complex.mul_im]; nlinarith

theorem evalQSqrt2I_qzOmega_mul_conj :
    evalQSqrt2I qzOmega * evalQSqrt2I qzOmegaConj = 1 := by
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  apply Complex.ext
  · simp [evalQSqrt2I_eq, qzOmega, qzOmegaConj, Complex.mul_re]; nlinarith
  · simp [evalQSqrt2I_eq, qzOmega, qzOmegaConj, Complex.mul_im]

theorem conj_evalQSqrt2I_qzOmega :
    (starRingEnd ℂ) (evalQSqrt2I qzOmega) = evalQSqrt2I qzOmegaConj := by
  apply Complex.ext <;> simp [evalQSqrt2I_eq, qzOmega, qzOmegaConj]

theorem conj_evalQSqrt2I_qzOmegaConj :
    (starRingEnd ℂ) (evalQSqrt2I qzOmegaConj) = evalQSqrt2I qzOmega := by
  apply Complex.ext <;> simp [evalQSqrt2I_eq, qzOmega, qzOmegaConj]

theorem star_evalQSqrt2I_qzOmega : star (evalQSqrt2I qzOmega) = evalQSqrt2I qzOmegaConj :=
  conj_evalQSqrt2I_qzOmega

theorem star_evalQSqrt2I_qzOmegaConj : star (evalQSqrt2I qzOmegaConj) = evalQSqrt2I qzOmega :=
  conj_evalQSqrt2I_qzOmegaConj

/-- Primitive `1`-qubit wire-`0` gate applied during T6 (`(W, Q) ↔ (⊗, A)`). -/
inductive Gate1Op : Type
  | id | had | not | tGate | tInv
  deriving DecidableEq, Repr

/-- Exact `QSqrt2I` matrix entry `U_{r, c}` of a `Gate1Op`. -/
@[expose] def Gate1Op.toQSqrt2I : Gate1Op → Bool → Bool → QSqrt2I
  | .id, false, false => qzOne
  | .id, true, true => qzOne
  | .id, _, _ => qzZero
  | .had, true, true => qzNegInvSqrt2
  | .had, _, _ => qzInvSqrt2
  | .not, false, true => qzOne
  | .not, true, false => qzOne
  | .not, _, _ => qzZero
  | .tGate, false, false => qzOne
  | .tGate, true, true => qzOmega
  | .tGate, _, _ => qzZero
  | .tInv, false, false => qzOne
  | .tInv, true, true => qzOmegaConj
  | .tInv, _, _ => qzZero

/-- Exact `QSqrt2I` entries of `Gate1Op.id`. -/
theorem Gate1Op.toQSqrt2I_id (r c : Bool) :
    Gate1Op.id.toQSqrt2I r c = if r = c then qzOne else qzZero := by cases r <;> cases c <;> rfl
/-- Exact `QSqrt2I` entries of `Gate1Op.had`. -/
theorem Gate1Op.toQSqrt2I_had (r c : Bool) :
    Gate1Op.had.toQSqrt2I r c = if r && c then qzNegInvSqrt2 else qzInvSqrt2 := by
  cases r <;> cases c <;> rfl
/-- Exact `QSqrt2I` entries of `Gate1Op.not`. -/
theorem Gate1Op.toQSqrt2I_not (r c : Bool) :
    Gate1Op.not.toQSqrt2I r c = if r ≠ c then qzOne else qzZero := by cases r <;> cases c <;> rfl
/-- Exact `QSqrt2I` entries of `Gate1Op.tGate`. -/
theorem Gate1Op.toQSqrt2I_tGate (r c : Bool) :
    Gate1Op.tGate.toQSqrt2I r c = if r = c then (if r then qzOmega else qzOne) else qzZero := by
  cases r <;> cases c <;> rfl
/-- Exact `QSqrt2I` entries of `Gate1Op.tInv`. -/
theorem Gate1Op.toQSqrt2I_tInv (r c : Bool) :
    Gate1Op.tInv.toQSqrt2I r c = if r = c then (if r then qzOmegaConj else qzOne) else qzZero := by
  cases r <;> cases c <;> rfl

theorem Gate1Op.normBound_le (v : Gate1Op) (r c : Bool) :
    normBoundQSqrt2I (v.toQSqrt2I r c) ≤ 2 := by
  cases v <;> cases r <;> cases c <;>
    norm_num [Gate1Op.toQSqrt2I, normBoundQSqrt2I_eq, qzZero, qzOne, qzInvSqrt2, qzNegInvSqrt2,
      qzOmega, qzOmegaConj]

/-- Exact `2 × 2` complex matrix of a `Gate1Op`. -/
@[expose] noncomputable def Gate1Op.toMatrix (v : Gate1Op) : Matrix Bool Bool ℂ :=
  fun r c => evalQSqrt2I (v.toQSqrt2I r c)

/-- Entry formula for `Gate1Op.toMatrix`. -/
theorem Gate1Op.toMatrix_apply (v : Gate1Op) (r c : Bool) :
    v.toMatrix r c = evalQSqrt2I (v.toQSqrt2I r c) := rfl

theorem Gate1Op.toMatrix_mem_unitaryGroup (v : Gate1Op) :
    v.toMatrix ∈ Matrix.unitaryGroup Bool ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  have h2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 1 / 2 := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
  ext r c
  cases v <;> cases r <;> cases c <;>
    simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Fintype.sum_bool, Gate1Op.toMatrix, Gate1Op.toQSqrt2I, Matrix.one_apply_eq,
      Matrix.one_apply_ne, ne_eq, Bool.false_eq_true, Bool.true_eq_false, not_false_eq_true,
      evalQSqrt2I_qzZero, evalQSqrt2I_qzOne, evalQSqrt2I_qzInvSqrt2, evalQSqrt2I_qzNegInvSqrt2,
      Complex.star_def, map_zero, map_one, map_neg, Complex.conj_ofReal,
      conj_evalQSqrt2I_qzOmega, conj_evalQSqrt2I_qzOmegaConj, evalQSqrt2I_qzOmega_mul_conj,
      mul_zero, zero_mul, add_zero, zero_add, mul_one, neg_mul, mul_neg, neg_neg, h2]
  all_goals first
    | (rw [mul_comm, evalQSqrt2I_qzOmega_mul_conj])
    | norm_num

/-- Unitary `Gate 1` associated to a `Gate1Op`. -/
@[expose] noncomputable def Gate1Op.toGate (v : Gate1Op) : Gate 1 :=
  ⟨v.toMatrix.submatrix (Equiv.funUnique (Fin 1) Bool) (Equiv.funUnique (Fin 1) Bool),
    Matrix.submatrix_equiv_mem_unitary.mpr v.toMatrix_mem_unitaryGroup⟩

/-- Wire embedding of a single qubit `k < N` into `Fin N`. -/
@[expose] def singleWireEmb (N k : ℕ) (hk : k < N) : Fin 1 ↪ Fin N where
  toFun _ := ⟨k, hk⟩
  inj' i j _ := Subsingleton.elim i j

/-- Apply `Gate1Op` on wire `k < N` of an `N`-qubit register. -/
@[expose] noncomputable def applyWire (N k : ℕ) (hk : k < N) (v : Gate1Op) :
    Qubits N ≃ₗᵢ[ℂ] Qubits N :=
  (PlacedGate.mk 1 v.toGate (singleWireEmb N k hk)).eval

/-- Apply `Gate1Op` on wire `0` of an `N`-qubit register (`N ≥ 2`). -/
@[expose] noncomputable def applyWire0 (N : ℕ) (hN : 2 ≤ N) (v : Gate1Op) :
    Qubits N ≃ₗᵢ[ℂ] Qubits N :=
  applyWire N 0 (by omega) v

/-- `applyWire0` is `applyWire` at wire index `0`. -/
theorem applyWire0_eq (N : ℕ) (hN : 2 ≤ N) (v : Gate1Op) :
    applyWire0 N hN v = applyWire N 0 (by omega) v := rfl

theorem applyWire_ket_apply (N k : ℕ) (hk : k < N) (v : Gate1Op) (x y : Fin N → Bool) :
    (applyWire N k hk v (ket x)).ofLp y =
      if ∀ j : Fin N, j.val ≠ k → y j = x j then
        v.toMatrix (y ⟨k, hk⟩) (x ⟨k, hk⟩)
      else 0 := by
  unfold applyWire
  rw [PlacedGate.eval_ket_apply, PlacedGate.matrix_apply]
  have hiff : (∀ j : Fin N, (¬∃ i : Fin 1, singleWireEmb N k hk i = j) → y j = x j) ↔
      ∀ j : Fin N, j.val ≠ k → y j = x j := by
    constructor <;> intro h j hj
    · exact h j fun ⟨_, hi⟩ => hj (congrArg Fin.val hi).symm
    · exact h j fun h0 => hj ⟨0, Fin.ext h0.symm⟩
  by_cases hc : ∀ j : Fin N, j.val ≠ k → y j = x j
  · rw [ite_eq_left (hiff.mpr hc), ite_eq_left hc]; rfl
  · rw [ite_eq_right (fun h => hc (hiff.mp h)), ite_eq_right hc]

theorem applyWire0_ket_apply (N : ℕ) (hN : 2 ≤ N) (v : Gate1Op) (x y : Fin N → Bool) :
    (applyWire0 N hN v (ket x)).ofLp y =
      if ∀ j : Fin N, j.val ≠ 0 → y j = x j then
        v.toMatrix (y ⟨0, by omega⟩) (x ⟨0, by omega⟩)
      else 0 :=
  applyWire_ket_apply N 0 (by omega) v x y

private theorem applyWire0_diag_ket (N : ℕ) (hN : 2 ≤ N) (v : Gate1Op) (ph : Bool → ℂ)
    (hdiag : ∀ b, v.toMatrix b b = ph b) (hoff : ∀ r c, r ≠ c → v.toMatrix r c = 0)
    (x : Fin N → Bool) :
    applyWire0 N hN v (ket x) = ph (x ⟨0, by omega⟩) • ket x := by
  ext y
  rw [applyWire0_ket_apply, WithLp.ofLp_smul, Pi.smul_apply, ket_apply, smul_eq_mul]
  by_cases hy : y = x
  · subst y; rw [ite_eq_left rfl, ite_eq_left (fun _ _ => rfl), mul_one, hdiag]
  · rw [ite_eq_right hy, mul_zero]; split_ifs with hc
    · refine hoff _ _ fun heq => hy (funext fun j => ?_)
      by_cases hj : j.val = 0
      · have hj0 : j = ⟨0, by omega⟩ := Fin.ext hj; rw [hj0]; exact heq
      · exact hc j hj
    · rfl

theorem applyWire0_id (N : ℕ) (hN : 2 ≤ N) :
    applyWire0 N hN .id = LinearIsometryEquiv.refl ℂ _ :=
  qubits_equiv_eq_of_ket fun x => by
    simpa using applyWire0_diag_ket N hN .id (fun _ => 1)
      (fun b => by cases b <;> simp [Gate1Op.toMatrix, Gate1Op.toQSqrt2I, evalQSqrt2I_qzOne])
      (fun r c h => by
        cases r <;> cases c <;>
          simp_all [Gate1Op.toMatrix, Gate1Op.toQSqrt2I, evalQSqrt2I_qzZero]) x

theorem applyWire0_not_ket (N : ℕ) (hN : 2 ≤ N) (x : Fin N → Bool) :
    applyWire0 N hN .not (ket x) =
      ket (Function.update x ⟨0, by omega⟩ (!x ⟨0, by omega⟩)) := by
  ext y
  rw [applyWire0_ket_apply, ket_apply]
  by_cases hy : y = Function.update x ⟨0, by omega⟩ (!x ⟨0, by omega⟩)
  · subst y
    rw [ite_eq_left rfl, ite_eq_left (fun j hj => by
      rw [Function.update_of_ne (fun h => hj (congrArg Fin.val h))])]
    simp only [Function.update_self]
    cases x ⟨0, by omega⟩ <;> simp [Gate1Op.toMatrix, Gate1Op.toQSqrt2I, evalQSqrt2I_qzOne]
  · rw [ite_eq_right hy]; split_ifs with hc
    · have h0 : y ⟨0, by omega⟩ ≠ !x ⟨0, by omega⟩ := by
        intro heq; apply hy; funext j
        by_cases hj : j.val = 0
        · have hj0 : j = ⟨0, by omega⟩ := Fin.ext hj; rw [hj0, Function.update_self]; exact heq
        · rw [Function.update_of_ne (fun h => hj (congrArg Fin.val h))]; exact hc j hj
      cases h1 : y ⟨0, by omega⟩ <;> cases h2 : x ⟨0, by omega⟩ <;>
        simp_all [Gate1Op.toMatrix, Gate1Op.toQSqrt2I, evalQSqrt2I_qzZero]
    · rfl

theorem applyWire0_tGate_ket (N : ℕ) (hN : 2 ≤ N) (x : Fin N → Bool) :
    applyWire0 N hN .tGate (ket x) =
      (if x ⟨0, by omega⟩ then evalQSqrt2I qzOmega else 1) • ket x :=
  applyWire0_diag_ket N hN .tGate (fun b => if b then evalQSqrt2I qzOmega else 1)
    (fun b => by cases b <;> simp [Gate1Op.toMatrix, Gate1Op.toQSqrt2I, evalQSqrt2I_qzOne])
    (fun r c h => by
      cases r <;> cases c <;> simp_all [Gate1Op.toMatrix, Gate1Op.toQSqrt2I, evalQSqrt2I_qzZero]) x

theorem applyWire0_tInv_ket (N : ℕ) (hN : 2 ≤ N) (x : Fin N → Bool) :
    applyWire0 N hN .tInv (ket x) =
      (if x ⟨0, by omega⟩ then evalQSqrt2I qzOmegaConj else 1) • ket x :=
  applyWire0_diag_ket N hN .tInv (fun b => if b then evalQSqrt2I qzOmegaConj else 1)
    (fun b => by cases b <;> simp [Gate1Op.toMatrix, Gate1Op.toQSqrt2I, evalQSqrt2I_qzOne])
    (fun r c h => by
      cases r <;> cases c <;> simp_all [Gate1Op.toMatrix, Gate1Op.toQSqrt2I, evalQSqrt2I_qzZero]) x

/-- Primitive `2`-qubit bond gate applied during T1 (`(A, Q) ↔ (D, A)`). -/
inductive Bond2Op : Type
  | id | swap | ct | ctInv
  deriving DecidableEq, Repr

/-- Exact `QSqrt2I` matrix entry `U_{(r₁, r₂), (c₁, c₂)}` of a `Bond2Op`. -/
@[expose] def Bond2Op.toQSqrt2I : Bond2Op → Bool × Bool → Bool × Bool → QSqrt2I
  | .id, (r1, r2), (c1, c2) => if r1 = c1 ∧ r2 = c2 then qzOne else qzZero
  | .swap, (r1, r2), (c1, c2) => if r1 = c2 ∧ r2 = c1 then qzOne else qzZero
  | .ct, (true, true), (true, true) => qzOmega
  | .ct, (r1, r2), (c1, c2) => if r1 = c1 ∧ r2 = c2 then qzOne else qzZero
  | .ctInv, (true, true), (true, true) => qzOmegaConj
  | .ctInv, (r1, r2), (c1, c2) => if r1 = c1 ∧ r2 = c2 then qzOne else qzZero

/-- Exact `QSqrt2I` entries of `Bond2Op.id`. -/
theorem Bond2Op.toQSqrt2I_id (r c : Bool × Bool) :
    Bond2Op.id.toQSqrt2I r c = if r.1 = c.1 ∧ r.2 = c.2 then qzOne else qzZero := rfl
/-- Exact `QSqrt2I` entries of `Bond2Op.swap`. -/
theorem Bond2Op.toQSqrt2I_swap (r c : Bool × Bool) :
    Bond2Op.swap.toQSqrt2I r c = if r.1 = c.2 ∧ r.2 = c.1 then qzOne else qzZero := rfl
/-- Exact `QSqrt2I` entries of `Bond2Op.ct`. -/
theorem Bond2Op.toQSqrt2I_ct (r c : Bool × Bool) :
    Bond2Op.ct.toQSqrt2I r c = if r = (true, true) ∧ c = (true, true) then qzOmega
      else if r.1 = c.1 ∧ r.2 = c.2 then qzOne else qzZero := by
  rcases r with ⟨_ | _, _ | _⟩ <;> rcases c with ⟨_ | _, _ | _⟩ <;> rfl
/-- Exact `QSqrt2I` entries of `Bond2Op.ctInv`. -/
theorem Bond2Op.toQSqrt2I_ctInv (r c : Bool × Bool) :
    Bond2Op.ctInv.toQSqrt2I r c = if r = (true, true) ∧ c = (true, true) then qzOmegaConj
      else if r.1 = c.1 ∧ r.2 = c.2 then qzOne else qzZero := by
  rcases r with ⟨_ | _, _ | _⟩ <;> rcases c with ⟨_ | _, _ | _⟩ <;> rfl

theorem Bond2Op.normBound_le (u : Bond2Op) (r c : Bool × Bool) :
    normBoundQSqrt2I (u.toQSqrt2I r c) ≤ 2 := by
  cases u <;> rcases r with ⟨r1, r2⟩ <;> rcases c with ⟨c1, c2⟩ <;>
    cases r1 <;> cases r2 <;> cases c1 <;> cases c2 <;>
    norm_num [Bond2Op.toQSqrt2I, normBoundQSqrt2I_eq, qzZero, qzOne, qzOmega, qzOmegaConj]

/-- Exact `4 × 4` complex matrix of a `Bond2Op`. -/
@[expose] noncomputable def Bond2Op.toMatrix (u : Bond2Op) :
    Matrix (Bool × Bool) (Bool × Bool) ℂ :=
  fun r c => evalQSqrt2I (u.toQSqrt2I r c)

/-- Entry formula for `Bond2Op.toMatrix`. -/
theorem Bond2Op.toMatrix_apply (u : Bond2Op) (r c : Bool × Bool) :
    u.toMatrix r c = evalQSqrt2I (u.toQSqrt2I r c) := rfl

theorem Bond2Op.toMatrix_mem_unitaryGroup (u : Bond2Op) :
    u.toMatrix ∈ Matrix.unitaryGroup (Bool × Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext ⟨r1, r2⟩ ⟨c1, c2⟩
  cases u <;> cases r1 <;> cases r2 <;> cases c1 <;> cases c2 <;>
    simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Fintype.sum_prod_type, Fintype.sum_bool, Bond2Op.toMatrix, Bond2Op.toQSqrt2I,
      Matrix.one_apply, Prod.mk.injEq, and_self, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false,
      and_false, false_and, evalQSqrt2I_qzZero, evalQSqrt2I_qzOne, star_evalQSqrt2I_qzOmega,
      star_evalQSqrt2I_qzOmegaConj, evalQSqrt2I_qzOmega_mul_conj, star_zero, star_one, mul_zero,
      zero_mul, add_zero, zero_add, mul_one]
  rw [mul_comm, evalQSqrt2I_qzOmega_mul_conj]

/-- Equiv `(Fin 2 → Bool) ≃ Bool × Bool`. -/
@[expose] def fin2BoolEquiv : (Fin 2 → Bool) ≃ Bool × Bool where
  toFun f := (f 0, f 1)
  invFun p i := if i = 0 then p.1 else p.2
  left_inv f := funext fun i => by fin_cases i <;> rfl
  right_inv p := by rcases p with ⟨a, b⟩; rfl

/-- Unitary `Gate 2` associated to a `Bond2Op`. -/
@[expose] noncomputable def Bond2Op.toGate (u : Bond2Op) : Gate 2 :=
  ⟨u.toMatrix.submatrix fin2BoolEquiv fin2BoolEquiv,
    Matrix.submatrix_equiv_mem_unitary.mpr u.toMatrix_mem_unitaryGroup⟩

/-- Wire embedding of adjacent qubits `(k, k + 1)` into `Fin N`. -/
@[expose] def adjPairEmb (N k : ℕ) (hk : k + 1 < N) : Fin 2 ↪ Fin N where
  toFun i := if i = 0 then ⟨k, by omega⟩ else ⟨k + 1, hk⟩
  inj' i j hij := by
    fin_cases i <;> fin_cases j <;> simp_all [Fin.ext_iff]

/-- Apply `Bond2Op` on adjacent wires `(k, k + 1)` of an `N`-qubit register. -/
@[expose] noncomputable def applyBond2 (N k : ℕ) (hk : k + 1 < N) (u : Bond2Op) :
    Qubits N ≃ₗᵢ[ℂ] Qubits N :=
  (PlacedGate.mk 2 u.toGate (adjPairEmb N k hk)).eval

/-- Swap bits at adjacent positions `(k, k + 1)` in a bitstring `x : Fin N → Bool`. -/
@[expose] def swapAdjBits {N : ℕ} (k : ℕ) (hk : k + 1 < N) (x : Fin N → Bool) : Fin N → Bool :=
  Function.update (Function.update x ⟨k, by omega⟩ (x ⟨k + 1, hk⟩)) ⟨k + 1, hk⟩ (x ⟨k, by omega⟩)

/-- Explicit update formula for `swapAdjBits`. -/
theorem swapAdjBits_eq {N : ℕ} (k : ℕ) (hk : k + 1 < N) (x : Fin N → Bool) :
    swapAdjBits k hk x =
      Function.update (Function.update x ⟨k, by omega⟩ (x ⟨k + 1, hk⟩))
        ⟨k + 1, hk⟩ (x ⟨k, by omega⟩) := rfl

theorem applyBond2_ket_apply (N k : ℕ) (hk : k + 1 < N) (u : Bond2Op) (x y : Fin N → Bool) :
    (applyBond2 N k hk u (ket x)).ofLp y =
      if ∀ j : Fin N, j.val ≠ k → j.val ≠ k + 1 → y j = x j then
        u.toMatrix (y ⟨k, by omega⟩, y ⟨k + 1, hk⟩) (x ⟨k, by omega⟩, x ⟨k + 1, hk⟩)
      else 0 := by
  unfold applyBond2
  rw [PlacedGate.eval_ket_apply, PlacedGate.matrix_apply]
  have h0_eq : adjPairEmb N k hk 0 = ⟨k, by omega⟩ := rfl
  have h1_eq : adjPairEmb N k hk 1 = ⟨k + 1, hk⟩ := rfl
  have hiff : (∀ j : Fin N, (¬∃ i : Fin 2, adjPairEmb N k hk i = j) → y j = x j) ↔
      ∀ j : Fin N, j.val ≠ k → j.val ≠ k + 1 → y j = x j := by
    constructor <;> intro h j
    · intro h1 h2
      exact h j fun ⟨i, hi⟩ => by
        fin_cases i
        · change (adjPairEmb N k hk) 0 = j at hi; rw [h0_eq] at hi
          exact h1 (congrArg Fin.val hi).symm
        · change (adjPairEmb N k hk) 1 = j at hi; rw [h1_eq] at hi
          exact h2 (congrArg Fin.val hi).symm
    · intro hj
      exact h j (fun h0 => hj ⟨0, by rw [h0_eq]; exact Fin.ext h0.symm⟩)
        (fun h1 => hj ⟨1, by rw [h1_eq]; exact Fin.ext h1.symm⟩)
  by_cases hc : ∀ j : Fin N, j.val ≠ k → j.val ≠ k + 1 → y j = x j
  · rw [ite_eq_left (hiff.mpr hc), ite_eq_left hc]; rfl
  · rw [ite_eq_right (fun h => hc (hiff.mp h)), ite_eq_right hc]

private theorem applyBond2_diag_ket (N k : ℕ) (hk : k + 1 < N) (u : Bond2Op)
    (ph : Bool × Bool → ℂ) (hdiag : ∀ p, u.toMatrix p p = ph p)
    (hoff : ∀ r c, r ≠ c → u.toMatrix r c = 0) (x : Fin N → Bool) :
    applyBond2 N k hk u (ket x) = ph (x ⟨k, by omega⟩, x ⟨k + 1, hk⟩) • ket x := by
  ext y; rw [applyBond2_ket_apply, WithLp.ofLp_smul, Pi.smul_apply, ket_apply, smul_eq_mul]
  by_cases hy : y = x
  · subst y; rw [ite_eq_left rfl, ite_eq_left (fun _ _ _ => rfl), mul_one, hdiag]
  · rw [ite_eq_right hy, mul_zero]; split_ifs with hc
    · refine hoff _ _ fun heq => hy (funext fun j => ?_)
      by_cases hj1 : j.val = k
      · have hj : j = ⟨k, by omega⟩ := Fin.ext hj1; rw [hj]; exact (Prod.mk.inj heq).1
      · by_cases hj2 : j.val = k + 1
        · have hj : j = ⟨k + 1, hk⟩ := Fin.ext hj2; rw [hj]; exact (Prod.mk.inj heq).2
        · exact hc j hj1 hj2
    · rfl

theorem applyBond2_id (N k : ℕ) (hk : k + 1 < N) :
    applyBond2 N k hk .id = LinearIsometryEquiv.refl ℂ _ :=
  qubits_equiv_eq_of_ket fun x => by
    simpa using applyBond2_diag_ket N k hk .id (fun _ => 1)
      (fun ⟨_, _⟩ => by simp [Bond2Op.toMatrix, Bond2Op.toQSqrt2I, evalQSqrt2I_qzOne])
      (fun ⟨a, b⟩ ⟨c, d⟩ h => by
        cases a <;> cases b <;> cases c <;> cases d <;>
          simp_all [Bond2Op.toMatrix, Bond2Op.toQSqrt2I, evalQSqrt2I_qzZero]) x

theorem applyBond2_swap_ket (N k : ℕ) (hk : k + 1 < N) (x : Fin N → Bool) :
    applyBond2 N k hk .swap (ket x) = ket (swapAdjBits k hk x) := by
  ext y; rw [applyBond2_ket_apply, ket_apply]
  have hne_kk1 : (⟨k, by omega⟩ : Fin N) ≠ ⟨k + 1, hk⟩ := by simp [Fin.ext_iff]
  by_cases hy : y = swapAdjBits k hk x
  · subst y
    rw [ite_eq_left rfl, ite_eq_left (fun j h1 h2 => by
      simp [swapAdjBits, Function.update_of_ne (show j ≠ ⟨k + 1, hk⟩ from fun h =>
        h2 (congrArg Fin.val h)), Function.update_of_ne (show j ≠ ⟨k, by omega⟩ from fun h =>
        h1 (congrArg Fin.val h))])]
    simp [swapAdjBits, hne_kk1, Bond2Op.toMatrix, Bond2Op.toQSqrt2I, evalQSqrt2I_qzOne]
  · rw [ite_eq_right hy]; split_ifs with hc
    · have hne : ¬(y ⟨k, by omega⟩ = x ⟨k + 1, hk⟩ ∧ y ⟨k + 1, hk⟩ = x ⟨k, by omega⟩) := by
        rintro ⟨h1, h2⟩; apply hy; funext j
        by_cases hj1 : j.val = k
        · have hj : j = ⟨k, by omega⟩ := Fin.ext hj1
          rw [hj]; simp [swapAdjBits, hne_kk1, h1]
        · by_cases hj2 : j.val = k + 1
          · have hj : j = ⟨k + 1, hk⟩ := Fin.ext hj2
            rw [hj]; simp [swapAdjBits, h2]
          · rw [swapAdjBits, Function.update_of_ne (fun h => hj2 (congrArg Fin.val h)),
              Function.update_of_ne (fun h => hj1 (congrArg Fin.val h))]
            exact hc j hj1 hj2
      simp [Bond2Op.toMatrix, Bond2Op.toQSqrt2I, hne, evalQSqrt2I_qzZero]
    · rfl

theorem applyBond2_ct_ket (N k : ℕ) (hk : k + 1 < N) (x : Fin N → Bool) :
    applyBond2 N k hk .ct (ket x) =
      (if x ⟨k, by omega⟩ && x ⟨k + 1, hk⟩ then evalQSqrt2I qzOmega else 1) • ket x :=
  applyBond2_diag_ket N k hk .ct (fun p => if p.1 && p.2 then evalQSqrt2I qzOmega else 1)
    (fun ⟨a, b⟩ => by cases a <;> cases b <;> simp [Bond2Op.toMatrix, Bond2Op.toQSqrt2I,
      evalQSqrt2I_qzOne])
    (fun ⟨a, b⟩ ⟨c, d⟩ h => by
      cases a <;> cases b <;> cases c <;> cases d <;>
        simp_all [Bond2Op.toMatrix, Bond2Op.toQSqrt2I, evalQSqrt2I_qzZero]) x

theorem applyBond2_ctInv_ket (N k : ℕ) (hk : k + 1 < N) (x : Fin N → Bool) :
    applyBond2 N k hk .ctInv (ket x) =
      (if x ⟨k, by omega⟩ && x ⟨k + 1, hk⟩ then evalQSqrt2I qzOmegaConj else 1) • ket x :=
  applyBond2_diag_ket N k hk .ctInv (fun p => if p.1 && p.2 then evalQSqrt2I qzOmegaConj else 1)
    (fun ⟨a, b⟩ => by cases a <;> cases b <;> simp [Bond2Op.toMatrix, Bond2Op.toQSqrt2I,
      evalQSqrt2I_qzOne])
    (fun ⟨a, b⟩ ⟨c, d⟩ h => by
      cases a <;> cases b <;> cases c <;> cases d <;>
        simp_all [Bond2Op.toMatrix, Bond2Op.toQSqrt2I, evalQSqrt2I_qzZero]) x

end PrimitiveGates

/-! ### Flat Shift-by-1 Macro Schedule and Prefix Compositionality -/

section MacroSchedule

/-- Atomic macro-operations compiling directly to non-overlapping shift-schedule blocks. -/
inductive MacroOp : Type
  | gate1 (v : Gate1Op)
  | cyc
  | ctPair (inv : Bool)
  deriving DecidableEq, Repr

/-- Number of shift rounds occupied by a `MacroOp` on `N` qubits. -/
@[expose] def opRounds (N : ℕ) : MacroOp → ℕ
  | .gate1 _ => 1
  | .cyc => N + 1
  | .ctPair _ => N + 1

/-- Wire-`0` `Gate1Op` slice emitted by a `MacroOp` (length `opRounds N op`). -/
@[expose] def opWire0 (N : ℕ) : MacroOp → List Gate1Op
  | .gate1 v => [v]
  | .cyc => List.replicate (N + 1) .id
  | .ctPair _ => List.replicate (N - 1) .id ++ [.not, .not]

/-- Bond `Bond2Op` slice emitted by a `MacroOp` (length `opRounds N op`). -/
@[expose] def opBonds (N : ℕ) : MacroOp → List Bond2Op
  | .gate1 _ => [.id]
  | .cyc => .swap :: List.replicate N .id
  | .ctPair false => [.ct, .ctInv] ++ List.replicate (N - 1) .id
  | .ctPair true => [.ctInv, .ct] ++ List.replicate (N - 1) .id

/-- Number of rounds for `.gate1`. -/
theorem opRounds_gate1 (N : ℕ) (v : Gate1Op) : opRounds N (.gate1 v) = 1 := rfl
/-- Number of rounds for `.cyc`. -/
theorem opRounds_cyc (N : ℕ) : opRounds N .cyc = N + 1 := rfl
/-- Number of rounds for `.ctPair`. -/
theorem opRounds_ctPair (N : ℕ) (inv : Bool) : opRounds N (.ctPair inv) = N + 1 := rfl
/-- Wire-`0` slice for `.gate1`. -/
theorem opWire0_gate1 (N : ℕ) (v : Gate1Op) : opWire0 N (.gate1 v) = [v] := rfl
/-- Wire-`0` slice for `.cyc`. -/
theorem opWire0_cyc (N : ℕ) : opWire0 N .cyc = List.replicate (N + 1) .id := rfl
/-- Wire-`0` slice for `.ctPair`. -/
theorem opWire0_ctPair (N : ℕ) (inv : Bool) :
    opWire0 N (.ctPair inv) = List.replicate (N - 1) .id ++ [.not, .not] := rfl
/-- Bond slice for `.gate1`. -/
theorem opBonds_gate1 (N : ℕ) (v : Gate1Op) : opBonds N (.gate1 v) = [.id] := rfl
/-- Bond slice for `.cyc`. -/
theorem opBonds_cyc (N : ℕ) : opBonds N .cyc = .swap :: List.replicate N .id := rfl
/-- Bond slice for `.ctPair false`. -/
theorem opBonds_ctPair_false (N : ℕ) :
    opBonds N (.ctPair false) = [.ct, .ctInv] ++ List.replicate (N - 1) .id := rfl
/-- Bond slice for `.ctPair true`. -/
theorem opBonds_ctPair_true (N : ℕ) :
    opBonds N (.ctPair true) = [.ctInv, .ct] ++ List.replicate (N - 1) .id := rfl

theorem length_opWire0 {N : ℕ} (hN : 2 ≤ N) (op : MacroOp) :
    (opWire0 N op).length = opRounds N op := by
  cases op
  · simp [opWire0, opRounds]
  · simp [opWire0, opRounds]
  · simp [opWire0, opRounds]; omega

theorem length_opBonds {N : ℕ} (hN : 2 ≤ N) (op : MacroOp) :
    (opBonds N op).length = opRounds N op := by
  rcases op with v | _ | inv
  · simp [opBonds, opRounds]
  · simp [opBonds, opRounds]
  · cases inv <;> (simp [opBonds, opRounds]; omega)

/-- Total number of rounds `S = 1 + ∑ opRounds N op` of a `MacroOp` list (round `0` is empty). -/
@[expose] def schedRounds (N : ℕ) (ops : List MacroOp) : ℕ :=
  1 + (ops.map (opRounds N)).sum

/-- Wire-`0` schedule of length `schedRounds N ops`. -/
@[expose] def schedWire0 (N : ℕ) (ops : List MacroOp) : List Gate1Op :=
  .id :: ops.flatMap (opWire0 N)

/-- Bond schedule of length `schedRounds N ops + N + 1` (covering all `M - 1 = S + N + 1` bonds). -/
@[expose] def schedBonds (N : ℕ) (ops : List MacroOp) : List Bond2Op :=
  List.replicate N .id ++ ops.flatMap (opBonds N) ++ [.id, .id]

/-- Explicit formula for `schedRounds`. -/
theorem schedRounds_eq (N : ℕ) (ops : List MacroOp) :
    schedRounds N ops = 1 + (ops.map (opRounds N)).sum := rfl
/-- Explicit formula for `schedWire0`. -/
theorem schedWire0_eq (N : ℕ) (ops : List MacroOp) :
    schedWire0 N ops = .id :: ops.flatMap (opWire0 N) := rfl
/-- Explicit formula for `schedBonds`. -/
theorem schedBonds_eq (N : ℕ) (ops : List MacroOp) :
    schedBonds N ops = List.replicate N .id ++ ops.flatMap (opBonds N) ++ [.id, .id] := rfl

theorem length_schedWire0 {N : ℕ} (hN : 2 ≤ N) (ops : List MacroOp) :
    (schedWire0 N ops).length = schedRounds N ops := by
  unfold schedWire0 schedRounds
  simp only [List.length_cons, List.length_flatMap]
  have hmap : ops.map (fun op => (opWire0 N op).length) = ops.map (opRounds N) :=
    List.map_congr_left fun op _ => length_opWire0 hN op
  rw [hmap]; omega

theorem length_schedBonds {N : ℕ} (hN : 2 ≤ N) (ops : List MacroOp) :
    (schedBonds N ops).length = schedRounds N ops + N + 1 := by
  unfold schedBonds schedRounds
  simp only [List.length_append, List.length_replicate, List.length_flatMap, List.length_cons,
    List.length_nil]
  have hmap : ops.map (fun op => (opBonds N op).length) = ops.map (opRounds N) :=
    List.map_congr_left fun op _ => length_opBonds hN op
  rw [hmap]; omega

/-- Sweep unitary across bonds `s + 1, …, s + k` for wires `(0, 1), …, (k - 1, k)`. -/
noncomputable def evalSweepAux (N : ℕ) (hN : 2 ≤ N) (bd : List Bond2Op) (s : ℕ) :
    ∀ k : ℕ, k ≤ N - 1 → Qubits N ≃ₗᵢ[ℂ] Qubits N
  | 0, _ => LinearIsometryEquiv.refl ℂ _
  | k + 1, hk =>
      (evalSweepAux N hN bd s k (by omega)).trans
        (applyBond2 N k (by omega) (bd.getD (s + 1 + k) .id))

/-- Single shift round `s`: applies `V_wire0[s]` (when `s ≥ 1`) then sweeps `k = 0 .. N - 2` with
`U_bond[s + 1 + k]`. -/
noncomputable def evalShiftRound (N : ℕ) (hN : 2 ≤ N) (w0 : List Gate1Op)
    (bd : List Bond2Op) (s : ℕ) : Qubits N ≃ₗᵢ[ℂ] Qubits N :=
  (if 1 ≤ s then applyWire0 N hN (w0.getD s .id) else LinearIsometryEquiv.refl ℂ _).trans
    (evalSweepAux N hN bd s (N - 1) le_rfl)

/-- Accumulated shift-schedule unitary after rounds `0, 1, …, t - 1`. -/
noncomputable def evalShiftRounds (N : ℕ) (hN : 2 ≤ N) (w0 : List Gate1Op)
    (bd : List Bond2Op) : ℕ → Qubits N ≃ₗᵢ[ℂ] Qubits N
  | 0 => LinearIsometryEquiv.refl ℂ _
  | t + 1 => (evalShiftRounds N hN w0 bd t).trans (evalShiftRound N hN w0 bd t)

theorem evalSweepAux_zero (N : ℕ) (hN : 2 ≤ N) (bd : List Bond2Op) (s : ℕ) :
    evalSweepAux N hN bd s 0 (Nat.zero_le _) = LinearIsometryEquiv.refl ℂ _ := by
  unfold evalSweepAux; rfl

theorem evalSweepAux_succ (N : ℕ) (hN : 2 ≤ N) (bd : List Bond2Op) (s k : ℕ) (hk : k + 1 ≤ N - 1) :
    evalSweepAux N hN bd s (k + 1) hk =
      (evalSweepAux N hN bd s k (by omega)).trans
        (applyBond2 N k (by omega) (bd.getD (s + 1 + k) .id)) := by
  conv_lhs => unfold evalSweepAux

theorem evalShiftRound_eq (N : ℕ) (hN : 2 ≤ N) (w0 : List Gate1Op) (bd : List Bond2Op) (s : ℕ) :
    evalShiftRound N hN w0 bd s =
      (if 1 ≤ s then applyWire0 N hN (w0.getD s .id) else LinearIsometryEquiv.refl ℂ _).trans
        (evalSweepAux N hN bd s (N - 1) le_rfl) := by
  unfold evalShiftRound; rfl

theorem evalShiftRounds_zero (N : ℕ) (hN : 2 ≤ N) (w0 : List Gate1Op) (bd : List Bond2Op) :
    evalShiftRounds N hN w0 bd 0 = LinearIsometryEquiv.refl ℂ _ := by
  unfold evalShiftRounds; rfl

theorem evalShiftRounds_succ (N : ℕ) (hN : 2 ≤ N) (w0 : List Gate1Op) (bd : List Bond2Op) (t : ℕ) :
    evalShiftRounds N hN w0 bd (t + 1) =
      (evalShiftRounds N hN w0 bd t).trans (evalShiftRound N hN w0 bd t) := by
  conv_lhs => unfold evalShiftRounds

/-- Cyclic shift right on `N` qubits: `|q₀, …, q_{N-1}⟩ ↦ |q_{N-1}, q₀, …, q_{N-2}⟩`. -/
@[expose] def cycPerm (N : ℕ) (hN : 2 ≤ N) (x : Fin N → Bool) : Fin N → Bool :=
  fun i => x ⟨(i.val + N - 1) % N, Nat.mod_lt _ (by omega)⟩

/-- Inverse cyclic shift left on `N` qubits: `|q₀, …, q_{N-1}⟩ ↦ |q₁, …, q_{N-1}, q₀⟩`. -/
@[expose] def cycPermInv (N : ℕ) (hN : 2 ≤ N) (x : Fin N → Bool) : Fin N → Bool :=
  fun i => x ⟨(i.val + 1) % N, Nat.mod_lt _ (by omega)⟩

/-- Coordinate formula for `cycPerm`. -/
theorem cycPerm_apply (N : ℕ) (hN : 2 ≤ N) (x : Fin N → Bool) (i : Fin N) :
    cycPerm N hN x i = x ⟨(i.val + N - 1) % N, Nat.mod_lt _ (by omega)⟩ := rfl
/-- Coordinate formula for `cycPermInv`. -/
theorem cycPermInv_apply (N : ℕ) (hN : 2 ≤ N) (x : Fin N → Bool) (i : Fin N) :
    cycPermInv N hN x i = x ⟨(i.val + 1) % N, Nat.mod_lt _ (by omega)⟩ := rfl

theorem cycPerm_inv (N : ℕ) (hN : 2 ≤ N) :
    Function.LeftInverse (cycPermInv N hN) (cycPerm N hN) ∧
    Function.RightInverse (cycPermInv N hN) (cycPerm N hN) := by
  constructor <;> intro x <;> funext i <;>
    simp only [cycPerm, cycPermInv] <;> congr 1 <;> apply Fin.ext <;> dsimp only
  · have hi := i.isLt
    by_cases h0 : i.val + 1 < N
    · rw [Nat.mod_eq_of_lt h0, show i.val + 1 + N - 1 = i.val + N by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hi]
    · have hi1 : i.val + 1 = N := by omega
      rw [hi1, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
  · have hi := i.isLt
    by_cases h0 : i.val = 0
    · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega : N - 1 < N),
        show N - 1 + 1 = N by omega, Nat.mod_self]
    · rw [show i.val + N - 1 = (i.val - 1) + N by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega : i.val - 1 < N), show i.val - 1 + 1 = i.val by omega,
        Nat.mod_eq_of_lt hi]

/-- Unitary equivalence implementing `cycPerm N hN` on `Qubits N`. -/
@[expose] noncomputable def cycEquiv (N : ℕ) (hN : 2 ≤ N) : Qubits N ≃ₗᵢ[ℂ] Qubits N :=
  unitaryEquiv (Gate.ofPerm
    { toFun := cycPerm N hN, invFun := cycPermInv N hN,
      left_inv := (cycPerm_inv N hN).1, right_inv := (cycPerm_inv N hN).2 })

theorem cycEquiv_ket (N : ℕ) (hN : 2 ≤ N) (x : Fin N → Bool) :
    cycEquiv N hN (ket x) = ket (cycPerm N hN x) := by
  ext y
  simp only [cycEquiv, unitaryEquiv_apply, Matrix.mulVec, dotProduct, Gate.ofPerm_apply,
    Equiv.coe_fn_mk, ket_apply]
  rw [Finset.sum_eq_single x]
  · simp
  · intro z _ hzx; simp [hzx]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Diagonal `2`-qubit unitary computed by `ctPair inv`: multiplies `|x⟩` by `ω` when
`(x 0, x 1) = (1, 1)`, by `ω⁻¹` when `(x 0, x 1) = (0, 1)`, and by `1` otherwise (conjugated for
`inv = true`). -/
@[expose] noncomputable def ctPairPhase (N : ℕ) (hN : 2 ≤ N) (inv : Bool) (x : Fin N → Bool) : ℂ :=
  if x ⟨1, by omega⟩ then
    if x ⟨0, by omega⟩ then (if inv then evalQSqrt2I qzOmegaConj else evalQSqrt2I qzOmega)
    else (if inv then evalQSqrt2I qzOmega else evalQSqrt2I qzOmegaConj)
  else 1

/-- Coordinate amplitude formula for `cycEquiv`. -/
theorem cycEquiv_apply (N : ℕ) (hN : 2 ≤ N) (ψ : Qubits N) (z : Fin N → Bool) :
    (cycEquiv N hN ψ).ofLp z = ψ.ofLp (cycPermInv N hN z) := by
  simp only [cycEquiv, unitaryEquiv_apply, Matrix.mulVec, dotProduct, Gate.ofPerm_apply,
    Equiv.coe_fn_mk]
  rw [Finset.sum_eq_single (cycPermInv N hN z)]
  · simp only [(cycPerm_inv N hN).2 z, ↓reduceIte, one_mul]
  · intro w _ hw
    have hne : z ≠ cycPerm N hN w := fun h => hw (by rw [h, (cycPerm_inv N hN).1])
    simp [hne]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Explicit piecewise formula for `ctPairPhase`. -/
theorem ctPairPhase_eq (N : ℕ) (hN : 2 ≤ N) (inv : Bool) (x : Fin N → Bool) :
    ctPairPhase N hN inv x =
      if x ⟨1, by omega⟩ then
        if x ⟨0, by omega⟩ then (if inv then evalQSqrt2I qzOmegaConj else evalQSqrt2I qzOmega)
        else (if inv then evalQSqrt2I qzOmega else evalQSqrt2I qzOmegaConj)
      else 1 := rfl

theorem ctPairPhase_mul_star (N : ℕ) (hN : 2 ≤ N) (inv : Bool) (x : Fin N → Bool) :
    ctPairPhase N hN inv x * star (ctPairPhase N hN inv x) = 1 := by
  unfold ctPairPhase
  split_ifs <;>
    simp [star_evalQSqrt2I_qzOmega, star_evalQSqrt2I_qzOmegaConj, evalQSqrt2I_qzOmega_mul_conj,
      mul_comm]

/-- Unitary equivalence implementing `ctPair inv` on `Qubits N`. -/
@[expose] noncomputable def ctPairEquiv (N : ℕ) (hN : 2 ≤ N) (inv : Bool) :
    Qubits N ≃ₗᵢ[ℂ] Qubits N :=
  unitaryEquiv ⟨Matrix.diagonal (ctPairPhase N hN inv), by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; funext x
    simpa [mul_comm] using ctPairPhase_mul_star N hN inv x⟩

theorem ctPairEquiv_ket (N : ℕ) (hN : 2 ≤ N) (inv : Bool) (x : Fin N → Bool) :
    ctPairEquiv N hN inv (ket x) = ctPairPhase N hN inv x • ket x := by
  ext y
  simp only [ctPairEquiv, unitaryEquiv_apply, Matrix.mulVec, dotProduct, Matrix.diagonal_apply,
    WithLp.ofLp_smul, Pi.smul_apply, ket_apply, smul_eq_mul]
  rw [Finset.sum_eq_single x]
  · by_cases hy : y = x <;> simp [hy]
  · intro z _ hzx; simp [hzx]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Exact unitary semantics of a single `MacroOp`. -/
@[expose] noncomputable def evalMacroOp (N : ℕ) (hN : 2 ≤ N) :
    MacroOp → (Qubits N ≃ₗᵢ[ℂ] Qubits N)
  | .gate1 v => applyWire0 N hN v
  | .cyc => cycEquiv N hN
  | .ctPair inv => ctPairEquiv N hN inv

/-- Exact unitary semantics of a `List MacroOp`, applied first to last. -/
noncomputable def evalMacroOps (N : ℕ) (hN : 2 ≤ N) :
    List MacroOp → (Qubits N ≃ₗᵢ[ℂ] Qubits N)
  | [] => LinearIsometryEquiv.refl ℂ _
  | op :: ops => (evalMacroOp N hN op).trans (evalMacroOps N hN ops)

theorem evalMacroOps_nil (N : ℕ) (hN : 2 ≤ N) :
    evalMacroOps N hN [] = LinearIsometryEquiv.refl ℂ _ := by
  unfold evalMacroOps; rfl

theorem evalMacroOps_cons (N : ℕ) (hN : 2 ≤ N) (op : MacroOp) (ops : List MacroOp) :
    evalMacroOps N hN (op :: ops) = (evalMacroOp N hN op).trans (evalMacroOps N hN ops) := by
  conv_lhs => unfold evalMacroOps

theorem evalMacroOps_append (N : ℕ) (hN : 2 ≤ N) (ops₁ ops₂ : List MacroOp) :
    evalMacroOps N hN (ops₁ ++ ops₂) =
      (evalMacroOps N hN ops₁).trans (evalMacroOps N hN ops₂) := by
  induction ops₁ with
  | nil =>
    rw [List.nil_append, evalMacroOps_nil, LinearIsometryEquiv.refl_trans]
  | cons op ops₁ ih =>
    rw [List.cons_append, evalMacroOps_cons, evalMacroOps_cons, ih, LinearIsometryEquiv.trans_assoc]

private theorem evalSweepAux_all_id {N : ℕ} (hN : 2 ≤ N) (bd : List Bond2Op) (s : ℕ)
    (k : ℕ) (hk : k ≤ N - 1) (hid : ∀ r < k, bd.getD (s + 1 + r) .id = .id) :
    evalSweepAux N hN bd s k hk = LinearIsometryEquiv.refl ℂ _ := by
  induction k with
  | zero => exact evalSweepAux_zero N hN bd s
  | succ k ih =>
    rw [evalSweepAux_succ, ih (by omega) (fun r hr => hid r (by omega)),
      hid k (Nat.lt_succ_self k), applyBond2_id, LinearIsometryEquiv.refl_trans]

private theorem evalSweepAux_single {N : ℕ} (hN : 2 ≤ N) (bd : List Bond2Op) (s k0 : ℕ)
    (hk0 : k0 < N - 1) (u : Bond2Op)
    (hat : bd.getD (s + 1 + k0) .id = u)
    (hother : ∀ r < N - 1, r ≠ k0 → bd.getD (s + 1 + r) .id = .id) :
    evalSweepAux N hN bd s (N - 1) le_rfl = applyBond2 N k0 (by omega) u := by
  have hgen : ∀ m (hm : m ≤ N - 1),
      evalSweepAux N hN bd s m hm =
        if k0 < m then applyBond2 N k0 (by omega) u else LinearIsometryEquiv.refl ℂ _ := by
    intro m
    induction m with
    | zero => intro _; rw [evalSweepAux_zero, ite_eq_right (Nat.not_lt_zero k0)]
    | succ m ih =>
      intro hm
      rw [evalSweepAux_succ, ih (by omega)]
      by_cases hlt : k0 < m
      · rw [ite_eq_left hlt, ite_eq_left (by omega : k0 < m + 1),
          hother m (by omega) (by omega), applyBond2_id, LinearIsometryEquiv.trans_refl]
      · by_cases heq : k0 = m
        · subst heq
          rw [ite_eq_right (Nat.lt_irrefl _), ite_eq_left (Nat.lt_succ_self _), hat,
            LinearIsometryEquiv.refl_trans]
        · rw [ite_eq_right hlt, ite_eq_right (by omega),
            hother m (by omega) (by omega), applyBond2_id, LinearIsometryEquiv.refl_trans]
  simpa [hk0] using hgen (N - 1) le_rfl

private theorem evalSweepAux_two {N : ℕ} (hN : 2 ≤ N) (bd : List Bond2Op) (s k0 : ℕ)
    (hk0 : k0 + 1 < N - 1) (u₁ u₂ : Bond2Op)
    (h1 : bd.getD (s + 1 + k0) .id = u₁)
    (h2 : bd.getD (s + 1 + (k0 + 1)) .id = u₂)
    (hother : ∀ r < N - 1, r ≠ k0 → r ≠ k0 + 1 → bd.getD (s + 1 + r) .id = .id) :
    evalSweepAux N hN bd s (N - 1) le_rfl =
      (applyBond2 N k0 (by omega) u₁).trans (applyBond2 N (k0 + 1) (by omega) u₂) := by
  have hgen : ∀ m (hm : m ≤ N - 1),
      evalSweepAux N hN bd s m hm =
        if k0 + 1 < m then
          (applyBond2 N k0 (by omega) u₁).trans (applyBond2 N (k0 + 1) (by omega) u₂)
        else if k0 < m then applyBond2 N k0 (by omega) u₁
        else LinearIsometryEquiv.refl ℂ _ := by
    intro m
    induction m with
    | zero =>
      intro _; rw [evalSweepAux_zero, ite_eq_right (Nat.not_lt_zero _),
        ite_eq_right (Nat.not_lt_zero _)]
    | succ m ih =>
      intro hm
      rw [evalSweepAux_succ, ih (by omega)]
      by_cases h2lt : k0 + 1 < m
      · rw [ite_eq_left h2lt, ite_eq_left (by omega : k0 + 1 < m + 1),
          hother m (by omega) (by omega) (by omega), applyBond2_id,
          LinearIsometryEquiv.trans_refl]
      · by_cases h2eq : k0 + 1 = m
        · subst h2eq
          rw [ite_eq_right (Nat.lt_irrefl _), ite_eq_left (Nat.lt_succ_self _),
            ite_eq_left (Nat.lt_succ_self _), h2]
        · by_cases h1lt : k0 < m
          · omega
          · by_cases h1eq : k0 = m
            · subst h1eq
              rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
                ite_eq_left (Nat.lt_succ_self _), h1, LinearIsometryEquiv.refl_trans]
            · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
                ite_eq_right (by omega), hother m (by omega) (by omega) (by omega),
                applyBond2_id, LinearIsometryEquiv.refl_trans]
  simpa [hk0] using hgen (N - 1) le_rfl

/-- Unitary of `m` rounds starting at round `s0`. -/
private noncomputable def evalShiftSpan {N : ℕ} (hN : 2 ≤ N) (w0 : List Gate1Op) (bd : List Bond2Op)
    (s0 : ℕ) : ℕ → Qubits N ≃ₗᵢ[ℂ] Qubits N
  | 0 => LinearIsometryEquiv.refl ℂ _
  | m + 1 => (evalShiftSpan hN w0 bd s0 m).trans (evalShiftRound N hN w0 bd (s0 + m))

private theorem evalShiftRounds_add_span {N : ℕ} (hN : 2 ≤ N) (w0 : List Gate1Op)
    (bd : List Bond2Op) (a b : ℕ) :
    evalShiftRounds N hN w0 bd (a + b) =
      (evalShiftRounds N hN w0 bd a).trans (evalShiftSpan hN w0 bd a b) := by
  induction b with
  | zero =>
    rw [Nat.add_zero, evalShiftSpan, LinearIsometryEquiv.trans_refl]
  | succ b ih =>
    rw [← Nat.add_assoc, evalShiftRounds_succ, evalShiftSpan, ih,
      LinearIsometryEquiv.trans_assoc]

private theorem list_getD_append_left {α : Type*} (l₁ l₂ : List α) (i : ℕ) (d : α)
    (hi : i < l₁.length) : (l₁ ++ l₂).getD i d = l₁.getD i d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private theorem list_getD_append_right {α : Type*} (l₁ l₂ : List α) (i : ℕ) (d : α)
    (hi : l₁.length ≤ i) : (l₁ ++ l₂).getD i d = l₂.getD (i - l₁.length) d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right hi]

private theorem opBonds_tail_id {N : ℕ} (op : MacroOp) (j : ℕ)
    (hj1 : 2 ≤ j) (hj2 : j < opRounds N op) : (opBonds N op).getD j .id = .id := by
  rcases op with v | _ | inv
  · simp [opRounds] at hj2; omega
  · simp only [opBonds, List.getD_eq_getElem?_getD]
    cases j with
    | zero => omega
    | succ j =>
      simp only [List.getElem?_cons_succ, List.getElem?_replicate]
      split_ifs <;> rfl
  · cases inv <;> simp only [opBonds, List.cons_append, List.nil_append,
      List.getD_eq_getElem?_getD]
    all_goals
      rcases j with _ | _ | j
      · omega
      · omega
      · simp only [List.getElem?_cons_succ, List.getElem?_replicate]; split_ifs <;> rfl

private theorem bonds_prefix_tail_id {N : ℕ} (hN : 2 ≤ N) (ops : List MacroOp) :
    let pref := List.replicate N Bond2Op.id ++ ops.flatMap (opBonds N)
    ∀ i, pref.length - (N - 1) ≤ i → i < pref.length → pref.getD i .id = .id := by
  induction ops using List.reverseRecOn with
  | nil =>
    intro pref i _ hi
    simp only [pref, List.flatMap_nil, List.append_nil, List.getD_eq_getElem?_getD,
      List.getElem?_replicate]
    split_ifs <;> rfl
  | append_singleton ops op ih =>
    intro pref i hlo hi
    let p0 := List.replicate N Bond2Op.id ++ ops.flatMap (opBonds N)
    have hpref : pref = p0 ++ opBonds N op := by
      simp [pref, p0, List.flatMap_append, List.append_assoc]
    have hlen_op : (opBonds N op).length = opRounds N op := length_opBonds hN op
    have hlen_pref : pref.length = p0.length + opRounds N op := by
      rw [hpref, List.length_append, hlen_op]
    have hp0_ge : N ≤ p0.length := by simp [p0]
    rcases op with v | _ | inv
    · have hrop : opRounds N (.gate1 v) = 1 := rfl
      by_cases hi0 : i < p0.length
      · rw [hpref, list_getD_append_left _ _ _ _ hi0]
        exact ih i (by dsimp only [p0] at hlen_pref hp0_ge ⊢; omega) hi0
      · rw [hpref, list_getD_append_right _ _ _ _ (by omega)]
        have : i - p0.length = 0 := by omega
        simp [this, opBonds]
    · have hrop : opRounds N .cyc = N + 1 := rfl
      rw [hpref, list_getD_append_right _ _ _ _ (by omega)]
      exact opBonds_tail_id .cyc (i - p0.length) (by omega) (by omega)
    · have hrop : opRounds N (.ctPair inv) = N + 1 := rfl
      rw [hpref, list_getD_append_right _ _ _ _ (by omega)]
      exact opBonds_tail_id (.ctPair inv) (i - p0.length) (by omega) (by omega)

/-- Evaluating the `cyc` span (`N + 1` rounds) executes `cycEquiv N hN`. -/
private theorem evalShiftSpan_cyc {N : ℕ} (hN : 2 ≤ N) (w0 : List Gate1Op) (bd : List Bond2Op)
    (s0 : ℕ) (hs0 : 1 ≤ s0)
    (hw : ∀ r < N + 1, w0.getD (s0 + r) .id = .id)
    (hb_at : bd.getD (s0 + N - 1) .id = .swap)
    (hb_other : ∀ j, s0 + 1 ≤ j → j < s0 + 2 * N → j ≠ s0 + N - 1 → bd.getD j .id = .id) :
    evalShiftSpan hN w0 bd s0 (N + 1) = cycEquiv N hN := by
  have hround (r : ℕ) (hr : r < N + 1) :
      evalShiftRound N hN w0 bd (s0 + r) =
        if h : r < N - 1 then applyBond2 N (N - 2 - r) (by omega) .swap
        else LinearIsometryEquiv.refl ℂ _ := by
    rw [evalShiftRound_eq, ite_eq_left (by omega : 1 ≤ s0 + r), hw r hr, applyWire0_id,
      LinearIsometryEquiv.refl_trans]
    by_cases h : r < N - 1
    · rw [dite_eq_left h]
      refine evalSweepAux_single hN bd (s0 + r) (N - 2 - r) (by omega) .swap ?_ ?_
      · convert hb_at using 2; omega
      · intro k hk hne
        exact hb_other (s0 + r + 1 + k) (by omega) (by omega) (by omega)
    · rw [dite_eq_right h]
      exact evalSweepAux_all_id hN bd (s0 + r) (N - 1) le_rfl fun k hk =>
        hb_other (s0 + r + 1 + k) (by omega) (by omega) (by omega)
  refine qubits_equiv_eq_of_ket fun x => ?_
  let partialCyc (m : ℕ) (x : Fin N → Bool) : Fin N → Bool := fun i =>
    if i.val < N - 1 - m then x i
    else if i.val = N - 1 - m then x ⟨N - 1, by omega⟩
    else x ⟨i.val - 1, by omega⟩
  have hstep (m : ℕ) (hm : m < N - 1) :
      swapAdjBits (N - 2 - m) (by omega) (partialCyc m x) = partialCyc (m + 1) x := by
    funext i
    have hne : (⟨N - 2 - m, by omega⟩ : Fin N) ≠ ⟨N - 2 - m + 1, by omega⟩ := by
      simp [Fin.ext_iff]
    by_cases h1 : i.val = N - 2 - m
    · have hi : i = ⟨N - 2 - m, by omega⟩ := Fin.ext h1
      rw [hi]
      simp only [swapAdjBits, Function.update_of_ne hne, Function.update_self]
      dsimp only [partialCyc]
      rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega),
        ite_eq_left (by omega)]
    · by_cases h2 : i.val = N - 2 - m + 1
      · have hi : i = ⟨N - 2 - m + 1, by omega⟩ := Fin.ext h2
        rw [hi]; simp only [swapAdjBits, Function.update_self]
        dsimp only [partialCyc]
        rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
        congr 1
      · simp only [swapAdjBits,
          Function.update_of_ne (show i ≠ ⟨N - 2 - m + 1, by omega⟩ from fun h =>
            h2 (congrArg Fin.val h)),
          Function.update_of_ne (show i ≠ ⟨N - 2 - m, by omega⟩ from fun h =>
            h1 (congrArg Fin.val h))]
        dsimp only [partialCyc]
        by_cases hlt : i.val < N - 1 - m
        · rw [ite_eq_left hlt, ite_eq_left (by omega)]
        · rw [ite_eq_right hlt, ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_right (by omega)]
  have hspan_ket : ∀ m, m ≤ N - 1 →
      evalShiftSpan hN w0 bd s0 m (ket x) = ket (partialCyc m x) := by
    intro m
    induction m with
    | zero =>
      intro _; simp only [evalShiftSpan, LinearIsometryEquiv.coe_refl, id_eq]
      congr 1; funext i; dsimp only [partialCyc]
      rw [Nat.sub_zero]
      by_cases h : i.val < N - 1
      · rw [ite_eq_left h]
      · rw [ite_eq_right h, ite_eq_left (by omega)]; congr 1; apply Fin.ext; dsimp only; omega
    | succ m ih =>
      intro hm
      rw [evalShiftSpan, LinearIsometryEquiv.trans_apply, ih (by omega),
        hround m (by omega), dite_eq_left (by omega), applyBond2_swap_ket, hstep m (by omega)]
  have hN1 : evalShiftSpan hN w0 bd s0 (N + 1) (ket x) = ket (partialCyc (N - 1) x) := by
    have heq : N + 1 = (N - 1) + 1 + 1 := by omega
    rw [heq, evalShiftSpan, evalShiftSpan, LinearIsometryEquiv.trans_apply,
      LinearIsometryEquiv.trans_apply, hspan_ket (N - 1) le_rfl,
      hround (N - 1) (by omega), dite_eq_right (Nat.lt_irrefl _),
      hround (N - 1 + 1) (by omega), dite_eq_right (by omega)]
    simp only [LinearIsometryEquiv.coe_refl, id_eq]
  rw [hN1, cycEquiv_ket]
  congr 1; funext i; dsimp only [partialCyc, cycPerm]
  have hi := i.isLt
  by_cases h0 : i.val = 0
  · rw [ite_eq_right (by omega), ite_eq_left (by omega)]
    congr 1; apply Fin.ext; dsimp only; rw [h0, zero_add, Nat.mod_eq_of_lt (by omega)]
  · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    congr 1; apply Fin.ext; dsimp only
    rw [show i.val + N - 1 = (i.val - 1) + N by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]

/-- Evaluating the `ctPair inv` span (`N + 1` rounds) executes `ctPairEquiv N hN inv`. -/
private theorem evalShiftSpan_ctPair {N : ℕ} (hN : 2 ≤ N) (w0 : List Gate1Op) (bd : List Bond2Op)
    (s0 : ℕ) (hs0 : 1 ≤ s0) (inv : Bool)
    (hw_id : ∀ r < N - 1, w0.getD (s0 + r) .id = .id)
    (hw1 : w0.getD (s0 + (N - 1)) .id = .not)
    (hw2 : w0.getD (s0 + N) .id = .not)
    (hb1 : bd.getD (s0 + N - 1) .id = if inv then .ctInv else .ct)
    (hb2 : bd.getD (s0 + N) .id = if inv then .ct else .ctInv)
    (hb_other : ∀ j, s0 + 1 ≤ j → j < s0 + 2 * N → j ≠ s0 + N - 1 → j ≠ s0 + N →
      bd.getD j .id = .id) :
    evalShiftSpan hN w0 bd s0 (N + 1) = ctPairEquiv N hN inv := by
  let u₁ : Bond2Op := if inv then .ctInv else .ct
  let u₂ : Bond2Op := if inv then .ct else .ctInv
  let φ₁ : ℂ := if inv then evalQSqrt2I qzOmegaConj else evalQSqrt2I qzOmega
  let φ₂ : ℂ := if inv then evalQSqrt2I qzOmega else evalQSqrt2I qzOmegaConj
  have hφ_cancel : φ₁ * φ₂ = 1 := by
    cases inv <;> simp [φ₁, φ₂, evalQSqrt2I_qzOmega_mul_conj, mul_comm]
  have hu₁_ket (k : ℕ) (hk : k + 1 < N) (x : Fin N → Bool) :
      applyBond2 N k hk u₁ (ket x) =
        (if x ⟨k, by omega⟩ && x ⟨k + 1, hk⟩ then φ₁ else 1) • ket x := by
    cases inv
    · exact applyBond2_ct_ket N k hk x
    · exact applyBond2_ctInv_ket N k hk x
  have hu₂_ket (k : ℕ) (hk : k + 1 < N) (x : Fin N → Bool) :
      applyBond2 N k hk u₂ (ket x) =
        (if x ⟨k, by omega⟩ && x ⟨k + 1, hk⟩ then φ₂ else 1) • ket x := by
    cases inv
    · exact applyBond2_ctInv_ket N k hk x
    · exact applyBond2_ct_ket N k hk x
  refine qubits_equiv_eq_of_ket fun x => ?_
  let ph (m : ℕ) : ℂ :=
    if hm : m = 0 ∨ N ≤ m then 1
    else if x ⟨N - 1 - m, by omega⟩ && x ⟨N - m, by omega⟩ then φ₁ else 1
  have hpre : ∀ m, m ≤ N - 1 →
      evalShiftSpan hN w0 bd s0 m (ket x) = ph m • ket x := by
    intro m
    induction m with
    | zero => intro _; simp [evalShiftSpan, ph]
    | succ m ih =>
      intro hm
      rw [evalShiftSpan, LinearIsometryEquiv.trans_apply, ih (by omega), map_smul,
        evalShiftRound_eq, ite_eq_left (by omega : 1 ≤ s0 + m), hw_id m (by omega),
        applyWire0_id, LinearIsometryEquiv.refl_trans]
      by_cases hm0 : m = 0
      · subst hm0
        have hsweep := evalSweepAux_single hN bd (s0 + 0) (N - 2) (by omega) u₁
          (by convert hb1 using 2; omega)
          (fun r hr hne => hb_other (s0 + 0 + 1 + r) (by omega) (by omega) (by omega) (by omega))
        rw [hsweep, hu₁_ket (N - 2) (by omega) x, smul_smul]
        congr 1
        simp only [ph, true_or, ↓reduceDIte, one_mul,
          show ¬(0 + 1 = 0 ∨ N ≤ 0 + 1) by omega]
        have h1 : (⟨N - 2, by omega⟩ : Fin N) = ⟨N - 1 - (0 + 1), by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        have h2 : (⟨N - 2 + 1, by omega⟩ : Fin N) = ⟨N - (0 + 1), by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [h1, h2]
      · have hsweep := evalSweepAux_two hN bd (s0 + m) (N - 2 - m) (by omega) u₁ u₂
          (by convert hb1 using 2; omega)
          (by convert hb2 using 2; omega)
          (fun r hr h1 h2 => hb_other (s0 + m + 1 + r) (by omega) (by omega) (by omega) (by omega))
        rw [hsweep, LinearIsometryEquiv.trans_apply, hu₁_ket _ _ x, map_smul, hu₂_ket _ _ x,
          smul_smul, smul_smul]
        congr 1
        have ha1 : (⟨N - 2 - m, by omega⟩ : Fin N) = ⟨N - 1 - (m + 1), by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        have ha2 : (⟨N - 2 - m + 1, by omega⟩ : Fin N) = ⟨N - (m + 1), by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        have hb1' : (⟨N - 1 - m, by omega⟩ : Fin N) = ⟨N - (m + 1), by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        have hb2' : (⟨N - 2 - m + 1 + 1, by omega⟩ : Fin N) = ⟨N - m, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        simp only [ph, show ¬(m = 0 ∨ N ≤ m) by omega,
          show ¬(m + 1 = 0 ∨ N ≤ m + 1) by omega, ↓reduceDIte]
        rw [ha1, ha2, hb1', hb2']
        cases x ⟨N - 1 - (m + 1), by omega⟩ && x ⟨N - (m + 1), by omega⟩ <;>
          cases x ⟨N - (m + 1), by omega⟩ && x ⟨N - m, by omega⟩ <;>
          simp only [↓reduceIte, Bool.false_eq_true, mul_one, one_mul]
        · exact hφ_cancel
        · rw [mul_assoc, hφ_cancel, mul_one]
  have hroundN1 : evalShiftRound N hN w0 bd (s0 + (N - 1)) =
      (applyWire0 N hN .not).trans (applyBond2 N 0 (by omega) u₂) := by
    rw [evalShiftRound_eq, ite_eq_left (by omega : 1 ≤ s0 + (N - 1)), hw1]
    congr 1
    refine evalSweepAux_single hN bd (s0 + (N - 1)) 0 (by omega) u₂ ?_ ?_
    · convert hb2 using 2; omega
    · intro r hr hne
      exact hb_other (s0 + (N - 1) + 1 + r) (by omega) (by omega) (by omega) (by omega)
  have hroundN : evalShiftRound N hN w0 bd (s0 + N) = applyWire0 N hN .not := by
    rw [evalShiftRound_eq, ite_eq_left (by omega : 1 ≤ s0 + N), hw2]
    have hsweep : evalSweepAux N hN bd (s0 + N) (N - 1) le_rfl =
        LinearIsometryEquiv.refl ℂ _ :=
      evalSweepAux_all_id hN bd (s0 + N) (N - 1) le_rfl fun r hr =>
        hb_other (s0 + N + 1 + r) (by omega) (by omega) (by omega) (by omega)
    rw [hsweep, LinearIsometryEquiv.trans_refl]
  have hsplit : N + 1 = (N - 1) + 1 + 1 := by omega
  rw [hsplit, evalShiftSpan, evalShiftSpan, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.trans_apply, hpre (N - 1) le_rfl, map_smul, map_smul,
    hroundN1, LinearIsometryEquiv.trans_apply, applyWire0_not_ket, hu₂_ket 0 (by omega),
    map_smul, show s0 + (N - 1 + 1) = s0 + N by omega, hroundN, applyWire0_not_ket,
    smul_smul, ctPairEquiv_ket]
  have hback : Function.update (Function.update x ⟨0, by omega⟩ (!x ⟨0, by omega⟩))
      ⟨0, by omega⟩ (!(Function.update x ⟨0, by omega⟩ (!x ⟨0, by omega⟩) ⟨0, by omega⟩)) = x := by
    funext i
    by_cases hi : i = ⟨0, by omega⟩
    · subst hi; simp
    · simp [Function.update_of_ne hi]
  rw [hback]
  congr 1
  have h0' : (⟨N - 1 - (N - 1), by omega⟩ : Fin N) = ⟨0, by omega⟩ := Fin.ext (by dsimp only; omega)
  have h1' : (⟨N - (N - 1), by omega⟩ : Fin N) = ⟨1, by omega⟩ := Fin.ext (by dsimp only; omega)
  have hne10 : (⟨1, by omega⟩ : Fin N) ≠ ⟨0, by omega⟩ := by simp [Fin.ext_iff]
  simp only [ph, show ¬(N - 1 = 0 ∨ N ≤ N - 1) by omega, ↓reduceDIte, h0', h1',
    Function.update_self, Function.update_of_ne hne10, ctPairPhase]
  cases x ⟨0, by omega⟩ <;> cases x ⟨1, by omega⟩ <;> simp [φ₁, φ₂]

/-- **Prefix compositionality of flat shift schedules**: after `schedRounds N ops₁` rounds of
`ops₁ ++ ops₂`, the shift-schedule unitary equals `evalMacroOps N hN ops₁` identically. -/
theorem evalShiftRounds_sched_prefix {N : ℕ} (hN : 2 ≤ N) (ops₁ ops₂ : List MacroOp) :
    evalShiftRounds N hN (schedWire0 N (ops₁ ++ ops₂)) (schedBonds N (ops₁ ++ ops₂))
      (schedRounds N ops₁) = evalMacroOps N hN ops₁ := by
  let w0 := schedWire0 N (ops₁ ++ ops₂)
  let bd := schedBonds N (ops₁ ++ ops₂)
  have hgen : ∀ (pre suf : List MacroOp), pre ++ suf = ops₁ ++ ops₂ →
      evalShiftRounds N hN w0 bd (schedRounds N pre) = evalMacroOps N hN pre := by
    intro pre
    induction pre using List.reverseRecOn with
    | nil =>
      intro suf hsuf
      have hsr0 : schedRounds N [] = 1 := rfl
      rw [hsr0, evalShiftRounds_succ, evalShiftRounds_zero, LinearIsometryEquiv.refl_trans,
        evalShiftRound_eq, ite_eq_right (by omega : ¬1 ≤ 0), LinearIsometryEquiv.refl_trans,
        evalMacroOps_nil]
      refine evalSweepAux_all_id hN bd 0 (N - 1) le_rfl fun r hr => ?_
      have hlt : 0 + 1 + r < (List.replicate N Bond2Op.id).length := by simp; omega
      simp only [bd, schedBonds, List.append_assoc]
      rw [list_getD_append_left _ _ _ _ hlt]
      simp [List.getD_eq_getElem?_getD, show 0 + 1 + r < N by omega]
    | append_singleton pre op ih =>
      intro suf hsuf
      have hsuf' : pre ++ (op :: suf) = ops₁ ++ ops₂ := by
        simpa [List.append_assoc] using hsuf
      have hprev := ih (op :: suf) hsuf'
      have hsr : schedRounds N (pre ++ [op]) = schedRounds N pre + opRounds N op := by
        simp [schedRounds, List.map_append]; omega
      rw [hsr, evalShiftRounds_add_span, hprev, evalMacroOps_append, evalMacroOps_cons,
        evalMacroOps_nil, LinearIsometryEquiv.trans_refl]
      congr 1
      let s0 := schedRounds N pre
      have hs0 : 1 ≤ s0 := by simp [s0, schedRounds]
      have hw_split : w0 = schedWire0 N pre ++ opWire0 N op ++ suf.flatMap (opWire0 N) := by
        simp [w0, ← hsuf', schedWire0, List.flatMap_append, List.append_assoc]
      have hlen_wpre : (schedWire0 N pre).length = s0 := length_schedWire0 hN pre
      have hw_at (r : ℕ) (hr : r < opRounds N op) :
          w0.getD (s0 + r) .id = (opWire0 N op).getD r .id := by
        rw [hw_split, List.append_assoc, list_getD_append_right _ _ _ _ (by omega),
          show s0 + r - (schedWire0 N pre).length = r by omega,
          list_getD_append_left _ _ _ _ (by rw [length_opWire0 hN]; exact hr)]
      let bpre := List.replicate N Bond2Op.id ++ pre.flatMap (opBonds N)
      have hb_split : bd = bpre ++ opBonds N op ++ (suf.flatMap (opBonds N) ++ [.id, .id]) := by
        simp [bd, bpre, ← hsuf', schedBonds, List.flatMap_append, List.append_assoc]
      have hlen_bpre : bpre.length = s0 + N - 1 := by
        have hmap : pre.map (fun x => (opBonds N x).length) = pre.map (opRounds N) :=
          List.map_congr_left fun x _ => length_opBonds hN x
        simp [bpre, s0, schedRounds, List.length_flatMap, hmap]; omega
      have hb_in (r : ℕ) (hr : r < opRounds N op) :
          bd.getD (s0 + N - 1 + r) .id = (opBonds N op).getD r .id := by
        rw [hb_split, List.append_assoc, list_getD_append_right _ _ _ _ (by omega),
          show s0 + N - 1 + r - bpre.length = r by omega,
          list_getD_append_left _ _ _ _ (by rw [length_opBonds hN]; exact hr)]
      have hb_before (j : ℕ) (hj1 : s0 + 1 ≤ j) (hj2 : j < s0 + N - 1) :
          bd.getD j .id = .id := by
        rw [hb_split, List.append_assoc, list_getD_append_left _ _ _ _ (by omega)]
        exact bonds_prefix_tail_id hN pre j
          (by dsimp only [bpre] at hlen_bpre; omega)
          (by dsimp only [bpre] at hlen_bpre; omega)
      rcases op with v | _ | inv
      · change evalShiftSpan hN w0 bd s0 1 = applyWire0 N hN v
        rw [evalShiftSpan, evalShiftSpan, LinearIsometryEquiv.refl_trans, Nat.add_zero,
          evalShiftRound_eq, ite_eq_left hs0,
          show w0.getD s0 .id = v from by simpa [opWire0] using hw_at 0 (by simp [opRounds])]
        have hsweep : evalSweepAux N hN bd s0 (N - 1) le_rfl = LinearIsometryEquiv.refl ℂ _ := by
          refine evalSweepAux_all_id hN bd s0 (N - 1) le_rfl fun r hr => ?_
          by_cases hlast : s0 + 1 + r < s0 + N - 1
          · exact hb_before _ (by omega) hlast
          · have heq : s0 + 1 + r = s0 + N - 1 + 0 := by omega
            rw [heq, hb_in 0 (by simp [opRounds])]; rfl
        rw [hsweep, LinearIsometryEquiv.trans_refl]
      · refine evalShiftSpan_cyc hN w0 bd s0 hs0 (fun r hr => ?_) ?_ (fun j hj1 hj2 hne => ?_)
        · rw [hw_at r hr]; simp [opWire0, List.getD_eq_getElem?_getD, hr]
        · simpa [opBonds] using hb_in 0 (by simp [opRounds])
        · by_cases hlt : j < s0 + N - 1
          · exact hb_before j hj1 hlt
          · have hj_in : j - (s0 + N - 1) < N + 1 := by omega
            have hget := hb_in (j - (s0 + N - 1)) hj_in
            rw [show s0 + N - 1 + (j - (s0 + N - 1)) = j by omega] at hget
            rw [hget]
            have hpos : 1 ≤ j - (s0 + N - 1) := by omega
            rcases hsub : j - (s0 + N - 1) with _ | k
            · omega
            · simp [opBonds, List.getD_eq_getElem?_getD, show k < N by omega]
      · refine evalShiftSpan_ctPair hN w0 bd s0 hs0 inv
          (fun r hr => ?_) ?_ ?_ ?_ ?_ (fun j hj1 hj2 hne1 hne2 => ?_)
        · rw [hw_at r (by simp [opRounds]; omega)]
          simp only [opWire0]
          rw [list_getD_append_left _ _ _ _ (by simp [hr])]
          simp [List.getD_eq_getElem?_getD, hr]
        · rw [hw_at (N - 1) (by simp only [opRounds]; omega)]
          simp only [opWire0]
          rw [list_getD_append_right _ _ _ _ (by simp)]
          simp
        · rw [hw_at N (by simp only [opRounds]; omega)]
          simp only [opWire0]
          rw [list_getD_append_right _ _ _ _ (by simp)]
          simp [show N - (N - 1) = 1 by omega]
        · have h0 := hb_in 0 (by simp [opRounds])
          cases inv <;> simpa [opBonds] using h0
        · have h1 := hb_in 1 (by simp [opRounds]; omega)
          rw [show s0 + N - 1 + 1 = s0 + N by omega] at h1
          cases inv <;> simpa [opBonds] using h1
        · by_cases hlt : j < s0 + N - 1
          · exact hb_before j hj1 hlt
          · have hj_in : j - (s0 + N - 1) < N + 1 := by omega
            have hget := hb_in (j - (s0 + N - 1)) hj_in
            rw [show s0 + N - 1 + (j - (s0 + N - 1)) = j by omega] at hget
            rw [hget]
            exact opBonds_tail_id (.ctPair inv) (j - (s0 + N - 1)) (by omega) hj_in
  exact hgen ops₁ ops₂ rfl

theorem evalShiftRounds_sched_total {N : ℕ} (hN : 2 ≤ N) (ops : List MacroOp) :
    evalShiftRounds N hN (schedWire0 N ops) (schedBonds N ops) (schedRounds N ops) =
      evalMacroOps N hN ops := by
  simpa using evalShiftRounds_sched_prefix hN ops []

end MacroSchedule

end Papers.arxiv_0810_4840
