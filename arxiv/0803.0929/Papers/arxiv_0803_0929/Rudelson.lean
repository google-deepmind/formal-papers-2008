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

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Lemma 5 as Quoted Is False

Lemma 5 (`lemrud`, `main.tex:426–434`) quotes the Rudelson–Vershynin inequality as
`E ‖(1/q) ∑ y_i y_iᵀ - E y yᵀ‖₂ ≤ min(C M √(log q / q), 1)` for every distribution with
`‖y‖₂ ≤ M` and `‖E y yᵀ‖₂ ≤ 1`. The cap at `1` makes this false for **every** constant `C`:
in dimension `d = 1` (where `y yᵀ = y²` and `‖·‖₂ = |·|`), let `y = 2` with probability `1/4` and
`y = 0` otherwise (so `M = 2` and `E y² = 1`), and take `q = 2` independent samples. Then
`E |(y₁² + y₂²)/2 - 1| = 9/8 > 1`.

The proof of Theorem 1 in this formalization does not use Lemma 5; it uses Tropp's Matrix
Chernoff inequality instead (see `Papers.arxiv_0803_0929.measureReal_norm_gt_le_of_norm_le`).

## Main declarations

- `rvLaw`: the uniform law on `Fin 4`; `rvY i = 2` if `i = 0` and `0` otherwise.
- `lemma5_counterexample`.
-/

public section

noncomputable section

open MeasureTheory

namespace Papers.arxiv_0803_0929

/-- The uniform distribution on `Fin 4`. -/
def rvLaw : PMF (Fin 4) :=
  PMF.ofFintype (fun _ ↦ (4 : ENNReal)⁻¹) (by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat,
      ENNReal.mul_inv_cancel (by norm_num) (by norm_num)])

/-- The sample value: `y = 2` with probability `1/4`, `y = 0` otherwise. -/
def rvY (i : Fin 4) : ℝ := if i = 0 then 2 else 0

theorem rvLaw_real_singleton (i : Fin 4) : rvLaw.toMeasure.real {i} = 1 / 4 := by
  rw [measureReal_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton i), rvLaw,
    PMF.ofFintype_apply, ENNReal.toReal_inv]
  norm_num

/-- **Lemma 5 (as quoted) is false for every constant `C`.** With `M = 2`, `E y² = 1`, and
`q = 2` independent samples, `E |(y₁² + y₂²)/2 - E y²| = 9/8`, which exceeds
`min(C M √(log q / q), 1)` for every `C`. -/
theorem lemma5_counterexample :
    (∀ i, |rvY i| ≤ 2) ∧
    ∫ i, rvY i ^ 2 ∂rvLaw.toMeasure = 1 ∧
    ∫ ω, |(rvY ω.fst ^ 2 + rvY ω.snd ^ 2) / 2 - ∫ i, rvY i ^ 2 ∂rvLaw.toMeasure|
        ∂(rvLaw.toMeasure.prod rvLaw.toMeasure) = 9 / 8 ∧
    ∀ C : ℝ, min (C * 2 * Real.sqrt (Real.log 2 / 2)) 1 <
      ∫ ω, |(rvY ω.fst ^ 2 + rvY ω.snd ^ 2) / 2 - ∫ i, rvY i ^ 2 ∂rvLaw.toMeasure|
        ∂(rvLaw.toMeasure.prod rvLaw.toMeasure) := by
  have hmean : ∫ i, rvY i ^ 2 ∂rvLaw.toMeasure = 1 := by
    rw [integral_fintype Integrable.of_finite]
    simp only [rvLaw_real_singleton, Fin.sum_univ_four, rvY, smul_eq_mul]
    norm_num
  have hE : ∫ ω, |(rvY ω.fst ^ 2 + rvY ω.snd ^ 2) / 2 - ∫ i, rvY i ^ 2 ∂rvLaw.toMeasure|
      ∂(rvLaw.toMeasure.prod rvLaw.toMeasure) = 9 / 8 := by
    rw [hmean, integral_fintype Integrable.of_finite]
    have hs : ∀ x : Fin 4 × Fin 4,
        (rvLaw.toMeasure.prod rvLaw.toMeasure).real {x} = 1 / 16 := by
      intro x
      rw [← Set.singleton_prod_singleton, measureReal_prod_prod, rvLaw_real_singleton,
        rvLaw_real_singleton]
      norm_num
    simp only [hs, Fintype.sum_prod_type, Fin.sum_univ_four, rvY, smul_eq_mul]
    norm_num
  refine ⟨fun i ↦ ?_, hmean, hE, fun C ↦ ?_⟩
  · unfold rvY
    split_ifs <;> norm_num
  · rw [hE]
    exact (min_le_right _ _).trans_lt (by norm_num)

end Papers.arxiv_0803_0929
