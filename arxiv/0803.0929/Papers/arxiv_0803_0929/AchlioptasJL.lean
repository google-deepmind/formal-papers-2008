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

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.MeasureTheory.Constructions.Pi

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Basic

/-!
# Lemma 7: Achlioptas's Johnson–Lindenstrauss Lemma for Random `±1/√k` Matrices

Section 4 of Spielman–Srivastava (`arXiv:0803.0929v4`, `main.tex:516–522`), citing Achlioptas
(2003, *Database-friendly random projections: Johnson–Lindenstrauss with binary coins*).

Let `Q : Fin k → E → ℝ` (viewed as `Matrix.of Q : Matrix (Fin k) E ℝ`) have i.i.d. entries
uniform on `{-1/√k, +1/√k}` (`rademacherJLMeasure k E`). For any unit vector `v : E → ℝ`:

- **Upper MGF bound** (`integral_exp_mul_sq_rademacherRow_le`): via the Gaussian integral identity
  `exp(h x²) = E_g[exp(√(2h) x g)]` and `cosh t ≤ exp(t²/2)`,
  `E[exp(h ⟨r, v⟩²)] ≤ (1 - 2 h c²) ^ (-1/2)` for `0 ≤ h` and `2 h c² < 1`.
- **Lower MGF bound** (`integral_exp_neg_mul_sq_rademacherRow_le`): via `exp(-u) ≤ 1 - u + u²/2`
  and `E[⟨r, v⟩²] = c²`, `E[⟨r, v⟩⁴] ≤ 3 c⁴`,
  `E[exp(-t ⟨r, v⟩²)] ≤ exp(-t c² + (3/2) t² c⁴)` for `t ≥ 0`.
- **Per-vector two-sided tail bound** (`rademacherJL_tail_bound`): for `0 < ε ≤ 1` and `k ≥ 1`,
  `P(‖Q v‖² < (1 - ε) ‖v‖² ∨ (1 + ε) ‖v‖² < ‖Q v‖²) ≤ 2 exp(-k ε² / 8)` (and
  `rademacherJL_tail_bound_sharp` with exponent `-3 k ε² / 20`).
- **Lemma 7** (`lemma7`): for `n ≥ 2` vectors `v : V → E → ℝ`, `0 < ε ≤ 1`, and
  `k ≥ 24 log n / ε²`, all pairwise squared distances are preserved within `1 ± ε` with
  probability at least `1 - 1/n`.

## Main declarations

- `symTwoPointMeasure`, `rademacherRowMeasure`, `rademacherJLMeasure`.
- `rademacherJL_tail_bound`: two-sided tail bound for a single vector.
- `lemma7`: Achlioptas's Johnson–Lindenstrauss Lemma (`main.tex:516–522`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset Matrix
open scoped ENNReal NNReal

namespace Papers.arxiv_0803_0929

/-! ### 1. Elementary real inequalities -/

private lemma sinh_nonneg_of_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Real.sinh x := by
  rw [Real.sinh_eq]
  have h : Real.exp (-x) ≤ Real.exp x := Real.exp_le_exp.mpr (by linarith)
  linarith

private lemma sinh_le_mul_cosh {t : ℝ} (ht : 0 ≤ t) : Real.sinh t ≤ t * Real.cosh t := by
  let f : ℝ → ℝ := fun x ↦ x * Real.cosh x - Real.sinh x
  have hderiv : ∀ x, HasDerivAt f (x * Real.sinh x) x := by
    intro x
    have h1 := (hasDerivAt_id' x).mul (Real.hasDerivAt_cosh x)
    have h2 := h1.sub (Real.hasDerivAt_sinh x)
    convert h2 using 1
    ring
  have hmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x _ ↦ (hderiv x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hderiv x).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ by
        rw [(hderiv x).deriv]
        have hx0 : 0 ≤ x := le_of_lt (by simpa [interior_Ici] using hx)
        exact mul_nonneg hx0 (sinh_nonneg_of_nonneg hx0))
  have h0 := hmono (le_rfl : (0 : ℝ) ∈ Set.Ici 0) ht ht
  simp only [f, zero_mul, Real.sinh_zero, sub_self] at h0
  linarith

private lemma cosh_le_exp_half_sq (t : ℝ) : Real.cosh t ≤ Real.exp (t ^ 2 / 2) := by
  wlog ht : 0 ≤ t generalizing t
  · have h := this (-t) (by linarith)
    simpa [Real.cosh_neg] using h
  let g : ℝ → ℝ := fun x ↦ Real.exp (-(x ^ 2 / 2)) * Real.cosh x
  have hderiv : ∀ x,
      HasDerivAt g (Real.exp (-(x ^ 2 / 2)) * (Real.sinh x - x * Real.cosh x)) x := by
    intro x
    have h1 : HasDerivAt (fun y : ℝ ↦ -(y ^ 2 / 2)) (-x) x := by
      have hsq := ((hasDerivAt_pow 2 x).div_const 2).neg
      convert hsq using 1
      ring
    have hmul := h1.exp.mul (Real.hasDerivAt_cosh x)
    convert hmul using 1
    ring
  have hanti : AntitoneOn g (Set.Ici 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun x _ ↦ (hderiv x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hderiv x).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ by
        rw [(hderiv x).deriv]
        have hx0 : 0 ≤ x := le_of_lt (by simpa [interior_Ici] using hx)
        exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _)
          (sub_nonpos.mpr (sinh_le_mul_cosh hx0)))
  have h0 := hanti (le_rfl : (0 : ℝ) ∈ Set.Ici 0) ht ht
  simp only [g, zero_pow two_ne_zero, zero_div, neg_zero, Real.exp_zero, Real.cosh_zero,
    mul_one] at h0
  rw [Real.exp_neg] at h0
  have hpos : 0 < Real.exp (t ^ 2 / 2) := Real.exp_pos _
  rw [inv_mul_le_iff₀ hpos] at h0
  linarith

private lemma exp_neg_le_one_sub_add_half_sq {u : ℝ} (hu : 0 ≤ u) :
    Real.exp (-u) ≤ 1 - u + u ^ 2 / 2 := by
  let f : ℝ → ℝ := fun x ↦ 1 - x + x ^ 2 / 2 - Real.exp (-x)
  have hderiv : ∀ x, HasDerivAt f (-1 + x + Real.exp (-x)) x := by
    intro x
    have h1 : HasDerivAt (fun y : ℝ ↦ 1 - y + y ^ 2 / 2) (-1 + x) x := by
      have hp := ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id' x)).add
        ((hasDerivAt_pow 2 x).div_const 2)
      convert hp using 1
      ring
    have h2 : HasDerivAt (fun y : ℝ ↦ Real.exp (-y)) (Real.exp (-x) * (-1)) x :=
      (hasDerivAt_id' x).neg.exp
    convert h1.sub h2 using 1
    ring
  have hmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x _ ↦ (hderiv x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hderiv x).differentiableAt.differentiableWithinAt)
      (fun x _ ↦ by
        rw [(hderiv x).deriv]
        linarith [Real.add_one_le_exp (-x)])
  have h0 := hmono (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hu hu
  simp only [f, sub_zero, zero_pow two_ne_zero, zero_div, add_zero, neg_zero, Real.exp_zero,
    sub_self] at h0
  linarith

private lemma log_two_lt_seven_tenths : Real.log 2 < 7 / 10 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have hsum := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 7 / 10 by norm_num) 4
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.factorial, Nat.cast_one, pow_zero, pow_one, div_one] at hsum
  linarith

private lemma log_one_add_sub_le_neg_three_tenths {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    Real.log (1 + ε) - ε ≤ -(3 / 10 * ε ^ 2) := by
  let f : ℝ → ℝ := fun x ↦ x - Real.log (1 + x) - 3 / 10 * x ^ 2
  have hderiv : ∀ x, 0 ≤ x → HasDerivAt f (x * (2 - 3 * x) / (5 * (1 + x))) x := by
    intro x hx
    have h1x : 1 + x ≠ 0 := by linarith
    have h1 : HasDerivAt (fun y : ℝ ↦ y - 3 / 10 * y ^ 2) (1 - 3 / 5 * x) x := by
      have hp := (hasDerivAt_id' x).sub ((hasDerivAt_pow 2 x).const_mul (3 / 10))
      convert hp using 1
      ring
    have hlog : HasDerivAt (fun y : ℝ ↦ Real.log (1 + y)) ((1 + x)⁻¹) x := by
      have hl := ((hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id' x)).log h1x
      convert hl using 1
      rw [zero_add, one_div]
      rfl
    have hsub := h1.sub hlog
    convert hsub using 1
    · ext y; dsimp only [f, Pi.sub_apply]; ring
    · field_simp; ring
  have h0_le : 0 ≤ f 0 := by simp [f]
  have h1_nonneg : 0 ≤ f 1 := by
    have hlog2 := log_two_lt_seven_tenths
    simp only [f, one_pow, mul_one]
    linarith
  rcases le_total ε (2 / 3) with hle | hge
  · have hmono : MonotoneOn f (Set.Icc 0 (2 / 3)) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 (2 / 3))
        (fun x hx ↦ (hderiv x hx.1).continuousAt.continuousWithinAt)
        (fun x hx ↦ by
          have hmem : x ∈ Set.Ioo (0 : ℝ) (2 / 3) := by simpa [interior_Icc] using hx
          exact (hderiv x hmem.1.le).differentiableAt.differentiableWithinAt)
        (fun x hx ↦ by
          have hmem : x ∈ Set.Ioo (0 : ℝ) (2 / 3) := by simpa [interior_Icc] using hx
          rw [(hderiv x hmem.1.le).deriv]
          have hnum : 0 ≤ x * (2 - 3 * x) := mul_nonneg hmem.1.le (by linarith [hmem.2])
          have hden : 0 ≤ 5 * (1 + x) := by linarith [hmem.1]
          exact div_nonneg hnum hden)
    have hres := hmono ⟨le_rfl, by norm_num⟩ ⟨hε0, hle⟩ hε0
    dsimp only [f] at hres h0_le
    linarith
  · have hanti : AntitoneOn f (Set.Icc (2 / 3) 1) :=
      antitoneOn_of_deriv_nonpos (convex_Icc (2 / 3) 1)
        (fun x hx ↦ (hderiv x (by linarith [hx.1])).continuousAt.continuousWithinAt)
        (fun x hx ↦ by
          have hmem : x ∈ Set.Ioo (2 / 3 : ℝ) 1 := by simpa [interior_Icc] using hx
          exact (hderiv x (by linarith [hmem.1])).differentiableAt.differentiableWithinAt)
        (fun x hx ↦ by
          have hmem : x ∈ Set.Ioo (2 / 3 : ℝ) 1 := by simpa [interior_Icc] using hx
          rw [(hderiv x (by linarith [hmem.1])).deriv]
          have hnum : x * (2 - 3 * x) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (by linarith [hmem.1]) (by linarith [hmem.1])
          have hden : 0 ≤ 5 * (1 + x) := by linarith [hmem.1]
          exact div_nonpos_of_nonpos_of_nonneg hnum hden)
    have hres := hanti ⟨hge, hε1⟩ ⟨by norm_num, le_rfl⟩ hε1
    dsimp only [f] at hres h1_nonneg
    linarith

/-! ### 2. The random `±1/√k` matrix measure -/

/-- The uniform probability measure on `{-c, +c} ⊆ ℝ`: half Dirac at `c` plus half Dirac at `-c`. -/
def symTwoPointMeasure (c : ℝ) : Measure ℝ :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac c + (1 / 2 : ℝ≥0∞) • Measure.dirac (-c)

instance isProbabilityMeasure_symTwoPointMeasure (c : ℝ) :
    IsProbabilityMeasure (symTwoPointMeasure c) := by
  constructor
  simp [symTwoPointMeasure, ENNReal.inv_two_add_inv_two]

/-- The product probability measure on rows `E → ℝ` with i.i.d. uniform `±c` entries. -/
def rademacherRowMeasure (c : ℝ) (E : Type*) [Fintype E] : Measure (E → ℝ) :=
  Measure.pi fun _ : E ↦ symTwoPointMeasure c

instance isProbabilityMeasure_rademacherRowMeasure (c : ℝ) (E : Type*) [Fintype E] :
    IsProbabilityMeasure (rademacherRowMeasure c E) := by
  rw [rademacherRowMeasure]; infer_instance

/-- The product probability measure on `k × |E|` matrices `Fin k → E → ℝ` with i.i.d. uniform
`±1/√k` entries (`main.tex:517–518`). -/
def rademacherJLMeasure (k : ℕ) (E : Type*) [Fintype E] : Measure (Fin k → E → ℝ) :=
  Measure.pi fun _ : Fin k ↦ rademacherRowMeasure (1 / Real.sqrt k) E

instance isProbabilityMeasure_rademacherJLMeasure (k : ℕ) (E : Type*) [Fintype E] :
    IsProbabilityMeasure (rademacherJLMeasure k E) := by
  rw [rademacherJLMeasure]; infer_instance

private lemma integral_symTwoPointMeasure (c : ℝ) (f : ℝ → ℝ) :
    ∫ x, f x ∂(symTwoPointMeasure c) = (f c + f (-c)) / 2 := by
  rw [symTwoPointMeasure, integral_add_measure
    (Integrable.smul_measure (integrable_dirac (by simp)) (by simp))
    (Integrable.smul_measure (integrable_dirac (by simp)) (by simp)),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  simp only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat, smul_eq_mul]
  ring

private lemma uniformBool_map_sign (c : ℝ) :
    (Measure.map (fun b : Bool ↦ if b then c else -c)
      ((1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false)) =
      symTwoPointMeasure c := by
  have hm : Measurable (fun b : Bool ↦ if b then c else -c) := Measurable.of_discrete
  rw [Measure.map_add _ _ hm, Measure.map_smul, Measure.map_smul,
    Measure.map_dirac' hm true, Measure.map_dirac' hm false]
  · simp [symTwoPointMeasure]
  · exact hm.aemeasurable
  · exact hm.aemeasurable

private lemma rademacherRowMeasure_eq_map (c : ℝ) (E : Type*) [Fintype E] :
    rademacherRowMeasure c E =
      Measure.map (fun (s : E → Bool) (e : E) ↦ if s e then c else -c)
        (Measure.pi fun _ : E ↦
          (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false) := by
  let μB : Measure Bool :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false
  have : IsProbabilityMeasure μB := ⟨by simp [μB, ENNReal.inv_two_add_inv_two]⟩
  have hpi := Measure.pi_map_pi (μ := fun _ : E ↦ μB)
    (f := fun _ : E ↦ fun b : Bool ↦ if b then c else -c)
    (fun _ ↦ Measurable.of_discrete.aemeasurable)
  rw [rademacherRowMeasure]
  convert hpi.symm using 1
  congr 1
  funext _
  exact (uniformBool_map_sign c).symm

private lemma integral_rademacherRowMeasure (c : ℝ) {E : Type*} [Fintype E] [DecidableEq E]
    {f : (E → ℝ) → ℝ} (hf : StronglyMeasurable f) :
    ∫ r, f r ∂(rademacherRowMeasure c E) =
      ((2 : ℝ) ^ Fintype.card E)⁻¹ * ∑ s : E → Bool, f (fun e ↦ if s e then c else -c) := by
  let μB : Measure Bool :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false
  have : IsProbabilityMeasure μB := ⟨by simp [μB, ENNReal.inv_two_add_inv_two]⟩
  rw [rademacherRowMeasure_eq_map c E,
    integral_map Measurable.of_discrete.aemeasurable hf.aestronglyMeasurable,
    integral_fintype Integrable.of_finite]
  have hsing : ∀ s : E → Bool,
      (Measure.pi fun _ : E ↦ μB).real {s} = ((2 : ℝ) ^ Fintype.card E)⁻¹ := by
    intro s
    have hset : ({s} : Set (E → Bool)) = Set.univ.pi fun e ↦ {s e} := by
      ext t; simp [funext_iff]
    rw [measureReal_def, hset, Measure.pi_pi]
    have h1 : ∀ b : Bool, μB {b} = 1 / 2 := fun b ↦ by
      dsimp only [μB]
      rw [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, FunLike.coe_smul,
        Pi.smul_apply, Pi.smul_apply, Measure.dirac_apply' _ (measurableSet_singleton _),
        Measure.dirac_apply' _ (measurableSet_singleton _)]
      cases b <;> simp [Set.indicator]
    simp_rw [h1]
    rw [Finset.prod_const, Finset.card_univ, ENNReal.toReal_pow, ENNReal.toReal_div,
      ENNReal.toReal_one, ENNReal.toReal_ofNat, one_div, inv_pow]
  dsimp only [μB] at hsing
  simp_rw [hsing, smul_eq_mul, ← Finset.mul_sum]

private lemma integrable_rademacherRowMeasure (c : ℝ) {E : Type*} [Fintype E]
    {f : (E → ℝ) → ℝ} (hf : StronglyMeasurable f) :
    Integrable f (rademacherRowMeasure c E) := by
  classical
  let μB : Measure Bool :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false
  have : IsProbabilityMeasure μB := ⟨by simp [μB, ENNReal.inv_two_add_inv_two]⟩
  rw [rademacherRowMeasure_eq_map c E,
    integrable_map_measure hf.aestronglyMeasurable Measurable.of_discrete.aemeasurable]
  exact Integrable.of_finite

/-! ### 3. Gaussian integral helpers and upper MGF bound -/

private lemma integral_exp_mul_gaussianReal_std (t : ℝ) :
    ∫ g, Real.exp (t * g) ∂(gaussianReal 0 1) = Real.exp (t ^ 2 / 2) := by
  have h := congrFun (mgf_id_gaussianReal (μ := 0) (v := 1)) t
  simpa [mgf] using h

private lemma integral_exp_mul_sq_gaussianReal_std {a : ℝ} (ha : a < 1 / 2) :
    ∫ g, Real.exp (a * g ^ 2) ∂(gaussianReal 0 1) = (1 - 2 * a) ^ (-(1 / 2 : ℝ)) := by
  rw [integral_gaussianReal_eq_integral_smul (v := 1) one_ne_zero]
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, smul_eq_mul, div_eq_mul_inv]
  have hcomb : ∀ x : ℝ,
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2) * (2 : ℝ)⁻¹) * Real.exp (a * x ^ 2) =
        (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 - a) * x ^ 2) := by
    intro x
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  simp_rw [hcomb]
  rw [integral_const_mul, integral_gaussian (1 / 2 - a)]
  have hpos : 0 < 1 - 2 * a := by linarith
  have hpi : 0 < Real.pi := Real.pi_pos
  have hrew : Real.pi / (1 / 2 - a) = 2 * Real.pi / (1 - 2 * a) := by
    field_simp
  rw [hrew, Real.sqrt_div (by positivity), ← mul_div_assoc,
    inv_mul_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne',
    one_div, Real.sqrt_eq_rpow, ← Real.rpow_neg hpos.le]
  rfl

private lemma integrable_exp_mul_sq_gaussianReal_std {a : ℝ} (ha : a < 1 / 2) :
    Integrable (fun g : ℝ ↦ Real.exp (a * g ^ 2)) (gaussianReal 0 1) := by
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
    integrable_withDensity_iff (measurable_gaussianPDF 0 1)
      (Filter.Eventually.of_forall fun x ↦ gaussianPDF_lt_top)]
  have hcomb : (fun x : ℝ ↦ Real.exp (a * x ^ 2) * (gaussianPDF 0 1 x).toReal) =
      fun x : ℝ ↦ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 - a) * x ^ 2) := by
    ext x
    rw [toReal_gaussianPDF]
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, div_eq_mul_inv]
    rw [mul_comm (Real.exp (a * x ^ 2)), mul_assoc, ← Real.exp_add]
    congr 2
    ring
  rw [hcomb]
  exact (integrable_exp_neg_mul_sq (by linarith : 0 < 1 / 2 - a)).const_mul _

private lemma integrable_sum {ι α : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun a ↦ ∑ i ∈ s, f i a) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_sum_eq_sum_integral {ι α : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ a, ∑ i ∈ s, f i a ∂μ = ∑ i ∈ s, ∫ a, f i a ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hf_s : ∀ i ∈ s, Integrable (f i) μ := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s)) (integrable_sum s hf_s), ih hf_s]

/-- **Achlioptas upper MGF bound**: for `v : E → ℝ` with `∑ e, v e ^ 2 = 1`, `0 ≤ h`, and
`2 * h * c ^ 2 < 1`, `E[exp(h ⟨r, v⟩²)] ≤ (1 - 2 h c²)^(-1/2)`. -/
private lemma integral_exp_mul_sq_rademacherRow_le {E : Type*} [Fintype E] {c h : ℝ}
    (hh : 0 ≤ h) (hhc : 2 * h * c ^ 2 < 1) (v : E → ℝ) (hv : ∑ e, v e ^ 2 = 1) :
    ∫ r, Real.exp (h * (r ⬝ᵥ v) ^ 2) ∂(rademacherRowMeasure c E) ≤
      (1 - 2 * h * c ^ 2) ^ (-(1 / 2 : ℝ)) := by
  classical
  have hcont : Continuous (fun r : E → ℝ ↦ Real.exp (h * (r ⬝ᵥ v) ^ 2)) := by
    unfold dotProduct
    fun_prop
  rw [integral_rademacherRowMeasure c hcont.stronglyMeasurable]
  have hhub : ∀ s : E → Bool,
      Real.exp (h * ((fun e ↦ if s e then c else -c) ⬝ᵥ v) ^ 2) =
        ∫ g, Real.exp ((Real.sqrt (2 * h) * ((fun e ↦ if s e then c else -c) ⬝ᵥ v)) * g)
          ∂(gaussianReal 0 1) := by
    intro s
    rw [integral_exp_mul_gaussianReal_std, mul_pow, Real.sq_sqrt (by positivity)]
    congr 1
    ring
  simp_rw [hhub]
  have hint_s : ∀ s : E → Bool,
      Integrable (fun g : ℝ ↦
        Real.exp ((Real.sqrt (2 * h) * ((fun e ↦ if s e then c else -c) ⬝ᵥ v)) * g))
        (gaussianReal 0 1) := fun s ↦ by
    have hmem : Real.sqrt (2 * h) * ((fun e ↦ if s e then c else -c) ⬝ᵥ v) ∈
        integrableExpSet id (gaussianReal 0 1) := by
      rw [integrableExpSet_id_gaussianReal]
      exact Set.mem_univ _
    simpa [integrableExpSet] using hmem
  rw [← integral_sum_eq_sum_integral Finset.univ (fun s _ ↦ hint_s s), ← integral_const_mul]
  have hpoint : ∀ g : ℝ,
      ((2 : ℝ) ^ Fintype.card E)⁻¹ *
          ∑ s : E → Bool,
            Real.exp ((Real.sqrt (2 * h) * ((fun e ↦ if s e then c else -c) ⬝ᵥ v)) * g) ≤
        Real.exp ((h * c ^ 2) * g ^ 2) := by
    intro g
    have hprod : ∀ s : E → Bool,
        Real.exp ((Real.sqrt (2 * h) * ((fun e ↦ if s e then c else -c) ⬝ᵥ v)) * g) =
          ∏ e : E, Real.exp (Real.sqrt (2 * h) * g * v e * (if s e then c else -c)) := by
      intro s
      rw [← Real.exp_sum, dotProduct, Finset.mul_sum, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      ring
    simp_rw [hprod]
    have hps := Fintype.prod_sum
      (fun (e : E) (b : Bool) ↦ Real.exp (Real.sqrt (2 * h) * g * v e * if b then c else -c))
    rw [← hps]
    have h2 : ((2 : ℝ) ^ Fintype.card E)⁻¹ = ∏ _e : E, (2 : ℝ)⁻¹ := by
      rw [Finset.prod_const, Finset.card_univ, inv_pow]
    rw [h2, ← Finset.prod_mul_distrib]
    have hcosh : ∀ e : E,
        (2 : ℝ)⁻¹ * ∑ b : Bool,
            Real.exp (Real.sqrt (2 * h) * g * v e * (if b then c else -c)) =
          Real.cosh (Real.sqrt (2 * h) * g * v e * c) := by
      intro e
      rw [Fintype.sum_bool, Real.cosh_eq]
      simp only [↓reduceIte, Bool.false_eq_true, mul_neg]
      ring
    simp_rw [hcosh]
    calc ∏ e : E, Real.cosh (Real.sqrt (2 * h) * g * v e * c)
        ≤ ∏ e : E, Real.exp ((Real.sqrt (2 * h) * g * v e * c) ^ 2 / 2) := by
          gcongr with e _
          exact cosh_le_exp_half_sq _
      _ = Real.exp (∑ e : E, (Real.sqrt (2 * h) * g * v e * c) ^ 2 / 2) :=
          (Real.exp_sum _ _).symm
      _ = Real.exp ((h * c ^ 2) * g ^ 2) := by
          congr 1
          have hterm : ∀ e : E,
              (Real.sqrt (2 * h) * g * v e * c) ^ 2 / 2 = (h * c ^ 2 * g ^ 2) * v e ^ 2 := by
            intro e
            rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
            ring
          simp_rw [hterm, ← Finset.mul_sum, hv, mul_one]
  have hint_lhs : Integrable (fun g : ℝ ↦ ((2 : ℝ) ^ Fintype.card E)⁻¹ *
      ∑ s : E → Bool,
        Real.exp ((Real.sqrt (2 * h) * ((fun e ↦ if s e then c else -c) ⬝ᵥ v)) * g))
      (gaussianReal 0 1) :=
    (integrable_sum Finset.univ fun s _ ↦ hint_s s).const_mul _
  have hint_rhs := integrable_exp_mul_sq_gaussianReal_std (a := h * c ^ 2) (by linarith)
  calc ∫ g, ((2 : ℝ) ^ Fintype.card E)⁻¹ *
          ∑ s : E → Bool,
            Real.exp ((Real.sqrt (2 * h) * ((fun e ↦ if s e then c else -c) ⬝ᵥ v)) * g)
          ∂(gaussianReal 0 1)
      ≤ ∫ g, Real.exp ((h * c ^ 2) * g ^ 2) ∂(gaussianReal 0 1) :=
        integral_mono hint_lhs hint_rhs hpoint
    _ = (1 - 2 * h * c ^ 2) ^ (-(1 / 2 : ℝ)) := by
        rw [integral_exp_mul_sq_gaussianReal_std (by linarith)]
        ring_nf

/-! ### 4. Moments of Rademacher linear forms and lower MGF bound -/

private lemma rademacherRow_moments {E : Type*} [Fintype E] (c : ℝ) (v : E → ℝ) (s : Finset E) :
    (∫ r, (∑ e ∈ s, r e * v e) ∂(rademacherRowMeasure c E) = 0) ∧
    (∫ r, (∑ e ∈ s, r e * v e) ^ 2 ∂(rademacherRowMeasure c E) = c ^ 2 * ∑ e ∈ s, v e ^ 2) ∧
    (∫ r, (∑ e ∈ s, r e * v e) ^ 3 ∂(rademacherRowMeasure c E) = 0) ∧
    (∫ r, (∑ e ∈ s, r e * v e) ^ 4 ∂(rademacherRowMeasure c E) ≤
      3 * c ^ 4 * (∑ e ∈ s, v e ^ 2) ^ 2) := by
  classical
  let μ := rademacherRowMeasure c E
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    obtain ⟨ih1, ih2, ih3, ih4⟩ := ih
    set X : (E → ℝ) → ℝ := fun r ↦ r a * v a
    set Y : (E → ℝ) → ℝ := fun r ↦ ∑ e ∈ s, r e * v e
    have hsum : ∀ r, ∑ e ∈ insert a s, r e * v e = X r + Y r :=
      fun r ↦ Finset.sum_insert ha
    have hX_meas : Measurable X := by
      dsimp [X]; fun_prop
    have hY_meas : Measurable Y := by
      dsimp [Y]; fun_prop
    have hind : IndepFun X Y μ := by
      have hind_coord : iIndepFun (fun (e : E) (r : E → ℝ) ↦ r e) μ :=
        iIndepFun_pi (μ := fun _ ↦ symTwoPointMeasure c) (X := fun _ x ↦ x)
          (fun _ ↦ measurable_id.aemeasurable)
      have hdisj : Disjoint ({a} : Finset E) s := Finset.disjoint_singleton_left.mpr ha
      have hsub := hind_coord.indepFun_finset ({a} : Finset E) s hdisj fun _ ↦ measurable_pi_apply _
      have hX_eq : X = (fun f : {e // e ∈ ({a} : Finset E)} → ℝ ↦
          f ⟨a, Finset.mem_singleton_self a⟩ * v a) ∘
          (fun (r : E → ℝ) (e : {e // e ∈ ({a} : Finset E)}) ↦ r e.val) := rfl
      have hY_eq : Y = (fun f : {e // e ∈ s} → ℝ ↦ ∑ e : {e // e ∈ s}, f e * v e.val) ∘
          (fun (r : E → ℝ) (e : {e // e ∈ s}) ↦ r e.val) := by
        ext r
        simp only [Function.comp_apply, Y]
        exact (Finset.sum_attach s fun e ↦ r e * v e).symm
      rw [hX_eq, hY_eq]
      exact hsub.comp ((measurable_pi_apply _).mul_const _)
        (Finset.measurable_sum Finset.univ fun e _ ↦ (measurable_pi_apply e).mul_const _)
    have hX_int : ∀ m : ℕ, ∫ r, X r ^ m ∂μ =
        ((c * v a) ^ m + ((-c) * v a) ^ m) / 2 := fun m ↦ by
      have hmp := measurePreserving_eval (fun _ : E ↦ symTwoPointMeasure c) a
      have hcomp : ∫ r, (r a * v a) ^ m ∂μ = ∫ x, (x * v a) ^ m ∂(symTwoPointMeasure c) := by
        rw [← hmp.map_eq, integral_map (measurable_pi_apply a).aemeasurable
          (by fun_prop : Continuous fun x : ℝ ↦ (x * v a) ^ m).aestronglyMeasurable]
        rfl
      rw [hcomp, integral_symTwoPointMeasure]
    have hX1 : ∫ r, X r ∂μ = 0 := by simpa using hX_int 1
    have hX2 : ∫ r, X r ^ 2 ∂μ = c ^ 2 * v a ^ 2 := by
      rw [hX_int 2]; ring
    have hX3 : ∫ r, X r ^ 3 ∂μ = 0 := by
      rw [hX_int 3]; ring
    have hX4 : ∫ r, X r ^ 4 ∂μ = c ^ 4 * v a ^ 4 := by
      rw [hX_int 4]; ring
    have hprod : ∀ m n : ℕ,
        ∫ r, X r ^ m * Y r ^ n ∂μ = (∫ r, X r ^ m ∂μ) * (∫ r, Y r ^ n ∂μ) := fun m n ↦
      IndepFun.integral_mul_eq_mul_integral
        (hind.comp (φ := fun x : ℝ ↦ x ^ m) (ψ := fun x : ℝ ↦ x ^ n)
          (measurable_id.pow_const m) (measurable_id.pow_const n))
        (hX_meas.pow_const m).aestronglyMeasurable (hY_meas.pow_const n).aestronglyMeasurable
    have ih1' : ∫ r, Y r ∂μ = 0 := ih1
    have ih2' : ∫ r, Y r ^ 2 ∂μ = c ^ 2 * ∑ e ∈ s, v e ^ 2 := ih2
    have ih3' : ∫ r, Y r ^ 3 ∂μ = 0 := ih3
    have ih4' : ∫ r, Y r ^ 4 ∂μ ≤ 3 * c ^ 4 * (∑ e ∈ s, v e ^ 2) ^ 2 := ih4
    have hint_pow : ∀ m n : ℕ, Integrable (fun r ↦ X r ^ m * Y r ^ n) μ := fun m n ↦
      integrable_rademacherRowMeasure c
        ((hX_meas.pow_const m).mul (hY_meas.pow_const n)).stronglyMeasurable
    have hX_pow_int : ∀ m : ℕ, Integrable (fun r ↦ X r ^ m) μ := fun m ↦
      integrable_rademacherRowMeasure c (hX_meas.pow_const m).stronglyMeasurable
    have hY_pow_int : ∀ n : ℕ, Integrable (fun r ↦ Y r ^ n) μ := fun n ↦
      integrable_rademacherRowMeasure c (hY_meas.pow_const n).stronglyMeasurable
    have hint_c : ∀ (f : (E → ℝ) → ℝ), Continuous f → Integrable f μ :=
      fun f hf ↦ integrable_rademacherRowMeasure c hf.stronglyMeasurable
    have hX_cont : Continuous X := by dsimp [X]; fun_prop
    have hY_cont : Continuous Y := by dsimp [Y]; fun_prop
    simp_rw [hsum]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [integral_add (by simpa using hX_pow_int 1) (by simpa using hY_pow_int 1), hX1, ih1',
        add_zero]
    · have hexp : (fun r ↦ (X r + Y r) ^ 2) =
          fun r ↦ (X r ^ 2 + 2 * (X r ^ 1 * Y r ^ 1)) + Y r ^ 2 := by ext r; ring
      rw [hexp,
        integral_add (hint_c _ (by fun_prop)) (hY_pow_int 2),
        integral_add (hX_pow_int 2) ((hint_pow 1 1).const_mul 2), integral_const_mul,
        hprod 1 1]
      simp only [pow_one, hX1, hX2, ih2', zero_mul, mul_zero, add_zero, Finset.sum_insert ha]
      ring
    · have hexp : (fun r ↦ (X r + Y r) ^ 3) =
          fun r ↦ ((X r ^ 3 + 3 * (X r ^ 2 * Y r ^ 1)) + 3 * (X r ^ 1 * Y r ^ 2)) + Y r ^ 3 := by
        ext r; ring
      rw [hexp,
        integral_add (hint_c _ (by fun_prop)) (hY_pow_int 3),
        integral_add (hint_c _ (by fun_prop)) ((hint_pow 1 2).const_mul 3),
        integral_add (hX_pow_int 3) ((hint_pow 2 1).const_mul 3),
        integral_const_mul, integral_const_mul, hprod 2 1, hprod 1 2]
      simp only [pow_one, hX1, hX3, ih1', ih3', mul_zero, zero_mul, add_zero]
    · have hexp : (fun r ↦ (X r + Y r) ^ 4) =
          fun r ↦ (((X r ^ 4 + 4 * (X r ^ 3 * Y r ^ 1)) + 6 * (X r ^ 2 * Y r ^ 2)) +
            4 * (X r ^ 1 * Y r ^ 3)) + Y r ^ 4 := by
        ext r; ring
      rw [hexp,
        integral_add (hint_c _ (by fun_prop)) (hY_pow_int 4),
        integral_add (hint_c _ (by fun_prop)) ((hint_pow 1 3).const_mul 4),
        integral_add (hint_c _ (by fun_prop)) ((hint_pow 2 2).const_mul 6),
        integral_add (hX_pow_int 4) ((hint_pow 3 1).const_mul 4),
        integral_const_mul, integral_const_mul, integral_const_mul,
        hprod 3 1, hprod 2 2, hprod 1 3]
      simp only [pow_one, hX1, hX2, hX3, hX4, ih1', ih2', ih3', mul_zero, add_zero,
        Finset.sum_insert ha]
      have hnonneg : 0 ≤ c ^ 4 * v a ^ 4 := by positivity
      nlinarith [ih4']

/-- **Achlioptas lower MGF bound**: for `v : E → ℝ` with `∑ e, v e ^ 2 = 1` and `0 ≤ t`,
`E[exp(-t ⟨r, v⟩²)] ≤ exp(-t c² + (3/2) t² c⁴)`. -/
private lemma integral_exp_neg_mul_sq_rademacherRow_le {E : Type*} [Fintype E] {c t : ℝ}
    (ht : 0 ≤ t) (v : E → ℝ) (hv : ∑ e, v e ^ 2 = 1) :
    ∫ r, Real.exp (-(t * (r ⬝ᵥ v) ^ 2)) ∂(rademacherRowMeasure c E) ≤
      Real.exp (-(t * c ^ 2) + 3 / 2 * t ^ 2 * c ^ 4) := by
  let μ := rademacherRowMeasure c E
  obtain ⟨_, hm2, _, hm4⟩ := rademacherRow_moments c v Finset.univ
  have hcont_exp : Continuous (fun r : E → ℝ ↦ Real.exp (-(t * (r ⬝ᵥ v) ^ 2))) := by
    unfold dotProduct; fun_prop
  have hcont_poly : Continuous (fun r : E → ℝ ↦
      1 - t * (r ⬝ᵥ v) ^ 2 + (t * (r ⬝ᵥ v) ^ 2) ^ 2 / 2) := by
    unfold dotProduct; fun_prop
  have hle : ∫ r, Real.exp (-(t * (r ⬝ᵥ v) ^ 2)) ∂μ ≤
      ∫ r, (1 - t * (r ⬝ᵥ v) ^ 2 + (t * (r ⬝ᵥ v) ^ 2) ^ 2 / 2) ∂μ :=
    integral_mono (integrable_rademacherRowMeasure c hcont_exp.stronglyMeasurable)
      (integrable_rademacherRowMeasure c hcont_poly.stronglyMeasurable)
      fun r ↦ exp_neg_le_one_sub_add_half_sq (by positivity)
  have h2_int : Integrable (fun r : E → ℝ ↦ (r ⬝ᵥ v) ^ 2) μ :=
    integrable_rademacherRowMeasure c
      (by unfold dotProduct; fun_prop : Continuous _).stronglyMeasurable
  have h4_int : Integrable (fun r : E → ℝ ↦ (r ⬝ᵥ v) ^ 4) μ :=
    integrable_rademacherRowMeasure c
      (by unfold dotProduct; fun_prop : Continuous _).stronglyMeasurable
  have hrew : (fun r : E → ℝ ↦ 1 - t * (r ⬝ᵥ v) ^ 2 + (t * (r ⬝ᵥ v) ^ 2) ^ 2 / 2) =
      fun r ↦ (1 - t * (r ⬝ᵥ v) ^ 2) + (t ^ 2 / 2) * (r ⬝ᵥ v) ^ 4 := by
    ext r; ring
  rw [hrew] at hle
  have hsplit : ∫ r, ((1 - t * (r ⬝ᵥ v) ^ 2) + (t ^ 2 / 2) * (r ⬝ᵥ v) ^ 4) ∂μ =
      (1 - t * ∫ r, (r ⬝ᵥ v) ^ 2 ∂μ) + (t ^ 2 / 2) * ∫ r, (r ⬝ᵥ v) ^ 4 ∂μ := by
    rw [integral_add (f := fun r ↦ 1 - t * (r ⬝ᵥ v) ^ 2)
        (g := fun r ↦ t ^ 2 / 2 * (r ⬝ᵥ v) ^ 4)
        ((integrable_const (1 : ℝ)).sub (h2_int.const_mul t)) (h4_int.const_mul (t ^ 2 / 2)),
      integral_sub (f := fun _ ↦ (1 : ℝ)) (g := fun r ↦ t * (r ⬝ᵥ v) ^ 2)
        (integrable_const (1 : ℝ)) (h2_int.const_mul t),
      integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul]
  rw [hsplit] at hle
  have hm2' : ∫ r, (r ⬝ᵥ v) ^ 2 ∂μ = c ^ 2 := by
    simpa [dotProduct, hv] using hm2
  have hm4' : ∫ r, (r ⬝ᵥ v) ^ 4 ∂μ ≤ 3 * c ^ 4 := by
    simpa [dotProduct, hv] using hm4
  rw [hm2'] at hle
  have hpoly : 1 - t * c ^ 2 + t ^ 2 / 2 * (∫ r, (r ⬝ᵥ v) ^ 4 ∂μ) ≤
      1 + (-(t * c ^ 2) + 3 / 2 * t ^ 2 * c ^ 4) := by
    have ht2 : 0 ≤ t ^ 2 / 2 := by positivity
    nlinarith
  exact hle.trans (hpoly.trans (by
    linarith [Real.add_one_le_exp (-(t * c ^ 2) + 3 / 2 * t ^ 2 * c ^ 4)]))

/-! ### 5. Single-vector two-sided tail bound and Lemma 7 -/

private lemma rademacherJL_upper_tail {k : ℕ} (hk : 1 ≤ k) {E : Type*} [Fintype E]
    (v : E → ℝ) (hv : ∑ e, v e ^ 2 = 1) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    (rademacherJLMeasure k E).real {Q | 1 + ε < (Matrix.of Q *ᵥ v) ⬝ᵥ (Matrix.of Q *ᵥ v)} ≤
      Real.exp (-(k : ℝ) * (3 / 10 * ε ^ 2) / 2) := by
  let μ := rademacherJLMeasure k E
  let c : ℝ := 1 / Real.sqrt k
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  have hc2 : c ^ 2 = (k : ℝ)⁻¹ := by
    simp only [c, one_div, inv_pow, Real.sq_sqrt hk_pos.le]
  let h : ℝ := k * ε / (2 * (1 + ε))
  have hh0 : 0 ≤ h := by positivity
  have h2hc2 : 2 * h * c ^ 2 = ε / (1 + ε) := by
    simp only [h, hc2]
    field_simp
  have h2hc2_lt : 2 * h * c ^ 2 < 1 := by
    rw [h2hc2, div_lt_one (by linarith)]
    linarith
  let X : Fin k → (Fin k → E → ℝ) → ℝ := fun i Q ↦ (Q i ⬝ᵥ v) ^ 2
  have hind : iIndepFun X μ :=
    iIndepFun_pi (μ := fun _ ↦ rademacherRowMeasure c E) (X := fun _ r ↦ (r ⬝ᵥ v) ^ 2)
      fun _ ↦ (by unfold dotProduct; fun_prop : Continuous _).measurable.aemeasurable
  have hX_meas : ∀ i : Fin k, Measurable (X i) := fun i ↦
    ((by unfold dotProduct; fun_prop : Continuous fun r : E → ℝ ↦ (r ⬝ᵥ v) ^ 2).measurable).comp
      (measurable_pi_apply i)
  have hsum_eq : ∀ Q : Fin k → E → ℝ,
      (Matrix.of Q *ᵥ v) ⬝ᵥ (Matrix.of Q *ᵥ v) = ∑ i : Fin k, X i Q := fun Q ↦ by
    simp [dotProduct, mulVec, X, sq]
  have hsub : {Q : Fin k → E → ℝ | 1 + ε < (Matrix.of Q *ᵥ v) ⬝ᵥ (Matrix.of Q *ᵥ v)} ⊆
      {Q | 1 + ε ≤ ∑ i : Fin k, X i Q} := fun Q hQ ↦ by
    simp only [Set.mem_ofPred_eq] at hQ ⊢
    rw [← hsum_eq Q]
    exact hQ.le
  have hmgf_int : ∀ i ∈ (Finset.univ : Finset (Fin k)),
      Integrable (fun Q ↦ Real.exp (h * X i Q)) μ := fun i _ ↦ by
    have hmp := measurePreserving_eval (fun _ : Fin k ↦ rademacherRowMeasure c E) i
    have hf : Integrable (fun r : E → ℝ ↦ Real.exp (h * (r ⬝ᵥ v) ^ 2))
        (Measure.map (Function.eval i) μ) := by
      dsimp only [μ, rademacherJLMeasure]
      rw [hmp.map_eq]
      exact integrable_rademacherRowMeasure c
        (by unfold dotProduct; fun_prop : Continuous _).stronglyMeasurable
    exact (integrable_map_measure hf.aestronglyMeasurable
      (measurable_pi_apply i).aemeasurable).mp hf
  have hint_prod : Integrable (fun Q ↦ Real.exp (h * ∑ i : Fin k, X i Q)) μ := by
    simpa [Finset.sum_apply] using hind.integrable_exp_mul_sum (fun i ↦ hX_meas i) hmgf_int
  have hmgf_sum : mgf (fun Q ↦ ∑ i : Fin k, X i Q) μ h = ∏ i : Fin k, mgf (X i) μ h := by
    have hfun : (fun Q ↦ ∑ i : Fin k, X i Q) = ∑ i : Fin k, X i := by ext Q; simp
    rw [hfun]
    exact hind.mgf_sum (fun i ↦ hX_meas i) Finset.univ
  have hmgf_i : ∀ i : Fin k,
      mgf (X i) μ h ≤ (1 - 2 * h * c ^ 2) ^ (-(1 / 2 : ℝ)) := fun i ↦ by
    have hmp := measurePreserving_eval (fun _ : Fin k ↦ rademacherRowMeasure c E) i
    have hcomp : mgf (X i) μ h =
        ∫ r, Real.exp (h * (r ⬝ᵥ v) ^ 2) ∂(rademacherRowMeasure c E) := by
      rw [mgf, ← hmp.map_eq, integral_map (measurable_pi_apply i).aemeasurable
        (by unfold dotProduct; fun_prop : Continuous _).aestronglyMeasurable]
      rfl
    rw [hcomp]
    exact integral_exp_mul_sq_rademacherRow_le hh0 h2hc2_lt v hv
  refine (measureReal_mono hsub).trans ?_
  have hch := measure_ge_le_exp_mul_mgf (μ := μ) (X := fun Q ↦ ∑ i : Fin k, X i Q)
    (1 + ε) hh0 hint_prod
  refine hch.trans ?_
  rw [hmgf_sum]
  have hprod_le : ∏ i : Fin k, mgf (X i) μ h ≤
      ((1 - 2 * h * c ^ 2) ^ (-(1 / 2 : ℝ))) ^ k := by
    calc ∏ i : Fin k, mgf (X i) μ h
        ≤ ∏ _i : Fin k, (1 - 2 * h * c ^ 2) ^ (-(1 / 2 : ℝ)) := by
          gcongr with i _
          · exact fun _ _ ↦ mgf_nonneg
          · exact hmgf_i i
      _ = ((1 - 2 * h * c ^ 2) ^ (-(1 / 2 : ℝ))) ^ k := by simp
  refine (mul_le_mul_of_nonneg_left hprod_le (Real.exp_nonneg _)).trans ?_
  have h12 : 1 - 2 * h * c ^ 2 = (1 + ε)⁻¹ := by
    rw [h2hc2]; field_simp; ring
  have h1ε : 0 < 1 + ε := by linarith
  rw [h12, Real.inv_rpow h1ε.le, Real.rpow_neg h1ε.le, inv_inv, ← Real.rpow_natCast,
    ← Real.rpow_mul h1ε.le, Real.rpow_def_of_pos h1ε, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hlin : -h * (1 + ε) + Real.log (1 + ε) * (1 / 2 * k) =
      (k / 2) * (Real.log (1 + ε) - ε) := by
    simp only [h]; field_simp; ring
  rw [hlin]
  have hlog := log_one_add_sub_le_neg_three_tenths hε0.le hε1
  nlinarith

private lemma rademacherJL_lower_tail {k : ℕ} (hk : 1 ≤ k) {E : Type*} [Fintype E]
    (v : E → ℝ) (hv : ∑ e, v e ^ 2 = 1) {ε : ℝ} (hε0 : 0 < ε) :
    (rademacherJLMeasure k E).real {Q | (Matrix.of Q *ᵥ v) ⬝ᵥ (Matrix.of Q *ᵥ v) < 1 - ε} ≤
      Real.exp (-(k : ℝ) * ε ^ 2 / 6) := by
  let μ := rademacherJLMeasure k E
  let c : ℝ := 1 / Real.sqrt k
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  have hc2 : c ^ 2 = (k : ℝ)⁻¹ := by
    simp only [c, one_div, inv_pow, Real.sq_sqrt hk_pos.le]
  let t : ℝ := k * ε / 3
  have ht0 : 0 ≤ t := by positivity
  let X : Fin k → (Fin k → E → ℝ) → ℝ := fun i Q ↦ (Q i ⬝ᵥ v) ^ 2
  have hind : iIndepFun X μ :=
    iIndepFun_pi (μ := fun _ ↦ rademacherRowMeasure c E) (X := fun _ r ↦ (r ⬝ᵥ v) ^ 2)
      fun _ ↦ (by unfold dotProduct; fun_prop : Continuous _).measurable.aemeasurable
  have hX_meas : ∀ i : Fin k, Measurable (X i) := fun i ↦
    ((by unfold dotProduct; fun_prop : Continuous fun r : E → ℝ ↦ (r ⬝ᵥ v) ^ 2).measurable).comp
      (measurable_pi_apply i)
  have hsum_eq : ∀ Q : Fin k → E → ℝ,
      (Matrix.of Q *ᵥ v) ⬝ᵥ (Matrix.of Q *ᵥ v) = ∑ i : Fin k, X i Q := fun Q ↦ by
    simp [dotProduct, mulVec, X, sq]
  have hsub : {Q : Fin k → E → ℝ | (Matrix.of Q *ᵥ v) ⬝ᵥ (Matrix.of Q *ᵥ v) < 1 - ε} ⊆
      {Q | ∑ i : Fin k, X i Q ≤ 1 - ε} := fun Q hQ ↦ by
    simp only [Set.mem_ofPred_eq] at hQ ⊢
    rw [← hsum_eq Q]
    exact hQ.le
  have hmgf_int : ∀ i ∈ (Finset.univ : Finset (Fin k)),
      Integrable (fun Q ↦ Real.exp (-t * X i Q)) μ := fun i _ ↦ by
    have hmp := measurePreserving_eval (fun _ : Fin k ↦ rademacherRowMeasure c E) i
    have hf : Integrable (fun r : E → ℝ ↦ Real.exp (-t * (r ⬝ᵥ v) ^ 2))
        (Measure.map (Function.eval i) μ) := by
      dsimp only [μ, rademacherJLMeasure]
      rw [hmp.map_eq]
      exact integrable_rademacherRowMeasure c
        (by unfold dotProduct; fun_prop : Continuous _).stronglyMeasurable
    exact (integrable_map_measure hf.aestronglyMeasurable
      (measurable_pi_apply i).aemeasurable).mp hf
  have hint_prod : Integrable (fun Q ↦ Real.exp (-t * ∑ i : Fin k, X i Q)) μ := by
    simpa [Finset.sum_apply] using hind.integrable_exp_mul_sum (fun i ↦ hX_meas i) hmgf_int
  have hmgf_sum : mgf (fun Q ↦ ∑ i : Fin k, X i Q) μ (-t) = ∏ i : Fin k, mgf (X i) μ (-t) := by
    have hfun : (fun Q ↦ ∑ i : Fin k, X i Q) = ∑ i : Fin k, X i := by ext Q; simp
    rw [hfun]
    exact hind.mgf_sum (fun i ↦ hX_meas i) Finset.univ
  have hmgf_i : ∀ i : Fin k,
      mgf (X i) μ (-t) ≤
        Real.exp (-(t * c ^ 2) + 3 / 2 * t ^ 2 * c ^ 4) := fun i ↦ by
    have hmp := measurePreserving_eval (fun _ : Fin k ↦ rademacherRowMeasure c E) i
    have hcomp : mgf (X i) μ (-t) =
        ∫ r, Real.exp (-(t * (r ⬝ᵥ v) ^ 2)) ∂(rademacherRowMeasure c E) := by
      rw [mgf, ← hmp.map_eq, integral_map (measurable_pi_apply i).aemeasurable
        (by unfold dotProduct; fun_prop : Continuous _).aestronglyMeasurable]
      simp_rw [neg_mul]
      rfl
    rw [hcomp]
    exact integral_exp_neg_mul_sq_rademacherRow_le ht0 v hv
  refine (measureReal_mono hsub).trans ?_
  have hch := measure_le_le_exp_mul_mgf (μ := μ) (X := fun Q ↦ ∑ i : Fin k, X i Q)
    (1 - ε) (neg_nonpos.mpr ht0) hint_prod
  refine hch.trans ?_
  rw [hmgf_sum]
  have hprod_le : ∏ i : Fin k, mgf (X i) μ (-t) ≤
      (Real.exp (-(t * c ^ 2) + 3 / 2 * t ^ 2 * c ^ 4)) ^ k := by
    calc ∏ i : Fin k, mgf (X i) μ (-t)
        ≤ ∏ _i : Fin k, Real.exp (-(t * c ^ 2) + 3 / 2 * t ^ 2 * c ^ 4) := by
          gcongr with i _
          · exact fun _ _ ↦ mgf_nonneg
          · exact hmgf_i i
      _ = (Real.exp (-(t * c ^ 2) + 3 / 2 * t ^ 2 * c ^ 4)) ^ k := by simp
  refine (mul_le_mul_of_nonneg_left hprod_le (Real.exp_nonneg _)).trans ?_
  rw [← Real.exp_nat_mul, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hc4 : c ^ 4 = ((k : ℝ) ^ 2)⁻¹ := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hc2, inv_pow]
  have hsimp : -(-t) * (1 - ε) + k * (-(t * c ^ 2) + 3 / 2 * t ^ 2 * c ^ 4) =
      -(k : ℝ) * ε ^ 2 / 6 := by
    simp only [t, hc2, hc4]
    field_simp
    ring
  linarith

/-- **Sharp single-vector two-sided tail bound for random `±1/√k` projections.** For `k ≥ 1`,
`0 < ε ≤ 1`, and any vector `v : E → ℝ`, the probability under `rademacherJLMeasure k E` that
`‖Q v‖²` lies outside `[(1 - ε) ‖v‖², (1 + ε) ‖v‖²]` is at most `2 exp(-3 k ε² / 20)`. -/
theorem rademacherJL_tail_bound_sharp {k : ℕ} (hk : 1 ≤ k) {E : Type*} [Fintype E]
    (v : E → ℝ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    (rademacherJLMeasure k E).real
        {Q | (Matrix.of Q *ᵥ v) ⬝ᵥ (Matrix.of Q *ᵥ v) < (1 - ε) * (v ⬝ᵥ v) ∨
          (1 + ε) * (v ⬝ᵥ v) < (Matrix.of Q *ᵥ v) ⬝ᵥ (Matrix.of Q *ᵥ v)} ≤
      2 * Real.exp (-(k : ℝ) * ε ^ 2 * 3 / 20) := by
  have hvv_nn : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  rcases hvv_nn.eq_or_lt with h0 | hpos
  · have hv0 : v = 0 := by
      funext e
      have hsq : ∑ f : E, v f ^ 2 = 0 := by simpa [dotProduct, sq] using h0.symm
      have he := (Finset.sum_eq_zero_iff_of_nonneg fun f _ ↦ sq_nonneg (v f)).mp hsq e
        (Finset.mem_univ e)
      exact sq_eq_zero_iff.mp he
    have hempty : {Q : Fin k → E → ℝ |
        (Matrix.of Q *ᵥ v) ⬝ᵥ (Matrix.of Q *ᵥ v) < (1 - ε) * (v ⬝ᵥ v) ∨
        (1 + ε) * (v ⬝ᵥ v) < (Matrix.of Q *ᵥ v) ⬝ᵥ (Matrix.of Q *ᵥ v)} = ∅ := by
      ext Q
      simp [hv0]
    rw [hempty, measureReal_empty]
    positivity
  set r := Real.sqrt (v ⬝ᵥ v)
  have hr : 0 < r := Real.sqrt_pos.mpr hpos
  set u : E → ℝ := r⁻¹ • v
  have hu : ∑ e : E, u e ^ 2 = 1 := by
    have hterm : ∀ e : E, u e ^ 2 = (r ^ 2)⁻¹ * (v e * v e) := fun e ↦ by
      simp only [u, Pi.smul_apply, smul_eq_mul, sq]
      ring
    simp_rw [hterm, ← Finset.mul_sum]
    change (r ^ 2)⁻¹ * (v ⬝ᵥ v) = 1
    rw [Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
  have hscale : ∀ Q : Fin k → E → ℝ,
      (Matrix.of Q *ᵥ v) ⬝ᵥ (Matrix.of Q *ᵥ v) =
        (v ⬝ᵥ v) * ((Matrix.of Q *ᵥ u) ⬝ᵥ (Matrix.of Q *ᵥ u)) := fun Q ↦ by
    have hQu : Matrix.of Q *ᵥ u = r⁻¹ • (Matrix.of Q *ᵥ v) := Matrix.mulVec_smul (Matrix.of Q) r⁻¹ v
    rw [hQu, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
    have hr2 : r ^ 2 = v ⬝ᵥ v := Real.sq_sqrt hpos.le
    have : (v ⬝ᵥ v) * (r⁻¹ * (r⁻¹ * ((Matrix.of Q *ᵥ v) ⬝ᵥ (Matrix.of Q *ᵥ v)))) =
        ((v ⬝ᵥ v) * (r ^ 2)⁻¹) * ((Matrix.of Q *ᵥ v) ⬝ᵥ (Matrix.of Q *ᵥ v)) := by ring
    rw [this, hr2, mul_inv_cancel₀ hpos.ne', one_mul]
  have hset : {Q : Fin k → E → ℝ |
        (Matrix.of Q *ᵥ v) ⬝ᵥ (Matrix.of Q *ᵥ v) < (1 - ε) * (v ⬝ᵥ v) ∨
        (1 + ε) * (v ⬝ᵥ v) < (Matrix.of Q *ᵥ v) ⬝ᵥ (Matrix.of Q *ᵥ v)} =
      {Q | (Matrix.of Q *ᵥ u) ⬝ᵥ (Matrix.of Q *ᵥ u) < 1 - ε} ∪
        {Q | 1 + ε < (Matrix.of Q *ᵥ u) ⬝ᵥ (Matrix.of Q *ᵥ u)} := by
    ext Q
    simp only [Set.mem_ofPred_eq, Set.mem_union, hscale Q]
    constructor
    · rintro (h | h)
      · exact Or.inl (lt_of_mul_lt_mul_left (by linarith) hpos.le)
      · exact Or.inr (lt_of_mul_lt_mul_left (by linarith) hpos.le)
    · rintro (h | h)
      · exact Or.inl (by nlinarith)
      · exact Or.inr (by nlinarith)
  rw [hset]
  refine (measureReal_union_le _ _).trans ?_
  have hlo := rademacherJL_lower_tail hk u hu hε0
  have hhi := rademacherJL_upper_tail hk u hu hε0 hε1
  have hlo' : Real.exp (-(k : ℝ) * ε ^ 2 / 6) ≤ Real.exp (-(k : ℝ) * ε ^ 2 * 3 / 20) := by
    refine Real.exp_le_exp.mpr ?_
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    nlinarith [sq_nonneg ε]
  have hhi' : Real.exp (-(k : ℝ) * (3 / 10 * ε ^ 2) / 2) ≤
      Real.exp (-(k : ℝ) * ε ^ 2 * 3 / 20) := by
    refine Real.exp_le_exp.mpr ?_
    linarith
  linarith

/-- **Single-vector two-sided tail bound for random `±1/√k` projections.** For `k ≥ 1`,
`0 < ε ≤ 1`, and any vector `v : E → ℝ`, the probability under `rademacherJLMeasure k E` that
`‖Q v‖²` lies outside `[(1 - ε) ‖v‖², (1 + ε) ‖v‖²]` is at most `2 exp(-k ε² / 8)`. -/
theorem rademacherJL_tail_bound {k : ℕ} (hk : 1 ≤ k) {E : Type*} [Fintype E]
    (v : E → ℝ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    (rademacherJLMeasure k E).real
        {Q | (Matrix.of Q *ᵥ v) ⬝ᵥ (Matrix.of Q *ᵥ v) < (1 - ε) * (v ⬝ᵥ v) ∨
          (1 + ε) * (v ⬝ᵥ v) < (Matrix.of Q *ᵥ v) ⬝ᵥ (Matrix.of Q *ᵥ v)} ≤
      2 * Real.exp (-(k : ℝ) * ε ^ 2 / 8) := by
  refine (rademacherJL_tail_bound_sharp hk v hε0 hε1).trans ?_
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hle : Real.exp (-(k : ℝ) * ε ^ 2 * 3 / 20) ≤ Real.exp (-(k : ℝ) * ε ^ 2 / 8) := by
    refine Real.exp_le_exp.mpr ?_
    nlinarith [sq_nonneg ε]
  linarith

private lemma card_lt_pairs (m : ℕ) :
    2 * (Finset.univ.filter fun p : Fin m × Fin m ↦ p.fst < p.snd).card + m = m * m := by
  let pairs : Finset (Fin m × Fin m) := Finset.univ.filter fun p ↦ p.fst < p.snd
  have hdiag : (Finset.univ.filter fun p : Fin m × Fin m ↦ p.fst = p.snd).card = m := by
    conv_rhs => rw [← Fintype.card_fin m]
    refine Finset.card_bij (fun p _ ↦ p.fst) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
    · intro p₁ hp₁ p₂ hp₂ h
      have h1 : p₁.fst = p₁.snd := (Finset.mem_filter.mp hp₁).right
      have h2 : p₂.fst = p₂.snd := (Finset.mem_filter.mp hp₂).right
      exact Prod.ext h (h1.symm.trans (h.trans h2))
    · intro i _
      exact ⟨(i, i), by simp, rfl⟩
  have hgt : (Finset.univ.filter fun p : Fin m × Fin m ↦ p.snd < p.fst).card = pairs.card := by
    refine Finset.card_bij (fun p _ ↦ (p.snd, p.fst)) ?_ ?_ ?_
    · intro p hp; simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp
    · intro p₁ _ p₂ _ h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro p hp; exact ⟨(p.snd, p.fst), by simpa [pairs] using hp, rfl⟩
  have hunion : (Finset.univ : Finset (Fin m × Fin m)) =
      pairs ∪ (Finset.univ.filter fun p ↦ p.snd < p.fst) ∪
        (Finset.univ.filter fun p ↦ p.fst = p.snd) := by
    ext p
    simp only [pairs, Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
    rcases lt_trichotomy p.fst p.snd with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inr h
    · exact Or.inl (Or.inr h)
  have hdisj1 : Disjoint pairs (Finset.univ.filter fun p ↦ p.snd < p.fst) := by
    rw [Finset.disjoint_filter]
    intro p _ h1 h2; exact lt_asymm h1 h2
  have hdisj2 : Disjoint (pairs ∪ Finset.univ.filter fun p ↦ p.snd < p.fst)
      (Finset.univ.filter fun p ↦ p.fst = p.snd) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have heq : p.fst = p.snd := (Finset.mem_filter.mp hp2).right
    rcases Finset.mem_union.mp hp1 with h | h
    · exact (Finset.mem_filter.mp h).right.ne heq
    · exact (Finset.mem_filter.mp h).right.ne heq.symm
  have htot := congrArg Finset.card hunion
  rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1,
    hgt, hdiag] at htot
  linarith

/-- **Lemma 7** (`main.tex:516–522`, Achlioptas's Johnson–Lindenstrauss Lemma).
Given `n ≥ 2` fixed vectors `v : V → E → ℝ`, `0 < ε ≤ 1`, and `k ≥ 24 log n / ε²`, a random
`k × |E|` matrix `Q` with i.i.d. uniform `±1/√k` entries preserves all pairwise squared Euclidean
distances within `1 ± ε` with probability at least `1 - 1/n`. -/
theorem lemma7 {V E : Type*} [Fintype V] [Fintype E] (hn : 2 ≤ Fintype.card V)
    (v : V → E → ℝ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) {k : ℕ}
    (hk : 24 * Real.log (Fintype.card V) / ε ^ 2 ≤ k) :
    1 - 1 / (Fintype.card V : ℝ) ≤
      (rademacherJLMeasure k E).real {Q | ∀ u w : V,
        (1 - ε) * ((v u - v w) ⬝ᵥ (v u - v w)) ≤
            (Matrix.of Q *ᵥ v u - Matrix.of Q *ᵥ v w) ⬝ᵥ
              (Matrix.of Q *ᵥ v u - Matrix.of Q *ᵥ v w) ∧
          (Matrix.of Q *ᵥ v u - Matrix.of Q *ᵥ v w) ⬝ᵥ
              (Matrix.of Q *ᵥ v u - Matrix.of Q *ᵥ v w) ≤
            (1 + ε) * ((v u - v w) ⬝ᵥ (v u - v w))} := by
  classical
  set n : ℝ := (Fintype.card V : ℝ) with hn_def
  have hn2 : (2 : ℝ) ≤ n := by rw [hn_def]; exact_mod_cast hn
  have hlog : 0 < Real.log n := Real.log_pos (by linarith)
  have hk_pos : 1 ≤ k := by
    have h0 : 0 < 24 * Real.log n / ε ^ 2 := by positivity
    have h0k : (0 : ℝ) < k := h0.trans_le hk
    have hnat : 0 < k := by exact_mod_cast h0k
    exact hnat
  let eV : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  let pairs : Finset (Fin (Fintype.card V) × Fin (Fintype.card V)) :=
    Finset.univ.filter fun p ↦ p.fst < p.snd
  have hcard_pairs : 2 * (pairs.card : ℝ) = n * (n - 1) := by
    have hreal : (2 * pairs.card + Fintype.card V : ℝ) = n * n := by
      have hnat := card_lt_pairs (Fintype.card V)
      have hcast : ((2 * pairs.card + Fintype.card V : ℕ) : ℝ) =
          ((Fintype.card V * Fintype.card V : ℕ) : ℝ) := by exact_mod_cast hnat
      simpa [hn_def] using hcast
    linarith
  let good : Set (Fin k → E → ℝ) := {Q | ∀ u w : V,
    (1 - ε) * ((v u - v w) ⬝ᵥ (v u - v w)) ≤
        (Matrix.of Q *ᵥ v u - Matrix.of Q *ᵥ v w) ⬝ᵥ
          (Matrix.of Q *ᵥ v u - Matrix.of Q *ᵥ v w) ∧
      (Matrix.of Q *ᵥ v u - Matrix.of Q *ᵥ v w) ⬝ᵥ
          (Matrix.of Q *ᵥ v u - Matrix.of Q *ᵥ v w) ≤
        (1 + ε) * ((v u - v w) ⬝ᵥ (v u - v w))}
  let badPair (p : Fin (Fintype.card V) × Fin (Fintype.card V)) : Set (Fin k → E → ℝ) :=
    {Q | (Matrix.of Q *ᵥ (v (eV p.fst) - v (eV p.snd))) ⬝ᵥ
          (Matrix.of Q *ᵥ (v (eV p.fst) - v (eV p.snd))) <
        (1 - ε) * ((v (eV p.fst) - v (eV p.snd)) ⬝ᵥ (v (eV p.fst) - v (eV p.snd))) ∨
      (1 + ε) * ((v (eV p.fst) - v (eV p.snd)) ⬝ᵥ (v (eV p.fst) - v (eV p.snd))) <
        (Matrix.of Q *ᵥ (v (eV p.fst) - v (eV p.snd))) ⬝ᵥ
          (Matrix.of Q *ᵥ (v (eV p.fst) - v (eV p.snd)))}
  have hmeas_good : MeasurableSet good := by
    have hpair_meas : ∀ u w : V, MeasurableSet {Q : Fin k → E → ℝ |
        (1 - ε) * ((v u - v w) ⬝ᵥ (v u - v w)) ≤
            (Matrix.of Q *ᵥ v u - Matrix.of Q *ᵥ v w) ⬝ᵥ
              (Matrix.of Q *ᵥ v u - Matrix.of Q *ᵥ v w) ∧
          (Matrix.of Q *ᵥ v u - Matrix.of Q *ᵥ v w) ⬝ᵥ
              (Matrix.of Q *ᵥ v u - Matrix.of Q *ᵥ v w) ≤
            (1 + ε) * ((v u - v w) ⬝ᵥ (v u - v w))} := fun u w ↦ by
      have hc : Continuous (fun Q : Fin k → E → ℝ ↦
          (Matrix.of Q *ᵥ v u - Matrix.of Q *ᵥ v w) ⬝ᵥ
            (Matrix.of Q *ᵥ v u - Matrix.of Q *ᵥ v w)) := by
        unfold dotProduct mulVec; simp only [Matrix.of_apply]; fun_prop
      exact (isClosed_le continuous_const hc).measurableSet.inter
        (isClosed_le hc continuous_const).measurableSet
    have heq : good = ⋂ u : V, ⋂ w : V, {Q : Fin k → E → ℝ |
        (1 - ε) * ((v u - v w) ⬝ᵥ (v u - v w)) ≤
            (Matrix.of Q *ᵥ v u - Matrix.of Q *ᵥ v w) ⬝ᵥ
              (Matrix.of Q *ᵥ v u - Matrix.of Q *ᵥ v w) ∧
          (Matrix.of Q *ᵥ v u - Matrix.of Q *ᵥ v w) ⬝ᵥ
              (Matrix.of Q *ᵥ v u - Matrix.of Q *ᵥ v w) ≤
            (1 + ε) * ((v u - v w) ⬝ᵥ (v u - v w))} := by
      ext Q; simp [good]
    rw [heq]
    exact MeasurableSet.iInter fun u ↦ MeasurableSet.iInter fun w ↦ hpair_meas u w
  have hcompl_sub : goodᶜ ⊆ ⋃ p ∈ pairs, badPair p := by
    intro Q hQ
    simp only [good, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_and_or, not_le] at hQ
    obtain ⟨u, w, huw⟩ := hQ
    set i := eV.symm u
    set j := eV.symm w
    have huv : u ≠ w := by
      rintro rfl
      simp at huw
    have hij : i ≠ j := fun h ↦ huv (by simpa [i, j] using congrArg eV h)
    have hsymm : ∀ a b : V,
        ((v a - v b) ⬝ᵥ (v a - v b) = (v b - v a) ⬝ᵥ (v b - v a)) ∧
        ((Matrix.of Q *ᵥ (v a - v b)) ⬝ᵥ (Matrix.of Q *ᵥ (v a - v b)) =
          (Matrix.of Q *ᵥ (v b - v a)) ⬝ᵥ (Matrix.of Q *ᵥ (v b - v a))) := fun a b ↦ by
      have h1 : v a - v b = -(v b - v a) := (neg_sub _ _).symm
      rw [h1, mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg, neg_dotProduct, dotProduct_neg,
        neg_neg]
      exact ⟨rfl, rfl⟩
    rw [← mulVec_sub] at huw
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · refine Set.mem_biUnion (x := (i, j))
        (Finset.mem_filter.mpr ⟨Finset.mem_univ (i, j), hlt⟩) ?_
      simpa [badPair, i, j] using huw
    · refine Set.mem_biUnion (x := (j, i))
        (Finset.mem_filter.mpr ⟨Finset.mem_univ (j, i), hgt⟩) ?_
      have hs := hsymm u w
      simpa [badPair, i, j, hs.left, hs.right] using huw
  have hbad : (rademacherJLMeasure k E).real goodᶜ ≤ 1 / n := by
    refine (measureReal_mono hcompl_sub (measure_ne_top _ _)).trans ?_
    refine (measureReal_biUnion_finset_le pairs badPair).trans ?_
    have htail_each : ∀ p ∈ pairs,
        (rademacherJLMeasure k E).real (badPair p) ≤ 2 * Real.exp (-(k : ℝ) * ε ^ 2 / 8) :=
      fun p _ ↦ rademacherJL_tail_bound hk_pos (v (eV p.fst) - v (eV p.snd)) hε0 hε1
    have hexp : Real.exp (-(k : ℝ) * ε ^ 2 / 8) ≤ (n ^ 3)⁻¹ := by
      have h3 : 3 * Real.log n ≤ (k : ℝ) * ε ^ 2 / 8 := by
        rw [div_le_iff₀ (by positivity)] at hk
        linarith
      have hlog3 : Real.exp (-(3 * Real.log n)) = (n ^ 3)⁻¹ := by
        rw [Real.exp_neg, show 3 * Real.log n = Real.log (n ^ 3) by rw [Real.log_pow]; norm_num,
          Real.exp_log (by positivity)]
      rw [← hlog3]
      refine Real.exp_le_exp.mpr ?_
      linarith
    calc ∑ p ∈ pairs, (rademacherJLMeasure k E).real (badPair p)
        ≤ ∑ _p ∈ pairs, (2 * Real.exp (-(k : ℝ) * ε ^ 2 / 8)) := Finset.sum_le_sum htail_each
      _ = (2 * (pairs.card : ℝ)) * Real.exp (-(k : ℝ) * ε ^ 2 / 8) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ = n * (n - 1) * Real.exp (-(k : ℝ) * ε ^ 2 / 8) := by rw [hcard_pairs]
      _ ≤ n * (n - 1) * (n ^ 3)⁻¹ := by
          have hn1 : 0 ≤ n - 1 := by linarith
          gcongr
      _ = (n - 1) / n ^ 2 := by field_simp
      _ ≤ 1 / n := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
  rw [measureReal_compl hmeas_good, probReal_univ] at hbad
  linarith

/-- **Sharp Lemma 7** (`24 log n / ε²` dimensions yield `19 / 20 * ε` distortion).
Used by Theorem 2 to obtain `(1 ± ε)` resistance estimates with the exact constant `24`. -/
theorem lemma7_sharp {V E : Type*} [Fintype V] [Fintype E] (hn : 2 ≤ Fintype.card V)
    (v : V → E → ℝ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) {k : ℕ}
    (hk : 24 * Real.log (Fintype.card V) / ε ^ 2 ≤ k) :
    1 - 1 / (Fintype.card V : ℝ) ≤
      (rademacherJLMeasure k E).real {Q | ∀ u w : V,
        (1 - 19 / 20 * ε) * ((v u - v w) ⬝ᵥ (v u - v w)) ≤
            (Matrix.of Q *ᵥ v u - Matrix.of Q *ᵥ v w) ⬝ᵥ
              (Matrix.of Q *ᵥ v u - Matrix.of Q *ᵥ v w) ∧
          (Matrix.of Q *ᵥ v u - Matrix.of Q *ᵥ v w) ⬝ᵥ
              (Matrix.of Q *ᵥ v u - Matrix.of Q *ᵥ v w) ≤
            (1 + 19 / 20 * ε) * ((v u - v w) ⬝ᵥ (v u - v w))} := by
  have hε'_0 : 0 < 19 / 20 * ε := by positivity
  have hε'_1 : 19 / 20 * ε ≤ 1 := by linarith
  have hk_20 : 20 * Real.log (Fintype.card V) / (19 / 20 * ε) ^ 2 ≤ k := by
    have hlog : 0 ≤ Real.log (Fintype.card V) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ Fintype.card V))
    have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε0
    have hcmp : 20 * Real.log (Fintype.card V) / (19 / 20 * ε) ^ 2 ≤
        24 * Real.log (Fintype.card V) / ε ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) hε2]
      have hconst : (20 : ℝ) * ε ^ 2 ≤ 24 * (19 / 20 * ε) ^ 2 := by nlinarith [sq_nonneg ε]
      nlinarith
    exact hcmp.trans hk
  classical
  set n : ℝ := (Fintype.card V : ℝ) with hn_def
  have hn2 : (2 : ℝ) ≤ n := by rw [hn_def]; exact_mod_cast hn
  have hlog : 0 < Real.log n := Real.log_pos (by linarith)
  have hk_pos : 1 ≤ k := by
    have h0 : 0 < 24 * Real.log n / ε ^ 2 := by positivity
    have h0k : (0 : ℝ) < k := h0.trans_le hk
    exact_mod_cast h0k
  let eV : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  let pairs : Finset (Fin (Fintype.card V) × Fin (Fintype.card V)) :=
    Finset.univ.filter fun p ↦ p.fst < p.snd
  have hcard_pairs : 2 * (pairs.card : ℝ) = n * (n - 1) := by
    have hreal : (2 * pairs.card + Fintype.card V : ℝ) = n * n := by
      have hnat := card_lt_pairs (Fintype.card V)
      have hcast : ((2 * pairs.card + Fintype.card V : ℕ) : ℝ) =
          ((Fintype.card V * Fintype.card V : ℕ) : ℝ) := by exact_mod_cast hnat
      simpa [hn_def] using hcast
    linarith
  let ε' : ℝ := 19 / 20 * ε
  let good : Set (Fin k → E → ℝ) := {Q | ∀ u w : V,
    (1 - ε') * ((v u - v w) ⬝ᵥ (v u - v w)) ≤
        (Matrix.of Q *ᵥ v u - Matrix.of Q *ᵥ v w) ⬝ᵥ
          (Matrix.of Q *ᵥ v u - Matrix.of Q *ᵥ v w) ∧
      (Matrix.of Q *ᵥ v u - Matrix.of Q *ᵥ v w) ⬝ᵥ
          (Matrix.of Q *ᵥ v u - Matrix.of Q *ᵥ v w) ≤
        (1 + ε') * ((v u - v w) ⬝ᵥ (v u - v w))}
  let badPair (p : Fin (Fintype.card V) × Fin (Fintype.card V)) : Set (Fin k → E → ℝ) :=
    {Q | (Matrix.of Q *ᵥ (v (eV p.fst) - v (eV p.snd))) ⬝ᵥ
          (Matrix.of Q *ᵥ (v (eV p.fst) - v (eV p.snd))) <
        (1 - ε') * ((v (eV p.fst) - v (eV p.snd)) ⬝ᵥ (v (eV p.fst) - v (eV p.snd))) ∨
      (1 + ε') * ((v (eV p.fst) - v (eV p.snd)) ⬝ᵥ (v (eV p.fst) - v (eV p.snd))) <
        (Matrix.of Q *ᵥ (v (eV p.fst) - v (eV p.snd))) ⬝ᵥ
          (Matrix.of Q *ᵥ (v (eV p.fst) - v (eV p.snd)))}
  have hmeas_good : MeasurableSet good := by
    have hpair_meas : ∀ u w : V, MeasurableSet {Q : Fin k → E → ℝ |
        (1 - ε') * ((v u - v w) ⬝ᵥ (v u - v w)) ≤
            (Matrix.of Q *ᵥ v u - Matrix.of Q *ᵥ v w) ⬝ᵥ
              (Matrix.of Q *ᵥ v u - Matrix.of Q *ᵥ v w) ∧
          (Matrix.of Q *ᵥ v u - Matrix.of Q *ᵥ v w) ⬝ᵥ
              (Matrix.of Q *ᵥ v u - Matrix.of Q *ᵥ v w) ≤
            (1 + ε') * ((v u - v w) ⬝ᵥ (v u - v w))} := fun u w ↦ by
      have hc : Continuous (fun Q : Fin k → E → ℝ ↦
          (Matrix.of Q *ᵥ v u - Matrix.of Q *ᵥ v w) ⬝ᵥ
            (Matrix.of Q *ᵥ v u - Matrix.of Q *ᵥ v w)) := by
        unfold dotProduct mulVec; simp only [Matrix.of_apply]; fun_prop
      exact (isClosed_le continuous_const hc).measurableSet.inter
        (isClosed_le hc continuous_const).measurableSet
    have heq : good = ⋂ u : V, ⋂ w : V, {Q : Fin k → E → ℝ |
        (1 - ε') * ((v u - v w) ⬝ᵥ (v u - v w)) ≤
            (Matrix.of Q *ᵥ v u - Matrix.of Q *ᵥ v w) ⬝ᵥ
              (Matrix.of Q *ᵥ v u - Matrix.of Q *ᵥ v w) ∧
          (Matrix.of Q *ᵥ v u - Matrix.of Q *ᵥ v w) ⬝ᵥ
              (Matrix.of Q *ᵥ v u - Matrix.of Q *ᵥ v w) ≤
            (1 + ε') * ((v u - v w) ⬝ᵥ (v u - v w))} := by
      ext Q; simp [good]
    rw [heq]
    exact MeasurableSet.iInter fun u ↦ MeasurableSet.iInter fun w ↦ hpair_meas u w
  have hcompl_sub : goodᶜ ⊆ ⋃ p ∈ pairs, badPair p := by
    intro Q hQ
    simp only [good, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_and_or, not_le] at hQ
    obtain ⟨u, w, huw⟩ := hQ
    set i := eV.symm u
    set j := eV.symm w
    have huv : u ≠ w := by
      rintro rfl
      simp at huw
    have hij : i ≠ j := fun h ↦ huv (by simpa [i, j] using congrArg eV h)
    have hsymm : ∀ a b : V,
        ((v a - v b) ⬝ᵥ (v a - v b) = (v b - v a) ⬝ᵥ (v b - v a)) ∧
        ((Matrix.of Q *ᵥ (v a - v b)) ⬝ᵥ (Matrix.of Q *ᵥ (v a - v b)) =
          (Matrix.of Q *ᵥ (v b - v a)) ⬝ᵥ (Matrix.of Q *ᵥ (v b - v a))) := fun a b ↦ by
      have h1 : v a - v b = -(v b - v a) := (neg_sub _ _).symm
      rw [h1, mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg, neg_dotProduct, dotProduct_neg,
        neg_neg]
      exact ⟨rfl, rfl⟩
    rw [← mulVec_sub] at huw
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · refine Set.mem_biUnion (x := (i, j))
        (Finset.mem_filter.mpr ⟨Finset.mem_univ (i, j), hlt⟩) ?_
      simpa [badPair, i, j] using huw
    · refine Set.mem_biUnion (x := (j, i))
        (Finset.mem_filter.mpr ⟨Finset.mem_univ (j, i), hgt⟩) ?_
      have hs := hsymm u w
      simpa [badPair, i, j, hs.left, hs.right] using huw
  have hbad : (rademacherJLMeasure k E).real goodᶜ ≤ 1 / n := by
    refine (measureReal_mono hcompl_sub (measure_ne_top _ _)).trans ?_
    refine (measureReal_biUnion_finset_le pairs badPair).trans ?_
    have htail_each : ∀ p ∈ pairs,
        (rademacherJLMeasure k E).real (badPair p) ≤
          2 * Real.exp (-(k : ℝ) * ε' ^ 2 * 3 / 20) :=
      fun p _ ↦ rademacherJL_tail_bound_sharp hk_pos (v (eV p.fst) - v (eV p.snd)) hε'_0 hε'_1
    have hexp : Real.exp (-(k : ℝ) * ε' ^ 2 * 3 / 20) ≤ (n ^ 3)⁻¹ := by
      have h3 : 3 * Real.log n ≤ (k : ℝ) * ε' ^ 2 * 3 / 20 := by
        rw [div_le_iff₀ (by positivity)] at hk_20
        simp only [ε']
        linarith
      have hlog3 : Real.exp (-(3 * Real.log n)) = (n ^ 3)⁻¹ := by
        rw [Real.exp_neg, show 3 * Real.log n = Real.log (n ^ 3) by rw [Real.log_pow]; norm_num,
          Real.exp_log (by positivity)]
      rw [← hlog3]
      exact Real.exp_le_exp.mpr (by linarith)
    calc ∑ p ∈ pairs, (rademacherJLMeasure k E).real (badPair p)
        ≤ ∑ _p ∈ pairs, (2 * Real.exp (-(k : ℝ) * ε' ^ 2 * 3 / 20)) :=
          Finset.sum_le_sum htail_each
      _ = (2 * (pairs.card : ℝ)) * Real.exp (-(k : ℝ) * ε' ^ 2 * 3 / 20) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ = n * (n - 1) * Real.exp (-(k : ℝ) * ε' ^ 2 * 3 / 20) := by rw [hcard_pairs]
      _ ≤ n * (n - 1) * (n ^ 3)⁻¹ := by
          have hn1 : 0 ≤ n - 1 := by linarith
          gcongr
      _ = (n - 1) / n ^ 2 := by field_simp
      _ ≤ 1 / n := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
  rw [measureReal_compl hmeas_good, probReal_univ] at hbad
  linarith

/-- **Counterexample to Lemma 7 (`main.tex:516–522`) for large `ε > 1`.**
With `v : (Fin 25 → Bool) → Fin 25 → ℝ` having `±1/5` entries (`n = 2^25`), `ε = 22`, and `k = 1`,
the dimension bound `k ≥ 24 log n / ε²` holds, yet every `1 × 25` `±1` matrix stretches at least
one difference vector `v u - v w` (`‖v u - v w‖² = 4`) to `100 > (1 + 22) * 4 = 92`, so the
good event has measure `0 < 1 - 1 / n`. -/
theorem lemma7_large_eps_counterexample :
    let V := Fin 25 → Bool
    let E := Fin 25
    let v : V → E → ℝ := fun u i ↦ if u i then (1 / 5 : ℝ) else -(1 / 5 : ℝ)
    let ε : ℝ := 22
    let k : ℕ := 1
    2 ≤ Fintype.card V ∧
      24 * Real.log (Fintype.card V) / ε ^ 2 ≤ k ∧
      (rademacherJLMeasure k E).real {Q | ∀ u w : V,
        (1 - ε) * ((v u - v w) ⬝ᵥ (v u - v w)) ≤
            (Matrix.of Q *ᵥ v u - Matrix.of Q *ᵥ v w) ⬝ᵥ
              (Matrix.of Q *ᵥ v u - Matrix.of Q *ᵥ v w) ∧
          (Matrix.of Q *ᵥ v u - Matrix.of Q *ᵥ v w) ⬝ᵥ
              (Matrix.of Q *ᵥ v u - Matrix.of Q *ᵥ v w) ≤
            (1 + ε) * ((v u - v w) ⬝ᵥ (v u - v w))} <
        1 - 1 / (Fintype.card V : ℝ) := by
  intro V E v ε k
  have hcard : Fintype.card V = 2 ^ 25 := by simp [V]
  refine ⟨by rw [hcard]; norm_num, ?_, ?_⟩
  · rw [hcard]
    have hlog2 := log_two_lt_seven_tenths
    have hpow : Real.log ((2 ^ 25 : ℕ) : ℝ) = 25 * Real.log 2 := by
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
      norm_num
    rw [hpow]
    simp only [ε, k]
    norm_num at *
    linarith
  · have hsupp : (rademacherJLMeasure k E).real
        {Q : Fin k → E → ℝ | ∀ j : E, Q 0 j = 1 ∨ Q 0 j = -1}ᶜ = 0 := by
      let S : Set (Fin k → E → ℝ) :=
        Set.pi Set.univ fun _ : Fin k ↦ Set.pi Set.univ fun _ : E ↦ ({1, -1} : Set ℝ)
      have hS_eq : {Q : Fin k → E → ℝ | ∀ j : E, Q 0 j = 1 ∨ Q 0 j = -1} = S := by
        ext Q
        simp [S, k, Fin.forall_fin_one]
      rw [hS_eq, measureReal_eq_zero_iff]
      have hrow : rademacherRowMeasure (1 / Real.sqrt k) E
          (Set.pi Set.univ fun _ : E ↦ ({1, -1} : Set ℝ)) = 1 := by
        rw [rademacherRowMeasure, Measure.pi_pi]
        have h1 : (1 / Real.sqrt k : ℝ) = 1 := by simp [k]
        rw [h1]
        have hsym : symTwoPointMeasure 1 ({1, -1} : Set ℝ) = 1 := by
          have hcompl : symTwoPointMeasure 1 ({1, -1} : Set ℝ)ᶜ = 0 := by
            simp [symTwoPointMeasure]
          have hprob : symTwoPointMeasure 1 ({1, -1} : Set ℝ) +
              symTwoPointMeasure 1 ({1, -1} : Set ℝ)ᶜ = 1 := by
            rw [← measure_union disjoint_compl_right (by simp), Set.union_compl_self, measure_univ]
          rw [hcompl, add_zero] at hprob
          exact hprob
        simp [hsym]
      have hjl : rademacherJLMeasure k E S = 1 := by
        rw [rademacherJLMeasure, Measure.pi_pi]
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, k, pow_one]
        exact hrow
      have hS_meas : MeasurableSet S :=
        MeasurableSet.univ_pi fun _ ↦ MeasurableSet.univ_pi fun _ ↦
          (measurableSet_singleton 1).union (measurableSet_singleton (-1))
      rw [measure_compl hS_meas (measure_ne_top _ _), hjl, measure_univ, tsub_self]
    have hdisj : {Q : Fin k → E → ℝ | ∀ u w : V,
        (1 - ε) * ((v u - v w) ⬝ᵥ (v u - v w)) ≤
            (Matrix.of Q *ᵥ v u - Matrix.of Q *ᵥ v w) ⬝ᵥ
              (Matrix.of Q *ᵥ v u - Matrix.of Q *ᵥ v w) ∧
          (Matrix.of Q *ᵥ v u - Matrix.of Q *ᵥ v w) ⬝ᵥ
              (Matrix.of Q *ᵥ v u - Matrix.of Q *ᵥ v w) ≤
            (1 + ε) * ((v u - v w) ⬝ᵥ (v u - v w))} ⊆
        {Q : Fin k → E → ℝ | ∀ j : E, Q 0 j = 1 ∨ Q 0 j = -1}ᶜ := by
      intro Q hQ hmem
      let u : V := fun j ↦ decide (Q 0 j = 1)
      let w : V := fun j ↦ !u j
      have hbound := (hQ u w).2
      have hvw : ∀ j : E, v u j - v w j = (2 / 5 : ℝ) * Q 0 j := fun j ↦ by
        rcases hmem j with hj | hj
        · simp [v, u, w, hj]; ring
        · have hne : (-1 : ℝ) ≠ 1 := by norm_num
          simp [v, u, w, hj, hne]; ring
      have hnorm : (v u - v w) ⬝ᵥ (v u - v w) = 4 := by
        simp only [dotProduct, Pi.sub_apply, hvw]
        have hterm : ∀ j : E, ((2 / 5 : ℝ) * Q 0 j) * ((2 / 5 : ℝ) * Q 0 j) = 4 / 25 := fun j ↦ by
          rcases hmem j with hj | hj <;> simp [hj] <;> norm_num
        simp [hterm, E]
        norm_num
      have hproj : (Matrix.of Q *ᵥ v u - Matrix.of Q *ᵥ v w) ⬝ᵥ
          (Matrix.of Q *ᵥ v u - Matrix.of Q *ᵥ v w) = 100 := by
        rw [← mulVec_sub]
        have h0 : (Matrix.of Q *ᵥ (v u - v w)) 0 = 10 := by
          simp only [mulVec, dotProduct, Matrix.of_apply, Pi.sub_apply, hvw]
          have hterm : ∀ j : E, Q 0 j * ((2 / 5 : ℝ) * Q 0 j) = 2 / 5 := fun j ↦ by
            rcases hmem j with hj | hj <;> simp [hj]
          simp [hterm, E]
          norm_num
        simp [dotProduct, k, h0]
        norm_num
      rw [hnorm, hproj] at hbound
      simp only [ε] at hbound
      norm_num at hbound
    have hzero : (rademacherJLMeasure k E).real {Q | ∀ u w : V,
        (1 - ε) * ((v u - v w) ⬝ᵥ (v u - v w)) ≤
            (Matrix.of Q *ᵥ v u - Matrix.of Q *ᵥ v w) ⬝ᵥ
              (Matrix.of Q *ᵥ v u - Matrix.of Q *ᵥ v w) ∧
          (Matrix.of Q *ᵥ v u - Matrix.of Q *ᵥ v w) ⬝ᵥ
              (Matrix.of Q *ᵥ v u - Matrix.of Q *ᵥ v w) ≤
            (1 + ε) * ((v u - v w) ⬝ᵥ (v u - v w))} = 0 :=
      le_antisymm ((measureReal_mono hdisj (measure_ne_top _ _)).trans hsupp.le) measureReal_nonneg
    rw [hzero, hcard]
    norm_num

end Papers.arxiv_0803_0929
