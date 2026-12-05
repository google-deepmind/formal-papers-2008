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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import TauCeti.Topology.Algebra.UnitaryGroup

import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.MeasureTheory.Measure.Haar.Unique

/-!
# Random Projections Fail to Isolate Quantum Witnesses in QMA

This module formalizes Section 7.1 (`unique_qma.tex:1030-1140`) and Example 1
(`unique_qma.tex:374-377`) of Aharonov, Ben-Or, Brandao, and Sattath (`arXiv:0810.4840`):
applying a Haar-random rank-`d` projection `U P_d U†` to a `QMA` verifier with a 2-dimensional
accepting subspace `V ⊆ ℂ^{2^l}` fails to create an inverse-polynomial gap between witnesses in `V`
with probability strictly larger than `1 - ε`.

## Main definitions

- `unitaryHaar`: the normalized Haar probability measure on `Matrix.unitaryGroup (Fin N) ℂ`.
- `rankProj`: the canonical rank-`k` orthogonal projection `P_k = ∑_{j < k} |j⟩⟨j|`.
- `randomProjGap`: the gap `m_V(U, d) = λ_max(V_{U,d}) - λ_min(V_{U,d})` created by the random
  projection `U P_d U†` restricted to a 2-dimensional subspace `V` spanned by orthonormal vectors
  `v₀, v₁`.

## Main results

- `haar_integral_sq_trace_conj_proj`: exact unitary 2-design second moment
  `∫_{U(N)} ‖tr(U P_k U† X)‖² dU = k (N - k) tr(X† X) / ((N + 1) N (N - 1))` for traceless `X`
  and `N ≥ 2`, proved directly from left/right Haar invariance.
- `haar_integral_norm_trace_conj_proj_le`: **Lemma `ineqqmau`** (`unique_qma.tex:1113-1119`),
  `∫_{U(N)} ‖tr(U P_k U† X)‖ dU ≤ √(k (N - k) tr(X† X) / ((N + 1) N (N - 1)))`.
- `twoByTwo_hermitian_eigGap_le`: `2 × 2` Hermitian eigenvalue-spread bound
  `|λ_max - λ_min| ≤ |a - b| + 2 ‖c‖` (matching the Gershgorin bound at `unique_qma.tex:1092`).
- `haar_integral_randomProjGap_lt`: expected gap `< 2 ^ (-(l : ℝ) / 2 + 2)` (`unique_qma.tex:1100`).
- `random_projection_fails_QMA`: **Proposition `failQMA`** (`unique_qma.tex:1069-1071`), for every
  `l ≥ 1`, `d ≤ 2^l`, orthonormal basis `{v₀, v₁}` of a 2-dimensional accepting subspace `V`, and
  `ε > 0`, `μ({U | m_V(U, d) < ε⁻¹ * 2 ^ (-(l : ℝ) / 2 + 2)}) > 1 - ε`.
-/

public section

namespace Papers.arxiv_0810_4840

open Matrix MeasureTheory Finset
open scoped ComplexOrder

/-! ### Normalized Haar Probability Measure on `U(N)` -/

section UnitaryHaar

/-- The compact whole-group set `U(N)` as a `PositiveCompacts`. -/
private def unitaryUnivCompact (N : ℕ) :
    TopologicalSpace.PositiveCompacts (Matrix.unitaryGroup (Fin N) ℂ) where
  carrier := Set.univ
  isCompact' := isCompact_univ
  interior_nonempty' := by simp

/-- The normalized Haar probability measure on the compact unitary group `U(N)`. -/
noncomputable def unitaryHaar (N : ℕ) : Measure (Matrix.unitaryGroup (Fin N) ℂ) :=
  Measure.haarMeasure (unitaryUnivCompact N)

/-- `unitaryHaar N` is a left Haar measure. -/
theorem isHaarMeasure_unitaryHaar (N : ℕ) : (unitaryHaar N).IsHaarMeasure := by
  unfold unitaryHaar
  infer_instance

/-- `unitaryHaar N` is a probability measure (`μ(U(N)) = 1`). -/
theorem isProbabilityMeasure_unitaryHaar (N : ℕ) : IsProbabilityMeasure (unitaryHaar N) := by
  refine ⟨?_⟩
  simpa [unitaryHaar, unitaryUnivCompact] using
    Measure.haarMeasure_self (K₀ := unitaryUnivCompact N)

/-- `unitaryHaar N` is right-translation invariant (since `U(N)` is compact). -/
theorem isMulRightInvariant_unitaryHaar (N : ℕ) : (unitaryHaar N).IsMulRightInvariant := by
  have : (unitaryHaar N).IsHaarMeasure := isHaarMeasure_unitaryHaar N
  have : IsProbabilityMeasure (unitaryHaar N) := isProbabilityMeasure_unitaryHaar N
  exact Measure.isMulRightInvariant_of_isHaarMeasure_of_isFiniteMeasure (unitaryHaar N)

/-- Left-multiplication invariance of the Bochner integral against `unitaryHaar N`. -/
theorem integral_unitaryHaar_mul_left {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (N : ℕ) (g : Matrix.unitaryGroup (Fin N) ℂ) (f : Matrix.unitaryGroup (Fin N) ℂ → E) :
    ∫ U, f (g * U) ∂(unitaryHaar N) = ∫ U, f U ∂(unitaryHaar N) := by
  have : (unitaryHaar N).IsHaarMeasure := isHaarMeasure_unitaryHaar N
  exact integral_mul_left_eq_self f g

/-- Right-multiplication invariance of the Bochner integral against `unitaryHaar N`. -/
theorem integral_unitaryHaar_mul_right {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (N : ℕ) (g : Matrix.unitaryGroup (Fin N) ℂ) (f : Matrix.unitaryGroup (Fin N) ℂ → E) :
    ∫ U, f (U * g) ∂(unitaryHaar N) = ∫ U, f U ∂(unitaryHaar N) := by
  have : (unitaryHaar N).IsHaarMeasure := isHaarMeasure_unitaryHaar N
  have : (unitaryHaar N).IsMulRightInvariant := isMulRightInvariant_unitaryHaar N
  exact integral_mul_right_eq_self f g

/-- Every continuous function on `U(N)` is integrable against `unitaryHaar N`. -/
private theorem continuous_integrable_unitaryHaar {E : Type*} [NormedAddCommGroup E]
    {N : ℕ} {f : Matrix.unitaryGroup (Fin N) ℂ → E} (hf : Continuous f) :
    Integrable f (unitaryHaar N) := by
  have : IsProbabilityMeasure (unitaryHaar N) := isProbabilityMeasure_unitaryHaar N
  exact hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

/-- Entry extraction `U ↦ (U : Matrix (Fin N) (Fin N) ℂ) i j` is continuous on `U(N)`. -/
private theorem continuous_unitary_entry {N : ℕ} (i j : Fin N) :
    Continuous (fun U : Matrix.unitaryGroup (Fin N) ℂ => (U : Matrix (Fin N) (Fin N) ℂ) i j) :=
  (continuous_apply_apply i j).comp continuous_subtype_val

end UnitaryHaar

/-! ### Exact Second-Moment (2-Design) Haar Integrals on `U(N)` -/

section SecondMoment

/-- Diagonal phase unitary `diag(d)`. -/
private def phaseDiag {N : ℕ} (d : Fin N → ℂ) (hd : ∀ i, d i * star (d i) = 1) :
    Matrix.unitaryGroup (Fin N) ℂ :=
  ⟨Matrix.diagonal d, by
    rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1 with i
    exact hd i⟩

/-- Permutation unitary matrix `P_σ` with `(P_σ * U) i j = U (σ i) j`. -/
private def permUnitary {N : ℕ} (σ : Equiv.Perm (Fin N)) : Matrix.unitaryGroup (Fin N) ℂ :=
  ⟨σ.permMatrix ℂ, by
    rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, Matrix.conjTranspose_permMatrix,
      ← Matrix.permMatrix_mul, inv_mul_cancel, Matrix.permMatrix_one]⟩

private theorem permUnitary_mul_apply {N : ℕ} (σ : Equiv.Perm (Fin N))
    (U : Matrix.unitaryGroup (Fin N) ℂ) (i j : Fin N) :
    ((permUnitary σ * U : Matrix.unitaryGroup (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) i j =
      (U : Matrix (Fin N) (Fin N) ℂ) (σ i) j := by
  change (σ.permMatrix ℂ * (U : Matrix (Fin N) (Fin N) ℂ)) i j = _
  rw [Matrix.mul_apply]
  simp [Equiv.Perm.permMatrix]

private theorem mul_permUnitary_apply {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ)
    (σ : Equiv.Perm (Fin N)) (i j : Fin N) :
    ((U * permUnitary σ : Matrix.unitaryGroup (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) i j =
      (U : Matrix (Fin N) (Fin N) ℂ) i (σ⁻¹ j) := by
  change ((U : Matrix (Fin N) (Fin N) ℂ) * σ.permMatrix ℂ) i j = _
  rw [Matrix.mul_apply, Finset.sum_eq_single (σ⁻¹ j)]
  · simp [Equiv.Perm.permMatrix, Equiv.Perm.inv_def]
  · intro k _ hk
    have hne : σ k ≠ j := fun h => hk (by rw [← h, Equiv.Perm.inv_def, Equiv.symm_apply_apply])
    simp [Equiv.Perm.permMatrix, hne]
  · intro h; exact (h (Finset.mem_univ _)).elim

private theorem phaseDiag_mul_apply {N : ℕ} (d : Fin N → ℂ) (hd : ∀ i, d i * star (d i) = 1)
    (U : Matrix.unitaryGroup (Fin N) ℂ) (i j : Fin N) :
    ((phaseDiag d hd * U : Matrix.unitaryGroup (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) i j =
      d i * (U : Matrix (Fin N) (Fin N) ℂ) i j := by
  change (Matrix.diagonal d * (U : Matrix (Fin N) (Fin N) ℂ)) i j = _
  simp [Matrix.diagonal_mul]

private theorem mul_phaseDiag_apply {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ)
    (d : Fin N → ℂ) (hd : ∀ i, d i * star (d i) = 1) (i j : Fin N) :
    ((U * phaseDiag d hd : Matrix.unitaryGroup (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) i j =
      (U : Matrix (Fin N) (Fin N) ℂ) i j * d j := by
  change ((U : Matrix (Fin N) (Fin N) ℂ) * Matrix.diagonal d) i j = _
  simp [Matrix.mul_diagonal]

/-- 2×2 Hadamard rotation embedded on two distinct indices `p ≠ q` of `Fin N`. -/
private noncomputable def hadamardPair {N : ℕ} (p q : Fin N) (hpq : p ≠ q) :
    Matrix.unitaryGroup (Fin N) ℂ :=
  let s : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
  ⟨Matrix.of fun i j =>
      if i = p ∧ j = p then s
      else if i = p ∧ j = q then s
      else if i = q ∧ j = p then s
      else if i = q ∧ j = q then -s
      else if i = j then 1 else 0, by
    have hs : s * s = 1 / 2 := by
      dsimp only [s]
      rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
      norm_num
    have hsc : star s = s := by simp [s]
    rw [Matrix.mem_unitaryGroup_iff]
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.star_apply, Matrix.of_apply]
    have hqp : q ≠ p := hpq.symm
    by_cases hip : i = p
    · rw [Finset.sum_eq_add p q hpq
        (fun k _ hk => by simp [hip, hk.1, hk.2, Ne.symm hk.1, hpq])
        (by simp) (by simp)]
      by_cases hjp : j = p
      · simp [hip, hjp, hqp, hsc, hs]; ring
      · by_cases hjq : j = q
        · simp [hip, hjq, hpq, hqp, hsc, hs]
        · simp [hip, hpq, hqp, hjp, hjq, Ne.symm hjp]
    · by_cases hiq : i = q
      · rw [Finset.sum_eq_add p q hpq
          (fun k _ hk => by simp [hiq, hk.1, hk.2, Ne.symm hk.2, hqp])
          (by simp) (by simp)]
        by_cases hjp : j = p
        · simp [hiq, hjp, hpq, hqp, hsc, hs]
        · by_cases hjq : j = q
          · simp [hiq, hjq, hpq, hqp, hsc, hs]; ring
          · simp [hiq, hpq, hqp, hjp, hjq, Ne.symm hjq]
      · rw [Finset.sum_eq_single i]
        · by_cases hij : i = j
          · subst hij; simp [hip, hiq]
          · simp [hip, hiq, hij, Ne.symm hij]
        · intro k _ hki
          simp [hip, hiq, Ne.symm hki]
        · intro hi; exact (hi (Finset.mem_univ i)).elim⟩

private theorem hadamardPair_mul_apply_left {N : ℕ} {p q : Fin N} (hpq : p ≠ q)
    (U : Matrix.unitaryGroup (Fin N) ℂ) (j : Fin N) :
    ((hadamardPair p q hpq * U : Matrix.unitaryGroup (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) p j =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
        ((U : Matrix (Fin N) (Fin N) ℂ) p j + (U : Matrix (Fin N) (Fin N) ℂ) q j) := by
  change ((hadamardPair p q hpq : Matrix (Fin N) (Fin N) ℂ) *
    (U : Matrix (Fin N) (Fin N) ℂ)) p j = _
  rw [Matrix.mul_apply]
  rw [Finset.sum_eq_add p q hpq
    (fun k _ hk => by simp [hadamardPair, hk.1, hk.2, Ne.symm hk.1, hpq])
    (by simp) (by simp)]
  simp [hadamardPair, mul_add]

private theorem mul_hadamardPair_apply_left {N : ℕ} {p q : Fin N} (hpq : p ≠ q)
    (U : Matrix.unitaryGroup (Fin N) ℂ) (i : Fin N) :
    ((U * hadamardPair p q hpq : Matrix.unitaryGroup (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) i p =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
        ((U : Matrix (Fin N) (Fin N) ℂ) i p + (U : Matrix (Fin N) (Fin N) ℂ) i q) := by
  change ((U : Matrix (Fin N) (Fin N) ℂ) *
    (hadamardPair p q hpq : Matrix (Fin N) (Fin N) ℂ)) i p = _
  rw [Matrix.mul_apply]
  rw [Finset.sum_eq_add p q hpq
    (fun k _ hk => by simp [hadamardPair, hk.1, hk.2, hpq])
    (by simp) (by simp)]
  simp [hadamardPair, hpq, mul_add, mul_comm]

/-- The quartic Haar moment `∫ U_{a j₁} U_{b j₂} conj(U_{c j₁} U_{d j₂})`. -/
private noncomputable def quarticMoment {N : ℕ} (a b c d j₁ j₂ : Fin N) : ℂ :=
  ∫ U : Matrix.unitaryGroup (Fin N) ℂ,
    (U : Matrix (Fin N) (Fin N) ℂ) a j₁ * (U : Matrix (Fin N) (Fin N) ℂ) b j₂ *
      star ((U : Matrix (Fin N) (Fin N) ℂ) c j₁) * star ((U : Matrix (Fin N) (Fin N) ℂ) d j₂)
    ∂(unitaryHaar N)

private theorem continuous_quarticIntegrand {N : ℕ} (a b c d j₁ j₂ : Fin N) :
    Continuous (fun U : Matrix.unitaryGroup (Fin N) ℂ =>
      (U : Matrix (Fin N) (Fin N) ℂ) a j₁ * (U : Matrix (Fin N) (Fin N) ℂ) b j₂ *
        star ((U : Matrix (Fin N) (Fin N) ℂ) c j₁) * star ((U : Matrix (Fin N) (Fin N) ℂ) d j₂)) :=
  (((continuous_unitary_entry a j₁).mul (continuous_unitary_entry b j₂)).mul
    (continuous_unitary_entry c j₁).star).mul (continuous_unitary_entry d j₂).star

/-- Helper: `I^{a + b - c - d} ≠ 1` whenever the integer exponent is nonzero
(since `-2 ≤ a + b - c - d ≤ 2`). -/
private theorem phase_prod_ne_one {a b c d : Bool}
    (h : (if a then (1 : ℤ) else 0) + (if b then 1 else 0) -
         (if c then 1 else 0) - (if d then 1 else 0) ≠ 0) :
    (if a then Complex.I else 1) * (if b then Complex.I else 1) *
      star (if c then Complex.I else 1) * star (if d then Complex.I else 1) ≠ 1 := by
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp only [Bool.false_eq_true, ↓reduceIte, mul_one, one_mul, star_one, Complex.star_def,
      Complex.conj_I, mul_neg, neg_mul, neg_neg, Complex.I_mul_I] at h ⊢
  all_goals try exact (h (by omega)).elim
  all_goals intro heq
  all_goals have := congrArg Complex.re heq; norm_num at this

/-- Phase invariance on rows: `quarticMoment` vanishes unless `{a, b} = {c, d}` as multisets. -/
private theorem quarticMoment_eq_zero_of_row_mismatch {N : ℕ} {a b c d j₁ j₂ : Fin N}
    (h1 : ¬(a = c ∧ b = d)) (h2 : ¬(a = d ∧ b = c)) :
    quarticMoment a b c d j₁ j₂ = 0 := by
  have hcount : ∃ r : Fin N,
      (if a = r then (1 : ℤ) else 0) + (if b = r then 1 else 0) -
      (if c = r then 1 else 0) - (if d = r then 1 else 0) ≠ 0 := by
    by_cases hac : a = c
    · refine ⟨b, ?_⟩
      grind
    · by_cases had : a = d
      · refine ⟨b, ?_⟩
        grind
      · refine ⟨a, ?_⟩
        grind
  obtain ⟨r, hr⟩ := hcount
  -- Multiply on the left by `phaseDiag` putting `I` at row `r` and `1` elsewhere.
  let dFun : Fin N → ℂ := fun i => if i = r then Complex.I else 1
  have hd : ∀ i, dFun i * star (dFun i) = 1 := fun i => by
    dsimp only [dFun]; split_ifs <;> simp
  have hinv := integral_unitaryHaar_mul_left N (phaseDiag dFun hd)
    (fun U => (U : Matrix (Fin N) (Fin N) ℂ) a j₁ * (U : Matrix (Fin N) (Fin N) ℂ) b j₂ *
      star ((U : Matrix (Fin N) (Fin N) ℂ) c j₁) * star ((U : Matrix (Fin N) (Fin N) ℂ) d j₂))
  have hfactor : ∀ U : Matrix.unitaryGroup (Fin N) ℂ,
      ((phaseDiag dFun hd * U : Matrix.unitaryGroup (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) a j₁ *
      ((phaseDiag dFun hd * U : Matrix.unitaryGroup (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) b j₂ *
      star (((phaseDiag dFun hd * U : Matrix.unitaryGroup (Fin N) ℂ) :
        Matrix (Fin N) (Fin N) ℂ) c j₁) *
      star (((phaseDiag dFun hd * U : Matrix.unitaryGroup (Fin N) ℂ) :
        Matrix (Fin N) (Fin N) ℂ) d j₂) =
      (dFun a * dFun b * star (dFun c) * star (dFun d)) *
        ((U : Matrix (Fin N) (Fin N) ℂ) a j₁ * (U : Matrix (Fin N) (Fin N) ℂ) b j₂ *
          star ((U : Matrix (Fin N) (Fin N) ℂ) c j₁) *
          star ((U : Matrix (Fin N) (Fin N) ℂ) d j₂)) := by
    intro U
    simp only [phaseDiag_mul_apply, star_mul']
    ring
  simp_rw [hfactor] at hinv
  rw [integral_const_mul] at hinv
  have hcoef_ne : dFun a * dFun b * star (dFun c) * star (dFun d) ≠ 1 := by
    simpa only [dFun, decide_eq_true_eq] using
      phase_prod_ne_one (a := decide (a = r)) (b := decide (b = r))
        (c := decide (c = r)) (d := decide (d = r)) (by simpa only [decide_eq_true_eq] using hr)
  have hzero : (dFun a * dFun b * star (dFun c) * star (dFun d) - 1) *
      quarticMoment a b c d j₁ j₂ = 0 := by
    unfold quarticMoment
    linear_combination hinv
  exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hcoef_ne)

/-- Phase invariance on columns: for `j₁ ≠ j₂`, a mixed-column quartic moment with imbalanced
column multiplicities vanishes. -/
private theorem integral_col_imbalance_zero {N : ℕ} {a : Fin N} {j₁ j₂ k₁ k₂ : Fin N}
    (r : Fin N)
    (hr : (if j₁ = r then (1 : ℤ) else 0) + (if j₂ = r then 1 else 0) -
          (if k₁ = r then 1 else 0) - (if k₂ = r then 1 else 0) ≠ 0) :
    ∫ U : Matrix.unitaryGroup (Fin N) ℂ,
      (U : Matrix (Fin N) (Fin N) ℂ) a j₁ * (U : Matrix (Fin N) (Fin N) ℂ) a j₂ *
        star ((U : Matrix (Fin N) (Fin N) ℂ) a k₁) * star ((U : Matrix (Fin N) (Fin N) ℂ) a k₂)
      ∂(unitaryHaar N) = 0 := by
  let dFun : Fin N → ℂ := fun i => if i = r then Complex.I else 1
  have hd : ∀ i, dFun i * star (dFun i) = 1 := fun i => by
    dsimp only [dFun]; split_ifs <;> simp
  have hinv := integral_unitaryHaar_mul_right N (phaseDiag dFun hd)
    (fun U => (U : Matrix (Fin N) (Fin N) ℂ) a j₁ * (U : Matrix (Fin N) (Fin N) ℂ) a j₂ *
      star ((U : Matrix (Fin N) (Fin N) ℂ) a k₁) * star ((U : Matrix (Fin N) (Fin N) ℂ) a k₂))
  have hfactor : ∀ U : Matrix.unitaryGroup (Fin N) ℂ,
      ((U * phaseDiag dFun hd : Matrix.unitaryGroup (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) a j₁ *
      ((U * phaseDiag dFun hd : Matrix.unitaryGroup (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) a j₂ *
      star (((U * phaseDiag dFun hd : Matrix.unitaryGroup (Fin N) ℂ) :
        Matrix (Fin N) (Fin N) ℂ) a k₁) *
      star (((U * phaseDiag dFun hd : Matrix.unitaryGroup (Fin N) ℂ) :
        Matrix (Fin N) (Fin N) ℂ) a k₂) =
      (dFun j₁ * dFun j₂ * star (dFun k₁) * star (dFun k₂)) *
        ((U : Matrix (Fin N) (Fin N) ℂ) a j₁ * (U : Matrix (Fin N) (Fin N) ℂ) a j₂ *
          star ((U : Matrix (Fin N) (Fin N) ℂ) a k₁) *
          star ((U : Matrix (Fin N) (Fin N) ℂ) a k₂)) := by
    intro U
    simp only [mul_phaseDiag_apply, star_mul']
    ring
  simp_rw [hfactor] at hinv
  rw [integral_const_mul] at hinv
  have hcoef_ne : dFun j₁ * dFun j₂ * star (dFun k₁) * star (dFun k₂) ≠ 1 := by
    simpa only [dFun, decide_eq_true_eq] using
      phase_prod_ne_one (a := decide (j₁ = r)) (b := decide (j₂ = r))
        (c := decide (k₁ = r)) (d := decide (k₂ = r)) (by simpa only [decide_eq_true_eq] using hr)
  have hzero : (dFun j₁ * dFun j₂ * star (dFun k₁) * star (dFun k₂) - 1) *
      (∫ U : Matrix.unitaryGroup (Fin N) ℂ,
        (U : Matrix (Fin N) (Fin N) ℂ) a j₁ * (U : Matrix (Fin N) (Fin N) ℂ) a j₂ *
          star ((U : Matrix (Fin N) (Fin N) ℂ) a k₁) * star ((U : Matrix (Fin N) (Fin N) ℂ) a k₂)
        ∂(unitaryHaar N)) = 0 := by linear_combination hinv
  exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hcoef_ne)

/-- Permutation invariance of `quarticMoment` under row permutations. -/
private theorem quarticMoment_row_perm {N : ℕ} (σ : Equiv.Perm (Fin N)) (a b c d j₁ j₂ : Fin N) :
    quarticMoment (σ a) (σ b) (σ c) (σ d) j₁ j₂ = quarticMoment a b c d j₁ j₂ := by
  unfold quarticMoment
  have h := integral_unitaryHaar_mul_left N (permUnitary σ)
    (fun U => (U : Matrix (Fin N) (Fin N) ℂ) a j₁ * (U : Matrix (Fin N) (Fin N) ℂ) b j₂ *
      star ((U : Matrix (Fin N) (Fin N) ℂ) c j₁) * star ((U : Matrix (Fin N) (Fin N) ℂ) d j₂))
  simpa only [permUnitary_mul_apply] using h

/-- Permutation invariance of `quarticMoment` under column permutations. -/
private theorem quarticMoment_col_perm {N : ℕ} (σ : Equiv.Perm (Fin N)) (a b c d j₁ j₂ : Fin N) :
    quarticMoment a b c d (σ j₁) (σ j₂) = quarticMoment a b c d j₁ j₂ := by
  unfold quarticMoment
  have h := integral_unitaryHaar_mul_right N (permUnitary σ⁻¹)
    (fun U => (U : Matrix (Fin N) (Fin N) ℂ) a j₁ * (U : Matrix (Fin N) (Fin N) ℂ) b j₂ *
      star ((U : Matrix (Fin N) (Fin N) ℂ) c j₁) * star ((U : Matrix (Fin N) (Fin N) ℂ) d j₂))
  simpa only [mul_permUnitary_apply, inv_inv] using h

/-- Every unitary matrix has unit columns: `∑ a, U_{a j} * star(U_{a j}) = 1`. -/
private theorem sum_col_norm_sq {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ) (j : Fin N) :
    ∑ a : Fin N, (U : Matrix (Fin N) (Fin N) ℂ) a j *
      star ((U : Matrix (Fin N) (Fin N) ℂ) a j) = 1 := by
  have h := Matrix.mem_unitaryGroup_iff'.mp U.2
  have hjj := congrFun (congrFun h j) j
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at hjj
  simpa [Matrix.star_apply, mul_comm] using hjj

/-- Distinct columns of a unitary matrix are orthogonal: `∑ a, U_{a j₁} * star(U_{a j₂}) = 0`. -/
private theorem sum_col_orthog {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ) {j₁ j₂ : Fin N}
    (h : j₁ ≠ j₂) :
    ∑ a : Fin N, (U : Matrix (Fin N) (Fin N) ℂ) a j₁ *
      star ((U : Matrix (Fin N) (Fin N) ℂ) a j₂) = 0 := by
  have hU := Matrix.mem_unitaryGroup_iff'.mp U.2
  have hij := congrFun (congrFun hU j₂) j₁
  rw [Matrix.mul_apply, Matrix.one_apply_ne h.symm] at hij
  simpa [Matrix.star_apply, mul_comm] using hij

private theorem inv_sqrt2_pow4 : ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 4) = (1 / 4 : ℂ) := by
  have h2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 1 / 2 := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
  calc (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 4
      = ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) *
        ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) := by ring
    _ = 1 / 4 := by rw [h2]; norm_num

/-- Exact same-column quartic Haar moment for `N ≥ 2`:
`∫ U_{a j} U_{b j} conj(U_{c j} U_{d j}) dU = (δ_{ac} δ_{bd} + δ_{ad} δ_{bc}) / (N (N + 1))`. -/
private theorem quarticMoment_same_col {N : ℕ} (hN : 2 ≤ N) (a b c d j : Fin N) :
    quarticMoment a b c d j j =
      ((if a = c ∧ b = d then (1 : ℂ) else 0) + (if a = d ∧ b = c then 1 else 0)) /
        ((N : ℂ) * ((N : ℂ) + 1)) := by
  let p : Fin N := ⟨0, by omega⟩
  let q : Fin N := ⟨1, by omega⟩
  have hpq : p ≠ q := by simp [p, q, Fin.ext_iff]
  set α : ℂ := quarticMoment p p p p j j
  set β : ℂ := quarticMoment p q p q j j
  have hα_eq (r : Fin N) : quarticMoment r r r r j j = α := by
    simpa [α] using quarticMoment_row_perm (Equiv.swap p r) p p p p j j
  have hβ_eq {r s : Fin N} (hrs : r ≠ s) : quarticMoment r s r s j j = β := by
    have hex : ∃ σ : Equiv.Perm (Fin N), σ p = r ∧ σ q = s := by
      let σ₁ := Equiv.swap p r
      let q' := σ₁ q
      have hq'r : q' ≠ r := by
        intro h
        exact hpq (σ₁.injective (by simpa [q', σ₁] using h.symm))
      let σ₂ := Equiv.swap q' s
      refine ⟨σ₂ * σ₁, ?_, ?_⟩
      · simp only [Equiv.Perm.mul_apply, σ₁, σ₂, Equiv.swap_apply_left]
        exact Equiv.swap_apply_of_ne_of_ne hq'r.symm hrs
      · simp [σ₂, q']
    obtain ⟨σ, hσp, hσq⟩ := hex
    have h := quarticMoment_row_perm σ p q p q j j
    rw [hσp, hσq] at h
    exact h
  have hβ_swap {r s : Fin N} (hrs : r ≠ s) : quarticMoment r s s r j j = β := by
    rw [← hβ_eq hrs]
    unfold quarticMoment
    refine integral_congr_ae (ae_of_all _ fun U => by ring)
  -- Relation 1: `N * α + N * (N - 1) * β = 1` from `(∑ r, |U_{r j}|^2)^2 = 1`.
  have hrel1 : (N : ℂ) * α + (N : ℂ) * ((N : ℂ) - 1) * β = 1 := by
    have hsum_one : ∀ U : Matrix.unitaryGroup (Fin N) ℂ,
        ∑ r : Fin N, ∑ s : Fin N,
          (U : Matrix (Fin N) (Fin N) ℂ) r j * (U : Matrix (Fin N) (Fin N) ℂ) s j *
            star ((U : Matrix (Fin N) (Fin N) ℂ) r j) *
            star ((U : Matrix (Fin N) (Fin N) ℂ) s j) = 1 := by
      intro U
      have h1 := sum_col_norm_sq U j
      have hsq : (∑ r : Fin N, (U : Matrix (Fin N) (Fin N) ℂ) r j *
            star ((U : Matrix (Fin N) (Fin N) ℂ) r j)) *
          (∑ s : Fin N, (U : Matrix (Fin N) (Fin N) ℂ) s j *
            star ((U : Matrix (Fin N) (Fin N) ℂ) s j)) = 1 := by rw [h1, mul_one]
      rw [Finset.sum_mul] at hsq
      simp_rw [Finset.mul_sum] at hsq
      rw [← hsq]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring
    have hint1 : ∫ U : Matrix.unitaryGroup (Fin N) ℂ, (1 : ℂ) ∂(unitaryHaar N) = 1 := by
      have : IsProbabilityMeasure (unitaryHaar N) := isProbabilityMeasure_unitaryHaar N
      simp
    have hint_sum : ∫ U : Matrix.unitaryGroup (Fin N) ℂ,
        (∑ r : Fin N, ∑ s : Fin N,
          (U : Matrix (Fin N) (Fin N) ℂ) r j * (U : Matrix (Fin N) (Fin N) ℂ) s j *
            star ((U : Matrix (Fin N) (Fin N) ℂ) r j) *
            star ((U : Matrix (Fin N) (Fin N) ℂ) s j)) ∂(unitaryHaar N) =
        ∑ r : Fin N, ∑ s : Fin N, quarticMoment r s r s j j := by
      rw [integral_finsetSum _ fun r _ =>
        integrable_finsetSum _ fun s _ =>
          continuous_integrable_unitaryHaar (continuous_quarticIntegrand r s r s j j)]
      refine Finset.sum_congr rfl fun r _ =>
        integral_finsetSum _ fun s _ =>
          continuous_integrable_unitaryHaar (continuous_quarticIntegrand r s r s j j)
    have heval : (∑ r : Fin N, ∑ s : Fin N, quarticMoment r s r s j j) =
        (N : ℂ) * α + (N : ℂ) * ((N : ℂ) - 1) * β := by
      have hinner (r : Fin N) : (∑ s : Fin N, quarticMoment r s r s j j) =
          α + ((N : ℂ) - 1) * β := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r), hα_eq r]
        congr 1
        rw [Finset.sum_congr rfl fun s hs => hβ_eq (Finset.mem_erase.mp hs).1.symm,
          Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        have hNpos : 1 ≤ N := by omega
        rw [Nat.cast_sub hNpos, Nat.cast_one]
      simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    calc (N : ℂ) * α + (N : ℂ) * ((N : ℂ) - 1) * β
        = ∑ r : Fin N, ∑ s : Fin N, quarticMoment r s r s j j := heval.symm
      _ = ∫ U : Matrix.unitaryGroup (Fin N) ℂ,
          (∑ r : Fin N, ∑ s : Fin N,
            (U : Matrix (Fin N) (Fin N) ℂ) r j * (U : Matrix (Fin N) (Fin N) ℂ) s j *
              star ((U : Matrix (Fin N) (Fin N) ℂ) r j) *
              star ((U : Matrix (Fin N) (Fin N) ℂ) s j)) ∂(unitaryHaar N) := hint_sum.symm
      _ = ∫ U : Matrix.unitaryGroup (Fin N) ℂ, (1 : ℂ) ∂(unitaryHaar N) :=
          integral_congr_ae (ae_of_all _ hsum_one)
      _ = 1 := hint1
  -- Relation 2: `α = 2 * β` via left multiplication by `hadamardPair p q hpq`.
  have hrel2 : α = 2 * β := by
    have hinv := integral_unitaryHaar_mul_left N (hadamardPair p q hpq)
      (fun U => (U : Matrix (Fin N) (Fin N) ℂ) p j * (U : Matrix (Fin N) (Fin N) ℂ) p j *
        star ((U : Matrix (Fin N) (Fin N) ℂ) p j) * star ((U : Matrix (Fin N) (Fin N) ℂ) p j))
    have hexpand : ∀ U : Matrix.unitaryGroup (Fin N) ℂ,
        ((hadamardPair p q hpq * U : Matrix.unitaryGroup (Fin N) ℂ) :
          Matrix (Fin N) (Fin N) ℂ) p j *
        ((hadamardPair p q hpq * U : Matrix.unitaryGroup (Fin N) ℂ) :
          Matrix (Fin N) (Fin N) ℂ) p j *
        star (((hadamardPair p q hpq * U : Matrix.unitaryGroup (Fin N) ℂ) :
          Matrix (Fin N) (Fin N) ℂ) p j) *
        star (((hadamardPair p q hpq * U : Matrix.unitaryGroup (Fin N) ℂ) :
          Matrix (Fin N) (Fin N) ℂ) p j) =
        (1 / 4 : ℂ) * ∑ a₁ ∈ ({p, q} : Finset (Fin N)), ∑ a₂ ∈ ({p, q} : Finset (Fin N)),
          ∑ a₃ ∈ ({p, q} : Finset (Fin N)), ∑ a₄ ∈ ({p, q} : Finset (Fin N)),
            (U : Matrix (Fin N) (Fin N) ℂ) a₁ j * (U : Matrix (Fin N) (Fin N) ℂ) a₂ j *
              star ((U : Matrix (Fin N) (Fin N) ℂ) a₃ j) *
              star ((U : Matrix (Fin N) (Fin N) ℂ) a₄ j) := by
      intro U
      simp only [hadamardPair_mul_apply_left, star_mul', Complex.star_def, Complex.conj_ofReal,
        Finset.sum_pair hpq, map_add]
      linear_combination (((U : Matrix _ _ ℂ) p j + (U : Matrix _ _ ℂ) q j) *
        ((U : Matrix _ _ ℂ) p j + (U : Matrix _ _ ℂ) q j) *
        ((starRingEnd ℂ) ((U : Matrix _ _ ℂ) p j) + (starRingEnd ℂ) ((U : Matrix _ _ ℂ) q j)) *
        ((starRingEnd ℂ) ((U : Matrix _ _ ℂ) p j) + (starRingEnd ℂ) ((U : Matrix _ _ ℂ) q j))) *
        inv_sqrt2_pow4
    simp_rw [hexpand] at hinv
    rw [integral_const_mul] at hinv
    have hint4 : ∫ U : Matrix.unitaryGroup (Fin N) ℂ,
        (∑ a₁ ∈ ({p, q} : Finset (Fin N)), ∑ a₂ ∈ ({p, q} : Finset (Fin N)),
          ∑ a₃ ∈ ({p, q} : Finset (Fin N)), ∑ a₄ ∈ ({p, q} : Finset (Fin N)),
            (U : Matrix (Fin N) (Fin N) ℂ) a₁ j * (U : Matrix (Fin N) (Fin N) ℂ) a₂ j *
              star ((U : Matrix (Fin N) (Fin N) ℂ) a₃ j) *
              star ((U : Matrix (Fin N) (Fin N) ℂ) a₄ j)) ∂(unitaryHaar N) =
        ∑ a₁ ∈ ({p, q} : Finset (Fin N)), ∑ a₂ ∈ ({p, q} : Finset (Fin N)),
          ∑ a₃ ∈ ({p, q} : Finset (Fin N)), ∑ a₄ ∈ ({p, q} : Finset (Fin N)),
            quarticMoment a₁ a₂ a₃ a₄ j j := by
      rw [integral_finsetSum _ fun _ _ => integrable_finsetSum _ fun _ _ =>
        integrable_finsetSum _ fun _ _ => integrable_finsetSum _ fun _ _ =>
          continuous_integrable_unitaryHaar (continuous_quarticIntegrand _ _ _ _ j j)]
      refine Finset.sum_congr rfl fun _ _ => ?_
      rw [integral_finsetSum _ fun _ _ => integrable_finsetSum _ fun _ _ =>
        integrable_finsetSum _ fun _ _ =>
          continuous_integrable_unitaryHaar (continuous_quarticIntegrand _ _ _ _ j j)]
      refine Finset.sum_congr rfl fun _ _ => ?_
      rw [integral_finsetSum _ fun _ _ => integrable_finsetSum _ fun _ _ =>
        continuous_integrable_unitaryHaar (continuous_quarticIntegrand _ _ _ _ j j)]
      refine Finset.sum_congr rfl fun _ _ => ?_
      exact integral_finsetSum _ fun _ _ =>
        continuous_integrable_unitaryHaar (continuous_quarticIntegrand _ _ _ _ j j)
    rw [hint4] at hinv
    simp only [Finset.sum_pair hpq] at hinv
    have hqp : q ≠ p := hpq.symm
    have h0 (a₁ a₂ a₃ a₄ : Fin N) (h1 : ¬(a₁ = a₃ ∧ a₂ = a₄)) (h2 : ¬(a₁ = a₄ ∧ a₂ = a₃)) :
        quarticMoment a₁ a₂ a₃ a₄ j j = 0 := quarticMoment_eq_zero_of_row_mismatch h1 h2
    rw [hα_eq p, hα_eq q, hβ_eq hpq, hβ_eq hqp, hβ_swap hpq, hβ_swap hqp,
      h0 p p p q (by simp [hpq]) (by simp [hpq]),
      h0 p p q p (by simp [hpq]) (by simp [hpq]),
      h0 p p q q (by simp [hpq]) (by simp [hpq]),
      h0 p q p p (by simp [hqp]) (by simp [hqp]),
      h0 p q q q (by simp [hpq]) (by simp [hpq]),
      h0 q p p p (by simp [hqp]) (by simp [hqp]),
      h0 q p q q (by simp [hpq]) (by simp [hpq]),
      h0 q q p p (by simp [hqp]) (by simp [hqp]),
      h0 q q p q (by simp [hqp]) (by simp [hqp]),
      h0 q q q p (by simp [hqp]) (by simp [hqp])] at hinv
    change (1 / 4 : ℂ) * _ = α at hinv
    linear_combination -2 * hinv
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN1 : (N : ℂ) + 1 ≠ 0 := by
    have : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    exact_mod_cast this.ne'
  have hβ_val : β = 1 / ((N : ℂ) * ((N : ℂ) + 1)) := by
    rw [hrel2] at hrel1
    have hmul : (N : ℂ) * ((N : ℂ) + 1) * β = 1 := by linear_combination hrel1
    field_simp [hN0, hN1]
    linear_combination hmul
  have hα_val : α = 2 / ((N : ℂ) * ((N : ℂ) + 1)) := by
    rw [hrel2, hβ_val]; ring
  by_cases h1 : a = c ∧ b = d
  · rcases h1 with ⟨rfl, rfl⟩
    by_cases hab : a = b
    · subst hab
      simp [hα_eq a, hα_val]
      ring
    · simp [hβ_eq hab, hβ_val, hab, Ne.symm hab]
  · by_cases h2 : a = d ∧ b = c
    · rcases h2 with ⟨rfl, rfl⟩
      have hab : a ≠ b := fun h => h1 ⟨h, h.symm⟩
      simp [hβ_swap hab, hβ_val, hab, Ne.symm hab]
    · simp [quarticMoment_eq_zero_of_row_mismatch h1 h2, h1, h2]

/-- Exact distinct-column quartic Haar moment for `N ≥ 2` and `j₁ ≠ j₂`:
`∫ U_{a j₁} U_{b j₂} conj(U_{c j₁} U_{d j₂}) dU =
  (N δ_{ac} δ_{bd} - δ_{ad} δ_{bc}) / (N (N + 1) (N - 1))`. -/
private theorem quarticMoment_diff_col {N : ℕ} (hN : 2 ≤ N) (a b c d : Fin N)
    {j₁ j₂ : Fin N} (hj : j₁ ≠ j₂) :
    quarticMoment a b c d j₁ j₂ =
      ((N : ℂ) * (if a = c ∧ b = d then 1 else 0) - (if a = d ∧ b = c then 1 else 0)) /
        ((N : ℂ) * ((N : ℂ) + 1) * ((N : ℂ) - 1)) := by
  let p : Fin N := ⟨0, by omega⟩
  let q : Fin N := ⟨1, by omega⟩
  have hpq : p ≠ q := by simp [p, q, Fin.ext_iff]
  set γ : ℂ := quarticMoment p p p p j₁ j₂
  set δ : ℂ := quarticMoment p q p q j₁ j₂
  set η : ℂ := quarticMoment p q q p j₁ j₂
  have hex_perm {r s : Fin N} (hrs : r ≠ s) :
      ∃ σ : Equiv.Perm (Fin N), σ p = r ∧ σ q = s := by
    let σ₁ := Equiv.swap p r
    let q' := σ₁ q
    have hq'r : q' ≠ r := fun h => hpq (σ₁.injective (by simpa [q', σ₁] using h.symm))
    let σ₂ := Equiv.swap q' s
    refine ⟨σ₂ * σ₁, ?_, by simp [σ₂, q']⟩
    simp only [Equiv.Perm.mul_apply, σ₁, σ₂, Equiv.swap_apply_left]
    exact Equiv.swap_apply_of_ne_of_ne hq'r.symm hrs
  have hγ_eq (r : Fin N) : quarticMoment r r r r j₁ j₂ = γ := by
    simpa [γ] using quarticMoment_row_perm (Equiv.swap p r) p p p p j₁ j₂
  have hδ_eq {r s : Fin N} (hrs : r ≠ s) : quarticMoment r s r s j₁ j₂ = δ := by
    obtain ⟨σ, hσp, hσq⟩ := hex_perm hrs
    have h := quarticMoment_row_perm σ p q p q j₁ j₂
    rwa [hσp, hσq] at h
  have hη_eq {r s : Fin N} (hrs : r ≠ s) : quarticMoment r s s r j₁ j₂ = η := by
    obtain ⟨σ, hσp, hσq⟩ := hex_perm hrs
    have h := quarticMoment_row_perm σ p q q p j₁ j₂
    rwa [hσp, hσq] at h
  -- Relation 1: `N * γ + N * (N - 1) * δ = 1`.
  have hrel1 : (N : ℂ) * γ + (N : ℂ) * ((N : ℂ) - 1) * δ = 1 := by
    have hsum_one : ∀ U : Matrix.unitaryGroup (Fin N) ℂ,
        ∑ r : Fin N, ∑ s : Fin N,
          (U : Matrix (Fin N) (Fin N) ℂ) r j₁ * (U : Matrix (Fin N) (Fin N) ℂ) s j₂ *
            star ((U : Matrix (Fin N) (Fin N) ℂ) r j₁) *
            star ((U : Matrix (Fin N) (Fin N) ℂ) s j₂) = 1 := by
      intro U
      have hsq : (∑ r : Fin N, (U : Matrix (Fin N) (Fin N) ℂ) r j₁ *
            star ((U : Matrix (Fin N) (Fin N) ℂ) r j₁)) *
          (∑ s : Fin N, (U : Matrix (Fin N) (Fin N) ℂ) s j₂ *
            star ((U : Matrix (Fin N) (Fin N) ℂ) s j₂)) = 1 := by
        rw [sum_col_norm_sq U j₁, sum_col_norm_sq U j₂, mul_one]
      rw [Finset.sum_mul] at hsq
      simp_rw [Finset.mul_sum] at hsq
      rw [← hsq]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring
    have hint1 : ∫ U : Matrix.unitaryGroup (Fin N) ℂ, (1 : ℂ) ∂(unitaryHaar N) = 1 := by
      have : IsProbabilityMeasure (unitaryHaar N) := isProbabilityMeasure_unitaryHaar N
      simp
    have hint_sum : ∫ U : Matrix.unitaryGroup (Fin N) ℂ,
        (∑ r : Fin N, ∑ s : Fin N,
          (U : Matrix (Fin N) (Fin N) ℂ) r j₁ * (U : Matrix (Fin N) (Fin N) ℂ) s j₂ *
            star ((U : Matrix (Fin N) (Fin N) ℂ) r j₁) *
            star ((U : Matrix (Fin N) (Fin N) ℂ) s j₂)) ∂(unitaryHaar N) =
        ∑ r : Fin N, ∑ s : Fin N, quarticMoment r s r s j₁ j₂ := by
      rw [integral_finsetSum _ fun r _ =>
        integrable_finsetSum _ fun s _ =>
          continuous_integrable_unitaryHaar (continuous_quarticIntegrand r s r s j₁ j₂)]
      refine Finset.sum_congr rfl fun r _ =>
        integral_finsetSum _ fun s _ =>
          continuous_integrable_unitaryHaar (continuous_quarticIntegrand r s r s j₁ j₂)
    have heval : (∑ r : Fin N, ∑ s : Fin N, quarticMoment r s r s j₁ j₂) =
        (N : ℂ) * γ + (N : ℂ) * ((N : ℂ) - 1) * δ := by
      have hinner (r : Fin N) : (∑ s : Fin N, quarticMoment r s r s j₁ j₂) =
          γ + ((N : ℂ) - 1) * δ := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r), hγ_eq r]
        congr 1
        rw [Finset.sum_congr rfl fun s hs => hδ_eq (Finset.mem_erase.mp hs).1.symm,
          Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
      simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    calc (N : ℂ) * γ + (N : ℂ) * ((N : ℂ) - 1) * δ
        = ∑ r : Fin N, ∑ s : Fin N, quarticMoment r s r s j₁ j₂ := heval.symm
      _ = ∫ U : Matrix.unitaryGroup (Fin N) ℂ,
          (∑ r : Fin N, ∑ s : Fin N,
            (U : Matrix (Fin N) (Fin N) ℂ) r j₁ * (U : Matrix (Fin N) (Fin N) ℂ) s j₂ *
              star ((U : Matrix (Fin N) (Fin N) ℂ) r j₁) *
              star ((U : Matrix (Fin N) (Fin N) ℂ) s j₂)) ∂(unitaryHaar N) := hint_sum.symm
      _ = ∫ U : Matrix.unitaryGroup (Fin N) ℂ, (1 : ℂ) ∂(unitaryHaar N) :=
          integral_congr_ae (ae_of_all _ hsum_one)
      _ = 1 := hint1
  -- Relation 2: `N * γ + N * (N - 1) * η = 0` from `|∑ r, U_{r j₁} conj(U_{r j₂})|^2 = 0`.
  have hrel2 : (N : ℂ) * γ + (N : ℂ) * ((N : ℂ) - 1) * η = 0 := by
    have hsum_zero : ∀ U : Matrix.unitaryGroup (Fin N) ℂ,
        ∑ r : Fin N, ∑ s : Fin N,
          (U : Matrix (Fin N) (Fin N) ℂ) r j₁ * (U : Matrix (Fin N) (Fin N) ℂ) s j₂ *
            star ((U : Matrix (Fin N) (Fin N) ℂ) s j₁) *
            star ((U : Matrix (Fin N) (Fin N) ℂ) r j₂) = 0 := by
      intro U
      have h0 := sum_col_orthog U hj
      have h0' := sum_col_orthog U hj.symm
      have hprod : (∑ r : Fin N, (U : Matrix (Fin N) (Fin N) ℂ) r j₁ *
            star ((U : Matrix (Fin N) (Fin N) ℂ) r j₂)) *
          (∑ s : Fin N, (U : Matrix (Fin N) (Fin N) ℂ) s j₂ *
            star ((U : Matrix (Fin N) (Fin N) ℂ) s j₁)) = 0 := by rw [h0, h0', mul_zero]
      rw [Finset.sum_mul] at hprod
      simp_rw [Finset.mul_sum] at hprod
      rw [← hprod]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring
    have hint_sum : ∫ U : Matrix.unitaryGroup (Fin N) ℂ,
        (∑ r : Fin N, ∑ s : Fin N,
          (U : Matrix (Fin N) (Fin N) ℂ) r j₁ * (U : Matrix (Fin N) (Fin N) ℂ) s j₂ *
            star ((U : Matrix (Fin N) (Fin N) ℂ) s j₁) *
            star ((U : Matrix (Fin N) (Fin N) ℂ) r j₂)) ∂(unitaryHaar N) =
        ∑ r : Fin N, ∑ s : Fin N, quarticMoment r s s r j₁ j₂ := by
      rw [integral_finsetSum _ fun r _ =>
        integrable_finsetSum _ fun s _ =>
          continuous_integrable_unitaryHaar (continuous_quarticIntegrand r s s r j₁ j₂)]
      refine Finset.sum_congr rfl fun r _ =>
        integral_finsetSum _ fun s _ =>
          continuous_integrable_unitaryHaar (continuous_quarticIntegrand r s s r j₁ j₂)
    have heval : (∑ r : Fin N, ∑ s : Fin N, quarticMoment r s s r j₁ j₂) =
        (N : ℂ) * γ + (N : ℂ) * ((N : ℂ) - 1) * η := by
      have hinner (r : Fin N) : (∑ s : Fin N, quarticMoment r s s r j₁ j₂) =
          γ + ((N : ℂ) - 1) * η := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r), hγ_eq r]
        congr 1
        rw [Finset.sum_congr rfl fun s hs => hη_eq (Finset.mem_erase.mp hs).1.symm,
          Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
      simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    rw [← heval, ← hint_sum]
    simp_rw [hsum_zero, integral_zero]
  -- Relation 3: `γ = 1 / (N * (N + 1))` via right multiplication by `hadamardPair j₁ j₂ hj`.
  have hγ_val : γ = 1 / ((N : ℂ) * ((N : ℂ) + 1)) := by
    have hα₁ : quarticMoment p p p p j₁ j₁ = 2 / ((N : ℂ) * ((N : ℂ) + 1)) := by
      have h := quarticMoment_same_col hN p p p p j₁
      simp only [and_self, ↓reduceIte] at h
      rw [h]; ring
    have hα₂ : quarticMoment p p p p j₂ j₂ = 2 / ((N : ℂ) * ((N : ℂ) + 1)) := by
      have h := quarticMoment_same_col hN p p p p j₂
      simp only [and_self, ↓reduceIte] at h
      rw [h]; ring
    have hinv := integral_unitaryHaar_mul_right N (hadamardPair j₁ j₂ hj)
      (fun U => (U : Matrix (Fin N) (Fin N) ℂ) p j₁ * (U : Matrix (Fin N) (Fin N) ℂ) p j₁ *
        star ((U : Matrix (Fin N) (Fin N) ℂ) p j₁) * star ((U : Matrix (Fin N) (Fin N) ℂ) p j₁))
    have hexpand : ∀ U : Matrix.unitaryGroup (Fin N) ℂ,
        ((U * hadamardPair j₁ j₂ hj : Matrix.unitaryGroup (Fin N) ℂ) :
          Matrix (Fin N) (Fin N) ℂ) p j₁ *
        ((U * hadamardPair j₁ j₂ hj : Matrix.unitaryGroup (Fin N) ℂ) :
          Matrix (Fin N) (Fin N) ℂ) p j₁ *
        star (((U * hadamardPair j₁ j₂ hj : Matrix.unitaryGroup (Fin N) ℂ) :
          Matrix (Fin N) (Fin N) ℂ) p j₁) *
        star (((U * hadamardPair j₁ j₂ hj : Matrix.unitaryGroup (Fin N) ℂ) :
          Matrix (Fin N) (Fin N) ℂ) p j₁) =
        (1 / 4 : ℂ) * ∑ c₁ ∈ ({j₁, j₂} : Finset (Fin N)), ∑ c₂ ∈ ({j₁, j₂} : Finset (Fin N)),
          ∑ c₃ ∈ ({j₁, j₂} : Finset (Fin N)), ∑ c₄ ∈ ({j₁, j₂} : Finset (Fin N)),
            (U : Matrix (Fin N) (Fin N) ℂ) p c₁ * (U : Matrix (Fin N) (Fin N) ℂ) p c₂ *
              star ((U : Matrix (Fin N) (Fin N) ℂ) p c₃) *
              star ((U : Matrix (Fin N) (Fin N) ℂ) p c₄) := by
      intro U
      simp only [mul_hadamardPair_apply_left, star_mul', Complex.star_def, Complex.conj_ofReal,
        Finset.sum_pair hj, map_add]
      linear_combination (((U : Matrix _ _ ℂ) p j₁ + (U : Matrix _ _ ℂ) p j₂) *
        ((U : Matrix _ _ ℂ) p j₁ + (U : Matrix _ _ ℂ) p j₂) *
        ((starRingEnd ℂ) ((U : Matrix _ _ ℂ) p j₁) + (starRingEnd ℂ) ((U : Matrix _ _ ℂ) p j₂)) *
        ((starRingEnd ℂ) ((U : Matrix _ _ ℂ) p j₁) + (starRingEnd ℂ) ((U : Matrix _ _ ℂ) p j₂))) *
        inv_sqrt2_pow4
    simp_rw [hexpand] at hinv
    rw [integral_const_mul] at hinv
    have hcont (c₁ c₂ c₃ c₄ : Fin N) :
        Continuous (fun U : Matrix.unitaryGroup (Fin N) ℂ =>
          (U : Matrix (Fin N) (Fin N) ℂ) p c₁ * (U : Matrix (Fin N) (Fin N) ℂ) p c₂ *
            star ((U : Matrix (Fin N) (Fin N) ℂ) p c₃) *
            star ((U : Matrix (Fin N) (Fin N) ℂ) p c₄)) :=
      (((continuous_unitary_entry p c₁).mul (continuous_unitary_entry p c₂)).mul
        (continuous_unitary_entry p c₃).star).mul (continuous_unitary_entry p c₄).star
    have hint4 : ∫ U : Matrix.unitaryGroup (Fin N) ℂ,
        (∑ c₁ ∈ ({j₁, j₂} : Finset (Fin N)), ∑ c₂ ∈ ({j₁, j₂} : Finset (Fin N)),
          ∑ c₃ ∈ ({j₁, j₂} : Finset (Fin N)), ∑ c₄ ∈ ({j₁, j₂} : Finset (Fin N)),
            (U : Matrix (Fin N) (Fin N) ℂ) p c₁ * (U : Matrix (Fin N) (Fin N) ℂ) p c₂ *
              star ((U : Matrix (Fin N) (Fin N) ℂ) p c₃) *
              star ((U : Matrix (Fin N) (Fin N) ℂ) p c₄)) ∂(unitaryHaar N) =
        ∑ c₁ ∈ ({j₁, j₂} : Finset (Fin N)), ∑ c₂ ∈ ({j₁, j₂} : Finset (Fin N)),
          ∑ c₃ ∈ ({j₁, j₂} : Finset (Fin N)), ∑ c₄ ∈ ({j₁, j₂} : Finset (Fin N)),
            ∫ U : Matrix.unitaryGroup (Fin N) ℂ,
              (U : Matrix (Fin N) (Fin N) ℂ) p c₁ * (U : Matrix (Fin N) (Fin N) ℂ) p c₂ *
                star ((U : Matrix (Fin N) (Fin N) ℂ) p c₃) *
                star ((U : Matrix (Fin N) (Fin N) ℂ) p c₄) ∂(unitaryHaar N) := by
      rw [integral_finsetSum _ fun _ _ => integrable_finsetSum _ fun _ _ =>
        integrable_finsetSum _ fun _ _ => integrable_finsetSum _ fun _ _ =>
          continuous_integrable_unitaryHaar (hcont _ _ _ _)]
      refine Finset.sum_congr rfl fun _ _ => ?_
      rw [integral_finsetSum _ fun _ _ => integrable_finsetSum _ fun _ _ =>
        integrable_finsetSum _ fun _ _ =>
          continuous_integrable_unitaryHaar (hcont _ _ _ _)]
      refine Finset.sum_congr rfl fun _ _ => ?_
      rw [integral_finsetSum _ fun _ _ => integrable_finsetSum _ fun _ _ =>
        continuous_integrable_unitaryHaar (hcont _ _ _ _)]
      refine Finset.sum_congr rfl fun _ _ => ?_
      exact integral_finsetSum _ fun _ _ =>
        continuous_integrable_unitaryHaar (hcont _ _ _ _)
    rw [hint4] at hinv
    simp only [Finset.sum_pair hj] at hinv
    have hj' : j₂ ≠ j₁ := hj.symm
    have hγ1 : (∫ U : Matrix.unitaryGroup (Fin N) ℂ,
        (U : Matrix (Fin N) (Fin N) ℂ) p j₁ * (U : Matrix (Fin N) (Fin N) ℂ) p j₂ *
          star ((U : Matrix (Fin N) (Fin N) ℂ) p j₁) *
          star ((U : Matrix (Fin N) (Fin N) ℂ) p j₂) ∂(unitaryHaar N)) = γ := rfl
    have hγ2 : (∫ U : Matrix.unitaryGroup (Fin N) ℂ,
        (U : Matrix (Fin N) (Fin N) ℂ) p j₁ * (U : Matrix (Fin N) (Fin N) ℂ) p j₂ *
          star ((U : Matrix (Fin N) (Fin N) ℂ) p j₂) *
          star ((U : Matrix (Fin N) (Fin N) ℂ) p j₁) ∂(unitaryHaar N)) = γ :=
      (integral_congr_ae (ae_of_all _ fun _ => by ring)).trans hγ1
    have hγ3 : (∫ U : Matrix.unitaryGroup (Fin N) ℂ,
        (U : Matrix (Fin N) (Fin N) ℂ) p j₂ * (U : Matrix (Fin N) (Fin N) ℂ) p j₁ *
          star ((U : Matrix (Fin N) (Fin N) ℂ) p j₁) *
          star ((U : Matrix (Fin N) (Fin N) ℂ) p j₂) ∂(unitaryHaar N)) = γ :=
      (integral_congr_ae (ae_of_all _ fun _ => by ring)).trans hγ1
    have hγ4 : (∫ U : Matrix.unitaryGroup (Fin N) ℂ,
        (U : Matrix (Fin N) (Fin N) ℂ) p j₂ * (U : Matrix (Fin N) (Fin N) ℂ) p j₁ *
          star ((U : Matrix (Fin N) (Fin N) ℂ) p j₂) *
          star ((U : Matrix (Fin N) (Fin N) ℂ) p j₁) ∂(unitaryHaar N)) = γ :=
      (integral_congr_ae (ae_of_all _ fun _ => by ring)).trans hγ1
    have hz (c₁ c₂ c₃ c₄ : Fin N)
        (h : (if c₁ = j₁ then (1 : ℤ) else 0) + (if c₂ = j₁ then 1 else 0) -
             (if c₃ = j₁ then 1 else 0) - (if c₄ = j₁ then 1 else 0) ≠ 0) :
        (∫ U : Matrix.unitaryGroup (Fin N) ℂ,
          (U : Matrix (Fin N) (Fin N) ℂ) p c₁ * (U : Matrix (Fin N) (Fin N) ℂ) p c₂ *
            star ((U : Matrix (Fin N) (Fin N) ℂ) p c₃) *
            star ((U : Matrix (Fin N) (Fin N) ℂ) p c₄) ∂(unitaryHaar N)) = 0 :=
      integral_col_imbalance_zero j₁ h
    rw [hγ1, hγ2, hγ3, hγ4,
      hz j₁ j₁ j₁ j₂ (by simp [hj']),
      hz j₁ j₁ j₂ j₁ (by simp [hj']),
      hz j₁ j₁ j₂ j₂ (by simp [hj']),
      hz j₁ j₂ j₁ j₁ (by simp [hj']),
      hz j₁ j₂ j₂ j₂ (by simp [hj']),
      hz j₂ j₁ j₁ j₁ (by simp [hj']),
      hz j₂ j₁ j₂ j₂ (by simp [hj']),
      hz j₂ j₂ j₁ j₁ (by simp [hj']),
      hz j₂ j₂ j₁ j₂ (by simp [hj']),
      hz j₂ j₂ j₂ j₁ (by simp [hj'])] at hinv
    change (1 / 4 : ℂ) * (quarticMoment p p p p j₁ j₁ + 0 + (0 + 0) +
      (0 + γ + (γ + 0)) + (0 + γ + (γ + 0) + (0 + 0 + (0 + quarticMoment p p p p j₂ j₂)))) =
      quarticMoment p p p p j₁ j₁ at hinv
    rw [hα₁, hα₂] at hinv
    linear_combination hinv
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN1 : (N : ℂ) + 1 ≠ 0 := by
    have : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    exact_mod_cast this.ne'
  have hNm1 : (N : ℂ) - 1 ≠ 0 := by
    have : (0 : ℝ) < (N : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      linarith
    exact_mod_cast this.ne'
  have hδ_val : δ = (N : ℂ) / ((N : ℂ) * ((N : ℂ) + 1) * ((N : ℂ) - 1)) := by
    rw [hγ_val] at hrel1
    have h1 : (N : ℂ) * ((N : ℂ) + 1) * ((N : ℂ) - 1) * δ = (N : ℂ) := by
      field_simp [hN0, hN1] at hrel1
      linear_combination hrel1
    rw [eq_div_iff (mul_ne_zero (mul_ne_zero hN0 hN1) hNm1)]
    linear_combination h1
  have hη_val : η = -1 / ((N : ℂ) * ((N : ℂ) + 1) * ((N : ℂ) - 1)) := by
    rw [hγ_val] at hrel2
    have h2 : (N : ℂ) * ((N : ℂ) + 1) * ((N : ℂ) - 1) * η = -1 := by
      field_simp [hN0, hN1] at hrel2
      linear_combination hrel2
    rw [eq_div_iff (mul_ne_zero (mul_ne_zero hN0 hN1) hNm1)]
    linear_combination h2
  by_cases h1 : a = c ∧ b = d
  · rcases h1 with ⟨rfl, rfl⟩
    by_cases hab : a = b
    · subst hab
      simp only [hγ_eq a, hγ_val, and_self, ↓reduceIte, mul_one]
      field_simp [hN0, hN1, hNm1]
    · simp only [hδ_eq hab, hδ_val, and_self, ↓reduceIte, mul_one, hab, false_and, sub_zero]
  · by_cases h2 : a = d ∧ b = c
    · rcases h2 with ⟨rfl, rfl⟩
      have hab : a ≠ b := fun h => h1 ⟨h, h.symm⟩
      simp only [hη_eq hab, hη_val, hab, false_and, ↓reduceIte, mul_zero, zero_sub, and_self,
        neg_div]
    · simp [quarticMoment_eq_zero_of_row_mismatch h1 h2, h1, h2]

/-! ### Lemma `ineqqmau`: Haar Integral Bound for Random Rank-`k` Projections -/

/-- The canonical rank-`k` orthogonal projection `P_k = ∑_{j < k} |j⟩⟨j|` on `ℂ^N`
(`unique_qma.tex:1118`). -/
def rankProj (N k : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal fun j : Fin N => if (j : ℕ) < k then 1 else 0

/-- The trace `tr(U P_k U† X)` expanded over columns `j < k`. -/
private theorem trace_conj_rankProj {N k : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ)
    (X : Matrix (Fin N) (Fin N) ℂ) :
    ((U : Matrix (Fin N) (Fin N) ℂ) * rankProj N k *
      (U : Matrix (Fin N) (Fin N) ℂ)ᴴ * X).trace =
      ∑ j ∈ Finset.univ.filter (fun j : Fin N => (j : ℕ) < k), ∑ p : Fin N, ∑ q : Fin N,
        (U : Matrix (Fin N) (Fin N) ℂ) p j *
          star ((U : Matrix (Fin N) (Fin N) ℂ) q j) * X q p := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, rankProj, Matrix.diagonal_apply,
    Matrix.conjTranspose_apply]
  trans ∑ p : Fin N, ∑ q : Fin N, ∑ j : Fin N,
      (if (j : ℕ) < k then
        (U : Matrix (Fin N) (Fin N) ℂ) p j *
          star ((U : Matrix (Fin N) (Fin N) ℂ) q j) * X q p
      else 0)
  · refine Finset.sum_congr rfl fun p _ => ?_
    simp_rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ => ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single j]
    · by_cases h : (j : ℕ) < k <;> simp [h]
    · intro x _ hx; simp [hx]
    · intro h; exact (h (Finset.mem_univ j)).elim
  · simp_rw [← Finset.sum_filter]
    calc ∑ p : Fin N, ∑ q : Fin N,
            ∑ j ∈ Finset.univ.filter (fun j : Fin N => (j : ℕ) < k),
              (U : Matrix (Fin N) (Fin N) ℂ) p j *
                star ((U : Matrix (Fin N) (Fin N) ℂ) q j) * X q p
        = ∑ p : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N => (j : ℕ) < k), ∑ q : Fin N,
            (U : Matrix (Fin N) (Fin N) ℂ) p j *
              star ((U : Matrix (Fin N) (Fin N) ℂ) q j) * X q p :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ j ∈ Finset.univ.filter (fun j : Fin N => (j : ℕ) < k), ∑ p : Fin N, ∑ q : Fin N,
            (U : Matrix (Fin N) (Fin N) ℂ) p j *
              star ((U : Matrix (Fin N) (Fin N) ℂ) q j) * X q p :=
          Finset.sum_comm

/-- The Hilbert–Schmidt squared norm `tr(X† X)` is real and equals `∑ p, ∑ q, ‖X q p‖²`. -/
theorem trace_conjTranspose_mul_eq_sum_norm_sq {N : ℕ} (X : Matrix (Fin N) (Fin N) ℂ) :
    (Xᴴ * X).trace = (∑ p : Fin N, ∑ q : Fin N, ‖X q p‖ ^ 2 : ℝ) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.ofReal_sum, Complex.ofReal_pow]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

/-- **Exact unitary 2-design second moment** (`unique_qma.tex:1127-1138`): for `N ≥ 2`,
`k ≤ N`, and any traceless `X ∈ M_N(ℂ)`,
`∫_{U(N)} ‖tr(U P_k U† X)‖² dU = k (N - k) tr(X† X) / ((N + 1) N (N - 1))`. -/
theorem haar_integral_sq_trace_conj_proj {N k : ℕ} (hN : 2 ≤ N) (hk : k ≤ N)
    (X : Matrix (Fin N) (Fin N) ℂ) (hX : X.trace = 0) :
    ∫ U : Matrix.unitaryGroup (Fin N) ℂ,
      ‖((U : Matrix (Fin N) (Fin N) ℂ) * rankProj N k *
        (U : Matrix (Fin N) (Fin N) ℂ)ᴴ * X).trace‖ ^ 2 ∂(unitaryHaar N) =
      (k : ℝ) * ((N : ℝ) - k) * (Xᴴ * X).trace.re /
        (((N : ℝ) + 1) * (N : ℝ) * ((N : ℝ) - 1)) := by
  have htr_re : ((Xᴴ * X).trace.re : ℂ) = (Xᴴ * X).trace := by
    rw [trace_conjTranspose_mul_eq_sum_norm_sq, Complex.ofReal_re]
  suffices hC : (∫ U : Matrix.unitaryGroup (Fin N) ℂ,
      (((‖((U : Matrix (Fin N) (Fin N) ℂ) * rankProj N k *
        (U : Matrix (Fin N) (Fin N) ℂ)ᴴ * X).trace‖ ^ 2 : ℝ) : ℂ)) ∂(unitaryHaar N)) =
      ((k : ℂ) * ((N : ℂ) - k) * (Xᴴ * X).trace) /
        (((N : ℂ) + 1) * (N : ℂ) * ((N : ℂ) - 1)) by
    have hre := congrArg Complex.re hC
    have hofReal : ∫ U : Matrix.unitaryGroup (Fin N) ℂ,
        (((‖((U : Matrix (Fin N) (Fin N) ℂ) * rankProj N k *
          (U : Matrix (Fin N) (Fin N) ℂ)ᴴ * X).trace‖ ^ 2 : ℝ) : ℂ)) ∂(unitaryHaar N) =
        ((∫ U : Matrix.unitaryGroup (Fin N) ℂ,
          ‖((U : Matrix (Fin N) (Fin N) ℂ) * rankProj N k *
            (U : Matrix (Fin N) (Fin N) ℂ)ᴴ * X).trace‖ ^ 2 ∂(unitaryHaar N) : ℝ) : ℂ) :=
      integral_ofReal
    rw [hofReal, ← htr_re] at hre
    simpa only [Complex.ofReal_re, ← Complex.ofReal_one, ← Complex.ofReal_natCast,
      ← Complex.ofReal_sub, ← Complex.ofReal_add, ← Complex.ofReal_mul,
      ← Complex.ofReal_div] using hre
  let S : Finset (Fin N) := Finset.univ.filter fun j : Fin N => (j : ℕ) < k
  have hScard : S.card = k := by
    have hbij : S.card = (Finset.range k).card := by
      refine Finset.card_nbij' (fun j => (j : ℕ))
        (fun n => if h : n < N then ⟨n, h⟩ else ⟨0, by omega⟩)
        (fun j hj => Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
        (fun n hn => ?_)
        (fun j _ => by simp [j.isLt])
        (fun n hn => by
          have hn' : n < k := Finset.mem_range.mp hn
          simp [show n < N by omega])
      have hn' : n < k := Finset.mem_range.mp hn
      simp [S, show n < N by omega, hn']
    simpa using hbij
  have hnorm_sq (U : Matrix.unitaryGroup (Fin N) ℂ) :
      ((‖((U : Matrix (Fin N) (Fin N) ℂ) * rankProj N k *
          (U : Matrix (Fin N) (Fin N) ℂ)ᴴ * X).trace‖ ^ 2 : ℝ) : ℂ) =
      ∑ j₁ ∈ S, ∑ j₂ ∈ S, ∑ p₁ : Fin N, ∑ q₁ : Fin N, ∑ p₂ : Fin N, ∑ q₂ : Fin N,
        (star (X q₁ p₁) * X q₂ p₂) *
          ((U : Matrix (Fin N) (Fin N) ℂ) q₁ j₁ * (U : Matrix (Fin N) (Fin N) ℂ) p₂ j₂ *
            star ((U : Matrix (Fin N) (Fin N) ℂ) p₁ j₁) *
            star ((U : Matrix (Fin N) (Fin N) ℂ) q₂ j₂)) := by
    rw [Complex.ofReal_pow, ← Complex.conj_mul', trace_conj_rankProj]
    simp only [Complex.star_def, map_sum, map_mul, RingHomCompTriple.comp_apply,
      RingHom.id_apply]
    change (∑ j₁ ∈ S, ∑ p₁ : Fin N, ∑ q₁ : Fin N,
        (starRingEnd ℂ) ((U : Matrix _ _ ℂ) p₁ j₁) * (U : Matrix _ _ ℂ) q₁ j₁ *
          (starRingEnd ℂ) (X q₁ p₁)) *
      (∑ j₂ ∈ S, ∑ p₂ : Fin N, ∑ q₂ : Fin N,
        (U : Matrix _ _ ℂ) p₂ j₂ * (starRingEnd ℂ) ((U : Matrix _ _ ℂ) q₂ j₂) * X q₂ p₂) = _
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j₁ _ => ?_
    conv_lhs => arg 2; ext p₁; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j₂ _ => Finset.sum_congr rfl fun p₁ _ =>
      Finset.sum_congr rfl fun q₁ _ => Finset.sum_congr rfl fun p₂ _ =>
        Finset.sum_congr rfl fun q₂ _ => by ring
  simp_rw [hnorm_sq]
  have hint_pull : ∫ U : Matrix.unitaryGroup (Fin N) ℂ,
      (∑ j₁ ∈ S, ∑ j₂ ∈ S, ∑ p₁ : Fin N, ∑ q₁ : Fin N, ∑ p₂ : Fin N, ∑ q₂ : Fin N,
        (star (X q₁ p₁) * X q₂ p₂) *
          ((U : Matrix (Fin N) (Fin N) ℂ) q₁ j₁ * (U : Matrix (Fin N) (Fin N) ℂ) p₂ j₂ *
            star ((U : Matrix (Fin N) (Fin N) ℂ) p₁ j₁) *
            star ((U : Matrix (Fin N) (Fin N) ℂ) q₂ j₂))) ∂(unitaryHaar N) =
      ∑ j₁ ∈ S, ∑ j₂ ∈ S, ∑ p₁ : Fin N, ∑ q₁ : Fin N, ∑ p₂ : Fin N, ∑ q₂ : Fin N,
        (star (X q₁ p₁) * X q₂ p₂) * quarticMoment q₁ p₂ p₁ q₂ j₁ j₂ := by
    have hi (j₁ j₂ p₁ q₁ p₂ q₂ : Fin N) : Integrable (fun U : Matrix.unitaryGroup (Fin N) ℂ =>
        (star (X q₁ p₁) * X q₂ p₂) *
          ((U : Matrix (Fin N) (Fin N) ℂ) q₁ j₁ * (U : Matrix (Fin N) (Fin N) ℂ) p₂ j₂ *
            star ((U : Matrix (Fin N) (Fin N) ℂ) p₁ j₁) *
            star ((U : Matrix (Fin N) (Fin N) ℂ) q₂ j₂))) (unitaryHaar N) :=
      (continuous_integrable_unitaryHaar
        (continuous_quarticIntegrand q₁ p₂ p₁ q₂ j₁ j₂)).const_mul _
    rw [integral_finsetSum _ fun _ _ => integrable_finsetSum _ fun _ _ =>
      integrable_finsetSum _ fun _ _ => integrable_finsetSum _ fun _ _ =>
        integrable_finsetSum _ fun _ _ => integrable_finsetSum _ fun _ _ => hi _ _ _ _ _ _]
    refine Finset.sum_congr rfl fun j₁ _ => ?_
    rw [integral_finsetSum _ fun _ _ => integrable_finsetSum _ fun _ _ =>
      integrable_finsetSum _ fun _ _ => integrable_finsetSum _ fun _ _ =>
        integrable_finsetSum _ fun _ _ => hi _ _ _ _ _ _]
    refine Finset.sum_congr rfl fun j₂ _ => ?_
    rw [integral_finsetSum _ fun _ _ => integrable_finsetSum _ fun _ _ =>
      integrable_finsetSum _ fun _ _ => integrable_finsetSum _ fun _ _ => hi _ _ _ _ _ _]
    refine Finset.sum_congr rfl fun p₁ _ => ?_
    rw [integral_finsetSum _ fun _ _ => integrable_finsetSum _ fun _ _ =>
      integrable_finsetSum _ fun _ _ => hi _ _ _ _ _ _]
    refine Finset.sum_congr rfl fun q₁ _ => ?_
    rw [integral_finsetSum _ fun _ _ => integrable_finsetSum _ fun _ _ => hi _ _ _ _ _ _]
    refine Finset.sum_congr rfl fun p₂ _ => ?_
    rw [integral_finsetSum _ fun _ _ => hi _ _ _ _ _ _]
    refine Finset.sum_congr rfl fun q₂ _ => ?_
    exact integral_const_mul _ _
  rw [hint_pull]
  have htr0 : (∑ p : Fin N, X p p) = 0 := hX
  have htr0_star : (∑ p : Fin N, star (X p p)) = 0 := by
    simpa [map_sum] using congrArg star htr0
  have hsum_diag : (∑ p₁ : Fin N, ∑ q₁ : Fin N, ∑ p₂ : Fin N, ∑ q₂ : Fin N,
      (star (X q₁ p₁) * X q₂ p₂) * (if q₁ = p₁ ∧ p₂ = q₂ then (1 : ℂ) else 0)) = 0 := by
    have hstep (p₁ q₁ p₂ : Fin N) :
        (∑ q₂ : Fin N, (star (X q₁ p₁) * X q₂ p₂) * (if q₁ = p₁ ∧ p₂ = q₂ then (1 : ℂ) else 0)) =
        if q₁ = p₁ then star (X q₁ p₁) * X p₂ p₂ else 0 := by
      by_cases h : q₁ = p₁
      · simp [h]
      · simp [h]
    simp_rw [hstep]
    have hstep2 (p₁ q₁ : Fin N) :
        (∑ p₂ : Fin N, if q₁ = p₁ then star (X q₁ p₁) * X p₂ p₂ else 0) = 0 := by
      split_ifs with h
      · rw [← Finset.mul_sum, htr0, mul_zero]
      · simp
    simp_rw [hstep2, Finset.sum_const_zero]
  have hsum_swap : (∑ p₁ : Fin N, ∑ q₁ : Fin N, ∑ p₂ : Fin N, ∑ q₂ : Fin N,
      (star (X q₁ p₁) * X q₂ p₂) * (if q₁ = q₂ ∧ p₂ = p₁ then (1 : ℂ) else 0)) =
      (Xᴴ * X).trace := by
    have hstep (p₁ q₁ p₂ : Fin N) :
        (∑ q₂ : Fin N, (star (X q₁ p₁) * X q₂ p₂) * (if q₁ = q₂ ∧ p₂ = p₁ then (1 : ℂ) else 0)) =
        if p₂ = p₁ then star (X q₁ p₁) * X q₁ p₂ else 0 := by
      by_cases h : p₂ = p₁
      · simp [h]
      · simp [h]
    simp_rw [hstep]
    have hstep2 (p₁ q₁ : Fin N) :
        (∑ p₂ : Fin N, if p₂ = p₁ then star (X q₁ p₁) * X q₁ p₂ else 0) =
        star (X q₁ p₁) * X q₁ p₁ := by simp
    simp_rw [hstep2]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  have hinner_eq (j₁ j₂ : Fin N) :
      (∑ p₁ : Fin N, ∑ q₁ : Fin N, ∑ p₂ : Fin N, ∑ q₂ : Fin N,
        (star (X q₁ p₁) * X q₂ p₂) * quarticMoment q₁ p₂ p₁ q₂ j₁ j₂) =
      if j₁ = j₂ then (Xᴴ * X).trace / ((N : ℂ) * ((N : ℂ) + 1))
      else -(Xᴴ * X).trace / ((N : ℂ) * ((N : ℂ) + 1) * ((N : ℂ) - 1)) := by
    split_ifs with hj
    · subst hj
      simp_rw [quarticMoment_same_col hN, mul_div_assoc', ← Finset.sum_div, mul_add,
        Finset.sum_add_distrib]
      rw [hsum_diag, hsum_swap, zero_add]
    · simp_rw [quarticMoment_diff_col hN _ _ _ _ hj, mul_div_assoc', ← Finset.sum_div]
      have hsub : (∑ p₁ : Fin N, ∑ q₁ : Fin N, ∑ p₂ : Fin N, ∑ q₂ : Fin N,
          star (X q₁ p₁) * X q₂ p₂ *
            ((N : ℂ) * (if q₁ = p₁ ∧ p₂ = q₂ then (1 : ℂ) else 0) -
              (if q₁ = q₂ ∧ p₂ = p₁ then 1 else 0))) =
          (N : ℂ) * (∑ p₁ : Fin N, ∑ q₁ : Fin N, ∑ p₂ : Fin N, ∑ q₂ : Fin N,
            (star (X q₁ p₁) * X q₂ p₂) * (if q₁ = p₁ ∧ p₂ = q₂ then (1 : ℂ) else 0)) -
          (∑ p₁ : Fin N, ∑ q₁ : Fin N, ∑ p₂ : Fin N, ∑ q₂ : Fin N,
            (star (X q₁ p₁) * X q₂ p₂) * (if q₁ = q₂ ∧ p₂ = p₁ then (1 : ℂ) else 0)) := by
        simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      rw [hsub, hsum_diag, hsum_swap, mul_zero, zero_sub]
  simp_rw [hinner_eq]
  have houter (j₁ : Fin N) (hj₁ : j₁ ∈ S) :
      (∑ j₂ ∈ S, if j₁ = j₂ then (Xᴴ * X).trace / ((N : ℂ) * ((N : ℂ) + 1))
        else -(Xᴴ * X).trace / ((N : ℂ) * ((N : ℂ) + 1) * ((N : ℂ) - 1))) =
      (Xᴴ * X).trace / ((N : ℂ) * ((N : ℂ) + 1)) +
        ((k : ℂ) - 1) * (-(Xᴴ * X).trace / ((N : ℂ) * ((N : ℂ) + 1) * ((N : ℂ) - 1))) := by
    rw [← Finset.add_sum_erase _ _ hj₁, ite_eq_left rfl]
    congr 1
    rw [Finset.sum_congr rfl fun j₂ hj₂ => ite_eq_right (Finset.mem_erase.mp hj₂).1.symm,
      Finset.sum_const, Finset.card_erase_of_mem hj₁, hScard, nsmul_eq_mul]
    have hk1 : 1 ≤ k := by
      have := Finset.card_pos.mpr ⟨j₁, hj₁⟩
      omega
    rw [Nat.cast_sub hk1, Nat.cast_one]
  rw [Finset.sum_congr rfl houter, Finset.sum_const, hScard, nsmul_eq_mul]
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN1 : (N : ℂ) + 1 ≠ 0 := by
    have : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    exact_mod_cast this.ne'
  have hNm1 : (N : ℂ) - 1 ≠ 0 := by
    have : (0 : ℝ) < (N : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      linarith
    exact_mod_cast this.ne'
  field_simp [hN0, hN1, hNm1]
  ring

/-- **Lemma `ineqqmau`** (`unique_qma.tex:1113-1119`): for any traceless `X ∈ M_N(ℂ)` (`N ≥ 2`) and
rank `k ≤ N`,
`∫_{U(N)} ‖tr(U P_k U† X)‖ dU ≤ √(k (N - k) tr(X† X) / ((N + 1) N (N - 1)))`. -/
theorem haar_integral_norm_trace_conj_proj_le {N k : ℕ} (hN : 2 ≤ N) (hk : k ≤ N)
    (X : Matrix (Fin N) (Fin N) ℂ) (hX : X.trace = 0) :
    ∫ U : Matrix.unitaryGroup (Fin N) ℂ,
      ‖((U : Matrix (Fin N) (Fin N) ℂ) * rankProj N k *
        (U : Matrix (Fin N) (Fin N) ℂ)ᴴ * X).trace‖ ∂(unitaryHaar N) ≤
      Real.sqrt ((k : ℝ) * ((N : ℝ) - k) * (Xᴴ * X).trace.re /
        (((N : ℝ) + 1) * (N : ℝ) * ((N : ℝ) - 1))) := by
  have : IsProbabilityMeasure (unitaryHaar N) := isProbabilityMeasure_unitaryHaar N
  let f : Matrix.unitaryGroup (Fin N) ℂ → ℝ := fun U =>
    ‖((U : Matrix (Fin N) (Fin N) ℂ) * rankProj N k *
      (U : Matrix (Fin N) (Fin N) ℂ)ᴴ * X).trace‖
  have hf_cont : Continuous f := by
    have hmat : Continuous (fun U : Matrix.unitaryGroup (Fin N) ℂ =>
        (U : Matrix (Fin N) (Fin N) ℂ) * rankProj N k *
          (U : Matrix (Fin N) (Fin N) ℂ)ᴴ * X) := by
      have hU : Continuous (fun U : Matrix.unitaryGroup (Fin N) ℂ =>
          (U : Matrix (Fin N) (Fin N) ℂ)) := continuous_subtype_val
      exact ((hU.matrix_mul continuous_const).matrix_mul hU.star).matrix_mul continuous_const
    exact continuous_norm.comp (by
      change Continuous (fun U => ∑ i : Fin N, _)
      fun_prop)
  have hf_nn : 0 ≤ ∫ U, f U ∂(unitaryHaar N) :=
    integral_nonneg fun _ => norm_nonneg _
  have hsq_le : (∫ U, f U ∂(unitaryHaar N)) ^ 2 ≤ ∫ U, f U ^ 2 ∂(unitaryHaar N) := by
    have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg (p := 2) (q := 2)
      (by constructor <;> norm_num : Real.HolderConjugate 2 2)
      (ae_of_all _ fun U => norm_nonneg _)
      (ae_of_all _ fun _ => zero_le_one)
      ((hf_cont.memLp_top_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
        (unitaryHaar N)).mono_exponent le_top)
      (memLp_const (1 : ℝ))
    have hcs' : ∫ U, f U ∂(unitaryHaar N) ≤
        (∫ U, f U ^ 2 ∂(unitaryHaar N)) ^ ((1 : ℝ) / 2) := by
      have h2 := hcs
      simp only [mul_one, Real.rpow_two, one_pow, integral_const, probReal_univ, smul_eq_mul,
        Real.one_rpow] at h2
      exact h2
    have hsq_nn : 0 ≤ ∫ U, f U ^ 2 ∂(unitaryHaar N) := integral_nonneg fun _ => sq_nonneg _
    calc (∫ U, f U ∂(unitaryHaar N)) ^ 2
        ≤ ((∫ U, f U ^ 2 ∂(unitaryHaar N)) ^ ((1 : ℝ) / 2)) ^ 2 :=
          pow_le_pow_left₀ hf_nn hcs' 2
      _ = ∫ U, f U ^ 2 ∂(unitaryHaar N) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hsq_nn]
          norm_num
  rw [← Real.sqrt_sq hf_nn]
  exact Real.sqrt_le_sqrt (hsq_le.trans_eq (haar_integral_sq_trace_conj_proj hN hk X hX))

end SecondMoment

/-! ### Proposition `failQMA`: Random Projections Fail on 2-Dimensional Accepting Subspaces -/

section FailQMA

/-- The `2 × 2` projected matrix `V_{U, d}` of a random rank-`d` projection `U P_d U†` restricted to
the 2-dimensional subspace `V = span {v₀, v₁}` (`unique_qma.tex:1083-1089`). -/
noncomputable def restrictedProjMatrix {N : ℕ} (v₀ v₁ : EuclideanSpace ℂ (Fin N)) (d : ℕ)
    (U : Matrix.unitaryGroup (Fin N) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  let Q : Matrix (Fin N) (Fin N) ℂ :=
    (U : Matrix (Fin N) (Fin N) ℂ) * rankProj N d * (U : Matrix (Fin N) (Fin N) ℂ)ᴴ
  Matrix.of fun i j =>
    let vi := if i = 0 then v₀ else v₁
    let vj := if j = 0 then v₀ else v₁
    star vi.ofLp ⬝ᵥ (Q *ᵥ vj.ofLp)

/-- The gap `m_V(U, d) = λ_max(V_{U, d}) - λ_min(V_{U, d})` between the maximum and minimum
acceptance probabilities on the 2-dimensional subspace `V = span {v₀, v₁}`
(`unique_qma.tex:1075, 1081`): for a `2 × 2` Hermitian matrix `[[a, c], [c*, b]]`,
`λ_max - λ_min = √((a - b)² + 4 ‖c‖²)`. -/
noncomputable def randomProjGap {N : ℕ} (v₀ v₁ : EuclideanSpace ℂ (Fin N)) (d : ℕ)
    (U : Matrix.unitaryGroup (Fin N) ℂ) : ℝ :=
  let M := restrictedProjMatrix v₀ v₁ d U
  Real.sqrt (((M 0 0).re - (M 1 1).re) ^ 2 + 4 * ‖M 0 1‖ ^ 2)

/-- For a `2 × 2` Hermitian matrix `M`, the eigenvalue gap `√((M₀₀ - M₁₁)² + 4 ‖M₀₁‖²)` equals the
maximum over unit vectors `u ∈ ℂ²` of `⟨u, M u⟩ - ⟨u⊥, M u⊥⟩` and satisfies the Gershgorin bound
`≤ ‖M₀₀ - M₁₁‖ + 2 ‖M₀₁‖` (`unique_qma.tex:1090-1093`). -/
theorem twoByTwo_hermitian_eigGap_le (M : Matrix (Fin 2) (Fin 2) ℂ) :
    Real.sqrt (((M 0 0).re - (M 1 1).re) ^ 2 + 4 * ‖M 0 1‖ ^ 2) ≤
      ‖M 0 0 - M 1 1‖ + 2 * ‖M 0 1‖ := by
  have hre : |(M 0 0).re - (M 1 1).re| ≤ ‖M 0 0 - M 1 1‖ := by
    rw [← Complex.sub_re]
    exact Complex.abs_re_le_norm (M 0 0 - M 1 1)
  have hsq : ((M 0 0).re - (M 1 1).re) ^ 2 + 4 * ‖M 0 1‖ ^ 2 ≤
      (‖M 0 0 - M 1 1‖ + 2 * ‖M 0 1‖) ^ 2 := by
    have h1 : ((M 0 0).re - (M 1 1).re) ^ 2 ≤ ‖M 0 0 - M 1 1‖ ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hre 2
    nlinarith [norm_nonneg (M 0 0 - M 1 1), norm_nonneg (M 0 1)]
  calc Real.sqrt (((M 0 0).re - (M 1 1).re) ^ 2 + 4 * ‖M 0 1‖ ^ 2)
      ≤ Real.sqrt ((‖M 0 0 - M 1 1‖ + 2 * ‖M 0 1‖) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = ‖M 0 0 - M 1 1‖ + 2 * ‖M 0 1‖ := Real.sqrt_sq (by positivity)

/-- `randomProjGap` is bounded pointwise by the trace norms of the two traceless operators
`X_diag = |v₀⟩⟨v₀| - |v₁⟩⟨v₁|` and `X_off = |v₁⟩⟨v₀|`. -/
private theorem randomProjGap_le_trace_sum {N : ℕ} (v₀ v₁ : EuclideanSpace ℂ (Fin N)) (d : ℕ)
    (U : Matrix.unitaryGroup (Fin N) ℂ) :
    randomProjGap v₀ v₁ d U ≤
      ‖((U : Matrix (Fin N) (Fin N) ℂ) * rankProj N d * (U : Matrix (Fin N) (Fin N) ℂ)ᴴ *
        (Matrix.vecMulVec v₀.ofLp (star v₀.ofLp) -
          Matrix.vecMulVec v₁.ofLp (star v₁.ofLp))).trace‖ +
      2 * ‖((U : Matrix (Fin N) (Fin N) ℂ) * rankProj N d * (U : Matrix (Fin N) (Fin N) ℂ)ᴴ *
        Matrix.vecMulVec v₁.ofLp (star v₀.ofLp)).trace‖ := by
  have htr_outer (Q : Matrix (Fin N) (Fin N) ℂ) (u w : EuclideanSpace ℂ (Fin N)) :
      (Q * Matrix.vecMulVec w.ofLp (star u.ofLp)).trace = star u.ofLp ⬝ᵥ (Q *ᵥ w.ofLp) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
      dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  let Q : Matrix (Fin N) (Fin N) ℂ :=
    (U : Matrix (Fin N) (Fin N) ℂ) * rankProj N d * (U : Matrix (Fin N) (Fin N) ℂ)ᴴ
  have h1 : (Q * (Matrix.vecMulVec v₀.ofLp (star v₀.ofLp) -
      Matrix.vecMulVec v₁.ofLp (star v₁.ofLp))).trace =
      restrictedProjMatrix v₀ v₁ d U 0 0 - restrictedProjMatrix v₀ v₁ d U 1 1 := by
    rw [Matrix.mul_sub, Matrix.trace_sub, htr_outer, htr_outer]
    rfl
  have h2 : (Q * Matrix.vecMulVec v₁.ofLp (star v₀.ofLp)).trace =
      restrictedProjMatrix v₀ v₁ d U 0 1 := by
    rw [htr_outer]
    rfl
  rw [h1, h2]
  exact twoByTwo_hermitian_eigGap_le (restrictedProjMatrix v₀ v₁ d U)

/-- For any two orthonormal vectors `v₀, v₁ ∈ ℂ^N`, `|v₀⟩⟨v₀| - |v₁⟩⟨v₁|` is traceless with
`tr(X† X) = 2`, and `|v₁⟩⟨v₀|` is traceless with `tr(X† X) = 1`. -/
private theorem traceless_and_hs_norm {N : ℕ} {v₀ v₁ : EuclideanSpace ℂ (Fin N)}
    (h0 : ‖v₀‖ = 1) (h1 : ‖v₁‖ = 1) (horth : inner ℂ v₀ v₁ = 0) :
    let Xd := Matrix.vecMulVec v₀.ofLp (star v₀.ofLp) - Matrix.vecMulVec v₁.ofLp (star v₁.ofLp)
    let Xo := Matrix.vecMulVec v₁.ofLp (star v₀.ofLp)
    Xd.trace = 0 ∧ (Xdᴴ * Xd).trace.re = 2 ∧ Xo.trace = 0 ∧ (Xoᴴ * Xo).trace.re = 1 := by
  have hv0 : (∑ i : Fin N, v₀.ofLp i * star (v₀.ofLp i)) = 1 := by
    have hsq : ∑ i : Fin N, ‖v₀.ofLp i‖ ^ 2 = 1 := by rw [← EuclideanSpace.norm_sq_eq, h0, one_pow]
    have := congrArg (fun r : ℝ => (r : ℂ)) hsq
    simp only [Complex.ofReal_sum, Complex.ofReal_pow, Complex.ofReal_one] at this
    rw [← this]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have hv1 : (∑ i : Fin N, v₁.ofLp i * star (v₁.ofLp i)) = 1 := by
    have hsq : ∑ i : Fin N, ‖v₁.ofLp i‖ ^ 2 = 1 := by rw [← EuclideanSpace.norm_sq_eq, h1, one_pow]
    have := congrArg (fun r : ℝ => (r : ℂ)) hsq
    simp only [Complex.ofReal_sum, Complex.ofReal_pow, Complex.ofReal_one] at this
    rw [← this]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have hinner : (∑ i : Fin N, v₁.ofLp i * star (v₀.ofLp i)) = 0 := by
    simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm] using horth
  have hinner' : (∑ i : Fin N, v₀.ofLp i * star (v₁.ofLp i)) = 0 := by
    have := congrArg star hinner
    simpa [map_sum, mul_comm] using this
  have htr_outer (a b : EuclideanSpace ℂ (Fin N)) :
      (Matrix.vecMulVec a.ofLp (star b.ofLp)).trace = ∑ i : Fin N, a.ofLp i * star (b.ofLp i) :=
    rfl
  have hmul_outer (a b c d : EuclideanSpace ℂ (Fin N)) :
      (Matrix.vecMulVec a.ofLp (star b.ofLp))ᴴ * Matrix.vecMulVec c.ofLp (star d.ofLp) =
      (∑ i : Fin N, star (a.ofLp i) * c.ofLp i) • Matrix.vecMulVec b.ofLp (star d.ofLp) := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply,
      Matrix.smul_apply, smul_eq_mul, Pi.star_apply, star_mul', star_star, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => by ring
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Matrix.trace_sub, htr_outer, htr_outer, hv0, hv1, sub_self]
  · rw [Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
      hmul_outer, hmul_outer, hmul_outer, hmul_outer]
    have h00 : (∑ i : Fin N, star (v₀.ofLp i) * v₀.ofLp i) = 1 := by
      simpa [mul_comm] using hv0
    have h11 : (∑ i : Fin N, star (v₁.ofLp i) * v₁.ofLp i) = 1 := by
      simpa [mul_comm] using hv1
    have h01 : (∑ i : Fin N, star (v₀.ofLp i) * v₁.ofLp i) = 0 := by
      simpa [mul_comm] using hinner
    have h10 : (∑ i : Fin N, star (v₁.ofLp i) * v₀.ofLp i) = 0 := by
      simpa [mul_comm] using hinner'
    rw [h00, h11, h01, h10, one_smul, one_smul, zero_smul, zero_smul, sub_zero, zero_sub,
      sub_neg_eq_add, Matrix.trace_add, htr_outer, htr_outer, hv0, hv1]
    norm_num
  · rw [htr_outer, hinner]
  · rw [hmul_outer]
    have h11 : (∑ i : Fin N, star (v₁.ofLp i) * v₁.ofLp i) = 1 := by
      simpa [mul_comm] using hv1
    rw [h11, one_smul, htr_outer, hv0]
    norm_num

/-- `randomProjGap` is continuous on `U(N)`. -/
private theorem continuous_randomProjGap {N : ℕ} (v₀ v₁ : EuclideanSpace ℂ (Fin N)) (d : ℕ) :
    Continuous (randomProjGap v₀ v₁ d) := by
  have hM (i j : Fin 2) :
      Continuous (fun U : Matrix.unitaryGroup (Fin N) ℂ =>
        restrictedProjMatrix v₀ v₁ d U i j) := by
    have hQ : Continuous (fun U : Matrix.unitaryGroup (Fin N) ℂ =>
        (U : Matrix (Fin N) (Fin N) ℂ) * rankProj N d * (U : Matrix (Fin N) (Fin N) ℂ)ᴴ) :=
      (continuous_subtype_val.matrix_mul continuous_const).matrix_mul continuous_subtype_val.star
    change Continuous (fun U => ∑ p : Fin N, _ * ∑ q : Fin N, _)
    fun_prop
  unfold randomProjGap
  exact Real.continuous_sqrt.comp
    ((((Complex.continuous_re.comp (hM 0 0)).sub
      (Complex.continuous_re.comp (hM 1 1))).pow 2).add
      (continuous_const.mul ((continuous_norm.comp (hM 0 1)).pow 2)))

/-- **Expected gap bound** (`unique_qma.tex:1098-1101`): for `l ≥ 1`, any orthonormal basis
{v₀, v₁}` of a 2-dimensional subspace `V ⊆ ℂ^{2^l}`, and any projection rank `d ≤ 2^l`,
`∫_{U(2^l)} m_V(U, d) dU < 2 ^ (-(l : ℝ) / 2 + 2)`. -/
theorem haar_integral_randomProjGap_lt {l d : ℕ} (hl : 1 ≤ l) (hd : d ≤ 2 ^ l)
    {v₀ v₁ : EuclideanSpace ℂ (Fin (2 ^ l))} (h0 : ‖v₀‖ = 1) (h1 : ‖v₁‖ = 1)
    (horth : inner ℂ v₀ v₁ = 0) :
    ∫ U : Matrix.unitaryGroup (Fin (2 ^ l)) ℂ, randomProjGap v₀ v₁ d U ∂(unitaryHaar (2 ^ l)) <
      (2 : ℝ) ^ (-(l : ℝ) / 2 + 2) := by
  let N := 2 ^ l
  have hN : 2 ≤ N := by
    have : 2 ^ 1 ≤ 2 ^ l := Nat.pow_le_pow_right (by norm_num) hl
    simpa [N] using this
  let Xd := Matrix.vecMulVec v₀.ofLp (star v₀.ofLp) - Matrix.vecMulVec v₁.ofLp (star v₁.ofLp)
  let Xo := Matrix.vecMulVec v₁.ofLp (star v₀.ofLp)
  obtain ⟨hXd_tr, hXd_hs, hXo_tr, hXo_hs⟩ := traceless_and_hs_norm h0 h1 horth
  have hcont_tr (X : Matrix (Fin N) (Fin N) ℂ) :
      Continuous (fun U : Matrix.unitaryGroup (Fin N) ℂ =>
        ‖((U : Matrix (Fin N) (Fin N) ℂ) * rankProj N d *
          (U : Matrix (Fin N) (Fin N) ℂ)ᴴ * X).trace‖) := by
    have hmat : Continuous (fun U : Matrix.unitaryGroup (Fin N) ℂ =>
        (U : Matrix (Fin N) (Fin N) ℂ) * rankProj N d *
          (U : Matrix (Fin N) (Fin N) ℂ)ᴴ * X) :=
      ((continuous_subtype_val.matrix_mul continuous_const).matrix_mul
        continuous_subtype_val.star).matrix_mul continuous_const
    exact continuous_norm.comp (by
      change Continuous (fun U => ∑ i : Fin N, _)
      fun_prop)
  have hcont_gap : Continuous (randomProjGap v₀ v₁ d) := continuous_randomProjGap v₀ v₁ d
  have hle_int : ∫ U, randomProjGap v₀ v₁ d U ∂(unitaryHaar N) ≤
      (∫ U, ‖((U : Matrix (Fin N) (Fin N) ℂ) * rankProj N d *
          (U : Matrix (Fin N) (Fin N) ℂ)ᴴ * Xd).trace‖ ∂(unitaryHaar N)) +
      2 * (∫ U, ‖((U : Matrix (Fin N) (Fin N) ℂ) * rankProj N d *
          (U : Matrix (Fin N) (Fin N) ℂ)ᴴ * Xo).trace‖ ∂(unitaryHaar N)) := by
    rw [← integral_const_mul, ← integral_add
      (continuous_integrable_unitaryHaar (hcont_tr Xd))
      ((continuous_integrable_unitaryHaar (hcont_tr Xo)).const_mul 2)]
    exact integral_mono (continuous_integrable_unitaryHaar hcont_gap)
      ((continuous_integrable_unitaryHaar (hcont_tr Xd)).add
        ((continuous_integrable_unitaryHaar (hcont_tr Xo)).const_mul 2))
      (fun U => randomProjGap_le_trace_sum v₀ v₁ d U)
  have h1_bound := haar_integral_norm_trace_conj_proj_le hN hd Xd hXd_tr
  have h2_bound := haar_integral_norm_trace_conj_proj_le hN hd Xo hXo_tr
  rw [hXd_hs] at h1_bound
  rw [hXo_hs] at h2_bound
  -- Numeric bound: `(√2 + 2) * √(d (N - d) / ((N + 1) N (N - 1))) < 4 / √N = 2^(-l/2 + 2)`.
  have hN_real : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hdenom_pos : (0 : ℝ) < ((N : ℝ) + 1) * (N : ℝ) * ((N : ℝ) - 1) :=
    mul_pos (mul_pos (by linarith) hN_pos) (by linarith)
  have hd_prod : (d : ℝ) * ((N : ℝ) - d) ≤ (N : ℝ) ^ 2 / 4 := by
    nlinarith [sq_nonneg ((d : ℝ) - (N : ℝ) / 2)]
  have hfrac : (d : ℝ) * ((N : ℝ) - d) / (((N : ℝ) + 1) * (N : ℝ) * ((N : ℝ) - 1)) ≤
      1 / (3 * (N : ℝ)) := by
    rw [div_le_div_iff₀ hdenom_pos (by positivity)]
    have hN2 : (4 : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
    nlinarith
  have hsq1 : Real.sqrt ((d : ℝ) * ((N : ℝ) - d) * 2 / (((N : ℝ) + 1) * (N : ℝ) * ((N : ℝ) - 1))) ≤
      Real.sqrt (2 / (3 * (N : ℝ))) := by
    apply Real.sqrt_le_sqrt
    have hrew : (d : ℝ) * ((N : ℝ) - d) * 2 / (((N : ℝ) + 1) * (N : ℝ) * ((N : ℝ) - 1)) =
        2 * ((d : ℝ) * ((N : ℝ) - d) / (((N : ℝ) + 1) * (N : ℝ) * ((N : ℝ) - 1))) := by ring
    have hrew2 : 2 * (1 / (3 * (N : ℝ))) = 2 / (3 * (N : ℝ)) := by ring
    rw [hrew, ← hrew2]
    linarith
  have hsq2 : Real.sqrt ((d : ℝ) * ((N : ℝ) - d) * 1 / (((N : ℝ) + 1) * (N : ℝ) * ((N : ℝ) - 1))) ≤
      Real.sqrt (1 / (3 * (N : ℝ))) := by
    apply Real.sqrt_le_sqrt
    simpa only [mul_one] using hfrac
  have hsqrt_le : Real.sqrt (2 / (3 * (N : ℝ))) + 2 * Real.sqrt (1 / (3 * (N : ℝ))) <
      4 / Real.sqrt (N : ℝ) := by
    have hinv_eq : 1 / Real.sqrt (N : ℝ) = Real.sqrt (1 / (N : ℝ)) := by
      rw [Real.sqrt_div (by norm_num), Real.sqrt_one]
    have hs1 : Real.sqrt (2 / (3 * (N : ℝ))) ≤ 1 / Real.sqrt (N : ℝ) := by
      rw [hinv_eq]
      apply Real.sqrt_le_sqrt
      rw [div_le_div_iff₀ (by positivity) hN_pos]
      linarith
    have hs2 : Real.sqrt (1 / (3 * (N : ℝ))) < 1 / Real.sqrt (N : ℝ) := by
      rw [hinv_eq]
      refine Real.sqrt_lt_sqrt (by positivity) ?_
      rw [div_lt_div_iff₀ (by positivity) hN_pos]
      linarith
    have hpos_inv : (0 : ℝ) < 1 / Real.sqrt (N : ℝ) := by positivity
    have h4 : 4 / Real.sqrt (N : ℝ) = 4 * (1 / Real.sqrt (N : ℝ)) := by ring
    rw [h4]
    linarith
  have hpow : 4 / Real.sqrt (N : ℝ) = (2 : ℝ) ^ (-(l : ℝ) / 2 + 2) := by
    have hsqrtN : Real.sqrt (N : ℝ) = (2 : ℝ) ^ ((l : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow]
      have hNcast : (N : ℝ) = (2 : ℝ) ^ (l : ℝ) := by
        simp [N, Real.rpow_natCast]
      rw [hNcast, ← Real.rpow_mul (by norm_num)]
      ring_nf
    rw [hsqrtN, Real.rpow_add (by norm_num), show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num,
      neg_div, Real.rpow_neg (by norm_num)]
    ring
  calc ∫ U, randomProjGap v₀ v₁ d U ∂(unitaryHaar N)
      ≤ Real.sqrt ((d : ℝ) * ((N : ℝ) - d) * 2 / (((N : ℝ) + 1) * (N : ℝ) * ((N : ℝ) - 1))) +
        2 * Real.sqrt ((d : ℝ) * ((N : ℝ) - d) * 1 /
          (((N : ℝ) + 1) * (N : ℝ) * ((N : ℝ) - 1))) := by linarith
    _ ≤ Real.sqrt (2 / (3 * (N : ℝ))) + 2 * Real.sqrt (1 / (3 * (N : ℝ))) := by linarith
    _ < 4 / Real.sqrt (N : ℝ) := hsqrt_le
    _ = (2 : ℝ) ^ (-(l : ℝ) / 2 + 2) := hpow

/-- **Proposition `failQMA`** (`unique_qma.tex:1069-1071`, `1102-1111`): for any `l ≥ 1`, any
2-dimensional accepting subspace `V = span {v₀, v₁} ⊆ ℂ^{2^l}` (Example `ex:qma_2_accepting_states`,
`unique_qma.tex:374-377`), any projection rank `d ≤ 2^l`, and any `ε > 0`, with Haar probability
strictly greater than `1 - ε`, the random projection `U P_d U†` creates a gap strictly smaller than
`ε⁻¹ * 2 ^ (-l / 2 + 2)`. -/
theorem random_projection_fails_QMA {l d : ℕ} (hl : 1 ≤ l) (hd : d ≤ 2 ^ l)
    {v₀ v₁ : EuclideanSpace ℂ (Fin (2 ^ l))} (h0 : ‖v₀‖ = 1) (h1 : ‖v₁‖ = 1)
    (horth : inner ℂ v₀ v₁ = 0) {ε : ℝ} (hε : 0 < ε) :
    1 - ε < ((unitaryHaar (2 ^ l)) {U |
      randomProjGap v₀ v₁ d U < ε⁻¹ * (2 : ℝ) ^ (-(l : ℝ) / 2 + 2)}).toReal := by
  let N := 2 ^ l
  have : IsProbabilityMeasure (unitaryHaar N) := isProbabilityMeasure_unitaryHaar N
  set lam : ℝ := ε⁻¹ * (2 : ℝ) ^ (-(l : ℝ) / 2 + 2)
  have hlam_pos : 0 < lam := by positivity
  have hcont_gap : Continuous (randomProjGap v₀ v₁ d) := continuous_randomProjGap v₀ v₁ d
  have hgap_int : Integrable (randomProjGap v₀ v₁ d) (unitaryHaar N) :=
    continuous_integrable_unitaryHaar hcont_gap
  have hmarkov : lam * ((unitaryHaar N) {U | lam ≤ randomProjGap v₀ v₁ d U}).toReal ≤
      ∫ U, randomProjGap v₀ v₁ d U ∂(unitaryHaar N) :=
    mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ => Real.sqrt_nonneg _) hgap_int lam
  have hexp_lt : ∫ U, randomProjGap v₀ v₁ d U ∂(unitaryHaar N) <
      (2 : ℝ) ^ (-(l : ℝ) / 2 + 2) :=
    haar_integral_randomProjGap_lt hl hd h0 h1 horth
  have hbad_lt : ((unitaryHaar N) {U | lam ≤ randomProjGap v₀ v₁ d U}).toReal < ε := by
    have h1 : lam * ((unitaryHaar N) {U | lam ≤ randomProjGap v₀ v₁ d U}).toReal < lam * ε := by
      have : lam * ε = (2 : ℝ) ^ (-(l : ℝ) / 2 + 2) := by
        dsimp only [lam]; field_simp [hε.ne']
      linarith
    exact lt_of_mul_lt_mul_left h1 hlam_pos.le
  have hmeas_ge : MeasurableSet {U | lam ≤ randomProjGap v₀ v₁ d U} :=
    isClosed_le continuous_const hcont_gap |>.measurableSet
  have hcompl : {U | randomProjGap v₀ v₁ d U < lam} = {U | lam ≤ randomProjGap v₀ v₁ d U}ᶜ := by
    ext U; simp [not_le]
  rw [hcompl, prob_compl_eq_one_sub hmeas_ge, ENNReal.toReal_sub_of_le (prob_le_one)
    ENNReal.one_ne_top, ENNReal.toReal_one]
  linarith

end FailQMA

end Papers.arxiv_0810_4840
