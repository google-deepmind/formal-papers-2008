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

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_0810_4840.QMAImpossibility

import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Many-Outcome Random Basis Measurements and Approximate `(4, 4)`-Design POVMs

This module formalizes Section 7.2 (`unique_qma.tex:1142-1176`) of Aharonov, Ben-Or, Brandao,
and Sattath (`arXiv:0810.4840`):

1. **Exact fourth-moment Haar integrals on `U(N)`** (`haar_rowNormMoment_four`): via elementary
   phase, permutation, and 2-column Hadamard invariances of `unitaryHaar N`, derives exact single-
   row moments up to degree 8 (`M_{2,0} = 2/(N(N+1))`, `M_{1,1} = 1/(N(N+1))`,
   `M_{4,0} = 24/D₄`, `M_{3,1} = 6/D₄`, `M_{2,2} = 4/D₄`, `D₄ = N(N+1)(N+2)(N+3)`).
2. **Radhakrishnan–Rötteler–Sen random-basis theorem** (`radhakrishnan_haar_basis_tvd`,
   `unique_qma.tex:1147-1151`): for all `N ≥ 2` and orthogonal unit states `ψ₁, ψ₂ ∈ ℂ^N`,
   `∫_{U(N)} ‖M_U(ψ₁) - M_U(ψ₂)‖₁ dU ≥ √(1 / 3) = Ω(1)`.

## Main definitions

- `rowNormMoment`: single-row Haar moments `∫ ‖U_{r j₁}‖^(2a) ‖U_{r j₂}‖^(2b) dU`.

## Main results

- `haar_rowNormMoment_values`: exact closed forms for single-row Haar moments up to degree 8.
- `radhakrishnan_haar_basis_tvd`: `√(1 / 3) ≤ E_U[‖M_U(ψ₁) - M_U(ψ₂)‖₁]`.
-/

public section

namespace Papers.arxiv_0810_4840

open Matrix MeasureTheory Finset
open scoped BigOperators InnerProductSpace

/-! ### Elementary Unitary Invariance Helpers and Exact Degree-8 Haar Row Moments -/

section FourthMomentHaar

private theorem continuous_integrable_haar {E : Type*} [NormedAddCommGroup E]
    {N : ℕ} {f : Matrix.unitaryGroup (Fin N) ℂ → E} (hf : Continuous f) :
    Integrable f (unitaryHaar N) := by
  have : IsProbabilityMeasure (unitaryHaar N) := isProbabilityMeasure_unitaryHaar N
  exact hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

private theorem continuous_uEntry {N : ℕ} (i j : Fin N) :
    Continuous (fun U : Matrix.unitaryGroup (Fin N) ℂ => (U : Matrix (Fin N) (Fin N) ℂ) i j) :=
  (continuous_apply_apply i j).comp continuous_subtype_val

private def phaseDiagU {N : ℕ} (d : Fin N → ℂ) (hd : ∀ i, d i * star (d i) = 1) :
    Matrix.unitaryGroup (Fin N) ℂ :=
  ⟨Matrix.diagonal d, by
    rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1 with i
    exact hd i⟩

private theorem mul_phaseDiagU_apply {N : ℕ} (d : Fin N → ℂ) (hd : ∀ i, d i * star (d i) = 1)
    (U : Matrix.unitaryGroup (Fin N) ℂ) (i j : Fin N) :
    ((U * phaseDiagU d hd : Matrix.unitaryGroup (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) i j =
      (U : Matrix (Fin N) (Fin N) ℂ) i j * d j := by
  change ((U : Matrix (Fin N) (Fin N) ℂ) * Matrix.diagonal d) i j = _
  simp [Matrix.mul_diagonal]

private def permU {N : ℕ} (σ : Equiv.Perm (Fin N)) : Matrix.unitaryGroup (Fin N) ℂ :=
  ⟨Matrix.of fun i j => if σ i = j then 1 else 0, by
    rw [Matrix.mem_unitaryGroup_iff]
    ext a b
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.star_apply, Matrix.of_apply]
    rw [Finset.sum_eq_single (σ a)]
    · by_cases hab : a = b
      · subst hab; simp
      · have hne : σ b ≠ σ a := fun h => hab (σ.injective h).symm
        simp [hab, hne]
    · intro x _ hxa; simp [Ne.symm hxa]
    · intro h; exact (h (Finset.mem_univ _)).elim⟩

private theorem permU_mul_apply {N : ℕ} (σ : Equiv.Perm (Fin N))
    (U : Matrix.unitaryGroup (Fin N) ℂ) (i j : Fin N) :
    ((permU σ * U : Matrix.unitaryGroup (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) i j =
      (U : Matrix (Fin N) (Fin N) ℂ) (σ i) j := by
  change (Matrix.of (fun a b => if σ a = b then (1 : ℂ) else 0) *
    (U : Matrix (Fin N) (Fin N) ℂ)) i j = _
  rw [Matrix.mul_apply, Finset.sum_eq_single (σ i)]
  · simp
  · intro x _ hxi; simp [Ne.symm hxi]
  · intro h; exact (h (Finset.mem_univ _)).elim

private theorem mul_permU_apply {N : ℕ} (σ : Equiv.Perm (Fin N))
    (U : Matrix.unitaryGroup (Fin N) ℂ) (i j : Fin N) :
    ((U * permU σ : Matrix.unitaryGroup (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) i j =
      (U : Matrix (Fin N) (Fin N) ℂ) i (σ⁻¹ j) := by
  change ((U : Matrix (Fin N) (Fin N) ℂ) *
    Matrix.of (fun a b => if σ a = b then (1 : ℂ) else 0)) i j = _
  rw [Matrix.mul_apply, Finset.sum_eq_single (σ⁻¹ j)]
  · simp
  · intro x _ hx
    have hne : σ x ≠ j := fun h => hx (by rw [← h]; exact (σ.symm_apply_apply x).symm)
    simp [hne]
  · intro h; exact (h (Finset.mem_univ _)).elim

private noncomputable def hadPairMat {N : ℕ} (j₁ j₂ : Fin N) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun a b =>
    if a = j₁ ∧ b = j₁ then ((Real.sqrt 2)⁻¹ : ℝ)
    else if a = j₁ ∧ b = j₂ then ((Real.sqrt 2)⁻¹ : ℝ)
    else if a = j₂ ∧ b = j₁ then ((Real.sqrt 2)⁻¹ : ℝ)
    else if a = j₂ ∧ b = j₂ then -((Real.sqrt 2)⁻¹ : ℝ)
    else if a = b then 1 else 0

private noncomputable def hadPairU {N : ℕ} (j₁ j₂ : Fin N) (hj : j₁ ≠ j₂) :
    Matrix.unitaryGroup (Fin N) ℂ :=
  ⟨hadPairMat j₁ j₂, by
    rw [Matrix.mem_unitaryGroup_iff]
    have hsq : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) ^ 2 = (1 / 2 : ℂ) := by
      have hr : (Real.sqrt 2)⁻¹ ^ 2 = (1 / 2 : ℝ) := by
        rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
      rw [← Complex.ofReal_inv, ← Complex.ofReal_pow, hr]; norm_num
    ext a b
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hstar (x y : Fin N) :
        (star (hadPairMat j₁ j₂) : Matrix (Fin N) (Fin N) ℂ) x y = hadPairMat j₁ j₂ y x := by
      simp only [Matrix.star_apply, hadPairMat, Matrix.of_apply]
      split_ifs <;> simp
    simp_rw [hstar]
    by_cases ha1 : a = j₁
    · subst a
      rw [Finset.sum_eq_add j₁ j₂ hj]
      · by_cases hb1 : b = j₁
        · subst b; simp [hadPairMat, hj.symm]; linear_combination 2 * hsq
        · by_cases hb2 : b = j₂
          · subst b; simp [hadPairMat, hj, hj.symm]
          · simp [hadPairMat, hj, hj.symm, hb1, hb2, Ne.symm hb1]
      · intro x _ hx; rcases hx with ⟨hx1, hx2⟩
        simp [hadPairMat, hx1, hx2, Ne.symm hx1]
      · intro h; exact (h (Finset.mem_univ _)).elim
      · intro h; exact (h (Finset.mem_univ _)).elim
    · by_cases ha2 : a = j₂
      · subst a
        rw [Finset.sum_eq_add j₁ j₂ hj]
        · by_cases hb1 : b = j₁
          · subst b; simp [hadPairMat, hj, hj.symm]
          · by_cases hb2 : b = j₂
            · subst b; simp [hadPairMat, hj, hj.symm]; linear_combination 2 * hsq
            · simp [hadPairMat, hj, hj.symm, hb1, hb2, Ne.symm hb2]
        · intro x _ hx; rcases hx with ⟨hx1, hx2⟩
          simp [hadPairMat, hx1, hx2, Ne.symm hx2]
        · intro h; exact (h (Finset.mem_univ _)).elim
        · intro h; exact (h (Finset.mem_univ _)).elim
      · rw [Finset.sum_eq_single a]
        · by_cases hab : a = b
          · subst hab; simp [hadPairMat, ha1, ha2]
          · simp [hadPairMat, ha1, ha2, hab, Ne.symm hab]
        · intro x _ hxa; simp [hadPairMat, ha1, ha2, Ne.symm hxa]
        · intro h; exact (h (Finset.mem_univ _)).elim⟩

private theorem mul_hadPairU_left {N : ℕ} {j₁ j₂ : Fin N} (hj : j₁ ≠ j₂)
    (U : Matrix.unitaryGroup (Fin N) ℂ) (r : Fin N) :
    ((U * hadPairU j₁ j₂ hj : Matrix.unitaryGroup (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) r j₁ =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
        ((U : Matrix (Fin N) (Fin N) ℂ) r j₁ + (U : Matrix (Fin N) (Fin N) ℂ) r j₂) := by
  change ((U : Matrix (Fin N) (Fin N) ℂ) * hadPairMat j₁ j₂) r j₁ = _
  rw [Matrix.mul_apply, Finset.sum_eq_add j₁ j₂ hj]
  · simp [hadPairMat, hj, hj.symm]; ring
  · intro x _ hx; rcases hx with ⟨hx1, hx2⟩
    simp [hadPairMat, hx1, hx2]
  · intro h; exact (h (Finset.mem_univ _)).elim
  · intro h; exact (h (Finset.mem_univ _)).elim

private theorem mul_hadPairU_right {N : ℕ} {j₁ j₂ : Fin N} (hj : j₁ ≠ j₂)
    (U : Matrix.unitaryGroup (Fin N) ℂ) (r : Fin N) :
    ((U * hadPairU j₁ j₂ hj : Matrix.unitaryGroup (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) r j₂ =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
        ((U : Matrix (Fin N) (Fin N) ℂ) r j₁ - (U : Matrix (Fin N) (Fin N) ℂ) r j₂) := by
  change ((U : Matrix (Fin N) (Fin N) ℂ) * hadPairMat j₁ j₂) r j₂ = _
  rw [Matrix.mul_apply, Finset.sum_eq_add j₁ j₂ hj]
  · simp [hadPairMat, hj.symm]; ring
  · intro x _ hx; rcases hx with ⟨hx1, hx2⟩
    simp [hadPairMat, hx1, hx2]
  · intro h; exact (h (Finset.mem_univ _)).elim
  · intro h; exact (h (Finset.mem_univ _)).elim

private theorem exp_two_pi_i_div_nine_pow_ne_one {k : ℤ} (hk0 : k ≠ 0) (hk4 : k.natAbs ≤ 4) :
    Complex.exp ((2 * Real.pi * Complex.I / 9) * (k : ℂ)) ≠ 1 := by
  intro h
  rw [Complex.exp_eq_one_iff] at h
  obtain ⟨n, hn⟩ := h
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  have hq : (k : ℂ) = 9 * (n : ℂ) := by
    have h1 : (2 * (Real.pi : ℂ) * Complex.I) * ((k : ℂ) - 9 * (n : ℂ)) = 0 := by
      have h2 := congrArg (fun z : ℂ => 9 * z) hn
      have h9 : (9 : ℂ) * (2 * ↑Real.pi * Complex.I / 9 * ↑k) =
          2 * ↑Real.pi * Complex.I * ↑k := by ring
      rw [h9] at h2
      linear_combination h2
    have hne : 2 * (Real.pi : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) hpi) hI
    exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hne)
  have hkz : k = 9 * n := by exact_mod_cast hq
  omega

/-- Any row-`r` monomial `U_{r j₁}^a U_{r j₂}^b (Ū_{r j₁})^c (Ū_{r j₂})^d` with `a,b,c,d ≤ 4`
and phase imbalance (`a ≠ c ∨ b ≠ d`) integrates to `0` under `unitaryHaar N`. -/
theorem integral_rowMonomial_eq_zero {N : ℕ} {r j₁ j₂ : Fin N} (hj : j₁ ≠ j₂)
    {a b c d : ℕ} (ha : a ≤ 4) (hb : b ≤ 4) (hc : c ≤ 4) (hd : d ≤ 4) (himb : a ≠ c ∨ b ≠ d) :
    ∫ U : Matrix.unitaryGroup (Fin N) ℂ,
      ((U : Matrix (Fin N) (Fin N) ℂ) r j₁) ^ a *
      ((U : Matrix (Fin N) (Fin N) ℂ) r j₂) ^ b *
      (star ((U : Matrix (Fin N) (Fin N) ℂ) r j₁)) ^ c *
      (star ((U : Matrix (Fin N) (Fin N) ℂ) r j₂)) ^ d ∂(unitaryHaar N) = 0 := by
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / 9)
  have hζ_unit : ζ * star ζ = 1 := by
    simp only [ζ, Complex.star_def, ← Complex.exp_conj, map_div₀, map_mul, map_ofNat,
      Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_add]
    have : 2 * ↑Real.pi * Complex.I / 9 + 2 * ↑Real.pi * -Complex.I / 9 = 0 := by ring
    rw [this, Complex.exp_zero]
  have hphase_kill (diag : Matrix.unitaryGroup (Fin N) ℂ) (p q : ℕ) (hp : p ≤ 4) (hq : q ≤ 4)
      (hpq : p ≠ q)
      (h_on : ∀ U : Matrix.unitaryGroup (Fin N) ℂ,
        (((U * diag : Matrix.unitaryGroup (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) r j₁) ^ a *
        (((U * diag : Matrix.unitaryGroup (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) r j₂) ^ b *
        (star (((U * diag : Matrix.unitaryGroup (Fin N) ℂ) :
          Matrix (Fin N) (Fin N) ℂ) r j₁)) ^ c *
        (star (((U * diag : Matrix.unitaryGroup (Fin N) ℂ) :
          Matrix (Fin N) (Fin N) ℂ) r j₂)) ^ d =
        (ζ ^ p * (star ζ) ^ q) *
          (((U : Matrix (Fin N) (Fin N) ℂ) r j₁) ^ a *
           ((U : Matrix (Fin N) (Fin N) ℂ) r j₂) ^ b *
           (star ((U : Matrix (Fin N) (Fin N) ℂ) r j₁)) ^ c *
           (star ((U : Matrix (Fin N) (Fin N) ℂ) r j₂)) ^ d)) :
      ∫ U : Matrix.unitaryGroup (Fin N) ℂ,
        ((U : Matrix (Fin N) (Fin N) ℂ) r j₁) ^ a *
        ((U : Matrix (Fin N) (Fin N) ℂ) r j₂) ^ b *
        (star ((U : Matrix (Fin N) (Fin N) ℂ) r j₁)) ^ c *
        (star ((U : Matrix (Fin N) (Fin N) ℂ) r j₂)) ^ d ∂(unitaryHaar N) = 0 := by
    have hinv := integral_unitaryHaar_mul_right N diag (fun U =>
      ((U : Matrix (Fin N) (Fin N) ℂ) r j₁) ^ a *
      ((U : Matrix (Fin N) (Fin N) ℂ) r j₂) ^ b *
      (star ((U : Matrix (Fin N) (Fin N) ℂ) r j₁)) ^ c *
      (star ((U : Matrix (Fin N) (Fin N) ℂ) r j₂)) ^ d)
    have hlhs : (∫ U : Matrix.unitaryGroup (Fin N) ℂ,
        (((U * diag : Matrix.unitaryGroup (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) r j₁) ^ a *
        (((U * diag : Matrix.unitaryGroup (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) r j₂) ^ b *
        (star (((U * diag : Matrix.unitaryGroup (Fin N) ℂ) :
          Matrix (Fin N) (Fin N) ℂ) r j₁)) ^ c *
        (star (((U * diag : Matrix.unitaryGroup (Fin N) ℂ) :
          Matrix (Fin N) (Fin N) ℂ) r j₂)) ^ d ∂(unitaryHaar N)) =
        (ζ ^ p * (star ζ) ^ q) *
          (∫ U : Matrix.unitaryGroup (Fin N) ℂ,
            ((U : Matrix (Fin N) (Fin N) ℂ) r j₁) ^ a *
            ((U : Matrix (Fin N) (Fin N) ℂ) r j₂) ^ b *
            (star ((U : Matrix (Fin N) (Fin N) ℂ) r j₁)) ^ c *
            (star ((U : Matrix (Fin N) (Fin N) ℂ) r j₂)) ^ d ∂(unitaryHaar N)) := by
      rw [← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ h_on)
    rw [hlhs] at hinv
    have hne : ζ ^ p * (star ζ) ^ q ≠ 1 := by
      have hexp : ζ ^ p * (star ζ) ^ q =
          Complex.exp ((2 * Real.pi * Complex.I / 9) * (((p : ℤ) - (q : ℤ) : ℤ) : ℂ)) := by
        simp only [ζ, Complex.star_def, ← Complex.exp_nat_mul, ← Complex.exp_conj, map_div₀,
          map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_add]
        congr 1; push_cast; ring
      rw [hexp]
      exact exp_two_pi_i_div_nine_pow_ne_one (by omega) (by omega)
    have hsub : (ζ ^ p * (star ζ) ^ q - 1) * (∫ U : Matrix.unitaryGroup (Fin N) ℂ,
        ((U : Matrix (Fin N) (Fin N) ℂ) r j₁) ^ a *
        ((U : Matrix (Fin N) (Fin N) ℂ) r j₂) ^ b *
        (star ((U : Matrix (Fin N) (Fin N) ℂ) r j₁)) ^ c *
        (star ((U : Matrix (Fin N) (Fin N) ℂ) r j₂)) ^ d ∂(unitaryHaar N)) = 0 := by
      linear_combination hinv
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hne)
  rcases himb with hac | hbd
  · refine hphase_kill (phaseDiagU (fun j => if j = j₁ then ζ else 1)
      (fun j => if hj' : j = j₁ then by rw [ite_eq_left hj']; exact hζ_unit
        else by rw [ite_eq_right hj']; simp))
      a c ha hc hac fun U => ?_
    simp only [mul_phaseDiagU_apply, ↓reduceIte, ite_eq_right hj.symm, mul_one, star_mul',
      mul_pow]
    ring
  · refine hphase_kill (phaseDiagU (fun j => if j = j₂ then ζ else 1)
      (fun j => if hj' : j = j₂ then by rw [ite_eq_left hj']; exact hζ_unit
        else by rw [ite_eq_right hj']; simp))
      b d hb hd hbd fun U => ?_
    simp only [mul_phaseDiagU_apply, ↓reduceIte, ite_eq_right hj, mul_one, star_mul', mul_pow]
    ring

/-- Single-row Haar moment `∫ ‖U_{r j₁}‖^(2a) ‖U_{r j₂}‖^(2b) dU`. -/
noncomputable def rowNormMoment {N : ℕ} (a b : ℕ) (r j₁ j₂ : Fin N) : ℝ :=
  ∫ U : Matrix.unitaryGroup (Fin N) ℂ,
    ‖(U : Matrix (Fin N) (Fin N) ℂ) r j₁‖ ^ (2 * a) *
    ‖(U : Matrix (Fin N) (Fin N) ℂ) r j₂‖ ^ (2 * b) ∂(unitaryHaar N)

theorem rowNormMoment_cast {N : ℕ} (a b : ℕ) (r j₁ j₂ : Fin N) :
    (rowNormMoment a b r j₁ j₂ : ℂ) =
      ∫ U : Matrix.unitaryGroup (Fin N) ℂ,
        ((U : Matrix (Fin N) (Fin N) ℂ) r j₁) ^ a *
        ((U : Matrix (Fin N) (Fin N) ℂ) r j₂) ^ b *
        (star ((U : Matrix (Fin N) (Fin N) ℂ) r j₁)) ^ a *
        (star ((U : Matrix (Fin N) (Fin N) ℂ) r j₂)) ^ b ∂(unitaryHaar N) := by
  unfold rowNormMoment
  trans (∫ U : Matrix.unitaryGroup (Fin N) ℂ,
      ((‖(U : Matrix (Fin N) (Fin N) ℂ) r j₁‖ ^ (2 * a) *
        ‖(U : Matrix (Fin N) (Fin N) ℂ) r j₂‖ ^ (2 * b) : ℝ) : ℂ) ∂(unitaryHaar N))
  · exact (integral_ofReal (𝕜 := ℂ)).symm
  · refine integral_congr_ae (ae_of_all _ fun U => ?_)
    dsimp only
    have hmul (z : ℂ) (k : ℕ) : ((‖z‖ ^ (2 * k) : ℝ) : ℂ) = z ^ k * (star z) ^ k := by
      rw [pow_mul, Complex.ofReal_pow, ← mul_pow]
      congr 1
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    rw [Complex.ofReal_mul, hmul, hmul]
    ring

private theorem rowNormMoment_indep {N : ℕ} (a b : ℕ) {r₁ r₂ j₁ j₂ k₁ k₂ : Fin N}
    (hj : j₁ ≠ j₂) (hk : k₁ ≠ k₂) :
    rowNormMoment a b r₁ j₁ j₂ = rowNormMoment a b r₂ k₁ k₂ := by
  have hrow : rowNormMoment a b r₁ j₁ j₂ = rowNormMoment a b r₂ j₁ j₂ := by
    unfold rowNormMoment
    have hinv := integral_unitaryHaar_mul_left N (permU (Equiv.swap r₁ r₂))
      (fun U => ‖(U : Matrix (Fin N) (Fin N) ℂ) r₁ j₁‖ ^ (2 * a) *
        ‖(U : Matrix (Fin N) (Fin N) ℂ) r₁ j₂‖ ^ (2 * b))
    simpa only [permU_mul_apply, Equiv.swap_apply_left] using hinv.symm
  rw [hrow]
  have hex : ∃ σ : Equiv.Perm (Fin N), σ j₁ = k₁ ∧ σ j₂ = k₂ := by
    let σ₁ := Equiv.swap j₁ k₁
    have hne : σ₁ j₂ ≠ k₁ := fun h => hj (σ₁.injective (by simpa [σ₁] using h)).symm
    let σ₂ := Equiv.swap (σ₁ j₂) k₂
    refine ⟨σ₁.trans σ₂, ?_, ?_⟩
    · simp only [Equiv.trans_apply, σ₁, Equiv.swap_apply_left]
      exact Equiv.swap_apply_of_ne_of_ne hne.symm hk
    · simp only [Equiv.trans_apply, σ₂, Equiv.swap_apply_left]
  obtain ⟨σ, hσ1, hσ2⟩ := hex
  unfold rowNormMoment
  have hinv := integral_unitaryHaar_mul_right N (permU σ)
    (fun U => ‖(U : Matrix (Fin N) (Fin N) ℂ) r₂ k₁‖ ^ (2 * a) *
      ‖(U : Matrix (Fin N) (Fin N) ℂ) r₂ k₂‖ ^ (2 * b))
  have h1 : σ⁻¹ k₁ = j₁ := by rw [← hσ1]; exact σ.symm_apply_apply j₁
  have h2 : σ⁻¹ k₂ = j₂ := by rw [← hσ2]; exact σ.symm_apply_apply j₂
  simpa only [mul_permU_apply, h1, h2] using hinv

theorem rowNormMoment_symm {N : ℕ} (a b : ℕ) {r j₁ j₂ : Fin N} (hj : j₁ ≠ j₂) :
    rowNormMoment a b r j₁ j₂ = rowNormMoment b a r j₁ j₂ := by
  rw [rowNormMoment_indep (r₁ := r) (r₂ := r) a b hj hj.symm]
  unfold rowNormMoment
  exact integral_congr_ae (ae_of_all _ fun _ => mul_comm _ _)

theorem sum_row_norm_sq {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ) (r : Fin N) :
    ∑ j : Fin N, ‖(U : Matrix (Fin N) (Fin N) ℂ) r j‖ ^ 2 = 1 := by
  have hU : (U : Matrix (Fin N) (Fin N) ℂ) * star (U : Matrix (Fin N) (Fin N) ℂ) = 1 :=
    Matrix.mem_unitaryGroup_iff.mp U.2
  have hdiag := congrFun (congrFun hU r) r
  simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply_eq] at hdiag
  have hre : (∑ j : Fin N, ((‖(U : Matrix (Fin N) (Fin N) ℂ) r j‖ ^ 2 : ℝ) : ℂ)) = 1 := by
    rw [← hdiag]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  exact_mod_cast hre

private theorem rowNormMoment_sum_step {N : ℕ} (a : ℕ) {r j₁ j₂ : Fin N} (hj : j₁ ≠ j₂) :
    rowNormMoment (a + 1) 0 r j₁ j₂ + ((N : ℝ) - 1) * rowNormMoment a 1 r j₁ j₂ =
      rowNormMoment a 0 r j₁ j₂ := by
  have hpoint (U : Matrix.unitaryGroup (Fin N) ℂ) :
      ∑ j : Fin N, ‖(U : Matrix (Fin N) (Fin N) ℂ) r j₁‖ ^ (2 * a) *
          ‖(U : Matrix (Fin N) (Fin N) ℂ) r j‖ ^ 2 =
        ‖(U : Matrix (Fin N) (Fin N) ℂ) r j₁‖ ^ (2 * a) *
          ‖(U : Matrix (Fin N) (Fin N) ℂ) r j₂‖ ^ (2 * 0) := by
    rw [← Finset.mul_sum, sum_row_norm_sq U r, mul_one, mul_zero, pow_zero, mul_one]
  have hint : ∫ U : Matrix.unitaryGroup (Fin N) ℂ,
      (∑ j : Fin N, ‖(U : Matrix (Fin N) (Fin N) ℂ) r j₁‖ ^ (2 * a) *
        ‖(U : Matrix (Fin N) (Fin N) ℂ) r j‖ ^ 2) ∂(unitaryHaar N) =
      ∑ j : Fin N, ∫ U : Matrix.unitaryGroup (Fin N) ℂ,
        ‖(U : Matrix (Fin N) (Fin N) ℂ) r j₁‖ ^ (2 * a) *
        ‖(U : Matrix (Fin N) (Fin N) ℂ) r j‖ ^ 2 ∂(unitaryHaar N) := by
    refine integral_finsetSum _ fun j _ => continuous_integrable_haar ?_
    exact ((continuous_uEntry r j₁).norm.pow _).mul ((continuous_uEntry r j).norm.pow _)
  have hlhs : (∑ j : Fin N, ∫ U : Matrix.unitaryGroup (Fin N) ℂ,
        ‖(U : Matrix (Fin N) (Fin N) ℂ) r j₁‖ ^ (2 * a) *
        ‖(U : Matrix (Fin N) (Fin N) ℂ) r j‖ ^ 2 ∂(unitaryHaar N)) =
      rowNormMoment (a + 1) 0 r j₁ j₂ + ((N : ℝ) - 1) * rowNormMoment a 1 r j₁ j₂ := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₁)]
    congr 1
    · unfold rowNormMoment
      refine integral_congr_ae (ae_of_all _ fun U => ?_)
      dsimp only
      rw [mul_zero, pow_zero, mul_one, show 2 * (a + 1) = 2 * a + 2 by omega, pow_add]
    · have hrest : ∀ j ∈ Finset.univ.erase j₁,
          (∫ U : Matrix.unitaryGroup (Fin N) ℂ,
            ‖(U : Matrix (Fin N) (Fin N) ℂ) r j₁‖ ^ (2 * a) *
            ‖(U : Matrix (Fin N) (Fin N) ℂ) r j‖ ^ 2 ∂(unitaryHaar N)) =
          rowNormMoment a 1 r j₁ j₂ := fun j hj' =>
        rowNormMoment_indep a 1 (Finset.ne_of_mem_erase hj').symm hj
      rw [Finset.sum_congr rfl hrest, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ j₁), Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      have h1N : 1 ≤ N := Nat.pos_of_ne_zero (Fin.pos_iff_nonempty.mpr ⟨r⟩).ne'
      rw [Nat.cast_sub h1N, Nat.cast_one]
  rw [← hlhs, ← hint]
  exact integral_congr_ae (ae_of_all _ hpoint)

private theorem rowNormMoment_zero {N : ℕ} (r j₁ j₂ : Fin N) :
    rowNormMoment 0 0 r j₁ j₂ = 1 := by
  have : IsProbabilityMeasure (unitaryHaar N) := isProbabilityMeasure_unitaryHaar N
  unfold rowNormMoment
  simp [MeasureTheory.integral_const]

private theorem rowNormMoment_one_zero {N : ℕ} (hN : 2 ≤ N) {r j₁ j₂ : Fin N} (hj : j₁ ≠ j₂) :
    rowNormMoment 1 0 r j₁ j₂ = 1 / (N : ℝ) := by
  have hpoint (U : Matrix.unitaryGroup (Fin N) ℂ) :
      ∑ j : Fin N, ‖(U : Matrix (Fin N) (Fin N) ℂ) r j‖ ^ 2 = 1 := sum_row_norm_sq U r
  have hint : ∫ U : Matrix.unitaryGroup (Fin N) ℂ,
      (∑ j : Fin N, ‖(U : Matrix (Fin N) (Fin N) ℂ) r j‖ ^ 2) ∂(unitaryHaar N) =
      ∑ j : Fin N, ∫ U : Matrix.unitaryGroup (Fin N) ℂ,
        ‖(U : Matrix (Fin N) (Fin N) ℂ) r j‖ ^ 2 ∂(unitaryHaar N) :=
    integral_finsetSum _ fun j _ => continuous_integrable_haar ((continuous_uEntry r j).norm.pow 2)
  have heach (j : Fin N) :
      (∫ U : Matrix.unitaryGroup (Fin N) ℂ,
        ‖(U : Matrix (Fin N) (Fin N) ℂ) r j‖ ^ 2 ∂(unitaryHaar N)) =
      rowNormMoment 1 0 r j₁ j₂ := by
    have hex : ∃ k : Fin N, j ≠ k := by
      by_cases h : j = j₁
      · exact ⟨j₂, h ▸ hj⟩
      · exact ⟨j₁, h⟩
    obtain ⟨k, hjk⟩ := hex
    have := rowNormMoment_indep (r₁ := r) (r₂ := r) 1 0 hjk hj
    simpa [rowNormMoment] using this
  have h1 : (∫ U : Matrix.unitaryGroup (Fin N) ℂ, (1 : ℝ) ∂(unitaryHaar N)) = 1 := by
    have : IsProbabilityMeasure (unitaryHaar N) := isProbabilityMeasure_unitaryHaar N
    simp [MeasureTheory.integral_const]
  have hsum : (N : ℝ) * rowNormMoment 1 0 r j₁ j₂ = 1 := by
    calc (N : ℝ) * rowNormMoment 1 0 r j₁ j₂
        = ∑ _j : Fin N, rowNormMoment 1 0 r j₁ j₂ := by simp
      _ = ∑ j : Fin N, ∫ U : Matrix.unitaryGroup (Fin N) ℂ,
            ‖(U : Matrix (Fin N) (Fin N) ℂ) r j‖ ^ 2 ∂(unitaryHaar N) :=
          Finset.sum_congr rfl fun j _ => (heach j).symm
      _ = ∫ U : Matrix.unitaryGroup (Fin N) ℂ,
            (∑ j : Fin N, ‖(U : Matrix (Fin N) (Fin N) ℂ) r j‖ ^ 2) ∂(unitaryHaar N) := hint.symm
      _ = ∫ U : Matrix.unitaryGroup (Fin N) ℂ, (1 : ℝ) ∂(unitaryHaar N) :=
          integral_congr_ae (ae_of_all _ hpoint)
      _ = 1 := h1
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  rw [eq_div_iff hNpos.ne']
  linarith

/-- Helper: expand `(z + w)^d * (star z + star w)^d` and integrate using phase cancellation. -/
private theorem hadamard_sum_pow_rel {N : ℕ} {r j₁ j₂ : Fin N} (hj : j₁ ≠ j₂)
    {d : ℕ} (hd : d ≤ 4) :
    (2 : ℝ) ^ d * rowNormMoment d 0 r j₁ j₂ =
      ∑ k ∈ Finset.range (d + 1),
        ((Nat.choose d k : ℝ) ^ 2) * rowNormMoment k (d - k) r j₁ j₂ := by
  have hsq2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 2 = (1 / 2 : ℂ) := by
    have hr : (Real.sqrt 2)⁻¹ ^ 2 = (1 / 2 : ℝ) := by
      rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
    rw [← Complex.ofReal_pow, hr]; norm_num
  have hinv := integral_unitaryHaar_mul_right N (hadPairU j₁ j₂ hj)
    (fun U => ((U : Matrix (Fin N) (Fin N) ℂ) r j₁) ^ d *
      (star ((U : Matrix (Fin N) (Fin N) ℂ) r j₁)) ^ d)
  have hscale (U : Matrix.unitaryGroup (Fin N) ℂ) :
      (((U * hadPairU j₁ j₂ hj : Matrix.unitaryGroup (Fin N) ℂ) :
        Matrix (Fin N) (Fin N) ℂ) r j₁) ^ d *
      (star (((U * hadPairU j₁ j₂ hj : Matrix.unitaryGroup (Fin N) ℂ) :
        Matrix (Fin N) (Fin N) ℂ) r j₁)) ^ d =
      ((1 / 2 : ℂ) ^ d) *
        ∑ a ∈ Finset.range (d + 1), ∑ c ∈ Finset.range (d + 1),
          ((Nat.choose d a : ℂ) * (Nat.choose d c : ℂ)) *
            (((U : Matrix (Fin N) (Fin N) ℂ) r j₁) ^ a *
             ((U : Matrix (Fin N) (Fin N) ℂ) r j₂) ^ (d - a) *
             (star ((U : Matrix (Fin N) (Fin N) ℂ) r j₁)) ^ c *
             (star ((U : Matrix (Fin N) (Fin N) ℂ) r j₂)) ^ (d - c)) := by
    have hstarR : star (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) :=
      Complex.conj_ofReal _
    rw [mul_hadPairU_left hj, star_mul', hstarR, mul_pow, mul_pow]
    have hcoeff : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ d * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ d =
        (1 / 2 : ℂ) ^ d := by
      rw [← mul_pow, ← sq, hsq2]
    have hbin1 : ((U : Matrix (Fin N) (Fin N) ℂ) r j₁ + (U : Matrix (Fin N) (Fin N) ℂ) r j₂) ^ d =
        ∑ a ∈ Finset.range (d + 1),
          (Nat.choose d a : ℂ) * ((U : Matrix (Fin N) (Fin N) ℂ) r j₁) ^ a *
            ((U : Matrix (Fin N) (Fin N) ℂ) r j₂) ^ (d - a) := by
      rw [add_pow]
      refine Finset.sum_congr rfl fun a _ => by ring
    have hbin2 : (star ((U : Matrix (Fin N) (Fin N) ℂ) r j₁) +
          star ((U : Matrix (Fin N) (Fin N) ℂ) r j₂)) ^ d =
        ∑ c ∈ Finset.range (d + 1),
          (Nat.choose d c : ℂ) * (star ((U : Matrix (Fin N) (Fin N) ℂ) r j₁)) ^ c *
            (star ((U : Matrix (Fin N) (Fin N) ℂ) r j₂)) ^ (d - c) := by
      rw [add_pow]
      refine Finset.sum_congr rfl fun c _ => by ring
    calc (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ d *
            ((U : Matrix (Fin N) (Fin N) ℂ) r j₁ + (U : Matrix (Fin N) (Fin N) ℂ) r j₂) ^ d *
          ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ d *
            (star ((U : Matrix (Fin N) (Fin N) ℂ) r j₁ + (U : Matrix (Fin N) (Fin N) ℂ) r j₂)) ^ d)
        = ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ d * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ d) *
            (((U : Matrix (Fin N) (Fin N) ℂ) r j₁ + (U : Matrix (Fin N) (Fin N) ℂ) r j₂) ^ d *
             (star ((U : Matrix (Fin N) (Fin N) ℂ) r j₁) +
              star ((U : Matrix (Fin N) (Fin N) ℂ) r j₂)) ^ d) := by
          rw [star_add]; ring
      _ = (1 / 2 : ℂ) ^ d * _ := by
          rw [hcoeff, hbin1, hbin2, Finset.sum_mul]
          congr 1
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun c _ => by ring
  simp_rw [hscale, integral_const_mul] at hinv
  have hcont (a c : ℕ) : Continuous (fun U : Matrix.unitaryGroup (Fin N) ℂ =>
      ((Nat.choose d a : ℂ) * (Nat.choose d c : ℂ)) *
        (((U : Matrix (Fin N) (Fin N) ℂ) r j₁) ^ a *
         ((U : Matrix (Fin N) (Fin N) ℂ) r j₂) ^ (d - a) *
         (star ((U : Matrix (Fin N) (Fin N) ℂ) r j₁)) ^ c *
         (star ((U : Matrix (Fin N) (Fin N) ℂ) r j₂)) ^ (d - c))) :=
    continuous_const.mul
      ((((continuous_uEntry r j₁).pow a).mul ((continuous_uEntry r j₂).pow (d - a))).mul
        ((continuous_uEntry r j₁).star.pow c) |>.mul ((continuous_uEntry r j₂).star.pow (d - c)))
  have hsum_int :
      (∫ U : Matrix.unitaryGroup (Fin N) ℂ,
        (∑ a ∈ Finset.range (d + 1), ∑ c ∈ Finset.range (d + 1),
          ((Nat.choose d a : ℂ) * (Nat.choose d c : ℂ)) *
            (((U : Matrix (Fin N) (Fin N) ℂ) r j₁) ^ a *
             ((U : Matrix (Fin N) (Fin N) ℂ) r j₂) ^ (d - a) *
             (star ((U : Matrix (Fin N) (Fin N) ℂ) r j₁)) ^ c *
             (star ((U : Matrix (Fin N) (Fin N) ℂ) r j₂)) ^ (d - c))) ∂(unitaryHaar N)) =
      ∑ a ∈ Finset.range (d + 1),
        ((Nat.choose d a : ℂ) ^ 2) * (rowNormMoment a (d - a) r j₁ j₂ : ℂ) := by
    rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun c _ =>
      continuous_integrable_haar (hcont a c)]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [integral_finsetSum _ fun c _ => continuous_integrable_haar (hcont a c)]
    rw [Finset.sum_eq_single a]
    · rw [integral_const_mul, ← sq, ← rowNormMoment_cast]
    · intro c hc hca
      rw [integral_const_mul]
      have ha4 : a ≤ 4 := by have := Finset.mem_range.mp ha; omega
      have hc4 : c ≤ 4 := by have := Finset.mem_range.mp hc; omega
      rw [integral_rowMonomial_eq_zero hj ha4 (by omega) hc4 (by omega) (Or.inl hca.symm), mul_zero]
    · intro h; exact (h ha).elim
  rw [hsum_int] at hinv
  have hrhs : (∫ U : Matrix.unitaryGroup (Fin N) ℂ,
      ((U : Matrix (Fin N) (Fin N) ℂ) r j₁) ^ d *
      (star ((U : Matrix (Fin N) (Fin N) ℂ) r j₁)) ^ d ∂(unitaryHaar N)) =
      (rowNormMoment d 0 r j₁ j₂ : ℂ) := by
    rw [rowNormMoment_cast]; simp
  rw [hrhs] at hinv
  have hmulC : (2 : ℂ) ^ d * (rowNormMoment d 0 r j₁ j₂ : ℂ) =
      ∑ k ∈ Finset.range (d + 1),
        ((Nat.choose d k : ℂ) ^ 2) * (rowNormMoment k (d - k) r j₁ j₂ : ℂ) := by
    have h2 : (2 : ℂ) ^ d * (1 / 2 : ℂ) ^ d = 1 := by rw [← mul_pow]; norm_num
    have hstep := congrArg (fun z : ℂ => (2 : ℂ) ^ d * z) hinv
    rw [← mul_assoc, h2, one_mul] at hstep
    exact hstep.symm
  exact_mod_cast hmulC

/-- Extra degree-8 Hadamard relation: `rowNormMoment 4 0 = 6 * rowNormMoment 2 2`. -/
private theorem rowNormMoment_four_zero_eq_six_two_two {N : ℕ} {r j₁ j₂ : Fin N} (hj : j₁ ≠ j₂) :
    rowNormMoment 4 0 r j₁ j₂ = 6 * rowNormMoment 2 2 r j₁ j₂ := by
  have hsq2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 2 = (1 / 2 : ℂ) := by
    have hr : (Real.sqrt 2)⁻¹ ^ 2 = (1 / 2 : ℝ) := by
      rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
    rw [← Complex.ofReal_pow, hr]; norm_num
  have hinv := integral_unitaryHaar_mul_right N (hadPairU j₁ j₂ hj)
    (fun U => ((U : Matrix (Fin N) (Fin N) ℂ) r j₁) ^ 2 *
      ((U : Matrix (Fin N) (Fin N) ℂ) r j₂) ^ 2 *
      (star ((U : Matrix (Fin N) (Fin N) ℂ) r j₁)) ^ 2 *
      (star ((U : Matrix (Fin N) (Fin N) ℂ) r j₂)) ^ 2)
  have hexp (U : Matrix.unitaryGroup (Fin N) ℂ) :
      (((U * hadPairU j₁ j₂ hj : Matrix.unitaryGroup (Fin N) ℂ) :
        Matrix (Fin N) (Fin N) ℂ) r j₁) ^ 2 *
      (((U * hadPairU j₁ j₂ hj : Matrix.unitaryGroup (Fin N) ℂ) :
        Matrix (Fin N) (Fin N) ℂ) r j₂) ^ 2 *
      (star (((U * hadPairU j₁ j₂ hj : Matrix.unitaryGroup (Fin N) ℂ) :
        Matrix (Fin N) (Fin N) ℂ) r j₁)) ^ 2 *
      (star (((U * hadPairU j₁ j₂ hj : Matrix.unitaryGroup (Fin N) ℂ) :
        Matrix (Fin N) (Fin N) ℂ) r j₂)) ^ 2 =
      (1 / 16 : ℂ) *
        let z := (U : Matrix (Fin N) (Fin N) ℂ) r j₁
        let w := (U : Matrix (Fin N) (Fin N) ℂ) r j₂
        (z ^ 4 * (star z) ^ 4 + 4 * (z ^ 2 * w ^ 2 * (star z) ^ 2 * (star w) ^ 2) +
          w ^ 4 * (star w) ^ 4 +
          ((-2) * (z ^ 4 * (star z) ^ 2 * (star w) ^ 2) +
           (z ^ 4 * (star w) ^ 4) +
           (-2) * (z ^ 2 * w ^ 2 * (star z) ^ 4) +
           (-2) * (z ^ 2 * w ^ 2 * (star w) ^ 4) +
           (w ^ 4 * (star z) ^ 4) +
           (-2) * (w ^ 4 * (star z) ^ 2 * (star w) ^ 2))) := by
    have hstarR : star (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) :=
      Complex.conj_ofReal _
    rw [mul_hadPairU_left hj, mul_hadPairU_right hj, star_mul', star_mul', hstarR]
    have h8 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 8 = (1 / 16 : ℂ) := by
      have : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 8 = ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 2) ^ 4 := by ring
      rw [this, hsq2]; norm_num
    set z := (U : Matrix (Fin N) (Fin N) ℂ) r j₁
    set w := (U : Matrix (Fin N) (Fin N) ℂ) r j₂
    rw [star_add, star_sub]
    linear_combination ((z + w) ^ 2 * (z - w) ^ 2 * (star z + star w) ^ 2 *
      (star z - star w) ^ 2) * h8
  simp_rw [hexp, integral_const_mul] at hinv
  have hci (a b c d : ℕ) : Integrable (fun U : Matrix.unitaryGroup (Fin N) ℂ =>
      ((U : Matrix (Fin N) (Fin N) ℂ) r j₁) ^ a *
      ((U : Matrix (Fin N) (Fin N) ℂ) r j₂) ^ b *
      (star ((U : Matrix (Fin N) (Fin N) ℂ) r j₁)) ^ c *
      (star ((U : Matrix (Fin N) (Fin N) ℂ) r j₂)) ^ d) (unitaryHaar N) :=
    continuous_integrable_haar ((((continuous_uEntry r j₁).pow a).mul
      ((continuous_uEntry r j₂).pow b)).mul ((continuous_uEntry r j₁).star.pow c) |>.mul
        ((continuous_uEntry r j₂).star.pow d))
  have hzero (a b c d : ℕ) (ha : a ≤ 4) (hb : b ≤ 4) (hc : c ≤ 4) (hd : d ≤ 4)
      (h : a ≠ c ∨ b ≠ d) :
      ∫ U : Matrix.unitaryGroup (Fin N) ℂ,
        ((U : Matrix (Fin N) (Fin N) ℂ) r j₁) ^ a *
        ((U : Matrix (Fin N) (Fin N) ℂ) r j₂) ^ b *
        (star ((U : Matrix (Fin N) (Fin N) ℂ) r j₁)) ^ c *
        (star ((U : Matrix (Fin N) (Fin N) ℂ) r j₂)) ^ d ∂(unitaryHaar N) = 0 :=
    integral_rowMonomial_eq_zero hj ha hb hc hd h
  let f1 (U : Matrix.unitaryGroup (Fin N) ℂ) : ℂ :=
    (-2 : ℂ) * (((U : Matrix (Fin N) (Fin N) ℂ) r j₁) ^ 4 *
      (star ((U : Matrix (Fin N) (Fin N) ℂ) r j₁)) ^ 2 *
      (star ((U : Matrix (Fin N) (Fin N) ℂ) r j₂)) ^ 2)
  let f2 (U : Matrix.unitaryGroup (Fin N) ℂ) : ℂ :=
    ((U : Matrix (Fin N) (Fin N) ℂ) r j₁) ^ 4 *
      (star ((U : Matrix (Fin N) (Fin N) ℂ) r j₂)) ^ 4
  let f3 (U : Matrix.unitaryGroup (Fin N) ℂ) : ℂ :=
    (-2 : ℂ) * (((U : Matrix (Fin N) (Fin N) ℂ) r j₁) ^ 2 *
      ((U : Matrix (Fin N) (Fin N) ℂ) r j₂) ^ 2 *
      (star ((U : Matrix (Fin N) (Fin N) ℂ) r j₁)) ^ 4)
  let f4 (U : Matrix.unitaryGroup (Fin N) ℂ) : ℂ :=
    (-2 : ℂ) * (((U : Matrix (Fin N) (Fin N) ℂ) r j₁) ^ 2 *
      ((U : Matrix (Fin N) (Fin N) ℂ) r j₂) ^ 2 *
      (star ((U : Matrix (Fin N) (Fin N) ℂ) r j₂)) ^ 4)
  let f5 (U : Matrix.unitaryGroup (Fin N) ℂ) : ℂ :=
    ((U : Matrix (Fin N) (Fin N) ℂ) r j₂) ^ 4 *
      (star ((U : Matrix (Fin N) (Fin N) ℂ) r j₁)) ^ 4
  let f6 (U : Matrix.unitaryGroup (Fin N) ℂ) : ℂ :=
    (-2 : ℂ) * (((U : Matrix (Fin N) (Fin N) ℂ) r j₂) ^ 4 *
      (star ((U : Matrix (Fin N) (Fin N) ℂ) r j₁)) ^ 2 *
      (star ((U : Matrix (Fin N) (Fin N) ℂ) r j₂)) ^ 2)
  have hi1 : Integrable f1 (unitaryHaar N) :=
    continuous_integrable_haar (continuous_const.mul ((((continuous_uEntry r j₁).pow 4).mul
      ((continuous_uEntry r j₁).star.pow 2)).mul ((continuous_uEntry r j₂).star.pow 2)))
  have hi2 : Integrable f2 (unitaryHaar N) :=
    continuous_integrable_haar (((continuous_uEntry r j₁).pow 4).mul
      ((continuous_uEntry r j₂).star.pow 4))
  have hi3 : Integrable f3 (unitaryHaar N) :=
    continuous_integrable_haar (continuous_const.mul ((((continuous_uEntry r j₁).pow 2).mul
      ((continuous_uEntry r j₂).pow 2)).mul ((continuous_uEntry r j₁).star.pow 4)))
  have hi4 : Integrable f4 (unitaryHaar N) :=
    continuous_integrable_haar (continuous_const.mul ((((continuous_uEntry r j₁).pow 2).mul
      ((continuous_uEntry r j₂).pow 2)).mul ((continuous_uEntry r j₂).star.pow 4)))
  have hi5 : Integrable f5 (unitaryHaar N) :=
    continuous_integrable_haar (((continuous_uEntry r j₂).pow 4).mul
      ((continuous_uEntry r j₁).star.pow 4))
  have hi6 : Integrable f6 (unitaryHaar N) :=
    continuous_integrable_haar (continuous_const.mul ((((continuous_uEntry r j₂).pow 4).mul
      ((continuous_uEntry r j₁).star.pow 2)).mul ((continuous_uEntry r j₂).star.pow 2)))
  have int_add (p q : Matrix.unitaryGroup (Fin N) ℂ → ℂ)
      (hp : Integrable p (unitaryHaar N)) (hq : Integrable q (unitaryHaar N)) :
      Integrable (fun U => p U + q U) (unitaryHaar N) := hp.add hq
  have hvan_int :
      Integrable (fun U => f1 U + f2 U + f3 U + f4 U + f5 U + f6 U) (unitaryHaar N) :=
    int_add _ f6
      (int_add _ f5 (int_add _ f4 (int_add _ f3 (int_add f1 f2 hi1 hi2) hi3) hi4) hi5) hi6
  have hvan : ∫ U, (f1 U + f2 U + f3 U + f4 U + f5 U + f6 U) ∂(unitaryHaar N) = 0 := by
    have ht1 : ∫ U, f1 U ∂(unitaryHaar N) = 0 := by
      dsimp only [f1]; rw [integral_const_mul]; simpa using congrArg ((-2 : ℂ) * ·)
        (hzero 4 0 2 2 (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega)))
    have ht2 : ∫ U, f2 U ∂(unitaryHaar N) = 0 := by
      simpa [f2] using hzero 4 0 0 4 (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega))
    have ht3 : ∫ U, f3 U ∂(unitaryHaar N) = 0 := by
      dsimp only [f3]; rw [integral_const_mul]; simpa using congrArg ((-2 : ℂ) * ·)
        (hzero 2 2 4 0 (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega)))
    have ht4 : ∫ U, f4 U ∂(unitaryHaar N) = 0 := by
      dsimp only [f4]; rw [integral_const_mul]; simpa using congrArg ((-2 : ℂ) * ·)
        (hzero 2 2 0 4 (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega)))
    have ht5 : ∫ U, f5 U ∂(unitaryHaar N) = 0 := by
      simpa [f5] using hzero 0 4 4 0 (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega))
    have ht6 : ∫ U, f6 U ∂(unitaryHaar N) = 0 := by
      dsimp only [f6]; rw [integral_const_mul]; simpa using congrArg ((-2 : ℂ) * ·)
        (hzero 0 4 2 2 (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega)))
    have hadd (p q : Matrix.unitaryGroup (Fin N) ℂ → ℂ)
        (hp : Integrable p (unitaryHaar N)) (hq : Integrable q (unitaryHaar N)) :
        ∫ U, (p U + q U) ∂(unitaryHaar N) =
          (∫ U, p U ∂(unitaryHaar N)) + ∫ U, q U ∂(unitaryHaar N) :=
      integral_add hp hq
    rw [hadd _ f6
        (int_add _ f5 (int_add _ f4 (int_add _ f3 (int_add f1 f2 hi1 hi2) hi3) hi4) hi5) hi6,
      hadd _ f5 (int_add _ f4 (int_add _ f3 (int_add f1 f2 hi1 hi2) hi3) hi4) hi5,
      hadd _ f4 (int_add _ f3 (int_add f1 f2 hi1 hi2) hi3) hi4,
      hadd _ f3 (int_add f1 f2 hi1 hi2) hi3,
      hadd f1 f2 hi1 hi2, ht1, ht2, ht3, ht4, ht5, ht6]
    ring
  let g1 (U : Matrix.unitaryGroup (Fin N) ℂ) : ℂ :=
    ((U : Matrix (Fin N) (Fin N) ℂ) r j₁) ^ 4 * (star ((U : Matrix (Fin N) (Fin N) ℂ) r j₁)) ^ 4
  let g2 (U : Matrix.unitaryGroup (Fin N) ℂ) : ℂ :=
    4 * (((U : Matrix (Fin N) (Fin N) ℂ) r j₁) ^ 2 *
      ((U : Matrix (Fin N) (Fin N) ℂ) r j₂) ^ 2 *
      (star ((U : Matrix (Fin N) (Fin N) ℂ) r j₁)) ^ 2 *
      (star ((U : Matrix (Fin N) (Fin N) ℂ) r j₂)) ^ 2)
  let g3 (U : Matrix.unitaryGroup (Fin N) ℂ) : ℂ :=
    ((U : Matrix (Fin N) (Fin N) ℂ) r j₂) ^ 4 * (star ((U : Matrix (Fin N) (Fin N) ℂ) r j₂)) ^ 4
  have ha1 : Integrable g1 (unitaryHaar N) :=
    continuous_integrable_haar (((continuous_uEntry r j₁).pow 4).mul
      ((continuous_uEntry r j₁).star.pow 4))
  have ha2 : Integrable g2 (unitaryHaar N) := (hci 2 2 2 2).const_mul 4
  have ha3 : Integrable g3 (unitaryHaar N) :=
    continuous_integrable_haar (((continuous_uEntry r j₂).pow 4).mul
      ((continuous_uEntry r j₂).star.pow 4))
  have hkeep_int : Integrable (fun U => g1 U + g2 U + g3 U) (unitaryHaar N) :=
    int_add _ g3 (int_add g1 g2 ha1 ha2) ha3
  have hkeep : ∫ U, (g1 U + g2 U + g3 U) ∂(unitaryHaar N) =
      2 * (rowNormMoment 4 0 r j₁ j₂ : ℂ) + 4 * (rowNormMoment 2 2 r j₁ j₂ : ℂ) := by
    have hadd (p q : Matrix.unitaryGroup (Fin N) ℂ → ℂ)
        (hp : Integrable p (unitaryHaar N)) (hq : Integrable q (unitaryHaar N)) :
        ∫ U, (p U + q U) ∂(unitaryHaar N) =
          (∫ U, p U ∂(unitaryHaar N)) + ∫ U, q U ∂(unitaryHaar N) :=
      integral_add hp hq
    rw [hadd _ g3 (int_add g1 g2 ha1 ha2) ha3, hadd g1 g2 ha1 ha2]
    have h40 : ∫ U, g1 U ∂(unitaryHaar N) = (rowNormMoment 4 0 r j₁ j₂ : ℂ) := by
      dsimp only [g1]; rw [rowNormMoment_cast]; simp
    have h04 : ∫ U, g3 U ∂(unitaryHaar N) = (rowNormMoment 4 0 r j₁ j₂ : ℂ) := by
      dsimp only [g3]; rw [rowNormMoment_symm 4 0 hj, rowNormMoment_cast]; simp
    have h22' : ∫ U, g2 U ∂(unitaryHaar N) = 4 * (rowNormMoment 2 2 r j₁ j₂ : ℂ) := by
      dsimp only [g2]; rw [integral_const_mul, ← rowNormMoment_cast]
    rw [h40, h04, h22']; ring
  have hint_all :
      ∫ U, ((g1 U + g2 U + g3 U) + (f1 U + f2 U + f3 U + f4 U + f5 U + f6 U)) ∂(unitaryHaar N) =
        2 * (rowNormMoment 4 0 r j₁ j₂ : ℂ) + 4 * (rowNormMoment 2 2 r j₁ j₂ : ℂ) := by
    rw [integral_add hkeep_int hvan_int, hkeep, hvan, add_zero]
  change (1 / 16 : ℂ) *
      (∫ U, ((g1 U + g2 U + g3 U) + (f1 U + f2 U + f3 U + f4 U + f5 U + f6 U)) ∂(unitaryHaar N)) =
      _ at hinv
  rw [hint_all, ← rowNormMoment_cast] at hinv
  have hC : (rowNormMoment 4 0 r j₁ j₂ : ℂ) = 6 * (rowNormMoment 2 2 r j₁ j₂ : ℂ) := by
    linear_combination 8 * hinv
  exact_mod_cast hC

/-- **Exact degree-4 and degree-8 single-row Haar moments on `U(N)` (`N ≥ 2`)**. -/
theorem haar_rowNormMoment_values {N : ℕ} (hN : 2 ≤ N) {r j₁ j₂ : Fin N} (hj : j₁ ≠ j₂) :
    rowNormMoment 2 0 r j₁ j₂ = 2 / ((N : ℝ) * ((N : ℝ) + 1)) ∧
    rowNormMoment 1 1 r j₁ j₂ = 1 / ((N : ℝ) * ((N : ℝ) + 1)) ∧
    rowNormMoment 4 0 r j₁ j₂ =
      24 / ((N : ℝ) * ((N : ℝ) + 1) * ((N : ℝ) + 2) * ((N : ℝ) + 3)) ∧
    rowNormMoment 3 1 r j₁ j₂ =
      6 / ((N : ℝ) * ((N : ℝ) + 1) * ((N : ℝ) + 2) * ((N : ℝ) + 3)) ∧
    rowNormMoment 2 2 r j₁ j₂ =
      4 / ((N : ℝ) * ((N : ℝ) + 1) * ((N : ℝ) + 2) * ((N : ℝ) + 3)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have h10 := rowNormMoment_one_zero hN (r := r) hj
  -- Degree 4 (`d = 2`):
  have hd2 := hadamard_sum_pow_rel (N := N) (r := r) hj (d := 2) (by omega)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at hd2
  norm_num [Nat.choose] at hd2
  rw [rowNormMoment_symm 0 2 hj] at hd2
  have hm20_eq : rowNormMoment 2 0 r j₁ j₂ = 2 * rowNormMoment 1 1 r j₁ j₂ := by linarith
  have hs1 := rowNormMoment_sum_step 1 (r := r) hj
  rw [hm20_eq, h10] at hs1
  have hm11 : rowNormMoment 1 1 r j₁ j₂ = 1 / ((N : ℝ) * ((N : ℝ) + 1)) := by
    have hmul : ((N : ℝ) * ((N : ℝ) + 1)) * rowNormMoment 1 1 r j₁ j₂ = 1 := by
      have : ((N : ℝ) + 1) * rowNormMoment 1 1 r j₁ j₂ = 1 / (N : ℝ) := by linarith
      field_simp [hNpos.ne'] at this ⊢; linarith
    rw [eq_div_iff (by positivity)]; linarith
  have hm20 : rowNormMoment 2 0 r j₁ j₂ = 2 / ((N : ℝ) * ((N : ℝ) + 1)) := by
    rw [hm20_eq, hm11]; ring
  -- Degree 6 (`d = 3`):
  have hd3 := hadamard_sum_pow_rel (N := N) (r := r) hj (d := 3) (by omega)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at hd3
  norm_num [Nat.choose] at hd3
  rw [rowNormMoment_symm 0 3 hj, rowNormMoment_symm 1 2 hj] at hd3
  have hm30_eq : rowNormMoment 3 0 r j₁ j₂ = 3 * rowNormMoment 2 1 r j₁ j₂ := by linarith
  have hs2 := rowNormMoment_sum_step 2 (r := r) hj
  rw [hm30_eq, hm20] at hs2
  have hm21 : rowNormMoment 2 1 r j₁ j₂ = 2 / ((N : ℝ) * ((N : ℝ) + 1) * ((N : ℝ) + 2)) := by
    have : ((N : ℝ) + 2) * rowNormMoment 2 1 r j₁ j₂ = 2 / ((N : ℝ) * ((N : ℝ) + 1)) := by
      linarith
    rw [eq_div_iff (by positivity)]
    have hmul := congrArg (fun x : ℝ => (N : ℝ) * ((N : ℝ) + 1) * x) this
    field_simp [hNpos.ne', (show (N : ℝ) + 1 ≠ 0 by positivity)] at hmul
    linarith
  have hm30 : rowNormMoment 3 0 r j₁ j₂ = 6 / ((N : ℝ) * ((N : ℝ) + 1) * ((N : ℝ) + 2)) := by
    rw [hm30_eq, hm21]; ring
  -- Degree 8 (`d = 4`):
  have hd4 := hadamard_sum_pow_rel (N := N) (r := r) hj (d := 4) (by omega)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at hd4
  norm_num [Nat.choose] at hd4
  rw [rowNormMoment_symm 0 4 hj, rowNormMoment_symm 1 3 hj] at hd4
  have h6 := rowNormMoment_four_zero_eq_six_two_two (r := r) hj
  have hm31_eq : rowNormMoment 3 1 r j₁ j₂ = (3 / 2 : ℝ) * rowNormMoment 2 2 r j₁ j₂ := by
    linarith
  have hs3 := rowNormMoment_sum_step 3 (r := r) hj
  rw [h6, hm31_eq, hm30] at hs3
  have hm22 : rowNormMoment 2 2 r j₁ j₂ =
      4 / ((N : ℝ) * ((N : ℝ) + 1) * ((N : ℝ) + 2) * ((N : ℝ) + 3)) := by
    have : (3 / 2 : ℝ) * ((N : ℝ) + 3) * rowNormMoment 2 2 r j₁ j₂ =
        6 / ((N : ℝ) * ((N : ℝ) + 1) * ((N : ℝ) + 2)) := by linarith
    rw [eq_div_iff (by positivity)]
    have hmul := congrArg (fun x : ℝ => (N : ℝ) * ((N : ℝ) + 1) * ((N : ℝ) + 2) * x) this
    field_simp [hNpos.ne', (show (N : ℝ) + 1 ≠ 0 by positivity),
      (show (N : ℝ) + 2 ≠ 0 by positivity)] at hmul
    linarith
  have hm31 : rowNormMoment 3 1 r j₁ j₂ =
      6 / ((N : ℝ) * ((N : ℝ) + 1) * ((N : ℝ) + 2) * ((N : ℝ) + 3)) := by
    rw [hm31_eq, hm22]; ring
  have hm40 : rowNormMoment 4 0 r j₁ j₂ =
      24 / ((N : ℝ) * ((N : ℝ) + 1) * ((N : ℝ) + 2) * ((N : ℝ) + 3)) := by
    rw [h6, hm22]; ring
  exact ⟨hm20, hm11, hm40, hm31, hm22⟩

end FourthMomentHaar

/-! ### Elementary 2-Step Cauchy–Schwarz Bound and Radhakrishnan–Rötteler–Sen Theorem -/

section RadhakrishnanTheorem

/-- Two-step Cauchy–Schwarz moment inequality for Bochner integrals on a probability space:
`(E[f²])³ ≤ (E[|f|])² * E[f⁴]`. -/
private theorem integral_sq_cube_le_sq_abs_mul_pow_four {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (f : Ω → ℝ)
    (h1 : Integrable (fun ω => |f ω|) μ)
    (h2 : Integrable (fun ω => f ω ^ 2) μ)
    (h3 : Integrable (fun ω => |f ω| ^ 3) μ)
    (h4 : Integrable (fun ω => f ω ^ 4) μ) :
    (∫ ω, f ω ^ 2 ∂μ) ^ 3 ≤ (∫ ω, |f ω| ∂μ) ^ 2 * (∫ ω, f ω ^ 4 ∂μ) := by
  have hcs (g h : Ω → ℝ) (hgg : Integrable (fun ω => g ω ^ 2) μ)
      (hgh : Integrable (fun ω => g ω * h ω) μ) (hhh : Integrable (fun ω => h ω ^ 2) μ) :
      (∫ ω, g ω * h ω ∂μ) ^ 2 ≤ (∫ ω, g ω ^ 2 ∂μ) * (∫ ω, h ω ^ 2 ∂μ) := by
    have hquad (t : ℝ) : 0 ≤ t ^ 2 * (∫ ω, g ω ^ 2 ∂μ) - 2 * t * (∫ ω, g ω * h ω ∂μ) +
        (∫ ω, h ω ^ 2 ∂μ) := by
      have hnn : 0 ≤ ∫ ω, (t * g ω - h ω) ^ 2 ∂μ :=
        integral_nonneg fun ω => sq_nonneg _
      have hexp : (fun ω => (t * g ω - h ω) ^ 2) =
          fun ω => t ^ 2 * g ω ^ 2 - (2 * t) * (g ω * h ω) + h ω ^ 2 := by
        funext ω; ring
      have h1i : Integrable (fun ω => t ^ 2 * g ω ^ 2) μ := hgg.const_mul (t ^ 2)
      have h2i : Integrable (fun ω => (2 * t) * (g ω * h ω)) μ := hgh.const_mul (2 * t)
      have h12i : Integrable (fun ω => t ^ 2 * g ω ^ 2 - (2 * t) * (g ω * h ω)) μ := h1i.sub h2i
      rw [hexp, integral_add h12i hhh, integral_sub h1i h2i, integral_const_mul,
        integral_const_mul] at hnn
      exact hnn
    set A := ∫ ω, g ω ^ 2 ∂μ
    set B := ∫ ω, g ω * h ω ∂μ
    set C := ∫ ω, h ω ^ 2 ∂μ
    have hA : 0 ≤ A := integral_nonneg fun _ => sq_nonneg _
    by_cases hA0 : A = 0
    · have hB0 : B = 0 := by
        by_contra hB
        have h1 := hquad (C / (2 * B) + 1)
        have h2 := hquad (C / (2 * B) - 1)
        rw [hA0, mul_zero, zero_sub] at h1 h2
        have h1' : 2 * B * (C / (2 * B) + 1) ≤ C := by linarith
        have h2' : 2 * B * (C / (2 * B) - 1) ≤ C := by linarith
        have hdiv : 2 * B * (C / (2 * B)) = C :=
          mul_div_cancel₀ C (mul_ne_zero two_ne_zero hB)
        have h2B1 : 2 * B ≤ 0 := by
          have : 2 * B * (C / (2 * B) + 1) = C + 2 * B := by linear_combination hdiv
          linarith
        have h2B2 : -2 * B ≤ 0 := by
          have : 2 * B * (C / (2 * B) - 1) = C - 2 * B := by linear_combination hdiv
          linarith
        exact hB (by linarith)
      rw [hB0, hA0]; simp
    · have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
      have hq := hquad (B / A)
      have hmul := mul_nonneg hApos.le hq
      have halg : A * ((B / A) ^ 2 * A - 2 * (B / A) * B + C) = A * C - B ^ 2 := by
        field_simp [hApos.ne']; ring
      linarith
  have hstep1 : (∫ ω, f ω ^ 2 ∂μ) ^ 2 ≤ (∫ ω, |f ω| ∂μ) * (∫ ω, |f ω| ^ 3 ∂μ) := by
    have hmul : (fun ω => Real.sqrt |f ω| * Real.sqrt (|f ω| ^ 3)) = fun ω => f ω ^ 2 := by
      funext ω
      rw [← Real.sqrt_mul (abs_nonneg _), show |f ω| * |f ω| ^ 3 = (f ω ^ 2) ^ 2 by
        rw [show (f ω ^ 2) ^ 2 = (|f ω| ^ 2) ^ 2 by rw [sq_abs]]; ring,
        Real.sqrt_sq (sq_nonneg _)]
    have hg2 : (fun ω => Real.sqrt |f ω| ^ 2) = fun ω => |f ω| := by
      funext ω; exact Real.sq_sqrt (abs_nonneg _)
    have hh2 : (fun ω => Real.sqrt (|f ω| ^ 3) ^ 2) = fun ω => |f ω| ^ 3 := by
      funext ω; exact Real.sq_sqrt (pow_nonneg (abs_nonneg _) 3)
    have h := hcs (fun ω => Real.sqrt |f ω|) (fun ω => Real.sqrt (|f ω| ^ 3))
      (hg2 ▸ h1) (hmul ▸ h2) (hh2 ▸ h3)
    simpa only [hmul, hg2, hh2] using h
  have hstep2 : (∫ ω, |f ω| ^ 3 ∂μ) ^ 2 ≤ (∫ ω, f ω ^ 2 ∂μ) * (∫ ω, f ω ^ 4 ∂μ) := by
    have hmul : (fun ω => |f ω| * f ω ^ 2) = fun ω => |f ω| ^ 3 := by
      funext ω; rw [← sq_abs (f ω)]; ring
    have hg2 : (fun ω => |f ω| ^ 2) = fun ω => f ω ^ 2 := by funext ω; exact sq_abs _
    have hh2 : (fun ω => (f ω ^ 2) ^ 2) = fun ω => f ω ^ 4 := by funext ω; ring
    have h := hcs (fun ω => |f ω|) (fun ω => f ω ^ 2) (hg2 ▸ h2) (hmul ▸ h3) (hh2 ▸ h4)
    simpa only [hmul, hg2, hh2] using h
  set E1 := ∫ ω, |f ω| ∂μ
  set E2 := ∫ ω, f ω ^ 2 ∂μ
  set E3 := ∫ ω, |f ω| ^ 3 ∂μ
  set E4 := ∫ ω, f ω ^ 4 ∂μ
  have hE1 : 0 ≤ E1 := integral_nonneg fun _ => abs_nonneg _
  have hE2 : 0 ≤ E2 := integral_nonneg fun _ => sq_nonneg _
  have hE4 : 0 ≤ E4 := integral_nonneg fun _ => by positivity
  by_cases hE2_0 : E2 = 0
  · rw [hE2_0, zero_pow (by norm_num)]; exact mul_nonneg (sq_nonneg _) hE4
  · have hE2_pos : 0 < E2 := lt_of_le_of_ne hE2 (Ne.symm hE2_0)
    have h4pow : E2 ^ 4 ≤ E1 ^ 2 * E2 * E4 := by
      calc E2 ^ 4 = (E2 ^ 2) ^ 2 := by ring
        _ ≤ (E1 * E3) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hstep1 2
        _ = E1 ^ 2 * E3 ^ 2 := by ring
        _ ≤ E1 ^ 2 * (E2 * E4) := mul_le_mul_of_nonneg_left hstep2 (sq_nonneg _)
        _ = E1 ^ 2 * E2 * E4 := by ring
    nlinarith

/-- Extend two orthonormal vectors `ψ₁, ψ₂ ∈ ℂ^N` to a unitary matrix `W ∈ U(N)` whose first two
columns are `ψ₁` and `ψ₂`. -/
theorem exists_unitary_cols_eq {N : ℕ} (hN : 2 ≤ N)
    (ψ₁ ψ₂ : EuclideanSpace ℂ (Fin N)) (h₁ : ‖ψ₁‖ = 1) (h₂ : ‖ψ₂‖ = 1)
    (horth : inner ℂ ψ₁ ψ₂ = 0) :
    ∃ W : Matrix.unitaryGroup (Fin N) ℂ,
      (∀ i : Fin N, (W : Matrix (Fin N) (Fin N) ℂ) i ⟨0, by omega⟩ = ψ₁.ofLp i) ∧
      (∀ i : Fin N, (W : Matrix (Fin N) (Fin N) ℂ) i ⟨1, by omega⟩ = ψ₂.ofLp i) := by
  let S : Submodule ℂ (EuclideanSpace ℂ (Fin N)) := Submodule.span ℂ {ψ₁, ψ₂}
  have horth' : inner ℂ ψ₂ ψ₁ = 0 := by rw [← inner_conj_symm, horth, map_zero]
  have horth2 : Orthonormal ℂ (fun k : Fin 2 => if k.val = 0 then ψ₁ else ψ₂) := by
    refine orthonormal_iff_ite.mpr fun i j => ?_
    fin_cases i <;> fin_cases j
    · simp [h₁]
    · simpa using horth
    · simpa using horth'
    · simp [h₂]
  have hlin : LinearIndependent ℂ (fun k : Fin 2 => if k.val = 0 then ψ₁ else ψ₂) :=
    horth2.linearIndependent
  have hS_eq :
      Submodule.span ℂ (Set.range (fun k : Fin 2 => if k.val = 0 then ψ₁ else ψ₂)) = S := by
    congr 1; ext x
    simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨k, rfl⟩; fin_cases k <;> simp
    · rintro (rfl | rfl)
      · exact ⟨⟨0, by omega⟩, rfl⟩
      · exact ⟨⟨1, by omega⟩, rfl⟩
  have hfinS : Module.finrank ℂ S = 2 := by
    rw [← hS_eq, finrank_span_eq_card hlin, Fintype.card_fin]
  have hfinO : Module.finrank ℂ Sᗮ = N - 2 := by
    have hadd := Submodule.finrank_add_finrank_orthogonal S
    rw [finrank_euclideanSpace_fin, hfinS] at hadd; omega
  let bO : OrthonormalBasis (Fin (N - 2)) ℂ Sᗮ := stdOrthonormalBasis ℂ Sᗮ |>.reindex
    (Fintype.equivFinOfCardEq (by simp [hfinO]))
  let colVec : Fin N → EuclideanSpace ℂ (Fin N) := fun j =>
    if h0 : j.val = 0 then ψ₁
    else if h1 : j.val = 1 then ψ₂
    else (bO ⟨j.val - 2, by have := j.isLt; omega⟩).1
  have hcol_orth : Orthonormal ℂ colVec := by
    refine orthonormal_iff_ite.mpr fun i j => ?_
    have hmem1 : ψ₁ ∈ S := Submodule.subset_span (Set.mem_insert _ _)
    have hmem2 : ψ₂ ∈ S := Submodule.subset_span (Set.mem_insert_of_mem _ rfl)
    dsimp only [colVec]
    by_cases hi0 : i.val = 0
    · by_cases hj0 : j.val = 0
      · have hij : i = j := Fin.ext (by omega)
        simp [hj0, hij, h₁]
      · by_cases hj1 : j.val = 1
        · have hij : i ≠ j := fun h => by rw [h] at hi0; omega
          simp [hi0, hj1, hij, horth]
        · have hij : i ≠ j := fun h => by rw [h] at hi0; omega
          rw [dite_eq_left hi0, dite_eq_right hj0, dite_eq_right hj1, ite_eq_right hij]
          exact Submodule.inner_right_of_mem_orthogonal hmem1 (bO _).2
    · by_cases hi1 : i.val = 1
      · by_cases hj0 : j.val = 0
        · have hij : i ≠ j := fun h => by rw [h] at hi1; omega
          simp [hi1, hj0, hij, horth']
        · by_cases hj1 : j.val = 1
          · have hij : i = j := Fin.ext (by omega)
            simp [hj1, hij, h₂]
          · have hij : i ≠ j := fun h => by rw [h] at hi1; omega
            rw [dite_eq_right hi0, dite_eq_left hi1, dite_eq_right hj0, dite_eq_right hj1,
              ite_eq_right hij]
            exact Submodule.inner_right_of_mem_orthogonal hmem2 (bO _).2
      · by_cases hj0 : j.val = 0
        · have hij : i ≠ j := fun h => by rw [h] at hi0; exact hi0 hj0
          rw [dite_eq_right hi0, dite_eq_right hi1, dite_eq_left hj0, ite_eq_right hij,
            ← inner_conj_symm, Submodule.inner_right_of_mem_orthogonal hmem1 (bO _).2, map_zero]
        · by_cases hj1 : j.val = 1
          · have hij : i ≠ j := fun h => by rw [h] at hi1; exact hi1 hj1
            rw [dite_eq_right hi0, dite_eq_right hi1, dite_eq_right hj0, dite_eq_left hj1,
              ite_eq_right hij, ← inner_conj_symm,
              Submodule.inner_right_of_mem_orthogonal hmem2 (bO _).2, map_zero]
          · rw [dite_eq_right hi0, dite_eq_right hi1, dite_eq_right hj0, dite_eq_right hj1]
            have h1 := orthonormal_iff_ite.mp bO.orthonormal
              ⟨i.val - 2, by have := i.isLt; omega⟩ ⟨j.val - 2, by have := j.isLt; omega⟩
            have heq : (⟨i.val - 2, by have := i.isLt; omega⟩ : Fin (N - 2)) =
                ⟨j.val - 2, by have := j.isLt; omega⟩ ↔ i = j := by
              simp [Fin.ext_iff]; omega
            simpa [heq] using h1
  let Wmat : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun i j => (colVec j).ofLp i
  have hW_mem : Wmat ∈ Matrix.unitaryGroup (Fin N) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    ext a b
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hinner := orthonormal_iff_ite.mp hcol_orth a b
    rw [EuclideanSpace.inner_eq_star_dotProduct] at hinner
    simp only [dotProduct, Pi.star_apply, Matrix.star_apply, Wmat, Matrix.of_apply] at hinner ⊢
    have hcomm : (∑ i : Fin N, star ((colVec a).ofLp i) * (colVec b).ofLp i) =
        ∑ i : Fin N, (colVec b).ofLp i * star ((colVec a).ofLp i) :=
      Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [hcomm]
    exact hinner
  exact ⟨⟨Wmat, hW_mem⟩, fun i => by simp [Wmat, colVec], fun i => by simp [Wmat, colVec]⟩

/-- **Theorem (`radhakrishnan2005prb`, `unique_qma.tex:1147-1151`)**: for any `N ≥ 2` and any two
orthogonal unit quantum states `ψ₁, ψ₂ ∈ ℂ^N`, measuring in a Haar-random orthonormal basis
produces output distributions with expected `ℓ₁` distance at least `√(1 / 3) = Ω(1)`. -/
theorem radhakrishnan_haar_basis_tvd {N : ℕ} (hN : 2 ≤ N)
    (ψ₁ ψ₂ : EuclideanSpace ℂ (Fin N)) (h₁ : ‖ψ₁‖ = 1) (h₂ : ‖ψ₂‖ = 1)
    (horth : inner ℂ ψ₁ ψ₂ = 0) :
    Real.sqrt (1 / 3) ≤
      ∫ U : Matrix.unitaryGroup (Fin N) ℂ,
        (∑ r : Fin N,
          |‖((U : Matrix (Fin N) (Fin N) ℂ).mulVec ψ₁.ofLp) r‖ ^ 2 -
           ‖((U : Matrix (Fin N) (Fin N) ℂ).mulVec ψ₂.ofLp) r‖ ^ 2|) ∂(unitaryHaar N) := by
  obtain ⟨W, hW0, hW1⟩ := exists_unitary_cols_eq hN ψ₁ ψ₂ h₁ h₂ horth
  let j₀ : Fin N := ⟨0, by omega⟩
  let j₁ : Fin N := ⟨1, by omega⟩
  have hj : j₀ ≠ j₁ := by simp [j₀, j₁, Fin.ext_iff]
  have hrot (U : Matrix.unitaryGroup (Fin N) ℂ) (r : Fin N) :
      ((U : Matrix (Fin N) (Fin N) ℂ).mulVec ψ₁.ofLp) r =
        ((U * W : Matrix.unitaryGroup (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) r j₀ ∧
      ((U : Matrix (Fin N) (Fin N) ℂ).mulVec ψ₂.ofLp) r =
        ((U * W : Matrix.unitaryGroup (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) r j₁ := by
    constructor
    · change ∑ k : Fin N, (U : Matrix _ _ ℂ) r k * _ = ∑ k : Fin N, (U : Matrix _ _ ℂ) r k * _
      refine Finset.sum_congr rfl fun k _ => by rw [hW0]
    · change ∑ k : Fin N, (U : Matrix _ _ ℂ) r k * _ = ∑ k : Fin N, (U : Matrix _ _ ℂ) r k * _
      refine Finset.sum_congr rfl fun k _ => by rw [hW1]
  have hshift :
      (∫ U : Matrix.unitaryGroup (Fin N) ℂ,
        (∑ r : Fin N,
          |‖((U : Matrix (Fin N) (Fin N) ℂ).mulVec ψ₁.ofLp) r‖ ^ 2 -
           ‖((U : Matrix (Fin N) (Fin N) ℂ).mulVec ψ₂.ofLp) r‖ ^ 2|) ∂(unitaryHaar N)) =
      ∑ r : Fin N, ∫ U : Matrix.unitaryGroup (Fin N) ℂ,
        |‖(U : Matrix (Fin N) (Fin N) ℂ) r j₀‖ ^ 2 -
         ‖(U : Matrix (Fin N) (Fin N) ℂ) r j₁‖ ^ 2| ∂(unitaryHaar N) := by
    have h1 := integral_unitaryHaar_mul_right N W
      (fun U => ∑ r : Fin N, |‖(U : Matrix (Fin N) (Fin N) ℂ) r j₀‖ ^ 2 -
        ‖(U : Matrix (Fin N) (Fin N) ℂ) r j₁‖ ^ 2|)
    have heq : (∫ U : Matrix.unitaryGroup (Fin N) ℂ,
        (∑ r : Fin N,
          |‖((U : Matrix (Fin N) (Fin N) ℂ).mulVec ψ₁.ofLp) r‖ ^ 2 -
           ‖((U : Matrix (Fin N) (Fin N) ℂ).mulVec ψ₂.ofLp) r‖ ^ 2|) ∂(unitaryHaar N)) =
        ∫ U : Matrix.unitaryGroup (Fin N) ℂ,
          (∑ r : Fin N, |‖(U : Matrix (Fin N) (Fin N) ℂ) r j₀‖ ^ 2 -
            ‖(U : Matrix (Fin N) (Fin N) ℂ) r j₁‖ ^ 2|) ∂(unitaryHaar N) := by
      rw [← h1]
      refine integral_congr_ae (ae_of_all _ fun U => Finset.sum_congr rfl fun r _ => ?_)
      rw [(hrot U r).1, (hrot U r).2]
    rw [heq]
    exact integral_finsetSum _ fun r _ => continuous_integrable_haar
      (((continuous_uEntry r j₀).norm.pow 2).sub ((continuous_uEntry r j₁).norm.pow 2)).abs
  rw [hshift]
  have hcoord (r : Fin N) :
      Real.sqrt (1 / 3) / (N : ℝ) ≤
        ∫ U : Matrix.unitaryGroup (Fin N) ℂ,
          |‖(U : Matrix (Fin N) (Fin N) ℂ) r j₀‖ ^ 2 -
           ‖(U : Matrix (Fin N) (Fin N) ℂ) r j₁‖ ^ 2| ∂(unitaryHaar N) := by
    let f : Matrix.unitaryGroup (Fin N) ℂ → ℝ := fun U =>
      ‖(U : Matrix (Fin N) (Fin N) ℂ) r j₀‖ ^ 2 - ‖(U : Matrix (Fin N) (Fin N) ℂ) r j₁‖ ^ 2
    have hf_cont : Continuous f :=
      ((continuous_uEntry r j₀).norm.pow 2).sub ((continuous_uEntry r j₁).norm.pow 2)
    have hcs := integral_sq_cube_le_sq_abs_mul_pow_four f
      (continuous_integrable_haar hf_cont.abs)
      (continuous_integrable_haar (hf_cont.pow 2))
      (continuous_integrable_haar (hf_cont.abs.pow 3))
      (continuous_integrable_haar (hf_cont.pow 4))
    obtain ⟨hm20, hm11, hm40, hm31, hm22⟩ := haar_rowNormMoment_values hN hj (r := r)
    have hmi (a b : ℕ) : Integrable (fun U : Matrix.unitaryGroup (Fin N) ℂ =>
        ‖(U : Matrix (Fin N) (Fin N) ℂ) r j₀‖ ^ a *
        ‖(U : Matrix (Fin N) (Fin N) ℂ) r j₁‖ ^ b) (unitaryHaar N) :=
      continuous_integrable_haar (((continuous_uEntry r j₀).norm.pow a).mul
        ((continuous_uEntry r j₁).norm.pow b))
    have int_addR (p q : Matrix.unitaryGroup (Fin N) ℂ → ℝ)
        (hp : Integrable p (unitaryHaar N)) (hq : Integrable q (unitaryHaar N)) :
        Integrable (fun U => p U + q U) (unitaryHaar N) := hp.add hq
    have int_subR (p q : Matrix.unitaryGroup (Fin N) ℂ → ℝ)
        (hp : Integrable p (unitaryHaar N)) (hq : Integrable q (unitaryHaar N)) :
        Integrable (fun U => p U - q U) (unitaryHaar N) := hp.sub hq
    have hadd (p q : Matrix.unitaryGroup (Fin N) ℂ → ℝ)
        (hp : Integrable p (unitaryHaar N)) (hq : Integrable q (unitaryHaar N)) :
        ∫ U, (p U + q U) ∂(unitaryHaar N) =
          (∫ U, p U ∂(unitaryHaar N)) + ∫ U, q U ∂(unitaryHaar N) :=
      integral_add hp hq
    have hsub' (p q : Matrix.unitaryGroup (Fin N) ℂ → ℝ)
        (hp : Integrable p (unitaryHaar N)) (hq : Integrable q (unitaryHaar N)) :
        ∫ U, (p U - q U) ∂(unitaryHaar N) =
          (∫ U, p U ∂(unitaryHaar N)) - ∫ U, q U ∂(unitaryHaar N) :=
      integral_sub hp hq
    have hE2 : ∫ U, f U ^ 2 ∂(unitaryHaar N) = 2 / ((N : ℝ) * ((N : ℝ) + 1)) := by
      let p1 (U : Matrix.unitaryGroup (Fin N) ℂ) : ℝ := ‖(U : Matrix (Fin N) (Fin N) ℂ) r j₀‖ ^ 4
      let p2 (U : Matrix.unitaryGroup (Fin N) ℂ) : ℝ :=
        2 * (‖(U : Matrix (Fin N) (Fin N) ℂ) r j₀‖ ^ 2 * ‖(U : Matrix (Fin N) (Fin N) ℂ) r j₁‖ ^ 2)
      let p3 (U : Matrix.unitaryGroup (Fin N) ℂ) : ℝ := ‖(U : Matrix (Fin N) (Fin N) ℂ) r j₁‖ ^ 4
      have hp1 : Integrable p1 (unitaryHaar N) :=
        continuous_integrable_haar ((continuous_uEntry r j₀).norm.pow 4)
      have hp2 : Integrable p2 (unitaryHaar N) := (hmi 2 2).const_mul 2
      have hp3 : Integrable p3 (unitaryHaar N) :=
        continuous_integrable_haar ((continuous_uEntry r j₁).norm.pow 4)
      have hexp : (fun U => f U ^ 2) = fun U => (p1 U - p2 U) + p3 U := by
        funext U; dsimp only [f, p1, p2, p3]; ring
      rw [hexp, hadd _ p3 (int_subR p1 p2 hp1 hp2) hp3, hsub' p1 p2 hp1 hp2]
      have h0 : ∫ U, p1 U ∂(unitaryHaar N) = rowNormMoment 2 0 r j₀ j₁ := by
        dsimp only [p1]; simp [rowNormMoment]
      have h1' : ∫ U, p3 U ∂(unitaryHaar N) = rowNormMoment 2 0 r j₀ j₁ := by
        dsimp only [p3]; rw [rowNormMoment_symm 2 0 hj]; simp [rowNormMoment]
      have h11' : ∫ U, p2 U ∂(unitaryHaar N) = 2 * rowNormMoment 1 1 r j₀ j₁ := by
        dsimp only [p2]; rw [integral_const_mul]; rfl
      rw [h0, h1', h11', hm20, hm11]; ring
    have hE4 : ∫ U, f U ^ 4 ∂(unitaryHaar N) =
        24 / ((N : ℝ) * ((N : ℝ) + 1) * ((N : ℝ) + 2) * ((N : ℝ) + 3)) := by
      let q1 (U : Matrix.unitaryGroup (Fin N) ℂ) : ℝ := ‖(U : Matrix (Fin N) (Fin N) ℂ) r j₀‖ ^ 8
      let q2 (U : Matrix.unitaryGroup (Fin N) ℂ) : ℝ := ‖(U : Matrix (Fin N) (Fin N) ℂ) r j₁‖ ^ 8
      let q3 (U : Matrix.unitaryGroup (Fin N) ℂ) : ℝ :=
        6 * (‖(U : Matrix (Fin N) (Fin N) ℂ) r j₀‖ ^ 4 * ‖(U : Matrix (Fin N) (Fin N) ℂ) r j₁‖ ^ 4)
      let q4 (U : Matrix.unitaryGroup (Fin N) ℂ) : ℝ :=
        4 * (‖(U : Matrix (Fin N) (Fin N) ℂ) r j₀‖ ^ 6 * ‖(U : Matrix (Fin N) (Fin N) ℂ) r j₁‖ ^ 2)
      let q5 (U : Matrix.unitaryGroup (Fin N) ℂ) : ℝ :=
        4 * (‖(U : Matrix (Fin N) (Fin N) ℂ) r j₀‖ ^ 2 * ‖(U : Matrix (Fin N) (Fin N) ℂ) r j₁‖ ^ 6)
      have hq1 : Integrable q1 (unitaryHaar N) :=
        continuous_integrable_haar ((continuous_uEntry r j₀).norm.pow 8)
      have hq2 : Integrable q2 (unitaryHaar N) :=
        continuous_integrable_haar ((continuous_uEntry r j₁).norm.pow 8)
      have hq3 : Integrable q3 (unitaryHaar N) := (hmi 4 4).const_mul 6
      have hq4 : Integrable q4 (unitaryHaar N) := (hmi 6 2).const_mul 4
      have hq5 : Integrable q5 (unitaryHaar N) := (hmi 2 6).const_mul 4
      have hexp : (fun U => f U ^ 4) = fun U => ((q1 U + q2 U) + q3 U) - (q4 U + q5 U) := by
        funext U; dsimp only [f, q1, q2, q3, q4, q5]; ring
      rw [hexp, hsub' _ _ (int_addR _ q3 (int_addR q1 q2 hq1 hq2) hq3) (int_addR q4 q5 hq4 hq5),
        hadd _ q3 (int_addR q1 q2 hq1 hq2) hq3, hadd q1 q2 hq1 hq2, hadd q4 q5 hq4 hq5]
      have h40' : ∫ U, q1 U ∂(unitaryHaar N) = rowNormMoment 4 0 r j₀ j₁ := by
        dsimp only [q1]; simp [rowNormMoment]
      have h04' : ∫ U, q2 U ∂(unitaryHaar N) = rowNormMoment 4 0 r j₀ j₁ := by
        dsimp only [q2]; rw [rowNormMoment_symm 4 0 hj]; simp [rowNormMoment]
      have h22' : ∫ U, q3 U ∂(unitaryHaar N) = 6 * rowNormMoment 2 2 r j₀ j₁ := by
        dsimp only [q3]; rw [integral_const_mul]; rfl
      have h31' : ∫ U, q4 U ∂(unitaryHaar N) = 4 * rowNormMoment 3 1 r j₀ j₁ := by
        dsimp only [q4]; rw [integral_const_mul]; rfl
      have h13' : ∫ U, q5 U ∂(unitaryHaar N) = 4 * rowNormMoment 3 1 r j₀ j₁ := by
        dsimp only [q5]; rw [integral_const_mul, rowNormMoment_symm 3 1 hj]; rfl
      rw [h40', h04', h22', h31', h13', hm40, hm31, hm22]; ring
    rw [hE2, hE4] at hcs
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hE1_nn : 0 ≤ ∫ U, |f U| ∂(unitaryHaar N) := integral_nonneg fun _ => abs_nonneg _
    have hE4_pos : (0 : ℝ) <
        24 / ((N : ℝ) * ((N : ℝ) + 1) * ((N : ℝ) + 2) * ((N : ℝ) + 3)) := by positivity
    have hsq_le : (Real.sqrt (1 / 3) / (N : ℝ)) ^ 2 ≤ (∫ U, |f U| ∂(unitaryHaar N)) ^ 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 3)]
      have hrat : (1 / 3 : ℝ) / (N : ℝ) ^ 2 *
            (24 / ((N : ℝ) * ((N : ℝ) + 1) * ((N : ℝ) + 2) * ((N : ℝ) + 3))) ≤
          (2 / ((N : ℝ) * ((N : ℝ) + 1))) ^ 3 := by
        have hden : (0 : ℝ) < (N : ℝ) ^ 3 * ((N : ℝ) + 1) ^ 3 *
            (((N : ℝ) + 2) * ((N : ℝ) + 3)) := by positivity
        rw [← sub_nonneg]
        have hdiff : (2 / ((N : ℝ) * ((N : ℝ) + 1))) ^ 3 -
            (1 / 3 : ℝ) / (N : ℝ) ^ 2 *
              (24 / ((N : ℝ) * ((N : ℝ) + 1) * ((N : ℝ) + 2) * ((N : ℝ) + 3))) =
            8 * (((N : ℝ) + 2) * ((N : ℝ) + 3) - ((N : ℝ) + 1) ^ 2) /
              ((N : ℝ) ^ 3 * ((N : ℝ) + 1) ^ 3 * (((N : ℝ) + 2) * ((N : ℝ) + 3))) := by
          field_simp [hNpos.ne', (show (N : ℝ) + 1 ≠ 0 by positivity),
            (show (N : ℝ) + 2 ≠ 0 by positivity), (show (N : ℝ) + 3 ≠ 0 by positivity)]
          ring
        rw [hdiff]
        have hnum : 0 ≤ ((N : ℝ) + 2) * ((N : ℝ) + 3) - ((N : ℝ) + 1) ^ 2 := by nlinarith
        exact div_nonneg (by positivity) hden.le
      exact le_of_mul_le_mul_right (hrat.trans hcs) hE4_pos
    exact le_of_sq_le_sq hsq_le hE1_nn
  calc Real.sqrt (1 / 3)
      = ∑ _r : Fin N, Real.sqrt (1 / 3) / (N : ℝ) := by
        have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
        simp [Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hNpos.ne']
    _ ≤ ∑ r : Fin N, ∫ U : Matrix.unitaryGroup (Fin N) ℂ,
          |‖(U : Matrix (Fin N) (Fin N) ℂ) r j₀‖ ^ 2 -
           ‖(U : Matrix (Fin N) (Fin N) ℂ) r j₁‖ ^ 2| ∂(unitaryHaar N) :=
        Finset.sum_le_sum fun r _ => hcoord r

end RadhakrishnanTheorem

end Papers.arxiv_0810_4840
