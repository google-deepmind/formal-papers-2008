module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. A. Glinka, "Quantum gravity as the way
   from spacetime to space quantum states thermodynamics", arXiv:0803.1533 (v6),
   https://arxiv.org/abs/0803.1533. Original paper copyright (c) 2008 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Canonical Reduction, Second Quantization, Bogoliubov Transformation, and Fock Correlators

Formalization of Sections 4.1, 4.2, and 4.3 (through the correlator representations of the
monodromy and second-quantization matrices) of L. A. Glinka, *"Quantum gravity as the way from
spacetime to space quantum states thermodynamics"* (`arXiv:0803.1533v6`), proved under standard
Lean axioms.

## Main declarations

- **First-order reduction & Clifford algebra**: `firstOrderEvolutionMatrix`,
  `kleinGordon_iff_firstOrderSystem`, `firstOrderSystem_iff_matrix_mulVec`, `cliffordGamma`,
  `degenerateMinkowski2`, `cliffordGamma_anticomm`, `massMatrix2`, `massMatrix2_isHermitian_iff`,
  `massMatrix2_not_hermitian`, `massMatrix2_not_posSemidef`, `classicalHamiltonian`,
  `classicalQuadForm`, `classicalHamiltonian_eq_quadForm`.
- **Second quantization & dynamical basis evolution**: `secondQuantMatrix`,
  `secondQuantMatrixInv`, `secondQuantMatrix_mul_inv`, `secondQuantMatrixInv_mul`,
  `secondQuantMatrix_det`, `quantField`, `quantMomentum`, `quantMomentum_comm_quantField`,
  `quantHamiltonian_eq`, `algQuadForm`, `offDiagHamiltonianMatrix`,
  `quantOffDiagHamiltonian_eq`, `dynamicalBasisMatrix`, `hasDerivAt_secondQuantMatrixInv`.
- **Bogoliubov transformation & monodromy matrix**: `bogoliubovU`, `bogoliubovV`,
  `normSq_bogoliubovU_sub_normSq_bogoliubovV`, `bogoliubov_preserves_ccr`,
  `bogoliubov_superfluid_mass_eq`, `bogoliubovMatrix`, `monodromyMatrix`,
  `monodromyMatrix_det_eq_one`, `bogoliubovMatrix_mul_monodromyMatrix`,
  `secondQuantMatrix_mul_monodromyMatrix`, `fieldOperator_factor_discrepancy`,
  `hasDerivAt_bogoliubovVec`, `bogoliubovAnsatz_ne_dynamicalBasisMatrix`.
- **Fock vacuum states & multi-quantum correlators**: `FockVacuumState`,
  `scaledPolyFockVacuumState`, `polyFockVacuumState`, `annihilator_mul_creator_pow`,
  `fockVacuum_annihilator_pow_mul_creator_pow`, `fockVacuum_off_diagonal_zero`,
  `fock_n2_correlator_counterexample`, `paperFieldOperator`, `fieldOperator_sq_vacuum_discrepancy`,
  `spaceQuantumCorrelator`, `spaceQuantumCorrelator_one_one`, `spaceQuantumCorrelator_diag`,
  `spaceQuantumCorrelator_twoPoint`, `spaceQuantumCorrelator_multi_diag`,
  `spaceQuantumCorrelator_twoPoint_integral`, `monodromyMatrixFromCorrelator`,
  `monodromyMatrix_eq_fromCorrelator`, `secondQuantMatrixFromCorrelator`,
  `secondQuantMatrix_eq_fromCorrelator`.

## Source correspondence

- eqs. (56)–(65) (`ed.tex:269-310`): Section 1 below.
- eqs. (68)–(83) (`ed.tex:322-393`): Section 2 below.
- eqs. (87)–(100) (`ed.tex:413-470`): Section 3 below.
- eqs. (108)–(129) (`ed.tex:491-578`): Section 4 below.

## Formalization Notes

1. **Mass matrix positivity/Hermiticity (eq. (59))**: The source states that
   `M^μ_ν = [[0, -1], [-m^2, 0]] ≥ 0` is positively defined. In fact, `massMatrix2 mSq` is
   Hermitian if and only if `mSq = 1` (`massMatrix2_isHermitian_iff`,
   `massMatrix2_not_hermitian`), and even when `mSq = 1` it has eigenvalues `±1` (quadratic form
   `-2` on `(1, 1)`), so `¬ (massMatrix2 mSq).PosSemidef` for every `mSq : ℝ`
   (`massMatrix2_not_posSemidef`).
2. **Bogoliubov ODE sign (eq. (88))**: Differentiating `B'(h) = U(h) B(h) = 0`
   gives `U'(h) = -U(h) A(h)`, whereas eq. (88) sets `(u', v')^T = A(h) (u, v)^T`. Moreover,
   the superfluid ansatz `(u, v) = (e^{iθ} cosh φ, e^{iθ} sinh φ)` satisfies
   `(u', v')^T = [[i θ', φ'], [φ', i θ']] (u, v)^T` (`hasDerivAt_bogoliubovVec`), which cannot
   equal `A(h) (u, v)^T` whenever `m(h) ≠ 0` and `φ(h) ≠ 0`
   (`bogoliubovAnsatz_ne_dynamicalBasisMatrix`).
3. **Field operator normalization factor (eq. (100))**: Computing the matrix
   product `Q(m) G(m, m_I, θ)` (`secondQuantMatrix_mul_monodromyMatrix`) yields `(0, 0)` and
   `(0, 1)` entries `(1 / √(2 m_I)) √(m_I^2 / m^2) e^{∓iθ}`, which is `2` times the coefficient
   `(1 / (2 √(2 m_I))) √(m_I^2 / m^2) e^{∓iθ}` written in eq. (100)
   (`fieldOperator_factor_discrepancy`).
4. **Multi-quantum Fock correlator `n!` factor (eqs. (104), (114)–(116))**:
   Because `[G_I, G_I^†] = 1 ≠ 0`, `G_I^n (G_I^†)^n ≠ (G_I G_I^†)^n` for `n ≥ 2`. On any Fock
   vacuum state, `⟨0 | G_I^n (G_I^†)^n | 0⟩ = n! ⟨0 | 0⟩`
   (`fockVacuum_annihilator_pow_mul_creator_pow`), whereas eq. (115) omits `n!` (disproved
   at `n = 2` on `polyFockVacuumState` in `fock_n2_correlator_counterexample`). Consequently,
   eq. (114) requires a factor of `n!` (`spaceQuantumCorrelator_multi_diag`),
   eq. (104) fails for `n = 2` (`fieldOperator_sq_vacuum_discrepancy`), and in eq. (116) the
   factor `⟨0 | 0⟩^((n'+n)/2)` divides the right-hand side rather than the left-hand side.
5. **Swapped diagonal coefficients in quadratic Hamiltonian forms (eqs. (65), (74), (76))**:
   With `Φ = (Ψ, Π_Ψ)^T`, the quadratic form `α Ψ^2 + δ Π_Ψ^2 + γ Π_Ψ Ψ + β Ψ Π_Ψ` equals
   `(Π_Ψ^2 + m^2 Ψ^2) / 2 + C [Π_Ψ, Ψ]` when `α = m^2 / 2` and `δ = 1 / 2`
   (`classicalHamiltonian_eq_quadForm`, `algQuadForm_offDiagHamiltonian`), whereas eqs. (65),
   (74), and (76) swap the diagonal entries to `α = 1 / 2, δ = m^2 / 2`, which disagrees
   whenever `m^2 ≠ 1` (`classicalQuadForm_paper_ne`, `paperOffDiagHamiltonianMatrix_ne`).
-/

public section

namespace Papers.arxiv_0803_1533

open scoped Matrix ComplexOrder Matrix.Norms.Elementwise

/-! ### Section 1: Canonical Reduction & Clifford Algebra -/

/-- First-order evolution matrix `[[0, 1], [-m^2, 0]]` for the one-dimensional Klein–Gordon
system. -/
@[expose] def firstOrderEvolutionMatrix (mSq : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![0, 1], ![-mSq, 0]]

theorem firstOrderEvolutionMatrix_def (mSq : ℝ) :
    firstOrderEvolutionMatrix mSq = Matrix.of ![![0, 1], ![-mSq, 0]] := rfl

@[simp]
theorem firstOrderEvolutionMatrix_apply (mSq : ℝ) (i j : Fin 2) :
    firstOrderEvolutionMatrix mSq i j = ![![0, 1], ![-mSq, 0]] i j := rfl

/-- Equivalence between the first-order canonical system `(ψ' = π, π' = -m^2 ψ)` and the
second-order Klein–Gordon form `(ψ' = π, (deriv ψ)' = -m^2 ψ)`. -/
theorem kleinGordon_iff_firstOrderSystem (ψ π mSq : ℝ → ℝ) :
    (∀ h, HasDerivAt ψ (π h) h ∧ HasDerivAt π (-mSq h * ψ h) h) ↔
      (∀ h, HasDerivAt ψ (π h) h ∧ HasDerivAt (deriv ψ) (-mSq h * ψ h) h) := by
  constructor
  · intro hSys h
    have hDeriv : deriv ψ = π := funext fun t => (hSys t).1.deriv
    exact ⟨(hSys h).1, hDeriv ▸ (hSys h).2⟩
  · intro hKG h
    have hDeriv : deriv ψ = π := funext fun t => (hKG t).1.deriv
    exact ⟨(hKG h).1, hDeriv ▸ (hKG h).2⟩

/-- Matrix vector-derivative equivalence for the first-order Klein–Gordon evolution equation. -/
theorem firstOrderSystem_iff_matrix_mulVec (ψ π mSq : ℝ → ℝ) (h : ℝ) :
    (HasDerivAt ψ (π h) h ∧ HasDerivAt π (-mSq h * ψ h) h) ↔
      HasDerivAt (fun t => ![ψ t, π t])
        ((firstOrderEvolutionMatrix (mSq h)).mulVec ![ψ h, π h]) h := by
  have hVec : (firstOrderEvolutionMatrix (mSq h)).mulVec ![ψ h, π h] = ![π h, -mSq h * ψ h] := by
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct]
  rw [hVec, hasDerivAt_pi]
  constructor
  · rintro ⟨hψ, hπ⟩ i
    fin_cases i
    · simpa using hψ
    · simpa [neg_mul] using hπ
  · intro hPi
    exact ⟨by simpa using hPi 0, by simpa [neg_mul] using hPi 1⟩

/-- Degenerate `2 × 2` Clifford matrices `Γ^0 = -i I_2` and `Γ^1 = 0`. -/
@[expose] def cliffordGamma (μ : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  if μ = 0 then -Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ) else 0

theorem cliffordGamma_def (μ : Fin 2) :
    cliffordGamma μ = if μ = 0 then -Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ) else 0 := rfl

@[simp] theorem cliffordGamma_zero :
    cliffordGamma 0 = -Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ) := rfl

@[simp] theorem cliffordGamma_one :
    cliffordGamma 1 = (0 : Matrix (Fin 2) (Fin 2) ℂ) := rfl

/-- Degenerate `(1 + 1)`-dimensional metric tensor `η^{μν} = diag(-1, 0)`. -/
@[expose] def degenerateMinkowski2 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![-1, 0], ![0, 0]]

theorem degenerateMinkowski2_def :
    degenerateMinkowski2 = Matrix.of ![![-1, 0], ![0, 0]] := rfl

@[simp] theorem degenerateMinkowski2_apply (μ ν : Fin 2) :
    degenerateMinkowski2 μ ν = ![![-1, 0], ![0, 0]] μ ν := rfl

/-- Anticommutation relation `{Γ^μ, Γ^ν} = 2 η^{μν} I_2`. -/
theorem cliffordGamma_anticomm (μ ν : Fin 2) :
    cliffordGamma μ * cliffordGamma ν + cliffordGamma ν * cliffordGamma μ =
      (2 * (degenerateMinkowski2 μ ν : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  fin_cases μ <;> fin_cases ν
  · simp [smul_smul, ← two_smul ℂ]
  · simp
  · simp
  · simp

/-- Effective `2 × 2` mass matrix `M^μ_ν = [[0, -1], [-m^2, 0]]` in the Dirac-type formulation. -/
@[expose] def massMatrix2 (mSq : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![0, -1], ![-(mSq : ℂ), 0]]

theorem massMatrix2_def (mSq : ℝ) :
    massMatrix2 mSq = Matrix.of ![![0, -1], ![-(mSq : ℂ), 0]] := rfl

@[simp] theorem massMatrix2_apply (mSq : ℝ) (i j : Fin 2) :
    massMatrix2 mSq i j = ![![0, -1], ![-(mSq : ℂ), 0]] i j := rfl

/-- Compatibility of the Dirac-type operator `(i Γ^0 ∂_h - M) Φ = 0` with the first-order
canonical system. -/
theorem diracForm_eq_firstOrder (mSq : ℝ) (ψ π dψ dπ : ℂ) :
    (Complex.I • cliffordGamma 0) *ᵥ ![dψ, dπ] - massMatrix2 mSq *ᵥ ![ψ, π] =
      ![dψ + π, dπ + (mSq : ℂ) * ψ] := by
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, smul_smul]

/-- `massMatrix2 mSq` is Hermitian if and only if `mSq = 1`. -/
theorem massMatrix2_isHermitian_iff (mSq : ℝ) :
    (massMatrix2 mSq).IsHermitian ↔ mSq = 1 := by
  rw [Matrix.IsHermitian]
  constructor
  · intro hHerm
    have h01 : (massMatrix2 mSq)ᴴ 0 1 = massMatrix2 mSq 0 1 := congrFun (congrFun hHerm 0) 1
    simp only [Matrix.conjTranspose_apply, massMatrix2_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, star_neg, Complex.star_def, Complex.conj_ofReal] at h01
    have hRe := congrArg Complex.re h01
    simp only [Complex.neg_re, Complex.ofReal_re, Complex.one_re] at hRe
    linarith
  · rintro rfl
    ext i j
    fin_cases i <;> fin_cases j <;> simp

/-- For any `mSq ≠ 1`, `massMatrix2 mSq` fails to be Hermitian. -/
theorem massMatrix2_not_hermitian {mSq : ℝ} (hm : mSq ≠ 1) :
    ¬ (massMatrix2 mSq).IsHermitian :=
  fun h => hm ((massMatrix2_isHermitian_iff mSq).mp h)

/-- For every real `mSq`, `massMatrix2 mSq` is never positive semidefinite: when `mSq ≠ 1` it is
not Hermitian, and when `mSq = 1` its quadratic form on `(1, 1)` is `-2 < 0`. -/
theorem massMatrix2_not_posSemidef (mSq : ℝ) :
    ¬ (massMatrix2 mSq).PosSemidef := by
  intro hPos
  have hm : mSq = 1 := (massMatrix2_isHermitian_iff mSq).mp hPos.isHermitian
  subst hm
  have hNonneg : 0 ≤ Complex.re (star (![1, 1] : Fin 2 → ℂ) ⬝ᵥ (massMatrix2 1 *ᵥ ![1, 1])) :=
    hPos.re_dotProduct_nonneg ![1, 1]
  have hVal : Complex.re (star (![1, 1] : Fin 2 → ℂ) ⬝ᵥ (massMatrix2 1 *ᵥ ![1, 1])) = -2 := by
    simp [Matrix.mulVec, dotProduct]
    norm_num
  linarith

/-- Classical field Hamiltonian `H = (Π_Ψ^2 + m^2 Ψ^2) / 2`. -/
@[expose] noncomputable def classicalHamiltonian (mSq ψ π : ℝ) : ℝ :=
  (π ^ 2 + mSq * ψ ^ 2) / 2

theorem classicalHamiltonian_def (mSq ψ π : ℝ) :
    classicalHamiltonian mSq ψ π = (π ^ 2 + mSq * ψ ^ 2) / 2 := rfl

/-- General classical `2 × 2` quadratic Hamiltonian form `[ψ, π] [[α, β], [γ, δ]] [ψ, π]^T`. -/
@[expose] def classicalQuadForm (α β γ δ ψ π : ℝ) : ℝ :=
  (Matrix.vecMul ![ψ, π] (Matrix.of ![![α, β], ![γ, δ]])) ⬝ᵥ ![ψ, π]

theorem classicalQuadForm_def (α β γ δ ψ π : ℝ) :
    classicalQuadForm α β γ δ ψ π =
      (Matrix.vecMul ![ψ, π] (Matrix.of ![![α, β], ![γ, δ]])) ⬝ᵥ ![ψ, π] := rfl

/-- Expansion of `classicalQuadForm` into monomials. -/
theorem classicalQuadForm_eq (α β γ δ ψ π : ℝ) :
    classicalQuadForm α β γ δ ψ π = α * ψ ^ 2 + δ * π ^ 2 + γ * π * ψ + β * ψ * π := by
  simp [classicalQuadForm, Matrix.vecMul, dotProduct]
  ring

/-- Identification of the classical Hamiltonian with the diagonal quadratic form
`α = m^2/2, δ = 1/2, β = γ = 0`. -/
theorem classicalHamiltonian_eq_quadForm (mSq ψ π : ℝ) :
    classicalHamiltonian mSq ψ π = classicalQuadForm (mSq / 2) 0 0 (1 / 2) ψ π := by
  rw [classicalHamiltonian_def, classicalQuadForm_eq]
  ring

/-- Counterexample showing that the swapped diagonal parameters `α = 1/2, δ = m^2/2` disagree
with `(π^2 + m^2 ψ^2) / 2` whenever `mSq ≠ 1` (evaluated at `ψ = 1, π = 0`). -/
theorem classicalQuadForm_paper_ne {mSq : ℝ} (hm : mSq ≠ 1) :
    classicalQuadForm (1 / 2) 0 0 (mSq / 2) 1 0 ≠ classicalHamiltonian mSq 1 0 := by
  rw [classicalQuadForm_eq, classicalHamiltonian_def]
  intro hEq
  apply hm
  linarith

/-! ### Section 2: Second Quantization, CCR & Dynamical Basis Evolution -/

/-- Second-quantization transformation matrix `Q(m)` mapping `(G, G^†)^T` to `(Ψ, Π_Ψ)^T`. -/
@[expose] noncomputable def secondQuantMatrix (m : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of
    ![![((1 / Real.sqrt (2 * |m|) : ℝ) : ℂ), ((1 / Real.sqrt (2 * |m|) : ℝ) : ℂ)],
      ![-Complex.I * Real.sqrt (|m| / 2), Complex.I * Real.sqrt (|m| / 2)]]

theorem secondQuantMatrix_def (m : ℝ) :
    secondQuantMatrix m =
      Matrix.of
        ![![((1 / Real.sqrt (2 * |m|) : ℝ) : ℂ), ((1 / Real.sqrt (2 * |m|) : ℝ) : ℂ)],
          ![-Complex.I * Real.sqrt (|m| / 2), Complex.I * Real.sqrt (|m| / 2)]] := rfl

@[simp] theorem secondQuantMatrix_apply (m : ℝ) (i j : Fin 2) :
    secondQuantMatrix m i j =
      ![![((1 / Real.sqrt (2 * |m|) : ℝ) : ℂ), ((1 / Real.sqrt (2 * |m|) : ℝ) : ℂ)],
        ![-Complex.I * Real.sqrt (|m| / 2), Complex.I * Real.sqrt (|m| / 2)]] i j := rfl

/-- Inverse second-quantization matrix `Q(m)^{-1}` mapping `(Ψ, Π_Ψ)^T` to `(G, G^†)^T`. -/
@[expose] noncomputable def secondQuantMatrixInv (m : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of
    ![![(Real.sqrt (|m| / 2) : ℂ), Complex.I * ((1 / Real.sqrt (2 * |m|) : ℝ) : ℂ)],
      ![(Real.sqrt (|m| / 2) : ℂ), -Complex.I * ((1 / Real.sqrt (2 * |m|) : ℝ) : ℂ)]]

theorem secondQuantMatrixInv_def (m : ℝ) :
    secondQuantMatrixInv m =
      Matrix.of
        ![![(Real.sqrt (|m| / 2) : ℂ), Complex.I * ((1 / Real.sqrt (2 * |m|) : ℝ) : ℂ)],
          ![(Real.sqrt (|m| / 2) : ℂ), -Complex.I * ((1 / Real.sqrt (2 * |m|) : ℝ) : ℂ)]] := rfl

@[simp] theorem secondQuantMatrixInv_apply (m : ℝ) (i j : Fin 2) :
    secondQuantMatrixInv m i j =
      ![![(Real.sqrt (|m| / 2) : ℂ), Complex.I * ((1 / Real.sqrt (2 * |m|) : ℝ) : ℂ)],
        ![(Real.sqrt (|m| / 2) : ℂ), -Complex.I * ((1 / Real.sqrt (2 * |m|) : ℝ) : ℂ)]] i j := rfl

private lemma sqrt_half_mul_inv_sqrt_two_mul_C {m : ℝ} (hm : m ≠ 0) :
    (Real.sqrt (|m| / 2) : ℂ) * ((1 / Real.sqrt (2 * |m|) : ℝ) : ℂ) = 1 / 2 := by
  have hm_pos : 0 < |m| := abs_pos.mpr hm
  have hSq : (Real.sqrt (|m| / 2) * (1 / Real.sqrt (2 * |m|))) ^ 2 = (1 / 2) ^ 2 := by
    rw [mul_pow, div_pow, one_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    field_simp
  have hR : Real.sqrt (|m| / 2) * (1 / Real.sqrt (2 * |m|)) = 1 / 2 :=
    (sq_eq_sq₀ (by positivity) (by positivity)).mp hSq
  simpa using congrArg ((↑) : ℝ → ℂ) hR

/-- Right-inverse identity `Q(m) Q(m)^{-1} = I_2` for `m ≠ 0`. -/
theorem secondQuantMatrix_mul_inv {m : ℝ} (hm : m ≠ 0) :
    secondQuantMatrix m * secondQuantMatrixInv m = 1 := by
  set a : ℂ := ((1 / Real.sqrt (2 * |m|) : ℝ) : ℂ)
  set b : ℂ := (Real.sqrt (|m| / 2) : ℂ)
  have hba : b * a = 1 / 2 := sqrt_half_mul_inv_sqrt_two_mul_C hm
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, secondQuantMatrix_apply,
      secondQuantMatrixInv_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_apply]
  · change a * b + a * b = 1; linear_combination 2 * hba
  · change a * (Complex.I * a) + a * (-Complex.I * a) = 0; ring
  · change (-Complex.I * b) * b + (Complex.I * b) * b = 0; ring
  · change (-Complex.I * b) * (Complex.I * a) + (Complex.I * b) * (-Complex.I * a) = 1
    calc (-Complex.I * b) * (Complex.I * a) + (Complex.I * b) * (-Complex.I * a)
        = (-(Complex.I ^ 2)) * (2 * (b * a)) := by ring
      _ = 1 := by rw [Complex.I_sq, hba]; norm_num

/-- Left-inverse identity `Q(m)^{-1} Q(m) = I_2` for `m ≠ 0`. -/
theorem secondQuantMatrixInv_mul {m : ℝ} (hm : m ≠ 0) :
    secondQuantMatrixInv m * secondQuantMatrix m = 1 := by
  set a : ℂ := ((1 / Real.sqrt (2 * |m|) : ℝ) : ℂ)
  set b : ℂ := (Real.sqrt (|m| / 2) : ℂ)
  have hba : b * a = 1 / 2 := sqrt_half_mul_inv_sqrt_two_mul_C hm
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, secondQuantMatrix_apply,
      secondQuantMatrixInv_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_apply]
  · change b * a + (Complex.I * a) * (-Complex.I * b) = 1
    calc b * a + (Complex.I * a) * (-Complex.I * b)
        = (1 - Complex.I ^ 2) * (b * a) := by ring
      _ = 1 := by rw [Complex.I_sq, hba]; norm_num
  · change b * a + (Complex.I * a) * (Complex.I * b) = 0
    calc b * a + (Complex.I * a) * (Complex.I * b)
        = (1 + Complex.I ^ 2) * (b * a) := by ring
      _ = 0 := by rw [Complex.I_sq]; norm_num
  · change b * a + (-Complex.I * a) * (-Complex.I * b) = 0
    calc b * a + (-Complex.I * a) * (-Complex.I * b)
        = (1 + Complex.I ^ 2) * (b * a) := by ring
      _ = 0 := by rw [Complex.I_sq]; norm_num
  · change b * a + (-Complex.I * a) * (Complex.I * b) = 1
    calc b * a + (-Complex.I * a) * (Complex.I * b)
        = (1 - Complex.I ^ 2) * (b * a) := by ring
      _ = 1 := by rw [Complex.I_sq, hba]; norm_num

/-- Determinant `det Q(m) = i` for `m ≠ 0`. -/
theorem secondQuantMatrix_det {m : ℝ} (hm : m ≠ 0) :
    (secondQuantMatrix m).det = Complex.I := by
  have hba := sqrt_half_mul_inv_sqrt_two_mul_C hm
  rw [Matrix.det_fin_two]
  simp only [secondQuantMatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  linear_combination 2 * Complex.I * hba

/-- Second-quantized field operator `Ψ = (1 / √(2|m|)) (g + g^†)` in an associative `ℂ`-algebra. -/
@[expose] noncomputable def quantField {A : Type*} [Ring A] [Algebra ℂ A]
    (m : ℝ) (g gDag : A) : A :=
  ((1 / Real.sqrt (2 * |m|) : ℝ) : ℂ) • (g + gDag)

theorem quantField_def {A : Type*} [Ring A] [Algebra ℂ A] (m : ℝ) (g gDag : A) :
    quantField m g gDag = ((1 / Real.sqrt (2 * |m|) : ℝ) : ℂ) • (g + gDag) := rfl

/-- Second-quantized conjugate momentum operator `Π_Ψ = -i √(|m|/2) (g - g^†)`. -/
@[expose] noncomputable def quantMomentum {A : Type*} [Ring A] [Algebra ℂ A]
    (m : ℝ) (g gDag : A) : A :=
  (-Complex.I * Real.sqrt (|m| / 2)) • (g - gDag)

theorem quantMomentum_def {A : Type*} [Ring A] [Algebra ℂ A] (m : ℝ) (g gDag : A) :
    quantMomentum m g gDag = (-Complex.I * Real.sqrt (|m| / 2)) • (g - gDag) := rfl

/-- Canonical commutation relation `[Π_Ψ, Ψ] = -i · 1` induced by `[g, g^†] = 1` for `m ≠ 0`. -/
theorem quantMomentum_comm_quantField {A : Type*} [Ring A] [Algebra ℂ A] {m : ℝ} (hm : m ≠ 0)
    {g gDag : A} (hccr : g * gDag - gDag * g = 1) :
    quantMomentum m g gDag * quantField m g gDag -
      quantField m g gDag * quantMomentum m g gDag = -Complex.I • (1 : A) := by
  have hba := sqrt_half_mul_inv_sqrt_two_mul_C hm
  have hAlg : (g - gDag) * (g + gDag) - (g + gDag) * (g - gDag) = (2 : ℂ) • (1 : A) := by
    have h1 : (g - gDag) * (g + gDag) - (g + gDag) * (g - gDag) =
        2 * (g * gDag - gDag * g) := by noncomm_ring
    rw [h1, hccr, two_smul, one_add_one_eq_two]
    simp
  rw [quantMomentum_def, quantField_def, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
    Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, smul_smul]
  have hComm :
      (-Complex.I * (Real.sqrt (|m| / 2) : ℂ)) * ((1 / Real.sqrt (2 * |m|) : ℝ) : ℂ) =
        ((1 / Real.sqrt (2 * |m|) : ℝ) : ℂ) * (-Complex.I * (Real.sqrt (|m| / 2) : ℂ)) := by ring
  rw [← hComm, ← smul_sub, hAlg, smul_smul]
  have hCoeff :
      (-Complex.I * (Real.sqrt (|m| / 2) : ℂ)) * ((1 / Real.sqrt (2 * |m|) : ℝ) : ℂ) * 2 =
        -Complex.I := by linear_combination -2 * Complex.I * hba
  rw [hCoeff]

/-- Normal-ordered quantum Hamiltonian identity
`(1/2)(Π_Ψ^2 + m^2 Ψ^2) = m (g^† g + (1/2) · 1)` for `m > 0`. -/
theorem quantHamiltonian_eq {A : Type*} [Ring A] [Algebra ℂ A] {m : ℝ} (hm : 0 < m)
    {g gDag : A} (hccr : g * gDag - gDag * g = 1) :
    (1 / 2 : ℂ) • (quantMomentum m g gDag ^ 2 + (m ^ 2 : ℂ) • quantField m g gDag ^ 2) =
      (m : ℂ) • (gDag * g + (1 / 2 : ℂ) • (1 : A)) := by
  have habs : |m| = m := abs_of_pos hm
  have hSqPi : (-Complex.I * (Real.sqrt (|m| / 2) : ℂ)) ^ 2 = -((m : ℂ) / 2) := by
    rw [habs, mul_pow, neg_sq, Complex.I_sq]
    have hSqrt : (Real.sqrt (m / 2) : ℂ) ^ 2 = (m : ℂ) / 2 := by
      exact_mod_cast Real.sq_sqrt (by positivity)
    rw [hSqrt]
    ring
  have hSqPsi : (m ^ 2 : ℂ) * ((1 / Real.sqrt (2 * |m|) : ℝ) : ℂ) ^ 2 = (m : ℂ) / 2 := by
    rw [habs]
    have hR : m ^ 2 * (1 / Real.sqrt (2 * m)) ^ 2 = m / 2 := by
      rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
      have hmNe : m ≠ 0 := ne_of_gt hm
      field_simp
    exact_mod_cast hR
  rw [quantMomentum_def, quantField_def, smul_pow, smul_pow, smul_smul, hSqPi, hSqPsi]
  have hAnti : -((m : ℂ) / 2) • (g - gDag) ^ 2 + ((m : ℂ) / 2) • (g + gDag) ^ 2 =
      (m : ℂ) • (g * gDag + gDag * g) := by
    have h1 : (g - gDag) ^ 2 = g ^ 2 - g * gDag - gDag * g + gDag ^ 2 := by noncomm_ring
    have h2 : (g + gDag) ^ 2 = g ^ 2 + g * gDag + gDag * g + gDag ^ 2 := by noncomm_ring
    rw [h1, h2]
    simp only [smul_add, smul_sub, neg_smul]
    module
  have hSwap : g * gDag + gDag * g = (2 : ℂ) • (gDag * g) + 1 := by
    have hgd : g * gDag = gDag * g + 1 := eq_add_of_sub_eq' hccr
    rw [hgd, two_smul]
    abel
  rw [hAnti, hSwap, smul_smul]
  simp only [smul_add, smul_smul]
  ring_nf

/-- Noncommutative `2 × 2` quadratic form `M_{00} x^2 + M_{01} xy + M_{10} yx + M_{11} y^2` in an
associative `ℂ`-algebra. -/
@[expose] def algQuadForm {A : Type*} [Ring A] [Algebra ℂ A]
    (M : Matrix (Fin 2) (Fin 2) ℂ) (x y : A) : A :=
  M 0 0 • (x * x) + M 0 1 • (x * y) + M 1 0 • (y * x) + M 1 1 • (y * y)

theorem algQuadForm_def {A : Type*} [Ring A] [Algebra ℂ A]
    (M : Matrix (Fin 2) (Fin 2) ℂ) (x y : A) :
    algQuadForm M x y = M 0 0 • (x * x) + M 0 1 • (x * y) + M 1 0 • (y * x) + M 1 1 • (y * y) := rfl

/-- General off-diagonal quantum Hamiltonian matrix `[[m^2/2, -C], [C, 1/2]]` reproducing
`(1/2)(Π_Ψ^2 + m^2 Ψ^2) + C [Π_Ψ, Ψ]`. -/
@[expose] noncomputable def offDiagHamiltonianMatrix (m : ℝ) (C : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![((m ^ 2 / 2 : ℝ) : ℂ), -C], ![C, (1 / 2 : ℂ)]]

theorem offDiagHamiltonianMatrix_def (m : ℝ) (C : ℂ) :
    offDiagHamiltonianMatrix m C = Matrix.of ![![((m ^ 2 / 2 : ℝ) : ℂ), -C], ![C, (1 / 2 : ℂ)]] :=
  rfl

/-- Algebraic decomposition of the off-diagonal quadratic Hamiltonian into the diagonal Hamiltonian
plus `C [π, ψ]`. -/
theorem algQuadForm_offDiagHamiltonian {A : Type*} [Ring A] [Algebra ℂ A]
    (m : ℝ) (C : ℂ) (ψ π : A) :
    algQuadForm (offDiagHamiltonianMatrix m C) ψ π =
      (1 / 2 : ℂ) • (π ^ 2 + (m ^ 2 : ℂ) • ψ ^ 2) + C • (π * ψ - ψ * π) := by
  rw [algQuadForm_def, offDiagHamiltonianMatrix_def]
  have hM : ((m ^ 2 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) * (m ^ 2 : ℂ) := by push_cast; ring
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [hM]
  simp only [sq, neg_smul, smul_add, smul_sub, smul_smul]
  abel_nf

/-- Off-diagonal quadratic Hamiltonian identity with c-number commutator shift `-i C · 1`. -/
theorem quantOffDiagHamiltonian_eq {A : Type*} [Ring A] [Algebra ℂ A]
    {m : ℝ} (hm : m ≠ 0) (C : ℂ) {g gDag : A} (hccr : g * gDag - gDag * g = 1) :
    algQuadForm (offDiagHamiltonianMatrix m C) (quantField m g gDag) (quantMomentum m g gDag) =
      (1 / 2 : ℂ) • (quantMomentum m g gDag ^ 2 + (m ^ 2 : ℂ) • quantField m g gDag ^ 2) -
        (Complex.I * C) • (1 : A) := by
  rw [algQuadForm_offDiagHamiltonian, quantMomentum_comm_quantField hm hccr, smul_smul]
  have hC : C * -Complex.I = -(Complex.I * C) := by ring
  rw [hC, neg_smul, ← sub_eq_add_neg]

/-- Counterexample showing that the matrix `[[1/2, -C], [C, m^2/2]]` with swapped diagonal
entries disagrees with `(1/2)(π^2 + m^2 ψ^2) + C [π, ψ]` whenever `m^2 ≠ 1` (evaluated on
`ℂ` at `ψ = 1, π = 0`). -/
theorem paperOffDiagHamiltonianMatrix_ne {m : ℝ} (hm : m ^ 2 ≠ 1) (C : ℂ) :
    algQuadForm (Matrix.of ![![(1 / 2 : ℂ), -C], ![C, ((m ^ 2 / 2 : ℝ) : ℂ)]]) (1 : ℂ) 0 ≠
      (1 / 2 : ℂ) • ((0 : ℂ) ^ 2 + (m ^ 2 : ℂ) • (1 : ℂ) ^ 2) +
        C • ((0 : ℂ) * 1 - 1 * 0) := by
  simp only [algQuadForm_def, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    mul_one, mul_zero, add_zero, sub_self, smul_eq_mul]
  intro hEq
  have hEq' : (m : ℂ) ^ 2 = 1 := by linear_combination -2 * hEq
  rw [← Complex.ofReal_pow, ← Complex.ofReal_one] at hEq'
  exact hm (Complex.ofReal_injective hEq')

/-- Derivative matrix of `t ↦ secondQuantMatrixInv (m t)` at `h` when `0 < m h` and
`HasDerivAt m dm h`. -/
@[expose] noncomputable def secondQuantMatrixInvDeriv (m dm : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of
    ![![((dm / (2 * Real.sqrt (2 * m)) : ℝ) : ℂ),
        -Complex.I * ((dm / (2 * m * Real.sqrt (2 * m)) : ℝ) : ℂ)],
      ![((dm / (2 * Real.sqrt (2 * m)) : ℝ) : ℂ),
        Complex.I * ((dm / (2 * m * Real.sqrt (2 * m)) : ℝ) : ℂ)]]

/-- Dynamical basis evolution matrix `[[-i m, m'/(2m)], [m'/(2m), i m]]`. -/
@[expose] noncomputable def dynamicalBasisMatrix (m dm : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of
    ![![-Complex.I * m, ((dm / (2 * m) : ℝ) : ℂ)],
      ![((dm / (2 * m) : ℝ) : ℂ), Complex.I * m]]

theorem dynamicalBasisMatrix_def (m dm : ℝ) :
    dynamicalBasisMatrix m dm =
      Matrix.of
        ![![-Complex.I * m, ((dm / (2 * m) : ℝ) : ℂ)],
          ![((dm / (2 * m) : ℝ) : ℂ), Complex.I * m]] := rfl

private lemma hasDerivAt_sqrt_half_comp {m : ℝ → ℝ} {dm h : ℝ}
    (hm : HasDerivAt m dm h) (hm_pos : 0 < m h) :
    HasDerivAt (fun t => Real.sqrt (|m t| / 2)) (dm / (2 * Real.sqrt (2 * m h))) h := by
  have hEv : (fun t => Real.sqrt (|m t| / 2)) =ᶠ[nhds h] fun t => Real.sqrt (m t / 2) :=
    (hm.continuousAt.eventually (lt_mem_nhds hm_pos)).mono fun t ht => by
      dsimp; rw [abs_of_pos ht]
  have hBase := (hm.div_const 2).sqrt (by positivity)
  have hEq : (dm / 2) / (2 * Real.sqrt (m h / 2)) = dm / (2 * Real.sqrt (2 * m h)) := by
    have hS : 2 * Real.sqrt (m h / 2) = Real.sqrt (2 * m h) := by
      have h4 : Real.sqrt 4 = 2 :=
        (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)
      conv_lhs => lhs; rw [← h4]
      rw [← Real.sqrt_mul (by norm_num)]
      have h22 : (4 : ℝ) * (m h / 2) = 2 * m h := by ring
      rw [h22]
    rw [hS]; ring
  exact (hBase.congr_of_eventuallyEq hEv).congr_deriv hEq

private lemma hasDerivAt_inv_sqrt_two_comp {m : ℝ → ℝ} {dm h : ℝ}
    (hm : HasDerivAt m dm h) (hm_pos : 0 < m h) :
    HasDerivAt (fun t => 1 / Real.sqrt (2 * |m t|)) (-dm / (2 * m h * Real.sqrt (2 * m h))) h := by
  have hEv : (fun t => 1 / Real.sqrt (2 * |m t|)) =ᶠ[nhds h]
      fun t => (Real.sqrt (2 * m t))⁻¹ :=
    (hm.continuousAt.eventually (lt_mem_nhds hm_pos)).mono fun t ht => by
      dsimp; rw [abs_of_pos ht, one_div]
  have hInv := ((hm.const_mul 2).sqrt (by positivity)).inv (Real.sqrt_ne_zero'.mpr (by positivity))
  have hEq : -((2 * dm) / (2 * Real.sqrt (2 * m h))) / Real.sqrt (2 * m h) ^ 2 =
      -dm / (2 * m h * Real.sqrt (2 * m h)) := by
    rw [Real.sq_sqrt (by positivity)]
    field_simp
  exact (hInv.congr_of_eventuallyEq hEv).congr_deriv hEq

/-- Entrywise derivative of `t ↦ secondQuantMatrixInv (m t)` at `h` for `0 < m h`. -/
theorem hasDerivAt_secondQuantMatrixInv_entry {m : ℝ → ℝ} {dm h : ℝ}
    (hm : HasDerivAt m dm h) (hm_pos : 0 < m h) (i j : Fin 2) :
    HasDerivAt (fun t => secondQuantMatrixInv (m t) i j)
      (secondQuantMatrixInvDeriv (m h) dm i j) h := by
  have h1 := (hasDerivAt_sqrt_half_comp hm hm_pos).ofReal_comp
  have h2R := (hasDerivAt_inv_sqrt_two_comp hm hm_pos).ofReal_comp
  fin_cases i <;> fin_cases j
  · simpa [secondQuantMatrixInv, secondQuantMatrixInvDeriv] using h1
  · refine (h2R.const_mul Complex.I).congr_deriv ?_
    simp [secondQuantMatrixInvDeriv]; ring
  · simpa [secondQuantMatrixInv, secondQuantMatrixInvDeriv] using h1
  · refine (h2R.const_mul (-Complex.I)).congr_deriv ?_
    simp [secondQuantMatrixInvDeriv]; ring

/-- Dynamical basis evolution theorem: for `HasDerivAt m dm h` with `0 < m h`, the derivative
`D` of `t ↦ secondQuantMatrixInv (m t)` at `h` satisfies
`D + Q(m h)^{-1} [[0, 1], [-m(h)^2, 0]] = dynamicalBasisMatrix (m h) dm * Q(m h)^{-1}`. -/
theorem hasDerivAt_secondQuantMatrixInv {m : ℝ → ℝ} {dm h : ℝ}
    (hm : HasDerivAt m dm h) (hm_pos : 0 < m h) :
    HasDerivAt (fun t => secondQuantMatrixInv (m t))
        (secondQuantMatrixInvDeriv (m h) dm) h ∧
      secondQuantMatrixInvDeriv (m h) dm +
          secondQuantMatrixInv (m h) * Matrix.of ![![0, 1], ![-(m h ^ 2 : ℂ), 0]] =
        dynamicalBasisMatrix (m h) dm * secondQuantMatrixInv (m h) := by
  refine ⟨hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j =>
      hasDerivAt_secondQuantMatrixInv_entry hm hm_pos i j, ?_⟩
  have habs : |m h| = m h := abs_of_pos hm_pos
  have hSqrtRel : (Real.sqrt (m h / 2) : ℂ) = (m h : ℂ) / (Real.sqrt (2 * m h) : ℂ) := by
    have hR : Real.sqrt (m h / 2) = m h / Real.sqrt (2 * m h) := by
      have hMul : Real.sqrt (m h / 2) * Real.sqrt (2 * m h) = m h := by
        rw [← Real.sqrt_mul (by positivity)]
        have hEq : (m h / 2) * (2 * m h) = m h * m h := by ring
        rw [hEq, Real.sqrt_mul_self (le_of_lt hm_pos)]
      exact eq_div_of_mul_eq (Real.sqrt_ne_zero'.mpr (by positivity)) hMul
    exact_mod_cast hR
  have hmC : (m h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hm_pos)
  have hSqrtNe : (Real.sqrt (2 * m h) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by positivity))
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two, secondQuantMatrixInvDeriv,
      secondQuantMatrixInv, dynamicalBasisMatrix, habs, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, hSqrtRel] <;>
    push_cast <;>
    field_simp
  · ring
  · ring_nf; rw [Complex.I_sq]; ring
  · ring
  · ring_nf; rw [Complex.I_sq]; ring

/-! ### Section 3: Bogoliubov Hyperbolic Transformation & Monodromy Matrix -/

/-- Bosonic Bogoliubov coefficient `u(θ, φ) = exp(i θ) cosh φ`. -/
@[expose] noncomputable def bogoliubovU (θ φ : ℝ) : ℂ :=
  Complex.exp (Complex.I * θ) * Real.cosh φ

theorem bogoliubovU_def (θ φ : ℝ) :
    bogoliubovU θ φ = Complex.exp (Complex.I * θ) * Real.cosh φ := rfl

/-- Bosonic Bogoliubov coefficient `v(θ, φ) = exp(i θ) sinh φ`. -/
@[expose] noncomputable def bogoliubovV (θ φ : ℝ) : ℂ :=
  Complex.exp (Complex.I * θ) * Real.sinh φ

theorem bogoliubovV_def (θ φ : ℝ) :
    bogoliubovV θ φ = Complex.exp (Complex.I * θ) * Real.sinh φ := rfl

private lemma normSq_exp_I_mul_real (θ : ℝ) :
    Complex.normSq (Complex.exp (Complex.I * θ)) = 1 := by
  have h := Complex.normSq_eq_norm_sq (Complex.exp (Complex.I * θ))
  have hNorm : ‖Complex.exp (Complex.I * θ)‖ = 1 := by
    rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I θ
  rw [hNorm, one_pow] at h
  exact h

/-- Hyperbolic Lobachevskiy–Gauss–Bolyai normalization `|u|^2 - |v|^2 = 1`. -/
theorem normSq_bogoliubovU_sub_normSq_bogoliubovV (θ φ : ℝ) :
    Complex.normSq (bogoliubovU θ φ) - Complex.normSq (bogoliubovV θ φ) = 1 := by
  rw [bogoliubovU_def, bogoliubovV_def, map_mul, map_mul, normSq_exp_I_mul_real, one_mul, one_mul,
    Complex.normSq_ofReal, Complex.normSq_ofReal, ← sq, ← sq]
  exact Real.cosh_sq_sub_sinh_sq φ

/-- Preservation of canonical commutation relations under a bosonic Bogoliubov transformation
with `|u|^2 - |v|^2 = 1`. -/
theorem bogoliubov_preserves_ccr {A : Type*} [Ring A] [Algebra ℂ A]
    {u v : ℂ} (huv : Complex.normSq u - Complex.normSq v = 1)
    {g gDag : A} (hccr : g * gDag - gDag * g = 1) :
    (u • g + v • gDag) * (star v • g + star u • gDag) -
      (star v • g + star u • gDag) * (u • g + v • gDag) = 1 := by
  have hExpand :
      (u • g + v • gDag) * (star v • g + star u • gDag) -
        (star v • g + star u • gDag) * (u • g + v • gDag) =
      (u * star u - v * star v) • (g * gDag - gDag * g) := by
    simp only [add_mul, mul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
      smul_add, smul_sub, sub_smul]
    rw [mul_comm (star v) u, mul_comm (star u) v, mul_comm (star v) v, mul_comm (star u) u]
    abel_nf
  have hNorm : u * star u - v * star v = 1 := by
    simp only [Complex.star_def, Complex.mul_conj, ← Complex.ofReal_sub, huv, Complex.ofReal_one]
  rw [hExpand, hNorm, hccr, one_smul]

/-- Preservation of canonical commutation relations by the hyperbolic parametrization
`(bogoliubovU θ φ, bogoliubovV θ φ)`. -/
theorem bogoliubovHyperbolic_preserves_ccr {A : Type*} [Ring A] [Algebra ℂ A]
    (θ φ : ℝ) {g gDag : A} (hccr : g * gDag - gDag * g = 1) :
    (bogoliubovU θ φ • g + bogoliubovV θ φ • gDag) *
        (star (bogoliubovV θ φ) • g + star (bogoliubovU θ φ) • gDag) -
      (star (bogoliubovV θ φ) • g + star (bogoliubovU θ φ) • gDag) *
        (bogoliubovU θ φ • g + bogoliubovV θ φ • gDag) = 1 :=
  bogoliubov_preserves_ccr (normSq_bogoliubovU_sub_normSq_bogoliubovV θ φ) hccr

private lemma exp_half_log_eq_sqrt {x : ℝ} (hx : 0 < x) :
    Real.exp ((1 / 2) * Real.log x) = Real.sqrt x := by
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx, mul_comm]

private lemma exp_neg_half_log_eq_sqrt_inv {m mI : ℝ} (hm : 0 < m) (hmI : 0 < mI) :
    Real.exp (-((1 / 2) * Real.log (m / mI))) = Real.sqrt (mI / m) := by
  have h1 : -((1 / 2) * Real.log (m / mI)) = (1 / 2) * Real.log (mI / m) := by
    rw [Real.log_div (ne_of_gt hm) (ne_of_gt hmI), Real.log_div (ne_of_gt hmI) (ne_of_gt hm)]
    ring
  rw [h1, exp_half_log_eq_sqrt (div_pos hmI hm)]

/-- Superfluid coordinate representation of `u` and `v` for `φ = (1/2) log(m / m_I)`. -/
theorem bogoliubov_superfluid_mass_eq {m mI : ℝ} (hm : 0 < m) (hmI : 0 < mI) (θ : ℝ) :
    let φ := (1 / 2) * Real.log (m / mI)
    bogoliubovU θ φ =
        Complex.exp (Complex.I * θ) *
          ((1 / 2 : ℂ) * (Real.sqrt (m / mI) + Real.sqrt (mI / m))) ∧
      bogoliubovV θ φ =
        Complex.exp (Complex.I * θ) *
          ((1 / 2 : ℂ) * (Real.sqrt (m / mI) - Real.sqrt (mI / m))) := by
  intro φ
  have hPos : Real.exp φ = Real.sqrt (m / mI) := exp_half_log_eq_sqrt (div_pos hm hmI)
  have hNeg : Real.exp (-φ) = Real.sqrt (mI / m) := exp_neg_half_log_eq_sqrt_inv hm hmI
  have hCosh : Real.cosh φ = (1 / 2) * (Real.sqrt (m / mI) + Real.sqrt (mI / m)) := by
    rw [Real.cosh_eq, hPos, hNeg]; ring
  have hSinh : Real.sinh φ = (1 / 2) * (Real.sqrt (m / mI) - Real.sqrt (mI / m)) := by
    rw [Real.sinh_eq, hPos, hNeg]; ring
  refine ⟨?_, ?_⟩
  · rw [bogoliubovU_def, hCosh]; push_cast; rfl
  · rw [bogoliubovV_def, hSinh]; push_cast; rfl

/-- Fourth-root identity `(a^2 / b^2)^(1/4) = √(a / b)` for `a > 0, b > 0`. -/
theorem fourthRoot_sq_div_sq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (a ^ 2 / b ^ 2 : ℝ) ^ (1 / 4 : ℝ) = Real.sqrt (a / b) := by
  have hSq : a ^ 2 / b ^ 2 = (a / b) ^ (2 : ℝ) := by
    rw [Real.div_rpow (le_of_lt ha) (le_of_lt hb)]
    norm_num
  rw [hSq, ← Real.rpow_mul (by positivity), Real.sqrt_eq_rpow]
  norm_num

/-- Bogoliubov transformation matrix `U(u, v) = [[u, v], [v^*, u^*]]`. -/
@[expose] def bogoliubovMatrix (u v : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![u, v], ![star v, star u]]

theorem bogoliubovMatrix_def (u v : ℂ) :
    bogoliubovMatrix u v = Matrix.of ![![u, v], ![star v, star u]] := rfl

@[simp] theorem bogoliubovMatrix_apply (u v : ℂ) (i j : Fin 2) :
    bogoliubovMatrix u v i j = ![![u, v], ![star v, star u]] i j := rfl

/-- Monodromy matrix `G(m, m_I, θ)` mapping the static initial-data basis to the dynamical
basis. -/
@[expose] noncomputable def monodromyMatrix (m mI θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  let r₁ : ℂ := (((mI ^ 2 / m ^ 2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ)
  let r₂ : ℂ := (((m ^ 2 / mI ^ 2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ)
  Matrix.of
    ![![(r₁ + r₂) * (Complex.exp (-Complex.I * θ) / 2),
        (r₁ - r₂) * (Complex.exp (Complex.I * θ) / 2)],
      ![(r₁ - r₂) * (Complex.exp (-Complex.I * θ) / 2),
        (r₁ + r₂) * (Complex.exp (Complex.I * θ) / 2)]]

theorem monodromyMatrix_def (m mI θ : ℝ) :
    monodromyMatrix m mI θ =
      let r₁ : ℂ := (((mI ^ 2 / m ^ 2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ)
      let r₂ : ℂ := (((m ^ 2 / mI ^ 2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ)
      Matrix.of
        ![![(r₁ + r₂) * (Complex.exp (-Complex.I * θ) / 2),
            (r₁ - r₂) * (Complex.exp (Complex.I * θ) / 2)],
          ![(r₁ - r₂) * (Complex.exp (-Complex.I * θ) / 2),
            (r₁ + r₂) * (Complex.exp (Complex.I * θ) / 2)]] := rfl

/-- Square-root simplification of `monodromyMatrix` for `m > 0` and `m_I > 0`. -/
theorem monodromyMatrix_eq_sqrt {m mI : ℝ} (hm : 0 < m) (hmI : 0 < mI) (θ : ℝ) :
    monodromyMatrix m mI θ =
      Matrix.of
        ![![((Real.sqrt (mI / m) + Real.sqrt (m / mI) : ℝ) : ℂ) *
              (Complex.exp (-Complex.I * θ) / 2),
            ((Real.sqrt (mI / m) - Real.sqrt (m / mI) : ℝ) : ℂ) *
              (Complex.exp (Complex.I * θ) / 2)],
          ![((Real.sqrt (mI / m) - Real.sqrt (m / mI) : ℝ) : ℂ) *
              (Complex.exp (-Complex.I * θ) / 2),
            ((Real.sqrt (mI / m) + Real.sqrt (m / mI) : ℝ) : ℂ) *
              (Complex.exp (Complex.I * θ) / 2)]] := by
  rw [monodromyMatrix_def, fourthRoot_sq_div_sq hmI hm, fourthRoot_sq_div_sq hm hmI]
  push_cast; rfl

private lemma sqrt_div_mul_sqrt_div_inv_C {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (Real.sqrt (a / b) : ℂ) * (Real.sqrt (b / a) : ℂ) = 1 := by
  have hR : Real.sqrt (a / b) * Real.sqrt (b / a) = 1 := by
    rw [← Real.sqrt_mul (by positivity)]
    have h1 : (a / b) * (b / a) = 1 := by field_simp
    rw [h1, Real.sqrt_one]
  exact_mod_cast hR

/-- Unimodularity `det G(m, m_I, θ) = 1` for `m > 0, m_I > 0`. -/
theorem monodromyMatrix_det_eq_one {m mI : ℝ} (hm : 0 < m) (hmI : 0 < mI) (θ : ℝ) :
    (monodromyMatrix m mI θ).det = 1 := by
  rw [monodromyMatrix_eq_sqrt hm hmI θ, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hProd := sqrt_div_mul_sqrt_div_inv_C hmI hm
  have hExp : Complex.exp (-Complex.I * θ) * Complex.exp (Complex.I * θ) = 1 := by
    rw [← Complex.exp_add]; simp
  push_cast
  linear_combination (Complex.exp (-Complex.I * θ) * Complex.exp (Complex.I * θ)) * hProd + hExp

/-- Exact inverse identity `U(θ, φ) G(m, m_I, θ) = I_2` at `φ = (1/2) log(m / m_I)`. -/
theorem bogoliubovMatrix_mul_monodromyMatrix {m mI : ℝ} (hm : 0 < m) (hmI : 0 < mI) (θ : ℝ) :
    bogoliubovMatrix (bogoliubovU θ ((1 / 2) * Real.log (m / mI)))
        (bogoliubovV θ ((1 / 2) * Real.log (m / mI))) *
      monodromyMatrix m mI θ = 1 := by
  obtain ⟨hU, hV⟩ := bogoliubov_superfluid_mass_eq hm hmI θ
  rw [monodromyMatrix_eq_sqrt hm hmI θ, bogoliubovMatrix_def, hU, hV]
  have hStarU :
      star (Complex.exp (Complex.I * θ) *
          ((1 / 2 : ℂ) * (Real.sqrt (m / mI) + Real.sqrt (mI / m)))) =
        Complex.exp (-Complex.I * θ) *
          ((1 / 2 : ℂ) * (Real.sqrt (m / mI) + Real.sqrt (mI / m))) := by
    simp only [map_mul, map_add, map_div₀, map_one, map_ofNat, Complex.star_def,
      ← Complex.exp_conj, Complex.conj_I, Complex.conj_ofReal]
  have hStarV :
      star (Complex.exp (Complex.I * θ) *
          ((1 / 2 : ℂ) * (Real.sqrt (m / mI) - Real.sqrt (mI / m)))) =
        Complex.exp (-Complex.I * θ) *
          ((1 / 2 : ℂ) * (Real.sqrt (m / mI) - Real.sqrt (mI / m))) := by
    simp only [map_mul, map_sub, map_div₀, map_one, map_ofNat, Complex.star_def,
      ← Complex.exp_conj, Complex.conj_I, Complex.conj_ofReal]
  rw [hStarU, hStarV]
  have hProd := sqrt_div_mul_sqrt_div_inv_C hm hmI
  have hExp1 : Complex.exp (Complex.I * θ) * Complex.exp (-Complex.I * θ) = 1 := by
    rw [← Complex.exp_add]; simp
  have hExp2 : Complex.exp (-Complex.I * θ) * Complex.exp (Complex.I * θ) = 1 := by
    rw [← Complex.exp_add]; simp
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.one_apply] <;>
    push_cast
  · linear_combination (Complex.exp (Complex.I * θ) * Complex.exp (-Complex.I * θ)) * hProd + hExp1
  · ring
  · ring
  · linear_combination (Complex.exp (-Complex.I * θ) * Complex.exp (Complex.I * θ)) * hProd + hExp2

private lemma inv_sqrt_two_m_mul_sqrt_div_C {m mI : ℝ} (hm : 0 < m) (hmI : 0 < mI) :
    ((1 / Real.sqrt (2 * m) : ℝ) : ℂ) * (Real.sqrt (mI / m) : ℂ) =
      ((1 / Real.sqrt (2 * mI) * Real.sqrt (mI ^ 2 / m ^ 2) : ℝ) : ℂ) := by
  have hR : (1 / Real.sqrt (2 * m)) * Real.sqrt (mI / m) =
      (1 / Real.sqrt (2 * mI)) * Real.sqrt (mI ^ 2 / m ^ 2) := by
    have h1 : Real.sqrt (mI ^ 2 / m ^ 2) = mI / m := by
      have hEq : mI ^ 2 / m ^ 2 = (mI / m) ^ 2 := by ring
      rw [hEq, Real.sqrt_sq (by positivity)]
    rw [h1, Real.sqrt_div (le_of_lt hmI), Real.sqrt_mul (by norm_num), Real.sqrt_mul (by norm_num)]
    have hmS : Real.sqrt m ≠ 0 := Real.sqrt_ne_zero'.mpr hm
    have hmIS : Real.sqrt mI ≠ 0 := Real.sqrt_ne_zero'.mpr hmI
    have h2S : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    field_simp
    rw [Real.sq_sqrt (le_of_lt hmI), Real.sq_sqrt (le_of_lt hm)]
    ring
  exact_mod_cast hR

private lemma sqrt_half_m_mul_sqrt_div_C {m mI : ℝ} (hm : 0 < m) (hmI : 0 < mI) :
    (Real.sqrt (m / 2) : ℂ) * (Real.sqrt (m / mI) : ℂ) =
      ((m / Real.sqrt (2 * mI) : ℝ) : ℂ) := by
  have hR : Real.sqrt (m / 2) * Real.sqrt (m / mI) = m / Real.sqrt (2 * mI) := by
    rw [Real.sqrt_div (le_of_lt hm), Real.sqrt_div (le_of_lt hm), Real.sqrt_mul (by norm_num)]
    have h2S : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    have hmIS : Real.sqrt mI ≠ 0 := Real.sqrt_ne_zero'.mpr hmI
    field_simp
    rw [Real.sq_sqrt (le_of_lt hm)]
  exact_mod_cast hR

/-- Exact matrix product `Q(m) G(m, m_I, θ)` for `m > 0, m_I > 0`. -/
theorem secondQuantMatrix_mul_monodromyMatrix {m mI : ℝ} (hm : 0 < m) (hmI : 0 < mI) (θ : ℝ) :
    secondQuantMatrix m * monodromyMatrix m mI θ =
      Matrix.of
        ![![((1 / Real.sqrt (2 * mI) * Real.sqrt (mI ^ 2 / m ^ 2) : ℝ) : ℂ) *
              Complex.exp (-Complex.I * θ),
            ((1 / Real.sqrt (2 * mI) * Real.sqrt (mI ^ 2 / m ^ 2) : ℝ) : ℂ) *
              Complex.exp (Complex.I * θ)],
          ![-Complex.I * ((m / Real.sqrt (2 * mI) : ℝ) : ℂ) * Complex.exp (-Complex.I * θ),
            Complex.I * ((m / Real.sqrt (2 * mI) : ℝ) : ℂ) * Complex.exp (Complex.I * θ)]] := by
  have habs : |m| = m := abs_of_pos hm
  have hRow0 := inv_sqrt_two_m_mul_sqrt_div_C hm hmI
  have hRow1 := sqrt_half_m_mul_sqrt_div_C hm hmI
  push_cast at hRow0 hRow1
  rw [secondQuantMatrix_def, monodromyMatrix_eq_sqrt hm hmI θ, habs]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one] <;>
    push_cast
  · linear_combination Complex.exp (-Complex.I * θ) * hRow0
  · linear_combination Complex.exp (Complex.I * θ) * hRow0
  · linear_combination -Complex.I * Complex.exp (-Complex.I * θ) * hRow1
  · linear_combination Complex.I * Complex.exp (Complex.I * θ) * hRow1

/-- Factor-of-2 discrepancy in the field operator coefficient: the exact `(0, 0)` entry of
`Q(m) G(m, m_I, θ)` equals `2` times the coefficient written in the source's field operator
formula, and the two expressions are unequal for `m > 0, m_I > 0`. -/
theorem fieldOperator_factor_discrepancy {m mI : ℝ} (hm : 0 < m) (hmI : 0 < mI) (θ : ℝ) :
    let paperCoeff : ℂ :=
      ((1 / (2 * Real.sqrt (2 * mI)) * Real.sqrt (mI ^ 2 / m ^ 2) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * θ)
    (secondQuantMatrix m * monodromyMatrix m mI θ) 0 0 = 2 * paperCoeff ∧
      (secondQuantMatrix m * monodromyMatrix m mI θ) 0 0 ≠ paperCoeff := by
  intro paperCoeff
  rw [secondQuantMatrix_mul_monodromyMatrix hm hmI θ]
  simp only [Matrix.of_apply, Matrix.cons_val_zero]
  have hRel :
      ((1 / Real.sqrt (2 * mI) * Real.sqrt (mI ^ 2 / m ^ 2) : ℝ) : ℂ) *
          Complex.exp (-Complex.I * θ) = 2 * paperCoeff := by
    dsimp [paperCoeff]; push_cast; ring
  have hNe : paperCoeff ≠ 0 := by
    dsimp [paperCoeff]
    have hPos : (0 : ℝ) < 1 / (2 * Real.sqrt (2 * mI)) * Real.sqrt (mI ^ 2 / m ^ 2) := by
      positivity
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt hPos)) (Complex.exp_ne_zero _)
  refine ⟨hRel, fun hEq => hNe ?_⟩
  have hSub : (2 : ℂ) * paperCoeff - paperCoeff = paperCoeff := by ring
  rw [← hRel, hEq, sub_self] at hSub
  exact hSub.symm

/-- Exact first-order ODE satisfied by the superfluid Bogoliubov vector
`(u(t), v(t)) = (e^{i θ(t)} cosh φ(t), e^{i θ(t)} sinh φ(t))` for differentiable `θ, φ`. -/
theorem hasDerivAt_bogoliubovVec {θ φ : ℝ → ℝ} {dθ dφ h : ℝ}
    (hθ : HasDerivAt θ dθ h) (hφ : HasDerivAt φ dφ h) :
    HasDerivAt (fun t => ![bogoliubovU (θ t) (φ t), bogoliubovV (θ t) (φ t)])
      ((Matrix.of ![![Complex.I * dθ, (dφ : ℂ)], ![(dφ : ℂ), Complex.I * dθ]]).mulVec
        ![bogoliubovU (θ h) (φ h), bogoliubovV (θ h) (φ h)]) h := by
  have hExp : HasDerivAt (fun t => Complex.exp (Complex.I * θ t))
      (Complex.exp (Complex.I * θ h) * (Complex.I * dθ)) h :=
    (Complex.hasDerivAt_exp _).comp h (hθ.ofReal_comp.const_mul Complex.I)
  have hCosh : HasDerivAt (fun t => (Real.cosh (φ t) : ℂ))
      (((Real.sinh (φ h) * dφ : ℝ) : ℂ)) h :=
    ((Real.hasDerivAt_cosh (φ h)).comp h hφ).ofReal_comp
  have hSinh : HasDerivAt (fun t => (Real.sinh (φ t) : ℂ))
      (((Real.cosh (φ h) * dφ : ℝ) : ℂ)) h :=
    ((Real.hasDerivAt_sinh (φ h)).comp h hφ).ofReal_comp
  have hU : HasDerivAt (fun t => bogoliubovU (θ t) (φ t))
      (Complex.I * dθ * bogoliubovU (θ h) (φ h) + (dφ : ℂ) * bogoliubovV (θ h) (φ h)) h := by
    refine (hExp.mul hCosh).congr_deriv ?_
    simp only [bogoliubovU_def, bogoliubovV_def]; push_cast; ring
  have hV : HasDerivAt (fun t => bogoliubovV (θ t) (φ t))
      ((dφ : ℂ) * bogoliubovU (θ h) (φ h) + Complex.I * dθ * bogoliubovV (θ h) (φ h)) h := by
    refine (hExp.mul hSinh).congr_deriv ?_
    simp only [bogoliubovU_def, bogoliubovV_def]; push_cast; ring
  have hVec :
      (Matrix.of ![![Complex.I * dθ, (dφ : ℂ)], ![(dφ : ℂ), Complex.I * dθ]]).mulVec
          ![bogoliubovU (θ h) (φ h), bogoliubovV (θ h) (φ h)] =
        ![Complex.I * dθ * bogoliubovU (θ h) (φ h) + (dφ : ℂ) * bogoliubovV (θ h) (φ h),
          (dφ : ℂ) * bogoliubovU (θ h) (φ h) + Complex.I * dθ * bogoliubovV (θ h) (φ h)] := by
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct]
  rw [hVec, hasDerivAt_pi]
  intro i
  fin_cases i
  · simpa using hU
  · simpa using hV

/-- Non-satisfaction of the source Bogoliubov ODE: when `mVal ≠ 0` and `φ ≠ 0`, the superfluid
ansatz `(u, v) = (e^{iθ} cosh φ, e^{iθ} sinh φ)` never satisfies `(u', v')^T = A (u, v)^T`
with `A = dynamicalBasisMatrix mVal dm` for any derivatives `(dθ, dφ)`. -/
theorem bogoliubovAnsatz_ne_dynamicalBasisMatrix (θ φ dθ dφ mVal dm : ℝ)
    (hm : mVal ≠ 0) (hφ : φ ≠ 0) :
    (Matrix.of ![![Complex.I * dθ, (dφ : ℂ)], ![(dφ : ℂ), Complex.I * dθ]]).mulVec
        ![bogoliubovU θ φ, bogoliubovV θ φ] ≠
      (dynamicalBasisMatrix mVal dm).mulVec ![bogoliubovU θ φ, bogoliubovV θ φ] := by
  intro hEq
  have hRow0 := congrFun hEq 0
  have hRow1 := congrFun hEq 1
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, dynamicalBasisMatrix, bogoliubovU_def, bogoliubovV_def] at hRow0 hRow1
  have hExpNe : Complex.exp (Complex.I * θ) ≠ 0 := Complex.exp_ne_zero _
  have hDiv0 :
      Complex.I * dθ * Real.cosh φ + (dφ : ℂ) * Real.sinh φ =
        -Complex.I * mVal * Real.cosh φ + ((dm / (2 * mVal) : ℝ) : ℂ) * Real.sinh φ := by
    apply mul_left_cancel₀ hExpNe; linear_combination hRow0
  have hDiv1 :
      (dφ : ℂ) * Real.cosh φ + Complex.I * dθ * Real.sinh φ =
        ((dm / (2 * mVal) : ℝ) : ℂ) * Real.cosh φ + Complex.I * mVal * Real.sinh φ := by
    apply mul_left_cancel₀ hExpNe; linear_combination hRow1
  have hIm0 := congrArg Complex.im hDiv0
  have hIm1 := congrArg Complex.im hDiv1
  simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.neg_im, Complex.neg_re, zero_mul, add_zero, one_mul, zero_add,
    mul_zero] at hIm0 hIm1
  have hCoshPos : 0 < Real.cosh φ := Real.cosh_pos φ
  have hdθ : dθ = -mVal := by nlinarith
  have hSinhNe : Real.sinh φ ≠ 0 := mt Real.sinh_eq_zero.mp hφ
  rw [hdθ] at hIm1
  have hZero : mVal * Real.sinh φ = 0 := by linarith
  exact (mul_eq_zero.mp hZero).elim hm hSinhNe

/-! ### Section 4: Fock Vacuum States & Multi-Quantum Correlators -/

/-- Abstract algebraic Fock vacuum state in an associative `ℂ`-algebra `A`, consisting of
annihilation and creation operators `a, a^†` satisfying `[a, a^†] = 1` and a `ℂ`-linear vacuum
expectation functional `ω` annihilating right-multiples of `a` and left-multiples of `a^†`. -/
@[ext]
structure FockVacuumState (A : Type*) [Ring A] [Algebra ℂ A] where
  /-- Annihilation operator `a`. -/
  annihilator : A
  /-- Creation operator `a^†`. -/
  creator : A
  /-- Vacuum expectation functional `x ↦ ⟨0 | x | 0⟩`. -/
  state : A →ₗ[ℂ] ℂ
  /-- Canonical commutation relation `a a^† - a^† a = 1`. -/
  ccr : annihilator * creator - creator * annihilator = 1
  /-- Right annihilation of the ket vacuum: `ω(x a) = 0`. -/
  state_mul_annihilator : ∀ x : A, state (x * annihilator) = 0
  /-- Left annihilation of the bra vacuum: `ω(a^† x) = 0`. -/
  state_creator_mul : ∀ x : A, state (creator * x) = 0

attribute [simp] FockVacuumState.state_mul_annihilator FockVacuumState.state_creator_mul

@[simp]
theorem FockVacuumState.state_annihilator {A : Type*} [Ring A] [Algebra ℂ A]
    (F : FockVacuumState A) : F.state F.annihilator = 0 := by
  simpa using F.state_mul_annihilator 1

@[simp]
theorem FockVacuumState.state_creator {A : Type*} [Ring A] [Algebra ℂ A]
    (F : FockVacuumState A) : F.state F.creator = 0 := by
  simpa using F.state_creator_mul 1

@[simp]
theorem FockVacuumState.state_annihilator_mul_creator {A : Type*} [Ring A] [Algebra ℂ A]
    (F : FockVacuumState A) : F.state (F.annihilator * F.creator) = F.state 1 := by
  rw [eq_add_of_sub_eq' F.ccr, map_add, F.state_creator_mul, zero_add]

theorem FockVacuumState.state_mul_annihilator_pow {A : Type*} [Ring A] [Algebra ℂ A]
    (F : FockVacuumState A) {n : ℕ} (hn : 0 < n) (x : A) :
    F.state (x * F.annihilator ^ n) = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  rw [pow_succ, ← mul_assoc, F.state_mul_annihilator]

theorem FockVacuumState.state_creator_pow_mul {A : Type*} [Ring A] [Algebra ℂ A]
    (F : FockVacuumState A) {n : ℕ} (hn : 0 < n) (x : A) :
    F.state (F.creator ^ n * x) = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  rw [pow_succ', mul_assoc, F.state_creator_mul]

/-- Concrete Fock vacuum state with vacuum normalization `v : ℂ` on the infinite-dimensional
polynomial algebra `Module.End ℂ (Polynomial ℂ)`, with `a = d/dX`, `a^† = X · -`, and
`ω(T) = v · (T 1).coeff 0`. -/
@[expose] noncomputable def scaledPolyFockVacuumState (v : ℂ) :
    FockVacuumState (Module.End ℂ (Polynomial ℂ)) where
  annihilator := (Polynomial.derivative : Polynomial ℂ →ₗ[ℂ] Polynomial ℂ)
  creator := LinearMap.mulLeft ℂ (Polynomial.X : Polynomial ℂ)
  state :=
    { toFun := fun T => v * (T 1).coeff 0
      map_add' := fun T₁ T₂ => by
        simp only [LinearMap.add_apply, Polynomial.coeff_add]; ring
      map_smul' := fun c T => by
        simp only [LinearMap.smul_apply, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul,
          RingHom.id_apply]
        ring }
  ccr := LinearMap.ext fun p => by
    change Polynomial.derivative (Polynomial.X * p) - Polynomial.X * Polynomial.derivative p = p
    rw [Polynomial.derivative_mul, Polynomial.derivative_X, one_mul, add_sub_cancel_right]
  state_mul_annihilator := fun T => by
    change v * (T (Polynomial.derivative (1 : Polynomial ℂ))).coeff 0 = 0
    rw [Polynomial.derivative_one, LinearMap.map_zero T]
    exact mul_zero v
  state_creator_mul := fun T => by
    change v * (Polynomial.X * T 1).coeff 0 = 0
    rw [Polynomial.coeff_X_mul_zero, mul_zero]

/-- Unit-normalized Fock vacuum state on `Module.End ℂ (Polynomial ℂ)`. -/
@[expose] noncomputable def polyFockVacuumState : FockVacuumState (Module.End ℂ (Polynomial ℂ)) :=
  scaledPolyFockVacuumState 1

@[simp] theorem scaledPolyFockVacuumState_annihilator (v : ℂ) :
    (scaledPolyFockVacuumState v).annihilator =
      (Polynomial.derivative : Polynomial ℂ →ₗ[ℂ] Polynomial ℂ) := rfl

@[simp] theorem scaledPolyFockVacuumState_creator (v : ℂ) :
    (scaledPolyFockVacuumState v).creator = LinearMap.mulLeft ℂ (Polynomial.X : Polynomial ℂ) := rfl

@[simp] theorem scaledPolyFockVacuumState_state_apply (v : ℂ) (T : Module.End ℂ (Polynomial ℂ)) :
    (scaledPolyFockVacuumState v).state T = v * (T 1).coeff 0 := rfl

theorem scaledPolyFockVacuumState_state_one (v : ℂ) :
    (scaledPolyFockVacuumState v).state 1 = v := by simp

@[simp] theorem polyFockVacuumState_state_one :
    polyFockVacuumState.state 1 = 1 := by simp [polyFockVacuumState]

/-- Bosonic Weyl-algebra commutation identity `a (a^†)^(n+1) = (a^†)^(n+1) a + (n+1) (a^†)^n`. -/
theorem annihilator_mul_creator_pow_succ {A : Type*} [Ring A] [Algebra ℂ A]
    (F : FockVacuumState A) (n : ℕ) :
    F.annihilator * F.creator ^ (n + 1) =
      F.creator ^ (n + 1) * F.annihilator + ((n + 1 : ℕ) : ℂ) • F.creator ^ n := by
  have hStep : F.annihilator * F.creator = F.creator * F.annihilator + 1 :=
    eq_add_of_sub_eq' F.ccr
  induction n with
  | zero => simpa using hStep
  | succ n ih =>
    calc
      F.annihilator * F.creator ^ (n + 2)
        = (F.annihilator * F.creator ^ (n + 1)) * F.creator := by rw [pow_succ, mul_assoc]
      _ = (F.creator ^ (n + 1) * F.annihilator + ((n + 1 : ℕ) : ℂ) • F.creator ^ n) *
            F.creator := by rw [ih]
      _ = F.creator ^ (n + 1) * (F.annihilator * F.creator) +
            ((n + 1 : ℕ) : ℂ) • F.creator ^ (n + 1) := by
            rw [add_mul, mul_assoc, Algebra.smul_mul_assoc, ← pow_succ]
      _ = F.creator ^ (n + 1) * (F.creator * F.annihilator + 1) +
            ((n + 1 : ℕ) : ℂ) • F.creator ^ (n + 1) := by rw [hStep]
      _ = F.creator ^ (n + 2) * F.annihilator + ((n + 2 : ℕ) : ℂ) • F.creator ^ (n + 1) := by
            rw [mul_add, mul_one, ← mul_assoc, ← pow_succ, add_assoc]
            congr 1
            push_cast
            module

/-- Commutation identity `a (a^†)^n = (a^†)^n a + n (a^†)^(n - 1)` for `n ≥ 1`. -/
theorem annihilator_mul_creator_pow {A : Type*} [Ring A] [Algebra ℂ A]
    (F : FockVacuumState A) {n : ℕ} (hn : 1 ≤ n) :
    F.annihilator * F.creator ^ n =
      F.creator ^ n * F.annihilator + (n : ℂ) • F.creator ^ (n - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  simpa using annihilator_mul_creator_pow_succ F k

private lemma fockVacuum_step {A : Type*} [Ring A] [Algebra ℂ A]
    (F : FockVacuumState A) (n' n : ℕ) :
    F.state (F.annihilator ^ (n' + 1) * F.creator ^ (n + 1)) =
      ((n + 1 : ℕ) : ℂ) * F.state (F.annihilator ^ n' * F.creator ^ n) := by
  rw [pow_succ, mul_assoc, annihilator_mul_creator_pow_succ, mul_add, ← mul_assoc,
    Algebra.mul_smul_comm, map_add, F.state_mul_annihilator, zero_add, map_smul, smul_eq_mul]

/-- Multi-quantum diagonal Fock expectation value `⟨0 | a^n (a^†)^n | 0⟩ = n! ⟨0 | 0⟩`. -/
theorem fockVacuum_annihilator_pow_mul_creator_pow {A : Type*} [Ring A] [Algebra ℂ A]
    (F : FockVacuumState A) (n : ℕ) :
    F.state (F.annihilator ^ n * F.creator ^ n) = (Nat.factorial n : ℂ) * F.state 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [fockVacuum_step F, ih, Nat.factorial_succ]
    push_cast; ring

/-- Off-diagonal orthogonality `⟨0 | a^{n'} (a^†)^n | 0⟩ = 0` for `n' ≠ n`. -/
theorem fockVacuum_off_diagonal_zero {A : Type*} [Ring A] [Algebra ℂ A]
    (F : FockVacuumState A) : ∀ {n' n : ℕ}, n' ≠ n →
    F.state (F.annihilator ^ n' * F.creator ^ n) = 0 := by
  intro n'
  induction n' with
  | zero =>
    intro n hne
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hne.symm
    rw [pow_zero, one_mul, pow_succ', F.state_creator_mul]
  | succ n' ih =>
    intro n hne
    cases n with
    | zero => rw [pow_zero, mul_one, pow_succ, F.state_mul_annihilator]
    | succ n =>
      rw [fockVacuum_step, ih (fun h => hne (congrArg Nat.succ h)), mul_zero]

/-- Explicit `n = 2` counterexample on `polyFockVacuumState` refuting the source's operator
commutativity claim `a^n (a^†)^n = (a a^†)^n`: `ω(a^2 (a^†)^2) = 2` whereas `ω((a a^†)^2) = 1`. -/
theorem fock_n2_correlator_counterexample :
    polyFockVacuumState.state
        (polyFockVacuumState.annihilator ^ 2 * polyFockVacuumState.creator ^ 2) = 2 ∧
      polyFockVacuumState.state
        ((polyFockVacuumState.annihilator * polyFockVacuumState.creator) ^ 2) = 1 := by
  constructor
  · rw [fockVacuum_annihilator_pow_mul_creator_pow, polyFockVacuumState_state_one, mul_one]
    norm_num
  · set a := polyFockVacuumState.annihilator
    set c := polyFockVacuumState.creator
    have hStep : a * c = c * a + 1 := eq_add_of_sub_eq' polyFockVacuumState.ccr
    have hSq : (a * c) ^ 2 = c * (a * c * a) + c * a + a * c := by
      rw [sq]
      conv_lhs => lhs; rw [hStep]
      rw [add_mul, one_mul]
      conv_lhs => lhs; rw [mul_assoc]; rhs; rw [hStep]
      rw [mul_add, mul_one, mul_add]
      conv_lhs => lhs; lhs; rhs; rw [← mul_assoc]
    rw [hSq, map_add, map_add, polyFockVacuumState.state_creator_mul,
      polyFockVacuumState.state_creator_mul, zero_add, zero_add,
      polyFockVacuumState.state_annihilator_mul_creator, polyFockVacuumState_state_one]

/-- Field operator as written in the source paper. -/
@[expose] noncomputable def paperFieldOperator {A : Type*} [Ring A] [Algebra ℂ A]
    (m : ℝ → ℝ) (mI : ℝ) (θ : ℝ → ℝ) (g gDag : A) (h : ℝ) : A :=
  ((1 / (2 * Real.sqrt (2 * mI)) * Real.sqrt (mI ^ 2 / m h ^ 2) : ℝ) : ℂ) •
    (Complex.exp (-Complex.I * θ h) • g + Complex.exp (Complex.I * θ h) • gDag)

/-- Vacuum expectation value of `Ψ[h]^2` for `paperFieldOperator` is `m_I / (8 m(h)^2) · ⟨0 | 0⟩`
rather than `0`, refuting `Ψ[h]^2 |0⟩ = c(h)^2 (G_I^†)^2 |0⟩` whenever `m_I > 0`, `m(h) ≠ 0`, and
`⟨0 | 0⟩ ≠ 0`. -/
theorem fieldOperator_sq_vacuum_discrepancy {A : Type*} [Ring A] [Algebra ℂ A]
    (F : FockVacuumState A) (m : ℝ → ℝ) {mI : ℝ} (hmI : 0 < mI)
    (θ : ℝ → ℝ) {h : ℝ} (hmh : m h ≠ 0) (hState : F.state 1 ≠ 0) :
    let c : ℂ := ((1 / (2 * Real.sqrt (2 * mI)) * Real.sqrt (mI ^ 2 / m h ^ 2) : ℝ) : ℂ) *
      Complex.exp (Complex.I * θ h)
    F.state (paperFieldOperator m mI θ F.annihilator F.creator h ^ 2) =
        ((mI / (8 * m h ^ 2) : ℝ) : ℂ) * F.state 1 ∧
      F.state (paperFieldOperator m mI θ F.annihilator F.creator h ^ 2) ≠
        c ^ 2 * F.state (F.creator ^ 2) := by
  intro c
  let r : ℂ := ((1 / (2 * Real.sqrt (2 * mI)) * Real.sqrt (mI ^ 2 / m h ^ 2) : ℝ) : ℂ)
  have hOp : paperFieldOperator m mI θ F.annihilator F.creator h =
      (r * Complex.exp (-Complex.I * θ h)) • F.annihilator +
        (r * Complex.exp (Complex.I * θ h)) • F.creator := by
    rw [paperFieldOperator, smul_add, smul_smul, smul_smul]
  have hExp : Complex.exp (-Complex.I * θ h) * Complex.exp (Complex.I * θ h) = 1 := by
    rw [← Complex.exp_add]; simp
  have hSq : paperFieldOperator m mI θ F.annihilator F.creator h ^ 2 =
      (r ^ 2 * Complex.exp (-Complex.I * θ h) ^ 2) • (F.annihilator * F.annihilator) +
      r ^ 2 • (F.annihilator * F.creator) +
      r ^ 2 • (F.creator * F.annihilator) +
      (r ^ 2 * Complex.exp (Complex.I * θ h) ^ 2) • (F.creator * F.creator) := by
    rw [hOp, sq, add_mul, mul_add, mul_add]
    simp only [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
    have h1 : (r * Complex.exp (-Complex.I * θ h)) * (r * Complex.exp (-Complex.I * θ h)) =
        r ^ 2 * Complex.exp (-Complex.I * θ h) ^ 2 := by ring
    have h2 : (r * Complex.exp (-Complex.I * θ h)) * (r * Complex.exp (Complex.I * θ h)) =
        r ^ 2 := by linear_combination r ^ 2 * hExp
    have h3 : (r * Complex.exp (Complex.I * θ h)) * (r * Complex.exp (-Complex.I * θ h)) =
        r ^ 2 := by linear_combination r ^ 2 * hExp
    have h4 : (r * Complex.exp (Complex.I * θ h)) * (r * Complex.exp (Complex.I * θ h)) =
        r ^ 2 * Complex.exp (Complex.I * θ h) ^ 2 := by ring
    rw [h1, h2, h3, h4]
    abel_nf
  have hrSq : r ^ 2 = ((mI / (8 * m h ^ 2) : ℝ) : ℂ) := by
    have hR : (1 / (2 * Real.sqrt (2 * mI)) * Real.sqrt (mI ^ 2 / m h ^ 2)) ^ 2 =
        mI / (8 * m h ^ 2) := by
      rw [mul_pow, div_pow, one_pow, mul_pow, Real.sq_sqrt (by positivity),
        Real.sq_sqrt (by positivity)]
      have hmINe : mI ≠ 0 := ne_of_gt hmI
      field_simp
      ring
    rw [← Complex.ofReal_pow, hR]
  have hVal : F.state (paperFieldOperator m mI θ F.annihilator F.creator h ^ 2) =
      ((mI / (8 * m h ^ 2) : ℝ) : ℂ) * F.state 1 := by
    rw [hSq, map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul,
      F.state_mul_annihilator, F.state_annihilator_mul_creator, F.state_creator_mul,
      F.state_creator_mul, smul_zero, smul_zero, smul_zero, zero_add, add_zero, add_zero,
      hrSq, smul_eq_mul]
  refine ⟨hVal, ?_⟩
  have hZero : c ^ 2 * F.state (F.creator ^ 2) = 0 := by
    rw [pow_two F.creator, F.state_creator_mul, mul_zero]
  rw [hVal, hZero]
  have hCoeffNe : ((mI / (8 * m h ^ 2) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr
      (div_ne_zero (ne_of_gt hmI) (mul_ne_zero (by norm_num) (pow_ne_zero 2 hmh)))
  exact mul_ne_zero hCoeffNe hState

/-- Generalized `(n', n)` space-quantum-state two-point correlator `⟨n', h' | h, n⟩` defined from
the Fock vacuum expectation value `⟨0 | a^{n'} (a^†)^n | 0⟩`. -/
@[expose] noncomputable def spaceQuantumCorrelator {A : Type*} [Ring A] [Algebra ℂ A]
    (F : FockVacuumState A) (m : ℝ → ℝ) (mI : ℝ) (θ : ℝ → ℝ)
    (n' : ℕ) (h' h : ℝ) (n : ℕ) : ℂ :=
  ((Real.sqrt mI / (2 * Real.sqrt 2) : ℝ) : ℂ) ^ (n' + n) *
    (Complex.exp (-Complex.I * ((n' : ℂ) * θ h' - (n : ℂ) * θ h)) /
      (((m h' : ℂ) ^ n') * ((m h : ℂ) ^ n))) *
    F.state (F.annihilator ^ n' * F.creator ^ n)

theorem spaceQuantumCorrelator_def {A : Type*} [Ring A] [Algebra ℂ A]
    (F : FockVacuumState A) (m : ℝ → ℝ) (mI : ℝ) (θ : ℝ → ℝ)
    (n' : ℕ) (h' h : ℝ) (n : ℕ) :
    spaceQuantumCorrelator F m mI θ n' h' h n =
      ((Real.sqrt mI / (2 * Real.sqrt 2) : ℝ) : ℂ) ^ (n' + n) *
        (Complex.exp (-Complex.I * ((n' : ℂ) * θ h' - (n : ℂ) * θ h)) /
          (((m h' : ℂ) ^ n') * ((m h : ℂ) ^ n))) *
        F.state (F.annihilator ^ n' * F.creator ^ n) := rfl

private lemma sqrt_mI_div_two_sqrt_two_sq {mI : ℝ} (hmI : 0 < mI) :
    ((Real.sqrt mI / (2 * Real.sqrt 2) : ℝ) : ℂ) ^ 2 = (mI / 8 : ℂ) := by
  have hR : (Real.sqrt mI / (2 * Real.sqrt 2)) ^ 2 = mI / 8 := by
    rw [div_pow, mul_pow, Real.sq_sqrt (le_of_lt hmI)]
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    rw [h2]; ring
  exact_mod_cast hR

/-- Initial-data normalization `⟨1, h_I | h_I, 1⟩ = 1` when `m(h_I) = m_I > 0` and
`⟨0 | 0⟩ = 8 m_I`. -/
theorem spaceQuantumCorrelator_initial_one {A : Type*} [Ring A] [Algebra ℂ A]
    (F : FockVacuumState A) {m : ℝ → ℝ} {mI hI : ℝ} (hmI : 0 < mI)
    (hm_init : m hI = mI) (hNorm : F.state 1 = (8 * mI : ℂ)) (θ : ℝ → ℝ) :
    spaceQuantumCorrelator F m mI θ 1 hI hI 1 = 1 := by
  rw [spaceQuantumCorrelator_def]
  simp only [Nat.reduceAdd, pow_one, Nat.cast_one, one_mul, sub_self, mul_zero, Complex.exp_zero,
    F.state_annihilator_mul_creator, hNorm, hm_init, sqrt_mI_div_two_sqrt_two_sq hmI]
  have hmIC : (mI : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hmI)
  field_simp

/-- Diagonal one-point correlator identity `⟨1, h | h, 1⟩ = m_I^2 / m(h)^2`. -/
theorem spaceQuantumCorrelator_one_one {A : Type*} [Ring A] [Algebra ℂ A]
    (F : FockVacuumState A) (m : ℝ → ℝ) {mI : ℝ} (hmI : 0 < mI)
    (hNorm : F.state 1 = (8 * mI : ℂ)) (θ : ℝ → ℝ) (h : ℝ) :
    spaceQuantumCorrelator F m mI θ 1 h h 1 = ((mI ^ 2 / m h ^ 2 : ℝ) : ℂ) := by
  rw [spaceQuantumCorrelator_def]
  simp only [Nat.reduceAdd, pow_one, Nat.cast_one, one_mul, sub_self, mul_zero, Complex.exp_zero,
    F.state_annihilator_mul_creator, hNorm, sqrt_mI_div_two_sqrt_two_sq hmI]
  push_cast; ring

/-- Coincident-point multi-quantum correlator identity expressing `⟨n', h | h, n⟩` in terms of
`⟨1, h | h, 1⟩ / ⟨0 | 0⟩` and `⟨0 | a^{n'} (a^†)^n | 0⟩`. -/
theorem spaceQuantumCorrelator_diag {A : Type*} [Ring A] [Algebra ℂ A]
    (F : FockVacuumState A) (m : ℝ → ℝ) {mI : ℝ} (hmI : 0 < mI)
    (hNorm : F.state 1 = (8 * mI : ℂ)) (θ : ℝ → ℝ) (h : ℝ) (n' n : ℕ) :
    spaceQuantumCorrelator F m mI θ n' h h n =
      (spaceQuantumCorrelator F m mI θ 1 h h 1 / F.state 1) ^ (((n' + n : ℕ) : ℂ) / 2) *
        Complex.exp (-Complex.I * ((n' : ℂ) - (n : ℂ)) * θ h) *
        F.state (F.annihilator ^ n' * F.creator ^ n) := by
  by_cases hne : n' = n
  · subst hne
    rw [spaceQuantumCorrelator_def, spaceQuantumCorrelator_one_one F m hmI hNorm θ h, hNorm]
    have hExp2 : (((n' + n' : ℕ) : ℂ) / 2) = (n' : ℂ) := by push_cast; ring
    rw [hExp2, Complex.cpow_natCast]
    simp only [sub_self, mul_zero, zero_mul, Complex.exp_zero, mul_one]
    congr 1
    have hPow2 : n' + n' = 2 * n' := by omega
    rw [hPow2, pow_mul, sqrt_mI_div_two_sqrt_two_sq hmI]
    have hmIC : (mI : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hmI)
    have hSingle :
        ((mI ^ 2 / m h ^ 2 : ℝ) : ℂ) / (8 * mI : ℂ) =
          (mI / 8 : ℂ) * ((m h : ℂ) ^ 2)⁻¹ := by push_cast; field_simp
    have hDen : ((m h : ℂ) ^ n' * (m h : ℂ) ^ n')⁻¹ = (((m h : ℂ) ^ 2)⁻¹) ^ n' := by
      rw [← pow_add, ← inv_pow, ← two_mul, ← inv_pow, ← pow_mul]
    rw [hSingle, mul_pow, one_div, hDen]
  · rw [spaceQuantumCorrelator_def, fockVacuum_off_diagonal_zero F hne, mul_zero, mul_zero]

/-- Two-point single-quantum correlator identity with integral phase `∫_{h'}^h m(t) dt`. -/
theorem spaceQuantumCorrelator_twoPoint {A : Type*} [Ring A] [Algebra ℂ A]
    (F : FockVacuumState A) {m : ℝ → ℝ} {mI hI h' h : ℝ} (hmI : 0 < mI)
    (hNorm : F.state 1 = (8 * mI : ℂ))
    (hmInt₁ : IntervalIntegrable m MeasureTheory.volume hI h')
    (hmInt₂ : IntervalIntegrable m MeasureTheory.volume h' h) :
    let θ : ℝ → ℝ := fun x => ∫ t in hI..x, m t
    spaceQuantumCorrelator F m mI θ 1 h' h 1 =
      ((mI ^ 2 / (m h' * m h) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (∫ t in h'..h, m t)) := by
  intro θ
  rw [spaceQuantumCorrelator_def]
  simp only [Nat.reduceAdd, pow_one, Nat.cast_one, one_mul, F.state_annihilator_mul_creator, hNorm,
    sqrt_mI_div_two_sqrt_two_sq hmI]
  have hInt : θ h - θ h' = ∫ t in h'..h, m t := by
    have hAdd := intervalIntegral.integral_add_adjacent_intervals hmInt₁ hmInt₂
    change (∫ t in hI..h, m t) - (∫ t in hI..h', m t) = ∫ t in h'..h, m t
    linarith
  have hExp :
      Complex.exp (-Complex.I * ((θ h' : ℂ) - (θ h : ℂ))) =
        Complex.exp (Complex.I * (∫ t in h'..h, m t)) := by
    congr 1; rw [← Complex.ofReal_sub, ← hInt]; push_cast; ring
  rw [hExp]
  have hmIC : (mI : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hmI)
  push_cast; field_simp

/-- Corrected multi-quantum two-point correlator ratio including the `n!` combinatorial factor:
`⟨n, h' | h, n⟩ / ⟨0 | 0⟩ = n! (⟨1, h' | h, 1⟩ / ⟨0 | 0⟩)^n`. -/
theorem spaceQuantumCorrelator_multi_diag {A : Type*} [Ring A] [Algebra ℂ A]
    (F : FockVacuumState A) (m : ℝ → ℝ) {mI : ℝ} (hmI : 0 < mI)
    (hNorm : F.state 1 = (8 * mI : ℂ)) (θ : ℝ → ℝ) (h' h : ℝ) (n : ℕ) :
    spaceQuantumCorrelator F m mI θ n h' h n / F.state 1 =
      (Nat.factorial n : ℂ) *
        (spaceQuantumCorrelator F m mI θ 1 h' h 1 / F.state 1) ^ n := by
  have hZNe : F.state 1 ≠ 0 := by
    rw [hNorm]; exact mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr (ne_of_gt hmI))
  rw [spaceQuantumCorrelator_def, spaceQuantumCorrelator_def,
    fockVacuum_annihilator_pow_mul_creator_pow]
  simp only [Nat.reduceAdd, pow_one, Nat.cast_one]
  rw [F.state_annihilator_mul_creator]
  have hCancel₁ : ∀ c : ℂ, (c * ((Nat.factorial n : ℂ) * F.state 1)) / F.state 1 =
      (Nat.factorial n : ℂ) * c := fun c => by field_simp
  have hCancel₂ : ∀ c : ℂ, (c * F.state 1) / F.state 1 = c := fun c => by field_simp
  rw [hCancel₁, hCancel₂]
  congr 1
  have hPow2 : n + n = 2 * n := by omega
  have hExpN : Complex.exp (-Complex.I * ((n : ℂ) * θ h' - (n : ℂ) * θ h)) =
      Complex.exp (-Complex.I * (1 * (θ h' : ℂ) - 1 * (θ h : ℂ))) ^ n := by
    rw [← Complex.exp_nat_mul]; congr 1; ring
  have hDenN : (m h' : ℂ) ^ n * (m h : ℂ) ^ n = ((m h' : ℂ) * (m h : ℂ)) ^ n :=
    (mul_pow _ _ n).symm
  rw [hPow2, pow_mul, mul_pow, div_pow, hExpN, hDenN]

/-- Self-consistent integral representation of the two-point correlator `⟨1, h' | h, 1⟩` in terms
of the diagonal one-point correlator `⟨1, t | t, 1⟩`. -/
theorem spaceQuantumCorrelator_twoPoint_integral {A : Type*} [Ring A] [Algebra ℂ A]
    (F : FockVacuumState A) {m : ℝ → ℝ} {mI hI h' h : ℝ} (hmI : 0 < mI)
    (hNorm : F.state 1 = (8 * mI : ℂ))
    (hmPos : ∀ t, 0 < m t)
    (hmInt₁ : IntervalIntegrable m MeasureTheory.volume hI h')
    (hmInt₂ : IntervalIntegrable m MeasureTheory.volume h' h) :
    let θ : ℝ → ℝ := fun x => ∫ t in hI..x, m t
    let C₁ : ℝ → ℝ := fun t => (spaceQuantumCorrelator F m mI θ 1 t t 1).re
    spaceQuantumCorrelator F m mI θ 1 h' h 1 =
      (Real.sqrt (C₁ h' * C₁ h) : ℂ) *
        Complex.exp (Complex.I * ((mI * (∫ t in h'..h, 1 / Real.sqrt (C₁ t)) : ℝ) : ℂ)) := by
  intro θ C₁
  have hC₁ : ∀ t, C₁ t = mI ^ 2 / m t ^ 2 := fun t => by
    dsimp [C₁]; rw [spaceQuantumCorrelator_one_one F m hmI hNorm θ t, Complex.ofReal_re]
  have hSqrtC₁ : ∀ t, Real.sqrt (C₁ t) = mI / m t := fun t => by
    rw [hC₁ t]
    have hEq : mI ^ 2 / m t ^ 2 = (mI / m t) ^ 2 := by ring
    rw [hEq, Real.sqrt_sq (div_pos hmI (hmPos t)).le]
  have hPre : Real.sqrt (C₁ h' * C₁ h) = mI ^ 2 / (m h' * m h) := by
    rw [hC₁ h', hC₁ h]
    have hEq : (mI ^ 2 / m h' ^ 2) * (mI ^ 2 / m h ^ 2) = (mI ^ 2 / (m h' * m h)) ^ 2 := by ring
    rw [hEq, Real.sqrt_sq (div_pos (sq_pos_of_pos hmI) (mul_pos (hmPos h') (hmPos h))).le]
  have hIntEq : mI * (∫ t in h'..h, 1 / Real.sqrt (C₁ t)) = ∫ t in h'..h, m t := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => ?_
    rw [hSqrtC₁ t]
    have hmI_ne : mI ≠ 0 := ne_of_gt hmI
    have hmt_ne : m t ≠ 0 := ne_of_gt (hmPos t)
    field_simp
  rw [spaceQuantumCorrelator_twoPoint F hmI hNorm hmInt₁ hmInt₂, hPre, hIntEq]

/-- Monodromy matrix expressed directly in terms of the one-point correlator `c₁ = ⟨1, h | h, 1⟩`
and phase `θ`. -/
@[expose] noncomputable def monodromyMatrixFromCorrelator (c₁ θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  let q : ℂ := ((c₁ ^ (1 / 4 : ℝ) : ℝ) : ℂ)
  let s : ℂ := ((Real.sqrt c₁ : ℝ) : ℂ)
  Matrix.of
    ![![((s + 1) / q) * (Complex.exp (-Complex.I * θ) / 2),
        ((s - 1) / q) * (Complex.exp (Complex.I * θ) / 2)],
      ![((s - 1) / q) * (Complex.exp (-Complex.I * θ) / 2),
        ((s + 1) / q) * (Complex.exp (Complex.I * θ) / 2)]]

theorem monodromyMatrixFromCorrelator_def (c₁ θ : ℝ) :
    monodromyMatrixFromCorrelator c₁ θ =
      let q : ℂ := ((c₁ ^ (1 / 4 : ℝ) : ℝ) : ℂ)
      let s : ℂ := ((Real.sqrt c₁ : ℝ) : ℂ)
      Matrix.of
        ![![((s + 1) / q) * (Complex.exp (-Complex.I * θ) / 2),
            ((s - 1) / q) * (Complex.exp (Complex.I * θ) / 2)],
          ![((s - 1) / q) * (Complex.exp (-Complex.I * θ) / 2),
            ((s + 1) / q) * (Complex.exp (Complex.I * θ) / 2)]] := rfl

private lemma correlator_sqrt_pm_inv {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (s : ℝ) :
    (Real.sqrt (a ^ 2 / b ^ 2) + s) / (a ^ 2 / b ^ 2 : ℝ) ^ (1 / 4 : ℝ) =
      Real.sqrt (a / b) + s * Real.sqrt (b / a) := by
  rw [fourthRoot_sq_div_sq ha hb]
  have hS : Real.sqrt (a ^ 2 / b ^ 2) = a / b := by
    have hEq : a ^ 2 / b ^ 2 = (a / b) ^ 2 := by ring
    rw [hEq, Real.sqrt_sq (by positivity)]
  rw [hS, Real.sqrt_div (le_of_lt ha), Real.sqrt_div (le_of_lt hb)]
  have haS : Real.sqrt a ≠ 0 := Real.sqrt_ne_zero'.mpr ha
  have hbS : Real.sqrt b ≠ 0 := Real.sqrt_ne_zero'.mpr hb
  field_simp
  rw [Real.sq_sqrt (le_of_lt ha), Real.sq_sqrt (le_of_lt hb)]
  ring

/-- Exact agreement between `monodromyMatrix (m h) mI (θ h)` and `monodromyMatrixFromCorrelator`
evaluated at `c₁ = (⟨1, h | h, 1⟩).re`. -/
theorem monodromyMatrix_eq_fromCorrelator {A : Type*} [Ring A] [Algebra ℂ A]
    (F : FockVacuumState A) {m : ℝ → ℝ} {mI : ℝ} (hmI : 0 < mI)
    (hNorm : F.state 1 = (8 * mI : ℂ)) (θ : ℝ → ℝ) {h : ℝ} (hmPos : 0 < m h) :
    let c₁ : ℝ := (spaceQuantumCorrelator F m mI θ 1 h h 1).re
    monodromyMatrix (m h) mI (θ h) = monodromyMatrixFromCorrelator c₁ (θ h) := by
  intro c₁
  have hc₁ : c₁ = mI ^ 2 / m h ^ 2 := by
    dsimp [c₁]; rw [spaceQuantumCorrelator_one_one F m hmI hNorm θ h, Complex.ofReal_re]
  have hPlus : (((Real.sqrt c₁ : ℝ) : ℂ) + 1) / ((c₁ ^ (1 / 4 : ℝ) : ℝ) : ℂ) =
      ((Real.sqrt (mI / m h) + Real.sqrt (m h / mI) : ℝ) : ℂ) := by
    rw [hc₁]
    exact_mod_cast (by simpa using correlator_sqrt_pm_inv hmI hmPos 1)
  have hMinus : (((Real.sqrt c₁ : ℝ) : ℂ) - 1) / ((c₁ ^ (1 / 4 : ℝ) : ℝ) : ℂ) =
      ((Real.sqrt (mI / m h) - Real.sqrt (m h / mI) : ℝ) : ℂ) := by
    rw [hc₁]
    exact_mod_cast (by simpa [sub_eq_add_neg] using correlator_sqrt_pm_inv hmI hmPos (-1))
  rw [monodromyMatrix_eq_sqrt hmPos hmI (θ h), monodromyMatrixFromCorrelator_def]
  simp only [hPlus, hMinus]

/-- Second-quantization matrix expressed directly in terms of `m_I` and the one-point
correlator `c₁ = ⟨1, h | h, 1⟩`. -/
@[expose] noncomputable def secondQuantMatrixFromCorrelator (mI c₁ : ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  let q : ℝ := c₁ ^ (1 / 4 : ℝ)
  Matrix.of
    ![![((1 / Real.sqrt (2 * mI) * q : ℝ) : ℂ), ((1 / Real.sqrt (2 * mI) * q : ℝ) : ℂ)],
      ![-Complex.I * ((Real.sqrt (mI / 2) / q : ℝ) : ℂ),
        Complex.I * ((Real.sqrt (mI / 2) / q : ℝ) : ℂ)]]

theorem secondQuantMatrixFromCorrelator_def (mI c₁ : ℝ) :
    secondQuantMatrixFromCorrelator mI c₁ =
      let q : ℝ := c₁ ^ (1 / 4 : ℝ)
      Matrix.of
        ![![((1 / Real.sqrt (2 * mI) * q : ℝ) : ℂ), ((1 / Real.sqrt (2 * mI) * q : ℝ) : ℂ)],
          ![-Complex.I * ((Real.sqrt (mI / 2) / q : ℝ) : ℂ),
            Complex.I * ((Real.sqrt (mI / 2) / q : ℝ) : ℂ)]] := rfl

/-- Exact agreement between `secondQuantMatrix (m h)` and `secondQuantMatrixFromCorrelator`
evaluated at `c₁ = (⟨1, h | h, 1⟩).re`. -/
theorem secondQuantMatrix_eq_fromCorrelator {A : Type*} [Ring A] [Algebra ℂ A]
    (F : FockVacuumState A) {m : ℝ → ℝ} {mI : ℝ} (hmI : 0 < mI)
    (hNorm : F.state 1 = (8 * mI : ℂ)) (θ : ℝ → ℝ) {h : ℝ} (hmPos : 0 < m h) :
    let c₁ : ℝ := (spaceQuantumCorrelator F m mI θ 1 h h 1).re
    secondQuantMatrix (m h) = secondQuantMatrixFromCorrelator mI c₁ := by
  intro c₁
  have hc₁ : c₁ = mI ^ 2 / m h ^ 2 := by
    dsimp [c₁]; rw [spaceQuantumCorrelator_one_one F m hmI hNorm θ h, Complex.ofReal_re]
  have hQ : c₁ ^ (1 / 4 : ℝ) = Real.sqrt (mI / m h) := by
    rw [hc₁, fourthRoot_sq_div_sq hmI hmPos]
  have hEntry0 : 1 / Real.sqrt (2 * |m h|) = 1 / Real.sqrt (2 * mI) * c₁ ^ (1 / 4 : ℝ) := by
    rw [abs_of_pos hmPos, hQ, Real.sqrt_div (le_of_lt hmI), Real.sqrt_mul (by norm_num),
      Real.sqrt_mul (by norm_num)]
    have h2S : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    have hmS : Real.sqrt (m h) ≠ 0 := Real.sqrt_ne_zero'.mpr hmPos
    have hmIS : Real.sqrt mI ≠ 0 := Real.sqrt_ne_zero'.mpr hmI
    field_simp
  have hEntry1 : Real.sqrt (|m h| / 2) = Real.sqrt (mI / 2) / c₁ ^ (1 / 4 : ℝ) := by
    rw [abs_of_pos hmPos, hQ, Real.sqrt_div (le_of_lt hmI), Real.sqrt_div (le_of_lt hmPos),
      Real.sqrt_div (le_of_lt hmI)]
    have hmIS : Real.sqrt mI ≠ 0 := Real.sqrt_ne_zero'.mpr hmI
    field_simp
  rw [secondQuantMatrix_def, secondQuantMatrixFromCorrelator_def]
  simp only [hEntry0, hEntry1]

end Papers.arxiv_0803_1533

end
