module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. A. Glinka, "Quantum gravity as the way
   from spacetime to space quantum states thermodynamics", arXiv:0803.1533 (v1),
   https://arxiv.org/abs/0803.1533. Original paper copyright (c) 2008 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Order.Monotone.Basic
public import Mathlib.Topology.Order.Basic
public import Papers.arxiv_0803_1533.QuantizationFock

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One-Particle Bogoliubov Density Matrix, Grand Canonical Ensemble, and Two-Phase Thermodynamics

Formalization of Sections 6.1, 6.2, and 6.3 (through the two-phase one-point correlator asymptotics
and Figure 4) of L. A. Glinka, *"Quantum gravity as the way from spacetime to space quantum states
thermodynamics"* (`arXiv:0803.1533v1`), proved under standard Lean axioms.

## Main declarations

- **One-particle Bogoliubov density matrix**: `densityMatrix`, `densityMatrixOfMass`,
  `densityMatrix_eq_densityMatrixOfMass`, `bogoliubovNumberOperator_eq_densityMatrix`,
  `densityMatrix_isHermitian`, `densityMatrix_det_eq_zero`, `densityMatrix_trace`,
  `densityMatrix_sq`, `densityMatrix_no_matrixExp`, `normalizedDensityMatrix`,
  `normalizedDensityMatrix_eigenvalues`.
- **Grand canonical ensemble & conditional thermodynamic matching**: `grandPartition`,
  `boseOccupation`, `boseGasEntropy`, `boseGasEntropyPaper`, `sqsEntropy`,
  `helmholtzFreeEnergy`, `gibbsFreeEnergy`, `enthalpy`,
  `boseGasEntropyPaper_eq_boseGasEntropy`, `boseGasEntropyPaper_eq_boseGasEntropy_add`,
  `boseGasEntropy_eq_occupation_log`, `boseGasEntropyPaper_eq_sqsEntropy_iff_id2`,
  `grandPartition_log_eq`, `hasDerivAt_log_grandPartition`, `sqs_grandCanonical_matching`,
  `sqs_grandCanonical_matching_inhabited`, `sqs_grandCanonical_paper_ki_of_id2`,
  `sqs_grandCanonical_paper_ki_of_id2_inhabited`,
  `sqs_grandCanonical_identities_inconsistent`, `sqs_grandCanonical_ki_counterexample`,
  `sqsEntropy_neg_at_four`.
- **Hamiltonian spectrum, ensemble internal energy, vacuum particle number & two phases**:
  `hamiltonianMatrix`, `bogoliubovHamiltonianOperator_eq_hamiltonianMatrix`,
  `hamiltonianMatrix_isHermitian`, `hamiltonianMatrix_trace`, `hamiltonianMatrix_det`,
  `hamiltonianMatrix_charpoly_roots`, `ensembleInternalEnergy_eq`,
  `bogoliubovVacuumParticleNumber_eq`, `totalOccupiedStates_eq`, `phaseMass`,
  `onePointCorrelatorPhase`, `onePointCorrelatorPhase_eq_massSq_ratio`,
  `onePointCorrelatorPhase_unstable_strictAntiOn_and_tendsto`,
  `onePointCorrelatorPhase_stable_strictMonoOn_and_tendsto`.

## Source correspondence

- Section 6.1 (eqs. (214)–(218), `ed.tex:964-982`): Section 1 below.
- Section 6.2 (eqs. (219)–(240), `ed.tex:986-1070`): Section 2 below.
- Section 6.3 (eqs. (241)–(253), `ed.tex:1075-1128`,
  Figure 4 `kor.eps`): Section 3 below.

## Formalization Notes

1. **Matrix logarithm of the singular density matrix and von Neumann entropy
   (eqs. (226)–(228))**: Because `det D[h] = 0`
   (`densityMatrix_det_eq_zero`),
   `D[h]` is singular and has no complex matrix logarithm: there does not exist any
   `A : Matrix (Fin 2) (Fin 2) ℂ` with `NormedSpace.exp A = densityMatrix u v`
   (`densityMatrix_no_matrixExp`). Moreover, the normalized density matrix
   `ρ = (|u|^2 + |v|^2)⁻¹ D[h]` has characteristic polynomial `X (X - 1)`, eigenvalues `1`
   and `0`, and satisfies `ρ^2 = ρ` (`normalizedDensityMatrix_eigenvalues`), so `ρ` is a rank-1
   orthogonal projection whose true Gibbs–von Neumann entropy
   `lim_{p → 0⁺} -(1 * log 1 + p * log p)` is `0`, whereas eq. (228) (`sqsEntropy`)
   is nonzero for `ξ > 0` and even becomes negative for `ξ ≥ 4`
   (`sqsEntropy_neg_at_four`). At `(u, v) = (1, 0)`, the explicit matrix written in eq. (227)
   cannot exponentiate to `densityMatrix 1 0` (`paperLogDensityMatrix_exp_ne`).
2. **Inconsistency of the thermodynamic matching identifications (eqs. (229)–(233))**:
   Assuming the first identification
   `z⁻¹ exp(U / T) - 1 = 2 ξ + 1` and `z = exp(μ N / T)` yields
   `N = 1 / (2 ξ + 1)`, `log Ω = log(1 + 1 / (2 ξ + 1))`, and
   `(U - μ N) / T = log(2 ξ + 2)` (`sqs_grandCanonical_matching`, with non-vacuity witness
   `sqs_grandCanonical_matching_inhabited`). By contrast, combining eq. (229) with
   the second identification eq. (230) is impossible for every `ξ ≥ 0`, `z > 0`, `T ≠ 0`
   (`sqs_grandCanonical_identities_inconsistent`) because `4 ξ / (2 ξ + 1) < log(2 ξ + 2)` for
   all `ξ ≥ 0` (witnessed explicitly at `ξ = 0, T = 1, z = 1, U = log 2, μ = 0` in
   `sqs_grandCanonical_ki_counterexample`), so eq. (233) does not hold under eq. (229).
   Separating the prefactor ratio `r` (`r - 1 = 2 ξ + 1`) in eq. (230) from `z⁻¹ exp(U / T)`
   recovers the algebraic derivation of `(U - μ N) / T = 4 ξ / (2 ξ + 1)` non-vacuously
   (`sqs_grandCanonical_paper_ki_of_id2`, witnessed by
   `sqs_grandCanonical_paper_ki_of_id2_inhabited`).
-/

public section

namespace Papers.arxiv_0803_1533

open scoped Matrix ComplexOrder

/-! ### Section 1: One-Particle Bogoliubov Density Matrix -/

/-- One-particle Bogoliubov density matrix `D(u, v) = [[|u|^2, -u v], [-u^* v^*, |v|^2]]`
in the static initial-data operator basis. -/
@[expose] def densityMatrix (u v : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![(Complex.normSq u : ℂ), -(u * v)], ![-(star u * star v), (Complex.normSq v : ℂ)]]

theorem densityMatrix_def (u v : ℂ) :
    densityMatrix u v =
      Matrix.of
        ![![(Complex.normSq u : ℂ), -(u * v)], ![-(star u * star v), (Complex.normSq v : ℂ)]] :=
  rfl

@[simp]
theorem densityMatrix_apply (u v : ℂ) (i j : Fin 2) :
    densityMatrix u v i j =
      ![![(Complex.normSq u : ℂ), -(u * v)], ![-(star u * star v), (Complex.normSq v : ℂ)]] i j :=
  rfl

/-- One-particle Bogoliubov density matrix expressed directly in terms of dynamical mass `m`,
initial-data mass `mI`, and integrated mass phase `θ`. -/
@[expose] noncomputable def densityMatrixOfMass (m mI θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  let r₁ : ℝ := |m ^ 2 / mI ^ 2| ^ (1 / 4 : ℝ)
  let r₂ : ℝ := |mI ^ 2 / m ^ 2| ^ (1 / 4 : ℝ)
  let diff : ℝ := Real.sqrt |mI ^ 2 / m ^ 2| - Real.sqrt |m ^ 2 / mI ^ 2|
  Matrix.of
    ![![(1 / 4 : ℂ) * (((r₁ + r₂) ^ 2 : ℝ) : ℂ),
        (1 / 4 : ℂ) * Complex.exp (2 * Complex.I * θ) * (diff : ℂ)],
      ![(1 / 4 : ℂ) * Complex.exp (-2 * Complex.I * θ) * (diff : ℂ),
        (1 / 4 : ℂ) * (((r₁ - r₂) ^ 2 : ℝ) : ℂ)]]

theorem densityMatrixOfMass_def (m mI θ : ℝ) :
    densityMatrixOfMass m mI θ =
      let r₁ : ℝ := |m ^ 2 / mI ^ 2| ^ (1 / 4 : ℝ)
      let r₂ : ℝ := |mI ^ 2 / m ^ 2| ^ (1 / 4 : ℝ)
      let diff : ℝ := Real.sqrt |mI ^ 2 / m ^ 2| - Real.sqrt |m ^ 2 / mI ^ 2|
      Matrix.of
        ![![(1 / 4 : ℂ) * (((r₁ + r₂) ^ 2 : ℝ) : ℂ),
            (1 / 4 : ℂ) * Complex.exp (2 * Complex.I * θ) * (diff : ℂ)],
          ![(1 / 4 : ℂ) * Complex.exp (-2 * Complex.I * θ) * (diff : ℂ),
            (1 / 4 : ℂ) * (((r₁ - r₂) ^ 2 : ℝ) : ℂ)]] :=
  rfl

@[simp]
theorem densityMatrixOfMass_apply (m mI θ : ℝ) (i j : Fin 2) :
    densityMatrixOfMass m mI θ i j =
      let r₁ : ℝ := |m ^ 2 / mI ^ 2| ^ (1 / 4 : ℝ)
      let r₂ : ℝ := |mI ^ 2 / m ^ 2| ^ (1 / 4 : ℝ)
      let diff : ℝ := Real.sqrt |mI ^ 2 / m ^ 2| - Real.sqrt |m ^ 2 / mI ^ 2|
      ![![(1 / 4 : ℂ) * (((r₁ + r₂) ^ 2 : ℝ) : ℂ),
          (1 / 4 : ℂ) * Complex.exp (2 * Complex.I * θ) * (diff : ℂ)],
        ![(1 / 4 : ℂ) * Complex.exp (-2 * Complex.I * θ) * (diff : ℂ),
          (1 / 4 : ℂ) * (((r₁ - r₂) ^ 2 : ℝ) : ℂ)]] i j :=
  rfl

private lemma normSq_exp_I_mul (θ : ℝ) :
    Complex.normSq (Complex.exp (Complex.I * θ)) = 1 := by
  have h := Complex.normSq_eq_norm_sq (Complex.exp (Complex.I * θ))
  have hNorm : ‖Complex.exp (Complex.I * θ)‖ = 1 := by
    rw [mul_comm]
    exact Complex.norm_exp_ofReal_mul_I θ
  rw [hNorm, one_pow] at h
  exact h

/-- Mass-ratio parametrization of the Bogoliubov density matrix for `m > 0`, `mI > 0`, and
`φ = (1 / 2) * log (m / mI)`. -/
theorem densityMatrix_eq_densityMatrixOfMass {m mI : ℝ} (hm : 0 < m) (hmI : 0 < mI) (θ : ℝ) :
    let φ := (1 / 2) * Real.log (m / mI)
    densityMatrix (bogoliubovU θ φ) (bogoliubovV θ φ) = densityMatrixOfMass m mI θ := by
  intro φ
  obtain ⟨hU, hV⟩ := bogoliubov_superfluid_mass_eq hm hmI θ
  have hAbs1 : |m ^ 2 / mI ^ 2| = m ^ 2 / mI ^ 2 := abs_of_pos (by positivity)
  have hAbs2 : |mI ^ 2 / m ^ 2| = mI ^ 2 / m ^ 2 := abs_of_pos (by positivity)
  have hR1 : |m ^ 2 / mI ^ 2| ^ (1 / 4 : ℝ) = Real.sqrt (m / mI) := by
    rw [hAbs1]
    exact fourthRoot_sq_div_sq hm hmI
  have hR2 : |mI ^ 2 / m ^ 2| ^ (1 / 4 : ℝ) = Real.sqrt (mI / m) := by
    rw [hAbs2]
    exact fourthRoot_sq_div_sq hmI hm
  have hS1 : Real.sqrt |mI ^ 2 / m ^ 2| = Real.sqrt (mI / m) ^ 2 := by
    have hEq : mI ^ 2 / m ^ 2 = (mI / m) ^ 2 := by ring
    rw [hAbs2, hEq, Real.sqrt_sq (by positivity), Real.sq_sqrt (by positivity)]
  have hS2 : Real.sqrt |m ^ 2 / mI ^ 2| = Real.sqrt (m / mI) ^ 2 := by
    have hEq : m ^ 2 / mI ^ 2 = (m / mI) ^ 2 := by ring
    rw [hAbs1, hEq, Real.sqrt_sq (by positivity), Real.sq_sqrt (by positivity)]
  have hExpPos : Complex.exp (Complex.I * θ) * Complex.exp (Complex.I * θ) =
      Complex.exp (2 * Complex.I * θ) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  have hExpNeg : star (Complex.exp (Complex.I * θ)) * star (Complex.exp (Complex.I * θ)) =
      Complex.exp (-2 * Complex.I * θ) := by
    simp only [Complex.star_def, ← Complex.exp_conj]
    rw [map_mul, Complex.conj_I, Complex.conj_ofReal, ← Complex.exp_add]
    congr 1
    ring
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [densityMatrix_apply, densityMatrixOfMass_apply, Fin.zero_eta, Fin.mk_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, hR1, hR2, hS1, hS2]
  · change (Complex.normSq (bogoliubovU θ ((1 / 2) * Real.log (m / mI))) : ℂ) = _
    rw [hU, map_mul, normSq_exp_I_mul, one_mul]
    have hNorm : Complex.normSq ((1 / 2 : ℂ) * ((Real.sqrt (m / mI) : ℂ) + Real.sqrt (mI / m))) =
        (1 / 4 : ℝ) * (Real.sqrt (m / mI) + Real.sqrt (mI / m)) ^ 2 := by
      have hC : ((1 / 2 : ℂ) * ((Real.sqrt (m / mI) : ℂ) + Real.sqrt (mI / m))) =
          (((1 / 2 : ℝ) * (Real.sqrt (m / mI) + Real.sqrt (mI / m)) : ℝ) : ℂ) := by
        push_cast; ring
      rw [hC, Complex.normSq_ofReal]
      ring
    rw [hNorm]
    push_cast
    ring
  · change -(bogoliubovU θ ((1 / 2) * Real.log (m / mI)) *
        bogoliubovV θ ((1 / 2) * Real.log (m / mI))) = _
    rw [hU, hV]
    calc
      -(Complex.exp (Complex.I * θ) * ((1 / 2 : ℂ) * (Real.sqrt (m / mI) + Real.sqrt (mI / m))) *
          (Complex.exp (Complex.I * θ) *
            ((1 / 2 : ℂ) * (Real.sqrt (m / mI) - Real.sqrt (mI / m)))))
        = -(1 / 4 : ℂ) * (Complex.exp (Complex.I * θ) * Complex.exp (Complex.I * θ)) *
            (((Real.sqrt (m / mI) : ℂ) ^ 2 - (Real.sqrt (mI / m) : ℂ) ^ 2)) := by ring
      _ = (1 / 4 : ℂ) * Complex.exp (2 * Complex.I * θ) *
            ((Real.sqrt (mI / m) ^ 2 - Real.sqrt (m / mI) ^ 2 : ℝ) : ℂ) := by
          rw [hExpPos]
          push_cast
          ring
  · change -(star (bogoliubovU θ ((1 / 2) * Real.log (m / mI))) *
        star (bogoliubovV θ ((1 / 2) * Real.log (m / mI)))) = _
    rw [hU, hV]
    simp only [star_mul, Complex.star_def, Complex.conj_ofReal, map_add, map_sub, map_div₀,
      map_one, map_ofNat]
    calc
      -((↑√(m / mI) + ↑√(mI / m)) * (1 / 2) * (starRingEnd ℂ) (Complex.exp (Complex.I * ↑θ)) *
          ((↑√(m / mI) - ↑√(mI / m)) * (1 / 2) * (starRingEnd ℂ) (Complex.exp (Complex.I * ↑θ))))
        = -(1 / 4 : ℂ) *
            (star (Complex.exp (Complex.I * θ)) * star (Complex.exp (Complex.I * θ))) *
            (((Real.sqrt (m / mI) : ℂ) ^ 2 - (Real.sqrt (mI / m) : ℂ) ^ 2)) := by
          simp only [Complex.star_def]
          ring
      _ = (1 / 4 : ℂ) * Complex.exp (-2 * Complex.I * θ) *
            ((Real.sqrt (mI / m) ^ 2 - Real.sqrt (m / mI) ^ 2 : ℝ) : ℂ) := by
          rw [hExpNeg]
          push_cast
          ring
  · change (Complex.normSq (bogoliubovV θ ((1 / 2) * Real.log (m / mI))) : ℂ) = _
    rw [hV, map_mul, normSq_exp_I_mul, one_mul]
    have hNorm : Complex.normSq ((1 / 2 : ℂ) * ((Real.sqrt (m / mI) : ℂ) - Real.sqrt (mI / m))) =
        (1 / 4 : ℝ) * (Real.sqrt (m / mI) - Real.sqrt (mI / m)) ^ 2 := by
      have hC : ((1 / 2 : ℂ) * ((Real.sqrt (m / mI) : ℂ) - Real.sqrt (mI / m))) =
          (((1 / 2 : ℝ) * (Real.sqrt (m / mI) - Real.sqrt (mI / m)) : ℝ) : ℂ) := by
        push_cast; ring
      rw [hC, Complex.normSq_ofReal]
      ring
    rw [hNorm]
    push_cast
    ring

/-- Expansion of the dynamical number operator `g^† g` in terms of the initial-data ladder
operators `(a, a^†)` and the entries of `densityMatrix u v`. -/
theorem bogoliubovNumberOperator_eq_densityMatrix {A : Type*} [Ring A] [Algebra ℂ A]
    (a aDag : A) (u v : ℂ) :
    let g := star u • a - v • aDag
    let gDag := u • aDag - star v • a
    let D := densityMatrix u v
    gDag * g =
      D 0 0 • (aDag * a) + D 0 1 • (aDag * aDag) +
        D 1 0 • (a * a) + D 1 1 • (a * aDag) := by
  intro g gDag D
  have hU : (D 0 0 : ℂ) = u * star u := by
    simp [D, Complex.mul_conj]
  have hV : (D 1 1 : ℂ) = star v * v := by
    rw [mul_comm (star v) v]
    simp [D, Complex.mul_conj]
  have h01 : D 0 1 = -(u * v) := rfl
  have h10 : D 1 0 = -(star u * star v) := rfl
  rw [hU, hV, h01, h10]
  dsimp only [g, gDag]
  simp only [sub_mul, mul_sub, smul_sub, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
  rw [mul_comm (star u) u, mul_comm v u, mul_comm v (star v)]
  simp only [neg_smul]
  abel

/-- Hermiticity `D(u, v)^† = D(u, v)` of the Bogoliubov density matrix. -/
theorem densityMatrix_isHermitian (u v : ℂ) : (densityMatrix u v).IsHermitian := by
  rw [Matrix.IsHermitian]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.conjTranspose_apply]

/-- Singularity `det D(u, v) = 0` of the one-particle Bogoliubov density matrix. -/
theorem densityMatrix_det_eq_zero (u v : ℂ) : (densityMatrix u v).det = 0 := by
  rw [Matrix.det_fin_two]
  simp only [densityMatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.star_def,
    ← Complex.mul_conj]
  ring

/-- Trace `tr D(u, v) = |u|^2 + |v|^2` of the Bogoliubov density matrix. -/
theorem densityMatrix_trace (u v : ℂ) :
    (densityMatrix u v).trace = (Complex.normSq u + Complex.normSq v : ℂ) := by
  rw [Matrix.trace_fin_two]
  simp

/-- Rank-one projection relation `D(u, v)^2 = (tr D(u, v)) • D(u, v)`. -/
theorem densityMatrix_sq (u v : ℂ) :
    (densityMatrix u v) ^ 2 = (densityMatrix u v).trace • densityMatrix u v := by
  rw [sq, densityMatrix_trace]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, ← Complex.mul_conj] <;>
    ring

/-- Non-existence of a complex matrix logarithm for `D(u, v)`: since `det D(u, v) = 0` whereas
every matrix exponential is invertible, no `A : Matrix (Fin 2) (Fin 2) ℂ` satisfies
`NormedSpace.exp A = densityMatrix u v`. -/
theorem densityMatrix_no_matrixExp (u v : ℂ) :
    ¬ ∃ A : Matrix (Fin 2) (Fin 2) ℂ, NormedSpace.exp A = densityMatrix u v := by
  rintro ⟨A, hA⟩
  have hUnit : IsUnit (NormedSpace.exp A).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.isUnit_exp A)
  rw [hA, densityMatrix_det_eq_zero] at hUnit
  exact not_isUnit_zero hUnit

/-- Normalized one-particle density matrix `ρ(u, v) = (|u|^2 + |v|^2)⁻¹ • D(u, v)`. -/
@[expose] noncomputable def normalizedDensityMatrix (u v : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / (Complex.normSq u + Complex.normSq v : ℂ)) • densityMatrix u v

theorem normalizedDensityMatrix_def (u v : ℂ) :
    normalizedDensityMatrix u v =
      (1 / (Complex.normSq u + Complex.normSq v : ℂ)) • densityMatrix u v :=
  rfl

@[simp]
theorem normalizedDensityMatrix_apply (u v : ℂ) (i j : Fin 2) :
    normalizedDensityMatrix u v i j =
      (1 / (Complex.normSq u + Complex.normSq v : ℂ)) * densityMatrix u v i j :=
  rfl

private lemma charpoly_fin_two (M : Matrix (Fin 2) (Fin 2) ℂ) :
    M.charpoly =
      Polynomial.X ^ 2 - Polynomial.C M.trace * Polynomial.X + Polynomial.C M.det := by
  rw [Matrix.charpoly, Matrix.det_fin_two, Matrix.charmatrix_apply_eq,
    Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_ne _ _ _ (by decide),
    Matrix.charmatrix_apply_ne _ _ _ (by decide), Matrix.trace_fin_two, Matrix.det_fin_two]
  simp only [map_add, map_sub, map_mul]
  ring

/-- Characteristic polynomial `X * (X - 1)`, pure-state eigenvalues `{1, 0}`, projection
idempotence `ρ^2 = ρ`, and zero von Neumann entropy limit
`lim_{p → 0⁺} -(1 * log 1 + p * log p) = 0` of `ρ(u, v) = normalizedDensityMatrix u v`
whenever `|u|^2 + |v|^2 > 0`. -/
theorem normalizedDensityMatrix_eigenvalues {u v : ℂ}
    (hpos : 0 < Complex.normSq u + Complex.normSq v) :
    (normalizedDensityMatrix u v).charpoly = Polynomial.X * (Polynomial.X - 1) ∧
      (∀ μ : ℂ, Polynomial.IsRoot (normalizedDensityMatrix u v).charpoly μ ↔ μ = 1 ∨ μ = 0) ∧
      (normalizedDensityMatrix u v) ^ 2 = normalizedDensityMatrix u v ∧
      Filter.Tendsto (fun p : ℝ => -(1 * Real.log 1 + p * Real.log p))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hSumNe : (Complex.normSq u + Complex.normSq v : ℂ) ≠ 0 := by
    exact_mod_cast ne_of_gt hpos
  have hTr : (normalizedDensityMatrix u v).trace = 1 := by
    rw [normalizedDensityMatrix_def, Matrix.trace_smul, densityMatrix_trace, smul_eq_mul,
      one_div_mul_cancel hSumNe]
  have hDet : (normalizedDensityMatrix u v).det = 0 := by
    rw [normalizedDensityMatrix_def, Matrix.det_smul, densityMatrix_det_eq_zero, mul_zero]
  have hChar : (normalizedDensityMatrix u v).charpoly = Polynomial.X * (Polynomial.X - 1) := by
    rw [charpoly_fin_two, hTr, hDet, map_one, map_zero, one_mul, add_zero]
    ring
  have hIdem : (normalizedDensityMatrix u v) ^ 2 = normalizedDensityMatrix u v := by
    rw [normalizedDensityMatrix_def, sq, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      ← sq (densityMatrix u v), densityMatrix_sq, densityMatrix_trace, smul_smul]
    congr 1
    field_simp [hSumNe]
  have hEnt : Filter.Tendsto (fun p : ℝ => -(1 * Real.log 1 + p * Real.log p))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hMulLog : Filter.Tendsto (fun p : ℝ => p * Real.log p)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have hCont : Filter.Tendsto (fun p : ℝ => p * Real.log p)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (0 * Real.log 0)) :=
        (Real.continuous_mul_log.tendsto 0).mono_left nhdsWithin_le_nhds
      simpa [zero_mul] using hCont
    have hLim : Filter.Tendsto (fun p : ℝ => -(1 * Real.log 1 + p * Real.log p))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (-(1 * Real.log 1 + 0))) :=
      (tendsto_const_nhds.add hMulLog).neg
    simpa [Real.log_one] using hLim
  refine ⟨hChar, ?_, hIdem, hEnt⟩
  intro μ
  rw [hChar, Polynomial.IsRoot.def, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_one, mul_eq_zero, sub_eq_zero]
  tauto

/-- Matrix written in the source paper for `log D(u, v)`. -/
@[expose] noncomputable def paperLogDensityMatrix (u v : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  let s : ℂ := (Complex.normSq u + Complex.normSq v : ℂ)
  let l : ℂ := (Real.log (Complex.normSq u + Complex.normSq v) : ℂ)
  Matrix.of
    ![![-(3 / 2 : ℂ) * (Complex.normSq v : ℂ) / s + l, (5 / 2 : ℂ) * (u * v) / s],
      ![(5 / 2 : ℂ) * (star u * star v) / s, -(3 / 2 : ℂ) * (Complex.normSq u : ℂ) / s + l]]

/-- Counterexample at `(u, v) = (1, 0)` showing that the exponential of the source paper's
logarithm matrix `diag(0, -3/2)` does not equal `densityMatrix 1 0 = diag(1, 0)`. -/
theorem paperLogDensityMatrix_exp_ne :
    NormedSpace.exp (paperLogDensityMatrix 1 0) ≠ densityMatrix 1 0 :=
  fun hEq => densityMatrix_no_matrixExp 1 0 ⟨paperLogDensityMatrix 1 0, hEq⟩

/-! ### Section 2: Grand Canonical Ensemble & Conditional Thermodynamic Matching -/

/-- Grand canonical partition function `Ω(z, U, T) = 1 / (1 - z exp(-U / T))` for a single
bosonic mode. -/
@[expose] noncomputable def grandPartition (z U T : ℝ) : ℝ :=
  1 / (1 - z * Real.exp (-U / T))

theorem grandPartition_def (z U T : ℝ) :
    grandPartition z U T = 1 / (1 - z * Real.exp (-U / T)) :=
  rfl

/-- Bose–Einstein mean occupation number `N(z, U, T) = 1 / (z⁻¹ exp(U / T) - 1)`. -/
@[expose] noncomputable def boseOccupation (z U T : ℝ) : ℝ :=
  1 / (z⁻¹ * Real.exp (U / T) - 1)

theorem boseOccupation_def (z U T : ℝ) :
    boseOccupation z U T = 1 / (z⁻¹ * Real.exp (U / T) - 1) :=
  rfl

/-- Grand canonical Bose gas entropy `(U / T - log z) * N + log Ω(z, U, T)`. -/
@[expose] noncomputable def boseGasEntropy (z U T : ℝ) : ℝ :=
  (U / T - Real.log z) * boseOccupation z U T + Real.log (grandPartition z U T)

theorem boseGasEntropy_def (z U T : ℝ) :
    boseGasEntropy z U T =
      (U / T - Real.log z) * boseOccupation z U T + Real.log (grandPartition z U T) :=
  rfl

/-- Grand canonical Bose gas entropy `(U / T - log z) * (N + 1) - log(z⁻¹ exp(U / T) - 1)`
with factor `z⁻¹ exp(U / T) / (z⁻¹ exp(U / T) - 1)` (eq. (225)). -/
@[expose] noncomputable def boseGasEntropyPaper (z U T : ℝ) : ℝ :=
  (U / T - Real.log z) * (z⁻¹ * Real.exp (U / T) / (z⁻¹ * Real.exp (U / T) - 1)) -
    Real.log (z⁻¹ * Real.exp (U / T) - 1)

theorem boseGasEntropyPaper_def (z U T : ℝ) :
    boseGasEntropyPaper z U T =
      (U / T - Real.log z) * (z⁻¹ * Real.exp (U / T) / (z⁻¹ * Real.exp (U / T) - 1)) -
        Real.log (z⁻¹ * Real.exp (U / T) - 1) :=
  rfl

/-- Space-quantum-states entropy formula `8 ξ (ξ + 1) / (2 ξ + 1)^2 - log(2 ξ + 1)` parametrized
by `ξ = |v|^2` (with `|u|^2 = ξ + 1`). -/
@[expose] noncomputable def sqsEntropy (ξ : ℝ) : ℝ :=
  8 * ξ * (ξ + 1) / (2 * ξ + 1) ^ 2 - Real.log (2 * ξ + 1)

theorem sqsEntropy_def (ξ : ℝ) :
    sqsEntropy ξ = 8 * ξ * (ξ + 1) / (2 * ξ + 1) ^ 2 - Real.log (2 * ξ + 1) :=
  rfl

/-- Helmholtz free energy `F = U - T S`. -/
@[expose] def helmholtzFreeEnergy (U T S : ℝ) : ℝ :=
  U - T * S

theorem helmholtzFreeEnergy_def (U T S : ℝ) :
    helmholtzFreeEnergy U T S = U - T * S :=
  rfl

/-- Gibbs free energy `G = U - T S + P V`. -/
@[expose] def gibbsFreeEnergy (U T S PV : ℝ) : ℝ :=
  U - T * S + PV

theorem gibbsFreeEnergy_def (U T S PV : ℝ) :
    gibbsFreeEnergy U T S PV = U - T * S + PV :=
  rfl

/-- Thermodynamic enthalpy `H = U + P V`. -/
@[expose] def enthalpy (U PV : ℝ) : ℝ :=
  U + PV

theorem enthalpy_def (U PV : ℝ) :
    enthalpy U PV = U + PV :=
  rfl

/-- Equivalence of the source paper's grand canonical Bose gas entropy `boseGasEntropyPaper`
with `boseGasEntropy` in the physical Bose regime `z > 0` and `z exp(-U / T) < 1`. -/
theorem boseGasEntropyPaper_eq_boseGasEntropy {z U T : ℝ} (hz : 0 < z)
    (hlt : z * Real.exp (-U / T) < 1) :
    boseGasEntropyPaper z U T = boseGasEntropy z U T := by
  have hx_gt : 1 < z⁻¹ * Real.exp (U / T) := by
    have hprod : (z⁻¹ * Real.exp (U / T)) * (z * Real.exp (-U / T)) = 1 := by
      rw [neg_div, Real.exp_neg]
      have hz_ne : z ≠ 0 := ne_of_gt hz
      have hexp_ne : Real.exp (U / T) ≠ 0 := Real.exp_ne_zero _
      field_simp
    have hpos : 0 < z * Real.exp (-U / T) := mul_pos hz (Real.exp_pos _)
    nlinarith
  have hx_pos : 0 < z⁻¹ * Real.exp (U / T) := by linarith
  have hxm1_pos : 0 < z⁻¹ * Real.exp (U / T) - 1 := by linarith
  have hxm1_ne : z⁻¹ * Real.exp (U / T) - 1 ≠ 0 := ne_of_gt hxm1_pos
  have hLogX : Real.log (z⁻¹ * Real.exp (U / T)) = U / T - Real.log z := by
    rw [Real.log_mul (inv_ne_zero (ne_of_gt hz)) (Real.exp_ne_zero _), Real.log_inv, Real.log_exp]
    ring
  have hGrandRatio : grandPartition z U T =
      z⁻¹ * Real.exp (U / T) / (z⁻¹ * Real.exp (U / T) - 1) := by
    rw [grandPartition_def, neg_div, Real.exp_neg]
    have hexp_ne : Real.exp (U / T) ≠ 0 := Real.exp_ne_zero _
    have hz_ne : z ≠ 0 := ne_of_gt hz
    field_simp
  rw [boseGasEntropyPaper_def, boseGasEntropy_def, boseOccupation_def, hGrandRatio,
    Real.log_div (ne_of_gt hx_pos) hxm1_ne, hLogX]
  set x : ℝ := z⁻¹ * Real.exp (U / T) - 1
  have hx : z⁻¹ * Real.exp (U / T) = x + 1 := by ring
  rw [hx]
  field_simp [hxm1_ne]
  ring

/-- Algebraic splitting of `boseGasEntropyPaper` into
`(U / T - Real.log z) * boseOccupation z U T - Real.log (z⁻¹ * Real.exp (U / T) - 1)` plus
`(U / T - Real.log z)` when `z⁻¹ * Real.exp (U / T) - 1 ≠ 0`. -/
theorem boseGasEntropyPaper_eq_boseGasEntropy_add {z U T : ℝ}
    (hDen : z⁻¹ * Real.exp (U / T) - 1 ≠ 0) :
    boseGasEntropyPaper z U T =
      ((U / T - Real.log z) * boseOccupation z U T - Real.log (z⁻¹ * Real.exp (U / T) - 1)) +
        (U / T - Real.log z) := by
  rw [boseGasEntropyPaper_def, boseOccupation_def]
  set x : ℝ := z⁻¹ * Real.exp (U / T) - 1
  have hx : z⁻¹ * Real.exp (U / T) = x + 1 := by ring
  rw [hx]
  field_simp
  ring

/-- Single-mode Bose-Einstein entropy identity `boseGasEntropy z U T = (N + 1) log(N + 1) - N log N`
with `N = boseOccupation z U T` in the physical Bose regime `z > 0`, `z exp(-U / T) < 1`. -/
theorem boseGasEntropy_eq_occupation_log {z U T : ℝ} (hz : 0 < z)
    (hlt : z * Real.exp (-U / T) < 1) :
    let N := boseOccupation z U T
    boseGasEntropy z U T = (N + 1) * Real.log (N + 1) - N * Real.log N := by
  intro N
  have hx_gt : 1 < z⁻¹ * Real.exp (U / T) := by
    have hprod : (z⁻¹ * Real.exp (U / T)) * (z * Real.exp (-U / T)) = 1 := by
      rw [neg_div, Real.exp_neg]
      have hz_ne : z ≠ 0 := ne_of_gt hz
      have hexp_ne : Real.exp (U / T) ≠ 0 := Real.exp_ne_zero _
      field_simp
    have hpos : 0 < z * Real.exp (-U / T) := mul_pos hz (Real.exp_pos _)
    nlinarith
  have hxm1_pos : 0 < z⁻¹ * Real.exp (U / T) - 1 := by linarith
  have hxm1_ne : z⁻¹ * Real.exp (U / T) - 1 ≠ 0 := ne_of_gt hxm1_pos
  have hN_pos : 0 < N := by
    dsimp [N]
    rw [boseOccupation_def]
    exact one_div_pos.mpr hxm1_pos
  have hNp1_pos : 0 < N + 1 := by linarith
  have hRatio : z⁻¹ * Real.exp (U / T) = (N + 1) / N := by
    dsimp [N]
    rw [boseOccupation_def]
    set y : ℝ := z⁻¹ * Real.exp (U / T)
    have hyn : y - 1 ≠ 0 := hxm1_ne
    field_simp [hyn]
    ring
  have hLogRatio : U / T - Real.log z = Real.log (N + 1) - Real.log N := by
    have h1 : Real.log (z⁻¹ * Real.exp (U / T)) = U / T - Real.log z := by
      rw [Real.log_mul (inv_ne_zero (ne_of_gt hz)) (Real.exp_ne_zero _), Real.log_inv,
        Real.log_exp]
      ring
    rw [← h1, hRatio, Real.log_div (ne_of_gt hNp1_pos) (ne_of_gt hN_pos)]
  have hGrand : grandPartition z U T = N + 1 := by
    have hGrandRatio : grandPartition z U T =
        z⁻¹ * Real.exp (U / T) / (z⁻¹ * Real.exp (U / T) - 1) := by
      rw [grandPartition_def, neg_div, Real.exp_neg]
      have hz_ne : z ≠ 0 := ne_of_gt hz
      have hexp_ne : Real.exp (U / T) ≠ 0 := Real.exp_ne_zero _
      field_simp
    rw [hGrandRatio, hRatio]
    have hN_ne : N ≠ 0 := ne_of_gt hN_pos
    field_simp [hN_ne]
    ring
  rw [boseGasEntropy_def, hLogRatio, hGrand]
  ring

/-- Under the first identification `z⁻¹ exp(U / T) - 1 = 2 ξ + 1` (with `ξ ≥ 0`), equating
`boseGasEntropyPaper z U T` with `sqsEntropy ξ` is equivalent to the second identification. -/
theorem boseGasEntropyPaper_eq_sqsEntropy_iff_id2 {ξ z U T : ℝ} (hξ : 0 ≤ ξ)
    (hId1 : z⁻¹ * Real.exp (U / T) - 1 = 2 * ξ + 1) :
    boseGasEntropyPaper z U T = sqsEntropy ξ ↔
      8 * ξ * (ξ + 1) / (2 * ξ + 1) ^ 2 =
        (U / T - Real.log z) * (z⁻¹ * Real.exp (U / T) / (z⁻¹ * Real.exp (U / T) - 1)) := by
  rw [boseGasEntropyPaper_def, sqsEntropy_def, hId1]
  have hPos : 0 < 2 * ξ + 1 := by linarith
  constructor
  · intro hEq
    linarith
  · intro hId2
    linarith

theorem gibbsFreeEnergy_eq_helmholtzFreeEnergy_add (U T S PV : ℝ) :
    gibbsFreeEnergy U T S PV = helmholtzFreeEnergy U T S + PV :=
  rfl

theorem gibbsFreeEnergy_eq_enthalpy_sub (U T S PV : ℝ) :
    gibbsFreeEnergy U T S PV = enthalpy U PV - T * S := by
  rw [gibbsFreeEnergy_def, enthalpy_def]
  ring

private lemma grandPartition_eq_ratio {z U T : ℝ} (hz : z ≠ 0) :
    grandPartition z U T =
      z⁻¹ * Real.exp (U / T) / (z⁻¹ * Real.exp (U / T) - 1) := by
  rw [grandPartition_def]
  have hExp : Real.exp (-U / T) = (Real.exp (U / T))⁻¹ := by
    rw [neg_div, Real.exp_neg]
  have hExpNe : Real.exp (U / T) ≠ 0 := Real.exp_ne_zero _
  rw [hExp]
  field_simp

/-- Logarithmic grand canonical equation of state
`log Ω(z, U, T) = log (z⁻¹ exp(U / T) / (z⁻¹ exp(U / T) - 1))`. -/
theorem grandPartition_log_eq {z U T : ℝ} (hz : 0 < z) (hlt : z * Real.exp (-U / T) < 1) :
    Real.log (grandPartition z U T) =
      Real.log (z⁻¹ * Real.exp (U / T) / (z⁻¹ * Real.exp (U / T) - 1)) := by
  have hPos : 0 < grandPartition z U T := by
    rw [grandPartition_def]
    exact one_div_pos.mpr (sub_pos.mpr hlt)
  rw [grandPartition_eq_ratio (ne_of_gt hz)]

/-- Derivative identity `z * (d/dz) log Ω(z, U, T) = boseOccupation z U T` for `z > 0` and
`z exp(-U / T) < 1`. -/
theorem hasDerivAt_log_grandPartition {z U T : ℝ} (hz : 0 < z) (hlt : z * Real.exp (-U / T) < 1) :
    z * deriv (fun w => Real.log (grandPartition w U T)) z = boseOccupation z U T := by
  set c : ℝ := Real.exp (-U / T)
  have hDenNe : 1 - z * c ≠ 0 := sub_ne_zero.mpr (ne_of_gt hlt)
  have hLinear : HasDerivAt (fun w : ℝ => 1 - w * c) (-c) z := by
    convert (hasDerivAt_const z (1 : ℝ)).sub ((hasDerivAt_id z).mul_const c) using 1
    · ext w
      simp
    · ring
  have hGrand : HasDerivAt (fun w => grandPartition w U T) (c / (1 - z * c) ^ 2) z := by
    have hInv := hLinear.inv hDenNe
    have hFun : (fun w => grandPartition w U T) = fun w => (1 - w * c)⁻¹ := by
      ext w
      rw [grandPartition_def, one_div]
    rw [hFun]
    convert hInv using 1
    ring
  have hGrandNe : grandPartition z U T ≠ 0 := by
    rw [grandPartition_def, one_div]
    exact inv_ne_zero hDenNe
  have hLog : HasDerivAt (fun w => Real.log (grandPartition w U T))
      ((c / (1 - z * c) ^ 2) / grandPartition z U T) z := by
    convert (Real.hasDerivAt_log hGrandNe).comp z hGrand using 1
    · rfl
    · rw [div_eq_mul_inv, mul_comm]
  rw [hLog.deriv, grandPartition_def]
  have hExp : Real.exp (-U / T) = (Real.exp (U / T))⁻¹ := by
    rw [neg_div, Real.exp_neg]
  have hzNe : z ≠ 0 := ne_of_gt hz
  have hExpNe : Real.exp (U / T) ≠ 0 := Real.exp_ne_zero _
  dsimp [c]
  rw [boseOccupation_def, hExp]
  field_simp

/-- Conditional thermodynamic matching under the first identification `z⁻¹ exp(U / T) - 1 = 2 ξ + 1`
and activity `z = exp(μ N / T)` (with `N = boseOccupation z U T`):
1. `(U - μ N) / T = log(2 ξ + 2)` (exact logarithmic consequence of the first identification),
2. `log Ω(z, U, T) = log(1 + 1 / (2 ξ + 1))`,
3. `N = 1 / (2 ξ + 1)`. -/
theorem sqs_grandCanonical_matching {ξ z U T μ : ℝ} (hξ : 0 ≤ ξ) (hT : T ≠ 0) (hz : 0 < z)
    (hId1 : z⁻¹ * Real.exp (U / T) - 1 = 2 * ξ + 1)
    (hAct : z = Real.exp (μ * boseOccupation z U T / T)) :
    let N := boseOccupation z U T
    (U - μ * N) / T = Real.log (2 * ξ + 2) ∧
      Real.log (grandPartition z U T) = Real.log (1 + 1 / (2 * ξ + 1)) ∧
      N = 1 / (2 * ξ + 1) := by
  intro N
  have hN : N = 1 / (2 * ξ + 1) := by
    dsimp [N]
    rw [boseOccupation_def, hId1]
  have hDenPos : 0 < 2 * ξ + 1 := by linarith
  have hDenNe : 2 * ξ + 1 ≠ 0 := ne_of_gt hDenPos
  have hRatio : z⁻¹ * Real.exp (U / T) = 2 * ξ + 2 := by linarith
  have hExpSub : Real.exp (U / T - μ * N / T) = 2 * ξ + 2 := by
    rw [Real.exp_sub, ← hAct, div_eq_inv_mul]
    exact hRatio
  have hSub : U / T - μ * N / T = Real.log (2 * ξ + 2) := by
    rw [← hExpSub, Real.log_exp]
  have hKi : (U - μ * N) / T = Real.log (2 * ξ + 2) := by
    rw [div_eq_iff hT]
    calc
      U - μ * N = (U / T - μ * N / T) * T := by field_simp
      _ = Real.log (2 * ξ + 2) * T := by rw [hSub]
  have hProdLt : z * Real.exp (-U / T) < 1 := by
    have hInv : z * Real.exp (-U / T) = (z⁻¹ * Real.exp (U / T))⁻¹ := by
      rw [neg_div, Real.exp_neg, mul_inv, inv_inv]
    rw [hInv, hRatio]
    exact inv_lt_one_of_one_lt₀ (by linarith)
  have hIk : Real.log (grandPartition z U T) = Real.log (1 + 1 / (2 * ξ + 1)) := by
    rw [grandPartition_log_eq hz hProdLt, hId1, hRatio]
    congr 1
    field_simp
    ring
  exact ⟨hKi, hIk, hN⟩

/-- Non-vacuity witness showing that the hypotheses of `sqs_grandCanonical_matching` are jointly
satisfiable for every `ξ ≥ 0`, `T ≠ 0`, and `μ : ℝ`. -/
theorem sqs_grandCanonical_matching_inhabited {ξ T : ℝ} (hξ : 0 ≤ ξ) (hT : T ≠ 0) (μ : ℝ) :
    ∃ z U : ℝ, 0 < z ∧
      z⁻¹ * Real.exp (U / T) - 1 = 2 * ξ + 1 ∧
      z = Real.exp (μ * boseOccupation z U T / T) := by
  let N : ℝ := 1 / (2 * ξ + 1)
  let z : ℝ := Real.exp (μ * N / T)
  let U : ℝ := μ * N + T * Real.log (2 * ξ + 2)
  have hzPos : 0 < z := Real.exp_pos _
  have hRatio : z⁻¹ * Real.exp (U / T) = 2 * ξ + 2 := by
    have hUT : U / T = μ * N / T + Real.log (2 * ξ + 2) := by
      dsimp [U]
      field_simp
    rw [hUT, Real.exp_add, Real.exp_log (by linarith)]
    dsimp [z]
    rw [← mul_assoc, ← Real.exp_neg, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  have hOcc : boseOccupation z U T = N := by
    rw [boseOccupation_def, hRatio]
    dsimp [N]
    ring
  refine ⟨z, U, hzPos, ?_, ?_⟩
  · linarith
  · rw [hOcc]

/-- Algebraic derivation of `(U - μ N) / T = 4 ξ / (2 ξ + 1)` from the second identification
eq. (230) when the prefactor ratio `r / (r - 1)` is evaluated at `r - 1 = 2 ξ + 1` (eq. (229)),
separating `r` from `z⁻¹ exp(U / T)` so the hypotheses remain jointly satisfiable (whereas
imposing `r = z⁻¹ exp(U / T)` makes eqs. (229)–(230) inconsistent; see
`sqs_grandCanonical_identities_inconsistent`). -/
theorem sqs_grandCanonical_paper_ki_of_id2 {ξ r z U T μ : ℝ} (hξ : 0 < ξ) (hT : T ≠ 0)
    (hId1 : r - 1 = 2 * ξ + 1)
    (hId2 : 8 * ξ * (ξ + 1) / (2 * ξ + 1) ^ 2 = (U / T - Real.log z) * (r / (r - 1)))
    (hAct : z = Real.exp (μ * boseOccupation z U T / T)) :
    (U - μ * boseOccupation z U T) / T = 4 * ξ / (2 * ξ + 1) := by
  have hRatio : r = 2 * ξ + 2 := by linarith
  have hDenNe : 2 * ξ + 1 ≠ 0 := ne_of_gt (by linarith)
  have hFacNe : (2 * ξ + 2) / (2 * ξ + 1) ≠ 0 :=
    div_ne_zero (by linarith) hDenNe
  rw [hId1, hRatio] at hId2
  have hSub : U / T - Real.log z = 4 * ξ / (2 * ξ + 1) := by
    apply mul_right_cancel₀ hFacNe
    calc
      (U / T - Real.log z) * ((2 * ξ + 2) / (2 * ξ + 1))
        = 8 * ξ * (ξ + 1) / (2 * ξ + 1) ^ 2 := hId2.symm
      _ = (4 * ξ / (2 * ξ + 1)) * ((2 * ξ + 2) / (2 * ξ + 1)) := by
          field_simp
          ring
  have hLogZ : Real.log z = μ * boseOccupation z U T / T := by
    conv_lhs => rw [hAct, Real.log_exp]
  rw [hLogZ] at hSub
  rw [div_eq_iff hT]
  calc
    U - μ * boseOccupation z U T = (U / T - μ * boseOccupation z U T / T) * T := by field_simp
    _ = 4 * ξ / (2 * ξ + 1) * T := by rw [hSub]

/-- Non-vacuity witness showing that the hypotheses of `sqs_grandCanonical_paper_ki_of_id2` are
jointly satisfiable (with `1 < z⁻¹ exp(U / T)` so `boseOccupation` has positive denominator)
for every `ξ > 0`, `T ≠ 0`, and `μ : ℝ`. -/
theorem sqs_grandCanonical_paper_ki_of_id2_inhabited {ξ T : ℝ} (hξ : 0 < ξ) (hT : T ≠ 0)
    (μ : ℝ) :
    ∃ r z U : ℝ, 0 < z ∧ 1 < z⁻¹ * Real.exp (U / T) ∧
      r - 1 = 2 * ξ + 1 ∧
      8 * ξ * (ξ + 1) / (2 * ξ + 1) ^ 2 = (U / T - Real.log z) * (r / (r - 1)) ∧
      z = Real.exp (μ * boseOccupation z U T / T) := by
  let N : ℝ := 1 / (Real.exp (4 * ξ / (2 * ξ + 1)) - 1)
  let r : ℝ := 2 * ξ + 2
  let z : ℝ := Real.exp (μ * N / T)
  let U : ℝ := μ * N + T * (4 * ξ / (2 * ξ + 1))
  have hzPos : 0 < z := Real.exp_pos _
  have hRatio : z⁻¹ * Real.exp (U / T) = Real.exp (4 * ξ / (2 * ξ + 1)) := by
    have hUT : U / T = μ * N / T + 4 * ξ / (2 * ξ + 1) := by
      dsimp [U]
      field_simp
    rw [hUT, Real.exp_add]
    dsimp [z]
    rw [← mul_assoc, ← Real.exp_neg, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  have hExpGt : 1 < z⁻¹ * Real.exp (U / T) := by
    rw [hRatio, Real.one_lt_exp_iff]
    positivity
  have hOcc : boseOccupation z U T = N := by
    rw [boseOccupation_def, hRatio]
  have hr1 : r - 1 = 2 * ξ + 1 := by
    dsimp [r]
    ring
  refine ⟨r, z, U, hzPos, hExpGt, hr1, ?_, ?_⟩
  · have hLog : U / T - Real.log z = 4 * ξ / (2 * ξ + 1) := by
      dsimp [U, z]
      rw [Real.log_exp]
      field_simp
      ring
    rw [hLog, hr1]
    dsimp [r]
    have hDenNe : 2 * ξ + 1 ≠ 0 := ne_of_gt (by linarith)
    field_simp
    ring
  · rw [hOcc]

private lemma four_mul_div_lt_log {ξ : ℝ} (hξ : 0 ≤ ξ) :
    4 * ξ / (2 * ξ + 1) < Real.log (2 * ξ + 2) := by
  rw [Real.lt_log_iff_exp_lt (by linarith)]
  set x : ℝ := ξ / (2 * (2 * ξ + 1))
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 1 := by
    dsimp [x]
    rw [div_le_one (by linarith)]
    linarith
  have hBound : Real.exp x ≤ 1 + x + 1 / 2 * x ^ 2 + 1 / 5 * x ^ 3 := by
    have h4 := Real.exp_bound' hx0 hx1 (by norm_num : 0 < 4)
    rw [show (4 : ℕ) = 1 + 1 + 1 + 1 from rfl] at h4
    repeat rw [Finset.sum_range_succ] at h4
    simp only [Finset.sum_range_zero, zero_add, pow_zero, Nat.factorial_zero, Nat.cast_one,
      div_one, pow_one, Nat.factorial_one] at h4
    have hx4 : x ≤ 1 / 4 := by
      dsimp [x]
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    have hx3 : 0 ≤ x ^ 3 := pow_nonneg hx0 3
    have hQuart : x ^ (1 + 1 + 1) / ↑(1 + 1 + 1).factorial +
        x ^ (1 + 1 + 1 + 1) * (↑(1 + 1 + 1 + 1) + 1) /
          (↑(1 + 1 + 1 + 1).factorial * ↑(1 + 1 + 1 + 1)) ≤
        1 / 5 * x ^ 3 := by
      have hF3 : (↑(1 + 1 + 1).factorial : ℝ) = 6 := by norm_num
      have hF4 : (↑(1 + 1 + 1 + 1).factorial : ℝ) = 24 := by norm_num
      have hN4 : (↑(1 + 1 + 1 + 1) : ℝ) = 4 := by norm_num
      have hP3 : (1 + 1 + 1 : ℕ) = 3 := rfl
      have hP4 : (1 + 1 + 1 + 1 : ℕ) = 4 := rfl
      rw [hF3, hF4, hN4, hP3, hP4]
      have h1 : x ^ 4 * (4 + 1) / (24 * 4) = 5 / 96 * (x ^ 3 * x) := by ring
      have h2 : 5 / 96 * (x ^ 3 * x) ≤ 5 / 96 * (x ^ 3 * (1 / 4)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx4 hx3) (by norm_num)
      linarith
    have hTwo : x ^ (1 + 1) / ↑(1 + 1).factorial = 1 / 2 * x ^ 2 := by
      norm_num
      ring
    linarith
  have hArg : 4 * ξ / (2 * ξ + 1) = ((8 : ℕ) : ℝ) * x := by
    dsimp [x]
    field_simp
    ring
  rw [hArg, Real.exp_nat_mul]
  have hPow : Real.exp x ^ 8 ≤ (1 + x + 1 / 2 * x ^ 2 + 1 / 5 * x ^ 3) ^ 8 :=
    pow_le_pow_left₀ (le_of_lt (Real.exp_pos x)) hBound 8
  have hPoly : (1 + x + 1 / 2 * x ^ 2 + 1 / 5 * x ^ 3) ^ 8 < 2 * ξ + 2 := by
    set d : ℝ := 2 * (2 * ξ + 1)
    have hdPos : 0 < d := by positivity
    have hxEq : 1 + x + 1 / 2 * x ^ 2 + 1 / 5 * x ^ 3 =
        (10 * d ^ 3 + 10 * ξ * d ^ 2 + 5 * ξ ^ 2 * d + 2 * ξ ^ 3) / (10 * d ^ 3) := by
      have hxd : x = ξ / d := rfl
      rw [hxd]
      field_simp
      ring
    rw [hxEq, div_pow, div_lt_iff₀ (by positivity)]
    have hExpand : 2 * (ξ + 1) * (10 * d ^ 3) ^ 8 -
        (10 * d ^ 3 + 10 * ξ * d ^ 2 + 5 * ξ ^ 2 * d + 2 * ξ ^ 3) ^ 8 =
        1677721600000000 + 77175193600000000 * ξ + 1691143372800000000 * ξ ^ 2 +
          23470150778880000000 * ξ ^ 3 + 231317270691840000000 * ξ ^ 4 +
          1720424375255040000000 * ξ ^ 5 + 10013725532618752000000 * ξ ^ 6 +
          46668747254530048000000 * ξ ^ 7 + 176644527176712192000000 * ξ ^ 8 +
          547286491951307161600000 * ξ ^ 9 + 1391226410372104192000000 * ξ ^ 10 +
          2892851521544282112000000 * ξ ^ 11 + 4875606384266315980800000 * ξ ^ 12 +
          6553829264845668556800000 * ξ ^ 13 + 6883418784576725606400000 * ξ ^ 14 +
          5679823818589066986496000 * ξ ^ 15 + 4482288762685880325472000 * ξ ^ 16 +
          5585557793446691195136000 * ξ ^ 17 + 9467853082857411818931200 * ξ ^ 18 +
          13522477046227852519577600 * ξ ^ 19 + 14293300292423855586777600 * ξ ^ 20 +
          10992732792773913151969280 * ξ ^ 21 + 6042879513047868163589120 * ξ ^ 22 +
          2267596212232113861396480 * ξ ^ 23 + 523398070707110249963264 * ξ ^ 24 +
          56294995342131200000000 * ξ ^ 25 := by
      dsimp [d]
      ring
    have hDiffPos : 0 < 2 * (ξ + 1) * (10 * d ^ 3) ^ 8 -
        (10 * d ^ 3 + 10 * ξ * d ^ 2 + 5 * ξ ^ 2 * d + 2 * ξ ^ 3) ^ 8 := by
      rw [hExpand]
      positivity
    linarith
  exact lt_of_le_of_lt hPow hPoly

/-- Mutual inconsistency of the two thermodynamic matching identifications for all `ξ ≥ 0`,
`T ≠ 0`, `z > 0`, and `U : ℝ`. -/
theorem sqs_grandCanonical_identities_inconsistent :
    ¬ ∃ ξ z U T : ℝ, 0 ≤ ξ ∧ T ≠ 0 ∧ 0 < z ∧
      z⁻¹ * Real.exp (U / T) - 1 = 2 * ξ + 1 ∧
      8 * ξ * (ξ + 1) / (2 * ξ + 1) ^ 2 =
        (U / T - Real.log z) * (z⁻¹ * Real.exp (U / T) / (z⁻¹ * Real.exp (U / T) - 1)) := by
  rintro ⟨ξ, z, U, T, hξ, hT, hz, hId1, hId2⟩
  have hTNe : T⁻¹ ≠ 0 := inv_ne_zero hT
  have hRatio : z⁻¹ * Real.exp (U / T) = 2 * ξ + 2 := by linarith
  have hLog : U / T - Real.log z = Real.log (2 * ξ + 2) := by
    have hExp : Real.exp (U / T - Real.log z) = 2 * ξ + 2 := by
      rw [Real.exp_sub, Real.exp_log hz, div_eq_inv_mul]
      exact hRatio
    rw [← hExp, Real.log_exp]
  have hDenNe : 2 * ξ + 1 ≠ 0 := ne_of_gt (by linarith)
  have hFacNe : (2 * ξ + 2) / (2 * ξ + 1) ≠ 0 := div_ne_zero (by linarith) hDenNe
  rw [hId1, hRatio, hLog] at hId2
  have hEq : Real.log (2 * ξ + 2) = 4 * ξ / (2 * ξ + 1) := by
    apply mul_right_cancel₀ hFacNe
    calc
      Real.log (2 * ξ + 2) * ((2 * ξ + 2) / (2 * ξ + 1))
        = 8 * ξ * (ξ + 1) / (2 * ξ + 1) ^ 2 := hId2.symm
      _ = (4 * ξ / (2 * ξ + 1)) * ((2 * ξ + 2) / (2 * ξ + 1)) := by
          field_simp
          ring
  linarith [four_mul_div_lt_log hξ]

/-- Explicit counterexample at `(ξ, z, U, T, μ) = (0, 1, log 2, 1, 0)` satisfying the first
identification and activity relation, where `(U - μ N) / T = log 2 ≠ 0 = 4 ξ / (2 ξ + 1)`. -/
theorem sqs_grandCanonical_ki_counterexample :
    let ξ : ℝ := 0
    let T : ℝ := 1
    let z : ℝ := 1
    let U : ℝ := Real.log 2
    let μ : ℝ := 0
    let N := boseOccupation z U T
    0 ≤ ξ ∧ T ≠ 0 ∧ 0 < z ∧
      z⁻¹ * Real.exp (U / T) - 1 = 2 * ξ + 1 ∧
      z = Real.exp (μ * N / T) ∧
      (U - μ * N) / T ≠ 4 * ξ / (2 * ξ + 1) := by
  intro ξ T z U μ N
  have hN : N = 1 := by
    dsimp [N, z, U, T]
    rw [boseOccupation_def, inv_one, one_mul, div_one, Real.exp_log (by norm_num)]
    norm_num
  refine ⟨le_rfl, one_ne_zero, zero_lt_one, ?_, ?_, ?_⟩
  · dsimp [z, U, T, ξ]
    rw [inv_one, one_mul, div_one, Real.exp_log (by norm_num)]
    norm_num
  · dsimp [z, μ, T]
    norm_num
  · dsimp [U, μ, T, ξ]
    norm_num

/-- Counterexample showing that the source paper's space-quantum-states entropy `sqsEntropy`
becomes strictly negative at `ξ = 4`, violating non-negativity of von Neumann entropy. -/
theorem sqsEntropy_neg_at_four : sqsEntropy 4 < 0 := by
  rw [sqsEntropy_def]
  have hExp1 : Real.exp 1 < 3 := by
    have h3 := Real.exp_bound' zero_le_one le_rfl (by norm_num : 0 < 3)
    rw [show (3 : ℕ) = 1 + 1 + 1 from rfl] at h3
    repeat rw [Finset.sum_range_succ] at h3
    simp only [Finset.sum_range_zero, zero_add, pow_zero, Nat.factorial_zero, Nat.cast_one,
      div_one, pow_one, Nat.factorial_one] at h3
    norm_num at h3
    linarith
  have h1 : (1 : ℝ) < Real.log 3 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    exact hExp1
  have hLog9 : (2 : ℝ) < Real.log 9 := by
    have h9 : (9 : ℝ) = 3 ^ (2 : ℕ) := by norm_num
    rw [h9, Real.log_pow]
    norm_num
    linarith
  have hFrac : 8 * (4 : ℝ) * (4 + 1) / (2 * 4 + 1) ^ 2 < 2 := by norm_num
  have hArg : (2 * (4 : ℝ) + 1) = 9 := by norm_num
  rw [hArg]
  linarith

/-! ### Section 3: Hamiltonian Spectrum, Internal Energy, Vacuum Particle Number & Two Phases -/

/-- Quantum field theory Hamiltonian matrix `H(m, u, v)` expressed in the static initial-data
operator basis. -/
@[expose] noncomputable def hamiltonianMatrix (m : ℝ) (u v : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  let diag : ℂ := ((m / 2 * (Complex.normSq v + Complex.normSq u) : ℝ) : ℂ)
  Matrix.of ![![diag, -(m : ℂ) * (u * v)], ![-(m : ℂ) * (star u * star v), diag]]

theorem hamiltonianMatrix_def (m : ℝ) (u v : ℂ) :
    hamiltonianMatrix m u v =
      let diag : ℂ := ((m / 2 * (Complex.normSq v + Complex.normSq u) : ℝ) : ℂ)
      Matrix.of ![![diag, -(m : ℂ) * (u * v)], ![-(m : ℂ) * (star u * star v), diag]] :=
  rfl

@[simp]
theorem hamiltonianMatrix_apply (m : ℝ) (u v : ℂ) (i j : Fin 2) :
    hamiltonianMatrix m u v i j =
      let diag : ℂ := ((m / 2 * (Complex.normSq v + Complex.normSq u) : ℝ) : ℂ)
      ![![diag, -(m : ℂ) * (u * v)], ![-(m : ℂ) * (star u * star v), diag]] i j :=
  rfl

/-- Expansion of the symmetrized Bogoliubov Hamiltonian `(m / 2)(g^† g + g g^†)` in terms of the
initial-data ladder operators `(a, a^†)` and the entries of `hamiltonianMatrix m u v`. -/
theorem bogoliubovHamiltonianOperator_eq_hamiltonianMatrix {A : Type*} [Ring A] [Algebra ℂ A]
    (a aDag : A) (m : ℝ) (u v : ℂ) :
    let g := star u • a - v • aDag
    let gDag := u • aDag - star v • a
    let H := hamiltonianMatrix m u v
    (m / 2 : ℂ) • (gDag * g + g * gDag) =
      H 0 0 • (aDag * a + a * aDag) + H 0 1 • (aDag * aDag) + H 1 0 • (a * a) := by
  intro g gDag H
  have hu : (Complex.normSq u : ℂ) = u * star u := (Complex.mul_conj u).symm
  have hv : (Complex.normSq v : ℂ) = v * star v := (Complex.mul_conj v).symm
  have h00 : H 0 0 = (m / 2 : ℂ) * (u * star u + v * star v) := by
    simp only [H, hamiltonianMatrix_apply, Matrix.cons_val_zero]
    push_cast
    rw [hu, hv]
    ring
  have h01 : H 0 1 = -((m : ℂ) * u * v) := by
    simp only [H, hamiltonianMatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have h10 : H 1 0 = -((m : ℂ) * star u * star v) := by
    simp only [H, hamiltonianMatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  rw [h00, h01, h10]
  dsimp only [g, gDag]
  simp only [sub_mul, mul_sub, smul_sub, smul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
    smul_smul]
  rw [mul_comm (star u) u, mul_comm (star v) v, mul_comm (star v) (star u), mul_comm v u]
  module

/-- Hermiticity `H(m, u, v)^† = H(m, u, v)` of the Hamiltonian matrix. -/
theorem hamiltonianMatrix_isHermitian (m : ℝ) (u v : ℂ) :
    (hamiltonianMatrix m u v).IsHermitian := by
  rw [Matrix.IsHermitian]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.conjTranspose_apply, mul_comm]

/-- Trace `tr H(m, u, v) = m (|v|^2 + |u|^2)` of the Hamiltonian matrix. -/
theorem hamiltonianMatrix_trace (m : ℝ) (u v : ℂ) :
    (hamiltonianMatrix m u v).trace =
      ((m * (Complex.normSq v + Complex.normSq u) : ℝ) : ℂ) := by
  rw [Matrix.trace_fin_two]
  simp only [hamiltonianMatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  push_cast
  ring

/-- Determinant `det H(m, u, v) = m^2 / 4` under the hyperbolic normalization
`|u|^2 - |v|^2 = 1`. -/
theorem hamiltonianMatrix_det {m : ℝ} {u v : ℂ} (huv : Complex.normSq u - Complex.normSq v = 1) :
    (hamiltonianMatrix m u v).det = ((m ^ 2 / 4 : ℝ) : ℂ) := by
  rw [Matrix.det_fin_two]
  simp only [hamiltonianMatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hUV : (u * v) * (star u * star v) = ((Complex.normSq u * Complex.normSq v : ℝ) : ℂ) := by
    have hu : u * star u = (Complex.normSq u : ℂ) := by
      simp [Complex.mul_conj]
    have hv : v * star v = (Complex.normSq v : ℂ) := by
      simp [Complex.mul_conj]
    calc
      (u * v) * (star u * star v) = (u * star u) * (v * star v) := by ring
      _ = ((Complex.normSq u * Complex.normSq v : ℝ) : ℂ) := by
          rw [hu, hv]
          push_cast
          ring
  have hNorm : Complex.normSq u = Complex.normSq v + 1 := eq_add_of_sub_eq' huv
  calc
    ((m / 2 * (Complex.normSq v + Complex.normSq u) : ℝ) : ℂ) *
        ((m / 2 * (Complex.normSq v + Complex.normSq u) : ℝ) : ℂ) -
        -(m : ℂ) * (u * v) * (-(m : ℂ) * (star u * star v))
      = ((m / 2 * (Complex.normSq v + Complex.normSq u) : ℝ) : ℂ) ^ 2 -
          (m : ℂ) ^ 2 * ((u * v) * (star u * star v)) := by ring
    _ = ((m ^ 2 / 4 : ℝ) : ℂ) := by
        rw [hUV, hNorm]
        push_cast
        ring

/-- Exact Vieta and characteristic polynomial root characterization of the two Hamiltonian
eigenvalues `(m / 2) (√ξ ± √(1 + ξ))^2` with `ξ = |v|^2` under `|u|^2 - |v|^2 = 1`. -/
theorem hamiltonianMatrix_charpoly_roots (m : ℝ) {u v : ℂ}
    (huv : Complex.normSq u - Complex.normSq v = 1) :
    let ξ := Complex.normSq v
    let lamPlus := (m / 2) * (Real.sqrt ξ + Real.sqrt (1 + ξ)) ^ 2
    let lamMinus := (m / 2) * (Real.sqrt ξ - Real.sqrt (1 + ξ)) ^ 2
    lamPlus + lamMinus = (hamiltonianMatrix m u v).trace.re ∧
      lamPlus * lamMinus = (hamiltonianMatrix m u v).det.re ∧
      Polynomial.IsRoot (hamiltonianMatrix m u v).charpoly (lamPlus : ℂ) ∧
      Polynomial.IsRoot (hamiltonianMatrix m u v).charpoly (lamMinus : ℂ) := by
  intro ξ lamPlus lamMinus
  have hξ0 : 0 ≤ ξ := Complex.normSq_nonneg v
  have h1ξ0 : 0 ≤ 1 + ξ := by linarith
  have hSq1 : Real.sqrt ξ ^ 2 = ξ := Real.sq_sqrt hξ0
  have hSq2 : Real.sqrt (1 + ξ) ^ 2 = 1 + ξ := Real.sq_sqrt h1ξ0
  have hNorm : Complex.normSq u = ξ + 1 := eq_add_of_sub_eq' huv
  have hSum : lamPlus + lamMinus = (hamiltonianMatrix m u v).trace.re := by
    rw [hamiltonianMatrix_trace, Complex.ofReal_re, hNorm]
    dsimp [lamPlus, lamMinus]
    calc
      m / 2 * (Real.sqrt ξ + Real.sqrt (1 + ξ)) ^ 2 +
          m / 2 * (Real.sqrt ξ - Real.sqrt (1 + ξ)) ^ 2
        = m * (Real.sqrt ξ ^ 2 + Real.sqrt (1 + ξ) ^ 2) := by ring
      _ = m * (ξ + (ξ + 1)) := by rw [hSq1, hSq2]; ring
  have hProd : lamPlus * lamMinus = (hamiltonianMatrix m u v).det.re := by
    rw [hamiltonianMatrix_det huv, Complex.ofReal_re]
    dsimp [lamPlus, lamMinus]
    calc
      (m / 2 * (Real.sqrt ξ + Real.sqrt (1 + ξ)) ^ 2) *
          (m / 2 * (Real.sqrt ξ - Real.sqrt (1 + ξ)) ^ 2)
        = (m ^ 2 / 4) * (Real.sqrt ξ ^ 2 - Real.sqrt (1 + ξ) ^ 2) ^ 2 := by ring
      _ = m ^ 2 / 4 := by rw [hSq1, hSq2]; ring
  have hChar : (hamiltonianMatrix m u v).charpoly =
      (Polynomial.X - Polynomial.C (lamPlus : ℂ)) *
        (Polynomial.X - Polynomial.C (lamMinus : ℂ)) := by
    have hTrC : (hamiltonianMatrix m u v).trace = ((lamPlus + lamMinus : ℝ) : ℂ) := by
      rw [hSum, hamiltonianMatrix_trace, Complex.ofReal_re]
    have hDetC : (hamiltonianMatrix m u v).det = ((lamPlus * lamMinus : ℝ) : ℂ) := by
      rw [hProd, hamiltonianMatrix_det huv, Complex.ofReal_re]
    rw [charpoly_fin_two, hTrC, hDetC]
    push_cast
    simp only [map_add, map_mul]
    ring
  refine ⟨hSum, hProd, ?_, ?_⟩
  · simp [hChar]
  · simp [hChar]

/-- Ensemble internal energy
`U = tr(D H) / tr D = m (|v|^2 + 1/2 + |v|^2 (1 + |v|^2) / (|v|^2 + 1/2))`
under `|u|^2 - |v|^2 = 1`. -/
theorem ensembleInternalEnergy_eq (m : ℝ) {u v : ℂ}
    (huv : Complex.normSq u - Complex.normSq v = 1) :
    ((densityMatrix u v * hamiltonianMatrix m u v).trace / (densityMatrix u v).trace) =
      (m * (Complex.normSq v + 1 / 2 +
        Complex.normSq v * (1 + Complex.normSq v) / (Complex.normSq v + 1 / 2)) : ℂ) := by
  have hNorm : Complex.normSq u = Complex.normSq v + 1 := eq_add_of_sub_eq' huv
  have hDenNe : ((Complex.normSq v + 1 / 2 : ℝ) : ℂ) ≠ 0 := by
    have hPos : (0 : ℝ) < Complex.normSq v + 1 / 2 := by linarith [Complex.normSq_nonneg v]
    exact Complex.ofReal_ne_zero.mpr (ne_of_gt hPos)
  have hTrD : (densityMatrix u v).trace = 2 * ((Complex.normSq v : ℂ) + 1 / 2) := by
    rw [densityMatrix_trace, hNorm]
    push_cast
    ring
  have hTrDH : (densityMatrix u v * hamiltonianMatrix m u v).trace =
      (m : ℂ) * (2 * ((Complex.normSq v : ℂ) + 1 / 2) ^ 2 +
        2 * (Complex.normSq v : ℂ) * (1 + (Complex.normSq v : ℂ))) := by
    rw [Matrix.trace_fin_two]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, densityMatrix_apply, hamiltonianMatrix_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    have hUV : (u * v) * (star u * star v) = ((Complex.normSq u * Complex.normSq v : ℝ) : ℂ) := by
      have hu : u * star u = (Complex.normSq u : ℂ) := by
        simp [Complex.mul_conj]
      have hv : v * star v = (Complex.normSq v : ℂ) := by
        simp [Complex.mul_conj]
      calc
        (u * v) * (star u * star v) = (u * star u) * (v * star v) := by ring
        _ = ((Complex.normSq u * Complex.normSq v : ℝ) : ℂ) := by
            rw [hu, hv]
            push_cast
            ring
    calc
      (Complex.normSq u : ℂ) * ((m / 2 * (Complex.normSq v + Complex.normSq u) : ℝ) : ℂ) +
          -(u * v) * (-(m : ℂ) * (star u * star v)) +
          (-(star u * star v) * (-(m : ℂ) * (u * v)) +
            (Complex.normSq v : ℂ) * ((m / 2 * (Complex.normSq v + Complex.normSq u) : ℝ) : ℂ))
        = (m : ℂ) * ((((Complex.normSq u + Complex.normSq v : ℝ) : ℂ) ^ 2 / 2) +
            2 * ((u * v) * (star u * star v))) := by
          push_cast
          ring
      _ = (m : ℂ) * (2 * ((Complex.normSq v : ℂ) + 1 / 2) ^ 2 +
            2 * (Complex.normSq v : ℂ) * (1 + (Complex.normSq v : ℂ))) := by
          rw [hUV, hNorm]
          push_cast
          ring
  rw [hTrDH, hTrD]
  push_cast at hDenNe ⊢
  field_simp

/-- Vacuum particle number `⟨0 | g^† g | 0⟩ = |v|^2 ⟨0 | 0⟩` generated in the initial-data
Fock vacuum state by a Bogoliubov mode `g = u^* a - v a^†`. -/
theorem bogoliubovVacuumParticleNumber_eq {A : Type*} [Ring A] [Algebra ℂ A]
    (F : FockVacuumState A) (u v : ℂ) :
    let g := star u • F.annihilator - v • F.creator
    let gDag := u • F.creator - star v • F.annihilator
    F.state (gDag * g) = (Complex.normSq v : ℂ) * F.state 1 := by
  intro g gDag
  have hExp := bogoliubovNumberOperator_eq_densityMatrix F.annihilator F.creator u v
  dsimp only at hExp
  change F.state (gDag * g) = (Complex.normSq v : ℂ) * F.state 1
  rw [hExp]
  simp only [map_add, map_smul, F.state_creator_mul, F.state_mul_annihilator,
    F.state_annihilator_mul_creator, smul_eq_mul, densityMatrix_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, mul_zero, zero_add, add_zero]

/-- Total number of occupied ensemble states `tr(D^2) / tr D = 2 |v|^2 + 1` under
`|u|^2 - |v|^2 = 1`. -/
theorem totalOccupiedStates_eq {u v : ℂ} (huv : Complex.normSq u - Complex.normSq v = 1) :
    ((densityMatrix u v ^ 2).trace / (densityMatrix u v).trace) =
      (2 * Complex.normSq v + 1 : ℂ) := by
  have hNorm : Complex.normSq u = Complex.normSq v + 1 := eq_add_of_sub_eq' huv
  have hTr : (densityMatrix u v).trace = (2 * Complex.normSq v + 1 : ℂ) := by
    rw [densityMatrix_trace, hNorm]
    push_cast
    ring
  have hTrNe : (densityMatrix u v).trace ≠ 0 := by
    rw [hTr]
    have hPos : (0 : ℝ) < 2 * Complex.normSq v + 1 := by linarith [Complex.normSq_nonneg v]
    exact_mod_cast ne_of_gt hPos
  rw [densityMatrix_sq, Matrix.trace_smul, smul_eq_mul, mul_div_cancel_right₀ _ hTrNe, hTr]

/-- Phase-dependent effective boson mass `m_±(ξ) = m_I (√ξ ± √(ξ + 1))^2`. -/
@[expose] noncomputable def phaseMass (plus : Bool) (mI ξ : ℝ) : ℝ :=
  mI * (Real.sqrt ξ + (if plus then 1 else -1) * Real.sqrt (ξ + 1)) ^ 2

theorem phaseMass_def (plus : Bool) (mI ξ : ℝ) :
    phaseMass plus mI ξ =
      mI * (Real.sqrt ξ + (if plus then 1 else -1) * Real.sqrt (ξ + 1)) ^ 2 :=
  rfl

@[simp]
theorem phaseMass_true (mI ξ : ℝ) :
    phaseMass true mI ξ = mI * (Real.sqrt ξ + Real.sqrt (ξ + 1)) ^ 2 := by
  simp [phaseMass]

@[simp]
theorem phaseMass_false (mI ξ : ℝ) :
    phaseMass false mI ξ = mI * (Real.sqrt ξ - Real.sqrt (ξ + 1)) ^ 2 := by
  simp [phaseMass, sub_eq_add_neg]

/-- One-point space-quantum-state correlator `⟨1, h | h, 1⟩_± = 1 / (√ξ ± √(ξ + 1))^4` in the two
phases. -/
@[expose] noncomputable def onePointCorrelatorPhase (plus : Bool) (ξ : ℝ) : ℝ :=
  1 / (Real.sqrt ξ + (if plus then 1 else -1) * Real.sqrt (ξ + 1)) ^ 4

theorem onePointCorrelatorPhase_def (plus : Bool) (ξ : ℝ) :
    onePointCorrelatorPhase plus ξ =
      1 / (Real.sqrt ξ + (if plus then 1 else -1) * Real.sqrt (ξ + 1)) ^ 4 :=
  rfl

@[simp]
theorem onePointCorrelatorPhase_true (ξ : ℝ) :
    onePointCorrelatorPhase true ξ = 1 / (Real.sqrt ξ + Real.sqrt (ξ + 1)) ^ 4 := by
  simp [onePointCorrelatorPhase]

@[simp]
theorem onePointCorrelatorPhase_false (ξ : ℝ) :
    onePointCorrelatorPhase false ξ = 1 / (Real.sqrt ξ - Real.sqrt (ξ + 1)) ^ 4 := by
  simp [onePointCorrelatorPhase, sub_eq_add_neg]

/-- Identification of the two-phase one-point correlator with `(m_I / m_±)^2` for `m_I ≠ 0` and
`ξ ≥ 0`. -/
theorem onePointCorrelatorPhase_eq_massSq_ratio {plus : Bool} {mI ξ : ℝ}
    (hmI : mI ≠ 0) (hξ : 0 ≤ ξ) :
    onePointCorrelatorPhase plus ξ = (mI / phaseMass plus mI ξ) ^ 2 := by
  rw [onePointCorrelatorPhase_def, phaseMass_def]
  set r : ℝ := Real.sqrt ξ + (if plus then 1 else -1) * Real.sqrt (ξ + 1)
  have hrNe : r ≠ 0 := by
    have hLt : Real.sqrt ξ < Real.sqrt (ξ + 1) := Real.sqrt_lt_sqrt hξ (by linarith)
    have hNonneg : 0 ≤ Real.sqrt ξ := Real.sqrt_nonneg ξ
    cases plus <;> dsimp [r] <;> linarith
  have hDiv : mI / (mI * r ^ 2) = 1 / r ^ 2 := by
    field_simp
  rw [hDiv, div_pow, one_pow, ← pow_mul]

private lemma sqrt_sum_strictMonoOn :
    StrictMonoOn (fun ξ : ℝ => Real.sqrt ξ + Real.sqrt (ξ + 1)) (Set.Ici 0) := by
  intro ξ₁ hξ₁ ξ₂ hξ₂ hlt
  have hS1 : Real.sqrt ξ₁ < Real.sqrt ξ₂ := Real.sqrt_lt_sqrt hξ₁ hlt
  have hS2 : Real.sqrt (ξ₁ + 1) < Real.sqrt (ξ₂ + 1) :=
    Real.sqrt_lt_sqrt (by linarith [Set.mem_Ici.mp hξ₁, Set.mem_Ici.mp hξ₂]) (by linarith)
  linarith

private lemma sqrt_sum_pos {ξ : ℝ} (hξ : 0 ≤ ξ) :
    0 < Real.sqrt ξ + Real.sqrt (ξ + 1) := by
  have h1 : 0 ≤ Real.sqrt ξ := Real.sqrt_nonneg ξ
  have h2 : 0 < Real.sqrt (ξ + 1) := Real.sqrt_pos.mpr (by linarith)
  linarith

private lemma sqrt_sum_tendsto_atTop :
    Filter.Tendsto (fun ξ : ℝ => Real.sqrt ξ + Real.sqrt (ξ + 1)) Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro b
  obtain ⟨M, hM⟩ := Filter.tendsto_atTop_atTop.mp Real.tendsto_sqrt_atTop b
  refine ⟨max M 0, fun ξ hξ => ?_⟩
  have h1 : b ≤ Real.sqrt ξ := hM ξ (le_of_max_le_left hξ)
  have h2 : 0 ≤ Real.sqrt (ξ + 1) := Real.sqrt_nonneg _
  linarith

/-- Unstable phase (`+` sign): the one-point correlator is strictly antitone on `[0, ∞)` and
vanishes in the classical limit `ξ → ∞`. -/
theorem onePointCorrelatorPhase_unstable_strictAntiOn_and_tendsto :
    StrictAntiOn (onePointCorrelatorPhase true) (Set.Ici 0) ∧
      Filter.Tendsto (onePointCorrelatorPhase true) Filter.atTop (nhds 0) := by
  constructor
  · intro ξ₁ hξ₁ ξ₂ hξ₂ hlt
    simp only [onePointCorrelatorPhase_true]
    have hPos₁ : 0 < Real.sqrt ξ₁ + Real.sqrt (ξ₁ + 1) := sqrt_sum_pos hξ₁
    have hLtSum : Real.sqrt ξ₁ + Real.sqrt (ξ₁ + 1) < Real.sqrt ξ₂ + Real.sqrt (ξ₂ + 1) :=
      sqrt_sum_strictMonoOn hξ₁ hξ₂ hlt
    have hPowPos : 0 < (Real.sqrt ξ₁ + Real.sqrt (ξ₁ + 1)) ^ 4 := pow_pos hPos₁ 4
    have hPowLt : (Real.sqrt ξ₁ + Real.sqrt (ξ₁ + 1)) ^ 4 <
        (Real.sqrt ξ₂ + Real.sqrt (ξ₂ + 1)) ^ 4 :=
      pow_lt_pow_left₀ hLtSum (le_of_lt hPos₁) (by norm_num)
    exact one_div_lt_one_div_of_lt hPowPos hPowLt
  · have hEq : onePointCorrelatorPhase true =
        fun ξ : ℝ => ((Real.sqrt ξ + Real.sqrt (ξ + 1)) ^ 4)⁻¹ := by
      ext ξ
      rw [onePointCorrelatorPhase_true, one_div]
    rw [hEq]
    exact tendsto_inv_atTop_zero.comp
      ((Filter.tendsto_pow_atTop (by norm_num : 4 ≠ 0)).comp sqrt_sum_tendsto_atTop)

private lemma onePointCorrelatorPhase_false_eq_of_nonneg {ξ : ℝ} (hξ : 0 ≤ ξ) :
    onePointCorrelatorPhase false ξ = (Real.sqrt ξ + Real.sqrt (ξ + 1)) ^ 4 := by
  rw [onePointCorrelatorPhase_false]
  have hDiff : (Real.sqrt ξ + Real.sqrt (ξ + 1)) * (Real.sqrt ξ - Real.sqrt (ξ + 1)) = -1 := by
    calc
      (Real.sqrt ξ + Real.sqrt (ξ + 1)) * (Real.sqrt ξ - Real.sqrt (ξ + 1))
        = Real.sqrt ξ ^ 2 - Real.sqrt (ξ + 1) ^ 2 := by ring
      _ = ξ - (ξ + 1) := by rw [Real.sq_sqrt hξ, Real.sq_sqrt (by linarith)]
      _ = -1 := by ring
  have hPow : (Real.sqrt ξ + Real.sqrt (ξ + 1)) ^ 4 *
      (Real.sqrt ξ - Real.sqrt (ξ + 1)) ^ 4 = 1 := by
    calc
      (Real.sqrt ξ + Real.sqrt (ξ + 1)) ^ 4 * (Real.sqrt ξ - Real.sqrt (ξ + 1)) ^ 4
        = ((Real.sqrt ξ + Real.sqrt (ξ + 1)) * (Real.sqrt ξ - Real.sqrt (ξ + 1))) ^ 4 := by ring
      _ = (-1 : ℝ) ^ 4 := by rw [hDiff]
      _ = 1 := by norm_num
  have hNe : (Real.sqrt ξ - Real.sqrt (ξ + 1)) ^ 4 ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hPow
    exact zero_ne_one hPow
  exact div_eq_of_eq_mul hNe hPow.symm

/-- Stable phase (`-` sign): the one-point correlator is strictly monotone on `[0, ∞)` and diverges
to `+∞` in the classical limit `ξ → ∞`. -/
theorem onePointCorrelatorPhase_stable_strictMonoOn_and_tendsto :
    StrictMonoOn (onePointCorrelatorPhase false) (Set.Ici 0) ∧
      Filter.Tendsto (onePointCorrelatorPhase false) Filter.atTop Filter.atTop := by
  constructor
  · intro ξ₁ hξ₁ ξ₂ hξ₂ hlt
    rw [onePointCorrelatorPhase_false_eq_of_nonneg hξ₁,
      onePointCorrelatorPhase_false_eq_of_nonneg hξ₂]
    have hPos₁ : 0 ≤ Real.sqrt ξ₁ + Real.sqrt (ξ₁ + 1) := le_of_lt (sqrt_sum_pos hξ₁)
    have hLtSum : Real.sqrt ξ₁ + Real.sqrt (ξ₁ + 1) < Real.sqrt ξ₂ + Real.sqrt (ξ₂ + 1) :=
      sqrt_sum_strictMonoOn hξ₁ hξ₂ hlt
    exact pow_lt_pow_left₀ hLtSum hPos₁ (by norm_num)
  · refine ((Filter.tendsto_pow_atTop (by norm_num : 4 ≠ 0)).comp
      sqrt_sum_tendsto_atTop).congr' ?_
    exact (Filter.eventually_ge_atTop (0 : ℝ)).mono fun ξ hξ =>
      (onePointCorrelatorPhase_false_eq_of_nonneg hξ).symm

end Papers.arxiv_0803_1533

end
