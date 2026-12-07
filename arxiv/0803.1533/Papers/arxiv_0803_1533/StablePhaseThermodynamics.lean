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

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Order.Monotone.Basic
public import Papers.arxiv_0803_1533.DensityMatrixEnsemble

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Classically Stable Phase, Cold Big Bang, Equipartition, and Bose Condensation

Formalization under standard Lean axioms of Sections 6.4 and 6.5 of
L. A. Glinka, *"Quantum gravity as the way from spacetime to space quantum states thermodynamics"*
(`arXiv:0803.1533v6`), covering:

1. **Thermodynamic state functions of the classically stable phase**:
   ensemble-derived internal energy $U_{\mathrm{exact}}(m_I, \xi)$, Section 6.4 internal energy
   $U(m_I, \xi)$, mean occupation number $N(\xi)$, chemical potential
   $\mu(m_I, \xi) = \frac{dU}{d\xi}\frac{d\xi}{dN}$, temperature
   $T(m_I, \xi) = \frac{2\xi + 1}{4\xi}(U - \mu N)$, pressure–volume product $P V(m_I, \xi)$,
   heat term $T S(m_I, \xi)$, Helmholtz free energy $F(m_I, \xi)$, Gibbs free energy
   $G(m_I, \xi)$, enthalpy $H(m_I, \xi)$, and inversion of the one-point correlator.
2. **Classical equilibrium asymptotics ($\xi \to \infty$) and equipartition**:
   convergence $U \to \frac{3}{8} m_I$, $T \to \frac{3}{16} m_I$,
   $\frac{U}{T} \to 2 = \frac{f}{2}$ (yielding $f = 4$ spacetime degrees of freedom),
   $P V \to 0$, $T S \to -\infty$, $F \to +\infty$, $G \to +\infty$, and $H \to \frac{3}{8} m_I$.
3. **Cold Big Bang initial-data limits ($\xi \to 0^+$)**:
   vanishing initial entropy $S(0) = 0$, $N \to 1$, $U \to m_I$, $\frac{PV}{T} \to \ln 2$,
   $\mu \to +\infty$, $T \to -\infty$ (Cold Big Bang), $F \to +\infty$, $G \to -\infty$, and
   $H \to -\infty$.
4. **Bose condensation at maximum entropy ($\xi = \frac{1}{2}$)**:
   exact derivative $S'(\xi) = \frac{2(1 - 2\xi)(3 + 2\xi)}{(2\xi + 1)^3}$, strict monotonicity
   on $[0, \frac{1}{2}]$, strict antitonicity on $[\frac{1}{2}, \infty)$, unique global maximum
   $S(\frac{1}{2}) = \frac{3}{2} - \ln 2$, unique positive zero crossing of $S(\xi)$, exact
   condensate thermodynamic values, and 5-decimal-place numerical bounds.

## Main declarations

- `Papers.arxiv_0803_1533.stableOccupation`, `Papers.arxiv_0803_1533.stableInternalEnergyExact`,
  `Papers.arxiv_0803_1533.stableInternalEnergy`, `Papers.arxiv_0803_1533.stableChemPotential`,
  `Papers.arxiv_0803_1533.stableTemperature`, `Papers.arxiv_0803_1533.paperTemperatureWrong`,
  `Papers.arxiv_0803_1533.stablePV`, `Papers.arxiv_0803_1533.stableTS`,
  `Papers.arxiv_0803_1533.stableHelmholtz`, `Papers.arxiv_0803_1533.stableGibbs`,
  `Papers.arxiv_0803_1533.stableEnthalpy`.
- `Papers.arxiv_0803_1533.stableInternalEnergyExact_eq_ensemble_trace`,
  `Papers.arxiv_0803_1533.stableInternalEnergy_ne_exact`,
  `Papers.arxiv_0803_1533.hasDerivAt_stableInternalEnergy`,
  `Papers.arxiv_0803_1533.stableChemPotential_eq_deriv`,
  `Papers.arxiv_0803_1533.stableTemperature_eq_ki`,
  `Papers.arxiv_0803_1533.stableEnergyTempRatio_eq`,
  `Papers.arxiv_0803_1533.vacuumCount_of_onePointCorrelator`,
  `Papers.arxiv_0803_1533.temperature_factor_three_counterexample`,
  `Papers.arxiv_0803_1533.helmholtz_expanded_mismatch_witness`.
- `Papers.arxiv_0803_1533.tendsto_stableInternalEnergy_atTop`,
  `Papers.arxiv_0803_1533.tendsto_stableTemperature_atTop`,
  `Papers.arxiv_0803_1533.tendsto_stableEnergyTempRatio_atTop`,
  `Papers.arxiv_0803_1533.tendsto_stablePV_atTop`,
  `Papers.arxiv_0803_1533.tendsto_stableTS_atTop`,
  `Papers.arxiv_0803_1533.tendsto_stableHelmholtz_atTop`,
  `Papers.arxiv_0803_1533.tendsto_stableGibbs_atTop`,
  `Papers.arxiv_0803_1533.tendsto_stableEnthalpy_atTop`.
- `Papers.arxiv_0803_1533.tendsto_stableOccupation_nhdsGT`,
  `Papers.arxiv_0803_1533.tendsto_stableInternalEnergy_nhdsGT`,
  `Papers.arxiv_0803_1533.tendsto_stablePV_div_T_nhdsGT`,
  `Papers.arxiv_0803_1533.tendsto_stableChemPotential_nhdsGT`,
  `Papers.arxiv_0803_1533.tendsto_stableTemperature_nhdsGT`,
  `Papers.arxiv_0803_1533.tendsto_stableHelmholtz_nhdsGT`,
  `Papers.arxiv_0803_1533.tendsto_stableGibbs_nhdsGT`,
  `Papers.arxiv_0803_1533.tendsto_stableEnthalpy_nhdsGT`.
- `Papers.arxiv_0803_1533.hasDerivAt_sqsEntropy`,
  `Papers.arxiv_0803_1533.sqsEntropy_strictMonoOn_Icc`,
  `Papers.arxiv_0803_1533.sqsEntropy_strictAntiOn_Ici`,
  `Papers.arxiv_0803_1533.sqsEntropy_le_condensate`,
  `Papers.arxiv_0803_1533.sqsEntropy_lt_condensate`,
  `Papers.arxiv_0803_1533.existsUnique_pos_sqsEntropy_eq_zero`,
  `Papers.arxiv_0803_1533.condensate_exact_values`,
  `Papers.arxiv_0803_1533.condensate_mass_ratio_bounds`,
  `Papers.arxiv_0803_1533.stableInternalEnergy_half_bounds`,
  `Papers.arxiv_0803_1533.stableChemPotential_half_bounds`,
  `Papers.arxiv_0803_1533.stableTemperature_half_bounds`,
  `Papers.arxiv_0803_1533.stableHelmholtz_half_bounds`,
  `Papers.arxiv_0803_1533.stableGibbs_half_bounds`,
  `Papers.arxiv_0803_1533.stableEnthalpy_half_bounds`.

## Source correspondence

- Section 1, unnumbered `Conjecture` (`ed.tex:64-66`, motivating physical thesis realized by the
  classical spacetime equipartition limit and condensate thermodynamics): Sections 2 and 4 below
  (`tendsto_stableEnergyTempRatio_atTop`, `condensate_exact_values`).
- eq. (249) (`ed.tex`, Section 6.3) and eqs. (254), (268) (`ed.tex`, Section 6.4):
  Sections 1 and 2 below.
- eq. (228) (`ed.tex`, Sections 6.2 and 6.5): Sections 3 and 4 below.

## Formalization Notes

1. **Ensemble internal energy vs. Section 6.4 internal energy**:
   Substituting $m_- = m_I(\sqrt{\xi} - \sqrt{\xi + 1})^2$ and $|v|^2 = \xi$ into the ensemble
   trace ratio $\mathrm{tr}(D H) / \mathrm{tr}\,D$ yields
   $U_{\mathrm{exact}}(m_I, \xi) = m_I \frac{8\xi^2 + 8\xi + 1}{2(2\xi + 1)}
   (\sqrt{\xi} - \sqrt{\xi + 1})^2$ (`stableInternalEnergyExact_eq_ensemble_trace`), whereas
   eq. (254) writes numerator $3\xi^2 + 3\xi + 1$ (`stableInternalEnergy`), which differs
   from $U_{\mathrm{exact}}$ for every $m_I \neq 0$ (witnessed at $\xi = 0$, where
   $U(m_I, 0) = m_I \neq m_I / 2$, `stableInternalEnergy_ne_exact`).
2. **Missing factor of $3$ in temperature and expanded thermodynamic potentials (Section 6.4)**:
   Evaluating $T = \frac{2\xi + 1}{4\xi}(U - \mu N)$ from the paper's internal energy $U$,
   chemical potential $\mu$, and occupation number $N$ gives
   $T(\xi) = m_I \bigl[4\xi^2 + 4\xi + 1 - \frac{3\xi^2 + 3\xi + 1}{3\sqrt{\xi(\xi + 1)}}
   (2\xi + 1)\bigr] \frac{3(\sqrt{\xi} - \sqrt{\xi + 1})^2}{8\xi}$ (`stableTemperature`),
   which agrees with $U/T$ (`stableEnergyTempRatio_eq`), $\lim_{\xi \to \infty} T =
   \frac{3}{16} m_I$ (`tendsto_stableTemperature_atTop`), $f = 4$
   (`tendsto_stableEnergyTempRatio_atTop`), and $T(1/2) \approx 0.30107\,m_I$; omitting $3$
   (`paperTemperatureWrong`) yields $T(1/2) < 0$
   (`temperature_factor_three_counterexample`). The expanded formulas for $PV$, $TS$, $F$, $G$,
   and $H$ (`ed.tex:1207-1228`) also omit this factor of $3$, and `ed.tex:1216-1217` ($F$) and
   `ed.tex:1221-1222` ($G$) misplace $\frac{3\xi^2+3\xi+1}{2\xi+1}$ inside the second term rather
   than outside the braces (`helmholtz_expanded_mismatch_witness`). Thus `stablePV`, `stableTS`,
   `stableHelmholtz`, `stableGibbs`, and `stableEnthalpy` formalize the defining relations
   (`ed.tex:1045, 1053, 1057, 1061`) using the repaired `stableTemperature`.
-/

public section

namespace Papers.arxiv_0803_1533

/-! ### Section 1: Stable-Phase State Functions and Differential Identities -/

/-- Mean occupation number $N(\xi) = \frac{1}{2\xi + 1}$ of the Bose gas of space quantum
states. -/
@[expose] noncomputable def stableOccupation (ξ : ℝ) : ℝ :=
  1 / (2 * ξ + 1)

theorem stableOccupation_def (ξ : ℝ) :
    stableOccupation ξ = 1 / (2 * ξ + 1) :=
  rfl

@[simp]
theorem stableOccupation_apply (ξ : ℝ) :
    stableOccupation ξ = (2 * ξ + 1)⁻¹ :=
  one_div (2 * ξ + 1)

/-- Ensemble-derived internal energy $U_{\mathrm{exact}}(m_I, \xi) =
m_I \frac{8\xi^2 + 8\xi + 1}{2(2\xi + 1)}(\sqrt{\xi} - \sqrt{\xi + 1})^2$ obtained by
substituting $m_- = m_I(\sqrt{\xi} - \sqrt{\xi + 1})^2$ and $|v|^2 = \xi$ into
$\mathrm{tr}(D H) / \mathrm{tr}\,D$. -/
@[expose] noncomputable def stableInternalEnergyExact (mI ξ : ℝ) : ℝ :=
  mI * ((8 * ξ ^ 2 + 8 * ξ + 1) / (2 * (2 * ξ + 1))) * (Real.sqrt ξ - Real.sqrt (ξ + 1)) ^ 2

theorem stableInternalEnergyExact_def (mI ξ : ℝ) :
    stableInternalEnergyExact mI ξ =
      mI * ((8 * ξ ^ 2 + 8 * ξ + 1) / (2 * (2 * ξ + 1))) *
        (Real.sqrt ξ - Real.sqrt (ξ + 1)) ^ 2 :=
  rfl

/-- Internal energy $U(m_I, \xi) = m_I \frac{3\xi^2 + 3\xi + 1}{2\xi + 1}
(\sqrt{\xi} - \sqrt{\xi + 1})^2$ in the classically stable phase. -/
@[expose] noncomputable def stableInternalEnergy (mI ξ : ℝ) : ℝ :=
  mI * ((3 * ξ ^ 2 + 3 * ξ + 1) / (2 * ξ + 1)) * (Real.sqrt ξ - Real.sqrt (ξ + 1)) ^ 2

theorem stableInternalEnergy_def (mI ξ : ℝ) :
    stableInternalEnergy mI ξ =
      mI * ((3 * ξ ^ 2 + 3 * ξ + 1) / (2 * ξ + 1)) * (Real.sqrt ξ - Real.sqrt (ξ + 1)) ^ 2 :=
  rfl

/-- Exact trace-ratio identification of `stableInternalEnergyExact` with
$\mathrm{tr}(D H) / \mathrm{tr}\,D$ on Bogoliubov modes $(u, v)$ satisfying
$|u|^2 - |v|^2 = 1$. -/
theorem stableInternalEnergyExact_eq_ensemble_trace {mI : ℝ} {u v : ℂ}
    (huv : Complex.normSq u - Complex.normSq v = 1) :
    (densityMatrix u v * hamiltonianMatrix (phaseMass false mI (Complex.normSq v)) u v).trace /
        (densityMatrix u v).trace =
      (stableInternalEnergyExact mI (Complex.normSq v) : ℂ) := by
  set ξ : ℝ := Complex.normSq v
  have hξ : 0 ≤ ξ := Complex.normSq_nonneg v
  have hAlg : phaseMass false mI ξ * (ξ + 1 / 2 + ξ * (1 + ξ) / (ξ + 1 / 2)) =
      stableInternalEnergyExact mI ξ := by
    rw [phaseMass_false, stableInternalEnergyExact_def]
    have h1 : 2 * ξ + 1 ≠ 0 := by linarith
    have h2 : ξ + 1 / 2 ≠ 0 := by linarith
    field_simp
    ring
  have hR := congrArg (fun x : ℝ ↦ (x : ℂ)) hAlg
  push_cast at hR
  rw [ensembleInternalEnergy_eq (phaseMass false mI (Complex.normSq v)) huv, hR]

/-- Counterexample showing that `stableInternalEnergy mI ≠ stableInternalEnergyExact mI` for
every $m_I \neq 0$, witnessed at $\xi = 0$ where
`stableInternalEnergy mI 0 = mI ≠ mI / 2 = stableInternalEnergyExact mI 0`. -/
theorem stableInternalEnergy_ne_exact {mI : ℝ} (hmI : mI ≠ 0) :
    stableInternalEnergy mI 0 ≠ stableInternalEnergyExact mI 0 := by
  rw [stableInternalEnergy_def, stableInternalEnergyExact_def]
  norm_num
  exact fun h ↦ hmI (by linarith)

/-- Chemical potential $\mu(m_I, \xi) = \frac{dU}{d\xi}\frac{d\xi}{dN}$ in the classically
stable phase. -/
@[expose] noncomputable def stableChemPotential (mI ξ : ℝ) : ℝ :=
  -mI * (3 * ξ ^ 2 + 3 * ξ + 1 / 2 -
    ((3 * ξ ^ 2 + 3 * ξ + 1) / (2 * Real.sqrt (ξ * (ξ + 1)))) * (2 * ξ + 1)) *
    (Real.sqrt ξ - Real.sqrt (ξ + 1)) ^ 2

theorem stableChemPotential_def (mI ξ : ℝ) :
    stableChemPotential mI ξ =
      -mI * (3 * ξ ^ 2 + 3 * ξ + 1 / 2 -
        ((3 * ξ ^ 2 + 3 * ξ + 1) / (2 * Real.sqrt (ξ * (ξ + 1)))) * (2 * ξ + 1)) *
        (Real.sqrt ξ - Real.sqrt (ξ + 1)) ^ 2 :=
  rfl

/-- Repaired temperature $T(m_I, \xi) = \frac{2\xi + 1}{4\xi}(U - \mu N)$ in the classically
stable phase (restoring the factor of $3$ in the denominator $3\sqrt{\xi(\xi + 1)}$). -/
@[expose] noncomputable def stableTemperature (mI ξ : ℝ) : ℝ :=
  mI * (4 * ξ ^ 2 + 4 * ξ + 1 -
    ((3 * ξ ^ 2 + 3 * ξ + 1) / (3 * Real.sqrt (ξ * (ξ + 1)))) * (2 * ξ + 1)) *
    (3 * (Real.sqrt ξ - Real.sqrt (ξ + 1)) ^ 2 / (8 * ξ))

theorem stableTemperature_def (mI ξ : ℝ) :
    stableTemperature mI ξ =
      mI * (4 * ξ ^ 2 + 4 * ξ + 1 -
        ((3 * ξ ^ 2 + 3 * ξ + 1) / (3 * Real.sqrt (ξ * (ξ + 1)))) * (2 * ξ + 1)) *
        (3 * (Real.sqrt ξ - Real.sqrt (ξ + 1)) ^ 2 / (8 * ξ)) :=
  rfl

/-- Unrepaired temperature formula omitting the factor of $3$ in the denominator of
$\frac{3\xi^2 + 3\xi + 1}{\sqrt{\xi(\xi + 1)}}$. -/
@[expose] noncomputable def paperTemperatureWrong (mI ξ : ℝ) : ℝ :=
  mI * (4 * ξ ^ 2 + 4 * ξ + 1 -
    ((3 * ξ ^ 2 + 3 * ξ + 1) / Real.sqrt (ξ * (ξ + 1))) * (2 * ξ + 1)) *
    (3 * (Real.sqrt ξ - Real.sqrt (ξ + 1)) ^ 2 / (8 * ξ))

theorem paperTemperatureWrong_def (mI ξ : ℝ) :
    paperTemperatureWrong mI ξ =
      mI * (4 * ξ ^ 2 + 4 * ξ + 1 -
        ((3 * ξ ^ 2 + 3 * ξ + 1) / Real.sqrt (ξ * (ξ + 1))) * (2 * ξ + 1)) *
        (3 * (Real.sqrt ξ - Real.sqrt (ξ + 1)) ^ 2 / (8 * ξ)) :=
  rfl

/-- Pressure–volume product $P V(m_I, \xi) = T(m_I, \xi) \ln\frac{2\xi + 2}{2\xi + 1}$ from the
defining equation of state (`ed.tex:1045`) with repaired `stableTemperature`. -/
@[expose] noncomputable def stablePV (mI ξ : ℝ) : ℝ :=
  stableTemperature mI ξ * Real.log ((2 * ξ + 2) / (2 * ξ + 1))

theorem stablePV_def (mI ξ : ℝ) :
    stablePV mI ξ = stableTemperature mI ξ * Real.log ((2 * ξ + 2) / (2 * ξ + 1)) :=
  rfl

/-- Heat product $T S(m_I, \xi) = T(m_I, \xi) S(\xi)$ with repaired `stableTemperature`. -/
@[expose] noncomputable def stableTS (mI ξ : ℝ) : ℝ :=
  stableTemperature mI ξ * sqsEntropy ξ

theorem stableTS_def (mI ξ : ℝ) :
    stableTS mI ξ = stableTemperature mI ξ * sqsEntropy ξ :=
  rfl

/-- Helmholtz free energy $F(m_I, \xi) = U - T S$ from the defining relation (`ed.tex:1053`)
with repaired `stableTemperature`. -/
@[expose] noncomputable def stableHelmholtz (mI ξ : ℝ) : ℝ :=
  helmholtzFreeEnergy (stableInternalEnergy mI ξ) (stableTemperature mI ξ) (sqsEntropy ξ)

theorem stableHelmholtz_def (mI ξ : ℝ) :
    stableHelmholtz mI ξ =
      helmholtzFreeEnergy (stableInternalEnergy mI ξ) (stableTemperature mI ξ) (sqsEntropy ξ) :=
  rfl

/-- Gibbs free energy $G(m_I, \xi) = U - T S + P V$ from the defining relation (`ed.tex:1057`)
with repaired `stableTemperature`. -/
@[expose] noncomputable def stableGibbs (mI ξ : ℝ) : ℝ :=
  gibbsFreeEnergy (stableInternalEnergy mI ξ) (stableTemperature mI ξ) (sqsEntropy ξ)
    (stablePV mI ξ)

theorem stableGibbs_def (mI ξ : ℝ) :
    stableGibbs mI ξ =
      gibbsFreeEnergy (stableInternalEnergy mI ξ) (stableTemperature mI ξ) (sqsEntropy ξ)
        (stablePV mI ξ) :=
  rfl

/-- Enthalpy $H(m_I, \xi) = U + P V$ from the defining relation (`ed.tex:1061`) with repaired
`stableTemperature`. -/
@[expose] noncomputable def stableEnthalpy (mI ξ : ℝ) : ℝ :=
  enthalpy (stableInternalEnergy mI ξ) (stablePV mI ξ)

theorem stableEnthalpy_def (mI ξ : ℝ) :
    stableEnthalpy mI ξ = enthalpy (stableInternalEnergy mI ξ) (stablePV mI ξ) :=
  rfl

private lemma sqrt_mul_succ_eq {ξ : ℝ} (hξ : 0 ≤ ξ) :
    Real.sqrt (ξ * (ξ + 1)) = Real.sqrt ξ * Real.sqrt (ξ + 1) :=
  Real.sqrt_mul hξ (ξ + 1)

private lemma sq_sub_sqrt_eq_inv {ξ : ℝ} (hξ : 0 ≤ ξ) :
    (Real.sqrt ξ - Real.sqrt (ξ + 1)) ^ 2 = 1 / (Real.sqrt ξ + Real.sqrt (ξ + 1)) ^ 2 := by
  have hdiff : (Real.sqrt ξ - Real.sqrt (ξ + 1)) * (Real.sqrt ξ + Real.sqrt (ξ + 1)) = -1 := by
    calc (Real.sqrt ξ - Real.sqrt (ξ + 1)) * (Real.sqrt ξ + Real.sqrt (ξ + 1))
        = Real.sqrt ξ ^ 2 - Real.sqrt (ξ + 1) ^ 2 := by ring
      _ = ξ - (ξ + 1) := by rw [Real.sq_sqrt hξ, Real.sq_sqrt (by linarith)]
      _ = -1 := by ring
  have hpos : 0 < Real.sqrt ξ + Real.sqrt (ξ + 1) := by
    have h1 : 0 ≤ Real.sqrt ξ := Real.sqrt_nonneg ξ
    have h2 : 0 < Real.sqrt (ξ + 1) := Real.sqrt_pos.mpr (by linarith)
    linarith
  have hsub : Real.sqrt ξ - Real.sqrt (ξ + 1) = -1 / (Real.sqrt ξ + Real.sqrt (ξ + 1)) :=
    eq_div_of_mul_eq hpos.ne' hdiff
  rw [hsub, div_pow]
  norm_num

private lemma sq_sub_sqrt_eq_linear {ξ : ℝ} (hξ : 0 ≤ ξ) :
    (Real.sqrt ξ - Real.sqrt (ξ + 1)) ^ 2 = 2 * ξ + 1 - 2 * Real.sqrt (ξ * (ξ + 1)) := by
  rw [sqrt_mul_succ_eq hξ]
  calc (Real.sqrt ξ - Real.sqrt (ξ + 1)) ^ 2
      = Real.sqrt ξ ^ 2 + Real.sqrt (ξ + 1) ^ 2 - 2 * (Real.sqrt ξ * Real.sqrt (ξ + 1)) := by ring
    _ = ξ + (ξ + 1) - 2 * (Real.sqrt ξ * Real.sqrt (ξ + 1)) := by
          rw [Real.sq_sqrt hξ, Real.sq_sqrt (by linarith)]
    _ = 2 * ξ + 1 - 2 * (Real.sqrt ξ * Real.sqrt (ξ + 1)) := by ring

private lemma hasDerivAt_sq_sub_sqrt {ξ : ℝ} (hξ : 0 < ξ) :
    HasDerivAt (fun x : ℝ ↦ (Real.sqrt x - Real.sqrt (x + 1)) ^ 2)
      (-((Real.sqrt ξ - Real.sqrt (ξ + 1)) ^ 2 / Real.sqrt (ξ * (ξ + 1)))) ξ := by
  have hs1 : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt ξ)) ξ :=
    (hasDerivAt_id ξ).sqrt hξ.ne'
  have hs2 : HasDerivAt (fun x : ℝ ↦ Real.sqrt (x + 1)) (1 / (2 * Real.sqrt (ξ + 1))) ξ := by
    have hlin : HasDerivAt (fun x : ℝ ↦ x + 1) 1 ξ := by
      simpa using (hasDerivAt_id ξ).add_const (1 : ℝ)
    simpa [one_div] using hlin.sqrt (by linarith : ξ + 1 ≠ 0)
  have hsub : HasDerivAt (fun x : ℝ ↦ Real.sqrt x - Real.sqrt (x + 1))
      (1 / (2 * Real.sqrt ξ) - 1 / (2 * Real.sqrt (ξ + 1))) ξ :=
    hs1.sub hs2
  have hpow := hsub.pow 2
  have hs1_ne : Real.sqrt ξ ≠ 0 := Real.sqrt_ne_zero'.mpr hξ
  have hs2_ne : Real.sqrt (ξ + 1) ≠ 0 := Real.sqrt_ne_zero'.mpr (by linarith)
  rw [sqrt_mul_succ_eq hξ.le]
  convert hpow using 1
  field_simp
  ring

/-- Exact derivative $\frac{dU}{d\xi}$ of the stable-phase internal energy for $\xi > 0$. -/
theorem hasDerivAt_stableInternalEnergy (mI : ℝ) {ξ : ℝ} (hξ : 0 < ξ) :
    HasDerivAt (stableInternalEnergy mI)
      (mI * ((6 * ξ ^ 2 + 6 * ξ + 1) / (2 * ξ + 1) -
        (3 * ξ ^ 2 + 3 * ξ + 1) / Real.sqrt (ξ * (ξ + 1))) *
        ((Real.sqrt ξ - Real.sqrt (ξ + 1)) ^ 2 / (2 * ξ + 1))) ξ := by
  have hden_ne : 2 * ξ + 1 ≠ 0 := by linarith
  have hnum : HasDerivAt (fun x : ℝ ↦ 3 * x ^ 2 + 3 * x + 1) (6 * ξ + 3) ξ := by
    have h1 : HasDerivAt (fun x : ℝ ↦ 3 * x ^ 2) (3 * (2 * ξ)) ξ := by
      simpa using (hasDerivAt_pow 2 ξ).const_mul 3
    have h2 : HasDerivAt (fun x : ℝ ↦ 3 * x) 3 ξ := by
      simpa using (hasDerivAt_id ξ).const_mul 3
    convert (h1.add h2).add_const 1 using 1
    ring
  have hden : HasDerivAt (fun x : ℝ ↦ 2 * x + 1) 2 ξ := by
    simpa using ((hasDerivAt_id ξ).const_mul 2).add_const 1
  have hrat : HasDerivAt (fun x : ℝ ↦ (3 * x ^ 2 + 3 * x + 1) / (2 * x + 1))
      ((6 * ξ ^ 2 + 6 * ξ + 1) / (2 * ξ + 1) ^ 2) ξ := by
    convert hnum.div hden hden_ne using 1
    field_simp
    ring
  have hfactor : HasDerivAt (fun x : ℝ ↦ mI * ((3 * x ^ 2 + 3 * x + 1) / (2 * x + 1)))
      (mI * ((6 * ξ ^ 2 + 6 * ξ + 1) / (2 * ξ + 1) ^ 2)) ξ :=
    hrat.const_mul mI
  have hprod := hfactor.mul (hasDerivAt_sq_sub_sqrt hξ)
  have hsqrt_ne : Real.sqrt (ξ * (ξ + 1)) ≠ 0 :=
    Real.sqrt_ne_zero'.mpr (mul_pos hξ (by linarith))
  have hfun : stableInternalEnergy mI = fun x : ℝ ↦
      mI * ((3 * x ^ 2 + 3 * x + 1) / (2 * x + 1)) * (Real.sqrt x - Real.sqrt (x + 1)) ^ 2 :=
    rfl
  rw [hfun]
  convert hprod using 1
  field_simp
  ring

/-- Exact derivative $\frac{dN}{d\xi} = -\frac{2}{(2\xi + 1)^2}$ of `stableOccupation` for
$\xi \neq -\frac{1}{2}$. -/
theorem hasDerivAt_stableOccupation {ξ : ℝ} (hξ : 2 * ξ + 1 ≠ 0) :
    HasDerivAt stableOccupation (-2 / (2 * ξ + 1) ^ 2) ξ := by
  have hden : HasDerivAt (fun x : ℝ ↦ 2 * x + 1) 2 ξ := by
    simpa using ((hasDerivAt_id ξ).const_mul 2).add_const 1
  have hinv := hden.inv hξ
  have hfun : stableOccupation = fun x : ℝ ↦ (2 * x + 1)⁻¹ := by
    ext x
    exact stableOccupation_apply x
  rw [hfun]
  convert hinv using 1

/-- Chain-rule identity $\mu(m_I, \xi) = \frac{dU}{d\xi} \left(\frac{dN}{d\xi}\right)^{-1}$ for
$\xi > 0$. -/
theorem stableChemPotential_eq_deriv (mI : ℝ) {ξ : ℝ} (hξ : 0 < ξ) :
    stableChemPotential mI ξ =
      deriv (stableInternalEnergy mI) ξ * (deriv stableOccupation ξ)⁻¹ := by
  have hden_ne : 2 * ξ + 1 ≠ 0 := by linarith
  have hsqrt_ne : Real.sqrt (ξ * (ξ + 1)) ≠ 0 :=
    Real.sqrt_ne_zero'.mpr (mul_pos hξ (by linarith))
  rw [(hasDerivAt_stableInternalEnergy mI hξ).deriv, (hasDerivAt_stableOccupation hden_ne).deriv,
    stableChemPotential_def]
  field_simp
  ring

/-- Thermodynamic identity $T(m_I, \xi) = \frac{2\xi + 1}{4\xi}\bigl(U(m_I, \xi) -
\mu(m_I, \xi) N(\xi)\bigr)$ for $\xi > 0$. -/
theorem stableTemperature_eq_ki (mI : ℝ) {ξ : ℝ} (hξ : 0 < ξ) :
    stableTemperature mI ξ =
      ((2 * ξ + 1) / (4 * ξ)) *
        (stableInternalEnergy mI ξ - stableChemPotential mI ξ * stableOccupation ξ) := by
  have hξ_ne : ξ ≠ 0 := hξ.ne'
  have hden_ne : 2 * ξ + 1 ≠ 0 := by linarith
  have hsqrt_ne : Real.sqrt (ξ * (ξ + 1)) ≠ 0 :=
    Real.sqrt_ne_zero'.mpr (mul_pos hξ (by linarith))
  rw [stableTemperature_def, stableInternalEnergy_def, stableChemPotential_def,
    stableOccupation_apply]
  field_simp
  ring

/-- Exact energy–temperature quotient $\frac{U(m_I, \xi)}{T(m_I, \xi)}$ for $\xi > 0$,
$m_I \neq 0$, and $T(m_I, \xi) \neq 0$. -/
theorem stableEnergyTempRatio_eq {mI ξ : ℝ} (hmI : mI ≠ 0) (hξ : 0 < ξ)
    (hT : stableTemperature mI ξ ≠ 0) :
    stableInternalEnergy mI ξ / stableTemperature mI ξ =
      ((8 / 3 : ℝ) * (ξ / (2 * ξ + 1))) /
        ((4 * ξ ^ 2 + 4 * ξ + 1) / (3 * ξ ^ 2 + 3 * ξ + 1) -
          (2 * ξ + 1) / (3 * Real.sqrt (ξ * (ξ + 1)))) := by
  have hξ_ne : ξ ≠ 0 := hξ.ne'
  have hden_ne : 2 * ξ + 1 ≠ 0 := by linarith
  have hpoly_ne : 3 * ξ ^ 2 + 3 * ξ + 1 ≠ 0 := by positivity
  have hsqrt_ne : Real.sqrt (ξ * (ξ + 1)) ≠ 0 :=
    Real.sqrt_ne_zero'.mpr (mul_pos hξ (by linarith))
  have hsub_ne : Real.sqrt ξ - Real.sqrt (ξ + 1) ≠ 0 := by
    have hlt : Real.sqrt ξ < Real.sqrt (ξ + 1) := Real.sqrt_lt_sqrt hξ.le (by linarith)
    linarith
  have hfac_ne : 4 * ξ ^ 2 + 4 * ξ + 1 -
      ((3 * ξ ^ 2 + 3 * ξ + 1) / (3 * Real.sqrt (ξ * (ξ + 1)))) * (2 * ξ + 1) ≠ 0 := by
    intro h0
    apply hT
    rw [stableTemperature_def, h0, mul_zero, zero_mul]
  rw [stableInternalEnergy_def, stableTemperature_def]
  field_simp

/-- Inversion formula recovering the Bogoliubov vacuum particle count $\xi$ from the
stable-phase one-point correlator $c = \langle 1, h | h, 1 \rangle_-$ for $\xi \ge 0$. -/
theorem vacuumCount_of_onePointCorrelator {ξ : ℝ} (hξ : 0 ≤ ξ) :
    let c := onePointCorrelatorPhase false ξ
    (1 / 4 : ℝ) * (1 / Real.sqrt c + Real.sqrt c) - 1 / 2 = ξ := by
  intro c
  have hsum_pos : 0 < Real.sqrt ξ + Real.sqrt (ξ + 1) := by
    have h1 : 0 ≤ Real.sqrt ξ := Real.sqrt_nonneg ξ
    have h2 : 0 < Real.sqrt (ξ + 1) := Real.sqrt_pos.mpr (by linarith)
    linarith
  have hdiff : (Real.sqrt ξ + Real.sqrt (ξ + 1)) * (Real.sqrt ξ - Real.sqrt (ξ + 1)) = -1 := by
    calc (Real.sqrt ξ + Real.sqrt (ξ + 1)) * (Real.sqrt ξ - Real.sqrt (ξ + 1))
        = Real.sqrt ξ ^ 2 - Real.sqrt (ξ + 1) ^ 2 := by ring
      _ = ξ - (ξ + 1) := by rw [Real.sq_sqrt hξ, Real.sq_sqrt (by linarith)]
      _ = -1 := by ring
  have hc_eq : c = ((Real.sqrt ξ + Real.sqrt (ξ + 1)) ^ 2) ^ 2 := by
    dsimp [c]
    rw [onePointCorrelatorPhase_false]
    have hpow : (Real.sqrt ξ + Real.sqrt (ξ + 1)) ^ 4 *
        (Real.sqrt ξ - Real.sqrt (ξ + 1)) ^ 4 = 1 := by
      calc (Real.sqrt ξ + Real.sqrt (ξ + 1)) ^ 4 * (Real.sqrt ξ - Real.sqrt (ξ + 1)) ^ 4
          = ((Real.sqrt ξ + Real.sqrt (ξ + 1)) * (Real.sqrt ξ - Real.sqrt (ξ + 1))) ^ 4 := by ring
        _ = (-1 : ℝ) ^ 4 := by rw [hdiff]
        _ = 1 := by norm_num
    have hne : (Real.sqrt ξ - Real.sqrt (ξ + 1)) ^ 4 ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hpow
      exact zero_ne_one hpow
    calc 1 / (Real.sqrt ξ - Real.sqrt (ξ + 1)) ^ 4
        = (Real.sqrt ξ + Real.sqrt (ξ + 1)) ^ 4 := div_eq_of_eq_mul hne hpow.symm
      _ = ((Real.sqrt ξ + Real.sqrt (ξ + 1)) ^ 2) ^ 2 := by ring
  have hsqrt_c : Real.sqrt c = (Real.sqrt ξ + Real.sqrt (ξ + 1)) ^ 2 := by
    rw [hc_eq, Real.sqrt_sq (sq_nonneg _)]
  have hinv_c : 1 / Real.sqrt c = (Real.sqrt ξ - Real.sqrt (ξ + 1)) ^ 2 := by
    rw [hsqrt_c]
    exact (sq_sub_sqrt_eq_inv hξ).symm
  rw [hinv_c, hsqrt_c]
  calc (1 / 4 : ℝ) * ((Real.sqrt ξ - Real.sqrt (ξ + 1)) ^ 2 +
        (Real.sqrt ξ + Real.sqrt (ξ + 1)) ^ 2) - 1 / 2
      = (1 / 2 : ℝ) * (Real.sqrt ξ ^ 2 + Real.sqrt (ξ + 1) ^ 2) - 1 / 2 := by ring
    _ = (1 / 2 : ℝ) * (ξ + (ξ + 1)) - 1 / 2 := by
          rw [Real.sq_sqrt hξ, Real.sq_sqrt (by linarith)]
    _ = ξ := by ring

/-- Counterexample at $\xi = \frac{1}{2}$, $m_I = 1$ showing that `stableTemperature 1 (1 / 2) > 0`
whereas `paperTemperatureWrong 1 (1 / 2) < 0` when the factor of $3$ in the denominator of
$\frac{3\xi^2 + 3\xi + 1}{3\sqrt{\xi(\xi + 1)}}$ is omitted. -/
theorem temperature_factor_three_counterexample :
    0 < stableTemperature 1 (1 / 2) ∧ paperTemperatureWrong 1 (1 / 2) < 0 := by
  have hsqrt_pos : 0 < Real.sqrt (3 / 4 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt_lt : Real.sqrt (3 / 4 : ℝ) < 1 := by
    rw [Real.sqrt_lt' one_pos]
    norm_num
  have hsqrt_gt : (4 / 5 : ℝ) < Real.sqrt (3 / 4 : ℝ) := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hsub_pos : 0 < (Real.sqrt (1 / 2 : ℝ) - Real.sqrt (3 / 2 : ℝ)) ^ 2 := by
    have hlt : Real.sqrt (1 / 2 : ℝ) < Real.sqrt (3 / 2 : ℝ) :=
      Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    exact sq_pos_of_ne_zero (sub_ne_zero.mpr hlt.ne)
  have hprod_eq : (1 / 2 : ℝ) * (1 / 2 + 1) = 3 / 4 := by norm_num
  have hadd_eq : (1 / 2 : ℝ) + 1 = 3 / 2 := by norm_num
  constructor
  · rw [stableTemperature_def, hprod_eq, hadd_eq]
    have hbr : 0 < 4 * (1 / 2 : ℝ) ^ 2 + 4 * (1 / 2) + 1 -
        ((3 * (1 / 2) ^ 2 + 3 * (1 / 2) + 1) / (3 * Real.sqrt (3 / 4))) * (2 * (1 / 2) + 1) := by
      have hdiv : (13 / 4 : ℝ) / (3 * Real.sqrt (3 / 4)) * 2 < 4 := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        linarith
      linarith
    have hfac : 0 < 3 * (Real.sqrt (1 / 2 : ℝ) - Real.sqrt (3 / 2 : ℝ)) ^ 2 / (8 * (1 / 2)) := by
      positivity
    nlinarith
  · rw [paperTemperatureWrong_def, hprod_eq, hadd_eq]
    have hbr : 4 * (1 / 2 : ℝ) ^ 2 + 4 * (1 / 2) + 1 -
        ((3 * (1 / 2) ^ 2 + 3 * (1 / 2) + 1) / Real.sqrt (3 / 4)) * (2 * (1 / 2) + 1) < 0 := by
      have hdiv : (4 : ℝ) < (13 / 4 : ℝ) / Real.sqrt (3 / 4) * 2 := by
        rw [div_mul_eq_mul_div, lt_div_iff₀ hsqrt_pos]
        linarith
      linarith
    have hfac : 0 < 3 * (Real.sqrt (1 / 2 : ℝ) - Real.sqrt (3 / 2 : ℝ)) ^ 2 / (8 * (1 / 2)) := by
      positivity
    nlinarith

/-- Witness at $(m_I, \xi) = (1, \frac{1}{2})$ showing that the expanded Helmholtz expression in
`ed.tex:1216-1217` (even after restoring the missing factor of $3$ in the denominator) disagrees
with `stableHelmholtz 1 (1 / 2) = U - T S`, because $\frac{3\xi^2 + 3\xi + 1}{2\xi + 1}$ is
misplaced inside the second term rather than factored outside the braces. -/
theorem helmholtz_expanded_mismatch_witness :
    (1 + 3 * ((2 * (1 / 2 : ℝ) + 1) / (8 * (1 / 2)) * Real.log (2 * (1 / 2) + 1) -
        ((1 / 2 : ℝ) + 1) / (2 * (1 / 2) + 1)) *
      ((3 * (1 / 2 : ℝ) ^ 2 + 3 * (1 / 2) + 1) / (2 * (1 / 2) + 1)) *
      ((4 * (1 / 2 : ℝ) ^ 2 + 4 * (1 / 2) + 1) / (3 * (1 / 2 : ℝ) ^ 2 + 3 * (1 / 2) + 1) -
        (2 * (1 / 2 : ℝ) + 1) / (3 * Real.sqrt ((1 / 2 : ℝ) * (1 / 2 + 1))))) *
      (Real.sqrt (1 / 2 : ℝ) - Real.sqrt (1 / 2 + 1)) ^ 2 ≠
      stableHelmholtz 1 (1 / 2) := by
  have hsub_pos : 0 < (Real.sqrt (1 / 2 : ℝ) - Real.sqrt (1 / 2 + 1)) ^ 2 := by
    have hlt : Real.sqrt (1 / 2 : ℝ) < Real.sqrt (1 / 2 + 1) :=
      Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    exact sq_pos_of_ne_zero (sub_ne_zero.mpr hlt.ne)
  rw [stableHelmholtz_def, helmholtzFreeEnergy_def, stableInternalEnergy_def,
    stableTemperature_def, sqsEntropy_def]
  intro hEq
  have hdiff : (5 / 8 : ℝ) * (Real.sqrt (1 / 2 : ℝ) - Real.sqrt (1 / 2 + 1)) ^ 2 = 0 := by
    linear_combination -hEq
  exact (mul_ne_zero (by norm_num) hsub_pos.ne') hdiff

/-! ### Section 2: Classical Equilibrium Asymptotics (`ξ → ∞`) and Equipartition -/

private lemma tendsto_inv_atTop_zero_real :
    Filter.Tendsto (fun ξ : ℝ ↦ ξ⁻¹) Filter.atTop (nhds 0) :=
  tendsto_inv_atTop_zero

private lemma tendsto_sqrt_one_add_inv_atTop :
    Filter.Tendsto (fun ξ : ℝ ↦ Real.sqrt (1 + ξ⁻¹)) Filter.atTop (nhds 1) := by
  have h1 : Filter.Tendsto (fun ξ : ℝ ↦ 1 + ξ⁻¹) Filter.atTop (nhds 1) := by
    convert tendsto_const_nhds.add tendsto_inv_atTop_zero_real using 2
    norm_num
  convert (Real.continuous_sqrt.tendsto 1).comp h1 using 2
  · rfl
  · exact Real.sqrt_one.symm

private lemma sq_sub_sqrt_eq_inv_scaled {ξ : ℝ} (hξ : 0 < ξ) :
    (Real.sqrt ξ - Real.sqrt (ξ + 1)) ^ 2 =
      1 / (ξ * (1 + Real.sqrt (1 + ξ⁻¹)) ^ 2) := by
  rw [sq_sub_sqrt_eq_inv hξ.le]
  have h1 : Real.sqrt (ξ + 1) = Real.sqrt ξ * Real.sqrt (1 + ξ⁻¹) := by
    have hpos : 0 ≤ ξ := hξ.le
    calc Real.sqrt (ξ + 1)
        = Real.sqrt (ξ * (1 + ξ⁻¹)) := by
            congr 1
            field_simp
      _ = Real.sqrt ξ * Real.sqrt (1 + ξ⁻¹) := Real.sqrt_mul hpos (1 + ξ⁻¹)
  rw [h1]
  have hsq : Real.sqrt ξ ^ 2 = ξ := Real.sq_sqrt hξ.le
  calc 1 / (Real.sqrt ξ + Real.sqrt ξ * Real.sqrt (1 + ξ⁻¹)) ^ 2
      = 1 / (Real.sqrt ξ ^ 2 * (1 + Real.sqrt (1 + ξ⁻¹)) ^ 2) := by ring
    _ = 1 / (ξ * (1 + Real.sqrt (1 + ξ⁻¹)) ^ 2) := by rw [hsq]

private lemma sqrt_mul_succ_eq_scaled {ξ : ℝ} (hξ : 0 < ξ) :
    Real.sqrt (ξ * (ξ + 1)) = ξ * Real.sqrt (1 + ξ⁻¹) := by
  have hpos : 0 ≤ ξ := hξ.le
  calc Real.sqrt (ξ * (ξ + 1))
      = Real.sqrt (ξ ^ 2 * (1 + ξ⁻¹)) := by
          congr 1
          field_simp
    _ = Real.sqrt (ξ ^ 2) * Real.sqrt (1 + ξ⁻¹) := Real.sqrt_mul (sq_nonneg ξ) (1 + ξ⁻¹)
    _ = ξ * Real.sqrt (1 + ξ⁻¹) := by rw [Real.sqrt_sq hpos]

/-- Classical equilibrium limit $\lim_{\xi \to \infty} U(m_I, \xi) = \frac{3}{8} m_I$. -/
theorem tendsto_stableInternalEnergy_atTop (mI : ℝ) :
    Filter.Tendsto (stableInternalEnergy mI) Filter.atTop (nhds ((3 / 8 : ℝ) * mI)) := by
  have hev : (fun ξ : ℝ ↦
      mI * ((3 + 3 * ξ⁻¹ + ξ⁻¹ ^ 2) / (2 + ξ⁻¹)) *
        (1 / (1 + Real.sqrt (1 + ξ⁻¹)) ^ 2)) =ᶠ[Filter.atTop]
      stableInternalEnergy mI := by
    refine (Filter.eventually_gt_atTop (0 : ℝ)).mono fun ξ hξ ↦ ?_
    rw [stableInternalEnergy_def, sq_sub_sqrt_eq_inv_scaled hξ]
    have hξ_ne : ξ ≠ 0 := hξ.ne'
    field_simp
  refine Filter.Tendsto.congr' hev ?_
  have hinv := tendsto_inv_atTop_zero_real
  have hw := tendsto_sqrt_one_add_inv_atTop
  have hrat : Filter.Tendsto (fun ξ : ℝ ↦ (3 + 3 * ξ⁻¹ + ξ⁻¹ ^ 2) / (2 + ξ⁻¹))
      Filter.atTop (nhds (3 / 2 : ℝ)) := by
    have hden' : Filter.Tendsto (fun ξ : ℝ ↦ 2 + ξ⁻¹) Filter.atTop (nhds 2) := by
      convert tendsto_const_nhds.add hinv using 2
      norm_num
    convert ((tendsto_const_nhds.add (hinv.const_mul 3)).add (hinv.pow 2)).div
      hden' (by norm_num) using 2
    norm_num
  have hscale : Filter.Tendsto (fun ξ : ℝ ↦ (1 : ℝ) / (1 + Real.sqrt (1 + ξ⁻¹)) ^ 2)
      Filter.atTop (nhds (1 / 4 : ℝ)) := by
    have hden' : Filter.Tendsto (fun ξ : ℝ ↦ (1 + Real.sqrt (1 + ξ⁻¹)) ^ 2)
        Filter.atTop (nhds 4) := by
      convert (tendsto_const_nhds.add hw).pow 2 using 2
      norm_num
    convert (tendsto_const_nhds : Filter.Tendsto (fun _ : ℝ ↦ (1 : ℝ)) _ (nhds 1)).div
      hden' (by norm_num) using 2
  convert (hrat.const_mul mI).mul hscale using 2
  ring

/-- Classical equilibrium limit $\lim_{\xi \to \infty} T(m_I, \xi) = \frac{3}{16} m_I$. -/
theorem tendsto_stableTemperature_atTop (mI : ℝ) :
    Filter.Tendsto (stableTemperature mI) Filter.atTop (nhds ((3 / 16 : ℝ) * mI)) := by
  have hev : (fun ξ : ℝ ↦
      mI * ((108 + 324 * ξ⁻¹ + 363 * ξ⁻¹ ^ 2 + 186 * ξ⁻¹ ^ 3 + 38 * ξ⁻¹ ^ 4 -
        ξ⁻¹ ^ 5 - ξ⁻¹ ^ 6) /
        (3 * Real.sqrt (1 + ξ⁻¹) * (3 * Real.sqrt (1 + ξ⁻¹) * (4 + 4 * ξ⁻¹ + ξ⁻¹ ^ 2) +
          (3 + 3 * ξ⁻¹ + ξ⁻¹ ^ 2) * (2 + ξ⁻¹)))) *
        (3 / (8 * (1 + Real.sqrt (1 + ξ⁻¹)) ^ 2))) =ᶠ[Filter.atTop]
      stableTemperature mI := by
    refine (Filter.eventually_gt_atTop (0 : ℝ)).mono fun ξ hξ ↦ ?_
    rw [stableTemperature_def, sq_sub_sqrt_eq_inv_scaled hξ, sqrt_mul_succ_eq_scaled hξ]
    set w : ℝ := Real.sqrt (1 + ξ⁻¹)
    have hξ_ne : ξ ≠ 0 := hξ.ne'
    have hw_pos : 0 < w := Real.sqrt_pos.mpr (by positivity)
    have hw_sq : w ^ 2 = 1 + ξ⁻¹ := Real.sq_sqrt (by positivity)
    have hsum_pos : 0 < 3 * ξ * w * (4 * ξ ^ 2 + 4 * ξ + 1) +
        (3 * ξ ^ 2 + 3 * ξ + 1) * (2 * ξ + 1) := by
      positivity
    have hdiff_sq :
        (3 * ξ * w * (4 * ξ ^ 2 + 4 * ξ + 1) - (3 * ξ ^ 2 + 3 * ξ + 1) * (2 * ξ + 1)) *
          (3 * ξ * w * (4 * ξ ^ 2 + 4 * ξ + 1) + (3 * ξ ^ 2 + 3 * ξ + 1) * (2 * ξ + 1)) =
          108 * ξ ^ 6 + 324 * ξ ^ 5 + 363 * ξ ^ 4 + 186 * ξ ^ 3 + 38 * ξ ^ 2 - ξ - 1 := by
      calc (3 * ξ * w * (4 * ξ ^ 2 + 4 * ξ + 1) - (3 * ξ ^ 2 + 3 * ξ + 1) * (2 * ξ + 1)) *
            (3 * ξ * w * (4 * ξ ^ 2 + 4 * ξ + 1) + (3 * ξ ^ 2 + 3 * ξ + 1) * (2 * ξ + 1))
          = 9 * ξ ^ 2 * w ^ 2 * (4 * ξ ^ 2 + 4 * ξ + 1) ^ 2 -
              (3 * ξ ^ 2 + 3 * ξ + 1) ^ 2 * (2 * ξ + 1) ^ 2 := by ring
        _ = 9 * ξ ^ 2 * (1 + ξ⁻¹) * (4 * ξ ^ 2 + 4 * ξ + 1) ^ 2 -
              (3 * ξ ^ 2 + 3 * ξ + 1) ^ 2 * (2 * ξ + 1) ^ 2 := by rw [hw_sq]
        _ = 108 * ξ ^ 6 + 324 * ξ ^ 5 + 363 * ξ ^ 4 + 186 * ξ ^ 3 + 38 * ξ ^ 2 -
              ξ - 1 := by
            field_simp
            ring
    have hbr :
        4 * ξ ^ 2 + 4 * ξ + 1 -
          ((3 * ξ ^ 2 + 3 * ξ + 1) / (3 * (ξ * w))) * (2 * ξ + 1) =
          (108 * ξ ^ 6 + 324 * ξ ^ 5 + 363 * ξ ^ 4 + 186 * ξ ^ 3 + 38 * ξ ^ 2 - ξ - 1) /
            (3 * ξ * w * (3 * ξ * w * (4 * ξ ^ 2 + 4 * ξ + 1) +
              (3 * ξ ^ 2 + 3 * ξ + 1) * (2 * ξ + 1))) := by
      rw [← hdiff_sq]
      field_simp
    rw [hbr]
    change mI * ((108 + 324 * ξ⁻¹ + 363 * ξ⁻¹ ^ 2 + 186 * ξ⁻¹ ^ 3 + 38 * ξ⁻¹ ^ 4 -
        ξ⁻¹ ^ 5 - ξ⁻¹ ^ 6) /
        (3 * w * (3 * w * (4 + 4 * ξ⁻¹ + ξ⁻¹ ^ 2) +
          (3 + 3 * ξ⁻¹ + ξ⁻¹ ^ 2) * (2 + ξ⁻¹)))) *
        (3 / (8 * (1 + w) ^ 2)) =
      mI * ((108 * ξ ^ 6 + 324 * ξ ^ 5 + 363 * ξ ^ 4 + 186 * ξ ^ 3 + 38 * ξ ^ 2 - ξ - 1) /
        (3 * ξ * w * (3 * ξ * w * (4 * ξ ^ 2 + 4 * ξ + 1) +
          (3 * ξ ^ 2 + 3 * ξ + 1) * (2 * ξ + 1)))) *
        (3 * (1 / (ξ * (1 + w) ^ 2)) / (8 * ξ))
    field_simp
  refine Filter.Tendsto.congr' hev ?_
  have hinv := tendsto_inv_atTop_zero_real
  have hw := tendsto_sqrt_one_add_inv_atTop
  have hnum : Filter.Tendsto (fun ξ : ℝ ↦
      108 + 324 * ξ⁻¹ + 363 * ξ⁻¹ ^ 2 + 186 * ξ⁻¹ ^ 3 + 38 * ξ⁻¹ ^ 4 -
        ξ⁻¹ ^ 5 - ξ⁻¹ ^ 6) Filter.atTop (nhds 108) := by
    have hlim : Filter.Tendsto (fun ξ : ℝ ↦
        108 + 324 * ξ⁻¹ + 363 * ξ⁻¹ ^ 2 + 186 * ξ⁻¹ ^ 3 + 38 * ξ⁻¹ ^ 4 -
          ξ⁻¹ ^ 5 - ξ⁻¹ ^ 6) Filter.atTop
        (nhds (108 + 324 * (0 : ℝ) + 363 * 0 ^ 2 + 186 * 0 ^ 3 + 38 * 0 ^ 4 -
          0 ^ 5 - 0 ^ 6)) :=
      ((((((tendsto_const_nhds.add (hinv.const_mul 324)).add
        ((hinv.pow 2).const_mul 363)).add
        ((hinv.pow 3).const_mul 186)).add
        ((hinv.pow 4).const_mul 38)).sub
        (hinv.pow 5)).sub
        (hinv.pow 6))
    simpa using hlim
  have hden : Filter.Tendsto (fun ξ : ℝ ↦
      3 * Real.sqrt (1 + ξ⁻¹) * (3 * Real.sqrt (1 + ξ⁻¹) * (4 + 4 * ξ⁻¹ + ξ⁻¹ ^ 2) +
        (3 + 3 * ξ⁻¹ + ξ⁻¹ ^ 2) * (2 + ξ⁻¹))) Filter.atTop (nhds 54) := by
    have hp1 : Filter.Tendsto (fun ξ : ℝ ↦ 4 + 4 * ξ⁻¹ + ξ⁻¹ ^ 2) Filter.atTop (nhds 4) := by
      simpa using (tendsto_const_nhds.add (hinv.const_mul 4)).add (hinv.pow 2)
    have hp2 : Filter.Tendsto (fun ξ : ℝ ↦ 3 + 3 * ξ⁻¹ + ξ⁻¹ ^ 2) Filter.atTop (nhds 3) := by
      simpa using (tendsto_const_nhds.add (hinv.const_mul 3)).add (hinv.pow 2)
    have hp3 : Filter.Tendsto (fun ξ : ℝ ↦ 2 + ξ⁻¹) Filter.atTop (nhds 2) := by
      simpa using tendsto_const_nhds.add hinv
    have hprod := (hw.const_mul 3).mul (((hw.const_mul 3).mul hp1).add (hp2.mul hp3))
    convert hprod using 1
    norm_num
  have hq : Filter.Tendsto (fun ξ : ℝ ↦
      (108 + 324 * ξ⁻¹ + 363 * ξ⁻¹ ^ 2 + 186 * ξ⁻¹ ^ 3 + 38 * ξ⁻¹ ^ 4 -
        ξ⁻¹ ^ 5 - ξ⁻¹ ^ 6) /
      (3 * Real.sqrt (1 + ξ⁻¹) * (3 * Real.sqrt (1 + ξ⁻¹) * (4 + 4 * ξ⁻¹ + ξ⁻¹ ^ 2) +
        (3 + 3 * ξ⁻¹ + ξ⁻¹ ^ 2) * (2 + ξ⁻¹)))) Filter.atTop (nhds 2) := by
    convert hnum.div hden (by norm_num) using 1
    norm_num
  have hscale : Filter.Tendsto (fun ξ : ℝ ↦ (3 : ℝ) / (8 * (1 + Real.sqrt (1 + ξ⁻¹)) ^ 2))
      Filter.atTop (nhds (3 / 32 : ℝ)) := by
    have hden' : Filter.Tendsto (fun ξ : ℝ ↦ 8 * (1 + Real.sqrt (1 + ξ⁻¹)) ^ 2)
        Filter.atTop (nhds (8 * (1 + (1 : ℝ)) ^ 2)) :=
      ((tendsto_const_nhds.add hw).pow 2).const_mul 8
    convert (tendsto_const_nhds : Filter.Tendsto (fun _ : ℝ ↦ (3 : ℝ)) _ (nhds 3)).div
      hden' (by norm_num) using 2
    norm_num
  convert (hq.const_mul mI).mul hscale using 2
  ring

/-- Classical equipartition limit $\lim_{\xi \to \infty} \frac{U(m_I, \xi)}{T(m_I, \xi)} = 2 =
\frac{f}{2}$ for $m_I \neq 0$, corresponding to $f = 4$ classical spacetime degrees of
freedom (realizing the Section 1 physical thesis `Conjecture` at `ed.tex:64-66`). -/
theorem tendsto_stableEnergyTempRatio_atTop {mI : ℝ} (hmI : mI ≠ 0) :
    Filter.Tendsto (fun ξ : ℝ ↦ stableInternalEnergy mI ξ / stableTemperature mI ξ)
      Filter.atTop (nhds (4 / 2 : ℝ)) := by
  have hU := tendsto_stableInternalEnergy_atTop mI
  have hT := tendsto_stableTemperature_atTop mI
  have hT_ne : (3 / 16 : ℝ) * mI ≠ 0 := by positivity
  convert hU.div hT hT_ne using 1
  field_simp
  norm_num

/-- Classical equilibrium limit $\lim_{\xi \to \infty} P V(m_I, \xi) = 0$. -/
theorem tendsto_stablePV_atTop (mI : ℝ) :
    Filter.Tendsto (stablePV mI) Filter.atTop (nhds 0) := by
  have hT := tendsto_stableTemperature_atTop mI
  have harg : Filter.Tendsto (fun ξ : ℝ ↦ (2 * ξ + 2) / (2 * ξ + 1)) Filter.atTop (nhds 1) := by
    have hev : (fun ξ : ℝ ↦ (2 + 2 * ξ⁻¹) / (2 + ξ⁻¹)) =ᶠ[Filter.atTop]
        fun ξ : ℝ ↦ (2 * ξ + 2) / (2 * ξ + 1) := by
      refine (Filter.eventually_gt_atTop (0 : ℝ)).mono fun ξ hξ ↦ ?_
      have hξ_ne : ξ ≠ 0 := hξ.ne'
      field_simp
    refine Filter.Tendsto.congr' hev ?_
    have hinv := tendsto_inv_atTop_zero_real
    have hden' : Filter.Tendsto (fun ξ : ℝ ↦ 2 + ξ⁻¹) Filter.atTop (nhds 2) := by
      convert tendsto_const_nhds.add hinv using 2
      norm_num
    convert (tendsto_const_nhds.add (hinv.const_mul 2)).div hden' (by norm_num) using 2
    norm_num
  have hlog : Filter.Tendsto (fun ξ : ℝ ↦ Real.log ((2 * ξ + 2) / (2 * ξ + 1)))
      Filter.atTop (nhds (Real.log 1)) :=
    (Real.continuousAt_log one_ne_zero).tendsto.comp harg
  rw [Real.log_one] at hlog
  have hfun : stablePV mI = fun ξ : ℝ ↦
      stableTemperature mI ξ * Real.log ((2 * ξ + 2) / (2 * ξ + 1)) :=
    rfl
  rw [hfun]
  simpa using hT.mul hlog

private lemma tendsto_sqsEntropy_atTop :
    Filter.Tendsto sqsEntropy Filter.atTop Filter.atBot := by
  have hrat : Filter.Tendsto (fun ξ : ℝ ↦ 8 * ξ * (ξ + 1) / (2 * ξ + 1) ^ 2)
      Filter.atTop (nhds 2) := by
    have hev : (fun ξ : ℝ ↦ 8 * (1 + ξ⁻¹) / (2 + ξ⁻¹) ^ 2) =ᶠ[Filter.atTop]
        fun ξ : ℝ ↦ 8 * ξ * (ξ + 1) / (2 * ξ + 1) ^ 2 := by
      refine (Filter.eventually_gt_atTop (0 : ℝ)).mono fun ξ hξ ↦ ?_
      have hξ_ne : ξ ≠ 0 := hξ.ne'
      field_simp
    refine Filter.Tendsto.congr' hev ?_
    have hinv := tendsto_inv_atTop_zero_real
    have hden' : Filter.Tendsto (fun ξ : ℝ ↦ (2 + ξ⁻¹) ^ 2) Filter.atTop (nhds 4) := by
      convert (tendsto_const_nhds.add hinv).pow 2 using 2
      norm_num
    convert ((tendsto_const_nhds.add hinv).const_mul 8).div hden' (by norm_num) using 2
    norm_num
  have hlin : Filter.Tendsto (fun ξ : ℝ ↦ 2 * ξ + 1) Filter.atTop Filter.atTop :=
    (Filter.tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2)).atTop_add tendsto_const_nhds
  have hlog : Filter.Tendsto (fun ξ : ℝ ↦ Real.log (2 * ξ + 1)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp hlin
  have hfun : sqsEntropy = fun ξ : ℝ ↦
      8 * ξ * (ξ + 1) / (2 * ξ + 1) ^ 2 + (-Real.log (2 * ξ + 1)) := by
    ext ξ
    rw [sqsEntropy_def, sub_eq_add_neg]
  rw [hfun]
  exact hrat.add_atBot (Filter.tendsto_neg_atTop_atBot.comp hlog)

private lemma tendsto_pos_mul_atBot {f g : ℝ → ℝ} {l : Filter ℝ} {c : ℝ}
    (hf : Filter.Tendsto f l (nhds c)) (hc : 0 < c) (hg : Filter.Tendsto g l Filter.atBot) :
    Filter.Tendsto (fun x ↦ f x * g x) l Filter.atBot := by
  have h1 : Filter.Tendsto (fun x ↦ -(f x * (-g x))) l Filter.atBot :=
    Filter.tendsto_neg_atTop_atBot.comp
      (hf.pos_mul_atTop hc (Filter.tendsto_neg_atBot_atTop.comp hg))
  simpa using h1

/-- Classical equilibrium limit $\lim_{\xi \to \infty} T S(m_I, \xi) = -\infty$ for $m_I > 0$. -/
theorem tendsto_stableTS_atTop {mI : ℝ} (hmI : 0 < mI) :
    Filter.Tendsto (stableTS mI) Filter.atTop Filter.atBot := by
  have hT := tendsto_stableTemperature_atTop mI
  have hS := tendsto_sqsEntropy_atTop
  have hfun : stableTS mI = fun ξ : ℝ ↦ stableTemperature mI ξ * sqsEntropy ξ := rfl
  rw [hfun]
  exact tendsto_pos_mul_atBot hT (by positivity) hS

/-- Classical equilibrium limit $\lim_{\xi \to \infty} F(m_I, \xi) = +\infty$ for $m_I > 0$. -/
theorem tendsto_stableHelmholtz_atTop {mI : ℝ} (hmI : 0 < mI) :
    Filter.Tendsto (stableHelmholtz mI) Filter.atTop Filter.atTop := by
  have hU := tendsto_stableInternalEnergy_atTop mI
  have hTS := tendsto_stableTS_atTop hmI
  have hfun : stableHelmholtz mI = fun ξ : ℝ ↦
      stableInternalEnergy mI ξ + (-stableTS mI ξ) := by
    ext ξ
    rw [stableHelmholtz_def, helmholtzFreeEnergy_def, stableTS_def]
    ring
  rw [hfun]
  exact hU.add_atTop (Filter.tendsto_neg_atBot_atTop.comp hTS)

/-- Classical equilibrium limit $\lim_{\xi \to \infty} G(m_I, \xi) = +\infty$ for $m_I > 0$. -/
theorem tendsto_stableGibbs_atTop {mI : ℝ} (hmI : 0 < mI) :
    Filter.Tendsto (stableGibbs mI) Filter.atTop Filter.atTop := by
  have hF := tendsto_stableHelmholtz_atTop hmI
  have hPV := tendsto_stablePV_atTop mI
  have hfun : stableGibbs mI = fun ξ : ℝ ↦ stableHelmholtz mI ξ + stablePV mI ξ := by
    ext ξ
    rw [stableGibbs_def, gibbsFreeEnergy_eq_helmholtzFreeEnergy_add, stableHelmholtz_def]
  rw [hfun]
  exact hF.atTop_add hPV

/-- Classical equilibrium limit $\lim_{\xi \to \infty} H(m_I, \xi) = \frac{3}{8} m_I$. -/
theorem tendsto_stableEnthalpy_atTop (mI : ℝ) :
    Filter.Tendsto (stableEnthalpy mI) Filter.atTop (nhds ((3 / 8 : ℝ) * mI)) := by
  have hU := tendsto_stableInternalEnergy_atTop mI
  have hPV := tendsto_stablePV_atTop mI
  have hfun : stableEnthalpy mI = fun ξ : ℝ ↦ stableInternalEnergy mI ξ + stablePV mI ξ := rfl
  rw [hfun]
  simpa using hU.add hPV

/-! ### Section 3: Cold Big Bang Initial-Data Limits (`ξ → 0⁺`) -/

private lemma tendsto_sqrt_nhdsGT_zero :
    Filter.Tendsto Real.sqrt (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have h0 : Filter.Tendsto Real.sqrt (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.sqrt 0)) :=
    (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds
  simpa using h0

private lemma tendsto_sqrt_succ_nhdsGT_zero :
    Filter.Tendsto (fun ξ : ℝ ↦ Real.sqrt (ξ + 1)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  have hcont : Continuous (fun ξ : ℝ ↦ Real.sqrt (ξ + 1)) := by fun_prop
  have h0 : Filter.Tendsto (fun ξ : ℝ ↦ Real.sqrt (ξ + 1))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.sqrt (0 + 1))) :=
    (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  simpa using h0

private lemma tendsto_sq_sub_sqrt_nhdsGT_zero :
    Filter.Tendsto (fun ξ : ℝ ↦ (Real.sqrt ξ - Real.sqrt (ξ + 1)) ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  have hsub := tendsto_sqrt_nhdsGT_zero.sub tendsto_sqrt_succ_nhdsGT_zero
  convert hsub.pow 2 using 1
  norm_num

/-- Cold Big Bang limit $\lim_{\xi \to 0^+} N(\xi) = 1$ for the mean occupation number. -/
theorem tendsto_stableOccupation_nhdsGT :
    Filter.Tendsto stableOccupation (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  have hden : Filter.Tendsto (fun ξ : ℝ ↦ 2 * ξ + 1) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    have hlin : Filter.Tendsto (fun ξ : ℝ ↦ 2 * ξ + 1) (nhds 0) (nhds (2 * (0 : ℝ) + 1)) :=
      ((continuousAt_id.const_mul 2).add continuousAt_const).tendsto
    simpa using hlin.mono_left nhdsWithin_le_nhds
  have hfun : stableOccupation = fun ξ : ℝ ↦ 1 / (2 * ξ + 1) := rfl
  rw [hfun]
  have hconst : Filter.Tendsto (fun _ : ℝ ↦ (1 : ℝ)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) :=
    tendsto_const_nhds
  convert hconst.div hden one_ne_zero using 2
  simp

/-- Cold Big Bang limit $\lim_{\xi \to 0^+} U(m_I, \xi) = m_I$ for the internal energy. -/
theorem tendsto_stableInternalEnergy_nhdsGT (mI : ℝ) :
    Filter.Tendsto (stableInternalEnergy mI) (nhdsWithin 0 (Set.Ioi 0)) (nhds mI) := by
  have hpoly : Filter.Tendsto (fun ξ : ℝ ↦ 3 * ξ ^ 2 + 3 * ξ + 1)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    have hcont : Continuous (fun ξ : ℝ ↦ 3 * ξ ^ 2 + 3 * ξ + 1) := by fun_prop
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hden : Filter.Tendsto (fun ξ : ℝ ↦ 2 * ξ + 1) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    have hcont : Continuous (fun ξ : ℝ ↦ 2 * ξ + 1) := by fun_prop
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have htot := ((hpoly.div hden one_ne_zero).const_mul mI).mul tendsto_sq_sub_sqrt_nhdsGT_zero
  have hfun : stableInternalEnergy mI = fun ξ : ℝ ↦
      mI * ((3 * ξ ^ 2 + 3 * ξ + 1) / (2 * ξ + 1)) * (Real.sqrt ξ - Real.sqrt (ξ + 1)) ^ 2 :=
    rfl
  rw [hfun]
  simpa using htot

/-- Cold Big Bang limit $\lim_{\xi \to 0^+} \ln\frac{2\xi + 2}{2\xi + 1} = \ln 2$ for the
dimensionless equation-of-state ratio $PV / T$. -/
theorem tendsto_stablePV_div_T_nhdsGT :
    Filter.Tendsto (fun ξ : ℝ ↦ Real.log ((2 * ξ + 2) / (2 * ξ + 1)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.log 2)) := by
  have hcont : ContinuousAt (fun ξ : ℝ ↦ (2 * ξ + 2) / (2 * ξ + 1)) 0 :=
    ((continuousAt_id.const_mul 2).add continuousAt_const).div
      ((continuousAt_id.const_mul 2).add continuousAt_const) (by norm_num)
  have harg : Filter.Tendsto (fun ξ : ℝ ↦ (2 * ξ + 2) / (2 * ξ + 1))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 2) := by
    have h0 : Filter.Tendsto (fun ξ : ℝ ↦ (2 * ξ + 2) / (2 * ξ + 1))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds ((2 * (0 : ℝ) + 2) / (2 * 0 + 1))) :=
      hcont.tendsto.mono_left nhdsWithin_le_nhds
    convert h0 using 2
    norm_num
  exact (Real.continuousAt_log two_ne_zero).tendsto.comp harg

private lemma tendsto_inv_sqrt_nhdsGT_zero :
    Filter.Tendsto (fun ξ : ℝ ↦ (Real.sqrt ξ)⁻¹) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
  refine tendsto_inv_nhdsGT_zero.comp ?_
  rw [tendsto_nhdsWithin_iff]
  refine ⟨tendsto_sqrt_nhdsGT_zero, ?_⟩
  exact eventually_nhdsWithin_of_forall fun ξ hξ ↦ Real.sqrt_pos.mpr hξ

/-- Cold Big Bang limit $\lim_{\xi \to 0^+} \mu(m_I, \xi) = +\infty$ for $m_I > 0$. -/
theorem tendsto_stableChemPotential_nhdsGT {mI : ℝ} (hmI : 0 < mI) :
    Filter.Tendsto (stableChemPotential mI) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
  have hev : (fun ξ : ℝ ↦
      mI * (((3 * ξ ^ 2 + 3 * ξ + 1) * (2 * ξ + 1)) / (2 * Real.sqrt (ξ + 1)) -
        Real.sqrt ξ * (3 * ξ ^ 2 + 3 * ξ + 1 / 2)) *
        (Real.sqrt ξ - Real.sqrt (ξ + 1)) ^ 2 * (Real.sqrt ξ)⁻¹) =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
      stableChemPotential mI := by
    refine eventually_nhdsWithin_of_forall fun ξ hξ ↦ ?_
    have hξ_pos : 0 < ξ := hξ
    rw [stableChemPotential_def, sqrt_mul_succ_eq hξ_pos.le]
    have hs1 : Real.sqrt ξ ≠ 0 := Real.sqrt_ne_zero'.mpr hξ_pos
    have hs2 : Real.sqrt (ξ + 1) ≠ 0 := Real.sqrt_ne_zero'.mpr (by linarith)
    field_simp
    ring
  refine Filter.Tendsto.congr' hev ?_
  have h1 : Filter.Tendsto (fun ξ : ℝ ↦
      ((3 * ξ ^ 2 + 3 * ξ + 1) * (2 * ξ + 1)) / (2 * Real.sqrt (ξ + 1)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 / 2 : ℝ)) := by
    have hnum : Filter.Tendsto (fun ξ : ℝ ↦ (3 * ξ ^ 2 + 3 * ξ + 1) * (2 * ξ + 1))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
      have hcont : Continuous (fun ξ : ℝ ↦ (3 * ξ ^ 2 + 3 * ξ + 1) * (2 * ξ + 1)) := by
        fun_prop
      simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    have hden := tendsto_sqrt_succ_nhdsGT_zero.const_mul 2
    convert hnum.div hden (by norm_num) using 1
    norm_num
  have h2 : Filter.Tendsto (fun ξ : ℝ ↦ Real.sqrt ξ * (3 * ξ ^ 2 + 3 * ξ + 1 / 2))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hpoly : Filter.Tendsto (fun ξ : ℝ ↦ 3 * ξ ^ 2 + 3 * ξ + 1 / 2)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 / 2 : ℝ)) := by
      have hcont : Continuous (fun ξ : ℝ ↦ 3 * ξ ^ 2 + 3 * ξ + 1 / 2) := by fun_prop
      simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    simpa using tendsto_sqrt_nhdsGT_zero.mul hpoly
  have hpref : Filter.Tendsto (fun ξ : ℝ ↦
      mI * (((3 * ξ ^ 2 + 3 * ξ + 1) * (2 * ξ + 1)) / (2 * Real.sqrt (ξ + 1)) -
        Real.sqrt ξ * (3 * ξ ^ 2 + 3 * ξ + 1 / 2)) *
        (Real.sqrt ξ - Real.sqrt (ξ + 1)) ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (mI / 2)) := by
    convert ((h1.sub h2).const_mul mI).mul tendsto_sq_sub_sqrt_nhdsGT_zero using 2
    ring
  exact hpref.pos_mul_atTop (by positivity) tendsto_inv_sqrt_nhdsGT_zero

private lemma tendsto_xi_mul_stableTemperature_nhdsGT {mI : ℝ} (hmI : 0 < mI) :
    Filter.Tendsto (fun ξ : ℝ ↦ ξ * stableTemperature mI ξ)
      (nhdsWithin 0 (Set.Ioi 0)) Filter.atBot := by
  have hev : (fun ξ : ℝ ↦
      mI * (Real.sqrt (ξ * (ξ + 1)) * (4 * ξ ^ 2 + 4 * ξ + 1) -
        (3 * ξ ^ 2 + 3 * ξ + 1) * (2 * ξ + 1) / 3) *
        (3 * (Real.sqrt ξ - Real.sqrt (ξ + 1)) ^ 2 / (8 * Real.sqrt (ξ + 1))) *
        (Real.sqrt ξ)⁻¹) =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
      fun ξ : ℝ ↦ ξ * stableTemperature mI ξ := by
    refine eventually_nhdsWithin_of_forall fun ξ hξ ↦ ?_
    dsimp only
    have hξ_pos : 0 < ξ := hξ
    rw [stableTemperature_def, sqrt_mul_succ_eq hξ_pos.le]
    have hξ_ne : ξ ≠ 0 := hξ_pos.ne'
    have hs1 : Real.sqrt ξ ≠ 0 := Real.sqrt_ne_zero'.mpr hξ_pos
    have hs2 : Real.sqrt (ξ + 1) ≠ 0 := Real.sqrt_ne_zero'.mpr (by linarith)
    field_simp
  refine Filter.Tendsto.congr' hev ?_
  have h1 : Filter.Tendsto (fun ξ : ℝ ↦
      Real.sqrt (ξ * (ξ + 1)) * (4 * ξ ^ 2 + 4 * ξ + 1))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hs : Filter.Tendsto (fun ξ : ℝ ↦ Real.sqrt (ξ * (ξ + 1)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have heq : (fun ξ : ℝ ↦ Real.sqrt (ξ * (ξ + 1))) =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
          fun ξ : ℝ ↦ Real.sqrt ξ * Real.sqrt (ξ + 1) :=
        eventually_nhdsWithin_of_forall fun ξ hξ ↦ sqrt_mul_succ_eq hξ.le
      refine Filter.Tendsto.congr' heq.symm ?_
      simpa using tendsto_sqrt_nhdsGT_zero.mul tendsto_sqrt_succ_nhdsGT_zero
    have hpoly : Filter.Tendsto (fun ξ : ℝ ↦ 4 * ξ ^ 2 + 4 * ξ + 1)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
      have hcont : Continuous (fun ξ : ℝ ↦ 4 * ξ ^ 2 + 4 * ξ + 1) := by fun_prop
      simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    simpa using hs.mul hpoly
  have h2 : Filter.Tendsto (fun ξ : ℝ ↦ (3 * ξ ^ 2 + 3 * ξ + 1) * (2 * ξ + 1) / 3)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 / 3 : ℝ)) := by
    have hcont : Continuous (fun ξ : ℝ ↦ (3 * ξ ^ 2 + 3 * ξ + 1) * (2 * ξ + 1) / 3) := by
      fun_prop
    have h0 : Filter.Tendsto (fun ξ : ℝ ↦ (3 * ξ ^ 2 + 3 * ξ + 1) * (2 * ξ + 1) / 3)
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds ((3 * (0 : ℝ) ^ 2 + 3 * 0 + 1) * (2 * 0 + 1) / 3)) :=
      (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    convert h0 using 2
    norm_num
  have h3 : Filter.Tendsto
      (fun ξ : ℝ ↦ 3 * (Real.sqrt ξ - Real.sqrt (ξ + 1)) ^ 2 / (8 * Real.sqrt (ξ + 1)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (3 / 8 : ℝ)) := by
    have hnum := tendsto_sq_sub_sqrt_nhdsGT_zero.const_mul 3
    have hden := tendsto_sqrt_succ_nhdsGT_zero.const_mul 8
    convert hnum.div hden (by norm_num) using 1
    norm_num
  have hpref : Filter.Tendsto (fun ξ : ℝ ↦
      mI * (Real.sqrt (ξ * (ξ + 1)) * (4 * ξ ^ 2 + 4 * ξ + 1) -
        (3 * ξ ^ 2 + 3 * ξ + 1) * (2 * ξ + 1) / 3) *
        (3 * (Real.sqrt ξ - Real.sqrt (ξ + 1)) ^ 2 / (8 * Real.sqrt (ξ + 1))))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (-mI / 8)) := by
    convert ((h1.sub h2).const_mul mI).mul h3 using 2
    ring
  exact hpref.neg_mul_atTop (by linarith) tendsto_inv_sqrt_nhdsGT_zero

/-- Cold Big Bang limit $\lim_{\xi \to 0^+} T(m_I, \xi) = -\infty$ for $m_I > 0$. -/
theorem tendsto_stableTemperature_nhdsGT {mI : ℝ} (hmI : 0 < mI) :
    Filter.Tendsto (stableTemperature mI) (nhdsWithin 0 (Set.Ioi 0)) Filter.atBot := by
  have hev : (fun ξ : ℝ ↦ (ξ * stableTemperature mI ξ) * ξ⁻¹) =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
      stableTemperature mI := by
    refine eventually_nhdsWithin_of_forall fun ξ hξ ↦ ?_
    have hξ_ne : ξ ≠ 0 := hξ.ne'
    field_simp
  refine Filter.Tendsto.congr' hev ?_
  exact (tendsto_xi_mul_stableTemperature_nhdsGT hmI).atBot_mul_atTop₀ tendsto_inv_nhdsGT_zero

/-- Exact derivative $S'(\xi) = \frac{2(1 - 2\xi)(3 + 2\xi)}{(2\xi + 1)^3}$ of the
space-quantum-states entropy for $2\xi + 1 > 0$. -/
theorem hasDerivAt_sqsEntropy {ξ : ℝ} (hξ : 0 < 2 * ξ + 1) :
    HasDerivAt sqsEntropy (2 * (1 - 2 * ξ) * (3 + 2 * ξ) / (2 * ξ + 1) ^ 3) ξ := by
  have hden_ne : 2 * ξ + 1 ≠ 0 := hξ.ne'
  have hnum : HasDerivAt (fun x : ℝ ↦ 8 * x * (x + 1)) (16 * ξ + 8) ξ := by
    have h1 : HasDerivAt (fun x : ℝ ↦ 8 * x) 8 ξ := by
      simpa using (hasDerivAt_id ξ).const_mul 8
    have h2 : HasDerivAt (fun x : ℝ ↦ x + 1) 1 ξ := by
      simpa using (hasDerivAt_id ξ).add_const (1 : ℝ)
    convert h1.mul h2 using 1
    ring
  have hden : HasDerivAt (fun x : ℝ ↦ (2 * x + 1) ^ 2) (4 * (2 * ξ + 1)) ξ := by
    have hlin : HasDerivAt (fun x : ℝ ↦ 2 * x + 1) 2 ξ := by
      simpa using ((hasDerivAt_id ξ).const_mul 2).add_const 1
    convert hlin.pow 2 using 1
    ring
  have hrat : HasDerivAt (fun x : ℝ ↦ 8 * x * (x + 1) / (2 * x + 1) ^ 2)
      (8 / (2 * ξ + 1) ^ 3) ξ := by
    convert hnum.div hden (pow_ne_zero 2 hden_ne) using 1
    field_simp
    ring
  have hlog : HasDerivAt (fun x : ℝ ↦ Real.log (2 * x + 1)) (2 / (2 * ξ + 1)) ξ := by
    have hlin : HasDerivAt (fun x : ℝ ↦ 2 * x + 1) 2 ξ := by
      simpa using ((hasDerivAt_id ξ).const_mul 2).add_const 1
    convert hlin.log hden_ne using 1
  have hfun : sqsEntropy = fun x : ℝ ↦
      8 * x * (x + 1) / (2 * x + 1) ^ 2 - Real.log (2 * x + 1) :=
    rfl
  rw [hfun]
  convert hrat.sub hlog using 1
  field_simp
  ring

private lemma tendsto_sqsEntropy_nhdsGT :
    Filter.Tendsto sqsEntropy (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hcont : ContinuousAt sqsEntropy 0 :=
    (hasDerivAt_sqsEntropy (by norm_num)).continuousAt
  have h0 : Filter.Tendsto sqsEntropy (nhdsWithin 0 (Set.Ioi 0)) (nhds (sqsEntropy 0)) :=
    hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hval : sqsEntropy 0 = 0 := by
    rw [sqsEntropy_def]
    norm_num
  rwa [hval] at h0

private lemma tendsto_sqsEntropy_div_xi_nhdsGT :
    Filter.Tendsto (fun ξ : ℝ ↦ sqsEntropy ξ / ξ) (nhdsWithin 0 (Set.Ioi 0)) (nhds 6) := by
  have h0 : (0 : ℝ) < 2 * 0 + 1 := by norm_num
  have hderiv : HasDerivAt sqsEntropy 6 0 := by
    convert hasDerivAt_sqsEntropy h0 using 1
    norm_num
  have hslope := hderiv.tendsto_slope
  have hev : slope sqsEntropy 0 =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
      fun ξ : ℝ ↦ sqsEntropy ξ / ξ := by
    refine eventually_nhdsWithin_of_forall fun ξ _ ↦ ?_
    dsimp only
    have h0' : sqsEntropy 0 = 0 := by
      rw [sqsEntropy_def]
      norm_num
    rw [slope_def_field, h0', sub_zero, sub_zero, div_eq_inv_mul]
  have hmono : Filter.Tendsto (slope sqsEntropy 0) (nhdsWithin 0 (Set.Ioi 0)) (nhds 6) :=
    hslope.mono_left (nhdsWithin_mono 0 fun _ (hx : _ ∈ Set.Ioi (0 : ℝ)) ↦ hx.ne')
  exact hmono.congr' hev

/-- Cold Big Bang limit $\lim_{\xi \to 0^+} F(m_I, \xi) = +\infty$ for $m_I > 0$. -/
theorem tendsto_stableHelmholtz_nhdsGT {mI : ℝ} (hmI : 0 < mI) :
    Filter.Tendsto (stableHelmholtz mI) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
  have hev : (fun ξ : ℝ ↦
      stableInternalEnergy mI ξ +
        -((sqsEntropy ξ / ξ) * (ξ * stableTemperature mI ξ))) =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
      stableHelmholtz mI := by
    refine eventually_nhdsWithin_of_forall fun ξ hξ ↦ ?_
    dsimp only
    have hξ_ne : ξ ≠ 0 := hξ.ne'
    rw [stableHelmholtz_def, helmholtzFreeEnergy_def]
    field_simp
    ring
  refine Filter.Tendsto.congr' hev ?_
  have hU := tendsto_stableInternalEnergy_nhdsGT mI
  have hprod : Filter.Tendsto
      (fun ξ : ℝ ↦ (sqsEntropy ξ / ξ) * (ξ * stableTemperature mI ξ))
      (nhdsWithin 0 (Set.Ioi 0)) Filter.atBot :=
    tendsto_pos_mul_atBot tendsto_sqsEntropy_div_xi_nhdsGT (by norm_num)
      (tendsto_xi_mul_stableTemperature_nhdsGT hmI)
  exact hU.add_atTop (Filter.tendsto_neg_atBot_atTop.comp hprod)

/-- Cold Big Bang limit $\lim_{\xi \to 0^+} G(m_I, \xi) = -\infty$ for $m_I > 0$. -/
theorem tendsto_stableGibbs_nhdsGT {mI : ℝ} (hmI : 0 < mI) :
    Filter.Tendsto (stableGibbs mI) (nhdsWithin 0 (Set.Ioi 0)) Filter.atBot := by
  have hU := tendsto_stableInternalEnergy_nhdsGT mI
  have hT := tendsto_stableTemperature_nhdsGT hmI
  have hdiff : Filter.Tendsto
      (fun ξ : ℝ ↦ Real.log ((2 * ξ + 2) / (2 * ξ + 1)) - sqsEntropy ξ)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.log 2)) := by
    simpa using tendsto_stablePV_div_T_nhdsGT.sub tendsto_sqsEntropy_nhdsGT
  have hprod := tendsto_pos_mul_atBot hdiff (Real.log_pos one_lt_two) hT
  have hfun : stableGibbs mI = fun ξ : ℝ ↦
      stableInternalEnergy mI ξ +
        (Real.log ((2 * ξ + 2) / (2 * ξ + 1)) - sqsEntropy ξ) * stableTemperature mI ξ := by
    ext ξ
    rw [stableGibbs_def, gibbsFreeEnergy_def, stablePV_def]
    ring
  rw [hfun]
  exact hU.add_atBot hprod

/-- Cold Big Bang limit $\lim_{\xi \to 0^+} H(m_I, \xi) = -\infty$ for $m_I > 0$. -/
theorem tendsto_stableEnthalpy_nhdsGT {mI : ℝ} (hmI : 0 < mI) :
    Filter.Tendsto (stableEnthalpy mI) (nhdsWithin 0 (Set.Ioi 0)) Filter.atBot := by
  have hU := tendsto_stableInternalEnergy_nhdsGT mI
  have hPV : Filter.Tendsto (stablePV mI) (nhdsWithin 0 (Set.Ioi 0)) Filter.atBot := by
    have hmul := tendsto_pos_mul_atBot tendsto_stablePV_div_T_nhdsGT (Real.log_pos one_lt_two)
      (tendsto_stableTemperature_nhdsGT hmI)
    refine hmul.congr fun ξ ↦ ?_
    rw [stablePV_def, mul_comm]
  have hfun : stableEnthalpy mI = fun ξ : ℝ ↦ stableInternalEnergy mI ξ + stablePV mI ξ := rfl
  rw [hfun]
  exact hU.add_atBot hPV

/-! ### Section 4: Bose Condensation at Maximum Entropy (`ξ = 1 / 2`) -/

private lemma continuousOn_sqsEntropy_Ici : ContinuousOn sqsEntropy (Set.Ici (0 : ℝ)) := by
  intro ξ hξ
  have hpos : 0 < 2 * ξ + 1 := by linarith [Set.mem_Ici.mp hξ]
  exact (hasDerivAt_sqsEntropy hpos).continuousAt.continuousWithinAt

/-- Strict monotonicity of `sqsEntropy` on $[0, \frac{1}{2}]$. -/
theorem sqsEntropy_strictMonoOn_Icc :
    StrictMonoOn sqsEntropy (Set.Icc (0 : ℝ) (1 / 2)) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 (1 / 2))
    (continuousOn_sqsEntropy_Ici.mono Set.Icc_subset_Ici_self) fun ξ hξ ↦ ?_
  rw [interior_Icc] at hξ
  have hpos : 0 < 2 * ξ + 1 := by linarith [hξ.1]
  rw [(hasDerivAt_sqsEntropy hpos).deriv]
  have h1 : 0 < 1 - 2 * ξ := by linarith [hξ.2]
  have h2 : 0 < 3 + 2 * ξ := by linarith [hξ.1]
  positivity

/-- Strict antitonicity of `sqsEntropy` on $[\frac{1}{2}, \infty)$. -/
theorem sqsEntropy_strictAntiOn_Ici :
    StrictAntiOn sqsEntropy (Set.Ici (1 / 2 : ℝ)) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici (1 / 2))
    (continuousOn_sqsEntropy_Ici.mono (Set.Ici_subset_Ici.mpr (by norm_num))) fun ξ hξ ↦ ?_
  rw [interior_Ici] at hξ
  have hgt : (1 / 2 : ℝ) < ξ := hξ
  have hpos : 0 < 2 * ξ + 1 := by linarith
  rw [(hasDerivAt_sqsEntropy hpos).deriv]
  have h1 : 1 - 2 * ξ < 0 := by linarith
  have h2 : 0 < 3 + 2 * ξ := by linarith
  have hnum : 2 * (1 - 2 * ξ) * (3 + 2 * ξ) < 0 := by nlinarith
  exact div_neg_of_neg_of_pos hnum (pow_pos hpos 3)

/-- Global maximum entropy bound: for every $\xi \ge 0$, $S(\xi) \le S(\frac{1}{2}) =
\frac{3}{2} - \ln 2$. -/
theorem sqsEntropy_le_condensate {ξ : ℝ} (hξ : 0 ≤ ξ) :
    sqsEntropy ξ ≤ sqsEntropy (1 / 2) ∧ sqsEntropy (1 / 2) = 3 / 2 - Real.log 2 := by
  have hval : sqsEntropy (1 / 2) = 3 / 2 - Real.log 2 := by
    rw [sqsEntropy_def]
    norm_num
  refine ⟨?_, hval⟩
  rcases le_total ξ (1 / 2) with hle | hge
  · exact sqsEntropy_strictMonoOn_Icc.monotoneOn ⟨hξ, hle⟩ ⟨by norm_num, le_rfl⟩ hle
  · exact sqsEntropy_strictAntiOn_Ici.antitoneOn le_rfl hge hge

/-- Strict global maximum entropy property: for every $\xi \ge 0$ with $\xi \neq \frac{1}{2}$,
$S(\xi) < S(\frac{1}{2})$. -/
theorem sqsEntropy_lt_condensate {ξ : ℝ} (hξ : 0 ≤ ξ) (hne : ξ ≠ 1 / 2) :
    sqsEntropy ξ < sqsEntropy (1 / 2) := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact sqsEntropy_strictMonoOn_Icc ⟨hξ, hlt.le⟩ ⟨by norm_num, le_rfl⟩ hlt
  · exact sqsEntropy_strictAntiOn_Ici le_rfl hgt.le hgt

/-- Exact thermodynamic characterization of the Bose condensate state at $\xi = \frac{1}{2}$
(Section 6.5, realizing the Section 1 physical thesis `Conjecture` at `ed.tex:64-66`):
mean occupation number $N = \frac{1}{2}$, condensate mass $m_{\mathrm{cond}} = m_I (2 - \sqrt{3})$,
entropy $S = \frac{3}{2} - \ln 2$, equation-of-state ratio $\frac{PV}{T} = \ln\frac{3}{2}$,
internal energy $U = \frac{13}{8}(2 - \sqrt{3})\,m_I$, chemical potential
$\mu = \left(\frac{13\sqrt{3}}{6} - \frac{11}{4}\right)(2 - \sqrt{3})\,m_I$, and temperature
$T = \frac{3}{4}\left(4 - \frac{13\sqrt{3}}{9}\right)(2 - \sqrt{3})\,m_I$. -/
theorem condensate_exact_values (mI : ℝ) :
    stableOccupation (1 / 2) = 1 / 2 ∧
      phaseMass false mI (1 / 2) = mI * (2 - Real.sqrt 3) ∧
      sqsEntropy (1 / 2) = 3 / 2 - Real.log 2 ∧
      Real.log ((2 * (1 / 2 : ℝ) + 2) / (2 * (1 / 2 : ℝ) + 1)) = Real.log (3 / 2) ∧
      stableInternalEnergy mI (1 / 2) = mI * (13 / 8) * (2 - Real.sqrt 3) ∧
      stableChemPotential mI (1 / 2) =
        mI * (13 * Real.sqrt 3 / 6 - 11 / 4) * (2 - Real.sqrt 3) ∧
      stableTemperature mI (1 / 2) =
        mI * (3 / 4) * (4 - 13 * Real.sqrt 3 / 9) * (2 - Real.sqrt 3) := by
  have hthree : (0 : ℝ) ≤ 3 := by norm_num
  have hfour : (4 : ℝ) = 2 ^ 2 := by norm_num
  have hnonneg : (0 : ℝ) ≤ 2 := by norm_num
  have h34 : Real.sqrt ((1 / 2 : ℝ) * (1 / 2 + 1)) = Real.sqrt 3 / 2 := by
    have hmul : (1 / 2 : ℝ) * (1 / 2 + 1) = 3 / 4 := by norm_num
    rw [hmul, Real.sqrt_div hthree, hfour, Real.sqrt_sq hnonneg]
  have hsq : (Real.sqrt (1 / 2 : ℝ) - Real.sqrt (1 / 2 + 1)) ^ 2 = 2 - Real.sqrt 3 := by
    rw [sq_sub_sqrt_eq_linear (by norm_num), h34]
    ring
  have hsqrt3_ne : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hsqrt3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsqrt3_cube : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by
    calc Real.sqrt 3 ^ 3 = Real.sqrt 3 ^ 2 * Real.sqrt 3 := by ring
      _ = 3 * Real.sqrt 3 := by rw [hsqrt3_sq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [stableOccupation_def]
    norm_num
  · rw [phaseMass_false, hsq]
  · exact (sqsEntropy_le_condensate (by norm_num : (0 : ℝ) ≤ 1 / 2)).2
  · congr 1
    norm_num
  · rw [stableInternalEnergy_def, hsq]
    ring
  · rw [stableChemPotential_def, hsq, h34]
    field_simp
    ring_nf
    simp only [hsqrt3_cube, hsqrt3_sq]
    ring
  · rw [stableTemperature_def, hsq, h34]
    field_simp
    ring_nf
    simp only [hsqrt3_cube, hsqrt3_sq]
    ring

/-- Existence and uniqueness of the positive zero crossing $\xi > \frac{1}{2}$ where
`sqsEntropy ξ = 0`. -/
theorem existsUnique_pos_sqsEntropy_eq_zero :
    ∃! ξ : ℝ, 1 / 2 < ξ ∧ sqsEntropy ξ = 0 := by
  have hhalf_pos : 0 < sqsEntropy (1 / 2) := by
    rw [(sqsEntropy_le_condensate (by norm_num : (0 : ℝ) ≤ 1 / 2)).2]
    linarith [Real.log_two_lt_d9]
  have hfour_neg : sqsEntropy 4 < 0 := sqsEntropy_neg_at_four
  have hcont : ContinuousOn sqsEntropy (Set.Icc (1 / 2 : ℝ) 4) :=
    continuousOn_sqsEntropy_Ici.mono fun x hx ↦ le_trans (by norm_num) hx.1
  obtain ⟨ξ, hξ_mem, hξ_zero⟩ :=
    intermediate_value_Icc' (by norm_num : (1 / 2 : ℝ) ≤ 4) hcont ⟨hfour_neg.le, hhalf_pos.le⟩
  have hξ_ne : ξ ≠ 1 / 2 := fun heq ↦ by
    rw [heq] at hξ_zero
    linarith
  have hξ_gt : 1 / 2 < ξ := lt_of_le_of_ne hξ_mem.1 hξ_ne.symm
  refine ⟨ξ, ⟨hξ_gt, hξ_zero⟩, fun η ⟨hη_gt, hη_zero⟩ ↦ ?_⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := sqsEntropy_strictAntiOn_Ici hη_gt.le hξ_gt.le hlt
    linarith
  · have := sqsEntropy_strictAntiOn_Ici hξ_gt.le hη_gt.le hgt
    linarith

private lemma sqrt_three_bounds :
    (1.7320508 : ℝ) < Real.sqrt 3 ∧ Real.sqrt 3 < 1.7320509 :=
  ⟨(Real.lt_sqrt (by norm_num)).mpr (by norm_num),
    (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)⟩

private lemma sqrt_three_mul_log_two_bounds :
    (1.7320508 : ℝ) * 0.6931471803 < Real.sqrt 3 * Real.log 2 ∧
      Real.sqrt 3 * Real.log 2 < (1.7320509 : ℝ) * 0.6931471808 := by
  obtain ⟨hs_lo, hs_hi⟩ := sqrt_three_bounds
  have hl_lo : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hl_hi : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  exact ⟨mul_lt_mul'' hs_lo hl_lo (by norm_num) (by norm_num),
    mul_lt_mul'' hs_hi hl_hi (Real.sqrt_nonneg 3) (lt_trans (by norm_num) hl_lo).le⟩

private lemma sqrt_three_mul_log_three_bounds :
    (1.7320508 : ℝ) * 1.0986122885 < Real.sqrt 3 * Real.log 3 ∧
      Real.sqrt 3 * Real.log 3 < (1.7320509 : ℝ) * 1.0986122888 := by
  obtain ⟨hs_lo, hs_hi⟩ := sqrt_three_bounds
  have hl_lo : (1.0986122885 : ℝ) < Real.log 3 := Real.log_three_gt_d9
  have hl_hi : Real.log 3 < 1.0986122888 := Real.log_three_lt_d9
  exact ⟨mul_lt_mul'' hs_lo hl_lo (by norm_num) (by norm_num),
    mul_lt_mul'' hs_hi hl_hi (Real.sqrt_nonneg 3) (lt_trans (by norm_num) hl_lo).le⟩

/-- Five-decimal-place bounds $0.26794 < 2 - \sqrt{3} < 0.26796$ on the condensate mass ratio
$m_{\mathrm{cond}} / m_I$. -/
theorem condensate_mass_ratio_bounds :
    (0.26794 : ℝ) < 2 - Real.sqrt 3 ∧ 2 - Real.sqrt 3 < 0.26796 := by
  obtain ⟨hlo, hhi⟩ := sqrt_three_bounds
  constructor <;> linarith

/-- Five-decimal-place bounds $0.43541 < U(m_I, \frac{1}{2}) / m_I < 0.43543$ for
$m_I \neq 0$. -/
theorem stableInternalEnergy_half_bounds {mI : ℝ} (hmI : mI ≠ 0) :
    (0.43541 : ℝ) < stableInternalEnergy mI (1 / 2) / mI ∧
      stableInternalEnergy mI (1 / 2) / mI < 0.43543 := by
  have hU := (condensate_exact_values mI).2.2.2.2.1
  rw [hU, mul_assoc, mul_div_cancel_left₀ _ hmI]
  obtain ⟨hlo, hhi⟩ := sqrt_three_bounds
  constructor <;> linarith

/-- Five-decimal-place bounds $0.26868 < \mu(m_I, \frac{1}{2}) / m_I < 0.26870$ for
$m_I \neq 0$. -/
theorem stableChemPotential_half_bounds {mI : ℝ} (hmI : mI ≠ 0) :
    (0.26868 : ℝ) < stableChemPotential mI (1 / 2) / mI ∧
      stableChemPotential mI (1 / 2) / mI < 0.26870 := by
  have hmu := (condensate_exact_values mI).2.2.2.2.2.1
  have hmul : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hSimp :
      mI * (13 * Real.sqrt 3 / 6 - 11 / 4) * (2 - Real.sqrt 3) / mI =
        (85 * Real.sqrt 3 - 144) / 12 := by
    calc mI * (13 * Real.sqrt 3 / 6 - 11 / 4) * (2 - Real.sqrt 3) / mI
        = (85 * Real.sqrt 3 - 26 * (Real.sqrt 3 * Real.sqrt 3) - 66) / 12 := by
            field_simp
            ring
      _ = (85 * Real.sqrt 3 - 144) / 12 := by
            rw [hmul]
            ring
  rw [hmu, hSimp]
  obtain ⟨hlo, hhi⟩ := sqrt_three_bounds
  constructor <;> linarith

/-- Five-decimal-place bounds $0.30106 < T(m_I, \frac{1}{2}) / m_I < 0.30108$ for
$m_I \neq 0$. -/
theorem stableTemperature_half_bounds {mI : ℝ} (hmI : mI ≠ 0) :
    (0.30106 : ℝ) < stableTemperature mI (1 / 2) / mI ∧
      stableTemperature mI (1 / 2) / mI < 0.30108 := by
  have hT := (condensate_exact_values mI).2.2.2.2.2.2
  have hmul : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hSimp :
      mI * (3 / 4) * (4 - 13 * Real.sqrt 3 / 9) * (2 - Real.sqrt 3) / mI =
        (111 - 62 * Real.sqrt 3) / 12 := by
    calc mI * (3 / 4) * (4 - 13 * Real.sqrt 3 / 9) * (2 - Real.sqrt 3) / mI
        = (72 - 62 * Real.sqrt 3 + 13 * (Real.sqrt 3 * Real.sqrt 3)) / 12 := by
            field_simp
            ring
      _ = (111 - 62 * Real.sqrt 3) / 12 := by
            rw [hmul]
            ring
  rw [hT, hSimp]
  obtain ⟨hlo, hhi⟩ := sqrt_three_bounds
  constructor <;> linarith

/-- Five-decimal-place bounds $0.19249 < F(m_I, \frac{1}{2}) / m_I < 0.19251$ for
$m_I \neq 0$. -/
theorem stableHelmholtz_half_bounds {mI : ℝ} (hmI : mI ≠ 0) :
    (0.19249 : ℝ) < stableHelmholtz mI (1 / 2) / mI ∧
      stableHelmholtz mI (1 / 2) / mI < 0.19251 := by
  have hU := (condensate_exact_values mI).2.2.2.2.1
  have hT := (condensate_exact_values mI).2.2.2.2.2.2
  have hS := (condensate_exact_values mI).2.2.1
  have hmul : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hSimp :
      stableHelmholtz mI (1 / 2) / mI =
        (13 / 8 : ℝ) * (2 - Real.sqrt 3) -
          ((111 - 62 * Real.sqrt 3) / 12) * (3 / 2 - Real.log 2) := by
    rw [stableHelmholtz_def, helmholtzFreeEnergy_def, hU, hT, hS]
    calc (mI * (13 / 8) * (2 - Real.sqrt 3) -
            mI * (3 / 4) * (4 - 13 * Real.sqrt 3 / 9) * (2 - Real.sqrt 3) *
              (3 / 2 - Real.log 2)) / mI
        = (13 / 8 : ℝ) * (2 - Real.sqrt 3) -
            ((72 - 62 * Real.sqrt 3 + 13 * (Real.sqrt 3 * Real.sqrt 3)) / 12) *
              (3 / 2 - Real.log 2) := by
            field_simp
            ring
      _ = (13 / 8 : ℝ) * (2 - Real.sqrt 3) -
            ((111 - 62 * Real.sqrt 3) / 12) * (3 / 2 - Real.log 2) := by
            rw [hmul]
            ring
  rw [hSimp]
  obtain ⟨hs_lo, hs_hi⟩ := sqrt_three_bounds
  obtain ⟨hp_lo, hp_hi⟩ := sqrt_three_mul_log_two_bounds
  have hl_lo : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hl_hi : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  constructor <;> linarith

/-- Five-decimal-place bounds $0.31456 < G(m_I, \frac{1}{2}) / m_I < 0.31458$ for
$m_I \neq 0$. -/
theorem stableGibbs_half_bounds {mI : ℝ} (hmI : mI ≠ 0) :
    (0.31456 : ℝ) < stableGibbs mI (1 / 2) / mI ∧
      stableGibbs mI (1 / 2) / mI < 0.31458 := by
  have hU := (condensate_exact_values mI).2.2.2.2.1
  have hT := (condensate_exact_values mI).2.2.2.2.2.2
  have hS := (condensate_exact_values mI).2.2.1
  have hPV := (condensate_exact_values mI).2.2.2.1
  have hmul : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hlog : Real.log (3 / 2 : ℝ) = Real.log 3 - Real.log 2 :=
    Real.log_div (by norm_num) (by norm_num)
  have hSimp :
      stableGibbs mI (1 / 2) / mI =
        (13 / 8 : ℝ) * (2 - Real.sqrt 3) -
          ((111 - 62 * Real.sqrt 3) / 12) * (3 / 2 - Real.log 3) := by
    rw [stableGibbs_def, gibbsFreeEnergy_def, stablePV_def, hU, hT, hS, hPV, hlog]
    calc (mI * (13 / 8) * (2 - Real.sqrt 3) -
            mI * (3 / 4) * (4 - 13 * Real.sqrt 3 / 9) * (2 - Real.sqrt 3) *
              (3 / 2 - Real.log 2) +
            mI * (3 / 4) * (4 - 13 * Real.sqrt 3 / 9) * (2 - Real.sqrt 3) *
              (Real.log 3 - Real.log 2)) / mI
        = (13 / 8 : ℝ) * (2 - Real.sqrt 3) -
            ((72 - 62 * Real.sqrt 3 + 13 * (Real.sqrt 3 * Real.sqrt 3)) / 12) *
              (3 / 2 - Real.log 3) := by
            field_simp
            ring
      _ = (13 / 8 : ℝ) * (2 - Real.sqrt 3) -
            ((111 - 62 * Real.sqrt 3) / 12) * (3 / 2 - Real.log 3) := by
            rw [hmul]
            ring
  rw [hSimp]
  obtain ⟨hs_lo, hs_hi⟩ := sqrt_three_bounds
  obtain ⟨hp_lo, hp_hi⟩ := sqrt_three_mul_log_three_bounds
  have hl_lo : (1.0986122885 : ℝ) < Real.log 3 := Real.log_three_gt_d9
  have hl_hi : Real.log 3 < 1.0986122888 := Real.log_three_lt_d9
  constructor <;> linarith

/-- Five-decimal-place bounds $0.55748 < H(m_I, \frac{1}{2}) / m_I < 0.55750$ for
$m_I \neq 0$. -/
theorem stableEnthalpy_half_bounds {mI : ℝ} (hmI : mI ≠ 0) :
    (0.55748 : ℝ) < stableEnthalpy mI (1 / 2) / mI ∧
      stableEnthalpy mI (1 / 2) / mI < 0.55750 := by
  have hU := (condensate_exact_values mI).2.2.2.2.1
  have hT := (condensate_exact_values mI).2.2.2.2.2.2
  have hPV := (condensate_exact_values mI).2.2.2.1
  have hmul : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hlog : Real.log (3 / 2 : ℝ) = Real.log 3 - Real.log 2 :=
    Real.log_div (by norm_num) (by norm_num)
  have hSimp :
      stableEnthalpy mI (1 / 2) / mI =
        (13 / 8 : ℝ) * (2 - Real.sqrt 3) +
          ((111 - 62 * Real.sqrt 3) / 12) * (Real.log 3 - Real.log 2) := by
    rw [stableEnthalpy_def, enthalpy_def, stablePV_def, hU, hT, hPV, hlog]
    calc (mI * (13 / 8) * (2 - Real.sqrt 3) +
            mI * (3 / 4) * (4 - 13 * Real.sqrt 3 / 9) * (2 - Real.sqrt 3) *
              (Real.log 3 - Real.log 2)) / mI
        = (13 / 8 : ℝ) * (2 - Real.sqrt 3) +
            ((72 - 62 * Real.sqrt 3 + 13 * (Real.sqrt 3 * Real.sqrt 3)) / 12) *
              (Real.log 3 - Real.log 2) := by
            field_simp
            ring
      _ = (13 / 8 : ℝ) * (2 - Real.sqrt 3) +
            ((111 - 62 * Real.sqrt 3) / 12) * (Real.log 3 - Real.log 2) := by
            rw [hmul]
            ring
  rw [hSimp]
  obtain ⟨hs_lo, hs_hi⟩ := sqrt_three_bounds
  obtain ⟨hp2_lo, hp2_hi⟩ := sqrt_three_mul_log_two_bounds
  obtain ⟨hp3_lo, hp3_hi⟩ := sqrt_three_mul_log_three_bounds
  have hl2_lo : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hl2_hi : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hl3_lo : (1.0986122885 : ℝ) < Real.log 3 := Real.log_three_gt_d9
  have hl3_hi : Real.log 3 < 1.0986122888 := Real.log_three_lt_d9
  constructor <;> linarith

end Papers.arxiv_0803_1533

end
