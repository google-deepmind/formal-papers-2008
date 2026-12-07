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

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Basic.Complex.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Perturbative Mass Series, Tachyon Surface, and One-Point Correlator Poles

Formalizes Sections 4.3 and 5 of L. A. Glinka, *Quantum gravity as the way from spacetime to space
quantum states thermodynamics* (`ed.tex`, `arXiv:0803.1533v6`),
proved under standard Lean axioms.

## Main declarations

- **Classical bosonic field theory and integral representation**: `bosonLagrangian`,
  `bosonHamiltonian`, `bosonHamiltonian_eq_legendre`, `bosonAction_eq_lagrangian_integral`,
  `eulerLagrange_iff_kleinGordon`, `massSq_algebraic_of_integrals`, `modifiedODE_integral_rep`,
  `kleinGordon_vs_modifiedODE_counterexample`, `constHamiltonian_massSq_eq_zero`.
- **Tachyon groundstate, perturbation series, and parameter surface**: `tachyonMassSq`,
  `renormTachyonMassSq`, `renormTachyonMassSq_zero_eq`, `renormTachyonMassSq_zero_ne_tachyonMassSq`,
  `tachyonSurfaceMap`, `tachyon_soe_iff_param`, `tachyon_soe_imp_surface`,
  `pertMassSqFull`, `pertMassSqCorr`, `pertMassSqExact`, `pertMassSqFull_eq_simplified`,
  `pertMassSqCorr_eq_four_mul_pertMassSqFull`, `pertMassSqFull_ne_exact_witness`,
  `pertOrderTerm`, `hasSum_pertOrderTerm`, `tachyonMassSq_add_tsum_pertOrderTerm`,
  `pertOrderTerm_constPert`, `pertOrderTerm_constPert_ne_constPertTerm`.
- **Constant perturbations, inverse-volume power series, and cosmological constant**:
  `constPertTerm`, `constPertMassSq`, `hasSum_constPertTerm`, `massSeriesCoeff`,
  `hasSum_massSeriesCoeff`, `tsum_massSeriesCoeff_eq_four_mul_pertMassSqExact`,
  `normalStressEnergy`, `darkMatterEnergyDensity`, `cosmologicalLambda_upper_bound_iff`,
  `cosmologicalLambda_eq_of_darkMatter`, `cosmologicalLambda_erratum_witness`.
- **Rational one-point correlator, regularization, and graviton poles**:
  `constPertCorrelatorRatio`, `regCorrelatorRatio`, `relativeCorrelator`, `unitTachyonCorrelator`,
  `gravitonPoleDeltaSq`, `noDetectionTheta`, `constPertCorrelatorRatio_eq_inv`,
  `constPertCorrelatorRatio_reg_eq`, `relativeCorrelator_unitTachyon`,
  `gravitonPole_denominator_zero_iff`, `noDetectionTheta_root_and_bounds`,
  `unitTachyonCorrelator_strictMonoOn_Ioo`, `unitTachyonCorrelator_sign_on_Ioo`,
  `gravitonPoleDeltaSq_pos_and_strictAntiOn`, `gravitonPoleDeltaSq_neg_on_Ioo`.

## Source correspondence

- Section 4.3 (eq. (130), Figures 1–2): `pertMassSqCorr`, `constPertCorrelatorRatio`,
  `regCorrelatorRatio`, `relativeCorrelator`, `unitTachyonCorrelator`, `gravitonPoleDeltaSq`,
  `noDetectionTheta`, `constPertCorrelatorRatio_eq_inv`, `constPertCorrelatorRatio_reg_eq`,
  `relativeCorrelator_unitTachyon`, `gravitonPole_denominator_zero_iff`,
  `noDetectionTheta_root_and_bounds`, `unitTachyonCorrelator_strictMonoOn_Ioo`,
  `unitTachyonCorrelator_sign_on_Ioo`, `gravitonPoleDeltaSq_pos_and_strictAntiOn`,
  `gravitonPoleDeltaSq_neg_on_Ioo`.
- Section 5.1: `bosonLagrangian`,
  `bosonHamiltonian`, `bosonHamiltonian_eq_legendre`, `bosonAction_eq_lagrangian_integral`,
  `eulerLagrange_iff_kleinGordon`, `massSq_algebraic_of_integrals`, `modifiedODE_integral_rep`,
  `kleinGordon_vs_modifiedODE_counterexample`.
- Section 5.2: `tachyonMassSq`, `renormTachyonMassSq`, `renormTachyonMassSq_zero_eq`,
  `renormTachyonMassSq_zero_ne_tachyonMassSq`, `constHamiltonian_massSq_eq_zero`,
  `pertOrderTerm`, `hasSum_pertOrderTerm`, `tachyonMassSq_add_tsum_pertOrderTerm`,
  `pertMassSqFull`, `pertMassSqExact`, `pertMassSqFull_eq_simplified`,
  `pertMassSqFull_ne_exact_witness`.
- Section 5.3 (eq. (183), Figure 3): `tachyonSurfaceMap`, `tachyon_soe_iff_param`,
  `tachyon_soe_imp_surface`, `constPertTerm`, `pertOrderTerm_constPert`,
  `pertOrderTerm_constPert_ne_constPertTerm`, `constPertMassSq`, `hasSum_constPertTerm`,
  `massSeriesCoeff`, `hasSum_massSeriesCoeff`, `normalStressEnergy`, `darkMatterEnergyDensity`,
  `cosmologicalLambda_upper_bound_iff`, `cosmologicalLambda_eq_of_darkMatter`,
  `cosmologicalLambda_erratum_witness`.

## Formalization Notes

- **Section 5.1 and Section 5.2**:
  Eliminating $m^2[h]\Psi^2[h] = -\Psi''[h]\Psi[h]$ from the Klein–Gordon–Fock equation
  eq. (147) and the Hamiltonian eq. (153) yields $\Psi''[h]\Psi[h] = (\Psi'[h])^2 - 2H[h]$,
  whereas eq. (155) states $\Psi''[h]\Psi[h] = 2H[h] - (\Psi'[h])^2$ with the opposite sign on
  $\Psi''[h]\Psi[h]$. For $\Psi(h) = \sin h$ and $m(h) = 1$, eq. (147) holds everywhere with
  constant nonzero Hamiltonian $H(h) = 1/2$, while eq. (155) holds at $h = 0$ and fails at
  $h = \pi/2$ (`kleinGordon_vs_modifiedODE_counterexample`). Moreover, eq. (162) forces
  $m^2[h] = 0$ for every constant $H[h] = H_0 \neq 0$ (`constHamiltonian_massSq_eq_zero`),
  contradicting $m^2 = 1$ for $\Psi(h) = \sin h$.
- **Section 4.3 and Sections 5.2–5.3**: First, eq. (130) (`pertMassSqCorr`) omits the
  overall factor $1/4$
  present in eq. (182) (`pertMassSqFull`), so `pertMassSqCorr = 4 * pertMassSqFull`. Second,
  summing $m_0^2[h] + \sum_{k=1}^\infty \delta^{(k)} m^2[h]$ from eq. (167) (`tachyonMassSq`)
  and eq. (181) (`pertOrderTerm`) yields `pertMassSqExact` (`hasSum_pertOrderTerm`,
  `tachyonMassSq_add_tsum_pertOrderTerm`), whereas eq. (182) (`pertMassSqFull`) carries an extra
  factor $\alpha_2$ multiplying $\alpha_1^2 + 2\alpha_1$ (`pertMassSqFull_eq_simplified`),
  differing from `pertMassSqExact` at $(\Delta, \alpha_0, \alpha_1, \alpha_2) = (1, 0, 1, 2)$
  (`pertMassSqFull_ne_exact_witness`). Third, substituting the constant-perturbation values
  $(\alpha_0, \alpha_1, \alpha_2) = (\varepsilon, \Delta\varepsilon, \Delta^2\varepsilon/2)$ into
  eq. (181) gives $\delta^{(k)}m^2 = (-1)^{k-1}\frac{k+1}{4 \cdot 2^k}\Delta^{k-2}\varepsilon^k$
  (`pertOrderTerm_constPert`) rather than eq. (192) (`constPertTerm`, witnessed at
  $(\Delta, \varepsilon, k) = (1, 1, 1)$ by `pertOrderTerm_constPert_ne_constPertTerm`), and the
  inverse-volume power series eqs. (194)–(195) (`massSeriesCoeff`, with $G[n] = n - 1$ for
  $n \ge 1$ as in `ed.tex:866`) sums to $4 \cdot \mathrm{pertMassSqExact}$
  (`tsum_massSeriesCoeff_eq_four_mul_pertMassSqExact`), again without the factor $1/4$.
- **Section 5.2**: The renormalized tachyon formula eq. (170) omits the
  denominator factor $4$ from eq. (167), reducing at $\eta = 0$ to
  $-1/\Delta^2 = 4 m_0^2(\Delta)$ (`renormTachyonMassSq_zero_eq`,
  `renormTachyonMassSq_zero_ne_tachyonMassSq`) rather than $-1/(4\Delta^2)$.
- **Section 5.3**: Substituting $m^2 = \frac{4}{h}\rho_{\mathrm{DM}}$ from
  eq. (202) into $\frac{2}{3h}(R - 2\Lambda - 6\varrho) = m^2$ yields
  $\Lambda = \frac{R - 6(\varrho + \rho_{\mathrm{DM}})}{2}$ (`cosmologicalLambda_eq_of_darkMatter`),
  whereas eq. (205) writes $\Lambda = \frac{R - 3(\varrho + \rho_{\mathrm{DM}})}{2}$, omitting
  a factor of $2$ on $\varrho + \rho_{\mathrm{DM}}$ (`cosmologicalLambda_erratum_witness`).
-/

public section

open Filter MeasureTheory Set Topology

namespace Papers.arxiv_0803_1533

/-! ### 1. Classical field theory Lagrangian, Legendre Hamiltonian, and integral formula -/

/-- Classical bosonic field Lagrangian $L(\psi, \psi') = \frac{1}{2}((\psi')^2 - m^2 \psi^2)$. -/
@[expose] noncomputable def bosonLagrangian (m ψ dψ : ℝ) : ℝ :=
  (1 / 2) * (dψ ^ 2 - m ^ 2 * ψ ^ 2)

/-- Definitional unfolding of `bosonLagrangian`. -/
theorem bosonLagrangian_def (m ψ dψ : ℝ) :
    bosonLagrangian m ψ dψ = (1 / 2) * (dψ ^ 2 - m ^ 2 * ψ ^ 2) := rfl

@[simp]
theorem bosonLagrangian_apply (m ψ dψ : ℝ) :
    bosonLagrangian m ψ dψ = 2⁻¹ * (dψ ^ 2 - m ^ 2 * ψ ^ 2) := by
  rw [bosonLagrangian_def]
  norm_num

/-- Classical bosonic field Hamiltonian $H(\psi, \pi) = \frac{1}{2}(\pi^2 + m^2 \psi^2)$. -/
@[expose] noncomputable def bosonHamiltonian (m ψ π : ℝ) : ℝ :=
  (1 / 2) * (π ^ 2 + m ^ 2 * ψ ^ 2)

/-- Definitional unfolding of `bosonHamiltonian`. -/
theorem bosonHamiltonian_def (m ψ π : ℝ) :
    bosonHamiltonian m ψ π = (1 / 2) * (π ^ 2 + m ^ 2 * ψ ^ 2) := rfl

@[simp]
theorem bosonHamiltonian_apply (m ψ π : ℝ) :
    bosonHamiltonian m ψ π = 2⁻¹ * (π ^ 2 + m ^ 2 * ψ ^ 2) := by
  rw [bosonHamiltonian_def]
  norm_num

/-- Legendre duality $H(\psi, \pi) = \pi \psi' - L(\psi, \psi')$ under $\pi = \psi'$. -/
theorem bosonHamiltonian_eq_legendre (m ψ π dψ : ℝ) (hπ : π = dψ) :
    bosonHamiltonian m ψ π = π * dψ - bosonLagrangian m ψ dψ := by
  rw [bosonHamiltonian_def, bosonLagrangian_def, hπ]
  ring

/-- First-order Euler–Lagrange system equivalent to the 1D Klein–Gordon–Fock equation. -/
theorem eulerLagrange_iff_kleinGordon {m ψ π : ℝ → ℝ} {x ddψ : ℝ}
    (hψ : ∀ y : ℝ, HasDerivAt ψ (π y) y) (hπ : HasDerivAt π ddψ x) :
    (ddψ + m x ^ 2 * ψ x = 0 ∧ π x - deriv ψ x = 0) ↔
      deriv (deriv ψ) x + m x ^ 2 * ψ x = 0 := by
  have hderiv : deriv ψ = π := funext fun y ↦ (hψ y).deriv
  rw [hderiv, hπ.deriv]
  simp only [sub_self, and_true]

/-- Action integration by parts for $C^2$ fields with vanishing boundary flux $\psi \psi'$. -/
theorem bosonAction_eq_lagrangian_integral {m ψ : ℝ → ℝ} (a b : ℝ)
    (hm : Continuous m) (hψ : ContDiff ℝ 2 ψ)
    (ha : ψ a * deriv ψ a = 0) (hb : ψ b * deriv ψ b = 0) :
    -(1 / 2) * ∫ x in a..b, ψ x * (deriv (deriv ψ) x + m x ^ 2 * ψ x) =
      ∫ x in a..b, bosonLagrangian (m x) (ψ x) (deriv ψ x) := by
  have hc0 : Continuous ψ := hψ.continuous
  have hc1 : Continuous (deriv ψ) := hψ.continuous_deriv (by norm_num)
  have hψ1 : ContDiff ℝ 1 (deriv ψ) := hψ.deriv'
  have hc2 : Continuous (deriv (deriv ψ)) := hψ1.continuous_deriv (by norm_num)
  have hd1 : ∀ x : ℝ, HasDerivAt ψ (deriv ψ x) x := fun x ↦
    (hψ.differentiable (by norm_num) x).hasDerivAt
  have hd2 : ∀ x : ℝ, HasDerivAt (deriv ψ) (deriv (deriv ψ) x) x := fun x ↦
    (hψ1.differentiable (by norm_num) x).hasDerivAt
  have hprod : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun t ↦ ψ t * deriv ψ t)
        (deriv ψ x * deriv ψ x + ψ x * deriv (deriv ψ) x) x :=
    fun x hx ↦ (hd1 x).mul (hd2 x)
  have hint_prod : IntervalIntegrable
      (fun x ↦ deriv ψ x * deriv ψ x + ψ x * deriv (deriv ψ) x) volume a b :=
    ((hc1.mul hc1).add (hc0.mul hc2)).intervalIntegrable a b
  have hftc : ∫ x in a..b, (deriv ψ x * deriv ψ x + ψ x * deriv (deriv ψ) x) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprod hint_prod, ha, hb, sub_zero]
  have hint_lhs : IntervalIntegrable
      (fun x ↦ ψ x * (deriv (deriv ψ) x + m x ^ 2 * ψ x)) volume a b :=
    (hc0.mul (hc2.add ((hm.pow 2).mul hc0))).intervalIntegrable a b
  have hint_lag : IntervalIntegrable
      (fun x ↦ bosonLagrangian (m x) (ψ x) (deriv ψ x)) volume a b := by
    simp only [bosonLagrangian_def]
    exact (continuous_const.mul ((hc1.pow 2).sub ((hm.pow 2).mul (hc0.pow 2)))).intervalIntegrable
      a b
  have hcongr : ∫ x in a..b, bosonLagrangian (m x) (ψ x) (deriv ψ x) =
      ∫ x in a..b, (-(1 / 2) * (ψ x * (deriv (deriv ψ) x + m x ^ 2 * ψ x)) +
        (1 / 2) * (deriv ψ x * deriv ψ x + ψ x * deriv (deriv ψ) x)) := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [bosonLagrangian_def]
    ring
  rw [hcongr, intervalIntegral.integral_add (hint_lhs.const_mul _) (hint_prod.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hftc, mul_zero,
    add_zero]

/-- Algebraic recovery of $m^2$ from phase-space integrals when $I_2 \neq 0$. -/
theorem massSq_algebraic_of_integrals {ψ π I1 I2 H mSq : ℝ}
    (hψ2 : ψ ^ 2 = 4 * I2) (hπψ : π * ψ = 2 * I1)
    (hH : 2 * H = π ^ 2 + mSq * ψ ^ 2) (hI2 : I2 ≠ 0) :
    mSq = (1 / 4) * (2 * H / I2 - (I1 / I2) ^ 2) := by
  have hψ_ne : ψ ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by decide)] at hψ2
    exact hI2 (by linarith)
  have hπ : π = 2 * I1 / ψ := eq_div_of_mul_eq hψ_ne hπψ
  rw [hπ] at hH
  have hH1 : 2 * H * ψ ^ 2 = 4 * I1 ^ 2 + mSq * (ψ ^ 2) ^ 2 := by
    field_simp at hH
    linarith
  rw [hψ2] at hH1
  have hlin : 4 * mSq * I2 ^ 2 = 2 * H * I2 - I1 ^ 2 := by linarith
  calc
    mSq = (4 * mSq * I2 ^ 2) / (4 * I2 ^ 2) := by field_simp
    _ = (2 * H * I2 - I1 ^ 2) / (4 * I2 ^ 2) := by rw [hlin]
    _ = (1 / 4) * (2 * H / I2 - (I1 / I2) ^ 2) := by field_simp

/-- Double-integral representation of $\psi(h)^2$ under the modified first-order ODE. -/
theorem modifiedODE_integral_rep {ψ dψ H : ℝ → ℝ} {hI h : ℝ}
    (hH : IntervalIntegrable H volume hI h)
    (hd1 : ∀ x ∈ Set.uIcc hI h, HasDerivAt (fun t ↦ ψ t * dψ t) (2 * H x) x)
    (hd2 : ∀ x ∈ Set.uIcc hI h, HasDerivAt ψ (dψ x) x)
    (hbd1 : ψ hI * dψ hI = 0) (hbd2 : ψ hI = 0) :
    ψ h ^ 2 = 4 * ∫ x in hI..h, ∫ y in hI..x, H y := by
  have hstep1 : ∀ x ∈ Set.uIcc hI h, ψ x * dψ x = 2 * ∫ y in hI..x, H y := by
    intro x hx
    have hsub : Set.uIcc hI x ⊆ Set.uIcc hI h := Set.uIcc_subset_uIcc_left hx
    have hHx : IntervalIntegrable (fun y ↦ 2 * H y) volume hI x :=
      (hH.mono_set hsub).const_mul 2
    have hint : ∫ y in hI..x, 2 * H y = ψ x * dψ x - ψ hI * dψ hI :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y hy ↦ hd1 y (hsub hy)) hHx
    rw [intervalIntegral.integral_const_mul, hbd1, sub_zero] at hint
    exact hint.symm
  have hsq : ∀ x ∈ Set.uIcc hI h,
      HasDerivAt (fun t ↦ ψ t ^ 2) (4 * ∫ y in hI..x, H y) x := by
    intro x hx
    have hpow : HasDerivAt (fun t ↦ ψ t ^ 2) (2 * ψ x ^ (2 - 1) * dψ x) x :=
      (hd2 x hx).pow 2
    have heq : 2 * ψ x ^ (2 - 1) * dψ x = 4 * ∫ y in hI..x, H y := by
      calc
        2 * ψ x ^ (2 - 1) * dψ x = 2 * (ψ x * dψ x) := by ring
        _ = 2 * (2 * ∫ y in hI..x, H y) := by rw [hstep1 x hx]
        _ = 4 * ∫ y in hI..x, H y := by ring
    exact heq ▸ hpow
  have hint_prim : IntervalIntegrable (fun x ↦ 4 * ∫ y in hI..x, H y) volume hI h :=
    ((intervalIntegral.continuousOn_primitive_interval' hH Set.left_mem_uIcc).const_mul
      4).intervalIntegrable
  have hftc : ∫ x in hI..h, 4 * ∫ y in hI..x, H y = ψ h ^ 2 - ψ hI ^ 2 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hsq hint_prim
  rw [intervalIntegral.integral_const_mul, hbd2, zero_pow (by decide), sub_zero] at hftc
  exact hftc.symm

/-- Counterexample showing $\psi(h) = \sin h$ solves the Klein–Gordon–Fock equation with
constant nonzero Hamiltonian $H(h) = 1/2$, while $\psi''(h)\psi(h) = 2H(h) - (\psi'(h))^2$
holds at $h = 0$ and fails at $h = \pi/2$ (the true identity being
$\psi''(h)\psi(h) = (\psi'(h))^2 - 2H(h)$). -/
theorem kleinGordon_vs_modifiedODE_counterexample :
    let ψ : ℝ → ℝ := Real.sin
    let H : ℝ → ℝ := fun x ↦ bosonHamiltonian 1 (ψ x) (deriv ψ x)
    (∀ x : ℝ, deriv (deriv ψ) x + 1 ^ 2 * ψ x = 0) ∧
    (∀ x : ℝ, H x = 1 / 2) ∧
    (deriv (deriv ψ) 0 * ψ 0 = 2 * H 0 - (deriv ψ 0) ^ 2) ∧
    (deriv (deriv ψ) (Real.pi / 2) * ψ (Real.pi / 2) ≠
      2 * H (Real.pi / 2) - (deriv ψ (Real.pi / 2)) ^ 2) ∧
    (∀ x : ℝ, deriv (deriv ψ) x * ψ x = (deriv ψ x) ^ 2 - 2 * H x) := by
  intro ψ H
  have hd1 : ∀ x : ℝ, deriv ψ x = Real.cos x := fun x ↦ (Real.hasDerivAt_sin x).deriv
  have hd1_fn : deriv ψ = Real.cos := funext hd1
  have hd2 : ∀ x : ℝ, deriv (deriv ψ) x = -Real.sin x := fun x ↦ by
    rw [hd1_fn]
    exact (Real.hasDerivAt_cos x).deriv
  have hH : ∀ x : ℝ, H x = 1 / 2 := by
    intro x
    simp only [H, ψ, hd1, bosonHamiltonian_def, one_pow, one_mul]
    linarith [Real.sin_sq_add_cos_sq x]
  refine ⟨?_, hH, ?_, ?_, ?_⟩
  · intro x
    rw [hd2 x]
    simp only [ψ]
    ring
  · rw [hd2 0, hd1 0, hH 0]
    simp only [ψ, Real.sin_zero, Real.cos_zero]
    norm_num
  · rw [hd2 (Real.pi / 2), hd1 (Real.pi / 2), hH (Real.pi / 2)]
    simp only [ψ, Real.sin_pi_div_two, Real.cos_pi_div_two]
    norm_num
  · intro x
    rw [hd2 x, hd1 x, hH x]
    simp only [ψ]
    linarith [Real.sin_sq_add_cos_sq x]

/-- Under the double-integral mass relation, any nonzero constant Hamiltonian $H = H_0$ forces
$m^2 = 0$. -/
theorem constHamiltonian_massSq_eq_zero {hI h H0 : ℝ} (hh : h ≠ hI) (hH0 : H0 ≠ 0) :
    let I1 := ∫ x in hI..h, Function.const ℝ H0 x
    let I2 := ∫ x in hI..h, ∫ y in hI..x, Function.const ℝ H0 y
    I2 ≠ 0 ∧ (1 / 4) * (2 * H0 / I2 - (I1 / I2) ^ 2) = 0 := by
  intro I1 I2
  have hI1 : I1 = H0 * (h - hI) := by
    simp only [I1, Function.const_apply, intervalIntegral.integral_const, smul_eq_mul, mul_comm]
  have hI2 : I2 = (1 / 2) * H0 * (h - hI) ^ 2 := by
    have hinner : ∀ x : ℝ, (∫ y in hI..x, Function.const ℝ H0 y) = H0 * (x - hI) := fun x ↦ by
      simp only [Function.const_apply, intervalIntegral.integral_const, smul_eq_mul, mul_comm]
    simp only [I2, hinner, intervalIntegral.integral_const_mul]
    rw [intervalIntegral.integral_comp_sub_right (fun t : ℝ ↦ t) hI, integral_id]
    ring
  have hsub : h - hI ≠ 0 := sub_ne_zero.mpr hh
  have hI2_ne : I2 ≠ 0 := by
    rw [hI2]
    exact mul_ne_zero (mul_ne_zero (by norm_num) hH0) (pow_ne_zero 2 hsub)
  refine ⟨hI2_ne, ?_⟩
  rw [hI1, hI2]
  field_simp
  ring

/-! ### 2. Tachyon groundstate, perturbative mass formulas, and parameter surface -/

/-- Classical tachyon groundstate mass-squared $m_0^2(\Delta) = -\frac{1}{4\Delta^2}$. -/
@[expose] noncomputable def tachyonMassSq (Δ : ℝ) : ℝ :=
  -(1 / (4 * Δ ^ 2))

/-- Definitional unfolding of `tachyonMassSq`. -/
theorem tachyonMassSq_def (Δ : ℝ) :
    tachyonMassSq Δ = -(1 / (4 * Δ ^ 2)) := rfl

@[simp]
theorem tachyonMassSq_apply (Δ : ℝ) :
    tachyonMassSq Δ = -(4 * Δ ^ 2)⁻¹ := by
  rw [tachyonMassSq_def, one_div]

/-- Renormalized complex tachyon mass-squared
$m_0^2(\Delta, \eta) = -\frac{1}{(\Delta - i\eta)^2}$. -/
@[expose] noncomputable def renormTachyonMassSq (Δ η : ℝ) : ℂ :=
  -(1 / ((Δ : ℂ) - Complex.I * η) ^ 2)

/-- Definitional unfolding of `renormTachyonMassSq`. -/
theorem renormTachyonMassSq_def (Δ η : ℝ) :
    renormTachyonMassSq Δ η = -(1 / ((Δ : ℂ) - Complex.I * η) ^ 2) := rfl

@[simp]
theorem renormTachyonMassSq_apply (Δ η : ℝ) :
    renormTachyonMassSq Δ η = -(((Δ : ℂ) - Complex.I * η) ^ 2)⁻¹ := by
  rw [renormTachyonMassSq_def, one_div]

/-- At $\eta = 0$, the renormalized tachyon formula `renormTachyonMassSq Δ 0` reduces to
$-1/\Delta^2 = 4 \cdot \mathrm{tachyonMassSq}(\Delta)$, omitting the factor $1/4$ of
`tachyonMassSq Δ = -1/(4 Δ^2)`. -/
theorem renormTachyonMassSq_zero_eq (Δ : ℝ) :
    renormTachyonMassSq Δ 0 = 4 * (tachyonMassSq Δ : ℂ) := by
  rw [renormTachyonMassSq_def, tachyonMassSq_def]
  simp only [Complex.ofReal_zero, mul_zero, sub_zero, Complex.ofReal_neg, Complex.ofReal_div,
    Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_pow]
  by_cases hΔ : (Δ : ℂ) = 0
  · simp [hΔ]
  · field_simp

/-- For any $\Delta \neq 0$, `renormTachyonMassSq Δ 0` disagrees with `tachyonMassSq Δ` due to the
omitted denominator factor $4$. -/
theorem renormTachyonMassSq_zero_ne_tachyonMassSq {Δ : ℝ} (hΔ : Δ ≠ 0) :
    renormTachyonMassSq Δ 0 ≠ (tachyonMassSq Δ : ℂ) := by
  rw [renormTachyonMassSq_zero_eq, tachyonMassSq_def]
  have hΔc : (Δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΔ
  intro heq
  push_cast at heq
  have hzero : (3 : ℂ) * (-(1 / (4 * (Δ : ℂ) ^ 2))) = 0 := by
    linear_combination heq
  have hne : (-(1 / (4 * (Δ : ℂ) ^ 2))) ≠ 0 := by
    simp [hΔc]
  rcases mul_eq_zero.mp hzero with h3 | hneg
  · norm_num at h3
  · exact hne hneg

/-- Tachyon parameter surface $\alpha_2(\alpha_0, \alpha_1) =
\frac{(\alpha_0 + 2\alpha_1 + \alpha_1^2)^2}{\alpha_0^2 (2\alpha_1 + \alpha_1^2)}$. -/
@[expose] noncomputable def tachyonSurfaceMap (α0 α1 : ℝ) : ℝ :=
  (α0 + 2 * α1 + α1 ^ 2) ^ 2 / (α0 ^ 2 * (2 * α1 + α1 ^ 2))

/-- Definitional unfolding of `tachyonSurfaceMap`. -/
theorem tachyonSurfaceMap_def (α0 α1 : ℝ) :
    tachyonSurfaceMap α0 α1 =
      (α0 + 2 * α1 + α1 ^ 2) ^ 2 / (α0 ^ 2 * (2 * α1 + α1 ^ 2)) := rfl

@[simp]
theorem tachyonSurfaceMap_apply (α0 α1 : ℝ) :
    tachyonSurfaceMap α0 α1 =
      (α0 + 2 * α1 + α1 ^ 2) ^ 2 * (α0 ^ 2 * (2 * α1 + α1 ^ 2))⁻¹ := by
  rw [tachyonSurfaceMap_def, div_eq_mul_inv]

/-- Equivalence between the tachyon constraint system and its explicit square-root
parametrization in $(\alpha_0, \alpha_1, \alpha_2)$. -/
theorem tachyon_soe_iff_param {Δ α0 α1 α2 : ℝ}
    (hΔ : Δ ≠ 0) (hα2 : α2 ≠ 0) (h1 : 1 + α0 * Δ ≠ 0) :
    (1 / Δ ^ 2 - (α1 ^ 2 + 2 * α1) / α2 = 0 ∧
      1 / Δ ^ 2 + α0 / α2 + α0 / Δ = 0) ↔
    ((0 ≤ 1 - α0 / (1 + α0 * Δ) ∧
      (α1 = Real.sqrt (1 - α0 / (1 + α0 * Δ)) - 1 ∨
       α1 = -Real.sqrt (1 - α0 / (1 + α0 * Δ)) - 1)) ∧
      α2 = -(α0 * Δ ^ 2) / (1 + α0 * Δ)) := by
  set r : ℝ := 1 - α0 / (1 + α0 * Δ)
  have hsq_equiv : (α1 + 1) ^ 2 = r ↔
      0 ≤ r ∧ (α1 = Real.sqrt r - 1 ∨ α1 = -Real.sqrt r - 1) := by
    constructor
    · intro hsq
      have hr : 0 ≤ r := hsq ▸ sq_nonneg (α1 + 1)
      refine ⟨hr, ?_⟩
      have hdiff : (α1 + 1 - Real.sqrt r) * (α1 + 1 + Real.sqrt r) = 0 := by
        calc
          (α1 + 1 - Real.sqrt r) * (α1 + 1 + Real.sqrt r)
              = (α1 + 1) ^ 2 - (Real.sqrt r) ^ 2 := by ring
          _ = r - r := by rw [hsq, Real.sq_sqrt hr]
          _ = 0 := sub_self r
      rcases mul_eq_zero.mp hdiff with hm | hp
      · left; linarith
      · right; linarith
    · rintro ⟨hr, h | h⟩
      · have h1' : α1 + 1 = Real.sqrt r := by linarith
        rw [h1', Real.sq_sqrt hr]
      · have h1' : α1 + 1 = -Real.sqrt r := by linarith
        rw [h1', neg_sq, Real.sq_sqrt hr]
  rw [← hsq_equiv]
  constructor
  · rintro ⟨hsoe1, hsoe2⟩
    have hmul2 : α2 * (1 + α0 * Δ) = -(α0 * Δ ^ 2) := by
      field_simp at hsoe2
      linarith
    have hα2_eq : α2 = -(α0 * Δ ^ 2) / (1 + α0 * Δ) := eq_div_of_mul_eq h1 hmul2
    refine ⟨?_, hα2_eq⟩
    have hα0_ne : α0 ≠ 0 := by
      intro h0
      rw [h0, zero_mul, neg_zero, zero_div] at hα2_eq
      exact hα2 hα2_eq
    rw [hα2_eq] at hsoe1
    have hsub_eq : (α1 + 1) ^ 2 - r =
        (α0 + (α1 ^ 2 + 2 * α1) * (1 + α0 * Δ)) / (1 + α0 * Δ) := by
      simp only [r]
      field_simp
      ring
    rw [← sub_eq_zero, hsub_eq, div_eq_zero_iff]
    left
    field_simp at hsoe1
    linarith
  · rintro ⟨hsq, hα2_eq⟩
    have hα0_ne : α0 ≠ 0 := by
      intro h0
      rw [h0, zero_mul, neg_zero, zero_div] at hα2_eq
      exact hα2 hα2_eq
    refine ⟨?_, ?_⟩
    · rw [hα2_eq]
      have hsub_eq : (α1 + 1) ^ 2 - r =
          (α0 + (α1 ^ 2 + 2 * α1) * (1 + α0 * Δ)) / (1 + α0 * Δ) := by
        simp only [r]
        field_simp
        ring
      have hnum : α0 + (α1 ^ 2 + 2 * α1) * (1 + α0 * Δ) = 0 := by
        have hzero : (α1 + 1) ^ 2 - r = 0 := sub_eq_zero.mpr hsq
        rw [hsub_eq, div_eq_zero_iff] at hzero
        exact hzero.resolve_right h1
      field_simp
      linarith
    · rw [hα2_eq]
      field_simp
      ring

/-- Any solution of the tachyon constraint system with $\alpha_0 \neq 0$ and
$2\alpha_1 + \alpha_1^2 \neq 0$ lies on the tachyon parameter surface
$\alpha_2 = \mathrm{tachyonSurfaceMap}(\alpha_0, \alpha_1)$. -/
theorem tachyon_soe_imp_surface {Δ α0 α1 α2 : ℝ}
    (hΔ : Δ ≠ 0) (hα0 : α0 ≠ 0) (hα2 : α2 ≠ 0) (hα1 : 2 * α1 + α1 ^ 2 ≠ 0)
    (hsoe1 : 1 / Δ ^ 2 - (α1 ^ 2 + 2 * α1) / α2 = 0)
    (hsoe2 : 1 / Δ ^ 2 + α0 / α2 + α0 / Δ = 0) :
    α2 = tachyonSurfaceMap α0 α1 := by
  rw [tachyonSurfaceMap_def]
  have h1 : α2 = Δ ^ 2 * (2 * α1 + α1 ^ 2) := by
    field_simp [hΔ, hα2] at hsoe1
    linarith
  have h2 : α0 + 2 * α1 + α1 ^ 2 = -(α0 * Δ * (2 * α1 + α1 ^ 2)) := by
    field_simp [hΔ, hα2] at hsoe2
    rw [h1] at hsoe2
    have hΔ2 : Δ ^ 2 ≠ 0 := pow_ne_zero 2 hΔ
    have hmul : Δ ^ 2 * (α0 + 2 * α1 + α1 ^ 2 + α0 * Δ * (2 * α1 + α1 ^ 2)) = 0 := by
      linarith
    rcases mul_eq_zero.mp hmul with h0 | h0
    · exact False.elim (hΔ2 h0)
    · linarith
  have h3 : α2 * (α0 ^ 2 * (2 * α1 + α1 ^ 2)) = (α0 + 2 * α1 + α1 ^ 2) ^ 2 := by
    rw [h2, h1]
    ring
  exact eq_div_of_mul_eq (mul_ne_zero (pow_ne_zero 2 hα0) hα1) h3

/-- Sign characterization of the tachyon parameter surface: for $\alpha_0 \neq 0$ and
$\alpha_0 + 2\alpha_1 + \alpha_1^2 \neq 0$, $\mathrm{tachyonSurfaceMap}(\alpha_0, \alpha_1) > 0$
if and only if $2\alpha_1 + \alpha_1^2 > 0$. -/
theorem tachyonSurfaceMap_pos_iff {α0 α1 : ℝ}
    (hα0 : α0 ≠ 0) (hnum : α0 + 2 * α1 + α1 ^ 2 ≠ 0) :
    0 < tachyonSurfaceMap α0 α1 ↔ 0 < 2 * α1 + α1 ^ 2 := by
  rw [tachyonSurfaceMap_def]
  have hnum_pos : 0 < (α0 + 2 * α1 + α1 ^ 2) ^ 2 := sq_pos_of_ne_zero hnum
  have hα0_pos : 0 < α0 ^ 2 := sq_pos_of_ne_zero hα0
  rw [div_pos_iff_of_pos_left hnum_pos, mul_pos_iff_of_pos_left hα0_pos]

/-- Full perturbative mass-squared formula of Section 5.3. -/
@[expose] noncomputable def pertMassSqFull (Δ α0 α1 α2 : ℝ) : ℝ :=
  -(1 / (4 * Δ ^ 2)) +
    (((1 / 2) * (α2 / Δ)) / (1 + α2 / Δ)) ^ 2 *
      (1 / Δ ^ 2 - (α1 ^ 2 + 2 * α1) / α2) +
    (((1 / 2) * (α2 / Δ)) / (1 + α2 / Δ) ^ 2) *
      (1 / Δ ^ 2 + α0 / α2 + α0 / Δ)

/-- Definitional unfolding of `pertMassSqFull`. -/
theorem pertMassSqFull_def (Δ α0 α1 α2 : ℝ) :
    pertMassSqFull Δ α0 α1 α2 =
      -(1 / (4 * Δ ^ 2)) +
        (((1 / 2) * (α2 / Δ)) / (1 + α2 / Δ)) ^ 2 *
          (1 / Δ ^ 2 - (α1 ^ 2 + 2 * α1) / α2) +
        (((1 / 2) * (α2 / Δ)) / (1 + α2 / Δ) ^ 2) *
          (1 / Δ ^ 2 + α0 / α2 + α0 / Δ) := rfl

@[simp]
theorem pertMassSqFull_apply (Δ α0 α1 α2 : ℝ) :
    pertMassSqFull Δ α0 α1 α2 =
      -(4 * Δ ^ 2)⁻¹ +
        (2⁻¹ * (α2 * Δ⁻¹) * (1 + α2 * Δ⁻¹)⁻¹) ^ 2 *
          ((Δ ^ 2)⁻¹ - (α1 ^ 2 + 2 * α1) * α2⁻¹) +
        2⁻¹ * (α2 * Δ⁻¹) * ((1 + α2 * Δ⁻¹) ^ 2)⁻¹ *
          ((Δ ^ 2)⁻¹ + α0 * α2⁻¹ + α0 * Δ⁻¹) := by
  rw [pertMassSqFull_def]
  simp only [one_div]
  simp only [div_eq_mul_inv]

/-- Perturbative mass-squared formula written in Section 4.2 (without the $1/4$ factor). -/
@[expose] noncomputable def pertMassSqCorr (Δ α0 α1 α2 : ℝ) : ℝ :=
  -(1 / Δ ^ 2) +
    ((α2 / Δ) / (1 + α2 / Δ)) ^ 2 *
      (1 / Δ ^ 2 - (α1 ^ 2 + 2 * α1) / α2) +
    (2 * (α2 / Δ) / (1 + α2 / Δ) ^ 2) *
      (1 / Δ ^ 2 + α0 / α2 + α0 / Δ)

/-- Definitional unfolding of `pertMassSqCorr`. -/
theorem pertMassSqCorr_def (Δ α0 α1 α2 : ℝ) :
    pertMassSqCorr Δ α0 α1 α2 =
      -(1 / Δ ^ 2) +
        ((α2 / Δ) / (1 + α2 / Δ)) ^ 2 *
          (1 / Δ ^ 2 - (α1 ^ 2 + 2 * α1) / α2) +
        (2 * (α2 / Δ) / (1 + α2 / Δ) ^ 2) *
          (1 / Δ ^ 2 + α0 / α2 + α0 / Δ) := rfl

@[simp]
theorem pertMassSqCorr_apply (Δ α0 α1 α2 : ℝ) :
    pertMassSqCorr Δ α0 α1 α2 =
      -(Δ ^ 2)⁻¹ +
        (α2 * Δ⁻¹ * (1 + α2 * Δ⁻¹)⁻¹) ^ 2 *
          ((Δ ^ 2)⁻¹ - (α1 ^ 2 + 2 * α1) * α2⁻¹) +
        2 * (α2 * Δ⁻¹) * ((1 + α2 * Δ⁻¹) ^ 2)⁻¹ *
          ((Δ ^ 2)⁻¹ + α0 * α2⁻¹ + α0 * Δ⁻¹) := by
  rw [pertMassSqCorr_def]
  simp only [one_div]
  simp only [div_eq_mul_inv]

/-- Exact closed form obtained by summing the perturbative mass series. -/
@[expose] noncomputable def pertMassSqExact (Δ α0 α1 α2 : ℝ) : ℝ :=
  (2 * α0 * (Δ + α2) - (1 + α1) ^ 2) / (4 * (Δ + α2) ^ 2)

/-- Definitional unfolding of `pertMassSqExact`. -/
theorem pertMassSqExact_def (Δ α0 α1 α2 : ℝ) :
    pertMassSqExact Δ α0 α1 α2 =
      (2 * α0 * (Δ + α2) - (1 + α1) ^ 2) / (4 * (Δ + α2) ^ 2) := rfl

@[simp]
theorem pertMassSqExact_apply (Δ α0 α1 α2 : ℝ) :
    pertMassSqExact Δ α0 α1 α2 =
      (2 * α0 * (Δ + α2) - (1 + α1) ^ 2) * (4 * (Δ + α2) ^ 2)⁻¹ := by
  rw [pertMassSqExact_def, div_eq_mul_inv]

/-- Exact rational simplification of `pertMassSqFull`. -/
theorem pertMassSqFull_eq_simplified {Δ α0 α1 α2 : ℝ}
    (hΔ : Δ ≠ 0) (hα2 : α2 ≠ 0) (hsum : Δ + α2 ≠ 0) :
    pertMassSqFull Δ α0 α1 α2 =
      (2 * α0 * (Δ + α2) - 1 - α2 * (α1 ^ 2 + 2 * α1)) / (4 * (Δ + α2) ^ 2) := by
  rw [pertMassSqFull_def]
  have h1 : 1 + α2 / Δ ≠ 0 := by
    rw [one_add_div hΔ]
    exact div_ne_zero hsum hΔ
  field_simp [hΔ, hα2, hsum, h1]
  ring

/-- The Section 4.2 mass-squared expression is identically four times `pertMassSqFull`. -/
theorem pertMassSqCorr_eq_four_mul_pertMassSqFull (Δ α0 α1 α2 : ℝ) :
    pertMassSqCorr Δ α0 α1 α2 = 4 * pertMassSqFull Δ α0 α1 α2 := by
  rw [pertMassSqCorr_def, pertMassSqFull_def]
  ring

/-- Along the tachyon constraint system, `pertMassSqFull` reduces to `tachyonMassSq Δ`. -/
theorem pertMassSqFull_eq_tachyonMassSq_of_soe {Δ α0 α1 α2 : ℝ}
    (hsoe1 : 1 / Δ ^ 2 - (α1 ^ 2 + 2 * α1) / α2 = 0)
    (hsoe2 : 1 / Δ ^ 2 + α0 / α2 + α0 / Δ = 0) :
    pertMassSqFull Δ α0 α1 α2 = tachyonMassSq Δ := by
  rw [pertMassSqFull_def, tachyonMassSq_def, hsoe1, hsoe2]
  ring

/-- Concrete witness separating `pertMassSqFull` from the true series sum `pertMassSqExact`. -/
theorem pertMassSqFull_ne_exact_witness :
    pertMassSqFull 1 0 1 2 ≠ pertMassSqExact 1 0 1 2 := by
  rw [pertMassSqFull_def, pertMassSqExact_def]
  norm_num

/-- $k$-th order perturbative mass-squared correction $\delta^{(k)} m^2[h]$ from eq. (181)
(`ed.tex:802-803`), set to `0` at `k = 0`. -/
@[expose] noncomputable def pertOrderTerm (Δ α0 α1 α2 : ℝ) (k : ℕ) : ℝ :=
  if k = 0 then 0
  else (-1 : ℝ) ^ (k + 1) * ((k : ℝ) + 1) / (4 * Δ ^ (k + 2)) * α2 ^ k +
    (-1 : ℝ) ^ k * (2 * (k : ℝ)) / (4 * Δ ^ (k + 1)) * α1 * α2 ^ (k - 1) +
    (-1 : ℝ) ^ (k - 1) *
      (2 * α0 * α2 ^ (k - 1) + ((k : ℝ) - 1) * α1 ^ 2 * α2 ^ ((k : ℤ) - 2)) / (4 * Δ ^ k)

/-- Definitional unfolding of `pertOrderTerm`. -/
theorem pertOrderTerm_def (Δ α0 α1 α2 : ℝ) (k : ℕ) :
    pertOrderTerm Δ α0 α1 α2 k =
      if k = 0 then 0
      else (-1 : ℝ) ^ (k + 1) * ((k : ℝ) + 1) / (4 * Δ ^ (k + 2)) * α2 ^ k +
        (-1 : ℝ) ^ k * (2 * (k : ℝ)) / (4 * Δ ^ (k + 1)) * α1 * α2 ^ (k - 1) +
        (-1 : ℝ) ^ (k - 1) *
          (2 * α0 * α2 ^ (k - 1) + ((k : ℝ) - 1) * α1 ^ 2 * α2 ^ ((k : ℤ) - 2)) /
          (4 * Δ ^ k) := rfl

@[simp]
theorem pertOrderTerm_zero (Δ α0 α1 α2 : ℝ) : pertOrderTerm Δ α0 α1 α2 0 = 0 := by
  rw [pertOrderTerm_def, ite_eq_left]
  rfl

private lemma pertOrderTerm_of_ne_zero {Δ α0 α1 α2 : ℝ} {k : ℕ} (hk : k ≠ 0) :
    pertOrderTerm Δ α0 α1 α2 k =
      (-1 : ℝ) ^ (k + 1) * ((k : ℝ) + 1) / (4 * Δ ^ (k + 2)) * α2 ^ k +
        (-1 : ℝ) ^ k * (2 * (k : ℝ)) / (4 * Δ ^ (k + 1)) * α1 * α2 ^ (k - 1) +
        (-1 : ℝ) ^ (k - 1) *
          (2 * α0 * α2 ^ (k - 1) + ((k : ℝ) - 1) * α1 ^ 2 * α2 ^ ((k : ℤ) - 2)) /
          (4 * Δ ^ k) := by
  rw [pertOrderTerm_def, ite_eq_right]
  intro h
  exact absurd h hk

private lemma hasSum_geom_arith {r : ℝ} (hr_abs : |r| < 1) :
    1 - r ≠ 0 ∧ HasSum (fun k : ℕ ↦ r ^ k) (1 - r)⁻¹ ∧
      HasSum (fun k : ℕ ↦ ((k : ℝ) + 1) * r ^ k) (1 / (1 - r) ^ 2) := by
  have hr_norm : ‖r‖ < 1 := Real.norm_eq_abs r ▸ hr_abs
  have h1r : 1 - r ≠ 0 := by
    intro h0
    have hr1 : r = 1 := (sub_eq_zero.mp h0).symm
    rw [hr1, abs_one] at hr_abs
    exact lt_irrefl 1 hr_abs
  have hgeom : HasSum (fun k : ℕ ↦ r ^ k) (1 - r)⁻¹ :=
    hasSum_geometric_of_abs_lt_one hr_abs
  have harith : HasSum (fun k : ℕ ↦ ((k : ℝ) + 1) * r ^ k) (1 / (1 - r) ^ 2) := by
    have hsum := (hasSum_coe_mul_geometric_of_norm_lt_one hr_norm).add hgeom
    have hlim : r / (1 - r) ^ 2 + (1 - r)⁻¹ = 1 / (1 - r) ^ 2 := by
      field_simp [h1r]
      ring
    rw [hlim] at hsum
    refine hsum.congr_fun fun k ↦ ?_
    ring
  exact ⟨h1r, hgeom, harith⟩

/-- Summation of the perturbative series $\sum_{k=1}^\infty \delta^{(k)} m^2$ (eq. (181)) to
`pertMassSqExact - tachyonMassSq` for $|\alpha_2| < |\Delta|$. -/
theorem hasSum_pertOrderTerm {Δ α0 α1 α2 : ℝ} (hΔ : Δ ≠ 0) (hlt : |α2| < |Δ|) :
    HasSum (fun k : ℕ ↦ pertOrderTerm Δ α0 α1 α2 (k + 1))
      (pertMassSqExact Δ α0 α1 α2 - tachyonMassSq Δ) := by
  set r : ℝ := -(α2 / Δ)
  have hΔ_pos : 0 < |Δ| := abs_pos.mpr hΔ
  have hr_abs : |r| < 1 := by
    rw [abs_neg, abs_div, div_lt_one hΔ_pos]
    exact hlt
  obtain ⟨h1r, hgeom, harith⟩ := hasSum_geom_arith hr_abs
  have harith_tail : HasSum (fun k : ℕ ↦ ((k : ℝ) + 2) * r ^ (k + 1)) (1 / (1 - r) ^ 2 - 1) := by
    have h := (hasSum_nat_add_iff' 1).mpr harith
    simp only [Finset.sum_range_one, Nat.cast_zero, zero_add, pow_zero, mul_one] at h
    refine h.congr_fun fun k ↦ ?_
    push_cast
    ring
  have harith_shift :
      HasSum (fun k : ℕ ↦ if k = 0 then (0 : ℝ) else (k : ℝ) * r ^ (k - 1))
        (1 / (1 - r) ^ 2) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one, ↓reduceIte, sub_zero]
    refine harith.congr_fun fun k ↦ ?_
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  set c1 : ℝ := -(1 / (4 * Δ ^ 2))
  set c2 : ℝ := -(α1 / (2 * Δ ^ 2))
  set c3 : ℝ := α0 / (2 * Δ)
  set c4 : ℝ := -(α1 ^ 2 / (4 * Δ ^ 2))
  have hcomb := (((harith_tail.mul_left c1).add (harith.mul_left c2)).add
    (hgeom.mul_left c3)).add (harith_shift.mul_left c4)
  have hfun : (fun k : ℕ ↦
      (c1 * (((k : ℝ) + 2) * r ^ (k + 1)) + c2 * (((k : ℝ) + 1) * r ^ k) + c3 * r ^ k) +
        c4 * (if k = 0 then (0 : ℝ) else (k : ℝ) * r ^ (k - 1))) =
      (fun k : ℕ ↦ pertOrderTerm Δ α0 α1 α2 (k + 1)) := by
    ext k
    have hrpow : ∀ m : ℕ, r ^ m = (-1 : ℝ) ^ m * α2 ^ m / Δ ^ m := fun m ↦ by
      simp only [r]
      rw [neg_pow, div_pow, mul_div_assoc]
    rcases k with _ | m
    · rw [pertOrderTerm_of_ne_zero (by omega)]
      simp only [c1, c2, c3, r]
      norm_num
      field_simp
      ring
    · rw [pertOrderTerm_of_ne_zero (by omega)]
      have hpow2 : (-1 : ℝ) ^ (m + 1 + 1 + 1) = -((-1 : ℝ) ^ m) := by
        rw [show m + 1 + 1 + 1 = m + 3 by omega, pow_add]
        norm_num
      have hpow1 : (-1 : ℝ) ^ (m + 1 + 1) = (-1 : ℝ) ^ m := by
        rw [show m + 1 + 1 = m + 2 by omega, pow_add]
        norm_num
      have hpow0 : (-1 : ℝ) ^ (m + 1 + 1 - 1) = -((-1 : ℝ) ^ m) := by
        rw [show m + 1 + 1 - 1 = m + 1 by omega, pow_add]
        ring
      have hzpow : α2 ^ (((m + 1 + 1 : ℕ) : ℤ) - 2) = α2 ^ m := by
        rw [show ((m + 1 + 1 : ℕ) : ℤ) - 2 = (m : ℤ) by omega, zpow_natCast]
      have hsub1 : m + 1 + 1 - 1 = m + 1 := by omega
      have hm0 : m + 1 ≠ 0 := Nat.succ_ne_zero m
      rw [ite_eq_right (fun h ↦ absurd h hm0), hpow2, hpow1, hpow0, hzpow, hsub1]
      simp only [Nat.add_sub_cancel]
      rw [hrpow (m + 2), hrpow (m + 1), hrpow m]
      simp only [c1, c2, c3, c4, Nat.cast_add, Nat.cast_one, pow_add, pow_one, pow_two]
      field_simp
      ring
  have hval : c1 * (1 / (1 - r) ^ 2 - 1) + c2 * (1 / (1 - r) ^ 2) + c3 * (1 - r)⁻¹ +
      c4 * (1 / (1 - r) ^ 2) = pertMassSqExact Δ α0 α1 α2 - tachyonMassSq Δ := by
    rw [pertMassSqExact_def, tachyonMassSq_def]
    have h1r_eq : 1 - r = (Δ + α2) / Δ := by
      simp only [r]
      rw [sub_neg_eq_add, one_add_div hΔ]
    have hsum : Δ + α2 ≠ 0 := by
      intro h0
      apply h1r
      rw [h1r_eq, h0, zero_div]
    rw [h1r_eq]
    simp only [c1, c2, c3, c4]
    field_simp
    ring
  rwa [hfun, hval] at hcomb

/-- Adding the tachyon groundstate mass-squared to the summed eq. (181) perturbation series
recovers `pertMassSqExact` for $|\alpha_2| < |\Delta|$. -/
theorem tachyonMassSq_add_tsum_pertOrderTerm {Δ α0 α1 α2 : ℝ} (hΔ : Δ ≠ 0) (hlt : |α2| < |Δ|) :
    tachyonMassSq Δ + (∑' k : ℕ, pertOrderTerm Δ α0 α1 α2 (k + 1)) =
      pertMassSqExact Δ α0 α1 α2 := by
  rw [(hasSum_pertOrderTerm hΔ hlt).tsum_eq]
  ring

/-- Substituting the constant-perturbation parameters
$(\alpha_0, \alpha_1, \alpha_2) = (\varepsilon, \Delta \varepsilon, \Delta^2 \varepsilon / 2)$
into eq. (181) yields $(-1)^{k-1}\frac{k+1}{4 \cdot 2^k}\Delta^{k-2}\varepsilon^k$ for $k \ge 1$. -/
theorem pertOrderTerm_constPert {Δ ε : ℝ} (hΔ : Δ ≠ 0) {k : ℕ} (hk : 1 ≤ k) :
    pertOrderTerm Δ ε (Δ * ε) (Δ ^ 2 * ε / 2) k =
      (-1 : ℝ) ^ (k - 1) * ((k : ℝ) + 1) / (4 * (2 : ℝ) ^ k) * Δ ^ ((k : ℤ) - 2) * ε ^ k := by
  rw [pertOrderTerm_of_ne_zero (by omega)]
  rcases k with _ | _ | m
  · omega
  · norm_num
    field_simp
    ring
  · have hpow1 : (-1 : ℝ) ^ (m + 2 + 1) = (-1 : ℝ) ^ (m + 1) := by
      rw [show m + 2 + 1 = (m + 1) + 2 by omega, pow_add]
      norm_num
    have hpow0 : (-1 : ℝ) ^ (m + 2) = -((-1 : ℝ) ^ (m + 1)) := by
      rw [show m + 2 = (m + 1) + 1 by omega, pow_add]
      ring
    have hzpowΔ : Δ ^ (((m + 2 : ℕ) : ℤ) - 2) = Δ ^ m := by
      rw [show ((m + 2 : ℕ) : ℤ) - 2 = (m : ℤ) by omega, zpow_natCast]
    have hzpowα2 : (Δ ^ 2 * ε / 2) ^ (((m + 2 : ℕ) : ℤ) - 2) = (Δ ^ 2 * ε / 2) ^ m := by
      rw [show ((m + 2 : ℕ) : ℤ) - 2 = (m : ℤ) by omega, zpow_natCast]
    have hsub1 : m + 2 - 1 = m + 1 := by omega
    have hdiv : (Δ ^ 2 * ε / 2) ^ m = (Δ ^ 2) ^ m * ε ^ m / (2 : ℝ) ^ m := by
      rw [div_pow, mul_pow]
    rw [hpow1, hpow0, hzpowΔ, hzpowα2, hsub1]
    simp only [Nat.cast_add, pow_add, pow_one]
    rw [hdiv]
    have h2 : (2 : ℝ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
    field_simp
    ring

/-! ### 3. Constant-perturbation series, power series, and cosmological constant -/

/-- $k$-th order constant-perturbation correction term $\delta^{(k)} m^2$. -/
@[expose] noncomputable def constPertTerm (Δ ε : ℝ) (k : ℕ) : ℝ :=
  if k = 0 then 0
  else (-1 : ℝ) ^ (k - 1) * (Δ ^ ((k : ℤ) - 2) / (2 : ℝ) ^ k) *
    (2 * (k : ℝ) + 4 - 2 * (k : ℝ) / Δ ^ 2) * ε ^ k

/-- Definitional unfolding of `constPertTerm`. -/
theorem constPertTerm_def (Δ ε : ℝ) (k : ℕ) :
    constPertTerm Δ ε k =
      if k = 0 then 0
      else (-1 : ℝ) ^ (k - 1) * (Δ ^ ((k : ℤ) - 2) / (2 : ℝ) ^ k) *
        (2 * (k : ℝ) + 4 - 2 * (k : ℝ) / Δ ^ 2) * ε ^ k := rfl

@[simp]
theorem constPertTerm_zero (Δ ε : ℝ) : constPertTerm Δ ε 0 = 0 := by
  rw [constPertTerm_def, ite_eq_left]
  rfl

/-- Witness showing that eq. (181) specialized to the constant-perturbation parameters disagrees
with eq. (192) (`constPertTerm`) at $(\Delta, \varepsilon, k) = (1, 1, 1)$. -/
theorem pertOrderTerm_constPert_ne_constPertTerm :
    pertOrderTerm 1 1 1 (1 / 2) 1 ≠ constPertTerm 1 1 1 := by
  rw [pertOrderTerm_def, constPertTerm_def]
  norm_num

/-- Closed-form mass-squared under constant energy perturbation $\varepsilon$. -/
@[expose] noncomputable def constPertMassSq (Δ ε : ℝ) : ℝ :=
  -(1 / Δ ^ 2) +
    4 * ε / Δ ^ 3 * ((ε * Δ ^ 3 + 3 * Δ ^ 2 - 1) / (ε ^ 2 * Δ ^ 2 + 4 * ε * Δ + 4))

/-- Definitional unfolding of `constPertMassSq`. -/
theorem constPertMassSq_def (Δ ε : ℝ) :
    constPertMassSq Δ ε =
      -(1 / Δ ^ 2) +
        4 * ε / Δ ^ 3 * ((ε * Δ ^ 3 + 3 * Δ ^ 2 - 1) / (ε ^ 2 * Δ ^ 2 + 4 * ε * Δ + 4)) := rfl

@[simp]
theorem constPertMassSq_apply (Δ ε : ℝ) :
    constPertMassSq Δ ε =
      -(Δ ^ 2)⁻¹ +
        4 * ε * (Δ ^ 3)⁻¹ *
          ((ε * Δ ^ 3 + 3 * Δ ^ 2 - 1) * (ε ^ 2 * Δ ^ 2 + 4 * ε * Δ + 4)⁻¹) := by
  rw [constPertMassSq_def]
  simp only [one_div]
  simp only [div_eq_mul_inv]

/-- Summation of the constant-perturbation series for $|\varepsilon| < 2 / |\Delta|$. -/
theorem hasSum_constPertTerm {Δ ε : ℝ} (hΔ : Δ ≠ 0) (hε : |ε| < 2 / |Δ|) :
    HasSum (fun k : ℕ ↦ constPertTerm Δ ε (k + 1)) (constPertMassSq Δ ε + 1 / Δ ^ 2) := by
  set r : ℝ := -(Δ * ε / 2)
  have hΔ_pos : 0 < |Δ| := abs_pos.mpr hΔ
  have hr_abs : |r| < 1 := by
    rw [abs_neg, abs_div, abs_mul, abs_two, div_lt_one (by norm_num)]
    calc
      |Δ| * |ε| < |Δ| * (2 / |Δ|) := mul_lt_mul_of_pos_left hε hΔ_pos
      _ = 2 := mul_div_cancel₀ 2 (ne_of_gt hΔ_pos)
  obtain ⟨h1r, hgeom, harith⟩ := hasSum_geom_arith hr_abs
  set c1 : ℝ := 2 * ε / Δ
  set c2 : ℝ := (ε / Δ) * (1 - 1 / Δ ^ 2)
  have hcomb : HasSum (fun k : ℕ ↦ c1 * r ^ k + c2 * (((k : ℝ) + 1) * r ^ k))
      (c1 * (1 - r)⁻¹ + c2 * (1 / (1 - r) ^ 2)) :=
    (hgeom.mul_left c1).add (harith.mul_left c2)
  have hfun : (fun k : ℕ ↦ c1 * r ^ k + c2 * (((k : ℝ) + 1) * r ^ k)) =
      (fun k : ℕ ↦ constPertTerm Δ ε (k + 1)) := by
    ext k
    rw [constPertTerm_def]
    have hite : (if k + 1 = 0 then (0 : ℝ) else
        (-1 : ℝ) ^ (k + 1 - 1) * (Δ ^ (((k + 1 : ℕ) : ℤ) - 2) / (2 : ℝ) ^ (k + 1)) *
          (2 * ((k + 1 : ℕ) : ℝ) + 4 - 2 * ((k + 1 : ℕ) : ℝ) / Δ ^ 2) * ε ^ (k + 1)) =
        (-1 : ℝ) ^ (k + 1 - 1) * (Δ ^ (((k + 1 : ℕ) : ℤ) - 2) / (2 : ℝ) ^ (k + 1)) *
          (2 * ((k + 1 : ℕ) : ℝ) + 4 - 2 * ((k + 1 : ℕ) : ℝ) / Δ ^ 2) * ε ^ (k + 1) := by
      rw [ite_eq_right]
      exact Nat.succ_ne_zero k
    have hzpow : Δ ^ (((k + 1 : ℕ) : ℤ) - 2) = Δ ^ k / Δ := by
      have hexp : (((k + 1 : ℕ) : ℤ) - 2) = (k : ℤ) - (1 : ℤ) := by omega
      rw [hexp, zpow_sub₀ hΔ, zpow_natCast, zpow_one]
    have hrpow : r ^ k = (-1 : ℝ) ^ k * Δ ^ k * ε ^ k / (2 : ℝ) ^ k := by
      simp only [r]
      rw [neg_pow, div_pow, mul_pow, mul_div_assoc]
      ring
    rw [hite, hzpow, hrpow]
    simp only [c1, c2, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    field_simp
    ring
  have hval : c1 * (1 - r)⁻¹ + c2 * (1 / (1 - r) ^ 2) = constPertMassSq Δ ε + 1 / Δ ^ 2 := by
    rw [constPertMassSq_def]
    have h1r_eq : 1 - r = (ε * Δ + 2) / 2 := by
      simp only [r]
      ring
    have hquad : ε ^ 2 * Δ ^ 2 + 4 * ε * Δ + 4 = (ε * Δ + 2) ^ 2 := by ring
    have h2 : ε * Δ + 2 ≠ 0 := by
      intro h0
      apply h1r
      rw [h1r_eq, h0, zero_div]
    rw [h1r_eq, hquad]
    simp only [c1, c2]
    field_simp
    ring
  rwa [hfun, hval] at hcomb

/-- Power-series coefficient $a_n$ in powers of $(h - h_I)^{-1}$ (eqs. (194)–(195)), with
$G[n] = 0$ for $n < 1$ and $G[n] = n - 1$ for $n \ge 1$ as written in `ed.tex:866` (`\\n-1`). -/
@[expose] noncomputable def massSeriesCoeff (α0 α1 α2 : ℝ) (n : ℕ) : ℝ :=
  (-1 : ℝ) ^ n *
    ((2 * α0 * α2 - (1 + α1) ^ 2) * (if n < 1 then (0 : ℝ) else (n : ℝ) - 1) -
      2 * (n : ℝ) * α0 * α2) *
    α2 ^ ((n : ℤ) - 2)

/-- Definitional unfolding of `massSeriesCoeff`. -/
theorem massSeriesCoeff_def (α0 α1 α2 : ℝ) (n : ℕ) :
    massSeriesCoeff α0 α1 α2 n =
      (-1 : ℝ) ^ n *
        ((2 * α0 * α2 - (1 + α1) ^ 2) * (if n < 1 then (0 : ℝ) else (n : ℝ) - 1) -
          2 * (n : ℝ) * α0 * α2) *
        α2 ^ ((n : ℤ) - 2) := rfl

@[simp]
theorem massSeriesCoeff_zero (α0 α1 α2 : ℝ) :
    massSeriesCoeff α0 α1 α2 0 = 0 := by
  rw [massSeriesCoeff_def]
  simp

/-- Summation of the power series $\sum_{n=0}^\infty a_n / \Delta^n$ for $|\alpha_2| < |\Delta|$. -/
theorem hasSum_massSeriesCoeff {Δ α0 α1 α2 : ℝ}
    (hΔ : Δ ≠ 0) (hα2 : α2 ≠ 0) (hlt : |α2| < |Δ|) :
    HasSum (fun n : ℕ ↦ massSeriesCoeff α0 α1 α2 n / Δ ^ n)
      ((2 * α0 * α2 - (1 + α1) ^ 2 + 2 * α0 * Δ) / (Δ ^ 2 * (1 + α2 / Δ) ^ 2)) := by
  set r : ℝ := -(α2 / Δ)
  have hΔ_pos : 0 < |Δ| := abs_pos.mpr hΔ
  have hr_abs : |r| < 1 := by
    rw [abs_neg, abs_div, div_lt_one hΔ_pos]
    exact hlt
  obtain ⟨h1r, hgeom, harith⟩ := hasSum_geom_arith hr_abs
  set d1 : ℝ := -(2 * α0 * α2 / Δ ^ 2)
  set d2 : ℝ := -((1 + α1) ^ 2 / Δ ^ 2)
  have htail : HasSum (fun k : ℕ ↦ massSeriesCoeff α0 α1 α2 (k + 2) / Δ ^ (k + 2))
      (d1 * (1 - r)⁻¹ + d2 * (1 / (1 - r) ^ 2)) := by
    have hcomb := (hgeom.mul_left d1).add (harith.mul_left d2)
    refine hcomb.congr_fun fun k ↦ ?_
    rw [massSeriesCoeff_def]
    have hite : (if k + 2 < 1 then (0 : ℝ) else ((k + 2 : ℕ) : ℝ) - 1) =
        ((k + 2 : ℕ) : ℝ) - 1 := by
      rw [ite_eq_right]
      omega
    have hzpow : α2 ^ (((k + 2 : ℕ) : ℤ) - 2) = α2 ^ k := by
      have hexp : (((k + 2 : ℕ) : ℤ) - 2) = (k : ℤ) := by omega
      rw [hexp, zpow_natCast]
    have hrpow : r ^ k = (-1 : ℝ) ^ k * α2 ^ k / Δ ^ k := by
      simp only [r]
      rw [neg_pow, div_pow, mul_div_assoc]
    rw [hite, hzpow, hrpow]
    simp only [d1, d2, Nat.cast_add, Nat.cast_ofNat]
    field_simp
    ring
  rw [← hasSum_nat_add_iff' 2]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  have hterm0 : massSeriesCoeff α0 α1 α2 0 / Δ ^ 0 = 0 := by
    rw [massSeriesCoeff_zero, zero_div]
  have hterm1 : massSeriesCoeff α0 α1 α2 1 / Δ ^ 1 = 2 * α0 / Δ := by
    rw [massSeriesCoeff_def]
    have hite1 : (if (1 : ℕ) < 1 then (0 : ℝ) else ((1 : ℕ) : ℝ) - 1) =
        ((1 : ℕ) : ℝ) - 1 := by
      rw [ite_eq_right]
      omega
    have hzpow1 : α2 ^ (((1 : ℕ) : ℤ) - 2) = α2⁻¹ := by
      have hexp : (((1 : ℕ) : ℤ) - 2) = (-1 : ℤ) := by omega
      rw [hexp, zpow_neg_one]
    rw [hite1, hzpow1]
    simp only [pow_one, Nat.cast_one]
    field_simp
    ring
  have hsum_target :
      (2 * α0 * α2 - (1 + α1) ^ 2 + 2 * α0 * Δ) / (Δ ^ 2 * (1 + α2 / Δ) ^ 2) -
        (massSeriesCoeff α0 α1 α2 0 / Δ ^ 0 + massSeriesCoeff α0 α1 α2 1 / Δ ^ 1) =
      d1 * (1 - r)⁻¹ + d2 * (1 / (1 - r) ^ 2) := by
    rw [hterm0, hterm1, zero_add]
    have h1r_eq : 1 - r = (Δ + α2) / Δ := by
      simp only [r]
      rw [sub_neg_eq_add, one_add_div hΔ]
    have h1add_eq : 1 + α2 / Δ = (Δ + α2) / Δ := one_add_div hΔ
    have hsum : Δ + α2 ≠ 0 := by
      intro h0
      apply h1r
      rw [h1r_eq, h0, zero_div]
    rw [h1r_eq, h1add_eq]
    simp only [d1, d2]
    field_simp
    ring
  rw [hsum_target]
  exact htail

/-- The `tsum` of the power series equals four times `pertMassSqExact`. -/
theorem tsum_massSeriesCoeff_eq_four_mul_pertMassSqExact {Δ α0 α1 α2 : ℝ}
    (hΔ : Δ ≠ 0) (hα2 : α2 ≠ 0) (hlt : |α2| < |Δ|) :
    (∑' n : ℕ, massSeriesCoeff α0 α1 α2 n / Δ ^ n) =
      4 * pertMassSqExact Δ α0 α1 α2 := by
  rw [(hasSum_massSeriesCoeff hΔ hα2 hlt).tsum_eq, pertMassSqExact_def]
  have hsum : Δ + α2 ≠ 0 := by
    intro h0
    have heq : α2 = -Δ := eq_neg_of_add_eq_zero_right h0
    rw [heq, abs_neg] at hlt
    exact lt_irrefl |Δ| hlt
  have h1add : 1 + α2 / Δ ≠ 0 := by
    rw [one_add_div hΔ]
    exact div_ne_zero hsum hΔ
  field_simp
  ring

/-- Stress–energy tensor normal component
$\varrho = \frac{R}{6} - \frac{\Lambda}{3} - \frac{h}{4}m^2$. -/
@[expose] noncomputable def normalStressEnergy (R Λ h mSq : ℝ) : ℝ :=
  R / 6 - Λ / 3 - (h / 4) * mSq

/-- Definitional unfolding of `normalStressEnergy`. -/
theorem normalStressEnergy_def (R Λ h mSq : ℝ) :
    normalStressEnergy R Λ h mSq = R / 6 - Λ / 3 - (h / 4) * mSq := rfl

@[simp]
theorem normalStressEnergy_apply (R Λ h mSq : ℝ) :
    normalStressEnergy R Λ h mSq = R * 6⁻¹ - Λ * 3⁻¹ - h * 4⁻¹ * mSq := by
  rw [normalStressEnergy_def]
  simp only [div_eq_mul_inv]

/-- Effective Dark Matter energy density $\rho_{\mathrm{DM}} = \frac{h}{4}m^2$. -/
@[expose] noncomputable def darkMatterEnergyDensity (h mSq : ℝ) : ℝ :=
  (h / 4) * mSq

/-- Definitional unfolding of `darkMatterEnergyDensity`. -/
theorem darkMatterEnergyDensity_def (h mSq : ℝ) :
    darkMatterEnergyDensity h mSq = (h / 4) * mSq := rfl

@[simp]
theorem darkMatterEnergyDensity_apply (h mSq : ℝ) :
    darkMatterEnergyDensity h mSq = h * 4⁻¹ * mSq := by
  rw [darkMatterEnergyDensity_def, div_eq_mul_inv]

/-- Positivity of the normal stress–energy density is equivalent to the upper bound
$\Lambda \le \frac{R}{2} - \frac{3h}{4} m^2$ on the cosmological constant. -/
theorem cosmologicalLambda_upper_bound_iff (R Λ h mSq : ℝ) :
    0 ≤ R / 6 - Λ / 3 - (h / 4) * mSq ↔ Λ ≤ R / 2 - (3 * h / 4) * mSq := by
  constructor <;> intro hle <;> linarith

/-- Cosmological constant determined by spatial scalar curvature and total Matter + Dark Matter
energy density $\varrho + \rho_{\mathrm{DM}}$ when $h \neq 0$. -/
theorem cosmologicalLambda_eq_of_darkMatter {R Λ h ϱ ρDM mSq : ℝ} (hh : h ≠ 0)
    (hm1 : mSq = (4 / h) * ρDM)
    (hm2 : (2 / (3 * h)) * (R - 2 * Λ - 6 * ϱ) = mSq) :
    Λ = (R - 6 * (ϱ + ρDM)) / 2 := by
  rw [hm1] at hm2
  have hm2' : R - 2 * Λ - 6 * ϱ = 6 * ρDM := by
    field_simp at hm2
    linarith
  refine eq_div_of_mul_eq (by norm_num) ?_
  linarith

/-- Counterexample showing that at $(R, \Lambda, h, \varrho, \rho_{\mathrm{DM}}, m^2) =
(6, 0, 1, 1, 0, 0)$, the defining relations hold while
$\frac{R - 3(\varrho + \rho_{\mathrm{DM}})}{2} = \frac{3}{2} \neq \Lambda$. -/
theorem cosmologicalLambda_erratum_witness :
    let R : ℝ := 6
    let Λ : ℝ := 0
    let h : ℝ := 1
    let ϱ : ℝ := 1
    let ρDM : ℝ := 0
    let mSq : ℝ := 0
    h ≠ 0 ∧ mSq = (4 / h) * ρDM ∧
      (2 / (3 * h)) * (R - 2 * Λ - 6 * ϱ) = mSq ∧
      Λ ≠ (R - 3 * (ϱ + ρDM)) / 2 := by
  norm_num

/-! ### 4. Rational one-point correlator, regularization, and graviton poles -/

/-- Normalized one-point correlator ratio
$\frac{\langle 1, h | h, 1 \rangle}{{}_I\langle 0 | 0 \rangle_I^2}$
under constant energy perturbation $\varepsilon$. -/
@[expose] noncomputable def constPertCorrelatorRatio (Δ ε : ℝ) : ℝ :=
  (Δ ^ 2 / 64) *
    ((ε ^ 2 * Δ ^ 3 + 4 * ε * Δ ^ 2 + 4 * Δ) /
      (3 * ε ^ 2 * Δ ^ 3 + 8 * ε * Δ ^ 2 - 4 * Δ - 4 * ε))

/-- Definitional unfolding of `constPertCorrelatorRatio`. -/
theorem constPertCorrelatorRatio_def (Δ ε : ℝ) :
    constPertCorrelatorRatio Δ ε =
      (Δ ^ 2 / 64) *
        ((ε ^ 2 * Δ ^ 3 + 4 * ε * Δ ^ 2 + 4 * Δ) /
          (3 * ε ^ 2 * Δ ^ 3 + 8 * ε * Δ ^ 2 - 4 * Δ - 4 * ε)) := rfl

@[simp]
theorem constPertCorrelatorRatio_apply (Δ ε : ℝ) :
    constPertCorrelatorRatio Δ ε =
      Δ ^ 2 * 64⁻¹ *
        ((ε ^ 2 * Δ ^ 3 + 4 * ε * Δ ^ 2 + 4 * Δ) *
          (3 * ε ^ 2 * Δ ^ 3 + 8 * ε * Δ ^ 2 - 4 * Δ - 4 * ε)⁻¹) := by
  rw [constPertCorrelatorRatio_def]
  simp only [div_eq_mul_inv]

/-- Regularized one-point correlator ratio parametrized by
$\theta = \frac{\varepsilon \Delta}{2}$. -/
@[expose] noncomputable def regCorrelatorRatio (Δ θ : ℝ) : ℝ :=
  -(Δ ^ 2 / 64) *
    ((θ + 1) ^ 2 * Δ ^ 2 / (2 * θ - (3 * θ ^ 2 + 4 * θ - 1) * Δ ^ 2))

/-- Definitional unfolding of `regCorrelatorRatio`. -/
theorem regCorrelatorRatio_def (Δ θ : ℝ) :
    regCorrelatorRatio Δ θ =
      -(Δ ^ 2 / 64) *
        ((θ + 1) ^ 2 * Δ ^ 2 / (2 * θ - (3 * θ ^ 2 + 4 * θ - 1) * Δ ^ 2)) := rfl

@[simp]
theorem regCorrelatorRatio_apply (Δ θ : ℝ) :
    regCorrelatorRatio Δ θ =
      -(Δ ^ 2 * 64⁻¹) *
        ((θ + 1) ^ 2 * Δ ^ 2 * (2 * θ - (3 * θ ^ 2 + 4 * θ - 1) * Δ ^ 2)⁻¹) := by
  rw [regCorrelatorRatio_def]
  simp only [div_eq_mul_inv]

/-- Relative one-point correlator normalized by its $\theta = 0$ tachyon value. -/
@[expose] noncomputable def relativeCorrelator (Δ θ : ℝ) : ℝ :=
  ((θ + 1) ^ 2 * Δ ^ 2) / (2 * θ - (3 * θ ^ 2 + 4 * θ - 1) * Δ ^ 2)

/-- Definitional unfolding of `relativeCorrelator`. -/
theorem relativeCorrelator_def (Δ θ : ℝ) :
    relativeCorrelator Δ θ =
      ((θ + 1) ^ 2 * Δ ^ 2) / (2 * θ - (3 * θ ^ 2 + 4 * θ - 1) * Δ ^ 2) := rfl

@[simp]
theorem relativeCorrelator_apply (Δ θ : ℝ) :
    relativeCorrelator Δ θ =
      (θ + 1) ^ 2 * Δ ^ 2 * (2 * θ - (3 * θ ^ 2 + 4 * θ - 1) * Δ ^ 2)⁻¹ := by
  rw [relativeCorrelator_def, div_eq_mul_inv]

/-- Reduced relative one-point correlator $\frac{1 + \theta}{1 - 3\theta}$ at unit tachyon
mass-squared $m_0^2 = -1$. -/
@[expose] noncomputable def unitTachyonCorrelator (θ : ℝ) : ℝ :=
  (1 + θ) / (1 - 3 * θ)

/-- Definitional unfolding of `unitTachyonCorrelator`. -/
theorem unitTachyonCorrelator_def (θ : ℝ) :
    unitTachyonCorrelator θ = (1 + θ) / (1 - 3 * θ) := rfl

@[simp]
theorem unitTachyonCorrelator_apply (θ : ℝ) :
    unitTachyonCorrelator θ = (1 + θ) * (1 - 3 * θ)⁻¹ := by
  rw [unitTachyonCorrelator_def, div_eq_mul_inv]

/-- Graviton pole locus $\Delta^2(\theta) = \frac{2\theta}{3\theta^2 + 4\theta - 1}$. -/
@[expose] noncomputable def gravitonPoleDeltaSq (θ : ℝ) : ℝ :=
  2 * θ / (3 * θ ^ 2 + 4 * θ - 1)

/-- Definitional unfolding of `gravitonPoleDeltaSq`. -/
theorem gravitonPoleDeltaSq_def (θ : ℝ) :
    gravitonPoleDeltaSq θ = 2 * θ / (3 * θ ^ 2 + 4 * θ - 1) := rfl

@[simp]
theorem gravitonPoleDeltaSq_apply (θ : ℝ) :
    gravitonPoleDeltaSq θ = 2 * θ * (3 * θ ^ 2 + 4 * θ - 1)⁻¹ := by
  rw [gravitonPoleDeltaSq_def, div_eq_mul_inv]

/-- Critical parameter $\theta_\infty = \frac{\sqrt{7} - 2}{3}$ where the graviton pole diverges. -/
@[expose] noncomputable def noDetectionTheta : ℝ :=
  (Real.sqrt 7 - 2) / 3

/-- Definitional unfolding of `noDetectionTheta`. -/
theorem noDetectionTheta_def :
    noDetectionTheta = (Real.sqrt 7 - 2) / 3 := rfl

@[simp]
theorem noDetectionTheta_apply :
    noDetectionTheta = (Real.sqrt 7 - 2) * 3⁻¹ := by
  rw [noDetectionTheta_def, div_eq_mul_inv]

/-- Reciprocal relation between the constant-perturbation correlator ratio and `constPertMassSq`. -/
theorem constPertCorrelatorRatio_eq_inv {Δ ε : ℝ}
    (hΔ : Δ ≠ 0)
    (h1 : ε ^ 2 * Δ ^ 2 + 4 * ε * Δ + 4 ≠ 0)
    (h2 : 3 * ε ^ 2 * Δ ^ 3 + 8 * ε * Δ ^ 2 - 4 * Δ - 4 * ε ≠ 0) :
    constPertCorrelatorRatio Δ ε = 1 / (64 * constPertMassSq Δ ε) := by
  have hmass : constPertMassSq Δ ε =
      (3 * ε ^ 2 * Δ ^ 3 + 8 * ε * Δ ^ 2 - 4 * Δ - 4 * ε) /
        (Δ ^ 3 * (ε ^ 2 * Δ ^ 2 + 4 * ε * Δ + 4)) := by
    rw [constPertMassSq_def]
    have hneg1 : -(1 / Δ ^ 2) =
        (-Δ * (ε ^ 2 * Δ ^ 2 + 4 * ε * Δ + 4)) /
          (Δ ^ 3 * (ε ^ 2 * Δ ^ 2 + 4 * ε * Δ + 4)) := by
      rw [← div_mul_div_comm, div_self h1, mul_one]
      field_simp
    have hmul_div : 4 * ε / Δ ^ 3 *
        ((ε * Δ ^ 3 + 3 * Δ ^ 2 - 1) / (ε ^ 2 * Δ ^ 2 + 4 * ε * Δ + 4)) =
        (4 * ε * (ε * Δ ^ 3 + 3 * Δ ^ 2 - 1)) /
          (Δ ^ 3 * (ε ^ 2 * Δ ^ 2 + 4 * ε * Δ + 4)) :=
      div_mul_div_comm _ _ _ _
    rw [hneg1, hmul_div, ← add_div]
    congr 1
    ring
  rw [constPertCorrelatorRatio_def, hmass]
  have h64 : 64 * ((3 * ε ^ 2 * Δ ^ 3 + 8 * ε * Δ ^ 2 - 4 * Δ - 4 * ε) /
      (Δ ^ 3 * (ε ^ 2 * Δ ^ 2 + 4 * ε * Δ + 4))) =
      (64 * (3 * ε ^ 2 * Δ ^ 3 + 8 * ε * Δ ^ 2 - 4 * Δ - 4 * ε)) /
        (Δ ^ 3 * (ε ^ 2 * Δ ^ 2 + 4 * ε * Δ + 4)) := by
    ring
  rw [h64, one_div_div, div_mul_div_comm]
  have hden1 : (64 : ℝ) ≠ 0 := by norm_num
  rw [div_eq_div_iff (mul_ne_zero hden1 h2) (mul_ne_zero hden1 h2)]
  ring

/-- Substitution $\varepsilon = 2\theta / \Delta$ transforms `constPertCorrelatorRatio` into
`regCorrelatorRatio`. -/
theorem constPertCorrelatorRatio_reg_eq {Δ θ : ℝ} (hΔ : Δ ≠ 0) :
    constPertCorrelatorRatio Δ (2 * θ / Δ) = regCorrelatorRatio Δ θ := by
  rw [constPertCorrelatorRatio_def, regCorrelatorRatio_def]
  have hnum : (2 * θ / Δ) ^ 2 * Δ ^ 3 + 4 * (2 * θ / Δ) * Δ ^ 2 + 4 * Δ =
      4 * Δ * (θ + 1) ^ 2 := by
    field_simp
    ring
  have hden : 3 * (2 * θ / Δ) ^ 2 * Δ ^ 3 + 8 * (2 * θ / Δ) * Δ ^ 2 - 4 * Δ - 4 * (2 * θ / Δ) =
      -(4 / Δ) * (2 * θ - (3 * θ ^ 2 + 4 * θ - 1) * Δ ^ 2) := by
    field_simp
    ring
  rw [hnum, hden]
  set D : ℝ := 2 * θ - (3 * θ ^ 2 + 4 * θ - 1) * Δ ^ 2
  by_cases hD : D = 0
  · simp [hD]
  · field_simp

/-- Reduction of `relativeCorrelator` to `unitTachyonCorrelator` when $\Delta^2 = 1$ and
$\theta \neq -1$. -/
theorem relativeCorrelator_unitTachyon {Δ θ : ℝ} (hΔ : Δ ^ 2 = 1) (hθ : θ ≠ -1) :
    relativeCorrelator Δ θ = unitTachyonCorrelator θ := by
  rw [relativeCorrelator_def, unitTachyonCorrelator_def, hΔ]
  have h1θ : 1 + θ ≠ 0 := by
    intro h0
    apply hθ
    linarith
  have hnum : (θ + 1) ^ 2 * 1 = (1 + θ) * (1 + θ) := by ring
  have hden : 2 * θ - (3 * θ ^ 2 + 4 * θ - 1) * 1 = (1 + θ) * (1 - 3 * θ) := by ring
  rw [hnum, hden, mul_div_mul_left (1 + θ) (1 - 3 * θ) h1θ]

/-- Characterization of the vanishing denominator of the regularized one-point correlator. -/
theorem gravitonPole_denominator_zero_iff {Δ θ : ℝ}
    (hden : 3 * θ ^ 2 + 4 * θ - 1 ≠ 0) :
    2 * θ - (3 * θ ^ 2 + 4 * θ - 1) * Δ ^ 2 = 0 ↔
      Δ ^ 2 = gravitonPoleDeltaSq θ := by
  rw [gravitonPoleDeltaSq_def, eq_div_iff hden]
  constructor <;> intro h <;> linarith

/-- Quadratic root property, uniqueness among positive reals, and decimal enclosure of
$\theta_\infty = \frac{\sqrt{7} - 2}{3}$. -/
theorem noDetectionTheta_root_and_bounds :
    3 * noDetectionTheta ^ 2 + 4 * noDetectionTheta - 1 = 0 ∧
    (∀ θ : ℝ, 0 < θ → 3 * θ ^ 2 + 4 * θ - 1 = 0 → θ = noDetectionTheta) ∧
    (0.21525043 < noDetectionTheta ∧ noDetectionTheta < 0.21525044) := by
  have hsq7 : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  have hroot : 3 * noDetectionTheta ^ 2 + 4 * noDetectionTheta - 1 = 0 := by
    rw [noDetectionTheta_def]
    calc
      3 * ((Real.sqrt 7 - 2) / 3) ^ 2 + 4 * ((Real.sqrt 7 - 2) / 3) - 1
          = (Real.sqrt 7 ^ 2 - 7) / 3 := by ring
      _ = (7 - 7) / 3 := by rw [hsq7]
      _ = 0 := by norm_num
  have huniq : ∀ θ : ℝ, 0 < θ → 3 * θ ^ 2 + 4 * θ - 1 = 0 → θ = noDetectionTheta := by
    intro θ hθ_pos hθ_eq
    have hfac : 3 * (θ - noDetectionTheta) * (θ + (Real.sqrt 7 + 2) / 3) = 0 := by
      rw [noDetectionTheta_def]
      calc
        3 * (θ - (Real.sqrt 7 - 2) / 3) * (θ + (Real.sqrt 7 + 2) / 3)
            = 3 * θ ^ 2 + 4 * θ + (4 - Real.sqrt 7 ^ 2) / 3 := by ring
        _ = 3 * θ ^ 2 + 4 * θ + (4 - 7) / 3 := by rw [hsq7]
        _ = 3 * θ ^ 2 + 4 * θ - 1 := by ring
        _ = 0 := hθ_eq
    have hpos_fac : 0 < θ + (Real.sqrt 7 + 2) / 3 := by
      have hsqrt_nonneg : 0 ≤ Real.sqrt 7 := Real.sqrt_nonneg 7
      linarith
    rcases mul_eq_zero.mp hfac with h3 | hneg
    · have hsub : θ - noDetectionTheta = 0 := by linarith
      exact sub_eq_zero.mp hsub
    · exact False.elim ((ne_of_gt hpos_fac) hneg)
  have hlo : (0.21525043 : ℝ) < noDetectionTheta := by
    have hsq : (2.64575129 : ℝ) ^ 2 < 7 := by norm_num
    have hsqrt : (2.64575129 : ℝ) < Real.sqrt 7 := Real.lt_sqrt_of_sq_lt hsq
    rw [noDetectionTheta_def]
    linarith
  have hhi : noDetectionTheta < (0.21525044 : ℝ) := by
    have hsq : (7 : ℝ) < (2.64575132 : ℝ) ^ 2 := by norm_num
    have hsqrt : Real.sqrt 7 < (2.64575132 : ℝ) := Real.sqrt_lt' (by norm_num) |>.mpr hsq
    rw [noDetectionTheta_def]
    linarith
  exact ⟨hroot, huniq, hlo, hhi⟩

private lemma unitTachyonCorrelator_strictMonoOn_of_same_sign {S : Set ℝ}
    (hS : ∀ θ ∈ S, 1 - 3 * θ ≠ 0)
    (hpos : ∀ θ₁ ∈ S, ∀ θ₂ ∈ S, 0 < (1 - 3 * θ₁) * (1 - 3 * θ₂)) :
    StrictMonoOn unitTachyonCorrelator S := by
  intro θ₁ h1 θ₂ h2 hlt
  rw [unitTachyonCorrelator_def, unitTachyonCorrelator_def, ← sub_pos]
  have hd1 : 1 - 3 * θ₁ ≠ 0 := hS θ₁ h1
  have hd2 : 1 - 3 * θ₂ ≠ 0 := hS θ₂ h2
  have hdiff : (1 + θ₂) / (1 - 3 * θ₂) - (1 + θ₁) / (1 - 3 * θ₁) =
      4 * (θ₂ - θ₁) / ((1 - 3 * θ₁) * (1 - 3 * θ₂)) := by
    rw [div_sub_div _ _ hd2 hd1]
    congr 1 <;> ring
  rw [hdiff]
  exact div_pos (by linarith) (hpos θ₁ h1 θ₂ h2)

/-- Strict monotonicity of the reduced unit-tachyon correlator on both branches
$(-1, 1/3)$ and $(1/3, 1)$ separated by the graviton pole at $\theta = 1/3$. -/
theorem unitTachyonCorrelator_strictMonoOn_Ioo :
    StrictMonoOn unitTachyonCorrelator (Set.Ioo (-1 : ℝ) (1 / 3)) ∧
    StrictMonoOn unitTachyonCorrelator (Set.Ioo (1 / 3 : ℝ) 1) := by
  refine ⟨?_, ?_⟩
  · refine unitTachyonCorrelator_strictMonoOn_of_same_sign
      (fun θ hθ ↦ by linarith [hθ.2])
      (fun θ₁ h1 θ₂ h2 ↦ mul_pos (by linarith [h1.2]) (by linarith [h2.2]))
  · refine unitTachyonCorrelator_strictMonoOn_of_same_sign
      (fun θ hθ ↦ by linarith [hθ.1])
      (fun θ₁ h1 θ₂ h2 ↦ mul_pos_of_neg_of_neg (by linarith [h1.1]) (by linarith [h2.1]))

private lemma gravitonPole_poly_factor (θ : ℝ) :
    3 * θ ^ 2 + 4 * θ - 1 =
      3 * (θ - noDetectionTheta) * (θ + (Real.sqrt 7 + 2) / 3) := by
  have hsq7 : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  rw [noDetectionTheta_def]
  calc
    3 * θ ^ 2 + 4 * θ - 1 = 3 * θ ^ 2 + 4 * θ + (4 - 7) / 3 := by ring
    _ = 3 * θ ^ 2 + 4 * θ + (4 - Real.sqrt 7 ^ 2) / 3 := by rw [hsq7]
    _ = 3 * (θ - (Real.sqrt 7 - 2) / 3) * (θ + (Real.sqrt 7 + 2) / 3) := by ring

private lemma gravitonPole_strictAntiOn_of_cond {S : Set ℝ}
    (hden : ∀ θ ∈ S, 3 * θ ^ 2 + 4 * θ - 1 ≠ 0)
    (hprod_den : ∀ θ₁ ∈ S, ∀ θ₂ ∈ S,
      0 < (3 * θ₁ ^ 2 + 4 * θ₁ - 1) * (3 * θ₂ ^ 2 + 4 * θ₂ - 1))
    (hprod_num : ∀ θ₁ ∈ S, ∀ θ₂ ∈ S, θ₁ < θ₂ → 0 < 3 * θ₁ * θ₂ + 1) :
    StrictAntiOn gravitonPoleDeltaSq S := by
  intro θ₁ h1 θ₂ h2 hlt
  rw [gravitonPoleDeltaSq_def, gravitonPoleDeltaSq_def, ← sub_pos]
  have hd1 : 3 * θ₁ ^ 2 + 4 * θ₁ - 1 ≠ 0 := hden θ₁ h1
  have hd2 : 3 * θ₂ ^ 2 + 4 * θ₂ - 1 ≠ 0 := hden θ₂ h2
  have hdiff : 2 * θ₁ / (3 * θ₁ ^ 2 + 4 * θ₁ - 1) - 2 * θ₂ / (3 * θ₂ ^ 2 + 4 * θ₂ - 1) =
      2 * (θ₂ - θ₁) * (3 * θ₁ * θ₂ + 1) /
        ((3 * θ₁ ^ 2 + 4 * θ₁ - 1) * (3 * θ₂ ^ 2 + 4 * θ₂ - 1)) := by
    rw [div_sub_div _ _ hd1 hd2]
    congr 1
    ring
  rw [hdiff]
  exact div_pos (mul_pos (by linarith) (hprod_num θ₁ h1 θ₂ h2 hlt)) (hprod_den θ₁ h1 θ₂ h2)

/-- Positivity and strict antitonicity of the graviton pole locus $\Delta^2(\theta)$ on both
physical branches $(-1, 0)$ and $(\theta_\infty, 1)$. -/
theorem gravitonPoleDeltaSq_pos_and_strictAntiOn :
    ((∀ θ ∈ Set.Ioo (-1 : ℝ) 0, 0 < gravitonPoleDeltaSq θ) ∧
      StrictAntiOn gravitonPoleDeltaSq (Set.Ioo (-1 : ℝ) 0)) ∧
    ((∀ θ ∈ Set.Ioo noDetectionTheta 1, 0 < gravitonPoleDeltaSq θ) ∧
      StrictAntiOn gravitonPoleDeltaSq (Set.Ioo noDetectionTheta 1)) := by
  have hbounds := noDetectionTheta_root_and_bounds.2.2
  have hsqrt_ge : (2 : ℝ) < Real.sqrt 7 := by
    rw [noDetectionTheta_def] at hbounds
    linarith
  have hleft_den_neg : ∀ θ ∈ Set.Ioo (-1 : ℝ) 0, 3 * θ ^ 2 + 4 * θ - 1 < 0 := by
    intro θ hθ
    rw [gravitonPole_poly_factor]
    have h1 : θ - noDetectionTheta < 0 := by linarith [hθ.2, hbounds.1]
    have h2 : 0 < θ + (Real.sqrt 7 + 2) / 3 := by linarith [hθ.1, hsqrt_ge]
    nlinarith
  have hright_den_pos : ∀ θ ∈ Set.Ioo noDetectionTheta 1, 0 < 3 * θ ^ 2 + 4 * θ - 1 := by
    intro θ hθ
    rw [gravitonPole_poly_factor]
    have h1 : 0 < θ - noDetectionTheta := sub_pos.mpr hθ.1
    have h2 : 0 < θ + (Real.sqrt 7 + 2) / 3 := by linarith [hθ.1, hbounds.1, hsqrt_ge]
    nlinarith
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro θ hθ
    rw [gravitonPoleDeltaSq_def]
    exact div_pos_of_neg_of_neg (by linarith [hθ.2]) (hleft_den_neg θ hθ)
  · refine gravitonPole_strictAntiOn_of_cond
      (fun θ hθ ↦ ne_of_lt (hleft_den_neg θ hθ))
      (fun θ₁ h1 θ₂ h2 ↦ mul_pos_of_neg_of_neg (hleft_den_neg θ₁ h1) (hleft_den_neg θ₂ h2))
      (fun θ₁ h1 θ₂ h2 hlt ↦ ?_)
    have hmul : 0 < θ₁ * θ₂ := mul_pos_of_neg_of_neg h1.2 h2.2
    linarith
  · intro θ hθ
    rw [gravitonPoleDeltaSq_def]
    exact div_pos (by linarith [hθ.1, hbounds.1]) (hright_den_pos θ hθ)
  · refine gravitonPole_strictAntiOn_of_cond
      (fun θ hθ ↦ ne_of_gt (hright_den_pos θ hθ))
      (fun θ₁ h1 θ₂ h2 ↦ mul_pos (hright_den_pos θ₁ h1) (hright_den_pos θ₂ h2))
      (fun θ₁ h1 θ₂ h2 hlt ↦ ?_)
    have hmul : 0 < θ₁ * θ₂ :=
      mul_pos (lt_trans (by linarith [hbounds.1]) h1.1) (lt_trans (by linarith [hbounds.1]) h2.1)
    linarith

/-- Positivity of `unitTachyonCorrelator` on $(-1, 1/3)$ and negativity on $(1/3, 1)$. -/
theorem unitTachyonCorrelator_sign_on_Ioo :
    (∀ θ ∈ Set.Ioo (-1 : ℝ) (1 / 3), 0 < unitTachyonCorrelator θ) ∧
    (∀ θ ∈ Set.Ioo (1 / 3 : ℝ) 1, unitTachyonCorrelator θ < 0) := by
  refine ⟨?_, ?_⟩
  · intro θ hθ
    rw [unitTachyonCorrelator_def]
    exact div_pos (by linarith [hθ.1]) (by linarith [hθ.2])
  · intro θ hθ
    rw [unitTachyonCorrelator_def]
    have h1 : (1 : ℝ) < 3 * θ := by
      have hm := mul_lt_mul_of_pos_left hθ.1 (by norm_num : (0 : ℝ) < 3)
      linarith
    exact div_neg_of_pos_of_neg (by linarith [hθ.1]) (by linarith)

/-- Negativity of `gravitonPoleDeltaSq` on the intermediate branch $(0, \theta_\infty)$. -/
theorem gravitonPoleDeltaSq_neg_on_Ioo :
    ∀ θ ∈ Set.Ioo (0 : ℝ) noDetectionTheta, gravitonPoleDeltaSq θ < 0 := by
  intro θ hθ
  have hbounds := noDetectionTheta_root_and_bounds.2.2
  have hsqrt_ge : (2 : ℝ) < Real.sqrt 7 := by
    rw [noDetectionTheta_def] at hbounds
    linarith
  rw [gravitonPoleDeltaSq_def, gravitonPole_poly_factor]
  have h1 : θ - noDetectionTheta < 0 := sub_neg.mpr hθ.2
  have h2 : 0 < θ + (Real.sqrt 7 + 2) / 3 := by linarith [hθ.1, hsqrt_ge]
  have hden : 3 * (θ - noDetectionTheta) * (θ + (Real.sqrt 7 + 2) / 3) < 0 := by nlinarith
  exact div_neg_of_pos_of_neg (by linarith [hθ.1]) hden

end Papers.arxiv_0803_1533

end
