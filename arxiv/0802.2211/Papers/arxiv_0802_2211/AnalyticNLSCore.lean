module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D. Bambusi, A. Carati, T. Penati, "Boundary
   effects on the dynamics of chains of coupled oscillators", arXiv:0802.2211,
   https://arxiv.org/abs/0802.2211, DOI: https://doi.org/10.1088/0951-7715/22/4/013. Original
   paper copyright (c) 2008 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.SemiclassicalNLS.Basic
public import PaperLib.Analysis.PDE.SemiclassicalNLS.GlobalWellPosedness
public import PaperLib.Analysis.PDE.SemiclassicalNLS.Propagator
public import Papers.arxiv_0802_2211.FractionalStepMultiplier
public import Papers.arxiv_0802_2211.SobolevInterpolation

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Periodic Cubic NLS Operators, Two-Sided Solutions, and Analytic Strip Embeddings

This module formalizes the foundational carriers and operators for the 1D `2π`-periodic cubic NLS
modulation theory of `arXiv:0802.2211`: effective nonlinearity coefficients `nlsGammaTilde` and
`nlsGamma`, additional `(2π)^{-1/2}`-normalized point evaluation `evalPaper` API, two-sided
classical periodic NLS solutions `IsTwoSidedPeriodicNLS` with uniqueness and oddness preservation,
analytic strip embeddings `expStripLift` and `expToSobolevLift`, the periodic Laplacian
`laplacianAnalytic`, the isometric free Schrödinger propagator `analyticSchrodinger`, and the
paper-normalized cubic nonlinearity `analyticCubic`, under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-0802.2211».nlsGammaTilde`, `nlsGamma`: effective cubic nonlinearity coefficients
  `γ̃ = (3/8)(β - (10/9) α²)` and `γ = γ̃ / a` from `(3.19)` and `(2.11)`.
* `Papers.«arxiv-0802.2211».evalPaper_mulAnalytic`, `hasDerivAt_evalPaper`,
  `isOddAnalytic_iff_evalPaper_neg`: evaluation compatibility lemmas extending `evalPaper` from
  `FractionalStepMultiplier`.
* `Papers.«arxiv-0802.2211».IsTwoSidedPeriodicNLS`: classical `2π`-periodic solution of
  `-i ∂_τ φ = -(1/2) ∂_{xx} φ + γ |φ|² φ` on `[-T₀, T₀] × ℝ` with uniqueness and oddness.
* `Papers.«arxiv-0802.2211».expStripLift`, `expToSobolevLift`, `contDiff_infty_evalPaper`:
  analytic strip shrinking `H^{s,σ} → H^{r,σ'}` (`σ' < σ`) and smooth `C^∞` regularity.
* `Papers.«arxiv-0802.2211».laplacianAnalytic`, `analyticSchrodinger`, `analyticCubic`:
  periodic Laplacian, isometric free Schrödinger propagator, and cubic nonlinearity.

## Source correspondence

* Equations `(2.13)`–`(2.16)`, `(3.19)`, and `(4.1)`–`(4.7)` of `arXiv:0802.2211v1`.

## Implementation notes

* Uses the exact `1/2`-dispersion NLS `-i ∂_τ φ = -(1/2) ∂_{xx} φ + γ |φ|² φ` matching the
  rescaled Klein–Gordon normal form; see `README.md` (`## Formalization Notes`).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped Real NNReal ContDiff

namespace Papers.arxiv_0802_2211

open TauCeti (CircleSobolev)

/-! ### Effective cubic NLS coefficients and paper-normalized evaluation -/

/-- Effective normal-form cubic coefficient `γ̃ = (3 / 8) (β - (10 / 9) α²)` from `(3.19)`. -/
def nlsGammaTilde (α β : ℝ) : ℝ := (3 / 8) * (β - (10 / 9) * α ^ 2)

theorem nlsGammaTilde_def (α β : ℝ) :
    nlsGammaTilde α β = (3 / 8) * (β - (10 / 9) * α ^ 2) := by rfl

/-- Effective cubic NLS coefficient `γ = γ̃ / a = (3 / (8 a)) (β - (10 / 9) α²)` from `(2.11)`. -/
def nlsGamma (a α β : ℝ) : ℝ := nlsGammaTilde α β / a

theorem nlsGamma_def (a α β : ℝ) : nlsGamma a α β = nlsGammaTilde α β / a := by rfl

theorem nlsGamma_eq (a α β : ℝ) :
    nlsGamma a α β = (3 / (8 * a)) * (β - (10 / 9) * α ^ 2) := by
  rw [nlsGamma_def, nlsGammaTilde_def]; ring

@[simp] theorem evalPaper_neg {s σ : ℝ} (hs : 1 / 2 < s) (hσ : 0 ≤ σ)
    (u : AnalyticCircleSobolev s σ) (x : ℝ) :
    evalPaper hs hσ (-u) x = -evalPaper hs hσ u x := by
  rw [evalPaper_def, evalPaper_def, evalAnalytic_neg, mul_neg]

@[simp] theorem evalPaper_sub {s σ : ℝ} (hs : 1 / 2 < s) (hσ : 0 ≤ σ)
    (u v : AnalyticCircleSobolev s σ) (x : ℝ) :
    evalPaper hs hσ (u - v) x = evalPaper hs hσ u x - evalPaper hs hσ v x := by
  rw [evalPaper_def, evalPaper_def, evalPaper_def, evalAnalytic_sub, mul_sub]

@[simp] theorem evalPaper_real_smul {s σ : ℝ} (hs : 1 / 2 < s) (hσ : 0 ≤ σ)
    (c : ℝ) (u : AnalyticCircleSobolev s σ) (x : ℝ) :
    evalPaper hs hσ (c • u) x = c * evalPaper hs hσ u x := by
  rw [← Complex.coe_smul c u, evalPaper_smul]


theorem evalPaper_eq_tsum {s σ : ℝ} (hs : 1 / 2 < s) (hσ : 0 ≤ σ)
    (u : AnalyticCircleSobolev s σ) (x : ℝ) :
    evalPaper hs hσ u x =
      (Real.sqrt (2 * Real.pi) : ℂ)⁻¹ * ∑' k : ℤ, u.coeff k * cexp (I * k * x) := by
  rw [evalPaper_def, evalAnalytic_eq_tsum]

theorem evalPaper_of_coeff_eq {s₁ σ₁ s₂ σ₂ : ℝ} (hs₁ : 1 / 2 < s₁) (hσ₁ : 0 ≤ σ₁)
    (hs₂ : 1 / 2 < s₂) (hσ₂ : 0 ≤ σ₂) {u : AnalyticCircleSobolev s₁ σ₁}
    {v : AnalyticCircleSobolev s₂ σ₂} (h : u.coeff = v.coeff) (x : ℝ) :
    evalPaper hs₁ hσ₁ u x = evalPaper hs₂ hσ₂ v x := by
  rw [evalPaper_eq_tsum, evalPaper_eq_tsum, h]

theorem evalPaper_periodic {s σ : ℝ} (hs : 1 / 2 < s) (hσ : 0 ≤ σ)
    (u : AnalyticCircleSobolev s σ) : Function.Periodic (evalPaper hs hσ u) (2 * Real.pi) :=
  fun x ↦ by rw [evalPaper_def, evalPaper_def, evalAnalytic_periodic hs hσ u x]

theorem continuous_evalPaper {s σ : ℝ} (hs : 1 / 2 < s) (hσ : 0 ≤ σ)
    (u : AnalyticCircleSobolev s σ) : Continuous (evalPaper hs hσ u) := by
  rw [show evalPaper hs hσ u = fun x ↦ (Real.sqrt (2 * Real.pi) : ℂ)⁻¹ *
      evalAnalytic hs hσ u x from funext (evalPaper_def hs hσ u)]
  exact continuous_const.mul (continuous_evalAnalytic hs hσ u)

theorem evalPaper_injective {s σ : ℝ} (hs : 1 / 2 < s) (hσ : 0 ≤ σ) :
    Function.Injective (evalPaper hs hσ : AnalyticCircleSobolev s σ → ℝ → ℂ) := by
  have _ : Fact (0 < 2 * Real.pi) := fact_two_pi_pos
  have hrt : (Real.sqrt (2 * Real.pi) : ℂ)⁻¹ ≠ 0 :=
    inv_ne_zero (Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 Real.two_pi_pos).ne')
  intro u v huv
  have hcm : CircleSobolev.toContinuousMap (2 * Real.pi) hs
      (AnalyticCircleSobolev.toCircleSobolev hσ u) =
      CircleSobolev.toContinuousMap (2 * Real.pi) hs
        (AnalyticCircleSobolev.toCircleSobolev hσ v) := by
    ext θ; obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective θ
    have hx := congrFun huv x
    rw [evalPaper_def, evalPaper_def, mul_right_inj' hrt, evalAnalytic_def, evalAnalytic_def] at hx
    exact hx
  have heq := CircleSobolev.toContinuousMap_injective (2 * Real.pi) hs hcm
  ext k
  simpa only [AnalyticCircleSobolev.coeff_toCircleSobolev] using
    congrFun (congrArg CircleSobolev.coeff heq) k

@[simp] theorem evalPaper_conjAnalytic {s σ : ℝ} (hs : 1 / 2 < s) (hσ : 0 ≤ σ)
    (u : AnalyticCircleSobolev s σ) (x : ℝ) :
    evalPaper hs hσ (conjAnalytic u) x = star (evalPaper hs hσ u x) := by
  rw [evalPaper_def, evalPaper_def, evalAnalytic_conjAnalytic, star_mul', star_inv₀,
    Complex.star_def, Complex.conj_ofReal]

theorem evalPaper_trigToExpCoeff {s σ : ℝ} (hs : 1 / 2 < s) (hσ : 0 ≤ σ)
    (u : AnalyticCircleSobolev s σ) (x : ℝ) :
    evalPaper hs hσ (trigToExpCoeff u) x = ∑' k : ℤ, u.coeff k * (realTrigBasis k x : ℂ) := by
  rw [evalPaper_def, evalAnalytic_trigToExpCoeff]

@[simp] theorem evalPaper_interpSeq_re (N : ℕ) {s σ : ℝ} (hs : 1 / 2 < s) (hσ : 0 ≤ σ)
    (q : WeightedSeq N s σ) (j : LatticeIdx N) :
    (evalPaper hs hσ (interpSeq N s σ q) (latticeSpacing N * j.1)).re = toSiteSeq q j := by
  rw [evalPaper_def, evalAnalytic_interpSeq]

@[simp] theorem evalPaper_interpSeq_im (N : ℕ) {s σ : ℝ} (hs : 1 / 2 < s) (hσ : 0 ≤ σ)
    (q : WeightedSeq N s σ) (x : ℝ) : (evalPaper hs hσ (interpSeq N s σ q) x).im = 0 := by
  rw [evalPaper_def, ← Complex.ofReal_inv, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    evalAnalytic_interpSeq_im, mul_zero, zero_mul, add_zero]

theorem evalPaper_interpSeq_grid (N : ℕ) {s σ : ℝ} (hs : 1 / 2 < s) (hσ : 0 ≤ σ)
    (q : WeightedSeq N s σ) (j : LatticeIdx N) :
    evalPaper hs hσ (interpSeq N s σ q) (latticeSpacing N * j.1) = (toSiteSeq q j : ℂ) :=
  Complex.ext (by rw [evalPaper_interpSeq_re, Complex.ofReal_re])
    (by rw [evalPaper_interpSeq_im, Complex.ofReal_im])

theorem toSiteSeq_restrictFn_eq_evalPaper (N : ℕ) {s σ : ℝ} (hs : 1 / 2 < s) (hσ : 0 ≤ σ)
    (u : AnalyticCircleSobolev s σ) (j : LatticeIdx N) :
    toSiteSeq (restrictFn N s σ hs hσ u) j = (evalPaper hs hσ u (latticeSpacing N * j.1)).re := by
  rw [toSiteSeq_restrictFn, evalPaper_def]

theorem coeff_restrictFn_eq_evalPaper (N : ℕ) {s σ : ℝ} (hs : 1 / 2 < s) (hσ : 0 ≤ σ)
    (u : AnalyticCircleSobolev s σ) (k : LatticeIdx N) :
    (restrictFn N s σ hs hσ u).coeff k =
      ∑ j : LatticeIdx N,
        (evalPaper hs hσ u (latticeSpacing N * j.1)).re * fourierBasisPBC N k j := by
  rw [coeff_restrictFn]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [evalPaper_def]

theorem evalPaper_mulAnalytic {r s σ : ℝ} (hr : 1 / 2 < r) (hrs : r ≤ s) (hσ : 0 ≤ σ)
    (u : AnalyticCircleSobolev r σ) (v : AnalyticCircleSobolev s σ) (x : ℝ) :
    evalPaper hr hσ (mulAnalytic (hr.trans_le hrs) (by linarith) hrs hσ u v) x =
      (Real.sqrt (2 * Real.pi) : ℂ) *
        (evalPaper hr hσ u x * evalPaper (hr.trans_le hrs) hσ v x) := by
  have hrt : (Real.sqrt (2 * Real.pi) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 Real.two_pi_pos).ne'
  rw [evalPaper_def, evalPaper_def, evalPaper_def, evalAnalytic_mulAnalytic]; field_simp [hrt]

theorem hasDerivAt_evalPaper {s t σ : ℝ} (hs : 1 / 2 < s) (hst : s + 1 ≤ t) (hσ : 0 ≤ σ)
    (u : AnalyticCircleSobolev t σ) (x : ℝ) :
    HasDerivAt (evalPaper (hs.trans_le (by linarith)) hσ u)
      (evalPaper hs hσ (AnalyticCircleSobolev.deriv hst u) x) x := by
  let u₀ : AnalyticCircleSobolev t 0 := AnalyticCircleSobolev.inclusion le_rfl hσ u
  have hfun : evalPaper (hs.trans_le (by linarith)) hσ u =
      fun y ↦ (Real.sqrt (2 * Real.pi) : ℂ)⁻¹ *
        evalAnalytic (hs.trans_le (by linarith)) le_rfl u₀ y :=
    funext fun y ↦ by simpa only [u₀, evalPaper_def] using
      (evalPaper_inclusion (hs.trans_le (by linarith)) le_rfl le_rfl hσ u y).symm
  have hder_eq : evalPaper hs hσ (AnalyticCircleSobolev.deriv hst u) x =
      (Real.sqrt (2 * Real.pi) : ℂ)⁻¹ *
        evalAnalytic hs le_rfl (AnalyticCircleSobolev.deriv hst u₀) x := by
    rw [← evalPaper_def]; exact evalPaper_of_coeff_eq hs hσ hs le_rfl (by ext k; simp [u₀]) x
  rw [hfun, hder_eq]; exact (hasDerivAt_evalAnalytic hs hst u₀ x).const_mul _

theorem isOddAnalytic_iff_evalPaper_neg {s σ : ℝ} (hs : 1 / 2 < s) (hσ : 0 ≤ σ)
    (u : AnalyticCircleSobolev s σ) :
    IsOddAnalytic u ↔ ∀ x : ℝ, evalPaper hs hσ u (-x) = -evalPaper hs hσ u x := by
  have hrt : (Real.sqrt (2 * Real.pi) : ℂ)⁻¹ ≠ 0 :=
    inv_ne_zero (Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 Real.two_pi_pos).ne')
  rw [isOddAnalytic_iff_evalAnalytic_neg hs hσ u]
  refine ⟨fun h x ↦ by rw [evalPaper_def, evalPaper_def, h x, mul_neg], fun h x ↦ ?_⟩
  apply mul_left_cancel₀ hrt; rw [mul_neg, ← evalPaper_def, ← evalPaper_def]; exact h x

theorem evalPaper_int_mul_pi_of_isOdd {s σ : ℝ} (hs : 1 / 2 < s) (hσ : 0 ≤ σ)
    {u : AnalyticCircleSobolev s σ} (hu : IsOddAnalytic u) (k : ℤ) :
    evalPaper hs hσ u (k * Real.pi) = 0 := by
  rw [evalPaper_def, evalAnalytic_int_mul_pi_of_isOdd hs hσ hu k, mul_zero]

theorem evalPaper_zero_of_isOdd {s σ : ℝ} (hs : 1 / 2 < s) (hσ : 0 ≤ σ)
    {u : AnalyticCircleSobolev s σ} (hu : IsOddAnalytic u) : evalPaper hs hσ u 0 = 0 := by
  rw [evalPaper_def, evalAnalytic_zero_of_isOdd hs hσ hu, mul_zero]

theorem evalPaper_pi_of_isOdd {s σ : ℝ} (hs : 1 / 2 < s) (hσ : 0 ≤ σ)
    {u : AnalyticCircleSobolev s σ} (hu : IsOddAnalytic u) : evalPaper hs hσ u Real.pi = 0 := by
  rw [evalPaper_def, evalAnalytic_pi_of_isOdd hs hσ hu, mul_zero]

/-! ### Two-sided classical periodic cubic NLS on `[-T₀, T₀] × ℝ` -/

/-- Classical `2π`-periodic solution on `[-T₀, T₀] × ℝ` (`0 ≤ T₀`) of `-i ∂_τ φ = -(1/2) ∂_{xx} φ
+ γ |φ|² φ`, expressed via forward and time-reversed `TauCeti.PDE.IsPeriodicSemiclassicalNLS1D`. -/
def IsTwoSidedPeriodicNLS (γ T₀ : ℝ) (φ : ℝ → ℝ → ℂ) : Prop :=
  0 ≤ T₀ ∧
    TauCeti.PDE.IsPeriodicSemiclassicalNLS1D (-1) (-γ) T₀ φ ∧
    TauCeti.PDE.IsPeriodicSemiclassicalNLS1D 1 γ T₀ (fun τ x ↦ φ (-τ) x)

theorem isTwoSidedPeriodicNLS_def (γ T₀ : ℝ) (φ : ℝ → ℝ → ℂ) :
    IsTwoSidedPeriodicNLS γ T₀ φ ↔
      0 ≤ T₀ ∧
        TauCeti.PDE.IsPeriodicSemiclassicalNLS1D (-1) (-γ) T₀ φ ∧
        TauCeti.PDE.IsPeriodicSemiclassicalNLS1D 1 γ T₀ (fun τ x ↦ φ (-τ) x) := by rfl

theorem IsTwoSidedPeriodicNLS.periodic {γ T₀ : ℝ} {φ : ℝ → ℝ → ℂ}
    (hφ : IsTwoSidedPeriodicNLS γ T₀ φ) {τ : ℝ} (hτ : τ ∈ Set.Icc (-T₀) T₀) :
    Function.Periodic (φ τ) (2 * Real.pi) := by
  rcases le_total 0 τ with h0 | h0
  · exact (TauCeti.PDE.isPeriodicSemiclassicalNLS1D_iff.1 hφ.2.1).2.1 τ ⟨h0, hτ.2⟩
  · simpa only [neg_neg] using (TauCeti.PDE.isPeriodicSemiclassicalNLS1D_iff.1 hφ.2.2).2.1 (-τ)
      ⟨neg_nonneg.2 h0, by linarith [hτ.1]⟩

theorem IsTwoSidedPeriodicNLS.contDiff_two {γ T₀ : ℝ} {φ : ℝ → ℝ → ℂ}
    (hφ : IsTwoSidedPeriodicNLS γ T₀ φ) {τ : ℝ} (hτ : τ ∈ Set.Icc (-T₀) T₀) :
    ContDiff ℝ 2 (φ τ) := by
  rcases le_total 0 τ with h0 | h0
  · exact (TauCeti.PDE.isPeriodicSemiclassicalNLS1D_iff.1 hφ.2.1).2.2.1 τ ⟨h0, hτ.2⟩
  · simpa only [neg_neg] using (TauCeti.PDE.isPeriodicSemiclassicalNLS1D_iff.1 hφ.2.2).2.2.1 (-τ)
      ⟨neg_nonneg.2 h0, by linarith [hτ.1]⟩

theorem IsTwoSidedPeriodicNLS.hasDerivAt_time {γ T₀ : ℝ} {φ : ℝ → ℝ → ℂ}
    (hφ : IsTwoSidedPeriodicNLS γ T₀ φ) {τ : ℝ} (hτ : τ ∈ Set.Icc (-T₀) T₀) (x : ℝ) :
    HasDerivAt (fun s ↦ φ s x)
      (-(Complex.I / 2) * deriv (deriv (φ τ)) x +
        Complex.I * (γ : ℂ) * ((‖φ τ x‖ ^ 2 : ℝ) : ℂ) * φ τ x) τ := by
  rcases le_total 0 τ with h0 | h0
  · convert (TauCeti.PDE.isPeriodicSemiclassicalNLS1D_iff.1 hφ.2.1).2.2.2.2.2.2 τ ⟨h0, hτ.2⟩ x
      using 1
    push_cast; ring
  · have hd := (TauCeti.PDE.isPeriodicSemiclassicalNLS1D_iff.1 hφ.2.2).2.2.2.2.2.2 (-τ)
      ⟨neg_nonneg.2 h0, by linarith [hτ.1]⟩ x
    convert hd.scomp τ (hasDerivAt_neg τ) using 1
    · ext s; simp
    · simp only [neg_neg, neg_one_smul]; push_cast; ring

/-- Pointwise dispersion-repaired cubic NLS equation `-i ∂_τ φ = -(1/2) ∂_{xx} φ + γ |φ|² φ`
for all `τ ∈ [-T₀, T₀]` and `x ∈ ℝ`. -/
theorem IsTwoSidedPeriodicNLS.pde_eq {γ T₀ : ℝ} {φ : ℝ → ℝ → ℂ}
    (hφ : IsTwoSidedPeriodicNLS γ T₀ φ) {τ : ℝ} (hτ : τ ∈ Set.Icc (-T₀) T₀) (x : ℝ) :
    -Complex.I * deriv (fun s ↦ φ s x) τ =
      -(1 / 2 : ℂ) * deriv (deriv (φ τ)) x + (γ : ℂ) * ((‖φ τ x‖ ^ 2 : ℝ) : ℂ) * φ τ x := by
  rw [(hφ.hasDerivAt_time hτ x).deriv]; ring_nf; rw [Complex.I_sq]; ring

/-- Classical uniqueness on `[-T₀, T₀] × ℝ` for `IsTwoSidedPeriodicNLS`. -/
theorem IsTwoSidedPeriodicNLS.eq_of_init_eq {γ T₀ : ℝ} {φ ψ : ℝ → ℝ → ℂ}
    (hφ : IsTwoSidedPeriodicNLS γ T₀ φ) (hψ : IsTwoSidedPeriodicNLS γ T₀ ψ)
    (hinit : ∀ x : ℝ, φ 0 x = ψ 0 x) :
    ∀ τ ∈ Set.Icc (-T₀) T₀, ∀ x : ℝ, φ τ x = ψ τ x := fun τ hτ x ↦ by
  rcases le_total 0 τ with h0 | h0
  · exact TauCeti.PDE.IsPeriodicSemiclassicalNLS1D.eq_of_init_eq hφ.2.1 hψ.2.1 hinit
      τ ⟨h0, hτ.2⟩ x
  · simpa only [neg_neg] using
      TauCeti.PDE.IsPeriodicSemiclassicalNLS1D.eq_of_init_eq hφ.2.2 hψ.2.2
        (fun y ↦ by simpa using hinit y) (-τ) ⟨neg_nonneg.2 h0, by linarith [hτ.1]⟩ x

private theorem isPeriodicSemiclassicalNLS1D_neg_space {ε lam T : ℝ} {u : ℝ → ℝ → ℂ}
    (hu : TauCeti.PDE.IsPeriodicSemiclassicalNLS1D ε lam T u) :
    TauCeti.PDE.IsPeriodicSemiclassicalNLS1D ε lam T (fun t x ↦ -u t (-x)) := by
  obtain ⟨hcu, hpu, hC2u, hdxu, hdxxu, hdiffu, hdtu⟩ :=
    TauCeti.PDE.isPeriodicSemiclassicalNLS1D_iff.1 hu
  let v : ℝ → ℝ → ℂ := fun t x ↦ -u t (-x)
  let mir : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1, -p.2)
  have hmir : ContDiff ℝ 2 mir := contDiff_fst.prodMk contDiff_snd.neg
  have hdx_eq : ∀ t ∈ Set.Icc 0 T, ∀ x : ℝ, deriv (v t) x = deriv (u t) (-x) := fun t ht x ↦ by
    have hd := (((hC2u t ht).differentiable (by norm_num) (-x)).hasDerivAt.scomp x
      (hasDerivAt_neg x)).fun_neg
    simpa only [v, Function.comp_def, neg_one_smul, neg_neg] using hd.deriv
  have hdxx_eq : ∀ t ∈ Set.Icc 0 T, ∀ x : ℝ,
      deriv (deriv (v t)) x = -deriv (deriv (u t)) (-x) := fun t ht x ↦ by
    rw [show deriv (v t) = fun y ↦ deriv (u t) (-y) from funext (hdx_eq t ht)]
    have hc1 : ContDiff ℝ 1 (deriv (u t)) := (hC2u t ht).deriv'
    simpa only [Function.comp_def, neg_one_smul] using
      ((hc1.differentiable one_ne_zero (-x)).hasDerivAt.scomp x
        (hasDerivAt_neg x)).deriv
  rw [TauCeti.PDE.isPeriodicSemiclassicalNLS1D_iff]
  refine ⟨(hcu.comp hmir.continuous).neg,
    fun t ht x ↦ by dsimp only [v]; rw [neg_add, ← sub_eq_add_neg, (hpu t ht).sub_eq (-x)],
    fun t ht ↦ ((hC2u t ht).comp contDiff_id.neg).neg,
    (hdxu.comp hmir.continuous.continuousOn (s := Set.Icc 0 T ×ˢ Set.univ)
      fun p (hp : p.1 ∈ Set.Icc 0 T ∧ p.2 ∈ Set.univ) ↦ ⟨hp.1, trivial⟩).congr
      fun p (hp : p.1 ∈ Set.Icc 0 T ∧ p.2 ∈ Set.univ) ↦ hdx_eq p.1 hp.1 p.2,
    (hdxxu.comp hmir.continuous.continuousOn (s := Set.Icc 0 T ×ˢ Set.univ)
      fun p (hp : p.1 ∈ Set.Icc 0 T ∧ p.2 ∈ Set.univ) ↦ ⟨hp.1, trivial⟩).neg.congr
      fun p (hp : p.1 ∈ Set.Icc 0 T ∧ p.2 ∈ Set.univ) ↦ hdxx_eq p.1 hp.1 p.2,
    fun t ht x ↦ ((hdiffu t ht (-x)).comp (t, x) (hmir.differentiable (by norm_num) (t, x))).neg,
    fun t ht x ↦ ?_⟩
  convert (hdtu t ht (-x)).fun_neg using 1
  simp only [v, hdxx_eq t ht x, norm_neg]; ring

theorem IsTwoSidedPeriodicNLS.neg_space {γ T₀ : ℝ} {φ : ℝ → ℝ → ℂ}
    (hφ : IsTwoSidedPeriodicNLS γ T₀ φ) :
    IsTwoSidedPeriodicNLS γ T₀ (fun τ x ↦ -φ τ (-x)) :=
  ⟨hφ.1, isPeriodicSemiclassicalNLS1D_neg_space hφ.2.1,
    isPeriodicSemiclassicalNLS1D_neg_space hφ.2.2⟩

/-- Oddness preservation for classical solutions of `IsTwoSidedPeriodicNLS`: if
`φ(0, -x) = -φ(0, x)` for all `x`, then `φ(τ, -x) = -φ(τ, x)` for all `τ ∈ [-T₀, T₀]` and `x`. -/
theorem IsTwoSidedPeriodicNLS.odd_of_init_odd {γ T₀ : ℝ} {φ : ℝ → ℝ → ℂ}
    (hφ : IsTwoSidedPeriodicNLS γ T₀ φ) (hodd : ∀ x : ℝ, φ 0 (-x) = -φ 0 x) :
    ∀ τ ∈ Set.Icc (-T₀) T₀, ∀ x : ℝ, φ τ (-x) = -φ τ x := fun τ hτ x ↦ by
  have h := hφ.neg_space.eq_of_init_eq hφ (fun y ↦ by rw [hodd y, neg_neg]) τ hτ (-x)
  rw [neg_neg] at h; linear_combination -h

/-! ### Exponential strip-shrinking embedding and smooth `C^∞` regularity -/

/-- Explicit norm constant `max 1 (⌈max(r - s, 0)⌉₊! / (σ - σ')^⌈max(r - s, 0)⌉₊)` bounding the
inclusion `H^{s,σ} → H^{r,σ'}` whenever `σ' < σ`. -/
def expStripLiftConst (s r σ σ' : ℝ) : ℝ :=
  let m : ℕ := ⌈max (r - s) 0⌉₊
  max 1 ((m.factorial : ℝ) / (σ - σ') ^ m)

theorem expStripLiftConst_def (s r σ σ' : ℝ) :
    expStripLiftConst s r σ σ' =
      max 1 (((⌈max (r - s) 0⌉₊).factorial : ℝ) / (σ - σ') ^ ⌈max (r - s) 0⌉₊) := by rfl

theorem one_le_expStripLiftConst (s r σ σ' : ℝ) : 1 ≤ expStripLiftConst s r σ σ' :=
  le_max_left _ _

theorem expStripLiftConst_pos (s r σ σ' : ℝ) : 0 < expStripLiftConst s r σ σ' :=
  zero_lt_one.trans_le (one_le_expStripLiftConst s r σ σ')

/-- Explicit constant bounding `H^{s,σ} → H^{r,0}` for `σ > 0`. -/
def expToSobolevConst (s r σ : ℝ) : ℝ := expStripLiftConst s r σ 0

theorem expToSobolevConst_def (s r σ : ℝ) :
    expToSobolevConst s r σ = expStripLiftConst s r σ 0 := by rfl

theorem expToSobolevConst_pos (s r σ : ℝ) : 0 < expToSobolevConst s r σ :=
  expStripLiftConst_pos s r σ 0

private theorem analyticWeight_le_expStripLiftConst (s r : ℝ) {σ σ' : ℝ} (hσ : σ' < σ) (k : ℤ) :
    analyticWeight r σ' k ≤ expStripLiftConst s r σ σ' * analyticWeight s σ k := by
  have hδ : 0 < σ - σ' := sub_pos.2 hσ
  by_cases hk : k = 0
  · subst hk
    rw [analyticWeight_def, analyticWeight_def, modeBracket_def]
    simp only [Int.cast_zero, abs_zero, max_eq_left zero_le_one, Real.one_rpow, mul_zero,
      Real.exp_zero, mul_one]
    exact one_le_expStripLiftConst s r σ σ'
  · set m : ℕ := ⌈max (r - s) 0⌉₊
    have hpow_le : modeBracket k ^ (r - s) ≤ |(k : ℝ)| ^ m :=
      (Real.rpow_le_rpow_of_exponent_le (one_le_modeBracket k)
        ((le_max_left _ _).trans (Nat.le_ceil _))).trans_eq
          (by rw [Real.rpow_natCast, modeBracket_eq_abs hk])
    have hexp_pow := Real.pow_div_factorial_le_exp (x := (σ - σ') * |(k : ℝ)|)
      (mul_nonneg hδ.le (abs_nonneg (k : ℝ))) m
    have habs_pow : |(k : ℝ)| ^ m ≤
        ((m.factorial : ℝ) / (σ - σ') ^ m) * Real.exp ((σ - σ') * |(k : ℝ)|) := by
      rw [mul_pow, div_le_iff₀ (Nat.cast_pos.2 m.factorial_pos)] at hexp_pow
      rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hδ m)]; linarith
    have hsplit : modeBracket k ^ r = modeBracket k ^ s * modeBracket k ^ (r - s) := by
      rw [← Real.rpow_add (modeBracket_pos k), add_sub_cancel]
    have hexp_split : Real.exp ((σ - σ') * |(k : ℝ)|) * Real.exp (σ' * |(k : ℝ)|) =
        Real.exp (σ * |(k : ℝ)|) := by rw [← Real.exp_add]; congr 1; ring
    calc analyticWeight r σ' k
        = modeBracket k ^ s * modeBracket k ^ (r - s) * Real.exp (σ' * |(k : ℝ)|) := by
          rw [analyticWeight_def, hsplit]
      _ ≤ modeBracket k ^ s *
            (((m.factorial : ℝ) / (σ - σ') ^ m) * Real.exp ((σ - σ') * |(k : ℝ)|)) *
            Real.exp (σ' * |(k : ℝ)|) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hpow_le.trans habs_pow)
            (Real.rpow_nonneg (modeBracket_pos k).le s)) (Real.exp_pos _).le
      _ = ((m.factorial : ℝ) / (σ - σ') ^ m) * analyticWeight s σ k := by
          rw [analyticWeight_def, ← hexp_split]; ring
      _ ≤ expStripLiftConst s r σ σ' * analyticWeight s σ k :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (analyticWeight_nonneg s σ k)

/-- Continuous linear embedding `H^{s,σ} →L[ℂ] H^{r,σ'}` whenever `σ' < σ`. -/
def expStripLift (s r : ℝ) {σ σ' : ℝ} (hσ : σ' < σ) :
    AnalyticCircleSobolev s σ →L[ℂ] AnalyticCircleSobolev r σ' :=
  LinearMap.mkContinuous
    { toFun u := ⟨u.coeff, AnalyticCircleSobolev.memℓp_of_forall_le (u := u)
        (C := expStripLiftConst s r σ σ') fun k ↦ by
          rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right
            (analyticWeight_le_expStripLiftConst s r hσ k) (norm_nonneg _)⟩
      map_add' _ _ := by ext; rfl
      map_smul' _ _ := by ext; rfl }
    (expStripLiftConst s r σ σ') fun u ↦ AnalyticCircleSobolev.norm_le_of_forall_le (u := u)
      (fun k ↦ by
        change analyticWeight r σ' k * ‖u.coeff k‖ ≤
          expStripLiftConst s r σ σ' * (analyticWeight s σ k * ‖u.coeff k‖)
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (analyticWeight_le_expStripLiftConst s r hσ k)
          (norm_nonneg _))

@[simp] theorem coeff_expStripLift (s r : ℝ) {σ σ' : ℝ} (hσ : σ' < σ)
    (u : AnalyticCircleSobolev s σ) : (expStripLift s r hσ u).coeff = u.coeff := by rfl

theorem norm_expStripLift_le (s r : ℝ) {σ σ' : ℝ} (hσ : σ' < σ)
    (u : AnalyticCircleSobolev s σ) :
    ‖expStripLift s r hσ u‖ ≤ expStripLiftConst s r σ σ' * ‖u‖ :=
  AnalyticCircleSobolev.norm_le_of_forall_le (u := u) fun k ↦ by
    rw [coeff_expStripLift, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (analyticWeight_le_expStripLiftConst s r hσ k) (norm_nonneg _)

theorem evalPaper_expStripLift {s r σ σ' : ℝ} (hs : 1 / 2 < s) (hr : 1 / 2 < r)
    (hσ' : 0 ≤ σ') (hσ : σ' < σ) (u : AnalyticCircleSobolev s σ) (x : ℝ) :
    evalPaper hr hσ' (expStripLift s r hσ u) x = evalPaper hs (hσ'.trans hσ.le) u x :=
  evalPaper_of_coeff_eq hr hσ' hs (hσ'.trans hσ.le) (coeff_expStripLift s r hσ u) x

theorem isOddAnalytic_expStripLift_iff (s r : ℝ) {σ σ' : ℝ} (hσ : σ' < σ)
    (u : AnalyticCircleSobolev s σ) :
    IsOddAnalytic (expStripLift s r hσ u) ↔ IsOddAnalytic u := by
  rw [isOddAnalytic_def, isOddAnalytic_def, coeff_expStripLift]

/-- Continuous linear embedding `H^{s,σ} →L[ℂ] H^{r,0}` for any `s, r : ℝ` when `0 < σ`. -/
def expToSobolevLift (s r : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    AnalyticCircleSobolev s σ →L[ℂ] AnalyticCircleSobolev r 0 := expStripLift s r hσ

@[simp] theorem coeff_expToSobolevLift (s r : ℝ) {σ : ℝ} (hσ : 0 < σ)
    (u : AnalyticCircleSobolev s σ) : (expToSobolevLift s r hσ u).coeff = u.coeff := by rfl

theorem norm_expToSobolevLift_le (s r : ℝ) {σ : ℝ} (hσ : 0 < σ)
    (u : AnalyticCircleSobolev s σ) :
    ‖expToSobolevLift s r hσ u‖ ≤ expToSobolevConst s r σ * ‖u‖ :=
  norm_expStripLift_le s r hσ u

theorem contDiff_nat_evalPaper (n : ℕ) {r σ : ℝ} (hr : 1 / 2 < r) (hσ : 0 ≤ σ)
    (u : AnalyticCircleSobolev (r + n) σ) :
    ContDiff ℝ (n : ℕ)
      (evalPaper (hr.trans_le (by linarith [Nat.cast_nonneg (α := ℝ) n])) hσ u) := by
  induction n generalizing r with
  | zero => rw [Nat.cast_zero, contDiff_zero]; exact continuous_evalPaper _ hσ u
  | succ n ih =>
    have hstep : (r + (n : ℝ)) + 1 ≤ r + ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hrn : 1 / 2 < r + (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hder_pt (x : ℝ) := hasDerivAt_evalPaper hrn hstep hσ u x
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
    refine ⟨fun x ↦ (hder_pt x).differentiableAt, by simp, ?_⟩
    rw [show deriv (evalPaper _ hσ u) =
        evalPaper (hr.trans_le (by linarith [Nat.cast_nonneg (α := ℝ) n])) hσ
          (AnalyticCircleSobolev.deriv hstep u) from funext fun x ↦ (hder_pt x).deriv]
    exact ih hr (AnalyticCircleSobolev.deriv hstep u)

/-- Every `φ₀ ∈ AnalyticCircleSobolev s σ` with `s > 1/2` and `σ > 0` evaluates to a `2π`-periodic
`C^∞` function on `ℝ`. -/
theorem contDiff_infty_evalPaper {s σ : ℝ} (hs : 1 / 2 < s) (hσ : 0 < σ)
    (φ₀ : AnalyticCircleSobolev s σ) : ContDiff ℝ ∞ (evalPaper hs hσ.le φ₀) := by
  rw [contDiff_infty]; intro n
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rw [show evalPaper hs hσ.le φ₀ =
      evalPaper (show (1 / 2 : ℝ) < 1 + (n : ℝ) by linarith) le_rfl
        (expToSobolevLift s (1 + n) hσ φ₀) from
    funext fun x ↦ (evalPaper_expStripLift hs (by linarith) le_rfl hσ φ₀ x).symm]
  exact contDiff_nat_evalPaper n (by norm_num : (1 / 2 : ℝ) < 1) le_rfl
    (expToSobolevLift s (1 + n) hσ φ₀)

/-! ### Periodic Laplacian, isometric Schrödinger propagator, and cubic nonlinearity -/

/-- Second spatial derivative `∂_{xx} : H^{r,σ} →L[ℂ] H^{t,σ}` (`t + 2 ≤ r`), multiplying the
`k`-th Fourier mode by `-k²`. -/
def laplacianAnalytic {t r σ : ℝ} (h : t + 2 ≤ r) :
    AnalyticCircleSobolev r σ →L[ℂ] AnalyticCircleSobolev t σ :=
  (AnalyticCircleSobolev.deriv (s := t) (t := t + 1) le_rfl).comp
    (AnalyticCircleSobolev.deriv (s := t + 1) (t := r) (by linarith))

@[simp]
theorem coeff_laplacianAnalytic {t r σ : ℝ} (h : t + 2 ≤ r)
    (u : AnalyticCircleSobolev r σ) (k : ℤ) :
    (laplacianAnalytic h u).coeff k = -(k : ℂ) ^ 2 * u.coeff k := by
  rw [laplacianAnalytic, ContinuousLinearMap.comp_apply, AnalyticCircleSobolev.coeff_deriv,
    AnalyticCircleSobolev.coeff_deriv]
  ring_nf; rw [Complex.I_sq]; ring

theorem norm_laplacianAnalytic_le {t r σ : ℝ} (h : t + 2 ≤ r)
    (u : AnalyticCircleSobolev r σ) : ‖laplacianAnalytic h u‖ ≤ ‖u‖ :=
  (AnalyticCircleSobolev.norm_deriv_le _ _).trans (AnalyticCircleSobolev.norm_deriv_le _ u)

theorem hasDerivAt_deriv_evalPaper {t r σ : ℝ} (ht : 1 / 2 < t) (h : t + 2 ≤ r) (hσ : 0 ≤ σ)
    (u : AnalyticCircleSobolev r σ) (x : ℝ) :
    HasDerivAt (deriv (evalPaper (ht.trans_le (by linarith)) hσ u))
      (evalPaper ht hσ (laplacianAnalytic h u) x) x := by
  have hd1 (y : ℝ) := hasDerivAt_evalPaper (show 1 / 2 < t + 1 by linarith)
    (show (t + 1) + 1 ≤ r by linarith) hσ u y
  rw [show deriv (evalPaper (ht.trans_le (by linarith)) hσ u) =
      evalPaper (show 1 / 2 < t + 1 by linarith) hσ
        (AnalyticCircleSobolev.deriv (show (t + 1) + 1 ≤ r by linarith) u) from
    funext fun y ↦ (hd1 y).deriv]
  exact hasDerivAt_evalPaper ht le_rfl hσ _ x

theorem deriv_deriv_evalPaper {t r σ : ℝ} (ht : 1 / 2 < t) (h : t + 2 ≤ r) (hσ : 0 ≤ σ)
    (u : AnalyticCircleSobolev r σ) (x : ℝ) :
    deriv (deriv (evalPaper (ht.trans_le (by linarith)) hσ u)) x =
      evalPaper ht hσ (laplacianAnalytic h u) x :=
  (hasDerivAt_deriv_evalPaper ht h hσ u x).deriv

private def analyticPhase (τ : ℝ) (k : ℤ) : ℂ :=
  Complex.exp (Complex.I * (k : ℂ) ^ 2 * (τ : ℂ) / 2)

private theorem norm_analyticPhase (τ : ℝ) (k : ℤ) : ‖analyticPhase τ k‖ = 1 := by
  rw [analyticPhase, show Complex.I * (k : ℂ) ^ 2 * (τ : ℂ) / 2 =
      (((k : ℝ) ^ 2 * τ / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

private theorem norm_exp_I_ofReal_sub_one_le' (θ : ℝ) :
    ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ ≤ |θ| := by
  have hder (r : ℝ) : HasDerivAt (fun x : ℝ ↦ Complex.exp (Complex.I * (x : ℂ)))
      (Complex.I * Complex.exp (Complex.I * (r : ℂ))) r := by
    simpa [mul_comm] using
      ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt r (hasDerivAt_id r)).const_mul Complex.I).cexp
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := θ)
    (fun r _ ↦ hder r) ((by fun_prop : Continuous _).intervalIntegrable 0 θ)
  rw [Complex.ofReal_zero, mul_zero, Complex.exp_zero] at hftc
  rw [← hftc]
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const (C := 1)
    (f := fun r : ℝ ↦ Complex.I * Complex.exp (Complex.I * (r : ℂ))) (a := 0) (b := θ)
    fun r _ ↦ by
      rw [norm_mul, Complex.norm_I, one_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]

private theorem tendsto_analyticCircleSobolev_of_tendsto_coeff {α : Type*} {l : Filter α}
    {r σ : ℝ} {f : α → AnalyticCircleSobolev r σ} {u : AnalyticCircleSobolev r σ}
    {bound : ℤ → ℝ} (hbound : Summable bound)
    (hcoeff : ∀ k : ℤ, Tendsto (fun a ↦ (f a).coeff k) l (𝓝 (u.coeff k)))
    (hle : ∀ᶠ a in l, ∀ k : ℤ,
      (analyticWeight r σ k * ‖(f a).coeff k - u.coeff k‖) ^ 2 ≤ bound k) :
    Tendsto f l (𝓝 u) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hterm (k : ℤ) :
      Tendsto (fun a ↦ (analyticWeight r σ k * ‖(f a).coeff k - u.coeff k‖) ^ 2) l (𝓝 0) := by
    simpa using (((by simpa only [sub_self, norm_zero] using
      ((hcoeff k).sub_const (u.coeff k)).norm :
        Tendsto (fun a ↦ ‖(f a).coeff k - u.coeff k‖) l (𝓝 0))).const_mul
          (analyticWeight r σ k)).pow 2
  have htsum : Tendsto
      (fun a ↦ ∑' k : ℤ, (analyticWeight r σ k * ‖(f a).coeff k - u.coeff k‖) ^ 2) l (𝓝 0) := by
    simpa only [tsum_zero] using tendsto_tsum_of_dominated_convergence hbound hterm
      (hle.mono fun a ha k ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact ha k)
  have hsq : Tendsto (fun a ↦ ‖f a - u‖ ^ 2) l (𝓝 0) := htsum.congr fun a ↦ by
    simpa only [AnalyticCircleSobolev.coeff_sub, Pi.sub_apply] using
      (AnalyticCircleSobolev.hasSum_sq_weight_mul_norm_coeff (f a - u)).tsum_eq
  simpa only [Function.comp_def, Real.sqrt_zero, fun a ↦ Real.sqrt_sq (norm_nonneg (f a - u))]
    using (Real.continuous_sqrt.continuousAt (x := 0)).tendsto.comp hsq

/-- Isometric free Schrödinger propagator `e^{-(i/2) τ ∂_{xx}}` on `AnalyticCircleSobolev r σ`,
multiplying the `k`-th Fourier coefficient by `exp(i k² τ / 2)`. -/
def analyticSchrodinger {r σ : ℝ} (τ : ℝ) :
    AnalyticCircleSobolev r σ →L[ℂ] AnalyticCircleSobolev r σ :=
  LinearMap.mkContinuous
    { toFun u := ⟨fun k ↦ analyticPhase τ k * u.coeff k,
        AnalyticCircleSobolev.memℓp_of_forall_le (C := 1) (u := u) fun k ↦ by
          rw [norm_mul, norm_analyticPhase, one_mul, one_mul]⟩
      map_add' _ _ := by ext k; simp [mul_add]
      map_smul' _ _ := by ext k; simp [mul_left_comm] }
    1 fun u ↦ AnalyticCircleSobolev.norm_le_of_forall_le fun k ↦ by
      dsimp; rw [norm_mul, norm_analyticPhase, one_mul, one_mul]

@[simp]
theorem coeff_analyticSchrodinger {r σ : ℝ} (τ : ℝ) (u : AnalyticCircleSobolev r σ) (k : ℤ) :
    (analyticSchrodinger τ u).coeff k =
      Complex.exp (Complex.I * (k : ℂ) ^ 2 * (τ : ℂ) / 2) * u.coeff k := by rfl

@[simp]
theorem norm_analyticSchrodinger {r σ : ℝ} (τ : ℝ) (u : AnalyticCircleSobolev r σ) :
    ‖analyticSchrodinger τ u‖ = ‖u‖ := by
  have hsq : ‖analyticSchrodinger τ u‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [← (AnalyticCircleSobolev.hasSum_sq_weight_mul_norm_coeff (analyticSchrodinger τ u)).tsum_eq,
      ← (AnalyticCircleSobolev.hasSum_sq_weight_mul_norm_coeff u).tsum_eq]
    exact tsum_congr fun k ↦ by
      rw [coeff_analyticSchrodinger, norm_mul, ← analyticPhase, norm_analyticPhase, one_mul]
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 hsq

@[simp]
theorem analyticSchrodinger_zero {r σ : ℝ} :
    (analyticSchrodinger 0 : AnalyticCircleSobolev r σ →L[ℂ] AnalyticCircleSobolev r σ) =
      ContinuousLinearMap.id ℂ _ := by ext u k; simp

theorem analyticSchrodinger_add {r σ : ℝ} (τ₁ τ₂ : ℝ) (u : AnalyticCircleSobolev r σ) :
    analyticSchrodinger (τ₁ + τ₂) u = analyticSchrodinger τ₁ (analyticSchrodinger τ₂ u) := by
  ext k; simp only [coeff_analyticSchrodinger, ← mul_assoc, ← Complex.exp_add]
  congr 2; push_cast; ring

@[simp]
theorem inclusion_analyticSchrodinger {t r σ' σ : ℝ} (hr : t ≤ r) (hσ : σ' ≤ σ)
    (τ : ℝ) (u : AnalyticCircleSobolev r σ) :
    AnalyticCircleSobolev.inclusion hr hσ (analyticSchrodinger τ u) =
      analyticSchrodinger τ (AnalyticCircleSobolev.inclusion hr hσ u) := by ext k; simp

theorem isOddAnalytic_analyticSchrodinger {r σ : ℝ} (τ : ℝ) {u : AnalyticCircleSobolev r σ}
    (hu : IsOddAnalytic u) : IsOddAnalytic (analyticSchrodinger τ u) := by
  rw [isOddAnalytic_def] at hu ⊢
  intro k; simp only [coeff_analyticSchrodinger, Int.cast_neg, neg_sq, hu k, mul_neg]

theorem toCircleSobolev_analyticSchrodinger {r σ : ℝ} (hσ : 0 ≤ σ) (τ : ℝ)
    (u : AnalyticCircleSobolev r σ) :
    AnalyticCircleSobolev.toCircleSobolev hσ (analyticSchrodinger τ u) =
      TauCeti.PDE.circleSchrodinger (-1) τ (AnalyticCircleSobolev.toCircleSobolev hσ u) := by
  ext k; simp only [AnalyticCircleSobolev.coeff_toCircleSobolev, coeff_analyticSchrodinger,
    TauCeti.PDE.coeff_circleSchrodinger]; congr 2; push_cast; ring

theorem toCircleSobolev_analyticSchrodinger_neg {r σ : ℝ} (hσ : 0 ≤ σ) (τ : ℝ)
    (u : AnalyticCircleSobolev r σ) :
    AnalyticCircleSobolev.toCircleSobolev hσ (analyticSchrodinger (-τ) u) =
      TauCeti.PDE.circleSchrodinger 1 τ (AnalyticCircleSobolev.toCircleSobolev hσ u) := by
  ext k; simp only [AnalyticCircleSobolev.coeff_toCircleSobolev, coeff_analyticSchrodinger,
    TauCeti.PDE.coeff_circleSchrodinger]; congr 2; push_cast; ring

theorem continuous_analyticSchrodinger_apply {r σ : ℝ} (u : AnalyticCircleSobolev r σ) :
    Continuous fun τ : ℝ ↦ analyticSchrodinger τ u := by
  rw [continuous_iff_continuousAt]; intro τ₀
  refine tendsto_analyticCircleSobolev_of_tendsto_coeff
    (bound := fun k ↦ 4 * (analyticWeight r σ k * ‖u.coeff k‖) ^ 2)
    ((AnalyticCircleSobolev.hasSum_sq_weight_mul_norm_coeff u).summable.mul_left 4)
    (fun k ↦ by
      simp only [coeff_analyticSchrodinger]
      exact (by fun_prop : Continuous _).continuousAt)
    (Eventually.of_forall fun τ k ↦ ?_)
  rw [coeff_analyticSchrodinger, coeff_analyticSchrodinger, ← analyticPhase, ← analyticPhase,
    ← sub_mul, norm_mul]
  have hdiff : ‖analyticPhase τ k - analyticPhase τ₀ k‖ ≤ 2 :=
    (norm_sub_le _ _).trans_eq (by rw [norm_analyticPhase, norm_analyticPhase]; norm_num)
  have hle : analyticWeight r σ k * (‖analyticPhase τ k - analyticPhase τ₀ k‖ * ‖u.coeff k‖) ≤
      2 * (analyticWeight r σ k * ‖u.coeff k‖) := by
    nlinarith [mul_nonneg (analyticWeight_nonneg r σ k) (norm_nonneg (u.coeff k))]
  exact (pow_le_pow_left₀ (mul_nonneg (analyticWeight_nonneg r σ k) (by positivity)) hle 2).trans_eq
    (by ring)

theorem continuous_analyticSchrodinger_uncurry {r σ : ℝ} :
    Continuous fun p : ℝ × AnalyticCircleSobolev r σ ↦ analyticSchrodinger p.1 p.2 := by
  rw [Metric.continuous_iff]; intro ⟨τ₀, u₀⟩ δ hδ
  obtain ⟨η, hη, hcont⟩ := Metric.continuousAt_iff.1
    (continuous_analyticSchrodinger_apply u₀).continuousAt (δ / 2) (half_pos hδ)
  refine ⟨min η (δ / 2), lt_min hη (half_pos hδ), fun ⟨τ, u⟩ h ↦ ?_⟩
  rw [Prod.dist_eq, max_lt_iff] at h
  have h1 : dist (analyticSchrodinger τ u) (analyticSchrodinger τ u₀) < δ / 2 := by
    rw [dist_eq_norm, ← map_sub, norm_analyticSchrodinger, ← dist_eq_norm]
    exact h.2.trans_le (min_le_right _ _)
  exact (dist_triangle _ (analyticSchrodinger τ u₀) _).trans_lt
    (by linarith [hcont (h.1.trans_le (min_le_left _ _))])

/-- Infinitesimal generator of `analyticSchrodinger` from `H^{r,σ}` into `H^{t,σ}` (`t + 2 ≤ r`):
`d/dτ (e^{-(i/2) τ ∂_{xx}} u) = -(i/2) ∂_{xx} (e^{-(i/2) τ ∂_{xx}} u)`. -/
theorem hasDerivAt_inclusion_analyticSchrodinger {t r σ : ℝ} (h : t + 2 ≤ r) (τ : ℝ)
    (u : AnalyticCircleSobolev r σ) :
    HasDerivAt
      (fun s : ℝ ↦ AnalyticCircleSobolev.inclusion (by linarith : t ≤ r) le_rfl
        (analyticSchrodinger s u))
      (-(Complex.I / 2) • laplacianAnalytic h (analyticSchrodinger τ u)) τ := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  set b := analyticSchrodinger τ u
  have hcoeff_rhs (k : ℤ) :
      ((-(Complex.I / 2)) • laplacianAnalytic h b).coeff k =
        (Complex.I * (k : ℂ) ^ 2 / 2) * b.coeff k := by
    rw [AnalyticCircleSobolev.coeff_smul, Pi.smul_apply, coeff_laplacianAnalytic, smul_eq_mul]; ring
  have hslope_coeff (δ : ℝ) (k : ℤ) :
      (δ⁻¹ • (AnalyticCircleSobolev.inclusion (by linarith : t ≤ r) le_rfl
          (analyticSchrodinger (τ + δ) u) -
        AnalyticCircleSobolev.inclusion (by linarith : t ≤ r) le_rfl
          (analyticSchrodinger τ u))).coeff k =
        ((δ : ℂ)⁻¹ * (analyticPhase δ k - 1)) * b.coeff k := by
    rw [show τ + δ = δ + τ by ring, analyticSchrodinger_add δ τ u,
      AnalyticCircleSobolev.coeff_real_smul, Pi.smul_apply, AnalyticCircleSobolev.coeff_sub,
      Pi.sub_apply, AnalyticCircleSobolev.coeff_inclusion, AnalyticCircleSobolev.coeff_inclusion,
      Complex.real_smul, Complex.ofReal_inv, coeff_analyticSchrodinger, ← analyticPhase]
    ring
  refine tendsto_analyticCircleSobolev_of_tendsto_coeff
    (bound := fun k ↦ (analyticWeight r σ k * ‖u.coeff k‖) ^ 2)
    (AnalyticCircleSobolev.hasSum_sq_weight_mul_norm_coeff u).summable (fun k ↦ ?_) ?_
  · rw [show (fun δ : ℝ ↦ (δ⁻¹ • (AnalyticCircleSobolev.inclusion (by linarith : t ≤ r) le_rfl
          (analyticSchrodinger (τ + δ) u) -
        AnalyticCircleSobolev.inclusion (by linarith : t ≤ r) le_rfl
          (analyticSchrodinger τ u))).coeff k) =
        fun δ : ℝ ↦ ((δ : ℂ)⁻¹ * (analyticPhase δ k - 1)) * b.coeff k from
          funext fun δ ↦ hslope_coeff δ k, hcoeff_rhs k]
    set c : ℂ := Complex.I * (k : ℂ) ^ 2 / 2
    have hder : HasDerivAt (fun s : ℝ ↦ analyticPhase s k) c 0 := by
      convert ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_id 0)).const_mul
        c).cexp using 1
      · ext s; simp only [analyticPhase, c, Function.comp_apply, Complex.ofRealCLM_apply, id_eq]
        ring_nf
      · simp [c]
    exact (by simpa [zero_add, Complex.real_smul, Complex.ofReal_inv, analyticPhase] using
      hasDerivAt_iff_tendsto_slope_zero.1 hder :
        Tendsto (fun δ : ℝ ↦ (δ : ℂ)⁻¹ * (analyticPhase δ k - 1)) (𝓝[≠] 0) (𝓝 c)).mul_const _
  · filter_upwards [self_mem_nhdsWithin] with δ (hδ : δ ≠ 0) k
    rw [hslope_coeff, hcoeff_rhs k, ← sub_mul, norm_mul,
      show ‖b.coeff k‖ = ‖u.coeff k‖ by
        rw [coeff_analyticSchrodinger, ← analyticPhase, norm_mul, norm_analyticPhase, one_mul]]
    have h1 : ‖(δ : ℂ)⁻¹ * (analyticPhase δ k - 1)‖ ≤ (k : ℝ) ^ 2 / 2 := by
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs]
      have hexp := norm_exp_I_ofReal_sub_one_le' ((k : ℝ) ^ 2 * δ / 2)
      rw [show Complex.I * (((k : ℝ) ^ 2 * δ / 2 : ℝ) : ℂ) =
          Complex.I * (k : ℂ) ^ 2 * (δ : ℂ) / 2 by push_cast; ring] at hexp
      dsimp only [analyticPhase]
      calc |δ|⁻¹ * ‖Complex.exp (Complex.I * (k : ℂ) ^ 2 * (δ : ℂ) / 2) - 1‖
          ≤ |δ|⁻¹ * |(k : ℝ) ^ 2 * δ / 2| := by gcongr
        _ = (k : ℝ) ^ 2 / 2 := by
            rw [abs_div, abs_mul, abs_sq, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            field_simp [abs_ne_zero.mpr hδ]
    have h2 : ‖Complex.I * (k : ℂ) ^ 2 / 2‖ = (k : ℝ) ^ 2 / 2 := by
      rw [norm_div, norm_mul, Complex.norm_I, one_mul, norm_pow, Complex.norm_intCast, sq_abs,
        Complex.norm_ofNat]
    have hdiff : ‖(δ : ℂ)⁻¹ * (analyticPhase δ k - 1) - Complex.I * (k : ℂ) ^ 2 / 2‖ ≤
        (k : ℝ) ^ 2 := (norm_sub_le _ _).trans (by linarith)
    have hw0 := analyticWeight_nonneg t σ k
    have hw : analyticWeight t σ k * (k : ℝ) ^ 2 ≤ analyticWeight r σ k := by
      have hk2 : (k : ℝ) ^ 2 ≤ analyticWeight 2 0 k := by
        rw [analyticWeight_def, zero_mul, Real.exp_zero, mul_one, Real.rpow_two, ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_le_modeBracket k) 2
      have hadd := analyticWeight_add t 2 σ 0 k
      rw [add_zero] at hadd
      calc analyticWeight t σ k * (k : ℝ) ^ 2
          ≤ analyticWeight t σ k * analyticWeight 2 0 k := mul_le_mul_of_nonneg_left hk2 hw0
        _ = analyticWeight (t + 2) σ k := hadd.symm
        _ ≤ analyticWeight r σ k := analyticWeight_le_analyticWeight h le_rfl k
    exact pow_le_pow_left₀ (mul_nonneg hw0 (by positivity))
      ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hdiff (norm_nonneg _)) hw0).trans
        (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hw (norm_nonneg _))) 2

/-- Product rule for `s ↦ inclusion (analyticSchrodinger (sgn * s) (w s))` along a differentiable
curve `w : ℝ → AnalyticCircleSobolev r σ`. -/
theorem hasDerivAt_inclusion_analyticSchrodinger_comp {t r σ : ℝ} (h : t + 2 ≤ r) (sgn : ℝ)
    {w : ℝ → AnalyticCircleSobolev r σ} {w' : AnalyticCircleSobolev r σ} {τ : ℝ}
    (hw : HasDerivAt w w' τ) :
    HasDerivAt
      (fun s : ℝ ↦ AnalyticCircleSobolev.inclusion (by linarith : t ≤ r) le_rfl
        (analyticSchrodinger (sgn * s) (w s)))
      (AnalyticCircleSobolev.inclusion (by linarith : t ≤ r) le_rfl
          (analyticSchrodinger (sgn * τ) w') +
        (-(Complex.I / 2) * (sgn : ℂ)) •
          laplacianAnalytic h (analyticSchrodinger (sgn * τ) (w τ)))
      τ := by
  let inc := AnalyticCircleSobolev.inclusion (t := t) (s := r) (τ := σ) (σ := σ) (by linarith)
    le_rfl
  have htime : Tendsto (fun δ : ℝ ↦ sgn * (τ + δ)) (𝓝 0) (𝓝 (sgn * τ)) := by
    have h0 : Tendsto (fun δ : ℝ ↦ sgn * (τ + δ)) (𝓝 0) (𝓝 (sgn * (τ + 0))) :=
      (tendsto_const_nhds.add tendsto_id).const_mul sgn
    simpa only [add_zero] using h0
  have h1 : Tendsto (fun δ : ℝ ↦
      analyticSchrodinger (sgn * (τ + δ)) (δ⁻¹ • (w (τ + δ) - w τ)))
      (𝓝[≠] 0) (𝓝 (analyticSchrodinger (sgn * τ) w')) :=
    (continuous_analyticSchrodinger_uncurry.continuousAt.tendsto).comp
      ((htime.mono_left nhdsWithin_le_nhds).prodMk_nhds
        (by simpa [slope_def_module] using hasDerivAt_iff_tendsto_slope_zero.1 hw))
  have h1i := (inc.continuous.continuousAt.tendsto).comp h1
  have h2 := hasDerivAt_iff_tendsto_slope_zero.1
    ((hasDerivAt_inclusion_analyticSchrodinger h (sgn * τ) (w τ)).scomp τ
      (by simpa using (hasDerivAt_id τ).const_mul sgn))
  have hlim : inc (analyticSchrodinger (sgn * τ) w') +
      sgn • -(Complex.I / 2) • laplacianAnalytic h (analyticSchrodinger (sgn * τ) (w τ)) =
      inc (analyticSchrodinger (sgn * τ) w') +
        (-(Complex.I / 2) * (sgn : ℂ)) •
          laplacianAnalytic h (analyticSchrodinger (sgn * τ) (w τ)) := by
    ext k
    simp only [AnalyticCircleSobolev.coeff_add, Pi.add_apply, AnalyticCircleSobolev.coeff_smul,
      Pi.smul_apply, AnalyticCircleSobolev.coeff_real_smul, Complex.real_smul, smul_eq_mul]
    ring
  rw [hasDerivAt_iff_tendsto_slope_zero, ← hlim]
  refine (h1i.add h2).congr' (Eventually.of_forall fun δ ↦ ?_)
  ext k
  simp only [Function.comp_apply, AnalyticCircleSobolev.coeff_add, Pi.add_apply,
    AnalyticCircleSobolev.coeff_sub, Pi.sub_apply, AnalyticCircleSobolev.coeff_real_smul,
    Pi.smul_apply, Complex.real_smul, AnalyticCircleSobolev.coeff_inclusion,
    coeff_analyticSchrodinger, inc]
  push_cast; ring

/-- Paper-normalized cubic nonlinearity `(2π)⁻¹ u (ū u)` on `AnalyticCircleSobolev r σ`
(`r > 1/2`, `σ ≥ 0`), representing `|φ|² φ` under `evalPaper`. -/
def analyticCubic {r σ : ℝ} (hr : 1 / 2 < r) (hσ : 0 ≤ σ)
    (u : AnalyticCircleSobolev r σ) : AnalyticCircleSobolev r σ :=
  (2 * Real.pi)⁻¹ •
    mulAnalytic hr (by linarith) le_rfl hσ u
      (mulAnalytic hr (by linarith) le_rfl hσ (conjAnalytic u) u)

theorem analyticCubic_def {r σ : ℝ} (hr : 1 / 2 < r) (hσ : 0 ≤ σ)
    (u : AnalyticCircleSobolev r σ) :
    analyticCubic hr hσ u =
      (2 * Real.pi)⁻¹ •
        mulAnalytic hr (by linarith) le_rfl hσ u
          (mulAnalytic hr (by linarith) le_rfl hσ (conjAnalytic u) u) := by rfl

@[simp] theorem evalPaper_analyticCubic {r σ : ℝ} (hr : 1 / 2 < r) (hσ : 0 ≤ σ)
    (u : AnalyticCircleSobolev r σ) (x : ℝ) :
    evalPaper hr hσ (analyticCubic hr hσ u) x =
      ((‖evalPaper hr hσ u x‖ ^ 2 : ℝ) : ℂ) * evalPaper hr hσ u x := by
  have hpi : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.two_pi_pos.ne'
  have hsq : (Real.sqrt (2 * Real.pi) : ℂ) ^ 2 = ((2 * Real.pi : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt Real.two_pi_pos.le]
  set z := evalPaper hr hσ u x
  have hconj : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [analyticCubic_def, evalPaper_real_smul, evalPaper_mulAnalytic hr le_rfl hσ,
    evalPaper_mulAnalytic hr le_rfl hσ, evalPaper_conjAnalytic]
  change (((2 * Real.pi)⁻¹ : ℝ) : ℂ) *
    ((Real.sqrt (2 * Real.pi) : ℂ) * (z * ((Real.sqrt (2 * Real.pi) : ℂ) * (star z * z)))) = _
  rw [hconj, Complex.ofReal_inv]
  calc ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ((Real.sqrt (2 * Real.pi) : ℂ) *
          (z * ((Real.sqrt (2 * Real.pi) : ℂ) * ((‖z‖ ^ 2 : ℝ) : ℂ))))
      = ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (Real.sqrt (2 * Real.pi) : ℂ) ^ 2 *
          (((‖z‖ ^ 2 : ℝ) : ℂ) * z) := by ring
    _ = ((‖z‖ ^ 2 : ℝ) : ℂ) * z := by rw [hsq, inv_mul_cancel₀ hpi, one_mul]

theorem inclusion_analyticCubic {t r σ' σ : ℝ} (ht : 1 / 2 < t) (hrs : t ≤ r)
    (hσ' : 0 ≤ σ') (hσσ' : σ' ≤ σ) (u : AnalyticCircleSobolev r σ) :
    AnalyticCircleSobolev.inclusion hrs hσσ'
        (analyticCubic (ht.trans_le hrs) (hσ'.trans hσσ') u) =
      analyticCubic ht hσ' (AnalyticCircleSobolev.inclusion hrs hσσ' u) := by
  apply evalPaper_injective ht hσ'; ext x
  rw [evalPaper_inclusion, evalPaper_analyticCubic, evalPaper_analyticCubic, evalPaper_inclusion]

theorem isOddAnalytic_analyticCubic {r σ : ℝ} (hr : 1 / 2 < r) (hσ : 0 ≤ σ)
    {u : AnalyticCircleSobolev r σ} (hu : IsOddAnalytic u) :
    IsOddAnalytic (analyticCubic hr hσ u) := by
  rw [isOddAnalytic_iff_evalPaper_neg hr hσ] at hu ⊢
  intro x; rw [evalPaper_analyticCubic, evalPaper_analyticCubic, hu x, norm_neg, mul_neg]

theorem toCircleSobolev_analyticCubic {r σ : ℝ} (hr : 1 / 2 < r) (hσ : 0 ≤ σ)
    (u : AnalyticCircleSobolev r σ) :
    AnalyticCircleSobolev.toCircleSobolev hσ (analyticCubic hr hσ u) =
      (2 * Real.pi)⁻¹ •
        @TauCeti.PDE.circleCubic r ⟨hr⟩ (AnalyticCircleSobolev.toCircleSobolev hσ u) := by
  have _ : Fact (0 < 2 * Real.pi) := fact_two_pi_pos
  have _ : Fact (1 / 2 < r) := ⟨hr⟩
  have hrt : (Real.sqrt (2 * Real.pi) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 Real.two_pi_pos).ne'
  apply CircleSobolev.toContinuousMap_injective (2 * Real.pi) hr; ext θ
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective θ
  have hev (w : AnalyticCircleSobolev r σ) :
      CircleSobolev.toContinuousMap (2 * Real.pi) hr
          (AnalyticCircleSobolev.toCircleSobolev hσ w) (x : AddCircle (2 * Real.pi)) =
        (Real.sqrt (2 * Real.pi) : ℂ) * evalPaper hr hσ w x := by
    rw [evalPaper_def, evalAnalytic_def, ← mul_assoc, mul_inv_cancel₀ hrt, one_mul]
  rw [hev (analyticCubic hr hσ u), evalPaper_analyticCubic, ← Complex.coe_smul, map_smul,
    ContinuousMap.smul_apply, TauCeti.PDE.toContinuousMap_circleCubic_apply, hev u, smul_eq_mul,
    norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
    Real.sq_sqrt Real.two_pi_pos.le]
  push_cast; field_simp [Real.two_pi_pos.ne']

theorem norm_analyticCubic_le {r σ : ℝ} (hr : 1 / 2 < r) (hσ : 0 ≤ σ)
    (u : AnalyticCircleSobolev r σ) :
    ‖analyticCubic hr hσ u‖ ≤ (2 * Real.pi)⁻¹ * mulAnalyticConst r r ^ 2 * ‖u‖ ^ 3 := by
  have hm0 : 0 ≤ mulAnalyticConst r r := (mulAnalyticConst_pos r hr).le
  rw [analyticCubic_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 Real.two_pi_pos.le)]
  have h1 := norm_mulAnalytic_le hr (by linarith) le_rfl hσ u
    (mulAnalytic hr (by linarith) le_rfl hσ (conjAnalytic u) u)
  have h2 := norm_mulAnalytic_le hr (by linarith) le_rfl hσ (conjAnalytic u) u
  rw [norm_conjAnalytic] at h2
  have hprod := (h1.trans (mul_le_mul_of_nonneg_left h2 (mul_nonneg hm0 (norm_nonneg u)))).trans_eq
    (by ring : mulAnalyticConst r r * ‖u‖ * (mulAnalyticConst r r * ‖u‖ * ‖u‖) =
      mulAnalyticConst r r ^ 2 * ‖u‖ ^ 3)
  exact (mul_le_mul_of_nonneg_left hprod (inv_nonneg.2 Real.two_pi_pos.le)).trans_eq (by ring)

theorem norm_analyticCubic_sub_le {r σ : ℝ} (hr : 1 / 2 < r) (hσ : 0 ≤ σ)
    (u v : AnalyticCircleSobolev r σ) :
    ‖analyticCubic hr hσ u - analyticCubic hr hσ v‖ ≤
      (2 * Real.pi)⁻¹ * mulAnalyticConst r r ^ 2 *
        (‖u‖ ^ 2 + ‖u‖ * ‖v‖ + ‖v‖ ^ 2) * ‖u - v‖ := by
  let M := mulAnalytic hr (by linarith) le_rfl hσ
  have hm0 : 0 ≤ mulAnalyticConst r r := (mulAnalyticConst_pos r hr).le
  have hsplit : M u (M (conjAnalytic u) u) - M v (M (conjAnalytic v) v) =
      M (u - v) (M (conjAnalytic u) u) +
        M v (M (conjAnalytic (u - v)) u + M (conjAnalytic v) (u - v)) := by
    simp only [map_sub, sub_apply, map_add]; abel
  have ht1 : ‖M (u - v) (M (conjAnalytic u) u)‖ ≤
      mulAnalyticConst r r ^ 2 * ‖u‖ ^ 2 * ‖u - v‖ := by
    have ha := norm_mulAnalytic_le hr (by linarith) le_rfl hσ (u - v) (M (conjAnalytic u) u)
    have hb := norm_mulAnalytic_le hr (by linarith) le_rfl hσ (conjAnalytic u) u
    rw [norm_conjAnalytic] at hb
    exact (ha.trans (mul_le_mul_of_nonneg_left hb (mul_nonneg hm0 (norm_nonneg _)))).trans_eq
      (by ring)
  have ht2 : ‖M v (M (conjAnalytic (u - v)) u + M (conjAnalytic v) (u - v))‖ ≤
      mulAnalyticConst r r ^ 2 * (‖u‖ * ‖v‖ + ‖v‖ ^ 2) * ‖u - v‖ := by
    have ha := norm_mulAnalytic_le hr (by linarith) le_rfl hσ v
      (M (conjAnalytic (u - v)) u + M (conjAnalytic v) (u - v))
    have hb1 := norm_mulAnalytic_le hr (by linarith) le_rfl hσ (conjAnalytic (u - v)) u
    have hb2 := norm_mulAnalytic_le hr (by linarith) le_rfl hσ (conjAnalytic v) (u - v)
    rw [norm_conjAnalytic] at hb1 hb2
    have hsum : ‖M (conjAnalytic (u - v)) u + M (conjAnalytic v) (u - v)‖ ≤
        mulAnalyticConst r r * (‖u‖ + ‖v‖) * ‖u - v‖ := by
      have hadd := add_le_add hb1 hb2
      have heq : mulAnalyticConst r r * ‖u - v‖ * ‖u‖ + mulAnalyticConst r r * ‖v‖ * ‖u - v‖ =
          mulAnalyticConst r r * (‖u‖ + ‖v‖) * ‖u - v‖ := by ring
      exact (norm_add_le _ _).trans (hadd.trans_eq heq)
    exact (ha.trans (mul_le_mul_of_nonneg_left hsum (mul_nonneg hm0 (norm_nonneg v)))).trans_eq
      (by ring)
  rw [analyticCubic_def, analyticCubic_def, ← smul_sub, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.2 Real.two_pi_pos.le)]
  change (2 * Real.pi)⁻¹ * ‖M u (M (conjAnalytic u) u) - M v (M (conjAnalytic v) v)‖ ≤ _
  rw [hsplit]
  have hpi0 : 0 ≤ (2 * Real.pi)⁻¹ := inv_nonneg.2 Real.two_pi_pos.le
  have htri : ‖M (u - v) (M (conjAnalytic u) u) +
      M v (M (conjAnalytic (u - v)) u + M (conjAnalytic v) (u - v))‖ ≤
      mulAnalyticConst r r ^ 2 * (‖u‖ ^ 2 + ‖u‖ * ‖v‖ + ‖v‖ ^ 2) * ‖u - v‖ :=
    (norm_add_le _ _).trans ((add_le_add ht1 ht2).trans_eq (by ring))
  exact (mul_le_mul_of_nonneg_left htri hpi0).trans_eq (by ring)

theorem continuous_analyticCubic {r σ : ℝ} (hr : 1 / 2 < r) (hσ : 0 ≤ σ) :
    Continuous (analyticCubic hr hσ) := by
  have hm := (mulAnalytic hr (by linarith) le_rfl hσ).isBoundedBilinearMap.continuous
  exact (hm.comp (continuous_id.prodMk
    (hm.comp (conjAnalytic.continuous.prodMk continuous_id)))).const_smul (2 * Real.pi)⁻¹

end Papers.arxiv_0802_2211

end
