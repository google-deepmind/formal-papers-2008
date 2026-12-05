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

public import Papers.arxiv_0802_2211.AnalyticNLS
public import Papers.arxiv_0802_2211.KleinGordonNormalFormTheorem

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# NLS Lattice Dispersion, Grid Embedding, and Approximate Solution Residuals

This module formalizes the Section 4 bridge connecting the periodic cubic NLS flow to the
Klein–Gordon Birkhoff normal form on `PhaseSpace N s σ`, under standard Lean axioms:

1. **Dispersion Taylor & spectral-gap bounds**:
   `abs_modeFreq_sub_nlsQuad_le` (`ω_k = 1 + (a/2)(k μ)² + O((a²/8 + a/24) μ⁴ [k]⁴)`),
   the spectral-gap lower bound `spectralGapConst_mul_rpow_le_freqShift`, and the mixed-norm
   operator bound `norm_phaseCast_hamiltonianVectorField_hamH0Rescaled_sub_hamHNLS0_le` for
   `H₀^{res} - H_{NLS,0}`.
2. **Continuous linear grid embedder `gridEmbed` and aliasing bound**:
   `gridEmbed N hr hσ : AnalyticCircleSobolev r σ →L[ℝ] PhaseSpace N r σ` sending `u` to
   `(Re(evalPaper u (μ j)), Im(evalPaper u (μ j)))`, commuting with `harmonicFlow`, `phaseCast`,
   `I • ·`, and `IsOddAnalytic → IsSkewSymmetric`, together with zero-error Laplacian matching on
   bandlimited modes `cutoffModes N` and `O(a μ⁴ ‖u‖_{s+4,σ})` aliasing error on `tailModes N`.
3. **NLS lattice ansatz `(2.15)`/`(4.4)` and differential equation `(4.9)`**:
   `nlsZApprox`, `nlsPsiApprox`, exact cubic matching `hamiltonianVectorField_hamZ0_gridEmbed`,
   and the exact differential equation `hasDerivAt_nlsPsiApprox` for `ψ^a(t)` with `O(a μ⁵)`
   dispersion residual `nlsDispErr`.

## Source correspondence

* Equations `(2.17)` and `(4.1)`–`(4.9)` of `arXiv:0802.2211v1`.

## Implementation notes

* Using `ψ_j(μ gridEmbed u) = (μ / √2) evalPaper u (μ j)` and
  `-i ∂_τ φ = -(1/2) ∂_{xx} φ + γ |φ|² φ` reconciles all factors of `2` and `√2` in `(2.13)`,
  `(3.70)`, `(4.1)`, `(4.4)`, `(4.6)`–`(4.7)`. See `README.md` (`## Formalization Notes`).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped Real

namespace Papers.arxiv_0802_2211

section DispersionAndSpectralGap

/-- Explicit dispersion Taylor remainder constant `a² / 8 + a / 24` in `(4.2)`. -/
def dispersionRemConst (a : ℝ) : ℝ := a ^ 2 / 8 + a / 24

lemma dispersionRemConst_def (a : ℝ) :
    dispersionRemConst a = a ^ 2 / 8 + a / 24 := by rfl

lemma dispersionRemConst_nonneg {a : ℝ} (ha : 0 ≤ a) : 0 ≤ dispersionRemConst a := by
  dsimp [dispersionRemConst]; positivity

private lemma abs_sin_sq_sub_sq_le (x : ℝ) : |Real.sin x ^ 2 - x ^ 2| ≤ x ^ 4 / 3 := by
  set y : ℝ := |x|
  have hy0 : 0 ≤ y := abs_nonneg x
  have hy_sq : y ^ 2 = x ^ 2 := sq_abs x
  have hsin_sq : Real.sin x ^ 2 = Real.sin y ^ 2 := by
    dsimp [y]; rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]
    · rw [abs_of_nonpos hx, Real.sin_neg, neg_sq]
  have hsin_nn : Real.sin y ^ 2 ≤ y ^ 2 := by
    have hab : |Real.sin y| ≤ |y| := Real.abs_sin_le_abs
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hab 2
  have hx4 : x ^ 4 = y ^ 4 := by
    calc x ^ 4 = (x ^ 2) ^ 2 := by ring
      _ = (y ^ 2) ^ 2 := by rw [hy_sq]
      _ = y ^ 4 := by ring
  rw [hsin_sq, ← hy_sq, abs_of_nonpos (sub_nonpos.mpr hsin_nn), neg_sub, hx4]
  rcases le_or_gt (y ^ 2) 6 with hy6 | hy6
  · have hcube : y - y ^ 3 / 6 ≤ Real.sin y := Real.sin_ge_sub_cube hy0
    have hlow_nn : 0 ≤ y - y ^ 3 / 6 := by
      have : 0 ≤ y * (6 - y ^ 2) := mul_nonneg hy0 (by linarith)
      linarith
    have hsq : (y - y ^ 3 / 6) ^ 2 ≤ Real.sin y ^ 2 := pow_le_pow_left₀ hlow_nn hcube 2
    have hy4 : y ^ 4 / 3 - y ^ 6 / 36 ≤ y ^ 4 / 3 := by
      have : 0 ≤ y ^ 6 / 36 := by positivity
      linarith
    linarith [show (y - y ^ 3 / 6) ^ 2 = y ^ 2 - y ^ 4 / 3 + y ^ 6 / 36 by ring]
  · have hsq_le : y ^ 2 ≤ y ^ 4 / 3 := by nlinarith
    have : 0 ≤ Real.sin y ^ 2 := sq_nonneg _
    linarith

/-- Dispersion Taylor estimate `(4.2)`:
`|ω_k - (1 + (a / 2) (k μ)²)| ≤ (a² / 8 + a / 24) (μ [k])⁴` for all `N : ℕ`, `a ≥ 0`, `k : ℤ`. -/
theorem abs_modeFreq_sub_nlsQuad_le (N : ℕ) {a : ℝ} (ha : 0 ≤ a) (k : ℤ) :
    |modeFreq N a k - (1 + (a / 2) * ((k : ℝ) * latticeSpacing N) ^ 2)| ≤
      dispersionRemConst a * (latticeSpacing N * modeBracket k) ^ 4 := by
  set x : ℝ := (k : ℝ) * Real.pi / (2 * (N : ℝ) + 2)
  have hx_eq : 2 * x = (k : ℝ) * latticeSpacing N := by
    rw [latticeSpacing_def]; dsimp [x]; field_simp
  set u : ℝ := 4 * a * Real.sin x ^ 2
  have hu0 : 0 ≤ u := by dsimp [u]; positivity
  have hω_sq : modeFreq N a k = Real.sqrt (1 + u) := rfl
  have hden_ge : 2 ≤ Real.sqrt (1 + u) + (1 + u / 2) := by
    have h1 : 1 ≤ Real.sqrt (1 + u) :=
      Real.sqrt_one.symm.trans_le (Real.sqrt_le_sqrt (by linarith))
    linarith
  have hsq_id : (Real.sqrt (1 + u) - (1 + u / 2)) * (Real.sqrt (1 + u) + (1 + u / 2)) =
      -(u ^ 2 / 4) := by
    nlinarith [Real.sq_sqrt (by linarith : 0 ≤ 1 + u)]
  have hpart1 : |modeFreq N a k - (1 + u / 2)| ≤ 2 * a ^ 2 * x ^ 4 := by
    rw [hω_sq]
    have h1 : Real.sqrt (1 + u) - (1 + u / 2) =
        -(u ^ 2 / 4) / (Real.sqrt (1 + u) + (1 + u / 2)) :=
      eq_div_of_mul_eq (by linarith) hsq_id
    rw [h1, neg_div, abs_neg, abs_div, abs_of_nonneg (by positivity : 0 ≤ u ^ 2 / 4),
      abs_of_pos (by linarith)]
    have hdiv : u ^ 2 / 4 / (Real.sqrt (1 + u) + (1 + u / 2)) ≤ u ^ 2 / 8 := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith [sq_nonneg u]
    have hsin4 : Real.sin x ^ 4 ≤ x ^ 4 := by
      have hab : |Real.sin x| ≤ |x| := Real.abs_sin_le_abs
      have h2 : |Real.sin x| ^ 2 ≤ |x| ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hab 2
      rw [sq_abs, sq_abs] at h2
      simpa [← pow_mul] using pow_le_pow_left₀ (sq_nonneg _) h2 2
    have hu2 : u ^ 2 / 8 = 2 * a ^ 2 * Real.sin x ^ 4 := by dsimp [u]; ring
    exact hdiv.trans (hu2 ▸ mul_le_mul_of_nonneg_left hsin4 (by positivity))
  have hpart2 : |(1 + u / 2) - (1 + (a / 2) * ((k : ℝ) * latticeSpacing N) ^ 2)| ≤
      (2 * a / 3) * x ^ 4 := by
    rw [← hx_eq]
    have hdiff : (1 + u / 2) - (1 + (a / 2) * (2 * x) ^ 2) = 2 * a * (Real.sin x ^ 2 - x ^ 2) := by
      dsimp [u]; ring
    rw [hdiff, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * a)]
    exact (mul_le_mul_of_nonneg_left (abs_sin_sq_sub_sq_le x) (by positivity)).trans_eq (by ring)
  have htri : |modeFreq N a k - (1 + (a / 2) * ((k : ℝ) * latticeSpacing N) ^ 2)| ≤
      (2 * a ^ 2 + 2 * a / 3) * x ^ 4 := by
    calc |modeFreq N a k - (1 + (a / 2) * ((k : ℝ) * latticeSpacing N) ^ 2)|
        = |(modeFreq N a k - (1 + u / 2)) +
            ((1 + u / 2) - (1 + (a / 2) * ((k : ℝ) * latticeSpacing N) ^ 2))| := by
          congr 1; ring
      _ ≤ |modeFreq N a k - (1 + u / 2)| +
            |(1 + u / 2) - (1 + (a / 2) * ((k : ℝ) * latticeSpacing N) ^ 2)| := abs_add_le _ _
      _ ≤ 2 * a ^ 2 * x ^ 4 + (2 * a / 3) * x ^ 4 := add_le_add hpart1 hpart2
      _ = (2 * a ^ 2 + 2 * a / 3) * x ^ 4 := by ring
  have hbr : x ^ 4 ≤ (latticeSpacing N * modeBracket k) ^ 4 / 16 := by
    have hx_le : x ^ 2 ≤ (latticeSpacing N * modeBracket k / 2) ^ 2 := by
      rw [← sq_abs x, ← sq_abs (latticeSpacing N * modeBracket k / 2)]
      refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
      have hk : |(k : ℝ)| ≤ modeBracket k := abs_le_modeBracket k
      rw [show x = (k : ℝ) * latticeSpacing N / 2 by rw [← hx_eq]; ring, abs_div,
        abs_of_pos (two_pos : (0 : ℝ) < 2), abs_mul, abs_of_pos (latticeSpacing_pos N),
        abs_of_nonneg (div_nonneg (mul_nonneg (latticeSpacing_pos N).le (modeBracket_pos k).le)
          zero_le_two)]
      nlinarith [latticeSpacing_pos N]
    calc x ^ 4 = (x ^ 2) ^ 2 := by ring
      _ ≤ ((latticeSpacing N * modeBracket k / 2) ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hx_le 2
      _ = (latticeSpacing N * modeBracket k) ^ 4 / 16 := by ring
  calc |modeFreq N a k - (1 + (a / 2) * ((k : ℝ) * latticeSpacing N) ^ 2)|
      ≤ (2 * a ^ 2 + 2 * a / 3) * x ^ 4 := htri
    _ ≤ (2 * a ^ 2 + 2 * a / 3) * ((latticeSpacing N * modeBracket k) ^ 4 / 16) :=
        mul_le_mul_of_nonneg_left hbr (by positivity)
    _ = dispersionRemConst a * (latticeSpacing N * modeBracket k) ^ 4 := by
        dsimp [dispersionRemConst]; ring

/-- Explicit spectral-gap constant `2 a / (π² (1 + a))` for `ν_k = ω_k - 1` on `LatticeIdx N`. -/
def spectralGapConst (a : ℝ) : ℝ := 2 * a / (Real.pi ^ 2 * (1 + a))

lemma spectralGapConst_def (a : ℝ) :
    spectralGapConst a = 2 * a / (Real.pi ^ 2 * (1 + a)) := by rfl

lemma spectralGapConst_pos {a : ℝ} (ha : 0 < a) : 0 < spectralGapConst a := by
  dsimp [spectralGapConst]; positivity

lemma spectralGapConst_nonneg {a : ℝ} (ha : 0 ≤ a) : 0 ≤ spectralGapConst a := by
  dsimp [spectralGapConst]; positivity

/-- Spectral-gap lower bound `spectralGapConst a * (k μ)² ≤ ν_k` on `LatticeIdx N`. -/
theorem spectralGapConst_mul_le_freqShift (N : ℕ) {a : ℝ} (ha : 0 ≤ a) (k : LatticeIdx N) :
    spectralGapConst a * ((k.1 : ℝ) * latticeSpacing N) ^ 2 ≤ freqShift N a k.1 := by
  have hk := k.2
  set y : ℝ := |(k.1 : ℝ)| * Real.pi / (2 * (N : ℝ) + 2)
  have hy0 : 0 ≤ y := by dsimp [y]; positivity
  have hy_pi : y ≤ Real.pi / 2 := by
    dsimp [y]
    have hk_le : |(k.1 : ℝ)| ≤ (N : ℝ) + 1 := abs_le.2
      ⟨by have h1 : (-(N : ℤ) - 1 : ℝ) ≤ (k.1 : ℝ) := by exact_mod_cast hk.1
          push_cast at h1; linarith,
       by have h2 : (k.1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hk.2
          linarith⟩
    rw [div_le_div_iff₀ (by positivity) two_pos]
    nlinarith [Real.pi_pos]
  have hsin_sq : (2 / Real.pi * y) ^ 2 ≤
      Real.sin ((k.1 : ℝ) * Real.pi / (2 * (N : ℝ) + 2)) ^ 2 := by
    have hms := Real.mul_le_sin hy0 hy_pi
    have hsq := pow_le_pow_left₀ (by positivity) hms 2
    have hsin_eq : Real.sin y ^ 2 = Real.sin ((k.1 : ℝ) * Real.pi / (2 * (N : ℝ) + 2)) ^ 2 := by
      rcases le_total 0 (k.1 : ℝ) with h | h
      · rw [show y = (k.1 : ℝ) * Real.pi / (2 * (N : ℝ) + 2) by dsimp [y]; rw [abs_of_nonneg h]]
      · rw [show y = -((k.1 : ℝ) * Real.pi / (2 * (N : ℝ) + 2)) by
          dsimp [y]; rw [abs_of_nonpos h]; ring, Real.sin_neg, neg_sq]
    rwa [hsin_eq] at hsq
  have hy_eq : (2 / Real.pi * y) ^ 2 = ((k.1 : ℝ) * latticeSpacing N) ^ 2 / (Real.pi ^ 2) := by
    dsimp [y]; rw [latticeSpacing_def]
    simp only [mul_pow, div_pow, sq_abs]
    field_simp [Real.pi_ne_zero, (by positivity : (N : ℝ) + 1 ≠ 0)]
  have hω_le : modeFreq N a k.1 + 1 ≤ 2 + 2 * a := by linarith [modeFreq_le N ha k.1]
  have hω_pos : 0 < modeFreq N a k.1 + 1 := by linarith [one_le_modeFreq N ha k.1]
  rw [freqShift_eq_div N ha k.1, le_div_iff₀ hω_pos]
  calc spectralGapConst a * ((k.1 : ℝ) * latticeSpacing N) ^ 2 * (modeFreq N a k.1 + 1)
      ≤ spectralGapConst a * ((k.1 : ℝ) * latticeSpacing N) ^ 2 * (2 + 2 * a) :=
        mul_le_mul_of_nonneg_left hω_le (mul_nonneg (spectralGapConst_nonneg ha) (sq_nonneg _))
    _ = 4 * a * (((k.1 : ℝ) * latticeSpacing N) ^ 2 / Real.pi ^ 2) := by
        dsimp [spectralGapConst]
        field_simp [Real.pi_ne_zero, (by linarith : 1 + a ≠ 0)]; ring
    _ = 4 * a * (2 / Real.pi * y) ^ 2 := by rw [hy_eq]
    _ ≤ 4 * a * Real.sin ((k.1 : ℝ) * Real.pi / (2 * (N : ℝ) + 2)) ^ 2 := by gcongr
    _ = a * (4 * Real.sin ((k.1 : ℝ) * Real.pi / (2 * (N : ℝ) + 2)) ^ 2) := by ring

/-- Spectral-gap lower bound `spectralGapConst a * (μ [k])² ≤ ν_k` for nonzero modes `k ≠ 0`
in `LatticeIdx N`. -/
theorem spectralGapConst_mul_rpow_le_freqShift (N : ℕ) {a : ℝ} (ha : 0 ≤ a)
    {k : LatticeIdx N} (hk : k.1 ≠ 0) :
    spectralGapConst a * (latticeSpacing N * modeBracket k.1) ^ 2 ≤ freqShift N a k.1 := by
  have hbr : modeBracket k.1 ^ 2 = (k.1 : ℝ) ^ 2 := by
    rw [modeBracket_eq_abs hk, sq_abs]
  calc spectralGapConst a * (latticeSpacing N * modeBracket k.1) ^ 2
      = spectralGapConst a * ((k.1 : ℝ) * latticeSpacing N) ^ 2 := by
        rw [mul_pow, hbr]; ring
    _ ≤ freqShift N a k.1 := spectralGapConst_mul_le_freqShift N ha k

/-- NLS quadratic lattice Hamiltonian `H_{NLS,0}(p̂, q̂) = ∑_k (1 + (a/2)(k μ)²)(p̂_k² + q̂_k²)/2`
from `(4.3)`. -/
def hamHNLS0 (N : ℕ) (s σ a : ℝ) (z : PhaseSpace N s σ) : ℝ :=
  ∑ k : LatticeIdx N,
    (1 + (a / 2) * ((k.1 : ℝ) * latticeSpacing N) ^ 2) *
      ((z.1.coeff k) ^ 2 + (z.2.coeff k) ^ 2) / 2

lemma hamHNLS0_def (N : ℕ) (s σ a : ℝ) (z : PhaseSpace N s σ) :
    hamHNLS0 N s σ a z = ∑ k : LatticeIdx N,
      (1 + (a / 2) * ((k.1 : ℝ) * latticeSpacing N) ^ 2) *
        ((z.1.coeff k) ^ 2 + (z.2.coeff k) ^ 2) / 2 := by rfl

private theorem hasFDerivAt_diag_quad {N : ℕ} {s σ : ℝ} (c : LatticeIdx N → ℝ)
    (z : PhaseSpace N s σ) :
    (phaseSymplecticForm N s σ).hamiltonianVectorField
      (fun y : PhaseSpace N s σ ↦
        ∑ k : LatticeIdx N, c k * ((y.1.coeff k) ^ 2 + (y.2.coeff k) ^ 2) / 2) z =
      ⟨⟨fun k ↦ -c k * z.2.coeff k⟩, ⟨fun k ↦ c k * z.1.coeff k⟩⟩ := by
  let L1 : LatticeIdx N → PhaseSpace N s σ →L[ℝ] ℝ := fun k ↦
    LinearMap.toContinuousLinearMap ⟨⟨fun y ↦ y.1.coeff k, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  let L2 : LatticeIdx N → PhaseSpace N s σ →L[ℝ] ℝ := fun k ↦
    LinearMap.toContinuousLinearMap ⟨⟨fun y ↦ y.2.coeff k, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  have hsum := HasFDerivAt.sum (u := Finset.univ) fun (k : LatticeIdx N) _ ↦
    ((((L1 k).hasFDerivAt (x := z)).pow 2).add (((L2 k).hasFDerivAt (x := z)).pow 2)).const_mul
      (c k / 2)
  have hfun : (∑ k : LatticeIdx N, fun y : PhaseSpace N s σ ↦
      (c k / 2) * (((fun x ↦ (L1 k x) ^ 2) + (fun x ↦ (L2 k x) ^ 2)) y)) =
      fun y ↦ ∑ k : LatticeIdx N, c k * ((y.1.coeff k) ^ 2 + (y.2.coeff k) ^ 2) / 2 := by
    ext y; simp only [Finset.sum_apply, Pi.add_apply]
    exact Finset.sum_congr rfl fun k _ ↦ by dsimp [L1, L2]; ring
  rw [hfun] at hsum
  symm; rw [(phaseSymplecticForm N s σ).eq_hamiltonianVectorField_iff, hsum.fderiv]; intro v
  simp only [phaseSymplecticForm_apply, sum_apply, smul_apply, add_apply, nsmul_eq_mul,
    smul_eq_mul, Nat.cast_ofNat]
  refine Finset.sum_congr rfl fun k _ ↦ ?_; dsimp [L1, L2]; ring

/-- Smoothness (`ContDiff ℝ ⊤`) of `hamHNLS0`. -/
theorem contDiff_hamHNLS0 (N : ℕ) (s σ a : ℝ) : ContDiff ℝ ⊤ (hamHNLS0 N s σ a) := by
  let L1 : LatticeIdx N → PhaseSpace N s σ →L[ℝ] ℝ := fun k ↦
    LinearMap.toContinuousLinearMap ⟨⟨fun y ↦ y.1.coeff k, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  let L2 : LatticeIdx N → PhaseSpace N s σ →L[ℝ] ℝ := fun k ↦
    LinearMap.toContinuousLinearMap ⟨⟨fun y ↦ y.2.coeff k, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  have hfn : hamHNLS0 N s σ a = fun y : PhaseSpace N s σ ↦
      ∑ k : LatticeIdx N,
        ((1 + (a / 2) * ((k.1 : ℝ) * latticeSpacing N) ^ 2) / 2) *
          (L1 k y ^ 2 + L2 k y ^ 2) := by
    ext y; rw [hamHNLS0_def]; refine Finset.sum_congr rfl fun k _ ↦ by dsimp [L1, L2]; ring
  rw [hfn]
  exact ContDiff.sum fun k _ ↦
    contDiff_const.mul (((L1 k).contDiff.pow 2).add ((L2 k).contDiff.pow 2))

/-- Explicit Hamiltonian vector field of `hamHNLS0`. -/
theorem hamiltonianVectorField_hamHNLS0 (N : ℕ) (s σ a : ℝ) (z : PhaseSpace N s σ) :
    (phaseSymplecticForm N s σ).hamiltonianVectorField (hamHNLS0 N s σ a) z =
      ⟨⟨fun k ↦ -(1 + (a / 2) * ((k.1 : ℝ) * latticeSpacing N) ^ 2) * z.2.coeff k⟩,
       ⟨fun k ↦ (1 + (a / 2) * ((k.1 : ℝ) * latticeSpacing N) ^ 2) * z.1.coeff k⟩⟩ := by
  rw [show hamHNLS0 N s σ a = fun y ↦ ∑ k : LatticeIdx N,
      (1 + (a / 2) * ((k.1 : ℝ) * latticeSpacing N) ^ 2) *
        ((y.1.coeff k) ^ 2 + (y.2.coeff k) ^ 2) / 2 from funext (hamHNLS0_def N s σ a)]
  exact hasFDerivAt_diag_quad _ z

/-- Explicit vector field of `hamHNLS0 - hamH00`. -/
theorem hamiltonianVectorField_hamHNLS0_sub_hamH00 (N : ℕ) (s σ a : ℝ) (z : PhaseSpace N s σ) :
    (phaseSymplecticForm N s σ).hamiltonianVectorField
      (fun y ↦ hamHNLS0 N s σ a y - hamH00 y) z =
      ⟨⟨fun k ↦ -((a / 2) * ((k.1 : ℝ) * latticeSpacing N) ^ 2) * z.2.coeff k⟩,
       ⟨fun k ↦ ((a / 2) * ((k.1 : ℝ) * latticeSpacing N) ^ 2) * z.1.coeff k⟩⟩ := by
  have hsub := (phaseSymplecticForm N s σ).hamiltonianVectorField_sub
    ((contDiff_hamHNLS0 N s σ a).differentiable (by simp) z)
    (contDiff_hamH00.differentiable (by simp) z)
  rw [show (fun y ↦ hamHNLS0 N s σ a y - hamH00 y) = hamHNLS0 N s σ a - hamH00 from rfl, hsub,
    hamiltonianVectorField_hamHNLS0, hamiltonianVectorField_hamH00]
  ext k
  · simp only [PhaseSpace.sub_fst, WeightedSeq.sub_coeff, WeightedSeq.neg_coeff]; ring
  · simp only [PhaseSpace.sub_snd, WeightedSeq.sub_coeff]; ring

/-- Mixed-norm bound for `X_{H₀^{res} - H_{NLS,0}}` losing `4` derivatives (`(4.2)`/`(4.11)`). -/
theorem norm_phaseCast_hamiltonianVectorField_hamH0Rescaled_sub_hamHNLS0_le (N : ℕ)
    {s σ a : ℝ} (ha : 0 ≤ a) (z : PhaseSpace N (s + 4) σ) :
    ‖phaseCast N (s + 4) σ s σ
        ((phaseSymplecticForm N (s + 4) σ).hamiltonianVectorField
          (fun y ↦ hamH0Rescaled N (s + 4) σ a ha y - hamHNLS0 N (s + 4) σ a y) z)‖ ≤
      dispersionRemConst a * (latticeSpacing N) ^ 4 * ‖z‖ := by
  let m : LatticeIdx N → ℝ :=
    fun k ↦ modeFreq N a k.1 - (1 + (a / 2) * ((k.1 : ℝ) * latticeSpacing N) ^ 2)
  have hXeq : (phaseSymplecticForm N (s + 4) σ).hamiltonianVectorField
      (fun y ↦ hamH0Rescaled N (s + 4) σ a ha y - hamHNLS0 N (s + 4) σ a y) z =
      diagRotPhase N (s + 4) σ m z := by
    have hsub := (phaseSymplecticForm N (s + 4) σ).hamiltonianVectorField_sub
      ((contDiff_hamH0Rescaled N (s + 4) σ a ha).differentiable (by simp) z)
      ((contDiff_hamHNLS0 N (s + 4) σ a).differentiable (by simp) z)
    rw [show (fun y ↦ hamH0Rescaled N (s + 4) σ a ha y - hamHNLS0 N (s + 4) σ a y) =
      hamH0Rescaled N (s + 4) σ a ha - hamHNLS0 N (s + 4) σ a from rfl, hsub,
      hamiltonianVectorField_hamH0Rescaled, hamiltonianVectorField_hamHNLS0]
    ext k <;> simp only [PhaseSpace.sub_fst, PhaseSpace.sub_snd, WeightedSeq.sub_coeff,
      diagRotPhase_fst_coeff, diagRotPhase_snd_coeff, m] <;> ring
  have hnorm_eq : ∀ {r₁ r₂ : ℝ}, r₁ = r₂ → ∀ w : PhaseSpace N (s + 4) σ,
      ‖phaseCast N (s + 4) σ r₁ σ w‖ = ‖phaseCast N (s + 4) σ r₂ σ w‖ := by
    rintro r₁ _ rfl _; rfl
  rw [hXeq, hnorm_eq (show s = (s + 4) - 4 by ring)]
  have hr4 (x : ℝ) : x ^ (4 : ℝ) = x ^ 4 := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hm : ∀ k : LatticeIdx N, |m k| ≤
      dispersionRemConst a * (latticeSpacing N * modeBracket k.1) ^ (4 : ℝ) := fun k ↦ by
    rw [hr4]; exact abs_modeFreq_sub_nlsQuad_le N ha k.1
  simpa only [hr4] using
    norm_phaseCast_diagRotPhase_le (dispersionRemConst_nonneg ha) m hm z

end DispersionAndSpectralGap

section GridEmbedAndAliasing

/-- Continuous `ℝ`-linear grid embedder `AnalyticCircleSobolev r σ →L[ℝ] PhaseSpace N r σ`,
evaluating `u(μ j)` into `(Re(u(μ j)), Im(u(μ j)))` (`(2.15)`/`(4.4)`). -/
def gridEmbed (N : ℕ) {r σ : ℝ} (hr : 1 / 2 < r) (hσ : 0 ≤ σ) :
    AnalyticCircleSobolev r σ →L[ℝ] PhaseSpace N r σ :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨restrictFn N r σ hr hσ u, restrictFn N r σ hr hσ ((-Complex.I) • u)⟩
      map_add' := fun u v ↦ by
        ext k <;> simp only [PhaseSpace.add_fst, PhaseSpace.add_snd, smul_add, restrictFn_add,
          WeightedSeq.add_coeff]
      map_smul' := fun c u ↦ by
        ext k
        · simp only [PhaseSpace.smul_fst, RingHom.id_apply, restrictFn_smul,
            WeightedSeq.smul_coeff]
        · have hsm : (-Complex.I) • ((c : ℂ) • u) = c • ((-Complex.I) • u) := by
            rw [← Complex.coe_smul c, smul_comm]
          rw [← Complex.coe_smul c u]
          simp only [PhaseSpace.smul_snd, RingHom.id_apply, hsm, restrictFn_smul,
            WeightedSeq.smul_coeff] }
    (Real.sqrt 2 * restrictConst r) fun u ↦ by
      have h1 : ‖restrictFn N r σ hr hσ u‖ ≤ restrictConst r * ‖u‖ := norm_restrictFn_le N hr hσ u
      have h2 : ‖restrictFn N r σ hr hσ ((-Complex.I) • u)‖ ≤ restrictConst r * ‖u‖ := by
        refine (norm_restrictFn_le N hr hσ _).trans_eq ?_
        rw [norm_smul, norm_neg, Complex.norm_I, one_mul]
      have hsq : ‖(⟨restrictFn N r σ hr hσ u, restrictFn N r σ hr hσ ((-Complex.I) • u)⟩ :
            PhaseSpace N r σ)‖ ^ 2 ≤ (Real.sqrt 2 * restrictConst r * ‖u‖) ^ 2 := by
        rw [PhaseSpace.norm_sq_eq, mul_pow, mul_pow, Real.sq_sqrt zero_le_two]
        have := pow_le_pow_left₀ (norm_nonneg _) h1 2
        have := pow_le_pow_left₀ (norm_nonneg _) h2 2
        linarith
      exact (pow_le_pow_iff_left₀ (norm_nonneg _)
        (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (restrictConst_pos hr).le) (norm_nonneg _))
        two_ne_zero).1 hsq

@[simp]
lemma toSiteSeq_gridEmbed_fst (N : ℕ) {r σ : ℝ} (hr : 1 / 2 < r) (hσ : 0 ≤ σ)
    (u : AnalyticCircleSobolev r σ) (j : LatticeIdx N) :
    toSiteSeq (gridEmbed N hr hσ u).1 j = (evalPaper hr hσ u (latticeSpacing N * j.1)).re := by
  exact toSiteSeq_restrictFn_eq_evalPaper N hr hσ u j

@[simp]
lemma toSiteSeq_gridEmbed_snd (N : ℕ) {r σ : ℝ} (hr : 1 / 2 < r) (hσ : 0 ≤ σ)
    (u : AnalyticCircleSobolev r σ) (j : LatticeIdx N) :
    toSiteSeq (gridEmbed N hr hσ u).2 j = (evalPaper hr hσ u (latticeSpacing N * j.1)).im := by
  change toSiteSeq (restrictFn N r σ hr hσ ((-Complex.I) • u)) j = _
  rw [toSiteSeq_restrictFn_eq_evalPaper, evalPaper_smul, neg_mul, Complex.I_mul]; simp

/-- Uniform operator bound `‖gridEmbed u‖_{r,σ} ≤ √2 C₆(r) ‖u‖_{r,σ}` (`(3.55)`). -/
theorem norm_gridEmbed_le (N : ℕ) {r σ : ℝ} (hr : 1 / 2 < r) (hσ : 0 ≤ σ)
    (u : AnalyticCircleSobolev r σ) :
    ‖gridEmbed N hr hσ u‖ ≤ Real.sqrt 2 * restrictConst r * ‖u‖ :=
  (gridEmbed N hr hσ).le_opNorm u |>.trans <|
    mul_le_mul_of_nonneg_right
      (LinearMap.mkContinuous_norm_le _ (by have := (restrictConst_pos hr).le; positivity) _)
      (norm_nonneg u)

/-- Complex site coordinate identity `toPsiSite (gridEmbed u) j = evalPaper u (μ j) / √2`. -/
@[simp]
theorem toPsiSite_gridEmbed (N : ℕ) {r σ : ℝ} (hr : 1 / 2 < r) (hσ : 0 ≤ σ)
    (u : AnalyticCircleSobolev r σ) (j : LatticeIdx N) :
    toPsiSite (gridEmbed N hr hσ u) j =
      evalPaper hr hσ u (latticeSpacing N * j.1) / Real.sqrt 2 := by
  rw [toPsiSite_eq_toXiSite, toXiSite_def, toSiteSeq_gridEmbed_fst, toSiteSeq_gridEmbed_snd]
  congr 1; rw [mul_comm Complex.I]; exact Complex.re_add_im _

/-- `gridEmbed` maps odd functions `IsOddAnalytic` into `IsSkewSymmetric`. -/
theorem isSkewSymmetric_gridEmbed_of_isOdd {N : ℕ} {r σ : ℝ} (hr : 1 / 2 < r) (hσ : 0 ≤ σ)
    {u : AnalyticCircleSobolev r σ} (hu : IsOddAnalytic u) :
    IsSkewSymmetric (gridEmbed N hr hσ u) := by
  have hui : IsOddAnalytic ((-Complex.I) • u) := (isOddAnalytic_def _).2 fun k ↦ by
    simp only [AnalyticCircleSobolev.coeff_smul, Pi.smul_apply, smul_eq_mul,
      (isOddAnalytic_def _).1 hu k, mul_neg]
  rw [isSkewSymmetric_def]
  intro j
  exact ⟨toSiteSeq_restrictFn_reflectIdx N hr hσ hu j,
    toSiteSeq_restrictFn_reflectIdx N hr hσ hui j⟩

/-- `gridEmbed` intertwines `AnalyticCircleSobolev.inclusion` with `phaseCast`. -/
theorem phaseCast_gridEmbed (N : ℕ) {r₁ r₂ σ₁ σ₂ : ℝ} (hr₁ : 1 / 2 < r₁) (hσ₁ : 0 ≤ σ₁)
    (hr : r₁ ≤ r₂) (hσ : σ₁ ≤ σ₂) (u : AnalyticCircleSobolev r₂ σ₂) :
    phaseCast N r₂ σ₂ r₁ σ₁ (gridEmbed N (hr₁.trans_le hr) (hσ₁.trans hσ) u) =
      gridEmbed N hr₁ hσ₁ (AnalyticCircleSobolev.inclusion hr hσ u) := by
  ext k
  · change (restrictFn N r₂ σ₂ (hr₁.trans_le hr) (hσ₁.trans hσ) u).coeff k =
      (restrictFn N r₁ σ₁ hr₁ hσ₁ (AnalyticCircleSobolev.inclusion hr hσ u)).coeff k
    rw [coeff_restrictFn_eq_evalPaper, coeff_restrictFn_eq_evalPaper]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← evalPaper_inclusion hr₁ hr hσ₁ hσ _ (latticeSpacing N * j.1)]
  · change (restrictFn N r₂ σ₂ (hr₁.trans_le hr) (hσ₁.trans hσ) ((-Complex.I) • u)).coeff k =
      (restrictFn N r₁ σ₁ hr₁ hσ₁
        ((-Complex.I) • AnalyticCircleSobolev.inclusion hr hσ u)).coeff k
    rw [coeff_restrictFn_eq_evalPaper, coeff_restrictFn_eq_evalPaper]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← map_smul (AnalyticCircleSobolev.inclusion hr hσ) (-Complex.I) u,
      ← evalPaper_inclusion hr₁ hr hσ₁ hσ _ (latticeSpacing N * j.1)]

/-- `gridEmbed` intertwines complex phase rotation `exp(i t) • ·` with `harmonicFlow`. -/
@[simp]
theorem harmonicFlow_gridEmbed (N : ℕ) {r σ : ℝ} (hr : 1 / 2 < r) (hσ : 0 ≤ σ) (t : ℝ)
    (u : AnalyticCircleSobolev r σ) :
    harmonicFlow N r σ t (gridEmbed N hr hσ u) =
      gridEmbed N hr hσ (Complex.exp (Complex.I * t) • u) := by
  have heq_site : ∀ (z : PhaseSpace N r σ) (j : LatticeIdx N),
      toSiteSeq (harmonicFlow N r σ t z).1 j =
        Real.cos t * toSiteSeq z.1 j - Real.sin t * toSiteSeq z.2 j ∧
      toSiteSeq (harmonicFlow N r σ t z).2 j =
        Real.sin t * toSiteSeq z.1 j + Real.cos t * toSiteSeq z.2 j := fun z j ↦ by
    rw [toSiteSeq_def, toSiteSeq_def, toSiteSeq_def, toSiteSeq_def]
    simp only [harmonicFlow_fst_coeff, harmonicFlow_snd_coeff, sub_mul, add_mul, mul_assoc,
      Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    exact ⟨trivial, trivial⟩
  have h1 : (harmonicFlow N r σ t (gridEmbed N hr hσ u)).1 =
      (gridEmbed N hr hσ (Complex.exp (Complex.I * t) • u)).1 := by
    rw [← ofSiteSeq_toSiteSeq (harmonicFlow N r σ t (gridEmbed N hr hσ u)).1,
      ← ofSiteSeq_toSiteSeq (gridEmbed N hr hσ (Complex.exp (Complex.I * t) • u)).1]
    congr 1; ext j
    rw [(heq_site _ j).1, toSiteSeq_gridEmbed_fst, toSiteSeq_gridEmbed_fst,
      toSiteSeq_gridEmbed_snd, evalPaper_smul, mul_comm Complex.I (t : ℂ), Complex.exp_mul_I]
    simp [Complex.add_re, Complex.mul_re, Complex.cos_ofReal_re, Complex.sin_ofReal_re]
  have h2 : (harmonicFlow N r σ t (gridEmbed N hr hσ u)).2 =
      (gridEmbed N hr hσ (Complex.exp (Complex.I * t) • u)).2 := by
    rw [← ofSiteSeq_toSiteSeq (harmonicFlow N r σ t (gridEmbed N hr hσ u)).2,
      ← ofSiteSeq_toSiteSeq (gridEmbed N hr hσ (Complex.exp (Complex.I * t) • u)).2]
    congr 1; ext j
    rw [(heq_site _ j).2, toSiteSeq_gridEmbed_fst, toSiteSeq_gridEmbed_snd,
      toSiteSeq_gridEmbed_snd, evalPaper_smul, mul_comm Complex.I (t : ℂ), Complex.exp_mul_I]
    simp [Complex.add_im, Complex.mul_im, Complex.cos_ofReal_re, Complex.sin_ofReal_re]
    ring
  exact PhaseSpace.ext h1 h2

/-- `gridEmbed` intertwines `i • ·` with `X_{H₀₀}` (`(p, q) ↦ (-q, p)`). -/
@[simp]
theorem gridEmbed_I_smul (N : ℕ) {r σ : ℝ} (hr : 1 / 2 < r) (hσ : 0 ≤ σ)
    (u : AnalyticCircleSobolev r σ) :
    gridEmbed N hr hσ (Complex.I • u) =
      (phaseSymplecticForm N r σ).hamiltonianVectorField hamH00 (gridEmbed N hr hσ u) := by
  rw [hamiltonianVectorField_hamH00]
  have h1 : (gridEmbed N hr hσ (Complex.I • u)).1 = -(gridEmbed N hr hσ u).2 := by
    rw [← ofSiteSeq_toSiteSeq (gridEmbed N hr hσ (Complex.I • u)).1,
      ← ofSiteSeq_toSiteSeq (-(gridEmbed N hr hσ u).2)]
    congr 1; ext j
    rw [toSiteSeq_gridEmbed_fst, toSiteSeq_neg, toSiteSeq_gridEmbed_snd, evalPaper_smul]
    simp
  have h2 : (gridEmbed N hr hσ (Complex.I • u)).2 = (gridEmbed N hr hσ u).1 := by
    rw [← ofSiteSeq_toSiteSeq (gridEmbed N hr hσ (Complex.I • u)).2,
      ← ofSiteSeq_toSiteSeq (gridEmbed N hr hσ u).1]
    congr 1; ext j
    rw [toSiteSeq_gridEmbed_snd, toSiteSeq_gridEmbed_fst, evalPaper_smul]
    simp
  exact PhaseSpace.ext h1 h2

/-- Band-limit projection `cutoffModes N` keeping Fourier modes `|k| ≤ N`. -/
def cutoffModes (N : ℕ) {r σ : ℝ} :
    AnalyticCircleSobolev r σ →L[ℂ] AnalyticCircleSobolev r σ :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨fun k ↦ if -(N : ℤ) ≤ k ∧ k ≤ N then u.coeff k else 0,
        AnalyticCircleSobolev.memℓp_of_forall_le (u := u) (C := 1) fun k ↦ by
          split_ifs
          · simp
          · simp only [norm_zero, mul_zero, one_mul]
            exact mul_nonneg (analyticWeight_nonneg r σ k) (norm_nonneg (u.coeff k))⟩
      map_add' := fun u v ↦ by ext k; by_cases h : -(N : ℤ) ≤ k ∧ k ≤ N <;> simp [h]
      map_smul' := fun c u ↦ by ext k; by_cases h : -(N : ℤ) ≤ k ∧ k ≤ N <;> simp [h] }
    1 fun u ↦ AnalyticCircleSobolev.norm_le_of_forall_le fun k ↦ by
      dsimp; split_ifs with h
      · rw [one_mul]
      · simp only [norm_zero, mul_zero, one_mul]
        exact mul_nonneg (analyticWeight_nonneg r σ k) (norm_nonneg (u.coeff k))

@[simp]
lemma coeff_cutoffModes (N : ℕ) {r σ : ℝ} (u : AnalyticCircleSobolev r σ) (k : ℤ) :
    (cutoffModes N u).coeff k = if -(N : ℤ) ≤ k ∧ k ≤ N then u.coeff k else 0 := by rfl

/-- High-frequency projection `tailModes N` keeping Fourier modes `|k| ≥ N + 1`. -/
def tailModes (N : ℕ) {r σ : ℝ} :
    AnalyticCircleSobolev r σ →L[ℂ] AnalyticCircleSobolev r σ :=
  ContinuousLinearMap.id ℂ _ - cutoffModes N

@[simp]
lemma coeff_tailModes (N : ℕ) {r σ : ℝ} (u : AnalyticCircleSobolev r σ) (k : ℤ) :
    (tailModes N u).coeff k = if -(N : ℤ) ≤ k ∧ k ≤ N then 0 else u.coeff k := by
  change u.coeff k - (cutoffModes N u).coeff k = _
  rw [coeff_cutoffModes]; split_ifs <;> simp

lemma cutoffModes_add_tailModes (N : ℕ) {r σ : ℝ} (u : AnalyticCircleSobolev r σ) :
    cutoffModes N u + tailModes N u = u := by
  ext k; simp only [AnalyticCircleSobolev.coeff_add, Pi.add_apply, coeff_cutoffModes,
    coeff_tailModes]; split_ifs <;> ring

private lemma norm_inclusion_tailModes_le (N : ℕ) {t r σ : ℝ} (htr : t ≤ r)
    (u : AnalyticCircleSobolev r σ) :
    ‖AnalyticCircleSobolev.inclusion htr le_rfl (tailModes N u)‖ ≤
      (latticeSpacing N / Real.pi) ^ (r - t) * ‖u‖ := by
  have hμ_div : latticeSpacing N / Real.pi = ((N : ℝ) + 1)⁻¹ := by
    rw [latticeSpacing_def, div_div, mul_comm, ← div_div, div_self Real.pi_ne_zero, one_div]
  have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  refine AnalyticCircleSobolev.norm_le_of_forall_le (u := u) fun k ↦ ?_
  rw [AnalyticCircleSobolev.coeff_inclusion, coeff_tailModes]
  split_ifs with h
  · simp only [norm_zero, mul_zero]
    exact mul_nonneg (Real.rpow_nonneg (div_nonneg (latticeSpacing_pos N).le Real.pi_pos.le) _)
      (mul_nonneg (analyticWeight_nonneg r σ k) (norm_nonneg _))
  · have hkt : (N : ℝ) + 1 ≤ modeBracket k := by
      have hk1 : (N : ℤ) + 1 ≤ |k| := by
        by_cases hk0 : 0 ≤ k <;> [rw [abs_of_nonneg hk0]; rw [abs_of_neg (by omega)]] <;> omega
      have hk2 : (N : ℝ) + 1 ≤ |(k : ℝ)| := by exact_mod_cast hk1
      exact hk2.trans (abs_le_modeBracket k)
    have hpow : modeBracket k ^ (t - r) ≤ (latticeSpacing N / Real.pi) ^ (r - t) := by
      rw [hμ_div, Real.inv_rpow hN1.le, ← Real.rpow_neg hN1.le, show -(r - t) = t - r by ring]
      exact Real.rpow_le_rpow_of_nonpos hN1 (by linarith) (sub_nonpos.2 htr)
    have hwt : analyticWeight t σ k = modeBracket k ^ (t - r) * analyticWeight r σ k := by
      rw [analyticWeight_def, analyticWeight_def, ← mul_assoc, ← Real.rpow_add (modeBracket_pos k),
        sub_add_cancel]
    rw [hwt, mul_assoc]
    exact mul_le_mul_of_nonneg_right hpow
      (mul_nonneg (analyticWeight_nonneg r σ k) (norm_nonneg _))

private lemma norm_laplacianAnalytic_le_inclusion {t r σ : ℝ} (h : t + 2 ≤ r)
    (u : AnalyticCircleSobolev r σ) :
    ‖laplacianAnalytic h u‖ ≤
      ‖AnalyticCircleSobolev.inclusion (by linarith : t + 2 ≤ r) le_rfl u‖ := by
  refine (AnalyticCircleSobolev.norm_le_of_forall_le (C := 1) fun k ↦ ?_).trans_eq (one_mul _)
  rw [one_mul, coeff_laplacianAnalytic, norm_mul, norm_neg, norm_pow, Complex.norm_intCast,
    AnalyticCircleSobolev.coeff_inclusion]
  have hk2 : |(k : ℝ)| ^ 2 ≤ modeBracket k ^ (2 : ℝ) := by
    rw [Real.rpow_two]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_le_modeBracket k) 2
  have hwt : analyticWeight t σ k * |(k : ℝ)| ^ 2 ≤ analyticWeight (t + 2) σ k := by
    calc analyticWeight t σ k * |(k : ℝ)| ^ 2
        ≤ analyticWeight t σ k * modeBracket k ^ (2 : ℝ) :=
          mul_le_mul_of_nonneg_left hk2 (analyticWeight_nonneg t σ k)
      _ = analyticWeight (t + 2) σ k := by
          rw [analyticWeight_def, analyticWeight_def, mul_right_comm,
            ← Real.rpow_add (modeBracket_pos k)]
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hwt (norm_nonneg _)

private lemma sqrt_latticeSpacing_mul_realTrigBasis_of_mem_Icc (N : ℕ) {n : ℤ}
    (hn : -(N : ℤ) ≤ n ∧ n ≤ N) (j : LatticeIdx N) :
    Real.sqrt (latticeSpacing N) * realTrigBasis n (latticeSpacing N * j.1) =
      fourierBasisPBC N ⟨n, by have := hn; omega⟩ j := by
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hsq_pi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.2 hpi).ne'
  have hsq_N1 : Real.sqrt ((N : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.2 hN1).ne'
  have h2pi : Real.sqrt (2 * Real.pi) = Real.sqrt 2 * Real.sqrt Real.pi :=
    Real.sqrt_mul zero_le_two _
  have h2N : Real.sqrt (2 * (N : ℝ) + 2) = Real.sqrt 2 * Real.sqrt ((N : ℝ) + 1) := by
    rw [show 2 * (N : ℝ) + 2 = 2 * ((N : ℝ) + 1) by ring, Real.sqrt_mul zero_le_two]
  rcases lt_trichotomy n 0 with hn_neg | rfl | hn_pos
  · have hn_not : ¬ ((⟨n, by omega⟩ : LatticeIdx N).1 = 0 ∨
        (⟨n, by omega⟩ : LatticeIdx N).1 = -(N : ℤ) - 1) := by
      dsimp; omega
    rw [realTrigBasis_of_neg hn_neg,
      fourierBasisPBC_cos_part N (k := ⟨n, by omega⟩) (by dsimp; omega),
      ite_eq_right hn_not, latticeSpacing_def, Real.sqrt_div hpi.le,
      show -((n : ℝ)) * (Real.pi / ((N : ℝ) + 1) * j.1) =
        -((j.1 : ℝ) * (n : ℝ) * (Real.pi / ((N : ℝ) + 1))) by ring, Real.cos_neg]
    dsimp; field_simp
  · rw [realTrigBasis_zero, fourierBasisPBC_cos_part N (k := ⟨0, by omega⟩) (by simp),
      ite_eq_left (Or.inl rfl), latticeSpacing_def, Real.sqrt_div hpi.le, h2pi, h2N]
    dsimp; simp only [Int.cast_zero, mul_zero, zero_mul, Real.cos_zero]
    field_simp
  · rw [realTrigBasis_of_pos hn_pos, fourierBasisPBC_sin_part N (k := ⟨n, by omega⟩) hn_pos,
      latticeSpacing_def, Real.sqrt_div hpi.le,
      show (n : ℝ) * (Real.pi / ((N : ℝ) + 1) * j.1) =
        (j.1 : ℝ) * (⟨n, by omega⟩ : LatticeIdx N).1 * (Real.pi / ((N : ℝ) + 1)) by dsimp; ring]
    field_simp

private lemma coeff_gridEmbed_of_bandlimited (N : ℕ) {r σ : ℝ} (hr : 1 / 2 < r) (hσ : 0 ≤ σ)
    {u : AnalyticCircleSobolev r σ} (hu : ∀ n : ℤ, ¬ (-(N : ℤ) ≤ n ∧ n ≤ N) → u.coeff n = 0)
    (k : LatticeIdx N) :
    (gridEmbed N hr hσ u).1.coeff k =
      (if -(N : ℤ) ≤ k.1 then ((trigToExpCoeff.symm u).coeff k.1).re /
          Real.sqrt (latticeSpacing N) else 0) ∧
    (gridEmbed N hr hσ u).2.coeff k =
      (if -(N : ℤ) ≤ k.1 then ((trigToExpCoeff.symm u).coeff k.1).im /
          Real.sqrt (latticeSpacing N) else 0) := by
  set v : AnalyticCircleSobolev r σ := trigToExpCoeff.symm u
  have hv0 : ∀ n : ℤ, ¬ (-(N : ℤ) ≤ n ∧ n ≤ N) → v.coeff n = 0 := fun n hn ↦ by
    have hnn : ¬ (-(N : ℤ) ≤ -n ∧ -n ≤ N) := by omega
    have hn0 : n ≠ 0 := by omega
    dsimp [v]
    rcases lt_or_gt_of_ne hn0 with hlt | hgt
    · rw [coeff_trigToExpCoeff_symm_of_neg _ hlt, hu n hn, hu (-n) hnn, add_zero, zero_div]
    · rw [coeff_trigToExpCoeff_symm_of_pos _ hgt, hu n hn, hu (-n) hnn, sub_self, mul_zero,
        zero_div]
  have heval (j : LatticeIdx N) :
      evalPaper hr hσ u (latticeSpacing N * j.1) =
        ∑ n ∈ Finset.Icc (-(N : ℤ)) N,
          v.coeff n * (realTrigBasis n (latticeSpacing N * j.1) : ℂ) := by
    have hu_eq : u = trigToExpCoeff v := (trigToExpCoeff.apply_symm_apply u).symm
    rw [hu_eq, evalPaper_trigToExpCoeff]
    exact tsum_eq_sum fun n hn ↦ by
      rw [Finset.mem_Icc] at hn; simp [hv0 n hn]
  have hμ_ne : Real.sqrt (latticeSpacing N) ≠ 0 :=
    (Real.sqrt_pos.2 (latticeSpacing_pos N)).ne'
  let kBot : LatticeIdx N := ⟨-(N : ℤ) - 1, by omega⟩
  have hSite_eq : ∀ (f : ℤ → ℝ) (Tgt : WeightedSeq N r σ),
      (∀ m : LatticeIdx N, Tgt.coeff m =
        if -(N : ℤ) ≤ m.1 then f m.1 / Real.sqrt (latticeSpacing N) else 0) →
      (∀ j : LatticeIdx N, toSiteSeq Tgt j =
        ∑ n ∈ Finset.Icc (-(N : ℤ)) N, f n * realTrigBasis n (latticeSpacing N * j.1)) := by
    intro f Tgt hTgt j
    rw [toSiteSeq_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ kBot),
      hTgt kBot, ite_eq_right (by dsimp [kBot]; omega), zero_mul, zero_add]
    symm
    refine Finset.sum_bij (s := Finset.Icc (-(N : ℤ)) N) (t := Finset.univ.erase kBot)
      (fun n hn ↦ ⟨n, by rw [Finset.mem_Icc] at hn; omega⟩)
      (fun n hn ↦ Finset.mem_erase.2 ⟨fun h ↦ by
        rw [Finset.mem_Icc] at hn
        have := congrArg LatticeIdx.val h; dsimp [kBot] at this; omega, Finset.mem_univ _⟩)
      (fun a _ b _ hab ↦ by simpa using congrArg LatticeIdx.val hab)
      (fun m hm ↦ by
        obtain ⟨hm_ne, _⟩ := Finset.mem_erase.1 hm
        have hm2 := m.2
        have hm_low : -(N : ℤ) ≤ m.1 := by
          by_contra hlt; exact hm_ne (by ext; dsimp [kBot]; omega)
        exact ⟨m.1, Finset.mem_Icc.2 ⟨hm_low, hm2.2⟩, by ext; rfl⟩)
      fun n hn ↦ ?_
    rw [Finset.mem_Icc] at hn
    rw [hTgt ⟨n, by omega⟩, ite_eq_left hn.1,
      ← sqrt_latticeSpacing_mul_realTrigBasis_of_mem_Icc N hn j]
    dsimp; field_simp [hμ_ne]
  let pTarget : WeightedSeq N r σ :=
    ⟨fun m ↦ if -(N : ℤ) ≤ m.1 then (v.coeff m.1).re / Real.sqrt (latticeSpacing N) else 0⟩
  let qTarget : WeightedSeq N r σ :=
    ⟨fun m ↦ if -(N : ℤ) ≤ m.1 then (v.coeff m.1).im / Real.sqrt (latticeSpacing N) else 0⟩
  have hp_eq : (gridEmbed N hr hσ u).1 = pTarget := by
    rw [← ofSiteSeq_toSiteSeq (gridEmbed N hr hσ u).1, ← ofSiteSeq_toSiteSeq pTarget]
    congr 1; ext j
    rw [toSiteSeq_gridEmbed_fst, heval j, Complex.re_sum,
      hSite_eq (fun n ↦ (v.coeff n).re) pTarget (fun _ ↦ rfl) j]
    refine Finset.sum_congr rfl fun n _ ↦ ?_; simp [Complex.mul_re]
  have hq_eq : (gridEmbed N hr hσ u).2 = qTarget := by
    rw [← ofSiteSeq_toSiteSeq (gridEmbed N hr hσ u).2, ← ofSiteSeq_toSiteSeq qTarget]
    congr 1; ext j
    rw [toSiteSeq_gridEmbed_snd, heval j, Complex.im_sum,
      hSite_eq (fun n ↦ (v.coeff n).im) qTarget (fun _ ↦ rfl) j]
    refine Finset.sum_congr rfl fun n _ ↦ ?_; simp [Complex.mul_im]
  exact ⟨congrArg (fun p : WeightedSeq N r σ ↦ p.coeff k) hp_eq,
    congrArg (fun q : WeightedSeq N r σ ↦ q.coeff k) hq_eq⟩

private lemma coeff_trigToExpCoeff_symm_laplacianAnalytic {t r σ : ℝ} (h : t + 2 ≤ r)
    (u : AnalyticCircleSobolev r σ) (n : ℤ) :
    (trigToExpCoeff.symm (laplacianAnalytic h u)).coeff n =
      -((n : ℂ) ^ 2) * (trigToExpCoeff.symm u).coeff n := by
  rw [coeff_trigToExpCoeff_symm, coeff_trigToExpCoeff_symm, coeff_laplacianAnalytic,
    coeff_laplacianAnalytic]
  push_cast
  rcases lt_trichotomy n 0 with hn | rfl | hn
  · simp [hn.not_gt, hn.ne]; ring
  · simp
  · simp [hn]; ring

private lemma aliasing_laplacian_eq_of_cutoff (N : ℕ) {s σ : ℝ} (hs : 1 / 2 < s) (hσ : 0 ≤ σ)
    (a : ℝ) (u : AnalyticCircleSobolev (s + 4) σ) :
    (phaseSymplecticForm N s σ).hamiltonianVectorField
        (fun y ↦ hamHNLS0 N s σ a y - hamH00 y)
        (gridEmbed N hs hσ (AnalyticCircleSobolev.inclusion (by linarith : s ≤ s + 4) le_rfl
          (cutoffModes N u))) =
      (a * latticeSpacing N ^ 2) •
        gridEmbed N hs hσ
          (-(Complex.I / 2) •
            laplacianAnalytic (by linarith : s + 2 ≤ s + 4) (cutoffModes N u)) := by
  set uL := cutoffModes N u
  set uInc := AnalyticCircleSobolev.inclusion (by linarith : s ≤ s + 4) le_rfl uL
  set uLap := -(Complex.I / 2) • laplacianAnalytic (by linarith : s + 2 ≤ s + 4) uL
  have huInc : ∀ n : ℤ, ¬ (-(N : ℤ) ≤ n ∧ n ≤ N) → uInc.coeff n = 0 := fun n hn ↦ by
    simp [uInc, uL, hn]
  have huLap : ∀ n : ℤ, ¬ (-(N : ℤ) ≤ n ∧ n ≤ N) → uLap.coeff n = 0 := fun n hn ↦ by
    simp [uLap, uL, hn]
  have hsymm_inc : ∀ n : ℤ,
      (trigToExpCoeff.symm uInc).coeff n = (trigToExpCoeff.symm uL).coeff n := fun n ↦ by
    rw [coeff_trigToExpCoeff_symm, coeff_trigToExpCoeff_symm]
    simp [uInc]
  have hsymm_lap : ∀ n : ℤ,
      (trigToExpCoeff.symm uLap).coeff n =
        Complex.I * ((n : ℂ) ^ 2 / 2) * (trigToExpCoeff.symm uL).coeff n := fun n ↦ by
    have hsm := congrArg (fun w : AnalyticCircleSobolev s σ ↦ w.coeff n)
      (trigToExpCoeff.symm.map_smul (-(Complex.I / 2))
        (laplacianAnalytic (by linarith : s + 2 ≤ s + 4) uL))
    change (trigToExpCoeff.symm uLap).coeff n = _
    rw [hsm, AnalyticCircleSobolev.coeff_smul, Pi.smul_apply, smul_eq_mul,
      coeff_trigToExpCoeff_symm_laplacianAnalytic]
    ring
  have hIc_re : ∀ (r : ℝ) (c : ℂ), (Complex.I * ((r : ℂ) * c)).re = -r * c.im := fun r c ↦ by
    simp [Complex.mul_re]
  have hIc_im : ∀ (r : ℝ) (c : ℂ), (Complex.I * ((r : ℂ) * c)).im = r * c.re := fun r c ↦ by
    simp [Complex.mul_im]
  rw [hamiltonianVectorField_hamHNLS0_sub_hamH00]
  ext k
  · obtain ⟨_, hq⟩ := coeff_gridEmbed_of_bandlimited N hs hσ huInc k
    obtain ⟨hpL, _⟩ := coeff_gridEmbed_of_bandlimited N hs hσ huLap k
    simp only [PhaseSpace.smul_fst, WeightedSeq.smul_coeff, hpL]
    rw [hq]
    split_ifs with hk
    · rw [hsymm_inc k.1, hsymm_lap k.1,
        show Complex.I * ((k.1 : ℂ) ^ 2 / 2) * (trigToExpCoeff.symm uL).coeff k.1 =
          Complex.I * ((((k.1 : ℝ) ^ 2 / 2 : ℝ) : ℂ) * (trigToExpCoeff.symm uL).coeff k.1) by
          push_cast; ring,
        hIc_re]
      ring
    · ring
  · obtain ⟨hp, _⟩ := coeff_gridEmbed_of_bandlimited N hs hσ huInc k
    obtain ⟨_, hqL⟩ := coeff_gridEmbed_of_bandlimited N hs hσ huLap k
    simp only [PhaseSpace.smul_snd, WeightedSeq.smul_coeff, hqL]
    rw [hp]
    split_ifs with hk
    · rw [hsymm_inc k.1, hsymm_lap k.1,
        show Complex.I * ((k.1 : ℂ) ^ 2 / 2) * (trigToExpCoeff.symm uL).coeff k.1 =
          Complex.I * ((((k.1 : ℝ) ^ 2 / 2 : ℝ) : ℂ) * (trigToExpCoeff.symm uL).coeff k.1) by
          push_cast; ring,
        hIc_im]
      ring
    · ring

/-- Aliasing constant `a √2 C₆(s) / π²` comparing continuous `∂_{xx}` and `(a / 2) (k μ)²`. -/
def nlsAliasingConst (s a : ℝ) : ℝ := a * Real.sqrt 2 * restrictConst s / Real.pi ^ 2

lemma nlsAliasingConst_nonneg {s a : ℝ} (hs : 1 / 2 < s) (ha : 0 ≤ a) :
    0 ≤ nlsAliasingConst s a := by
  have hr := (restrictConst_pos hs).le
  dsimp [nlsAliasingConst]; positivity

/-- Total NLS linear dispersion-plus-aliasing constant in `‖·‖_{s,σ}`. -/
def nlsDispersionConst (s a : ℝ) : ℝ :=
  dispersionRemConst a * (Real.sqrt 2 * restrictConst (s + 4)) + nlsAliasingConst s a

lemma nlsDispersionConst_nonneg {s a : ℝ} (hs : 1 / 2 < s) (ha : 0 ≤ a) :
    0 ≤ nlsDispersionConst s a := by
  have hd := dispersionRemConst_nonneg ha
  have hr := (restrictConst_pos (by linarith : 1 / 2 < s + 4)).le
  have ha' := nlsAliasingConst_nonneg hs ha
  dsimp [nlsDispersionConst]; positivity

/-- Aliasing residual bound:
`X_{H_{NLS,0} - H₀₀}(gridEmbed u) - (a μ²) • gridEmbed (-(i/2) ∂_{xx} u)`
is `O(a μ⁴ ‖u‖_{s+4,σ})` in `PhaseSpace N s σ` (`(4.3)`–`(4.8)`). -/
theorem norm_hamiltonianVectorField_hamHNLS0_sub_hamH00_gridEmbed_sub_laplacian_le (N : ℕ)
    {s σ a : ℝ} (hs : 1 / 2 < s) (hσ : 0 ≤ σ) (ha : 0 ≤ a)
    (u : AnalyticCircleSobolev (s + 4) σ) :
    ‖(phaseSymplecticForm N s σ).hamiltonianVectorField
        (fun y ↦ hamHNLS0 N s σ a y - hamH00 y)
        (gridEmbed N hs hσ (AnalyticCircleSobolev.inclusion (by linarith : s ≤ s + 4) le_rfl u)) -
      (a * latticeSpacing N ^ 2) •
        gridEmbed N hs hσ (-(Complex.I / 2) • laplacianAnalytic (by linarith : s + 2 ≤ s + 4) u)‖ ≤
      nlsAliasingConst s a * latticeSpacing N ^ 4 * ‖u‖ := by
  let inc := AnalyticCircleSobolev.inclusion (t := s) (s := s + 4) (τ := σ) (σ := σ)
    (by linarith) le_rfl
  let lap := laplacianAnalytic (t := s) (r := s + 4) (σ := σ) (by linarith)
  let uL := cutoffModes N u
  let uH := tailModes N u
  have hu_split : u = uL + uH := (cutoffModes_add_tailModes N u).symm
  have hX_lin : ∀ w₁ w₂ : PhaseSpace N s σ,
      (phaseSymplecticForm N s σ).hamiltonianVectorField
        (fun y ↦ hamHNLS0 N s σ a y - hamH00 y) (w₁ + w₂) =
      (phaseSymplecticForm N s σ).hamiltonianVectorField
        (fun y ↦ hamHNLS0 N s σ a y - hamH00 y) w₁ +
      (phaseSymplecticForm N s σ).hamiltonianVectorField
        (fun y ↦ hamHNLS0 N s σ a y - hamH00 y) w₂ := fun w₁ w₂ ↦ by
    rw [hamiltonianVectorField_hamHNLS0_sub_hamH00, hamiltonianVectorField_hamHNLS0_sub_hamH00,
      hamiltonianVectorField_hamHNLS0_sub_hamH00]
    ext k <;> simp only [PhaseSpace.add_fst, PhaseSpace.add_snd, WeightedSeq.add_coeff] <;> ring
  have hcut := aliasing_laplacian_eq_of_cutoff N hs hσ a u
  have hdiff :
      (phaseSymplecticForm N s σ).hamiltonianVectorField
          (fun y ↦ hamHNLS0 N s σ a y - hamH00 y) (gridEmbed N hs hσ (inc u)) -
        (a * latticeSpacing N ^ 2) • gridEmbed N hs hσ (-(Complex.I / 2) • lap u) =
      (phaseSymplecticForm N s σ).hamiltonianVectorField
          (fun y ↦ hamHNLS0 N s σ a y - hamH00 y) (gridEmbed N hs hσ (inc uH)) -
        (a * latticeSpacing N ^ 2) • gridEmbed N hs hσ (-(Complex.I / 2) • lap uH) := by
    conv_lhs => rw [hu_split, map_add, map_add, hX_lin, map_add, smul_add, map_add, smul_add]
    rw [hcut]; abel
  have hm_bd : ∀ k : LatticeIdx N,
      |(a / 2) * ((k.1 : ℝ) * latticeSpacing N) ^ 2| ≤
        (a / 2 * Real.pi ^ 2) * (latticeSpacing N * modeBracket k.1) ^ (0 : ℝ) := fun k ↦ by
    have hk := k.2
    have hkle : |(k.1 : ℝ)| ≤ (N : ℝ) + 1 := abs_le.2
      ⟨by exact_mod_cast (by omega : -((N : ℤ) + 1) ≤ k.1),
       by exact_mod_cast (by omega : k.1 ≤ (N : ℤ) + 1)⟩
    have hmul : |(k.1 : ℝ) * latticeSpacing N| ≤ Real.pi := by
      rw [abs_mul, abs_of_pos (latticeSpacing_pos N), latticeSpacing_def]
      calc |(k.1 : ℝ)| * (Real.pi / ((N : ℝ) + 1))
          ≤ ((N : ℝ) + 1) * (Real.pi / ((N : ℝ) + 1)) := by gcongr
        _ = Real.pi := by field_simp [(by positivity : (N : ℝ) + 1 ≠ 0)]
    have hsq : ((k.1 : ℝ) * latticeSpacing N) ^ 2 ≤ Real.pi ^ 2 := by
      rw [← sq_abs ((k.1 : ℝ) * latticeSpacing N)]; exact pow_le_pow_left₀ (abs_nonneg _) hmul 2
    rw [abs_of_nonneg (by positivity), Real.rpow_zero, mul_one]
    nlinarith
  have h1 : ‖(phaseSymplecticForm N s σ).hamiltonianVectorField
        (fun y ↦ hamHNLS0 N s σ a y - hamH00 y) (gridEmbed N hs hσ (inc uH))‖ ≤
      (a / (2 * Real.pi ^ 2)) * Real.sqrt 2 * restrictConst s * latticeSpacing N ^ 4 * ‖u‖ := by
    have hdiag := norm_phaseCast_diagRotPhase_le (by positivity : 0 ≤ a / 2 * Real.pi ^ 2)
      (fun k ↦ (a / 2) * ((k.1 : ℝ) * latticeSpacing N) ^ 2) hm_bd (gridEmbed N hs hσ (inc uH))
    have hnorm_eq : ‖(phaseSymplecticForm N s σ).hamiltonianVectorField
          (fun y ↦ hamHNLS0 N s σ a y - hamH00 y) (gridEmbed N hs hσ (inc uH))‖ =
        ‖phaseCast N s σ (s - 0) σ (diagRotPhase N s σ
          (fun k ↦ (a / 2) * ((k.1 : ℝ) * latticeSpacing N) ^ 2)
          (gridEmbed N hs hσ (inc uH)))‖ := by
      have hX : (phaseSymplecticForm N s σ).hamiltonianVectorField
          (fun y ↦ hamHNLS0 N s σ a y - hamH00 y) (gridEmbed N hs hσ (inc uH)) =
          diagRotPhase N s σ (fun k ↦ (a / 2) * ((k.1 : ℝ) * latticeSpacing N) ^ 2)
            (gridEmbed N hs hσ (inc uH)) := by
        rw [hamiltonianVectorField_hamHNLS0_sub_hamH00]
        ext k <;> simp [diagRotPhase_fst_coeff, diagRotPhase_snd_coeff]
      rw [hX, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), PhaseSpace.norm_sq_eq,
        PhaseSpace.norm_sq_eq, WeightedSeq.norm_sq_eq, WeightedSeq.norm_sq_eq,
        WeightedSeq.norm_sq_eq, WeightedSeq.norm_sq_eq]
      simp [sub_zero]
    rw [hnorm_eq]
    rw [Real.rpow_zero, mul_one] at hdiag
    have hinc := norm_inclusion_tailModes_le N (t := s) (r := s + 4) (by linarith) u
    have hemb := norm_gridEmbed_le N hs hσ (inc uH)
    have hr := (restrictConst_pos hs).le
    have hpow4 :
        (latticeSpacing N / Real.pi) ^ (s + 4 - s) = latticeSpacing N ^ 4 / Real.pi ^ 4 := by
      rw [show s + 4 - s = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, div_pow]
    rw [hpow4] at hinc
    calc _ ≤ (a / 2 * Real.pi ^ 2) * ‖gridEmbed N hs hσ (inc uH)‖ := hdiag
      _ ≤ (a / 2 * Real.pi ^ 2) * (Real.sqrt 2 * restrictConst s * ‖inc uH‖) := by gcongr
      _ ≤ (a / 2 * Real.pi ^ 2) * (Real.sqrt 2 * restrictConst s *
            ((latticeSpacing N ^ 4 / Real.pi ^ 4) * ‖u‖)) := by gcongr
      _ = (a / (2 * Real.pi ^ 2)) * Real.sqrt 2 * restrictConst s *
            latticeSpacing N ^ 4 * ‖u‖ := by field_simp [Real.pi_ne_zero]
  have h2 : ‖(a * latticeSpacing N ^ 2) • gridEmbed N hs hσ (-(Complex.I / 2) • lap uH)‖ ≤
      (a / (2 * Real.pi ^ 2)) * Real.sqrt 2 * restrictConst s * latticeSpacing N ^ 4 * ‖u‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have hemb := norm_gridEmbed_le N hs hσ (-(Complex.I / 2) • lap uH)
    have hr := (restrictConst_pos hs).le
    have hsm : ‖-(Complex.I / 2) • lap uH‖ = (1 / 2 : ℝ) * ‖lap uH‖ := by
      rw [norm_smul, norm_neg, norm_div, Complex.norm_I, Complex.norm_ofNat]
    have hlap := norm_laplacianAnalytic_le_inclusion (t := s) (r := s + 4) (by linarith) uH
    have hinc0 := norm_inclusion_tailModes_le N (t := s + 2) (r := s + 4) (by linarith) u
    have hpow2 : (latticeSpacing N / Real.pi) ^ (s + 4 - (s + 2)) =
        latticeSpacing N ^ 2 / Real.pi ^ 2 := by
      rw [show s + 4 - (s + 2) = (2 : ℝ) by ring, Real.rpow_two, div_pow]
    have hinc : ‖AnalyticCircleSobolev.inclusion (by linarith : s + 2 ≤ s + 4) le_rfl
        (tailModes N u)‖ ≤ (latticeSpacing N ^ 2 / Real.pi ^ 2) * ‖u‖ :=
      hinc0.trans_eq (by rw [hpow2])
    calc (a * latticeSpacing N ^ 2) * ‖gridEmbed N hs hσ (-(Complex.I / 2) • lap uH)‖
        ≤ (a * latticeSpacing N ^ 2) * (Real.sqrt 2 * restrictConst s *
            ((1 / 2 : ℝ) * ‖lap uH‖)) := by
          rw [← hsm]; gcongr
      _ ≤ (a * latticeSpacing N ^ 2) * (Real.sqrt 2 * restrictConst s *
            ((1 / 2 : ℝ) * ((latticeSpacing N ^ 2 / Real.pi ^ 2) * ‖u‖))) := by
          gcongr
          exact hlap.trans hinc
      _ = (a / (2 * Real.pi ^ 2)) * Real.sqrt 2 * restrictConst s *
            latticeSpacing N ^ 4 * ‖u‖ := by field_simp [Real.pi_ne_zero]
  rw [hdiff]
  calc _ ≤ ‖(phaseSymplecticForm N s σ).hamiltonianVectorField
          (fun y ↦ hamHNLS0 N s σ a y - hamH00 y) (gridEmbed N hs hσ (inc uH))‖ +
        ‖(a * latticeSpacing N ^ 2) • gridEmbed N hs hσ (-(Complex.I / 2) • lap uH)‖ :=
        norm_sub_le _ _
    _ ≤ _ := add_le_add h1 h2 |>.trans_eq (by dsimp [nlsAliasingConst]; ring)

/-- Combined dispersion + aliasing residual bound comparing `X_{H₀^{res}}(gridEmbed u)` with
`X_{H₀₀}(gridEmbed u) + (a μ²) • gridEmbed (-(i/2) ∂_{xx} u)` in `PhaseSpace N s σ`. -/
theorem norm_hamiltonianVectorField_hamH0Rescaled_sub_gridEmbed_le (N : ℕ) {s σ a : ℝ}
    (hs : 1 / 2 < s) (hσ : 0 ≤ σ) (ha : 0 ≤ a) (u : AnalyticCircleSobolev (s + 4) σ) :
    ‖(phaseSymplecticForm N s σ).hamiltonianVectorField (hamH0Rescaled N s σ a ha)
          (gridEmbed N hs hσ
            (AnalyticCircleSobolev.inclusion (by linarith : s ≤ s + 4) le_rfl u)) -
        ((phaseSymplecticForm N s σ).hamiltonianVectorField hamH00
            (gridEmbed N hs hσ
              (AnalyticCircleSobolev.inclusion (by linarith : s ≤ s + 4) le_rfl u)) +
          (a * latticeSpacing N ^ 2) •
            gridEmbed N hs hσ
              (-(Complex.I / 2) • laplacianAnalytic (by linarith : s + 2 ≤ s + 4) u))‖ ≤
      nlsDispersionConst s a * latticeSpacing N ^ 4 * ‖u‖ := by
  have hs4 : 1 / 2 < s + 4 := by linarith
  let z4 := gridEmbed N hs4 hσ u
  let zs := gridEmbed N hs hσ (AnalyticCircleSobolev.inclusion (by linarith : s ≤ s + 4) le_rfl u)
  have hcast_zs : phaseCast N (s + 4) σ s σ z4 = zs :=
    phaseCast_gridEmbed N hs hσ (by linarith) le_rfl u
  have hX_cast :
      (phaseSymplecticForm N s σ).hamiltonianVectorField (hamH0Rescaled N s σ a ha) zs -
        (phaseSymplecticForm N s σ).hamiltonianVectorField (hamHNLS0 N s σ a) zs =
      phaseCast N (s + 4) σ s σ
        ((phaseSymplecticForm N (s + 4) σ).hamiltonianVectorField
          (fun y ↦ hamH0Rescaled N (s + 4) σ a ha y - hamHNLS0 N (s + 4) σ a y) z4) := by
    have hsub1 := (phaseSymplecticForm N (s + 4) σ).hamiltonianVectorField_sub
      ((contDiff_hamH0Rescaled N (s + 4) σ a ha).differentiable (by simp) z4)
      ((contDiff_hamHNLS0 N (s + 4) σ a).differentiable (by simp) z4)
    have h1 := hamiltonianVectorField_phaseCast
      (F := hamH0Rescaled N (s + 4) σ a ha)
      ((contDiff_hamH0Rescaled N s σ a ha).differentiable (by simp))
      (fun y ↦ by simp only [hamH0Rescaled_eq_sum_coeff, phaseCast_fst, phaseCast_snd,
        weightedCast_coeff]) z4
    have h2 := hamiltonianVectorField_phaseCast
      (F := hamHNLS0 N (s + 4) σ a)
      ((contDiff_hamHNLS0 N s σ a).differentiable (by simp))
      (fun y ↦ by simp only [hamHNLS0_def, phaseCast_fst, phaseCast_snd,
        weightedCast_coeff]) z4
    rw [show (fun y ↦ hamH0Rescaled N (s + 4) σ a ha y - hamHNLS0 N (s + 4) σ a y) =
      hamH0Rescaled N (s + 4) σ a ha - hamHNLS0 N (s + 4) σ a from rfl, hsub1, map_sub,
      h1, h2, hcast_zs]
  have hpart1 :
      ‖(phaseSymplecticForm N s σ).hamiltonianVectorField (hamH0Rescaled N s σ a ha) zs -
        (phaseSymplecticForm N s σ).hamiltonianVectorField (hamHNLS0 N s σ a) zs‖ ≤
      dispersionRemConst a * (Real.sqrt 2 * restrictConst (s + 4)) *
        latticeSpacing N ^ 4 * ‖u‖ := by
    rw [hX_cast]
    calc _ ≤ dispersionRemConst a * latticeSpacing N ^ 4 * ‖z4‖ :=
          norm_phaseCast_hamiltonianVectorField_hamH0Rescaled_sub_hamHNLS0_le N ha z4
      _ ≤ dispersionRemConst a * latticeSpacing N ^ 4 *
            (Real.sqrt 2 * restrictConst (s + 4) * ‖u‖) := by
          gcongr
          · exact mul_nonneg (dispersionRemConst_nonneg ha) (pow_nonneg (latticeSpacing_pos N).le 4)
          · exact norm_gridEmbed_le N hs4 hσ u
      _ = dispersionRemConst a * (Real.sqrt 2 * restrictConst (s + 4)) *
            latticeSpacing N ^ 4 * ‖u‖ := by ring
  have hX_split : (phaseSymplecticForm N s σ).hamiltonianVectorField (hamHNLS0 N s σ a) zs -
        (phaseSymplecticForm N s σ).hamiltonianVectorField hamH00 zs =
      (phaseSymplecticForm N s σ).hamiltonianVectorField
        (fun y ↦ hamHNLS0 N s σ a y - hamH00 y) zs := by
    symm
    exact (phaseSymplecticForm N s σ).hamiltonianVectorField_sub
      ((contDiff_hamHNLS0 N s σ a).differentiable (by simp) zs)
      (contDiff_hamH00.differentiable (by simp) zs)
  have hpart2 := norm_hamiltonianVectorField_hamHNLS0_sub_hamH00_gridEmbed_sub_laplacian_le
    N hs hσ ha u
  have htri :
      (phaseSymplecticForm N s σ).hamiltonianVectorField (hamH0Rescaled N s σ a ha) zs -
        ((phaseSymplecticForm N s σ).hamiltonianVectorField hamH00 zs +
          (a * latticeSpacing N ^ 2) • gridEmbed N hs hσ
            (-(Complex.I / 2) • laplacianAnalytic (by linarith : s + 2 ≤ s + 4) u)) =
      ((phaseSymplecticForm N s σ).hamiltonianVectorField (hamH0Rescaled N s σ a ha) zs -
        (phaseSymplecticForm N s σ).hamiltonianVectorField (hamHNLS0 N s σ a) zs) +
      ((phaseSymplecticForm N s σ).hamiltonianVectorField
          (fun y ↦ hamHNLS0 N s σ a y - hamH00 y) zs -
        (a * latticeSpacing N ^ 2) • gridEmbed N hs hσ
          (-(Complex.I / 2) • laplacianAnalytic (by linarith : s + 2 ≤ s + 4) u)) := by
    rw [← hX_split]; abel
  rw [htri]
  exact (norm_add_le _ _).trans ((add_le_add hpart1 hpart2).trans_eq
    (by dsimp [nlsDispersionConst]; ring))

end GridEmbedAndAliasing

section NLSApproxAnsatz

/-- Unscaled `O(1)` NLS lattice ansatz `z^a(t) = gridEmbed (e^{i t} φ(a μ² t))` from `(2.15)`. -/
def nlsZApprox (N : ℕ) {r σ : ℝ} (hr : 1 / 2 < r) (hσ : 0 ≤ σ)
    (a : ℝ) (φ_sob : ℝ → AnalyticCircleSobolev r σ) (t : ℝ) : PhaseSpace N r σ :=
  gridEmbed N hr hσ (Complex.exp (Complex.I * t) • φ_sob (a * latticeSpacing N ^ 2 * t))

/-- Scaled `O(μ)` NLS lattice ansatz `ψ^a(t) = μ z^a(t)` from `(4.4)` (`z(0) = μ z^a(0)`). -/
def nlsPsiApprox (N : ℕ) {r σ : ℝ} (hr : 1 / 2 < r) (hσ : 0 ≤ σ)
    (a : ℝ) (φ_sob : ℝ → AnalyticCircleSobolev r σ) (t : ℝ) : PhaseSpace N r σ :=
  latticeSpacing N • nlsZApprox N hr hσ a φ_sob t

lemma nlsZApprox_def (N : ℕ) {r σ : ℝ} (hr : 1 / 2 < r) (hσ : 0 ≤ σ)
    (a : ℝ) (φ_sob : ℝ → AnalyticCircleSobolev r σ) (t : ℝ) :
    nlsZApprox N hr hσ a φ_sob t =
      gridEmbed N hr hσ (Complex.exp (Complex.I * t) • φ_sob (a * latticeSpacing N ^ 2 * t)) := by
  rfl

lemma nlsPsiApprox_def (N : ℕ) {r σ : ℝ} (hr : 1 / 2 < r) (hσ : 0 ≤ σ)
    (a : ℝ) (φ_sob : ℝ → AnalyticCircleSobolev r σ) (t : ℝ) :
    nlsPsiApprox N hr hσ a φ_sob t = latticeSpacing N • nlsZApprox N hr hσ a φ_sob t := by rfl

lemma nlsPsiApprox_zero (N : ℕ) {r σ : ℝ} (hr : 1 / 2 < r) (hσ : 0 ≤ σ)
    (a : ℝ) (φ_sob : ℝ → AnalyticCircleSobolev r σ) :
    nlsPsiApprox N hr hσ a φ_sob 0 = latticeSpacing N • gridEmbed N hr hσ (φ_sob 0) := by
  simp [nlsPsiApprox_def, nlsZApprox_def]

lemma nlsZApprox_eq_harmonicFlow (N : ℕ) {r σ : ℝ} (hr : 1 / 2 < r) (hσ : 0 ≤ σ)
    (a : ℝ) (φ_sob : ℝ → AnalyticCircleSobolev r σ) (t : ℝ) :
    nlsZApprox N hr hσ a φ_sob t =
      harmonicFlow N r σ t (gridEmbed N hr hσ (φ_sob (a * latticeSpacing N ^ 2 * t))) := by
  rw [nlsZApprox_def, harmonicFlow_gridEmbed]

lemma nlsPsiApprox_eq_harmonicFlow (N : ℕ) {r σ : ℝ} (hr : 1 / 2 < r) (hσ : 0 ≤ σ)
    (a : ℝ) (φ_sob : ℝ → AnalyticCircleSobolev r σ) (t : ℝ) :
    nlsPsiApprox N hr hσ a φ_sob t =
      harmonicFlow N r σ t
        (latticeSpacing N • gridEmbed N hr hσ (φ_sob (a * latticeSpacing N ^ 2 * t))) := by
  rw [nlsPsiApprox_def, nlsZApprox_eq_harmonicFlow, map_smul]

lemma phaseCast_nlsPsiApprox (N : ℕ) {r₁ r₂ σ₁ σ₂ : ℝ} (hr₁ : 1 / 2 < r₁) (hσ₁ : 0 ≤ σ₁)
    (hr : r₁ ≤ r₂) (hσ : σ₁ ≤ σ₂) (a : ℝ) (φ_sob : ℝ → AnalyticCircleSobolev r₂ σ₂) (t : ℝ) :
    phaseCast N r₂ σ₂ r₁ σ₁
        (nlsPsiApprox N (hr₁.trans_le hr) (hσ₁.trans hσ) a φ_sob t) =
      nlsPsiApprox N hr₁ hσ₁ a (fun τ ↦ AnalyticCircleSobolev.inclusion hr hσ (φ_sob τ)) t := by
  rw [nlsPsiApprox_def, nlsPsiApprox_def, map_smul, nlsZApprox_def, nlsZApprox_def,
    phaseCast_gridEmbed, map_smul]

theorem isSkewSymmetric_nlsZApprox_of_isOdd (N : ℕ) {r σ : ℝ} (hr : 1 / 2 < r) (hσ : 0 ≤ σ)
    (a : ℝ) {φ_sob : ℝ → AnalyticCircleSobolev r σ} (t : ℝ)
    (hodd : IsOddAnalytic (φ_sob (a * latticeSpacing N ^ 2 * t))) :
    IsSkewSymmetric (nlsZApprox N hr hσ a φ_sob t) := by
  refine isSkewSymmetric_gridEmbed_of_isOdd hr hσ ((isOddAnalytic_def _).2 fun k ↦ ?_)
  simp only [AnalyticCircleSobolev.coeff_smul, Pi.smul_apply, smul_eq_mul,
    (isOddAnalytic_def _).1 hodd k, mul_neg]

theorem isSkewSymmetric_nlsPsiApprox_of_isOdd (N : ℕ) {r σ : ℝ} (hr : 1 / 2 < r) (hσ : 0 ≤ σ)
    (a : ℝ) {φ_sob : ℝ → AnalyticCircleSobolev r σ} (t : ℝ)
    (hodd : IsOddAnalytic (φ_sob (a * latticeSpacing N ^ 2 * t))) :
    IsSkewSymmetric (nlsPsiApprox N hr hσ a φ_sob t) := by
  have hz := isSkewSymmetric_nlsZApprox_of_isOdd N hr hσ a t hodd
  rw [isSkewSymmetric_def] at hz ⊢
  intro j
  rw [nlsPsiApprox_def]
  simp [PhaseSpace.smul_fst, PhaseSpace.smul_snd, toSiteSeq_smul, (hz j).1, (hz j).2]

theorem norm_nlsZApprox_le (N : ℕ) {r σ : ℝ} (hr : 1 / 2 < r) (hσ : 0 ≤ σ)
    (a : ℝ) (φ_sob : ℝ → AnalyticCircleSobolev r σ) (t : ℝ) :
    ‖nlsZApprox N hr hσ a φ_sob t‖ ≤
      Real.sqrt 2 * restrictConst r * ‖φ_sob (a * latticeSpacing N ^ 2 * t)‖ := by
  rw [nlsZApprox_def]
  refine (norm_gridEmbed_le N hr hσ _).trans_eq ?_
  rw [norm_smul, mul_comm Complex.I (t : ℂ), Complex.norm_exp_ofReal_mul_I, one_mul]

theorem norm_nlsPsiApprox_le (N : ℕ) {r σ : ℝ} (hr : 1 / 2 < r) (hσ : 0 ≤ σ)
    (a : ℝ) (φ_sob : ℝ → AnalyticCircleSobolev r σ) (t : ℝ) :
    ‖nlsPsiApprox N hr hσ a φ_sob t‖ ≤
      Real.sqrt 2 * restrictConst r * latticeSpacing N *
        ‖φ_sob (a * latticeSpacing N ^ 2 * t)‖ := by
  rw [nlsPsiApprox_def, norm_smul, Real.norm_of_nonneg (latticeSpacing_pos N).le]
  exact (mul_le_mul_of_nonneg_left (norm_nlsZApprox_le N hr hσ a φ_sob t)
    (latticeSpacing_pos N).le).trans_eq (by ring)

private lemma eq_of_forall_toPsiSite {N : ℕ} {s σ : ℝ} {u v : PhaseSpace N s σ}
    (h : ∀ j : LatticeIdx N, toPsiSite u j = toPsiSite v j) : u = v := by
  have hsite : ∀ j : LatticeIdx N,
      toSiteSeq u.1 j = toSiteSeq v.1 j ∧ toSiteSeq u.2 j = toSiteSeq v.2 j := fun j ↦ by
    have hj := congrArg (· * (Real.sqrt 2 : ℂ)) (h j)
    rw [toPsiSite_eq_toXiSite, toPsiSite_eq_toXiSite, toXiSite_def, toXiSite_def] at hj
    have hsq : (Real.sqrt 2 : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 zero_lt_two).ne'
    rw [div_mul_cancel₀ _ hsq, div_mul_cancel₀ _ hsq] at hj
    exact ⟨by simpa using congrArg Complex.re hj, by simpa using congrArg Complex.im hj⟩
  have h1 : u.1 = v.1 := by
    rw [← ofSiteSeq_toSiteSeq u.1, ← ofSiteSeq_toSiteSeq v.1]
    congr 1; ext j; exact (hsite j).1
  have h2 : u.2 = v.2 := by
    rw [← ofSiteSeq_toSiteSeq u.2, ← ofSiteSeq_toSiteSeq v.2]
    congr 1; ext j; exact (hsite j).2
  exact PhaseSpace.ext h1 h2

private lemma analyticCubic_cexp_smul {r σ : ℝ} (hr : 1 / 2 < r) (hσ : 0 ≤ σ) (t : ℝ)
    (u : AnalyticCircleSobolev r σ) :
    analyticCubic hr hσ (Complex.exp (Complex.I * t) • u) =
      Complex.exp (Complex.I * t) • analyticCubic hr hσ u := by
  apply evalPaper_injective hr hσ; ext x
  rw [evalPaper_analyticCubic, evalPaper_smul, evalPaper_smul, evalPaper_analyticCubic,
    norm_mul, mul_comm Complex.I (t : ℂ), Complex.norm_exp_ofReal_mul_I, one_mul]
  ring

/-- Exact cubic normal-form matching between `X_{Z₀}(μ gridEmbed u)` and the continuous cubic
NLS nonlinearity `(a μ²) • μ gridEmbed ((i γ) analyticCubic u)` (`(4.1)`/`(4.6)`). -/
theorem hamiltonianVectorField_hamZ0_gridEmbed (N : ℕ) {r σ : ℝ} (hr : 1 / 2 < r) (hσ : 0 ≤ σ)
    {a : ℝ} (ha : a ≠ 0) (α β : ℝ) (u : AnalyticCircleSobolev r σ) :
    (phaseSymplecticForm N r σ).hamiltonianVectorField (hamZ0 α β)
        (latticeSpacing N • gridEmbed N hr hσ u) =
      (a * latticeSpacing N ^ 2) • (latticeSpacing N • gridEmbed N hr hσ
        ((Complex.I * (nlsGamma a α β : ℂ)) • analyticCubic hr hσ u)) := by
  apply eq_of_forall_toPsiSite; intro j
  have hμ : latticeSpacing N ≠ 0 := latticeSpacing_ne_zero N
  have haγ : (a : ℂ) * (nlsGamma a α β : ℂ) = (nlsGammaTilde α β : ℂ) := by
    rw [nlsGamma_def, Complex.ofReal_div]
    field_simp [Complex.ofReal_ne_zero.2 ha]
  rw [toPsiSite_hamiltonianVectorField_hamZ0, toPsiSite_smul, toPsiSite_smul, toPsiSite_smul,
    toPsiSite_gridEmbed, toPsiSite_gridEmbed, evalPaper_smul, evalPaper_analyticCubic,
    norm_mul, Complex.norm_real, Real.norm_of_nonneg (latticeSpacing_pos N).le, norm_div,
    Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, div_pow,
    Real.sq_sqrt zero_le_two]
  push_cast
  rw [← haγ]
  ring

/-- Dispersion-plus-aliasing residual `nlsDispErr` along `ψ^a(t)` (`(4.9)`). -/
def nlsDispErr (N : ℕ) {s σ : ℝ} (hs : 1 / 2 < s) (hσ : 0 ≤ σ) {a : ℝ} (ha : 0 ≤ a)
    (φ_sob : ℝ → AnalyticCircleSobolev (s + 4) σ) (t : ℝ) : PhaseSpace N s σ :=
  let uτ := φ_sob (a * latticeSpacing N ^ 2 * t)
  let zt := gridEmbed N hs hσ (Complex.exp (Complex.I * t) •
    AnalyticCircleSobolev.inclusion (by linarith : s ≤ s + 4) le_rfl uτ)
  let ψt := latticeSpacing N • zt
  (phaseSymplecticForm N s σ).hamiltonianVectorField (hamH0Rescaled N s σ a ha) ψt -
    ((phaseSymplecticForm N s σ).hamiltonianVectorField hamH00 ψt +
      (a * latticeSpacing N ^ 2) • (latticeSpacing N • gridEmbed N hs hσ
        (-(Complex.I / 2) • laplacianAnalytic (by linarith : s + 2 ≤ s + 4)
          (Complex.exp (Complex.I * t) • uτ))))

/-- Uniform `O(a μ⁵)` bound on `nlsDispErr` for all `s > 1/2`, `σ ≥ 0`, `a ≥ 0` (`(4.11)`). -/
theorem norm_nlsDispErr_le (N : ℕ) {s σ : ℝ} (hs : 1 / 2 < s) (hσ : 0 ≤ σ) {a : ℝ} (ha : 0 ≤ a)
    (φ_sob : ℝ → AnalyticCircleSobolev (s + 4) σ) (t : ℝ) :
    ‖nlsDispErr N hs hσ ha φ_sob t‖ ≤
      nlsDispersionConst s a * latticeSpacing N ^ 5 * ‖φ_sob (a * latticeSpacing N ^ 2 * t)‖ := by
  let u := Complex.exp (Complex.I * t) • φ_sob (a * latticeSpacing N ^ 2 * t)
  let inc_u := AnalyticCircleSobolev.inclusion (by linarith : s ≤ s + 4) le_rfl u
  have hinc_eq : inc_u = Complex.exp (Complex.I * t) •
      AnalyticCircleSobolev.inclusion (by linarith : s ≤ s + 4) le_rfl
        (φ_sob (a * latticeSpacing N ^ 2 * t)) := by
    ext k; simp [u, inc_u]
  have hlin1 : (phaseSymplecticForm N s σ).hamiltonianVectorField (hamH0Rescaled N s σ a ha)
      (latticeSpacing N • gridEmbed N hs hσ inc_u) =
      latticeSpacing N • ((phaseSymplecticForm N s σ).hamiltonianVectorField
        (hamH0Rescaled N s σ a ha) (gridEmbed N hs hσ inc_u)) := by
    rw [hamiltonianVectorField_hamH0Rescaled, hamiltonianVectorField_hamH0Rescaled]
    ext k <;> simp only [PhaseSpace.smul_fst, PhaseSpace.smul_snd, WeightedSeq.smul_coeff] <;> ring
  have hlin2 : (phaseSymplecticForm N s σ).hamiltonianVectorField hamH00
      (latticeSpacing N • gridEmbed N hs hσ inc_u) =
      latticeSpacing N • ((phaseSymplecticForm N s σ).hamiltonianVectorField hamH00
        (gridEmbed N hs hσ inc_u)) := by
    rw [hamiltonianVectorField_hamH00, hamiltonianVectorField_hamH00]
    ext k
    · simp only [PhaseSpace.smul_fst, PhaseSpace.smul_snd, WeightedSeq.neg_coeff,
        WeightedSeq.smul_coeff]; ring
    · simp only [PhaseSpace.smul_fst, PhaseSpace.smul_snd, WeightedSeq.smul_coeff]
  have herr : nlsDispErr N hs hσ ha φ_sob t =
      latticeSpacing N • ((phaseSymplecticForm N s σ).hamiltonianVectorField
          (hamH0Rescaled N s σ a ha) (gridEmbed N hs hσ inc_u) -
        ((phaseSymplecticForm N s σ).hamiltonianVectorField hamH00 (gridEmbed N hs hσ inc_u) +
          (a * latticeSpacing N ^ 2) • gridEmbed N hs hσ
            (-(Complex.I / 2) • laplacianAnalytic (by linarith : s + 2 ≤ s + 4) u))) := by
    rw [nlsDispErr, ← hinc_eq, hlin1, hlin2, smul_sub, smul_add, smul_comm (latticeSpacing N)]
  rw [herr, norm_smul, Real.norm_of_nonneg (latticeSpacing_pos N).le]
  have hbd := norm_hamiltonianVectorField_hamH0Rescaled_sub_gridEmbed_le N hs hσ ha u
  have hun : ‖u‖ = ‖φ_sob (a * latticeSpacing N ^ 2 * t)‖ := by
    dsimp [u]; rw [norm_smul, mul_comm Complex.I (t : ℂ), Complex.norm_exp_ofReal_mul_I, one_mul]
  rw [hun] at hbd
  calc latticeSpacing N * ‖_‖
      ≤ latticeSpacing N * (nlsDispersionConst s a * latticeSpacing N ^ 4 *
          ‖φ_sob (a * latticeSpacing N ^ 2 * t)‖) :=
        mul_le_mul_of_nonneg_left hbd (latticeSpacing_pos N).le
    _ = nlsDispersionConst s a * latticeSpacing N ^ 5 *
          ‖φ_sob (a * latticeSpacing N ^ 2 * t)‖ := by ring

/-- Exact ODE `(4.9)` for `ψ^a(t) = μ • nlsZApprox`:
`d/dt ψ^a(t) = X_{H₀^{res}}(ψ^a t) + X_{Z₀}(ψ^a t) - nlsDispErr t` for `τ = a μ² t ∈ [-T₀, T₀]`. -/
theorem hasDerivAt_nlsPsiApprox (N : ℕ) {s σ a α β T₀ : ℝ} (hs : 1 / 2 < s) (hσ : 0 ≤ σ)
    (ha : 0 < a) (φ_sob : ℝ → AnalyticCircleSobolev (s + 4) σ)
    (hder : ∀ τ ∈ Set.Icc (-T₀) T₀, HasDerivAt
      (fun τ' ↦ AnalyticCircleSobolev.inclusion (by linarith : (s + 2) ≤ s + 4) le_rfl (φ_sob τ'))
      (-(Complex.I / 2) • laplacianAnalytic (by linarith : (s + 2) + 2 ≤ s + 4) (φ_sob τ) +
        (Complex.I * (nlsGamma a α β : ℂ)) •
          AnalyticCircleSobolev.inclusion (by linarith : s + 2 ≤ s + 4) le_rfl
            (analyticCubic (by linarith : 1 / 2 < s + 4) hσ (φ_sob τ))) τ)
    {t : ℝ} (ht : a * latticeSpacing N ^ 2 * t ∈ Set.Icc (-T₀) T₀) :
    HasDerivAt
      (nlsPsiApprox N hs hσ a fun τ ↦ AnalyticCircleSobolev.inclusion (by linarith : s ≤ s + 4)
        le_rfl (φ_sob τ))
      ((phaseSymplecticForm N s σ).hamiltonianVectorField (hamH0Rescaled N s σ a ha.le)
          (nlsPsiApprox N hs hσ a (fun τ ↦ AnalyticCircleSobolev.inclusion (by linarith : s ≤ s + 4)
            le_rfl (φ_sob τ)) t) +
        (phaseSymplecticForm N s σ).hamiltonianVectorField (hamZ0 α β)
          (nlsPsiApprox N hs hσ a (fun τ ↦ AnalyticCircleSobolev.inclusion (by linarith : s ≤ s + 4)
            le_rfl (φ_sob τ)) t) -
        nlsDispErr N hs hσ ha.le φ_sob t) t := by
  let inc2 := AnalyticCircleSobolev.inclusion (t := s + 2) (s := s + 4) (τ := σ) (σ := σ)
    (by linarith) le_rfl
  let inc1 := AnalyticCircleSobolev.inclusion (t := s) (s := s + 2) (τ := σ) (σ := σ)
    (by linarith) le_rfl
  let inc0 := AnalyticCircleSobolev.inclusion (t := s) (s := s + 4) (τ := σ) (σ := σ)
    (by linarith) le_rfl
  set τ : ℝ := a * latticeSpacing N ^ 2 * t
  have hτ_der : HasDerivAt (fun r : ℝ ↦ a * latticeSpacing N ^ 2 * r)
      (a * latticeSpacing N ^ 2) t := by
    simpa using (hasDerivAt_id t).const_mul (a * latticeSpacing N ^ 2)
  have hg_der : HasDerivAt (fun r : ℝ ↦ inc0 (φ_sob (a * latticeSpacing N ^ 2 * r)))
      ((a * latticeSpacing N ^ 2) • inc1
        (-(Complex.I / 2) • laplacianAnalytic (by linarith : (s + 2) + 2 ≤ s + 4) (φ_sob τ) +
          (Complex.I * (nlsGamma a α β : ℂ)) • inc2
            (analyticCubic (by linarith : 1 / 2 < s + 4) hσ (φ_sob τ)))) t := by
    have hcomp := ((inc1.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt τ (hder τ ht)).scomp
      t hτ_der
    refine hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r ↦ ?_)
    ext k
    simp only [Function.comp_apply, ContinuousLinearMap.coe_restrictScalars',
      AnalyticCircleSobolev.coeff_inclusion, inc0, inc1]
    rfl
  have hexp_der : HasDerivAt (fun r : ℝ ↦ Complex.exp (Complex.I * (r : ℂ)))
      (Complex.I * Complex.exp (Complex.I * (t : ℂ))) t := by
    simpa [mul_comm] using
      ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_id t)).const_mul Complex.I).cexp
  have hsmul_der := hexp_der.smul hg_der
  have hmain0 := (gridEmbed N hs hσ).hasFDerivAt.comp_hasDerivAt t hsmul_der |>.const_smul
    (latticeSpacing N)
  have hmain : HasDerivAt
      (nlsPsiApprox N hs hσ a fun τ' ↦ inc0 (φ_sob τ'))
      (latticeSpacing N • (gridEmbed N hs hσ)
        (cexp (I * (t : ℂ)) •
          ((a * latticeSpacing N ^ 2) • inc1
            (-(Complex.I / 2) • laplacianAnalytic (by linarith : (s + 2) + 2 ≤ s + 4) (φ_sob τ) +
              (Complex.I * (nlsGamma a α β : ℂ)) • inc2
                (analyticCubic (by linarith : 1 / 2 < s + 4) hσ (φ_sob τ)))) +
          (Complex.I * cexp (I * (t : ℂ))) • inc0 (φ_sob τ))) t :=
    hmain0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r ↦ rfl)
  refine hmain.congr_deriv ?_
  have h1 : Complex.exp (Complex.I * t) • inc1
        (-(Complex.I / 2) • laplacianAnalytic (by linarith : (s + 2) + 2 ≤ s + 4) (φ_sob τ) +
          (Complex.I * (nlsGamma a α β : ℂ)) • inc2
            (analyticCubic (by linarith : 1 / 2 < s + 4) hσ (φ_sob τ))) =
      -(Complex.I / 2) • laplacianAnalytic (by linarith : s + 2 ≤ s + 4)
          (Complex.exp (Complex.I * t) • φ_sob τ) +
        (Complex.I * (nlsGamma a α β : ℂ)) •
          analyticCubic hs hσ (Complex.exp (Complex.I * t) • inc0 (φ_sob τ)) := by
    ext k
    have hinc_cub := congrArg (fun w : AnalyticCircleSobolev s σ ↦ w.coeff k)
      (inclusion_analyticCubic hs (by linarith : s ≤ s + 4) hσ le_rfl (φ_sob τ))
    have hrot_cub := congrArg (fun w : AnalyticCircleSobolev s σ ↦ w.coeff k)
      (analyticCubic_cexp_smul hs hσ t (inc0 (φ_sob τ)))
    simp only [AnalyticCircleSobolev.coeff_add, AnalyticCircleSobolev.coeff_smul,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, AnalyticCircleSobolev.coeff_inclusion,
      coeff_laplacianAnalytic, inc1, inc2]
    rw [hrot_cub, AnalyticCircleSobolev.coeff_smul, Pi.smul_apply, smul_eq_mul, ← hinc_cub]
    simp only [AnalyticCircleSobolev.coeff_inclusion]; ring
  have hsm_swap :
      (Complex.exp (Complex.I * t) • ((a * latticeSpacing N ^ 2) • inc1
        (-(Complex.I / 2) • laplacianAnalytic (by linarith : (s + 2) + 2 ≤ s + 4) (φ_sob τ) +
          (Complex.I * (nlsGamma a α β : ℂ)) • inc2
            (analyticCubic (by linarith : 1 / 2 < s + 4) hσ (φ_sob τ))))) =
      (a * latticeSpacing N ^ 2) • (Complex.exp (Complex.I * t) • inc1
        (-(Complex.I / 2) • laplacianAnalytic (by linarith : (s + 2) + 2 ≤ s + 4) (φ_sob τ) +
          (Complex.I * (nlsGamma a α β : ℂ)) • inc2
            (analyticCubic (by linarith : 1 / 2 < s + 4) hσ (φ_sob τ)))) := by
    rw [← Complex.coe_smul (a * latticeSpacing N ^ 2), smul_comm, Complex.coe_smul]
  have hterm1 : (I * cexp (I * t)) • inc0 (φ_sob τ) =
      Complex.I • (cexp (I * t) • inc0 (φ_sob τ)) := by
    rw [smul_smul]
  rw [hsm_swap, hterm1, h1, map_add, map_smul, map_add, smul_add, smul_add, smul_add,
    smul_comm (latticeSpacing N) (a * latticeSpacing N ^ 2),
    smul_comm (latticeSpacing N) (a * latticeSpacing N ^ 2),
    gridEmbed_I_smul,
    show latticeSpacing N • (phaseSymplecticForm N s σ).hamiltonianVectorField hamH00
        (gridEmbed N hs hσ (cexp (I * t) • inc0 (φ_sob τ))) =
      (phaseSymplecticForm N s σ).hamiltonianVectorField hamH00
        (nlsPsiApprox N hs hσ a (fun τ' ↦ inc0 (φ_sob τ')) t) by
      rw [nlsPsiApprox_def, nlsZApprox_def, hamiltonianVectorField_hamH00,
        hamiltonianVectorField_hamH00]
      ext k
      · simp only [PhaseSpace.smul_fst, PhaseSpace.smul_snd, WeightedSeq.neg_coeff,
          WeightedSeq.smul_coeff, τ]; ring
      · simp only [PhaseSpace.smul_fst, PhaseSpace.smul_snd, WeightedSeq.smul_coeff, τ],
    ← hamiltonianVectorField_hamZ0_gridEmbed N hs hσ ha.ne' α β (cexp (I * t) • inc0 (φ_sob τ))]
  simp only [nlsDispErr, nlsPsiApprox_def, nlsZApprox_def, τ, inc0]
  abel

end NLSApproxAnsatz

end Papers.arxiv_0802_2211

end
