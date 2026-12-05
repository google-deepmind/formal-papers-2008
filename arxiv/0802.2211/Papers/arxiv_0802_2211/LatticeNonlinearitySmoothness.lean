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

public import Papers.arxiv_0802_2211.KleinGordonHamiltonian
public import Papers.arxiv_0802_2211.OddStepSmoothness

import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear

/-!
# Lattice Nonlinearity Smoothness, Skew-Symmetrization, and Uniform Vector-Field Bounds

This module formalizes the orthogonal skew-symmetric projection `skewProj` and globally
`reflectPhase`-invariant skew-symmetrized cubic Hamiltonian `hamH1Skew`, the Remark 3.3
normal-mode frequency bounds and symplectomorphism pullback identity, and the `N`-independent
Hamiltonian vector-field bounds (Corollary 3.3 and Lemma 3.4) for the cubic and quartic
Klein–Gordon nonlinearities under both periodic and Dirichlet boundary conditions, under
standard Lean axioms.

## Main declarations

* `Papers.«arxiv-0802.2211».skewProj`, `hamH1Skew`, `hamiltonianVectorField_hamH1Skew`,
  `isSkewSymmetric_hamiltonianVectorField_hamH1Skew`: orthogonal skew-symmetric projection and
  globally `reflectPhase`-invariant cubic Hamiltonian matching `hamH1` on `IsSkewSymmetric`.
* `Papers.«arxiv-0802.2211».modeFreq_le_sqrt`, `norm_fromRescaledFourier_le`,
  `norm_toRescaledFourier_le`, `norm_fromRescaledFourier_snd_le`,
  `norm_toRescaledFourier_momentum_le`, `hamiltonianVectorField_comp_fromRescaledFourier`:
  Remark 3.3 (`\label{re.non}`) frequency bounds and rescaled Fourier pullback.
* `Papers.«arxiv-0802.2211».cubicPBCHamConst`, `cubicDBCHamConst`, `quarticHamConst`,
  `norm_ofSiteSeq_sq_le`, `norm_ofSiteSeq_stepSeq_mul_sq_le`, `norm_ofSiteSeq_cube_le`,
  `norm_hamiltonianVectorField_hamH1PBC_le`, `norm_hamiltonianVectorField_hamH1Skew_le`,
  `norm_hamiltonianVectorField_dbcHamH1_le`, `norm_hamiltonianVectorField_hamH2_le`,
  `norm_hamiltonianVectorField_dbcHamH2_le`: Corollary 3.3 (`\label{l.13.1}`) and Lemma 3.4
  (`\label{p.l.3}`).

## Source correspondence

* Lemma 3.4, Remark 3.3, and Corollary 3.3 from Section 3.3.

## Implementation notes

* For arbitrary `a ≥ 0`, `1 ≤ ω_k ≤ √(1 + 4 a)` (`modeFreq_le_sqrt`), and on pure-momentum vector
  fields `(p, 0)` both rescaling steps have operator norm at most `1` uniformly in `a ≥ 0` and `N`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped Real

namespace Papers.arxiv_0802_2211
/-! ### Section 3: `skewProj`, `hamH1Skew`, Remark 3.3, Corollary 3.3 & Lemma 3.4 -/

private theorem coeff_reflectPhase_eq {N : ℕ} {s σ : ℝ} (p : WeightedSeq N s σ)
    (k : LatticeIdx N) :
    (ofSiteSeq N s σ (fun j ↦ -toSiteSeq p (reflectIdx N j))).coeff k =
      if 1 ≤ k.1 then p.coeff k else -p.coeff k := by
  let e : LatticeIdx N ≃ LatticeIdx N :=
    ⟨reflectIdx N, reflectIdx N, reflectIdx_reflectIdx N, reflectIdx_reflectIdx N⟩
  have hsum : (ofSiteSeq N s σ (fun j ↦ -toSiteSeq p (reflectIdx N j))).coeff k =
      ∑ j : LatticeIdx N, -toSiteSeq p j * fourierBasisPBC N k (reflectIdx N j) := by
    rw [ofSiteSeq_coeff, ← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change -toSiteSeq p (reflectIdx N (reflectIdx N j)) * fourierBasisPBC N k (reflectIdx N j) = _
    rw [reflectIdx_reflectIdx]
  rw [hsum]; simp_rw [fourierBasisPBC_reflectIdx]
  by_cases hk : 1 ≤ k.1
  · simp only [ite_eq_left hk]
    rw [show (∑ j : LatticeIdx N, -toSiteSeq p j * -fourierBasisPBC N k j) =
        (ofSiteSeq N s σ (toSiteSeq p)).coeff k by
      rw [ofSiteSeq_coeff]; exact Finset.sum_congr rfl fun _ _ ↦ by ring, ofSiteSeq_toSiteSeq]
  · simp only [ite_eq_right hk]
    rw [show (∑ j : LatticeIdx N, -toSiteSeq p j * fourierBasisPBC N k j) =
        -(ofSiteSeq N s σ (toSiteSeq p)).coeff k by
      rw [ofSiteSeq_coeff, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring, ofSiteSeq_toSiteSeq]

theorem reflectPhase_fst_coeff {N : ℕ} {s σ : ℝ} (z : PhaseSpace N s σ) (k : LatticeIdx N) :
    (reflectPhase N s σ z).1.coeff k = if 1 ≤ k.1 then z.1.coeff k else -z.1.coeff k := by
  rw [← ofSiteSeq_toSiteSeq (reflectPhase N s σ z).1,
    show toSiteSeq (reflectPhase N s σ z).1 = fun j ↦ -toSiteSeq z.1 (reflectIdx N j) from
      funext (toSiteSeq_reflectPhase_fst z), coeff_reflectPhase_eq]

theorem reflectPhase_snd_coeff {N : ℕ} {s σ : ℝ} (z : PhaseSpace N s σ) (k : LatticeIdx N) :
    (reflectPhase N s σ z).2.coeff k = if 1 ≤ k.1 then z.2.coeff k else -z.2.coeff k := by
  rw [← ofSiteSeq_toSiteSeq (reflectPhase N s σ z).2,
    show toSiteSeq (reflectPhase N s σ z).2 = fun j ↦ -toSiteSeq z.2 (reflectIdx N j) from
      funext (toSiteSeq_reflectPhase_snd z), coeff_reflectPhase_eq]

/-- `reflectPhase` is a linear isometry of `PhaseSpace N s σ`. -/
@[simp]
theorem norm_reflectPhase {N : ℕ} {s σ : ℝ} (z : PhaseSpace N s σ) :
    ‖reflectPhase N s σ z‖ = ‖z‖ := by
  refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  rw [PhaseSpace.norm_sq_eq, PhaseSpace.norm_sq_eq, WeightedSeq.norm_sq_eq,
    WeightedSeq.norm_sq_eq, WeightedSeq.norm_sq_eq, WeightedSeq.norm_sq_eq]
  congr 1
  · congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [reflectPhase_fst_coeff]; split_ifs <;> ring
  · congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [reflectPhase_snd_coeff]; split_ifs <;> ring

/-- Orthogonal projection `z ↦ (1 / 2) • (z + reflectPhase z)` onto the skew-symmetric subspace
`IsSkewSymmetric` of `PhaseSpace N s σ`. -/
def skewProj (N : ℕ) (s σ : ℝ) : PhaseSpace N s σ →L[ℝ] PhaseSpace N s σ :=
  LinearMap.mkContinuous
    { toFun z := (1 / 2 : ℝ) • (z + reflectPhase N s σ z)
      map_add' z w := by rw [map_add]; ext k <;> simp <;> ring
      map_smul' c z := by rw [map_smul, RingHom.id_apply]; ext k <;> simp <;> ring }
    1 fun z ↦ by
      change ‖(1 / 2 : ℝ) • (z + reflectPhase N s σ z)‖ ≤ 1 * ‖z‖
      rw [one_mul, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      calc (1 / 2 : ℝ) * ‖z + reflectPhase N s σ z‖
          ≤ (1 / 2 : ℝ) * (‖z‖ + ‖reflectPhase N s σ z‖) :=
            mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)
        _ = ‖z‖ := by rw [norm_reflectPhase]; ring

theorem skewProj_apply (N : ℕ) (s σ : ℝ) (z : PhaseSpace N s σ) :
    skewProj N s σ z = (1 / 2 : ℝ) • (z + reflectPhase N s σ z) := by
  rfl

@[simp]
theorem skewProj_fst_coeff (N : ℕ) (s σ : ℝ) (z : PhaseSpace N s σ) (k : LatticeIdx N) :
    (skewProj N s σ z).1.coeff k = if 1 ≤ k.1 then z.1.coeff k else 0 := by
  rw [skewProj_apply, PhaseSpace.smul_fst, PhaseSpace.add_fst, WeightedSeq.smul_coeff,
    WeightedSeq.add_coeff, reflectPhase_fst_coeff]
  split_ifs <;> ring

@[simp]
theorem skewProj_snd_coeff (N : ℕ) (s σ : ℝ) (z : PhaseSpace N s σ) (k : LatticeIdx N) :
    (skewProj N s σ z).2.coeff k = if 1 ≤ k.1 then z.2.coeff k else 0 := by
  rw [skewProj_apply, PhaseSpace.smul_snd, PhaseSpace.add_snd, WeightedSeq.smul_coeff,
    WeightedSeq.add_coeff, reflectPhase_snd_coeff]
  split_ifs <;> ring

theorem norm_skewProj_le (N : ℕ) (s σ : ℝ) (z : PhaseSpace N s σ) :
    ‖skewProj N s σ z‖ ≤ ‖z‖ :=
  ((skewProj N s σ).le_opNorm z).trans
    ((mul_le_mul_of_nonneg_right (LinearMap.mkContinuous_norm_le _ zero_le_one _)
      (norm_nonneg z)).trans_eq (one_mul _))

theorem isSkewSymmetric_skewProj (N : ℕ) (s σ : ℝ) (z : PhaseSpace N s σ) :
    IsSkewSymmetric (skewProj N s σ z) := by
  rw [isSkewSymmetric_iff_coeff]
  intro k hk
  simp only [skewProj_fst_coeff, skewProj_snd_coeff, ite_eq_right (by omega : ¬ 1 ≤ k.1), and_self]

theorem skewProj_eq_self_iff {N : ℕ} {s σ : ℝ} (z : PhaseSpace N s σ) :
    skewProj N s σ z = z ↔ IsSkewSymmetric z := by
  refine ⟨fun h ↦ h ▸ isSkewSymmetric_skewProj N s σ z, fun hz ↦ ?_⟩
  rw [skewProj_apply, (isSkewSymmetric_iff_reflectPhase z).1 hz]
  ext k
  · simp only [PhaseSpace.smul_fst, PhaseSpace.add_fst, WeightedSeq.smul_coeff,
      WeightedSeq.add_coeff]; ring
  · simp only [PhaseSpace.smul_snd, PhaseSpace.add_snd, WeightedSeq.smul_coeff,
      WeightedSeq.add_coeff]; ring

@[simp]
theorem skewProj_skewProj (N : ℕ) (s σ : ℝ) (z : PhaseSpace N s σ) :
    skewProj N s σ (skewProj N s σ z) = skewProj N s σ z :=
  (skewProj_eq_self_iff _).2 (isSkewSymmetric_skewProj N s σ z)

@[simp]
theorem skewProj_reflectPhase (N : ℕ) (s σ : ℝ) (z : PhaseSpace N s σ) :
    skewProj N s σ (reflectPhase N s σ z) = skewProj N s σ z := by
  rw [skewProj_apply, skewProj_apply, reflectPhase_reflectPhase, add_comm]

theorem phaseSymplecticForm_skewProj_left (N : ℕ) (s σ : ℝ) (u v : PhaseSpace N s σ) :
    phaseSymplecticForm N s σ (skewProj N s σ u) v =
      phaseSymplecticForm N s σ u (skewProj N s σ v) := by
  simp only [phaseSymplecticForm_apply, skewProj_fst_coeff, skewProj_snd_coeff]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  split_ifs <;> ring

theorem skewProj_fromRescaledFourier (N : ℕ) (s σ a : ℝ) (ha : 0 ≤ a)
    (z : PhaseSpace N s σ) :
    skewProj N s σ (fromRescaledFourier N s σ a ha z) =
      fromRescaledFourier N s σ a ha (skewProj N s σ z) := by
  ext k
  · rw [skewProj_fst_coeff, fromRescaledFourier_fst_coeff, fromRescaledFourier_fst_coeff,
      skewProj_fst_coeff]; split_ifs <;> ring
  · rw [skewProj_snd_coeff, fromRescaledFourier_snd_coeff, fromRescaledFourier_snd_coeff,
      skewProj_snd_coeff]; split_ifs <;> ring

theorem skewProj_toRescaledFourier (N : ℕ) (s σ a : ℝ) (ha : 0 ≤ a)
    (z : PhaseSpace N s σ) :
    skewProj N s σ (toRescaledFourier N s σ a ha z) =
      toRescaledFourier N s σ a ha (skewProj N s σ z) := by
  ext k
  · rw [skewProj_fst_coeff, toRescaledFourier_fst_coeff, toRescaledFourier_fst_coeff,
      skewProj_fst_coeff]; split_ifs <;> ring
  · rw [skewProj_snd_coeff, toRescaledFourier_snd_coeff, toRescaledFourier_snd_coeff,
      skewProj_snd_coeff]; split_ifs <;> ring

/-- Globally `reflectPhase`-invariant skew-symmetrized cubic Hamiltonian
`hamH1Skew α z = hamH1 α (skewProj z)` agreeing with `hamH1 α` on `IsSkewSymmetric`. -/
def hamH1Skew {N : ℕ} {s σ : ℝ} (α : ℝ) (z : PhaseSpace N s σ) : ℝ :=
  hamH1 α (skewProj N s σ z)

theorem hamH1Skew_def {N : ℕ} {s σ : ℝ} (α : ℝ) (z : PhaseSpace N s σ) :
    hamH1Skew α z = hamH1 α (skewProj N s σ z) := by
  rfl

@[simp]
theorem hamH1Skew_zero_left {N : ℕ} {s σ : ℝ} (z : PhaseSpace N s σ) :
    hamH1Skew 0 z = 0 := by
  rw [hamH1Skew_def, hamH1_zero_left]

@[simp]
theorem hamH1Skew_zero_right {N : ℕ} {s σ : ℝ} (α : ℝ) :
    hamH1Skew α (0 : PhaseSpace N s σ) = 0 := by
  rw [hamH1Skew_def, map_zero, hamH1_zero_right]

theorem hamH1Skew_eq_hamH1_of_isSkewSymmetric {N : ℕ} {s σ : ℝ} (α : ℝ)
    {z : PhaseSpace N s σ} (hz : IsSkewSymmetric z) :
    hamH1Skew α z = hamH1 α z := by
  rw [hamH1Skew_def, (skewProj_eq_self_iff z).2 hz]

@[simp]
theorem hamH1Skew_reflectPhase {N : ℕ} {s σ : ℝ} (α : ℝ) (z : PhaseSpace N s σ) :
    hamH1Skew α (reflectPhase N s σ z) = hamH1Skew α z := by
  rw [hamH1Skew_def, hamH1Skew_def, skewProj_reflectPhase]

theorem contDiff_hamH1Skew {N : ℕ} {s σ : ℝ} (α : ℝ) :
    ContDiff ℝ ⊤ (hamH1Skew (N := N) (s := s) (σ := σ) α) :=
  (contDiff_hamH1 α).comp (skewProj N s σ).contDiff

private theorem isSkewSymmetric_X_hamH1 {N : ℕ} {s σ : ℝ} (α : ℝ) {w : PhaseSpace N s σ}
    (hw : IsSkewSymmetric w) :
    IsSkewSymmetric ((phaseSymplecticForm N s σ).hamiltonianVectorField (hamH1 α) w) := by
  rw [hamiltonianVectorField_hamH1, isSkewSymmetric_def]
  intro j
  refine ⟨?_, by simp⟩
  simp only [toSiteSeq_ofSiteSeq]
  by_cases hj : j.1 = -(N : ℤ) - 1
  · rw [show j = ⟨-(N : ℤ) - 1, by omega⟩ by ext; exact hj, reflectIdx_of_eq rfl,
      hw.nyquist_snd_eq_zero]; ring
  · have hwj := (isSkewSymmetric_def w ▸ hw) j
    rw [reflectIdx_of_ne hj, stepSeq_neg, ← reflectIdx_of_ne hj, hwj.2]; ring

/-- Exact Hamiltonian vector field of `hamH1Skew`:
`X_{hamH1Skew α}(z) = X_{hamH1 α}(skewProj z)` for all `z : PhaseSpace N s σ`. -/
theorem hamiltonianVectorField_hamH1Skew {N : ℕ} {s σ : ℝ} (α : ℝ) (z : PhaseSpace N s σ) :
    (phaseSymplecticForm N s σ).hamiltonianVectorField (hamH1Skew α) z =
      (phaseSymplecticForm N s σ).hamiltonianVectorField (hamH1 α) (skewProj N s σ z) := by
  symm
  rw [(phaseSymplecticForm N s σ).eq_hamiltonianVectorField_iff]
  intro v
  have hcomp : HasFDerivAt (hamH1Skew α)
      ((fderiv ℝ (hamH1 α) (skewProj N s σ z)).comp (skewProj N s σ)) z :=
    (((contDiff_hamH1 α).differentiable (by simp) (skewProj N s σ z)).hasFDerivAt).comp z
      (skewProj N s σ).hasFDerivAt
  rw [hcomp.fderiv, ContinuousLinearMap.comp_apply,
    ← (phaseSymplecticForm N s σ).apply_hamiltonianVectorField (hamH1 α) (skewProj N s σ z),
    ← phaseSymplecticForm_skewProj_left,
    (skewProj_eq_self_iff _).2 (isSkewSymmetric_X_hamH1 α (isSkewSymmetric_skewProj N s σ z))]

theorem isSkewSymmetric_hamiltonianVectorField_hamH1Skew {N : ℕ} {s σ : ℝ} (α : ℝ)
    (z : PhaseSpace N s σ) :
    IsSkewSymmetric ((phaseSymplecticForm N s σ).hamiltonianVectorField (hamH1Skew α) z) := by
  rw [hamiltonianVectorField_hamH1Skew]
  exact isSkewSymmetric_X_hamH1 α (isSkewSymmetric_skewProj N s σ z)

/-! #### Remark 3.3 (`\label{re.non}`): Frequency bounds and rescaled Fourier pullback -/

/-- Upper normal-mode frequency bound `ω_k ≤ √(1 + 4 a)` for all `a ≥ 0` and `k : ℤ`
(Remark 3.3 `\label{re.non}`). -/
theorem modeFreq_le_sqrt (N : ℕ) {a : ℝ} (ha : 0 ≤ a) (k : ℤ) :
    modeFreq N a k ≤ Real.sqrt (1 + 4 * a) := by
  rw [modeFreq_def]
  exact Real.sqrt_le_sqrt (by nlinarith [Real.sin_sq_le_one ((k : ℝ) * Real.pi / (2 * N + 2))])

private theorem norm_phaseSpace_le_of_coeff_sq {N : ℕ} {s σ : ℝ} {z w : PhaseSpace N s σ}
    {C : ℝ} (hC : 0 ≤ C)
    (h1 : ∀ k : LatticeIdx N, w.1.coeff k ^ 2 ≤ C ^ 2 * z.1.coeff k ^ 2)
    (h2 : ∀ k : LatticeIdx N, w.2.coeff k ^ 2 ≤ C ^ 2 * z.2.coeff k ^ 2) :
    ‖w‖ ≤ C * ‖z‖ := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg z)) two_ne_zero).1 ?_
  rw [mul_pow, PhaseSpace.norm_sq_eq, PhaseSpace.norm_sq_eq, mul_add,
    WeightedSeq.norm_sq_eq, WeightedSeq.norm_sq_eq, WeightedSeq.norm_sq_eq,
    WeightedSeq.norm_sq_eq]
  refine add_le_add ?_ ?_
  · rw [← mul_assoc, mul_comm (C ^ 2), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (latticeSpacing_pos N).le
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left (h1 k) (sobolevWeight_pos _ _ _).le
  · rw [← mul_assoc, mul_comm (C ^ 2), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (latticeSpacing_pos N).le
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left (h2 k) (sobolevWeight_pos _ _ _).le

/-- Two-component operator bound on `fromRescaledFourier` for `a ≥ 0`. -/
theorem norm_fromRescaledFourier_le (N : ℕ) (s σ : ℝ) {a : ℝ} (ha : 0 ≤ a)
    (z : PhaseSpace N s σ) :
    ‖fromRescaledFourier N s σ a ha z‖ ≤ Real.sqrt (Real.sqrt (1 + 4 * a)) * ‖z‖ := by
  have h1a : 1 ≤ Real.sqrt (1 + 4 * a) := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 1 + 4 * a by linarith)
  refine norm_phaseSpace_le_of_coeff_sq (Real.sqrt_nonneg _) (fun k ↦ ?_) (fun k ↦ ?_)
  · rw [fromRescaledFourier_fst_coeff, mul_pow, Real.sq_sqrt (modeFreq_pos N ha k.1).le,
      Real.sq_sqrt (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_right (modeFreq_le_sqrt N ha k.1) (sq_nonneg _)
  · rw [fromRescaledFourier_snd_coeff, div_pow, Real.sq_sqrt (modeFreq_pos N ha k.1).le,
      Real.sq_sqrt (Real.sqrt_nonneg _)]
    calc z.2.coeff k ^ 2 / modeFreq N a k.1
        ≤ z.2.coeff k ^ 2 / 1 :=
          div_le_div_of_nonneg_left (sq_nonneg _) zero_lt_one (one_le_modeFreq N ha k.1)
      _ ≤ Real.sqrt (1 + 4 * a) * z.2.coeff k ^ 2 := by
          rw [div_one]; exact le_mul_of_one_le_left (sq_nonneg _) h1a

/-- Two-component operator bound on `toRescaledFourier` for `a ≥ 0`. -/
theorem norm_toRescaledFourier_le (N : ℕ) (s σ : ℝ) {a : ℝ} (ha : 0 ≤ a)
    (z : PhaseSpace N s σ) :
    ‖toRescaledFourier N s σ a ha z‖ ≤ Real.sqrt (Real.sqrt (1 + 4 * a)) * ‖z‖ := by
  have h1a : 1 ≤ Real.sqrt (1 + 4 * a) := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 1 + 4 * a by linarith)
  refine norm_phaseSpace_le_of_coeff_sq (Real.sqrt_nonneg _) (fun k ↦ ?_) (fun k ↦ ?_)
  · rw [toRescaledFourier_fst_coeff, div_pow, Real.sq_sqrt (modeFreq_pos N ha k.1).le,
      Real.sq_sqrt (Real.sqrt_nonneg _)]
    calc z.1.coeff k ^ 2 / modeFreq N a k.1
        ≤ z.1.coeff k ^ 2 / 1 :=
          div_le_div_of_nonneg_left (sq_nonneg _) zero_lt_one (one_le_modeFreq N ha k.1)
      _ ≤ Real.sqrt (1 + 4 * a) * z.1.coeff k ^ 2 := by
          rw [div_one]; exact le_mul_of_one_le_left (sq_nonneg _) h1a
  · rw [toRescaledFourier_snd_coeff, mul_pow, Real.sq_sqrt (modeFreq_pos N ha k.1).le,
      Real.sq_sqrt (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_right (modeFreq_le_sqrt N ha k.1) (sq_nonneg _)

/-- Sharp contraction `‖(fromRescaledFourier z).2‖ ≤ ‖z.2‖` of the position rescaling map 1 in
Remark 3.3 (`\label{re.non}`), uniform in `a ≥ 0` and `N`. -/
theorem norm_fromRescaledFourier_snd_le (N : ℕ) (s σ : ℝ) {a : ℝ} (ha : 0 ≤ a)
    (z : PhaseSpace N s σ) :
    ‖(fromRescaledFourier N s σ a ha z).2‖ ≤ ‖z.2‖ := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  rw [WeightedSeq.norm_sq_eq, WeightedSeq.norm_sq_eq]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_) (latticeSpacing_pos N).le
  rw [fromRescaledFourier_snd_coeff, div_pow, Real.sq_sqrt (modeFreq_pos N ha k.1).le]
  exact mul_le_mul_of_nonneg_left
    ((div_le_div_of_nonneg_left (sq_nonneg _) zero_lt_one (one_le_modeFreq N ha k.1)).trans_eq
      (div_one _)) (sobolevWeight_pos _ _ _).le

/-- Sharp contraction `‖toRescaledFourier ⟨p, 0⟩‖ ≤ ‖p‖` on momentum-only vectors in Remark 3.3
(`\label{re.non}`), uniform in `a ≥ 0` and `N`. -/
theorem norm_toRescaledFourier_momentum_le (N : ℕ) (s σ : ℝ) {a : ℝ} (ha : 0 ≤ a)
    (p : WeightedSeq N s σ) :
    ‖toRescaledFourier N s σ a ha ⟨p, 0⟩‖ ≤ ‖p‖ := by
  have h0 : ‖(⟨p, 0⟩ : PhaseSpace N s σ)‖ = ‖p‖ :=
    (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1
      (by rw [PhaseSpace.norm_sq_eq, norm_zero]; ring)
  rw [← h0, ← one_mul ‖(⟨p, 0⟩ : PhaseSpace N s σ)‖]
  refine norm_phaseSpace_le_of_coeff_sq zero_le_one (fun k ↦ ?_) (fun k ↦ ?_)
  · rw [one_pow, one_mul, toRescaledFourier_fst_coeff, div_pow,
      Real.sq_sqrt (modeFreq_pos N ha k.1).le]
    exact (div_le_div_of_nonneg_left (sq_nonneg _) zero_lt_one (one_le_modeFreq N ha k.1)).trans_eq
      (div_one _)
  · rw [toRescaledFourier_snd_coeff]; simp

/-- Symplectomorphism pullback identity for Hamiltonian vector fields in rescaled Fourier
coordinates: `X_{H ∘ fromRescaledFourier}(z) = toRescaledFourier (X_H (fromRescaledFourier z))`
(Remark 3.3 `\label{re.non}`). -/
theorem hamiltonianVectorField_comp_fromRescaledFourier {N : ℕ} {s σ a : ℝ} (ha : 0 ≤ a)
    {H : PhaseSpace N s σ → ℝ} (hDiff : Differentiable ℝ H) (z : PhaseSpace N s σ) :
    (phaseSymplecticForm N s σ).hamiltonianVectorField
        (fun w ↦ H (fromRescaledFourier N s σ a ha w)) z =
      toRescaledFourier N s σ a ha
        ((phaseSymplecticForm N s σ).hamiltonianVectorField H
          (fromRescaledFourier N s σ a ha z)) := by
  symm
  rw [(phaseSymplecticForm N s σ).eq_hamiltonianVectorField_iff]
  intro v
  let ΦCLM : PhaseSpace N s σ →L[ℝ] PhaseSpace N s σ :=
    (fromRescaledFourier N s σ a ha).toLinearMap.toContinuousLinearMap
  have hcomp : HasFDerivAt (fun w ↦ H (ΦCLM w)) ((fderiv ℝ H (ΦCLM z)).comp ΦCLM) z :=
    (hDiff (ΦCLM z)).hasFDerivAt.comp z ΦCLM.hasFDerivAt
  have hfd : fderiv ℝ (fun w ↦ H (fromRescaledFourier N s σ a ha w)) z v =
      fderiv ℝ H (fromRescaledFourier N s σ a ha z) (fromRescaledFourier N s σ a ha v) := by
    simpa [ΦCLM] using congrArg (fun L : PhaseSpace N s σ →L[ℝ] ℝ ↦ L v) hcomp.fderiv
  rw [hfd, ← (phaseSymplecticForm N s σ).apply_hamiltonianVectorField H
    (fromRescaledFourier N s σ a ha z)]
  have hsym := (isSymplectomorphism_fromRescaledFourier N s σ a ha).apply
    (toRescaledFourier N s σ a ha
      ((phaseSymplecticForm N s σ).hamiltonianVectorField H (fromRescaledFourier N s σ a ha z)))
    v
  rw [show fromRescaledFourier N s σ a ha (toRescaledFourier N s σ a ha
      ((phaseSymplecticForm N s σ).hamiltonianVectorField H (fromRescaledFourier N s σ a ha z))) =
      (phaseSymplecticForm N s σ).hamiltonianVectorField H (fromRescaledFourier N s σ a ha z) from
    (fromRescaledFourier N s σ a ha).apply_symm_apply _] at hsym
  exact hsym.symm

/-! #### Corollary 3.3 (`\label{l.13.1}`) & Lemma 3.4 (`\label{p.l.3}`): Uniform bounds -/

private theorem norm_snd_le_norm_phaseSpace {N : ℕ} {s σ : ℝ} (z : PhaseSpace N s σ) :
    ‖z.2‖ ≤ ‖z‖ :=
  (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1
    (by rw [PhaseSpace.norm_sq_eq]; exact le_add_of_nonneg_left (sq_nonneg ‖z.1‖))

private theorem norm_momentum_phaseSpace {N : ℕ} {s σ : ℝ} (p : WeightedSeq N s σ) :
    ‖(⟨p, 0⟩ : PhaseSpace N s σ)‖ = ‖p‖ :=
  (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1
    (by rw [PhaseSpace.norm_sq_eq, norm_zero]; ring)

private theorem norm_potential_X_le {N : ℕ} {s σ : ℝ} {F : WeightedSeq N s σ → WeightedSeq N s σ}
    {M : ℝ} {m : ℕ} (hM : 0 ≤ M) (hF : ∀ q, ‖F q‖ ≤ M * ‖q‖ ^ m) (γ : ℝ)
    (z : PhaseSpace N s σ) :
    ‖(⟨ofSiteSeq N s σ (fun j ↦ -γ * toSiteSeq (F z.2) j), 0⟩ : PhaseSpace N s σ)‖ ≤
      M * |γ| * ‖z‖ ^ m := by
  have hsmul : ofSiteSeq N s σ (fun j ↦ -γ * toSiteSeq (F z.2) j) = (-γ) • F z.2 := by
    rw [← ofSiteSeq_toSiteSeq ((-γ) • F z.2)]; congr 1; ext j; simp
  rw [norm_momentum_phaseSpace, hsmul, norm_smul, Real.norm_eq_abs, abs_neg]
  calc |γ| * ‖F z.2‖
      ≤ |γ| * (M * ‖z.2‖ ^ m) := mul_le_mul_of_nonneg_left (hF z.2) (abs_nonneg γ)
    _ ≤ |γ| * (M * ‖z‖ ^ m) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (norm_nonneg _) (norm_snd_le_norm_phaseSpace z) m) hM)
          (abs_nonneg γ)
    _ = M * |γ| * ‖z‖ ^ m := by ring

/-- `N`- and `σ`-independent bound constant `G₁^{PBC}(s)` for the periodic cubic nonlinearity
`X_{H₁^{PBC}}` in Lemma 3.4 (`\label{p.l.3}`). -/
def cubicPBCHamConst (s : ℝ) : ℝ :=
  restrictConst s * (mulAnalyticConst s s / Real.sqrt (2 * Real.pi))

theorem cubicPBCHamConst_def (s : ℝ) :
    cubicPBCHamConst s = restrictConst s * (mulAnalyticConst s s / Real.sqrt (2 * Real.pi)) := by
  rfl

theorem cubicPBCHamConst_pos {s : ℝ} (hs : 1 / 2 < s) : 0 < cubicPBCHamConst s := by
  rw [cubicPBCHamConst_def]
  exact mul_pos (restrictConst_pos hs)
    (div_pos (mulAnalyticConst_pos s hs) (Real.sqrt_pos.2 (by positivity)))

/-- Discrete quadratic site-power bound `‖(q_j²)‖_{s,σ} ≤ cubicPBCHamConst s * ‖q‖_{s,σ}²` via
`R ∘ T^c ∘ I` (Corollary 3.3 `\label{l.13.1}`). -/
theorem norm_ofSiteSeq_sq_le (N : ℕ) {s σ : ℝ} (hs : 1 / 2 < s) (hσ : 0 ≤ σ)
    (q : WeightedSeq N s σ) :
    ‖ofSiteSeq N s σ (fun j ↦ (toSiteSeq q j) ^ 2)‖ ≤ cubicPBCHamConst s * ‖q‖ ^ 2 := by
  let Tc : AnalyticCircleSobolev s σ → AnalyticCircleSobolev s σ := fun u ↦
    (Real.sqrt (2 * Real.pi) : ℂ)⁻¹ • mulAnalytic hs (by linarith) le_rfl hσ u u
  have hTc_eq : ofSiteSeq N s σ (fun j ↦ (toSiteSeq q j) ^ 2) =
      restrictFn N s σ hs hσ (Tc (interpSeq N s σ q)) := by
    rw [← ofSiteSeq_toSiteSeq (restrictFn N s σ hs hσ (Tc (interpSeq N s σ q)))]
    congr 1; ext j
    rw [toSiteSeq_restrictFn, ← evalPaper_def]; dsimp only [Tc]
    rw [evalPaper_smul, evalPaper_def, evalAnalytic_mulAnalytic,
      show (Real.sqrt (2 * Real.pi) : ℂ)⁻¹ * ((Real.sqrt (2 * Real.pi) : ℂ)⁻¹ *
        (evalAnalytic hs hσ (interpSeq N s σ q) (latticeSpacing N * j.1) *
          evalAnalytic hs hσ (interpSeq N s σ q) (latticeSpacing N * j.1))) =
        (evalPaper hs hσ (interpSeq N s σ q) (latticeSpacing N * j.1)) ^ 2 by
        rw [evalPaper_def]; ring,
      evalPaper_interpSeq N hs hσ q j]
    norm_cast
  have hTc_bound : ∀ u : AnalyticCircleSobolev s σ,
      ‖Tc u‖ ≤ (mulAnalyticConst s s / Real.sqrt (2 * Real.pi)) * ‖u‖ ^ 2 := fun u ↦ by
    dsimp only [Tc]
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact (mul_le_mul_of_nonneg_left (norm_mulAnalytic_le hs (by linarith) le_rfl hσ u u)
      (by positivity)).trans_eq (by ring)
  rw [hTc_eq, cubicPBCHamConst_def]
  exact norm_le_of_interp_restrict N hs hσ hTc_bound q

/-- Uniform `N`- and `σ`-independent bound on `X_{H₁^{PBC}}` for `1 / 2 < s` and `σ ≥ 0`
(Lemma 3.4 `(3.50)` `\label{p.f.1}`, PBC case). -/
theorem norm_hamiltonianVectorField_hamH1PBC_le (N : ℕ) {s σ : ℝ} (hs : 1 / 2 < s) (hσ : 0 ≤ σ)
    (α : ℝ) (z : PhaseSpace N s σ) :
    ‖(phaseSymplecticForm N s σ).hamiltonianVectorField (hamH1PBC α) z‖ ≤
      cubicPBCHamConst s * |α| * ‖z‖ ^ 2 := by
  rw [hamiltonianVectorField_hamH1PBC]
  simpa only [toSiteSeq_ofSiteSeq] using
    norm_potential_X_le (cubicPBCHamConst_pos hs).le (norm_ofSiteSeq_sq_le N hs hσ) α z

/-- Uniform `N`-, `σ`-, and `a`-independent bound on `X_{H₁^{PBC} ∘ fromRescaledFourier}` for
`1 / 2 < s`, `σ ≥ 0`, `a ≥ 0` (Lemma 3.4 & Remark 3.3). -/
theorem norm_hamiltonianVectorField_hamH1PBC_fromRescaledFourier_le (N : ℕ) {s σ a : ℝ}
    (hs : 1 / 2 < s) (hσ : 0 ≤ σ) (ha : 0 ≤ a) (α : ℝ) (z : PhaseSpace N s σ) :
    ‖(phaseSymplecticForm N s σ).hamiltonianVectorField
        (fun w ↦ hamH1PBC α (fromRescaledFourier N s σ a ha w)) z‖ ≤
      cubicPBCHamConst s * |α| * ‖z‖ ^ 2 := by
  rw [hamiltonianVectorField_comp_fromRescaledFourier ha
    ((contDiff_hamH1PBC α).differentiable (by simp)), hamiltonianVectorField_hamH1PBC]
  calc _ ≤ ‖(⟨ofSiteSeq N s σ
          (fun j ↦ -α * (toSiteSeq (fromRescaledFourier N s σ a ha z).2 j) ^ 2),
          0⟩ : PhaseSpace N s σ)‖ := by
        rw [norm_momentum_phaseSpace]; exact norm_toRescaledFourier_momentum_le N s σ ha _
    _ ≤ cubicPBCHamConst s * |α| * ‖(⟨0, (fromRescaledFourier N s σ a ha z).2⟩ :
          PhaseSpace N s σ)‖ ^ 2 := by
        simpa only [toSiteSeq_ofSiteSeq] using norm_potential_X_le (cubicPBCHamConst_pos hs).le
          (norm_ofSiteSeq_sq_le N hs hσ) α ⟨0, (fromRescaledFourier N s σ a ha z).2⟩
    _ ≤ cubicPBCHamConst s * |α| * ‖z‖ ^ 2 := by
        have hq : ‖(⟨0, (fromRescaledFourier N s σ a ha z).2⟩ : PhaseSpace N s σ)‖ ≤ ‖z‖ := by
          have heq : ‖(⟨0, (fromRescaledFourier N s σ a ha z).2⟩ : PhaseSpace N s σ)‖ =
              ‖(fromRescaledFourier N s σ a ha z).2‖ :=
            (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1
              (by rw [PhaseSpace.norm_sq_eq, norm_zero]; ring)
          rw [heq]
          exact (norm_fromRescaledFourier_snd_le N s σ ha z).trans (norm_snd_le_norm_phaseSpace z)
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hq 2)
          (mul_nonneg (cubicPBCHamConst_pos hs).le (abs_nonneg α))

/-- `N`-independent bound constant `G₁^{DBC}(s)` for the Dirichlet/skew-symmetric cubic
nonlinearity in Lemma 3.4 (`\label{p.l.3}`). -/
def cubicDBCHamConst (s : ℝ) : ℝ :=
  restrictConst s * oddStepSqConst s

theorem cubicDBCHamConst_def (s : ℝ) :
    cubicDBCHamConst s = restrictConst s * oddStepSqConst s := by
  rfl

theorem cubicDBCHamConst_pos {s : ℝ} (hs : 1 / 2 < s) : 0 < cubicDBCHamConst s :=
  mul_pos (restrictConst_pos hs) (oddStepSqConst_pos s)

/-- Exact factorization `T_1(q) = R (oddStepSq (I q))` for every skew-symmetric sequence `q`
(Corollary 3.3 `\label{l.13.1}` & Lemma 3.6 `\label{A.3}`). -/
theorem ofSiteSeq_stepSeq_mul_sq_eq_restrictFn (N : ℕ) {s : ℝ} (hs1 : 1 / 2 < s)
    (hs2 : s < 5 / 2) {q : WeightedSeq N s 0}
    (hq : ∀ j : LatticeIdx N, toSiteSeq q (reflectIdx N j) = -toSiteSeq q j) :
    ofSiteSeq N s 0 (fun j ↦ stepSeq j.1 * (toSiteSeq q j) ^ 2) =
      restrictFn N s 0 hs1 le_rfl (oddStepSq hs1 hs2 (interpSeq N s 0 q)) := by
  have hnyq : toSiteSeq q ⟨-(N : ℤ) - 1, by omega⟩ = 0 := by
    have h := hq ⟨-(N : ℤ) - 1, by omega⟩; rw [reflectIdx_of_eq rfl] at h; linarith
  rw [← ofSiteSeq_toSiteSeq (restrictFn N s 0 hs1 le_rfl (oddStepSq hs1 hs2 (interpSeq N s 0 q)))]
  congr 1; ext j
  rw [toSiteSeq_restrictFn, ← evalPaper_def, evalPaper_oddStepSq,
    oddProj_eq_self (isOddAnalytic_interpSeq_of_skew N s 0 hq),
    evalPaper_interpSeq N hs1 le_rfl q j, ← circleSign_latticeSpacing_mul_sq_eq_stepSeq N hnyq j]
  norm_cast

/-- Discrete step-quadratic bound `‖(s_j q_j²)‖_{s,0} ≤ cubicDBCHamConst s * ‖q‖_{s,0}²` on
skew-symmetric sequences for `1 / 2 < s < 5 / 2`. -/
theorem norm_ofSiteSeq_stepSeq_mul_sq_le (N : ℕ) {s : ℝ} (hs1 : 1 / 2 < s) (hs2 : s < 5 / 2)
    {q : WeightedSeq N s 0}
    (hq : ∀ j : LatticeIdx N, toSiteSeq q (reflectIdx N j) = -toSiteSeq q j) :
    ‖ofSiteSeq N s 0 (fun j ↦ stepSeq j.1 * (toSiteSeq q j) ^ 2)‖ ≤
      cubicDBCHamConst s * ‖q‖ ^ 2 := by
  rw [ofSiteSeq_stepSeq_mul_sq_eq_restrictFn N hs1 hs2 hq, cubicDBCHamConst_def]
  exact norm_le_of_interp_restrict N hs1 le_rfl (norm_oddStepSq_le hs1 hs2) q

/-- Uniform `N`-independent bound on `X_{H₁}` on the skew-symmetric periodic subspace for
`1 / 2 < s < 5 / 2` (Lemma 3.4 `(3.50)` `\label{p.f.1}`, DBC case). -/
theorem norm_hamiltonianVectorField_hamH1_le_of_isSkewSymmetric (N : ℕ) {s : ℝ}
    (hs1 : 1 / 2 < s) (hs2 : s < 5 / 2) (α : ℝ) {z : PhaseSpace N s 0}
    (hz : IsSkewSymmetric z) :
    ‖(phaseSymplecticForm N s 0).hamiltonianVectorField (hamH1 α) z‖ ≤
      cubicDBCHamConst s * |α| * ‖z‖ ^ 2 := by
  rw [hamiltonianVectorField_hamH1, norm_momentum_phaseSpace]
  have hsmul : ofSiteSeq N s 0 (fun j ↦ -α * stepSeq j.1 * (toSiteSeq z.2 j) ^ 2) =
      (-α) • ofSiteSeq N s 0 (fun j ↦ stepSeq j.1 * (toSiteSeq z.2 j) ^ 2) := by
    rw [← ofSiteSeq_toSiteSeq
      ((-α) • ofSiteSeq N s 0 (fun j ↦ stepSeq j.1 * (toSiteSeq z.2 j) ^ 2))]
    congr 1; ext j; simp; ring
  have hz2 : ∀ j : LatticeIdx N, toSiteSeq z.2 (reflectIdx N j) = -toSiteSeq z.2 j :=
    fun j ↦ ((isSkewSymmetric_def z ▸ hz) j).2
  rw [hsmul, norm_smul, Real.norm_eq_abs, abs_neg]
  calc |α| * ‖ofSiteSeq N s 0 (fun j ↦ stepSeq j.1 * (toSiteSeq z.2 j) ^ 2)‖
      ≤ |α| * (cubicDBCHamConst s * ‖z.2‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (norm_ofSiteSeq_stepSeq_mul_sq_le N hs1 hs2 hz2) (abs_nonneg α)
    _ ≤ |α| * (cubicDBCHamConst s * ‖z‖ ^ 2) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (norm_nonneg _) (norm_snd_le_norm_phaseSpace z) 2)
            (cubicDBCHamConst_pos hs1).le) (abs_nonneg α)
    _ = cubicDBCHamConst s * |α| * ‖z‖ ^ 2 := by ring

/-- Uniform `N`-independent bound on `X_{hamH1Skew}` across the entire `PhaseSpace N s 0` for
`1 / 2 < s < 5 / 2`. -/
theorem norm_hamiltonianVectorField_hamH1Skew_le (N : ℕ) {s : ℝ} (hs1 : 1 / 2 < s)
    (hs2 : s < 5 / 2) (α : ℝ) (z : PhaseSpace N s 0) :
    ‖(phaseSymplecticForm N s 0).hamiltonianVectorField (hamH1Skew α) z‖ ≤
      cubicDBCHamConst s * |α| * ‖z‖ ^ 2 := by
  rw [hamiltonianVectorField_hamH1Skew]
  exact (norm_hamiltonianVectorField_hamH1_le_of_isSkewSymmetric N hs1 hs2 α
    (isSkewSymmetric_skewProj N s 0 z)).trans
    (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (norm_skewProj_le N s 0 z) 2)
      (mul_nonneg (cubicDBCHamConst_pos hs1).le (abs_nonneg α)))

/-- Uniform `N`- and `a`-independent bound on `X_{hamH1Skew ∘ fromRescaledFourier}` across the
entire `PhaseSpace N s 0` for `1 / 2 < s < 5 / 2` and `a ≥ 0` (Lemma 3.4 & Remark 3.3). -/
theorem norm_hamiltonianVectorField_hamH1Skew_fromRescaledFourier_le (N : ℕ) {s a : ℝ}
    (hs1 : 1 / 2 < s) (hs2 : s < 5 / 2) (ha : 0 ≤ a) (α : ℝ) (z : PhaseSpace N s 0) :
    ‖(phaseSymplecticForm N s 0).hamiltonianVectorField
        (fun w ↦ hamH1Skew α (fromRescaledFourier N s 0 a ha w)) z‖ ≤
      cubicDBCHamConst s * |α| * ‖z‖ ^ 2 := by
  rw [hamiltonianVectorField_comp_fromRescaledFourier ha
    ((contDiff_hamH1Skew α).differentiable (by simp)),
    hamiltonianVectorField_hamH1Skew, skewProj_fromRescaledFourier, hamiltonianVectorField_hamH1]
  let w := fromRescaledFourier N s 0 a ha (skewProj N s 0 z)
  have hw_sk : IsSkewSymmetric w := by
    dsimp [w]; rw [← skewProj_fromRescaledFourier]; exact isSkewSymmetric_skewProj N s 0 _
  have hw_q : ‖(⟨0, w.2⟩ : PhaseSpace N s 0)‖ ≤ ‖z‖ := by
    have heq : ‖(⟨0, w.2⟩ : PhaseSpace N s 0)‖ = ‖w.2‖ :=
      (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1
        (by rw [PhaseSpace.norm_sq_eq, norm_zero]; ring)
    rw [heq]
    exact (norm_fromRescaledFourier_snd_le N s 0 ha (skewProj N s 0 z)).trans
      ((norm_snd_le_norm_phaseSpace _).trans (norm_skewProj_le N s 0 z))
  have h0w : IsSkewSymmetric (⟨0, w.2⟩ : PhaseSpace N s 0) := by
    rw [isSkewSymmetric_def]; intro j
    exact ⟨by simp, ((isSkewSymmetric_def w ▸ hw_sk) j).2⟩
  calc ‖toRescaledFourier N s 0 a ha
          ⟨ofSiteSeq N s 0 (fun j ↦ -α * stepSeq j.1 * (toSiteSeq w.2 j) ^ 2), 0⟩‖
      ≤ ‖(phaseSymplecticForm N s 0).hamiltonianVectorField (hamH1 α) ⟨0, w.2⟩‖ := by
        rw [hamiltonianVectorField_hamH1, norm_momentum_phaseSpace]
        exact norm_toRescaledFourier_momentum_le N s 0 ha _
    _ ≤ cubicDBCHamConst s * |α| * ‖(⟨0, w.2⟩ : PhaseSpace N s 0)‖ ^ 2 :=
        norm_hamiltonianVectorField_hamH1_le_of_isSkewSymmetric N hs1 hs2 α h0w
    _ ≤ cubicDBCHamConst s * |α| * ‖z‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hw_q 2)
          (mul_nonneg (cubicDBCHamConst_pos hs1).le (abs_nonneg α))

/-- Exact equivariance of the cubic Hamiltonian vector field under `dbcExtend`. -/
theorem hamiltonianVectorField_hamH1_dbcExtend (N : ℕ) (s σ α : ℝ)
    (w : DBCPhaseSpace N s σ) :
    (phaseSymplecticForm N s σ).hamiltonianVectorField (hamH1 α) (dbcExtend N s σ w) =
      dbcExtend N s σ ((dbcSymplecticForm N s σ).hamiltonianVectorField (dbcHamH1 α) w) := by
  have htot := hamiltonianVectorField_hamTotal_dbcExtend 0 α 0 w
  have h0 := hamiltonianVectorField_hamTotal_dbcExtend 0 0 0 w
  have hext_eq : hamTotal 0 α 0 = fun z : PhaseSpace N s σ ↦ hamH00 z + hamH1 α z := by
    ext z; rw [hamTotal_def, hamH0_zero_left, hamH2_zero_left, add_zero]
  have hext_0 : hamTotal 0 0 0 = (hamH00 : PhaseSpace N s σ → ℝ) := by
    ext z; rw [hamTotal_def, hamH0_zero_left, hamH1_zero_left, hamH2_zero_left, add_zero, add_zero]
  have hdbc_eq : dbcHamTotal 0 α 0 =
      fun u : DBCPhaseSpace N s σ ↦ dbcHamH0 0 u + dbcHamH1 α u := by
    ext u; rw [dbcHamTotal_def, dbcHamH2_zero_left, add_zero]
  have hdbc_0 : dbcHamTotal 0 0 0 = (dbcHamH0 0 : DBCPhaseSpace N s σ → ℝ) := by
    ext u; rw [dbcHamTotal_def, dbcHamH1_zero_left, dbcHamH2_zero_left, add_zero, add_zero]
  have hd_h0 : ContDiff ℝ ⊤ (dbcHamH0 (N := N) (s := s) (σ := σ) 0) :=
    hdbc_0 ▸ contDiff_dbcHamTotal 0 0 0
  have hd_h1 : ContDiff ℝ ⊤ (dbcHamH1 (N := N) (s := s) (σ := σ) α) := by
    have hsub : dbcHamH1 (N := N) (s := s) (σ := σ) α =
        fun u ↦ dbcHamTotal 0 α 0 u - dbcHamTotal 0 0 0 u := by ext u; rw [hdbc_eq, hdbc_0]; ring
    exact hsub ▸ (contDiff_dbcHamTotal 0 α 0).sub (contDiff_dbcHamTotal 0 0 0)
  have hadd_ext := (phaseSymplecticForm N s σ).hamiltonianVectorField_const_mul_add_const_mul
    (contDiff_hamH00.differentiable (by simp) (dbcExtend N s σ w))
    ((contDiff_hamH1 α).differentiable (by simp) (dbcExtend N s σ w)) 1 1
  have hadd_dbc := (dbcSymplecticForm N s σ).hamiltonianVectorField_const_mul_add_const_mul
    (hd_h0.differentiable (by simp) w) (hd_h1.differentiable (by simp) w) 1 1
  simp only [one_mul, one_smul] at hadd_ext hadd_dbc
  rw [hext_eq, hadd_ext, hdbc_eq, hadd_dbc, map_add] at htot
  rw [hext_0, hdbc_0] at h0
  rw [h0] at htot
  exact add_left_cancel htot

/-- Uniform `N`-independent bound on `X_{H₁^{DBC}}` on `DBCPhaseSpace N s 0` for `1 / 2 < s < 5 / 2`
(Lemma 3.4 `(3.50)` `\label{p.f.1}`, intrinsic DBC space). -/
theorem norm_hamiltonianVectorField_dbcHamH1_le (N : ℕ) {s : ℝ} (hs1 : 1 / 2 < s)
    (hs2 : s < 5 / 2) (α : ℝ) (w : DBCPhaseSpace N s 0) :
    ‖(dbcSymplecticForm N s 0).hamiltonianVectorField (dbcHamH1 α) w‖ ≤
      Real.sqrt 2 * cubicDBCHamConst s * |α| * ‖w‖ ^ 2 := by
  refine le_of_mul_le_mul_left ?_ (Real.sqrt_pos.2 zero_lt_two)
  rw [← norm_dbcExtend N s 0, ← hamiltonianVectorField_hamH1_dbcExtend]
  exact (norm_hamiltonianVectorField_hamH1_le_of_isSkewSymmetric N hs1 hs2 α
    (isSkewSymmetric_dbcExtend w)).trans_eq
    (by rw [norm_dbcExtend, mul_pow, sq (Real.sqrt 2)]; ring)

/-- `N`- and `σ`-independent bound constant `G₂(s)` for the quartic nonlinearity `X_{H₂}` in
Lemma 3.4 (`\label{p.l.3}`). -/
def quarticHamConst (s : ℝ) : ℝ :=
  restrictConst s * ((mulAnalyticConst s s) ^ 2 / (2 * Real.pi))

theorem quarticHamConst_def (s : ℝ) :
    quarticHamConst s = restrictConst s * ((mulAnalyticConst s s) ^ 2 / (2 * Real.pi)) := by
  rfl

theorem quarticHamConst_pos {s : ℝ} (hs : 1 / 2 < s) : 0 < quarticHamConst s := by
  rw [quarticHamConst_def]
  exact mul_pos (restrictConst_pos hs)
    (div_pos (pow_pos (mulAnalyticConst_pos s hs) 2) (by positivity))

/-- Discrete cubic site-power bound `‖(q_j³)‖_{s,σ} ≤ quarticHamConst s * ‖q‖_{s,σ}³` via
`R ∘ T^c_2 ∘ I` (Corollary 3.3 `\label{l.13.1}`). -/
theorem norm_ofSiteSeq_cube_le (N : ℕ) {s σ : ℝ} (hs : 1 / 2 < s) (hσ : 0 ≤ σ)
    (q : WeightedSeq N s σ) :
    ‖ofSiteSeq N s σ (fun j ↦ (toSiteSeq q j) ^ 3)‖ ≤ quarticHamConst s * ‖q‖ ^ 3 := by
  let Tc2 : AnalyticCircleSobolev s σ → AnalyticCircleSobolev s σ := fun u ↦
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ •
      mulAnalytic hs (by linarith) le_rfl hσ u (mulAnalytic hs (by linarith) le_rfl hσ u u)
  have hTc2_eq : ofSiteSeq N s σ (fun j ↦ (toSiteSeq q j) ^ 3) =
      restrictFn N s σ hs hσ (Tc2 (interpSeq N s σ q)) := by
    rw [← ofSiteSeq_toSiteSeq (restrictFn N s σ hs hσ (Tc2 (interpSeq N s σ q)))]
    congr 1; ext j
    rw [toSiteSeq_restrictFn, ← evalPaper_def]; dsimp only [Tc2]
    rw [evalPaper_smul, evalPaper_def, evalAnalytic_mulAnalytic, evalAnalytic_mulAnalytic]
    have hsq2pi : ((2 * Real.pi : ℝ) : ℂ) =
        (Real.sqrt (2 * Real.pi) : ℂ) * (Real.sqrt (2 * Real.pi) : ℂ) := by
      norm_cast; exact (Real.mul_self_sqrt (by positivity)).symm
    have hne : (Real.sqrt (2 * Real.pi) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (by positivity)).ne'
    have hmul : ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ((Real.sqrt (2 * Real.pi) : ℂ)⁻¹ *
        (evalAnalytic hs hσ (interpSeq N s σ q) (latticeSpacing N * j.1) *
          (evalAnalytic hs hσ (interpSeq N s σ q) (latticeSpacing N * j.1) *
            evalAnalytic hs hσ (interpSeq N s σ q) (latticeSpacing N * j.1)))) =
        (evalPaper hs hσ (interpSeq N s σ q) (latticeSpacing N * j.1)) ^ 3 := by
      rw [hsq2pi, evalPaper_def]; field_simp [hne]
    rw [hmul, evalPaper_interpSeq N hs hσ q j]; norm_cast
  have hTc2_bound : ∀ u : AnalyticCircleSobolev s σ,
      ‖Tc2 u‖ ≤ ((mulAnalyticConst s s) ^ 2 / (2 * Real.pi)) * ‖u‖ ^ 3 := fun u ↦ by
    dsimp only [Tc2]
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have h2 := norm_mulAnalytic_le hs (by linarith) le_rfl hσ u u
    have h3 : ‖mulAnalytic hs (by linarith) le_rfl hσ u
        (mulAnalytic hs (by linarith) le_rfl hσ u u)‖ ≤
        (mulAnalyticConst s s) ^ 2 * ‖u‖ ^ 3 :=
      ((norm_mulAnalytic_le hs (by linarith) le_rfl hσ _ _).trans
        (mul_le_mul_of_nonneg_left h2
          (mul_nonneg (mulAnalyticConst_pos s hs).le (norm_nonneg u)))).trans_eq (by ring)
    exact (mul_le_mul_of_nonneg_left h3 (by positivity)).trans_eq (by ring)
  rw [hTc2_eq, quarticHamConst_def]
  exact norm_le_of_interp_restrict N hs hσ hTc2_bound q

/-- Uniform `N`- and `σ`-independent bound on `X_{H₂}` for `1 / 2 < s` and `σ ≥ 0`
(Lemma 3.4 `(3.51)` `\label{p.f.2}`). -/
theorem norm_hamiltonianVectorField_hamH2_le (N : ℕ) {s σ : ℝ} (hs : 1 / 2 < s) (hσ : 0 ≤ σ)
    (β : ℝ) (z : PhaseSpace N s σ) :
    ‖(phaseSymplecticForm N s σ).hamiltonianVectorField (hamH2 β) z‖ ≤
      quarticHamConst s * |β| * ‖z‖ ^ 3 := by
  rw [hamiltonianVectorField_hamH2]
  simpa only [toSiteSeq_ofSiteSeq] using
    norm_potential_X_le (quarticHamConst_pos hs).le (norm_ofSiteSeq_cube_le N hs hσ) β z

/-- Uniform `N`-, `σ`-, and `a`-independent bound on `X_{H₂ ∘ fromRescaledFourier}` for
`1 / 2 < s`, `σ ≥ 0`, `a ≥ 0` (Lemma 3.4 `(3.51)` `\label{p.f.2}` & Remark 3.3). -/
theorem norm_hamiltonianVectorField_hamH2_fromRescaledFourier_le (N : ℕ) {s σ a : ℝ}
    (hs : 1 / 2 < s) (hσ : 0 ≤ σ) (ha : 0 ≤ a) (β : ℝ) (z : PhaseSpace N s σ) :
    ‖(phaseSymplecticForm N s σ).hamiltonianVectorField
        (fun w ↦ hamH2 β (fromRescaledFourier N s σ a ha w)) z‖ ≤
      quarticHamConst s * |β| * ‖z‖ ^ 3 := by
  rw [hamiltonianVectorField_comp_fromRescaledFourier ha
    ((contDiff_hamH2 β).differentiable (by simp)), hamiltonianVectorField_hamH2]
  calc _ ≤ ‖(⟨ofSiteSeq N s σ
          (fun j ↦ -β * (toSiteSeq (fromRescaledFourier N s σ a ha z).2 j) ^ 3),
          0⟩ : PhaseSpace N s σ)‖ := by
        rw [norm_momentum_phaseSpace]; exact norm_toRescaledFourier_momentum_le N s σ ha _
    _ ≤ quarticHamConst s * |β| * ‖(⟨0, (fromRescaledFourier N s σ a ha z).2⟩ :
          PhaseSpace N s σ)‖ ^ 3 := by
        simpa only [toSiteSeq_ofSiteSeq] using norm_potential_X_le (quarticHamConst_pos hs).le
          (norm_ofSiteSeq_cube_le N hs hσ) β ⟨0, (fromRescaledFourier N s σ a ha z).2⟩
    _ ≤ quarticHamConst s * |β| * ‖z‖ ^ 3 := by
        have hq : ‖(⟨0, (fromRescaledFourier N s σ a ha z).2⟩ : PhaseSpace N s σ)‖ ≤ ‖z‖ := by
          have heq : ‖(⟨0, (fromRescaledFourier N s σ a ha z).2⟩ : PhaseSpace N s σ)‖ =
              ‖(fromRescaledFourier N s σ a ha z).2‖ :=
            (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1
              (by rw [PhaseSpace.norm_sq_eq, norm_zero]; ring)
          rw [heq]
          exact (norm_fromRescaledFourier_snd_le N s σ ha z).trans (norm_snd_le_norm_phaseSpace z)
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hq 3)
          (mul_nonneg (quarticHamConst_pos hs).le (abs_nonneg β))

/-- Exact equivariance of the quartic Hamiltonian vector field under `dbcExtend`. -/
theorem hamiltonianVectorField_hamH2_dbcExtend (N : ℕ) (s σ β : ℝ)
    (w : DBCPhaseSpace N s σ) :
    (phaseSymplecticForm N s σ).hamiltonianVectorField (hamH2 β) (dbcExtend N s σ w) =
      dbcExtend N s σ ((dbcSymplecticForm N s σ).hamiltonianVectorField (dbcHamH2 β) w) := by
  have htot := hamiltonianVectorField_hamTotal_dbcExtend 0 0 β w
  have h0 := hamiltonianVectorField_hamTotal_dbcExtend 0 0 0 w
  have hext_eq : hamTotal 0 0 β = fun z : PhaseSpace N s σ ↦ hamH00 z + hamH2 β z := by
    ext z; rw [hamTotal_def, hamH0_zero_left, hamH1_zero_left, add_zero]
  have hext_0 : hamTotal 0 0 0 = (hamH00 : PhaseSpace N s σ → ℝ) := by
    ext z; rw [hamTotal_def, hamH0_zero_left, hamH1_zero_left, hamH2_zero_left, add_zero, add_zero]
  have hdbc_eq : dbcHamTotal 0 0 β =
      fun u : DBCPhaseSpace N s σ ↦ dbcHamH0 0 u + dbcHamH2 β u := by
    ext u; rw [dbcHamTotal_def, dbcHamH1_zero_left, add_zero]
  have hdbc_0 : dbcHamTotal 0 0 0 = (dbcHamH0 0 : DBCPhaseSpace N s σ → ℝ) := by
    ext u; rw [dbcHamTotal_def, dbcHamH1_zero_left, dbcHamH2_zero_left, add_zero, add_zero]
  have hd_h0 : ContDiff ℝ ⊤ (dbcHamH0 (N := N) (s := s) (σ := σ) 0) :=
    hdbc_0 ▸ contDiff_dbcHamTotal 0 0 0
  have hd_h2 : ContDiff ℝ ⊤ (dbcHamH2 (N := N) (s := s) (σ := σ) β) := by
    have hsub : dbcHamH2 (N := N) (s := s) (σ := σ) β =
        fun u ↦ dbcHamTotal 0 0 β u - dbcHamTotal 0 0 0 u := by ext u; rw [hdbc_eq, hdbc_0]; ring
    exact hsub ▸ (contDiff_dbcHamTotal 0 0 β).sub (contDiff_dbcHamTotal 0 0 0)
  have hadd_ext := (phaseSymplecticForm N s σ).hamiltonianVectorField_const_mul_add_const_mul
    (contDiff_hamH00.differentiable (by simp) (dbcExtend N s σ w))
    ((contDiff_hamH2 β).differentiable (by simp) (dbcExtend N s σ w)) 1 1
  have hadd_dbc := (dbcSymplecticForm N s σ).hamiltonianVectorField_const_mul_add_const_mul
    (hd_h0.differentiable (by simp) w) (hd_h2.differentiable (by simp) w) 1 1
  simp only [one_mul, one_smul] at hadd_ext hadd_dbc
  rw [hext_eq, hadd_ext, hdbc_eq, hadd_dbc, map_add] at htot
  rw [hext_0, hdbc_0] at h0
  rw [h0] at htot
  exact add_left_cancel htot

/-- Uniform `N`- and `σ`-independent bound on `X_{H₂^{DBC}}` on `DBCPhaseSpace N s σ` for
`1 / 2 < s` and `σ ≥ 0` (Lemma 3.4 `(3.51)` `\label{p.f.2}`, intrinsic DBC space). -/
theorem norm_hamiltonianVectorField_dbcHamH2_le (N : ℕ) {s σ : ℝ} (hs : 1 / 2 < s) (hσ : 0 ≤ σ)
    (β : ℝ) (w : DBCPhaseSpace N s σ) :
    ‖(dbcSymplecticForm N s σ).hamiltonianVectorField (dbcHamH2 β) w‖ ≤
      2 * quarticHamConst s * |β| * ‖w‖ ^ 3 := by
  refine le_of_mul_le_mul_left ?_ (Real.sqrt_pos.2 zero_lt_two)
  rw [← norm_dbcExtend N s σ, ← hamiltonianVectorField_hamH2_dbcExtend]
  exact (norm_hamiltonianVectorField_hamH2_le N hs hσ β (dbcExtend N s σ w)).trans_eq
    (by rw [norm_dbcExtend, mul_pow, pow_succ, Real.sq_sqrt zero_le_two]; ring)


end Papers.arxiv_0802_2211
