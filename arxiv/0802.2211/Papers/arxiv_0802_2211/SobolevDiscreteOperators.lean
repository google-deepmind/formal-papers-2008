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

public import Papers.arxiv_0802_2211.AbstractNormalForm
public import Papers.arxiv_0802_2211.LatticeNonlinearitySmoothness

import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sobolev Index Casts, Discrete Laplacian Smoothing, and Rescaling Differences

This module formalizes the Sobolev/analytic index cast operators `weightedCast` and `phaseCast`,
the Section 3.4 discrete-splitting remarks (Remarks 3.5–3.7), and the frequency-rescaling error
bound (Lemma 3.8) from Bambusi, Carati, and Penati (`arXiv:0802.2211v1`), under standard Lean
axioms. Mixed-norm bounds on `castSymmVecField` live in `SobolevMixedBounds.lean`.

## Main declarations

* `Papers.«arxiv-0802.2211».weightedCast`, `phaseCast`, `phaseCastCLM`: canonical linear
  embeddings between weighted Sobolev sequence and phase spaces of differing `(s, σ)` indices.
* `Papers.«arxiv-0802.2211».poissonBracket_hamH00_hamH0Rescaled_sub`,
  `poissonBracket_hamH00_hamH01`, `exists_poissonBracket_hamH00_hamH01_ne_zero`: Remark 3.5
  (`\label{spli.1}`) comparing Fourier and site splittings of `H₀`.
* `Papers.«arxiv-0802.2211».discreteLaplacianSeq`, `norm_cast_discreteLaplacianSeq_le`,
  `norm_cast_hamiltonianVectorField_hamH01_le`: Remarks 3.6–3.7 (`\label{C.r.1a}`, `\label{C.r.1}`).
* `Papers.«arxiv-0802.2211».norm_cast_fromRescaledFourier_sub_le`,
  `norm_cast_toRescaledFourier_sub_le`, `toXiSite_fromRescaledFourier_sub`: Lemma 3.8
  (`\label{3.l.1}`) rescaling estimate in real and complex `(ξ - ψ, i η - ψ̄)` coordinates.

## Source correspondence

* Remarks 3.5, 3.6, and 3.7, and Lemma 3.8 from Section 3.4.

## Implementation notes

* In Remark 3.7 (`(3.65)`), the discrete Laplacian acts in Fourier coordinates as a multiplier by
  `4 sin²(k μ / 2)` (norm `≤ 4`), yielding `‖Δ₁ q‖_{s - s₁, σ} ≤ 4 μ^{s₁} ‖q‖_{s, σ}` for
  `0 ≤ s₁ ≤ 2`. See `README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_0802_2211

/-! ### 1. Sobolev/Analytic Index Casts -/

section IndexCasts

/-- Canonical linear equivalence `WeightedSeq N s₁ σ₁ ≃ₗ[ℝ] WeightedSeq N s₂ σ₂` preserving
Fourier mode coefficients. -/
@[expose] def weightedCast (N : ℕ) (s₁ σ₁ s₂ σ₂ : ℝ) :
    WeightedSeq N s₁ σ₁ ≃ₗ[ℝ] WeightedSeq N s₂ σ₂ where
  toFun p := ⟨p.coeff⟩
  invFun p := ⟨p.coeff⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] lemma weightedCast_coeff (N : ℕ) (s₁ σ₁ s₂ σ₂ : ℝ) (p : WeightedSeq N s₁ σ₁)
    (k : LatticeIdx N) : (weightedCast N s₁ σ₁ s₂ σ₂ p).coeff k = p.coeff k := rfl
@[simp] lemma weightedCast_symm (N : ℕ) (s₁ σ₁ s₂ σ₂ : ℝ) :
    (weightedCast N s₁ σ₁ s₂ σ₂).symm = weightedCast N s₂ σ₂ s₁ σ₁ := rfl
@[simp] lemma toSiteSeq_weightedCast (N : ℕ) (s₁ σ₁ s₂ σ₂ : ℝ) (p : WeightedSeq N s₁ σ₁)
    (j : LatticeIdx N) : toSiteSeq (weightedCast N s₁ σ₁ s₂ σ₂ p) j = toSiteSeq p j := rfl

/-- Continuous linear map form of `weightedCast`. -/
noncomputable def weightedCastCLM (N : ℕ) (s₁ σ₁ s₂ σ₂ : ℝ) :
    WeightedSeq N s₁ σ₁ →L[ℝ] WeightedSeq N s₂ σ₂ :=
  (weightedCast N s₁ σ₁ s₂ σ₂).toLinearMap.toContinuousLinearMap

@[simp] lemma weightedCastCLM_apply (N : ℕ) (s₁ σ₁ s₂ σ₂ : ℝ) (p : WeightedSeq N s₁ σ₁) :
    weightedCastCLM N s₁ σ₁ s₂ σ₂ p = weightedCast N s₁ σ₁ s₂ σ₂ p := by simp [weightedCastCLM]

/-- Contraction bound `‖weightedCast p‖_{s₂, σ₂} ≤ ‖p‖_{s₁, σ₁}` for `s₂ ≤ s₁` and `σ₂ ≤ σ₁`. -/
theorem norm_weightedCast_le {N : ℕ} {s₁ σ₁ s₂ σ₂ : ℝ} (hs : s₂ ≤ s₁) (hσ : σ₂ ≤ σ₁)
    (p : WeightedSeq N s₁ σ₁) : ‖weightedCast N s₁ σ₁ s₂ σ₂ p‖ ≤ ‖p‖ := by
  have hsq : ‖weightedCast N s₁ σ₁ s₂ σ₂ p‖ ^ 2 ≤ ‖p‖ ^ 2 := by
    rw [WeightedSeq.norm_sq_eq, WeightedSeq.norm_sq_eq]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_) (latticeSpacing_pos N).le
    rw [weightedCast_coeff]
    have hw : sobolevWeight (2 * s₂) (2 * σ₂) k.1 ≤ sobolevWeight (2 * s₁) (2 * σ₁) k.1 := by
      rw [sobolevWeight_def, sobolevWeight_def]
      exact mul_le_mul
        (Real.rpow_le_rpow_of_exponent_le (one_le_modeBracket k.1) (by linarith))
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)))
        (Real.exp_pos _).le (Real.rpow_pos_of_pos (modeBracket_pos k.1) _).le
    exact mul_le_mul_of_nonneg_right hw (sq_nonneg _)
  nlinarith [norm_nonneg (weightedCast N s₁ σ₁ s₂ σ₂ p), norm_nonneg p]

/-- Canonical linear equivalence `PhaseSpace N s₁ σ₁ ≃ₗ[ℝ] PhaseSpace N s₂ σ₂` preserving
Fourier mode coefficients. -/
@[expose] def phaseCast (N : ℕ) (s₁ σ₁ s₂ σ₂ : ℝ) :
    PhaseSpace N s₁ σ₁ ≃ₗ[ℝ] PhaseSpace N s₂ σ₂ where
  toFun z := ⟨weightedCast N s₁ σ₁ s₂ σ₂ z.1, weightedCast N s₁ σ₁ s₂ σ₂ z.2⟩
  invFun z := ⟨weightedCast N s₂ σ₂ s₁ σ₁ z.1, weightedCast N s₂ σ₂ s₁ σ₁ z.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] lemma phaseCast_fst (N : ℕ) (s₁ σ₁ s₂ σ₂ : ℝ) (z : PhaseSpace N s₁ σ₁) :
    (phaseCast N s₁ σ₁ s₂ σ₂ z).1 = weightedCast N s₁ σ₁ s₂ σ₂ z.1 := rfl
@[simp] lemma phaseCast_snd (N : ℕ) (s₁ σ₁ s₂ σ₂ : ℝ) (z : PhaseSpace N s₁ σ₁) :
    (phaseCast N s₁ σ₁ s₂ σ₂ z).2 = weightedCast N s₁ σ₁ s₂ σ₂ z.2 := rfl
@[simp] lemma phaseCast_symm (N : ℕ) (s₁ σ₁ s₂ σ₂ : ℝ) :
    (phaseCast N s₁ σ₁ s₂ σ₂).symm = phaseCast N s₂ σ₂ s₁ σ₁ := rfl
@[simp] lemma phaseCast_self (N : ℕ) (s σ : ℝ) (z : PhaseSpace N s σ) :
    phaseCast N s σ s σ z = z := rfl
lemma phaseCast_comp (N : ℕ) (s₁ σ₁ s₂ σ₂ s₃ σ₃ : ℝ) (z : PhaseSpace N s₁ σ₁) :
    phaseCast N s₂ σ₂ s₃ σ₃ (phaseCast N s₁ σ₁ s₂ σ₂ z) = phaseCast N s₁ σ₁ s₃ σ₃ z := rfl

/-- Continuous linear map form of `phaseCast`. -/
noncomputable def phaseCastCLM (N : ℕ) (s₁ σ₁ s₂ σ₂ : ℝ) :
    PhaseSpace N s₁ σ₁ →L[ℝ] PhaseSpace N s₂ σ₂ :=
  (phaseCast N s₁ σ₁ s₂ σ₂).toLinearMap.toContinuousLinearMap

@[simp] lemma phaseCastCLM_apply (N : ℕ) (s₁ σ₁ s₂ σ₂ : ℝ) (z : PhaseSpace N s₁ σ₁) :
    phaseCastCLM N s₁ σ₁ s₂ σ₂ z = phaseCast N s₁ σ₁ s₂ σ₂ z := by simp [phaseCastCLM]

/-- Contraction bound `‖phaseCast z‖_{s₂, σ₂} ≤ ‖z‖_{s₁, σ₁}` for `s₂ ≤ s₁` and `σ₂ ≤ σ₁`. -/
theorem norm_phaseCast_le {N : ℕ} {s₁ σ₁ s₂ σ₂ : ℝ} (hs : s₂ ≤ s₁) (hσ : σ₂ ≤ σ₁)
    (z : PhaseSpace N s₁ σ₁) :
    ‖phaseCast N s₁ σ₁ s₂ σ₂ z‖ ≤ ‖z‖ := by
  have hsq : ‖phaseCast N s₁ σ₁ s₂ σ₂ z‖ ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [PhaseSpace.norm_sq_eq, PhaseSpace.norm_sq_eq]
    exact add_le_add
      (pow_le_pow_left₀ (norm_nonneg _) (norm_weightedCast_le hs hσ z.1) 2)
      (pow_le_pow_left₀ (norm_nonneg _) (norm_weightedCast_le hs hσ z.2) 2)
  nlinarith [norm_nonneg (phaseCast N s₁ σ₁ s₂ σ₂ z), norm_nonneg z]

@[simp]
lemma phaseCast_fromRescaledFourier (N : ℕ) (s₁ σ₁ s₂ σ₂ a : ℝ) (ha : 0 ≤ a)
    (z : PhaseSpace N s₁ σ₁) :
    phaseCast N s₁ σ₁ s₂ σ₂ (fromRescaledFourier N s₁ σ₁ a ha z) =
      fromRescaledFourier N s₂ σ₂ a ha (phaseCast N s₁ σ₁ s₂ σ₂ z) := by
  ext k <;> simp

@[simp]
lemma phaseCast_toRescaledFourier (N : ℕ) (s₁ σ₁ s₂ σ₂ a : ℝ) (ha : 0 ≤ a)
    (z : PhaseSpace N s₁ σ₁) :
    phaseCast N s₁ σ₁ s₂ σ₂ (toRescaledFourier N s₁ σ₁ a ha z) =
      toRescaledFourier N s₂ σ₂ a ha (phaseCast N s₁ σ₁ s₂ σ₂ z) := by
  ext k <;> simp

@[simp]
lemma phaseCast_harmonicFlow (N : ℕ) (s₁ σ₁ s₂ σ₂ t : ℝ) (z : PhaseSpace N s₁ σ₁) :
    phaseCast N s₁ σ₁ s₂ σ₂ (harmonicFlow N s₁ σ₁ t z) =
      harmonicFlow N s₂ σ₂ t (phaseCast N s₁ σ₁ s₂ σ₂ z) := by
  ext k <;> simp

@[simp]
lemma phaseCast_reflectPhase (N : ℕ) (s₁ σ₁ s₂ σ₂ : ℝ) (z : PhaseSpace N s₁ σ₁) :
    phaseCast N s₁ σ₁ s₂ σ₂ (reflectPhase N s₁ σ₁ z) =
      reflectPhase N s₂ σ₂ (phaseCast N s₁ σ₁ s₂ σ₂ z) := by
  ext k <;> simp [reflectPhase_fst_coeff, reflectPhase_snd_coeff]

@[simp]
lemma phaseCast_skewProj (N : ℕ) (s₁ σ₁ s₂ σ₂ : ℝ) (z : PhaseSpace N s₁ σ₁) :
    phaseCast N s₁ σ₁ s₂ σ₂ (skewProj N s₁ σ₁ z) =
      skewProj N s₂ σ₂ (phaseCast N s₁ σ₁ s₂ σ₂ z) := by
  ext k <;> simp [skewProj_fst_coeff, skewProj_snd_coeff]

@[simp]
lemma isSkewSymmetric_phaseCast_iff {N : ℕ} {s₁ σ₁ s₂ σ₂ : ℝ} (z : PhaseSpace N s₁ σ₁) :
    IsSkewSymmetric (phaseCast N s₁ σ₁ s₂ σ₂ z) ↔ IsSkewSymmetric z := by
  simp [isSkewSymmetric_def]

@[simp]
lemma toPsiSite_phaseCast (N : ℕ) (s₁ σ₁ s₂ σ₂ : ℝ) (z : PhaseSpace N s₁ σ₁) (j : LatticeIdx N) :
    toPsiSite (phaseCast N s₁ σ₁ s₂ σ₂ z) j = toPsiSite z j := by
  simp [toPsiSite_def, psiCoeff_def]

@[simp]
lemma toXiSite_phaseCast (N : ℕ) (s₁ σ₁ s₂ σ₂ : ℝ) (z : PhaseSpace N s₁ σ₁) (j : LatticeIdx N) :
    toXiSite (phaseCast N s₁ σ₁ s₂ σ₂ z) j = toXiSite z j := by
  simp [toXiSite_def]

@[simp]
lemma toEtaSite_phaseCast (N : ℕ) (s₁ σ₁ s₂ σ₂ : ℝ) (z : PhaseSpace N s₁ σ₁) (j : LatticeIdx N) :
    toEtaSite (phaseCast N s₁ σ₁ s₂ σ₂ z) j = toEtaSite z j := by
  simp [toEtaSite_def]

theorem isSymplectomorphism_phaseCast (N : ℕ) (s₁ σ₁ s₂ σ₂ : ℝ) :
    TauCeti.SymplecticForm.IsSymplectomorphism
      (phaseSymplecticForm N s₁ σ₁) (phaseSymplecticForm N s₂ σ₂)
      (phaseCast N s₁ σ₁ s₂ σ₂) := by
  rw [TauCeti.SymplecticForm.isSymplectomorphism_iff]
  intro z w
  rfl

/-- Compatibility of Hamiltonian vector fields under `phaseCast`. -/
theorem hamiltonianVectorField_phaseCast {N : ℕ} {s₁ σ₁ s₂ σ₂ : ℝ}
    {F : PhaseSpace N s₁ σ₁ → ℝ} {F' : PhaseSpace N s₂ σ₂ → ℝ}
    (hF' : Differentiable ℝ F') (heq : ∀ z, F' (phaseCast N s₁ σ₁ s₂ σ₂ z) = F z)
    (z : PhaseSpace N s₁ σ₁) :
    phaseCast N s₁ σ₁ s₂ σ₂ ((phaseSymplecticForm N s₁ σ₁).hamiltonianVectorField F z) =
      (phaseSymplecticForm N s₂ σ₂).hamiltonianVectorField F' (phaseCast N s₁ σ₁ s₂ σ₂ z) := by
  rw [(phaseSymplecticForm N s₂ σ₂).eq_hamiltonianVectorField_iff]
  intro v
  let v₀ : PhaseSpace N s₁ σ₁ := phaseCast N s₂ σ₂ s₁ σ₁ v
  have hv : phaseCast N s₁ σ₁ s₂ σ₂ v₀ = v := rfl
  rw [← hv]
  have hcomp : HasFDerivAt (fun w ↦ F' (phaseCastCLM N s₁ σ₁ s₂ σ₂ w))
      ((fderiv ℝ F' (phaseCast N s₁ σ₁ s₂ σ₂ z)).comp (phaseCastCLM N s₁ σ₁ s₂ σ₂)) z :=
    (hF' (phaseCast N s₁ σ₁ s₂ σ₂ z)).hasFDerivAt.comp z
      (phaseCastCLM N s₁ σ₁ s₂ σ₂).hasFDerivAt
  rw [show (fun w ↦ F' (phaseCastCLM N s₁ σ₁ s₂ σ₂ w)) = F from funext fun w ↦ by
    simp [phaseCastCLM_apply, heq w]] at hcomp
  have hfd : fderiv ℝ F' (phaseCast N s₁ σ₁ s₂ σ₂ z) (phaseCast N s₁ σ₁ s₂ σ₂ v₀) =
      fderiv ℝ F z v₀ := by
    simpa [phaseCastCLM_apply] using
      congrArg (fun L : PhaseSpace N s₁ σ₁ →L[ℝ] ℝ ↦ L v₀) hcomp.fderiv.symm
  rw [hfd, ← (phaseSymplecticForm N s₁ σ₁).apply_hamiltonianVectorField F z v₀]
  exact (isSymplectomorphism_phaseCast N s₁ σ₁ s₂ σ₂).apply
    ((phaseSymplecticForm N s₁ σ₁).hamiltonianVectorField F z) v₀

/-- Compatibility of Poisson brackets under `phaseCast`. -/
theorem poissonBracket_phaseCast {N : ℕ} {s₁ σ₁ s₂ σ₂ : ℝ}
    {F G : PhaseSpace N s₁ σ₁ → ℝ} {F' G' : PhaseSpace N s₂ σ₂ → ℝ}
    (hF' : Differentiable ℝ F') (hG' : Differentiable ℝ G')
    (heqF : ∀ z, F' (phaseCast N s₁ σ₁ s₂ σ₂ z) = F z)
    (heqG : ∀ z, G' (phaseCast N s₁ σ₁ s₂ σ₂ z) = G z)
    (z : PhaseSpace N s₁ σ₁) :
    (phaseSymplecticForm N s₂ σ₂).poissonBracket F' G' (phaseCast N s₁ σ₁ s₂ σ₂ z) =
      (phaseSymplecticForm N s₁ σ₁).poissonBracket F G z := by
  rw [(phaseSymplecticForm N s₂ σ₂).poissonBracket_def,
    (phaseSymplecticForm N s₁ σ₁).poissonBracket_def,
    ← hamiltonianVectorField_phaseCast hF' heqF z,
    ← hamiltonianVectorField_phaseCast hG' heqG z]
  exact (isSymplectomorphism_phaseCast N s₁ σ₁ s₂ σ₂).apply _ _

/-- Compatibility of symmetric multilinear vector fields `symmVecField` under `phaseCast`. -/
theorem symmVecField_phaseCast {N : ℕ} {s₁ σ₁ s₂ σ₂ : ℝ} {r : ℕ}
    (f : HomogHamSpace N s₁ σ₁ r) (f' : HomogHamSpace N s₂ σ₂ r)
    (heq : ∀ z, f' (phaseCast N s₁ σ₁ s₂ σ₂ z) = f z)
    (v : Fin (r + 1) → PhaseSpace N s₁ σ₁) :
    phaseCast N s₁ σ₁ s₂ σ₂ (f.symmVecField v) =
      f'.symmVecField (fun i ↦ phaseCast N s₁ σ₁ s₂ σ₂ (v i)) := by
  let M₁ : ContinuousMultilinearMap ℝ (fun _ : Fin (r + 1) ↦ PhaseSpace N s₁ σ₁)
      (PhaseSpace N s₂ σ₂) :=
    (phaseCastCLM N s₁ σ₁ s₂ σ₂).compContinuousMultilinearMap f.symmVecField
  let M₂ : ContinuousMultilinearMap ℝ (fun _ : Fin (r + 1) ↦ PhaseSpace N s₁ σ₁)
      (PhaseSpace N s₂ σ₂) :=
    f'.symmVecField.compContinuousLinearMap (fun _ ↦ phaseCastCLM N s₁ σ₁ s₂ σ₂)
  have h1 : M₁.toMultilinearMap.IsSymmetric := by
    rw [MultilinearMap.isSymmetric_iff]; intro τ u
    change phaseCastCLM N s₁ σ₁ s₂ σ₂ (f.symmVecField (u ∘ τ)) =
      phaseCastCLM N s₁ σ₁ s₂ σ₂ (f.symmVecField u)
    exact congrArg (phaseCastCLM N s₁ σ₁ s₂ σ₂) (f.symmVecField_spec.1.apply_comp τ u)
  have h2 : M₂.toMultilinearMap.IsSymmetric := by
    rw [MultilinearMap.isSymmetric_iff]; intro τ u
    change f'.symmVecField (fun i ↦ phaseCastCLM N s₁ σ₁ s₂ σ₂ (u (τ i))) =
      f'.symmVecField (fun i ↦ phaseCastCLM N s₁ σ₁ s₂ σ₂ (u i))
    exact f'.symmVecField_spec.1.apply_comp τ (fun i ↦ phaseCastCLM N s₁ σ₁ s₂ σ₂ (u i))
  have hdiag : ∀ z : PhaseSpace N s₁ σ₁, M₁ (fun _ ↦ z) = M₂ (fun _ ↦ z) := fun z ↦ by
    change phaseCastCLM N s₁ σ₁ s₂ σ₂ (f.symmVecField (fun _ ↦ z)) =
      f'.symmVecField (fun _ ↦ phaseCastCLM N s₁ σ₁ s₂ σ₂ z)
    simp only [phaseCastCLM_apply]
    rw [← f.symmVecField_spec.2 z, ← f'.symmVecField_spec.2 (phaseCast N s₁ σ₁ s₂ σ₂ z)]
    exact hamiltonianVectorField_phaseCast f'.isHomog.differentiable heq z
  let ω := phaseSymplecticForm N s₂ σ₂
  have hsep : ∀ u₁ u₂ : PhaseSpace N s₂ σ₂, (∀ w, ω u₁ w = ω u₂ w) → u₁ = u₂ := fun u₁ u₂ h ↦ by
    refine sub_eq_zero.mp (((LinearMap.IsAlt.isRefl ω.isAlt).nondegenerate_iff_separatingLeft.mp
      ω.nondegenerate) (u₁ - u₂) fun w ↦ ?_)
    rw [map_sub, LinearMap.sub_apply]; exact sub_eq_zero.mpr (h w)
  refine hsep _ _ fun w ↦ ?_
  let Lw : PhaseSpace N s₂ σ₂ →ₗ[ℝ] ℝ :=
    { toFun := fun u ↦ ω u w
      map_add' := fun u₁ u₂ ↦ by change ω.toBilinForm _ w = _; rw [map_add, LinearMap.add_apply]
      map_smul' := fun c u ↦ by
        change ω.toBilinForm _ w = c • _; rw [_root_.map_smul, LinearMap.smul_apply] }
  have hs1 : (Lw.compMultilinearMap M₁.toMultilinearMap).IsSymmetric := by
    rw [MultilinearMap.isSymmetric_iff]; intro τ u
    change Lw (M₁ (u ∘ τ)) = Lw (M₁ u); exact congrArg Lw (h1.apply_comp τ u)
  have hs2 : (Lw.compMultilinearMap M₂.toMultilinearMap).IsSymmetric := by
    rw [MultilinearMap.isSymmetric_iff]; intro τ u
    change Lw (M₂ (u ∘ τ)) = Lw (M₂ u); exact congrArg Lw (h2.apply_comp τ u)
  have hdiagw : (Lw.compMultilinearMap M₁.toMultilinearMap).evalDiag =
      (Lw.compMultilinearMap M₂.toMultilinearMap).evalDiag := by
    ext z; simp only [MultilinearMap.evalDiag_apply, LinearMap.compMultilinearMap_apply]
    exact congrArg Lw (hdiag z)
  exact DFunLike.congr_fun (hs1.eq_of_evalDiag_eq hs2 hdiagw) v

end IndexCasts

/-! ### 2. Trigonometric Bounds and Diagonal Fourier Multipliers -/

section DiagonalMultipliers

/-- For all `x : ℝ` and `0 ≤ s₁ ≤ 2`, `sin(x)² ≤ |x|^{s₁}`. -/
theorem sin_sq_le_abs_rpow {x s₁ : ℝ} (hs0 : 0 ≤ s₁) (hs2 : s₁ ≤ 2) :
    Real.sin x ^ 2 ≤ |x| ^ s₁ := by
  by_cases hx1 : |x| ≤ 1
  · by_cases hx0 : x = 0
    · subst hx0
      simp only [Real.sin_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, abs_zero]
      positivity
    · have hxp : 0 < |x| := abs_pos.mpr hx0
      have hsin : Real.sin x ^ 2 ≤ |x| ^ (2 : ℝ) := by
        have habs : |Real.sin x| ≤ |x| := Real.abs_sin_le_abs
        have hsq : |Real.sin x| ^ 2 ≤ |x| ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) habs 2
        simpa [sq_abs] using hsq
      exact hsin.trans (Real.rpow_le_rpow_of_exponent_ge hxp hx1 hs2)
  · have hxgt : 1 ≤ |x| := (not_le.mp hx1).le
    calc Real.sin x ^ 2 ≤ 1 := Real.sin_sq_le_one x
      _ = (1 : ℝ) ^ s₁ := (Real.one_rpow s₁).symm
      _ ≤ |x| ^ s₁ := Real.rpow_le_rpow zero_le_one hxgt hs0

private lemma abs_halfAngle_le (N : ℕ) (k : ℤ) :
    |(k : ℝ) * Real.pi / (2 * (N : ℝ) + 2)| ≤ latticeSpacing N * modeBracket k := by
  have hμ : latticeSpacing N = Real.pi / ((N : ℝ) + 1) := latticeSpacing_def N
  have hrew : (k : ℝ) * Real.pi / (2 * (N : ℝ) + 2) =
      (k : ℝ) * latticeSpacing N / 2 := by
    rw [hμ]; field_simp
  rw [hrew, abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2), abs_mul,
    abs_of_pos (latticeSpacing_pos N)]
  have hb : |(k : ℝ)| ≤ modeBracket k := by rw [modeBracket_def]; exact le_max_right 1 _
  nlinarith [latticeSpacing_pos N, modeBracket_pos k]

/-- Spectral multiplier bound `4 sin²(k π / (2 N + 2)) ≤ 4 μ^{s₁} [k]^{s₁}` for `0 ≤ s₁ ≤ 2`. -/
theorem four_sin_sq_le_rpow (N : ℕ) {s₁ : ℝ} (hs0 : 0 ≤ s₁) (hs2 : s₁ ≤ 2) (k : ℤ) :
    4 * Real.sin ((k : ℝ) * Real.pi / (2 * (N : ℝ) + 2)) ^ 2 ≤
      4 * (latticeSpacing N * modeBracket k) ^ s₁ := by
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  exact (sin_sq_le_abs_rpow hs0 hs2).trans
    (Real.rpow_le_rpow (abs_nonneg _) (abs_halfAngle_le N k) hs0)

/-- Frequency shift bound `0 ≤ ν_k ≤ 2 a μ^{s₁} [k]^{s₁}` for `0 ≤ a` and `0 ≤ s₁ ≤ 2`. -/
theorem freqShift_le_rpow (N : ℕ) {a s₁ : ℝ} (ha : 0 ≤ a) (hs0 : 0 ≤ s₁) (hs2 : s₁ ≤ 2)
    (k : ℤ) :
    0 ≤ freqShift N a k ∧
      freqShift N a k ≤ 2 * a * (latticeSpacing N * modeBracket k) ^ s₁ := by
  refine ⟨freqShift_nonneg N ha k, ?_⟩
  rw [freqShift_def]
  have hω : 1 ≤ modeFreq N a k := one_le_modeFreq N ha k
  have hωsq : modeFreq N a k ^ 2 =
      1 + 4 * a * Real.sin ((k : ℝ) * Real.pi / (2 * (N : ℝ) + 2)) ^ 2 := by
    rw [modeFreq_def, Real.sq_sqrt (by positivity)]
  have hnum : modeFreq N a k - 1 =
      4 * a * Real.sin ((k : ℝ) * Real.pi / (2 * (N : ℝ) + 2)) ^ 2 / (modeFreq N a k + 1) := by
    rw [eq_div_iff (by linarith)]
    linarith [hωsq]
  rw [hnum, div_le_iff₀ (by linarith)]
  have h1 : 4 * a * Real.sin ((k : ℝ) * Real.pi / (2 * (N : ℝ) + 2)) ^ 2 ≤
      4 * a * (latticeSpacing N * modeBracket k) ^ s₁ :=
    mul_le_mul_of_nonneg_left
      ((sin_sq_le_abs_rpow hs0 hs2).trans
        (Real.rpow_le_rpow (abs_nonneg _) (abs_halfAngle_le N k) hs0))
      (by positivity)
  have hnn : 0 ≤ 2 * a * (latticeSpacing N * modeBracket k) ^ s₁ :=
    mul_nonneg (by positivity)
      (Real.rpow_nonneg (mul_nonneg (latticeSpacing_pos N).le (modeBracket_pos k).le) _)
  calc 4 * a * Real.sin ((k : ℝ) * Real.pi / (2 * (N : ℝ) + 2)) ^ 2
      ≤ 4 * a * (latticeSpacing N * modeBracket k) ^ s₁ := h1
    _ = (2 * a * (latticeSpacing N * modeBracket k) ^ s₁) * 2 := by ring
    _ ≤ (2 * a * (latticeSpacing N * modeBracket k) ^ s₁) * (modeFreq N a k + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) hnn

/-- Rescaling factor bound `0 ≤ √ω_k - 1 ≤ a μ^{s₁} [k]^{s₁}` for `0 ≤ a` and `0 ≤ s₁ ≤ 2`. -/
theorem sqrt_modeFreq_sub_one_le_rpow (N : ℕ) {a s₁ : ℝ} (ha : 0 ≤ a) (hs0 : 0 ≤ s₁)
    (hs2 : s₁ ≤ 2) (k : ℤ) :
    0 ≤ Real.sqrt (modeFreq N a k) - 1 ∧
      Real.sqrt (modeFreq N a k) - 1 ≤ a * (latticeSpacing N * modeBracket k) ^ s₁ := by
  have hω : 1 ≤ modeFreq N a k := one_le_modeFreq N ha k
  have hsω : 1 ≤ Real.sqrt (modeFreq N a k) := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hω
  refine ⟨by linarith, ?_⟩
  have hnum : Real.sqrt (modeFreq N a k) - 1 =
      (modeFreq N a k - 1) / (Real.sqrt (modeFreq N a k) + 1) := by
    rw [eq_div_iff (by linarith)]
    nlinarith [Real.sq_sqrt (by linarith : 0 ≤ modeFreq N a k)]
  rw [hnum, div_le_iff₀ (by linarith)]
  have hnn : 0 ≤ a * (latticeSpacing N * modeBracket k) ^ s₁ :=
    mul_nonneg ha (Real.rpow_nonneg (mul_nonneg (latticeSpacing_pos N).le (modeBracket_pos k).le) _)
  calc modeFreq N a k - 1
      = freqShift N a k := by rw [freqShift_def]
    _ ≤ 2 * a * (latticeSpacing N * modeBracket k) ^ s₁ := (freqShift_le_rpow N ha hs0 hs2 k).2
    _ ≤ a * (latticeSpacing N * modeBracket k) ^ s₁ * (Real.sqrt (modeFreq N a k) + 1) := by
        nlinarith

/-- Inverse rescaling factor bound `0 ≤ 1 - 1/√ω_k ≤ a μ^{s₁} [k]^{s₁}` for `0 ≤ a` and
`0 ≤ s₁ ≤ 2`. -/
theorem one_sub_inv_sqrt_modeFreq_le_rpow (N : ℕ) {a s₁ : ℝ} (ha : 0 ≤ a) (hs0 : 0 ≤ s₁)
    (hs2 : s₁ ≤ 2) (k : ℤ) :
    0 ≤ 1 - (Real.sqrt (modeFreq N a k))⁻¹ ∧
      1 - (Real.sqrt (modeFreq N a k))⁻¹ ≤ a * (latticeSpacing N * modeBracket k) ^ s₁ := by
  have hω : 1 ≤ modeFreq N a k := one_le_modeFreq N ha k
  have hsω : 1 ≤ Real.sqrt (modeFreq N a k) := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hω
  have hinv : 1 - (Real.sqrt (modeFreq N a k))⁻¹ =
      (Real.sqrt (modeFreq N a k) - 1) / Real.sqrt (modeFreq N a k) := by
    field_simp [(by linarith : Real.sqrt (modeFreq N a k) ≠ 0)]
  rw [hinv]
  have ⟨h0, hle⟩ := sqrt_modeFreq_sub_one_le_rpow N ha hs0 hs2 k
  refine ⟨div_nonneg h0 (by linarith), ?_⟩
  exact (div_le_self h0 hsω).trans hle

/-- Diagonal Fourier scaling linear operator `(p̂_k, q̂_k) ↦ (m₁ k p̂_k, m₂ k q̂_k)`. -/
noncomputable def diagScalePhase (N : ℕ) (s σ : ℝ) (m₁ m₂ : LatticeIdx N → ℝ) :
    PhaseSpace N s σ →L[ℝ] PhaseSpace N s σ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z ↦ ⟨⟨fun k ↦ m₁ k * z.1.coeff k⟩, ⟨fun k ↦ m₂ k * z.2.coeff k⟩⟩
      map_add' := fun _ _ ↦ by ext k <;> simp <;> ring
      map_smul' := fun _ _ ↦ by ext k <;> simp <;> ring }

@[simp]
lemma diagScalePhase_fst_coeff (N : ℕ) (s σ : ℝ) (m₁ m₂ : LatticeIdx N → ℝ)
    (z : PhaseSpace N s σ) (k : LatticeIdx N) :
    (diagScalePhase N s σ m₁ m₂ z).1.coeff k = m₁ k * z.1.coeff k := by
  simp [diagScalePhase]

@[simp]
lemma diagScalePhase_snd_coeff (N : ℕ) (s σ : ℝ) (m₁ m₂ : LatticeIdx N → ℝ)
    (z : PhaseSpace N s σ) (k : LatticeIdx N) :
    (diagScalePhase N s σ m₁ m₂ z).2.coeff k = m₂ k * z.2.coeff k := by
  simp [diagScalePhase]

/-- Mixed-norm bound on `diagScalePhase` under multiplier bounds `|mᵢ k| ≤ C (μ [k])^{s₁}`. -/
theorem norm_phaseCast_diagScalePhase_le {N : ℕ} {s σ s₁ C : ℝ} (hC : 0 ≤ C)
    (m₁ m₂ : LatticeIdx N → ℝ)
    (hm₁ : ∀ k : LatticeIdx N, |m₁ k| ≤ C * (latticeSpacing N * modeBracket k.1) ^ s₁)
    (hm₂ : ∀ k : LatticeIdx N, |m₂ k| ≤ C * (latticeSpacing N * modeBracket k.1) ^ s₁)
    (z : PhaseSpace N s σ) :
    ‖phaseCast N s σ (s - s₁) σ (diagScalePhase N s σ m₁ m₂ z)‖ ≤
      C * (latticeSpacing N) ^ s₁ * ‖z‖ := by
  have hμ : 0 < latticeSpacing N := latticeSpacing_pos N
  have hterm : ∀ (m : LatticeIdx N → ℝ)
      (hm : ∀ k : LatticeIdx N, |m k| ≤ C * (latticeSpacing N * modeBracket k.1) ^ s₁)
      (k : LatticeIdx N) (c : ℝ),
      sobolevWeight (2 * (s - s₁)) (2 * σ) k.1 * (m k * c) ^ 2 ≤
        (C * latticeSpacing N ^ s₁) ^ 2 *
          (sobolevWeight (2 * s) (2 * σ) k.1 * c ^ 2) := by
    intro m hm k c
    have hmk : |m k| ^ 2 ≤ (C * latticeSpacing N ^ s₁ * modeBracket k.1 ^ s₁) ^ 2 := by
      refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
      calc |m k| ≤ C * (latticeSpacing N * modeBracket k.1) ^ s₁ := hm k
        _ = C * latticeSpacing N ^ s₁ * modeBracket k.1 ^ s₁ := by
            rw [Real.mul_rpow hμ.le (modeBracket_pos k.1).le, mul_assoc]
    rw [sq_abs] at hmk
    have hw : sobolevWeight (2 * (s - s₁)) (2 * σ) k.1 * (modeBracket k.1 ^ s₁) ^ 2 =
        sobolevWeight (2 * s) (2 * σ) k.1 := by
      simp only [sobolevWeight_def]
      rw [mul_right_comm _ (Real.exp _), ← Real.rpow_two,
        ← Real.rpow_mul (modeBracket_pos k.1).le, ← Real.rpow_add (modeBracket_pos k.1)]
      congr 2; ring_nf
    calc sobolevWeight (2 * (s - s₁)) (2 * σ) k.1 * (m k * c) ^ 2
        = sobolevWeight (2 * (s - s₁)) (2 * σ) k.1 * (m k) ^ 2 * c ^ 2 := by ring
      _ ≤ sobolevWeight (2 * (s - s₁)) (2 * σ) k.1 *
            (C * latticeSpacing N ^ s₁ * modeBracket k.1 ^ s₁) ^ 2 * c ^ 2 := by
          gcongr
          exact (sobolevWeight_pos _ _ _).le
      _ = (C * latticeSpacing N ^ s₁) ^ 2 *
            ((sobolevWeight (2 * (s - s₁)) (2 * σ) k.1 * (modeBracket k.1 ^ s₁) ^ 2) *
              c ^ 2) := by ring
      _ = (C * latticeSpacing N ^ s₁) ^ 2 * (sobolevWeight (2 * s) (2 * σ) k.1 * c ^ 2) := by
          rw [hw]
  have hsq : ‖phaseCast N s σ (s - s₁) σ (diagScalePhase N s σ m₁ m₂ z)‖ ^ 2 ≤
      (C * (latticeSpacing N) ^ s₁ * ‖z‖) ^ 2 := by
    rw [PhaseSpace.norm_sq_eq, WeightedSeq.norm_sq_eq, WeightedSeq.norm_sq_eq, mul_pow,
      PhaseSpace.norm_sq_eq, WeightedSeq.norm_sq_eq, WeightedSeq.norm_sq_eq]
    calc latticeSpacing N * ∑ k, sobolevWeight (2 * (s - s₁)) (2 * σ) k.1 *
            (m₁ k * z.1.coeff k) ^ 2 +
          latticeSpacing N * ∑ k, sobolevWeight (2 * (s - s₁)) (2 * σ) k.1 *
            (m₂ k * z.2.coeff k) ^ 2
        ≤ latticeSpacing N * ∑ k, (C * latticeSpacing N ^ s₁) ^ 2 *
              (sobolevWeight (2 * s) (2 * σ) k.1 * (z.1.coeff k) ^ 2) +
            latticeSpacing N * ∑ k, (C * latticeSpacing N ^ s₁) ^ 2 *
              (sobolevWeight (2 * s) (2 * σ) k.1 * (z.2.coeff k) ^ 2) :=
          add_le_add
            (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hterm m₁ hm₁ k (z.1.coeff k))
              hμ.le)
            (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hterm m₂ hm₂ k (z.2.coeff k))
              hμ.le)
      _ = (C * latticeSpacing N ^ s₁) ^ 2 *
            (latticeSpacing N * ∑ k, sobolevWeight (2 * s) (2 * σ) k.1 * (z.1.coeff k) ^ 2 +
              latticeSpacing N * ∑ k, sobolevWeight (2 * s) (2 * σ) k.1 * (z.2.coeff k) ^ 2) := by
          simp_rw [← Finset.mul_sum]; ring
  have hnn : 0 ≤ C * (latticeSpacing N) ^ s₁ * ‖z‖ :=
    mul_nonneg (mul_nonneg hC (Real.rpow_nonneg hμ.le s₁)) (norm_nonneg z)
  nlinarith [norm_nonneg (phaseCast N s σ (s - s₁) σ (diagScalePhase N s σ m₁ m₂ z))]

/-- Diagonal rotational Fourier operator `(p̂_k, q̂_k) ↦ (-m k q̂_k, m k p̂_k)`. -/
noncomputable def diagRotPhase (N : ℕ) (s σ : ℝ) (m : LatticeIdx N → ℝ) :
    PhaseSpace N s σ →L[ℝ] PhaseSpace N s σ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z ↦ ⟨⟨fun k ↦ -m k * z.2.coeff k⟩, ⟨fun k ↦ m k * z.1.coeff k⟩⟩
      map_add' := fun _ _ ↦ by ext k <;> simp <;> ring
      map_smul' := fun _ _ ↦ by ext k <;> simp <;> ring }

@[simp]
lemma diagRotPhase_fst_coeff (N : ℕ) (s σ : ℝ) (m : LatticeIdx N → ℝ)
    (z : PhaseSpace N s σ) (k : LatticeIdx N) :
    (diagRotPhase N s σ m z).1.coeff k = -m k * z.2.coeff k := by
  simp [diagRotPhase]

@[simp]
lemma diagRotPhase_snd_coeff (N : ℕ) (s σ : ℝ) (m : LatticeIdx N → ℝ)
    (z : PhaseSpace N s σ) (k : LatticeIdx N) :
    (diagRotPhase N s σ m z).2.coeff k = m k * z.1.coeff k := by
  simp [diagRotPhase]

/-- Mixed-norm bound on `diagRotPhase` under multiplier bounds `|m k| ≤ C (μ [k])^{s₁}`. -/
theorem norm_phaseCast_diagRotPhase_le {N : ℕ} {s σ s₁ C : ℝ} (hC : 0 ≤ C)
    (m : LatticeIdx N → ℝ)
    (hm : ∀ k : LatticeIdx N, |m k| ≤ C * (latticeSpacing N * modeBracket k.1) ^ s₁)
    (z : PhaseSpace N s σ) :
    ‖phaseCast N s σ (s - s₁) σ (diagRotPhase N s σ m z)‖ ≤
      C * (latticeSpacing N) ^ s₁ * ‖z‖ := by
  let zSwap : PhaseSpace N s σ := ⟨z.2, z.1⟩
  have hzSwap : ‖zSwap‖ = ‖z‖ :=
    (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1
      (by simp only [PhaseSpace.norm_sq_eq, zSwap]; ring)
  have heq : phaseCast N s σ (s - s₁) σ (diagRotPhase N s σ m z) =
      phaseCast N s σ (s - s₁) σ (diagScalePhase N s σ (-m) m zSwap) := by
    ext k <;> simp [zSwap]
  rw [heq, ← hzSwap]
  refine norm_phaseCast_diagScalePhase_le hC (-m) m (fun k ↦ ?_) hm zSwap
  simpa [abs_neg] using hm k

end DiagonalMultipliers

/-! ### 3. Remarks 3.5–3.7 and Lemma 3.8 -/

section Section34Estimates

/-- **Remark 3.5 (`\label{spli.1}`, Fourier splitting)**: `H₀₀` and `H₀₁^{res} = H₀^{res} - H₀₀`
Poisson commute identically across `PhaseSpace N s σ`. -/
theorem poissonBracket_hamH00_hamH0Rescaled_sub {N : ℕ} {s σ a : ℝ} (ha : 0 ≤ a)
    (z : PhaseSpace N s σ) :
    (phaseSymplecticForm N s σ).poissonBracket hamH00
      (fun w ↦ hamH0Rescaled N s σ a ha w - hamH00 w) z = 0 := by
  have hX : (phaseSymplecticForm N s σ).hamiltonianVectorField
      (fun w ↦ hamH0Rescaled N s σ a ha w - hamH00 w) z =
      (phaseSymplecticForm N s σ).hamiltonianVectorField (hamH0Rescaled N s σ a ha) z -
        (phaseSymplecticForm N s σ).hamiltonianVectorField hamH00 z := by
    have hsub := (phaseSymplecticForm N s σ).hamiltonianVectorField_const_mul_add_const_mul
      ((contDiff_hamH0Rescaled N s σ a ha).differentiable (by simp) z)
      (contDiff_hamH00.differentiable (by simp) z) 1 (-1)
    rw [one_smul, neg_one_smul, ← sub_eq_add_neg] at hsub
    have hfn : (fun w ↦ (1 : ℝ) * hamH0Rescaled N s σ a ha w + (-1 : ℝ) * hamH00 w) =
        fun w ↦ hamH0Rescaled N s σ a ha w - hamH00 w := by
      ext w; ring
    rw [hfn] at hsub
    exact hsub
  rw [(phaseSymplecticForm N s σ).poissonBracket_def, hX, hamiltonianVectorField_hamH00,
    hamiltonianVectorField_hamH0Rescaled, phaseSymplecticForm_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  simp only [PhaseSpace.sub_fst, PhaseSpace.sub_snd, WeightedSeq.sub_coeff, WeightedSeq.neg_coeff]
  ring

/-- **Remark 3.5 (`\label{spli.1}`, site splitting)**: `{H₀₀, H₀₁}(p, q) = -a ⟨p, Δ₁ q⟩`. -/
theorem poissonBracket_hamH00_hamH01 {N : ℕ} {s σ : ℝ} (a : ℝ) (z : PhaseSpace N s σ) :
    (phaseSymplecticForm N s σ).poissonBracket hamH00 (hamH01 a) z =
      -a * ∑ j : LatticeIdx N, toSiteSeq z.1 j * discreteLaplacian N (toSiteSeq z.2) j := by
  rw [(phaseSymplecticForm N s σ).poissonBracket_def, hamiltonianVectorField_hamH00,
    hamiltonianVectorField_hamH01, phaseSymplecticForm_eq_sum_site]
  simp only [toSiteSeq_zero, toSiteSeq_ofSiteSeq, mul_zero, sub_zero, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- **Remark 3.5 (`\label{spli.1}`, non-commutation)**: when `1 ≤ N` and `a ≠ 0`, `{H₀₀, H₀₁}` is
not identically zero on `PhaseSpace N s σ`. -/
theorem exists_poissonBracket_hamH00_hamH01_ne_zero {N : ℕ} (hN : 1 ≤ N) {s σ a : ℝ}
    (ha : a ≠ 0) :
    ∃ z : PhaseSpace N s σ,
      (phaseSymplecticForm N s σ).poissonBracket hamH00 (hamH01 a) z ≠ 0 := by
  let j₀ : LatticeIdx N := ⟨0, by omega⟩
  let e₀ : LatticeIdx N → ℝ := fun j ↦ if j = j₀ then 1 else 0
  let z : PhaseSpace N s σ := ⟨ofSiteSeq N s σ e₀, ofSiteSeq N s σ e₀⟩
  refine ⟨z, ?_⟩
  rw [poissonBracket_hamH00_hamH01]
  have hsum : (∑ j : LatticeIdx N, toSiteSeq z.1 j * discreteLaplacian N (toSiteSeq z.2) j) =
      2 := by
    simp only [z, toSiteSeq_ofSiteSeq, discreteLaplacian_def, e₀]
    rw [Finset.sum_eq_single j₀]
    · simp only [↓reduceIte, one_mul]
      have hsr : shiftRightIdx N j₀ ≠ j₀ := by
        intro h
        have hv := congrArg LatticeIdx.val h
        have h0 : (shiftRightIdx N j₀).val = 1 := by
          simp only [j₀, shiftRightIdx_val]; split_ifs <;> omega
        rw [h0] at hv; simp only [j₀] at hv; norm_num at hv
      have hsl : shiftLeftIdx N j₀ ≠ j₀ := by
        intro h
        have hv := congrArg LatticeIdx.val h
        have h0 : (shiftLeftIdx N j₀).val = -1 := by
          simp only [j₀, shiftLeftIdx_val]; split_ifs <;> omega
        rw [h0] at hv; simp only [j₀] at hv; norm_num at hv
      simp [hsr, hsl]
    · intro j _ hj; simp [hj]
    · intro h; exact absurd (Finset.mem_univ j₀) h
  rw [hsum]
  exact mul_ne_zero (neg_ne_zero.mpr ha) two_ne_zero

/-- Discrete Laplacian linear operator `Δ₁ : ℓ²_{s,σ} →L[ℝ] ℓ²_{s,σ}` on weighted Fourier
sequences. -/
noncomputable def discreteLaplacianSeq (N : ℕ) (s σ : ℝ) :
    WeightedSeq N s σ →L[ℝ] WeightedSeq N s σ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun q ↦ ofSiteSeq N s σ (discreteLaplacian N (toSiteSeq q))
      map_add' := fun p q ↦ by
        ext k
        simp only [ofSiteSeq_coeff, WeightedSeq.add_coeff, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [discreteLaplacian_def, toSiteSeq_add]; ring
      map_smul' := fun c q ↦ by
        ext k
        simp only [ofSiteSeq_coeff, WeightedSeq.smul_coeff, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [discreteLaplacian_def, toSiteSeq_smul]; ring }

@[simp]
lemma toSiteSeq_discreteLaplacianSeq (N : ℕ) (s σ : ℝ) (q : WeightedSeq N s σ)
    (j : LatticeIdx N) :
    toSiteSeq (discreteLaplacianSeq N s σ q) j = discreteLaplacian N (toSiteSeq q) j :=
  toSiteSeq_ofSiteSeq N s σ _ j

@[simp]
lemma discreteLaplacianSeq_coeff (N : ℕ) (s σ : ℝ) (q : WeightedSeq N s σ) (k : LatticeIdx N) :
    (discreteLaplacianSeq N s σ q).coeff k =
      4 * Real.sin ((k.1 : ℝ) * Real.pi / (2 * (N : ℝ) + 2)) ^ 2 * q.coeff k := by
  let qhat : WeightedSeq N s σ :=
    ⟨fun m ↦ 4 * Real.sin ((m.1 : ℝ) * Real.pi / (2 * (N : ℝ) + 2)) ^ 2 * q.coeff m⟩
  have hdl : discreteLaplacian N (toSiteSeq q) = toSiteSeq qhat := by
    ext j; rw [discreteLaplacian_toSiteSeq, toSiteSeq_def]
  change (ofSiteSeq N s σ (discreteLaplacian N (toSiteSeq q))).coeff k = qhat.coeff k
  rw [hdl, ofSiteSeq_toSiteSeq]

/-- **Remark 3.6 (`\label{C.r.1a}`)**: `ℓ²` symmetry of `discreteLaplacianSeq`. -/
theorem sum_discreteLaplacianSeq_symm (N : ℕ) (s σ : ℝ) (p q : WeightedSeq N s σ) :
    ∑ j : LatticeIdx N, toSiteSeq p j * toSiteSeq (discreteLaplacianSeq N s σ q) j =
      ∑ j : LatticeIdx N, toSiteSeq (discreteLaplacianSeq N s σ p) j * toSiteSeq q j := by
  simp only [toSiteSeq_discreteLaplacianSeq]
  exact sum_mul_discreteLaplacian_eq N (toSiteSeq p) (toSiteSeq q)

/-- **Remark 3.7 (`\label{C.r.1}`, operator bound)**:
`‖Δ₁ q‖_{s - s₁, σ} ≤ 4 μ^{s₁} ‖q‖_{s, σ}` for all `s, σ : ℝ` and `0 ≤ s₁ ≤ 2`. -/
theorem norm_cast_discreteLaplacianSeq_le (N : ℕ) {s σ s₁ : ℝ} (hs0 : 0 ≤ s₁) (hs2 : s₁ ≤ 2)
    (q : WeightedSeq N s σ) :
    ‖weightedCast N s σ (s - s₁) σ (discreteLaplacianSeq N s σ q)‖ ≤
      4 * (latticeSpacing N) ^ s₁ * ‖q‖ := by
  let z : PhaseSpace N s σ := ⟨q, 0⟩
  let m : LatticeIdx N → ℝ := fun k ↦
    4 * Real.sin ((k.1 : ℝ) * Real.pi / (2 * (N : ℝ) + 2)) ^ 2
  have hcast : phaseCast N s σ (s - s₁) σ (diagScalePhase N s σ m m z) =
      ⟨weightedCast N s σ (s - s₁) σ (discreteLaplacianSeq N s σ q), 0⟩ := by
    ext k <;> simp [z, m]
  have hnorm : ‖weightedCast N s σ (s - s₁) σ (discreteLaplacianSeq N s σ q)‖ =
      ‖phaseCast N s σ (s - s₁) σ (diagScalePhase N s σ m m z)‖ := by
    rw [hcast]
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1
      (by rw [PhaseSpace.norm_sq_eq, norm_zero]; ring)
  have hznorm : ‖z‖ = ‖q‖ :=
    (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1
      (by rw [PhaseSpace.norm_sq_eq, norm_zero]; ring)
  rw [hnorm, ← hznorm]
  refine norm_phaseCast_diagScalePhase_le (by norm_num) m m ?_ ?_ z <;> intro k <;>
    rw [abs_of_nonneg (by positivity)] <;> exact four_sin_sq_le_rpow N hs0 hs2 k.1

/-- **Remark 3.7 (`\label{C.r.1}`, `X_{H₀₁}` estimate)**:
`‖X_{H₀₁}(z)‖_{s - s₁, σ} ≤ 4 |a| μ^{s₁} ‖z‖_{s, σ}` for all `s, σ, a : ℝ` and `0 ≤ s₁ ≤ 2`. -/
theorem norm_cast_hamiltonianVectorField_hamH01_le (N : ℕ) {s σ s₁ : ℝ} (hs0 : 0 ≤ s₁)
    (hs2 : s₁ ≤ 2) (a : ℝ) (z : PhaseSpace N s σ) :
    ‖phaseCast N s σ (s - s₁) σ
        ((phaseSymplecticForm N s σ).hamiltonianVectorField (hamH01 a) z)‖ ≤
      4 * |a| * (latticeSpacing N) ^ s₁ * ‖z‖ := by
  rw [hamiltonianVectorField_hamH01]
  have heq : ofSiteSeq N s σ (fun j ↦ -a * discreteLaplacian N (toSiteSeq z.2) j) =
      (-a) • discreteLaplacianSeq N s σ z.2 := by
    rw [← ofSiteSeq_toSiteSeq ((-a) • discreteLaplacianSeq N s σ z.2)]
    congr 1; ext j; simp
  have hcast : phaseCast N s σ (s - s₁) σ
      (⟨(-a) • discreteLaplacianSeq N s σ z.2, 0⟩ : PhaseSpace N s σ) =
      (-a) • ⟨weightedCast N s σ (s - s₁) σ (discreteLaplacianSeq N s σ z.2), 0⟩ := by
    ext k <;> simp
  rw [heq, hcast, norm_smul, Real.norm_eq_abs, abs_neg]
  have h0 : ‖(⟨weightedCast N s σ (s - s₁) σ (discreteLaplacianSeq N s σ z.2), 0⟩ :
      PhaseSpace N (s - s₁) σ)‖ =
      ‖weightedCast N s σ (s - s₁) σ (discreteLaplacianSeq N s σ z.2)‖ :=
    (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1
      (by rw [PhaseSpace.norm_sq_eq, norm_zero]; ring)
  have hz2 : ‖z.2‖ ≤ ‖z‖ := by
    nlinarith [PhaseSpace.norm_sq_eq z, norm_nonneg z.2, norm_nonneg z, sq_nonneg ‖z.1‖]
  have hpow_nn : 0 ≤ 4 * (latticeSpacing N) ^ s₁ :=
    mul_nonneg (by norm_num) (Real.rpow_nonneg (latticeSpacing_pos N).le _)
  rw [h0]
  calc |a| * ‖weightedCast N s σ (s - s₁) σ (discreteLaplacianSeq N s σ z.2)‖
      ≤ |a| * (4 * (latticeSpacing N) ^ s₁ * ‖z.2‖) :=
        mul_le_mul_of_nonneg_left (norm_cast_discreteLaplacianSeq_le N hs0 hs2 z.2) (abs_nonneg _)
    _ ≤ |a| * (4 * (latticeSpacing N) ^ s₁ * ‖z‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hz2 hpow_nn) (abs_nonneg _)
    _ = 4 * |a| * (latticeSpacing N) ^ s₁ * ‖z‖ := by ring

/-- **Lemma 3.8 (`\label{3.l.1}`, rescaling difference)**:
`‖fromRescaledFourier z - z‖_{s, σ} ≤ a μ^{s₁} ‖z‖_{s + s₁, σ}` for `0 ≤ a` and `0 ≤ s₁ ≤ 2`. -/
theorem norm_cast_fromRescaledFourier_sub_le (N : ℕ) {s σ a s₁ : ℝ} (ha : 0 ≤ a)
    (hs0 : 0 ≤ s₁) (hs2 : s₁ ≤ 2) (z : PhaseSpace N (s + s₁) σ) :
    ‖phaseCast N (s + s₁) σ s σ (fromRescaledFourier N (s + s₁) σ a ha z - z)‖ ≤
      a * (latticeSpacing N) ^ s₁ * ‖z‖ := by
  let m₁ : LatticeIdx N → ℝ := fun k ↦ Real.sqrt (modeFreq N a k.1) - 1
  let m₂ : LatticeIdx N → ℝ := fun k ↦ (Real.sqrt (modeFreq N a k.1))⁻¹ - 1
  have hsub : fromRescaledFourier N (s + s₁) σ a ha z - z =
      diagScalePhase N (s + s₁) σ m₁ m₂ z := by
    ext k <;> [simp [m₁]; simp [m₂, div_eq_mul_inv]] <;> ring
  have hnorm_cast : ∀ {r₁ r₂ : ℝ} (hr : r₁ = r₂) (w : PhaseSpace N (s + s₁) σ),
      ‖phaseCast N (s + s₁) σ r₁ σ w‖ = ‖phaseCast N (s + s₁) σ r₂ σ w‖ := by
    rintro r₁ _ rfl _; rfl
  rw [hsub, hnorm_cast (by ring : s = (s + s₁) - s₁)]
  refine norm_phaseCast_diagScalePhase_le ha m₁ m₂ (fun k ↦ ?_) (fun k ↦ ?_) z
  · have ⟨h0, hle⟩ := sqrt_modeFreq_sub_one_le_rpow N ha hs0 hs2 k.1
    rw [show |m₁ k| = Real.sqrt (modeFreq N a k.1) - 1 from abs_of_nonneg h0]
    exact hle
  · have ⟨h0, hle⟩ := one_sub_inv_sqrt_modeFreq_le_rpow N ha hs0 hs2 k.1
    rw [show m₂ k = -(1 - (Real.sqrt (modeFreq N a k.1))⁻¹) by dsimp [m₂]; ring, abs_neg,
      abs_of_nonneg h0]
    exact hle

/-- Inverse rescaling difference bound:
`‖toRescaledFourier z - z‖_{s, σ} ≤ a μ^{s₁} ‖z‖_{s + s₁, σ}` for `0 ≤ a` and `0 ≤ s₁ ≤ 2`. -/
theorem norm_cast_toRescaledFourier_sub_le (N : ℕ) {s σ a s₁ : ℝ} (ha : 0 ≤ a)
    (hs0 : 0 ≤ s₁) (hs2 : s₁ ≤ 2) (z : PhaseSpace N (s + s₁) σ) :
    ‖phaseCast N (s + s₁) σ s σ (toRescaledFourier N (s + s₁) σ a ha z - z)‖ ≤
      a * (latticeSpacing N) ^ s₁ * ‖z‖ := by
  let m₁ : LatticeIdx N → ℝ := fun k ↦ (Real.sqrt (modeFreq N a k.1))⁻¹ - 1
  let m₂ : LatticeIdx N → ℝ := fun k ↦ Real.sqrt (modeFreq N a k.1) - 1
  have hsub : toRescaledFourier N (s + s₁) σ a ha z - z =
      diagScalePhase N (s + s₁) σ m₁ m₂ z := by
    ext k <;> [simp [m₁, div_eq_mul_inv]; simp [m₂]] <;> ring
  have hnorm_cast : ∀ {r₁ r₂ : ℝ} (hr : r₁ = r₂) (w : PhaseSpace N (s + s₁) σ),
      ‖phaseCast N (s + s₁) σ r₁ σ w‖ = ‖phaseCast N (s + s₁) σ r₂ σ w‖ := by
    rintro r₁ _ rfl _; rfl
  rw [hsub, hnorm_cast (by ring : s = (s + s₁) - s₁)]
  refine norm_phaseCast_diagScalePhase_le ha m₁ m₂ (fun k ↦ ?_) (fun k ↦ ?_) z
  · have ⟨h0, hle⟩ := one_sub_inv_sqrt_modeFreq_le_rpow N ha hs0 hs2 k.1
    rw [show m₁ k = -(1 - (Real.sqrt (modeFreq N a k.1))⁻¹) by dsimp [m₁]; ring, abs_neg,
      abs_of_nonneg h0]
    exact hle
  · have ⟨h0, hle⟩ := sqrt_modeFreq_sub_one_le_rpow N ha hs0 hs2 k.1
    rw [show |m₂ k| = Real.sqrt (modeFreq N a k.1) - 1 from abs_of_nonneg h0]
    exact hle

/-- Complex coordinate discrepancy identities for **Lemma 3.8 (`\label{3.l.1}`)**:
`(ξ_j - ψ_j) = toXiSite (fromRescaledFourier z - z) j` and
`(i η_j - ψ̄_j) = star (toXiSite (fromRescaledFourier z - z) j)`. -/
theorem toXiSite_fromRescaledFourier_sub (N : ℕ) {s σ a : ℝ} (ha : 0 ≤ a)
    (z : PhaseSpace N s σ) (j : LatticeIdx N) :
    toXiSite (fromRescaledFourier N s σ a ha z) j - toPsiSite z j =
      toXiSite (fromRescaledFourier N s σ a ha z - z) j ∧
    Complex.I * toEtaSite (fromRescaledFourier N s σ a ha z) j - star (toPsiSite z j) =
      star (toXiSite (fromRescaledFourier N s σ a ha z - z) j) := by
  have hsub : ∀ u v : PhaseSpace N s σ, toXiSite (u - v) j = toXiSite u j - toXiSite v j := by
    intro u v
    have h := toXiSite_add u (-v) j
    have hneg : toXiSite (-v) j = -toXiSite v j := by
      simpa using toXiSite_smul (-1 : ℝ) v j
    rw [sub_eq_add_neg, h, hneg, sub_eq_add_neg]
  have h1 : toXiSite (fromRescaledFourier N s σ a ha z) j - toPsiSite z j =
      toXiSite (fromRescaledFourier N s σ a ha z - z) j := by
    rw [toPsiSite_eq_toXiSite, ← hsub]
  refine ⟨h1, ?_⟩
  rw [toEtaSite_eq_neg_I_mul_star_toXiSite, ← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg,
    one_mul]
  simp only [starRingEnd_apply, ← star_sub, h1]

end Section34Estimates

end Papers.arxiv_0802_2211
