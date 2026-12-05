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

public import Papers.arxiv_0802_2211.LieSeries

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Abstract Birkhoff Normal Form Theorem (`0 ≤ a < 1 / 3`, Theorem 3.2)

This module formalizes Theorem 3.1/3.2 (`\label{abnf}`) from Section 3.2 of Bambusi, Carati, and
Penati (`arXiv:0802.2211v1`) across the full range `0 ≤ a < 1 / 3`, under standard Lean axioms:

1. **Two-step Lie transform (`birkhoffTransform`, `birkhoffTransformInv`)**:
   Constructed from the degree-`3` and degree-`4` homological generators `χ₁ = birkhoffGen1` and
   `χ₂ = birkhoffGen2` on an `N, s, σ`-independent ball `Metric.ball 0 (birkhoffRadius a M₁ M₂)`.
2. **Normal-form conjugacy and bounds (`birkhoff_normal_form`, `birkhoff_remainder_bound`)**:
   Proving `(H₀ + H₁ + H₂) ∘ 𝒯 = H₀ + Z + R` with `IsInNormalForm Z` (`IsHomogHamClass N s σ 2 Z`),
   exact inverse/symplecticity identities, and `N, s, σ`-independent vector-field, shift, and
   first-order approximation bounds.
3. **Time-reversal symmetry (`birkhoff_reflectPhase`)**:
   `reflectPhase`-equivariance of `𝒯`, `𝒯⁻¹` and invariance of `χ₁`, `Z`, `χ₂`, `R` whenever
   `H₁` and `H₂` are `reflectPhase`-invariant.

## Main declarations

* `Papers.«arxiv-0802.2211».birkhoffRadius`, `birkhoffNormalForm`, `birkhoffGen1`, `birkhoffGen2`,
  `birkhoffTransform`, `birkhoffTransformInv`, `birkhoffRemainder`: Theorem 3.2 objects and radii.
* `Papers.«arxiv-0802.2211».birkhoff_normal_form`, `birkhoff_remainder_bound`,
  `birkhoff_reflectPhase`: Theorem 3.2 (`\label{abnf}`) main theorem and parity preservation.

## Source correspondence

* Theorem 3.1/3.2 (`\label{abnf}`) and estimates `(3.41)`–`(3.43)` in Section 3.2.
-/

public section

namespace Papers.arxiv_0802_2211

open Set Filter Topology
open scoped ContDiff

section AbstractBirkhoffNormalForm

/-- `N, s, σ`-independent ball radius `R_*` on which the two-step Lie transform `𝒯 = 𝒯₁ ∘ 𝒯₂`
and its inverse `𝒯⁻¹ = 𝒯₂⁻¹ ∘ 𝒯₁⁻¹` are analytic symplectomorphisms satisfying Theorem 3.2. -/
noncomputable def birkhoffRadius (a M₁ M₂ : ℝ) : ℝ :=
  min (lieFlowRadius 1 (homologicalConst a * M₁) / 2)
    (lieFlowRadius 2 (homologicalConst a * (2 * M₁ * (homologicalConst a * M₁) + M₂)) / 2)

lemma birkhoffRadius_def (a M₁ M₂ : ℝ) :
    birkhoffRadius a M₁ M₂ =
      min (lieFlowRadius 1 (homologicalConst a * M₁) / 2)
        (lieFlowRadius 2 (homologicalConst a * (2 * M₁ * (homologicalConst a * M₁) + M₂)) / 2) := by
  rfl

theorem birkhoffRadius_pos (a M₁ M₂ : ℝ) : 0 < birkhoffRadius a M₁ M₂ := by
  rw [birkhoffRadius_def]
  exact lt_min (half_pos (lieFlowRadius_pos 1 _)) (half_pos (lieFlowRadius_pos 2 _))

/-- Normal-form quartic term `Z = Q₂( (1/2) {H₁, χ₁} + H₂ )` in Theorem 3.2. -/
noncomputable def birkhoffNormalForm {N : ℕ} {s σ a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1 / 3)
    {H₁ : PhaseSpace N s σ → ℝ} (H₂ : PhaseSpace N s σ → ℝ)
    (hH1 : IsHomogHamClass N s σ 1 H₁) : PhaseSpace N s σ → ℝ :=
  let χ₁ := homologSol1 ha0 ha1 hH1.neg
  normalFormProj2 ((1 / 2 : ℝ) • (phaseSymplecticForm N s σ).poissonBracket H₁ χ₁ + H₂)

lemma birkhoffNormalForm_def {N : ℕ} {s σ a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1 / 3)
    {H₁ : PhaseSpace N s σ → ℝ} (H₂ : PhaseSpace N s σ → ℝ)
    (hH1 : IsHomogHamClass N s σ 1 H₁) :
    birkhoffNormalForm ha0 ha1 H₂ hH1 =
      normalFormProj2
        ((1 / 2 : ℝ) • (phaseSymplecticForm N s σ).poissonBracket H₁ (homologSol1 ha0 ha1 hH1.neg) +
          H₂) := by
  rfl

/-- First-step generating Hamiltonian `χ₁ = (L₀ + L₁)⁻¹ (-H₁)`. -/
noncomputable def birkhoffGen1 {N : ℕ} {s σ a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1 / 3)
    {H₁ : PhaseSpace N s σ → ℝ} (hH1 : IsHomogHamClass N s σ 1 H₁) :
    PhaseSpace N s σ → ℝ :=
  homologSol1 ha0 ha1 hH1.neg

lemma birkhoffGen1_def {N : ℕ} {s σ a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1 / 3)
    {H₁ : PhaseSpace N s σ → ℝ} (hH1 : IsHomogHamClass N s σ 1 H₁) :
    birkhoffGen1 ha0 ha1 hH1 = homologSol1 ha0 ha1 hH1.neg := by rfl

/-- Second-step generating Hamiltonian `χ₂ = (L₀ + L₁)⁻¹ (-((1/2){H₁, χ₁} + H₂))`. -/
noncomputable def birkhoffGen2 {N : ℕ} {s σ a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1 / 3)
    {H₁ H₂ : PhaseSpace N s σ → ℝ} (hH1 : IsHomogHamClass N s σ 1 H₁)
    (hH2 : IsHomogHamClass N s σ 2 H₂) : PhaseSpace N s σ → ℝ :=
  let f2 :=
    (1 / 2 : ℝ) • (phaseSymplecticForm N s σ).poissonBracket H₁ (birkhoffGen1 ha0 ha1 hH1) + H₂
  have hf2 : IsHomogHamClass N s σ 2 f2 :=
    ((hH1.poissonBracket (isHomogHamClass_homologSol1 ha0 ha1 hH1.neg)).smul (1 / 2 : ℝ)).add hH2
  homologSol2 ha0 ha1 hf2.neg

lemma birkhoffGen2_def {N : ℕ} {s σ a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1 / 3)
    {H₁ H₂ : PhaseSpace N s σ → ℝ} (hH1 : IsHomogHamClass N s σ 1 H₁)
    (hH2 : IsHomogHamClass N s σ 2 H₂) :
    birkhoffGen2 ha0 ha1 hH1 hH2 =
      homologSol2 ha0 ha1
        ((((hH1.poissonBracket (isHomogHamClass_homologSol1 ha0 ha1 hH1.neg)).smul
          (1 / 2 : ℝ)).add hH2).neg) := by
  rfl

lemma birkhoffGen1_isHomog {N : ℕ} {s σ a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1 / 3)
    {H₁ : PhaseSpace N s σ → ℝ} (hH1 : IsHomogHamClass N s σ 1 H₁) :
    IsHomogHamClass N s σ 1 (birkhoffGen1 ha0 ha1 hH1) :=
  isHomogHamClass_homologSol1 ha0 ha1 hH1.neg

lemma birkhoffGen2_isHomog {N : ℕ} {s σ a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1 / 3)
    {H₁ H₂ : PhaseSpace N s σ → ℝ} (hH1 : IsHomogHamClass N s σ 1 H₁)
    (hH2 : IsHomogHamClass N s σ 2 H₂) :
    IsHomogHamClass N s σ 2 (birkhoffGen2 ha0 ha1 hH1 hH2) :=
  isHomogHamClass_homologSol2 ha0 ha1 _

/-- Two-step canonical normal-form transformation `𝒯 = 𝒯₁ ∘ 𝒯₂`. -/
noncomputable def birkhoffTransform {N : ℕ} {s σ a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1 / 3)
    {H₁ H₂ : PhaseSpace N s σ → ℝ} (hH1 : IsHomogHamClass N s σ 1 H₁)
    (hH2 : IsHomogHamClass N s σ 2 H₂) (z : PhaseSpace N s σ) : PhaseSpace N s σ :=
  lieTransform (birkhoffGen1_isHomog ha0 ha1 hH1)
    (lieTransform (birkhoffGen2_isHomog ha0 ha1 hH1 hH2) z)

lemma birkhoffTransform_def {N : ℕ} {s σ a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1 / 3)
    {H₁ H₂ : PhaseSpace N s σ → ℝ} (hH1 : IsHomogHamClass N s σ 1 H₁)
    (hH2 : IsHomogHamClass N s σ 2 H₂) (z : PhaseSpace N s σ) :
    birkhoffTransform ha0 ha1 hH1 hH2 z =
      lieTransform (birkhoffGen1_isHomog ha0 ha1 hH1)
        (lieTransform (birkhoffGen2_isHomog ha0 ha1 hH1 hH2) z) := by
  rfl

/-- Inverse canonical normal-form transformation `𝒯⁻¹ = 𝒯₂⁻¹ ∘ 𝒯₁⁻¹`. -/
noncomputable def birkhoffTransformInv {N : ℕ} {s σ a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1 / 3)
    {H₁ H₂ : PhaseSpace N s σ → ℝ} (hH1 : IsHomogHamClass N s σ 1 H₁)
    (hH2 : IsHomogHamClass N s σ 2 H₂) (z : PhaseSpace N s σ) : PhaseSpace N s σ :=
  lieTransformInv (birkhoffGen2_isHomog ha0 ha1 hH1 hH2)
    (lieTransformInv (birkhoffGen1_isHomog ha0 ha1 hH1) z)

lemma birkhoffTransformInv_def {N : ℕ} {s σ a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1 / 3)
    {H₁ H₂ : PhaseSpace N s σ → ℝ} (hH1 : IsHomogHamClass N s σ 1 H₁)
    (hH2 : IsHomogHamClass N s σ 2 H₂) (z : PhaseSpace N s σ) :
    birkhoffTransformInv ha0 ha1 hH1 hH2 z =
      lieTransformInv (birkhoffGen2_isHomog ha0 ha1 hH1 hH2)
        (lieTransformInv (birkhoffGen1_isHomog ha0 ha1 hH1) z) := by
  rfl

/-- Normal-form remainder `R(z) = (H₀ + H₁ + H₂)(𝒯(z)) - H₀(z) - Z(z)`. -/
noncomputable def birkhoffRemainder {N : ℕ} {s σ a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1 / 3)
    {H₁ H₂ : PhaseSpace N s σ → ℝ} (hH1 : IsHomogHamClass N s σ 1 H₁)
    (hH2 : IsHomogHamClass N s σ 2 H₂) (z : PhaseSpace N s σ) : ℝ :=
  (hamH0Rescaled N s σ a ha0 (birkhoffTransform ha0 ha1 hH1 hH2 z) +
      H₁ (birkhoffTransform ha0 ha1 hH1 hH2 z) +
      H₂ (birkhoffTransform ha0 ha1 hH1 hH2 z)) -
    hamH0Rescaled N s σ a ha0 z - birkhoffNormalForm ha0 ha1 H₂ hH1 z

lemma birkhoffRemainder_def {N : ℕ} {s σ a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1 / 3)
    {H₁ H₂ : PhaseSpace N s σ → ℝ} (hH1 : IsHomogHamClass N s σ 1 H₁)
    (hH2 : IsHomogHamClass N s σ 2 H₂) (z : PhaseSpace N s σ) :
    birkhoffRemainder ha0 ha1 hH1 hH2 z =
      (hamH0Rescaled N s σ a ha0 (birkhoffTransform ha0 ha1 hH1 hH2 z) +
          H₁ (birkhoffTransform ha0 ha1 hH1 hH2 z) +
          H₂ (birkhoffTransform ha0 ha1 hH1 hH2 z)) -
        hamH0Rescaled N s σ a ha0 z - birkhoffNormalForm ha0 ha1 H₂ hH1 z := by
  rfl

/-- Explicit `N, s, σ`-independent bound constant for
`‖X_Z(z)‖ ≤ birkhoffNormalFormConst * ‖z‖³`. -/
noncomputable def birkhoffNormalFormConst (a M₁ M₂ : ℝ) : ℝ :=
  2 * M₁ * (homologicalConst a * M₁) + M₂

lemma birkhoffNormalFormConst_def (a M₁ M₂ : ℝ) :
    birkhoffNormalFormConst a M₁ M₂ = 2 * M₁ * (homologicalConst a * M₁) + M₂ := by rfl

/-- Explicit `N, s, σ`-independent bound constant for `‖z - 𝒯(z)‖ ≤ birkhoffShiftConst * ‖z‖²`. -/
noncomputable def birkhoffShiftConst (a M₁ M₂ : ℝ) : ℝ :=
  let C₁ := homologicalConst a * M₁
  let F₂ := 2 * M₁ * C₁ + M₂
  let C₂ := homologicalConst a * F₂
  16 * C₁ + 8 * C₂ * birkhoffRadius a M₁ M₂

lemma birkhoffShiftConst_def (a M₁ M₂ : ℝ) :
    birkhoffShiftConst a M₁ M₂ =
      16 * (homologicalConst a * M₁) +
        8 * (homologicalConst a * (2 * M₁ * (homologicalConst a * M₁) + M₂)) *
          birkhoffRadius a M₁ M₂ := by
  rfl

/-- Explicit `N, s, σ`-independent bound constant for
`‖𝒯(z) - (z + X_{χ₁}(z))‖ ≤ birkhoffApproxConst * ‖z‖³`. -/
noncomputable def birkhoffApproxConst (a M₁ M₂ : ℝ) : ℝ :=
  let C₁ := homologicalConst a * M₁
  let F₂ := 2 * M₁ * C₁ + M₂
  let C₂ := homologicalConst a * F₂
  8 * C₂ + 128 * C₁ ^ 2 + 128 * C₁ * C₂ * (1 + C₂ * birkhoffRadius a M₁ M₂)

lemma birkhoffApproxConst_def (a M₁ M₂ : ℝ) :
    birkhoffApproxConst a M₁ M₂ =
      let C₁ := homologicalConst a * M₁
      let C₂ := homologicalConst a * (2 * M₁ * C₁ + M₂)
      8 * C₂ + 128 * C₁ ^ 2 + 128 * C₁ * C₂ * (1 + C₂ * birkhoffRadius a M₁ M₂) := by
  rfl

/-- Explicit `N, s, σ`-independent bound constant for `‖X_R(z)‖ ≤ birkhoffRemainderConst * ‖z‖⁴`. -/
noncomputable def birkhoffRemainderConst (a M₁ M₂ : ℝ) : ℝ :=
  let C₁ := homologicalConst a * M₁
  let F₂ := 2 * M₁ * C₁ + M₂
  let C₂ := homologicalConst a * F₂
  let K₃ := 10 * M₁ * C₁ ^ 2 + 20 * M₁ * C₁ ^ 2 + 5 * M₂ * C₁
  let L₂ := 18 * F₂ * C₂
  2 ^ 10 * K₃ + 2 ^ 7 * L₂ * birkhoffRadius a M₁ M₂

lemma birkhoffRemainderConst_def (a M₁ M₂ : ℝ) :
    birkhoffRemainderConst a M₁ M₂ =
      let C₁ := homologicalConst a * M₁
      let F₂ := 2 * M₁ * C₁ + M₂
      let C₂ := homologicalConst a * F₂
      let K₃ := 10 * M₁ * C₁ ^ 2 + 20 * M₁ * C₁ ^ 2 + 5 * M₂ * C₁
      let L₂ := 18 * F₂ * C₂
      2 ^ 10 * K₃ + 2 ^ 7 * L₂ * birkhoffRadius a M₁ M₂ := by
  rfl

theorem hamVecNorm_neg_eq {N : ℕ} {s σ : ℝ} (f : PhaseSpace N s σ → ℝ) :
    hamVecNorm N s σ (-f) = hamVecNorm N s σ f := by
  rw [hamVecNorm_def, hamVecNorm_def, homogPolyNorm_def, homogPolyNorm_def]
  have hfn : (fun z ↦ ‖(phaseSymplecticForm N s σ).hamiltonianVectorField (-f) z‖) =
      fun z ↦ ‖(phaseSymplecticForm N s σ).hamiltonianVectorField f z‖ :=
    funext fun y ↦ by
      have h := (phaseSymplecticForm N s σ).hamiltonianVectorField_neg f y
      exact (congrArg norm h).trans (norm_neg _)
  rw [hfn]

theorem hamVecNorm_smul_add_le {N : ℕ} {s σ : ℝ} {r : ℕ} {f g : PhaseSpace N s σ → ℝ}
    (hf : IsHomogHamClass N s σ r f) (hg : IsHomogHamClass N s σ r g) (c : ℝ) :
    hamVecNorm N s σ (c • f + g) ≤ |c| * hamVecNorm N s σ f + hamVecNorm N s σ g := by
  rw [((hf.smul c).add hg).hamVecNorm_le_iff]; intro y
  have hX : (phaseSymplecticForm N s σ).hamiltonianVectorField (c • f + g) y =
      c • (phaseSymplecticForm N s σ).hamiltonianVectorField f y +
      (phaseSymplecticForm N s σ).hamiltonianVectorField g y := by
    have h := (phaseSymplecticForm N s σ).hamiltonianVectorField_const_mul_add_const_mul
      (hf.differentiable y) (hg.differentiable y) c 1
    have hfun : (fun w ↦ c * f w + 1 * g w) = c • f + g := by ext w; simp [smul_eq_mul]
    rw [hfun] at h; simpa [one_smul] using h
  rw [hX]
  calc ‖c • (phaseSymplecticForm N s σ).hamiltonianVectorField f y +
          (phaseSymplecticForm N s σ).hamiltonianVectorField g y‖
      ≤ ‖c • (phaseSymplecticForm N s σ).hamiltonianVectorField f y‖ +
          ‖(phaseSymplecticForm N s σ).hamiltonianVectorField g y‖ := norm_add_le _ _
    _ = |c| * ‖(phaseSymplecticForm N s σ).hamiltonianVectorField f y‖ +
          ‖(phaseSymplecticForm N s σ).hamiltonianVectorField g y‖ := by
        rw [norm_smul, Real.norm_eq_abs]
    _ ≤ |c| * (hamVecNorm N s σ f * ‖y‖ ^ (r + 1)) +
          hamVecNorm N s σ g * ‖y‖ ^ (r + 1) :=
        add_le_add (mul_le_mul_of_nonneg_left (hf.norm_hamiltonianVectorField_le y) (abs_nonneg c))
          (hg.norm_hamiltonianVectorField_le y)
    _ = (|c| * hamVecNorm N s σ f + hamVecNorm N s σ g) * ‖y‖ ^ (r + 1) := by ring

theorem hamVecNorm_add_le {N : ℕ} {s σ : ℝ} {r : ℕ} {f g : PhaseSpace N s σ → ℝ}
    (hf : IsHomogHamClass N s σ r f) (hg : IsHomogHamClass N s σ r g) :
    hamVecNorm N s σ (f + g) ≤ hamVecNorm N s σ f + hamVecNorm N s σ g := by
  simpa using hamVecNorm_smul_add_le hf hg 1

theorem hamVecNorm_sub_le {N : ℕ} {s σ : ℝ} {r : ℕ} {f g : PhaseSpace N s σ → ℝ}
    (hf : IsHomogHamClass N s σ r f) (hg : IsHomogHamClass N s σ r g) :
    hamVecNorm N s σ (f - g) ≤ hamVecNorm N s σ f + hamVecNorm N s σ g := by
  rw [sub_eq_add_neg, ← hamVecNorm_neg_eq g]
  exact hamVecNorm_add_le hf hg.neg

private lemma lieFlowRadius_mono_right (r : ℕ) {M₁ M₂ : ℝ} (h : M₁ ≤ M₂) :
    lieFlowRadius r M₂ ≤ lieFlowRadius r M₁ := by
  rw [lieFlowRadius_def, lieFlowRadius_def, lieOuterRadius_def, lieOuterRadius_def]
  have hr : (0 : ℝ) < (r : ℝ) + 1 := by positivity
  have hm1 : (0 : ℝ) < max 1 M₁ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hm2 : (0 : ℝ) < max 1 M₂ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hmax : max 1 M₁ ≤ max 1 M₂ := max_le_max_left 1 h
  have hinv : (8 * ((r : ℝ) + 1) * max 1 M₂)⁻¹ ≤ (8 * ((r : ℝ) + 1) * max 1 M₁)⁻¹ := by
    rw [inv_le_inv₀ (by positivity) (by positivity)]
    nlinarith
  linarith

private lemma birkhoffGen_norms {N : ℕ} {s σ a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1 / 3)
    {H₁ H₂ : PhaseSpace N s σ → ℝ} (hH1 : IsHomogHamClass N s σ 1 H₁)
    (hH2 : IsHomogHamClass N s σ 2 H₂) :
    hamVecNorm N s σ (birkhoffGen1 ha0 ha1 hH1) ≤ homologicalConst a * hamVecNorm N s σ H₁ ∧
      hamVecNorm N s σ ((1 / 2 : ℝ) •
          (phaseSymplecticForm N s σ).poissonBracket H₁ (birkhoffGen1 ha0 ha1 hH1) + H₂) ≤
        birkhoffNormalFormConst a (hamVecNorm N s σ H₁) (hamVecNorm N s σ H₂) ∧
      hamVecNorm N s σ (birkhoffGen2 ha0 ha1 hH1 hH2) ≤ homologicalConst a *
        birkhoffNormalFormConst a (hamVecNorm N s σ H₁) (hamVecNorm N s σ H₂) := by
  let M₁ := hamVecNorm N s σ H₁
  let M₂ := hamVecNorm N s σ H₂
  have hc0 : 0 ≤ homologicalConst a := (homologicalConst_pos ha0 ha1).le
  have hM1 : 0 ≤ M₁ := hamVecNorm_nonneg N s σ H₁
  have h1 : hamVecNorm N s σ (birkhoffGen1 ha0 ha1 hH1) ≤ homologicalConst a * M₁ := by
    refine (hamVecNorm_homologSol1_le ha0 ha1 hH1.neg).trans_eq ?_
    rw [hamVecNorm_neg_eq]
  have h2 : hamVecNorm N s σ ((1 / 2 : ℝ) •
        (phaseSymplecticForm N s σ).poissonBracket H₁ (birkhoffGen1 ha0 ha1 hH1) + H₂) ≤
      birkhoffNormalFormConst a M₁ M₂ := by
    have hpb := hamVecNorm_poissonBracket_le hH1 (birkhoffGen1_isHomog ha0 ha1 hH1)
    push_cast at hpb
    have hle := hamVecNorm_smul_add_le (hH1.poissonBracket (birkhoffGen1_isHomog ha0 ha1 hH1))
      hH2 (1 / 2 : ℝ)
    rw [abs_of_pos (by norm_num)] at hle
    have hpb' : hamVecNorm N s σ ((phaseSymplecticForm N s σ).poissonBracket H₁
        (birkhoffGen1 ha0 ha1 hH1)) ≤ 4 * M₁ * (homologicalConst a * M₁) :=
      hpb.trans (by nlinarith)
    rw [birkhoffNormalFormConst]
    linarith
  have h3 : hamVecNorm N s σ (birkhoffGen2 ha0 ha1 hH1 hH2) ≤
      homologicalConst a * birkhoffNormalFormConst a M₁ M₂ := by
    refine (hamVecNorm_homologSol2_le ha0 ha1 _).trans ?_
    rw [hamVecNorm_neg_eq]
    exact mul_le_mul_of_nonneg_left h2 hc0
  exact ⟨h1, h2, h3⟩

private lemma birkhoff_step_radii {N : ℕ} {s σ a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1 / 3)
    {H₁ H₂ : PhaseSpace N s σ → ℝ} (hH1 : IsHomogHamClass N s σ 1 H₁)
    (hH2 : IsHomogHamClass N s σ 2 H₂) {z : PhaseSpace N s σ}
    (hz : z ∈ Metric.ball 0 (birkhoffRadius a (hamVecNorm N s σ H₁) (hamVecNorm N s σ H₂))) :
    z ∈ Metric.ball 0 (lieFlowRadius 2 (hamVecNorm N s σ (birkhoffGen2 ha0 ha1 hH1 hH2))) ∧
      lieTransform (birkhoffGen2_isHomog ha0 ha1 hH1 hH2) z ∈
        Metric.ball 0 (lieFlowRadius 1 (hamVecNorm N s σ (birkhoffGen1 ha0 ha1 hH1))) ∧
      z ∈ Metric.ball 0 (lieFlowRadius 1 (hamVecNorm N s σ (birkhoffGen1 ha0 ha1 hH1))) := by
  rw [mem_ball_zero_iff] at hz
  obtain ⟨hχ1_norm, _, hχ2_norm⟩ := birkhoffGen_norms ha0 ha1 hH1 hH2
  have hR1 : lieFlowRadius 1 (homologicalConst a * hamVecNorm N s σ H₁) ≤
      lieFlowRadius 1 (hamVecNorm N s σ (birkhoffGen1 ha0 ha1 hH1)) :=
    lieFlowRadius_mono_right 1 hχ1_norm
  have hR2 : lieFlowRadius 2
      (homologicalConst a * (2 * hamVecNorm N s σ H₁ * (homologicalConst a * hamVecNorm N s σ H₁) +
        hamVecNorm N s σ H₂)) ≤
      lieFlowRadius 2 (hamVecNorm N s σ (birkhoffGen2 ha0 ha1 hH1 hH2)) := by
    refine lieFlowRadius_mono_right 2 ?_
    simpa [birkhoffNormalFormConst] using hχ2_norm
  have hz_b1 : ‖z‖ < lieFlowRadius 1 (hamVecNorm N s σ (birkhoffGen1 ha0 ha1 hH1)) := by
    have hlt := hz.trans_le (min_le_left _ _)
    have hpos := lieFlowRadius_pos 1 (homologicalConst a * hamVecNorm N s σ H₁)
    linarith
  have hz_b2 : ‖z‖ < lieFlowRadius 2 (hamVecNorm N s σ (birkhoffGen2 ha0 ha1 hH1 hH2)) := by
    have hlt := hz.trans_le (min_le_right _ _)
    have hpos := lieFlowRadius_pos 2 (homologicalConst a *
      (2 * hamVecNorm N s σ H₁ * (homologicalConst a * hamVecNorm N s σ H₁) +
        hamVecNorm N s σ H₂))
    linarith
  have hT2z : ‖lieTransform (birkhoffGen2_isHomog ha0 ha1 hH1 hH2) z‖ <
      lieFlowRadius 1 (hamVecNorm N s σ (birkhoffGen1 ha0 ha1 hH1)) := by
    have hle := lieTransform_norm_le (by omega) (birkhoffGen2_isHomog ha0 ha1 hH1 hH2)
      (mem_ball_zero_iff.mpr hz_b2)
    have hlt := hz.trans_le (min_le_left _ _)
    linarith
  exact ⟨mem_ball_zero_iff.mpr hz_b2, mem_ball_zero_iff.mpr hT2z, mem_ball_zero_iff.mpr hz_b1⟩

theorem birkhoff_normal_form_isInNormalForm {N : ℕ} {s σ a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1 / 3)
    {H₁ H₂ : PhaseSpace N s σ → ℝ} (hH1 : IsHomogHamClass N s σ 1 H₁)
    (hH2 : IsHomogHamClass N s σ 2 H₂) :
    IsHomogHamClass N s σ 2 (birkhoffNormalForm ha0 ha1 H₂ hH1) ∧
      IsInNormalForm (birkhoffNormalForm ha0 ha1 H₂ hH1) ∧
      hamVecNorm N s σ (birkhoffNormalForm ha0 ha1 H₂ hH1) ≤
        birkhoffNormalFormConst a (hamVecNorm N s σ H₁) (hamVecNorm N s σ H₂) := by
  have hf2 : IsHomogHamClass N s σ 2 ((1 / 2 : ℝ) •
      (phaseSymplecticForm N s σ).poissonBracket H₁ (birkhoffGen1 ha0 ha1 hH1) + H₂) :=
    ((hH1.poissonBracket (birkhoffGen1_isHomog ha0 ha1 hH1)).smul (1 / 2 : ℝ)).add hH2
  obtain ⟨-, hf2_norm, -⟩ := birkhoffGen_norms ha0 ha1 hH1 hH2
  exact ⟨isHomogHamClass_normalFormProj2 hf2, isInNormalForm_normalFormProj2 hf2,
    (hamVecNorm_normalFormProj2_le hf2).trans hf2_norm⟩

theorem birkhoff_transform_identity {N : ℕ} {s σ a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1 / 3)
    {H₁ H₂ : PhaseSpace N s σ → ℝ} (hH1 : IsHomogHamClass N s σ 1 H₁)
    (hH2 : IsHomogHamClass N s σ 2 H₂) (z : PhaseSpace N s σ) :
    (hamH0Rescaled N s σ a ha0 (birkhoffTransform ha0 ha1 hH1 hH2 z) +
        H₁ (birkhoffTransform ha0 ha1 hH1 hH2 z) +
        H₂ (birkhoffTransform ha0 ha1 hH1 hH2 z)) =
      hamH0Rescaled N s σ a ha0 z + birkhoffNormalForm ha0 ha1 H₂ hH1 z +
        birkhoffRemainder ha0 ha1 hH1 hH2 z := by
  rw [birkhoffRemainder]; ring

theorem birkhoff_transform_symplectic_and_inverse {N : ℕ} {s σ a : ℝ} (ha0 : 0 ≤ a)
    (ha1 : a < 1 / 3) {H₁ H₂ : PhaseSpace N s σ → ℝ} (hH1 : IsHomogHamClass N s σ 1 H₁)
    (hH2 : IsHomogHamClass N s σ 2 H₂) (z : PhaseSpace N s σ) :
    ContDiff ℝ ∞ (birkhoffTransform ha0 ha1 hH1 hH2) ∧
      ContDiff ℝ ∞ (birkhoffTransformInv ha0 ha1 hH1 hH2) ∧
      birkhoffTransformInv ha0 ha1 hH1 hH2 (birkhoffTransform ha0 ha1 hH1 hH2 z) = z ∧
      birkhoffTransform ha0 ha1 hH1 hH2 (birkhoffTransformInv ha0 ha1 hH1 hH2 z) = z ∧
      (∀ u v : PhaseSpace N s σ,
        phaseSymplecticForm N s σ
          (fderiv ℝ (birkhoffTransform ha0 ha1 hH1 hH2) z u)
          (fderiv ℝ (birkhoffTransform ha0 ha1 hH1 hH2) z v) =
        phaseSymplecticForm N s σ u v) := by
  have h1 := contDiff_lieTransform (birkhoffGen1_isHomog ha0 ha1 hH1)
  have h2 := contDiff_lieTransform (birkhoffGen2_isHomog ha0 ha1 hH1 hH2)
  have h1i := contDiff_lieTransformInv (birkhoffGen1_isHomog ha0 ha1 hH1)
  have h2i := contDiff_lieTransformInv (birkhoffGen2_isHomog ha0 ha1 hH1 hH2)
  refine ⟨h1.comp h2, h2i.comp h1i, ?_, ?_, fun u v ↦ ?_⟩
  · simp [birkhoffTransform, birkhoffTransformInv, lieTransformInv_lieTransform]
  · simp [birkhoffTransform, birkhoffTransformInv, lieTransform_lieTransformInv]
  · have hfd : fderiv ℝ (birkhoffTransform ha0 ha1 hH1 hH2) z =
        (fderiv ℝ (lieTransform (birkhoffGen1_isHomog ha0 ha1 hH1))
          (lieTransform (birkhoffGen2_isHomog ha0 ha1 hH1 hH2) z)).comp
          (fderiv ℝ (lieTransform (birkhoffGen2_isHomog ha0 ha1 hH1 hH2)) z) :=
      ((h1.differentiable (by simp) _).hasFDerivAt.comp z
        (h2.differentiable (by simp) z).hasFDerivAt).fderiv
    rw [hfd, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
    have hL1 : lieTransform (birkhoffGen1_isHomog ha0 ha1 hH1) =
        lieFlow (birkhoffGen1_isHomog ha0 ha1 hH1) 1 := funext (lieTransform_def _)
    have hL2 : lieTransform (birkhoffGen2_isHomog ha0 ha1 hH1 hH2) =
        lieFlow (birkhoffGen2_isHomog ha0 ha1 hH1 hH2) 1 := funext (lieTransform_def _)
    rw [hL1, hL2, apply_fderiv_lieFlow (birkhoffGen1_isHomog ha0 ha1 hH1) 1 _ _ _,
      apply_fderiv_lieFlow (birkhoffGen2_isHomog ha0 ha1 hH1 hH2) 1 z u v]

theorem birkhoff_transform_close_bounds {N : ℕ} {s σ a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1 / 3)
    {H₁ H₂ : PhaseSpace N s σ → ℝ} (hH1 : IsHomogHamClass N s σ 1 H₁)
    (hH2 : IsHomogHamClass N s σ 2 H₂) {z : PhaseSpace N s σ}
    (hz : z ∈ Metric.ball 0 (birkhoffRadius a (hamVecNorm N s σ H₁) (hamVecNorm N s σ H₂))) :
    ‖z - birkhoffTransform ha0 ha1 hH1 hH2 z‖ ≤
        birkhoffShiftConst a (hamVecNorm N s σ H₁) (hamVecNorm N s σ H₂) * ‖z‖ ^ 2 ∧
      ‖birkhoffTransform ha0 ha1 hH1 hH2 z -
          (z + (phaseSymplecticForm N s σ).hamiltonianVectorField
            (birkhoffGen1 ha0 ha1 hH1) z)‖ ≤
        birkhoffApproxConst a (hamVecNorm N s σ H₁) (hamVecNorm N s σ H₂) * ‖z‖ ^ 3 := by
  let M₁ := hamVecNorm N s σ H₁
  let M₂ := hamVecNorm N s σ H₂
  let C₁ := homologicalConst a * M₁
  let F₂ := 2 * M₁ * C₁ + M₂
  let C₂ := homologicalConst a * F₂
  let χ₁ := birkhoffGen1 ha0 ha1 hH1
  let χ₂ := birkhoffGen2 ha0 ha1 hH1 hH2
  let hχ1 := birkhoffGen1_isHomog ha0 ha1 hH1
  let hχ2 := birkhoffGen2_isHomog ha0 ha1 hH1 hH2
  obtain ⟨hz2, hT2z1, hz1⟩ := birkhoff_step_radii ha0 ha1 hH1 hH2 hz
  obtain ⟨hχ1_norm, -, hχ2_norm⟩ := birkhoffGen_norms ha0 ha1 hH1 hH2
  have hM1_nonneg : 0 ≤ M₁ := hamVecNorm_nonneg N s σ H₁
  have hM2_nonneg : 0 ≤ M₂ := hamVecNorm_nonneg N s σ H₂
  have hc0 : 0 ≤ homologicalConst a := (homologicalConst_pos ha0 ha1).le
  have hC1_nonneg : 0 ≤ C₁ := mul_nonneg hc0 hM1_nonneg
  have hC2_nonneg : 0 ≤ C₂ := by dsimp [C₂, F₂]; positivity
  have hT2_norm : ‖lieTransform hχ2 z‖ ≤ 2 * ‖z‖ := lieTransform_norm_le (by omega) hχ2 hz2
  have hz_lt : ‖z‖ < birkhoffRadius a M₁ M₂ := mem_ball_zero_iff.mp hz
  have hz2_shift : ‖z - lieTransform hχ2 z‖ ≤ 8 * C₂ * ‖z‖ ^ 3 := by
    refine (norm_sub_lieTransform_le (by omega) hχ2 hz2).trans ?_
    have hpow : (2 : ℝ) ^ (2 + 1) = 8 := by norm_num
    rw [hpow]
    have hχ2' : hamVecNorm N s σ χ₂ ≤ C₂ := by
      simpa [C₂, F₂, birkhoffNormalFormConst] using hχ2_norm
    gcongr
  have hT1_shift : ‖lieTransform hχ2 z - lieTransform hχ1 (lieTransform hχ2 z)‖ ≤
      16 * C₁ * ‖z‖ ^ 2 := by
    refine (norm_sub_lieTransform_le (by omega) hχ1 hT2z1).trans ?_
    have hpow : (2 : ℝ) ^ (1 + 1) = 4 := by norm_num
    rw [hpow]
    calc 4 * hamVecNorm N s σ χ₁ * ‖lieTransform hχ2 z‖ ^ (1 + 1)
        ≤ 4 * C₁ * (2 * ‖z‖) ^ 2 := by gcongr
      _ = 16 * C₁ * ‖z‖ ^ 2 := by ring
  have hshift :
      ‖z - birkhoffTransform ha0 ha1 hH1 hH2 z‖ ≤ birkhoffShiftConst a M₁ M₂ * ‖z‖ ^ 2 := by
    calc ‖z - birkhoffTransform ha0 ha1 hH1 hH2 z‖
        ≤ ‖z - lieTransform hχ2 z‖ +
            ‖lieTransform hχ2 z - lieTransform hχ1 (lieTransform hχ2 z)‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ 8 * C₂ * ‖z‖ ^ 3 + 16 * C₁ * ‖z‖ ^ 2 := add_le_add hz2_shift hT1_shift
      _ ≤ 8 * C₂ * (birkhoffRadius a M₁ M₂ * ‖z‖ ^ 2) + 16 * C₁ * ‖z‖ ^ 2 := by
          gcongr
          calc ‖z‖ ^ 3 = ‖z‖ * ‖z‖ ^ 2 := by ring
            _ ≤ birkhoffRadius a M₁ M₂ * ‖z‖ ^ 2 :=
                mul_le_mul_of_nonneg_right hz_lt.le (sq_nonneg _)
      _ = birkhoffShiftConst a M₁ M₂ * ‖z‖ ^ 2 := by rw [birkhoffShiftConst]; ring
  have hT1_approx : ‖lieTransform hχ1 (lieTransform hχ2 z) -
      (lieTransform hχ2 z + (phaseSymplecticForm N s σ).hamiltonianVectorField χ₁
        (lieTransform hχ2 z))‖ ≤ 128 * C₁ ^ 2 * ‖z‖ ^ 3 := by
    refine (norm_lieTransform_sub_add_vectorField_le (by omega) hχ1 hT2z1).trans ?_
    have hχ1_nonneg : 0 ≤ hamVecNorm N s σ χ₁ := hamVecNorm_nonneg N s σ χ₁
    calc (((1 : ℕ) : ℝ) + 1) * 2 ^ (2 * 1 + 1) * hamVecNorm N s σ χ₁ ^ 2 *
          ‖lieTransform hχ2 z‖ ^ (2 * 1 + 1)
        ≤ 2 * 8 * C₁ ^ 2 * (2 * ‖z‖) ^ 3 := by norm_num; gcongr
      _ = 128 * C₁ ^ 2 * ‖z‖ ^ 3 := by ring
  have hX_diff : ‖(phaseSymplecticForm N s σ).hamiltonianVectorField χ₁ (lieTransform hχ2 z) -
      (phaseSymplecticForm N s σ).hamiltonianVectorField χ₁ z‖ ≤
      128 * C₁ * C₂ * (1 + C₂ * birkhoffRadius a M₁ M₂) * ‖z‖ ^ 3 := by
    let X₁ := (phaseSymplecticForm N s σ).hamiltonianVectorField χ₁
    have hD : ∀ y ∈ Metric.closedBall (0 : PhaseSpace N s σ) (2 * ‖z‖),
        ‖fderiv ℝ X₁ y‖ ≤ 4 * C₁ * ‖z‖ := fun y hy ↦ by
      rw [Metric.mem_closedBall, dist_zero_right] at hy
      have hχ1_nn : 0 ≤ hamVecNorm N s σ χ₁ := hamVecNorm_nonneg N s σ χ₁
      calc ‖fderiv ℝ X₁ y‖
          ≤ ((1 : ℕ) + 1 : ℝ) * hamVecNorm N s σ χ₁ * ‖y‖ ^ 1 :=
            norm_fderiv_hamiltonianVectorField_le hχ1 y
        _ = 2 * hamVecNorm N s σ χ₁ * ‖y‖ := by norm_num
        _ ≤ 2 * C₁ * (2 * ‖z‖) := by gcongr
        _ = 4 * C₁ * ‖z‖ := by ring
    have hz_cb : z ∈ Metric.closedBall (0 : PhaseSpace N s σ) (2 * ‖z‖) :=
      mem_closedBall_zero_iff.mpr (by linarith [norm_nonneg z])
    have hmv :=
      (convex_closedBall (0 : PhaseSpace N s σ) (2 * ‖z‖)).norm_image_sub_le_of_norm_fderiv_le
        (fun y _ ↦ hχ1.contDiff_hamiltonianVectorField.differentiable (by simp) y) hD hz_cb
        (mem_closedBall_zero_iff.mpr hT2_norm)
    have hsub : ‖lieTransform hχ2 z - z‖ ≤ 8 * C₂ * ‖z‖ ^ 3 := by
      rw [norm_sub_rev]; exact hz2_shift
    have hmv2 : ‖X₁ (lieTransform hχ2 z) - X₁ z‖ ≤ 32 * C₁ * C₂ * ‖z‖ ^ 4 := by
      calc ‖X₁ (lieTransform hχ2 z) - X₁ z‖ ≤ 4 * C₁ * ‖z‖ * ‖lieTransform hχ2 z - z‖ := hmv
        _ ≤ 4 * C₁ * ‖z‖ * (8 * C₂ * ‖z‖ ^ 3) := by gcongr
        _ = 32 * C₁ * C₂ * ‖z‖ ^ 4 := by ring
    have hle_r1 : birkhoffRadius a M₁ M₂ ≤ 1 := by
      have hbr := (birkhoffRadius_def a M₁ M₂) ▸ min_le_right _ _
      rw [lieFlowRadius_def] at hbr
      have hle1 := lieOuterRadius_le_one 2
        (homologicalConst a * (2 * M₁ * (homologicalConst a * M₁) + M₂))
      linarith [lieOuterRadius_pos 2
        (homologicalConst a * (2 * M₁ * (homologicalConst a * M₁) + M₂))]
    calc ‖X₁ (lieTransform hχ2 z) - X₁ z‖ ≤ 32 * C₁ * C₂ * ‖z‖ ^ 4 := hmv2
      _ ≤ 32 * C₁ * C₂ * (birkhoffRadius a M₁ M₂ * ‖z‖ ^ 3) := by
          gcongr; calc ‖z‖ ^ 4 = ‖z‖ * ‖z‖ ^ 3 := by ring
            _ ≤ birkhoffRadius a M₁ M₂ * ‖z‖ ^ 3 :=
              mul_le_mul_of_nonneg_right hz_lt.le (pow_nonneg (norm_nonneg z) 3)
      _ ≤ 32 * C₁ * C₂ * ‖z‖ ^ 3 := by
          have h1 : birkhoffRadius a M₁ M₂ * ‖z‖ ^ 3 ≤ 1 * ‖z‖ ^ 3 :=
            mul_le_mul_of_nonneg_right hle_r1 (pow_nonneg (norm_nonneg z) 3)
          rw [one_mul] at h1
          exact mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ 128 * C₁ * C₂ * (1 + C₂ * birkhoffRadius a M₁ M₂) * ‖z‖ ^ 3 := by
          have hrpos := (birkhoffRadius_pos a M₁ M₂).le
          have hcoef : 32 * C₁ * C₂ ≤ 128 * C₁ * C₂ * (1 + C₂ * birkhoffRadius a M₁ M₂) := by
            have h12 : 0 ≤ C₁ * C₂ := mul_nonneg hC1_nonneg hC2_nonneg
            have h3 : 0 ≤ C₁ * C₂ * (C₂ * birkhoffRadius a M₁ M₂) :=
              mul_nonneg h12 (mul_nonneg hC2_nonneg hrpos)
            linarith
          exact mul_le_mul_of_nonneg_right hcoef (pow_nonneg (norm_nonneg z) 3)
  refine ⟨hshift, ?_⟩
  have hsplit : birkhoffTransform ha0 ha1 hH1 hH2 z -
      (z + (phaseSymplecticForm N s σ).hamiltonianVectorField χ₁ z) =
      (lieTransform hχ1 (lieTransform hχ2 z) -
        (lieTransform hχ2 z + (phaseSymplecticForm N s σ).hamiltonianVectorField χ₁
          (lieTransform hχ2 z))) +
      ((lieTransform hχ2 z - z) +
        ((phaseSymplecticForm N s σ).hamiltonianVectorField χ₁ (lieTransform hχ2 z) -
          (phaseSymplecticForm N s σ).hamiltonianVectorField χ₁ z)) := by
    change lieTransform hχ1 (lieTransform hχ2 z) - _ = _; abel
  rw [hsplit]
  calc ‖(lieTransform hχ1 (lieTransform hχ2 z) -
          (lieTransform hχ2 z + (phaseSymplecticForm N s σ).hamiltonianVectorField χ₁
            (lieTransform hχ2 z))) +
        ((lieTransform hχ2 z - z) +
          ((phaseSymplecticForm N s σ).hamiltonianVectorField χ₁ (lieTransform hχ2 z) -
            (phaseSymplecticForm N s σ).hamiltonianVectorField χ₁ z))‖
      ≤ ‖lieTransform hχ1 (lieTransform hχ2 z) -
          (lieTransform hχ2 z + (phaseSymplecticForm N s σ).hamiltonianVectorField χ₁
            (lieTransform hχ2 z))‖ +
        (‖lieTransform hχ2 z - z‖ +
          ‖(phaseSymplecticForm N s σ).hamiltonianVectorField χ₁ (lieTransform hχ2 z) -
            (phaseSymplecticForm N s σ).hamiltonianVectorField χ₁ z‖) :=
        (norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
    _ ≤ 128 * C₁ ^ 2 * ‖z‖ ^ 3 + (8 * C₂ * ‖z‖ ^ 3 +
          128 * C₁ * C₂ * (1 + C₂ * birkhoffRadius a M₁ M₂) * ‖z‖ ^ 3) := by
        rw [norm_sub_rev (lieTransform hχ2 z) z]
        exact add_le_add hT1_approx (add_le_add hz2_shift hX_diff)
    _ = birkhoffApproxConst a M₁ M₂ * ‖z‖ ^ 3 := by rw [birkhoffApproxConst]; ring

theorem birkhoff_remainder_bound {N : ℕ} {s σ a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1 / 3)
    {H₁ H₂ : PhaseSpace N s σ → ℝ} (hH1 : IsHomogHamClass N s σ 1 H₁)
    (hH2 : IsHomogHamClass N s σ 2 H₂) {z : PhaseSpace N s σ}
    (hz : z ∈ Metric.ball 0 (birkhoffRadius a (hamVecNorm N s σ H₁) (hamVecNorm N s σ H₂))) :
    ‖(phaseSymplecticForm N s σ).hamiltonianVectorField
        (birkhoffRemainder ha0 ha1 hH1 hH2) z‖ ≤
      birkhoffRemainderConst a (hamVecNorm N s σ H₁) (hamVecNorm N s σ H₂) * ‖z‖ ^ 4 := by
  let symp := phaseSymplecticForm N s σ
  let M₁ := hamVecNorm N s σ H₁
  let M₂ := hamVecNorm N s σ H₂
  let C₁ := homologicalConst a * M₁
  let F₂ := 2 * M₁ * C₁ + M₂
  let C₂ := homologicalConst a * F₂
  let χ₁ := birkhoffGen1 ha0 ha1 hH1
  let χ₂ := birkhoffGen2 ha0 ha1 hH1 hH2
  let hχ1 := birkhoffGen1_isHomog ha0 ha1 hH1
  let hχ2 := birkhoffGen2_isHomog ha0 ha1 hH1 hH2
  let H₀ := hamH0Rescaled N s σ a ha0
  let f2 := (1 / 2 : ℝ) • symp.poissonBracket H₁ χ₁ + H₂
  let Z := birkhoffNormalForm ha0 ha1 H₂ hH1
  have hf2 : IsHomogHamClass N s σ 2 f2 := ((hH1.poissonBracket hχ1).smul (1 / 2 : ℝ)).add hH2
  let K₀ := symp.poissonBracket (symp.poissonBracket (symp.poissonBracket H₀ χ₁) χ₁) χ₁
  let K₁ := symp.poissonBracket (symp.poissonBracket H₁ χ₁) χ₁
  let K₂ := symp.poissonBracket H₂ χ₁
  let J₀ := symp.poissonBracket (symp.poissonBracket H₀ χ₂) χ₂
  let J₂ := symp.poissonBracket f2 χ₂
  let w₂ : ℝ → ℝ := fun t ↦ (1 - t) ^ 2 / 2
  let w₁ : ℝ → ℝ := fun t ↦ 1 - t
  let I₀ : PhaseSpace N s σ → ℝ := fun y ↦ ∫ t in (0 : ℝ)..1, w₂ t * K₀ (lieFlow hχ1 t y)
  let I₁ : PhaseSpace N s σ → ℝ := fun y ↦ ∫ t in (0 : ℝ)..1, w₁ t * K₁ (lieFlow hχ1 t y)
  let I₂ : PhaseSpace N s σ → ℝ := fun y ↦ ∫ t in (0 : ℝ)..1, (1 : ℝ) * K₂ (lieFlow hχ1 t y)
  let I₃ : PhaseSpace N s σ → ℝ := fun y ↦ ∫ t in (0 : ℝ)..1, w₁ t * J₀ (lieFlow hχ2 t y)
  let I₄ : PhaseSpace N s σ → ℝ := fun y ↦ ∫ t in (0 : ℝ)..1, (1 : ℝ) * J₂ (lieFlow hχ2 t y)
  have hH0 : IsHomogHamClass N s σ 0 H₀ := isHomogHamClass_hamH0Rescaled N s σ a ha0
  have hK0_cl : IsHomogHamClass N s σ 3 K₀ :=
    ((hH0.poissonBracket hχ1).poissonBracket hχ1).poissonBracket hχ1
  have hK1_cl : IsHomogHamClass N s σ 3 K₁ := (hH1.poissonBracket hχ1).poissonBracket hχ1
  have hK2_cl : IsHomogHamClass N s σ 3 K₂ := hH2.poissonBracket hχ1
  have hJ0_cl : IsHomogHamClass N s σ 4 J₀ := (hH0.poissonBracket hχ2).poissonBracket hχ2
  have hJ2_cl : IsHomogHamClass N s σ 4 J₂ := hf2.poissonBracket hχ2
  have hw2_cd : ContDiff ℝ 2 w₂ := ((contDiff_const.sub contDiff_id).pow 2).div_const 2
  have hw1_cd : ContDiff ℝ 2 w₁ := contDiff_const.sub contDiff_id
  have hw0_cd : ContDiff ℝ 2 (fun _ : ℝ ↦ (1 : ℝ)) := contDiff_const
  have hI0_cd : ContDiff ℝ 2 I₀ :=
    contDiff_lieFlow_integral_comp hχ1 (hK0_cl.contDiff.of_le (by norm_num)) hw2_cd
  have hI1_cd : ContDiff ℝ 2 I₁ :=
    contDiff_lieFlow_integral_comp hχ1 (hK1_cl.contDiff.of_le (by norm_num)) hw1_cd
  have hI2_cd : ContDiff ℝ 2 I₂ :=
    contDiff_lieFlow_integral_comp hχ1 (hK2_cl.contDiff.of_le (by norm_num)) hw0_cd
  have hI3_cd : ContDiff ℝ 2 I₃ :=
    contDiff_lieFlow_integral_comp hχ2 (hJ0_cl.contDiff.of_le (by norm_num)) hw1_cd
  have hI4_cd : ContDiff ℝ 2 I₄ :=
    contDiff_lieFlow_integral_comp hχ2 (hJ2_cl.contDiff.of_le (by norm_num)) hw0_cd
  have hhom1 : ∀ y, symp.poissonBracket H₀ χ₁ y = -H₁ y := fun y ↦ by
    simpa [χ₁, birkhoffGen1] using poissonBracket_hamH0Rescaled_homologSol1 ha0 ha1 hH1.neg y
  have hhom1_fn : symp.poissonBracket H₀ χ₁ = -H₁ := funext hhom1
  have hhom2 : ∀ y, symp.poissonBracket H₀ χ₂ y = -f2 y + Z y := fun y ↦ by
    have h := poissonBracket_hamH0Rescaled_homologSol2 ha0 ha1 hf2.neg y
    have hZ : normalFormProj2 (-f2) y = -Z y := by
      simp only [normalFormProj2_def, Pi.neg_apply, intervalIntegral.integral_neg, Z,
        birkhoffNormalForm, f2, χ₁, birkhoffGen1]
      ring
    change symp.poissonBracket H₀ (homologSol2 ha0 ha1 hf2.neg) y = _
    rw [h, hZ]; change -f2 y - -Z y = -f2 y + Z y; ring
  have hK0_eq : K₀ = -K₁ := by
    have h2 : symp.poissonBracket (symp.poissonBracket H₀ χ₁) χ₁ =
        -symp.poissonBracket H₁ χ₁ := by
      rw [hhom1_fn]; funext y; exact symp.poissonBracket_neg_left H₁ χ₁ y
    change symp.poissonBracket (symp.poissonBracket (symp.poissonBracket H₀ χ₁) χ₁) χ₁ = _
    rw [h2]; funext y; exact symp.poissonBracket_neg_left (symp.poissonBracket H₁ χ₁) χ₁ y
  have hJ0_eq : J₀ = symp.poissonBracket (-f2 + Z) χ₂ := by
    change symp.poissonBracket (symp.poissonBracket H₀ χ₂) χ₂ = _
    rw [show symp.poissonBracket H₀ χ₂ = -f2 + Z from funext hhom2]
  have hR_eq : birkhoffRemainder ha0 ha1 hH1 hH2 =ᶠ[nhds z]
      fun y ↦ I₀ (lieTransform hχ2 y) + I₁ (lieTransform hχ2 y) + I₂ (lieTransform hχ2 y) +
        I₃ y + I₄ y := by
    refine Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hz) fun y hy ↦ ?_
    obtain ⟨hy2, hT2y1, -⟩ := birkhoff_step_radii ha0 ha1 hH1 hH2 hy
    let w := lieTransform hχ2 y
    have hT0 := lieTransform_taylor3 (by omega) hχ1 (hH0.contDiff.of_le (by norm_num)) hT2y1
    have hT1 := lieTransform_taylor2 (by omega) hχ1 (hH1.contDiff.of_le (by norm_num)) hT2y1
    have hT2 := lieTransform_taylor1 (by omega) hχ1 (hH2.contDiff.of_le (by norm_num)) hT2y1
    have hT0w : H₀ (lieTransform hχ1 w) = H₀ w - H₁ w -
        (1 / 2 : ℝ) * symp.poissonBracket H₁ χ₁ w + I₀ w := by
      have h2w : symp.poissonBracket (symp.poissonBracket H₀ χ₁) χ₁ w =
          -symp.poissonBracket H₁ χ₁ w := by
        rw [hhom1_fn]; exact symp.poissonBracket_neg_left H₁ χ₁ w
      change H₀ (lieTransform hχ1 w) = H₀ w + symp.poissonBracket H₀ χ₁ w +
        (1 / 2 : ℝ) * symp.poissonBracket (symp.poissonBracket H₀ χ₁) χ₁ w + I₀ w at hT0
      rw [hhom1 w, h2w] at hT0; linarith
    have hT1w : H₁ (lieTransform hχ1 w) = H₁ w + symp.poissonBracket H₁ χ₁ w + I₁ w := hT1
    have hT2w : H₂ (lieTransform hχ1 w) = H₂ w + I₂ w := by
      simpa [I₂, K₂] using hT2
    have hstep1 : H₀ (lieTransform hχ1 w) + H₁ (lieTransform hχ1 w) + H₂ (lieTransform hχ1 w) =
        H₀ w + f2 w + (I₀ w + I₁ w + I₂ w) := by
      have hf2w : f2 w = (1 / 2 : ℝ) * symp.poissonBracket H₁ χ₁ w + H₂ w := rfl
      linarith
    have hS0 := lieTransform_taylor2 (by omega) hχ2 (hH0.contDiff.of_le (by norm_num)) hy2
    have hS2 := lieTransform_taylor1 (by omega) hχ2 (hf2.contDiff.of_le (by norm_num)) hy2
    have hS2w : f2 w = f2 y + I₄ y := by simpa [I₄, J₂, w] using hS2
    have hS0w : H₀ w = H₀ y + (-f2 y + Z y) + I₃ y := by
      change H₀ w = H₀ y + symp.poissonBracket H₀ χ₂ y + I₃ y at hS0
      rw [hhom2 y] at hS0; exact hS0
    change H₀ (lieTransform hχ1 w) + H₁ (lieTransform hχ1 w) + H₂ (lieTransform hχ1 w) -
        H₀ y - Z y = _
    linarith
  have hXeq : symp.hamiltonianVectorField (birkhoffRemainder ha0 ha1 hH1 hH2) z =
      (symp.hamiltonianVectorField (fun y ↦ I₀ (lieTransform hχ2 y)) z +
        symp.hamiltonianVectorField (fun y ↦ I₁ (lieTransform hχ2 y)) z +
        symp.hamiltonianVectorField (fun y ↦ I₂ (lieTransform hχ2 y)) z) +
        (symp.hamiltonianVectorField I₃ z + symp.hamiltonianVectorField I₄ z) := by
    rw [symp.hamiltonianVectorField_congr_of_eventuallyEq hR_eq]
    have hT2_2 : ContDiff ℝ 2 (lieTransform hχ2) :=
      (contDiff_lieTransform hχ2).of_le (by norm_num)
    have hd0 : DifferentiableAt ℝ (fun y ↦ I₀ (lieTransform hχ2 y)) z :=
      (hI0_cd.comp hT2_2).differentiable (by norm_num) z
    have hd1 : DifferentiableAt ℝ (fun y ↦ I₁ (lieTransform hχ2 y)) z :=
      (hI1_cd.comp hT2_2).differentiable (by norm_num) z
    have hd2 : DifferentiableAt ℝ (fun y ↦ I₂ (lieTransform hχ2 y)) z :=
      (hI2_cd.comp hT2_2).differentiable (by norm_num) z
    have hd3 : DifferentiableAt ℝ I₃ z := hI3_cd.differentiable (by norm_num) z
    have hd4 : DifferentiableAt ℝ I₄ z := hI4_cd.differentiable (by norm_num) z
    have hadd1 := symp.hamiltonianVectorField_const_mul_add_const_mul
      ((hd0.add hd1).add hd2) (hd3.add hd4) 1 1
    have hadd2 := symp.hamiltonianVectorField_const_mul_add_const_mul (hd0.add hd1) hd2 1 1
    have hadd3 := symp.hamiltonianVectorField_const_mul_add_const_mul hd0 hd1 1 1
    have hadd4 := symp.hamiltonianVectorField_const_mul_add_const_mul hd3 hd4 1 1
    simp only [one_mul, one_smul] at hadd1 hadd2 hadd3 hadd4
    have hf1 : (fun y ↦ I₀ (lieTransform hχ2 y) + I₁ (lieTransform hχ2 y) +
        I₂ (lieTransform hχ2 y) + I₃ y + I₄ y) =
        fun y ↦ ((fun y ↦ I₀ (lieTransform hχ2 y)) +
          (fun y ↦ I₁ (lieTransform hχ2 y)) +
          (fun y ↦ I₂ (lieTransform hχ2 y))) y + (I₃ + I₄) y := funext fun _ ↦ by
      simp [Pi.add_apply]; ring
    rw [hf1, hadd1]
    change (symp.hamiltonianVectorField (fun y ↦
        ((fun y ↦ I₀ (lieTransform hχ2 y)) + (fun y ↦ I₁ (lieTransform hχ2 y))) y +
        I₂ (lieTransform hχ2 y)) z +
      symp.hamiltonianVectorField (fun y ↦ I₃ y + I₄ y) z) = _
    rw [hadd2, hadd4]
    change (symp.hamiltonianVectorField (fun y ↦
        I₀ (lieTransform hχ2 y) + I₁ (lieTransform hχ2 y)) z +
      symp.hamiltonianVectorField (fun y ↦ I₂ (lieTransform hχ2 y)) z) + _ = _
    rw [hadd3]
  obtain ⟨hz2, hT2z1, -⟩ := birkhoff_step_radii ha0 ha1 hH1 hH2 hz
  obtain ⟨hχ1_norm, hf2_norm, hχ2_norm⟩ := birkhoffGen_norms ha0 ha1 hH1 hH2
  have hM1_nn : 0 ≤ M₁ := hamVecNorm_nonneg N s σ H₁
  have hM2_nn : 0 ≤ M₂ := hamVecNorm_nonneg N s σ H₂
  have hc0 : 0 ≤ homologicalConst a := (homologicalConst_pos ha0 ha1).le
  have hC1_nn : 0 ≤ C₁ := mul_nonneg hc0 hM1_nn
  have hF2_nn : 0 ≤ F₂ := by dsimp [F₂]; positivity
  have hC2_nn : 0 ≤ C₂ := mul_nonneg hc0 hF2_nn
  have hz_lt : ‖z‖ < birkhoffRadius a M₁ M₂ := mem_ball_zero_iff.mp hz
  have hT2_norm : ‖lieTransform hχ2 z‖ ≤ 2 * ‖z‖ := lieTransform_norm_le (by omega) hχ2 hz2
  have hχ1_le : hamVecNorm N s σ χ₁ ≤ C₁ := hχ1_norm
  have hχ2_le : hamVecNorm N s σ χ₂ ≤ C₂ := by
    dsimp only [C₂, F₂, χ₂]
    rw [← birkhoffNormalFormConst]
    exact hχ2_norm
  have hf2_le : hamVecNorm N s σ f2 ≤ F₂ := by
    dsimp only [F₂, f2, χ₁]
    rw [← birkhoffNormalFormConst]
    exact hf2_norm
  have hZ_le : hamVecNorm N s σ Z ≤ F₂ :=
    (hamVecNorm_normalFormProj2_le hf2).trans hf2_le
  have hK1_le : hamVecNorm N s σ K₁ ≤ 20 * M₁ * C₁ ^ 2 := by
    have hp1 := hamVecNorm_poissonBracket_le hH1 hχ1
    have hp2 := hamVecNorm_poissonBracket_le (hH1.poissonBracket hχ1) hχ1
    push_cast at hp1 hp2
    have hpb1_nn : 0 ≤ hamVecNorm N s σ (symp.poissonBracket H₁ χ₁) :=
      hamVecNorm_nonneg N s σ _
    have hχ1_nn : 0 ≤ hamVecNorm N s σ χ₁ := hamVecNorm_nonneg N s σ χ₁
    have h1 : hamVecNorm N s σ (symp.poissonBracket H₁ χ₁) ≤ 4 * M₁ * C₁ :=
      hp1.trans (by nlinarith)
    calc hamVecNorm N s σ K₁
        ≤ 5 * hamVecNorm N s σ (symp.poissonBracket H₁ χ₁) * hamVecNorm N s σ χ₁ :=
          hp2.trans_eq (by ring)
      _ ≤ 5 * (4 * M₁ * C₁) * C₁ := by gcongr
      _ = 20 * M₁ * C₁ ^ 2 := by ring
  have hK0_le : hamVecNorm N s σ K₀ ≤ 20 * M₁ * C₁ ^ 2 := by
    rw [hK0_eq, hamVecNorm_neg_eq]; exact hK1_le
  have hK2_le : hamVecNorm N s σ K₂ ≤ 5 * M₂ * C₁ := by
    have hp := hamVecNorm_poissonBracket_le hH2 hχ1
    push_cast at hp
    have hχ1_nn : 0 ≤ hamVecNorm N s σ χ₁ := hamVecNorm_nonneg N s σ χ₁
    calc hamVecNorm N s σ K₂ ≤ 5 * M₂ * hamVecNorm N s σ χ₁ := hp.trans_eq (by ring)
      _ ≤ 5 * M₂ * C₁ := by gcongr
  have hJ0_le : hamVecNorm N s σ J₀ ≤ 12 * F₂ * C₂ := by
    have hnf2 : IsHomogHamClass N s σ 2 (-f2 + Z) :=
      hf2.neg.add (isHomogHamClass_normalFormProj2 hf2)
    have hp := hamVecNorm_poissonBracket_le hnf2 hχ2
    push_cast at hp
    have hsum : hamVecNorm N s σ (-f2 + Z) ≤ 2 * F₂ := by
      have ha := hamVecNorm_add_le hf2.neg (isHomogHamClass_normalFormProj2 hf2)
      rw [hamVecNorm_neg_eq] at ha
      change hamVecNorm N s σ (-f2 + Z) ≤ hamVecNorm N s σ f2 + hamVecNorm N s σ Z at ha
      linarith [hf2_le, hZ_le]
    have hnf_nn : 0 ≤ hamVecNorm N s σ (-f2 + Z) := hamVecNorm_nonneg N s σ _
    have hχ2_nn : 0 ≤ hamVecNorm N s σ χ₂ := hamVecNorm_nonneg N s σ χ₂
    calc hamVecNorm N s σ J₀
        = hamVecNorm N s σ (symp.poissonBracket (-f2 + Z) χ₂) := by rw [hJ0_eq]
      _ ≤ 6 * hamVecNorm N s σ (-f2 + Z) * hamVecNorm N s σ χ₂ := hp.trans_eq (by ring)
      _ ≤ 6 * (2 * F₂) * C₂ := by gcongr
      _ = 12 * F₂ * C₂ := by ring
  have hJ2_le : hamVecNorm N s σ J₂ ≤ 6 * F₂ * C₂ := by
    have hp := hamVecNorm_poissonBracket_le hf2 hχ2
    push_cast at hp
    have hf2_nn : 0 ≤ hamVecNorm N s σ f2 := hamVecNorm_nonneg N s σ f2
    have hχ2_nn : 0 ≤ hamVecNorm N s σ χ₂ := hamVecNorm_nonneg N s σ χ₂
    calc hamVecNorm N s σ J₂ ≤ 6 * hamVecNorm N s σ f2 * hamVecNorm N s σ χ₂ :=
          hp.trans_eq (by ring)
      _ ≤ 6 * F₂ * C₂ := by gcongr
  have hw2 : ∀ t ∈ Icc (0 : ℝ) 1, |w₂ t| ≤ (1 / 2 : ℝ) := fun t ht ↦ by
    have h01 : 0 ≤ 1 - t := by linarith [ht.2]
    have hle1 : 1 - t ≤ 1 := by linarith [ht.1]
    have hsq : (1 - t) ^ 2 ≤ 1 := by nlinarith
    rw [abs_of_nonneg (by positivity : 0 ≤ (1 - t) ^ 2 / 2)]; linarith
  have hw1 : ∀ t ∈ Icc (0 : ℝ) 1, |w₁ t| ≤ 1 := fun t ht ↦ by
    rw [abs_of_nonneg (by linarith [ht.2] : 0 ≤ 1 - t)]; linarith [ht.1]
  have hw0 : ∀ t ∈ Icc (0 : ℝ) 1, |(1 : ℝ)| ≤ 1 := fun _ _ ↦ by norm_num
  have hXI0 : ‖symp.hamiltonianVectorField (fun y ↦ I₀ (lieTransform hχ2 y)) z‖ ≤
      2 ^ 10 * (10 * M₁ * C₁ ^ 2) * ‖z‖ ^ 4 := by
    have hb := norm_hamVec_integral_comp_homog_lieTransform (by omega) hχ2 hχ1 hK0_cl
      hw2_cd hw2 hz2 hT2z1
    have hK0_nn : 0 ≤ hamVecNorm N s σ K₀ := hamVecNorm_nonneg N s σ K₀
    calc ‖symp.hamiltonianVectorField (fun y ↦ I₀ (lieTransform hχ2 y)) z‖
        ≤ 2 ^ 6 * (1 / 2 : ℝ) * hamVecNorm N s σ K₀ * ‖lieTransform hχ2 z‖ ^ 4 := hb
      _ ≤ 2 ^ 6 * (1 / 2 : ℝ) * (20 * M₁ * C₁ ^ 2) * (2 * ‖z‖) ^ 4 := by gcongr
      _ = 2 ^ 10 * (10 * M₁ * C₁ ^ 2) * ‖z‖ ^ 4 := by ring
  have hXI1 : ‖symp.hamiltonianVectorField (fun y ↦ I₁ (lieTransform hχ2 y)) z‖ ≤
      2 ^ 10 * (20 * M₁ * C₁ ^ 2) * ‖z‖ ^ 4 := by
    have hb := norm_hamVec_integral_comp_homog_lieTransform (by omega) hχ2 hχ1 hK1_cl
      hw1_cd hw1 hz2 hT2z1
    have hK1_nn : 0 ≤ hamVecNorm N s σ K₁ := hamVecNorm_nonneg N s σ K₁
    calc ‖symp.hamiltonianVectorField (fun y ↦ I₁ (lieTransform hχ2 y)) z‖
        ≤ 2 ^ 6 * 1 * hamVecNorm N s σ K₁ * ‖lieTransform hχ2 z‖ ^ 4 := hb
      _ ≤ 2 ^ 6 * 1 * (20 * M₁ * C₁ ^ 2) * (2 * ‖z‖) ^ 4 := by gcongr
      _ = 2 ^ 10 * (20 * M₁ * C₁ ^ 2) * ‖z‖ ^ 4 := by ring
  have hXI2 : ‖symp.hamiltonianVectorField (fun y ↦ I₂ (lieTransform hχ2 y)) z‖ ≤
      2 ^ 10 * (5 * M₂ * C₁) * ‖z‖ ^ 4 := by
    have hb := norm_hamVec_integral_comp_homog_lieTransform (by omega) hχ2 hχ1 hK2_cl
      hw0_cd hw0 hz2 hT2z1
    have hK2_nn : 0 ≤ hamVecNorm N s σ K₂ := hamVecNorm_nonneg N s σ K₂
    calc ‖symp.hamiltonianVectorField (fun y ↦ I₂ (lieTransform hχ2 y)) z‖
        ≤ 2 ^ 6 * 1 * hamVecNorm N s σ K₂ * ‖lieTransform hχ2 z‖ ^ 4 := hb
      _ ≤ 2 ^ 6 * 1 * (5 * M₂ * C₁) * (2 * ‖z‖) ^ 4 := by gcongr
      _ = 2 ^ 10 * (5 * M₂ * C₁) * ‖z‖ ^ 4 := by ring
  have hz5 : ‖z‖ ^ 5 ≤ birkhoffRadius a M₁ M₂ * ‖z‖ ^ 4 := by
    calc ‖z‖ ^ 5 = ‖z‖ * ‖z‖ ^ 4 := by ring
      _ ≤ birkhoffRadius a M₁ M₂ * ‖z‖ ^ 4 :=
        mul_le_mul_of_nonneg_right hz_lt.le (pow_nonneg (norm_nonneg z) 4)
  have hXI3 : ‖symp.hamiltonianVectorField I₃ z‖ ≤
      2 ^ 6 * (12 * F₂ * C₂) * birkhoffRadius a M₁ M₂ * ‖z‖ ^ 4 := by
    have hI3 := norm_hamVec_integral_comp_homog (by omega) hχ2 hJ0_cl
      (continuous_const.sub continuous_id) hw1 hz2
    have hJ0_nn : 0 ≤ hamVecNorm N s σ J₀ := hamVecNorm_nonneg N s σ J₀
    calc ‖symp.hamiltonianVectorField I₃ z‖
        ≤ 2 ^ 6 * 1 * hamVecNorm N s σ J₀ * ‖z‖ ^ 5 := hI3
      _ ≤ 2 ^ 6 * 1 * (12 * F₂ * C₂) * ‖z‖ ^ 5 := by gcongr
      _ ≤ 2 ^ 6 * (12 * F₂ * C₂) * (birkhoffRadius a M₁ M₂ * ‖z‖ ^ 4) := by
          rw [mul_one]; gcongr
      _ = 2 ^ 6 * (12 * F₂ * C₂) * birkhoffRadius a M₁ M₂ * ‖z‖ ^ 4 := by ring
  have hXI4 : ‖symp.hamiltonianVectorField I₄ z‖ ≤
      2 ^ 6 * (6 * F₂ * C₂) * birkhoffRadius a M₁ M₂ * ‖z‖ ^ 4 := by
    have hI4 := norm_hamVec_integral_comp_homog (by omega) hχ2 hJ2_cl continuous_const hw0 hz2
    have hJ2_nn : 0 ≤ hamVecNorm N s σ J₂ := hamVecNorm_nonneg N s σ J₂
    calc ‖symp.hamiltonianVectorField I₄ z‖
        ≤ 2 ^ 6 * 1 * hamVecNorm N s σ J₂ * ‖z‖ ^ 5 := hI4
      _ ≤ 2 ^ 6 * 1 * (6 * F₂ * C₂) * ‖z‖ ^ 5 := by gcongr
      _ ≤ 2 ^ 6 * (6 * F₂ * C₂) * (birkhoffRadius a M₁ M₂ * ‖z‖ ^ 4) := by
          rw [mul_one]; gcongr
      _ = 2 ^ 6 * (6 * F₂ * C₂) * birkhoffRadius a M₁ M₂ * ‖z‖ ^ 4 := by ring
  rw [hXeq]
  calc ‖(symp.hamiltonianVectorField (fun y ↦ I₀ (lieTransform hχ2 y)) z +
          symp.hamiltonianVectorField (fun y ↦ I₁ (lieTransform hχ2 y)) z +
          symp.hamiltonianVectorField (fun y ↦ I₂ (lieTransform hχ2 y)) z) +
        (symp.hamiltonianVectorField I₃ z + symp.hamiltonianVectorField I₄ z)‖
      ≤ (‖symp.hamiltonianVectorField (fun y ↦ I₀ (lieTransform hχ2 y)) z‖ +
          ‖symp.hamiltonianVectorField (fun y ↦ I₁ (lieTransform hχ2 y)) z‖ +
          ‖symp.hamiltonianVectorField (fun y ↦ I₂ (lieTransform hχ2 y)) z‖) +
        (‖symp.hamiltonianVectorField I₃ z‖ + ‖symp.hamiltonianVectorField I₄ z‖) :=
        (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
          (add_le_add (norm_add_le _ _) le_rfl)) (norm_add_le _ _))
    _ ≤ (2 ^ 10 * (10 * M₁ * C₁ ^ 2) * ‖z‖ ^ 4 +
          2 ^ 10 * (20 * M₁ * C₁ ^ 2) * ‖z‖ ^ 4 +
          2 ^ 10 * (5 * M₂ * C₁) * ‖z‖ ^ 4) +
        (2 ^ 6 * (12 * F₂ * C₂) * birkhoffRadius a M₁ M₂ * ‖z‖ ^ 4 +
          2 ^ 6 * (6 * F₂ * C₂) * birkhoffRadius a M₁ M₂ * ‖z‖ ^ 4) :=
        add_le_add (add_le_add (add_le_add hXI0 hXI1) hXI2) (add_le_add hXI3 hXI4)
    _ ≤ birkhoffRemainderConst a M₁ M₂ * ‖z‖ ^ 4 := by
        rw [birkhoffRemainderConst]
        have heq : (2 ^ 10 * (10 * M₁ * C₁ ^ 2) * ‖z‖ ^ 4 +
              2 ^ 10 * (20 * M₁ * C₁ ^ 2) * ‖z‖ ^ 4 +
              2 ^ 10 * (5 * M₂ * C₁) * ‖z‖ ^ 4) +
            (2 ^ 6 * (12 * F₂ * C₂) * birkhoffRadius a M₁ M₂ * ‖z‖ ^ 4 +
              2 ^ 6 * (6 * F₂ * C₂) * birkhoffRadius a M₁ M₂ * ‖z‖ ^ 4) =
            (2 ^ 10 * (10 * M₁ * C₁ ^ 2 + 20 * M₁ * C₁ ^ 2 + 5 * M₂ * C₁) +
              2 ^ 6 * (18 * F₂ * C₂) * birkhoffRadius a M₁ M₂) * ‖z‖ ^ 4 := by ring
        rw [heq]
        have hr_nn : 0 ≤ birkhoffRadius a M₁ M₂ := (birkhoffRadius_pos a M₁ M₂).le
        have hpos : 0 ≤ 18 * F₂ * C₂ * birkhoffRadius a M₁ M₂ := by positivity
        have h67 : (2 : ℝ) ^ 6 * (18 * F₂ * C₂ * birkhoffRadius a M₁ M₂) ≤
            2 ^ 7 * (18 * F₂ * C₂ * birkhoffRadius a M₁ M₂) :=
          mul_le_mul_of_nonneg_right (by norm_num) hpos
        have hsum : 2 ^ 10 * (10 * M₁ * C₁ ^ 2 + 20 * M₁ * C₁ ^ 2 + 5 * M₂ * C₁) +
              2 ^ 6 * (18 * F₂ * C₂) * birkhoffRadius a M₁ M₂ ≤
            2 ^ 10 * (10 * M₁ * C₁ ^ 2 + 20 * M₁ * C₁ ^ 2 + 5 * M₂ * C₁) +
              2 ^ 7 * (18 * F₂ * C₂) * birkhoffRadius a M₁ M₂ := by linarith
        exact mul_le_mul_of_nonneg_right hsum (pow_nonneg (norm_nonneg z) 4)

/-- `reflectPhase`-equivariance and invariance of all Theorem 3.2 objects (`χ₁`, `Z`, `χ₂`, `𝒯`,
`𝒯⁻¹`, `R`) whenever `H₁` and `H₂` are `reflectPhase`-invariant. -/
theorem birkhoff_reflectPhase {N : ℕ} {s σ a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1 / 3)
    {H₁ H₂ : PhaseSpace N s σ → ℝ} (hH1 : IsHomogHamClass N s σ 1 H₁)
    (hH2 : IsHomogHamClass N s σ 2 H₂)
    (hInv1 : ∀ y, H₁ (reflectPhase N s σ y) = H₁ y)
    (hInv2 : ∀ y, H₂ (reflectPhase N s σ y) = H₂ y) (z : PhaseSpace N s σ) :
    birkhoffGen1 ha0 ha1 hH1 (reflectPhase N s σ z) = birkhoffGen1 ha0 ha1 hH1 z ∧
      birkhoffNormalForm ha0 ha1 H₂ hH1 (reflectPhase N s σ z) =
        birkhoffNormalForm ha0 ha1 H₂ hH1 z ∧
      birkhoffGen2 ha0 ha1 hH1 hH2 (reflectPhase N s σ z) =
        birkhoffGen2 ha0 ha1 hH1 hH2 z ∧
      birkhoffTransform ha0 ha1 hH1 hH2 (reflectPhase N s σ z) =
        reflectPhase N s σ (birkhoffTransform ha0 ha1 hH1 hH2 z) ∧
      birkhoffTransformInv ha0 ha1 hH1 hH2 (reflectPhase N s σ z) =
        reflectPhase N s σ (birkhoffTransformInv ha0 ha1 hH1 hH2 z) ∧
      birkhoffRemainder ha0 ha1 hH1 hH2 (reflectPhase N s σ z) =
        birkhoffRemainder ha0 ha1 hH1 hH2 z := by
  have hχ1 : ∀ y, birkhoffGen1 ha0 ha1 hH1 (reflectPhase N s σ y) = birkhoffGen1 ha0 ha1 hH1 y :=
    fun y ↦ homologSol1_reflectPhase ha0 ha1 hH1.neg (fun w ↦ by simp [hInv1 w]) y
  have hf2 : ∀ y, ((1 / 2 : ℝ) • (phaseSymplecticForm N s σ).poissonBracket H₁
      (birkhoffGen1 ha0 ha1 hH1) + H₂) (reflectPhase N s σ y) =
      ((1 / 2 : ℝ) • (phaseSymplecticForm N s σ).poissonBracket H₁
        (birkhoffGen1 ha0 ha1 hH1) + H₂) y := fun y ↦ by
    have hpb := poissonBracket_comp_linearSymplectomorphism (isSymplectomorphism_reflectPhase N s σ)
      (hH1.differentiable) ((birkhoffGen1_isHomog ha0 ha1 hH1).differentiable) y
    rw [show (fun w ↦ H₁ (reflectPhase N s σ w)) = H₁ from funext hInv1,
      show (fun w ↦ birkhoffGen1 ha0 ha1 hH1 (reflectPhase N s σ w)) =
        birkhoffGen1 ha0 ha1 hH1 from funext hχ1] at hpb
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hInv2 y]
    rw [← hpb]
  have hZ : ∀ y, birkhoffNormalForm ha0 ha1 H₂ hH1 (reflectPhase N s σ y) =
      birkhoffNormalForm ha0 ha1 H₂ hH1 y := fun y ↦
    normalFormProj2_reflectPhase hf2 y
  have hχ2 : ∀ y, birkhoffGen2 ha0 ha1 hH1 hH2 (reflectPhase N s σ y) =
      birkhoffGen2 ha0 ha1 hH1 hH2 y := fun y ↦ by
    have hneg : ∀ w, (-((1 / 2 : ℝ) • (phaseSymplecticForm N s σ).poissonBracket H₁
        (birkhoffGen1 ha0 ha1 hH1) + H₂)) (reflectPhase N s σ w) =
        (-((1 / 2 : ℝ) • (phaseSymplecticForm N s σ).poissonBracket H₁
          (birkhoffGen1 ha0 ha1 hH1) + H₂)) w := fun w ↦ by
      rw [Pi.neg_apply, Pi.neg_apply, hf2 w]
    exact homologSol2_reflectPhase ha0 ha1 _ hneg y
  have hT : ∀ y, birkhoffTransform ha0 ha1 hH1 hH2 (reflectPhase N s σ y) =
      reflectPhase N s σ (birkhoffTransform ha0 ha1 hH1 hH2 y) := fun y ↦ by
    rw [birkhoffTransform, birkhoffTransform,
      lieTransform_reflectPhase (birkhoffGen2_isHomog ha0 ha1 hH1 hH2) hχ2 y,
      lieTransform_reflectPhase (birkhoffGen1_isHomog ha0 ha1 hH1) hχ1 _]
  have hTi : ∀ y, birkhoffTransformInv ha0 ha1 hH1 hH2 (reflectPhase N s σ y) =
      reflectPhase N s σ (birkhoffTransformInv ha0 ha1 hH1 hH2 y) := fun y ↦ by
    rw [birkhoffTransformInv, birkhoffTransformInv,
      lieTransformInv_reflectPhase (birkhoffGen1_isHomog ha0 ha1 hH1) hχ1 y,
      lieTransformInv_reflectPhase (birkhoffGen2_isHomog ha0 ha1 hH1 hH2) hχ2 _]
  have hR : birkhoffRemainder ha0 ha1 hH1 hH2 (reflectPhase N s σ z) =
      birkhoffRemainder ha0 ha1 hH1 hH2 z := by
    simp only [birkhoffRemainder, hT z, hamH0Rescaled_reflectPhase, hInv1, hInv2, hZ z]
  exact ⟨hχ1 z, hZ z, hχ2 z, hT z, hTi z, hR⟩

/-- **Theorem 3.2 (`\label{abnf}`, Abstract Birkhoff Normal Form)**:
For `0 ≤ a < 1 / 3` and `H₁ ∈ H^1_{s,σ}`, `H₂ ∈ H^2_{s,σ}`, the two-step Lie transform
`𝒯 = birkhoffTransform ha0 ha1 hH1 hH2` is a smooth canonical transformation on the
`N, s, σ`-independent ball `Metric.ball 0 (birkhoffRadius a M₁ M₂)` satisfying
`(H₀ + H₁ + H₂) ∘ 𝒯 = H₀ + Z + R` with `IsInNormalForm Z` and `N, s, σ`-independent remainder,
normal-form, shift, and second-order approximation bounds. -/
theorem birkhoff_normal_form {N : ℕ} {s σ a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1 / 3)
    {H₁ H₂ : PhaseSpace N s σ → ℝ} (hH1 : IsHomogHamClass N s σ 1 H₁)
    (hH2 : IsHomogHamClass N s σ 2 H₂) :
    0 < birkhoffRadius a (hamVecNorm N s σ H₁) (hamVecNorm N s σ H₂) ∧
      IsHomogHamClass N s σ 2 (birkhoffNormalForm ha0 ha1 H₂ hH1) ∧
      IsInNormalForm (birkhoffNormalForm ha0 ha1 H₂ hH1) ∧
      ContDiff ℝ ∞ (birkhoffTransform ha0 ha1 hH1 hH2) ∧
      ContDiff ℝ ∞ (birkhoffTransformInv ha0 ha1 hH1 hH2) ∧
      (∀ z : PhaseSpace N s σ,
        birkhoffTransformInv ha0 ha1 hH1 hH2 (birkhoffTransform ha0 ha1 hH1 hH2 z) = z ∧
        birkhoffTransform ha0 ha1 hH1 hH2 (birkhoffTransformInv ha0 ha1 hH1 hH2 z) = z ∧
        (∀ u v : PhaseSpace N s σ,
          phaseSymplecticForm N s σ
            (fderiv ℝ (birkhoffTransform ha0 ha1 hH1 hH2) z u)
            (fderiv ℝ (birkhoffTransform ha0 ha1 hH1 hH2) z v) =
          phaseSymplecticForm N s σ u v) ∧
        (hamH0Rescaled N s σ a ha0 (birkhoffTransform ha0 ha1 hH1 hH2 z) +
            H₁ (birkhoffTransform ha0 ha1 hH1 hH2 z) +
            H₂ (birkhoffTransform ha0 ha1 hH1 hH2 z)) =
          hamH0Rescaled N s σ a ha0 z + birkhoffNormalForm ha0 ha1 H₂ hH1 z +
            birkhoffRemainder ha0 ha1 hH1 hH2 z) ∧
      (∀ z ∈ Metric.ball 0 (birkhoffRadius a (hamVecNorm N s σ H₁) (hamVecNorm N s σ H₂)),
        ‖(phaseSymplecticForm N s σ).hamiltonianVectorField
            (birkhoffRemainder ha0 ha1 hH1 hH2) z‖ ≤
          birkhoffRemainderConst a (hamVecNorm N s σ H₁) (hamVecNorm N s σ H₂) * ‖z‖ ^ 4 ∧
        ‖(phaseSymplecticForm N s σ).hamiltonianVectorField
            (birkhoffNormalForm ha0 ha1 H₂ hH1) z‖ ≤
          birkhoffNormalFormConst a (hamVecNorm N s σ H₁) (hamVecNorm N s σ H₂) * ‖z‖ ^ 3 ∧
        ‖z - birkhoffTransform ha0 ha1 hH1 hH2 z‖ ≤
          birkhoffShiftConst a (hamVecNorm N s σ H₁) (hamVecNorm N s σ H₂) * ‖z‖ ^ 2 ∧
        ‖birkhoffTransform ha0 ha1 hH1 hH2 z -
            (z + (phaseSymplecticForm N s σ).hamiltonianVectorField
              (birkhoffGen1 ha0 ha1 hH1) z)‖ ≤
          birkhoffApproxConst a (hamVecNorm N s σ H₁) (hamVecNorm N s σ H₂) * ‖z‖ ^ 3) := by
  obtain ⟨hZ_cl, hZ_nf, hZ_norm⟩ := birkhoff_normal_form_isInNormalForm ha0 ha1 hH1 hH2
  have hT_cd := (birkhoff_transform_symplectic_and_inverse ha0 ha1 hH1 hH2 0).1
  have hTi_cd := (birkhoff_transform_symplectic_and_inverse ha0 ha1 hH1 hH2 0).2.1
  refine ⟨birkhoffRadius_pos a _ _, hZ_cl, hZ_nf, hT_cd, hTi_cd, fun z ↦ ?_, fun z hz ↦ ?_⟩
  · obtain ⟨-, -, hL, hR, hSym⟩ := birkhoff_transform_symplectic_and_inverse ha0 ha1 hH1 hH2 z
    exact ⟨hL, hR, hSym, birkhoff_transform_identity ha0 ha1 hH1 hH2 z⟩
  · obtain ⟨hS, hA⟩ := birkhoff_transform_close_bounds ha0 ha1 hH1 hH2 hz
    have hZ_pt : ‖(phaseSymplecticForm N s σ).hamiltonianVectorField
          (birkhoffNormalForm ha0 ha1 H₂ hH1) z‖ ≤
        birkhoffNormalFormConst a (hamVecNorm N s σ H₁) (hamVecNorm N s σ H₂) * ‖z‖ ^ 3 :=
      (hZ_cl.norm_hamiltonianVectorField_le z).trans (by gcongr)
    exact ⟨birkhoff_remainder_bound ha0 ha1 hH1 hH2 hz, hZ_pt, hS, hA⟩

end AbstractBirkhoffNormalForm

end Papers.arxiv_0802_2211
