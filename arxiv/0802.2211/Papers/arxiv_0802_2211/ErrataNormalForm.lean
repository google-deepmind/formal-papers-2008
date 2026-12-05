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

public import Papers.arxiv_0802_2211.SpectralOptimality

import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Closed-Form Degree-`3` Homological Generator and Mode-`1` Evaluation

This module constructs the explicit closed-form degree-`3` homological generator `chi1SkewExplicit`
across `0 ≤ a < 1 / 3`, proves `kgGen1Skew = chi1SkewExplicit a α` and
`chi10Skew = chi1SkewExplicit 0 α`, evaluates the mode-`m` Hamiltonian vector field on single-mode
(`k = 1`) states, proves the `1 / m³` lower bound on the triad sum `S_{m,1,1}`, and establishes
ODE uniqueness `unique_hamTotal_traj` for `hamTotal`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped Real NNReal RealInnerProductSpace ContDiff

namespace Papers.arxiv_0802_2211

section ClosedFormHomologicalChi1

private noncomputable def fstCLM (N : ℕ) (s σ : ℝ) (k : LatticeIdx N) :
    PhaseSpace N s σ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap ⟨⟨fun z ↦ z.1.coeff k, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩

private noncomputable def sndCLM (N : ℕ) (s σ : ℝ) (k : LatticeIdx N) :
    PhaseSpace N s σ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap ⟨⟨fun z ↦ z.2.coeff k, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩

@[simp] private lemma fstCLM_apply (N : ℕ) (s σ : ℝ) (k : LatticeIdx N) (z : PhaseSpace N s σ) :
    fstCLM N s σ k z = z.1.coeff k := rfl

@[simp] private lemma sndCLM_apply (N : ℕ) (s σ : ℝ) (k : LatticeIdx N) (z : PhaseSpace N s σ) :
    sndCLM N s σ k z = z.2.coeff k := rfl

private noncomputable def singleFst (N : ℕ) (s σ : ℝ) (m : LatticeIdx N) : PhaseSpace N s σ :=
  ⟨⟨fun k ↦ if k = m then 1 else 0⟩, 0⟩

private noncomputable def singleSnd (N : ℕ) (s σ : ℝ) (m : LatticeIdx N) : PhaseSpace N s σ :=
  ⟨0, ⟨fun k ↦ if k = m then 1 else 0⟩⟩

private lemma fstCLM_singleFst (N : ℕ) (s σ : ℝ) (k m : LatticeIdx N) :
    fstCLM N s σ k (singleFst N s σ m) = if k = m then 1 else 0 := rfl

private lemma sndCLM_singleFst (N : ℕ) (s σ : ℝ) (k m : LatticeIdx N) :
    sndCLM N s σ k (singleFst N s σ m) = 0 := rfl

private lemma fstCLM_singleSnd (N : ℕ) (s σ : ℝ) (k m : LatticeIdx N) :
    fstCLM N s σ k (singleSnd N s σ m) = 0 := rfl

private lemma sndCLM_singleSnd (N : ℕ) (s σ : ℝ) (k m : LatticeIdx N) :
    sndCLM N s σ k (singleSnd N s σ m) = if k = m then 1 else 0 := rfl

private lemma modeFreq_lt_two {N : ℕ} {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1 / 3) (k : ℤ) :
    modeFreq N a k < 2 := by
  have h1 := modeFreq_le_sqrt N ha0 k
  have h2 : Real.sqrt (1 + 4 * a) < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    linarith
  exact h1.trans_lt h2

private lemma triadFreq_pos {N : ℕ} {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1 / 3)
    (k₁ k₂ k₃ : LatticeIdx N) :
    0 < modeFreq N a k₁.1 + modeFreq N a k₂.1 + modeFreq N a k₃.1 ∧
    0 < modeFreq N a k₁.1 + modeFreq N a k₂.1 - modeFreq N a k₃.1 ∧
    0 < modeFreq N a k₁.1 - modeFreq N a k₂.1 + modeFreq N a k₃.1 ∧
    0 < -modeFreq N a k₁.1 + modeFreq N a k₂.1 + modeFreq N a k₃.1 := by
  have h1a := one_le_modeFreq N ha0 k₁.1
  have h2a := one_le_modeFreq N ha0 k₂.1
  have h3a := one_le_modeFreq N ha0 k₃.1
  have h1b := modeFreq_lt_two (N := N) ha0 ha1 k₁.1
  have h2b := modeFreq_lt_two (N := N) ha0 ha1 k₂.1
  have h3b := modeFreq_lt_two (N := N) ha0 ha1 k₃.1
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private noncomputable def triadC1 (ω₁ ω₂ ω₃ : ℝ) : ℝ :=
  (-(ω₁ + ω₂ + ω₃)⁻¹ + (ω₁ + ω₂ - ω₃)⁻¹ + (ω₁ - ω₂ + ω₃)⁻¹ + (-ω₁ + ω₂ + ω₃)⁻¹) / 4

private noncomputable def triadC2 (ω₁ ω₂ ω₃ : ℝ) : ℝ :=
  ((ω₁ + ω₂ + ω₃)⁻¹ + (ω₁ + ω₂ - ω₃)⁻¹ + (ω₁ - ω₂ + ω₃)⁻¹ - (-ω₁ + ω₂ + ω₃)⁻¹) / 4

private noncomputable def triadC3 (ω₁ ω₂ ω₃ : ℝ) : ℝ :=
  ((ω₁ + ω₂ + ω₃)⁻¹ + (ω₁ + ω₂ - ω₃)⁻¹ - (ω₁ - ω₂ + ω₃)⁻¹ + (-ω₁ + ω₂ + ω₃)⁻¹) / 4

private noncomputable def triadC4 (ω₁ ω₂ ω₃ : ℝ) : ℝ :=
  ((ω₁ + ω₂ + ω₃)⁻¹ - (ω₁ + ω₂ - ω₃)⁻¹ + (ω₁ - ω₂ + ω₃)⁻¹ + (-ω₁ + ω₂ + ω₃)⁻¹) / 4

private noncomputable def triadSiteCoeff (N : ℕ) (a α : ℝ)
    (k₁ k₂ k₃ : LatticeIdx N) : ℝ :=
  if 1 ≤ k₁.1 ∧ 1 ≤ k₂.1 ∧ 1 ≤ k₃.1 then
    (α / 3) * (∑ j : LatticeIdx N,
      stepSeq j.1 * fourierBasisPBC N k₁ j * fourierBasisPBC N k₂ j * fourierBasisPBC N k₃ j) /
      Real.sqrt (modeFreq N a k₁.1 * modeFreq N a k₂.1 * modeFreq N a k₃.1)
  else 0

private lemma triadSiteCoeff_comm12 (N : ℕ) (a α : ℝ) (k₁ k₂ k₃ : LatticeIdx N) :
    triadSiteCoeff N a α k₁ k₂ k₃ = triadSiteCoeff N a α k₂ k₁ k₃ := by
  dsimp only [triadSiteCoeff]
  by_cases h1 : 1 ≤ k₁.1 ∧ 1 ≤ k₂.1 ∧ 1 ≤ k₃.1
  · have h2 : 1 ≤ k₂.1 ∧ 1 ≤ k₁.1 ∧ 1 ≤ k₃.1 := ⟨h1.2.1, h1.1, h1.2.2⟩
    rw [ite_eq_left h1, ite_eq_left h2]
    congr 1
    · congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
    · rw [mul_comm (modeFreq N a k₁.1) (modeFreq N a k₂.1)]
  · have h2 : ¬ (1 ≤ k₂.1 ∧ 1 ≤ k₁.1 ∧ 1 ≤ k₃.1) := fun h ↦ h1 ⟨h.2.1, h.1, h.2.2⟩
    rw [ite_eq_right h1, ite_eq_right h2]

private lemma triadSiteCoeff_comm23 (N : ℕ) (a α : ℝ) (k₁ k₂ k₃ : LatticeIdx N) :
    triadSiteCoeff N a α k₁ k₂ k₃ = triadSiteCoeff N a α k₁ k₃ k₂ := by
  dsimp only [triadSiteCoeff]
  by_cases h1 : 1 ≤ k₁.1 ∧ 1 ≤ k₂.1 ∧ 1 ≤ k₃.1
  · have h2 : 1 ≤ k₁.1 ∧ 1 ≤ k₃.1 ∧ 1 ≤ k₂.1 := ⟨h1.1, h1.2.2, h1.2.1⟩
    rw [ite_eq_left h1, ite_eq_left h2]
    congr 1
    · congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
    · rw [mul_assoc, mul_comm (modeFreq N a k₂.1) (modeFreq N a k₃.1), ← mul_assoc]
  · have h2 : ¬ (1 ≤ k₁.1 ∧ 1 ≤ k₃.1 ∧ 1 ≤ k₂.1) := fun h ↦ h1 ⟨h.1, h.2.2, h.2.1⟩
    rw [ite_eq_right h1, ite_eq_right h2]

private noncomputable def triadPoly {N : ℕ} {s σ : ℝ} (ω₁ ω₂ ω₃ : ℝ)
    (k₁ k₂ k₃ : LatticeIdx N) (z : PhaseSpace N s σ) : ℝ :=
  triadC1 ω₁ ω₂ ω₃ * (z.1.coeff k₁ * z.1.coeff k₂ * z.1.coeff k₃) +
  triadC2 ω₁ ω₂ ω₃ * (z.1.coeff k₁ * z.2.coeff k₂ * z.2.coeff k₃) +
  triadC3 ω₁ ω₂ ω₃ * (z.2.coeff k₁ * z.1.coeff k₂ * z.2.coeff k₃) +
  triadC4 ω₁ ω₂ ω₃ * (z.2.coeff k₁ * z.2.coeff k₂ * z.1.coeff k₃)

/-- Closed-form degree-`3` homological generator solving `{H₀, χ₁} = -H₁^{res}` in real
rescaled Fourier coordinates across `0 ≤ a < 1 / 3`. -/
noncomputable def chi1SkewExplicit {N : ℕ} {s σ : ℝ} (a α : ℝ)
    (z : PhaseSpace N s σ) : ℝ :=
  -∑ k₁ : LatticeIdx N, ∑ k₂ : LatticeIdx N, ∑ k₃ : LatticeIdx N,
    triadSiteCoeff N a α k₁ k₂ k₃ *
      triadPoly (modeFreq N a k₁.1) (modeFreq N a k₂.1) (modeFreq N a k₃.1) k₁ k₂ k₃ z

private lemma isHomogHamClass_sum {N : ℕ} {s σ : ℝ} {r : ℕ} {ι : Type*}
    (u : Finset ι) (f : ι → PhaseSpace N s σ → ℝ)
    (hf : ∀ i ∈ u, IsHomogHamClass N s σ r (f i)) :
    IsHomogHamClass N s σ r (fun z ↦ ∑ i ∈ u, f i z) := by
  classical
  induction u using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact isHomogHamClass_zero N s σ r
  | @insert a s' ha ih =>
    have ha' := hf a (Finset.mem_insert_self a s')
    have hs' := ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    convert ha'.add hs' using 1
    ext z; simp [Finset.sum_insert ha]

private lemma isHomogHamClass_tripleCLM (N : ℕ) (s σ : ℝ)
    (L₁ L₂ L₃ : PhaseSpace N s σ →L[ℝ] ℝ) :
    IsHomogHamClass N s σ 1 (fun z ↦ L₁ z * L₂ z * L₃ z) := by
  let mul3 : ContinuousMultilinearMap ℝ (fun _ : Fin 3 ↦ ℝ) ℝ :=
    ContinuousMultilinearMap.mkPiRing ℝ (Fin 3) (1 : ℝ)
  let M : ContinuousMultilinearMap ℝ (fun _ : Fin 3 ↦ PhaseSpace N s σ) ℝ :=
    mul3.compContinuousLinearMap ![L₁, L₂, L₃]
  refine IsHomogHamClass.of_continuousMultilinear M fun z ↦ ?_
  simp only [M, mul3, ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.mkPiRing_apply, Fin.prod_univ_three, smul_eq_mul]
  have h0 : (![L₁, L₂, L₃] : Fin 3 → _) 0 = L₁ := rfl
  have h1 : (![L₁, L₂, L₃] : Fin 3 → _) 1 = L₂ := rfl
  have h2 : (![L₁, L₂, L₃] : Fin 3 → _) 2 = L₃ := rfl
  rw [h0, h1, h2]; ring

private lemma isHomogHamClass_triadPoly (N : ℕ) (s σ : ℝ) (ω₁ ω₂ ω₃ : ℝ)
    (k₁ k₂ k₃ : LatticeIdx N) :
    IsHomogHamClass N s σ 1 (triadPoly (N := N) (s := s) (σ := σ) ω₁ ω₂ ω₃ k₁ k₂ k₃) := by
  have h1 := (isHomogHamClass_tripleCLM N s σ
    (fstCLM N s σ k₁) (fstCLM N s σ k₂) (fstCLM N s σ k₃)).const_mul (triadC1 ω₁ ω₂ ω₃)
  have h2 := (isHomogHamClass_tripleCLM N s σ
    (fstCLM N s σ k₁) (sndCLM N s σ k₂) (sndCLM N s σ k₃)).const_mul (triadC2 ω₁ ω₂ ω₃)
  have h3 := (isHomogHamClass_tripleCLM N s σ
    (sndCLM N s σ k₁) (fstCLM N s σ k₂) (sndCLM N s σ k₃)).const_mul (triadC3 ω₁ ω₂ ω₃)
  have h4 := (isHomogHamClass_tripleCLM N s σ
    (sndCLM N s σ k₁) (sndCLM N s σ k₂) (fstCLM N s σ k₃)).const_mul (triadC4 ω₁ ω₂ ω₃)
  convert ((h1.add h2).add h3).add h4 using 1
  ext z; simp only [triadPoly, Pi.add_apply, fstCLM_apply, sndCLM_apply]

private lemma isHomogHamClass_chi1SkewExplicit (N : ℕ) (s σ a α : ℝ) :
    IsHomogHamClass N s σ 1 (chi1SkewExplicit (N := N) (s := s) (σ := σ) a α) := by
  have hsum : IsHomogHamClass N s σ 1 (fun z : PhaseSpace N s σ ↦
      ∑ k₁ : LatticeIdx N, ∑ k₂ : LatticeIdx N, ∑ k₃ : LatticeIdx N,
        triadSiteCoeff N a α k₁ k₂ k₃ *
          triadPoly (modeFreq N a k₁.1) (modeFreq N a k₂.1) (modeFreq N a k₃.1) k₁ k₂ k₃ z) := by
    refine isHomogHamClass_sum Finset.univ _ fun k₁ _ ↦
      isHomogHamClass_sum Finset.univ _ fun k₂ _ ↦
      isHomogHamClass_sum Finset.univ _ fun k₃ _ ↦ ?_
    exact (isHomogHamClass_triadPoly N s σ
      (modeFreq N a k₁.1) (modeFreq N a k₂.1) (modeFreq N a k₃.1) k₁ k₂ k₃).const_mul _
  have hfun : chi1SkewExplicit (N := N) (s := s) (σ := σ) a α =
      -(fun z : PhaseSpace N s σ ↦
        ∑ k₁ : LatticeIdx N, ∑ k₂ : LatticeIdx N, ∑ k₃ : LatticeIdx N,
          triadSiteCoeff N a α k₁ k₂ k₃ *
            triadPoly (modeFreq N a k₁.1) (modeFreq N a k₂.1) (modeFreq N a k₃.1) k₁ k₂ k₃ z) :=
    rfl
  rw [hfun]
  exact hsum.neg

private lemma hasFDerivAt_tripleCLM {N : ℕ} {s σ : ℝ}
    (L₁ L₂ L₃ : PhaseSpace N s σ →L[ℝ] ℝ) (z : PhaseSpace N s σ) :
    HasFDerivAt (fun y ↦ L₁ y * L₂ y * L₃ y)
      (((L₂ z * L₃ z) • L₁) + ((L₁ z * L₃ z) • L₂) + ((L₁ z * L₂ z) • L₃)) z := by
  have h12 := (L₁.hasFDerivAt (x := z)).mul (L₂.hasFDerivAt (x := z))
  have h123 := h12.mul (L₃.hasFDerivAt (x := z))
  convert h123 using 1
  ext v
  simp only [add_apply, smul_apply, Pi.mul_apply, smul_eq_mul]
  ring

private lemma hasFDerivAt_triadPoly {N : ℕ} {s σ : ℝ} (ω₁ ω₂ ω₃ : ℝ)
    (k₁ k₂ k₃ : LatticeIdx N) (z : PhaseSpace N s σ) :
    HasFDerivAt (triadPoly (N := N) (s := s) (σ := σ) ω₁ ω₂ ω₃ k₁ k₂ k₃)
      (triadC1 ω₁ ω₂ ω₃ •
          (((z.1.coeff k₂ * z.1.coeff k₃) • fstCLM N s σ k₁) +
           ((z.1.coeff k₁ * z.1.coeff k₃) • fstCLM N s σ k₂) +
           ((z.1.coeff k₁ * z.1.coeff k₂) • fstCLM N s σ k₃)) +
       triadC2 ω₁ ω₂ ω₃ •
          (((z.2.coeff k₂ * z.2.coeff k₃) • fstCLM N s σ k₁) +
           ((z.1.coeff k₁ * z.2.coeff k₃) • sndCLM N s σ k₂) +
           ((z.1.coeff k₁ * z.2.coeff k₂) • sndCLM N s σ k₃)) +
       triadC3 ω₁ ω₂ ω₃ •
          (((z.1.coeff k₂ * z.2.coeff k₃) • sndCLM N s σ k₁) +
           ((z.2.coeff k₁ * z.2.coeff k₃) • fstCLM N s σ k₂) +
           ((z.2.coeff k₁ * z.1.coeff k₂) • sndCLM N s σ k₃)) +
       triadC4 ω₁ ω₂ ω₃ •
          (((z.2.coeff k₂ * z.1.coeff k₃) • sndCLM N s σ k₁) +
           ((z.2.coeff k₁ * z.1.coeff k₃) • sndCLM N s σ k₂) +
           ((z.2.coeff k₁ * z.2.coeff k₂) • fstCLM N s σ k₃))) z := by
  have h1 := (hasFDerivAt_tripleCLM (fstCLM N s σ k₁) (fstCLM N s σ k₂)
    (fstCLM N s σ k₃) z).const_mul
    (triadC1 ω₁ ω₂ ω₃)
  have h2 := (hasFDerivAt_tripleCLM (fstCLM N s σ k₁) (sndCLM N s σ k₂)
    (sndCLM N s σ k₃) z).const_mul
    (triadC2 ω₁ ω₂ ω₃)
  have h3 := (hasFDerivAt_tripleCLM (sndCLM N s σ k₁) (fstCLM N s σ k₂)
    (sndCLM N s σ k₃) z).const_mul
    (triadC3 ω₁ ω₂ ω₃)
  have h4 := (hasFDerivAt_tripleCLM (sndCLM N s σ k₁) (sndCLM N s σ k₂)
    (fstCLM N s σ k₃) z).const_mul
    (triadC4 ω₁ ω₂ ω₃)
  exact ((h1.add h2).add h3).add h4

private lemma poissonBracket_hamH0Rescaled_triadPoly {N : ℕ} {s σ a : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a < 1 / 3) (k₁ k₂ k₃ : LatticeIdx N) (z : PhaseSpace N s σ) :
    (phaseSymplecticForm N s σ).poissonBracket (hamH0Rescaled N s σ a ha0)
        (triadPoly (modeFreq N a k₁.1) (modeFreq N a k₂.1) (modeFreq N a k₃.1) k₁ k₂ k₃) z =
      z.2.coeff k₁ * z.2.coeff k₂ * z.2.coeff k₃ := by
  set ω₁ := modeFreq N a k₁.1
  set ω₂ := modeFreq N a k₂.1
  set ω₃ := modeFreq N a k₃.1
  obtain ⟨hd0, hd1, hd2, hd3⟩ := triadFreq_pos ha0 ha1 k₁ k₂ k₃
  have hd0' : ω₁ + ω₂ + ω₃ ≠ 0 := hd0.ne'
  have hd1' : ω₁ + ω₂ - ω₃ ≠ 0 := hd1.ne'
  have hd2' : ω₁ - ω₂ + ω₃ ≠ 0 := hd2.ne'
  have hd3' : -ω₁ + ω₂ + ω₃ ≠ 0 := hd3.ne'
  have hX0 := hamiltonianVectorField_hamH0Rescaled N s σ a ha0 z
  rw [(phaseSymplecticForm N s σ).poissonBracket_eq_neg_fderiv, hX0,
    (hasFDerivAt_triadPoly ω₁ ω₂ ω₃ k₁ k₂ k₃ z).fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, fstCLM_apply, sndCLM_apply]
  change -(triadC1 ω₁ ω₂ ω₃ *
      ((z.1.coeff k₂ * z.1.coeff k₃) * (-ω₁ * z.2.coeff k₁) +
       (z.1.coeff k₁ * z.1.coeff k₃) * (-ω₂ * z.2.coeff k₂) +
       (z.1.coeff k₁ * z.1.coeff k₂) * (-ω₃ * z.2.coeff k₃)) +
    triadC2 ω₁ ω₂ ω₃ *
      ((z.2.coeff k₂ * z.2.coeff k₃) * (-ω₁ * z.2.coeff k₁) +
       (z.1.coeff k₁ * z.2.coeff k₃) * (ω₂ * z.1.coeff k₂) +
       (z.1.coeff k₁ * z.2.coeff k₂) * (ω₃ * z.1.coeff k₃)) +
    triadC3 ω₁ ω₂ ω₃ *
      ((z.1.coeff k₂ * z.2.coeff k₃) * (ω₁ * z.1.coeff k₁) +
       (z.2.coeff k₁ * z.2.coeff k₃) * (-ω₂ * z.2.coeff k₂) +
       (z.2.coeff k₁ * z.1.coeff k₂) * (ω₃ * z.1.coeff k₃)) +
    triadC4 ω₁ ω₂ ω₃ *
      ((z.2.coeff k₂ * z.1.coeff k₃) * (ω₁ * z.1.coeff k₁) +
       (z.2.coeff k₁ * z.1.coeff k₃) * (ω₂ * z.1.coeff k₂) +
       (z.2.coeff k₁ * z.2.coeff k₂) * (-ω₃ * z.2.coeff k₃))) =
    z.2.coeff k₁ * z.2.coeff k₂ * z.2.coeff k₃
  dsimp only [triadC1, triadC2, triadC3, triadC4]
  rw [inv_eq_one_div, inv_eq_one_div, inv_eq_one_div, inv_eq_one_div]
  field_simp [hd0', hd1', hd2', hd3']
  ring

private lemma hamH1Skew_fromRescaledFourier_eq_sum {N : ℕ} {s σ a : ℝ} (ha0 : 0 ≤ a)
    (α : ℝ) (z : PhaseSpace N s σ) :
    hamH1Skew α (fromRescaledFourier N s σ a ha0 z) =
      ∑ k₁ : LatticeIdx N, ∑ k₂ : LatticeIdx N, ∑ k₃ : LatticeIdx N,
        triadSiteCoeff N a α k₁ k₂ k₃ * (z.2.coeff k₁ * z.2.coeff k₂ * z.2.coeff k₃) := by
  rw [hamH1Skew_def, hamH1_def]
  have hq : ∀ j : LatticeIdx N,
      toSiteSeq (skewProj N s σ (fromRescaledFourier N s σ a ha0 z)).2 j =
        ∑ k : LatticeIdx N, (if 1 ≤ k.1 then z.2.coeff k / Real.sqrt (modeFreq N a k.1) else 0) *
          fourierBasisPBC N k j := fun j ↦ by
    rw [toSiteSeq_def]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [skewProj_snd_coeff, fromRescaledFourier_snd_coeff]
  simp_rw [hq, pow_three, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k₃ _ ↦ ?_
  simp only [triadSiteCoeff]
  have h1 : 0 < modeFreq N a k₁.1 := modeFreq_pos N ha0 k₁.1
  have h2 : 0 < modeFreq N a k₂.1 := modeFreq_pos N ha0 k₂.1
  have h3 : 0 < modeFreq N a k₃.1 := modeFreq_pos N ha0 k₃.1
  have hsq : Real.sqrt (modeFreq N a k₁.1 * modeFreq N a k₂.1 * modeFreq N a k₃.1) =
      Real.sqrt (modeFreq N a k₁.1) * Real.sqrt (modeFreq N a k₂.1) *
        Real.sqrt (modeFreq N a k₃.1) := by
    rw [Real.sqrt_mul (mul_pos h1 h2).le, Real.sqrt_mul h1.le]
  by_cases hk : 1 ≤ k₁.1 ∧ 1 ≤ k₂.1 ∧ 1 ≤ k₃.1
  · simp only [hk.1, hk.2.1, hk.2.2, and_self, ↓reduceIte, hsq, Finset.mul_sum, Finset.sum_mul,
      Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  · simp only [hk, ↓reduceIte, zero_mul]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rcases not_and_or.1 hk with h1' | h23
    · simp [h1']
    · rcases not_and_or.1 h23 with h2' | h3'
      · simp [h2']
      · simp [h3']

/-- `kgGen1Skew` equals the explicit closed-form polynomial `chi1SkewExplicit` across
`0 ≤ a < 1 / 3`. -/
lemma kgGen1Skew_eq_chi1SkewExplicit {N : ℕ} {s σ a : ℝ} (ha0 : 0 ≤ a)
    (ha1 : a < 1 / 3) (α : ℝ) :
    kgGen1Skew (N := N) (s := s) (σ := σ) ha0 ha1 α =
      chi1SkewExplicit (N := N) (s := s) (σ := σ) a α := by
  symm
  rw [kgGen1Skew_def, birkhoffGen1_def]
  refine eq_homologSol1_of_poissonBracket_eq ha0 ha1 (isHomog_hamH1ResSkew N s σ a ha0 α).neg
    (isHomogHamClass_chi1SkewExplicit N s σ a α) fun z ↦ ?_
  have hdiff : ∀ k₁ k₂ k₃ : LatticeIdx N, DifferentiableAt ℝ
      (fun y : PhaseSpace N s σ ↦ triadSiteCoeff N a α k₁ k₂ k₃ *
        triadPoly (modeFreq N a k₁.1) (modeFreq N a k₂.1) (modeFreq N a k₃.1) k₁ k₂ k₃ y) z :=
    fun k₁ k₂ k₃ ↦
      ((isHomogHamClass_triadPoly N s σ
        (modeFreq N a k₁.1) (modeFreq N a k₂.1) (modeFreq N a k₃.1) k₁ k₂ k₃).const_mul
        (triadSiteCoeff N a α k₁ k₂ k₃)).differentiable z
  have hfun : chi1SkewExplicit (N := N) (s := s) (σ := σ) a α =
      -(fun y : PhaseSpace N s σ ↦
        ∑ k₁ : LatticeIdx N, ∑ k₂ : LatticeIdx N, ∑ k₃ : LatticeIdx N,
          triadSiteCoeff N a α k₁ k₂ k₃ *
            triadPoly (modeFreq N a k₁.1) (modeFreq N a k₂.1) (modeFreq N a k₃.1) k₁ k₂ k₃ y) :=
    rfl
  rw [hfun, (phaseSymplecticForm N s σ).poissonBracket_neg_right,
    Pi.neg_apply, hamH1ResSkew_def ha0 α z, hamH1Skew_fromRescaledFourier_eq_sum ha0 α z]
  congr 1
  rw [(phaseSymplecticForm N s σ).poissonBracket_fun_sum_right _ fun k₁ _ ↦
    DifferentiableAt.fun_sum fun k₂ _ ↦ DifferentiableAt.fun_sum fun k₃ _ ↦ hdiff k₁ k₂ k₃]
  refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
  rw [(phaseSymplecticForm N s σ).poissonBracket_fun_sum_right _ fun k₂ _ ↦
    DifferentiableAt.fun_sum fun k₃ _ ↦ hdiff k₁ k₂ k₃]
  refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
  rw [(phaseSymplecticForm N s σ).poissonBracket_fun_sum_right _ fun k₃ _ ↦ hdiff k₁ k₂ k₃]
  refine Finset.sum_congr rfl fun k₃ _ ↦ ?_
  rw [(phaseSymplecticForm N s σ).poissonBracket_const_mul_right,
    poissonBracket_hamH0Rescaled_triadPoly ha0 ha1 k₁ k₂ k₃ z]

/-- `chi10Skew` equals `chi1SkewExplicit 0 α`. -/
lemma chi10Skew_eq_chi1SkewExplicit {N : ℕ} {s σ : ℝ} (α : ℝ) :
    chi10Skew (N := N) (s := s) (σ := σ) α =
      chi1SkewExplicit (N := N) (s := s) (σ := σ) 0 α := by
  have ha0 : (0 : ℝ) ≤ 0 := le_rfl
  have ha1 : (0 : ℝ) < 1 / 3 := by norm_num
  have hω0 : ∀ k : ℤ, modeFreq N 0 k = 1 := fun k ↦ by simp [modeFreq_def]
  have h1 : chi10Skew (N := N) (s := s) (σ := σ) α =
      kgGen1Skew (N := N) (s := s) (σ := σ) ha0 ha1 α := by
    rw [kgGen1Skew_def, birkhoffGen1_def]
    refine eq_homologSol1_of_poissonBracket_eq ha0 ha1 (isHomog_hamH1ResSkew N s σ 0 ha0 α).neg
      (isHomogHamClass_chi10Skew N s σ α) fun z ↦ ?_
    have hH0 : hamH0Rescaled N s σ 0 ha0 = hamH00 := by
      ext y; rw [hamH0Rescaled_eq_sum_coeff, hamH00_eq_sum_coeff]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hω0]; ring
    have hfr0 : fromRescaledFourier N s σ 0 ha0 z = z := by
      ext k <;> simp [hω0]
    have hH1 : hamH1ResSkew (N := N) (s := s) (σ := σ) ha0 α z = hamH1Skew α z := by
      rw [hamH1ResSkew_def, hfr0]
    rw [hH0, Pi.neg_apply, hH1, poissonBracket_hamH00_chi10Skew]
  exact h1.trans (kgGen1Skew_eq_chi1SkewExplicit ha0 ha1 α)

end ClosedFormHomologicalChi1

section Mode1Evaluation

private lemma fderiv_triadPoly_mode1_off {N : ℕ} {s σ : ℝ} (ω₁ ω₂ ω₃ : ℝ)
    {k₁ k₂ k₃ k_1 m : LatticeIdx N} (_hm_ne : m ≠ k_1)
    (hnot : ¬ ((k₁ = m ∧ k₂ = k_1 ∧ k₃ = k_1) ∨ (k₁ = k_1 ∧ k₂ = m ∧ k₃ = k_1) ∨
      (k₁ = k_1 ∧ k₂ = k_1 ∧ k₃ = m)))
    {z : PhaseSpace N s σ}
    (hz : ∀ r : LatticeIdx N, r ≠ k_1 → z.1.coeff r = 0 ∧ z.2.coeff r = 0) :
    fderiv ℝ (triadPoly (N := N) (s := s) (σ := σ) ω₁ ω₂ ω₃ k₁ k₂ k₃) z
        (singleSnd N s σ m) = 0 ∧
    fderiv ℝ (triadPoly (N := N) (s := s) (σ := σ) ω₁ ω₂ ω₃ k₁ k₂ k₃) z
        (singleFst N s σ m) = 0 := by
  have h1z : ∀ r : LatticeIdx N, r ≠ k_1 → z.1.coeff r = 0 := fun r hr ↦ (hz r hr).1
  have h2z : ∀ r : LatticeIdx N, r ≠ k_1 → z.2.coeff r = 0 := fun r hr ↦ (hz r hr).2
  have hkill : k₁ = m →
      z.1.coeff k₂ * z.1.coeff k₃ = 0 ∧ z.2.coeff k₂ * z.2.coeff k₃ = 0 ∧
      z.1.coeff k₂ * z.2.coeff k₃ = 0 ∧ z.2.coeff k₂ * z.1.coeff k₃ = 0 := by
    intro hr1
    have hne : k₂ ≠ k_1 ∨ k₃ ≠ k_1 := by
      by_contra! hall
      exact hnot (Or.inl ⟨hr1, hall.1, hall.2⟩)
    rcases hne with h | h <;> simp [h1z _ h, h2z _ h]
  have hkill2 : k₂ = m →
      z.1.coeff k₁ * z.1.coeff k₃ = 0 ∧ z.1.coeff k₁ * z.2.coeff k₃ = 0 ∧
      z.2.coeff k₁ * z.2.coeff k₃ = 0 ∧ z.2.coeff k₁ * z.1.coeff k₃ = 0 := by
    intro hr2
    have hne : k₁ ≠ k_1 ∨ k₃ ≠ k_1 := by
      by_contra! hall
      exact hnot (Or.inr (Or.inl ⟨hall.1, hr2, hall.2⟩))
    rcases hne with h | h <;> simp [h1z _ h, h2z _ h]
  have hkill3 : k₃ = m →
      z.1.coeff k₁ * z.1.coeff k₂ = 0 ∧ z.1.coeff k₁ * z.2.coeff k₂ = 0 ∧
      z.2.coeff k₁ * z.1.coeff k₂ = 0 ∧ z.2.coeff k₁ * z.2.coeff k₂ = 0 := by
    intro hr3
    have hne : k₁ ≠ k_1 ∨ k₂ ≠ k_1 := by
      by_contra! hall
      exact hnot (Or.inr (Or.inr ⟨hall.1, hall.2, hr3⟩))
    rcases hne with h | h <;> simp [h1z _ h, h2z _ h]
  have hzero_ite : ∀ (P : Prop) [Decidable P] (x : ℝ), (P → x = 0) →
      x * (if P then (1 : ℝ) else 0) = 0 := fun P _ x hx ↦ by
    split_ifs with h
    · rw [hx h, zero_mul]
    · rw [mul_zero]
  rw [(hasFDerivAt_triadPoly ω₁ ω₂ ω₃ k₁ k₂ k₃ z).fderiv]
  constructor
  · simp only [add_apply, smul_apply, smul_eq_mul, fstCLM_singleSnd, sndCLM_singleSnd,
      mul_zero, add_zero, zero_add]
    rw [hzero_ite _ _ (fun h ↦ (hkill2 h).2.1), hzero_ite _ _ (fun h ↦ (hkill3 h).2.1),
      hzero_ite _ _ (fun h ↦ (hkill h).2.2.1), hzero_ite _ _ (fun h ↦ (hkill3 h).2.2.1),
      hzero_ite _ _ (fun h ↦ (hkill h).2.2.2), hzero_ite _ _ (fun h ↦ (hkill2 h).2.2.2)]
    ring
  · simp only [add_apply, smul_apply, smul_eq_mul, fstCLM_singleFst, sndCLM_singleFst,
      mul_zero, add_zero, zero_add]
    rw [hzero_ite _ _ (fun h ↦ (hkill h).1), hzero_ite _ _ (fun h ↦ (hkill2 h).1),
      hzero_ite _ _ (fun h ↦ (hkill3 h).1), hzero_ite _ _ (fun h ↦ (hkill h).2.1),
      hzero_ite _ _ (fun h ↦ (hkill2 h).2.2.1), hzero_ite _ _ (fun h ↦ (hkill3 h).2.2.2)]
    ring

private lemma fderiv_triadPoly_mode1_perm {N : ℕ} {s σ : ℝ} (ωm ω1 : ℝ)
    {k_1 m : LatticeIdx N} (hm_ne : m ≠ k_1) {z : PhaseSpace N s σ}
    (hz : ∀ r : LatticeIdx N, r ≠ k_1 → z.1.coeff r = 0 ∧ z.2.coeff r = 0) :
    (fderiv ℝ (triadPoly (N := N) (s := s) (σ := σ) ωm ω1 ω1 m k_1 k_1) z
        (singleSnd N s σ m) +
      fderiv ℝ (triadPoly (N := N) (s := s) (σ := σ) ω1 ωm ω1 k_1 m k_1) z
        (singleSnd N s σ m) +
      fderiv ℝ (triadPoly (N := N) (s := s) (σ := σ) ω1 ω1 ωm k_1 k_1 m) z
        (singleSnd N s σ m) =
      (3 / 2 : ℝ) * ((ωm + 2 * ω1)⁻¹ + (-ωm + 2 * ω1)⁻¹) *
        (z.1.coeff k_1 * z.2.coeff k_1)) ∧
    (z.1.coeff k_1 = 0 →
      fderiv ℝ (triadPoly (N := N) (s := s) (σ := σ) ωm ω1 ω1 m k_1 k_1) z
          (singleFst N s σ m) +
        fderiv ℝ (triadPoly (N := N) (s := s) (σ := σ) ω1 ωm ω1 k_1 m k_1) z
          (singleFst N s σ m) +
        fderiv ℝ (triadPoly (N := N) (s := s) (σ := σ) ω1 ω1 ωm k_1 k_1 m) z
          (singleFst N s σ m) =
        (3 / 4 : ℝ) * ((ωm + 2 * ω1)⁻¹ + 2 * ωm⁻¹ - (-ωm + 2 * ω1)⁻¹) *
          (z.2.coeff k_1) ^ 2) := by
  have h1z : z.1.coeff m = 0 := (hz m hm_ne).1
  have h2z : z.2.coeff m = 0 := (hz m hm_ne).2
  have hne' : k_1 ≠ m := hm_ne.symm
  rw [(hasFDerivAt_triadPoly ωm ω1 ω1 m k_1 k_1 z).fderiv,
    (hasFDerivAt_triadPoly ω1 ωm ω1 k_1 m k_1 z).fderiv,
    (hasFDerivAt_triadPoly ω1 ω1 ωm k_1 k_1 m z).fderiv]
  constructor
  · simp only [add_apply, smul_apply, smul_eq_mul, fstCLM_singleSnd, sndCLM_singleSnd,
      ite_true, ite_eq_right hne', h1z, h2z, mul_zero, zero_mul, add_zero, zero_add]
    dsimp only [triadC2, triadC3, triadC4]
    ring
  · intro hp1
    simp only [add_apply, smul_apply, smul_eq_mul, fstCLM_singleFst, sndCLM_singleFst,
      ite_true, ite_eq_right hne', hp1, h1z, h2z, mul_zero, zero_mul, add_zero, zero_add]
    dsimp only [triadC2, triadC3, triadC4]
    ring

/-- Mode-`m` components (`3 ≤ m.1`) of `X_{chi1SkewExplicit a α}(z)` when `z` is supported solely on
mode `1` (`k_1.1 = 1`). -/
lemma hamiltonianVectorField_chi1SkewExplicit_mode1 {N : ℕ} {s σ a α : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a < 1 / 3) {k_1 m : LatticeIdx N} (hk1 : k_1.1 = 1)
    (hm3 : 3 ≤ m.1) {z : PhaseSpace N s σ}
    (hz : ∀ r : LatticeIdx N, r ≠ k_1 → z.1.coeff r = 0 ∧ z.2.coeff r = 0) :
    let ωm := modeFreq N a m.1
    let ω1 := modeFreq N a k_1.1
    let S_m11 : ℝ := ∑ j : LatticeIdx N,
      stepSeq j.1 * fourierBasisPBC N m j * fourierBasisPBC N k_1 j * fourierBasisPBC N k_1 j
    (((phaseSymplecticForm N s σ).hamiltonianVectorField
        (chi1SkewExplicit (N := N) (s := s) (σ := σ) a α) z).1.coeff m =
      (α / 3) * S_m11 / (ω1 * Real.sqrt ωm) *
        (3 / 2) * ((ωm + 2 * ω1)⁻¹ + (-ωm + 2 * ω1)⁻¹) *
        (z.1.coeff k_1 * z.2.coeff k_1)) ∧
    (z.1.coeff k_1 = 0 →
      ((phaseSymplecticForm N s σ).hamiltonianVectorField
          (chi1SkewExplicit (N := N) (s := s) (σ := σ) a α) z).2.coeff m =
        -α * S_m11 * (z.2.coeff k_1) ^ 2 * (2 * ω1 ^ 2 - ωm ^ 2) /
          (ω1 * ωm * Real.sqrt ωm * (4 * ω1 ^ 2 - ωm ^ 2))) := by
  intro ωm ω1 S_m11
  have hm_ne : m ≠ k_1 := fun h ↦ by
    have hv : m.1 = k_1.1 := congrArg LatticeIdx.val h
    omega
  have hk1_le : 1 ≤ k_1.1 := by omega
  have h1m : 1 ≤ m.1 := by omega
  have hω1_pos : 0 < ω1 := modeFreq_pos N ha0 k_1.1
  have hωm_pos : 0 < ωm := modeFreq_pos N ha0 m.1
  have hω1_ge : 1 ≤ ω1 := one_le_modeFreq N ha0 k_1.1
  have hωm_ge : 1 ≤ ωm := one_le_modeFreq N ha0 m.1
  have hω1_lt : ω1 < 2 := modeFreq_lt_two ha0 ha1 k_1.1
  have hωm_lt : ωm < 2 := modeFreq_lt_two ha0 ha1 m.1
  have hsq_tri : Real.sqrt (ωm * ω1 * ω1) = ω1 * Real.sqrt ωm := by
    rw [Real.sqrt_mul (mul_pos hωm_pos hω1_pos).le, Real.sqrt_mul hωm_pos.le,
      mul_assoc, Real.mul_self_sqrt hω1_pos.le, mul_comm]
  have htri_m11 : triadSiteCoeff N a α m k_1 k_1 =
      (α / 3) * S_m11 / (ω1 * Real.sqrt ωm) := by
    rw [triadSiteCoeff, ite_eq_left ⟨h1m, hk1_le, hk1_le⟩]
    change (α / 3) * S_m11 / Real.sqrt (ωm * ω1 * ω1) = _
    rw [hsq_tri]
  have htri_1m1 : triadSiteCoeff N a α k_1 m k_1 = triadSiteCoeff N a α m k_1 k_1 :=
    triadSiteCoeff_comm12 N a α k_1 m k_1
  have htri_11m : triadSiteCoeff N a α k_1 k_1 m = triadSiteCoeff N a α m k_1 k_1 :=
    (triadSiteCoeff_comm23 N a α k_1 k_1 m).trans (triadSiteCoeff_comm12 N a α k_1 m k_1)
  have hfderiv_eval : ∀ v : PhaseSpace N s σ,
      v = singleSnd N s σ m ∨ v = singleFst N s σ m →
      fderiv ℝ (chi1SkewExplicit (N := N) (s := s) (σ := σ) a α) z v =
        -triadSiteCoeff N a α m k_1 k_1 *
          (fderiv ℝ (triadPoly (N := N) (s := s) (σ := σ) ωm ω1 ω1 m k_1 k_1) z v +
           fderiv ℝ (triadPoly (N := N) (s := s) (σ := σ) ω1 ωm ω1 k_1 m k_1) z v +
           fderiv ℝ (triadPoly (N := N) (s := s) (σ := σ) ω1 ω1 ωm k_1 k_1 m) z v) := by
    intro v hv
    have hdiff : ∀ k₁ k₂ k₃ : LatticeIdx N, DifferentiableAt ℝ
        (fun y : PhaseSpace N s σ ↦ triadSiteCoeff N a α k₁ k₂ k₃ *
          triadPoly (modeFreq N a k₁.1) (modeFreq N a k₂.1) (modeFreq N a k₃.1) k₁ k₂ k₃ y) z :=
      fun k₁ k₂ k₃ ↦
        ((isHomogHamClass_triadPoly N s σ
          (modeFreq N a k₁.1) (modeFreq N a k₂.1) (modeFreq N a k₃.1) k₁ k₂ k₃).const_mul
          (triadSiteCoeff N a α k₁ k₂ k₃)).differentiable z
    have hfun : chi1SkewExplicit (N := N) (s := s) (σ := σ) a α =
        -(∑ k₁ : LatticeIdx N, ∑ k₂ : LatticeIdx N, ∑ k₃ : LatticeIdx N,
          fun y : PhaseSpace N s σ ↦ triadSiteCoeff N a α k₁ k₂ k₃ *
            triadPoly (modeFreq N a k₁.1) (modeFreq N a k₂.1) (modeFreq N a k₃.1) k₁ k₂ k₃ y) := by
      ext y; simp [chi1SkewExplicit]
    rw [hfun, fderiv_neg, neg_apply]
    rw [fderiv_sum (fun k₁ _ ↦ DifferentiableAt.sum fun k₂ _ ↦
      DifferentiableAt.sum fun k₃ _ ↦ hdiff k₁ k₂ k₃)]
    simp only [FunLike.coe_sum, Finset.sum_apply]
    have hterm : ∀ k₁ k₂ k₃ : LatticeIdx N,
        fderiv ℝ (fun y : PhaseSpace N s σ ↦ triadSiteCoeff N a α k₁ k₂ k₃ *
          triadPoly (modeFreq N a k₁.1) (modeFreq N a k₂.1) (modeFreq N a k₃.1) k₁ k₂ k₃ y) z v =
          triadSiteCoeff N a α k₁ k₂ k₃ *
            fderiv ℝ (triadPoly (modeFreq N a k₁.1) (modeFreq N a k₂.1)
              (modeFreq N a k₃.1) k₁ k₂ k₃) z v := by
      intro k₁ k₂ k₃
      have hd := (isHomogHamClass_triadPoly N s σ
        (modeFreq N a k₁.1) (modeFreq N a k₂.1) (modeFreq N a k₃.1) k₁ k₂ k₃).differentiable z
      rw [fderiv_const_mul hd, smul_apply, smul_eq_mul]
    have hsum1 : (∑ k₁ : LatticeIdx N, fderiv ℝ (∑ k₂ : LatticeIdx N, ∑ k₃ : LatticeIdx N,
        fun y : PhaseSpace N s σ ↦ triadSiteCoeff N a α k₁ k₂ k₃ *
          triadPoly (modeFreq N a k₁.1) (modeFreq N a k₂.1) (modeFreq N a k₃.1) k₁ k₂ k₃ y) z v) =
        ∑ k₁ : LatticeIdx N, ∑ k₂ : LatticeIdx N, ∑ k₃ : LatticeIdx N,
          triadSiteCoeff N a α k₁ k₂ k₃ *
            fderiv ℝ (triadPoly (modeFreq N a k₁.1) (modeFreq N a k₂.1)
              (modeFreq N a k₃.1) k₁ k₂ k₃) z v := by
      refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
      rw [fderiv_sum (fun k₂ _ ↦ DifferentiableAt.sum fun k₃ _ ↦ hdiff k₁ k₂ k₃)]
      simp only [FunLike.coe_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
      rw [fderiv_sum (fun k₃ _ ↦ hdiff k₁ k₂ k₃)]
      simp only [FunLike.coe_sum, Finset.sum_apply]
      exact Finset.sum_congr rfl fun k₃ _ ↦ hterm k₁ k₂ k₃
    rw [hsum1]
    have hpick : ∀ (g : LatticeIdx N → LatticeIdx N → LatticeIdx N → ℝ),
        (∀ k₁ k₂ k₃ : LatticeIdx N,
          ¬ ((k₁ = m ∧ k₂ = k_1 ∧ k₃ = k_1) ∨ (k₁ = k_1 ∧ k₂ = m ∧ k₃ = k_1) ∨
            (k₁ = k_1 ∧ k₂ = k_1 ∧ k₃ = m)) → g k₁ k₂ k₃ = 0) →
        (∑ k₁ : LatticeIdx N, ∑ k₂ : LatticeIdx N, ∑ k₃ : LatticeIdx N, g k₁ k₂ k₃) =
          g m k_1 k_1 + g k_1 m k_1 + g k_1 k_1 m := by
      intro g hg
      have hm_eq : (∑ k₂ : LatticeIdx N, ∑ k₃ : LatticeIdx N, g m k₂ k₃) = g m k_1 k_1 := by
        rw [Finset.sum_eq_single k_1]
        · exact Finset.sum_eq_single k_1 (fun k₃ _ hk3 ↦ hg m k_1 k₃ (by tauto)) (by simp)
        · intro k₂ _ hk2
          exact Finset.sum_eq_zero fun k₃ _ ↦ hg m k₂ k₃ (by tauto)
        · simp
      have hk1_eq : (∑ k₂ : LatticeIdx N, ∑ k₃ : LatticeIdx N, g k_1 k₂ k₃) =
          g k_1 m k_1 + g k_1 k_1 m := by
        have hk2_m : (∑ k₃ : LatticeIdx N, g k_1 m k₃) = g k_1 m k_1 :=
          Finset.sum_eq_single k_1 (fun k₃ _ hk3 ↦ hg k_1 m k₃ (by tauto)) (by simp)
        have hk2_1 : (∑ k₃ : LatticeIdx N, g k_1 k_1 k₃) = g k_1 k_1 m :=
          Finset.sum_eq_single m (fun k₃ _ hk3 ↦ hg k_1 k_1 k₃ (by tauto)) (by simp)
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m), hk2_m]
        have hk1_mem : k_1 ∈ Finset.univ.erase m :=
          Finset.mem_erase.2 ⟨hm_ne.symm, Finset.mem_univ _⟩
        rw [← Finset.add_sum_erase _ _ hk1_mem, hk2_1]
        have hrest :
            (∑ k₂ ∈ (Finset.univ.erase m).erase k_1, ∑ k₃ : LatticeIdx N, g k_1 k₂ k₃) = 0 := by
          refine Finset.sum_eq_zero fun k₂ hk2 ↦ Finset.sum_eq_zero fun k₃ _ ↦ ?_
          have hk2_1 : k₂ ≠ k_1 := (Finset.mem_erase.1 hk2).1
          have hk2_m : k₂ ≠ m := (Finset.mem_erase.1 (Finset.mem_erase.1 hk2).2).1
          exact hg k_1 k₂ k₃ (by tauto)
        rw [hrest, add_zero]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m), hm_eq]
      have hk1_mem : k_1 ∈ Finset.univ.erase m :=
        Finset.mem_erase.2 ⟨hm_ne.symm, Finset.mem_univ _⟩
      rw [← Finset.add_sum_erase _ _ hk1_mem, hk1_eq]
      have hrest : (∑ k₁ ∈ (Finset.univ.erase m).erase k_1,
          ∑ k₂ : LatticeIdx N, ∑ k₃ : LatticeIdx N, g k₁ k₂ k₃) = 0 := by
        refine Finset.sum_eq_zero fun k₁ hk1' ↦
          Finset.sum_eq_zero fun k₂ _ ↦ Finset.sum_eq_zero fun k₃ _ ↦ ?_
        have hk1_1 : k₁ ≠ k_1 := (Finset.mem_erase.1 hk1').1
        have hk1_m : k₁ ≠ m := (Finset.mem_erase.1 (Finset.mem_erase.1 hk1').2).1
        exact hg k₁ k₂ k₃ (by tauto)
      rw [hrest, add_zero, add_assoc]
    rcases hv with rfl | rfl
    · rw [hpick (fun k₁ k₂ k₃ ↦ triadSiteCoeff N a α k₁ k₂ k₃ *
          fderiv ℝ (triadPoly (modeFreq N a k₁.1) (modeFreq N a k₂.1)
            (modeFreq N a k₃.1) k₁ k₂ k₃) z (singleSnd N s σ m))
          (fun k₁ k₂ k₃ hnot ↦ by
            rw [(fderiv_triadPoly_mode1_off _ _ _ hm_ne hnot hz).1, mul_zero])]
      rw [htri_1m1, htri_11m]; dsimp only [ωm, ω1]; ring
    · rw [hpick (fun k₁ k₂ k₃ ↦ triadSiteCoeff N a α k₁ k₂ k₃ *
          fderiv ℝ (triadPoly (modeFreq N a k₁.1) (modeFreq N a k₂.1)
            (modeFreq N a k₃.1) k₁ k₂ k₃) z (singleFst N s σ m))
          (fun k₁ k₂ k₃ hnot ↦ by
            rw [(fderiv_triadPoly_mode1_off _ _ _ hm_ne hnot hz).2, mul_zero])]
      rw [htri_1m1, htri_11m]; dsimp only [ωm, ω1]; ring
  let X := (phaseSymplecticForm N s σ).hamiltonianVectorField
    (chi1SkewExplicit (N := N) (s := s) (σ := σ) a α) z
  have hX_fst : X.1.coeff m =
      -fderiv ℝ (chi1SkewExplicit (N := N) (s := s) (σ := σ) a α) z (singleSnd N s σ m) := by
    have hsym : phaseSymplecticForm N s σ X (singleSnd N s σ m) = -X.1.coeff m := by
      rw [phaseSymplecticForm_apply]
      refine (Finset.sum_eq_single m (fun k _ hk ↦ ?_) (by simp)).trans ?_
      · simp [singleSnd, hk]
      · simp [singleSnd]
    rw [(phaseSymplecticForm N s σ).apply_hamiltonianVectorField
      (chi1SkewExplicit (N := N) (s := s) (σ := σ) a α) z (singleSnd N s σ m)] at hsym
    linarith
  have hX_snd : X.2.coeff m =
      fderiv ℝ (chi1SkewExplicit (N := N) (s := s) (σ := σ) a α) z (singleFst N s σ m) := by
    have hsym : phaseSymplecticForm N s σ X (singleFst N s σ m) = X.2.coeff m := by
      rw [phaseSymplecticForm_apply]
      refine (Finset.sum_eq_single m (fun k _ hk ↦ ?_) (by simp)).trans ?_
      · simp [singleFst, hk]
      · simp [singleFst]
    rw [(phaseSymplecticForm N s σ).apply_hamiltonianVectorField
      (chi1SkewExplicit (N := N) (s := s) (σ := σ) a α) z (singleFst N s σ m)] at hsym
    exact hsym.symm
  refine ⟨?_, fun hp1 ↦ ?_⟩
  · rw [hX_fst, hfderiv_eval (singleSnd N s σ m) (Or.inl rfl),
      (fderiv_triadPoly_mode1_perm ωm ω1 hm_ne hz).1, htri_m11]
    ring
  · rw [hX_snd, hfderiv_eval (singleFst N s σ m) (Or.inr rfl),
      (fderiv_triadPoly_mode1_perm ωm ω1 hm_ne hz).2 hp1, htri_m11]
    have hd1 : ωm + 2 * ω1 ≠ 0 := by linarith
    have hd2 : ωm ≠ 0 := hωm_pos.ne'
    have hd3 : -ωm + 2 * ω1 ≠ 0 := by linarith
    have hd4 : 4 * ω1 ^ 2 - ωm ^ 2 ≠ 0 := by nlinarith
    have hsq_m : Real.sqrt ωm ≠ 0 := (Real.sqrt_pos.2 hωm_pos).ne'
    have hfrac : (ωm + 2 * ω1)⁻¹ + 2 * ωm⁻¹ - (-ωm + 2 * ω1)⁻¹ =
        4 * (2 * ω1 ^ 2 - ωm ^ 2) / (ωm * (4 * ω1 ^ 2 - ωm ^ 2)) := by
      rw [eq_div_iff (mul_ne_zero hd2 hd4)]
      have h1 : (ωm + 2 * ω1)⁻¹ * (ωm * (4 * ω1 ^ 2 - ωm ^ 2)) = ωm * (-ωm + 2 * ω1) := by
        rw [show ωm * (4 * ω1 ^ 2 - ωm ^ 2) = (ωm + 2 * ω1) * (ωm * (-ωm + 2 * ω1)) by ring,
          inv_mul_cancel_left₀ hd1]
      have h2 : 2 * ωm⁻¹ * (ωm * (4 * ω1 ^ 2 - ωm ^ 2)) = 2 * (4 * ω1 ^ 2 - ωm ^ 2) := by
        rw [mul_assoc, inv_mul_cancel_left₀ hd2]
      have h3 : (-ωm + 2 * ω1)⁻¹ * (ωm * (4 * ω1 ^ 2 - ωm ^ 2)) = ωm * (ωm + 2 * ω1) := by
        rw [show ωm * (4 * ω1 ^ 2 - ωm ^ 2) = (-ωm + 2 * ω1) * (ωm * (ωm + 2 * ω1)) by ring,
          inv_mul_cancel_left₀ hd3]
      linarith [show ((ωm + 2 * ω1)⁻¹ + 2 * ωm⁻¹ - (-ωm + 2 * ω1)⁻¹) *
            (ωm * (4 * ω1 ^ 2 - ωm ^ 2)) =
          (ωm + 2 * ω1)⁻¹ * (ωm * (4 * ω1 ^ 2 - ωm ^ 2)) +
            2 * ωm⁻¹ * (ωm * (4 * ω1 ^ 2 - ωm ^ 2)) -
            (-ωm + 2 * ω1)⁻¹ * (ωm * (4 * ω1 ^ 2 - ωm ^ 2)) by ring]
    rw [hfrac]
    field_simp [hω1_pos.ne', hd2, hsq_m, hd4]

/-- Quantitative `c * √μ / m³` lower bound on `|∑_j s_j φ_m(j) φ₁(j)²|` for odd modes
`3 ≤ m ≤ (N + 1) / 2`. -/
lemma triadSum_mode1_lower_bound (N : ℕ) (hN : 2 ≤ N) {m : LatticeIdx N}
    (hkodd : Odd m.1) (hm3 : 3 ≤ m.1) (hmN : 2 * m.1 ≤ N + 1) :
    let k_1 : LatticeIdx N := ⟨1, by omega⟩
    (7 / (Real.sqrt 5 * Real.pi ^ (3 / 2 : ℝ))) * Real.sqrt (latticeSpacing N) / (m.1 : ℝ) ^ 3 ≤
      |∑ j : LatticeIdx N,
        stepSeq j.1 * fourierBasisPBC N m j *
          fourierBasisPBC N k_1 j * fourierBasisPBC N k_1 j| := by
  intro k_1
  have hs1 : 1 / 2 < (2 : ℝ) := by norm_num
  have hs2 : (2 : ℝ) < 5 / 2 := by norm_num
  have him : ∀ x : ℝ, (evalPaper hs1 le_rfl (phiZeroDatum 2) x).re = 0 := fun x ↦ by
    rw [evalPaper_phiZeroDatum]; simp
  have hpsi := psiCoeff_dbcZ10_of_purelyImaginary hs1 0 1 (isOddAnalytic_phiZeroDatum 2) him
    (Real.pi / 2) m
  have hω : modeFreq N 0 m.1 = 1 := by simp [modeFreq_def]
  have hexp_val :
      4 * Complex.I * Complex.exp (Complex.I * (modeFreq N 0 m.1 : ℂ) * ((Real.pi / 2 : ℝ) : ℂ)) +
        3 * Complex.I * Complex.exp (2 * Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) -
        Complex.I * Complex.exp (-2 * Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) - 6 * Complex.I =
      -4 - 8 * Complex.I := by
    have h1 : Complex.exp (Complex.I * (modeFreq N 0 m.1 : ℂ) * ((Real.pi / 2 : ℝ) : ℂ)) =
        Complex.I := by
      rw [hω, Complex.ofReal_one, mul_one, mul_comm, Complex.exp_mul_I]; simp
    have h2 : Complex.exp (2 * Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = -1 := by
      rw [show 2 * Complex.I * ((Real.pi / 2 : ℝ) : ℂ) = Real.pi * Complex.I by push_cast; ring,
        Complex.exp_pi_mul_I]
    have h3 : Complex.exp (-2 * Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = -1 := by
      rw [show -2 * Complex.I * ((Real.pi / 2 : ℝ) : ℂ) = -(Real.pi * Complex.I) by
          push_cast; ring,
        Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg_one]
    rw [h1, h2, h3]
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [hexp_val] at hpsi
  have hnorm_c : ‖(-4 - 8 * Complex.I : ℂ)‖ = 4 * Real.sqrt 5 := by
    rw [Complex.norm_eq_sqrt_sq_add_sq]
    simp only [Complex.sub_re, Complex.neg_re, Complex.re_ofNat, Complex.mul_re,
      Complex.I_re, mul_zero, Complex.I_im, mul_one, sub_zero, Complex.sub_im, Complex.neg_im,
      Complex.im_ofNat, neg_zero, Complex.mul_im, add_zero, zero_sub]
    rw [show (-4 : ℝ) ^ 2 + (-8 : ℝ) ^ 2 = 4 ^ 2 * 5 by norm_num,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  have hpsi_norm := congrArg norm hpsi
  simp only [norm_mul, norm_div, norm_one, Complex.norm_ofNat, hnorm_c, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg 2), Real.norm_eq_abs] at hpsi_norm
  have hlow := psiCoeff_dbcZ10_phiZeroDatum_lower_bound N hs1 hs2 le_rfl 1 hkodd hm3 hmN
  rw [abs_one] at hlow
  set C_step : ℝ := |(ofSiteSeq N 2 0 (fun j ↦ stepSeq j.1 *
    (evalPaper hs1 le_rfl (phiZeroDatum 2) (latticeSpacing N * j.1)).im ^ 2)).coeff m|
  have hsq2 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 zero_lt_two
  have hsq5 : 0 < Real.sqrt 5 := Real.sqrt_pos.2 (by norm_num)
  have hsqpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.2 Real.pi_pos
  have hsqμ : 0 < Real.sqrt (latticeSpacing N) := Real.sqrt_pos.2 (latticeSpacing_pos N)
  have hm_pos : (0 : ℝ) < (m.1 : ℝ) := by exact_mod_cast (by omega : 0 < m.1)
  have hC_step : (7 / (Real.sqrt 5 * Real.sqrt Real.pi)) / (m.1 : ℝ) ^ 3 ≤
      Real.sqrt (latticeSpacing N) * C_step := by
    have hpsi' : ‖psiCoeff (dbcZ10 N hs1 0 1 (phiZeroDatum 2) (Real.pi / 2)) m‖ =
        (Real.sqrt 5 / (3 * Real.sqrt 2)) * C_step := by
      apply mul_left_cancel₀ hsq2.ne'
      rw [hpsi_norm]
      field_simp [hsq2.ne']
      ring
    rw [hpsi'] at hlow
    have h2pi : Real.sqrt (2 * Real.pi) = Real.sqrt 2 * Real.sqrt Real.pi :=
      Real.sqrt_mul zero_le_two Real.pi
    rw [h2pi] at hlow
    have hmul : (7 / (3 * (Real.sqrt 2 * Real.sqrt Real.pi))) * 1 / (m.1 : ℝ) ^ 3 *
        (3 * Real.sqrt 2 / Real.sqrt 5) ≤
        Real.sqrt (latticeSpacing N) * (Real.sqrt 5 / (3 * Real.sqrt 2) * C_step) *
          (3 * Real.sqrt 2 / Real.sqrt 5) :=
      mul_le_mul_of_nonneg_right hlow (by positivity)
    have hl : (7 / (3 * (Real.sqrt 2 * Real.sqrt Real.pi))) * 1 / (m.1 : ℝ) ^ 3 *
        (3 * Real.sqrt 2 / Real.sqrt 5) =
        (7 / (Real.sqrt 5 * Real.sqrt Real.pi)) / (m.1 : ℝ) ^ 3 := by
      field_simp [hsq2.ne', hsq5.ne', hsqpi.ne', hm_pos.ne']
    have hr : Real.sqrt (latticeSpacing N) * (Real.sqrt 5 / (3 * Real.sqrt 2) * C_step) *
        (3 * Real.sqrt 2 / Real.sqrt 5) = Real.sqrt (latticeSpacing N) * C_step := by
      field_simp [hsq2.ne', hsq5.ne']
    linarith
  have hsum_eq : (∑ j : LatticeIdx N,
        stepSeq j.1 * fourierBasisPBC N m j * fourierBasisPBC N k_1 j * fourierBasisPBC N k_1 j) =
      (latticeSpacing N / Real.pi) * (ofSiteSeq N 2 0 (fun j ↦ stepSeq j.1 *
        (evalPaper hs1 le_rfl (phiZeroDatum 2) (latticeSpacing N * j.1)).im ^ 2)).coeff m := by
    rw [ofSiteSeq_coeff, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hk1_le : 1 ≤ k_1.1 := le_rfl
    have hfb : fourierBasisPBC N k_1 j =
        Real.sqrt (latticeSpacing N / Real.pi) * Real.sin (latticeSpacing N * j.1) := by
      rw [fourierBasisPBC_sin_part N hk1_le, latticeSpacing_def]
      dsimp only [k_1]
      rw [Real.sqrt_div (div_nonneg Real.pi_pos.le (by positivity)), Real.sqrt_div Real.pi_pos.le,
        show (j.1 : ℝ) * ((1 : ℤ) : ℝ) * (Real.pi / ((N : ℝ) + 1)) =
          Real.pi / ((N : ℝ) + 1) * (j.1 : ℝ) by push_cast; ring]
      field_simp [hsqpi.ne']
    have him_sin : (evalPaper hs1 le_rfl (phiZeroDatum 2) (latticeSpacing N * j.1)).im =
        Real.sin (latticeSpacing N * j.1) := by
      rw [evalPaper_phiZeroDatum]
      simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, zero_mul, one_mul,
        zero_add]
    rw [hfb, him_sin]
    have hsq' : Real.sqrt (latticeSpacing N / Real.pi) *
        Real.sqrt (latticeSpacing N / Real.pi) = latticeSpacing N / Real.pi :=
      Real.mul_self_sqrt (div_nonneg (latticeSpacing_pos N).le Real.pi_pos.le)
    linear_combination
      (stepSeq j.1 * fourierBasisPBC N m j * Real.sin (latticeSpacing N * j.1) ^ 2) * hsq'
  rw [hsum_eq, abs_mul, abs_of_pos (div_pos (latticeSpacing_pos N) Real.pi_pos)]
  have hpi32 : Real.pi ^ (3 / 2 : ℝ) = Real.pi * Real.sqrt Real.pi := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add Real.pi_pos, Real.rpow_one,
      Real.sqrt_eq_rpow]
  calc (7 / (Real.sqrt 5 * Real.pi ^ (3 / 2 : ℝ))) * Real.sqrt (latticeSpacing N) / (m.1 : ℝ) ^ 3
      = (Real.sqrt (latticeSpacing N) / Real.pi) *
          ((7 / (Real.sqrt 5 * Real.sqrt Real.pi)) / (m.1 : ℝ) ^ 3) := by
        rw [hpi32]; field_simp [Real.pi_ne_zero, hsq5.ne', hsqpi.ne', hm_pos.ne']
    _ ≤ (Real.sqrt (latticeSpacing N) / Real.pi) * (Real.sqrt (latticeSpacing N) * C_step) :=
        mul_le_mul_of_nonneg_left hC_step (div_nonneg hsqμ.le Real.pi_pos.le)
    _ = (latticeSpacing N / Real.pi) * C_step := by
        rw [div_mul_eq_mul_div, ← mul_assoc, Real.mul_self_sqrt (latticeSpacing_pos N).le,
          mul_div_right_comm]

/-- Exact real Fourier coefficients of the rescaled datum
`z₀ = μ • gridEmbed (phiZeroDatumUnit 2 1)` and its `a = 0` quarter-period harmonic rotation
at `t = π / 2`. -/
lemma phiZeroDatumUnit_mode1_coeffs (N : ℕ) (hN : 2 ≤ N) :
    let k_1 : LatticeIdx N := ⟨1, by omega⟩
    let φ₀_0 : AnalyticCircleSobolev 2 0 :=
      expToSobolevLift 2 2 zero_lt_one (phiZeroDatumUnit 2 1)
    let z₀ : PhaseSpace N 2 0 :=
      latticeSpacing N • gridEmbed N (by norm_num : 1 / 2 < (2 : ℝ)) le_rfl φ₀_0
    (∀ r : LatticeIdx N, z₀.1.coeff r = 0) ∧
    (∀ r : LatticeIdx N, z₀.2.coeff r =
      if r = k_1 then Real.sqrt (latticeSpacing N) * Real.exp (-1) else 0) ∧
    (∀ r : LatticeIdx N, (harmonicFlow N 2 0 (Real.pi / 2) z₀).1.coeff r =
      if r = k_1 then -(Real.sqrt (latticeSpacing N) * Real.exp (-1)) else 0) ∧
    (∀ r : LatticeIdx N, (harmonicFlow N 2 0 (Real.pi / 2) z₀).2.coeff r = 0) := by
  intro k_1 φ₀_0 z₀
  have hs1 : 1 / 2 < (2 : ℝ) := by norm_num
  have hμ_pos : 0 < latticeSpacing N := latticeSpacing_pos N
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hsqμ : Real.sqrt (latticeSpacing N) ≠ 0 := (Real.sqrt_pos.2 hμ_pos).ne'
  have hsqpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.2 hpi_pos).ne'
  have hφ_eq : φ₀_0 = ((Real.sqrt Real.pi * Real.exp 1)⁻¹ : ℝ) • phiZeroDatum 2 :=
    expToSobolevLift_phiZeroDatumUnit zero_lt_one
  have hz_base1 : (gridEmbed N hs1 le_rfl (phiZeroDatum 2)).1 = 0 := by
    rw [← ofSiteSeq_toSiteSeq (gridEmbed N hs1 le_rfl (phiZeroDatum 2)).1]
    have hsite : toSiteSeq (gridEmbed N hs1 le_rfl (phiZeroDatum 2)).1 = fun _ ↦ 0 := by
      ext j
      rw [toSiteSeq_gridEmbed_fst, evalPaper_phiZeroDatum]
      simp only [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im, zero_mul,
        mul_zero, sub_zero]
    have hzero : ofSiteSeq N 2 0 (fun _ ↦ 0) = 0 := by ext; simp [ofSiteSeq_coeff]
    rw [hsite, hzero]
  have hz_base2 : ∀ r : LatticeIdx N, (gridEmbed N hs1 le_rfl (phiZeroDatum 2)).2.coeff r =
      if r = k_1 then Real.sqrt (Real.pi / latticeSpacing N) else 0 := by
    intro r
    let target : WeightedSeq N 2 0 :=
      ⟨fun m ↦ if m = k_1 then Real.sqrt (Real.pi / latticeSpacing N) else 0⟩
    have hsite : toSiteSeq (gridEmbed N hs1 le_rfl (phiZeroDatum 2)).2 = toSiteSeq target := by
      ext j
      rw [toSiteSeq_gridEmbed_snd, evalPaper_phiZeroDatum, toSiteSeq_def]
      simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, zero_mul, one_mul,
        zero_add]
      rw [Finset.sum_eq_single k_1 (fun m _ hm ↦ by simp [target, hm]) (by simp)]
      have hk1_le : 1 ≤ k_1.1 := le_rfl
      have hfb : fourierBasisPBC N k_1 j =
          Real.sqrt (latticeSpacing N / Real.pi) * Real.sin (latticeSpacing N * j.1) := by
        rw [fourierBasisPBC_sin_part N hk1_le, latticeSpacing_def]
        dsimp only [k_1]
        rw [Real.sqrt_div (div_nonneg Real.pi_pos.le (by positivity)), Real.sqrt_div Real.pi_pos.le,
          show (j.1 : ℝ) * ((1 : ℤ) : ℝ) * (Real.pi / ((N : ℝ) + 1)) =
            Real.pi / ((N : ℝ) + 1) * (j.1 : ℝ) by push_cast; ring]
        field_simp [hsqpi]
      have hprod : Real.sqrt (Real.pi / latticeSpacing N) * Real.sqrt (latticeSpacing N / Real.pi) =
          1 := by
        rw [← Real.sqrt_mul (div_nonneg hpi_pos.le hμ_pos.le),
          div_mul_div_cancel₀ hμ_pos.ne', div_self hpi_pos.ne', Real.sqrt_one]
      dsimp only [target]
      simp [hfb, ← mul_assoc, hprod]
    have hseq : (gridEmbed N hs1 le_rfl (phiZeroDatum 2)).2 = target := by
      rw [← ofSiteSeq_toSiteSeq (gridEmbed N hs1 le_rfl (phiZeroDatum 2)).2,
        ← ofSiteSeq_toSiteSeq target, hsite]
    rw [hseq]
  have hz1 : ∀ r : LatticeIdx N, z₀.1.coeff r = 0 := by
    intro r
    dsimp only [z₀]
    rw [hφ_eq, map_smul, smul_smul, PhaseSpace.smul_fst, WeightedSeq.smul_coeff, hz_base1,
      WeightedSeq.zero_coeff, mul_zero]
  have hz2 : ∀ r : LatticeIdx N, z₀.2.coeff r =
      if r = k_1 then Real.sqrt (latticeSpacing N) * Real.exp (-1) else 0 := by
    intro r
    dsimp only [z₀]
    rw [hφ_eq, map_smul, smul_smul, PhaseSpace.smul_snd, WeightedSeq.smul_coeff, hz_base2 r]
    split_ifs with hr
    · rw [Real.sqrt_div hpi_pos.le, Real.exp_neg]
      have hmul : latticeSpacing N = Real.sqrt (latticeSpacing N) * Real.sqrt (latticeSpacing N) :=
        (Real.mul_self_sqrt hμ_pos.le).symm
      conv_lhs => enter [1, 1]; rw [hmul]
      field_simp [hsqμ, hsqpi, Real.exp_ne_zero 1]
    · simp
  refine ⟨hz1, hz2, fun r ↦ ?_, fun r ↦ ?_⟩
  · rw [harmonicFlow_fst_coeff, hz1 r, hz2 r, Real.cos_pi_div_two, Real.sin_pi_div_two]
    split_ifs <;> ring
  · rw [harmonicFlow_snd_coeff, hz1 r, hz2 r, Real.cos_pi_div_two, Real.sin_pi_div_two]
    split_ifs <;> ring

/-- Uniqueness of classical solutions to the DBC Klein–Gordon Hamiltonian vector field `hamTotal`
on `[-T_dom, T_dom]`. -/
lemma unique_hamTotal_traj {N : ℕ} {s a α β T_dom : ℝ} (hT : 0 ≤ T_dom)
    {z z' : ℝ → PhaseSpace N s 0} (hz0 : z' 0 = z 0)
    (hz : ∀ t ∈ Set.Icc (-T_dom) T_dom, HasDerivAt z
      ((phaseSymplecticForm N s 0).hamiltonianVectorField (hamTotal a α β) (z t)) t)
    (hz' : ∀ t ∈ Set.Icc (-T_dom) T_dom, HasDerivAt z'
      ((phaseSymplecticForm N s 0).hamiltonianVectorField (hamTotal a α β) (z' t)) t) :
    ∀ t ∈ Set.Icc (-T_dom) T_dom, z' t = z t :=
  eq_of_hasDerivWithinAt_hamiltonianVectorField (phaseSymplecticForm N s 0)
    ((contDiff_hamTotal a α β).of_le le_top) hT
    (fun t ht ↦ (hz' t ht).hasDerivWithinAt) (fun t ht ↦ (hz t ht).hasDerivWithinAt) hz0

end Mode1Evaluation

end Papers.arxiv_0802_2211

end
