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

public import Papers.arxiv_0802_2211.SobolevMixedBounds

import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Mixed-Norm Homological Bounds and Frequency-Perturbation Remainder (`Section 3.4`)

This module formalizes the mixed-norm bounds for the degree-`3` Neumann homological solver
`homologSol1` (`0 ≤ a < 1 / 3`), the rescaled frequency perturbation `H₀^{res} - H₀₀`, and the
Section 3.4 splitting remainder `(L₀ + L₁)⁻¹ ({H₀^{res} - H₀₀, L₀⁻¹ f})` (`(3.40)`).

## Main declarations

* `Papers.«arxiv-0802.2211».norm_castSymmVecField_homologSol1_le`: `N`-independent mixed-norm
  bound `‖castSymmVecField (homologSol1 f)‖ ≤ homologicalConst a * ‖castSymmVecField f‖`.
* `Papers.«arxiv-0802.2211».norm_castSymmVecField_hamH0Rescaled_sub_le`: frequency-perturbation
  bound `‖castSymmVecField (H₀^{res} - H₀₀)‖ ≤ 2 a μ^{s₁}` from `P_{s,σ}` to `P_{s - s₁, σ}`
  for `0 ≤ a` and `0 ≤ s₁ ≤ 2`.
* `Papers.«arxiv-0802.2211».norm_castSymmVecField_homologSol1_sub_homologL0Inv1_le`: splitting
  remainder bound for `(3.40)` (`homologSol1 f - homologL0Inv1 f`) from `P_{s,σ}` to
  `P_{s - s₁, σ}`.

## Source correspondence

* Homological splitting identity `\label{chi1.split}` / `(3.40)` and mixed-norm estimates from
  Section 3.4 of `arXiv:0802.2211v1`.
-/

public section

namespace Papers.arxiv_0802_2211

section HomologicalMixedBounds

private lemma homologL0Inv1_poissonBracket_hamH00_self {N : ℕ} {s σ : ℝ}
    {f : PhaseSpace N s σ → ℝ} (hf : IsHomogHamClass N s σ 1 f) (z : PhaseSpace N s σ) :
    homologL0Inv1 ((phaseSymplecticForm N s σ).poissonBracket hamH00 f) z = f z := by
  rw [homologL0Inv1_def]
  have hcont : Continuous (fun τ ↦
      -(phaseSymplecticForm N s σ).poissonBracket hamH00 f (harmonicFlow N s σ τ z)) :=
    (((isHomogHamClass_hamH00 N s σ).poissonBracket hf).contDiff.continuous.neg).comp
      ((continuous_harmonicFlow_uncurry N s σ).comp (continuous_id.prodMk continuous_const))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := Real.pi)
    (fun τ _ ↦ hasDerivAt_comp_harmonicFlow hf.differentiable z τ)
    (hcont.intervalIntegrable 0 Real.pi)
  have hneg : ∫ τ in (0 : ℝ)..Real.pi,
      (phaseSymplecticForm N s σ).poissonBracket hamH00 f (harmonicFlow N s σ τ z) =
      -(f (harmonicFlow N s σ Real.pi z) - f (harmonicFlow N s σ 0 z)) := by
    rw [← hftc, ← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  rw [hneg, harmonicFlow_pi, harmonicFlow_zero, hf.map_neg]; norm_num; ring

private lemma hamVecNorm_diagMidRem_le {N : ℕ} {s σ a : ℝ} (ha : 0 ≤ a) :
    hamVecNorm N s σ (fun z : PhaseSpace N s σ ↦
        hamH0Rescaled N s σ a ha z - homologicalMidpoint a * hamH00 z) ≤
      homologicalHalfWidth a := by
  let Hmid : PhaseSpace N s σ → ℝ := fun z ↦
    hamH0Rescaled N s σ a ha z - homologicalMidpoint a * hamH00 z
  have hHmid : IsHomogHamClass N s σ 0 Hmid :=
    (isHomogHamClass_hamH0Rescaled N s σ a ha).sub
      ((isHomogHamClass_hamH00 N s σ).const_mul (homologicalMidpoint a))
  rw [hHmid.hamVecNorm_le_iff]; intro z
  have hX : (phaseSymplecticForm N s σ).hamiltonianVectorField Hmid z =
      diagRotPhase N s σ (fun k ↦ modeFreq N a k.1 - homologicalMidpoint a) z := by
    have hdiff := (phaseSymplecticForm N s σ).hamiltonianVectorField_const_mul_add_const_mul
      ((contDiff_hamH0Rescaled N s σ a ha).differentiable (by simp) z)
      (contDiff_hamH00.differentiable (by simp) z) 1 (-homologicalMidpoint a)
    have hfn : (fun y : PhaseSpace N s σ ↦
        1 * hamH0Rescaled N s σ a ha y + -homologicalMidpoint a * hamH00 y) = Hmid := by
      ext y; simp [Hmid]; ring
    rw [hfn] at hdiff
    rw [hdiff, one_smul, neg_smul, hamiltonianVectorField_hamH0Rescaled,
      hamiltonianVectorField_hamH00]
    ext k <;> simp <;> ring
  rw [hX, pow_one]
  have hsq1 : 1 ≤ Real.sqrt (1 + 4 * a) :=
    Real.sqrt_one.symm.trans_le (Real.sqrt_le_sqrt (by linarith))
  have hδ : 0 ≤ homologicalHalfWidth a := by rw [homologicalHalfWidth_def]; linarith
  have hbound : ∀ k : LatticeIdx N,
      |modeFreq N a k.1 - homologicalMidpoint a| ≤
        homologicalHalfWidth a * (latticeSpacing N * modeBracket k.1) ^ (0 : ℝ) := fun k ↦ by
    have hωlo : 1 ≤ modeFreq N a k.1 := one_le_modeFreq N ha k.1
    have hωhi : modeFreq N a k.1 ≤ Real.sqrt (1 + 4 * a) := by
      rw [modeFreq_def]; refine Real.sqrt_le_sqrt ?_
      have := Real.sin_sq_le_one ((k.1 : ℝ) * Real.pi / (2 * (N : ℝ) + 2)); nlinarith
    rw [Real.rpow_zero, mul_one, abs_le, homologicalMidpoint_def, homologicalHalfWidth_def]
    constructor <;> linarith
  have hnorm := norm_phaseCast_diagRotPhase_le (s := s) (σ := σ) (s₁ := 0) hδ
    (fun k ↦ modeFreq N a k.1 - homologicalMidpoint a) hbound z
  rw [sub_zero, phaseCast_self, Real.rpow_zero, mul_one] at hnorm
  exact hnorm

/-- Mixed-norm bound for the degree-`3` Neumann homological solver `homologSol1`:
`‖castSymmVecField (homologSol1 f)‖ ≤ homologicalConst a * ‖castSymmVecField f‖`
for all `0 ≤ a < 1 / 3`, `s' ≤ s`, `σ' ≤ σ`. -/
theorem norm_castSymmVecField_homologSol1_le {N : ℕ} {s σ s' σ' a : ℝ} (hs : s' ≤ s)
    (hσ : σ' ≤ σ) (ha0 : 0 ≤ a) (ha1 : a < 1 / 3) {f : PhaseSpace N s σ → ℝ}
    (hf : IsHomogHamClass N s σ 1 f) :
    ‖castSymmVecField N s σ s' σ'
        ⟨homologSol1 ha0 ha1 hf, isHomogHamClass_homologSol1 ha0 ha1 hf⟩‖ ≤
      homologicalConst a * ‖castSymmVecField N s σ s' σ' ⟨f, hf⟩‖ := by
  let χ : HomogHamSpace N s σ 1 :=
    ⟨homologSol1 ha0 ha1 hf, isHomogHamClass_homologSol1 ha0 ha1 hf⟩
  let Hmid : HomogHamSpace N s σ 0 :=
    ⟨fun z ↦ hamH0Rescaled N s σ a ha0 z - homologicalMidpoint a * hamH00 z,
      (isHomogHamClass_hamH0Rescaled N s σ a ha0).sub
        ((isHomogHamClass_hamH00 N s σ).const_mul (homologicalMidpoint a))⟩
  let Hmid' : HomogHamSpace N s' σ' 0 :=
    ⟨fun z ↦ hamH0Rescaled N s' σ' a ha0 z - homologicalMidpoint a * hamH00 z,
      (isHomogHamClass_hamH0Rescaled N s' σ' a ha0).sub
        ((isHomogHamClass_hamH00 N s' σ').const_mul (homologicalMidpoint a))⟩
  have hHmid_eq : ∀ z, Hmid' (phaseCast N s σ s' σ' z) = Hmid z := fun z ↦ by
    simp only [Hmid, Hmid', hamH0Rescaled_eq_sum_coeff, hamH00_eq_sum_coeff]; rfl
  let c := homologicalMidpoint a
  have hsq1 : 1 ≤ Real.sqrt (1 + 4 * a) :=
    Real.sqrt_one.symm.trans_le (Real.sqrt_le_sqrt (by linarith))
  have hc_pos : 0 < c := by
    rw [show c = homologicalMidpoint a from rfl, homologicalMidpoint_def]; linarith
  let pb : HomogHamSpace N s σ 1 :=
    ⟨(phaseSymplecticForm N s σ).poissonBracket Hmid χ, Hmid.isHomog.poissonBracket χ.isHomog⟩
  have hid : χ = (c⁻¹ • (⟨homologL0Inv1 f, isHomogHamClass_homologL0Inv1 hf⟩ :
      HomogHamSpace N s σ 1)) -
      (c⁻¹ • (⟨homologL0Inv1 pb, isHomogHamClass_homologL0Inv1 pb.isHomog⟩ :
        HomogHamSpace N s σ 1)) := by
    ext z
    have hL0 : ∀ y, (phaseSymplecticForm N s σ).poissonBracket hamH00 χ y =
        c⁻¹ * (f y - pb y) := fun y ↦ by
      have hy := poissonBracket_hamH0Rescaled_homologSol1 ha0 ha1 hf y
      have hadd := (phaseSymplecticForm N s σ).poissonBracket_sub_left χ.toFun
        (contDiff_hamH00.differentiable (by simp) y |>.const_mul c)
        ((Hmid.isHomog.neg).differentiable y)
      rw [show (fun w ↦ c * hamH00 w) - -Hmid.toFun = hamH0Rescaled N s σ a ha0 from
        funext fun w ↦ by simp [Hmid, c]] at hadd
      change (phaseSymplecticForm N s σ).poissonBracket (hamH0Rescaled N s σ a ha0) χ y = f y at hy
      rw [hadd, (phaseSymplecticForm N s σ).poissonBracket_const_mul_left,
        (phaseSymplecticForm N s σ).poissonBracket_neg_left, sub_neg_eq_add] at hy
      have hpb_y : pb y = (phaseSymplecticForm N s σ).poissonBracket Hmid χ y := rfl
      field_simp [hc_pos.ne']; linarith
    have hinv_f : homologL0Inv1 f z - homologL0Inv1 pb z = c * χ z := by
      rw [← homologL0Inv1_poissonBracket_hamH00_self χ.isHomog z, homologL0Inv1_def,
        homologL0Inv1_def, homologL0Inv1_def]
      have hconst : ∀ g : HomogHamSpace N s σ 1, Continuous fun t ↦ g (harmonicFlow N s σ t z) :=
        fun g ↦ g.isHomog.contDiff.continuous.comp
          ((continuous_harmonicFlow_uncurry N s σ).comp (continuous_id.prodMk continuous_const))
      have h1 : (∫ t in (0 : ℝ)..Real.pi, f (harmonicFlow N s σ t z)) -
          ∫ t in (0 : ℝ)..Real.pi, pb (harmonicFlow N s σ t z) =
          c * ∫ t in (0 : ℝ)..Real.pi,
            (phaseSymplecticForm N s σ).poissonBracket hamH00 χ (harmonicFlow N s σ t z) := by
        rw [← intervalIntegral.integral_sub ((hconst ⟨f, hf⟩).intervalIntegrable 0 Real.pi)
          ((hconst pb).intervalIntegrable 0 Real.pi), ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun t _ ↦ ?_
        have := hL0 (harmonicFlow N s σ t z)
        field_simp [hc_pos.ne'] at this ⊢; linarith
      linarith
    simp only [HomogHamSpace.sub_apply, HomogHamSpace.smul_apply]
    change χ z = _; field_simp [hc_pos.ne']; linarith
  have hpb_norm : ‖castSymmVecField N s σ s' σ' pb‖ ≤
      3 * homologicalHalfWidth a * ‖castSymmVecField N s σ s' σ' χ‖ := by
    have hp := norm_castSymmVecField_poissonBracket_right hs hσ Hmid Hmid' hHmid_eq χ
    have h0 := hamVecNorm_diagMidRem_le (N := N) (s := s) (σ := σ) ha0
    have h1 := hamVecNorm_diagMidRem_le (N := N) (s := s') (σ := σ') ha0
    have hnn : 0 ≤ ‖castSymmVecField N s σ s' σ' χ‖ := norm_nonneg _
    calc ‖castSymmVecField N s σ s' σ' pb‖
        ≤ (((0 : ℕ) : ℝ) + 1) * hamVecNorm N s' σ' Hmid' * ‖castSymmVecField N s σ s' σ' χ‖ +
            (((1 : ℕ) : ℝ) + 1) * hamVecNorm N s σ Hmid * ‖castSymmVecField N s σ s' σ' χ‖ := by
          simpa [add_mul] using hp
      _ ≤ (1 * homologicalHalfWidth a + 2 * homologicalHalfWidth a) *
            ‖castSymmVecField N s σ s' σ' χ‖ := by push_cast; nlinarith
      _ = 3 * homologicalHalfWidth a * ‖castSymmVecField N s σ s' σ' χ‖ := by ring
  have hnorm_chi : ‖castSymmVecField N s σ s' σ' χ‖ ≤
      (c⁻¹ * (Real.pi / 2)) * ‖castSymmVecField N s σ s' σ' ⟨f, hf⟩‖ +
        homologicalRatio a * ‖castSymmVecField N s σ s' σ' χ‖ := by
    have h1 : ‖castSymmVecField N s σ s' σ' χ‖ ≤
        c⁻¹ * ‖castSymmVecField N s σ s' σ' ⟨homologL0Inv1 f, isHomogHamClass_homologL0Inv1 hf⟩‖ +
        c⁻¹ * ‖castSymmVecField N s σ s' σ'
          ⟨homologL0Inv1 pb, isHomogHamClass_homologL0Inv1 pb.isHomog⟩‖ := by
      have heq := congrArg (castSymmVecField N s σ s' σ') hid
      rw [castSymmVecField_sub, castSymmVecField_smul, castSymmVecField_smul] at heq
      rw [heq]; refine (norm_sub_le _ _).trans ?_
      simp only [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hc_pos)]; exact le_rfl
    have hL_f := norm_castSymmVecField_homologL0Inv1_le (s' := s') (σ' := σ') hf
    have hL_pb := norm_castSymmVecField_homologL0Inv1_le (s' := s') (σ' := σ') pb.isHomog
    have hratio : c⁻¹ * ((Real.pi / 2) * (3 * homologicalHalfWidth a)) = homologicalRatio a := by
      rw [show c = homologicalMidpoint a from rfl, homologicalMidpoint_def,
        homologicalHalfWidth_def, homologicalRatio_def]
      field_simp [(by linarith [hsq1] : 1 + Real.sqrt (1 + 4 * a) ≠ 0)]; ring
    calc ‖castSymmVecField N s σ s' σ' χ‖
        ≤ c⁻¹ * ((Real.pi / 2) * ‖castSymmVecField N s σ s' σ' ⟨f, hf⟩‖) +
            c⁻¹ * ((Real.pi / 2) * (3 * homologicalHalfWidth a *
              ‖castSymmVecField N s σ s' σ' χ‖)) :=
          h1.trans (add_le_add (mul_le_mul_of_nonneg_left hL_f (inv_pos.mpr hc_pos).le)
            (mul_le_mul_of_nonneg_left
              (hL_pb.trans (mul_le_mul_of_nonneg_left hpb_norm (by positivity)))
              (inv_pos.mpr hc_pos).le))
      _ = (c⁻¹ * (Real.pi / 2)) * ‖castSymmVecField N s σ s' σ' ⟨f, hf⟩‖ +
            homologicalRatio a * ‖castSymmVecField N s σ s' σ' χ‖ := by rw [← hratio]; ring
  have hq1 : 0 < 1 - homologicalRatio a := sub_pos.mpr (homologicalRatio_lt_one ha0 ha1)
  have hsolve : (1 - homologicalRatio a) * ‖castSymmVecField N s σ s' σ' χ‖ ≤
      (c⁻¹ * (Real.pi / 2)) * ‖castSymmVecField N s σ s' σ' ⟨f, hf⟩‖ := by linarith
  have hconst : (1 - homologicalRatio a)⁻¹ * (c⁻¹ * (Real.pi / 2)) = homologicalConst a := by
    rw [show c = homologicalMidpoint a from rfl, homologicalMidpoint_def, homologicalConst_def]
    field_simp [(by linarith [hsq1] : 1 + Real.sqrt (1 + 4 * a) ≠ 0)]
  calc ‖castSymmVecField N s σ s' σ' χ‖
      ≤ (1 - homologicalRatio a)⁻¹ *
          ((c⁻¹ * (Real.pi / 2)) * ‖castSymmVecField N s σ s' σ' ⟨f, hf⟩‖) :=
        (le_inv_mul_iff₀ hq1).mpr hsolve
    _ = homologicalConst a * ‖castSymmVecField N s σ s' σ' ⟨f, hf⟩‖ := by rw [← mul_assoc, hconst]

/-- Mixed-norm bound for the rescaled frequency perturbation `H₀^{res} - H₀₀`:
`‖castSymmVecField (H₀^{res} - H₀₀)‖ ≤ 2 a μ^{s₁}` from `P_{s,σ}` to `P_{s - s₁, σ}`
for `0 ≤ a` and `0 ≤ s₁ ≤ 2`. -/
theorem norm_castSymmVecField_hamH0Rescaled_sub_le (N : ℕ) {s σ a s₁ : ℝ} (ha : 0 ≤ a)
    (hs0 : 0 ≤ s₁) (hs2 : s₁ ≤ 2) :
    ‖castSymmVecField N s σ (s - s₁) σ
        ⟨fun z ↦ hamH0Rescaled N s σ a ha z - hamH00 z,
          (isHomogHamClass_hamH0Rescaled N s σ a ha).sub (isHomogHamClass_hamH00 N s σ)⟩‖ ≤
      2 * a * (latticeSpacing N) ^ s₁ := by
  let H01 : HomogHamSpace N s σ 0 :=
    ⟨fun z ↦ hamH0Rescaled N s σ a ha z - hamH00 z,
      (isHomogHamClass_hamH0Rescaled N s σ a ha).sub (isHomogHamClass_hamH00 N s σ)⟩
  have hX : ∀ z : PhaseSpace N s σ,
      (phaseSymplecticForm N s σ).hamiltonianVectorField H01 z =
        diagRotPhase N s σ (fun k ↦ freqShift N a k.1) z := fun z ↦ by
    have hdiff := (phaseSymplecticForm N s σ).hamiltonianVectorField_const_mul_add_const_mul
      ((contDiff_hamH0Rescaled N s σ a ha).differentiable (by simp) z)
      (contDiff_hamH00.differentiable (by simp) z) 1 (-1)
    rw [show (fun y : PhaseSpace N s σ ↦ 1 * hamH0Rescaled N s σ a ha y + -1 * hamH00 y) =
        H01.toFun from funext fun y ↦ by simp [H01]; ring] at hdiff
    rw [hdiff, one_smul, neg_one_smul, hamiltonianVectorField_hamH0Rescaled,
      hamiltonianVectorField_hamH00]
    ext k <;> simp [freqShift_def] <;> ring
  have hsymm_v : ∀ v : Fin 1 → PhaseSpace N s σ,
      H01.symmVecField v = diagRotPhase N s σ (fun k ↦ freqShift N a k.1) (v 0) := fun v ↦ by
    let M : ContinuousMultilinearMap ℝ (fun _ : Fin 1 ↦ PhaseSpace N s σ) (PhaseSpace N s σ) :=
      ContinuousMultilinearMap.ofSubsingleton ℝ (PhaseSpace N s σ) (PhaseSpace N s σ) (0 : Fin 1)
        (diagRotPhase N s σ (fun k ↦ freqShift N a k.1))
    have hMsymm : M.toMultilinearMap.IsSymmetric := by
      rw [MultilinearMap.isSymmetric_iff]; intro τ u
      change diagRotPhase N s σ (fun k ↦ freqShift N a k.1) (u (τ 0)) =
        diagRotPhase N s σ (fun k ↦ freqShift N a k.1) (u 0)
      rw [Subsingleton.elim (τ 0) 0]
    exact DFunLike.congr_fun
      (H01.isHomog.existsUnique_symmVecField.unique
        ⟨H01.symmVecField_spec.1, H01.symmVecField_spec.2⟩
        ⟨hMsymm, fun z ↦ by rw [hX z]; rfl⟩) v
  refine ContinuousMultilinearMap.opNorm_le_bound
    (mul_nonneg (by positivity) (Real.rpow_nonneg (latticeSpacing_pos N).le _)) fun v ↦ ?_
  rw [castSymmVecField_apply, hsymm_v v, Fin.prod_univ_one]
  refine norm_phaseCast_diagRotPhase_le (by positivity) (fun k ↦ freqShift N a k.1)
    (fun k ↦ ?_) (v 0)
  have ⟨h0, hle⟩ := freqShift_le_rpow N ha hs0 hs2 k.1
  rwa [abs_of_nonneg h0]

/-- Mixed-norm bound for the `(3.40)` homological splitting remainder
`χ₁ - L₀⁻¹ f = -(L₀ + L₁)⁻¹ ({H₀^{res} - H₀₀, L₀⁻¹ f})` from `P_{s,σ}` to `P_{s - s₁, σ}`
(`0 ≤ a < 1 / 3`, `0 ≤ s₁ ≤ 2`). -/
theorem norm_castSymmVecField_homologSol1_sub_homologL0Inv1_le {N : ℕ} {s σ a s₁ : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a < 1 / 3) (hs0 : 0 ≤ s₁) (hs2 : s₁ ≤ 2)
    {f : PhaseSpace N s σ → ℝ} (hf : IsHomogHamClass N s σ 1 f)
    {f' : PhaseSpace N (s - s₁) σ → ℝ} (hf' : IsHomogHamClass N (s - s₁) σ 1 f')
    (heq : ∀ z, f' (phaseCast N s σ (s - s₁) σ z) = f z) :
    ‖castSymmVecField N s σ (s - s₁) σ
        ⟨homologSol1 ha0 ha1 hf - homologL0Inv1 f,
          (isHomogHamClass_homologSol1 ha0 ha1 hf).sub (isHomogHamClass_homologL0Inv1 hf)⟩‖ ≤
      homologicalConst a *
        (Real.pi * hamVecNorm N (s - s₁) σ f' + (Real.pi / 2) * hamVecNorm N s σ f) *
        (2 * a * (latticeSpacing N) ^ s₁) := by
  let H01 : HomogHamSpace N s σ 0 :=
    ⟨fun z ↦ hamH0Rescaled N s σ a ha0 z - hamH00 z,
      (isHomogHamClass_hamH0Rescaled N s σ a ha0).sub (isHomogHamClass_hamH00 N s σ)⟩
  let Lf : HomogHamSpace N s σ 1 := ⟨homologL0Inv1 f, isHomogHamClass_homologL0Inv1 hf⟩
  let Lf' : HomogHamSpace N (s - s₁) σ 1 :=
    ⟨homologL0Inv1 f', isHomogHamClass_homologL0Inv1 hf'⟩
  have hLf_eq : ∀ z, Lf' (phaseCast N s σ (s - s₁) σ z) = Lf z := fun z ↦ by
    change homologL0Inv1 f' (phaseCast N s σ (s - s₁) σ z) = homologL0Inv1 f z
    rw [homologL0Inv1_def, homologL0Inv1_def]
    congr 1; exact intervalIntegral.integral_congr fun t _ ↦ by
      rw [← phaseCast_harmonicFlow, heq]
  let remFn : PhaseSpace N s σ → ℝ :=
    (phaseSymplecticForm N s σ).poissonBracket (hamH0Rescaled N s σ a ha0 - hamH00)
      (homologL0Inv1 f)
  have hrem : IsHomogHamClass N s σ 1 remFn :=
    H01.isHomog.poissonBracket Lf.isHomog
  let χr : HomogHamSpace N s σ 1 :=
    ⟨homologSol1 ha0 ha1 hrem, isHomogHamClass_homologSol1 ha0 ha1 hrem⟩
  have hdiff_eq : (⟨homologSol1 ha0 ha1 hf - homologL0Inv1 f,
      (isHomogHamClass_homologSol1 ha0 ha1 hf).sub (isHomogHamClass_homologL0Inv1 hf)⟩ :
      HomogHamSpace N s σ 1) = -χr := by
    ext z
    have hsp := congrFun (homologSol1_eq_sub ha0 ha1 hf) z
    simp only [HomogHamSpace.neg_apply, Pi.sub_apply] at hsp ⊢
    change homologSol1 ha0 ha1 hf z - homologL0Inv1 f z = -homologSol1 ha0 ha1 hrem z
    linarith
  rw [hdiff_eq, castSymmVecField_neg, norm_neg]
  have hsol := norm_castSymmVecField_homologSol1_le (by linarith : s - s₁ ≤ s) le_rfl ha0 ha1 hrem
  have hpb := norm_castSymmVecField_poissonBracket_left (by linarith : s - s₁ ≤ s) le_rfl H01 Lf
    Lf' hLf_eq
  have hH01 := norm_castSymmVecField_hamH0Rescaled_sub_le N (s := s) (σ := σ) ha0 hs0 hs2
  have hLf_norm : hamVecNorm N s σ Lf ≤ (Real.pi / 2) * hamVecNorm N s σ f :=
    hamVecNorm_homologL0Inv1_le hf
  have hLf'_norm : hamVecNorm N (s - s₁) σ Lf' ≤ (Real.pi / 2) * hamVecNorm N (s - s₁) σ f' :=
    hamVecNorm_homologL0Inv1_le hf'
  have hrem_eq : (⟨(phaseSymplecticForm N s σ).poissonBracket H01 Lf,
      H01.isHomog.poissonBracket Lf.isHomog⟩ : HomogHamSpace N s σ 1) = ⟨remFn, hrem⟩ := rfl
  rw [hrem_eq] at hpb
  have hpb_bound : ‖castSymmVecField N s σ (s - s₁) σ ⟨remFn, hrem⟩‖ ≤
      (Real.pi * hamVecNorm N (s - s₁) σ f' + (Real.pi / 2) * hamVecNorm N s σ f) *
        (2 * a * (latticeSpacing N) ^ s₁) := by
    have hcoeff : (((1 : ℕ) : ℝ) + 1) * hamVecNorm N (s - s₁) σ Lf' +
        (((0 : ℕ) : ℝ) + 1) * hamVecNorm N s σ Lf ≤
        Real.pi * hamVecNorm N (s - s₁) σ f' + (Real.pi / 2) * hamVecNorm N s σ f := by
      push_cast; linarith
    exact hpb.trans (mul_le_mul hcoeff hH01 (norm_nonneg _) (by
      exact add_nonneg (mul_nonneg Real.pi_pos.le (hamVecNorm_nonneg _ _ _ _))
        (mul_nonneg (by positivity) (hamVecNorm_nonneg _ _ _ _))))
  calc ‖castSymmVecField N s σ (s - s₁) σ χr‖
      ≤ homologicalConst a * ‖castSymmVecField N s σ (s - s₁) σ ⟨remFn, hrem⟩‖ := hsol
    _ ≤ homologicalConst a *
          ((Real.pi * hamVecNorm N (s - s₁) σ f' + (Real.pi / 2) * hamVecNorm N s σ f) *
            (2 * a * (latticeSpacing N) ^ s₁)) :=
        mul_le_mul_of_nonneg_left hpb_bound (homologicalConst_pos ha0 ha1).le
    _ = homologicalConst a *
          (Real.pi * hamVecNorm N (s - s₁) σ f' + (Real.pi / 2) * hamVecNorm N s σ f) *
          (2 * a * (latticeSpacing N) ^ s₁) := by ring

end HomologicalMixedBounds

end Papers.arxiv_0802_2211
