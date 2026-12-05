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

public import Papers.arxiv_0802_2211.KleinGordonExplicitChi1

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bilinear Site Bounds and First-Order Generator Splitting `χ₁ᵣ = χ₁ - χ₁₀` (`Lemma 3.7`)

This module formalizes the bilinear site-product estimates in periodic and skew-symmetric Dirichlet
Sobolev norms, the mixed-norm rescaled cubic differences `H₁^{res} - H₁`, and **Lemma 3.7
(`\label{C.l.1}`)** bounding the first-order splitting remainder `χ₁ᵣ = χ₁ - χ₁₀` from
`PhaseSpace N s σ` into `PhaseSpace N (s - s₁) σ`, under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-0802.2211».norm_ofSiteSeq_mul_le`,
  `Papers.«arxiv-0802.2211».norm_ofSiteSeq_stepSeq_mul_le`: polarized bilinear site-product
  bounds in periodic and skew-symmetric Dirichlet Sobolev norms.
* `Papers.«arxiv-0802.2211».norm_castSymmVecField_hamH1PBC_rescaled_sub_le`,
  `Papers.«arxiv-0802.2211».norm_castSymmVecField_hamH1Skew_rescaled_sub_le`: mixed-norm bounds
  for `H₁^{res} - H₁`.
* `Papers.«arxiv-0802.2211».chi1rPBC`, `chi1rSkew`, `norm_castSymmVecField_chi1rPBC_le`,
  `norm_castSymmVecField_chi1rSkew_le`: **Lemma 3.7 (`\label{C.l.1}`)** mixed-norm bounds.
-/

public section

namespace Papers.arxiv_0802_2211

section BilinearSiteBounds

private noncomputable def bilinearCMM {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (B : E →L[ℝ] E →L[ℝ] F) :
    ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ E) F where
  toFun v := B (v 0) (v 1)
  map_update_add' v i x y := by
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
    · simp only [Function.update_self, Function.update_of_ne one_ne_zero, map_add, add_apply]
    · simp only [Function.update_self, Function.update_of_ne zero_ne_one, map_add]
  map_update_smul' v i c x := by
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
    · simp only [Function.update_self, Function.update_of_ne one_ne_zero, map_smul, smul_apply,
        RingHom.id_apply]
    · simp only [Function.update_self, Function.update_of_ne zero_ne_one, map_smul,
        RingHom.id_apply]
  cont :=
    have h0 : Continuous fun v : Fin 2 → E ↦ v 0 := continuous_apply 0
    have h1 : Continuous fun v : Fin 2 → E ↦ v 1 := continuous_apply 1
    B.isBoundedBilinearMap.continuous.comp (h0.prodMk h1)

private lemma bilinearCMM_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (B : E →L[ℝ] E →L[ℝ] F) (v : Fin 2 → E) :
    bilinearCMM B v = B (v 0) (v 1) := rfl

/-- Bilinear site-product bound `‖(p_j q_j)‖_{s,σ} ≤ cubicPBCHamConst s * ‖p‖_{s,σ} * ‖q‖_{s,σ}`
for `1/2 < s` and `σ ≥ 0`. -/
theorem norm_ofSiteSeq_mul_le (N : ℕ) {s σ : ℝ} (hs : 1 / 2 < s) (hσ : 0 ≤ σ)
    (p q : WeightedSeq N s σ) :
    ‖ofSiteSeq N s σ (fun j ↦ toSiteSeq p j * toSiteSeq q j)‖ ≤
      cubicPBCHamConst s * ‖p‖ * ‖q‖ := by
  let innerLM (u : WeightedSeq N s σ) : WeightedSeq N s σ →L[ℝ] WeightedSeq N s σ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun v ↦ ofSiteSeq N s σ (fun j ↦ toSiteSeq u j * toSiteSeq v j)
        map_add' := fun v₁ v₂ ↦ by
          ext k
          simp only [ofSiteSeq_coeff, toSiteSeq_add, WeightedSeq.add_coeff]
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
        map_smul' := fun (c : ℝ) (v : WeightedSeq N s σ) ↦ by
          ext k
          simp only [ofSiteSeq_coeff, toSiteSeq_smul, WeightedSeq.smul_coeff, RingHom.id_apply,
            Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by ring }
  let outerLM : WeightedSeq N s σ →L[ℝ] WeightedSeq N s σ →L[ℝ] WeightedSeq N s σ :=
    LinearMap.toContinuousLinearMap
      { toFun := innerLM
        map_add' := fun u₁ u₂ ↦ ContinuousLinearMap.ext fun v ↦ by
          ext k
          change (ofSiteSeq N s σ (fun j ↦ toSiteSeq (u₁ + u₂) j * toSiteSeq v j)).coeff k =
            (ofSiteSeq N s σ (fun j ↦ toSiteSeq u₁ j * toSiteSeq v j)).coeff k +
              (ofSiteSeq N s σ (fun j ↦ toSiteSeq u₂ j * toSiteSeq v j)).coeff k
          simp only [ofSiteSeq_coeff, toSiteSeq_add]
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
        map_smul' := fun (c : ℝ) (u : WeightedSeq N s σ) ↦ ContinuousLinearMap.ext fun v ↦ by
          ext k
          change (ofSiteSeq N s σ (fun j ↦ toSiteSeq (c • u) j * toSiteSeq v j)).coeff k =
            c * (ofSiteSeq N s σ (fun j ↦ toSiteSeq u j * toSiteSeq v j)).coeff k
          simp only [ofSiteSeq_coeff, toSiteSeq_smul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by ring }
  let M : ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ WeightedSeq N s σ) (WeightedSeq N s σ) :=
    bilinearCMM outerLM
  have hM_apply : ∀ u : Fin 2 → WeightedSeq N s σ,
      M u = ofSiteSeq N s σ (fun j ↦ toSiteSeq (u 0) j * toSiteSeq (u 1) j) := fun u ↦ by
    change bilinearCMM outerLM u = _
    rw [bilinearCMM_apply]
    simp [outerLM, innerLM]
  have hMsymm : M.toMultilinearMap.IsSymmetric := by
    rw [MultilinearMap.isSymmetric_iff]; intro τ v
    have h01 : (v (τ 0) = v 0 ∧ v (τ 1) = v 1) ∨ (v (τ 0) = v 1 ∧ v (τ 1) = v 0) := by
      rcases Fin.exists_fin_two.mp ⟨τ 0, rfl⟩ with h | h <;>
      rcases Fin.exists_fin_two.mp ⟨τ 1, rfl⟩ with h' | h'
      · exfalso; exact absurd (τ.injective (h.trans h'.symm)) (by decide)
      · left; exact ⟨congrArg v h, congrArg v h'⟩
      · right; exact ⟨congrArg v h, congrArg v h'⟩
      · exfalso; exact absurd (τ.injective (h.trans h'.symm)) (by decide)
    change M (v ∘ τ) = M v
    rw [hM_apply, hM_apply]
    rcases h01 with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> simp only [Function.comp_apply, ha, hb]
    congr 1; ext j; ring
  have hdiag : ∀ w : WeightedSeq N s σ, ‖M (fun _ ↦ w)‖ ≤ cubicPBCHamConst s * ‖w‖ ^ 2 :=
    fun w ↦ by
      have hm : M (fun _ ↦ w) = ofSiteSeq N s σ (fun j ↦ toSiteSeq w j ^ 2) := by
        rw [hM_apply]; congr 1; ext j; ring
      rw [hm]; exact norm_ofSiteSeq_sq_le N hs hσ w
  have hMp : M ![p, q] = ofSiteSeq N s σ (fun j ↦ toSiteSeq p j * toSiteSeq q j) := hM_apply ![p, q]
  rw [← hMp]
  exact (opNorm_symmBilinear_le_of_diag M hMsymm hdiag ![p, q]).trans_eq (by simp)

/-- Bilinear step-product bound on skew-symmetric sequences for `1/2 < s < 5/2`:
`‖(s_j p_j q_j)‖_{s,0} ≤ cubicDBCHamConst s * ‖p‖_{s,0} * ‖q‖_{s,0}`. -/
theorem norm_ofSiteSeq_stepSeq_mul_le (N : ℕ) {s : ℝ} (hs1 : 1 / 2 < s) (hs2 : s < 5 / 2)
    {p q : WeightedSeq N s 0}
    (hp : ∀ j : LatticeIdx N, toSiteSeq p (reflectIdx N j) = -toSiteSeq p j)
    (hq : ∀ j : LatticeIdx N, toSiteSeq q (reflectIdx N j) = -toSiteSeq q j) :
    ‖ofSiteSeq N s 0 (fun j ↦ stepSeq j.1 * toSiteSeq p j * toSiteSeq q j)‖ ≤
      cubicDBCHamConst s * ‖p‖ * ‖q‖ := by
  let sk : WeightedSeq N s 0 →L[ℝ] WeightedSeq N s 0 :=
    LinearMap.toContinuousLinearMap
      { toFun := fun w ↦ (skewProj N s 0 ⟨w, 0⟩).1
        map_add' := fun _ _ ↦ by
          ext k
          change (skewProj N s 0 ⟨_ + _, 0⟩).1.coeff k =
            (skewProj N s 0 ⟨_, 0⟩).1.coeff k + (skewProj N s 0 ⟨_, 0⟩).1.coeff k
          simp only [WeightedSeq.add_coeff, skewProj_fst_coeff]
          split_ifs <;> ring
        map_smul' := fun (c : ℝ) (w : WeightedSeq N s 0) ↦ by
          ext k
          change (skewProj N s 0 ⟨c • w, 0⟩).1.coeff k = c * (skewProj N s 0 ⟨w, 0⟩).1.coeff k
          simp only [WeightedSeq.smul_coeff, skewProj_fst_coeff]
          split_ifs <;> ring }
  have hsk_norm : ∀ w, ‖sk w‖ ≤ ‖w‖ := fun w ↦ by
    have h0 : ∀ u : WeightedSeq N s 0, ‖(⟨u, 0⟩ : PhaseSpace N s 0)‖ = ‖u‖ := fun u ↦
      (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1
        (by rw [PhaseSpace.norm_sq_eq, norm_zero]; ring)
    have h1 : ‖sk w‖ ≤ ‖skewProj N s 0 ⟨w, 0⟩‖ :=
      (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1
        (by rw [PhaseSpace.norm_sq_eq]; exact le_add_of_nonneg_right (sq_nonneg _))
    exact h1.trans ((norm_skewProj_le N s 0 ⟨w, 0⟩).trans_eq (h0 w))
  have hsk_skew : ∀ w j, toSiteSeq (sk w) (reflectIdx N j) = -toSiteSeq (sk w) j := fun w j ↦
    ((isSkewSymmetric_def _ ▸ isSkewSymmetric_skewProj N s 0 ⟨w, 0⟩) j).1
  have hsk_self : ∀ {w : WeightedSeq N s 0},
      (∀ j, toSiteSeq w (reflectIdx N j) = -toSiteSeq w j) → sk w = w := fun {w} hw ↦ by
    ext k; change (skewProj N s 0 ⟨w, 0⟩).1.coeff k = w.coeff k
    rw [skewProj_fst_coeff]; split_ifs with hk
    · rfl
    · exact ((toSiteSeq_reflectIdx_eq_neg_iff N w).1 hw k (by omega)).symm
  let innerLM (u : WeightedSeq N s 0) : WeightedSeq N s 0 →L[ℝ] WeightedSeq N s 0 :=
    LinearMap.toContinuousLinearMap
      { toFun := fun v ↦
          ofSiteSeq N s 0 (fun j ↦ stepSeq j.1 * toSiteSeq (sk u) j * toSiteSeq (sk v) j)
        map_add' := fun v₁ v₂ ↦ by
          ext k
          simp only [ofSiteSeq_coeff, map_add, toSiteSeq_add, WeightedSeq.add_coeff]
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
        map_smul' := fun (c : ℝ) (v : WeightedSeq N s 0) ↦ by
          ext k
          simp only [ofSiteSeq_coeff, map_smul, toSiteSeq_smul, WeightedSeq.smul_coeff,
            RingHom.id_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by ring }
  let outerLM : WeightedSeq N s 0 →L[ℝ] WeightedSeq N s 0 →L[ℝ] WeightedSeq N s 0 :=
    LinearMap.toContinuousLinearMap
      { toFun := innerLM
        map_add' := fun u₁ u₂ ↦ ContinuousLinearMap.ext fun v ↦ by
          ext k
          change (ofSiteSeq N s 0 (fun j ↦ stepSeq j.1 * toSiteSeq (sk (u₁ + u₂)) j *
              toSiteSeq (sk v) j)).coeff k =
            (ofSiteSeq N s 0 (fun j ↦ stepSeq j.1 * toSiteSeq (sk u₁) j *
              toSiteSeq (sk v) j)).coeff k +
            (ofSiteSeq N s 0 (fun j ↦ stepSeq j.1 * toSiteSeq (sk u₂) j *
              toSiteSeq (sk v) j)).coeff k
          simp only [ofSiteSeq_coeff, map_add, toSiteSeq_add]
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
        map_smul' := fun (c : ℝ) (u : WeightedSeq N s 0) ↦ ContinuousLinearMap.ext fun v ↦ by
          ext k
          change (ofSiteSeq N s 0 (fun j ↦ stepSeq j.1 * toSiteSeq (sk (c • u)) j *
              toSiteSeq (sk v) j)).coeff k =
            c * (ofSiteSeq N s 0 (fun j ↦ stepSeq j.1 * toSiteSeq (sk u) j *
              toSiteSeq (sk v) j)).coeff k
          simp only [ofSiteSeq_coeff, map_smul, toSiteSeq_smul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by ring }
  let M : ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ WeightedSeq N s 0) (WeightedSeq N s 0) :=
    bilinearCMM outerLM
  have hM_apply : ∀ u : Fin 2 → WeightedSeq N s 0,
      M u = ofSiteSeq N s 0 (fun j ↦ stepSeq j.1 * toSiteSeq (sk (u 0)) j *
        toSiteSeq (sk (u 1)) j) := fun u ↦ by
    change bilinearCMM outerLM u = _
    rw [bilinearCMM_apply]
    simp [outerLM, innerLM]
  have hMsymm : M.toMultilinearMap.IsSymmetric := by
    rw [MultilinearMap.isSymmetric_iff]; intro τ v
    have h01 : (v (τ 0) = v 0 ∧ v (τ 1) = v 1) ∨ (v (τ 0) = v 1 ∧ v (τ 1) = v 0) := by
      rcases Fin.exists_fin_two.mp ⟨τ 0, rfl⟩ with h | h <;>
      rcases Fin.exists_fin_two.mp ⟨τ 1, rfl⟩ with h' | h'
      · exfalso; exact absurd (τ.injective (h.trans h'.symm)) (by decide)
      · left; exact ⟨congrArg v h, congrArg v h'⟩
      · right; exact ⟨congrArg v h, congrArg v h'⟩
      · exfalso; exact absurd (τ.injective (h.trans h'.symm)) (by decide)
    change M (v ∘ τ) = M v
    rw [hM_apply, hM_apply]
    rcases h01 with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> simp only [Function.comp_apply, ha, hb]
    congr 1; ext j; ring
  have hdiag : ∀ w : WeightedSeq N s 0, ‖M (fun _ ↦ w)‖ ≤ cubicDBCHamConst s * ‖w‖ ^ 2 :=
    fun w ↦ by
      have hm : M (fun _ ↦ w) =
          ofSiteSeq N s 0 (fun j ↦ stepSeq j.1 * toSiteSeq (sk w) j ^ 2) := by
        rw [hM_apply]; congr 1; ext j; ring
      rw [hm]
      calc ‖ofSiteSeq N s 0 (fun j ↦ stepSeq j.1 * toSiteSeq (sk w) j ^ 2)‖
          ≤ cubicDBCHamConst s * ‖sk w‖ ^ 2 :=
            norm_ofSiteSeq_stepSeq_mul_sq_le N hs1 hs2 (hsk_skew w)
        _ ≤ cubicDBCHamConst s * ‖w‖ ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hsk_norm w) 2)
              (cubicDBCHamConst_pos hs1).le
  have hMp : M ![p, q] = ofSiteSeq N s 0 (fun j ↦ stepSeq j.1 * toSiteSeq p j * toSiteSeq q j) := by
    rw [hM_apply]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hsk_self hp, hsk_self hq]
  rw [← hMp]
  exact (opNorm_symmBilinear_le_of_diag M hMsymm hdiag ![p, q]).trans_eq (by simp)

end BilinearSiteBounds

section Lemma38Splitting

/-- Mixed-norm bound for the rescaled PBC cubic difference `H₁^{PBC, res} - H₁^{PBC}` from
`P_{s,σ}` to `P_{s - s₁, σ}` (`1/2 < s - s₁`, `0 ≤ s₁ ≤ 2`, `σ ≥ 0`, `a ≥ 0`). -/
theorem norm_castSymmVecField_hamH1PBC_rescaled_sub_le (N : ℕ) {s σ a s₁ : ℝ}
    (hs' : 1 / 2 < s - s₁) (hσ : 0 ≤ σ) (ha : 0 ≤ a) (hs0 : 0 ≤ s₁) (hs2 : s₁ ≤ 2) (α : ℝ) :
    ‖castSymmVecField N s σ (s - s₁) σ
        ⟨fun w ↦ hamH1PBC α (fromRescaledFourier N s σ a ha w) - hamH1PBC α w,
          ((isHomogHamClass_hamH1PBC N s σ α).comp_clm
            (fromRescaledFourier N s σ a ha).toLinearMap.toContinuousLinearMap).sub
            (isHomogHamClass_hamH1PBC N s σ α)⟩‖ ≤
      (cubicPBCHamConst s + 2 * cubicPBCHamConst (s - s₁)) * |α| * a * (latticeSpacing N) ^ s₁ := by
  have hs : 1 / 2 < s := by linarith
  let H₁res : PhaseSpace N s σ → ℝ := fun w ↦ hamH1PBC α (fromRescaledFourier N s σ a ha w)
  let Hdiff : HomogHamSpace N s σ 1 :=
    ⟨fun w ↦ H₁res w - hamH1PBC α w,
      ((isHomogHamClass_hamH1PBC N s σ α).comp_clm
        (fromRescaledFourier N s σ a ha).toLinearMap.toContinuousLinearMap).sub
        (isHomogHamClass_hamH1PBC N s σ α)⟩
  let B := castSymmVecField N s σ (s - s₁) σ Hdiff
  have hBsymm : B.toMultilinearMap.IsSymmetric := by
    rw [MultilinearMap.isSymmetric_iff]; intro τ v
    dsimp only [B]; simp only [ContinuousMultilinearMap.coe_coe, castSymmVecField_apply]
    exact congrArg (phaseCast N s σ (s - s₁) σ) (Hdiff.symmVecField_spec.1.apply_comp τ v)
  have hKnn : 0 ≤ (cubicPBCHamConst s + 2 * cubicPBCHamConst (s - s₁)) * |α| * a *
      (latticeSpacing N) ^ s₁ :=
    mul_nonneg (mul_nonneg (mul_nonneg (add_nonneg (cubicPBCHamConst_pos hs).le
      (mul_nonneg (by norm_num) (cubicPBCHamConst_pos hs').le)) (abs_nonneg α)) ha)
      (Real.rpow_nonneg (latticeSpacing_pos N).le _)
  have hdiag : ∀ w : PhaseSpace N s σ,
      ‖B (fun _ ↦ w)‖ ≤
        (cubicPBCHamConst s + 2 * cubicPBCHamConst (s - s₁)) * |α| * a *
          (latticeSpacing N) ^ s₁ * ‖w‖ ^ 2 := fun w ↦ by
    rw [castSymmVecField_apply, ← Hdiff.symmVecField_spec.2 w]
    have hXsub : (phaseSymplecticForm N s σ).hamiltonianVectorField Hdiff w =
        (phaseSymplecticForm N s σ).hamiltonianVectorField H₁res w -
          (phaseSymplecticForm N s σ).hamiltonianVectorField (hamH1PBC α) w :=
      (phaseSymplecticForm N s σ).hamiltonianVectorField_sub
        (((isHomogHamClass_hamH1PBC N s σ α).comp_clm
          (fromRescaledFourier N s σ a ha).toLinearMap.toContinuousLinearMap).differentiable w)
        ((isHomogHamClass_hamH1PBC N s σ α).differentiable w)
    let w_res := fromRescaledFourier N s σ a ha w
    let Y : PhaseSpace N s σ :=
      (phaseSymplecticForm N s σ).hamiltonianVectorField (hamH1PBC α) w_res
    have hXres : (phaseSymplecticForm N s σ).hamiltonianVectorField H₁res w =
        toRescaledFourier N s σ a ha Y :=
      hamiltonianVectorField_comp_fromRescaledFourier ha ((contDiff_hamH1PBC α).differentiable
        (by simp)) w
    have hsplit : phaseCast N s σ (s - s₁) σ
          ((phaseSymplecticForm N s σ).hamiltonianVectorField Hdiff w) =
        phaseCast N s σ (s - s₁) σ (toRescaledFourier N s σ a ha Y - Y) +
          phaseCast N s σ (s - s₁) σ (Y -
            (phaseSymplecticForm N s σ).hamiltonianVectorField (hamH1PBC α) w) := by
      rw [hXsub, hXres, ← map_add]; congr 1; abel
    have ht1 : ‖phaseCast N s σ (s - s₁) σ (toRescaledFourier N s σ a ha Y - Y)‖ ≤
        cubicPBCHamConst s * |α| * a * (latticeSpacing N) ^ s₁ * ‖w‖ ^ 2 := by
      have hsub := norm_cast_toRescaledFourier_sub_le N (s := s - s₁) (σ := σ) ha hs0 hs2
        (phaseCast N s σ ((s - s₁) + s₁) σ Y)
      have hcastY : phaseCast N ((s - s₁) + s₁) σ (s - s₁) σ
            (toRescaledFourier N ((s - s₁) + s₁) σ a ha (phaseCast N s σ ((s - s₁) + s₁) σ Y) -
              phaseCast N s σ ((s - s₁) + s₁) σ Y) =
          phaseCast N s σ (s - s₁) σ (toRescaledFourier N s σ a ha Y - Y) := by
        ext k <;> simp
      rw [hcastY] at hsub
      have hYn_eq : ‖phaseCast N s σ ((s - s₁) + s₁) σ Y‖ = ‖Y‖ := by
        rw [show (s - s₁) + s₁ = s by ring, phaseCast_self]
      have hYbd : ‖Y‖ ≤ cubicPBCHamConst s * |α| * ‖w‖ ^ 2 := by
        have hy0 := norm_hamiltonianVectorField_hamH1PBC_le N hs hσ α ⟨0, w_res.2⟩
        have hy_eq : (phaseSymplecticForm N s σ).hamiltonianVectorField (hamH1PBC α) ⟨0, w_res.2⟩ =
            Y := by simp only [Y, hamiltonianVectorField_hamH1PBC]
        have hq : ‖(⟨0, w_res.2⟩ : PhaseSpace N s σ)‖ ≤ ‖w‖ := by
          have h0 : ‖(⟨0, w_res.2⟩ : PhaseSpace N s σ)‖ = ‖w_res.2‖ :=
            (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1
              (by rw [PhaseSpace.norm_sq_eq, norm_zero]; ring)
          have hw2 : ‖w.2‖ ≤ ‖w‖ :=
            (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1
              (by rw [PhaseSpace.norm_sq_eq]; exact le_add_of_nonneg_left (sq_nonneg _))
          exact h0 ▸ (norm_fromRescaledFourier_snd_le N s σ ha w).trans hw2
        rw [hy_eq] at hy0
        exact hy0.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hq 2)
          (mul_nonneg (cubicPBCHamConst_pos hs).le (abs_nonneg α)))
      rw [hYn_eq] at hsub
      calc ‖phaseCast N s σ (s - s₁) σ (toRescaledFourier N s σ a ha Y - Y)‖
          ≤ a * (latticeSpacing N) ^ s₁ * ‖Y‖ := hsub
        _ ≤ a * (latticeSpacing N) ^ s₁ * (cubicPBCHamConst s * |α| * ‖w‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hYbd
              (mul_nonneg ha (Real.rpow_nonneg (latticeSpacing_pos N).le _))
        _ = cubicPBCHamConst s * |α| * a * (latticeSpacing N) ^ s₁ * ‖w‖ ^ 2 := by ring
    have ht2 : ‖phaseCast N s σ (s - s₁) σ (Y -
          (phaseSymplecticForm N s σ).hamiltonianVectorField (hamH1PBC α) w)‖ ≤
        2 * cubicPBCHamConst (s - s₁) * |α| * a * (latticeSpacing N) ^ s₁ * ‖w‖ ^ 2 := by
      let dq : WeightedSeq N (s - s₁) σ :=
        weightedCast N s σ (s - s₁) σ (w_res.2 - w.2)
      let sqq : WeightedSeq N (s - s₁) σ :=
        weightedCast N s σ (s - s₁) σ (w_res.2 + w.2)
      have heq_vec : phaseCast N s σ (s - s₁) σ (Y -
            (phaseSymplecticForm N s σ).hamiltonianVectorField (hamH1PBC α) w) =
          (-α) • ⟨ofSiteSeq N (s - s₁) σ (fun j ↦ toSiteSeq dq j * toSiteSeq sqq j), 0⟩ := by
        dsimp [Y]; rw [hamiltonianVectorField_hamH1PBC, hamiltonianVectorField_hamH1PBC]
        ext k
        · simp only [dq, sqq, PhaseSpace.smul_fst, phaseCast_fst, weightedCast_coeff,
            PhaseSpace.sub_fst, WeightedSeq.sub_coeff, WeightedSeq.smul_coeff, ofSiteSeq_coeff,
            toSiteSeq_weightedCast, toSiteSeq_sub, toSiteSeq_add, Finset.mul_sum]
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
        · simp
      have h0 : ‖(⟨ofSiteSeq N (s - s₁) σ (fun j ↦ toSiteSeq dq j * toSiteSeq sqq j), 0⟩ :
          PhaseSpace N (s - s₁) σ)‖ =
          ‖ofSiteSeq N (s - s₁) σ (fun j ↦ toSiteSeq dq j * toSiteSeq sqq j)‖ :=
        (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1
          (by rw [PhaseSpace.norm_sq_eq, norm_zero]; ring)
      have hdq : ‖dq‖ ≤ a * (latticeSpacing N) ^ s₁ * ‖w‖ := by
        have hwdiff : ‖dq‖ ≤ ‖phaseCast N s σ (s - s₁) σ (w_res - w)‖ :=
          (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1
            (by rw [PhaseSpace.norm_sq_eq]; simp [dq])
        have hsub := norm_cast_fromRescaledFourier_sub_le N (s := s - s₁) (σ := σ) ha hs0 hs2
          (phaseCast N s σ ((s - s₁) + s₁) σ w)
        have hcw : phaseCast N ((s - s₁) + s₁) σ (s - s₁) σ
              (fromRescaledFourier N ((s - s₁) + s₁) σ a ha (phaseCast N s σ ((s - s₁) + s₁) σ w) -
                phaseCast N s σ ((s - s₁) + s₁) σ w) =
            phaseCast N s σ (s - s₁) σ (w_res - w) := by
          ext k <;> simp [w_res]
        rw [hcw, show (s - s₁) + s₁ = s by ring, phaseCast_self] at hsub
        exact hwdiff.trans hsub
      have hsqq : ‖sqq‖ ≤ 2 * ‖w‖ := by
        have h1 : ‖sqq‖ ≤ ‖w_res.2 + w.2‖ :=
          norm_weightedCast_le (by linarith) le_rfl (w_res.2 + w.2)
        have hw2 : ‖w.2‖ ≤ ‖w‖ :=
          (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1
            (by rw [PhaseSpace.norm_sq_eq]; exact le_add_of_nonneg_left (sq_nonneg _))
        have hres2 : ‖w_res.2‖ ≤ ‖w‖ := (norm_fromRescaledFourier_snd_le N s σ ha w).trans hw2
        exact h1.trans ((norm_add_le _ _).trans (by linarith))
      rw [heq_vec, norm_smul, Real.norm_eq_abs, abs_neg, h0]
      calc |α| * ‖ofSiteSeq N (s - s₁) σ (fun j ↦ toSiteSeq dq j * toSiteSeq sqq j)‖
          ≤ |α| * (cubicPBCHamConst (s - s₁) * ‖dq‖ * ‖sqq‖) :=
            mul_le_mul_of_nonneg_left (norm_ofSiteSeq_mul_le N hs' hσ dq sqq) (abs_nonneg α)
        _ ≤ |α| * (cubicPBCHamConst (s - s₁) *
              (a * (latticeSpacing N) ^ s₁ * ‖w‖) * (2 * ‖w‖)) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ hsqq (norm_nonneg _)
              (mul_nonneg (cubicPBCHamConst_pos hs').le (mul_nonneg
                (mul_nonneg ha (Real.rpow_nonneg (latticeSpacing_pos N).le _)) (norm_nonneg _))))
              (abs_nonneg α)
            exact mul_le_mul_of_nonneg_left hdq (cubicPBCHamConst_pos hs').le
        _ = 2 * cubicPBCHamConst (s - s₁) * |α| * a * (latticeSpacing N) ^ s₁ * ‖w‖ ^ 2 := by ring
    rw [hsplit]
    exact (norm_add_le _ _).trans ((add_le_add ht1 ht2).trans_eq (by ring))
  exact ContinuousMultilinearMap.opNorm_le_bound hKnn fun v ↦
    (opNorm_symmBilinear_le_of_diag B hBsymm hdiag v).trans_eq (by simp [Fin.prod_univ_two]; ring)

/-- Mixed-norm bound for the rescaled DBC skew-symmetric cubic difference
`H₁^{skew, res} - H₁^{skew}` from `P_{s,0}` to `P_{s - s₁, 0}`
(`1/2 < s < 5/2`, `0 ≤ s₁ < s - 1/2`, `a ≥ 0`). -/
theorem norm_castSymmVecField_hamH1Skew_rescaled_sub_le (N : ℕ) {s a s₁ : ℝ}
    (hs' : 1 / 2 < s - s₁) (hs2' : s < 5 / 2) (ha : 0 ≤ a) (hs0 : 0 ≤ s₁) (α : ℝ) :
    ‖castSymmVecField N s 0 (s - s₁) 0
        ⟨fun w ↦ hamH1Skew α (fromRescaledFourier N s 0 a ha w) - hamH1Skew α w,
          ((isHomogHamClass_hamH1Skew N s 0 α).comp_clm
            (fromRescaledFourier N s 0 a ha).toLinearMap.toContinuousLinearMap).sub
            (isHomogHamClass_hamH1Skew N s 0 α)⟩‖ ≤
      (cubicDBCHamConst s + 2 * cubicDBCHamConst (s - s₁)) * |α| * a * (latticeSpacing N) ^ s₁ := by
  have hs1 : 1 / 2 < s := by linarith
  have hs_le2 : s₁ ≤ 2 := by linarith
  have hs'' : s - s₁ < 5 / 2 := by linarith
  let H₁res : PhaseSpace N s 0 → ℝ := fun w ↦ hamH1Skew α (fromRescaledFourier N s 0 a ha w)
  let Hdiff : HomogHamSpace N s 0 1 :=
    ⟨fun w ↦ H₁res w - hamH1Skew α w,
      ((isHomogHamClass_hamH1Skew N s 0 α).comp_clm
        (fromRescaledFourier N s 0 a ha).toLinearMap.toContinuousLinearMap).sub
        (isHomogHamClass_hamH1Skew N s 0 α)⟩
  let B := castSymmVecField N s 0 (s - s₁) 0 Hdiff
  have hBsymm : B.toMultilinearMap.IsSymmetric := by
    rw [MultilinearMap.isSymmetric_iff]; intro τ v
    dsimp only [B]; simp only [ContinuousMultilinearMap.coe_coe, castSymmVecField_apply]
    exact congrArg (phaseCast N s 0 (s - s₁) 0) (Hdiff.symmVecField_spec.1.apply_comp τ v)
  have hKnn : 0 ≤ (cubicDBCHamConst s + 2 * cubicDBCHamConst (s - s₁)) * |α| * a *
      (latticeSpacing N) ^ s₁ :=
    mul_nonneg (mul_nonneg (mul_nonneg (add_nonneg (cubicDBCHamConst_pos hs1).le
      (mul_nonneg (by norm_num) (cubicDBCHamConst_pos hs').le)) (abs_nonneg α)) ha)
      (Real.rpow_nonneg (latticeSpacing_pos N).le _)
  have hdiag : ∀ w : PhaseSpace N s 0,
      ‖B (fun _ ↦ w)‖ ≤
        (cubicDBCHamConst s + 2 * cubicDBCHamConst (s - s₁)) * |α| * a *
          (latticeSpacing N) ^ s₁ * ‖w‖ ^ 2 := fun w ↦ by
    rw [castSymmVecField_apply, ← Hdiff.symmVecField_spec.2 w]
    have hXsub : (phaseSymplecticForm N s 0).hamiltonianVectorField Hdiff w =
        (phaseSymplecticForm N s 0).hamiltonianVectorField H₁res w -
          (phaseSymplecticForm N s 0).hamiltonianVectorField (hamH1Skew α) w :=
      (phaseSymplecticForm N s 0).hamiltonianVectorField_sub
        (((isHomogHamClass_hamH1Skew N s 0 α).comp_clm
          (fromRescaledFourier N s 0 a ha).toLinearMap.toContinuousLinearMap).differentiable w)
        ((isHomogHamClass_hamH1Skew N s 0 α).differentiable w)
    let ws := skewProj N s 0 w
    let w_res := fromRescaledFourier N s 0 a ha ws
    let Y : PhaseSpace N s 0 :=
      (phaseSymplecticForm N s 0).hamiltonianVectorField (hamH1 α) w_res
    have hXres : (phaseSymplecticForm N s 0).hamiltonianVectorField H₁res w =
        toRescaledFourier N s 0 a ha Y := by
      rw [hamiltonianVectorField_comp_fromRescaledFourier ha ((contDiff_hamH1Skew α).differentiable
        (by simp)) w, hamiltonianVectorField_hamH1Skew, skewProj_fromRescaledFourier]
    have hsplit : phaseCast N s 0 (s - s₁) 0
          ((phaseSymplecticForm N s 0).hamiltonianVectorField Hdiff w) =
        phaseCast N s 0 (s - s₁) 0 (toRescaledFourier N s 0 a ha Y - Y) +
          phaseCast N s 0 (s - s₁) 0 (Y -
            (phaseSymplecticForm N s 0).hamiltonianVectorField (hamH1 α) ws) := by
      rw [hXsub, hXres, hamiltonianVectorField_hamH1Skew, ← map_add]; congr 1; abel
    have hws_sk : IsSkewSymmetric ws := isSkewSymmetric_skewProj N s 0 w
    have hres_sk : IsSkewSymmetric w_res := by
      dsimp [w_res, ws]; rw [← skewProj_fromRescaledFourier]; exact isSkewSymmetric_skewProj N s 0 _
    have hws_norm : ‖ws‖ ≤ ‖w‖ := norm_skewProj_le N s 0 w
    have ht1 : ‖phaseCast N s 0 (s - s₁) 0 (toRescaledFourier N s 0 a ha Y - Y)‖ ≤
        cubicDBCHamConst s * |α| * a * (latticeSpacing N) ^ s₁ * ‖w‖ ^ 2 := by
      have hsub := norm_cast_toRescaledFourier_sub_le N (s := s - s₁) (σ := 0) ha hs0 hs_le2
        (phaseCast N s 0 ((s - s₁) + s₁) 0 Y)
      have hcastY : phaseCast N ((s - s₁) + s₁) 0 (s - s₁) 0
            (toRescaledFourier N ((s - s₁) + s₁) 0 a ha (phaseCast N s 0 ((s - s₁) + s₁) 0 Y) -
              phaseCast N s 0 ((s - s₁) + s₁) 0 Y) =
          phaseCast N s 0 (s - s₁) 0 (toRescaledFourier N s 0 a ha Y - Y) := by
        ext k <;> simp
      rw [hcastY, show (s - s₁) + s₁ = s by ring, phaseCast_self] at hsub
      have hYbd : ‖Y‖ ≤ cubicDBCHamConst s * |α| * ‖w‖ ^ 2 := by
        have h0w : IsSkewSymmetric (⟨0, w_res.2⟩ : PhaseSpace N s 0) := by
          rw [isSkewSymmetric_def]; intro j
          exact ⟨by simp, ((isSkewSymmetric_def w_res ▸ hres_sk) j).2⟩
        have hy0 := norm_hamiltonianVectorField_hamH1_le_of_isSkewSymmetric N hs1 hs2' α h0w
        have hy_eq : (phaseSymplecticForm N s 0).hamiltonianVectorField (hamH1 α) ⟨0, w_res.2⟩ =
            Y := by simp only [Y, hamiltonianVectorField_hamH1]
        have hq : ‖(⟨0, w_res.2⟩ : PhaseSpace N s 0)‖ ≤ ‖w‖ := by
          have h0 : ‖(⟨0, w_res.2⟩ : PhaseSpace N s 0)‖ = ‖w_res.2‖ :=
            (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1
              (by rw [PhaseSpace.norm_sq_eq, norm_zero]; ring)
          have hw2 : ‖ws.2‖ ≤ ‖ws‖ :=
            (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1
              (by rw [PhaseSpace.norm_sq_eq]; exact le_add_of_nonneg_left (sq_nonneg _))
          exact h0 ▸ (norm_fromRescaledFourier_snd_le N s 0 ha ws).trans (hw2.trans hws_norm)
        rw [hy_eq] at hy0
        exact hy0.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hq 2)
          (mul_nonneg (cubicDBCHamConst_pos hs1).le (abs_nonneg α)))
      calc ‖phaseCast N s 0 (s - s₁) 0 (toRescaledFourier N s 0 a ha Y - Y)‖
          ≤ a * (latticeSpacing N) ^ s₁ * ‖Y‖ := hsub
        _ ≤ a * (latticeSpacing N) ^ s₁ * (cubicDBCHamConst s * |α| * ‖w‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hYbd
              (mul_nonneg ha (Real.rpow_nonneg (latticeSpacing_pos N).le _))
        _ = cubicDBCHamConst s * |α| * a * (latticeSpacing N) ^ s₁ * ‖w‖ ^ 2 := by ring
    have ht2 : ‖phaseCast N s 0 (s - s₁) 0 (Y -
          (phaseSymplecticForm N s 0).hamiltonianVectorField (hamH1 α) ws)‖ ≤
        2 * cubicDBCHamConst (s - s₁) * |α| * a * (latticeSpacing N) ^ s₁ * ‖w‖ ^ 2 := by
      let dq : WeightedSeq N (s - s₁) 0 := weightedCast N s 0 (s - s₁) 0 (w_res.2 - ws.2)
      let sqq : WeightedSeq N (s - s₁) 0 := weightedCast N s 0 (s - s₁) 0 (w_res.2 + ws.2)
      have heq_vec : phaseCast N s 0 (s - s₁) 0 (Y -
            (phaseSymplecticForm N s 0).hamiltonianVectorField (hamH1 α) ws) =
          (-α) • ⟨ofSiteSeq N (s - s₁) 0 (fun j ↦ stepSeq j.1 * toSiteSeq dq j * toSiteSeq sqq j),
            0⟩ := by
        dsimp [Y]; rw [hamiltonianVectorField_hamH1, hamiltonianVectorField_hamH1]
        ext k
        · simp only [dq, sqq, PhaseSpace.smul_fst, phaseCast_fst, weightedCast_coeff,
            PhaseSpace.sub_fst, WeightedSeq.sub_coeff, WeightedSeq.smul_coeff, ofSiteSeq_coeff,
            toSiteSeq_weightedCast, toSiteSeq_sub, toSiteSeq_add, Finset.mul_sum]
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
        · simp
      have h0 : ‖(⟨ofSiteSeq N (s - s₁) 0
          (fun j ↦ stepSeq j.1 * toSiteSeq dq j * toSiteSeq sqq j), 0⟩ :
          PhaseSpace N (s - s₁) 0)‖ =
          ‖ofSiteSeq N (s - s₁) 0 (fun j ↦ stepSeq j.1 * toSiteSeq dq j * toSiteSeq sqq j)‖ :=
        (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1
          (by rw [PhaseSpace.norm_sq_eq, norm_zero]; ring)
      have hdq_sk : ∀ j, toSiteSeq dq (reflectIdx N j) = -toSiteSeq dq j := fun j ↦ by
        simp only [dq, toSiteSeq_weightedCast, toSiteSeq_sub,
          ((isSkewSymmetric_def w_res ▸ hres_sk) j).2,
          ((isSkewSymmetric_def ws ▸ hws_sk) j).2]; ring
      have hsqq_sk : ∀ j, toSiteSeq sqq (reflectIdx N j) = -toSiteSeq sqq j := fun j ↦ by
        simp only [sqq, toSiteSeq_weightedCast, toSiteSeq_add,
          ((isSkewSymmetric_def w_res ▸ hres_sk) j).2,
          ((isSkewSymmetric_def ws ▸ hws_sk) j).2]; ring
      have hdq : ‖dq‖ ≤ a * (latticeSpacing N) ^ s₁ * ‖w‖ := by
        have hwdiff : ‖dq‖ ≤ ‖phaseCast N s 0 (s - s₁) 0 (w_res - ws)‖ :=
          (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1
            (by rw [PhaseSpace.norm_sq_eq]; simp [dq])
        have hsub := norm_cast_fromRescaledFourier_sub_le N (s := s - s₁) (σ := 0) ha hs0 hs_le2
          (phaseCast N s 0 ((s - s₁) + s₁) 0 ws)
        have hcw : phaseCast N ((s - s₁) + s₁) 0 (s - s₁) 0
              (fromRescaledFourier N ((s - s₁) + s₁) 0 a ha (phaseCast N s 0 ((s - s₁) + s₁) 0 ws) -
                phaseCast N s 0 ((s - s₁) + s₁) 0 ws) =
            phaseCast N s 0 (s - s₁) 0 (w_res - ws) := by
          ext k <;> simp [w_res]
        rw [hcw, show (s - s₁) + s₁ = s by ring, phaseCast_self] at hsub
        exact hwdiff.trans (hsub.trans (mul_le_mul_of_nonneg_left hws_norm
          (mul_nonneg ha (Real.rpow_nonneg (latticeSpacing_pos N).le _))))
      have hsqq : ‖sqq‖ ≤ 2 * ‖w‖ := by
        have h1 : ‖sqq‖ ≤ ‖w_res.2 + ws.2‖ :=
          norm_weightedCast_le (by linarith) le_rfl (w_res.2 + ws.2)
        have hw2 : ‖ws.2‖ ≤ ‖w‖ :=
          ((pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1
            (by rw [PhaseSpace.norm_sq_eq]; exact le_add_of_nonneg_left (sq_nonneg _))).trans
            hws_norm
        have hres2 : ‖w_res.2‖ ≤ ‖w‖ := (norm_fromRescaledFourier_snd_le N s 0 ha ws).trans hw2
        exact h1.trans ((norm_add_le _ _).trans (by linarith))
      rw [heq_vec, norm_smul, Real.norm_eq_abs, abs_neg, h0]
      calc |α| * ‖ofSiteSeq N (s - s₁) 0 (fun j ↦ stepSeq j.1 * toSiteSeq dq j * toSiteSeq sqq j)‖
          ≤ |α| * (cubicDBCHamConst (s - s₁) * ‖dq‖ * ‖sqq‖) :=
            mul_le_mul_of_nonneg_left (norm_ofSiteSeq_stepSeq_mul_le N hs' hs'' hdq_sk hsqq_sk)
              (abs_nonneg α)
        _ ≤ |α| * (cubicDBCHamConst (s - s₁) *
              (a * (latticeSpacing N) ^ s₁ * ‖w‖) * (2 * ‖w‖)) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ hsqq (norm_nonneg _)
              (mul_nonneg (cubicDBCHamConst_pos hs').le (mul_nonneg
                (mul_nonneg ha (Real.rpow_nonneg (latticeSpacing_pos N).le _)) (norm_nonneg _))))
              (abs_nonneg α)
            exact mul_le_mul_of_nonneg_left hdq (cubicDBCHamConst_pos hs').le
        _ = 2 * cubicDBCHamConst (s - s₁) * |α| * a * (latticeSpacing N) ^ s₁ * ‖w‖ ^ 2 := by ring
    rw [hsplit]
    exact (norm_add_le _ _).trans ((add_le_add ht1 ht2).trans_eq (by ring))
  exact ContinuousMultilinearMap.opNorm_le_bound hKnn fun v ↦
    (opNorm_symmBilinear_le_of_diag B hBsymm hdiag v).trans_eq (by simp [Fin.prod_univ_two]; ring)

/-- Constant `C₈(s, s₁, a)` in Lemma 3.7 (`\label{C.l.1}`) for periodic boundary conditions. -/
noncomputable def chi1rPBCConst (s s₁ a : ℝ) : ℝ :=
  homologicalConst a * (Real.pi * cubicPBCHamConst (s - s₁) +
    (Real.pi / 2) * cubicPBCHamConst s) * (2 * a) +
    (Real.pi / 2) * (cubicPBCHamConst s + 2 * cubicPBCHamConst (s - s₁)) * a

lemma chi1rPBCConst_nonneg {s s₁ a : ℝ} (hs : 1 / 2 < s) (hs' : 1 / 2 < s - s₁)
    (ha0 : 0 ≤ a) (ha1 : a < 1 / 3) : 0 ≤ chi1rPBCConst s s₁ a := by
  dsimp [chi1rPBCConst]
  have hc := (homologicalConst_pos ha0 ha1).le
  have hg1 := (cubicPBCHamConst_pos hs).le
  have hg2 := (cubicPBCHamConst_pos hs').le
  have hpi := Real.pi_pos.le
  positivity

/-- Constant `C₈(s, s₁, a)` in Lemma 3.7 (`\label{C.l.1}`) for Dirichlet/skew-symmetric BCs. -/
noncomputable def chi1rDBCConst (s s₁ a : ℝ) : ℝ :=
  homologicalConst a * (Real.pi * cubicDBCHamConst (s - s₁) +
    (Real.pi / 2) * cubicDBCHamConst s) * (2 * a) +
    (Real.pi / 2) * (cubicDBCHamConst s + 2 * cubicDBCHamConst (s - s₁)) * a

lemma chi1rDBCConst_nonneg {s s₁ a : ℝ} (hs : 1 / 2 < s) (hs' : 1 / 2 < s - s₁)
    (ha0 : 0 ≤ a) (ha1 : a < 1 / 3) : 0 ≤ chi1rDBCConst s s₁ a := by
  dsimp [chi1rDBCConst]
  have hc := (homologicalConst_pos ha0 ha1).le
  have hg1 := (cubicDBCHamConst_pos hs).le
  have hg2 := (cubicDBCHamConst_pos hs').le
  have hpi := Real.pi_pos.le
  positivity

/-- First-order splitting remainder `χ₁ᵣ^{PBC} = χ₁^{PBC} - χ₁₀^{PBC}` in rescaled coordinates. -/
noncomputable def chi1rPBC {N : ℕ} {s σ a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1 / 3) (α : ℝ) :
    PhaseSpace N s σ → ℝ :=
  birkhoffGen1 ha0 ha1
    ((isHomogHamClass_hamH1PBC N s σ α).comp_clm
      (fromRescaledFourier N s σ a ha0).toLinearMap.toContinuousLinearMap) - chi10PBC α

lemma chi1rPBC_def {N : ℕ} {s σ a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1 / 3) (α : ℝ) :
    chi1rPBC (N := N) (s := s) (σ := σ) ha0 ha1 α =
      birkhoffGen1 ha0 ha1
        ((isHomogHamClass_hamH1PBC N s σ α).comp_clm
          (fromRescaledFourier N s σ a ha0).toLinearMap.toContinuousLinearMap) -
        chi10PBC α := by
  rfl

theorem isHomogHamClass_chi1rPBC {N : ℕ} {s σ a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1 / 3) (α : ℝ) :
    IsHomogHamClass N s σ 1 (chi1rPBC (N := N) (s := s) (σ := σ) ha0 ha1 α) :=
  (birkhoffGen1_isHomog ha0 ha1 _).sub (isHomogHamClass_chi10PBC N s σ α)

/-- First-order splitting remainder `χ₁ᵣ^{skew} = χ₁^{skew} - χ₁₀^{skew}` in rescaled coords. -/
noncomputable def chi1rSkew {N : ℕ} {s σ a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1 / 3) (α : ℝ) :
    PhaseSpace N s σ → ℝ :=
  birkhoffGen1 ha0 ha1
    ((isHomogHamClass_hamH1Skew N s σ α).comp_clm
      (fromRescaledFourier N s σ a ha0).toLinearMap.toContinuousLinearMap) - chi10Skew α

lemma chi1rSkew_def {N : ℕ} {s σ a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1 / 3) (α : ℝ) :
    chi1rSkew (N := N) (s := s) (σ := σ) ha0 ha1 α =
      birkhoffGen1 ha0 ha1
        ((isHomogHamClass_hamH1Skew N s σ α).comp_clm
          (fromRescaledFourier N s σ a ha0).toLinearMap.toContinuousLinearMap) -
        chi10Skew α := by
  rfl

theorem isHomogHamClass_chi1rSkew {N : ℕ} {s σ a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1 / 3) (α : ℝ) :
    IsHomogHamClass N s σ 1 (chi1rSkew (N := N) (s := s) (σ := σ) ha0 ha1 α) :=
  (birkhoffGen1_isHomog ha0 ha1 _).sub (isHomogHamClass_chi10Skew N s σ α)

/-- **Lemma 3.7 (`\label{C.l.1}`, PBC)**:
`‖castSymmVecField (χ₁^{PBC} - χ₁₀^{PBC})‖ ≤ C₈(s, s₁, a) |α| μ^{s₁}`
for `1/2 < s`, `0 ≤ σ`, `0 ≤ s₁ < s - 1/2`, `s₁ ≤ 2`, `0 ≤ a < 1/3`. -/
theorem norm_castSymmVecField_chi1rPBC_le (N : ℕ) {s σ a s₁ : ℝ} (hs' : 1 / 2 < s - s₁)
    (hσ : 0 ≤ σ) (ha0 : 0 ≤ a) (ha1 : a < 1 / 3) (hs0 : 0 ≤ s₁) (hs2 : s₁ ≤ 2) (α : ℝ) :
    ‖castSymmVecField N s σ (s - s₁) σ
        ⟨chi1rPBC ha0 ha1 α, isHomogHamClass_chi1rPBC ha0 ha1 α⟩‖ ≤
      chi1rPBCConst s s₁ a * |α| * (latticeSpacing N) ^ s₁ := by
  have hs : 1 / 2 < s := by linarith
  let H₁res : PhaseSpace N s σ → ℝ := fun w ↦ hamH1PBC α (fromRescaledFourier N s σ a ha0 w)
  have hH₁res : IsHomogHamClass N s σ 1 H₁res :=
    (isHomogHamClass_hamH1PBC N s σ α).comp_clm
      (fromRescaledFourier N s σ a ha0).toLinearMap.toContinuousLinearMap
  let H₁res' : PhaseSpace N (s - s₁) σ → ℝ :=
    fun w ↦ hamH1PBC α (fromRescaledFourier N (s - s₁) σ a ha0 w)
  have hH₁res' : IsHomogHamClass N (s - s₁) σ 1 H₁res' :=
    (isHomogHamClass_hamH1PBC N (s - s₁) σ α).comp_clm
      (fromRescaledFourier N (s - s₁) σ a ha0).toLinearMap.toContinuousLinearMap
  have hcast_eq : ∀ z, (-H₁res') (phaseCast N s σ (s - s₁) σ z) = (-H₁res) z := fun z ↦ by
    simp only [Pi.neg_apply, H₁res', H₁res, hamH1PBC_def, ← phaseCast_fromRescaledFourier,
      phaseCast_snd, toSiteSeq_weightedCast]
  let A : HomogHamSpace N s σ 1 :=
    ⟨homologSol1 ha0 ha1 hH₁res.neg - homologL0Inv1 (-H₁res),
      (isHomogHamClass_homologSol1 ha0 ha1 hH₁res.neg).sub
        (isHomogHamClass_homologL0Inv1 hH₁res.neg)⟩
  let D : HomogHamSpace N s σ 1 :=
    ⟨fun w ↦ H₁res w - hamH1PBC α w, hH₁res.sub (isHomogHamClass_hamH1PBC N s σ α)⟩
  let B : HomogHamSpace N s σ 1 :=
    ⟨homologL0Inv1 (-D), isHomogHamClass_homologL0Inv1 D.isHomog.neg⟩
  have hsplit : (⟨chi1rPBC ha0 ha1 α, isHomogHamClass_chi1rPBC ha0 ha1 α⟩ :
      HomogHamSpace N s σ 1) = A + B := by
    ext z
    have hL : homologL0Inv1 (-D) z =
        -homologL0Inv1 H₁res z + homologL0Inv1 (hamH1PBC α) z := by
      simp only [homologL0Inv1_def]
      have hcont : ∀ (f : PhaseSpace N s σ → ℝ) (hf : IsHomogHamClass N s σ 1 f),
          Continuous fun t ↦ f (harmonicFlow N s σ t z) := fun f hf ↦
        hf.contDiff.continuous.comp ((continuous_harmonicFlow_uncurry N s σ).comp
          (continuous_id.prodMk continuous_const))
      have hint := intervalIntegral.integral_sub
        ((hcont _ (isHomogHamClass_hamH1PBC N s σ α)).intervalIntegrable
          (μ := MeasureTheory.volume) 0 Real.pi)
        ((hcont _ hH₁res).intervalIntegrable (μ := MeasureTheory.volume) 0 Real.pi)
      have hring : (∫ t in (0 : ℝ)..Real.pi, (-D) (harmonicFlow N s σ t z)) =
          ∫ t in (0 : ℝ)..Real.pi, (hamH1PBC α (harmonicFlow N s σ t z) -
            H₁res (harmonicFlow N s σ t z)) :=
        intervalIntegral.integral_congr fun _ _ ↦ by dsimp [D]; ring
      rw [hring, hint]; ring
    have hLn : homologL0Inv1 (-H₁res) z = -homologL0Inv1 H₁res z := by
      simp [homologL0Inv1_def, intervalIntegral.integral_neg]
    have hLc : chi10PBC α z = -homologL0Inv1 (hamH1PBC α) z := by
      rw [← homologL0Inv1_neg_hamH1PBC]
      simp [homologL0Inv1_def, intervalIntegral.integral_neg]
    change chi1rPBC ha0 ha1 α z = A z + B z
    rw [chi1rPBC_def, Pi.sub_apply, birkhoffGen1_def]
    change homologSol1 ha0 ha1 hH₁res.neg z - chi10PBC α z =
      (homologSol1 ha0 ha1 hH₁res.neg z - homologL0Inv1 (-H₁res) z) + homologL0Inv1 (-D) z
    rw [hL, hLn, hLc]; ring
  have hA := norm_castSymmVecField_homologSol1_sub_homologL0Inv1_le ha0 ha1 hs0 hs2
    hH₁res.neg hH₁res'.neg hcast_eq
  have hN1 : hamVecNorm N s σ (-H₁res) ≤ cubicPBCHamConst s * |α| := by
    rw [hamVecNorm_neg_eq, hH₁res.hamVecNorm_le_iff]
    exact norm_hamiltonianVectorField_hamH1PBC_fromRescaledFourier_le N hs hσ ha0 α
  have hN2 : hamVecNorm N (s - s₁) σ (-H₁res') ≤ cubicPBCHamConst (s - s₁) * |α| := by
    rw [hamVecNorm_neg_eq, hH₁res'.hamVecNorm_le_iff]
    exact norm_hamiltonianVectorField_hamH1PBC_fromRescaledFourier_le N hs' hσ ha0 α
  have hA_le : ‖castSymmVecField N s σ (s - s₁) σ A‖ ≤
      homologicalConst a * (Real.pi * cubicPBCHamConst (s - s₁) +
        (Real.pi / 2) * cubicPBCHamConst s) * (2 * a) * |α| * (latticeSpacing N) ^ s₁ := by
    have hcoef : Real.pi * hamVecNorm N (s - s₁) σ (-H₁res') +
        (Real.pi / 2) * hamVecNorm N s σ (-H₁res) ≤
        (Real.pi * cubicPBCHamConst (s - s₁) + (Real.pi / 2) * cubicPBCHamConst s) * |α| := by
      nlinarith [Real.pi_pos]
    have ha_nn : 0 ≤ a := ha0
    have hnn := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) ha_nn)
      (Real.rpow_nonneg (latticeSpacing_pos N).le s₁)
    exact hA.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcoef
      (homologicalConst_pos ha0 ha1).le) (by simpa [mul_assoc] using hnn)).trans_eq (by ring))
  have hB : ‖castSymmVecField N s σ (s - s₁) σ B‖ ≤
      (Real.pi / 2) * (cubicPBCHamConst s + 2 * cubicPBCHamConst (s - s₁)) * a * |α| *
        (latticeSpacing N) ^ s₁ := by
    have h1 := norm_castSymmVecField_homologL0Inv1_le (s' := s - s₁) (σ' := σ) D.isHomog.neg
    have h2 := norm_castSymmVecField_hamH1PBC_rescaled_sub_le N hs' hσ ha0 hs0 hs2 α
    change ‖castSymmVecField N s σ (s - s₁) σ B‖ ≤
        (Real.pi / 2) * ‖castSymmVecField N s σ (s - s₁) σ (-D)‖ at h1
    rw [castSymmVecField_neg, norm_neg] at h1
    exact h1.trans ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq (by ring))
  rw [hsplit, castSymmVecField_add]
  calc ‖castSymmVecField N s σ (s - s₁) σ A + castSymmVecField N s σ (s - s₁) σ B‖
      ≤ ‖castSymmVecField N s σ (s - s₁) σ A‖ + ‖castSymmVecField N s σ (s - s₁) σ B‖ :=
        norm_add_le _ _
    _ ≤ homologicalConst a * (Real.pi * cubicPBCHamConst (s - s₁) +
          (Real.pi / 2) * cubicPBCHamConst s) * (2 * a) * |α| * (latticeSpacing N) ^ s₁ +
        (Real.pi / 2) * (cubicPBCHamConst s + 2 * cubicPBCHamConst (s - s₁)) * a * |α| *
          (latticeSpacing N) ^ s₁ := add_le_add hA_le hB
    _ = chi1rPBCConst s s₁ a * |α| * (latticeSpacing N) ^ s₁ := by dsimp [chi1rPBCConst]; ring

/-- Pointwise **Lemma 3.7 (`\label{C.l.1}`, PBC)**:
`‖X_{χ₁ᵣ^{PBC}}(z)‖_{s - s₁, σ} ≤ C₈(s, s₁, a) |α| μ^{s₁} ‖z‖_{s,σ}²`. -/
theorem norm_phaseCast_hamiltonianVectorField_chi1rPBC_le (N : ℕ) {s σ a s₁ : ℝ}
    (hs' : 1 / 2 < s - s₁) (hσ : 0 ≤ σ) (ha0 : 0 ≤ a) (ha1 : a < 1 / 3) (hs0 : 0 ≤ s₁)
    (hs2 : s₁ ≤ 2) (α : ℝ) (z : PhaseSpace N s σ) :
    ‖phaseCast N s σ (s - s₁) σ
        ((phaseSymplecticForm N s σ).hamiltonianVectorField (chi1rPBC ha0 ha1 α) z)‖ ≤
      chi1rPBCConst s s₁ a * |α| * (latticeSpacing N) ^ s₁ * ‖z‖ ^ 2 := by
  let f : HomogHamSpace N s σ 1 := ⟨chi1rPBC ha0 ha1 α, isHomogHamClass_chi1rPBC ha0 ha1 α⟩
  calc ‖phaseCast N s σ (s - s₁) σ
          ((phaseSymplecticForm N s σ).hamiltonianVectorField f z)‖
      ≤ ‖castSymmVecField N s σ (s - s₁) σ f‖ * ‖z‖ ^ 2 :=
        norm_phaseCast_hamiltonianVectorField_le f z
    _ ≤ (chi1rPBCConst s s₁ a * |α| * (latticeSpacing N) ^ s₁) * ‖z‖ ^ 2 :=
        mul_le_mul_of_nonneg_right
          (norm_castSymmVecField_chi1rPBC_le N hs' hσ ha0 ha1 hs0 hs2 α) (sq_nonneg _)

/-- **Lemma 3.7 (`\label{C.l.1}`, DBC)**:
`‖castSymmVecField (χ₁^{skew} - χ₁₀^{skew})‖ ≤ C₈^{DBC}(s, s₁, a) |α| μ^{s₁}`
for `1/2 < s < 5/2`, `0 ≤ s₁ < s - 1/2`, `0 ≤ a < 1/3`. -/
theorem norm_castSymmVecField_chi1rSkew_le (N : ℕ) {s a s₁ : ℝ} (hs' : 1 / 2 < s - s₁)
    (hs2' : s < 5 / 2) (ha0 : 0 ≤ a) (ha1 : a < 1 / 3) (hs0 : 0 ≤ s₁) (α : ℝ) :
    ‖castSymmVecField N s 0 (s - s₁) 0
        ⟨chi1rSkew ha0 ha1 α, isHomogHamClass_chi1rSkew ha0 ha1 α⟩‖ ≤
      chi1rDBCConst s s₁ a * |α| * (latticeSpacing N) ^ s₁ := by
  have hs1 : 1 / 2 < s := by linarith
  have hs_le2 : s₁ ≤ 2 := by linarith
  have hs'' : s - s₁ < 5 / 2 := by linarith
  let H₁res : PhaseSpace N s 0 → ℝ := fun w ↦ hamH1Skew α (fromRescaledFourier N s 0 a ha0 w)
  have hH₁res : IsHomogHamClass N s 0 1 H₁res :=
    (isHomogHamClass_hamH1Skew N s 0 α).comp_clm
      (fromRescaledFourier N s 0 a ha0).toLinearMap.toContinuousLinearMap
  let H₁res' : PhaseSpace N (s - s₁) 0 → ℝ :=
    fun w ↦ hamH1Skew α (fromRescaledFourier N (s - s₁) 0 a ha0 w)
  have hH₁res' : IsHomogHamClass N (s - s₁) 0 1 H₁res' :=
    (isHomogHamClass_hamH1Skew N (s - s₁) 0 α).comp_clm
      (fromRescaledFourier N (s - s₁) 0 a ha0).toLinearMap.toContinuousLinearMap
  have hcast_eq : ∀ z, (-H₁res') (phaseCast N s 0 (s - s₁) 0 z) = (-H₁res) z := fun z ↦ by
    simp only [Pi.neg_apply, H₁res', H₁res, hamH1Skew_def, hamH1_def,
      ← phaseCast_fromRescaledFourier, ← phaseCast_skewProj, phaseCast_snd,
      toSiteSeq_weightedCast]
  let A : HomogHamSpace N s 0 1 :=
    ⟨homologSol1 ha0 ha1 hH₁res.neg - homologL0Inv1 (-H₁res),
      (isHomogHamClass_homologSol1 ha0 ha1 hH₁res.neg).sub
        (isHomogHamClass_homologL0Inv1 hH₁res.neg)⟩
  let D : HomogHamSpace N s 0 1 :=
    ⟨fun w ↦ H₁res w - hamH1Skew α w, hH₁res.sub (isHomogHamClass_hamH1Skew N s 0 α)⟩
  let B : HomogHamSpace N s 0 1 :=
    ⟨homologL0Inv1 (-D), isHomogHamClass_homologL0Inv1 D.isHomog.neg⟩
  have hsplit : (⟨chi1rSkew ha0 ha1 α, isHomogHamClass_chi1rSkew ha0 ha1 α⟩ :
      HomogHamSpace N s 0 1) = A + B := by
    ext z
    have hL : homologL0Inv1 (-D) z =
        -homologL0Inv1 H₁res z + homologL0Inv1 (hamH1Skew α) z := by
      simp only [homologL0Inv1_def]
      have hcont : ∀ (f : PhaseSpace N s 0 → ℝ) (hf : IsHomogHamClass N s 0 1 f),
          Continuous fun t ↦ f (harmonicFlow N s 0 t z) := fun f hf ↦
        hf.contDiff.continuous.comp ((continuous_harmonicFlow_uncurry N s 0).comp
          (continuous_id.prodMk continuous_const))
      have hint := intervalIntegral.integral_sub
        ((hcont _ (isHomogHamClass_hamH1Skew N s 0 α)).intervalIntegrable
          (μ := MeasureTheory.volume) 0 Real.pi)
        ((hcont _ hH₁res).intervalIntegrable (μ := MeasureTheory.volume) 0 Real.pi)
      have hring : (∫ t in (0 : ℝ)..Real.pi, (-D) (harmonicFlow N s 0 t z)) =
          ∫ t in (0 : ℝ)..Real.pi, (hamH1Skew α (harmonicFlow N s 0 t z) -
            H₁res (harmonicFlow N s 0 t z)) :=
        intervalIntegral.integral_congr fun _ _ ↦ by dsimp [D]; ring
      rw [hring, hint]; ring
    have hLn : homologL0Inv1 (-H₁res) z = -homologL0Inv1 H₁res z := by
      simp [homologL0Inv1_def, intervalIntegral.integral_neg]
    have hLc : chi10Skew α z = -homologL0Inv1 (hamH1Skew α) z := by
      rw [← homologL0Inv1_neg_hamH1Skew]
      simp [homologL0Inv1_def, intervalIntegral.integral_neg]
    change chi1rSkew ha0 ha1 α z = A z + B z
    rw [chi1rSkew_def, Pi.sub_apply, birkhoffGen1_def]
    change homologSol1 ha0 ha1 hH₁res.neg z - chi10Skew α z =
      (homologSol1 ha0 ha1 hH₁res.neg z - homologL0Inv1 (-H₁res) z) + homologL0Inv1 (-D) z
    rw [hL, hLn, hLc]; ring
  have hA := norm_castSymmVecField_homologSol1_sub_homologL0Inv1_le ha0 ha1 hs0 hs_le2
    hH₁res.neg hH₁res'.neg hcast_eq
  have hN1 : hamVecNorm N s 0 (-H₁res) ≤ cubicDBCHamConst s * |α| := by
    rw [hamVecNorm_neg_eq, hH₁res.hamVecNorm_le_iff]
    exact norm_hamiltonianVectorField_hamH1Skew_fromRescaledFourier_le N hs1 hs2' ha0 α
  have hN2 : hamVecNorm N (s - s₁) 0 (-H₁res') ≤ cubicDBCHamConst (s - s₁) * |α| := by
    rw [hamVecNorm_neg_eq, hH₁res'.hamVecNorm_le_iff]
    exact norm_hamiltonianVectorField_hamH1Skew_fromRescaledFourier_le N hs' hs'' ha0 α
  have hA_le : ‖castSymmVecField N s 0 (s - s₁) 0 A‖ ≤
      homologicalConst a * (Real.pi * cubicDBCHamConst (s - s₁) +
        (Real.pi / 2) * cubicDBCHamConst s) * (2 * a) * |α| * (latticeSpacing N) ^ s₁ := by
    have hcoef : Real.pi * hamVecNorm N (s - s₁) 0 (-H₁res') +
        (Real.pi / 2) * hamVecNorm N s 0 (-H₁res) ≤
        (Real.pi * cubicDBCHamConst (s - s₁) + (Real.pi / 2) * cubicDBCHamConst s) * |α| := by
      nlinarith [Real.pi_pos]
    have ha_nn : 0 ≤ a := ha0
    have hnn := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) ha_nn)
      (Real.rpow_nonneg (latticeSpacing_pos N).le s₁)
    exact hA.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcoef
      (homologicalConst_pos ha0 ha1).le) (by simpa [mul_assoc] using hnn)).trans_eq (by ring))
  have hB : ‖castSymmVecField N s 0 (s - s₁) 0 B‖ ≤
      (Real.pi / 2) * (cubicDBCHamConst s + 2 * cubicDBCHamConst (s - s₁)) * a * |α| *
        (latticeSpacing N) ^ s₁ := by
    have h1 := norm_castSymmVecField_homologL0Inv1_le (s' := s - s₁) (σ' := 0) D.isHomog.neg
    have h2 := norm_castSymmVecField_hamH1Skew_rescaled_sub_le N hs' hs2' ha0 hs0 α
    change ‖castSymmVecField N s 0 (s - s₁) 0 B‖ ≤
        (Real.pi / 2) * ‖castSymmVecField N s 0 (s - s₁) 0 (-D)‖ at h1
    rw [castSymmVecField_neg, norm_neg] at h1
    exact h1.trans ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq (by ring))
  rw [hsplit, castSymmVecField_add]
  calc ‖castSymmVecField N s 0 (s - s₁) 0 A + castSymmVecField N s 0 (s - s₁) 0 B‖
      ≤ ‖castSymmVecField N s 0 (s - s₁) 0 A‖ + ‖castSymmVecField N s 0 (s - s₁) 0 B‖ :=
        norm_add_le _ _
    _ ≤ homologicalConst a * (Real.pi * cubicDBCHamConst (s - s₁) +
          (Real.pi / 2) * cubicDBCHamConst s) * (2 * a) * |α| * (latticeSpacing N) ^ s₁ +
        (Real.pi / 2) * (cubicDBCHamConst s + 2 * cubicDBCHamConst (s - s₁)) * a * |α| *
          (latticeSpacing N) ^ s₁ := add_le_add hA_le hB
    _ = chi1rDBCConst s s₁ a * |α| * (latticeSpacing N) ^ s₁ := by dsimp [chi1rDBCConst]; ring

/-- Pointwise **Lemma 3.7 (`\label{C.l.1}`, DBC)**:
`‖X_{χ₁ᵣ^{skew}}(z)‖_{s - s₁, 0} ≤ C₈^{DBC}(s, s₁, a) |α| μ^{s₁} ‖z‖_{s,0}²`. -/
theorem norm_phaseCast_hamiltonianVectorField_chi1rSkew_le (N : ℕ) {s a s₁ : ℝ}
    (hs' : 1 / 2 < s - s₁) (hs2' : s < 5 / 2) (ha0 : 0 ≤ a) (ha1 : a < 1 / 3) (hs0 : 0 ≤ s₁)
    (α : ℝ) (z : PhaseSpace N s 0) :
    ‖phaseCast N s 0 (s - s₁) 0
        ((phaseSymplecticForm N s 0).hamiltonianVectorField (chi1rSkew ha0 ha1 α) z)‖ ≤
      chi1rDBCConst s s₁ a * |α| * (latticeSpacing N) ^ s₁ * ‖z‖ ^ 2 := by
  let f : HomogHamSpace N s 0 1 := ⟨chi1rSkew ha0 ha1 α, isHomogHamClass_chi1rSkew ha0 ha1 α⟩
  calc ‖phaseCast N s 0 (s - s₁) 0
          ((phaseSymplecticForm N s 0).hamiltonianVectorField f z)‖
      ≤ ‖castSymmVecField N s 0 (s - s₁) 0 f‖ * ‖z‖ ^ 2 :=
        norm_phaseCast_hamiltonianVectorField_le f z
    _ ≤ (chi1rDBCConst s s₁ a * |α| * (latticeSpacing N) ^ s₁) * ‖z‖ ^ 2 :=
        mul_le_mul_of_nonneg_right
          (norm_castSymmVecField_chi1rSkew_le N hs' hs2' ha0 ha1 hs0 α) (sq_nonneg _)

end Lemma38Splitting

end Papers.arxiv_0802_2211
