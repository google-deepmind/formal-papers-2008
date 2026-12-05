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

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact Trajectory Decomposition at `s = 2` for Lemma `4.2` and Theorem `2.2`

This module establishes the `O(μ^{11/4})` trajectory decomposition
`dbc_s2_trajectory_decomposition` at `s = 2`, `a = 1 / 100`, `α = 1`, `β = 1`, and `T = π / 2`
with odd analytic datum `φ₀ = phiZeroDatumUnit 2 1`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped Real NNReal RealInnerProductSpace ContDiff

namespace Papers.arxiv_0802_2211

private lemma hamVecNorm_kgGen1Skew_le {N : ℕ} {s a : ℝ} (hs1 : 1 / 2 < s) (hs2 : s < 5 / 2)
    (ha0 : 0 ≤ a) (ha1 : a < 1 / 3) (α : ℝ) :
    hamVecNorm N s 0 (kgGen1Skew (N := N) (s := s) (σ := 0) ha0 ha1 α) ≤
      homologicalConst a * (cubicDBCHamConst s * |α|) := by
  rw [kgGen1Skew_def, birkhoffGen1_def]
  have h1 := hamVecNorm_homologSol1_le ha0 ha1 (isHomog_hamH1ResSkew N s 0 a ha0 α).neg
  have h2 : hamVecNorm N s 0 (-hamH1ResSkew (N := N) (s := s) (σ := 0) ha0 α) ≤
      cubicDBCHamConst s * |α| := by
    rw [hamVecNorm_neg_eq, (isHomog_hamH1ResSkew N s 0 a ha0 α).hamVecNorm_le_iff]
    intro z
    rw [show (1 + 1 : ℕ) = 2 from rfl,
      show hamH1ResSkew (N := N) (s := s) (σ := 0) ha0 α =
        fun w ↦ hamH1Skew α (fromRescaledFourier N s 0 a ha0 w) from
        funext (hamH1ResSkew_def ha0 α)]
    exact norm_hamiltonianVectorField_hamH1Skew_fromRescaledFourier_le N hs1 hs2 ha0 α z
  exact h1.trans (mul_le_mul_of_nonneg_left h2 (homologicalConst_pos ha0 ha1).le)

private lemma norm_hamiltonianVectorField_kgGen1Skew_sub_le {N : ℕ} {r a : ℝ}
    (hr1 : 1 / 2 < r) (hr2 : r < 5 / 2) (ha0 : 0 ≤ a) (ha1 : a < 1 / 3) (α : ℝ)
    (u v : PhaseSpace N r 0) :
    ‖(phaseSymplecticForm N r 0).hamiltonianVectorField (kgGen1Skew ha0 ha1 α) u -
        (phaseSymplecticForm N r 0).hamiltonianVectorField (kgGen1Skew ha0 ha1 α) v‖ ≤
      (homologicalConst a * (cubicDBCHamConst r * |α|)) * ‖u - v‖ * (‖u‖ + ‖v‖) := by
  let hH : IsHomogHamClass N r 0 1 (kgGen1Skew ha0 ha1 α) := by
    rw [kgGen1Skew_def]
    exact birkhoffGen1_isHomog ha0 ha1 (isHomog_hamH1ResSkew N r 0 a ha0 α)
  obtain ⟨M, ⟨hMsymm, hM⟩, -⟩ := hH.existsUnique_symmVecField
  let K : ℝ := homologicalConst a * (cubicDBCHamConst r * |α|)
  have hdiag : ∀ w : PhaseSpace N r 0, ‖M (fun _ ↦ w)‖ ≤ K * ‖w‖ ^ 2 := fun w ↦ by
    rw [← hM w]
    have hb := hH.norm_hamiltonianVectorField_le w
    have hK := hamVecNorm_kgGen1Skew_le (N := N) hr1 hr2 ha0 ha1 α
    refine hb.trans ?_
    simpa only [show (1 + 1 : ℕ) = 2 from rfl] using
      mul_le_mul_of_nonneg_right hK (sq_nonneg _)
  have hdiff : (phaseSymplecticForm N r 0).hamiltonianVectorField (kgGen1Skew ha0 ha1 α) u -
      (phaseSymplecticForm N r 0).hamiltonianVectorField (kgGen1Skew ha0 ha1 α) v =
      M ![u - v, u + v] := by
    rw [hM u, hM v]
    have hsub1 : (![u - v, u + v] : Fin 2 → PhaseSpace N r 0) =
        Function.update ![u - v, u + v] 0 (u - v) := by funext i; fin_cases i <;> rfl
    have h0 : Function.update ![u - v, u + v] 0 u =
        Function.update ![u, u + v] 1 (u + v) := by funext i; fin_cases i <;> rfl
    have h1 : Function.update ![u - v, u + v] 0 v =
        Function.update ![v, u + v] 1 (u + v) := by funext i; fin_cases i <;> rfl
    have huu : Function.update ![u, u + v] 1 u = (fun _ ↦ u) := by
      funext i; fin_cases i <;> rfl
    have huv : Function.update ![u, u + v] 1 v = ![u, v] := by funext i; fin_cases i <;> rfl
    have hvu : Function.update ![v, u + v] 1 u = ![v, u] := by funext i; fin_cases i <;> rfl
    have hvv : Function.update ![v, u + v] 1 v = (fun _ ↦ v) := by
      funext i; fin_cases i <;> rfl
    have hswap : M ![v, u] = M ![u, v] := by
      have hc : (![u, v] : Fin 2 → PhaseSpace N r 0) ∘ Equiv.swap 0 1 = ![v, u] := by
        funext i; fin_cases i <;> rfl
      rw [← hc]; exact hMsymm.apply_comp (Equiv.swap 0 1) ![u, v]
    conv_rhs =>
      rw [hsub1, M.map_update_sub, h0, h1, M.map_update_add, M.map_update_add,
        huu, huv, hvu, hvv, hswap]
    abel
  rw [hdiff]
  have hop := opNorm_symmBilinear_le_of_diag M hMsymm hdiag ![u - v, u + v]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hop
  have hK0 : 0 ≤ K := by
    have := (homologicalConst_pos ha0 ha1).le
    have := (cubicDBCHamConst_pos hr1).le
    dsimp only [K]; positivity
  exact hop.trans (mul_le_mul_of_nonneg_left (norm_add_le u v) (mul_nonneg hK0 (norm_nonneg _)))

private lemma kgRadiusDBC_le_birkhoffRadius (N : ℕ) {s a : ℝ} (hs1 : 1 / 2 < s) (hs2 : s < 5 / 2)
    (ha0 : 0 ≤ a) (ha1 : a < 1 / 3) (α β : ℝ) :
    kgRadiusDBC s a α β ≤
      birkhoffRadius a (hamVecNorm N s 0 (hamH1ResSkew ha0 α))
        (hamVecNorm N s 0 (hamH2Res ha0 β)) := by
  have hM1 : hamVecNorm N s 0 (hamH1ResSkew ha0 α) ≤ cubicDBCHamConst s * |α| := by
    refine ((isHomog_hamH1ResSkew N s 0 a ha0 α).hamVecNorm_le_iff _).2 fun z ↦ ?_
    rw [show (1 + 1 : ℕ) = 2 from rfl,
      show hamH1ResSkew (N := N) (s := s) (σ := 0) ha0 α =
        fun w ↦ hamH1Skew α (fromRescaledFourier N s 0 a ha0 w) from
        funext (hamH1ResSkew_def ha0 α)]
    exact norm_hamiltonianVectorField_hamH1Skew_fromRescaledFourier_le N hs1 hs2 ha0 α z
  have hM2 : hamVecNorm N s 0 (hamH2Res ha0 β) ≤ quarticHamConst s * |β| := by
    refine ((isHomog_hamH2Res N s 0 a ha0 β).hamVecNorm_le_iff _).2 fun z ↦ ?_
    rw [show (2 + 1 : ℕ) = 3 from rfl,
      show hamH2Res (N := N) (s := s) (σ := 0) ha0 β =
        fun w ↦ hamH2 β (fromRescaledFourier N s 0 a ha0 w) from
        funext (hamH2Res_def ha0 β)]
    exact norm_hamiltonianVectorField_hamH2_fromRescaledFourier_le N hs1 le_rfl ha0 β z
  rw [kgRadiusDBC_def s a α β]
  have hc0 : 0 ≤ homologicalConst a := (homologicalConst_pos ha0 ha1).le
  have hanti : ∀ {r : ℕ} {x y : ℝ}, x ≤ y → lieFlowRadius r y ≤ lieFlowRadius r x :=
    fun {r x y} hxy ↦ by
      rw [lieFlowRadius_def, lieFlowRadius_def, lieOuterRadius_def, lieOuterRadius_def]
      have hx : 0 < 8 * ((r : ℝ) + 1) * max 1 x :=
        mul_pos (by positivity) (lt_of_lt_of_le zero_lt_one (le_max_left 1 x))
      have hy : 0 < 8 * ((r : ℝ) + 1) * max 1 y :=
        mul_pos (by positivity) (lt_of_lt_of_le zero_lt_one (le_max_left 1 y))
      have hle : 8 * ((r : ℝ) + 1) * max 1 x ≤ 8 * ((r : ℝ) + 1) * max 1 y :=
        mul_le_mul_of_nonneg_left (max_le_max_left 1 hxy) (by positivity)
      exact div_le_div_of_nonneg_right ((inv_le_inv₀ hy hx).2 hle) (by norm_num)
  rw [birkhoffRadius_def, birkhoffRadius_def]
  refine min_le_min
    (div_le_div_of_nonneg_right (hanti (mul_le_mul_of_nonneg_left hM1 hc0)) (by norm_num))
    (div_le_div_of_nonneg_right (hanti (mul_le_mul_of_nonneg_left ?_ hc0)) (by norm_num))
  have h1 := hamVecNorm_nonneg N s 0 (hamH1ResSkew ha0 α)
  have hcp := (cubicDBCHamConst_pos hs1).le
  refine add_le_add ?_ hM2
  exact mul_le_mul (mul_le_mul_of_nonneg_left hM1 (by norm_num))
    (mul_le_mul_of_nonneg_left hM1 hc0) (mul_nonneg hc0 h1) (by positivity)

private lemma norm_kgTransformSkew_sub_add_X1_le (N : ℕ) {s a : ℝ} (hs1 : 1 / 2 < s)
    (hs2 : s < 5 / 2) (ha0 : 0 ≤ a) (ha1 : a < 1 / 3) (α β : ℝ)
    {u : PhaseSpace N s 0} (hu : u ∈ Metric.ball 0 (kgRadiusDBC s a α β)) :
    ‖kgTransformSkew ha0 ha1 α β u -
        (u + (phaseSymplecticForm N s 0).hamiltonianVectorField (kgGen1Skew ha0 ha1 α) u)‖ ≤
      kgApproxConstDBC s a α β * ‖u‖ ^ 3 := by
  have hu' : u ∈ Metric.ball 0
      (birkhoffRadius a (hamVecNorm N s 0 (hamH1ResSkew ha0 α))
        (hamVecNorm N s 0 (hamH2Res ha0 β))) :=
    Metric.ball_subset_ball (kgRadiusDBC_le_birkhoffRadius N hs1 hs2 ha0 ha1 α β) hu
  have hbnf := (birkhoff_normal_form ha0 ha1 (isHomog_hamH1ResSkew N s 0 a ha0 α)
    (isHomog_hamH2Res N s 0 a ha0 β)).2.2.2.2.2.2 u hu' |>.2.2.2
  have hM1 : hamVecNorm N s 0 (hamH1ResSkew ha0 α) ≤ cubicDBCHamConst s * |α| := by
    refine ((isHomog_hamH1ResSkew N s 0 a ha0 α).hamVecNorm_le_iff _).2 fun w ↦ ?_
    rw [show (1 + 1 : ℕ) = 2 from rfl,
      show hamH1ResSkew (N := N) (s := s) (σ := 0) ha0 α =
        fun v ↦ hamH1Skew α (fromRescaledFourier N s 0 a ha0 v) from
        funext (hamH1ResSkew_def ha0 α)]
    exact norm_hamiltonianVectorField_hamH1Skew_fromRescaledFourier_le N hs1 hs2 ha0 α w
  have hM2 : hamVecNorm N s 0 (hamH2Res ha0 β) ≤ quarticHamConst s * |β| := by
    refine ((isHomog_hamH2Res N s 0 a ha0 β).hamVecNorm_le_iff _).2 fun w ↦ ?_
    rw [show (2 + 1 : ℕ) = 3 from rfl,
      show hamH2Res (N := N) (s := s) (σ := 0) ha0 β =
        fun v ↦ hamH2 β (fromRescaledFourier N s 0 a ha0 v) from
        funext (hamH2Res_def ha0 β)]
    exact norm_hamiltonianVectorField_hamH2_fromRescaledFourier_le N hs1 le_rfl ha0 β w
  have hcA : birkhoffApproxConst a (hamVecNorm N s 0 (hamH1ResSkew ha0 α))
      (hamVecNorm N s 0 (hamH2Res ha0 β)) ≤ kgApproxConstDBC s a α β := by
    have hc0 : 0 ≤ homologicalConst a := (homologicalConst_pos ha0 ha1).le
    set m₁ := hamVecNorm N s 0 (hamH1ResSkew ha0 α)
    set m₂ := hamVecNorm N s 0 (hamH2Res ha0 β)
    set M₁ := cubicDBCHamConst s * |α|
    set M₂ := quarticHamConst s * |β|
    have hm1 : 0 ≤ m₁ := hamVecNorm_nonneg N s 0 _
    have hm2 : 0 ≤ m₂ := hamVecNorm_nonneg N s 0 _
    have hM1_nn : 0 ≤ M₁ := hm1.trans hM1
    set c₁ := homologicalConst a * m₁; set C₁ := homologicalConst a * M₁
    set f₂ := 2 * m₁ * c₁ + m₂; set F₂ := 2 * M₁ * C₁ + M₂
    set c₂ := homologicalConst a * f₂; set C₂ := homologicalConst a * F₂
    have hc1_nn : 0 ≤ c₁ := mul_nonneg hc0 hm1
    have hc1_le : c₁ ≤ C₁ := mul_le_mul_of_nonneg_left hM1 hc0
    have hC1_nn : 0 ≤ C₁ := hc1_nn.trans hc1_le
    have hf2_nn : 0 ≤ f₂ := add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hm1) hc1_nn) hm2
    have hf2_le : f₂ ≤ F₂ := add_le_add
      (mul_le_mul (mul_le_mul_of_nonneg_left hM1 (by norm_num)) hc1_le hc1_nn
        (mul_nonneg (by norm_num) hM1_nn)) hM2
    have hc2_nn : 0 ≤ c₂ := mul_nonneg hc0 hf2_nn
    have hc2_le : c₂ ≤ C₂ := mul_le_mul_of_nonneg_left hf2_le hc0
    have hC2_nn : 0 ≤ C₂ := hc2_nn.trans hc2_le
    have hcr : c₂ * birkhoffRadius a m₁ m₂ ≤ (1 / 96 : ℝ) := by
      have hr : birkhoffRadius a m₁ m₂ ≤ (96 * max 1 c₂)⁻¹ := by
        rw [birkhoffRadius_def]
        refine (min_le_right _ _).trans_eq ?_
        rw [lieFlowRadius_def, lieOuterRadius_def]
        have hc2_eq : homologicalConst a * (2 * m₁ * (homologicalConst a * m₁) + m₂) = c₂ := rfl
        rw [hc2_eq]
        have hm : 0 < max 1 c₂ := lt_of_lt_of_le zero_lt_one (le_max_left 1 c₂)
        field_simp [hm.ne']
        norm_num
      have hm_pos : 0 < max 1 c₂ := lt_of_lt_of_le zero_lt_one (le_max_left 1 c₂)
      calc c₂ * birkhoffRadius a m₁ m₂
          ≤ c₂ * (96 * max 1 c₂)⁻¹ := mul_le_mul_of_nonneg_left hr hc2_nn
        _ ≤ max 1 c₂ * (96 * max 1 c₂)⁻¹ :=
            mul_le_mul_of_nonneg_right (le_max_right 1 c₂) (by positivity)
        _ = 1 / 96 := by field_simp [hm_pos.ne']
    rw [birkhoffApproxConst_def, kgApproxConstDBC_def]
    change 8 * c₂ + 128 * c₁ ^ 2 + 128 * c₁ * c₂ * (1 + c₂ * birkhoffRadius a m₁ m₂) ≤
      8 * C₂ + 128 * C₁ ^ 2 + 128 * C₁ * C₂ * (97 / 96 : ℝ)
    have hp1 : c₁ ^ 2 ≤ C₁ ^ 2 := pow_le_pow_left₀ hc1_nn hc1_le 2
    have hp2 : c₁ * c₂ ≤ C₁ * C₂ := mul_le_mul hc1_le hc2_le hc2_nn hC1_nn
    have hcr97 : 1 + c₂ * birkhoffRadius a m₁ m₂ ≤ (97 / 96 : ℝ) := by linarith
    have hp3 : 128 * c₁ * c₂ * (1 + c₂ * birkhoffRadius a m₁ m₂) ≤
        128 * C₁ * C₂ * (97 / 96 : ℝ) := by
      have h128 : 128 * c₁ * c₂ ≤ 128 * C₁ * C₂ := by linarith
      have hr_nn : 0 ≤ birkhoffRadius a m₁ m₂ := (birkhoffRadius_pos a m₁ m₂).le
      exact mul_le_mul h128 hcr97 (by positivity) (by positivity)
    linarith
  rw [kgTransformSkew_def, kgGen1Skew_def]
  exact hbnf.trans (mul_le_mul_of_nonneg_right hcA (pow_nonneg (norm_nonneg u) 3))

private lemma norm_fromRescaledFourier_sub_le (N : ℕ) {s σ a : ℝ} (ha : 0 ≤ a)
    (w : PhaseSpace N s σ) :
    ‖fromRescaledFourier N s σ a ha w - w‖ ≤ a * ‖w‖ := by
  have hcast : ∀ {r : ℝ} (_hr : r = s) (u : PhaseSpace N r σ),
      ‖phaseCast N r σ s σ (fromRescaledFourier N r σ a ha u - u)‖ ≤ a * ‖u‖ →
      ‖fromRescaledFourier N s σ a ha (phaseCast N r σ s σ u) - phaseCast N r σ s σ u‖ ≤
        a * ‖u‖ := by
    rintro _ rfl u hu; simpa only [phaseCast_self] using hu
  have h0 := norm_cast_fromRescaledFourier_sub_le N ha (s := s) (σ := σ) (s₁ := 0) le_rfl
    zero_le_two (phaseCast N s σ (s + 0) σ w)
  rw [Real.rpow_zero, mul_one] at h0
  have h1 := hcast (add_zero s) (phaseCast N s σ (s + 0) σ w) h0
  rw [phaseCast_comp, phaseCast_self] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left (norm_phaseCast_le (by linarith) le_rfl w) ha)

private lemma norm_fromRescaled_nlsPsiApprox_sub_le_local (N : ℕ) {s σ' a B_φ : ℝ}
    (hs : 1 / 2 < s) (hσ' : 0 ≤ σ') (ha0 : 0 ≤ a)
    (φ_2 : ℝ → AnalyticCircleSobolev (s + 2) σ') {t : ℝ}
    (hbd : ‖φ_2 (a * latticeSpacing N ^ 2 * t)‖ ≤ B_φ) :
    let μ := latticeSpacing N
    let ψa : ℝ → PhaseSpace N s σ' := nlsPsiApprox N hs hσ' a
      (fun τ ↦ AnalyticCircleSobolev.inclusion (by linarith : s ≤ s + 2) le_rfl (φ_2 τ))
    ‖fromRescaledFourier N s σ' a ha0 (ψa t) - ψa t‖ ≤
      a * (Real.sqrt 2 * restrictConst (s + 2) * B_φ) * μ ^ 3 := by
  intro μ ψa
  have hs2 : 1 / 2 < s + 2 := by linarith
  let ψa2 : ℝ → PhaseSpace N (s + 2) σ' := nlsPsiApprox N hs2 hσ' a φ_2
  have hcast : phaseCast N (s + 2) σ' s σ' (ψa2 t) = ψa t :=
    phaseCast_nlsPsiApprox N hs hσ' (by linarith : s ≤ s + 2) le_rfl a φ_2 t
  have hcast_diff : fromRescaledFourier N s σ' a ha0 (ψa t) - ψa t =
      phaseCast N (s + 2) σ' s σ'
        (fromRescaledFourier N (s + 2) σ' a ha0 (ψa2 t) - ψa2 t) := by
    rw [map_sub, phaseCast_fromRescaledFourier, hcast]
  have hres := norm_cast_fromRescaledFourier_sub_le N ha0 (s := s) (s₁ := 2) zero_le_two le_rfl
    (ψa2 t)
  have hψ2 := norm_nlsPsiApprox_le N hs2 hσ' a φ_2 t
  have hrc : 0 ≤ restrictConst (s + 2) := (restrictConst_pos hs2).le
  have hμ_nn : 0 ≤ μ := (latticeSpacing_pos N).le
  rw [hcast_diff]
  calc ‖phaseCast N (s + 2) σ' s σ'
          (fromRescaledFourier N (s + 2) σ' a ha0 (ψa2 t) - ψa2 t)‖
      ≤ a * μ ^ (2 : ℝ) * ‖ψa2 t‖ := hres
    _ ≤ a * μ ^ (2 : ℝ) * (Real.sqrt 2 * restrictConst (s + 2) * μ * B_φ) := by
          gcongr
          calc ‖ψa2 t‖ ≤ Real.sqrt 2 * restrictConst (s + 2) * μ *
                ‖φ_2 (a * μ ^ 2 * t)‖ := hψ2
            _ ≤ Real.sqrt 2 * restrictConst (s + 2) * μ * B_φ := by gcongr
    _ = a * (Real.sqrt 2 * restrictConst (s + 2) * B_φ) * μ ^ 3 := by
          rw [Real.rpow_two]; ring

private lemma norm_toRescaled_gridEmbed_sub_le (N : ℕ) {a B_φ : ℝ} (ha0 : 0 ≤ a)
    (φ_sob0 : AnalyticCircleSobolev (2 + 4) 0) (hbd : ‖φ_sob0‖ ≤ B_φ) :
    let μ := latticeSpacing N
    let φ₀_2 : AnalyticCircleSobolev 2 0 :=
      AnalyticCircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 2 + 4) le_rfl φ_sob0
    let z₀ : PhaseSpace N 2 0 := μ • gridEmbed N (by norm_num : 1 / 2 < (2 : ℝ)) le_rfl φ₀_2
    let w₀ : PhaseSpace N 2 0 := toRescaledFourier N 2 0 a ha0 z₀
    ‖w₀ - z₀‖ ≤ a * (Real.sqrt 2 * restrictConst (2 + 2) * B_φ) * μ ^ 3 := by
  intro μ φ₀_2 z₀ w₀
  have hμ_pos : 0 < μ := latticeSpacing_pos N
  have hs4 : 1 / 2 < (2 : ℝ) + 2 := by norm_num
  have hrc4 : 0 ≤ restrictConst (2 + 2) := (restrictConst_pos hs4).le
  let φ₀_4 : AnalyticCircleSobolev (2 + 2) 0 :=
    AnalyticCircleSobolev.inclusion (by norm_num : (2 : ℝ) + 2 ≤ 2 + 4) le_rfl φ_sob0
  let z0_hi : PhaseSpace N (2 + 2) 0 := μ • gridEmbed N hs4 le_rfl φ₀_4
  have hφ_eq : AnalyticCircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 2 + 2) le_rfl φ₀_4 =
      φ₀_2 := by
    ext k; simp only [φ₀_4, φ₀_2, AnalyticCircleSobolev.coeff_inclusion]
  have hcast_z0 : phaseCast N (2 + 2) 0 2 0 z0_hi = z₀ := by
    dsimp only [z0_hi, z₀]
    rw [map_smul, phaseCast_gridEmbed N (by norm_num : 1 / 2 < (2 : ℝ)) le_rfl
      (by norm_num : (2 : ℝ) ≤ 2 + 2) le_rfl, hφ_eq]
  have hcast_w0 : phaseCast N (2 + 2) 0 2 0 (toRescaledFourier N (2 + 2) 0 a ha0 z0_hi - z0_hi) =
      w₀ - z₀ := by
    rw [map_sub, phaseCast_toRescaledFourier, hcast_z0]
  have hbd_res := norm_cast_toRescaledFourier_sub_le N ha0 (s := 2) (s₁ := 2) zero_le_two le_rfl
    z0_hi
  have hφ4_bd : ‖φ₀_4‖ ≤ B_φ :=
    (AnalyticCircleSobolev.norm_inclusion_le (by norm_num) le_rfl _).trans hbd
  have hz0_hi : ‖z0_hi‖ ≤ Real.sqrt 2 * restrictConst (2 + 2) * B_φ * μ := by
    dsimp only [z0_hi]
    rw [norm_smul, Real.norm_of_nonneg hμ_pos.le]
    calc μ * ‖gridEmbed N hs4 le_rfl φ₀_4‖
        ≤ μ * (Real.sqrt 2 * restrictConst (2 + 2) * ‖φ₀_4‖) :=
          mul_le_mul_of_nonneg_left (norm_gridEmbed_le N hs4 le_rfl φ₀_4) hμ_pos.le
      _ ≤ μ * (Real.sqrt 2 * restrictConst (2 + 2) * B_φ) := by gcongr
      _ = Real.sqrt 2 * restrictConst (2 + 2) * B_φ * μ := by ring
  rw [Real.rpow_two] at hbd_res
  rw [← hcast_w0]
  calc ‖phaseCast N (2 + 2) 0 2 0 (toRescaledFourier N (2 + 2) 0 a ha0 z0_hi - z0_hi)‖
      ≤ a * μ ^ 2 * ‖z0_hi‖ := hbd_res
    _ ≤ a * μ ^ 2 * (Real.sqrt 2 * restrictConst (2 + 2) * B_φ * μ) := by gcongr
    _ = a * (Real.sqrt 2 * restrictConst (2 + 2) * B_φ) * μ ^ 3 := by ring

private lemma norm_nlsPsiApprox_sub_harmonicFlow_le (N : ℕ) {a T B_φ : ℝ}
    (ha0 : 0 < a) (hT : 0 ≤ T) (hB_nn : 0 ≤ B_φ) (hμ1 : latticeSpacing N ≤ 1)
    (φ_sob_ref : ℝ → AnalyticCircleSobolev (2 + 4) 0)
    (hCont : Continuous φ_sob_ref)
    (hDer' : ∀ τ ∈ Set.Icc (-(a * T)) (a * T), HasDerivAt
      (fun τ' : ℝ ↦ AnalyticCircleSobolev.inclusion (by norm_num : (2 : ℝ) + 2 ≤ 2 + 4) le_rfl
        (φ_sob_ref τ'))
      (-(Complex.I / 2) • laplacianAnalytic (by norm_num : ((2 : ℝ) + 2) + 2 ≤ 2 + 4)
          (φ_sob_ref τ) +
        (Complex.I * (nlsGamma a 1 1 : ℂ)) •
          AnalyticCircleSobolev.inclusion (by norm_num : (2 : ℝ) + 2 ≤ 2 + 4) le_rfl
            (analyticCubic (by norm_num : 1 / 2 < (2 : ℝ) + 4) le_rfl (φ_sob_ref τ))) τ)
    (hBd' : ∀ τ ∈ Set.Icc (-(a * T)) (a * T), ‖φ_sob_ref τ‖ ≤ B_φ)
    (hτ_t : a * latticeSpacing N ^ 2 * T ∈ Set.Icc (-(a * T)) (a * T)) :
    let μ := latticeSpacing N
    let φ_s_ref := fun τ ↦ AnalyticCircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 2 + 4)
      le_rfl (φ_sob_ref τ)
    let z₀ : PhaseSpace N 2 0 := μ • gridEmbed N (by norm_num : 1 / 2 < (2 : ℝ)) le_rfl (φ_s_ref 0)
    let D_φ : ℝ := (1 / 2 : ℝ) * B_φ +
      |nlsGamma a 1 1| * ((2 * Real.pi)⁻¹ * mulAnalyticConst (2 + 4) (2 + 4) ^ 2 * B_φ ^ 3)
    let C_ψdiff : ℝ := Real.sqrt 2 * restrictConst 2 * a * D_φ * T
    ‖nlsPsiApprox N (by norm_num : 1 / 2 < (2 : ℝ)) le_rfl a φ_s_ref T -
        harmonicFlow N 2 0 T z₀‖ ≤ C_ψdiff * μ ^ (11 / 4 : ℝ) := by
  intro μ φ_s_ref z₀ D_φ C_ψdiff
  have hs1 : 1 / 2 < (2 : ℝ) := by norm_num
  have hμ_posN : 0 < μ := latticeSpacing_pos N
  have hrc2 := (restrictConst_pos hs1).le
  have hmul := (mulAnalyticConst_pos (2 + 4) (by norm_num : 1 / 2 < (2 + 4 : ℝ))).le
  have hDφ_nn : 0 ≤ D_φ := by dsimp only [D_φ]; positivity
  have hτ0 : (0 : ℝ) ∈ Set.Icc (-(a * T)) (a * T) :=
    ⟨neg_nonpos.2 (mul_nonneg ha0.le hT), mul_nonneg ha0.le hT⟩
  let φ_2 : ℝ → AnalyticCircleSobolev (2 + 2) 0 := fun τ ↦
    AnalyticCircleSobolev.inclusion (by norm_num : (2 : ℝ) + 2 ≤ 2 + 4) le_rfl (φ_sob_ref τ)
  have hinc2_eq : ∀ τ, AnalyticCircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 2 + 2)
      le_rfl (φ_2 τ) = φ_s_ref τ := fun τ ↦ by
    ext k; simp only [φ_2, φ_s_ref, AnalyticCircleSobolev.coeff_inclusion]
  have hsub_icc : Set.uIcc 0 (a * μ ^ 2 * T) ⊆ Set.Icc (-(a * T)) (a * T) :=
    Set.uIcc_subset_Icc hτ0 hτ_t
  let dφ : ℝ → AnalyticCircleSobolev (2 + 2) 0 := fun τ ↦
    -(Complex.I / 2) • laplacianAnalytic
        (by norm_num : ((2 : ℝ) + 2) + 2 ≤ 2 + 4) (φ_sob_ref τ) +
      (Complex.I * (nlsGamma a 1 1 : ℂ)) •
        AnalyticCircleSobolev.inclusion (by norm_num : (2 : ℝ) + 2 ≤ 2 + 4) le_rfl
          (analyticCubic (by norm_num : 1 / 2 < (2 : ℝ) + 4) le_rfl (φ_sob_ref τ))
  have hdφ_cont : Continuous dφ := by
    have h1 : Continuous (laplacianAnalytic (σ := 0) (by norm_num : ((2 : ℝ) + 2) + 2 ≤ 2 + 4)) :=
      (laplacianAnalytic (σ := 0) (by norm_num : ((2 : ℝ) + 2) + 2 ≤ 2 + 4)).continuous
    have h2 : Continuous (analyticCubic (by norm_num : 1 / 2 < (2 : ℝ) + 4) le_rfl) :=
      continuous_analyticCubic (by norm_num) le_rfl
    exact ((h1.comp hCont).const_smul (-(Complex.I / 2))).add
      (((AnalyticCircleSobolev.inclusion _ le_rfl).continuous.comp
        (h2.comp hCont)).const_smul (Complex.I * (nlsGamma a 1 1 : ℂ)))
  have hdφ_bd : ∀ τ ∈ Set.Icc (-(a * T)) (a * T), ‖dφ τ‖ ≤ D_φ := fun τ hτ ↦ by
    have h1 : ‖-(Complex.I / 2) • laplacianAnalytic
          (by norm_num : ((2 : ℝ) + 2) + 2 ≤ 2 + 4) (φ_sob_ref τ)‖ ≤ (1 / 2 : ℝ) * B_φ := by
      rw [norm_smul, norm_neg, norm_div, Complex.norm_I, Complex.norm_ofNat]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact (norm_laplacianAnalytic_le _ (φ_sob_ref τ)).trans (hBd' τ hτ)
    have h2 : ‖(Complex.I * (nlsGamma a 1 1 : ℂ)) •
          AnalyticCircleSobolev.inclusion (by norm_num : (2 : ℝ) + 2 ≤ 2 + 4) le_rfl
            (analyticCubic (by norm_num : 1 / 2 < (2 : ℝ) + 4) le_rfl (φ_sob_ref τ))‖ ≤
        |nlsGamma a 1 1| *
          ((2 * Real.pi)⁻¹ * mulAnalyticConst (2 + 4) (2 + 4) ^ 2 * B_φ ^ 3) := by
      rw [norm_smul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      refine (AnalyticCircleSobolev.norm_inclusion_le (by norm_num) le_rfl _).trans ?_
      exact (norm_analyticCubic_le (by norm_num) le_rfl (φ_sob_ref τ)).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hBd' τ hτ) 3)
          (by positivity))
    exact (norm_add_le _ _).trans (add_le_add h1 h2)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := a * μ ^ 2 * T)
    (fun τ hτ' ↦ hDer' τ (hsub_icc hτ'))
    (hdφ_cont.intervalIntegrable 0 (a * μ ^ 2 * T))
  have hφ_diff : ‖φ_s_ref (a * μ ^ 2 * T) - φ_s_ref 0‖ ≤ a * D_φ * T * μ ^ (7 / 4 : ℝ) := by
    have hinc_eq : φ_s_ref (a * μ ^ 2 * T) - φ_s_ref 0 =
        AnalyticCircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 2 + 2) le_rfl
          (φ_2 (a * μ ^ 2 * T) - φ_2 0) := by
      rw [map_sub, hinc2_eq, hinc2_eq]
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const (f := dφ) (C := D_φ)
      (a := 0) (b := a * μ ^ 2 * T)
      fun τ hτ' ↦ hdφ_bd τ (hsub_icc (Set.uIoc_subset_uIcc hτ'))
    rw [hftc, sub_zero, abs_mul, abs_mul, abs_of_pos ha0, abs_of_nonneg (sq_nonneg μ),
      abs_of_nonneg hT] at hint
    have h2_le : μ ^ 2 ≤ μ ^ (7 / 4 : ℝ) := by
      rw [← Real.rpow_natCast μ 2]
      exact Real.rpow_le_rpow_of_exponent_ge hμ_posN hμ1 (by norm_num)
    rw [hinc_eq]
    refine (AnalyticCircleSobolev.norm_inclusion_le (by norm_num) le_rfl _).trans ?_
    calc ‖φ_2 (a * μ ^ 2 * T) - φ_2 0‖
        ≤ D_φ * (a * μ ^ 2 * T) := hint
      _ = a * D_φ * T * μ ^ 2 := by ring
      _ ≤ a * D_φ * T * μ ^ (7 / 4 : ℝ) := by gcongr
  have heq : nlsPsiApprox N hs1 le_rfl a φ_s_ref T - harmonicFlow N 2 0 T z₀ =
      harmonicFlow N 2 0 T (μ • gridEmbed N hs1 le_rfl (φ_s_ref (a * μ ^ 2 * T) - φ_s_ref 0)) := by
    dsimp only [z₀]
    rw [nlsPsiApprox_eq_harmonicFlow]
    simp only [map_sub, map_smul, smul_sub]
    rfl
  have hpow_add : μ * μ ^ (7 / 4 : ℝ) = μ ^ (11 / 4 : ℝ) := by
    conv_lhs => enter [1]; rw [← Real.rpow_one μ]
    rw [← Real.rpow_add hμ_posN]
    congr 1; norm_num
  rw [heq, (harmonicFlow N 2 0 T).norm_map, norm_smul, Real.norm_of_nonneg hμ_posN.le]
  calc μ * ‖gridEmbed N hs1 le_rfl (φ_s_ref (a * μ ^ 2 * T) - φ_s_ref 0)‖
      ≤ μ * (Real.sqrt 2 * restrictConst 2 * ‖φ_s_ref (a * μ ^ 2 * T) - φ_s_ref 0‖) :=
        mul_le_mul_of_nonneg_left (norm_gridEmbed_le N hs1 le_rfl _) hμ_posN.le
    _ ≤ μ * (Real.sqrt 2 * restrictConst 2 * (a * D_φ * T * μ ^ (7 / 4 : ℝ))) := by gcongr
    _ = C_ψdiff * (μ * μ ^ (7 / 4 : ℝ)) := by dsimp only [C_ψdiff]; ring
    _ = C_ψdiff * μ ^ (11 / 4 : ℝ) := by rw [hpow_add]

private lemma kgShiftConstDBC_nonneg {s a : ℝ} (hs1 : 1 / 2 < s) (ha0 : 0 ≤ a) (ha1 : a < 1 / 3)
    (α β : ℝ) : 0 ≤ kgShiftConstDBC s a α β := by
  have := (cubicDBCHamConst_pos hs1).le
  have := (homologicalConst_pos ha0 ha1).le
  rw [kgShiftConstDBC_def]; positivity

private lemma kgApproxConstDBC_nonneg {s a : ℝ} (hs1 : 1 / 2 < s) (ha0 : 0 ≤ a) (ha1 : a < 1 / 3)
    (α β : ℝ) : 0 ≤ kgApproxConstDBC s a α β := by
  have := (cubicDBCHamConst_pos hs1).le
  have := (quarticHamConst_pos hs1).le
  have := (homologicalConst_pos ha0 ha1).le
  rw [kgApproxConstDBC_def]; dsimp only; positivity

private lemma norm_y0_sub_linear_le (N : ℕ) {a B_φ : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1 / 3) (hB_nn : 0 ≤ B_φ) (hμ1 : latticeSpacing N ≤ 1)
    (φ_sob0 : AnalyticCircleSobolev (2 + 4) 0) (hbd0 : ‖φ_sob0‖ ≤ B_φ)
    (hy0_bd : ‖kgTransformSkewInv ha0.le ha1 1 1
        (toRescaledFourier N 2 0 a ha0.le
          (latticeSpacing N • gridEmbed N (by norm_num : 1 / 2 < (2 : ℝ)) le_rfl
            (AnalyticCircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 2 + 4) le_rfl φ_sob0)))‖ ≤
      2 * ((Real.sqrt 2 * restrictConst 2 * B_φ + 1) * latticeSpacing N))
    (hy0_ball : kgTransformSkewInv ha0.le ha1 1 1
        (toRescaledFourier N 2 0 a ha0.le
          (latticeSpacing N • gridEmbed N (by norm_num : 1 / 2 < (2 : ℝ)) le_rfl
            (AnalyticCircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 2 + 4) le_rfl φ_sob0))) ∈
      Metric.ball 0 (kgRadiusDBC 2 a 1 1)) :
    let μ := latticeSpacing N
    let K_ψa : ℝ := Real.sqrt 2 * restrictConst 2 * B_φ
    let K_ψ : ℝ := K_ψa + 1
    let S_w : ℝ := Real.sqrt (Real.sqrt (1 + 4 * a)) * K_ψa
    let K_X1 : ℝ := homologicalConst a * (cubicDBCHamConst 2 * |(1 : ℝ)|)
    let K_psi4 : ℝ := a * (Real.sqrt 2 * restrictConst (2 + 2) * B_φ)
    let C_y0 : ℝ :=
      kgApproxConstDBC 2 a 1 1 * (2 * K_ψ) ^ 3 +
        K_X1 * (4 * kgShiftConstDBC 2 a 1 1 * K_ψ ^ 2) * (2 * K_ψ + S_w) +
        K_X1 * K_psi4 * (S_w + K_ψa) +
        K_psi4
    let φ₀_2 := AnalyticCircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 2 + 4) le_rfl φ_sob0
    let z₀ : PhaseSpace N 2 0 := μ • gridEmbed N (by norm_num : 1 / 2 < (2 : ℝ)) le_rfl φ₀_2
    let w₀ : PhaseSpace N 2 0 := toRescaledFourier N 2 0 a ha0.le z₀
    let y₀ : PhaseSpace N 2 0 := kgTransformSkewInv ha0.le ha1 1 1 w₀
    let X1 := (phaseSymplecticForm N 2 0).hamiltonianVectorField (kgGen1Skew ha0.le ha1 1)
    ‖y₀ - (z₀ - X1 z₀)‖ ≤ C_y0 * μ ^ 3 := by
  intro μ K_ψa K_ψ S_w K_X1 K_psi4 C_y0 φ₀_2 z₀ w₀ y₀ X1
  have hs1 : 1 / 2 < (2 : ℝ) := by norm_num
  have hs2 : (2 : ℝ) < 5 / 2 := by norm_num
  have hμ_posN : 0 < μ := latticeSpacing_pos N
  have hrc2 := (restrictConst_pos hs1).le
  have hrc4 := (restrictConst_pos (by norm_num : 1 / 2 < (2 : ℝ) + 2)).le
  have hcc := (cubicDBCHamConst_pos hs1).le
  have hhc := (homologicalConst_pos ha0.le ha1).le
  have hShift := kgShiftConstDBC_nonneg hs1 ha0.le ha1 1 1
  have hKap := kgApproxConstDBC_nonneg hs1 ha0.le ha1 1 1
  have hGlobal := (theorem_3_1_dbc N hs1 hs2 ha0.le ha1 le_rfl
    (by norm_num : 1 / 2 < (2 : ℝ) - 0) 1 1).2.2.2.2.2.1
  have hTy0 : kgTransformSkew ha0.le ha1 1 1 y₀ = w₀ := (hGlobal w₀).2.1
  have hz0_bd : ‖z₀‖ ≤ K_ψa * μ := by
    dsimp only [z₀]
    rw [norm_smul, Real.norm_of_nonneg hμ_posN.le]
    have h1 := norm_gridEmbed_le N hs1 le_rfl φ₀_2
    have h2 : ‖φ₀_2‖ ≤ B_φ :=
      (AnalyticCircleSobolev.norm_inclusion_le (by norm_num) le_rfl _).trans hbd0
    calc μ * ‖gridEmbed N hs1 le_rfl φ₀_2‖
        ≤ μ * (Real.sqrt 2 * restrictConst 2 * ‖φ₀_2‖) :=
          mul_le_mul_of_nonneg_left h1 hμ_posN.le
      _ ≤ μ * (Real.sqrt 2 * restrictConst 2 * B_φ) := by gcongr
      _ = K_ψa * μ := by dsimp only [K_ψa]; ring
  have hw0_bd : ‖w₀‖ ≤ S_w * μ :=
    (norm_toRescaledFourier_le N 2 0 ha0.le z₀).trans
      ((mul_le_mul_of_nonneg_left hz0_bd (Real.sqrt_nonneg _)).trans_eq (by dsimp [S_w]; ring))
  have hy0_bd' : ‖y₀‖ ≤ 2 * K_ψ * μ := by
    rw [mul_assoc]; exact hy0_bd
  have hy0_w0 : ‖y₀ - w₀‖ ≤ 4 * kgShiftConstDBC 2 a 1 1 * K_ψ ^ 2 * μ ^ 2 := by
    have hsh := (theorem_3_1_dbc N hs1 hs2 ha0.le ha1 le_rfl
      (by norm_num : 1 / 2 < (2 : ℝ) - 0) 1 1).2.2.2.2.2.2 y₀ hy0_ball |>.2.2.1
    rw [hTy0] at hsh
    calc ‖y₀ - w₀‖ ≤ kgShiftConstDBC 2 a 1 1 * ‖y₀‖ ^ 2 := hsh
      _ ≤ kgShiftConstDBC 2 a 1 1 * (2 * K_ψ * μ) ^ 2 := by gcongr
      _ = 4 * kgShiftConstDBC 2 a 1 1 * K_ψ ^ 2 * μ ^ 2 := by ring
  have hw0_z0 : ‖w₀ - z₀‖ ≤ K_psi4 * μ ^ 3 :=
    norm_toRescaled_gridEmbed_sub_le N ha0.le φ_sob0 hbd0
  have ht1 : ‖-(kgTransformSkew ha0.le ha1 1 1 y₀ - (y₀ + X1 y₀))‖ ≤
      kgApproxConstDBC 2 a 1 1 * (2 * K_ψ) ^ 3 * μ ^ 3 := by
    rw [norm_neg]
    calc ‖kgTransformSkew ha0.le ha1 1 1 y₀ - (y₀ + X1 y₀)‖
        ≤ kgApproxConstDBC 2 a 1 1 * ‖y₀‖ ^ 3 :=
          norm_kgTransformSkew_sub_add_X1_le N hs1 hs2 ha0.le ha1 1 1 hy0_ball
      _ ≤ kgApproxConstDBC 2 a 1 1 * (2 * K_ψ * μ) ^ 3 := by gcongr
      _ = kgApproxConstDBC 2 a 1 1 * (2 * K_ψ) ^ 3 * μ ^ 3 := by ring
  have ht2 : ‖X1 y₀ - X1 w₀‖ ≤
      K_X1 * (4 * kgShiftConstDBC 2 a 1 1 * K_ψ ^ 2) * (2 * K_ψ + S_w) * μ ^ 3 := by
    calc ‖X1 y₀ - X1 w₀‖
        ≤ K_X1 * ‖y₀ - w₀‖ * (‖y₀‖ + ‖w₀‖) :=
          norm_hamiltonianVectorField_kgGen1Skew_sub_le hs1 hs2 ha0.le ha1 1 y₀ w₀
      _ ≤ K_X1 * (4 * kgShiftConstDBC 2 a 1 1 * K_ψ ^ 2 * μ ^ 2) *
            (2 * K_ψ * μ + S_w * μ) := by gcongr
      _ = K_X1 * (4 * kgShiftConstDBC 2 a 1 1 * K_ψ ^ 2) * (2 * K_ψ + S_w) * μ ^ 3 := by ring
  have ht3 : ‖X1 w₀ - X1 z₀‖ ≤ K_X1 * K_psi4 * (S_w + K_ψa) * μ ^ 3 := by
    have hμ43 : μ ^ 4 ≤ μ ^ 3 := by
      calc μ ^ 4 = μ ^ 3 * μ := by ring
        _ ≤ μ ^ 3 * 1 := by gcongr
        _ = μ ^ 3 := mul_one _
    calc ‖X1 w₀ - X1 z₀‖
        ≤ K_X1 * ‖w₀ - z₀‖ * (‖w₀‖ + ‖z₀‖) :=
          norm_hamiltonianVectorField_kgGen1Skew_sub_le hs1 hs2 ha0.le ha1 1 w₀ z₀
      _ ≤ K_X1 * (K_psi4 * μ ^ 3) * (S_w * μ + K_ψa * μ) := by gcongr
      _ = K_X1 * K_psi4 * (S_w + K_ψa) * μ ^ 4 := by ring
      _ ≤ K_X1 * K_psi4 * (S_w + K_ψa) * μ ^ 3 := by gcongr
  have hsp : y₀ - (z₀ - X1 z₀) =
      -(kgTransformSkew ha0.le ha1 1 1 y₀ - (y₀ + X1 y₀)) -
      (X1 y₀ - X1 w₀) - (X1 w₀ - X1 z₀) + (w₀ - z₀) := by
    rw [hTy0]; abel
  rw [hsp]
  have h12 := (norm_sub_le _ _).trans (add_le_add ht1 ht2)
  have h123 := (norm_sub_le _ _).trans (add_le_add h12 ht3)
  have h1234 := (norm_add_le _ _).trans (add_le_add h123 hw0_z0)
  exact h1234.trans_eq (by dsimp only [C_y0]; ring)

private lemma dbc_s2_trajectory_decomposition_step (N : ℕ) {a T B_φ C_rem : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1 / 3) (hT : T = Real.pi / 2) (hB_nn : 0 ≤ B_φ)
    (hμ1 : latticeSpacing N ≤ 1)
    (φ_sob_ref : ℝ → AnalyticCircleSobolev (2 + 4) 0)
    (φ₀_0 : AnalyticCircleSobolev 2 0)
    (hCont : Continuous φ_sob_ref)
    (hinc0 : AnalyticCircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 2 + 4) le_rfl (φ_sob_ref 0) =
      φ₀_0)
    (hDer' : ∀ τ ∈ Set.Icc (-(a * T)) (a * T), HasDerivAt
      (fun τ' : ℝ ↦ AnalyticCircleSobolev.inclusion (by norm_num : (2 : ℝ) + 2 ≤ 2 + 4) le_rfl
        (φ_sob_ref τ'))
      (-(Complex.I / 2) • laplacianAnalytic (by norm_num : ((2 : ℝ) + 2) + 2 ≤ 2 + 4)
          (φ_sob_ref τ) +
        (Complex.I * (nlsGamma a 1 1 : ℂ)) •
          AnalyticCircleSobolev.inclusion (by norm_num : (2 : ℝ) + 2 ≤ 2 + 4) le_rfl
            (analyticCubic (by norm_num : 1 / 2 < (2 : ℝ) + 4) le_rfl (φ_sob_ref τ))) τ)
    (hBd' : ∀ τ ∈ Set.Icc (-(a * T)) (a * T), ‖φ_sob_ref τ‖ ≤ B_φ)
    (hτ_t : a * latticeSpacing N ^ 2 * (Real.pi / 2) ∈ Set.Icc (-(a * T)) (a * T))
    (y : ℝ → PhaseSpace N 2 0)
    (hy0_bd : ‖kgTransformSkewInv ha0.le ha1 1 1
        (toRescaledFourier N 2 0 a ha0.le
          (latticeSpacing N • gridEmbed N (by norm_num : 1 / 2 < (2 : ℝ)) le_rfl φ₀_0))‖ ≤
      2 * ((Real.sqrt 2 * restrictConst 2 * B_φ + 1) * latticeSpacing N))
    (hy0_ball : kgTransformSkewInv ha0.le ha1 1 1
        (toRescaledFourier N 2 0 a ha0.le
          (latticeSpacing N • gridEmbed N (by norm_num : 1 / 2 < (2 : ℝ)) le_rfl φ₀_0)) ∈
      Metric.ball 0 (kgRadiusDBC 2 a 1 1))
    (hy_norm_t : ‖y (Real.pi / 2)‖ ≤
      2 * ((Real.sqrt 2 * restrictConst 2 * B_φ + 1) * latticeSpacing N))
    (hy_ball_t : y (Real.pi / 2) ∈ Metric.ball 0 (kgRadiusDBC 2 a 1 1))
    (hyerr_t : ‖y (Real.pi / 2) -
        nlsPsiApprox N (by norm_num : 1 / 2 < (2 : ℝ)) le_rfl a
          (fun τ ↦ AnalyticCircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 2 + 4) le_rfl
            (φ_sob_ref τ)) (Real.pi / 2)‖ ≤
      dbcLemma41Const 2 a 1 1 T B_φ * latticeSpacing N ^ 2)
    (hduh_t : y (Real.pi / 2) -
        nlsPsiApprox N (by norm_num : 1 / 2 < (2 : ℝ)) le_rfl a
          (fun τ ↦ AnalyticCircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 2 + 4) le_rfl
            (φ_sob_ref τ)) (Real.pi / 2) =
      phaseRotation N 2 0 (fun k ↦ modeFreq N a k.1) (Real.pi / 2)
          (kgTransformSkewInv ha0.le ha1 1 1
              (toRescaledFourier N 2 0 a ha0.le
                (latticeSpacing N • gridEmbed N (by norm_num : 1 / 2 < (2 : ℝ)) le_rfl φ₀_0)) -
            nlsPsiApprox N (by norm_num : 1 / 2 < (2 : ℝ)) le_rfl a
              (fun τ ↦ AnalyticCircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 2 + 4) le_rfl
                (φ_sob_ref τ)) 0) +
        phaseRotation N 2 0 (fun k ↦ modeFreq N a k.1) (Real.pi / 2)
          (∫ s' in (0 : ℝ)..(Real.pi / 2),
            phaseRotation N 2 0 (fun k ↦ modeFreq N a k.1) (-s')
              ((phaseSymplecticForm N 2 0).hamiltonianVectorField
                  (kgNormalFormSkew ha0.le ha1 1 1) (y s') -
                (phaseSymplecticForm N 2 0).hamiltonianVectorField
                  (kgNormalFormSkew ha0.le ha1 1 1)
                  (nlsPsiApprox N (by norm_num : 1 / 2 < (2 : ℝ)) le_rfl a
                    (fun τ ↦ AnalyticCircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 2 + 4) le_rfl
                      (φ_sob_ref τ)) s') +
                (phaseSymplecticForm N 2 0).hamiltonianVectorField
                  (kgRemainderSkew ha0.le ha1 1 1) (y s') +
                nlsDispErr N (by norm_num : 1 / 2 < (2 : ℝ)) le_rfl ha0.le φ_sob_ref s' +
                (phaseSymplecticForm N 2 0).hamiltonianVectorField
                  (hamZrSkew ha0.le ha1 1 1)
                  (nlsPsiApprox N (by norm_num : 1 / 2 < (2 : ℝ)) le_rfl a
                    (fun τ ↦ AnalyticCircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 2 + 4) le_rfl
                      (φ_sob_ref τ)) s'))))
    (hint_bd : ‖∫ s' in (0 : ℝ)..(Real.pi / 2),
        phaseRotation N 2 0 (fun k ↦ modeFreq N a k.1) (-s')
          ((phaseSymplecticForm N 2 0).hamiltonianVectorField
              (kgNormalFormSkew ha0.le ha1 1 1) (y s') -
            (phaseSymplecticForm N 2 0).hamiltonianVectorField
              (kgNormalFormSkew ha0.le ha1 1 1)
              (nlsPsiApprox N (by norm_num : 1 / 2 < (2 : ℝ)) le_rfl a
                (fun τ ↦ AnalyticCircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 2 + 4) le_rfl
                  (φ_sob_ref τ)) s') +
            (phaseSymplecticForm N 2 0).hamiltonianVectorField
              (kgRemainderSkew ha0.le ha1 1 1) (y s') +
            nlsDispErr N (by norm_num : 1 / 2 < (2 : ℝ)) le_rfl ha0.le φ_sob_ref s' +
            (phaseSymplecticForm N 2 0).hamiltonianVectorField
              (hamZrSkew ha0.le ha1 1 1)
              (nlsPsiApprox N (by norm_num : 1 / 2 < (2 : ℝ)) le_rfl a
                (fun τ ↦ AnalyticCircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 2 + 4) le_rfl
                  (φ_sob_ref τ)) s'))‖ ≤
      (12 * kgNFConstDBC 2 a 1 1 * (Real.sqrt 2 * restrictConst 2 * B_φ + 1) ^ 2 *
          dbcLemma41Const 2 a 1 1 T B_φ +
        16 * kgRemConstDBC 2 a 1 1 * (Real.sqrt 2 * restrictConst 2 * B_φ + 1) ^ 4 +
        nlsDispersionConst 2 a * B_φ +
        quarticRemDBCConst 2 0 a 1 1 * (Real.sqrt 2 * restrictConst 2 * B_φ) ^ 3) *
        T * latticeSpacing N ^ (3 - 1 / 4 : ℝ))
    (hCrem_eq : C_rem =
      let K_ψa : ℝ := Real.sqrt 2 * restrictConst 2 * B_φ
      let K_ψ : ℝ := K_ψa + 1
      let C₁_base : ℝ := dbcLemma41Const 2 a 1 1 T B_φ
      let S_w : ℝ := Real.sqrt (Real.sqrt (1 + 4 * a)) * K_ψa
      let K_X1 : ℝ := homologicalConst a * (cubicDBCHamConst 2 * |(1 : ℝ)|)
      let K_X10 : ℝ := (Real.pi / 2) * (cubicDBCHamConst 2 * |(1 : ℝ)|)
      let K_psi4 : ℝ := a * (Real.sqrt 2 * restrictConst (2 + 2) * B_φ)
      let D_φ : ℝ := (1 / 2 : ℝ) * B_φ +
        |nlsGamma a 1 1| * ((2 * Real.pi)⁻¹ * mulAnalyticConst (2 + 4) (2 + 4) ^ 2 * B_φ ^ 3)
      let C_ψdiff : ℝ := Real.sqrt 2 * restrictConst 2 * a * D_φ * T
      let C_int : ℝ :=
        12 * kgNFConstDBC 2 a 1 1 * K_ψ ^ 2 * C₁_base +
          16 * kgRemConstDBC 2 a 1 1 * K_ψ ^ 4 +
          nlsDispersionConst 2 a * B_φ +
          quarticRemDBCConst 2 0 a 1 1 * K_ψa ^ 3
      let C_y0 : ℝ :=
        kgApproxConstDBC 2 a 1 1 * (2 * K_ψ) ^ 3 +
          K_X1 * (4 * kgShiftConstDBC 2 a 1 1 * K_ψ ^ 2) * (2 * K_ψ + S_w) +
          K_X1 * K_psi4 * (S_w + K_ψa) +
          K_psi4
      let C_Ey : ℝ := C_y0 + C_int * T
      let C_ET : ℝ :=
        kgApproxConstDBC 2 a 1 1 * (2 * K_ψ) ^ 3 +
          K_X1 * C₁_base * (2 * K_ψ + K_ψa) +
          K_X1 * C_ψdiff * (2 * K_ψa)
      C_Ey + K_psi4 + a * C_Ey + C_ET + a * C_ET + K_X10 * C_ψdiff * (2 * K_ψa)) :
    let μ := latticeSpacing N
    let φ_s_ref := fun τ ↦ AnalyticCircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 2 + 4)
      le_rfl (φ_sob_ref τ)
    let z₀ : PhaseSpace N 2 0 := μ • gridEmbed N (by norm_num : 1 / 2 < (2 : ℝ)) le_rfl φ₀_0
    let z : ℝ → PhaseSpace N 2 0 := fun t ↦
      fromRescaledFourier N 2 0 a ha0.le (kgTransformSkew ha0.le ha1 1 1 (y t))
    let ψa : ℝ → PhaseSpace N 2 0 :=
      nlsPsiApprox N (by norm_num : 1 / 2 < (2 : ℝ)) le_rfl a φ_s_ref
    let X1 := (phaseSymplecticForm N 2 0).hamiltonianVectorField (kgGen1Skew ha0.le ha1 1)
    let X10 := (phaseSymplecticForm N 2 0).hamiltonianVectorField (chi10Skew 1)
    let rot := phaseRotation N 2 0 (fun k ↦ modeFreq N a k.1) (Real.pi / 2)
    let z_rot := harmonicFlow N 2 0 (Real.pi / 2) z₀
    ‖z (Real.pi / 2) - ψa (Real.pi / 2) -
        μ ^ 2 • dbcZ10 N (by norm_num : 1 / 2 < (2 : ℝ)) a 1 φ₀_0 (Real.pi / 2) -
        ((fromRescaledFourier N 2 0 a ha0.le (X1 z_rot) - X10 z_rot) -
         (fromRescaledFourier N 2 0 a ha0.le (rot (X1 z₀)) - rot (X10 z₀)))‖ ≤
      C_rem * μ ^ (11 / 4 : ℝ) ∧
    ‖μ ^ 3 • dbcZ2NF 1 y z ψa (Real.pi / 2) -
        ((fromRescaledFourier N 2 0 a ha0.le (X1 z_rot) - X10 z_rot) -
         (fromRescaledFourier N 2 0 a ha0.le (rot (X1 z₀)) - rot (X1 z₀)))‖ ≤
      C_rem * μ ^ (11 / 4 : ℝ) := by
  intro μ φ_s_ref z₀ z ψa X1 X10 rot z_rot
  have hs1 : 1 / 2 < (2 : ℝ) := by norm_num
  have hs2 : (2 : ℝ) < 5 / 2 := by norm_num
  have hT_nn : 0 ≤ T := by rw [hT]; positivity
  have hμ_posN : 0 < μ := latticeSpacing_pos N
  have hμ2_ne : μ ^ 2 ≠ 0 := pow_ne_zero 2 hμ_posN.ne'
  have hμ3_ne : μ ^ 3 ≠ 0 := pow_ne_zero 3 hμ_posN.ne'
  have hμ3_le : μ ^ 3 ≤ μ ^ (11 / 4 : ℝ) := by
    rw [← Real.rpow_natCast μ 3]
    exact Real.rpow_le_rpow_of_exponent_ge hμ_posN hμ1 (by norm_num)
  have hμ15_le : μ ^ (15 / 4 : ℝ) ≤ μ ^ (11 / 4 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hμ_posN hμ1 (by norm_num)
  have hpow15 : μ ^ (11 / 4 : ℝ) * μ = μ ^ (15 / 4 : ℝ) := by
    conv_rhs => rw [show (15 / 4 : ℝ) = 11 / 4 + 1 by norm_num, Real.rpow_add hμ_posN,
      Real.rpow_one]
  set K_ψa : ℝ := Real.sqrt 2 * restrictConst 2 * B_φ
  set K_ψ : ℝ := K_ψa + 1
  set C₁_base : ℝ := dbcLemma41Const 2 a 1 1 T B_φ
  set S_w : ℝ := Real.sqrt (Real.sqrt (1 + 4 * a)) * K_ψa
  set K_X1 : ℝ := homologicalConst a * (cubicDBCHamConst 2 * |(1 : ℝ)|)
  set K_X10 : ℝ := (Real.pi / 2) * (cubicDBCHamConst 2 * |(1 : ℝ)|)
  set K_psi4 : ℝ := a * (Real.sqrt 2 * restrictConst (2 + 2) * B_φ)
  set D_φ : ℝ := (1 / 2 : ℝ) * B_φ +
    |nlsGamma a 1 1| * ((2 * Real.pi)⁻¹ * mulAnalyticConst (2 + 4) (2 + 4) ^ 2 * B_φ ^ 3)
  set C_ψdiff : ℝ := Real.sqrt 2 * restrictConst 2 * a * D_φ * T
  set C_int : ℝ :=
    12 * kgNFConstDBC 2 a 1 1 * K_ψ ^ 2 * C₁_base +
      16 * kgRemConstDBC 2 a 1 1 * K_ψ ^ 4 +
      nlsDispersionConst 2 a * B_φ +
      quarticRemDBCConst 2 0 a 1 1 * K_ψa ^ 3
  set C_y0 : ℝ :=
    kgApproxConstDBC 2 a 1 1 * (2 * K_ψ) ^ 3 +
      K_X1 * (4 * kgShiftConstDBC 2 a 1 1 * K_ψ ^ 2) * (2 * K_ψ + S_w) +
      K_X1 * K_psi4 * (S_w + K_ψa) +
      K_psi4
  set C_Ey : ℝ := C_y0 + C_int * T
  set C_ET : ℝ :=
    kgApproxConstDBC 2 a 1 1 * (2 * K_ψ) ^ 3 +
      K_X1 * C₁_base * (2 * K_ψ + K_ψa) +
      K_X1 * C_ψdiff * (2 * K_ψa)
  have hrc2 := (restrictConst_pos hs1).le
  have hrc4 := (restrictConst_pos (by norm_num : 1 / 2 < (2 : ℝ) + 2)).le
  have hmul := (mulAnalyticConst_pos (2 + 4) (by norm_num : 1 / 2 < (2 + 4 : ℝ))).le
  have hcc := (cubicDBCHamConst_pos hs1).le
  have hhc := (homologicalConst_pos ha0.le ha1).le
  have hShift := kgShiftConstDBC_nonneg hs1 ha0.le ha1 1 1
  have hKap := kgApproxConstDBC_nonneg hs1 ha0.le ha1 1 1
  have hC1_nn : 0 ≤ C₁_base := dbcLemma41Const_nonneg hs1 ha0 ha1 hT_nn hB_nn
  have hCy0_nn : 0 ≤ C_y0 := by dsimp only [C_y0, K_X1, K_psi4, S_w, K_ψ, K_ψa]; positivity
  have hCψ_nn : 0 ≤ C_ψdiff := by dsimp only [C_ψdiff, D_φ]; positivity
  have hτ0 : (0 : ℝ) ∈ Set.Icc (-(a * T)) (a * T) :=
    ⟨neg_nonpos.2 (mul_nonneg ha0.le hT_nn), mul_nonneg ha0.le hT_nn⟩
  let w₀ : PhaseSpace N 2 0 := toRescaledFourier N 2 0 a ha0.le z₀
  let y₀ : PhaseSpace N 2 0 := kgTransformSkewInv ha0.le ha1 1 1 w₀
  have hψa0 : ψa 0 = z₀ := by
    dsimp only [ψa, z₀, φ_s_ref]
    rw [nlsPsiApprox_zero, hinc0]
  have hy0_exp : ‖y₀ - (z₀ - X1 z₀)‖ ≤ C_y0 * μ ^ 3 := by
    have hbd0 := hBd' 0 hτ0
    have hres := norm_y0_sub_linear_le N ha0 ha1 hB_nn hμ1 (φ_sob_ref 0) hbd0
      (by rw [hinc0]; exact hy0_bd) (by rw [hinc0]; exact hy0_ball)
    simpa only [hinc0] using hres
  have hEy_bd : ‖(y (Real.pi / 2) - ψa (Real.pi / 2)) + rot (X1 z₀)‖ ≤
      C_Ey * μ ^ (11 / 4 : ℝ) := by
    let I_duh : PhaseSpace N 2 0 := ∫ s' in (0 : ℝ)..(Real.pi / 2),
      phaseRotation N 2 0 (fun k ↦ modeFreq N a k.1) (-s')
        ((phaseSymplecticForm N 2 0).hamiltonianVectorField
            (kgNormalFormSkew ha0.le ha1 1 1) (y s') -
          (phaseSymplecticForm N 2 0).hamiltonianVectorField
            (kgNormalFormSkew ha0.le ha1 1 1) (ψa s') +
          (phaseSymplecticForm N 2 0).hamiltonianVectorField
            (kgRemainderSkew ha0.le ha1 1 1) (y s') +
          nlsDispErr N hs1 le_rfl ha0.le φ_sob_ref s' +
          (phaseSymplecticForm N 2 0).hamiltonianVectorField
            (hamZrSkew ha0.le ha1 1 1) (ψa s'))
    have hsp : (y (Real.pi / 2) - ψa (Real.pi / 2)) + rot (X1 z₀) =
        rot (y₀ - (z₀ - X1 z₀)) + rot I_duh := by
      have hduh' : y (Real.pi / 2) - ψa (Real.pi / 2) = rot (y₀ - ψa 0) + rot I_duh := hduh_t
      rw [hduh', hψa0]
      have hlin : rot (y₀ - (z₀ - X1 z₀)) = rot (y₀ - z₀) + rot (X1 z₀) := by
        rw [show y₀ - (z₀ - X1 z₀) = (y₀ - z₀) + X1 z₀ by abel, map_add]
      rw [hlin]; abel
    have h1 : ‖rot (y₀ - (z₀ - X1 z₀))‖ ≤ C_y0 * μ ^ (11 / 4 : ℝ) := by
      dsimp only [rot]
      rw [(isUnitaryGroupGenerator_phaseRotation N 2 0 _).norm_map]
      exact hy0_exp.trans (mul_le_mul_of_nonneg_left hμ3_le hCy0_nn)
    have h2 : ‖rot I_duh‖ ≤ C_int * T * μ ^ (11 / 4 : ℝ) := by
      dsimp only [rot]
      rw [(isUnitaryGroupGenerator_phaseRotation N 2 0 _).norm_map]
      simpa only [show (3 : ℝ) - 1 / 4 = 11 / 4 by norm_num] using hint_bd
    rw [hsp]
    exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by dsimp only [C_Ey]; ring))
  have hψa_hi : ‖ψa (Real.pi / 2) - z_rot‖ ≤ C_ψdiff * μ ^ (11 / 4 : ℝ) := by
    have hτ_t' : a * latticeSpacing N ^ 2 * T ∈ Set.Icc (-(a * T)) (a * T) := by
      rw [hT]; rw [hT] at hτ_t; exact hτ_t
    have hres := norm_nlsPsiApprox_sub_harmonicFlow_le N ha0 hT_nn hB_nn hμ1 φ_sob_ref hCont
      hDer' hBd' hτ_t'
    dsimp only at hres
    rw [hinc0] at hres
    dsimp only [ψa, z_rot, z₀, C_ψdiff, D_φ, φ_s_ref, μ]
    rw [← hT]
    exact hres
  have hz0_bd : ‖z₀‖ ≤ K_ψa * μ := by
    dsimp only [z₀]
    rw [norm_smul, Real.norm_of_nonneg hμ_posN.le, ← hinc0]
    have h1 := norm_gridEmbed_le N hs1 le_rfl (φ_s_ref 0)
    have h2 : ‖φ_s_ref 0‖ ≤ B_φ :=
      (AnalyticCircleSobolev.norm_inclusion_le (by norm_num) le_rfl _).trans (hBd' 0 hτ0)
    calc μ * ‖gridEmbed N hs1 le_rfl (φ_s_ref 0)‖
        ≤ μ * (Real.sqrt 2 * restrictConst 2 * ‖φ_s_ref 0‖) :=
          mul_le_mul_of_nonneg_left h1 hμ_posN.le
      _ ≤ μ * (Real.sqrt 2 * restrictConst 2 * B_φ) := by gcongr
      _ = K_ψa * μ := by dsimp only [K_ψa]; ring
  have hψa_bd : ‖ψa (Real.pi / 2)‖ ≤ K_ψa * μ := by
    have h1 := norm_nlsPsiApprox_le N hs1 le_rfl a φ_s_ref (Real.pi / 2)
    have h2 : ‖φ_s_ref (a * μ ^ 2 * (Real.pi / 2))‖ ≤ B_φ :=
      (AnalyticCircleSobolev.norm_inclusion_le (by norm_num) le_rfl _).trans (hBd' _ hτ_t)
    calc ‖ψa (Real.pi / 2)‖
        ≤ Real.sqrt 2 * restrictConst 2 * μ * ‖φ_s_ref (a * μ ^ 2 * (Real.pi / 2))‖ := h1
      _ ≤ Real.sqrt 2 * restrictConst 2 * μ * B_φ := by gcongr
      _ = K_ψa * μ := by dsimp only [K_ψa]; ring
  have hzrot_bd : ‖z_rot‖ ≤ K_ψa * μ := by
    dsimp only [z_rot]
    rw [(harmonicFlow N 2 0 (Real.pi / 2)).norm_map]
    exact hz0_bd
  have hET_bd : ‖(kgTransformSkew ha0.le ha1 1 1 (y (Real.pi / 2)) - y (Real.pi / 2)) -
      X1 z_rot‖ ≤ C_ET * μ ^ (11 / 4 : ℝ) := by
    have ht1 : ‖kgTransformSkew ha0.le ha1 1 1 (y (Real.pi / 2)) -
          (y (Real.pi / 2) + X1 (y (Real.pi / 2)))‖ ≤
        kgApproxConstDBC 2 a 1 1 * (2 * K_ψ) ^ 3 * μ ^ (11 / 4 : ℝ) := by
      calc ‖kgTransformSkew ha0.le ha1 1 1 (y (Real.pi / 2)) -
              (y (Real.pi / 2) + X1 (y (Real.pi / 2)))‖
          ≤ kgApproxConstDBC 2 a 1 1 * ‖y (Real.pi / 2)‖ ^ 3 :=
            norm_kgTransformSkew_sub_add_X1_le N hs1 hs2 ha0.le ha1 1 1 hy_ball_t
        _ ≤ kgApproxConstDBC 2 a 1 1 * (2 * (K_ψ * μ)) ^ 3 := by gcongr
        _ = kgApproxConstDBC 2 a 1 1 * (2 * K_ψ) ^ 3 * μ ^ 3 := by ring
        _ ≤ kgApproxConstDBC 2 a 1 1 * (2 * K_ψ) ^ 3 * μ ^ (11 / 4 : ℝ) := by gcongr
    have ht2 : ‖X1 (y (Real.pi / 2)) - X1 (ψa (Real.pi / 2))‖ ≤
        K_X1 * C₁_base * (2 * K_ψ + K_ψa) * μ ^ (11 / 4 : ℝ) := by
      calc ‖X1 (y (Real.pi / 2)) - X1 (ψa (Real.pi / 2))‖
          ≤ K_X1 * ‖y (Real.pi / 2) - ψa (Real.pi / 2)‖ *
              (‖y (Real.pi / 2)‖ + ‖ψa (Real.pi / 2)‖) :=
            norm_hamiltonianVectorField_kgGen1Skew_sub_le hs1 hs2 ha0.le ha1 1 _ _
        _ ≤ K_X1 * (C₁_base * μ ^ 2) * (2 * (K_ψ * μ) + K_ψa * μ) := by gcongr
        _ = K_X1 * C₁_base * (2 * K_ψ + K_ψa) * μ ^ 3 := by ring
        _ ≤ K_X1 * C₁_base * (2 * K_ψ + K_ψa) * μ ^ (11 / 4 : ℝ) := by gcongr
    have ht3 : ‖X1 (ψa (Real.pi / 2)) - X1 z_rot‖ ≤
        K_X1 * C_ψdiff * (2 * K_ψa) * μ ^ (11 / 4 : ℝ) := by
      calc ‖X1 (ψa (Real.pi / 2)) - X1 z_rot‖
          ≤ K_X1 * ‖ψa (Real.pi / 2) - z_rot‖ * (‖ψa (Real.pi / 2)‖ + ‖z_rot‖) :=
            norm_hamiltonianVectorField_kgGen1Skew_sub_le hs1 hs2 ha0.le ha1 1 _ _
        _ ≤ K_X1 * (C_ψdiff * μ ^ (11 / 4 : ℝ)) * (K_ψa * μ + K_ψa * μ) := by gcongr
        _ = K_X1 * C_ψdiff * (2 * K_ψa) * (μ ^ (11 / 4 : ℝ) * μ) := by ring
        _ = K_X1 * C_ψdiff * (2 * K_ψa) * μ ^ (15 / 4 : ℝ) := by rw [hpow15]
        _ ≤ K_X1 * C_ψdiff * (2 * K_ψa) * μ ^ (11 / 4 : ℝ) := by gcongr
    have hsp : (kgTransformSkew ha0.le ha1 1 1 (y (Real.pi / 2)) - y (Real.pi / 2)) - X1 z_rot =
        (kgTransformSkew ha0.le ha1 1 1 (y (Real.pi / 2)) -
          (y (Real.pi / 2) + X1 (y (Real.pi / 2)))) +
        (X1 (y (Real.pi / 2)) - X1 (ψa (Real.pi / 2))) +
        (X1 (ψa (Real.pi / 2)) - X1 z_rot) := by abel
    rw [hsp]
    have h12 := (norm_add_le _ _).trans (add_le_add ht1 ht2)
    have h123 := (norm_add_le _ _).trans (add_le_add h12 ht3)
    exact h123.trans_eq (by dsimp only [C_ET]; ring)
  have hFrom0 : ∀ w : PhaseSpace N 2 0,
      ‖fromRescaledFourier N 2 0 a ha0.le w - w‖ ≤ a * ‖w‖ :=
    norm_fromRescaledFourier_sub_le N ha0.le
  have hFrom_psi : ‖fromRescaledFourier N 2 0 a ha0.le (ψa (Real.pi / 2)) - ψa (Real.pi / 2)‖ ≤
      K_psi4 * μ ^ (11 / 4 : ℝ) := by
    let φ_2 : ℝ → AnalyticCircleSobolev (2 + 2) 0 := fun τ ↦
      AnalyticCircleSobolev.inclusion (by norm_num : (2 : ℝ) + 2 ≤ 2 + 4) le_rfl (φ_sob_ref τ)
    have hinc2_eq : (fun τ ↦ AnalyticCircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 2 + 2)
        le_rfl (φ_2 τ)) = φ_s_ref := funext fun τ ↦ by
      ext k; simp only [φ_2, φ_s_ref, AnalyticCircleSobolev.coeff_inclusion]
    have hφ2_bd : ‖φ_2 (a * μ ^ 2 * (Real.pi / 2))‖ ≤ B_φ :=
      (AnalyticCircleSobolev.norm_inclusion_le (by norm_num) le_rfl _).trans (hBd' _ hτ_t)
    have hbd := norm_fromRescaled_nlsPsiApprox_sub_le_local N hs1 le_rfl ha0.le φ_2 hφ2_bd
    rw [hinc2_eq] at hbd
    exact hbd.trans (mul_le_mul_of_nonneg_left hμ3_le (by positivity))
  have hFrom_Ey : ‖fromRescaledFourier N 2 0 a ha0.le
        ((y (Real.pi / 2) - ψa (Real.pi / 2)) + rot (X1 z₀)) -
        ((y (Real.pi / 2) - ψa (Real.pi / 2)) + rot (X1 z₀))‖ ≤
      a * C_Ey * μ ^ (11 / 4 : ℝ) :=
    (hFrom0 _).trans ((mul_le_mul_of_nonneg_left hEy_bd ha0.le).trans_eq (by ring))
  have hFrom_ET : ‖fromRescaledFourier N 2 0 a ha0.le
        ((kgTransformSkew ha0.le ha1 1 1 (y (Real.pi / 2)) - y (Real.pi / 2)) - X1 z_rot) -
        ((kgTransformSkew ha0.le ha1 1 1 (y (Real.pi / 2)) - y (Real.pi / 2)) - X1 z_rot)‖ ≤
      a * C_ET * μ ^ (11 / 4 : ℝ) :=
    (hFrom0 _).trans ((mul_le_mul_of_nonneg_left hET_bd ha0.le).trans_eq (by ring))
  have hX10_dr : ‖X10 (ψa (Real.pi / 2)) - X10 z_rot‖ ≤
      K_X10 * C_ψdiff * (2 * K_ψa) * μ ^ (11 / 4 : ℝ) := by
    calc ‖X10 (ψa (Real.pi / 2)) - X10 z_rot‖
        ≤ K_X10 * ‖ψa (Real.pi / 2) - z_rot‖ * (‖ψa (Real.pi / 2)‖ + ‖z_rot‖) :=
          norm_hamiltonianVectorField_chi10Skew_sub_le hs1 hs2 1 _ _
      _ ≤ K_X10 * (C_ψdiff * μ ^ (11 / 4 : ℝ)) * (K_ψa * μ + K_ψa * μ) := by gcongr
      _ = K_X10 * C_ψdiff * (2 * K_ψa) * (μ ^ (11 / 4 : ℝ) * μ) := by ring
      _ = K_X10 * C_ψdiff * (2 * K_ψa) * μ ^ (15 / 4 : ℝ) := by rw [hpow15]
      _ ≤ K_X10 * C_ψdiff * (2 * K_ψa) * μ ^ (11 / 4 : ℝ) := by gcongr
  have hz10_scale : μ ^ 2 • dbcZ10 N hs1 a 1 φ₀_0 (Real.pi / 2) = X10 z_rot - rot (X10 z₀) := by
    rw [dbcZ10_def, smul_sub, ← map_smul]
    have h1 : μ ^ 2 • X10 (harmonicFlow N 2 0 (Real.pi / 2) (gridEmbed N hs1 le_rfl φ₀_0)) =
        X10 z_rot := by
      dsimp only [z_rot, z₀, X10]
      rw [map_smul, (isHomogHamClass_chi10Skew N 2 0 1).hamiltonianVectorField_smul]
    have h2 : μ ^ 2 • X10 (gridEmbed N hs1 le_rfl φ₀_0) = X10 z₀ := by
      dsimp only [z₀, X10]
      rw [(isHomogHamClass_chi10Skew N 2 0 1).hamiltonianVectorField_smul]
    rw [h1, h2]
  have hz_diff_id : z (Real.pi / 2) - ψa (Real.pi / 2) -
      μ ^ 2 • dbcZ10 N hs1 a 1 φ₀_0 (Real.pi / 2) -
      ((fromRescaledFourier N 2 0 a ha0.le (X1 z_rot) - X10 z_rot) -
       (fromRescaledFourier N 2 0 a ha0.le (rot (X1 z₀)) - rot (X10 z₀))) =
      ((y (Real.pi / 2) - ψa (Real.pi / 2)) + rot (X1 z₀)) +
      (fromRescaledFourier N 2 0 a ha0.le (ψa (Real.pi / 2)) - ψa (Real.pi / 2)) +
      (fromRescaledFourier N 2 0 a ha0.le
        ((y (Real.pi / 2) - ψa (Real.pi / 2)) + rot (X1 z₀)) -
        ((y (Real.pi / 2) - ψa (Real.pi / 2)) + rot (X1 z₀))) +
      ((kgTransformSkew ha0.le ha1 1 1 (y (Real.pi / 2)) - y (Real.pi / 2)) - X1 z_rot) +
      (fromRescaledFourier N 2 0 a ha0.le
        ((kgTransformSkew ha0.le ha1 1 1 (y (Real.pi / 2)) - y (Real.pi / 2)) - X1 z_rot) -
        ((kgTransformSkew ha0.le ha1 1 1 (y (Real.pi / 2)) - y (Real.pi / 2)) - X1 z_rot)) := by
    rw [hz10_scale]
    dsimp only [z]
    simp only [map_add, map_sub]
    abel
  have hnf_diff_id : μ ^ 3 • dbcZ2NF 1 y z ψa (Real.pi / 2) -
      ((fromRescaledFourier N 2 0 a ha0.le (X1 z_rot) - X10 z_rot) -
       (fromRescaledFourier N 2 0 a ha0.le (rot (X1 z₀)) - rot (X1 z₀))) =
      (fromRescaledFourier N 2 0 a ha0.le (ψa (Real.pi / 2)) - ψa (Real.pi / 2)) +
      (fromRescaledFourier N 2 0 a ha0.le
        ((y (Real.pi / 2) - ψa (Real.pi / 2)) + rot (X1 z₀)) -
        ((y (Real.pi / 2) - ψa (Real.pi / 2)) + rot (X1 z₀))) +
      ((kgTransformSkew ha0.le ha1 1 1 (y (Real.pi / 2)) - y (Real.pi / 2)) - X1 z_rot) +
      (fromRescaledFourier N 2 0 a ha0.le
        ((kgTransformSkew ha0.le ha1 1 1 (y (Real.pi / 2)) - y (Real.pi / 2)) - X1 z_rot) -
        ((kgTransformSkew ha0.le ha1 1 1 (y (Real.pi / 2)) - y (Real.pi / 2)) - X1 z_rot)) -
      (X10 (ψa (Real.pi / 2)) - X10 z_rot) := by
    rw [dbcZ2NF_def, dbcZ1NF_def, smul_smul, mul_inv_cancel₀ hμ3_ne, one_smul,
      smul_smul, mul_inv_cancel₀ hμ2_ne, one_smul]
    dsimp only [z]
    simp only [map_add, map_sub]
    abel
  constructor
  · rw [hz_diff_id]
    have s1 := (norm_add_le _ _).trans (add_le_add hEy_bd hFrom_psi)
    have s2 := (norm_add_le _ _).trans (add_le_add s1 hFrom_Ey)
    have s3 := (norm_add_le _ _).trans (add_le_add s2 hET_bd)
    have s4 := (norm_add_le _ _).trans (add_le_add s3 hFrom_ET)
    have hle : C_Ey + K_psi4 + a * C_Ey + C_ET + a * C_ET ≤ C_rem := by
      have : 0 ≤ K_X10 * C_ψdiff * (2 * K_ψa) := by positivity
      rw [hCrem_eq]; linarith
    exact s4.trans (by
      calc _ = (C_Ey + K_psi4 + a * C_Ey + C_ET + a * C_ET) * μ ^ (11 / 4 : ℝ) := by ring
        _ ≤ C_rem * μ ^ (11 / 4 : ℝ) := mul_le_mul_of_nonneg_right hle (by positivity))
  · rw [hnf_diff_id]
    have s1 := (norm_add_le _ _).trans (add_le_add hFrom_psi hFrom_Ey)
    have s2 := (norm_add_le _ _).trans (add_le_add s1 hET_bd)
    have s3 := (norm_add_le _ _).trans (add_le_add s2 hFrom_ET)
    have s4 := (norm_sub_le _ _).trans (add_le_add s3 hX10_dr)
    have hle : K_psi4 + a * C_Ey + C_ET + a * C_ET + K_X10 * C_ψdiff * (2 * K_ψa) ≤ C_rem := by
      have h0 : 0 ≤ ‖(y (Real.pi / 2) - ψa (Real.pi / 2)) + rot (X1 z₀)‖ := norm_nonneg _
      have h0' : 0 ≤ C_Ey * μ ^ (11 / 4 : ℝ) := h0.trans hEy_bd
      have hC_Ey : 0 ≤ C_Ey := nonneg_of_mul_nonneg_left h0' (by positivity)
      rw [hCrem_eq]; linarith
    exact s4.trans (by
      calc _ = (K_psi4 + a * C_Ey + C_ET + a * C_ET + K_X10 * C_ψdiff * (2 * K_ψa)) *
              μ ^ (11 / 4 : ℝ) := by ring
        _ ≤ C_rem * μ ^ (11 / 4 : ℝ) := mul_le_mul_of_nonneg_right hle (by positivity))

/-- `O(μ^{11/4})` trajectory decomposition at `s = 2`, `a = 1 / 100`, `α = 1`, `β = 1`,
`T = π / 2`, isolating the `O(μ^{5/2})` dispersive normal-form mismatch on the exact `hamTotal`
and `H_nf` trajectories. -/
lemma dbc_s2_trajectory_decomposition :
    let a : ℝ := 1 / 100
    let T : ℝ := Real.pi / 2
    let φ₀ : AnalyticCircleSobolev 2 1 := phiZeroDatumUnit 2 1
    let φ₀_0 : AnalyticCircleSobolev 2 0 := expToSobolevLift 2 2 zero_lt_one φ₀
    ∃ (φ_ref : ℝ → ℝ → ℂ) (φ_sob_ref : ℝ → AnalyticCircleSobolev (2 + 4) 0)
      (μ_star C_rem : ℝ), 0 < μ_star ∧ μ_star ≤ 1 ∧ 0 ≤ C_rem ∧
      IsTwoSidedPeriodicNLS (nlsGamma a 1 1) (a * T) φ_ref ∧
      (∀ x : ℝ, φ_ref 0 x = evalPaper (by norm_num : 1 / 2 < (2 : ℝ)) zero_le_one φ₀ x) ∧
      (∀ τ ∈ Set.Icc (-(a * T)) (a * T), ∀ x : ℝ,
        evalPaper (by norm_num : (1 / 2 : ℝ) < 2 + 4) le_rfl (φ_sob_ref τ) x = φ_ref τ x) ∧
      ∀ N : ℕ, latticeSpacing N ≤ μ_star →
        let μ := latticeSpacing N
        let T_dom := T / μ ^ 2
        let φ_s_ref := fun τ ↦ AnalyticCircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 2 + 4)
          le_rfl (φ_sob_ref τ)
        let z₀ : PhaseSpace N 2 0 := μ • gridEmbed N (by norm_num : 1 / 2 < (2 : ℝ)) le_rfl φ₀_0
        let w₀ : PhaseSpace N 2 0 := toRescaledFourier N 2 0 a (by norm_num) z₀
        let y₀ : PhaseSpace N 2 0 :=
          kgTransformSkewInv (a := a) (by norm_num) (by norm_num) 1 1 w₀
        let H_nf : PhaseSpace N 2 0 → ℝ := fun w ↦
          hamH0Rescaled N 2 0 a (by norm_num) w +
            kgNormalFormSkew (a := a) (by norm_num) (by norm_num) 1 1 w +
            kgRemainderSkew (a := a) (by norm_num) (by norm_num) 1 1 w
        have hH_nf : ContDiff ℝ 2 H_nf :=
          let hle : (∞ : WithTop ℕ∞) ≤ ⊤ := le_top
          ((((contDiff_hamH0Rescaled N 2 0 a (by norm_num)).of_le hle).add
            ((isHomogHamClass_kgNormalFormSkew (a := a) (by norm_num) (by norm_num) 1
              1).contDiff.of_le hle)).add
            (contDiff_kgRemainderSkew (a := a) (by norm_num) (by norm_num) 1 1
              (theorem_3_1_dbc N (a := a) (s₁ := 0) (by norm_num : 1 / 2 < (2 : ℝ))
                (by norm_num : (2 : ℝ) < 5 / 2) (by norm_num) (by norm_num) le_rfl
                (by norm_num : 1 / 2 < (2 : ℝ) - 0) 1 1).2.2.2.1)).of_le (by norm_num)
        let y : ℝ → PhaseSpace N 2 0 := fun t ↦
          cutoffHamFlow (phaseSymplecticForm N 2 0) hH_nf (kgRadiusDBC_pos 2 a 1 1) t y₀
        let z : ℝ → PhaseSpace N 2 0 := fun t ↦
          fromRescaledFourier N 2 0 a (by norm_num)
            (kgTransformSkew (a := a) (by norm_num) (by norm_num) 1 1 (y t))
        let ψa : ℝ → PhaseSpace N 2 0 :=
          nlsPsiApprox N (by norm_num : 1 / 2 < (2 : ℝ)) le_rfl a φ_s_ref
        let X1 : PhaseSpace N 2 0 → PhaseSpace N 2 0 :=
          (phaseSymplecticForm N 2 0).hamiltonianVectorField
            (kgGen1Skew (N := N) (s := 2) (σ := 0)
              (by norm_num : (0 : ℝ) ≤ a) (by norm_num : a < 1 / 3) 1)
        let X10 : PhaseSpace N 2 0 → PhaseSpace N 2 0 :=
          (phaseSymplecticForm N 2 0).hamiltonianVectorField (chi10Skew 1)
        let rot : PhaseSpace N 2 0 → PhaseSpace N 2 0 :=
          phaseRotation N 2 0 (fun k ↦ modeFreq N a k.1) (Real.pi / 2)
        let z_rot : PhaseSpace N 2 0 := harmonicFlow N 2 0 (Real.pi / 2) z₀
        (z 0 = z₀ ∧
          (∀ t ∈ Set.Icc (-T_dom) T_dom,
            IsSkewSymmetric (z t) ∧
            HasDerivAt z ((phaseSymplecticForm N 2 0).hamiltonianVectorField
              (hamTotal a 1 1) (z t)) t) ∧
          ‖z (Real.pi / 2) - ψa (Real.pi / 2) -
            μ ^ 2 • dbcZ10 N (by norm_num : 1 / 2 < (2 : ℝ)) a 1 φ₀_0 (Real.pi / 2) -
            ((fromRescaledFourier N 2 0 a (by norm_num) (X1 z_rot) - X10 z_rot) -
             (fromRescaledFourier N 2 0 a (by norm_num) (rot (X1 z₀)) - rot (X10 z₀)))‖ ≤
            C_rem * μ ^ (11 / 4 : ℝ) ∧
          ‖μ ^ 3 • dbcZ2NF 1 y z ψa (Real.pi / 2) -
            ((fromRescaledFourier N 2 0 a (by norm_num) (X1 z_rot) - X10 z_rot) -
             (fromRescaledFourier N 2 0 a (by norm_num) (rot (X1 z₀)) - rot (X1 z₀)))‖ ≤
            C_rem * μ ^ (11 / 4 : ℝ)) := by
  intro a T φ₀ φ₀_0
  have hs1 : 1 / 2 < (2 : ℝ) := by norm_num
  have hs2 : (2 : ℝ) < 5 / 2 := by norm_num
  have ha0 : (0 : ℝ) < a := by dsimp [a]; norm_num
  have ha1 : a < 1 / 3 := by dsimp [a]; norm_num
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hσ : (0 : ℝ) < 1 := zero_lt_one
  have hφ₀_norm : ‖φ₀‖ ≤ 1 := (norm_phiZeroDatumUnit 2 1).le
  have hodd : IsOddAnalytic φ₀ := isOddAnalytic_phiZeroDatumUnit 2 1
  obtain ⟨φ_ref, φ_sob_ref, hPDE, hφ0_eval, _, hCont, hInit, hDer, hEval, hBd, hOdd_sob⟩ :=
    exists_twoSidedPeriodicNLS_sobolev (r := (2 : ℝ) + 4) (s := 2) (σ := 1)
      (γ := nlsGamma a 1 1) (T₀ := a * T) hs1 hσ (by norm_num) (mul_nonneg ha0.le hT) φ₀
  set B_φ : ℝ := nlsSobolevBound ((2 : ℝ) + 4) 2 1 (nlsGamma a 1 1) (a * T) 1
  have hB_nn : 0 ≤ B_φ := nlsSobolevBound_nonneg _ _ _ _ _ _
  have hBd' : ∀ τ ∈ Set.Icc (-(a * T)) (a * T), ‖φ_sob_ref τ‖ ≤ B_φ := fun τ hτ ↦
    (hBd τ hτ).trans (nlsSobolevBound_mono_norm ((2 : ℝ) + 4) 2 1 (nlsGamma a 1 1) (a * T) hφ₀_norm)
  have hDer' := hasDerivAt_inclusion_add_two (by linarith : 1 / 2 < (2 : ℝ) + 4) le_rfl
    φ_sob_ref hDer
  obtain ⟨hμ_pos, hC1_nn, hMain⟩ := lemma_4_1_dbc_of_curve hs1 hs2 ha0 ha1 hT hB_nn φ_sob_ref
    hCont (fun τ hτ ↦ (hOdd_sob hodd τ hτ).1) hDer' hBd'
  set μ_star : ℝ := dbcLemma41MuStar 2 a 1 1 T B_φ
  have hμ_le1 : μ_star ≤ 1 := dbcLemma41MuStar_le_one 2 a 1 1 T B_φ
  set K_ψa : ℝ := Real.sqrt 2 * restrictConst 2 * B_φ
  set K_ψ : ℝ := K_ψa + 1
  set C₁_base : ℝ := dbcLemma41Const 2 a 1 1 T B_φ
  set S_w : ℝ := Real.sqrt (Real.sqrt (1 + 4 * a)) * K_ψa
  set K_X1 : ℝ := homologicalConst a * (cubicDBCHamConst 2 * |(1 : ℝ)|)
  set K_X10 : ℝ := (Real.pi / 2) * (cubicDBCHamConst 2 * |(1 : ℝ)|)
  set K_psi4 : ℝ := a * (Real.sqrt 2 * restrictConst (2 + 2) * B_φ)
  set D_φ : ℝ := (1 / 2 : ℝ) * B_φ +
    |nlsGamma a 1 1| * ((2 * Real.pi)⁻¹ * mulAnalyticConst (2 + 4) (2 + 4) ^ 2 * B_φ ^ 3)
  set C_ψdiff : ℝ := Real.sqrt 2 * restrictConst 2 * a * D_φ * T
  set C_int : ℝ :=
    12 * kgNFConstDBC 2 a 1 1 * K_ψ ^ 2 * C₁_base +
      16 * kgRemConstDBC 2 a 1 1 * K_ψ ^ 4 +
      nlsDispersionConst 2 a * B_φ +
      quarticRemDBCConst 2 0 a 1 1 * K_ψa ^ 3
  set C_y0 : ℝ :=
    kgApproxConstDBC 2 a 1 1 * (2 * K_ψ) ^ 3 +
      K_X1 * (4 * kgShiftConstDBC 2 a 1 1 * K_ψ ^ 2) * (2 * K_ψ + S_w) +
      K_X1 * K_psi4 * (S_w + K_ψa) +
      K_psi4
  set C_Ey : ℝ := C_y0 + C_int * T
  set C_ET : ℝ :=
    kgApproxConstDBC 2 a 1 1 * (2 * K_ψ) ^ 3 +
      K_X1 * C₁_base * (2 * K_ψ + K_ψa) +
      K_X1 * C_ψdiff * (2 * K_ψa)
  set C_rem : ℝ :=
    C_Ey + K_psi4 + a * C_Ey + C_ET + a * C_ET + K_X10 * C_ψdiff * (2 * K_ψa)
  have hrc2 := (restrictConst_pos hs1).le
  have hrc4 := (restrictConst_pos (by norm_num : 1 / 2 < (2 : ℝ) + 2)).le
  have hmul := (mulAnalyticConst_pos (2 + 4) (by norm_num : 1 / 2 < (2 + 4 : ℝ))).le
  have hcc := (cubicDBCHamConst_pos hs1).le
  have hqc := (quarticHamConst_pos hs1).le
  have hhc := (homologicalConst_pos ha0.le ha1).le
  have hShift := kgShiftConstDBC_nonneg hs1 ha0.le ha1 1 1
  have hKap := kgApproxConstDBC_nonneg hs1 ha0.le ha1 1 1
  have hNF_nn : 0 ≤ kgNFConstDBC 2 a 1 1 := by
    rw [kgNFConstDBC_def, birkhoffNormalFormConst_def]; positivity
  have hRem_nn : 0 ≤ kgRemConstDBC 2 a 1 1 := by
    rw [kgRemConstDBC_def]; dsimp only; positivity
  have hDisp_nn : 0 ≤ nlsDispersionConst 2 a := nlsDispersionConst_nonneg hs1 ha0.le
  have hQzr_nn : 0 ≤ quarticRemDBCConst 2 0 a 1 1 :=
    quarticRemDBCConst_nonneg (by norm_num) hs1 ha0.le ha1 1 1
  have hCrem_nn : 0 ≤ C_rem := by
    dsimp only [C_rem, C_Ey, C_ET, C_y0, C_int, C_ψdiff, D_φ, K_psi4, K_X1, K_X10, S_w, K_ψ, K_ψa]
    positivity
  refine ⟨φ_ref, φ_sob_ref, μ_star, C_rem, hμ_pos, hμ_le1, hCrem_nn, hPDE, hφ0_eval, hEval,
    fun N hN ↦ ?_⟩
  intro μ T_dom φ_s_ref z₀ w₀ y₀ H_nf hH_nf y z ψa X1 X10 rot z_rot
  have hμ_posN : 0 < μ := latticeSpacing_pos N
  have hμ1 : μ ≤ 1 := hN.trans hμ_le1
  have hinc0 : φ_s_ref 0 = φ₀_0 := by
    ext k; simp only [φ_s_ref, φ₀_0, AnalyticCircleSobolev.coeff_inclusion, hInit,
      coeff_expToSobolevLift]
  have hGlobal := (theorem_3_1_dbc N hs1 hs2 ha0.le ha1 le_rfl
    (by norm_num : 1 / 2 < (2 : ℝ) - 0) 1 1).2.2.2.2.2.1
  have hz0_eq : z 0 = z₀ := by
    dsimp only [z, y]
    rw [cutoffHamFlow_zero]
    dsimp only [y₀]
    rw [(hGlobal w₀).2.1]
    dsimp only [w₀]
    rw [← toRescaledFourier_symm, LinearEquiv.symm_apply_apply]
  have hPhi_cd : ContDiff ℝ ∞ (fun w : PhaseSpace N 2 0 ↦
      fromRescaledFourier N 2 0 a ha0.le (kgTransformSkew ha0.le ha1 1 1 w)) :=
    contDiff_fromRescaledFourier_comp ha0.le (theorem_3_1_dbc N hs1 hs2 ha0.le ha1 le_rfl
      (by norm_num : 1 / 2 < (2 : ℝ) - 0) 1 1).2.2.2.1
  have hm_fn : ∀ t ∈ Set.Icc (-T_dom) T_dom,
      y 0 = y₀ ∧ ‖y t‖ ≤ 2 * (K_ψ * μ) ∧ y t ∈ Metric.ball 0 (kgRadiusDBC 2 a 1 1) ∧
      IsSkewSymmetric (y t) ∧
      HasDerivAt y ((phaseSymplecticForm N 2 0).hamiltonianVectorField H_nf (y t)) t ∧
      ‖y t - ψa t‖ ≤ C₁_base * μ ^ 2 ∧
      y t - ψa t =
        phaseRotation N 2 0 (fun k ↦ modeFreq N a k.1) t (y₀ - ψa 0) +
          phaseRotation N 2 0 (fun k ↦ modeFreq N a k.1) t
            (∫ s' in (0 : ℝ)..t,
              phaseRotation N 2 0 (fun k ↦ modeFreq N a k.1) (-s')
                ((phaseSymplecticForm N 2 0).hamiltonianVectorField
                    (kgNormalFormSkew ha0.le ha1 1 1) (y s') -
                  (phaseSymplecticForm N 2 0).hamiltonianVectorField
                    (kgNormalFormSkew ha0.le ha1 1 1) (ψa s') +
                  (phaseSymplecticForm N 2 0).hamiltonianVectorField
                    (kgRemainderSkew ha0.le ha1 1 1) (y s') +
                  nlsDispErr N hs1 le_rfl ha0.le φ_sob_ref s' +
                  (phaseSymplecticForm N 2 0).hamiltonianVectorField
                    (hamZrSkew ha0.le ha1 1 1) (ψa s'))) := by
    have hm0 := hMain N hN
    dsimp only at hm0
    have hinc0' : AnalyticCircleSobolev.inclusion (by linarith : (2 : ℝ) ≤ (2 : ℝ) + 4) le_rfl
        (φ_sob_ref 0) = φ₀_0 := hinc0
    simp only [hinc0'] at hm0
    exact hm0
  have hode : ∀ t ∈ Set.Icc (-T_dom) T_dom,
      IsSkewSymmetric (z t) ∧
      HasDerivAt z ((phaseSymplecticForm N 2 0).hamiltonianVectorField
        (hamTotal a 1 1) (z t)) t := fun t ht ↦ by
    obtain ⟨-, _, _, hysk, hyder, _, -⟩ := hm_fn t ht
    have hzsk : IsSkewSymmetric (z t) :=
      (isSkewSymmetric_fromRescaledFourier_iff ha0.le _).2 ((hGlobal (y t)).2.2.1 hysk)
    have hzder : HasDerivAt z ((phaseSymplecticForm N 2 0).hamiltonianVectorField
        (hamTotal a 1 1) (z t)) t := by
      have hcomp := ((hPhi_cd.differentiable (by simp) (y t)).hasFDerivAt).comp_hasDerivAt t hyder
      exact hcomp.congr_deriv ((hGlobal (y t)).2.2.2.2.2 hysk).2.2
    exact ⟨hzsk, hzder⟩
  have htb : |Real.pi / 2| ≤ T / μ ^ (1 / 4 : ℝ) := by
    rw [abs_of_nonneg (by positivity)]
    exact le_div_self (by positivity) (Real.rpow_pos_of_pos hμ_posN _)
      (Real.rpow_le_one hμ_posN.le hμ1 (by norm_num))
  have hy_cont : ContinuousOn y (Set.Icc (-T_dom) T_dom) := fun s' hs' ↦
    (hm_fn s' hs').2.2.2.2.1.continuousAt.continuousWithinAt
  obtain ⟨hpi2_dom, hint_bd⟩ := norm_duhamel_integral_le_shortTime hs1 hs2 ha0 ha1 hT hB_nn
    (by norm_num : 0 < (1 / 4 : ℝ)) (by norm_num : (1 / 4 : ℝ) < 1) hμ1
    φ_sob_ref hCont hBd' y ψa (by dsimp [ψa, φ_s_ref]) hy_cont
    (fun s' hs' ↦ (hm_fn s' hs').2.2.1) (fun s' hs' ↦ (hm_fn s' hs').2.1)
    (fun s' hs' ↦ (hm_fn s' hs').2.2.2.2.2.1) htb
  have h0_dom : (0 : ℝ) ∈ Set.Icc (-T_dom) T_dom :=
    ⟨neg_nonpos.2 (div_nonneg hT (sq_nonneg _)), div_nonneg hT (sq_nonneg _)⟩
  obtain ⟨hy0_val, hy_norm_0, hy_ball_0, -, -, -, -⟩ := hm_fn 0 h0_dom
  obtain ⟨-, hy_norm_t, hy_ball_t, -, -, hyerr_t, hduh_t⟩ := hm_fn (Real.pi / 2) hpi2_dom
  have hy0_bd : ‖y₀‖ ≤ 2 * (K_ψ * μ) := by rw [← hy0_val]; exact hy_norm_0
  have hy0_ball : y₀ ∈ Metric.ball 0 (kgRadiusDBC 2 a 1 1) := by rw [← hy0_val]; exact hy_ball_0
  have hτ_t : a * μ ^ 2 * (Real.pi / 2) ∈ Set.Icc (-(a * T)) (a * T) :=
    scaled_time_mem_Icc ha0 hμ_posN
      (show Real.pi / 2 ∈ Set.Icc (-((a * T) / (a * μ ^ 2))) ((a * T) / (a * μ ^ 2)) by
        convert hpi2_dom using 2 <;> rw [mul_div_mul_left _ _ ha0.ne'])
  obtain ⟨hz_err, hnf_err⟩ := dbc_s2_trajectory_decomposition_step N ha0 ha1 rfl hB_nn hμ1
    φ_sob_ref φ₀_0 hCont hinc0 hDer' hBd' hτ_t y hy0_bd hy0_ball hy_norm_t hy_ball_t
    hyerr_t hduh_t hint_bd rfl
  exact ⟨hz0_eq, hode, hz_err, hnf_err⟩

end Papers.arxiv_0802_2211

end
