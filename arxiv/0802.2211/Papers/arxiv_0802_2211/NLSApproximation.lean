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

public import Papers.arxiv_0802_2211.NLSLemma41
public import Papers.arxiv_0802_2211.NLSLemma41DBC

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Total-System NLS Approximation and Lemma 4.2 (`\label{psi1}`)

This module derives the total Klein–Gordon approximation bounds from the normal-form tracking
results of `NLSLemma41.lean` (periodic) and `NLSLemma41DBC.lean` (Dirichlet) under standard
Lean axioms:

1. **First-order total-system bounds (`z = μ z^a + μ² z₁`)**:
   `norm_fromRescaledFourier_kgTransformPBC_sub_nlsPsiApprox_le` and
   `norm_fromRescaledFourier_kgTransformSkew_sub_nlsPsiApprox_le` convert `O(μ²)` normal-form
   tracking into `O(μ²)` total-system bounds across `1 / 2 < s` (PBC) and `1 / 2 < s < 5 / 2`
   (DBC) by lifting `ψ^a` by `2` Sobolev indices for `fromRescaledFourier ψ^a - ψ^a = O(μ³)`.
2. **Lemma 4.2 (`\label{psi1}`, second-order expansion `z = μ z^a + μ² z₁ + μ³ z₂`)**:
   `lemma_4_2_dbc_of_curve_cast` and `lemma_4_2_dbc_low_of_curve` establish uniform bounds on
   `dbcZ1NF` (`(ψ₁ + X_{χ₁₀}(ψ^a)) / μ²`) in `PhaseSpace N s 0` across `1 / 2 < s < 5 / 2`, and on
   `dbcZ2NF` both in `PhaseSpace N (s - s₁) 0` (including `s₁ = 1` for `3 / 2 < s < 5 / 2`) and
   losslessly in `PhaseSpace N s 0` for `1 / 2 < s < 3 / 2`.

## Source correspondence & notes

* Lemma `4.2` (`\label{psi1}`, `(4.12)` `\label{psi1psi2}`) of `arXiv:0802.2211v1`, using the
  `1 / √2` complex scaling and repaired `χ₁₀` signs verified in `KleinGordonExplicitChi1.lean`.
* Because Lemma `3.7` (`(3.67)`) and Corollary `3.5` (`theorem_3_1_dbc`) require target index
  `< 5 / 2`, the lossless `z₂` bound holds on `1 / 2 < s < 3 / 2` (or in `H^{s - 1, 0}` for
  `3 / 2 < s < 5 / 2`).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped Real NNReal RealInnerProductSpace ContDiff

namespace Papers.arxiv_0802_2211

section TotalSystemError

private lemma norm_fromRescaled_nlsPsiApprox_sub_le (N : ℕ) {s σ' a B_φ : ℝ}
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

/-- Converts periodic normal-form `O(μ²)` tracking `‖y - ψa‖ ≤ C₁ μ²` into total Klein–Gordon
`O(μ²)` tracking `‖fromRescaledFourier (kgTransformPBC y) - ψa‖ ≤ C₂ μ²` for `1 / 2 < s`,
`0 ≤ σ'`. -/
theorem norm_fromRescaledFourier_kgTransformPBC_sub_nlsPsiApprox_le {N : ℕ}
    {s σ' a α β C_ψ C_1 B_φ : ℝ} (hs : 1 / 2 < s) (hσ' : 0 ≤ σ') (ha0 : 0 ≤ a)
    (ha1 : a < 1 / 3) (hμ1 : latticeSpacing N ≤ 1)
    (φ_2 : ℝ → AnalyticCircleSobolev (s + 2) σ') {t : ℝ}
    (hbd : ‖φ_2 (a * latticeSpacing N ^ 2 * t)‖ ≤ B_φ) {y_t : PhaseSpace N s σ'}
    (hy_ball : y_t ∈ Metric.ball (0 : PhaseSpace N s σ') (kgRadiusPBC s a α β))
    (hy_norm : ‖y_t‖ ≤ 2 * (C_ψ * latticeSpacing N))
    (herr : ‖y_t - nlsPsiApprox N hs hσ' a
        (fun τ ↦ AnalyticCircleSobolev.inclusion (by linarith : s ≤ s + 2) le_rfl (φ_2 τ)) t‖ ≤
      C_1 * latticeSpacing N ^ 2) :
    ‖fromRescaledFourier N s σ' a ha0 (kgTransformPBC ha0 ha1 α β y_t) -
        nlsPsiApprox N hs hσ' a
          (fun τ ↦ AnalyticCircleSobolev.inclusion (by linarith : s ≤ s + 2) le_rfl (φ_2 τ)) t‖ ≤
      (Real.sqrt (Real.sqrt (1 + 4 * a)) *
          (kgShiftConstPBC s a α β * (2 * C_ψ) ^ 2 + C_1) +
        a * (Real.sqrt 2 * restrictConst (s + 2) * B_φ)) * latticeSpacing N ^ 2 := by
  set μ := latticeSpacing N
  set ψa_t := nlsPsiApprox N hs hσ' a
    (fun τ ↦ AnalyticCircleSobolev.inclusion (by linarith : s ≤ s + 2) le_rfl (φ_2 τ)) t
  have hμ_nn : 0 ≤ μ := (latticeSpacing_pos N).le
  have hsplit : fromRescaledFourier N s σ' a ha0 (kgTransformPBC ha0 ha1 α β y_t) - ψa_t =
      fromRescaledFourier N s σ' a ha0 (kgTransformPBC ha0 ha1 α β y_t - y_t) +
        fromRescaledFourier N s σ' a ha0 (y_t - ψa_t) +
        (fromRescaledFourier N s σ' a ha0 ψa_t - ψa_t) := by
    simp only [map_sub]; abel
  have hT_shift := (theorem_3_1_pbc N hs hσ' ha0 ha1 le_rfl (by linarith : 1 / 2 < s - 0)
    (by norm_num) α β).2.2.2.2.2.2 y_t hy_ball |>.2.2.1
  have hshift_neg : ‖kgTransformPBC ha0 ha1 α β y_t - y_t‖ ≤
      kgShiftConstPBC s a α β * (2 * C_ψ) ^ 2 * μ ^ 2 := by
    rw [norm_sub_rev]
    have hKc : 0 ≤ kgShiftConstPBC s a α β := by
      have := (homologicalConst_pos ha0 ha1).le
      have := (cubicPBCHamConst_pos hs).le
      rw [kgShiftConstPBC_def]; positivity
    calc ‖y_t - kgTransformPBC ha0 ha1 α β y_t‖
        ≤ kgShiftConstPBC s a α β * ‖y_t‖ ^ 2 := hT_shift
      _ ≤ kgShiftConstPBC s a α β * (2 * (C_ψ * μ)) ^ 2 := by gcongr
      _ = kgShiftConstPBC s a α β * (2 * C_ψ) ^ 2 * μ ^ 2 := by ring
  have h1 : ‖fromRescaledFourier N s σ' a ha0 (kgTransformPBC ha0 ha1 α β y_t - y_t)‖ ≤
      Real.sqrt (Real.sqrt (1 + 4 * a)) * (kgShiftConstPBC s a α β * (2 * C_ψ) ^ 2) * μ ^ 2 := by
    calc _ ≤ Real.sqrt (Real.sqrt (1 + 4 * a)) * ‖kgTransformPBC ha0 ha1 α β y_t - y_t‖ :=
            norm_fromRescaledFourier_le N s σ' ha0 _
      _ ≤ Real.sqrt (Real.sqrt (1 + 4 * a)) *
            (kgShiftConstPBC s a α β * (2 * C_ψ) ^ 2 * μ ^ 2) := by gcongr
      _ = _ := by ring
  have h2 : ‖fromRescaledFourier N s σ' a ha0 (y_t - ψa_t)‖ ≤
      Real.sqrt (Real.sqrt (1 + 4 * a)) * C_1 * μ ^ 2 := by
    calc _ ≤ Real.sqrt (Real.sqrt (1 + 4 * a)) * ‖y_t - ψa_t‖ :=
            norm_fromRescaledFourier_le N s σ' ha0 _
      _ ≤ Real.sqrt (Real.sqrt (1 + 4 * a)) * (C_1 * μ ^ 2) := by gcongr
      _ = _ := by ring
  have h3_raw := norm_fromRescaled_nlsPsiApprox_sub_le N hs hσ' ha0 φ_2 hbd
  have hB_nn : 0 ≤ B_φ := (norm_nonneg _).trans hbd
  have hrc : 0 ≤ restrictConst (s + 2) := (restrictConst_pos (by linarith : 1 / 2 < s + 2)).le
  have h3 : ‖fromRescaledFourier N s σ' a ha0 ψa_t - ψa_t‖ ≤
      a * (Real.sqrt 2 * restrictConst (s + 2) * B_φ) * μ ^ 2 := by
    have hμ32 : μ ^ 3 ≤ μ ^ 2 := by
      calc μ ^ 3 = μ ^ 2 * μ := by ring
        _ ≤ μ ^ 2 * 1 := by gcongr
        _ = μ ^ 2 := mul_one _
    exact h3_raw.trans (mul_le_mul_of_nonneg_left hμ32 (by positivity))
  rw [hsplit]
  have h12 := (norm_add_le _ _).trans (add_le_add h1 h2)
  exact (norm_add_le _ _).trans ((add_le_add h12 h3).trans_eq (by ring))

/-- Converts DBC normal-form `O(μ²)` tracking `‖y - ψa‖ ≤ C₁ μ²` into total Klein–Gordon
`O(μ²)` tracking `‖fromRescaledFourier (kgTransformSkew y) - ψa‖ ≤ C₂ μ²` across the full
Sobolev range `1 / 2 < s < 5 / 2`. -/
theorem norm_fromRescaledFourier_kgTransformSkew_sub_nlsPsiApprox_le {N : ℕ}
    {s a α β C_ψ C_1 B_φ : ℝ} (hs1 : 1 / 2 < s) (hs2 : s < 5 / 2) (ha0 : 0 ≤ a)
    (ha1 : a < 1 / 3) (hμ1 : latticeSpacing N ≤ 1)
    (φ_2 : ℝ → AnalyticCircleSobolev (s + 2) 0) {t : ℝ}
    (hbd : ‖φ_2 (a * latticeSpacing N ^ 2 * t)‖ ≤ B_φ) {y_t : PhaseSpace N s 0}
    (hy_ball : y_t ∈ Metric.ball (0 : PhaseSpace N s 0) (kgRadiusDBC s a α β))
    (hy_norm : ‖y_t‖ ≤ 2 * (C_ψ * latticeSpacing N))
    (herr : ‖y_t - nlsPsiApprox N hs1 le_rfl a
        (fun τ ↦ AnalyticCircleSobolev.inclusion (by linarith : s ≤ s + 2) le_rfl (φ_2 τ)) t‖ ≤
      C_1 * latticeSpacing N ^ 2) :
    ‖fromRescaledFourier N s 0 a ha0 (kgTransformSkew ha0 ha1 α β y_t) -
        nlsPsiApprox N hs1 le_rfl a
          (fun τ ↦ AnalyticCircleSobolev.inclusion (by linarith : s ≤ s + 2) le_rfl (φ_2 τ)) t‖ ≤
      (Real.sqrt (Real.sqrt (1 + 4 * a)) *
          (kgShiftConstDBC s a α β * (2 * C_ψ) ^ 2 + C_1) +
        a * (Real.sqrt 2 * restrictConst (s + 2) * B_φ)) * latticeSpacing N ^ 2 := by
  set μ := latticeSpacing N
  set ψa_t := nlsPsiApprox N hs1 le_rfl a
    (fun τ ↦ AnalyticCircleSobolev.inclusion (by linarith : s ≤ s + 2) le_rfl (φ_2 τ)) t
  have hμ_nn : 0 ≤ μ := (latticeSpacing_pos N).le
  have hsplit : fromRescaledFourier N s 0 a ha0 (kgTransformSkew ha0 ha1 α β y_t) - ψa_t =
      fromRescaledFourier N s 0 a ha0 (kgTransformSkew ha0 ha1 α β y_t - y_t) +
        fromRescaledFourier N s 0 a ha0 (y_t - ψa_t) +
        (fromRescaledFourier N s 0 a ha0 ψa_t - ψa_t) := by
    simp only [map_sub]; abel
  have hT_shift := (theorem_3_1_dbc N hs1 hs2 ha0 ha1 le_rfl (by linarith : 1 / 2 < s - 0) α
    β).2.2.2.2.2.2 y_t hy_ball |>.2.2.1
  have hshift_neg : ‖kgTransformSkew ha0 ha1 α β y_t - y_t‖ ≤
      kgShiftConstDBC s a α β * (2 * C_ψ) ^ 2 * μ ^ 2 := by
    rw [norm_sub_rev]
    have hKc : 0 ≤ kgShiftConstDBC s a α β := by
      have := (homologicalConst_pos ha0 ha1).le
      have := (cubicDBCHamConst_pos hs1).le
      rw [kgShiftConstDBC_def]; positivity
    calc ‖y_t - kgTransformSkew ha0 ha1 α β y_t‖
        ≤ kgShiftConstDBC s a α β * ‖y_t‖ ^ 2 := hT_shift
      _ ≤ kgShiftConstDBC s a α β * (2 * (C_ψ * μ)) ^ 2 := by gcongr
      _ = kgShiftConstDBC s a α β * (2 * C_ψ) ^ 2 * μ ^ 2 := by ring
  have h1 : ‖fromRescaledFourier N s 0 a ha0 (kgTransformSkew ha0 ha1 α β y_t - y_t)‖ ≤
      Real.sqrt (Real.sqrt (1 + 4 * a)) * (kgShiftConstDBC s a α β * (2 * C_ψ) ^ 2) * μ ^ 2 := by
    calc _ ≤ Real.sqrt (Real.sqrt (1 + 4 * a)) * ‖kgTransformSkew ha0 ha1 α β y_t - y_t‖ :=
            norm_fromRescaledFourier_le N s 0 ha0 _
      _ ≤ Real.sqrt (Real.sqrt (1 + 4 * a)) *
            (kgShiftConstDBC s a α β * (2 * C_ψ) ^ 2 * μ ^ 2) := by gcongr
      _ = _ := by ring
  have h2 : ‖fromRescaledFourier N s 0 a ha0 (y_t - ψa_t)‖ ≤
      Real.sqrt (Real.sqrt (1 + 4 * a)) * C_1 * μ ^ 2 := by
    calc _ ≤ Real.sqrt (Real.sqrt (1 + 4 * a)) * ‖y_t - ψa_t‖ :=
            norm_fromRescaledFourier_le N s 0 ha0 _
      _ ≤ Real.sqrt (Real.sqrt (1 + 4 * a)) * (C_1 * μ ^ 2) := by gcongr
      _ = _ := by ring
  have h3_raw := norm_fromRescaled_nlsPsiApprox_sub_le N hs1 le_rfl ha0 φ_2 hbd
  have hB_nn : 0 ≤ B_φ := (norm_nonneg _).trans hbd
  have hrc : 0 ≤ restrictConst (s + 2) := (restrictConst_pos (by linarith : 1 / 2 < s + 2)).le
  have h3 : ‖fromRescaledFourier N s 0 a ha0 ψa_t - ψa_t‖ ≤
      a * (Real.sqrt 2 * restrictConst (s + 2) * B_φ) * μ ^ 2 := by
    have hμ32 : μ ^ 3 ≤ μ ^ 2 := by
      calc μ ^ 3 = μ ^ 2 * μ := by ring
        _ ≤ μ ^ 2 * 1 := by gcongr
        _ = μ ^ 2 := mul_one _
    exact h3_raw.trans (mul_le_mul_of_nonneg_left hμ32 (by positivity))
  rw [hsplit]
  have h12 := (norm_add_le _ _).trans (add_le_add h1 h2)
  exact (norm_add_le _ _).trans ((add_le_add h12 h3).trans_eq (by ring))

end TotalSystemError

section Lemma42AndChi10Lip

/-- Global quadratic Lipschitz bound on `X_{χ₁₀^{skew}}` in `PhaseSpace N r 0` for
`1 / 2 < r < 5 / 2`:
`‖X_{χ₁₀^{skew}}(u) - X_{χ₁₀^{skew}}(v)‖ ≤ (π/2) G₁^{DBC}(r) |α| ‖u - v‖ (‖u‖ + ‖v‖)`. -/
theorem norm_hamiltonianVectorField_chi10Skew_sub_le {N : ℕ} {r : ℝ} (hr1 : 1 / 2 < r)
    (hr2 : r < 5 / 2) (α : ℝ) (u v : PhaseSpace N r 0) :
    ‖(phaseSymplecticForm N r 0).hamiltonianVectorField (chi10Skew α) u -
        (phaseSymplecticForm N r 0).hamiltonianVectorField (chi10Skew α) v‖ ≤
      (Real.pi / 2) * (cubicDBCHamConst r * |α|) * ‖u - v‖ * (‖u‖ + ‖v‖) := by
  let hH : IsHomogHamClass N r 0 1 (chi10Skew α) := isHomogHamClass_chi10Skew N r 0 α
  obtain ⟨M, ⟨hMsymm, hM⟩, -⟩ := hH.existsUnique_symmVecField
  let K : ℝ := (Real.pi / 2) * (cubicDBCHamConst r * |α|)
  have hdiag : ∀ w : PhaseSpace N r 0, ‖M (fun _ ↦ w)‖ ≤ K * ‖w‖ ^ 2 := fun w ↦ by
    rw [← hM w]
    have hb := hH.norm_hamiltonianVectorField_le w
    have hK := hamVecNorm_chi10Skew_le N hr1 hr2 α
    refine hb.trans ?_
    simpa only [show (1 + 1 : ℕ) = 2 from rfl] using
      mul_le_mul_of_nonneg_right hK (sq_nonneg _)
  have hdiff : (phaseSymplecticForm N r 0).hamiltonianVectorField (chi10Skew α) u -
      (phaseSymplecticForm N r 0).hamiltonianVectorField (chi10Skew α) v =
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
    have := (cubicDBCHamConst_pos hr1).le; dsimp only [K]; positivity
  exact hop.trans (mul_le_mul_of_nonneg_left (norm_add_le u v) (mul_nonneg hK0 (norm_nonneg _)))

/-- First-order normal-form + `χ₁₀` correction `z₁ = μ⁻² (y - ψ^a + X_{χ₁₀^{skew}}(ψ^a))`
from `(4.13)` (`\label{psi1psi2}`). -/
@[expose] def dbcZ1NF {N : ℕ} {s : ℝ} (α : ℝ) (y ψa : ℝ → PhaseSpace N s 0) (t : ℝ) :
    PhaseSpace N s 0 :=
  ((latticeSpacing N ^ 2)⁻¹) • (y t - ψa t +
    (phaseSymplecticForm N s 0).hamiltonianVectorField (chi10Skew α) (ψa t))

theorem dbcZ1NF_def {N : ℕ} {s : ℝ} (α : ℝ) (y ψa : ℝ → PhaseSpace N s 0) (t : ℝ) :
    dbcZ1NF α y ψa t = ((latticeSpacing N ^ 2)⁻¹) • (y t - ψa t +
      (phaseSymplecticForm N s 0).hamiltonianVectorField (chi10Skew α) (ψa t)) := rfl

/-- Second-order residual `z₂ = μ⁻³ (z - ψ^a - μ² z₁)` from `(4.14)` (`\label{psi1psi2}`). -/
@[expose] def dbcZ2NF {N : ℕ} {s : ℝ} (α : ℝ) (y z ψa : ℝ → PhaseSpace N s 0) (t : ℝ) :
    PhaseSpace N s 0 :=
  ((latticeSpacing N ^ 3)⁻¹) • (z t - ψa t - (latticeSpacing N ^ 2) • dbcZ1NF α y ψa t)

theorem dbcZ2NF_def {N : ℕ} {s : ℝ} (α : ℝ) (y z ψa : ℝ → PhaseSpace N s 0) (t : ℝ) :
    dbcZ2NF α y z ψa t =
      ((latticeSpacing N ^ 3)⁻¹) • (z t - ψa t - (latticeSpacing N ^ 2) • dbcZ1NF α y ψa t) :=
  rfl

lemma dbc_secondOrder_split {N : ℕ} {s : ℝ} (α : ℝ) (y z ψa : ℝ → PhaseSpace N s 0) (t : ℝ) :
    z t = ψa t + (latticeSpacing N ^ 2) • dbcZ1NF α y ψa t +
      (latticeSpacing N ^ 3) • dbcZ2NF α y z ψa t := by
  have hμ3 : latticeSpacing N ^ 3 ≠ 0 := pow_ne_zero 3 (latticeSpacing_ne_zero N)
  dsimp only [dbcZ2NF]
  rw [smul_smul, mul_inv_cancel₀ hμ3, one_smul]
  abel

lemma norm_dbcZ1NF_le {N : ℕ} {r : ℝ} (hr1 : 1 / 2 < r) (hr2 : r < 5 / 2)
    {α C_1 K_ψa : ℝ} (y ψa : ℝ → PhaseSpace N r 0) {t : ℝ}
    (hy_err : ‖y t - ψa t‖ ≤ C_1 * latticeSpacing N ^ 2)
    (hψ_bd : ‖ψa t‖ ≤ K_ψa * latticeSpacing N) :
    ‖dbcZ1NF α y ψa t‖ ≤
      C_1 + (Real.pi / 2) * (cubicDBCHamConst r * |α|) * K_ψa ^ 2 := by
  set μ := latticeSpacing N
  have hμ_pos : 0 < μ := latticeSpacing_pos N
  have hμ2_pos : 0 < μ ^ 2 := sq_pos_of_pos hμ_pos
  have hχ_bd : ‖(phaseSymplecticForm N r 0).hamiltonianVectorField (chi10Skew α) (ψa t)‖ ≤
      (Real.pi / 2) * (cubicDBCHamConst r * |α|) * K_ψa ^ 2 * μ ^ 2 := by
    have hb := (isHomogHamClass_chi10Skew N r 0 α).norm_hamiltonianVectorField_le (ψa t)
    have hK := hamVecNorm_chi10Skew_le N hr1 hr2 α
    have hK0 : 0 ≤ (Real.pi / 2) * (cubicDBCHamConst r * |α|) := by
      have := (cubicDBCHamConst_pos hr1).le; positivity
    calc _ ≤ hamVecNorm N r 0 (chi10Skew α) * ‖ψa t‖ ^ 2 := by
          simpa only [show (1 + 1 : ℕ) = 2 from rfl] using hb
      _ ≤ ((Real.pi / 2) * (cubicDBCHamConst r * |α|)) * (K_ψa * μ) ^ 2 :=
          mul_le_mul hK (pow_le_pow_left₀ (norm_nonneg _) hψ_bd 2) (sq_nonneg _) hK0
      _ = (Real.pi / 2) * (cubicDBCHamConst r * |α|) * K_ψa ^ 2 * μ ^ 2 := by ring
  dsimp only [dbcZ1NF]
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hμ2_pos.le)]
  have hsum : ‖y t - ψa t +
      (phaseSymplecticForm N r 0).hamiltonianVectorField (chi10Skew α) (ψa t)‖ ≤
      (C_1 + (Real.pi / 2) * (cubicDBCHamConst r * |α|) * K_ψa ^ 2) * μ ^ 2 :=
    (norm_add_le _ _).trans ((add_le_add hy_err hχ_bd).trans_eq (by ring))
  calc (μ ^ 2)⁻¹ * ‖y t - ψa t +
        (phaseSymplecticForm N r 0).hamiltonianVectorField (chi10Skew α) (ψa t)‖
      ≤ (μ ^ 2)⁻¹ * ((C_1 + (Real.pi / 2) * (cubicDBCHamConst r * |α|) * K_ψa ^ 2) * μ ^ 2) :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hμ2_pos.le)
    _ = C_1 + (Real.pi / 2) * (cubicDBCHamConst r * |α|) * K_ψa ^ 2 := by
        field_simp [hμ2_pos.ne']

/-- Second-order DBC remainder estimate (`Lemma 4.2` `\label{psi1}`): for `1 / 2 < r < 5 / 2`,
`0 ≤ s₁ ≤ 1` with `1 / 2 < r - s₁`, if `z = fromRescaledFourier (kgTransformSkew y)` and `y` tracks
`ψ^a` within `C_1 μ²` while `ψ^a` lifts to `PhaseSpace N (r + 2) 0`, then
`‖phaseCast N r 0 (r - s₁) 0 (z - ψ^a - μ² dbcZ1NF)‖ ≤ C_2 μ^{2 + s₁}`. -/
theorem norm_phaseCast_dbcZ2NF_mul_le {N : ℕ} {r s₁ a α β C_ψ C_1 B_φ : ℝ}
    (hr1 : 1 / 2 < r) (hr2 : r < 5 / 2) (hs0 : 0 ≤ s₁) (hs1 : s₁ ≤ 1)
    (hrs : 1 / 2 < r - s₁) (ha0 : 0 ≤ a) (ha1 : a < 1 / 3) (hμ1 : latticeSpacing N ≤ 1)
    (φ_2 : ℝ → AnalyticCircleSobolev (r + 2) 0) {t : ℝ}
    (hbd : ‖φ_2 (a * latticeSpacing N ^ 2 * t)‖ ≤ B_φ)
    (y : ℝ → PhaseSpace N r 0)
    (hy_ball : y t ∈ Metric.ball (0 : PhaseSpace N r 0) (kgRadiusDBC r a α β))
    (hy_norm : ‖y t‖ ≤ 2 * (C_ψ * latticeSpacing N)) (hCψ : 0 ≤ C_ψ)
    (hC1 : 0 ≤ C_1) (herr : ‖y t - nlsPsiApprox N hr1 le_rfl a
        (fun τ ↦ AnalyticCircleSobolev.inclusion (by linarith : r ≤ r + 2) le_rfl (φ_2 τ)) t‖ ≤
      C_1 * latticeSpacing N ^ 2) :
    let ψa := nlsPsiApprox N hr1 le_rfl a
      (fun τ ↦ AnalyticCircleSobolev.inclusion (by linarith : r ≤ r + 2) le_rfl (φ_2 τ))
    let z := fun τ ↦ fromRescaledFourier N r 0 a ha0 (kgTransformSkew ha0 ha1 α β (y τ))
    let K_ψa : ℝ := Real.sqrt 2 * restrictConst r * B_φ
    let C_2 : ℝ :=
      a * (Real.sqrt 2 * restrictConst (r + 2) * B_φ) +
        a * (C_1 + kgShiftConstDBC r a α β * (2 * C_ψ) ^ 2) +
        chi1rDBCConst r s₁ a * |α| * (2 * C_ψ) ^ 2 +
        kgApproxConstDBC r a α β * (2 * C_ψ) ^ 3 +
        (Real.pi / 2) * (cubicDBCHamConst r * |α|) * C_1 * (2 * C_ψ + K_ψa)
    ‖phaseCast N r 0 (r - s₁) 0 (z t - ψa t - (latticeSpacing N ^ 2) • dbcZ1NF α y ψa t)‖ ≤
      C_2 * latticeSpacing N ^ (2 + s₁) := by
  intro ψa z K_ψa C_2
  set μ := latticeSpacing N
  have hμ_pos : 0 < μ := latticeSpacing_pos N
  have hμ2_ne : μ ^ 2 ≠ 0 := pow_ne_zero 2 hμ_pos.ne'
  have hB_nn : 0 ≤ B_φ := (norm_nonneg _).trans hbd
  have hrc_r : 0 ≤ restrictConst r := (restrictConst_pos hr1).le
  have hrc_r2 : 0 ≤ restrictConst (r + 2) := (restrictConst_pos (by linarith : 1 / 2 < r + 2)).le
  have hKψa_nn : 0 ≤ K_ψa := by dsimp only [K_ψa]; positivity
  have hψ_bd : ‖ψa t‖ ≤ K_ψa * μ := by
    refine (norm_nlsPsiApprox_le N hr1 le_rfl a _ t).trans ?_
    have hinc : ‖AnalyticCircleSobolev.inclusion (by linarith : r ≤ r + 2) le_rfl
        (φ_2 (a * μ ^ 2 * t))‖ ≤ B_φ :=
      (AnalyticCircleSobolev.norm_inclusion_le (by linarith) le_rfl _).trans hbd
    calc Real.sqrt 2 * restrictConst r * μ *
          ‖AnalyticCircleSobolev.inclusion (by linarith : r ≤ r + 2) le_rfl
            (φ_2 (a * μ ^ 2 * t))‖
        ≤ Real.sqrt 2 * restrictConst r * μ * B_φ := by gcongr
      _ = K_ψa * μ := by dsimp only [K_ψa]; ring
  have hdiff_eq : z t - ψa t - (μ ^ 2) • dbcZ1NF α y ψa t =
      (fromRescaledFourier N r 0 a ha0 (ψa t) - ψa t) +
        (fromRescaledFourier N r 0 a ha0 (y t - ψa t) - (y t - ψa t)) +
        (fromRescaledFourier N r 0 a ha0 (kgTransformSkew ha0 ha1 α β (y t) - y t) -
          (kgTransformSkew ha0 ha1 α β (y t) - y t)) +
        (kgTransformSkew ha0 ha1 α β (y t) -
          (y t + (phaseSymplecticForm N r 0).hamiltonianVectorField (chi10Skew α) (y t))) +
        ((phaseSymplecticForm N r 0).hamiltonianVectorField (chi10Skew α) (y t) -
          (phaseSymplecticForm N r 0).hamiltonianVectorField (chi10Skew α) (ψa t)) := by
    dsimp only [dbcZ1NF, z]
    rw [smul_smul, mul_inv_cancel₀ hμ2_ne, one_smul]
    simp only [map_sub]
    abel
  have hcast_le : ∀ w : PhaseSpace N r 0, ‖phaseCast N r 0 (r - s₁) 0 w‖ ≤ ‖w‖ := fun w ↦
    norm_phaseCast_le (by linarith) le_rfl w
  have hμ3_le : μ ^ 3 ≤ μ ^ (2 + s₁) := by
    rw [← Real.rpow_natCast μ 3]
    exact Real.rpow_le_rpow_of_exponent_ge hμ_pos hμ1 (by norm_num; linarith)
  have hμ2s1 : μ ^ 2 * μ ^ s₁ = μ ^ (2 + s₁) := by
    rw [← Real.rpow_natCast μ 2, ← Real.rpow_add hμ_pos]; norm_cast
  have hfrom_res : ∀ (C' : ℝ) (w : PhaseSpace N r 0), 0 ≤ C' → ‖w‖ ≤ C' * μ ^ 2 →
      ‖phaseCast N r 0 (r - s₁) 0 (fromRescaledFourier N r 0 a ha0 w - w)‖ ≤
        a * C' * μ ^ (2 + s₁) := fun C' w hC' hw ↦ by
    have hcast_w : phaseCast N r 0 (r - s₁) 0 (fromRescaledFourier N r 0 a ha0 w - w) =
        phaseCast N ((r - s₁) + s₁) 0 (r - s₁) 0
          (fromRescaledFourier N ((r - s₁) + s₁) 0 a ha0
            (phaseCast N r 0 ((r - s₁) + s₁) 0 w) -
          phaseCast N r 0 ((r - s₁) + s₁) 0 w) := by
      clear hcast_le hdiff_eq
      rw [map_sub, map_sub, phaseCast_fromRescaledFourier, phaseCast_fromRescaledFourier,
        phaseCast_comp]
    have hbound := norm_cast_fromRescaledFourier_sub_le N ha0 (s := r - s₁) (σ := 0) hs0
      (by linarith : s₁ ≤ 2) (phaseCast N r 0 ((r - s₁) + s₁) 0 w)
    have hnw : ‖phaseCast N r 0 ((r - s₁) + s₁) 0 w‖ ≤ ‖w‖ :=
      norm_phaseCast_le (by linarith) le_rfl w
    rw [hcast_w]
    calc _ ≤ a * μ ^ s₁ * ‖phaseCast N r 0 ((r - s₁) + s₁) 0 w‖ := hbound
      _ ≤ a * μ ^ s₁ * (C' * μ ^ 2) := by gcongr; exact hnw.trans hw
      _ = a * C' * (μ ^ 2 * μ ^ s₁) := by ring
      _ = a * C' * μ ^ (2 + s₁) := by rw [hμ2s1]
  have hp1 : ‖phaseCast N r 0 (r - s₁) 0 (fromRescaledFourier N r 0 a ha0 (ψa t) - ψa t)‖ ≤
      a * (Real.sqrt 2 * restrictConst (r + 2) * B_φ) * μ ^ (2 + s₁) :=
    ((hcast_le _).trans (norm_fromRescaled_nlsPsiApprox_sub_le N hr1 le_rfl ha0 φ_2 hbd)).trans
      (mul_le_mul_of_nonneg_left hμ3_le (by positivity))
  have hp2 : ‖phaseCast N r 0 (r - s₁) 0 (fromRescaledFourier N r 0 a ha0 (y t - ψa t) -
        (y t - ψa t))‖ ≤ a * C_1 * μ ^ (2 + s₁) :=
    hfrom_res C_1 (y t - ψa t) hC1 herr
  have hp3 : ‖phaseCast N r 0 (r - s₁) 0
        (fromRescaledFourier N r 0 a ha0 (kgTransformSkew ha0 ha1 α β (y t) - y t) -
          (kgTransformSkew ha0 ha1 α β (y t) - y t))‖ ≤
      a * (kgShiftConstDBC r a α β * (2 * C_ψ) ^ 2) * μ ^ (2 + s₁) := by
    have hsh := (theorem_3_1_dbc N hr1 hr2 ha0 ha1 le_rfl (by linarith : 1 / 2 < r - 0) α
      β).2.2.2.2.2.2 (y t) hy_ball |>.2.2.1
    have hKc : 0 ≤ kgShiftConstDBC r a α β := by
      have := (homologicalConst_pos ha0 ha1).le
      have := (cubicDBCHamConst_pos hr1).le
      rw [kgShiftConstDBC_def]; positivity
    refine hfrom_res _ _ (by positivity) ?_
    rw [norm_sub_rev]
    calc ‖y t - kgTransformSkew ha0 ha1 α β (y t)‖
        ≤ kgShiftConstDBC r a α β * ‖y t‖ ^ 2 := hsh
      _ ≤ kgShiftConstDBC r a α β * (2 * (C_ψ * μ)) ^ 2 := by gcongr
      _ = kgShiftConstDBC r a α β * (2 * C_ψ) ^ 2 * μ ^ 2 := by ring
  have hp4 : ‖phaseCast N r 0 (r - s₁) 0 (kgTransformSkew ha0 ha1 α β (y t) -
        (y t + (phaseSymplecticForm N r 0).hamiltonianVectorField (chi10Skew α) (y t)))‖ ≤
      (chi1rDBCConst r s₁ a * |α| * (2 * C_ψ) ^ 2 + kgApproxConstDBC r a α β * (2 * C_ψ) ^ 3) *
        μ ^ (2 + s₁) := by
    have hT := (theorem_3_1_dbc N hr1 hr2 ha0 ha1 hs0 hrs α β).2.2.2.2.2.2 (y t)
      hy_ball |>.2.2.2.1
    have hchi_nn : 0 ≤ chi1rDBCConst r s₁ a := chi1rDBCConst_nonneg hr1 hrs ha0 ha1
    have hkap_nn : 0 ≤ kgApproxConstDBC r a α β := by
      have := (homologicalConst_pos ha0 ha1).le
      have := (cubicDBCHamConst_pos hr1).le
      have := (quarticHamConst_pos hr1).le
      rw [kgApproxConstDBC_def]; dsimp only; positivity
    calc _ ≤ chi1rDBCConst r s₁ a * |α| * μ ^ s₁ * ‖y t‖ ^ 2 +
            kgApproxConstDBC r a α β * ‖y t‖ ^ 3 := hT
      _ ≤ chi1rDBCConst r s₁ a * |α| * μ ^ s₁ * (2 * (C_ψ * μ)) ^ 2 +
            kgApproxConstDBC r a α β * (2 * (C_ψ * μ)) ^ 3 := by gcongr
      _ = chi1rDBCConst r s₁ a * |α| * (2 * C_ψ) ^ 2 * (μ ^ 2 * μ ^ s₁) +
            kgApproxConstDBC r a α β * (2 * C_ψ) ^ 3 * μ ^ 3 := by ring
      _ ≤ chi1rDBCConst r s₁ a * |α| * (2 * C_ψ) ^ 2 * μ ^ (2 + s₁) +
            kgApproxConstDBC r a α β * (2 * C_ψ) ^ 3 * μ ^ (2 + s₁) := by
          rw [hμ2s1]; gcongr
      _ = _ := by ring
  have hp5 : ‖phaseCast N r 0 (r - s₁) 0
        ((phaseSymplecticForm N r 0).hamiltonianVectorField (chi10Skew α) (y t) -
          (phaseSymplecticForm N r 0).hamiltonianVectorField (chi10Skew α) (ψa t))‖ ≤
      (Real.pi / 2) * (cubicDBCHamConst r * |α|) * C_1 * (2 * C_ψ + K_ψa) * μ ^ (2 + s₁) := by
    have hχ_lip := norm_hamiltonianVectorField_chi10Skew_sub_le hr1 hr2 α (y t) (ψa t)
    have hK0 : 0 ≤ (Real.pi / 2) * (cubicDBCHamConst r * |α|) := by
      have := (cubicDBCHamConst_pos hr1).le; positivity
    calc _ ≤ ‖(phaseSymplecticForm N r 0).hamiltonianVectorField (chi10Skew α) (y t) -
            (phaseSymplecticForm N r 0).hamiltonianVectorField (chi10Skew α) (ψa t)‖ := hcast_le _
      _ ≤ ((Real.pi / 2) * (cubicDBCHamConst r * |α|)) * ‖y t - ψa t‖ * (‖y t‖ + ‖ψa t‖) :=
          hχ_lip
      _ ≤ ((Real.pi / 2) * (cubicDBCHamConst r * |α|)) * (C_1 * μ ^ 2) *
            (2 * (C_ψ * μ) + K_ψa * μ) := by gcongr
      _ = ((Real.pi / 2) * (cubicDBCHamConst r * |α|) * C_1 * (2 * C_ψ + K_ψa)) * μ ^ 3 := by
          ring
      _ ≤ ((Real.pi / 2) * (cubicDBCHamConst r * |α|) * C_1 * (2 * C_ψ + K_ψa)) * μ ^ (2 + s₁) :=
          mul_le_mul_of_nonneg_left hμ3_le (by positivity)
  rw [hdiff_eq]
  simp only [map_add]
  have h12 : ‖phaseCast N r 0 (r - s₁) 0 (fromRescaledFourier N r 0 a ha0 (ψa t) - ψa t) +
        phaseCast N r 0 (r - s₁) 0 (fromRescaledFourier N r 0 a ha0 (y t - ψa t) - (y t - ψa t))‖ ≤
      (a * (Real.sqrt 2 * restrictConst (r + 2) * B_φ) + a * C_1) * μ ^ (2 + s₁) :=
    (norm_add_le _ _).trans ((add_le_add hp1 hp2).trans_eq (by ring))
  have h123 := (norm_add_le _ _).trans (add_le_add h12 hp3)
  have h1234 := (norm_add_le _ _).trans (add_le_add h123 hp4)
  have h12345 := (norm_add_le _ _).trans (add_le_add h1234 hp5)
  exact h12345.trans_eq (by dsimp only [C_2]; ring)

/-- Curve-level DBC **Lemma 4.2 (`\label{psi1}`)** across `1 / 2 < s < 5 / 2` with Sobolev loss
`0 ≤ s₁ ≤ 1` (`1 / 2 < s - s₁`): produces uniform `O(1)` bounds on `z₁ = dbcZ1NF` in
`PhaseSpace N s 0` and `‖phaseCast N s 0 (s - s₁) 0 dbcZ2NF‖ ≤ C₂ μ^{s₁ - 1}`. In particular,
for `3 / 2 < s < 5 / 2` and `s₁ = 1`, `‖dbcZ2NF‖_{s - 1, 0} ≤ C₂`. -/
theorem lemma_4_2_dbc_of_curve_cast {s s₁ a α β T B_φ : ℝ} (hs1 : 1 / 2 < s) (hs2 : s < 5 / 2)
    (hs0 : 0 ≤ s₁) (hs1_le : s₁ ≤ 1) (hsr : 1 / 2 < s - s₁) (ha0 : 0 < a) (ha1 : a < 1 / 3)
    (hT : 0 ≤ T) (hB_φ : 0 ≤ B_φ) (φ_curve : ℝ → AnalyticCircleSobolev (s + 4) 0)
    (hφ_cont : Continuous φ_curve)
    (hφ_odd : ∀ τ ∈ Set.Icc (-(a * T)) (a * T), IsOddAnalytic (φ_curve τ))
    (hφ_der : ∀ τ ∈ Set.Icc (-(a * T)) (a * T), HasDerivAt
      (fun τ' : ℝ ↦ AnalyticCircleSobolev.inclusion (by linarith : s + 2 ≤ s + 4) le_rfl
        (φ_curve τ'))
      (-(Complex.I / 2) • laplacianAnalytic (by linarith : (s + 2) + 2 ≤ s + 4) (φ_curve τ) +
        (Complex.I * (nlsGamma a α β : ℂ)) •
          AnalyticCircleSobolev.inclusion (by linarith : s + 2 ≤ s + 4) le_rfl
            (analyticCubic (by linarith : 1 / 2 < s + 4) le_rfl (φ_curve τ))) τ)
    (hφ_bd : ∀ τ ∈ Set.Icc (-(a * T)) (a * T), ‖φ_curve τ‖ ≤ B_φ) :
    ∃ μ_star C_1 C_2 : ℝ, 0 < μ_star ∧ 0 ≤ C_1 ∧ 0 ≤ C_2 ∧
      ∀ N : ℕ, latticeSpacing N ≤ μ_star →
        let μ := latticeSpacing N
        let T_dom := T / μ ^ 2
        let φ_s := fun τ ↦ AnalyticCircleSobolev.inclusion (by linarith : s ≤ s + 4) le_rfl
          (φ_curve τ)
        let z₀ : PhaseSpace N s 0 := μ • gridEmbed N hs1 le_rfl (φ_s 0)
        let w₀ : PhaseSpace N s 0 := toRescaledFourier N s 0 a ha0.le z₀
        let y₀ : PhaseSpace N s 0 := kgTransformSkewInv ha0.le ha1 α β w₀
        let ψa : ℝ → PhaseSpace N s 0 := nlsPsiApprox N hs1 le_rfl a φ_s
        ∃ y z : ℝ → PhaseSpace N s 0,
          y 0 = y₀ ∧ z 0 = z₀ ∧
          (∀ t ∈ Set.Icc (-T_dom) T_dom,
            IsSkewSymmetric (y t) ∧ IsSkewSymmetric (z t) ∧
            z t = fromRescaledFourier N s 0 a ha0.le (kgTransformSkew ha0.le ha1 α β (y t)) ∧
            HasDerivAt z ((phaseSymplecticForm N s 0).hamiltonianVectorField
              (hamTotal a α β) (z t)) t ∧
            z t = μ • nlsZApprox N hs1 le_rfl a φ_s t +
              μ ^ 2 • dbcZ1NF α y ψa t + μ ^ 3 • dbcZ2NF α y z ψa t ∧
            ‖dbcZ1NF α y ψa t‖ ≤ C_1 ∧
            ‖phaseCast N s 0 (s - s₁) 0 (dbcZ2NF α y z ψa t)‖ ≤ C_2 * μ ^ (s₁ - 1)) := by
  obtain ⟨hμ_pos, _, hMain⟩ :=
    lemma_4_1_dbc_of_curve hs1 hs2 ha0 ha1 hT hB_φ φ_curve hφ_cont hφ_odd hφ_der hφ_bd
  set C₁_base := dbcLemma41Const s a α β T B_φ
  set K_ψ := Real.sqrt 2 * restrictConst s * B_φ + 1
  set K_ψa := Real.sqrt 2 * restrictConst s * B_φ
  set C_z1 := C₁_base + (Real.pi / 2) * (cubicDBCHamConst s * |α|) * K_ψa ^ 2
  set C_z2 :=
    a * (Real.sqrt 2 * restrictConst (s + 2) * B_φ) +
      a * (C₁_base + kgShiftConstDBC s a α β * (2 * K_ψ) ^ 2) +
      chi1rDBCConst s s₁ a * |α| * (2 * K_ψ) ^ 2 +
      kgApproxConstDBC s a α β * (2 * K_ψ) ^ 3 +
      (Real.pi / 2) * (cubicDBCHamConst s * |α|) * C₁_base * (2 * K_ψ + K_ψa)
  have hrc_s := (restrictConst_pos hs1).le
  have hrc_s2 := (restrictConst_pos (by linarith : 1 / 2 < s + 2)).le
  have hcc := (cubicDBCHamConst_pos hs1).le
  have hqc := (quarticHamConst_pos hs1).le
  have hhc := (homologicalConst_pos ha0.le ha1).le
  have hchi := chi1rDBCConst_nonneg hs1 hsr ha0.le ha1
  have hC1_nn := dbcLemma41Const_nonneg (α := α) (β := β) hs1 ha0 ha1 hT hB_φ
  have hShift : 0 ≤ kgShiftConstDBC s a α β := by rw [kgShiftConstDBC_def]; positivity
  have hKap : 0 ≤ kgApproxConstDBC s a α β := by
    rw [kgApproxConstDBC_def]; dsimp only; positivity
  refine ⟨dbcLemma41MuStar s a α β T B_φ, C_z1, C_z2, hμ_pos, by positivity, by positivity,
    fun N hN ↦ ?_⟩
  intro μ T_dom φ_s z₀ w₀ y₀ ψa
  have hμ_posN : 0 < μ := latticeSpacing_pos N
  have hμ1 : μ ≤ 1 := hN.trans (dbcLemma41MuStar_le_one _ _ _ _ _ _)
  let H_nf : PhaseSpace N s 0 → ℝ := fun w ↦
    hamH0Rescaled N s 0 a ha0.le w + kgNormalFormSkew ha0.le ha1 α β w +
      kgRemainderSkew ha0.le ha1 α β w
  have hT_cd := (theorem_3_1_dbc N hs1 hs2 ha0.le ha1 le_rfl (by linarith : 1 / 2 < s - 0) α
    β).2.2.2.1
  have hH_nf : ContDiff ℝ 2 H_nf :=
    let hle : (∞ : WithTop ℕ∞) ≤ ⊤ := le_top
    ((((contDiff_hamH0Rescaled N s 0 a ha0.le).of_le hle).add
      ((isHomogHamClass_kgNormalFormSkew ha0.le ha1 α β).contDiff.of_le hle)).add
      (contDiff_kgRemainderSkew ha0.le ha1 α β hT_cd)).of_le (by norm_num)
  let y : ℝ → PhaseSpace N s 0 := fun t ↦
    cutoffHamFlow (phaseSymplecticForm N s 0) hH_nf (kgRadiusDBC_pos s a α β) t y₀
  let Φ : PhaseSpace N s 0 → PhaseSpace N s 0 :=
    fun w ↦ fromRescaledFourier N s 0 a ha0.le (kgTransformSkew ha0.le ha1 α β w)
  let z : ℝ → PhaseSpace N s 0 := fun t ↦ Φ (y t)
  have hΦ_cd : ContDiff ℝ ∞ Φ := contDiff_fromRescaledFourier_comp ha0.le hT_cd
  have hGlobal := (theorem_3_1_dbc N hs1 hs2 ha0.le ha1 le_rfl (by linarith : 1 / 2 < s - 0) α
    β).2.2.2.2.2.1
  have hy0_eq : y 0 = y₀ := cutoffHamFlow_zero _ _ _ _
  have hz0_eq : z 0 = z₀ := by
    dsimp only [z, Φ]
    rw [hy0_eq]
    dsimp only [y₀]
    rw [(hGlobal w₀).2.1]
    dsimp only [w₀]
    rw [← toRescaledFourier_symm, LinearEquiv.symm_apply_apply]
  refine ⟨y, z, hy0_eq, hz0_eq, fun t ht ↦ ?_⟩
  have hm := hMain N hN t ht
  obtain ⟨-, hy_norm, hy_ball, hysk, hyder, hyerr, -⟩ := hm
  have hzsk : IsSkewSymmetric (z t) :=
    (isSkewSymmetric_fromRescaledFourier_iff ha0.le _).2 ((hGlobal (y t)).2.2.1 hysk)
  have hzder : HasDerivAt z ((phaseSymplecticForm N s 0).hamiltonianVectorField
      (hamTotal a α β) (z t)) t := by
    have hcomp := ((hΦ_cd.differentiable (by simp) (y t)).hasFDerivAt).comp_hasDerivAt t hyder
    exact hcomp.congr_deriv ((hGlobal (y t)).2.2.2.2.2 hysk).2.2
  have hsplit : z t = μ • nlsZApprox N hs1 le_rfl a φ_s t +
      μ ^ 2 • dbcZ1NF α y ψa t + μ ^ 3 • dbcZ2NF α y z ψa t := by
    simpa only [ψa, nlsPsiApprox_def] using dbc_secondOrder_split α y z ψa t
  have hτ : a * μ ^ 2 * t ∈ Set.Icc (-(a * T)) (a * T) :=
    scaled_time_mem_Icc ha0 hμ_posN
      (show t ∈ Set.Icc (-((a * T) / (a * μ ^ 2))) ((a * T) / (a * μ ^ 2)) by
        convert ht using 2 <;> rw [mul_div_mul_left _ _ ha0.ne'])
  have hψ_bd : ‖ψa t‖ ≤ K_ψa * μ := by
    have hinc : ‖φ_s (a * μ ^ 2 * t)‖ ≤ B_φ :=
      (AnalyticCircleSobolev.norm_inclusion_le (by linarith) le_rfl _).trans (hφ_bd _ hτ)
    calc ‖ψa t‖ ≤ Real.sqrt 2 * restrictConst s * μ * ‖φ_s (a * μ ^ 2 * t)‖ :=
          norm_nlsPsiApprox_le N hs1 le_rfl a φ_s t
      _ ≤ Real.sqrt 2 * restrictConst s * μ * B_φ := by gcongr
      _ = K_ψa * μ := by dsimp only [K_ψa]; ring
  have hz1_bd := norm_dbcZ1NF_le (α := α) hs1 hs2 y ψa hyerr hψ_bd
  let φ_2 : ℝ → AnalyticCircleSobolev (s + 2) 0 := fun τ ↦
    AnalyticCircleSobolev.inclusion (by linarith : s + 2 ≤ s + 4) le_rfl (φ_curve τ)
  have hφ_s_eq : (fun τ ↦ AnalyticCircleSobolev.inclusion (by linarith : s ≤ s + 2) le_rfl
      (φ_2 τ)) = φ_s := funext fun τ ↦ by ext k; simp [φ_2, φ_s]
  have hbd_2 : ‖φ_2 (a * μ ^ 2 * t)‖ ≤ B_φ :=
    (AnalyticCircleSobolev.norm_inclusion_le (by linarith) le_rfl _).trans (hφ_bd _ hτ)
  have hrem_cast := norm_phaseCast_dbcZ2NF_mul_le hs1 hs2 hs0 hs1_le hsr ha0.le ha1 hμ1 φ_2
    hbd_2 y hy_ball hy_norm (by positivity) hC1_nn (by simpa only [hφ_s_eq] using hyerr)
  have hz2_cast : phaseCast N s 0 (s - s₁) 0 (dbcZ2NF α y z ψa t) =
      ((μ ^ 3)⁻¹) • phaseCast N s 0 (s - s₁) 0
        (z t - ψa t - (μ ^ 2) • dbcZ1NF α y ψa t) := by
    dsimp only [dbcZ2NF]; rw [map_smul]
  have hz2_bd : ‖phaseCast N s 0 (s - s₁) 0 (dbcZ2NF α y z ψa t)‖ ≤ C_z2 * μ ^ (s₁ - 1) := by
    rw [hz2_cast, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (pow_nonneg hμ_posN.le 3))]
    have hpow_div : (μ ^ 3)⁻¹ * μ ^ (2 + s₁) = μ ^ (s₁ - 1) := by
      rw [← Real.rpow_natCast μ 3, ← Real.rpow_neg hμ_posN.le, ← Real.rpow_add hμ_posN]
      congr 1; norm_num; ring
    calc (μ ^ 3)⁻¹ * ‖phaseCast N s 0 (s - s₁) 0 (z t - ψa t - μ ^ 2 • dbcZ1NF α y ψa t)‖
        ≤ (μ ^ 3)⁻¹ * (C_z2 * μ ^ (2 + s₁)) := by
          gcongr
          simpa only [hφ_s_eq] using hrem_cast
      _ = C_z2 * ((μ ^ 3)⁻¹ * μ ^ (2 + s₁)) := by ring
      _ = C_z2 * μ ^ (s₁ - 1) := by rw [hpow_div]
  exact ⟨hysk, hzsk, rfl, hzder, hsplit, hz1_bd, hz2_bd⟩

/-- Lossless curve-level DBC **Lemma 4.2 (`\label{psi1}`)** for `1 / 2 < s < 3 / 2`: lifting the
normal-form trajectory to `r = s + 1 < 5 / 2` yields uniform `O(1)` bounds on both `z₁` and `z₂`
in `PhaseSpace N s 0` on `[-T / μ², T / μ²]` for the unique exact `hamTotal` trajectory `z`. -/
theorem lemma_4_2_dbc_low_of_curve {s a α β T B_φ : ℝ} (hs1 : 1 / 2 < s) (hs32 : s < 3 / 2)
    (ha0 : 0 < a) (ha1 : a < 1 / 3) (hT : 0 ≤ T) (hB_φ : 0 ≤ B_φ)
    (φ_curve : ℝ → AnalyticCircleSobolev (s + 5) 0) (hφ_cont : Continuous φ_curve)
    (hφ_odd : ∀ τ ∈ Set.Icc (-(a * T)) (a * T), IsOddAnalytic (φ_curve τ))
    (hφ_der : ∀ τ ∈ Set.Icc (-(a * T)) (a * T), HasDerivAt
      (fun τ' : ℝ ↦ AnalyticCircleSobolev.inclusion (by linarith : (s + 1) + 2 ≤ s + 5) le_rfl
        (φ_curve τ'))
      (-(Complex.I / 2) • laplacianAnalytic (by linarith : ((s + 1) + 2) + 2 ≤ s + 5) (φ_curve τ) +
        (Complex.I * (nlsGamma a α β : ℂ)) •
          AnalyticCircleSobolev.inclusion (by linarith : (s + 1) + 2 ≤ s + 5) le_rfl
            (analyticCubic (by linarith : 1 / 2 < s + 5) le_rfl (φ_curve τ))) τ)
    (hφ_bd : ∀ τ ∈ Set.Icc (-(a * T)) (a * T), ‖φ_curve τ‖ ≤ B_φ) :
    ∃ μ_star C_1 C_2 : ℝ, 0 < μ_star ∧ 0 ≤ C_1 ∧ 0 ≤ C_2 ∧
      ∀ N : ℕ, latticeSpacing N ≤ μ_star →
        let μ := latticeSpacing N
        let T_dom := T / μ ^ 2
        let φ_s := fun τ ↦ AnalyticCircleSobolev.inclusion (by linarith : s ≤ s + 5) le_rfl
          (φ_curve τ)
        let z₀ : PhaseSpace N s 0 := μ • gridEmbed N hs1 le_rfl (φ_s 0)
        ∃ z z₁ z₂ : ℝ → PhaseSpace N s 0,
          z 0 = z₀ ∧
          (∀ t ∈ Set.Icc (-T_dom) T_dom,
            IsSkewSymmetric (z t) ∧
            HasDerivAt z ((phaseSymplecticForm N s 0).hamiltonianVectorField
              (hamTotal a α β) (z t)) t ∧
            z t = μ • nlsZApprox N hs1 le_rfl a φ_s t + μ ^ 2 • z₁ t + μ ^ 3 • z₂ t ∧
            ‖z₁ t‖ ≤ C_1 ∧ ‖z₂ t‖ ≤ C_2) := by
  let φ_r : ℝ → AnalyticCircleSobolev ((s + 1) + 4) 0 := fun τ ↦
    AnalyticCircleSobolev.inclusion (by linarith : (s + 1) + 4 ≤ s + 5) le_rfl (φ_curve τ)
  have hφ_r_cont : Continuous φ_r :=
    (AnalyticCircleSobolev.inclusion (by linarith : (s + 1) + 4 ≤ s + 5)
      le_rfl).continuous.comp hφ_cont
  have hφ_r_odd : ∀ τ ∈ Set.Icc (-(a * T)) (a * T), IsOddAnalytic (φ_r τ) := fun τ hτ ↦ by
    rw [isOddAnalytic_def]; intro k
    simpa [φ_r] using (isOddAnalytic_def _).1 (hφ_odd τ hτ) k
  have hφ_r_der : ∀ τ ∈ Set.Icc (-(a * T)) (a * T), HasDerivAt
      (fun τ' : ℝ ↦ AnalyticCircleSobolev.inclusion (by linarith : (s + 1) + 2 ≤ (s + 1) + 4)
        le_rfl (φ_r τ'))
      (-(Complex.I / 2) • laplacianAnalytic (by linarith : ((s + 1) + 2) + 2 ≤ (s + 1) + 4)
          (φ_r τ) +
        (Complex.I * (nlsGamma a α β : ℂ)) •
          AnalyticCircleSobolev.inclusion (by linarith : (s + 1) + 2 ≤ (s + 1) + 4) le_rfl
            (analyticCubic (by linarith : 1 / 2 < (s + 1) + 4) le_rfl (φ_r τ))) τ :=
    fun τ hτ ↦ by
      have hsub : HasDerivAt
          (fun τ' ↦ AnalyticCircleSobolev.inclusion (by linarith : (s + 1) + 2 ≤ (s + 1) + 4)
            le_rfl (φ_r τ')) _ τ :=
        (hφ_der τ hτ).congr_of_eventuallyEq (Eventually.of_forall fun τ' ↦ by ext k; simp [φ_r])
      refine hsub.congr_deriv ?_
      ext k
      have hcub : analyticCubic (by linarith : 1 / 2 < (s + 1) + 4) le_rfl (φ_r τ) =
          AnalyticCircleSobolev.inclusion (by linarith : (s + 1) + 4 ≤ s + 5) le_rfl
            (analyticCubic (by linarith : 1 / 2 < s + 5) le_rfl (φ_curve τ)) := by
        apply evalPaper_injective (by linarith : 1 / 2 < (s + 1) + 4) le_rfl; ext x
        rw [evalPaper_inclusion (by linarith : 1 / 2 < (s + 1) + 4)
            (by linarith : (s + 1) + 4 ≤ s + 5) le_rfl le_rfl,
          evalPaper_analyticCubic, evalPaper_analyticCubic,
          evalPaper_inclusion (by linarith : 1 / 2 < (s + 1) + 4)
            (by linarith : (s + 1) + 4 ≤ s + 5) le_rfl le_rfl]
      rw [hcub]
      simp [φ_r, coeff_laplacianAnalytic]
  have hφ_r_bd : ∀ τ ∈ Set.Icc (-(a * T)) (a * T), ‖φ_r τ‖ ≤ B_φ := fun τ hτ ↦
    (AnalyticCircleSobolev.norm_inclusion_le (by linarith) le_rfl _).trans (hφ_bd τ hτ)
  obtain ⟨μ_star, C_1, C_2, hμ, hC1, hC2, hMain⟩ :=
    lemma_4_2_dbc_of_curve_cast (s := s + 1) (s₁ := 1) (by linarith) (by linarith)
      zero_le_one le_rfl (by linarith) ha0 ha1 hT hB_φ φ_r hφ_r_cont hφ_r_odd hφ_r_der hφ_r_bd
  refine ⟨μ_star, C_1, C_2, hμ, hC1, hC2, fun N hN ↦ ?_⟩
  intro μ T_dom φ_s z₀
  obtain ⟨y_r, z_r, _, hz0_r, hm⟩ := hMain N hN
  let castRS : PhaseSpace N (s + 1) 0 →L[ℝ] PhaseSpace N s 0 :=
    (phaseCast N (s + 1) 0 s 0).toLinearMap.toContinuousLinearMap
  let φ_r_s := fun τ ↦ AnalyticCircleSobolev.inclusion (by linarith : s + 1 ≤ (s + 1) + 4) le_rfl
    (φ_r τ)
  let ψa_r : ℝ → PhaseSpace N (s + 1) 0 := nlsPsiApprox N (by linarith) le_rfl a φ_r_s
  let z : ℝ → PhaseSpace N s 0 := fun t ↦ castRS (z_r t)
  let z₁ : ℝ → PhaseSpace N s 0 := fun t ↦ castRS (dbcZ1NF α y_r ψa_r t)
  let z₂ : ℝ → PhaseSpace N s 0 := fun t ↦ castRS (dbcZ2NF α y_r z_r ψa_r t)
  have hz0_eq : z 0 = z₀ := by
    dsimp only [z, castRS]
    rw [hz0_r]
    change phaseCast N (s + 1) 0 s 0 (μ • gridEmbed N (by linarith) le_rfl (φ_r_s 0)) = z₀
    rw [map_smul, phaseCast_gridEmbed N hs1 le_rfl (by linarith : s ≤ s + 1) le_rfl]
    dsimp only [z₀]; congr 2; ext k; simp [φ_r_s, φ_r, φ_s]
  refine ⟨z, z₁, z₂, hz0_eq, fun t ht ↦ ?_⟩
  obtain ⟨_, hzsk_r, _, hzder_r, hsplit_r, hz1_r, hz2_r⟩ := hm t ht
  have hzsk : IsSkewSymmetric (z t) :=
    (isSkewSymmetric_phaseCast_iff (z_r t)).2 hzsk_r
  have hzder : HasDerivAt z ((phaseSymplecticForm N s 0).hamiltonianVectorField
      (hamTotal a α β) (z t)) t := by
    dsimp only [z, castRS]; exact hasDerivAt_phaseCast_hamTotal hzder_r
  have hsplit : z t = μ • nlsZApprox N hs1 le_rfl a φ_s t + μ ^ 2 • z₁ t + μ ^ 3 • z₂ t := by
    have hsp := congrArg (phaseCast N (s + 1) 0 s 0) hsplit_r
    simp only [map_add, map_smul] at hsp
    have hza : phaseCast N (s + 1) 0 s 0 (nlsZApprox N (by linarith) le_rfl a φ_r_s t) =
        nlsZApprox N hs1 le_rfl a φ_s t := by
      rw [nlsZApprox_def, nlsZApprox_def,
        phaseCast_gridEmbed N hs1 le_rfl (by linarith : s ≤ s + 1) le_rfl]
      congr 1; ext k; simp [φ_r_s, φ_r, φ_s]
    change phaseCast N (s + 1) 0 s 0 (z_r t) =
      μ • nlsZApprox N hs1 le_rfl a φ_s t +
        μ ^ 2 • phaseCast N (s + 1) 0 s 0 (dbcZ1NF α y_r ψa_r t) +
        μ ^ 3 • phaseCast N (s + 1) 0 s 0 (dbcZ2NF α y_r z_r ψa_r t)
    simpa only [hza, φ_r_s, ψa_r] using hsp
  have hz1_bd : ‖z₁ t‖ ≤ C_1 := (norm_phaseCast_le (by linarith) le_rfl _).trans hz1_r
  have hz2_bd : ‖z₂ t‖ ≤ C_2 := by
    have hcast_norm : ∀ (u v : ℝ), u = v → ∀ w : PhaseSpace N (s + 1) 0,
        ‖phaseCast N (s + 1) 0 u 0 w‖ = ‖phaseCast N (s + 1) 0 v 0 w‖ := by
      rintro u v rfl w; rfl
    change ‖phaseCast N (s + 1) 0 s 0 (dbcZ2NF α y_r z_r ψa_r t)‖ ≤ C_2
    rw [hcast_norm s (s + 1 - 1) (by ring)]
    refine hz2_r.trans_eq ?_
    rw [sub_self, Real.rpow_zero, mul_one]
  exact ⟨hzsk, hzder, hsplit, hz1_bd, hz2_bd⟩

end Lemma42AndChi10Lip

end Papers.arxiv_0802_2211

end
