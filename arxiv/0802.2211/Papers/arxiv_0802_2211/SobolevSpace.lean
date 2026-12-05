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

public import Papers.arxiv_0802_2211.PhaseSpace
public import TauCeti.Analysis.Sobolev.Circle.Algebra
public import TauCeti.Analysis.Sobolev.Circle.Derivative
public import TauCeti.Analysis.Sobolev.Circle.OfContinuousMap

import TauCeti.Analysis.Fourier.Monomial

/-!
# Analytic Circle Sobolev Spaces, Real Trigonometric Basis, and Odd Subspace

This module formalizes the continuous analytic circle Sobolev spaces `H^{s,σ}(𝕋)` on
`𝕋 = ℝ / 2πℤ`, their canonical embedding into `TauCeti.CircleSobolev s ℂ`, their continuous
`2π`-periodic representatives for `s > 1/2`, the isometric equivalence between real trigonometric
and complex exponential Fourier coefficients, and the odd subspace `H^s_o`, under standard Lean
axioms.

## Main declarations

* `Papers.«arxiv-0802.2211».AnalyticCircleSobolev`: Fourier-coefficient Hilbert space `H^{s,σ}(𝕋)`
  with norm squared `∑' k, max 1 |k| ^ (2 s) * exp (2 σ |k|) * ‖u.coeff k‖ ^ 2`.
* `Papers.«arxiv-0802.2211».AnalyticCircleSobolev.toCircleSobolev`,
  `analyticZeroEquivCircleSobolev`: continuous embedding into `TauCeti.CircleSobolev s ℂ` for
  `σ ≥ 0` and topological linear isomorphism at `σ = 0`.
* `Papers.«arxiv-0802.2211».conjAnalytic`: continuous `ℝ`-linear complex-conjugation involution
  sending `u.coeff k` to `star (u.coeff (-k))`.
* `Papers.«arxiv-0802.2211».evalAnalytic`, `realTrigBasis`, `trigToExpCoeff`: continuous
  `2π`-periodic representative for `s > 1/2` and isometric equivalence with the real trigonometric
  Fourier basis.
* `Papers.«arxiv-0802.2211».IsOddAnalytic`, `oddProj`: odd subspace `u.coeff (-k) = -u.coeff k`
  and orthogonal projection.

## Source correspondence

* Continuous analytic Sobolev norm `(2.12)` and real trigonometric Fourier expansion
  `(2.13)`–`(2.14)` from Section 2.3.
* Odd Sobolev subspace `H^s_o` from Section 3.3.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped ENNReal Real

namespace Papers.arxiv_0802_2211

open TauCeti (CircleSobolev)

/-! ### Weights and analytic Sobolev spaces -/

/-- Exponential-Sobolev weight `max 1 |k| ^ s * exp (σ * |k|)` on `ℤ`. -/
def analyticWeight (s σ : ℝ) (k : ℤ) : ℝ :=
  sobolevWeight s σ k

theorem analyticWeight_eq_sobolevWeight (s σ : ℝ) (k : ℤ) :
    analyticWeight s σ k = sobolevWeight s σ k := by
  rfl

theorem analyticWeight_def (s σ : ℝ) (k : ℤ) :
    analyticWeight s σ k = modeBracket k ^ s * Real.exp (σ * |(k : ℝ)|) := by
  rw [analyticWeight_eq_sobolevWeight, sobolevWeight_def]

theorem abs_le_modeBracket (k : ℤ) : |(k : ℝ)| ≤ modeBracket k := by
  rw [modeBracket_def]
  exact le_max_right 1 |(k : ℝ)|

theorem modeBracket_eq_abs {k : ℤ} (hk : k ≠ 0) : modeBracket k = |(k : ℝ)| := by
  rw [modeBracket_def]
  refine max_eq_right ?_
  rw [← Int.cast_abs]
  exact_mod_cast Int.one_le_abs hk

theorem modeBracket_le_one_add (k : ℤ) : modeBracket k ≤ 1 + |(k : ℝ)| := by
  rw [modeBracket_def]
  exact max_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left zero_le_one)

theorem one_add_le_two_mul_modeBracket (k : ℤ) : 1 + |(k : ℝ)| ≤ 2 * modeBracket k := by
  linarith [one_le_modeBracket k, abs_le_modeBracket k]

theorem modeBracket_add_le (j k : ℤ) : modeBracket j ≤ modeBracket (j - k) + modeBracket k := by
  rw [modeBracket_def j]
  refine max_le (by linarith [one_le_modeBracket (j - k), one_le_modeBracket k]) ?_
  have h1 : |(j : ℝ)| ≤ |((j - k : ℤ) : ℝ)| + |(k : ℝ)| := by
    rw [Int.cast_sub]
    simpa only [sub_add_cancel] using abs_add_le ((j : ℝ) - k) k
  linarith [abs_le_modeBracket (j - k), abs_le_modeBracket k]

theorem analyticWeight_pos (s σ : ℝ) (k : ℤ) : 0 < analyticWeight s σ k := by
  rw [analyticWeight_eq_sobolevWeight]
  exact sobolevWeight_pos s σ k

theorem analyticWeight_nonneg (s σ : ℝ) (k : ℤ) : 0 ≤ analyticWeight s σ k :=
  (analyticWeight_pos s σ k).le

@[simp]
theorem analyticWeight_zero (k : ℤ) : analyticWeight 0 0 k = 1 := by
  rw [analyticWeight_eq_sobolevWeight, sobolevWeight_zero]

@[simp]
theorem analyticWeight_neg_freq (s σ : ℝ) (k : ℤ) :
    analyticWeight s σ (-k) = analyticWeight s σ k := by
  rw [analyticWeight_eq_sobolevWeight, analyticWeight_eq_sobolevWeight, sobolevWeight_neg]

theorem analyticWeight_add (s₁ s₂ σ₁ σ₂ : ℝ) (k : ℤ) :
    analyticWeight (s₁ + s₂) (σ₁ + σ₂) k =
      analyticWeight s₁ σ₁ k * analyticWeight s₂ σ₂ k := by
  simp only [analyticWeight_eq_sobolevWeight, sobolevWeight_add]

theorem analyticWeight_mul_neg (s σ : ℝ) (k : ℤ) :
    analyticWeight s σ k * analyticWeight (-s) (-σ) k = 1 := by
  rw [← analyticWeight_add, add_neg_cancel, add_neg_cancel, analyticWeight_zero]

theorem analyticWeight_le_analyticWeight {s₁ s₂ σ₁ σ₂ : ℝ} (hs : s₁ ≤ s₂) (hσ : σ₁ ≤ σ₂)
    (k : ℤ) : analyticWeight s₁ σ₁ k ≤ analyticWeight s₂ σ₂ k := by
  rw [analyticWeight_def, analyticWeight_def]
  exact mul_le_mul (Real.rpow_le_rpow_of_exponent_le (one_le_modeBracket k) hs)
    (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hσ (abs_nonneg _)))
    (Real.exp_pos _).le (Real.rpow_nonneg (modeBracket_pos k).le _)

/-- Analytic Sobolev space on the circle of Sobolev order `s` and analyticity width `σ`. -/
@[ext]
structure AnalyticCircleSobolev (s σ : ℝ) where
  /-- The `k`-th exponential Fourier coefficient. -/
  coeff : ℤ → ℂ
  /-- Square-summability of the exponentially and polynomially weighted coefficients. -/
  memℓp : Memℓp (fun k ↦ analyticWeight s σ k • coeff k) 2

namespace AnalyticCircleSobolev

variable {s t σ τ : ℝ}

instance : Zero (AnalyticCircleSobolev s σ) :=
  ⟨⟨0, by simp only [Pi.zero_apply, smul_zero]; exact zero_memℓp⟩⟩

instance : Add (AnalyticCircleSobolev s σ) :=
  ⟨fun u v ↦ ⟨u.coeff + v.coeff, by
    convert u.memℓp.add v.memℓp using 1; ext k; simp [smul_add]⟩⟩

instance : Neg (AnalyticCircleSobolev s σ) :=
  ⟨fun u ↦ ⟨-u.coeff, by convert u.memℓp.neg using 1; ext k; simp⟩⟩

instance : Sub (AnalyticCircleSobolev s σ) :=
  ⟨fun u v ↦ ⟨u.coeff - v.coeff, by
    convert u.memℓp.sub v.memℓp using 1; ext k; simp [smul_sub]⟩⟩

instance : SMul ℂ (AnalyticCircleSobolev s σ) :=
  ⟨fun c u ↦ ⟨c • u.coeff, by
    convert u.memℓp.const_smul c using 1; ext k; simp; ring⟩⟩

@[simp] theorem coeff_zero : (0 : AnalyticCircleSobolev s σ).coeff = 0 := by rfl
@[simp] theorem coeff_add (u v : AnalyticCircleSobolev s σ) :
    (u + v).coeff = u.coeff + v.coeff := by rfl
@[simp] theorem coeff_neg (u : AnalyticCircleSobolev s σ) : (-u).coeff = -u.coeff := by rfl
@[simp] theorem coeff_sub (u v : AnalyticCircleSobolev s σ) :
    (u - v).coeff = u.coeff - v.coeff := by rfl
@[simp] theorem coeff_smul (c : ℂ) (u : AnalyticCircleSobolev s σ) :
    (c • u).coeff = c • u.coeff := by rfl

instance : AddCommGroup (AnalyticCircleSobolev s σ) where
  add_assoc _ _ _ := by ext k; simp [add_assoc]
  zero_add _ := by ext k; simp
  add_zero _ := by ext k; simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := by ext k; simp
  add_comm _ _ := by ext k; simp [add_comm]

instance : Module ℂ (AnalyticCircleSobolev s σ) where
  one_smul _ := by ext k; simp
  mul_smul _ _ _ := by ext k; simp [mul_assoc]
  smul_zero _ := by ext k; simp
  smul_add _ _ _ := by ext k; simp [mul_add]
  add_smul _ _ _ := by ext k; simp [add_mul]
  zero_smul _ := by ext k; simp

private def ofℓ2 (f : lp (fun _ : ℤ ↦ ℂ) 2) : AnalyticCircleSobolev s σ where
  coeff k := analyticWeight (-s) (-σ) k • f k
  memℓp := by
    convert lp.memℓp f using 1
    ext k
    simp only [Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, analyticWeight_mul_neg,
      Complex.ofReal_one, one_mul]

/-- Linear equivalence with `ℓ²(ℤ, ℂ)` via the analytic Sobolev weights. -/
def toℓ2 : AnalyticCircleSobolev s σ ≃ₗ[ℂ] lp (fun _ : ℤ ↦ ℂ) 2 where
  toFun u := ⟨fun k ↦ analyticWeight s σ k • u.coeff k, u.memℓp⟩
  map_add' _ _ := by ext k; exact smul_add _ _ _
  map_smul' c u := by
    ext k
    exact smul_comm (analyticWeight s σ k) c (u.coeff k)
  invFun := ofℓ2
  left_inv u := by
    ext k
    simp only [ofℓ2, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul]
    rw [mul_comm (analyticWeight (-s) (-σ) k), analyticWeight_mul_neg]
    simp
  right_inv f := by
    ext k
    simp only [ofℓ2, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
      analyticWeight_mul_neg, Complex.ofReal_one, one_mul]

@[simp]
theorem toℓ2_apply (u : AnalyticCircleSobolev s σ) (k : ℤ) :
    toℓ2 u k = analyticWeight s σ k • u.coeff k := by
  rfl

@[simp]
theorem coeff_toℓ2_symm (f : lp (fun _ : ℤ ↦ ℂ) 2) (k : ℤ) :
    ((toℓ2 (s := s) (σ := σ)).symm f).coeff k = analyticWeight (-s) (-σ) k • f k := by
  rfl

instance : NormedAddCommGroup (AnalyticCircleSobolev s σ) :=
  NormedAddCommGroup.induced _ _ (toℓ2 : AnalyticCircleSobolev s σ ≃ₗ[ℂ] _) toℓ2.injective

instance : NormedSpace ℂ (AnalyticCircleSobolev s σ) :=
  NormedSpace.induced ℂ _ _ (toℓ2 : AnalyticCircleSobolev s σ ≃ₗ[ℂ] _)

@[simp]
theorem coeff_real_smul (c : ℝ) (u : AnalyticCircleSobolev s σ) :
    (c • u).coeff = c • u.coeff := by
  ext k
  rw [← Complex.coe_smul c u, coeff_smul, Pi.smul_apply, Pi.smul_apply, Complex.coe_smul]

@[simp]
theorem norm_toℓ2 (u : AnalyticCircleSobolev s σ) : ‖toℓ2 u‖ = ‖u‖ := by
  rfl

/-- Isometric equivalence between `AnalyticCircleSobolev s σ` and `ℓ²(ℤ, ℂ)`. -/
def toℓ2ₗᵢ : AnalyticCircleSobolev s σ ≃ₗᵢ[ℂ] lp (fun _ : ℤ ↦ ℂ) 2 :=
  { toℓ2 with norm_map' _ := rfl }

@[simp]
theorem toℓ2ₗᵢ_toLinearEquiv :
    (toℓ2ₗᵢ (s := s) (σ := σ)).toLinearEquiv = toℓ2 := by
  rfl

@[simp]
theorem toℓ2ₗᵢ_apply (u : AnalyticCircleSobolev s σ) (k : ℤ) :
    toℓ2ₗᵢ u k = analyticWeight s σ k • u.coeff k := by
  rfl

@[simp]
theorem coeff_toℓ2ₗᵢ_symm (f : lp (fun _ : ℤ ↦ ℂ) 2) (k : ℤ) :
    ((toℓ2ₗᵢ (s := s) (σ := σ)).symm f).coeff k = analyticWeight (-s) (-σ) k • f k := by
  rfl

instance : CompleteSpace (AnalyticCircleSobolev s σ) :=
  (toℓ2ₗᵢ (s := s) (σ := σ)).toIsometryEquiv.completeSpace_iff.2 inferInstance

instance : InnerProductSpace ℂ (AnalyticCircleSobolev s σ) :=
  InnerProductSpace.induced (toℓ2 : AnalyticCircleSobolev s σ ≃ₗ[ℂ] _)

theorem memℓp_iff (c : ℤ → ℂ) :
    Memℓp (fun k ↦ analyticWeight s σ k • c k) 2 ↔
      Summable fun k ↦ (analyticWeight s σ k * ‖c k‖) ^ 2 := by
  rw [memℓp_gen_iff (by norm_num)]
  simp [Real.norm_of_nonneg (analyticWeight_nonneg s σ _)]

theorem hasSum_sq_weight_mul_norm_coeff (u : AnalyticCircleSobolev s σ) :
    HasSum (fun k ↦ (analyticWeight s σ k * ‖u.coeff k‖) ^ 2) (‖u‖ ^ 2) := by
  have h := lp.hasSum_norm (p := 2) (by norm_num) (toℓ2 u)
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two, toℓ2_apply, norm_smul,
    Real.norm_of_nonneg (analyticWeight_nonneg s σ _), norm_toℓ2] using h

theorem hasSum_norm_sq (u : AnalyticCircleSobolev s σ) :
    HasSum (fun k ↦ analyticWeight (2 * s) (2 * σ) k * ‖u.coeff k‖ ^ 2) (‖u‖ ^ 2) := by
  convert hasSum_sq_weight_mul_norm_coeff u using 2 with k
  rw [two_mul s, two_mul σ, analyticWeight_add]
  ring

theorem norm_sq_eq (u : AnalyticCircleSobolev s σ) :
    ‖u‖ ^ 2 = ∑' k : ℤ, analyticWeight (2 * s) (2 * σ) k * ‖u.coeff k‖ ^ 2 :=
  (hasSum_norm_sq u).tsum_eq.symm

theorem norm_sq_eq_tsum (u : AnalyticCircleSobolev s σ) :
    ‖u‖ ^ 2 = ∑' k : ℤ, modeBracket k ^ (2 * s) * Real.exp (2 * σ * |(k : ℝ)|) * ‖u.coeff k‖ ^ 2 :=
  by simpa only [analyticWeight_def] using norm_sq_eq u

theorem norm_le_of_forall_le {u : AnalyticCircleSobolev s σ} {v : AnalyticCircleSobolev t τ} {C : ℝ}
    (h : ∀ k, analyticWeight t τ k * ‖v.coeff k‖ ≤ C * (analyticWeight s σ k * ‖u.coeff k‖)) :
    ‖v‖ ≤ C * ‖u‖ := by
  rcases lt_or_ge C 0 with hC | hC
  · have hx (k : ℤ) : analyticWeight s σ k * ‖u.coeff k‖ = 0 := by
      have := (mul_nonneg (analyticWeight_nonneg t τ k) (norm_nonneg (v.coeff k))).trans (h k)
      nlinarith [mul_nonneg (analyticWeight_nonneg s σ k) (norm_nonneg (u.coeff k))]
    have hy (k : ℤ) : analyticWeight t τ k * ‖v.coeff k‖ = 0 :=
      le_antisymm (by simpa [hx k] using h k)
        (mul_nonneg (analyticWeight_nonneg t τ k) (norm_nonneg _))
    have h0 {r s' σ' : ℝ} {a : AnalyticCircleSobolev s' σ'}
        (ha : ∀ k, analyticWeight s' σ' k * ‖a.coeff k‖ = 0)
        (hs : HasSum (fun k ↦ (analyticWeight s' σ' k * ‖a.coeff k‖) ^ 2) (r ^ 2)) : r = 0 :=
      pow_eq_zero_iff two_ne_zero |>.1 (hs.unique (by simp [ha]))
    rw [h0 hx (hasSum_sq_weight_mul_norm_coeff u), h0 hy (hasSum_sq_weight_mul_norm_coeff v)]
    simp
  · have hle : ‖v‖ ^ 2 ≤ (C * ‖u‖) ^ 2 := by
      rw [mul_pow]
      refine hasSum_le (fun k ↦ ?_) (hasSum_sq_weight_mul_norm_coeff v)
        ((hasSum_sq_weight_mul_norm_coeff u).mul_left (C ^ 2))
      rw [← mul_pow]
      exact pow_le_pow_left₀ (mul_nonneg (analyticWeight_nonneg t τ k) (norm_nonneg _)) (h k) 2
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hle

theorem memℓp_of_forall_le {u : AnalyticCircleSobolev s σ} {c : ℤ → ℂ} {C : ℝ}
    (h : ∀ k, analyticWeight t τ k * ‖c k‖ ≤ C * (analyticWeight s σ k * ‖u.coeff k‖)) :
    Memℓp (fun k ↦ analyticWeight t τ k • c k) 2 := by
  refine (u.memℓp.const_smul C).mono' fun k ↦ ?_
  simp only [Pi.smul_apply, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (analyticWeight_nonneg _ _ _)]
  exact (h k).trans (mul_le_mul_of_nonneg_right (le_abs_self C)
    (mul_nonneg (analyticWeight_nonneg s σ k) (norm_nonneg _)))

theorem norm_coeff_le (u : AnalyticCircleSobolev s σ) (k : ℤ) :
    ‖u.coeff k‖ ≤ analyticWeight (-s) (-σ) k * ‖u‖ := by
  have h := lp.norm_apply_le_norm (by norm_num) (toℓ2 u) k
  simp only [toℓ2_apply, norm_smul, Real.norm_of_nonneg (analyticWeight_nonneg s σ k),
    norm_toℓ2] at h
  change analyticWeight s σ k * ‖u.coeff k‖ ≤ ‖u‖ at h
  calc ‖u.coeff k‖ = analyticWeight (-s) (-σ) k * (analyticWeight s σ k * ‖u.coeff k‖) := by
        rw [← mul_assoc, mul_comm (analyticWeight (-s) (-σ) k), analyticWeight_mul_neg, one_mul]
    _ ≤ analyticWeight (-s) (-σ) k * ‖u‖ := by
        gcongr; exact analyticWeight_nonneg (-s) (-σ) k

/-- Continuous inclusion between analytic Sobolev spaces when `t ≤ s` and `τ ≤ σ`. -/
def inclusion (hs : t ≤ s) (hσ : τ ≤ σ) :
    AnalyticCircleSobolev s σ →L[ℂ] AnalyticCircleSobolev t τ :=
  LinearMap.mkContinuous
    { toFun u := ⟨u.coeff, memℓp_of_forall_le fun k ↦ by
        rw [one_mul]
        exact mul_le_mul_of_nonneg_right (analyticWeight_le_analyticWeight hs hσ k) (norm_nonneg _)⟩
      map_add' _ _ := by ext; rfl
      map_smul' _ _ := by ext; rfl }
    1 fun u ↦ norm_le_of_forall_le fun k ↦ by
      rw [one_mul]
      exact mul_le_mul_of_nonneg_right (analyticWeight_le_analyticWeight hs hσ k) (norm_nonneg _)

@[simp]
theorem coeff_inclusion (hs : t ≤ s) (hσ : τ ≤ σ) (u : AnalyticCircleSobolev s σ) :
    (inclusion hs hσ u).coeff = u.coeff := by
  rfl

theorem norm_inclusion_le (hs : t ≤ s) (hσ : τ ≤ σ) (u : AnalyticCircleSobolev s σ) :
    ‖inclusion hs hσ u‖ ≤ ‖u‖ := by
  simpa only [one_mul] using norm_le_of_forall_le (v := inclusion hs hσ u) (u := u) (C := 1) fun k ↦
    by rw [one_mul, coeff_inclusion]
       exact mul_le_mul_of_nonneg_right (analyticWeight_le_analyticWeight hs hσ k) (norm_nonneg _)

private def derivAux (h : s + 1 ≤ t) (u : AnalyticCircleSobolev t σ) :
    AnalyticCircleSobolev s σ where
  coeff k := (Complex.I * k) * u.coeff k
  memℓp := memℓp_of_forall_le (C := 1) fun k ↦ by
    rw [one_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    calc analyticWeight s σ k * |(k : ℝ)|
        ≤ analyticWeight s σ k * modeBracket k :=
          mul_le_mul_of_nonneg_left (abs_le_modeBracket k) (analyticWeight_nonneg s σ k)
      _ = analyticWeight (s + 1) σ k := by
          have h1 := analyticWeight_add s 1 σ 0 k
          rw [add_zero] at h1
          rw [h1, analyticWeight_def 1 0 k, Real.rpow_one, zero_mul, Real.exp_zero, mul_one]
      _ ≤ analyticWeight t σ k := analyticWeight_le_analyticWeight h le_rfl k

/-- Continuous derivative operator `H^{s+1, σ} → H^{s, σ}` multiplying `u.coeff k` by `i k`. -/
def deriv (h : s + 1 ≤ t) : AnalyticCircleSobolev t σ →L[ℂ] AnalyticCircleSobolev s σ :=
  LinearMap.mkContinuous
    { toFun := derivAux h
      map_add' _ _ := by ext k; simp [derivAux, mul_add]
      map_smul' _ _ := by ext k; simp [derivAux]; ring }
    1 fun u ↦ norm_le_of_forall_le fun k ↦ by
      dsimp [derivAux]
      rw [one_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      calc analyticWeight s σ k * |(k : ℝ)|
          ≤ analyticWeight s σ k * modeBracket k :=
            mul_le_mul_of_nonneg_left (abs_le_modeBracket k) (analyticWeight_nonneg s σ k)
        _ = analyticWeight (s + 1) σ k := by
            have h1 := analyticWeight_add s 1 σ 0 k
            rw [add_zero] at h1
            rw [h1, analyticWeight_def 1 0 k, Real.rpow_one, zero_mul, Real.exp_zero, mul_one]
        _ ≤ analyticWeight t σ k := analyticWeight_le_analyticWeight h le_rfl k

@[simp]
theorem coeff_deriv (h : s + 1 ≤ t) (u : AnalyticCircleSobolev t σ) (k : ℤ) :
    (deriv h u).coeff k = (Complex.I * k) * u.coeff k := by
  rfl

theorem norm_deriv_le (h : s + 1 ≤ t) (u : AnalyticCircleSobolev t σ) :
    ‖deriv h u‖ ≤ ‖u‖ := by
  simpa only [one_mul] using norm_le_of_forall_le (v := deriv h u) (u := u) (C := 1) fun k ↦ by
    rw [one_mul, coeff_deriv, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast,
      ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    calc analyticWeight s σ k * |(k : ℝ)|
        ≤ analyticWeight s σ k * modeBracket k :=
          mul_le_mul_of_nonneg_left (abs_le_modeBracket k) (analyticWeight_nonneg s σ k)
      _ = analyticWeight (s + 1) σ k := by
          have h1 := analyticWeight_add s 1 σ 0 k
          rw [add_zero] at h1
          rw [h1, analyticWeight_def 1 0 k, Real.rpow_one, zero_mul, Real.exp_zero, mul_one]
      _ ≤ analyticWeight t σ k := analyticWeight_le_analyticWeight h le_rfl k

theorem circleWeight_le_analyticWeight (s : ℝ) {σ : ℝ} (hσ : 0 ≤ σ) (k : ℤ) :
    CircleSobolev.weight s k ≤ (2 : ℝ) ^ max s 0 * analyticWeight s σ k := by
  have hexp : 1 ≤ Real.exp (σ * |(k : ℝ)|) := Real.one_le_exp (mul_nonneg hσ (abs_nonneg _))
  rcases le_or_gt 0 s with hs | hs
  · rw [max_eq_left hs, CircleSobolev.weight_def, analyticWeight_def]
    calc (1 + |(k : ℝ)|) ^ s ≤ (2 * modeBracket k) ^ s :=
          Real.rpow_le_rpow (by positivity) (one_add_le_two_mul_modeBracket k) hs
      _ = 2 ^ s * modeBracket k ^ s := Real.mul_rpow zero_le_two (modeBracket_pos k).le
      _ ≤ 2 ^ s * (modeBracket k ^ s * Real.exp (σ * |(k : ℝ)|)) := by
          gcongr; exact le_mul_of_one_le_right (Real.rpow_nonneg (modeBracket_pos k).le _) hexp
  · rw [max_eq_right hs.le, Real.rpow_zero, one_mul, CircleSobolev.weight_def, analyticWeight_def]
    calc (1 + |(k : ℝ)|) ^ s ≤ modeBracket k ^ s :=
          Real.rpow_le_rpow_of_nonpos (modeBracket_pos k) (modeBracket_le_one_add k) hs.le
      _ ≤ modeBracket k ^ s * Real.exp (σ * |(k : ℝ)|) :=
          le_mul_of_one_le_right (Real.rpow_nonneg (modeBracket_pos k).le _) hexp

theorem analyticWeight_zero_le_circleWeight (s : ℝ) (k : ℤ) :
    analyticWeight s 0 k ≤ (2 : ℝ) ^ max (-s) 0 * CircleSobolev.weight s k := by
  rw [analyticWeight_def, zero_mul, Real.exp_zero, mul_one, CircleSobolev.weight_def]
  rcases le_or_gt 0 s with hs | hs
  · rw [max_eq_right (neg_nonpos.2 hs), Real.rpow_zero, one_mul]
    exact Real.rpow_le_rpow (modeBracket_pos k).le (modeBracket_le_one_add k) hs
  · rw [max_eq_left (neg_nonneg.2 hs.le)]
    calc modeBracket k ^ s = 2 ^ (-s) * (2 * modeBracket k) ^ s := by
          rw [Real.mul_rpow zero_le_two (modeBracket_pos k).le, ← mul_assoc,
            ← Real.rpow_add two_pos, neg_add_cancel, Real.rpow_zero, one_mul]
      _ ≤ 2 ^ (-s) * (1 + |(k : ℝ)|) ^ s :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos (by positivity) (one_add_le_two_mul_modeBracket k) hs.le)
            (Real.rpow_nonneg zero_le_two _)

private def toCircleSobolevAux {s σ : ℝ} (hσ : 0 ≤ σ) (u : AnalyticCircleSobolev s σ) :
    CircleSobolev s ℂ where
  coeff := u.coeff
  memℓp_weight_smul_coeff := (u.memℓp.const_smul ((2 : ℝ) ^ max s 0)).mono' fun k ↦ by
    simp only [Pi.smul_apply, norm_smul,
      Real.norm_of_nonneg (by positivity : 0 ≤ (2 : ℝ) ^ max s 0),
      Real.norm_of_nonneg (CircleSobolev.weight_nonneg s k),
      Real.norm_of_nonneg (analyticWeight_nonneg s σ k), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (circleWeight_le_analyticWeight s hσ k) (norm_nonneg _)

/-- Continuous inclusion from `AnalyticCircleSobolev s σ` into `TauCeti.CircleSobolev s ℂ`. -/
def toCircleSobolev {s σ : ℝ} (hσ : 0 ≤ σ) :
    AnalyticCircleSobolev s σ →L[ℂ] CircleSobolev s ℂ :=
  LinearMap.mkContinuous
    { toFun := toCircleSobolevAux hσ
      map_add' _ _ := by ext; rfl
      map_smul' _ _ := by ext; rfl }
    ((2 : ℝ) ^ max s 0) fun u ↦ by
      have hsq : ‖toCircleSobolevAux hσ u‖ ^ 2 ≤ ((2 : ℝ) ^ max s 0 * ‖u‖) ^ 2 := by
        rw [mul_pow]
        refine hasSum_le (fun k ↦ ?_) (CircleSobolev.hasSum_sq_weight_mul_norm_coeff _)
          ((hasSum_sq_weight_mul_norm_coeff u).mul_left (((2 : ℝ) ^ max s 0) ^ 2))
        rw [← mul_pow]
        refine pow_le_pow_left₀ (mul_nonneg (CircleSobolev.weight_nonneg s k) (norm_nonneg _)) ?_ 2
        simpa [toCircleSobolevAux, mul_assoc] using
          mul_le_mul_of_nonneg_right (circleWeight_le_analyticWeight s hσ k)
            (norm_nonneg (u.coeff k))
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsq

@[simp]
theorem coeff_toCircleSobolev {s σ : ℝ} (hσ : 0 ≤ σ) (u : AnalyticCircleSobolev s σ) :
    (toCircleSobolev hσ u).coeff = u.coeff := by
  rfl

theorem norm_toCircleSobolev_le {s σ : ℝ} (hσ : 0 ≤ σ) (u : AnalyticCircleSobolev s σ) :
    ‖toCircleSobolev hσ u‖ ≤ (2 : ℝ) ^ max s 0 * ‖u‖ := by
  have hsq : ‖toCircleSobolev hσ u‖ ^ 2 ≤ ((2 : ℝ) ^ max s 0 * ‖u‖) ^ 2 := by
    rw [mul_pow]
    refine hasSum_le (fun k ↦ ?_) (CircleSobolev.hasSum_sq_weight_mul_norm_coeff _)
      ((hasSum_sq_weight_mul_norm_coeff u).mul_left (((2 : ℝ) ^ max s 0) ^ 2))
    rw [← mul_pow, coeff_toCircleSobolev]
    refine pow_le_pow_left₀ (mul_nonneg (CircleSobolev.weight_nonneg s k) (norm_nonneg _)) ?_ 2
    simpa [mul_assoc] using
      mul_le_mul_of_nonneg_right (circleWeight_le_analyticWeight s hσ k) (norm_nonneg (u.coeff k))
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsq

private def ofCircleSobolevAux (s : ℝ) (a : CircleSobolev s ℂ) : AnalyticCircleSobolev s 0 where
  coeff := a.coeff
  memℓp := (a.memℓp_weight_smul_coeff.const_smul ((2 : ℝ) ^ max (-s) 0)).mono' fun k ↦ by
    simp only [Pi.smul_apply, norm_smul,
      Real.norm_of_nonneg (by positivity : 0 ≤ (2 : ℝ) ^ max (-s) 0),
      Real.norm_of_nonneg (CircleSobolev.weight_nonneg s k),
      Real.norm_of_nonneg (analyticWeight_nonneg s 0 k), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (analyticWeight_zero_le_circleWeight s k) (norm_nonneg _)

private def ofCircleSobolev (s : ℝ) : CircleSobolev s ℂ →L[ℂ] AnalyticCircleSobolev s 0 :=
  LinearMap.mkContinuous
    { toFun := ofCircleSobolevAux s
      map_add' _ _ := by ext; rfl
      map_smul' _ _ := by ext; rfl }
    ((2 : ℝ) ^ max (-s) 0) fun a ↦ by
      have hsq : ‖ofCircleSobolevAux s a‖ ^ 2 ≤ ((2 : ℝ) ^ max (-s) 0 * ‖a‖) ^ 2 := by
        rw [mul_pow]
        refine hasSum_le (fun k ↦ ?_) (hasSum_sq_weight_mul_norm_coeff _)
          ((CircleSobolev.hasSum_sq_weight_mul_norm_coeff a).mul_left
            (((2 : ℝ) ^ max (-s) 0) ^ 2))
        rw [← mul_pow]
        refine pow_le_pow_left₀ (mul_nonneg (analyticWeight_nonneg s 0 k) (norm_nonneg _)) ?_ 2
        simpa [ofCircleSobolevAux, mul_assoc] using
          mul_le_mul_of_nonneg_right (analyticWeight_zero_le_circleWeight s k)
            (norm_nonneg (a.coeff k))
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsq

/-- Topological linear equivalence between `AnalyticCircleSobolev s 0` and
`TauCeti.CircleSobolev s ℂ`. -/
def analyticZeroEquivCircleSobolev {s : ℝ} :
    AnalyticCircleSobolev s 0 ≃L[ℂ] CircleSobolev s ℂ :=
  ContinuousLinearEquiv.equivOfInverse (toCircleSobolev le_rfl) (ofCircleSobolev s)
    (fun _ ↦ by ext; rfl) (fun _ ↦ by ext; rfl)

@[simp]
theorem coe_analyticZeroEquivCircleSobolev {s : ℝ} :
    (analyticZeroEquivCircleSobolev (s := s) : AnalyticCircleSobolev s 0 →L[ℂ] CircleSobolev s ℂ) =
      toCircleSobolev le_rfl := by
  rfl

@[simp]
theorem coeff_analyticZeroEquivCircleSobolev_symm {s : ℝ} (a : CircleSobolev s ℂ) :
    (analyticZeroEquivCircleSobolev (s := s).symm a).coeff = a.coeff := by
  rfl

/-- Single Fourier mode in `AnalyticCircleSobolev s σ`. -/
def single (k : ℤ) (c : ℂ) : AnalyticCircleSobolev s σ :=
  ⟨Pi.single k c, by
    convert lp.memℓp (lp.single (E := fun _ : ℤ ↦ ℂ) 2 k (analyticWeight s σ k • c)) using 1
    ext m
    rcases eq_or_ne m k with rfl | hm
    · simp
    · simp [hm]⟩

@[simp]
theorem coeff_single (k : ℤ) (c : ℂ) :
    (single (s := s) (σ := σ) k c).coeff = Pi.single k c := by
  rfl

end AnalyticCircleSobolev

open AnalyticCircleSobolev

private def conjAnalyticAux {s σ : ℝ} (u : AnalyticCircleSobolev s σ) :
    AnalyticCircleSobolev s σ where
  coeff k := star (u.coeff (-k))
  memℓp := (AnalyticCircleSobolev.memℓp_iff _).2 <| by
    have hs1 := (hasSum_sq_weight_mul_norm_coeff u).summable
    convert hs1.comp_injective neg_injective using 2 with k
    simp

/-- Continuous `ℝ`-linear complex-conjugation operator on `AnalyticCircleSobolev s σ`, sending
`u.coeff k` to `star (u.coeff (-k))`. -/
def conjAnalytic {s σ : ℝ} : AnalyticCircleSobolev s σ →L[ℝ] AnalyticCircleSobolev s σ :=
  LinearMap.mkContinuous
    { toFun := conjAnalyticAux
      map_add' u v := by ext k; simp [conjAnalyticAux]
      map_smul' c u := by ext k; simp [conjAnalyticAux, coeff_real_smul] }
    1 fun u ↦ by
      have hsq : ‖conjAnalyticAux u‖ ^ 2 ≤ (1 * ‖u‖) ^ 2 := by
        rw [one_mul, AnalyticCircleSobolev.norm_sq_eq, AnalyticCircleSobolev.norm_sq_eq,
          ← (Equiv.neg ℤ).tsum_eq]
        exact le_of_eq (tsum_congr fun k ↦ by simp [conjAnalyticAux])
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsq

@[simp]
theorem coeff_conjAnalytic {s σ : ℝ} (u : AnalyticCircleSobolev s σ) (k : ℤ) :
    (conjAnalytic u).coeff k = star (u.coeff (-k)) := by
  rfl

@[simp]
theorem conjAnalytic_conjAnalytic {s σ : ℝ} (u : AnalyticCircleSobolev s σ) :
    conjAnalytic (conjAnalytic u) = u := by
  ext k; simp

theorem conjAnalytic_smul {s σ : ℝ} (c : ℂ) (u : AnalyticCircleSobolev s σ) :
    conjAnalytic (c • u) = star c • conjAnalytic u := by
  ext k; simp

@[simp]
theorem norm_conjAnalytic {s σ : ℝ} (u : AnalyticCircleSobolev s σ) :
    ‖conjAnalytic u‖ = ‖u‖ := by
  have hsq : ‖conjAnalytic u‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [AnalyticCircleSobolev.norm_sq_eq, AnalyticCircleSobolev.norm_sq_eq,
      ← (Equiv.neg ℤ).tsum_eq]
    exact tsum_congr fun k ↦ by simp
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 hsq

/-! ### Continuous representative, real trigonometric basis, and odd subspace -/

theorem fact_two_pi_pos : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- Continuous `2π`-periodic representative of `u : AnalyticCircleSobolev s σ` for `s > 1/2`. -/
def evalAnalytic {s σ : ℝ} (hs : 1 / 2 < s) (hσ : 0 ≤ σ)
    (u : AnalyticCircleSobolev s σ) (x : ℝ) : ℂ :=
  have := fact_two_pi_pos
  CircleSobolev.toContinuousMap (2 * Real.pi) hs (toCircleSobolev hσ u)
    (x : AddCircle (2 * Real.pi))

theorem evalAnalytic_def {s σ : ℝ} (hs : 1 / 2 < s) (hσ : 0 ≤ σ)
    (u : AnalyticCircleSobolev s σ) (x : ℝ) :
    evalAnalytic hs hσ u x =
      (have := fact_two_pi_pos
       CircleSobolev.toContinuousMap (2 * Real.pi) hs (toCircleSobolev hσ u)
         (x : AddCircle (2 * Real.pi))) := by
  rfl

@[simp]
theorem evalAnalytic_zero {s σ : ℝ} (hs : 1 / 2 < s) (hσ : 0 ≤ σ) (x : ℝ) :
    evalAnalytic hs hσ (0 : AnalyticCircleSobolev s σ) x = 0 := by
  have := fact_two_pi_pos
  simp [evalAnalytic]

@[simp]
theorem evalAnalytic_add {s σ : ℝ} (hs : 1 / 2 < s) (hσ : 0 ≤ σ)
    (u v : AnalyticCircleSobolev s σ) (x : ℝ) :
    evalAnalytic hs hσ (u + v) x = evalAnalytic hs hσ u x + evalAnalytic hs hσ v x := by
  have := fact_two_pi_pos
  simp [evalAnalytic]

@[simp]
theorem evalAnalytic_neg {s σ : ℝ} (hs : 1 / 2 < s) (hσ : 0 ≤ σ)
    (u : AnalyticCircleSobolev s σ) (x : ℝ) :
    evalAnalytic hs hσ (-u) x = -evalAnalytic hs hσ u x := by
  have := fact_two_pi_pos
  simp [evalAnalytic]

@[simp]
theorem evalAnalytic_sub {s σ : ℝ} (hs : 1 / 2 < s) (hσ : 0 ≤ σ)
    (u v : AnalyticCircleSobolev s σ) (x : ℝ) :
    evalAnalytic hs hσ (u - v) x = evalAnalytic hs hσ u x - evalAnalytic hs hσ v x := by
  have := fact_two_pi_pos
  simp [evalAnalytic]

@[simp]
theorem evalAnalytic_smul {s σ : ℝ} (hs : 1 / 2 < s) (hσ : 0 ≤ σ)
    (c : ℂ) (u : AnalyticCircleSobolev s σ) (x : ℝ) :
    evalAnalytic hs hσ (c • u) x = c * evalAnalytic hs hσ u x := by
  have := fact_two_pi_pos
  simp [evalAnalytic]

@[simp]
theorem evalAnalytic_real_smul {s σ : ℝ} (hs : 1 / 2 < s) (hσ : 0 ≤ σ)
    (c : ℝ) (u : AnalyticCircleSobolev s σ) (x : ℝ) :
    evalAnalytic hs hσ (c • u) x = c * evalAnalytic hs hσ u x := by
  rw [← Complex.coe_smul c u, evalAnalytic_smul]

@[simp]
theorem evalAnalytic_inclusion {t s τ σ : ℝ} (ht : 1 / 2 < t) (hs : t ≤ s)
    (hτ : 0 ≤ τ) (hσ : τ ≤ σ) (u : AnalyticCircleSobolev s σ) (x : ℝ) :
    evalAnalytic ht hτ (inclusion hs hσ u) x =
      evalAnalytic (ht.trans_le hs) (hτ.trans hσ) u x := by
  have := fact_two_pi_pos
  simp only [evalAnalytic, CircleSobolev.toContinuousMap_apply, coeff_toCircleSobolev,
    coeff_inclusion]

theorem evalAnalytic_periodic {s σ : ℝ} (hs : 1 / 2 < s) (hσ : 0 ≤ σ)
    (u : AnalyticCircleSobolev s σ) : Function.Periodic (evalAnalytic hs hσ u) (2 * Real.pi) :=
  fun x ↦ by simp [evalAnalytic]

theorem continuous_evalAnalytic {s σ : ℝ} (hs : 1 / 2 < s) (hσ : 0 ≤ σ)
    (u : AnalyticCircleSobolev s σ) : Continuous (evalAnalytic hs hσ u) :=
  have := fact_two_pi_pos
  (CircleSobolev.toContinuousMap (2 * Real.pi) hs (toCircleSobolev hσ u)).continuous.comp
    (AddCircle.continuous_mk' _)

private theorem fourier_two_pi_coe (k : ℤ) (x : ℝ) :
    fourier k (x : AddCircle (2 * Real.pi)) = Complex.exp (Complex.I * k * x) := by
  rw [fourier_coe_apply]
  congr 1
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  push_cast
  field_simp

theorem hasSum_evalAnalytic {s σ : ℝ} (hs : 1 / 2 < s) (hσ : 0 ≤ σ)
    (u : AnalyticCircleSobolev s σ) (x : ℝ) :
    HasSum (fun k : ℤ ↦ u.coeff k * Complex.exp (Complex.I * k * x)) (evalAnalytic hs hσ u x) := by
  have := fact_two_pi_pos
  have h := (CircleSobolev.hasSum_toContinuousMap (2 * Real.pi) hs (toCircleSobolev hσ u)).mapL
    (ContinuousMap.evalCLM ℂ (x : AddCircle (2 * Real.pi)))
  refine h.congr_fun fun k ↦ ?_
  simp only [ContinuousMap.evalCLM_apply, smul_eq_mul, ContinuousMap.mul_apply,
    ContinuousMap.const_apply, coeff_toCircleSobolev, fourier_two_pi_coe]
  ring

theorem evalAnalytic_eq_tsum {s σ : ℝ} (hs : 1 / 2 < s) (hσ : 0 ≤ σ)
    (u : AnalyticCircleSobolev s σ) (x : ℝ) :
    evalAnalytic hs hσ u x = ∑' k : ℤ, u.coeff k * Complex.exp (Complex.I * k * x) :=
  (hasSum_evalAnalytic hs hσ u x).tsum_eq.symm

@[simp]
theorem evalAnalytic_conjAnalytic {s σ : ℝ} (hs : 1 / 2 < s) (hσ : 0 ≤ σ)
    (u : AnalyticCircleSobolev s σ) (x : ℝ) :
    evalAnalytic hs hσ (conjAnalytic u) x = star (evalAnalytic hs hσ u x) := by
  have h1 := (hasSum_evalAnalytic hs hσ u x).mapL Complex.conjCLE.toContinuousLinearMap
  have h2 := (Equiv.neg ℤ).hasSum_iff.2 h1
  have h3 : HasSum (fun k : ℤ ↦ (conjAnalytic u).coeff k * Complex.exp (Complex.I * k * x))
      (star (evalAnalytic hs hσ u x)) := by
    refine h2.congr_fun fun k ↦ ?_
    simp only [Function.comp_apply, Equiv.neg_apply, ContinuousLinearEquiv.coe_coe,
      Complex.conjCLE_apply, map_mul, ← Complex.exp_conj, Complex.conj_I,
      Complex.conj_ofReal, map_intCast, Int.cast_neg, coeff_conjAnalytic, Complex.star_def]
    congr 2
    ring
  exact (hasSum_evalAnalytic hs hσ (conjAnalytic u) x).unique h3

theorem hasDerivAt_evalAnalytic {s t : ℝ} (hs : 1 / 2 < s) (hst : s + 1 ≤ t)
    (u : AnalyticCircleSobolev t 0) (x : ℝ) :
    HasDerivAt (evalAnalytic (hs.trans_le (by linarith)) le_rfl u)
      (evalAnalytic hs le_rfl (deriv hst u) x) x := by
  have := fact_two_pi_pos
  have h := CircleSobolev.hasDerivAt_toContinuousMap (2 * Real.pi) hs hst
    (toCircleSobolev le_rfl u) x
  have hder : CircleSobolev.derivative (2 * Real.pi) hst (toCircleSobolev le_rfl u) =
      toCircleSobolev le_rfl (deriv hst u) := CircleSobolev.ext (funext fun k ↦ by
    simp only [CircleSobolev.coeff_derivative, coeff_toCircleSobolev, coeff_deriv, smul_eq_mul]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
    push_cast
    field_simp)
  unfold evalAnalytic
  rw [← hder]
  exact h

/-- Real `L²([−π, π])`-orthonormal trigonometric Fourier basis. -/
def realTrigBasis (k : ℤ) (x : ℝ) : ℝ :=
  if 0 < k then Real.sin (k * x) / Real.sqrt Real.pi
  else if k = 0 then 1 / Real.sqrt (2 * Real.pi)
  else Real.cos ((-k) * x) / Real.sqrt Real.pi

theorem realTrigBasis_def (k : ℤ) (x : ℝ) :
    realTrigBasis k x =
      if 0 < k then Real.sin (k * x) / Real.sqrt Real.pi
      else if k = 0 then 1 / Real.sqrt (2 * Real.pi)
      else Real.cos ((-k) * x) / Real.sqrt Real.pi := by
  rfl

theorem realTrigBasis_of_pos {k : ℤ} (hk : 0 < k) (x : ℝ) :
    realTrigBasis k x = Real.sin (k * x) / Real.sqrt Real.pi := by
  rw [realTrigBasis_def, ite_eq_left hk]

@[simp]
theorem realTrigBasis_zero (x : ℝ) :
    realTrigBasis 0 x = 1 / Real.sqrt (2 * Real.pi) := by
  simp [realTrigBasis]

theorem realTrigBasis_of_neg {k : ℤ} (hk : k < 0) (x : ℝ) :
    realTrigBasis k x = Real.cos ((-k) * x) / Real.sqrt Real.pi := by
  rw [realTrigBasis_def, ite_eq_right hk.not_gt, ite_eq_right hk.ne]

theorem abs_realTrigBasis_le (k : ℤ) (x : ℝ) :
    |realTrigBasis k x| ≤ 1 / Real.sqrt Real.pi := by
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · rw [realTrigBasis_of_neg hk, abs_div, abs_of_pos (Real.sqrt_pos.2 Real.pi_pos)]
    exact div_le_div_of_nonneg_right (Real.abs_cos_le_one _) (Real.sqrt_nonneg _)
  · rw [realTrigBasis_zero, abs_div, abs_one,
      abs_of_pos (Real.sqrt_pos.2 (by positivity : 0 < 2 * Real.pi))]
    exact one_div_le_one_div_of_le (Real.sqrt_pos.2 Real.pi_pos)
      (Real.sqrt_le_sqrt (by linarith [Real.pi_pos]))
  · rw [realTrigBasis_of_pos hk, abs_div, abs_of_pos (Real.sqrt_pos.2 Real.pi_pos)]
    exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (Real.sqrt_nonneg _)

theorem summable_coeff_mul_realTrigBasis {s σ : ℝ} (hs : 1 / 2 < s) (hσ : 0 ≤ σ)
    (u : AnalyticCircleSobolev s σ) (x : ℝ) :
    Summable fun k : ℤ ↦ u.coeff k * (realTrigBasis k x : ℂ) := by
  have := fact_two_pi_pos
  have hu := CircleSobolev.summable_norm_coeff hs (toCircleSobolev hσ u)
  refine Summable.of_norm_bounded (hu.mul_left (1 / Real.sqrt Real.pi)) fun k ↦ ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, coeff_toCircleSobolev, mul_comm]
  exact mul_le_mul_of_nonneg_right (abs_realTrigBasis_le k x) (norm_nonneg _)

private theorem tsum_int_eq_zero_add_pnat {M : Type*} [NormedAddCommGroup M] [CompleteSpace M]
    {f : ℤ → M} (hf : Summable f) :
    ∑' k : ℤ, f k = f 0 + ∑' n : ℕ, (f (n + 1 : ℕ) + f (-(n + 1 : ℕ))) := by
  have h1 : Summable fun n : ℕ ↦ f n := hf.comp_injective Nat.cast_injective
  have h2 : Summable fun n : ℕ ↦ f (-n) :=
    hf.comp_injective (neg_injective.comp Nat.cast_injective)
  have h1s : Summable fun n : ℕ ↦ f (n + 1 : ℕ) := (summable_nat_add_iff 1).2 h1
  have h2s : Summable fun n : ℕ ↦ f (-(n + 1 : ℕ)) := by
    convert (summable_nat_add_iff 1).2 h2 using 2 with n
  have hadd := (h1s.tsum_add h2s).symm
  rw [(HasSum.of_nat_of_neg h1.hasSum h2.hasSum).tsum_eq, h1.tsum_eq_zero_add,
    h2.tsum_eq_zero_add, ← hadd]
  simp only [Nat.cast_zero, neg_zero]
  abel

private theorem norm_add_sq_le_two_mul (a b : ℂ) :
    ‖a + b‖ ^ 2 ≤ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
  have hp := parallelogram_law_with_norm ℂ a b
  have h0 := sq_nonneg ‖a - b‖
  linarith

private theorem norm_sub_sq_le_two_mul (a b : ℂ) :
    ‖a - b‖ ^ 2 ≤ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
  have hp := parallelogram_law_with_norm ℂ a b
  have h0 := sq_nonneg ‖a + b‖
  linarith

private def trigToExpFun (c : ℤ → ℂ) (k : ℤ) : ℂ :=
  if 0 < k then (c (-k) - Complex.I * c k) / Real.sqrt 2
  else if k = 0 then c 0
  else (c k + Complex.I * c (-k)) / Real.sqrt 2

private def expToTrigFun (c : ℤ → ℂ) (k : ℤ) : ℂ :=
  if 0 < k then Complex.I * (c k - c (-k)) / Real.sqrt 2
  else if k = 0 then c 0
  else (c k + c (-k)) / Real.sqrt 2

private theorem trigToExpFun_norm_sq_pair (c : ℤ → ℂ) {k : ℤ} (hk : 0 < k) :
    ‖trigToExpFun c k‖ ^ 2 + ‖trigToExpFun c (-k)‖ ^ 2 = ‖c k‖ ^ 2 + ‖c (-k)‖ ^ 2 := by
  have hnk : ¬ (0 < -k) := by omega
  have hne : -k ≠ 0 := by omega
  simp only [trigToExpFun, hk, hnk, hne, ite_true, ite_false, neg_neg, norm_div,
    Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2), div_pow, Real.sq_sqrt zero_le_two]
  have hp := parallelogram_law_with_norm ℂ (c (-k)) (Complex.I * c k)
  rw [norm_mul, Complex.norm_I, one_mul] at hp
  linarith

private theorem trigToExpFun_memℓp {s σ : ℝ} (u : AnalyticCircleSobolev s σ) :
    Memℓp (fun k ↦ analyticWeight s σ k • trigToExpFun u.coeff k) 2 := by
  refine (AnalyticCircleSobolev.memℓp_iff _).2 ?_
  have hsum := (hasSum_sq_weight_mul_norm_coeff u).summable
  have hsum_neg : Summable fun k ↦ (analyticWeight s σ k * ‖u.coeff (-k)‖) ^ 2 := by
    convert hsum.comp_injective neg_injective using 2 with k
    simp
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
    ((hsum.add hsum_neg).mul_left 2)
  have hpt : ‖trigToExpFun u.coeff k‖ ^ 2 ≤ 2 * (‖u.coeff k‖ ^ 2 + ‖u.coeff (-k)‖ ^ 2) := by
    rcases lt_trichotomy k 0 with hk | rfl | hk
    · simp only [trigToExpFun, hk.not_gt, hk.ne, ite_false, norm_div, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg 2), div_pow, Real.sq_sqrt zero_le_two]
      have hle := norm_add_sq_le_two_mul (u.coeff k) (Complex.I * u.coeff (-k))
      rw [norm_mul, Complex.norm_I, one_mul] at hle
      linarith [sq_nonneg ‖u.coeff k‖, sq_nonneg ‖u.coeff (-k)‖]
    · simp only [trigToExpFun, lt_self_iff_false, ite_false, ite_true, neg_zero]
      linarith [sq_nonneg ‖u.coeff 0‖]
    · simp only [trigToExpFun, hk, ite_true, norm_div, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg 2), div_pow, Real.sq_sqrt zero_le_two]
      have hle := norm_sub_sq_le_two_mul (u.coeff (-k)) (Complex.I * u.coeff k)
      rw [norm_mul, Complex.norm_I, one_mul] at hle
      linarith [sq_nonneg ‖u.coeff k‖, sq_nonneg ‖u.coeff (-k)‖]
  rw [mul_pow, mul_pow, mul_pow]
  have hw := sq_nonneg (analyticWeight s σ k)
  nlinarith

private theorem expToTrigFun_memℓp {s σ : ℝ} (v : AnalyticCircleSobolev s σ) :
    Memℓp (fun k ↦ analyticWeight s σ k • expToTrigFun v.coeff k) 2 := by
  refine (AnalyticCircleSobolev.memℓp_iff _).2 ?_
  have hsum := (hasSum_sq_weight_mul_norm_coeff v).summable
  have hsum_neg : Summable fun k ↦ (analyticWeight s σ k * ‖v.coeff (-k)‖) ^ 2 := by
    convert hsum.comp_injective neg_injective using 2 with k
    simp
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
    ((hsum.add hsum_neg).mul_left 2)
  have hpt : ‖expToTrigFun v.coeff k‖ ^ 2 ≤ 2 * (‖v.coeff k‖ ^ 2 + ‖v.coeff (-k)‖ ^ 2) := by
    rcases lt_trichotomy k 0 with hk | rfl | hk
    · simp only [expToTrigFun, hk.not_gt, hk.ne, ite_false, norm_div, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg 2), div_pow, Real.sq_sqrt zero_le_two]
      have hle := norm_add_sq_le_two_mul (v.coeff k) (v.coeff (-k))
      linarith [sq_nonneg ‖v.coeff k‖, sq_nonneg ‖v.coeff (-k)‖]
    · simp only [expToTrigFun, lt_self_iff_false, ite_false, ite_true, neg_zero]
      linarith [sq_nonneg ‖v.coeff 0‖]
    · simp only [expToTrigFun, hk, ite_true, norm_div, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg 2), div_pow, Real.sq_sqrt zero_le_two]
      rw [norm_mul, Complex.norm_I, one_mul]
      have hle := norm_sub_sq_le_two_mul (v.coeff k) (v.coeff (-k))
      linarith [sq_nonneg ‖v.coeff k‖, sq_nonneg ‖v.coeff (-k)‖]
  rw [mul_pow, mul_pow, mul_pow]
  have hw := sq_nonneg (analyticWeight s σ k)
  nlinarith

/-- Linear isometry mapping real-trigonometric Fourier coefficients to exponential ones. -/
def trigToExpCoeff {s σ : ℝ} :
    AnalyticCircleSobolev s σ ≃ₗᵢ[ℂ] AnalyticCircleSobolev s σ where
  toFun u := ⟨trigToExpFun u.coeff, trigToExpFun_memℓp u⟩
  map_add' u v := by
    ext k
    rcases lt_trichotomy k 0 with hk | rfl | hk
    · simp [trigToExpFun, hk.ne, hk.not_gt]; ring
    · simp [trigToExpFun]
    · simp [trigToExpFun, hk]; ring
  map_smul' c u := by
    ext k
    rcases lt_trichotomy k 0 with hk | rfl | hk
    · simp [trigToExpFun, hk.ne, hk.not_gt]; ring
    · simp [trigToExpFun]
    · simp [trigToExpFun, hk]; ring
  invFun v := ⟨expToTrigFun v.coeff, expToTrigFun_memℓp v⟩
  left_inv u := by
    have hs2 : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 zero_lt_two).ne'
    have hsq2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by norm_cast; exact Real.sq_sqrt zero_le_two
    ext k
    rcases lt_trichotomy k 0 with hk | rfl | hk
    · have hnk : 0 < -k := by omega
      simp only [expToTrigFun, trigToExpFun, hk.not_gt, hk.ne, hnk, neg_neg, ite_true, ite_false]
      field_simp
      rw [hsq2]
      ring
    · simp [expToTrigFun, trigToExpFun]
    · have hnk : ¬ (0 < -k) := by omega
      have hne : -k ≠ 0 := by omega
      simp only [expToTrigFun, trigToExpFun, hk, hnk, hne, neg_neg, ite_true, ite_false]
      field_simp
      rw [hsq2]
      ring_nf
      rw [Complex.I_sq]
      ring
  right_inv v := by
    have hs2 : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 zero_lt_two).ne'
    have hsq2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by norm_cast; exact Real.sq_sqrt zero_le_two
    ext k
    rcases lt_trichotomy k 0 with hk | rfl | hk
    · have hnk : 0 < -k := by omega
      simp only [expToTrigFun, trigToExpFun, hk.not_gt, hk.ne, hnk, neg_neg, ite_true, ite_false]
      field_simp
      rw [hsq2]
      ring_nf
      rw [Complex.I_sq]
      ring
    · simp [expToTrigFun, trigToExpFun]
    · have hnk : ¬ (0 < -k) := by omega
      have hne : -k ≠ 0 := by omega
      simp only [expToTrigFun, trigToExpFun, hk, hnk, hne, neg_neg, ite_true, ite_false]
      field_simp
      rw [hsq2]
      ring_nf
      rw [Complex.I_sq]
      ring
  norm_map' u := by
    set w : AnalyticCircleSobolev s σ := ⟨trigToExpFun u.coeff, trigToExpFun_memℓp u⟩
    have h1 := (hasSum_norm_sq w).tsum_eq
    have h2 := (hasSum_norm_sq u).tsum_eq
    rw [tsum_int_eq_zero_add_pnat (hasSum_norm_sq w).summable] at h1
    rw [tsum_int_eq_zero_add_pnat (hasSum_norm_sq u).summable] at h2
    have hpair : ∀ n : ℕ,
        analyticWeight (2 * s) (2 * σ) (n + 1 : ℕ) * ‖w.coeff (n + 1 : ℕ)‖ ^ 2 +
        analyticWeight (2 * s) (2 * σ) (-(n + 1 : ℕ)) *
          ‖w.coeff (-(n + 1 : ℕ))‖ ^ 2 =
        analyticWeight (2 * s) (2 * σ) (n + 1 : ℕ) * ‖u.coeff (n + 1 : ℕ)‖ ^ 2 +
        analyticWeight (2 * s) (2 * σ) (-(n + 1 : ℕ)) * ‖u.coeff (-(n + 1 : ℕ))‖ ^ 2 := by
      intro n
      have hp := trigToExpFun_norm_sq_pair u.coeff (k := (n + 1 : ℕ)) (by positivity)
      rw [analyticWeight_neg_freq, ← mul_add, ← mul_add]
      exact congrArg (analyticWeight (2 * s) (2 * σ) (n + 1 : ℕ) * ·) hp
    have h0 : w.coeff 0 = u.coeff 0 := by simp [w, trigToExpFun]
    have hnorm : ‖w‖ ^ 2 = ‖u‖ ^ 2 := by
      rw [← h1, ← h2, h0]
      congr 1
      exact tsum_congr hpair
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 hnorm

theorem coeff_trigToExpCoeff {s σ : ℝ} (u : AnalyticCircleSobolev s σ) (k : ℤ) :
    (trigToExpCoeff u).coeff k =
      if 0 < k then (u.coeff (-k) - Complex.I * u.coeff k) / Real.sqrt 2
      else if k = 0 then u.coeff 0
      else (u.coeff k + Complex.I * u.coeff (-k)) / Real.sqrt 2 := by
  rfl

theorem coeff_trigToExpCoeff_of_pos {s σ : ℝ} (u : AnalyticCircleSobolev s σ)
    {k : ℤ} (hk : 0 < k) :
    (trigToExpCoeff u).coeff k = (u.coeff (-k) - Complex.I * u.coeff k) / Real.sqrt 2 := by
  rw [coeff_trigToExpCoeff, ite_eq_left hk]

@[simp]
theorem coeff_trigToExpCoeff_zero {s σ : ℝ} (u : AnalyticCircleSobolev s σ) :
    (trigToExpCoeff u).coeff 0 = u.coeff 0 := by
  rw [coeff_trigToExpCoeff, ite_eq_right (lt_irrefl 0), ite_eq_left rfl]

theorem coeff_trigToExpCoeff_of_neg {s σ : ℝ} (u : AnalyticCircleSobolev s σ)
    {k : ℤ} (hk : k < 0) :
    (trigToExpCoeff u).coeff k = (u.coeff k + Complex.I * u.coeff (-k)) / Real.sqrt 2 := by
  rw [coeff_trigToExpCoeff, ite_eq_right hk.not_gt, ite_eq_right hk.ne]

theorem coeff_trigToExpCoeff_symm {s σ : ℝ} (v : AnalyticCircleSobolev s σ) (k : ℤ) :
    (trigToExpCoeff.symm v).coeff k =
      if 0 < k then Complex.I * (v.coeff k - v.coeff (-k)) / Real.sqrt 2
      else if k = 0 then v.coeff 0
      else (v.coeff k + v.coeff (-k)) / Real.sqrt 2 := by
  rfl

theorem coeff_trigToExpCoeff_symm_of_pos {s σ : ℝ} (v : AnalyticCircleSobolev s σ)
    {k : ℤ} (hk : 0 < k) :
    (trigToExpCoeff.symm v).coeff k =
      Complex.I * (v.coeff k - v.coeff (-k)) / Real.sqrt 2 := by
  rw [coeff_trigToExpCoeff_symm, ite_eq_left hk]

@[simp]
theorem coeff_trigToExpCoeff_symm_zero {s σ : ℝ} (v : AnalyticCircleSobolev s σ) :
    (trigToExpCoeff.symm v).coeff 0 = v.coeff 0 := by
  rw [coeff_trigToExpCoeff_symm, ite_eq_right (lt_irrefl 0), ite_eq_left rfl]

theorem coeff_trigToExpCoeff_symm_of_neg {s σ : ℝ} (v : AnalyticCircleSobolev s σ)
    {k : ℤ} (hk : k < 0) :
    (trigToExpCoeff.symm v).coeff k = (v.coeff k + v.coeff (-k)) / Real.sqrt 2 := by
  rw [coeff_trigToExpCoeff_symm, ite_eq_right hk.not_gt, ite_eq_right hk.ne]

theorem norm_sq_trigToExpCoeff {s σ : ℝ} (u : AnalyticCircleSobolev s σ) :
    ∑' k : ℤ, analyticWeight (2 * s) (2 * σ) k * ‖(trigToExpCoeff u).coeff k‖ ^ 2 = ‖u‖ ^ 2 := by
  rw [(hasSum_norm_sq (trigToExpCoeff u)).tsum_eq, trigToExpCoeff.norm_map u]

theorem evalAnalytic_trigToExpCoeff {s σ : ℝ} (hs : 1 / 2 < s) (hσ : 0 ≤ σ)
    (u : AnalyticCircleSobolev s σ) (x : ℝ) :
    (Real.sqrt (2 * Real.pi) : ℂ)⁻¹ * evalAnalytic hs hσ (trigToExpCoeff u) x =
      ∑' k : ℤ, u.coeff k * (realTrigBasis k x : ℂ) := by
  have htrig := summable_coeff_mul_realTrigBasis hs hσ u x
  have hexp : Summable fun k : ℤ ↦
      (Real.sqrt (2 * Real.pi) : ℂ)⁻¹ * ((trigToExpCoeff u).coeff k * cexp (I * k * x)) :=
    (hasSum_evalAnalytic hs hσ (trigToExpCoeff u) x).summable.mul_left _
  rw [evalAnalytic_eq_tsum hs hσ (trigToExpCoeff u) x, ← tsum_mul_left,
    tsum_int_eq_zero_add_pnat hexp, tsum_int_eq_zero_add_pnat htrig]
  congr 1
  · simp [mul_comm]
  · refine tsum_congr fun n ↦ ?_
    have hk : 0 < ((n + 1 : ℕ) : ℤ) := by positivity
    generalize ((n + 1 : ℕ) : ℤ) = k at hk ⊢
    have hnk : -k < 0 := by omega
    have hrt : (Real.sqrt (2 * Real.pi) : ℂ) = Real.sqrt 2 * Real.sqrt Real.pi := by
      rw [← Complex.ofReal_mul, ← Real.sqrt_mul zero_le_two]
    have hpi : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 Real.pi_pos).ne'
    have h2 : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 zero_lt_two).ne'
    have hsq2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by norm_cast; exact Real.sq_sqrt zero_le_two
    have hcos_neg : Real.cos (-((-k : ℤ) : ℝ) * x) = Real.cos (k * x) := by
      rw [Int.cast_neg, neg_neg]
    rw [coeff_trigToExpCoeff_of_pos u hk, coeff_trigToExpCoeff_of_neg u hnk, neg_neg,
      realTrigBasis_of_pos hk, realTrigBasis_of_neg hnk, hcos_neg]
    rw [hrt, Complex.ofReal_div, Complex.ofReal_div, Complex.ofReal_sin, Complex.ofReal_cos,
      Complex.sin, Complex.cos]
    push_cast
    have he1 : cexp (I * (k : ℂ) * x) = cexp ((k : ℂ) * x * I) := by ring_nf
    have he2 : cexp (I * -(k : ℂ) * x) = cexp (-(k : ℂ) * x * I) := by ring_nf
    have he3 : cexp (-((k : ℂ) * x) * I) = cexp (-(k : ℂ) * x * I) := by ring_nf
    simp only [he1, he2, he3]
    field_simp
    rw [hsq2]
    ring

/-- Odd subspace predicate: `u.coeff (-k) = -u.coeff k` for all frequencies `k`. -/
def IsOddAnalytic {s σ : ℝ} (u : AnalyticCircleSobolev s σ) : Prop :=
  ∀ k : ℤ, u.coeff (-k) = -u.coeff k

theorem isOddAnalytic_def {s σ : ℝ} (u : AnalyticCircleSobolev s σ) :
    IsOddAnalytic u ↔ ∀ k : ℤ, u.coeff (-k) = -u.coeff k := by
  unfold IsOddAnalytic
  rfl

theorem isOddAnalytic_trigToExpCoeff_iff {s σ : ℝ} (u : AnalyticCircleSobolev s σ) :
    IsOddAnalytic (trigToExpCoeff u) ↔ ∀ k : ℤ, k ≤ 0 → u.coeff k = 0 := by
  rw [isOddAnalytic_def]
  have hs2 : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 zero_lt_two).ne'
  constructor
  · intro h k hk
    rcases hk.eq_or_lt with rfl | hklt
    · have h0 := h 0
      simp only [neg_zero, coeff_trigToExpCoeff_zero] at h0
      linear_combination (1 / 2 : ℂ) * h0
    · have hpos : 0 < -k := by omega
      have hm := h (-k)
      rw [neg_neg, coeff_trigToExpCoeff_of_neg u hklt, coeff_trigToExpCoeff_of_pos u hpos,
        neg_neg] at hm
      have hm' := congrArg (· * (Real.sqrt 2 : ℂ)) hm
      simp only [div_mul_cancel₀ _ hs2, neg_mul] at hm'
      linear_combination (1 / 2 : ℂ) * hm'
  · intro h k
    rcases lt_trichotomy k 0 with hk | rfl | hk
    · have hpos : 0 < -k := by omega
      rw [coeff_trigToExpCoeff_of_pos u hpos, coeff_trigToExpCoeff_of_neg u hk, neg_neg,
        h k hk.le, zero_sub, zero_add]
      ring
    · simp [h 0 le_rfl]
    · have hneg : -k < 0 := by omega
      rw [coeff_trigToExpCoeff_of_neg u hneg, coeff_trigToExpCoeff_of_pos u hk, neg_neg,
        h (-k) hneg.le, zero_sub, zero_add]
      ring

theorem isOddAnalytic_iff_evalAnalytic_neg {s σ : ℝ} (hs : 1 / 2 < s) (hσ : 0 ≤ σ)
    (u : AnalyticCircleSobolev s σ) :
    IsOddAnalytic u ↔ ∀ x : ℝ, evalAnalytic hs hσ u (-x) = -evalAnalytic hs hσ u x := by
  have := fact_two_pi_pos
  rw [isOddAnalytic_def]
  refine ⟨fun hu x ↦ ?_, fun h k ↦ ?_⟩
  · rw [evalAnalytic_eq_tsum hs hσ u (-x), evalAnalytic_eq_tsum hs hσ u x,
      ← (Equiv.neg ℤ).tsum_eq, ← tsum_neg]
    refine tsum_congr fun k ↦ ?_
    simp [Equiv.neg_apply, hu k]
  · have href : CircleSobolev.toContinuousMap (2 * Real.pi) hs
        (CircleSobolev.reflect (toCircleSobolev hσ u)) =
        CircleSobolev.toContinuousMap (2 * Real.pi) hs (-toCircleSobolev hσ u) := by
      ext θ
      obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective θ
      rw [CircleSobolev.toContinuousMap_apply, CircleSobolev.toContinuousMap_apply,
        ← (Equiv.neg ℤ).tsum_eq]
      simp only [Equiv.neg_apply, CircleSobolev.coeff_reflect, neg_neg,
        CircleSobolev.coeff_neg, Pi.neg_apply, smul_neg, tsum_neg, fourier_neg]
      have hneg := h x
      simp only [evalAnalytic, AddCircle.coe_neg, CircleSobolev.toContinuousMap_apply] at hneg
      simpa using hneg
    have hseq := CircleSobolev.toContinuousMap_injective (2 * Real.pi) hs href
    have hcoeff := congrArg (fun a : CircleSobolev s ℂ ↦ a.coeff k) hseq
    simpa using hcoeff

theorem evalAnalytic_int_mul_pi_of_isOdd {s σ : ℝ} (hs : 1 / 2 < s) (hσ : 0 ≤ σ)
    {u : AnalyticCircleSobolev s σ} (hu : IsOddAnalytic u) (k : ℤ) :
    evalAnalytic hs hσ u (k * Real.pi) = 0 := by
  have hper : ((k * Real.pi : ℝ) : AddCircle (2 * Real.pi)) =
      ((-(k * Real.pi) : ℝ) : AddCircle (2 * Real.pi)) := by
    rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
    refine ⟨-k, ?_⟩
    rw [zsmul_eq_mul]
    push_cast
    ring
  have heq : evalAnalytic hs hσ u (k * Real.pi) = evalAnalytic hs hσ u (-(k * Real.pi)) := by
    simp only [evalAnalytic, hper]
  rw [(isOddAnalytic_iff_evalAnalytic_neg hs hσ u).1 hu] at heq
  linear_combination (1 / 2 : ℂ) * heq

theorem evalAnalytic_zero_of_isOdd {s σ : ℝ} (hs : 1 / 2 < s) (hσ : 0 ≤ σ)
    {u : AnalyticCircleSobolev s σ} (hu : IsOddAnalytic u) : evalAnalytic hs hσ u 0 = 0 := by
  simpa using evalAnalytic_int_mul_pi_of_isOdd hs hσ hu 0

theorem evalAnalytic_pi_of_isOdd {s σ : ℝ} (hs : 1 / 2 < s) (hσ : 0 ≤ σ)
    {u : AnalyticCircleSobolev s σ} (hu : IsOddAnalytic u) : evalAnalytic hs hσ u Real.pi = 0 := by
  simpa using evalAnalytic_int_mul_pi_of_isOdd hs hσ hu 1

private def oddProjAux {s σ : ℝ} (u : AnalyticCircleSobolev s σ) : AnalyticCircleSobolev s σ where
  coeff k := (u.coeff k - u.coeff (-k)) / 2
  memℓp := (AnalyticCircleSobolev.memℓp_iff _).2 <| by
    have hs1 := (hasSum_sq_weight_mul_norm_coeff u).summable
    have hs2 : Summable fun k ↦ (analyticWeight s σ k * ‖u.coeff (-k)‖) ^ 2 := by
      convert hs1.comp_injective neg_injective using 2 with k; simp
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) (hs1.add hs2)
    rw [mul_pow, norm_div, Complex.norm_ofNat, div_pow]
    have hn := norm_sub_sq_le_two_mul (u.coeff k) (u.coeff (-k))
    rw [mul_pow, mul_pow]
    nlinarith [sq_nonneg (analyticWeight s σ k)]

/-- Orthogonal projection onto the odd subspace `IsOddAnalytic`. -/
def oddProj {s σ : ℝ} : AnalyticCircleSobolev s σ →L[ℂ] AnalyticCircleSobolev s σ :=
  LinearMap.mkContinuous
    { toFun := oddProjAux
      map_add' _ _ := by ext k; simp [oddProjAux]; ring
      map_smul' _ _ := by ext k; simp [oddProjAux]; ring }
    1 fun u ↦ by
      have hsq : ‖oddProjAux u‖ ^ 2 ≤ (1 * ‖u‖) ^ 2 := by
        rw [one_mul]
        have hs2 : HasSum (fun k ↦ (analyticWeight s σ k * ‖u.coeff (-k)‖) ^ 2) (‖u‖ ^ 2) := by
          convert (Equiv.neg ℤ).hasSum_iff.2 (hasSum_sq_weight_mul_norm_coeff u) using 2 with k
          simp
        have havg := ((hasSum_sq_weight_mul_norm_coeff u).add hs2).div_const 2
        refine (hasSum_le (fun k ↦ ?_) (hasSum_sq_weight_mul_norm_coeff _) havg).trans_eq (by ring)
        dsimp [oddProjAux]
        rw [mul_pow, norm_div, Complex.norm_ofNat, div_pow]
        have hn := norm_sub_sq_le_two_mul (u.coeff k) (u.coeff (-k))
        rw [mul_pow, mul_pow]
        calc analyticWeight s σ k ^ 2 * (‖u.coeff k - u.coeff (-k)‖ ^ 2 / 2 ^ 2)
            ≤ analyticWeight s σ k ^ 2 * (2 * (‖u.coeff k‖ ^ 2 + ‖u.coeff (-k)‖ ^ 2) / 4) := by
              gcongr; norm_num
          _ = (analyticWeight s σ k ^ 2 * ‖u.coeff k‖ ^ 2 +
              analyticWeight s σ k ^ 2 * ‖u.coeff (-k)‖ ^ 2) / 2 := by ring
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsq

@[simp]
theorem coeff_oddProj {s σ : ℝ} (u : AnalyticCircleSobolev s σ) (k : ℤ) :
    (oddProj u).coeff k = (u.coeff k - u.coeff (-k)) / 2 := by
  rfl

theorem isOddAnalytic_oddProj {s σ : ℝ} (u : AnalyticCircleSobolev s σ) :
    IsOddAnalytic (oddProj u) := fun k ↦ by simp; ring

theorem oddProj_eq_self {s σ : ℝ} {u : AnalyticCircleSobolev s σ} (hu : IsOddAnalytic u) :
    oddProj u = u := by
  ext k
  rw [coeff_oddProj, hu k]
  ring

theorem norm_oddProj_le {s σ : ℝ} (u : AnalyticCircleSobolev s σ) : ‖oddProj u‖ ≤ ‖u‖ := by
  have hsq : ‖oddProj u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    have hs2 : HasSum (fun k ↦ (analyticWeight s σ k * ‖u.coeff (-k)‖) ^ 2) (‖u‖ ^ 2) := by
      convert (Equiv.neg ℤ).hasSum_iff.2 (hasSum_sq_weight_mul_norm_coeff u) using 2 with k
      simp
    have havg := ((hasSum_sq_weight_mul_norm_coeff u).add hs2).div_const 2
    refine (hasSum_le (fun k ↦ ?_) (hasSum_sq_weight_mul_norm_coeff _) havg).trans_eq (by ring)
    rw [coeff_oddProj, mul_pow, norm_div, Complex.norm_ofNat, div_pow, mul_pow, mul_pow]
    have hn := norm_sub_sq_le_two_mul (u.coeff k) (u.coeff (-k))
    calc analyticWeight s σ k ^ 2 * (‖u.coeff k - u.coeff (-k)‖ ^ 2 / 2 ^ 2)
        ≤ analyticWeight s σ k ^ 2 * (2 * (‖u.coeff k‖ ^ 2 + ‖u.coeff (-k)‖ ^ 2) / 4) := by
          gcongr; norm_num
      _ = (analyticWeight s σ k ^ 2 * ‖u.coeff k‖ ^ 2 +
          analyticWeight s σ k ^ 2 * ‖u.coeff (-k)‖ ^ 2) / 2 := by ring
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsq

theorem evalAnalytic_oddProj {s σ : ℝ} (hs : 1 / 2 < s) (hσ : 0 ≤ σ)
    (u : AnalyticCircleSobolev s σ) (x : ℝ) :
    evalAnalytic hs hσ (oddProj u) x =
      (evalAnalytic hs hσ u x - evalAnalytic hs hσ u (-x)) / 2 := by
  have h1 := hasSum_evalAnalytic hs hσ u x
  have h2 := (Equiv.neg ℤ).hasSum_iff.2 (hasSum_evalAnalytic hs hσ u (-x))
  have h3 := (h1.sub h2).div_const 2
  refine (hasSum_evalAnalytic hs hσ (oddProj u) x).unique (h3.congr_fun fun k ↦ ?_)
  simp only [Function.comp_apply, Equiv.neg_apply, coeff_oddProj, Int.cast_neg,
    Complex.ofReal_neg]
  have he : cexp (I * -(k : ℂ) * -(x : ℂ)) = cexp (I * (k : ℂ) * (x : ℂ)) := by ring_nf
  rw [he]
  ring

end Papers.arxiv_0802_2211
