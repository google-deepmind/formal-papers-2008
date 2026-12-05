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

public import Papers.arxiv_0802_2211.HomologicalEquation
public import TauCeti.Geometry.Symplectic.Hamiltonian.Flow

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Cutoff Hamiltonian Flows and Lie Transforms (Remark 3.2)

This module formalizes Remark 3.2 (`\label{p.r.2a}`) from Section 3.1 of Bambusi, Carati, and
Penati (`arXiv:0802.2211v1`), under standard Lean axioms:

1. **Smooth radial truncation (`lieOuterRadius`, `lieFlowRadius`, `lieTruncHam`)**:
   For `χ ∈ H^r_{s,σ}` (`r ≥ 1`), constructing the global flow `lieFlow` of a compactly supported
   smooth radial cutoff agreeing with `χ` on
   `Metric.ball 0 (lieOuterRadius r (hamVecNorm N s σ χ))`.
2. **A priori flow bounds and derivatives (`lieFlow_norm_le`, `norm_fderiv_lieFlow_le`)**:
   On `Metric.ball 0 (lieFlowRadius r M)` for `t ∈ [-1, 1]`, orbits stay inside the un-truncated
   ball with `‖lieFlow hχ t z‖ ≤ 2 ‖z‖`, `‖D Φ^t(z)‖ ≤ 2`, symplecticity, shift bound
   `‖z - Φ^1(z)‖ ≤ C₁ ‖z‖^{r+1}`, and first-order expansion
   `‖Φ^1(z) - (z + X_χ(z))‖ ≤ C₂ ‖z‖^{2r+1}`.
3. **Time-reversal equivariance (`lieFlow_reflectPhase`, `lieTransform_reflectPhase`)**:
   Equivariance under `reflectPhase` whenever `χ` is `reflectPhase`-invariant.

## Main declarations

* `Papers.«arxiv-0802.2211».lieOuterRadius`, `lieFlowRadius`, `lieFlow`, `lieTransform`,
  `lieTransformInv`: local Hamiltonian flow and Lie transform on an `N, s, σ`-independent ball.
* `Papers.«arxiv-0802.2211».lieFlow_norm_le`, `norm_fderiv_lieFlow_le`,
  `norm_sub_lieTransform_le`, `norm_lieTransform_sub_add_vectorField_le`,
  `lieFlow_reflectPhase`: Remark 3.2 stability, proximity, and symmetry estimates.

## Source correspondence

* Remark 3.2 (`\label{p.r.2a}`) and equations `(3.9)`–`(3.11)`, `(3.21)` in Section 3.1–3.2.
-/

public section

namespace Papers.arxiv_0802_2211

open Set Filter Topology
open scoped RealInnerProductSpace NNReal ContDiff

section LieFlow

/-- Outer truncation radius `R_ext(r, M) = (8 (r + 1) max 1 M)⁻¹`, independent of `N, s, σ`. -/
noncomputable def lieOuterRadius (r : ℕ) (M : ℝ) : ℝ := (8 * ((r : ℝ) + 1) * max 1 M)⁻¹

lemma lieOuterRadius_def (r : ℕ) (M : ℝ) :
    lieOuterRadius r M = (8 * ((r : ℝ) + 1) * max 1 M)⁻¹ := by rfl

/-- Flow ball radius `r₀(r, M) = R_ext(r, M) / 2`, independent of `N, s, σ`. -/
noncomputable def lieFlowRadius (r : ℕ) (M : ℝ) : ℝ := lieOuterRadius r M / 2

lemma lieFlowRadius_def (r : ℕ) (M : ℝ) : lieFlowRadius r M = lieOuterRadius r M / 2 := by rfl

theorem lieOuterRadius_pos (r : ℕ) (M : ℝ) : 0 < lieOuterRadius r M := by
  rw [lieOuterRadius_def]
  have h1 : (0 : ℝ) < (r : ℝ) + 1 := by positivity
  have h2 : (0 : ℝ) < max 1 M := lt_of_lt_of_le zero_lt_one (le_max_left 1 M)
  positivity

theorem lieFlowRadius_pos (r : ℕ) (M : ℝ) : 0 < lieFlowRadius r M := by
  rw [lieFlowRadius_def]; exact half_pos (lieOuterRadius_pos r M)

theorem lieOuterRadius_le_one (r : ℕ) (M : ℝ) : lieOuterRadius r M ≤ 1 := by
  rw [lieOuterRadius_def, inv_le_one_iff₀]; right
  have h1 : (1 : ℝ) ≤ (r : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) r]
  nlinarith [le_max_left (1 : ℝ) M]

private noncomputable def lieCutoff {N : ℕ} {s σ : ℝ} (R : ℝ) (z : PhaseSpace N s σ) : ℝ :=
  Real.smoothTransition ((4 * R ^ 2 - ‖z‖ ^ 2) / (3 * R ^ 2))

private lemma lieCutoff_contDiff {N : ℕ} {s σ : ℝ} {R : ℝ} (_hR : 0 < R) :
    ContDiff ℝ ∞ (lieCutoff (N := N) (s := s) (σ := σ) R) :=
  (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp
    ((contDiff_const.sub (contDiff_norm_sq (E := PhaseSpace N s σ) ℝ)).div_const _)

private lemma lieCutoff_eq_one_of_norm_le {N : ℕ} {s σ : ℝ} {R : ℝ} (hR : 0 < R)
    {z : PhaseSpace N s σ} (hz : ‖z‖ ≤ R) : lieCutoff R z = 1 := by
  rw [lieCutoff, Real.smoothTransition.eq_one_iff_one_le, le_div_iff₀ (by positivity)]
  nlinarith [norm_nonneg z]

private lemma lieCutoff_eq_zero_of_le_norm {N : ℕ} {s σ : ℝ} {R : ℝ} (hR : 0 < R)
    {z : PhaseSpace N s σ} (hz : 2 * R ≤ ‖z‖) : lieCutoff R z = 0 := by
  rw [lieCutoff, Real.smoothTransition.zero_iff_nonpos]
  have hsq : 4 * R ^ 2 ≤ ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hsq) (mul_nonneg (by norm_num) (sq_nonneg R))

private noncomputable def lieTruncHam {N : ℕ} {s σ : ℝ} (r : ℕ) (χ : PhaseSpace N s σ → ℝ)
    (z : PhaseSpace N s σ) : ℝ :=
  lieCutoff (lieOuterRadius r (hamVecNorm N s σ χ)) z * χ z

private lemma lieTruncHam_eqOn_ball {N : ℕ} {s σ : ℝ} (r : ℕ) (χ : PhaseSpace N s σ → ℝ)
    {z : PhaseSpace N s σ} (hz : z ∈ Metric.ball 0 (lieOuterRadius r (hamVecNorm N s σ χ))) :
    lieTruncHam r χ z = χ z := by
  rw [mem_ball_zero_iff] at hz
  rw [lieTruncHam, lieCutoff_eq_one_of_norm_le (lieOuterRadius_pos r _) hz.le, one_mul]

private lemma lieTruncHam_eventuallyEq {N : ℕ} {s σ : ℝ} (r : ℕ) (χ : PhaseSpace N s σ → ℝ)
    {z : PhaseSpace N s σ} (hz : z ∈ Metric.ball 0 (lieOuterRadius r (hamVecNorm N s σ χ))) :
    lieTruncHam r χ =ᶠ[nhds z] χ :=
  Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hz) fun _ hy ↦
    lieTruncHam_eqOn_ball r χ hy

private lemma lieTruncHam_contDiff {N : ℕ} {s σ : ℝ} {r : ℕ} {χ : PhaseSpace N s σ → ℝ}
    (hχ : IsHomogHamClass N s σ r χ) : ContDiff ℝ ∞ (lieTruncHam r χ) :=
  (lieCutoff_contDiff (lieOuterRadius_pos r _)).mul (hχ.contDiff.of_le (le_top : ∞ ≤ ⊤))

private lemma lieTruncHam_hasCompactSupport {N : ℕ} {s σ : ℝ} (r : ℕ)
    (χ : PhaseSpace N s σ → ℝ) : HasCompactSupport (lieTruncHam r χ) := by
  let R := lieOuterRadius r (hamVecNorm N s σ χ)
  have hR : 0 < R := lieOuterRadius_pos r _
  have : ProperSpace (PhaseSpace N s σ) := FiniteDimensional.proper ℝ _
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : PhaseSpace N s σ) (2 * R)) fun z hz ↦ ?_
  rw [Function.mem_support] at hz
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra hlt; push Not at hlt
  exact hz (by
    change lieCutoff R z * χ z = 0
    rw [lieCutoff_eq_zero_of_le_norm hR hlt.le, zero_mul])

private lemma lieTruncHam_lipschitz {N : ℕ} {s σ : ℝ} {r : ℕ} {χ : PhaseSpace N s σ → ℝ}
    (hχ : IsHomogHamClass N s σ r χ) :
    ∃ K, LipschitzWith K ((phaseSymplecticForm N s σ).hamiltonianVectorField (lieTruncHam r χ)) :=
  (phaseSymplecticForm N s σ).exists_lipschitzWith_hamiltonianVectorField
    ((lieTruncHam_contDiff hχ).of_le (by norm_num)) (lieTruncHam_hasCompactSupport r χ)

/-- Global flow of the compactly supported smooth cutoff Hamiltonian `lieTruncHam r χ`, which
agrees with the local Hamiltonian flow of `χ` on
`Metric.ball 0 (lieFlowRadius r (hamVecNorm N s σ χ))` for times `t ∈ [-1, 1]`. -/
noncomputable def lieFlow {N : ℕ} {s σ : ℝ} {r : ℕ} {χ : PhaseSpace N s σ → ℝ}
    (hχ : IsHomogHamClass N s σ r χ) : Flow ℝ (PhaseSpace N s σ) :=
  (phaseSymplecticForm N s σ).hamiltonianFlow (lieTruncHam r χ)
    (Classical.choose_spec (lieTruncHam_lipschitz hχ))

/-- Time-`1` Lie transform `Φ^1_χ = lieFlow hχ 1`. -/
noncomputable def lieTransform {N : ℕ} {s σ : ℝ} {r : ℕ} {χ : PhaseSpace N s σ → ℝ}
    (hχ : IsHomogHamClass N s σ r χ) (z : PhaseSpace N s σ) : PhaseSpace N s σ :=
  lieFlow hχ 1 z

/-- Time-`-1` inverse Lie transform `Φ^{-1}_χ = lieFlow hχ (-1)`. -/
noncomputable def lieTransformInv {N : ℕ} {s σ : ℝ} {r : ℕ} {χ : PhaseSpace N s σ → ℝ}
    (hχ : IsHomogHamClass N s σ r χ) (z : PhaseSpace N s σ) : PhaseSpace N s σ :=
  lieFlow hχ (-1) z

lemma lieTransform_def {N : ℕ} {s σ : ℝ} {r : ℕ} {χ : PhaseSpace N s σ → ℝ}
    (hχ : IsHomogHamClass N s σ r χ) (z : PhaseSpace N s σ) :
    lieTransform hχ z = lieFlow hχ 1 z := by rfl

lemma lieTransformInv_def {N : ℕ} {s σ : ℝ} {r : ℕ} {χ : PhaseSpace N s σ → ℝ}
    (hχ : IsHomogHamClass N s σ r χ) (z : PhaseSpace N s σ) :
    lieTransformInv hχ z = lieFlow hχ (-1) z := by rfl

theorem lieFlow_zero {N : ℕ} {s σ : ℝ} {r : ℕ} {χ : PhaseSpace N s σ → ℝ}
    (hχ : IsHomogHamClass N s σ r χ) (z : PhaseSpace N s σ) : lieFlow hχ 0 z = z :=
  (lieFlow hχ).map_zero_apply z

theorem lieFlow_add {N : ℕ} {s σ : ℝ} {r : ℕ} {χ : PhaseSpace N s σ → ℝ}
    (hχ : IsHomogHamClass N s σ r χ) (t₁ t₂ : ℝ) (z : PhaseSpace N s σ) :
    lieFlow hχ (t₁ + t₂) z = lieFlow hχ t₁ (lieFlow hχ t₂ z) :=
  (lieFlow hχ).map_add t₁ t₂ z

theorem lieFlow_symm_apply {N : ℕ} {s σ : ℝ} {r : ℕ} {χ : PhaseSpace N s σ → ℝ}
    (hχ : IsHomogHamClass N s σ r χ) (t : ℝ) (z : PhaseSpace N s σ) :
    lieFlow hχ (-t) (lieFlow hχ t z) = z :=
  (lieFlow hχ).map_neg_apply_map t z

theorem lieTransformInv_lieTransform {N : ℕ} {s σ : ℝ} {r : ℕ} {χ : PhaseSpace N s σ → ℝ}
    (hχ : IsHomogHamClass N s σ r χ) (z : PhaseSpace N s σ) :
    lieTransformInv hχ (lieTransform hχ z) = z :=
  lieFlow_symm_apply hχ 1 z

theorem lieTransform_lieTransformInv {N : ℕ} {s σ : ℝ} {r : ℕ} {χ : PhaseSpace N s σ → ℝ}
    (hχ : IsHomogHamClass N s σ r χ) (z : PhaseSpace N s σ) :
    lieTransform hχ (lieTransformInv hχ z) = z :=
  (lieFlow hχ).map_apply_map_neg 1 z

theorem contDiff_lieFlow {N : ℕ} {s σ : ℝ} {r : ℕ} {χ : PhaseSpace N s σ → ℝ}
    (hχ : IsHomogHamClass N s σ r χ) :
    ContDiff ℝ ∞ (Function.uncurry (lieFlow hχ)) := by
  rw [contDiff_infty]; intro n
  have hL := Classical.choose_spec (lieTruncHam_lipschitz hχ)
  have hX : ContDiff ℝ (n + 1)
      ((phaseSymplecticForm N s σ).hamiltonianVectorField (lieTruncHam r χ)) :=
    (phaseSymplecticForm N s σ).contDiff_hamiltonianVectorField
      ((lieTruncHam_contDiff hχ).of_le (mod_cast (le_top : ((n + 1 + 1 : ℕ) : ℕ∞) ≤ ⊤)))
  have hfl := (TauCeti.contDiff_flowOfLipschitz n _ hL hX).of_le
    (show (n : WithTop ℕ∞) ≤ (n : WithTop ℕ∞) + 1 from le_self_add)
  have hfl' : ContDiff ℝ n (Function.uncurry (lieFlow hχ)) := by
    simpa only [lieFlow, TauCeti.SymplecticForm.hamiltonianFlow_eq] using hfl
  exact hfl'

theorem contDiff_lieFlow_apply {N : ℕ} {s σ : ℝ} {r : ℕ} {χ : PhaseSpace N s σ → ℝ}
    (hχ : IsHomogHamClass N s σ r χ) (t : ℝ) : ContDiff ℝ ∞ (lieFlow hχ t) :=
  (contDiff_lieFlow hχ).comp (contDiff_const.prodMk contDiff_id)

theorem contDiff_lieTransform {N : ℕ} {s σ : ℝ} {r : ℕ} {χ : PhaseSpace N s σ → ℝ}
    (hχ : IsHomogHamClass N s σ r χ) : ContDiff ℝ ∞ (lieTransform hχ) :=
  contDiff_lieFlow_apply hχ 1

theorem contDiff_lieTransformInv {N : ℕ} {s σ : ℝ} {r : ℕ} {χ : PhaseSpace N s σ → ℝ}
    (hχ : IsHomogHamClass N s σ r χ) : ContDiff ℝ ∞ (lieTransformInv hχ) :=
  contDiff_lieFlow_apply hχ (-1)

theorem apply_fderiv_lieFlow {N : ℕ} {s σ : ℝ} {r : ℕ} {χ : PhaseSpace N s σ → ℝ}
    (hχ : IsHomogHamClass N s σ r χ) (t : ℝ) (z u v : PhaseSpace N s σ) :
    phaseSymplecticForm N s σ (fderiv ℝ (lieFlow hχ t) z u) (fderiv ℝ (lieFlow hχ t) z v) =
      phaseSymplecticForm N s σ u v :=
  (phaseSymplecticForm N s σ).apply_fderiv_hamiltonianFlow _
    (Classical.choose_spec (lieTruncHam_lipschitz hχ))
    ((lieTruncHam_contDiff hχ).of_le (by norm_num)) t z u v

theorem norm_fderiv_hamiltonianVectorField_le {N : ℕ} {s σ : ℝ} {r : ℕ}
    {χ : PhaseSpace N s σ → ℝ} (hχ : IsHomogHamClass N s σ r χ) (y : PhaseSpace N s σ) :
    ‖fderiv ℝ ((phaseSymplecticForm N s σ).hamiltonianVectorField χ) y‖ ≤
      ((r : ℝ) + 1) * hamVecNorm N s σ χ * ‖y‖ ^ r := by
  obtain ⟨MX, ⟨hMXsymm, hMX⟩, -⟩ := hχ.existsUnique_symmVecField
  have hXeq : (phaseSymplecticForm N s σ).hamiltonianVectorField χ = fun w ↦ MX (fun _ ↦ w) :=
    funext hMX
  have hd := hasFDerivAt_symmMultilinear_diag MX hMXsymm y
  rw [← hXeq] at hd
  have hM0 : 0 ≤ hamVecNorm N s σ χ := hamVecNorm_nonneg N s σ χ
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  rw [hd.fderiv]
  simp only [smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousMultilinearMap.apply_apply, ContinuousMultilinearMap.curryLeft_apply, norm_smul,
    Real.norm_eq_abs, Nat.cast_add, Nat.cast_one]
  rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ (r : ℝ) + 1)]
  let varg : Fin (r + 1) → PhaseSpace N s σ :=
    @Fin.cons r (fun _ ↦ PhaseSpace N s σ) v (fun _ ↦ y)
  have hpol : ‖MX varg‖ ≤ hamVecNorm N s σ χ * (‖v‖ * ‖y‖ ^ r) := by
    have h0 := norm_symmMultilinear_le_homogPolyNorm (by omega) MX hMXsymm varg
    have hprod : (∏ i : Fin (r + 1), ‖varg i‖) = ‖v‖ * ‖y‖ ^ r := by
      rw [Fin.prod_univ_succ]; simp [varg]
    rwa [← hXeq, ← hamVecNorm_def, hprod] at h0
  change ((r : ℝ) + 1) * ‖MX varg‖ ≤ _
  calc ((r : ℝ) + 1) * ‖MX varg‖
      ≤ ((r : ℝ) + 1) * (hamVecNorm N s σ χ * (‖v‖ * ‖y‖ ^ r)) := by gcongr
    _ = (((r : ℝ) + 1) * hamVecNorm N s σ χ * ‖y‖ ^ r) * ‖v‖ := by ring

private lemma lieVectorField_norm_bound_on_ball {N : ℕ} {s σ : ℝ} {r : ℕ} (hr : 1 ≤ r)
    {χ : PhaseSpace N s σ → ℝ} (hχ : IsHomogHamClass N s σ r χ)
    {y : PhaseSpace N s σ} (hy : ‖y‖ < lieOuterRadius r (hamVecNorm N s σ χ)) :
    ‖(phaseSymplecticForm N s σ).hamiltonianVectorField χ y‖ ≤ (1 / 8 : ℝ) * ‖y‖ ∧
      ‖fderiv ℝ ((phaseSymplecticForm N s σ).hamiltonianVectorField χ) y‖ ≤ (1 / 8 : ℝ) := by
  let M := hamVecNorm N s σ χ
  let R := lieOuterRadius r M
  have hM0 : 0 ≤ M := hamVecNorm_nonneg N s σ χ
  have hMle : M ≤ max 1 M := le_max_right 1 M
  have hrp : (0 : ℝ) < (r : ℝ) + 1 := by positivity
  have hmax : (0 : ℝ) < max 1 M := lt_of_lt_of_le zero_lt_one (le_max_left 1 M)
  have hR_le1 : R ≤ 1 := lieOuterRadius_le_one r M
  have hMr_le : M * R ^ r ≤ 1 / (8 * ((r : ℝ) + 1)) := by
    have hR1 : R ^ r ≤ R := by
      rcases r with _ | r'
      · omega
      · exact pow_le_of_le_one (lieOuterRadius_pos _ M).le hR_le1 (Nat.succ_ne_zero r')
    calc M * R ^ r ≤ M * R := mul_le_mul_of_nonneg_left hR1 hM0
      _ ≤ max 1 M * R := mul_le_mul_of_nonneg_right hMle (lieOuterRadius_pos r M).le
      _ = 1 / (8 * ((r : ℝ) + 1)) := by
          rw [show R = (8 * ((r : ℝ) + 1) * max 1 M)⁻¹ from lieOuterRadius_def r M]
          field_simp [hmax.ne', hrp.ne']
  have hyr : ‖y‖ ^ r ≤ R ^ r := pow_le_pow_left₀ (norm_nonneg _) hy.le r
  have h1 : ‖(phaseSymplecticForm N s σ).hamiltonianVectorField χ y‖ ≤ (1 / 8 : ℝ) * ‖y‖ := by
    have hpow : ‖y‖ ^ (r + 1) = ‖y‖ ^ r * ‖y‖ := pow_succ _ _
    have hbase := (hχ.norm_hamiltonianVectorField_le y).trans_eq (by rw [hpow, ← mul_assoc])
    refine hbase.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg y))
    have hle1 : (1 : ℝ) / (8 * ((r : ℝ) + 1)) ≤ 1 / 8 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
    exact (mul_le_mul_of_nonneg_left hyr hM0).trans (hMr_le.trans hle1)
  have h2 : ‖fderiv ℝ ((phaseSymplecticForm N s σ).hamiltonianVectorField χ) y‖ ≤ (1 / 8 : ℝ) :=
    calc ‖fderiv ℝ ((phaseSymplecticForm N s σ).hamiltonianVectorField χ) y‖
        ≤ ((r : ℝ) + 1) * M * ‖y‖ ^ r := norm_fderiv_hamiltonianVectorField_le hχ y
      _ ≤ ((r : ℝ) + 1) * (M * R ^ r) := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hyr hM0) hrp.le
      _ ≤ ((r : ℝ) + 1) * (1 / (8 * ((r : ℝ) + 1))) := mul_le_mul_of_nonneg_left hMr_le hrp.le
      _ = (1 / 8 : ℝ) := by field_simp [hrp.ne']
  exact ⟨h1, h2⟩

private lemma lieFlow_norm_le_two_mul_dir {N : ℕ} {s σ : ℝ} {r : ℕ} (hr : 1 ≤ r)
    {χ : PhaseSpace N s σ → ℝ} (hχ : IsHomogHamClass N s σ r χ)
    {z : PhaseSpace N s σ} (hz : ‖z‖ < lieFlowRadius r (hamVecNorm N s σ χ)) (hz0 : z ≠ 0)
    (dir : ℝ) (hdir : dir = 1 ∨ dir = -1) :
    ∀ u ∈ Icc (0 : ℝ) 1, ‖lieFlow hχ (dir * u) z‖ ≤ 2 * ‖z‖ := by
  let R := lieOuterRadius r (hamVecNorm N s σ χ)
  have hz2 : 2 * ‖z‖ < R := by linarith [lieFlowRadius_def r (hamVecNorm N s σ χ)]
  have hcon : Continuous fun s' : ℝ ↦ ‖lieFlow hχ (dir * s') z‖ :=
    ((lieFlow hχ).continuous (continuous_const.mul continuous_id) continuous_const).norm
  by_contra hno; push Not at hno
  let S : Set ℝ := { s' ∈ Icc (0 : ℝ) 1 | 2 * ‖z‖ < ‖lieFlow hχ (dir * s') z‖ }
  have hSne : S.Nonempty := let ⟨u, hu, hgt⟩ := hno; ⟨u, hu, hgt⟩
  let s₀ := sInf S
  have hS_bdd : BddBelow S := ⟨0, fun _ ht ↦ ht.1.1⟩
  have hs₀_mem : s₀ ∈ Icc (0 : ℝ) 1 := by
    refine ⟨le_csInf hSne fun _ ht ↦ ht.1.1, ?_⟩
    exact (csInf_le hS_bdd hSne.some_mem).trans hSne.some_mem.1.2
  have hnorm_s₀ : ‖lieFlow hχ (dir * s₀) z‖ = 2 * ‖z‖ := by
    have hle : ‖lieFlow hχ (dir * s₀) z‖ ≤ 2 * ‖z‖ := by
      by_contra hgt; push Not at hgt
      have hopen : IsOpen { s' : ℝ | 2 * ‖z‖ < ‖lieFlow hχ (dir * s') z‖ } :=
        isOpen_lt continuous_const hcon
      obtain ⟨δ, hδ0, hδ⟩ := Metric.isOpen_iff.mp hopen s₀ hgt
      have hs₀_pos : 0 < s₀ := by
        by_contra hle0
        have h0 : s₀ = 0 := le_antisymm (not_lt.mp hle0) hs₀_mem.1
        rw [h0, mul_zero, lieFlow_zero] at hgt; linarith [norm_nonneg z]
      let s₁ := max 0 (s₀ - min (δ / 2) (s₀ / 2))
      have hs₁_lt : s₁ < s₀ :=
        max_lt hs₀_pos (by linarith [lt_min (half_pos hδ0) (half_pos hs₀_pos)])
      have hs₁_mem : s₁ ∈ S := by
        refine ⟨⟨le_max_left _ _, hs₁_lt.le.trans hs₀_mem.2⟩, hδ ?_⟩
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> [linarith [le_max_right (0 : ℝ) (s₀ - min (δ / 2) (s₀ / 2)),
          min_le_left (δ / 2) (s₀ / 2)]; linarith]
      exact (csInf_le hS_bdd hs₁_mem).not_gt hs₁_lt
    have hge : 2 * ‖z‖ ≤ ‖lieFlow hχ (dir * s₀) z‖ := by
      have hclo : s₀ ∈ closure S := csInf_mem_closure hSne hS_bdd
      exact (isClosed_le continuous_const hcon).closure_subset_iff.mpr
        (fun t (ht : t ∈ S) ↦ ht.2.le) hclo
    exact le_antisymm hle hge
  have hle_on : ∀ τ ∈ uIcc (0 : ℝ) (dir * s₀), ‖lieFlow hχ τ z‖ ≤ 2 * ‖z‖ := fun τ hτ ↦ by
    have hτ_eq : ∃ u ∈ Icc (0 : ℝ) s₀, τ = dir * u := by
      rcases hdir with rfl | rfl
      · rw [one_mul] at hτ; rw [uIcc_of_le hs₀_mem.1] at hτ; exact ⟨τ, hτ, (one_mul τ).symm⟩
      · rw [uIcc_of_ge (by linarith [hs₀_mem.1])] at hτ
        exact ⟨-τ, ⟨by linarith [hτ.2], by linarith [hτ.1]⟩, by ring⟩
    obtain ⟨u, hu, rfl⟩ := hτ_eq
    by_contra hgt; push Not at hgt
    have hu_mem : u ∈ S := ⟨⟨hu.1, hu.2.trans hs₀_mem.2⟩, hgt⟩
    have hlt : u < s₀ := lt_of_le_of_ne hu.2 fun heq ↦ by
      rw [heq, hnorm_s₀] at hgt; exact lt_irrefl _ hgt
    exact (csInf_le hS_bdd hu_mem).not_gt hlt
  have hint_eq := TauCeti.flowOfLipschitz_eq_add_integral
    (Classical.choose_spec (lieTruncHam_lipschitz hχ)) z (dir * s₀)
  rw [← TauCeti.SymplecticForm.hamiltonianFlow_eq] at hint_eq
  change lieFlow hχ (dir * s₀) z = z + ∫ τ in (0 : ℝ)..(dir * s₀),
    (phaseSymplecticForm N s σ).hamiltonianVectorField (lieTruncHam r χ) (lieFlow hχ τ z) at hint_eq
  have hX_bnd : ∀ τ ∈ uIoc (0 : ℝ) (dir * s₀),
      ‖(phaseSymplecticForm N s σ).hamiltonianVectorField (lieTruncHam r χ) (lieFlow hχ τ z)‖ ≤
        (1 / 4 : ℝ) * ‖z‖ := fun τ hτ ↦ by
    have hτ_le := hle_on τ (uIoc_subset_uIcc hτ)
    have hτ_lt : ‖lieFlow hχ τ z‖ < R := hτ_le.trans_lt hz2
    rw [(phaseSymplecticForm N s σ).hamiltonianVectorField_congr_of_eventuallyEq
      (lieTruncHam_eventuallyEq r χ (mem_ball_zero_iff.mpr hτ_lt))]
    exact (lieVectorField_norm_bound_on_ball hr hχ hτ_lt).1.trans (by nlinarith)
  have hnorm_int := intervalIntegral.norm_integral_le_of_norm_le_const hX_bnd
  have hlen : |dir * s₀ - 0| = s₀ := by
    rw [sub_zero, abs_mul, abs_of_nonneg hs₀_mem.1]
    rcases hdir with rfl | rfl <;> norm_num
  rw [hlen] at hnorm_int
  have hstep : ‖lieFlow hχ (dir * s₀) z‖ ≤ ‖z‖ + (1 / 4 : ℝ) * ‖z‖ * s₀ :=
    calc ‖lieFlow hχ (dir * s₀) z‖
        ≤ ‖z‖ + ‖∫ τ in (0 : ℝ)..(dir * s₀), _‖ := by rw [hint_eq]; exact norm_add_le _ _
      _ ≤ ‖z‖ + (1 / 4 : ℝ) * ‖z‖ * s₀ := by gcongr
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  nlinarith [hs₀_mem.2, hnorm_s₀]

private lemma lieFlow_norm_le_two_mul_aux {N : ℕ} {s σ : ℝ} {r : ℕ} (hr : 1 ≤ r)
    {χ : PhaseSpace N s σ → ℝ} (hχ : IsHomogHamClass N s σ r χ)
    {z : PhaseSpace N s σ} (hz : ‖z‖ < lieFlowRadius r (hamVecNorm N s σ χ)) :
    ∀ t ∈ Icc (-1 : ℝ) 1, ‖lieFlow hχ t z‖ < lieOuterRadius r (hamVecNorm N s σ χ) ∧
      ‖lieFlow hχ t z‖ ≤ 2 * ‖z‖ := by
  let R := lieOuterRadius r (hamVecNorm N s σ χ)
  have hR_pos : 0 < R := lieOuterRadius_pos r _
  have hz2 : 2 * ‖z‖ < R := by linarith [lieFlowRadius_def r (hamVecNorm N s σ χ)]
  by_cases hz0 : z = 0
  · subst hz0
    have hX0 : (phaseSymplecticForm N s σ).hamiltonianVectorField (lieTruncHam r χ) 0 = 0 := by
      rw [(phaseSymplecticForm N s σ).hamiltonianVectorField_congr_of_eventuallyEq
        (lieTruncHam_eventuallyEq r χ (mem_ball_zero_iff.mpr (by simpa using hR_pos))),
        hχ.hamiltonianVectorField_zero]
    have hrest : ∀ t : ℝ, lieFlow hχ t 0 = 0 := by
      simpa only [lieFlow, TauCeti.SymplecticForm.hamiltonianFlow_eq] using
        (TauCeti.forall_flowOfLipschitz_eq_self_iff _ 0).mpr hX0
    intro t _; simp [hrest t, show (0 : ℝ) < lieOuterRadius r (hamVecNorm N s σ χ) from hR_pos]
  suffices hclosed : ∀ t ∈ Icc (-1 : ℝ) 1, ‖lieFlow hχ t z‖ ≤ 2 * ‖z‖ from
    fun t ht ↦ ⟨(hclosed t ht).trans_lt hz2, hclosed t ht⟩
  intro t ht
  rcases le_total 0 t with ht0 | ht0
  · simpa using lieFlow_norm_le_two_mul_dir hr hχ hz hz0 1 (Or.inl rfl) t ⟨ht0, ht.2⟩
  · have hneg := lieFlow_norm_le_two_mul_dir hr hχ hz hz0 (-1) (Or.inr rfl) (-t)
      ⟨by linarith, by linarith [ht.1]⟩
    simpa using hneg

theorem lieFlow_norm_le {N : ℕ} {s σ : ℝ} {r : ℕ} (hr : 1 ≤ r)
    {χ : PhaseSpace N s σ → ℝ} (hχ : IsHomogHamClass N s σ r χ)
    {z : PhaseSpace N s σ} (hz : z ∈ Metric.ball 0 (lieFlowRadius r (hamVecNorm N s σ χ)))
    {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    ‖lieFlow hχ t z‖ ≤ 2 * ‖z‖ :=
  (lieFlow_norm_le_two_mul_aux hr hχ (mem_ball_zero_iff.mp hz) t ht).2

theorem lieFlow_mem_outerBall {N : ℕ} {s σ : ℝ} {r : ℕ} (hr : 1 ≤ r)
    {χ : PhaseSpace N s σ → ℝ} (hχ : IsHomogHamClass N s σ r χ)
    {z : PhaseSpace N s σ} (hz : z ∈ Metric.ball 0 (lieFlowRadius r (hamVecNorm N s σ χ)))
    {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    lieFlow hχ t z ∈ Metric.ball 0 (lieOuterRadius r (hamVecNorm N s σ χ)) :=
  mem_ball_zero_iff.mpr (lieFlow_norm_le_two_mul_aux hr hχ (mem_ball_zero_iff.mp hz) t ht).1

theorem hasDerivAt_lieFlow {N : ℕ} {s σ : ℝ} {r : ℕ} (hr : 1 ≤ r)
    {χ : PhaseSpace N s σ → ℝ} (hχ : IsHomogHamClass N s σ r χ)
    {z : PhaseSpace N s σ} (hz : z ∈ Metric.ball 0 (lieFlowRadius r (hamVecNorm N s σ χ)))
    {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    HasDerivAt (fun τ ↦ lieFlow hχ τ z)
      ((phaseSymplecticForm N s σ).hamiltonianVectorField χ (lieFlow hχ t z)) t := by
  have hd := (phaseSymplecticForm N s σ).hasDerivAt_hamiltonianFlow (lieTruncHam r χ)
    (Classical.choose_spec (lieTruncHam_lipschitz hχ)) z t
  have heq := (phaseSymplecticForm N s σ).hamiltonianVectorField_congr_of_eventuallyEq
    (lieTruncHam_eventuallyEq r χ (lieFlow_mem_outerBall hr hχ hz ht))
  exact hd.congr_deriv heq

theorem lieTransform_norm_le {N : ℕ} {s σ : ℝ} {r : ℕ} (hr : 1 ≤ r)
    {χ : PhaseSpace N s σ → ℝ} (hχ : IsHomogHamClass N s σ r χ)
    {z : PhaseSpace N s σ} (hz : z ∈ Metric.ball 0 (lieFlowRadius r (hamVecNorm N s σ χ))) :
    ‖lieTransform hχ z‖ ≤ 2 * ‖z‖ :=
  lieFlow_norm_le hr hχ hz (by norm_num)

theorem lieTransformInv_norm_le {N : ℕ} {s σ : ℝ} {r : ℕ} (hr : 1 ≤ r)
    {χ : PhaseSpace N s σ → ℝ} (hχ : IsHomogHamClass N s σ r χ)
    {z : PhaseSpace N s σ} (hz : z ∈ Metric.ball 0 (lieFlowRadius r (hamVecNorm N s σ χ))) :
    ‖lieTransformInv hχ z‖ ≤ 2 * ‖z‖ :=
  lieFlow_norm_le hr hχ hz (by norm_num)

theorem norm_fderiv_lieFlow_le {N : ℕ} {s σ : ℝ} {r : ℕ} (hr : 1 ≤ r)
    {χ : PhaseSpace N s σ → ℝ} (hχ : IsHomogHamClass N s σ r χ)
    {z : PhaseSpace N s σ} (hz : z ∈ Metric.ball 0 (lieFlowRadius r (hamVecNorm N s σ χ)))
    {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    ‖fderiv ℝ (lieFlow hχ t) z‖ ≤ 2 := by
  have hL := Classical.choose_spec (lieTruncHam_lipschitz hχ)
  have hXs : ContDiff ℝ 1 ((phaseSymplecticForm N s σ).hamiltonianVectorField (lieTruncHam r χ)) :=
    (phaseSymplecticForm N s σ).contDiff_hamiltonianVectorField
      ((lieTruncHam_contDiff hχ).of_le (by norm_num))
  have hcon_fd : Continuous fun τ : ℝ ↦ ‖fderiv ℝ (lieFlow hχ τ) z‖ := by
    simpa only [lieFlow, TauCeti.SymplecticForm.hamiltonianFlow_eq] using
      (TauCeti.continuous_fderiv_flowOfLipschitz hL hXs z).norm
  have hDV : ∀ τ ∈ Icc (-1 : ℝ) 1,
      ‖fderiv ℝ ((phaseSymplecticForm N s σ).hamiltonianVectorField (lieTruncHam r χ))
        (lieFlow hχ τ z)‖ ≤ (1 / 8 : ℝ) := fun τ hτ ↦ by
    have hmem := lieFlow_mem_outerBall hr hχ hz hτ
    have hfeq : (phaseSymplecticForm N s σ).hamiltonianVectorField (lieTruncHam r χ) =ᶠ[nhds
        (lieFlow hχ τ z)] (phaseSymplecticForm N s σ).hamiltonianVectorField χ :=
      Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hmem) fun y hy ↦
        (phaseSymplecticForm N s σ).hamiltonianVectorField_congr_of_eventuallyEq
          (lieTruncHam_eventuallyEq r χ hy)
    rw [hfeq.fderiv_eq]
    exact (lieVectorField_norm_bound_on_ball hr hχ (mem_ball_zero_iff.mp hmem)).2
  let M : ℝ := sSup ((fun τ ↦ ‖fderiv ℝ (lieFlow hχ τ) z‖) '' Icc (-1) 1)
  have hbdd : ∀ τ ∈ Icc (-1 : ℝ) 1, ‖fderiv ℝ (lieFlow hχ τ) z‖ ≤ M := fun τ hτ ↦
    le_csSup (isCompact_Icc.image hcon_fd).bddAbove ⟨τ, hτ, rfl⟩
  have hM_le : ∀ τ ∈ Icc (-1 : ℝ) 1, ‖fderiv ℝ (lieFlow hχ τ) z‖ ≤ 1 + (1 / 8 : ℝ) * M := by
    intro τ hτ
    have hvar := TauCeti.fderiv_flowOfLipschitz_eq_id_add_integral hL hXs z τ
    rw [← TauCeti.SymplecticForm.hamiltonianFlow_eq] at hvar
    change fderiv ℝ (lieFlow hχ τ) z = ContinuousLinearMap.id ℝ _ +
      ∫ u in (0 : ℝ)..τ, _ at hvar
    rw [hvar]
    have hint_bnd : ‖∫ u in (0 : ℝ)..τ,
        (fderiv ℝ ((phaseSymplecticForm N s σ).hamiltonianVectorField (lieTruncHam r χ))
          (lieFlow hχ u z)).comp (fderiv ℝ (lieFlow hχ u) z)‖ ≤ (1 / 8 : ℝ) * M := by
      have h1 : ∀ u ∈ uIoc (0 : ℝ) τ,
          ‖(fderiv ℝ ((phaseSymplecticForm N s σ).hamiltonianVectorField (lieTruncHam r χ))
            (lieFlow hχ u z)).comp (fderiv ℝ (lieFlow hχ u) z)‖ ≤ (1 / 8 : ℝ) * M := by
        intro u hu
        have huI : u ∈ Icc (-1 : ℝ) 1 := by
          have := uIoc_subset_uIcc hu
          rcases le_total 0 τ with h0 | h0
          · rw [uIcc_of_le h0] at this; exact ⟨by linarith [this.1], this.2.trans hτ.2⟩
          · rw [uIcc_of_ge h0] at this; exact ⟨hτ.1.trans this.1, by linarith [this.2]⟩
        exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul (hDV u huI) (hbdd u huI) (norm_nonneg _) (by positivity))
      have hlen : |τ - 0| ≤ 1 := by rw [sub_zero, abs_le]; exact hτ
      have hM0 : 0 ≤ M := (norm_nonneg (fderiv ℝ (lieFlow hχ 0) z)).trans (hbdd 0 (by norm_num))
      exact (intervalIntegral.norm_integral_le_of_norm_le_const h1).trans (by nlinarith)
    have hid_n : ‖ContinuousLinearMap.id ℝ (PhaseSpace N s σ)‖ ≤ 1 :=
      ContinuousLinearMap.norm_id_le
    exact (norm_add_le (ContinuousLinearMap.id ℝ (PhaseSpace N s σ)) _).trans
      (add_le_add hid_n hint_bnd)
  have hM_sup : M ≤ 1 + (1 / 8 : ℝ) * M := by
    refine csSup_le (Set.Nonempty.image _ ⟨0, by norm_num⟩) ?_
    rintro _ ⟨τ, hτ, rfl⟩; exact hM_le τ hτ
  exact (hbdd t ht).trans (by linarith)

theorem norm_sub_lieFlow_le {N : ℕ} {s σ : ℝ} {r : ℕ} (hr : 1 ≤ r)
    {χ : PhaseSpace N s σ → ℝ} (hχ : IsHomogHamClass N s σ r χ)
    {z : PhaseSpace N s σ} (hz : z ∈ Metric.ball 0 (lieFlowRadius r (hamVecNorm N s σ χ)))
    {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    ‖z - lieFlow hχ t z‖ ≤ |t| * 2 ^ (r + 1) * hamVecNorm N s σ χ * ‖z‖ ^ (r + 1) := by
  have hint_eq := TauCeti.flowOfLipschitz_eq_add_integral
    (Classical.choose_spec (lieTruncHam_lipschitz hχ)) z t
  rw [← TauCeti.SymplecticForm.hamiltonianFlow_eq] at hint_eq
  have hsub : z - lieFlow hχ t z = -∫ τ in (0 : ℝ)..t,
      (phaseSymplecticForm N s σ).hamiltonianVectorField (lieTruncHam r χ) (lieFlow hχ τ z) := by
    change lieFlow hχ t z = z + ∫ τ in (0 : ℝ)..t, _ at hint_eq
    rw [hint_eq]; abel
  rw [hsub, norm_neg]
  have hbnd : ∀ τ ∈ uIoc (0 : ℝ) t,
      ‖(phaseSymplecticForm N s σ).hamiltonianVectorField (lieTruncHam r χ) (lieFlow hχ τ z)‖ ≤
        2 ^ (r + 1) * hamVecNorm N s σ χ * ‖z‖ ^ (r + 1) := fun τ hτ ↦ by
    have hτI : τ ∈ Icc (-1 : ℝ) 1 := by
      have := uIoc_subset_uIcc hτ
      rcases le_total 0 t with h0 | h0
      · rw [uIcc_of_le h0] at this; exact ⟨by linarith [this.1], this.2.trans ht.2⟩
      · rw [uIcc_of_ge h0] at this; exact ⟨ht.1.trans this.1, by linarith [this.2]⟩
    have hmem := lieFlow_mem_outerBall hr hχ hz hτI
    rw [(phaseSymplecticForm N s σ).hamiltonianVectorField_congr_of_eventuallyEq
      (lieTruncHam_eventuallyEq r χ hmem)]
    calc ‖(phaseSymplecticForm N s σ).hamiltonianVectorField χ (lieFlow hχ τ z)‖
        ≤ hamVecNorm N s σ χ * ‖lieFlow hχ τ z‖ ^ (r + 1) :=
          hχ.norm_hamiltonianVectorField_le _
      _ ≤ hamVecNorm N s σ χ * (2 * ‖z‖) ^ (r + 1) := by
          gcongr
          · exact hamVecNorm_nonneg N s σ χ
          · exact lieFlow_norm_le hr hχ hz hτI
      _ = 2 ^ (r + 1) * hamVecNorm N s σ χ * ‖z‖ ^ (r + 1) := by rw [mul_pow]; ring
  have hni := intervalIntegral.norm_integral_le_of_norm_le_const hbnd
  rw [sub_zero] at hni; exact hni.trans_eq (by ring)

theorem norm_sub_lieTransform_le {N : ℕ} {s σ : ℝ} {r : ℕ} (hr : 1 ≤ r)
    {χ : PhaseSpace N s σ → ℝ} (hχ : IsHomogHamClass N s σ r χ)
    {z : PhaseSpace N s σ} (hz : z ∈ Metric.ball 0 (lieFlowRadius r (hamVecNorm N s σ χ))) :
    ‖z - lieTransform hχ z‖ ≤ 2 ^ (r + 1) * hamVecNorm N s σ χ * ‖z‖ ^ (r + 1) := by
  rw [lieTransform_def]; simpa using norm_sub_lieFlow_le hr hχ hz (t := 1) (by norm_num)

theorem norm_lieTransform_sub_add_vectorField_le {N : ℕ} {s σ : ℝ} {r : ℕ} (hr : 1 ≤ r)
    {χ : PhaseSpace N s σ → ℝ} (hχ : IsHomogHamClass N s σ r χ)
    {z : PhaseSpace N s σ} (hz : z ∈ Metric.ball 0 (lieFlowRadius r (hamVecNorm N s σ χ))) :
    ‖lieTransform hχ z - (z + (phaseSymplecticForm N s σ).hamiltonianVectorField χ z)‖ ≤
      ((r : ℝ) + 1) * 2 ^ (2 * r + 1) * hamVecNorm N s σ χ ^ 2 * ‖z‖ ^ (2 * r + 1) := by
  let M := hamVecNorm N s σ χ
  let X := (phaseSymplecticForm N s σ).hamiltonianVectorField χ
  have hM0 : 0 ≤ M := hamVecNorm_nonneg N s σ χ
  have h1 := TauCeti.flowOfLipschitz_eq_add_integral
    (Classical.choose_spec (lieTruncHam_lipschitz hχ)) z 1
  rw [← TauCeti.SymplecticForm.hamiltonianFlow_eq] at h1
  change lieFlow hχ 1 z = z + ∫ τ in (0 : ℝ)..1,
    (phaseSymplecticForm N s σ).hamiltonianVectorField (lieTruncHam r χ) (lieFlow hχ τ z) at h1
  have hcongr : ∫ τ in (0 : ℝ)..1,
      (phaseSymplecticForm N s σ).hamiltonianVectorField (lieTruncHam r χ) (lieFlow hχ τ z) =
      ∫ τ in (0 : ℝ)..1, X (lieFlow hχ τ z) :=
    intervalIntegral.integral_congr fun τ hτ ↦ by
      rw [uIcc_of_le zero_le_one] at hτ
      have hmem := lieFlow_mem_outerBall hr hχ hz ⟨by linarith [hτ.1], hτ.2⟩
      exact (phaseSymplecticForm N s σ).hamiltonianVectorField_congr_of_eventuallyEq
        (lieTruncHam_eventuallyEq r χ hmem)
  have hdiff : lieTransform hχ z - (z + X z) =
      ∫ τ in (0 : ℝ)..1, (X (lieFlow hχ τ z) - X z) := by
    rw [lieTransform_def, h1, hcongr]
    have hc : ∫ _ in (0 : ℝ)..1, X z = X z := by simp
    have hi1 : IntervalIntegrable (fun τ ↦ X (lieFlow hχ τ z)) MeasureTheory.volume 0 1 :=
      (hχ.contDiff_hamiltonianVectorField.continuous.comp
        ((lieFlow hχ).continuous continuous_id continuous_const)).intervalIntegrable 0 1
    have hi2 : IntervalIntegrable (fun _ : ℝ ↦ X z) MeasureTheory.volume 0 1 :=
      intervalIntegrable_const
    rw [add_sub_add_left_eq_sub, intervalIntegral.integral_sub hi1 hi2, hc]
  rw [hdiff]
  have hLip : ∀ τ ∈ uIoc (0 : ℝ) 1,
      ‖X (lieFlow hχ τ z) - X z‖ ≤
        ((r : ℝ) + 1) * 2 ^ (2 * r + 1) * M ^ 2 * ‖z‖ ^ (2 * r + 1) := fun τ hτ ↦ by
    rw [uIoc_of_le zero_le_one] at hτ
    have hτI : τ ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hτ.1], hτ.2⟩
    have hconv : Convex ℝ (Metric.closedBall (0 : PhaseSpace N s σ) (2 * ‖z‖)) :=
      convex_closedBall _ _
    have hD_bnd : ∀ y ∈ Metric.closedBall (0 : PhaseSpace N s σ) (2 * ‖z‖),
        ‖fderiv ℝ X y‖ ≤ ((r : ℝ) + 1) * 2 ^ r * M * ‖z‖ ^ r := fun y hy ↦ by
      rw [Metric.mem_closedBall, dist_zero_right] at hy
      calc ‖fderiv ℝ X y‖
          ≤ ((r : ℝ) + 1) * M * ‖y‖ ^ r := norm_fderiv_hamiltonianVectorField_le hχ y
        _ ≤ ((r : ℝ) + 1) * M * (2 * ‖z‖) ^ r := by gcongr
        _ = ((r : ℝ) + 1) * 2 ^ r * M * ‖z‖ ^ r := by rw [mul_pow]; ring
    have hmv := hconv.norm_image_sub_le_of_norm_fderiv_le
      (fun y _ ↦ hχ.contDiff_hamiltonianVectorField.differentiable (by simp) y) hD_bnd
      (mem_closedBall_zero_iff.mpr (by linarith [norm_nonneg z]))
      (mem_closedBall_zero_iff.mpr (lieFlow_norm_le hr hχ hz hτI))
    have hsub_z : ‖lieFlow hχ τ z - z‖ ≤ 2 ^ (r + 1) * M * ‖z‖ ^ (r + 1) := by
      rw [norm_sub_rev]
      calc ‖z - lieFlow hχ τ z‖ ≤ |τ| * 2 ^ (r + 1) * M * ‖z‖ ^ (r + 1) :=
            norm_sub_lieFlow_le hr hχ hz hτI
        _ ≤ 1 * 2 ^ (r + 1) * M * ‖z‖ ^ (r + 1) := by
            gcongr; rw [abs_le]; constructor <;> linarith [hτ.1, hτ.2]
        _ = 2 ^ (r + 1) * M * ‖z‖ ^ (r + 1) := by ring
    calc ‖X (lieFlow hχ τ z) - X z‖
        ≤ ((r : ℝ) + 1) * 2 ^ r * M * ‖z‖ ^ r * ‖lieFlow hχ τ z - z‖ := hmv
      _ ≤ ((r : ℝ) + 1) * 2 ^ r * M * ‖z‖ ^ r * (2 ^ (r + 1) * M * ‖z‖ ^ (r + 1)) := by
          gcongr
      _ = ((r : ℝ) + 1) * 2 ^ (2 * r + 1) * M ^ 2 * ‖z‖ ^ (2 * r + 1) := by
          rw [show (2 : ℝ) ^ (2 * r + 1) = 2 ^ r * 2 ^ (r + 1) by rw [← pow_add]; ring_nf]
          rw [show ‖z‖ ^ (2 * r + 1) = ‖z‖ ^ r * ‖z‖ ^ (r + 1) by rw [← pow_add]; ring_nf]
          ring
  have hni := intervalIntegral.norm_integral_le_of_norm_le_const hLip
  simpa using hni

private lemma reflectPhase_coeff_local {N : ℕ} {s σ : ℝ} (u v : WeightedSeq N s σ)
    (huv : ∀ j, toSiteSeq u j = -toSiteSeq v (reflectIdx N j)) (k : LatticeIdx N) :
    u.coeff k = if 1 ≤ k.1 then v.coeff k else -v.coeff k := by
  let eR : LatticeIdx N ≃ LatticeIdx N :=
    ⟨reflectIdx N, reflectIdx N, reflectIdx_reflectIdx N, reflectIdx_reflectIdx N⟩
  rw [← ofSiteSeq_toSiteSeq u, ← ofSiteSeq_toSiteSeq v, ofSiteSeq_coeff, ofSiteSeq_coeff,
    ← Equiv.sum_comp eR]
  have h1 : (∑ x : LatticeIdx N, toSiteSeq u (eR x) * fourierBasisPBC N k (eR x)) =
      ∑ x : LatticeIdx N, -toSiteSeq v x * fourierBasisPBC N k (reflectIdx N x) :=
    Finset.sum_congr rfl fun j _ ↦ by
      change toSiteSeq u (reflectIdx N j) * fourierBasisPBC N k (reflectIdx N j) = _
      rw [huv, reflectIdx_reflectIdx]
  rw [h1]; simp_rw [fourierBasisPBC_reflectIdx]; split_ifs
  · exact Finset.sum_congr rfl fun _ _ ↦ by ring
  · rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma norm_reflectPhase_local {N : ℕ} {s σ : ℝ} (z : PhaseSpace N s σ) :
    ‖reflectPhase N s σ z‖ = ‖z‖ := by
  refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  rw [PhaseSpace.norm_sq_eq, PhaseSpace.norm_sq_eq, WeightedSeq.norm_sq_eq,
    WeightedSeq.norm_sq_eq, WeightedSeq.norm_sq_eq, WeightedSeq.norm_sq_eq]
  have hf : ∀ k, (reflectPhase N s σ z).1.coeff k =
      if 1 ≤ k.1 then z.1.coeff k else -z.1.coeff k :=
    reflectPhase_coeff_local _ _ (toSiteSeq_reflectPhase_fst z)
  have hs : ∀ k, (reflectPhase N s σ z).2.coeff k =
      if 1 ≤ k.1 then z.2.coeff k else -z.2.coeff k :=
    reflectPhase_coeff_local _ _ (toSiteSeq_reflectPhase_snd z)
  congr 1
  · congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [hf]; split_ifs <;> ring
  · congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [hs]; split_ifs <;> ring

/-- `reflectPhase`-equivariance of `lieFlow` whenever `χ` is `reflectPhase`-invariant. -/
theorem lieFlow_reflectPhase {N : ℕ} {s σ : ℝ} {r : ℕ} {χ : PhaseSpace N s σ → ℝ}
    (hχ : IsHomogHamClass N s σ r χ) (hInv : ∀ y, χ (reflectPhase N s σ y) = χ y)
    (t : ℝ) (z : PhaseSpace N s σ) :
    lieFlow hχ t (reflectPhase N s σ z) = reflectPhase N s σ (lieFlow hχ t z) := by
  have htruncInv : ∀ y, lieTruncHam r χ (reflectPhase N s σ y) = lieTruncHam r χ y := fun y ↦ by
    simp only [lieTruncHam, lieCutoff, norm_reflectPhase_local, hInv]
  have hXeq : ∀ y, (phaseSymplecticForm N s σ).hamiltonianVectorField (lieTruncHam r χ)
      (reflectPhase N s σ y) =
      reflectPhase N s σ
        ((phaseSymplecticForm N s σ).hamiltonianVectorField (lieTruncHam r χ) y) := fun y ↦ by
    have hp := hamiltonianVectorField_comp_linearSymplectomorphism
      (isSymplectomorphism_reflectPhase N s σ)
      ((lieTruncHam_contDiff hχ).differentiable (by simp)) y
    rw [show (fun w ↦ lieTruncHam r χ (reflectPhase N s σ w)) = lieTruncHam r χ from
      funext htruncInv] at hp
    have hsym := congrArg (reflectPhase N s σ) hp
    simpa [reflectPhase_symm, reflectPhase_reflectPhase] using hsym.symm
  let Rclm : PhaseSpace N s σ →L[ℝ] PhaseSpace N s σ :=
    (reflectPhase N s σ).toLinearMap.toContinuousLinearMap
  have hγ : ∀ τ, HasDerivAt (fun τ ↦ reflectPhase N s σ (lieFlow hχ τ z))
      ((phaseSymplecticForm N s σ).hamiltonianVectorField (lieTruncHam r χ)
        (reflectPhase N s σ (lieFlow hχ τ z))) τ := fun τ ↦ by
    have hd := Rclm.hasFDerivAt.comp_hasDerivAt τ
      ((phaseSymplecticForm N s σ).hasDerivAt_hamiltonianFlow (lieTruncHam r χ)
        (Classical.choose_spec (lieTruncHam_lipschitz hχ)) z τ)
    refine hd.congr_deriv ?_
    change reflectPhase N s σ
      ((phaseSymplecticForm N s σ).hamiltonianVectorField (lieTruncHam r χ) (lieFlow hχ τ z)) = _
    rw [← hXeq]
  have hu := TauCeti.eq_flowOfLipschitz (Classical.choose_spec (lieTruncHam_lipschitz hχ)) hγ t
  rw [← TauCeti.SymplecticForm.hamiltonianFlow_eq] at hu
  change reflectPhase N s σ (lieFlow hχ t z) = lieFlow hχ t (reflectPhase N s σ (lieFlow hχ 0 z))
    at hu
  rw [lieFlow_zero] at hu; exact hu.symm

theorem lieTransform_reflectPhase {N : ℕ} {s σ : ℝ} {r : ℕ} {χ : PhaseSpace N s σ → ℝ}
    (hχ : IsHomogHamClass N s σ r χ) (hInv : ∀ y, χ (reflectPhase N s σ y) = χ y)
    (z : PhaseSpace N s σ) :
    lieTransform hχ (reflectPhase N s σ z) = reflectPhase N s σ (lieTransform hχ z) :=
  lieFlow_reflectPhase hχ hInv 1 z

theorem lieTransformInv_reflectPhase {N : ℕ} {s σ : ℝ} {r : ℕ} {χ : PhaseSpace N s σ → ℝ}
    (hχ : IsHomogHamClass N s σ r χ) (hInv : ∀ y, χ (reflectPhase N s σ y) = χ y)
    (z : PhaseSpace N s σ) :
    lieTransformInv hχ (reflectPhase N s σ z) = reflectPhase N s σ (lieTransformInv hχ z) :=
  lieFlow_reflectPhase hχ hInv (-1) z

theorem norm_fderiv_lieFlow_neg_at_flow_le {N : ℕ} {s σ : ℝ} {r : ℕ} (hr : 1 ≤ r)
    {χ : PhaseSpace N s σ → ℝ} (hχ : IsHomogHamClass N s σ r χ)
    {z : PhaseSpace N s σ} (hz : z ∈ Metric.ball 0 (lieFlowRadius r (hamVecNorm N s σ χ)))
    {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    ‖fderiv ℝ (lieFlow hχ (-t)) (lieFlow hχ t z)‖ ≤ 2 := by
  have hL := Classical.choose_spec (lieTruncHam_lipschitz hχ)
  have hXs : ContDiff ℝ 1
      ((phaseSymplecticForm N s σ).hamiltonianVectorField (lieTruncHam r χ)) :=
    (phaseSymplecticForm N s σ).contDiff_hamiltonianVectorField
      ((lieTruncHam_contDiff hχ).of_le (by norm_num))
  have hcon_fd : Continuous fun u₀ : ℝ ↦ ‖fderiv ℝ (lieFlow hχ u₀) (lieFlow hχ t z)‖ := by
    simpa only [lieFlow, TauCeti.SymplecticForm.hamiltonianFlow_eq] using
      (TauCeti.continuous_fderiv_flowOfLipschitz hL hXs (lieFlow hχ t z)).norm
  let M : ℝ := sSup
    ((fun u₀ ↦ ‖fderiv ℝ (lieFlow hχ (u₀ - t)) (lieFlow hχ t z)‖) '' Icc (-1) 1)
  have hM_bdd : ∀ u₀ ∈ Icc (-1 : ℝ) 1, ‖fderiv ℝ (lieFlow hχ (u₀ - t)) (lieFlow hχ t z)‖ ≤ M :=
    fun u₀ hu₀ ↦ le_csSup
      (isCompact_Icc.image (hcon_fd.comp (continuous_id.sub continuous_const))).bddAbove
      ⟨u₀, hu₀, rfl⟩
  have hM_le : ∀ u₀ ∈ Icc (-1 : ℝ) 1,
      ‖fderiv ℝ (lieFlow hχ (u₀ - t)) (lieFlow hχ t z)‖ ≤ 1 + (1 / 4 : ℝ) * M := fun u₀ hu₀ ↦ by
    have hvs := TauCeti.fderiv_flowOfLipschitz_eq_id_add_integral hL hXs (lieFlow hχ t z) (u₀ - t)
    rw [← TauCeti.SymplecticForm.hamiltonianFlow_eq] at hvs
    change fderiv ℝ (lieFlow hχ (u₀ - t)) (lieFlow hχ t z) = ContinuousLinearMap.id ℝ _ +
      ∫ u in (0 : ℝ)..(u₀ - t), _ at hvs
    rw [hvs]
    have hint_bnd : ‖∫ u in (0 : ℝ)..(u₀ - t),
        (fderiv ℝ ((phaseSymplecticForm N s σ).hamiltonianVectorField (lieTruncHam r χ))
          (lieFlow hχ u (lieFlow hχ t z))).comp (fderiv ℝ (lieFlow hχ u) (lieFlow hχ t z))‖ ≤
          (1 / 4 : ℝ) * M := by
      have hM0 : 0 ≤ M :=
        (norm_nonneg (fderiv ℝ (lieFlow hχ (t - t)) (lieFlow hχ t z))).trans (hM_bdd t ht)
      have hlen : |(u₀ - t) - 0| ≤ 2 := by
        rw [sub_zero, abs_le]; constructor <;> linarith [hu₀.1, hu₀.2, ht.1, ht.2]
      have h1 : ∀ u ∈ uIoc (0 : ℝ) (u₀ - t),
          ‖(fderiv ℝ ((phaseSymplecticForm N s σ).hamiltonianVectorField (lieTruncHam r χ))
            (lieFlow hχ u (lieFlow hχ t z))).comp (fderiv ℝ (lieFlow hχ u) (lieFlow hχ t z))‖ ≤
            (1 / 8 : ℝ) * M := fun u hu ↦ by
        have huI : u + t ∈ Icc (-1 : ℝ) 1 := by
          have := uIoc_subset_uIcc hu
          rcases le_total 0 (u₀ - t) with h0 | h0
          · rw [uIcc_of_le h0] at this
            exact ⟨by linarith [this.1, ht.1], by linarith [this.2, hu₀.2]⟩
          · rw [uIcc_of_ge h0] at this
            exact ⟨by linarith [this.1, hu₀.1], by linarith [this.2, ht.2]⟩
        have hmem := lieFlow_mem_outerBall hr hχ hz huI
        have hfeq : (phaseSymplecticForm N s σ).hamiltonianVectorField (lieTruncHam r χ) =ᶠ[nhds
            (lieFlow hχ (u + t) z)] (phaseSymplecticForm N s σ).hamiltonianVectorField χ :=
          Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hmem) fun y hy ↦
            (phaseSymplecticForm N s σ).hamiltonianVectorField_congr_of_eventuallyEq
              (lieTruncHam_eventuallyEq r χ hy)
        have hdv : ‖fderiv ℝ ((phaseSymplecticForm N s σ).hamiltonianVectorField (lieTruncHam r χ))
            (lieFlow hχ u (lieFlow hχ t z))‖ ≤ (1 / 8 : ℝ) := by
          rw [(lieFlow_add hχ u t z).symm, hfeq.fderiv_eq]
          exact (lieVectorField_norm_bound_on_ball hr hχ (mem_ball_zero_iff.mp hmem)).2
        have hfd_u : ‖fderiv ℝ (lieFlow hχ u) (lieFlow hχ t z)‖ ≤ M := by
          have hu_eq : u = (u + t) - t := by ring
          rw [hu_eq]; exact hM_bdd (u + t) huI
        exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul hdv hfd_u (norm_nonneg _) (by positivity))
      exact (intervalIntegral.norm_integral_le_of_norm_le_const h1).trans (by nlinarith)
    have hid_n : ‖ContinuousLinearMap.id ℝ (PhaseSpace N s σ)‖ ≤ 1 :=
      ContinuousLinearMap.norm_id_le
    exact (norm_add_le (ContinuousLinearMap.id ℝ (PhaseSpace N s σ)) _).trans
      (add_le_add hid_n hint_bnd)
  have hM_sup : M ≤ 1 + (1 / 4 : ℝ) * M := by
    refine csSup_le (Set.Nonempty.image _ ⟨0, by norm_num⟩) ?_
    rintro _ ⟨u₀, hu₀, rfl⟩; exact hM_le u₀ hu₀
  have h0I : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  simpa using (hM_bdd 0 h0I).trans (by linarith)

end LieFlow

end Papers.arxiv_0802_2211
