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

public import Papers.arxiv_0802_2211.LieFlow

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Lie Series, Pullback Vector Fields, and Taylor Remainder Bounds (Lemma 3.2)

This module formalizes Lemma 3.2 (`\label{p.l.2}`) and the integral remainder vector-field
machinery from Section 3.2 of Bambusi, Carati, and Penati (`arXiv:0802.2211v1`), under standard
Lean axioms:

1. **Recursive Lie series terms (`lieSeriesTerm`)**:
   Iterated Poisson brackets `f_0 = f`, `f_{l+1} = (l + 1)⁻¹ {f_l, χ}` in `H^{r₁ + l * r}_{s,σ}`
   with factorial/degree estimates (`hamVecNorm_lieSeriesTerm_succ_le`).
2. **Symplectic pullback of Hamiltonian vector fields (`hamiltonianVectorField_comp_lieFlow`)**:
   `X_{G ∘ Φ^t}(z) = DΦ^{-t}(Φ^t z)(X_G(Φ^t z))` and `‖DΦ^{-t}(Φ^t z)‖ ≤ 2`, yielding vector-field
   bounds for parametric Lie-flow integrals (`norm_hamiltonianVectorField_integral_comp_le` and
   `norm_hamVec_integral_comp_homog_lieTransform`).
3. **Exact Lie-transform Taylor integral expansions (`lieTransform_taylor1`–`3`)**:
   Orders 1, 2, and 3 on `Metric.ball 0 (lieFlowRadius r (hamVecNorm N s σ χ))`.

## Main declarations

* `Papers.«arxiv-0802.2211».lieSeriesTerm`, `isHomogHamClass_lieSeriesTerm`,
  `hamVecNorm_lieSeriesTerm_succ_le`: Lemma 3.2 (`\label{p.l.2}`) Lie series hierarchy.
* `Papers.«arxiv-0802.2211».hamiltonianVectorField_comp_lieFlow`,
  `norm_hamiltonianVectorField_integral_comp_le`, `lieTransform_taylor1`,
  `lieTransform_taylor2`, `lieTransform_taylor3`: pullback and integral remainder identities.

## Source correspondence

* Lemma 3.2 (`\label{p.l.2}`), pullback vector field identity `(3.22)`–`(3.24)`, and Taylor
  integral remainders in Section 3.2.
-/

public section

namespace Papers.arxiv_0802_2211

open Set Filter Topology intervalIntegral
open scoped ContDiff

section LieSeries

/-- Recursive terms `f_l` of the Lie series `f ∘ Φ^1_χ = ∑_{l ≥ 0} f_l` (`\label{p.l.2}`):
`f_0 = f` and `f_{l+1} = (l + 1)⁻¹ • {f_l, χ}`. -/
noncomputable def lieSeriesTerm {N : ℕ} {s σ : ℝ} (χ f : PhaseSpace N s σ → ℝ) :
    ℕ → (PhaseSpace N s σ → ℝ) :=
  Nat.rec f fun l prev ↦ ((l + 1 : ℝ)⁻¹) • (phaseSymplecticForm N s σ).poissonBracket prev χ

@[simp] lemma lieSeriesTerm_zero {N : ℕ} {s σ : ℝ} (χ f : PhaseSpace N s σ → ℝ) :
    lieSeriesTerm χ f 0 = f := by rfl

lemma lieSeriesTerm_succ {N : ℕ} {s σ : ℝ} (χ f : PhaseSpace N s σ → ℝ) (l : ℕ) :
    lieSeriesTerm χ f (l + 1) =
      ((l + 1 : ℝ)⁻¹) • (phaseSymplecticForm N s σ).poissonBracket (lieSeriesTerm χ f l) χ := by
  rfl

/-- **Lemma 3.2 (`\label{p.l.2}`)**: every Lie series term `lieSeriesTerm χ f l` belongs to
`H^{r₁ + l * r}_{s,σ}` and has bounded polynomial Hamiltonian vector field. -/
theorem isHomogHamClass_lieSeriesTerm {N : ℕ} {s σ : ℝ} {r r₁ : ℕ}
    {χ f : PhaseSpace N s σ → ℝ} (hχ : IsHomogHamClass N s σ r χ)
    (hf : IsHomogHamClass N s σ r₁ f) :
    ∀ l : ℕ, IsHomogHamClass N s σ (r₁ + l * r) (lieSeriesTerm χ f l)
  | 0 => by simpa [lieSeriesTerm_zero] using hf
  | l + 1 => by
      have ih := isHomogHamClass_lieSeriesTerm hχ hf l
      have hpb := ih.poissonBracket hχ
      rw [show r₁ + l * r + r = r₁ + (l + 1) * r by ring] at hpb
      rw [lieSeriesTerm_succ]; exact hpb.smul _

theorem hamVecNorm_lieSeriesTerm_succ_le {N : ℕ} {s σ : ℝ} {r r₁ : ℕ}
    {χ f : PhaseSpace N s σ → ℝ} (hχ : IsHomogHamClass N s σ r χ)
    (hf : IsHomogHamClass N s σ r₁ f) (l : ℕ) :
    hamVecNorm N s σ (lieSeriesTerm χ f (l + 1)) ≤
      (((r₁ : ℝ) + (l : ℝ) * (r : ℝ) + (r : ℝ) + 2) / ((l : ℝ) + 1)) *
        hamVecNorm N s σ (lieSeriesTerm χ f l) * hamVecNorm N s σ χ := by
  have hl := isHomogHamClass_lieSeriesTerm hχ hf l
  have hl1 := isHomogHamClass_lieSeriesTerm hχ hf (l + 1)
  rw [hl1.hamVecNorm_le_iff]; intro z
  have hX : (phaseSymplecticForm N s σ).hamiltonianVectorField (lieSeriesTerm χ f (l + 1)) z =
      ((l + 1 : ℝ)⁻¹) • (phaseSymplecticForm N s σ).hamiltonianVectorField
        ((phaseSymplecticForm N s σ).poissonBracket (lieSeriesTerm χ f l) χ) z := by
    rw [lieSeriesTerm_succ]
    exact (phaseSymplecticForm N s σ).hamiltonianVectorField_const_mul _ _ z
  rw [hX, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (by positivity)]
  have hpb := (hl.poissonBracket hχ).norm_hamiltonianVectorField_le z
  have hnorm_pb := hamVecNorm_poissonBracket_le hl hχ
  have hz_pow : ‖z‖ ^ (r₁ + (l + 1) * r + 1) = ‖z‖ ^ (r₁ + l * r + r + 1) := by
    congr 1; ring
  rw [hz_pow]
  calc ((l : ℝ) + 1)⁻¹ * ‖(phaseSymplecticForm N s σ).hamiltonianVectorField
          ((phaseSymplecticForm N s σ).poissonBracket (lieSeriesTerm χ f l) χ) z‖
      ≤ ((l : ℝ) + 1)⁻¹ * (hamVecNorm N s σ
          ((phaseSymplecticForm N s σ).poissonBracket (lieSeriesTerm χ f l) χ) *
            ‖z‖ ^ (r₁ + l * r + r + 1)) := by gcongr
    _ ≤ ((l : ℝ) + 1)⁻¹ * ((((r₁ + l * r : ℕ) : ℝ) + (r : ℝ) + 2) *
          hamVecNorm N s σ (lieSeriesTerm χ f l) * hamVecNorm N s σ χ *
            ‖z‖ ^ (r₁ + l * r + r + 1)) := by gcongr
    _ = (((r₁ : ℝ) + (l : ℝ) * (r : ℝ) + (r : ℝ) + 2) / ((l : ℝ) + 1)) *
          hamVecNorm N s σ (lieSeriesTerm χ f l) * hamVecNorm N s σ χ *
            ‖z‖ ^ (r₁ + l * r + r + 1) := by push_cast; ring

theorem hasDerivAt_comp_lieFlow {N : ℕ} {s σ : ℝ} {r : ℕ} (hr : 1 ≤ r)
    {χ G : PhaseSpace N s σ → ℝ} (hχ : IsHomogHamClass N s σ r χ) (hG : Differentiable ℝ G)
    {z : PhaseSpace N s σ} (hz : z ∈ Metric.ball 0 (lieFlowRadius r (hamVecNorm N s σ χ)))
    {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    HasDerivAt (fun τ ↦ G (lieFlow hχ τ z))
      ((phaseSymplecticForm N s σ).poissonBracket G χ (lieFlow hχ t z)) t := by
  have hd := (hG (lieFlow hχ t z)).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_lieFlow hr hχ hz ht)
  refine hd.congr_deriv ?_
  rw [(phaseSymplecticForm N s σ).poissonBracket_eq_fderiv G χ (lieFlow hχ t z)]

theorem hamiltonianVectorField_comp_lieFlow {N : ℕ} {s σ : ℝ} {r : ℕ} (_hr : 1 ≤ r)
    {χ G : PhaseSpace N s σ → ℝ} (hχ : IsHomogHamClass N s σ r χ) (hG : ContDiff ℝ 2 G)
    {z : PhaseSpace N s σ} (_hz : z ∈ Metric.ball 0 (lieFlowRadius r (hamVecNorm N s σ χ)))
    {t : ℝ} (_ht : t ∈ Icc (-1 : ℝ) 1) :
    (phaseSymplecticForm N s σ).hamiltonianVectorField (fun y ↦ G (lieFlow hχ t y)) z =
      fderiv ℝ (lieFlow hχ (-t)) (lieFlow hχ t z)
        ((phaseSymplecticForm N s σ).hamiltonianVectorField G (lieFlow hχ t z)) := by
  let symp := phaseSymplecticForm N s σ
  have hdφ : Differentiable ℝ (lieFlow hχ t) :=
    (contDiff_lieFlow_apply hχ t).differentiable (by simp)
  have hdinv : Differentiable ℝ (lieFlow hχ (-t)) :=
    (contDiff_lieFlow_apply hχ (-t)).differentiable (by simp)
  have hcomp : fderiv ℝ (fun y ↦ G (lieFlow hχ t y)) z =
      (fderiv ℝ G (lieFlow hχ t z)).comp (fderiv ℝ (lieFlow hχ t) z) :=
    ((hG.differentiable (by simp) (lieFlow hχ t z)).hasFDerivAt.comp z
      (hdφ z).hasFDerivAt).fderiv
  symm; rw [symp.eq_hamiltonianVectorField_iff, hcomp]; intro v
  have hsym := apply_fderiv_lieFlow hχ (-t) (lieFlow hχ t z)
    (symp.hamiltonianVectorField G (lieFlow hχ t z)) (fderiv ℝ (lieFlow hχ t) z v)
  have hid := congrArg (fun L : PhaseSpace N s σ →L[ℝ] PhaseSpace N s σ ↦ L v)
    ((lieFlow hχ).fderiv_neg_comp (hdinv (lieFlow hχ t z)) (hdφ z))
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hsym hid
  change symp.toBilinForm ((fderiv ℝ (lieFlow hχ (-t)) (lieFlow hχ t z))
    (symp.hamiltonianVectorField G (lieFlow hχ t z))) v = _
  rw [ContinuousLinearMap.comp_apply]
  conv_lhs => rw [← hid, hsym]
  exact symp.apply_hamiltonianVectorField G (lieFlow hχ t z) _

theorem norm_hamiltonianVectorField_comp_lieFlow_le {N : ℕ} {s σ : ℝ} {r rG : ℕ} (hr : 1 ≤ r)
    {χ G : PhaseSpace N s σ → ℝ} (hχ : IsHomogHamClass N s σ r χ) (hG : IsHomogHamClass N s σ rG G)
    {z : PhaseSpace N s σ} (hz : z ∈ Metric.ball 0 (lieFlowRadius r (hamVecNorm N s σ χ)))
    {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    ‖(phaseSymplecticForm N s σ).hamiltonianVectorField (fun y ↦ G (lieFlow hχ t y)) z‖ ≤
      2 ^ (rG + 2) * hamVecNorm N s σ G * ‖z‖ ^ (rG + 1) := by
  rw [hamiltonianVectorField_comp_lieFlow hr hχ (hG.contDiff.of_le (by norm_num)) hz ht]
  have hfd_bnd := norm_fderiv_lieFlow_neg_at_flow_le hr hχ hz ht
  calc ‖fderiv ℝ (lieFlow hχ (-t)) (lieFlow hχ t z)
          ((phaseSymplecticForm N s σ).hamiltonianVectorField G (lieFlow hχ t z))‖
      ≤ ‖fderiv ℝ (lieFlow hχ (-t)) (lieFlow hχ t z)‖ *
          ‖(phaseSymplecticForm N s σ).hamiltonianVectorField G (lieFlow hχ t z)‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ 2 * (hamVecNorm N s σ G * ‖lieFlow hχ t z‖ ^ (rG + 1)) :=
        mul_le_mul hfd_bnd (hG.norm_hamiltonianVectorField_le _) (norm_nonneg _) (by positivity)
    _ ≤ 2 * (hamVecNorm N s σ G * (2 * ‖z‖) ^ (rG + 1)) := by
        gcongr
        · exact hamVecNorm_nonneg N s σ G
        · exact lieFlow_norm_le hr hχ hz ht
    _ = 2 ^ (rG + 2) * hamVecNorm N s σ G * ‖z‖ ^ (rG + 1) := by
        rw [mul_pow, show (2 : ℝ) ^ (rG + 2) = 2 * 2 ^ (rG + 1) by rw [pow_succ']]; ring

private lemma continuous_fderiv_uncurry_lieFlow {N : ℕ} {s σ : ℝ} {r : ℕ}
    {χ : PhaseSpace N s σ → ℝ} (hχ : IsHomogHamClass N s σ r χ) :
    Continuous (fun p : ℝ × PhaseSpace N s σ ↦ fderiv ℝ (lieFlow hχ p.1) p.2) := by
  have hcd : ContDiff ℝ 1 (Function.uncurry (lieFlow hχ)) :=
    (contDiff_lieFlow hχ).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ ∞)
  exact Continuous.fderiv_one
    (f := fun p : ℝ × PhaseSpace N s σ ↦ lieFlow hχ p.1) (g := Prod.snd)
    (hcd.comp (contDiff_fst.fst.prodMk contDiff_snd)) continuous_snd

private lemma continuous_fderiv_lieFlow_neg_at_flow {N : ℕ} {s σ : ℝ} {r : ℕ}
    {χ : PhaseSpace N s σ → ℝ} (hχ : IsHomogHamClass N s σ r χ) (z : PhaseSpace N s σ) :
    Continuous (fun t : ℝ ↦ fderiv ℝ (lieFlow hχ (-t)) (lieFlow hχ t z)) :=
  (continuous_fderiv_uncurry_lieFlow hχ).comp
    (continuous_neg.prodMk ((lieFlow hχ).continuous continuous_id continuous_const))

theorem norm_hamiltonianVectorField_integral_comp_le {N : ℕ} {s σ : ℝ} {r : ℕ} (hr : 1 ≤ r)
    {χ : PhaseSpace N s σ → ℝ} (hχ : IsHomogHamClass N s σ r χ) {G : PhaseSpace N s σ → ℝ}
    (hG : ContDiff ℝ 2 G) {w : ℝ → ℝ} (hw : Continuous w) {z : PhaseSpace N s σ}
    {C_w C_G : ℝ} (hCw : ∀ t ∈ Icc (0 : ℝ) 1, |w t| ≤ C_w)
    (hCG : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(phaseSymplecticForm N s σ).hamiltonianVectorField G (lieFlow hχ t z)‖ ≤ C_G)
    (hz : z ∈ Metric.ball 0 (lieFlowRadius r (hamVecNorm N s σ χ))) :
    ‖(phaseSymplecticForm N s σ).hamiltonianVectorField
        (fun y ↦ ∫ t in (0 : ℝ)..1, w t * G (lieFlow hχ t y)) z‖ ≤
      2 * C_w * C_G := by
  let _ : NormedAddCommGroup (PhaseSpace N s σ →L[ℝ] ℝ) := inferInstance
  let _ : NormedSpace ℝ (PhaseSpace N s σ →L[ℝ] ℝ) := inferInstance
  let _ : CompleteSpace (PhaseSpace N s σ →L[ℝ] ℝ) := inferInstance
  let _ : NormedAddCommGroup (PhaseSpace N s σ →L[ℝ] PhaseSpace N s σ) := inferInstance
  let _ : NormedSpace ℝ (PhaseSpace N s σ →L[ℝ] PhaseSpace N s σ) := inferInstance
  let symp := phaseSymplecticForm N s σ
  have hXint_cont : Continuous (fun t : ℝ ↦
      w t • fderiv ℝ (lieFlow hχ (-t)) (lieFlow hχ t z)
        (symp.hamiltonianVectorField G (lieFlow hχ t z))) := by
    have hXG : Continuous (fun t : ℝ ↦ symp.hamiltonianVectorField G (lieFlow hχ t z)) :=
      ((symp.contDiff_hamiltonianVectorField (n := 1) hG).continuous).comp
        ((lieFlow hχ).continuous continuous_id continuous_const)
    exact hw.smul ((continuous_fderiv_lieFlow_neg_at_flow hχ z).clm_apply hXG)
  let B : ℝ := sSup ((fun p : PhaseSpace N s σ × ℝ ↦
      |w p.2| * ‖fderiv ℝ G (lieFlow hχ p.2 p.1)‖ * ‖fderiv ℝ (lieFlow hχ p.2) p.1‖) ''
      (Metric.closedBall z 1 ×ˢ Icc 0 1))
  have hK : IsCompact (Metric.closedBall z 1 ×ˢ Icc (0 : ℝ) 1) :=
    have : ProperSpace (PhaseSpace N s σ) := FiniteDimensional.proper ℝ _
    (isCompact_closedBall z 1).prod isCompact_Icc
  have hbn_cont : Continuous (fun p : PhaseSpace N s σ × ℝ ↦
      |w p.2| * ‖fderiv ℝ G (lieFlow hχ p.2 p.1)‖ * ‖fderiv ℝ (lieFlow hχ p.2) p.1‖) := by
    have hfl : Continuous (fun p : PhaseSpace N s σ × ℝ ↦ lieFlow hχ p.2 p.1) :=
      (lieFlow hχ).continuous continuous_snd continuous_fst
    have hfdG : Continuous (fun p : PhaseSpace N s σ × ℝ ↦ fderiv ℝ G (lieFlow hχ p.2 p.1)) :=
      (hG.continuous_fderiv (by norm_num)).comp hfl
    have hfdφ : Continuous (fun p : PhaseSpace N s σ × ℝ ↦ fderiv ℝ (lieFlow hχ p.2) p.1) :=
      (continuous_fderiv_uncurry_lieFlow hχ).comp (continuous_snd.prodMk continuous_fst)
    exact ((hw.comp continuous_snd).abs.mul hfdG.norm).mul hfdφ.norm
  have hfd_cont : Continuous (fun t : ℝ ↦
      w t • (fderiv ℝ G (lieFlow hχ t z)).comp (fderiv ℝ (lieFlow hχ t) z)) := by
    have hfl : Continuous (fun t : ℝ ↦ lieFlow hχ t z) :=
      (lieFlow hχ).continuous continuous_id continuous_const
    have hfdG : Continuous (fun t : ℝ ↦ fderiv ℝ G (lieFlow hχ t z)) :=
      (hG.continuous_fderiv (by norm_num)).comp hfl
    have hfdφ : Continuous (fun t : ℝ ↦ fderiv ℝ (lieFlow hχ t) z) :=
      (continuous_fderiv_uncurry_lieFlow hχ).comp (continuous_id.prodMk continuous_const)
    exact hw.smul (hfdG.clm_comp hfdφ)
  have hFderiv : HasFDerivAt
      (fun y ↦ ∫ t in (0 : ℝ)..1, w t * G (lieFlow hχ t y))
      (∫ t in (0 : ℝ)..1,
        w t • (fderiv ℝ G (lieFlow hχ t z)).comp (fderiv ℝ (lieFlow hχ t) z)) z := by
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le''
      (F := fun y t ↦ w t * G (lieFlow hχ t y))
      (F' := fun y t ↦ w t • (fderiv ℝ G (lieFlow hχ t y)).comp (fderiv ℝ (lieFlow hχ t) y))
      (bound := fun _ ↦ B) (s := Metric.closedBall z 1)
      (Metric.closedBall_mem_nhds z zero_lt_one)
      (Eventually.of_forall fun y ↦ (hw.mul ((hG.continuous).comp
        ((lieFlow hχ).continuous continuous_id continuous_const))).aestronglyMeasurable)
      ((hw.mul ((hG.continuous).comp
        ((lieFlow hχ).continuous continuous_id continuous_const))).intervalIntegrable 0 1)
      hfd_cont.aestronglyMeasurable
      (MeasureTheory.ae_restrict_of_forall_mem measurableSet_uIoc fun t ht y hy ↦ by
        rw [uIoc_of_le zero_le_one] at ht
        have hle : ‖w t • (fderiv ℝ G (lieFlow hχ t y)).comp (fderiv ℝ (lieFlow hχ t) y)‖ ≤
            |w t| * ‖fderiv ℝ G (lieFlow hχ t y)‖ * ‖fderiv ℝ (lieFlow hχ t) y‖ := by
          rw [norm_smul, Real.norm_eq_abs, mul_assoc]
          exact mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (abs_nonneg _)
        exact hle.trans (le_csSup (hK.image hbn_cont).bddAbove
          ⟨(y, t), ⟨hy, ⟨ht.1.le, ht.2⟩⟩, rfl⟩))
      intervalIntegrable_const
      (MeasureTheory.ae_restrict_of_forall_mem measurableSet_uIoc fun t _ y _ ↦
        ((hG.differentiable (by simp) _).hasFDerivAt.comp y
          ((contDiff_lieFlow_apply hχ t).differentiable (by simp) y).hasFDerivAt).const_mul (w t))
  have hXeq : symp.hamiltonianVectorField (fun y ↦ ∫ t in (0 : ℝ)..1, w t * G (lieFlow hχ t y)) z =
      ∫ t in (0 : ℝ)..1, w t • fderiv ℝ (lieFlow hχ (-t)) (lieFlow hχ t z)
        (symp.hamiltonianVectorField G (lieFlow hχ t z)) := by
    symm; rw [symp.eq_hamiltonianVectorField_iff, hFderiv.fderiv]; intro v
    let sympv : PhaseSpace N s σ →L[ℝ] ℝ :=
      LinearMap.toContinuousLinearMap ⟨⟨fun u ↦ symp u v, fun u₁ u₂ ↦ by
        change symp.toBilinForm (u₁ + u₂) v = _; rw [map_add, LinearMap.add_apply]⟩,
        fun c u ↦ by
          change symp.toBilinForm (c • u) v = c • _; rw [_root_.map_smul, LinearMap.smul_apply]⟩
    have hlhs := ContinuousLinearMap.intervalIntegral_comp_comm sympv
      (hXint_cont.intervalIntegrable (μ := MeasureTheory.volume) 0 1)
    let ev : (PhaseSpace N s σ →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v
    have hint_fd : IntervalIntegrable (fun t : ℝ ↦
        w t • (fderiv ℝ G (lieFlow hχ t z)).comp (fderiv ℝ (lieFlow hχ t) z))
        MeasureTheory.volume 0 1 :=
      Continuous.intervalIntegrable (E := PhaseSpace N s σ →L[ℝ] ℝ) hfd_cont 0 1
    have hInt_eval :
        (∫ t in (0 : ℝ)..1,
          w t • (fderiv ℝ G (lieFlow hχ t z)).comp (fderiv ℝ (lieFlow hχ t) z)) v =
          ∫ t in (0 : ℝ)..1,
            w t • (fderiv ℝ G (lieFlow hχ t z)).comp (fderiv ℝ (lieFlow hχ t) z) v :=
      (ev.intervalIntegral_comp_comm hint_fd).symm
    rw [hInt_eval]
    refine hlhs.symm.trans (intervalIntegral.integral_congr fun t ht ↦ ?_)
    rw [uIcc_of_le zero_le_one] at ht
    have hmem : t ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [ht.1], ht.2⟩
    have hp := hamiltonianVectorField_comp_lieFlow hr hχ hG hz hmem
    have hsm : sympv (w t • fderiv ℝ (lieFlow hχ (-t)) (lieFlow hχ t z)
        (symp.hamiltonianVectorField G (lieFlow hχ t z))) =
        w t * symp (symp.hamiltonianVectorField (fun y ↦ G (lieFlow hχ t y)) z) v := by
      rw [← hp]; change symp.toBilinForm _ v = _
      rw [_root_.map_smul, LinearMap.smul_apply, smul_eq_mul]
    rw [hsm, symp.apply_hamiltonianVectorField]
    have hdφ := ((contDiff_lieFlow_apply hχ t).differentiable (by simp) z).hasFDerivAt
    have hdG := (hG.differentiable (by simp) (lieFlow hχ t z)).hasFDerivAt
    exact congrArg (w t * ·)
      (congrArg (fun L : PhaseSpace N s σ →L[ℝ] ℝ ↦ L v) (hdG.comp z hdφ).fderiv)
  rw [hXeq]
  have hbnd : ∀ t ∈ uIoc (0 : ℝ) 1,
      ‖w t • fderiv ℝ (lieFlow hχ (-t)) (lieFlow hχ t z)
        (symp.hamiltonianVectorField G (lieFlow hχ t z))‖ ≤ 2 * C_w * C_G := fun t ht ↦ by
    rw [uIoc_of_le zero_le_one] at ht
    have ht01 : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
    have ht11 : t ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [ht.1], ht.2⟩
    rw [norm_smul, Real.norm_eq_abs]
    have h1 : |w t| ≤ C_w := hCw t ht01
    have h2 : ‖fderiv ℝ (lieFlow hχ (-t)) (lieFlow hχ t z)
        (symp.hamiltonianVectorField G (lieFlow hχ t z))‖ ≤ 2 * C_G :=
      (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul
        (norm_fderiv_lieFlow_neg_at_flow_le hr hχ hz ht11) (hCG t ht01) (norm_nonneg _)
        (by positivity))
    calc |w t| * ‖fderiv ℝ (lieFlow hχ (-t)) (lieFlow hχ t z) _‖
        ≤ C_w * (2 * C_G) := mul_le_mul h1 h2 (norm_nonneg _)
          ((abs_nonneg _).trans h1)
      _ = 2 * C_w * C_G := by ring
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const hbnd

theorem contDiff_poissonBracket {N : ℕ} {s σ : ℝ} {n : WithTop ℕ∞}
    {f g : PhaseSpace N s σ → ℝ} (hf : ContDiff ℝ (n + 1) f) (hg : ContDiff ℝ (n + 1) g) :
    ContDiff ℝ n ((phaseSymplecticForm N s σ).poissonBracket f g) := by
  let symp := phaseSymplecticForm N s σ
  have heq : symp.poissonBracket f g = fun y ↦
      symp.toBilinForm.toContinuousBilinearMap
        (symp.hamiltonianVectorField f y) (symp.hamiltonianVectorField g y) :=
    funext fun y ↦ symp.poissonBracket_def f g y
  rw [heq]
  exact symp.toBilinForm.toContinuousBilinearMap.isBoundedBilinearMap.contDiff.comp₂
    (symp.contDiff_hamiltonianVectorField hf) (symp.contDiff_hamiltonianVectorField hg)

theorem contDiff_lieFlow_integral_comp {N : ℕ} {s σ : ℝ} {r : ℕ}
    {χ G : PhaseSpace N s σ → ℝ} (hχ : IsHomogHamClass N s σ r χ) (hG : ContDiff ℝ 2 G)
    {w : ℝ → ℝ} (hw : ContDiff ℝ 2 w) :
    ContDiff ℝ 2 (fun y ↦ ∫ t in (0 : ℝ)..1, w t * G (lieFlow hχ t y)) := by
  have hfl : ContDiff ℝ (2 : ℕ∞) (fun p : PhaseSpace N s σ × ℝ ↦ lieFlow hχ p.2 p.1) :=
    ((contDiff_lieFlow hχ).of_le (mod_cast (le_top : (2 : ℕ∞) ≤ ⊤))).comp
      (contDiff_snd.prodMk contDiff_fst)
  have hw' : ContDiff ℝ (2 : ℕ∞) w := hw
  have hG' : ContDiff ℝ (2 : ℕ∞) G := hG
  have hfun : ContDiff ℝ (2 : ℕ∞) (fun p : PhaseSpace N s σ × ℝ ↦ w p.2 * G (lieFlow hχ p.2 p.1)) :=
    (hw'.comp contDiff_snd).mul (hG'.comp hfl)
  exact hfun.parametric_intervalIntegral (a := 0) (b := 1)

theorem lieTransform_taylor1 {N : ℕ} {s σ : ℝ} {r : ℕ} (hr : 1 ≤ r)
    {χ f : PhaseSpace N s σ → ℝ} (hχ : IsHomogHamClass N s σ r χ) (hf : ContDiff ℝ 1 f)
    {z : PhaseSpace N s σ} (hz : z ∈ Metric.ball 0 (lieFlowRadius r (hamVecNorm N s σ χ))) :
    f (lieTransform hχ z) = f z +
      ∫ t in (0 : ℝ)..1, (phaseSymplecticForm N s σ).poissonBracket f χ (lieFlow hχ t z) := by
  let g' : ℝ → ℝ := fun t ↦ (phaseSymplecticForm N s σ).poissonBracket f χ (lieFlow hχ t z)
  have hcont : Continuous g' := by
    have hfl : Continuous fun t : ℝ ↦ lieFlow hχ t z :=
      (lieFlow hχ).continuous continuous_id continuous_const
    have hX := hχ.contDiff_hamiltonianVectorField.continuous.comp hfl
    have hfd := (hf.continuous_fderiv one_ne_zero).comp hfl
    rw [show g' = fun t ↦ fderiv ℝ f (lieFlow hχ t z)
        ((phaseSymplecticForm N s σ).hamiltonianVectorField χ (lieFlow hχ t z)) from
      funext fun t ↦ (phaseSymplecticForm N s σ).poissonBracket_eq_fderiv f χ (lieFlow hχ t z)]
    exact hfd.clm_apply hX
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
    (fun t ht ↦ by
      rw [uIcc_of_le zero_le_one] at ht
      exact hasDerivAt_comp_lieFlow hr hχ (hf.differentiable one_ne_zero) hz
        ⟨by linarith [ht.1], ht.2⟩)
    (hcont.intervalIntegrable 0 1)
  rw [lieFlow_zero, ← lieTransform_def] at hint; linarith

theorem lieTransform_taylor2 {N : ℕ} {s σ : ℝ} {r : ℕ} (hr : 1 ≤ r)
    {χ f : PhaseSpace N s σ → ℝ} (hχ : IsHomogHamClass N s σ r χ) (hf : ContDiff ℝ 2 f)
    {z : PhaseSpace N s σ} (hz : z ∈ Metric.ball 0 (lieFlowRadius r (hamVecNorm N s σ χ))) :
    f (lieTransform hχ z) =
      f z + (phaseSymplecticForm N s σ).poissonBracket f χ z +
      ∫ t in (0 : ℝ)..1, (1 - t) *
        (phaseSymplecticForm N s σ).poissonBracket
          ((phaseSymplecticForm N s σ).poissonBracket f χ) χ (lieFlow hχ t z) := by
  let symp := phaseSymplecticForm N s σ
  let f1 := symp.poissonBracket f χ
  let f2 := symp.poissonBracket f1 χ
  have hf1_cd : ContDiff ℝ 1 f1 :=
    contDiff_poissonBracket hf (hχ.contDiff.of_le (by norm_num))
  have hf2_cont : Continuous f2 :=
    (contDiff_poissonBracket (n := 0) hf1_cd (hχ.contDiff.of_le (by norm_num))).continuous
  have hint_ibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := 1)
    (u := fun t ↦ -(1 - t)) (u' := fun _ ↦ (1 : ℝ))
    (v := fun t ↦ f1 (lieFlow hχ t z)) (v' := fun t ↦ f2 (lieFlow hχ t z))
    (fun t _ ↦ ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).neg.congr_deriv (by ring))
    (fun t ht ↦ by
      rw [uIcc_of_le zero_le_one] at ht
      exact hasDerivAt_comp_lieFlow hr hχ (hf1_cd.differentiable one_ne_zero) hz
        ⟨by linarith [ht.1], ht.2⟩)
    intervalIntegrable_const
    ((hf2_cont.comp ((lieFlow hχ).continuous continuous_id continuous_const)).intervalIntegrable
      0 1)
  have ht1 := lieTransform_taylor1 hr hχ (hf.of_le (by norm_num)) hz
  simp only [sub_zero, sub_self, neg_zero, zero_mul, neg_mul, one_mul, lieFlow_zero,
    intervalIntegral.integral_neg] at hint_ibp
  linarith

theorem lieTransform_taylor3 {N : ℕ} {s σ : ℝ} {r : ℕ} (hr : 1 ≤ r)
    {χ f : PhaseSpace N s σ → ℝ} (hχ : IsHomogHamClass N s σ r χ) (hf : ContDiff ℝ 3 f)
    {z : PhaseSpace N s σ} (hz : z ∈ Metric.ball 0 (lieFlowRadius r (hamVecNorm N s σ χ))) :
    f (lieTransform hχ z) =
      f z + (phaseSymplecticForm N s σ).poissonBracket f χ z +
      (1 / 2 : ℝ) * (phaseSymplecticForm N s σ).poissonBracket
        ((phaseSymplecticForm N s σ).poissonBracket f χ) χ z +
      ∫ t in (0 : ℝ)..1, ((1 - t) ^ 2 / 2) *
        (phaseSymplecticForm N s σ).poissonBracket
          ((phaseSymplecticForm N s σ).poissonBracket
            ((phaseSymplecticForm N s σ).poissonBracket f χ) χ) χ (lieFlow hχ t z) := by
  let symp := phaseSymplecticForm N s σ
  let f1 := symp.poissonBracket f χ
  let f2 := symp.poissonBracket f1 χ
  let f3 := symp.poissonBracket f2 χ
  have hf1_cd : ContDiff ℝ 2 f1 :=
    contDiff_poissonBracket hf (hχ.contDiff.of_le (by norm_num))
  have hf2_cd : ContDiff ℝ 1 f2 :=
    contDiff_poissonBracket hf1_cd (hχ.contDiff.of_le (by norm_num))
  have hf3_cont : Continuous f3 :=
    (contDiff_poissonBracket (n := 0) hf2_cd (hχ.contDiff.of_le (by norm_num))).continuous
  have hint_ibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := 1)
    (u := fun t ↦ -((1 - t) ^ 2 / 2)) (u' := fun t ↦ 1 - t)
    (v := fun t ↦ f2 (lieFlow hχ t z)) (v' := fun t ↦ f3 (lieFlow hχ t z))
    (fun t _ ↦
      (((((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).pow 2).div_const 2).neg).congr_deriv
        (by dsimp only [Pi.sub_apply, id_eq]; ring))
    (fun t ht ↦ by
      rw [uIcc_of_le zero_le_one] at ht
      exact hasDerivAt_comp_lieFlow hr hχ (hf2_cd.differentiable one_ne_zero) hz
        ⟨by linarith [ht.1], ht.2⟩)
    ((continuous_const.sub continuous_id).intervalIntegrable 0 1)
    ((hf3_cont.comp ((lieFlow hχ).continuous continuous_id continuous_const)).intervalIntegrable
      0 1)
  have ht2 := lieTransform_taylor2 hr hχ (hf.of_le (by norm_num)) hz
  simp only [sub_zero, sub_self, zero_pow two_ne_zero, zero_div, neg_zero, zero_mul, one_pow,
    neg_mul, lieFlow_zero, intervalIntegral.integral_neg] at hint_ibp
  linarith


theorem norm_hamVec_integral_comp_homog {N : ℕ} {s σ : ℝ} {r rG : ℕ} (hr : 1 ≤ r)
    {χ G : PhaseSpace N s σ → ℝ} (hχ : IsHomogHamClass N s σ r χ)
    (hG : IsHomogHamClass N s σ rG G) {w : ℝ → ℝ} (hw : Continuous w)
    {z : PhaseSpace N s σ} {C_w : ℝ} (hCw : ∀ t ∈ Icc (0 : ℝ) 1, |w t| ≤ C_w)
    (hz : z ∈ Metric.ball 0 (lieFlowRadius r (hamVecNorm N s σ χ))) :
    ‖(phaseSymplecticForm N s σ).hamiltonianVectorField
        (fun y ↦ ∫ t in (0 : ℝ)..1, w t * G (lieFlow hχ t y)) z‖ ≤
      2 ^ (rG + 2) * C_w * hamVecNorm N s σ G * ‖z‖ ^ (rG + 1) := by
  have hCG : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(phaseSymplecticForm N s σ).hamiltonianVectorField G (lieFlow hχ t z)‖ ≤
        2 ^ (rG + 1) * hamVecNorm N s σ G * ‖z‖ ^ (rG + 1) := fun t ht ↦ by
    have ht1 : t ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [ht.1], ht.2⟩
    calc ‖(phaseSymplecticForm N s σ).hamiltonianVectorField G (lieFlow hχ t z)‖
        ≤ hamVecNorm N s σ G * ‖lieFlow hχ t z‖ ^ (rG + 1) :=
          hG.norm_hamiltonianVectorField_le _
      _ ≤ hamVecNorm N s σ G * (2 * ‖z‖) ^ (rG + 1) := by
          gcongr
          · exact hamVecNorm_nonneg N s σ G
          · exact lieFlow_norm_le hr hχ hz ht1
      _ = 2 ^ (rG + 1) * hamVecNorm N s σ G * ‖z‖ ^ (rG + 1) := by rw [mul_pow]; ring
  refine (norm_hamiltonianVectorField_integral_comp_le hr hχ
    (hG.contDiff.of_le (by norm_num)) hw hCw hCG hz).trans_eq ?_
  rw [show (2 : ℝ) ^ (rG + 2) = 2 * 2 ^ (rG + 1) by rw [pow_succ']]; ring

theorem norm_hamVec_integral_comp_homog_lieTransform {N : ℕ} {s σ : ℝ} {r rG : ℕ}
    (hr : 1 ≤ r) {χ₂ χ₁ G : PhaseSpace N s σ → ℝ} (hχ2 : IsHomogHamClass N s σ 2 χ₂)
    (hχ1 : IsHomogHamClass N s σ r χ₁) (hG : IsHomogHamClass N s σ rG G)
    {w : ℝ → ℝ} (hw : ContDiff ℝ 2 w) {z : PhaseSpace N s σ} {C_w : ℝ}
    (hCw : ∀ t ∈ Icc (0 : ℝ) 1, |w t| ≤ C_w)
    (hz2 : z ∈ Metric.ball 0 (lieFlowRadius 2 (hamVecNorm N s σ χ₂)))
    (hT2z1 : lieTransform hχ2 z ∈ Metric.ball 0 (lieFlowRadius r (hamVecNorm N s σ χ₁))) :
    ‖(phaseSymplecticForm N s σ).hamiltonianVectorField
        (fun y ↦ (fun u ↦ ∫ t in (0 : ℝ)..1, w t * G (lieFlow hχ1 t u)) (lieTransform hχ2 y))
        z‖ ≤
      2 ^ (rG + 3) * C_w * hamVecNorm N s σ G * ‖lieTransform hχ2 z‖ ^ (rG + 1) := by
  let symp := phaseSymplecticForm N s σ
  let I : PhaseSpace N s σ → ℝ := fun u ↦ ∫ t in (0 : ℝ)..1, w t * G (lieFlow hχ1 t u)
  have hI_cd : ContDiff ℝ 2 I :=
    contDiff_lieFlow_integral_comp hχ1 (hG.contDiff.of_le (by norm_num)) hw
  have hcmp := hamiltonianVectorField_comp_lieFlow (by omega) hχ2 hI_cd hz2 (t := 1) (by norm_num)
  rw [show (fun y ↦ (fun u ↦ ∫ t in (0 : ℝ)..1, w t * G (lieFlow hχ1 t u))
      (lieTransform hχ2 y)) = fun y ↦ I (lieFlow hχ2 1 y) from funext fun y ↦ by
    rw [lieTransform_def], hcmp]
  have hfd := norm_fderiv_lieFlow_neg_at_flow_le (by omega) hχ2 hz2 (t := 1) (by norm_num)
  have hI := norm_hamVec_integral_comp_homog hr hχ1 hG hw.continuous hCw hT2z1
  have hC_nn : 0 ≤ C_w := (abs_nonneg (w 0)).trans (hCw 0 (by norm_num))
  have hG_nn : 0 ≤ hamVecNorm N s σ G := hamVecNorm_nonneg N s σ G
  rw [← lieTransform_def] at hfd ⊢
  calc ‖fderiv ℝ (lieFlow hχ2 (-1)) (lieTransform hχ2 z)
          (symp.hamiltonianVectorField I (lieTransform hχ2 z))‖
      ≤ ‖fderiv ℝ (lieFlow hχ2 (-1)) (lieTransform hχ2 z)‖ *
          ‖symp.hamiltonianVectorField I (lieTransform hχ2 z)‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ 2 * (2 ^ (rG + 2) * C_w * hamVecNorm N s σ G * ‖lieTransform hχ2 z‖ ^ (rG + 1)) :=
        mul_le_mul hfd hI (norm_nonneg _) (by positivity)
    _ = 2 ^ (rG + 3) * C_w * hamVecNorm N s σ G * ‖lieTransform hχ2 z‖ ^ (rG + 1) := by
        rw [show (2 : ℝ) ^ (rG + 3) = 2 * 2 ^ (rG + 2) by rw [pow_succ']]; ring

end LieSeries

end Papers.arxiv_0802_2211
