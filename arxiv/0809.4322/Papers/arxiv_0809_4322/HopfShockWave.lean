module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guy Berger, "Non-Standard Analysis,
   Multiplication of Schwartz Distributions and Delta-Like Solution of Hopf's Equation",
   arXiv:0809.4322, https://arxiv.org/abs/0809.4322. Original paper copyright (c) 2008 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Distribution.Distribution
public import Papers.arxiv_0809_4322.ConservationLaws
public import TauCeti.Analysis.Distribution.ComplexPairing
public import TauCeti.Analysis.Distribution.LineDeriv
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Shock-Wave Solution of Hopf's Equation and Weak Conservation Laws

Formalization of the second half of Section 13 ("Conservation Laws in ${}^*\mathcal{E}(\Omega)$
and the Hopf Equation") of Guy Berger, "Non-Standard Analysis, Multiplication of Schwartz
Distributions and Delta-Like Solution of Hopf's Equation" (`arXiv:0809.4322v2`). We analyze the
shock-wave solution $u(x, t) = 2v H(x - vt)$ of Hopf's equation in $\mathcal{D}'(\mathbb{R}^2_+)$,
its lack of classical regularity across the shock line $x = vt$, its spatial interval integral
evolution away from and at the shock arrival/departure times (including a formal counterexample
documenting the sign/step error in the paper's shock integral formula), and the equivalence
between distributional and weak integral conservation laws.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_0809_4322

open Filter LineDeriv MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions Topology

/-! ## 1. Example: Shock-Wave Solution of Hopf's Equation (`main.tex:1956-2014`) -/

/-- The shock wave $u(x, t) = 2v H(x - vt)$ with speed $v > 0$ (`Example 13.1`). -/
noncomputable def hopfShockWave (v : ℝ) (p : E2) : ℂ :=
  if v * p 1 ≤ p 0 then (2 * v : ℂ) else 0

theorem hopfShockWave_def (v : ℝ) (p : E2) :
    hopfShockWave v p = if v * p 1 ≤ p 0 then (2 * v : ℂ) else 0 := by
  unfold hopfShockWave; rfl

@[simp]
theorem hopfShockWave_apply (v : ℝ) (p : E2) :
    hopfShockWave v p = if v * p 1 ≤ p 0 then (2 * v : ℂ) else 0 := by
  unfold hopfShockWave; rfl

private lemma hopfShockWave_measurable (v : ℝ) : Measurable (hopfShockWave v) := by
  have hle : MeasurableSet {p : E2 | v * p 1 ≤ p 0} :=
    measurableSet_le (measurable_const.mul (PiLp.continuous_apply 2 _ 1).measurable)
      (PiLp.continuous_apply 2 _ 0).measurable
  exact Measurable.ite hle measurable_const measurable_const

theorem hopfShockWave_locallyIntegrable (v : ℝ) :
    LocallyIntegrable (hopfShockWave v) volume := by
  refine LocallyIntegrable.mono
    (continuous_const (X := E2) (Y := ℂ) (y := (2 * v : ℂ))).locallyIntegrable
    (hopfShockWave_measurable v).aestronglyMeasurable (Filter.Eventually.of_forall fun p ↦ ?_)
  simp only [hopfShockWave_apply]
  split_ifs
  · exact le_rfl
  · simp

theorem hopfShockWave_locallyIntegrableOn (v : ℝ) (Ω : Opens E2) :
    LocallyIntegrableOn (hopfShockWave v) Ω volume :=
  (hopfShockWave_locallyIntegrable v).locallyIntegrableOn Ω

/-- `Example (Hopf Equation)`, item `(ii)`: the shock wave $u(x, t) = 2v H(x - vt)$ is
discontinuous along the shock line $x = vt$, hence fails to be classical or $\mathcal{C}^2$ on
$\mathbb{R}^2_+ = (0, \infty) \times (0, \infty)$. -/
theorem hopfShockWave_not_continuousAt {v : ℝ} (hv : 0 < v) :
    ¬ ContinuousAt (hopfShockWave v) (mkE2 v 1) := by
  intro hcont
  have hlim : Tendsto (fun n : ℕ ↦ hopfShockWave v (mkE2 (v - 1 / ((n : ℝ) + 1)) 1))
      atTop (𝓝 (hopfShockWave v (mkE2 v 1))) := by
    refine hcont.tendsto.comp ?_
    have h0 : Tendsto (fun n : ℕ ↦ v - 1 / ((n : ℝ) + 1)) atTop (𝓝 (v - 0)) :=
      tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat
    rw [sub_zero] at h0
    exact ((hasDerivAt_mkE2_zero v 1).continuousAt.tendsto).comp h0
  have hval_seq : (fun n : ℕ ↦ hopfShockWave v (mkE2 (v - 1 / ((n : ℝ) + 1)) 1)) = fun _ ↦ 0 := by
    ext n
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have hnot : ¬ (v * 1 ≤ v - 1 / ((n : ℝ) + 1)) := by linarith
    rw [hopfShockWave_apply, mkE2_apply_zero, mkE2_apply_one,
      ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
  have hval_pt : hopfShockWave v (mkE2 v 1) = (2 * v : ℂ) := by
    simp [hopfShockWave_apply]
  rw [hval_seq, hval_pt] at hlim
  have h0eq : (0 : ℂ) = (2 * v : ℂ) := tendsto_nhds_unique tendsto_const_nhds hlim
  have hv0 : (v : ℂ) = 0 := by
    have hdiv := congrArg (fun z : ℂ ↦ z / 2) h0eq
    have hdiv' : (0 : ℂ) = v := by simpa using hdiv
    exact hdiv'.symm
  exact hv.ne' (Complex.ofReal_eq_zero.mp hv0)

theorem hopfShockWave_not_contDiffOn {v : ℝ} (hv : 0 < v) :
    ¬ ContDiffOn ℝ 2 (hopfShockWave v) (stripDomain ⊤) := by
  intro hcd
  have hmem : mkE2 v 1 ∈ stripDomain ⊤ := by
    simp only [mem_stripDomain_iff, mkE2_apply_zero, mkE2_apply_one, hv, zero_lt_one, and_true,
      true_and]
    exact EReal.coe_lt_top v
  exact hopfShockWave_not_continuousAt hv
    ((hcd.continuousOn (mkE2 v 1) hmem).continuousAt ((stripDomain ⊤).isOpen.mem_nhds hmem))

theorem hopfShockWave_not_differentiableOn {v : ℝ} (hv : 0 < v) :
    ¬ DifferentiableOn ℝ (hopfShockWave v) (stripDomain ⊤) := by
  intro hdiff
  have hmem : mkE2 v 1 ∈ stripDomain ⊤ := by
    simp only [mem_stripDomain_iff, mkE2_apply_zero, mkE2_apply_one, hv, zero_lt_one, and_true,
      true_and]
    exact EReal.coe_lt_top v
  exact hopfShockWave_not_continuousAt hv
    ((hdiff.continuousOn (mkE2 v 1) hmem).continuousAt ((stripDomain ⊤).isOpen.mem_nhds hmem))

private lemma testFunction_characteristic_integral_zero (v x₀ : ℝ) (φ : 𝓓(stripDomain ⊤, ℝ)) :
    ∫ t : ℝ, ((∂_{EuclideanSpace.single (1 : Fin 2) (1 : ℝ)} φ) (mkE2 (x₀ + v * t) t) +
      v * (∂_{EuclideanSpace.single (0 : Fin 2) (1 : ℝ)} φ) (mkE2 (x₀ + v * t) t)) = 0 := by
  let ψ : ℝ → ℝ := fun t ↦ φ (mkE2 (x₀ + v * t) t)
  have hpath : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ mkE2 (x₀ + v * s) s)
      (v • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) t := by
    intro t
    have hfun : (fun s : ℝ ↦ mkE2 (x₀ + v * s) s) =
        fun s : ℝ ↦ (x₀ + v * s) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
          s • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
      ext s i; fin_cases i <;> simp
    rw [hfun]
    have hs : HasDerivAt (fun s : ℝ ↦ x₀ + v * s) v t := by
      simpa using ((hasDerivAt_id t).const_mul v).const_add x₀
    have h0 : HasDerivAt (fun s : ℝ ↦ (x₀ + v * s) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
        (v • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) t :=
      hs.smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
    have h1 : HasDerivAt (fun s : ℝ ↦ s • EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
        (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) t := by
      simpa using (hasDerivAt_id t).smul_const (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
    exact h0.add h1
  have hderiv_ψ : ∀ t : ℝ, HasDerivAt ψ
      ((∂_{EuclideanSpace.single (1 : Fin 2) (1 : ℝ)} φ) (mkE2 (x₀ + v * t) t) +
        v * (∂_{EuclideanSpace.single (0 : Fin 2) (1 : ℝ)} φ) (mkE2 (x₀ + v * t) t)) t := by
    intro t
    have hφ : HasFDerivAt (φ : E2 → ℝ) (fderiv ℝ (φ : E2 → ℝ) (mkE2 (x₀ + v * t) t))
        (mkE2 (x₀ + v * t) t) :=
      (φ.contDiff.differentiable (by simp) _).hasFDerivAt
    have hc : HasDerivAt (fun s : ℝ ↦ (φ : E2 → ℝ) (mkE2 (x₀ + v * s) s))
        ((fderiv ℝ (φ : E2 → ℝ) (mkE2 (x₀ + v * t) t))
          (v • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
            EuclideanSpace.single (1 : Fin 2) (1 : ℝ))) t :=
      HasFDerivAt.comp_hasDerivAt (l := (φ : E2 → ℝ)) (f := fun s : ℝ ↦ mkE2 (x₀ + v * s) s)
        t hφ (hpath t)
    have hderiv_at : HasDerivAt ψ
        ((fderiv ℝ (φ : E2 → ℝ) (mkE2 (x₀ + v * t) t))
          (v • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
            EuclideanSpace.single (1 : Fin 2) (1 : ℝ))) t := hc
    have hd0 : (∂_{EuclideanSpace.single (0 : Fin 2) (1 : ℝ)} φ) (mkE2 (x₀ + v * t) t) =
        fderiv ℝ (φ : E2 → ℝ) (mkE2 (x₀ + v * t) t)
          (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) := by
      rw [TestFunction.lineDerivOp_eq_lineDerivCLM (𝕜 := ℝ),
        TestFunction.lineDerivCLM_eq_fderivCLM,
        TestFunction.fderivCLM_apply_of_le φ (le_rfl : (⊤ : ℕ∞) + 1 ≤ ⊤)]
    have hd1 : (∂_{EuclideanSpace.single (1 : Fin 2) (1 : ℝ)} φ) (mkE2 (x₀ + v * t) t) =
        fderiv ℝ (φ : E2 → ℝ) (mkE2 (x₀ + v * t) t)
          (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) := by
      rw [TestFunction.lineDerivOp_eq_lineDerivCLM (𝕜 := ℝ),
        TestFunction.lineDerivCLM_eq_fderivCLM,
        TestFunction.fderivCLM_apply_of_le φ (le_rfl : (⊤ : ℕ∞) + 1 ≤ ⊤)]
    rw [map_add, map_smul, smul_eq_mul, add_comm, ← hd0, ← hd1] at hderiv_at
    exact hderiv_at
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : E2)).mp
    φ.hasCompactSupport.isCompact.isBounded
  let B₀ : ℝ := max R 0 + 1 / 2
  let B : ℝ := max R 0 + 1
  have hB0 : 0 < B := by dsimp [B]; positivity
  have hsupp_ψ : ∀ t : ℝ, B₀ ≤ |t| → ψ t = 0 := by
    intro t ht
    by_contra hnz
    have hmem : mkE2 (x₀ + v * t) t ∈ tsupport (φ : E2 → ℝ) :=
      subset_tsupport _ (Function.mem_support.mpr hnz)
    have hdist := Metric.mem_closedBall.mp (hR hmem)
    rw [dist_zero_right] at hdist
    have hle : |t| ≤ ‖mkE2 (x₀ + v * t) t‖ := by
      simpa [mkE2_apply_one, Real.norm_eq_abs] using
        PiLp.norm_apply_le (mkE2 (x₀ + v * t) t) 1
    have hRmax : R ≤ max R 0 := le_max_left R 0
    dsimp [B₀] at ht
    linarith
  have hcont_d : Continuous (fun t : ℝ ↦
      (∂_{EuclideanSpace.single (1 : Fin 2) (1 : ℝ)} φ) (mkE2 (x₀ + v * t) t) +
        v * (∂_{EuclideanSpace.single (0 : Fin 2) (1 : ℝ)} φ) (mkE2 (x₀ + v * t) t)) := by
    have hmk : Continuous (fun t : ℝ ↦ mkE2 (x₀ + v * t) t) :=
      continuous_iff_continuousAt.mpr fun t ↦ (hpath t).continuousAt
    have h0 := (∂_{EuclideanSpace.single (0 : Fin 2) (1 : ℝ)} φ).continuous.comp hmk
    have h1 := (∂_{EuclideanSpace.single (1 : Fin 2) (1 : ℝ)} φ).continuous.comp hmk
    exact h1.add (continuous_const.mul h0)
  have hvanish_outside : ∀ t : ℝ, t ∉ Set.Ioc (-B) B →
      (∂_{EuclideanSpace.single (1 : Fin 2) (1 : ℝ)} φ) (mkE2 (x₀ + v * t) t) +
        v * (∂_{EuclideanSpace.single (0 : Fin 2) (1 : ℝ)} φ) (mkE2 (x₀ + v * t) t) = 0 := by
    intro t ht
    rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at ht
    have hB₀pos : 0 < B₀ := by dsimp [B₀]; positivity
    have hlt_B : B₀ < B := by dsimp [B₀, B]; linarith
    have hnhds : ψ =ᶠ[𝓝 t] 0 := by
      rcases ht with hle | hgt
      · filter_upwards [Iio_mem_nhds (by linarith : t < -B₀)] with s hs
        have hs' : s < -B₀ := hs
        exact hsupp_ψ s (by rw [abs_of_neg (by linarith)]; linarith)
      · filter_upwards [Ioi_mem_nhds (by linarith : B₀ < t)] with s hs
        have hs' : B₀ < s := hs
        exact hsupp_ψ s (by rw [abs_of_pos (by linarith)]; linarith)
    exact (hderiv_ψ t).unique ((hasDerivAt_const t 0).congr_of_eventuallyEq hnhds)
  have hind_eq : Set.indicator (Set.Ioc (-B) B) (fun t : ℝ ↦
      (∂_{EuclideanSpace.single (1 : Fin 2) (1 : ℝ)} φ) (mkE2 (x₀ + v * t) t) +
        v * (∂_{EuclideanSpace.single (0 : Fin 2) (1 : ℝ)} φ) (mkE2 (x₀ + v * t) t)) =
      fun t : ℝ ↦ (∂_{EuclideanSpace.single (1 : Fin 2) (1 : ℝ)} φ) (mkE2 (x₀ + v * t) t) +
        v * (∂_{EuclideanSpace.single (0 : Fin 2) (1 : ℝ)} φ) (mkE2 (x₀ + v * t) t) := by
    ext t
    by_cases ht : t ∈ Set.Ioc (-B) B
    · simp [ht]
    · simp [ht, hvanish_outside t ht]
  have hsub_zero : ψ B - ψ (-B) = 0 := by
    have hB_le : B₀ ≤ |B| := by
      rw [abs_of_pos hB0]
      dsimp [B₀, B]; linarith
    have hnegB_le : B₀ ≤ |-B| := by
      rw [abs_neg, abs_of_pos hB0]
      dsimp [B₀, B]; linarith
    rw [hsupp_ψ B hB_le, hsupp_ψ (-B) hnegB_le, sub_self]
  rw [← hind_eq, integral_indicator measurableSet_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : -B ≤ B)]
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hderiv_ψ t)
    (hcont_d.intervalIntegrable (-B) B)).trans hsub_zero

private lemma integrable_testFunction_char (v x₀ : ℝ) (φ : 𝓓(stripDomain ⊤, ℝ)) :
    Integrable (fun t : ℝ ↦
      (∂_{EuclideanSpace.single (1 : Fin 2) (1 : ℝ)} φ) (mkE2 (x₀ + v * t) t) +
        v * (∂_{EuclideanSpace.single (0 : Fin 2) (1 : ℝ)} φ) (mkE2 (x₀ + v * t) t)) volume := by
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : E2)).mp
    φ.hasCompactSupport.isCompact.isBounded
  let B : ℝ := max R 0 + 1
  have hB0 : 0 < B := by dsimp [B]; positivity
  have hmk : Continuous (fun t : ℝ ↦ mkE2 (x₀ + v * t) t) :=
    continuous_mkE2_pair.comp ((continuous_const.add (continuous_const.mul continuous_id)).prodMk
      continuous_id)
  have hcont : Continuous (fun t : ℝ ↦
      (∂_{EuclideanSpace.single (1 : Fin 2) (1 : ℝ)} φ) (mkE2 (x₀ + v * t) t) +
        v * (∂_{EuclideanSpace.single (0 : Fin 2) (1 : ℝ)} φ) (mkE2 (x₀ + v * t) t)) := by
    have h0 := (∂_{EuclideanSpace.single (0 : Fin 2) (1 : ℝ)} φ).continuous.comp hmk
    have h1 := (∂_{EuclideanSpace.single (1 : Fin 2) (1 : ℝ)} φ).continuous.comp hmk
    exact h1.add (continuous_const.mul h0)
  have hsupp : HasCompactSupport (fun t : ℝ ↦
      (∂_{EuclideanSpace.single (1 : Fin 2) (1 : ℝ)} φ) (mkE2 (x₀ + v * t) t) +
        v * (∂_{EuclideanSpace.single (0 : Fin 2) (1 : ℝ)} φ) (mkE2 (x₀ + v * t) t)) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -B) (b := B))
      fun t ht ↦ ?_
    rw [Function.mem_support] at ht
    by_contra hnot
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
    have hnot_mem : mkE2 (x₀ + v * t) t ∉ tsupport (φ : E2 → ℝ) := by
      intro hm
      have hd := Metric.mem_closedBall.mp (hR hm)
      rw [dist_zero_right] at hd
      have hle : |t| ≤ ‖mkE2 (x₀ + v * t) t‖ := by
        simpa [mkE2_apply_one, Real.norm_eq_abs] using
          PiLp.norm_apply_le (mkE2 (x₀ + v * t) t) 1
      have hRmax : R ≤ max R 0 := le_max_left R 0
      rcases hnot with hlt | hgt
      · have ht_neg : t < 0 := by linarith
        have hB : B < |t| := by rw [abs_of_neg ht_neg]; dsimp [B] at *; linarith
        dsimp [B] at hB; linarith
      · have ht_pos : 0 < t := by linarith
        have hB : B < |t| := by rw [abs_of_pos ht_pos]; dsimp [B] at *; linarith
        dsimp [B] at hB; linarith
    let d0φ : 𝓓(stripDomain ⊤, ℝ) := ∂_{EuclideanSpace.single (0 : Fin 2) (1 : ℝ)} φ
    let d1φ : 𝓓(stripDomain ⊤, ℝ) := ∂_{EuclideanSpace.single (1 : Fin 2) (1 : ℝ)} φ
    have hsub0 : tsupport (d0φ : E2 → ℝ) ⊆ tsupport (φ : E2 → ℝ) := by
      have heq_f : (d0φ : E2 → ℝ) =
          fun x ↦ fderiv ℝ (φ : E2 → ℝ) x (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) := by
        ext x
        dsimp only [d0φ]
        rw [TestFunction.lineDerivOp_eq_lineDerivCLM (𝕜 := ℝ),
          TestFunction.lineDerivCLM_eq_fderivCLM,
          TestFunction.fderivCLM_apply_of_le φ (le_rfl : (⊤ : ℕ∞) + 1 ≤ ⊤)]
      rw [heq_f]
      exact tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
    have hsub1 : tsupport (d1φ : E2 → ℝ) ⊆ tsupport (φ : E2 → ℝ) := by
      have heq_f : (d1φ : E2 → ℝ) =
          fun x ↦ fderiv ℝ (φ : E2 → ℝ) x (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) := by
        ext x
        dsimp only [d1φ]
        rw [TestFunction.lineDerivOp_eq_lineDerivCLM (𝕜 := ℝ),
          TestFunction.lineDerivCLM_eq_fderivCLM,
          TestFunction.fderivCLM_apply_of_le φ (le_rfl : (⊤ : ℕ∞) + 1 ≤ ⊤)]
      rw [heq_f]
      exact tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
    have hd0 : (∂_{EuclideanSpace.single (0 : Fin 2) (1 : ℝ)} φ) (mkE2 (x₀ + v * t) t) = 0 := by
      change d0φ (mkE2 (x₀ + v * t) t) = 0
      exact image_eq_zero_of_notMem_tsupport fun hm ↦ hnot_mem (hsub0 hm)
    have hd1 : (∂_{EuclideanSpace.single (1 : Fin 2) (1 : ℝ)} φ) (mkE2 (x₀ + v * t) t) = 0 := by
      change d1φ (mkE2 (x₀ + v * t) t) = 0
      exact image_eq_zero_of_notMem_tsupport fun hm ↦ hnot_mem (hsub1 hm)
    exact ht (by simp [hd0, hd1])
  exact hcont.integrable_of_hasCompactSupport hsupp

private lemma integrable_testFunction_mul_complex {Ω : Opens E2} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [SMulZeroClass F ℂ] [ContinuousSMul F ℂ]
    (hnorm : ∀ (c : F) (z : ℂ), ‖c • z‖ ≤ ‖c‖ * ‖z‖) (ψ : 𝓓(Ω, F))
    {f : E2 → ℂ} (hf : LocallyIntegrableOn f Ω volume) :
    Integrable (fun p : E2 ↦ ψ p • f p) volume := by
  let K : Set E2 := tsupport (ψ : E2 → F)
  have hK_comp : IsCompact K := ψ.hasCompactSupport.isCompact
  have huK : IntegrableOn f K volume := hf.integrableOn_compact_subset ψ.tsupport_subset hK_comp
  obtain ⟨M₀, hM₀⟩ := hK_comp.exists_bound_of_continuousOn ψ.continuous.continuousOn
  let M : ℝ := max M₀ 0
  have hdom : Integrable (K.indicator (fun p : E2 ↦ M * ‖f p‖)) volume :=
    IntegrableOn.integrable_indicator (huK.norm.const_mul M) hK_comp.measurableSet
  have hmeas_f : AEStronglyMeasurable (K.indicator f) volume :=
    (aestronglyMeasurable_indicator_iff hK_comp.measurableSet).mpr huK.aestronglyMeasurable
  have h0 : ∀ z : ℂ, (0 : F) • z = 0 := fun z ↦ norm_le_zero_iff.mp (by simpa using hnorm 0 z)
  have heq : (fun q : E2 ↦ ψ q • f q) = fun q : E2 ↦ ψ q • K.indicator f q := by
    ext q
    by_cases hq : q ∈ K
    · simp [hq]
    · have hψq : (ψ : E2 → F) q = 0 := image_eq_zero_of_notMem_tsupport hq
      rw [Set.indicator_of_notMem hq, hψq, smul_zero, h0]
  refine hdom.mono' ?_ (Filter.Eventually.of_forall fun p ↦ ?_)
  · rw [heq]
    exact ψ.continuous.aestronglyMeasurable.smul hmeas_f
  · by_cases hp : p ∈ K
    · simp only [Set.indicator_of_mem hp]
      exact (hnorm (ψ p) (f p)).trans
        (mul_le_mul_of_nonneg_right ((hM₀ p hp).trans (le_max_left M₀ 0)) (norm_nonneg _))
    · have hψp : (ψ : E2 → F) p = 0 := image_eq_zero_of_notMem_tsupport hp
      rw [Set.indicator_of_notMem hp, hψp, h0, norm_zero]

private lemma hopfShockWave_flux_locallyIntegrableOn (v : ℝ) (Ω : Opens E2) :
    LocallyIntegrableOn (fun p : E2 ↦ (1 / 2 : ℂ) * (hopfShockWave v p) ^ 2) Ω volume := by
  have hflux_eq : (fun p : E2 ↦ (1 / 2 : ℂ) * (hopfShockWave v p) ^ 2) =
      fun p : E2 ↦ (v : ℂ) * hopfShockWave v p := by
    ext p
    simp only [hopfShockWave_apply]
    split_ifs <;> ring
  rw [hflux_eq]
  refine (LocallyIntegrable.mono
    (continuous_const (X := E2) (Y := ℂ) (y := (v : ℂ) * (2 * v : ℂ))).locallyIntegrable
    (measurable_const.mul (hopfShockWave_measurable v)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun p ↦ ?_)).locallyIntegrableOn Ω
  dsimp only [Pi.mul_apply]
  rw [hopfShockWave_apply, norm_mul, norm_mul]
  split_ifs
  · exact le_rfl
  · rw [norm_zero, mul_zero]; positivity

/-- **`Example (Hopf Equation)`, item `(i)` (`main.tex:1983-1995`)**: for $v > 0$, the shock wave
$u(x, t) = 2v H(x - vt)$ is a distributional solution of the conservation law
$u_t + \left[\frac{1}{2} u^2\right]_x = 0$ in $\mathcal{D}'((0, \infty) \times (0, \infty))$. -/
theorem hopfShockWave_distributional_solution {v : ℝ} (_hv : 0 < v) :
    ∂_{EuclideanSpace.single (1 : Fin 2) (1 : ℝ)}
        (Distribution.ofFun (stripDomain ⊤) (hopfShockWave v) volume ⊤) +
      ∂_{EuclideanSpace.single (0 : Fin 2) (1 : ℝ)}
        (Distribution.ofFun (stripDomain ⊤)
          (fun p ↦ (1 / 2 : ℂ) * (hopfShockWave v p) ^ 2) volume ⊤) = 0 := by
  ext φ
  have hflux_eq : (fun p : E2 ↦ (1 / 2 : ℂ) * (hopfShockWave v p) ^ 2) =
      fun p : E2 ↦ (v : ℂ) * hopfShockWave v p := by
    ext p
    simp only [hopfShockWave_apply]
    split_ifs <;> ring
  have hflux_loc : LocallyIntegrableOn (fun p : E2 ↦ (1 / 2 : ℂ) * (hopfShockWave v p) ^ 2)
      (stripDomain ⊤) volume :=
    hopfShockWave_flux_locallyIntegrableOn v (stripDomain ⊤)
  rw [add_apply, zero_apply, Distribution.lineDerivOp_apply_apply,
    Distribution.lineDerivOp_apply_apply, map_neg, map_neg,
    Distribution.ofFun_apply (hopfShockWave_locallyIntegrableOn v (stripDomain ⊤)),
    Distribution.ofFun_apply hflux_loc]
  have hint1 : Integrable (fun p : E2 ↦ (∂_{EuclideanSpace.single (1 : Fin 2) (1 : ℝ)} φ) p •
      hopfShockWave v p) volume :=
    integrable_testFunction_mul_complex (fun c z ↦ (norm_smul c z).le)
      (∂_{EuclideanSpace.single (1 : Fin 2) (1 : ℝ)} φ)
      (hopfShockWave_locallyIntegrableOn v (stripDomain ⊤))
  have hint2 : Integrable (fun p : E2 ↦ (∂_{EuclideanSpace.single (0 : Fin 2) (1 : ℝ)} φ) p •
      ((1 / 2 : ℂ) * (hopfShockWave v p) ^ 2)) volume :=
    integrable_testFunction_mul_complex (fun c z ↦ (norm_smul c z).le)
      (∂_{EuclideanSpace.single (0 : Fin 2) (1 : ℝ)} φ) hflux_loc
  have hsum_eq :
      (-(∫ p : E2, (∂_{EuclideanSpace.single (1 : Fin 2) (1 : ℝ)} φ) p • hopfShockWave v p) +
        -(∫ p : E2, (∂_{EuclideanSpace.single (0 : Fin 2) (1 : ℝ)} φ) p •
          ((1 / 2 : ℂ) * (hopfShockWave v p) ^ 2))) =
      -(∫ p : E2,
        ((∂_{EuclideanSpace.single (1 : Fin 2) (1 : ℝ)} φ) p • hopfShockWave v p +
         (∂_{EuclideanSpace.single (0 : Fin 2) (1 : ℝ)} φ) p •
           ((1 / 2 : ℂ) * (hopfShockWave v p) ^ 2))) := by
    rw [integral_add hint1 hint2]; ring
  rw [hsum_eq, neg_eq_zero]
  let G : E2 → ℂ := fun p ↦
    if v * p 1 ≤ p 0 then
      (2 * v : ℂ) * ((((∂_{EuclideanSpace.single (1 : Fin 2) (1 : ℝ)} φ) p +
        v * (∂_{EuclideanSpace.single (0 : Fin 2) (1 : ℝ)} φ) p : ℝ) : ℂ))
    else 0
  have hG_eq : (fun p : E2 ↦
      (∂_{EuclideanSpace.single (1 : Fin 2) (1 : ℝ)} φ) p • hopfShockWave v p +
      (∂_{EuclideanSpace.single (0 : Fin 2) (1 : ℝ)} φ) p •
        ((1 / 2 : ℂ) * (hopfShockWave v p) ^ 2)) = G := by
    ext p
    have hflux_p := congrFun hflux_eq p
    rw [hflux_p]
    simp only [G, hopfShockWave_apply, Complex.real_smul]
    split_ifs <;> push_cast <;> ring
  rw [hG_eq]
  let e : E2 ≃ᵐ ℝ × ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow
  have he_mp : MeasurePreserving e volume volume :=
    (volume_preserving_finTwoArrow ℝ).comp
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))
  let G₂ : ℝ × ℝ → ℂ := fun q ↦ G (mkE2 q.1 q.2)
  have hG_e : ∀ p : E2, G p = G₂ (e p) := fun p ↦ by
    have heq : mkE2 (e p).1 (e p).2 = p := by
      ext i
      fin_cases i <;> simp [e]
    simp only [G₂, heq]
  have hint_G₂ : Integrable G₂ volume := by
    have hintG : Integrable G volume := by
      rw [← hG_eq]
      exact hint1.add hint2
    have h1 : Integrable (G₂ ∘ e) volume :=
      hintG.congr (Filter.Eventually.of_forall hG_e)
    exact (he_mp.integrable_comp_emb e.measurableEmbedding).mp h1
  have h_e_int : ∫ p : E2, G p = ∫ q : ℝ × ℝ, G₂ q := by
    rw [integral_congr_ae (Filter.Eventually.of_forall hG_e), ← he_mp.integral_comp']
  let shear : ℝ × ℝ ≃ᵐ ℝ × ℝ :=
    { toFun := fun q ↦ (q.1 + v * q.2, q.2)
      invFun := fun q ↦ (q.1 - v * q.2, q.2)
      left_inv := fun q ↦ by ext <;> ring
      right_inv := fun q ↦ by ext <;> ring
      measurable_toFun := ((measurable_fst.add (measurable_const.mul measurable_snd)).prodMk
        measurable_snd)
      measurable_invFun := ((measurable_fst.sub (measurable_const.mul measurable_snd)).prodMk
        measurable_snd) }
  have hshear_mp : MeasurePreserving shear volume volume := by
    have hprod_eq : (volume : Measure (ℝ × ℝ)) = (volume : Measure ℝ).prod volume :=
      Measure.volume_eq_prod ℝ ℝ
    have hraw : MeasurePreserving (fun q : ℝ × ℝ ↦ (q.1, q.2 + v * q.1))
        ((volume : Measure ℝ).prod volume) ((volume : Measure ℝ).prod volume) :=
      (MeasurePreserving.id volume).skew_product
        (measurable_snd.add (measurable_const.mul measurable_fst))
        (Filter.Eventually.of_forall fun t ↦ map_add_right_eq_self volume (v * t))
    have hswap : MeasurePreserving (fun q : ℝ × ℝ ↦ (q.1 + v * q.2, q.2)) volume volume := by
      rw [hprod_eq]
      exact Measure.measurePreserving_swap.comp (hraw.comp Measure.measurePreserving_swap)
    exact hswap
  let H : ℝ × ℝ → ℂ := fun q ↦
    if 0 ≤ q.1 then
      (2 * v : ℂ) *
        ((((∂_{EuclideanSpace.single (1 : Fin 2) (1 : ℝ)} φ) (mkE2 (q.1 + v * q.2) q.2) +
          v * (∂_{EuclideanSpace.single (0 : Fin 2) (1 : ℝ)} φ)
            (mkE2 (q.1 + v * q.2) q.2) : ℝ) : ℂ))
    else 0
  have hG₂_shear : ∀ q : ℝ × ℝ, G₂ (shear q) = H q := fun q ↦ by
    have hsq : shear q = (q.1 + v * q.2, q.2) := rfl
    dsimp only [G₂]
    rw [hsq]
    simp only [G, H, mkE2_apply_zero, mkE2_apply_one]
    have hcond : v * q.2 ≤ q.1 + v * q.2 ↔ 0 ≤ q.1 := ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    simp only [hcond]
  have hint_H : Integrable H volume := by
    have h1 : Integrable (G₂ ∘ shear) volume := hshear_mp.integrable_comp_of_integrable hint_G₂
    exact h1.congr (Filter.Eventually.of_forall hG₂_shear)
  rw [h_e_int, ← hshear_mp.integral_comp' G₂,
    integral_congr_ae (Filter.Eventually.of_forall hG₂_shear),
    Measure.volume_eq_prod ℝ ℝ,
    MeasureTheory.integral_prod H (by rwa [← Measure.volume_eq_prod ℝ ℝ])]
  have hinner : ∀ x₀ : ℝ, ∫ t : ℝ, H (x₀, t) = 0 := by
    intro x₀
    by_cases hx₀ : 0 ≤ x₀
    · simp only [H, hx₀, ↓reduceIte]
      rw [integral_const_mul]
      change 2 * (v : ℂ) * ∫ a : ℝ, Complex.ofRealCLM
        ((∂_{EuclideanSpace.single (1 : Fin 2) (1 : ℝ)} φ) (mkE2 (x₀ + v * a) a) +
          v * (∂_{EuclideanSpace.single (0 : Fin 2) (1 : ℝ)} φ) (mkE2 (x₀ + v * a) a)) = 0
      rw [Complex.ofRealCLM.integral_comp_comm (integrable_testFunction_char v x₀ φ),
        testFunction_characteristic_integral_zero, map_zero, mul_zero]
    · simp [H, hx₀]
  simp [hinner]

private lemma hopfShockWave_integral_of_lt_left {v a b s : ℝ} (hab : a < b) (hs : v * s < a) :
    ∫ x in a..b, hopfShockWave v (mkE2 x s) = (2 * v : ℂ) * ((b - a : ℝ) : ℂ) := by
  have hcongr : Set.EqOn (fun x ↦ hopfShockWave v (mkE2 x s)) (fun _ ↦ (2 * v : ℂ))
      (Set.uIcc a b) := by
    intro x hx
    rw [Set.uIcc_of_le hab.le] at hx
    have hle : v * s ≤ x := by linarith [hx.1]
    simp [hopfShockWave_apply, hle]
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const,
    Complex.real_smul]
  ring

private lemma hopfShockWave_integral_of_gt_right {v a b s : ℝ} (hab : a < b) (hs : b < v * s) :
    ∫ x in a..b, hopfShockWave v (mkE2 x s) = 0 := by
  have hcongr : Set.EqOn (fun x ↦ hopfShockWave v (mkE2 x s)) (fun _ ↦ (0 : ℂ))
      (Set.uIcc a b) := by
    intro x hx
    rw [Set.uIcc_of_le hab.le] at hx
    have hnot : ¬ (v * s ≤ x) := by linarith [hx.2]
    simp [hopfShockWave_apply, hnot]
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]

private lemma hopfShockWave_integral_of_between {v a b s : ℝ} (ha : a < v * s) (hb : v * s < b) :
    ∫ x in a..b, hopfShockWave v (mkE2 x s) = (2 * v : ℂ) * ((b - v * s : ℝ) : ℂ) := by
  have hae_left : ∀ᵐ x ∂volume,
      x ∈ Set.uIoc a (v * s) → hopfShockWave v (mkE2 x s) = 0 := by
    have hne : ∀ᵐ x ∂volume, x ≠ v * s := by
      rw [ae_iff]
      simp [measure_singleton (v * s)]
    filter_upwards [hne] with x hne_x hx
    rw [Set.uIoc_of_le ha.le] at hx
    have hlt : x < v * s := lt_of_le_of_ne hx.2 hne_x
    simp [hopfShockWave_apply, not_le.mpr hlt]
  have hint_left : IntervalIntegrable (fun x ↦ hopfShockWave v (mkE2 x s)) volume a (v * s) :=
    (intervalIntegrable_const (c := (0 : ℂ))).congr_ae
      ((ae_restrict_iff' measurableSet_uIoc).mpr (hae_left.mono fun _ h hx ↦ (h hx).symm))
  have hint_right : IntervalIntegrable (fun x ↦ hopfShockWave v (mkE2 x s)) volume (v * s) b := by
    refine (intervalIntegrable_const (c := (2 * v : ℂ))).congr fun x hx ↦ ?_
    rw [Set.uIoc_of_le hb.le] at hx
    simp [hopfShockWave_apply, le_of_lt hx.1]
  rw [← intervalIntegral.integral_add_adjacent_intervals hint_left hint_right]
  have h1 : ∫ x in a..(v * s), hopfShockWave v (mkE2 x s) = 0 := by
    rw [intervalIntegral.integral_congr_ae hae_left, intervalIntegral.integral_zero]
  have h2 : ∫ x in (v * s)..b, hopfShockWave v (mkE2 x s) =
      (2 * v : ℂ) * ((b - v * s : ℝ) : ℂ) := by
    have hcongr : Set.EqOn (fun x ↦ hopfShockWave v (mkE2 x s)) (fun _ ↦ (2 * v : ℂ))
        (Set.uIcc (v * s) b) := by
      intro x hx
      rw [Set.uIcc_of_le hb.le] at hx
      simp [hopfShockWave_apply, hx.1]
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const,
      Complex.real_smul]
    ring
  rw [h1, h2, zero_add]

/-- **`Example (Hopf Equation)`, item `(iii)` (`main.tex:2005-2013`)**: for $v > 0$, $0 < a < b$,
and $t > 0$ away from the shock arrival and departure times $t \ne a/v, b/v$, the shock wave
$u(x, t) = 2v H(x - vt)$ satisfies the integral conservation law
$\frac{d}{dt}\int_a^b u(x, t)\, dx = \frac{1}{2}\left[u^2(a, t) - u^2(b, t)\right]$. -/
theorem hopfShockWave_integral_hasDerivAt {v a b t : ℝ} (hv : 0 < v) (_ha : 0 < a) (hab : a < b)
    (_ht : 0 < t) (hta : t ≠ a / v) (htb : t ≠ b / v) :
    HasDerivAt (fun s : ℝ ↦ ∫ x in a..b, hopfShockWave v (mkE2 x s))
      ((1 / 2 : ℂ) * (hopfShockWave v (mkE2 a t) ^ 2 - hopfShockWave v (mkE2 b t) ^ 2)) t := by
  have hvta : v * t ≠ a := fun h ↦ hta ((eq_div_iff hv.ne').mpr (by linarith))
  have hvtb : v * t ≠ b := fun h ↦ htb ((eq_div_iff hv.ne').mpr (by linarith))
  rcases lt_or_gt_of_ne hvta with hlt_a | hgt_a
  · have hnhds : (fun s : ℝ ↦ ∫ x in a..b, hopfShockWave v (mkE2 x s)) =ᶠ[𝓝 t]
        fun _ : ℝ ↦ (2 * v : ℂ) * ((b - a : ℝ) : ℂ) := by
      filter_upwards [(continuous_const.mul continuous_id).continuousAt.eventually
        (gt_mem_nhds hlt_a)] with s hs
      exact hopfShockWave_integral_of_lt_left hab hs
    have hderiv : HasDerivAt (fun s : ℝ ↦ ∫ x in a..b, hopfShockWave v (mkE2 x s)) 0 t :=
      (hasDerivAt_const t _).congr_of_eventuallyEq hnhds
    have hrhs : (1 / 2 : ℂ) *
        (hopfShockWave v (mkE2 a t) ^ 2 - hopfShockWave v (mkE2 b t) ^ 2) = 0 := by
      have h1 : v * t ≤ a := hlt_a.le
      have h2 : v * t ≤ b := by linarith
      simp [hopfShockWave_apply, h1, h2]
    rwa [hrhs]
  · rcases lt_or_gt_of_ne hvtb with hlt_b | hgt_b
    · have hnhds : (fun s : ℝ ↦ ∫ x in a..b, hopfShockWave v (mkE2 x s)) =ᶠ[𝓝 t]
          fun s : ℝ ↦ (2 * v : ℂ) * ((b - v * s : ℝ) : ℂ) := by
        have h1 :=
          (continuous_const.mul continuous_id).continuousAt.eventually (lt_mem_nhds hgt_a)
        have h2 :=
          (continuous_const.mul continuous_id).continuousAt.eventually (gt_mem_nhds hlt_b)
        filter_upwards [h1, h2] with s hs1 hs2
        exact hopfShockWave_integral_of_between hs1 hs2
      have hlin : HasDerivAt (fun s : ℝ ↦ (2 * v : ℂ) * ((b - v * s : ℝ) : ℂ))
          (-2 * (v : ℂ) ^ 2) t := by
        have hs0 : HasDerivAt (fun s : ℝ ↦ b - v * s) (-v) t := by
          simpa using ((hasDerivAt_id t).const_mul v).const_sub b
        have hs1 : HasDerivAt (fun s : ℝ ↦ ((b - v * s : ℝ) : ℂ)) ((-v : ℝ) : ℂ) t :=
          (Complex.ofRealCLM.hasDerivAt.scomp t hs0).congr_deriv (by simp)
        exact (hs1.const_mul (2 * v : ℂ)).congr_deriv (by push_cast; ring)
      have hderiv : HasDerivAt (fun s : ℝ ↦ ∫ x in a..b, hopfShockWave v (mkE2 x s))
          (-2 * (v : ℂ) ^ 2) t :=
        hlin.congr_of_eventuallyEq hnhds
      have hrhs : (1 / 2 : ℂ) *
          (hopfShockWave v (mkE2 a t) ^ 2 - hopfShockWave v (mkE2 b t) ^ 2) =
          -2 * (v : ℂ) ^ 2 := by
        have h1 : ¬ (v * t ≤ a) := not_le.mpr hgt_a
        have h2 : v * t ≤ b := hlt_b.le
        simp only [hopfShockWave_apply, mkE2_apply_zero, mkE2_apply_one, h1, ↓reduceIte, h2]
        ring
      rwa [hrhs]
    · have hnhds : (fun s : ℝ ↦ ∫ x in a..b, hopfShockWave v (mkE2 x s)) =ᶠ[𝓝 t]
          fun _ : ℝ ↦ (0 : ℂ) := by
        filter_upwards [(continuous_const.mul continuous_id).continuousAt.eventually
          (lt_mem_nhds hgt_b)] with s hs
        exact hopfShockWave_integral_of_gt_right hab hs
      have hderiv : HasDerivAt (fun s : ℝ ↦ ∫ x in a..b, hopfShockWave v (mkE2 x s)) 0 t :=
        (hasDerivAt_const t (0 : ℂ)).congr_of_eventuallyEq hnhds
      have hrhs : (1 / 2 : ℂ) *
          (hopfShockWave v (mkE2 a t) ^ 2 - hopfShockWave v (mkE2 b t) ^ 2) = 0 := by
        have h1 : ¬ (v * t ≤ a) := not_le.mpr hgt_a
        have h2 : ¬ (v * t ≤ b) := not_le.mpr hgt_b
        simp [hopfShockWave_apply, h1, h2]
      rwa [hrhs]

/-- At the shock entry time $t = a / v$, the spatial integral $\int_a^b u(x, t)\, dx$ has a
corner (left derivative $0$ and right derivative $-2v^2 \ne 0$) and is not differentiable. -/
theorem hopfShockWave_integral_not_differentiableAt_left {v a b : ℝ} (hv : 0 < v) (_ha : 0 < a)
    (hab : a < b) :
    ¬ DifferentiableAt ℝ (fun s : ℝ ↦ ∫ x in a..b, hopfShockWave v (mkE2 x s)) (a / v) := by
  rintro ⟨d, hd⟩
  have hslope := hasDerivAt_iff_tendsto_slope.mp hd.hasDerivAt
  have hv0 : v * (a / v) = a := mul_div_cancel₀ a hv.ne'
  have hbetween0 : ∫ x in a..b, hopfShockWave v (mkE2 x (a / v)) =
      (2 * v : ℂ) * ((b - a : ℝ) : ℂ) := by
    have hcongr : Set.EqOn (fun x ↦ hopfShockWave v (mkE2 x (a / v))) (fun _ ↦ (2 * v : ℂ))
        (Set.uIcc a b) := by
      intro x hx
      rw [Set.uIcc_of_le hab.le] at hx
      have hle : v * (a / v) ≤ x := by linarith [hx.1]
      simp [hopfShockWave_apply, hle]
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const,
      Complex.real_smul]
    ring
  have hleft_seq : Tendsto (fun n : ℕ ↦ a / v - 1 / ((n : ℝ) + 1)) atTop (𝓝[≠] (a / v)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Filter.Eventually.of_forall fun n ↦ ?_⟩
    · have h0 : Tendsto (fun n : ℕ ↦ a / v - 1 / ((n : ℝ) + 1)) atTop (𝓝 (a / v - 0)) :=
        tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using h0
    · have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      linarith
  have hd0 : (0 : ℂ) = d 1 := by
    have hlim := hslope.comp hleft_seq
    have hconst : (slope (fun s : ℝ ↦ ∫ x in a..b, hopfShockWave v (mkE2 x s)) (a / v)) ∘
        (fun n : ℕ ↦ a / v - 1 / ((n : ℝ) + 1)) = fun _ ↦ (0 : ℂ) := by
      ext n
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      have hvt : v * (a / v - 1 / ((n : ℝ) + 1)) < a := by nlinarith
      simp only [Function.comp_apply, slope_def_module,
        hopfShockWave_integral_of_lt_left hab hvt, hbetween0, sub_self, smul_zero]
    rw [hconst] at hlim
    exact tendsto_nhds_unique tendsto_const_nhds hlim
  have hright_seq : Tendsto (fun n : ℕ ↦ a / v + 1 / ((n : ℝ) + 1)) atTop (𝓝[≠] (a / v)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Filter.Eventually.of_forall fun n ↦ ?_⟩
    · have h0 : Tendsto (fun n : ℕ ↦ a / v + 1 / ((n : ℝ) + 1)) atTop (𝓝 (a / v + 0)) :=
        tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using h0
    · have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (v / (b - a))
  have hd_right : (-2 * (v : ℂ) ^ 2) = d 1 := by
    have hlim := hslope.comp hright_seq
    have hev : ∀ᶠ n : ℕ in atTop,
        slope (fun s : ℝ ↦ ∫ x in a..b, hopfShockWave v (mkE2 x s)) (a / v)
          (a / v + 1 / ((n : ℝ) + 1)) = -2 * (v : ℂ) ^ 2 := by
      refine Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      have hgt : a < v * (a / v + 1 / ((n : ℝ) + 1)) := by nlinarith
      have hlt : v * (a / v + 1 / ((n : ℝ) + 1)) < b := by
        have hn' : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
        have hba : 0 < b - a := sub_pos.mpr hab
        have h1 : v < (b - a) * ((n : ℝ) + 1) := by
          have := (div_lt_iff₀ hba).mp hN
          nlinarith
        have h2 : v / ((n : ℝ) + 1) < b - a := (div_lt_iff₀ (by positivity)).mpr h1
        calc
          v * (a / v + 1 / ((n : ℝ) + 1)) = a + v / ((n : ℝ) + 1) := by
            rw [mul_add, hv0]; ring
          _ < a + (b - a) := by linarith
          _ = b := by ring
      rw [slope_def_module, hopfShockWave_integral_of_between hgt hlt, hbetween0]
      have hsub_t : (a / v + 1 / ((n : ℝ) + 1)) - a / v = 1 / ((n : ℝ) + 1) := by ring
      rw [hsub_t, one_div, inv_inv, Complex.real_smul]
      have hne_n : (((n : ℝ) + 1 : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast (by positivity : (n : ℝ) + 1 ≠ 0)
      have hv_prod : v * (a / v + ((n : ℝ) + 1)⁻¹) = a + v * (((n : ℝ) + 1)⁻¹) := by
        rw [mul_add, hv0]
      rw [hv_prod]
      push_cast
      field_simp [hne_n]
      ring
    have hlim' : Tendsto (fun _ : ℕ ↦ (-2 * (v : ℂ) ^ 2)) atTop (𝓝 (d 1)) :=
      (tendsto_congr' hev).mp (by simpa [Function.comp_def] using hlim)
    exact tendsto_nhds_unique tendsto_const_nhds hlim'
  have heq0 : (-2 * (v : ℂ) ^ 2) = 0 := hd_right.trans hd0.symm
  have hv0' : (v : ℂ) = 0 := by
    have hsq : (v : ℂ) ^ 2 = 0 := by
      have := congrArg (fun z : ℂ ↦ z / (-2)) heq0
      simpa using this
    exact sq_eq_zero_iff.mp hsq
  exact hv.ne' (Complex.ofReal_eq_zero.mp hv0')

/-- **Counterexample for the Shock Integral Formula (`Example 13.1`, `main.tex:2008-2011`)**:
in `Example 13.1`, item `(iii)`, the paper states that
$2v \frac{d}{dt}\int_{a-vt}^{b-vt} H(x)\, dx = -2v^2 H(vt - a)$ and
$2v^2 [H(a - vt) - H(b - vt)] = -2v^2 H(vt - a)$. Whenever $b < vt$, both the true time
derivative $\frac{d}{dt}\int_a^b u(x, t)\, dx$ and $\frac{1}{2}[u^2(a, t) - u^2(b, t)]$ equal
$0$, whereas $-2v^2 H(vt - a) = -2v^2 \ne 0$. Evaluated at $v = 1, a = 1, b = 2, t = 3$, the
true derivative and flux difference are $0$, while $-2v^2 H(vt - a) = -2$. -/
theorem erratum_hopf_shock_integral_sign :
    HasDerivAt (fun s : ℝ ↦ ∫ x in (1 : ℝ)..2, hopfShockWave 1 (mkE2 x s)) 0 3 ∧
      (1 / 2 : ℂ) * (hopfShockWave 1 (mkE2 1 3) ^ 2 - hopfShockWave 1 (mkE2 2 3) ^ 2) = 0 ∧
      (-2 * (1 : ℂ) ^ 2 * (if (0 : ℝ) ≤ 1 * 3 - 1 then (1 : ℂ) else 0)) = -2 ∧
      (-2 : ℂ) ≠ 0 := by
  have hd := hopfShockWave_integral_hasDerivAt (v := 1) (a := 1) (b := 2) (t := 3)
    zero_lt_one zero_lt_one (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hrhs : (1 / 2 : ℂ) *
      (hopfShockWave 1 (mkE2 1 3) ^ 2 - hopfShockWave 1 (mkE2 2 3) ^ 2) = 0 := by
    norm_num [hopfShockWave_apply]
  rw [hrhs] at hd
  refine ⟨hd, hrhs, ?_, by norm_num⟩
  norm_num

/-! ## 2. Remark: Weak Solutions (`main.tex:2016-2040`) -/

/-- Weak integral formulation $\iint_\Omega [u \tau_t + F(u) \tau_x]\, dx\, dt = 0$ for all
test functions $\tau \in \mathcal{D}(\Omega)$ (`Remark 13.2`, `main.tex:2024`). -/
def IsWeakConservationLawSolution (Ω : Opens E2) (u flux : E2 → ℂ) : Prop :=
  ∀ τ : 𝓓(Ω, ℝ),
    ∫ p : E2, (((∂_{EuclideanSpace.single (1 : Fin 2) (1 : ℝ)} τ) p : ℝ) : ℂ) * u p +
      (((∂_{EuclideanSpace.single (0 : Fin 2) (1 : ℝ)} τ) p : ℝ) : ℂ) * flux p = 0

theorem isWeakConservationLawSolution_def (Ω : Opens E2) (u flux : E2 → ℂ) :
    IsWeakConservationLawSolution Ω u flux =
      ∀ τ : 𝓓(Ω, ℝ),
        ∫ p : E2, (((∂_{EuclideanSpace.single (1 : Fin 2) (1 : ℝ)} τ) p : ℝ) : ℂ) * u p +
          (((∂_{EuclideanSpace.single (0 : Fin 2) (1 : ℝ)} τ) p : ℝ) : ℂ) * flux p = 0 := by
  unfold IsWeakConservationLawSolution; rfl

theorem isWeakConservationLawSolution_iff {Ω : Opens E2} {u flux : E2 → ℂ} :
    IsWeakConservationLawSolution Ω u flux ↔
      ∀ τ : 𝓓(Ω, ℝ),
        ∫ p : E2, (((∂_{EuclideanSpace.single (1 : Fin 2) (1 : ℝ)} τ) p : ℝ) : ℂ) * u p +
          (((∂_{EuclideanSpace.single (0 : Fin 2) (1 : ℝ)} τ) p : ℝ) : ℂ) * flux p = 0 := by
  unfold IsWeakConservationLawSolution; exact Iff.rfl

/-- Complex test-function pairing identity (`Remark 13.2`, `main.tex:2030-2032`):
$\langle u_t + [F(u)]_x, \tau \rangle = -\iint_\Omega [u \tau_t + F(u) \tau_x]\, dx\, dt$ for
every $\tau \in \mathcal{D}(\Omega, \mathbb{C})$. -/
theorem distributional_conservation_complexPairing_eq {Ω : Opens E2} {u flux : E2 → ℂ}
    (hu : LocallyIntegrableOn u Ω volume) (hflux : LocallyIntegrableOn flux Ω volume)
    (τ : 𝓓(Ω, ℂ)) :
    (∂_{EuclideanSpace.single (1 : Fin 2) (1 : ℝ)} (Distribution.ofFun Ω u volume ⊤) +
      ∂_{EuclideanSpace.single (0 : Fin 2) (1 : ℝ)}
        (Distribution.ofFun Ω flux volume ⊤)).complexPairing τ =
      - ∫ p : E2, (∂_{EuclideanSpace.single (1 : Fin 2) (1 : ℝ)} τ) p * u p +
        (∂_{EuclideanSpace.single (0 : Fin 2) (1 : ℝ)} τ) p * flux p := by
  rw [Distribution.complexPairing_add, Distribution.complexPairing_lineDerivOp,
    Distribution.complexPairing_lineDerivOp, Distribution.complexPairing_ofFun hu,
    Distribution.complexPairing_ofFun hflux]
  have hint1 : Integrable (fun p : E2 ↦ (∂_{EuclideanSpace.single (1 : Fin 2) (1 : ℝ)} τ) p * u p)
      volume := by
    simpa only [smul_eq_mul] using
      integrable_testFunction_mul_complex (fun c z ↦ (norm_smul c z).le)
        (∂_{EuclideanSpace.single (1 : Fin 2) (1 : ℝ)} τ) hu
  have hint2 : Integrable
      (fun p : E2 ↦ (∂_{EuclideanSpace.single (0 : Fin 2) (1 : ℝ)} τ) p * flux p) volume := by
    simpa only [smul_eq_mul] using
      integrable_testFunction_mul_complex (fun c z ↦ (norm_smul c z).le)
        (∂_{EuclideanSpace.single (0 : Fin 2) (1 : ℝ)} τ) hflux
  rw [integral_add hint1 hint2]
  ring

/-- **`Remark 13.2` (`main.tex:2016-2040`)**: for locally integrable $u, F(u)$ on
$\Omega$, $u_t + [F(u)]_x = 0$ in $\mathcal{D}'(\Omega)$ if and only if $u$ is a weak integral
solution $\iint_\Omega [u \tau_t + F(u) \tau_x]\, dx\, dt = 0$ for every
$\tau \in \mathcal{D}(\Omega)$. -/
theorem distributional_conservation_iff_weak_integral {Ω : Opens E2} {u flux : E2 → ℂ}
    (hu : LocallyIntegrableOn u Ω volume) (hflux : LocallyIntegrableOn flux Ω volume) :
    ∂_{EuclideanSpace.single (1 : Fin 2) (1 : ℝ)} (Distribution.ofFun Ω u volume ⊤) +
      ∂_{EuclideanSpace.single (0 : Fin 2) (1 : ℝ)}
        (Distribution.ofFun Ω flux volume ⊤) = 0 ↔
      IsWeakConservationLawSolution Ω u flux := by
  rw [DFunLike.ext_iff, isWeakConservationLawSolution_iff]
  refine forall_congr' fun τ ↦ ?_
  have h1 : Integrable (fun p : E2 ↦
      (((∂_{EuclideanSpace.single (1 : Fin 2) (1 : ℝ)} τ) p : ℝ) : ℂ) * u p) volume :=
    integrable_testFunction_mul_complex (fun c z ↦ (norm_smul c z).le)
      (∂_{EuclideanSpace.single (1 : Fin 2) (1 : ℝ)} τ) hu
  have h2 : Integrable (fun p : E2 ↦
      (((∂_{EuclideanSpace.single (0 : Fin 2) (1 : ℝ)} τ) p : ℝ) : ℂ) * flux p) volume :=
    integrable_testFunction_mul_complex (fun c z ↦ (norm_smul c z).le)
      (∂_{EuclideanSpace.single (0 : Fin 2) (1 : ℝ)} τ) hflux
  rw [add_apply, zero_apply, Distribution.lineDerivOp_apply_apply,
    Distribution.lineDerivOp_apply_apply, map_neg, map_neg, Distribution.ofFun_apply hu,
    Distribution.ofFun_apply hflux]
  change -(∫ p : E2, (((∂_{EuclideanSpace.single (1 : Fin 2) (1 : ℝ)} τ) p : ℝ) : ℂ) * u p) +
      -(∫ p : E2, (((∂_{EuclideanSpace.single (0 : Fin 2) (1 : ℝ)} τ) p : ℝ) : ℂ) * flux p) =
    0 ↔ _
  have hsum :
      (-(∫ p : E2, (((∂_{EuclideanSpace.single (1 : Fin 2) (1 : ℝ)} τ) p : ℝ) : ℂ) * u p) +
        -(∫ p : E2, (((∂_{EuclideanSpace.single (0 : Fin 2) (1 : ℝ)} τ) p : ℝ) : ℂ) * flux p)) =
      -(∫ p : E2, (((∂_{EuclideanSpace.single (1 : Fin 2) (1 : ℝ)} τ) p : ℝ) : ℂ) * u p +
        (((∂_{EuclideanSpace.single (0 : Fin 2) (1 : ℝ)} τ) p : ℝ) : ℂ) * flux p) := by
    rw [integral_add h1 h2]; ring
  rw [hsum, neg_eq_zero]

/-- **`Remark 13.2` (`main.tex:2037-2039`)**: the shock wave
$u(x, t) = 2v H(x - vt)$ is a weak integral solution of Hopf's equation on
$\mathbb{R}^2_+ = (0, \infty) \times (0, \infty)$. -/
theorem hopfShockWave_isWeakConservationLawSolution {v : ℝ} (hv : 0 < v) :
    IsWeakConservationLawSolution (stripDomain ⊤) (hopfShockWave v)
      (fun p ↦ (1 / 2 : ℂ) * (hopfShockWave v p) ^ 2) :=
  (distributional_conservation_iff_weak_integral
    (hopfShockWave_locallyIntegrableOn v (stripDomain ⊤))
    (hopfShockWave_flux_locallyIntegrableOn v (stripDomain ⊤))).mp
    (hopfShockWave_distributional_solution hv)

end Papers.arxiv_0809_4322
