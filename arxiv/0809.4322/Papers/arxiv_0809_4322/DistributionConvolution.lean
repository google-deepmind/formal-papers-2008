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

public import Papers.arxiv_0809_4322.Distributions
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Basic.Real.Basic

/-!
# Smoothness and Derivative Commutation for Distribution Convolution

Formalization of `Theorem T: F*phi in E` and distributional derivative commutation for
convolution in Section 11 ("Schwartz Distributions") of Guy Berger, "Non-Standard Analysis,
Multiplication of Schwartz Distributions and Delta-Like Solution of Hopf's Equation"
(`arXiv:0809.4322v2`). We prove directional differentiability
$\partial_h(F \ast \tau) = F \ast \partial_h \tau$, $C^\infty$-smoothness
$F \ast \tau \in \mathcal{E}(\mathbb{R}^d)$, multi-index derivative commutation
$\partial^\alpha(F \ast \tau) = F \ast \partial^\alpha \tau = (\partial^\alpha F) \ast \tau$,
and compatibility with the embedding of locally integrable functions.

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_0809_4322

open Complex Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions Topology

/-! ## Smoothness and Derivative Commutation (`Theorem T: F*phi in E`) -/

/-- Iterated Fréchet derivative of a directional derivative $\partial_h \tau$ on
$\mathcal{D}(\mathbb{R}^d)$. -/
theorem iteratedFDeriv_lineDerivOp_testFunction {d : ℕ}
    (h : EuclideanSpace ℝ (Fin d)) (τ : TestSpace d) (m : ℕ)
    (u : EuclideanSpace ℝ (Fin d)) :
    iteratedFDeriv ℝ m (LineDeriv.lineDerivOp h τ : EuclideanSpace ℝ (Fin d) → ℂ) u =
      fderiv ℝ (iteratedFDeriv ℝ m (τ : EuclideanSpace ℝ (Fin d) → ℂ)) u h := by
  induction m generalizing u with
  | zero =>
    let e0 := (continuousMultilinearCurryFin0 ℝ (EuclideanSpace ℝ (Fin d))
      ℂ).symm.toLinearIsometry.toContinuousLinearMap
    have hcomp : iteratedFDeriv ℝ 0 (τ : EuclideanSpace ℝ (Fin d) → ℂ) =
        e0 ∘ (τ : EuclideanSpace ℝ (Fin d) → ℂ) := by
      ext z w; simp [e0, iteratedFDeriv_zero_apply]
    rw [hcomp, (e0.hasFDerivAt.comp u (τ.contDiff.differentiable (by simp) u).hasFDerivAt).fderiv,
      ContinuousLinearMap.comp_apply]
    ext w
    simp [iteratedFDeriv_zero_apply, e0,
      (τ.contDiff.differentiable (by simp) u).lineDeriv_eq_fderiv]
  | succ m ih =>
    let eL := (continuousMultilinearCurryLeftEquiv ℝ
      (fun _ : Fin (m + 1) ↦ EuclideanSpace ℝ (Fin d))
      ℂ).symm.toLinearIsometry.toContinuousLinearMap
    let Φ := iteratedFDeriv ℝ m (τ : EuclideanSpace ℝ (Fin d) → ℂ)
    have hΦ : ContDiff ℝ ∞ Φ := τ.contDiff.iteratedFDeriv_right (by simp)
    have hΦ2 : ContDiff ℝ 2 Φ := hΦ.of_le (by simp)
    have hdΦ : DifferentiableAt ℝ (fderiv ℝ Φ) u :=
      (hΦ2.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero u
    have hlhs : iteratedFDeriv ℝ (m + 1)
        (LineDeriv.lineDerivOp h τ : EuclideanSpace ℝ (Fin d) → ℂ) u =
        eL (fderiv ℝ (fun z ↦ fderiv ℝ Φ z h) u) := by
      rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, funext ih]; rfl
    have hrhs : fderiv ℝ (iteratedFDeriv ℝ (m + 1) (τ : EuclideanSpace ℝ (Fin d) → ℂ)) u h =
        eL (fderiv ℝ (fderiv ℝ Φ) u h) := by
      have hcomp : iteratedFDeriv ℝ (m + 1) (τ : EuclideanSpace ℝ (Fin d) → ℂ) =
          eL ∘ fderiv ℝ Φ := by
        ext z v; rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply]; rfl
      rw [hcomp, (eL.hasFDerivAt.comp u hdΦ.hasFDerivAt).fderiv]
      rfl
    rw [hlhs, hrhs]; congr 1; ext v₀ w
    have hclm_fn : (fun z ↦ fderiv ℝ Φ z h) =
        ⇑(ContinuousLinearMap.apply ℝ _ h) ∘ fderiv ℝ Φ := rfl
    rw [hclm_fn, ((ContinuousLinearMap.apply ℝ _ h).hasFDerivAt.comp u hdΦ.hasFDerivAt).fderiv,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
    exact congrArg (fun M ↦ M w) (((hΦ2.contDiffAt (x := u)).isSymmSndFDerivAt (by simp)).eq v₀ h)

private lemma tendsto_slope_shiftReflectTest {d : ℕ} (τ : TestSpace d)
    (x h : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun s : ℝ ↦ s⁻¹ • (shiftReflectTest (x + s • h) τ - shiftReflectTest x τ))
      (𝓝[≠] 0) (𝓝 (shiftReflectTest x (LineDeriv.lineDerivOp h τ))) := by
  obtain ⟨R, _, hR⟩ := exists_radius_tsupport_subset_closedBall τ
  let K : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall 0 (‖x‖ + ‖h‖ + R)
  have hK : IsCompact K := isCompact_closedBall 0 (‖x‖ + ‖h‖ + R)
  let ι := {s : ℝ // s ≠ 0 ∧ |s| ≤ 1}
  have hl : (comap (Subtype.val : ι → ℝ) (𝓝[≠] 0)).NeBot := by
    rw [comap_neBot_iff]
    intro U hU
    obtain ⟨V, hV_open, h0V, hVU⟩ := mem_nhdsWithin.mp hU
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hV_open 0 h0V
    let s₀ : ℝ := min (δ / 2) (1 / 2)
    have hs₀_pos : 0 < s₀ := lt_min (half_pos hδ) (by norm_num)
    have hs₀_abs : |s₀| ≤ 1 := by
      rw [abs_of_pos hs₀_pos]; exact (min_le_right _ _).trans (by norm_num)
    have hs₀_mem : s₀ ∈ V \ {0} := by
      refine ⟨hball ?_, hs₀_pos.ne'⟩
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hs₀_pos]
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
    exact ⟨⟨s₀, hs₀_pos.ne', hs₀_abs⟩, hVU hs₀_mem⟩
  let φ : ι → TestSpace d := fun i ↦
    i.1⁻¹ • (shiftReflectTest (x + i.1 • h) τ - shiftReflectTest x τ)
  have hφK : ∀ i : ι, tsupport (φ i) ⊆ K := by
    intro i
    have h1 : tsupport (shiftReflectTest (x + i.1 • h) τ : EuclideanSpace ℝ (Fin d) → ℂ) ⊆ K := by
      refine tsupport_shiftReflectTest_subset_closedBall τ hR ?_
      calc
        ‖x + i.1 • h‖ ≤ ‖x‖ + ‖i.1 • h‖ := norm_add_le _ _
        _ = ‖x‖ + |i.1| * ‖h‖ := by rw [norm_smul, Real.norm_eq_abs]
        _ ≤ ‖x‖ + 1 * ‖h‖ := by gcongr; exact i.2.2
        _ = ‖x‖ + ‖h‖ := by rw [one_mul]
    have hdiff : tsupport ((shiftReflectTest (x + i.1 • h) τ - shiftReflectTest x τ :
        TestSpace d) : EuclideanSpace ℝ (Fin d) → ℂ) ⊆ K :=
      (tsupport_sub _ _).trans (Set.union_subset h1
        (tsupport_shiftReflectTest_subset_closedBall τ hR (by linarith [norm_nonneg h])))
    change tsupport
      (fun t ↦ i.1⁻¹ • (shiftReflectTest (x + i.1 • h) τ - shiftReflectTest x τ) t) ⊆ K
    exact (tsupport_smul_subset_right _ _).trans hdiff
  have hunif : ∀ m : ℕ, (m : ℕ∞) ≤ ⊤ →
      TendstoUniformly (fun i : ι ↦ iteratedFDeriv ℝ m (φ i))
        (iteratedFDeriv ℝ m (shiftReflectTest x (LineDeriv.lineDerivOp h τ)))
        (comap Subtype.val (𝓝[≠] 0)) := by
    intro m _
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    let D := iteratedFDeriv ℝ m (τ : EuclideanSpace ℝ (Fin d) → ℂ)
    let D' := iteratedFDeriv ℝ m (LineDeriv.lineDerivOp h τ : EuclideanSpace ℝ (Fin d) → ℂ)
    have hD_smooth : ContDiff ℝ ∞ D := τ.contDiff.iteratedFDeriv_right (by simp)
    have hD'_unif : UniformContinuous D' :=
      ((LineDeriv.lineDerivOp h τ).hasCompactSupport.iteratedFDeriv
        m).uniformContinuous_of_continuous
        ((LineDeriv.lineDerivOp h τ).contDiff.continuous_iteratedFDeriv (mod_cast le_top))
    let C : ℝ := ‖reflectMultilinearMap d m‖ + 1
    have hC_pos : 0 < C := by positivity
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.mp hD'_unif
      ((ε / 2) / C) (div_pos (half_pos hε) hC_pos)
    rw [Filter.eventually_comap, eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
    refine ⟨δ / (‖h‖ + 1), div_pos hδ_pos (by positivity), fun s hs hs_ne i hi t ↦ ?_⟩
    subst hi
    have hsub_deriv : iteratedFDeriv ℝ m (φ i) t =
        reflectMultilinearMap d m (i.1⁻¹ • (D (x + i.1 • h - t) - D (x - t))) := by
      let g_diff : EuclideanSpace ℝ (Fin d) → ℂ :=
        (shiftReflectTest (x + i.1 • h) τ : EuclideanSpace ℝ (Fin d) → ℂ) -
          (shiftReflectTest x τ : EuclideanSpace ℝ (Fin d) → ℂ)
      have hfn : (φ i : EuclideanSpace ℝ (Fin d) → ℂ) = i.1⁻¹ • g_diff := rfl
      have hg_diff_cd : ContDiff ℝ ∞ g_diff :=
        (shiftReflectTest (x + i.1 • h) τ).contDiff.sub (shiftReflectTest x τ).contDiff
      rw [hfn, iteratedFDeriv_const_smul_apply (hg_diff_cd.contDiffAt.of_le (mod_cast le_top))]
      dsimp only [g_diff]
      rw [iteratedFDeriv_sub_apply
          ((shiftReflectTest (x + i.1 • h) τ).contDiff.contDiffAt.of_le (mod_cast le_top))
          ((shiftReflectTest x τ).contDiff.contDiffAt.of_le (mod_cast le_top)),
        iteratedFDeriv_shiftReflectTest, iteratedFDeriv_shiftReflectTest, ← map_sub, ← map_smul]
    rw [hsub_deriv, iteratedFDeriv_shiftReflectTest, dist_eq_norm, ← map_sub]
    have hftc : D (x + i.1 • h - t) - D (x - t) =
        ∫ θ in (0 : ℝ)..1, (i.1 • D' (x - t + (θ * i.1) • h)) := by
      have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun u : ℝ ↦ D (x - t + (u * i.1) • h))
            (i.1 • D' (x - t + (θ * i.1) • h)) θ := by
        intro θ _
        have hd_D := (hD_smooth.differentiable (by simp) (x - t + (θ * i.1) • h)).hasFDerivAt
        have hd_in : HasDerivAt (fun u : ℝ ↦ x - t + (u * i.1) • h) (i.1 • h) θ := by
          simpa [mul_comm, mul_smul] using
            ((hasDerivAt_id θ).mul_const i.1).smul_const h |>.const_add (x - t)
        have hcomp := hd_D.comp_hasDerivAt θ hd_in
        have hval : fderiv ℝ D (x - t + (θ * i.1) • h) (i.1 • h) =
            i.1 • D' (x - t + (θ * i.1) • h) := by
          rw [map_smul, ← iteratedFDeriv_lineDerivOp_testFunction]
        rwa [hval] at hcomp
      have hres := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (Continuous.intervalIntegrable (by fun_prop) 0 1)
      simp only [one_mul, zero_mul, zero_smul, add_zero] at hres
      have hcomm_add : x - t + i.1 • h = x + i.1 • h - t := by abel
      rw [hcomm_add] at hres; exact hres.symm
    have havg : i.1⁻¹ • (D (x + i.1 • h - t) - D (x - t)) - D' (x - t) =
        ∫ θ in (0 : ℝ)..1, (D' (x - t + (θ * i.1) • h) - D' (x - t)) := by
      rw [hftc, intervalIntegral.integral_smul, smul_smul, inv_mul_cancel₀ i.2.1, one_smul,
        intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) 0 1)
          intervalIntegrable_const,
        intervalIntegral.integral_const, sub_zero, one_smul]
    have hsub_rev :
        iteratedFDeriv ℝ m (LineDeriv.lineDerivOp h τ : EuclideanSpace ℝ (Fin d) → ℂ) (x - t) -
          i.1⁻¹ • (D (x + i.1 • h - t) - D (x - t)) =
        -(i.1⁻¹ • (D (x + i.1 • h - t) - D (x - t)) - D' (x - t)) := by
      dsimp [D']; abel
    rw [hsub_rev, map_neg, norm_neg, havg]
    have hnorm_int :
        ‖∫ θ in (0 : ℝ)..1, (D' (x - t + (θ * i.1) • h) - D' (x - t))‖ ≤ (ε / 2) / C := by
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := (ε / 2) / C)
        fun θ hθ ↦ ?_).trans (by norm_num)
      rw [Set.uIoc_of_le zero_le_one] at hθ
      have hdist_pt : dist (x - t + (θ * i.1) • h) (x - t) < δ := by
        by_cases hh : ‖h‖ = 0
        · have hh0 : h = 0 := norm_eq_zero.mp hh
          simpa [hh0] using hδ_pos
        · rw [dist_self_add_left, norm_smul, Real.norm_eq_abs, abs_mul]
          rw [Real.dist_eq, sub_zero] at hs
          calc
            |θ| * |i.1| * ‖h‖ ≤ 1 * |i.1| * ‖h‖ := by
                  gcongr; rw [abs_of_pos hθ.1]; exact hθ.2
            _ = |i.1| * ‖h‖ := by rw [one_mul]
            _ < (δ / (‖h‖ + 1)) * ‖h‖ :=
                  mul_lt_mul_of_pos_right hs (norm_pos_iff.mpr (norm_ne_zero_iff.mp hh))
            _ ≤ δ := by rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith [hδ_pos]
      have hd := hδ hdist_pt; rw [dist_eq_norm] at hd; exact hd.le
    calc
      ‖reflectMultilinearMap d m
          (∫ θ in (0 : ℝ)..1, (D' (x - t + (θ * i.1) • h) - D' (x - t)))‖
        ≤ ‖reflectMultilinearMap d m‖ *
            ‖∫ θ in (0 : ℝ)..1, (D' (x - t + (θ * i.1) • h) - D' (x - t))‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ C * ((ε / 2) / C) := mul_le_mul (by linarith) hnorm_int (norm_nonneg _) hC_pos.le
      _ = ε / 2 := mul_div_cancel₀ (ε / 2) hC_pos.ne'
      _ < ε := half_lt_self hε
  have hlim_sub :=
    TestFunction.tendsto_of_tendstoUniformly_iteratedFDeriv hK (Set.subset_univ _) hφK hunif
  rw [Filter.tendsto_iff_forall_eventually_mem]
  intro U hU
  obtain ⟨V, hV_open, h0V, hVU⟩ := mem_nhdsWithin.mp (Filter.eventually_comap.mp (hlim_sub hU))
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hV_open 0 h0V
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  refine ⟨min δ 1, lt_min hδ_pos zero_lt_one, fun s hs hs_ne ↦ ?_⟩
  have hs1 : |s| ≤ 1 := by
    rw [Real.dist_eq, sub_zero] at hs; exact (lt_of_lt_of_le hs (min_le_right _ _)).le
  exact hVU ⟨hball (lt_of_lt_of_le hs (min_le_left _ _)), hs_ne⟩ ⟨s, hs_ne, hs1⟩ rfl

/-- Directional derivative of $F \ast \tau$ along any vector $h \in \mathbb{R}^d$ exists
everywhere and equals $(F \ast \partial_h \tau)(x)$. -/
theorem hasLineDerivAt_distConvTest {d : ℕ} (F : DistSpace d) (τ : TestSpace d)
    (x h : EuclideanSpace ℝ (Fin d)) :
    HasLineDerivAt ℝ (distConvTest F τ) (distConvTest F (LineDeriv.lineDerivOp h τ) x) x h := by
  rw [hasLineDerivAt_iff_tendsto_slope_zero]
  refine ((F.complexPairing.continuous.tendsto
    (shiftReflectTest x (LineDeriv.lineDerivOp h τ))).comp
    (tendsto_slope_shiftReflectTest τ x h)).congr fun s ↦ ?_
  change (F.complexPairing.restrictScalars ℝ)
      (s⁻¹ • (shiftReflectTest (x + s • h) τ - shiftReflectTest x τ)) =
    s⁻¹ • (F.complexPairing (shiftReflectTest (x + s • h) τ) -
      F.complexPairing (shiftReflectTest x τ))
  rw [map_smul, map_sub]; rfl

private lemma hasFDerivAt_of_continuous_partialLineDeriv {d : ℕ}
    {g : EuclideanSpace ℝ (Fin d) → ℂ} {dg : Fin d → EuclideanSpace ℝ (Fin d) → ℂ}
    (hdg : ∀ (j : Fin d) (x : EuclideanSpace ℝ (Fin d)),
      HasLineDerivAt ℝ g (dg j x) x (EuclideanSpace.single j (1 : ℝ)))
    (hcont : ∀ j : Fin d, Continuous (dg j)) (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt g
      (∑ j : Fin d, (EuclideanSpace.proj (𝕜 := ℝ) j).smulRight (dg j x)) x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  have hev_j : ∀ j : Fin d, ∀ᶠ h : EuclideanSpace ℝ (Fin d) in 𝓝 0,
      ∀ y : EuclideanSpace ℝ (Fin d), ‖y - x‖ ≤ ‖h‖ →
        ‖dg j y - dg j x‖ ≤ c / ((d : ℝ) + 1) := by
    intro j
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp (hcont j).continuousAt
      (c / ((d : ℝ) + 1)) (div_pos hc (by positivity))
    rw [Metric.eventually_nhds_iff]
    refine ⟨δ, hδ_pos, fun h hh y hy ↦ ?_⟩
    rw [dist_zero_right] at hh
    have hd := hδ (by rw [dist_eq_norm]; exact hy.trans_lt hh)
    rw [dist_eq_norm] at hd; exact hd.le
  rw [← Filter.eventually_all] at hev_j
  filter_upwards [hev_j] with h hh
  let prefixVec : ℕ → EuclideanSpace ℝ (Fin d) := fun k ↦
    ∑ j : Fin d, if (j : ℕ) < k then h j • EuclideanSpace.single j (1 : ℝ) else 0
  have hprefix_zero : prefixVec 0 = 0 := by simp [prefixVec]
  have hprefix_d : prefixVec d = h := by
    have hsum : prefixVec d = ∑ j : Fin d, h j • EuclideanSpace.single j (1 : ℝ) :=
      Finset.sum_congr rfl fun j _ ↦ by simp [j.isLt]
    rw [hsum]; ext i
    have hsum_i : ∀ s : Finset (Fin d),
        (∑ b ∈ s, h b • EuclideanSpace.single b (1 : ℝ)).ofLp i =
          if i ∈ s then h.ofLp i else 0 := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert b s hb ihs =>
        rw [Finset.sum_insert hb, PiLp.add_apply, ihs]
        by_cases hib : i = b
        · subst hib; simp [hb, EuclideanSpace.single]
        · simp [hib, EuclideanSpace.single]
    simpa using hsum_i Finset.univ
  have hprefix_step : ∀ (j : Fin d),
      prefixVec (j + 1) = prefixVec j + h j • EuclideanSpace.single j (1 : ℝ) := by
    intro j; dsimp only [prefixVec]
    have hsingle : h j • EuclideanSpace.single j (1 : ℝ) =
        ∑ i : Fin d, if i = j then h j • EuclideanSpace.single j (1 : ℝ) else 0 := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro b _ hbj; simp [hbj]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    rw [hsingle, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hij : i = j
    · subst hij; simp
    · have hne : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hij (Fin.ext h)
      have hiff : (i : ℕ) < (j : ℕ) + 1 ↔ (i : ℕ) < (j : ℕ) := by omega
      simp [hij, hiff]
  have hstep_bound : ∀ j : Fin d,
      ‖g (x + prefixVec (j + 1)) - g (x + prefixVec j) - h j • dg j x‖ ≤
        (c / ((d : ℝ) + 1)) * ‖h‖ := by
    intro j
    by_cases hhj : h j = 0
    · rw [hprefix_step, hhj]
      simp only [zero_smul, add_zero, sub_self, norm_zero]
      positivity
    · have hline_deriv : ∀ t : ℝ,
          HasDerivAt (fun t : ℝ ↦ g (x + prefixVec j + t • EuclideanSpace.single j (1 : ℝ)))
            (dg j (x + prefixVec j + t • EuclideanSpace.single j (1 : ℝ))) t := by
        intro t
        have hd : HasDerivAt
            (fun s : ℝ ↦ g (x + prefixVec j + t • EuclideanSpace.single j (1 : ℝ) +
              s • EuclideanSpace.single j (1 : ℝ)))
            (dg j (x + prefixVec j + t • EuclideanSpace.single j (1 : ℝ))) 0 :=
          hdg j (x + prefixVec j + t • EuclideanSpace.single j (1 : ℝ))
        have hsub : HasDerivAt (fun u : ℝ ↦ u - t) 1 t := by
          simpa using (hasDerivAt_id t).sub_const t
        have hd0 : HasDerivAt
            (fun s : ℝ ↦ g (x + prefixVec j + t • EuclideanSpace.single j (1 : ℝ) +
              s • EuclideanSpace.single j (1 : ℝ)))
            (dg j (x + prefixVec j + t • EuclideanSpace.single j (1 : ℝ))) (t - t) := by
          rw [sub_self]; exact hd
        have hshift : (fun u : ℝ ↦ g (x + prefixVec j + u • EuclideanSpace.single j (1 : ℝ))) =
            (fun s : ℝ ↦ g (x + prefixVec j + t • EuclideanSpace.single j (1 : ℝ) +
              s • EuclideanSpace.single j (1 : ℝ))) ∘ (fun u : ℝ ↦ u - t) := by
          ext u; simp only [Function.comp_apply, sub_smul]; congr 1; abel
        simpa [hshift] using
          hd0.hasFDerivAt.comp_hasDerivAt (f := fun u : ℝ ↦ u - t) t hsub
      let err := g (x + prefixVec (j + 1)) - g (x + prefixVec j) - h j • dg j x
      let L : ℂ →L[ℝ] ℝ := innerSL ℝ err
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope
        (fun t : ℝ ↦ L (g (x + prefixVec j + t • EuclideanSpace.single j (1 : ℝ))))
        (fun t : ℝ ↦ L (dg j (x + prefixVec j + t • EuclideanSpace.single j (1 : ℝ))))
        (min_lt_max.mpr (Ne.symm hhj))
        (fun t _ ↦
          (L.hasFDerivAt.comp_hasDerivAt t (hline_deriv t)).continuousAt.continuousWithinAt)
        (fun t _ ↦ L.hasFDerivAt.comp_hasDerivAt t (hline_deriv t))
      have hξ_abs : |ξ| ≤ |h j| := by
        rcases le_total 0 (h j) with h0 | h0
        · rw [min_eq_left h0, max_eq_right h0] at hξ
          rw [abs_of_pos hξ.1, abs_of_nonneg h0]; exact hξ.2.le
        · rw [min_eq_right h0, max_eq_left h0] at hξ
          rw [abs_of_neg hξ.2, abs_of_nonpos h0]; linarith [hξ.1]
      have hξ_seg : ‖(x + prefixVec j + ξ • EuclideanSpace.single j (1 : ℝ)) - x‖ ≤ ‖h‖ := by
        have hsimp : (x + prefixVec j + ξ • EuclideanSpace.single j (1 : ℝ)) - x =
            prefixVec j + ξ • EuclideanSpace.single j (1 : ℝ) := by abel
        rw [hsimp]
        have hsq : ‖prefixVec j + ξ • EuclideanSpace.single j (1 : ℝ)‖ ^ 2 ≤ ‖h‖ ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hcoord_p : (prefixVec j).ofLp i = if (i : ℕ) < j then h.ofLp i else 0 := by
            have hsum_i : ∀ s : Finset (Fin d),
                (∑ b ∈ s, if (b : ℕ) < j then h b • EuclideanSpace.single b (1 : ℝ) else 0) i =
                  if i ∈ s ∧ (i : ℕ) < j then h i else 0 := by
              intro s
              induction s using Finset.induction_on with
              | empty => simp
              | @insert b s hb ihs =>
                rw [Finset.sum_insert hb, PiLp.add_apply, ihs]
                by_cases hib : i = b
                · subst hib; by_cases hij : (i : ℕ) < j <;> simp [hb, hij, EuclideanSpace.single]
                · split_ifs <;> simp_all [EuclideanSpace.single]
            have hres := hsum_i Finset.univ
            simpa only [Finset.mem_univ, true_and] using hres
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
            EuclideanSpace.single, PiLp.single_apply, hcoord_p]
          by_cases hij : i = j
          · subst hij; simp [sq_le_sq.mpr hξ_abs]
          · simp only [hij, ↓reduceIte, mul_zero, add_zero]
            split_ifs
            · exact le_rfl
            · rw [norm_zero, zero_pow two_ne_zero]; exact sq_nonneg ‖h.ofLp i‖
        nlinarith [norm_nonneg (prefixVec j + ξ • EuclideanSpace.single j (1 : ℝ)), norm_nonneg h]
      have herr_sq : ‖err‖ ^ 2 = L err := by
        simp only [L, innerSL_apply_apply]
        exact (real_inner_self_eq_norm_sq err).symm
      have hL_diff : L err =
          h j * L (dg j (x + prefixVec j + ξ • EuclideanSpace.single j (1 : ℝ)) - dg j x) := by
        have h0 : x + prefixVec j + (0 : ℝ) • EuclideanSpace.single j (1 : ℝ) =
            x + prefixVec j := by simp
        have h1 : x + prefixVec j + h j • EuclideanSpace.single j (1 : ℝ) =
            x + prefixVec (j + 1) := by rw [hprefix_step]; abel
        have hslope_mm :
            (L (g (x + prefixVec j + max 0 (h j) • EuclideanSpace.single j (1 : ℝ))) -
              L (g (x + prefixVec j + min 0 (h j) • EuclideanSpace.single j (1 : ℝ)))) /
              (max 0 (h j) - min 0 (h j)) =
            (L (g (x + prefixVec (j + 1))) - L (g (x + prefixVec j))) / h j := by
          rw [← h1, ← h0]
          rcases le_total 0 (h j) with h0' | h0'
          · simp [min_eq_left h0', max_eq_right h0']
          · simp only [min_eq_right h0', max_eq_left h0', zero_sub, zero_smul, add_zero]
            rw [← neg_sub (L _), neg_div_neg_eq]
        rw [hslope_mm, eq_div_iff hhj] at hslope
        simp only [err, map_sub, map_smul, smul_eq_mul, ← hslope]; ring
      have hL_bound :
          ‖L (dg j (x + prefixVec j + ξ • EuclideanSpace.single j (1 : ℝ)) - dg j x)‖ ≤
          ‖err‖ * (c / ((d : ℝ) + 1)) := by
        calc
          ‖L (dg j (x + prefixVec j + ξ • EuclideanSpace.single j (1 : ℝ)) - dg j x)‖
            ≤ ‖L‖ * ‖dg j (x + prefixVec j + ξ • EuclideanSpace.single j (1 : ℝ)) - dg j x‖ :=
              L.le_opNorm _
          _ ≤ ‖err‖ * (c / ((d : ℝ) + 1)) := by
              rw [innerSL_apply_norm]
              exact mul_le_mul_of_nonneg_left (hh j _ hξ_seg) (norm_nonneg _)
      have hhj_le : |h j| ≤ ‖h‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le h j
      by_cases herr0 : ‖err‖ = 0
      · rw [herr0]; positivity
      · have herr_pos : 0 < ‖err‖ := norm_pos_iff.mpr (norm_ne_zero_iff.mp herr0)
        have hsq_le : ‖err‖ ^ 2 ≤ ‖err‖ * ((c / ((d : ℝ) + 1)) * ‖h‖) := by
          rw [herr_sq, hL_diff]
          calc
            h j * L (dg j (x + prefixVec j + ξ • EuclideanSpace.single j (1 : ℝ)) - dg j x)
              ≤ |h j * L (dg j (x + prefixVec j + ξ • EuclideanSpace.single j (1 : ℝ)) - dg j x)| :=
                  le_abs_self _
            _ = |h j| *
                  ‖L (dg j (x + prefixVec j + ξ • EuclideanSpace.single j (1 : ℝ)) - dg j x)‖ := by
                  rw [abs_mul, Real.norm_eq_abs]
            _ ≤ ‖h‖ * (‖err‖ * (c / ((d : ℝ) + 1))) :=
                  mul_le_mul hhj_le hL_bound (norm_nonneg _) (norm_nonneg _)
            _ = ‖err‖ * ((c / ((d : ℝ) + 1)) * ‖h‖) := by ring
        nlinarith
  have htele : g (x + h) - g x -
      (∑ j : Fin d, (EuclideanSpace.proj (𝕜 := ℝ) j).smulRight (dg j x)) h =
      ∑ j : Fin d, (g (x + prefixVec (j + 1)) - g (x + prefixVec j) - h j • dg j x) := by
    have hsum_tele : ∀ (m : ℕ) (f : ℕ → ℂ),
        ∑ j : Fin m, (f ((j : ℕ) + 1) - f j) = f m - f 0 := by
      intro m
      induction m with
      | zero => intro f; simp
      | succ m ih =>
        intro f
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last]
        rw [ih f]
        ring
    have h1 := hsum_tele d (fun k ↦ g (x + prefixVec k))
    simp only [Finset.sum_sub_distrib, h1, hprefix_d, hprefix_zero, add_zero,
      sum_apply, ContinuousLinearMap.smulRight_apply]
    rfl
  rw [htele]
  calc
    ‖∑ j : Fin d, (g (x + prefixVec (j + 1)) - g (x + prefixVec j) - h j • dg j x)‖
      ≤ ∑ j : Fin d, ‖g (x + prefixVec (j + 1)) - g (x + prefixVec j) - h j • dg j x‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _j : Fin d, ((c / ((d : ℝ) + 1)) * ‖h‖) :=
        Finset.sum_le_sum fun j _ ↦ hstep_bound j
    _ = (d : ℝ) * ((c / ((d : ℝ) + 1)) * ‖h‖) := by simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ c * ‖h‖ := by
        have hfrac : (d : ℝ) * (c / ((d : ℝ) + 1)) ≤ c := by
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]
          nlinarith [Nat.cast_nonneg (α := ℝ) d]
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hfrac (norm_nonneg h)

/-- `Theorem T: F*phi in E` (smoothness): for every $F \in \mathcal{D}'(\mathbb{R}^d)$ and
$\tau \in \mathcal{D}(\mathbb{R}^d)$, the convolution $F \ast \tau$ belongs to
$\mathcal{E}(\mathbb{R}^d) = C^\infty(\mathbb{R}^d, \mathbb{C})$. -/
theorem distConvTest_contDiff {d : ℕ} (F : DistSpace d) (τ : TestSpace d) :
    ContDiff ℝ ∞ (distConvTest F τ) := by
  have hnat : ∀ (n : ℕ) (ψ : TestSpace d), ContDiff ℝ n (distConvTest F ψ) := by
    intro n
    induction n with
    | zero => intro ψ; exact contDiff_zero.mpr (distConvTest_continuous F ψ)
    | succ n ih =>
      intro ψ
      push_cast
      rw [contDiff_succ_iff_fderiv]
      have hfderiv : ∀ x : EuclideanSpace ℝ (Fin d),
          HasFDerivAt (distConvTest F ψ)
            (∑ j : Fin d, (EuclideanSpace.proj (𝕜 := ℝ) j).smulRight
              (distConvTest F (LineDeriv.lineDerivOp (EuclideanSpace.single j (1 : ℝ)) ψ) x)) x :=
        fun x ↦ hasFDerivAt_of_continuous_partialLineDeriv
          (fun j y ↦ hasLineDerivAt_distConvTest F ψ y (EuclideanSpace.single j (1 : ℝ)))
          (fun j ↦ distConvTest_continuous F
            (LineDeriv.lineDerivOp (EuclideanSpace.single j (1 : ℝ)) ψ)) x
      refine ⟨fun x ↦ (hfderiv x).differentiableAt, fun h ↦ absurd h (by simp), ?_⟩
      have heq : fderiv ℝ (distConvTest F ψ) =
          fun x ↦ ∑ j : Fin d, (EuclideanSpace.proj (𝕜 := ℝ) j).smulRight
            (distConvTest F (LineDeriv.lineDerivOp (EuclideanSpace.single j (1 : ℝ)) ψ) x) :=
        funext fun x ↦ (hfderiv x).fderiv
      rw [heq]
      have hsum_cd : ∀ s : Finset (Fin d),
          ContDiff ℝ n (fun x ↦ ∑ j ∈ s, (EuclideanSpace.proj (𝕜 := ℝ) j).smulRight
            (distConvTest F (LineDeriv.lineDerivOp (EuclideanSpace.single j (1 : ℝ)) ψ) x)) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simpa using contDiff_const
        | @insert j s hj ihs =>
          simp_rw [Finset.sum_insert hj]
          exact (((ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin d)) ℂ
            (EuclideanSpace.proj (𝕜 := ℝ) j)).contDiff.of_le (mod_cast le_top)).comp (ih _)).add ihs
      exact hsum_cd Finset.univ
  exact contDiff_infty.mpr fun m ↦ hnat m τ

/-- The convolution $F \ast \tau$ packaged as a smooth map in $\mathcal{E}(\mathbb{R}^d)$. -/
@[expose] def distConvSmooth {d : ℕ} (F : DistSpace d) (τ : TestSpace d) :
    SmoothMap (⊤ : Opens (EuclideanSpace ℝ (Fin d))) ℂ :=
  SmoothMap.ofContDiff (distConvTest F τ) (distConvTest_contDiff F τ)

@[simp]
theorem distConvSmooth_apply {d : ℕ} (F : DistSpace d) (τ : TestSpace d)
    (x : (⊤ : Opens (EuclideanSpace ℝ (Fin d)))) :
    distConvSmooth F τ x = distConvTest F τ x.1 :=
  rfl

/-- Multi-index partial derivative $\partial^\alpha f$ on $\mathcal{E}(\mathbb{R}^d)$. -/
@[expose] def partialDerivSmooth {d : ℕ} (α : Fin d → ℕ)
    (f : SmoothMap (⊤ : Opens (EuclideanSpace ℝ (Fin d))) ℂ) :
    SmoothMap (⊤ : Opens (EuclideanSpace ℝ (Fin d))) ℂ :=
  Fin.foldl d (fun g i ↦ (SmoothMap.partialDerivCLM ℂ i)^[α i] g) f

private lemma partialDerivCLM_distConvSmooth {d : ℕ} (j : Fin d) (F : DistSpace d)
    (τ : TestSpace d) :
    SmoothMap.partialDerivCLM ℂ j (distConvSmooth F τ) =
      distConvSmooth F (LineDeriv.lineDerivOp (EuclideanSpace.single j (1 : ℝ)) τ) := by
  ext x
  rw [SmoothMap.partialDerivCLM_apply]
  have heq : (distConvSmooth F τ).extend = distConvTest F τ := by
    ext y; exact (distConvSmooth F τ).extend_apply_of_mem (Set.mem_univ y)
  rw [heq]
  change (fderivWithin ℝ (distConvTest F τ) Set.univ x.1) (EuclideanSpace.single j (1 : ℝ)) = _
  have hd : DifferentiableAt ℝ (distConvTest F τ) x.1 :=
    (distConvTest_contDiff F τ).differentiable (by simp) x.1
  rw [fderivWithin_univ, ← hd.lineDeriv_eq_fderiv,
    (hasLineDerivAt_distConvTest F τ x.1 (EuclideanSpace.single j (1 : ℝ))).lineDeriv,
    distConvSmooth_apply]

/-- `Theorem T: F*phi in E` (derivative commutation):
$\partial^\alpha(F \ast \tau) = F \ast \partial^\alpha \tau$. -/
theorem partialDerivSmooth_distConvSmooth {d : ℕ} (α : Fin d → ℕ) (F : DistSpace d)
    (τ : TestSpace d) :
    partialDerivSmooth α (distConvSmooth F τ) = distConvSmooth F (partialDerivTest α τ) :=
  (foldl_iterate_comm (distConvSmooth F)
    (fun i ↦ LineDeriv.lineDerivOp (EuclideanSpace.single i (1 : ℝ)))
    (fun i g ↦ SmoothMap.partialDerivCLM ℂ i g)
    (fun i τ ↦ (partialDerivCLM_distConvSmooth i F τ).symm)
    d α (fun i ↦ i) τ).symm

private lemma lineDerivOp_smul_test {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) (z : ℂ)
    (ζ : TestSpace d) :
    LineDeriv.lineDerivOp v (z • ζ) = z • LineDeriv.lineDerivOp v ζ := by
  ext t
  change LineDeriv.lineDerivOp v (z • ζ) t = z * LineDeriv.lineDerivOp v ζ t
  rw [TestFunction.lineDerivOp_apply_eq_fderiv, TestFunction.lineDerivOp_apply_eq_fderiv]
  have hd : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin d) ↦
      z • (ζ : EuclideanSpace ℝ (Fin d) → ℂ) u)
      (z • fderiv ℝ (ζ : EuclideanSpace ℝ (Fin d) → ℂ) t) t :=
    (ζ.contDiff.differentiable (by simp) t).hasFDerivAt.const_smul z
  have hfn : ((z • ζ : TestSpace d) : EuclideanSpace ℝ (Fin d) → ℂ) =
      fun u ↦ z • (ζ : EuclideanSpace ℝ (Fin d) → ℂ) u := rfl
  rw [hfn, hd.fderiv]
  simp

private lemma lineDerivOp_shiftReflectTest {d : ℕ} (v x : EuclideanSpace ℝ (Fin d))
    (η : TestSpace d) :
    LineDeriv.lineDerivOp v (shiftReflectTest x η) =
      (-1 : ℂ) • shiftReflectTest x (LineDeriv.lineDerivOp v η) := by
  ext t
  change LineDeriv.lineDerivOp v (shiftReflectTest x η) t =
    (-1 : ℂ) * shiftReflectTest x (LineDeriv.lineDerivOp v η) t
  have hfn : (shiftReflectTest x η : EuclideanSpace ℝ (Fin d) → ℂ) =
      (η : EuclideanSpace ℝ (Fin d) → ℂ) ∘ (fun u ↦ x - u) :=
    funext fun u ↦ shiftReflectTest_apply x η u
  rw [TestFunction.lineDerivOp_apply_eq_fderiv, shiftReflectTest_apply,
    TestFunction.lineDerivOp_apply_eq_fderiv, hfn]
  have hd := ((η.contDiff.differentiable (by simp) (x - t)).hasFDerivAt.comp t
    ((hasFDerivAt_const x t).sub (hasFDerivAt_id t))).fderiv
  simpa [ContinuousLinearMap.comp_neg] using congrArg (fun L ↦ L v) hd

/-- Compatibility of convolution with distributional derivatives:
$(\partial^\alpha F) \ast \tau = F \ast \partial^\alpha \tau$. -/
theorem distConvTest_partialDerivDist {d : ℕ} (α : Fin d → ℕ) (F : DistSpace d)
    (τ : TestSpace d) (x : EuclideanSpace ℝ (Fin d)) :
    distConvTest (partialDerivDist α F) τ x = distConvTest F (partialDerivTest α τ) x := by
  rw [distConvTest_apply, distConvTest_apply, partialDerivDist_complexPairing]
  have hshift : ∀ (m : ℕ) (a : Fin m → ℕ) (idx : Fin m → Fin d) (ψ : TestSpace d),
      Fin.foldl m
        (fun η i ↦ (LineDeriv.lineDerivOp (EuclideanSpace.single (idx i) (1 : ℝ)))^[a i] η)
        (shiftReflectTest x ψ) =
      (-1 : ℂ) ^ (∑ i : Fin m, a i) •
        shiftReflectTest x (Fin.foldl m
          (fun η i ↦
            (LineDeriv.lineDerivOp (EuclideanSpace.single (idx i) (1 : ℝ)))^[a i] η) ψ) := by
    intro m
    induction m with
    | zero => intro _ _ ψ; simp
    | succ m ih =>
      intro a idx ψ
      have hiter : ∀ (k : ℕ) (η : TestSpace d),
          (LineDeriv.lineDerivOp (EuclideanSpace.single (idx 0) (1 : ℝ)))^[k]
            (shiftReflectTest x η) =
          (-1 : ℂ) ^ k • shiftReflectTest x
            ((LineDeriv.lineDerivOp (EuclideanSpace.single (idx 0) (1 : ℝ)))^[k] η) := by
        intro k
        induction k with
        | zero => intro _; simp
        | succ k ihk =>
          intro η
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ihk,
            lineDerivOp_smul_test, lineDerivOp_shiftReflectTest, smul_smul, pow_succ']
          congr 1; ring
      have hfold_smul := foldl_iterate_comm ((-1 : ℂ) ^ a 0 • ·)
        (fun i ↦ LineDeriv.lineDerivOp (EuclideanSpace.single i (1 : ℝ)))
        (fun i ↦ LineDeriv.lineDerivOp (EuclideanSpace.single i (1 : ℝ)))
        (fun i η ↦ (lineDerivOp_smul_test _ _ η).symm)
        m (fun i ↦ a i.succ) (fun i ↦ idx i.succ)
      rw [Fin.foldl_succ, Fin.foldl_succ, Fin.sum_univ_succ, hiter (a 0), ← hfold_smul,
        ih (fun i ↦ a i.succ) (fun i ↦ idx i.succ), smul_smul, ← pow_add]
  have hpd : partialDerivTest α (shiftReflectTest x τ) =
      Fin.foldl d (fun η i ↦ (LineDeriv.lineDerivOp (EuclideanSpace.single i (1 : ℝ)))^[α i] η)
        (shiftReflectTest x τ) := rfl
  rw [multiIndexNorm_apply, hpd, hshift d α (fun i ↦ i) τ, map_smul, smul_eq_mul, ← mul_assoc,
    ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
  rfl

/-- Convolution of a locally integrable function $f \in \mathcal{L}_{\mathrm{loc}}(\mathbb{R}^d)$
with a test function $\tau \in \mathcal{D}(\mathbb{R}^d)$ recovers the integral convolution
$(f \ast \tau)(x) = \int f(t)\tau(x - t)\,dt$. -/
theorem distConvTest_locallyIntegrable {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf : LocallyIntegrable f volume) (τ : TestSpace d) (x : EuclideanSpace ℝ (Fin d)) :
    distConvTest (locallyIntegrableToDist f) τ x = ∫ t, f t * τ (x - t) := by
  rw [distConvTest_apply, locallyIntegrableToDist_apply hf]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  simp [mul_comm]

end Papers.arxiv_0809_4322
