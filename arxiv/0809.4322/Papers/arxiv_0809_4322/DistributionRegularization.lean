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

public import Papers.arxiv_0809_4322.DistributionConvolution
import PaperLib.Analysis.Distribution.Leibniz
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convolution
import Mathlib.Basic.Real.Basic
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Analysis.Distribution.SmulLeft

/-!
# Regularizing Approximation and Folland Convolution Lemma

Formalization of `Lemma 11.2`, `Lemma 11.3`, and
`Theorem 11.2` in Section 11 ("Schwartz Distributions") of Guy Berger,
"Non-Standard Analysis, Multiplication of Schwartz Distributions and Delta-Like Solution of
Hopf's Equation" (`arXiv:0809.4322v1`). We establish derivative commutation for test-function
convolution, uniform convergence $\partial^\alpha(\delta_n \ast \tau) \to \partial^\alpha \tau$
for $\delta_n \in \mathcal{B}_{n+1}$ (along with a sharp 1-dimensional counterexample
`erratum_basicSeq_conv_not_tendsto_raw_tau` showing why $\partial^\alpha \tau$ is required on
the right-hand side), Folland's pairing identity
$(F \ast \varphi)[\psi] = F[\tilde{\varphi} \ast \psi]$, and weak sequential approximation
$T \ast \delta_n \to T$ in $\mathcal{D}'(\mathbb{R}^d)$.

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_0809_4322

open Complex Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff Convolution Distributions Topology

/-! ## Regularizing Approximation (`Lemma 11.2` and Counterexample) -/

/-- Multi-index partial derivatives commute with test-function convolution:
$\partial^\alpha(\varphi \ast \psi) = \varphi \ast \partial^\alpha \psi$. -/
theorem partialDerivTest_testConv {d : ℕ} (α : Fin d → ℕ) (φ ψ : TestSpace d) :
    partialDerivTest α (testConv φ ψ) = testConv φ (partialDerivTest α ψ) := by
  refine (foldl_iterate_comm (testConv φ)
    (fun i ↦ LineDeriv.lineDerivOp (EuclideanSpace.single i (1 : ℝ)))
    (fun i ↦ LineDeriv.lineDerivOp (EuclideanSpace.single i (1 : ℝ)))
    (fun i ζ ↦ ?_) d α (fun i ↦ i) ψ).symm
  ext x
  have h1 : (testConv φ (LineDeriv.lineDerivOp (EuclideanSpace.single i (1 : ℝ)) ζ) :
      EuclideanSpace ℝ (Fin d) → ℂ) =
      distConvTest (locallyIntegrableToDist φ)
        (LineDeriv.lineDerivOp (EuclideanSpace.single i (1 : ℝ)) ζ) :=
    funext (testConv_eq_distConvTest φ _)
  have h2 : (testConv φ ζ : EuclideanSpace ℝ (Fin d) → ℂ) =
      distConvTest (locallyIntegrableToDist φ) ζ :=
    funext (testConv_eq_distConvTest φ ζ)
  rw [TestFunction.lineDerivOp_apply_eq_fderiv, h1, h2,
    ← ((distConvTest_contDiff (locallyIntegrableToDist φ) ζ).differentiable
      (by simp) x).lineDeriv_eq_fderiv,
    (hasLineDerivAt_distConvTest (locallyIntegrableToDist φ) ζ x
      (EuclideanSpace.single i (1 : ℝ))).lineDeriv]

/-- Common support bound in `Lemma L: deltan*tau->tau`: for $\delta_n \in \mathcal{B}_{n+1}$ and
$\tau \in \mathcal{D}(\mathbb{R}^d)$, there exists $R > 0$ such that
$\mathrm{supp}(\delta_n \ast \tau) \subseteq \{x : \|x\| < R\}$ for all $n$. -/
theorem basicSeq_conv_common_ball {d : ℕ} {δ : ℕ → TestSpace d}
    (hδ : ∀ n : ℕ, δ n ∈ basicSet d (n + 1)) (τ : TestSpace d) :
    ∃ R : ℝ, 0 < R ∧ ∀ (n : ℕ) (x : EuclideanSpace ℝ (Fin d)),
      R ≤ ‖x‖ → testConv (δ n) τ x = 0 := by
  obtain ⟨Rτ, hRτ_pos, hRτ⟩ := exists_radius_tsupport_subset_closedBall τ
  refine ⟨Rτ + 2, by linarith, fun n x hx ↦ ?_⟩
  rw [testConv_apply]
  refine MeasureTheory.integral_eq_zero_of_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  dsimp only
  by_cases ht : 1 ≤ ‖t‖
  · have hinv : ((n + 1 : ℕ) : ℝ)⁻¹ ≤ ‖t‖ := by
      have hle1 : ((n + 1 : ℕ) : ℝ)⁻¹ ≤ 1 := by
        rw [inv_le_one_iff₀]; right; exact_mod_cast (show 1 ≤ n + 1 by omega)
      exact hle1.trans ht
    rw [eq_zero_of_mem_basicSet_of_inv_le_norm (Nat.succ_pos n) (hδ n) hinv]
    simp
  · push Not at ht
    have hxt_gt : Rτ < ‖x - t‖ := by
      have htri : ‖x‖ ≤ ‖x - t‖ + ‖t‖ := by
        calc
          ‖x‖ = ‖(x - t) + t‖ := by abel_nf
          _ ≤ ‖x - t‖ + ‖t‖ := norm_add_le _ _
      linarith
    have hnotMem : x - t ∉ tsupport (τ : EuclideanSpace ℝ (Fin d) → ℂ) := by
      intro hmem
      have hle : ‖x - t‖ ≤ Rτ := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hRτ hmem
      linarith
    rw [image_eq_zero_of_notMem_tsupport hnotMem]
    simp

private lemma basicSeq_conv_tendstoUniformly_zero {d : ℕ} {δ : ℕ → TestSpace d}
    (hδ : ∀ n : ℕ, δ n ∈ basicSet d (n + 1)) (ψ : TestSpace d) :
    TendstoUniformly (fun n ↦ (testConv (δ n) ψ : EuclideanSpace ℝ (Fin d) → ℂ))
      (ψ : EuclideanSpace ℝ (Fin d) → ℂ) atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  obtain ⟨η, hη_pos, hη⟩ := Metric.uniformContinuous_iff.mp
    (ψ.hasCompactSupport.uniformContinuous_of_continuous ψ.continuous) (ε / 4) (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hη_pos
  rw [one_div] at hN
  have hN' : ((N + 1 : ℕ) : ℝ)⁻¹ < η := by push_cast at hN ⊢; exact hN
  rw [Filter.eventually_atTop]
  refine ⟨N, fun n hn x ↦ ?_⟩
  have hn_pos : 0 < n + 1 := Nat.succ_pos n
  have hint1 : (∫ t : EuclideanSpace ℝ (Fin d), δ n t) = 1 :=
    integral_eq_one_of_mem_basicSet hn_pos (hδ n)
  have hint_sub : testConv (δ n) ψ x - ψ x =
      ∫ t : EuclideanSpace ℝ (Fin d), δ n t * (ψ (x - t) - ψ x) := by
    have h1 : Integrable (fun t ↦ δ n t * ψ (x - t)) volume :=
      ((δ n).continuous.mul
        (ψ.continuous.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
        (δ n).hasCompactSupport.mul_right
    have h2 : Integrable (fun t ↦ δ n t * ψ x) volume :=
      ((δ n).continuous.mul continuous_const).integrable_of_hasCompactSupport
        (δ n).hasCompactSupport.mul_right
    have hconst : (∫ t : EuclideanSpace ℝ (Fin d), δ n t * ψ x) = ψ x := by
      rw [MeasureTheory.integral_mul_const, hint1, one_mul]
    nth_rw 1 [← hconst]
    rw [testConv_apply, ← MeasureTheory.integral_sub h1 h2]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
    ring
  rw [dist_comm, dist_eq_norm, hint_sub]
  have hpt : ∀ t : EuclideanSpace ℝ (Fin d),
      ‖δ n t * (ψ (x - t) - ψ x)‖ ≤ ‖δ n t‖ * (ε / 4) := by
    intro t
    by_cases ht : ((n + 1 : ℕ) : ℝ)⁻¹ ≤ ‖t‖
    · rw [eq_zero_of_mem_basicSet_of_inv_le_norm hn_pos (hδ n) ht, zero_mul, norm_zero, zero_mul]
    · push Not at ht
      have hinv_le : ((n + 1 : ℕ) : ℝ)⁻¹ ≤ ((N + 1 : ℕ) : ℝ)⁻¹ := by
        rw [inv_le_inv₀ (by positivity) (by positivity)]
        exact_mod_cast Nat.add_le_add_right hn 1
      have hdist : dist (x - t) x < η := by
        rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]
        exact ht.trans (hinv_le.trans_lt hN')
      have hψ := hη hdist; rw [dist_eq_norm] at hψ; rw [norm_mul]
      exact mul_le_mul_of_nonneg_left hψ.le (norm_nonneg _)
  have hint_norm : Integrable (fun t : EuclideanSpace ℝ (Fin d) ↦ ‖δ n t‖ * (ε / 4)) volume :=
    ((δ n).continuous.norm.mul continuous_const).integrable_of_hasCompactSupport
      (δ n).hasCompactSupport.norm.mul_right
  have hl1 : (∫ t : EuclideanSpace ℝ (Fin d), ‖δ n t‖) ≤ 2 := by
    have hlt := integral_norm_lt_of_mem_basicSet hn_pos (hδ n)
    have hinv1 : ((n + 1 : ℕ) : ℝ)⁻¹ ≤ 1 := by
      rw [inv_le_one_iff₀]; right; exact_mod_cast (show 1 ≤ n + 1 by omega)
    linarith
  calc
    ‖∫ t : EuclideanSpace ℝ (Fin d), δ n t * (ψ (x - t) - ψ x)‖
      ≤ ∫ t : EuclideanSpace ℝ (Fin d), ‖δ n t‖ * (ε / 4) :=
        MeasureTheory.norm_integral_le_of_norm_le hint_norm (Filter.Eventually.of_forall hpt)
    _ = (∫ t : EuclideanSpace ℝ (Fin d), ‖δ n t‖) * (ε / 4) :=
        MeasureTheory.integral_mul_const _ _
    _ ≤ 2 * (ε / 4) := mul_le_mul_of_nonneg_right hl1 (by positivity)
    _ < ε := by linarith

/-- Repaired `Lemma 11.2`: for $\delta_n \in \mathcal{B}_{n+1}$,
$\tau \in \mathcal{D}(\mathbb{R}^d)$, and every multi-index $\alpha \in \mathbb{N}_0^d$,
$\partial^\alpha(\delta_n \ast \tau) \to \partial^\alpha \tau$ uniformly on $\mathbb{R}^d$. -/
theorem basicSeq_conv_tendstoUniformly {d : ℕ} {δ : ℕ → TestSpace d}
    (hδ : ∀ n : ℕ, δ n ∈ basicSet d (n + 1)) (τ : TestSpace d) (α : Fin d → ℕ) :
    TendstoUniformly
      (fun n ↦ (partialDerivTest α (testConv (δ n) τ) : EuclideanSpace ℝ (Fin d) → ℂ))
      (partialDerivTest α τ : EuclideanSpace ℝ (Fin d) → ℂ) atTop := by
  simpa only [partialDerivTest_testConv] using
    basicSeq_conv_tendstoUniformly_zero hδ (partialDerivTest α τ)

/-- Counterexample for the literal wording of `Lemma 11.2` (`main.tex:1637`), which wrote
$\partial^\alpha(\delta_n \ast \tau) \to \tau$ uniformly instead of
$\partial^\alpha(\delta_n \ast \tau) \to \partial^\alpha \tau$: in dimension $d = 1$ with
$\alpha = (1)$, a smooth bump $\tau \in \mathcal{D}(\mathbb{R})$ satisfying $\tau(0) = 0$ and
$\tau'(0) = 1$, and $\delta_n \in \mathcal{B}_{n+1}$, $\partial^\alpha(\delta_n \ast \tau)$
converges uniformly to $\partial^\alpha \tau \ne \tau$ and therefore does not converge uniformly
to $\tau$. -/
theorem erratum_basicSeq_conv_not_tendsto_raw_tau :
    ∃ (δ : ℕ → TestSpace 1) (τ : TestSpace 1) (α : Fin 1 → ℕ),
      (∀ n : ℕ, δ n ∈ basicSet 1 (n + 1)) ∧
      ¬ TendstoUniformly
          (fun n ↦ (partialDerivTest α (testConv (δ n) τ) :
            EuclideanSpace ℝ (Fin 1) → ℂ))
          (τ : EuclideanSpace ℝ (Fin 1) → ℂ) atTop := by
  let b : ContDiffBump (0 : EuclideanSpace ℝ (Fin 1)) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let τ : TestSpace 1 :=
    { toFun := fun x ↦ (x 0 : ℂ) * (b x : ℂ)
      contDiff' :=
        (Complex.ofRealCLM.contDiff.comp
          (PiLp.proj (2 : ENNReal) (fun _ : Fin 1 ↦ ℝ) 0).contDiff).mul
          (Complex.ofRealCLM.contDiff.comp b.contDiff)
      hasCompactSupport' := (b.hasCompactSupport.comp_left Complex.ofReal_zero).mul_left
      tsupport_subset' := Set.subset_univ _ }
  let δ : ℕ → TestSpace 1 := fun n ↦ (basicSet_nonempty 1 (n + 1)).choose
  have hδ : ∀ n : ℕ, δ n ∈ basicSet 1 (n + 1) :=
    fun n ↦ (basicSet_nonempty 1 (n + 1)).choose_spec
  let α : Fin 1 → ℕ := fun _ ↦ 1
  refine ⟨δ, τ, α, hδ, fun hunif_raw ↦ ?_⟩
  have hlim_raw : Tendsto
      (fun n ↦ partialDerivTest α (testConv (δ n) τ) (0 : EuclideanSpace ℝ (Fin 1)))
      atTop (𝓝 (τ (0 : EuclideanSpace ℝ (Fin 1)))) :=
    hunif_raw.tendsto_at 0
  have hlim_rep : Tendsto
      (fun n ↦ partialDerivTest α (testConv (δ n) τ) (0 : EuclideanSpace ℝ (Fin 1)))
      atTop (𝓝 (partialDerivTest α τ (0 : EuclideanSpace ℝ (Fin 1)))) :=
    (basicSeq_conv_tendstoUniformly hδ τ α).tendsto_at 0
  have heq : partialDerivTest α τ (0 : EuclideanSpace ℝ (Fin 1)) =
      τ (0 : EuclideanSpace ℝ (Fin 1)) :=
    tendsto_nhds_unique hlim_rep hlim_raw
  have hτ0 : τ (0 : EuclideanSpace ℝ (Fin 1)) = 0 := by
    change ((0 : EuclideanSpace ℝ (Fin 1)) 0 : ℂ) * (b 0 : ℂ) = 0
    simp
  have hdτ0 : partialDerivTest α τ (0 : EuclideanSpace ℝ (Fin 1)) = 1 := by
    have hfold : partialDerivTest α τ =
        LineDeriv.lineDerivOp (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) τ := by
      simp [partialDerivTest_def, α, Fin.foldl_succ]
    rw [hfold, TestFunction.lineDerivOp_apply_eq_fderiv]
    have hev : (τ : EuclideanSpace ℝ (Fin 1) → ℂ) =ᶠ[𝓝 (0 : EuclideanSpace ℝ (Fin 1))]
        fun x ↦ (x 0 : ℂ) := by
      filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin 1)) zero_lt_one] with x hx
      rw [Metric.mem_ball, dist_zero_right] at hx
      have hb1 : b x = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall.mpr
        (by rw [dist_zero_right]; exact hx.le))
      change (x 0 : ℂ) * (b x : ℂ) = (x 0 : ℂ)
      simp [hb1]
    rw [hev.fderiv_eq]
    have hd : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 1) ↦ (x 0 : ℂ))
        (Complex.ofRealCLM.comp (PiLp.proj (2 : ENNReal) (fun _ : Fin 1 ↦ ℝ) 0)) 0 :=
      Complex.ofRealCLM.hasFDerivAt.comp 0
        (PiLp.proj (2 : ENNReal) (fun _ : Fin 1 ↦ ℝ) 0).hasFDerivAt
    rw [hd.fderiv]
    simp [EuclideanSpace.single]
  rw [hdτ0, hτ0] at heq
  exact one_ne_zero heq

/-! ## Folland Convolution Lemma and Weak Regularization (`Lemma L: Folland lemma`) -/

private lemma testConv_reflect_eq_integral_shiftReflect {d : ℕ} (φ ψ : TestSpace d)
    (t : EuclideanSpace ℝ (Fin d)) :
    testConv (reflectTest φ) ψ t = ∫ x, ψ x * shiftReflectTest x φ t := by
  rw [testConv_apply]
  have hsub : (∫ y : EuclideanSpace ℝ (Fin d), reflectTest φ y * ψ (t - y)) =
      ∫ x : EuclideanSpace ℝ (Fin d), reflectTest φ (t - x) * ψ (t - (t - x)) :=
    (MeasureTheory.integral_sub_left_eq_self
      (fun y : EuclideanSpace ℝ (Fin d) ↦ reflectTest φ y * ψ (t - y)) volume t).symm
  rw [hsub]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp [neg_sub, sub_sub_cancel, mul_comm]

private lemma iteratedFDeriv_testConv_reflect {d : ℕ} (φ ψ : TestSpace d) (m : ℕ)
    (t : EuclideanSpace ℝ (Fin d)) :
    iteratedFDeriv ℝ m (testConv (reflectTest φ) ψ : EuclideanSpace ℝ (Fin d) → ℂ) t =
      ∫ x : EuclideanSpace ℝ (Fin d),
        ψ x • iteratedFDeriv ℝ m (shiftReflectTest x φ : EuclideanSpace ℝ (Fin d) → ℂ) t := by
  obtain ⟨Rψ, _, hRψ⟩ := exists_radius_tsupport_subset_closedBall ψ
  let K : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall 0 Rψ
  have hK_comp : IsCompact K := isCompact_closedBall 0 Rψ
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK_comp
  let : MeasureSpace K := ⟨Measure.comap Subtype.val volume⟩
  have hfinK : IsFiniteMeasure (volume : Measure K) := by
    refine ⟨?_⟩
    change (Measure.comap Subtype.val volume) Set.univ < ⊤
    rw [Measure.comap_apply Subtype.val Subtype.val_injective
      (fun s hs ↦ hK_comp.measurableSet.subtype_image hs) volume MeasurableSet.univ,
      Set.image_univ, Subtype.range_coe_subtype, Set.ofPred_mem_eq]
    exact measure_closedBall_lt_top
  let gRe : K → ℝ := fun y ↦ (ψ y.1).re
  let gIm : K → ℝ := fun y ↦ (ψ y.1).im
  let F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℂ := fun p ↦ φ (p.2 - p.1)
  have hslice_eq : ∀ u : EuclideanSpace ℝ (Fin d),
      testConv (reflectTest φ) ψ u =
        (∫ y : K, gRe y • F (u, y.1)) + Complex.I * (∫ y : K, gIm y • F (u, y.1)) := by
    intro u
    rw [testConv_reflect_eq_integral_shiftReflect]
    have h_univ : (∫ x : EuclideanSpace ℝ (Fin d), ψ x * shiftReflectTest x φ u) =
        ∫ x in K, ψ x * shiftReflectTest x φ u := by
      refine (MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_).symm
      have hx_supp : x ∉ tsupport (ψ : EuclideanSpace ℝ (Fin d) → ℂ) := fun hm ↦ hx (hRψ hm)
      simp [image_eq_zero_of_notMem_tsupport hx_supp]
    rw [h_univ, ← MeasureTheory.integral_subtype hK_comp.measurableSet]
    have hRe_sub : Integrable (fun y : K ↦ (gRe y : ℂ) * φ (y.1 - u)) volume :=
      ((Complex.ofRealCLM.continuous.comp
        (Complex.continuous_re.comp ψ.continuous |>.comp continuous_subtype_val) |>.mul
        (φ.continuous.comp
          (continuous_subtype_val.sub continuous_const))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
    have hIm_sub :
        Integrable (fun y : K ↦ Complex.I * ((gIm y : ℂ) * φ (y.1 - u))) volume :=
      ((continuous_const.mul ((Complex.ofRealCLM.continuous.comp
        (Complex.continuous_im.comp ψ.continuous |>.comp continuous_subtype_val) |>.mul
        (φ.continuous.comp
          (continuous_subtype_val.sub continuous_const))))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
    conv_rhs =>
      simp only [F, gRe, gIm, Complex.real_smul]
      rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_add hRe_sub hIm_sub]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    simp only [shiftReflectTest_apply, gRe, gIm]
    calc
      ψ y.1 * φ (y.1 - u) = ((ψ y.1).re + (ψ y.1).im * Complex.I) * φ (y.1 - u) := by
          rw [Complex.re_add_im]
      _ = ((ψ y.1).re : ℂ) * φ (y.1 - u) + Complex.I * (((ψ y.1).im : ℂ) * φ (y.1 - u)) := by
          ring
  have hjet_props : ∀ (g : K → ℝ), Continuous g →
      (∀ y : K, ContDiffOn ℝ ∞ (fun z ↦ g y • F (z, y.1)) Set.univ) ∧
      (∀ k : ℕ, ContinuousOn
        (fun p : K × EuclideanSpace ℝ (Fin d) ↦
          iteratedFDeriv ℝ k (fun z ↦ g p.1 • F (z, p.1.1)) p.2) (Set.univ ×ˢ Set.univ)) := by
    intro g hg_cont
    refine ⟨fun y ↦ ?_, fun k ↦ ?_⟩
    · exact ((φ.contDiff.comp (contDiff_const.sub contDiff_id)).const_smul (g y)).contDiffOn
    · have heq_jet : (fun p : K × EuclideanSpace ℝ (Fin d) ↦
          iteratedFDeriv ℝ k (fun z ↦ g p.1 • F (z, p.1.1)) p.2) =
          fun p ↦ g p.1 • reflectMultilinearMap d k
            (iteratedFDeriv ℝ k (φ : EuclideanSpace ℝ (Fin d) → ℂ) (p.1.1 - p.2)) := by
        ext p
        have hsmul : (fun z ↦ g p.1 • F (z, p.1.1)) = g p.1 • (fun z ↦ F (z, p.1.1)) := rfl
        have hslice_sr : (fun z ↦ F (z, p.1.1)) =
            (shiftReflectTest p.1.1 φ : EuclideanSpace ℝ (Fin d) → ℂ) := by
          ext z; simp [F, shiftReflectTest_apply]
        rw [hsmul, hslice_sr, iteratedFDeriv_const_smul_apply
          ((shiftReflectTest p.1.1 φ).contDiff.contDiffAt.of_le (mod_cast le_top)),
          iteratedFDeriv_shiftReflectTest]
      rw [heq_jet]
      exact (hg_cont.comp continuous_fst).smul ((reflectMultilinearMap d k).continuous.comp
        ((φ.contDiff.continuous_iteratedFDeriv (mod_cast le_top)).comp
          ((continuous_subtype_val.comp continuous_fst).sub continuous_snd))) |>.continuousOn
  have hgRe_cont : Continuous gRe :=
    Complex.continuous_re.comp ψ.continuous |>.comp continuous_subtype_val
  have hgIm_cont : Continuous gIm :=
    Complex.continuous_im.comp ψ.continuous |>.comp continuous_subtype_val
  let fRe : EuclideanSpace ℝ (Fin d) → ℂ := fun u ↦ ∫ y : K, gRe y • F (u, y.1)
  let fIm : EuclideanSpace ℝ (Fin d) → ℂ := fun u ↦ ∫ y : K, gIm y • F (u, y.1)
  have hd_re : ContDiff ℝ ∞ fRe :=
    contDiffOn_univ.mp (TauCeti.contDiffOn_integral_of_continuous_jets
      isOpen_univ (hjet_props gRe hgRe_cont).1 (hjet_props gRe hgRe_cont).2)
  have hd_im : ContDiff ℝ ∞ fIm :=
    contDiffOn_univ.mp (TauCeti.contDiffOn_integral_of_continuous_jets
      isOpen_univ (hjet_props gIm hgIm_cont).1 (hjet_props gIm hgIm_cont).2)
  have hd_I_im : ContDiff ℝ ∞ (Complex.I • fIm) := hd_im.const_smul Complex.I
  have hfun_conv : (testConv (reflectTest φ) ψ : EuclideanSpace ℝ (Fin d) → ℂ) =
      fRe + Complex.I • fIm :=
    funext hslice_eq
  rw [hfun_conv, iteratedFDeriv_add (hd_re.of_le (mod_cast le_top))
    (hd_I_im.of_le (mod_cast le_top)), Pi.add_apply,
    iteratedFDeriv_const_smul_apply (hd_im.contDiffAt.of_le (mod_cast le_top)),
    TauCeti.iteratedFDeriv_integral_of_continuous_jets
      isOpen_univ (hjet_props gRe hgRe_cont).1 (hjet_props gRe hgRe_cont).2 m (Set.mem_univ t),
    TauCeti.iteratedFDeriv_integral_of_continuous_jets
      isOpen_univ (hjet_props gIm hgIm_cont).1 (hjet_props gIm hgIm_cont).2 m (Set.mem_univ t)]
  have h_univ2 : (∫ x : EuclideanSpace ℝ (Fin d),
      ψ x • iteratedFDeriv ℝ m (shiftReflectTest x φ : EuclideanSpace ℝ (Fin d) → ℂ) t) =
      ∫ x in K,
        ψ x • iteratedFDeriv ℝ m (shiftReflectTest x φ : EuclideanSpace ℝ (Fin d) → ℂ) t := by
    refine (MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_).symm
    have hx_supp : x ∉ tsupport (ψ : EuclideanSpace ℝ (Fin d) → ℂ) := fun hm ↦ hx (hRψ hm)
    simp [image_eq_zero_of_notMem_tsupport hx_supp]
  rw [h_univ2, ← MeasureTheory.integral_subtype hK_comp.measurableSet]
  have hD_cont : Continuous (fun y : K ↦ iteratedFDeriv ℝ m (fun z ↦ F (z, y.1)) t) := by
    have hcomp : (fun y : K ↦ iteratedFDeriv ℝ m (fun z ↦ F (z, y.1)) t) =
        fun y : K ↦ reflectMultilinearMap d m
          (iteratedFDeriv ℝ m (φ : EuclideanSpace ℝ (Fin d) → ℂ) (y.1 - t)) := by
      ext y
      have hsr : (fun z ↦ F (z, y.1)) =
          (shiftReflectTest y.1 φ : EuclideanSpace ℝ (Fin d) → ℂ) := by
        ext z; simp [F, shiftReflectTest_apply]
      rw [hsr, iteratedFDeriv_shiftReflectTest]
    rw [hcomp]
    exact (reflectMultilinearMap d m).continuous.comp
      ((φ.contDiff.continuous_iteratedFDeriv (mod_cast le_top)).comp
        (continuous_subtype_val.sub continuous_const))
  have hInt1 :
      Integrable (fun y : K ↦ gRe y • iteratedFDeriv ℝ m (fun z ↦ F (z, y.1)) t) volume :=
    (hgRe_cont.smul hD_cont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hInt2 : Integrable
      (fun y : K ↦ Complex.I • (gIm y • iteratedFDeriv ℝ m (fun z ↦ F (z, y.1)) t)) volume :=
    ((hgIm_cont.smul hD_cont).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).smul Complex.I
  have hpull : ∀ (g : K → ℝ) (y : K),
      iteratedFDeriv ℝ m (fun z ↦ g y • F (z, y.1)) t =
        g y • iteratedFDeriv ℝ m (fun z ↦ F (z, y.1)) t := by
    intro g y
    have hsmul : (fun z ↦ g y • F (z, y.1)) = g y • (fun z ↦ F (z, y.1)) := rfl
    have hsr : (fun z ↦ F (z, y.1)) =
        (shiftReflectTest y.1 φ : EuclideanSpace ℝ (Fin d) → ℂ) := by
      ext z; simp [F, shiftReflectTest_apply]
    rw [hsmul, hsr, iteratedFDeriv_const_smul_apply
      ((shiftReflectTest y.1 φ).contDiff.contDiffAt.of_le (mod_cast le_top))]
  simp_rw [hpull gRe, hpull gIm]
  rw [← MeasureTheory.integral_smul, ← MeasureTheory.integral_add hInt1 hInt2]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only
  have hslice_eq_sr : (fun z ↦ F (z, y.1)) =
      (shiftReflectTest y.1 φ : EuclideanSpace ℝ (Fin d) → ℂ) := by
    ext z; simp [F, shiftReflectTest_apply]
  rw [hslice_eq_sr]
  dsimp only [gRe, gIm]
  rw [← algebraMap_smul ℂ (ψ y.1).re, ← algebraMap_smul ℂ (ψ y.1).im, smul_smul, ← add_smul]
  congr 1
  calc
    ((ψ y.1).re : ℂ) + Complex.I * ((ψ y.1).im : ℂ)
      = (ψ y.1).re + (ψ y.1).im * Complex.I := by ring
    _ = ψ y.1 := Complex.re_add_im (ψ y.1)

private lemma norm_euclidean_le_sum_abs {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    ‖x‖ ≤ ∑ i : Fin d, |x i| := by
  have hsq : ‖x‖ ^ 2 ≤ (∑ i : Fin d, |x i|) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simpa only [Real.norm_eq_abs] using Finset.sum_sq_le_sq_sum_of_nonneg
      (s := Finset.univ) (f := fun i : Fin d ↦ |x i|) fun _ _ ↦ abs_nonneg _
  nlinarith [norm_nonneg x,
    Finset.sum_nonneg (s := Finset.univ) fun (i : Fin d) _ ↦ abs_nonneg (x i)]

private noncomputable def cubeStep (N : ℕ) : ℝ :=
  (((N + 1 : ℕ) : ℝ))⁻¹

private noncomputable def cubeCorner (d R N : ℕ)
    (k : Fin d → Fin (2 * R * (N + 1))) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i : Fin d ↦ -(R : ℝ) + ((k i : ℕ) : ℝ) * cubeStep N

private lemma norm_cubeCorner_le {d R N : ℕ} (_hR : 0 < R)
    (k : Fin d → Fin (2 * R * (N + 1))) :
    ‖cubeCorner d R N k‖ ≤ (d : ℝ) * (R : ℝ) := by
  refine (norm_euclidean_le_sum_abs _).trans ?_
  have hcoord : ∀ i : Fin d, |cubeCorner d R N k i| ≤ (R : ℝ) := by
    intro i
    simp only [cubeCorner, cubeStep, abs_le]
    refine ⟨by
      have : 0 ≤ ((k i : ℕ) : ℝ) * (((N + 1 : ℕ) : ℝ))⁻¹ := by positivity
      linarith, ?_⟩
    have hk_le : ((k i : ℕ) : ℝ) ≤ ((2 * R * (N + 1) : ℕ) : ℝ) := by
      exact_mod_cast (k i).isLt.le
    have hne : ((N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hmul : ((k i : ℕ) : ℝ) * (((N + 1 : ℕ) : ℝ))⁻¹ ≤ 2 * (R : ℝ) := by
      calc
        ((k i : ℕ) : ℝ) * (((N + 1 : ℕ) : ℝ))⁻¹
          ≤ ((2 * R * (N + 1) : ℕ) : ℝ) * (((N + 1 : ℕ) : ℝ))⁻¹ := by gcongr
        _ = 2 * (R : ℝ) := by
              simp only [Nat.cast_mul, Nat.cast_ofNat]
              rw [mul_assoc, mul_inv_cancel₀ hne, mul_one]
    linarith
  calc
    ∑ i : Fin d, |cubeCorner d R N k i| ≤ ∑ _i : Fin d, (R : ℝ) :=
        Finset.sum_le_sum fun i _ ↦ hcoord i
    _ = (d : ℝ) * (R : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul]

private lemma riemann_cube_unif_bound {d R : ℕ} (hR : 0 < R)
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    (G : EuclideanSpace ℝ (Fin d) → W) (hG_cont : Continuous G)
    (hG_supp : ∀ x : EuclideanSpace ℝ (Fin d),
      (∃ i : Fin d, x i < -(R : ℝ) ∨ (R : ℝ) ≤ x i) → G x = 0)
    {ε δ : ℝ} (hε : 0 < ε)
    (hδ : ∀ ⦃x y : EuclideanSpace ℝ (Fin d)⦄, dist x y < δ →
      dist (G x) (G y) < ε / ((2 * (R : ℝ)) ^ d + 1))
    {N₀ N : ℕ} (hN₀ : ((N₀ + 1 : ℕ) : ℝ)⁻¹ < δ / ((d : ℝ) + 1)) (hN : N₀ ≤ N) :
    ‖(∑ k : Fin d → Fin (2 * R * (N + 1)), (cubeStep N ^ d) • G (cubeCorner d R N k)) -
      ∫ x, G x‖ < ε := by
  let M : ℕ → ℕ := fun N ↦ 2 * R * (N + 1)
  have hstep_pos : ∀ N : ℕ, 0 < cubeStep N := fun N ↦ by dsimp [cubeStep]; positivity
  have hM_step : ∀ N : ℕ, ((M N : ℕ) : ℝ) * cubeStep N = 2 * (R : ℝ) := by
    intro N; simp only [M, cubeStep, Nat.cast_mul, Nat.cast_ofNat]
    have hne : ((N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [mul_assoc, mul_inv_cancel₀ hne, mul_one]
  let subcube : (N : ℕ) → (Fin d → Fin (M N)) → Set (EuclideanSpace ℝ (Fin d)) := fun N k ↦
    {x : EuclideanSpace ℝ (Fin d) |
      ∀ i : Fin d, cubeCorner d R N k i ≤ x i ∧ x i < cubeCorner d R N k i + cubeStep N}
  let bigCube : Set (EuclideanSpace ℝ (Fin d)) :=
    {x : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, -(R : ℝ) ≤ x i ∧ x i < (R : ℝ)}
  have hsubcube_meas : ∀ (N : ℕ) (k : Fin d → Fin (M N)), MeasurableSet (subcube N k) := by
    intro N k
    have heq : subcube N k = ⋂ i : Fin d, {x : EuclideanSpace ℝ (Fin d) |
        cubeCorner d R N k i ≤ x i ∧ x i < cubeCorner d R N k i + cubeStep N} := by
      ext x; simp [subcube]
    rw [heq]
    exact MeasurableSet.iInter fun i ↦
      (measurableSet_le measurable_const
        (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).measurable).inter
        (measurableSet_lt
          (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).measurable measurable_const)
  have hsubcube_vol : ∀ (N : ℕ) (k : Fin d → Fin (M N)),
      volume (subcube N k) = ENNReal.ofReal (cubeStep N ^ d) := by
    intro N k
    let e := (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm
    have hpre : e ⁻¹' (Set.pi Set.univ fun i : Fin d ↦
        Set.Ico (cubeCorner d R N k i) (cubeCorner d R N k i + cubeStep N)) = subcube N k := by
      ext x; simp [subcube, e, Set.Ico]
    rw [← hpre,
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).measure_preimage
        (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico).nullMeasurableSet,
      MeasureTheory.volume_pi_pi
        (s := fun i : Fin d ↦ Set.Ico (cubeCorner d R N k i) (cubeCorner d R N k i + cubeStep N))]
    simp [Real.volume_Ico, ENNReal.ofReal_pow (hstep_pos N).le]
  have hsubcube_disj : ∀ N : ℕ, Pairwise (Function.onFun Disjoint (subcube N)) := by
    intro N k₁ k₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro x hx₁ hx₂; apply hne; ext i
    obtain ⟨ha1, hb1⟩ := hx₁ i; obtain ⟨ha2, hb2⟩ := hx₂ i
    simp only [cubeCorner] at ha1 hb2 ha2 hb1
    have hk12 : (k₁ i : ℕ) < (k₂ i : ℕ) + 1 := by
      have : ((k₁ i : ℕ) : ℝ) < (((k₂ i : ℕ) + 1 : ℕ) : ℝ) := by
        push_cast; nlinarith [hstep_pos N]
      exact_mod_cast this
    have hk21 : (k₂ i : ℕ) < (k₁ i : ℕ) + 1 := by
      have : ((k₂ i : ℕ) : ℝ) < (((k₁ i : ℕ) + 1 : ℕ) : ℝ) := by
        push_cast; nlinarith [hstep_pos N]
      exact_mod_cast this
    omega
  have hsubcube_union : ∀ N : ℕ, (⋃ k : Fin d → Fin (M N), subcube N k) = bigCube := by
    intro N; ext x; simp only [Set.mem_iUnion, subcube, bigCube, Set.mem_ofPred_eq, cubeCorner]
    constructor
    · rintro ⟨k, hk⟩ i; obtain ⟨hlo, hhi⟩ := hk i
      refine ⟨?_, ?_⟩
      · have : 0 ≤ ((k i : ℕ) : ℝ) * cubeStep N :=
          mul_nonneg (Nat.cast_nonneg _) (hstep_pos N).le
        linarith
      · have hk_le : ((k i : ℕ) + 1 : ℝ) ≤ (M N : ℝ) := by
          exact_mod_cast Nat.succ_le_of_lt (k i).isLt
        have hmul : ((k i : ℕ) : ℝ) * cubeStep N + cubeStep N ≤ 2 * (R : ℝ) := by
          calc
            ((k i : ℕ) : ℝ) * cubeStep N + cubeStep N
              = (((k i : ℕ) : ℝ) + 1) * cubeStep N := by ring
            _ ≤ (M N : ℝ) * cubeStep N := mul_le_mul_of_nonneg_right hk_le (hstep_pos N).le
            _ = 2 * (R : ℝ) := hM_step N
        linarith
    · intro hx
      have hex_i : ∀ i : Fin d, ∃ ki : Fin (M N),
          -(R : ℝ) + ((ki : ℕ) : ℝ) * cubeStep N ≤ x i ∧
            x i < -(R : ℝ) + ((ki : ℕ) : ℝ) * cubeStep N + cubeStep N := by
        intro i; obtain ⟨hlo, hhi⟩ := hx i
        let n_i : ℕ := Nat.floor ((x i + (R : ℝ)) * ((N + 1 : ℕ) : ℝ))
        have hn_nonneg : 0 ≤ (x i + (R : ℝ)) * ((N + 1 : ℕ) : ℝ) := by
          have : 0 ≤ x i + (R : ℝ) := by linarith
          positivity
        have hn_lt_M : n_i < M N := by
          have hlt : (x i + (R : ℝ)) * ((N + 1 : ℕ) : ℝ) < (M N : ℝ) := by
            calc
              (x i + (R : ℝ)) * ((N + 1 : ℕ) : ℝ) < (2 * (R : ℝ)) * ((N + 1 : ℕ) : ℝ) := by
                gcongr; linarith
              _ = (M N : ℝ) := by simp [M, Nat.cast_mul, mul_assoc]
          exact (Nat.floor_lt hn_nonneg).mpr hlt
        refine ⟨⟨n_i, hn_lt_M⟩, ?_, ?_⟩
        · have hfl : (n_i : ℝ) ≤ (x i + (R : ℝ)) * ((N + 1 : ℕ) : ℝ) := Nat.floor_le hn_nonneg
          dsimp [cubeStep]
          have hdiv : (n_i : ℝ) * (((N + 1 : ℕ) : ℝ))⁻¹ ≤ x i + (R : ℝ) := by
            rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
            exact hfl
          linarith
        · have hfl := Nat.lt_floor_add_one ((x i + (R : ℝ)) * ((N + 1 : ℕ) : ℝ))
          dsimp [cubeStep]
          have hmul : (((n_i : ℕ) : ℝ) + 1) * (((N + 1 : ℕ) : ℝ))⁻¹ > x i + (R : ℝ) := by
            rw [gt_iff_lt, lt_mul_inv_iff₀ (by positivity)]; exact hfl
          linarith
      choose k hk using hex_i; exact ⟨k, hk⟩
  have hdiff_bound : ∀ (N : ℕ) (k : Fin d → Fin (M N)) {x : EuclideanSpace ℝ (Fin d)},
      x ∈ subcube N k → ‖x - cubeCorner d R N k‖ ≤ (d : ℝ) * cubeStep N := by
    intro N k x hx
    refine (norm_euclidean_le_sum_abs _).trans ?_
    calc
      ∑ i : Fin d, |(x - cubeCorner d R N k) i| ≤ ∑ _i : Fin d, cubeStep N := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        obtain ⟨hlo, hhi⟩ := hx i
        simp only [PiLp.sub_apply, abs_le]
        exact ⟨by linarith, by linarith⟩
      _ = (d : ℝ) * cubeStep N := by simp [Finset.sum_const, nsmul_eq_mul]
  have hG_supp_ball : HasCompactSupport G := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) ((d : ℝ) * (R : ℝ))) fun x hx ↦ ?_
    rw [Function.mem_support] at hx; rw [Metric.mem_closedBall, dist_zero_right]
    have hcoord : ∀ i : Fin d, |x i| ≤ (R : ℝ) := by
      intro i; rw [abs_le]
      exact ⟨by by_contra hlt; push Not at hlt; exact hx (hG_supp x ⟨i, Or.inl hlt⟩),
        by by_contra hgt; push Not at hgt; exact hx (hG_supp x ⟨i, Or.inr hgt.le⟩)⟩
    exact (norm_euclidean_le_sum_abs x).trans
      ((Finset.sum_le_sum fun i _ ↦ hcoord i).trans (by simp [Finset.sum_const, nsmul_eq_mul]))
  let volTot : ℝ := (2 * (R : ℝ)) ^ d + 1
  have hvolTot_pos : 0 < volTot := by positivity
  have hstep_small : (d : ℝ) * cubeStep N < δ := by
    have hinv_le : cubeStep N ≤ ((N₀ + 1 : ℕ) : ℝ)⁻¹ := by
      dsimp [cubeStep]; rw [inv_le_inv₀ (by positivity) (by positivity)]
      exact_mod_cast Nat.add_le_add_right hN 1
    calc
      (d : ℝ) * cubeStep N ≤ ((d : ℝ) + 1) * ((N₀ + 1 : ℕ) : ℝ)⁻¹ :=
        mul_le_mul (by linarith) hinv_le (hstep_pos N).le (by positivity)
      _ < ((d : ℝ) + 1) * (δ / ((d : ℝ) + 1)) := mul_lt_mul_of_pos_left hN₀ (by positivity)
      _ = δ := mul_div_cancel₀ δ (by positivity)
  have hint_big : (∫ x, G x) = ∫ x in bigCube, G x := by
    refine (MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_).symm
    apply hG_supp; by_contra hall; push Not at hall; exact hx fun i ↦ ⟨(hall i).1, (hall i).2⟩
  have hint_sum : (∫ x in bigCube, G x) = ∑ k : Fin d → Fin (M N), ∫ x in subcube N k, G x := by
    rw [← hsubcube_union N, MeasureTheory.integral_iUnion (hsubcube_meas N) (hsubcube_disj N)
      (hG_cont.integrable_of_hasCompactSupport hG_supp_ball).integrableOn, tsum_fintype]
  have hsum_eq : (∑ k : Fin d → Fin (M N), (cubeStep N ^ d) • G (cubeCorner d R N k)) =
      ∑ k : Fin d → Fin (M N), ∫ x in subcube N k, G (cubeCorner d R N k) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [MeasureTheory.setIntegral_const, MeasureTheory.measureReal_def, hsubcube_vol N k,
      ENNReal.toReal_ofReal (pow_nonneg (hstep_pos N).le d)]
  rw [hsum_eq, hint_big, hint_sum, ← Finset.sum_sub_distrib]
  have hterm_le : ∀ k : Fin d → Fin (M N),
      ‖(∫ x in subcube N k, G (cubeCorner d R N k)) - (∫ x in subcube N k, G x)‖ ≤
        (cubeStep N ^ d) * (ε / volTot) := by
    intro k
    have hfin_lt : volume (subcube N k) < ⊤ := by rw [hsubcube_vol N k]; exact ENNReal.ofReal_lt_top
    rw [← MeasureTheory.integral_sub (integrableOn_const (hs := hfin_lt.ne))
      (hG_cont.integrable_of_hasCompactSupport hG_supp_ball).integrableOn]
    have hpt : ∀ x ∈ subcube N k, ‖G (cubeCorner d R N k) - G x‖ ≤ ε / volTot := by
      intro x hx
      have hd_pt : dist (cubeCorner d R N k) x < δ := by
        rw [dist_comm, dist_eq_norm]; exact (hdiff_bound N k hx).trans_lt hstep_small
      have hd := hδ hd_pt; rw [dist_eq_norm] at hd; exact hd.le
    have hnorm := MeasureTheory.norm_setIntegral_le_of_norm_le_const hfin_lt hpt
    rw [MeasureTheory.measureReal_def, hsubcube_vol N k,
      ENNReal.toReal_ofReal (pow_nonneg (hstep_pos N).le d)] at hnorm
    rwa [mul_comm] at hnorm
  have hcard : (Finset.univ : Finset (Fin d → Fin (M N))).card = (M N) ^ d := by
    simp [Finset.card_univ, Fintype.card_fin]
  calc
    ‖∑ k : Fin d → Fin (M N),
        ((∫ x in subcube N k, G (cubeCorner d R N k)) - (∫ x in subcube N k, G x))‖
      ≤ ∑ k : Fin d → Fin (M N),
          ‖(∫ x in subcube N k, G (cubeCorner d R N k)) - (∫ x in subcube N k, G x)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _k : Fin d → Fin (M N), ((cubeStep N ^ d) * (ε / volTot)) :=
        Finset.sum_le_sum fun k _ ↦ hterm_le k
    _ = ((M N : ℝ) ^ d) * ((cubeStep N ^ d) * (ε / volTot)) := by
        simp [Finset.sum_const, hcard, nsmul_eq_mul]
    _ = (((M N : ℝ) * cubeStep N) ^ d) * (ε / volTot) := by rw [mul_pow, mul_assoc]
    _ = ((2 * (R : ℝ)) ^ d) * (ε / volTot) := by rw [hM_step N]
    _ < volTot * (ε / volTot) := by gcongr; linarith
    _ = ε := mul_div_cancel₀ ε hvolTot_pos.ne'

private lemma riemann_cube_tendsto {d R : ℕ} (hR : 0 < R)
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    (G : EuclideanSpace ℝ (Fin d) → W) (hG_cont : Continuous G)
    (hG_supp : ∀ x : EuclideanSpace ℝ (Fin d),
      (∃ i : Fin d, x i < -(R : ℝ) ∨ (R : ℝ) ≤ x i) → G x = 0) :
    Tendsto (fun N : ℕ ↦
        ∑ k : Fin d → Fin (2 * R * (N + 1)), (cubeStep N ^ d) • G (cubeCorner d R N k))
      atTop (𝓝 (∫ x, G x)) := by
  have hG_supp_ball : HasCompactSupport G := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) ((d : ℝ) * (R : ℝ))) fun x hx ↦ ?_
    rw [Function.mem_support] at hx; rw [Metric.mem_closedBall, dist_zero_right]
    have hcoord : ∀ i : Fin d, |x i| ≤ (R : ℝ) := by
      intro i; rw [abs_le]
      exact ⟨by by_contra hlt; push Not at hlt; exact hx (hG_supp x ⟨i, Or.inl hlt⟩),
        by by_contra hgt; push Not at hgt; exact hx (hG_supp x ⟨i, Or.inr hgt.le⟩)⟩
    exact (norm_euclidean_le_sum_abs x).trans
      ((Finset.sum_le_sum fun i _ ↦ hcoord i).trans (by simp [Finset.sum_const, nsmul_eq_mul]))
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.mp
    (hG_supp_ball.uniformContinuous_of_continuous hG_cont)
    (ε / ((2 * (R : ℝ)) ^ d + 1)) (div_pos hε (by positivity))
  obtain ⟨N₀, hN₀⟩ := exists_nat_one_div_lt (div_pos hδ_pos (by positivity : (0 : ℝ) < (d : ℝ) + 1))
  rw [one_div] at hN₀
  have hN₀' : ((N₀ + 1 : ℕ) : ℝ)⁻¹ < δ / ((d : ℝ) + 1) := by
    push_cast at hN₀ ⊢; exact hN₀
  rw [Filter.eventually_atTop]
  exact ⟨N₀, fun N hN ↦ by
    rw [dist_eq_norm]; exact riemann_cube_unif_bound hR G hG_cont hG_supp hε hδ hN₀' hN⟩

private lemma iteratedFDeriv_testFunction_sum {d m : ℕ} {ι : Type*}
    (s : Finset ι) (f : ι → TestSpace d) (x : EuclideanSpace ℝ (Fin d)) :
    iteratedFDeriv ℝ m ((∑ i ∈ s, f i : TestSpace d) : EuclideanSpace ℝ (Fin d) → ℂ) x =
      ∑ i ∈ s, iteratedFDeriv ℝ m (f i : EuclideanSpace ℝ (Fin d) → ℂ) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    have hadd : ((f i + ∑ j ∈ s, f j : TestSpace d) : EuclideanSpace ℝ (Fin d) → ℂ) =
        (f i : EuclideanSpace ℝ (Fin d) → ℂ) +
          ((∑ j ∈ s, f j : TestSpace d) : EuclideanSpace ℝ (Fin d) → ℂ) := rfl
    rw [hadd, iteratedFDeriv_add ((f i).contDiff.of_le (mod_cast le_top))
      ((∑ j ∈ s, f j).contDiff.of_le (mod_cast le_top))]
    simp only [Pi.add_apply, ih]

/-- `Lemma L: Folland lemma` (Folland, p. 318): for $F \in \mathcal{D}'(\mathbb{R}^d)$ and
$\varphi, \psi \in \mathcal{D}(\mathbb{R}^d)$,
$(F \ast \varphi)[\psi] = F[\tilde{\varphi} \ast \psi]$ where $\tilde{\varphi}(x) = \varphi(-x)$. -/
theorem folland_convolution_lemma {d : ℕ} (F : DistSpace d) (φ ψ : TestSpace d) :
    (locallyIntegrableToDist (distConvTest F φ)).complexPairing ψ =
      F.complexPairing (testConv (reflectTest φ) ψ) := by
  rw [locallyIntegrableToDist_apply (distConvTest_continuous F φ).locallyIntegrable]
  obtain ⟨Rψ, hRψ_pos, hRψ⟩ := exists_radius_tsupport_subset_closedBall ψ
  obtain ⟨Rφ, _, hRφ⟩ := exists_radius_tsupport_subset_closedBall φ
  obtain ⟨Rnat, hRnat⟩ := exists_nat_gt Rψ
  let R : ℕ := Rnat + 1
  have hR_pos : 0 < R := Nat.succ_pos Rnat
  have hR_gt : Rψ < (R : ℝ) := by
    have : (Rnat : ℝ) < (R : ℝ) := by exact_mod_cast Nat.lt_succ_self Rnat
    linarith
  have hψ_outside : ∀ x : EuclideanSpace ℝ (Fin d),
      (∃ i : Fin d, x i < -(R : ℝ) ∨ (R : ℝ) ≤ x i) → ψ x = 0 := by
    rintro x ⟨i, hi⟩
    have hx_supp : x ∉ tsupport (ψ : EuclideanSpace ℝ (Fin d) → ℂ) := by
      intro hm
      have hnorm : ‖x‖ ≤ Rψ := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hRψ hm
      have habs : |x i| ≤ Rψ := by
        have h1 : |x i| ≤ ‖x‖ := by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i
        exact h1.trans hnorm
      rcases abs_lt.mp (habs.trans_lt hR_gt) with ⟨hlo, hhi⟩
      rcases hi with hlt | hge <;> linarith
    exact image_eq_zero_of_notMem_tsupport hx_supp
  let M : ℕ → ℕ := fun N ↦ 2 * R * (N + 1)
  let riemannSum : ℕ → TestSpace d := fun N ↦
    ∑ k : Fin d → Fin (M N),
      ((cubeStep N ^ d : ℝ) * ψ (cubeCorner d R N k)) • shiftReflectTest (cubeCorner d R N k) φ
  have hlim_lhs : Tendsto (fun N ↦ F.complexPairing (riemannSum N)) atTop
      (𝓝 (∫ x, ψ x * distConvTest F φ x)) := by
    have hcube := riemann_cube_tendsto (d := d) hR_pos
      (fun x ↦ ψ x * distConvTest F φ x)
      (ψ.continuous.mul (distConvTest_continuous F φ))
      (fun x hx ↦ by rw [hψ_outside x hx, zero_mul])
    refine hcube.congr fun N ↦ ?_
    simp only [riemannSum, map_sum, map_smul, smul_eq_mul, distConvTest_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Complex.real_smul]; ring
  have hlim_rhs : Tendsto (fun N ↦ F.complexPairing (riemannSum N)) atTop
      (𝓝 (F.complexPairing (testConv (reflectTest φ) ψ))) := by
    let K_all : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall 0 ((d : ℝ) * (R : ℝ) + Rφ)
    have hK_all : IsCompact K_all := isCompact_closedBall 0 ((d : ℝ) * (R : ℝ) + Rφ)
    have hsupp_riemann : ∀ N : ℕ, tsupport (riemannSum N) ⊆ K_all := by
      intro N
      have hfold : ∀ s : Finset (Fin d → Fin (M N)),
          tsupport ((∑ k ∈ s, ((cubeStep N ^ d : ℝ) * ψ (cubeCorner d R N k)) •
            shiftReflectTest (cubeCorner d R N k) φ : TestSpace d) :
            EuclideanSpace ℝ (Fin d) → ℂ) ⊆ K_all := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp [K_all]
        | @insert k s hk ih =>
          rw [Finset.sum_insert hk]
          refine (tsupport_add _ _).trans (Set.union_subset ?_ ih)
          change tsupport (fun x ↦ ((cubeStep N ^ d : ℝ) * ψ (cubeCorner d R N k)) •
            shiftReflectTest (cubeCorner d R N k) φ x) ⊆ K_all
          exact (tsupport_smul_subset_right _ _).trans
            (tsupport_shiftReflectTest_subset_closedBall φ hRφ (norm_cubeCorner_le hR_pos k))
      exact hfold Finset.univ
    have hunif_m : ∀ m : ℕ, (m : ℕ∞) ≤ ⊤ →
        TendstoUniformly (fun N ↦ iteratedFDeriv ℝ m (riemannSum N))
          (iteratedFDeriv ℝ m (testConv (reflectTest φ) ψ)) atTop := by
      intro m _
      rw [Metric.tendstoUniformly_iff]
      intro ε hε
      let K_m : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →
          ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin d)) ℂ :=
        fun p ↦
          ψ p.1 • iteratedFDeriv ℝ m (shiftReflectTest p.1 φ : EuclideanSpace ℝ (Fin d) → ℂ) p.2
      have hKm_cont : Continuous K_m := by
        refine ψ.continuous.fst'.smul ?_
        have hcomp : (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            iteratedFDeriv ℝ m (shiftReflectTest p.1 φ : EuclideanSpace ℝ (Fin d) → ℂ) p.2) =
            fun p ↦ reflectMultilinearMap d m
              (iteratedFDeriv ℝ m (φ : EuclideanSpace ℝ (Fin d) → ℂ) (p.1 - p.2)) :=
          funext fun p ↦ iteratedFDeriv_shiftReflectTest p.1 φ m p.2
        rw [hcomp]
        exact (reflectMultilinearMap d m).continuous.comp
          ((φ.contDiff.continuous_iteratedFDeriv (mod_cast le_top)).comp
            (continuous_fst.sub continuous_snd))
      have hKm_supp : HasCompactSupport K_m := by
        refine HasCompactSupport.of_support_subset_isCompact
          (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
            (Rψ + Rφ)) fun p hp ↦ ?_
        rw [Function.mem_support] at hp
        have hp1 : p.1 ∈ tsupport (ψ : EuclideanSpace ℝ (Fin d) → ℂ) := by
          by_contra hnot; apply hp; simp [K_m, image_eq_zero_of_notMem_tsupport hnot]
        have hp1_le : ‖p.1‖ ≤ Rψ := by
          simpa [Metric.mem_closedBall, dist_zero_right] using hRψ hp1
        have hp2_le : ‖p.2‖ ≤ Rψ + Rφ := by
          by_contra hgt; push Not at hgt
          have hnot_sr :
              p.2 ∉ tsupport (shiftReflectTest p.1 φ : EuclideanSpace ℝ (Fin d) → ℂ) := by
            intro hm
            have hle : ‖p.2‖ ≤ Rψ + Rφ := by
              simpa [Metric.mem_closedBall, dist_zero_right] using
                tsupport_shiftReflectTest_subset_closedBall φ hRφ hp1_le hm
            linarith
          have hnot_d : p.2 ∉ tsupport (iteratedFDeriv ℝ m
              (shiftReflectTest p.1 φ : EuclideanSpace ℝ (Fin d) → ℂ)) :=
            fun hm ↦ hnot_sr (tsupport_iteratedFDeriv_subset m hm)
          apply hp; simp [K_m, image_eq_zero_of_notMem_tsupport hnot_d]
        rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
        exact max_le (hp1_le.trans (le_add_of_nonneg_right (by positivity))) hp2_le
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.mp
        (hKm_supp.uniformContinuous_of_continuous hKm_cont)
        (ε / ((2 * (R : ℝ)) ^ d + 1)) (div_pos hε (by positivity))
      obtain ⟨N₀, hN₀⟩ := exists_nat_one_div_lt
        (div_pos hδ_pos (by positivity : (0 : ℝ) < (d : ℝ) + 1))
      rw [one_div] at hN₀
      have hN₀' : ((N₀ + 1 : ℕ) : ℝ)⁻¹ < δ / ((d : ℝ) + 1) := by
        push_cast at hN₀ ⊢; exact hN₀
      rw [Filter.eventually_atTop]
      refine ⟨N₀, fun N hN t ↦ ?_⟩
      have hsum_deriv : iteratedFDeriv ℝ m (riemannSum N : EuclideanSpace ℝ (Fin d) → ℂ) t =
          ∑ k : Fin d → Fin (M N), (cubeStep N ^ d) • K_m (cubeCorner d R N k, t) := by
        rw [iteratedFDeriv_testFunction_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hfn : ((((cubeStep N ^ d : ℝ) * ψ (cubeCorner d R N k)) •
            shiftReflectTest (cubeCorner d R N k) φ : TestSpace d) :
            EuclideanSpace ℝ (Fin d) → ℂ) =
          (((cubeStep N ^ d : ℝ) * ψ (cubeCorner d R N k)) •
            (shiftReflectTest (cubeCorner d R N k) φ : EuclideanSpace ℝ (Fin d) → ℂ)) := rfl
        rw [hfn, iteratedFDeriv_const_smul_apply
          ((shiftReflectTest (cubeCorner d R N k) φ).contDiff.contDiffAt.of_le (mod_cast le_top))]
        dsimp [K_m]
        rw [← Complex.real_smul, smul_assoc]
      rw [dist_comm, dist_eq_norm, hsum_deriv, iteratedFDeriv_testConv_reflect]
      exact riemann_cube_unif_bound hR_pos
        (fun x ↦ K_m (x, t))
        (hKm_cont.comp (continuous_id.prodMk continuous_const))
        (fun x hx ↦ by simp [K_m, hψ_outside x hx])
        hε (fun x y hxy ↦ hδ (by simpa [Prod.dist_eq] using hxy)) hN₀' hN
    have hlim_test : Tendsto riemannSum atTop (𝓝 (testConv (reflectTest φ) ψ)) :=
      TestFunction.tendsto_of_tendstoUniformly_iteratedFDeriv hK_all (Set.subset_univ _)
        hsupp_riemann hunif_m
    exact (F.complexPairing.continuous.tendsto (testConv (reflectTest φ) ψ)).comp hlim_test
  exact tendsto_nhds_unique hlim_lhs hlim_rhs

private lemma lineDerivOp_testConv {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) (φ ψ : TestSpace d) :
    LineDeriv.lineDerivOp v (testConv φ ψ) = testConv φ (LineDeriv.lineDerivOp v ψ) := by
  ext x
  have h1 : (testConv φ (LineDeriv.lineDerivOp v ψ) : EuclideanSpace ℝ (Fin d) → ℂ) =
      distConvTest (locallyIntegrableToDist φ) (LineDeriv.lineDerivOp v ψ) :=
    funext (testConv_eq_distConvTest φ _)
  have h2 : (testConv φ ψ : EuclideanSpace ℝ (Fin d) → ℂ) =
      distConvTest (locallyIntegrableToDist φ) ψ :=
    funext (testConv_eq_distConvTest φ ψ)
  rw [TestFunction.lineDerivOp_apply_eq_fderiv, h1, h2,
    ← ((distConvTest_contDiff (locallyIntegrableToDist φ) ψ).differentiable
      (by simp) x).lineDeriv_eq_fderiv,
    (hasLineDerivAt_distConvTest (locallyIntegrableToDist φ) ψ x v).lineDeriv]

private lemma lineDerivOp_sum_basis {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) (η : TestSpace d) :
    LineDeriv.lineDerivOp v η =
      ∑ i : Fin d, (v i) • LineDeriv.lineDerivOp (EuclideanSpace.single i (1 : ℝ)) η := by
  ext x
  have hv : v = ∑ i : Fin d, (v i) • EuclideanSpace.single i (1 : ℝ) := by
    ext j; simp [EuclideanSpace.single, Pi.single_apply]
  rw [TestFunction.lineDerivOp_apply_eq_fderiv]
  conv_lhs => rw [hv]
  rw [map_sum, sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, smul_apply, TestFunction.lineDerivOp_apply_eq_fderiv]

private lemma basicSeq_conv_tendstoUniformly_iteratedFDeriv {d : ℕ} {δ : ℕ → TestSpace d}
    (hδ : ∀ n : ℕ, δ n ∈ basicSet d (n + 1)) (m : ℕ) (ψ : TestSpace d) :
    TendstoUniformly
      (fun n ↦ iteratedFDeriv ℝ m (testConv (δ n) ψ : EuclideanSpace ℝ (Fin d) → ℂ))
      (iteratedFDeriv ℝ m (ψ : EuclideanSpace ℝ (Fin d) → ℂ)) atTop := by
  induction m generalizing ψ with
  | zero =>
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    have h0 := basicSeq_conv_tendstoUniformly_zero hδ ψ
    rw [Metric.tendstoUniformly_iff] at h0
    filter_upwards [h0 ε hε] with n hn x
    rw [dist_eq_norm, iteratedFDeriv_zero_eq_comp, Function.comp_apply,
      iteratedFDeriv_zero_eq_comp, Function.comp_apply, ← map_sub,
      LinearIsometryEquiv.norm_map, ← dist_eq_norm]
    exact hn x
  | succ m ih =>
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    let scale : ℝ := (d : ℝ) + 1
    have hscale_pos : 0 < scale := by positivity
    have hcoord : ∀ i : Fin d, ∀ᶠ n : ℕ in atTop, ∀ x : EuclideanSpace ℝ (Fin d),
        dist (iteratedFDeriv ℝ m (LineDeriv.lineDerivOp (EuclideanSpace.single i (1 : ℝ)) ψ :
          EuclideanSpace ℝ (Fin d) → ℂ) x)
          (iteratedFDeriv ℝ m (testConv (δ n)
            (LineDeriv.lineDerivOp (EuclideanSpace.single i (1 : ℝ)) ψ) :
            EuclideanSpace ℝ (Fin d) → ℂ) x) < ε / scale := by
      intro i
      exact (Metric.tendstoUniformly_iff.mp
        (ih (LineDeriv.lineDerivOp (EuclideanSpace.single i (1 : ℝ)) ψ)))
        (ε / scale) (div_pos hε hscale_pos)
    rw [← Filter.eventually_all] at hcoord
    filter_upwards [hcoord] with n hn x
    rw [dist_comm, dist_eq_norm]
    refine lt_of_le_of_lt
      (ContinuousMultilinearMap.opNorm_le_bound (M := (d : ℝ) * (ε / scale)) (by positivity)
        fun v ↦ ?_) ?_
    · have hsplit : ∀ η : TestSpace d,
          iteratedFDeriv ℝ (m + 1) (η : EuclideanSpace ℝ (Fin d) → ℂ) x v =
            ∑ i : Fin d, (v 0 i) •
              iteratedFDeriv ℝ m (LineDeriv.lineDerivOp (EuclideanSpace.single i (1 : ℝ)) η :
                EuclideanSpace ℝ (Fin d) → ℂ) x (Fin.tail v) := by
        intro η
        rw [iteratedFDeriv_succ_apply_left,
          ← iteratedFDeriv_lineDerivOp_testFunction (v 0) η m x,
          lineDerivOp_sum_basis (v 0) η, iteratedFDeriv_testFunction_sum, sum_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hfn : (((v 0 i) • LineDeriv.lineDerivOp (EuclideanSpace.single i (1 : ℝ)) η :
            TestSpace d) : EuclideanSpace ℝ (Fin d) → ℂ) =
          ((v 0 i) • (LineDeriv.lineDerivOp (EuclideanSpace.single i (1 : ℝ)) η :
            EuclideanSpace ℝ (Fin d) → ℂ)) := rfl
        rw [hfn, iteratedFDeriv_const_smul_apply
          ((LineDeriv.lineDerivOp (EuclideanSpace.single i (1 : ℝ)) η).contDiff.contDiffAt.of_le
            (mod_cast le_top)),
          smul_apply]
      rw [sub_apply, hsplit (testConv (δ n) ψ), hsplit ψ, ← Finset.sum_sub_distrib]
      have hprod_le : (∏ j : Fin (m + 1), ‖v j‖) = ‖v 0‖ * ∏ j : Fin m, ‖Fin.tail v j‖ :=
        Fin.prod_univ_succ fun j ↦ ‖v j‖
      have hterm_le : ∀ i : Fin d,
          ‖(v 0 i) • iteratedFDeriv ℝ m
              (LineDeriv.lineDerivOp (EuclideanSpace.single i (1 : ℝ)) (testConv (δ n) ψ) :
                EuclideanSpace ℝ (Fin d) → ℂ) x (Fin.tail v) -
            (v 0 i) • iteratedFDeriv ℝ m
              (LineDeriv.lineDerivOp (EuclideanSpace.single i (1 : ℝ)) ψ :
                EuclideanSpace ℝ (Fin d) → ℂ) x (Fin.tail v)‖ ≤
          (ε / scale) * (∏ j : Fin (m + 1), ‖v j‖) := by
        intro i
        rw [← smul_sub, norm_smul, Real.norm_eq_abs, lineDerivOp_testConv]
        have hvi_le : |v 0 i| ≤ ‖v 0‖ := by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (v 0) i
        have hmult_le :
            ‖iteratedFDeriv ℝ m (testConv (δ n)
              (LineDeriv.lineDerivOp (EuclideanSpace.single i (1 : ℝ)) ψ) :
              EuclideanSpace ℝ (Fin d) → ℂ) x (Fin.tail v) -
              iteratedFDeriv ℝ m (LineDeriv.lineDerivOp (EuclideanSpace.single i (1 : ℝ)) ψ :
              EuclideanSpace ℝ (Fin d) → ℂ) x (Fin.tail v)‖ ≤
            (ε / scale) * ∏ j : Fin m, ‖Fin.tail v j‖ := by
          rw [← sub_apply]
          refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
          have hni := hn i x
          rw [dist_comm, dist_eq_norm] at hni
          exact mul_le_mul_of_nonneg_right hni.le (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
        calc
          |v 0 i| * ‖iteratedFDeriv ℝ m (testConv (δ n)
              (LineDeriv.lineDerivOp (EuclideanSpace.single i (1 : ℝ)) ψ) :
              EuclideanSpace ℝ (Fin d) → ℂ) x (Fin.tail v) -
              iteratedFDeriv ℝ m (LineDeriv.lineDerivOp (EuclideanSpace.single i (1 : ℝ)) ψ :
              EuclideanSpace ℝ (Fin d) → ℂ) x (Fin.tail v)‖
            ≤ ‖v 0‖ * ((ε / scale) * ∏ j : Fin m, ‖Fin.tail v j‖) :=
                mul_le_mul hvi_le hmult_le (norm_nonneg _) (norm_nonneg _)
          _ = (ε / scale) * (‖v 0‖ * ∏ j : Fin m, ‖Fin.tail v j‖) := by ring
          _ = (ε / scale) * (∏ j : Fin (m + 1), ‖v j‖) := by rw [← hprod_le]
      calc
        ‖∑ i : Fin d, ((v 0 i) • iteratedFDeriv ℝ m
            (LineDeriv.lineDerivOp (EuclideanSpace.single i (1 : ℝ)) (testConv (δ n) ψ) :
              EuclideanSpace ℝ (Fin d) → ℂ) x (Fin.tail v) -
            (v 0 i) • iteratedFDeriv ℝ m
            (LineDeriv.lineDerivOp (EuclideanSpace.single i (1 : ℝ)) ψ :
              EuclideanSpace ℝ (Fin d) → ℂ) x (Fin.tail v))‖
          ≤ ∑ i : Fin d, ‖(v 0 i) • iteratedFDeriv ℝ m
              (LineDeriv.lineDerivOp (EuclideanSpace.single i (1 : ℝ)) (testConv (δ n) ψ) :
                EuclideanSpace ℝ (Fin d) → ℂ) x (Fin.tail v) -
              (v 0 i) • iteratedFDeriv ℝ m
              (LineDeriv.lineDerivOp (EuclideanSpace.single i (1 : ℝ)) ψ :
                EuclideanSpace ℝ (Fin d) → ℂ) x (Fin.tail v)‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _i : Fin d, ((ε / scale) * (∏ j : Fin (m + 1), ‖v j‖)) :=
            Finset.sum_le_sum fun i _ ↦ hterm_le i
        _ = ((d : ℝ) * (ε / scale)) * (∏ j : Fin (m + 1), ‖v j‖) := by
            simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    · rw [mul_div_assoc', div_lt_iff₀ hscale_pos]
      dsimp [scale]
      nlinarith [Nat.cast_nonneg (α := ℝ) d]

/-- `Theorem T: regularization`: for any sequence $\delta_n \in \mathcal{B}_{n+1}$ and any
distribution $T \in \mathcal{D}'(\mathbb{R}^d)$, the regularized functions $T \ast \delta_n$
converge weakly to $T$, i.e., $(T \ast \delta_n)[\tau] \to T[\tau]$ for every
$\tau \in \mathcal{D}(\mathbb{R}^d)$. -/
theorem tendsto_regularization_weak {d : ℕ} (T : DistSpace d) {δ : ℕ → TestSpace d}
    (hδ : ∀ n : ℕ, δ n ∈ basicSet d (n + 1)) (τ : TestSpace d) :
    Tendsto (fun n ↦ (locallyIntegrableToDist (distConvTest T (δ n))).complexPairing τ)
      atTop (𝓝 (T.complexPairing τ)) := by
  have heq : ∀ n : ℕ, (locallyIntegrableToDist (distConvTest T (δ n))).complexPairing τ =
      T.complexPairing (testConv (δ n) τ) := by
    intro n
    rw [folland_convolution_lemma]
    congr 2
    ext x
    rw [reflectTest_apply, neg_eq_of_mem_basicSet (Nat.succ_pos n) (hδ n) x]
  simp_rw [heq]
  obtain ⟨R, _, hR⟩ := basicSeq_conv_common_ball hδ τ
  have hK : IsCompact (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R) :=
    isCompact_closedBall 0 R
  have hsupp : ∀ n : ℕ, tsupport (testConv (δ n) τ) ⊆ Metric.closedBall 0 R := by
    intro n
    refine closure_minimal (fun x hx ↦ ?_) Metric.isClosed_closedBall
    rw [Function.mem_support] at hx
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hgt
    push Not at hgt
    exact hx (hR n x hgt.le)
  have hlim_test : Tendsto (fun n ↦ testConv (δ n) τ) atTop (𝓝 τ) :=
    TestFunction.tendsto_of_tendstoUniformly_iteratedFDeriv hK (Set.subset_univ _) hsupp
      fun m _ ↦ basicSeq_conv_tendstoUniformly_iteratedFDeriv hδ m τ
  exact (T.complexPairing.continuous.tendsto τ).comp hlim_test

end Papers.arxiv_0809_4322
