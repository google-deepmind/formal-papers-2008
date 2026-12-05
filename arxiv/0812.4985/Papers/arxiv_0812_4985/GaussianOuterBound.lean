module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. Chung, S. Sridharan, S. Vishwanath, C.
   S. Hwang, "On the Capacity of Partially Cognitive Radios", arXiv:0812.4985 (v1),
   https://arxiv.org/abs/0812.4985. Original paper copyright (c) 2008 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.ConditionalGaussian
public import PaperLib.InformationTheory.Entropy.HeatFlow
public import PaperLib.Probability.Moments.ConditionalCovariance
public import Papers.arxiv_0812_4985.Defs
public import TauCeti.Probability.Distributions.Gaussian.Conditional.Basic

import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Gaussian Partially Cognitive Radio Channel Outer Bound Lemmas (Section III.B)

Formalizes the analytic lemmas of Section III.B (`ISIT_ver.tex:194-349`) of G. Chung, S. Sridharan,
S. Vishwanath, and C. S. Hwang, *"On the Capacity of Partially Cognitive Radios"*,
`arXiv:0812.4985v1`, under standard Lean axioms:

- **Lemma 2** (`\label{Lemma2}`, Thomas 1987 Lemma 1): genuine conditional differential entropy
  maximization by jointly Gaussian laws (`lemma2_condDiffEntropy_le_gaussian`,
  `lemma2_condDiffEntropy_le_gaussian_of_ne_bot`, and the 1D variance form
  `lemma2_diffEntropy_le_gaussian_condVar`).
- **Lemma 3** (`\label{Lemma3}`): conditional cross-moment equality under independence
  (`lemma3_expectation_decomp`, `lemma3_condExp_eq_cov`, `lemma3_schur_condCov_eq`), deriving the
  Gaussian regression decomposition and residual independence directly from joint Gaussianity.
- **Lemma 4** (`\label{Lemma4}`): counterexample definitions (`lemma4CounterexampleMeasure`,
  `lemma4X₁s_def`, `lemma4X₂s_def`, `lemma4Vs_def`), exact conditional expectations
  `lemma4_condExp_X₂s_given_X₁s` and `lemma4_condExp_X₁s_sq_given_Vs`, counterexamples to both the
  conditional-variance and literal conditional second-moment readings
  (`lemma4_literal_condVar_counterexample`, `lemma4_literal_secondMoment_counterexample`), and
  three sharp repaired bounds (`lemma4_repaired_auxiliary_U`, `lemma4_repaired_joint_cond`,
  `lemma4_repaired_unconditional_second_moment`).
- **Theorem 2 building blocks**: entropy-to-rate reductions, degraded Gaussian noise convolution
  and signal identity (`theorem2_degraded_noise_conv`, `theorem2_degraded_channel_signal`), 1D
  Shannon EPI lower bound, conditional variance and cross-correlation bounds, and the relationship
  between `gaussianOuterRegion` and `gaussianOuterRegionLiteral`. The full operational converse
  `gaussianCapacityRegion ⊆ gaussianOuterRegion` is proved in
  `Papers.«arxiv-0812.4985».GaussianConverse`.
-/

public section

noncomputable section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped BigOperators ENNReal Matrix MatrixOrder NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_0812_4985

variable {ιS ιSc : Type*} [Fintype ιS] [DecidableEq ιS] [Fintype ιSc] [DecidableEq ιSc]
variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {P : Measure[m₀] Ω}

/-! ### 1. Lemma 2: Conditional Differential Entropy and Gaussian Optimality -/

/-- **Lemma 2** (`\label{Lemma2}`, `ISIT_ver.tex:197-204`, Thomas 1987 Lemma 1):
among all square-integrable probability measures on $\mathbb{R}^{S \sqcup \widetilde{S}}$ with
positive-definite covariance matrix $K$, finite fiber differential entropies, and integrable
conditional entropy, the jointly Gaussian law $\mathcal{N}(0, K)$ maximizes the conditional
differential entropy $h(X_S \mid X_{\widetilde{S}})$. -/
theorem lemma2_condDiffEntropy_le_gaussian {μ : Measure (EuclideanSpace ℝ (ιS ⊕ ιSc))}
    [IsProbabilityMeasure μ] (hμ : MemLp id 2 μ) (hK : (TauCeti.covMatrix μ).PosDef)
    (hae : ∀ᵐ y ∂(μ.map (blockSplitEquiv ιS ιSc)).fst,
      relDiffEntropy volume ((μ.map (blockSplitEquiv ιS ιSc)).condKernel y) ≠ ⊥)
    (hint : Integrable (fun y ↦
      (relDiffEntropy volume ((μ.map (blockSplitEquiv ιS ιSc)).condKernel y)).toReal)
      (μ.map (blockSplitEquiv ιS ιSc)).fst) :
    condMultivariateDiffEntropy μ ≤
      condMultivariateDiffEntropy (multivariateGaussian 0 (TauCeti.covMatrix μ)) :=
  condMultivariateDiffEntropy_le_multivariateGaussian hμ hK hae hint

/-- **Lemma 2 (finite joint differential entropy form, `ISIT_ver.tex:197-204`)**:
for any square-integrable probability measure $\mu$ on $\mathbb{R}^{S \sqcup \widetilde{S}}$ with
positive-definite covariance matrix $K$ and `multivariateDiffEntropy μ ≠ ⊥`,
$h(X_S \mid X_{\widetilde{S}}) \le h(X_S^* \mid X_{\widetilde{S}}^*)$. -/
theorem lemma2_condDiffEntropy_le_gaussian_of_ne_bot {μ : Measure (EuclideanSpace ℝ (ιS ⊕ ιSc))}
    [IsProbabilityMeasure μ] (hμ : MemLp id 2 μ) (hK : (TauCeti.covMatrix μ).PosDef)
    (hbot : multivariateDiffEntropy μ ≠ ⊥) :
    condMultivariateDiffEntropy μ ≤
      condMultivariateDiffEntropy (multivariateGaussian 0 (TauCeti.covMatrix μ)) :=
  condMultivariateDiffEntropy_le_multivariateGaussian_of_ne_bot hμ hK hbot

/-- **1D specialization of Lemma 2** (`ISIT_ver.tex:297-300, 319-324, 334-340`). -/
theorem lemma2_diffEntropy_le_gaussian_condVar {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h2 : MemLp id 2 μ) (hv : 0 < Var[id; μ]) (hbot : diffEntropy μ ≠ ⊥) :
    (diffEntropy μ).toReal ≤ 2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * Var[id; μ]) := by
  have hle := diffEntropy_le_of_variance_le h2 hv le_rfl
  rw [← EReal.coe_toReal (diffEntropy_ne_top_of_memLp_two h2) hbot, EReal.coe_le_coe_iff] at hle
  exact hle

/-! ### 2. Lemma 3: Conditional Cross-Moment Equality Under Independence -/

/-- **Lemma 3 (Expectation and regression decomposition, `ISIT_ver.tex:214-222`)**. -/
theorem lemma3_expectation_decomp {X₁ X₂ X₁s X₂s Ws Vs : Ω → ℝ} {c : ℝ}
    (hcov : ∫ ω, X₁ ω * X₂ ω ∂P = ∫ ω, X₁s ω * X₂s ω ∂P) (hdecomp : ∀ ω, X₁s ω = Ws ω + c * Vs ω)
    (hWX₂ : Integrable (fun ω ↦ Ws ω * X₂s ω) P) (hVX₂ : Integrable (fun ω ↦ Vs ω * X₂s ω) P)
    (hind : IndepFun Vs X₂s P) (hVs_m : AEStronglyMeasurable Vs P)
    (hX₂s_m : AEStronglyMeasurable X₂s P) (hX₂s_zero : ∫ ω, X₂s ω ∂P = 0) :
    ∫ ω, X₁ ω * X₂ ω ∂P =
        (∫ ω, Ws ω * X₂s ω ∂P) + c * ((∫ ω, Vs ω ∂P) * ∫ ω, X₂s ω ∂P) ∧
      ∫ ω, X₁ ω * X₂ ω ∂P = ∫ ω, Ws ω * X₂s ω ∂P := by
  have hexp : (fun ω ↦ X₁s ω * X₂s ω) = fun ω ↦ Ws ω * X₂s ω + c * (Vs ω * X₂s ω) :=
    funext fun ω ↦ by rw [hdecomp ω]; ring
  have hstep1 : ∫ ω, X₁ ω * X₂ ω ∂P =
      (∫ ω, Ws ω * X₂s ω ∂P) + c * ((∫ ω, Vs ω ∂P) * ∫ ω, X₂s ω ∂P) := by
    rw [hcov, hexp, integral_add hWX₂ (hVX₂.const_mul c), integral_const_mul,
      hind.integral_fun_mul_eq_mul_integral hVs_m hX₂s_m]
  exact ⟨hstep1, by rw [hstep1, hX₂s_zero, mul_zero, mul_zero, add_zero]⟩

/-- Conditional expectation `condExpGiven V f P` of `f` independent of `V` equals `∫ ω, f ω ∂P`. -/
theorem condExpGiven_of_indepFun [IsProbabilityMeasure P] {γ : Type*} [mγ : MeasurableSpace γ]
    {V : Ω → γ} {f : Ω → ℝ} (hV : Measurable V) (hf : Integrable f P) (hind : IndepFun V f P) :
    condExpGiven V f P =ᵐ[P] fun _ ↦ ∫ ω, f ω ∂P := by
  rw [condExpGiven_def]
  refine (ae_eq_condExp_of_forall_setIntegral_eq hV.comap_le hf (fun _ _ _ ↦ integrableOn_const)
    (fun s hs _ ↦ ?_) stronglyMeasurable_const.aestronglyMeasurable).symm
  rw [setIntegral_const, smul_eq_mul]
  exact (Indep.setIntegral_eq_mul hV.comap_le hind hf.aemeasurable hs aestronglyMeasurable_id).symm

private lemma lemma3_condExp_eq_cov_of_decomp [IsProbabilityMeasure P]
    {X₁ X₂ X₁s X₂s Ws Vs : Ω → ℝ} {c : ℝ}
    (hVs : Measurable Vs) (hX₁s : MemLp X₁s 2 P) (hX₂s : MemLp X₂s 2 P)
    (hWs : MemLp Ws 2 P) (hVs2 : MemLp Vs 2 P)
    (hcov : ∫ ω, X₁ ω * X₂ ω ∂P = ∫ ω, X₁s ω * X₂s ω ∂P) (hdecomp : ∀ ω, X₁s ω = Ws ω + c * Vs ω)
    (hind_WX₂ : IndepFun Vs (fun ω ↦ Ws ω * X₂s ω) P) (hind_X₂ : IndepFun Vs X₂s P)
    (hX₂s_zero : ∫ ω, X₂s ω ∂P = 0) :
    condExpGiven Vs (fun ω ↦ X₁s ω * X₂s ω) P =ᵐ[P] (fun _ ↦ ∫ ω, X₁ ω * X₂ ω ∂P) ∧
      condCovGiven Vs X₁s X₂s P =ᵐ[P] (fun _ ↦ ∫ ω, X₁ ω * X₂ ω ∂P) := by
  set mV := (inferInstance : MeasurableSpace ℝ).comap Vs
  have hWX₂_int : Integrable (fun ω ↦ Ws ω * X₂s ω) P := hWs.integrable_mul hX₂s
  have hVX₂_int : Integrable (fun ω ↦ Vs ω * X₂s ω) P := hVs2.integrable_mul hX₂s
  have hX₂_int : Integrable X₂s P := hX₂s.integrable one_le_two
  have hcV_int : Integrable (fun ω ↦ (c * Vs ω) * X₂s ω) P := by
    simpa only [mul_assoc] using hVX₂_int.const_mul c
  have hmean_eq : ∫ ω, X₁ ω * X₂ ω ∂P = ∫ ω, Ws ω * X₂s ω ∂P :=
    (lemma3_expectation_decomp hcov hdecomp hWX₂_int hVX₂_int hind_X₂
      hVs2.aestronglyMeasurable hX₂s.aestronglyMeasurable hX₂s_zero).2
  have hce_WX₂ : P[fun ω ↦ Ws ω * X₂s ω | mV] =ᵐ[P] fun _ ↦ ∫ ω, X₁ ω * X₂ ω ∂P := by
    rw [hmean_eq, ← condExpGiven_def]; exact condExpGiven_of_indepFun hVs hWX₂_int hind_WX₂
  have hce_X₂ : P[X₂s | mV] =ᵐ[P] fun _ ↦ (0 : ℝ) := by
    rw [← hX₂s_zero, ← condExpGiven_def]; exact condExpGiven_of_indepFun hVs hX₂_int hind_X₂
  have hpull : P[fun ω ↦ (c * Vs ω) * X₂s ω | mV] =ᵐ[P] fun ω ↦ (c * Vs ω) * P[X₂s | mV] ω :=
    condExp_mul_of_stronglyMeasurable_left
      (measurable_const.mul (comap_measurable Vs)).stronglyMeasurable hcV_int hX₂_int
  have hsplit : (X₁s * X₂s) = (fun ω ↦ Ws ω * X₂s ω) + fun ω ↦ (c * Vs ω) * X₂s ω := by
    ext ω; dsimp only [Pi.mul_apply, Pi.add_apply]; rw [hdecomp ω]; ring
  have hce_tot : P[X₁s * X₂s | mV] =ᵐ[P] fun _ ↦ ∫ ω, X₁ ω * X₂ ω ∂P := by
    rw [hsplit]
    filter_upwards [condExp_add hWX₂_int hcV_int mV, hce_WX₂, hpull, hce_X₂] with ω h1 h2 h3 h4
    simp only [Pi.add_apply] at h1; rw [h1, h2, h3, h4, mul_zero, add_zero]
  refine ⟨by rw [condExpGiven_def]; exact hce_tot, ?_⟩; rw [condCovGiven_def]
  filter_upwards [condCov_ae_eq_condExp_mul_sub_mul_condExp hVs.comap_le hX₁s hX₂s,
    hce_tot, hce_X₂] with ω h1 h2 h3
  simp only [Pi.sub_apply, Pi.mul_apply] at h1; rw [h1, h2, h3, mul_zero, sub_zero]

private lemma memLp_eval_of_hasLaw_multivariateGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : Ω → EuclideanSpace ℝ ι} {m : EuclideanSpace ℝ ι} {K : Matrix ι ι ℝ}
    (hG : HasLaw G (multivariateGaussian m K) P) (i : ι) :
    MemLp (fun ω ↦ G ω i) 2 P := by
  have hid : MemLp id 2 (multivariateGaussian m K) := IsGaussian.memLp_two_id
  have hG2 : MemLp G 2 P :=
    (memLp_map_measure_iff aestronglyMeasurable_id hG.aemeasurable).mp (hG.map_eq ▸ hid)
  exact hG2.continuousLinearMap_comp (EuclideanSpace.proj (𝕜 := ℝ) i)

private lemma integral_mul_eval_of_hasLaw_multivariateGaussian_zero {ι : Type*} [Fintype ι]
    [DecidableEq ι] {G : Ω → EuclideanSpace ℝ ι} {K : Matrix ι ι ℝ}
    (hK : K.PosSemidef) (hG : HasLaw G (multivariateGaussian 0 K) P) (i j : ι) :
    ∫ ω, G ω i * G ω j ∂P = K i j := by
  let _ := hG.isProbabilityMeasure
  have hid : MemLp id 2 (multivariateGaussian (0 : EuclideanSpace ℝ ι) K) := IsGaussian.memLp_two_id
  have hmap : ∫ ω, G ω i * G ω j ∂P =
      ∫ x : EuclideanSpace ℝ ι, x i * x j ∂multivariateGaussian 0 K := by
    rw [← hG.map_eq, integral_map hG.aemeasurable]
    exact (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.mul
      (EuclideanSpace.proj (𝕜 := ℝ) j).continuous).aestronglyMeasurable)
  rw [hmap]
  have hcov := TauCeti.Probability.covariance_inner_matrix_multivariateGaussian
    (0 : EuclideanSpace ℝ ι) hK (1 : Matrix ι ι ℝ) (1 : Matrix ι ι ℝ)
    (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
  have hmean_i : ∫ x : EuclideanSpace ℝ ι, x i ∂multivariateGaussian 0 K = 0 := by
    simp [TauCeti.Probability.integral_eval_multivariateGaussian]
  have hmean_j : ∫ x : EuclideanSpace ℝ ι, x j ∂multivariateGaussian 0 K = 0 := by
    simp [TauCeti.Probability.integral_eval_multivariateGaussian]
  have hinner_i (x : EuclideanSpace ℝ ι) : ⟪EuclideanSpace.single i (1 : ℝ), x⟫ = x i := by
    simp [PiLp.inner_apply, EuclideanSpace.single]
  have hinner_j (x : EuclideanSpace ℝ ι) : ⟪EuclideanSpace.single j (1 : ℝ), x⟫ = x j := by
    simp [PiLp.inner_apply, EuclideanSpace.single]
  have hpi : MemLp (fun x : EuclideanSpace ℝ ι ↦ x i) 2 (multivariateGaussian 0 K) :=
    hid.continuousLinearMap_comp (EuclideanSpace.proj (𝕜 := ℝ) i)
  have hpj : MemLp (fun x : EuclideanSpace ℝ ι ↦ x j) 2 (multivariateGaussian 0 K) :=
    hid.continuousLinearMap_comp (EuclideanSpace.proj (𝕜 := ℝ) j)
  have hcov_eq : cov[fun x : EuclideanSpace ℝ ι ↦ ⟪EuclideanSpace.single i (1 : ℝ), x⟫,
      fun x : EuclideanSpace ℝ ι ↦ ⟪EuclideanSpace.single j (1 : ℝ), x⟫;
      multivariateGaussian 0 K] =
      ∫ x : EuclideanSpace ℝ ι, x i * x j ∂multivariateGaussian 0 K := by
    simp_rw [hinner_i, hinner_j]
    rw [covariance_eq_sub hpi hpj, hmean_i, hmean_j, mul_zero, sub_zero]
    rfl
  have hrhs : (EuclideanSpace.single i (1 : ℝ)).ofLp ⬝ᵥ
      ((1 : Matrix ι ι ℝ) * K * (1 : Matrix ι ι ℝ).transpose) *ᵥ
        (EuclideanSpace.single j (1 : ℝ)).ofLp = K i j := by
    simp [EuclideanSpace.single, Matrix.mulVec_single]
  have h1 : ∀ z : EuclideanSpace ℝ ι, (1 : Matrix ι ι ℝ).toEuclideanLin z = z := fun z ↦ by
    ext k; simp
  simp_rw [h1] at hcov
  rw [hcov_eq, hrhs] at hcov
  exact hcov

/-- **Lemma 3 (Conditional expectation and covariance form, `ISIT_ver.tex:206-222`)**:
derives the Gaussian linear regression decomposition $X_1^* = W^* + c V^*$ and residual
independence $(W^*, X_2^*) \perp V^*$ directly from the joint Gaussian law
$(X_1^*, X_2^*, V^*) \sim \mathcal{N}(0, K)$ and the independence $X_2 \perp V$ of the zero-mean
variables $(X_1, X_2, V)$ with matching covariance entries. -/
theorem lemma3_condExp_eq_cov [IsProbabilityMeasure P] {X₁ X₂ V X₁s X₂s Vs : Ω → ℝ}
    {K : Matrix (Fin 3) (Fin 3) ℝ} (hK : K.PosSemidef) (hVs : Measurable Vs)
    (hG : HasLaw (fun ω ↦ WithLp.toLp 2 ![X₁s ω, X₂s ω, Vs ω]) (multivariateGaussian 0 K) P)
    (hX₂_m : AEStronglyMeasurable X₂ P) (hV_m : AEStronglyMeasurable V P)
    (hind_X₂V : IndepFun X₂ V P) (hX₂_zero : ∫ ω, X₂ ω ∂P = 0)
    (hcov01 : ∫ ω, X₁ ω * X₂ ω ∂P = K 0 1) (hcov12 : ∫ ω, X₂ ω * V ω ∂P = K 1 2) :
    condExpGiven Vs (fun ω ↦ X₁s ω * X₂s ω) P =ᵐ[P] (fun _ ↦ ∫ ω, X₁ ω * X₂ ω ∂P) ∧
      condCovGiven Vs X₁s X₂s P =ᵐ[P] (fun _ ↦ ∫ ω, X₁ ω * X₂ ω ∂P) := by
  have hK12 : K 1 2 = 0 := by
    rw [← hcov12, hind_X₂V.integral_fun_mul_eq_mul_integral hX₂_m hV_m, hX₂_zero, zero_mul]
  let G : Ω → EuclideanSpace ℝ (Fin 3) := fun ω ↦ WithLp.toLp 2 ![X₁s ω, X₂s ω, Vs ω]
  have hX₁s_lp : MemLp X₁s 2 P := by
    simpa [G] using memLp_eval_of_hasLaw_multivariateGaussian hG 0
  have hX₂s_lp : MemLp X₂s 2 P := by
    simpa [G] using memLp_eval_of_hasLaw_multivariateGaussian hG 1
  have hVs_lp : MemLp Vs 2 P := by
    simpa [G] using memLp_eval_of_hasLaw_multivariateGaussian hG 2
  have hX₂s_zero : ∫ ω, X₂s ω ∂P = 0 := by
    have hmap : ∫ ω, G ω 1 ∂P = ∫ x : EuclideanSpace ℝ (Fin 3), x 1 ∂multivariateGaussian 0 K := by
      rw [← hG.map_eq, integral_map hG.aemeasurable
        (f := fun x : EuclideanSpace ℝ (Fin 3) ↦ x 1)
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.aestronglyMeasurable]
    simpa [G, TauCeti.Probability.integral_eval_multivariateGaussian] using hmap
  have hcov_eq : ∫ ω, X₁ ω * X₂ ω ∂P = ∫ ω, X₁s ω * X₂s ω ∂P := by
    rw [hcov01]
    simpa [G] using (integral_mul_eval_of_hasLaw_multivariateGaussian_zero hK hG 0 1).symm
  let idx : Fin 2 ⊕ Fin 1 → Fin 3 := fun
    | Sum.inl 0 => 0
    | Sum.inl 1 => 1
    | Sum.inr 0 => 2
  let K' : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℝ := K.submatrix idx idx
  let Y : Ω → EuclideanSpace ℝ (Fin 2 ⊕ Fin 1) :=
    fun ω ↦ WithLp.toLp 2 fun k ↦ G ω (idx k)
  have hY_law : HasLaw Y (multivariateGaussian 0 K') P := by
    let f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2 ⊕ Fin 1) :=
      fun x ↦ WithLp.toLp 2 fun k ↦ x (idx k)
    have hf_meas : Measurable f :=
      (WithLp.measurable_toLp 2 _).comp (Measurable.of_eval fun k ↦
        (EuclideanSpace.proj (𝕜 := ℝ) (idx k)).continuous.measurable)
    have hcomp : HasLaw (f ∘ G) ((multivariateGaussian 0 K).map f) P :=
      HasLaw.comp ⟨hf_meas.aemeasurable, rfl⟩ hG
    have hmap := TauCeti.Probability.map_comp_multivariateGaussian
      (0 : EuclideanSpace ℝ (Fin 3)) hK idx
    have hzero : (WithLp.toLp 2 fun k : Fin 2 ⊕ Fin 1 ↦ (0 : EuclideanSpace ℝ (Fin 3)) (idx k)) =
        (0 : EuclideanSpace ℝ (Fin 2 ⊕ Fin 1)) := by ext k; simp
    rw [hzero] at hmap
    simpa only [f, Function.comp_def, Y, K', hmap] using hcomp
  have hind_res := hY_law.indepFun_gaussianResidual
  let A : Matrix (Fin 2) (Fin 1) ℝ :=
    K'.submatrix Sum.inl Sum.inr * (K'.submatrix Sum.inr Sum.inr).covariancePseudoInverse
  let c : ℝ := A 0 0
  let Ws : Ω → ℝ := fun ω ↦ X₁s ω - c * Vs ω
  have hA10 : A 1 0 = 0 := by
    simp [A, Matrix.mul_apply, K', idx, hK12]
  have hres_eq :
      (fun ω ↦ (Ws ω, X₂s ω)) =
        (fun z : EuclideanSpace ℝ (Fin 2) ↦ (z 0, z 1)) ∘
          (fun ω ↦ (EuclideanSpace.sumEquivProd (Y ω)).1 -
            (EuclideanSpace.sumEquivProd (0 : EuclideanSpace ℝ (Fin 2 ⊕ Fin 1))).1 -
            A.toEuclideanLin ((EuclideanSpace.sumEquivProd (Y ω)).2 -
              (EuclideanSpace.sumEquivProd (0 : EuclideanSpace ℝ (Fin 2 ⊕ Fin 1))).2)) := by
    funext ω
    ext <;>
      simp [Ws, c, hA10, Y, G, idx, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  have hVs_eq : Vs = (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) ∘
      (fun ω ↦ (EuclideanSpace.sumEquivProd (Y ω)).2) := by
    funext ω; simp [Y, G, idx]
  have hind_pair : IndepFun (fun ω ↦ (Ws ω, X₂s ω)) Vs P := by
    rw [hres_eq, hVs_eq]
    exact hind_res.comp
      ((EuclideanSpace.proj (0 : Fin 2)).continuous.measurable.prodMk
        (EuclideanSpace.proj (1 : Fin 2)).continuous.measurable)
      (EuclideanSpace.proj (0 : Fin 1)).continuous.measurable
  have hind_WX₂ : IndepFun Vs (fun ω ↦ Ws ω * X₂s ω) P :=
    hind_pair.symm.comp measurable_id (measurable_fst.mul measurable_snd)
  have hind_X₂ : IndepFun Vs X₂s P :=
    hind_pair.symm.comp measurable_id measurable_snd
  have hWs_lp : MemLp Ws 2 P := hX₁s_lp.sub (hVs_lp.const_mul c)
  exact lemma3_condExp_eq_cov_of_decomp hVs hX₁s_lp hX₂s_lp hWs_lp hVs_lp
    hcov_eq (fun ω ↦ by dsimp only [Ws]; ring) hind_WX₂ hind_X₂ hX₂s_zero

/-- **Lemma 3 (Schur-complement conditional covariance entry form, `ISIT_ver.tex:206-212`)**. -/
theorem lemma3_schur_condCov_eq (K : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℝ)
    (hK : K (Sum.inr 0) (Sum.inl 1) = 0) :
    K.gaussianCondCov 0 1 = K (Sum.inl 0) (Sum.inl 1) := by
  rw [Matrix.gaussianCondCov_def]; simp [Matrix.mul_apply, hK]

/-! ### 3. Lemma 4: Counterexample to Literal Statement and Three Sharp Repaired Theorems -/

/-- **Step (d) reverse inequality in Lemma 4 (`ISIT_ver.tex:235`)**. -/
theorem lemma4_step_d_reverse [IsProbabilityMeasure P] {γV γX : Type*}
    [mV : MeasurableSpace γV] [mX : MeasurableSpace γX]
    {Vs : Ω → γV} {X₁s : Ω → γX} {X₂s : Ω → ℝ}
    (hVs : Measurable Vs) (hX₁s : Measurable X₁s) (hX₂s : MemLp X₂s 2 P) :
    ∫ ω, (condExpGiven X₁s X₂s P ω) ^ 2 ∂P ≤
      ∫ ω, (condExpGiven (fun ω ↦ (Vs ω, X₁s ω)) X₂s P ω) ^ 2 ∂P := by
  set m₁ := mX.comap X₁s
  set m₂ := (inferInstance : MeasurableSpace (γV × γX)).comap (fun ω ↦ (Vs ω, X₁s ω))
  have hm₁₂ : m₁ ≤ m₂ :=
    (measurable_snd.comp (comap_measurable (fun ω ↦ (Vs ω, X₁s ω)))).comap_le
  have hm₂ : m₂ ≤ m₀ := (hVs.prodMk hX₁s).comap_le
  set Z := P[X₂s | m₂]; have hZ : MemLp Z 2 P := hX₂s.condExp one_le_two
  have htower : P[Z | m₁] =ᵐ[P] P[X₂s | m₁] := condExp_condExp_of_le hm₁₂ hm₂
  have hpyth := integral_sub_sq_eq_add_sub_condExp_sq hX₁s.comap_le hZ
    (memLp_const (0 : ℝ)) stronglyMeasurable_const.aestronglyMeasurable
  simp only [sub_zero] at hpyth
  have hcong : ∫ ω, (P[Z | m₁] ω) ^ 2 ∂P = ∫ ω, (P[X₂s | m₁] ω) ^ 2 ∂P :=
    integral_congr_ae (htower.mono fun ω hω ↦ by dsimp only; rw [hω])
  rw [condExpGiven_def, condExpGiven_def, ← hcong, hpyth]
  exact le_add_of_nonneg_left (integral_nonneg fun _ ↦ sq_nonneg _)

/-- Product Gaussian measure $\mathcal{N}(0, 1) \otimes \mathcal{N}(0, 1)$ on $\mathbb{R}^2$. -/
def lemma4CounterexampleMeasure : Measure (ℝ × ℝ) := (gaussianReal 0 1).prod (gaussianReal 0 1)

theorem lemma4CounterexampleMeasure_def :
    lemma4CounterexampleMeasure = (gaussianReal 0 1).prod (gaussianReal 0 1) := by rfl

instance instIsProbabilityMeasureLemma4CounterexampleMeasure :
    IsProbabilityMeasure lemma4CounterexampleMeasure := by
  rw [lemma4CounterexampleMeasure_def]; infer_instance

/-- First coordinate $X_2^*(\omega) = \omega_1 \sim \mathcal{N}(0, 1)$. -/
def lemma4X₂s (ω : ℝ × ℝ) : ℝ := ω.1

theorem lemma4X₂s_def : lemma4X₂s = Prod.fst := by rfl

@[simp, grind =]
theorem lemma4X₂s_apply (ω : ℝ × ℝ) : lemma4X₂s ω = ω.1 := by rfl

/-- Second coordinate $V^*(\omega) = \omega_2 \sim \mathcal{N}(0, 1)$. -/
def lemma4Vs (ω : ℝ × ℝ) : ℝ := ω.2

theorem lemma4Vs_def : lemma4Vs = Prod.snd := by rfl

@[simp, grind =]
theorem lemma4Vs_apply (ω : ℝ × ℝ) : lemma4Vs ω = ω.2 := by rfl

/-- Correlated Gaussian variable $X_1^* = \frac{1}{\sqrt{2}} X_2^* + \frac{1}{\sqrt{2}} V^*$. -/
def lemma4X₁s (ω : ℝ × ℝ) : ℝ := (Real.sqrt 2)⁻¹ * ω.1 + (Real.sqrt 2)⁻¹ * ω.2

theorem lemma4X₁s_def :
    lemma4X₁s = fun ω : ℝ × ℝ ↦ (Real.sqrt 2)⁻¹ * ω.1 + (Real.sqrt 2)⁻¹ * ω.2 := by rfl

@[simp, grind =]
theorem lemma4X₁s_apply (ω : ℝ × ℝ) :
    lemma4X₁s ω = (Real.sqrt 2)⁻¹ * ω.1 + (Real.sqrt 2)⁻¹ * ω.2 := by rfl

private lemma lemma4_hasLaw_stdGaussian2 :
    HasLaw (fun ω : ℝ × ℝ ↦ WithLp.toLp 2 ![ω.1, ω.2])
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) (1 : Matrix (Fin 2) (Fin 2) ℝ))
      lemma4CounterexampleMeasure := by
  have hvec : Measurable (fun ω : ℝ × ℝ ↦ ![ω.1, ω.2]) := by
    refine Measurable.of_eval fun i ↦ ?_
    fin_cases i
    · exact measurable_fst
    · exact measurable_snd
  have hmeas : Measurable (fun ω : ℝ × ℝ ↦ WithLp.toLp 2 ![ω.1, ω.2]) :=
    (WithLp.measurable_toLp 2 _).comp hvec
  refine ⟨hmeas.aemeasurable, ?_⟩
  rw [TauCeti.Probability.multivariateGaussian_one_eq_map_pi]
  have hpi : Measure.pi (fun i : Fin 2 ↦ gaussianReal ((0 : EuclideanSpace ℝ (Fin 2)) i) 1) =
      lemma4CounterexampleMeasure.map (fun ω : ℝ × ℝ ↦ ![ω.1, ω.2]) := by
    rw [lemma4CounterexampleMeasure_def]
    have heq : (fun ω : ℝ × ℝ ↦ ![ω.1, ω.2]) = (MeasurableEquiv.finTwoArrow (α := ℝ)).symm := by
      funext ω; ext i; fin_cases i <;> rfl
    rw [heq]
    refine Measure.pi_eq fun s hs ↦ ?_
    rw [Measure.map_apply (MeasurableEquiv.finTwoArrow (α := ℝ)).symm.measurable
      (MeasurableSet.univ_pi hs)]
    have hpre : (MeasurableEquiv.finTwoArrow (α := ℝ)).symm ⁻¹' Set.univ.pi s = s 0 ×ˢ s 1 := by
      ext ⟨x, y⟩
      simp [MeasurableEquiv.finTwoArrow, Fin.forall_fin_two]
    rw [hpre, Measure.prod_prod, Fin.prod_univ_two]
    simp
  rw [hpi, Measure.map_map (WithLp.measurable_toLp 2 _) hvec]
  rfl

private lemma lemma4_gaussian_moments {f : ℝ × ℝ → ℝ} (hf : Measurable f)
    (hm : lemma4CounterexampleMeasure.map f = gaussianReal 0 1) :
    MemLp f 2 lemma4CounterexampleMeasure ∧
      ∫ ω, f ω ∂lemma4CounterexampleMeasure = 0 ∧
      ∫ ω, (f ω) ^ 2 ∂lemma4CounterexampleMeasure = 1 := by
  have hlp := memLp_id_gaussianReal (μ := (0 : ℝ)) (v := (1 : ℝ≥0)) 2
  rw [← hm, memLp_map_measure_iff aestronglyMeasurable_id hf.aemeasurable] at hlp
  have hmean := integral_map hf.aemeasurable (f := fun x : ℝ ↦ x) aestronglyMeasurable_id
    (μ := lemma4CounterexampleMeasure)
  rw [hm, integral_id_gaussianReal] at hmean
  have hsq := integral_map hf.aemeasurable (f := fun x : ℝ ↦ x ^ 2)
    ((continuous_pow 2).aestronglyMeasurable) (μ := lemma4CounterexampleMeasure)
  rw [hm, TauCeti.Probability.integral_sq_gaussianReal] at hsq
  exact ⟨hlp, hmean.symm, by simpa using hsq.symm⟩

/-- Exact conditional expectation $\mathbb{E}[X_2^* \mid X_1^*] = \frac{1}{\sqrt{2}} X_1^*$ a.e.
for the Lemma 4 counterexample distribution. -/
theorem lemma4_condExp_X₂s_given_X₁s :
    condExpGiven lemma4X₁s lemma4X₂s lemma4CounterexampleMeasure =ᵐ[lemma4CounterexampleMeasure]
      fun ω ↦ (Real.sqrt 2)⁻¹ * lemma4X₁s ω := by
  set P := lemma4CounterexampleMeasure
  set c : ℝ := (Real.sqrt 2)⁻¹
  have hc2 : c ^ 2 = 2⁻¹ := by dsimp only [c]; rw [inv_pow, Real.sq_sqrt (by norm_num)]
  let U : ℝ × ℝ → ℝ := fun ω ↦ c * ω.1 - c * ω.2
  have hX₁_m : Measurable lemma4X₁s := by
    rw [lemma4X₁s_def]; fun_prop
  have hU_m : Measurable U := by fun_prop
  let L : Matrix (Fin 2) (Fin 2) ℝ := !![c, c; c, -c]
  have hL_orth : L * (1 : Matrix (Fin 2) (Fin 2) ℝ) * L.transpose = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [L, Matrix.mul_apply, Fin.sum_univ_two] <;> linarith [hc2]
  have hLU_law : HasLaw (fun ω : ℝ × ℝ ↦ WithLp.toLp 2 ![lemma4X₁s ω, U ω])
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) (1 : Matrix (Fin 2) (Fin 2) ℝ)) P := by
    have hcomp := HasLaw.comp
      ⟨(L.toEuclideanLin.continuous_of_finiteDimensional.measurable.add_const
        (0 : EuclideanSpace ℝ (Fin 2))).aemeasurable, rfl⟩
      lemma4_hasLaw_stdGaussian2
    have hmap := TauCeti.Probability.map_affine_multivariateGaussian
      (0 : EuclideanSpace ℝ (Fin 2)) (Matrix.PosDef.one (n := Fin 2)).posSemidef L 0
    rw [map_zero, add_zero, hL_orth] at hmap
    rw [hmap] at hcomp
    have hfun : ((fun x : EuclideanSpace ℝ (Fin 2) ↦ L.toEuclideanLin x + 0) ∘
        fun ω : ℝ × ℝ ↦ WithLp.toLp 2 ![ω.1, ω.2]) =
        fun ω : ℝ × ℝ ↦ WithLp.toLp 2 ![lemma4X₁s ω, U ω] := by
      funext ω; ext i; fin_cases i
      · simp [L, U, c, lemma4X₁s_apply, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_two]
      · simp [L, U, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_two]
        ring
    rwa [hfun] at hcomp
  let idx : Fin 1 ⊕ Fin 1 → Fin 2 := fun
    | Sum.inl 0 => 0
    | Sum.inr 0 => 1
  have hLU_split : HasLaw (fun ω : ℝ × ℝ ↦ WithLp.toLp 2 fun k : Fin 1 ⊕ Fin 1 ↦
      (WithLp.toLp 2 ![lemma4X₁s ω, U ω]) (idx k))
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1))
        ((1 : Matrix (Fin 2) (Fin 2) ℝ).submatrix idx idx)) P := by
    let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) :=
      fun x ↦ WithLp.toLp 2 fun k ↦ x (idx k)
    have hf_m : Measurable f := (WithLp.measurable_toLp 2 _).comp
      (Measurable.of_eval fun k ↦ (EuclideanSpace.proj (𝕜 := ℝ) (idx k)).continuous.measurable)
    have hc := HasLaw.comp ⟨hf_m.aemeasurable, rfl⟩ hLU_law
    have hm := TauCeti.Probability.map_comp_multivariateGaussian
      (0 : EuclideanSpace ℝ (Fin 2)) (Matrix.PosDef.one (n := Fin 2)).posSemidef idx
    have hz : (WithLp.toLp 2 fun k : Fin 1 ⊕ Fin 1 ↦
        (0 : EuclideanSpace ℝ (Fin 2)) (idx k)) = 0 := by
      ext k; simp
    rw [hz] at hm
    simpa only [f, Function.comp_def, hm] using hc
  have hind_XU : IndepFun lemma4X₁s U P := by
    have h12 : ((1 : Matrix (Fin 2) (Fin 2) ℝ).submatrix idx idx).submatrix
        Sum.inl Sum.inr = 0 := by
      ext i j; fin_cases i; fin_cases j; simp [idx]
    have hres := hLU_split.indepFun_gaussianResidual
    have heq1 : lemma4X₁s = (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) ∘
        (fun ω ↦ (EuclideanSpace.sumEquivProd (WithLp.toLp 2 fun k : Fin 1 ⊕ Fin 1 ↦
          (WithLp.toLp 2 ![lemma4X₁s ω, U ω]) (idx k))).1 -
          (EuclideanSpace.sumEquivProd (0 : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1))).1 -
          (((1 : Matrix (Fin 2) (Fin 2) ℝ).submatrix idx idx).submatrix Sum.inl Sum.inr *
            (((1 : Matrix (Fin 2) (Fin 2) ℝ).submatrix idx idx).submatrix
              Sum.inr Sum.inr).covariancePseudoInverse).toEuclideanLin
            ((EuclideanSpace.sumEquivProd (WithLp.toLp 2 fun k : Fin 1 ⊕ Fin 1 ↦
              (WithLp.toLp 2 ![lemma4X₁s ω, U ω]) (idx k))).2 -
              (EuclideanSpace.sumEquivProd (0 : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1))).2)) := by
      funext ω; simp [h12, idx]
    have heq2 : U = (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) ∘
        (fun ω ↦ (EuclideanSpace.sumEquivProd (WithLp.toLp 2 fun k : Fin 1 ⊕ Fin 1 ↦
          (WithLp.toLp 2 ![lemma4X₁s ω, U ω]) (idx k))).2) := by
      funext ω; simp [idx]
    rw [heq1, heq2]
    exact hres.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.measurable
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.measurable
  have hmap_X₁ : P.map lemma4X₁s = gaussianReal 0 1 := by
    change ((gaussianReal 0 1).prod (gaussianReal 0 1)).map (fun ω ↦ c * ω.1 + c * ω.2) = _
    exact gaussianReal_map_linear_combination c c (by linarith [hc2])
  have hmap_U : P.map U = gaussianReal 0 1 := by
    have hUeq : U = fun ω ↦ c * ω.1 + (-c) * ω.2 := funext fun ω ↦ by dsimp only [U]; ring
    rw [hUeq]
    exact gaussianReal_map_linear_combination c (-c) (by nlinarith [hc2])
  obtain ⟨hlp_X₁, _, _⟩ := lemma4_gaussian_moments hX₁_m hmap_X₁
  obtain ⟨hlp_U, hmean_U, _⟩ := lemma4_gaussian_moments hU_m hmap_U
  set mX₁ := (inferInstance : MeasurableSpace ℝ).comap lemma4X₁s
  have hsplit : lemma4X₂s = (fun ω ↦ c * lemma4X₁s ω) + fun ω ↦ c * U ω := by
    ext ω; dsimp only [Pi.add_apply, U]; rw [lemma4X₂s_apply, lemma4X₁s_apply]
    change ω.1 = c * (c * ω.1 + c * ω.2) + c * (c * ω.1 - c * ω.2)
    calc ω.1 = (2 * c ^ 2) * ω.1 := by rw [hc2]; norm_num
      _ = c * (c * ω.1 + c * ω.2) + c * (c * ω.1 - c * ω.2) := by ring
  have hce_cX₁ : P[fun ω ↦ c * lemma4X₁s ω | mX₁] = fun ω ↦ c * lemma4X₁s ω :=
    condExp_of_stronglyMeasurable hX₁_m.comap_le
      (measurable_const.mul (comap_measurable lemma4X₁s)).stronglyMeasurable
      ((hlp_X₁.const_mul c).integrable one_le_two)
  have hce_cU : P[fun ω ↦ c * U ω | mX₁] =ᵐ[P] fun _ ↦ (0 : ℝ) := by
    have h0 : ∫ ω, c * U ω ∂P = 0 := by rw [integral_const_mul, hmean_U, mul_zero]
    rw [← h0, ← condExpGiven_def]
    exact condExpGiven_of_indepFun hX₁_m ((hlp_U.const_mul c).integrable one_le_two)
      (hind_XU.comp measurable_id (measurable_const_mul c))
  rw [condExpGiven_def, hsplit]
  filter_upwards [condExp_add ((hlp_X₁.const_mul c).integrable one_le_two)
    ((hlp_U.const_mul c).integrable one_le_two) mX₁, hce_cU] with ω h1 h2
  simp only [Pi.add_apply] at h1; rw [h1, hce_cX₁, h2, add_zero]

/-- Exact conditional second moment
$\mathbb{E}[(X_1^*)^2 \mid V^*] = \frac{1}{2} + \frac{1}{2}(V^*)^2$ a.e. for the Lemma 4
counterexample distribution. -/
theorem lemma4_condExp_X₁s_sq_given_Vs :
    condExpGiven lemma4Vs (fun ω ↦ (lemma4X₁s ω) ^ 2) lemma4CounterexampleMeasure
      =ᵐ[lemma4CounterexampleMeasure] fun ω ↦ 2⁻¹ + 2⁻¹ * (lemma4Vs ω) ^ 2 := by
  set P := lemma4CounterexampleMeasure
  set c : ℝ := (Real.sqrt 2)⁻¹
  have hc2 : c ^ 2 = 2⁻¹ := by dsimp only [c]; rw [inv_pow, Real.sq_sqrt (by norm_num)]
  have hX₂_m : Measurable lemma4X₂s := by rw [lemma4X₂s_def]; exact measurable_fst
  have hV_m : Measurable lemma4Vs := by rw [lemma4Vs_def]; exact measurable_snd
  have hmap_X₂ : P.map lemma4X₂s = gaussianReal 0 1 := by
    change ((gaussianReal 0 1).prod (gaussianReal 0 1)).map Prod.fst = _; simp
  have hmap_V : P.map lemma4Vs = gaussianReal 0 1 := by
    change ((gaussianReal 0 1).prod (gaussianReal 0 1)).map Prod.snd = _; simp
  have hind : IndepFun lemma4X₂s lemma4Vs P := by
    rw [indepFun_iff_map_prod_eq_prod_map_map hX₂_m.aemeasurable hV_m.aemeasurable, hmap_X₂, hmap_V,
      show (fun ω : ℝ × ℝ ↦ (lemma4X₂s ω, lemma4Vs ω)) = id from rfl, Measure.map_id]; rfl
  obtain ⟨hlp_X₂, hmean_X₂, hsq_X₂⟩ := lemma4_gaussian_moments hX₂_m hmap_X₂
  obtain ⟨hlp_V, _, _⟩ := lemma4_gaussian_moments hV_m hmap_V
  have h1_int : Integrable (fun ω ↦ (2⁻¹ : ℝ) * (lemma4X₂s ω) ^ 2) P :=
    (hlp_X₂.integrable_sq).const_mul 2⁻¹
  have h2_int : Integrable (fun ω ↦ lemma4Vs ω * lemma4X₂s ω) P := hlp_V.integrable_mul hlp_X₂
  have h3_int : Integrable (fun ω ↦ (2⁻¹ : ℝ) * (lemma4Vs ω) ^ 2) P :=
    (hlp_V.integrable_sq).const_mul 2⁻¹
  have hexp : (fun ω ↦ (lemma4X₁s ω) ^ 2) =
      ((fun ω ↦ (2⁻¹ : ℝ) * (lemma4X₂s ω) ^ 2) + fun ω ↦ lemma4Vs ω * lemma4X₂s ω) +
        fun ω ↦ (2⁻¹ : ℝ) * (lemma4Vs ω) ^ 2 := by
    ext ω; simp only [Pi.add_apply, lemma4X₁s_apply, lemma4X₂s_apply, lemma4Vs_apply]
    change (c * ω.1 + c * ω.2) ^ 2 = 2⁻¹ * ω.1 ^ 2 + ω.2 * ω.1 + 2⁻¹ * ω.2 ^ 2
    have : 2 * c ^ 2 = 1 := by linarith [hc2]
    nlinarith [hc2]
  set mV := (inferInstance : MeasurableSpace ℝ).comap lemma4Vs
  have hce1 : P[fun ω ↦ (2⁻¹ : ℝ) * (lemma4X₂s ω) ^ 2 | mV] =ᵐ[P] fun _ ↦ (2⁻¹ : ℝ) := by
    have hint1 : ∫ ω, (2⁻¹ : ℝ) * (lemma4X₂s ω) ^ 2 ∂P = 2⁻¹ := by
      rw [integral_const_mul, hsq_X₂, mul_one]
    have hraw := condExpGiven_of_indepFun hV_m h1_int
      (hind.symm.comp measurable_id ((measurable_id.pow_const 2).const_mul 2⁻¹))
    rw [condExpGiven_def, hint1] at hraw
    exact hraw
  have hce_X₂ : P[lemma4X₂s | mV] =ᵐ[P] fun _ ↦ (0 : ℝ) := by
    rw [← hmean_X₂, ← condExpGiven_def]
    exact condExpGiven_of_indepFun hV_m (hlp_X₂.integrable one_le_two) hind.symm
  have hce2 : P[fun ω ↦ lemma4Vs ω * lemma4X₂s ω | mV] =ᵐ[P] fun _ ↦ (0 : ℝ) := by
    have hpull := condExp_mul_of_stronglyMeasurable_left
      (comap_measurable lemma4Vs).stronglyMeasurable h2_int (hlp_X₂.integrable one_le_two)
    filter_upwards [hpull, hce_X₂] with ω h1 h2
    change P[lemma4Vs * lemma4X₂s | mV] ω = 0
    rw [h1, Pi.mul_apply, h2, mul_zero]
  have hce3 : P[fun ω ↦ (2⁻¹ : ℝ) * (lemma4Vs ω) ^ 2 | mV] =
      fun ω ↦ (2⁻¹ : ℝ) * (lemma4Vs ω) ^ 2 :=
    condExp_of_stronglyMeasurable hV_m.comap_le
      (((comap_measurable lemma4Vs).pow_const 2).const_mul 2⁻¹).stronglyMeasurable h3_int
  rw [condExpGiven_def, hexp]
  filter_upwards [condExp_add (h1_int.add h2_int) h3_int mV, condExp_add h1_int h2_int mV,
    hce1, hce2] with ω ha hb h1 h2
  simp only [Pi.add_apply] at ha hb
  rw [ha, hb, h1, h2, hce3, add_zero]

/-- **Counterexample to the literal conditional-variance reading of Lemma 4**
(`ISIT_ver.tex:224-237`), stated directly in terms of `condExpGiven lemma4X₁s lemma4X₂s P`. -/
theorem lemma4_literal_condVar_counterexample :
    let P := lemma4CounterexampleMeasure
    IndepFun lemma4X₂s lemma4Vs P ∧
      P.map lemma4X₂s = gaussianReal 0 1 ∧ P.map lemma4Vs = gaussianReal 0 1 ∧
      P.map lemma4X₁s = gaussianReal 0 1 ∧
      ∫ ω, lemma4X₁s ω * lemma4X₂s ω ∂P = (Real.sqrt 2)⁻¹ ∧
      condCovGiven lemma4Vs lemma4X₁s lemma4X₂s P =ᵐ[P] (fun _ ↦ (Real.sqrt 2)⁻¹) ∧
      ∫ ω, condVarGiven lemma4Vs lemma4X₁s P ω ∂P = 1 / 2 ∧
      ∫ ω, (condExpGiven lemma4X₁s lemma4X₂s P ω) ^ 2 ∂P = 1 / 2 ∧
      Real.sqrt (∫ ω, condVarGiven lemma4Vs lemma4X₁s P ω ∂P) *
          Real.sqrt (∫ ω, (condExpGiven lemma4X₁s lemma4X₂s P ω) ^ 2 ∂P) <
        ∫ ω, lemma4X₁s ω * lemma4X₂s ω ∂P := by
  dsimp only; set P := lemma4CounterexampleMeasure; set c : ℝ := (Real.sqrt 2)⁻¹
  have hc2 : c ^ 2 = 2⁻¹ := by dsimp only [c]; rw [inv_pow, Real.sq_sqrt (by norm_num)]
  have hX₂_m : Measurable lemma4X₂s := by rw [lemma4X₂s_def]; exact measurable_fst
  have hV_m : Measurable lemma4Vs := by rw [lemma4Vs_def]; exact measurable_snd
  have hX₁_m : Measurable lemma4X₁s := by rw [lemma4X₁s_def]; fun_prop
  have hmap_X₂ : P.map lemma4X₂s = gaussianReal 0 1 := by
    change ((gaussianReal 0 1).prod (gaussianReal 0 1)).map Prod.fst = _; simp
  have hmap_V : P.map lemma4Vs = gaussianReal 0 1 := by
    change ((gaussianReal 0 1).prod (gaussianReal 0 1)).map Prod.snd = _; simp
  have hind : IndepFun lemma4X₂s lemma4Vs P := by
    rw [indepFun_iff_map_prod_eq_prod_map_map hX₂_m.aemeasurable hV_m.aemeasurable, hmap_X₂, hmap_V,
      show (fun ω : ℝ × ℝ ↦ (lemma4X₂s ω, lemma4Vs ω)) = id from rfl, Measure.map_id]; rfl
  have hmap_X₁ : P.map lemma4X₁s = gaussianReal 0 1 :=
    gaussianReal_map_linear_combination c c (by linarith [hc2])
  obtain ⟨hlp_X₂, hmean_X₂, hsq_X₂⟩ := lemma4_gaussian_moments hX₂_m hmap_X₂
  obtain ⟨hlp_V, _, _⟩ := lemma4_gaussian_moments hV_m hmap_V
  obtain ⟨hlp_X₁, _, hsq_X₁⟩ := lemma4_gaussian_moments hX₁_m hmap_X₁
  have hWX₂_val : ∫ ω, (c * lemma4X₂s ω) * lemma4X₂s ω ∂P = c := by
    have hrew : (fun ω ↦ (c * lemma4X₂s ω) * lemma4X₂s ω) = fun ω ↦ c * (lemma4X₂s ω) ^ 2 :=
      funext fun ω ↦ by ring
    rw [hrew, integral_const_mul, hsq_X₂, mul_one]
  have hcross : ∫ ω, lemma4X₁s ω * lemma4X₂s ω ∂P = c := by
    rw [(lemma3_expectation_decomp (X₁ := lemma4X₁s) (X₂ := lemma4X₂s) (X₁s := lemma4X₁s)
      (X₂s := lemma4X₂s) (Ws := fun ω ↦ c * lemma4X₂s ω) (Vs := lemma4Vs) (c := c) rfl
      (fun _ ↦ rfl) ((hlp_X₂.const_mul c).integrable_mul hlp_X₂) (hlp_V.integrable_mul hlp_X₂)
      hind.symm hlp_V.aestronglyMeasurable hlp_X₂.aestronglyMeasurable hmean_X₂).2, hWX₂_val]
  have hind_sq : IndepFun lemma4Vs (fun ω ↦ (c * lemma4X₂s ω) * lemma4X₂s ω) P :=
    hind.symm.comp measurable_id (by fun_prop : Measurable fun x : ℝ ↦ (c * x) * x)
  have hcov_ae : condCovGiven lemma4Vs lemma4X₁s lemma4X₂s P =ᵐ[P] fun _ ↦ c := by
    rw [← hcross]
    exact (lemma3_condExp_eq_cov_of_decomp (X₁ := lemma4X₁s) (X₂ := lemma4X₂s) hV_m hlp_X₁ hlp_X₂
      (hlp_X₂.const_mul c) hlp_V rfl (fun _ ↦ rfl) hind_sq hind.symm hmean_X₂).2
  set mV := (inferInstance : MeasurableSpace ℝ).comap lemma4Vs
  have hce_X₁_V : condExpGiven lemma4Vs lemma4X₁s P =ᵐ[P] fun ω ↦ c * lemma4Vs ω := by
    have h0 : ∫ ω, c * lemma4X₂s ω ∂P = 0 := by rw [integral_const_mul, hmean_X₂, mul_zero]
    have hce_cX₂ : P[fun ω ↦ c * lemma4X₂s ω | mV] =ᵐ[P] fun _ ↦ (0 : ℝ) := by
      rw [← h0, ← condExpGiven_def]
      exact condExpGiven_of_indepFun hV_m ((hlp_X₂.const_mul c).integrable one_le_two)
        (hind.symm.comp measurable_id (measurable_const_mul c))
    have hce_cV : P[fun ω ↦ c * lemma4Vs ω | mV] = fun ω ↦ c * lemma4Vs ω :=
      condExp_of_stronglyMeasurable hV_m.comap_le
        (measurable_const.mul (comap_measurable lemma4Vs)).stronglyMeasurable
        ((hlp_V.const_mul c).integrable one_le_two)
    have hadd : lemma4X₁s = (fun ω ↦ c * lemma4X₂s ω) + fun ω ↦ c * lemma4Vs ω := rfl
    rw [condExpGiven_def, hadd]
    filter_upwards [condExp_add ((hlp_X₂.const_mul c).integrable one_le_two)
      ((hlp_V.const_mul c).integrable one_le_two) mV, hce_cX₂] with ω h1 h2
    simp only [Pi.add_apply] at h1; rw [h1, h2, hce_cV, zero_add]
  have hvar_V : ∫ ω, condVarGiven lemma4Vs lemma4X₁s P ω ∂P = 1 / 2 := by
    rw [integral_condVarGiven hV_m]
    have hcongr : ∫ ω, (lemma4X₁s ω - condExpGiven lemma4Vs lemma4X₁s P ω) ^ 2 ∂P =
        ∫ ω, c ^ 2 * (lemma4X₂s ω) ^ 2 ∂P :=
      integral_congr_ae (hce_X₁_V.mono fun ω hω ↦ by
        dsimp only at hω ⊢; rw [hω, lemma4X₁s_apply, lemma4X₂s_apply, lemma4Vs_apply]; ring)
    rw [hcongr, integral_const_mul, hsq_X₂, hc2]; norm_num
  have hproj_X₁ : ∫ ω, (condExpGiven lemma4X₁s lemma4X₂s P ω) ^ 2 ∂P = 1 / 2 := by
    have hcongr : ∫ ω, (condExpGiven lemma4X₁s lemma4X₂s P ω) ^ 2 ∂P =
        ∫ ω, c ^ 2 * (lemma4X₁s ω) ^ 2 ∂P :=
      integral_congr_ae (lemma4_condExp_X₂s_given_X₁s.mono fun ω hω ↦ by
        dsimp only at hω ⊢; rw [hω]; ring)
    rw [hcongr, integral_const_mul, hsq_X₁, hc2]; norm_num
  refine ⟨hind, hmap_X₂, hmap_V, hmap_X₁, hcross, hcov_ae, hvar_V, hproj_X₁, ?_⟩
  rw [hvar_V, hproj_X₁, hcross, Real.mul_self_sqrt (by norm_num), div_eq_mul_inv, one_mul]
  refine inv_strictAnti₀ (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)) ?_
  rw [← sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; exact sqrt_lt_sqrt (by norm_num) (by norm_num)

/-- **Counterexample to the literal conditional second-moment reading of Lemma 4**
(`ISIT_ver.tex:224-237`): on the positive-measure event $\{|V^*| < 1\}$,
$\mathbb{E}[(X_1^*)^2 \mid V^*] = \frac{1}{2} + \frac{1}{2}(V^*)^2 < 1$, so the literal pointwise
inequality $\mathbb{E}[X_1^* X_2^* \mid V^*] \le
\sqrt{\mathbb{E}[(X_1^*)^2 \mid V^*]}\,\sqrt{\mathbb{E}[\mathbb{E}[X_2^* \mid X_1^*]^2]}$
fails strictly with positive probability. -/
theorem lemma4_literal_secondMoment_counterexample :
    let P := lemma4CounterexampleMeasure
    ¬ (∀ᵐ ω ∂P,
        condExpGiven lemma4Vs (fun ω ↦ lemma4X₁s ω * lemma4X₂s ω) P ω ≤
          Real.sqrt (condExpGiven lemma4Vs (fun ω ↦ (lemma4X₁s ω) ^ 2) P ω) *
            Real.sqrt (∫ ω', (condExpGiven lemma4X₁s lemma4X₂s P ω') ^ 2 ∂P)) := by
  dsimp only
  set P := lemma4CounterexampleMeasure
  set c : ℝ := (Real.sqrt 2)⁻¹
  have hmain := lemma4_literal_condVar_counterexample
  have hproj : ∫ ω', (condExpGiven lemma4X₁s lemma4X₂s P ω') ^ 2 ∂P = 1 / 2 :=
    hmain.2.2.2.2.2.2.2.1
  have hX₂_m : Measurable lemma4X₂s := by rw [lemma4X₂s_def]; exact measurable_fst
  have hV_m : Measurable lemma4Vs := by rw [lemma4Vs_def]; exact measurable_snd
  have hX₁_m : Measurable lemma4X₁s := by rw [lemma4X₁s_def]; fun_prop
  obtain ⟨hlp_X₂, hmean_X₂, _⟩ := lemma4_gaussian_moments hX₂_m hmain.2.1
  obtain ⟨hlp_V, _, _⟩ := lemma4_gaussian_moments hV_m hmain.2.2.1
  obtain ⟨hlp_X₁, _, _⟩ := lemma4_gaussian_moments hX₁_m hmain.2.2.2.1
  have hind_sq : IndepFun lemma4Vs (fun ω ↦ (c * lemma4X₂s ω) * lemma4X₂s ω) P :=
    hmain.1.symm.comp measurable_id (by fun_prop : Measurable fun x : ℝ ↦ (c * x) * x)
  have hce_cross : condExpGiven lemma4Vs (fun ω ↦ lemma4X₁s ω * lemma4X₂s ω) P =ᵐ[P] fun _ ↦ c := by
    have h := (lemma3_condExp_eq_cov_of_decomp (X₁ := lemma4X₁s) (X₂ := lemma4X₂s) hV_m hlp_X₁
      hlp_X₂ (hlp_X₂.const_mul c) hlp_V rfl (fun _ ↦ rfl) hind_sq hmain.1.symm hmean_X₂).1
    rw [hmain.2.2.2.2.1] at h; exact h
  have hce_sq := lemma4_condExp_X₁s_sq_given_Vs
  have hpos_event : 0 < P {ω | |lemma4Vs ω| < 1} := by
    have hpre : {ω : ℝ × ℝ | |lemma4Vs ω| < 1} = lemma4Vs ⁻¹' Set.Ioo (-1 : ℝ) 1 := by
      ext ω; simp [abs_lt]
    rw [hpre, ← Measure.map_apply hV_m measurableSet_Ioo, hmain.2.2.1,
      gaussianReal_of_var_ne_zero 0 (one_ne_zero : (1 : ℝ≥0) ≠ 0),
      withDensity_apply _ measurableSet_Ioo]
    refine (lintegral_pos_iff_support (measurable_gaussianPDF 0 1)).mpr ?_
    have hsupp : Function.support (gaussianPDF (0 : ℝ) 1) = Set.univ := by
      ext x
      simp
    rw [hsupp, Measure.restrict_apply_univ, Real.volume_Ioo]
    simp
  intro hineq
  have hbad : ∀ᵐ ω ∂P, ¬ (|lemma4Vs ω| < 1) := by
    filter_upwards [hineq, hce_cross, hce_sq] with ω hle hcr hsq hlt
    rw [hcr, hsq, hproj] at hle
    have hv2 : (lemma4Vs ω) ^ 2 < 1 := by
      rw [← sq_abs]; exact (sq_lt_one_iff₀ (abs_nonneg _)).mpr hlt
    have hlt1 : (2⁻¹ : ℝ) + 2⁻¹ * (lemma4Vs ω) ^ 2 < 1 := by linarith
    have hsqrt_lt : Real.sqrt ((2⁻¹ : ℝ) + 2⁻¹ * (lemma4Vs ω) ^ 2) < 1 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by positivity) hlt1
    have hsqrt_half_pos : 0 < Real.sqrt (1 / 2 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
    have hprod_lt : Real.sqrt ((2⁻¹ : ℝ) + 2⁻¹ * (lemma4Vs ω) ^ 2) * Real.sqrt (1 / 2 : ℝ) <
        1 * Real.sqrt (1 / 2 : ℝ) := mul_lt_mul_of_pos_right hsqrt_lt hsqrt_half_pos
    have hc_eq : c = Real.sqrt (1 / 2 : ℝ) := by
      dsimp only [c]; rw [one_div, Real.sqrt_inv]
    linarith
  have hzero : P {ω | |lemma4Vs ω| < 1} = 0 := by
    rw [ae_iff] at hbad
    simpa only [Classical.not_not] using hbad
  exact hpos_event.ne' hzero

private lemma integral_mul_le_sqrt_mul_sqrt {A B : Ω → ℝ} (hA : MemLp A 2 P) (hB : MemLp B 2 P) :
    ∫ ω, A ω * B ω ∂P ≤ Real.sqrt (∫ ω, (A ω) ^ 2 ∂P) * Real.sqrt (∫ ω, (B ω) ^ 2 ∂P) := by
  have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hA hB
  have hle : ∫ ω, A ω * B ω ∂P ≤ Real.sqrt ((∫ ω, A ω * B ω ∂P) ^ 2) := by
    rw [Real.sqrt_sq_eq_abs]; exact le_abs_self _
  exact hle.trans ((Real.sqrt_le_sqrt hcs).trans_eq
    (Real.sqrt_mul (integral_nonneg fun _ ↦ sq_nonneg _) _))

/-- **Lemma 4 (Third sharp repaired version — conditioning on $U$, `ISIT_ver.tex:296-316`)**. -/
theorem lemma4_repaired_auxiliary_U [IsProbabilityMeasure P] {γU γV : Type*}
    [MeasurableSpace γU] [MeasurableSpace γV] {U : Ω → γU} {V : Ω → γV} {X₁ X₂ : Ω → ℝ}
    (hV : Measurable V) (hX₁ : MemLp X₁ 2 P) (hX₂ : MemLp X₂ 2 P)
    (hX₂_V : condExpGiven V X₂ P =ᵐ[P] 0)
    (horth_U : ∫ ω, (X₁ ω - condExpGiven V X₁ P ω) * (X₂ ω - condExpGiven U X₂ P ω) ∂P = 0) :
    ∫ ω, X₁ ω * X₂ ω ∂P =
        ∫ ω, (X₁ ω - condExpGiven V X₁ P ω) * condExpGiven U X₂ P ω ∂P ∧
      ∫ ω, X₁ ω * X₂ ω ∂P ≤
        Real.sqrt (∫ ω, condVarGiven V X₁ P ω ∂P) *
          Real.sqrt (∫ ω, (condExpGiven U X₂ P ω) ^ 2 ∂P) := by
  have hEX₁ : MemLp (condExpGiven V X₁ P) 2 P := by
    rw [condExpGiven_def]; exact hX₁.condExp one_le_two
  have hres₁ : MemLp (fun ω ↦ X₁ ω - condExpGiven V X₁ P ω) 2 P := hX₁.sub hEX₁
  have hEX₂ : MemLp (condExpGiven U X₂ P) 2 P := by
    rw [condExpGiven_def]; exact hX₂.condExp one_le_two
  obtain ⟨g₁, hg₁_m, hg₁_eq⟩ := exists_measurable_condExpGiven V X₁ P
  have horth₁ := integral_comp_mul_sub_condExpGiven_eq_zero hV hX₂ hg₁_m (hg₁_eq ▸ hEX₁)
  have h1_int : Integrable (fun ω ↦ condExpGiven V X₁ P ω * X₂ ω) P := hEX₁.integrable_mul hX₂
  have h2_int : Integrable (fun ω ↦ condExpGiven V X₁ P ω * condExpGiven V X₂ P ω) P :=
    hEX₁.integrable_mul (by rw [condExpGiven_def]; exact hX₂.condExp one_le_two)
  have hzero₁ : ∫ ω, condExpGiven V X₁ P ω * X₂ ω ∂P = 0 := by
    have hsub : (fun ω ↦ g₁ (V ω) * (X₂ ω - condExpGiven V X₂ P ω)) =
        fun ω ↦ condExpGiven V X₁ P ω * X₂ ω -
          condExpGiven V X₁ P ω * condExpGiven V X₂ P ω := by
      ext ω; rw [hg₁_eq]; dsimp only [Function.comp_apply]; ring
    rw [hsub, integral_sub h1_int h2_int] at horth₁
    have h0 : ∫ ω, condExpGiven V X₁ P ω * condExpGiven V X₂ P ω ∂P = ∫ _ : Ω, (0 : ℝ) ∂P :=
      integral_congr_ae (hX₂_V.mono fun ω hω ↦ by
        change condExpGiven V X₁ P ω * condExpGiven V X₂ P ω = (0 : ℝ)
        rw [hω, Pi.zero_apply, mul_zero])
    rw [integral_zero] at h0; linarith
  have hX₁X₂_int : Integrable (fun ω ↦ X₁ ω * X₂ ω) P := hX₁.integrable_mul hX₂
  have h12_int : Integrable (fun ω ↦ X₁ ω * X₂ ω - condExpGiven V X₁ P ω * X₂ ω) P :=
    hX₁X₂_int.sub h1_int
  have hresEX₂_int : Integrable (fun ω ↦ (X₁ ω - condExpGiven V X₁ P ω) *
      condExpGiven U X₂ P ω) P := hres₁.integrable_mul hEX₂
  have heq : ∫ ω, X₁ ω * X₂ ω ∂P =
      ∫ ω, (X₁ ω - condExpGiven V X₁ P ω) * condExpGiven U X₂ P ω ∂P := by
    have hsubU : (fun ω ↦ (X₁ ω - condExpGiven V X₁ P ω) * (X₂ ω - condExpGiven U X₂ P ω)) =
        fun ω ↦ (X₁ ω * X₂ ω - condExpGiven V X₁ P ω * X₂ ω) -
          (X₁ ω - condExpGiven V X₁ P ω) * condExpGiven U X₂ P ω := by ext ω; ring
    rw [hsubU, integral_sub h12_int hresEX₂_int, integral_sub hX₁X₂_int h1_int, hzero₁] at horth_U
    linarith
  refine ⟨heq, ?_⟩; rw [heq, integral_condVarGiven hV X₁]
  exact integral_mul_le_sqrt_mul_sqrt hres₁ hEX₂

/-- **Lemma 4 (First sharp repaired version — joint conditioning on $(V^*, X_1^*)$)**. -/
theorem lemma4_repaired_joint_cond [IsProbabilityMeasure P] {Vs X₁s X₂s : Ω → ℝ}
    (hVs : Measurable Vs) (hX₁s_m : Measurable X₁s)
    (hX₁s : MemLp X₁s 2 P) (hX₂s : MemLp X₂s 2 P) (hX₂s_V : condExpGiven Vs X₂s P =ᵐ[P] 0) :
    ∫ ω, X₁s ω * X₂s ω ∂P =
        ∫ ω, (X₁s ω - condExpGiven Vs X₁s P ω) *
          condExpGiven (fun ω ↦ (Vs ω, X₁s ω)) X₂s P ω ∂P ∧
      ∫ ω, X₁s ω * X₂s ω ∂P ≤
        Real.sqrt (∫ ω, condVarGiven Vs X₁s P ω ∂P) *
          Real.sqrt (∫ ω, (condExpGiven (fun ω ↦ (Vs ω, X₁s ω)) X₂s P ω) ^ 2 ∂P) := by
  have hEX₁ : MemLp (condExpGiven Vs X₁s P) 2 P := by
    rw [condExpGiven_def]; exact hX₁s.condExp one_le_two
  obtain ⟨g₁, hg₁_m, hg₁_eq⟩ := exists_measurable_condExpGiven Vs X₁s P
  have hcomp : (fun p : ℝ × ℝ ↦ p.2 - g₁ p.1) ∘ (fun ω ↦ (Vs ω, X₁s ω)) =
      fun ω ↦ X₁s ω - condExpGiven Vs X₁s P ω := by ext ω; simp [Function.comp_apply, hg₁_eq]
  have horth₂ := integral_comp_mul_sub_condExpGiven_eq_zero (hVs.prodMk hX₁s_m) hX₂s
    (f := fun p : ℝ × ℝ ↦ p.2 - g₁ p.1) (measurable_snd.sub (hg₁_m.comp measurable_fst))
    (by rw [hcomp]; exact hX₁s.sub hEX₁)
  exact lemma4_repaired_auxiliary_U hVs hX₁s hX₂s hX₂s_V
    (by simpa [hg₁_eq, Function.comp_apply] using horth₂)

/-- **Lemma 4 (Second sharp repaired version — unconditional second moment of $X_1^*$)**. -/
theorem lemma4_repaired_unconditional_second_moment [IsProbabilityMeasure P] {X₁s X₂s : Ω → ℝ}
    (hX₁s_m : Measurable X₁s) (hX₁s : MemLp X₁s 2 P) (hX₂s : MemLp X₂s 2 P) :
    ∫ ω, X₁s ω * X₂s ω ∂P = ∫ ω, X₁s ω * condExpGiven X₁s X₂s P ω ∂P ∧
      ∫ ω, X₁s ω * X₂s ω ∂P ≤
        Real.sqrt (∫ ω, (X₁s ω) ^ 2 ∂P) *
          Real.sqrt (∫ ω, (condExpGiven X₁s X₂s P ω) ^ 2 ∂P) := by
  have hEX₂ : MemLp (condExpGiven X₁s X₂s P) 2 P := by
    rw [condExpGiven_def]; exact hX₂s.condExp one_le_two
  have horth := integral_comp_mul_sub_condExpGiven_eq_zero hX₁s_m hX₂s measurable_id hX₁s
  have h1_int : Integrable (fun ω ↦ X₁s ω * X₂s ω) P := hX₁s.integrable_mul hX₂s
  have h2_int : Integrable (fun ω ↦ X₁s ω * condExpGiven X₁s X₂s P ω) P :=
    hX₁s.integrable_mul hEX₂
  have heq : ∫ ω, X₁s ω * X₂s ω ∂P = ∫ ω, X₁s ω * condExpGiven X₁s X₂s P ω ∂P := by
    have hsub : (fun ω ↦ id (X₁s ω) * (X₂s ω - condExpGiven X₁s X₂s P ω)) =
        fun ω ↦ X₁s ω * X₂s ω - X₁s ω * condExpGiven X₁s X₂s P ω := by ext ω; simp [mul_sub]
    rw [hsub, integral_sub h1_int h2_int] at horth; linarith
  exact ⟨heq, heq.trans_le (integral_mul_le_sqrt_mul_sqrt hX₁s hEX₂)⟩

/-! ### 4. Theorem 2 Building Blocks for the Gaussian Weak Partially Cognitive Channel -/

/-- **Step 1 of Theorem 2 (`ISIT_ver.tex:273-278`)**. -/
theorem theorem2_r2_bound_from_entropies {P₂ α hY₂ : ℝ} (hP₂ : 0 ≤ P₂) (hα : 0 ≤ α)
    (hhY₂ : hY₂ = 2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * (1 + α * P₂))) :
    hY₂ - (diffEntropy (gaussianReal 0 1)).toReal = gaussianOuterR2Bound P₂ α := by
  have h1 : 0 < 1 + α * P₂ := by positivity
  rw [hhY₂, diffEntropy_gaussianReal 0 (one_ne_zero : (1 : ℝ≥0) ≠ 0), EReal.toReal_coe,
    NNReal.coe_one, mul_one, Real.log_mul (by positivity) h1.ne', gaussianOuterR2Bound_def]; ring

/-- **Step 2a of Theorem 2 (Degraded Gaussian noise decomposition, `ISIT_ver.tex:280-284`)**. -/
theorem theorem2_degraded_noise_conv {b : ℝ} (hb : |b| < 1) :
    0 < 1 - b ^ 2 ∧
      ((gaussianReal 0 1).map (fun z ↦ b * z)) ∗ gaussianReal 0 (1 - b ^ 2).toNNReal =
        gaussianReal 0 1 := by
  have hb2 : b ^ 2 < 1 := by rw [← sq_abs]; exact sq_lt_one_iff₀ (abs_nonneg b) |>.mpr hb
  have hpos : 0 < 1 - b ^ 2 := sub_pos.mpr hb2
  refine ⟨hpos, ?_⟩
  rw [gaussianReal_map_const_mul, mul_zero, mul_one, gaussianReal_conv_gaussianReal, add_zero]
  congr 1; ext; simp [Real.coe_toNNReal _ hpos.le]

/-- **Step 2b of Theorem 2 (Degraded channel signal identity, `ISIT_ver.tex:281`)**. -/
theorem theorem2_degraded_channel_signal (b x₁ x₂ z₂ z' : ℝ) :
    gaussianChannelY₁ b x₁ x₂ (b * z₂ + z') =
      b * gaussianChannelY₂ 0 x₁ x₂ z₂ + x₁ + z' := by
  rw [gaussianChannelY₁_def, gaussianChannelY₂_def]; ring

/-- **Step 2c of Theorem 2 (Algebraic EPI step, `ISIT_ver.tex:286-294`, Eq. (17))**. -/
theorem theorem2_epi_lower_bound {P₂ α b hY₂ hZ' hY₁ : ℝ}
    (hP₂ : 0 ≤ P₂) (hα : 0 ≤ α) (hb : |b| < 1)
    (hhY₂ : hY₂ = 2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * (1 + α * P₂)))
    (hhZ' : hZ' = 2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * (1 - b ^ 2)))
    (hepi : b ^ 2 * Real.exp (2 * hY₂) + Real.exp (2 * hZ') ≤ Real.exp (2 * hY₁)) :
    2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * (1 + b ^ 2 * α * P₂)) ≤ hY₁ := by
  have h1mb2 : 0 < 1 - b ^ 2 := (theorem2_degraded_noise_conv hb).1
  have hexp1 : Real.exp (2 * hY₂) = 2 * Real.pi * Real.exp 1 * (1 + α * P₂) := by
    rw [hhY₂, show 2 * (2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * (1 + α * P₂))) =
      Real.log (2 * Real.pi * Real.exp 1 * (1 + α * P₂)) by ring, Real.exp_log (by positivity)]
  have hexp2 : Real.exp (2 * hZ') = 2 * Real.pi * Real.exp 1 * (1 - b ^ 2) := by
    rw [hhZ', show 2 * (2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * (1 - b ^ 2))) =
      Real.log (2 * Real.pi * Real.exp 1 * (1 - b ^ 2)) by ring, Real.exp_log (by positivity)]
  have hcomb : b ^ 2 * Real.exp (2 * hY₂) + Real.exp (2 * hZ') =
      2 * Real.pi * Real.exp 1 * (1 + b ^ 2 * α * P₂) := by rw [hexp1, hexp2]; ring
  rw [hcomb] at hepi
  have hlog := Real.log_le_log (by positivity) hepi; rw [Real.log_exp] at hlog; linarith

/-- **Step 2d of Theorem 2 (Measure-level 1D Shannon EPI step, `ISIT_ver.tex:285-294`)**. -/
theorem theorem2_epi_lower_bound_measure {μ : Measure ℝ} {ρ_μ : Lp ℝ 2 μ}
    (hμ : HasLocationScore μ ρ_μ) (hμ2 : MemLp id 2 μ)
    {P₂ α b : ℝ} (hP₂ : 0 ≤ P₂) (hα : 0 ≤ α) (hb_ne : b ≠ 0) (hb : |b| < 1)
    (hhY₂ : (diffEntropy μ).toReal = 2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * (1 + α * P₂))) :
    2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * (1 + b ^ 2 * α * P₂)) ≤
      (diffEntropy ((μ.map (fun y ↦ b * y + 0)) ∗
        gaussianReal 0 (1 - b ^ 2).toNNReal)).toReal := by
  have h1mb2 : 0 < 1 - b ^ 2 := (theorem2_degraded_noise_conv hb).1
  have hv_ne : (1 - b ^ 2).toNNReal ≠ 0 := (Real.toNNReal_pos.mpr h1mb2).ne'
  set μb := μ.map (fun y ↦ b * y + 0); set ν := gaussianReal 0 (1 - b ^ 2).toNNReal
  let _ := hμ.isProbabilityMeasure
  have hμb2 : MemLp id 2 μb := by
    rw [memLp_map_measure_iff aestronglyMeasurable_id (by fun_prop)]
    simpa [Function.comp_def] using hμ2.const_mul b
  have hepi := (hμ.map_affine hb_ne 0).exp_two_mul_diffEntropy_add_le_conv
    (hasLocationScore_gaussianReal 0 hv_ne) hμb2 (memLp_id_gaussianReal 2)
  have hdiff_μb : (diffEntropy μb).toReal = (diffEntropy μ).toReal + Real.log |b| := by
    rw [diffEntropy_map_affine hb_ne 0,
      EReal.toReal_add (hμ.diffEntropy_ne_top hμ2) (hμ.diffEntropy_ne_bot hμ2)
        (EReal.coe_ne_top _) (EReal.coe_ne_bot _), EReal.toReal_coe]
  have hexp_μb :
      Real.exp (2 * (diffEntropy μb).toReal) = b ^ 2 * Real.exp (2 * (diffEntropy μ).toReal) := by
    rw [hdiff_μb, mul_add, Real.exp_add,
      show 2 * Real.log |b| = Real.log (b ^ 2) by rw [← sq_abs, Real.log_pow]; ring,
      Real.exp_log (sq_pos_of_ne_zero hb_ne), mul_comm]
  have hhν : (diffEntropy ν).toReal = 2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * (1 - b ^ 2)) := by
    rw [diffEntropy_gaussianReal 0 hv_ne, EReal.toReal_coe, Real.coe_toNNReal _ h1mb2.le]
  rw [hexp_μb] at hepi; exact theorem2_epi_lower_bound hP₂ hα hb hhY₂ hhν hepi

private lemma condVar_lower_bound_aux {P₂ α v : ℝ} (hP₂ : 0 ≤ P₂) (hα : 0 ≤ α) (hv : 0 ≤ v)
    (hbound : 2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * (1 + α * P₂)) ≤
      2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * (1 + v))) :
    α * P₂ ≤ v := by
  have hlog : Real.log (2 * Real.pi * Real.exp 1 * (1 + α * P₂)) ≤
      Real.log (2 * Real.pi * Real.exp 1 * (1 + v)) := by linarith
  have hmul := (Real.log_le_log_iff (by positivity) (by positivity)).mp hlog
  have h2pi : 0 < 2 * Real.pi * Real.exp 1 := by positivity
  nlinarith

private lemma cross_correlation_bound_aux {P₁ P₂ α β v₁ eU cov₁₂ : ℝ}
    (hP₁ : 0 ≤ P₁) (hβ0 : 0 ≤ β) (hv₁ : v₁ ≤ β * P₁) (heU : eU ≤ (1 - α) * P₂)
    (hlem4 : cov₁₂ ≤ Real.sqrt v₁ * Real.sqrt eU) :
    cov₁₂ ≤ Real.sqrt (β * P₁) * Real.sqrt ((1 - α) * P₂) ∧
      cov₁₂ ≤ Real.sqrt (β * (1 - α) * P₁ * P₂) := by
  have h1 : cov₁₂ ≤ Real.sqrt (β * P₁) * Real.sqrt ((1 - α) * P₂) :=
    hlem4.trans (mul_le_mul (Real.sqrt_le_sqrt hv₁) (Real.sqrt_le_sqrt heU)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  refine ⟨h1, h1.trans_eq ?_⟩; rw [← Real.sqrt_mul (by positivity)]; congr 1; ring

/-- **Step 3a of Theorem 2 (`ISIT_ver.tex:296-304`, Eqs. (18)–(19))**:
$\alpha P_2 \le \int \mathrm{Var}(X_2 \mid U)\,dP$. -/
theorem theorem2_condVar_lower_bound [IsProbabilityMeasure P] {γU : Type*} [MeasurableSpace γU]
    {U : Ω → γU} {X₂ : Ω → ℝ} {P₂ α : ℝ} (hU : Measurable U) (hP₂ : 0 ≤ P₂) (hα : 0 ≤ α)
    (hbound : 2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * (1 + α * P₂)) ≤
      2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * (1 + ∫ ω, condVarGiven U X₂ P ω ∂P))) :
    α * P₂ ≤ ∫ ω, condVarGiven U X₂ P ω ∂P := by
  have hv : 0 ≤ ∫ ω, condVarGiven U X₂ P ω ∂P := by
    rw [integral_condVarGiven hU]; exact integral_nonneg fun _ ↦ sq_nonneg _
  exact condVar_lower_bound_aux hP₂ hα hv hbound

/-- **Step 3b of Theorem 2 (`ISIT_ver.tex:305-312`, Eqs. (20)–(21))**: $L^2$ conditional-variance
decomposition
$\int \mathrm{Var}(X_2 \mid U) = \mathbb{E}[X_2^2] - \mathbb{E}[\mathbb{E}[X_2 \mid U]^2]$
and upper bound $\mathbb{E}[\mathbb{E}[X_2 \mid U]^2] \le (1 - \alpha) P_2$. -/
theorem theorem2_condExp_sq_upper_bound [IsProbabilityMeasure P] {γU : Type*} [MeasurableSpace γU]
    {U : Ω → γU} {X₂ : Ω → ℝ} {P₂ α : ℝ} (hU : Measurable U) (hX₂ : MemLp X₂ 2 P)
    (hv : α * P₂ ≤ ∫ ω, condVarGiven U X₂ P ω ∂P) (hm₂ : ∫ ω, (X₂ ω) ^ 2 ∂P ≤ P₂) :
    ∫ ω, condVarGiven U X₂ P ω ∂P =
        (∫ ω, (X₂ ω) ^ 2 ∂P) - ∫ ω, (condExpGiven U X₂ P ω) ^ 2 ∂P ∧
      ∫ ω, (condExpGiven U X₂ P ω) ^ 2 ∂P ≤ (1 - α) * P₂ := by
  have hpyth := integral_sub_sq_eq_add_sub_condExp_sq hU.comap_le hX₂
    (memLp_const (0 : ℝ)) stronglyMeasurable_const.aestronglyMeasurable
  simp only [sub_zero, ← condExpGiven_def, ← integral_condVarGiven hU] at hpyth
  exact ⟨by linarith, by linarith⟩

/-- **Step 3c of Theorem 2 (`ISIT_ver.tex:313-316`, Cross-correlation bound)**:
$\mathbb{E}[X_1 X_2] \le \sqrt{\beta (1 - \alpha) P_1 P_2}$. -/
theorem theorem2_cross_correlation_bound [IsProbabilityMeasure P] {γU γV : Type*}
    [MeasurableSpace γU] [MeasurableSpace γV] {U : Ω → γU} {V : Ω → γV} {X₁ X₂ : Ω → ℝ}
    {P₁ P₂ α β : ℝ} (hV : Measurable V) (hX₁ : MemLp X₁ 2 P) (hX₂ : MemLp X₂ 2 P)
    (hX₂_V : condExpGiven V X₂ P =ᵐ[P] 0)
    (horth_U : ∫ ω, (X₁ ω - condExpGiven V X₁ P ω) * (X₂ ω - condExpGiven U X₂ P ω) ∂P = 0)
    (hP₁ : 0 ≤ P₁) (hβ0 : 0 ≤ β)
    (hv₁ : ∫ ω, condVarGiven V X₁ P ω ∂P ≤ β * P₁)
    (heU : ∫ ω, (condExpGiven U X₂ P ω) ^ 2 ∂P ≤ (1 - α) * P₂) :
    ∫ ω, X₁ ω * X₂ ω ∂P ≤ Real.sqrt (β * P₁) * Real.sqrt ((1 - α) * P₂) ∧
      ∫ ω, X₁ ω * X₂ ω ∂P ≤ Real.sqrt (β * (1 - α) * P₁ * P₂) :=
  cross_correlation_bound_aux hP₁ hβ0 hv₁ heU
    (lemma4_repaired_auxiliary_U hV hX₁ hX₂ hX₂_V horth_U).2

private lemma log_quotient_bound {A B P₂ b α R h₁ h₂ : ℝ}
    (hden : 0 < 1 + b ^ 2 * α * P₂) (hnum : 0 < 1 + A + b ^ 2 * P₂ + 2 * b * B)
    (hR : R ≤ h₁ - h₂)
    (hh₁ : h₁ ≤ 2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * (1 + A + b ^ 2 * P₂ + 2 * b * B)))
    (hh₂ : 2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * (1 + b ^ 2 * α * P₂)) ≤ h₂) :
    R ≤ 2⁻¹ * Real.log (1 + (A + b ^ 2 * (1 - α) * P₂ + 2 * b * B) / (1 + b ^ 2 * α * P₂)) := by
  have h2pi : 0 < 2 * Real.pi * Real.exp 1 := by positivity
  have hquot : (2 * Real.pi * Real.exp 1 * (1 + A + b ^ 2 * P₂ + 2 * b * B)) /
      (2 * Real.pi * Real.exp 1 * (1 + b ^ 2 * α * P₂)) =
      1 + (A + b ^ 2 * (1 - α) * P₂ + 2 * b * B) / (1 + b ^ 2 * α * P₂) := by
    rw [mul_div_mul_left _ _ h2pi.ne', one_add_div hden.ne']; congr 1; ring
  rw [← hquot, Real.log_div (mul_pos h2pi hnum).ne' (mul_pos h2pi hden).ne']; linarith

/-- **Step 4a of Theorem 2 (`ISIT_ver.tex:333-348`, $R_0$ outer bound from entropies)**. -/
theorem theorem2_r0_bound_from_entropies {P₁ P₂ b α β R₀ hY₁V hY₁UX₁ : ℝ}
    (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) (hb0 : 0 ≤ b) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hβ0 : 0 ≤ β)
    (hR₀ : R₀ ≤ hY₁V - hY₁UX₁)
    (hhY₁V : hY₁V ≤ 2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 *
      (1 + β * P₁ + b ^ 2 * P₂ + 2 * b * Real.sqrt (β * (1 - α) * P₁ * P₂))))
    (hhY₁UX₁ : 2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * (1 + b ^ 2 * α * P₂)) ≤ hY₁UX₁) :
    R₀ ≤ gaussianOuterR0Bound P₁ P₂ b α β := by
  have h1mα : 0 ≤ 1 - α := sub_nonneg.mpr hα1; rw [gaussianOuterR0Bound_def]
  exact log_quotient_bound (by positivity) (by positivity) hR₀ hhY₁V hhY₁UX₁

/-- **Step 4b of Theorem 2 (`ISIT_ver.tex:318-331`, $R_0 + R_1$ outer bound from entropies)**. -/
theorem theorem2_sum_bound_from_entropies {P₁ P₂ b α β R₀ R₁ hY₁ hY₁UX₁ : ℝ}
    (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) (hb0 : 0 ≤ b) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hsum : R₀ + R₁ ≤ hY₁ - hY₁UX₁)
    (hhY₁ : hY₁ ≤ 2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 *
      (1 + P₁ + b ^ 2 * P₂ + 2 * b * Real.sqrt (β * (1 - α) * P₁ * P₂))))
    (hhY₁UX₁ : 2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * (1 + b ^ 2 * α * P₂)) ≤ hY₁UX₁) :
    R₀ + R₁ ≤ gaussianOuterSumBound P₁ P₂ b α β := by
  have h1mα : 0 ≤ 1 - α := sub_nonneg.mpr hα1; rw [gaussianOuterSumBound_def]
  exact log_quotient_bound (by positivity) (by positivity) hsum hhY₁ hhY₁UX₁

/-- For $P_2, \alpha \ge 0$, `gaussianOuterSlice ⊆ gaussianOuterSliceLiteral`. -/
theorem gaussianOuterSlice_subset_literal {P₁ P₂ b μ α β : ℝ} (hP₂ : 0 ≤ P₂) (hα : 0 ≤ α) :
    gaussianOuterSlice P₁ P₂ b μ α β ⊆ gaussianOuterSliceLiteral P₁ P₂ b μ α β := by
  intro R hR; rw [mem_gaussianOuterSlice_iff] at hR; rw [gaussianOuterSliceLiteral_def]
  exact ⟨hR.1, hR.2.1, hR.2.2.1, hR.2.2.2.1, hR.2.2.2.2.1,
    hR.2.2.2.2.2.1.trans (gaussianOuterR2Bound_le_literal hP₂ hα), hR.2.2.2.2.2.2⟩

/-- For $P_2 \ge 0$, `gaussianOuterRegion P₁ P₂ b μ ⊆ gaussianOuterRegionLiteral P₁ P₂ b μ`. -/
theorem gaussianOuterRegion_subset_literal {P₁ P₂ b μ : ℝ} (hP₂ : 0 ≤ P₂) :
    gaussianOuterRegion P₁ P₂ b μ ⊆ gaussianOuterRegionLiteral P₁ P₂ b μ := by
  rw [gaussianOuterRegion_def, gaussianOuterRegionLiteral_def]
  refine convexHull_min (iUnion₂_subset fun α hα ↦ iUnion₂_subset fun β hβ ↦ ?_)
    (convex_convexHull ℝ _)
  refine (gaussianOuterSlice_subset_literal hP₂ hα.1).trans ?_
  exact (subset_iUnion₂ (s := fun α _ ↦ ⋃ β ∈ Set.Icc (0 : ℝ) 1,
    gaussianOuterSliceLiteral P₁ P₂ b μ α β) α hα).trans'
    (subset_iUnion₂ β hβ) |>.trans (subset_convexHull ℝ _)

end Papers.arxiv_0812_4985

end
