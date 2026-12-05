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

public import PaperLib.InformationTheory.Entropy.ConditionalDifferential
public import PaperLib.InformationTheory.Entropy.ConditionalGaussian
public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import Papers.arxiv_0812_4985.GaussianChannelDefs
public import TauCeti.Probability.Distributions.Gaussian.Density

import PaperLib.InformationTheory.Entropy.CompactGroup
import PaperLib.InformationTheory.Entropy.Euclidean
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.Probability.Distributions.Gaussian.Sum

/-!
# Finite Gaussian Mixture Entropy Chain Rule and Degraded Coupling

Auxiliary differential-entropy machinery for the operational Gaussian weak-interference converse
(Theorem 2 of `arXiv:0812.4985v1`), proved under standard Lean axioms:

- **1D–`Fin 1` bridge and subadditivity**: `relDiffEntropy_map_realToEuclideanFin1`,
  `toReal_klDiv_gaussianReal_one_eq_sub_diffEntropy`, and `relDiffEntropy_le_sum_marginals`.
- **Finite Gaussian mixtures and explicit Bayes posterior kernel**: `finGaussMix`,
  `finGaussPosteriorKernel`, and `finGaussPosteriorKernel_bayes`.
- **Exact chain rule and weak-interference degraded coupling (`|b| < 1`)**:
  `relDiffEntropy_finGaussMix_chainRule` and `sum_condDiffEntropyReal_degraded_le`.
- **Channel-measure bridge**: `map_prod_add_gaussNoiseMeasure_eq_compProd` and
  `map_add_gaussNoiseMeasure_eq_finGaussMix`.
-/

public section

noncomputable section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped BigOperators ENNReal Matrix NNReal Topology

namespace Papers.arxiv_0812_4985

/-! ### 1. 1D–`Fin 1` Bridge and Subadditivity on `EuclideanSpace ℝ (Fin n)` -/

section BridgeAndSubadditivity

private lemma boltzmannEntropy_map_emb {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {m μ : Measure X} [SigmaFinite m] [SigmaFinite μ] {f : X → Y}
    (hf : MeasurableEmbedding f) :
    TauCeti.boltzmannEntropy (m.map f) (μ.map f) = TauCeti.boltzmannEntropy m μ := by
  have := hf.sigmaFinite_map (μ := m)
  have := hf.sigmaFinite_map (μ := μ)
  by_cases hac : μ ≪ m
  · rw [TauCeti.boltzmannEntropy_of_absolutelyContinuous (hf.absolutelyContinuous_map hac),
      TauCeti.boltzmannEntropy_of_absolutelyContinuous hac,
      TauCeti.potentialEnergy_map (by fun_prop) hf.measurable.aemeasurable]
    exact TauCeti.potentialEnergy_congr_ae ((hf.rnDeriv_map μ m).mono fun x hx ↦ by simp [hx])
  · have hac' : ¬ μ.map f ≪ m.map f := fun h ↦ hac fun s hs ↦ by
      have hμs := h (by rw [hf.map_apply, hf.injective.preimage_image]; exact hs)
      rwa [hf.map_apply, hf.injective.preimage_image] at hμs
    rw [TauCeti.boltzmannEntropy_of_not_absolutelyContinuous hac',
      TauCeti.boltzmannEntropy_of_not_absolutelyContinuous hac]

/-- Transport of Lebesgue differential entropy along `realToEuclideanFin1`. -/
theorem relDiffEntropy_map_realToEuclideanFin1 (P : Measure ℝ) [SigmaFinite P] :
    relDiffEntropy volume (P.map realToEuclideanFin1) = diffEntropy P := by
  have hvol : (volume : Measure ℝ).map realToEuclideanFin1 = volume :=
    realToEuclideanFin1.measurePreserving.map_eq
  rw [relDiffEntropy_def, diffEntropy_def, relDiffEntropy_def, ← hvol]
  exact congrArg Neg.neg (boltzmannEntropy_map_emb (m := (volume : Measure ℝ)) (μ := P)
    realToEuclideanFin1.toHomeomorph.measurableEmbedding)

private lemma realToEuclideanFin1_apply (t : ℝ) (i : Fin 1) : realToEuclideanFin1 t i = t := by
  rw [Fin.eq_zero i]
  have h : realToEuclideanFin1 t = t • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := rfl
  rw [h]; simp [EuclideanSpace.single]

/-- Pushing `gaussianReal m 1` forward along `realToEuclideanFin1` yields
`multivariateGaussian (realToEuclideanFin1 m) 1`. -/
theorem map_realToEuclideanFin1_gaussianReal (m : ℝ) :
    (gaussianReal m 1).map realToEuclideanFin1 =
      multivariateGaussian (realToEuclideanFin1 m) (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  rw [TauCeti.Probability.multivariateGaussian_one_eq_map_pi]
  have hconst_m : Measurable (fun x : ℝ ↦ fun _ : Fin 1 ↦ x) :=
    Measurable.of_eval fun _ ↦ measurable_id
  have hpi : Measure.pi (fun i : Fin 1 ↦ gaussianReal (realToEuclideanFin1 m i) 1) =
      (gaussianReal m 1).map (fun x : ℝ ↦ fun _ : Fin 1 ↦ x) := by
    refine Measure.pi_eq fun s hs ↦ ?_
    rw [Measure.map_apply hconst_m (MeasurableSet.univ_pi hs)]
    have hpre : (fun x : ℝ ↦ fun _ : Fin 1 ↦ x) ⁻¹' Set.univ.pi s = s 0 := by
      ext x; simp [Fin.forall_fin_one]
    have h0 : realToEuclideanFin1 m 0 = m := realToEuclideanFin1_apply m 0
    rw [hpre, Fin.prod_univ_one, h0]
  rw [hpi, Measure.map_map (WithLp.measurable_toLp 2 _) hconst_m]
  congr 1; funext x; ext i; rw [Fin.eq_zero i]
  exact realToEuclideanFin1_apply x 0

/-- One-dimensional KL-divergence / differential-entropy identity against `gaussianReal 0 1`. -/
theorem toReal_klDiv_gaussianReal_one_eq_sub_diffEntropy {P : Measure ℝ}
    [IsProbabilityMeasure P] (hP : MemLp id 2 P) :
    (diffEntropy P ≠ ⊥ ↔ klDiv P (gaussianReal 0 1) ≠ ∞) ∧
      (diffEntropy P ≠ ⊥ →
        (klDiv P (gaussianReal 0 1)).toReal =
          2⁻¹ * (Real.log (2 * Real.pi) + ∫ x, x ^ 2 ∂P) - (diffEntropy P).toReal) := by
  set e := realToEuclideanFin1
  have he_m : Measurable e := e.continuous.measurable
  have : IsProbabilityMeasure (P.map e) :=
    ⟨by rw [Measure.map_apply he_m MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hPe : MemLp id 2 (P.map e) := by
    rw [memLp_map_measure_iff aestronglyMeasurable_id he_m.aemeasurable]
    exact hP.continuousLinearMap_comp e.toContinuousLinearMap
  have hbr := toReal_klDiv_multivariateGaussian_one_eq_sub_relDiffEntropy hPe
  have hkl : klDiv (P.map e) (multivariateGaussian 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)) =
      klDiv P (gaussianReal 0 1) := by
    have h0 : (0 : EuclideanSpace ℝ (Fin 1)) = e 0 := by simp
    rw [h0, ← map_realToEuclideanFin1_gaussianReal 0]
    exact klDiv_map_measurableEquiv P (gaussianReal 0 1) e.toHomeomorph.toMeasurableEquiv
  have hnorm : ∫ y, ‖y‖ ^ 2 ∂(P.map e) = ∫ x, x ^ 2 ∂P := by
    rw [integral_map he_m.aemeasurable (by fun_prop)]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp [e.norm_map, Real.norm_eq_abs, sq_abs]
  rw [relDiffEntropy_map_realToEuclideanFin1, hkl, hnorm, Fintype.card_fin, Nat.cast_one,
    one_mul] at hbr
  exact hbr

private def ofLpMeasEquiv (n : ℕ) : EuclideanSpace ℝ (Fin n) ≃ᵐ (Fin n → ℝ) where
  toFun := WithLp.ofLp
  invFun := WithLp.toLp 2
  left_inv := fun _ ↦ rfl
  right_inv := fun _ ↦ rfl
  measurable_toFun := WithLp.measurable_ofLp 2 _
  measurable_invFun := WithLp.measurable_toLp 2 _

/-- **Subadditivity of multivariate differential entropy on `EuclideanSpace ℝ (Fin n)`**:
for any square-integrable probability measure `Q` with `relDiffEntropy volume Q ≠ ⊥`,
`(relDiffEntropy volume Q).toReal ≤ ∑ i, (diffEntropy (Q.map fun y ↦ y i)).toReal`. -/
theorem relDiffEntropy_le_sum_marginals {n : ℕ} {Q : Measure (EuclideanSpace ℝ (Fin n))}
    [IsProbabilityMeasure Q] (hQ : MemLp id 2 Q) (hbot : relDiffEntropy volume Q ≠ ⊥) :
    (relDiffEntropy volume Q).toReal ≤ ∑ i : Fin n, (diffEntropy (Q.map fun y ↦ y i)).toReal := by
  let e : EuclideanSpace ℝ (Fin n) ≃ᵐ (Fin n → ℝ) := ofLpMeasEquiv n
  set Qπ : Measure (Fin n → ℝ) := Q.map e
  have : IsProbabilityMeasure Qπ :=
    ⟨by rw [Measure.map_apply e.measurable MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hN_map : (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) 1).map e =
      Measure.pi (fun _ : Fin n ↦ gaussianReal 0 1) := by
    rw [TauCeti.Probability.multivariateGaussian_one_eq_map_pi,
      Measure.map_map e.measurable (WithLp.measurable_toLp 2 _)]
    have hcomp : (e ∘ WithLp.toLp 2) = id := funext fun _ ↦ rfl
    simp [hcomp]
  have hkl_eq : klDiv Q (multivariateGaussian 0 (1 : Matrix (Fin n) (Fin n) ℝ)) =
      klDiv Qπ (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) := by
    rw [← hN_map]; exact (klDiv_map_measurableEquiv Q _ e).symm
  have hbrQ := toReal_klDiv_multivariateGaussian_one_eq_sub_relDiffEntropy hQ
  have hkl_ne : klDiv Qπ (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) ≠ ∞ :=
    hkl_eq ▸ hbrQ.1.mp hbot
  have hsum_kl := sum_klDiv_eval_le_klDiv_pi Qπ (fun _ : Fin n ↦ gaussianReal 0 1)
  have heval_map (i : Fin n) : Qπ.map (Function.eval i) = Q.map (fun y ↦ y i) := by
    rw [Measure.map_map (measurable_pi_apply i) e.measurable]; rfl
  have hkl_i_ne (i : Fin n) : klDiv (Q.map fun y ↦ y i) (gaussianReal 0 1) ≠ ∞ := by
    rw [← heval_map i]
    have hle : klDiv (Qπ.map (Function.eval i)) (gaussianReal 0 1) ≤
        ∑ j : Fin n, klDiv (Qπ.map (Function.eval j)) (gaussianReal 0 1) :=
      Finset.single_le_sum (f := fun j ↦ klDiv (Qπ.map (Function.eval j)) (gaussianReal 0 1))
        (fun _ _ ↦ bot_le) (Finset.mem_univ i)
    exact ne_top_of_le_ne_top hkl_ne (hle.trans hsum_kl)
  have hsum_toReal :
      ∑ i : Fin n, (klDiv (Q.map fun y ↦ y i) (gaussianReal 0 1)).toReal ≤
        (klDiv Q (multivariateGaussian 0 (1 : Matrix (Fin n) (Fin n) ℝ))).toReal := by
    rw [hkl_eq, ← ENNReal.toReal_sum (fun i _ ↦ hkl_i_ne i)]
    simp_rw [← heval_map]
    exact ENNReal.toReal_mono hkl_ne hsum_kl
  have hproj_eq (i : Fin n) :
      (fun y : EuclideanSpace ℝ (Fin n) ↦ y i) = EuclideanSpace.proj (𝕜 := ℝ) i := rfl
  have hQi_prob (i : Fin n) : IsProbabilityMeasure (Q.map fun y ↦ y i) :=
    ⟨by rw [hproj_eq i,
          Measure.map_apply (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable
            MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hQi_memLp (i : Fin n) : MemLp id 2 (Q.map fun y ↦ y i) := by
    rw [hproj_eq i, memLp_map_measure_iff aestronglyMeasurable_id
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.aemeasurable]
    exact hQ.continuousLinearMap_comp (EuclideanSpace.proj (𝕜 := ℝ) i)
  have hQi_kl (i : Fin n) :
      (klDiv (Q.map fun y ↦ y i) (gaussianReal 0 1)).toReal =
        2⁻¹ * (Real.log (2 * Real.pi) + ∫ x, x ^ 2 ∂(Q.map fun y ↦ y i)) -
          (diffEntropy (Q.map fun y ↦ y i)).toReal := by
    have := hQi_prob i
    have hbr := toReal_klDiv_gaussianReal_one_eq_sub_diffEntropy (hQi_memLp i)
    exact hbr.2 (hbr.1.mpr (hkl_i_ne i))
  have hnorm_sum : ∫ y, ‖y‖ ^ 2 ∂Q = ∑ i : Fin n, ∫ x, x ^ 2 ∂(Q.map fun y ↦ y i) := by
    have hpt : (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ 2) = fun y ↦ ∑ i : Fin n, (y i) ^ 2 :=
      funext fun y ↦ by rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
    have hsq (i : Fin n) : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦ (y i) ^ 2) Q :=
      (hQ.continuousLinearMap_comp (EuclideanSpace.proj (𝕜 := ℝ) i)).integrable_sq
    have hsum_int : ∀ s : Finset (Fin n),
        Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦ ∑ i ∈ s, (y i) ^ 2) Q ∧
          ∫ y, (∑ i ∈ s, (y i) ^ 2) ∂Q = ∑ i ∈ s, ∫ y, (y i) ^ 2 ∂Q := by
      intro s
      induction s using Finset.induction with
      | empty => simp
      | @insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        exact ⟨(hsq a).add ih.1, by rw [integral_add (hsq a) ih.1, ih.2]⟩
    rw [hpt, (hsum_int Finset.univ).2]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hproj_eq i]
    exact (integral_map (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.aemeasurable
      (continuous_pow 2).aestronglyMeasurable).symm
  simp_rw [hQi_kl, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← hnorm_sum] at hsum_toReal
  rw [hbrQ.2 hbot, Fintype.card_fin] at hsum_toReal
  linarith

end BridgeAndSubadditivity

/-! ### 2. Finite Gaussian Mixtures and Explicit Bayes Posterior Kernel -/

section FiniteGaussianMixture

private lemma lintegral_finset_sum_meas {α β : Type*} [MeasurableSpace α] (s : Finset β)
    {μ : Measure α} {f : β → α → ℝ≥0∞} (hf : ∀ i ∈ s, Measurable (f i)) :
    ∫⁻ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫⁻ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have ha_m : Measurable (f a) := hf a (Finset.mem_insert_self a t)
    have ht_m : ∀ i ∈ t, Measurable (f i) := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    rw [lintegral_add_left ha_m, ih ht_m]

private lemma finset_sum_measure_apply {α β : Type*} [MeasurableSpace α] (s : Finset β)
    (ν : β → Measure α) (A : Set α) : (∑ i ∈ s, ν i) A = ∑ i ∈ s, ν i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => simp [Finset.sum_insert ha, ih]

variable {F ι : Type*} [Fintype F] [MeasurableSpace F] [MeasurableSingletonClass F]
  [Fintype ι] [DecidableEq ι]

/-- Finite Gaussian mixture `gaussianMeanKernel g _ 1 ∘ₘ μ` on `EuclideanSpace ℝ ι`. -/
def finGaussMix (μ : Measure F) (g : F → EuclideanSpace ℝ ι) : Measure (EuclideanSpace ℝ ι) :=
  gaussianMeanKernel g (measurable_of_finite g) (1 : Matrix ι ι ℝ) ∘ₘ μ

theorem finGaussMix_def (μ : Measure F) (g : F → EuclideanSpace ℝ ι) :
    finGaussMix μ g =
      gaussianMeanKernel g (measurable_of_finite g) (1 : Matrix ι ι ℝ) ∘ₘ μ := by rfl

instance instIsProbabilityMeasureFinGaussMix (μ : Measure F) [IsProbabilityMeasure μ]
    (g : F → EuclideanSpace ℝ ι) : IsProbabilityMeasure (finGaussMix μ g) := by
  rw [finGaussMix_def]; infer_instance

theorem finGaussMix_memLp_two (μ : Measure F) [IsProbabilityMeasure μ]
    (g : F → EuclideanSpace ℝ ι) : MemLp id 2 (finGaussMix μ g) := by
  rw [finGaussMix_def]
  exact memLp_id_two_comp_gaussianMeanKernel (measurable_of_finite g)
    (MemLp.of_discrete (μ := μ) (f := g) (p := 2)) 1

theorem finGaussMix_relDiffEntropy_ne_bot (μ : Measure F) [IsProbabilityMeasure μ]
    (g : F → EuclideanSpace ℝ ι) : relDiffEntropy volume (finGaussMix μ g) ≠ ⊥ := by
  rw [finGaussMix_def]
  refine (mutualInfo_compProd_ne_top_and_relDiffEntropy_ne_bot
    (finGaussMix_memLp_two μ g) (ae_of_all _ fun x ↦ ?_) ?_).2.1
  · rw [gaussianMeanKernel_apply, relDiffEntropy_multivariateGaussian_one]; exact EReal.coe_ne_bot _
  · have hconst : (fun x : F ↦
        (relDiffEntropy volume (gaussianMeanKernel g (measurable_of_finite g) 1 x)).toReal) =
        fun _ ↦ 2⁻¹ * ((Fintype.card ι : ℝ) * Real.log (2 * Real.pi * Real.exp 1)) :=
      funext fun x ↦ by
        rw [gaussianMeanKernel_apply, toReal_relDiffEntropy_multivariateGaussian_one]
    rw [hconst]; exact integrable_const _

private lemma finGaussMix_apply (μ : Measure F)
    (g : F → EuclideanSpace ℝ ι) {s : Set (EuclideanSpace ℝ ι)} (hs : MeasurableSet s) :
    finGaussMix μ g s = ∑ x : F, μ {x} * multivariateGaussian (g x) 1 s := by
  rw [finGaussMix_def, Measure.bind_apply hs (Kernel.aemeasurable _), lintegral_fintype]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [gaussianMeanKernel_apply, mul_comm]

private lemma finGaussMix_eq_withDensity (μ : Measure F) [IsProbabilityMeasure μ]
    (g : F → EuclideanSpace ℝ ι) :
    finGaussMix μ g =
      volume.withDensity fun y ↦
        ENNReal.ofReal (∑ x : F, μ.real {x} * multivariateGaussianPDFReal (g x) 1 y) := by
  ext s hs
  rw [finGaussMix_apply μ g hs, withDensity_apply _ hs]
  have hsum_ofReal (y : EuclideanSpace ℝ ι) :
      ENNReal.ofReal (∑ x : F, μ.real {x} * multivariateGaussianPDFReal (g x) 1 y) =
        ∑ x : F, μ {x} * multivariateGaussianPDF (g x) 1 y := by
    rw [ENNReal.ofReal_sum_of_nonneg fun x _ ↦
      mul_nonneg measureReal_nonneg (multivariateGaussianPDFReal_nonneg _ _ _)]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [ENNReal.ofReal_mul measureReal_nonneg, Measure.real,
      ENNReal.ofReal_toReal (measure_ne_top μ _), multivariateGaussianPDF_def]
  simp_rw [hsum_ofReal]
  rw [lintegral_finset_sum_meas Finset.univ fun x _ ↦
    (measurable_multivariateGaussianPDF (g x) 1).const_mul _]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [lintegral_const_mul _ (measurable_multivariateGaussianPDF (g x) 1),
    ← withDensity_apply _ hs, ← multivariateGaussian_eq_withDensity Matrix.PosDef.one (g x)]

private lemma finGaussDenom_pos (μ : Measure F) [IsProbabilityMeasure μ]
    (g : F → EuclideanSpace ℝ ι) (y : EuclideanSpace ℝ ι) :
    0 < ∑ x : F, μ.real {x} * multivariateGaussianPDFReal (g x) 1 y := by
  have hsum1 : ∑ x : F, μ.real {x} = 1 := by
    simp_rw [Measure.real]
    rw [← ENNReal.toReal_sum (fun x _ ↦ measure_ne_top μ _),
      sum_measure_singleton, Finset.coe_univ, measure_univ, ENNReal.toReal_one]
  have hex : ∃ x : F, 0 < μ.real {x} := by
    by_contra h
    push Not at h
    have h0 : ∑ x : F, μ.real {x} ≤ 0 := Finset.sum_nonpos fun x _ ↦ h x
    linarith
  obtain ⟨x₀, hx₀⟩ := hex
  exact Finset.sum_pos' (fun x _ ↦
      mul_nonneg measureReal_nonneg (multivariateGaussianPDFReal_nonneg _ _ _))
    ⟨x₀, Finset.mem_univ x₀, mul_pos hx₀ (multivariateGaussianPDFReal_pos (by simp) (g x₀) y)⟩

private def finGaussPostWeight (μ : Measure F) (g : F → EuclideanSpace ℝ ι)
    (y : EuclideanSpace ℝ ι) (x : F) : ℝ :=
  (μ.real {x} * multivariateGaussianPDFReal (g x) 1 y) /
    (∑ x' : F, μ.real {x'} * multivariateGaussianPDFReal (g x') 1 y)

private lemma finGaussPostWeight_nonneg (μ : Measure F) [IsProbabilityMeasure μ]
    (g : F → EuclideanSpace ℝ ι) (y : EuclideanSpace ℝ ι) (x : F) :
    0 ≤ finGaussPostWeight μ g y x :=
  div_nonneg (mul_nonneg measureReal_nonneg (multivariateGaussianPDFReal_nonneg _ _ _))
    (finGaussDenom_pos μ g y).le

private lemma sum_finGaussPostWeight (μ : Measure F) [IsProbabilityMeasure μ]
    (g : F → EuclideanSpace ℝ ι) (y : EuclideanSpace ℝ ι) :
    ∑ x : F, finGaussPostWeight μ g y x = 1 := by
  simp_rw [finGaussPostWeight, ← Finset.sum_div]
  exact div_self (finGaussDenom_pos μ g y).ne'

/-- Explicit Bayes posterior Markov kernel on finite `F` given a unit-variance Gaussian observation
`Y = g(X) + Z` on `EuclideanSpace ℝ ι`. -/
def finGaussPosteriorKernel (μ : Measure F) (g : F → EuclideanSpace ℝ ι) :
    Kernel (EuclideanSpace ℝ ι) F :=
  Kernel.mk (fun y ↦ ∑ x : F, ENNReal.ofReal (finGaussPostWeight μ g y x) • Measure.dirac x) (by
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    simp_rw [finset_sum_measure_apply, smul_apply, smul_eq_mul]
    refine Finset.measurable_sum Finset.univ fun x _ ↦ ?_
    refine (Measurable.ennreal_ofReal ?_).mul measurable_const
    refine ((measurable_multivariateGaussianPDFReal (g x) 1).const_mul _).div ?_
    exact Finset.measurable_sum Finset.univ fun x' _ ↦
      (measurable_multivariateGaussianPDFReal (g x') 1).const_mul _)

omit [MeasurableSingletonClass F] in
private lemma finGaussPosteriorKernel_eval (μ : Measure F) (g : F → EuclideanSpace ℝ ι)
    (y : EuclideanSpace ℝ ι) :
    finGaussPosteriorKernel μ g y =
      ∑ x : F, ENNReal.ofReal (finGaussPostWeight μ g y x) • Measure.dirac x := by rfl

instance instIsMarkovKernelFinGaussPosteriorKernel (μ : Measure F) [IsProbabilityMeasure μ]
    (g : F → EuclideanSpace ℝ ι) : IsMarkovKernel (finGaussPosteriorKernel μ g) := by
  refine ⟨fun y ↦ ⟨?_⟩⟩
  rw [finGaussPosteriorKernel_eval, finset_sum_measure_apply]
  simp_rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ finGaussPostWeight_nonneg μ g y x),
    sum_finGaussPostWeight μ g y, ENNReal.ofReal_one]

/-- **Bayes disintegration identity for finite Gaussian mixtures**:
`((finGaussMix μ g) ⊗ₘ finGaussPosteriorKernel μ g).map Prod.swap` equals
`μ ⊗ₘ gaussianMeanKernel g _ 1`. -/
theorem finGaussPosteriorKernel_bayes (μ : Measure F) [IsProbabilityMeasure μ]
    (g : F → EuclideanSpace ℝ ι) :
    ((finGaussMix μ g) ⊗ₘ finGaussPosteriorKernel μ g).map Prod.swap =
      μ ⊗ₘ gaussianMeanKernel g (measurable_of_finite g) (1 : Matrix ι ι ℝ) := by
  ext s hs
  rw [Measure.map_apply measurable_swap hs, Measure.compProd_apply (measurable_swap hs),
    Measure.compProd_apply hs, finGaussMix_eq_withDensity μ g]
  set Z : EuclideanSpace ℝ ι → ℝ :=
    fun y ↦ ∑ x : F, μ.real {x} * multivariateGaussianPDFReal (g x) 1 y
  have hZ_meas : Measurable Z := Finset.measurable_sum Finset.univ fun x _ ↦
    (measurable_multivariateGaussianPDFReal (g x) 1).const_mul _
  have hfun_meas : Measurable (fun y : EuclideanSpace ℝ ι ↦
      finGaussPosteriorKernel μ g y (Prod.mk y ⁻¹' (Prod.swap ⁻¹' s))) :=
    Kernel.measurable_kernel_prodMk_left (measurable_swap hs)
  rw [lintegral_withDensity_eq_lintegral_mul volume (Measurable.ennreal_ofReal hZ_meas) hfun_meas]
  have hpt (y : EuclideanSpace ℝ ι) :
      ENNReal.ofReal (Z y) * finGaussPosteriorKernel μ g y (Prod.mk y ⁻¹' (Prod.swap ⁻¹' s)) =
        ∑ x : F, μ {x} * multivariateGaussianPDF (g x) 1 y *
          (Prod.mk x ⁻¹' s).indicator 1 y := by
    rw [finGaussPosteriorKernel_eval, finset_sum_measure_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _
      (measurable_prodMk_left (measurable_swap hs))]
    have hmem : (x ∈ Prod.mk y ⁻¹' (Prod.swap ⁻¹' s)) ↔ (y ∈ Prod.mk x ⁻¹' s) := Iff.rfl
    have hind : (Prod.mk y ⁻¹' (Prod.swap ⁻¹' s)).indicator (1 : F → ℝ≥0∞) x =
        (Prod.mk x ⁻¹' s).indicator (1 : EuclideanSpace ℝ ι → ℝ≥0∞) y := by
      by_cases h : y ∈ Prod.mk x ⁻¹' s
      · simp [h, hmem.mpr h]
      · simp [h, mt hmem.mp h]
    rw [hind, ← mul_assoc]
    congr 1
    rw [← ENNReal.ofReal_mul (finGaussDenom_pos μ g y).le, finGaussPostWeight,
      mul_div_cancel₀ _ (finGaussDenom_pos μ g y).ne', ENNReal.ofReal_mul measureReal_nonneg,
      Measure.real, ENNReal.ofReal_toReal (measure_ne_top μ _), multivariateGaussianPDF_def]
  simp only [Pi.mul_apply]
  rw [lintegral_congr hpt,
    lintegral_finset_sum_meas (f := fun x y ↦ μ {x} * multivariateGaussianPDF (g x) 1 y *
      (Prod.mk x ⁻¹' s).indicator 1 y) Finset.univ fun x _ ↦
      ((measurable_multivariateGaussianPDF (g x) 1).const_mul _).mul
        (measurable_const.indicator (measurable_prodMk_left hs)),
    lintegral_fintype]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [gaussianMeanKernel_apply, multivariateGaussian_eq_withDensity Matrix.PosDef.one (g x),
    withDensity_apply _ (measurable_prodMk_left hs),
    ← lintegral_indicator (measurable_prodMk_left hs), mul_comm _ (μ {x})]
  rw [← lintegral_const_mul _ ((measurable_multivariateGaussianPDF (g x) 1).indicator
    (measurable_prodMk_left hs))]
  refine lintegral_congr fun y ↦ ?_
  by_cases hy : y ∈ Prod.mk x ⁻¹' s
  · simp [hy]
  · simp [hy]

end FiniteGaussianMixture

/-! ### 3. Prefix Chain Rule and Degraded Weak-Interference Inequality -/

section Fin1KernelHelpers

private lemma kernelConv_map_realToEuclideanFin1_eq_comp {α F : Type*} [MeasurableSpace α]
    [Finite F] [MeasurableSpace F] [MeasurableSingletonClass F] (κ : Kernel α F)
    [IsMarkovKernel κ] (f : F → ℝ) (a : α) :
    (kernelConv (κ.map f) (gaussianReal 0 1) a).map realToEuclideanFin1 =
      (gaussianMeanKernel (fun x ↦ realToEuclideanFin1 (f x)) (measurable_of_finite _) 1 ∘ₖ
        κ) a := by
  have he : Measurable realToEuclideanFin1 := realToEuclideanFin1.continuous.measurable
  rw [kernelConv_apply, Kernel.map_apply _ (measurable_of_finite _), Kernel.comp_apply]
  ext s hs
  have hmeas_l : Measurable (fun x : ℝ ↦
      gaussianReal 0 1 (Prod.mk x ⁻¹' ((fun p : ℝ × ℝ ↦ p.1 + p.2) ⁻¹'
        (realToEuclideanFin1 ⁻¹' s)))) :=
    Kernel.measurable_kernel_prodMk_left (κ := Kernel.const ℝ (gaussianReal 0 1))
      (measurable_add (he hs))
  rw [Measure.map_apply he hs, Measure.conv, Measure.map_apply measurable_add (he hs),
    Measure.prod_apply (measurable_add (he hs)), lintegral_map hmeas_l (measurable_of_finite _),
    Measure.bind_apply hs (Kernel.aemeasurable _)]
  refine lintegral_congr fun x ↦ ?_
  rw [gaussianMeanKernel_apply, ← map_realToEuclideanFin1_gaussianReal (f x),
    Measure.map_apply he hs]
  have hshift : gaussianReal (f x) 1 = (gaussianReal 0 1).map (fun z ↦ f x + z) := by
    rw [gaussianReal_map_const_add, zero_add]
  rw [hshift, Measure.map_apply (measurable_const_add (f x)) (he hs)]
  rfl

private lemma condDiffEntropyReal_step_eq_fin1 {α F : Type*} [MeasurableSpace α] [Finite F]
    [MeasurableSpace F] [MeasurableSingletonClass F] (ν : Measure α)
    (κ : Kernel α F) [IsMarkovKernel κ] (f : F → ℝ) :
    condDiffEntropyReal volume ν (kernelConv (κ.map f) (gaussianReal 0 1)) =
      condDiffEntropyReal volume ν
        (gaussianMeanKernel (fun x ↦ realToEuclideanFin1 (f x)) (measurable_of_finite _) 1 ∘ₖ
          κ) := by
  have : IsMarkovKernel (κ.map f) := Kernel.IsMarkovKernel.map κ (measurable_of_finite f)
  rw [condDiffEntropyReal_def, condDiffEntropyReal_def]
  refine integral_congr_ae (ae_of_all _ fun a ↦ ?_)
  dsimp only
  rw [← kernelConv_map_realToEuclideanFin1_eq_comp κ f a,
    relDiffEntropy_map_realToEuclideanFin1, diffEntropy_def]

end Fin1KernelHelpers

section ChainRuleAndDegraded

variable {F : Type*} [Fintype F] [MeasurableSpace F] [MeasurableSingletonClass F]

/-- Prefix projection of a vector `Fin n → ℝ` to `EuclideanSpace ℝ (Fin m)` for `m ≤ n`. -/
def prefixVec {n : ℕ} (m : ℕ) (hm : m ≤ n) (v : Fin n → ℝ) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun j : Fin m ↦ v ⟨j.1, j.2.trans_le hm⟩

theorem prefixVec_apply {n m : ℕ} (hm : m ≤ n) (v : Fin n → ℝ) (j : Fin m) :
    prefixVec m hm v j = v ⟨j.1, j.2.trans_le hm⟩ := by rfl

/-- Prefix finite Gaussian mixture on `EuclideanSpace ℝ (Fin m)` for `m ≤ n`. -/
def finGaussPrefixMix {n : ℕ} (μ : Measure F) (g : F → (Fin n → ℝ)) (m : ℕ) (hm : m ≤ n) :
    Measure (EuclideanSpace ℝ (Fin m)) :=
  finGaussMix μ (fun x ↦ prefixVec m hm (g x))

theorem finGaussPrefixMix_def {n : ℕ} (μ : Measure F) (g : F → (Fin n → ℝ)) (m : ℕ)
    (hm : m ≤ n) :
    finGaussPrefixMix μ g m hm = finGaussMix μ (fun x ↦ prefixVec m hm (g x)) := by rfl

instance instIsProbabilityMeasureFinGaussPrefixMix {n : ℕ} (μ : Measure F)
    [IsProbabilityMeasure μ] (g : F → (Fin n → ℝ)) (m : ℕ) (hm : m ≤ n) :
    IsProbabilityMeasure (finGaussPrefixMix μ g m hm) := by
  rw [finGaussPrefixMix_def]; infer_instance

/-- Posterior kernel on `F` given the prefix observation `Y^{<m}` on `EuclideanSpace ℝ (Fin m)`. -/
def finGaussPrefixPost {n : ℕ} (μ : Measure F) (g : F → (Fin n → ℝ)) (m : ℕ) (hm : m ≤ n) :
    Kernel (EuclideanSpace ℝ (Fin m)) F :=
  finGaussPosteriorKernel μ (fun x ↦ prefixVec m hm (g x))

instance instIsMarkovKernelFinGaussPrefixPost {n : ℕ} (μ : Measure F) [IsProbabilityMeasure μ]
    (g : F → (Fin n → ℝ)) (m : ℕ) (hm : m ≤ n) :
    IsMarkovKernel (finGaussPrefixPost μ g m hm) := by
  rw [finGaussPrefixPost]; infer_instance

/-- Posterior signal kernel on `ℝ` for the `i`-th coordinate `g(X)_i` given prefix `Y^{<i}`. -/
def finGaussStepXKernel {n : ℕ} (μ : Measure F) (g : F → (Fin n → ℝ)) (i : Fin n) :
    Kernel (EuclideanSpace ℝ (Fin i.1)) ℝ :=
  (finGaussPrefixPost μ g i.1 i.2.le).map (fun x ↦ g x i)

omit [MeasurableSingletonClass F] in
theorem finGaussStepXKernel_def {n : ℕ} (μ : Measure F) (g : F → (Fin n → ℝ)) (i : Fin n) :
    finGaussStepXKernel μ g i = (finGaussPrefixPost μ g i.1 i.2.le).map (fun x ↦ g x i) := by rfl

instance instIsMarkovKernelFinGaussStepXKernel {n : ℕ} (μ : Measure F) [IsProbabilityMeasure μ]
    (g : F → (Fin n → ℝ)) (i : Fin n) : IsMarkovKernel (finGaussStepXKernel μ g i) := by
  rw [finGaussStepXKernel_def]; exact Kernel.IsMarkovKernel.map _ (measurable_of_finite _)

/-- Every fiber of `finGaussStepXKernel` is finitely supported, hence in `L^2`. -/
theorem memLp_id_two_finGaussStepXKernel {n : ℕ} (μ : Measure F) [IsProbabilityMeasure μ]
    (g : F → (Fin n → ℝ)) (i : Fin n) (y : EuclideanSpace ℝ (Fin i.1)) :
    MemLp id 2 (finGaussStepXKernel μ g i y) := by
  rw [finGaussStepXKernel_def, Kernel.map_apply _ (measurable_of_finite _),
    memLp_map_measure_iff aestronglyMeasurable_id (measurable_of_finite _).aemeasurable]
  exact MemLp.of_discrete (μ := finGaussPrefixPost μ g i.1 i.2.le y) (f := fun x ↦ g x i) (p := 2)

/-- Uniform second-moment bound for `finGaussStepXKernel`, guaranteeing integrability. -/
theorem integrable_sq_finGaussStepXKernel {n : ℕ} (μ : Measure F) [IsProbabilityMeasure μ]
    (g : F → (Fin n → ℝ)) (i : Fin n) :
    Integrable (fun y ↦ ∫ x, x ^ 2 ∂finGaussStepXKernel μ g i y)
      (finGaussPrefixMix μ g i.1 i.2.le) := by
  let M : ℝ := ∑ x : F, (g x i) ^ 2
  have hmeas : Measurable (fun y ↦ ∫ x, x ^ 2 ∂finGaussStepXKernel μ g i y) :=
    (StronglyMeasurable.integral_kernel_prod_right (κ := finGaussStepXKernel μ g i)
      (f := fun _ (x : ℝ) ↦ x ^ 2) (by fun_prop)).measurable
  refine (integrable_const M).mono' hmeas.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
  rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _), finGaussStepXKernel_def,
    Kernel.map_apply _ (measurable_of_finite _),
    integral_map (measurable_of_finite _).aemeasurable (continuous_pow 2).aestronglyMeasurable]
  calc ∫ x, (g x i) ^ 2 ∂finGaussPrefixPost μ g i.1 i.2.le y
      ≤ ∫ _, M ∂finGaussPrefixPost μ g i.1 i.2.le y := by
        refine integral_mono Integrable.of_finite (integrable_const M) fun x ↦ ?_
        exact Finset.single_le_sum (f := fun x' : F ↦ (g x' i) ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ x)
    _ = M := by simp

private def snocEquivEuclidean (m : ℕ) :
    EuclideanSpace ℝ (Fin (m + 1)) ≃ᵐ
      EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin 1) where
  toFun v := (WithLp.toLp 2 fun j : Fin m ↦ v j.castSucc,
    WithLp.toLp 2 fun _ : Fin 1 ↦ v (Fin.last m))
  invFun p := WithLp.toLp 2 (Fin.snoc (fun j : Fin m ↦ p.1 j) (p.2 0))
  left_inv v := by ext k; refine Fin.lastCases ?_ ?_ k <;> simp
  right_inv p := by
    ext i
    · simp
    · rw [Fin.eq_zero i]; simp
  measurable_toFun :=
    ((WithLp.measurable_toLp 2 _).comp (Measurable.of_eval fun j : Fin m ↦
      (EuclideanSpace.proj (𝕜 := ℝ) j.castSucc).continuous.measurable)).prodMk
    ((WithLp.measurable_toLp 2 _).comp (Measurable.of_eval fun _ : Fin 1 ↦
      (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last m)).continuous.measurable))
  measurable_invFun :=
    (WithLp.measurable_toLp 2 _).comp (Measurable.of_eval fun k : Fin (m + 1) ↦ by
      refine Fin.lastCases ?_ ?_ k
      · simp only [Fin.snoc_last]
        exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.measurable.comp measurable_snd
      · intro j; simp only [Fin.snoc_castSucc]
        exact (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable.comp measurable_fst)

private lemma snocEquivEuclidean_norm_sq {m : ℕ} (v : EuclideanSpace ℝ (Fin (m + 1))) :
    ‖v‖ ^ 2 = ‖(snocEquivEuclidean m v).1‖ ^ 2 + ‖(snocEquivEuclidean m v).2‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, Fin.sum_univ_one]
  rw [Fin.sum_univ_castSucc]
  rfl

private lemma map_snocEquivEuclidean_multivariateGaussian_one {m : ℕ}
    (v : EuclideanSpace ℝ (Fin (m + 1))) :
    (multivariateGaussian v (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)).map
        (snocEquivEuclidean m) =
      (multivariateGaussian (snocEquivEuclidean m v).1 1).prod
        (multivariateGaussian (snocEquivEuclidean m v).2 1) := by
  rw [TauCeti.Probability.multivariateGaussian_one_eq_map_pi,
    TauCeti.Probability.multivariateGaussian_one_eq_map_pi,
    TauCeti.Probability.multivariateGaussian_one_eq_map_pi,
    Measure.map_map (snocEquivEuclidean m).measurable (WithLp.measurable_toLp 2 _),
    Measure.map_prod_map _ _ (WithLp.measurable_toLp 2 _) (WithLp.measurable_toLp 2 _)]
  have hsplit : Measurable (fun x : Fin (m + 1) → ℝ ↦
      (fun j : Fin m ↦ x j.castSucc, fun _ : Fin 1 ↦ x (Fin.last m))) :=
    (Measurable.of_eval fun j ↦ measurable_pi_apply j.castSucc).prodMk
      (Measurable.of_eval fun _ ↦ measurable_pi_apply (Fin.last m))
  have hpi : (Measure.pi fun i : Fin (m + 1) ↦ gaussianReal (v i) 1).map
      (fun x : Fin (m + 1) → ℝ ↦ (fun j : Fin m ↦ x j.castSucc, fun _ : Fin 1 ↦ x (Fin.last m))) =
      (Measure.pi fun j : Fin m ↦ gaussianReal (v j.castSucc) 1).prod
        (Measure.pi fun _ : Fin 1 ↦ gaussianReal (v (Fin.last m)) 1) := by
    refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
    rw [Measure.map_apply hsplit (hs.prod ht)]
    let e' : (Fin (m + 1) → ℝ) ≃ᵐ (Fin m → ℝ) × (Fin 1 → ℝ) :=
      { toFun := fun x ↦ (fun j ↦ x j.castSucc, fun _ ↦ x (Fin.last m))
        invFun := fun p ↦ Fin.snoc p.1 (p.2 0)
        left_inv := fun x ↦ by funext k; refine Fin.lastCases ?_ ?_ k <;> simp
        right_inv := fun ⟨a, b⟩ ↦ Prod.ext
          (funext fun i ↦ Fin.snoc_castSucc (α := fun _ ↦ ℝ) (b 0) a i)
          (funext fun i ↦ by rw [Fin.eq_zero i]; exact Fin.snoc_last (α := fun _ ↦ ℝ) (b 0) a)
        measurable_toFun := hsplit
        measurable_invFun := Measurable.of_eval fun k ↦ by
          refine Fin.lastCases ?_ ?_ k
          · change Measurable (fun p : (Fin m → ℝ) × (Fin 1 → ℝ) ↦
              Fin.snoc (α := fun _ ↦ ℝ) p.1 (p.2 0) (Fin.last m))
            have hlast : (fun p : (Fin m → ℝ) × (Fin 1 → ℝ) ↦
                Fin.snoc (α := fun _ ↦ ℝ) p.1 (p.2 0) (Fin.last m)) = fun p ↦ p.2 0 :=
              funext fun p ↦ Fin.snoc_last (α := fun _ ↦ ℝ) (p.2 0) p.1
            rw [hlast]
            exact (measurable_pi_apply (0 : Fin 1)).comp measurable_snd
          · intro j
            change Measurable (fun p : (Fin m → ℝ) × (Fin 1 → ℝ) ↦
              Fin.snoc (α := fun _ ↦ ℝ) p.1 (p.2 0) j.castSucc)
            have hcast : (fun p : (Fin m → ℝ) × (Fin 1 → ℝ) ↦
                Fin.snoc (α := fun _ ↦ ℝ) p.1 (p.2 0) j.castSucc) = fun p ↦ p.1 j :=
              funext fun p ↦ Fin.snoc_castSucc (α := fun _ ↦ ℝ) (p.2 0) p.1 j
            rw [hcast]
            exact (measurable_pi_apply j).comp measurable_fst }
    have hmp : (Measure.pi fun i : Fin (m + 1) ↦ gaussianReal (v i) 1) =
        ((Measure.pi fun j : Fin m ↦ gaussianReal (v j.castSucc) 1).prod
          (Measure.pi fun _ : Fin 1 ↦ gaussianReal (v (Fin.last m)) 1)).map e'.symm := by
      refine Measure.pi_eq fun u hu ↦ ?_
      rw [Measure.map_apply e'.symm.measurable (MeasurableSet.univ_pi hu)]
      have hpre : e'.symm ⁻¹' Set.univ.pi u =
          Set.univ.pi (fun j : Fin m ↦ u j.castSucc) ×ˢ
            Set.univ.pi (fun _ : Fin 1 ↦ u (Fin.last m)) := by
        ext ⟨a, b⟩
        simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
        constructor
        · intro h
          refine ⟨fun j ↦ ?_, fun k ↦ ?_⟩
          · simpa [e'] using h j.castSucc
          · rw [Fin.eq_zero k]; simpa [e'] using h (Fin.last m)
        · rintro ⟨ha, hb⟩ k
          refine Fin.lastCases ?_ ?_ k
          · simpa [e'] using hb 0
          · intro j; simpa [e'] using ha j
      rw [hpre, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi, Fin.prod_univ_one,
        Fin.prod_univ_castSucc]
    rw [hmp, Measure.map_apply e'.symm.measurable (hsplit (hs.prod ht))]
    have hpre2 : e'.symm ⁻¹' (e' ⁻¹' (s ×ˢ t)) = s ×ˢ t := by ext p; simp
    change ((Measure.pi fun j : Fin m ↦ gaussianReal (v j.castSucc) 1).prod
      (Measure.pi fun _ : Fin 1 ↦ gaussianReal (v (Fin.last m)) 1))
        (e'.symm ⁻¹' (e' ⁻¹' (s ×ˢ t))) = _
    rw [hpre2, Measure.prod_prod]
  have h1 : (fun i : Fin m ↦ gaussianReal (((snocEquivEuclidean m) v).1 i) 1) =
      fun j : Fin m ↦ gaussianReal (v j.castSucc) 1 := rfl
  have h2 : (fun i : Fin 1 ↦ gaussianReal (((snocEquivEuclidean m) v).2 i) 1) =
      fun _ : Fin 1 ↦ gaussianReal (v (Fin.last m)) 1 := rfl
  rw [h1, h2, ← hpi,
    Measure.map_map ((WithLp.measurable_toLp 2 _).prodMap (WithLp.measurable_toLp 2 _)) hsplit]
  rfl

private lemma compProd_bayes_map_prod_eq {ι₁ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    {Y : Type*} [MeasurableSpace Y] (μ : Measure F) [IsProbabilityMeasure μ]
    (g₁ : F → EuclideanSpace ℝ ι₁) (κ₂ : Kernel F Y) [IsMarkovKernel κ₂] :
    finGaussMix μ g₁ ⊗ₘ (κ₂ ∘ₖ finGaussPosteriorKernel μ g₁) =
      (μ ⊗ₘ (gaussianMeanKernel g₁ (measurable_of_finite g₁) 1 ×ₖ κ₂)).snd := by
  ext s hs
  rw [Measure.compProd_apply hs, Measure.snd_apply hs,
    Measure.compProd_apply (measurable_snd hs)]
  have hba := finGaussPosteriorKernel_bayes μ g₁
  have hmeas_q : Measurable (fun q : F × EuclideanSpace ℝ ι₁ ↦ κ₂ q.1 (Prod.mk q.2 ⁻¹' s)) := by
    have h1 : ∀ x : F, Measurable (fun y : EuclideanSpace ℝ ι₁ ↦ κ₂ x (Prod.mk y ⁻¹' s)) :=
      fun x ↦ Kernel.measurable_kernel_prodMk_left (κ := Kernel.const (EuclideanSpace ℝ ι₁) (κ₂ x))
        hs
    exact measurable_from_prod_countable_right fun x ↦ h1 x
  have hstep : ∫⁻ y, (κ₂ ∘ₖ finGaussPosteriorKernel μ g₁) y (Prod.mk y ⁻¹' s) ∂finGaussMix μ g₁ =
      ∫⁻ p : EuclideanSpace ℝ ι₁ × F, κ₂ p.2 (Prod.mk p.1 ⁻¹' s)
        ∂(finGaussMix μ g₁ ⊗ₘ finGaussPosteriorKernel μ g₁) := by
    rw [Measure.lintegral_compProd (f := fun p : EuclideanSpace ℝ ι₁ × F ↦
      κ₂ p.2 (Prod.mk p.1 ⁻¹' s)) (hmeas_q.comp measurable_swap)]
    refine lintegral_congr fun y ↦ ?_
    rw [Kernel.comp_apply' _ _ _ (measurable_prodMk_left hs)]
  rw [hstep]
  have hswap : ∫⁻ p : EuclideanSpace ℝ ι₁ × F, κ₂ p.2 (Prod.mk p.1 ⁻¹' s)
      ∂(finGaussMix μ g₁ ⊗ₘ finGaussPosteriorKernel μ g₁) =
      ∫⁻ q : F × EuclideanSpace ℝ ι₁, κ₂ q.1 (Prod.mk q.2 ⁻¹' s)
        ∂(((finGaussMix μ g₁) ⊗ₘ finGaussPosteriorKernel μ g₁).map Prod.swap) := by
    rw [lintegral_map hmeas_q measurable_swap]; rfl
  rw [hswap, hba, Measure.lintegral_compProd hmeas_q, lintegral_fintype, lintegral_fintype]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  congr 1
  have hpre : Prod.mk x ⁻¹' (Prod.snd ⁻¹' s) = s := rfl
  rw [Kernel.prod_apply, hpre, Measure.prod_apply hs]

private lemma chainRule_step {n : ℕ} (μ : Measure F) [IsProbabilityMeasure μ]
    (g : F → (Fin n → ℝ)) (m : ℕ) (hm : m + 1 ≤ n) :
    (relDiffEntropy volume (finGaussPrefixMix μ g (m + 1) hm)).toReal =
      (relDiffEntropy volume (finGaussPrefixMix μ g m (Nat.le_of_succ_le hm))).toReal +
        condDiffEntropyReal volume (finGaussPrefixMix μ g m (Nat.le_of_succ_le hm))
          (kernelConv (finGaussStepXKernel μ g ⟨m, hm⟩) (gaussianReal 0 1)) := by
  set i : Fin n := ⟨m, hm⟩
  set νm := finGaussPrefixMix μ g m (Nat.le_of_succ_le hm)
  set νm1 := finGaussPrefixMix μ g (m + 1) hm
  set post := finGaussPrefixPost μ g m (Nat.le_of_succ_le hm)
  set κ₁ : Kernel F (EuclideanSpace ℝ (Fin 1)) :=
    gaussianMeanKernel (fun x ↦ realToEuclideanFin1 (g x i)) (measurable_of_finite _) 1
  set κstep : Kernel (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin 1)) := κ₁ ∘ₖ post
  have hstep_eq : νm1.map (snocEquivEuclidean m) = νm ⊗ₘ κstep := by
    have hba := compProd_bayes_map_prod_eq μ (fun x ↦ prefixVec m (Nat.le_of_succ_le hm) (g x)) κ₁
    rw [show finGaussMix μ (fun x ↦ prefixVec m (Nat.le_of_succ_le hm) (g x)) = νm from rfl,
      show finGaussPosteriorKernel μ (fun x ↦ prefixVec m (Nat.le_of_succ_le hm) (g x)) =
        post from rfl] at hba
    rw [hba]
    ext s hs
    rw [Measure.map_apply (snocEquivEuclidean m).measurable hs,
      show νm1 = finGaussMix μ (fun x ↦ prefixVec (m + 1) hm (g x)) from rfl,
      finGaussMix_apply μ _ ((snocEquivEuclidean m).measurable hs),
      Measure.snd_apply hs, Measure.compProd_apply (measurable_snd hs), lintegral_fintype]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [mul_comm (μ {x})]
    congr 1
    rw [← Measure.map_apply (snocEquivEuclidean m).measurable hs,
      map_snocEquivEuclidean_multivariateGaussian_one, Kernel.prod_apply,
      gaussianMeanKernel_apply, gaussianMeanKernel_apply]
    have h1 : (snocEquivEuclidean m (prefixVec (m + 1) hm (g x))).1 =
        prefixVec m (Nat.le_of_succ_le hm) (g x) := by ext j; rfl
    have h2 : (snocEquivEuclidean m (prefixVec (m + 1) hm (g x))).2 =
        realToEuclideanFin1 (g x i) := by
      ext k; rw [Fin.eq_zero k]
      change g x ⟨m, _⟩ = realToEuclideanFin1 (g x i) 0
      exact (realToEuclideanFin1_apply (g x i) 0).symm
    rw [h1, h2]
    rfl
  set Nm : Measure (EuclideanSpace ℝ (Fin m)) := multivariateGaussian 0 1
  set N1 : Measure (EuclideanSpace ℝ (Fin 1)) := multivariateGaussian 0 1
  set Nm1 : Measure (EuclideanSpace ℝ (Fin (m + 1))) := multivariateGaussian 0 1
  have hN_map : Nm1.map (snocEquivEuclidean m) = Nm ⊗ₘ Kernel.const _ N1 := by
    have h := map_snocEquivEuclidean_multivariateGaussian_one (0 : EuclideanSpace ℝ (Fin (m + 1)))
    have h1 : (snocEquivEuclidean m 0).1 = 0 := by ext j; rfl
    have h2 : (snocEquivEuclidean m 0).2 = 0 := by ext j; rfl
    rw [h1, h2] at h
    simpa only [Measure.compProd_const] using h
  have hkl_chain : klDiv νm1 Nm1 = klDiv νm Nm + ∫⁻ y, klDiv (κstep y) N1 ∂νm := by
    rw [← klDiv_map_measurableEquiv νm1 Nm1 (snocEquivEuclidean m), hstep_eq, hN_map,
      TauCeti.klDiv_compProd_eq_add_lintegral]
    rfl
  have h2_m1 : MemLp id 2 νm1 := finGaussMix_memLp_two μ _
  have h2_m : MemLp id 2 νm := finGaussMix_memLp_two μ _
  have hbot_m1 : relDiffEntropy volume νm1 ≠ ⊥ := finGaussMix_relDiffEntropy_ne_bot μ _
  have hbot_m : relDiffEntropy volume νm ≠ ⊥ := finGaussMix_relDiffEntropy_ne_bot μ _
  have hbr_m1 := toReal_klDiv_multivariateGaussian_one_eq_sub_relDiffEntropy h2_m1
  have hbr_m := toReal_klDiv_multivariateGaussian_one_eq_sub_relDiffEntropy h2_m
  have hkl_m1_ne : klDiv νm1 Nm1 ≠ ∞ := hbr_m1.1.mp hbot_m1
  have hkl_m_ne : klDiv νm Nm ≠ ∞ := hbr_m.1.mp hbot_m
  have hlint_ne : ∫⁻ y, klDiv (κstep y) N1 ∂νm ≠ ∞ := by
    have hsum : klDiv νm Nm + ∫⁻ y, klDiv (κstep y) N1 ∂νm ≠ ∞ := hkl_chain ▸ hkl_m1_ne
    exact (ENNReal.add_ne_top.mp hsum).2
  have hκ_memLp (y : EuclideanSpace ℝ (Fin m)) : MemLp id 2 (κstep y) :=
    finGaussMix_memLp_two (post y) _
  have hκ_bot (y : EuclideanSpace ℝ (Fin m)) : relDiffEntropy volume (κstep y) ≠ ⊥ :=
    finGaussMix_relDiffEntropy_ne_bot (post y) _
  have hκ_br (y : EuclideanSpace ℝ (Fin m)) :
      klDiv (κstep y) N1 ≠ ∞ ∧
        (klDiv (κstep y) N1).toReal =
          2⁻¹ * (Real.log (2 * Real.pi) + ∫ z, ‖z‖ ^ 2 ∂κstep y) -
            (relDiffEntropy volume (κstep y)).toReal := by
    have hb := toReal_klDiv_multivariateGaussian_one_eq_sub_relDiffEntropy (hκ_memLp y)
    refine ⟨hb.1.mp (hκ_bot y), ?_⟩
    have h2 := hb.2 (hκ_bot y)
    rw [Fintype.card_fin, Nat.cast_one, one_mul] at h2
    exact h2
  have hnorm_comp : Integrable (fun z : EuclideanSpace ℝ (Fin 1) ↦ ‖z‖ ^ 2) (κstep ∘ₘ νm) := by
    have hsnd : κstep ∘ₘ νm = νm1.map (Prod.snd ∘ snocEquivEuclidean m) := by
      rw [← Measure.snd_compProd, ← hstep_eq, Measure.snd,
        Measure.map_map measurable_snd (snocEquivEuclidean m).measurable]
    rw [hsnd, integrable_map_measure (by fun_prop)
      (measurable_snd.comp (snocEquivEuclidean m).measurable).aemeasurable]
    exact ((memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).mp h2_m1).mono'
      (by fun_prop) (ae_of_all _ fun v ↦ by
        simp only [Function.comp_apply, id_eq, Real.norm_of_nonneg (sq_nonneg _)]
        linarith [snocEquivEuclidean_norm_sq v, sq_nonneg ‖(snocEquivEuclidean m v).1‖])
  have hint_norm : Integrable (fun y ↦ ∫ z, ‖z‖ ^ 2 ∂κstep y) νm := by
    simpa only [Real.norm_of_nonneg (sq_nonneg _)] using
      Measure.integrable_integral_norm_of_integrable_comp hnorm_comp
  have hint_ent : Integrable (fun y ↦ (relDiffEntropy volume (κstep y)).toReal) νm := by
    have : IsMarkovKernel (finGaussStepXKernel μ g i) :=
      instIsMarkovKernelFinGaussStepXKernel μ g i
    have heq : (fun y ↦ (relDiffEntropy volume (κstep y)).toReal) =
        fun y ↦ (diffEntropy (finGaussStepXKernel μ g i y ∗ gaussianReal 0 1)).toReal :=
      funext fun y ↦ by
        rw [← kernelConv_apply, ← relDiffEntropy_map_realToEuclideanFin1,
          finGaussStepXKernel_def, kernelConv_map_realToEuclideanFin1_eq_comp]
    rw [heq]
    simpa only [Real.toNNReal_one] using integrable_toReal_diffEntropy_conv_gaussianReal
      (ae_of_all _ (memLp_id_two_finGaussStepXKernel μ g i))
      (integrable_sq_finGaussStepXKernel μ g i) zero_lt_one
  have hint_kl : Integrable (fun y ↦ (klDiv (κstep y) N1).toReal) νm :=
    ((((integrable_const _).add hint_norm).const_mul 2⁻¹).sub hint_ent).congr
      (ae_of_all _ fun y ↦ (hκ_br y).2.symm)
  have hlint_toReal : (∫⁻ y, klDiv (κstep y) N1 ∂νm).toReal =
      ∫ y, (klDiv (κstep y) N1).toReal ∂νm := by
    have hof : ∫⁻ y, klDiv (κstep y) N1 ∂νm =
        ENNReal.ofReal (∫ y, (klDiv (κstep y) N1).toReal ∂νm) := by
      rw [ofReal_integral_eq_lintegral_ofReal hint_kl (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg)]
      exact lintegral_congr fun y ↦ (ENNReal.ofReal_toReal (hκ_br y).1).symm
    rw [hof, ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ ENNReal.toReal_nonneg)]
  have htoReal : (klDiv νm1 Nm1).toReal =
      (klDiv νm Nm).toReal + ∫ y, (klDiv (κstep y) N1).toReal ∂νm := by
    rw [hkl_chain, ENNReal.toReal_add hkl_m_ne hlint_ne, hlint_toReal]
  have hnorm_split : ∫ v, ‖v‖ ^ 2 ∂νm1 =
      (∫ y, ‖y‖ ^ 2 ∂νm) + ∫ y, (∫ z, ‖z‖ ^ 2 ∂κstep y) ∂νm := by
    have hfst_eq : (νm ⊗ₘ κstep).fst = νm := Measure.fst_compProd νm κstep
    have h1 : ∫ v, ‖(snocEquivEuclidean m v).1‖ ^ 2 ∂νm1 = ∫ y, ‖y‖ ^ 2 ∂νm := by
      rw [← hfst_eq, Measure.fst, ← hstep_eq,
        Measure.map_map measurable_fst (snocEquivEuclidean m).measurable,
        integral_map (measurable_fst.comp (snocEquivEuclidean m).measurable).aemeasurable
          (by fun_prop)]
      rfl
    have h2 : ∫ v, ‖(snocEquivEuclidean m v).2‖ ^ 2 ∂νm1 =
        ∫ y, (∫ z, ‖z‖ ^ 2 ∂κstep y) ∂νm := by
      have hcomp_int : Integrable (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin 1) ↦
          ‖p.2‖ ^ 2) (νm ⊗ₘ κstep) :=
        (Measure.integrable_compProd_snd_iff hnorm_comp.aestronglyMeasurable).mpr hnorm_comp
      rw [← Measure.integral_compProd hcomp_int, ← hstep_eq,
        integral_map (snocEquivEuclidean m).measurable.aemeasurable (by fun_prop)]
    have hi1 : Integrable (fun v : EuclideanSpace ℝ (Fin (m + 1)) ↦
        ‖(snocEquivEuclidean m v).1‖ ^ 2) νm1 :=
      ((memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).mp h2_m1).mono' (by fun_prop)
        (ae_of_all _ fun v ↦ by
          simp only [id_eq, Real.norm_of_nonneg (sq_nonneg _)]
          linarith [snocEquivEuclidean_norm_sq v, sq_nonneg ‖(snocEquivEuclidean m v).2‖])
    have hi2 : Integrable (fun v : EuclideanSpace ℝ (Fin (m + 1)) ↦
        ‖(snocEquivEuclidean m v).2‖ ^ 2) νm1 :=
      ((memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).mp h2_m1).mono' (by fun_prop)
        (ae_of_all _ fun v ↦ by
          simp only [id_eq, Real.norm_of_nonneg (sq_nonneg _)]
          linarith [snocEquivEuclidean_norm_sq v, sq_nonneg ‖(snocEquivEuclidean m v).1‖])
    have hpt : (fun v : EuclideanSpace ℝ (Fin (m + 1)) ↦ ‖v‖ ^ 2) =
        fun v ↦ ‖(snocEquivEuclidean m v).1‖ ^ 2 + ‖(snocEquivEuclidean m v).2‖ ^ 2 :=
      funext snocEquivEuclidean_norm_sq
    rw [hpt, integral_add hi1 hi2, h1, h2]
  have hint_kl_eval : ∫ y, (klDiv (κstep y) N1).toReal ∂νm =
      2⁻¹ * (Real.log (2 * Real.pi) + ∫ y, (∫ z, ‖z‖ ^ 2 ∂κstep y) ∂νm) -
        condDiffEntropyReal volume νm κstep := by
    have hconst_add : Integrable (fun y ↦
        2⁻¹ * (Real.log (2 * Real.pi) + ∫ z, ‖z‖ ^ 2 ∂κstep y)) νm :=
      ((integrable_const _).add hint_norm).const_mul 2⁻¹
    rw [integral_congr_ae (ae_of_all _ fun y ↦ (hκ_br y).2),
      integral_sub hconst_add hint_ent, integral_const_mul,
      integral_add (integrable_const _) hint_norm,
      integral_const, probReal_univ, one_smul, condDiffEntropyReal_def]
  rw [hbr_m1.2 hbot_m1, hbr_m.2 hbot_m, hint_kl_eval, hnorm_split,
    Fintype.card_fin, Fintype.card_fin, Nat.cast_add, Nat.cast_one] at htoReal
  have hcond_eq : condDiffEntropyReal volume νm κstep =
      condDiffEntropyReal volume νm (kernelConv (finGaussStepXKernel μ g i) (gaussianReal 0 1)) :=
    (condDiffEntropyReal_step_eq_fin1 νm post (fun x ↦ g x i)).symm
  rw [hcond_eq] at htoReal
  linarith

/-- **Exact differential entropy chain rule for finite Gaussian mixtures on
`EuclideanSpace ℝ (Fin n)`**:
`h(Y^n) = ∑_{i : Fin n} h(Y_i | Y^{<i})`. -/
theorem relDiffEntropy_finGaussMix_chainRule {n : ℕ} (μ : Measure F) [IsProbabilityMeasure μ]
    (g : F → (Fin n → ℝ)) :
    (relDiffEntropy volume (finGaussMix μ (fun x ↦ WithLp.toLp 2 (g x)))).toReal =
      ∑ i : Fin n, condDiffEntropyReal volume (finGaussPrefixMix μ g i.1 i.2.le)
        (kernelConv (finGaussStepXKernel μ g i) (gaussianReal 0 1)) := by
  have haux : ∀ m (hm : m ≤ n),
      (relDiffEntropy volume (finGaussPrefixMix μ g m hm)).toReal =
        ∑ j : Fin m, condDiffEntropyReal volume
          (finGaussPrefixMix μ g j.1 (j.2.le.trans hm))
          (kernelConv (finGaussStepXKernel μ g ⟨j.1, j.2.trans_le hm⟩) (gaussianReal 0 1)) := by
    intro m
    induction m with
    | zero =>
      intro hm
      have hzero : finGaussPrefixMix μ g 0 hm =
          multivariateGaussian (0 : EuclideanSpace ℝ (Fin 0)) 1 := by
        rw [finGaussPrefixMix_def, finGaussMix_def]
        have hfun : (fun x : F ↦ prefixVec 0 hm (g x)) = fun _ ↦ (0 : EuclideanSpace ℝ (Fin 0)) :=
          funext fun _ ↦ Subsingleton.elim _ _
        simp_rw [hfun]
        ext s hs
        rw [Measure.bind_apply hs (Kernel.aemeasurable _), lintegral_fintype]
        simp_rw [gaussianMeanKernel_apply]
        rw [← Finset.mul_sum, sum_measure_singleton, Finset.coe_univ, measure_univ, mul_one]
      rw [hzero, toReal_relDiffEntropy_multivariateGaussian_one]
      simp
    | succ m ih =>
      intro hm
      rw [chainRule_step μ g m hm, ih (Nat.le_of_succ_le hm), Fin.sum_univ_castSucc]
      rfl
  have htop : finGaussPrefixMix μ g n le_rfl = finGaussMix μ (fun x ↦ WithLp.toLp 2 (g x)) := rfl
  rw [← htop, haux n le_rfl]

private lemma map_scale_add_multivariateGaussian_one {m : ℕ} (v : EuclideanSpace ℝ (Fin m))
    {b : ℝ} (hb : |b| < 1) :
    ((multivariateGaussian v (1 : Matrix (Fin m) (Fin m) ℝ)).prod
      (multivariateGaussian 0 ((1 - b ^ 2) • (1 : Matrix (Fin m) (Fin m) ℝ)))).map
        (fun p ↦ b • p.1 + p.2) =
      multivariateGaussian (b • v) (1 : Matrix (Fin m) (Fin m) ℝ) := by
  have hb2_lt : b ^ 2 < 1 := by
    rw [← sq_abs]; exact (sq_lt_one_iff₀ (abs_nonneg b)).mpr hb
  have h1mb2 : 0 < 1 - b ^ 2 := sub_pos.mpr hb2_lt
  have hscale : (multivariateGaussian v (1 : Matrix (Fin m) (Fin m) ℝ)).map (fun x ↦ b • x) =
      multivariateGaussian (b • v) ((b ^ 2) • (1 : Matrix (Fin m) (Fin m) ℝ)) := by
    have haff := TauCeti.Probability.map_affine_multivariateGaussian v
      (Matrix.PosDef.one (n := Fin m)).posSemidef (b • (1 : Matrix (Fin m) (Fin m) ℝ)) 0
    have hlin : (fun x : EuclideanSpace ℝ (Fin m) ↦
        (b • (1 : Matrix (Fin m) (Fin m) ℝ)).toEuclideanLin x + 0) = fun x ↦ b • x := by
      funext x; ext j; simp
    have hmat : (b • (1 : Matrix (Fin m) (Fin m) ℝ)) * 1 *
        (b • (1 : Matrix (Fin m) (Fin m) ℝ)).transpose = (b ^ 2) • 1 := by
      simp [sq, smul_smul]
    rw [hlin, hmat] at haff
    have hmean : (b • (1 : Matrix (Fin m) (Fin m) ℝ)).toEuclideanLin v + 0 = b • v :=
      congrFun hlin v
    rwa [hmean] at haff
  have hconv_eq : ((multivariateGaussian v (1 : Matrix (Fin m) (Fin m) ℝ)).prod
      (multivariateGaussian 0 ((1 - b ^ 2) • (1 : Matrix (Fin m) (Fin m) ℝ)))).map
        (fun p ↦ b • p.1 + p.2) =
      ((multivariateGaussian v 1).map (fun x ↦ b • x)) ∗
        multivariateGaussian 0 ((1 - b ^ 2) • (1 : Matrix (Fin m) (Fin m) ℝ)) := by
    rw [Measure.conv]
    nth_rw 2 [← Measure.map_id (μ := multivariateGaussian 0 ((1 - b ^ 2) • (1 : Matrix _ _ ℝ)))]
    rw [Measure.map_prod_map _ _ (measurable_const_smul b) measurable_id,
      Measure.map_map measurable_add ((measurable_const_smul b).prodMap measurable_id)]
    rfl
  rw [hconv_eq, hscale,
    TauCeti.Probability.multivariateGaussian_conv_multivariateGaussian (b • v) 0
      (Matrix.PosDef.one.posSemidef.smul (sq_nonneg b))
      (Matrix.PosDef.one.posSemidef.smul h1mb2.le),
    add_zero, ← add_smul]
  have h1 : b ^ 2 + (1 - b ^ 2) = 1 := by ring
  rw [h1, one_smul]

private lemma mutualInfo_prod_indep_eq {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSpace.CountableOrCountablyGenerated (α × β) γ]
    (σ : Measure (α × β)) (τ : Measure γ)
    [IsProbabilityMeasure σ] [IsProbabilityMeasure τ] :
    mutualInfo ((σ.prod τ).map fun p : (α × β) × γ ↦ ((p.1.1, p.2), p.1.2)) = mutualInfo σ := by
  let e : (α × β) × γ ≃ᵐ (α × γ) × β :=
    { toFun := fun p ↦ ((p.1.1, p.2), p.1.2)
      invFun := fun q ↦ ((q.1.1, q.2), q.1.2)
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      measurable_toFun :=
        ((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk
          (measurable_snd.comp measurable_fst)
      measurable_invFun :=
        ((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk
          (measurable_snd.comp measurable_fst) }
  change mutualInfo ((σ.prod τ).map e) = mutualInfo σ
  have hfst : ((σ.prod τ).map e).fst = σ.fst.prod τ := by
    rw [Measure.fst, Measure.map_map measurable_fst e.measurable]
    have hcomp : (Prod.fst ∘ (e : (α × β) × γ → (α × γ) × β)) = Prod.map Prod.fst id := rfl
    rw [hcomp, ← Measure.map_prod_map σ τ measurable_fst measurable_id, Measure.map_id]
    rfl
  have hsnd : ((σ.prod τ).map e).snd = σ.snd := by
    rw [Measure.snd, Measure.map_map measurable_snd e.measurable]
    have hcomp : (Prod.snd ∘ (e : (α × β) × γ → (α × γ) × β)) = Prod.snd ∘ Prod.fst := rfl
    rw [hcomp, ← Measure.map_map measurable_snd measurable_fst, ← Measure.fst, Measure.fst_prod]
    rfl
  have hprod : ((σ.prod τ).map e).fst.prod ((σ.prod τ).map e).snd =
      ((σ.fst.prod σ.snd).prod τ).map e := by
    rw [hfst, hsnd]
    refine Measure.prod_eq fun A B hA hB ↦ ?_
    rw [Measure.map_apply e.measurable (hA.prod hB), Measure.prod_apply (e.measurable (hA.prod hB)),
      Measure.prod_apply hA]
    have hmeas_l : Measurable (fun a : α ↦ τ (Prod.mk a ⁻¹' A)) :=
      Kernel.measurable_kernel_prodMk_left (κ := Kernel.const α τ) hA
    have haux (a : α) :
        ∫⁻ b, τ (Prod.mk (a, b) ⁻¹' (e ⁻¹' (A ×ˢ B))) ∂σ.snd =
          τ (Prod.mk a ⁻¹' A) * σ.snd B := by
      have hpt (b : β) : τ (Prod.mk (a, b) ⁻¹' (e ⁻¹' (A ×ˢ B))) =
          B.indicator (fun _ ↦ τ (Prod.mk a ⁻¹' A)) b := by
        by_cases hb : b ∈ B
        · simp [hb, e, Set.preimage]
        · have hempty : Prod.mk (a, b) ⁻¹' (e ⁻¹' (A ×ˢ B)) = ∅ := by
            ext c; simp [e, hb]
          simp [hb, hempty]
      simp_rw [hpt]
      rw [lintegral_indicator hB, setLIntegral_const, mul_comm]
    have hmeas_ab : Measurable (fun x : α × β ↦ τ (Prod.mk x ⁻¹' (e ⁻¹' (A ×ˢ B)))) :=
      Kernel.measurable_kernel_prodMk_left (κ := Kernel.const (α × β) τ) (e.measurable (hA.prod hB))
    rw [lintegral_prod _ hmeas_ab.aemeasurable]
    simp_rw [haux]
    rw [lintegral_mul_const _ hmeas_l]
  rw [mutualInfo_def, hprod, klDiv_map_measurableEquiv (σ.prod τ) ((σ.fst.prod σ.snd).prod τ) e,
    ← Measure.compProd_const, ← Measure.compProd_const, TauCeti.klDiv_compProd_eq_add_lintegral]
  simp [mutualInfo_def]

private lemma kernel_map_map {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (κ : Kernel α β) {f : β → γ} {g : γ → ℝ}
    (hf : Measurable f) (hg : Measurable g) :
    (κ.map f).map g = κ.map (g ∘ f) := by
  ext a s hs
  rw [Kernel.map_apply' _ hg _ hs, Kernel.map_apply' _ hf _ (hg hs),
    Kernel.map_apply' _ (hg.comp hf) _ hs]
  rfl

/-- **Degraded weak-interference step inequality (`|b| < 1`)**: conditioning `b * X_i + Z_{1,i}`
on the less-noisy past `Y₂^{<i} = X^{<i} + Z₂^{<i}` yields conditional differential entropy at
most that conditioned on the degraded past `Y₁^{<i} = b * X^{<i} + Z₁^{<i}`. -/
theorem condDiffEntropyReal_degraded_step_le {n : ℕ} (μ : Measure F) [IsProbabilityMeasure μ]
    (g : F → (Fin n → ℝ)) (i : Fin n) {b : ℝ} (hb : |b| < 1) :
    condDiffEntropyReal volume (finGaussPrefixMix μ g i.1 i.2.le)
      (kernelConv ((finGaussStepXKernel μ g i).map (b * ·)) (gaussianReal 0 1)) ≤
      condDiffEntropyReal volume
        (finGaussPrefixMix μ (fun x j ↦ b * g x j) i.1 i.2.le)
        (kernelConv (finGaussStepXKernel μ (fun x j ↦ b * g x j) i) (gaussianReal 0 1)) := by
  have hb2_lt : b ^ 2 < 1 := by
    rw [← sq_abs]; exact (sq_lt_one_iff₀ (abs_nonneg b)).mpr hb
  set g₁ : F → (Fin n → ℝ) := fun x j ↦ b * g x j
  set ν₂ := finGaussPrefixMix μ g i.1 i.2.le
  set ν₁ := finGaussPrefixMix μ g₁ i.1 i.2.le
  set post₂ := finGaussPrefixPost μ g i.1 i.2.le
  set post₁ := finGaussPrefixPost μ g₁ i.1 i.2.le
  set κy : Kernel F (EuclideanSpace ℝ (Fin 1)) :=
    gaussianMeanKernel (fun x ↦ realToEuclideanFin1 (b * g x i)) (measurable_of_finite _) 1
  set κ₁₂ : Kernel (EuclideanSpace ℝ (Fin i.1)) (EuclideanSpace ℝ (Fin 1)) := κy ∘ₖ post₂
  set κ₁₁ : Kernel (EuclideanSpace ℝ (Fin i.1)) (EuclideanSpace ℝ (Fin 1)) := κy ∘ₖ post₁
  set σ₂ : Measure (EuclideanSpace ℝ (Fin i.1) × EuclideanSpace ℝ (Fin 1)) := ν₂ ⊗ₘ κ₁₂
  set σ₁ : Measure (EuclideanSpace ℝ (Fin i.1) × EuclideanSpace ℝ (Fin 1)) := ν₁ ⊗ₘ κ₁₁
  set N' : Measure (EuclideanSpace ℝ (Fin i.1)) :=
    multivariateGaussian 0 ((1 - b ^ 2) • (1 : Matrix (Fin i.1) (Fin i.1) ℝ))
  have hσ₂_eq : σ₂ = (μ ⊗ₘ (gaussianMeanKernel (fun x ↦ prefixVec i.1 i.2.le (g x))
      (measurable_of_finite _) 1 ×ₖ κy)).snd :=
    compProd_bayes_map_prod_eq μ (fun x ↦ prefixVec i.1 i.2.le (g x)) κy
  have hσ₁_eq : σ₁ = (μ ⊗ₘ (gaussianMeanKernel (fun x ↦ prefixVec i.1 i.2.le (g₁ x))
      (measurable_of_finite _) 1 ×ₖ κy)).snd :=
    compProd_bayes_map_prod_eq μ (fun x ↦ prefixVec i.1 i.2.le (g₁ x)) κy
  let f : (EuclideanSpace ℝ (Fin i.1) × EuclideanSpace ℝ (Fin i.1)) →
      EuclideanSpace ℝ (Fin i.1) := fun p ↦ b • p.1 + p.2
  have hf_m : Measurable f := by fun_prop
  let hdeg : (EuclideanSpace ℝ (Fin i.1) × EuclideanSpace ℝ (Fin 1)) ×
      EuclideanSpace ℝ (Fin i.1) → EuclideanSpace ℝ (Fin i.1) × EuclideanSpace ℝ (Fin 1) :=
    fun p ↦ (b • p.1.1 + p.2, p.1.2)
  have hdeg_m : Measurable hdeg := by fun_prop
  let haug : (EuclideanSpace ℝ (Fin i.1) × EuclideanSpace ℝ (Fin 1)) ×
      EuclideanSpace ℝ (Fin i.1) → (EuclideanSpace ℝ (Fin i.1) × EuclideanSpace ℝ (Fin i.1)) ×
      EuclideanSpace ℝ (Fin 1) := fun p ↦ ((p.1.1, p.2), p.1.2)
  have haug_m : Measurable haug := by fun_prop
  set σ₂_aug := (σ₂.prod N').map haug
  have hmap_eq : σ₂_aug.map (Prod.map f id) = σ₁ := by
    have hcomp : Prod.map f id ∘ haug = hdeg := rfl
    rw [Measure.map_map (hf_m.prodMap measurable_id) haug_m, hcomp]
    ext s hs
    have hmeas_p : Measurable (fun q : EuclideanSpace ℝ (Fin i.1) × EuclideanSpace ℝ (Fin 1) ↦
        N' (Prod.mk q ⁻¹' (hdeg ⁻¹' s))) :=
      Kernel.measurable_kernel_prodMk_left (κ := Kernel.const _ N') (hdeg_m hs)
    rw [Measure.map_apply hdeg_m hs, Measure.prod_apply (hdeg_m hs),
      hσ₂_eq, hσ₁_eq, Measure.snd_apply hs, Measure.compProd_apply (measurable_snd hs),
      Measure.snd, lintegral_map hmeas_p measurable_snd,
      Measure.lintegral_compProd (f := fun a : F × _ ↦ N' (Prod.mk a.2 ⁻¹' (hdeg ⁻¹' s)))
        (hmeas_p.comp measurable_snd),
      lintegral_fintype, lintegral_fintype]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    congr 1
    rw [Kernel.prod_apply, Kernel.prod_apply, gaussianMeanKernel_apply, gaussianMeanKernel_apply]
    have hscale_x :
        (((multivariateGaussian (prefixVec i.1 i.2.le (g x)) 1).prod (κy x)).prod N').map hdeg =
          (multivariateGaussian (prefixVec i.1 i.2.le (g₁ x)) 1).prod (κy x) := by
      have hsm : prefixVec i.1 i.2.le (g₁ x) = b • prefixVec i.1 i.2.le (g x) := by
        ext j; simp [prefixVec, g₁]
      rw [hsm, ← map_scale_add_multivariateGaussian_one (prefixVec i.1 i.2.le (g x)) hb]
      refine (Measure.prod_eq fun A B hA hB ↦ ?_).symm
      rw [Measure.map_apply hdeg_m (hA.prod hB), Measure.map_apply hf_m hA,
        Measure.prod_apply (hdeg_m (hA.prod hB)), Measure.prod_apply (hf_m hA)]
      have hmeas_ab : Measurable (fun q : EuclideanSpace ℝ (Fin i.1) × EuclideanSpace ℝ (Fin 1) ↦
          N' (Prod.mk q ⁻¹' (hdeg ⁻¹' (A ×ˢ B)))) :=
        Kernel.measurable_kernel_prodMk_left (κ := Kernel.const _ N') (hdeg_m (hA.prod hB))
      rw [lintegral_prod _ hmeas_ab.aemeasurable]
      have hinner (y : EuclideanSpace ℝ (Fin i.1)) :
          ∫⁻ z, N' (Prod.mk (y, z) ⁻¹' (hdeg ⁻¹' (A ×ˢ B))) ∂κy x =
            N' (Prod.mk y ⁻¹' (f ⁻¹' A)) * κy x B := by
        have hpt (z : EuclideanSpace ℝ (Fin 1)) :
            N' (Prod.mk (y, z) ⁻¹' (hdeg ⁻¹' (A ×ˢ B))) =
              B.indicator (fun _ ↦ N' (Prod.mk y ⁻¹' (f ⁻¹' A))) z := by
          by_cases hz : z ∈ B
          · simp [hz, hdeg, f, Set.preimage]
          · have hempty : Prod.mk (y, z) ⁻¹' (hdeg ⁻¹' (A ×ˢ B)) = ∅ := by
              ext w; simp [hdeg, hz]
            simp [hz, hempty]
        simp_rw [hpt]
        rw [lintegral_indicator hB, setLIntegral_const, mul_comm]
      simp_rw [hinner]
      have hmeas_a : Measurable (fun y : EuclideanSpace ℝ (Fin i.1) ↦
          N' (Prod.mk y ⁻¹' (f ⁻¹' A))) :=
        Kernel.measurable_kernel_prodMk_left (κ := Kernel.const _ N') (hf_m hA)
      rw [lintegral_mul_const _ hmeas_a]
    have hx := congrArg (fun M ↦ M s) hscale_x
    rw [Measure.map_apply hdeg_m hs, Measure.prod_apply (hdeg_m hs)] at hx
    exact hx
  have hmi_le : mutualInfo σ₁ ≤ mutualInfo σ₂ := by
    rw [← hmap_eq, ← mutualInfo_prod_indep_eq σ₂ N']
    exact mutualInfo_map_prodMap_le σ₂_aug hf_m measurable_id
  have hsnd_eq : κ₁₂ ∘ₘ ν₂ = finGaussMix μ (fun x ↦ realToEuclideanFin1 (b * g x i)) := by
    rw [← Measure.snd_compProd]
    change σ₂.snd = _
    rw [hσ₂_eq, Measure.snd, Measure.snd, Measure.map_map measurable_snd measurable_snd]
    ext s hs
    rw [Measure.map_apply (measurable_snd.comp measurable_snd) hs,
      Measure.compProd_apply ((measurable_snd.comp measurable_snd) hs),
      finGaussMix_apply μ _ hs, lintegral_fintype]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hpre0 : (Prod.mk x ⁻¹' ((Prod.snd ∘ Prod.snd) ⁻¹' s) :
        Set (EuclideanSpace ℝ (Fin i.1) × EuclideanSpace ℝ (Fin 1))) = Prod.snd ⁻¹' s := rfl
    rw [mul_comm (μ {x}), Kernel.prod_apply, hpre0, Measure.prod_apply (measurable_snd hs)]
    have hpre (y : EuclideanSpace ℝ (Fin i.1)) : Prod.mk y ⁻¹' (Prod.snd ⁻¹' s) = s := rfl
    simp_rw [hpre]
    rw [lintegral_const, measure_univ, mul_one, gaussianMeanKernel_apply]
  have hsnd_eq₁ : κ₁₁ ∘ₘ ν₁ = finGaussMix μ (fun x ↦ realToEuclideanFin1 (b * g x i)) := by
    rw [← Measure.snd_compProd]
    change σ₁.snd = _
    rw [hσ₁_eq, Measure.snd, Measure.snd, Measure.map_map measurable_snd measurable_snd]
    ext s hs
    rw [Measure.map_apply (measurable_snd.comp measurable_snd) hs,
      Measure.compProd_apply ((measurable_snd.comp measurable_snd) hs),
      finGaussMix_apply μ _ hs, lintegral_fintype]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hpre0 : (Prod.mk x ⁻¹' ((Prod.snd ∘ Prod.snd) ⁻¹' s) :
        Set (EuclideanSpace ℝ (Fin i.1) × EuclideanSpace ℝ (Fin 1))) = Prod.snd ⁻¹' s := rfl
    rw [mul_comm (μ {x}), Kernel.prod_apply, hpre0, Measure.prod_apply (measurable_snd hs)]
    have hpre (y : EuclideanSpace ℝ (Fin i.1)) : Prod.mk y ⁻¹' (Prod.snd ⁻¹' s) = s := rfl
    simp_rw [hpre]
    rw [lintegral_const, measure_univ, mul_one, gaussianMeanKernel_apply]
  have h2_snd₂ : MemLp id 2 (κ₁₂ ∘ₘ ν₂) := hsnd_eq ▸ finGaussMix_memLp_two μ _
  have h2_snd₁ : MemLp id 2 (κ₁₁ ∘ₘ ν₁) := hsnd_eq₁ ▸ finGaussMix_memLp_two μ _
  have hae₂ : ∀ᵐ y ∂ν₂, relDiffEntropy volume (κ₁₂ y) ≠ ⊥ :=
    ae_of_all _ fun y ↦ finGaussMix_relDiffEntropy_ne_bot (post₂ y) _
  have hae₁ : ∀ᵐ y ∂ν₁, relDiffEntropy volume (κ₁₁ y) ≠ ⊥ :=
    ae_of_all _ fun y ↦ finGaussMix_relDiffEntropy_ne_bot (post₁ y) _
  have hint₂ : Integrable (fun y ↦ (relDiffEntropy volume (κ₁₂ y)).toReal) ν₂ := by
    have : IsMarkovKernel (finGaussStepXKernel μ g i) :=
      instIsMarkovKernelFinGaussStepXKernel μ g i
    have : IsMarkovKernel ((finGaussStepXKernel μ g i).map (b * ·)) :=
      Kernel.IsMarkovKernel.map _ (measurable_const_mul b)
    have heq : (fun y ↦ (relDiffEntropy volume (κ₁₂ y)).toReal) =
        fun y ↦ (diffEntropy (((finGaussStepXKernel μ g i).map (b * ·)) y ∗
          gaussianReal 0 1)).toReal := funext fun y ↦ by
      rw [← kernelConv_apply, ← relDiffEntropy_map_realToEuclideanFin1,
        finGaussStepXKernel_def, kernel_map_map _ (measurable_of_finite _) (measurable_const_mul b),
        kernelConv_map_realToEuclideanFin1_eq_comp]; rfl
    rw [heq]
    have h2b : ∀ᵐ y ∂ν₂, MemLp id 2 (((finGaussStepXKernel μ g i).map (b * ·)) y) :=
      ae_of_all _ fun y ↦ by
        rw [Kernel.map_apply _ (measurable_const_mul b),
          memLp_map_measure_iff aestronglyMeasurable_id (measurable_const_mul b).aemeasurable]
        exact (memLp_id_two_finGaussStepXKernel μ g i y).const_mul b
    have hsqb :
        Integrable (fun y ↦ ∫ x, x ^ 2 ∂((finGaussStepXKernel μ g i).map (b * ·)) y) ν₂ := by
      have hf : (fun y ↦ ∫ x, x ^ 2 ∂((finGaussStepXKernel μ g i).map (b * ·)) y) =
          fun y ↦ b ^ 2 * ∫ x, x ^ 2 ∂finGaussStepXKernel μ g i y := funext fun y ↦ by
        rw [Kernel.map_apply _ (measurable_const_mul b),
          integral_map (measurable_const_mul b).aemeasurable
            (continuous_pow 2).aestronglyMeasurable]
        simp_rw [mul_pow, integral_const_mul]
      rw [hf]; exact (integrable_sq_finGaussStepXKernel μ g i).const_mul (b ^ 2)
    simpa only [Real.toNNReal_one] using
      integrable_toReal_diffEntropy_conv_gaussianReal h2b hsqb zero_lt_one
  have hint₁ : Integrable (fun y ↦ (relDiffEntropy volume (κ₁₁ y)).toReal) ν₁ := by
    have : IsMarkovKernel (finGaussStepXKernel μ g₁ i) :=
      instIsMarkovKernelFinGaussStepXKernel μ g₁ i
    have heq : (fun y ↦ (relDiffEntropy volume (κ₁₁ y)).toReal) =
        fun y ↦ (diffEntropy (finGaussStepXKernel μ g₁ i y ∗ gaussianReal 0 1)).toReal :=
      funext fun y ↦ by
        rw [← kernelConv_apply, ← relDiffEntropy_map_realToEuclideanFin1,
          finGaussStepXKernel_def, kernelConv_map_realToEuclideanFin1_eq_comp]
    rw [heq]
    simpa only [Real.toNNReal_one] using integrable_toReal_diffEntropy_conv_gaussianReal
      (ae_of_all _ (memLp_id_two_finGaussStepXKernel μ g₁ i))
      (integrable_sq_finGaussStepXKernel μ g₁ i) zero_lt_one
  have hmi₂_ne : mutualInfo σ₂ ≠ ∞ :=
    (mutualInfo_compProd_ne_top_and_relDiffEntropy_ne_bot h2_snd₂ hae₂ hint₂).1
  have htoReal_le : (mutualInfo σ₁).toReal ≤ (mutualInfo σ₂).toReal :=
    ENNReal.toReal_mono hmi₂_ne hmi_le
  have hbr₂ := toReal_mutualInfo_compProd_eq_sub_condDiffEntropyReal h2_snd₂ hae₂ hint₂
  have hbr₁ := toReal_mutualInfo_compProd_eq_sub_condDiffEntropyReal h2_snd₁ hae₁ hint₁
  rw [hsnd_eq] at hbr₂
  rw [hsnd_eq₁] at hbr₁
  have hcond₂ : condDiffEntropyReal volume ν₂ κ₁₂ =
      condDiffEntropyReal volume ν₂
        (kernelConv ((finGaussStepXKernel μ g i).map (b * ·)) (gaussianReal 0 1)) := by
    rw [finGaussStepXKernel_def, kernel_map_map _ (measurable_of_finite _) (measurable_const_mul b)]
    exact (condDiffEntropyReal_step_eq_fin1 ν₂ post₂ (fun x ↦ b * g x i)).symm
  have hcond₁ : condDiffEntropyReal volume ν₁ κ₁₁ =
      condDiffEntropyReal volume ν₁ (kernelConv (finGaussStepXKernel μ g₁ i) (gaussianReal 0 1)) :=
    (condDiffEntropyReal_step_eq_fin1 ν₁ post₁ (fun x ↦ b * g x i)).symm
  linarith

/-- **Summed degraded weak-interference inequality (`|b| < 1`)**:
`∑_i h(b X_i + Z_{1,i} | Y₂^{<i}) ≤ h(b X^n + Z₁^n)`. -/
theorem sum_condDiffEntropyReal_degraded_le {n : ℕ} (μ : Measure F) [IsProbabilityMeasure μ]
    (g : F → (Fin n → ℝ)) {b : ℝ} (hb : |b| < 1) :
    ∑ i : Fin n, condDiffEntropyReal volume (finGaussPrefixMix μ g i.1 i.2.le)
      (kernelConv ((finGaussStepXKernel μ g i).map (b * ·)) (gaussianReal 0 1)) ≤
      (relDiffEntropy volume (finGaussMix μ (fun x ↦ WithLp.toLp 2 fun i ↦ b * g x i))).toReal := by
  rw [relDiffEntropy_finGaussMix_chainRule μ (fun x i ↦ b * g x i)]
  exact Finset.sum_le_sum fun i _ ↦ condDiffEntropyReal_degraded_step_le μ g i hb

end ChainRuleAndDegraded

/-! ### 4. Bridge to `gaussNoiseMeasure` -/

section NoiseMeasureBridge

variable {F : Type*} [Finite F] [MeasurableSpace F] [MeasurableSingletonClass F]

/-- Pushing `μ.prod (gaussNoiseMeasure n)` through `(x, z) ↦ (x, toLp (g x + z))` yields
`μ ⊗ₘ gaussianMeanKernel (fun x ↦ WithLp.toLp 2 (g x)) _ 1`. -/
theorem map_prod_add_gaussNoiseMeasure_eq_compProd {n : ℕ} (μ : Measure F)
    (g : F → (Fin n → ℝ)) :
    (μ.prod (gaussNoiseMeasure n)).map
        (fun p : F × (Fin n → ℝ) ↦ (p.1, WithLp.toLp 2 fun i ↦ g p.1 i + p.2 i)) =
      μ ⊗ₘ gaussianMeanKernel (fun x ↦ WithLp.toLp 2 (g x)) (measurable_of_finite _) 1 := by
  let _ := Fintype.ofFinite F
  have hfn : Measurable (fun p : F × (Fin n → ℝ) ↦
      (p.1, WithLp.toLp 2 fun i ↦ g p.1 i + p.2 i)) := by
    refine measurable_fst.prodMk ((WithLp.measurable_toLp 2 _).comp (Measurable.of_eval fun i ↦ ?_))
    exact ((measurable_of_finite fun x ↦ g x i).comp measurable_fst).add
      ((measurable_pi_apply i).comp measurable_snd)
  ext s hs
  rw [Measure.map_apply hfn hs, Measure.prod_apply (hfn hs), Measure.compProd_apply hs,
    lintegral_fintype, lintegral_fintype]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  congr 1
  rw [gaussianMeanKernel_apply, TauCeti.Probability.multivariateGaussian_one_eq_map_pi]
  have hs_m : Measurable (fun z : Fin n → ℝ ↦ fun i ↦ g x i + z i) :=
    Measurable.of_eval fun i ↦ (measurable_const_add (g x i)).comp (measurable_pi_apply i)
  have hpi_shift : Measure.pi (fun i : Fin n ↦ gaussianReal (g x i) 1) =
      (gaussNoiseMeasure n).map (fun z : Fin n → ℝ ↦ fun i ↦ g x i + z i) := by
    rw [gaussNoiseMeasure_def]
    refine Measure.pi_eq fun u hu ↦ ?_
    rw [Measure.map_apply hs_m (MeasurableSet.univ_pi hu)]
    have hpre : (fun z : Fin n → ℝ ↦ fun i ↦ g x i + z i) ⁻¹' Set.univ.pi u =
        Set.univ.pi fun i ↦ (fun t ↦ g x i + t) ⁻¹' u i := by
      ext z; simp
    rw [hpre, Measure.pi_pi]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hg : gaussianReal (g x i) 1 = (gaussianReal 0 1).map (fun t ↦ g x i + t) := by
      rw [gaussianReal_map_const_add, zero_add]
    rw [hg, Measure.map_apply (measurable_const_add _) (hu i)]
  rw [hpi_shift, Measure.map_map (WithLp.measurable_toLp 2 _) hs_m,
    Measure.map_apply ((WithLp.measurable_toLp 2 _).comp hs_m) (measurable_prodMk_left hs)]
  rfl

end NoiseMeasureBridge

section NoiseMeasureMarginalBridge

variable {F : Type*} [MeasurableSpace F] [MeasurableSingletonClass F]

/-- Marginal version: pushing `μ.prod (gaussNoiseMeasure n)` through `(x, z) ↦ toLp (g x + z)`
yields `finGaussMix μ (fun x ↦ WithLp.toLp 2 (g x))`. -/
theorem map_add_gaussNoiseMeasure_eq_finGaussMix {n : ℕ} [Fintype F] (μ : Measure F)
    (g : F → (Fin n → ℝ)) :
    (μ.prod (gaussNoiseMeasure n)).map
        (fun p : F × (Fin n → ℝ) ↦ WithLp.toLp 2 fun i ↦ g p.1 i + p.2 i) =
      finGaussMix μ (fun x ↦ WithLp.toLp 2 (g x)) := by
  have hfn : Measurable (fun p : F × (Fin n → ℝ) ↦
      (p.1, WithLp.toLp 2 fun i ↦ g p.1 i + p.2 i)) := by
    refine measurable_fst.prodMk ((WithLp.measurable_toLp 2 _).comp (Measurable.of_eval fun i ↦ ?_))
    exact ((measurable_of_finite fun x ↦ g x i).comp measurable_fst).add
      ((measurable_pi_apply i).comp measurable_snd)
  have h := congrArg Measure.snd (map_prod_add_gaussNoiseMeasure_eq_compProd μ g)
  rw [Measure.snd, Measure.map_map measurable_snd hfn, Measure.snd_compProd] at h
  exact h

end NoiseMeasureMarginalBridge

end Papers.arxiv_0812_4985

end
