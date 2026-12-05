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

public import Mathlib.Algebra.MvPolynomial.Basic
public import Papers.arxiv_0809_4322.DistributionRegularization
public import Papers.arxiv_0809_4322.NonstandardSmooth
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Basic.Real.Basic

/-!
# Embedding of Schwartz Distributions in ${}^*\mathcal{E}(\mathbb{R}^d)$

Formalization of Section 12 ("Embedding of Schwartz Distributions in
${}^*\mathcal{E}(\mathbb{R}^d)$", `main.tex:1696-1831`) of Guy Berger, "Non-Standard Analysis,
Multiplication of Schwartz Distributions and Delta-Like Solution of Hopf's Equation"
(`arXiv:0809.4322v1`). We define the canonical linear embedding
$\Sigma : \mathcal{D}'(\mathbb{R}^d) \hookrightarrow {}^*\mathcal{E}(\mathbb{R}^d)$ via
$\Sigma(T) = \langle T \ast \varphi \rangle$, prove its injectivity (`Lemma 12.1`), show
that $\Sigma(P) = {}^*P$ on every complex multivariate polynomial $P$ (`Theorem 12.1`,
item `(i)`), and prove that $\Sigma(f) \overset{\rho}{=} {}^*f$ for every smooth function
$f \in \mathcal{E}(\mathbb{R}^d)$ (`Theorem 12.1`, item `(ii)`).

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_0809_4322

open Complex Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions Topology

/-! ## 1. Canonical Embedding $\Sigma$ -/

/-- The canonical linear embedding $\Sigma : \mathcal{D}'(\mathbb{R}^d) \hookrightarrow
{}^*\mathcal{E}(\mathbb{R}^d)$ given by $\Sigma(T) = \langle T \ast \varphi \rangle$
(`Section 12`, `main.tex:1700-1705`). -/
@[expose] def distEmbedding {d : ℕ} [NeZero d] (T : DistSpace d) :
    NonstdSmooth d (⊤ : Opens (EuclideanSpace ℝ (Fin d))) :=
  ((fun φ : TestSpace d ↦ distConvSmooth T φ) :
    NonstdSmooth d (⊤ : Opens (EuclideanSpace ℝ (Fin d))))

theorem distEmbedding_def {d : ℕ} [NeZero d] :
    (distEmbedding (d := d)) =
      fun T ↦ ((fun φ : TestSpace d ↦ distConvSmooth T φ) :
        NonstdSmooth d (⊤ : Opens (EuclideanSpace ℝ (Fin d)))) :=
  rfl

@[simp]
theorem distEmbedding_coe {d : ℕ} [NeZero d] (T : DistSpace d) :
    distEmbedding T =
      ((fun φ : TestSpace d ↦ distConvSmooth T φ) :
        NonstdSmooth d (⊤ : Opens (EuclideanSpace ℝ (Fin d)))) :=
  rfl

/-- Additivity of smooth regularization $T \mapsto T \ast \varphi$. -/
theorem distConvSmooth_add {d : ℕ} (T₁ T₂ : DistSpace d) (φ : TestSpace d) :
    distConvSmooth (T₁ + T₂) φ = distConvSmooth T₁ φ + distConvSmooth T₂ φ := by
  ext x
  change distConvTest (T₁ + T₂) φ x.1 = distConvTest T₁ φ x.1 + distConvTest T₂ φ x.1
  simp only [distConvTest_apply, Distribution.complexPairing_add]

/-- Complex homogeneity of smooth regularization $T \mapsto T \ast \varphi$. -/
theorem distConvSmooth_smul {d : ℕ} (c : ℂ) (T : DistSpace d) (φ : TestSpace d) :
    distConvSmooth (c • T) φ = c • distConvSmooth T φ := by
  ext x
  change distConvTest (c • T) φ x.1 = c * distConvTest T φ x.1
  simp only [distConvTest_apply, Distribution.complexPairing_smul]

theorem distEmbedding_zero {d : ℕ} [NeZero d] :
    distEmbedding (0 : DistSpace d) = 0 := by
  refine Filter.Germ.coe_eq.mpr (Filter.Eventually.of_forall fun φ ↦ ?_)
  ext x
  change distConvTest (0 : DistSpace d) φ x.1 = 0
  simp [distConvTest_apply, Distribution.complexPairing_apply]

theorem distEmbedding_add {d : ℕ} [NeZero d] (T₁ T₂ : DistSpace d) :
    distEmbedding (T₁ + T₂) = distEmbedding T₁ + distEmbedding T₂ := by
  refine Filter.Germ.coe_eq.mpr (Filter.Eventually.of_forall fun φ ↦ ?_)
  exact distConvSmooth_add T₁ T₂ φ

theorem distEmbedding_smul {d : ℕ} [NeZero d] (c : ℂ) (T : DistSpace d) :
    distEmbedding (c • T) = c • distEmbedding T := by
  refine Filter.Germ.coe_eq.mpr (Filter.Eventually.of_forall fun φ ↦ ?_)
  exact distConvSmooth_smul c T φ

theorem distEmbedding_neg {d : ℕ} [NeZero d] (T : DistSpace d) :
    distEmbedding (-T) = -distEmbedding T := by
  rw [← neg_one_smul ℂ T, distEmbedding_smul, neg_one_smul]

theorem distEmbedding_sub {d : ℕ} [NeZero d] (T₁ T₂ : DistSpace d) :
    distEmbedding (T₁ - T₂) = distEmbedding T₁ - distEmbedding T₂ := by
  rw [sub_eq_add_neg, distEmbedding_add, distEmbedding_neg, ← sub_eq_add_neg]

/-- $\mathbb{C}$-linearity of the distributional embedding $\Sigma$. -/
theorem distEmbedding_linear {d : ℕ} [NeZero d] (c₁ c₂ : ℂ) (T₁ T₂ : DistSpace d) :
    distEmbedding (c₁ • T₁ + c₂ • T₂) = c₁ • distEmbedding T₁ + c₂ • distEmbedding T₂ := by
  rw [distEmbedding_add, distEmbedding_smul, distEmbedding_smul]

/-- The distributional embedding $\Sigma : \mathcal{D}'(\mathbb{R}^d) \to_{\mathbb{C}}
{}^*\mathcal{E}(\mathbb{R}^d)$ bundled as a $\mathbb{C}$-linear map. -/
@[expose] def distEmbeddingLinearMap {d : ℕ} [NeZero d] :
    DistSpace d →ₗ[ℂ] NonstdSmooth d (⊤ : Opens (EuclideanSpace ℝ (Fin d))) where
  toFun := distEmbedding
  map_add' := distEmbedding_add
  map_smul' := distEmbedding_smul

theorem distEmbeddingLinearMap_def {d : ℕ} [NeZero d] :
    (distEmbeddingLinearMap (d := d) :
      DistSpace d → NonstdSmooth d (⊤ : Opens (EuclideanSpace ℝ (Fin d)))) = distEmbedding :=
  rfl

@[simp]
theorem distEmbeddingLinearMap_apply {d : ℕ} [NeZero d] (T : DistSpace d) :
    distEmbeddingLinearMap T = distEmbedding T :=
  rfl

/-! ## 2. Injectivity of $\Sigma$ (`Lemma 12.1`) -/

/-- Kernel characterization for $\Sigma$: $\Sigma(T) = 0$ implies $T = 0$. -/
theorem eq_zero_of_distEmbedding_eq_zero {d : ℕ} [NeZero d] {T : DistSpace d}
    (hT : distEmbedding T = 0) : T = 0 := by
  have hev : ∀ᶠ φ in (basicUltrafilter d : Filter (TestSpace d)), distConvSmooth T φ = 0 :=
    Filter.Germ.coe_eq.mp hT
  have hex : ∀ n : ℕ, ∃ φ : TestSpace d,
      distConvSmooth T φ = 0 ∧ φ ∈ basicSet d (n + 1) := by
    intro n
    exact (hev.and (basicSet_mem_basicUltrafilter d (n + 1))).exists
  choose φ hφ_zero hφ_basic using hex
  have hpair : ∀ τ : TestSpace d, T.complexPairing τ = 0 := by
    intro τ
    have hlim := tendsto_regularization_weak T hφ_basic τ
    have hzero_seq :
        (fun n ↦ (locallyIntegrableToDist (distConvTest T (φ n))).complexPairing τ) =
          fun _ ↦ 0 := by
      ext n
      have hconv_zero : distConvTest T (φ n) = 0 := by
        ext x
        have hx : distConvSmooth T (φ n) ⟨x, Set.mem_univ x⟩ = 0 := by
          rw [hφ_zero n]; rfl
        exact hx
      rw [hconv_zero]
      change (locallyIntegrableToDist (fun _ ↦ (0 : ℂ))).complexPairing τ = 0
      rw [locallyIntegrableToDist_apply MeasureTheory.locallyIntegrable_zero]
      simp
    rw [hzero_seq] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  ext ψ
  have hψ : T.complexPairing (TestFunction.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM ψ) = 0 :=
    hpair _
  rw [Distribution.complexPairing_postcompCLM_ofRealCLM] at hψ
  exact hψ

/-- `Lemma 12.1`: the canonical embedding $\Sigma : \mathcal{D}'(\mathbb{R}^d)
\hookrightarrow {}^*\mathcal{E}(\mathbb{R}^d)$ is injective. -/
theorem distEmbedding_injective {d : ℕ} [NeZero d] :
    Function.Injective (distEmbedding (d := d)) := by
  intro T₁ T₂ h
  have hsub : distEmbedding (T₁ - T₂) = 0 := by
    rw [distEmbedding_sub, h, sub_self]
  exact sub_eq_zero.mp (eq_zero_of_distEmbedding_eq_zero hsub)

/-- Injectivity of the bundled $\mathbb{C}$-linear embedding `distEmbeddingLinearMap`. -/
theorem distEmbeddingLinearMap_injective {d : ℕ} [NeZero d] :
    Function.Injective (distEmbeddingLinearMap (d := d)) :=
  distEmbedding_injective

theorem distEmbedding_inj {d : ℕ} [NeZero d] {T₁ T₂ : DistSpace d} :
    distEmbedding T₁ = distEmbedding T₂ ↔ T₁ = T₂ :=
  distEmbedding_injective.eq_iff

/-! ## 3. Preservation of Polynomials (`Theorem 12.1 (i)`) -/

/-- Evaluation of a complex multivariate polynomial defines a $C^\infty$ function on
$\mathbb{R}^d$. -/
theorem contDiff_mvPolynomial_eval {d : ℕ} (P : MvPolynomial (Fin d) ℂ) :
    ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin d) ↦ MvPolynomial.eval (fun i ↦ (x i : ℂ)) P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simpa only [MvPolynomial.eval_C] using contDiff_const
  | add p q ihp ihq =>
    have hfun :
        (fun x : EuclideanSpace ℝ (Fin d) ↦ MvPolynomial.eval (fun i ↦ (x i : ℂ)) (p + q)) =
          (fun x ↦ MvPolynomial.eval (fun i ↦ (x i : ℂ)) p) +
            (fun x ↦ MvPolynomial.eval (fun i ↦ (x i : ℂ)) q) := by
      ext x; simp
    rw [hfun]
    exact ihp.add ihq
  | mul_X p i ihp =>
    let proj : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
      PiLp.proj (2 : ENNReal) (fun _ : Fin d ↦ ℝ) i
    let coord : EuclideanSpace ℝ (Fin d) → ℂ := fun x ↦ (x i : ℂ)
    have hcoord : ContDiff ℝ ∞ coord :=
      Complex.ofRealCLM.contDiff.comp proj.contDiff
    have hfun :
        (fun x : EuclideanSpace ℝ (Fin d) ↦
            MvPolynomial.eval (fun j ↦ (x j : ℂ)) (p * MvPolynomial.X i)) =
          fun x ↦ MvPolynomial.eval (fun j ↦ (x j : ℂ)) p * coord x := by
      ext x; simp [coord]
    rw [hfun]
    exact ihp.mul hcoord

/-- Smooth function in $\mathcal{E}(\mathbb{R}^d)$ induced by a complex multivariate polynomial
$P \in \mathbb{C}[x_1, \dots, x_d]$. -/
@[expose] def polySmoothMap {d : ℕ} (P : MvPolynomial (Fin d) ℂ) :
    SmoothMap (⊤ : Opens (EuclideanSpace ℝ (Fin d))) ℂ :=
  SmoothMap.ofContDiff
    (fun x : EuclideanSpace ℝ (Fin d) ↦ MvPolynomial.eval (fun i ↦ (x i : ℂ)) P)
    (contDiff_mvPolynomial_eval P)

@[simp]
theorem polySmoothMap_apply {d : ℕ} (P : MvPolynomial (Fin d) ℂ)
    (x : (⊤ : Opens (EuclideanSpace ℝ (Fin d)))) :
    polySmoothMap P x = MvPolynomial.eval (fun i ↦ (x.1 i : ℂ)) P :=
  rfl

theorem polySmoothMap_extend {d : ℕ} (P : MvPolynomial (Fin d) ℂ)
    (x : EuclideanSpace ℝ (Fin d)) :
    (polySmoothMap P).extend x = MvPolynomial.eval (fun i ↦ (x i : ℂ)) P := by
  rw [(polySmoothMap P).extend_apply_of_mem (Set.mem_univ x), polySmoothMap_apply]

private lemma integrable_finset_sum_complex {ι : Type*} {d : ℕ} (s : Finset ι)
    (f : ι → EuclideanSpace ℝ (Fin d) → ℂ)
    (hf : ∀ i ∈ s, Integrable (f i) volume) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ∑ i ∈ s, f i x) volume := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hi_int := hf i (Finset.mem_insert_self i s)
    have hs_int := ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    simp only [Finset.sum_insert hi]
    exact hi_int.add hs_int

private lemma integral_finset_sum_complex {ι : Type*} {d : ℕ} (s : Finset ι)
    (f : ι → EuclideanSpace ℝ (Fin d) → ℂ)
    (hf : ∀ i ∈ s, Integrable (f i) volume) :
    (∫ x : EuclideanSpace ℝ (Fin d), ∑ i ∈ s, f i x) =
      ∑ i ∈ s, ∫ x : EuclideanSpace ℝ (Fin d), f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hi_int := hf i (Finset.mem_insert_self i s)
    have hs : ∀ j ∈ s, Integrable (f j) volume := fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have hs_int := integrable_finset_sum_complex s f hs
    simp only [Finset.sum_insert hi]
    rw [MeasureTheory.integral_add hi_int hs_int, ih hs]

private lemma integral_sub_monomial_mul_basicSet {d n : ℕ} (s : Fin d →₀ ℕ)
    (hs : ∑ i : Fin d, s i ≤ n) {φ : TestSpace d} (hφ : φ ∈ basicSet d (n + 1))
    (x : EuclideanSpace ℝ (Fin d)) :
    (∫ t : EuclideanSpace ℝ (Fin d),
        (∏ i : Fin d, (((x i - t i : ℝ) : ℂ) ^ s i)) * φ t) =
      ∏ i : Fin d, (x i : ℂ) ^ s i := by
  let S : Finset (Fin d → ℕ) := Fintype.piFinset fun i : Fin d ↦ Finset.range (s i + 1)
  let coeff : (Fin d → ℕ) → ℂ := fun β ↦
    ∏ i : Fin d, (-1 : ℂ) ^ β i * (x i : ℂ) ^ (s i - β i) * ((s i).choose (β i) : ℂ)
  have hexpand : ∀ t : EuclideanSpace ℝ (Fin d),
      (∏ i : Fin d, (((x i - t i : ℝ) : ℂ) ^ s i)) * φ t =
        ∑ β ∈ S, coeff β * ((monomialEval β t : ℂ) * φ t) := by
    intro t
    have hprod_i : ∀ i : Fin d,
        (((x i - t i : ℝ) : ℂ) ^ s i) =
          ∑ k ∈ Finset.range (s i + 1),
            ((-1 : ℂ) ^ k * (x i : ℂ) ^ (s i - k) * ((s i).choose k : ℂ)) * (t i : ℂ) ^ k := by
      intro i
      have hsub : ((x i - t i : ℝ) : ℂ) = (-(t i : ℂ)) + (x i : ℂ) := by
        push_cast; ring
      rw [hsub, add_pow]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hneg : (-(t i : ℂ)) ^ k = (-1 : ℂ) ^ k * (t i : ℂ) ^ k := by
        rw [neg_eq_neg_one_mul, mul_pow]
      rw [hneg]; ring
    simp_rw [hprod_i]
    rw [Finset.prod_univ_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    dsimp only [coeff]
    rw [monomialEval_apply, Complex.ofReal_prod]
    simp only [Complex.ofReal_pow]
    rw [← mul_assoc, ← Finset.prod_mul_distrib]
  have hint_β : ∀ β ∈ S,
      Integrable (fun t : EuclideanSpace ℝ (Fin d) ↦
        coeff β * ((monomialEval β t : ℂ) * φ t)) volume := by
    intro β _
    have hcont : Continuous (fun t : EuclideanSpace ℝ (Fin d) ↦
        (monomialEval β t : ℂ) * φ t) := by
      have hmon : Continuous (fun t : EuclideanSpace ℝ (Fin d) ↦ (monomialEval β t : ℂ)) := by
        have hprod : Continuous (fun t : EuclideanSpace ℝ (Fin d) ↦
            ∏ i : Fin d, (t i : ℂ) ^ β i) := by
          have hfin : ∀ F : Finset (Fin d),
              Continuous (fun t : EuclideanSpace ℝ (Fin d) ↦ ∏ i ∈ F, (t i : ℂ) ^ β i) := by
            intro F
            induction F using Finset.induction_on with
            | empty => simpa using continuous_const
            | @insert i F hi ih =>
              simp_rw [Finset.prod_insert hi]
              have hi_cont : Continuous (fun t : EuclideanSpace ℝ (Fin d) ↦ (t i : ℂ) ^ β i) :=
                (Complex.ofRealCLM.continuous.comp
                  (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i)).pow _
              exact hi_cont.mul ih
          exact hfin Finset.univ
        simpa only [monomialEval_apply, Complex.ofReal_prod, Complex.ofReal_pow] using hprod
      exact hmon.mul φ.continuous
    exact ((hcont.integrable_of_hasCompactSupport
      φ.hasCompactSupport.mul_left).const_mul (coeff β))
  simp_rw [hexpand]
  rw [integral_finset_sum_complex S _ hint_β]
  have hzero_mem : (0 : Fin d → ℕ) ∈ S := by
    simp [S, Fintype.mem_piFinset]
  rw [Finset.sum_eq_single (0 : Fin d → ℕ)]
  · rw [MeasureTheory.integral_const_mul]
    have hmon0 : (fun t : EuclideanSpace ℝ (Fin d) ↦ (monomialEval 0 t : ℂ) * φ t) = φ := by
      ext t; simp [monomialEval_apply]
    rw [hmon0, integral_eq_one_of_mem_basicSet (Nat.succ_pos n) hφ, mul_one]
    dsimp only [coeff]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp
  · intro β hβS hβ0
    rw [MeasureTheory.integral_const_mul]
    have hnorm_pos : 1 ≤ multiIndexNorm β := by
      have hex_i : ∃ i : Fin d, β i ≠ 0 := by
        by_contra hall; push Not at hall; exact hβ0 (funext hall)
      obtain ⟨i₀, hi₀⟩ := hex_i
      have h1 : 1 ≤ β i₀ := Nat.pos_of_ne_zero hi₀
      exact h1.trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀))
    have hnorm_le : multiIndexNorm β ≤ n + 1 := by
      have hβ_le : ∀ i : Fin d, β i ≤ s i := by
        intro i
        have hi := (Fintype.mem_piFinset.mp hβS) i
        exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      calc
        multiIndexNorm β = ∑ i : Fin d, β i := rfl
        _ ≤ ∑ i : Fin d, s i := Finset.sum_le_sum fun i _ ↦ hβ_le i
        _ ≤ n := hs
        _ ≤ n + 1 := Nat.le_succ n
    rw [integral_monomial_mul_eq_zero_of_mem_basicSet (Nat.succ_pos n) hφ hnorm_pos hnorm_le,
      mul_zero]
  · intro hnot; exact absurd hzero_mem hnot

/-- For a polynomial $P \in \mathbb{C}[x_1, \dots, x_d]$ of total degree $\le n$ and any
$\varphi \in \mathcal{B}_{n+1}$, $P \ast \varphi = P$. -/
theorem distConvSmooth_poly_eq_self {d : ℕ} {P : MvPolynomial (Fin d) ℂ}
    {n : ℕ} (hn : P.totalDegree ≤ n) {φ : TestSpace d} (hφ : φ ∈ basicSet d (n + 1)) :
    distConvSmooth (locallyIntegrableToDist (polySmoothMap P).extend) φ = polySmoothMap P := by
  ext x
  change distConvTest (locallyIntegrableToDist (polySmoothMap P).extend) φ x.1 = polySmoothMap P x
  have hloc : LocallyIntegrable (polySmoothMap P).extend volume :=
    (continuousOn_univ.mp (polySmoothMap P).contDiffOn_extend.continuousOn).locallyIntegrable
  rw [distConvTest_locallyIntegrable hloc, polySmoothMap_apply]
  have hsub : (∫ t : EuclideanSpace ℝ (Fin d), (polySmoothMap P).extend t * φ (x.1 - t)) =
      ∫ t : EuclideanSpace ℝ (Fin d), (polySmoothMap P).extend (x.1 - t) * φ t := by
    have htr := (MeasureTheory.integral_sub_left_eq_self
      (fun u : EuclideanSpace ℝ (Fin d) ↦ (polySmoothMap P).extend u * φ (x.1 - u)) volume x.1).symm
    refine htr.trans (MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_))
    simp only [sub_sub_cancel]
  rw [hsub]
  simp_rw [polySmoothMap_extend]
  have hprod_fin : ∀ (s : Fin d →₀ ℕ) (v : Fin d → ℂ),
      s.prod (fun i e ↦ v i ^ e) = ∏ i : Fin d, v i ^ s i := fun s v ↦
    Finsupp.prod_of_support_subset s (Finset.subset_univ _) _ (fun i _ ↦ by simp)
  have hexpand_P : ∀ t : EuclideanSpace ℝ (Fin d),
      MvPolynomial.eval (fun i ↦ ((x.1 - t) i : ℂ)) P * φ t =
        ∑ s ∈ P.support, P.coeff s * ((∏ i : Fin d, (((x.1 i - t i : ℝ) : ℂ) ^ s i)) * φ t) := by
    intro t
    conv_lhs => rw [P.as_sum]
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [MvPolynomial.eval_monomial, hprod_fin]
    simp only [PiLp.sub_apply]
    ring
  have hint_s : ∀ s ∈ P.support,
      Integrable (fun t : EuclideanSpace ℝ (Fin d) ↦
        P.coeff s * ((∏ i : Fin d, (((x.1 i - t i : ℝ) : ℂ) ^ s i)) * φ t)) volume := by
    intro s _
    have hprod_cont : Continuous (fun t : EuclideanSpace ℝ (Fin d) ↦
        ∏ i : Fin d, (((x.1 i - t i : ℝ) : ℂ) ^ s i)) := by
      have hfin : ∀ F : Finset (Fin d),
          Continuous (fun t : EuclideanSpace ℝ (Fin d) ↦
            ∏ i ∈ F, (((x.1 i - t i : ℝ) : ℂ) ^ s i)) := by
        intro F
        induction F using Finset.induction_on with
        | empty => simpa using continuous_const
        | @insert i F hi ih =>
          simp_rw [Finset.prod_insert hi]
          have hi_cont : Continuous (fun t : EuclideanSpace ℝ (Fin d) ↦
              (((x.1 i - t i : ℝ) : ℂ) ^ s i)) :=
            (Complex.ofRealCLM.continuous.comp
              (continuous_const.sub (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i))).pow _
          exact hi_cont.mul ih
      exact hfin Finset.univ
    exact ((hprod_cont.mul φ.continuous).integrable_of_hasCompactSupport
      φ.hasCompactSupport.mul_left).const_mul _
  simp_rw [hexpand_P]
  rw [integral_finset_sum_complex P.support _ hint_s]
  conv_rhs => rw [P.as_sum, map_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hs_sum : s.sum (fun _ e ↦ e) = ∑ i : Fin d, s i :=
    Finsupp.sum_fintype s _ (fun _ ↦ rfl)
  have hs_deg : ∑ i : Fin d, s i ≤ n :=
    hs_sum ▸ (MvPolynomial.le_totalDegree hs).trans hn
  rw [MeasureTheory.integral_const_mul, integral_sub_monomial_mul_basicSet s hs_deg hφ x.1,
    MvPolynomial.eval_monomial, hprod_fin]

/-- `Theorem 12.1`, item `(i)`: $\Sigma(P) = {}^*P$ for every complex multivariate
polynomial $P \in \mathbb{C}[x_1, \dots, x_d]$. -/
theorem distEmbedding_poly {d : ℕ} [NeZero d] (P : MvPolynomial (Fin d) ℂ) :
    distEmbedding (locallyIntegrableToDist (polySmoothMap P).extend) =
      ofSmoothMap (polySmoothMap P) := by
  rw [distEmbedding_coe, ofSmoothMap_apply]
  refine Filter.Germ.coe_eq.mpr ?_
  exact Filter.mem_of_superset (basicSet_mem_basicUltrafilter d (P.totalDegree + 1))
    fun φ hφ ↦ distConvSmooth_poly_eq_self le_rfl hφ

/-! ## 4. $\rho$-Equality on Smooth Functions (`Theorem 12.1 (ii)`) -/

private lemma norm_euclidean_single_le_one {d : ℕ} (j : Fin d) :
    ‖(EuclideanSpace.single j (1 : ℝ))‖ ≤ 1 := by
  have hsq : ‖(EuclideanSpace.single j (1 : ℝ))‖ ^ 2 ≤ 1 ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    have hsum : (∑ i : Fin d, ‖(EuclideanSpace.single j (1 : ℝ)).ofLp i‖ ^ 2) = 1 := by
      rw [Finset.sum_eq_single j]
      · simp [EuclideanSpace.single]
      · intro i _ hij; simp [EuclideanSpace.single, hij]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    linarith
  nlinarith [norm_nonneg (EuclideanSpace.single j (1 : ℝ))]

private lemma integral_fderiv_single_eq_zero {d : ℕ} (j : Fin d)
    (H : EuclideanSpace ℝ (Fin d) → ℂ) (hH_cd : ContDiff ℝ ∞ H)
    (hH_supp : HasCompactSupport H) :
    (∫ x : EuclideanSpace ℝ (Fin d),
      fderiv ℝ H x (EuclideanSpace.single j (1 : ℝ))) = 0 := by
  let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single j (1 : ℝ)
  have he_norm : ‖e‖ ≤ 1 := norm_euclidean_single_le_one j
  let s : ℕ → ℝ := fun n ↦ ((n + 1 : ℕ) : ℝ)⁻¹
  have hs_pos : ∀ n : ℕ, 0 < s n := fun n ↦ by dsimp [s]; positivity
  have hs_le_one : ∀ n : ℕ, s n ≤ 1 := by
    intro n; dsimp [s]; rw [inv_le_one_iff₀]; right; exact_mod_cast (show 1 ≤ n + 1 by omega)
  have hs_tendsto : Tendsto s atTop (𝓝 0) := by
    simpa [s, one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  let F : ℕ → EuclideanSpace ℝ (Fin d) → ℂ := fun n x ↦ (s n)⁻¹ • (H (x + s n • e) - H x)
  obtain ⟨R, hr⟩ := hH_supp.isCompact.isBounded.subset_closedBall 0
  let R₀ : ℝ := max R 1
  have hR₀_pos : 0 < R₀ := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  have hsupp_R₀ : tsupport H ⊆ Metric.closedBall 0 R₀ :=
    hr.trans (Metric.closedBall_subset_closedBall (le_max_left R 1))
  let K₀ : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall 0 (R₀ + 2)
  let K₁ : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall 0 (R₀ + 3)
  have hK₀_comp : IsCompact K₀ := isCompact_closedBall 0 (R₀ + 2)
  have hK₁_comp : IsCompact K₁ := isCompact_closedBall 0 (R₀ + 3)
  have hfderiv_cont : Continuous (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖fderiv ℝ H y‖) :=
    (hH_cd.continuous_fderiv (by simp)).norm
  obtain ⟨C₀, hC₀⟩ := (hK₁_comp.image hfderiv_cont).bddAbove
  let C : ℝ := max C₀ 0
  have hC_nonneg : 0 ≤ C := le_max_right C₀ 0
  have hbound : ∀ (n : ℕ) (x : EuclideanSpace ℝ (Fin d)),
      ‖F n x‖ ≤ K₀.indicator (fun _ ↦ C) x := by
    intro n x
    by_cases hxK : x ∈ K₀
    · rw [Set.indicator_of_mem hxK]
      have hx_norm : ‖x‖ ≤ R₀ + 2 := by
        simpa [K₀, Metric.mem_closedBall, dist_zero_right] using hxK
      have hseg_bound : ∀ y ∈ segment ℝ x (x + s n • e), ‖fderiv ℝ H y‖ ≤ C := by
        intro y hy
        rw [segment_eq_image] at hy
        obtain ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩ := hy
        dsimp only
        have hlin : (1 - θ) • x + θ • (x + s n • e) = x + (θ * s n) • e := by
          rw [smul_add, ← add_assoc, ← add_smul, sub_add_cancel, one_smul, mul_smul]
        have hyK₁ : x + (θ * s n) • e ∈ K₁ := by
          dsimp only [K₁]
          rw [Metric.mem_closedBall, dist_zero_right]
          calc
            ‖x + (θ * s n) • e‖ ≤ ‖x‖ + ‖(θ * s n) • e‖ := norm_add_le _ _
            _ = ‖x‖ + |θ * s n| * ‖e‖ := by rw [norm_smul, Real.norm_eq_abs]
            _ ≤ (R₀ + 2) + 1 * 1 := by
                  rw [abs_of_nonneg (mul_nonneg hθ0 (hs_pos n).le)]
                  gcongr
                  nlinarith [hs_le_one n]
            _ = R₀ + 3 := by ring
        rw [hlin]
        exact (hC₀ ⟨x + (θ * s n) • e, hyK₁, rfl⟩).trans (le_max_left C₀ 0)
      have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le
        (fun y _ ↦ hH_cd.differentiable (by simp) y)
        hseg_bound (convex_segment x (x + s n • e))
        (left_mem_segment ℝ x (x + s n • e)) (right_mem_segment ℝ x (x + s n • e))
      have hdiff : (x + s n • e) - x = s n • e := by abel
      rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos (hs_pos n)] at hmv
      dsimp only [F]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hs_pos n))]
      calc
        (s n)⁻¹ * ‖H (x + s n • e) - H x‖ ≤ (s n)⁻¹ * (C * (s n * ‖e‖)) := by gcongr
        _ = C * ‖e‖ := by field_simp [(hs_pos n).ne']
        _ ≤ C * 1 := by gcongr
        _ = C := mul_one C
    · rw [Set.indicator_of_notMem hxK]
      have hx_gt : R₀ + 2 < ‖x‖ := by
        simpa [K₀, Metric.mem_closedBall, dist_zero_right, not_le] using hxK
      have hx_notMem : x ∉ tsupport H := by
        intro hm
        have hle : ‖x‖ ≤ R₀ := by simpa [Metric.mem_closedBall, dist_zero_right] using hsupp_R₀ hm
        linarith
      have hxs_notMem : x + s n • e ∉ tsupport H := by
        intro hm
        have hle : ‖x + s n • e‖ ≤ R₀ := by
          simpa [Metric.mem_closedBall, dist_zero_right] using hsupp_R₀ hm
        have htri : ‖x‖ ≤ ‖x + s n • e‖ + ‖s n • e‖ := by
          calc
            ‖x‖ = ‖(x + s n • e) - s n • e‖ := by abel_nf
            _ ≤ ‖x + s n • e‖ + ‖s n • e‖ := norm_sub_le _ _
        have hse : ‖s n • e‖ ≤ 1 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hs_pos n)]
          nlinarith [hs_le_one n, he_norm, norm_nonneg e]
        linarith
      simp [F, image_eq_zero_of_notMem_tsupport hx_notMem,
        image_eq_zero_of_notMem_tsupport hxs_notMem]
  have hmeas : ∀ n : ℕ, AEStronglyMeasurable (F n) volume := by
    intro n
    dsimp only [F]
    have hshift_cont : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ H (x + s n • e)) :=
      hH_cd.continuous.comp (by fun_prop)
    have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦
        (s n)⁻¹ • (H (x + s n • e) - H x)) :=
      (hshift_cont.sub hH_cd.continuous).const_smul (s n)⁻¹
    exact hcont.aestronglyMeasurable
  have hint_bound : Integrable (K₀.indicator (fun _ ↦ C)) volume :=
    (integrableOn_const (hs := measure_closedBall_lt_top.ne)).integrable_indicator
      hK₀_comp.measurableSet
  have hlim_pt : ∀ x : EuclideanSpace ℝ (Fin d),
      Tendsto (fun n ↦ F n x) atTop (𝓝 (fderiv ℝ H x e)) := by
    intro x
    have hd : HasDerivAt (fun t : ℝ ↦ H (x + t • e)) (fderiv ℝ H x e) 0 := by
      have h1 := ((hH_cd.differentiable (by simp) (x + (0 : ℝ) • e)).hasFDerivAt).comp_hasDerivAt
        (0 : ℝ) (((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x)
      rw [zero_smul, add_zero, one_smul] at h1
      exact h1
    have hsl := hd.tendsto_slope_zero
    have hcomp := hsl.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hs_tendsto
      (Filter.Eventually.of_forall fun n ↦ (hs_pos n).ne'))
    refine hcomp.congr fun n ↦ ?_
    simp [F, smul_sub]
  have hlim_int := MeasureTheory.tendsto_integral_of_dominated_convergence
    (K₀.indicator (fun _ ↦ C)) hmeas hint_bound (fun n ↦ Filter.Eventually.of_forall (hbound n))
    (Filter.Eventually.of_forall hlim_pt)
  have hint_zero : (fun n : ℕ ↦ ∫ x : EuclideanSpace ℝ (Fin d), F n x) = fun _ ↦ 0 := by
    ext n
    have hshift_cont : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ H (x + s n • e)) :=
      hH_cd.continuous.comp (by fun_prop)
    have h1 : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ H (x + s n • e)) volume :=
      hshift_cont.integrable_of_hasCompactSupport
        (hH_supp.comp_homeomorph (Homeomorph.addRight (s n • e)))
    have h2 : Integrable H volume := hH_cd.continuous.integrable_of_hasCompactSupport hH_supp
    have htr : (∫ x : EuclideanSpace ℝ (Fin d), H (x + s n • e)) =
        ∫ x : EuclideanSpace ℝ (Fin d), H x :=
      MeasureTheory.integral_add_right_eq_self H (s n • e)
    simp only [F]
    rw [MeasureTheory.integral_smul, MeasureTheory.integral_sub h1 h2, htr, sub_self, smul_zero]
  rw [hint_zero] at hlim_int
  exact tendsto_nhds_unique hlim_int tendsto_const_nhds

private lemma lineDerivOp_single_locallyIntegrableToDist {d : ℕ} (j : Fin d)
    (g : SmoothMap (⊤ : Opens (EuclideanSpace ℝ (Fin d))) ℂ) :
    LineDeriv.lineDerivOp (EuclideanSpace.single j (1 : ℝ)) (locallyIntegrableToDist g.extend) =
      locallyIntegrableToDist (SmoothMap.partialDerivCLM ℂ j g).extend := by
  have hg_cd : ContDiff ℝ ∞ g.extend := contDiffOn_univ.mp g.contDiffOn_extend
  have hdg_cd : ContDiff ℝ ∞ (SmoothMap.partialDerivCLM ℂ j g).extend :=
    contDiffOn_univ.mp (SmoothMap.partialDerivCLM ℂ j g).contDiffOn_extend
  have hpair : ∀ τ : TestSpace d,
      (LineDeriv.lineDerivOp (EuclideanSpace.single j (1 : ℝ))
        (locallyIntegrableToDist g.extend)).complexPairing τ =
      (locallyIntegrableToDist (SmoothMap.partialDerivCLM ℂ j g).extend).complexPairing τ := by
    intro τ
    rw [Distribution.complexPairing_lineDerivOp,
      locallyIntegrableToDist_apply hg_cd.continuous.locallyIntegrable,
      locallyIntegrableToDist_apply hdg_cd.continuous.locallyIntegrable]
    let H : EuclideanSpace ℝ (Fin d) → ℂ := fun x ↦ τ x * g.extend x
    have hH_cd : ContDiff ℝ ∞ H := τ.contDiff.mul hg_cd
    have hH_supp : HasCompactSupport H := τ.hasCompactSupport.mul_right
    have hfderiv_H : ∀ x : EuclideanSpace ℝ (Fin d),
        fderiv ℝ H x (EuclideanSpace.single j (1 : ℝ)) =
          LineDeriv.lineDerivOp (EuclideanSpace.single j (1 : ℝ)) τ x * g.extend x +
            τ x * (SmoothMap.partialDerivCLM ℂ j g).extend x := by
      intro x
      have hd := ((τ.contDiff.differentiable (by simp) x).hasFDerivAt.mul
        (hg_cd.differentiable (by simp) x).hasFDerivAt).fderiv
      have h1 : fderiv ℝ (τ : EuclideanSpace ℝ (Fin d) → ℂ) x (EuclideanSpace.single j (1 : ℝ)) =
          LineDeriv.lineDerivOp (EuclideanSpace.single j (1 : ℝ)) τ x := by
        rw [TestFunction.lineDerivOp_apply_eq_fderiv]
      have h2 : fderiv ℝ g.extend x (EuclideanSpace.single j (1 : ℝ)) =
          (SmoothMap.partialDerivCLM ℂ j g).extend x := by
        rw [(SmoothMap.partialDerivCLM ℂ j g).extend_apply_of_mem (Set.mem_univ x),
          SmoothMap.partialDerivCLM_apply, Opens.coe_top, fderivWithin_univ]
      have hmul_eq : (fun y : EuclideanSpace ℝ (Fin d) ↦
          (τ : EuclideanSpace ℝ (Fin d) → ℂ) y * g.extend y) =
          (τ : EuclideanSpace ℝ (Fin d) → ℂ) * g.extend := rfl
      change fderiv ℝ (fun y ↦ (τ : EuclideanSpace ℝ (Fin d) → ℂ) y * g.extend y) x
        (EuclideanSpace.single j (1 : ℝ)) = _
      rw [hmul_eq, hd]
      simp only [add_apply, smul_apply, smul_eq_mul, h1, h2]
      ring
    have hint1 : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
        LineDeriv.lineDerivOp (EuclideanSpace.single j (1 : ℝ)) τ x * g.extend x) volume :=
      (((LineDeriv.lineDerivOp (EuclideanSpace.single j (1 : ℝ)) τ).continuous.mul
        hg_cd.continuous).integrable_of_hasCompactSupport
        (LineDeriv.lineDerivOp (EuclideanSpace.single j (1 : ℝ)) τ).hasCompactSupport.mul_right)
    have hint2 : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
        τ x * (SmoothMap.partialDerivCLM ℂ j g).extend x) volume :=
      ((τ.continuous.mul hdg_cd.continuous).integrable_of_hasCompactSupport
        τ.hasCompactSupport.mul_right)
    have hzero := integral_fderiv_single_eq_zero j H hH_cd hH_supp
    simp_rw [hfderiv_H] at hzero
    rw [MeasureTheory.integral_add hint1 hint2] at hzero
    exact eq_neg_of_add_eq_zero_right hzero |>.symm
  ext ψ
  have hψ := hpair (TestFunction.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM ψ)
  simpa only [Distribution.complexPairing_postcompCLM_ofRealCLM] using hψ

/-- Distributional multi-index derivatives of smooth functions agree with classical multi-index
derivatives: $\partial^\alpha T_g = T_{\partial^\alpha g}$ for $g \in \mathcal{E}(\mathbb{R}^d)$. -/
theorem partialDerivDist_locallyIntegrableToDist {d : ℕ} (α : Fin d → ℕ)
    (g : SmoothMap (⊤ : Opens (EuclideanSpace ℝ (Fin d))) ℂ) :
    partialDerivDist α (locallyIntegrableToDist g.extend) =
      locallyIntegrableToDist (partialDerivSmooth α g).extend :=
  (foldl_iterate_comm (fun h : SmoothMap (⊤ : Opens (EuclideanSpace ℝ (Fin d))) ℂ ↦
      locallyIntegrableToDist h.extend)
    (fun i h ↦ SmoothMap.partialDerivCLM ℂ i h)
    (fun i F ↦ LineDeriv.lineDerivOp (EuclideanSpace.single i (1 : ℝ)) F)
    (fun i h ↦ (lineDerivOp_single_locallyIntegrableToDist i h).symm)
    d α (fun i ↦ i) g).symm

/-- Multi-index derivatives commute with smooth regularization of smooth functions:
$\partial^\alpha(g \ast \varphi) = (\partial^\alpha g) \ast \varphi$. -/
theorem partialDerivSmooth_distConvSmooth_locallyIntegrable {d : ℕ} (α : Fin d → ℕ)
    (g : SmoothMap (⊤ : Opens (EuclideanSpace ℝ (Fin d))) ℂ) (φ : TestSpace d) :
    partialDerivSmooth α (distConvSmooth (locallyIntegrableToDist g.extend) φ) =
      distConvSmooth (locallyIntegrableToDist (partialDerivSmooth α g).extend) φ := by
  rw [partialDerivSmooth_distConvSmooth]
  ext x
  rw [distConvSmooth_apply, distConvSmooth_apply, ← distConvTest_partialDerivDist,
    partialDerivDist_locallyIntegrableToDist]

/-- Non-standard multi-index derivatives commute with $\Sigma$ on smooth functions:
$\partial^\alpha \Sigma(g) = \Sigma(\partial^\alpha g)$. -/
theorem nonstdIteratedPartialDeriv_distEmbedding_smooth {d : ℕ} [NeZero d] (α : Fin d → ℕ)
    (g : SmoothMap (⊤ : Opens (EuclideanSpace ℝ (Fin d))) ℂ) :
    nonstdIteratedPartialDeriv α (distEmbedding (locallyIntegrableToDist g.extend)) =
      distEmbedding (locallyIntegrableToDist (partialDerivSmooth α g).extend) := by
  rw [nonstdIteratedPartialDeriv_def]
  have hfold : ∀ (m : ℕ) (a : Fin m → ℕ) (idx : Fin m → Fin d)
      (h : SmoothMap (⊤ : Opens (EuclideanSpace ℝ (Fin d))) ℂ),
      Fin.foldl m (fun F i ↦ (nonstdPartialDeriv (idx i))^[a i] F)
        (distEmbedding (locallyIntegrableToDist h.extend)) =
      distEmbedding (locallyIntegrableToDist
        (Fin.foldl m (fun u i ↦ (SmoothMap.partialDerivCLM ℂ (idx i))^[a i] u) h).extend) := by
    intro m; induction m with
    | zero => intro _ _ _; rfl
    | succ m ih =>
      intro a idx h
      have hiter : ∀ (k : ℕ) (u : SmoothMap (⊤ : Opens (EuclideanSpace ℝ (Fin d))) ℂ),
          (nonstdPartialDeriv (idx 0))^[k] (distEmbedding (locallyIntegrableToDist u.extend)) =
            distEmbedding (locallyIntegrableToDist
              ((SmoothMap.partialDerivCLM ℂ (idx 0))^[k] u).extend) := by
        intro k; induction k with
        | zero => intro _; rfl
        | succ k ihk =>
          intro u
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ihk,
            nonstdPartialDeriv_def]
          refine Filter.Germ.coe_eq.mpr (Filter.Eventually.of_forall fun φ ↦ ?_)
          ext x
          change (SmoothMap.partialDerivCLM ℂ (idx 0)
            (distConvSmooth (locallyIntegrableToDist
              ((SmoothMap.partialDerivCLM ℂ (idx 0))^[k] u).extend) φ)) x =
            distConvSmooth (locallyIntegrableToDist
              (SmoothMap.partialDerivCLM ℂ (idx 0)
                ((SmoothMap.partialDerivCLM ℂ (idx 0))^[k] u)).extend) φ x
          rw [← lineDerivOp_single_locallyIntegrableToDist]
          have h1 : SmoothMap.partialDerivCLM ℂ (idx 0)
              (distConvSmooth (locallyIntegrableToDist
                ((SmoothMap.partialDerivCLM ℂ (idx 0))^[k] u).extend) φ) =
              distConvSmooth (locallyIntegrableToDist
                ((SmoothMap.partialDerivCLM ℂ (idx 0))^[k] u).extend)
                (LineDeriv.lineDerivOp (EuclideanSpace.single (idx 0) (1 : ℝ)) φ) := by
            have hα1 : partialDerivSmooth (fun j ↦ if j = idx 0 then 1 else 0)
                (distConvSmooth (locallyIntegrableToDist
                  ((SmoothMap.partialDerivCLM ℂ (idx 0))^[k] u).extend) φ) =
                distConvSmooth (locallyIntegrableToDist
                  ((SmoothMap.partialDerivCLM ℂ (idx 0))^[k] u).extend)
                  (partialDerivTest (fun j ↦ if j = idx 0 then 1 else 0) φ) :=
              partialDerivSmooth_distConvSmooth _ _ _
            have hfold_single : ∀ {β : Type} (T : Fin d → β → β) (y : β),
                Fin.foldl d (fun z i ↦ (T i)^[if i = idx 0 then 1 else 0] z) y = T (idx 0) y := by
              intro β T y
              have hgen : ∀ (r : ℕ) (f : Fin r → β → β) (j₀ : Fin r) (z : β),
                  Fin.foldl r (fun w i ↦ (f i)^[if i = j₀ then 1 else 0] w) z = f j₀ z := by
                intro r; induction r with
                | zero => intro _ j₀; exact Fin.elim0 j₀
                | succ r ihr =>
                  intro f j₀ z
                  rw [Fin.foldl_succ]
                  cases j₀ using Fin.cases with
                  | zero =>
                    simp only [↓reduceIte, Function.iterate_one]
                    have hzero_rest : ∀ (m' : ℕ) (g' : Fin m' → β → β) (w' : β),
                        Fin.foldl m' (fun v i ↦ (g' i)^[0] v) w' = w' := by
                      intro m'; induction m' with
                      | zero => intro _ _; rfl
                      | succ m' ihm' =>
                        intro g' w'
                        rw [Fin.foldl_succ, Function.iterate_zero_apply]
                        exact ihm' (fun i ↦ g' i.succ) w'
                    have hne : ∀ i : Fin r, (i.succ = (0 : Fin (r + 1))) = False :=
                      fun i ↦ propext ⟨fun h ↦ Fin.succ_ne_zero i h, False.elim⟩
                    simp_rw [hne, ite_false]
                    exact hzero_rest r (fun i ↦ f i.succ) (f 0 z)
                  | succ j₀ =>
                    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Fin.succ_ne_zero j₀).symm),
                      Function.iterate_zero_apply]
                    have heq_iff : ∀ i : Fin r, (i.succ = j₀.succ) ↔ (i = j₀) :=
                      fun i ↦ Fin.succ_inj
                    simp_rw [heq_iff]
                    exact ihr (fun i ↦ f i.succ) j₀ z
              exact hgen d T (idx 0) y
            have hlhs_eq : partialDerivSmooth (fun j ↦ if j = idx 0 then 1 else 0)
                (distConvSmooth (locallyIntegrableToDist
                  ((SmoothMap.partialDerivCLM ℂ (idx 0))^[k] u).extend) φ) =
                SmoothMap.partialDerivCLM ℂ (idx 0)
                  (distConvSmooth (locallyIntegrableToDist
                    ((SmoothMap.partialDerivCLM ℂ (idx 0))^[k] u).extend) φ) :=
              hfold_single (β := SmoothMap (⊤ : Opens (EuclideanSpace ℝ (Fin d))) ℂ)
                (fun i ↦ SmoothMap.partialDerivCLM ℂ i) _
            have hrhs_eq : partialDerivTest (fun j ↦ if j = idx 0 then 1 else 0) φ =
                LineDeriv.lineDerivOp (EuclideanSpace.single (idx 0) (1 : ℝ)) φ :=
              hfold_single (β := TestSpace d)
                (fun i ↦ LineDeriv.lineDerivOp (EuclideanSpace.single i (1 : ℝ))) φ
            rwa [hlhs_eq, hrhs_eq] at hα1
          rw [h1, distConvSmooth_apply, distConvSmooth_apply, distConvTest_apply,
            distConvTest_apply, Distribution.complexPairing_lineDerivOp]
          have hshift_deriv : LineDeriv.lineDerivOp (EuclideanSpace.single (idx 0) (1 : ℝ))
              (shiftReflectTest x.1 φ) =
              (-1 : ℂ) • shiftReflectTest x.1
                (LineDeriv.lineDerivOp (EuclideanSpace.single (idx 0) (1 : ℝ)) φ) := by
            ext t
            change LineDeriv.lineDerivOp (EuclideanSpace.single (idx 0) (1 : ℝ))
              (shiftReflectTest x.1 φ) t =
              (-1 : ℂ) * shiftReflectTest x.1
                (LineDeriv.lineDerivOp (EuclideanSpace.single (idx 0) (1 : ℝ)) φ) t
            have hfn : (shiftReflectTest x.1 φ : EuclideanSpace ℝ (Fin d) → ℂ) =
                (φ : EuclideanSpace ℝ (Fin d) → ℂ) ∘ (fun u ↦ x.1 - u) :=
              funext fun u ↦ shiftReflectTest_apply x.1 φ u
            rw [TestFunction.lineDerivOp_apply_eq_fderiv, shiftReflectTest_apply,
              TestFunction.lineDerivOp_apply_eq_fderiv, hfn]
            have hd := ((φ.contDiff.differentiable (by simp) (x.1 - t)).hasFDerivAt.comp t
              ((hasFDerivAt_const x.1 t).sub (hasFDerivAt_id t))).fderiv
            simpa [ContinuousLinearMap.comp_neg] using
              congrArg (fun L ↦ L (EuclideanSpace.single (idx 0) (1 : ℝ))) hd
          rw [hshift_deriv, map_smul, smul_eq_mul]
          ring
      rw [Fin.foldl_succ, hiter (a 0), ih (fun i ↦ a i.succ) (fun i ↦ idx i.succ)]
      rfl
  exact hfold d α (fun i ↦ i) g

/-- Non-standard multi-index derivatives commute with the standard embedding
${}^* : \mathcal{E}(\mathbb{R}^d) \hookrightarrow {}^*\mathcal{E}(\mathbb{R}^d)$. -/
theorem nonstdIteratedPartialDeriv_ofSmoothMap_top {d : ℕ} [NeZero d] (α : Fin d → ℕ)
    (g : SmoothMap (⊤ : Opens (EuclideanSpace ℝ (Fin d))) ℂ) :
    nonstdIteratedPartialDeriv (d := d) α (ofSmoothMap (d := d) g) =
      ofSmoothMap (d := d) (partialDerivSmooth α g) := by
  rw [nonstdIteratedPartialDeriv_def]
  exact (foldl_iterate_comm (ofSmoothMap (d := d))
    (fun i h ↦ SmoothMap.partialDerivCLM ℂ i h)
    (fun i F ↦ nonstdPartialDeriv i F)
    (fun i h ↦ (nonstdPartialDeriv_ofSmoothMap i h).symm)
    d α (fun i ↦ i) g).symm

private lemma iteratedDeriv_line_sub {d : ℕ} {G : EuclideanSpace ℝ (Fin d) → ℂ}
    (hG : ContDiff ℝ ∞ G) (x t : EuclideanSpace ℝ (Fin d)) (k : ℕ) (s : ℝ) :
    iteratedDeriv k (fun u : ℝ ↦ G (x - u • t)) s =
      iteratedFDeriv ℝ k G (x - s • t) (fun _ : Fin k ↦ -t) := by
  induction k generalizing s with
  | zero =>
    simp [iteratedDeriv_zero, iteratedFDeriv_zero_apply]
  | succ k ih =>
    rw [iteratedDeriv_succ]
    have hfun : iteratedDeriv k (fun u : ℝ ↦ G (x - u • t)) =
        fun u : ℝ ↦ iteratedFDeriv ℝ k G (x - u • t) (fun _ : Fin k ↦ -t) :=
      funext ih
    rw [hfun]
    let ev : ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin d)) ℂ →L[ℝ] ℂ :=
      ContinuousMultilinearMap.apply ℝ (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin d)) ℂ
        (fun _ : Fin k ↦ -t)
    have hΦ : ContDiff ℝ ∞ (iteratedFDeriv ℝ k G) := hG.iteratedFDeriv_right (by simp)
    have hd_in : HasDerivAt (fun u : ℝ ↦ x - u • t) (-t) s := by
      have h1 := (hasDerivAt_const s x).sub ((hasDerivAt_id s).smul_const t)
      rwa [zero_sub, one_smul] at h1
    have hd := (ev.hasFDerivAt.comp (x - s • t)
      (hΦ.differentiable (by simp) (x - s • t)).hasFDerivAt).comp_hasDerivAt s hd_in
    have hcomp_eq : (fun u : ℝ ↦ iteratedFDeriv ℝ k G (x - u • t) (fun _ : Fin k ↦ -t)) =
        (⇑ev ∘ iteratedFDeriv ℝ k G) ∘ (fun u : ℝ ↦ x - u • t) := rfl
    rw [hcomp_eq, hd.deriv]
    simp only [ev, iteratedFDeriv_succ_apply_left]
    rfl

private lemma taylorWithinEval_Icc_zero_one {d : ℕ} {G : EuclideanSpace ℝ (Fin d) → ℂ}
    (hG : ContDiff ℝ ∞ G) (x t : EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    taylorWithinEval (fun u : ℝ ↦ G (x - u • t)) n (Set.Icc (0 : ℝ) 1) 0 1 =
      G x + ∑ k ∈ Finset.Icc 1 n,
        (Nat.factorial k : ℂ)⁻¹ * iteratedFDeriv ℝ k G x (fun _ : Fin k ↦ -t) := by
  let γ : ℝ → ℂ := fun u ↦ G (x - u • t)
  have hγ_smooth : ContDiff ℝ ∞ γ :=
    hG.comp (contDiff_const.sub (contDiff_id.smul contDiff_const))
  have hsum : ∀ m : ℕ, taylorWithinEval γ m (Set.Icc (0 : ℝ) 1) 0 1 =
      ∑ k ∈ Finset.range (m + 1), (Nat.factorial k : ℂ)⁻¹ * iteratedDeriv k γ 0 := by
    intro m; induction m with
    | zero =>
      simp [taylorWithinEval, taylorWithin, taylorCoeffWithin, Finset.range_one]
    | succ m ihm =>
      rw [taylorWithinEval_succ, ihm,
        iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
          (hγ_smooth.contDiffAt.of_le (mod_cast le_top))
          (Set.left_mem_Icc.mpr zero_le_one)]
      conv_rhs => rw [Finset.sum_range_succ]
      have hfac : (((m + 1 : ℝ) * (Nat.factorial m : ℝ))⁻¹ • iteratedDeriv (m + 1) γ 0) =
          ((Nat.factorial (m + 1) : ℂ)⁻¹ * iteratedDeriv (m + 1) γ 0) := by
        rw [Nat.factorial_succ, Nat.cast_mul, Complex.real_smul]
        push_cast
        ring
      simp only [sub_zero, one_pow, mul_one, hfac]
  rw [hsum n, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos n)]
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, one_mul,
    iteratedDeriv_line_sub hG x t 0 0, zero_smul, sub_zero,
    iteratedFDeriv_zero_apply, γ]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [iteratedDeriv_line_sub hG x t k 0, zero_smul, sub_zero]

private lemma exists_taylor_bound_sub {d : ℕ} {G : EuclideanSpace ℝ (Fin d) → ℂ}
    (hG : ContDiff ℝ ∞ G) (R : ℝ) (n : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x t : EuclideanSpace ℝ (Fin d), ‖x‖ ≤ R → ‖t‖ ≤ 1 →
      ‖G (x - t) - (G x + ∑ k ∈ Finset.Icc 1 n,
        (Nat.factorial k : ℂ)⁻¹ * iteratedFDeriv ℝ k G x (fun _ : Fin k ↦ -t))‖ ≤
      M * ‖t‖ ^ (n + 1) := by
  let K : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall 0 (R + 1)
  have hK_comp : IsCompact K := isCompact_closedBall 0 (R + 1)
  have hcont_norm :
      Continuous (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖iteratedFDeriv ℝ (n + 1) G y‖) :=
    (hG.continuous_iteratedFDeriv (mod_cast le_top)).norm
  obtain ⟨C₀, hC₀⟩ := (hK_comp.image hcont_norm).bddAbove
  let C : ℝ := max C₀ 0
  have hC_nonneg : 0 ≤ C := le_max_right C₀ 0
  refine ⟨C / (Nat.factorial n : ℝ), by positivity, fun x t hx ht ↦ ?_⟩
  let γ : ℝ → ℂ := fun u ↦ G (x - u • t)
  have hγ_smooth : ContDiff ℝ ∞ γ :=
    hG.comp (contDiff_const.sub (contDiff_id.smul contDiff_const))
  have hγ_cd : ContDiffOn ℝ (n + 1) γ (Set.Icc (0 : ℝ) 1) :=
    (hγ_smooth.of_le (mod_cast le_top)).contDiffOn
  have hrem_bound : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      ‖iteratedDerivWithin (n + 1) γ (Set.Icc (0 : ℝ) 1) u‖ ≤ C * ‖t‖ ^ (n + 1) := by
    intro u hu
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
      (hγ_smooth.contDiffAt.of_le (mod_cast le_top)) hu,
      iteratedDeriv_line_sub hG x t (n + 1) u]
    have hpt_K : x - u • t ∈ K := by
      dsimp only [K]
      rw [Metric.mem_closedBall, dist_zero_right]
      calc
        ‖x - u • t‖ ≤ ‖x‖ + ‖u • t‖ := norm_sub_le _ _
        _ = ‖x‖ + |u| * ‖t‖ := by rw [norm_smul, Real.norm_eq_abs]
        _ ≤ R + 1 * 1 := by
              rw [abs_of_nonneg hu.1]
              gcongr
              exact hu.2
        _ = R + 1 := by ring
    have hnorm_G : ‖iteratedFDeriv ℝ (n + 1) G (x - u • t)‖ ≤ C :=
      (hC₀ ⟨x - u • t, hpt_K, rfl⟩).trans (le_max_left C₀ 0)
    calc
      ‖iteratedFDeriv ℝ (n + 1) G (x - u • t) (fun _ : Fin (n + 1) ↦ -t)‖
        ≤ ‖iteratedFDeriv ℝ (n + 1) G (x - u • t)‖ * ∏ _ : Fin (n + 1), ‖-t‖ :=
            ContinuousMultilinearMap.le_opNorm _ _
      _ ≤ C * ‖t‖ ^ (n + 1) := by
            simp only [norm_neg, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
            gcongr
  have htay := taylor_mean_remainder_bound hγ_cd
    (Set.right_mem_Icc.mpr zero_le_one) hrem_bound
  have hγ1 : γ 1 = G (x - t) := by simp [γ]
  rw [hγ1, taylorWithinEval_Icc_zero_one hG x t n] at htay
  simp only [sub_zero, one_pow, mul_one] at htay
  calc
    ‖G (x - t) - (G x + ∑ k ∈ Finset.Icc 1 n,
        (Nat.factorial k : ℂ)⁻¹ * iteratedFDeriv ℝ k G x (fun _ : Fin k ↦ -t))‖
      ≤ C * ‖t‖ ^ (n + 1) / (Nat.factorial n : ℝ) := htay
    _ = (C / (Nat.factorial n : ℝ)) * ‖t‖ ^ (n + 1) := by ring

private lemma integral_multilinear_neg_mul_basicSet_eq_zero {d k m : ℕ}
    (L : ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin d)) ℂ)
    (hk1 : 1 ≤ k) (hkm : k ≤ m + 1) {φ : TestSpace d} (hφ : φ ∈ basicSet d (m + 1)) :
    (∫ t : EuclideanSpace ℝ (Fin d), L (fun _ : Fin k ↦ -t) * φ t) = 0 := by
  let coeff : (Fin k → Fin d) → ℂ := fun σ ↦
    (-1 : ℂ) ^ k * L (fun j : Fin k ↦ EuclideanSpace.single (σ j) (1 : ℝ))
  let degVec : (Fin k → Fin d) → (Fin d → ℕ) := fun σ i ↦
    (Finset.univ.filter (fun j : Fin k ↦ σ j = i)).card
  have hexpand : ∀ t : EuclideanSpace ℝ (Fin d),
      L (fun _ : Fin k ↦ -t) * φ t =
        ∑ σ : Fin k → Fin d, coeff σ * ((monomialEval (degVec σ) t : ℂ) * φ t) := by
    intro t
    have hvec : -t = ∑ i : Fin d, (-t i) • EuclideanSpace.single i (1 : ℝ) := by
      ext j
      have hsum_j : ∀ s : Finset (Fin d),
          (∑ b ∈ s, (-t b) • EuclideanSpace.single b (1 : ℝ)).ofLp j =
            if j ∈ s then -t.ofLp j else 0 := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | @insert b s hb ihs =>
          rw [Finset.sum_insert hb, PiLp.add_apply, ihs]
          by_cases hjb : j = b
          · subst hjb; simp [hb, EuclideanSpace.single]
          · simp [hjb, EuclideanSpace.single]
      have hu := hsum_j Finset.univ
      simp only [Finset.mem_univ, ↓reduceIte] at hu
      exact hu.symm
    have hL_eq : L (fun _ : Fin k ↦ -t) =
        L.toMultilinearMap (fun _ : Fin k ↦
          ∑ i ∈ Finset.univ, (-t i) • EuclideanSpace.single i (1 : ℝ)) := by
      rw [hvec]; rfl
    rw [hL_eq, MultilinearMap.map_sum_finset]
    simp only [Fintype.piFinset_univ, MultilinearMap.map_smul_univ, RingHom.id_apply,
      ContinuousMultilinearMap.coe_coe, Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    have hprod_fib : (∏ j : Fin k, (-t (σ j))) = (-1 : ℝ) ^ k * monomialEval (degVec σ) t := by
      have hfib := Finset.prod_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
        (g := σ) (fun _ _ ↦ Finset.mem_univ _) (fun j : Fin k ↦ -t (σ j))
      rw [← hfib]
      have hconst_fib : ∀ i ∈ (Finset.univ : Finset (Fin d)),
          (∏ j ∈ Finset.univ.filter (fun j : Fin k ↦ σ j = i), -t (σ j)) =
            (-1 : ℝ) ^ (degVec σ i) * (t i) ^ (degVec σ i) := by
        intro i _
        have hcongr : (∏ j ∈ Finset.univ.filter (fun j : Fin k ↦ σ j = i), -t (σ j)) =
            ∏ _j ∈ Finset.univ.filter (fun j : Fin k ↦ σ j = i), -t i :=
          Finset.prod_congr rfl fun j hj ↦ by
            rw [(Finset.mem_filter.mp hj).2]
        rw [hcongr, Finset.prod_const, neg_eq_neg_one_mul, mul_pow]
      rw [Finset.prod_congr rfl hconst_fib, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
      have hcard_sum : (∑ i : Fin d, degVec σ i) = k := by
        have hc := Finset.card_eq_sum_card_fiberwise (s := Finset.univ) (t := Finset.univ)
          (f := σ) (fun _ _ ↦ Finset.mem_univ _)
        simpa [degVec] using hc.symm
      rw [hcard_sum, monomialEval_apply]
    dsimp only [coeff]
    rw [hprod_fib, Complex.real_smul]
    push_cast
    ring
  have hint_σ : ∀ σ : Fin k → Fin d,
      Integrable (fun t : EuclideanSpace ℝ (Fin d) ↦
        coeff σ * ((monomialEval (degVec σ) t : ℂ) * φ t)) volume := by
    intro σ
    have hmon : Continuous (fun t : EuclideanSpace ℝ (Fin d) ↦
        (monomialEval (degVec σ) t : ℂ)) := by
      have hprod : Continuous (fun t : EuclideanSpace ℝ (Fin d) ↦
          ∏ i : Fin d, (t i : ℂ) ^ (degVec σ i)) := by
        have hfin : ∀ F : Finset (Fin d),
            Continuous (fun t : EuclideanSpace ℝ (Fin d) ↦
              ∏ i ∈ F, (t i : ℂ) ^ (degVec σ i)) := by
          intro F
          induction F using Finset.induction_on with
          | empty => simpa using continuous_const
          | @insert i F hi ih =>
            simp_rw [Finset.prod_insert hi]
            have hi_cont : Continuous (fun t : EuclideanSpace ℝ (Fin d) ↦
                (t i : ℂ) ^ (degVec σ i)) :=
              (Complex.ofRealCLM.continuous.comp
                (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i)).pow _
            exact hi_cont.mul ih
        exact hfin Finset.univ
      simpa only [monomialEval_apply, Complex.ofReal_prod, Complex.ofReal_pow] using hprod
    exact ((hmon.mul φ.continuous).integrable_of_hasCompactSupport
      φ.hasCompactSupport.mul_left).const_mul _
  simp_rw [hexpand]
  rw [integral_finset_sum_complex Finset.univ _ fun σ _ ↦ hint_σ σ]
  refine Finset.sum_eq_zero fun σ _ ↦ ?_
  rw [MeasureTheory.integral_const_mul]
  have hdeg_eq : multiIndexNorm (degVec σ) = k := by
    have hc := Finset.card_eq_sum_card_fiberwise (s := Finset.univ) (t := Finset.univ)
      (f := σ) (fun _ _ ↦ Finset.mem_univ _)
    simpa [multiIndexNorm_apply, degVec] using hc.symm
  rw [integral_monomial_mul_eq_zero_of_mem_basicSet (Nat.succ_pos m) hφ
    (hdeg_eq ▸ hk1) (hdeg_eq ▸ hkm), mul_zero]

private lemma norm_distConvTest_smooth_sub_le {d : ℕ}
    (g : SmoothMap (⊤ : Opens (EuclideanSpace ℝ (Fin d))) ℂ) (R : ℝ) (n : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (m : ℕ), n ≤ m → ∀ {φ : TestSpace d}, φ ∈ basicSet d (m + 1) →
      ∀ x : EuclideanSpace ℝ (Fin d), ‖x‖ ≤ R →
        ‖distConvTest (locallyIntegrableToDist g.extend) φ x - g.extend x‖ ≤
          (2 * M) * (supportRadius φ) ^ (n + 1) := by
  have hg_cd : ContDiff ℝ ∞ g.extend := contDiffOn_univ.mp g.contDiffOn_extend
  obtain ⟨M, hM_nonneg, hM⟩ := exists_taylor_bound_sub hg_cd R n
  refine ⟨M, hM_nonneg, fun m hm {φ} hφ x hx ↦ ?_⟩
  have hm_pos : 0 < m + 1 := Nat.succ_pos m
  rw [distConvTest_locallyIntegrable hg_cd.continuous.locallyIntegrable]
  have hsub_var : (∫ t : EuclideanSpace ℝ (Fin d), g.extend t * φ (x - t)) =
      ∫ t : EuclideanSpace ℝ (Fin d), g.extend (x - t) * φ t := by
    have htr := (MeasureTheory.integral_sub_left_eq_self
      (fun u : EuclideanSpace ℝ (Fin d) ↦ g.extend u * φ (x - u)) volume x).symm
    refine htr.trans (MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_))
    simp only [sub_sub_cancel]
  rw [hsub_var]
  let P_x : EuclideanSpace ℝ (Fin d) → ℂ := fun t ↦
    g.extend x + ∑ k ∈ Finset.Icc 1 n,
      (Nat.factorial k : ℂ)⁻¹ * iteratedFDeriv ℝ k g.extend x (fun _ : Fin k ↦ -t)
  have hint_P : (∫ t : EuclideanSpace ℝ (Fin d), P_x t * φ t) = g.extend x := by
    have hsplit : ∀ t : EuclideanSpace ℝ (Fin d),
        P_x t * φ t = g.extend x * φ t +
          ∑ k ∈ Finset.Icc 1 n,
            (Nat.factorial k : ℂ)⁻¹ *
              (iteratedFDeriv ℝ k g.extend x (fun _ : Fin k ↦ -t) * φ t) := by
      intro t
      dsimp only [P_x]
      rw [add_mul, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    have hint0 : Integrable (fun t : EuclideanSpace ℝ (Fin d) ↦ g.extend x * φ t) volume :=
      (φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport).const_mul _
    have hint_k : ∀ k ∈ Finset.Icc 1 n,
        Integrable (fun t : EuclideanSpace ℝ (Fin d) ↦
          (Nat.factorial k : ℂ)⁻¹ *
            (iteratedFDeriv ℝ k g.extend x (fun _ : Fin k ↦ -t) * φ t)) volume := by
      intro k _
      have hcont : Continuous (fun t : EuclideanSpace ℝ (Fin d) ↦
          iteratedFDeriv ℝ k g.extend x (fun _ : Fin k ↦ -t)) :=
        (iteratedFDeriv ℝ k g.extend x).cont.comp
          (continuous_pi fun _ ↦ continuous_neg)
      exact ((hcont.mul φ.continuous).integrable_of_hasCompactSupport
        φ.hasCompactSupport.mul_left).const_mul _
    simp_rw [hsplit]
    rw [MeasureTheory.integral_add hint0 (integrable_finset_sum_complex _ _ hint_k),
      integral_finset_sum_complex _ _ hint_k, MeasureTheory.integral_const_mul,
      integral_eq_one_of_mem_basicSet hm_pos hφ, mul_one]
    have hsum0 : (∑ k ∈ Finset.Icc 1 n,
        ∫ t : EuclideanSpace ℝ (Fin d),
          (Nat.factorial k : ℂ)⁻¹ *
            (iteratedFDeriv ℝ k g.extend x (fun _ : Fin k ↦ -t) * φ t)) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [MeasureTheory.integral_const_mul]
      have hk_bounds := Finset.mem_Icc.mp hk
      have hk_le : k ≤ m + 1 := hk_bounds.2.trans (hm.trans (Nat.le_succ m))
      rw [integral_multilinear_neg_mul_basicSet_eq_zero _ hk_bounds.1 hk_le hφ, mul_zero]
    rw [hsum0, add_zero]
  have hint_g : Integrable (fun t : EuclideanSpace ℝ (Fin d) ↦ g.extend (x - t) * φ t) volume :=
    (((hg_cd.continuous.comp (continuous_const.sub continuous_id)).mul
      φ.continuous).integrable_of_hasCompactSupport φ.hasCompactSupport.mul_left)
  have hint_Px : Integrable (fun t : EuclideanSpace ℝ (Fin d) ↦ P_x t * φ t) volume := by
    have hcont_P : Continuous P_x := by
      have hsum_cont : ∀ F : Finset ℕ, Continuous (fun t : EuclideanSpace ℝ (Fin d) ↦
          ∑ k ∈ F,
            (Nat.factorial k : ℂ)⁻¹ * iteratedFDeriv ℝ k g.extend x (fun _ : Fin k ↦ -t)) := by
        intro F
        induction F using Finset.induction_on with
        | empty => simpa using continuous_const
        | @insert k F hk ih =>
          simp_rw [Finset.sum_insert hk]
          have hk_cont : Continuous (fun t : EuclideanSpace ℝ (Fin d) ↦
              (Nat.factorial k : ℂ)⁻¹ *
                iteratedFDeriv ℝ k g.extend x (fun _ : Fin k ↦ -t)) :=
            continuous_const.mul ((iteratedFDeriv ℝ k g.extend x).cont.comp
              (continuous_pi fun _ ↦ continuous_neg))
          exact hk_cont.add ih
      exact continuous_const.add (hsum_cont (Finset.Icc 1 n))
    exact ((hcont_P.mul φ.continuous).integrable_of_hasCompactSupport
      φ.hasCompactSupport.mul_left)
  rw [← hint_P, ← MeasureTheory.integral_sub hint_g hint_Px]
  have hpt_bound : ∀ t : EuclideanSpace ℝ (Fin d),
      ‖g.extend (x - t) * φ t - P_x t * φ t‖ ≤
        (M * (supportRadius φ) ^ (n + 1)) * ‖φ t‖ := by
    intro t
    by_cases hφt : φ t = 0
    · simp [hφt]
    · have ht_mem : t ∈ tsupport (φ : EuclideanSpace ℝ (Fin d) → ℂ) :=
        subset_tsupport _ (Function.mem_support.mpr hφt)
      have ht_le_rad : ‖t‖ ≤ supportRadius φ :=
        norm_le_supportRadius_of_mem_tsupport φ ht_mem
      have hrad_le_one : supportRadius φ ≤ 1 := by
        have h1 := supportRadius_le_inv_of_mem_basicSet hm_pos hφ
        have h2 : ((m + 1 : ℕ) : ℝ)⁻¹ ≤ 1 := by
          rw [inv_le_one_iff₀]; right; exact_mod_cast (show 1 ≤ m + 1 by omega)
        exact h1.trans h2
      have ht_le_one : ‖t‖ ≤ 1 := ht_le_rad.trans hrad_le_one
      have hrem := hM x t hx ht_le_one
      have hpow : ‖t‖ ^ (n + 1) ≤ (supportRadius φ) ^ (n + 1) :=
        pow_le_pow_left₀ (norm_nonneg t) ht_le_rad (n + 1)
      rw [← sub_mul, norm_mul]
      calc
        ‖g.extend (x - t) - P_x t‖ * ‖φ t‖ ≤ (M * ‖t‖ ^ (n + 1)) * ‖φ t‖ := by gcongr
        _ ≤ (M * (supportRadius φ) ^ (n + 1)) * ‖φ t‖ := by gcongr
  have hint_dom : Integrable (fun t : EuclideanSpace ℝ (Fin d) ↦
      (M * (supportRadius φ) ^ (n + 1)) * ‖φ t‖) volume :=
    ((φ.continuous.norm).integrable_of_hasCompactSupport
      φ.hasCompactSupport.norm).const_mul _
  have hl1 : (∫ t : EuclideanSpace ℝ (Fin d), ‖φ t‖) ≤ 2 := by
    have hlt := integral_norm_lt_of_mem_basicSet hm_pos hφ
    have hinv1 : ((m + 1 : ℕ) : ℝ)⁻¹ ≤ 1 := by
      rw [inv_le_one_iff₀]; right; exact_mod_cast (show 1 ≤ m + 1 by omega)
    linarith
  have hrad_nonneg : 0 ≤ supportRadius φ := supportRadius_nonneg φ
  calc
    ‖∫ t : EuclideanSpace ℝ (Fin d), (g.extend (x - t) * φ t - P_x t * φ t)‖
      ≤ ∫ t : EuclideanSpace ℝ (Fin d), (M * (supportRadius φ) ^ (n + 1)) * ‖φ t‖ :=
          MeasureTheory.norm_integral_le_of_norm_le hint_dom (Filter.Eventually.of_forall hpt_bound)
    _ = (M * (supportRadius φ) ^ (n + 1)) * ∫ t : EuclideanSpace ℝ (Fin d), ‖φ t‖ :=
          MeasureTheory.integral_const_mul _ _
    _ ≤ (M * (supportRadius φ) ^ (n + 1)) * 2 := by gcongr
    _ = (2 * M) * (supportRadius φ) ^ (n + 1) := by ring

private lemma distEmbedding_smooth_zero_rhoEq {d : ℕ} [NeZero d]
    (g : SmoothMap (⊤ : Opens (EuclideanSpace ℝ (Fin d))) ℂ)
    {x : NonstdPointSpace d} (hx : x ∈ nonstdFinitePoint d) (n : ℕ) :
    nonstdAbs
      (nonstdSmoothEval (distEmbedding (locallyIntegrableToDist g.extend))
          (nonstdPointTopEquiv.symm x) -
        nonstdSmoothEval (ofSmoothMap g) (nonstdPointTopEquiv.symm x)) <
      (canonicalInfinitesimal d) ^ n := by
  induction x using Filter.Germ.inductionOn with | h X_φ =>
  have hcoord_bdd : ∀ i : Fin d, ∃ N : ℕ,
      ∀ᶠ φ in (basicUltrafilter d : Filter (TestSpace d)), |X_φ φ i| < (N : ℝ) := by
    intro i
    obtain ⟨N, hN⟩ := (mem_nonstdRealFinite_iff).mp ((mem_nonstdFinitePoint_iff d).mp hx i)
    refine ⟨N, ?_⟩
    have hmap : Filter.Germ.map (fun v : EuclideanSpace ℝ (Fin d) ↦ v.ofLp i)
        (X_φ : NonstdPointSpace d) =
        ((fun φ : TestSpace d ↦ X_φ φ i : TestSpace d → ℝ) : NonstdReal d) := rfl
    rw [hmap, Filter.Germ.abs_def, Filter.Germ.map_coe] at hN
    exact Filter.Germ.coe_lt.mp hN
  choose Ni hNi using hcoord_bdd
  let R : ℝ := (∑ i : Fin d, (Ni i : ℝ)) + 1
  have hX_norm : ∀ᶠ φ in (basicUltrafilter d : Filter (TestSpace d)), ‖X_φ φ‖ ≤ R := by
    rw [← Filter.eventually_all] at hNi
    filter_upwards [hNi] with φ hφi
    have hsq : ‖X_φ φ‖ ^ 2 ≤ R ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      have hsum_sq : (∑ i : Fin d, ‖(X_φ φ).ofLp i‖ ^ 2) ≤ (∑ i : Fin d, |(X_φ φ) i|) ^ 2 := by
        simpa only [Real.norm_eq_abs] using
          Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ)
            (f := fun i : Fin d ↦ |(X_φ φ) i|) fun _ _ ↦ abs_nonneg _
      have hsum_le : (∑ i : Fin d, |(X_φ φ) i|) ≤ R := by
        calc
          ∑ i : Fin d, |(X_φ φ) i| ≤ ∑ i : Fin d, (Ni i : ℝ) :=
              Finset.sum_le_sum fun i _ ↦ (hφi i).le
          _ ≤ R := by dsimp [R]; linarith
      have hsum_nonneg : 0 ≤ ∑ i : Fin d, |(X_φ φ) i| :=
        Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      nlinarith
    have hR_nonneg : 0 ≤ R := by positivity
    nlinarith [norm_nonneg (X_φ φ), hR_nonneg]
  obtain ⟨M, hM_nonneg, hM⟩ := norm_distConvTest_smooth_sub_le g R n
  obtain ⟨K, hK⟩ := exists_nat_gt (2 * M)
  let m : ℕ := max n K
  have hm_ge_n : n ≤ m := le_max_left n K
  have hm_lt : (2 * M) * ((m + 1 : ℕ) : ℝ)⁻¹ < 1 := by
    have hm_gt : 2 * M < ((m + 1 : ℕ) : ℝ) := by
      have h1 : (K : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_max_right n K
      have h2 : (m : ℝ) < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self m
      linarith
    rw [mul_inv_lt_iff₀ (by positivity)]
    linarith
  have hg_const : (g : NonstdSmooth d ⊤) =
      ((fun _ : TestSpace d ↦ g :
        TestSpace d → SmoothMap (⊤ : Opens (EuclideanSpace ℝ (Fin d))) ℂ) :
        NonstdSmooth d ⊤) := rfl
  rw [nonstdPointTopEquiv_symm_coe, distEmbedding_coe, ofSmoothMap_apply, hg_const,
    nonstdSmoothEval_coe, nonstdSmoothEval_coe, ← Filter.Germ.coe_sub, nonstdAbs_coe,
    canonicalInfinitesimal_def, ← Filter.Germ.coe_pow, Filter.Germ.coe_lt]
  filter_upwards [hX_norm, basicSet_mem_basicUltrafilter d (m + 1)] with φ hXφ hφ_basic
  simp only [Pi.sub_apply, Pi.pow_apply]
  have hdiff_eq :
      distConvSmooth (locallyIntegrableToDist g.extend) φ ⟨X_φ φ, Set.mem_univ (X_φ φ)⟩ -
        g ⟨X_φ φ, Set.mem_univ (X_φ φ)⟩ =
      distConvTest (locallyIntegrableToDist g.extend) φ (X_φ φ) - g.extend (X_φ φ) := by
    rw [distConvSmooth_apply, g.extend_apply_of_mem (Set.mem_univ (X_φ φ))]
  rw [hdiff_eq]
  have hrad_pos : 0 < supportRadius φ := supportRadius_pos_of_mem_basicSet (Nat.succ_pos m) hφ_basic
  have hrad_le : supportRadius φ ≤ ((m + 1 : ℕ) : ℝ)⁻¹ :=
    supportRadius_le_inv_of_mem_basicSet (Nat.succ_pos m) hφ_basic
  have hcoeff_lt : (2 * M) * supportRadius φ < 1 :=
    (mul_le_mul_of_nonneg_left hrad_le (by positivity)).trans_lt hm_lt
  calc
    ‖distConvTest (locallyIntegrableToDist g.extend) φ (X_φ φ) - g.extend (X_φ φ)‖
      ≤ (2 * M) * (supportRadius φ) ^ (n + 1) := hM m hm_ge_n hφ_basic (X_φ φ) hXφ
    _ = ((2 * M) * supportRadius φ) * (supportRadius φ) ^ n := by rw [pow_succ']; ring
    _ < 1 * (supportRadius φ) ^ n :=
          mul_lt_mul_of_pos_right hcoeff_lt (pow_pos hrad_pos n)
    _ = (supportRadius φ) ^ n := one_mul _

/-- `Theorem 12.1`, item `(ii)`: for every smooth function
$f \in \mathcal{E}(\mathbb{R}^d)$, $\Sigma(f) \overset{\rho}{=} {}^*f$. -/
theorem distEmbedding_smooth_rhoEq {d : ℕ} [NeZero d]
    (f : SmoothMap (⊤ : Opens (EuclideanSpace ℝ (Fin d))) ℂ) :
    nonstdRhoEqSmooth (canonicalInfinitesimal d)
      (distEmbedding (locallyIntegrableToDist f.extend)) (ofSmoothMap f) := by
  rw [nonstdRhoEqSmooth_iff, mem_rhoNullSmooth_iff]
  intro α x hx
  rw [mem_rhoNullComplex_iff]
  intro n
  have hderiv : nonstdIteratedPartialDeriv α
      (distEmbedding (locallyIntegrableToDist f.extend) - ofSmoothMap f) =
      distEmbedding (locallyIntegrableToDist (partialDerivSmooth α f).extend) -
        ofSmoothMap (partialDerivSmooth α f) := by
    rw [sub_eq_add_neg, nonstdIteratedPartialDeriv_add_fun,
      ← neg_one_smul ℂ (ofSmoothMap f), nonstdIteratedPartialDeriv_smul_fun,
      nonstdIteratedPartialDeriv_distEmbedding_smooth, nonstdIteratedPartialDeriv_ofSmoothMap_top,
      neg_one_smul, ← sub_eq_add_neg]
  rw [hderiv, nonstdSmoothEval_sub]
  exact distEmbedding_smooth_zero_rhoEq (partialDerivSmooth α f) hx n

end Papers.arxiv_0809_4322
